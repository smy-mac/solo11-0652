"""Text transport and local atomic publication."""
import contextlib
import fcntl
import hashlib
import json
import os
import re
import select
import stat
import sys
import time

from .core import (Checker, Decoder, Error, IO, LIMIT, Step, VARIABLE, checked,
                   encode, integer, slice_proof, write_all)
from .handoff import (HandoffBuilder, HandoffReader, SLOT_DEFAULT, write_container)

LINE = 16384
TOKEN = re.compile(rb'[ \t\r]+|\[|\]|,|"(?:proof|axiom|resolve)"|-?(?:0|[1-9][0-9]{0,9})')


def lines(source, complete):
    pending = bytearray()
    offset = total = 0
    while True:
        chunk = source.read(min(IO, LIMIT - total + 1))
        if not chunk:
            if pending:
                raise Error('truncated', total)
            return
        pos = 0
        while pos < len(chunk):
            if complete():
                raise Error('trailing', total + pos)
            end = chunk.find(b'\n', pos)
            stop = len(chunk) if end == -1 else end + 1
            if len(pending) + stop - pos > LINE:
                raise Error('line_budget', offset + LINE)
            if total + stop > LIMIT:
                raise Error('input_budget', LIMIT)
            pending.extend(memoryview(chunk)[pos:stop])
            if end >= 0:
                yield pending, offset
                offset = total + stop
                pending = bytearray()
            pos = stop
        total += len(chunk)


def tokens(line, base):
    pos = depth = count = 0
    positions = []
    while pos < len(line) - 1:
        match = TOKEN.match(line, pos)
        if match is None:
            raise Error('text_token', base + pos)
        byte = line[pos]
        if byte not in b' \t\r':
            count += 1
            if count > 512:
                raise Error('token_budget', base + pos)
            if byte == 91:
                depth += 1
                if depth > 2:
                    raise Error('nesting', base + pos)
            elif byte == 93:
                depth -= 1
                if depth < 0:
                    raise Error('text_structure', base + pos)
            if byte not in b',]':
                positions.append(base + pos)
            if byte in b'-0123456789' and match.end() < len(line) and line[match.end()] in b'0123456789':
                raise Error('text_integer', base + pos)
        pos = match.end()
    try:
        return json.loads(line), positions
    except json.JSONDecodeError as exc:
        raise Error('text_structure', base + exc.pos) from None


def read_text(source):
    checker = None
    eof = 0
    current = 0

    def complete():
        return checker is not None and current == checker.a + checker.s

    for line, base in lines(source, complete):
        eof = base + len(line)
        row, at = tokens(line, base)
        if checker is None:
            if type(row) is not list or len(row) != 4 or row[0] != 'proof':
                raise Error('text_header', base)
            checker = Checker(*row[1:], at[2:5])
            continue
        current += 1
        derived = current > checker.a
        if type(row) is not list or len(row) != (6 if derived else 3):
            raise Error('text_record', base)
        if row[0] != ('resolve' if derived else 'axiom'):
            raise Error('text_record', at[1])
        integer(row[1], current, current, at[2])
        clause_at = 6 if derived else 3
        if type(row[-1]) is not list:
            raise Error('text_clause', at[clause_at])
        if derived:
            for value, high, offset in zip(row[2:5], (current - 1, current - 1, VARIABLE), at[3:6]):
                integer(value, 1, high, offset)
        checker.reserve(len(row[-1]), derived, at[clause_at])
        clause = tuple(row[-1])
        step = Step(*row[2:5], clause) if derived else None
        checker.add(clause, step, (at[clause_at], *(at[3:6] if derived else (None,) * 3)),
                    at[clause_at + 1:])
    if checker is None or current != checker.a + checker.s:
        raise Error('truncated', eof)
    return checker.proof()


def text_rows(proof):
    yield ['proof', len(proof.axioms), len(proof.steps), proof.final]
    for index, clause in enumerate(proof.axioms, 1):
        yield ['axiom', index, clause]
    for index, step in enumerate(proof.steps, len(proof.axioms) + 1):
        yield ['resolve', index, step.left, step.right, step.pivot, step.clause]


def text_chunks(proof):
    for row in text_rows(proof):
        if row[0] != 'proof':
            fixed = 2 * len(row) + 2
            if fixed + max(0, 2 * len(row[-1]) - 1) > 512:
                raise Error('token_budget')
        yield (json.dumps(row, separators=(',', ':')) + '\n').encode('ascii')


def write_text(proof, sink):
    checked(proof)
    size = 0
    for data in text_chunks(proof):
        size += len(data)
        if size > LIMIT:
            raise Error('output_budget')
    for data in text_chunks(proof):
        write_all(sink, data)


def read_binary(source):
    decoder = Decoder()
    while chunk := source.read(IO):
        decoder.feed(chunk)
    return decoder.finish()


def read_handoff_input(source):
    """Verify the complete RPB1 stream and build its handoff container.

    Nothing is written until the source reaches EOF and the whole package has
    been semantically verified, so an invalid or truncated input can never
    produce a handoff artifact.
    """
    builder = HandoffBuilder()
    while chunk := source.read(IO):
        builder.feed(chunk)
    return builder.build()


def recover_handoff(source, slot):
    """Validate a complete handoff stream and recover its original RPB1.

    The target bytes exist only after EOF, container integrity checks, full
    semantic reconstruction and a byte-identity check against the sender's
    declared length and CRC have all succeeded.
    """
    reader = HandoffReader(slot)
    return reader.load(source)


def file_info(directory, name):
    try:
        return os.stat(name, dir_fd=directory, follow_symlinks=False)
    except FileNotFoundError:
        return None


def check_target(directory, name, source_stat):
    info = file_info(directory, name)
    if info is not None:
        if not stat.S_ISREG(info.st_mode):
            raise Error('target_type')
        if os.path.samestat(info, source_stat):
            raise Error('same_inode')


def private_file(info):
    return (stat.S_ISREG(info.st_mode) and info.st_uid == os.geteuid()
            and info.st_nlink == 1 and stat.S_IMODE(info.st_mode) == 0o600)


def atomic_output(path, source_stat, writer, _before_replace=None):
    parent, name = os.path.split(path)
    if name in ('', '.', '..'):
        raise Error('target_type')
    key = hashlib.sha256(os.fsencode(name)).hexdigest()
    lock_name = f'.rpb1-{key}.lock'
    temp_name = f'.rpb1-{key}.tmp'
    if name.startswith('.rpb1-'):
        raise Error('reserved_target')
    directory = os.open(parent or '.', os.O_RDONLY | os.O_DIRECTORY)
    try:
        lock = os.open(lock_name, os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW | os.O_NONBLOCK,
                       0o600, dir_fd=directory)
        try:
            if not private_file(os.fstat(lock)):
                raise Error('lock_type')
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                raise Error('busy') from None
            check_target(directory, name, source_stat)
            residue = file_info(directory, temp_name)
            if residue is not None:
                if not private_file(residue) or os.path.samestat(residue, source_stat):
                    raise Error('temp_type')
                os.unlink(temp_name, dir_fd=directory)
            fd = os.open(temp_name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                         0o600, dir_fd=directory)
            try:
                with os.fdopen(fd, 'wb') as sink:
                    writer(sink)
                    sink.flush()
                    os.fsync(sink.fileno())
                if _before_replace is not None:
                    _before_replace()
                check_target(directory, name, source_stat)
                os.replace(temp_name, name, src_dir_fd=directory, dst_dir_fd=directory)
            except BaseException:
                os.unlink(temp_name, dir_fd=directory)
                raise
            try:
                os.fsync(directory)
            except OSError as exc:
                raise Error('publication_uncertain') from exc
        finally:
            os.close(lock)
    finally:
        os.close(directory)


class Stdin:
    def __init__(self, fd, seconds=90):
        self.fd = fd
        self.deadline = time.monotonic() + seconds
        self.offset = 0

    def fileno(self):
        return self.fd

    def read(self, size):
        remaining = self.deadline - time.monotonic()
        if remaining <= 0 or not select.select([self.fd], [], [], remaining)[0]:
            raise Error('input_timeout', self.offset)
        chunk = os.read(self.fd, size)
        self.offset += len(chunk)
        return chunk


@contextlib.contextmanager
def open_source(path):
    if path == '-':
        yield Stdin(sys.stdin.fileno())
    else:
        fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK)
        with os.fdopen(fd, 'rb') as source:
            if not stat.S_ISREG(os.fstat(fd).st_mode):
                raise Error('input_type')
            yield source


def execute(command, source_path, output=None, selected=None, slot=SLOT_DEFAULT,
            *, _before_replace=None):
    with open_source(source_path) as source:
        if command == 'handoff':
            container, proof = read_handoff_input(source)
            atomic_output(
                output, os.fstat(source.fileno()),
                lambda sink: write_container(container, sink, slot),
                _before_replace)
            return {'status': proof.status, 'A': len(proof.axioms),
                    'S': len(proof.steps), 'final': proof.final,
                    'handoff_bytes': len(container)}
        if command == 'restore':
            proof, recovered = recover_handoff(source, slot)

            def publish(sink):
                write_all(sink, recovered)

            atomic_output(output, os.fstat(source.fileno()), publish,
                          _before_replace)
            return {'status': proof.status, 'A': len(proof.axioms),
                    'S': len(proof.steps), 'final': proof.final,
                    'rpb_bytes': len(recovered)}
        proof = (read_text if command == 'encode' else read_binary)(source)
        if command == 'slice':
            proof = slice_proof(proof, selected)
        if command != 'verify':
            writer = write_text if command == 'decode' else encode
            atomic_output(output, os.fstat(source.fileno()), lambda sink: writer(proof, sink),
                          _before_replace)
    return {'status': proof.status, 'A': len(proof.axioms), 'S': len(proof.steps), 'final': proof.final}
