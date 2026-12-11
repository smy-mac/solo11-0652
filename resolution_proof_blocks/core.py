"""RPB1 proof semantics and bounded binary I/O."""
from bisect import bisect_left
from dataclasses import dataclass
import struct
import zlib

IO = 65536
LIMIT = 16 << 20
COUNT = 16384
VARIABLE = 1 << 20
WIDTH = 256
PAYLOAD = 96 << 10
ACTIVE = 8 << 20
WORK = 1 << 22
HEADER = struct.Struct('<4sIIII')
BLOCK = struct.Struct('<BBHI')
CRC = struct.Struct('<I')


class Error(ValueError):
    def __init__(self, category, offset=None):
        self.category = category
        self.offset = offset
        super().__init__(category if offset is None else f'{category} at byte {offset}')


@dataclass(frozen=True, slots=True)
class Step:
    left: int
    right: int
    pivot: int
    clause: tuple


@dataclass(frozen=True, slots=True)
class Proof:
    axioms: tuple
    steps: tuple
    final: int

    @property
    def status(self):
        index = self.final - len(self.axioms) - 1
        return ('verified_unsat' if index >= 0 and not self.steps[index].clause
                else 'incomplete')


def integer(value, low, high, offset):
    if type(value) is not int or not low <= value <= high:
        raise Error('range', offset)
    return value


class Checker:
    def __init__(self, a, s, final, offsets=(None, None, None)):
        self.a = integer(a, 0, COUNT, offsets[0])
        self.s = integer(s, 0, COUNT, offsets[1])
        self.final = integer(final, 0, a + s, offsets[2])
        self.axioms = []
        self.steps = []
        self.active = 0
        self.work = 0

    def reserve(self, width, derived, offset):
        integer(width, int(not derived), WIDTH, offset)
        cost = 16 + 4 * width
        if self.active + cost > ACTIVE:
            raise Error('active_budget', offset)
        self.active += cost

    def clause(self, index):
        if index <= self.a:
            return self.axioms[index - 1]
        return self.steps[index - self.a - 1].clause

    def add(self, clause, step, offsets, literal_offsets=None):
        offset, left_at, right_at, pivot_at = offsets
        seen = set()
        previous = -VARIABLE - 1
        for i, literal in enumerate(clause):
            at = offset if literal_offsets is None else literal_offsets[i]
            integer(literal, -VARIABLE, VARIABLE, at)
            if not literal or literal <= previous or -literal in seen:
                raise Error('clause', at)
            seen.add(literal)
            previous = literal
        if step is None:
            self.axioms.append(clause)
            return
        current = self.a + len(self.steps) + 1
        left = self.clause(integer(step.left, 1, current - 1, left_at))
        right = self.clause(integer(step.right, 1, current - 1, right_at))
        if step.left == step.right:
            raise Error('reference', right_at)
        pivot = integer(step.pivot, 1, VARIABLE, pivot_at)
        cost = len(left) + len(right) + len(clause)
        if self.work + cost > WORK:
            raise Error('work_budget', offset)
        self.work += cost
        left_pos = bisect_left(left, pivot)
        right_pos = bisect_left(right, -pivot)
        if (left_pos == len(left) or left[left_pos] != pivot or
                right_pos == len(right) or right[right_pos] != -pivot):
            raise Error('pivot', pivot_at)
        # Compare the sorted union directly to the canonical declaration.
        i = j = matched = 0
        while i < len(left) or j < len(right):
            if i == left_pos:
                i += 1
                continue
            if j == right_pos:
                j += 1
                continue
            if i == len(left) and j == len(right):
                break
            if j == len(right) or (i < len(left) and left[i] < right[j]):
                literal = left[i]
                i += 1
            elif i == len(left) or right[j] < left[i]:
                literal = right[j]
                j += 1
            else:
                literal = left[i]
                i += 1
                j += 1
            if matched == len(clause) or clause[matched] != literal:
                raise Error('resolvent', offset)
            matched += 1
        if matched != len(clause):
            raise Error('resolvent', offset)
        self.steps.append(step)

    def proof(self):
        return Proof(tuple(self.axioms), tuple(self.steps), self.final)


def checked(proof):
    if type(proof) is not Proof or type(proof.axioms) is not tuple or type(proof.steps) is not tuple:
        raise Error('proof')
    state = Checker(len(proof.axioms), len(proof.steps), proof.final)
    for derived, records in enumerate((proof.axioms, proof.steps)):
        for record in records:
            if derived and type(record) is not Step:
                raise Error('step')
            clause = record.clause if derived else record
            if type(clause) is not tuple:
                raise Error('clause')
            state.reserve(len(clause), derived, None)
            state.add(clause, record if derived else None, (None,) * 4)
    return proof


def blocks(a, s):
    for kind, count in enumerate((a, s)):
        for start in range(0, count, 64):
            yield kind, start, min(count - start, 64)


class Fields:
    def __init__(self, data, base):
        self.data = data
        self.base = base
        self.pos = 0

    def var(self):
        at = self.base + self.pos
        value = 0
        for index in range(5):
            if self.pos == len(self.data):
                raise Error('block_boundary', at)
            byte = self.data[self.pos]
            self.pos += 1
            if index == 4 and byte > 15:
                raise Error('varint', at)
            value |= (byte & 127) << (7 * index)
            if byte < 128:
                if index and not byte:
                    raise Error('varint', at)
                return value, at
        raise Error('varint', at)

    def records(self, checker, kind, start, count):
        for index in range(start, start + count):
            if kind:
                current = checker.a + index + 1
                left, left_at = self.var()
                right, right_at = self.var()
                pivot, pivot_at = self.var()
                integer(left, 1, current - 1, left_at)
                integer(right, 1, current - 1, right_at)
                integer(pivot, 1, VARIABLE, pivot_at)
            else:
                left_at = right_at = pivot_at = None
            width, at = self.var()
            checker.reserve(width, kind, at)
            literals = []
            offsets = []
            previous = 0
            for _ in range(width):
                zigzag, literal_at = self.var()
                previous += (zigzag >> 1) ^ -(zigzag & 1)
                integer(previous, -VARIABLE, VARIABLE, literal_at)
                literals.append(previous)
                offsets.append(literal_at)
            clause = tuple(literals)
            step = Step(current - left, current - right, pivot, clause) if kind else None
            checker.add(clause, step, (at, left_at, right_at, pivot_at), offsets)
        if self.pos != len(self.data):
            raise Error('block_trailing', self.base + self.pos)


class Decoder:
    def __init__(self):
        self.reset()

    def reset(self):
        self._terminal = False
        self._checker = None
        self._blocks = None
        self._block = None
        self._payload = None
        self._payload_at = 0
        self._crc = self._block_crc = 0
        self._offset = 0
        self._expect('header', HEADER.size)

    def _expect(self, phase, size):
        self._phase = phase
        self._size = size
        self._buffer = bytearray(size)
        self._filled = 0

    def _next_block(self):
        self._block = next(self._blocks, None)
        self._expect('package_crc' if self._block is None else 'block_header',
                     CRC.size if self._block is None else BLOCK.size)

    def _advance(self):
        data = self._buffer
        at = self._offset - len(data)
        phase = self._phase
        if phase != 'package_crc':
            self._crc = zlib.crc32(data, self._crc)
        if phase == 'header':
            magic, a, s, final, n = HEADER.unpack(data)
            if magic != b'RPB1':
                raise Error('magic', at)
            self._checker = Checker(a, s, final, (4, 8, 12))
            integer(n, (a + 63) // 64 + (s + 63) // 64,
                    (a + 63) // 64 + (s + 63) // 64, 16)
            self._blocks = iter(blocks(a, s))
            self._next_block()
        elif phase == 'block_header':
            kind, reserved, count, size = BLOCK.unpack(data)
            expected_kind, _, expected_count = self._block
            integer(kind, expected_kind, expected_kind, at)
            integer(reserved, 0, 0, at + 1)
            integer(count, expected_count, expected_count, at + 2)
            integer(size, count * (4 if kind else 2), PAYLOAD, at + 4)
            if self._offset + size + 8 > LIMIT:
                raise Error('input_budget', at + 4)
            self._block_crc = zlib.crc32(data)
            self._payload_at = self._offset
            self._expect('payload', size)
        elif phase == 'payload':
            self._payload = data
            self._block_crc = zlib.crc32(data, self._block_crc)
            self._expect('block_crc', CRC.size)
        elif phase == 'block_crc':
            if CRC.unpack(data)[0] != self._block_crc:
                raise Error('block_crc', at)
            Fields(self._payload, self._payload_at).records(self._checker, *self._block)
            self._payload = None
            self._next_block()
        else:
            if CRC.unpack(data)[0] != self._crc:
                raise Error('package_crc', at)
            self._expect('eof', 0)

    def _close(self):
        self.reset()
        self._terminal = True

    def feed(self, data):
        if self._terminal:
            raise Error('terminal')
        try:
            view = memoryview(data).cast('B')
            pos = 0
            while pos < len(view):
                if self._phase == 'eof':
                    raise Error('trailing', self._offset)
                take = min(IO, self._size - self._filled, len(view) - pos)
                if self._offset + take > LIMIT:
                    raise Error('input_budget', LIMIT)
                self._buffer[self._filled:self._filled + take] = view[pos:pos + take]
                self._filled += take
                self._offset += take
                pos += take
                if self._filled == self._size:
                    self._advance()
        except Exception:
            self._close()
            raise

    def finish(self):
        if self._terminal:
            raise Error('terminal')
        try:
            if self._phase != 'eof':
                raise Error('truncated', self._offset)
            return self._checker.proof()
        finally:
            self._close()


def var(value, out):
    while value >= 128:
        out.append((value & 127) | 128)
        value >>= 7
    out.append(value)


def payload(proof, kind, start, count):
    data = bytearray()
    for index in range(start, start + count):
        if kind:
            step = proof.steps[index]
            current = len(proof.axioms) + index + 1
            for value in (current - step.left, current - step.right, step.pivot):
                var(value, data)
            clause = step.clause
        else:
            clause = proof.axioms[index]
        var(len(clause), data)
        previous = 0
        for literal in clause:
            delta = literal - previous
            var(2 * delta if delta >= 0 else -2 * delta - 1, data)
            previous = literal
    return data


def write_all(sink, data):
    view = memoryview(data)
    for start in range(0, len(view), IO):
        chunk = view[start:start + IO]
        while chunk:
            written = sink.write(chunk)
            if type(written) is not int or not 0 < written <= len(chunk):
                raise Error('write_progress')
            chunk = chunk[written:]


def encode(proof, sink):
    checked(proof)
    a, s = len(proof.axioms), len(proof.steps)
    layout = list(blocks(a, s))
    size = HEADER.size + CRC.size
    for entry in layout:
        length = len(payload(proof, *entry))
        size += BLOCK.size + length + CRC.size
        if length > PAYLOAD or size > LIMIT:
            raise Error('output_budget')
    header = HEADER.pack(b'RPB1', a, s, proof.final, len(layout))
    checksum = zlib.crc32(header)
    write_all(sink, header)
    for kind, start, count in layout:
        data = payload(proof, kind, start, count)
        block = BLOCK.pack(kind, 0, count, len(data))
        crc = CRC.pack(zlib.crc32(data, zlib.crc32(block)))
        for part in (block, data, crc):
            checksum = zlib.crc32(part, checksum)
            write_all(sink, part)
    write_all(sink, CRC.pack(checksum))


def slice_proof(proof, id):
    checked(proof)
    a, s = len(proof.axioms), len(proof.steps)
    integer(id, 1, a + s, None)
    visited = set()
    stack = [id]
    candidates, edges = 1, 0
    while stack:
        current = stack.pop()
        if current in visited:
            continue
        visited.add(current)
        if current > a:
            step = proof.steps[current - a - 1]
            if candidates + 2 > 1 + 2 * s or edges + 2 > 1 + 2 * s:
                raise Error('slice_budget')
            candidates += 2
            edges += 2
            stack.extend((step.left, step.right))
    mapping = {}
    axioms = []
    steps = []
    for old in range(1, a + s + 1):
        if old not in visited:
            continue
        mapping[old] = len(mapping) + 1
        if old <= a:
            axioms.append(proof.axioms[old - 1])
        else:
            step = proof.steps[old - a - 1]
            steps.append(Step(mapping[step.left], mapping[step.right], step.pivot, step.clause))
    return Proof(tuple(axioms), tuple(steps), mapping[id])
