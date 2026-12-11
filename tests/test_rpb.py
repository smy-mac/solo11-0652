import io
import json
import os
from pathlib import Path
import select
import signal
import struct
import subprocess
import sys
import tempfile
import unittest
import zlib

from resolution_proof_blocks import Decoder, Error, Proof, Step, encode, slice_proof
from resolution_proof_blocks.transport import Stdin, read_binary, read_text, write_text
from oracle import closure, inspect_pack, interpret, jsonl

GOLDEN = bytes.fromhex('525042310200000001000000030000000200000000000200040000000102010174aa4e2e010001000400000002010100397c28392e450819')
ROWS = [['proof', 2, 1, 3], ['axiom', 1, [1]], ['axiom', 2, [-1]], ['resolve', 3, 1, 2, 1, []]]
PROOF = Proof(((1,), (-1,)), (Step(1, 2, 1, ()),), 3)
PYTHON = sys.executable or "python3"
CLI = [PYTHON, "-B", "-m", "resolution_proof_blocks"]


def pack(proof):
    stream = io.BytesIO()
    encode(proof, stream)
    return stream.getvalue()


def adopt(payload, kind, count):
    block = struct.pack('<BBHI', kind, 0, count, len(payload)) + payload
    return block + struct.pack('<I', zlib.crc32(block))


def malformed(step):
    data = GOLDEN[:36] + adopt(step, 1, 1)
    return data + struct.pack('<I', zlib.crc32(data))


class CodecTests(unittest.TestCase):
    def test_golden_and_every_transport_split(self):
        self.assertEqual(len(GOLDEN), 56)
        self.assertEqual(pack(PROOF), GOLDEN)
        self.assertEqual(inspect_pack(GOLDEN), ROWS)
        for cut in range(len(GOLDEN) + 1):
            with self.subTest(cut=cut):
                decoder = Decoder()
                decoder.feed(GOLDEN[:cut])
                decoder.feed(GOLDEN[cut:])
                self.assertEqual(decoder.finish(), PROOF)
                with self.assertRaisesRegex(Error, 'terminal'):
                    decoder.finish()
        first, second = Decoder(), Decoder()
        for byte in GOLDEN:
            for decoder in (first, second):
                self.assertIsNone(decoder.feed(bytes([byte])))
        self.assertEqual(first.finish(), second.finish())

    def test_every_truncation_reset(self):
        decoder = Decoder()
        for end in range(len(GOLDEN)):
            decoder.feed(GOLDEN[:end])
            with self.assertRaises(Error) as failure:
                decoder.finish()
            self.assertEqual((failure.exception.category, failure.exception.offset), ('truncated', end))
            with self.assertRaisesRegex(Error, 'terminal'):
                decoder.feed(GOLDEN)
            decoder.reset()
        decoder.feed(GOLDEN)
        self.assertEqual(decoder.finish().status, 'verified_unsat')

    def test_mutations_and_offsets(self):
        def mutate(offset, value):
            return GOLDEN[:offset] + bytes([value]) + GOLDEN[offset + 1:]
        cases = [(mutate(0, 0), 0), (mutate(6, 1), 4), (mutate(26, 4), 24),
                 (mutate(32, 0), 32), (mutate(52, 0), 52), (GOLDEN + b'!', 56),
                 (malformed(b'\x82\x00\x01\x01\x00'), 44),
                 (malformed(b'\xff\xff\xff\xff\x10'), 44),
                 (malformed(b'\x02\x01\x01\x80'), 47),
                 (malformed(b'\x00\x01\x01\x00'), 44),
                 (malformed(b'\x03\x01\x01\x00'), 44),
                 (malformed(b'\x02\x02\x01\x00'), 45),
                 (malformed(b'\x01\x02\x01\x00'), 46),
                 (malformed(b'\x02\x01\x01\x81\x02'), 47),
                 (malformed(b'\x02\x01\x01\x00\x00'), 48)]
        decoder = Decoder()
        for raw, offset in cases:
            with self.subTest(raw=raw.hex()):
                with self.assertRaises(Error) as failure:
                    decoder.feed(raw)
                self.assertEqual(failure.exception.offset, offset)
                with self.assertRaisesRegex(Error, 'terminal'):
                    decoder.finish()
                decoder.reset()
        decoder.feed(GOLDEN)
        self.assertEqual(decoder.finish(), PROOF)

    def test_exact_oracle_and_slice(self):
        rows = [['proof', 70, 4, 74], ['axiom', 1, [1, 1000]], ['axiom', 2, [-1, 1000]],
                ['axiom', 3, [-1000, 2000]], ['axiom', 4, [-2000]],
                *[['axiom', i, [i + 2000]] for i in range(5, 71)],
                ['resolve', 71, 1, 2, 1, [1000]], ['resolve', 72, 71, 3, 1000, [2000]],
                ['resolve', 73, 1, 3, 1000, [1, 2000]], ['resolve', 74, 72, 4, 2000, []]]
        proof = read_text(io.BytesIO(jsonl(rows)))
        self.assertEqual(inspect_pack(pack(proof)), rows)
        self.assertEqual(proof.status, interpret(rows))
        for selected in (2, 71, 73, 74):
            result = slice_proof(proof, selected)
            expected = closure(rows, selected)
            self.assertEqual(inspect_pack(pack(result)), expected)
            self.assertEqual(result.status, interpret(expected))
        shared = [['proof', 5, 4, 9], ['axiom', 1, [1]], ['axiom', 2, [-1, 2]],
                  ['axiom', 3, [-1, 3]], ['axiom', 4, [-3, -2]], ['axiom', 5, [39]],
                  ['resolve', 6, 1, 2, 1, [2]], ['resolve', 7, 1, 3, 1, [3]],
                  ['resolve', 8, 6, 4, 2, [-3]], ['resolve', 9, 7, 8, 3, []]]
        self.assertEqual(inspect_pack(pack(slice_proof(read_text(io.BytesIO(jsonl(shared))), 9))),
                         closure(shared, 9))
        empty = Proof((), (), 0)
        self.assertEqual(read_binary(io.BytesIO(pack(empty))), empty)
        self.assertEqual(empty.status, 'incomplete')

    def test_invalid_semantics_and_budgets(self):
        for axioms, step in [(((1, 2), (-1,)), Step(1, 2, 1, ())),
                             (((1, 2), (-2, -1)), Step(1, 2, 1, (-2, 2))),
                             (((1,), (-1,)), Step(2, 1, 1, ()))]:
            with self.assertRaises(Error):
                pack(Proof(axioms, (step,), 3))
        literals = tuple(range(2, 257))
        axioms = ((1, *literals), (-1, *literals))
        with self.assertRaisesRegex(Error, 'work_budget'):
            pack(Proof(axioms, (Step(1, 2, 1, literals),) * 5500, 0))
        with self.assertRaisesRegex(Error, 'active_budget'):
            pack(Proof((literals,) * 10000, (), 0))
        with self.assertRaisesRegex(Error, 'range'):
            pack(Proof((tuple(range(1, 258)),), (), 0))

    def test_text_errors_and_output_preflight(self):
        for row in (b'["axiom",1,[[1]]]\n', b'["axiom",1,[true]]\n',
                    b'["axiom",1,[1.0]]\n', b'["axiom",1,[12345678901]]\n',
                    b'["axiom",2,[1]]\n', b'["axiom",1,[1,]]\n', b'\n',
                    b'["axiom",1,[1]]', b' ' * 16384 + b'\n'):
            with self.subTest(row=row[:32]), self.assertRaises(Error):
                read_text(io.BytesIO(b'["proof",1,0,0]\n' + row))
        target = io.BytesIO()
        with self.assertRaisesRegex(Error, 'token_budget'):
            write_text(Proof((tuple(range(1, 257)),), (), 0), target)
        self.assertEqual(target.getvalue(), b'')

    def test_expanded_text_output_budget_preflight(self):
        wide = tuple(range(-1048576, -1048326))
        proof = Proof((wide,) * 8200, (), 0)
        sink = io.BytesIO()
        with self.assertRaisesRegex(Error, 'output_budget'):
            write_text(proof, sink)
        self.assertEqual(sink.getvalue(), b'')

    def test_short_writes_and_no_progress(self):
        class Sink(io.BytesIO):
            def write(self, data):
                return super().write(data[:1])
        sink = Sink()
        encode(PROOF, sink)
        self.assertEqual(sink.getvalue(), GOLDEN)
        with self.assertRaisesRegex(Error, 'write_progress'):
            encode(PROOF, type('Blocked', (), {'write': lambda *_: 0})())

    def test_pipe_eof_timeout(self):
        read_fd, write_fd = os.pipe()
        try:
            os.write(write_fd, GOLDEN)
            with self.assertRaises(Error) as failure:
                read_binary(Stdin(read_fd, seconds=0.1))
            self.assertEqual((failure.exception.category, failure.exception.offset), ('input_timeout', 56))
        finally:
            os.close(read_fd)
            os.close(write_fd)

    def test_pipe_stdin_and_eof(self):
        with subprocess.Popen(CLI + ['verify', '-'], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0) as child:
            try:
                for i in range(0, len(GOLDEN), 3):
                    child.stdin.write(GOLDEN[i:i + 3])
                # EOF is mandatory before a summary can be emitted.
                self.assertEqual(select.select([child.stdout], [], [], 0)[0], [])
                child.stdin.close()
                child.stdin = None
                out, err = child.communicate(timeout=10)
                self.assertEqual((child.returncode, err, json.loads(out)['status']),
                                 (0, b'', 'verified_unsat'))
            finally:
                if child.poll() is None:
                    child.kill()


class PublicationTests(unittest.TestCase):
    def test_corrupt_input_preserves_target(self):
        with tempfile.TemporaryDirectory() as temp:
            source, target = Path(temp, 'in'), Path(temp, 'out')
            for raw in (malformed(b'\x02\x01\x01\x80'), GOLDEN[:-1], b'z' + GOLDEN[1:]):
                source.write_bytes(raw)
                target.write_bytes(b'old')
                result = subprocess.run(CLI + ['decode', str(source), '-o', str(target)],
                                        capture_output=True, timeout=10)
                self.assertEqual(result.returncode, 1)
                self.assertEqual(result.stdout, b'')
                self.assertIn(b'byte', result.stderr)
                self.assertEqual(target.read_bytes(), b'old')

    def test_target_symlink_and_same_inode(self):
        with tempfile.TemporaryDirectory() as temp:
            source, target = Path(temp, 'in'), Path(temp, 'out')
            source.write_bytes(GOLDEN)
            for create, category in ((target.symlink_to, b'target_type'),
                                     (target.hardlink_to, b'same_inode')):
                create(source)
                result = subprocess.run(CLI + ['decode', str(source), '-o', str(target)],
                                        capture_output=True, timeout=10)
                self.assertEqual(result.returncode, 1)
                self.assertIn(category, result.stderr)
                self.assertEqual(source.read_bytes(), GOLDEN)
                target.unlink()

    def test_sigkill_and_recovery_all_write_commands(self):
        script = '''
import os, select, sys
from resolution_proof_blocks.transport import execute

def ready():
    os.write(1, b"ready\\n")
    if not select.select([0], [], [], 20)[0]:
        raise TimeoutError("test barrier")
    raise RuntimeError("unexpected barrier release")

command, source, target = sys.argv[1:]
execute(command, source, target, 3, _before_replace=ready)
'''
        for command in ('encode', 'decode', 'slice'):
            with self.subTest(command=command), tempfile.TemporaryDirectory() as temp:
                source, target = Path(temp, 'in'), Path(temp, 'out')
                source.write_bytes(jsonl(ROWS) if command == 'encode' else GOLDEN)
                target.write_bytes(b'old committed output')
                args = [command, str(source), *(['3'] if command == 'slice' else []), '-o', str(target)]
                child = subprocess.Popen([PYTHON, '-B', '-c', script, command, str(source), str(target)],
                                         stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                try:
                    self.assertTrue(select.select([child.stdout], [], [], 10)[0])
                    self.assertEqual(child.stdout.readline(), b'ready\n')
                    pending, = Path(temp).glob('.rpb1-*.tmp')
                    expected = jsonl(ROWS) if command == 'decode' else GOLDEN
                    self.assertEqual(pending.read_bytes(), expected)
                    contender = subprocess.run(CLI + args, capture_output=True, timeout=10)
                    self.assertEqual((contender.returncode, contender.stderr), (1, b'busy\n'))
                    self.assertEqual(target.read_bytes(), b'old committed output')
                    os.kill(child.pid, signal.SIGKILL)
                    _, stderr = child.communicate(timeout=10)
                    self.assertEqual((child.returncode, stderr), (-signal.SIGKILL, b''))
                    self.assertEqual(target.read_bytes(), b'old committed output')
                    self.assertTrue(pending.exists())
                    recovered = subprocess.run(CLI + args, capture_output=True, timeout=10)
                    self.assertEqual(recovered.returncode, 0, recovered.stderr)
                    self.assertEqual(json.loads(recovered.stdout)['status'], 'verified_unsat')
                    self.assertEqual(target.read_bytes(), expected)
                    self.assertFalse(pending.exists())
                finally:
                    if child.poll() is None:
                        child.kill()
                    child.communicate(timeout=10)
