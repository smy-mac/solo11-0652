import io
import json
import os
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile
import unittest
import zlib

from resolution_proof_blocks import Proof, Step, encode, slice_proof
from resolution_proof_blocks.core import Error
from resolution_proof_blocks.handoff import (CRC, MAGIC, HandoffBuilder,
                                             HandoffReader, WRAP,
                                             pack_semantic, unpack_semantic)
from resolution_proof_blocks.transport import read_text

PYTHON = sys.executable or "python3"
CLI = [PYTHON, "-B", "-m", "resolution_proof_blocks"]
SLOT = 4352


def baseline_proofs():
    from tools.verify_baseline import make_inputs
    return [read_text(io.BytesIO(item[1])) for item in make_inputs()]


def encoded(proof):
    sink = io.BytesIO()
    encode(proof, sink)
    return sink.getvalue()


def container_for(proof):
    raw = encoded(proof)
    builder = HandoffBuilder()
    # Feed at arbitrary byte boundaries to exercise streaming splits.
    for start in range(0, len(raw), 37):
        builder.feed(raw[start:start + 37])
    container, got = builder.build()
    assert got == proof
    return raw, container


class MemorySource:
    def __init__(self, data):
        self.data = memoryview(data)
        self.pos = 0

    def read(self, size):
        chunk = self.data[self.pos:self.pos + size]
        self.pos += len(chunk)
        return bytes(chunk)


def restore_bytes(container, slot=SLOT):
    return HandoffReader(slot).load(MemorySource(container))


def wrap_payload(payload, original_len, original_crc):
    compressor = zlib.compressobj(9)
    compressed = compressor.compress(payload) + compressor.flush()
    header = WRAP.pack(MAGIC, 1, 1, 1, len(compressed), original_len,
                       original_crc, zlib.crc32(compressed))
    body = header + compressed
    return body + CRC.pack(zlib.crc32(body))


class BitCodecTests(unittest.TestCase):
    def test_bit_packing_roundtrip_and_boundaries(self):
        from resolution_proof_blocks.handoff import BitWriter, BitReader
        rng = random.Random(7)
        for _ in range(200):
            widths = [rng.randrange(1, 21) for _ in range(rng.randrange(1, 400))]
            values = [(w, rng.getrandbits(w)) for w in widths]
            writer = BitWriter()
            for w, v in values:
                writer.put(v, w)
            data = writer.finish()
            reader = BitReader(data)
            for w, v in values:
                self.assertEqual(reader.get(w), v)
            reader.finish()
        for width in range(1, 33):
            for value in (0, (1 << width) - 1, 1):
                writer = BitWriter()
                writer.put(value, width)
                reader = BitReader(writer.finish())
                self.assertEqual(reader.get(width), value)

    def test_nonzero_padding_rejected(self):
        from resolution_proof_blocks.handoff import BitReader
        reader = BitReader(bytes([0x80]))  # one consumed bit leaves a set pad
        reader.get(1)
        with self.assertRaisesRegex(Error, 'handoff_padding'):
            reader.finish()


class HandoffRoundTripTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.proofs = baseline_proofs()
        cls.packs = [container_for(proof) for proof in cls.proofs]

    def test_all_baseline_pieces_fit_default_slot(self):
        for index, (raw, container) in enumerate(self.packs):
            with self.subTest(pack=index):
                self.assertLessEqual(len(container), SLOT)
                self.assertGreater(len(raw), SLOT)

    def test_byte_identity_for_every_baseline_pack(self):
        for index, (raw, container) in enumerate(self.packs):
            with self.subTest(pack=index):
                proof, recovered = restore_bytes(container)
                self.assertEqual(recovered, raw)
                self.assertEqual(proof.final, self.proofs[index].final)
                self.assertEqual(len(proof.axioms), 520)
                self.assertEqual(len(proof.steps), 516)

    def test_spot_check_final_and_first_chain_positive_unit(self):
        # Slices computed from the recovered bytes must match the original,
        # both for the final record and the first chain's last positive unit.
        for index, (raw, container) in enumerate(self.packs):
            proof, recovered = restore_bytes(container)
            a = len(proof.axioms)
            close_index = next(i for i, step in enumerate(proof.steps)
                               if not step.clause)
            final_id = proof.final
            positive_unit = proof.steps[close_index].left
            original_final = encode_to_bytes(slice_proof(proof, final_id))
            original_unit = encode_to_bytes(slice_proof(proof, positive_unit))
            # Decode the recovered package independently, then slice it.
            recovered_proof, recovered_bytes = restore_bytes(container)
            self.assertEqual(recovered_bytes, raw)
            with self.subTest(pack=index, check='final'):
                self.assertEqual(
                    encode_to_bytes(slice_proof(recovered_proof, final_id)),
                    original_final)
            with self.subTest(pack=index, check='chain_unit'):
                self.assertEqual(
                    encode_to_bytes(slice_proof(recovered_proof, positive_unit)),
                    original_unit)
                self.assertEqual(positive_unit, a + close_index)

    def test_incomplete_certificates_are_kept(self):
        for proof in self.proofs[:3]:
            mid = len(proof.axioms) + 64
            partial = slice_proof(proof, mid)
            self.assertEqual(partial.status, 'incomplete')
            raw, container = container_for(partial)
            recovered_proof, recovered = restore_bytes(container)
            self.assertEqual(recovered, raw)
            self.assertEqual(recovered_proof.final, partial.final)
            self.assertEqual(recovered_proof.status, 'incomplete')

    def test_empty_proof(self):
        empty = Proof((), (), 0)
        raw, container = container_for(empty)
        proof, recovered = restore_bytes(container)
        self.assertEqual(recovered, raw)
        self.assertEqual(proof, empty)

    def test_width_256_clause_roundtrip(self):
        wide = tuple(range(1, 257))
        second = (-1, 1000)
        resolvent = tuple(sorted(set(wide[1:]) | {1000}))
        self.assertEqual(len(resolvent), 256)
        proof = Proof((wide, second), (Step(1, 2, 1, resolvent),), 3)
        raw, container = container_for(proof)
        recovered_proof, recovered = restore_bytes(container, len(container))
        self.assertEqual(recovered, raw)
        # One byte less slot must be rejected.
        with self.assertRaisesRegex(Error, 'slot_budget'):
            restore_bytes(container, len(container) - 1)

    def test_random_semantic_proofs_roundtrip(self):
        # Independently generated valid chains (distinct from the baseline).
        rng = random.Random(991)
        for _ in range(8):
            variables = rng.sample(range(100, 1 << 18), 40)
            chain = variables
            axioms = []
            start = 1
            for left, right in zip(chain, chain[1:]):
                axioms.append(tuple(sorted((-left, right))))
            axioms.append((chain[0],))
            axioms.append((-chain[-1],))
            a = len(axioms)
            positive_unit = a - 1          # axiom holding the first positive literal
            negative_unit = a              # axiom holding the final negative literal
            steps = []
            parent = positive_unit
            for k, (left, right) in enumerate(zip(chain, chain[1:])):
                current = a + k + 1
                steps.append(Step(parent, start + k, left, (right,)))
                parent = current
            current = a + len(steps) + 1
            steps.append(Step(parent, negative_unit, chain[-1], ()))
            proof = Proof(tuple(axioms), tuple(steps), current)
            raw, container = container_for(proof)
            _, recovered = restore_bytes(container)
            self.assertEqual(recovered, raw)


def encode_to_bytes(proof):
    sink = io.BytesIO()
    encode(proof, sink)
    return sink.getvalue()


class MalformedHandoffTests(unittest.TestCase):
    def setUp(self):
        proof = Proof(((1,), (-1,)), (Step(1, 2, 1, ()),), 3)
        self.raw = encoded(proof)
        _, self.good = container_for(proof)

    def _reject(self, container, categories):
        with self.assertRaises(Error) as failure:
            restore_bytes(container)
        self.assertIn(failure.exception.category, categories)

    def test_truncated_at_every_boundary(self):
        for size in range(0, len(self.good), 7):
            with self.subTest(size=size):
                self._reject(self.good[:size], {'truncated', 'magic'})

    def test_trailing_byte(self):
        self._reject(self.good + b'X', {'trailing'})

    def test_bad_magic_and_unknown_version(self):
        bad = b'XXXX' + self.good[4:]
        self._reject(bad, {'magic'})
        mutated = bytearray(self.good)
        mutated[4] = 9
        self._reject(bytes(mutated), {'handoff_header'})

    def test_corrupted_payload_and_container_crc(self):
        flipped = bytearray(self.good)
        flipped[40] ^= 0xFF
        self._reject(bytes(flipped),
                     {'handoff_payload_crc', 'handoff_container_crc',
                      'handoff_compression', 'handoff_trailing'})

    def test_crc_valid_but_illegal_reference(self):
        # A handoff whose container checksums are all valid but whose semantics
        # reference the same antecedent twice (illegal under RPB1 rules).
        illegal = Proof(((1,), (-1,)), (Step(1, 1, 1, ()),), 3)
        payload = pack_semantic(illegal)
        container = wrap_payload(payload, 999, 12345)
        self._reject(container, {'pivot', 'reference', 'resolvent'})

    def test_crc_valid_but_identity_mismatch(self):
        payload = pack_semantic(Proof(((1,), (-1,)), (Step(1, 2, 1, ()),), 3))
        container = wrap_payload(payload, len(self.raw),
                                 zlib.crc32(self.raw) ^ 0xFFFF)
        self._reject(container, {'handoff_identity'})

    def test_declared_oversize_does_not_drive_reads(self):
        # Rewrite the payload-length field to claim far beyond the slot.
        mutated = bytearray(self.good)
        struct.pack_into('<I', mutated, 8, SLOT + 10_000)
        self._reject(bytes(mutated), {'slot_budget', 'input_budget'})

    def test_declared_original_over_rpb1_budget(self):
        mutated = bytearray(self.good)
        struct.pack_into('<I', mutated, 12, (16 << 20) + 1)
        # Recompute the container CRC so integrity passes and budget is reached.
        struct.pack_into('<I', mutated, len(mutated) - 4,
                         zlib.crc32(bytes(mutated[:-4])))
        self._reject(bytes(mutated), {'input_budget'})

    def test_out_of_range_dictionary_index(self):
        from resolution_proof_blocks.handoff import BitWriter, PAYLOAD_HEAD
        writer = BitWriter()
        writer.put(4, 20)          # one dictionary entry, magnitude 5
        writer.put(0, 8)           # axiom width 1
        writer.put(0, 1)           # positive sign
        writer.put(1, 1)           # index 1 with D=1 -> out of range
        payload = PAYLOAD_HEAD.pack(1, 0, 1, 1, 1, 1, 20) + writer.finish()
        self._reject(wrap_payload(payload, 60, 123), {'range'})

    def test_future_and_duplicate_antecedents(self):
        from resolution_proof_blocks.handoff import BitWriter, PAYLOAD_HEAD

        def step_payload(left_diff, right_diff):
            writer = BitWriter()
            writer.put(4, 20)
            writer.put(0, 8)
            writer.put(0, 1)
            writer.put(0, 1)       # axiom (5,)
            writer.put(left_diff, 1)
            writer.put(right_diff, 1)
            writer.put(0, 1)       # pivot dictionary index 0
            return PAYLOAD_HEAD.pack(1, 1, 2, 1, 1, 1, 20) + writer.finish()

        # left == current (diff 0) references a not-yet-derived record.
        self._reject(wrap_payload(step_payload(0, 1), 60, 123),
                     {'range', 'reference'})
        # Both antecedents identical is illegal even though each is in range.
        self._reject(wrap_payload(step_payload(1, 1), 60, 123),
                     {'pivot', 'reference', 'resolvent'})

    def test_malformed_payload_headers_rejected(self):
        from resolution_proof_blocks.handoff import PAYLOAD_HEAD

        def head(a, s, final, entries, index_width, id_width, mag_width=20):
            return PAYLOAD_HEAD.pack(a, s, final, entries, index_width,
                                     id_width, mag_width)

        headers = [
            head(0, 0, 0, 0, 1, 1, 19),   # wrong magnitude width
            head(1, 0, 0, 0, 1, 1),       # empty dictionary with an axiom
            head(0, 0, 5, 0, 1, 1),       # final id beyond record count
            head(0, 0, 0, 0, 0, 1),       # zero index width
            head(0, 0, 0, 0, 33, 1),      # index width beyond 32
        ]
        for payload in headers:
            self._reject(wrap_payload(payload, 60, 123),
                         {'handoff_header', 'range', 'truncated'})

    def test_dictionary_beyond_u16_is_a_clean_capacity_error(self):
        # 300 axioms of 250 distinct magnitudes give 75,000 dictionary entries,
        # beyond the u16 semantic header capacity.
        axioms = []
        base = 1
        for _ in range(300):
            axioms.append(tuple(range(base, base + 250)))
            base += 250
        proof = Proof(tuple(axioms), (), 0)
        with self.assertRaisesRegex(Error, 'handoff_capacity'):
            pack_semantic(proof)


class CliHandoffTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.dir = Path(self.temp.name)
        proof = baseline_proofs()[0]
        self.source = self.dir / 'in.rpb'
        self.source.write_bytes(encoded(proof))

    def tearDown(self):
        self.temp.cleanup()

    def run_cli(self, *args, stdin=None):
        return subprocess.run(CLI + list(args), input=stdin,
                              capture_output=True, timeout=30, cwd=Path(__file__).resolve().parents[1])

    def test_file_and_stdin_roundtrip_byte_identity(self):
        handoff = self.dir / 'out.h2'
        recovered = self.dir / 'out.rpb'
        result = self.run_cli('handoff', str(self.source), '-o', str(handoff),
                              '--slot', str(SLOT))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertLessEqual(handoff.stat().st_size, SLOT)
        # Restore through a one-read stdin pipe.
        result = self.run_cli('restore', '-', '-o', str(recovered),
                              '--slot', str(SLOT), stdin=handoff.read_bytes())
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(recovered.read_bytes(), self.source.read_bytes())

    def test_verify_and_slice_on_landed_file_match_original(self):
        handoff = self.dir / 'out.h2'
        recovered = self.dir / 'landed.rpb'
        self.run_cli('handoff', str(self.source), '-o', str(handoff))
        self.run_cli('restore', str(handoff), '-o', str(recovered))
        verify = self.run_cli('verify', str(recovered))
        self.assertEqual(verify.returncode, 0, verify.stderr)
        original_slice = self.dir / 'orig.slice'
        landed_slice = self.dir / 'landed.slice'
        self.run_cli('slice', str(self.source), '1036', '-o', str(original_slice))
        self.run_cli('slice', str(recovered), '1036', '-o', str(landed_slice))
        self.assertEqual(original_slice.read_bytes(), landed_slice.read_bytes())

    def test_rejected_redelivery_preserves_then_replaces_target(self):
        target = self.dir / 'target.rpb'
        target.write_bytes(b'previous committed file')
        bad = self.dir / 'bad.h2'
        bad.write_bytes(self.source.read_bytes()[:200])  # truncated garbage
        first = self.run_cli('restore', str(bad), '-o', str(target))
        self.assertNotEqual(first.returncode, 0)
        self.assertEqual(target.read_bytes(), b'previous committed file')
        handoff = self.dir / 'good.h2'
        self.run_cli('handoff', str(self.source), '-o', str(handoff))
        second = self.run_cli('restore', str(handoff), '-o', str(target))
        self.assertEqual(second.returncode, 0, second.stderr)
        self.assertEqual(target.read_bytes(), self.source.read_bytes())

    def test_sender_rejects_invalid_input_without_artifact(self):
        bogus = self.dir / 'bogus.rpb'
        bogus.write_bytes(b'not an rpb1 package')
        out = self.dir / 'never.h2'
        result = self.run_cli('handoff', str(bogus), '-o', str(out))
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse(out.exists())

    def test_slot_budget_distinct_from_invalid_input(self):
        out = self.dir / 'tight.h2'
        too_small = self.run_cli('handoff', str(self.source), '-o', str(out),
                                 '--slot', '1024')
        self.assertEqual(too_small.returncode, 1)
        self.assertIn(b'slot_budget', too_small.stderr)
        self.assertFalse(out.exists())
        bogus = self.dir / 'bogus.rpb'
        bogus.write_bytes(b'not an rpb1 package')
        invalid = self.run_cli('handoff', str(bogus), '-o',
                               str(self.dir / 'x.h2'), '--slot', str(SLOT))
        self.assertNotIn(b'slot_budget', invalid.stderr)


if __name__ == '__main__':
    unittest.main()
