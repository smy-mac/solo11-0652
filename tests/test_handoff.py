import io
import json
import os
from pathlib import Path
import select
import signal
import subprocess
import sys
import tempfile
import unittest

from resolution_proof_blocks import Decoder, Proof, Step, encode, slice_proof
from resolution_proof_blocks.handoff import (Candidate, HandoffError, HandoffRequest,
                                            execute_handoff, plan_handoff)

ROOT = Path(__file__).resolve().parents[1]
PYTHON = sys.executable or 'python3'
BASE_CLI = [PYTHON, '-B', '-m', 'resolution_proof_blocks']
CLI = BASE_CLI + ['handoff']
ENV = {**os.environ, 'PYTHONPATH': str(ROOT)}


def pack(proof):
    stream = io.BytesIO()
    encode(proof, stream)
    return stream.getvalue()


def write_pack(path, proof):
    Path(path).write_bytes(pack(proof))


def tiny_world(directory, x=2, y=3):
    """Main with temps [x],[y], permanent [-x,-y]; short supplements."""
    main = Proof(((x,), (y,), tuple(sorted((-x, -y)))),
                 (Step(1, 3, x, (-y,)), Step(2, 4, y, ())), 5)
    main_path = Path(directory, 'main.rpb')
    write_pack(main_path, main)
    sx = Proof(((1,), (-1, x)), (Step(1, 2, 1, (x,)),), 3)
    sy = Proof(((1,), (-1, y)), (Step(1, 2, 1, (y,)),), 3)
    sx_path, sy_path = Path(directory, 'short-x.rpb'), Path(directory, 'short-y.rpb')
    write_pack(sx_path, sx)
    write_pack(sy_path, sy)
    return main_path, sx_path, sy_path, (x, y)


def request(main, out, cap, temps=((1, [('sx', 3)]), (2, [('sy', 3)])), files=None):
    files = files or {}
    candidates = {}
    temp_ids = []
    for temp, entries in temps:
        temp_ids.append(temp)
        candidates[temp] = tuple(
            Candidate(files.get(name, name if name.endswith('.rpb') else f'{name}.rpb'), did)
            for name, did in entries)
    return HandoffRequest(str(main), str(out), cap, tuple(temp_ids), candidates)


def decode_file(path):
    decoder = Decoder()
    decoder.feed(Path(path).read_bytes())
    return decoder.finish()


class HandoffMergeTests(unittest.TestCase):
    def test_full_delivery_verify_and_identical_slice(self):
        with tempfile.TemporaryDirectory() as temp:
            main, sx, sy, (x, y) = tiny_world(temp)
            out = Path(temp, 'archive.rpb')
            req = request(main, out, 1000, files={'sx': sx, 'sy': sy})
            summary = execute_handoff(req)
            self.assertEqual(summary['status'], 'verified_unsat')
            self.assertEqual(summary['bytes'], out.stat().st_size)
            proof = decode_file(out)
            self.assertEqual(proof.status, 'verified_unsat')
            self.assertEqual(proof.final, summary['final'])
            self.assertEqual([s['clause'] for s in summary['selection']], [[x], [y]])
            # The temporary unit clauses must not survive as product axioms.
            self.assertNotIn((x,), proof.axioms)
            self.assertNotIn((y,), proof.axioms)
            # Recipient slice at the product final reproduces the archive bytes.
            sliced = slice_proof(proof, proof.final)
            stream = io.BytesIO()
            encode(sliced, stream)
            self.assertEqual(stream.getvalue(), out.read_bytes())

    def test_cap_is_inclusive_and_search_continues_past_over_budget_combo(self):
        with tempfile.TemporaryDirectory() as temp:
            main, sx, sy, (x, y) = tiny_world(temp)
            out = Path(temp, 'archive.rpb')
            small_req = request(main, out, 1000, files={'sx': sx, 'sy': sy})
            plan = plan_handoff(small_req)
            size = len(plan.data)
            # Exactly at the limit is accepted.
            at_cap = request(main, out, size, files={'sx': sx, 'sy': sy})
            summary = execute_handoff(at_cap)
            self.assertEqual(summary['bytes'], size)
            # One byte below rejects with the distinguishable budget category.
            under = request(main, Path(temp, 'under.rpb'), size - 1,
                            files={'sx': sx, 'sy': sy})
            with self.assertRaises(HandoffError) as failure:
                execute_handoff(under)
            self.assertEqual(failure.exception.category, 'archive_budget')
            self.assertIn('exceed cap', failure.exception.detail)

            # A fat first candidate must not mask the small second candidate.
            chain = tuple(range(100, 141))  # 41 distinct large-ish variables
            ax = [tuple(sorted((-chain[k], chain[k + 1]))) for k in range(len(chain) - 1)]
            ax.append((chain[0],))
            steps = []
            parent = len(ax)  # positive unit axiom id
            for k in range(len(chain) - 1):
                current = len(ax) + k + 1
                steps.append(Step(parent, k + 1, chain[k], (chain[k + 1],)))
                parent = current
            fat = Proof(tuple(ax), tuple(steps), parent)
            fat_path = Path(temp, 'fat-x.rpb')
            write_pack(fat_path, fat)
            fat_id = len(ax) + len(steps)  # root derives [chain[-1]]
            # A small candidate deriving the same unit [chain[-1]] via [1] and
            # [-1, chain[-1]].
            target_unit = chain[-1]
            short_fat = Proof(((1,), (-1, target_unit)),
                              (Step(1, 2, 1, (target_unit,)),), 3)
            short_fat_path = Path(temp, 'short-unit.rpb')
            write_pack(short_fat_path, short_fat)
            # Rebuild main so temp 1 clause equals the fat root clause.
            main2 = Proof(((target_unit,), (y,), tuple(sorted((-target_unit, -y)))),
                          (Step(1, 3, target_unit, (-y,)), Step(2, 4, y, ())), 5)
            main2_path = Path(temp, 'main2.rpb')
            write_pack(main2_path, main2)
            mixed = HandoffRequest(
                str(main2_path), str(Path(temp, 'mixed.rpb')), 400, (1, 2),
                {1: (Candidate(str(fat_path), fat_id),
                     Candidate(str(short_fat_path), 3)),
                 2: (Candidate(str(sy), 3),)})
            summary = execute_handoff(mixed)
            adopted = summary['selection'][0]['supplement']
            self.assertTrue(adopted.endswith('short-unit.rpb'), summary['selection'])
            self.assertLessEqual(summary['bytes'], 400)

    def test_unmarked_duplicate_clause_cannot_remain_permanent(self):
        with tempfile.TemporaryDirectory() as temp:
            x, y = 2, 3
            main = Proof(
                ((x,), (y,), tuple(sorted((-x, -y))), (x,)),
                (Step(4, 3, x, (-y,)), Step(2, 5, y, ())), 6)
            main_path = Path(temp, 'main-dup.rpb')
            write_pack(main_path, main)
            sx = Path(temp, 'sx.rpb')
            sy = Path(temp, 'sy.rpb')
            write_pack(sx, Proof(((1,), (-1, x)), (Step(1, 2, 1, (x,)),), 3))
            write_pack(sy, Proof(((1,), (-1, y)), (Step(1, 2, 1, (y,)),), 3))
            out = Path(temp, 'dup-out.rpb')
            summary = execute_handoff(HandoffRequest(
                str(main_path), str(out), 1000, (1, 2),
                {1: (Candidate(str(sx), 3),), 2: (Candidate(str(sy), 3),)}))
            proof = decode_file(out)
            self.assertEqual(proof.status, 'verified_unsat')
            self.assertNotIn((x,), proof.axioms)
            self.assertNotIn((y,), proof.axioms)
            self.assertEqual(summary['bytes'], out.stat().st_size)

    def test_circular_candidate_is_not_redeemable(self):
        with tempfile.TemporaryDirectory() as temp:
            main, sx, sy, (x, y) = tiny_world(temp)
            circ = Proof(((x,), (1,), (-x, 1), (-1, x)),
                         (Step(1, 3, x, (1,)), Step(5, 4, 1, (x,))), 6)
            circ_path = Path(temp, 'circ.rpb')
            write_pack(circ_path, circ)
            out = Path(temp, 'circ-out.rpb')
            req = HandoffRequest(
                str(main), str(out), 1000, (1, 2),
                {1: (Candidate(str(circ_path), 6),), 2: (Candidate(str(sy), 3),)})
            with self.assertRaises(HandoffError) as failure:
                execute_handoff(req)
            self.assertEqual(failure.exception.category, 'no_redeemable')
            self.assertIn('temporary_dependency', failure.exception.detail)
            self.assertFalse(out.exists())
            # The same circular file as an extra unused candidate is filtered,
            # while a valid combo still delivers identical bytes.
            good = request(main, Path(temp, 'good.rpb'), 1000, files={'sx': sx, 'sy': sy})
            good_summary = execute_handoff(good)
            extra = HandoffRequest(
                str(main), Path(temp, 'good-extra.rpb').as_posix(), 1000, (1, 2),
                {1: (Candidate(str(sx), 3), Candidate(str(circ_path), 6)),
                 2: (Candidate(str(sy), 3),)})
            extra_summary = execute_handoff(extra)
            self.assertEqual(extra_summary['sha256'], good_summary['sha256'])

    def test_clause_mismatch_and_bad_candidate_id(self):
        with tempfile.TemporaryDirectory() as temp:
            main, sx, sy, (x, y) = tiny_world(temp)
            wrong_path = Path(temp, 'wrong.rpb')
            write_pack(wrong_path,
                       Proof(((1,), (-1, 999)), (Step(1, 2, 1, (999,)),), 3))
            req = HandoffRequest(
                str(main), Path(temp, 'mismatch.rpb').as_posix(), 1000, (1, 2),
                {1: (Candidate(str(wrong_path), 3),), 2: (Candidate(str(sy), 3),)})
            with self.assertRaises(HandoffError) as failure:
                execute_handoff(req)
            self.assertEqual(failure.exception.category, 'no_redeemable')
            self.assertIn('clause_mismatch', failure.exception.detail)
            req_id = HandoffRequest(
                str(main), Path(temp, 'badid.rpb').as_posix(), 1000, (1, 2),
                {1: (Candidate(str(sx), 1),), 2: (Candidate(str(sy), 3),)})
            with self.assertRaises(HandoffError) as failure:
                execute_handoff(req_id)
            self.assertEqual(failure.exception.category, 'candidate_reference')
            self.assertEqual(failure.exception.input, str(sx))

    def test_corrupt_and_truncated_unused_candidates_reject_with_offsets(self):
        with tempfile.TemporaryDirectory() as temp:
            main, sx, sy, (x, y) = tiny_world(temp)
            good_bytes = sx.read_bytes()
            corrupt = bytearray(good_bytes)
            corrupt[28] ^= 0xFF
            bad_path = Path(temp, 'bad-corrupt.rpb')
            bad_path.write_bytes(bytes(corrupt))
            trunc_path = Path(temp, 'bad-trunc.rpb')
            trunc_path.write_bytes(good_bytes[:-5])
            target = Path(temp, 'out.rpb')
            target.write_bytes(b'old-archive')
            req = HandoffRequest(
                str(main), str(target), 1000, (1, 2),
                {1: (Candidate(str(sx), 3), Candidate(str(bad_path), 3)),
                 2: (Candidate(str(sy), 3),)})
            with self.assertRaises(HandoffError) as failure:
                execute_handoff(req)
            self.assertEqual(failure.exception.category, 'block_crc')
            self.assertEqual(failure.exception.input, str(bad_path))
            self.assertIsInstance(failure.exception.offset, int)
            self.assertEqual(target.read_bytes(), b'old-archive')

            req_trunc = HandoffRequest(
                str(main), Path(temp, 'trunc-out.rpb').as_posix(), 1000, (1, 2),
                {1: (Candidate(str(trunc_path), 3),), 2: (Candidate(str(sy), 3),)})
            with self.assertRaises(HandoffError) as failure:
                execute_handoff(req_trunc)
            self.assertEqual(failure.exception.category, 'truncated')
            self.assertEqual(failure.exception.input, str(trunc_path))
            self.assertEqual(failure.exception.offset, len(good_bytes) - 5)
            self.assertFalse(Path(temp, 'trunc-out.rpb').exists())

    def test_output_cannot_be_an_input(self):
        with tempfile.TemporaryDirectory() as temp:
            main, sx, sy, _ = tiny_world(temp)
            req = HandoffRequest(
                str(main), str(main), 1000, (1, 2),
                {1: (Candidate(str(sx), 3),), 2: (Candidate(str(sy), 3),)})
            with self.assertRaises(HandoffError) as failure:
                execute_handoff(req)
            self.assertEqual(failure.exception.category, 'same_inode')
            self.assertEqual(main.read_bytes()[:4], b'RPB1')

    def test_deterministic_bytes_and_request_limits(self):
        with tempfile.TemporaryDirectory() as temp:
            main, sx, sy, _ = tiny_world(temp)
            r1 = request(main, Path(temp, 'a.rpb'), 1000, files={'sx': sx, 'sy': sy})
            r2 = request(main, Path(temp, 'b.rpb'), 1000, files={'sx': sx, 'sy': sy})
            s1 = execute_handoff(r1)
            s2 = execute_handoff(r2)
            self.assertEqual(s1['sha256'], s2['sha256'])
            self.assertEqual(Path(temp, 'a.rpb').read_bytes(),
                             Path(temp, 'b.rpb').read_bytes())
            bad = HandoffRequest(str(main), Path(temp, 'c.rpb').as_posix(), -1, (1,), {})
            with self.assertRaises(HandoffError) as failure:
                plan_handoff(bad)
            self.assertEqual(failure.exception.category, 'request')
            six = tuple(range(1, 7))
            bad_temps = HandoffRequest(str(main), Path(temp, 'c.rpb').as_posix(), 1000,
                                        six, {t: () for t in six})
            with self.assertRaises(HandoffError):
                plan_handoff(bad_temps)  # main only has 3 axioms -> not an axiom ID

    def test_one_supplement_file_two_roots_share_one_derivation(self):
        with tempfile.TemporaryDirectory() as temp:
            x, y, z = 20, 30, 40
            main = Proof(((x,), (y,), tuple(sorted((-x, -y)))),
                         (Step(1, 3, x, (-y,)), Step(2, 4, y, ())), 5)
            main_path = Path(temp, 'main.rpb')
            write_pack(main_path, main)
            # One supplement with a shared intermediate [z] and two roots
            # deriving [x] (step 7) and [y] (step 8).
            shared = Proof(
                ((1,), (-1, z), (-z, x), (-z, y)),
                (Step(1, 2, 1, (z,)),       # id5: [z]
                 Step(5, 3, z, (x,)),       # id6: [x]
                 Step(5, 4, z, (y,))),      # id7: [y]
                7)
            shared_path = Path(temp, 'shared.rpb')
            write_pack(shared_path, shared)
            out = Path(temp, 'shared-out.rpb')
            summary = execute_handoff(HandoffRequest(
                str(main_path), str(out), 2000, (1, 2),
                {1: (Candidate(str(shared_path), 6),),
                 2: (Candidate(str(shared_path), 7),)}))
            proof = decode_file(out)
            self.assertEqual(proof.status, 'verified_unsat')
            # 5 unique axiom clauses (permanent + 4 supplement axioms),
            # 3 supplement steps + 2 main steps.
            self.assertEqual((summary['A'], summary['S']), (5, 5))
            self.assertEqual(sum(1 for step in proof.steps if step.clause == (z,)), 1)
            self.assertEqual(sum(1 for step in proof.steps if step.clause == (x,)), 1)
            self.assertEqual(sum(1 for step in proof.steps if step.clause == (y,)), 1)
            sliced = slice_proof(proof, proof.final)
            stream = io.BytesIO()
            encode(sliced, stream)
            self.assertEqual(stream.getvalue(), out.read_bytes())


class HandoffCliTests(unittest.TestCase):
    def run_cli(self, args, **kw):
        return subprocess.run(CLI + args, capture_output=True, timeout=30,
                              cwd=str(ROOT), env=ENV, **kw)

    def run_base(self, args, **kw):
        return subprocess.run(BASE_CLI + args, capture_output=True, timeout=30,
                              cwd=str(ROOT), env=ENV, **kw)

    def test_cli_success_verify_slice_and_rerun(self):
        with tempfile.TemporaryDirectory() as temp:
            main, sx, sy, (x, y) = tiny_world(temp)
            out = Path(temp, 'cli.rpb')
            args = [str(main), '-o', str(out), '--cap', '1000',
                    '--temp', '1', '--temp', '2',
                    '--candidate', '1', str(sx), '3',
                    '--candidate', '2', str(sy), '3']
            result = self.run_cli(args)
            self.assertEqual(result.returncode, 0, result.stderr)
            summary = json.loads(result.stdout)
            self.assertEqual(summary['status'], 'verified_unsat')
            verify = self.run_base(['verify', str(out)])
            self.assertEqual(verify.returncode, 0, verify.stderr)
            self.assertEqual(json.loads(verify.stdout)['status'], 'verified_unsat')
            sliced = Path(temp, 'cli.slice.rpb')
            slice_run = self.run_base(['slice', str(out), str(summary['final']),
                                       '-o', str(sliced)])
            self.assertEqual(slice_run.returncode, 0, slice_run.stderr)
            self.assertEqual(sliced.read_bytes(), out.read_bytes())
            # Re-running to the same target stays byte-stable.
            again = self.run_cli(args)
            self.assertEqual(again.returncode, 0, again.stderr)
            self.assertEqual(json.loads(again.stdout)['sha256'], summary['sha256'])

    def test_cli_corrupt_candidate_names_input_and_fails(self):
        with tempfile.TemporaryDirectory() as temp:
            main, sx, sy, _ = tiny_world(temp)
            bad = Path(temp, 'broken.rpb')
            raw = bytearray(sx.read_bytes())
            raw[28] ^= 0xFF  # first axiom-block payload byte -> block CRC failure
            bad.write_bytes(bytes(raw))
            out = Path(temp, 'should-not-exist.rpb')
            result = self.run_cli([str(main), '-o', str(out), '--cap', '1000',
                                   '--temp', '1', '--temp', '2',
                                   '--candidate', '1', str(sx), '3',
                                   '--candidate', '1', str(bad), '3',
                                   '--candidate', '2', str(sy), '3'])
            self.assertEqual(result.returncode, 1)
            err = result.stderr.decode()
            self.assertIn('handoff rejected: block_crc', err)
            self.assertIn('broken.rpb', err)
            self.assertRegex(err, r'at byte \d+')
            self.assertFalse(out.exists())

    def test_same_target_lock_contention(self):
        with tempfile.TemporaryDirectory() as temp:
            main, sx, sy, _ = tiny_world(temp)
            target = Path(temp, 'contend.rpb')
            driver = '''
import os, select, sys
from resolution_proof_blocks.handoff import Candidate, HandoffRequest, execute_handoff
main, out, sx, sy = sys.argv[1:5]
req = HandoffRequest(main, out, 1000, (1, 2), {
    1: (Candidate(sx, 3),), 2: (Candidate(sy, 3),)})
def barrier():
    os.write(1, b"ready\\n")
    if not select.select([0], [], [], 20)[0]:
        raise TimeoutError("barrier")
    assert os.read(0, 1) == b"g"
execute_handoff(req, _before_replace=barrier)
os.write(1, b"done\\n")
'''
            gate_r, gate_w = os.pipe()
            child = subprocess.Popen([PYTHON, '-B', '-c', driver,
                                      str(main), str(target), str(sx), str(sy)],
                                     stdin=gate_r, stdout=subprocess.PIPE,
                                     stderr=subprocess.PIPE, cwd=str(ROOT), env=ENV)
            os.close(gate_r)
            try:
                ready = child.stdout.readline()
                self.assertEqual(ready, b'ready\n')
                contender = self.run_cli([str(main), '-o', str(target), '--cap', '1000',
                                          '--temp', '1', '--temp', '2',
                                          '--candidate', '1', str(sx), '3',
                                          '--candidate', '2', str(sy), '3'])
                self.assertEqual(contender.returncode, 1)
                self.assertEqual(contender.stderr.strip(), b'busy')
                self.assertFalse(target.exists())
                os.write(gate_w, b'g')
                out_line = child.stdout.readline()
                self.assertEqual(out_line, b'done\n')
                _, err = child.communicate(timeout=20)
                self.assertEqual(child.returncode, 0, err)
                self.assertTrue(target.exists())
                verify = self.run_base(['verify', str(target)])
                self.assertEqual(verify.returncode, 0, verify.stderr)
            finally:
                os.close(gate_w)
                if child.poll() is None:
                    child.kill()
                    child.communicate()


if __name__ == '__main__':
    unittest.main()
