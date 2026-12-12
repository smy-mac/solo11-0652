#!/usr/bin/env python3
"""Executable handoff regression for the RPB1 temporary-axiom archive entry.

Reproduces the seed-52763, 12-baseline-certificate handoff campaign from the
task specification:

* For each seed certificate, the first two chains contribute the positive
  unit clauses [x] and [y] obtained just before their terminal negative-unit
  resolution.  A fresh main RPB1 uses [x], [y] as marked temporary axioms and
  [-x,-y] as the single permanent axiom, resolving to the empty clause in
  two steps.
* Each chain supplies one LONG supplement (the exact seed chain slice at the
  [x]/[y]-producing step) and one SHORT supplement deriving the unit from
  [1] and [-1,x] / [-1,y].  Long candidates are listed before short ones.
* The full list, both long/short removals, the long-only cap rejection, a
  corrupted unadopted candidate, and a candidate that depends on a temporary
  clause are exercised; rejected runs preserve or omit the target, and valid
  re-submissions are re-verified and sliced by the stock CLI.
* Warmup once, then three independent clean rounds.  Every handoff is a
  separate sequential subprocess measured one交接 at a time under fixed
  2 CPU / 2048 MiB / 128 PID child limits.  The largest cap-2400 product
  byte count over the three measured rounds is reported.
* Same-target lock contention is verified with a barrier-held library
  process plus the real CLI, and with a direct two-CLI race.

Standard library plus the repository package only; offline.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import time
import traceback

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / 'tests'), str(ROOT / 'tools')]

import resolution_proof_blocks  # noqa: E402
from resolution_proof_blocks import Proof, Step, encode  # noqa: E402
from resolution_proof_blocks.transport import read_text  # noqa: E402
from oracle import inspect_pack, interpret  # noqa: E402
from verify_baseline import make_inputs, SEED  # noqa: E402

PYTHON = sys.executable or 'python3'
BASE_CLI = [PYTHON, '-B', '-m', 'resolution_proof_blocks']
HANDOFF_CLI = BASE_CLI + ['handoff']
CHILD_ENV = {**os.environ, 'PYTHONPATH': str(ROOT)}
CAP = 2400
LONG_X_ID = 648  # seed layout: chain 0, step producing [chain0[-1]]
LONG_Y_ID = 777  # seed layout: chain 1, step producing [chain1[-1]]

DRIVER_CODE = r'''
import os, select, sys
from resolution_proof_blocks.handoff import Candidate, HandoffRequest, execute_handoff
main, out, sx, sy = sys.argv[1:5]
req = HandoffRequest(main, out, 2400, (1, 2), {
    1: (Candidate(sx, 3),), 2: (Candidate(sy, 3),)})
def barrier():
    os.write(1, b"ready\n")
    if not select.select([0], [], [], 60)[0]:
        raise TimeoutError("contention barrier timeout")
    if os.read(0, 1) != b"g":
        raise RuntimeError("bad gate byte")
execute_handoff(req, _before_replace=barrier)
os.write(1, b"done\n")
'''


class Campaign:
    def __init__(self, args):
        self.args = args
        self.failures = []
        self.checks_total = 0
        self.products = []
        self.rejections = []

    def check(self, condition, name, detail=''):
        self.checks_total += 1
        if condition:
            print(f'    ok   {name}', flush=True)
        else:
            self.failures.append({'check': name, 'detail': str(detail)[:2000]})
            print(f'    FAIL {name} :: {detail}', flush=True)

    # ---- subprocess plumbing -------------------------------------------------
    def preexec_limits(self):
        cpu_count = self.args.cpu
        mem_bytes = self.args.mem_mib * 1024 * 1024
        pids = self.args.pids
        no_limits = self.args.no_rlimits

        def apply():
            if no_limits:
                return
            try:
                allowed = sorted(os.sched_getaffinity(0))
                os.sched_setaffinity(0, allowed[:max(1, min(cpu_count, len(allowed)))])
            except (OSError, AttributeError):
                pass
            try:
                resource.setrlimit(resource.RLIMIT_AS, (mem_bytes, mem_bytes))
            except (ValueError, OSError):
                pass
            try:
                resource.setrlimit(resource.RLIMIT_NPROC, (pids, pids))
            except (ValueError, OSError):
                pass
        return apply

    def run(self, argv, timeout=180, stdin=None):
        started = time.monotonic()
        proc = subprocess.run(argv, input=stdin, capture_output=True, timeout=timeout,
                              cwd=str(ROOT), env=CHILD_ENV,
                              preexec_fn=None if self.args.no_rlimits else self.preexec_limits())
        return {
            'argv': [str(a) for a in argv],
            'rc': proc.returncode,
            'stdout': proc.stdout.decode('utf-8', 'replace'),
            'stderr': proc.stderr.decode('utf-8', 'replace'),
            'elapsed_ms': round((time.monotonic() - started) * 1000),
        }

    def cli_verify(self, path):
        rec = self.run(BASE_CLI + ['verify', str(path)], timeout=60)
        summary = None
        try:
            summary = json.loads(rec['stdout'])
        except json.JSONDecodeError:
            pass
        return rec, summary

    def cli_slice(self, pack, final_id, out_path):
        return self.run(BASE_CLI + ['slice', str(pack), str(final_id), '-o', str(out_path)],
                        timeout=120)

    def handoff(self, cert, scenario, d, out_name, cap, temp_candidates, timeout=240):
        args = HANDOFF_CLI + [str(d / 'main.rpb'), '-o', str(d / out_name),
                              '--cap', str(cap)]
        for temp_id, _entries in temp_candidates:
            args += ['--temp', str(temp_id)]
        for temp_id, entries in temp_candidates:
            for file_name, derived in entries:
                args += ['--candidate', str(temp_id), str(d / file_name), str(derived)]
        rec = self.run(args, timeout=timeout)
        record = {'round': None, 'cert': cert, 'scenario': scenario, 'cap': cap,
                  'out': str(d / out_name), 'rc': rec['rc'],
                  'elapsed_ms': rec['elapsed_ms'], 'argv': rec['argv'],
                  'stderr': rec['stderr'].strip(), 'stdout': rec['stdout'].strip()}
        out_path = d / out_name
        if out_path.exists():
            raw = out_path.read_bytes()
            record['bytes'] = len(raw)
            record['sha256'] = hashlib.sha256(raw).hexdigest()
        try:
            record['summary'] = json.loads(rec['stdout']) if rec['stdout'].strip() else None
        except json.JSONDecodeError:
            record['summary'] = None
        if rec['rc'] == 0 and record.get('summary'):
            self.products.append(record)
        else:
            self.rejections.append(record)
        return record

    # ---- fixture generation ---------------------------------------------------
    def build_cert(self, index, d, seed_inputs):
        d.mkdir(parents=True, exist_ok=True)
        rows, text, _selected, _reduced, _state = seed_inputs[index]
        (d / 'baseline.jsonl').write_bytes(text)
        enc = self.run(BASE_CLI + ['encode', str(d / 'baseline.jsonl'),
                                   '-o', str(d / 'baseline.rpb')], timeout=120)
        self.check(enc['rc'] == 0, f'c{index} baseline encode', enc['stderr'])
        sx_slice = self.cli_slice(d / 'baseline.rpb', LONG_X_ID, d / 'long-x.rpb')
        sy_slice = self.cli_slice(d / 'baseline.rpb', LONG_Y_ID, d / 'long-y.rpb')
        self.check(sx_slice['rc'] == 0, f'c{index} slice long-x@{LONG_X_ID}', sx_slice['stderr'])
        self.check(sy_slice['rc'] == 0, f'c{index} slice long-y@{LONG_Y_ID}', sy_slice['stderr'])

        lx = DecoderProof(d / 'long-x.rpb')
        ly = DecoderProof(d / 'long-y.rpb')
        self.check(lx is not None and lx.final == len(lx.axioms) + len(lx.steps)
                   and lx.final > len(lx.axioms)
                   and len(lx.steps[-1].clause) == 1,
                   f'c{index} long-x ends at the [x] derived unit (final {lx.final if lx else "?"})')
        self.check(ly is not None and ly.final == len(ly.axioms) + len(ly.steps)
                   and ly.final > len(ly.axioms)
                   and len(ly.steps[-1].clause) == 1,
                   f'c{index} long-y ends at the [y] derived unit (final {ly.final if ly else "?"})')
        x = lx.steps[-1].clause[0]
        y = ly.steps[-1].clause[0]
        long_x_id, long_y_id = lx.final, ly.final
        lx_start = lx.axioms[-1]  # chain start positive unit survives as last axiom
        ly_start = ly.axioms[-1]

        write_pack(d / 'short-x.rpb',
                   Proof(((1,), (-1, x)), (Step(1, 2, 1, (x,)),), 3))
        write_pack(d / 'short-y.rpb',
                   Proof(((1,), (-1, y)), (Step(1, 2, 1, (y,)),), 3))
        main = Proof(((x,), (y,), tuple(sorted((-x, -y)))),
                     (Step(1, 3, x, (-y,)), Step(2, 4, y, ())), 5)
        write_pack(d / 'main.rpb', main)
        mv, ms = self.cli_verify(d / 'main.rpb')
        self.check(mv['rc'] == 0 and ms and ms.get('status') == 'verified_unsat',
                   f'c{index} main certificate verified_unsat', mv['stderr'])

        # Circular candidate: derives [x] through a chain whose dependency
        # closure includes an axiom with clause [x] itself.
        circ = Proof(((x,), (1,), (-x, 1), (-1, x)),
                     (Step(1, 3, x, (1,)), Step(5, 4, 1, (x,))), 6)
        write_pack(d / 'circ-x.rpb', circ)

        short_x_bytes = (d / 'short-x.rpb').read_bytes()
        corrupt = bytearray(short_x_bytes)
        corrupt[28] ^= 0xFF  # first axiom-block payload byte -> block CRC mismatch
        (d / 'cand-bad.rpb').write_bytes(bytes(corrupt))
        (d / 'cand-trunc.rpb').write_bytes(short_x_bytes[:-5])

        meta = {'cert': index, 'x': x, 'y': y,
                'long_x_id': long_x_id, 'long_y_id': long_y_id,
                'lx_start': list(lx_start), 'ly_start': list(ly_start),
                'short_x_len': len(short_x_bytes),
                'corrupt_offset_expected': 33}
        (d / 'meta.json').write_text(json.dumps(meta, indent=2) + '\n')
        return meta

    # ---- recipient verification of a delivered archive ------------------------
    def verify_delivery(self, ctx, rec, expected_sel, must_have=(), must_not_have=(),
                       identical_to=None):
        d = Path(ctx['dir'])
        out = Path(rec['out'])
        tag = f"c{ctx['cert']}/{rec['scenario']}"
        self.check(rec['rc'] == 0 and rec.get('summary') is not None,
                   f'{tag} handoff succeeded', rec['stderr'][:400])
        if rec['rc'] != 0:
            return False
        summary = rec['summary']
        self.check(summary.get('status') == 'verified_unsat', f'{tag} summary status',
                   summary)
        self.check(rec.get('bytes') == summary.get('bytes') == out.stat().st_size,
                   f'{tag} measured bytes match published file',
                   f"record={rec.get('bytes')} summary={summary.get('bytes')} disk={out.stat().st_size}")
        self.check(summary.get('bytes', 0) <= CAP if rec['cap'] == CAP else True,
                   f'{tag} within cap {rec["cap"]}', summary.get('bytes'))
        sel = [(s['temp_id'], Path(s['supplement']).name, s['derived_id'])
               for s in summary['selection']]
        self.check(sel == expected_sel, f'{tag} adopted selection {expected_sel}',
                   f'got {sel}')

        verify_rec, verify_sum = self.cli_verify(out)
        self.check(verify_rec['rc'] == 0 and verify_sum and
                   verify_sum.get('status') == 'verified_unsat',
                   f'{tag} stock verify -> verified_unsat', verify_rec['stderr'])
        self.check(verify_sum and verify_sum.get('final') == summary['final']
                   and verify_sum.get('A') == summary['A']
                   and verify_sum.get('S') == summary['S'],
                   f'{tag} verify counts/final agree', verify_rec['stdout'])

        slice_path = d / f"{rec['scenario']}.slice.rpb"
        sl = self.cli_slice(out, summary['final'], slice_path)
        self.check(sl['rc'] == 0, f'{tag} stock slice at final {summary["final"]}', sl['stderr'])
        if sl['rc'] != 0:
            return False
        sv_rec, sv_sum = self.cli_verify(slice_path)
        self.check(sv_rec['rc'] == 0 and sv_sum and
                   sv_sum.get('status') == 'verified_unsat',
                   f'{tag} sliced proof verifies', sv_rec['stderr'])
        product_bytes = out.read_bytes()
        slice_bytes = slice_path.read_bytes()
        self.check(slice_bytes == product_bytes,
                   f'{tag} final-ID slice is the complete identical dependency proof',
                   f'slice={len(slice_bytes)} product={len(product_bytes)}')
        try:
            rows = inspect_pack(slice_bytes)
            self.check(interpret(rows) == 'verified_unsat', f'{tag} oracle interprets slice')
            axiom_clauses = {tuple(row[2]) for row in rows[1:] if row[0] == 'axiom'}
            for clause in must_have:
                self.check(tuple(clause) in axiom_clauses,
                           f'{tag} slice retains required axiom {list(clause)}')
            for clause in must_not_have:
                self.check(tuple(clause) not in axiom_clauses,
                           f'{tag} slice excludes forbidden axiom {list(clause)}')
            ctx.setdefault('axiom_sets', {})[rec['scenario']] = [list(c) for c in axiom_clauses]
        except Exception as exc:  # noqa: BLE001
            self.check(False, f'{tag} oracle inspect slice', traceback.format_exc()[:800])
        if identical_to is not None:
            other = Path(identical_to)
            self.check(other.exists() and other.read_bytes() == product_bytes,
                       f'{tag} bytes identical to {other.name}')
        return True

    # ---- per-cert campaign ----------------------------------------------------
    def run_cert(self, round_name, cert_index, seed_inputs):
        d = self.round_dir(round_name) / f'cert-{cert_index:02d}'
        ctx = {'round': round_name, 'cert': cert_index, 'dir': d}
        try:
            meta = self.build_cert(cert_index, d, seed_inputs)
        except Exception:  # noqa: BLE001
            self.failures.append({'check': f'c{cert_index} fixture build',
                                  'detail': traceback.format_exc()[:2000]})
            return ctx
        x, y = meta['x'], meta['y']
        lxid, lyid = meta['long_x_id'], meta['long_y_id']
        lx_start, ly_start = meta['lx_start'], meta['ly_start']
        perm = tuple(sorted((-x, -y)))
        unit_x, unit_y = (x,), (y,)
        short_x_ax = {(1,), (-1, x)}
        short_y_ax = {(1,), (-1, y)}

        print(f'  [round={round_name} cert={cert_index}] x={x} y={y} '
              f'long_ids=({lxid},{lyid})', flush=True)

        # 1) Full list, long before short for both temps.  Deterministic first
        #    fitting combo is (long-x, short-y).
        full = self.handoff(cert_index, 'full', d, 'full.rpb', CAP, [
            (1, [('long-x.rpb', lxid), ('short-x.rpb', 3)]),
            (2, [('long-y.rpb', lyid), ('short-y.rpb', 3)]),
        ])
        full_ok = self.verify_delivery(
            ctx, full,
            [(1, 'long-x.rpb', lxid), (2, 'short-y.rpb', 3)],
            must_have=[perm, lx_start, (1,), (-1, y)],
            must_not_have=[unit_x, unit_y, (-1, x), ly_start])
        full_sha = full.get('sha256')

        # 1b) Exact same command re-submitted to the same target -> stable bytes.
        rerun = self.handoff(cert_index, 'full-rerun', d, 'full.rpb', CAP, [
            (1, [('long-x.rpb', lxid), ('short-x.rpb', 3)]),
            (2, [('long-y.rpb', lyid), ('short-y.rpb', 3)]),
        ])
        self.check(rerun['rc'] == 0 and rerun.get('sha256') == full_sha,
                   f'c{cert_index} exact re-run to same target is byte-stable',
                   rerun['stderr'][:300])

        # 2) Remove short-y: only long-y for temp 2 -> (short-x, long-y).
        mix_sx_ly = self.handoff(cert_index, 'mix-shortx-longy', d,
                                 'mix-sx-ly.rpb', CAP, [
            (1, [('long-x.rpb', lxid), ('short-x.rpb', 3)]),
            (2, [('long-y.rpb', lyid)]),
        ])
        self.verify_delivery(
            ctx, mix_sx_ly,
            [(1, 'short-x.rpb', 3), (2, 'long-y.rpb', lyid)],
            must_have=[perm, ly_start, (1,), (-1, x)],
            must_not_have=[unit_x, unit_y, (-1, y), lx_start])

        # 3) Remove short-x: only long-x for temp 1 -> (long-x, short-y), same
        #    combo as the full run -> identical bytes.
        mix_lx_sy = self.handoff(cert_index, 'mix-longx-shorty', d,
                                  'mix-lx-sy.rpb', CAP, [
            (1, [('long-x.rpb', lxid)]),
            (2, [('long-y.rpb', lyid), ('short-y.rpb', 3)]),
        ])
        self.verify_delivery(
            ctx, mix_lx_sy,
            [(1, 'long-x.rpb', lxid), (2, 'short-y.rpb', 3)],
            must_have=[perm, lx_start, (1,), (-1, y)],
            must_not_have=[unit_x, unit_y, (-1, x), ly_start],
            identical_to=d / 'full.rpb')

        # 4) Only the two longs under the 2400 cap -> distinguishable budget
        #    rejection and no target.
        ll_out = d / 'longlong.rpb'
        if ll_out.exists():
            ll_out.unlink()
        ll = self.handoff(cert_index, 'long-only-cap2400', d, 'longlong.rpb', CAP, [
            (1, [('long-x.rpb', lxid)]), (2, [('long-y.rpb', lyid)])])
        self.check(ll['rc'] == 1 and 'archive_budget' in ll['stderr']
                    and 'exceed cap' in ll['stderr'],
                    f'c{cert_index} long-long rejected as archive_budget', ll['stderr'][:400])
        self.check(not ll_out.exists(), f'c{cert_index} rejected long-long target absent')

        # 5) Positive control: same redeemable long-long combo with a large cap.
        ll_big = self.handoff(cert_index, 'long-only-cap20000', d,
                              'longlong-big.rpb', 20000, [
            (1, [('long-x.rpb', lxid)]), (2, [('long-y.rpb', lyid)])])
        self.verify_delivery(ctx, ll_big,
                              [(1, 'long-x.rpb', lxid), (2, 'long-y.rpb', lyid)],
                              must_have=[lx_start, ly_start],
                              must_not_have=[unit_x, unit_y])

        # 6) Corrupted UNADOPTED third candidate; output is a pre-existing
        #    preserved archive that must survive the rejection.
        preserve = d / 'preserve.rpb'
        marker = b'preserved-original-archive-bytes'
        preserve.write_bytes(marker)
        corrupt_args = [
            (1, [('long-x.rpb', lxid), ('short-x.rpb', 3), ('cand-bad.rpb', 3)]),
            (2, [('long-y.rpb', lyid), ('short-y.rpb', 3)])]
        corrupt_rec = self.handoff(cert_index, 'corrupt-unadopted-preserve', d,
                                   'preserve.rpb', CAP, corrupt_args)
        self.check(corrupt_rec['rc'] == 1 and 'block_crc' in corrupt_rec['stderr']
                   and 'cand-bad.rpb' in corrupt_rec['stderr']
                   and 'at byte ' in corrupt_rec['stderr'],
                   f'c{cert_index} corrupt unadopted candidate rejected with input+offset',
                   corrupt_rec['stderr'][:500])
        self.check(preserve.read_bytes() == marker,
                   f'c{cert_index} pre-existing archive untouched after failure')
        corrupt_absent = d / 'corrupt-out.rpb'
        if corrupt_absent.exists():
            corrupt_absent.unlink()
        corrupt_rec2 = self.handoff(cert_index, 'corrupt-unadopted-absent', d,
                                    'corrupt-out.rpb', CAP, corrupt_args)
        self.check(corrupt_rec2['rc'] == 1 and 'cand-bad.rpb' in corrupt_rec2['stderr'],
                   f'c{cert_index} corrupt request fails with absent target',
                   corrupt_rec2['stderr'][:300])
        self.check(not corrupt_absent.exists(),
                   f'c{cert_index} target stays absent after corrupt rejection')

        # 6b) Fix the input in place and re-submit the same request shape.
        shutil.copyfile(d / 'short-x.rpb', d / 'cand-bad.rpb')
        retry = self.handoff(cert_index, 'corrupt-fixed-rerun', d, 'retry.rpb', CAP,
                             corrupt_args)
        self.verify_delivery(
            ctx, retry,
            [(1, 'long-x.rpb', lxid), (2, 'short-y.rpb', 3)],
            must_have=[perm, lx_start, (1,), (-1, y)],
            must_not_have=[unit_x, unit_y, (-1, x), ly_start],
            identical_to=d / 'full.rpb')

        # 7) Truncated candidate through the entry (offset is the cut length).
        trunc_out = d / 'trunc-out.rpb'
        if trunc_out.exists():
            trunc_out.unlink()
        trunc = self.handoff(cert_index, 'truncated-candidate', d, 'trunc-out.rpb', CAP, [
            (1, [('cand-trunc.rpb', 3)]), (2, [('short-y.rpb', 3)])])
        expected_off = meta['short_x_len'] - 5
        self.check(trunc['rc'] == 1 and 'truncated' in trunc['stderr']
                   and 'cand-trunc.rpb' in trunc['stderr']
                   and f'at byte {expected_off}' in trunc['stderr'],
                   f'c{cert_index} truncated candidate rejected at byte {expected_off}',
                   trunc['stderr'][:400])
        self.check(not trunc_out.exists(), f'c{cert_index} trunc target absent')

        # 8) Circular candidate is not redeemable -> no_redeemable boundary.
        circ_out = d / 'circular.rpb'
        if circ_out.exists():
            circ_out.unlink()
        circ = self.handoff(cert_index, 'circular-candidate', d, 'circular.rpb', CAP, [
            (1, [('circ-x.rpb', 6)]), (2, [('short-y.rpb', 3)])])
        self.check(circ['rc'] == 1 and 'no_redeemable' in circ['stderr']
                   and 'temporary_dependency' in circ['stderr']
                   and 'circ-x.rpb' in circ['stderr'],
                   f'c{cert_index} circular candidate -> no_redeemable', circ['stderr'][:500])
        self.check(not circ_out.exists(), f'c{cert_index} circular target absent')

        # 8b) Valid input re-submission to the same target path.
        circ_fixed = self.handoff(cert_index, 'circular-valid-rerun', d, 'circular.rpb', CAP, [
            (1, [('long-x.rpb', lxid), ('short-x.rpb', 3)]),
            (2, [('long-y.rpb', lyid), ('short-y.rpb', 3)])])
        self.verify_delivery(
            ctx, circ_fixed,
            [(1, 'long-x.rpb', lxid), (2, 'short-y.rpb', 3)],
            must_have=[perm, lx_start, (1,), (-1, y)],
            must_not_have=[unit_x, unit_y, (-1, x), ly_start],
            identical_to=d / 'full.rpb')
        ctx['full_sha'] = full_sha
        return ctx

    # ---- contention -----------------------------------------------------------
    def contention(self, round_name, cert_index=0):
        d = self.round_dir(round_name) / f'cert-{cert_index:02d}'
        target = d / 'contend.rpb'
        if target.exists():
            target.unlink()
        result = {'round': round_name, 'target': str(target)}
        preexec = None if self.args.no_rlimits else self.preexec_limits()
        driver = subprocess.Popen(
            [PYTHON, '-B', '-c', DRIVER_CODE,
             str(d / 'main.rpb'), str(target), str(d / 'short-x.rpb'),
             str(d / 'short-y.rpb')],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            cwd=str(ROOT), env=CHILD_ENV, preexec_fn=preexec)
        driver_reaped = False
        try:
            ready = driver.stdout.readline()
            self.check(ready == b'ready\n', f'{round_name} contention driver reached barrier',
                       ready)
            contender = self.run(HANDOFF_CLI + [
                str(d / 'main.rpb'), '-o', str(target), '--cap', str(CAP),
                '--temp', '1', '--temp', '2',
                '--candidate', '1', str(d / 'short-x.rpb'), '3',
                '--candidate', '2', str(d / 'short-y.rpb'), '3'])
            self.check(contender['rc'] == 1 and contender['stderr'].strip() == 'busy',
                       f'{round_name} contender gets busy under cooperative lock',
                       f"rc={contender['rc']} stderr={contender['stderr']!r}")
            self.check(not target.exists(), f'{round_name} locked target still absent')
            driver.stdin.write(b'g')
            driver.stdin.flush()
            driver.stdin.close()
            done = driver.stdout.readline()
            driver.wait(timeout=60)
            driver_reaped = True
            derr = driver.stderr.read().decode('utf-8', 'replace')
            result['driver_rc'] = driver.returncode
            result['driver_stderr'] = derr[:1000]
            self.check(done == b'done\n' and driver.returncode == 0,
                       f'{round_name} lock holder finishes after release', derr[:400])
            vrec, vsum = self.cli_verify(target)
            self.check(vrec['rc'] == 0 and vsum and vsum.get('status') == 'verified_unsat',
                       f'{round_name} contention target verifies', vrec['stderr'])
            residues = list(d.glob('.rpb1-*.tmp'))
            self.check(not residues, f'{round_name} no staging residue after contention',
                       [p.name for p in residues])
        finally:
            if not driver_reaped and driver.poll() is None:
                driver.kill()
                driver.wait(timeout=10)
            if driver.stdin and not driver.stdin.closed:
                driver.stdin.close()
            if driver.stdout and not driver.stdout.closed:
                driver.stdout.close()
            if driver.stderr and not driver.stderr.closed:
                driver.stderr.close()

        # Direct two-CLI race on the same target (both use the tiny SS combo).
        race_target = d / 'race.rpb'
        if race_target.exists():
            race_target.unlink()
        args = HANDOFF_CLI + [
            str(d / 'main.rpb'), '-o', str(race_target), '--cap', str(CAP),
            '--temp', '1', '--temp', '2',
            '--candidate', '1', str(d / 'short-x.rpb'), '3',
            '--candidate', '2', str(d / 'short-y.rpb'), '3']
        procs = []
        for _ in range(2):
            procs.append(subprocess.Popen(
                args, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                cwd=str(ROOT), env=CHILD_ENV,
                preexec_fn=None if self.args.no_rlimits else self.preexec_limits()))
        outcomes = []
        for proc in procs:
            out, err = proc.communicate(timeout=180)
            outcomes.append({'rc': proc.returncode, 'stderr': err.decode('utf-8', 'replace').strip()})
        result['race'] = outcomes
        ok_rc = [o for o in outcomes if o['rc'] == 0]
        bad = [o for o in outcomes if o['rc'] != 0 and o['stderr'] != 'busy']
        self.check(len(ok_rc) >= 1 and not bad,
                   f'{round_name} two-CLI race: at least one delivered, losers only busy',
                   outcomes)
        self.check(race_target.exists(), f'{round_name} race target exists')
        if race_target.exists():
            vrec, vsum = self.cli_verify(race_target)
            self.check(vrec['rc'] == 0 and vsum and vsum.get('status') == 'verified_unsat',
                       f'{round_name} race target verifies', vrec['stderr'])
        return result

    # ---- rounds ---------------------------------------------------------------
    def round_dir(self, round_name):
        base = Path(self.args.work_root) / round_name
        base.mkdir(parents=True, exist_ok=True)
        return base

    def run_round(self, round_name, seed_inputs, do_contention=True):
        print(f'\n=== round {round_name} ===', flush=True)
        started = time.monotonic()
        certs = list(range(self.args.certs))
        ctxs = []
        for i in certs:
            try:
                ctxs.append(self.run_cert(round_name, i, seed_inputs))
            except Exception:  # noqa: BLE001
                self.failures.append({'check': f'{round_name} cert-{i:02d} matrix',
                                      'detail': traceback.format_exc()[:2000]})
                ctxs.append({'round': round_name, 'cert': i,
                             'dir': str(self.round_dir(round_name) / f'cert-{i:02d}')})
        if do_contention:
            try:
                contention = self.contention(round_name)
            except Exception:  # noqa: BLE001
                self.failures.append({'check': f'{round_name} contention harness',
                                      'detail': traceback.format_exc()[:2000]})
                contention = {'error': traceback.format_exc()[:1000]}
        else:
            contention = None
        return {'name': round_name, 'dir': str(self.round_dir(round_name)),
                'seconds': round(time.monotonic() - started, 2),
                'certs': self.args.certs, 'contexts': ctxs, 'contention': contention}


def observed_environment(args):
    cgroup = {}
    for name in ('cpu.max', 'memory.max', 'pids.max'):
        try:
            cgroup[name] = Path('/sys/fs/cgroup', name).read_text().strip()
        except OSError:
            cgroup[name] = 'unknown'
    try:
        affinity = sorted(os.sched_getaffinity(0))
    except AttributeError:
        affinity = 'unknown'
    return {
        'python': sys.version.split()[0], 'executable': PYTHON,
        'platform': sys.platform, 'machine': os.uname().machine,
        'cwd': os.getcwd(), 'root': str(ROOT),
        'affinity_now': affinity,
        'child_limits_requested': {'cpu': args.cpu, 'memory_mib': args.mem_mib,
                                   'pids': args.pids, 'applied': not args.no_rlimits},
        'cgroup': cgroup,
        'network_isolation': os.getenv('RPB_HANDOFF_NETWORK_ISOLATION', 'unknown'),
    }


def aggregate_measurement(campaign, measured_rounds):
    records = [p for p in campaign.products
               if p['round'] in measured_rounds and p['cap'] == CAP]
    max_rec = max(records, key=lambda p: p['bytes']) if records else None
    per_round = {}
    for p in records:
        per_round.setdefault(p['round'], []).append(p['bytes'])
    round_max = {r: max(v) for r, v in per_round.items()}
    return records, max_rec, round_max


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__,
                                    formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--work-root', default=str(ROOT / 'handoff-regression-work'),
                        help='root for warmup/round clean directories and report')
    parser.add_argument('--report-dir', default=None,
                        help='directory for report.json (default: work root)')
    parser.add_argument('--certs', type=int, default=12,
                        help='number of seed certificates to exercise (default 12)')
    parser.add_argument('--rounds', type=int, default=3,
                        help='independent clean measured rounds (default 3)')
    parser.add_argument('--warmup', dest='warmup', action='store_true', default=True,
                        help='run one warmup round before measured rounds (default)')
    parser.add_argument('--no-warmup', dest='warmup', action='store_false',
                        help='skip the warmup round')
    parser.add_argument('--cpu', type=int, default=2)
    parser.add_argument('--mem-mib', type=int, default=2048)
    parser.add_argument('--pids', type=int, default=128)
    parser.add_argument('--no-rlimits', action='store_true',
                        help='do not apply CPU affinity / RLIMIT_* to child processes')
    args = parser.parse_args(argv)
    if not 1 <= args.certs <= 12:
        parser.error('--certs must be between 1 and 12 (seed campaign has 12)')
    work_root = Path(args.work_root)
    work_root.mkdir(parents=True, exist_ok=True)
    report_dir = Path(args.report_dir) if args.report_dir else work_root
    report_dir.mkdir(parents=True, exist_ok=True)

    print(f'RPB1 handoff regression seed={SEED} certs={args.certs} '
          f'rounds={args.rounds} warmup={args.warmup} work={work_root}', flush=True)
    env_info = observed_environment(args)
    print('environment:', json.dumps(env_info, ensure_ascii=False), flush=True)

    seed_inputs = make_inputs()
    campaign = Campaign(args)
    rounds_report = []
    warmup_report = None

    # Clean per-round directories are (re)created by run_round's mkdir; remove
    # stale round trees first so each measured round is genuinely independent.
    for name in (['warmup'] if args.warmup else []) + [f'round-{i + 1}' for i in range(args.rounds)]:
        tree = work_root / name
        if tree.exists():
            shutil.rmtree(tree)

    if args.warmup:
        warmup_report = campaign.run_round('warmup', seed_inputs, do_contention=True)
        for rec in campaign.products:
            if rec['round'] is None:
                rec['round'] = 'warmup'

    measured_names = [f'round-{i + 1}' for i in range(args.rounds)]
    for name in measured_names:
        report = campaign.run_round(name, seed_inputs, do_contention=True)
        rounds_report.append(report)

    # Stamp round names onto every product/rejection record collected.
    # (handoff() did not know the round; map by output path prefix.)
    for rec in campaign.products + campaign.rejections:
        if rec.get('round') is None:
            p = Path(rec['out'])
            for part in p.parts:
                if part.startswith('round-') or part == 'warmup':
                    rec['round'] = part
                    break

    records, max_rec, round_max = aggregate_measurement(campaign, set(measured_names))
    max_bytes = max_rec['bytes'] if max_rec else None
    within_cap = all(p['bytes'] <= CAP for p in records)
    warmup_capped = [p for p in campaign.products
                     if p['round'] == 'warmup' and p['cap'] == CAP]
    warmup_max = max((p['bytes'] for p in warmup_capped), default=None)

    # Cross-round determinism for the canonical full delivery per cert.
    determinism = []
    for i in range(args.certs):
        shas = {}
        for name in measured_names:
            f = work_root / name / f'cert-{i:02d}' / 'full.rpb'
            shas[name] = hashlib.sha256(f.read_bytes()).hexdigest() if f.exists() else None
        unique = {v for v in shas.values() if v}
        ok = len(unique) == 1 and all(shas.values())
        determinism.append({'cert': i, 'sha256_by_round': shas, 'stable': ok})
        campaign.check(ok, f'c{i} full archive byte-stable across clean rounds')

    passed = not campaign.failures and within_cap and max_bytes is not None
    report = {
        'kind': 'rpb1-handoff-regression-v1',
        'seed': SEED,
        'command': [PYTHON, '-B', 'tools/handoff_regression.py'] + sys.argv[1:],
        'generated_at': time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()),
        'environment': env_info,
        'cap_bytes': CAP,
        'protocol': {'warmup': args.warmup, 'measured_rounds': args.rounds,
                     'certs': args.certs, 'handoffs_sequential_per_file': True,
                     'child_limits': env_info['child_limits_requested']},
        'max_file_bytes': max_bytes,
        'max_record': ({k: max_rec[k] for k in ('round', 'cert', 'scenario', 'out',
                                                'bytes', 'sha256')} if max_rec else None),
        'round_max_bytes': round_max,
        'warmup_max_bytes': warmup_max,
        'all_capped_products_within_cap': within_cap,
        'capped_product_count': len(records),
        'checks_total': campaign.checks_total,
        'failures': campaign.failures,
        'determinism': determinism,
        'rounds': [{k: v for k, v in r.items() if k != 'contexts'} for r in rounds_report],
        'warmup': ({k: v for k, v in warmup_report.items() if k != 'contexts'}
                   if warmup_report else None),
        'products': campaign.products,
        'rejections': campaign.rejections,
        'passed': passed,
    }
    serialized = json.dumps(report, ensure_ascii=False, indent=2, allow_nan=False)
    (report_dir / 'handoff-regression-report.json').write_text(serialized + '\n',
                                                              encoding='utf-8')
    (report_dir / 'handoff-regression-report.sha256').write_text(
        hashlib.sha256((serialized + '\n').encode()).hexdigest() + '\n', encoding='utf-8')

    print('\n================ handoff regression summary ================', flush=True)
    print(f"checks: {campaign.checks_total - len(campaign.failures)} passed, "
          f"{len(campaign.failures)} failed", flush=True)
    print(f"capped products measured: {len(records)}; max file bytes: {max_bytes} "
          f"(cap {CAP}, within={within_cap})", flush=True)
    print(f"round max bytes: {json.dumps(round_max)}; warmup max: {warmup_max}", flush=True)
    if max_rec:
        print(f"max product: round={max_rec['round']} cert={max_rec['cert']} "
              f"scenario={max_rec['scenario']} {max_rec['out']}", flush=True)
    print(f"report: {report_dir / 'handoff-regression-report.json'}", flush=True)
    if campaign.failures:
        print('FAILURES:', flush=True)
        for failure in campaign.failures[:30]:
            print(f" - {failure['check']}: {failure['detail'][:300]}", flush=True)
        return 1
    print('HANDOFF REGRESSION PASSED', flush=True)
    return 0


def write_pack(path, proof):
    with open(path, 'wb') as sink:
        encode(proof, sink)


def DecoderProof(path):
    from resolution_proof_blocks.core import Decoder
    decoder = Decoder()
    decoder.feed(Path(path).read_bytes())
    try:
        return decoder.finish()
    except Exception:  # noqa: BLE001
        return None


if __name__ == '__main__':
    sys.exit(main())
