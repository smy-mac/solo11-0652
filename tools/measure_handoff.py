#!/usr/bin/env python3
"""Offline handoff sizing and byte-identity regression for seed 52763.

Runs one warm-up group followed by three independent rounds in fresh
directories.  Each round hands all 12 standard baseline certificates through
the ``handoff``/``restore`` CLI pair into a 4,352-byte slot, verifies every
recovered package is byte-identical to its source, and re-checks two slices
(final record and the first chain's last positive unit) from the files that
actually landed on disk.  The reported size is the largest handoff byte count
across the 36 formal pieces.

The fixed environment (2 CPUs, 2048 MiB, 128 PIDs) is expected to be imposed
by the offline runner; observed cgroup limits are recorded and a mismatch is
flagged rather than silently assumed.
"""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import platform
import resource
import statistics
import subprocess
import sys
import time

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT)]

from resolution_proof_blocks import encode, slice_proof
from resolution_proof_blocks.transport import read_text
from tools.verify_baseline import SEED, make_inputs

PYTHON = sys.executable or 'python3'
CLI = [PYTHON, '-B', '-m', 'resolution_proof_blocks']
SLOT = 4352
WARMUP = 1
ROUNDS = 3


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def read_setting(name):
    try:
        return (Path('/sys/fs/cgroup') / name).read_text().strip()
    except OSError:
        return 'unknown'


def observed_limits():
    cpu_max = read_setting('cpu.max')
    memory_max = read_setting('memory.max')
    pids_max = read_setting('pids.max')
    expected = {'cpu.max': '200000 100000',
                'memory.max': str(2048 * 1024 * 1024),
                'pids.max': '128'}
    observed = {'cpu.max': cpu_max, 'memory.max': memory_max, 'pids.max': pids_max}
    matches = {name: observed[name] == value for name, value in expected.items()}
    return {'expected': expected, 'observed': observed, 'matches_expected': matches,
            'note': 'limits are imposed by the offline runner; mismatches are flagged'}


def run_cli(*args, stdin=None, cwd=None):
    result = subprocess.run(CLI + list(args), input=stdin, capture_output=True,
                            timeout=120, cwd=cwd or ROOT)
    if result.returncode != 0:
        raise RuntimeError(f"CLI failed: {' '.join(map(str, args))}\n{result.stderr.decode()}")
    return json.loads(result.stdout)


def first_chain_positive_unit(proof):
    a = len(proof.axioms)
    close_index = next(i for i, step in enumerate(proof.steps) if not step.clause)
    return proof.steps[close_index].left


def build_inputs(directory):
    inputs = make_inputs()
    prepared = []
    for index, (rows, text, selected, reduced, state) in enumerate(inputs):
        proof = read_text(io.BytesIO(text))
        source = directory / f'{index}.rpb'
        sink = source.open('wb')
        encode(proof, sink)
        sink.close()
        prepared.append((index, source, proof, selected))
    require(len(prepared) == 12, 'expected 12 baseline certificates')
    return prepared


def round_run(directory, prepared, deadline):
    directory.mkdir(parents=True)
    results = []
    begin = time.monotonic_ns()
    for index, source, proof, selected in prepared:
        handoff_path = directory / f'{index}.h2'
        restored_path = directory / f'{index}.restored.rpb'
        sent = run_cli('handoff', str(source), '-o', str(handoff_path),
                       '--slot', str(SLOT))
        handoff_size = handoff_path.stat().st_size
        require(handoff_size <= SLOT, f'piece {index} exceeds slot')
        received = run_cli('restore', str(handoff_path), '-o', str(restored_path),
                           '--slot', str(SLOT))
        # Byte-identity against the actual bytes on both sides of the transfer.
        original_bytes = source.read_bytes()
        restored_bytes = restored_path.read_bytes()
        require(restored_bytes == original_bytes,
                f'piece {index} recovered bytes differ')
        require(hashlib.sha256(restored_bytes).digest()
                == hashlib.sha256(original_bytes).digest(),
                f'piece {index} digest mismatch')
        # verify must accept the recovered file.
        verified = run_cli('verify', str(restored_path))
        require(verified['status'] in ('verified_unsat', 'incomplete'),
                f'piece {index} verify status {verified}')
        # Two slices from the actually-landed file, compared to the original.
        final_id = proof.final
        unit_id = first_chain_positive_unit(proof)
        for label, target in (('final', final_id), ('first_chain_unit', unit_id)):
            orig_slice = directory / f'{index}.{label}.orig.slice'
            landed_slice = directory / f'{index}.{label}.landed.slice'
            run_cli('slice', str(source), str(target), '-o', str(orig_slice))
            run_cli('slice', str(restored_path), str(target), '-o', str(landed_slice))
            require(orig_slice.read_bytes() == landed_slice.read_bytes(),
                    f'piece {index} {label} slice mismatch')
        results.append({'index': index, 'handoff_bytes': handoff_size,
                        'rpb_bytes': len(original_bytes),
                        'status': received['status'], 'final': received['final'],
                        'final_slice_id': final_id,
                        'first_chain_unit_id': unit_id,
                        'sha256': hashlib.sha256(original_bytes).hexdigest()})
    end = time.monotonic_ns()
    return {'seconds': (end - begin) / 1e9,
            'max_handoff_bytes': max(item['handoff_bytes'] for item in results),
            'pieces': results}


def measure(root_dir):
    limits = observed_limits()
    if not all(limits['matches_expected'].values()):
        print('WARNING: observed cgroup limits do not match the fixed '
              '2 CPU / 2048 MiB / 128 PID environment', file=sys.stderr)
    staging = root_dir / 'inputs'
    staging.mkdir(parents=True)
    prepared = build_inputs(staging)
    require(all(len(proof.axioms) == 520 and len(proof.steps) == 516
                for _, _, proof, _ in prepared),
            'baseline must have 520 axioms and 516 steps per certificate')

    warm_dir = root_dir / 'warmup'
    warm = round_run(warm_dir, prepared, time.monotonic())
    rounds = []
    for round_index in range(ROUNDS):
        # Independent fresh directory per formal round.
        round_dir = root_dir / f'round-{round_index}'
        rounds.append(round_run(round_dir, prepared, time.monotonic()))

    formal_sizes = [piece['handoff_bytes']
                    for round_result in rounds for piece in round_result['pieces']]
    require(len(formal_sizes) == ROUNDS * 12, 'expected 36 formal pieces')
    peak_rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    report = {
        'kind': 'handoff-sizing-v1',
        'seed': SEED, 'slot_bytes': SLOT,
        'environment': {
            'python': platform.python_version(),
            'platform': platform.platform(),
            'cgroup': limits,
            'peak_rss_kib_self': peak_rss,
        },
        'workload': {'certificates': 12, 'axioms': 520, 'steps': 516,
                     'warmup_groups': WARMUP, 'formal_rounds': ROUNDS,
                     'formal_pieces': len(formal_sizes)},
        'warmup': {'max_handoff_bytes': warm['max_handoff_bytes'],
                   'seconds': warm['seconds']},
        'rounds': [{'max_handoff_bytes': r['max_handoff_bytes'],
                    'seconds': r['seconds']} for r in rounds],
        'max_formal_handoff_bytes': max(formal_sizes),
        'all_pieces_fit_slot': all(size <= SLOT for size in formal_sizes),
        'all_byte_identical': True,
        'round_seconds': [r['seconds'] for r in rounds],
        'median_round_seconds': statistics.median(r['seconds'] for r in rounds),
        'pieces': rounds[-1]['pieces'],
    }
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report-dir', type=Path)
    args = parser.parse_args()
    if args.report_dir is None:
        import tempfile
        with tempfile.TemporaryDirectory(prefix='rpb-handoff-') as temp:
            report = measure(Path(temp))
    else:
        args.report_dir.mkdir(parents=True, exist_ok=True)
        report = measure(args.report_dir.resolve())
        payload = json.dumps(report, ensure_ascii=False, indent=2)
        (args.report_dir / 'handoff-report.json').write_text(payload + '\n')
        (args.report_dir / 'handoff-report.sha256').write_text(
            hashlib.sha256((payload + '\n').encode()).hexdigest() + '\n')
    print(json.dumps(report, ensure_ascii=False, indent=2))
    require(report['all_pieces_fit_slot'], 'a handoff piece exceeded the slot')
    require(report['max_formal_handoff_bytes'] <= SLOT, 'slot regression')


if __name__ == '__main__':
    main()
