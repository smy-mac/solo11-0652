#!/usr/bin/env python3
"""Offline reproducible correctness, recovery, and two-process RPB1 workload."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import py_compile
import select
import signal
import statistics
import subprocess
import sys
import tempfile
import time
import traceback
import random

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / 'tests')]
import resolution_proof_blocks
from resolution_proof_blocks.transport import execute
from oracle import closure, inspect_pack, interpret, jsonl

SEED = 52763
PYTHON = sys.executable or 'python3'
TEST = [PYTHON, '-B', '-m', 'unittest', 'discover', '-s', 'tests', '-v']


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def make_inputs():
    rng = random.Random(SEED)
    variables = rng.sample(range(32, (1 << 20) + 1), 12 * 4 * 129)
    inputs = []
    for i in range(12):
        axioms, steps = [], []
        for j in range(4):
            base = (4 * i + j) * 129
            chain = variables[base:base + 129]
            start = len(axioms) + 1
            for left, right in zip(chain, chain[1:]):
                axioms.append(['axiom', len(axioms) + 1, sorted([-left, right])])
            axioms.append(['axiom', start + 128, [chain[0]]])
            axioms.append(['axiom', start + 129, [-chain[-1]]])
            parent = start + 128
            for k, (left, right) in enumerate(zip(chain, chain[1:])):
                current = 521 + len(steps)
                steps.append(['resolve', current, parent, start + k, left, [right]])
                parent = current
                if j == 3 and k == 63:
                    midpoint = current
            steps.append(['resolve', 521 + len(steps), parent, start + 129, chain[-1], []])
        rows = [['proof', 520, 516, 1036], *axioms, *steps]
        selected = 1036 if i % 2 == 0 else midpoint
        reduced = closure(rows, selected)
        state = interpret(reduced)
        require(interpret(rows) == 'verified_unsat', 'oracle input state')
        require((state, reduced[0][1:3]) == (('verified_unsat', [130, 129]) if i % 2 == 0
                                                            else ('incomplete', [65, 64])), 'oracle slice scale')
        inputs.append((rows, jsonl(rows), selected, reduced, state))
    return inputs


def log_write(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')


def worker(directory, work, start_fd, ready_fd, deadline):
    stdout = os.open(directory / 'stdout.log', os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    stderr = os.open(directory / 'stderr.log', os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    os.dup2(stdout, 1)
    os.dup2(stderr, 2)
    os.close(stdout)
    os.close(stderr)
    try:
        os.write(ready_fd, b'R')
        os.close(ready_fd)
        require(bool(select.select([start_fd], [], [], max(0, deadline - time.monotonic()))[0]), 'start timeout')
        require(os.read(start_fd, 1) == b'', 'invalid start gate')
        os.close(start_fd)
        begin = time.monotonic_ns()
        summaries = []
        for i, selected in work:
            source = directory / f'{i}.jsonl'
            pack = str(directory / f'{i}.rpb')
            sliced = str(directory / f'{i}.slice.rpb')
            summaries.append([execute('encode', str(source), pack), execute('verify', pack),
                              execute('slice', pack, sliced, selected), execute('verify', sliced)])
        end = time.monotonic_ns()
        log_write(directory / 'result.json', {'begin': begin, 'end': end, 'summaries': summaries})
        os._exit(0)
    except BaseException:
        traceback.print_exc()
        sys.stderr.flush()
        os._exit(1)


def reap(pending, deadline, outcomes):
    while pending:
        for pid in tuple(pending):
            done, status, usage = os.wait4(pid, os.WNOHANG)
            if done:
                pending.remove(pid)
                outcomes[pid] = status, usage.ru_maxrss
        if pending:
            require(time.monotonic() < deadline, 'worker shutdown deadline')
            time.sleep(0.005)


def round_run(directory, inputs, deadline):
    deadline = min(deadline, time.monotonic() + 90)
    directories = [directory / f'worker-{index}' for index in range(2)]
    for i, workdir in enumerate(directories):
        workdir.mkdir(parents=True)
        for j in range(i * 6, (i + 1) * 6):
            (workdir / f'{j}.jsonl').write_bytes(inputs[j][1])
    gate_read, gate_write = os.pipe()
    ready_read, ready_write = os.pipe()
    pending, outcomes, pids = set(), {}, []
    try:
        for i, workdir in enumerate(directories):
            pid = os.fork()
            if pid == 0:
                try:
                    os.close(gate_write)
                    os.close(ready_read)
                    work = [(j, inputs[j][2]) for j in range(i * 6, (i + 1) * 6)]
                    worker(workdir, work, gate_read, ready_write, deadline)
                finally:
                    os._exit(1)
            pids.append(pid)
            pending.add(pid)
        os.close(ready_write)
        ready_write = None
        ready = b''
        while len(ready) < 2:
            require(bool(select.select([ready_read], [], [], max(0, deadline - time.monotonic()))[0]),
                    'readiness deadline')
            chunk = os.read(ready_read, 2 - len(ready))
            require(bool(chunk), 'worker exited before readiness')
            ready += chunk
        require(ready == b'RR', 'invalid readiness')
        release = time.monotonic_ns()
        os.close(gate_write)
        gate_write = None
        reap(pending, deadline, outcomes)
    finally:
        for fd in (gate_read, gate_write, ready_read, ready_write):
            if fd is not None:
                os.close(fd)
        for pid in pending:
            try:
                os.kill(pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        reap(pending, time.monotonic() + 5, outcomes)
        log_write(directory / 'wait4.json', outcomes)
    system = platform.system()
    require(system in ('Darwin', 'Linux'), 'unknown wait4 RSS unit')
    divisor = 1024 if system == 'Darwin' else 1
    results = []
    for i, (pid, workdir) in enumerate(zip(pids, directories)):
        status, raw_rss = outcomes[pid]
        require(status == 0 and raw_rss > 0, f'worker {pid} failed or lacks RSS')
        result = json.loads((workdir / 'result.json').read_text())
        result.update(pid=pid, exit_status=os.waitstatus_to_exitcode(status), rss_kib=raw_rss / divisor)
        results.append(result)
        require(len(result['summaries']) == 6, 'missing pack summaries')
        for offset, j in enumerate(range(i * 6, (i + 1) * 6)):
            rows, _, _, reduced, state = inputs[j]
            require(inspect_pack((workdir / f'{j}.rpb').read_bytes()) == rows, 'original pack mismatch')
            require(inspect_pack((workdir / f'{j}.slice.rpb').read_bytes()) == reduced, 'slice mismatch')
            full = dict(zip(('A', 'S', 'final'), rows[0][1:]), status='verified_unsat')
            part = dict(zip(('A', 'S', 'final'), reduced[0][1:]), status=state)
            require(result['summaries'][offset] == [full, full, part, part], 'CLI summary mismatch')
    require(release <= min(r['begin'] for r in results), 'invalid release time')
    require(max(r['begin'] for r in results) < min(r['end'] for r in results), 'workers did not overlap')
    seconds = (max(r['end'] for r in results) - release) / 1e9
    return {'seconds': seconds, 'throughput': 12 / seconds, 'workers': results}


def compile_and_test(log_dir, deadline):
    sources = sorted(path for folder in ('resolution_proof_blocks', 'tests', 'tools')
                     for path in (ROOT / folder).glob('*.py'))
    compiled = log_dir / 'compiled'
    compiled.mkdir()
    for i, path in enumerate(sources):
        py_compile.compile(str(path), cfile=str(compiled / f'{i}.pyc'), doraise=True)
    with (log_dir / 'test.stdout').open('wb') as out, (log_dir / 'test.stderr').open('wb') as err:
        process = subprocess.Popen(TEST, cwd=ROOT, stdout=out, stderr=err, start_new_session=True)
        try:
            status = process.wait(timeout=max(0, deadline - time.monotonic()))
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait(timeout=5)
            raise
        finally:
            log_write(log_dir / 'test-status.json', {'command': TEST, 'returncode': process.returncode})
    require(status == 0, 'full test suite failed')


def read_setting(name):
    try:
        return (Path('/sys/fs/cgroup') / name).read_text().strip()
    except OSError:
        return 'unknown'


def environment():
    return {'machine': platform.node(), 'architecture': platform.machine(), 'execution_platform': platform.platform(),
            'host_platform': 'unknown', 'image_id': 'unknown', 'python': platform.python_version(),
            'module_path': str(Path(resolution_proof_blocks.__file__).resolve()),
            'limits_observed': {name: read_setting(name) for name in ('cpu.max', 'memory.max', 'pids.max')},
            'affinity': sorted(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else 'unknown',
            'network_isolation': os.getenv('RPB_BASELINE_NETWORK_ISOLATION', 'unknown')}


def baseline(directory):
    deadline = time.monotonic() + 600
    logs = directory / 'logs'
    logs.mkdir()
    log_write(logs / 'environment.json', environment())
    try:
        compile_and_test(logs, deadline)
        inputs = make_inputs()
        rounds = []
        for i in range(4):
            result = round_run(directory / f'round-{i}', inputs, deadline)
            log_write(logs / f'round-{i}.json', result)
            rounds.append(result)
        require(time.monotonic() < deadline, 'baseline deadline')
        throughput = statistics.median(r['throughput'] for r in rounds[1:])
        rss = max(w['rss_kib'] for r in rounds[1:] for w in r['workers'])
        require(all(math.isfinite(value) and value > 0 for value in (throughput, rss)), 'invalid measurements')
        report = {'kind': 'systems-baseline-v1', 'command': ['python3', '-B', 'tools/verify_baseline.py'],
                  'test_command': TEST, 'test_returncode': 0, 'environment': environment(),
                  'workload': {'records': 12, 'concurrency': 2, 'warmup': 1, 'repetitions': 3, 'seed': SEED,
                               'packs_per_worker': 6, 'chains_per_pack': 4, 'links_per_chain': 128,
                               'axioms_per_pack': 520, 'steps_per_pack': 516,
                               'input_sha256': hashlib.sha256(b''.join(item[1] for item in inputs)).hexdigest(),
                               'pack_sha256': [hashlib.sha256(item[1]).hexdigest() for item in inputs]},
                  'checks': [{'name': name, 'passed': True} for name in (
                      'compiled and tested independent golden, oracle and exact slicing',
                      'two overlapping processes with exact original and sliced pack validation',
                      'truncation, checksum, nesting, reference and budget rejection',
                      'synchronized SIGKILL, old output, residue cleanup and restart for all writers')],
                  'measurements': [{'name': 'throughput', 'value': throughput, 'unit': 'packs/s'},
                                   {'name': 'peak_rss', 'value': rss, 'unit': 'KiB'}],
                  'rss_scope': 'maximum lifetime wait4 ru_maxrss of six measured worker PIDs; Linux KiB, Darwin bytes / 1024',
                  'rounds': rounds}
    finally:
        for name, stream in (('test.stdout', sys.stdout), ('test.stderr', sys.stderr)):
            path = logs / name
            if path.exists():
                print(f'--- {name} ---', file=stream, flush=True)
                stream.write(path.read_text(errors='replace'))
                stream.flush()
        for path in sorted(directory.glob('round-*/worker-*/*.log')):
            if path.stat().st_size:
                print(path.relative_to(directory), file=sys.stderr)
                sys.stderr.write(path.read_text(errors='replace'))
    report.update(test_stdout=(logs / 'test.stdout').read_text(), test_stderr=(logs / 'test.stderr').read_text())
    serialized = json.dumps(report, ensure_ascii=False, allow_nan=False)
    (logs / 'report.json').write_text(serialized + '\n', encoding='utf-8')
    (logs / 'report.sha256').write_text(hashlib.sha256((serialized + '\n').encode()).hexdigest() + '\n')
    print(serialized, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report-dir', type=Path)
    args = parser.parse_args()
    if args.report_dir is None:
        with tempfile.TemporaryDirectory(prefix='rpb-baseline-') as temp:
            baseline(Path(temp))
    else:
        args.report_dir.mkdir(parents=True, exist_ok=True)
        baseline(args.report_dir.resolve())


if __name__ == '__main__':
    main()
