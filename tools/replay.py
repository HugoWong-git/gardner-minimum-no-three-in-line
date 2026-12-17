#!/usr/bin/env python3
"""Rerun the searches in individually verified, restartable cases.

A case is saved only after a zero exit, the expected counts and (for a
census) the expected ordered paths. Use --fresh to recompute saved cases.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import csv
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
from threading import Event, Lock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.verify_run import ROOT, compare, counts, read, result_path
from tools.verify_census import census_index, expected_paths, read_sets


def replay(method, n, k, info, args):
    census = info is not None
    if census:
        holes = info[0]
        paths = expected_paths(read_sets(k, *info), method, k, holes)
    else:
        holes = None
        paths = {}
    expected = read(method, k, result_path(method, k, n, census), stored=True,
                    n=n, allowance=holes)
    if census and any(int(row[-1]) != len(paths.get(i, [])) for i, row in expected.items()):
        raise ValueError('Stored counts disagree with reverse deletion paths')
    program = 'threshold' if n >= 15 else 'ledger' if method == 'pairs' else 'triangles'
    if args.mode == 'forward':
        program = 'forward'
    exe = ROOT/'build'/program
    cmd = [str(exe), str(n), str(k)]
    if program in ('triangles', 'forward'):
        cmd.append('1')
    suffix = ['--census', str(holes)] if census else []
    digest = sha256(exe.read_bytes()).hexdigest()
    name = f'{n}-{k}-{method}-'+('exclude' if not census else f'allow-{holes}')
    if program == 'forward':
        name += '-forward'
    out = ROOT/'build'/'replays'/name/digest
    out.mkdir(parents=True, exist_ok=True)
    start, end = args.bounds or (0, len(expected))
    if not 0 <= start < end <= len(expected):
        raise ValueError(f'Invalid interval for {name}. Use an interval within [0,{len(expected)})')
    width = 1 if k == 11 else 10 if k == 10 else 64
    if n >= 15:
        # Amortize larger line tables while keeping the slowest cases small.
        width = next(d for lo, d in [(29, 256), (25, 128), (23, 64), (20, 24),
                                     (18, 10), (16, 4), (15, 2)] if n >= lo)
    parts = [(a, min(end, a+width)) for a in range(start, end, width)]
    # Long cases can be orders of magnitude larger than short ones. Start
    # those first. The estimate only affects scheduling, never the search.
    def cost(part):
        return sum(sum(counts(method, expected[i], census)) for i in range(*part))

    parts.sort(key=cost, reverse=True)
    lock, stop, active = Lock(), Event(), set()
    env = dict(os.environ, OMP_NUM_THREADS='1')

    def check(dest, first, last):
        found = {}
        rows = read(method, k, dest, first, last, n=n, allowance=holes, paths=found)
        compare(expected, rows)
        if census:
            for i in rows:
                if sorted(found.get(i, [])) != sorted(paths.get(i, [])):
                    raise ValueError(f'Wrong ordered paths for case {i} in {dest}')

    def run(part):
        first, last = part
        dest = out/f'{first}-{last}.raw'
        if stop.is_set():
            return 0
        if dest.is_file() and not args.fresh:
            check(dest, first, last)
            return 0
        tmp = dest.with_suffix(f'.{os.getpid()}.tmp')
        with lock:
            if stop.is_set():
                return 0
            p = subprocess.Popen(cmd+[str(first), str(last)]+suffix, env=env, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            active.add(p)
        data, log = p.communicate()
        with lock:
            active.discard(p)
        if p.returncode:
            tmp.write_text(data+'\n'+log, encoding='utf-8')
            raise RuntimeError(f'Exit {p.returncode} for cases [{first},{last}). '
                               f'Check for a witness or an error in {tmp}')
        tmp.write_text(data, encoding='utf-8')
        check(tmp, first, last)
        tmp.replace(dest)
        return last-first

    print(f'{name}, verifying [{start},{end}) with {args.workers} workers.', flush=True)
    new = 0
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        try:
            jobs = [pool.submit(run, p) for p in parts]
            for j, job in enumerate(as_completed(jobs), 1):
                new += job.result()
                if j % 50 == 0:
                    print(f'{name}, {j} of {len(parts)} pieces verified.', flush=True)
        except BaseException:
            with lock:
                stop.set()
                for child in active:
                    if child.poll() is None:
                        child.terminate()
            raise
    print(f'{name} verified {end-start} cases, {new} computed and '
          f'{end-start-new} rechecked from disk.', flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('mode', choices=['decisions', 'coverage', 'threshold', 'forward'])
    ap.add_argument('--method', choices=['pairs', 'triangles'])
    ap.add_argument('--side', type=int, choices=range(13, 33))
    ap.add_argument('--budget', type=int, choices=range(2, 12))
    ap.add_argument('--range', dest='bounds', nargs=2, type=int, metavar=('FIRST', 'STOP'))
    ap.add_argument('--workers', type=int, default=int(os.environ.get('OMP_NUM_THREADS', 4)))
    ap.add_argument('--fresh', action='store_true')
    args = ap.parse_args()
    if args.workers < 1:
        ap.error('Use at least one worker')
    if args.mode == 'decisions':
        if args.side not in (None, 13, 14):
            ap.error('Use threshold for sides 15 through 32')
        if args.budget is not None and args.budget != 11:
            ap.error('The decisions target uses budget 11')
        tasks = [(n, 11, None) for n in (13, 14) if args.side in (None, n)]
    elif args.mode in ('threshold', 'forward'):
        if args.method == 'triangles' or args.budget not in (None, 11):
            ap.error('The threshold uses pairs with budget 11')
        if args.side is not None and args.side < 15:
            ap.error('Use decisions for sides 13 and 14')
        args.method = 'pairs'
        tasks = [(n, 11, None) for n in range(32, 14, -1) if args.side in (None, n)]
    else:
        if args.side not in (None, 13) or (args.budget == 2 and args.method == 'triangles'):
            ap.error('The census uses side 13. Its two-dot case only uses pairs.')
        tasks = [(13, k, row) for k, row in census_index().items() if args.budget in (None, k)]
    if args.bounds and (len(tasks) != 1 or args.method is None):
        ap.error('For a range pick one method and one side or census budget')
    for n, k, row in tasks:
        for method in ('pairs', 'triangles'):
            if args.method in (None, method) and not (k == 2 and method == 'triangles'):
                replay(method, n, k, row, args)


if __name__ == '__main__':
    try:
        main()
    except (OSError, csv.Error, RuntimeError, ValueError) as exc:
        sys.exit(str(exc))
