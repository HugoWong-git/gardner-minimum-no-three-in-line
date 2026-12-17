#!/usr/bin/env python3
"""Control the integer projection search on known small grids and test its root lists."""
import argparse
import csv
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import random
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools.check_grid import assess
from tools.verify_run import canonical, collinear, line_length, starting_pairs, transforms

if not __debug__:
    raise SystemExit('Enable Python assertions.')


def execute(n, k, args=(), result=0):
    cmd = [str(ROOT/'build'/'threshold'), str(n), str(k), *map(str, args)]
    proc = subprocess.run(cmd, text=True, capture_output=True)
    assert proc.returncode == result, (cmd, proc.returncode, proc.stderr)
    if args != ['--pairs']:
        other = [str(ROOT/'build'/'forward'), str(n), str(k), '1', *map(str, args)]
        forward = subprocess.run(other, text=True, capture_output=True)
        assert forward.returncode == result, (other, forward.returncode, forward.stderr)
        assert sorted(forward.stdout.splitlines()) == sorted(proc.stdout.splitlines()), other
    return list(csv.reader(proc.stdout.splitlines()))


def plain(n, k):
    """Compute the same counts by direct area tests, using no inverse tables.

    Rebuild the coverage of every deletion from scratch. Evaluate all the
    remaining upper bounds forward, without the extra line-length filter.
    """
    cells = set(range(n*n))

    @lru_cache(None)
    def cover(s):
        return {p for a, b in combinations(s, 2) for p in cells
                if p != a and p != b and collinear(a, b, p, n)}

    def price(s, h, a):
        return h - len(cover(tuple(x for x in s if x != a)))

    def key(x):
        return min(transforms(n)[x])

    def visit(s):
        length = len(s)
        counts[length] += 1
        occupied = set(s) | cover(s)
        if occupied == cells:
            return True
        if length == k:
            return False
        h = len(cover(s))
        losses = sorted(price(s, h, x) for x in s)
        for x in sorted(cells - occupied):
            nxt = s+(x,)
            hx = len(cover(nxt))
            g = hx-h
            if any((price(nxt, hx, a), key(a)) < (g, key(x)) for a in s):
                continue
            for r in range(2, length+1):
                w = sum(losses[:r])
                if g*(r-1) > w:
                    break
                total = w+2*g
                for j in range(r+1, r+k-length):
                    total += 2*(total//(j-1))
                if h+(total-w)//2 < n*n-k:
                    break
            else:
                if visit(nxt):
                    return True
        return False

    answer = {}
    for j, pair in enumerate(starting_pairs(k, n)):
        counts = [0]*(k+1)
        found = visit(pair)
        answer[j] = (counts[2:], found)
    return answer


def check(n, k, positive):
    roots = starting_pairs(k, n)
    rows = execute(n, k, result=int(positive))
    assert sorted(int(row[0]) for row in rows) == list(range(len(roots)))
    control = plain(n, k) if n <= 6 else None
    results = 0
    for row in rows:
        i, a, b, *counts = map(int, row[:-1])
        assert (a, b) == roots[i] and len(counts) == k-1
        found = row[-1] != 'none'
        if control is not None:
            assert control[i] == (counts, found), (n, k, i, control[i], counts, found)
        if found:
            tag, *ids = row[-1].split()
            assert tag == 'witness' and 2 <= len(ids) <= k
            dots = [(int(p)%n+1, int(p)//n+1) for p in ids]
            assert not assess(dots, n)
            results += 1
        else:
            assert counts[-1] == 0
    assert bool(results) == positive


def check_known_path(n, points):
    """Follow one least-cost deletion order of a known complete set."""
    sites = [x-1+n*(y-1) for x, y in points]
    k = len(sites)
    while len(sites)>2:
        def removal(x):
            old = [y for y in sites if y != x]
            h = sum(p not in old and any(collinear(a, b, p, n) for a, b in combinations(old, 2))
                    for p in range(n*n))
            return -h, min(transforms(n)[x]), x
        sites.remove(min(sites, key=removal))
    i = starting_pairs(k, n).index(canonical(sites, n))
    row, = execute(n, k, (i, i+1), 1)
    tag, *ids = row[-1].split()
    assert tag == 'witness' and len(ids) == k
    assert not assess([(int(p)%n+1, int(p)//n+1) for p in ids], n)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--extended', action='store_true')
    extended = ap.parse_args().extended
    known = json.loads((ROOT/'tests'/'known.json').read_text())
    for n in range(2, 13 if extended else 11):
        k = len(known[str(n)])
        check(n, k-1, False)
        if n <= 6:
            check(n, k, True)
        else:
            check_known_path(n, known[str(n)])
    print('Both programs confirmed known minima through side', 12 if extended else 10,
          'and all per-pair prefix counts through side 6.')
    rng = random.Random(29037)
    for n in range(13, 33):
        for _ in range(40):
            a, b = rng.sample(range(n*n), 2)
            assert line_length(a, b, n) == sum(collinear(a, b, t, n) for t in range(n*n))
        if extended or n in (13, 15, 17, 20, 25, 32):
            rows = execute(n, 11, ['--pairs'])
            roots = starting_pairs(11, n)
            assert len(rows) == len(roots)
            for i, row in enumerate(rows):
                a, b = roots[i]
                assert list(map(int, row)) == [i, a, b, line_length(a, b, n)-2]
    print('Checked line lengths and the initial pairs for each mask width.')


if __name__ == '__main__':
    main()
