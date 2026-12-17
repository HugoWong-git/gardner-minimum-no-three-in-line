#!/usr/bin/env python3
"""Check the large-grid constructions and synchronize the offline explorer."""

import argparse
from itertools import combinations
import json
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FOLDER = ROOT / 'results' / 'constructions'
FIRST, LAST = 32, 100


def read(side):
    """Sites are one-based (column, row), sorted by row then by column."""
    path = FOLDER / f'{side}.txt'
    return [tuple(map(int, line.split())) for line in path.read_text().splitlines()]


def witnesses(n, dots):
    """Return a pair of dot indices for every site, including the dots.

    Walk each *full* line in both directions in primitive integer steps.
    The endpoints themselves can be witnessed by any pair containing them.
    An encountered third dot proves illegality immediately.
    """
    chosen = set(dots)
    if len(chosen) != len(dots):
        raise ValueError(f'Side {n} has repeated dots')
    if any(len(p) != 2 or not all(1 <= c <= n for c in p) for p in dots):
        raise ValueError(f'Side {n} has invalid coordinates')
    rows = [[None] * n for _ in range(n)]
    for i, j in combinations(range(len(dots)), 2):
        a, b = dots[i], dots[j]
        dx, dy = b[0]-a[0], b[1]-a[1]
        g = gcd(dx, dy)
        dx, dy = dx//g, dy//g
        for sign in (-1, 1):
            u, v = a
            while 1 <= u <= n and 1 <= v <= n:
                if (u, v) in chosen and (u, v) not in (a, b):
                    raise ValueError(f'Side {n} has a triple at {a}, {b}, {(u, v)}')
                rows[v-1][u-1] = (i, j)
                u += sign*dx
                v += sign*dy
    for v, row in enumerate(rows, 1):
        if None in row:
            raise ValueError(f'Side {n} has an open site at {(row.index(None)+1, v)}')
    return rows


def boards():
    expected = set(range(FIRST, LAST+1))
    if {int(f.stem) for f in FOLDER.glob('*.txt')} != expected:
        raise ValueError('The construction files do not cover exactly the specified range')
    return {n: read(n) for n in sorted(expected)}


def verify(data):
    sites = 0
    for n, dots in data.items():
        if sorted(dots, key=lambda p: p[::-1]) != dots:
            raise ValueError(f'Please sort side {n} by row and then column')
        if 10*len(dots) > 9*n:
            raise ValueError(f'Side {n} exceeds the bound')
        witnesses(n, dots)
        sites += n*n
    print(f'Checked {len(data)} complete legal sets on {sites:,} sites by line stepping.')


def update(data, check=True):
    path = ROOT / 'large.html'
    text = path.read_text(encoding='utf-8')
    tag = '<script id="examples" type="application/json">'
    before, rest = text.split(tag)
    _, after = rest.split('</script>', 1)
    body = json.dumps(data, separators=(',', ':'))
    result = before+tag+body+'</script>'+after
    if not check:
        path.write_text(result, encoding='utf-8')
    elif result != text:
        raise ValueError('Run python3 tools/large.py --update to refresh the large examples')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update', action='store_true', help='Refresh embedded coordinates')
    args = parser.parse_args()
    data = boards()
    verify(data)
    update(data, check=not args.update)
