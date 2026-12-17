#!/usr/bin/env python3
"""Check every construction independently by integer line equations."""

import argparse
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.check_grid import assess
from tools.large import boards, update, verify, witnesses

if not __debug__:
    raise SystemExit('Enable Python assertions.')


def equation_check(n, dots):
    assert len(dots) == len(set(dots))
    grid = range(1, n+1)
    assert all(x in grid and y in grid for x, y in dots)
    lines, covered = 0, set()
    for (x, y), (u, v) in combinations(dots, 2):
        # The entire line is A*column + B*row = C. The zero coefficient
        # case gives a vertical line. Every other column has at most one hit.
        a, b = v-y, x-u
        c = a*x + b*y
        assert sum(a*i+b*j == c for i, j in dots) == 2
        lines += 1
        if b == 0:
            covered.update((x, r) for r in grid)
        else:
            for col in grid:
                row, rem = divmod(c-a*col, b)
                if rem == 0 and row in grid:
                    covered.add((col, row))
    assert len(covered) == n*n
    return lines


def rejects(n, dots, reason):
    try:
        witnesses(n, dots)
    except ValueError as error:
        assert reason in str(error)
        return
    raise AssertionError(f'Missing error for {reason}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--direct', action='store_true', help='Also check every site by determinants')
    args = parser.parse_args()
    data = boards()
    verify(data)
    update(data)
    lines = sum(equation_check(n, dots) for n, dots in data.items())
    print(f'Independent line equations verified {lines:,} pairs.')
    for n, dots in data.items():
        if args.direct or n == 96:
            assert not assess(dots, n), n
    print('Direct determinant tests passed.')
    sample = data[96]
    rejects(96, sample+[sample[0]], 'repeated')
    rejects(96, sample+[(0, 1)], 'invalid')
    rejects(96, sample[:-1], 'open')
    rejects(5, [(1, 2), (3, 3), (5, 4)], 'triple')
    rejects(5, [(1, 2), (5, 4)], 'open')


if __name__ == '__main__':
    main()
