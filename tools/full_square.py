#!/usr/bin/env python3
"""Enumerate the exact fully symmetric minima with ordinary Python.

The complete formal proofs in FullSquare*.v use no data from this program.
"""
from pathlib import Path
import csv
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.check_grid import assess, read
from tools.symmetric import FOLDER, ROOT, stored
from tools.verify_run import numbers, orbit, read_rows

PARAMETERS = {13: (16, 44, 'full-13'), 14: (12, 16, 'fourteen')}


def parts(n):
    """Build each orbit by closure under a quarter turn and one reflection."""
    todo = set(range(n*n))
    blocks = []
    while todo:
        seen, stack = set(), [min(todo)]
        while stack:
            p = stack.pop()
            if p not in seen:
                seen.add(p)
                x, y = p%n, p//n
                stack.extend((x*n+n-1-y, y*n+n-1-x))
        if not seen <= todo:
            raise ValueError('Overlapping blocks')
        todo -= seen
        blocks.append(tuple(sorted(seen)))
    return blocks


def inspect(n, s):
    return assess([(p%n+1, p//n+1) for p in s], n)


def enumerate_boards(n, cap):
    blocks = parts(n)

    def walk(first, points):
        for i in range(first, len(blocks)):
            t = points + blocks[i]
            if len(t) > cap:
                continue
            try:
                holes = inspect(n, t)
            except ValueError:
                # Adding more dots can never remove a collinear triple.
                continue
            if not holes:
                yield tuple(sorted(t))
            else:
                yield from walk(i+1, t)
    return sorted(walk(0, ()))


def headings(n):
    return [f'site_{i+1}' for i in range(PARAMETERS[n][0])]


def read_full(n):
    k, total, example = PARAMETERS[n]
    lines = read_rows(FOLDER/f'full-{n}.csv')
    if next(lines, (None, None))[1] != headings(n):
        raise ValueError('Incorrect fully symmetric census headings')
    boards = []
    for at, row in lines:
        s = numbers(row, at)
        if len(s) != k or s[-1] >= n*n or (boards and s <= boards[-1]):
            raise ValueError(f'Wrong row size, order or range at {at}')
        if orbit(s, n) != {s} or inspect(n, s):
            raise ValueError(f'Wrong symmetry or incomplete set at {at}')
        boards.append(s)
    witness = tuple(sorted((y-1)*n+x-1 for x, y in read(ROOT/'examples'/f'{example}.txt')))
    if witness not in boards or len(boards) != total:
        raise ValueError(f'Unexpected fully symmetric census on side {n}')
    return boards


def audit():
    for n, (k, total, _) in PARAMETERS.items():
        boards = read_full(n)
        if enumerate_boards(n, k) != boards:
            raise ValueError(f'Enumeration differs from the stored table on side {n}')
        from_twelve = [r[5:] for r in stored(n)[0] if r[0] == 1]
        if from_twelve != [s for s in boards if len(s) == 12]:
            raise ValueError('Different lists of fully symmetric twelve-dot placements')
        print(f'Side {n} with full square symmetry, minimum {k}, exactly {total} placements.')


if __name__ == '__main__':
    try:
        audit()
    except (OSError, ValueError, csv.Error) as error:
        sys.exit(str(error))
