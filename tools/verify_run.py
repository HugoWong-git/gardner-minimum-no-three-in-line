#!/usr/bin/env python3
"""Verify the search partitions or compare a partial or full replay with them.

The two programs may emit rows in any order. Stored ledgers are sorted.
Checking the ledger structure alone does not verify the number of visits.
"""
import argparse
import csv
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
BLOCKS = 512


@lru_cache(None)
def transforms(n):
    """Independent reversals of the two axes, with and without a transpose."""
    return tuple(tuple((n-1-u if a else u)*n + (n-1-v if b else v)
                       for u, v in ((x, y), (y, x)) for a in (0, 1) for b in (0, 1))
                 for x in range(n) for y in range(n))


def orbit(points, n=13):
    table = transforms(n)
    return {tuple(sorted(p)) for p in zip(*(table[i] for i in points))}


def canonical(points, n=13):
    table = transforms(n)
    return min(tuple(sorted(p)) for p in zip(*(table[i] for i in points)))


def collinear(a, b, c, n):
    return (a%n-b%n)*(c//n-b//n) == (a//n-b//n)*(c%n-b%n)


def line_length(a, b, n):
    """Intersect the line with each column by divisibility, with no stepping."""
    x, y = a % n, a // n
    dx, dy = b % n - x, b // n - y
    if dx == 0:
        return n
    length = 0
    for col in range(n):
        rise, rem = divmod((col-x)*dy, dx)
        if rem == 0 and 0 <= y+rise < n:
            length += 1
    return length


@lru_cache(None)
def starting_pairs(k, n=13, allowance=0):
    size = n*n
    pairs = []
    first = {a for a, images in enumerate(transforms(n)) if a == min(images)}
    for a, b in combinations(range(size), 2):
        if a not in first or canonical((a, b), n) != (a, b):
            continue
        h = e = line_length(a, b, n)-2
        for s in range(2, k):
            gain = 2*e//(s-1)
            h += gain
            e = min(size, e+gain)
        if h >= size-k-allowance:
            pairs.append((a, b))
    return pairs


@lru_cache(None)
def starting_triangles(n=13):
    # Construct the set of orbits from all legal triples. The Rust code
    # checks minimality within the orbit of each input triple instead.
    return sorted({canonical((a, b, c), n) for a, b, c in combinations(range(n*n), 3)
                   if not collinear(a, b, c, n)})


def header(method, budget, census=False):
    first = 2 if method == 'pairs' else 3
    labels = ['id', 'a', 'b'] if method == 'pairs' else ['block']
    counts = [f'depth_{i}' for i in range(first, budget+1)]
    last = ['paths'] if census else (['outcome'] if method == 'pairs' else [])
    return labels + counts + last


def cases(method, budget, n=13, allowance=0):
    return len(starting_pairs(budget, n, allowance)) if method == 'pairs' else BLOCKS


def counts(method, row, census=False):
    first = 3 if method == 'pairs' else 1
    end = -1 if method == 'pairs' or census else None
    return tuple(map(int, row[first:end]))


def numbers(row, at):
    if any(not x.isascii() or not x.isdecimal() or str(int(x)) != x for x in row):
        raise ValueError(f'{at} needs nonnegative integers in decimal notation')
    return tuple(map(int, row))


def read_rows(path):
    with Path(path).open(newline='', encoding='utf-8') as stream:
        lines = csv.reader(stream, strict=True)
        for row in lines:
            yield f'{path} line {lines.line_num}', row


def read(method, budget, path, first=0, stop=None, stored=False, n=13,
         allowance=None, paths=None):
    """Read the exclusion search, or a census with a specified allowance.

    Supply a dictionary for paths when reading raw census output. Expected
    paths are reconstructed from the representatives by verify_census.py.
    """
    census = allowance is not None
    end = cases(method, budget, n, allowance or 0)
    if stop is None:
        stop = end
    if not 0 <= first < stop <= end:
        raise ValueError(f'Expected a nonempty interval within [0,{end})')
    labels = header(method, budget, census)
    records = {}
    lines = read_rows(path)
    if stored and next(lines, (None, None))[1] != labels:
        raise ValueError(f'{path} has the wrong column names')
    for at, row in lines:
        if any('witness' in value for value in row):
            raise ValueError(f'{at} reports a candidate solution. Check the coordinates. {row}')
        if census and not stored and row[:1] == ['hit']:
            if paths is None or len(row) != budget+2:
                raise ValueError(f'{at} needs review. A shorter completion may exist. {row}')
            i, *dots = numbers(row[1:], at)
            if not first <= i < stop:
                raise ValueError(f'{at} has a path outside the requested interval')
            paths.setdefault(i, []).append(tuple(dots))
            continue
        if len(row) != len(labels):
            raise ValueError(f'{at} is missing data or has extra fields')
        if method == 'pairs' and not census:
            if row[-1] != 'none':
                raise ValueError(f'{at} needs a completed search outcome')
            numbers(row[:-1], at)
        else:
            numbers(row, at)
        i = int(row[0])
        if not first <= i < stop or i in records:
            raise ValueError(f'{at} has an invalid or repeated ID {i}')
        if stored and i != first + len(records):
            raise ValueError(f'{at} has an unexpected row order')
        data = counts(method, row, census)
        if method == 'pairs':
            if tuple(map(int, row[1:3])) != starting_pairs(budget, n, allowance or 0)[i]:
                raise ValueError(f'{at} disagrees with the independently calculated pair')
            start, depth = 1, 2
        else:
            start = len(range(i, len(starting_triangles(n)), BLOCKS))
            depth = 3
        terminal = int(row[-1]) if census else 0
        # A triangle run at budget three visits all the initial triangles,
        # including those that miss the target. In longer runs the final
        # gain test forces every visited leaf to meet the target.
        exact = not (method == 'triangles' and budget == 3 and census)
        if data[0] != start or data[-1] < terminal or (exact and data[-1] != terminal):
            raise ValueError(f'{at} has inconsistent initial or terminal counts')
        for d, (parent, child) in enumerate(zip(data, data[1:]), depth):
            if child > (n*n-d)*parent:
                raise ValueError(f'{at} has too many children at depth {d+1}')
        records[i] = row
    missing = set(range(first, stop))-records.keys()
    if missing:
        raise ValueError(f'{len(missing)} cases missing from {path}, beginning with {min(missing)}')
    if census and not stored:
        for i, row in records.items():
            if paths is None or len(paths.get(i, [])) != int(row[-1]):
                raise ValueError(f'{path} has inconsistent totals for the paths in case {i}')
    return records


def compare(expected, replay):
    for i, row in replay.items():
        if row != expected.get(i):
            raise ValueError(f'ID {i} differs from the stored result. Expected {expected.get(i)}, got {row}')


def totals(method, records, census=False):
    return list(map(sum, zip(*(counts(method, row, census) for row in records.values()))))


def result_path(method, k, n=13, census=False):
    base = ROOT/'results'
    if census:
        base /= 'coverage'
    elif n >= 15:
        return base/'threshold'/f'{n}.csv'
    elif n != 13:
        base /= f'side-{n}'
    return base/f'{method}-{k}.csv'


def verify(method, k, n=13, raw=None, bounds=None):
    path = result_path(method, k, n)
    expected = read(method, k, path, stored=True, n=n)
    if raw:
        replay = read(method, k, raw, *(bounds or ()), n=n)
        compare(expected, replay)
        print(f'All {len(replay):,} replay rows match the stored ledger.')
    data = totals(method, expected)
    print(f'Side {n}, {method} with budget {k}, {len(expected)} case IDs, '
          f'{data[0]:,} starts, {sum(data):,} prefix visits in the stored ledger.')
    return data


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('method', choices=['pairs', 'triangles'])
    ap.add_argument('budget', type=int, choices=[9, 10, 11])
    ap.add_argument('raw', type=Path, nargs='?', help='Unordered output from a replay')
    ap.add_argument('--side', type=int, default=13, choices=range(13, 33))
    ap.add_argument('--range', dest='bounds', type=int, nargs=2, metavar=('FIRST', 'STOP'),
                    help='Verify a replay of just these case IDs, excluding STOP')
    opts = ap.parse_args()
    if opts.side >= 15 and (opts.method != 'pairs' or opts.budget != 11):
        ap.error('The larger grids use the pair search with budget 11')
    if opts.side == 14 and opts.budget != 11:
        ap.error('The side-14 decision files use budget 11')
    if opts.bounds and not opts.raw:
        ap.error('Specify a replay file when using --range')
    verify(opts.method, opts.budget, opts.side, opts.raw, opts.bounds)
    if not opts.raw:
        print('Ledger structure checked. This command did not repeat the enumeration.')


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, csv.Error) as e:
        sys.exit(str(e))
