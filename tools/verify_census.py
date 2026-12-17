#!/usr/bin/env python3
"""Audit the 13 by 13 maximum-coverage census and optional fresh search output.

Start from the stored board representatives. Expand their symmetries, then
delete minimum-cost dots in all permitted ways. This predicts every successful
ordered path and its case. A replay checks the search in the other direction.
"""
import argparse
import csv
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.check_grid import assess
from tools.verify_run import (BLOCKS, ROOT, canonical, compare, numbers, orbit,
                              read, read_rows, result_path, starting_pairs,
                              starting_triangles, totals, transforms)

FOLDER = ROOT/'results'/'coverage'
INDEX = ['dots', 'maximum_covered', 'minimum_open', 'classes', 'placements']


def census_index():
    rows = read_rows(FOLDER/'index.csv')
    if next(rows, (None, None))[1] != INDEX:
        raise ValueError('Unexpected census index header')
    result = {}
    for at, row in rows:
        k, covered, holes, classes, placements = numbers(row, at)
        if k != 2+len(result) or covered+holes != 169 or not classes or not placements:
            raise ValueError(f'Invalid census summary at {at}')
        result[k] = (holes, classes, placements)
    if list(result) != list(range(2, 12)):
        raise ValueError('The coverage index must include all sizes from 2 to 11')
    return result


def labels(k):
    return ['images']+[f'site_{i+1}' for i in range(k)]


def read_sets(k, holes, classes, placements):
    rows = read_rows(FOLDER/f'sets-{k}.csv')
    if next(rows, (None, None))[1] != labels(k):
        raise ValueError(f'Unexpected headings in sets-{k}.csv')
    reps, count = [], 0
    for at, row in rows:
        size, *sites = numbers(row, at)
        s = tuple(sites)
        if len(s) != k or max(s) >= 169 or (reps and reps[-1] >= s):
            raise ValueError(f'Invalid or repeated board at {at}')
        images = orbit(s)
        if s != min(images) or size != len(images):
            raise ValueError(f'Incorrect orbit at {at}')
        points = [(v%13+1, v//13+1) for v in s]
        if len(assess(points)) != holes:
            raise ValueError(f'Wrong coverage at {at}')
        reps.append(s)
        count += size
    if len(reps) != classes or count != placements:
        raise ValueError(f'Incorrect totals at size {k}')
    return reps


@lru_cache(None)
def secant(i, j):
    # A line is represented by the bit mask of its sites except i and j.
    x, y = i%13, i//13
    u, v = j%13-x, j//13-y
    return sum(1 << p for p in range(169)
               if p != i and p != j and (p%13-x)*v == (p//13-y)*u)


@lru_cache(100000)
def blocked(s):
    mask = 0
    for i, j in combinations(s, 2):
        mask |= secant(i, j)
    return mask.bit_count()


def reverse_paths(s, key, depth):
    if len(s) == depth:
        if canonical(s) == s:
            yield s
        return
    choices = []
    for i, p in enumerate(s):
        parent = s[:i]+s[i+1:]
        choices.append(((blocked(s)-blocked(parent), key[p]), p, parent))
    best = min(choices)[0]
    for cost, p, parent in choices:
        if cost == best:
            for path in reverse_paths(parent, key, depth):
                yield path+(p,)


@lru_cache(None)
def triangle_ids():
    return {t: i % BLOCKS for i, t in enumerate(starting_triangles(13))}


def expected_paths(reps, method, k, holes):
    if method == 'pairs':
        depth = 2
        ids = {p: i for i, p in enumerate(starting_pairs(k, 13, holes))}
        key = [min(images) for images in transforms(13)]
    else:
        depth = 3
        ids = triangle_ids()
        key = [(p%13-6)**2+(p//13-6)**2 for p in range(169)]
    paths = defaultdict(list)
    for rep in reps:
        found = False
        for s in orbit(rep):
            for path in reverse_paths(s, key, depth):
                i = ids.get(path[:depth])
                if i is None:
                    raise ValueError(f'Predicted path lacks a starting case. {path}')
                paths[i].append(path)
                found = True
        if not found:
            raise ValueError(f'No path reaches {rep}')
    return paths


def verify_census(k, row, method, raw=None, bounds=None):
    holes, classes, placements = row
    reps = read_sets(k, *row)
    paths = expected_paths(reps, method, k, holes)
    path = result_path(method, k, census=True)
    expected = read(method, k, path, stored=True, allowance=holes)
    for i, entry in expected.items():
        if len(paths.get(i, [])) != int(entry[-1]):
            raise ValueError(f'Successful path count disagrees with reverse deletion in case {i}')
    if raw is not None:
        hits = {}
        replay = read(method, k, raw, *(bounds or ()), allowance=holes, paths=hits)
        compare(expected, replay)
        for i in replay:
            if sorted(hits.get(i, [])) != sorted(paths.get(i, [])):
                raise ValueError(f'Different successful paths in replay case {i}')
        print(f'All {len(replay)} cases and their successful paths match the replay.')
    count = sum(totals(method, expected, census=True))
    print(f'{k} dots, {method}, {count:,} visits, {sum(map(len, paths.values())):,} '
          f'paths, {classes} classes, {placements:,} boards, {holes} open.')
    return reps


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--budget', type=int, choices=range(2, 12))
    ap.add_argument('--replay', nargs=2, metavar=('METHOD', 'FILE'))
    ap.add_argument('--range', dest='bounds', type=int, nargs=2, metavar=('FIRST', 'STOP'))
    args = ap.parse_args()
    if args.bounds and not args.replay:
        ap.error('Specify a replay file when using --range')
    if args.replay:
        method, raw = args.replay
        if not args.budget or method not in ('pairs', 'triangles'):
            ap.error('For a replay give --budget K and --replay pairs FILE or --replay triangles FILE')
        if args.budget == 2 and method == 'triangles':
            ap.error('A pair has no starting triangle')
    for k, row in census_index().items():
        if args.budget and k != args.budget:
            continue
        if args.replay:
            verify_census(k, row, method, raw, args.bounds)
        else:
            verify_census(k, row, 'pairs')
            if k >= 3:
                verify_census(k, row, 'triangles')
    if not args.replay:
        print('Boards, successful paths and ledger structure checked. The search was not repeated.')


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, csv.Error) as error:
        sys.exit(str(error))
