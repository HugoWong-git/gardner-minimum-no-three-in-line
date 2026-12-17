#!/usr/bin/env python3
"""Check the classification of symmetric complete twelve-dot sets.

With --replay, run both independent enumerations and compare every fixed
set after rotating the second program's output through a quarter turn.
By default, check just the stored representatives and their images.
"""
import argparse
import csv
from collections import Counter
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.check_grid import assess
from tools.verify_run import ROOT, canonical, numbers, orbit, read_rows

FOLDER = ROOT/'results'/'symmetric'
KINDS = ('axis', 'diagonal', 'half_turn')
HEAD = ['side', 'symmetry', 'legal', 'complete']
LABELS = ['images', 'axis_mirrors', 'diagonal_mirrors', 'half_turn', 'quarter_turn']
LABELS += [f'site_{i+1}' for i in range(12)]


def turn(n, s):
    return tuple(sorted((p % n)*n+n-1-p//n for p in s))


def fixed(n, s):
    """The three particular transformations used by the first program."""
    v = tuple(sorted(p//n*n+n-1-p%n for p in s)) == s
    d = tuple(sorted(p%n*n+p//n for p in s)) == s
    h = tuple(n*n-1-p for p in reversed(s)) == s
    return v, d, h


def row(n, s):
    v, d, h = fixed(n, s)
    rotated = turn(n, s)
    w, e, _ = fixed(n, rotated)
    size = len(orbit(s, n))
    q = int(s == rotated)
    if size == 8 or size*(1+v+w+d+e+h+2*q) != 8:
        raise ValueError(f'Unexpected group of symmetries for {s}')
    return (size, v+w, d+e, int(h), q, *s)


def check_set(n, s):
    if len(s) != 12 or s != tuple(sorted(set(s))) or not (0 <= s[0] and s[-1] < n*n):
        raise ValueError(f'Invalid sites {s}')
    if assess([(p%n+1, p//n+1) for p in s], n):
        raise ValueError(f'Incomplete placement {s}')


def classify(n, families):
    classes = sorted({canonical(s, n) for group in families.values() for s in group})
    predicted = {kind: set() for kind in KINDS}
    for s in classes:
        check_set(n, s)
        for t in orbit(s, n):
            for kind, keep in zip(KINDS, fixed(n, t)):
                if keep:
                    predicted[kind].add(t)
    if predicted != families:
        raise ValueError('Missing or unexpected sets in a fixed family')
    return [row(n, s) for s in classes]


def read_raw(n, path, rotate):
    lines = read_rows(path)
    if next(lines, (None, None))[1] != ['symmetry', 'size', 'legal', 'complete']:
        raise ValueError(f'Unexpected headings in {path}')
    families = {kind: set() for kind in KINDS}
    table = {}
    for at, record in lines:
        if record[:1] == ['set']:
            _, kind, *ids = record
            s = numbers(ids, at)
            check_set(n, s)
            if rotate:
                s = turn(n, s)
            if kind not in families or s in families[kind]:
                raise ValueError(f'Duplicate set or bad label at {at}')
            families[kind].add(s)
        else:
            kind, *values = record
            k, legal, complete = numbers(values, at)
            if (kind, k) in table or complete > legal or (k < 12 and complete):
                raise ValueError(f'Unexpected count at {at}')
            table[kind, k] = (legal, complete)
    if set(table) != {(kind, k) for kind in KINDS for k in range(2, 13)}:
        raise ValueError(f'Missing or extra sizes in {path}')
    for kind in KINDS:
        if table[kind, 12][1] != len(families[kind]):
            raise ValueError(f'Inconsistent totals for {kind}')
    if n == 13:
        for at, record in list(read_rows(ROOT/'results'/'symmetry.csv'))[1:]:
            kind, *values = record
            k, legal, complete = numbers(values, at)
            if table[kind, k] != (legal, complete):
                raise ValueError(f'Counts differ at {at}')
    return table, families


def compare_programs(n, a, b):
    table, families = read_raw(n, a, False)
    if (table, families) != read_raw(n, b, True):
        raise ValueError(f'Different fixed sets or totals on side {n}')
    return {kind: table[kind, 12] for kind in KINDS}, classify(n, families)


def stored(n):
    lines = read_rows(FOLDER/f'twelve-{n}.csv')
    if next(lines, (None, None))[1] != LABELS:
        raise ValueError(f'Unexpected headings on side {n}')
    records = []
    families = {kind: set() for kind in KINDS}
    for at, record in lines:
        values = numbers(record, at)
        s = values[5:]
        check_set(n, s)
        records.append(values)
        for t in orbit(s, n):
            for kind, keep in zip(KINDS, fixed(n, t)):
                if keep:
                    families[kind].add(t)
    if records != classify(n, families):
        raise ValueError(f'Incorrect symmetry representatives on side {n}')
    return records, {k: len(v) for k, v in families.items()}


def audit(replay=False):
    lines = read_rows(FOLDER/'fixed.csv')
    if next(lines, (None, None))[1] != HEAD:
        raise ValueError('Incorrect fixed-set table headings')
    for n in (13, 14):
        records, counts = stored(n)
        group = Counter(r[:5] for r in records)
        expected = {}
        for kind in KINDS:
            at, record = next(lines, ('missing', []))
            if record[:2] != [str(n), kind]:
                raise ValueError(f'Unexpected side or symmetry at {at}')
            legal, complete = numbers(record[2:], at)
            if complete != counts[kind] or complete > legal:
                raise ValueError(f'Inconsistent totals at {at}')
            expected[kind] = (legal, complete)
        if replay:
            tmp = ROOT/'build'
            paths = []
            for program in ('symmetry', 'orbits'):
                p = tmp/f'{program}-{n}.raw'
                with p.open('w') as stream:
                    subprocess.run([str(tmp/program), str(n)], stdout=stream, check=True)
                paths.append(p)
            if compare_programs(n, *paths) != (expected, records):
                raise ValueError(f'Replay differs from the published data on side {n}')
        print(f'Side {n}, {sum(r[0] for r in records)} symmetric complete placements '
              f'in {len(records)} classes, including {sum(r[0]*r[4] for r in records)} '
              'placements with quarter-turn symmetry.')
        for key, amount in sorted(group.items()):
            print(f'  {amount:4} classes with (images, axial mirrors, diagonal mirrors, '
                  f'half turn, quarter turn) = {key}')
    if next(lines, None) is not None:
        raise ValueError('Extra rows in fixed-set table')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--replay', action='store_true', help='Rerun both fixed-set enumerations')
    try:
        audit(ap.parse_args().replay)
    except (OSError, ValueError, csv.Error, subprocess.CalledProcessError) as e:
        sys.exit(str(e))
