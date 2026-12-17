"""Read the full-symmetry intervals. Optionally enumerate each small board separately."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
import csv
from itertools import combinations, product
from math import gcd
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools.full_square import parts
from tools.check_grid import assess

FOLDER = ROOT / 'results' / 'symmetric'
INTERVALS = FOLDER / 'intervals.csv'
COUNTS = FOLDER / 'by-size.csv'


def ray(n, a, b):
    """Sites of a line other than its two specified dots."""
    x, y = a % n, a // n
    dx, dy = b % n-x, b // n-y
    g = gcd(dx, dy)
    dx, dy = dx//g, dy//g
    out = 0
    for sign in (1, -1):
        i, j = x+sign*dx, y+sign*dy
        while 0 <= i < n and 0 <= j < n:
            z = j*n+i
            if z != b:
                out |= 1 << z
            i += sign*dx
            j += sign*dy
    return out


def orbit_key(n, p):
    return tuple(sorted((abs(2*(p%n)-n+1), abs(2*(p//n)-n+1)), reverse=True))


def direct(n, cap=28):
    # Build orbits by closure under the two generators. Try every legal
    # choice up to cap, even the single center when it is available.
    blocks = sorted(parts(n), key=len)
    q = len(blocks)
    index = list(range(q))
    full = (1 << (n*n))-1
    marks = [sum(1 << p for p in block) for block in blocks]
    size = list(map(len, blocks))
    internal = [0]*q
    join = [[0]*q for _ in blocks]
    for i, a in enumerate(blocks):
        for p, r in combinations(a, 2):
            internal[i] |= ray(n, p, r)
        if internal[i] & marks[i]:
            raise ValueError('Unexpected triple inside one orbit')
        for j in range(i):
            if marks[j] & internal[i] or marks[i] & internal[j]:
                continue
            mask = 0
            for p, r in product(a, blocks[j]):
                mask |= ray(n, p, r)
            join[i][j] = mask

    def visit(start, past, k, dots, blocked):
        for i in index[start:]:
            count = k + size[i]
            if count > cap:
                break
            if marks[i] & blocked or internal[i] & dots:
                continue
            # Any new triple would have two old dots or two new dots.
            taken = dots | marks[i]
            hit = blocked | internal[i]
            for j in past:
                hit |= join[i][j]
            if taken | hit == full:
                yield tuple(sorted(orbit_key(n, blocks[j][0]) for j in past+[i]))
            elif count + size[i] <= cap:
                yield from visit(i+1, past+[i], count, taken, hit)
    return set(visit(0, [], 0, 0, 0))


def mass(key):
    return sum(4 if y == 0 or x == y else 8 for x, y in key)


def expand(n, key):
    """Doubled distances to the two midlines give one orbit representative."""
    sites = {((n+1+u)//2, (n+1+v)//2)
             for a, b in key for x, y in ((a, b), (b, a))
             for u, v in product((x, -x), (y, -y))}
    if len(sites) != mass(key):
        raise ValueError(f'Overlapping or off-grid orbits {n}, {key}')
    return sorted(sites)


def load(path):
    rows = defaultdict(set)
    with path.open(newline='') as stream:
        reader = csv.reader(stream, strict=True)
        if next(reader, None) != ['dots', 'first', 'last', 'orbits']:
            raise ValueError('Invalid column names')
        for line in reader:
            count, first, last, orbits = line
            k, lo, hi = int(count), int(first), int(last)
            key = tuple(tuple(map(int, code.split(':'))) for code in orbits.split())
            if not (2 <= lo <= hi <= 159 and (hi-lo)%2 == 0 and 4 <= k <= 28):
                raise ValueError(f'Invalid range {line}')
            if not key or key != tuple(sorted(set(key))) or mass(key) != k:
                raise ValueError(f'Invalid orbit list {line}')
            for a, b in key:
                if not (0 < a < lo and 0 <= b <= a and a%2 == b%2 == (lo-1)%2):
                    raise ValueError(f'Invalid centered coordinates {line}')
            if max(a for a, b in key) != lo-1:
                raise ValueError(f'Wrong smallest side {line}')
            for n in range(lo, hi+1, 2):
                if key in rows[n]:
                    raise ValueError(f'Repeated interval for side {n} and orbits {key}')
                rows[n].add(key)
    return dict(rows)


def report(rows, cap=28):
    lines = ['side,'+','.join(f'dots_{k}' for k in range(4, cap+1, 4))]
    for n in range(2, max(rows)+1):
        counts = Counter(map(mass, rows.get(n, ())))
        lines.append(','.join(map(str, [n]+[counts[k] for k in range(4, cap+1, 4)])))
    return '\n'.join(lines)+'\n'



def audit(rows, independent=False):
    if report(rows) != COUNTS.read_text(encoding='utf-8'):
        raise ValueError('Disagreement with the table of counts by board size')
    for k in range(4, 29, 4):
        counts = {n: sum(mass(key) == k for key in row) for n, row in rows.items()}
        n = max(n for n, value in counts.items() if value)
        best = [key for key in rows[n] if mass(key) == k]
        for key in best:
            if assess(expand(n, key), n):
                raise ValueError(f'Incomplete example {n}, {key}')
        print(f'{k:2d} dots, {sum(counts.values()):,} placements across all boards, '
              f'{counts[n]} on the largest side {n}.')
    # These two sides have no entry up to 28. The examples give F(n) = 32.
    for n, key in [(33, ((2,0), (4,4), (10,6), (28,22), (30,12))),
                   (35, ((2,0), (4,4), (12,6), (22,18), (34,14)))]:
        if rows.get(n) or mass(key) != 32 or assess(expand(n, key), n):
            raise ValueError(f'Check the 32-dot claim for side {n}')
    if independent:
        # Check all individual placements on every represented side, plus
        # the first board of each parity beyond the largest represented.
        for n in range(2, max(rows)+3):
            expected = rows.get(n, set())
            actual = direct(n)
            if actual != expected:
                raise ValueError(f'Side {n}, example of a difference {next(iter(actual ^ expected))}')
        print(f'Separate enumeration agrees on sides 2 through {max(rows)+2}.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--replay', type=Path, help='New output of square_sizes')
    parser.add_argument('--independent', action='store_true', help='Also enumerate small grids separately')
    args = parser.parse_args()
    saved = load(INTERVALS)
    if args.replay and load(args.replay) != saved:
        raise ValueError('Replayed intervals differ from the stored placements')
    audit(saved, args.independent)
