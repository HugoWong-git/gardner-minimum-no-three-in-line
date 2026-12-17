"""Compare all reported sets with direct enumeration, without any gain bound."""
from itertools import combinations
from pathlib import Path
from subprocess import run
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.check_grid import assess

if not __debug__:
    raise SystemExit('Enable Python assertions.')


def direct(n, k, holes):
    # Increasing site order gives one path per set. Reject a triple at once.
    size = n*n
    lines = [[0]*size for _ in range(size)]
    for i, j in combinations(range(size), 2):
        u, v = i%n-j%n, i//n-j//n
        lines[i][j] = sum(1 << p for p in range(size)
                          if u*(p//n-j//n) == v*(p%n-j%n))
    answers = set()

    def search(s, first, covered):
        remaining = size - covered.bit_count()
        if not remaining or len(s) == k:
            if remaining <= holes:
                answers.add(s)
            return
        for x in range(first, size):
            if covered >> x & 1:
                continue
            reach = covered | (1 << x)
            for y in s:
                reach |= lines[y][x]
            search(s+(x,), x+1, reach)
    search((), 0, 0)
    return answers


def images(n, s):
    for swap in (False, True):
        for a in (1, -1):
            for b in (1, -1):
                cells = []
                for i in s:
                    x, y = (i//n, i%n) if swap else (i%n, i//n)
                    if a < 0:
                        x = n-1-x
                    if b < 0:
                        y = n-1-y
                    cells.append(y*n+x)
                yield tuple(sorted(cells))


def reported(n, k, holes, program):
    args = ['build/'+program, str(n), str(k)]
    if program == 'triangles':
        args.append('2')
    p = run(args+['--census', str(holes)], text=True, check=True, capture_output=True)
    results = set()
    seen = {}
    counts = {}
    for row in p.stdout.splitlines():
        tag, *data = row.split(',')
        if tag == 'hit':
            i, *dots = map(int, data)
            left = assess([(x%n+1, x//n+1) for x in dots], n)
            assert len(dots) <= k and (not left or (len(dots) == k and len(left) <= holes))
            results.update(images(n, dots))
            seen[i] = seen.get(i, 0) + 1
        else:
            i = int(tag)
            assert i not in counts
            counts[i] = int(data[-1])
    assert seen == {i: v for i, v in counts.items() if v}
    assert set(counts) == set(range(len(counts) if program == 'ledger' else 512))
    return results


for n, k, holes in [(3, 4, 0), (3, 5, 1), (4, 4, 1), (4, 5, 0),
                     (5, 6, 0), (5, 6, 1), (6, 6, 0), (6, 6, 1)]:
    expected = direct(n, k, holes)
    for program in ('ledger', 'triangles'):
        found = reported(n, k, holes, program)
        assert found == expected, (n, k, holes, program, len(expected-found), len(found-expected))
    print(f'Side {n}, budget {k}, allowance {holes}. Direct count and both searches agree on '
          f'all {len(expected):,} sets.')
