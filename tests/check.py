"""Regression tests. Run from the repository root via make test."""
import csv
import json
import sys
from collections import Counter
from itertools import combinations, product
from math import gcd
from pathlib import Path
from subprocess import check_output

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.check_grid import assess, read  # noqa: E402

if not __debug__:
    raise SystemExit("These tests require Python assertions. Disable -O.")


def ray(a, b, n):
    """Lattice line without its two defining sites, using primitive steps."""
    x, y = a
    dx, dy = b[0]-x, b[1]-y
    step = gcd(dx, dy)
    for j in range(1-n, n):
        p = x+j*(dx//step), y+j*(dy//step)
        if p not in (a, b) and min(p) >= 1 and max(p) <= n:
            yield p


def state(sites, n):
    mult = Counter(p for a, b in combinations(sites, 2) for p in ray(a, b, n))
    assert not set(mult).intersection(sites)
    return len(mult), sum(v == 1 for v in mult.values())


def rank(a, n):
    u, v = sorted(min(i-1, n-i) for i in a)
    return u*n+v


def check_peeling(initial, n):
    """Recompute both reverse paths from scratch, including the two gain tests."""
    goal = len(initial)
    assert state(initial, n)[0] + goal == n*n
    for key in (rank, lambda p, side: sum((2*i-side-1)**2 for i in p)):
        sites = initial
        h, e = state(sites, n)
        while len(sites) > 2:
            m = len(sites)
            options = []
            for p in sites:
                h0, e0 = state(sites - {p}, n)
                options.append((h-h0, key(p, n), p, h0, e0))
            assert sum(x[0] for x in options) == 2*e
            g, _, point, h0, e0 = min(options)
            assert g*(m-2) <= 2*e0 and g*m <= 2*e
            assert e <= e0+g
            old = sites - {point}
            s = len(old)
            # Among the old dots track the r cheapest. Re-evaluate each
            # individual loss, without relying on the search state.
            losses = {p: h0 - state(old - {p}, n)[0] for p in old}
            after = {item[2]: item[0] for item in options}
            ranked = sorted(old, key=losses.get)
            for r in range(2, s+1):
                dots = ranked[:r]
                d = sum(losses[i] for i in dots)
                assert sum(after[i] for i in dots) <= d + g
                assert (r-1)*g <= d
                q = r + goal - s
                required = 2*r*(r+1)*(n*n-goal-h0)
                assert required <= (q*(q-1)-r*(r+1))*d + 2*q*(q-1)*g
            sites = old
            h, e = h0, e0
            possible, single = h, e
            for i in range(s, goal):
                inc = 2*single//(i-1)
                possible += inc
                single = min(n*n, single+inc)
            assert possible >= n*n-goal


def check_examples():
    full = read(Path("examples/twelve.txt"))
    trial = read(Path("examples/eleven-open.txt"))
    assert len(full) == 12 and not assess(full)
    assert len(trial) == 11 and assess(trial) == [(1, 5), (2, 5)]
    check_peeling(set(full), 13)
    bigger = read(Path("examples/fourteen.txt"))
    assert len(bigger) == 12 and not assess(bigger, 14)
    check_peeling(set(bigger), 14)
    # The two open sites of the trial give asymmetric positive controls.
    completed = [trial + [p] for p in assess(trial)]
    for solution in completed:
        assert not assess(solution)
        check_peeling(set(solution), 13)
    from tools.verify_run import transforms
    images = transforms(13)
    def orbit(solution):
        return {tuple(sorted(v)) for v in zip(*(images[(y-1)*13+x-1] for x, y in solution))}
    left, right = map(orbit, completed)
    assert len(left) == len(right) == 8 and left.isdisjoint(right)
    for invalid in ([(1, 1)]*2, [(0, 1)], [(1, 2, 3)], [(2, 2), (5, 4), (8, 6)]):
        try:
            assess(invalid)
        except ValueError:
            continue
        raise AssertionError(invalid)
    for n in (2, 3, 4):
        grid = list(product(range(1, n+1), repeat=2))
        for k in range(4):
            for p in combinations(grid, k):
                try:
                    assert assess(p, n)
                except ValueError:
                    pass
    print('Examples, malformed inputs and small brute-force controls passed.')


def run(n, k):
    return check_output(['build/bound', str(n), str(k)], text=True).splitlines()[-1]


check_examples()
# Any two distinct reflection symmetries would imply a rotation.
with Path('results/symmetry.csv').open() as stream:
    rows = [r for r in csv.DictReader(stream) if r['size'] == '11']
assert len(rows) == 3 and all(int(r['complete']) == 0 for r in rows)
counts = {r['symmetry']: int(r['legal']) for r in rows}
assert counts['half_turn'] == 0
symmetric = 2*(counts['axis'] + counts['diagonal'])
assert symmetric == 144932612 and divmod(symmetric, 4) == (36233153, 0)
print('Symmetry totals and equivalence class count passed.')

# Table 1 in Aichholzer, Eppstein and Hainzl, Geometric Dominating Sets.
known = json.loads(Path('tests/known.json').read_text())
for size, minimum in enumerate([4, 4, 4, 6, 6, 8, 8, 8, 8, 10, 10], start=2):
    points = list(map(tuple, known[str(size)]))
    assert len(points) == minimum and not assess(points, size)
    check_peeling(set(points), size)
    if size <= 10 or '--extended' in sys.argv:
        result = run(size, minimum-1)
        assert result == f'none through {minimum-1}', (size, result)
    if size <= 10:
        found = run(size, minimum).split()
        assert found[0] == 'witness' and len(found) == minimum+1
        assert not assess([tuple(map(int, x.split(','))) for x in found[1:]], size)
print('Known optimal witnesses and deletion paths passed on sizes 2 through 12.')
print('Decision runs passed on each side of the published threshold through side 10.')
if '--extended' in sys.argv:
    print('Also ruled out sizes through nine on sides 11 and 12.')
