"""Brute-force controls for the deletion proof. No calls to the C++ programs."""
from collections import Counter
from itertools import combinations

if not __debug__:
    raise SystemExit("Run with Python assertions enabled.")


def geometry(n):
    """Line through each pair, omitting both endpoints, as a bit mask."""
    cells = range(n*n)
    lines = [[0 for _ in cells] for _ in cells]
    for i, j, k in combinations(cells, 3):
        # Signed area with row and column in lattice units.
        if (i%n * (j//n-k//n) + j%n * (k//n-i//n) + k%n * (i//n-j//n)) == 0:
            for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
                lines[a][b] |= 1 << c
                lines[b][a] |= 1 << c
    return lines


def census(n, limit):
    """All legal sets through limit in site order. The only cut is a triple."""
    lines = geometry(n)
    full = (1 << (n*n))-1
    counts = Counter()

    def enumerate_sets(first, points, occupied_or_blocked):
        if occupied_or_blocked == full:
            counts[len(points)] += 1
            return
        if len(points) == limit:
            return
        for x in range(first, n*n):
            if occupied_or_blocked >> x & 1:
                continue
            new = occupied_or_blocked | (1 << x)
            for p in points:
                new |= lines[p][x]
            enumerate_sets(x+1, points+(x,), new)

    enumerate_sets(0, (), 0)
    return counts


def all_four_by_four():
    """Test every legal subset, including non-optimal complete boards."""
    n = 4
    total = n*n
    cells = range(total)
    lines = geometry(n)
    legal = {}
    for mask in range(1 << total):
        points = tuple(x for x in cells if mask >> x & 1)
        hits = Counter()
        for x, y in combinations(points, 2):
            if mask & lines[x][y]:
                break
            hits.update(z for z in cells if lines[x][y] >> z & 1)
        else:
            legal[mask] = (points, len(hits), sum(v == 1 for v in hits.values()))

    # Recompute deletion costs from the fully enumerated table of parent sets.
    for mask, (points, h, e) in legal.items():
        m = len(points)
        if m < 3:
            continue
        parents = [legal[mask ^ (1 << x)] for x in points]
        costs = [h-h0 for _, h0, _ in parents]
        assert sum(costs) == 2*e
        for gain, (_, h0, e0) in zip(costs, parents):
            assert e <= e0+gain and h0+gain == h
            if gain == min(costs):
                assert (m-2)*gain <= 2*e0

    # Reconstruct all completions along permitted paths with each tie key.
    for key in (lambda p: tuple(sorted(min(i, n-1-i) for i in divmod(p, n))),
                lambda p: sum((2*i-n+1)**2 for i in divmod(p, n))):
        for budget in range(2, 2*n+1):
            wanted = {m for m, (p, h, _) in legal.items()
                      if len(p) <= budget and h + len(p) == total}
            reached = set()
            found = set()
            for mask, (points, h, e) in legal.items():
                s = len(points)
                if not 2 <= s <= budget:
                    continue
                # Increasing masks guarantee that every parent is processed first.
                if s > 2:
                    choices = [(h-legal[mask ^ (1 << x)][1], key(x), x) for x in points]
                    best = min(choices)[:2]
                    valid_step = False
                    for c, k, x in choices:
                        parent = mask ^ (1 << x)
                        if (c, k) != best or parent not in reached:
                            continue
                        # Apply the projected gain bounds to this exact transition.
                        old, h0, _ = legal[parent]
                        costs = sorted(h0-legal[parent ^ (1 << v)][1] for v in old)
                        for r in range(2, s):
                            d = sum(costs[:r])
                            q = r+budget-(s-1)
                            need = 2*r*(r+1)*(total-budget-h0)
                            if ((r-1)*c > d or
                                need > (q*(q-1)-r*(r+1))*d + 2*q*(q-1)*c):
                                break
                        else:
                            valid_step = True
                            break
                    if not valid_step:
                        continue
                possible, single = h, e
                for t in range(s, budget):
                    gain = 2*single//(t-1)
                    possible += gain
                    single = min(total, single+gain)
                if possible < total-budget:
                    continue
                if s*(s-1)*(total-budget-h) > (budget*(budget-1)-s*(s-1))*e:
                    continue
                reached.add(mask)
                if s+h == total:
                    found.add(mask)
            assert found == wanted, (budget, len(found), len(wanted))
    print(f'All {1 << total:,} subsets on side 4 checked, including {len(legal):,} legal sets.')


all_four_by_four()
# Aichholzer, Eppstein and Hainzl, Table 1. Distinct sets before taking symmetries.
for side, size, count in [(2, 4, 1), (3, 4, 5), (4, 4, 2), (5, 6, 152), (6, 6, 8)]:
    assert census(side, size) == {size: count}
print('Unpruned counts of minimum complete sets match Table 1 on sides 2 through 6.')
