"""Optional arithmetic and diagram checks for the elementary proof."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise SystemExit('Run without -O.')

# Numbered array coordinates are (row, column), starting at one.
coords = range(1, 11)
main = {(i, i) for i in coords}
adjacent = {(i, i+1) for i in range(1, 10)}
other = {(j, i) for i, j in adjacent}
band = main | adjacent | other
strip = main | adjacent
assert len(band) == 28 and len(strip) == 19
for rows, cols in product(combinations(coords, 9), repeat=2):
    path = set(zip(rows, cols))
    assert path <= band
    if not (path & main):
        assert path in (adjacent, other)
chains = 0
for k in range(11):
    for rows, cols in product(combinations(coords, k), repeat=2):
        path = set(zip(rows, reversed(cols)))
        assert len(path - band) <= 8
        assert len(path - strip) <= 9
        if len(path - strip) == 9:
            assert (6, 5) in path
        chains += 1
assert chains == 184756

# Check the main-direction table, including all splits of d.
def cap(r, c, count):
    return min(count, c-r+1)+count*(r-1)

limits = {}
for a, b, pos, neg in product(range(4), repeat=4):
    d = pos+neg
    m = a+b+d
    if a < b or m < 10:
        continue
    r, c = 13-a, 13-b
    diag = cap(r, c, pos)+cap(r, c, neg)
    if (r, c, d) == (10, 10, 6):
        diag = min(diag, 53)
    key = a, b, d
    limits[key] = max(limits.get(key, 0), diag)
table = {}
for (a, b, d), diag in limits.items():
    # The note uses the simpler bound R*d when sufficient.
    room = (13-a)*(13-b)
    dots, short = 7-2*a, 5*(21-a-b-d)
    if dots+short+(13-a)*d < room:
        diag = (13-a)*d
    cover = dots+short+diag
    assert cover < room
    table[a, b, d] = [a, b, d, room, dots, short, diag, cover]
note = Path(__file__).resolve().parents[1]/'docs'/'By-hand.md'
published = [[int(k.strip().replace('*', '')) for k in line.strip('|').split('|')]
             for line in note.read_text().splitlines() if line.startswith(('| 2', '| 3'))]
assert sorted(published) == sorted(table.values()) and len(published) == 7

dots = [(1,5), (1,9), (5,1), (9,1), (5,13), (9,13), (13,5)]
for (x,y), (u,v), (w,z) in combinations(dots, 3):
    assert (u-x)*(z-y) != (w-x)*(v-y)
for row in zip(*((x, y, x+y, x-y) for x, y in dots)):
    assert sorted(Counter(row).values()) == [1, 2, 2, 2]
print(f'Checked the seven table rows, the seven-dot diagram, and all {chains:,} opposite chains.')
