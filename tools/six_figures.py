"""Generate the exact diagrams used in the six-dot and fixed-size proofs."""
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.check_grid import assess
from tools.four_figures import Sheet, GREEN, GOLD, NAVY
from tools.six import patterns, target

BLUE = '#416f9a'
Q = ((-1, -1), (0, -1), (-1, 0), (1, 0), (0, 1), (1, 1))


def graph(fig, cx, cy, span, n, points, lines=(), counts=False, star=False, scale=1):
    def xy(x, y):
        return (round(cx+span*(x/(n-1)-.5), 2), round(cy+span*(y/(n-1)-.5), 2))

    all_sites = list(product(range(n), repeat=2))
    freq = dict.fromkeys(all_sites, 0)
    for k in range(n):
        fig.line(*xy(k, 0), *xy(k, n-1), '#dce7e8', 1.2)
        fig.line(*xy(0, k), *xy(n-1, k), '#dce7e8', 1.2)
    for (x, y), (u, v) in lines:
        sites = [(a, b) for a, b in all_sites if (a-x)*(v-y) == (b-y)*(u-x)]
        assert len(set(sites) & set(points)) == 2
        main = x == u or y == v or abs(x-u) == abs(y-v)
        for p in sites:
            freq[p] += 1
        fig.line(*xy(*sites[0]), *xy(*sites[-1]),
                 '#88bbaf' if main else BLUE, 2.2 if main else 1.9)
    for p in all_sites:
        c = xy(*p)
        if p in points:
            fig.dot(*c, 7*scale, GREEN, 'white', 1.5)
        elif counts and freq[p] > 1:
            fig.dot(*c, 5.6, GOLD if freq[p] == 3 else '#fff4dc', GOLD, 2)
        elif star and p in ((0, 0), (n-1, n-1), (n//2, n//2)):
            fig.dot(*c, 5.4, 'white', GOLD, 2.1)
        else:
            fig.dot(*c, 2.4, '#a4babe')
    return xy


def scales():
    f = Sheet(820, 330)
    for cx, i, caption in [(205, 0, 'Compact'), (615, 1, 'Five times wider')]:
        n = 15
        dots = [(p%n, p//n) for p in list(patterns(n))[i]]
        assert n*n-len(assess([(x+1, y+1) for x, y in dots], n)) == target(n)
        graph(f, cx, 153, 260, n, dots, combinations(dots, 2), scale=.95)
        f.text(cx, 319, caption, 21, GREEN, 800)
    f.save('six-scales.svg', 'Two maximizing shapes of different scales on side 15, both covering 149 sites.')


def matchings():
    f = Sheet(840, 255)
    for i, (xs, ys, name, good) in enumerate([
            ((0, 1, 4), (0, 2, 4), 'Three paired rows and columns', True),
            ((0, 2, 4), (0, 2, 4), 'Equal gaps', True),
            ((0, 2, 4), (0, 2, 4), 'Forbidden triple', False)]):
        origin = 140+i*280
        missing = [0, 1, 2] if good else [1, 0, 2]
        points = [(x, y) for a, x in enumerate(xs) for b, y in enumerate(ys) if missing[a] != b]
        xy = graph(f, origin, 107, 163, 5, [])
        for x, y in zip(xs, ys):
            f.line(*xy(x, 0), *xy(x, 4), '#87b9af', 3)
            f.line(*xy(0, y), *xy(4, y), '#87b9af', 3)
        if not good:
            f.line(*xy(0, 4), *xy(4, 0), GOLD, 3.5)
        for x, y in product(xs, ys):
            if (x, y) in points:
                f.dot(*xy(x, y), 8, GREEN, 'white', 1.4)
            else:
                f.dot(*xy(x, y), 5.3, 'white', GOLD, 2.1)
        f.text(origin, 232, name, 17, GREEN if good else GOLD, 700)
    f.save('six-gaps.svg', 'The three missing intersections must include the center when both gaps in each direction agree.')


def overlaps():
    f = Sheet(820, 282)
    for cx, t in [(205, 1), (615, 2)]:
        n = 6*t+1
        dots = [(3*t+t*x, 3*t+t*y) for x, y in Q]
        graph(f, cx, 126, 218, n, dots, combinations(dots, 2), counts=True)
        f.text(cx, 271, f'Scale {t}', 18, GREEN, 800)
    f.save('six-crossings.svg', 'Orange sites are blocked by several lines. The center is hit three times.')


def directions():
    f = Sheet(870, 280)
    for i, (a, b) in enumerate([(1, 0), (2, 1), (3, 1)]):
        cx = 145+i*290
        n = 13
        pts = [(6-a, 6-b), (6+a, 6+b)]
        xy = graph(f, cx, 114, 190, n, pts, [pts])
        for j in range(-6//a, 6//a+1):
            if j not in (-1, 1):
                f.dot(*xy(6+j*a, 6+j*b), 5.1, 'white', BLUE, 2.2)
        f.text(cx, 242, f'Step ({a}, {b})', 18, GREEN, 800)
        f.text(cx, 266, f'{1+12//a} lattice sites', 16, NAVY, 500)
    f.save('directions.svg', 'Three full lines through the center of a 13 by 13 board, with heights one, two and three.')


if __name__ == '__main__':
    scales()
    matchings()
    overlaps()
    directions()
