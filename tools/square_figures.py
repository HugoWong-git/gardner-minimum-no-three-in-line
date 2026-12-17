"""Diagrams for the proof with all eight square symmetries."""
from itertools import product
from pathlib import Path

from check_grid import assess, read
from four_figures import Sheet, GREEN, GOLD, NAVY

EXAMPLES = Path(__file__).resolve().parents[1]/'examples'
BLUE = '#416e9c'


def images(a, b):
    return {(x*i, y*j) for x, y in [(a, b), (b, a)]
            for i, j in product((-1, 1), repeat=2)}


s13 = images(6, 6) | images(5, 0) | images(4, 2)
s14 = images(13, 13) | images(9, 5)


def standard(n, dots):
    factor = 1 if n%2 else 2
    return {((2*x//factor+n+1)//2, (2*y//factor+n+1)//2) for x, y in dots}


def lattice(fig, cx, cy, pitch, n, dots, draw_axes=False, highlight=None,
            last=(), show_paired=False):
    unit = 1 if n%2 else 2
    top = (n-1)*unit//2
    values = list(range(-top, top+1, unit))

    def xy(x, y):
        return (round(cx+pitch*x/unit, 2), round(cy+pitch*y/unit, 2))

    all_sites = set(product(values, repeat=2))
    assert dots <= all_sites
    paired = set()
    for k in values:
        on = show_paired and sum(x == k for x, _ in dots) == 2
        if on:
            paired.add(k)
        col = '#84bbad' if on else '#dce6eb'
        fig.line(*xy(-top, k), *xy(top, k), col, 3 if on else 1.2)
        fig.line(*xy(k, -top), *xy(k, top), col, 3 if on else 1.2)
    if draw_axes:
        for p in [(top, top), (top, -top), (0, top), (top, 0)]:
            fig.line(*xy(-p[0], -p[1]), *xy(*p), '#81abaf', 1.7, '4 4')
    if show_paired:
        for j in [-top, top]:
            fig.line(*xy(-j, -top), *xy(j, top), '#7399c0', 2.4)
    for p, q in last:
        fig.line(*xy(*p), *xy(*q), BLUE, 2.5)
    for x, y in sorted(all_sites):
        c = xy(x, y)
        if (x, y) in dots:
            fig.dot(*c, 8 if n < 12 else 7, GREEN, 'white', 1.5)
        elif highlight and (x, y) in highlight:
            fig.dot(*c, 5.5, '#fff4dc', GOLD, 2.5)
        elif x in paired or y in paired or (show_paired and abs(x) == abs(y)):
            fig.dot(*c, 2.7, 'white', '#78a6a4', 1.6)
        else:
            fig.dot(*c, 2.2, '#a9bfc5')
    return xy


def main():
    for n, dots, name in [(13, s13, 'full-13'), (14, s14, 'fourteen')]:
        actual = read(EXAMPLES/(name+'.txt'))
        assert not assess(actual, n)
        assert set(actual) == standard(n, dots)
    f = Sheet(820, 370)
    for x, n, s in [(205, 13, s13), (615, 14, s14)]:
        f.text(x, 23, f'{n} × {n} grid', 19, GREEN, 800)
        lattice(f, x, 184, 21, n, s, draw_axes=True)
        f.text(x, 358, f'{len(s)} dots', 25, NAVY, 800)
    f.line(410, 15, 410, 355, '#d4e6e3', 2)
    f.save('full-square.svg', 'A fully symmetric complete set on side 13 with sixteen dots and one on side 14 with twelve.')
    f = Sheet(810, 257)
    for i, (a, b, name, cap) in enumerate([(3, 0, 'A(3)', 'Four axis dots'),
                                            (3, 3, 'S(3)', 'Four corners'),
                                            (3, 1, 'G(3, 1)', 'Eight dots')]):
        x = 135+270*i
        lattice(f, x, 104, 22, 9, images(a, b), draw_axes=True)
        f.text(x, 220, name, 20, GREEN, 800)
        f.text(x, 245, cap, 17)
    f.save('square-pieces.svg', 'The three possible noncentral types of orbit under all square symmetries.')
    f = Sheet(820, 343)
    for x, n, s, pts, last in [
            (203, 13, s13, {(1, 3), (1, 5), (3, 5)},
             [((-4, -2), (4, 6)), ((1, 5), (5, 1))]),
            (617, 14, s14, {(7, 1), (11, 1)},
             [((13, 13), (7, 1)), ((-13, 13), (11, 1))])]:
        lattice(f, x, 148, 20, n, s, show_paired=True, highlight=pts, last=last)
        f.text(x, 311, 'Side '+str(n), 20, GREEN, 800)
        f.text(x, 335, 'Three remaining checks' if n == 13 else 'Two remaining checks', 17)
    f.save('square-axes.svg', 'Paired rows and columns and selected blocking lines. Orange rings show sites checked explicitly in the proof.')


if __name__ == '__main__':
    main()
