"""Diagrams for the seven- and eight-dot proof."""
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.four_figures import Sheet, GREEN, NAVY, GOLD
from tools.heights import Q, height, candidates

PALE = '#d8e5e6'
BLUE = '#497ba0'


def draw_seven_eight():
    g = Sheet(760, 224)
    for k, xoff in ((7, 14), (8, 403)):
        def pos(x, y):
            return xoff+15+x*51, 34+y*51
        g.text(xoff+264, 42, f'{k} dots', 23, GREEN, 800)
        for i in range(4):
            g.line(*pos(i, 0), *pos(i, 3), PALE, 2)
            g.line(*pos(0, i), *pos(3, i), PALE, 2)
        for h, color, thick in [(1, '#92bfb6', 2), (2, BLUE, 2.4), (3, GOLD, 3.0)]:
            rays = [(a, b) for a, b in combinations(Q[:k], 2) if height(a, b) == h]
            for a, b in rays:
                g.line(*pos(*a), *pos(*b), color, thick)
            y = 45+34*h
            g.line(xoff+190, y-6, xoff+208, y-6, color, 4)
            g.text(xoff+278, y, f'{len(rays)} of height {h}', 17, NAVY)
        for p in product(range(4), repeat=2):
            g.dot(*pos(*p), 8 if p in Q[:k] else 3, GREEN if p in Q[:k] else PALE, 'white', 1.3)
        g.text(xoff+265, 190, 'W = 16' if k == 7 else 'W = 64/3', 19, GREEN, 800)
    g.line(374, 17, 374, 207, '#c8dbd9', 1.4)
    g.save('seven-eight.svg', 'The same square pattern with one dot omitted on the left. '
           'Teal, blue and orange segments have heights one, two and three.')


def extras():
    g = Sheet(760, 226)
    p1 = ((0, 0), (0, 1), (1, 0), (1, 2), (2, 2))
    p2 = ((0, 0), (0, 1), (1, 2), (2, 0), (2, 2))
    for i, (dots, label) in enumerate([(p1, 'Row 2'), (p2, 'Row 5')]):
        more = candidates(dots, 1)
        x0 = 183+384*i
        def pos(p):
            x, y = p
            return x0+int((x-1)*58), (80 if i else 52)+int(y*48)
        g.text(x0, 20, label, 18, GREEN, 800)
        low = -1 if i else 0
        for x in range(-1, 4):
            g.line(*pos((x, low)), *pos((x, 2)), PALE, 1.3)
        for y in range(low, 3):
            g.line(*pos((-1, y)), *pos((3, y)), PALE, 1.3)
        g.line(*pos(more[0]), *pos(more[-1]), GOLD, 3.8)
        for p in dots:
            g.dot(*pos(p), 9.5, GREEN, 'white', 2)
        for p in more:
            g.dot(*pos(p), 8.4, '#ffedcc', GOLD, 2.8)
        g.text(x0, 209, 'All candidates line up with '+('(0,1).' if not i else '(2,0).'), 16)
    g.save('extra-dots.svg', 'Two examples where the extra dots would make a collinear '
           'triple with a point of the original five.')


if __name__ == '__main__':
    draw_seven_eight()
    extras()
