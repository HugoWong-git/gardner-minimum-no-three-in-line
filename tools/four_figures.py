"""Generate the geometric diagrams for the small-cardinality theorem."""
from html import escape
from itertools import combinations
from pathlib import Path

OUT = Path(__file__).resolve().parents[1]/'docs'
NAVY, GREEN, AQUA, GOLD = '#112f43', '#036956', '#a9d7cc', '#c56215'


class Sheet:
    def __init__(self, w, h):
        self.w, self.h = w, h
        self.items = []

    def dot(self, x, y, r, color, stroke='none', width=0):
        self.items.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{color}" '
                          f'stroke="{stroke}" stroke-width="{width}"/>')

    def line(self, x, y, u, v, color, width, dash=''):
        self.items.append(f'<path d="M{x} {y}L{u} {v}" stroke="{color}" stroke-width="{width}" '
                          f'stroke-linecap="round" stroke-dasharray="{dash or "none"}"/>')

    def text(self, x, y, content, size=16, color=NAVY, weight=600):
        self.items.append(f'<text x="{x}" y="{y}" text-anchor="middle" fill="{color}" '
                          f'font-family="Lato,Arial,sans-serif" font-weight="{weight}" '
                          f'font-size="{size}">{escape(content)}</text>')

    def save(self, name, alt):
        (OUT/name).write_text(
            f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {self.w} {self.h}" '
            f'role="img" aria-label="{escape(alt)}">\n'+'\n'.join(self.items)+'\n</svg>\n')


def panel(fig, cx, cy, width, n, dots, lines, marked=None, middle=False):
    def xy(x, y):
        return (round(cx+(x/(n-1)-.5)*width, 2), round(cy+(y/(n-1)-.5)*width, 2))

    marked = marked or set()
    for i in range(n):
        fig.line(*xy(i, 0), *xy(i, n-1), '#e1ebec', 1.3)
        fig.line(*xy(0, i), *xy(n-1, i), '#e1ebec', 1.3)
    covered = set()
    for (a, b), (c, d) in lines:
        cells = [(x, y) for x in range(n) for y in range(n)
                 if (x-a)*(d-b) == (y-b)*(c-a)]
        covered.update(cells)
        color = '#71b3a5' if a == c or b == d else '#5481ac'
        fig.line(*xy(*cells[0]), *xy(*cells[-1]), color, 3.6)
    for x in range(n):
        for y in range(n):
            p = (x, y)
            if p in dots:
                fig.dot(*xy(*p), 6.5, GREEN, 'white', 1.3)
            elif p in marked:
                fig.dot(*xy(*p), 6, '#fff3df', GOLD, 2.5)
            elif p in covered:
                fig.dot(*xy(*p), 3.4, 'white', '#458d89', 1.8)
            else:
                fig.dot(*xy(*p), 2.6, '#adbec6')
    if middle:
        fig.dot(cx, cy, 5, '#fff3df', GOLD, 2)
    return xy, covered


def parity():
    fig = Sheet(840, 300)
    for i, (n, a, b, label, sub) in enumerate([
            (6, 1, 4, '6 × 6', 'Between sites'),
            (7, 1, 5, '7 × 7', 'One overlap'),
            (7, 1, 4, '7 × 7', 'One shorter line')]):
        x = 140+280*i
        points = [(a, a), (a, b), (b, a), (b, b)]
        _, covered = panel(fig, x, 143, 198, n, points, combinations(points, 2),
                           {(3, 3)} if i == 1 else set(), middle=i == 0)
        assert len(covered) == 6*n-8-(n % 2)
        fig.text(x, 21, label, 20, GREEN, 800)
        fig.text(x, 272, sub, 19)
        fig.text(x, 295, f'{len(covered)} sites covered', 16, '#496578', 400)
    fig.save('parity.svg', 'Centered squares on boards of even and odd sides and a shifted odd-board example.')


def overlap():
    fig = Sheet(800, 258)
    o, a, b, d = (3, 3), (5, 5), (1, 5), (5, 3)
    q = [o, a, b, d]
    # The left panel only needs two main diagonals. Their four selected
    # endpoints are disjoint. The right panel illustrates the forced point.
    p = [(1, 1), (5, 5), (1, 5), (5, 1)]
    panel(fig, 200, 109, 196, 7, p, [(p[0], p[1]), (p[2], p[3])], {o})
    coords, _ = panel(fig, 600, 109, 196, 7, q,
                      [(o, a), (o, b), (o, d), (a, b), (d, a)], {(5, 1)})
    for p, label, dx, dy in [(a, 'A', 15, 19), (b, 'B', -16, 19), (o, 'O', 0, -12),
                             (d, 'D', 16, -9), ((5, 1), 'E', 16, -6)]:
        x, y = coords(*p)
        fig.text(x+dx, y+dy, label, 17, GOLD if label == 'E' else NAVY, 800)
    fig.text(200, 244, 'Empty center, counted twice', 18)
    fig.text(600, 244, 'Occupied center, E counted twice', 18)
    fig.save('overlap.svg', 'The two possible cases for the center, with a forced overlap in orange.')


def triangles():
    fig = Sheet(800, 242)
    for i, s in enumerate([[(1, 1), (5, 5), (5, 1)], [(3, 3), (1, 1), (5, 1)]]):
        x = 200+400*i
        _, covered = panel(fig, x, 102, 176, 7, s, combinations(s, 2))
        assert len(covered) == 18
        fig.text(x, 224, ['One long diagonal', 'Two long diagonals'][i], 18)
    fig.save('triads.svg', 'Two types of optimal triples on a seven by seven board.')


if __name__ == '__main__':
    parity()
    overlap()
    triangles()
