"""Illustrations for the five-dot coverage theorem."""
from itertools import combinations
from four_figures import Sheet, GREEN, GOLD, NAVY


def draw(fig, cx, cy, width, n, dots, *, show=False, center=None, focus=None):
    def pos(p):
        x, y = p
        return round(cx+(x/(n-1)-.5)*width, 2), round(cy-(y/(n-1)-.5)*width, 2)
    for i in range(n):
        fig.line(*pos((i, 0)), *pos((i, n-1)), '#dce8e8', 1.2)
        fig.line(*pos((0, i)), *pos((n-1, i)), '#dce8e8', 1.2)
    covered = set()
    for (a, b), (c, d) in combinations(dots, 2):
        line = [(x, y) for x in range(n) for y in range(n)
                if (x-a)*(d-b) == (y-b)*(c-a)]
        assert len(set(line) & set(dots)) == 2
        covered.update(line)
        if show:
            main = a == c or b == d or abs(c-a) == abs(d-b)
            fig.line(*pos(line[0]), *pos(line[-1]), '#8abfb3' if main else '#5084ae',
                     2.6 if main else 2)
    for i in range(n):
        for j in range(n):
            p = i, j
            x, y = pos(p)
            if p in dots:
                fig.dot(x, y, 5.8 if n > 9 else 9, GREEN, 'white', 1.5)
            elif p == center:
                fig.dot(x, y, 5.3 if n > 9 else 8, 'white', GOLD, 2.4)
                if n < 9:
                    fig.text(x+18, y-12, 'U', 17, GOLD, 800)
            elif show and p in covered:
                fig.dot(x, y, 3.2, 'white', '#508c8b', 1.5)
            else:
                fig.dot(x, y, 2.1 if n > 9 else 3.1, '#b1c6ce')
    if focus:
        x, y = pos(focus)
        size = width/(n-1)*4
        fig.items.append(f'<rect x="{x-size/2}" y="{y-size/2}" width="{size}" height="{size}" '
                         'stroke="#c87941" stroke-width="1.6" stroke-dasharray="4 4" fill="none"/>')
    return covered


def main():
    a = [(-1, -1), (-1, 1), (1, -1), (1, 1), (0, 2)]
    b = [(-1, -1), (-1, 0), (0, -1), (0, 1), (1, 0)]

    def shift(pattern, i, j):
        return [(x+i, y+j) for x, y in pattern]

    fig = Sheet(820, 346)
    assert len(draw(fig, 197, 162, 286, 13, shift(b, 6, 5),
                    show=True, center=(6, 5), focus=(6, 5))) == 91
    draw(fig, 615, 161, 242, 5, shift(b, 2, 2), center=(2, 2))
    fig.line(360, 161, 465, 161, '#709792', 1.6, '4 6')
    fig.text(197, 336, '91 sites covered on a 13 × 13 grid', 18)
    fig.text(615, 336, 'The five selected sites around U', 18)
    fig.save('cross-five.svg', 'Five green dots, 86 blocked sites and a magnification of the shape.')

    fig = Sheet(820, 272)
    for i, p in enumerate((a, b)):
        x = 202 + 416*i
        draw(fig, x, 122, 208, 7, shift(p, 3, 3), show=True, center=(3, 3))
        fig.text(x, 261, ('A     Square with a fifth dot', 'B     Four neighbors and a corner')[i],
                 19, NAVY, 700)
    fig.save('eight-main.svg', 'Two possible five-dot patterns with eight main pairs on a square grid.')


def intersections():
    fig = Sheet(824, 213)
    for i, (points, extra, inside) in enumerate([
            ([(0,0),(0,1),(1,0),(1,2),(2,2)], [(-1,0),(-1,2),(-2,0),(0,-2)], [(0,2),(1,1)]),
            ([(0,0),(0,1),(1,1),(1,2),(2,0)], [(-1,0),(0,4)], [(0,2),(1,0)])]):
        xx, yy = 145+i*416, (92 if not i else 161)
        def loc(x, y):
            return xx+x*31, yy-y*31
        xl, xh = (-2, 2) if not i else (-1, 2)
        yl, yh = (-2, 2) if not i else (0, 4)
        for y in range(yl, yh+1):
            fig.line(*loc(xl, y), *loc(xh, y), '#c0d5dd', 1.3)
        for x in range(xl, xh+1):
            fig.line(*loc(x, yl), *loc(x, yh), '#c0d5dd', 1.3)
        for (x,y) in points:
            fig.dot(*loc(x,y),7,GREEN,'white',1.3)
        for (x,y) in extra+inside:
            fig.dot(*loc(x,y),6,'white',GOLD if (x,y) in extra else '#48719a',2.7)
        fig.text(264+i*416, 23, f'Shape {i+1}', 19, NAVY, 800)
        for idx,(label,tone) in enumerate([('Selected dot',GREEN),('Inside overlap','#48719a'),
                                          ('Extra overlap',GOLD)]):
            fig.dot(250+i*416, 65+idx*35, 5, tone if not idx else 'white', tone, 2)
            fig.text(328+i*416, 71+idx*35, label, 17, NAVY, 500)
        fig.text(xx+21,199,'Offsets before scaling',16,'#44667a',600)
    fig.save('path-five.svg','Selected dots and required intersections in the first two path shapes.')


if __name__ == '__main__':
    main()
    intersections()
