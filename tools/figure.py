#!/usr/bin/env python3
"""Draw the two examples and a small deletion that can be counted by eye."""
from itertools import combinations, product
from pathlib import Path
from check_grid import aligned, assess, read

ROOT = Path(__file__).resolve().parents[1]
INK = '#173449'
GREEN = '#08725f'
AMBER = '#a45707'


def block(title, description, width, height):
    return [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" role="img">',
            '<title>'+title+'</title><desc>'+description+'</desc>',
            f'<rect width="{width}" height="{height}" fill="#f0f5f4" rx="15"/>',
            f'<g fill="{INK}" font-size="11" font-family="Lato, Arial, sans-serif">']


def save(svg, filename):
    svg.append('</g></svg>')
    (ROOT/'docs'/filename).write_text('\n'.join(svg)+'\n', encoding='utf-8')


def panel(origin, n, name):
    pts = read(ROOT/'examples'/(name+'.txt'))
    assert len(pts) == 12 and assess(pts, n) == []
    svg = [f'<g transform="translate({origin},10)">',
           '<rect width="360" height="382" rx="13" fill="white" stroke="#c4d7d6"/>',
           f'<text x="24" y="31" font-weight="bold" font-size="18">{n} × {n}  ·  12 dots</text>']
    step = 266/(n-1)
    for i in range(n):
        x, y = 52 + step*i, 64 + step*i
        svg += [f'<path d="M52 {y:.2f}H318M{x:.2f} 64V330" stroke="#e0e9e9"/>',
                f'<text x="31" y="{y+3.5:.2f}" text-anchor="middle">{i+1}</text>',
                f'<text x="{x:.2f}" y="50" text-anchor="middle">{i+1}</text>']
    for a, b in product(range(n), repeat=2):
        dot = (a+1, b+1) in pts
        color = GREEN if dot else '#9ab0b7'
        svg.append(f'<circle cx="{52+step*a:.2f}" cy="{64+step*b:.2f}" '
                   f'r="{7.6 if dot else 1.9}" fill="{color}"/>')
    svg.append(f'<text x="24" y="361" font-size="15">All {n*n-12} empty sites are blocked.</text></g>')
    return svg


def illustration():
    svg = block('Two complete boards', 'Green dots block all unused gray sites on both boards.', 758, 402)
    svg += panel(12, 13, 'twelve')
    svg += panel(386, 14, 'fourteen')
    save(svg, 'grids.svg')


def loss():
    corners = [(1, 1), (5, 1), (1, 5), (5, 5)]
    svg = block('Deleting the upper left dot', 'The center stays blocked. Eight other sites '
                'lose their only blocking pair, giving a loss of eight.', 760, 238)
    def count(item, dots):
        if item in dots:
            return 0
        return sum(aligned(a, b, item) for a, b in combinations(dots, 2))

    grid = list(product(range(1, 6), repeat=2))
    before = {p: count(p, corners) for p in grid}
    assert sum(v == 1 for v in before.values()) == 16
    for j in (0, 1):
        dots = corners[j:]
        after = {p: count(p, dots) for p in grid}
        lost = {p for p in grid if before[p] and not after[p]}
        h = sum(bool(x) for x in after.values())
        assert len(lost) == 8*j and h == 17-8*j
        left = 31+368*j
        svg.append(f'<g transform="translate({left},54)">')
        for i in range(5):
            svg.append(f'<path d="M0 {36*i}H144M{36*i} 0V144" stroke="#cbdadb"/>')
        for a, b in combinations(dots, 2):
            svg.append(f'<path d="M{36*(a[0]-1)} {36*(a[1]-1)}L{36*(b[0]-1)} {36*(b[1]-1)}" '
                       'stroke="#6ea498" stroke-width="2"/>')
        for p in grid:
            x,y = (36*(t-1) for t in p)
            if p in dots:
                svg.append(f'<circle cx="{x}" cy="{y}" r="9" fill="{GREEN}"/>')
            elif p in lost:
                svg.append(f'<circle cx="{x}" cy="{y}" r="6.5" fill="#ffde9b" stroke="{AMBER}" stroke-width="2"/>')
            elif after[p]:
                svg.append(f'<circle cx="{x}" cy="{y}" r="4.5" fill="{INK}"/>')
            else:
                svg.append(f'<circle cx="{x}" cy="{y}" r="2.5" fill="#9eb7bc"/>')
        svg.append('<circle cx="72" cy="72" r="10" fill="none" stroke="#41779e" stroke-width="2.3"/>')
        rows = [('Four dots', '17 blocked', 'The center has', 'two blocking pairs.'),
                ('Three dots', '9 blocked', 'Eight sites reopen.', 'The center stays', 'blocked.')][j]
        for i, line in enumerate(rows):
            y = [18, 46, 81, 103, 125][i]
            fill = GREEN if i == 0 else AMBER if i == 2 and j else INK
            svg.append(f'<text x="172" y="{y}" font-size="{19 if i<2 else 16}" fill="{fill}" '
                       f'font-weight="{700 if i<2 else 400}">{line}</text>')
        svg.append('</g>')
    save(svg, 'loss.svg')


def sequence():
    svg = block('An eight-dot start and four moves', 'First use the two marked sites '
                'in row 12. Then use the two marked sites in row 1.', 790, 288)
    ten = read(ROOT/'examples'/'ten-open.txt')
    eight = [p for p in ten if p[1] != 12]
    top = [(6, 1), (7, 1)]
    for k, (dots, moves, title, detail) in enumerate([
            (eight, set(ten)-set(eight), '8 dots  ·  154 covered', 'Add (4,12) and (9,12).'),
            (ten, set(top), '10 dots  ·  167 covered', 'Add (6,1) and (7,1).'),
            (ten+top, set(), '12 dots  ·  169 covered', 'Every empty site is blocked.')]):
        opened = set(assess(dots))
        assert len(opened) == [15, 2, 0][k] and moves <= opened
        svg += [f'<g transform="translate({13+259*k},12)">',
                '<rect width="246" height="264" rx="12" fill="white" stroke="#bfd6d6"/>',
                f'<text x="123" y="25" text-anchor="middle" font-size="17" font-weight="bold">{title}</text>']
        for i in range(13):
            svg.append(f'<path d="M33 {47+15*i}H213M{33+15*i} 47V227" stroke="#dfe8e8"/>')
        for a,b in product(range(13), repeat=2):
            pos = (a+1,b+1)
            if pos in dots:
                style = f'r="5.9" fill="{GREEN}"'
            elif pos in moves:
                style = f'r="5.8" fill="#ffdf9d" stroke="{AMBER}" stroke-width="2.3"'
            elif pos in opened:
                style = 'r="3.3" fill="#ffeace" stroke="#c48742"'
            else:
                style = 'r="1.5" fill="#99b1b8"'
            svg.append(f'<circle cx="{33+15*a}" cy="{47+15*b}" {style}/>')
        svg += [f'<text x="123" y="251" text-anchor="middle" font-size="15">{detail}</text>', '</g>']
    save(svg, 'sequence.svg')


if __name__ == '__main__':
    illustration()
    loss()
    sequence()
