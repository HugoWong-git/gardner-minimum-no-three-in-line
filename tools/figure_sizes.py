"""Regenerate the illustrations in the full-symmetry size note."""
from figure import GREEN, AMBER, INK, block, save
from square_sizes import INTERVALS, expand, load, mass
from check_grid import assess


def text(svg, x, y, words, size=14, color=INK, anchor='middle', bold=False):
    style = ' font-weight="bold"' if bold else ''
    svg.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{size}" '
               f'fill="{color}"{style}>{words}</text>')


def largest(boards):
    solutions = sorted(boards[36])
    assert len(solutions) == 3 and max(boards) == 36
    svg = block('Three patterns on side 36', 'All the complete fully symmetric '
                'patterns on this side with at most 28 dots. The four amber dots '
                'on each board are on its long diagonals.', 770, 294)
    for i, key in enumerate(solutions):
        dots = expand(36, key)
        assert len(dots) == 28 and not assess(dots, 36)
        svg.extend([f'<g transform="translate({10+254*i} 10)">',
                    '<rect width="242" height="274" fill="white" rx="9" stroke="#c8d9d7"/>'])
        text(svg, 15, 23, 'Pattern '+chr(65+i), 16, GREEN, 'start', True)
        text(svg, 227, 23, '28 dots', 14, INK, 'end')
        svg += ['<g transform="translate(16 42)">',
                '<rect width="210" height="210" fill="#f8fbfa" stroke="#a3bfb9"/>']
        for t in range(6,210,6):
            svg.append(f'<path d="M{t} 0V210M0 {t}H210" stroke="#d7e5e5" stroke-width=".65"/>')
        svg.append('<path d="M0 0L210 210M210 0L0 210" stroke="#c49358" stroke-dasharray="3 3"/>')
        for x, y in dots:
            color = AMBER if x == y or x+y == 37 else GREEN
            svg.append(f'<circle cx="{6*(x-1)}" cy="{6*(y-1)}" r="3.75" fill="{color}" '
                       'stroke="white" stroke-width=".6"/>')
        svg.append('</g></g>')
    save(svg,'sizes-36.svg')


def interval():
    pattern = ((4,2), (6,6), (8,0))
    svg = block('A pattern on nested boards', 'Sixteen dots finish every odd board '
                'from 9 through 17. The new border on side 19 contains unblocked sites.',
                770, 270)
    for i,n in enumerate((9,17,19)):
        points = set(expand(n,pattern))
        openings = set(assess(list(points),n))
        assert bool(openings) == (i == 2)
        svg.extend([f'<g transform="translate({10+254*i} 10)">',
                    '<rect width="242" height="250" fill="white" rx="9" stroke="#c8d9d7"/>'])
        text(svg,121,24,f'{n} × {n}',18,INK,bold=True)
        offset = 121-4.7*(n-1)
        step = 9.4
        radius = step*n/2
        svg.append(f'<rect x="{121-radius:.1f}" y="{125-radius:.1f}" width="{2*radius:.1f}" '
                   f'height="{2*radius:.1f}" stroke="#a4bebd" fill="#f7faf9"/>')
        if n>9:
            svg.append('<rect x="78.7" y="82.7" width="84.6" height="84.6" '
                       'fill="#e4f3ee" stroke="#5f9b91" stroke-dasharray="3 3"/>')
        for y in range(1,n+1):
            for x in range(1,n+1):
                color, r = (GREEN,3.6) if (x,y) in points else (
                    (AMBER,3) if (x,y) in openings else ('#9db4bb',1.2))
                svg.append(f'<circle cx="{offset+step*(x-1):.1f}" cy="{offset+4+step*(y-1):.1f}" '
                           f'r="{r}" fill="{color}"/>')
        note = ['First board that fits', 'Last complete board',f'{len(openings)} sites still open'][i]
        text(svg,121,237,note,15,AMBER if i==2 else GREEN,bold=True)
        svg.append('</g>')
    save(svg,'sizes-interval.svg')


def minima(boards):
    svg = block('The minimum with full symmetry', 'Vertical bars show the minimum '
                'number of dots by side. It decreases on sides 9, 14, 29, 34 and 36.',
                770, 266)
    for k in range(0,33,8):
        y = 212-5.4*k
        svg.append(f'<path d="M45 {y:.1f}H749" stroke="#c6d9d8"/>')
        text(svg,34,round(y+4,1),k,13,INK,'end')
    text(svg,20,22,'Minimum dots',14,GREEN,'start',True)
    text(svg,749,22,'Orange marks a drop',14,AMBER,'end')
    text(svg,396,254,'Side length',14,INK,bold=True)
    previous = 0
    drops = []
    for n in range(2,37):
        k = min(map(mass,boards.get(n,())),default=32)
        color = AMBER if k < previous else GREEN
        if k < previous:
            drops.append(n)
        x, y = 55+(n-2)*20, 212-5.4*k
        svg.append(f'<rect x="{x-7.5}" y="{y:.1f}" width="15" height="{5.4*k:.1f}" '
                   f'fill="{color}" rx="1"/>')
        text(svg,x,230,n,12,color,bold=color==AMBER)
        previous=k
    assert drops == [9,14,29,34,36]
    save(svg,'sizes-minima.svg')


if __name__ == '__main__':
    data = load(INTERVALS)
    largest(data)
    interval()
    minima(data)
