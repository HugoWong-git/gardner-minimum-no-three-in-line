"""Draw the patterns, a blocking line and a centered crop from the saved coordinates."""
from figure import GREEN, AMBER, INK, block, save
from large import read


def seeds(n, dots):
    """Top wedge, with column at least row. Here both sides are even."""
    small = [(x,y) for x,y in dots if y <= x <= (n+1)//2]
    images = {(a,b) for x,y in small for i,j in ((x,y), (y,x))
              for a in (i,n+1-i) for b in (j,n+1-j)}
    if images != set(dots):
        raise ValueError(f'The side-{n} diagram requires full square symmetry')
    return small


def board(svg, offset, n):
    dots = read(n)
    wedge = seeds(n, dots)
    assert len(wedge) == 11 and len(dots) == 84
    d = 304/(n-1)
    svg += [f'<g transform="translate({offset} 10)">',
            '<rect width="366" height="398" rx="12" fill="white" stroke="#c6d8d6"/>',
            f'<text x="24" y="31" font-size="19" font-weight="bold">{n} × {n}</text>',
            f'<text x="341" y="30" text-anchor="end" font-size="15">{len(dots)} dots</text>',
            '<g transform="translate(31 50)">',
            '<rect width="304" height="304" fill="#f2f7f6" stroke="#9bbeb7"/>',
            '<path d="M0 0H152V152Z" fill="#ffe6be"/>',
            '<path d="M0 0L304 304M0 304L304 0M152 0V304M0 152H304" '
            'fill="none" stroke="#bdd6d0" stroke-dasharray="3,3"/>']
    for x,y in dots:
        color = AMBER if (x,y) in wedge else GREEN
        svg.append(f'<circle cx="{(x-1)*d:.3f}" cy="{(y-1)*d:.3f}" r="2.6" fill="{color}"/>')
    svg += ['</g>',f'<text x="183" y="383" text-anchor="middle" font-size="15">'
            f'{n*n-len(dots):,} blocked sites</text>', '</g>']


def panels():
    svg = block('Eighty-four dots on two grids',
                'Each orange wedge contains eleven starting dots. Reflecting the wedge '
                'in the square’s axes generates the other dots.', 762, 418)
    board(svg, 10, 96)
    board(svg, 386, 100)
    save(svg, 'large-sets.svg')


def line():
    a, b = (86,1), (11,96)
    chain = [(86-15*j, 1+19*j) for j in range(6)]
    assert set(chain) & set(read(96)) == {a,b}
    svg = block('Six sites on a single straight line',
                'From column 86 and row 1 move fifteen columns left and nineteen rows down each time. '
                'The site at column 56 and row 39 is blocked.', 762, 290)
    svg += ['<rect x="10" y="10" width="338" height="270" rx="11" fill="white"/>',
            '<path d="M271 32L91 260" fill="none" stroke="#b26119" stroke-width="2.5"/>',
            '<path d="M271 32H235V77.6" fill="none" stroke="#699f96" stroke-width="1.5"/>']
    for j, (x,y) in enumerate(chain):
        u,v = 271-j*36, 32+j*45.6
        fill = GREEN if j in (0,5) else 'white'
        pen = GREEN if j in (0,5) else AMBER
        if j == 2:
            svg.append(f'<circle cx="{u}" cy="{v}" r="12" fill="#fde4be"/>')
        svg += [f'<circle cx="{u}" cy="{v}" r="5.4" fill="{fill}" stroke="{pen}" stroke-width="2.4"/>',
                f'<text x="{u+15}" y="{v+5}" font-size="15" fill="{pen}" '
                f'font-weight="bold">({x},{y})</text>']
    svg += ['<text x="32" y="40" font-size="17" font-weight="bold">One step</text>',
            '<text x="32" y="66" font-size="16">15 left, 19 down</text>',
            '<g transform="translate(374 41)" font-size="18">',
            f'<text y="0" font-size="14" fill="{GREEN}" font-weight="bold" letter-spacing="1">CHECK ONE SITE</text>',
            '<text y="37" font-size="23" font-weight="bold">Why is (56,39) blocked?</text>',
            '<text y="82">To the first dot</text><text y="82" x="325" text-anchor="end">(30, −38)</text>',
            '<text y="116">To the other dot</text><text y="116" x="325" text-anchor="end">(−45, 57)</text>',
            '<path d="M0 139H326" stroke="#bdd6d0"/>',
            '<text y="173" font-weight="bold">30 × 57 = (−38) × (−45)</text>',
            f'<text y="208" fill="{AMBER}">Both products are 1,710.</text>', '</g>']
    save(svg, 'large-line.svg')


if __name__ == '__main__':
    panels()
    line()
