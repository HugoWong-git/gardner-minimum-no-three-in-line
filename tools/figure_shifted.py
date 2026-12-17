"""Generate the two-strip illustration and local diagonal counts."""
from itertools import product
from figure import INK, GREEN, AMBER, block, save
from figure_doubling import BLUE, text
from shifted import construct, omit
from check_grid import assess


def stages():
    p = 7
    n = 4*p
    c, initial, first, transfer, second = construct(p)
    assert [len(pts) for pts in (initial,first,transfer,second)] == [22,42,15,45]
    assert c == 2 and not assess(first,n) and not assess(second,n)
    opposite = {(x,y) for x,y in first if p < x <= 3*p}
    assert {(2*(x-p),y) for x,y in opposite} == set(transfer)
    svg = block('Two completions on a 28 by 28 board',
                'A green set of 22 dots grows to 42. The 15 amber dots in the '
                'central columns seed the second set, which grows to 45.',850,275)
    for k, pts in enumerate((initial,first,transfer,second)):
        svg.append(f'<g transform="translate({10+210*k} 10)">')
        svg.append('<rect width="200" height="255" rx="10" fill="white" stroke="#c4d7d6"/>')
        text(svg,100,24,['Start','First completion','Copy and stretch','Second completion'][k],16,INK,True)
        svg.append('<g transform="translate(13 38)">')
        h = 174/n
        svg.append('<rect width="174" height="174" fill="#f6f9f9" stroke="#c4d7d6"/>')
        if k==0:
            for x in (0,130.5):
                svg.append(f'<rect x="{x}" width="43.5" height="174" fill="#d9f2e8"/>')
        if k==1:
            svg.append('<rect x="43.5" width="87" height="174" fill="#fff0d9"/>')
        def dot(x,y,color,r):
            svg.append(f'<circle cx="{(x-.5)*h:.2f}" cy="{(y-.5)*h:.2f}" r="{r}" fill="{color}"/>')
        for x,y in product(range(1,n+1),repeat=2):
            if (x,y) in pts:
                color = GREEN if k==0 or k==1 and (x,y) in initial else BLUE
                if k==1 and (x,y) in opposite or k>=2 and (x,y) in transfer:
                    color = AMBER
                dot(x,y,color,2.86)
            elif k<2 and y%2==1 or k>=2 and x%2==y%2==0:
                dot(x,y,'#bdcdcf',.77)
        svg.append('</g>')
        text(svg,100,238,['22 starting dots','42 dots in all','15 copied dots','45 dots in all'][k],
             16,[GREEN,INK,AMBER,INK][k],True)
        svg.append('</g>')
    save(svg,'shifted.svg')


def collisions():
    p = 13
    svg = block('Two ways to avoid three equal diagonal intercepts',
                'A hollow circle with a cross denotes a deleted corner. On every '
                'vertical stack at most two solid circles remain.',810,284)
    for k, (u,w,caption) in enumerate([(2,5,'Equal labels'),(2,8,'Different labels')]):
        t = u*w % p
        svg.append(f'<g transform="translate({10+400*k} 10)">')
        svg.append('<rect width="390" height="264" rx="10" fill="white" stroke="#c4d7d6"/>')
        text(svg,19,30,caption,18,GREEN,True,'start')
        text(svg,370,30,f'p = {p}   ·   t = {t}',16,INK,True,'end')
        bins = []
        for a,b in ((u,w),(w,u)):
            l = 1 if 2*b < p else -2
            cut = omit(a,b,p)
            bins.append([(a+b+(l+3*(i+j))*p,cut==(i,j)) for i,j in product(range(2),repeat=2)])
        ticks = sorted({h for layer in bins for h,_ in layer})
        for j,h in enumerate(ticks):
            x = 131+j*(222/(len(ticks)-1))
            svg.append(f'<path d="M{x} 52V189" stroke="#cbdbd6" stroke-dasharray="3 3"/>')
            text(svg,x,209,str(h).replace('-','−'),15,INK,True)
            assert sum(not cut for layer in bins for pos,cut in layer if pos==h)<=2
            for r in range(2):
                group = [cut for pos,cut in bins[r] if pos==h]
                for i,cut in enumerate(group):
                    y = 81+70*r+21*(i-(len(group)-1)/2)
                    color = [GREEN,BLUE][r]
                    svg.append(f'<circle cx="{x}" cy="{y}" r="8.3" fill="{color if not cut else "white"}" stroke="{color if not cut else AMBER}" stroke-width="1.7"/>')
                    if cut:
                        svg.append(f'<path d="M{x-5} {y-5}l10 10m0 -10l-10 10" stroke="{AMBER}" stroke-width="2"/>')
        for j,(a,b) in enumerate(((u,w),(w,u))):
            text(svg,19,87+70*j,f'({a}, {b})',17,[GREEN,BLUE][j],True,'start')
        text(svg,19,209,'X + Y',15,INK,True,'start')
        text(svg,195,242,'Each column has at most two solid dots.',15,INK)
        svg.append('</g>')
    save(svg,'shifted-chords.svg')


def prefixes():
    svg = block('Nested complete placements on sides 5, 6, 7 and 8',
                'At size 5 eight dots cover the board. The next two steps need no new dots. '
                'Size 8 adds two more dots, shown in amber.',810,247)
    dots = []
    for n in range(1,9):
        boundary = [(n,y) for y in range(1,n+1)] + [(x,n) for x in range(1,n)]
        for a in boundary:
            if a in assess(dots,n):
                dots.append(a)
        assert not assess(dots,n)
        if n<5:
            continue
        assert len(dots) == (8 if n<8 else 10)
        svg.append(f'<g transform="translate({10+200*(n-5)} 10)">')
        svg.append('<rect width="190" height="227" rx="9" fill="white" stroke="#c4d7d6"/>')
        text(svg,95,25,f'{n} × {n}',17,INK,True)
        dx = 19.7
        start = 95-dx*(n-1)/2
        end = 112-dx*(n-1)/2
        svg.append(f'<g transform="translate({start:.2f} {end:.2f})">')
        extent=(n-1)*dx
        svg.append(f'<path d="M0 {extent:.1f}H{extent:.1f}V0" fill="none" '
                   'stroke="#d4eeeb" stroke-width="14" stroke-linejoin="round" stroke-linecap="round"/>')
        for t in range(n):
            q=dx*t
            svg.append(f'<path d="M0 {q:.1f}H{extent:.1f}M{q:.1f} 0V{extent:.1f}" stroke="#c5d6d9"/>')
        for x,y in product(range(1,n+1),repeat=2):
            color, r = (AMBER if max(x,y)==8 else GREEN,5.8) if (x,y) in dots else ('#8da7ad',1.7)
            svg.append(f'<circle cx="{dx*(x-1):.1f}" cy="{dx*(y-1):.1f}" r="{r}" fill="{color}"/>')
        svg.append('</g>')
        text(svg,95,211,['8 dots','Still 8','Still 8','10 dots'][n-5],16,AMBER if n==8 else GREEN,True)
        svg.append('</g>')
    save(svg,'shells.svg')


def far_rows():
    """Ordinary labels pair off to delete corners toward opposite edges."""
    p, u, r = 13, 3, 2
    svg = block('The two farther rows', 'At p = 13, r = 2 and u = 3, the ordinary '
                'residues 6 and 7 give one cut in row 43 and one in row 9. '
                'The two rectangles belong to different levels.', 810,258)
    for k,w in enumerate((3*r,p-3*r)):
        svg.append(f'<g transform="translate({10+400*k} 9)">')
        svg.append('<rect width="390" height="240" rx="10" fill="white" stroke="#c3d6d3"/>')
        y0=p+(1-2*k)*2*r
        y1=y0+2*p
        cut=omit(u,w,p)
        assert cut == (0,1-k)
        text(svg,19,28,f'w = {w}   ·   level {u*w%p}',17,GREEN,True,'start')
        text(svg,370,28,f'Delete row {y1 if not k else y0}',16,AMBER,True,'end')
        step=3.23
        def ys(y):
            return 136+(y-26)*step
        svg.append('<rect x="63" y="52" width="258" height="168" fill="#f6f9f9" stroke="#c4d7d6"/>')
        svg.append('<path d="M63 136H321" stroke="#97b3ae" stroke-dasharray="4 3"/>')
        text(svg,52,141,'26',14,INK,False,'end')
        svg.append(f'<path d="M81 {ys(y0):.2f} H276 V{ys(y1):.2f} H81 Z" '
                   'fill="none" stroke="#5f807f" stroke-width="1.6"/>')
        for j,y in enumerate((y0,y1)):
            far = j == 1-k
            color = AMBER if far else GREEN
            a=ys(y)
            text(svg,52,a+5,str(y),15,color,True,'end')
            if far:
                svg.append(f'<path d="M63 {a:.2f}H321" stroke="{AMBER}" stroke-width="2"/>')
                mid=(136+a)/2
                svg.append(f'<path d="M318 136h16m-8 0V{a:.2f}m-8 0h16" stroke="{AMBER}" fill="none"/>')
                text(svg,349,mid+5,str(abs(y-26)),15,AMBER,True)
            for i,x in enumerate((81,276)):
                deleted = cut == (i,j)
                c=AMBER if deleted else GREEN
                svg.append(f'<circle cx="{x}" cy="{a:.2f}" r="7.5" fill="{("white" if deleted else c)}" '
                           f'stroke="{c}" stroke-width="2"/>')
                if deleted:
                    svg.append(f'<path d="M{x-4} {a-4:.2f}l8 8m0 -8l-8 8" stroke="{c}" stroke-width="1.7"/>')
        svg.append('</g>')
    save(svg,'shifted-rows.svg')


if __name__ == '__main__':
    stages()
    far_rows()
    collisions()
    prefixes()
