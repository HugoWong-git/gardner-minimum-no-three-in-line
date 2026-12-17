"""Draw all three illustrations for the pencil-and-paper proof as SVG."""
from html import escape
from pathlib import Path
from itertools import product

folder = Path(__file__).resolve().parents[1]/'docs'
ink, muted, green, amber = '#142f42', '#536d7d', '#006b5c', '#b84e12'


def begin(height, title):
    parts.clear()
    parts.extend([f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 640 {height}" role="img">',
                  f'<title>{escape(title)}</title>',
                  '<g font-family="Lato,Arial,sans-serif">'])


def text(x, y, label, size=13, color=ink, bold=False):
    weight = 'bold' if bold else 'normal'
    parts.append(f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{weight}" '
                 f'fill="{color}" text-anchor="middle">{escape(str(label))}</text>')


def circle(x, y, r, color=green):
    parts.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{color}"/>')


def line(x, y, u, v, width=1, color='#cadee1'):
    parts.append(f'<path d="M{x} {y}L{u} {v}" stroke="{color}" stroke-width="{width}"/>')


def rect(x, y, w, h, color='#f1f7f6', r=0):
    parts.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{r}" fill="{color}"/>')


def end(name):
    parts.append('</g></svg>')
    (folder/(name+'.svg')).write_text('\n'.join(parts)+'\n')


parts = []
begin(308, 'A full row and a line that advances two columns per row')
for j, name in enumerate(['A row through two dots', 'A step of two across and one down']):
    d = 324*j
    rect(d, 0, 316, 308, '#f2f7f7', 9)
    text(d+158, 23, name, 14, ink, True)
    def pt(x, y):
        return d+50+x*18, 44+y*18
    for u in range(13):
        line(*pt(0,u), *pt(12,u))
        line(*pt(u,0), *pt(u,12))
    for x,y in product(range(13), repeat=2):
        circle(*pt(x,y), 1.45, '#91a9b1')
    run = ([(x, 6) for x in range(13)] if j == 0 else [(2*i, 3+i) for i in range(7)])
    line(*pt(*run[0]), *pt(*run[-1]), 2.1, '#088471')
    for i,(x,y) in enumerate(run):
        if i in (len(run)//2-1, len(run)//2+1):
            circle(*pt(x,y), 6.6)
        else:
            circle(*pt(x,y), 4.5, '#08796b')
            circle(*pt(x,y), 2.75, '#ffffff')
    text(d+158, 290, ['13 sites · 11 empty sites blocked','7 sites · 5 empty sites blocked'][j], 14, green, True)
end('lines')

begin(229, 'Removing the three paired rows and columns leaves 100 positions')
dots = {(1,5), (1,9), (5,1), (9,1), (5,13), (9,13), (13,5)}
rows = {1, 5, 13}
cols = {1, 5, 9}
rect(0, 0, 640, 229, '#f3f7f7', 9)
text(135, 21, 'Seven dots on 13 × 13', 14, ink, True)
text(506, 21, 'Ten rows and ten columns left', 14, ink, True)
for a in range(1,14):
    if a in cols:
        rect(51+12*a-5, 39, 10, 154, '#b9dfd6', 2)
    if a in rows:
        rect(58, 32+12*a-5, 154, 10, '#b9dfd6', 2)
for x,y in product(range(1,14), repeat=2):
    dot = (x,y) in dots
    circle(51+12*x, 32+12*y, 4.9 if dot else 1.8, green if dot else muted)
line(275, 116, 364, 116, 2, green)
line(364, 116, 356, 110, 2, green)
line(364, 116, 356, 122, 2, green)
text(320, 81, 'Cross out', 13, ink, True)
text(320, 99, 'paired lines', 13, ink, True)
text(320, 141, 'Keep the order', 12, muted)
for i,j in product(range(10), repeat=2):
    circle(434+16*i,44+16*j,2.3,muted)
text(135, 216, 'Three paired rows and columns', 12, muted)
text(506, 216, '100 sites still to account for', 12, muted)
end('crossout')

begin(268, 'Rank diagrams. An opposite line can pass through the highlighted site only once.')
for j in [0,1]:
    d = j*324
    rect(d, 0, 316, 268, '#f4f8f8', 9)
    text(158+d, 21, ['A    The three central diagonals', 'B    Two neighboring diagonals'][j], 14, ink, True)
    def pt(r,c):
        return d+89+(c-1)*17, 55+(r-1)*17
    for i in range(1,11):
        text(pt(i,i)[0], 41, i, 11, muted)
        text(d+68, pt(i,i)[1]+4, i, 11, muted)
    for r,c in product(range(1,11), repeat=2):
        band = (c-r in (0,1) if j else abs(c-r)<=1)
        x,y = pt(r,c)
        rect(x-7.8, y-7.8, 15.6, 15.6, '#8bcabd' if band else '#deeaed', 1.6)
    # The full falling diagonal illustrates the maximum 4+4 or 4+5 split.
    line(*pt(1,10), *pt(10,1), 1.8, amber)
    for r in range(1,11):
        c=11-r
        if c-r in ((0,1) if j else (-1,0,1)):
            continue
        circle(*pt(r,c), 4.4, amber)
    if j:
        x,y=pt(6,5)
        circle(x,y,7.2,ink)
        circle(x,y,5.6,'#ffffff')
        circle(x,y,4.3,amber)
    text(d+158,237,['At most 4 + 4 outside the band','At most 4 + 5 outside the strip'][j], 13, green, True)
    text(d+158,255,['Teal marks the 28 central sites.','Five on the lower side requires (6, 5).'][j], 12, muted)
end('bands')
