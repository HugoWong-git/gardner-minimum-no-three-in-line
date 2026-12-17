"""Figures for the proof about n, 2n and 4n."""
from itertools import product
from doubling import example
from figure import block, save, GREEN, AMBER, INK, assess

BLUE = '#3b628f'


def text(svg,x,y,s,size=15,color=INK,bold=False,anchor='middle'):
    svg.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{size}" '
               f'fill="{color}" font-weight="{700 if bold else 400}">{s}</text>')


def chain():
    svg = block('An example of two successive doublings', 'Six original dots in green. '
                'The second grid adds one amber dot, and the last adds nine blue dots.',
                780,324)
    patterns = example()
    assert list(map(len,patterns)) == [6,7,16]
    for i,dots in enumerate(patterns):
        n = 3*(2**i)
        assert not assess(dots, n)
        offset = 10+i*257
        svg.extend([f'<g transform="translate({offset} 10)">',
                    '<rect width="246" height="304" rx="10" fill="white" stroke="#c3d6d3"/>'])
        text(svg,18,31,f'{n} × {n}',20,INK,True,'start')
        text(svg,228,30,f'{len(dots)} dots',17,INK,True,'end')
        dx=188/(n-1)
        svg.append('<g transform="translate(29 60)">')
        for t in range(n):
            p=t*dx
            svg.append(f'<path d="M0 {p:.2f}H188M{p:.2f} 0V188" stroke="#dce7e8"/>')
        for x,y in product(range(1,n+1),repeat=2):
            color,r='#98aeb4',2.2
            for k in range(i+1):
                if (x,y) in [(a*2**(i-k),b*2**(i-k)) for a,b in patterns[k]]:
                    color,r=[GREEN,AMBER,BLUE][k],[11,8.7,6.3][i]
                    break
            svg.append(f'<circle cx="{(x-1)*dx:.2f}" cy="{(y-1)*dx:.2f}" r="{r}" '
                       f'fill="{color}" stroke="white" stroke-width=".8"/>')
        svg.append('</g>')
        text(svg,123,286,['Start with 6','Double and add 1','Double and add 9'][i],
             16, [GREEN,AMBER,BLUE][i],True)
        svg.append('</g>')
    save(svg,'doubling.svg')


def tiles():
    svg = block('The pattern of rewards repeats every four rows and columns',
                'One 4 by 4 tile has twelve 3s, three 11s and one 19. '
                'A diagram of two diagonal lines explains the parity condition.',780,266)
    for z in (10,392):
        svg.append(f'<rect x="{z}" y="10" width="378" height="246" rx="10" fill="white" stroke="#c3d6d3"/>')
    text(svg,31,39,'The last board',18,INK,True,'start')
    text(svg,413,39,'Two special diagonals',18,INK,True,'start')
    for i in range(1,5):
        text(svg,38+36*i,66,i,13)
        text(svg,38,55+36*i,i,13)
        for j in range(1,5):
            k=2 if i==j==4 else 1 if not (i%2 or j%2) else 0
            svg.append(f'<rect x="{22+i*36}" y="{33+j*36}" width="33" height="33" rx="4" '
                       f'fill="{["#e6eef7","#ffe7c6","#08725f"][k]}"/>')
            text(svg,38+i*36,55+j*36,[3,11,19][k],16, [BLUE, AMBER,'white'][k],True)
    for j,(a,b,c) in enumerate([('3','Added last',BLUE),('11','From side 2n',AMBER),
                               ('19','From side n',GREEN)]):
        text(svg,222,93+j*50,a,18,c,True,'start')
        text(svg,222,112+j*50,b,15,INK,False,'start')
    for i in range(8):
        t=425+22*i
        svg.append(f'<path d="M{t} 70V224M425 {70+22*i}H579" stroke="#dce7e8"/>')
    svg.append(f'<path d="M425 70L579 224" stroke="{GREEN}" stroke-width="2.7"/>')
    svg.append(f'<path d="M425 202L557 70" stroke="{AMBER}" stroke-width="2.7"/>')
    for i,j in product(range(1,9),repeat=2):
        strong=i==j or i+j==8
        fill=GREEN if i==j else AMBER if i+j==8 else '#9ab1bb'
        svg.append(f'<circle cx="{403+22*i}" cy="{48+22*j}" r="{4 if strong else 1.7}" fill="{fill}"/>')
    svg.append('<circle cx="491" cy="136" r="7.3" fill="#fff" stroke="#15384f" stroke-width="2"/>')
    for i,(line,col) in enumerate([('At (4,4)',INK),('i − j = 0',GREEN),('i + j = 8',AMBER),
                                   ('Both are',INK),('multiples of 4.',INK)]):
        text(svg,612,95+i*26,line,16,col,i<3,'start')
    save(svg,'rewards.svg')


def graphs():
    svg=block('Axis and diagonal weights', 'The extra axis weight increases near an edge. '
              'The two diagonal weights decline with distance from the center.',780,261)
    for i,name in enumerate(['Extra axis weight','Diagonal weights']):
        svg += [f'<g transform="translate({10+382*i} 10)">',
                '<rect width="378" height="241" rx="10" fill="white" stroke="#c3d6d3"/>']
        text(svg,21,29,name,18,INK,True,'start')
        ymax=1 if i==0 else 3
        for j in range(ymax+1):
            y=190-j*132/ymax
            text(svg,30,y+5,j,14)
            svg.append(f'<path d="M48 {y}H342" stroke="#d7e4e6"/>')
        for j in range(5):
            x=48+j*73.5
            svg.append(f'<path d="M{x} 58V190" stroke="#d7e4e6"/>')
            text(svg,x,211,['0','¼','½','¾','1'][j] if not i else ['0','½','1','1½','2'][j],14)
        if not i:
            svg.append(f'<path d="M48 190H195L342 58" fill="none" stroke="{GREEN}" stroke-width="3.5"/>')
            text(svg,155,93,'F(t) = max(0, 2t − 1)',16,GREEN,True)
        else:
            svg.append(f'<path d="M48 58L268.5 124L342 190" fill="none" stroke="{GREEN}" stroke-width="3.5"/>')
            svg.append(f'<path d="M48 146L195 190H342" fill="none" stroke="{AMBER}" stroke-width="3.5" stroke-dasharray="7 3"/>')
            text(svg,253,84,'Multiple of 4',15,GREEN,True)
            text(svg,138,139,'Other even',15,AMBER,True)
        text(svg,195,232,'Distance t in units of 2n',13,INK)
        svg.append('</g>')
    save(svg,'line-weights.svg')


if __name__ == '__main__':
    chain()
    tiles()
    graphs()
