"""Typeset a research note or the combined manuscript with --report.
Use --html-only then --pdf-only if Markdown and Playwright use different Python installations.
"""
from argparse import ArgumentParser
from pathlib import Path
import re

parser=ArgumentParser(description=__doc__)
# Option, output basename, CSS class, running title, running subtitle.
documents = {
    'report': ('gardner-minimum-no-three-in-line-all-slopes', 'overview', 'RESEARCH OVERVIEW', 'DECEMBER 2026'),
    'note': ('Research-note', 'note', 'COMPUTATIONAL RESEARCH NOTE', '13 × 13 AND 14 × 14'),
    'hand': ('By-hand', 'hand', 'PENCIL-AND-PAPER PROOF', '13 × 13'),
    'symmetry': ('Symmetry', 'sym', 'SYMMETRY AND COMPLETENESS', '13 × 13 AND 14 × 14'),
    'four': ('Four-dots', 'four', 'PENCIL-AND-PAPER PROOF', 'ALL SQUARES'),
    'five': ('Five-dots', 'five', 'PENCIL-AND-PAPER PROOF', 'FIVE DOTS'),
    'six': ('Six-dots', 'six', 'COVERAGE ON SQUARE GRIDS', 'SIX DOTS'),
    'heights': ('Seven-eight', 'heights', 'COVERAGE ON SQUARE GRIDS', 'SEVEN AND EIGHT DOTS'),
    'fixed': ('Fixed-size', 'fixed', 'A GENERAL THEOREM', 'FIXED NUMBER OF DOTS'),
    'large': ('Large-grids', 'large', 'EXPLICIT CONSTRUCTIONS', 'SIDES 32 THROUGH 100'),
    'sizes': ('Square-sizes', 'sizes', 'FULL SQUARE SYMMETRY', 'UP TO 28 DOTS'),
    'threshold': ('Threshold', 'threshold', 'A LOWER BOUND FOR EVERY SQUARE', 'SIDES 13 AND UP'),
    'doubling': ('Doubling', 'doubling', 'A THEOREM FOR EVERY POSITIVE INTEGER', 'THREE BOARD SIZES'),
    'shifted': ('Shifted', 'shifted', 'TWO COMPLETIONS ON ONE GRID', 'A UNIFORM BOUND'),
}
select = parser.add_mutually_exclusive_group()
for key, values in documents.items():
    select.add_argument('--'+key, dest='document', action='store_const', const=key,
                        help='Build '+values[0]+'.pdf')
parser.set_defaults(document='note')
parser.add_argument('--browser', help='Path to a local Chromium executable')
stage=parser.add_mutually_exclusive_group()
stage.add_argument('--html-only', action='store_true')
stage.add_argument('--pdf-only', action='store_true')
args=parser.parse_args()
root=Path(__file__).resolve().parents[1]
work=root/'build'
work.mkdir(exist_ok=True)
title,category,label,size=documents[args.document]
html=work/(title+'.html')
pdf=root/'docs'/(title+'.pdf')


def source_path(key):
    # The introduction and small-grid proof retain their existing public URLs.
    stem={'report': 'Report', 'note': 'Proof'}.get(key, documents[key][0])
    return root/'docs'/(stem+'.md')


css="""
@page{size:A4;margin:0}
*{box-sizing:border-box}
body{margin:0;background:#e7eded;font:12pt/1.43 'Liberation Serif',Georgia,serif;color:#132e41}
section{width:210mm;height:297mm;background:#fff;position:relative;break-after:page;
        padding:15mm 18mm;margin:7mm auto}
section:last-child{break-after:auto}
header,footer{display:flex;justify-content:space-between;font:bold 9pt/1.3 Lato,Arial,sans-serif;letter-spacing:.085em;color:#096958}
header{border-bottom:1px solid #7eb3ab;padding-bottom:3mm}
footer{position:absolute;bottom:11mm;left:18mm;right:18mm;border-top:1px solid #7eb3ab;padding-top:2.3mm}
h1,h2,h3,p{margin:0}
h1,h2{font-size:23pt;line-height:1.1;font-weight:normal;letter-spacing:-.021em;margin:5.4mm 0 4.2mm}
h1{font-size:25pt;margin-bottom:1mm}
h1+p{font:10pt Lato,Arial,sans-serif;color:#4a6372;margin-bottom:5mm;text-align:left}
h3,section:first-of-type h2{font:800 12.5pt Lato,Arial,sans-serif;letter-spacing:0;color:#076653;margin:4.5mm 0 1.8mm}
p,li{margin-bottom:3mm;text-align:justify;hyphens:auto}
p:has(img){margin:3.4mm auto}
img{display:block;width:95%;margin:auto}
strong{color:#092e40}
a{color:#05655a;text-decoration:underline;text-underline-offset:2px}
code{font:9.8pt 'DejaVu Sans Mono',monospace}
p.formula{background:#ecf6f3;border-left:3px solid #067563;padding:2.5mm 3.6mm;text-align:center;font-size:12pt;line-height:1.48}
table{border-collapse:collapse;font:10.3pt/1.26 Lato,Arial,sans-serif;font-variant-numeric:tabular-nums;margin:3.5mm auto;width:98%}
td,th{padding:1.4mm 2.2mm;border-bottom:1px solid #d7e5e5}
th{background:#eaf5f2;color:#045f50}
ol{padding-left:6mm;margin-top:1mm}
li{font:10.2pt/1.4 Lato,Arial,sans-serif;margin-bottom:1.5mm}
.hand section:first-child{font-size:12.8pt;line-height:1.48}
.hand section:nth-child(2){font-size:11.9pt;line-height:1.39}
.hand section:nth-child(2) img{width:88%}
.hand section:nth-child(2) table{font-size:10.1pt}
.hand section:nth-child(2) tr:last-child{background:#edf6f3;font-weight:bold}
.hand section:nth-child(3){font-size:11.6pt;line-height:1.35}
.hand section:nth-child(3) img{width:84%}
.four section{font-size:12.1pt;line-height:1.45}
.four section:nth-child(2) img{width:91%}
.four section:nth-child(3) img{width:80%}
.four section:first-child img{width:100%}
.five section{font-size:12.4pt;line-height:1.45}
.five section:first-child img{width:95%}
.five section:nth-child(3){font-size:11.7pt;line-height:1.36}
.five section:nth-child(4){font-size:11.7pt;line-height:1.36}
.five section:nth-child(4) img{width:91%}
.five section:nth-child(8) img{width:92%}
.five section:nth-child(5),.five section:nth-child(6){font-size:12pt;line-height:1.4}
.five section:nth-child(7),.five section:nth-child(9){font-size:11.4pt;line-height:1.33}
.five section:nth-child(8){font-size:11.9pt;line-height:1.39}
.five ul li{font:inherit}
.five table{font-size:10.1pt}
.five section:nth-child(7) td,.five section:nth-child(9) td{padding:1.12mm 2.1mm}
.sym section:first-child{font-size:12.2pt;line-height:1.43}
.sym section:nth-child(2){font-size:12.2pt;line-height:1.43}
.sym section:nth-child(2) img{width:88%}
.sym section:nth-child(2) li{font-size:11.1pt;line-height:1.32}
.sym section:nth-child(3){font-size:11.6pt;line-height:1.35}
.sym section:nth-child(3) img{width:83%}
.sym section:nth-child(4){font-size:12pt;line-height:1.4}
.sym section:nth-child(5){font-size:11.8pt;line-height:1.36}
.sym section:nth-child(5) table{font-size:10.3pt}
.sym section:nth-child(5) td,.sym section:nth-child(5) th{padding:.95mm 1.2mm}
.sym section:nth-child(5) :is(th,td):nth-child(7){border-right:2px solid #80b5a8}
.sym section:nth-child(5) :is(th,td):nth-child(1){color:#066651;font-weight:bold;background:#ecf6f3}
.sym section:nth-child(6) li{font-size:11.8pt;line-height:1.44;font-family:'Liberation Serif',serif;margin-bottom:3mm}
.six section{font-size:12.1pt;line-height:1.43}
.six section:nth-child(2){font-size:11.7pt;line-height:1.36}
.six section:nth-child(2) img{width:94%}
.six section:nth-child(3){font-size:12pt;line-height:1.4}
.six section:nth-child(4){font-size:12.1pt;line-height:1.43}
.six section:nth-child(4) img{width:94%}
.six section:nth-child(6){font-size:12.1pt;line-height:1.4}
.six section:nth-child(6) td,.six section:nth-child(6) th{padding:1.25mm 2.5mm}
.fixed section{font-size:12.5pt;line-height:1.45}
.fixed section:first-child{font-size:11.9pt;line-height:1.34}
.fixed section:first-child img{width:84%}
.fixed section:nth-child(5),.fixed section:nth-child(6){font-size:11.8pt;line-height:1.36}
.fixed section:nth-child(6) li{font-size:10.6pt;line-height:1.38}
.heights section{font-size:12.1pt;line-height:1.42}
.heights section:first-child{font-size:12pt;line-height:1.42}
.heights section:nth-child(3){font-size:11.6pt;line-height:1.3}
.heights section:nth-child(3) p{margin-bottom:2.7mm}
.heights section:nth-child(3) h3{margin-top:3.5mm}
.heights section:nth-child(4){font-size:11.6pt;line-height:1.33}
.heights section:nth-child(4) img{width:86%}
.heights section:nth-child(5){font-size:11.7pt;line-height:1.35}
.heights section:nth-child(8){font-size:11.55pt;line-height:1.32}
.heights section:is(:nth-child(4),:nth-child(5),:nth-child(8)) :is(td,th){padding:1.1mm 1.7mm}
.heights section:nth-child(8) table{font-size:10.1pt}
.large section:not(:first-child){font-size:12.8pt;line-height:1.52}
.large section:first-child img{width:95%}
.large section:nth-child(2) img{width:93%}
.large section:nth-child(3) table{font-size:11.5pt}
.large section:nth-child(4) li{font-size:11.2pt}
.doubling section:not(:first-child){font-size:12.5pt;line-height:1.49}
.doubling section:nth-child(2){font-size:12.25pt;line-height:1.45}
.doubling section:nth-child(7){font-size:11.85pt;line-height:1.37}
.doubling section:nth-child(7) li{font-size:10pt;line-height:1.34}
.sizes section{font-size:12pt;line-height:1.4}
.sizes section:first-child img{width:87%}
.sizes section:first-child td{padding:1.12mm 2.2mm}
.sizes section:nth-child(2){font-size:12.6pt;line-height:1.52}
.sizes section:nth-child(6) img{width:87%}
.shifted section:is(:nth-child(5),:nth-child(7)){font-size:12.5pt;line-height:1.49}
.shifted section:is(:nth-child(10),:nth-child(12)){font-size:13.1pt;line-height:1.56}
.threshold section:not(:last-child){font-size:13pt;line-height:1.53}
.overview section{font-size:12.1pt;line-height:1.4}
.overview h1{font-size:26pt;text-wrap:balance;line-height:1.12;margin:6mm 0 2.8mm}
.overview section:first-child p.formula sub{font-size:70%}
.overview section:nth-child(2) :is(td,th):first-child{white-space:nowrap}
.overview h1+p{font:italic 12.2pt 'Liberation Serif',serif;color:#324f5a;margin-bottom:5mm}
.overview section:nth-child(3){font-size:11.7pt;line-height:1.35}
.overview section:nth-child(3) h3{margin-top:3.5mm}
.overview section:nth-child(3) p{margin-bottom:2.5mm}
.overview li{font-size:9.8pt}
.overview table{width:100%}
.report>div:not(:last-child)>section:last-child{break-after:page}
@media print{body,section{margin:0}*{print-color-adjust:exact}}
"""


def format_sections(content, label, right, footer):
    import markdown
    blocks=re.split(r'(?=^## (?:[0-9]+\. |Abstract$))',content,flags=re.M)
    blocks[1]=blocks[0]+blocks[1]
    blocks=blocks[1:]
    pages=[]
    for i,part in enumerate(blocks,1):
        body=markdown.markdown(part,extensions=['tables'])
        body=re.sub(r'src="([\w.-]+\.svg)"',r'src="../docs/\1"',body)
        # Hyperlinks to local files must not embed a build directory in a PDF.
        body=re.sub(r'<a href="(?!https?://)[^"]*">(.+?)</a>',r'\1',body)
        body=body.replace('<p>∗ ', '<p class="formula">')
        pages.append(f'<section><header><span>{label}</span><span>{right}</span></header>'
                     +f'<article>{body}</article>'
                     +f'<footer><span>{footer}</span><span>{i} &nbsp; / &nbsp; {len(blocks)}</span></footer></section>')
    return ''.join(pages)


def format_html():
    from html import escape
    content=source_path(args.document).read_text(encoding='utf-8')
    name=escape(content.splitlines()[0].strip('# '))
    if args.document == 'report':
        # Reset page numbers in each part so that its original cross-references
        # and page-dependent figure styles remain valid.
        sections=[]
        parts=[('report','AI-GENERATED RESEARCH DRAFT',3), ('shifted','PART A',13),
               ('note','PART B',10), ('threshold','PART C',5)]
        for key,part,count in parts:
            _,style,heading,info=documents[key]
            chapter=source_path(key).read_text(encoding='utf-8')
            if key=='report':
                chapter=chapter.replace('Maximal No-Three-in-Line','Maximal<br>No-Three-in-Line',1)
            right=info if key=='report' else heading
            pages=format_sections(chapter,part,right,'AI-GENERATED DRAFT &nbsp; / &nbsp; OPENAI CODEX')
            if pages.count('<section>') != count:
                raise ValueError('Update the table of contents for '+part)
            sections.append(f'<div class="{style}">{pages}</div>')
        body_class='report'
        body=''.join(sections)
    else:
        body_class=category
        body=format_sections(content,label,'GARDNER’S GRID &nbsp; / &nbsp; '+size,
                             'AI-GENERATED DRAFT &nbsp; / &nbsp; OPENAI CODEX')
    html.write_text('<!doctype html><html lang="en"><meta charset="utf-8">'
                    f'<title>{name}</title><style>{css}</style><body class="{body_class}">{body}</body></html>',encoding='utf-8')


def format_pdf():
    from playwright.sync_api import sync_playwright
    with sync_playwright() as pw:
        browser=pw.chromium.launch(executable_path=args.browser,args=['--disable-gpu'])
        page=browser.new_page()
        page.emulate_media(media='print')
        page.goto(html.as_uri())
        page.evaluate('document.fonts.ready')
        assert page.evaluate('[...document.images].every(im=>im.naturalWidth>0)')
        space=page.evaluate("""[...document.querySelectorAll('section')].map(s=>Math.floor(
           s.querySelector('footer').getBoundingClientRect().top-
           s.querySelector('article').getBoundingClientRect().bottom))""")
        print('Page clearance in pixels',space,flush=True)
        assert min(space)>6, 'Text reaches a footer'
        page.pdf(path=str(pdf),prefer_css_page_size=True,print_background=True,outline=True,tagged=True)
        browser.close()


if not args.pdf_only:
    format_html()
if not args.html_only:
    format_pdf()
