#!/usr/bin/env python3
"""Build a static website (for GitHub Pages) from the Markdown in this repository.

Usage: python3 site.py OUTPUT_DIR
Needs pandoc. Run build.py first. The site mirrors the repository layout:
README.md -> index.html, COURSE.md -> COURSE.html, pages/X.md -> pages/X.html, course/X.md -> course/X.html.
It also writes sitemap.xml and robots.txt, so search engines can find every page.
Files in site-static/ (for example a Google Search Console verification file) are copied as they are.
"""
import html, os, re, shutil, subprocess, sys, urllib.parse
from datetime import date

ROOT = os.path.dirname(os.path.abspath(__file__))
BASE = 'https://gershonavi.github.io/WIKI/'
REPO = 'https://github.com/gershonavi/WIKI'

CSS = """
body{font-family:system-ui,-apple-system,"Segoe UI",Arial,sans-serif;line-height:1.7;margin:0;color:#1f2328;background:#fff}
header{background:#f6f8fa;border-bottom:1px solid #d0d7de;padding:.6em 1.2em}
header a{margin-left:1.2em;font-weight:600;color:#0969da;text-decoration:none}
main{max-width:52em;margin:0 auto;padding:1em 1.2em 3em}
a{color:#0969da}
img{max-width:100%;height:auto;display:block;margin:1em auto}
pre,code{direction:ltr;font-family:ui-monospace,Consolas,monospace}
pre{background:#f6f8fa;padding:.8em;overflow-x:auto}
table{border-collapse:collapse;margin:1em 0}
th,td{border:1px solid #d0d7de;padding:.3em .7em}
blockquote{border-right:.25em solid #d0d7de;margin:0;padding:0 1em;color:#59636e}
details{background:#f6f8fa;border:1px solid #d0d7de;border-radius:6px;padding:.4em .9em;margin:.8em 0}
summary{cursor:pointer;font-weight:600}
mjx-container[display="true"]{direction:ltr;overflow-x:auto;overflow-y:hidden}
header{display:flex;flex-wrap:wrap;gap:.2em}
.thm{border:1px solid #0969da;border-right:.35em solid #0969da;background:#f0f6ff;border-radius:6px;padding:.5em 1em;margin:1em 0}
.pf1{border-right:.35em solid #1a7f37;background:#f4fbf6;padding:.4em 1em;margin:.8em 0;border-radius:4px}
.pf2{border-right:.35em solid #bc4c00;background:#fff8f2;padding:.4em 1em;margin:.8em 0;border-radius:4px}
.key{background:#fff3b0;padding:0 .2em;border-radius:3px}
footer{border-top:1px solid #d0d7de;color:#59636e;font-size:.9em;padding:1em 1.2em;text-align:center}

html{scroll-behavior:smooth}
h1,h2,h3,h4,[id]{scroll-margin-top:4.2em}
header{position:sticky;top:0;z-index:20;align-items:center;gap:.2em .4em;padding:.45em 1em;box-shadow:0 1px 3px rgba(0,0,0,.06)}
header>a,header summary{margin:0;padding:.3em .7em;border-radius:6px;font-weight:600;color:#0969da;text-decoration:none;font-size:.97em}
header>a:hover,header summary:hover{background:#e7edf3}
header details{background:none;border:0;padding:0;margin:0;position:relative}
header summary{list-style:none;cursor:pointer;user-select:none}
header summary::-webkit-details-marker{display:none}
header summary::after{content:" ▾";font-size:.8em;color:#59636e}
header details[open] summary{background:#e7edf3}
header .drop{position:absolute;right:0;top:calc(100% + .3em);background:#fff;border:1px solid #d0d7de;border-radius:8px;box-shadow:0 8px 24px rgba(31,35,40,.15);padding:.5em;min-width:16em;z-index:30}
header .drop a{margin:0;display:block;padding:.35em .7em;border-radius:5px;color:#1f2328;text-decoration:none;font-weight:500;white-space:nowrap}
header .drop a:hover{background:#f0f6ff;color:#0969da}
header .drop b{display:block;font-size:.78em;color:#59636e;padding:.5em .7em .1em;font-weight:600;letter-spacing:.02em}
header .drop hr{border:0;border-top:1px solid #eaeef2;margin:.35em 0}
header .gh{margin-right:auto;color:#59636e}
body.hub main{max-width:68em}
body.hub main>ul{columns:19em;column-gap:2.4em}
body.hub main>ul li{break-inside:avoid}
main h2{border-bottom:2px solid #d0d7de;padding-bottom:.25em;margin-top:2em}
body.hub main h3{margin-top:1.6em}
nav.sitemap{display:grid;grid-template-columns:repeat(auto-fit,minmax(17em,1fr));gap:1em;margin:1.4em 0 2em}
nav.sitemap .card{border:1px solid #d0d7de;border-radius:10px;padding:.8em 1em 1em;background:#fbfcfd}
nav.sitemap .card.wide{grid-column:1/-1}
nav.sitemap .card h4{margin:0 0 .6em;font-size:1.08em}
nav.sitemap .card h4 a{color:#1f2328;text-decoration:none}
nav.sitemap .card h4 a:hover{color:#0969da}
nav.sitemap .card.c0{border-top:4px solid #1f6feb}
nav.sitemap .card.c1{border-top:4px solid #1a7f37}
nav.sitemap .card.c2{border-top:4px solid #bc4c00}
nav.sitemap .card.c3{border-top:4px solid #8250df}
nav.sitemap .chips{display:flex;flex-wrap:wrap;gap:.4em}
nav.sitemap .row{display:flex;flex-wrap:wrap;align-items:center;gap:.4em .6em;margin:.15em 0 .55em}
nav.sitemap .row>b{font-size:.86em;color:#59636e;font-weight:600;min-width:6.5em}
nav.sitemap .chips a,nav.sitemap .row a{display:inline-flex;align-items:center;gap:.4em;padding:.22em .7em;border:1px solid #d0d7de;border-radius:999px;background:#fff;color:#1f2328;text-decoration:none;font-size:.9em;line-height:1.5}
nav.sitemap .chips a:hover,nav.sitemap .row a:hover{border-color:#0969da;color:#0969da;background:#f0f6ff}
nav.sitemap .chips span,nav.sitemap .row span{font-size:.8em;color:#59636e;background:#eef1f4;border-radius:999px;padding:0 .45em}
a.totop{position:fixed;left:1.1em;bottom:1.1em;width:2.6em;height:2.6em;border-radius:50%;background:#0969da;color:#fff;display:flex;align-items:center;justify-content:center;text-decoration:none;font-size:1.15em;box-shadow:0 2px 8px rgba(0,0,0,.2);opacity:.85;z-index:15}
a.totop:hover{opacity:1}
@media (max-width:40em){header .gh{display:none}header{padding:.35em .5em}header>a,header summary{padding:.3em .5em;font-size:.93em}header .drop{position:fixed;right:.5em;left:.5em;top:3.2em;min-width:0}header .drop a{white-space:normal}body.hub main>ul{columns:auto}}
"""

MATHJAX = """<script>window.MathJax={tex:{inlineMath:[['\\\\(','\\\\)']],displayMath:[['\\\\[','\\\\]']]},options:{skipHtmlTags:['script','noscript','style','textarea','pre','code']}};</script>
<script defer src="https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-chtml.js"></script>"""


def sources():
    out = [('README.md', 'index.html')]
    for f in ['COURSE.md', 'PROOFS.md', 'SCHOOL.md', 'GRADE9.md', 'GRADE10.md', 'GRADE11.md', 'GRADE12.md', 'GEOMETRY.md', 'BIOTECH.md', 'BIOTECH9.md', 'BIOTECH10.md', 'BIOTECH11.md', 'BIOTECH12.md', 'BIOINF.md', 'QUANTUM.md', 'TERMS.md', 'CATEGORIES.md', 'LICENSE-CONTENT.md']:
        if os.path.exists(os.path.join(ROOT, f)):
            out.append((f, f[:-3] + '.html'))
    for d in ['pages', 'course', 'categories']:
        for f in sorted(os.listdir(os.path.join(ROOT, d))):
            if f.endswith('.md'):
                out.append((f'{d}/{f}', f'{d}/{f[:-3]}.html'))
    return out


def fix_math(md):
    """GitHub math syntax -> plain TeX delimiters that pandoc passes through to MathJax."""
    md = re.sub(r'^([ ]*)```math\n(.*?)\n[ ]*```', lambda m: m.group(1) + '$$\n' + m.group(2).strip() + '\n' + m.group(1) + '$$', md, flags=re.S | re.M)
    md = re.sub(r'\$`(.+?)`\$', lambda m: '$' + m.group(1).strip() + '$', md)
    return md


def fix_links(md, src):
    def rel(m):
        target = m.group(2)
        if re.match(r'[a-z]+:', target) or target.startswith('#'):
            return m.group(0)
        path, _, frag = target.partition('#')
        if path == 'LICENSE':
            return f'{m.group(1)}({REPO}/blob/main/LICENSE)'
        if path.startswith('../wiki/') or path.startswith('wiki/'):
            return f'{m.group(1)}({REPO}/blob/main/wiki/{path.split("wiki/", 1)[1]})'
        if path.endswith('.md'):
            path = path[:-3] + '.html'
            if os.path.basename(path) == 'README.html':
                path = path[:-11] + 'index.html'
        return f'{m.group(1)}({path}{"#" + frag if frag else ""})'
    return re.sub(r'(\]\s?)\(([^)\s]+)\)', rel, md)


def title_and_description(md):
    m = re.search(r'^# (.+)$', md, flags=re.M)
    title = m.group(1).strip() if m else 'תורת המספרים בעברית'
    body = re.sub(r'^#.*$', '', md, flags=re.M)
    for para in re.split(r'\n\s*\n', body):
        t = para.strip()
        if not t or t.startswith(('!', '<', '|', '```', '$$', '---', '*', '>')):
            continue
        t = re.sub(r'\$`?([^$`]*)`?\$', r'\1', t)
        t = re.sub(r'\[([^\]]*)\]\([^)]*\)', r'\1', t)
        t = re.sub(r"[*_`]|'''|''", '', t)
        t = ' '.join(t.split())
        if len(t) > 40:
            return title, (t[:155] + '…') if len(t) > 160 else t
    return title, title


def render(md):
    r = subprocess.run(['pandoc', '-f', 'gfm+tex_math_dollars+footnotes', '-t', 'html5', '--mathjax',
                        '--wrap=none'], input=md, capture_output=True, text=True, check=True)
    return r.stdout


HUB_SKIP = {'LICENSE-CONTENT.html'}
ROW_RULES = [  # (row title, label pattern, short chip text)
    ('מתמטיקה', r'^(?:מתמטיקה לכיתה (\S+)|(גאומטריה) של המישור)$',
     lambda m: 'כיתה ' + m.group(1) if m.group(1) else 'גאומטריה'),
    ('ביוטכנולוגיה', r'^ביוטכנולוגיה לכיתה (\S+)$', lambda m: 'כיתה ' + m.group(1)),
]
TAG = re.compile(r'<[^>]+>')


def _plain(h):
    return html.unescape(TAG.sub('', h)).strip()


def sitemap(body, dst):
    """Cards of clickable topics built from the page's own headings (hub pages only)."""
    heads = [(int(m.group(1)), m.group(2), _plain(m.group(3)), m.start(), m.end())
             for m in re.finditer(r'<h([1-4]) id="([^"]+)"[^>]*>(.*?)</h\1>', body, flags=re.S)]
    if len(heads) < 3:
        return body
    first = heads[0]
    rest = heads[1:] if first[0] == 1 else heads
    rest = [h for h in rest if not h[2].startswith('רישיון')]
    if len(rest) < 2:
        return body
    top = min(h[0] for h in rest)
    sub = top + 1

    def count(i):
        end = len(body)
        for h in heads:
            if h[3] > rest[i][3] and h[0] <= rest[i][0]:
                end = h[3]
                break
        seg = body[rest[i][4]:end]
        return len(re.findall(r'<li[ >]', seg))

    def label(t):
        t = re.sub(r'\s+—\s+\d+\s+שיעורים$', '', t)
        t = re.sub(r'\s*\(\d+\)$', '', t)
        t = t.replace(' (5 יח"ל)', '')
        mm = re.match(r'^יחידה (\S+): (.+)$', t)
        if mm:
            return mm.group(1) + ' · ' + mm.group(2)
        if ':' in t and len(t) > 34:
            t = t.split(':')[0]
        return t

    def chip(i, text=None):
        n = count(i)
        badge = f'<span>{n}</span>' if n else ''
        return f'<a href="#{rest[i][1]}">{html.escape(text or label(rest[i][2]))}{badge}</a>'

    def chips_html(ids, card_title):
        rows, loose = {}, []
        for i in ids:
            t = label(rest[i][2])
            for name, rx, short in ROW_RULES:
                mm = re.match(rx, t)
                if mm:
                    rows.setdefault(name, []).append(chip(i, short(mm)))
                    break
            else:
                loose.append(chip(i))
        if not rows:
            return f'<div class="chips">{"".join(loose)}</div>'
        outp = ''
        for name, items in rows.items():
            head = '' if (len(rows) == 1 and name == card_title) else f'<b>{name}</b>'
            outp += f'<div class="row">{head}{"".join(items)}</div>'
        if loose:
            outp += f'<div class="chips">{"".join(loose)}</div>'
        return outp

    groups = []
    for i, h in enumerate(rest):
        if h[0] == top:
            groups.append([i, []])
        elif h[0] == sub and groups:
            groups[-1][1].append(i)
    cards = []
    if not any(g[1] for g in groups):
        chips = ''.join(chip(g[0]) for g in groups)
        cards.append(f'<div class="card wide c0"><h4>בדף הזה</h4><div class="chips">{chips}</div></div>')
    else:
        for k, (gi, kids) in enumerate(groups):
            title = html.escape(rest[gi][2])
            wide = ' wide' if len(kids) > 14 else ''
            inner = chips_html(kids, rest[gi][2]) if kids else ''
            cards.append(f'<div class="card c{k % 4}{wide}"><h4><a href="#{rest[gi][1]}">{title}</a></h4>{inner}</div>')
    nav = '<nav class="sitemap" aria-label="מפת הדף">' + ''.join(cards) + '</nav>\n'
    pos = rest[0][3]
    pre = body[:pos].rstrip()
    if pre.endswith('<hr />'):
        pos = len(pre) - len('<hr />')
    return body[:pos] + nav + body[pos:]


def page(title, desc, body, url, depth, cls=''):
    up = '../' * depth
    return f"""<!DOCTYPE html>
<html lang="he" dir="rtl">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{html.escape(title)} – תורת המספרים בעברית</title>
<meta name="description" content="{html.escape(desc)}">
<link rel="canonical" href="{url}">
<style>{CSS}</style>
{MATHJAX}
</head>
<body{(' class="' + cls + '"') if cls else ''}>
<header id="top"><a href="{up}index.html">דף הבית</a><details><summary>תיכון</summary><div class="drop"><a href="{up}SCHOOL.html">כל קורסי התיכון</a><hr><b>מתמטיקה (5 יח"ל)</b><a href="{up}GRADE9.html">כיתה ט</a><a href="{up}GRADE10.html">כיתה י</a><a href="{up}GRADE11.html">כיתה יא</a><a href="{up}GRADE12.html">כיתה יב</a><a href="{up}GEOMETRY.html">גאומטריה של המישור</a><hr><b>ביוטכנולוגיה</b><a href="{up}BIOTECH9.html">כיתה ט</a><a href="{up}BIOTECH10.html">כיתה י</a><a href="{up}BIOTECH11.html">כיתה יא</a><a href="{up}BIOTECH12.html">כיתה יב</a></div></details><details><summary>קורסים אקדמיים</summary><div class="drop"><a href="{up}COURSE.html">תורת המספרים</a><a href="{up}BIOINF.html">ביואינפורמטיקה</a><a href="{up}QUANTUM.html">מכניקת הקוונטים ומחשוב קוונטי</a><a href="{up}PROOFS.html">שיטות הוכחה</a></div></details><details><summary>ערכים</summary><div class="drop"><a href="{up}index.html#ערכי-ויקיפדיה-בעברית">כל הערכים לפי נושא</a><a href="{up}CATEGORIES.html">קטגוריות ואינדקס א–ת</a><a href="{up}TERMS.html">ערכי המדעים</a></div></details><a class="gh" href="{REPO}">GitHub</a></header>
<main>
{body}
</main>
<footer>מותר להעתיק ולשנות כל דבר באתר, בתנאי שמציינים את המקור: WIKI — gershonavi. הקורסים והאיורים ברישיון <a href="{up}LICENSE-CONTENT.html">CC BY 4.0</a>; הערכים המתורגמים מוויקיפדיה ברישיון <a href="{up}LICENSE-CONTENT.html">CC BY-SA 4.0</a>; הקוד ברישיון <a href="{REPO}/blob/main/LICENSE">MIT</a>.</footer>
<a class="totop" href="#top" title="חזרה למעלה" aria-label="חזרה למעלה">&#8593;</a>
<script>(function(){{var ds=document.querySelectorAll("header details");ds.forEach(function(d){{d.addEventListener("toggle",function(){{if(d.open)ds.forEach(function(o){{if(o!==d)o.removeAttribute("open")}})}})}});document.addEventListener("click",function(e){{ds.forEach(function(d){{if(!d.contains(e.target))d.removeAttribute("open")}})}});document.addEventListener("keydown",function(e){{if(e.key==="Escape")ds.forEach(function(d){{d.removeAttribute("open")}})}});}})();</script>
</body>
</html>
"""


def main(out):
    if os.path.exists(out):
        shutil.rmtree(out)
    os.makedirs(os.path.join(out, 'pages'))
    os.makedirs(os.path.join(out, 'course'))
    os.makedirs(os.path.join(out, 'categories'))
    shutil.copytree(os.path.join(ROOT, 'course', 'img'), os.path.join(out, 'course', 'img'))
    static = os.path.join(ROOT, 'site-static')
    if os.path.isdir(static):
        for f in os.listdir(static):
            shutil.copyfile(os.path.join(static, f), os.path.join(out, f))
    urls = []
    def last_changed(src):
        """date of the last commit touching src (so the sitemap's lastmod is real, not the build date)"""
        try:
            return subprocess.run(['git', 'log', '-1', '--format=%cs', '--', src], cwd=ROOT,
                                  capture_output=True, text=True).stdout.strip() or None
        except OSError:
            return None
    for src, dst in sources():
        md = open(os.path.join(ROOT, src), encoding='utf-8').read()
        title, desc = title_and_description(md)
        md = fix_links(fix_math(md), src)
        url = BASE + urllib.parse.quote(dst if dst != 'index.html' else '')
        body = render(md)
        hub = '/' not in dst and dst not in HUB_SKIP
        if hub:
            body = sitemap(body, dst)
        cls = ('hub home' if dst == 'index.html' else 'hub') if hub else ''
        open(os.path.join(out, dst), 'w', encoding='utf-8').write(page(title, desc, body, url, dst.count('/'), cls))
        urls.append((url, last_changed(src)))
    today = date.today().isoformat()
    sm = ['<?xml version="1.0" encoding="UTF-8"?>', '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">']
    sm += [f'<url><loc>{html.escape(u)}</loc><lastmod>{d or today}</lastmod></url>' for u, d in urls]
    sm.append('</urlset>')
    open(os.path.join(out, 'sitemap.xml'), 'w', encoding='utf-8').write('\n'.join(sm) + '\n')
    open(os.path.join(out, 'robots.txt'), 'w').write(f'User-agent: *\nAllow: /\n\nSitemap: {BASE}sitemap.xml\n')
    open(os.path.join(out, '.nojekyll'), 'w').close()
    print(f'built {len(urls)} pages into {out}')


if __name__ == '__main__':
    main(sys.argv[1])
