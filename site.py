#!/usr/bin/env python3
"""Build a static website (for GitHub Pages) from the Markdown in this repository.

Usage: python3 site.py OUTPUT_DIR
Needs pandoc. Run build.py first. The site mirrors the repository layout:
README.md -> index.html, COURSE.md -> COURSE.html, pages/X.md -> pages/X.html, course/X.md -> course/X.html.
The home page (index.html), ARTICLES.html (every article by subject), search.html and 404.html are generated here from
README.md and CATEGORIES.md. The design lives in site-assets/ (style.css, site.js, fonts), copied to assets/.
It also writes search-index.json, sitemap.xml and robots.txt.
Files in site-static/ (for example a Google Search Console verification file) are copied as they are.
"""
import hashlib, html, json, os, re, shutil, subprocess, sys, urllib.parse
from concurrent.futures import ThreadPoolExecutor
from datetime import date

ROOT = os.path.dirname(os.path.abspath(__file__))
BASE = 'https://gershonavi.github.io/WIKI/'
REPO = 'https://github.com/gershonavi/WIKI'

SITE_NAME = 'ויקי המדעים בעברית'

MATHJAX = """<script>window.MathJax={tex:{inlineMath:[['\\\\(','\\\\)']],displayMath:[['\\\\[','\\\\]']]},options:{skipHtmlTags:['script','noscript','style','textarea','pre','code']}};</script>
<script defer src="https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-chtml.js"></script>"""


def sources():
    out = []
    for f in ['COURSE.md', 'PROOFS.md', 'SCHOOL.md', 'GRADE9.md', 'GRADE10.md', 'GRADE11.md', 'GRADE12.md', 'GEOMETRY.md', 'BIOTECH.md', 'BIOTECH9.md', 'BIOTECH10.md', 'BIOTECH11.md', 'BIOTECH12.md', 'BIOINF.md', 'QUANTUM.md', 'COMPLEXITY.md', 'TERMS.md', 'CATEGORIES.md', 'LICENSE-CONTENT.md']:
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


_own = {}


def own_articles():
    """{title: page} of our articles, also under their link aliases"""
    if not _own:
        for f in os.listdir(os.path.join(ROOT, 'pages')):
            if f.endswith('.md'):
                _own[f[:-3]] = f[:-3]
        path = os.path.join(ROOT, 'LINK-ALIASES.tsv')
        for l in open(path, encoding='utf-8') if os.path.exists(path) else ():
            p = l.rstrip('\n').split('\t')
            if len(p) == 2 and p[1] in _own:
                _own.setdefault(p[0], p[1])
    return _own


def fix_links(md, src):
    up = '../' * src.count('/')

    def ours(m):
        """a link to Hebrew Wikipedia whose article we have ourselves -> our article"""
        t = own_articles().get(urllib.parse.unquote(m.group(1)).replace('_', ' '))
        return f']({up}pages/{urllib.parse.quote(t)}.md)' if t else m.group(0)
    md = re.sub(r'\]\(https://he\.wikipedia\.org/wiki/([^)\s#]+)\)(?: ↗)?', ours, md)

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
    md = re.sub(r'(<a href=")([^":#]+)\.md((?:#[^"]*)?")', r'\1\2.html\3', md)     # links inside raw HTML tables
    return re.sub(r'(\]\s?)\(([^)\s]+)\)', rel, md)


def title_and_description(md):
    m = re.search(r'^# (.+)$', md, flags=re.M)
    title = m.group(1).strip() if m else SITE_NAME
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


TAG = re.compile(r'<[^>]+>')
FIELDS = [  # subjects shown on the home page: field -> category names (a missing category is skipped)
    ('מתמטיקה', ['תורת המספרים', 'מספרים ראשוניים', 'תורת המספרים האלגברית', 'תורת המספרים האנליטית', 'עקומים אליפטיים',
                 'משוואות דיופנטיות', 'סדרות של מספרים שלמים', 'קומבינטוריקה', 'תורת החבורות', 'השערות מתמטיות']),
    ('פיזיקה קלאסית', ['מכניקה קלאסית', 'אלקטרומגנטיות', 'אופטיקה', 'תרמודינמיקה', 'אקוסטיקה', 'דינמיקת זורמים',
                       'מכניקה סטטיסטית', 'מגנטיות', 'אסטרופיזיקה', 'היסטוריה של הפיזיקה']),
    ('פיזיקה מודרנית', ['מכניקת הקוונטים', 'תורת היחסות הפרטית', 'תורת היחסות הכללית', 'פיזיקה אטומית', 'פיזיקה גרעינית',
                        'פיזיקת חלקיקים', 'פיזיקה של מצב מוצק', 'תורת השדות הקוונטית', 'מוליכים למחצה', 'קוסמולוגיה']),
    ('ביולוגיה, כימיה וחישוב', ['ביולוגיה', 'ביוטכנולוגיה', 'גנומיקה', 'ביוכימיה', 'ביואינפורמטיקה', 'כימיה', 'מדע החומרים',
                              'אלגוריתמים', 'מחשוב קוונטי', 'סטטיסטיקה']),
]


def esc(s):
    return html.escape(s, quote=True)


def _plain(h):
    return html.unescape(TAG.sub('', h)).strip()


def read(rel):
    return open(os.path.join(ROOT, rel), encoding='utf-8').read()


def href(path):
    """repository path of a Markdown file -> URL-quoted path of its page"""
    path = urllib.parse.unquote(path)
    return urllib.parse.quote(path[:-3] + '.html' if path.endswith('.md') else path)


# ---------- data read from README.md and CATEGORIES.md ----------

def readme_section(name):
    m = re.search(r'^## ' + re.escape(name) + r'[^\n]*\n(.*?)(?=^## |\Z)', read('README.md'), flags=re.S | re.M)
    return m.group(1) if m else ''


def courses(section):
    """[(title, page, number of lessons, description)] from the '### [title](FILE.md) — N שיעורים' headings"""
    out = []
    for m in re.finditer(r'^### \[(.+?)\]\(([A-Z0-9]+)\.md\) — (\d+) שיעורים\n+([^\n#*]*)', readme_section(section), flags=re.M):
        out.append((m.group(1), m.group(2) + '.html', int(m.group(3)), m.group(4).strip()))
    return out


def category_counts():
    return {m.group(1): (href(m.group(2)), int(m.group(3)))
            for m in re.finditer(r'^\* \[(.+?)\]\((categories/[^)]+\.md)\) \((\d+)\)', read('CATEGORIES.md'), flags=re.M)}


# ---------- page parts ----------

def menu(up):
    math, bio = [], []
    for title, url, n, _ in courses('תיכון'):
        g = re.search(r'לכיתה (\S+?):?(?= |$)', title)
        (bio if title.startswith('ביו') else math).append((f'כיתה {g.group(1)}' if g else title, url))
    links = lambda items: ''.join(f'<a href="{up}{u}">{esc(t)}</a>' for t, u in items)
    academic = [(t, u) for t, u, _, _ in courses('קורסים אקדמיים מלאים')]
    return ('<nav class="menu" aria-label="ראשי">'
            f'<details><summary>תיכון</summary><div class="drop"><b>מתמטיקה, 5 יחידות</b>{links(math)}<b>ביוטכנולוגיה</b>{links(bio)}'
            f'<a href="{up}SCHOOL.html">כל שיעורי התיכון</a></div></details>'
            f'<details><summary>אקדמיה</summary><div class="drop">{links(academic)}</div></details>'
            f'<details><summary>ערכים</summary><div class="drop"><a href="{up}ARTICLES.html">לפי נושא</a>'
            f'<a href="{up}CATEGORIES.html">קטגוריות ואינדקס א–ת</a><a href="{up}TERMS.html">ערכי המדעים</a></div></details></nav>')


def search_form(up, full=False):
    return (f'<form class="find" action="{up}search.html" role="search"{" data-full" if full else ""}>'
            '<input type="search" name="q" autocomplete="off" aria-label="חיפוש שיעור או ערך" placeholder="חיפוש שיעור או ערך">'
            '<button>חיפוש</button></form>')


def toc(body, levels=3):
    """nested list of the page's headings; '' when there are too few to be useful"""
    heads = [(int(m.group(1)), m.group(2), re.sub(r'</?a\b[^>]*>', '', m.group(3)).strip())
             for m in re.finditer(r'<h([1-4]) id="([^"]+)"[^>]*>(.*?)</h\1>', body, flags=re.S)]
    if heads and heads[0][0] == 1:
        heads = heads[1:]
    if len(heads) < 3:
        return ''
    tops = sorted({h[0] for h in heads})[:2]
    if sum(h[0] in tops for h in heads) > 60:
        tops = tops[:1]
    heads = [h for h in heads if h[0] in tops]
    if not 3 <= len(heads) <= 60:
        return ''
    out, inside = '<ul>', False
    for k, (lv, hid, text) in enumerate(heads):
        link = f'<a href="#{esc(hid)}">{text}</a>'
        if lv == tops[0]:
            out += ('</ul>' if inside else '') + ('</li>' if k else '') + f'<li>{link}'
            inside = False
        else:
            if not k:
                out += '<li>'
            out += ('' if inside else '<ul>') + f'<li>{link}</li>'
            inside = True
    out += ('</ul>' if inside else '') + '</li></ul>'
    return f'<nav class="toc" aria-label="תוכן הדף"><details><summary>בדף הזה</summary>{out}</details></nav>'


PAGER = re.compile(r'<p><strong>השיעור (?:הקודם|הבא):</strong>.*?</p>', re.S)


def pager(body):
    """the 'previous lesson · next lesson' line -> a two-sided bar"""
    def bar(m):
        t = m.group(0)
        prev = re.search(r'<strong>השיעור הקודם:</strong>\s*<a href="([^"]+)"[^>]*>(.*?)</a>', t, flags=re.S)
        nxt = re.search(r'<strong>(השיעור הבא|הקורס הבא):</strong>\s*<a href="([^"]+)"[^>]*>(.*?)</a>', t, flags=re.S)
        if not nxt and prev and t.count('<a ') > 1:
            return t          # another kind of line (back to the course and so on): leave as written
        out = ''
        if prev:
            out += f'<a class="prev" href="{prev.group(1)}"><small>השיעור הקודם</small>{prev.group(2)}</a>'
        if nxt:
            out += f'<a class="next" href="{nxt.group(2)}"><small>{nxt.group(1)}</small>{nxt.group(3)}</a>'
        return f'<nav class="pager" aria-label="מעבר בין שיעורים">{out}</nav>' if out else t
    return PAGER.sub(bar, body)


def crumb(md, dst):
    if dst.startswith('course/'):
        m = re.search(r'<sub>חלק מ[^\[]*\[([^\]]+)\]\(\.\./([A-Z0-9]+)\.md\)', md)
        if m:
            return f'<p class="crumb"><a href="../{m.group(2)}.html">{esc(m.group(1))}</a></p>', m.group(1)
    if dst.startswith('pages/'):
        m = re.search(r'^קטגוריות: \[([^\]]+)\]\(\.\./([^)]+)\)', md, flags=re.M)
        if m:
            return f'<p class="crumb"><a href="../{href(m.group(2))}">{esc(m.group(1))}</a></p>', m.group(1)
    if dst.startswith('categories/'):
        return '<p class="crumb"><a href="../CATEGORIES.html">קטגוריות</a></p>', ''
    return '', ''


def page(title, desc, main, url, up='', cls='', head='', aside='', big_search=False):
    math = MATHJAX if 'class="math' in main or '\\(' in main or '\\[' in main else ''
    full = title if title == SITE_NAME else f'{title} – {SITE_NAME}'
    canon = f'<link rel="canonical" href="{url}">' if url else '<meta name="robots" content="noindex">'
    shell = 'shell with-toc' if aside else 'shell'
    return f"""<!DOCTYPE html>
<html lang="he" dir="rtl" data-root="{up}">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{esc(full)}</title>
<meta name="description" content="{esc(desc)}">
{canon}
<link rel="preload" href="{up}assets/fonts/plex-hebrew-400.woff2" as="font" type="font/woff2" crossorigin>
<link rel="stylesheet" href="{up}assets/style.css?{VERSION}">
<script defer src="{up}assets/site.js?{VERSION}"></script>
{math}
</head>
<body class="{cls}">
<a class="skip" href="#main">דילוג לתוכן</a>
<header class="top" id="top"><div class="bar"><a class="brand" href="{up}index.html">{SITE_NAME}</a>{menu_cached(up)}{'' if big_search else search_form(up)}</div></header>
<div class="{shell}">
{aside}
<main id="main">
{main}
</main>
</div>
<footer><div class="foot"><p>מותר להעתיק ולשנות כל דבר באתר, בתנאי שמציינים את המקור: WIKI — gershonavi. הקורסים והאיורים ברישיון <a href="{up}LICENSE-CONTENT.html">CC BY 4.0</a>, הערכים שמבוססים על ויקיפדיה ברישיון <a href="{up}LICENSE-CONTENT.html">CC BY-SA 4.0</a>, והקוד ברישיון <a href="{REPO}/blob/main/LICENSE">MIT</a>.</p><p><a href="{REPO}">קוד המקור ב-GitHub</a></p></div></footer>
</body>
</html>
"""


VERSION = ''
_menus = {}


def menu_cached(up):
    if up not in _menus:
        _menus[up] = menu(up)
    return _menus[up]


# ---------- generated pages ----------

def home(n_articles):
    week = {'math': {}, 'bio': {}}
    extra = []
    for title, url, n, desc in courses('תיכון'):
        g = re.search(r'לכיתה (\S+?):?(?= |$)', title)
        if g:
            week['bio' if title.startswith('ביו') else 'math'][g.group(1)] = (url, n, desc)
        else:
            extra.append((title, url, n, desc))

    def row(name, note, cells):
        out = f'<div class="subject">{name}<small>{note}</small></div>'
        for g in ('ט', 'י', 'יא', 'יב'):
            if g in cells:
                url, n, desc = cells[g]
                out += f'<a href="{url}"><b>כיתה {g}</b><span>{esc(desc)}</span><small>{n} שיעורים</small></a>'
            else:
                out += '<div></div>'
        return out
    table = row('מתמטיקה', '5 יחידות לימוד', week['math'])
    for title, url, n, desc in extra:
        table += (f'<div class="subject">{esc(title.split(" ")[0])}<small>מהיסודות</small></div>'
                  f'<a class="span" href="{url}"><b>{esc(title)}</b><span>{esc(desc)}</span><small>{n} שיעורים</small></a>')
    table += row('ביוטכנולוגיה', 'מגמה', week['bio'])
    degree = ''.join(f'<li><a href="{u}"><b>{esc(t)}</b><span>{esc(d)}</span><small>{n} שיעורים</small></a></li>'
                     for t, u, n, d in courses('קורסים אקדמיים מלאים'))
    cats, fields = category_counts(), ''
    for name, items in FIELDS:
        rows = ''.join(f'<li><a href="{cats[c][0]}">{esc(c)}</a><span>{cats[c][1]}</span></li>' for c in items if c in cats)
        fields += f'<div><h3>{name}</h3><ul>{rows}</ul></div>'
    return f"""<h1>שיעורים וערכים במתמטיקה ובמדעים</h1>
<p class="lead">קורסים מלאים בעברית, מכיתה ט ועד רמת תואר, עם דוגמאות פתורות ותרגילים עם פתרונות. הכול פתוח וחינם.</p>
{search_form('')}
<section aria-labelledby="תיכון"><h2 id="תיכון">תיכון</h2>
<div class="week">{table}</div></section>
<section aria-labelledby="קורסים-אקדמיים-מלאים"><h2 id="קורסים-אקדמיים-מלאים">קורסים אקדמיים</h2>
<ul class="degree">{degree}</ul></section>
<section aria-labelledby="ערכי-ויקיפדיה-בעברית"><h2 id="ערכי-ויקיפדיה-בעברית">ערכים לפי נושא</h2>
<p>{n_articles:,} ערכים אנציקלופדיים. אפשר לעיין גם ב<a href="ARTICLES.html">רשימה המלאה לפי נושא</a> או ב<a href="CATEGORIES.html">אינדקס א–ת</a>.</p>
<div class="fields">{fields}</div></section>"""


def letters(body):
    """row of links to the alphabetical sections of CATEGORIES.md"""
    items = re.findall(r'<h3 id="([^"]+)"[^>]*>([^<]{1,4})</h3>', body)
    if len(items) < 10:
        return body
    nav = '<nav class="letters" aria-label="קפיצה לאות">' + ''.join(f'<a href="#{esc(i)}">{t}</a>' for i, t in items) + '</nav>'
    return re.sub(r'(<h1[^>]*>.*?</h1>)', lambda m: m.group(1) + nav, body, count=1, flags=re.S)


def image(m):
    tag = re.sub(r'\s(?:width|height|align)="[^"]*"', '', m.group(0)).replace('<img ', '<img loading="lazy" ')
    src = re.search(r'src="([^"]+)"', tag)
    if src and re.search(r'img/[LX][^"/]*\.svg$', src.group(1)):      # wide multi-panel figures: open full size on click
        return f'<a class="zoom" href="{src.group(1)}" title="פתיחת האיור בגודל מלא">{tag}</a>'
    return tag


WIDE = {'CATEGORIES.html', 'ARTICLES.html', 'TERMS.html'}


def convert(job):
    """one Markdown file -> (destination, html, search row)"""
    src, dst, md = job
    title, desc = title_and_description(md)
    body = render(fix_links(fix_math(md), src))
    up = '../' * dst.count('/')
    line, note = crumb(md, dst)
    kind = {'course': 0, 'pages': 1, 'categories': 3}.get(dst.split('/')[0], 2)
    cls, aside = 'plain', ''
    if kind == 0:
        body = pager(body)
        body = body.replace('<p><strong>מה נלמד:</strong>', '<p class="aim"><strong>מה נלמד:</strong>', 1)
    if kind == 3:
        cls = 'hub wide'
    elif dst in WIDE:
        cls = 'hub wide'
        body = letters(body)
    else:
        aside = toc(body)
        cls = ('hub ' if kind == 2 and dst != 'LICENSE-CONTENT.html' else '') + ('' if aside else 'plain')
    # descriptions of figures: drop wiki math tags; size hints meant for GitHub are left to the stylesheet
    body = re.sub(r'<img\b[^>]*?alt="[^"]*"', lambda m: re.sub(r'</?math>|&lt;/?math&gt;', '', m.group(0)), body)
    body = re.sub(r'<img\b(?:[^>"]|"[^"]*")*>', image, body)
    url = BASE + urllib.parse.quote(dst)
    out = page(title, desc, line + body, url, up, cls.strip(), aside=aside)
    name = re.sub(r'^קטגוריה: ', '', title)
    return dst, out, [name, urllib.parse.quote(dst), kind, note, '']


def other_names():
    """search aliases: English titles (sources.tsv) and link aliases (LINK-ALIASES.tsv)"""
    names = {}
    for f, flip in (('sources.tsv', False), ('LINK-ALIASES.tsv', True)):
        path = os.path.join(ROOT, f)
        if not os.path.exists(path):
            continue
        for l in open(path, encoding='utf-8'):
            p = l.rstrip('\n').split('\t')
            if l.startswith('#') or len(p) < 2:
                continue
            he, other = (p[1], p[0]) if flip else (p[0], p[1])
            other = '' if other.startswith('orig:') else other.replace('ruorig:', '').replace('ru:', '')
            if other:
                names.setdefault(he, []).append(other)
    return names


def commit_dates():
    """{path: date of the last commit touching it}, in one pass over the history"""
    dates, day = {}, None
    try:
        log = subprocess.run(['git', '-c', 'core.quotepath=off', 'log', '--format=@%cs', '--name-only'], cwd=ROOT,
                             capture_output=True, text=True).stdout
    except OSError:
        return dates
    for l in log.splitlines():
        if l.startswith('@'):
            day = l[1:]
        elif l:
            dates.setdefault(l, day)
    return dates


def main(out, only=None):
    global VERSION
    if os.path.exists(out):
        shutil.rmtree(out)
    for d in ('pages', 'course', 'categories'):
        os.makedirs(os.path.join(out, d))
    assets = os.path.join(ROOT, 'site-assets')
    shutil.copytree(assets, os.path.join(out, 'assets'))
    shutil.copytree(os.path.join(ROOT, 'course', 'img'), os.path.join(out, 'course', 'img'))
    VERSION = hashlib.sha1(b''.join(open(os.path.join(assets, f), 'rb').read() for f in ('style.css', 'site.js'))).hexdigest()[:8]
    static = os.path.join(ROOT, 'site-static')
    if os.path.isdir(static):
        for f in os.listdir(static):
            shutil.copyfile(os.path.join(static, f), os.path.join(out, f))
    for up in ('', '../'):
        menu_cached(up)

    def write(dst, text):
        with open(os.path.join(out, dst), 'w', encoding='utf-8') as f:
            f.write(text)

    jobs = [(s, d, read(s)) for s, d in sources() if only is None or only(d)]
    everything = readme_section('ערכי ויקיפדיה בעברית')
    if everything:
        lists = everything[everything.index('### '):]
        n = len([f for f in os.listdir(os.path.join(ROOT, 'pages')) if f.endswith('.md')])
        jobs.append(('README.md', 'ARTICLES.html', f'# כל הערכים לפי נושא\n\n{n:,} ערכים. כל ערך מופיע פעם אחת, תחת הנושא הראשי שלו. '
                     'ב[דף הקטגוריות](CATEGORIES.md) הוא יכול להופיע בכמה נושאים.\n\n<div class="dense">\n\n'
                     + re.sub(r' – ru:', ' – ', re.sub(r'^### ', '## ', lists, flags=re.M)) + '\n\n</div>\n'))
    names, index, urls, dates = other_names(), [], [], commit_dates()
    today = date.today().isoformat()
    urls.append((BASE, dates.get('README.md') or today))
    with ThreadPoolExecutor(max_workers=2 * (os.cpu_count() or 2)) as pool:
        for (src, _, _), (dst, text, row) in zip(jobs, pool.map(convert, jobs)):
            write(dst, text)
            row[4] = ' '.join(names.get(os.path.basename(src)[:-3], [])) if dst.startswith('pages/') else ''
            if dst != 'LICENSE-CONTENT.html':
                index.append(row)
            urls.append((BASE + urllib.parse.quote(dst), dates.get(src) or today))
    n_articles = len([f for f in os.listdir(os.path.join(ROOT, 'pages')) if f.endswith('.md')])
    write('index.html', page(SITE_NAME, 'קורסים מלאים בעברית במתמטיקה, בפיזיקה, בביוטכנולוגיה ובביואינפורמטיקה, מכיתה ט ועד רמת תואר, '
                             'ואלפי ערכים אנציקלופדיים.', home(n_articles), BASE, '', 'home', big_search=True))
    write('search.html', page('חיפוש', 'חיפוש בשיעורים ובערכים.', '<h1>חיפוש</h1>' + search_form('', True) +
                              '<noscript><p>החיפוש דורש JavaScript. אפשר למצוא כל ערך גם ב<a href="CATEGORIES.html">אינדקס א–ת</a>.</p></noscript>'
                              '<p id="results-count" role="status"></p><ul class="results" id="results"></ul>', '', '', 'plain search-page',
                              big_search=True))
    write('404.html', page('הדף לא נמצא', 'הדף לא נמצא.', '<h1>הדף לא נמצא</h1><p>ייתכן שהכתובת השתנתה. חפשו את השם של השיעור או הערך, '
                           'או חזרו ל<a href="/WIKI/index.html">דף הבית</a>.</p>', '', '/WIKI/', 'plain'))
    write('search-index.json', json.dumps(index, ensure_ascii=False, separators=(',', ':')))
    sm = ['<?xml version="1.0" encoding="UTF-8"?>', '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">']
    sm += [f'<url><loc>{html.escape(u)}</loc><lastmod>{d}</lastmod></url>' for u, d in urls]
    sm.append('</urlset>')
    write('sitemap.xml', '\n'.join(sm) + '\n')
    write('robots.txt', f'User-agent: *\nAllow: /\n\nSitemap: {BASE}sitemap.xml\n')
    write('.nojekyll', '')
    print(f'built {len(urls)} pages into {out}')


if __name__ == '__main__':
    main(sys.argv[1])
