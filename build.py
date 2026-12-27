#!/usr/bin/env python3
"""Convert Hebrew Wikipedia wikitext in wiki/*.wiki to GitHub Markdown in pages/*.md.

Hebrew templates are expanded or simplified before pandoc runs, so that
footnotes, math and links render on GitHub. Run: python3 build.py
"""
import html, os, re, subprocess, urllib.parse, sys

ROOT = os.path.dirname(os.path.abspath(__file__))
SRC, OUT = os.path.join(ROOT, 'wiki'), os.path.join(ROOT, 'pages')
CATDIR = os.path.join(ROOT, 'categories')
# biographical categories copied from Hebrew Wikipedia; they get no index page of their own
CAT_PARENTS = {
    'ביולוגיה מולקולרית': ['ביולוגיה'], 'ביולוגיה של התא': ['ביולוגיה'],
    'ביוטכנולוגיה': ['ביולוגיה'], 'מיקרוביולוגיה': ['ביולוגיה'],
    'אימונולוגיה': ['ביולוגיה'], 'בוטניקה': ['ביולוגיה'],
    'גנומיקה': ['ביולוגיה'], 'מדעי המחשב': ['מדע'], 'אלגוריתמים': ['מדעי המחשב'],
    'למידת מכונה': ['מדעי המחשב'], 'כלי תוכנה': ['מדעי המחשב'], 'אתיקה במדע': ['מדע'],
    'מכניקת הקוונטים': ['פיזיקה'], 'מידע קוונטי': ['מכניקת הקוונטים'], 'מחשוב קוונטי': ['מידע קוונטי'],
    'פיזיקה מתמטית': ['פיזיקה'], 'פיזיקה של מצב מוצק': ['פיזיקה'], 'שיטות נומריות': ['מדעי המחשב'],
    'ביואינפורמטיקה': ['ביולוגיה'], 'פיזיולוגיה': ['ביולוגיה'],
    'גנטיקה': ['ביולוגיה'], 'וירולוגיה': ['ביולוגיה'], 'אקולוגיה': ['ביולוגיה'],
    'ביוכימיה': ['ביולוגיה', 'כימיה'],
    'כימיה אנליטית': ['כימיה'], 'כימיה אורגנית': ['כימיה'], 'כימיה פיזיקלית': ['כימיה'],
    'אופטיקה': ['פיזיקה'], 'תרמודינמיקה': ['פיזיקה'],
    'אלקטרומגנטיות': ['פיזיקה'], 'מכניקה קלאסית': ['פיזיקה'], 'תורת היחסות': ['פיזיקה'],
    'פיזיקה גרעינית': ['פיזיקה'], 'היסטוריה של הפיזיקה': ['פיזיקה'], 'קבועים פיזיקליים': ['פיזיקה'],
    'ניסויים בפיזיקה': ['פיזיקה', 'ניסויים מדעיים'], 'מכניקה סטטיסטית': ['פיזיקה'],
    'מטרולוגיה': ['פיזיקה', 'שיטות מדידה'], 'פיזיקה אטמוספירית': ['פיזיקה'],
    'פיזיקת חלקיקים': ['פיזיקה'], 'תורת השדות הקוונטית': ['פיזיקת חלקיקים'], 'אקוסטיקה': ['פיזיקה'], 'דינמיקת זורמים': ['מכניקה קלאסית'], 'גלים': ['פיזיקה'], 'ספקטרוסקופיה': ['אופטיקה'], 'אנרגיה ואיכות הסביבה': ['פיזיקה'], 'פיזיקה אטומית': ['פיזיקה'], 'מכניקה של מוצקים': ['מכניקה קלאסית', 'מדע החומרים'], 'טריבולוגיה': ['מכניקה של מוצקים'], 'אסטרופיזיקה': ['פיזיקה'], 'קוסמולוגיה': ['אסטרופיזיקה'], 'מדע החומרים': ['פיזיקה', 'כימיה'], 'זכוכית': ['מדע החומרים'],
    'שיטות מדידה': ['מדע'], 'ניסויים מדעיים': ['מדע'], 'תקשורת מדעית': ['מדע'],
    'ציוד מעבדה': ['מדע'], 'סטטיסטיקה': ['מדע'], 'רפואה': ['מדע'], 'חקלאות': ['מדע'],
}


def cat_children(name):
    return sorted(c for c, ps in CAT_PARENTS.items() if name in ps)


SCIENCE_CATS = ('ביולוגיה', 'כימיה', 'פיזיקה', 'מדע')


def page_cats(title):
    p = os.path.join(SRC, title + '.wiki')
    if not os.path.exists(p):
        return []
    return [c.strip() for c in re.findall(r'\[\[קטגוריה:([^\]|]+)', open(p, encoding='utf-8').read())]


def cat_is_science(name, seen=None):
    if name in SCIENCE_CATS:
        return True
    seen = seen or set()
    if name in seen:
        return False
    seen.add(name)
    return any(cat_is_science(p, seen) for p in CAT_PARENTS.get(name, ()))


def is_science(title):
    return any(cat_is_science(c) for c in page_cats(title))


BIO = re.compile(r'^(ילידי|נפטרים|סגל |עמיתי|בוגרי|מתמטיקאים|עובדי|קריפטוגרפים|חברי|זוכי|פרופסורים|אמריקאים|ישראלים|היסטוריונים)')


def topic_cats(cats):
    return [c for c in cats if not BIO.match(c)]


def lesson_backlinks():
    """article title -> [(label, root-relative path)]: every lesson that links to the article or whose
    syllabus unit lists it, in course order (a unit whose lesson is not written yet points to COURSE.md)."""
    back = {}
    def add(t, label, path):
        lst = back.setdefault(t, [])
        if (label, path) not in lst:
            lst.append((label, path))
    cdir = os.path.join(ROOT, 'course')
    if os.path.isdir(cdir):
        for lf in sorted(os.listdir(cdir)):
            if not lf.endswith('.md'):
                continue
            body = open(os.path.join(cdir, lf), encoding='utf-8').read()
            m = re.match(r'# (.+)', body)
            label = m.group(1).strip() if m else lf[:-3]
            for mm in re.finditer(r'\]\(\.\./pages/([^)\s]+)\.md\)', body):
                add(urllib.parse.unquote(mm.group(1)), label, 'course/' + urllib.parse.quote(lf))
    for tsv, prefix in (('units.tsv', 'שיעור'), ('proofs.tsv', 'שיטות הוכחה')):
        p = os.path.join(ROOT, 'course', tsv)
        if not os.path.exists(p):
            continue
        for row in open(p, encoding='utf-8').read().splitlines():
            parts = row.split('\t')
            if len(parts) < 3 or row.startswith('#') or not row.strip():
                continue
            num, title, lesson = parts[:3]
            label = ('שיעור כלים' if num.startswith('כ') else prefix) + f' {num}: {title}'
            lp = os.path.join(ROOT, 'course', lesson)
            path = 'course/' + urllib.parse.quote(lesson) if os.path.exists(lp) else 'COURSE.md'
            if not os.path.exists(lp):
                label += ' (בכתיבה)'
            if os.path.exists(lp):
                text = open(lp, encoding='utf-8').read()
                for t in re.findall(r'\]\(\.\./pages/([^)\s]+)\.md\)', text):
                    add(urllib.parse.unquote(t), label, path)
            if tsv == 'units.tsv' and len(parts) > 3:
                for a in parts[3].split('|'):
                    a = a.strip()
                    if a and not a.startswith(('he:', 'en:')):
                        add(a, label, path)
    return back


def write_categories(files, sources, back):
    os.makedirs(CATDIR, exist_ok=True)
    for f in os.listdir(CATDIR):
        if f.endswith('.md'):
            os.remove(os.path.join(CATDIR, f))
    bycat, alltitles = {}, []
    for f in files:
        title = f[:-5]
        alltitles.append(title)
        text = open(os.path.join(SRC, f), encoding='utf-8').read()
        cats = topic_cats([c.strip() for c in re.findall(r'\[\[קטגוריה:([^\]|]+)', text)]) or ['שונות']
        for c in cats:
            bycat.setdefault(c, []).append(title)
    def item(t, up):
        en = sources.get(t)
        s = f'* [{t}]({up}pages/{urllib.parse.quote(t)}.md)' + (f' – {disp_src(en)}' if en else '')
        if back.get(t):
            s += ' · בקורס: ' + ', '.join(f'[{l.split(":")[0]}]({up}{ls})' for l, ls in back[t])
        return s
    for c, ts in bycat.items():
        lines = [f'# קטגוריה: {c}', '']
        parents = CAT_PARENTS.get(c, [])
        if parents:
            lines += ['תת-קטגוריה של: ' + ' · '.join(
                f'[{p}]({urllib.parse.quote(p)}.md)' for p in parents), '']
        kids = [k for k in cat_children(c) if k in bycat]
        if kids:
            lines += ['תת-קטגוריות: ' + ' · '.join(
                f'[{k}]({urllib.parse.quote(k)}.md) ({len(bycat[k])})' for k in kids), '']
        lines += [f'{len(ts)} ערכים בוויקי. לצד כל ערך מופיעים השיעורים בקורס שמפנים אליו.', '']
        lines += [item(t, '../') for t in sorted(ts)]
        lines += ['', '---', '[כל הקטגוריות](../CATEGORIES.md) · [הקורס](../COURSE.md) · [דף הבית](../README.md)', '']
        open(os.path.join(CATDIR, c + '.md'), 'w', encoding='utf-8').write('\n'.join(lines))
    big = sorted(bycat, key=lambda c: (-len(bycat[c]), c))
    lines = ['# קטגוריות ואינדקס ערכים', '', '## קטגוריות', '']
    lines += [f'* [{c}](categories/{urllib.parse.quote(c)}.md) ({len(bycat[c])})' for c in big]
    lines += ['', f'## כל הערכים לפי סדר האלף-בית ({len(alltitles)})', '']
    letter = None
    for t in sorted(alltitles, key=lambda x: (not ('\u05d0' <= x[0] <= '\u05ea'), x)):
        L = t[0] if '\u05d0' <= t[0] <= '\u05ea' else 'A–Z'
        if L != letter:
            letter = L
            lines += ['', f'### {L}', '']
        lines.append(item(t, ''))
    lines.append('')
    open(os.path.join(ROOT, 'CATEGORIES.md'), 'w', encoding='utf-8').write('\n'.join(lines))
    return bycat


def split_template(s, i):
    """s[i:] starts with '{{'; return (end_index, inner) with balanced braces."""
    depth, j = 0, i
    while j < len(s):
        if s.startswith('{{', j):
            depth += 1; j += 2; continue
        if s.startswith('}}', j):
            depth -= 1; j += 2
            if depth == 0:
                return j, s[i + 2:j - 2]
            continue
        j += 1
    return len(s), s[i + 2:]


def split_params(inner):
    parts, depth, cur, k = [], 0, '', 0
    while k < len(inner):
        two = inner[k:k + 2]
        if two in ('{{', '[['):
            depth += 1; cur += two; k += 2; continue
        if two in ('}}', ']]'):
            depth -= 1; cur += two; k += 2; continue
        c = inner[k]
        if c == '|' and depth == 0:
            parts.append(cur); cur = ''
        else:
            cur += c
        k += 1
    parts.append(cur)
    name = parts[0].strip()
    pos, named = [], {}
    for p in parts[1:]:
        m = re.match(r'\s*([^=\[\]{}<>]+?)\s*=(.*)$', p, re.S)
        if m:
            named[m.group(1).strip()] = m.group(2)
        else:
            pos.append(p)
    return name, pos, named


def render_template(name, pos, named):
    get = lambda k, d='': named.get(k, pos[int(k) - 1] if k.isdigit() and len(pos) >= int(k) else d)
    if name == 'הערה':
        text = expand(get('1'))
        ref = named.get('שם')
        if text.strip():
            return f'<ref name="{ref}">{text}</ref>' if ref else f'<ref>{text}</ref>'
        return f'<ref name="{ref}"/>' if ref else ''
    if name in ('הערות שוליים', 'reflist', 'Reflist'):
        return '<references/>'
    if name in ('צ-מאמר', 'צ-ספר', 'צ-אתר', 'צ-עיתון', 'cite journal', 'cite book', 'cite web'):
        g = lambda *keys: next((named[k].strip() for k in keys if named.get(k, '').strip()), '')
        au, title = g('מחבר', 'מחברים', 'author', 'last'), g('שם', 'כותרת', 'title')
        work = g('כתב עת', 'כתב-עת', 'אתר', 'עיתון', 'journal', 'work', 'website')
        vol, pages = g('כרך', 'volume'), g('עמודים', 'עמוד', 'pages', 'page')
        year, url = g('שנת הוצאה', 'שנה', 'תאריך', 'year', 'date'), g('כתובת', 'url')
        pub, doi = g('מוציא לאור', 'publisher'), g('doi', 'DOI')
        pmid, isbn = g('pmid', 'PMID'), g('מסת"ב', 'isbn', 'ISBN')
        name_t = f'[{url} {title}]' if url and title else (title or url)
        bits = [b for b in (au, name_t, (f"''{work}''" if work else ''), pub, vol, pages, year) if b]
        s = ', '.join(bits)
        for lab, val, pre in (('doi', doi, 'https://doi.org/'), ('PMID', pmid, 'https://pubmed.ncbi.nlm.nih.gov/'), ('מסת"ב', isbn, '')):
            if val:
                s += f', [{pre}{val} {lab}:{val}]' if pre else f', {lab} {val}'
        return s + ('.' if s and not s.endswith('.') else '')
    if name in ('PMID', 'pmid'):
        p = get('1').strip()
        return f'[https://pubmed.ncbi.nlm.nih.gov/{p} PMID:{p}]'
    if name in ('ISBN', 'מסת"ב'):
        return 'מסת"ב ' + get('1').strip()
    if name == 'DOI':
        d = get('1').strip()
        return f'[https://doi.org/{d} doi:{d}]'
    if name.lower() == 'arxiv':
        a = get('1').strip()
        return f'[https://arxiv.org/abs/{a} arXiv:{a}]'
    if name == 'ערך מורחב':
        links = ', '.join(f'[[{p.strip()}]]' for p in pos if p.strip())
        return f"''ערך מורחב: {links}''"
    if name == 'אנגלית':
        v = get('1').strip()
        return f'<span dir="ltr">{v}</span>' if v else '(באנגלית)'
    if name == 'משוואה':
        return expand(get('1'))
    if name in ('ltr', 'שמאל'):
        return expand(get('1'))
    if name == 'MathWorld':
        u = (named.get('urlname') or get('1')).strip()
        t = (named.get('title') or get('2') or u).strip()
        if u:
            return f'(באנגלית) [https://mathworld.wolfram.com/{u}.html {t}], באתר MathWorld'
        return '[https://mathworld.wolfram.com MathWorld]'
    if name == 'פירוש נוסף':
        return ''
    if name == 'מדען':
        return ''
    if name == 'דרוש מקור':
        return ''
    if name == 'ציטוט':
        body = expand(named.get('תוכן') or get('1'))
        src = expand(named.get('מקור') or get('2'))
        return f'<blockquote>{body}' + (f'<br/>— {src}' if src.strip() else '') + '</blockquote>'
    if name == 'אין לבלבל':
        links = ', '.join(f'[[{p.strip()}]]' for p in pos if p.strip())
        return f"''אין לבלבל עם {links}.''" if links else ''
    if name == 'OEIS':
        a = (named.get('id') or get('1')).strip()
        return f'(סדרה [https://oeis.org/{a} {a}] ב-OEIS)'
    return ''  # unknown templates are dropped


def expand(s):
    out, i = [], 0
    while True:
        j = s.find('{{', i)
        if j < 0:
            out.append(s[i:]); break
        out.append(s[i:j])
        end, inner = split_template(s, j)
        name, pos, named = split_params(inner)
        out.append(render_template(name, pos, named))
        i = end
    return ''.join(out)


def strip_file_links(s):
    """Replace [[קובץ:...]] with an image from Wikimedia Commons."""
    out, i = [], 0
    while True:
        m = re.search(r'\[\[(?:קובץ|File|Image|תמונה):', s[i:])
        if not m:
            out.append(s[i:]); break
        j = i + m.start(); out.append(s[i:j])
        depth, k = 0, j
        while k < len(s):
            if s.startswith('[[', k): depth += 1; k += 2; continue
            if s.startswith(']]', k):
                depth -= 1; k += 2
                if depth == 0: break
                continue
            k += 1
        inner = s[j + 2:k - 2]
        parts = inner.split('|')
        fname = parts[0].split(':', 1)[1].strip()
        caption = parts[-1] if len(parts) > 1 else ''
        caption = re.sub(r'\[\[(?:[^|\]]*\|)?([^\]]*)\]\]', r'\1', caption)
        local_img = os.path.join(ROOT, 'course', 'img', fname)
        if os.path.exists(local_img):
            url = '../course/img/' + urllib.parse.quote(fname)
            width = 560
        else:
            url = 'https://commons.wikimedia.org/wiki/Special:FilePath/' + urllib.parse.quote(fname.replace(' ', '_'))
            width = 320
        cap = caption.replace('"', "'")
        out.append(f'<img src="{url}" alt="{cap}" width="{width}">\n\n<sub>{cap}</sub>\n\n')
        i = k
    return ''.join(out)


def preprocess(text):
    # '}}' inside <math> would close an enclosing {{template}} early; TeX ignores the space
    def _sep(m):
        b = m.group(1)
        while '}}' in b:
            b = b.replace('}}', '} }')
        while '{{' in b:  # '{{{' would be read as a template parameter
            b = b.replace('{{', '{ {')
        return '<math>' + b + '</math>'
    text = re.sub(r'<math>(.*?)</math>', _sep, text, flags=re.S)
    cats = re.findall(r'\[\[קטגוריה:([^\]|]+)(?:\|[^\]]*)?\]\]', text)
    text = re.sub(r'\[\[קטגוריה:[^\]]*\]\]\n?', '', text)
    text = re.sub(r'__[A-Z]+__', '', text)
    text = strip_file_links(text)
    text = expand(text)
    text = text.replace('<div dir="ltr">', '').replace('</div>', '')
    return text, cats


def fix_math(md):
    """Use GitHub's robust math syntax: ```math blocks and $`...`$ inline."""
    md = re.sub(r'\\operatorname\s*\{', r'\\mathrm{', md)  # GitHub's MathJax rejects \operatorname
    for mw, tex in (('R', 'mathbb{R}'), ('N', 'mathbb{N}'), ('Z', 'mathbb{Z}'), ('Q', 'mathbb{Q}'), ('C', 'mathbb{C}'), ('Complex', 'mathbb{C}'), ('infin', 'infty')):
        md = re.sub(r'\\' + mw + r'(?![A-Za-z])', lambda m, t=tex: '\\' + t, md)  # MediaWiki-only macros
    def display(m):
        # keep the block inside a list item: indent it like the line it came from
        line = md[md.rfind('\n', 0, m.start()) + 1:m.start()]
        lead = re.match(r'[ ]*(?:(?:\d+\.|[*+-])[ ]+)?', line).group(0)
        ind = ' ' * len(lead)
        body = '\n'.join(ind + l for l in m.group(1).strip().split('\n'))
        return f'\n\n{ind}```math\n{body}\n{ind}```\n\n'
    md = re.sub(r'\$\$(.+?)\$\$', display, md, flags=re.S)
    parts = re.split(r'([ ]*```math\n.*?\n[ ]*```)', md, flags=re.S)
    for i in range(0, len(parts), 2):
        parts[i] = re.sub(r'(?<![\\$])\$(?!\$)([^$\n]+?)(?<!\\)\$', lambda m: '$`' + m.group(1) + '`$', parts[i])
    md = ''.join(parts)
    # GitHub reads '<' followed by a letter or backslash as the start of an HTML tag
    lt = re.compile(r'<(?=[A-Za-z\\])')
    md = re.sub(r'(```math\n)(.*?)(\n[ ]*```)', lambda m: m.group(1) + lt.sub(r'\\lt ', m.group(2)) + m.group(3), md, flags=re.S)
    return re.sub(r'(\$`)(.+?)(`\$)', lambda m: m.group(1) + lt.sub(r'\\lt ', m.group(2)) + m.group(3), md)


def load_aliases():
    p = os.path.join(ROOT, 'LINK-ALIASES.tsv')
    al = {}
    if os.path.exists(p):
        for line in open(p, encoding='utf-8').read().splitlines():
            if '\t' in line and not line.startswith('#'):
                a, b = line.split('\t', 1)
                al[a.strip()] = b.strip()
    return al


ALIASES = None


def fix_links(md, local):
    global ALIASES
    if ALIASES is None:
        ALIASES = load_aliases()
    def repl(m):
        label, target = m.group(1), m.group(2)
        if re.match(r'https?://', target):
            return m.group(0)
        t = urllib.parse.unquote(target).replace('_', ' ').split('#')[0].strip()
        if t not in local:
            t = ALIASES.get(t, t)
        if t in local:
            return f'[{label}]({urllib.parse.quote(t)}.md)'
        return f'[{label}](https://he.wikipedia.org/wiki/{urllib.parse.quote(t.replace(" ", "_"))})'
    # one pass (so a rewritten link is not rewritten again); the "wikilink" form first,
    # because its target may itself contain parentheses
    def either(m):
        if m.group(1) is not None:
            return repl(_M(m.group(1), m.group(2)))
        return repl(_M(m.group(3), m.group(4)))
    # links inside raw HTML (tables that pandoc could not turn into Markdown)
    md = re.sub(r'<a href="([^"]+)" title="wikilink">',
                lambda m: '<a href="' + repl(_M('', html.unescape(m.group(1))))[3:-1] + '">', md)
    return re.sub(r'\[([^\]]*)\]\((\S+) "wikilink"\)|\[([^\]]*)\]\(([^)\s]+)\)', either, md)


class _M:
    def __init__(self, label, target):
        self._g = (None, label, target)

    def group(self, i):
        return self._g[i] if i else f'[{self._g[1]}]({self._g[2]})'



SCHOOL = [  # key, index file, title, one-line description
    ('9', 'GRADE9.md', 'מתמטיקה לכיתה ט', 'אלגברה, פונקציה קווית, משוואות ריבועיות, שורשים, סטטיסטיקה והסתברות'),
    ('10', 'GRADE10.md', 'מתמטיקה לכיתה י (5 יח"ל)', 'פרבולה, אי-שוויונים, גאומטריה אנליטית, טריגונומטריה, סדרות, מבוא לנגזרות, הסתברות'),
    ('11', 'GRADE11.md', 'מתמטיקה לכיתה יא (5 יח"ל)', 'אינדוקציה, טריגונומטריה במישור ובמרחב, חקירת פונקציות, הסתברות, מבוא לאינטגרלים'),
    ('12', 'GRADE12.md', 'מתמטיקה לכיתה יב (5 יח"ל)', 'וקטורים, מספרים מרוכבים, פונקציות מעריכיות ולוגריתמיות, טריגונומטריה, אינטגרלים, גדילה ודעיכה'),
    ('G', 'GEOMETRY.md', 'גאומטריה של המישור', 'כל משפט עם ציור והדגשות, הוכחה בעזרת משפטים קודמים והוכחה שנייה מהיסודות'),
    ('B9', 'BIOTECH9.md', 'ביוטכנולוגיה לכיתה ט: רקע בכימיה ובביולוגיה', 'הכנה למגמה: אטומים וקשרים, תמיסות, pH, מולקולות החיים, התא וקרום התא'),
    ('B10', 'BIOTECH10.md', 'ביוטכנולוגיה לכיתה י: מבוא לביוטכנולוגיה ומעבדות 1–6', 'מיקרואורגניזמים, גידול, אנזימים, תסיסה, הגנום, אתיקה, תכנון ניסוי, ומעבדות החובה בביוכימיה'),
    ('B11', 'BIOTECH11.md', 'ביוטכנולוגיה לכיתה יא: עקרונות ושיטות בהנדסה גנטית', 'DNA, ביטוי גנים, אנזימי הגבלה, שיבוט, PCR ו-qPCR, Western blot, CRISPR, ומעבדות pGLO ו-CRISPR'),
    ('B12', 'BIOTECH12.md', 'ביוטכנולוגיה לכיתה יב: תרביות תאים, אימונולוגיה, ביואינפורמטיקה ופרויקט הגמר', 'תרביות תאי בעלי חיים וצמחים, נוגדנים ואבחון, ביואינפורמטיקה, חלבונים רקומביננטיים, ועבודת הגמר ביישומי ביוטכנולוגיה'),
]
BIO_INTRO = ['רצף של ארבעה קורסים, מכיתה ט ועד כיתה יב, לפי מגמת הביוטכנולוגיה ברמה של **10 יחידות לימוד**:',
             '* **מערכות ביוטכנולוגיות** (5 יח"ל): מבוא לביוטכנולוגיה (30%, כיתה י), ופרקי החובה (70%): הנדסה גנטית (כיתה יא), תרביות תאים, אימונולוגיה וביואינפורמטיקה (כיתה יב), ושמונה מעבדות החובה (כיתות י–יא).',
             '* **יישומי ביוטכנולוגיה** (5 יח"ל): פרויקט מחקר ועבודת גמר (כיתה יב).',
             'כיתה ט נותנת את הרקע בכימיה ובביולוגיה שנדרש לפני תחילת המגמה בכיתה י. החלוקה לכיתות היא המלצה; בתי ספר שונים מחלקים את החומר מעט אחרת. '
             'תוכנית הלימודים הרשמית מופיעה [באתר משרד החינוך](https://pop.education.gov.il/tchumey_daat/biotechnology/high-school/pedagogy/curriculum/).',
             'בכל שיעור: הסבר, איורים, דוגמאות פתורות שלב אחר שלב, תרגילים עם פתרונות מלאים (מוסתרים, לחצו על "פתרון"), ולכל דוגמה ותרגיל איור שעוזר להבין.', '']


def school_rows():
    path = os.path.join(ROOT, 'course', 'school.tsv')
    rows = []
    if os.path.exists(path):
        for row in open(path, encoding='utf-8').read().splitlines():
            if row.strip() and not row.startswith('#'):
                rows.append(row.split('\t'))
    return rows


def _tsv(name):
    path = os.path.join(ROOT, 'course', name)
    rows = []
    if os.path.exists(path):
        for row in open(path, encoding='utf-8').read().splitlines():
            if row.strip() and not row.startswith('#'):
                rows.append(row.split('\t'))
    return rows


def _lesson_item(num, title, lesson):
    """One flat-list line: a link if the lesson exists, plain text otherwise."""
    if os.path.exists(os.path.join(ROOT, 'course', lesson)):
        return f'* [{num}. {title}](course/{urllib.parse.quote(lesson)})'
    return f'* {num}. {title} (בכתיבה)'


def school_section():
    rows = school_rows()
    out = ['## תיכון', '',
           'קורסים לפי שכבת גיל, מכיתה ט ועד כיתה יב: מתמטיקה ב-5 יחידות לימוד, גאומטריה של המישור, '
           'וארבעת קורסי מגמת הביוטכנולוגיה. בכל שיעור: הסבר, איורים, דוגמאות פתורות שלב אחר שלב, '
           'ותרגילים עם פתרונות מלאים.', '',
           'ריכוז נוסף: [דף קורסי התיכון](SCHOOL.md) · [דף קורסי הביוטכנולוגיה](BIOTECH.md)', '']
    for k, f, t, d in SCHOOL:
        ls = [r for r in rows if r[0] == k]
        n = sum(1 for r in ls if os.path.exists(os.path.join(ROOT, 'course', r[3])))
        out += [f'### [{t}]({f}) — {n} שיעורים', '', d, '']
        for r in ls:
            out.append(_lesson_item(r[1], r[2], r[3]))
        out.append('')
    return out


def academic_section():
    out = ['## קורסים אקדמיים מלאים', '',
           'ארבעה קורסים ברמת תואר, שכל אחד מהם בנוי כך שבסופו אפשר לקרוא מאמר מחקר בתחום, '
           'ולצידם קורס קצר בשיטות הוכחה. כל שיעור כולל דוגמאות פתורות ותרגילים עם פתרונות, '
           'ולכל דוגמה ולכל תרגיל יש איור משלו.', '']
    blocks = [
        ('תורת המספרים בעברית', 'COURSE.md', 'units.tsv',
         'מהתחלקות ועד השערת רימן ותוכנית לנגלנדס. שיעורי הכלים (כ1, כ2, ...) מסבירים כל כלי מתמטי '
         'שאינו נלמד בתיכון, בדיוק לפני השיעור הראשון שמשתמש בו.'),
        ('ביואינפורמטיקה', 'BIOINF.md', 'bioinf.tsv',
         'ארבע שנות לימוד ועוד קורסי בחירה וסמינר מסכם: מיסודות ביולוגיים ועד אומיקס, מבנה, '
         'רשתות, למידת מכונה, רפואה גנומית וקריאה ביקורתית של מאמרים. היקף הנושאים נבדק מול מסגרת '
         'הכשירויות של ISCB ומול תוכניות הלימוד ב-MIT, UCSD, מישיגן, הונג קונג, הטכניון, '
         'תל אביב ובר-אילן.'),
        ('מכניקת הקוונטים: מהיסודות ועד מחשוב קוונטי', 'QUANTUM.md', 'quantum.tsv',
         'משוואת שרדינגר, בורות פוטנציאל וחישוב נומרי של פונקציות גל, המתנד ההרמוני, סימון דיראק, אטום המימן, '
         'תורת ההפרעות, קוונטיזציה שנייה, מודל איזינג, תורת BCS, משוואת דיראק, מידע קוונטי, ואלגוריתמים קוונטיים: '
         'שור, גרובר, VQE ו-QAOA. לפני כל נושא — שיעור רקע מתמטי (מ1, מ2, ...).'),
        ('P מול NP: סיבוכיות חישובית מההתחלה', 'COMPLEXITY.md', 'complexity.tsv',
         'מהשאלה "מהי בעיה חישובית" ועד התוצאות של סתיו 2026: מכונות טיורינג, SAT ו-UNSAT, רזולוציה, NP-שלמות, '
         'PSPACE, ספירה ומעגלים, המחסומים בפני הוכחה, אלגוריתמים מעריכיים והפרכת ETH. '
         'השאלה האם P שווה ל-NP פתוחה, והקורס מסביר למה. לפני כל נושא: שיעור רקע (ר1, ר2, ...).'),
        ('שיטות הוכחה בתורת המספרים', 'PROOFS.md', 'proofs.tsv',
         'קורס קצר ומשלים: אינדוקציה, שלילה, שובך היונים, ירידה אינסופית ועוד — כל שיטה בשיעור משלה.'),
    ]
    for title, hub, tsv, desc in blocks:
        rows = [r[1:] if len(r) == 5 else r for r in _tsv(tsv)]
        n = sum(1 for r in rows if os.path.exists(os.path.join(ROOT, 'course', r[2])))
        out += [f'### [{title}]({hub}) — {n} שיעורים', '', desc, '']
        for r in rows:
            out.append(_lesson_item(r[0], r[1], r[2]))
        out.append('')
    return out


TERMS_OLD = [  # unused; the hub is built from wiki/ categories
    ('W01-Cas9.md', 'Cas9', 'האנזים החותך של מערכת CRISPR, ואיך מכוונים אותו לרצף שנבחר', 'ביולוגיה'),
    ('W02-אלגינט.md', 'אלגינט', 'רב-סוכר מאצות שיוצר ג׳ל עם סידן, ומשמש לקיבוע תאים ואנזימים', 'כימיה'),
    ('W03-בטא-גלקטוזידאז.md', 'בטא-גלקטוזידאז', 'האנזים של הגן lacZ, והבסיס לסינון כחול-לבן', 'ביולוגיה'),
    ('W04-קוסמיד.md', 'קוסמיד', 'נשא שמשלב פלסמיד ופאג׳ למדא, לשיבוט קטעי DNA גדולים', 'ביולוגיה'),
    ('W05-ניסוי-מזלסון-וסטאל.md', 'ניסוי מזלסון וסטאל', 'הניסוי שהוכיח ששכפול ה-DNA הוא חצי-שמרני', 'ביולוגיה'),
    ('W06-עקומת-גדילה.md', 'עקומת גדילה של תרבית חיידקים', 'ארבעת שלבי הגדילה, זמן דור, ודרכי המדידה', 'ביולוגיה'),
    ('W07-אורז-זהוב.md', 'אורז זהוב', 'אורז מהונדס שמייצר בטא-קרוטן, והוויכוח סביבו', 'ביולוגיה'),
    ('W08-תאי-גזע-מושרים.md', 'תאי גזע פלוריפוטנטיים מושרים (iPS)', 'תא בוגר שתוכנת מחדש: ארבעת גורמי יאמאנקה והיישומים', 'ביולוגיה'),
    ('W09-אגלוטינציה.md', 'אגלוטינציה', 'צימות תאים בעזרת נוגדנים, אפקט פרוזון וקביעת סוג דם', 'ביולוגיה'),
    ('W10-BLAST.md', 'BLAST ויישור רצפים', 'חיפוש דמיון במאגר, ציון וערך E, ויישור מרובה', 'ביולוגיה'),
    ('W11-חלבון-רקומביננטי.md', 'חלבון רקומביננטי', 'ייצור חלבון במארח זר: שלבים, מערכות ביטוי ודוגמאות', 'ביולוגיה'),
    ('W12-כרזה-מדעית.md', 'כרזה מדעית', 'מבנה, עיצוב והצגה של כרזה בכנס ובעבודת גמר', 'כללי'),
]


def write_terms():
    """TERMS.md: the science wiki hub (biology, chemistry, physics entries)."""
    bycat, back = {}, lesson_backlinks()
    for f in sorted(os.listdir(SRC)):
        if not f.endswith('.wiki'):
            continue
        title = f[:-5]
        cats = page_cats(title)
        for c in cats:
            if c in SCIENCE_CATS:
                bycat.setdefault(c, []).append((title, [x for x in cats if x not in SCIENCE_CATS]))
    order = [c for c in ('ביולוגיה', 'כימיה', 'פיזיקה', 'מדע') if c in bycat]
    total = len({t for c in bycat for t, _ in bycat[c]})
    lines = ['# ויקי מדעים', '',
             f'ערכים בביולוגיה, בכימיה ובפיזיקה שאין להם ערך נפרד בוויקיפדיה העברית, ושנדרשים ב[קורסי התיכון](SCHOOL.md). '
             f'כרגע {total} ערכים.', '',
             'כל ערך נכתב בקוד ויקי תקני עם הפניות, בדיוק כמו ערכי [ויקי תורת המספרים](README.md): '
             'הוא מופיע כדף לקריאה בתיקייה `pages/`, וכקוד ויקי בתיקייה `wiki/` שאפשר להעתיק ישירות לוויקיפדיה.', '',
             '**רישיון:** [CC BY-SA 4.0](LICENSE-CONTENT.md), כמו ויקיפדיה.', '']
    for c in order:
        lines += [f'## [{c}](categories/{urllib.parse.quote(c)}.md)', '']
        for title, sub in sorted(set((t, tuple(s)) for t, s in bycat[c])):
            s = f'* [{title}](pages/{urllib.parse.quote(title)}.md)'
            if sub:
                s += ' – ' + ', '.join(sub)
            if back.get(title):
                s += ' · בקורס: ' + ', '.join(f'[{l.split(":")[0]}]({ls})' for l, ls in back[title][:3])
            lines.append(s)
        lines.append('')
    lines += ['---', '[כל הקטגוריות](CATEGORIES.md) · [קורסי התיכון](SCHOOL.md) · [ביוטכנולוגיה](BIOTECH.md) · [דף הבית](README.md)', '',
              '<sub>החומר מופץ ברישיון [CC BY 4.0](LICENSE-CONTENT.md): מותר להעתיק ולשנות, בתנאי שמציינים את המקור (WIKI — gershonavi).</sub>', '']
    open(os.path.join(ROOT, 'TERMS.md'), 'w', encoding='utf-8').write('\n'.join(lines))


def write_school():
    rows = school_rows()
    hub = ['# קורסים לתיכון', '',
           'קורסים לפי שכבת גיל, מכיתה ט ועד כיתה יב: מתמטיקה (5 יחידות לימוד), גאומטריה של המישור, וביוטכנולוגיה.',
           'בכל שיעור יש הסבר, דוגמאות פתורות שלב אחר שלב, תרגילים עם פתרונות מלאים, גרפים ואיורים, והפניות להעמקה.', '',
           '# מתמטיקה', '']
    bio_hub = ['# ביוטכנולוגיה לתיכון', ''] + BIO_INTRO
    for k, f, t, d in SCHOOL:
        if k == 'B9':
            hub += ['# ביוטכנולוגיה', ''] + BIO_INTRO
        lessons = [r for r in rows if r[0] == k]
        hub += [f'## [{t}]({f})', '', d, '']
        lines = [f'# {t}', '']
        if k.startswith('B'):
            lines += BIO_INTRO
            bio_hub += [f'## [{t}]({f})', '', d, '']
        elif k == 'G':
            lines += ['קורס בגאומטריה של המישור, שבנוי כשרשרת: כל משפט מוכח רק בעזרת האקסיומות והמשפטים שלפניו.',
                      'לכל משפט יש **ציור** שבו מודגש מה נתון (בכחול) ומה צריך להוכיח (באדום), ושתי הוכחות:',
                      '* **הוכחה א** – בעזרת משפטים מתקדמים יותר מהשיעורים הקודמים, הדרך הקצרה והמקובלת בבית הספר;',
                      '* **הוכחה ב** – בעזרת מינימום משפטים קודמים, קרוב ככל האפשר לאקסיומות, כדי לראות על מה המשפט באמת נשען.',
                      'בסוף כל שיעור יש תרגילים עם פתרונות.', '']
        else:
            lines += ['הקורס עוקב אחרי תוכנית הלימודים במתמטיקה לשכבה (רמת 5 יחידות לימוד). בכל שיעור: הסבר, דוגמאות פתורות שלב אחר שלב, '
                      'תרגילים עם פתרונות מלאים (מוסתרים, לחצו על "פתרון"), גרפים, והפניות להעמקה.',
                      'נושאי הגאומטריה של השכבה נמצאים בקורס הנפרד [גאומטריה של המישור](GEOMETRY.md).', '']
        lines += ['| שיעור | נושא | בקצרה |', '|---|---|---|']
        for _, num, title, lesson, idea in lessons:
            ok = os.path.exists(os.path.join(ROOT, 'course', lesson))
            link = f'[{title}](course/{urllib.parse.quote(lesson)})' if ok else f'{title} (בהכנה)'
            lines.append(f'| {num} | {link} | {idea} |')
            if ok:
                hub.append(f'* [{num}. {title}](course/{urllib.parse.quote(lesson)})')
                if k.startswith('B'):
                    bio_hub.append(f'* [{num}. {title}](course/{urllib.parse.quote(lesson)})')
        hub.append('')
        if k.startswith('B'):
            bio_hub.append('')
        lines += ['', '---', ('[כל קורסי הביוטכנולוגיה](BIOTECH.md) · ' if k.startswith('B') else '') + '[כל קורסי התיכון](SCHOOL.md) · [דף הבית](README.md)', '',
                  '<sub>החומר מופץ ברישיון [CC BY 4.0](LICENSE-CONTENT.md): מותר להעתיק ולשנות, בתנאי שמציינים את המקור (WIKI — gershonavi).</sub>', '']
        open(os.path.join(ROOT, f), 'w', encoding='utf-8').write('\n'.join(lines))
    hub += ['---', '[דף הבית](README.md)', '', '<sub>החומר מופץ ברישיון [CC BY 4.0](LICENSE-CONTENT.md): מותר להעתיק ולשנות, בתנאי שמציינים את המקור (WIKI — gershonavi).</sub>', '']
    open(os.path.join(ROOT, 'SCHOOL.md'), 'w', encoding='utf-8').write('\n'.join(hub))
    bio_hub += ['---', '[כל קורסי התיכון](SCHOOL.md) · [דף הבית](README.md)', '', '<sub>החומר מופץ ברישיון [CC BY 4.0](LICENSE-CONTENT.md): מותר להעתיק ולשנות, בתנאי שמציינים את המקור (WIKI — gershonavi).</sub>', '']
    open(os.path.join(ROOT, 'BIOTECH.md'), 'w', encoding='utf-8').write('\n'.join(bio_hub))


def disp_src(en):
    if en.startswith('orig:'):
        return 'ערך מקורי'
    return 'ru:' + en[7:] + ' (ערך מקורי)' if en.startswith('ruorig:') else en


def write_index(files, sources):
    bycat = {}
    for f in files:
        title = f[:-5]
        text = open(os.path.join(SRC, f), encoding='utf-8').read()
        cats = topic_cats([c.strip() for c in re.findall(r'\[\[קטגוריה:([^\]|]+)', text)]) or ['שונות']
        bycat.setdefault(cats[0], []).append(title)
    lines = ['# ויקי תורת המספרים בעברית', '',
             'אוסף קורסים מלאים בעברית — לתיכון ולרמת תואר — ואוסף ערכי ויקיפדיה בעברית שנכתבו עבורם. '
             'כל התוכן פתוח, וכל ערך כתוב בקוד ויקי תקני שאפשר להעתיק ישירות לוויקיפדיה.', '',
             'שלושת החלקים של הדף: **תיכון**, **קורסים אקדמיים מלאים**, ו**ערכי ויקיפדיה בעברית**. '
             'בכל חלק רשימה שטוחה ומלאה של כל השיעורים או הערכים, כדי שאפשר יהיה למצוא כל דבר '
             'בחיפוש בדף (Ctrl+F).', '',
             'כל התוכן זמין גם כאתר: **[gershonavi.github.io/WIKI](https://gershonavi.github.io/WIKI/)**.', '',
             '---', '',
             *school_section(),
             '---', '',
             *academic_section(),
             '---', '',
             '## ערכי ויקיפדיה בעברית', '',
             f'**{len(files)} ערכים**, מסודרים לפי נושא. כל ערך מופיע כאן פעם אחת, תחת הקטגוריה הראשית שלו; בדף הקטגוריות הוא יכול להופיע בכמה קטגוריות. '
             'כל ערך קיים פעמיים בקוד המקור: כדף לקריאה בתיקייה `pages/`, וכקוד ויקי בתיקייה `wiki/`.', '',
             'אינדקסים נוספים: [קטגוריות וערכים לפי האלף-בית](CATEGORIES.md) · '
             '[ערכי המדעים](TERMS.md)', '',
             '**לפני העתקה לוויקיפדיה:** כדאי לעבור על הערך ולוודא שהניסוח והעובדות תואמים את מקורותיו.', '']
    for cat in sorted(bycat):
        lines += [f'### [{cat}](categories/{urllib.parse.quote(cat)}.md)', '']
        for t in sorted(bycat[cat]):
            en = sources.get(t)
            lines.append(f'* [{t}](pages/{urllib.parse.quote(t)}.md)' + (f' – {disp_src(en)}' if en else ''))
        lines.append('')
    lines += ['---', '',
              '## רישיון ובנייה', '',
              'מותר להעתיק ולשנות כל דבר באתר, בתנאי שמציינים את המקור (WIKI — gershonavi). הערכים המתורגמים ברישיון [CC BY-SA 4.0](LICENSE-CONTENT.md), כמו ויקיפדיה, כך שכל אחד רשאי להעתיק '
              'אותו בחזרה לוויקיפדיה עם ציון המקור. הקוד (סקריפט ההמרה) ברישיון [MIT](LICENSE).', '',
              'בנייה מחדש:', '', '```', 'python3 build.py', '```', '',
              'הסקריפט ממיר כל קובץ `wiki/*.wiki` לדף Markdown ב-`pages/` (דורש pandoc), ובונה מחדש '
              'את דפי הקורסים ואת הדף הזה.', '']
    open(os.path.join(ROOT, 'README.md'), 'w', encoding='utf-8').write('\n'.join(lines))


QUANTUM_PARTS = {'א': 'חלק א – יסודות: מגל למשוואת שרדינגר', 'ב': 'חלק ב – הפורמליזם',
                 'ג': 'חלק ג – תלת-ממד, תנע זוויתי וקירובים', 'ד': 'חלק ד – רב-גופים ויחסות',
                 'ה': 'חלק ה – מידע קוונטי', 'ו': 'חלק ו – מחשוב ואלגוריתמים קוונטיים'}


def write_quantum(local):
    path = os.path.join(ROOT, 'course', 'quantum.tsv')
    if not os.path.exists(path):
        return
    lines = ['# קורס אקדמי: מכניקת הקוונטים — מהיסודות ועד מחשוב קוונטי', '',
             'קורס בהיקף של תואר ראשון ותחילת תואר שני: מהתופעות שהפילו את הפיזיקה הקלאסית, דרך משוואת שרדינגר, '
             'אטום המימן, ספין ותורת ההפרעות, אל מערכות רבות-גוף (קוונטיזציה שנייה, מודל איזינג, תורת BCS), '
             'משוואת דיראק, מידע קוונטי, ובסוף מחשוב קוונטי ואלגוריתמים: שור, גרובר, VQE ו-QAOA.', '',
             'הקורס עומד בפני עצמו. כל כלי מתמטי נלמד ב**שיעור רקע מתמטי** (מ1, מ2, ...) שמופיע בדיוק לפני '
             'השיעור הראשון שמשתמש בו: מספרים מרוכבים, משוואות דיפרנציאליות, פורייה, אלגברה לינארית, מרחבי הילברט '
             'ותורת שטורם–ליוביל, פולינומי הרמיט, לז\'נדר ולגר, מכניקה אנליטית, מכניקה סטטיסטית, יחסות, '
             'מכפלות טנזוריות, סיבוכיות ואופטימיזציה.', '',
             'הסדר בנוי לפי הדרך שבה ההבנה נבנית. היקף הנושאים נבדק מול תוכניות הלימוד ב-MIT ‏(8.04, 8.05, 8.06, 8.370), '
             'ב-Caltech ‏(Ph219 של פרסקיל), ובאוניברסיטה העברית ובטכניון.', '',
             'בכל שיעור יש הסבר, דוגמאות פתורות שלב אחר שלב, ותרגילים עם פתרונות מלאים. לכל דוגמה ולכל תרגיל יש איור, '
             'ורוב האיורים מחושבים נומרית (האיורים נוצרים על ידי `course/school_figures.py`).', '',
             'מקרא: ערכים בלי סימון נמצאים בוויקי הזה; ↗ – ערך קיים בוויקיפדיה העברית.', '']
    rows = []
    for row in open(path, encoding='utf-8').read().splitlines():
        if row.strip() and not row.startswith('#'):
            rows.append(row.split('\t'))
    for key, name in QUANTUM_PARTS.items():
        lines += ['## ' + name, '']
        for part, num, title, lesson, arts in rows:
            if part != key:
                continue
            kind = 'רקע מתמטי' if num.startswith('מ') else 'יחידה'
            lines += [f'### {kind} {num}: {title}', '']
            if os.path.exists(os.path.join(ROOT, 'course', lesson)):
                lines.append(f'**[שיעור {num}: {title}](course/{urllib.parse.quote(lesson)})**')
            else:
                lines.append(f'שיעור {num}: {title} (בכתיבה)')
            lines.append('')
            items = []
            for a in arts.split('|'):
                a = a.strip()
                if not a:
                    continue
                if a.startswith('he:'):
                    t = a[3:]
                    items.append(f'[{t}](https://he.wikipedia.org/wiki/{urllib.parse.quote(t.replace(" ", "_"))}) ↗')
                elif a in local:
                    items.append(f'[{a}](pages/{urllib.parse.quote(a)}.md)')
                else:
                    items.append(f'{a} ⏳')
            lines += ['ערכים: ' + ' · '.join(items), '']
    lines += ['---', '<sub>החומר מופץ ברישיון [CC BY 4.0](LICENSE-CONTENT.md): מותר להעתיק ולשנות, בתנאי שמציינים את המקור (WIKI — gershonavi).</sub>', '']
    open(os.path.join(ROOT, 'QUANTUM.md'), 'w', encoding='utf-8').write('\n'.join(lines))


COMPLEXITY_PARTS = {'א': 'חלק א – יסודות: בעיות, אלגוריתמים ומכונות', 'ב': 'חלק ב – SAT ו-UNSAT',
                    'ג': 'חלק ג – NP-שלמות', 'ד': 'חלק ד – המפה הרחבה: מקום, אקראיות, ספירה ומעגלים',
                    'ה': 'חלק ה – למה זה קשה: המחסומים והחסמים הידועים',
                    'ו': 'חלק ו – סיבוכיות עדינה: אלגוריתמים מעריכיים ו-ETH',
                    'ז': 'חלק ז – סתיו 2026', 'ח': 'חלק ח – איפה עומדים היום'}


def write_complexity(local):
    path = os.path.join(ROOT, 'course', 'complexity.tsv')
    if not os.path.exists(path):
        return
    lines = ['# קורס אקדמי: P מול NP — סיבוכיות חישובית מההתחלה ועד 2026', '',
             'האם כל בעיה שקל לבדוק את הפתרון שלה היא גם בעיה שקל לפתור? זו שאלת P מול NP, אחת משבע בעיות המילניום '
             'של מכון קליי. **השאלה פתוחה**: אין כיום הוכחה מקובלת לאף אחד מהכיוונים. הקורס מסביר מה בדיוק השאלה, מה כבר '
             'הוכח סביבה, למה שיטות ההוכחה המוכרות אינן מספיקות, ומה התחדש בסתיו 2026.', '',
             'הקורס מתחיל מידע של תיכון ואינו מניח רקע במדעי המחשב. כל כלי מתמטי נלמד ב**שיעור רקע** (ר1, ר2, ...) שמופיע '
             'בדיוק לפני השיעור הראשון שמשתמש בו: קצב גדילה, לוגיקה, גרפים, הסתברות, פולינומים ומעגלים אריתמטיים.', '',
             'החוט המרכזי הוא ההבדל בין **SAT** ל-**UNSAT**: כדי לשכנע שלנוסחה יש פתרון מספיק להראות אותו, אבל כדי לשכנע '
             'שאין לה פתרון צריך הוכחה, ואיש אינו יודע אם תמיד קיימת הוכחה קצרה.', '',
             'בכל שיעור יש הסבר, הוכחות מלאות, דוגמאות שעובדים עליהן ביד עם כל המספרים, איורים ותרגילים עם פתרונות מלאים. '
             'תוצאות מ-2026 מוצגות עם שם המכריז, התאריך, מה נבדק ב-Lean ומה עדיין לא נבדק באופן עצמאי.', '',
             'מקרא: ערכים בלי סימון נמצאים בוויקי הזה; ↗ – ערך קיים בוויקיפדיה העברית.', '']
    rows = _tsv('complexity.tsv')
    for key, name in COMPLEXITY_PARTS.items():
        lines += ['## ' + name, '']
        for part, num, title, lesson, arts in rows:
            if part != key:
                continue
            kind = 'רקע' if num.startswith('ר') else 'יחידה'
            lines += [f'### {kind} {num}: {title}', '']
            if os.path.exists(os.path.join(ROOT, 'course', lesson)):
                lines.append(f'**[שיעור {num}: {title}](course/{urllib.parse.quote(lesson)})**')
            else:
                lines.append(f'שיעור {num}: {title} (בכתיבה)')
            lines.append('')
            items = []
            for a in arts.split('|'):
                a = a.strip()
                if not a:
                    continue
                if a.startswith('he:'):
                    t = a[3:]
                    items.append(f'[{t}](https://he.wikipedia.org/wiki/{urllib.parse.quote(t.replace(" ", "_"))}) ↗')
                elif a in local:
                    items.append(f'[{a}](pages/{urllib.parse.quote(a)}.md)')
                else:
                    items.append(f'{a} ⏳')
            if items:
                lines += ['ערכים: ' + ' · '.join(items), '']
    lines += ['---', '<sub>החומר מופץ ברישיון [CC BY 4.0](LICENSE-CONTENT.md): מותר להעתיק ולשנות, בתנאי שמציינים את המקור (WIKI — gershonavi).</sub>', '']
    open(os.path.join(ROOT, 'COMPLEXITY.md'), 'w', encoding='utf-8').write('\n'.join(lines))


def write_bioinf(local):
    path = os.path.join(ROOT, 'course', 'bioinf.tsv')
    if not os.path.exists(path):
        return
    years = {'שנה א – יסודות': (1, 6), 'שנה ב – ניתוח רצפים': (7, 14),
             'שנה ג – אומיקס, מבנה ורשתות': (15, 23), 'שנה ד – למידה, אוכלוסיות ואתיקה': (24, 30),
             'קורסי בחירה מתקדמים': (31, 41), 'סמינר מסכם': (42, 42)}
    lines = ['# קורס אקדמי: ביואינפורמטיקה', '',
             'תוכנית לימודים בהיקף של תואר ראשון בביואינפורמטיקה, בעברית, בנויה לפי הסדר שבו הידע נבנה: כל יחידה נשענת על היחידות שלפניה.',
             'הקורס עומד בפני עצמו: הידע הנדרש הוא ביולוגיה ומתמטיקה של תיכון. כל רקע ביולוגי, סטטיסטי ואלגוריתמי נבנה בתוך הקורס, ביחידות 2–6.',
             'המטרה: בסוף הקורס אפשר לקרוא מאמר מחקר בביואינפורמטיקה, להבין את הצינור החישובי שמאחוריו ולשחזר אותו.',
             'היקף הנושאים נבדק מול מסגרת הכשירויות של ISCB ומול תוכניות הלימוד ב-MIT, UCSD, מישיגן, הונג קונג, הטכניון, תל אביב ובר-אילן.',
             'בכל יחידה יש שיעור עם הסבר, דוגמאות פתורות שלב אחר שלב ותרגילים עם פתרונות, ואחריו רשימת ערכים להעמקה.',
             'לכל דוגמה פתורה ולכל תרגיל מצורף איור (האיורים נוצרים על ידי `course/school_figures.py`).', '',
             'הקורס מפנה לערכים ב[ויקי המדעים](TERMS.md) שלנו ולמגמת [הביוטכנולוגיה](BIOTECH.md) לבית הספר.', '',
             'מקרא: ערכים בלי סימון נמצאים בוויקי הזה; ↗ – ערך קיים בוויקיפדיה העברית.', '']
    rows = []
    for row in open(path, encoding='utf-8').read().splitlines():
        if not row.strip() or row.startswith('#'):
            continue
        num, title, lesson, arts = row.split('\t')
        rows.append((int(num), title, lesson, arts))
    for year, (lo, hi) in years.items():
        lines += ['## ' + year, '']
        for num, title, lesson, arts in rows:
            if not lo <= num <= hi:
                continue
            lp = os.path.join(ROOT, 'course', lesson)
            lines.append('### יחידה %d: %s' % (num, title))
            lines.append('')
            if os.path.exists(lp):
                lines.append(f'**[שיעור {num}: {title}](course/{urllib.parse.quote(lesson)})**')
            else:
                lines.append(f'שיעור {num}: {title} (בכתיבה)')
            lines.append('')
            items = []
            for a in arts.split('|'):
                a = a.strip()
                if not a:
                    continue
                if a.startswith('he:'):
                    t = a[3:]
                    items.append(f'[{t}](https://he.wikipedia.org/wiki/{urllib.parse.quote(t.replace(" ", "_"))}) \u2197')
                elif a in local:
                    items.append(f'[{a}](pages/{urllib.parse.quote(a)}.md)')
                else:
                    items.append(f'{a} \u23f3')
            lines.append('ערכים: ' + ' · '.join(items))
            lines.append('')
    open(os.path.join(ROOT, 'BIOINF.md'), 'w', encoding='utf-8').write('\n'.join(lines))


def write_course(local):
    path = os.path.join(ROOT, 'course', 'units.tsv')
    if not os.path.exists(path):
        return
    lines = ['# קורס: תורת המספרים בעברית', '',
             'הקורס בנוי לפי הסדר שבו הידע נבנה: כל יחידה נשענת על היחידות שלפניה.',
             'הקורס עומד בפני עצמו: הידע הנדרש הוא מתמטיקה של תיכון בלבד. כל כלי מתמטי שאינו נלמד בתיכון (סימוני סכום, טורים, מספרים מרוכבים, אינטגרלים, פונקציות מרוכבות, התמרת פורייה ועוד) מוסבר ב**שיעור כלים** (כ1, כ2, ...) שמופיע בדיוק לפני השיעור הראשון שמשתמש בו.',
             'המטרה: בסוף הקורס אפשר לקרוא מאמר מחקר בתורת המספרים, כמו המאמר של רוג\'רס וטאו על הקבוע של דה ברויין–ניומן.',
             'בכל יחידה יש שיעור עם הסבר, דוגמאות פתורות שלב אחר שלב ותרגילים עם פתרונות, ואחריו רשימת ערכים להעמקה.',
             'לכל דוגמה פתורה ולכל תרגיל מצורף איור שעוזר לראות את הבעיה (האיורים נוצרים על ידי הסקריפט `course/figures.py`).', '',
             'רוצים קודם לחזק את שיטות ההוכחה? ראו את הקורס המשלים [שיטות הוכחה בתורת המספרים](PROOFS.md).', '',
             'מקרא: ערכים בלי סימון נמצאים בוויקי הזה; ↗ – ערך קיים בוויקיפדיה העברית; ⏳ – ערך שעדיין בתור התרגום.', '']
    assigned = set()
    for row in open(path, encoding='utf-8').read().splitlines():
        if not row.strip() or row.startswith('#'):
            continue
        num, title, lesson, arts = row.split('\t')
        lp = os.path.join(ROOT, 'course', lesson)
        head = f'## יחידה {num}: {title}'
        lines.append(head)
        lines.append('')
        if os.path.exists(lp):
            lines.append(f'**[שיעור {num}: {title}](course/{urllib.parse.quote(lesson)})**')
        else:
            lines.append(f'שיעור {num}: {title} (בכתיבה)')
        lines.append('')
        items = []
        for a in arts.split('|'):
            a = a.strip()
            if not a:
                continue
            if a.startswith('he:'):
                t = a[3:]
                items.append(f'[{t}](https://he.wikipedia.org/wiki/{urllib.parse.quote(t.replace(" ", "_"))}) ↗')
            elif a.startswith('en:'):
                t = a[3:]
                items.append(f'{t} ⏳')
            else:
                assigned.add(a)
                if a in local:
                    items.append(f'[{a}](pages/{urllib.parse.quote(a)}.md)')
                else:
                    items.append(f'{a} ⏳')
        lines.append('ערכים: ' + ' · '.join(items))
        lines.append('')
    missing = sorted(x for x in (local - assigned) if not is_science(x))
    if missing:
        lines += ['## ערכים נוספים', '', 'ערכים בוויקי שעוד לא שובצו ביחידה:', ''] + [f'* [{t}](pages/{urllib.parse.quote(t)}.md)' for t in missing] + ['']
        print('unassigned:', ', '.join(missing))
    open(os.path.join(ROOT, 'COURSE.md'), 'w', encoding='utf-8').write('\n'.join(lines))


def write_proofs():
    path = os.path.join(ROOT, 'course', 'proofs.tsv')
    if not os.path.exists(path):
        return
    lines = ['# קורס: שיטות הוכחה בתורת המספרים', '',
             'קורס קצר שמלמד את שיטות ההוכחה העיקריות בתורת המספרים, כל אחת בשיעור משלה.',
             'בכל שיעור יש הסבר של העיקרון, דוגמאות פשוטות ופתורות שלב אחר שלב, ותרגילים עם פתרונות. לכל דוגמה ולכל תרגיל מצורף איור.',
             'הקורס מתאים כהכנה ל[קורס הראשי](COURSE.md) או במקביל אליו; השיעורים מפנים לשיעורים המתאימים שם.', '',
             '| שיעור | השיטה | הרעיון בקצרה |', '|---|---|---|']
    for row in open(path, encoding='utf-8').read().splitlines():
        if not row.strip() or row.startswith('#'):
            continue
        num, title, lesson, idea = row.split('\t')
        lines.append(f'| {num} | [{title}](course/{urllib.parse.quote(lesson)}) | {idea} |')
    lines += ['', '**סדר מומלץ:** P1–P4 הן שיטות לוגיות כלליות; P5–P8 הן שיטות שמשמשות בעיקר בתורת המספרים; P9–P12 משלבות כמה שיטות יחד.',
              '', '---', '<sub>החומר מופץ ברישיון [CC BY 4.0](LICENSE-CONTENT.md): מותר להעתיק ולשנות, בתנאי שמציינים את המקור (WIKI — gershonavi).</sub>', '']
    open(os.path.join(ROOT, 'PROOFS.md'), 'w', encoding='utf-8').write('\n'.join(lines))


def main():
    os.makedirs(OUT, exist_ok=True)
    files = sorted(f for f in os.listdir(SRC) if f.endswith('.wiki'))
    sources = {}
    sp = os.path.join(ROOT, 'sources.tsv')
    if os.path.exists(sp):
        for line in open(sp, encoding='utf-8').read().splitlines()[1:]:
            he, en = (line.split('\t') + [''])[:2]
            sources[he] = en.strip()
    local = {f[:-5] for f in files}
    back = lesson_backlinks()
    failed = []
    for f in files:
        title = f[:-5]
        text = open(os.path.join(SRC, f), encoding='utf-8').read()
        pre, cats = preprocess(text)
        r = subprocess.run(['pandoc', '-f', 'mediawiki', '-t', 'gfm', '--wrap=none'],
                           input=pre, capture_output=True, text=True)
        if r.returncode != 0:
            failed.append((title, r.stderr[:200])); continue
        md = fix_math(fix_links(r.stdout.replace('<references/>', ''), local))
        head = f'# {title}\n\n'
        foot = ''
        if back.get(title):
            foot += '\n\n---\n**בקורס:** ' + ' · '.join(f'[{l}](../{ls})' for l, ls in back[title]) + '\n'
        if cats:
            foot += '\n\n---\nקטגוריות: ' + ' · '.join(
                f'[{c}](../categories/{urllib.parse.quote(c)}.md)' if not BIO.match(c) else c for c in cats) + '\n'
        en = sources.get(title)
        lang, lname, lsrc = 'en', 'האנגלית', 'הערך האנגלי'
        if en and en.startswith('ruorig:'):
            ren = en[7:]
            q = urllib.parse.quote(ren.replace(' ', '_'))
            foot += ('\n\n---\n<sub>ערך מקורי של המאגר בנושא הערך [' + ren + '](https://ru.wikipedia.org/wiki/' + q + ') בוויקיפדיה הרוסית. '
                     'הטקסט נכתב באופן עצמאי מספרות מקצועית, ואינו תרגום של הערך הרוסי. '
                     'התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, '
                     'בתנאי שמציינים את המקור — WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). '
                     f'[קוד הוויקי של הדף](../wiki/{urllib.parse.quote(f)})</sub>\n')
            open(os.path.join(OUT, title + '.md'), 'w', encoding='utf-8').write(head + md + foot)
            continue
        if en and en.startswith('orig:'):
            foot += ('\n\n---\n<sub>ערך מקורי של המאגר. הטקסט נכתב באופן עצמאי מספרות מקצועית. '
                     'התוכן מופץ ברישיון [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/): מותר להעתיק ולשנות, '
                     'בתנאי שמציינים את המקור — WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). '
                     f'[קוד הוויקי של הדף](../wiki/{urllib.parse.quote(f)})</sub>\n')
            open(os.path.join(OUT, title + '.md'), 'w', encoding='utf-8').write(head + md + foot)
            continue
        if en and en.startswith('ru:'):
            en = en[3:]
            lang, lname, lsrc = 'ru', 'הרוסית', 'הערך הרוסי'
        src = (f'מבוסס על הערך [{en}](https://{lang}.wikipedia.org/wiki/{urllib.parse.quote(en.replace(" ", "_"))}) '
               f'בוויקיפדיה {lname} ([היסטוריית העריכות ומחברים](https://{lang}.wikipedia.org/w/index.php?title={urllib.parse.quote(en.replace(" ", "_"))}&action=history)). ') if en else ''
        foot += ('\n\n---\n<sub>' + src + 'התוכן מופץ ברישיון [CC BY-SA 4.0]'
                 '(https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — ' + lsrc + ' ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). '
                 f'[קוד הוויקי של הדף](../wiki/{urllib.parse.quote(f)})</sub>\n')
        open(os.path.join(OUT, title + '.md'), 'w', encoding='utf-8').write(head + md + foot)
    write_index(files, sources)
    write_categories(files, sources, back)
    write_course(local)
    write_bioinf(local)
    write_quantum(local)
    write_complexity(local)
    write_proofs()
    write_school()
    write_terms()
    print(f'built {len(files) - len(failed)} / {len(files)}')
    for t, e in failed:
        print('FAILED', t, e)


if __name__ == '__main__':
    main()
