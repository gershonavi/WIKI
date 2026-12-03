# Bioinformatics degree, unit 4: tooling
from matplotlib.patches import FancyBboxPatch as _Bx_i4, FancyArrowPatch as _Ar_i4, Rectangle as _R_i4


def _bx_i4(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_i4((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


def _ar_i4(ax, p, q, c=GR, lw=1.3, ls='-'):
    ax.add_patch(_Ar_i4(p, q, arrowstyle='-|>', mutation_scale=10, color=c, lw=lw,
                        linestyle=ls, shrinkA=3, shrinkB=3))


@fig('I04-a')
def _():
    ax = canvas(6.6, 2.4)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.0); ax.set_aspect('auto')
    steps = ['cat reads.fq', 'grep', 'sort', 'uniq -c', 'head']
    for i, s in enumerate(steps):
        _bx_i4(ax, 1.1 + i * 2.2, 2.1, 1.9, 0.75, s, GIVEN, 8)
        if i:
            _ar_i4(ax, (0.1 + i * 2.2, 2.1), (0.2 + i * 2.2, 2.1), GOAL, 1.5)
    ax.text(5.5, 1.1, 'כל כלי עושה דבר אחד, והצינור מחבר ביניהם', ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.55, 'הזרם עובר בזיכרון — אין קבצי ביניים, ואפשר לעבד קובץ גדול מהזיכרון',
            ha='center', fontsize=8, color=GOAL)


@fig('I04-b')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    s = 'TTGACAATGCCTATAATGCG'
    for i, ch in enumerate(s):
        c = KEY if 2 <= i <= 7 else INK
        ax.text(0.8 + i * 0.47, 2.7, ch, ha='center', fontsize=10.5, family='monospace', color=c)
    ax.add_patch(_R_i4((0.8 + 2 * 0.47 - 0.24, 2.45), 6 * 0.47, 0.5, fc=KEY, alpha=0.18, ec=KEY, lw=1.1))
    ax.text(5.5, 2.1, 'התבנית שמתאימה כאן', ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 1.6, 'GA[ACGT]T[AT]T', ha='center', fontsize=11,
            family='monospace', color=GOAL)
    ax.text(5.5, 1.05, 'ביטוי רגולרי מתאר מוטיב עם מקומות גמישים', ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.6, 'זהירות: הוא מוצא גם התאמות חופפות רק אם מבקשים זאת במפורש',
            ha='center', fontsize=8, color=GOAL)
    ax.text(5.5, 0.15, 'ולעולם אינו מחפש את הגדיל המשלים מעצמו', ha='center', fontsize=8, color=GOAL)


@fig('I04-c')
def _():
    ax = canvas(6.2, 2.8)
    ax.set_xlim(0, 10); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    _bx_i4(ax, 5.0, 3.4, 4.4, 0.72, 'SeqRecord', GIVEN)
    for lab, c, x in [('Seq\nהרצף', AUX, 1.8), ('id / description\nמזהה ותיאור', KEY, 5.0),
                      ('features\nאנוטציה', GOAL, 8.2)]:
        _bx_i4(ax, x, 1.9, 2.8, 1.0, lab, c, 8)
        _ar_i4(ax, (5.0, 3.02), (x, 2.42))
    ax.text(5.0, 0.8, 'SeqIO.parse מחזיר איטרטור של SeqRecord — רשומה אחת בזיכרון בכל רגע',
            ha='center', fontsize=8, color=INK)
    ax.text(5.0, 0.3, 'ולכן אפשר לעבד קובץ של מיליוני רשומות', ha='center', fontsize=8, color=GOAL)


@fig('I04-e1')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.6))
    ax.axis('off')
    lines = ['$ wc -l reads.fastq', '4000000', '',
             '$ awk \'NR%4==2\' reads.fastq | head -3', 'ACGTACGTAAGC', 'TTGACCATGGCA', 'GGCATTACGCAT']
    for i, ln in enumerate(lines):
        c = GIVEN if ln.startswith('$') else INK
        ax.text(0.02, 0.92 - i * 0.125, ln, fontsize=9, family='monospace', color=c, va='center')
    ax.text(0.5, -0.08, 'מספר הקריאות = מספר השורות חלקי 4', ha='center', fontsize=8.5, color=GOAL)
    ax.set_xlim(0, 1); ax.set_ylim(-0.15, 1.0)


@fig('I04-e2')
def _():
    f, ax = plt.subplots(figsize=(5.2, 2.7))
    n = np.array([1e4, 1e5, 1e6, 1e7])
    loop = n / 2e5
    vec = n / 2e7
    ax.loglog(n, loop, 'o-', color=GOAL, lw=2, label='לולאת פייתון')
    ax.loglog(n, vec, 's-', color=AUX, lw=2, label='NumPy מווקטר')
    ax.set_xlabel('מספר הבסיסים', fontsize=9); ax.set_ylabel('שניות', fontsize=9)
    ax.legend(fontsize=8); ax.grid(alpha=0.25, which='both'); ax.tick_params(labelsize=8)


@fig('I04-y1')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.8); ax.set_aspect('auto')
    _bx_i4(ax, 1.5, 3.0, 2.2, 0.72, 'דגימה 1', GIVEN, 8)
    _bx_i4(ax, 1.5, 1.9, 2.2, 0.72, 'דגימה 2', GIVEN, 8)
    _bx_i4(ax, 1.5, 0.8, 2.2, 0.72, 'דגימה 3', GIVEN, 8)
    for y in (3.0, 1.9, 0.8):
        _bx_i4(ax, 4.6, y, 2.4, 0.72, 'מיפוי', AUX, 8)
        _ar_i4(ax, (2.7, y), (3.3, y))
        _ar_i4(ax, (5.9, y), (6.6, y))
        _bx_i4(ax, 7.7, y, 1.8, 0.72, 'ספירה', KEY, 8)
    _bx_i4(ax, 10.0, 1.9, 1.6, 2.6, 'מיזוג\nוניתוח', GOAL, 8)
    for y in (3.0, 1.9, 0.8):
        _ar_i4(ax, (8.7, y), (9.2, y))
    ax.text(5.5, 0.1, 'שלושת הענפים בלתי תלויים ולכן רצים במקביל', ha='center', fontsize=8, color=INK)


@fig('I04-y2')
def _():
    ax = canvas(6.2, 2.6)
    ax.set_xlim(0, 10); ax.set_ylim(0, 3.4); ax.set_aspect('auto')
    _bx_i4(ax, 2.4, 2.5, 4.0, 0.9, 'אותו קוד\nאותם נתונים', GIVEN, 8.5)
    _bx_i4(ax, 7.6, 2.9, 4.0, 0.7, 'BWA 0.7.17 → תוצאה א', AUX, 8)
    _bx_i4(ax, 7.6, 2.0, 4.0, 0.7, 'BWA 0.7.12 → תוצאה ב', GOAL, 8)
    _ar_i4(ax, (4.5, 2.6), (5.5, 2.9)); _ar_i4(ax, (4.5, 2.4), (5.5, 2.1))
    ax.text(5.0, 1.1, 'גרסה אינה פרט טכני — היא חלק מהשיטה', ha='center', fontsize=8.5, color=INK)
    ax.text(5.0, 0.55, 'לכן: מכולה או סביבה נעוצה, ודיווח הגרסאות בפרסום',
            ha='center', fontsize=8, color=GOAL)


@fig('I04-y3')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    ax.axis('off')
    rows = [('גודל הקלט קטן, פעם אחת', 'סקריפט פשוט', AUX),
            ('אותו ניתוח על עשרות דגימות', 'מנהל זרימה', GIVEN),
            ('עיבוד מיליוני רשומות', 'כלי מקומפל או ספרייה מהירה', KEY),
            ('חישוב מספרי כבד', 'ווקטוריזציה ב-NumPy', KEY),
            ('תוצאה שתפורסם', 'גרסאות נעוצות + בקרת גרסאות', GOAL)]
    for i, (sit, tool, c) in enumerate(rows):
        y = 0.86 - i * 0.19
        ax.text(0.02, y, sit, fontsize=8.5, color=INK, va='center')
        ax.text(0.52, y, '→', fontsize=9, color=GR, va='center')
        ax.text(0.58, y, tool, fontsize=8.5, color=c, va='center')
    ax.set_xlim(0, 1); ax.set_ylim(-0.08, 0.98)
    ax.text(0.5, 0.96, 'איזה כלי מתי', ha='center', fontsize=9.5, color=INK)
