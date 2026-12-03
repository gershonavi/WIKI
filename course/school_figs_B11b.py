# Biotechnology grade 11, lessons 5-8. Uses helpers from earlier biotech figure files
from matplotlib.patches import Circle as _C11b, Rectangle as _R11b, Ellipse as _E11b, FancyBboxPatch as _F11b, Wedge as _W11b, Arc as _A11b


def _gel(ax, lanes, x0=0, w=0.8, gap=0.35, top=4.0, bottom=0.3, labels=None, ladder=None):
    """lanes: list of lists of positions (y). ladder: list of (y, label)."""
    n = len(lanes)
    W = n * (w + gap) + gap
    ax.add_patch(_R11b((x0, bottom - 0.2), W, top - bottom + 0.5, fc='#eef3f8', ec=GR))
    for i, bands in enumerate(lanes):
        x = x0 + gap + i * (w + gap)
        ax.add_patch(_R11b((x, top), w, 0.15, fc='white', ec=GR, lw=0.8))
        for b in bands:
            y, a = (b if isinstance(b, tuple) else (b, 0.85))
            ax.add_patch(_R11b((x + 0.05, y), w - 0.1, 0.1, fc=GIVEN, alpha=a))
        if labels:
            ax.text(x + w / 2, top + 0.35, labels[i], ha='center', fontsize=8)
    if ladder:
        for y, s in ladder:
            ax.text(x0 - 0.1, y + 0.05, s, ha='right', va='center', fontsize=7, color=GR)
    ax.text(x0 + W + 0.1, top, '−', fontsize=12, color=INK, va='center'); ax.text(x0 + W + 0.1, bottom, '+', fontsize=12, color=GOAL, va='center')


def _plasmid(ax, cx, cy, r, feats, label='', lw=6):
    ax.add_patch(_C11b((cx, cy), r, fill=False, ec='#d0d7de', lw=lw))
    for a0, a1, c, s in feats:
        ax.add_patch(_W11b((cx, cy), r + 0.08, a0, a1, width=0.16, fc=c, alpha=0.8))
        am = math.radians((a0 + a1) / 2)
        ax.text(cx + (r + 0.42) * math.cos(am), cy + (r + 0.42) * math.sin(am), s, ha='center', va='center', fontsize=8, color=c)
    if label:
        ax.text(cx, cy, label, ha='center', va='center', fontsize=9)


# ---------- B11-05 restriction enzymes ----------
@fig('B11-05-a')
def _():
    ax = canvas(5.6, 2.6); _lim(ax, -0.6, 8.2, -2.0, 1.4)
    top, bot = 'GGAATTCC', 'CCTTAAGG'
    _seqrow(ax, top, 0, 0.6, dx=0.42); _seqrow(ax, bot, 0, 0.1, dx=0.42)
    ax.plot([1.47, 1.47, 2.73, 2.73], [0.9, 0.35, 0.35, -0.2], color=GOAL, lw=2)
    ax.text(1.5, 1.15, 'EcoRI: G^AATTC', fontsize=9, color=GOAL)
    _seqrow(ax, 'GG', 4.4, -0.8, dx=0.42); _seqrow(ax, 'CCTTAA', 4.4, -1.3, dx=0.42)
    _seqrow(ax, 'AATTCC', 6.0, -0.8, dx=0.42); _seqrow(ax, 'GG', 7.68, -1.3, dx=0.42)
    ax.annotate('', (4.2, -0.6), (3.5, 0.0), arrowprops=dict(arrowstyle='-|>', color=GR))
    ax.text(5.9, -1.85, 'קצוות "דביקים": AATT בולט מכל צד', ha='center', fontsize=8, color=AUX)


@fig('B11-05-b')
def _():
    ax = canvas(5.6, 1.6); _lim(ax, -0.4, 10.6, -0.9, 1.0)
    ax.plot([0, 10], [0, 0], color=INK, lw=4)
    for x, s, c in ((2.5, 'EcoRI', GOAL), (6.0, 'BamHI', GIVEN), (8.2, 'EcoRI', GOAL)):
        ax.plot([x, x], [-0.25, 0.25], color=c, lw=2); ax.text(x, 0.4, s, ha='center', fontsize=8, color=c)
    for x0, x1 in ((0, 2.5), (2.5, 6.0), (6.0, 8.2), (8.2, 10)):
        ax.text((x0 + x1) / 2, -0.45, f'{x1 - x0:g} kb', ha='center', fontsize=8)
    ax.text(5, -0.85, 'מפת הגבלה של קטע DNA באורך 10 kb', ha='center', fontsize=8, color=GR)


@fig('B11-05-e1')
def _():
    ax = canvas(5.4, 1.5); _lim(ax, -0.4, 10.6, -0.9, 0.9)
    ax.plot([0, 10], [0, 0], color=INK, lw=3)
    for k in range(1, 13):
        x = k * 10 / 12.2 + 0.25 * math.sin(k * 7)
        ax.plot([x, x], [-0.2, 0.2], color=GOAL, lw=1.6)
    ax.text(5, 0.45, '50,000 bp ÷ 4,096 ≈ 12 אתרים', ha='center', fontsize=9, color=GOAL); ax.text(5, -0.55, 'אתר של 6 bp: הסתברות 1/4⁶ בכל מקום', ha='center', fontsize=8)


@fig('B11-05-e2')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(5.6, 2.2))
    for a in (a1, a2):
        a.set_aspect('equal'); a.axis('off')
    a1.set_xlim(-0.4, 10.6); a1.set_ylim(-1.2, 1.2); a1.set_title('DNA ליניארי: 2 חיתוכים, 3 קטעים', fontsize=8)
    a1.plot([0, 10], [0, 0], color=INK, lw=3)
    for x in (3, 7):
        a1.plot([x, x], [-0.35, 0.35], color=GOAL, lw=2)
    for x0, x1 in ((0, 3), (3, 7), (7, 10)):
        a1.text((x0 + x1) / 2, -0.75, f'{x1 - x0}', ha='center', fontsize=9)
    a2.set_xlim(-1.8, 1.8); a2.set_ylim(-1.5, 1.5); a2.set_title('פלסמיד מעגלי: 2 חיתוכים, 2 קטעים', fontsize=8)
    a2.add_patch(_C11b((0, 0), 1.0, fill=False, ec=INK, lw=3))
    for ang in (90, 234):
        a = math.radians(ang); a2.plot([0.8 * math.cos(a), 1.2 * math.cos(a)], [0.8 * math.sin(a), 1.2 * math.sin(a)], color=GOAL, lw=2)


@fig('B11-05-y1')
def _():
    ax = canvas(4.4, 1.6); _lim(ax, -0.8, 3.4, -0.7, 1.2)
    _seqrow(ax, 'GGATCC', 0, 0.6, dx=0.42); _seqrow(ax, 'CCTAGG', 0, 0.1, dx=0.42)
    ax.text(-0.75, 0.6, "5'", fontsize=8); ax.text(2.4, 0.6, "3'", fontsize=8); ax.text(-0.75, 0.1, "3'", fontsize=8); ax.text(2.4, 0.1, "5'", fontsize=8)
    ax.text(1.05, -0.45, 'קוראים כל גדיל מ-5׳ ל-3׳: GGATCC בשניהם', ha='center', fontsize=8, color=AUX)


@fig('B11-05-y2')
def _():
    ax = canvas(3.4, 2.8); _lim(ax, -1.9, 1.9, -1.7, 1.7)
    ax.add_patch(_C11b((0, 0), 1.1, fill=False, ec=INK, lw=3))
    for kb, s in ((1.0, '1.0'), (4.0, '4.0')):
        a = math.radians(90 - 360 * kb / 5); ax.plot([0.9 * math.cos(a), 1.3 * math.cos(a)], [0.9 * math.sin(a), 1.3 * math.sin(a)], color=GOAL, lw=2.5)
        ax.text(1.55 * math.cos(a), 1.55 * math.sin(a), s, ha='center', va='center', fontsize=8, color=GOAL)
    ax.text(0, 0.15, '5 kb', ha='center', fontsize=10); ax.text(0, -0.3, '3 + 2 kb', ha='center', fontsize=9, color=AUX)
    a = math.radians(90); ax.plot([0.95 * math.cos(a), 1.25 * math.cos(a)], [0.95 * math.sin(a), 1.25 * math.sin(a)], color=GR, lw=1); ax.text(0, 1.45, '0', ha='center', fontsize=8, color=GR)


@fig('B11-05-y3')
def _():
    f, ax = plt.subplots(figsize=(4.2, 2.0))
    _hbars(ax, ['אתר של 8 bp', 'אתר של 6 bp', 'אתר של 4 bp'], [65536, 4096, 256], [PURP, GIVEN, AUX], unit=' bp', fmt='{:,}')
    ax.set_xscale('log'); ax.set_xlim(100, 4e5); ax.set_title('מרחק ממוצע בין אתרים: 4ⁿ', fontsize=9)


# ---------- B11-06 PCR ----------
@fig('B11-06-a')
def _():
    f, ax = plt.subplots(figsize=(5.0, 2.4))
    seg_ = [(0, 95), (0.5, 95), (0.6, 55), (1.0, 55), (1.1, 72), (1.8, 72), (1.9, 95), (2.4, 95), (2.5, 55), (2.9, 55), (3.0, 72), (3.7, 72)]
    ax.plot([p[0] for p in seg_], [p[1] for p in seg_], color=GOAL, lw=2)
    for x, y, s, c in ((0.25, 97, 'הפרדה\n95°C', GOAL), (0.8, 57, 'היצמדות\n~55°C', GIVEN), (1.45, 74, 'הארכה\n72°C', AUX)):
        ax.text(x, y, s, ha='center', va='bottom', fontsize=8, color=c)
    ax.text(2.9, 88, 'מחזור 2…', fontsize=8, color=GR)
    _axstyle(ax, 'זמן (דקות)', 'טמפרטורה (°C)'); ax.set_ylim(45, 110)


@fig('B11-06-b')
def _():
    ax = canvas(5.6, 2.0); _lim(ax, -0.3, 9.4, -0.9, 1.5)
    for c in range(4):
        n = 2 ** c; x0 = c * 2.4
        for k in range(n):
            y = 1.1 - k * (1.6 / max(n, 1)) * 0.9
            ax.plot([x0, x0 + 1.6], [y, y], color=GIVEN, lw=2); ax.plot([x0, x0 + 1.6], [y - 0.08, y - 0.08], color=GOAL if c and k >= n // 2 else GIVEN, lw=2)
        ax.text(x0 + 0.8, -0.65, f'{n} עותקים' if c else 'עותק 1', ha='center', fontsize=8)
        if c < 3:
            ax.annotate('', (x0 + 2.2, 0.4), (x0 + 1.75, 0.4), arrowprops=dict(arrowstyle='-|>', color=GR))


@fig('B11-06-e1')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.4))
    c = np.arange(0, 31); ax.semilogy(c, 2.0 ** c, color=GIVEN, lw=2)
    ax.scatter([30], [2 ** 30], color=GOAL, zorder=5); ax.annotate('≈ 1.07·10⁹', (30, 2 ** 30), xytext=(-70, 0), textcoords='offset points', fontsize=9, color=GOAL)
    _axstyle(ax, 'מחזורים', 'עותקים')


@fig('B11-06-e2')
def _():
    ax = canvas(5.6, 1.6); _lim(ax, -0.4, 9.0, -0.9, 1.0)
    p = 'ATGCGTACCTGAGCTTAGCA'
    _seqrow(ax, p, 0, 0.4, dx=0.36, size=7)
    ax.text(3.4, -0.4, 'A+T = 10 → 2·10 = 20 ;  G+C = 10 → 4·10 = 40 ;  Tm ≈ 60°C', ha='center', fontsize=8, color=GOAL)


@fig('B11-06-y1')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.4))
    c = np.linspace(0, 40, 400)
    for ct, col, s in ((20, GIVEN, "דגימה א' (Ct = 20)"), (23, GOAL, "דגימה ב' (Ct = 23)")):
        ax.plot(c, 1 / (1 + np.exp(-(c - ct - 3) * 0.7)), color=col, lw=2, label=s)
    ax.axhline(0.08, color=GR, ls='--', lw=1); ax.text(1, 0.11, 'סף', fontsize=8, color=GR)
    _axstyle(ax, 'מחזור', 'אות פלואורסצנטי'); ax.legend(fontsize=8, frameon=False, loc='upper left')


@fig('B11-06-y2')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.4))
    T = np.linspace(20, 100, 300)
    ax.plot(T, np.exp(-((T - 37) / 8) ** 2) * (T < 50), color=GR, lw=2, label='פולימראז של E. coli')
    ax.plot(T, np.exp(-((T - 75) / 10) ** 2), color=AUX, lw=2, label='Taq')
    ax.axvspan(94, 96, color=GOAL, alpha=0.15); ax.text(95, 1.03, '95°C', ha='center', fontsize=8, color=GOAL)
    _axstyle(ax, 'טמפרטורה (°C)', 'פעילות'); ax.legend(fontsize=8, frameon=False, loc='upper left'); ax.set_ylim(0, 1.15)


@fig('B11-06-y3')
def _():
    ax = canvas(5.6, 1.9); _lim(ax, -0.4, 10.4, -1.2, 1.2)
    ax.plot([0, 10], [0.3, 0.3], color=INK, lw=2); ax.plot([0, 10], [-0.3, -0.3], color=INK, lw=2)
    ax.text(-0.35, 0.3, "5'", fontsize=8); ax.text(10.1, 0.3, "3'", fontsize=8); ax.text(-0.35, -0.3, "3'", fontsize=8); ax.text(10.1, -0.3, "5'", fontsize=8)
    ax.add_patch(_R11b((3, -0.3), 4, 0.6, fc=KEY, alpha=0.15)); ax.text(5, 0.0, 'המטרה', ha='center', va='center', fontsize=8, color=KEY)
    ax.annotate('', (4.6, -0.65), (3.0, -0.65), arrowprops=dict(arrowstyle='-|>', color=AUX, lw=2.5)); ax.text(3.8, -1.0, 'פריימר קדמי', ha='center', fontsize=8, color=AUX)
    ax.annotate('', (5.4, 0.65), (7.0, 0.65), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=2.5)); ax.text(6.2, 0.95, 'פריימר אחורי', ha='center', fontsize=8, color=GOAL)


# ---------- B11-07 gel electrophoresis ----------
LAD = [(10000, 3.0), (5000, 2.6), (3000, 2.2), (2000, 1.9), (1000, 1.3), (500, 0.8)]


@fig('B11-07-a')
def _():
    ax = canvas(4.6, 3.2); _lim(ax, -1.2, 5.2, 0.0, 4.6)
    lad = [(y, f'{s:,}') for s, y in LAD]
    _gel(ax, [[y for _, y in LAD], [2.2, 1.3], [1.6], [2.6, 0.8]], x0=0, labels=['סמן', '1', '2', '3'], ladder=lad)
    ax.annotate('', (4.9, 0.6), (4.9, 3.6), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=1.5)); ax.text(5.05, 2.1, 'כיוון\nהתנועה', fontsize=7, color=GOAL)


@fig('B11-07-b')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.6))
    d = [1.0, 2.0, 3.4, 4.4, 5.4]; s = [10000, 5000, 2000, 1000, 500]
    ax.semilogy(d, s, 'o-', color=GIVEN, lw=1.6)
    _axstyle(ax, 'מרחק מהבאר (ס"מ)', 'גודל (bp), ציר לוגריתמי')


@fig('B11-07-e1')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.6))
    d = [1.0, 2.0, 3.4, 4.4, 5.4]; s = [10000, 5000, 2000, 1000, 500]
    ax.semilogy(d, s, 'o-', color=GIVEN, lw=1.6)
    ax.plot([3.9, 3.9], [300, 1414], color=GOAL, ls='--', lw=1.2); ax.plot([0.8, 3.9], [1414, 1414], color=GOAL, ls='--', lw=1.2); ax.scatter([3.9], [1414], color=GOAL, zorder=5)
    ax.text(1.0, 1600, '≈ 1,400 bp', fontsize=9, color=GOAL)
    _axstyle(ax, 'מרחק מהבאר (ס"מ)', 'גודל (bp)'); ax.set_ylim(300, 15000)


@fig('B11-07-e2')
def _():
    ax = canvas(4.0, 3.0); _lim(ax, -1.2, 4.6, 0.0, 4.6)
    lad = [(y, f'{s:,}') for s, y in LAD]
    _gel(ax, [[y for _, y in LAD], [2.55], [2.2, 1.9]], x0=0, labels=['סמן', 'EcoRI', 'EcoRI+BamHI'], ladder=lad)


@fig('B11-07-y1')
def _():
    ax = canvas(5.0, 1.8); _lim(ax, -0.4, 8.6, -0.8, 1.3)
    ax.add_patch(_R11b((0, 0), 8, 0.6, fc='#eef3f8', ec=GR)); ax.text(-0.25, 0.3, '−', fontsize=14); ax.text(8.1, 0.3, '+', fontsize=14, color=GOAL)
    for x in (1.5, 2.6, 3.7):
        ax.text(x, 0.3, 'PO₄⁻', ha='center', va='center', fontsize=8, color=KEY)
    ax.annotate('', (7.2, 0.3), (4.5, 0.3), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=2))
    ax.text(4.0, -0.5, 'שלד הפוספט טעון שלילית: ה-DNA נמשך לקוטב החיובי', ha='center', fontsize=8)


@fig('B11-07-y2')
def _():
    ax = canvas(4.2, 3.0); _lim(ax, -0.6, 5.6, 0.0, 4.6)
    _gel(ax, [[3.0, 1.6], [2.4, 1.6], [3.3, 2.4], [2.0, 1.1]], x0=0, labels=['אם', 'ילד', 'א׳', 'ב׳'])


@fig('B11-07-y3')
def _():
    ax = canvas(3.4, 3.0); _lim(ax, -0.4, 4.4, 0.0, 4.6)
    _gel(ax, [[3.3], [2.1], [0.9]], x0=0, labels=['א', 'ב', 'ג'])


# ---------- B11-08 cloning ----------
@fig('B11-08-a')
def _():
    ax = canvas(5.8, 2.4); _lim(ax, -0.4, 10.2, -1.6, 1.6)
    _plasmid(ax, 0.9, 0.2, 0.7, [(60, 100, GOAL, 'ampR'), (200, 230, AUX, 'ori')])
    ax.plot([2.1, 3.1], [1.0, 1.0], color=KEY, lw=6); ax.text(2.6, 1.3, 'הגן', ha='center', fontsize=8, color=KEY)
    ax.annotate('', (4.0, 0.2), (2.0, 0.2), arrowprops=dict(arrowstyle='-|>', color=GR)); ax.text(3.0, -0.2, 'חיתוך + ליגאז', ha='center', fontsize=7)
    _plasmid(ax, 4.9, 0.2, 0.7, [(60, 100, GOAL, 'ampR'), (200, 230, AUX, 'ori'), (330, 20, KEY, 'הגן')])
    ax.annotate('', (7.0, 0.2), (6.0, 0.2), arrowprops=dict(arrowstyle='-|>', color=GR)); ax.text(6.5, -0.2, 'טרנספורמציה', ha='center', fontsize=7)
    ax.add_patch(_C11b((8.6, 0.2), 1.0, fc='#fff8e1', ec=GR)); ax.text(8.6, -1.05, 'אגר + אמפיצילין', ha='center', fontsize=7, va='top')
    for (x, y) in ((8.2, 0.5), (8.9, 0.6), (8.6, -0.2), (9.1, 0.0)):
        ax.add_patch(_C11b((x, y), 0.08, fc='white', ec=GR))


@fig('B11-08-b')
def _():
    ax = canvas(3.6, 3.0); _lim(ax, -2.0, 2.0, -1.8, 1.8)
    _plasmid(ax, 0, 0, 1.1, [(70, 120, GOAL, 'ampR'), (190, 220, AUX, 'ori'), (300, 345, PURP, 'lacZα'), (318, 326, KEY, '')], label='פלסמיד\n~3 kb')
    ax.text(0.62, -0.35, 'MCS', fontsize=8, color=KEY)


@fig('B11-08-e1')
def _():
    ax = canvas(5.4, 1.6); _lim(ax, -0.2, 9.8, -0.8, 1.1)
    for i, (s, c, w) in enumerate((('200 מושבות', GIVEN, 1.6), ('× 10 (זרעו 1/10)', KEY, 2.0), ('÷ 0.1 µg DNA', AUX, 1.8), ('= 2·10⁴ ל-µg', GOAL, 2.0))):
        x = [0, 2.1, 4.6, 6.9][i]; _bx(ax, x, 0, w, 0.8, c, s, size=8)


def _bwplate(ax, x, y, r, nw, nb, seed=1, lab_=''):
    ax.add_patch(_C11b((x, y), r, fc='#fff8e1', ec=GR, lw=1.2))
    rng = np.random.default_rng(seed); pts_ = []
    while len(pts_) < nw + nb:
        px, py = rng.uniform(-r, r, 2)
        if px * px + py * py < (0.88 * r) ** 2 and all((px - a) ** 2 + (py - b) ** 2 > (0.09 * r) ** 2 for a, b in pts_):
            pts_.append((px, py))
    for k, (px, py) in enumerate(pts_):
        ax.add_patch(_C11b((x + px, y + py), 0.045 * r, fc='white' if k < nw else '#1f4fbf', ec=GR, lw=0.6))
    if lab_:
        ax.text(x, y - r - 0.12, lab_, ha='center', va='top', fontsize=8)


@fig('B11-08-e2')
def _():
    ax = canvas(3.6, 2.8); _lim(ax, -1.6, 2.6, -1.6, 1.4)
    _bwplate(ax, 0, 0, 1.2, 12, 30, seed=3)
    ax.text(1.4, 0.4, 'לבנה: יש הכנסה', fontsize=8, color=AUX); ax.text(1.4, -0.2, 'כחולה: אין', fontsize=8, color=GIVEN)


@fig('B11-08-y1')
def _():
    ax = canvas(4.8, 2.2); _lim(ax, -1.4, 5.6, -1.6, 1.4)
    ax.add_patch(_C11b((0, 0), 1.1, fc='#fff8e1', ec=GR)); ax.text(0, -1.25, 'בלי אנטיביוטיקה', ha='center', fontsize=8, va='top')
    rng = np.random.default_rng(2)
    for _ in range(300):
        px, py = rng.uniform(-1, 1, 2)
        if px * px + py * py < 0.9:
            ax.add_patch(_C11b((px, py), 0.025, fc='#d4a72c', ec='none'))
    ax.add_patch(_C11b((3.4, 0), 1.1, fc='#fff8e1', ec=GR)); ax.text(3.4, -1.25, 'עם אמפיצילין', ha='center', fontsize=8, va='top')
    for (x, y) in ((3.1, 0.4), (3.7, 0.3), (3.4, -0.4)):
        ax.add_patch(_C11b((x, y), 0.07, fc='white', ec=GR))
    ax.text(3.4, 0.0, 'רק תאים עם הפלסמיד', ha='center', fontsize=7, color=AUX)


@fig('B11-08-y2')
def _():
    ax = canvas(3.6, 2.8); _lim(ax, -1.6, 2.6, -1.6, 1.4)
    _bwplate(ax, 0, 0, 1.2, 30, 10, seed=8)
    ax.text(1.4, 0.4, '150 לבנות', fontsize=8, color=AUX); ax.text(1.4, -0.1, '50 כחולות', fontsize=8, color=GIVEN); ax.text(1.4, -0.6, '75%', fontsize=10, color=GOAL)


@fig('B11-08-y3')
def _():
    ax = canvas(5.0, 1.9); _lim(ax, -0.4, 7.8, -1.3, 1.1)
    _seqrow(ax, 'AATT', 0.4, 0.2, dx=0.42); ax.text(0.95, 0.65, 'EcoRI (פלסמיד)', ha='center', fontsize=8, color=GOAL)
    _seqrow(ax, 'GATC', 4.4, 0.2, dx=0.42); ax.text(5.0, 0.65, 'BamHI (הגן)', ha='center', fontsize=8, color=GIVEN)
    ax.text(3.2, 0.2, '≠', fontsize=18, color=GOAL, ha='center', va='center')
    ax.text(3.2, -0.8, 'הקצוות הבולטים לא משלימים: אין קשירה', ha='center', fontsize=8)
