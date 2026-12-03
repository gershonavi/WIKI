# Bioinformatics degree, unit 7: pairwise alignment
from matplotlib.patches import FancyBboxPatch as _Bx_i7, FancyArrowPatch as _Ar_i7, Rectangle as _R_i7


def _bx_i7(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_i7((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


def _ar_i7(ax, p, q, c=GR, lw=1.3, ls='-'):
    ax.add_patch(_Ar_i7(p, q, arrowstyle='-|>', mutation_scale=10, color=c, lw=lw,
                        linestyle=ls, shrinkA=2, shrinkB=2))


def _dp_table(ax, top, left, vals, path=(), x0=1.0, y0=0.0, cw=0.78, ch=0.56,
              hot=KEY, base=GIVEN, fs=8.5):
    """Draw a DP table. top/left include the '-' row/col labels; vals[r][c]."""
    nr, nc = len(vals), len(vals[0])
    for c, ch_ in enumerate(top):
        ax.text(x0 + c * cw, y0 + ch, ch_, ha='center', va='center', fontsize=fs + 1,
                family='monospace', color=base)
    for r, ch_ in enumerate(left):
        ax.text(x0 - cw, y0 - r * ch, ch_, ha='center', va='center', fontsize=fs + 1,
                family='monospace', color=base)
    for r in range(nr):
        for c in range(nc):
            x, y = x0 + c * cw, y0 - r * ch
            on = (r, c) in path
            ax.add_patch(_R_i7((x - cw / 2 + 0.03, y - ch / 2 + 0.03), cw - 0.06, ch - 0.06,
                               fc=(hot if on else base), alpha=(0.3 if on else 0.10),
                               ec=(hot if on else GR), lw=(1.2 if on else 0.7)))
            ax.text(x, y, str(vals[r][c]), ha='center', va='center', fontsize=fs, color=INK)
    return x0 + (nc - 1) * cw, y0 - (nr - 1) * ch


@fig('I07-a')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.8); ax.set_aspect('auto')
    ax.text(2.7, 3.5, 'יישור גלובלי', ha='center', fontsize=9, color=GIVEN)
    ax.text(8.3, 3.5, 'יישור מקומי', ha='center', fontsize=9, color=GOAL)
    ax.add_patch(_R_i7((0.5, 2.6), 4.4, 0.34, fc=GIVEN, alpha=0.3, ec=GIVEN, lw=1.1))
    ax.add_patch(_R_i7((0.5, 2.1), 4.4, 0.34, fc=GIVEN, alpha=0.3, ec=GIVEN, lw=1.1))
    ax.text(2.7, 1.6, 'כל האורך מיושר', ha='center', fontsize=8, color=INK)
    ax.add_patch(_R_i7((6.1, 2.6), 4.4, 0.34, fc=GR, alpha=0.18, ec=GR, lw=1.0))
    ax.add_patch(_R_i7((6.1, 2.1), 4.4, 0.34, fc=GR, alpha=0.18, ec=GR, lw=1.0))
    ax.add_patch(_R_i7((7.6, 2.6), 1.6, 0.34, fc=GOAL, alpha=0.45, ec=GOAL, lw=1.2))
    ax.add_patch(_R_i7((7.9, 2.1), 1.6, 0.34, fc=GOAL, alpha=0.45, ec=GOAL, lw=1.2))
    ax.text(8.3, 1.6, 'רק המתחם הדומה', ha='center', fontsize=8, color=INK)
    ax.text(5.5, 0.95, 'גלובלי: רצפים באורך דומה והומולוגיה לכל האורך', ha='center', fontsize=8, color=GIVEN)
    ax.text(5.5, 0.5, 'מקומי: מתחם שמור בתוך רצפים שונים — וזה המצב הרגיל בחלבונים',
            ha='center', fontsize=8, color=GOAL)


@fig('I07-b')
def _():
    ax = canvas(6.2, 3.0)
    ax.set_xlim(0, 7.2); ax.set_ylim(-3.2, 1.3); ax.set_aspect('auto')
    vals = [[0, -2, -4, -6], [-2, 1, -1, -3], [-4, -1, 2, 0], [-6, -3, 0, 1]]
    _dp_table(ax, '-GAT', '-GAC', vals, path=[(0, 0), (1, 1), (2, 2), (3, 3)], x0=1.6, y0=0.6)
    ax.text(5.6, -0.4, 'אלכסון = זיווג', fontsize=8, color=KEY)
    ax.text(5.6, -1.0, 'למטה = חסר ברצף העליון', fontsize=8, color=GR)
    ax.text(5.6, -1.6, 'הצידה = חסר ברצף הצדדי', fontsize=8, color=GR)
    ax.text(3.0, -2.6, 'כל תא: המקסימום משלוש האפשרויות', ha='center', fontsize=8.5, color=INK)
    ax.text(3.0, -3.05, 'התא הימני התחתון = ציון היישור הגלובלי', ha='center', fontsize=8.5, color=GOAL)


@fig('I07-c')
def _():
    ax = canvas(6.2, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.4); ax.set_aspect('auto')
    s1, s2 = 'GATTACA', 'GCATGCA'
    for i, (a, b) in enumerate(zip(s1, s2)):
        x = 2.4 + i * 0.75
        ax.text(x, 2.5, a, ha='center', fontsize=12, family='monospace', color=INK)
        ax.text(x, 1.6, b, ha='center', fontsize=12, family='monospace', color=INK)
        if a == b:
            ax.text(x, 2.05, '|', ha='center', va='center', fontsize=11, color=AUX)
            ax.add_patch(_R_i7((x - 0.3, 1.4), 0.6, 1.3, fc=AUX, alpha=0.12, ec='none'))
    ax.text(1.4, 2.5, 'A', ha='center', fontsize=9, color=GR)
    ax.text(1.4, 1.6, 'B', ha='center', fontsize=9, color=GR)
    ax.text(5.5, 0.85, 'ציון = סכום עמודות הזיווג פחות קנסות החסר', ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.35, 'עמודה היא השערה: אותו מקום באב הקדמון', ha='center', fontsize=8, color=GOAL)


@fig('I07-e1')
def _():
    ax = canvas(6.6, 3.4)
    ax.set_xlim(0, 8.0); ax.set_ylim(-3.6, 1.4); ax.set_aspect('auto')
    vals = [[0, -2, -4, -6, -8],
            [-2, 1, -1, -3, -5],
            [-4, -1, 2, 0, -2],
            [-6, -3, 0, 1, 1],
            [-8, -5, -2, -1, 2]]
    _dp_table(ax, '-GATC', '-GACC', vals, path=[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)],
              x0=1.7, y0=0.8)
    ax.text(6.4, -0.6, 'זיווג: +1', fontsize=8, color=AUX)
    ax.text(6.4, -1.15, 'אי-התאמה: −1', fontsize=8, color=GOAL)
    ax.text(6.4, -1.7, 'חסר: −2', fontsize=8, color=GR)
    ax.text(3.6, -2.9, 'מסלול השחזור עובר באלכסון לכל אורכו', ha='center', fontsize=8.5, color=KEY)
    ax.text(3.6, -3.35, 'ציון היישור הגלובלי: 2', ha='center', fontsize=8.5, color=GOAL)


@fig('I07-e2')
def _():
    ax = canvas(6.6, 3.4)
    ax.set_xlim(0, 8.0); ax.set_ylim(-3.6, 1.4); ax.set_aspect('auto')
    vals = [[0, 0, 0, 0, 0],
            [0, 1, 0, 0, 0],
            [0, 0, 2, 0, 0],
            [0, 0, 0, 3, 1],
            [0, 1, 0, 1, 2]]
    _dp_table(ax, '-GATC', '-GATG', vals, path=[(1, 1), (2, 2), (3, 3)], x0=1.7, y0=0.8)
    ax.text(6.4, -0.6, 'אין ערכים שליליים', fontsize=8, color=KEY)
    ax.text(6.4, -1.15, 'שחזור מהתא המרבי', fontsize=8, color=KEY)
    ax.text(6.4, -1.7, 'ועוצר באפס', fontsize=8, color=KEY)
    ax.text(3.6, -2.9, 'הציון המרבי בטבלה הוא 3, והוא מציין את המתחם הדומה',
            ha='center', fontsize=8.5, color=GOAL)
    ax.text(3.6, -3.35, 'מה שמחוץ לו אינו נקנס כלל', ha='center', fontsize=8.5, color=INK)


@fig('I07-y1')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    d = np.linspace(0, 12, 100)
    ax.plot(d, -d, color=GOAL, lw=2, label='קנס קווי: −1 לכל בסיס')
    ax.plot(d, -(4 + 0.5 * np.maximum(d - 1, 0)) * (d > 0), color=GIVEN, lw=2,
            label='קנס אפיני: −4 פתיחה, −0.5 הארכה')
    ax.set_xlabel('אורך החסר', fontsize=9); ax.set_ylabel('קנס', fontsize=9)
    ax.legend(fontsize=8); ax.grid(alpha=0.25); ax.tick_params(labelsize=8)
    ax.set_title('אירוע אחד ארוך סביר יותר מכמה קצרים', fontsize=9)


@fig('I07-y2')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    for y, lab, segs, c in ((2.6, 'קנס קווי', [(1.6, 1.0), (3.2, 0.8), (4.8, 1.0)], GOAL),
                            (1.4, 'קנס אפיני', [(1.6, 3.4)], GIVEN)):
        ax.text(0.9, y, lab, ha='right', fontsize=8.5, color=c)
        ax.add_patch(_R_i7((1.2, y - 0.17), 8.0, 0.34, fc=GR, alpha=0.12, ec=GR, lw=0.8))
        for x, w in segs:
            ax.add_patch(_R_i7((x, y - 0.17), w, 0.34, fc=c, alpha=0.45, ec=c, lw=1.1))
    ax.text(5.5, 0.75, 'קנס קווי מפזר כמה חסרים קצרים; קנס אפיני מעדיף אינדל אחד',
            ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.28, 'הביולוגיה תומכת באפיני — ולכן הוא ברירת המחדל בכל הכלים',
            ha='center', fontsize=8, color=GOAL)


@fig('I07-y3')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    ax.add_patch(_R_i7((0.6, 2.5), 9.8, 0.36, fc=GR, alpha=0.2, ec=GR, lw=1.0))
    ax.text(5.5, 3.1, 'גנום ייחוס', ha='center', fontsize=8.5, color=GR)
    ax.add_patch(_R_i7((4.4, 1.85), 1.6, 0.36, fc=GOAL, alpha=0.45, ec=GOAL, lw=1.2))
    ax.text(5.2, 1.45, 'קריאה', ha='center', fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.85, 'הקריאה קצרה מאוד מהייחוס — אין טעם לקנוס על הקצוות',
            ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.35, 'לכן מיפוי קריאות משתמש ביישור חצי-גלובלי', ha='center', fontsize=8, color=GOAL)
