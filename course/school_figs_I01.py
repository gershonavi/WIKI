# Bioinformatics degree, unit 1: what bioinformatics is
from matplotlib.patches import FancyBboxPatch as _Bx_i1, FancyArrowPatch as _Ar_i1, Circle as _C_i1


def _box_i1(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_i1((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.06',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


def _arr_i1(ax, p, q, c=GR, lw=1.4, ls='-'):
    ax.add_patch(_Ar_i1(p, q, arrowstyle='-|>', mutation_scale=11, color=c, lw=lw,
                        linestyle=ls, shrinkA=3, shrinkB=3))


@fig('I01-a')
def _():
    ax = canvas(6.2, 2.6)
    ax.set_xlim(0, 10); ax.set_ylim(0, 4)
    ax.set_aspect('auto')
    _box_i1(ax, 1.4, 2, 2.3, 1.1, 'ביולוגיה\nשאלה ונתונים', GIVEN)
    _box_i1(ax, 4.3, 2, 2.3, 1.1, 'מדעי המחשב\nאלגוריתם', AUX)
    _box_i1(ax, 7.2, 2, 2.3, 1.1, 'סטטיסטיקה\nמובהקות', KEY)
    _arr_i1(ax, (2.6, 2), (3.1, 2)); _arr_i1(ax, (5.5, 2), (6.0, 2))
    _box_i1(ax, 4.3, 0.45, 6.0, 0.7, 'תשובה שאפשר לבדוק — עם מובהקות ועם שחזוריות', GOAL, 8)
    _arr_i1(ax, (7.2, 1.45), (5.2, 0.85), GR, 1.2, '--')
    _arr_i1(ax, (1.4, 1.45), (3.4, 0.85), GR, 1.2, '--')


@fig('I01-b')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.8))
    yr = np.array([2001, 2004, 2007, 2008, 2010, 2013, 2016, 2020, 2023])
    cost = np.array([1e8, 2e7, 1e7, 1e6, 3e4, 5e3, 1.2e3, 6e2, 2e2])
    ax.semilogy(yr, cost, 'o-', color=GIVEN, lw=2, label='עלות ריצוף גנום')
    moore = 1e8 * 0.5 ** ((yr - 2001) / 2)
    ax.semilogy(yr, moore, '--', color=GR, lw=1.5, label='קצב חוק מור')
    ax.set_xlabel('שנה', fontsize=9); ax.set_ylabel('דולר (סקאלה לוגריתמית)', fontsize=9)
    ax.legend(fontsize=8, loc='upper right'); ax.grid(alpha=0.25, which='both')
    ax.tick_params(labelsize=8)


@fig('I01-c')
def _():
    ax = canvas(6.4, 3.0)
    ax.set_xlim(0, 10); ax.set_ylim(0, 5.6); ax.set_aspect('auto')
    lv = [('גנום – DNA', 'איזה רצף יש', GIVEN, 4.7),
          ('טרנסקריפטום – RNA', 'מה משועתק ומתי', AUX, 3.5),
          ('פרוטאום – חלבונים', 'מה קיים בפועל', KEY, 2.3),
          ('מטבולום – מטבוליטים', 'מה התא עושה', GOAL, 1.1)]
    for name, q, c, y in lv:
        _box_i1(ax, 2.6, y, 4.4, 0.85, name, c)
        ax.text(5.3, y, '→  ' + q, ha='left', va='center', fontsize=8, color=INK)
    ax.text(2.6, 5.35, 'שכבות האומיקס', ha='center', fontsize=9, color=INK)
    for y in (4.7, 3.5, 2.3):
        _arr_i1(ax, (0.5, y - 0.1), (0.5, y - 1.1), GR, 1.1)


@fig('I01-e1')
def _():
    ax = canvas(6.0, 2.7)
    ax.set_xlim(0, 10); ax.set_ylim(0, 3.4); ax.set_aspect('auto')
    steps = ['קריאות\nFASTQ', 'בקרת\nאיכות', 'מיפוי\nBAM', 'וריאנטים\nVCF', 'סינון\nופירוש']
    cs = [GIVEN, GR, AUX, KEY, GOAL]
    for i, (s, c) in enumerate(zip(steps, cs)):
        _box_i1(ax, 1.0 + i * 2.0, 2.2, 1.7, 1.2, s, c, 8)
        if i:
            _arr_i1(ax, (0.1 + i * 2.0, 2.2), (0.3 + i * 2.0, 2.2))
    ax.text(5.0, 0.7, 'כל שלב = קובץ בפורמט מוגדר; כל שלב מתועד בגרסה', ha='center', fontsize=8, color=INK)


@fig('I01-e2')
def _():
    f, ax = plt.subplots(figsize=(5.2, 2.7))
    n = np.array([1, 10, 100, 1000, 10000])
    ax.loglog(n, n, 'o-', color=AUX, lw=2, label='O(n) – סריקה')
    ax.loglog(n, n * np.log2(np.maximum(n, 2)), 's-', color=GIVEN, lw=2, label='O(n log n) – מיון')
    ax.loglog(n, n.astype(float) ** 2, '^-', color=GOAL, lw=2, label='O(n²) – יישור זוגי')
    ax.set_xlabel('גודל הקלט', fontsize=9); ax.set_ylabel('פעולות', fontsize=9)
    ax.legend(fontsize=8); ax.grid(alpha=0.25, which='both'); ax.tick_params(labelsize=8)


@fig('I01-y1')
def _():
    ax = canvas(5.8, 2.6)
    ax.set_xlim(0, 10); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    _box_i1(ax, 2.2, 2.3, 3.6, 1.0, 'ביואינפורמטיקה\nכלים, מאגרים, צינורות', GIVEN, 8)
    _box_i1(ax, 7.2, 2.3, 3.6, 1.0, 'ביולוגיה חישובית\nמודלים ותאוריה', KEY, 8)
    ax.text(5.0, 0.8, 'התחומים חופפים: אותה שאלה, הדגש שונה', ha='center', fontsize=8, color=INK)
    _arr_i1(ax, (4.1, 2.3), (5.3, 2.3)); _arr_i1(ax, (5.3, 2.0), (4.1, 2.0))


@fig('I01-y2')
def _():
    f, ax = plt.subplots(figsize=(5.0, 2.7))
    k = np.arange(0, 9)
    import math as _m
    lam = 1.0
    p = np.array([lam ** int(i) * np.exp(-lam) / _m.factorial(int(i)) for i in k])
    ax.bar(k, p, color=GIVEN, alpha=0.75)
    ax.axvline(3.5, color=GOAL, lw=1.8, ls='--')
    ax.text(3.7, p.max() * 0.8, 'התוצאה שנמצאה', color=GOAL, fontsize=8)
    ax.set_xlabel('מספר תוצאות מקריות', fontsize=9); ax.set_ylabel('הסתברות', fontsize=9)
    ax.tick_params(labelsize=8); ax.grid(alpha=0.2, axis='y')


@fig('I01-y3')
def _():
    ax = canvas(6.2, 2.8)
    ax.set_xlim(0, 10); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    _box_i1(ax, 2.0, 2.6, 3.2, 0.9, 'נתונים גולמיים (SRA)', GIVEN, 8)
    _box_i1(ax, 2.0, 1.3, 3.2, 0.9, 'קוד בגיט + גרסאות', AUX, 8)
    _box_i1(ax, 7.4, 1.95, 3.6, 1.4, 'תוצאה שאחר\nיכול לשחזר', GOAL, 8.5)
    _arr_i1(ax, (3.7, 2.6), (5.5, 2.2)); _arr_i1(ax, (3.7, 1.3), (5.5, 1.7))
    ax.text(5.0, 0.35, 'חסר אחד מהשניים → אין שחזוריות', ha='center', fontsize=8, color=GOAL)
