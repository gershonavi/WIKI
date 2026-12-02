# Figures for the exercises, grade 9 (S09-xx-yN). Uses _box/_meet from school_figs_E09.py
from matplotlib.patches import Rectangle as _RX9


def _numline(ax, lo, hi, marks=()):
    ax.set_xlim(lo - 0.5, hi + 0.5); ax.set_ylim(-1, 1); ax.axis('off')
    ax.plot([lo, hi], [0, 0], color=GR, lw=1)
    for k in range(int(math.ceil(lo)), int(hi) + 1):
        ax.plot([k, k], [-0.08, 0.08], color=GR, lw=1); ax.text(k, -0.35, str(k), ha='center', fontsize=8, color='#57606a')


def _line_fig(fs=(4.6, 1.4)):
    f, ax = plt.subplots(figsize=fs)
    return ax


@fig('S09-01-y1')
def _():
    ax = canvas(3.4, 2.4)
    _box(ax, 0, 0, 2.0, 2.0, GIVEN, 0.12)
    _box(ax, 0.5, 0.5, 1.0, 1.0, 'white', 1.0)
    ax.add_patch(_RX9((0.5, 0.5), 1.0, 1.0, fill=False, ec=GOAL, lw=1.5, ls='--'))
    for (x, y, w, h) in [(0, 0, 0.5, 2.0), (1.5, 0, 0.5, 2.0), (0.5, 0, 1.0, 0.5), (0.5, 1.5, 1.0, 0.5)]:
        ax.add_patch(_RX9((x, y), w, h, fc=GOAL, alpha=0.18, ec='none'))
    lab(ax, P(1, -0.25), 'x + 5', size=10); lab(ax, P(1, 1), 'x − 5', c=GOAL, size=9)
    lab(ax, P(2.75, 1.0), '4 · 5x = 20x', c=GOAL, size=10)
    ax.set_xlim(-0.2, 3.6); ax.set_ylim(-0.5, 2.2)


@fig('S09-01-y2')
def _():
    ax = canvas(4.2, 2.0)
    _box(ax, 0, 0, 1.6, 1.6, GIVEN, 0.2, '49'); _box(ax, 1.0, 1.0, 0.6, 0.6, GOAL, 0.45, '4x²', size=8)
    ax.text(2.0, 0.8, '=', fontsize=16, va='center')
    _box(ax, 2.4, 0.3, 2.2, 1.0, GIVEN, 0.2, '(7 − 2x)(7 + 2x)', size=9)
    ax.set_xlim(-0.2, 4.8); ax.set_ylim(-0.2, 1.8)


@fig('S09-01-y3')
def _():
    ax = canvas(3.6, 2.4)
    n = 4
    for i in range(n + 1):
        for j in range(n + 1):
            extra = j == n
            ax.add_patch(_RX9((i, j), 1, 1, fc=GOAL if extra else GIVEN, alpha=0.45 if extra else 0.25, ec='white'))
    lab(ax, P(2.5, 2.0), '4 · 5', size=12); lab(ax, P(2.5, 4.5), '+5', c=GOAL, size=10)
    lab(ax, P(2.5, -0.4), '= 5²', size=11)
    ax.set_xlim(-0.3, 5.3); ax.set_ylim(-0.8, 5.3)


@fig('S09-01-y4')
def _():
    ax = canvas(2.8, 2.8)
    _box(ax, 0, 0, 2, 2, GIVEN, 0.25, 'x²'); _box(ax, 2, 0, 0.9, 2, AUX, 0.3, '3x', size=9); _box(ax, 0, 2, 2, 0.9, AUX, 0.3, '3x', size=9)
    _box(ax, 2, 2, 0.9, 0.9, GOAL, 0.45, '9', size=11)
    lab(ax, P(1, -0.25), 'x', size=10); lab(ax, P(2.45, -0.25), '3', size=10)
    ax.set_xlim(-0.2, 3.1); ax.set_ylim(-0.5, 3.1)


@fig('S09-01-y5')
def _():
    ax = canvas(2.8, 2.8)
    a, b = 2.0, 1.0
    _box(ax, 0, 0, a, a, GIVEN, 0.25, 'a²'); _box(ax, a, a, b, b, GIVEN, 0.25, 'b²', size=10)
    _box(ax, a, 0, b, a, GR, 0.2, 'ab', size=9); _box(ax, 0, a, a, b, GR, 0.2, 'ab', size=9)
    lab(ax, P(1.5, -0.3), '(a+b)² = 49', size=10); lab(ax, P(1.5, 3.3), 'a² + b² = 49 − 2·10', c=GOAL, size=10)
    ax.set_xlim(-0.2, 3.2); ax.set_ylim(-0.6, 3.5)


@fig('S09-02-y1')
def _():
    _meet(None, lambda x: 7 - 2 * (x + 3), lambda x: x - 8, -1, 6, (3, -5), '$7-2(x+3)$', '$x-8$', (-1, 6), (-10, 4), loc='upper right')


@fig('S09-02-y2')
def _():
    ax = axes((-3, 3), (-4, 10))
    curve(ax, lambda x: 2 * (x + 1), -3, 3, label='$2(x+1)$'); curve(ax, lambda x: 2 * x + 5, -3, 3, c=AUX, label='$2x+5$')
    ax.text(-2.6, 7.5, 'ישרים מקבילים: אין חיתוך', color=GOAL, fontsize=9)
    ax.legend(loc='lower right', fontsize=9, frameon=False)


@fig('S09-02-y3')
def _():
    ax = _line_fig()
    _numline(ax, 0, 10)
    ax.plot([5, 10.4], [0, 0], color=GOAL, lw=5, alpha=0.7, solid_capstyle='butt')
    ax.annotate('', (10.5, 0), (10.0, 0), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=2))
    ax.scatter([5], [0], s=60, color=GOAL, zorder=5); ax.text(5, 0.35, 'x ≥ 5', color=GOAL, ha='center', fontsize=10)


@fig('S09-02-y4')
def _():
    ax = axes((-0.3, 6.5), (-20, 600), w=4.6)
    curve(ax, lambda t: 80 * (t + 1), 0, 6.2, label='הראשונה: 80(t+1)')
    curve(ax, lambda t: 100 * t, 0, 6.2, c=GOAL, label='השנייה: 100t')
    mark(ax, 4, 400, '(4, 400)', c=GOAL, d=(-56, 6))
    ax.set_xlabel('t (שעות)', fontsize=9); ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S09-02-y5')
def _():
    ax = axes((-1, 7), (-3, 4))
    curve(ax, lambda x: (12 - 3 * x) / 4, -1, 7)
    x = np.linspace(-1, 4, 50); ax.fill_between(x, 0, (12 - 3 * x) / 4, color=GOAL, alpha=0.15)
    ax.plot([-1, 4], [0, 0], color=GOAL, lw=5, alpha=0.7, solid_capstyle='butt')
    ax.scatter([4], [0], s=40, facecolor='white', edgecolor=GOAL, zorder=6); ax.text(4.2, 0.3, '4', color=GOAL)
    ax.text(2.6, 2.6, r'$y=\frac{12-3x}{4}$', color=GIVEN, fontsize=11)


@fig('S09-03-y1')
def _():
    ax = axes((-2, 2.5), (-3, 8))
    curve(ax, lambda x: 3 * x + 2, -1.6, 2, label='$y=3x+2$')
    mark(ax, 0, 2, '(0,2)', c=GOAL, d=(6, -12))
    ax.plot([0, 1, 1], [2, 2, 5], color=AUX, ls='--', lw=1.4); ax.text(0.4, 1.4, '1', color=AUX); ax.text(1.1, 3.4, '3', color=AUX)
    ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S09-03-y2')
def _():
    ax = axes((-1, 5), (-3, 8))
    curve(ax, lambda x: -2 * x + 5, -1, 4.5, c=GR, label='$y=-2x+5$')
    curve(ax, lambda x: -2 * x + 7, -0.5, 4.5, c=GOAL, label='$y=-2x+7$')
    mark(ax, 3, 1, '(3,1)', c=GOAL, d=(6, 4))
    ax.legend(loc='upper right', fontsize=9, frameon=False)


@fig('S09-03-y3')
def _():
    ax = axes((-1, 6), (-1, 12.5))
    curve(ax, lambda x: 2 * x + 1, -0.5, 5.8, c=GR, lw=1.2)
    for p in [(0, 1), (2, 5), (5, 11)]:
        mark(ax, *p, f'({p[0]},{p[1]})', c=GOAL, d=(6, -6))
    ax.plot([0, 2, 2], [1, 1, 5], color=AUX, ls='--', lw=1.2); ax.plot([2, 5, 5], [5, 5, 11], color=AUX, ls='--', lw=1.2)
    ax.text(0.8, 0.2, '2', color=AUX); ax.text(2.1, 2.8, '4', color=AUX); ax.text(3.3, 4.2, '3', color=AUX); ax.text(5.1, 7.8, '6', color=AUX)


@fig('S09-03-y4')
def _():
    ax = axes((-3.5, 1.5), (-1, 5.5))
    curve(ax, lambda x: 2 * x + 4, -3, 0.7)
    ax.fill([-2, 0, 0], [0, 0, 4], color=GOAL, alpha=0.2)
    mark(ax, -2, 0, '(−2,0)', c=GOAL, d=(-20, -14)); mark(ax, 0, 4, '(0,4)', c=GOAL, d=(6, 0))
    ax.text(-0.95, 1.0, 'S = 4', color=GOAL, fontsize=10)


@fig('S09-03-y5')
def _():
    ax = axes((-1, 30), (-10, 220), w=4.6)
    curve(ax, lambda t: 200 - 8 * t, 0, 26, label='$y=200-8t$')
    mark(ax, 25, 0, '25 דקות', c=GOAL, d=(-30, 8)); mark(ax, 0, 200, '200', c=GIVEN, d=(6, 0))
    ax.set_xlabel('t (דקות)', fontsize=9); ax.legend(loc='upper right', fontsize=9, frameon=False)


@fig('S09-04-y1')
def _():
    _meet(None, lambda x: 2 * x - 1, lambda x: 9 - 3 * x, -1, 4, (2, 3), '$y=2x-1$', '$3x+y=9$', (-1, 4), (-4, 10), loc='upper right')


@fig('S09-04-y2')
def _():
    ax = axes((-2, 6), (-2, 5))
    curve(ax, lambda x: (10 - 2 * x) / 4, -2, 6, label='$2x+4y=10$'); curve(ax, lambda x: (3 - x) / 2, -2, 6, c=AUX, label='$x+2y=3$')
    ax.text(-1.6, -1.6, 'אותו שיפוע −½: מקבילים', color=GOAL, fontsize=9)
    ax.legend(loc='upper right', fontsize=9, frameon=False)


@fig('S09-04-y3')
def _():
    ax = axes((-1, 5), (-5, 6))
    curve(ax, lambda x: 2 * x - 4, -1, 5, lw=6, c=GIVEN, alpha=0.35, label='$2x-y=4$')
    curve(ax, lambda x: (6 * x - 12) / 3, -1, 5, c=GOAL, lw=1.6, ls='--', label='$6x-3y=12$')
    curve(ax, lambda x: (3 * x - 12) / 3, -1, 5, c=GR, lw=1.2, label='a=3: חיתוך יחיד')
    ax.legend(loc='upper left', fontsize=8, frameon=False)


@fig('S09-04-y4')
def _():
    f, ax = plt.subplots(figsize=(4.6, 1.6))
    ax.axis('off'); ax.set_xlim(-1, 52); ax.set_ylim(-0.6, 2.2)
    ax.add_patch(_RX9((0, 1.1), 32, 0.6, fc=GIVEN, alpha=0.4)); ax.text(16, 1.4, 'x = 32', ha='center', va='center', fontsize=9)
    ax.add_patch(_RX9((0, 0.2), 18, 0.6, fc=AUX, alpha=0.4)); ax.text(9, 0.5, 'y = 18', ha='center', va='center', fontsize=9)
    ax.add_patch(_RX9((18, 0.2), 14, 0.6, fc=GOAL, alpha=0.3, ls='--', ec=GOAL)); ax.text(25, 0.5, '14', ha='center', va='center', fontsize=9, color=GOAL)
    ax.text(41, 0.9, 'x + y = 50', fontsize=10)


@fig('S09-04-y5')
def _():
    ax = _meet(None, lambda x: 100 - x, lambda x: (3190 - 40 * x) / 25, 0, 100, (46, 54), 'a+c=100', '40a+25c=3190', (-2, 102), (-2, 130), loc='upper right')
    ax.set_xlabel('a (מבוגרים)', fontsize=9)


@fig('S09-05-y1')
def _():
    ax = axes((-6, 6), (-6, 10))
    curve(ax, lambda x: x * x + 7 * x + 12, -6, 0, label='$x^2+7x+12$')
    curve(ax, lambda x: 3 * x * x - 12, -2.6, 2.6, c=AUX, label='$3x^2-12$')
    curve(ax, lambda x: x * x - 8 * x + 16, 1.5, 6, c=GOAL, label='$(x-4)^2$')
    for x0, c in [(-3, GIVEN), (-4, GIVEN), (-2, AUX), (2, AUX), (4, GOAL)]:
        mark(ax, x0, 0, None, c=c)
    ax.legend(loc='upper center', fontsize=8, frameon=False, ncol=3)


@fig('S09-05-y2')
def _():
    _meet(None, lambda x: x * x, lambda x: 5 * x, -1.5, 6.2, (5, 25), '$y=x^2$', '$y=5x$', (-1.5, 6.5), (-5, 32))
    plt.gca().scatter([0], [0], s=40, color=GOAL, zorder=6)


@fig('S09-05-y3')
def _():
    ax = axes((-1.5, 5.5), (-6, 6))
    curve(ax, lambda x: x * x - 4 * x - 1, -1.2, 5.2)
    for r, s in [(2 - math.sqrt(5), r'$2-\sqrt{5}$'), (2 + math.sqrt(5), r'$2+\sqrt{5}$')]:
        mark(ax, r, 0, s, c=GOAL, d=(-14, 8))


@fig('S09-05-y4')
def _():
    ax = axes((-6, 6), (-1, 12))
    for k, c in [(6, GOAL), (-6, GOAL), (8, GR), (3, GR)]:
        curve(ax, lambda x, k=k: x * x + k * x + 9, -6, 6, c=c, lw=2 if abs(k) == 6 else 1, label=f'k={k}')
    mark(ax, -3, 0, None, c=GOAL); mark(ax, 3, 0, None, c=GOAL)
    ax.legend(loc='upper center', fontsize=8, frameon=False, ncol=4)


@fig('S09-05-y5')
def _():
    ax = axes((-0.3, 4.5), (-2, 23))
    curve(ax, lambda t: 20 * t - 5 * t * t, 0, 4.1)
    ax.axhline(15, color=AUX, ls='--', lw=1.2)
    mark(ax, 1, 15, 't=1', c=AUX, d=(-28, 4)); mark(ax, 3, 15, 't=3', c=AUX, d=(6, 4)); mark(ax, 4, 0, 't=4', c=GOAL, d=(4, 8))
    ax.set_xlabel('t (שניות)', fontsize=9)


@fig('S09-06-y1')
def _():
    ax = axes((-6.5, 1), (-5, 7))
    curve(ax, lambda x: x * x + 6 * x + 5, -6.3, 0.6)
    mark(ax, -3, -4, '(−3,−4)', c=GOAL, d=(6, -6)); mark(ax, -1, 0, '−1', c=AUX, d=(4, 6)); mark(ax, -5, 0, '−5', c=AUX, d=(-16, 6)); mark(ax, 0, 5, '(0,5)', c=KEY, d=(6, 0))
    ax.axvline(-3, color=GR, ls=':', lw=1)


@fig('S09-06-y2')
def _():
    ax = axes((-1, 5), (-6, 8))
    curve(ax, lambda x: 2 * x * x - 8 * x + 3, -0.6, 4.6, label=r'$2(x-2)^2-5$')
    mark(ax, 2, -5, '(2,−5)', c=GOAL, d=(8, -2))
    ax.legend(loc='upper center', fontsize=9, frameon=False)


@fig('S09-06-y3')
def _():
    ax = axes((-2.5, 4.5), (-3, 5.5))
    curve(ax, lambda x: -(x - 1) ** 2 + 4, -2, 4)
    mark(ax, 1, 4, '(1,4)', c=GIVEN, d=(6, 4)); mark(ax, 3, 0, '(3,0)', c=GIVEN, d=(6, 6))
    ax.text(-2.3, -2.4, '$y=-x^2+2x+3$', color=GOAL, fontsize=10)


@fig('S09-06-y4')
def _():
    ax = axes((-2, 4), (-2, 6))
    for k, c in [(1, AUX), (2, GOAL), (0, GR), (-1, GR)]:
        curve(ax, lambda x, k=k: x * x - 2 * x + k, -1.8, 3.8, c=c, lw=2 if k == 2 else 1.2, label=f'k={k}')
    ax.legend(loc='upper center', fontsize=8, frameon=False, ncol=4)
    ax.text(1.4, 1.2, 'k > 1', color=GOAL, fontsize=10)


@fig('S09-06-y5')
def _():
    ax = axes((-1, 15), (-5, 55), w=4.6)
    curve(ax, lambda x: x * (14 - x), 0, 14)
    mark(ax, 7, 49, '7 · 7 = 49', c=GOAL, d=(6, 4)); mark(ax, 3, 33, '3 · 11', c=GR, d=(-30, 6))
    ax.set_xlabel('x', fontsize=9)


@fig('S09-07-y1')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.4))
    k = np.arange(-3, 4); v = 5.0 ** k
    ax.bar(k, v, color=[GOAL if i == -2 else GIVEN for i in k], alpha=0.75); ax.set_yscale('log')
    for i, x in zip(k, v):
        ax.text(i, x * 1.3, f'{x:g}' if x >= 1 else f'1/{int(round(1 / x))}', ha='center', fontsize=8)
    ax.set_xticks(k); ax.set_xticklabels([f'$5^{{{i}}}$' for i in k]); ax.tick_params(labelsize=9)
    ax.set_title('כל צעד שמאלה: חלקי 5', fontsize=9)


@fig('S09-07-y2')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.0))
    ax.set_xlim(-7.5, 5.5); ax.set_ylim(-0.6, 2.6); ax.axis('off')
    for y0, (a, b, c, s) in zip((1.6, 0.3), ((3, -1, 4, 'x: 3 − (−1) = 4'), (-2, 4, -6, 'y: −2 − 4 = −6'))):
        ax.plot([-7, 5], [y0 - 0.25, y0 - 0.25], color=GR, lw=0.8)
        for k in range(-7, 6):
            ax.plot([k, k], [y0 - 0.3, y0 - 0.2], color=GR, lw=0.8)
        ax.scatter([a], [y0 - 0.25], s=30, color=GIVEN, zorder=5)
        ax.annotate('', (c, y0), (a, y0), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=1.8))
        ax.scatter([c], [y0 - 0.25], s=40, color=GOAL, zorder=5)
        ax.text(-7.3, y0 + 0.25, s, fontsize=10, color=GOAL)


@fig('S09-07-y3')
def _():
    f, ax = plt.subplots(figsize=(4.6, 1.6))
    _numline(ax, 0, 6)
    for v, s, c, y in [(3 - math.sqrt(5), '3−√5', GIVEN, 0.45), (3 + math.sqrt(5), '3+√5', GOAL, 0.45)]:
        ax.scatter([v], [0], s=50, color=c, zorder=5); ax.text(v, y, s, ha='center', fontsize=10, color=c)
    ax.text(3, 0.75, '(3−√5)(3+√5) = 9 − 5 = 4', ha='center', fontsize=9)


@fig('S09-07-y4')
def _():
    f, ax = plt.subplots(figsize=(4.6, 1.6))
    _numline(ax, 3, 5)
    for v, s, c in [(2 * math.sqrt(3), '2√3 = √12', GIVEN), (math.sqrt(15), '√15', AUX), (3 * math.sqrt(2), '3√2 = √18', GOAL)]:
        ax.scatter([v], [0], s=50, color=c, zorder=5); ax.text(v, 0.45, s, ha='center', fontsize=9, color=c)


@fig('S09-07-y5')
def _():
    f, ax = plt.subplots(figsize=(4.6, 1.6))
    ax.axis('off'); ax.set_xlim(-0.5, 10.5); ax.set_ylim(-0.8, 1.2)
    ax.scatter([0], [0], s=500, color=KEY); ax.scatter([10], [0], s=60, color=GIVEN)
    ax.annotate('', (9.6, 0), (0.5, 0), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=1.6, ls='--'))
    ax.text(5, 0.35, '1.5·10⁸ ק"מ', ha='center', fontsize=10); ax.text(5, -0.55, 'אור: 3·10⁵ ק"מ/ש  →  500 ש', ha='center', fontsize=10, color=GOAL)


@fig('S09-08-y1')
def _():
    ax = axes((-6, 6), (-6, 6))
    for x in (np.linspace(-6, -2.2, 200), np.linspace(-1.8, 6, 300)):
        ax.plot(x, (x - 3) / (x + 2), color=GIVEN, lw=2.2)
    ax.axvline(-2, color=GR, ls='--', lw=1)
    ax.scatter([2], [-0.25], s=46, facecolor='white', edgecolor=GOAL, lw=1.8, zorder=6)
    ax.annotate('חור: x = 2', (2, -0.25), xytext=(8, -18), textcoords='offset points', color=GOAL, fontsize=9)
    ax.text(2.2, 3.5, r'$\frac{x-3}{x+2}$', color=GIVEN, fontsize=13)


@fig('S09-08-y2')
def _():
    ax = axes((-2.5, 3), (-1, 6))
    curve(ax, lambda x: x * (x - 1), -2.3, 2.9)
    ax.scatter([0, -1], [0, 2], s=46, facecolor='white', edgecolor=GOAL, lw=1.8, zorder=6)
    ax.text(-2.3, 4.6, 'x(x−1), בלי x = 0, −1', color=GOAL, fontsize=9)


@fig('S09-08-y3')
def _():
    ax = axes((-5, 6), (-4, 4))
    for x in (np.linspace(-5, -2.15, 200), np.linspace(-1.9, -0.1, 200), np.linspace(0.1, 6, 200)):
        ax.plot(x, 1 / x + 1 / (x + 2), color=GIVEN, lw=2)
    ax.axhline(0.75, color=AUX, ls='--', lw=1.2); ax.axvline(0, color=GR, ls=':', lw=1); ax.axvline(-2, color=GR, ls=':', lw=1)
    mark(ax, 2, 0.75, '2', c=GOAL, d=(4, 6)); mark(ax, -4 / 3, 0.75, '−4/3', c=GOAL, d=(-30, 6))


@fig('S09-08-y4')
def _():
    ax = axes((-2, 4), (-1, 4))
    curve(ax, lambda x: x + 1, -2, 4, c=AUX, label='$x+1$'); ax.axhline(2, color=GIVEN, lw=2, label='2')
    ax.scatter([1], [2], s=60, facecolor='white', edgecolor=GOAL, lw=2, zorder=6)
    ax.annotate('x = 1 מחוץ לתחום', (1, 2), xytext=(10, -20), textcoords='offset points', color=GOAL, fontsize=9)
    ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S09-08-y5')
def _():
    ax = axes((-1, 40), (-0.5, 8), w=4.6)
    curve(ax, lambda v: 30 / v + 30 / (v + 10), 3, 40, label='זמן כולל')
    ax.axhline(4.5, color=AUX, ls='--', lw=1.2); mark(ax, 10, 4.5, 'v = 10', c=GOAL, d=(6, 6))
    ax.set_xlabel('v (קמ"ש)', fontsize=9); ax.legend(loc='upper right', fontsize=9, frameon=False)


@fig('S09-09-y1')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.3))
    ax.bar(range(5), [12] * 5, color=GIVEN, alpha=0.6); ax.bar([5], [18], color=GOAL, alpha=0.7)
    ax.axhline(12, color=GIVEN, ls='--', lw=1); ax.axhline(13, color=GOAL, ls='--', lw=1)
    ax.text(5, 18.5, '18', ha='center', color=GOAL); ax.text(-0.4, 13.3, 'ממוצע 13', color=GOAL, fontsize=9)
    ax.set_xticks([]); ax.set_ylim(0, 21); ax.tick_params(labelsize=8)


@fig('S09-09-y2')
def _():
    f, ax = plt.subplots(figsize=(4.6, 1.9))
    d = np.array([3, 5, 6, 8, 9])
    ax.scatter(d, [0] * 5, s=60, color=GIVEN); ax.scatter(d + 10, [0.6] * 5, s=60, color=GOAL)
    ax.axvline(d.mean(), color=GIVEN, ls='--', lw=1); ax.axvline(d.mean() + 10, color=GOAL, ls='--', lw=1)
    ax.annotate('', (d.mean() + 10, 0.3), (d.mean(), 0.3), arrowprops=dict(arrowstyle='-|>', color=GR))
    ax.text(d.mean() + 5, 0.38, '+10', ha='center', color=GR); ax.set_ylim(-0.5, 1.1); ax.set_yticks([]); ax.tick_params(labelsize=8)
    ax.text(16, -0.35, 'אותו פיזור', color=GOAL, fontsize=9)


@fig('S09-09-y3')
def _():
    f, ax = plt.subplots(figsize=(4.6, 1.5))
    ax.axis('off'); ax.set_xlim(-0.5, 8); ax.set_ylim(-0.6, 1.0)
    outs = ['עעע', 'עעפ', 'עפע', 'עפפ', 'פעע', 'פעפ', 'פפע', 'פפפ']
    for i, o in enumerate(outs):
        c = GR if o == 'פפפ' else GOAL
        ax.add_patch(_RX9((i - 0.4, 0), 0.8, 0.6, fc=c, alpha=0.25, ec=c))
        ax.text(i, 0.3, o, ha='center', va='center', fontsize=9)
    ax.text(3.5, -0.4, '7 מתוך 8 עם לפחות "עץ" אחד', ha='center', fontsize=9, color=GOAL)


@fig('S09-09-y4')
def _():
    ax = canvas(4.6, 2.6)
    ax.set_xlim(-0.3, 5.0); ax.set_ylim(-1.8, 1.8)
    R = P(0, 0)
    for N, name, p, c, kids in [(P(1.6, 0.9), 'בן', '12/30', GIVEN, [('בן', '11/29', False), ('בת', '18/29', True)]),
                                (P(1.6, -0.9), 'בת', '18/30', GOAL, [('בן', '12/29', True), ('בת', '17/29', False)])]:
        seg(ax, R, N - P(0.3, 0), c=c, lw=1.4); lab(ax, (R + N) / 2, p, (0, 9 if N[1] > 0 else -9), c=c, size=9)
        lab(ax, N, name, c=c, size=11)
        for j, (kn, kp, good) in enumerate(kids):
            K = P(3.3, N[1] + (0.45 if j == 0 else -0.45))
            seg(ax, N + P(0.3, 0), K - P(0.3, 0), c=GR, lw=1.1)
            lab(ax, K, kn, c=KEY if good else GR, size=11); lab(ax, (N + K) / 2, kp, (0, 8 if j == 0 else -8), c=GR, size=8)
            if good:
                lab(ax, K + P(0.7, 0), '✓', c=KEY, size=12)


@fig('S09-09-y5')
def _():
    f, ax = plt.subplots(figsize=(4.6, 1.6))
    d = [2, 4, 5, 9]
    ax.scatter(d, [0] * 4, s=60, color=GIVEN); m = np.mean(d)
    ax.axvline(m, color=GOAL, lw=1.8); ax.axvspan(min(d), max(d), color=AUX, alpha=0.1)
    ax.text(m, 0.5, 'ממוצע', color=GOAL, ha='center', fontsize=9); ax.text(min(d), -0.6, 'מינימום', fontsize=8, color=AUX); ax.text(max(d), -0.6, 'מקסימום', fontsize=8, color=AUX, ha='right')
    ax.set_ylim(-0.8, 0.8); ax.set_yticks([]); ax.tick_params(labelsize=8)
