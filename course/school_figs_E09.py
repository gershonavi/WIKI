# Figures for the solved examples, grade 9 (S09-xx-eN)
from matplotlib.patches import Rectangle as _Rect


def _box(ax, x, y, w, h, c, a=0.25, s=None, size=11, tc=INK):
    ax.add_patch(_Rect((x, y), w, h, fc=c, alpha=a, ec=c, lw=1.2))
    if s:
        ax.text(x + w / 2, y + h / 2, s, ha='center', va='center', fontsize=size, color=tc)


def _meet(ax, f, g, x0, x1, p, lf, lg, xr, yr, loc='upper left', d=(6, 6)):
    ax = axes(xr, yr)
    curve(ax, f, x0, x1, label=lf)
    curve(ax, g, x0, x1, c=AUX, label=lg)
    mark(ax, *p, f'({p[0]:g},{p[1]:g})', c=GOAL, d=d)
    ax.legend(loc=loc, fontsize=9, frameon=False)
    return ax


@fig('S09-01-e1')
def _():
    ax = axes((-1, 5), (-14, 10))
    curve(ax, lambda x: (2 * x - 3) * (x + 4) - 2 * x * x, -1, 5, lw=5, c=GIVEN, alpha=0.35, label=r'$(2x-3)(x+4)-2x^2$')
    curve(ax, lambda x: 5 * x - 12, -1, 5, c=GOAL, lw=1.6, ls='--', label='$5x-12$')
    ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S09-01-e2')
def _():
    ax = canvas(3.2, 3.2)
    a, b = 3.0, 1.0
    _box(ax, 0, 0, a - b, a - b, GOAL, 0.25, r'$(a-b)^2$')
    _box(ax, a - b, 0, b, a - b, GIVEN, 0.25, '$ab-b^2$', size=8)
    _box(ax, 0, a - b, a - b, b, GIVEN, 0.25, '$ab-b^2$', size=9)
    _box(ax, a - b, a - b, b, b, KEY, 0.35, '$b^2$', size=10)
    lab(ax, P(a / 2, -0.25), '$a=3x$', size=10); lab(ax, P(a + 0.25, a - b / 2), '$b$', size=10)
    ax.set_xlim(-0.2, 3.5); ax.set_ylim(-0.5, 3.2)


@fig('S09-01-e3')
def _():
    ax = canvas(5.0, 2.6)
    a, b = 2.0, 0.45
    # left: a^2 with the b^2 corner removed = bottom piece a x (a-b) + top piece (a-b) x b
    _box(ax, 0, 0, a, a - b, GIVEN, 0.3, '100 · 97', size=9)
    _box(ax, 0, a - b, a - b, b, KEY, 0.4)
    ax.plot([a - b, a, a, a - b], [a - b, a - b, a, a], color=GOAL, ls=':', lw=1.2)
    ax.text(a - b / 2, a - b / 2, '3²', ha='center', va='center', fontsize=8, color=GOAL)
    lab(ax, P(a / 2, -0.22), 'a = 100', size=9)
    ax.text(a + 0.45, a / 2, '=', fontsize=18, ha='center', va='center')
    # right: the top piece turned and put on the side -> (a+b) x (a-b)
    x0 = a + 0.9
    _box(ax, x0, 0, a, a - b, GIVEN, 0.3, '100 · 97', size=9)
    _box(ax, x0 + a, 0, b, a - b, KEY, 0.4)
    ax.add_patch(_Rect((x0, 0), a + b, a - b, fill=False, ec=INK, lw=1.4))
    lab(ax, P(x0 + (a + b) / 2, -0.22), '103', size=9); lab(ax, P(x0 + a + b + 0.25, (a - b) / 2), '97', size=9)
    ax.text(x0 + 0.1, a - b + 0.25, '103 · 97 = 100² − 3² = 9991', fontsize=9, color=GOAL)
    ax.set_xlim(-0.2, x0 + a + b + 0.5); ax.set_ylim(-0.45, a + 0.45)


@fig('S09-02-e1')
def _():
    _meet(None, lambda x: 3 * (x - 2) + 4, lambda x: 5 * x - 8, -1, 5, (3, 7), '$3(x-2)+4$', '$5x-8$', (-1, 5), (-8, 14), loc='lower right')


@fig('S09-02-e2')
def _():
    _meet(None, lambda x: x / 2 - (x - 1) / 3, lambda x: 1 + 0 * x, -2, 7, (4, 1), r'$\frac{x}{2}-\frac{x-1}{3}$', '$y=1$', (-2, 7), (-1, 2.5), loc='lower right', d=(4, -16))


@fig('S09-02-e3')
def _():
    ax = _meet(None, lambda x: 5 - 3 * x, lambda x: 2 * x - 5, -1, 5, (2, -1), '$5-3x$', '$2x-5$', (-1, 5), (-11, 9), loc='upper right', d=(8, -14))
    ax.plot([-1, 2], [0, 0], color=GOAL, lw=5, alpha=0.7, solid_capstyle='butt')
    ax.scatter([2], [0], s=40, facecolor='white', edgecolor=GOAL, zorder=6)


@fig('S09-02-e4')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.6))
    ax.bar([0, 1], [10, 38], width=0.35, color=[GIVEN, GR], alpha=0.85)
    ax.bar([2.2, 3.2], [14, 42], width=0.35, color=[GIVEN, GR], alpha=0.85)
    for x0 in (3.2,):
        for k in (1, 2):
            ax.plot([x0 - 0.17, x0 + 0.17], [14 * k] * 2, color=GOAL, lw=1.5)
    for x, v in [(0, 10), (1, 38), (2.2, 14), (3.2, 42)]:
        ax.text(x, v + 1, str(v), ha='center', fontsize=9)
    ax.set_xticks([0.5, 2.7]); ax.set_xticklabels(['היום (סכום 48)', 'בעוד 4 שנים'])
    ax.text(3.45, 20, '3 × 14', color=GOAL, fontsize=9)
    ax.set_ylim(0, 48); ax.tick_params(labelsize=9)


@fig('S09-03-e1')
def _():
    ax = axes((-1, 6), (-1, 11))
    curve(ax, lambda x: 2 * x + 1, -0.8, 5.5)
    ax.plot([1, 4, 4], [3, 3, 9], color=GOAL, ls='--', lw=1.4)
    ax.text(2.5, 2.2, '3', color=GOAL, ha='center'); ax.text(4.2, 6, '6', color=GOAL)
    ax.text(0.2, 9.5, r'$m=\frac{6}{3}=2$', color=GOAL, fontsize=11)
    mark(ax, 1, 3, '(1,3)', c=GIVEN, d=(-34, 4)); mark(ax, 4, 9, '(4,9)', c=GIVEN, d=(-34, 4))


@fig('S09-03-e2')
def _():
    ax = axes((-1, 8), (-1, 4.5))
    curve(ax, lambda x: -x / 2 + 3, -1, 8, label=r'$y=-\frac{1}{2}x+3$')
    mark(ax, 0, 3, '(0,3)', c=GOAL, d=(6, 4)); mark(ax, 6, 0, '(6,0)', c=GOAL, d=(0, 8))
    ax.legend(loc='upper right', fontsize=9, frameon=False)


@fig('S09-03-e3')
def _():
    ax = axes((-1, 21), (-5, 75), w=4.8)
    curve(ax, lambda x: 3 * x + 12, 0, 20, label='$y=3x+12$')
    ax.plot([0, 16, 16], [60, 60, 0], color=GOAL, ls=':', lw=1.2)
    mark(ax, 16, 60, '(16,60)', c=GOAL, d=(-50, 6)); mark(ax, 0, 12, '12', c=AUX, d=(6, -4))
    ax.set_xlabel('ק"מ', fontsize=9); ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S09-04-e1')
def _():
    _meet(None, lambda x: 6 - x, lambda x: 2 * x - 3, -1, 6, (3, 3), '$x+y=6$', '$2x-y=3$', (-1, 6), (-4, 8), loc='upper right')


@fig('S09-04-e2')
def _():
    _meet(None, lambda x: (16 - 3 * x) / 2, lambda x: (5 * x - 14) / 3, -1, 7, (4, 2), '$3x+2y=16$', '$5x-3y=14$', (-1, 7), (-6, 9), loc='upper right')


@fig('S09-04-e3')
def _():
    ax = _meet(None, lambda x: 24 - x, lambda x: (170 - 5 * x) / 10, 0, 26, (14, 10), '$x+y=24$', '$5x+10y=170$', (-1, 27), (-1, 26), loc='upper right')
    ax.set_xlabel('מטבעות של 5', fontsize=9)


@fig('S09-05-e1')
def _():
    ax = axes((-1, 4.5), (-4, 6))
    curve(ax, lambda x: 2 * x * x - 7 * x + 3, -0.6, 4.2, label='$y=2x^2-7x+3$')
    mark(ax, 0.5, 0, '1/2', c=GOAL, d=(-18, 8)); mark(ax, 3, 0, '3', c=GOAL, d=(4, 8))
    ax.legend(loc='upper right', fontsize=9, frameon=False)


@fig('S09-05-e2')
def _():
    ax = axes((-7, 1.5), (-1, 14))
    curve(ax, lambda x: x * x + 6 * x + 13, -6.8, 1.2, label='$y=x^2+6x+13$')
    mark(ax, -3, 4, '(−3,4)', c=GOAL, d=(-14, -16))
    ax.text(-6.6, 1.2, 'לא חותכת את ציר x', color=GOAL, fontsize=10)
    ax.legend(loc='upper right', fontsize=9, frameon=False)


@fig('S09-05-e3')
def _():
    ax = canvas(3.4, 2.4)
    _box(ax, 0, 0, 8, 5, GIVEN, 0.15, 'S = 40', size=12)
    lab(ax, P(4, -0.6), 'x + 3 = 8', c=GOAL, size=10); lab(ax, P(-1.2, 2.5), 'x = 5', c=GOAL, size=10)
    ax.set_xlim(-2.2, 8.4); ax.set_ylim(-1.2, 5.4)


@fig('S09-06-e1')
def _():
    ax = axes((-1, 5), (-5, 5))
    curve(ax, lambda x: x * x - 4 * x, -0.8, 4.8)
    mark(ax, 2, -4, '(2,−4)', c=GOAL, d=(8, -4)); mark(ax, 0, 0, '0', c=AUX, d=(-12, 6)); mark(ax, 4, 0, '4', c=AUX, d=(6, 6))


@fig('S09-06-e2')
def _():
    ax = axes((-1, 5), (-6, 11))
    curve(ax, lambda x: -2 * x * x + 8 * x + 1, -0.8, 4.8)
    ax.axhline(9, color=GOAL, ls=':', lw=1)
    mark(ax, 2, 9, 'max (2,9)', c=GOAL, d=(8, 4))


@fig('S09-06-e3')
def _():
    ax = axes((-1, 21), (-8, 115), w=4.8)
    curve(ax, lambda x: x * (20 - x), 0, 20, label='$S=x(20-x)$')
    mark(ax, 10, 100, '10 × 10', c=GOAL, d=(6, 4))
    for x0 in (4, 16):
        mark(ax, x0, x0 * (20 - x0), f'{x0} × {20 - x0}', c=GR, d=(-18, 8))
    ax.legend(loc='lower center', fontsize=9, frameon=False)


@fig('S09-07-e1')
def _():
    f, ax = plt.subplots(figsize=(5.0, 1.8))
    ax.set_xlim(-2.5, 12.5); ax.set_ylim(-1.2, 1.6); ax.axis('off')
    ax.plot([-2, 12], [0, 0], color=GR, lw=1)
    for k in range(-2, 13):
        ax.plot([k, k], [-0.08, 0.08], color=GR, lw=1); ax.text(k, -0.35, str(k), ha='center', fontsize=8, color='#57606a')
    for (a, b, y, c, s) in [(0, 5, 0.45, GIVEN, '$2^5$: +5'), (5, 11, 0.9, AUX, '$4^3=2^6$: +6'), (11, -1, 1.35, GOAL, '$8^4=2^{12}$: −12')]:
        ax.annotate('', (b, y), (a, y), arrowprops=dict(arrowstyle='-|>', color=c, lw=1.8))
        ax.text((a + b) / 2, y + 0.12, s, ha='center', fontsize=9, color=c)
    ax.scatter([-1], [0], s=40, color=GOAL, zorder=5); ax.text(-1, -0.85, r'$2^{-1}=\frac{1}{2}$', ha='center', color=GOAL, fontsize=10)


@fig('S09-07-e2')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.2))
    ax.axis('off'); ax.set_xlim(-2.2, 4.5); ax.set_ylim(-0.4, 4.2)
    for row, (n, s, c) in enumerate([(2, r'$\sqrt{12}=2\sqrt{3}$', GIVEN), (3, r'$\sqrt{27}=3\sqrt{3}$', GIVEN), (-4, r'$-\sqrt{48}=-4\sqrt{3}$', GOAL), (1, r'$=\sqrt{3}$', AUX)]):
        y = 3.2 - row
        for k in range(abs(n)):
            ax.add_patch(_Rect((k, y), 0.92, 0.6, fc=c, alpha=0.35, ec=c))
        ax.text(-0.15, y + 0.3, s, ha='right', va='center', fontsize=10, color=c)
    ax.text(4.3, 0.5, 'משבצת = √3', ha='right', fontsize=9, color=GR)


@fig('S09-07-e3')
def _():
    ax = canvas(3.2, 3.2)
    a, b = math.sqrt(5), math.sqrt(3)
    _box(ax, 0, b, a, a, GIVEN, 0.25, '5')
    _box(ax, a, 0, b, b, AUX, 0.3, '3')
    _box(ax, 0, 0, a, b, KEY, 0.25, r'$\sqrt{15}$', size=10)
    _box(ax, a, b, b, a, KEY, 0.25, r'$\sqrt{15}$', size=10)
    lab(ax, P(a / 2, -0.25), r'$\sqrt{5}$', size=10); lab(ax, P(a + b / 2, -0.25), r'$\sqrt{3}$', size=10)
    ax.set_xlim(-0.2, a + b + 0.2); ax.set_ylim(-0.55, a + b + 0.1)


@fig('S09-08-e1')
def _():
    ax = axes((-6, 6), (-6, 6))
    for x in (np.linspace(-6, -2.25, 200), np.linspace(-1.8, 6, 300)):
        ax.plot(x, 2 / (x + 2), color=GIVEN, lw=2.2)
    ax.axvline(-2, color=GR, ls='--', lw=1)
    ax.scatter([2], [0.5], s=46, facecolor='white', edgecolor=GOAL, lw=1.8, zorder=6)
    ax.annotate('x = 2 לא בתחום', (2, 0.5), xytext=(10, 18), textcoords='offset points', color=GOAL, fontsize=9)
    ax.text(-5.6, 4.6, r'$y=\frac{2}{x+2}$', color=GIVEN, fontsize=12)


@fig('S09-08-e2')
def _():
    ax = axes((-3, 9), (-6, 10))
    for x in (np.linspace(-3, 2.75, 200), np.linspace(3.25, 9, 200)):
        ax.plot(x, x / (x - 3), color=GIVEN, lw=2.2)
        ax.plot(x, 3 / (x - 3) + 2, color=AUX, lw=2.0)
    ax.axvline(3, color=GOAL, ls='--', lw=1.2)
    ax.text(3.2, 8.8, 'x = 3', color=GOAL, fontsize=10)
    ax.text(5.5, 0.2, r'$\frac{x}{x-3}$', color=GIVEN, fontsize=12); ax.text(5.5, 4.2, r'$\frac{3}{x-3}+2$', color=AUX, fontsize=12)


@fig('S09-08-e3')
def _():
    ax = axes((-0.2, 6.5), (-0.05, 1.25))
    for T, c, s in [(6, GR, 'צינור א׳: t/6'), (3, AUX, 'צינור ב׳: t/3'), (2, GOAL, 'יחד: t/2')]:
        ax.plot([0, T], [0, 1], color=c, lw=2, label=s)
    ax.axhline(1, color=GR, ls=':', lw=1)
    mark(ax, 2, 1, '2 שעות', c=GOAL, d=(-10, 8))
    ax.set_xlabel('t (שעות)', fontsize=9); ax.legend(loc='lower right', fontsize=9, frameon=False)


@fig('S09-09-e1')
def _():
    f, ax = plt.subplots(figsize=(4.6, 1.9))
    data = [4, 7, 7, 8, 9]; ys = [0, 0, 0.35, 0, 0]
    ax.axvspan(7 - 1.67, 7 + 1.67, color=AUX, alpha=0.12)
    ax.scatter(data, ys, s=80, color=GIVEN, zorder=3)
    ax.axvline(7, color=GOAL, lw=1.8)
    ax.text(7.05, 0.75, 'ממוצע = חציון = שכיח = 7', color=GOAL, fontsize=9)
    ax.text(7 - 1.6, -0.35, 'σ ≈ 1.67', color=AUX, fontsize=9)
    ax.set_ylim(-0.5, 1.0); ax.set_xlim(3, 10); ax.set_yticks([]); ax.tick_params(labelsize=9)
    for s in ('left', 'top', 'right'):
        ax.spines[s].set_visible(False)


@fig('S09-09-e2')
def _():
    f, ax = plt.subplots(figsize=(3.0, 3.0))
    for i in range(1, 7):
        for j in range(1, 7):
            hit = i + j == 7
            ax.add_patch(_Rect((i - 0.5, j - 0.5), 1, 1, fc=GOAL if hit else '#f6f8fa', alpha=0.45 if hit else 1, ec='white'))
            ax.text(i, j, str(i + j), ha='center', va='center', fontsize=9, color=INK if hit else GR)
    ax.set_xlim(0.5, 6.5); ax.set_ylim(0.5, 6.5); ax.set_aspect('equal')
    ax.set_xticks(range(1, 7)); ax.set_yticks(range(1, 7)); ax.tick_params(labelsize=8, length=0)
    for s in ax.spines.values():
        s.set_visible(False)


@fig('S09-09-e3')
def _():
    ax = canvas(4.6, 2.8)
    ax.set_xlim(-0.3, 5.0); ax.set_ylim(-1.8, 1.8)
    R = P(0, 0)
    for N, name, p, c, kids in [(P(1.6, 0.9), 'R', '3/5', GOAL, [('R', '2/4', '6/20', True), ('B', '2/4', '6/20', False)]),
                                (P(1.6, -0.9), 'B', '2/5', GIVEN, [('R', '3/4', '6/20', False), ('B', '1/4', '2/20', True)])]:
        seg(ax, R, N - P(0.25, 0), c=c, lw=1.4); lab(ax, (R + N) / 2, p, (0, 9 if N[1] > 0 else -9), c=c, size=10)
        lab(ax, N, name, c=c, size=12)
        for j, (kn, kp, tot, same) in enumerate(kids):
            K = P(3.3, N[1] + (0.45 if j == 0 else -0.45))
            seg(ax, N + P(0.25, 0), K - P(0.3, 0), c=GR, lw=1.2)
            lab(ax, K, kn, c=GOAL if kn == 'R' else GIVEN, size=12)
            lab(ax, (N + K) / 2, kp, (0, 8 if j == 0 else -8), c=GR, size=9)
            lab(ax, K + P(0.9, 0), tot, c=KEY if same else GR, size=10)
    lab(ax, P(4.2, -1.65), '6/20 + 2/20 = 0.4', c=KEY, size=10)
