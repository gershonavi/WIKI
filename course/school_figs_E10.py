# Figures for the solved examples, grade 10 (S10-xx-eN)

def _roots_axis(ax, segs, c=GOAL):
    for a, b in segs:
        ax.plot([a, b], [0, 0], color=c, lw=5, alpha=0.75, solid_capstyle='butt', zorder=4)


@fig('S10-01-e1')
def _():
    ax = axes((-1, 8.5), (-10, 12))
    curve(ax, lambda x: 2 * (x - 3) ** 2 - 8, -0.6, 6.6)
    mark(ax, 3, -8, '(3,−8)', c=GOAL, d=(8, -4))
    mark(ax, 1, 0, '1', c=AUX, d=(-12, 6)); mark(ax, 5, 0, '5', c=AUX, d=(6, 6))
    mark(ax, 0, 10, '(0,10)', c=KEY, d=(6, 0))
    ax.text(5.2, -3.5, r'$2(x-3)^2-8$', color=GOAL, fontsize=10)
    ax.text(5.2, -5.7, r'$2(x-1)(x-5)$', color=AUX, fontsize=10)
    ax.text(5.2, -7.9, r'$2x^2-12x+10$', color=KEY, fontsize=10)


@fig('S10-01-e2')
def _():
    ax = axes((-3.5, 5.5), (-8, 11))
    f = lambda x: -x * x + 2 * x + 8
    curve(ax, f, -3.3, 5.3)
    x = np.linspace(-2, 4, 200)
    ax.fill_between(x, 0, f(x), color=AUX, alpha=0.15)
    _roots_axis(ax, [(-2, 4)], c=AUX)
    mark(ax, 1, 9, '(1,9)', c=GOAL, d=(8, -2))
    ax.axvline(1, color=GR, ls=':', lw=1)
    ax.text(-3.2, 4.5, 'עולה', color=GOAL, fontsize=10); ax.text(3.6, 4.5, 'יורדת', color=GOAL, fontsize=10)
    ax.text(-0.3, 2.5, 'f > 0', color=AUX, fontsize=11)


@fig('S10-01-e3')
def _():
    ax = axes((-1, 5), (-2, 6))
    curve(ax, lambda x: x * x - 4 * x + 3, -0.8, 4.8)
    for p in [(0, 3), (1, 0), (3, 0)]:
        mark(ax, *p, f'({p[0]},{p[1]})', c=GOAL, d=(6, 6))
    ax.text(3.2, 4.6, r'$y=x^2-4x+3$', color=GIVEN, fontsize=10)


@fig('S10-02-e1')
def _():
    ax = axes((-3, 3.5), (-4.5, 8))
    curve(ax, lambda x: 2 * x * x - x - 3, -2.4, 2.9, label=r'$y=2x^2-x-3$')
    _roots_axis(ax, [(-3, -1), (1.5, 3.5)])
    mark(ax, -1, 0, None, c=GOAL); mark(ax, 1.5, 0, '3/2', c=GOAL, d=(4, 8))
    ax.legend(loc='upper center', fontsize=9, frameon=False)


@fig('S10-02-e2')
def _():
    ax = axes((-9, 7), (-6, 8))
    for x in (np.linspace(-9, -3.3, 200), np.linspace(-2.7, 7, 200)):
        ax.plot(x, (x - 2) / (x + 3), color=GIVEN, lw=2.2)
    ax.axvline(-3, color=GR, ls='--', lw=1); ax.axhline(1, color=GR, ls='--', lw=1)
    _roots_axis(ax, [(-3, 2)])
    ax.scatter([-3], [0], s=40, facecolor='white', edgecolor=GOAL, zorder=6)
    mark(ax, 2, 0, '2', c=GOAL, d=(4, -14))
    ax.text(2.6, 4.5, r'$y=\frac{x-2}{x+3}$', color=GIVEN, fontsize=12)


@fig('S10-02-e3')
def _():
    ax = axes((-3, 7), (-1, 11))
    curve(ax, lambda x: abs(2 * x - 1), -3, 6.5, label=r'$y=|2x-1|$')
    curve(ax, lambda x: x + 4, -3, 6.5, c=AUX, label='$y=x+4$')
    mark(ax, -1, 3, '(−1,3)', c=GOAL, d=(-40, 6)); mark(ax, 5, 9, '(5,9)', c=GOAL, d=(-30, 6))
    ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S10-03-e1')
def _():
    ax = axes((-1.5, 3), (-2, 4))
    for m, c, s in [(0, GR, 'm=0'), (1, GOAL, 'm=1'), (2, AUX, 'm=2'), (3, GIVEN, 'm=3')]:
        curve(ax, lambda x, m=m: (m - 1) * x * x - 2 * x + 1, -1.5, 3, c=c, lw=1.8 if m in (1, 2) else 1.2, label=s)
    mark(ax, 0.5, 0, None, c=GOAL); mark(ax, 1, 0, None, c=AUX)
    ax.legend(loc='upper right', fontsize=9, frameon=False)


@fig('S10-03-e2')
def _():
    ax = axes((-1, 6), (-4, 5))
    curve(ax, lambda x: x * x - 5 * x + 3, -0.6, 5.6)
    r1, r2 = (5 - math.sqrt(13)) / 2, (5 + math.sqrt(13)) / 2
    mark(ax, r1, 0, r'$x_1$', c=GOAL, d=(-14, 6)); mark(ax, r2, 0, r'$x_2$', c=GOAL, d=(4, 6))
    ax.text(3.6, 3.6, r'$x_1+x_2=5,\;x_1x_2=3$', color=INK, fontsize=10, ha='center')
    ax.text(3.6, 2.6, r'$x_1^2+x_2^2=25-6=19$', color=GOAL, fontsize=10, ha='center')


@fig('S10-03-e3')
def _():
    ax = axes((-7.5, 4), (-11, 10))
    for k, c in [(-3, GOAL), (0, GR), (1, AUX)]:
        curve(ax, lambda x, k=k: x * x - 2 * k * x + k + 2, -7.5, 4, c=c, lw=2 if k == -3 else 1.3, label=f'k={k}')
    mark(ax, 0, -1, 'k+2 < 0', c=GOAL, d=(6, -12))
    for r in (-3 - math.sqrt(10), -3 + math.sqrt(10)):
        mark(ax, r, 0, None, c=GOAL)
    ax.legend(loc='upper right', fontsize=9, frameon=False)


@fig('S10-04-e1')
def _():
    ax = axes((-1, 7), (-1, 7))
    ax.set_aspect('equal')
    A, B, M = (1, 1), (5, 4), (3, 2.5)
    ax.plot([1, 5], [1, 4], color=GIVEN, lw=2)
    curve(ax, lambda x: -4 / 3 * x + 6.5, 0.4, 5.3, c=GOAL, lw=1.8)
    for p, s, d in [(A, 'A(1,1)', (6, -12)), (B, 'B(5,4)', (6, -4)), (M, 'M', (6, 4))]:
        mark(ax, *p, s, c=GIVEN if s != 'M' else GOAL, d=d)
    ax.text(0.5, 6.2, r'$y=-\frac{4}{3}x+6.5$', color=GOAL, fontsize=10)


@fig('S10-04-e2')
def _():
    ax = axes((-1, 6), (-1, 6))
    ax.set_aspect('equal')
    P4 = [(0, 0), (4, 1), (5, 5), (1, 4)]
    poly(ax, [P(*p) for p in P4], c=GIVEN, fill=GIVEN, alpha=0.1)
    ax.plot([0, 5], [0, 5], color=AUX, ls='--', lw=1.4); ax.plot([4, 1], [1, 4], color=AUX, ls='--', lw=1.4)
    for p, s, d in zip(P4, 'ABCD', [(-12, -10), (6, -8), (6, 4), (-14, 4)]):
        mark(ax, *p, s, c=INK, d=d)
    mark(ax, 2.5, 2.5, None, c=GOAL)
    ax.text(2.9, 0.6, r'$\sqrt{17}$', color=GIVEN, fontsize=10)


@fig('S10-04-e3')
def _():
    ax = axes((-1, 4), (-0.5, 4))
    ax.set_aspect('equal')
    curve(ax, lambda x: (8 - 3 * x) / 4, -1, 3.8, label='$3x+4y-8=0$')
    ax.plot([2, 0.8], [3, 1.4], color=GOAL, lw=2, ls='--')
    right(ax, P(0.8, 1.4), P(2.8, -0.1), P(2, 3), s=0.18, c=GOAL)
    mark(ax, 2, 3, '(2,3)', c=GOAL, d=(6, 4)); ax.text(1.55, 2.0, 'd = 2', color=GOAL, fontsize=10)
    ax.legend(loc='upper right', fontsize=9, frameon=False)


@fig('S10-05-e1')
def _():
    ax = axes((-3, 7), (-8, 2))
    ax.set_aspect('equal')
    t = np.linspace(0, 2 * np.pi, 300)
    ax.plot(2 + 4 * np.cos(t), -3 + 4 * np.sin(t), color=GIVEN, lw=2.2)
    ax.plot([2, 6], [-3, -3], color=GOAL, lw=1.6); ax.text(3.6, -2.7, 'r = 4', color=GOAL, fontsize=10)
    mark(ax, 2, -3, '(2,−3)', c=GOAL, d=(-20, -14))


@fig('S10-05-e2')
def _():
    ax = axes((-2, 8), (-2, 7))
    ax.set_aspect('equal')
    r = math.sqrt(10); t = np.linspace(0, 2 * np.pi, 300)
    ax.plot(2 + r * np.cos(t), 2 + r * np.sin(t), color=GIVEN, lw=2)
    ax.plot([2, 5], [2, 3], color=AUX, lw=1.6)
    curve(ax, lambda x: -3 * x + 18, 3.7, 6.3, c=GOAL, lw=2)
    right(ax, P(5, 3), P(2, 2), P(4.5, 4.5), s=0.3, c=GOAL)
    mark(ax, 2, 2, '(2,2)', c=AUX, d=(-14, -14)); mark(ax, 5, 3, 'T(5,3)', c=GOAL, d=(8, 0))
    ax.text(5.6, 5.5, '$y=-3x+18$', color=GOAL, fontsize=10)


@fig('S10-05-e3')
def _():
    ax = axes((-6.5, 6.5), (-6, 6))
    ax.set_aspect('equal')
    t = np.linspace(0, 2 * np.pi, 300)
    ax.plot(5 * np.cos(t), 5 * np.sin(t), color=GIVEN, lw=2)
    curve(ax, lambda x: x + 1, -6, 5, c=AUX, lw=1.8)
    mark(ax, 3, 4, '(3,4)', c=GOAL, d=(6, 4)); mark(ax, -4, -3, '(−4,−3)', c=GOAL, d=(-52, 2))


@fig('S10-06-e1')
def _():
    ax = canvas(4.0, 2.6)
    a = math.radians(35)
    A, C = P(0, 0), P(10 * math.cos(a) / 2.5, 0)
    B = P(C[0], 10 * math.sin(a) / 2.5)
    poly(ax, (A, C, B)); right(ax, C, A, B, s=0.18, c=INK)
    arc(ax, A, C, B, r=0.6, c=GIVEN, text='35°', tr=0.95)
    lab(ax, (A + B) / 2, '10', (-6, 10), c=GIVEN)
    lab(ax, (A + C) / 2, '≈ 8.19', (0, -11), c=GOAL); lab(ax, (C + B) / 2, '≈ 5.74', (24, 0), c=GOAL)


@fig('S10-06-e2')
def _():
    ax = canvas(2.6, 3.4)
    W0, W1 = P(0, 0), P(0, 5.3)
    seg(ax, W0, W1, c=GR, lw=4); seg(ax, P(-0.3, 0), P(2.2, 0), c=GR, lw=4)
    F = P(1.5, 0); T = P(0, math.sqrt(25 - 2.25))
    seg(ax, F, T, c=GIVEN, lw=3)
    arc(ax, F, T, P(2.5, 0), r=0.5, c=GOAL, text=r'$\alpha$', tr=0.75)
    lab(ax, (F + T) / 2, '5', (10, 6), c=GIVEN); lab(ax, F / 2, '1.5', (0, -10))


@fig('S10-06-e3')
def _():
    ax = canvas(3.4, 2.4)
    A, C, B = P(0, 0), P(4, 0), P(4, 3)
    poly(ax, (A, C, B)); right(ax, C, A, B, s=0.25, c=INK)
    arc(ax, A, C, B, r=0.8, c=GOAL, text=r'$\alpha$', tr=1.15)
    lab(ax, (A + C) / 2, '4', (0, -10), c=AUX); lab(ax, (C + B) / 2, '3', (10, 0), c=GIVEN); lab(ax, (A + B) / 2, '5', (-6, 10))
    lab(ax, P(1.2, 2.4), r'$\sin\alpha=\frac{3}{5}$', c=GIVEN, size=11)


@fig('S10-07-e1')
def _():
    f, ax = plt.subplots(figsize=(5.2, 2.6))
    k = np.arange(1, 51); v = 2 * k - 1
    cols = [GOAL if i in (0, 49) else KEY if i in (1, 48) else GIVEN for i in range(50)]
    ax.bar(k, v, color=cols, alpha=0.85)
    ax.text(25, 85, '1+99 = 3+97 = … = 100\n25 · 100 = 2500', ha='center', fontsize=9)
    ax.tick_params(labelsize=8); ax.set_xlabel('n', fontsize=9)


@fig('S10-07-e2')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.6))
    v = [2, 6, 18, 54, 162]
    ax.bar(range(1, 6), v, color=[GIVEN, GOAL, GIVEN, GIVEN, GOAL], alpha=0.85)
    for i, x in enumerate(v):
        ax.text(i + 1, x + 3, str(x), ha='center', fontsize=9)
    ax.text(1.6, 120, '×3 ×3 ×3', color=GOAL, fontsize=10)
    ax.set_xticks(range(1, 6)); ax.tick_params(labelsize=9)


@fig('S10-07-e3')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.6))
    n = np.arange(11); v = 10000 * 1.04 ** n
    ax.bar(n, v, color=GIVEN, alpha=0.75)
    ax.plot(n, 10000 + 400 * n, color=GR, ls='--', lw=1.2, label='ריבית פשוטה')
    ax.text(10, v[-1] + 250, '14,802', ha='center', color=GOAL, fontsize=9)
    ax.set_ylim(0, 16500); ax.set_xticks(n); ax.tick_params(labelsize=8)
    ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S10-08-e1')
def _():
    ax = axes((-1.6, 1.6), (-12, 12))
    curve(ax, lambda x: 3 * x ** 4 - 5 * x ** 2 + 7 * x - 2, -1.6, 1.6, label="$f$")
    curve(ax, lambda x: 12 * x ** 3 - 10 * x + 7, -1.6, 1.6, c=GOAL, lw=1.6, label="$f'$")
    ax.legend(loc='upper left', fontsize=10, frameon=False)


@fig('S10-08-e2')
def _():
    ax = axes((-2.5, 3.2), (-6, 12))
    curve(ax, lambda x: x ** 3 - 2 * x, -2.2, 2.7, label='$y=x^3-2x$')
    curve(ax, lambda x: 10 * x - 16, 0.9, 2.8, c=GOAL, lw=1.6, label='$y=10x-16$')
    mark(ax, 2, 4, '(2,4)', c=GOAL, d=(-36, 4))
    ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S10-08-e3')
def _():
    ax = axes((-0.5, 6.5), (-5, 6))
    curve(ax, lambda x: x * x - 6 * x + 5, -0.3, 6.3)
    ax.plot([1.5, 4.5], [-4, -4], color=GOAL, lw=2)
    mark(ax, 3, -4, '(3,−4)', c=GOAL, d=(-16, 8))


@fig('S10-09-e1')
def _():
    ax = axes((-2.3, 2.3), (-3, 3))
    curve(ax, lambda x: x ** 3 - 3 * x, -2.2, 2.2)
    mark(ax, -1, 2, 'max (−1,2)', c=GOAL, d=(-30, 8)); mark(ax, 1, -2, 'min (1,−2)', c=AUX, d=(-20, -16))
    for r in (-math.sqrt(3), 0, math.sqrt(3)):
        mark(ax, r, 0, None, c=KEY)
    ax.text(1.75, 0.25, r'$\sqrt{3}$', color=KEY, fontsize=9); ax.text(-2.2, 0.25, r'$-\sqrt{3}$', color=KEY, fontsize=9)


@fig('S10-10-e1')
def _():
    ax = canvas(4.0, 2.6)
    from matplotlib.patches import Ellipse, Rectangle
    ax.add_patch(Rectangle((-2.6, -1.6), 5.2, 3.2, fill=False, ec=GR, lw=1))
    ax.add_patch(Ellipse((-0.55, 0), 2.6, 2.2, fc=GIVEN, alpha=0.18, ec=GIVEN, lw=1.5))
    ax.add_patch(Ellipse((0.55, 0), 2.6, 2.2, fc=GOAL, alpha=0.18, ec=GOAL, lw=1.5))
    ax.set_xlim(-2.7, 2.7); ax.set_ylim(-1.7, 1.7)
    for s, x, y in [('2', -1.2, 0), ('4', 0, 0.35), ('6', 0, -0.35), ('5', 1.2, 0), ('1', -2.2, 1.2), ('3', 2.2, -1.2)]:
        lab(ax, P(x, y), s, size=13)
    lab(ax, P(-1.3, 1.3), 'A: זוגי', c=GIVEN, size=10); lab(ax, P(1.3, 1.3), 'B: > 3', c=GOAL, size=10)


@fig('S10-10-e2')
def _():
    ax = canvas(4.6, 2.8)
    ax.set_xlim(-0.3, 5.0); ax.set_ylim(-1.8, 1.8)
    R = P(0, 0)
    nodes = [(P(1.6, 0.9), 'בנות', '0.6', [('פיזיקה', '0.3', '0.18'), ('לא', '0.7', '0.42')]),
             (P(1.6, -0.9), 'בנים', '0.4', [('פיזיקה', '0.5', '0.20'), ('לא', '0.5', '0.20')])]
    for N, name, p, kids in nodes:
        seg(ax, R, N - P(0.4, 0), c=GIVEN, lw=1.4); lab(ax, (R + N) / 2, p, (0, 8 if N[1] > 0 else -8), c=GIVEN, size=10)
        lab(ax, N, name, (0, 0), size=10)
        for j, (kn, kp, tot) in enumerate(kids):
            K = P(3.5, N[1] + (0.45 if j == 0 else -0.45))
            seg(ax, N + P(0.4, 0), K - P(0.5, 0), c=GR, lw=1.2)
            lab(ax, K, kn, size=10); lab(ax, (N + P(0.4, 0) + K - P(0.5, 0)) / 2, kp, (0, 7 if j == 0 else -7), c=GR, size=9)
            lab(ax, K + P(1.05, 0), tot, c=GOAL if kn == 'פיזיקה' else GR, size=10)
    lab(ax, P(4.3, -1.65), '0.18+0.20 = 0.38', c=GOAL, size=10)
