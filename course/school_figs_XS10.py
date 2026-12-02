# Figures for the exercises, grade 10 (S10-xx-yN). Uses helpers from school_figs_E09/E10/XS09.
from matplotlib.patches import Rectangle as _RX10


@fig('S10-01-y1')
def _():
    ax = axes((-1.5, 3.5), (-8, 3.5))
    curve(ax, lambda x: -3 * x * x + 6 * x - 1, -1.2, 3.2)
    mark(ax, 1, 2, '(1,2)', c=GOAL, d=(8, 0)); ax.axhline(2, color=GOAL, ls=':', lw=1)
    ax.axhspan(-8, 2, xmin=0, xmax=0.025, color=GOAL, alpha=0.3); ax.text(-1.4, -3, 'y ≤ 2', color=GOAL, fontsize=10)


@fig('S10-01-y2')
def _():
    ax = axes((-6, 2.5), (-3, 7))
    curve(ax, lambda x: x * x, -2.5, 2.5, c=GR, lw=1.2, label='$y=x^2$')
    curve(ax, lambda x: (x + 3) ** 2 - 2, -5.6, -0.4, label='$y=(x+3)^2-2$')
    ax.annotate('', (-3, -2), (0, 0), arrowprops=dict(arrowstyle='-|>', color=AUX, lw=1.4))
    for r in (-3 - math.sqrt(2), -3 + math.sqrt(2)):
        mark(ax, r, 0, None, c=GOAL)
    ax.text(-5.9, 0.3, r'$-3\pm\sqrt{2}$', color=GOAL, fontsize=10)
    ax.legend(loc='upper right', fontsize=9, frameon=False)


@fig('S10-01-y3')
def _():
    ax = axes((-0.5, 6.5), (-6, 10))
    curve(ax, lambda x: -2 * (x - 1) * (x - 5), 0, 6)
    x = np.linspace(1, 5, 100); ax.fill_between(x, 0, -2 * (x - 1) * (x - 5), color=AUX, alpha=0.15)
    mark(ax, 3, 8, '(3,8)', c=GOAL, d=(8, 0)); mark(ax, 1, 0, '1', c=AUX, d=(-12, 6)); mark(ax, 5, 0, '5', c=AUX, d=(6, 6))


@fig('S10-01-y4')
def _():
    ax = axes((-6, 6), (-8, 22))
    for m, c in [(0, AUX), (2, AUX), (3, GOAL), (4, GR)]:
        curve(ax, lambda x, m=m: x * x + 2 * m * x + 9, -6, 6, c=c, lw=2 if m == 3 else 1.3, label=f'm={m}')
    ax.legend(loc='upper center', fontsize=8, frameon=False, ncol=4)
    ax.text(-5.6, -6, '|m| < 3: מעל הציר', color=AUX, fontsize=9)


@fig('S10-02-y1')
def _():
    ax = axes((-5, 5), (-2, 14))
    curve(ax, lambda x: x * x, -4, 4, label='$y=x^2$'); ax.axhline(9, color=AUX, ls='--', lw=1.2, label='y = 9')
    _roots_axis(ax, [(-3, 3)]); mark(ax, -3, 0, '−3', c=GOAL, d=(-14, -14)); mark(ax, 3, 0, '3', c=GOAL, d=(4, -14))
    ax.legend(loc='upper center', fontsize=9, frameon=False)


@fig('S10-02-y2')
def _():
    ax = axes((-3, 2), (-0.5, 6))
    curve(ax, lambda x: x * x + x + 1, -3, 2)
    mark(ax, -0.5, 0.75, 'min 3/4 > 0', c=GOAL, d=(6, -14))
    _roots_axis(ax, [(-3, 2)], c=AUX)


@fig('S10-02-y3')
def _():
    f, ax = plt.subplots(figsize=(4.8, 1.5))
    _numline(ax, -9, 5)
    for a, b in ((-9.3, -7), (3, 5.3)):
        ax.plot([a, b], [0, 0], color=GOAL, lw=5, alpha=0.7, solid_capstyle='butt')
    ax.scatter([-7, 3], [0, 0], s=50, color=GOAL, zorder=5); ax.scatter([-2], [0], s=40, color=GIVEN, zorder=5)
    ax.annotate('', (-7, 0.45), (-2, 0.45), arrowprops=dict(arrowstyle='<->', color=GR)); ax.text(-4.5, 0.6, '5', ha='center', color=GR)
    ax.annotate('', (3, 0.45), (-2, 0.45), arrowprops=dict(arrowstyle='<->', color=GR)); ax.text(0.5, 0.6, '5', ha='center', color=GR)


@fig('S10-02-y4')
def _():
    ax = axes((-3, 3.5), (-4, 6))
    for x in (np.linspace(-3, -0.17, 200), np.linspace(0.17, 3.5, 200)):
        ax.plot(x, 1 / x, color=GIVEN, lw=2.2)
    ax.axhline(2, color=AUX, ls='--', lw=1.2); ax.text(2.6, 2.3, 'y = 2', color=AUX, fontsize=9)
    _roots_axis(ax, [(-3, 0), (0.5, 3.5)])
    ax.scatter([0, 0.5], [0, 0], s=40, facecolor='white', edgecolor=GOAL, zorder=6); ax.text(0.55, -0.7, '½', color=GOAL)
    ax.text(-2.8, 4.5, r'$y=\frac{1}{x}$', color=GIVEN, fontsize=12)


@fig('S10-02-y5')
def _():
    ax = axes((-4, 4), (-0.5, 7))
    curve(ax, lambda x: abs(x - 1) + abs(x + 1), -4, 4, label='|x−1| + |x+1|')
    ax.axhline(4, color=AUX, ls='--', lw=1.2)
    mark(ax, -2, 4, '−2', c=GOAL, d=(-16, 6)); mark(ax, 2, 4, '2', c=GOAL, d=(6, 6))
    ax.text(-0.9, 1.3, 'שטוח: 2', color=GIVEN, fontsize=9); ax.legend(loc='upper center', fontsize=9, frameon=False)


@fig('S10-03-y1')
def _():
    ax = axes((-6, 2), (-5, 8))
    for k, c in [(2, GR), (4, AUX), (6, GOAL)]:
        curve(ax, lambda x, k=k: x * x + 4 * x + k, -5.5, 1.5, c=c, lw=2 if k == 6 else 1.3, label=f'k={k}')
    mark(ax, -2, 0, None, c=AUX); ax.legend(loc='upper center', fontsize=9, frameon=False, ncol=3)
    ax.text(-5.8, -4.2, 'k > 4: מעל הציר, אין פתרון', color=GOAL, fontsize=9)


@fig('S10-03-y2')
def _():
    ax = axes((-6, 5), (-15, 10))
    curve(ax, lambda x: x * x + x - 12, -5.8, 4.5)
    mark(ax, 3, 0, '3', c=GIVEN, d=(4, 8)); mark(ax, -4, 0, '−4', c=GOAL, d=(-18, 8))
    ax.text(0.2, -13, '3 · (−4) = −12', color=GOAL, fontsize=10)


@fig('S10-03-y3')
def _():
    ax = axes((-1, 5), (-4, 6))
    curve(ax, lambda x: x * x - 4 * x + 1, -0.8, 4.8)
    for r, s in [(2 - math.sqrt(3), r'$2-\sqrt{3}$'), (2 + math.sqrt(3), r'$2+\sqrt{3}$')]:
        mark(ax, r, 0, s, c=GOAL, d=(-16, 8))
    ax.text(2.6, 4.6, 'S=4, P=1', color=GOAL, fontsize=10)


@fig('S10-03-y4')
def _():
    ax = axes((-6, 8), (-5, 14))
    for k, c in [(2, GR), (3, AUX), (5, GOAL)]:
        curve(ax, lambda x, k=k: x * x - (k + 1) * x + 4, -2, 8, c=c, lw=2 if k == 5 else 1.3, label=f'k={k}')
    ax.legend(loc='upper left', fontsize=9, frameon=False)
    ax.text(3, -4, 'k > 3: שני שורשים חיוביים', color=GOAL, fontsize=9)


@fig('S10-04-y1')
def _():
    ax = axes((-3, 3), (-3, 3))
    ax.set_aspect('equal')
    curve(ax, lambda x: 2 * x + 1, -2, 1, label='$y=2x+1$'); curve(ax, lambda x: -x / 2 - 3, -3, 3, c=GOAL, label=r'$y=-\frac{1}{2}x-3$')
    X = (-1.6, -2.2); right(ax, P(*X), P(-1.6 + 1, -2.2 - 0.5), P(-1.6 + 0.5, -2.2 + 1), s=0.25, c=INK)
    ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S10-04-y2')
def _():
    ax = axes((-2, 6), (-6, 4))
    ax.set_aspect('equal')
    ax.plot([5, -1], [3, -5], color=GIVEN, lw=2)
    mark(ax, 5, 3, 'A(5,3)', c=GIVEN, d=(6, 0)); mark(ax, 2, -1, 'M(2,−1)', c=AUX, d=(8, 0)); mark(ax, -1, -5, 'B = ?', c=GOAL, d=(8, -4))
    ticks(ax, P(5, 3), P(2, -1), 1, c=AUX); ticks(ax, P(2, -1), P(-1, -5), 1, c=AUX)


@fig('S10-04-y3')
def _():
    ax = axes((-1, 7), (-1, 5))
    ax.set_aspect('equal')
    ax.fill([0, 6, 2], [0, 0, 4], color=GIVEN, alpha=0.08); ax.plot([0, 6, 2, 0], [0, 0, 4, 0], color=INK, lw=1.6)
    ax.plot([2, 2], [0, 4], color=AUX, ls='--', lw=1.4); ax.plot([0, 3], [0, 3], color=AUX, ls='--', lw=1.4)
    mark(ax, 2, 2, 'H(2,2)', c=GOAL, d=(8, -4))
    for p, s, d in [((0, 0), 'A', (-12, -10)), ((6, 0), 'B', (6, -10)), ((2, 4), 'C', (0, 8))]:
        mark(ax, *p, s, c=INK, d=d)


@fig('S10-04-y4')
def _():
    ax = axes((-0.5, 6.5), (-0.5, 7))
    ax.set_aspect('equal')
    ax.fill([1, 5, 3], [1, 1, 6], color=GIVEN, alpha=0.12); ax.plot([1, 5, 3, 1], [1, 1, 6, 1], color=INK, lw=1.6)
    ax.plot([3, 3], [1, 6], color=AUX, ls='--', lw=1.4)
    ax.text(3, 0.4, 'בסיס 4', ha='center', color=GIVEN, fontsize=9); ax.text(3.15, 3.4, 'גובה 5', color=AUX, fontsize=9)
    ax.text(0.2, 6.2, 'S = ½·4·5 = 10', color=GOAL, fontsize=10)


@fig('S10-05-y1')
def _():
    ax = axes((-2, 10), (-1, 12))
    ax.set_aspect('equal')
    t = np.linspace(0, 2 * np.pi, 300); ax.plot(4 + 5 * np.cos(t), 6 + 5 * np.sin(t), color=GOAL, lw=2)
    ax.plot([1, 7], [2, 10], color=GIVEN, lw=2)
    mark(ax, 1, 2, 'A', c=GIVEN, d=(-12, -6)); mark(ax, 7, 10, 'B', c=GIVEN, d=(6, 0)); mark(ax, 4, 6, '(4,6)', c=GOAL, d=(8, -6))


@fig('S10-05-y2')
def _():
    ax = axes((-6, 6), (-6, 6))
    ax.set_aspect('equal')
    r = math.sqrt(8); t = np.linspace(0, 2 * np.pi, 300); ax.plot(r * np.cos(t), r * np.sin(t), color=GIVEN, lw=2)
    for b, c in [(4, GOAL), (-4, GOAL), (1, GR)]:
        curve(ax, lambda x, b=b: x + b, -6, 6, c=c, lw=1.8 if c == GOAL else 1, ls='-' if c == GOAL else '--')
    mark(ax, -2, 2, None, c=GOAL); mark(ax, 2, -2, None, c=GOAL)
    ax.text(-5.6, 4.4, 'b = 4', color=GOAL, fontsize=9); ax.text(2.6, -5.2, 'b = −4', color=GOAL, fontsize=9)


@fig('S10-05-y3')
def _():
    ax = axes((-1.5, 1.5), (-0.3, 1.4), w=3.6, h=2.0, grid=False)
    ax.set_aspect('equal')
    t = np.linspace(0, np.pi, 200); ax.plot(np.cos(t), np.sin(t), color=GIVEN, lw=2)
    C = (math.cos(1.0), math.sin(1.0))
    ax.plot([-1, C[0], 1], [0, C[1], 0], color=GOAL, lw=1.8)
    right(ax, P(*C), P(-1, 0), P(1, 0), s=0.1, c=GOAL)
    mark(ax, -1, 0, '(−R,0)', c=INK, d=(-20, -14)); mark(ax, 1, 0, '(R,0)', c=INK, d=(-4, -14)); mark(ax, *C, '(x,y)', c=GOAL, d=(6, 4))
    ax.set_xticks([]); ax.set_yticks([])


@fig('S10-05-y4')
def _():
    ax = axes((-4, 8.5), (-4, 6))
    ax.set_aspect('equal')
    r = math.sqrt(20); t = np.linspace(0, 2 * np.pi, 300); ax.plot(1 + r * np.cos(t), 1 + r * np.sin(t), color=GIVEN, lw=2)
    O, Pp = np.array([1, 1]), np.array([7, 1]); al = math.acos(r / 6)
    T = O + r * np.array([math.cos(al), math.sin(al)])
    ax.plot([1, 7], [1, 1], color=AUX, lw=1.4, ls='--'); ax.plot([1, T[0]], [1, T[1]], color=AUX, lw=1.4)
    ax.plot([7, T[0]], [1, T[1]], color=GOAL, lw=2)
    mark(ax, 7, 1, 'P(7,1)', c=INK, d=(4, -12)); mark(ax, 1, 1, '(1,1)', c=INK, d=(-14, -12))
    ax.text(5.2, 2.6, '4', color=GOAL, fontsize=11); ax.text(1.8, 2.6, '√20', color=AUX, fontsize=9); ax.text(3.8, 0.4, '6', color=AUX, fontsize=9)


@fig('S10-06-y1')
def _():
    ax = canvas(3.4, 2.8)
    B, S = P(0, 0), P(3.0, 0); T = P(0, 3.0 * math.tan(math.radians(50)))
    seg(ax, B, T, c=GOAL, lw=4); seg(ax, B, S, c=GIVEN, lw=2); seg(ax, S, T, c=KEY, ls='--', lw=1.4)
    arc(ax, S, T, B, r=0.5, c=GIVEN, text='50°', tr=0.85, size=9)
    lab(ax, (B + S) / 2, '40', (0, -10), c=GIVEN); lab(ax, (B + T) / 2, 'h = ?', (-22, 0), c=GOAL)


@fig('S10-06-y2')
def _():
    ax = canvas(4.4, 2.0)
    for dx, ang, nm in ((0, 30, 'sin 30° = ½'), (2.4, 45, 'tan 45° = 1')):
        A = P(dx, 0); B = P(dx + 1.6, 0); C = P(dx + 1.6, 1.6 * math.tan(math.radians(ang)))
        poly(ax, (A, B, C)); right(ax, B, A, C, s=0.12)
        arc(ax, A, B, C, r=0.4, c=GIVEN, text=f'{ang}°', tr=0.7, size=8)
        lab(ax, P(dx + 0.8, -0.3), nm, c=GOAL, size=9)
    ax.plot([0, 4.2], [-0.5, -0.5], alpha=0)


@fig('S10-06-y3')
def _():
    ax = canvas(3.6, 2.0)
    B, C = P(-1.53, 0), P(1.53, 0); A = P(0, 1.0 * math.tan(math.radians(40)) * 1.53)
    H = P(0, 0)
    poly(ax, (A, B, C)); seg(ax, A, H, c=AUX, ls='--', lw=1.4); right(ax, H, C, A, s=0.1, c=AUX)
    arc(ax, B, C, A, r=0.45, c=GIVEN, text='40°', tr=0.75, size=9)
    lab(ax, (A + B) / 2, '10', (-10, 4), c=GIVEN); lab(ax, (A + H) / 2, '≈6.43', (18, 0), c=GOAL, size=9); lab(ax, (B + C) / 2, '≈15.32', (0, -10), c=GOAL, size=9)


@fig('S10-06-y4')
def _():
    ax = canvas(3.2, 2.2)
    A, C, B = P(0, 0), P(3, 0), P(3, 1.9)
    poly(ax, (A, C, B)); right(ax, C, A, B, s=0.15)
    arc(ax, A, C, B, r=0.55, c=GIVEN, text=r'$\alpha$', tr=0.85)
    arc(ax, B, A, C, r=0.4, c=GOAL, text=r'$90^\circ-\alpha$', tr=0.9, size=9)
    lab(ax, (A + C) / 2, 'a', (0, -10)); lab(ax, (C + B) / 2, 'b', (8, 0))
    lab(ax, P(1.0, 1.6), 'b/a · a/b = 1', c=GOAL, size=10)


@fig('S10-07-y1')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.6))
    rows = np.arange(1, 21); seats = 15 + 2 * (rows - 1)
    ax.barh(rows, seats, color=GIVEN, alpha=0.7); ax.barh(rows, (68 - seats), left=seats, color=GR, alpha=0.15)
    ax.invert_yaxis(); ax.set_xlabel('כיסאות בשורה', fontsize=9); ax.set_ylabel('שורה', fontsize=9)
    ax.text(40, 6, '15 + 53 = 68 לכל זוג שורות\n10 זוגות → 680', fontsize=9, color=GOAL); ax.tick_params(labelsize=8)


@fig('S10-07-y2')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.4))
    n = np.arange(1, 16); S = n * (2 * n + 1)
    ax.bar(n, S, color=[GOAL if k == 12 else GIVEN for k in n], alpha=0.8); ax.axhline(300, color=GOAL, ls='--', lw=1)
    ax.text(12, 312, '300', ha='center', color=GOAL, fontsize=9); ax.set_xticks(n); ax.tick_params(labelsize=8); ax.set_xlabel('n', fontsize=9)


@fig('S10-07-y3')
def _():
    f, ax = plt.subplots(figsize=(4.6, 1.6))
    ax.axis('off'); ax.set_xlim(-0.2, 1025); ax.set_ylim(-0.6, 1)
    x = 0
    for k in range(10):
        w = 2 ** k; ax.add_patch(_RX10((x, 0), w, 0.5, fc=[GIVEN, AUX][k % 2], alpha=0.45, ec='white'))
        x += w
    ax.add_patch(_RX10((x, 0), 1, 0.5, fc=GOAL, ec=GOAL))
    ax.text(1023, 0.7, '+1 → 1024 = 2¹⁰', ha='right', color=GOAL, fontsize=9); ax.text(500, -0.4, '1+2+4+…+512 = 1023', ha='center', fontsize=10)


@fig('S10-07-y4')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.4))
    for i, (seq, c) in enumerate([((2, 5, 8), GIVEN), ((3, 6, 12), GOAL)]):
        ax.plot([1, 2, 3], seq, 'o-', color=c, lw=2, label=['חשבונית 2, 5, 8 (+3)', 'אחרי +1, +1, +4: הנדסית 3, 6, 12 (×2)'][i])
    ax.set_xticks([1, 2, 3]); ax.legend(loc='upper left', fontsize=8, frameon=False); ax.tick_params(labelsize=8); ax.set_ylim(0, 15)


@fig('S10-08-y1')
def _():
    ax = axes((-0.5, 4), (-0.5, 10))
    curve(ax, lambda x: 3 * x, 0, 3.3)
    for x0 in (0.8, 2.0):
        ax.plot([x0, x0 + 1, x0 + 1], [3 * x0, 3 * x0, 3 * x0 + 3], color=GOAL, ls='--', lw=1.4)
        ax.text(x0 + 1.05, 3 * x0 + 1.2, '3', color=GOAL); ax.text(x0 + 0.45, 3 * x0 - 0.7, 'h', color=GOAL)
    ax.text(0.1, 8.5, 'השיפוע קבוע: 3', color=GOAL, fontsize=9)


@fig('S10-08-y2')
def _():
    ax = axes((-3, 3), (-12, 12))
    curve(ax, lambda x: x ** 3, -2.4, 2.4, label='$y=x^3$')
    curve(ax, lambda x: 12 * x - 16, 1.2, 2.9, c=GOAL, lw=1.6); curve(ax, lambda x: 12 * x + 16, -2.9, -1.2, c=GOAL, lw=1.6)
    mark(ax, 2, 8, '(2,8)', c=GOAL, d=(-36, 4)); mark(ax, -2, -8, '(−2,−8)', c=GOAL, d=(6, -4))
    ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S10-08-y3')
def _():
    ax = axes((-0.3, 4.5), (-5, 90))
    curve(ax, lambda t: 5 * t * t + 2 * t, 0, 4, label='$s(t)$')
    curve(ax, lambda t: 32 * (t - 3) + 51, 2, 4.2, c=GOAL, lw=1.6, label='שיפוע 32')
    mark(ax, 3, 51, '(3,51)', c=GOAL, d=(-48, 4))
    ax.set_xlabel('t (שניות)', fontsize=9); ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S10-08-y4')
def _():
    ax = axes((-1.5, 4), (-5, 10))
    curve(ax, lambda x: x * x, -1.5, 3.5, label='$y=x^2$')
    curve(ax, lambda x: 4 * x - 4, 0.3, 3.8, c=GOAL, lw=1.6, label='$y=4x-4$')
    mark(ax, 2, 4, '(2,4)', c=GOAL, d=(-36, 4))
    ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S10-09-y1')
def _():
    ax = axes((-0.5, 3), (-1, 8))
    curve(ax, lambda x: 2 * x ** 3 - 9 * x * x + 12 * x, -0.3, 2.9)
    mark(ax, 1, 5, 'max (1,5)', c=GOAL, d=(-20, 8)); mark(ax, 2, 4, 'min (2,4)', c=AUX, d=(0, -16))


@fig('S10-09-y2')
def _():
    ax = axes((-2.2, 2.2), (-12, 12))
    curve(ax, lambda x: x ** 3 + 3 * x, -2, 2, label='$f$')
    curve(ax, lambda x: 3 * x * x + 3, -1.6, 1.6, c=GOAL, lw=1.4, label="$f'=3x^2+3>0$")
    ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S10-09-y3')
def _():
    ax = axes((-0.5, 12.5), (-20, 280), w=4.6)
    curve(ax, lambda x: x * x * (12 - x), 0, 12)
    mark(ax, 8, 256, '8²·4 = 256', c=GOAL, d=(-28, 6)); ax.set_xlabel('x', fontsize=9)


@fig('S10-09-y4')
def _():
    ax = axes((-3.3, 3.3), (-15, 12))
    curve(ax, lambda x: x ** 4 - 8 * x * x + 3, -3.1, 3.1)
    mark(ax, -2, -13, '(−2,−13)', c=GOAL, d=(-24, -16)); mark(ax, 2, -13, '(2,−13)', c=GOAL, d=(-10, -16)); mark(ax, 0, 3, '(0,3)', c=AUX, d=(6, 4))


@fig('S10-10-y1')
def _():
    ax = canvas(3.6, 2.4)
    from matplotlib.patches import Ellipse
    ax.add_patch(Ellipse((-0.5, 0), 2.4, 2.0, fc=GIVEN, alpha=0.18, ec=GIVEN, lw=1.5))
    ax.add_patch(Ellipse((0.5, 0), 2.4, 2.0, fc=GOAL, alpha=0.18, ec=GOAL, lw=1.5))
    ax.set_xlim(-2.2, 2.2); ax.set_ylim(-1.4, 1.4)
    lab(ax, P(-1.1, 0), '0.3', size=11); lab(ax, P(0, 0), '0.2', size=12, c=KEY); lab(ax, P(1.1, 0), '0.2', size=11)
    lab(ax, P(-1.2, 1.2), 'A: 0.5', c=GIVEN, size=10); lab(ax, P(1.2, 1.2), 'B: 0.4', c=GOAL, size=10)
    lab(ax, P(0, -1.25), '0.2 = 0.5 · 0.4', c=KEY, size=10)


@fig('S10-10-y2')
def _():
    f, ax = plt.subplots(figsize=(4.6, 1.6))
    ax.axis('off'); ax.set_xlim(-0.5, 8); ax.set_ylim(-0.7, 1.0)
    for i in range(8):
        hits = [(i >> k) & 1 for k in range(3)]; p = np.prod([0.8 if h else 0.2 for h in hits])
        c = GR if sum(hits) == 0 else GOAL
        ax.add_patch(_RX10((i - 0.4, 0), 0.8, 0.6, fc=c, alpha=0.25, ec=c))
        ax.text(i, 0.3, ''.join('✓' if h else '✗' for h in hits), ha='center', va='center', fontsize=8)
    ax.text(3.5, -0.45, 'רק ✗✗✗ בלי פגיעה: 0.2³ = 0.008', ha='center', fontsize=9, color=GOAL)


@fig('S10-10-y3')
def _():
    ax = canvas(3.8, 2.4)
    from matplotlib.patches import Ellipse, Rectangle
    ax.add_patch(Rectangle((-2.1, -1.3), 4.2, 2.6, fc=KEY, alpha=0.12, ec=GR))
    ax.add_patch(Ellipse((-0.5, 0), 2.2, 1.8, fc='white', ec=GIVEN, lw=1.5)); ax.add_patch(Ellipse((0.5, 0), 2.2, 1.8, fc='white', ec=GOAL, lw=1.5))
    ax.add_patch(Ellipse((-0.5, 0), 2.2, 1.8, fc=GIVEN, alpha=0.18)); ax.add_patch(Ellipse((0.5, 0), 2.2, 1.8, fc=GOAL, alpha=0.18))
    ax.set_xlim(-2.2, 2.2); ax.set_ylim(-1.4, 1.4)
    lab(ax, P(-1.05, 0), '0.25', size=10); lab(ax, P(0, 0), '0.15', size=10); lab(ax, P(1.05, 0), '0.15', size=10)
    lab(ax, P(-1.2, 1.05), 'כדורגל 0.4', c=GIVEN, size=9); lab(ax, P(1.2, 1.05), 'כדורסל 0.3', c=GOAL, size=9)
    lab(ax, P(1.6, -1.1), '0.45', c=KEY, size=11)


@fig('S10-10-y4')
def _():
    f, ax = plt.subplots(figsize=(3.0, 3.0))
    for i in range(1, 7):
        for j in range(1, 7):
            a, b = i == 3, i + j == 7
            c = KEY if a and b else GIVEN if a else GOAL if b else '#f6f8fa'
            ax.add_patch(_RX10((i - 0.5, j - 0.5), 1, 1, fc=c, alpha=0.55 if c != '#f6f8fa' else 1, ec='white'))
    ax.set_xlim(0.5, 6.5); ax.set_ylim(0.5, 6.5); ax.set_aspect('equal')
    ax.set_xticks(range(1, 7)); ax.set_yticks(range(1, 7)); ax.tick_params(labelsize=8, length=0); ax.set_xlabel('הקובייה הראשונה', fontsize=9)
    for s in ax.spines.values():
        s.set_visible(False)
