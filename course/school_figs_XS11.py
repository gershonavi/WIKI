# Figures for the exercises, grade 11 (S11-xx-yN)
from matplotlib.patches import Rectangle as _RX11


@fig('S11-01-y1')
def _():
    ax = canvas(3.0, 2.6)
    n = 5
    for i in range(n):
        for j in range(n + 1):
            blue = j <= i
            ax.add_patch(_RX11((i, j), 1, 1, fc=GIVEN if blue else GOAL, alpha=0.35 if blue else 0.25, ec='white'))
    lab(ax, P(2.5, -0.4), 'n = 5', size=10); lab(ax, P(-0.5, 3), 'n+1', size=10)
    lab(ax, P(2.5, 6.5), '2·(1+…+n) = n(n+1)', c=GOAL, size=10)
    ax.set_xlim(-1.2, 5.4); ax.set_ylim(-0.9, 7.0)


@fig('S11-01-y2')
def _():
    ax = canvas(3.4, 2.6)
    x0 = 0
    for k in range(1, 5):
        for i in range(k):
            for j in range(k):
                ax.add_patch(_RX11((x0 + i, j), 1, 1, fc=[GIVEN, AUX, KEY, GOAL][k - 1], alpha=0.35, ec='white'))
        x0 += k + 0.5
    lab(ax, P(6.5, 4.8), '1+4+9+16 = 30 = 4·5·9/6', c=GOAL, size=10)
    ax.set_xlim(-0.3, 12.3); ax.set_ylim(-0.3, 5.4)


@fig('S11-01-y3')
def _():
    ax = canvas(4.2, 1.6)
    for i, n in enumerate((3, 4, 5)):
        xs = [n - 1, n, n + 1]
        for j, v in enumerate(xs):
            c = GOAL if v % 3 == 0 else GIVEN
            ax.add_patch(_RX11((i * 3.6 + j, 0), 0.9, 0.9, fc=c, alpha=0.3, ec=c))
            ax.text(i * 3.6 + j + 0.45, 0.45, str(v), ha='center', va='center', fontsize=11)
        ax.text(i * 3.6 + 1.4, -0.4, f'n = {n}', ha='center', fontsize=9)
    ax.text(5.4, 1.25, 'בכל שלושה עוקבים יש כפולה של 3', ha='center', color=GOAL, fontsize=9)
    ax.set_xlim(-0.2, 10.8); ax.set_ylim(-0.7, 1.5)


@fig('S11-01-y4')
def _():
    ax = canvas(4.0, 1.6)
    from matplotlib.patches import Ellipse
    ax.add_patch(Ellipse((0.6, 0.5), 1.5, 1.2, fc=GIVEN, alpha=0.15, ec=GIVEN)); ax.add_patch(Ellipse((1.9, 0.5), 1.5, 1.2, fc=GOAL, alpha=0.15, ec=GOAL))
    ax.scatter([0.4], [0.5], s=200, color=GIVEN); ax.scatter([2.1], [0.5], s=200, color=GOAL)
    ax.text(0.4, -0.35, 'הראשון', ha='center', fontsize=9, color=GIVEN); ax.text(2.1, -0.35, 'האחרון', ha='center', fontsize=9, color=GOAL)
    ax.text(3.4, 0.5, 'k+1 = 2:\nאין סוס משותף', fontsize=9, color=GOAL, va='center')
    ax.set_xlim(-0.3, 4.6); ax.set_ylim(-0.7, 1.3)


@fig('S11-02-y1')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.4))
    a = [8 * (-0.5) ** k for k in range(10)]; s = np.cumsum(a)
    ax.plot(range(1, 11), s, 'o-', color=GIVEN); ax.axhline(16 / 3, color=GOAL, ls='--', lw=1.2)
    ax.text(7, 6.0, '16/3', color=GOAL, fontsize=10); ax.set_xticks(range(1, 11)); ax.tick_params(labelsize=8); ax.set_xlabel('מספר איברים', fontsize=9)


@fig('S11-02-y2')
def _():
    f, ax = plt.subplots(figsize=(4.6, 1.4))
    ax.axis('off'); ax.set_xlim(-0.2, 12.4); ax.set_ylim(-0.5, 1)
    x = 0; w = 4
    for k in range(12):
        ax.add_patch(_RX11((x, 0), w, 0.5, fc=[GIVEN, AUX][k % 2], alpha=0.45, ec='white')); x += w; w *= 2 / 3
    ax.plot([12, 12], [-0.2, 0.7], color=GOAL, lw=2); ax.text(12, 0.8, '12', ha='center', color=GOAL)
    ax.text(2, -0.35, '4', ha='center'); ax.text(5.3, -0.35, '4·⅔', ha='center', fontsize=8)


@fig('S11-02-y3')
def _():
    ax = axes((-0.5, 2.5), (-0.5, 6))
    curve(ax, lambda x: 1 / (2 - x), 0, 1.84, label=r'$\frac{1}{2-x}$')
    ax.axvspan(0, 2, color=AUX, alpha=0.08); ax.axvline(2, color=GR, ls='--', lw=1)
    ax.text(0.05, 5.2, '0 < x < 2: מתכנס', color=AUX, fontsize=9); ax.legend(loc='upper center', fontsize=10, frameon=False)


@fig('S11-02-y4')
def _():
    ax = canvas(3.0, 3.0)
    def koch(p, q, n):
        if n == 0:
            return [p]
        d = (q - p) / 3; a = p + d; b = p + 2 * d
        c = a + np.array([d[0] * 0.5 - d[1] * math.sqrt(3) / 2, d[0] * math.sqrt(3) / 2 + d[1] * 0.5])
        return koch(p, a, n - 1) + koch(a, c, n - 1) + koch(c, b, n - 1) + koch(b, q, n - 1)
    V = [P(math.cos(math.radians(90 + 120 * k)), math.sin(math.radians(90 + 120 * k))) for k in range(3)]
    pts_ = []
    for i in range(3):
        pts_ += koch(V[i], V[(i + 1) % 3], 3)
    poly(ax, pts_, c=GIVEN, fill=GIVEN, alpha=0.15, lw=1)
    poly(ax, V, c=GOAL, lw=1.2, ls='--')
    lab(ax, P(0, -1.0), 'שטח סופי 8S/5', c=GOAL, size=10)


@fig('S11-03-y1')
def _():
    ax = canvas(3.8, 2.2)
    A = P(0, 0); B = P(10 / 3, 0); D = onc(A, 2.0, 60); C = B + D
    poly(ax, (A, B, C, D)); seg(ax, A, C, c=GOAL, lw=1.8); seg(ax, B, D, c=AUX, lw=1.8)
    arc(ax, A, B, D, r=0.4, c=GIVEN, text='60°', tr=0.7, size=9); arc(ax, B, C, A, r=0.35, c=GIVEN, text='120°', tr=0.65, size=8)
    lab(ax, (A + B) / 2, '10', (0, -10), c=GIVEN); lab(ax, (A + D) / 2, '6', (-8, 2), c=GIVEN)
    lab(ax, (A + C) / 2, '14', (0, 10), c=GOAL); lab(ax, (B + D) / 2, '2√19', (14, 6), c=AUX, size=9)


@fig('S11-03-y2')
def _():
    ax = canvas(3.0, 3.0)
    O = P(0, 0); R = 1.3
    circ(ax, O, R, c=AUX, ls='--', lw=1.2)
    B, C = onc(O, R, 210), onc(O, R, 330); A = onc(O, R, 120)
    poly(ax, (A, B, C)); seg(ax, B, C, c=GIVEN, lw=2.2); seg(ax, O, C, c=GOAL, lw=1.6)
    arc(ax, A, B, C, r=0.4, c=GIVEN, text='30°', tr=0.68, size=9)
    lab(ax, (B + C) / 2, '10', (0, -10), c=GIVEN); lab(ax, (O + C) / 2, 'R', (4, 8), c=GOAL)


@fig('S11-03-y3')
def _():
    ax = canvas(3.4, 2.6)
    H = P(0, 0); S1 = onc(H, 12 / 4, 10); S2 = onc(H, 9 / 4, 80)
    seg(ax, H, S1, c=GIVEN, lw=2); seg(ax, H, S2, c=GIVEN, lw=2); seg(ax, S1, S2, c=GOAL, lw=2, ls='--')
    arc(ax, H, S1, S2, r=0.5, c=GIVEN, text='70°', tr=0.8, size=9)
    lab(ax, (H + S1) / 2, '12', (0, -10), c=GIVEN); lab(ax, (H + S2) / 2, '9', (-8, 0), c=GIVEN); lab(ax, (S1 + S2) / 2, '≈ 12.3', (16, 8), c=GOAL)
    dot(ax, H); lab(ax, H, 'נמל', (-6, -12), size=9)


@fig('S11-03-y4')
def _():
    ax = canvas(4.4, 2.0)
    for dx, g, col, s in ((0, 70, GIVEN, 'γ < 90°: c² < a²+b²'), (2.5, 125, GOAL, 'γ > 90°: c² > a²+b²')):
        C = P(dx + (0.5 if g > 90 else 0), 0); A = C + P(1.6, 0); B = C + onc(P(0, 0), 1.2, g)
        poly(ax, (A, B, C)); seg(ax, A, B, c=col, lw=2)
        arc(ax, C, A, B, r=0.3, c=col, text=r'$\gamma$', tr=0.52)
        lab(ax, C + P(0.8, -0.3), s, c=col, size=8)
    ax.plot([0, 4.6], [-0.55, 1.3], alpha=0)


def _p3b(x, y, z, k=1.0):
    return P(k * (y - 0.45 * x), k * (z - 0.38 * x))


@fig('S11-04-y1')
def _():
    ax = canvas(3.0, 2.8)
    c = [(x, y, z) for x in (0, 1) for y in (0, 1) for z in (0, 1)]
    for a in c:
        for b in c:
            if sum(abs(i - j) for i, j in zip(a, b)) == 1 and a < b:
                seg(ax, _p3b(*a, 2), _p3b(*b, 2), c='#8c959f', lw=1)
    O = _p3b(0, 0, 0, 2); F = _p3b(1, 1, 0, 2); G = _p3b(1, 1, 1, 2)
    seg(ax, O, F, c=GIVEN, lw=2); seg(ax, F, G, c=AUX, lw=2); seg(ax, O, G, c=GOAL, lw=2)
    arc(ax, O, F, G, r=0.6, c=GOAL, text=r'$\theta$', tr=0.85)
    lab(ax, (O + F) / 2, r'$4\sqrt{2}$', (0, -11), c=GIVEN, size=9); lab(ax, (F + G) / 2, '4', (8, 0), c=AUX); lab(ax, (O + G) / 2, r'$4\sqrt{3}$', (-14, 6), c=GOAL, size=9)


@fig('S11-04-y2')
def _():
    ax = canvas(3.4, 2.2)
    B, T, E = P(0, 0), P(0, 2.0), P(-2.66, 0)
    seg(ax, B, T, c=GR, lw=4); seg(ax, E, B, c=GIVEN, lw=1.6); seg(ax, E, T, c=GOAL, lw=1.8, ls='--')
    arc(ax, E, B, T, r=0.6, c=GOAL, text=r'$\theta$', tr=0.85)
    lab(ax, (E + B) / 2, '16', (0, -10), c=GIVEN); lab(ax, (B + T) / 2, '12', (10, 0), c=GR); lab(ax, (E + T) / 2, '20', (-6, 10), c=GOAL)


@fig('S11-04-y3')
def _():
    ax = canvas(3.2, 2.8)
    a = 2.6
    V0 = np.array([0, 0, 0]); V1 = np.array([a, 0, 0]); V2 = np.array([a / 2, a * math.sqrt(3) / 2, 0])
    G = (V0 + V1 + V2) / 3; T = G + np.array([0, 0, a * math.sqrt(2 / 3)])
    pr = lambda v: P(v[0] + 0.35 * v[1], v[2] + 0.35 * v[1])
    for X, Y in ((V0, V1), (V1, V2), (V0, V2)):
        seg(ax, pr(X), pr(Y), c=INK if not (X is V0 and Y is V2) else GR, ls='-' if not (X is V0 and Y is V2) else '--', lw=1.4)
    for X in (V0, V1, V2):
        seg(ax, pr(T), pr(X), c=INK, lw=1.4)
    seg(ax, pr(T), pr(G), c=GOAL, lw=2, ls='--'); seg(ax, pr(G), pr(V0), c=AUX, lw=1.6)
    dot(ax, pr(G), c=AUX); lab(ax, (pr(T) + pr(G)) / 2, 'h', (8, 0), c=GOAL); lab(ax, (pr(G) + pr(V0)) / 2, 'a/√3', (-4, -11), c=AUX, size=9)


@fig('S11-05-y1')
def _():
    ax = axes((-4, 3), (-8, 6))
    for x in (np.linspace(-4, -1.15, 200), np.linspace(-0.85, 3, 200)):
        ax.plot(x, x * x / (x + 1), color=GIVEN, lw=2.2)
        ax.plot(x, (x * x + 2 * x) / (x + 1) ** 2, color=GOAL, lw=1.4)
    ax.axvline(-1, color=GR, ls='--', lw=1)
    mark(ax, 0, 0, None, c=GOAL); mark(ax, -2, -4, None, c=GOAL)
    ax.text(1.4, 2.3, '$f$', color=GIVEN, fontsize=12); ax.text(1.6, 0.4, "$f'$", color=GOAL, fontsize=12)


@fig('S11-05-y2')
def _():
    ax = axes((-0.2, 4.2), (-0.3, 8.5))
    curve(ax, lambda x: x ** 1.5, 0, 4, label=r'$x\sqrt{x}=x^{3/2}$')
    curve(ax, lambda x: 1.5 * np.sqrt(x), 0, 4, c=GOAL, lw=1.6, label=r'$\frac{3}{2}\sqrt{x}$')
    ax.legend(loc='upper left', fontsize=10, frameon=False)


@fig('S11-05-y3')
def _():
    ax = axes((-0.3, 5), (-0.3, 3))
    curve(ax, lambda x: 1 / x, 0.35, 5, label=r'$y=\frac{1}{x}$')
    curve(ax, lambda x: -x / 4 + 1, 0, 4.5, c=GOAL, lw=1.6, label=r'$y=-\frac{1}{4}x+1$')
    mark(ax, 2, 0.5, '(2,½)', c=GOAL, d=(4, 6)); ax.legend(loc='upper right', fontsize=10, frameon=False)


@fig('S11-05-y4')
def _():
    ax = axes((-1.4, 1.4), (-0.3, 1.4), w=3.4, h=2.0, grid=False)
    ax.set_aspect('equal')
    t = np.linspace(0, np.pi, 200); ax.plot(np.cos(t), np.sin(t), color=GIVEN, lw=2)
    x0 = 0.6; y0 = math.sqrt(1 - x0 * x0); m = -x0 / y0
    ax.plot([0, x0], [0, y0], color=AUX, lw=1.6)
    xs = np.linspace(x0 - 0.6, x0 + 0.5, 10); ax.plot(xs, y0 + m * (xs - x0), color=GOAL, lw=1.8)
    right(ax, P(x0, y0), P(0, 0), P(x0 + 0.3, y0 + 0.3 * m), s=0.1, c=INK)
    ax.set_xticks([-1, 1]); ax.set_yticks([1])


@fig('S11-06-y1')
def _():
    ax = axes((-6, 6), (-8, 10))
    for x in (np.linspace(-6, -2.1, 200), np.linspace(-1.9, 1.9, 200), np.linspace(2.1, 6, 200)):
        ax.plot(x, (3 * x * x + 1) / (x * x - 4), color=GIVEN, lw=2.2)
    ax.axvline(-2, color=GOAL, ls='--', lw=1.2); ax.axvline(2, color=GOAL, ls='--', lw=1.2); ax.axhline(3, color=AUX, ls='--', lw=1.2)
    ax.text(2.2, 9, 'x=2', color=GOAL, fontsize=9); ax.text(-3.4, 9, 'x=−2', color=GOAL, fontsize=9); ax.text(4.3, 3.4, 'y=3', color=AUX, fontsize=9)


@fig('S11-06-y2')
def _():
    ax = axes((-5, 9), (-10, 18))
    for x in (np.linspace(-5, 1.7, 200), np.linspace(2.3, 9, 200)):
        ax.plot(x, x * x / (x - 2), color=GIVEN, lw=2.2)
    curve(ax, lambda x: x + 2, -5, 9, c=AUX, lw=1.2, ls='--'); ax.axvline(2, color=GR, ls='--', lw=1)
    mark(ax, 0, 0, 'max (0,0)', c=GOAL, d=(-60, 6)); mark(ax, 4, 8, 'min (4,8)', c=GOAL, d=(6, -12))
    ax.text(6, 7.0, 'y=x+2', color=AUX, fontsize=9)


@fig('S11-06-y3')
def _():
    ax = axes((-5, 5), (-0.8, 0.8))
    curve(ax, lambda x: x / (x * x + 1), -5, 5, label=r'$\frac{x}{x^2+1}$ (a=0)')
    curve(ax, lambda x: (x + 0.5) / (x * x + 1), -5, 5, c=GR, lw=1, label='a=0.5')
    mark(ax, 1, 0.5, '(1,½)', c=GOAL, d=(6, 4)); ax.legend(loc='lower right', fontsize=9, frameon=False)


@fig('S11-07-y1')
def _():
    ax = axes((-1, 21), (-8, 115), w=4.6)
    curve(ax, lambda x: x * (20 - x), 0, 20)
    for x0, c in ((4, GR), (10, GOAL), (16, GR)):
        mark(ax, x0, x0 * (20 - x0), f'{x0}×{20 - x0}', c=c, d=(-14, 8))
    ax.set_xlabel('צלע אחת', fontsize=9)


@fig('S11-07-y2')
def _():
    ax = axes((0, 3), (-2, 30), w=4.0)
    V = 2 * math.pi
    curve(ax, lambda r: 2 * math.pi * r * r + 2 * V / r, 0.35, 2.9, label='A(r)')
    mark(ax, 1, 6 * math.pi, 'h = 2r', c=GOAL, d=(6, 6)); ax.set_xlabel('r', fontsize=9)
    ax.legend(loc='upper right', fontsize=9, frameon=False)


@fig('S11-07-y3')
def _():
    ax = axes((-1.5, 3.5), (-4, 20))
    curve(ax, lambda x: x ** 3 - 3 * x, -1.5, 3.3, c=GR, lw=1)
    curve(ax, lambda x: x ** 3 - 3 * x, 0, 3, lw=2.4)
    mark(ax, 3, 18, 'max 18 (בקצה)', c=GOAL, d=(-90, 0)); mark(ax, 1, -2, 'min −2', c=AUX, d=(6, -12)); mark(ax, 0, 0, '0', c=GIVEN, d=(-12, 6))
    ax.axvspan(0, 3, color=GIVEN, alpha=0.06)


@fig('S11-07-y4')
def _():
    ax = canvas(4.4, 1.8)
    A, Hh, B = P(0, 0), P(8 / 2, 0), P(8 / 2, 3 / 2); X = P((8 - 2.25) / 2, 0)
    seg(ax, P(-0.3, 0), P(4.5, 0), c=GR, lw=3); seg(ax, A, X, c=GIVEN, lw=2); seg(ax, X, B, c=AUX, lw=2); seg(ax, Hh, B, c=GR, ls=':')
    lab(ax, (A + X) / 2, 'הליכה 5.75 (5 קמ"ש)', (0, -11), c=GIVEN, size=8); lab(ax, (X + B) / 2, 'שחייה (3 קמ"ש)', (-30, 8), c=AUX, size=8)
    lab(ax, (X + Hh) / 2, '2.25', (0, -11), c=GOAL, size=9); lab(ax, (Hh + B) / 2, '3', (8, 0), size=9)
    pts(ax, A=(A, (-8, 6)), B=(B, (8, 4)))


@fig('S11-08-y1')
def _():
    ax = canvas(4.6, 2.6)
    ax.set_xlim(-0.3, 5.0); ax.set_ylim(-1.8, 1.8)
    R = P(0, 0)
    for N, name, p, c, kids in [(P(1.6, 0.9), 'ל', '5/8', GIVEN, [('ל', '4/7', '20/56'), ('ש', '3/7', '15/56')]),
                                (P(1.6, -0.9), 'ש', '3/8', INK, [('ל', '5/7', '15/56'), ('ש', '2/7', '6/56')])]:
        seg(ax, R, N - P(0.25, 0), c=c, lw=1.4); lab(ax, (R + N) / 2, p, (0, 9 if N[1] > 0 else -9), c=c, size=9)
        lab(ax, N, name, c=c, size=12)
        for j, (kn, kp, tot) in enumerate(kids):
            K = P(3.3, N[1] + (0.45 if j == 0 else -0.45))
            seg(ax, N + P(0.25, 0), K - P(0.3, 0), c=GR, lw=1.1)
            lab(ax, K, kn, size=12); lab(ax, (N + K) / 2, kp, (0, 8 if j == 0 else -8), c=GR, size=8)
            col = KEY if (name == 'ל' and kn == 'ל') else GOAL if kn == 'ש' else GR
            lab(ax, K + P(0.9, 0), tot, c=col, size=10)


@fig('S11-08-y2')
def _():
    from math import comb
    f, ax = plt.subplots(figsize=(4.4, 2.4))
    k = np.arange(6); p = [comb(5, i) * 0.7 ** i * 0.3 ** (5 - i) for i in k]
    ax.bar(k, p, color=[GOAL if i >= 4 else GIVEN for i in k], alpha=0.8)
    for i in (4, 5):
        ax.text(i, p[i] + 0.01, f'{p[i]:.3f}', ha='center', fontsize=8)
    ax.set_title('B(5, 0.7): P(X ≥ 4) ≈ 0.528', fontsize=9, color=GOAL); ax.set_xticks(k); ax.tick_params(labelsize=8)


@fig('S11-08-y3')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.2))
    ax.bar([0, 1], [60, 40], color=[GIVEN, AUX], alpha=0.3); ax.bar([0, 1], [1.2 * 5, 2.0 * 5], color=GOAL, alpha=0.85)
    ax.set_xticks([0, 1]); ax.set_xticklabels(["מפעל א' (60%)", "מפעל ב' (40%)"], fontsize=9)
    ax.text(0, 8, '1.2%', ha='center', color=GOAL, fontsize=9); ax.text(1, 12, '2%', ha='center', color=GOAL, fontsize=9)
    ax.set_title('פגומות (אדום, מוגדל ×5): 2 / 3.2 = 62.5% מ-ב׳', fontsize=9); ax.set_yticks([])


@fig('S11-09-y1')
def _():
    ax = axes((-6, 6), (-6, 6), w=3.2, h=3.2, grid=False)
    ax.set_aspect('equal')
    t = np.linspace(0, 2 * np.pi, 300); ax.plot(5 * np.cos(t), 5 * np.sin(t), color=GIVEN, lw=1.6)
    ax.plot(1.5 + 1.5 * np.cos(t), 1.5 * np.sin(t), color=GOAL, lw=2)
    for ang in (1.1, 2.3):
        d = np.array([math.cos(ang), math.sin(ang)]); X = np.array([3.0, 0]); b = 2 * X @ d; c = X @ X - 25
        s1, s2 = (-b - math.sqrt(b * b - 4 * c)) / 2, (-b + math.sqrt(b * b - 4 * c)) / 2
        A_, B_ = X + s1 * d, X + s2 * d; M = (A_ + B_) / 2
        ax.plot([A_[0], B_[0]], [A_[1], B_[1]], color=GR, lw=1); mark(ax, M[0], M[1], None, c=GOAL)
    mark(ax, 3, 0, '(3,0)', c=INK, d=(4, -12)); mark(ax, 0, 0, 'O', c=INK, d=(-10, -10)); ax.set_xticks([]); ax.set_yticks([])


@fig('S11-09-y2')
def _():
    ax = axes((-1.5, 1.5), (-0.5, 1.6))
    curve(ax, lambda x: x * x, -1.25, 1.25, label='$y=x^2$')
    ax.axhline(-0.25, color=AUX, ls='--', lw=1.2); mark(ax, 0, 0.25, 'F(0,¼)', c=GOAL, d=(6, -4))
    ax.text(0.5, -0.42, 'y = −¼', color=AUX, fontsize=9); ax.legend(loc='upper center', fontsize=9, frameon=False)


@fig('S11-09-y3')
def _():
    ax = axes((-0.5, 4.5), (-0.5, 4.5), w=3.0, h=3.0, grid=False)
    ax.set_aspect('equal')
    for th, c in ((0.4, GR), (0.8, GIVEN), (1.2, GR)):
        a, b = 4 * math.cos(th), 4 * math.sin(th)
        ax.plot([a, 0], [0, b], color=c, lw=2 if c == GIVEN else 1); mark(ax, a / 2, b / 2, None, c=GOAL)
    t = np.linspace(0, np.pi / 2, 100); ax.plot(2 * np.cos(t), 2 * np.sin(t), color=GOAL, lw=1.6, ls='--')
    ax.text(1.5, 2.1, 'r = 2', color=GOAL, fontsize=10)


@fig('S11-10-y1')
def _():
    ax = axes((-0.2, 4.6), (-0.2, 2.4))
    curve(ax, np.sqrt, 0, 4.5); x = np.linspace(1, 4, 100); ax.fill_between(x, 0, np.sqrt(x), color=GIVEN, alpha=0.25)
    ax.text(2.0, 0.6, '14/3', color=GIVEN, fontsize=12)


@fig('S11-10-y2')
def _():
    ax = axes((-0.3, 1.4), (-0.2, 1.4))
    ax.set_aspect('equal')
    curve(ax, lambda x: x * x, 0, 1.2, label='$y=x^2$'); curve(ax, lambda x: x, 0, 1.2, c=AUX, label='$y=x$')
    x = np.linspace(0, 1, 100); ax.fill_between(x, x * x, x, color=GOAL, alpha=0.3); ax.text(0.45, 0.35, '1/6', color=GOAL, fontsize=10)
    ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S11-10-y3')
def _():
    ax = axes((-1.5, 2.5), (-1.5, 2.5))
    curve(ax, lambda x: x, -1.3, 2.3)
    ax.fill_between([-1, 0], [-1, 0], 0, color=GOAL, alpha=0.3); ax.fill_between([0, 2], [0, 2], 0, color=GIVEN, alpha=0.3)
    ax.text(-0.85, -0.45, '−½', color=GOAL, fontsize=11); ax.text(1.2, 0.4, '+2', color=GIVEN, fontsize=11)
    ax.text(-1.4, 2.0, 'אינטגרל: 2 − ½ = 3/2\nשטח: 2 + ½ = 5/2', fontsize=9)


@fig('S11-10-y4')
def _():
    ax = axes((-1.3, 1.3), (-0.2, 1.3), w=3.6, h=2.2)
    curve(ax, lambda x: x * x, -1.2, 1.2)
    ax.plot([-1, -1, 1, 1], [1, 0, 0, 1], color=INK, lw=1); ax.axhline(1, color=AUX, lw=1.4, xmin=0.04, xmax=0.96)
    x = np.linspace(-1, 1, 200); ax.fill_between(x, x * x, 1, color=GOAL, alpha=0.3)
    ax.text(-0.2, 0.62, '4/3', color=GOAL, fontsize=12); ax.text(0.55, 0.08, '2/3', color=GR, fontsize=10)
