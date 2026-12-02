# Grade 10 lessons (S10-xx)

@fig('S10-01-a')
def _():  # vertex form shifts
    ax = axes((-3, 6), (-3, 7))
    curve(ax, lambda x: x * x, -2.6, 2.6, c=GR, lw=1.6, label='$y=x^2$')
    curve(ax, lambda x: (x - 2) ** 2 - 1, -0.6, 4.6, c=GIVEN, label='$y=(x-2)^2-1$')
    ax.annotate('', (2, -1), (0, 0), arrowprops=dict(arrowstyle='->', color=KEY, lw=1.6))
    mark(ax, 2, -1, '(2,−1)', c=GOAL, d=(8, -6))
    ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S10-01-b')
def _():  # sign of parabola
    ax = axes((-2, 5), (-5, 6))
    f = lambda x: x * x - 3 * x - 4 + 0 * x
    x = np.linspace(-1.8, 4.8, 400)
    y = (x + 1) * (x - 4) / 1.0
    ax.plot(x, y, color=GIVEN, lw=2.2)
    ax.fill_between(x, 0, y, where=y > 0, color=AUX, alpha=0.2)
    ax.fill_between(x, 0, y, where=y < 0, color=GOAL, alpha=0.2)
    ax.text(-1.6, 3, '+', color=AUX, fontsize=16); ax.text(4.4, 3, '+', color=AUX, fontsize=16); ax.text(1.4, -3, '−', color=GOAL, fontsize=18)
    mark(ax, -1, 0, '−1', c=INK, d=(-14, 6)); mark(ax, 4, 0, '4', c=INK, d=(4, 6))


@fig('S10-02-a')
def _():  # absolute value inequality
    ax = axes((-4, 6), (-1, 6))
    curve(ax, lambda x: np.abs(x - 1), -4, 6, c=GIVEN, label='$y=|x-1|$')
    ax.axhline(3, color=GOAL, lw=1.6, ls='--', label='$y=3$')
    ax.plot([-2, 4], [0, 0], color=KEY, lw=6, alpha=0.5, solid_capstyle='butt')
    mark(ax, -2, 3, '', c=GOAL); mark(ax, 4, 3, '', c=GOAL)
    ax.text(0.2, -0.75, '$-2<x<4$', color=KEY, fontsize=10)
    ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S10-03-a')
def _():  # parameter family
    ax = axes((-3, 3), (-3, 5))
    for k, c in ((-2, GIVEN), (0, KEY), (2, GOAL)):
        curve(ax, lambda x, k=k: x * x + k, -2.6, 2.6, c=c, lw=1.8, label='$y=x^2$' if k == 0 else f'$y=x^2{k:+d}$')
    ax.legend(loc='upper center', fontsize=8, frameon=False, ncol=3)


@fig('S10-04-a')
def _():  # distance, midpoint, perpendicular
    ax = axes((-1, 7), (-1, 6))
    A, B = P(1, 1), P(5, 4)
    M = (A + B) / 2
    ax.plot([A[0], B[0]], [A[1], B[1]], color=GIVEN, lw=2.2)
    ax.plot([A[0], B[0], B[0]], [A[1], A[1], B[1]], color=KEY, ls='--', lw=1.3)
    ax.text(3, 0.6, '4', color=KEY); ax.text(5.15, 2.4, '3', color=KEY); ax.text(2.4, 2.9, '5', color=GIVEN, fontsize=12)
    x = np.linspace(1.5, 4.5, 50)
    ax.plot(x, M[1] - 4 / 3 * (x - M[0]), color=GOAL, lw=1.6)
    for p, s, d in ((A, 'A(1,1)', (-6, -14)), (B, 'B(5,4)', (6, 4)), (M, 'M(3,2.5)', (-56, 6))):
        mark(ax, p[0], p[1], s, c=INK, d=d)


@fig('S10-05-a')
def _():  # circle with tangent
    ax = axes((-2, 7), (-2, 6))
    ax.set_aspect('equal')
    O, R = P(2, 2), math.sqrt(10)
    th = np.linspace(0, 2 * np.pi, 300)
    ax.plot(O[0] + R * np.cos(th), O[1] + R * np.sin(th), color=GIVEN, lw=2)
    T = P(5, 3)
    ax.plot([O[0], T[0]], [O[1], T[1]], color=AUX, ls='--')
    x = np.linspace(3.2, 6.8, 50)
    ax.plot(x, 3 - 3 * (x - 5), color=GOAL, lw=1.8)
    mark(ax, 2, 2, 'O(2,2)', c=INK, d=(-50, -4)); mark(ax, 5, 3, 'T(5,3)', c=GOAL, d=(6, 2))


@fig('S10-06-a')
def _():  # trig ratios in right triangle
    ax = canvas(4.2, 2.6)
    A, C, B = P(0, 0), P(3.6, 0), P(3.6, 2.1)
    poly(ax, (A, C, B), fill=GIVEN, alpha=0.05)
    right(ax, C, B, A)
    arc(ax, A, C, B, r=0.6, c=GOAL, text=r'$\alpha$', tr=0.95)
    seg(ax, C, B, c=GOAL, lw=2.6); seg(ax, A, C, c=KEY, lw=2.6); seg(ax, A, B, c=GIVEN, lw=2.6)
    lab(ax, (C + B) / 2, 'opposite', (34, 0), c=GOAL, size=10)
    lab(ax, (A + C) / 2, 'adjacent', (0, -11), c=KEY, size=10)
    lab(ax, (A + B) / 2, 'hypotenuse', (-28, 12), c=GIVEN, size=10)


@fig('S10-07-a')
def _():  # arithmetic vs geometric
    f, ax = plt.subplots(figsize=(5.0, 2.8))
    n = np.arange(1, 9)
    ax.bar(n - 0.18, 3 + 4 * (n - 1), width=0.36, color=GIVEN, label='arithmetic: 3, 7, 11, ... (d=4)')
    ax.bar(n + 0.18, 2 ** (n - 1), width=0.36, color=GOAL, label='geometric: 1, 2, 4, ... (q=2)')
    ax.legend(fontsize=8, frameon=False); ax.set_xticks(n); ax.tick_params(labelsize=9)


@fig('S10-08-a')
def _():  # secants to tangent
    ax = axes((-0.5, 3.5), (-0.5, 9))
    f = lambda x: x * x
    curve(ax, f, -0.3, 3, c=GIVEN, label='$y=x^2$')
    x0 = 1
    for h, a in ((1.5, 0.35), (0.8, 0.55), (0.3, 0.8)):
        m = (f(x0 + h) - f(x0)) / h
        x = np.linspace(0, 3, 10)
        ax.plot(x, f(x0) + m * (x - x0), color=KEY, lw=1.2, alpha=a)
        mark(ax, x0 + h, f(x0 + h), '', c=KEY)
    x = np.linspace(0, 3, 10)
    ax.plot(x, 1 + 2 * (x - 1), color=GOAL, lw=2.2, label="tangent, slope $f'(1)=2$")
    mark(ax, 1, 1, '(1,1)', c=GOAL, d=(8, -10))
    ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S10-09-a')
def _():  # cubic investigation
    ax = axes((-2.5, 3.5), (-6, 6))
    f = lambda x: x ** 3 - 3 * x
    curve(ax, f, -2.3, 2.4, c=GIVEN, label='$y=x^3-3x$')
    mark(ax, -1, 2, 'max (−1,2)', c=GOAL, d=(-30, 8)); mark(ax, 1, -2, 'min (1,−2)', c=AUX, d=(6, -12))
    ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S10-09-b')
def _():  # open box
    ax = canvas(3.2, 3.2)
    L, x = 3.0, 0.6
    poly(ax, (P(0, 0), P(L, 0), P(L, L), P(0, L)))
    for (cx, cy) in ((0, 0), (L - x, 0), (0, L - x), (L - x, L - x)):
        poly(ax, (P(cx, cy), P(cx + x, cy), P(cx + x, cy + x), P(cx, cy + x)), c=GOAL, fill=GOAL, alpha=0.25, lw=1.2)
    poly(ax, (P(x, x), P(L - x, x), P(L - x, L - x), P(x, L - x)), c=AUX, ls='--', lw=1.2)
    lab(ax, P(x / 2, 0), '$x$', (0, -10), c=GOAL); lab(ax, P(L / 2, L), '$30$', (0, 10))
    lab(ax, P(L / 2, L / 2), '$30-2x$', c=AUX)


@fig('S10-10-a')
def _():  # tree for test
    ax = canvas(5.0, 2.8)
    R = P(0, 0)
    S, H = P(1.8, 0.9), P(1.8, -0.9)
    seg(ax, R, S, c=GOAL); seg(ax, R, H, c=GIVEN)
    lab(ax, (R + S) / 2, '0.01', (-6, 9), c=GOAL); lab(ax, (R + H) / 2, '0.99', (-6, -9), c=GIVEN)
    dot(ax, S); dot(ax, H); dot(ax, R)
    lab(ax, S, 'sick', (0, 10)); lab(ax, H, 'healthy', (0, -10))
    for base, (p1, p2), c in ((S, ('0.95', '0.05'), GOAL), (H, ('0.03', '0.97'), GIVEN)):
        for dy, pr, out in ((0.45, p1, '+'), (-0.45, p2, '−')):
            t = base + P(1.8, dy)
            seg(ax, base, t, c=c)
            lab(ax, (base + t) / 2, pr, (0, 8 if dy > 0 else -8), c=c, size=9)
            lab(ax, t, f'test {out}', (22, 0), size=9)
