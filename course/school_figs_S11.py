# Grade 11 lessons (S11-xx)

@fig('S11-01-a')
def _():  # 1+3+5+...=n^2 as L-shapes
    ax = canvas(3.0, 3.0)
    cols = [GIVEN, GOAL, KEY, AUX, '#8250df']
    for k in range(5):
        c = cols[k]
        for i in range(k + 1):
            for (x, y) in ((i, k), (k, i)):
                poly(ax, (P(x, y), P(x + 1, y), P(x + 1, y + 1), P(x, y + 1)), c='white', fill=c, alpha=0.55, lw=1)
    for k in range(5):
        lab(ax, P(k + 0.5, -0.1), f'${2 * k + 1}$', (0, -8), c=cols[k], size=10)


@fig('S11-02-a')
def _():  # 1/2+1/4+... = 1
    ax = canvas(3.4, 3.4)
    x0, y0, w, h = 0, 0, 2.0, 2.0
    poly(ax, (P(0, 0), P(2, 0), P(2, 2), P(0, 2)))
    cols = [GIVEN, GOAL, KEY, AUX, '#8250df', GIVEN, GOAL]
    for k in range(7):
        if k % 2 == 0:
            r = (P(x0, y0), P(x0 + w / 2, y0), P(x0 + w / 2, y0 + h), P(x0, y0 + h)); x0 += w / 2; w /= 2
        else:
            r = (P(x0, y0), P(x0 + w, y0), P(x0 + w, y0 + h / 2), P(x0, y0 + h / 2)); y0 += h / 2; h /= 2
        poly(ax, r, c='white', fill=cols[k], alpha=0.5, lw=1)
        if k < 4:
            cx = sum(p[0] for p in r) / 4; cy = sum(p[1] for p in r) / 4
            lab(ax, P(cx, cy), f'$1/{2 ** (k + 1)}$', size=10)


@fig('S11-03-a')
def _():  # law of sines with circumcircle
    ax = canvas(3.6, 3.6)
    O = P(0, 0); R = 1.6
    circ(ax, O, R, c=AUX, ls='--', lw=1.2)
    A, B, C = onc(O, R, 115), onc(O, R, 215), onc(O, R, 330)
    poly(ax, (A, B, C))
    D = onc(O, R, 35)   # B diametrically opposite? use diameter from B
    Bp = onc(O, R, 35)
    seg(ax, B, Bp, c=GOAL, ls='--', lw=1.4)
    seg(ax, Bp, C, c=GOAL, ls='--', lw=1.4)
    right(ax, C, B, Bp, s=0.15, c=GOAL)
    arc(ax, A, B, C, r=0.35, c=GIVEN, text=r'$\alpha$', tr=0.6)
    arc(ax, Bp, B, C, r=0.35, c=GIVEN, text=r'$\alpha$', tr=0.6)
    pts(ax, A=(A, (-6, 9)), B=(B, (-9, -4)), C=(C, (8, -6)), **{"D": (Bp, (8, 6))})
    lab(ax, (B + C) / 2, '$a$', (0, -10), c=GIVEN); lab(ax, O, '$2R$', (-14, 12), c=GOAL)


@fig('S11-03-b')
def _():  # law of cosines
    ax = canvas(4.4, 2.6)
    C, B = P(0, 0), P(4, 0)
    A = P(1.2, 2.0)
    H = P(1.2, 0)
    poly(ax, (A, B, C)); seg(ax, A, H, c=AUX, ls='--'); right(ax, H, B, A, s=0.15, c=AUX)
    arc(ax, C, B, A, r=0.45, c=GIVEN, text=r'$\gamma$', tr=0.75)
    lab(ax, (C + A) / 2, '$b$', (-8, 4)); lab(ax, (A + B) / 2, '$c$', (8, 6), c=GOAL); lab(ax, (C + B) / 2, '$a$', (0, -10))
    lab(ax, (C + H) / 2, r'$b\cos\gamma$', (0, -22), c=AUX, size=9); lab(ax, (A + H) / 2, r'$b\sin\gamma$', (24, 0), c=AUX, size=9)
    pts(ax, A=(A, (0, 10)), B=(B, (8, -8)), C=(C, (-8, -8)), H=(H, (0, 9)))


@fig('S11-04-a')
def _():  # box diagonal angle with base
    ax = canvas(4.2, 3.0)
    ox, oy = 0.7, 0.45
    a, b, c = 3.0, 1.6, 1.6
    def p3(x, y, z):
        return P(x + ox * y / b, z + oy * y / b)
    V = {k: p3(*k) for k in [(0,0,0),(a,0,0),(a,b,0),(0,b,0),(0,0,c),(a,0,c),(a,b,c),(0,b,c)]}
    edges = [((0,0,0),(a,0,0)),((a,0,0),(a,b,0)),((a,b,0),(0,b,0)),((0,b,0),(0,0,0)),((0,0,c),(a,0,c)),((a,0,c),(a,b,c)),((a,b,c),(0,b,c)),((0,b,c),(0,0,c)),((0,0,0),(0,0,c)),((a,0,0),(a,0,c)),((a,b,0),(a,b,c)),((0,b,0),(0,b,c))]
    hidden = {((a,b,0),(0,b,0)),((0,b,0),(0,0,0)),((0,b,0),(0,b,c))}
    for e in edges:
        seg(ax, V[e[0]], V[e[1]], c=GR if e in hidden else INK, ls='--' if e in hidden else '-', lw=1.4)
    A_, G_ = V[(0,0,0)], V[(a,b,c)]
    F_ = V[(a,b,0)]
    seg(ax, A_, G_, c=GOAL, lw=2.2); seg(ax, A_, F_, c=GIVEN, lw=2.0, ls='--'); seg(ax, F_, G_, c=AUX, lw=2.0)
    arc(ax, A_, F_, G_, r=0.6, c=GOAL, text=r'$\theta$', tr=0.95)
    lab(ax, (V[(0,0,0)] + V[(a,0,0)]) / 2, '$a$', (0, -10)); lab(ax, (V[(a,0,0)] + V[(a,b,0)]) / 2, '$b$', (10, -4)); lab(ax, (V[(a,0,0)] + V[(a,0,c)]) / 2, '$c$', (8, 0))


@fig('S11-05-a')
def _():  # sqrt and tangent
    ax = axes((-0.5, 9), (-0.5, 4))
    curve(ax, np.sqrt, 0, 9, c=GIVEN, label=r'$y=\sqrt{x}$')
    x = np.linspace(0, 9, 10)
    ax.plot(x, 2 + 0.25 * (x - 4), color=GOAL, lw=1.6, label=r'tangent at $x=4$, slope $\frac{1}{4}$')
    mark(ax, 4, 2, '(4,2)', c=GOAL, d=(6, -14))
    ax.legend(loc='lower right', fontsize=9, frameon=False)


@fig('S11-06-a')
def _():  # rational function with asymptotes
    ax = axes((-4, 6), (-5, 9))
    for x in (np.linspace(-4, 0.85, 200), np.linspace(1.15, 6, 200)):
        ax.plot(x, 2 * x / (x - 1), color=GIVEN, lw=2.2)
    ax.axvline(1, color=GOAL, ls='--', lw=1.2); ax.axhline(2, color=AUX, ls='--', lw=1.2)
    ax.text(1.15, 8.2, '$x=1$', color=GOAL, fontsize=10); ax.text(4.5, 2.4, '$y=2$', color=AUX, fontsize=10)
    ax.text(2.5, 6, r'$y=\frac{2x}{x-1}$', color=GIVEN, fontsize=12)


@fig('S11-06-b')
def _():  # x + 1/x
    ax = axes((-4, 4), (-6, 6))
    for x in (np.linspace(-4, -0.18, 200), np.linspace(0.18, 4, 200)):
        ax.plot(x, x + 1 / x, color=GIVEN, lw=2.2)
    curve(ax, lambda x: x, -4, 4, c=AUX, lw=1.2, ls='--')
    mark(ax, 1, 2, 'min (1,2)', c=AUX, d=(6, -12)); mark(ax, -1, -2, 'max (−1,−2)', c=GOAL, d=(-70, 6))
    ax.text(2.4, 1.6, '$y=x$', color=AUX, fontsize=10)


@fig('S11-07-a')
def _():  # rectangle under parabola
    ax = axes((-3.5, 3.5), (-0.5, 10))
    curve(ax, lambda x: 9 - x * x, -3, 3, c=GIVEN, label='$y=9-x^2$')
    x0 = math.sqrt(3)
    ax.fill_between([-x0, x0], 0, 9 - 3, color=GOAL, alpha=0.2)
    ax.plot([-x0, -x0, x0, x0], [0, 6, 6, 0], color=GOAL, lw=1.8)
    mark(ax, x0, 6, r'$(x,\,9-x^2)$', c=GOAL, d=(6, 4))
    ax.legend(loc='upper right', fontsize=9, frameon=False)


@fig('S11-08-a')
def _():  # binomial distribution
    from math import comb
    f, ax = plt.subplots(figsize=(5.0, 2.6))
    n, p = 10, 0.3
    k = np.arange(n + 1)
    pr = [comb(n, i) * p ** i * (1 - p) ** (n - i) for i in k]
    ax.bar(k, pr, color=[GOAL if i == 3 else GIVEN for i in k], alpha=0.8)
    ax.set_xticks(k); ax.tick_params(labelsize=9); ax.set_title('B(10, 0.3)', fontsize=10)


@fig('S11-09-a')
def _():  # ellipse with foci
    ax = axes((-6, 6), (-4, 4), grid=False)
    ax.set_aspect('equal')
    a, b = 5, 3
    c = 4
    t = np.linspace(0, 2 * np.pi, 400)
    ax.plot(a * np.cos(t), b * np.sin(t), color=GIVEN, lw=2.2)
    Pt = P(a * math.cos(1.1), b * math.sin(1.1))
    for F in (P(-c, 0), P(c, 0)):
        ax.plot([F[0], Pt[0]], [F[1], Pt[1]], color=GOAL, lw=1.6)
        mark(ax, F[0], F[1], '', c=KEY)
    ax.text(-4.3, -0.8, '$F_1$', color=KEY); ax.text(3.9, -0.8, '$F_2$', color=KEY)
    mark(ax, Pt[0], Pt[1], 'P', c=GOAL, d=(6, 4))
    ax.text(-2.2, 3.4, r'$PF_1+PF_2=2a$', color=GOAL, fontsize=10)


@fig('S11-09-b')
def _():  # parabola focus-directrix
    ax = axes((-4, 4), (-1.5, 5), grid=False)
    ax.set_aspect('equal')
    pp = 1.0
    curve(ax, lambda x: x * x / (4 * pp), -4, 4, c=GIVEN)
    ax.axhline(-pp, color=AUX, ls='--', lw=1.4)
    F = P(0, pp)
    X = 2.6
    Pt = P(X, X * X / 4)
    ax.plot([F[0], Pt[0]], [F[1], Pt[1]], color=GOAL, lw=1.6)
    ax.plot([Pt[0], Pt[0]], [Pt[1], -pp], color=GOAL, lw=1.6)
    mark(ax, 0, pp, 'F', c=KEY, d=(-14, 4)); mark(ax, Pt[0], Pt[1], 'P', c=GOAL, d=(6, 0))
    ax.text(-3.8, -1.35, 'directrix', color=AUX, fontsize=9)


@fig('S11-10-a')
def _():  # riemann sums
    ax = axes((-0.3, 2.4), (-0.3, 4.6))
    f = lambda x: x * x
    curve(ax, f, 0, 2.2, c=GIVEN, label='$y=x^2$')
    n = 8
    xs = np.linspace(0, 2, n + 1)
    for i in range(n):
        ax.add_patch(plt.Rectangle((xs[i], 0), xs[1] - xs[0], f(xs[i + 1]), facecolor=GOAL, alpha=0.18, edgecolor=GOAL, lw=0.8))
    ax.fill_between(np.linspace(0, 2, 100), 0, f(np.linspace(0, 2, 100)), color=GIVEN, alpha=0.18)
    ax.text(1.25, 3.6, r'$\int_0^2 x^2\,dx=\frac{8}{3}$', color=GIVEN, fontsize=11)


@fig('S11-10-b')
def _():  # area between curves
    ax = axes((-1, 3.5), (-1, 5))
    x = np.linspace(0, 3, 200)
    curve(ax, lambda x: 3 * x - x * x + 0 * x, -0.5, 3.5, c=GIVEN, label='$y=3x-x^2$')
    curve(ax, lambda x: x * 0 + 0.5 * x, -0.5, 3.5, c=GOAL, label='$y=x/2$')
    xx = np.linspace(0, 2.5, 200)
    ax.fill_between(xx, xx / 2, 3 * xx - xx * xx, color=KEY, alpha=0.25)
    ax.legend(loc='upper right', fontsize=9, frameon=False)
