# Figures for the solved examples, grade 12 (S12-xx-eN)


def _v(ax, A, B, c=INK, lw=2.0, ls='-'):
    ax.plot([A[0], B[0]], [A[1], B[1]], alpha=0)
    ax.annotate('', B, A, arrowprops=dict(arrowstyle='-|>', color=c, lw=lw, ls=ls, mutation_scale=14), zorder=4)


def _p3(x, y, z, k=1.0):
    return P(k * (y - 0.45 * x), k * (z - 0.38 * x))


def _axes3(ax, L=(3.4, 3.4, 3.4)):
    O = _p3(0, 0, 0)
    for v, s in zip([(L[0], 0, 0), (0, L[1], 0), (0, 0, L[2])], 'xyz'):
        E = _p3(*v)
        _v(ax, O, E, c=GR, lw=1.0)
        lab(ax, E, s, (6, 4), c=GR, size=10)


@fig('S12-01-e1')
def _():
    ax = canvas(3.4, 3.0)
    _axes3(ax, (2.8, 2.8, 2.8))
    O = _p3(0, 0, 0); U = _p3(1, 2, 2); V = _p3(2, -1, 2)
    _v(ax, O, U, c=GIVEN); _v(ax, O, V, c=GOAL)
    for Q, c in [((1, 2, 2), GIVEN), ((2, -1, 2), GOAL)]:
        ax.plot(*zip(_p3(Q[0], Q[1], 0), _p3(*Q)), color=c, ls=':', lw=1)
        ax.plot(*zip(_p3(0, 0, 0), _p3(Q[0], Q[1], 0)), color=c, ls=':', lw=0.8)
    lab(ax, U, '(1,2,2)', (14, 6), c=GIVEN, size=9); lab(ax, V, '(2,−1,2)', (-24, 6), c=GOAL, size=9)
    lab(ax, (U + V) / 2, r'$\theta\approx 63.6^{\circ}$', (0, 16), c=INK, size=10)


@fig('S12-01-e2')
def _():
    ax = canvas(3.6, 2.6)
    A = P(0, 0); u = P(2.4, 0); v = P(2.4 * math.cos(1.0), 2.4 * math.sin(1.0))
    poly(ax, (A, A + u, A + u + v, A + v), c=INK, fill=GIVEN, alpha=0.06)
    _v(ax, A, A + u, c=GIVEN); _v(ax, A, A + v, c=AUX)
    _v(ax, A, A + u + v, c=GOAL, lw=1.6); _v(ax, A + u, A + v, c=KEY, lw=1.6)
    Mi = (u + v) / 2
    right(ax, Mi, A + u + v, A + v, s=0.16, c=INK)
    lab(ax, u / 2, r'$\mathbf{u}$', (0, -10), c=GIVEN); lab(ax, v / 2, r'$\mathbf{v}$', (-10, 4), c=AUX)
    lab(ax, (A + u + v) * 0.75, r'$\mathbf{u}+\mathbf{v}$', (-6, 12), c=GOAL, size=10)
    lab(ax, A + u + (v - u) * 0.25, r'$\mathbf{v}-\mathbf{u}$', (22, 4), c=KEY, size=10)


@fig('S12-01-e3')
def _():
    ax = canvas(3.6, 2.6)
    A, B, C = P(0, 0), P(4, 0), P(1.3, 2.6)
    poly(ax, (A, B, C))
    G = (A + B + C) / 3
    for X, Y, Z in [(A, B, C), (B, C, A), (C, A, B)]:
        seg(ax, X, (Y + Z) / 2, c=AUX, ls='--', lw=1.3)
        dot(ax, (Y + Z) / 2, c=AUX)
    dot(ax, G, c=GOAL)
    lab(ax, G, 'G', (8, 8), c=GOAL, size=11); lab(ax, P(2.6, -0.5), r'$G=\frac{A+B+C}{3}$', c=GOAL, size=11)
    lab(ax, (A + G) / 2, '2', (-4, 8), c=GOAL, size=9); lab(ax, (G + (B + C) / 2) / 2, '1', (0, 8), c=GOAL, size=9)
    pts(ax, A=(A, (-8, -6)), B=(B, (8, -6)), C=(C, (0, 9)))


@fig('S12-02-e1')
def _():
    ax = canvas(3.4, 3.0)
    k = 0.9
    O = _p3(0, 0, 0, k)
    for v, s in zip([(2.0, 0, 0), (0, 3.0, 0), (0, 0, 3.8)], 'xyz'):
        E = _p3(*v, k); _v(ax, O, E, c=GR, lw=1.0); lab(ax, E, s, (6, 4), c=GR, size=10)
    A, B, C = _p3(1, 0, 0, k), _p3(0, 2, 0, k), _p3(0, 0, 3, k)
    poly(ax, (A, B, C), c=GIVEN, fill=GIVEN, alpha=0.2)
    for Q, s, d in [(A, '1', (-10, -6)), (B, '2', (4, -10)), (C, '3', (-10, 0))]:
        dot(ax, Q, c=GOAL); lab(ax, Q, s, d, c=GOAL, size=10)
    lab(ax, (A + B + C) / 3, '6x+3y+2z=6', (34, 22), c=GIVEN, size=9)


@fig('S12-02-e2')
def _():
    ax = canvas(3.6, 3.2)
    k = 0.42
    O = _p3(0, 0, 0, k)
    for v, s in zip([(9, 0, 0), (0, 9, 0), (0, 0, 9)], 'xyz'):
        E = _p3(*v, k); _v(ax, O, E, c=GR, lw=1.0); lab(ax, E, s, (6, 4), c=GR, size=10)
    poly(ax, (_p3(8, 0, 0, k), _p3(0, 8, 0, k), _p3(0, 0, 8, k)), c=GIVEN, fill=GIVEN, alpha=0.15)
    S0, X = _p3(1, 1, 0, k), _p3(3, 1, 4, k)
    seg(ax, S0, X, c=GOAL, lw=2); seg(ax, X, _p3(3.8, 1, 5.6, k), c=GOAL, lw=2, ls='--')
    dot(ax, S0, c=GOAL); dot(ax, X, c=KEY)
    lab(ax, S0, '(1,1,0)', (-4, -10), c=GOAL, size=9); lab(ax, X, '(3,1,4)', (28, 0), c=KEY, size=9)
    lab(ax, _p3(0, 5, 3, k), 'x+y+z=8', (16, 0), c=GIVEN, size=9)


@fig('S12-02-e3')
def _():
    ax = canvas(3.4, 3.0)
    k = 1.2
    cube = [(x, y, z) for x in (0, 1) for y in (0, 1) for z in (0, 1)]
    for a in cube:
        for b in cube:
            if sum(abs(i - j) for i, j in zip(a, b)) == 1 and a < b:
                seg(ax, _p3(*a, k), _p3(*b, k), c='#d0d7de', lw=1)
    seg(ax, _p3(-0.3, -0.3, 0, k), _p3(1.3, 1.3, 0, k), c=GIVEN, lw=2.2)
    seg(ax, _p3(1, -0.3, 0.7, k), _p3(1, 1.3, 2.3, k), c=GOAL, lw=2.2)
    lab(ax, _p3(1.3, 1.3, 0, k), r'$t(1,1,0)$', (24, -4), c=GIVEN, size=9)
    lab(ax, _p3(1, 1.3, 2.3, k), r'$(1,0,1)+s(0,1,1)$', (10, 8), c=GOAL, size=9)
    ax.set_title('לא נחתכים ולא מקבילים', fontsize=9)


@fig('S12-03-e1')
def _():
    ax = axes((-1, 4.2), (-1.2, 4.6), w=3.4, h=3.6)
    ax.set_aspect('equal')
    O = (0, 0)
    for z, c, s, d in [(3 + 4j, GIVEN, '3+4i', (4, 4)), (1 + 2j, AUX, '1+2i', (-34, 4)), ((3 + 4j) / (1 + 2j), GOAL, '(11−2i)/5', (4, -14))]:
        _v(ax, O, (z.real, z.imag), c=c); mark(ax, z.real, z.imag, s, c=c, d=d)
    ax.text(1.6, 1.0, 'אורך: 5 / √5 = √5\nזווית: מחסירים', fontsize=9, color=INK)


@fig('S12-03-e2')
def _():
    ax = axes((-20, 20), (-12, 36), w=3.6, h=3.8)
    ax.set_aspect('equal')
    zs = [(1 + 1j) ** k for k in range(11)]
    ax.plot([z.real for z in zs], [z.imag for z in zs], color=GR, lw=1, ls=':')
    for k, z in enumerate(zs):
        ax.scatter([z.real], [z.imag], s=18, color=GOAL if k == 10 else GIVEN, zorder=5)
    mark(ax, 0, 32, r'$(1+i)^{10}=32i$', c=GOAL, d=(6, -4))
    for k in (6, 7, 8):
        z = zs[k]; ax.annotate(str(k), (z.real, z.imag), xytext=(4, 4), textcoords='offset points', fontsize=8, color=GIVEN)
    ax.text(-19, 18, 'כל כפל: ×√2\nוסיבוב 45°', fontsize=9)


@fig('S12-03-e3')
def _():
    ax = axes((-3, 3), (-3, 9), w=2.8, h=4.0, grid=False)
    ax.set_aspect('equal')
    t = np.linspace(0, 2 * np.pi, 300)
    ax.plot(2 * np.cos(t), 2 * np.sin(t), color=GR, ls='--', lw=1)
    R = [(math.sqrt(3), 1), (-math.sqrt(3), 1), (0, -2)]
    poly(ax, [P(*r) for r in R], c=GIVEN, fill=GIVEN, alpha=0.12)
    for r, s, d in zip(R, ['√3+i', '−√3+i', '−2i'], [(4, 4), (-40, 4), (6, -8)]):
        mark(ax, *r, s, c=GIVEN, d=d)
    mark(ax, 0, 8, '8i', c=GOAL, d=(6, -4))
    _v(ax, (0, 0), (0, 8), c=GOAL, lw=1.2)
    ax.set_xticks([]); ax.set_yticks([])


@fig('S12-04-e1')
def _():
    ax = axes((-1.4, 1.4), (-1.3, 1.3), w=3.0, h=2.8, grid=False)
    ax.set_aspect('equal')
    t = np.linspace(0, 2 * np.pi, 300)
    ax.plot(np.cos(t), np.sin(t), color=GIVEN, lw=1.6)
    ax.axhline(0.5, color=GOAL, ls='--', lw=1.2)
    for a, s, d in [(math.pi / 6, 'π/6', (6, 4)), (5 * math.pi / 6, '5π/6', (-34, 4))]:
        ax.plot([0, math.cos(a)], [0, math.sin(a)], color=INK, lw=1.2)
        mark(ax, math.cos(a), math.sin(a), s, c=GOAL, d=d)
    ax.text(0.05, 0.6, 'y = ½', color=GOAL, fontsize=9)
    ax.set_xticks([-1, 1]); ax.set_yticks([-1, 1])


@fig('S12-04-e2')
def _():
    ax = axes((-0.3, 2 * math.pi + 0.4), (-1.7, 1.7), w=5.0, h=2.6)
    curve(ax, lambda x: np.sin(x) + np.cos(x), 0, 2 * math.pi)
    mark(ax, math.pi / 4, math.sqrt(2), r'max $\sqrt{2}$', c=GOAL, d=(6, -2))
    mark(ax, 5 * math.pi / 4, -math.sqrt(2), r'min $-\sqrt{2}$', c=AUX, d=(6, 0))
    ax.set_xticks([0, math.pi / 4, math.pi, 5 * math.pi / 4, 2 * math.pi])
    ax.set_xticklabels(['0', r'$\frac{\pi}{4}$', r'$\pi$', r'$\frac{5\pi}{4}$', r'$2\pi$'])


@fig('S12-04-e3')
def _():
    ax = axes((-0.1, math.pi + 0.2), (-3.4, 3.4), w=5.0, h=2.6)
    curve(ax, lambda x: np.sin(3 * x) ** 2, 0, math.pi, label=r'$\sin^2(3x)$')
    curve(ax, lambda x: 3 * np.sin(6 * x), 0, math.pi, c=GOAL, lw=1.4, label=r'$3\sin(6x)$')
    ax.legend(loc='lower left', fontsize=9, frameon=False, ncol=2)


@fig('S12-05-e1')
def _():
    ax = axes((-1, 7), (-1.5, 1.5))
    curve(ax, lambda x: x * x * np.exp(-x), -0.6, 7, label='$x^2e^{-x}$')
    curve(ax, lambda x: x * (2 - x) * np.exp(-x), -0.6, 7, c=GOAL, lw=1.5, label="$x(2-x)e^{-x}$")
    mark(ax, 2, 4 * math.exp(-2), None, c=GIVEN); mark(ax, 0, 0, None, c=GIVEN)
    ax.legend(loc='lower right', fontsize=9, frameon=False)


@fig('S12-05-e2')
def _():
    ax = axes((-1.5, 6), (-2.5, 0.8))
    curve(ax, lambda x: x * np.exp(-x), -1.2, 6)
    mark(ax, 1, 1 / math.e, r'$(1,\frac{1}{e})$', c=GOAL, d=(6, 2))
    ax.text(3.5, 0.25, 'y → 0', color=AUX, fontsize=9)


@fig('S12-05-e3')
def _():
    ax = axes((-3, 1.2), (-0.6, 3))
    curve(ax, lambda x: np.exp(2 * x) - 3 * np.exp(x) + 2, -3, 1.15, label='$e^{2x}-3e^x+2$')
    mark(ax, 0, 0, '0', c=GOAL, d=(-12, 6)); mark(ax, math.log(2), 0, 'ln 2', c=GOAL, d=(2, 8))
    ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S12-06-e1')
def _():
    ax = axes((-1, 3.5), (-2, 30))
    curve(ax, lambda x: 3 ** x, -1, 3.2, label='$y=3^x$')
    ax.axhline(20, color=AUX, ls='--', lw=1.2)
    x0 = math.log(20) / math.log(3)
    ax.plot([x0, x0], [0, 20], color=GOAL, ls=':', lw=1.2)
    mark(ax, x0, 20, '(2.73, 20)', c=GOAL, d=(-70, 6))
    ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S12-06-e2')
def _():
    ax = axes((-3, 7), (-3, 5))
    ax.axvspan(-3, 2, color=GR, alpha=0.1); ax.text(-2.8, 4.2, 'מחוץ לתחום', color=GR, fontsize=9)
    curve(ax, lambda x: np.log2(x) + np.log2(x - 2), 2.02, 7, label=r'$\log_2x+\log_2(x-2)$')
    ax.axhline(3, color=AUX, ls='--', lw=1.2)
    mark(ax, 4, 3, '(4,3)', c=GOAL, d=(6, -14))
    ax.scatter([-2], [0], s=40, facecolor='white', edgecolor=GOAL, zorder=6); ax.text(-2.4, -0.8, '−2 ✗', color=GOAL, fontsize=9)
    ax.legend(loc='lower right', fontsize=9, frameon=False)


@fig('S12-06-e3')
def _():
    ax = axes((-0.3, 10), (-1.2, 0.6))
    curve(ax, lambda x: np.log(x) / x, 0.3, 10)
    mark(ax, math.e, 1 / math.e, r'$(e,\frac{1}{e})$', c=GOAL, d=(-10, 8))
    mark(ax, math.pi, math.log(math.pi) / math.pi, 'π', c=AUX, d=(6, -12))
    mark(ax, 1, 0, '1', c=GIVEN, d=(-4, -14))
    ax.text(5, -0.6, 'f(e) > f(π)  ⇒  e^π > π^e', color=GOAL, fontsize=9)


@fig('S12-07-e1')
def _():
    ax = axes((-0.3, 3.8), (-1.4, 1.4), w=4.4, h=2.6)
    curve(ax, lambda x: -np.cos(x), 0, 3.5, c=GOAL, label=r'$F(x)=-\cos x$')
    curve(ax, np.sin, 0, 3.5, c=GIVEN, lw=1.2, label=r'$f(x)=\sin x$')
    ax.plot([math.pi, math.pi], [-1, 1], color=KEY, lw=2.2); ax.plot([0, math.pi], [-1, -1], color=KEY, ls=':', lw=1)
    ax.text(math.pi + 0.08, 0, 'F(π) − F(0) = 2', color=KEY, fontsize=9)
    ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S12-07-e2')
def _():
    ax = axes((-0.3, 3.2), (-0.1, 1.2), w=4.4, h=2.4)
    curve(ax, lambda x: 2 * x / (x * x + 1), 0, 3.1, label=r'$\frac{2x}{x^2+1}$')
    x = np.linspace(0, 1, 100)
    ax.fill_between(x, 0, 2 * x / (x * x + 1), color=GIVEN, alpha=0.25)
    ax.text(0.45, 0.25, 'ln 2 ≈ 0.69', color=GIVEN, fontsize=9)
    ax.legend(loc='upper right', fontsize=11, frameon=False)


def _solid(ax, f, x0, x1, n=7, c=GIVEN):
    from matplotlib.patches import Ellipse
    x = np.linspace(x0, x1, 200)
    ax.plot(x, f(x), color=c, lw=2); ax.plot(x, -f(x), color=c, lw=1.2, ls='--')
    for xi in np.linspace(x0, x1, n + 2)[1:-1]:
        r = float(f(np.array([xi]))[0])
        ax.add_patch(Ellipse((xi, 0), 0.25 * r, 2 * r, fill=True, fc=c, alpha=0.12, ec=c, lw=0.8))


@fig('S12-07-e3')
def _():
    ax = axes((-1.4, 1.5), (-1.2, 1.3), w=3.4, h=2.8, grid=False)
    ax.set_aspect('equal')
    _solid(ax, lambda x: np.sqrt(np.clip(1 - x * x, 0, None)), -1, 1)
    ax.text(0.15, 1.08, r'$V=\frac{4}{3}\pi r^3$', color=GOAL, fontsize=11)
    ax.set_xticks([]); ax.set_yticks([])


@fig('S12-07-e4')
def _():
    ax = axes((-0.3, 3.4), (-1.3, 1.4), w=3.6, h=2.6, grid=False)
    ax.set_aspect('equal')
    _solid(ax, lambda x: x / 3, 0, 3, n=6)
    from matplotlib.patches import Ellipse
    ax.add_patch(Ellipse((3, 0), 0.25, 2, fill=False, ec=GIVEN, lw=1.4))
    ax.text(0.4, 0.95, r'$V=\frac{1}{3}\pi r^2h$', color=GOAL, fontsize=11)
    ax.text(3.15, 0.45, 'r', color=GIVEN); ax.text(1.5, -1.2, 'h', color=GIVEN)
    ax.set_xticks([]); ax.set_yticks([])


@fig('S12-08-e1')
def _():
    ax = axes((-500, 21000), (-0.05, 1.1), w=5.0)
    curve(ax, lambda t: 0.5 ** (t / 5730), 0, 20500)
    for k in (1, 2, 3):
        ax.plot([5730 * k] * 2, [0, 0.5 ** k], color=GR, ls=':', lw=1)
    ax.axhline(0.3, color=GOAL, ls='--', lw=1)
    mark(ax, 9950, 0.3, '30% ← ≈9,950 שנה', c=GOAL, d=(6, 6))
    ax.set_xticks([0, 5730, 11460, 17190]); ax.tick_params(labelsize=8)


@fig('S12-08-e2')
def _():
    ax = axes((-1, 24), (-300, 12000), w=5.0)
    curve(ax, lambda t: 2000 * 1.5 ** (t / 5), 0, 23)
    mark(ax, 0, 2000, '2,000', c=GIVEN, d=(6, 4)); mark(ax, 5, 3000, '3,000', c=GIVEN, d=(-12, 8))
    mark(ax, 19.8, 10000, '19.8 שנים', c=GOAL, d=(-70, 4))
    ax.axhline(10000, color=GOAL, ls=':', lw=1); ax.tick_params(labelsize=8)


@fig('S12-08-e3')
def _():
    f, ax = plt.subplots(figsize=(5.0, 2.8))
    t = np.linspace(0, 10, 400)
    ax.plot(t, 10000 * 1.04 ** np.floor(t), color=GIVEN, lw=2, label='שנתית')
    ax.plot(t, 10000 * np.exp(0.04 * t), color=GOAL, lw=1.8, label='רציפה')
    ax.text(9.6, 14802 - 330, '14,802', color=GIVEN, fontsize=9, ha='right'); ax.text(9.6, 14918 + 120, '14,918', color=GOAL, fontsize=9, ha='right')
    ax.set_xlabel('שנים', fontsize=9); ax.grid(True, color='#eeeeee')
    ax.legend(loc='upper left', fontsize=9, frameon=False); ax.tick_params(labelsize=8)
