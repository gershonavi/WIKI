# Figures for the exercises, grade 12 (S12-xx-yN). Uses _v, _p3, _axes3, _solid from school_figs_E12.py


@fig('S12-01-y1')
def _():
    ax = canvas(3.4, 3.0)
    _axes3(ax, (3.6, 3.6, 3.6))
    O = _p3(0, 0, 0); t = 0.8
    U, V = _p3(t, 2, -1), _p3(3, t, 4)
    _v(ax, O, U, c=GIVEN); _v(ax, O, V, c=GOAL)
    lab(ax, U, '(0.8, 2, −1)', (10, -8), c=GIVEN, size=9); lab(ax, V, '(3, 0.8, 4)', (-24, 6), c=GOAL, size=9)
    lab(ax, _p3(0, 0, 0), 'u·v = 5t − 4 = 0', (60, -30), c=INK, size=9)


@fig('S12-01-y2')
def _():
    ax = canvas(3.2, 3.0)
    k = 2.0
    c = [(x, y, z) for x in (0, 1) for y in (0, 1) for z in (0, 1)]
    for a in c:
        for b in c:
            if sum(abs(i - j) for i, j in zip(a, b)) == 1 and a < b:
                seg(ax, _p3(*a, k), _p3(*b, k), c='#8c959f', lw=1)
    A, Cp = _p3(0, 0, 0, k), _p3(1, 1, 1, k); B, Dp = _p3(1, 0, 0, k), _p3(0, 1, 1, k)
    seg(ax, A, Cp, c=GIVEN, lw=2); seg(ax, B, Dp, c=GOAL, lw=2)
    pts(ax, A=(A, (-10, -4)), B=(B, (-6, -10)), **{"C'": (Cp, (8, 4)), "D'": (Dp, (-4, 9))})
    lab(ax, (A + Cp) / 2, r'$\cos\theta=\frac{1}{3}$', (40, -14), c=INK, size=10)


@fig('S12-01-y3')
def _():
    ax = canvas(3.6, 2.2)
    A = P(0, 0); u = P(2.6, 0); v = P(0.9, 1.5)
    poly(ax, (A, A + u, A + u + v, A + v), fill=GIVEN, alpha=0.06)
    _v(ax, A, A + u, c=GIVEN); _v(ax, A, A + v, c=AUX)
    seg(ax, A, A + u + v, c=GOAL, lw=1.8); seg(ax, A + u, A + v, c=KEY, lw=1.8)
    lab(ax, u / 2, r'$\mathbf{u}$', (0, -10), c=GIVEN); lab(ax, v / 2, r'$\mathbf{v}$', (-10, 2), c=AUX)
    lab(ax, (u + v) * 0.7, r'$|\mathbf{u}+\mathbf{v}|$', (-4, 12), c=GOAL, size=9); lab(ax, A + u + (v - u) * 0.3, r'$|\mathbf{u}-\mathbf{v}|$', (24, 2), c=KEY, size=9)


@fig('S12-01-y4')
def _():
    ax = canvas(3.4, 2.0)
    A = P(0, 0); u = P(2.0, 0.9); v = P(1.2, -0.5)
    _v(ax, A, u, c=GIVEN); _v(ax, u, u + v, c=AUX); _v(ax, A, u + v, c=GOAL)
    lab(ax, u / 2, r'$\mathbf{u}$', (-4, 10), c=GIVEN); lab(ax, u + v / 2, r'$\mathbf{v}$', (8, 4), c=AUX); lab(ax, (u + v) / 2, r'$\mathbf{u}+\mathbf{v}$', (6, -12), c=GOAL, size=10)


@fig('S12-02-y1')
def _():
    ax = canvas(3.4, 2.6)
    pl = (P(0, 0), P(3.2, 0), P(3.8, 1.1), P(0.6, 1.1))
    poly(ax, pl, c=GIVEN, fill=GIVEN, alpha=0.15, lw=1.2)
    Q = P(2.0, 2.4); F = P(2.0, 0.6)
    dot(ax, Q, c=GOAL); seg(ax, Q, F, c=GOAL, lw=2, ls='--'); dot(ax, F, c=GOAL); right(ax, F, P(2.6, 0.6), Q, s=0.12, c=GOAL)
    lab(ax, Q, '(2,1,3)', (8, 4), c=GOAL, size=9); lab(ax, (Q + F) / 2, '8/3', (12, 0), c=GOAL, size=10); lab(ax, P(0.6, 0.3), '2x−y+2z=1', c=GIVEN, size=9)


@fig('S12-02-y2')
def _():
    ax = canvas(3.4, 2.6)
    O = P(0, 0)
    seg(ax, P(0, -1.0), P(0, 1.4), c=INK, lw=1.4); lab(ax, P(0, 1.4), 'ישר החיתוך', (0, 8), size=8)
    poly(ax, (P(0, -1.0), P(0, 1.4), P(-1.6, 0.8), P(-1.6, -1.6)), c=GIVEN, fill=GIVEN, alpha=0.18, lw=1)
    poly(ax, (P(0, -1.0), P(0, 1.4), P(1.8, 1.2), P(1.8, -1.2)), c=AUX, fill=AUX, alpha=0.18, lw=1)
    seg(ax, O, P(-1.2, -0.6), c=GIVEN, lw=2); seg(ax, O, P(1.3, -0.15), c=AUX, lw=2)
    arc(ax, O, P(1.3, -0.15), P(-1.2, -0.6), r=0.4, c=GOAL, text='60°', tr=0.7, size=9)


@fig('S12-02-y3')
def _():
    ax = canvas(3.4, 3.0)
    _axes3(ax, (2.6, 3.0, 3.6))
    Pp = _p3(1, 2, 3); Q1 = _p3(1, 2, 0); Q2 = _p3(-1, 0, 1)
    dot(ax, Pp, c=GOAL); dot(ax, Q1, c=GIVEN); dot(ax, Q2, c=AUX)
    seg(ax, Pp, Q1, c=GIVEN, ls='--', lw=1.4); seg(ax, Pp, Q2, c=AUX, ls='--', lw=1.4)
    lab(ax, Pp, 'P(1,2,3)', (10, 4), c=GOAL, size=9); lab(ax, Q1, '(1,2,0)', (10, -6), c=GIVEN, size=9); lab(ax, Q2, '(−1,0,1)', (-28, 0), c=AUX, size=9)


@fig('S12-03-y1')
def _():
    ax = axes((-1.6, 1.6), (-1.5, 1.5), w=2.8, h=2.6, grid=False)
    ax.set_aspect('equal')
    t = np.linspace(0, 2 * np.pi, 200); ax.plot(np.cos(t), np.sin(t), color=GR, ls='--', lw=1)
    for z, s, d in [((1, 0), '1, i⁴', (6, 4)), ((0, 1), 'i', (6, 2)), ((-1, 0), '−1 = i²⁰²⁶', (-22, 10)), ((0, -1), '−i', (6, -6))]:
        mark(ax, *z, s, c=GOAL if s.startswith('−1') else GIVEN, d=d)
    ax.annotate('', (0, 1), (1, 0), arrowprops=dict(arrowstyle='-|>', color=AUX, connectionstyle='arc3,rad=0.4'))
    ax.text(0.55, 0.65, '×i', color=AUX, fontsize=10); ax.set_xticks([]); ax.set_yticks([])


@fig('S12-03-y2')
def _():
    ax = axes((-1.6, 1.6), (-1.4, 1.4), w=2.8, h=2.6, grid=False)
    ax.set_aspect('equal')
    t = np.linspace(0, 2 * np.pi, 200); ax.plot(np.cos(t), np.sin(t), color=GR, ls='--', lw=1)
    R = [(1, 0), (-0.5, math.sqrt(3) / 2), (-0.5, -math.sqrt(3) / 2)]
    poly(ax, [P(*r) for r in R], c=GIVEN, fill=GIVEN, alpha=0.1)
    for r in R:
        mark(ax, *r, None, c=GIVEN)
    mark(ax, 0, 0, '0', c=GOAL, d=(6, 4)); ax.set_xticks([]); ax.set_yticks([])


@fig('S12-03-y3')
def _():
    ax = axes((-0.2, math.pi + 0.2), (-1.2, 1.2), w=4.4, h=2.4)
    curve(ax, lambda x: np.cos(3 * x), 0, math.pi, lw=5, c=GIVEN, alpha=0.35, label=r'$\cos 3\theta$')
    curve(ax, lambda x: 4 * np.cos(x) ** 3 - 3 * np.cos(x), 0, math.pi, c=GOAL, lw=1.6, ls='--', label=r'$4\cos^3\theta-3\cos\theta$')
    ax.legend(loc='lower left', fontsize=9, frameon=False)


@fig('S12-03-y4')
def _():
    ax = axes((-1.4, 1.4), (-1.3, 1.3), w=2.8, h=2.6, grid=False)
    ax.set_aspect('equal')
    n = 7; zs = [(math.cos(2 * math.pi * k / n), math.sin(2 * math.pi * k / n)) for k in range(n)]
    x0 = y0 = 0
    for k, z in enumerate(zs):
        _v(ax, (x0, y0), (x0 + z[0] * 0.55, y0 + z[1] * 0.55), c=[GIVEN, AUX, GOAL, KEY, '#8250df', GR, INK][k], lw=1.6)
        x0 += z[0] * 0.55; y0 += z[1] * 0.55
    ax.text(-1.3, -1.2, 'ראש לזנב: חוזרים להתחלה', fontsize=9, color=GOAL); ax.set_xticks([]); ax.set_yticks([])


@fig('S12-04-y1')
def _():
    ax = axes((-0.2, 2 * math.pi + 0.3), (-1.3, 1.3), w=5.0, h=2.4)
    curve(ax, lambda x: np.cos(2 * x), 0, 2 * math.pi, label=r'$\cos 2x$'); curve(ax, np.cos, 0, 2 * math.pi, c=AUX, label=r'$\cos x$')
    for x0 in (0, 2 * math.pi / 3, 4 * math.pi / 3):
        mark(ax, x0, math.cos(x0), None, c=GOAL)
    ax.set_xticks([0, 2 * math.pi / 3, 4 * math.pi / 3, 2 * math.pi]); ax.set_xticklabels(['0', r'$\frac{2\pi}{3}$', r'$\frac{4\pi}{3}$', r'$2\pi$'])
    ax.legend(loc='lower left', fontsize=9, frameon=False, ncol=2)


@fig('S12-04-y2')
def _():
    ax = axes((-2.5, 2.5), (-1.6, 1.6))
    curve(ax, np.sin, -2.5, 2.5, label=r'$\sin x$'); curve(ax, lambda x: x, -1.6, 1.6, c=GOAL, lw=1.4, ls='--', label='$y=x$')
    ax.axvspan(-0.5, 0.5, color=GOAL, alpha=0.08); ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S12-04-y3')
def _():
    ax = axes((-0.2, 2 * math.pi + 0.3), (-5.8, 5.8), w=5.0, h=2.4)
    curve(ax, lambda x: 3 * np.sin(x) + 4 * np.cos(x), 0, 2 * math.pi)
    ax.axhline(5, color=GOAL, ls='--', lw=1); ax.axhline(-5, color=GOAL, ls='--', lw=1)
    x0 = math.atan2(3, 4); mark(ax, x0, 5, 'max 5', c=GOAL, d=(6, -12))


@fig('S12-04-y4')
def _():
    ax = axes((-0.3, 7), (-0.5, 7))
    curve(ax, lambda x: x, 0, 6.8, c=AUX, ls='--', lw=1.2, label='$y=x$'); curve(ax, np.sin, 0, 6.8, c=GR, lw=1, label=r'$\sin x$')
    curve(ax, lambda x: x - np.sin(x), 0, 6.8, label=r'$x-\sin x$')
    ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S12-05-y1')
def _():
    ax = axes((-1.5, 1.2), (-1, 6))
    curve(ax, lambda x: np.exp(2 * x), -1.5, 0.9, label='$e^{2x}$'); curve(ax, lambda x: 2 * x + 1, -1, 1.1, c=GOAL, lw=1.6, label='$y=2x+1$')
    mark(ax, 0, 1, '(0,1)', c=GOAL, d=(-36, 4)); ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S12-05-y2')
def _():
    ax = axes((-3, 2), (-2, 6))
    curve(ax, np.exp, -3, 1.7, label='$e^x$'); curve(ax, lambda x: 1 + x, -3, 2, c=GOAL, lw=1.6, label='$1+x$')
    x = np.linspace(-3, 1.7, 200); ax.fill_between(x, 1 + x, np.exp(x), color=AUX, alpha=0.15)
    mark(ax, 0, 1, None, c=GOAL); ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S12-05-y3')
def _():
    ax = axes((-2, 2), (-3, 8))
    curve(ax, lambda x: x * x - x - 6, -2, 2, c=GR, lw=1, label='$k^2-k-6$')
    curve(ax, lambda x: np.exp(x * 0.6), -2, 2, c=GIVEN, lw=1.6, label='k=3: e³ˣ (בקנה מידה)')
    curve(ax, lambda x: np.exp(-2 * x * 0.4), -2, 2, c=GOAL, lw=1.6, label='k=−2: e⁻²ˣ (בקנה מידה)')
    ax.legend(loc='upper center', fontsize=8, frameon=False)


@fig('S12-06-y1')
def _():
    f, ax = plt.subplots(figsize=(4.4, 1.6))
    ax.axis('off'); ax.set_xlim(-0.3, 6.5); ax.set_ylim(-0.6, 1.3)
    for k in range(7):
        ax.plot([k, k], [-0.08, 0.08], color=GR); ax.text(k, -0.4, '2' + '⁰¹²³⁴⁵⁶'[k], ha='center', fontsize=9)
    ax.plot([0, 6], [0, 0], color=GR)
    ax.annotate('', (5.58, 0.5), (4, 0.5), arrowprops=dict(arrowstyle='-|>', color=GOAL)); ax.text(4.8, 0.65, '÷3', color=GOAL, ha='center')
    ax.scatter([4, math.log2(48)], [0, 0], s=40, color=[GIVEN, GOAL], zorder=5)
    ax.text(math.log2(48), 0.2, '48', ha='center', color=GOAL, fontsize=9); ax.text(4, 0.2, '16', ha='center', color=GIVEN, fontsize=9)


@fig('S12-06-y2')
def _():
    ax = axes((-0.2, 3.5), (-2, 3))
    curve(ax, lambda x: np.log(x * x + 1), -0.2, 3.5, label=r'$\ln(x^2+1)$')
    curve(ax, lambda x: x * np.log(x), 0.02, 3.5, c=AUX, label=r'$x\ln x$')
    curve(ax, lambda x: np.log(x) + 1, 0.15, 3.5, c=AUX, lw=1, ls='--', label=r'$\ln x+1$')
    ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S12-06-y3')
def _():
    f, ax = plt.subplots(figsize=(4.6, 1.5))
    ax.axis('off'); ax.set_xlim(-1, 33); ax.set_ylim(-0.6, 1.1)
    ax.plot([0, 32], [0, 0], color=GR)
    for k in (0, 10, 20, 30):
        ax.plot([k, k], [-0.08, 0.08], color=GR); ax.text(k, -0.4, '10' + {0: '⁰', 10: '¹⁰', 20: '²⁰', 30: '³⁰'}[k], ha='center', fontsize=9)
    ax.scatter([30.103], [0], s=50, color=GOAL, zorder=5); ax.text(30.1, 0.3, '2¹⁰⁰ ≈ 10³⁰·¹', ha='center', color=GOAL, fontsize=9)
    ax.text(15, 0.7, 'בין 10³⁰ ל-10³¹: 31 ספרות', ha='center', fontsize=9)


@fig('S12-06-y4')
def _():
    ax = axes((-0.1, 2.2), (-0.6, 1.8))
    curve(ax, lambda x: x * np.log(x), 0.005, 2.1)
    mark(ax, 1 / math.e, -1 / math.e, r'$(\frac{1}{e},-\frac{1}{e})$', c=GOAL, d=(6, -14))


@fig('S12-07-y1')
def _():
    ax = axes((-0.2, 1.3), (-0.3, 8))
    curve(ax, lambda x: np.exp(2 * x), 0, 1.2); x = np.linspace(0, 1, 100); ax.fill_between(x, 0, np.exp(2 * x), color=GIVEN, alpha=0.25)
    ax.text(0.45, 1.3, '≈ 3.19', color=GIVEN, fontsize=11)


@fig('S12-07-y2')
def _():
    ax = axes((-0.1, 1.8), (-0.1, 1.2))
    curve(ax, lambda x: np.cos(x) ** 2, 0, 1.75, label=r'$\cos^2 x$')
    x = np.linspace(0, math.pi / 2, 100); ax.fill_between(x, 0, np.cos(x) ** 2, color=GIVEN, alpha=0.25)
    ax.axhline(0.5, color=AUX, ls='--', lw=1); ax.text(0.3, 0.3, 'π/4', color=GIVEN, fontsize=11)
    ax.text(1.0, 0.55, 'ממוצע ½', color=AUX, fontsize=9); ax.set_xticks([0, math.pi / 2]); ax.set_xticklabels(['0', r'$\frac{\pi}{2}$'])


@fig('S12-07-y3')
def _():
    ax = axes((-0.3, 1.5), (-0.1, 3.2))
    curve(ax, np.exp, 0, 1.3, label='$e^x$'); curve(ax, lambda x: np.exp(-x), 0, 1.3, c=AUX, label='$e^{-x}$')
    x = np.linspace(0, 1, 100); ax.fill_between(x, np.exp(-x), np.exp(x), color=GOAL, alpha=0.25)
    ax.axvline(1, color=GR, ls=':', lw=1); ax.text(0.6, 1.3, '≈1.086', color=GOAL, fontsize=9); ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S12-07-y4')
def _():
    ax = axes((-0.3, 4.4), (-2.4, 2.6), w=4.0, h=2.6, grid=False)
    ax.set_aspect('equal')
    _solid(ax, lambda x: np.sqrt(np.clip(x, 0, None)), 0, 4, n=7)
    from matplotlib.patches import Ellipse
    ax.add_patch(Ellipse((4, 0), 0.5, 4, fill=False, ec=GIVEN, lw=1.4))
    ax.text(0.3, 2.1, 'V = 8π', color=GOAL, fontsize=11); ax.set_xticks([0, 4]); ax.set_yticks([])


@fig('S12-07-y5')
def _():
    ax = axes((-0.2, 3.0), (-0.3, 1.3))
    curve(ax, np.log, 0.6, 2.95, label=r'$\ln x$'); x = np.linspace(1, math.e, 100); ax.fill_between(x, 0, np.log(x), color=GIVEN, alpha=0.25)
    ax.text(2.0, 0.25, '1', color=GIVEN, fontsize=12); ax.set_xticks([1, math.e]); ax.set_xticklabels(['1', '$e$'])


@fig('S12-08-y1')
def _():
    ax = axes((-0.5, 26), (-100, 4500), w=4.8)
    t = np.arange(0, 26); ax.step(t, 1000 * 1.06 ** t, where='post', color=GIVEN, lw=1.8)
    ax.axhline(2000, color=GOAL, ls='--', lw=1); mark(ax, 11.9, 2000, '≈ 11.9 שנים', c=GOAL, d=(-70, 6))
    ax.set_xlabel('שנים', fontsize=9)


@fig('S12-08-y2')
def _():
    ax = axes((-0.3, 12.5), (-0.05, 1.1), w=4.6)
    curve(ax, lambda t: 0.8 ** t, 0, 12)
    ax.axhline(0.5, color=GOAL, ls='--', lw=1); mark(ax, math.log(0.5) / math.log(0.8), 0.5, '≈ 3.1 שעות', c=GOAL, d=(6, 6))
    ax.set_xlabel('שעות', fontsize=9)


@fig('S12-08-y3')
def _():
    ax = axes((-1, 52), (15, 95), w=4.6)
    curve(ax, lambda t: 20 + 70 * (4 / 7) ** (t / 10), 0, 50)
    ax.axhline(20, color=GR, ls=':', lw=1); ax.text(40, 21.5, 'החדר 20°', color=GR, fontsize=9)
    mark(ax, 10, 60, '60° (10 דק\')', c=GIVEN, d=(6, 4)); mark(ax, 34.8, 30, '30° (≈34.8 דק\')', c=GOAL, d=(6, 6))
    ax.set_xlabel('דקות', fontsize=9)
