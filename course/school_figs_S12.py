# Grade 12 lessons (S12-xx)

def vec(ax, A, B, c=INK, lw=2.0, ls='-'):
    ax.plot([A[0], B[0]], [A[1], B[1]], alpha=0)  # so the limits include the arrow
    ax.annotate('', B, A, arrowprops=dict(arrowstyle='-|>', color=c, lw=lw, ls=ls, mutation_scale=14), zorder=4)


@fig('S12-01-a')
def _():  # vector addition parallelogram
    ax = canvas(3.8, 2.6)
    O = P(0, 0); u = P(2.6, 0.4); v = P(0.8, 1.6)
    seg(ax, u, u + v, c=GR, ls='--', lw=1.2); seg(ax, v, u + v, c=GR, ls='--', lw=1.2)
    vec(ax, O, u, c=GIVEN); vec(ax, O, v, c=AUX); vec(ax, O, u + v, c=GOAL, lw=2.4)
    lab(ax, u / 2, r'$\mathbf{u}$', (0, -12), c=GIVEN); lab(ax, v / 2, r'$\mathbf{v}$', (-12, 4), c=AUX)
    lab(ax, (u + v) / 2, r'$\mathbf{u}+\mathbf{v}$', (-4, 16), c=GOAL)
    vec(ax, v, v + u, c=GIVEN, lw=1.2, ls='--')


@fig('S12-01-b')
def _():  # dot product projection
    ax = canvas(3.8, 2.4)
    O = P(0, 0); u = P(3.2, 0); v = P(1.9, 1.5)
    H = P(1.9, 0)
    seg(ax, v, H, c=AUX, ls='--', lw=1.2); right(ax, H, u, v, s=0.13, c=AUX)
    seg(ax, O, H, c=KEY, lw=5); vec(ax, O, u, c=GIVEN); vec(ax, O, v, c=GOAL)
    arc(ax, O, u, v, r=0.5, c=INK, text=r'$\theta$', tr=0.75)
    lab(ax, u, r'$\mathbf{u}$', (8, -4), c=GIVEN); lab(ax, v, r'$\mathbf{v}$', (6, 6), c=GOAL)
    lab(ax, H / 2, r'$|\mathbf{v}|\cos\theta$', (0, -14), c=KEY, size=10)


@fig('S12-02-a')
def _():  # line meets plane in 3D (sketch)
    ax = canvas(3.8, 2.8)
    pl = (P(0, 0), P(3.0, 0), P(3.8, 1.0), P(0.8, 1.0))
    poly(ax, pl, c=GIVEN, fill=GIVEN, alpha=0.12, lw=1.2)
    Q = P(2.0, 0.5); top = P(2.0, 2.4); A = P(1.2, 2.0)
    seg(ax, A, Q, c=GOAL, lw=2.0); line(ax, A, Q, t0=1.0, t1=1.25, c=GOAL, lw=2.0, ls='--')
    seg(ax, Q, top, c=AUX, lw=1.4, ls='--')
    vec(ax, Q, P(2.0, 1.6), c=AUX)
    H = P(1.2, 0.45); seg(ax, A, H, c=GR, ls=':', lw=1.2); seg(ax, H, Q, c=KEY, lw=1.6)
    arc(ax, Q, H, A, r=0.35, c=GOAL, text=r'$\theta$', tr=0.6)
    lab(ax, P(2.0, 1.6), r'$\mathbf{n}$', (10, 0), c=AUX); lab(ax, P(3.2, 0.25), r'$\pi$', c=GIVEN)
    lab(ax, A, r'$\ell$', (-8, 6), c=GOAL)


@fig('S12-03-a')
def _():  # complex number polar form
    ax = axes((-1, 4), (-1, 3.2), w=3.6, h=2.8)
    ax.set_aspect('equal')
    z = P(3, 2)
    vec(ax, P(0, 0), z, c=GOAL)
    ax.plot([3, 3], [0, 2], color=AUX, ls='--', lw=1.2); ax.plot([0, 3], [2, 2], color=AUX, ls='--', lw=1.2)
    arc(ax, P(0, 0), P(1, 0), z, r=0.8, c=GIVEN, text=r'$\theta$', tr=1.1)
    mark(ax, 3, 2, r'$z=3+2i$', c=GOAL, d=(4, 6))
    ax.text(1.0, 1.25, r'$r=|z|$', color=GOAL, fontsize=10, rotation=33)
    ax.text(3.6, -0.5, 'Re', color=GR, fontsize=9); ax.text(0.15, 3.0, 'Im', color=GR, fontsize=9)


@fig('S12-03-b')
def _():  # 6th roots of unity
    ax = axes((-1.5, 1.5), (-1.3, 1.3), w=3.0, h=2.7, grid=False)
    ax.set_aspect('equal')
    t = np.linspace(0, 2 * np.pi, 300)
    ax.plot(np.cos(t), np.sin(t), color=GR, lw=1, ls='--')
    pts6 = [P(math.cos(k * math.pi / 3), math.sin(k * math.pi / 3)) for k in range(7)]
    for a, b in zip(pts6, pts6[1:]):
        ax.plot([a[0], b[0]], [a[1], b[1]], color=GIVEN, lw=1.6)
    for k in range(6):
        mark(ax, pts6[k][0], pts6[k][1], None, c=GOAL)
    ax.text(1.08, 0.08, '1', color=GOAL); ax.text(0.55, 0.95, r'$\omega$', color=GOAL)
    ax.set_xticks([]); ax.set_yticks([])


@fig('S12-04-a')
def _():  # unit circle
    ax = axes((-1.4, 1.5), (-1.3, 1.3), w=3.2, h=2.9, grid=False)
    ax.set_aspect('equal')
    t = np.linspace(0, 2 * np.pi, 300)
    ax.plot(np.cos(t), np.sin(t), color=GIVEN, lw=1.6)
    a = math.radians(130)
    Q = P(math.cos(a), math.sin(a))
    ax.plot([0, Q[0]], [0, Q[1]], color=INK, lw=1.6)
    ax.plot([Q[0], Q[0]], [0, Q[1]], color=GOAL, lw=2.4)
    ax.plot([0, Q[0]], [0, 0], color=AUX, lw=2.4)
    arc(ax, P(0, 0), P(1, 0), Q, r=0.3, c=KEY, text=r'$\theta$', tr=0.45)
    mark(ax, Q[0], Q[1], r'$(\cos\theta,\sin\theta)$', c=INK, d=(-60, 8))
    ax.text(Q[0] - 0.36, 0.3, r'$\sin\theta$', color=GOAL, fontsize=10)
    ax.text(-0.55, -0.22, r'$\cos\theta$', color=AUX, fontsize=10)
    ax.set_xticks([-1, 1]); ax.set_yticks([-1, 1])


@fig('S12-04-b')
def _():  # sin and cos graphs
    ax = axes((-0.3, 2 * math.pi + 0.5), (-1.4, 1.4), w=5.4, h=2.4)
    curve(ax, np.sin, 0, 2 * math.pi + 0.3, c=GOAL, label=r'$\sin x$')
    curve(ax, np.cos, 0, 2 * math.pi + 0.3, c=AUX, label=r'$\cos x$')
    ax.set_xticks([0, math.pi / 2, math.pi, 3 * math.pi / 2, 2 * math.pi])
    ax.set_xticklabels(['0', r'$\frac{\pi}{2}$', r'$\pi$', r'$\frac{3\pi}{2}$', r'$2\pi$'])
    ax.legend(loc='lower left', fontsize=9, frameon=False)


@fig('S12-05-a')
def _():  # e^x and tangents
    ax = axes((-3, 2.2), (-0.5, 6))
    curve(ax, np.exp, -3, 1.8, c=GIVEN, label=r'$y=e^x$')
    curve(ax, lambda x: 2 ** x, -3, 2.2, c=GR, lw=1.4, label=r'$y=2^x$')
    curve(ax, lambda x: 1 + x, -1.5, 2.2, c=GOAL, lw=1.4, ls='--', label='$y=1+x$')
    mark(ax, 0, 1, None, c=GOAL)
    ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S12-06-a')
def _():  # ln as reflection of exp
    ax = axes((-2.5, 5), (-2.5, 5), w=3.4, h=3.4)
    ax.set_aspect('equal')
    curve(ax, np.exp, -2.5, 1.6, c=GIVEN, label=r'$y=e^x$')
    curve(ax, np.log, 0.08, 5, c=GOAL, label=r'$y=\ln x$')
    curve(ax, lambda x: x, -2.5, 5, c=GR, lw=1, ls='--')
    mark(ax, 0, 1, None, c=GIVEN); mark(ax, 1, 0, None, c=GOAL)
    ax.legend(loc='lower right', fontsize=9, frameon=False)


@fig('S12-07-a')
def _():  # area under sin
    ax = axes((-0.3, 3.6), (-0.3, 1.3), w=4.4, h=2.2)
    curve(ax, np.sin, 0, math.pi, c=GOAL)
    x = np.linspace(0, math.pi, 200)
    ax.fill_between(x, 0, np.sin(x), color=GOAL, alpha=0.18)
    ax.text(1.05, 0.4, r'$\int_0^{\pi}\sin x\,dx = 2$', color=GOAL, fontsize=11)
    ax.set_xticks([0, math.pi / 2, math.pi]); ax.set_xticklabels(['0', r'$\frac{\pi}{2}$', r'$\pi$'])


@fig('S12-07-b')
def _():  # area under 1/x
    ax = axes((-0.2, 5), (-0.2, 2.5), w=4.4, h=2.4)
    curve(ax, lambda x: 1 / x, 0.4, 5, c=GIVEN, label=r'$y=1/x$')
    x = np.linspace(1, math.e, 200)
    ax.fill_between(x, 0, 1 / x, color=GIVEN, alpha=0.2)
    ax.text(1.2, 0.25, r'area $=1$', color=GIVEN, fontsize=10)
    ax.set_xticks([1, 2, math.e, 3, 4]); ax.set_xticklabels(['1', '2', '$e$', '3', '4'])
    ax.legend(loc='upper right', fontsize=9, frameon=False)


@fig('S12-08-a')
def _():  # growth and decay
    ax = axes((-0.3, 10.5), (-5, 110), w=5.0, h=2.8)
    curve(ax, lambda t: 100 * 0.5 ** (t / 3), 0, 10.3, c=GOAL, label=r'decay $100\cdot(1/2)^{t/3}$')
    curve(ax, lambda t: 5 * 2 ** (t / 2.5), 0, 10.3, c=GIVEN, label=r'growth $5\cdot 2^{t/2.5}$')
    for k in (1, 2, 3):
        ax.plot([3 * k, 3 * k], [0, 100 / 2 ** k], color=GOAL, ls=':', lw=1)
        ax.plot([0, 3 * k], [100 / 2 ** k] * 2, color=GOAL, ls=':', lw=1)
    ax.legend(loc='center right', fontsize=9, frameon=False)
