# number theory course, units 24-24c (unit distances): shared helpers and the figures of unit 24
import cmath as _cm_u, itertools as _it_u


def u_ax(w, h, pad=0.0):
    f, ax = plt.subplots(figsize=(w, h)); ax.set_aspect('equal'); ax.axis('off')
    return ax


def u_pts(ax, P, E=(), c=INK, ec=GIVEN, s=26, lw=1.5, a=1.0):
    for i, j in E:
        ax.plot([P[i][0], P[j][0]], [P[i][1], P[j][1]], color=ec, lw=lw, alpha=a, zorder=2)
    ax.scatter([p[0] for p in P], [p[1] for p in P], s=s, color=c, zorder=4)


def u_unit(P, d=1.0):
    return [(i, j) for i in range(len(P)) for j in range(i) if abs(math.hypot(P[i][0] - P[j][0], P[i][1] - P[j][1]) - d) < 1e-9]


def u_reps(N):
    r = math.isqrt(N)
    return [(a, b) for a in range(-r, r + 1) for b in range(-r, r + 1) if a * a + b * b == N]


def u_grid(m, N):
    return sum(max(0, m - abs(a)) * max(0, m - abs(b)) for a, b in u_reps(N)) // 2


def u_win(n, R, box=6, m=1.0):
    """elements of Z[zeta_n] (degree 4) with both absolute values <= R: list of (coefficients, x, x')"""
    ks = [k for k in range(1, n) if math.gcd(k, n) == 1 and 2 * k < n]
    z = [_cm_u.exp(2j * math.pi * k / n) for k in ks]
    out = []
    for c in _it_u.product(range(-box, box + 1), repeat=4):
        v = [sum(c[i] * w ** i for i in range(4)) for w in z]
        if abs(v[0]) <= R + 1e-9 and abs(v[1]) <= R + 1e-9:
            out.append((c, v[0], v[1]))
    return out


_S3 = math.sqrt(3) / 2
_HEX = [(0.0, 0.0)] + [(math.cos(k * math.pi / 3), math.sin(k * math.pi / 3)) for k in range(6)]


@fig('24-e1')
def _():
    ax = u_ax(7.6, 2.3)
    A = [[(0, 0), (1, 0), (.5, _S3)], [(0, 0), (1, 0), (.5, _S3), (1.5, _S3)], [(0, 0), (1, 0), (2, 0), (.5, _S3), (1.5, _S3)], [(x + 1, y + .45) for x, y in _HEX]]
    x0 = 0
    for P in A:
        E = u_unit(P); w = max(p[0] for p in P)
        u_pts(ax, [(x + x0, y) for x, y in P], E)
        ax.text(x0 + w / 2, -0.98, f'$n={len(P)},\\ {len(E)}$', ha='center', fontsize=12)
        x0 += w + 0.9


@fig('24-e2')
def _():
    ax = u_ax(4.6, 4.6)
    for x in range(11):
        for y in range(11):
            ax.scatter([x], [y], s=12, color=GR, zorder=2)
    for a, b in u_reps(25):
        ax.plot([5, 5 + a], [5, 5 + b], color=GIVEN if a * b else KEY, lw=1.6); ax.scatter([5 + a], [5 + b], s=34, color=GIVEN if a * b else KEY, zorder=4)
    t = np.linspace(0, 2 * np.pi, 200); ax.plot(5 + 5 * np.cos(t), 5 + 5 * np.sin(t), color=GR, lw=.8, ls='--'); ax.scatter([5], [5], s=46, color=GOAL, zorder=5)


@fig('24-e3')
def _():
    ax = u_ax(5.4, 4.8); t = np.linspace(0, 2 * np.pi, 300); r = math.sqrt(65); ax.plot(r * np.cos(t), r * np.sin(t), color=GR, lw=1)
    for x in range(-9, 10):
        for y in range(-9, 10): ax.scatter([x], [y], s=3, color='#c9d1d9', zorder=1)
    p5, p13 = 2 + 1j, 3 + 2j; cs = [GIVEN, GOAL, AUX, KEY]; lb = [r'$\pi_5\,\pi_{13}$', r"$\pi_5\,\pi_{13}'$", r"$\pi_5'\,\pi_{13}$", r"$\pi_5'\,\pi_{13}'$"]
    for k, g in enumerate([p5 * p13, p5 * p13.conjugate(), p5.conjugate() * p13, p5.conjugate() * p13.conjugate()]):
        Z = [g * 1j ** j for j in range(4)]; ax.scatter([w.real for w in Z], [w.imag for w in Z], s=52, color=cs[k], zorder=4, label=lb[k])
    ax.axhline(0, color=GR, lw=.6); ax.axvline(0, color=GR, lw=.6); ax.legend(frameon=False, fontsize=12, loc='center left', bbox_to_anchor=(1.0, .5))


@fig('24-e4')
def _():
    f, ax = plt.subplots(figsize=(6.4, 3.3)); L, s, X, Y = 0.0, 0, [], []
    for p in range(5, 30000, 4):
        if all(p % q for q in range(3, math.isqrt(p) + 1, 2)):
            L += math.log(p); s += 1; n = L + math.log(4); X.append(n); Y.append((s - 1) * math.log(2) / n)
    ax.semilogx(X, Y, 'o-', ms=2.6, lw=1.4, color=GIVEN, label='Erdős grid: extra exponent'); t = np.logspace(math.log10(6), math.log10(X[-1]), 200)
    ax.semilogx(t, math.log(2) / np.log(t), '--', color=KEY, lw=1.6, label=r'$\log 2\,/\,\log\log n$')
    ax.set_ylim(0, .4); ax.set_xlabel(r'$\log n$'); ax.legend(frameon=False, fontsize=10); ax.tick_params(labelsize=9)


@fig('24-e5')
def _():
    ax = u_ax(4.8, 3.0); t = np.linspace(0, 2 * np.pi, 200); d = .62
    for x in (-d, d): ax.plot(x + np.cos(t), np.sin(t), color=GR, lw=1.2)
    h = math.sqrt(1 - d * d); P = [(-d, 0), (d, 0), (0, h), (0, -h)]
    u_pts(ax, P, [(0, 2), (0, 3), (1, 2), (1, 3)], s=44); ax.scatter([0, 0], [h, -h], s=60, color=GOAL, zorder=5)
    for p, l, o in zip(P, ('x', 'y', 'v_1', 'v_2'), ((-14, 0), (14, 0), (0, 13), (0, -13))): lab(ax, p, f'${l}$', o, size=14)


@fig('24-e6')
def _():
    ax = u_ax(4.8, 4.8); P = _HEX
    for i, c in enumerate(P):
        Q = sorted(math.atan2(p[1] - c[1], p[0] - c[0]) % (2 * math.pi) for j, p in enumerate(P) if abs(math.hypot(p[0] - c[0], p[1] - c[1]) - 1) < 1e-9)
        for a, b in zip(Q, Q[1:] + [Q[0] + 2 * math.pi]):
            t = np.linspace(a, b, 60); big = b - a > math.pi
            ax.plot(c[0] + np.cos(t), c[1] + np.sin(t), color=KEY if i == 0 else (GR if big else GIVEN), lw=2.2 if i == 0 else 1.3, zorder=3 if i == 0 else 2)
    ax.scatter([p[0] for p in P], [p[1] for p in P], s=48, color=INK, zorder=5)


@fig('24-1')
def _():
    f, ax = plt.subplots(figsize=(5.6, 3.0)); N = [1, 5, 25, 65, 325]; V = [u_grid(20, k) for k in N]
    ax.bar([rf'$\sqrt{{{k}}}$' for k in N], V, color=[GR, GR, GR, GIVEN, GR], width=.6)
    for i, v in enumerate(V): ax.text(i, v + 25, str(v), ha='center', fontsize=10)
    ax.set_yticks([]); ax.spines['left'].set_visible(False); ax.set_xlabel('distance'); ax.set_ylim(0, 1950)


@fig('24-2')
def _():
    ax = u_ax(6.8, 3.2)
    for x0, N, c in ((0, 85, GIVEN), (2.7, 1105, KEY)):
        t = np.linspace(0, 2 * np.pi, 200); ax.plot(x0 + np.cos(t), np.sin(t), color=GR, lw=.9)
        for a, b in u_reps(N):
            r = math.sqrt(N); ax.plot([x0, x0 + a / r], [0, b / r], color=c, lw=.8, alpha=.6); ax.scatter([x0 + a / r], [b / r], s=26, color=c, zorder=4)
        ax.text(x0, -1.32, f'$N={N}$', ha='center', fontsize=12)


@fig('24-3')
def _():
    ax = u_ax(5.6, 4.0); W = [(math.cos(a), math.sin(a)) for a in (0.0, .62, 1.17, 1.9)]; P = []
    for e in _it_u.product((0, 1), repeat=4): P.append((sum(k * w[0] for k, w in zip(e, W)), sum(k * w[1] for k, w in zip(e, W))))
    E = list(_it_u.product((0, 1), repeat=4)); cs = [GIVEN, KEY, AUX, GOAL]
    for i, j in _it_u.combinations(range(16), 2):
        d = [k for k in range(4) if E[i][k] != E[j][k]]
        if len(d) == 1: ax.plot([P[i][0], P[j][0]], [P[i][1], P[j][1]], color=cs[d[0]], lw=1.6)
    ax.scatter([p[0] for p in P], [p[1] for p in P], s=36, color=INK, zorder=4)


@fig('24-4')
def _():
    ax = u_ax(4.2, 2.4); T = [(0, 0), (1, 0), (.5, _S3)]; w = (math.cos(.45), math.sin(.45)); P = T + [(x + w[0], y + w[1]) for x, y in T]
    u_pts(ax, P, [(i + 3, i) for i in range(3)], ec=KEY, s=40); u_pts(ax, P, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)], s=40)


@fig('24-5')
def _():
    ax = u_ax(4.2, 3.8); O = [(2 * math.cos(math.pi / 2 + k * 2 * math.pi / 3), 2 * math.sin(math.pi / 2 + k * 2 * math.pi / 3)) for k in range(3)]
    I = [(.95 * math.cos(math.radians(208 + 120 * k)), .95 * math.sin(math.radians(208 + 120 * k))) for k in range(3)]; P = O + I; n = 0
    seg_ = list(_it_u.combinations(range(6), 2)); X = []
    cr = lambda a, b, c: (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
    for (a, b), (c, d) in _it_u.combinations(seg_, 2):
        if len({a, b, c, d}) == 4 and cr(P[a], P[b], P[c]) * cr(P[a], P[b], P[d]) < 0 and cr(P[c], P[d], P[a]) * cr(P[c], P[d], P[b]) < 0:
            p, q, r, s = map(lambda i: np.array(P[i]), (a, b, c, d)); t = cr(P[c], P[d], P[a]) / (cr(P[c], P[d], P[a]) - cr(P[c], P[d], P[b])); X.append(p + t * (q - p))
    u_pts(ax, P, seg_, s=46); assert len(X) == 3, len(X)
    ax.scatter([x[0] for x in X], [x[1] for x in X], s=110, facecolors='none', edgecolors=GOAL, lw=1.8, zorder=6)


@fig('24-6')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.1)); M = 5000; d = np.zeros(M + 1, int)
    for k in range(1, M + 1): d[k::k] += 1
    x = np.arange(1, M + 1); ax.scatter(x, d[1:], s=2.5, color=GIVEN, rasterized=True); ax.plot(x, 4 * x ** (1 / 3), color=KEY, lw=2); assert (d[1:] <= 4 * x ** (1 / 3)).all()
    ax.text(3300, 63, r'$4N^{1/3}$', color=KEY, fontsize=12); ax.set_xlabel('$N$'); ax.set_ylabel('$d(N)$'); ax.tick_params(labelsize=9)


# ------------------------------------------------------------------ unit 24a
@fig('24a-e1')
def _():
    f, ax = plt.subplots(figsize=(5.0, 4.4)); s3 = math.sqrt(3)
    for a in range(-8, 9):
        for b in range(-5, 6):
            x, y = a + b * s3, a - b * s3
            if abs(x) < 4.6 and abs(y) < 4.6: ax.scatter([x], [y], s=22, color=GIVEN, zorder=3)
    t = np.linspace(.2, 4.6, 200); ax.plot(t, 1 / t, color=KEY, lw=1.2); ax.plot(-t, -1 / t, color=KEY, lw=1.2)
    for p in ((1, 1), (2 - s3, 2 + s3), (2 + s3, 2 - s3)): ax.scatter([p[0]], [p[1]], s=60, color=KEY, zorder=4)
    ax.annotate(r'$2-\sqrt{3}$', (2 - s3, 2 + s3), xytext=(12, 2), textcoords='offset points', fontsize=12, color=KEY); ax.annotate(r'$2+\sqrt{3}$', (2 + s3, 2 - s3), xytext=(-8, 12), textcoords='offset points', fontsize=12, color=KEY)
    ax.axhline(0, color=GR, lw=.7); ax.axvline(0, color=GR, lw=.7); ax.set_aspect('equal'); ax.set_xlabel('$x$', fontsize=13); ax.set_ylabel("$x'$", fontsize=13, rotation=0, labelpad=10); ax.tick_params(labelsize=9)


@fig('24a-e2')
def _():
    ax = u_ax(6.8, 3.2); t = np.linspace(0, 2 * np.pi, 200)
    for x0 in (0, 4.1): ax.plot(x0 + np.cos(t), np.sin(t), color=GR, lw=1.1); ax.plot([x0 - 1.3, x0 + 1.9], [0, 0], color=GR, lw=.6)
    R = np.roots([1, -1, -1, -1, 1])
    for r in R:
        on = abs(abs(r) - 1) < 1e-9; ax.scatter([r.real], [r.imag], s=60, color=GIVEN if on else GOAL, zorder=4)
        if not on: ax.text(r.real, .13, f'{r.real:.3f}', ha='center', fontsize=10, color=GOAL)
    for k in range(12): ax.scatter([4.1 + math.cos(k * math.pi / 6)], [math.sin(k * math.pi / 6)], s=34, color=GIVEN, zorder=4)
    ax.scatter([4.7, 4.7], [.8, -.8], s=60, color=KEY, zorder=5); ax.text(4.78, .93, r'$\frac{3+4i}{5}$', fontsize=15, color=KEY)


@fig('24a-e3')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(7.4, 3.7)); W = [w for w in u_win(12, 5.2, 8) if abs(w[1]) <= 1.6]
    W.sort(key=lambda w: abs(w[2])); c = plt.cm.viridis(np.linspace(0, .95, len(W)))
    a1.scatter([w[1].real for w in W], [w[1].imag for w in W], s=13, c=c); a2.scatter([w[2].real for w in W], [w[2].imag for w in W], s=13, c=c)
    for a, r, l in ((a1, 1.7, '$x$'), (a2, 5.6, "$x'$")): a.set_aspect('equal'); a.set_xlim(-r, r); a.set_ylim(-r, r); a.tick_params(labelsize=8); a.set_title(l, fontsize=14)


def u_qc(n, R, w, h, box=6, s=10, lw=.7):
    ax = u_ax(w, h); W = u_win(n, R, box); X = {c: v for c, v, _ in W}
    U = [c for c, v, v2 in u_win(n, 1, 3) if abs(abs(v) - 1) < 1e-9 and abs(abs(v2) - 1) < 1e-9]; E = 0; L = []
    for c, v in X.items():
        for q in U:
            d = tuple(i + j for i, j in zip(c, q))
            if d in X and c < d: E += 1; L.append([(v.real, v.imag), (X[d].real, X[d].imag)])
    from matplotlib.collections import LineCollection
    ax.add_collection(LineCollection(L, colors=GIVEN, linewidths=lw, alpha=.55)); V = list(X.values()); ax.scatter([v.real for v in V], [v.imag for v in V], s=s, color=INK, zorder=4)
    return len(X), E


@fig('24a-e4')
def _():
    assert u_qc(12, 3, 6.4, 6.4) == (277, 1044)


@fig('24a-e5')
def _():
    f, ax = plt.subplots(figsize=(4.6, 3.8)); g = np.linspace(-.5, .5, 301); X, Y = np.meshgrid(g, g); C = np.zeros_like(X)
    for i in range(-3, 4):
        for j in range(-3, 4): C += (X - i) ** 2 + (Y - j) ** 2 <= 2.25
    from matplotlib.colors import ListedColormap, BoundaryNorm
    v = list(range(int(C.min()), int(C.max()) + 1)); cm = ListedColormap(plt.cm.Blues(np.linspace(.15, .85, len(v)))); m = ax.pcolormesh(X, Y, C, cmap=cm, norm=BoundaryNorm([k - .5 for k in v] + [v[-1] + .5], len(v)), rasterized=True)
    ax.set_aspect('equal'); cb = plt.colorbar(m, ticks=v); cb.ax.tick_params(labelsize=9); ax.tick_params(labelsize=9); assert v[-1] == 9 and v[0] == 4 and abs(C[:-1, :-1].mean() - 2.25 * math.pi) < .06, (v, C.mean())


@fig('24a-e6')
def _():
    ax = u_ax(4.6, 4.6); t = np.linspace(0, 2 * np.pi, 200); R, d = 3.0, 1.0; ax.plot(R * np.cos(t), R * np.sin(t), color=INK, lw=1.6); ax.plot((R + d / 2) * np.cos(t), (R + d / 2) * np.sin(t), color=GR, lw=1.2, ls='--')
    for i in range(-5, 6):
        for j in range(-5, 6):
            x, y = .2 + i + j / 2, .1 + j * _S3
            if x * x + y * y <= R * R: ax.fill(x + d / 2 * np.cos(t), y + d / 2 * np.sin(t), color=GIVEN, alpha=.22, lw=0); ax.scatter([x], [y], s=16, color=GIVEN, zorder=4)
    ax.annotate('', xy=(R * math.cos(.6), R * math.sin(.6)), xytext=(0, 0), arrowprops=dict(arrowstyle='-|>', color=INK)); ax.text(1.15, 1.05, '$R$', fontsize=14, bbox=dict(fc='white', ec='none', pad=1)); ax.text(2.75, 2.75, r'$R+\frac{\delta}{2}$', fontsize=14, color='#57606a')


@fig('24a-1')
def _():
    assert u_qc(8, 3, 5.4, 5.4) == (217, 536)


@fig('24a-2')
def _():
    assert u_qc(5, 2, 4.8, 4.8, s=16, lw=1.0) == (61, 130)


@fig('24a-3')
def _():
    f, ax = plt.subplots(figsize=(5.4, 3.0)); x = np.linspace(-.6, 2.1, 300); ax.plot(x, x ** 4 - x ** 3 - x ** 2 - x + 1, color=GIVEN, lw=2); ax.axhline(0, color=GR, lw=.8)
    for r in (0.5807, 1.7221): ax.scatter([r], [0], s=50, color=GOAL, zorder=5); ax.text(r, .35, f'{r:.3f}', ha='center', color=GOAL, fontsize=11)
    ax.set_ylim(-2, 4); ax.tick_params(labelsize=9)


@fig('24a-4')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.6)); ax.set_ylim(1.5, 3.4)
    for k in range(2): ax.plot([k, k + .5], [2, 2], color=GIVEN, lw=3); ax.plot([k + .5, k + 1], [3, 3], color=KEY, lw=3)
    ax.axhline(2.5, color=GR, ls='--', lw=1.2); ax.text(2.03, 2.5, 'average 2.5', va='center', fontsize=10); ax.set_yticks([2, 3]); ax.set_xlabel('$t$'); ax.set_xticks([0, .5, 1, 1.5, 2])


@fig('24a-5')
def _():
    ax = u_ax(4.0, 4.0); z = (3 + 4j) / 5; t = np.linspace(0, 2 * np.pi, 200); ax.plot(np.cos(t), np.sin(t), color=GR, lw=1); P = [z ** k for k in range(1, 61)]
    ax.scatter([p.real for p in P], [p.imag for p in P], s=22, c=plt.cm.viridis(np.linspace(0, .95, 60)), zorder=4)
    for k in (1, 2, 3): ax.text(1.14 * P[k - 1].real, 1.14 * P[k - 1].imag, str(k), ha='center', va='center', fontsize=11)


@fig('24a-6')
def _():
    f, ax = plt.subplots(figsize=(5.8, 3.0)); R = np.linspace(2, 60, 400); ax.plot(R, 2 * math.pi * ((R - 1) / (2 * R + 1)) ** 2, color=GIVEN, lw=2.2); ax.axhline(1, color=GOAL, lw=1.2, ls='--'); ax.axhline(math.pi / 2, color=KEY, lw=1.2, ls='--')
    ax.text(45, math.pi / 2 + .04, r'$u\pi/4v$', color=KEY, fontsize=12); ax.set_ylim(0, 1.8); ax.set_xlabel('$R$'); ax.tick_params(labelsize=9)


# ------------------------------------------------------------------ unit 24b
def u_circ(ax, r=1.0, x0=0.0):
    t = np.linspace(0, 2 * np.pi, 240); ax.plot(x0 + r * np.cos(t), r * np.sin(t), color=GR, lw=1.1); ax.plot([x0 - 1.15 * r, x0 + 1.15 * r], [0, 0], color=GR, lw=.6); ax.plot([x0, x0], [-1.15 * r, 1.15 * r], color=GR, lw=.6)


def u_mul12(a, b):
    r = [0] * 7
    for i in range(4):
        for j in range(4): r[i + j] += a[i] * b[j]
    for k in (6, 5, 4): r[k - 2] += r[k]; r[k - 4] -= r[k]
    return tuple(r[:4])


def u_shell13():
    pi, pb = (2, -1, 0, 0), (2, -1, 0, 1)          # 2 - z and 2 - z^{-1} = 2 - z + z^3
    z5 = u_mul12((0, 0, 1, 0), (0, 0, 0, 1)); z7 = u_mul12(z5, (0, 0, 1, 0)); q, qb = (tuple((2 if i == 0 else 0) - z5[i] for i in range(4)), tuple((2 if i == 0 else 0) - z7[i] for i in range(4)))
    S = set(); u = (1, 0, 0, 0)
    for k in range(12):
        for a in (pi, pb):
            for b in (q, qb): S.add(u_mul12(u, u_mul12(a, b)))
        u = u_mul12(u, (0, 1, 0, 0))
    return S


_Z12 = [_cm_u.exp(2j * math.pi * k / 12) for k in range(12)]


@fig('24b-e1')
def _():
    ax = u_ax(4.8, 4.2); u_circ(ax); P = [((3 + 4j) / 5, r'$\frac{3+4i}{5}$', GIVEN, (26, 6)), (1j, '$i$', AUX, (10, 12)), ((-2 + math.sqrt(5) * 1j) / 3, r'$\frac{-2+\sqrt{-5}}{3}$', KEY, (-44, 8))]
    for z, l, c, o in P: ax.plot([0, z.real], [0, z.imag], color=c, lw=1.6); ax.scatter([z.real], [z.imag], s=60, color=c, zorder=4); ax.annotate(l, (z.real, z.imag), xytext=o, textcoords='offset points', fontsize=16, color=c, ha='center')


@fig('24b-e2')
def _():
    ax = u_ax(4.8, 4.8); r = math.sqrt(13); u_circ(ax, r); S = u_shell13(); assert len(S) == 48; n = 0
    for c in S:
        z = sum(k * w for k, w in zip(c, _Z12)); z2 = sum(k * _Z12[5 * i % 12] for i, k in enumerate(c)); assert abs(abs(z) - r) < 1e-9 and abs(abs(z2) - r) < 1e-9
        g = c[1] == 0 and c[2] == 0; n += g; ax.plot([0, z.real], [0, z.imag], color=KEY if g else GIVEN, lw=.8, alpha=.5); ax.scatter([z.real], [z.imag], s=48 if g else 26, color=KEY if g else GIVEN, zorder=4)
    assert n == 8, n


@fig('24b-e3')
def _():
    f, ax = plt.subplots(figsize=(5.8, 3.1)); S = u_shell13(); U = [w[0] for w in u_win(12, 1, 3) if w[0] != (0, 0, 0, 0)]; X = [3, 4, 5, 6, 7]; A, B = [], []; W7 = u_win(12, 7, 14)
    for R in X:
        W = {c for c, v, w in W7 if abs(v) <= R + 1e-9 and abs(w) <= R + 1e-9}
        A.append(sum(tuple(i + j for i, j in zip(c, q)) in W for c in W for q in U) / len(W)); B.append(sum(tuple(i + j for i, j in zip(c, q)) in W for c in W for q in S) / len(W))
    assert round(B[-1], 2) == 21.92 and round(A[0], 2) == 7.54
    ax.plot(X, A, 'o-', color=GR, lw=2, label='distance 1 (limit 12)'); ax.plot(X, B, 'o-', color=GIVEN, lw=2, label=r'distance $\sqrt{13}$ (limit 48)'); ax.axhline(12, color=GR, ls='--', lw=1); ax.set_xticks(X); ax.set_xlabel('$R$'); ax.set_ylabel('average degree'); ax.legend(frameon=False, fontsize=10); ax.set_ylim(0, 24); ax.tick_params(labelsize=9)


@fig('24b-e4')
def _():
    ax = u_ax(6.0, 3.9); cs = [GIVEN, KEY, AUX]
    for k in range(1, 9):
        for a in range(k + 1): ax.scatter([a], [-k * .8], s=150, color=cs[(2 * a - k) % 3], zorder=3); ax.text(a, -k * .8, str((2 * a - k) % 3), ha='center', va='center', color='white', fontsize=9.5, zorder=4)
        ax.text(-1.2, -k * .8, f'$k={k}$', ha='center', va='center', fontsize=11)


@fig('24b-e5')
def _():
    f, ax = plt.subplots(figsize=(5.8, 3.2)); X, Y = [], []
    sqf = lambda n: all(n % (q * q) for q in range(2, math.isqrt(n) + 1))
    for d in range(3, 1001):
        if (d % 4 == 3 and sqf(d)) or (d % 4 == 0 and sqf(d // 4) and (d // 4) % 4 in (1, 2)):
            h = 0
            for a in range(1, math.isqrt(d // 3) + 1):
                for b in range(-a + 1, a + 1):
                    if (b * b + d) % (4 * a) == 0:
                        c = (b * b + d) // (4 * a)
                        if c > a or (c == a and b >= 0): h += 1
            X.append(d); Y.append(h)
    assert Y[X.index(23)] == 3 and Y[X.index(20)] == 2 and Y[X.index(163)] == 1
    ax.loglog(X, Y, '.', color=GIVEN, ms=4); ax.loglog([3, 1000], [3, 1000], color=KEY, lw=2); ax.text(60, 95, r'$h=\Delta$', color=KEY, fontsize=12); ax.set_xlabel(r'$\Delta$', fontsize=12); ax.set_ylabel('$h$', fontsize=12); ax.tick_params(labelsize=9)


@fig('24b-e6')
def _():
    f, ax = plt.subplots(figsize=(5.8, 3.2)); Q = [q for q in range(3, 1100) if all(q % p for p in range(2, math.isqrt(q) + 1))]
    ax.loglog([q - 1 for q in Q], [q ** ((q - 2) / (q - 1)) for q in Q], '.', color=GOAL, ms=4, label=r'cyclotomic $\mathbb{Q}(\zeta_q)$'); n = [2 ** k for k in range(1, 11)]; ax.loglog(n, [40] * 10, 's-', color=AUX, ms=5, lw=1.4, label='unramified tower (schematic)')
    ax.set_xlabel('degree'); ax.set_ylabel('root discriminant'); ax.legend(frameon=False, fontsize=10); ax.tick_params(labelsize=9)


@fig('24b-1')
def _():
    ax = u_ax(4.4, 4.2); u_circ(ax); S = {(round((g * g / 65 * e).real, 9), round((g * g / 65 * e).imag, 9)) for g in (4 + 7j, 4 - 7j, 8 + 1j, 8 - 1j) for e in (1, -1)}; assert len(S) == 8
    for x, y in S: ax.plot([0, x], [0, y], color=GIVEN, lw=1); ax.scatter([x], [y], s=50, color=GIVEN if abs(x) > .7 else KEY, zorder=4)
    ax.text(1.2, .33, r'$\frac{63+16i}{65}$', fontsize=14, color=GIVEN, ha='center'); ax.text(.78, 1.0, r'$\frac{33+56i}{65}$', fontsize=14, color=KEY, ha='center')


@fig('24b-2')
def _():
    f, ax = plt.subplots(figsize=(5.6, 3.0)); k = np.arange(1, 7); a = ax.bar(k - .2, 12 * (k + 1) ** 2, .38, color=GIVEN, label=r'$12(k+1)^2$'); b = ax.bar(k + .2, 4 * (k + 1), .38, color=KEY, label=r'$4(k+1)$')
    for c in list(a) + list(b): ax.text(c.get_x() + .19, c.get_height() + 8, str(int(c.get_height())), ha='center', fontsize=8.5)
    ax.set_yticks([]); ax.spines['left'].set_visible(False); ax.set_xlabel('$k$'); ax.legend(frameon=False, fontsize=11, loc='upper left')


@fig('24b-3')
def _():
    ax = u_ax(4.4, 4.2); u_circ(ax); t = (-2 + math.sqrt(5) * 1j) / 3
    for z, l in ((1, '$1$'), (t ** 2, r'$\theta^2$'), (t ** 4, r'$\theta^4$')):
        z = complex(z); ax.scatter([z.real], [z.imag], s=60, color=GIVEN, zorder=4); ax.scatter([-z.real], [-z.imag], s=50, facecolors='white', edgecolors=GIVEN, lw=1.6, zorder=4); ax.text(1.17 * z.real, 1.17 * z.imag, l, ha='center', va='center', fontsize=14)


@fig('24b-4')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.9)); K = list(range(1, 21)); M = [max(sum((2 * a - k) % 3 == c for a in range(k + 1)) for c in range(3)) for k in K]; assert M == [-(-(k + 1) // 3) for k in K]
    ax.plot(K, [(k + 1) / 3 for k in K], color=KEY, lw=2); ax.scatter(K, M, s=36, color=GIVEN, zorder=4); ax.text(14.5, 4.2, '$(k+1)/3$', color=KEY, fontsize=12); ax.set_xlabel('$k$'); ax.set_xticks([1, 5, 10, 15, 20]); ax.tick_params(labelsize=9)


@fig('24b-5')
def _():
    ax = u_ax(4.4, 3.4); a, b = (1.0, 0.0), (.35, .9)
    for i in range(-4, 6):
        for j in range(-3, 4):
            x, y = i * a[0] + j * b[0] + .1, i * a[1] + j * b[1] + .38
            if abs(x) < 2.4 and abs(y) < 1.7: ax.scatter([x], [y], s=20, color=GR, zorder=3)
    t = np.linspace(0, 2 * np.pi, 200); r = .75; ax.fill(r * np.cos(t), r * np.sin(t), color=GIVEN, alpha=.18); ax.plot(r * np.cos(t), r * np.sin(t), color=GIVEN)
    P = [(i * a[0] + j * b[0] + .1, i * a[1] + j * b[1] + .38) for i in range(-3, 4) for j in range(-3, 4)]; I = [p for p in P if math.hypot(*p) < r]; assert len(I) >= 2
    ax.scatter([p[0] for p in I], [p[1] for p in I], s=56, color=GOAL, zorder=5); ax.annotate('', xy=I[1], xytext=I[0], arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=1.8)); ax.text((I[0][0] + I[1][0]) / 2 + .16, (I[0][1] + I[1][1]) / 2, r'$\beta$', fontsize=15, color=GOAL)


@fig('24b-6')
def _():
    f, ax = plt.subplots(figsize=(5.6, 3.0)); a = [1, 5 ** .5, 65 ** .5]; x = np.arange(3); p = ax.bar(x - .2, a, .38, color=AUX, label='$L$'); q = ax.bar(x + .2, [2 * v for v in a], .38, color=GIVEN, label='$L(i)$')
    for c in list(p) + list(q): ax.text(c.get_x() + .19, c.get_height() + .3, f'{c.get_height():.2f}', ha='center', fontsize=9.5)
    ax.set_xticks(x); ax.set_xticklabels([r'$\mathbb{Q}$', r'$\mathbb{Q}(\sqrt{5})$', r'$\mathbb{Q}(\sqrt{5},\sqrt{13})$'], fontsize=11); ax.set_yticks([]); ax.spines['left'].set_visible(False); ax.legend(frameon=False, fontsize=11, loc='upper left')


# ------------------------------------------------------------------ unit 24c
def u_leg(a, p):
    r = pow(a % p, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


U_GEN = (5, 13, 17, 21, 33)


def u_pr14(n):
    return [q for q in range(5, n, 4) if all(q % p for p in range(2, math.isqrt(q) + 1)) and q not in (5, 13, 17)]


@fig('24c-e1')
def _():
    ax = u_ax(6.2, 5.2); ax.set_aspect('auto'); ax.set_xlim(0, 10); ax.set_ylim(-.3, 8.6)
    L = [(0.2, r'$\mathbb{Q}$', '1'), (2.6, r'$L_T$', '32'), (4.8, r'$L_j$', '$2^j$'), (7.0, r'$L_{j+1}$', '$2^{j+1}$')]
    for i, (y, t, d) in enumerate(L):
        for x, tt, c in ((3.0, t, GIVEN), (6.6, (r'$\mathbb{Q}(i)$' if i == 0 else t[:-1] + '(i)$'), AUX)):
            ax.text(x, y, tt, fontsize=16, ha='center', va='center', color=c, zorder=4, bbox=dict(fc='white', ec='none', pad=2))
        ax.plot([3.6, 5.7], [y, y], color=GR, lw=1); ax.text(.9, y, d, fontsize=12, ha='center', va='center', color='#57606a')
        if i:
            for x, c in ((3.0, GIVEN), (6.6, AUX)): ax.plot([x, x], [L[i - 1][0] + .45, y - .45], color=c, lw=2, ls='-' if i != 2 else ':')
    for x, c in ((3.0, GIVEN), (6.6, AUX)): ax.plot([x, x], [7.45, 8.5], color=c, lw=2, ls=':')
    ax.text(.9, 8.35, 'degree', fontsize=11, ha='center', color='#57606a'); ax.text(9.0, 4.8, 'rd < 510510', fontsize=11, ha='center', color=AUX); ax.text(9.0, 4.2, '101 splits', fontsize=11, ha='center', color=AUX)


@fig('24c-e2')
def _():
    P = u_pr14(115); f, ax = plt.subplots(figsize=(6.4, 2.7))
    for i, q in enumerate(P):
        g = [u_leg(D, q) == 1 for D in U_GEN]
        if all(g): ax.axvspan(i - .45, i + .45, color=AUX, alpha=.15, lw=0)
        for j, v in enumerate(g): ax.scatter([i], [j], s=90, facecolors=GIVEN if v else 'white', edgecolors=GIVEN if v else GR, lw=1.4, zorder=3)
    assert [q for q in P if all(u_leg(D, q) == 1 for D in U_GEN)] == [101]
    ax.set_xticks(range(len(P))); ax.set_xticklabels(P); ax.set_yticks(range(5)); ax.set_yticklabels(U_GEN); ax.set_xlabel('$p$', fontsize=12); ax.set_ylabel('$D$', fontsize=12, rotation=0, labelpad=10); ax.set_ylim(-.6, 4.6)


@fig('24c-e3')
def _():
    f, ax = plt.subplots(figsize=(5.8, 3.1)); b = [0, 1]
    for _k in range(6): b.append(1 + 5 * b[-1] - 6 * b[-2])
    n = range(1, 8); ax.semilogy(n, b[1:], 'o-', color=GOAL, lw=2, label='$d=5,\\ r=6$'); ax.semilogy(n, [1, 3, 4, 4, 4, 4, 4], 's-', color=AUX, lw=2, label=r'$\mathbb{Z}/2\times\mathbb{Z}/2$')
    for i, v in zip(n, b[1:]): ax.annotate(str(v), (i, v), xytext=(-4, 8), textcoords='offset points', ha='center', fontsize=9, color=GOAL)
    ax.set_xlabel('$n$'); ax.set_ylabel('$b_n$', rotation=0, labelpad=12); ax.set_ylim(.7, 9000); ax.legend(frameon=False, fontsize=11, loc='upper left'); ax.tick_params(labelsize=9)


@fig('24c-e4')
def _():
    f, ax = plt.subplots(figsize=(5.8, 3.0)); t = np.linspace(.15, .65, 300); y = 1 - 5 * t + 6 * t * t; ax.plot(t, y, color=GIVEN, lw=2.2); ax.plot(t, 1 - 5 * t + 7 * t * t, color=GR, lw=1.6, ls='--'); ax.axhline(0, color=INK, lw=.8)
    ax.fill_between(t, y, 0, where=y < 0, color=GOAL, alpha=.35); ax.scatter([.4], [-.04], s=40, color=GOAL, zorder=5); ax.annotate(r'$-\frac{1}{25}$', (.4, -.04), xytext=(0, -18), textcoords='offset points', ha='center', fontsize=14, color=GOAL)
    ax.set_xticks([.2, 1 / 3, .4, .5, .6]); ax.set_xticklabels(['0.2', '1/3', '0.4', '1/2', '0.6']); ax.set_xlabel('$t$'); ax.set_ylim(-.12, .4); ax.tick_params(labelsize=9); ax.text(.61, .06, '$r=6$', color=GIVEN, fontsize=11); ax.text(.415, .2, '$r=7$', color='#57606a', fontsize=11)


@fig('24c-e5')
def _():
    f, ax = plt.subplots(figsize=(5.8, 3.0)); k0 = 18 * 510510.0 ** 3 / math.pi; l = np.linspace(1, 12, 500); e = np.log(l) / (math.log(36) + 4 * l * k0 * math.log(101)); ax.plot(l, e * 1e20, color=GIVEN, lw=2.2)
    ax.scatter([math.e], [1e20 / (4 * math.e * k0 * math.log(101))], s=50, color=GOAL, zorder=5); ax.annotate(r'$2.6\cdot10^{-20}$', (math.e, 2.61), xytext=(30, -4), textcoords='offset points', color=GOAL, fontsize=12); ax.set_xlabel(r'$\lambda=(k+1)\,/\,(18r^3/\pi)$'); ax.set_ylabel(r'$\varepsilon\cdot10^{20}$'); ax.set_ylim(0, 3); ax.set_xticks([1, 2, math.e, 4, 6, 8, 10, 12]); ax.set_xticklabels(['1', '2', 'e', '4', '6', '8', '10', '12']); ax.tick_params(labelsize=9)


U_SAWIN = {2: 50, 3: 31, 5: 21, 7: 17, 11: 14, 13: 13, 17: 12, 19: 11, 23: 10, 29: 10, 47: 8, 71: 7, 79: 7, 97: 7, 101: 7, 107: 7, 109: 7, 139: 6, 151: 6, 163: 6, 167: 6, 179: 6}


@fig('24c-e6')
def _():
    f, ax = plt.subplots(figsize=(6.6, 3.2)); D = 4 * math.prod((3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)); e = lambda p: 2 if p <= 29 else 1
    V = [('directions', sum(math.log(k + 1) / (4 * e(p)) for p, k in U_SAWIN.items())), ('constants', .5 * math.log(2 * math.pi / math.e)), ('window', math.log(71 / 72)), ('discriminant', -math.log(D) / 8), ('log factor', -.5 * math.log(math.log(D) / 2))]; s = 0
    for i, (n, v) in enumerate(V):
        ax.bar([i], [abs(v)], bottom=[min(s, s + v)], color=AUX if v > 0 else GOAL, width=.62); ax.text(i, max(s, s + v) + .25, f'{v:+.3f}', ha='center', fontsize=10); s += v
    assert abs(s - 3.8822) < 1e-3; ax.bar([5], [s], color=GIVEN, width=.62); ax.text(5, s + .25, f'{s:.3f}', ha='center', fontsize=10)
    ax.set_xticks(range(6)); ax.set_xticklabels([n for n, _ in V] + ['total'], fontsize=9.5); ax.set_yticks([]); ax.spines['left'].set_visible(False); ax.set_ylim(0, 11.6)


@fig('24c-e7')
def _():
    f, ax = plt.subplots(figsize=(6.4, 3.3)); ax.set_xlim(1940, 2034); ax.set_ylim(.97, 1.55)
    ax.plot([1946, 1984, 1984, 2027], [1.5, 1.5, 4 / 3, 4 / 3], color=GIVEN, lw=2.4); ax.plot([1946, 2026.38, 2026.38, 2026.95, 2026.95, 2027], [1, 1, 1.014, 1.014, 1.048, 1.048], color=GOAL, lw=2.4)
    ax.fill_between([1946, 1984], [1, 1], [1.5, 1.5], color=GR, alpha=.12, lw=0); ax.fill_between([1984, 2026.4], [1, 1], [4 / 3, 4 / 3], color=GR, alpha=.12, lw=0); ax.text(2028, 4 / 3, '4/3', va='center', fontsize=11, color=GIVEN); ax.text(1950, 1.515, '3/2', fontsize=11, color=GIVEN)
    ax.annotate('1.048 (preprint)\n1.014', (2026.6, 1.035), xytext=(1994, 1.1), fontsize=10, color=GOAL, arrowprops=dict(arrowstyle='-|>', color=GOAL)); ax.text(1950, 1.015, '1', fontsize=11, color=GOAL); ax.set_ylabel('exponent'); ax.tick_params(labelsize=9)


@fig('24c-1')
def _():
    f, ax = plt.subplots(figsize=(6.4, 2.8)); P = u_pr14(1400); C = [sum(u_leg(D, q) == 1 for D in U_GEN) for q in P]; assert [q for q, c in zip(P, C) if c == 5] == [101, 1361]
    ax.scatter(P, C, s=[60 if c == 5 else 14 for c in C], color=[GOAL if c == 5 else GIVEN for c in C]); ax.scatter([29], [C[P.index(29)]], s=50, color=KEY, zorder=4); ax.text(29, C[P.index(29)] + .25, '29', color=KEY, ha='center', fontsize=10)
    for q in (101, 1361): ax.text(q, 5.25, str(q), color=GOAL, ha='center', fontsize=11)
    ax.set_ylim(-.4, 5.8); ax.set_xlabel('$p$'); ax.set_yticks(range(6)); ax.tick_params(labelsize=9)


@fig('24c-2')
def _():
    f, ax = plt.subplots(figsize=(5.4, 3.0)); t = np.linspace(2, 10, 200); ax.plot(t, (t - 1) ** 2 / 4, color=GIVEN, lw=2.2, label='$d^2/4$'); ax.plot(t, t, color=KEY, lw=2.2, label='$d+1$'); T = range(2, 11); ax.scatter(T, [(x - 1) ** 2 / 4 for x in T], color=GIVEN, s=30, zorder=4); ax.scatter(T, list(T), color=KEY, s=30, zorder=4)
    ax.axvline(6, color=GOAL, ls=':', lw=1.4); ax.set_xlabel('$t$'); ax.legend(frameon=False, fontsize=12); ax.tick_params(labelsize=9)


@fig('24c-3')
def _():
    f, ax = plt.subplots(figsize=(5.0, 2.9)); b = [0, 1, 4, 7, 8, 8]; ax.bar(range(1, 6), b[1:], color=GIVEN, width=.6, alpha=.85); r = [1 + 3 * b[n - 1] - 6 * (b[n - 2] if n > 1 else 0) for n in range(1, 6)]; assert all(x >= y for x, y in zip(b[1:], r)); ax.scatter(range(1, 5), r[:4], color=GOAL, zorder=5, s=44)
    for i, v in enumerate(b[1:], 1): ax.text(i, v + .3, str(v), ha='center', fontsize=11)
    ax.axhline(0, color=INK, lw=.8); ax.set_xlabel('$n$'); ax.set_ylabel('$b_n$', rotation=0, labelpad=10); ax.set_ylim(-3, 9.6); ax.tick_params(labelsize=9)


@fig('24c-4')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.8)); l = np.linspace(1, 10, 400); ax.plot(l, np.log(l) / l, color=GIVEN, lw=2.2); ax.plot([math.e, math.e], [0, 1 / math.e], color=GOAL, ls=':', lw=1.4); ax.scatter([math.e], [1 / math.e], color=GOAL, s=50, zorder=4); ax.text(math.e + .25, 1 / math.e + .012, '$1/e$', color=GOAL, fontsize=13); ax.set_ylim(0, .44); ax.set_xlabel(r'$\lambda$'); ax.set_ylabel(r'$(\log\lambda)/\lambda$'); ax.tick_params(labelsize=9)


@fig('24c-5')
def _():
    ax = u_ax(6.6, 1.7); ax.set_aspect('auto'); ax.set_xlim(0, 17.5); ax.set_ylim(-1, 1.3); ax.plot([1, 17], [0, 0], color=INK, lw=1.4); cs = [GIVEN, KEY, AUX]
    for i, k in enumerate((2, 4, 8, 16)):
        ax.plot([k, k], [-.18, .18], color=INK, lw=2); ax.text(k, -.6, f'$A^{{{k}}}$', ha='center', fontsize=13)
        if i < 3: ax.plot([k + .1, 2 * k - .1], [.34, .34], color=cs[i], lw=4, alpha=.7); ax.text(1.5 * k, .62, f'copies of $P_{k}$', ha='center', fontsize=9.5 if i else 8, color=cs[i])
    ax.text(17.3, .0, '$n$', fontsize=13, va='center')


@fig('24c-6')
def _():
    f, ax = plt.subplots(figsize=(6.6, 2.9)); P = list(U_SAWIN); ax.bar(range(len(P)), [U_SAWIN[p] for p in P], color=[GIVEN if p <= 29 else KEY for p in P], width=.7)
    for i, p in enumerate(P): ax.text(i, U_SAWIN[p] + .8, str(U_SAWIN[p]), ha='center', fontsize=8.5)
    ax.set_xticks(range(len(P))); ax.set_xticklabels(P, fontsize=8, rotation=60); ax.set_yticks([]); ax.spines['left'].set_visible(False); ax.set_xlabel('$p$'); ax.set_ylabel('$k(p)$')
