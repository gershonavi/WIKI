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
