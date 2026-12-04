# Quantum course, math lesson M16: optimization and graphs

_E16 = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 3), (1, 4), (2, 5), (0, 2)]
_P16 = {i: (np.cos(2 * np.pi * i / 6 + 0.3), np.sin(2 * np.pi * i / 6 + 0.3)) for i in range(6)}


def _cut16(z, E=_E16):
    return sum(1 for a, b in E if z[a] != z[b])


def _best16(n=6, E=_E16):
    best = max(range(2 ** n), key=lambda m: _cut16([(m >> i) & 1 for i in range(n)], E))
    return [(best >> i) & 1 for i in range(n)]


@fig('QM16-a')
def _():
    f, ax = plt.subplots(figsize=(4.6, 4.0))
    z = _best16()
    for a, b in _E16:
        cut = z[a] != z[b]
        ax.plot(*zip(_P16[a], _P16[b]), color=GOAL if cut else GR, lw=2.6 if cut else 1.2, ls='-' if cut else '--', zorder=1)
    for i, (x, y) in _P16.items():
        ax.add_patch(_Ci_av((x, y), 0.12, fc=GIVEN if z[i] else AUX, ec=INK, zorder=2)); ax.text(x, y, str(i), ha='center', va='center', fontsize=9, color='white', zorder=3)
    ax.text(0, -1.35, 'קשתות חתוכות: %d מתוך %d' % (_cut16(z), len(_E16)), ha='center', fontsize=9)
    ax.set_xlim(-1.4, 1.4); ax.set_ylim(-1.5, 1.3); ax.set_aspect('equal'); ax.axis('off')
    plt.tight_layout()


@fig('QM16-b')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    vals = sorted([_cut16([(m >> i) & 1 for i in range(6)]) for m in range(64)])
    ax.bar(range(64), vals, color=[GOAL if v == max(vals) else GIVEN for v in vals])
    ax.set_xlabel('השמות, ממוינות', fontsize=8.6); ax.set_ylabel('גודל החתך', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM16-c')
def _():
    f, ax = plt.subplots(figsize=(5.4, 3.8))
    X, Y = np.meshgrid(np.linspace(-2, 2, 300), np.linspace(-2, 2, 300))
    F = (X ** 2 - 1) ** 2 + 0.5 * Y ** 2 + 0.3 * X
    ax.contour(X, Y, F, levels=20, colors=[GR], linewidths=0.7)
    p = np.array([0.3, 1.6]); path = [p.copy()]
    for _ in range(60):
        g = np.array([4 * p[0] * (p[0] ** 2 - 1) + 0.3, p[1]]); p = p - 0.05 * g; path.append(p.copy())
    path = np.array(path); ax.plot(path[:, 0], path[:, 1], 'o-', color=GOAL, ms=2.5, lw=1.4)
    ax.plot(-1.04, 0, '*', color=GIVEN, ms=12); ax.text(-1.0, 0.15, 'גלובלי', fontsize=8.6, color=GIVEN)
    ax.text(0.85, -0.35, 'מקומי', fontsize=8.6, color=GOAL)
    ax.set_xticks([]); ax.set_yticks([])
    plt.tight_layout()


@fig('QM16-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    E = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2)]
    v = [_cut16([(m >> i) & 1 for i in range(5)], E) for m in range(32)]
    ax.bar(range(32), v, color=[GOAL if x == max(v) else GIVEN for x in v])
    ax.set_xticks(range(0, 32, 4)); ax.set_xticklabels([format(k, '05b') for k in range(0, 32, 4)], fontsize=7, rotation=90)
    ax.set_ylabel('גודל החתך', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM16-e2')
def _():
    f, ax = plt.subplots(figsize=(4.2, 3.8))
    n = 6; Q = np.zeros((n, n))
    for a, b in _E16:
        Q[a, a] -= 1; Q[b, b] -= 1; Q[a, b] += 1; Q[b, a] += 1
    ax.imshow(Q, cmap='RdBu_r', vmin=-4, vmax=4)
    for i in range(n):
        for j in range(n):
            if Q[i, j]:
                ax.text(j, i, '%d' % Q[i, j], ha='center', va='center', fontsize=9)
    ax.set_xticks(range(n)); ax.set_yticks(range(n)); ax.tick_params(labelsize=8); ax.set_title('Q', fontsize=10)
    plt.tight_layout()


@fig('QM16-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    ax.barh(range(3), [0.5, 0.878, 1.0], color=[GR, GOAL, GIVEN])
    ax.set_yticks(range(3)); ax.set_yticklabels(['חלוקה אקראית', 'גואמנס–ויליאמסון', 'אופטימום'], fontsize=9)
    for i, v in enumerate([0.5, 0.878, 1.0]):
        ax.text(v + 0.01, i, f'{v:g}', va='center', fontsize=9.5)
    ax.set_xlim(0, 1.15); ax.set_xlabel('יחס הקירוב המובטח', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM16-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    for eta, c, lab in [(0.2, GIVEN, 'קטן'), (0.9, AUX, 'בינוני'), (1.05, GOAL, 'גדול מדי')]:
        x = 1.0; xs = [x]
        for _ in range(25):
            x = x - eta * 2 * x; xs.append(x)
        ax.plot(xs, 'o-', color=c, ms=3, lw=1.4, label='קצב ' + lab)
    ax.set_ylim(-3, 3); ax.axhline(0, color=GR, lw=0.6); ax.set_xlabel('צעד', fontsize=8.6); ax.set_ylabel(r'$x$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM16-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    rng = np.random.default_rng(2); n = 16
    E = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < 0.3]
    z = rng.integers(0, 2, n); cur = _cut16(z, E); hist = []
    T0 = 3.0
    for k in range(3000):
        T = T0 * (1 - k / 3000) + 1e-3; i = rng.integers(n); z2 = z.copy(); z2[i] ^= 1
        c2 = _cut16(z2, E)
        if c2 >= cur or rng.random() < np.exp((c2 - cur) / T):
            z, cur = z2, c2
        hist.append(cur)
    ax.plot(hist, color=GOAL, lw=1)
    ax.set_xlabel('צעד', fontsize=8.6); ax.set_ylabel('גודל החתך', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()
