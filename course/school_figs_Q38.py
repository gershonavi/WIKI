# Quantum course, unit 38: QAOA and MAX-CUT
from scipy.optimize import minimize as _min38

_E38 = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 3), (1, 4), (2, 5), (0, 2)]


def _setup38(n, E):
    st = np.arange(2 ** n); bits = (st[:, None] >> np.arange(n)) & 1
    C = np.array([sum(bits[k, a] != bits[k, b] for a, b in E) for k in range(2 ** n)], float)
    return C, st


def _qaoa38(params, n, E, C, st):
    p = len(params) // 2; psi = np.ones(2 ** n, complex) / np.sqrt(2 ** n)
    for l in range(p):
        g, b = params[l], params[p + l]
        psi = psi * np.exp(-1j * g * C)
        cb, sb = np.cos(b), -1j * np.sin(b)
        for q in range(n):
            psi = cb * psi + sb * psi[st ^ (1 << q)]
    return psi


def _exp38(params, n, E, C, st):
    psi = _qaoa38(params, n, E, C, st); return float(np.real(np.sum(np.abs(psi) ** 2 * C)))


def _opt38(p, n=6, E=_E38, seeds=8):
    C, st = _setup38(n, E); best = None
    rng = np.random.default_rng(p)
    for _ in range(seeds):
        x0 = np.concatenate([rng.uniform(0, np.pi, p), rng.uniform(0, np.pi / 2, p)])
        r = _min38(lambda x: -_exp38(x, n, E, C, st), x0, method='Nelder-Mead', options={'maxiter': 3000, 'xatol': 1e-5, 'fatol': 1e-7})
        if best is None or r.fun < best.fun:
            best = r
    return best, C, st


@fig('Q38-a')
def _():
    f, ax = plt.subplots(figsize=(6.6, 2.8))
    ax.axis('off'); ax.set_xlim(-0.8, 6.6); ax.set_ylim(-0.6, 3.6); ax.set_aspect('equal')
    g = [(0, 'g', q, 'H') for q in range(4)] + [(1, 'G', (0, 1, 2, 3), r'$e^{-i\gamma C}$'), (2, 'g', 0, r'$R_x$'), (2, 'g', 1, r'$R_x$'), (2, 'g', 2, r'$R_x$'), (2, 'g', 3, r'$R_x$'), (3, 'G', (0, 1, 2, 3), r'$\cdots$'), (4, 'm', 0, ''), (4, 'm', 1, ''), (4, 'm', 2, ''), (4, 'm', 3, '')]
    circ_q(ax, 4, g, labels=[r'$|0\rangle$'] * 4, fs=8)
    ax.text(2.3, -0.5, r'$\times\,p$', fontsize=11, color=GOAL)
    plt.tight_layout()


@fig('Q38-b')
def _():
    f, ax = plt.subplots(figsize=(5.0, 3.8))
    C, st = _setup38(6, _E38)
    gs = np.linspace(0, np.pi, 70); bs = np.linspace(0, np.pi / 2, 50)
    Z = np.array([[_exp38([g, b], 6, _E38, C, st) for g in gs] for b in bs])
    im = ax.imshow(Z / C.max(), origin='lower', extent=[0, np.pi, 0, np.pi / 2], aspect='auto', cmap='viridis')
    plt.colorbar(im, ax=ax, fraction=0.04)
    ax.set_xlabel(r'$\gamma$', fontsize=10); ax.set_ylabel(r'$\beta$', fontsize=10); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q38-c')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    ps = [1, 2, 3, 4]; r = []
    for p in ps:
        b, C, st = _opt38(p); r.append(-b.fun / C.max())
    ax.plot(ps, r, 'o-', color=GOAL, lw=2, ms=6)
    ax.axhline(1, color=GR, ls=':'); ax.axhline(0.878, color=GIVEN, ls='--'); ax.text(3.2, 0.885, 'GW', fontsize=9, color=GIVEN)
    ax.set_xticks(ps); ax.set_xlabel(r'$p$', fontsize=10); ax.set_ylabel('יחס קירוב', fontsize=8.6); ax.tick_params(labelsize=8); ax.set_ylim(0.6, 1.03)
    plt.tight_layout()


@fig('Q38-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    n = 8; E = [(i, (i + 1) % n) for i in range(n)]; C, st = _setup38(n, E)
    gs = np.linspace(0, np.pi, 120)
    vals = [max(_exp38([g, b], n, E, C, st) for b in np.linspace(0, np.pi / 2, 31)) / len(E) for g in gs]
    ax.plot(gs, vals, color=GOAL, lw=2.2); ax.axhline(0.75, color=GIVEN, ls='--'); ax.text(0.1, 0.76, '3/4', fontsize=10, color=GIVEN)
    ax.set_xlabel(r'$\gamma$', fontsize=10); ax.set_ylabel('שבר הקשתות החתוכות', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q38-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    b, C, st = _opt38(2); psi = _qaoa38(b.x, 6, _E38, C, st); P = np.abs(psi) ** 2
    vals = np.arange(int(C.max()) + 1)
    pu = [np.mean(C == v) for v in vals]; pq = [P[C == v].sum() for v in vals]
    ax.bar(vals - 0.2, pu, 0.4, color=GR, label='אחיד')
    ax.bar(vals + 0.2, pq, 0.4, color=GOAL, label='QAOA, p=2')
    ax.set_xlabel('גודל החתך', fontsize=8.6); ax.set_ylabel('הסתברות', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q38-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    v = [0.5, 0.6924, 0.878]
    ax.barh(range(3), v, color=[GR, GOAL, GIVEN])
    ax.set_yticks(range(3)); ax.set_yticklabels(['אקראי', 'QAOA, p=1', 'גואמנס–ויליאמסון'], fontsize=9)
    for i, x in enumerate(v):
        ax.text(x + 0.01, i, f'{x:g}', va='center', fontsize=9.5)
    ax.set_xlim(0, 1.05); ax.set_xlabel('יחס מובטח בגרפים 3-רגולריים', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q38-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    C, st = _setup38(6, _E38); ps = [1, 2, 4, 8, 16, 32]; r = []
    for p in ps:
        dt = 0.6; k = (np.arange(p) + 0.5) / p
        r.append(_exp38(np.concatenate([k * dt, (1 - k) * dt]), 6, _E38, C, st) / C.max())
    ax.semilogx(ps, r, 'o-', color=GOAL, lw=2, ms=5)
    ax.set_xlabel(r'$p$', fontsize=10); ax.set_ylabel('יחס קירוב', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q38-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    p = np.arange(1, 11)
    for nE, c in [(30, GIVEN), (150, AUX), (600, GOAL)]:
        ax.plot(p, 2 * nE * p, 'o-', color=c, ms=4, label=f'{nE} קשתות')
    ax.set_xlabel(r'$p$', fontsize=10); ax.set_ylabel('מספר CNOT', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()
