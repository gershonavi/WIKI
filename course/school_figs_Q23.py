# Quantum course, unit 23: classical and quantum Ising models


def _mc23(T, L=64, sweeps=300, seed=1):
    rng = np.random.default_rng(seed)
    s = rng.choice([-1, 1], size=(L, L))
    ii, jj = np.indices((L, L)); masks = [(ii + jj) % 2 == 0, (ii + jj) % 2 == 1]
    for _ in range(sweeps):
        for m in masks:
            nb = np.roll(s, 1, 0) + np.roll(s, -1, 0) + np.roll(s, 1, 1) + np.roll(s, -1, 1)
            dE = 2 * s * nb
            acc = (dE <= 0) | (rng.random((L, L)) < np.exp(-dE / T))
            s = np.where(m & acc, -s, s)
    return s


def _tfim23(N, h, J=1.0, k=6):
    dim = 2 ** N; H = np.zeros((dim, dim))
    states = np.arange(dim)
    bits = ((states[:, None] >> np.arange(N)) & 1) * 2 - 1
    for i in range(N):
        H[states, states] += -J * bits[:, i] * bits[:, (i + 1) % N]
        H[states, states ^ (1 << i)] += -h
    return np.linalg.eigvalsh(H)[:k]


@fig('Q23-a')
def _():
    f, axs = plt.subplots(1, 3, figsize=(6.6, 2.4))
    for ax, T, ttl in zip(axs, [1.8, 2.27, 3.2], [r'$T<T_c$', r'$T\approx T_c$', r'$T>T_c$']):
        ax.imshow(_mc23(T), cmap='RdBu_r', vmin=-1, vmax=1, interpolation='nearest')
        ax.set_xticks([]); ax.set_yticks([]); ax.set_title(ttl, fontsize=10)
    plt.tight_layout()


@fig('Q23-b')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    T = np.linspace(0.5, 4.5, 500); Tc = 2 / np.log(1 + np.sqrt(2))
    M = np.where(T < Tc, np.clip(1 - np.sinh(2 / T) ** -4, 0, None) ** 0.125, 0)
    ax.plot(T, M, color=GOAL, lw=2.2, label='אונסגר (מדויק)')
    m = []; 
    for t in T:
        x = 1.0
        for _ in range(400):
            x = np.tanh(4 * x / t)
        m.append(abs(x))
    ax.plot(T, m, color=GIVEN, lw=1.8, ls='--', label='שדה ממוצע')
    ax.set_xlabel(r'$kT/J$', fontsize=10); ax.set_ylabel(r'$m$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q23-c')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    m = np.linspace(-1.5, 1.5, 400)
    ax.plot(m, m, color=INK, lw=1.4)
    for bz, c in [(0.6, GIVEN), (1.0, AUX), (1.8, GOAL)]:
        ax.plot(m, np.tanh(bz * m), color=c, lw=2, label=r'$\beta zJ=%g$' % bz)
    x = 1.0
    for _ in range(200):
        x = np.tanh(1.8 * x)
    ax.plot([x, -x, 0], [x, -x, 0], 'o', color=INK, ms=6)
    ax.set_xlabel(r'$m$', fontsize=10); ax.legend(fontsize=8.5, frameon=False, loc='upper left'); ax.tick_params(labelsize=8); ax.set_ylim(-1.2, 1.2)
    plt.tight_layout()


@fig('Q23-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    T = np.linspace(0.3, 4, 300)
    ax.semilogy(T, -1 / np.log(np.tanh(1 / T)), color=GOAL, lw=2.2)
    ax.set_xlabel(r'$kT/J$', fontsize=10); ax.set_ylabel(r'$\xi/a$', fontsize=10); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q23-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    d = np.array([1, 2, 3]); mf = 2 * d; ex = [0, 2.269, 4.511]
    ax.bar(d - 0.18, mf, 0.36, color=GIVEN, label='שדה ממוצע')
    ax.bar(d + 0.18, ex, 0.36, color=GOAL, label='מדויק / נומרי')
    for x, v in zip(d, ex):
        ax.text(x + 0.18, v + 0.1, f'{v:g}', ha='center', fontsize=9)
    ax.set_xticks(d); ax.set_xlabel('ממד', fontsize=8.6); ax.set_ylabel(r'$kT_c/J$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q23-y1')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.8))
    k = np.linspace(-np.pi, np.pi, 300)
    for h, c in [(0.5, GIVEN), (1.0, GOAL), (1.5, AUX)]:
        a1.plot(k, 2 * np.sqrt(1 + h ** 2 - 2 * h * np.cos(k)), color=c, lw=2, label=r'$h/J=%g$' % h)
    a1.set_xlabel(r'$k$', fontsize=10); a1.set_ylabel(r'$\varepsilon_k/J$', fontsize=10); a1.legend(fontsize=8, frameon=False); a1.tick_params(labelsize=8)
    h = np.linspace(0, 2, 300); a2.plot(h, 2 * np.abs(1 - h), color=GOAL, lw=2.2)
    a2.set_xlabel(r'$h/J$', fontsize=10); a2.set_ylabel('פער', fontsize=8.6); a2.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q23-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    h = np.linspace(0, 2, 400)
    ax.plot(h, np.where(h < 1, (1 - h ** 2) ** 0.125, 0), color=GOAL, lw=2.2, label=r'$\langle\sigma^z\rangle$')
    ax.axvline(1, color=GR, ls=':'); ax.text(0.15, 0.4, 'פרומגנט', fontsize=9); ax.text(1.3, 0.4, 'פאראמגנט', fontsize=9)
    ax.set_xlabel(r'$h/J$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q23-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    hs = np.linspace(0, 2, 41); N = 8
    E = np.array([_tfim23(N, h) for h in hs])
    for j in range(E.shape[1]):
        ax.plot(hs, E[:, j] - E[:, 0], color=[GOAL, GIVEN, AUX, KEY, INK, GR][j], lw=1.6)
    ax.set_xlabel(r'$h/J$', fontsize=10); ax.set_ylabel(r'$E-E_0$', fontsize=10); ax.tick_params(labelsize=8); ax.set_ylim(-0.1, 6)
    plt.tight_layout()
