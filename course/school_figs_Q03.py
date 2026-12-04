# Quantum course, unit 3: stationary states


def _box_q(n, x, L=1.0):
    return np.sqrt(2 / L) * np.sin(n * np.pi * x / L)


@fig('Q03-a')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.9), sharey=True)
    x = np.linspace(0, 1, 200); t = np.linspace(0, 2, 200)
    X, T = np.meshgrid(x, t)
    E1, E2 = np.pi ** 2 / 2, 4 * np.pi ** 2 / 2
    st = np.abs(_box_q(1, X)) ** 2 + 0 * T
    sup = np.abs((_box_q(1, X) * np.exp(-1j * E1 * T * 0.2) + _box_q(2, X) * np.exp(-1j * E2 * T * 0.2)) / np.sqrt(2)) ** 2
    a1.imshow(st, origin='lower', aspect='auto', extent=[0, 1, 0, 2], cmap='Blues')
    a2.imshow(sup, origin='lower', aspect='auto', extent=[0, 1, 0, 2], cmap='Reds')
    a1.set_title('מצב עומד', fontsize=9); a2.set_title('צירוף של שניים', fontsize=9)
    a1.set_ylabel('זמן', fontsize=8.5)
    for a in (a1, a2):
        a.set_xlabel('מקום', fontsize=8.5); a.tick_params(labelsize=7)
    plt.tight_layout()


@fig('Q03-b')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    x = np.linspace(-3, 3, 3000); V = np.where(np.abs(x) < 1, 0.0, 8.0)
    E, U = fd_eigs_q(V, x, 1)
    h = x[1] - x[0]
    for Et, c in [(E[0] * 0.97, GIVEN), (E[0], GOAL), (E[0] * 1.03, AUX)]:
        y = np.zeros_like(x); y[1] = 1e-6
        for i in range(1, len(x) - 1):
            y[i + 1] = 2 * y[i] - y[i - 1] + h * h * 2 * (V[i] - Et) * y[i]
        y = y / np.abs(y[: len(x) // 2]).max()
        ax.plot(x, np.clip(y, -2.5, 2.5), color=c, lw=1.8, label='E=%.3f' % Et)
    ax.plot(x, V / 8 * 2.2 - 1.0, color=INK, lw=1.0, alpha=0.5)
    ax.set_ylim(-2.6, 2.6); ax.legend(fontsize=8, frameon=False, loc='upper left'); ax.tick_params(labelsize=8)
    ax.set_title('רק אנרגיה אחת נותנת פתרון שדועך משני הצדדים', fontsize=9)
    plt.tight_layout()


@fig('Q03-c')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.8))
    n = np.arange(1, 12)
    c = 4 * np.sqrt(6) / (n ** 2 * np.pi ** 2) * np.sin(n * np.pi / 2)
    a1.bar(n, np.abs(c) ** 2, color=GOAL, alpha=0.8)
    a1.set_xlabel(r'$n$', fontsize=10); a1.set_ylabel(r'$|c_n|^2$', fontsize=10); a1.tick_params(labelsize=8)
    x = np.linspace(0, 1, 400)
    tri = np.sqrt(12) * np.where(x < 0.5, 2 * x, 2 - 2 * x) / 2 * 2 / np.sqrt(4)
    tri = np.sqrt(3) * np.where(x < 0.5, 2 * x, 2 - 2 * x)
    a2.plot(x, tri, color=GR, lw=3, alpha=0.5)
    for N, col in [(1, GIVEN), (3, AUX), (9, GOAL)]:
        s = sum(c[k - 1] * _box_q(k, x) for k in range(1, N + 1))
        a2.plot(x, s, color=col, lw=1.5, label=f'N={N}')
    a2.legend(fontsize=8, frameon=False); a2.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q03-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    n = np.arange(1, 12)
    c = 4 * np.sqrt(6) / (n ** 2 * np.pi ** 2) * np.sin(n * np.pi / 2)
    ax.bar(n, c, color=[GIVEN if v > 0 else GOAL if v < 0 else GR for v in c], alpha=0.85)
    ax.axhline(0, color=INK, lw=0.6)
    ax.set_xlabel(r'$n$', fontsize=10); ax.set_ylabel(r'$c_n$', fontsize=10); ax.tick_params(labelsize=8)
    ax.text(5, 0.6, r'$|c_1|^2=0.986$', fontsize=10, color=GIVEN)
    plt.tight_layout()


@fig('Q03-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    n = np.arange(1, 10, 2)
    p = 96 / (n ** 4 * np.pi ** 4)
    E = n ** 2
    ax.bar(E, p, width=2, color=GOAL, alpha=0.8)
    mean = (p * E).sum()
    ax.axvline(12 / np.pi ** 2 * 1, color=GIVEN, lw=1.5, ls='--')
    ax.text(12 / np.pi ** 2 + 1.5, 0.6, r'$\langle E\rangle = \frac{12}{\pi^2}E_1\approx1.22E_1$', fontsize=10, color=GIVEN)
    ax.set_xlabel(r'$E\,/\,E_1$', fontsize=10); ax.set_ylabel('הסתברות', fontsize=8.6); ax.tick_params(labelsize=8)
    ax.set_xlim(-1, 85)
    plt.tight_layout()


@fig('Q03-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    x = np.linspace(0, 1, 300)
    for n, c in [(1, GIVEN), (2, AUX), (3, GOAL)]:
        ax.plot(x, _box_q(n, x) + 3 * (n - 1), color=c, lw=2)
        ax.axhline(3 * (n - 1), color=GR, lw=0.5)
        ax.text(1.02, 3 * (n - 1), f'n={n}', fontsize=9, color=c)
    ax.set_xticks([0, 1]); ax.set_xticklabels(['0', r'$L$']); ax.set_yticks([]); ax.tick_params(labelsize=9)
    plt.tight_layout()


@fig('Q03-y2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    x = np.linspace(-4, 4, 1200); V = 0.5 * x ** 2 + 0.3 * x ** 3 * (np.abs(x) < 2.5) - 0.0
    V = 0.5 * x ** 2 + 0.15 * x ** 4 * 0.2
    E, U = fd_eigs_q(V, x, 4)
    levels_q(ax, x, V, E, U, scale=0.35, vmax=5)
    for j in range(4):
        u = U[:, j]
        z = np.where(np.diff(np.sign(u)) != 0)[0]
        z = [i for i in z if np.abs(u).max() * 0.02 < max(abs(u[i]), abs(u[i + 1])) or True]
        z = [i for i in z if abs(x[i]) < 3.2]
        ax.plot(x[z], [E[j]] * len(z), 'o', color=INK, ms=3.5)
    ax.set_xlim(-4, 4.6); ax.set_title('המצב ה-n מתאפס n פעמים', fontsize=9)
    plt.tight_layout()


@fig('Q03-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    x = np.linspace(0, 3, 300)
    for kap, c in [(1.0, GIVEN), (1.6, GOAL)]:
        ax.plot(x, np.cosh(kap * x), color=c, lw=2, label=r'$\kappa=%.1f$' % kap)
    ax.axhline(0, color=GR, lw=0.6); ax.set_ylim(-0.5, 8); ax.legend(fontsize=9, frameon=False)
    ax.set_title('אנרגיה מתחת למינימום: הפתרון רק מתעקם הלאה מהציר', fontsize=9); ax.tick_params(labelsize=8)
    plt.tight_layout()
