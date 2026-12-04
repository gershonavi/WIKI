# Quantum course, math lesson M5: numerical eigenvalue methods


def _numerov_q(V, x, E, y0=0.0, y1=1e-5):
    h = x[1] - x[0]
    k2 = 2 * (E - V)
    f = 1 + h * h * k2 / 12
    y = np.zeros_like(x); y[0], y[1] = y0, y1
    for i in range(1, len(x) - 1):
        y[i + 1] = ((12 - 10 * f[i]) * y[i] - f[i - 1] * y[i - 1]) / f[i + 1]
    return y


@fig('QM05-a')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 3.0), gridspec_kw={'width_ratios': [1.2, 1]})
    a1.axis('off'); a1.set_xlim(0, 10); a1.set_ylim(0, 6)
    for i, (xx, lab) in enumerate([(2.5, r'$\psi_{j-1}$'), (5, r'$\psi_j$'), (7.5, r'$\psi_{j+1}$')]):
        a1.add_patch(_Ci_av((xx, 3.5), 0.35, fc=[GIVEN, GOAL, GIVEN][i], alpha=0.5, ec=INK))
        a1.text(xx, 4.3, lab, ha='center', fontsize=10)
        a1.text(xx, 2.6, ['1', '-2', '1'][i], ha='center', fontsize=12, color=[GIVEN, GOAL, GIVEN][i])
    a1.plot([1, 9], [3.5, 3.5], color=GR, lw=0.8, zorder=0)
    a1.text(5, 1.2, r'$\psi^{\prime\prime}\approx\frac{\psi_{j+1}-2\psi_j+\psi_{j-1}}{h^2}$', ha='center', fontsize=14)
    n = 10
    M = np.diag(np.full(n, 2.0)) + np.diag(np.full(n - 1, -1.0), 1) + np.diag(np.full(n - 1, -1.0), -1)
    a2.imshow(M, cmap='RdBu_r', vmin=-2.2, vmax=2.2)
    a2.set_xticks([]); a2.set_yticks([]); a2.set_title('מטריצה תלת-אלכסונית', fontsize=9)
    plt.tight_layout()


@fig('QM05-b')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    Ns = [20, 40, 80, 160, 320]
    efd, enu, hs = [], [], []
    for N in Ns:
        x = np.linspace(-8, 8, N); V = 0.5 * x ** 2
        E, U = fd_eigs_q(V, x, 1)
        efd.append(abs(E[0] - 0.5)); hs.append(x[1] - x[0])
        lo, hi = 0.3, 0.7
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            y = _numerov_q(V, x, mid)
            ylo = _numerov_q(V, x, lo)
            if np.sign(y[-1]) == np.sign(ylo[-1]):
                lo = mid
            else:
                hi = mid
        enu.append(abs(0.5 * (lo + hi) - 0.5))
    ax.loglog(hs, efd, 'o-', color=GOAL, lw=2, label='הפרשים סופיים')
    ax.loglog(hs, enu, 's-', color=GIVEN, lw=2, label='נומרוב')
    ax.set_xlabel(r'$h$', fontsize=10); ax.set_ylabel('שגיאה באנרגיית היסוד', fontsize=8.6)
    ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM05-c')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    x = np.linspace(-6, 6, 1200); V = 0.5 * x ** 2
    Es = np.linspace(0.1, 4.0, 400)
    end = np.array([_numerov_q(V, x, E)[-1] for E in Es])
    ax.plot(Es, np.sign(end) * np.log10(1 + np.abs(end)), color=GIVEN, lw=1.6)
    for n in range(4):
        ax.axvline(n + 0.5, color=GOAL, ls=':', lw=1)
    ax.axhline(0, color=INK, lw=0.6)
    ax.set_xlabel(r'$E$', fontsize=10); ax.set_ylabel('ערך בקצה (סקאלה לוג)', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM05-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    N = 5; h = 1 / (N + 1)
    M = (np.diag(np.full(N, 2.0)) - np.diag(np.ones(N - 1), 1) - np.diag(np.ones(N - 1), -1)) / (2 * h * h)
    E = np.linalg.eigvalsh(M)
    ex = np.array([(n * np.pi) ** 2 / 2 for n in range(1, N + 1)])
    idx = np.arange(1, N + 1)
    ax.bar(idx - 0.18, ex, 0.36, color=GR, label='מדויק')
    ax.bar(idx + 0.18, E, 0.36, color=GOAL, label='5 נקודות')
    for i in range(N):
        ax.text(idx[i] + 0.18, E[i] + 3, f'{100 * (E[i] - ex[i]) / ex[i]:.0f}%', ha='center', fontsize=8)
    ax.set_xlabel(r'$n$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM05-e2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    x = np.linspace(-5, 5, 1000); V = 0.5 * x ** 2
    for E, c in [(0.45, GIVEN), (0.5, GOAL), (0.55, AUX)]:
        y = _numerov_q(V, x, E); y /= np.abs(y[: 500]).max()
        ax.plot(x, np.clip(y, -2, 2), color=c, lw=1.8, label=f'E={E}')
    ax.axhline(0, color=GR, lw=0.6); ax.set_ylim(-2.1, 2.1); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM05-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    x = np.linspace(-6, 6, 1200); V = 0.5 * x ** 2
    Es = np.linspace(0.05, 4.5, 300)
    nodes = []
    for E in Es:
        y = _numerov_q(V, x, E)
        yy = y[: int(len(x) * 0.8)]
        nodes.append(np.sum(np.diff(np.sign(yy[5:])) != 0))
    ax.step(Es, nodes, where='post', color=GOAL, lw=2)
    for n in range(5):
        ax.axvline(n + 0.5, color=GR, ls=':', lw=1)
    ax.set_xlabel(r'$E$', fontsize=10); ax.set_ylabel('מספר צמתים', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM05-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    x = np.linspace(-8, 8, 120); V = 0.5 * x ** 2
    E, U = fd_eigs_q(V, x, 40)
    n = np.arange(40)
    ax.semilogy(n, np.abs(E - (n + 0.5)) / (n + 0.5), 'o-', color=GOAL, ms=3)
    ax.set_xlabel(r'$n$', fontsize=10); ax.set_ylabel('שגיאה יחסית', fontsize=8.6); ax.tick_params(labelsize=8)
    ax.set_title('120 נקודות: רק הרמות הנמוכות מדויקות', fontsize=9)
    plt.tight_layout()


@fig('QM05-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    x = np.linspace(-5, 5, 60); V = 0.5 * x ** 2
    E, U = fd_eigs_q(V, x, 2)
    U[:, 1] *= np.sign(U[np.argmax(x > 1), 1])
    xx = np.linspace(-5, 5, 400)
    ax.plot(xx, np.pi ** -0.25 * np.exp(-xx ** 2 / 2), color=GR, lw=3, alpha=0.6, label='מדויק')
    ax.plot(x, U[:, 0], 'o', color=GOAL, ms=4, label='נומרי')
    ax.plot(xx, np.pi ** -0.25 * np.sqrt(2) * xx * np.exp(-xx ** 2 / 2), color=GR, lw=3, alpha=0.6)
    ax.plot(x, U[:, 1], 's', color=GIVEN, ms=4)
    ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()
