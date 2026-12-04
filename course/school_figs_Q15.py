# Quantum course, unit 15: time-independent perturbation theory


@fig('Q15-a')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    x = np.linspace(-6, 6, 900)
    lams = np.linspace(0, 0.15, 16); ex = []
    for l in lams:
        E, U = fd_eigs_q(0.5 * x ** 2 + l * x ** 4, x, 1); ex.append(E[0])
    L = np.linspace(0, 0.15, 200)
    ax.plot(lams, ex, 'o', color=INK, ms=5, label='מדויק (נומרי)')
    ax.plot(L, 0.5 + 0.75 * L, color=GIVEN, lw=2, label='סדר ראשון')
    ax.plot(L, 0.5 + 0.75 * L - 21 / 8 * L ** 2, color=GOAL, lw=2, label='סדר שני')
    ax.set_xlabel(r'$\lambda$', fontsize=10); ax.set_ylabel(r'$E_0$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q15-b')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.0))
    d = np.linspace(-3, 3, 300); g = 0.5
    ax.plot(d, d / 2, color=GR, ls='--'); ax.plot(d, -d / 2, color=GR, ls='--')
    ax.plot(d, np.sqrt(d ** 2 / 4 + g ** 2), color=GOAL, lw=2.2); ax.plot(d, -np.sqrt(d ** 2 / 4 + g ** 2), color=GIVEN, lw=2.2)
    ax.annotate('', xy=(0, g), xytext=(0, -g), arrowprops=dict(arrowstyle='<->', color=INK)); ax.text(0.1, -0.1, r'$2|V_{12}|$', fontsize=10)
    ax.set_xlabel(r'$E_1^{(0)}-E_2^{(0)}$', fontsize=10); ax.set_ylabel('אנרגיה', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q15-c')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.0))
    F = np.linspace(0, 1, 50)
    ax.plot(F, 3 * F, color=GOAL, lw=2); ax.plot(F, -3 * F, color=GIVEN, lw=2)
    ax.plot(F, 0 * F, color=AUX, lw=4)
    ax.text(1.02, 3, r'$\frac{1}{\sqrt{2}}(2s-2p_0)$', fontsize=9.5, va='center')
    ax.text(1.02, -3, r'$\frac{1}{\sqrt{2}}(2s+2p_0)$', fontsize=9.5, va='center')
    ax.text(1.02, 0, r'$2p_{\pm1}$', fontsize=9.5, va='center')
    ax.set_xlim(0, 1.45); ax.set_xlabel('שדה חשמלי', fontsize=8.6); ax.set_ylabel(r'$\Delta E/(ea_0\mathcal{E})$', fontsize=10); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q15-e1')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    N = 600; x = np.linspace(0, 1, N + 2)[1:-1]; h = x[1] - x[0]; V0 = 20.0
    V = np.where(x < 0.5, V0, 0.0)
    H = (np.diag(np.full(N, 1.0)) - 0.5 * np.diag(np.ones(N - 1), 1) - 0.5 * np.diag(np.ones(N - 1), -1)) / h ** 2 + np.diag(V)
    E = np.linalg.eigvalsh(H)[:8]; n = np.arange(1, 9); E0 = (n * np.pi) ** 2 / 2
    ax.plot(n, E - E0, 'o', color=INK, ms=6, label='מדויק')
    ax.axhline(V0 / 2, color=GOAL, lw=2, label='סדר ראשון')
    ax.set_xlabel(r'$n$', fontsize=10); ax.set_ylabel(r'$E_n-E_n^{(0)}$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    ax.set_ylim(0, 16)
    plt.tight_layout()


@fig('Q15-e2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.2))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(-0.6, 3.6)
    ax.plot([0.4, 2.2], [1.5, 1.5], color=INK, lw=2); ax.text(1.3, 1.7, 'n=2 (בוהר)', ha='center', fontsize=9)
    ax.plot([3.8, 5.6], [2.6, 2.6], color=GOAL, lw=2); ax.text(5.8, 2.6, r'$2p_{3/2}$', fontsize=10.5, va='center')
    ax.plot([3.8, 5.6], [0.4, 0.4], color=GIVEN, lw=2); ax.text(5.8, 0.4, r'$2s_{1/2},\ 2p_{1/2}$', fontsize=10.5, va='center')
    ax.plot([2.2, 3.8], [1.5, 2.6], color=GR, ls=':'); ax.plot([2.2, 3.8], [1.5, 0.4], color=GR, ls=':')
    ax.annotate('', xy=(3.5, 2.55), xytext=(3.5, 0.45), arrowprops=dict(arrowstyle='<->', color=INK)); ax.text(3.35, 1.5, r'$4.5\times10^{-5}$ eV', fontsize=9, ha='right')
    ax.plot([7.6, 9.2], [0.55, 0.55], color=AUX, lw=2); ax.plot([7.6, 9.2], [0.25, 0.25], color=GIVEN, lw=2)
    ax.text(8.4, 0.85, 'הזזת לאמב', fontsize=8.5, ha='center', color=AUX); ax.text(8.4, -0.25, 'מוגדל', fontsize=8, ha='center')
    plt.tight_layout()


@fig('Q15-y1')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.2))
    B = np.linspace(0, 1, 40)
    for j, gj, E0, c in [(1.5, 4 / 3, 2.5, GOAL), (0.5, 2 / 3, 0, GIVEN)]:
        for m in np.arange(-j, j + 1):
            ax.plot(B, E0 + gj * m * B, color=c, lw=1.7)
            ax.text(1.02, E0 + gj * m, r'$%+.1f$' % m, fontsize=8, va='center', color=c)
    ax.text(0.02, 2.75, r'$2p_{3/2}$', fontsize=10, color=GOAL); ax.text(0.02, 0.25, r'$2p_{1/2}$', fontsize=10, color=GIVEN)
    ax.set_xlim(0, 1.15); ax.set_xlabel(r'$\mu_BB$', fontsize=10); ax.set_yticks([]); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q15-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.0))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(-0.6, 3.2)
    ax.plot([0.5, 2.5], [1.2, 1.2], color=INK, lw=2); ax.text(1.5, 1.45, '1s', ha='center', fontsize=10)
    ax.plot([4, 6], [2.0, 2.0], color=GOAL, lw=2); ax.text(6.2, 2.0, 'F=1 (מקבילים)', fontsize=9, va='center')
    ax.plot([4, 6], [0.4, 0.4], color=GIVEN, lw=2); ax.text(6.2, 0.4, 'F=0 (הפוכים)', fontsize=9, va='center')
    ax.plot([2.5, 4], [1.2, 2.0], color=GR, ls=':'); ax.plot([2.5, 4], [1.2, 0.4], color=GR, ls=':')
    ax.annotate('', xy=(5, 0.45), xytext=(5, 1.95), arrowprops=dict(arrowstyle='-|>', color=AUX, lw=2))
    ax.text(4.85, 1.2, '21 cm', fontsize=10, color=AUX, ha='right')
    plt.tight_layout()


@fig('Q15-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    F = np.linspace(0, 1, 200)
    ax.plot(F, -0.5 * 4.5 * F ** 2, color=GIVEN, lw=2.2)
    ax.set_xlabel('שדה חשמלי', fontsize=8.6); ax.set_ylabel(r'$\Delta E_{1s}$', fontsize=10); ax.tick_params(labelsize=8)
    ax.text(0.45, -1.6, r'$-\frac{9}{4}\,(4\pi\varepsilon_0)a_0^3\,\mathcal{E}^2$', fontsize=11)
    plt.tight_layout()
