# Quantum course, math lesson M8: Hilbert space, Dirac delta, Sturm-Liouville
from scipy.special import eval_legendre as _P8


@fig('QM08-a')
def _():
    f, axs = plt.subplots(1, 3, figsize=(6.6, 2.5), sharey=True)
    xx = np.linspace(0, 1, 400); g = lambda x: np.sin(2 * np.pi * x) * np.exp(-x) + 0.5 * x
    for ax, N in zip(axs, [4, 12, 60]):
        x = (np.arange(N) + 0.5) / N
        ax.bar(x, g(x), width=1 / N * 0.85, color=GIVEN, alpha=0.7)
        ax.plot(xx, g(xx), color=GOAL, lw=1.5)
        ax.set_title(f'N={N}', fontsize=9); ax.tick_params(labelsize=7); ax.axhline(0, color=GR, lw=0.6)
    plt.tight_layout()


@fig('QM08-b')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    x = np.linspace(-2, 2, 1000)
    for e, c in [(0.5, GIVEN), (0.2, AUX), (0.08, GOAL)]:
        ax.plot(x, np.exp(-x ** 2 / (2 * e ** 2)) / (np.sqrt(2 * np.pi) * e), color=c, lw=1.8, label=r'$\epsilon=%g$' % e)
    ax.set_ylim(0, 5.2); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    ax.text(0.9, 3.5, 'שטח 1 תמיד', fontsize=9)
    plt.tight_layout()


@fig('QM08-c')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    N = 400; x = np.linspace(0, 1, N + 2)[1:-1]; h = x[1] - x[0]
    w = 1 + 3 * x  # nonuniform density
    L = (np.diag(np.full(N, 2.0)) - np.diag(np.ones(N - 1), 1) - np.diag(np.ones(N - 1), -1)) / h ** 2
    Wm = np.diag(1 / np.sqrt(w)); M = Wm @ L @ Wm
    lam, V = np.linalg.eigh(M)
    for k, c in zip(range(4), [GIVEN, GOAL, AUX, KEY]):
        y = V[:, k] / np.sqrt(w); y = y / np.abs(y).max() * np.sign(y[5])
        ax.plot(x, y, color=c, lw=1.8, label=r'$\lambda_%d=%.0f$' % (k + 1, lam[k]))
    ax.axhline(0, color=GR, lw=0.6); ax.legend(fontsize=8, frameon=False, ncol=4, loc='lower center'); ax.tick_params(labelsize=8)
    ax.set_ylim(-1.6, 1.1)
    plt.tight_layout()


@fig('QM08-e1')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    x = np.linspace(0, 1, 2000)
    ax.plot(x, np.where((x > 0) & (x < 1), 1.0, 0), color=GR, lw=3, alpha=0.6)
    for N, c in [(1, GIVEN), (5, AUX), (25, GOAL)]:
        s = sum(4 / (np.pi * n) * np.sin(n * np.pi * x) for n in range(1, N + 1, 2))
        ax.plot(x, s, color=c, lw=1.5, label='איברים: %d' % ((N + 1) // 2))
    ax.legend(fontsize=8.5, frameon=False, loc='lower center'); ax.tick_params(labelsize=8); ax.set_ylim(-0.1, 1.35)
    plt.tight_layout()


@fig('QM08-e2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    q = np.linspace(-3, 3, 2000)
    for Lh, c in [(2, GIVEN), (5, AUX), (15, GOAL)]:
        y = np.where(np.abs(q) < 1e-9, 2 * Lh, 2 * np.sin(q * Lh) / np.where(q == 0, 1, q))
        ax.plot(q, y / (2 * np.pi), color=c, lw=1.5, label=r'$L=%d$' % Lh)
    ax.axhline(0, color=GR, lw=0.6); ax.set_xlabel(r"$k-k'$", fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM08-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    x = np.linspace(-2.5, 2.5, 600); a = 1.5
    ax.plot(x, x ** 2 - a ** 2, color=INK, lw=1.6, label=r'$g(x)=x^2-a^2$')
    for s in (-a, a):
        ax.annotate('', xy=(s, 3.2), xytext=(s, 0), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=2.5))
        ax.text(s + 0.08, 2.6, r'$\frac{1}{2a}$', fontsize=12, color=GOAL)
    ax.axhline(0, color=GR, lw=0.6); ax.set_ylim(-2.5, 3.6); ax.legend(fontsize=8.5, frameon=False, loc='lower right'); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM08-y2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    x = np.linspace(-1, 1, 400)
    for n, c in zip(range(5), [GIVEN, GOAL, AUX, KEY, INK]):
        ax.plot(x, _P8(n, x), color=c, lw=1.8, label=r'$P_%d$' % n)
    ax.axhline(0, color=GR, lw=0.6); ax.legend(fontsize=8.5, frameon=False, ncol=5, loc='lower center'); ax.tick_params(labelsize=8)
    ax.set_ylim(-1.25, 1.1)
    plt.tight_layout()


@fig('QM08-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    x = np.linspace(0, 1, 400)
    ax.plot(x, np.sin(np.pi * x), color=GR, lw=4, alpha=0.6, label=r'$\sin\pi x$  ($\pi^2\approx9.87$)')
    ax.plot(x, 4 * x * (1 - x), color=GOAL, lw=2, ls='--', label=r'$4x(1-x)$  ($10$)')
    ax.legend(fontsize=8.5, frameon=False, loc='lower center'); ax.tick_params(labelsize=8)
    plt.tight_layout()
