# Quantum course, math lesson M4: waves and Fourier analysis


@fig('QM04-a')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    x = np.linspace(-np.pi, np.pi, 1000)
    sq = np.sign(np.sin(x))
    ax.plot(x, sq, color=GR, lw=1.2)
    for N, c in [(1, GIVEN), (3, AUX), (9, KEY), (31, GOAL)]:
        s = sum(4 / (np.pi * n) * np.sin(n * x) for n in range(1, N + 1, 2))
        ax.plot(x, s, color=c, lw=1.4, label=f'N={N}')
    ax.legend(fontsize=8, frameon=False, ncol=4, loc='lower right'); ax.tick_params(labelsize=8)
    ax.set_ylim(-1.5, 1.5); ax.set_xticks([-np.pi, 0, np.pi]); ax.set_xticklabels([r'$-\pi$', '0', r'$\pi$'])
    plt.tight_layout()


@fig('QM04-b')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.8))
    x = np.linspace(-6, 6, 500); k = np.linspace(-6, 6, 500)
    for s, c in [(0.5, GOAL), (2.0, GIVEN)]:
        a1.plot(x, np.exp(-x ** 2 / (4 * s ** 2)), color=c, lw=2, label=r'$\sigma_x=%.1f$' % s)
        sk = 1 / (2 * s)
        a2.plot(k, np.exp(-k ** 2 / (4 * sk ** 2)), color=c, lw=2, label=r'$\sigma_k=%.2f$' % sk)
    a1.set_title('במקום', fontsize=9); a2.set_title('במספר הגל', fontsize=9)
    for a in (a1, a2):
        a.legend(fontsize=8, frameon=False); a.tick_params(labelsize=8); a.set_yticks([])
    plt.tight_layout()


@fig('QM04-c')
def _():
    f, ax = plt.subplots(figsize=(6.4, 2.9))
    x = np.linspace(-30, 30, 2000)
    k0, dk = 2.0, 0.25
    ks = np.linspace(k0 - 4 * dk, k0 + 4 * dk, 41)
    w = np.exp(-(ks - k0) ** 2 / (2 * dk ** 2))
    psi = sum(wi * np.exp(1j * ki * x) for wi, ki in zip(w, ks)); psi /= np.abs(psi).max()
    ax.plot(x, psi.real, color=GIVEN, lw=1.0, label=r'$\mathrm{Re}\,\psi$')
    ax.plot(x, np.abs(psi), color=GOAL, lw=2, label='מעטפת')
    ax.plot(x, -np.abs(psi), color=GOAL, lw=2)
    ax.legend(fontsize=8.5, frameon=False, loc='upper right'); ax.tick_params(labelsize=8); ax.set_yticks([])
    ax.set_title('סכום של גלים מישוריים עם מספרי גל קרובים', fontsize=9)
    plt.tight_layout()


@fig('QM04-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    n = np.arange(1, 16)
    b = np.where(n % 2 == 1, 4 / (np.pi * n), 0)
    ax.bar(n, b, color=[GOAL if v > 0 else GR for v in b], alpha=0.8)
    ax.set_xlabel(r'$n$', fontsize=10); ax.set_ylabel(r'$b_n$', fontsize=10)
    ax.text(6, 1.0, r'$b_n=\frac{4}{n\pi}$', fontsize=11, color=GOAL)
    ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM04-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    sig = np.linspace(0.3, 3, 50)
    ax.plot(sig, 1 / (2 * sig), color=GOAL, lw=2.2, label=r'$\sigma_k=1/(2\sigma_x)$')
    ax.fill_between(sig, 0, 1 / (2 * sig), color=GR, alpha=0.15)
    ax.text(0.5, 0.25, 'אסור', fontsize=10, color=INK)
    ax.set_xlabel(r'$\sigma_x$', fontsize=10); ax.set_ylabel(r'$\sigma_k$', fontsize=10)
    ax.legend(fontsize=9, frameon=False); ax.tick_params(labelsize=8); ax.set_ylim(0, 1.8)
    plt.tight_layout()


@fig('QM04-y1')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.8))
    x = np.linspace(-3, 3, 600); k = np.linspace(-20, 20, 800)
    for a, c in [(0.5, GOAL), (1.5, GIVEN)]:
        a1.plot(x, (np.abs(x) < a).astype(float), color=c, lw=2, label=r'$a=%.1f$' % a)
        a2.plot(k, 2 * a * np.sinc(k * a / np.pi), color=c, lw=2)
    a1.legend(fontsize=8, frameon=False); a1.set_title('פונקציית מלבן', fontsize=9); a2.set_title('ההתמרה: sinc', fontsize=9)
    for a in (a1, a2):
        a.tick_params(labelsize=8); a.axhline(0, color=GR, lw=0.6)
    plt.tight_layout()


@fig('QM04-y2')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.8))
    rng = np.random.default_rng(4)
    sig = rng.normal(0, 1, 64) * np.exp(-np.linspace(-3, 3, 64) ** 2)
    F = np.fft.fft(sig) / np.sqrt(64)
    a1.bar(range(64), sig ** 2, color=GIVEN, width=1); a2.bar(range(64), np.abs(F) ** 2, color=GOAL, width=1)
    a1.set_title('סכום = %.3f' % (sig ** 2).sum(), fontsize=9); a2.set_title('סכום = %.3f' % (np.abs(F) ** 2).sum(), fontsize=9)
    for a in (a1, a2):
        a.set_xticks([]); a.tick_params(labelsize=7)
    plt.tight_layout()


@fig('QM04-y3')
def _():
    f, ax = plt.subplots(figsize=(6.4, 2.9))
    x = np.linspace(-10, 40, 3000)
    s0, k0 = 1.0, 2.0
    for t, c in [(0, GIVEN), (5, AUX), (10, KEY), (15, GOAL)]:
        st = s0 * np.sqrt(1 + (t / (2 * s0 ** 2)) ** 2)
        p = np.exp(-(x - k0 * t) ** 2 / (2 * st ** 2)) / np.sqrt(2 * np.pi * st ** 2)
        ax.plot(x, p, color=c, lw=2, label=r'$t=%d$' % t)
    ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    ax.set_title('החבילה נעה ומתרחבת', fontsize=9); ax.set_xlabel(r'$x$', fontsize=10)
    plt.tight_layout()
