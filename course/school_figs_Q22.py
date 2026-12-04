# Quantum course, unit 22: Fermi gas and Bose-Einstein condensation


@fig('Q22-a')
def _():
    f, ax = plt.subplots(figsize=(4.4, 4.0))
    n = np.arange(-8, 9); KX, KY = np.meshgrid(n, n); r = np.hypot(KX, KY); kF = 6.2
    ax.plot(KX[r <= kF], KY[r <= kF], 'o', color=GIVEN, ms=4)
    ax.plot(KX[r > kF], KY[r > kF], 'o', color=GR, ms=2.5, alpha=0.5)
    t = np.linspace(0, 2 * np.pi, 300); ax.plot(kF * np.cos(t), kF * np.sin(t), color=GOAL, lw=2)
    ax.set_aspect('equal'); ax.set_xticks([]); ax.set_yticks([]); ax.set_xlabel(r'$k_x$', fontsize=10); ax.set_ylabel(r'$k_y$', fontsize=10)
    ax.text(kF * 0.72, kF * 0.75, r'$k_F$', fontsize=12, color=GOAL)
    plt.tight_layout()


@fig('Q22-b')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    E = np.linspace(0, 2, 400)
    for T, c in [(0.001, INK), (0.03, GIVEN), (0.1, AUX), (0.3, GOAL)]:
        ax.plot(E, 1 / (np.exp((E - 1) / T) + 1), color=c, lw=2, label=r'$kT=%g\,E_F$' % T if T > 0.005 else r'$T=0$')
    ax.set_xlabel(r'$E/E_F$', fontsize=10); ax.set_ylabel(r'$f(E)$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q22-c')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    T = np.linspace(0, 1.4, 300)
    ax.plot(T, np.where(T < 1, 1 - T ** 1.5, 0), color=GOAL, lw=2.4)
    ax.set_xlabel(r'$T/T_c$', fontsize=10); ax.set_ylabel(r'$N_0/N$', fontsize=10); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q22-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    E = np.linspace(0, 1.6, 400); g = np.sqrt(E)
    ax.plot(E, g, color=GR, lw=1.6, ls='--')
    ax.fill_between(E, g * (E <= 1), color=GIVEN, alpha=0.5, lw=0, label=r'$T=0$')
    ax.plot(E, g / (np.exp((E - 1) / 0.06) + 1), color=GOAL, lw=2, label=r'$T>0$')
    ax.set_xlabel(r'$E/E_F$', fontsize=10); ax.set_ylabel(r'$g(E)f(E)$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q22-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    E = np.linspace(6.6, 7.4, 400); EF = 7.0; kT = 0.0259
    ax.plot(E, 1 / (np.exp((E - EF) / kT) + 1), color=GOAL, lw=2.2)
    ax.axvspan(EF - 2 * kT, EF + 2 * kT, color=AUX, alpha=0.2)
    ax.set_xlabel('אנרגיה באלקטרון-וולט', fontsize=8.6); ax.set_ylabel(r'$f(E)$', fontsize=10); ax.tick_params(labelsize=8)
    ax.text(7.1, 0.75, r'$\sim kT$', fontsize=10, color=AUX)
    plt.tight_layout()


@fig('Q22-y1')
def _():
    f, axs = plt.subplots(1, 3, figsize=(6.6, 2.5), sharey=True)
    x = np.linspace(-4, 4, 400)
    for ax, (fc, ttl) in zip(axs, [(0.0, r'$T>T_c$'), (0.4, r'$T\approx0.7T_c$'), (0.9, r'$T\ll T_c$')]):
        th = (1 - fc) * np.exp(-x ** 2 / 4) / np.sqrt(4 * np.pi); cd = fc * np.exp(-x ** 2 / 0.08) / np.sqrt(0.08 * np.pi)
        ax.fill_between(x, th + cd, color=GIVEN, alpha=0.3, lw=0); ax.plot(x, th + cd, color=GOAL, lw=1.6)
        ax.set_title(ttl, fontsize=10); ax.set_yticks([]); ax.set_xticks([]); ax.set_xlabel('מהירות', fontsize=8.6)
    plt.tight_layout()


@fig('Q22-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    M = np.linspace(0.1, 1.43, 300)
    R = 0.012 * M ** (-1 / 3) * np.sqrt(np.clip(1 - (M / 1.44) ** (4 / 3), 0, None))
    ax.plot(M, R * 109, color=GOAL, lw=2.2)
    ax.axvline(1.44, color=INK, ls='--'); ax.text(0.95, 2.3, 'גבול צ׳נדרסקהר', fontsize=8.6)
    ax.set_xlabel('מסה במסות שמש', fontsize=8.6); ax.set_ylabel('רדיוס ברדיוסי כדור הארץ', fontsize=8.0); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q22-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    T = np.linspace(0.01, 3, 400)
    Cb = np.where(T < 1, 1.925 * T ** 1.5, 1.5 + 0.425 * np.exp(-(T - 1) * 1.6))
    ax.plot(T, Cb, color=GIVEN, lw=2.2, label='בוזונים')
    ax.plot(T, 1.5 * np.tanh(np.pi ** 2 / 3 * T), color=GOAL, lw=2.2, label='פרמיונים')
    ax.axhline(1.5, color=GR, ls=':'); ax.set_xlabel(r'$T/T_c$  ,  $T/T_F$', fontsize=10); ax.set_ylabel(r'$C/Nk$', fontsize=10)
    ax.legend(fontsize=8.5, frameon=False, loc='lower right'); ax.tick_params(labelsize=8)
    plt.tight_layout()
