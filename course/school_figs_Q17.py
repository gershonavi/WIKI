# Quantum course, unit 17: time-dependent perturbations, Fermi's golden rule


@fig('Q17-a')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    D = np.linspace(-10, 10, 1500)
    for t, c in [(1, GIVEN), (2, AUX), (4, GOAL)]:
        y = np.where(np.abs(D) < 1e-9, t ** 2, np.sin(D * t / 2) ** 2 / (D / 2) ** 2)
        ax.plot(D, y, color=c, lw=1.8, label=r'$t=%d$' % t)
    ax.set_xlabel(r'$\Delta=\omega-\omega_{fi}$', fontsize=10); ax.set_ylabel(r'$P\ /\ |V_{fi}|^2$', fontsize=10)
    ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q17-b')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    t = np.linspace(0, 6, 300)
    ax.plot(t, 0.5 * t ** 2 / 9, color=GIVEN, lw=2, label='רמה בודדת בתהודה')
    ax.plot(t, 0.25 * t, color=GOAL, lw=2.2, label='רצף של רמות')
    ax.set_xlabel(r'$t$', fontsize=10); ax.set_ylabel('הסתברות מעבר', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q17-c')
def _():
    f, axs = plt.subplots(1, 3, figsize=(6.6, 2.6))
    for ax, ttl in zip(axs, ['בליעה', 'פליטה מאולצת', 'פליטה ספונטנית']):
        ax.axis('off'); ax.set_xlim(0, 4); ax.set_ylim(0, 4); ax.set_title(ttl, fontsize=9.5)
        ax.plot([0.8, 3.2], [3.2, 3.2], color=INK, lw=2); ax.plot([0.8, 3.2], [0.8, 0.8], color=INK, lw=2)
    def wav(ax, x0, y, c):
        xx = np.linspace(x0, x0 + 0.7, 60); ax.plot(xx, y + 0.12 * np.sin(18 * xx), color=c, lw=1.5)
        ax.annotate('', xy=(x0 + 0.8, y), xytext=(x0 + 0.65, y), arrowprops=dict(arrowstyle='-|>', color=c))
    axs[0].add_patch(_Ci_av((2, 0.8), 0.14, fc=GIVEN)); wav(axs[0], 0.1, 2.0, GOAL)
    axs[0].annotate('', xy=(2, 3.05), xytext=(2, 0.95), arrowprops=dict(arrowstyle='-|>', color=GR, ls='--'))
    axs[1].add_patch(_Ci_av((2, 3.2), 0.14, fc=GIVEN)); wav(axs[1], 0.1, 2.0, GOAL); wav(axs[1], 2.9, 2.2, GOAL); wav(axs[1], 2.9, 1.8, GOAL)
    axs[1].annotate('', xy=(2, 0.95), xytext=(2, 3.05), arrowprops=dict(arrowstyle='-|>', color=GR, ls='--'))
    axs[2].add_patch(_Ci_av((2, 3.2), 0.14, fc=GIVEN)); wav(axs[2], 2.9, 2.0, GOAL)
    axs[2].annotate('', xy=(2, 0.95), xytext=(2, 3.05), arrowprops=dict(arrowstyle='-|>', color=GR, ls='--'))
    plt.tight_layout()


@fig('Q17-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.4))
    cols = [GIVEN, GOAL, AUX]
    for l in range(3):
        for n in range(l + 1, 4):
            E = -1 / n ** 2; ax.plot([l * 2, l * 2 + 1.2], [E, E], color=cols[l], lw=2)
            ax.text(l * 2 + 0.6, E + 0.035, f'{n}{"spd"[l]}', ha='center', fontsize=8.5)
    for (n1, l1), (n2, l2), c in [((2, 1), (1, 0), GOAL), ((3, 1), (1, 0), GOAL), ((3, 0), (2, 1), GIVEN), ((3, 2), (2, 1), AUX)]:
        x1 = l1 * 2 + 0.6; x2 = l2 * 2 + 0.6
        ax.annotate('', xy=(x2, -1 / n2 ** 2), xytext=(x1, -1 / n1 ** 2), arrowprops=dict(arrowstyle='-|>', color=c, lw=1.4))
    ax.annotate('', xy=(0.75, -1 / 1 ** 2), xytext=(0.75, -1 / 4), arrowprops=dict(arrowstyle='-|>', color=GR, lw=1.2, ls=':'))
    ax.text(0.85, -0.6, 'אסור', fontsize=8.5, color=GR)
    ax.set_xlim(-0.3, 5.5); ax.set_ylim(-1.1, 0.0); ax.axis('off')
    plt.tight_layout()


@fig('Q17-e2')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.8))
    t = np.linspace(0, 8, 300); tau = 1.6
    a1.plot(t, np.exp(-t / tau), color=GOAL, lw=2.2); a1.set_xlabel('זמן בננו-שניות', fontsize=8.6); a1.set_ylabel('אכלוס', fontsize=8.6); a1.tick_params(labelsize=8)
    w = np.linspace(-5, 5, 400); G = 1.0
    a2.plot(w, (G / 2) ** 2 / (w ** 2 + (G / 2) ** 2), color=GIVEN, lw=2.2)
    a2.annotate('', xy=(0.5, 0.5), xytext=(-0.5, 0.5), arrowprops=dict(arrowstyle='<->', color=INK)); a2.text(0.6, 0.47, r'$\Gamma=1/\tau$', fontsize=10)
    a2.set_xlabel(r'$\omega-\omega_0$', fontsize=10); a2.set_yticks([]); a2.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q17-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    wt = np.linspace(0, 4, 300)
    ax.plot(wt, wt ** 2 * np.exp(-wt ** 2 / 2), color=GOAL, lw=2.2)
    ax.set_xlabel(r'$\omega\tau$', fontsize=10); ax.set_ylabel(r'$P_{0\to1}$', fontsize=10); ax.set_yticks([]); ax.tick_params(labelsize=8)
    ax.text(0.15, 0.6, 'מהיר מדי: אין זמן', fontsize=8.5); ax.text(2.6, 0.45, 'אדיאבטי', fontsize=8.5)
    plt.tight_layout()


@fig('Q17-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.2))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(0, 4.2)
    lv = [(0.4, 'קרקע', 6), (3.6, 'שאיבה', 1), (2.6, 'רמה עליונה של הלייזר', 5), (1.3, 'רמה תחתונה', 0)]
    for y, lab, pop in lv:
        ax.plot([1, 4.5], [y, y], color=INK, lw=2); ax.text(4.8, y, lab, fontsize=8.6, va='center')
        for k in range(pop):
            ax.add_patch(_Ci_av((1.3 + k * 0.45, y + 0.15), 0.1, fc=GIVEN))
    ax.annotate('', xy=(1.5, 3.5), xytext=(1.5, 0.5), arrowprops=dict(arrowstyle='-|>', color=AUX, lw=2))
    ax.annotate('', xy=(3.9, 2.7), xytext=(3.9, 3.5), arrowprops=dict(arrowstyle='-|>', color=GR, lw=1.4, ls='--'))
    ax.annotate('', xy=(3.3, 1.4), xytext=(3.3, 2.5), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=2.4))
    ax.annotate('', xy=(4.2, 0.55), xytext=(4.2, 1.2), arrowprops=dict(arrowstyle='-|>', color=GR, lw=1.4, ls='--'))
    plt.tight_layout()


@fig('Q17-y3')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    nu = np.logspace(8, 15.5, 400); T = 300; h, k = 6.626e-34, 1.381e-23
    ax.loglog(nu, 1 / np.expm1(h * nu / (k * T)), color=GOAL, lw=2.2)
    ax.axhline(1, color=GR, ls=':')
    for x, lab in [(1e9, 'רדיו'), (1e12, 'אינפרא'), (5e14, 'אור')]:
        ax.axvline(x, color=GR, lw=0.6); ax.text(x * 1.2, 1e-12, lab, fontsize=8.5)
    ax.set_ylim(1e-14, 1e5); ax.set_xlabel(r'$\nu$  [Hz]', fontsize=10); ax.set_ylabel('מאולצת / ספונטנית', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()
