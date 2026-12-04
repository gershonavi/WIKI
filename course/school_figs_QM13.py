# Quantum course, math lesson M13: special relativity in brief


@fig('QM13-a')
def _():
    f, ax = plt.subplots(figsize=(4.6, 4.2))
    L = 2.2
    ax.fill_between([-L, 0, L], [L, 0, L], [L, L, L], color=AUX, alpha=0.12); ax.fill_between([-L, 0, L], [-L, 0, -L], [-L, -L, -L], color=AUX, alpha=0.12)
    ax.plot([-L, L], [-L, L], color=AUX, lw=1.4); ax.plot([-L, L], [L, -L], color=AUX, lw=1.4)
    ax.axhline(0, color=INK, lw=1); ax.axvline(0, color=INK, lw=1)
    b = 0.5
    ax.plot([-L * b, L * b], [-L, L], color=GOAL, lw=2); ax.plot([-L, L], [-L * b, L * b], color=GOAL, lw=2)
    ax.text(L * b + 0.05, L - 0.2, r"$ct'$", color=GOAL, fontsize=11); ax.text(L - 0.25, L * b + 0.08, r"$x'$", color=GOAL, fontsize=11)
    ax.text(0.05, L - 0.15, r'$ct$', fontsize=11); ax.text(L - 0.2, 0.08, r'$x$', fontsize=11)
    ax.text(-1.95, 1.25, 'חרוט האור', fontsize=8.5, color=AUX)
    ax.set_xlim(-L, L); ax.set_ylim(-L, L); ax.set_aspect('equal'); ax.axis('off')
    plt.tight_layout()


@fig('QM13-b')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    b = np.linspace(0, 0.995, 400)
    ax.plot(b, 1 / np.sqrt(1 - b ** 2), color=GOAL, lw=2.2)
    ax.set_xlabel(r'$v/c$', fontsize=10); ax.set_ylabel(r'$\gamma$', fontsize=10); ax.set_ylim(0, 10); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM13-c')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    p = np.linspace(-3, 3, 400)
    ax.plot(p, np.sqrt(p ** 2 + 1), color=GOAL, lw=2.2, label=r'$\sqrt{p^2c^2+m^2c^4}$')
    ax.plot(p, 1 + p ** 2 / 2, color=GIVEN, lw=1.6, ls='--', label=r'$mc^2+p^2/2m$')
    ax.plot(p, np.abs(p), color=GR, lw=1, ls=':', label=r'$|p|c$')
    ax.set_xlabel(r'$p/mc$', fontsize=10); ax.set_ylabel(r'$E/mc^2$', fontsize=10); ax.set_ylim(0, 4); ax.legend(fontsize=8.5, frameon=False, loc='upper center'); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM13-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    h = np.linspace(0, 15, 300); v = 0.995 * 3e8; tau = 2.2e-6; g = 1 / np.sqrt(1 - 0.995 ** 2)
    ax.semilogy(h, np.exp(-h * 1e3 / v / (g * tau)), color=GOAL, lw=2.2, label='יחסותי')
    ax.semilogy(h, np.exp(-h * 1e3 / v / tau), color=GIVEN, lw=1.8, ls='--', label='בלי התארכות זמן')
    ax.set_xlabel('מרחק בקילומטרים', fontsize=8.6); ax.set_ylabel('שבר שורד', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    ax.set_ylim(1e-10, 1.5)
    plt.tight_layout()


@fig('QM13-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    th = np.linspace(0, 180, 300)
    ax.plot(th, 2.426 * (1 - np.cos(np.radians(th))), color=GOAL, lw=2.2)
    ax.set_xlabel('זווית פיזור במעלות', fontsize=8.6); ax.set_ylabel(r'$\Delta\lambda$  [pm]', fontsize=10); ax.tick_params(labelsize=8); ax.set_xticks([0, 45, 90, 135, 180])
    plt.tight_layout()


@fig('QM13-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    v = np.linspace(0, 1, 300)
    for u, c in [(0.5, GIVEN), (0.9, GOAL)]:
        ax.plot(v, (u + v) / (1 + u * v), color=c, lw=2.2, label=r'$u=%gc$' % u)
        ax.plot(v, u + v, color=c, lw=1, ls=':')
    ax.axhline(1, color=INK, lw=1); ax.set_ylim(0, 2)
    ax.set_xlabel(r'$v/c$', fontsize=10); ax.set_ylabel(r'$w/c$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM13-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    b = np.linspace(-0.9, 0.9, 300)
    ax.plot(b, np.sqrt((1 + b) / (1 - b)), color=GOAL, lw=2.2, label='יחסותי')
    ax.plot(b, 1 + b, color=GIVEN, lw=1.6, ls='--', label='קלאסי')
    ax.set_xlabel(r'$v/c$', fontsize=10); ax.set_ylabel(r'$f_{\rm obs}/f$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM13-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.0))
    p = np.linspace(-3, 3, 400)
    ax.plot(p, np.sqrt(p ** 2 + 1), color=GOAL, lw=2.2); ax.plot(p, -np.sqrt(p ** 2 + 1), color=GIVEN, lw=2.2)
    ax.annotate('', xy=(0, 1), xytext=(0, -1), arrowprops=dict(arrowstyle='<->', color=INK)); ax.text(0.1, 0.0, r'$2mc^2$', fontsize=10)
    ax.axhline(0, color=GR, lw=0.6); ax.set_xlabel(r'$p/mc$', fontsize=10); ax.set_ylabel(r'$E/mc^2$', fontsize=10); ax.tick_params(labelsize=8)
    ax.text(1.6, 2.4, r'$E>0$', fontsize=10, color=GOAL); ax.text(1.6, -2.6, r'$E<0$', fontsize=10, color=GIVEN)
    plt.tight_layout()
