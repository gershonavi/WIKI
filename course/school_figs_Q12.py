# Quantum course, unit 12: angular momentum


@fig('Q12-a')
def _():
    f, ax = plt.subplots(figsize=(5.4, 4.0))
    l = 2; L = np.sqrt(l * (l + 1))
    t = np.linspace(-np.pi / 2, np.pi / 2, 200)
    ax.plot(L * np.cos(t), L * np.sin(t), color=GR, lw=1, ls=':')
    cols = [GIVEN, AUX, KEY, GOAL, INK]
    for k, m in enumerate(range(-l, l + 1)):
        x = np.sqrt(L ** 2 - m ** 2)
        ax.annotate('', xy=(x, m), xytext=(0, 0), arrowprops=dict(arrowstyle='-|>', color=cols[k], lw=2))
        ax.plot([-0.2, 0.2], [m, m], color=INK, lw=1)
        ax.text(-0.35, m, r'$%+d\hbar$' % m if m else r'$0$', ha='right', va='center', fontsize=10)
        ax.plot([x - 0.25, x + 0.25], [m, m], color=cols[k], lw=0.8, ls=':')
    ax.axvline(0, color=INK, lw=1); ax.text(0.1, 2.75, r'$L_z$', fontsize=11)
    ax.text(1.4, -2.75, r'$|\mathbf{L}|=\sqrt{6}\,\hbar$', fontsize=11, color=INK)
    ax.set_xlim(-1.3, 3.0); ax.set_ylim(-3.0, 3.0); ax.set_aspect('equal'); ax.axis('off')
    plt.tight_layout()


@fig('Q12-b')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.4))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(-2.7, 2.9)
    j = 1.5
    for m in np.arange(-j, j + 1):
        ax.plot([3, 7], [m * 1.5, m * 1.5], color=INK, lw=1.6)
        ax.text(1.7, m * 1.5, r'$m=%s$' % ({1.5: r'\frac{3}{2}', 0.5: r'\frac{1}{2}', -0.5: r'-\frac{1}{2}', -1.5: r'-\frac{3}{2}'}[m]), fontsize=10, va='center')
    for m in np.arange(-j, j):
        c = np.sqrt(j * (j + 1) - m * (m + 1))
        ax.annotate('', xy=(4, (m + 1) * 1.5 - 0.08), xytext=(4, m * 1.5 + 0.08), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=1.8))
        ax.text(4.2, m * 1.5 + 0.75, r'$\sqrt{%g}$' % round(c * c, 3), fontsize=10, color=GOAL, va='center')
    ax.text(4, 2.6, r'$J_+$', fontsize=12, color=GOAL, ha='center')
    ax.text(7.3, 0, r'$j=\frac{3}{2}$', fontsize=12)
    plt.tight_layout()


@fig('Q12-c')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 3.0), gridspec_kw={'width_ratios': [1, 1.4]})
    for J in range(6):
        E = J * (J + 1)
        a1.plot([0, 1], [E, E], color=GIVEN, lw=1.8); a1.text(1.1, E, r'$J=%d$' % J, fontsize=8.5, va='center')
    a1.set_xlim(-0.1, 1.9); a1.set_xticks([]); a1.set_ylabel(r'$E/B$', fontsize=10); a1.tick_params(labelsize=8)
    for J in range(5):
        x = 2 * (J + 1)
        a2.plot([x, x], [0, (2 * J + 3) * np.exp(-(J + 1) * (J + 2) / 12)], color=GOAL, lw=3)
    a2.set_xlabel(r'$\Delta E/B$', fontsize=10); a2.set_yticks([]); a2.tick_params(labelsize=8); a2.set_title('קווים במרווחים שווים', fontsize=9)
    plt.tight_layout()


@fig('Q12-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    l = 2; ms = np.arange(-l, l + 1)
    ax.bar(ms - 0.18, 0.5 * (l * (l + 1) - ms ** 2), 0.36, color=GIVEN, label=r'$\langle L_x^2\rangle$')
    ax.bar(ms + 0.18, ms ** 2, 0.36, color=GOAL, label=r'$\langle L_z^2\rangle$')
    ax.set_xlabel(r'$m$', fontsize=10); ax.set_ylabel(r'$\hbar^2$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q12-e2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.8))
    B = 57.6; kT = 6250.0  # GHz units for CO at 300 K
    for J in range(0, 40):
        nu = 2 * B * (J + 1); I = (2 * J + 1) * np.exp(-B * J * (J + 1) / kT) * (J + 1)
        ax.plot([nu, nu], [0, I], color=GOAL, lw=1.6)
    ax.set_xlabel(r'$\nu$  [GHz]', fontsize=10); ax.set_yticks([]); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q12-y1')
def _():
    f, axs = plt.subplots(1, 3, figsize=(6.4, 2.3))
    s = 1 / np.sqrt(2)
    Lx = s * np.array([[0, 1, 0], [1, 0, 1], [0, 1, 0]]); Ly = s * np.array([[0, -1, 0], [1, 0, -1], [0, 1, 0]]); Lz = np.diag([1, 0, -1])
    for ax, M, ttl in [(axs[0], Lx, r'$L_x$'), (axs[1], Ly, r'$L_y/i$'), (axs[2], Lz, r'$L_z$')]:
        ax.imshow(M, cmap='RdBu_r', vmin=-1.1, vmax=1.1)
        for i in range(3):
            for j in range(3):
                v = M[i, j]
                ax.text(j, i, '0' if abs(v) < 1e-9 else ('%+.2f' % v).replace('+', ''), ha='center', va='center', fontsize=8.5)
        ax.set_xticks([]); ax.set_yticks([]); ax.set_title(ttl, fontsize=10)
    plt.tight_layout()


@fig('Q12-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    ax.bar([-1, 0, 1], [0.25, 0.5, 0.25], color=[GIVEN, GOAL, GIVEN], width=0.5)
    for x, p in zip([-1, 0, 1], ['1/4', '1/2', '1/4']):
        ax.text(x, [0.25, 0.5, 0.25][x + 1] + 0.02, p, ha='center', fontsize=10)
    ax.set_xticks([-1, 0, 1]); ax.set_xlabel(r'$L_x/\hbar$', fontsize=10); ax.set_ylim(0, 0.62); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q12-y3')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    B = np.linspace(0, 1, 50)
    for l, E0, c in [(1, 0, GIVEN), (2, 5, GOAL)]:
        for m in range(-l, l + 1):
            ax.plot(B, E0 + m * B, color=c, lw=1.6)
            ax.text(1.02, E0 + m, r'$%+d$' % m if m else '0', fontsize=8, va='center', color=c)
    ax.set_xlabel(r'$B$', fontsize=10); ax.set_ylabel('אנרגיה', fontsize=8.6); ax.set_yticks([]); ax.tick_params(labelsize=8)
    ax.text(0.02, 0.3, r'$\ell=1$', fontsize=10, color=GIVEN); ax.text(0.02, 5.3, r'$\ell=2$', fontsize=10, color=GOAL)
    ax.set_xlim(0, 1.1)
    plt.tight_layout()
