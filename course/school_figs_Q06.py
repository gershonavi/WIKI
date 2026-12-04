# Quantum course, unit 6: numerical wavefunctions — double well, anharmonic, bands


def _dw_q(x, b=4.0, a=1.6):
    return b * ((x / a) ** 2 - 1) ** 2


@fig('Q06-a')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.4))
    x = np.linspace(-3.2, 3.2, 1400); V = _dw_q(x)
    E, U = fd_eigs_q(V, x, 4)
    levels_q(ax, x, V, E, U, scale=0.9, vmax=8)
    ax.set_xlim(-3.2, 3.9)
    plt.tight_layout()


@fig('Q06-b')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    x = np.linspace(-3.5, 3.5, 900)
    bs = np.linspace(1.5, 9, 14); dE = []
    for b in bs:
        E, U = fd_eigs_q(_dw_q(x, b), x, 2); dE.append(E[1] - E[0])
    ax.semilogy(bs, dE, 'o-', color=GOAL, lw=2, ms=4)
    ax.set_xlabel('גובה המחסום', fontsize=8.6); ax.set_ylabel('פיצול', fontsize=8.6); ax.tick_params(labelsize=8)
    ax.set_title('דעיכה מעריכית בגובה המחסום', fontsize=9)
    plt.tight_layout()


@fig('Q06-c')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.9), gridspec_kw={'width_ratios': [1.2, 1]})
    x = np.linspace(-3.2, 3.2, 1000); V = _dw_q(x)
    E, U = fd_eigs_q(V, x, 2); dE = E[1] - E[0]; Tt = np.pi / dE
    for t, c in [(0, GIVEN), (Tt / 2, AUX), (Tt, GOAL)]:
        psi = (U[:, 0] + U[:, 1] * np.exp(-1j * dE * t)) / np.sqrt(2)
        a1.plot(x, np.abs(psi) ** 2, color=c, lw=1.8)
    a1.set_yticks([]); a1.tick_params(labelsize=8); a1.set_xlabel(r'$x$', fontsize=10)
    yt = a1.get_ylim()[1]
    a1.text(-2.9, yt * 0.85, 'התחלה', color=GIVEN, fontsize=8.5)
    a1.text(-0.45, yt * 0.55, 'באמצע', color=AUX, fontsize=8.5)
    a1.text(2.0, yt * 0.85, 'סוף', color=GOAL, fontsize=8.5)
    t = np.linspace(0, 2 * Tt, 400)
    a2.plot(t / Tt, np.cos(dE * t / 2) ** 2, color=GIVEN, lw=2, label='שמאל')
    a2.plot(t / Tt, np.sin(dE * t / 2) ** 2, color=GOAL, lw=2, label='ימין')
    a2.set_xlabel(r'$t\,\Delta E/\pi\hbar$', fontsize=9.5); a2.legend(fontsize=8.5, frameon=False); a2.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q06-e1')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 3.0))
    x = np.linspace(-4.5, 4.5, 1200)
    for ax, V, ttl in [(a1, 0.5 * x ** 2, r'$x^2/2$'), (a2, x ** 4, r'$x^4$')]:
        E, U = fd_eigs_q(V, x, 5)
        levels_q(ax, x, V, E, U, scale=0.5, vmax=12)
        ax.set_xlim(-3, 3); ax.set_title(ttl, fontsize=10)
    plt.tight_layout()


@fig('Q06-e2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.2))
    x = np.linspace(-1.5, 8, 1500); D, al = 10.0, 0.7
    V = D * (1 - np.exp(-al * x)) ** 2
    E, U = fd_eigs_q(V, x, 14)
    ax.plot(x, V, color=INK, lw=1.8)
    for e in E[E < D]:
        xs = x[V <= e]; ax.plot([xs.min(), xs.max()], [e, e], color=GOAL, lw=1.3)
    ax.axhline(D, color=GR, ls='--', lw=1); ax.text(6, D + 0.3, 'פירוק', fontsize=8.5, color=INK)
    ax.set_ylim(0, 12); ax.set_xlim(-1.2, 8); ax.set_xlabel(r'$r - r_e$', fontsize=10); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q06-y1')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.2))
    x = np.linspace(0, 12, 1500); V = x.copy()
    E, U = fd_eigs_q(V, x, 4)
    levels_q(ax, x, V, E, U, scale=0.8, vmax=9)
    ax.axvline(0, color=INK, lw=3); ax.set_xlim(-0.3, 10); ax.set_xlabel(r'$z$', fontsize=10)
    ax.text(5.5, 1.0, r'$V=mgz$', fontsize=10, color=INK)
    plt.tight_layout()


@fig('Q06-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    x = np.linspace(-4, 4, 900); ws = np.linspace(1.0, 2.2, 10); dE = []
    for a in ws:
        E, U = fd_eigs_q(_dw_q(x, 4.0, a), x, 2); dE.append(E[1] - E[0])
    ax.semilogy(2 * ws, dE, 's-', color=GIVEN, lw=2, ms=4)
    ax.set_xlabel('מרחק בין הבורות', fontsize=8.6); ax.set_ylabel('פיצול', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q06-y3')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 3.0), gridspec_kw={'width_ratios': [1.4, 1]})
    x = np.linspace(0.5, 6.5, 2400)
    V = 30 * np.sin(np.pi * x) ** 2
    E, U = fd_eigs_q(V, x, 12)
    a1.plot(x, V, color=INK, lw=1.4)
    for i, e in enumerate(E):
        a1.plot([0.5, 6.5], [e, e], color=[GIVEN, GOAL][i // 6], lw=1)
    a1.set_ylim(0, 32); a1.set_xticks([]); a1.tick_params(labelsize=8); a1.set_title('שישה בורות', fontsize=9)
    for i, e in enumerate(E):
        a2.plot([0, 1], [e, e], color=[GIVEN, GOAL][i // 6], lw=1.2)
    a2.set_xticks([]); a2.set_ylim(0, 32); a2.tick_params(labelsize=8); a2.set_title('פסים', fontsize=9)
    plt.tight_layout()
