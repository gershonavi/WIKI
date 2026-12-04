# Quantum course, unit 5: finite well, step, barrier, tunnelling


@fig('Q05-a')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.4))
    x = np.linspace(-3, 3, 1500)
    V0 = 8.0
    V = np.where(np.abs(x) < 1, 0.0, V0)
    E, U = fd_eigs_q(V, x, 3)
    levels_q(ax, x, V, E, U, scale=0.9, vmax=9.5)
    ax.axvspan(-3, -1, color=GR, alpha=0.08); ax.axvspan(1, 3, color=GR, alpha=0.08)
    ax.text(-2.9, 8.5, 'אזור אסור', fontsize=8.5, color=INK); ax.text(1.1, 8.5, 'אזור אסור', fontsize=8.5, color=INK)
    ax.set_xlim(-3, 3.7)
    plt.tight_layout()


@fig('Q05-b')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    z0 = 4.0
    z = np.linspace(0.01, z0, 2000)
    rhs = np.sqrt(z0 ** 2 / z ** 2 - 1)
    t = np.tan(z); t[np.abs(t) > 8] = np.nan
    c = -1 / np.tan(z); c[np.abs(c) > 8] = np.nan
    ax.plot(z, t, color=GIVEN, lw=1.6, label=r'$\tan z$  (זוגי)'[:10] if False else r'$\tan z$')
    ax.plot(z, c, color=AUX, lw=1.6, label=r'$-\cot z$')
    ax.plot(z, rhs, color=GOAL, lw=2.2, label=r'$\sqrt{z_0^2/z^2-1}$')
    for fun, col in [(np.tan(z), GIVEN), (-1 / np.tan(z), AUX)]:
        d = fun - rhs
        idx = np.where((np.sign(d[:-1]) != np.sign(d[1:])) & (np.abs(fun[:-1]) < 8))[0]
        for i in idx:
            ax.plot(z[i], rhs[i], 'o', color=INK, ms=6)
    ax.set_ylim(0, 6); ax.set_xlim(0, z0 + 0.2); ax.set_xlabel(r'$z$', fontsize=10)
    ax.legend(fontsize=8.5, frameon=False, loc='upper right'); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q05-c')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.8))
    e = np.linspace(1.0001, 6, 300)
    R = ((np.sqrt(e) - np.sqrt(e - 1)) / (np.sqrt(e) + np.sqrt(e - 1))) ** 2
    a1.plot(e, R, color=GOAL, lw=2, label='החזרה'); a1.plot(e, 1 - R, color=GIVEN, lw=2, label='העברה')
    a1.set_xlabel(r'$E/V_0$', fontsize=10); a1.legend(fontsize=8.5, frameon=False); a1.tick_params(labelsize=8)
    a1.set_title('מעל המדרגה: יש החזרה', fontsize=9)
    x = np.linspace(-6, 3, 600)
    k, kap = 1.0, 0.8
    y = np.where(x < 0, np.cos(k * x + np.arctan(kap / k)) / np.cos(np.arctan(kap / k)), np.exp(-kap * x))
    a2.plot(x, y, color=GIVEN, lw=2); a2.axvspan(0, 3, color=GR, alpha=0.15)
    a2.set_title('מתחת למדרגה: גל דועך', fontsize=9); a2.tick_params(labelsize=8); a2.set_yticks([])
    plt.tight_layout()


@fig('Q05-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    z0s = np.linspace(0.1, 8, 400)
    N = np.ceil(2 * z0s / np.pi)
    ax.step(z0s, N, where='post', color=GOAL, lw=2)
    ax.axvline(4, color=GIVEN, ls='--', lw=1.2); ax.text(4.1, 1.3, r'$z_0=4$', fontsize=9.5, color=GIVEN)
    ax.set_xlabel(r'$z_0=\frac{a}{\hbar}\sqrt{2mV_0}$', fontsize=10); ax.set_ylabel('מספר מצבים קשורים', fontsize=8.6)
    ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q05-e2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    V0, a = 1.0, 3.0
    E = np.linspace(0.01, 3.0, 2000)
    T = np.empty_like(E)
    lo = E < V0
    kap = np.sqrt(2 * (V0 - E[lo])); T[lo] = 1 / (1 + V0 ** 2 * np.sinh(kap * a) ** 2 / (4 * E[lo] * (V0 - E[lo])))
    k2 = np.sqrt(2 * (E[~lo] - V0)); T[~lo] = 1 / (1 + V0 ** 2 * np.sin(k2 * a) ** 2 / (4 * E[~lo] * (E[~lo] - V0)))
    ax.plot(E / V0, T, color=GOAL, lw=2)
    ax.axvline(1, color=GR, ls=':'); ax.set_xlabel(r'$E/V_0$', fontsize=10); ax.set_ylabel(r'$T$', fontsize=10)
    ax.text(0.2, 0.15, 'מנהור', fontsize=9.5, color=GIVEN); ax.text(1.6, 0.6, 'תהודות', fontsize=9.5, color=AUX)
    ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q05-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    x = np.linspace(-4, 4, 600)
    ax.plot(x, np.exp(-np.abs(x)), color=GIVEN, lw=2.2)
    ax.annotate('', xy=(0, -0.35), xytext=(0, 0.0), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=2))
    ax.text(0.15, -0.3, r'$-\alpha\,\delta(x)$', fontsize=10, color=GOAL)
    ax.text(1.5, 0.6, r'$\psi=\sqrt{\kappa}\,e^{-\kappa|x|}$', fontsize=10, color=GIVEN)
    ax.axhline(0, color=GR, lw=0.6); ax.set_ylim(-0.45, 1.15); ax.tick_params(labelsize=8); ax.set_yticks([])
    plt.tight_layout()


@fig('Q05-y2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    r = np.linspace(0, 6, 1200); R = 1.0; E = 1.2
    V = np.where(r < R, -3.0, 4.0 / np.maximum(r, 1e-6))
    ax.plot(r, V, color=INK, lw=1.8); ax.axhline(E, color=GOAL, lw=1, ls='--')
    rt = 4.0 / E
    ax.axvspan(R, rt, color=GR, alpha=0.12)
    inside = r < R
    ax.plot(r[inside], E + 0.6 * np.sin(9 * r[inside]), color=GIVEN, lw=1.6)
    mid = (r >= R) & (r <= rt)
    ax.plot(r[mid], E + 0.6 * np.sin(9 * R) * np.exp(-1.6 * (r[mid] - R)), color=GIVEN, lw=1.6)
    out = r > rt
    amp = 0.6 * abs(np.sin(9 * R)) * np.exp(-1.6 * (rt - R))
    ax.plot(r[out], E + amp * np.sin(5 * (r[out] - rt)), color=GIVEN, lw=1.6)
    ax.set_ylim(-3.5, 4.5); ax.set_xlabel(r'$r$', fontsize=10); ax.set_yticks([]); ax.tick_params(labelsize=8)
    ax.text(1.05, 3.8, 'מחסום קולון', fontsize=9, color=INK)
    plt.tight_layout()


@fig('Q05-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    d = np.linspace(3, 10, 200)  # angstrom
    kap = 1.09
    I = np.exp(-2 * kap * (d - 3))
    ax.semilogy(d, I, color=GOAL, lw=2.2)
    ax.set_xlabel('מרחק (אנגסטרם)', fontsize=8.6); ax.set_ylabel('זרם (יחסי)', fontsize=8.6); ax.tick_params(labelsize=8)
    ax.set_title('פי 9 לכל אנגסטרם', fontsize=9)
    plt.tight_layout()
