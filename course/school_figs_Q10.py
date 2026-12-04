# Quantum course, unit 10: Schroedinger, Heisenberg and interaction pictures


def _evolve10(x, V, psi0, ts, k=120):
    E, U = fd_eigs_q(V, x, k)
    dx = x[1] - x[0]
    c = U.T @ psi0 * dx / np.sum(U[:, 0] ** 2 * dx)
    nrm = np.sum(U ** 2, axis=0) * dx
    c = (U.T @ psi0) * dx / nrm
    out = []
    for t in ts:
        out.append(U @ (c * np.exp(-1j * E * t)))
    return np.array(out)


@fig('Q10-a')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 3.0))
    t = np.linspace(0, 2 * np.pi, 200)
    for ax, ttl in [(a1, 'תמונת שרדינגר'), (a2, 'תמונת הייזנברג')]:
        ax.plot(np.cos(t), np.sin(t), color=GR, lw=0.8); ax.set_aspect('equal'); ax.axis('off')
        ax.set_xlim(-1.4, 1.4); ax.set_ylim(-1.4, 1.5); ax.set_title(ttl, fontsize=9.5)
    for th, al in [(0.3, 0.35), (0.9, 0.65), (1.5, 1.0)]:
        a1.annotate('', xy=(np.cos(th), np.sin(th)), xytext=(0, 0), arrowprops=dict(arrowstyle='-|>', color=GIVEN, lw=2, alpha=al))
        a2.plot([0, 1.2 * np.cos(-th)], [0, 1.2 * np.sin(-th)], color=GOAL, lw=2.4, alpha=al)
    a1.plot([0, 1.2], [0, 0], color=GOAL, lw=2.4)
    a2.annotate('', xy=(np.cos(0.3), np.sin(0.3)), xytext=(0, 0), arrowprops=dict(arrowstyle='-|>', color=GIVEN, lw=2))
    a1.text(-1.3, -1.35, 'המצב זז, הציר קבוע', fontsize=8.5); a2.text(-1.3, -1.35, 'הציר זז, המצב קבוע', fontsize=8.5)
    plt.tight_layout()


@fig('Q10-b')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.9), sharey=True)
    x = np.linspace(-7, 7, 700); dx = x[1] - x[0]
    ts = np.linspace(0, 12, 240)
    for ax, V, F, ttl in [(a1, 0.5 * x ** 2, lambda q: -q, 'הרמוני'), (a2, 0.05 * x ** 4, lambda q: -0.2 * q ** 3, 'רביעי')]:
        psi0 = np.exp(-(x - 2.5) ** 2 / 2) * np.pi ** -0.25
        P = _evolve10(x, V, psi0, ts, 160)
        xm = np.sum(np.abs(P) ** 2 * x, axis=1) * dx
        q, v = 2.5, 0.0; qs = []; dt = ts[1] - ts[0]
        for _ in ts:
            qs.append(q)
            for _ in range(20):
                v += F(q) * dt / 40; q += v * dt / 20; v += F(q) * dt / 40
        ax.plot(ts, qs, color=GR, lw=3, alpha=0.7, label='קלאסי')
        ax.plot(ts, xm, color=GOAL, lw=1.6, label=r'$\langle x\rangle$')
        ax.set_title(ttl, fontsize=9.5); ax.set_xlabel(r'$t$', fontsize=10); ax.tick_params(labelsize=8)
    a1.legend(fontsize=8.5, frameon=False, loc='lower left')
    plt.tight_layout()


@fig('Q10-c')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.8), sharey=True)
    t = np.linspace(0, 10, 2000); W = 20.0; Om = 1.0
    c2 = np.sin(Om * t / 2)
    a1.plot(t, c2 * np.cos(W * t), color=GIVEN, lw=0.8); a1.set_title('תמונת שרדינגר', fontsize=9.5)
    a2.plot(t, c2, color=GOAL, lw=2); a2.set_title('תמונת האינטראקציה', fontsize=9.5)
    for ax in (a1, a2):
        ax.set_xlabel(r'$t$', fontsize=10); ax.tick_params(labelsize=8); ax.axhline(0, color=GR, lw=0.5)
    a1.set_ylabel(r'${\rm Re}\,c_2$', fontsize=10)
    plt.tight_layout()


@fig('Q10-e1')
def _():
    f, ax = plt.subplots(figsize=(4.6, 3.6))
    t = np.linspace(0, 2 * np.pi, 300)
    ax.plot(2 * np.cos(t), -2 * np.sin(t), color=GIVEN, lw=2)
    for k, c in zip(range(4), [GOAL, AUX, KEY, INK]):
        th = k * np.pi / 2; ax.plot(2 * np.cos(th), -2 * np.sin(th), 'o', color=c, ms=8)
        ax.text(2.35 * np.cos(th) - 0.15, -2.35 * np.sin(th) - 0.1, r'$\omega t=%s$' % ['0', r'\pi/2', r'\pi', r'3\pi/2'][k], fontsize=9, color=c)
    ax.set_aspect('equal'); ax.axhline(0, color=GR, lw=0.5); ax.axvline(0, color=GR, lw=0.5)
    ax.set_xlim(-3.2, 3.2); ax.set_ylim(-3.0, 3.0)
    ax.set_xlabel(r'$\langle x\rangle$', fontsize=10); ax.set_ylabel(r'$\langle p\rangle/m\omega$', fontsize=10); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q10-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    t = np.linspace(0, 5, 300)
    for s0, c in [(0.3, GOAL), (0.7, GIVEN), (1.5, AUX)]:
        ax.plot(t, np.sqrt(s0 ** 2 + (t / (2 * s0)) ** 2), color=c, lw=2, label=r'$\sigma_0=%g$' % s0)
    ax.set_xlabel(r'$t$', fontsize=10); ax.set_ylabel(r'$\sigma_x(t)$', fontsize=10)
    ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q10-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    t = np.linspace(0, 2, 200)
    ax.plot(t, 3 * t - 0.5 * 4 * t ** 2, color=GOAL, lw=2)
    for tt, c in [(0, GIVEN), (0.75, AUX), (1.5, KEY)]:
        xc = 3 * tt - 2 * tt ** 2; s = np.sqrt(0.05 + 0.15 * tt ** 2)
        ax.add_patch(_Re_av((tt - 0.04, xc - s), 0.08, 2 * s, color=c, alpha=0.5))
    ax.set_xlabel(r'$t$', fontsize=10); ax.set_ylabel(r'$\langle x\rangle$', fontsize=10); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q10-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    t = np.linspace(0, 6, 300)
    for dE, c in [(0.5, GIVEN), (2.0, GOAL)]:
        ax.plot(t, np.exp(-(dE * t) ** 2), color=c, lw=2, label=r'$\Delta E=%g$' % dE)
    ax.set_xlabel(r'$t$', fontsize=10); ax.set_ylabel(r'$|\langle\psi(0)|\psi(t)\rangle|^2$', fontsize=10)
    ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q10-y3')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    x = np.linspace(-30, 30, 1500); dx = x[1] - x[0]
    V = 1.3 * np.exp(-x ** 2 / 1.0)
    psi0 = np.exp(-(x + 10) ** 2 / 8 + 1.5j * x)
    psi0 /= np.sqrt(np.sum(np.abs(psi0) ** 2) * dx)
    E, U = fd_eigs_q(V, x, 400)
    c = (U.T @ psi0) * dx / (np.sum(U ** 2, axis=0) * dx)
    P = U @ (c * np.exp(-1j * E * 13)); rho = np.abs(P) ** 2
    ax.fill_between(x, rho, color=GIVEN, alpha=0.5, lw=0)
    ax.plot(x, V * rho.max() / 1.3, color=INK, lw=1.4)
    xm = np.sum(rho * x) * dx
    ax.axvline(xm, color=GOAL, lw=2); ax.text(xm + 0.5, rho.max() * 0.9, r'$\langle x\rangle$', color=GOAL, fontsize=11)
    ax.set_xlim(-25, 25); ax.set_xlabel(r'$x$', fontsize=10); ax.set_yticks([]); ax.tick_params(labelsize=8)
    ax.text(-24, rho.max() * 0.9, 'מוחזר', fontsize=8.5); ax.text(17, rho.max() * 0.9, 'עבר', fontsize=8.5)
    plt.tight_layout()
