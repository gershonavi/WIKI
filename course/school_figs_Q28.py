# Quantum course, unit 28: quantum channels and decoherence


@fig('Q28-a')
def _():
    f, ax = plt.subplots(figsize=(6.4, 2.8))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(0, 3.4)
    bx_av(ax, 2.0, 1.7, 2.2, 1.2, 'מערכת', c=GIVEN, fs=10)
    for k in range(7):
        ax.add_patch(_Ci_av((5.8 + (k % 4) * 0.8, 1.2 + (k // 4) * 1.0), 0.22, fc=GR, alpha=0.6))
    ax.text(7.0, 2.9, 'סביבה', ha='center', fontsize=10)
    for y in [1.2, 1.7, 2.2]:
        ax.plot([3.1, 5.5], [1.7, y], color=GOAL, lw=1, ls='--')
    ax.text(4.3, 0.5, 'שזירה', ha='center', fontsize=9, color=GOAL)
    plt.tight_layout()


@fig('Q28-b')
def _():
    f, axs = plt.subplots(1, 3, figsize=(6.6, 2.5))
    t = np.linspace(0, 2 * np.pi, 300)
    for ax, (sx, sz, z0, ttl) in zip(axs, [(0.6, 0.6, 0, 'דה-פולריזציה'), (0.4, 1.0, 0, 'דה-פאזה'), (0.6, 0.36, 0.64, 'דעיכת משרעת')]):
        ax.plot(np.cos(t), np.sin(t), color=GR, lw=1.2, ls=':')
        ax.fill(sx * np.cos(t), z0 + sz * np.sin(t), color=GOAL, alpha=0.35); ax.plot(sx * np.cos(t), z0 + sz * np.sin(t), color=GOAL, lw=1.6)
        ax.set_xlim(-1.2, 1.2); ax.set_ylim(-1.2, 1.2); ax.set_aspect('equal'); ax.axis('off'); ax.set_title(ttl, fontsize=9.5)
        ax.text(0, 1.05, r'$|0\rangle$', ha='center', fontsize=8.5)
    plt.tight_layout()


@fig('Q28-c')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    t = np.linspace(0, 5, 300)
    ax.plot(t, np.exp(-t), color=GOAL, lw=2.2, label='אכלוס')
    ax.plot(t, np.exp(-1.6 * t), color=GIVEN, lw=2.2, label='קוהרנטיות')
    ax.text(1.2, 0.36, r'$e^{-t/T_1}$', fontsize=11, color=GOAL); ax.text(0.25, 0.25, r'$e^{-t/T_2}$', fontsize=11, color=GIVEN)
    ax.set_xlabel(r'$t/T_1$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q28-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    t = np.linspace(0, 5, 300); g = 1 - np.exp(-t)
    ax.plot(t, 1 - g, color=GOAL, lw=2.2, label=r'$\rho_{11}$')
    ax.plot(t, g, color=GIVEN, lw=2.2, label=r'$\rho_{00}$')
    ax.plot(t, 0.5 * np.sqrt(1 - g), color=AUX, lw=2, ls='--', label=r'$|\rho_{01}|$')
    ax.set_xlabel(r'$\gamma t$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q28-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    dx = np.logspace(-10, -2, 200)
    lam = 1e-10
    td = 1e-17 * (lam / dx) ** 2
    ax.loglog(dx, np.maximum(td, 1e-40), color=GOAL, lw=2.2)
    ax.set_xlabel('הפרדה במטרים', fontsize=8.6); ax.set_ylabel('זמן דה-קוהרנטיות', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q28-y1')
def _():
    f, ax = plt.subplots(figsize=(4.4, 4.0))
    t = np.linspace(0, 2 * np.pi, 300); ax.plot(np.cos(t), np.sin(t), color=GR, lw=1.2)
    for k, c in zip(range(3), [GOAL, GIVEN, AUX]):
        a = np.pi / 2 + k * 2 * np.pi / 3
        ax.annotate('', xy=(np.cos(a), np.sin(a)), xytext=(0, 0), arrowprops=dict(arrowstyle='-|>', color=c, lw=2))
    ax.set_xlim(-1.3, 1.3); ax.set_ylim(-1.3, 1.3); ax.set_aspect('equal'); ax.axis('off')
    ax.text(-1.2, -1.25, 'שלושה אלמנטים במישור xz', fontsize=8.6)
    plt.tight_layout()


@fig('Q28-y2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.8))
    dt = 0.005; T = 20; n = int(T / dt); Om = 2.0; g1 = 0.25; g2 = 0.35
    x, y, z = 0.0, 0.0, 1.0; zs = []
    for _ in range(n):
        dx = -g2 * x; dy = -g2 * y - Om * z; dz = Om * y - g1 * (z - 1)
        x += dx * dt; y += dy * dt; z += dz * dt; zs.append(z)
    t = np.arange(n) * dt
    ax.plot(t, (1 - np.array(zs)) / 2, color=GOAL, lw=2)
    ax.set_xlabel('זמן', fontsize=8.6); ax.set_ylabel('אכלוס הרמה העליונה', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q28-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    N = np.arange(1, 41)
    ax.plot(N, np.cos(np.pi / (2 * N)) ** (2 * N), 'o-', color=GOAL, ms=4, lw=1.6)
    ax.set_xlabel('מספר המדידות', fontsize=8.6); ax.set_ylabel('הסתברות להישאר', fontsize=8.6); ax.set_ylim(0, 1.05); ax.tick_params(labelsize=8)
    plt.tight_layout()
