# Quantum course, math lesson M9: Lagrangian and Hamiltonian mechanics


@fig('QM09-a')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.9), gridspec_kw={'width_ratios': [1.4, 1]})
    t = np.linspace(0, 1, 200); g = 9.8
    true = 0.5 * g * t * (1 - t)  # y(0)=y(1)=0 thrown up
    def S(y):
        v = np.gradient(y, t); return np.trapezoid(0.5 * v ** 2 - g * y, t)
    eps = np.linspace(-1.2, 1.2, 50); Ss = []
    for e, c in [(-0.8, GR), (0.6, GR), (0, GOAL)]:
        y = true + e * np.sin(np.pi * t)
        a1.plot(t, y, color=c, lw=2.4 if e == 0 else 1.2, ls='-' if e == 0 else '--')
    a1.set_xlabel(r'$t$', fontsize=10); a1.set_ylabel(r'$y$', fontsize=10); a1.tick_params(labelsize=8)
    for e in eps:
        Ss.append(S(true + e * np.sin(np.pi * t)))
    a2.plot(eps, Ss, color=GIVEN, lw=2); a2.plot(0, S(true), 'o', color=GOAL, ms=7)
    a2.set_xlabel('סטייה מהמסלול', fontsize=8.6); a2.set_ylabel(r'$S$', fontsize=10); a2.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM09-b')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.2))
    th = np.linspace(-2 * np.pi, 2 * np.pi, 500); p = np.linspace(-3, 3, 400)
    TH, P = np.meshgrid(th, p); H = P ** 2 / 2 - np.cos(TH)
    ax.contour(TH, P, H, levels=[-0.8, -0.4, 0, 0.5, 1.6, 2.5, 3.5], colors=[GIVEN], linewidths=1.1)
    ax.contour(TH, P, H, levels=[1.0], colors=[GOAL], linewidths=2.2)
    ax.set_xlabel(r'$\theta$', fontsize=10); ax.set_ylabel(r'$p_\theta$', fontsize=10); ax.tick_params(labelsize=8)
    ax.text(-0.6, 0.15, 'תנודה', fontsize=8.5); ax.text(-1, 2.55, 'סיבוב', fontsize=8.5)
    plt.tight_layout()


@fig('QM09-c')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.2))
    rng = np.random.default_rng(1)
    th0 = 1.0 + 0.25 * rng.standard_normal(600) * 0.6; p0 = 0.0 + 0.25 * rng.standard_normal(600) * 0.6
    def step(th, p, dt):
        p = p - 0.5 * dt * np.sin(th); th = th + dt * p; p = p - 0.5 * dt * np.sin(th); return th, p
    th, p = th0.copy(), p0.copy()
    for k, c in zip(range(4), [GIVEN, AUX, KEY, GOAL]):
        ax.plot(th, p, '.', ms=2, color=c)
        for _ in range(300):
            th, p = step(th, p, 0.01)
    ax.set_xlabel(r'$\theta$', fontsize=10); ax.set_ylabel(r'$p_\theta$', fontsize=10); ax.tick_params(labelsize=8)
    ax.set_aspect('equal')
    plt.tight_layout()


@fig('QM09-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    from scipy.special import ellipk
    A = np.linspace(0.01, 3.0, 200)
    ax.plot(np.degrees(A), 2 / np.pi * ellipk(np.sin(A / 2) ** 2), color=GOAL, lw=2.2)
    ax.axhline(1, color=GIVEN, ls='--', lw=1.4)
    ax.set_xlabel('משרעת (מעלות)', fontsize=8.6); ax.set_ylabel(r'$T/T_0$', fontsize=10); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM09-e2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    r = np.linspace(0.25, 6, 400)
    for Lz, c in [(0, GIVEN), (0.8, AUX), (1.2, GOAL)]:
        ax.plot(r, -1 / r + Lz ** 2 / (2 * r ** 2), color=c, lw=2, label=r'$L=%g$' % Lz)
    ax.axhline(0, color=GR, lw=0.6); ax.set_ylim(-1.6, 0.8); ax.set_xlabel(r'$r$', fontsize=10)
    ax.set_ylabel(r'$V_{\rm eff}$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM09-y1')
def _():
    f, ax = plt.subplots(figsize=(6.4, 2.6))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(0, 3.2)
    bx_av(ax, 2.5, 2.6, 3.6, 0.6, 'קלאסי', c=GIVEN, fs=9.5); bx_av(ax, 7.5, 2.6, 3.6, 0.6, 'קוונטי', c=GOAL, fs=9.5)
    rows = [(r'$\{x,p\}=1$', r'$[x,p]=i\hbar$'), (r'$\dot A=\{A,H\}$', r'$\dot A=\frac{1}{i\hbar}[A,H]$'), (r'$\{A,B\}$', r'$\frac{1}{i\hbar}[A,B]$')]
    for k, (a, b) in enumerate(rows):
        y = 1.8 - 0.65 * k
        ax.text(2.5, y, a, ha='center', fontsize=11); ax.text(7.5, y, b, ha='center', fontsize=11)
        ar_av(ax, 4.0, y + 0.05, 6.0, y + 0.05, c=GR)
    plt.tight_layout()


@fig('QM09-y2')
def _():
    f, ax = plt.subplots(figsize=(6.4, 2.6))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(0, 3.2)
    rows = [('הזזה במרחב', 'תנע'), ('סיבוב', 'תנע זוויתי'), ('הזזה בזמן', 'אנרגיה')]
    for k, (a, b) in enumerate(rows):
        y = 2.6 - 0.95 * k
        bx_av(ax, 2.6, y, 3.4, 0.6, a, c=GIVEN, fs=9.5); bx_av(ax, 7.4, y, 3.4, 0.6, b, c=GOAL, fs=9.5)
        ar_av(ax, 4.4, y, 5.6, y, c=INK)
    plt.tight_layout()


@fig('QM09-y3')
def _():
    f, ax = plt.subplots(figsize=(5.0, 3.4))
    t = np.linspace(0, 2 * np.pi, 300)
    for n, c in zip(range(4), [GIVEN, AUX, KEY, GOAL]):
        R = np.sqrt(2 * n + 1)
        ax.plot(R * np.cos(t), R * np.sin(t), color=c, lw=1.8)
        ax.text(R * 0.72, R * 0.72, r'$n=%d$' % n, fontsize=8.5, color=c)
    ax.set_aspect('equal'); ax.axhline(0, color=GR, lw=0.5); ax.axvline(0, color=GR, lw=0.5)
    ax.set_xlabel(r'$x/x_0$', fontsize=10); ax.set_ylabel(r'$p\,x_0/\hbar$', fontsize=10); ax.tick_params(labelsize=8)
    plt.tight_layout()
