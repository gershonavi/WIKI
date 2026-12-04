# Quantum course, unit 19: magnetic fields, Berry phase, Aharonov-Bohm


@fig('Q19-a')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.9), sharey=True)
    E = np.linspace(0, 5, 400)
    a1.fill_betweenx(E, 0, 1, color=GIVEN, alpha=0.4); a1.set_title(r'$B=0$', fontsize=10)
    for n in range(5):
        a2.plot([0, 1], [n + 0.5, n + 0.5], color=GOAL, lw=3)
    a2.set_title(r'$B\neq0$', fontsize=10)
    for ax in (a1, a2):
        ax.set_xticks([]); ax.set_xlabel('צפיפות מצבים', fontsize=8.6); ax.tick_params(labelsize=8); ax.set_xlim(0, 1.6)
    a1.set_ylabel(r'$E/\hbar\omega_c$', fontsize=10)
    plt.tight_layout()


@fig('Q19-b')
def _():
    f, ax = plt.subplots(figsize=(6.4, 3.0))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(0, 4)
    ax.add_patch(_Ci_av((0.6, 2), 0.18, fc=INK)); ax.text(0.6, 1.5, 'מקור', fontsize=8.5, ha='center')
    xs = np.linspace(0.6, 8.5, 100)
    ax.plot(xs, 2 + 1.2 * np.sin(np.pi * (xs - 0.6) / 7.9), color=GIVEN, lw=1.8)
    ax.plot(xs, 2 - 1.2 * np.sin(np.pi * (xs - 0.6) / 7.9), color=AUX, lw=1.8)
    ax.add_patch(_Ci_av((4.55, 2), 0.35, fc=GOAL, alpha=0.6)); ax.text(4.55, 2, r'$\Phi$', ha='center', va='center', fontsize=11)
    ax.text(4.55, 1.3, 'סליל', fontsize=8.5, ha='center')
    ax.plot([8.6, 8.6], [0.4, 3.6], color=INK, lw=2)
    y = np.linspace(0.5, 3.5, 200); ax.plot(8.8 + 0.5 * np.cos(9 * (y - 2)) ** 2, y, color=GOAL, lw=1.4)
    ax.text(4.55, 3.4, 'אין שדה מגנטי במסלולים', fontsize=9, ha='center')
    plt.tight_layout()


@fig('Q19-c')
def _():
    f, ax = plt.subplots(figsize=(4.4, 4.0))
    t = np.linspace(0, 2 * np.pi, 300)
    ax.plot(np.cos(t), np.sin(t), color=GR, lw=1.1); ax.plot(np.cos(t), 0.3 * np.sin(t), color=GR, lw=0.7, ls=':')
    th = 0.7; zc = np.cos(th); rc = np.sin(th)
    ax.fill(rc * np.cos(t), zc + 0.3 * rc * np.sin(t), color=GOAL, alpha=0.3)
    ax.plot(rc * np.cos(t), zc + 0.3 * rc * np.sin(t), color=GOAL, lw=2)
    for p in [0.3, 1.9, 3.6, 5.0]:
        ax.annotate('', xy=(rc * np.cos(p), zc + 0.3 * rc * np.sin(p)), xytext=(0, 0), arrowprops=dict(arrowstyle='-|>', color=GIVEN, lw=1.6))
    ax.text(0.05, zc + 0.05, r'$\Omega$', fontsize=12, color=GOAL)
    ax.text(0, 1.1, r'$\hat z$', ha='center', fontsize=10)
    ax.set_xlim(-1.3, 1.3); ax.set_ylim(-1.2, 1.3); ax.set_aspect('equal'); ax.axis('off')
    plt.tight_layout()


@fig('Q19-e1')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    B = np.linspace(0.01, 1, 300)
    for n in range(6):
        ax.plot(B, (n + 0.5) * B * 6, color=[GIVEN, GOAL, AUX, KEY, INK, GR][n], lw=1.6)
    ax.axhline(2.4, color=INK, ls='--', lw=1); ax.text(0.02, 2.55, r'$E_F$', fontsize=10)
    ax.set_xlabel(r'$B$', fontsize=10); ax.set_ylabel('אנרגיה', fontsize=8.6); ax.set_ylim(0, 6); ax.tick_params(labelsize=8); ax.set_yticks([])
    plt.tight_layout()


@fig('Q19-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    ph = np.linspace(0, 3, 400)
    ax.plot(ph, np.cos(np.pi * ph) ** 2, color=GOAL, lw=2.2)
    ax.set_xlabel(r'$\Phi/\Phi_0$', fontsize=10); ax.set_ylabel('עוצמה במרכז', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q19-y1')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    B = np.linspace(0.9, 7.5, 3000); x = np.maximum(6 / B, 1.0)
    fl = np.floor(x); fr = x - fl
    nu = fl + 1 / (1 + np.exp(-(fr - 0.5) / 0.03))
    ax.plot(B, 1 / nu, color=GOAL, lw=2.2, label=r'$R_{xy}$')
    ax.plot(B, 0.25 * np.exp(-((fr - 0.5) / 0.07) ** 2) * (x > 1.2), color=GIVEN, lw=1.4, label=r'$R_{xx}$')
    for k in [1, 2, 3]:
        ax.text(6.0 / k + 0.15, 1 / k + 0.03, r'$h/%de^2$' % k if k > 1 else r'$h/e^2$', fontsize=9.5)
    ax.set_xlabel(r'$B$', fontsize=10); ax.set_ylim(0, 1.15); ax.set_yticks([]); ax.legend(fontsize=8.5, frameon=False, loc='upper left'); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q19-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    v = np.logspace(-1.5, 1.5, 300)
    ax.semilogx(v, 1 - np.exp(-2 * np.pi / v), color=GOAL, lw=2.2)
    ax.set_xlabel('קצב סריקה יחסי', fontsize=8.6); ax.set_ylabel('הסתברות להישאר במצב היסוד', fontsize=8.0); ax.tick_params(labelsize=8)
    ax.text(0.04, 0.5, 'אדיאבטי', fontsize=9); ax.text(8, 0.6, 'מהיר', fontsize=9)
    plt.tight_layout()


@fig('Q19-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    th = np.linspace(0, 180, 300)
    ax.plot(th, -np.pi * (1 - np.cos(np.radians(th))) / np.pi, color=GOAL, lw=2.2)
    ax.set_xlabel('זווית החרוט במעלות', fontsize=8.6); ax.set_ylabel(r'$\gamma/\pi$', fontsize=10); ax.tick_params(labelsize=8)
    ax.set_xticks([0, 45, 90, 135, 180])
    plt.tight_layout()
