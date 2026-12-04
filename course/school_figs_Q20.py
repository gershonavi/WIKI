# Quantum course, unit 20: identical particles


def _box20(n, x):
    return np.sqrt(2) * np.sin(n * np.pi * x)


@fig('Q20-a')
def _():
    f, axs = plt.subplots(1, 3, figsize=(6.6, 2.5))
    x = np.linspace(0, 1, 160); X1, X2 = np.meshgrid(x, x)
    a = _box20(1, X1) * _box20(2, X2); b = _box20(2, X1) * _box20(1, X2)
    for ax, P, ttl in [(axs[0], a ** 2, 'מובחנים'), (axs[1], (a + b) ** 2 / 2, 'בוזונים'), (axs[2], (a - b) ** 2 / 2, 'פרמיונים')]:
        ax.imshow(P, origin='lower', cmap='Blues', extent=[0, 1, 0, 1])
        ax.plot([0, 1], [0, 1], color=GOAL, lw=0.8, ls='--')
        ax.set_title(ttl, fontsize=9.5); ax.set_xticks([]); ax.set_yticks([])
        ax.set_xlabel(r'$x_1$', fontsize=9); ax.set_ylabel(r'$x_2$', fontsize=9)
    plt.tight_layout()


@fig('Q20-b')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    x = np.linspace(0, 1, 700); X1, X2 = np.meshgrid(x, x)
    a = _box20(1, X1) * _box20(2, X2); b = _box20(2, X1) * _box20(1, X2)
    d = np.linspace(-1, 1, 51)
    for P, c, lab in [(a ** 2, GR, 'מובחנים'), ((a + b) ** 2 / 2, GIVEN, 'בוזונים'), ((a - b) ** 2 / 2, GOAL, 'פרמיונים')]:
        h, e = np.histogram((X1 - X2).ravel(), bins=d, weights=P.ravel()); h = h / h.sum() / (d[1] - d[0])
        ax.plot(0.5 * (e[1:] + e[:-1]), h, color=c, lw=2, label=lab)
    ax.set_xlabel(r'$x_1-x_2$', fontsize=10); ax.set_yticks([]); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q20-c')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 3.0))
    for ax, ttl in [(a1, 'בוזונים'), (a2, 'פרמיונים')]:
        ax.axis('off'); ax.set_xlim(0, 4); ax.set_ylim(-0.3, 5.2); ax.set_title(ttl, fontsize=9.5)
        for n in range(5):
            ax.plot([0.5, 3.5], [n + 0.3, n + 0.3], color=INK, lw=1.4)
    for k in range(8):
        a1.add_patch(_Ci_av((0.8 + k * 0.33, 0.55), 0.12, fc=GIVEN))
    for n in range(4):
        a2.annotate('', xy=(1.6, n + 0.85), xytext=(1.6, n + 0.4), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=1.8))
        a2.annotate('', xy=(2.4, n + 0.4), xytext=(2.4, n + 0.85), arrowprops=dict(arrowstyle='-|>', color=GIVEN, lw=1.8))
    plt.tight_layout()


@fig('Q20-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.2))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(-0.5, 3.6)
    ax.plot([0.5, 3.0], [0.0, 0.0], color=INK, lw=2); ax.text(1.75, -0.35, r'$1s^2$', ha='center', fontsize=10)
    ax.plot([0.5, 3.0], [2.4, 2.4], color=INK, lw=2); ax.text(1.75, 2.55, r'$1s2s$', ha='center', fontsize=10)
    ax.plot([4.5, 7.0], [2.8, 2.8], color=GIVEN, lw=2.4); ax.text(7.2, 2.8, 'סינגלט (פארא)', fontsize=9, va='center')
    ax.plot([4.5, 7.0], [2.0, 2.0], color=GOAL, lw=2.4); ax.text(7.2, 2.0, 'טריפלט (אורתו)', fontsize=9, va='center')
    ax.plot([3.0, 4.5], [2.4, 2.8], color=GR, ls=':'); ax.plot([3.0, 4.5], [2.4, 2.0], color=GR, ls=':')
    ax.annotate('', xy=(4.2, 2.0), xytext=(4.2, 2.8), arrowprops=dict(arrowstyle='<->', color=INK)); ax.text(4.05, 2.4, r'$2K$', fontsize=10, ha='right')
    ax.plot([4.5, 7.0], [0, 0], color=GIVEN, lw=2.4); ax.text(7.2, 0, 'סינגלט בלבד', fontsize=9, va='center')
    plt.tight_layout()


@fig('Q20-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.8))
    N = 7
    for n in range(1, 6):
        E = n ** 2; ax.plot([0, 2], [E, E], color=INK, lw=1.4); ax.text(-0.2, E, f'n={n}', ha='right', va='center', fontsize=8.5)
    filled = 0
    for n in range(1, 6):
        for s, xx, c in [(1, 0.7, GOAL), (-1, 1.3, GIVEN)]:
            if filled < N:
                ax.annotate('', xy=(xx, n ** 2 + 1.1 * s), xytext=(xx, n ** 2 - 1.1 * s), arrowprops=dict(arrowstyle='-|>', color=c, lw=1.8)); filled += 1
    ax.axhline(16, color=AUX, ls='--', lw=1.2); ax.text(2.2, 16.3, r'$E_F$', fontsize=10, color=AUX)
    ax.set_xlim(-1, 3); ax.set_ylim(-1, 27); ax.axis('off')
    plt.tight_layout()


@fig('Q20-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    t = np.linspace(-4, 4, 400)
    ax.plot(t, 0.5 * (1 - np.exp(-t ** 2)), color=GOAL, lw=2.2)
    ax.axhline(0.5, color=GR, ls=':'); ax.set_xlabel('הפרש זמני ההגעה (יחסי)', fontsize=8.6); ax.set_ylabel('צירופי מקרים', fontsize=8.6); ax.tick_params(labelsize=8)
    ax.set_ylim(0, 0.6)
    plt.tight_layout()


@fig('Q20-y2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    R = np.linspace(0.6, 5, 300)
    S = np.exp(-R) * (1 + R + R ** 2 / 3)
    Eb = -1.0 * np.exp(-1.1 * (R - 1.4)) * (2 - np.exp(-1.1 * (R - 1.4))) * 0.17
    Ea = 0.17 * np.exp(-1.0 * (R - 1.4)) * 1.4
    ax.plot(R, Eb, color=GIVEN, lw=2.2, label='סינגלט (מרחבי סימטרי)')
    ax.plot(R, Ea, color=GOAL, lw=2.2, label='טריפלט (מרחבי אנטי-סימטרי)')
    ax.axhline(0, color=GR, lw=0.6); ax.set_ylim(-0.25, 0.4); ax.set_xlabel(r'$R/a_0$', fontsize=10); ax.set_ylabel('אנרגיה', fontsize=8.6); ax.set_yticks([])
    ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q20-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    t = np.linspace(-3, 3, 400)
    ax.plot(t, 1 + np.exp(-t ** 2), color=GIVEN, lw=2.2, label='אור תרמי (בוזונים)')
    ax.plot(t, 1 + 0 * t, color=AUX, lw=2.2, label='לייזר')
    ax.plot(t, 1 - np.exp(-t ** 2), color=GOAL, lw=2.2, label='פרמיונים / פוטון בודד')
    ax.set_xlabel(r'$\tau/\tau_c$', fontsize=10); ax.set_ylabel(r'$g^{(2)}(\tau)$', fontsize=10); ax.legend(fontsize=8.5, frameon=False, loc='upper right'); ax.tick_params(labelsize=8)
    ax.set_ylim(0, 2.6)
    plt.tight_layout()
