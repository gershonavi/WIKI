# Quantum course, unit 37: variational quantum eigensolver

_g37 = dict(I=-1.0523732, Z0=0.39793742, Z1=-0.39793742, ZZ=-0.0112801, XX=0.18093119)


def _E37(th):
    # ansatz cos(th)|01> + sin(th)|10>  (two-qubit H2, minimal basis, R=0.735 A)
    c, s = np.cos(th), np.sin(th)
    z0 = c ** 2 * 1 + s ** 2 * (-1)   # <Z0>: |01> has q0=0 -> +1 ; |10> -> -1
    z1 = -z0; zz = -1.0; xx = 2 * c * s
    g = _g37
    return 0.7199689 + g['I'] + g['Z0'] * z0 + g['Z1'] * z1 + g['ZZ'] * zz + g['XX'] * xx


@fig('Q37-a')
def _():
    f, ax = plt.subplots(figsize=(6.6, 2.8))
    ax.axis('off'); ax.set_xlim(0, 11); ax.set_ylim(0, 3.4)
    bx_av(ax, 2.2, 2.2, 3.4, 1.0, 'מחשב קוונטי: מכין מצב', c=GOAL, fs=9)
    bx_av(ax, 8.6, 2.2, 3.4, 1.0, 'מחשב קלאסי: מעדכן', c=GIVEN, fs=9)
    ar_av(ax, 3.95, 2.45, 6.85, 2.45, c=INK); ar_av(ax, 6.85, 1.95, 3.95, 1.95, c=INK)
    ax.text(5.4, 2.7, r'$\langle H\rangle(\theta)$', ha='center', fontsize=10.5)
    ax.text(5.4, 1.45, r'$\theta$ חדש'.replace(r'$\theta$ חדש', 'פרמטרים חדשים'), ha='center', fontsize=9)
    ax.text(5.5, 0.4, 'חוזרים עד התכנסות', ha='center', fontsize=9, color=GR)
    plt.tight_layout()


@fig('Q37-b')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    th = np.linspace(-np.pi / 2, np.pi / 2, 400); E = _E37(th)
    ax.plot(th, E, color=GOAL, lw=2.2)
    k = np.argmin(E); ax.plot(th[k], E[k], 'o', color=INK, ms=6)
    ax.axhline(-1.137, color=GIVEN, ls='--', lw=1.2); ax.text(0.5, -1.125, 'מדויק', fontsize=9, color=GIVEN)
    ax.set_xlabel(r'$\theta$', fontsize=10); ax.set_ylabel('Hartree', fontsize=9); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q37-c')
def _():
    f, ax = plt.subplots(figsize=(6.6, 2.8))
    ax.axis('off'); ax.set_xlim(-0.8, 7.6); ax.set_ylim(-0.6, 3.6); ax.set_aspect('equal')
    g = []
    for L in range(2):
        for q in range(4):
            g.append((3 * L, 'g', q, r'$R_y$'))
        g += [(3 * L + 1, 'cz', (0, 1), ''), (3 * L + 1, 'cz', (2, 3), ''), (3 * L + 2, 'cz', (1, 2), '')]
    circ_q(ax, 4, g, labels=[r'$|0\rangle$'] * 4, fs=8)
    plt.tight_layout()


@fig('Q37-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    th = 1.2; Es = []
    for _ in range(30):
        Es.append(_E37(th)); grad = (_E37(th + np.pi / 4) - _E37(th - np.pi / 4)) / 2 * 2
        th -= 0.6 * grad
    ax.plot(Es, 'o-', color=GOAL, ms=4, lw=1.6); ax.axhline(-1.137, color=GIVEN, ls='--', lw=1.2)
    ax.set_xlabel('איטרציה', fontsize=8.6); ax.set_ylabel('Hartree', fontsize=9); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q37-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    th = np.linspace(-np.pi, np.pi, 400)
    F = lambda t: np.cos(t) + 0.3 * np.sin(t)
    ax.plot(th, F(th), color=GIVEN, lw=2, label=r'$\langle H\rangle(\theta)$')
    ax.plot(th, -np.sin(th) + 0.3 * np.cos(th), color=GR, lw=3, alpha=0.6, label='נגזרת מדויקת')
    tp = np.linspace(-np.pi, np.pi, 13)
    ax.plot(tp, (F(tp + np.pi / 2) - F(tp - np.pi / 2)) / 2, 'o', color=GOAL, ms=5, label='הזזת פרמטר')
    ax.set_xlabel(r'$\theta$', fontsize=10); ax.legend(fontsize=8.5, frameon=False, loc='lower left'); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q37-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    S = np.logspace(2, 8, 200)
    ax.loglog(S, 0.5 / np.sqrt(S), color=GOAL, lw=2.2)
    ax.axhline(1.6e-3, color=GIVEN, ls='--'); ax.text(150, 2e-3, 'דיוק כימי', fontsize=9, color=GIVEN)
    ax.set_xlabel('מספר מדידות', fontsize=8.6); ax.set_ylabel('שגיאה סטטיסטית', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q37-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    n = np.arange(2, 21)
    ax.semilogy(n, 0.25 * 2.0 ** (-n), 'o-', color=GOAL, lw=1.8, ms=4, label='מעגל אקראי עמוק')
    ax.semilogy(n, 0.25 / n ** 2, 's-', color=GIVEN, lw=1.8, ms=4, label='מעגל רדוד ועלות מקומית')
    ax.set_xlabel('מספר קיוביטים', fontsize=8.6); ax.set_ylabel('שונות הגרדיאנט', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q37-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    M = np.arange(4, 101, 4)
    ax.loglog(M, M ** 4 / 8, color=GOAL, lw=2.2, label='איברי פאולי')
    ax.loglog(M, M ** 3 / 2, color=GIVEN, lw=2, ls='--', label='קבוצות מתחלפות')
    ax.set_xlabel('מספר אורביטלים', fontsize=8.6); ax.set_ylabel('מספר', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()
