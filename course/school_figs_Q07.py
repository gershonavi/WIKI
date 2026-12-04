# Quantum course, unit 7: harmonic oscillator (analytic)
from scipy.special import eval_hermite as _H7
from math import factorial as _f7


def _phi7(n, x):
    return _H7(n, x) * np.exp(-x ** 2 / 2) / np.sqrt(np.sqrt(np.pi) * 2 ** n * _f7(n))


@fig('Q07-a')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.6))
    x = np.linspace(-4.5, 4.5, 600); V = 0.5 * x ** 2
    ax.plot(x, V, color=INK, lw=1.8)
    cols = [GIVEN, GOAL, AUX, KEY, '#7b52c7']
    for n in range(5):
        E = n + 0.5
        ax.axhline(E, color=GR, lw=0.5, ls=':')
        ax.plot(x, E + 0.45 * _phi7(n, x), color=cols[n], lw=1.7)
        ax.text(4.6, E, r'$%d\frac{1}{2}$' % n if n else r'$\frac{1}{2}$', fontsize=9, va='center', color=cols[n])
    ax.set_ylim(0, 6); ax.set_xlim(-4.5, 5.2); ax.set_xlabel(r'$x$', fontsize=10); ax.tick_params(labelsize=8)
    ax.text(-4.4, 5.6, r'$E/\hbar\omega$', fontsize=9)
    plt.tight_layout()


@fig('Q07-b')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    n = 20; A = np.sqrt(2 * n + 1)
    x = np.linspace(-7.5, 7.5, 2000)
    ax.fill_between(x, _phi7(n, x) ** 2, color=GIVEN, alpha=0.5, lw=0)
    xc = np.linspace(-A + 1e-3, A - 1e-3, 800)
    ax.plot(xc, 1 / (np.pi * np.sqrt(A ** 2 - xc ** 2)), color=GOAL, lw=2.2)
    ax.set_ylim(0, 0.35); ax.set_xlabel(r'$x$', fontsize=10); ax.tick_params(labelsize=8); ax.set_yticks([])
    ax.text(-2, 0.3, 'קוונטי, n=20', color=GIVEN, fontsize=9); ax.text(1.2, 0.3, 'קלאסי', color=GOAL, fontsize=9)
    plt.tight_layout()


@fig('Q07-c')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    s = np.linspace(0.25, 2.5, 300)
    ax.plot(s, 1 / (8 * s ** 2), color=GIVEN, lw=1.6, ls='--', label='קינטית')
    ax.plot(s, s ** 2 / 2, color=AUX, lw=1.6, ls='--', label='פוטנציאלית')
    ax.plot(s, 1 / (8 * s ** 2) + s ** 2 / 2, color=GOAL, lw=2.3, label='סך הכול')
    m = 1 / np.sqrt(2); ax.plot(m, 0.5, 'o', color=INK, ms=6)
    ax.annotate(r'$\frac{1}{2}\hbar\omega$', xy=(m, 0.5), xytext=(1.1, 0.15), fontsize=11, arrowprops=dict(arrowstyle='->', color=INK))
    ax.set_ylim(0, 2.2); ax.set_xlabel(r'$\sigma_x$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q07-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    x = np.linspace(-3.5, 3.5, 800); p = _phi7(0, x) ** 2
    ax.plot(x, p, color=GIVEN, lw=2)
    out = np.abs(x) > 1
    ax.fill_between(x, p, where=out, color=GOAL, alpha=0.6, lw=0)
    ax.fill_between(x, p, where=~out, color=GIVEN, alpha=0.2, lw=0)
    for s in (-1, 1):
        ax.axvline(s, color=INK, ls=':', lw=1)
    ax.text(1.6, 0.25, '16%', fontsize=11, color=GOAL); ax.text(-2.6, 0.25, 'אזור אסור', fontsize=8.5, color=INK)
    ax.set_xlabel(r'$x/x_0$', fontsize=10); ax.tick_params(labelsize=8); ax.set_yticks([])
    plt.tight_layout()


@fig('Q07-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.2))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(-0.3, 4.6)
    for n in range(4):
        ax.plot([1, 5], [n + 0.5] * 2, color=INK, lw=1.6); ax.text(0.4, n + 0.5, f'n={n}', fontsize=9, va='center')
    for n in range(3):
        ax.annotate('', xy=(2 + n, n + 1.5), xytext=(2 + n, n + 0.5), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=1.8))
    ax.text(5.6, 2.2, 'כל המעברים', fontsize=9.5, color=GOAL)
    ax.text(5.6, 1.6, r'$\Delta n=\pm1$', fontsize=10, color=GOAL)
    ax.text(5.6, 1.0, r'באותה תדירות', fontsize=9.5, color=GOAL)
    ax.plot([8.5, 8.5], [0, 4], color=GR, lw=1); ax.plot([8.2, 8.8], [2.5, 2.5], color=GOAL, lw=4)
    ax.text(8.5, 4.2, 'ספקטרום', fontsize=8.5, ha='center')
    plt.tight_layout()


@fig('Q07-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.3))
    x = np.linspace(0, 4.5, 400)
    ax.plot(x, 0.5 * x ** 2, color=INK, lw=1.8); ax.axvline(0, color=INK, lw=3)
    for k, n in enumerate([1, 3, 5]):
        E = n + 0.5
        ax.axhline(E, color=GR, lw=0.5, ls=':')
        ax.plot(x, E + 0.6 * np.sqrt(2) * _phi7(n, x), color=[GIVEN, GOAL, AUX][k], lw=1.8)
        ax.text(4.6, E, r'$%d\frac{1}{2}$' % n, fontsize=9, va='center')
    ax.set_ylim(0, 6.5); ax.set_xlim(-0.2, 5.1); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q07-y2')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.9), gridspec_kw={'width_ratios': [1.3, 1]})
    x = np.linspace(-4, 4, 600)
    for t, c in [(0, GIVEN), (np.pi / 2, AUX), (np.pi, GOAL)]:
        psi = (_phi7(0, x) * np.exp(-0.5j * t) + _phi7(1, x) * np.exp(-1.5j * t)) / np.sqrt(2)
        a1.plot(x, np.abs(psi) ** 2, color=c, lw=1.8)
    a1.set_yticks([]); a1.tick_params(labelsize=8); a1.set_xlabel(r'$x$', fontsize=10)
    t = np.linspace(0, 4 * np.pi, 300)
    a2.plot(t / (2 * np.pi), np.cos(t) / np.sqrt(2), color=GOAL, lw=2)
    a2.set_xlabel('זמן (מחזורים)', fontsize=8.6); a2.set_ylabel(r'$\langle x\rangle$', fontsize=10); a2.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q07-y3')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.2))
    r = np.linspace(0.45, 3.0, 600); D, a, re = 4.75, 1.94, 0.741
    V = D * (1 - np.exp(-a * (r - re))) ** 2 - D
    ax.plot(r, V, color=INK, lw=1.8)
    for z, c, lab in [(0.27, GIVEN, r'H$_2$'), (0.19, GOAL, r'D$_2$')]:
        e = -D + z; xs = r[V <= e]
        ax.plot([xs.min(), xs.max()], [e, e], color=c, lw=2); ax.text(xs.max() + 0.05, e, lab, color=c, fontsize=9, va='center')
    ax.set_ylim(-4.85, -3.9); ax.set_xlim(0.5, 1.2); ax.axhline(-D, color=GR, ls=':', lw=1)
    ax.text(1.0, -4.8, 'תחתית הבור', fontsize=8.5, color=INK)
    ax.set_xlabel('מרחק (אנגסטרם)', fontsize=8.6); ax.set_ylabel('אנרגיה (eV)', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()
