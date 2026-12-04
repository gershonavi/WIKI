# Quantum course, unit 9: ladder operators, Fock, coherent and squeezed states
from scipy.special import eval_hermite as _H9
from math import factorial as _f9


def _phi9(n, x):
    return _H9(n, x) * np.exp(-x ** 2 / 2) / np.sqrt(np.sqrt(np.pi) * 2 ** n * _f9(n))


@fig('Q09-a')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.4))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(-0.3, 4.8)
    for n in range(5):
        ax.plot([2.5, 7.5], [n, n], color=INK, lw=1.6)
        ax.text(1.4, n, r'$|%d\rangle$' % n, fontsize=11, va='center')
    for n in range(4):
        ax.annotate('', xy=(3.6, n + 0.92), xytext=(3.6, n + 0.08), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=1.8))
        ax.text(3.0, n + 0.5, r'$\sqrt{%d}$' % (n + 1), fontsize=10, color=GOAL, va='center')
        ax.annotate('', xy=(6.2, n + 0.08), xytext=(6.2, n + 0.92), arrowprops=dict(arrowstyle='-|>', color=GIVEN, lw=1.8))
        ax.text(6.4, n + 0.5, r'$\sqrt{%d}$' % (n + 1), fontsize=10, color=GIVEN, va='center')
    ax.text(3.6, 4.4, r'$a^\dagger$', fontsize=13, color=GOAL, ha='center')
    ax.text(6.2, 4.4, r'$a$', fontsize=13, color=GIVEN, ha='center')
    ax.text(7.0, -0.2, r'$a|0\rangle=0$', fontsize=10, color=GIVEN)
    plt.tight_layout()


@fig('Q09-b')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    x = np.linspace(-5, 5, 600); a0 = 2.5
    ax.plot(x, 0.5 * x ** 2 / 8, color=GR, lw=1)
    for k, c in zip(range(5), [GIVEN, AUX, KEY, GOAL, INK]):
        t = k * np.pi / 4; xc = a0 * np.cos(t)
        ax.plot(x, np.exp(-(x - xc) ** 2) / np.sqrt(np.pi), color=c, lw=1.8)
        ax.text(xc, 0.6, r'$%d$' % k, color=c, ha='center', fontsize=9)
    ax.set_ylim(0, 0.7); ax.set_yticks([]); ax.tick_params(labelsize=8); ax.set_xlabel(r'$x$', fontsize=10)
    ax.text(-4.9, 0.64, 'רבעי מחזור', fontsize=8.5)
    plt.tight_layout()


@fig('Q09-c')
def _():
    f, axs = plt.subplots(1, 3, figsize=(6.6, 2.5))
    t = np.linspace(0, 2 * np.pi, 300); r = 0.5
    for ax, ttl in zip(axs, ['קוהרנטי', 'סחוט', 'פוק']):
        ax.set_xlim(-3.3, 3.3); ax.set_ylim(-3.3, 3.3); ax.set_aspect('equal'); ax.set_xticks([]); ax.set_yticks([])
        ax.axhline(0, color=GR, lw=0.5); ax.axvline(0, color=GR, lw=0.5); ax.set_title(ttl, fontsize=9)
        ax.set_xlabel(r'$x$', fontsize=9); ax.set_ylabel(r'$p$', fontsize=9)
    axs[0].fill(2 + r * np.cos(t), 1 + r * np.sin(t), color=GIVEN, alpha=0.6)
    axs[0].plot([0, 2], [0, 1], color=INK, lw=1)
    axs[1].fill(2 + r * 0.4 * np.cos(t), 1 + r * 2.5 * np.sin(t), color=GOAL, alpha=0.6)
    R = np.sqrt(2 * 3 + 1)
    axs[2].fill_between(np.cos(t) * (R + 0.35), np.sin(t) * (R + 0.35), color=AUX, alpha=0.5, lw=0)
    axs[2].fill(np.cos(t) * (R - 0.35), np.sin(t) * (R - 0.35), color='white')
    plt.tight_layout()


@fig('Q09-e1')
def _():
    f, ax = plt.subplots(figsize=(3.8, 3.4))
    N = 6; X = np.zeros((N, N))
    for n in range(N - 1):
        X[n, n + 1] = X[n + 1, n] = np.sqrt(n + 1) / np.sqrt(2)
    ax.imshow(X, cmap='Reds', vmin=0, vmax=2)
    for i in range(N):
        for j in range(N):
            if X[i, j]:
                ax.text(j, i, f'{X[i, j]:.2f}', ha='center', va='center', fontsize=7.5)
    ax.set_xticks(range(N)); ax.set_yticks(range(N)); ax.tick_params(labelsize=8)
    ax.set_xlabel(r'$n$', fontsize=10); ax.set_ylabel(r'$m$', fontsize=10)
    plt.tight_layout()


@fig('Q09-e2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    n = np.arange(0, 14); nb = 4.0
    pois = np.exp(-nb) * nb ** n / np.array([_f9(int(k)) for k in n])
    therm = nb ** n / (1 + nb) ** (n + 1)
    ax.bar(n - 0.27, pois, 0.27, color=GIVEN, label='קוהרנטי')
    ax.bar(n, therm, 0.27, color=AUX, label='תרמי')
    fock = np.zeros_like(pois); fock[4] = 1
    ax.bar(n + 0.27, fock, 0.27, color=GOAL, label='פוק')
    ax.set_ylim(0, 0.45); ax.text(4.3, 0.42, r'$\uparrow 1$', fontsize=9, color=GOAL)
    ax.set_xlabel(r'$n$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q09-y1')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.8))
    t = np.linspace(0, 4 * np.pi, 400); A = 2.0; s = np.sqrt(0.5)
    ax.fill_between(t / (2 * np.pi), A * np.cos(t) - s, A * np.cos(t) + s, color=GIVEN, alpha=0.25, lw=0)
    ax.plot(t / (2 * np.pi), A * np.cos(t), color=GIVEN, lw=2)
    ax.set_xlabel('זמן (מחזורים)', fontsize=8.6); ax.set_ylabel(r'$x$', fontsize=10); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q09-y2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.8))
    t = np.linspace(0, 4 * np.pi, 400); r = 0.6
    var = 0.5 * (np.exp(-2 * r) * np.cos(t) ** 2 + np.exp(2 * r) * np.sin(t) ** 2)
    ax.plot(t / (2 * np.pi), var, color=GOAL, lw=2, label='סחוט')
    ax.axhline(0.5, color=GIVEN, ls='--', lw=1.5, label='ריק')
    ax.set_xlabel('זמן (מחזורים)', fontsize=8.6); ax.set_ylabel(r'$\sigma_x^2$', fontsize=10)
    ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q09-y3')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    x = np.linspace(-5, 5, 800)
    ax.plot(x, _phi9(4, x) ** 2, color=GOAL, lw=1.8, label='פוק, n=4')
    a = np.sqrt(2 * 4)
    ax.plot(x, np.exp(-(x - a) ** 2) / np.sqrt(np.pi), color=GIVEN, lw=1.8, label='קוהרנטי, באותה אנרגיה')
    ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8); ax.set_yticks([]); ax.set_xlabel(r'$x$', fontsize=10)
    plt.tight_layout()
