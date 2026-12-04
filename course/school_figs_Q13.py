# Quantum course, unit 13: the hydrogen atom
from scipy.special import eval_genlaguerre as _L13
from math import factorial as _f13


def _R13(n, l, r):
    rho = 2 * r / n
    N = np.sqrt((2 / n) ** 3 * _f13(n - l - 1) / (2 * n * _f13(n + l)))
    return N * np.exp(-rho / 2) * rho ** l * _L13(n - l - 1, 2 * l + 1, rho)


@fig('Q13-a')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.4))
    names = ['s', 'p', 'd', 'f']
    for l in range(4):
        for n in range(l + 1, 6):
            E = -13.6 / n ** 2
            ax.plot([l - 0.3, l + 0.3], [E, E], color=[GIVEN, GOAL, AUX, KEY][l], lw=2)
            if l == 0 and n <= 3:
                ax.text(-0.75, E, f'n={n}', fontsize=8.5, va='center')
        ax.text(l, 0.9, names[l], ha='center', fontsize=11, color=[GIVEN, GOAL, AUX, KEY][l])
    ax.axhline(0, color=GR, ls='--', lw=1); ax.set_xlim(-1.0, 3.6); ax.set_ylim(-14.5, 1.8)
    ax.set_xticks([]); ax.set_ylabel('eV', fontsize=9); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q13-b')
def _():
    f, axs = plt.subplots(1, 4, figsize=(6.6, 2.0))
    L = 14
    X, Z = np.meshgrid(np.linspace(-L, L, 220), np.linspace(-L, L, 220)); R = np.hypot(X, Z) + 1e-9; C = Z / R
    dens = [(_R13(1, 0, R) ** 2, '1s', 4), (_R13(2, 0, R) ** 2, '2s', 8), ((_R13(2, 1, R) * C) ** 2, r'2p$_z$', 10), ((_R13(3, 2, R) * (3 * C ** 2 - 1)) ** 2, r'3d$_{z^2}$', 14)]
    for ax, (D, t, lim) in zip(axs, dens):
        m = np.abs(X) <= lim
        ax.imshow(D ** 0.5, cmap='Blues', origin='lower', extent=[-L, L, -L, L])
        ax.set_xlim(-lim, lim); ax.set_ylim(-lim, lim)
        ax.set_xticks([]); ax.set_yticks([]); ax.set_title(t, fontsize=10)
    plt.tight_layout()


@fig('Q13-c')
def _():
    f, ax = plt.subplots(figsize=(6.4, 3.4))
    for n in range(1, 7):
        E = -13.6 / n ** 2; ax.plot([0, 10], [E, E], color=GR, lw=1)
        ax.text(10.1, E, f'{n}', fontsize=8, va='center')
    for k, (nf, c, name) in enumerate([(1, KEY, 'לימן'), (2, GOAL, 'באלמר'), (3, GIVEN, 'פאשן')]):
        for j, ni in enumerate(range(nf + 1, 7)):
            x = 0.6 + k * 3.2 + j * 0.45
            ax.annotate('', xy=(x, -13.6 / nf ** 2), xytext=(x, -13.6 / ni ** 2), arrowprops=dict(arrowstyle='-|>', color=c, lw=1.4))
        ax.text(0.6 + k * 3.2 + 0.8, -13.6 / nf ** 2 - 0.9, name, fontsize=9, color=c, ha='center')
    ax.set_ylim(-15.2, 0.6); ax.set_xlim(0, 10.6); ax.set_xticks([]); ax.set_ylabel('eV', fontsize=9); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q13-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    r = np.linspace(0, 6, 500); P = 4 * r ** 2 * np.exp(-2 * r)
    ax.plot(r, P, color=GIVEN, lw=2); ax.fill_between(r, P, where=r <= 1, color=GOAL, alpha=0.5, lw=0)
    ax.axvline(1, color=INK, ls=':', lw=1); ax.axvline(1.5, color=AUX, ls='--', lw=1.4)
    ax.text(0.3, 0.12, '32%', fontsize=10, color='white'); ax.text(1.55, 0.5, r'$\langle r\rangle=1.5a_0$', fontsize=10, color=AUX)
    ax.set_xlabel(r'$r/a_0$', fontsize=10); ax.tick_params(labelsize=8); ax.set_yticks([])
    plt.tight_layout()


@fig('Q13-e2')
def _():
    f, ax = plt.subplots(figsize=(6.4, 1.9))
    ax.set_facecolor('black'); ax.set_xlim(380, 700); ax.set_yticks([])
    for lam, c in [(656.3, '#ff2020'), (486.1, '#20c8ff'), (434.0, '#4040ff'), (410.2, '#8a2be2'), (397.0, '#6a0dad')]:
        ax.axvline(lam, color=c, lw=3)
        ax.text(lam, 1.03, f'{lam:.0f}', transform=ax.get_xaxis_transform(), ha='center', fontsize=8)
    ax.set_xlabel('nm', fontsize=9); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q13-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.4))
    for x0, Z, c, lab in [(0, 1, GIVEN, 'H'), (2, 2, GOAL, r'He$^+$')]:
        for n in range(1, 6):
            E = -13.6 * Z ** 2 / n ** 2; ax.plot([x0, x0 + 1.2], [E, E], color=c, lw=1.8)
        ax.text(x0 + 0.6, 2, lab, ha='center', fontsize=11, color=c)
    ax.set_xlim(-0.4, 3.6); ax.set_ylim(-56, 5); ax.set_xticks([]); ax.set_ylabel('eV', fontsize=9); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q13-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    cols = [GIVEN, GOAL, AUX, KEY]
    for n in range(1, 5):
        b = 0
        for l in range(n):
            ax.bar(n, 2 * (2 * l + 1), bottom=b, color=cols[l], width=0.6, edgecolor='white', label='spdf'[l] if n == 4 else None)
            b += 2 * (2 * l + 1)
        ax.text(n, b + 0.8, f'{2 * n * n}', ha='center', fontsize=9.5)
    ax.set_xticks([1, 2, 3, 4]); ax.set_xlabel(r'$n$', fontsize=10); ax.set_ylim(0, 37); ax.legend(fontsize=8.5, frameon=False, loc='upper left'); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q13-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    n = np.arange(1, 101)
    ax.loglog(n, 1.5 * n ** 2 * 0.0529, color=GOAL, lw=2.2)
    ax.axhline(1000, color=GR, ls=':'); ax.text(1.2, 1300, 'מיקרומטר', fontsize=8.5)
    ax.set_xlabel(r'$n$', fontsize=10); ax.set_ylabel('גודל בננומטרים', fontsize=8.6); ax.set_ylim(0.05, 4000); ax.tick_params(labelsize=8)
    plt.tight_layout()
