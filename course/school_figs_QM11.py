# Quantum course, math lesson M11: Legendre, spherical harmonics, Laguerre, Bessel
from scipy.special import lpmv as _Plm11, eval_genlaguerre as _L11, eval_legendre as _P11, jv as _J11
from math import factorial as _f11


def _Ylm11(l, m, th):
    m = abs(m)
    N = np.sqrt((2 * l + 1) / (4 * np.pi) * _f11(l - m) / _f11(l + m))
    return N * _Plm11(m, l, np.cos(th))


def _Rnl11(n, l, r):
    rho = 2 * r / n
    N = np.sqrt((2 / n) ** 3 * _f11(n - l - 1) / (2 * n * _f11(n + l)))
    return N * np.exp(-rho / 2) * rho ** l * _L11(n - l - 1, 2 * l + 1, rho)


@fig('QM11-a')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    th = np.linspace(0, np.pi, 300)
    for m, c in [(0, GIVEN), (1, GOAL), (2, AUX)]:
        y = _Plm11(m, 2, np.cos(th)); ax.plot(np.degrees(th), y / np.abs(y).max(), color=c, lw=2, label=r'$P_2^{%d}(\cos\theta)$' % m)
    ax.axhline(0, color=GR, lw=0.6); ax.set_xlabel('זווית (מעלות)', fontsize=8.6); ax.set_xticks([0, 45, 90, 135, 180])
    ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM11-b')
def _():
    f, axs = plt.subplots(2, 3, figsize=(6.0, 4.0))
    th = np.linspace(0, 2 * np.pi, 600)
    for ax, (l, m) in zip(axs.flat, [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)]):
        r = _Ylm11(l, m, th) ** 2
        ax.fill(r * np.sin(th), r * np.cos(th), color=GOAL if l % 2 else GIVEN, alpha=0.6)
        lim = r.max() * 1.1 + 1e-9
        ax.set_xlim(-lim, lim); ax.set_ylim(-lim, lim); ax.set_aspect('equal'); ax.axis('off')
        ax.set_title(r'$\ell=%d,\ m=%d$' % (l, m), fontsize=9)
        ax.plot([0, 0], [-lim, lim], color=GR, lw=0.5, ls=':')
    plt.tight_layout()


@fig('QM11-c')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    r = np.linspace(0, 16, 600)
    for (n, l), c in zip([(1, 0), (2, 0), (2, 1), (3, 0)], [GIVEN, GOAL, AUX, KEY]):
        ax.plot(r, _Rnl11(n, l, r), color=c, lw=1.9, label=r'$R_{%d%d}$' % (n, l))
    ax.axhline(0, color=GR, lw=0.6); ax.set_xlabel(r'$r/a_0$', fontsize=10); ax.set_ylim(-0.2, 0.8)
    ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM11-e1')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    z = np.linspace(1.15, 4, 300); a = 1.0
    ax.plot(z, 1 / (z - a), color=GR, lw=4, alpha=0.6, label='מדויק')
    for L, c in [(0, GIVEN), (1, AUX), (4, GOAL)]:
        s = sum(a ** l / z ** (l + 1) for l in range(L + 1))
        ax.plot(z, s, color=c, lw=1.7, label='איברים: %d' % (L + 1))
    ax.set_xlabel(r'$r/a$', fontsize=10); ax.set_ylim(0, 6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM11-e2')
def _():
    f, axs = plt.subplots(1, 3, figsize=(6.4, 2.4))
    X, Z = np.meshgrid(np.linspace(-1, 1, 200), np.linspace(-1, 1, 200))
    R = np.hypot(X, Z) + 1e-9
    for ax, (F, ttl) in zip(axs, [(Z / R, r'$p_z$'), (X / R, r'$p_x$'), ((3 * Z ** 2 - R ** 2) / R ** 2 / 2, r'$d_{z^2}$')]):
        G = F * np.exp(-3 * R) * R
        ax.imshow(G, cmap='RdBu_r', origin='lower', vmin=-np.abs(G).max(), vmax=np.abs(G).max())
        ax.set_xticks([]); ax.set_yticks([]); ax.set_title(ttl, fontsize=10)
    plt.tight_layout()


@fig('QM11-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    th = np.linspace(0, 90, 300)
    ax.plot(th, _P11(2, np.cos(np.radians(th))), color=GOAL, lw=2.2)
    m = np.degrees(np.arccos(1 / np.sqrt(3)))
    ax.axhline(0, color=GR, lw=0.6); ax.axvline(m, color=GIVEN, ls='--'); ax.text(m + 1.5, 0.6, '54.74°', fontsize=9.5, color=GIVEN)
    ax.set_xlabel('זווית (מעלות)', fontsize=8.6); ax.set_ylabel(r'$P_2(\cos\theta)$', fontsize=10); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM11-y2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    r = np.linspace(0, 25, 700)
    for l, c in [(0, GIVEN), (1, GOAL), (2, AUX)]:
        ax.plot(r, r ** 2 * _Rnl11(3, l, r) ** 2, color=c, lw=1.9, label=r'$n=3,\ \ell=%d$' % l)
    ax.set_xlabel(r'$r/a_0$', fontsize=10); ax.set_ylabel(r'$r^2R^2$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM11-y3')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    x = np.linspace(0.01, 20, 600)
    ax.plot(x, _J11(0, x), color=GIVEN, lw=2.2, label=r'$J_0(x)$')
    xa = np.linspace(0.6, 20, 500)
    ax.plot(xa, np.sqrt(2 / (np.pi * xa)) * np.cos(xa - np.pi / 4), color=GOAL, lw=1.4, ls='--', label='קירוב אסימפטוטי')
    ax.axhline(0, color=GR, lw=0.6); ax.set_ylim(-0.6, 1.1); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()
