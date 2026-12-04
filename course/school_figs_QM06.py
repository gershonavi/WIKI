# Quantum course, math lesson M6: power series, Frobenius, Hermite polynomials
from scipy.special import eval_hermite as _Hq, jv as _Jq
from math import factorial as _factq


def _hseries_q(lam, x, even=True, N=120):
    # series solution of h'' - 2x h' + (lam-1) h = 0
    c = np.zeros(N); 
    if even: c[0] = 1
    else: c[1] = 1
    for j in range(N - 2):
        c[j + 2] = c[j] * (2 * j + 1 - lam) / ((j + 1) * (j + 2))
    return np.polynomial.polynomial.polyval(x, c)


@fig('QM06-a')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    x = np.linspace(0, 4, 400)
    for lam, c, lab in [(5.0, GOAL, r'$\lambda=5$'), (4.8, GIVEN, r'$\lambda=4.8$'), (5.2, AUX, r'$\lambda=5.2$')]:
        y = _hseries_q(lam, x) * np.exp(-x ** 2 / 2)
        ax.plot(x, y, color=c, lw=2, label=lab)
    ax.axhline(0, color=GR, lw=0.6); ax.set_ylim(-2, 2); ax.legend(fontsize=8.5, frameon=False)
    ax.set_xlabel(r'$x$', fontsize=10); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM06-b')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    x = np.linspace(-2.3, 2.3, 400)
    cols = [GIVEN, GOAL, AUX, KEY, INK]
    for n in range(5):
        ax.plot(x, _Hq(n, x) / 2 ** n, color=cols[n], lw=1.8, label=r'$H_%d/2^{%d}$' % (n, n))
    ax.axhline(0, color=GR, lw=0.6); ax.set_ylim(-3, 4.2); ax.legend(fontsize=8, frameon=False, ncol=5, loc='upper center')
    ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM06-c')
def _():
    f, ax = plt.subplots(figsize=(4.2, 3.4))
    x = np.linspace(-10, 10, 4001); dx = x[1] - x[0]
    N = 7
    G = np.array([[np.sum(_Hq(m, x) * _Hq(n, x) * np.exp(-x ** 2)) * dx / np.sqrt(np.sqrt(np.pi) * 2 ** m * _factq(m) * np.sqrt(np.pi) * 2 ** n * _factq(n)) for n in range(N)] for m in range(N)])
    ax.imshow(G, cmap='RdBu_r', vmin=-1, vmax=1)
    for i in range(N):
        for j in range(N):
            ax.text(j, i, f'{abs(G[i, j]):.0f}', ha='center', va='center', fontsize=8, color='white' if abs(G[i, j]) > 0.5 else INK)
    ax.set_xticks(range(N)); ax.set_yticks(range(N)); ax.tick_params(labelsize=8)
    ax.set_xlabel(r'$n$', fontsize=10); ax.set_ylabel(r'$m$', fontsize=10)
    plt.tight_layout()


@fig('QM06-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    x = np.linspace(-2.2, 2.2, 400)
    ax.plot(x, 8 * x ** 3 - 12 * x, color=GOAL, lw=2.2)
    z = np.sqrt(1.5)
    for r in (-z, 0, z):
        ax.plot(r, 0, 'o', color=INK, ms=6)
    ax.axhline(0, color=GR, lw=0.6); ax.text(0.6, 15, r'$H_3=8x^3-12x$', fontsize=11, color=GOAL)
    ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM06-e2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    r = np.linspace(0, 15, 600)
    for nu, c in [(0, GIVEN), (1, GOAL), (2, AUX)]:
        ax.plot(r, _Jq(nu, r), color=c, lw=1.9, label=r'$J_%d$' % nu)
    ax.axhline(0, color=GR, lw=0.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    ax.set_xlabel(r'$x$', fontsize=10)
    plt.tight_layout()


@fig('QM06-y1')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    x = np.linspace(-3, 3, 400)
    g = np.exp(-x ** 2)
    for n, c in [(0, GIVEN), (1, GOAL), (2, AUX), (3, KEY)]:
        ax.plot(x, (-1) ** n * _Hq(n, x) * g, color=c, lw=1.8, label=r'$\frac{d^{%d}}{dx^{%d}}e^{-x^2}$' % (n, n) if n else r'$e^{-x^2}$')
    ax.axhline(0, color=GR, lw=0.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM06-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.0))
    for n in range(1, 9):
        z = np.sort(np.roots(np.polynomial.hermite.herm2poly([0] * n + [1])[::-1]).real)
        ax.plot(z, [n] * len(z), 'o', color=[GIVEN, GOAL][n % 2], ms=5)
    ax.set_xlabel(r'$x$', fontsize=10); ax.set_ylabel(r'$n$', fontsize=10); ax.tick_params(labelsize=8)
    ax.set_title('אפסים משתלבים', fontsize=9)
    plt.tight_layout()


@fig('QM06-y3')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.9), gridspec_kw={'width_ratios': [1.4, 1]})
    x = np.linspace(-4, 6, 800); a = 1.5
    tgt = np.pi ** -0.25 * np.exp(-(x - a) ** 2 / 2)
    a1.plot(x, tgt, color=GR, lw=4, alpha=0.6)
    s = np.zeros_like(x); cs = []
    for n in range(10):
        phi = _Hq(n, x) * np.exp(-x ** 2 / 2) / np.sqrt(np.sqrt(np.pi) * 2 ** n * _factq(n))
        c = np.exp(-a ** 2 / 4) * (a / np.sqrt(2)) ** n / np.sqrt(_factq(n)); cs.append(c)
        s = s + c * phi
        if n in (0, 1, 3):
            a1.plot(x, s, lw=1.4, color={0: GIVEN, 1: AUX, 3: GOAL}[n], label=f'עד n={n}')
    a1.legend(fontsize=8, frameon=False); a1.tick_params(labelsize=8); a1.set_yticks([])
    a2.bar(range(10), np.array(cs) ** 2, color=GOAL); a2.set_xlabel(r'$n$', fontsize=10); a2.tick_params(labelsize=8)
    a2.set_title(r'$|c_n|^2$', fontsize=10)
    plt.tight_layout()
