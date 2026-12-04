# Quantum course, unit 16: variational method and WKB
from scipy.special import airy as _ai16, ai_zeros as _az16, eval_hermite as _H16
from math import factorial as _f16


@fig('Q16-a')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    b = np.linspace(0.03, 1.2, 300)
    E = 1.5 * b - 2 * np.sqrt(2 * b / np.pi)
    ax.plot(b, E, color=GOAL, lw=2.2); ax.axhline(-0.5, color=GIVEN, ls='--', lw=1.5)
    bm = 8 / (9 * np.pi); ax.plot(bm, -4 / (3 * np.pi), 'o', color=INK, ms=6)
    ax.text(bm + 0.05, -0.41, r'$-0.424$', fontsize=9.5); ax.text(0.85, -0.48, 'מדויק', fontsize=9, color=GIVEN); ax.text(1.03, -0.48, r'$-0.5$', fontsize=9.5, color=GIVEN)
    ax.set_xlabel(r'$\beta$', fontsize=10); ax.set_ylabel(r'$\langle H\rangle$  (Hartree)', fontsize=9.5); ax.tick_params(labelsize=8)
    ax.set_ylim(-0.55, 0.3)
    plt.tight_layout()


@fig('Q16-b')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    Z = np.linspace(1.2, 2.2, 300)
    ax.plot(Z, Z ** 2 - 4 * Z + 5 / 8 * Z, color=GOAL, lw=2.2)
    ax.axhline(-2.9037, color=GIVEN, ls='--', lw=1.5); ax.text(1.22, -2.895, 'מדויק', fontsize=9, color=GIVEN); ax.text(1.32, -2.895, r'$-2.904$', fontsize=9.5, color=GIVEN)
    zm = 27 / 16; ax.plot(zm, -zm ** 2, 'o', color=INK, ms=6); ax.text(zm - 0.04, -2.81, r'$-2.848$', fontsize=9.5)
    ax.set_xlabel(r'$Z_{\rm eff}$', fontsize=10); ax.set_ylabel(r'$\langle H\rangle$  (Hartree)', fontsize=9.5); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q16-c')
def _():
    f, ax = plt.subplots(figsize=(6.4, 3.0))
    n = 10; E = n + 0.5; A = np.sqrt(2 * E)
    x = np.linspace(-6, 6, 1500)
    psi = _H16(n, x) * np.exp(-x ** 2 / 2) / np.sqrt(np.sqrt(np.pi) * 2 ** n * _f16(n))
    ax.plot(x, psi, color=GR, lw=3, alpha=0.7, label='מדויק')
    xi = np.linspace(-A + 0.25, A - 0.25, 800); p = np.sqrt(2 * E - xi ** 2)
    ph = np.array([np.trapezoid(np.sqrt(np.maximum(2 * E - np.linspace(-A, t, 400) ** 2, 0)), np.linspace(-A, t, 400)) for t in xi])
    w = np.sqrt(2 / np.pi) / np.sqrt(p) * np.cos(ph - np.pi / 4)
    ax.plot(xi, w * np.sign(psi[np.argmin(np.abs(x - xi[5]))] / w[5]), color=GOAL, lw=1.4, ls='--', label='WKB')
    for s in (-A, A):
        ax.axvline(s, color=INK, ls=':', lw=1)
    ax.legend(fontsize=8.5, frameon=False, loc='upper right'); ax.set_xlabel(r'$x$', fontsize=10); ax.tick_params(labelsize=8); ax.set_yticks([])
    plt.tight_layout()


@fig('Q16-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    n = np.arange(1, 9); a = -_az16(8)[0]
    ex = 2 ** (-1 / 3) * a; wk = 0.5 * (3 * np.pi * (n - 0.25)) ** (2 / 3)
    ax.semilogy(n, np.abs(wk - ex) / ex, 'o-', color=GOAL, lw=2)
    ax.set_xlabel(r'$n$', fontsize=10); ax.set_ylabel('שגיאה יחסית', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q16-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    a = np.linspace(0.2, 4, 200); E, V0 = 0.5, 1.0; k = np.sqrt(2 * (V0 - E))
    T = 1 / (1 + V0 ** 2 * np.sinh(k * a) ** 2 / (4 * E * (V0 - E)))
    ax.semilogy(a, T, color=GIVEN, lw=2.2, label='מדויק')
    ax.semilogy(a, np.exp(-2 * k * a), color=GOAL, lw=1.8, ls='--', label=r'$e^{-2\kappa a}$')
    ax.set_xlabel('רוחב המחסום', fontsize=8.6); ax.set_ylabel(r'$T$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q16-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    x = np.linspace(0, 1, 300)
    ax.plot(x, np.sqrt(2) * np.sin(np.pi * x), color=GR, lw=4, alpha=0.6, label='מדויק: E = 4.935')
    ax.plot(x, np.sqrt(30) * x * (1 - x), color=GOAL, lw=2, ls='--', label='ניסיון: E = 5')
    ax.legend(fontsize=8.5, frameon=False, loc='lower center'); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q16-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    x = np.linspace(-5, 5, 1400); E, U = fd_eigs_q(x ** 4, x, 10)
    n = np.arange(10)
    from scipy.special import gamma as _g
    I = 2 * np.sqrt(2) * np.sqrt(np.pi) * _g(5 / 4) / _g(7 / 4)  # oint sqrt(2(E - x^4)) dx = I * E^{3/4}
    Ewkb = (2 * np.pi * (n + 0.5) / I) ** (4 / 3)
    ax.plot(n, E, 'o', color=INK, ms=6, label='נומרי')
    ax.plot(n, Ewkb, 's', color=GOAL, ms=4, mfc='none', label='WKB')
    ax.set_xlabel(r'$n$', fontsize=10); ax.set_ylabel(r'$E_n$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q16-y3')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    z = np.linspace(-12, 4, 1200)
    ax.plot(z, _ai16(z)[0], color=GR, lw=3, alpha=0.7, label='איירי (מדויק)')
    zl = z[z < -0.3]; zr = z[z > 0.3]
    ax.plot(zl, np.pi ** -0.5 * (-zl) ** -0.25 * np.sin(2 / 3 * (-zl) ** 1.5 + np.pi / 4), color=GOAL, lw=1.4, ls='--', label='WKB')
    ax.plot(zr, 0.5 * np.pi ** -0.5 * zr ** -0.25 * np.exp(-2 / 3 * zr ** 1.5), color=GOAL, lw=1.4, ls='--')
    ax.axvline(0, color=INK, ls=':'); ax.set_ylim(-0.6, 1.0); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    ax.text(0.15, 0.85, 'נקודת מפנה', fontsize=8.5)
    plt.tight_layout()
