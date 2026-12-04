# Quantum course, math lesson M3: continuous probability and Gaussian integrals
from math import erf as _erf_q


@fig('QM03-a')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    x = np.linspace(-3, 5, 500)
    p = 0.6 * np.exp(-(x - 0.5) ** 2 / 1.2) + 0.25 * np.exp(-(x - 3) ** 2 / 0.5)
    p /= np.trapezoid(p, x)
    ax.plot(x, p, color=INK, lw=1.8)
    a, b = 1.0, 2.5
    m = (x >= a) & (x <= b)
    ax.fill_between(x[m], 0, p[m], color=GIVEN, alpha=0.35)
    P = np.trapezoid(p[m], x[m])
    ax.text(1.75, 0.08, f'{P:.2f}', fontsize=11, color=GIVEN, ha='center')
    ax.set_xticks([a, b]); ax.set_xticklabels([r'$a$', r'$b$'], fontsize=10)
    ax.set_ylabel(r'$\rho(x)$', fontsize=10); ax.tick_params(labelsize=8)
    ax.set_title('ההסתברות היא השטח, לא הגובה', fontsize=9)
    plt.tight_layout()


@fig('QM03-b')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    x = np.linspace(-4, 4, 500)
    p = np.exp(-x ** 2 / 2) / np.sqrt(2 * np.pi)
    ax.plot(x, p, color=INK, lw=1.8)
    ax.fill_between(x, 0, p, where=np.abs(x) <= 2, color=AUX, alpha=0.2)
    ax.fill_between(x, 0, p, where=np.abs(x) <= 1, color=GIVEN, alpha=0.35)
    ax.text(0, 0.17, '68%', ha='center', fontsize=10, color=GIVEN)
    ax.text(1.55, 0.03, '95%', ha='center', fontsize=9, color=AUX)
    ax.set_xticks([-2, -1, 0, 1, 2]); ax.set_xticklabels([r'$-2\sigma$', r'$-\sigma$', r'$\mu$', r'$\sigma$', r'$2\sigma$'])
    ax.tick_params(labelsize=9)
    plt.tight_layout()


@fig('QM03-c')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 3.0))
    X, Y = np.meshgrid(np.linspace(-2.5, 2.5, 200), np.linspace(-2.5, 2.5, 200))
    a1.contourf(X, Y, np.exp(-X ** 2 - Y ** 2), levels=20, cmap='Blues')
    for r in (0.6, 1.2, 1.8):
        t = np.linspace(0, 2 * np.pi, 100)
        a1.plot(r * np.cos(t), r * np.sin(t), color=GOAL, lw=0.9)
    a1.set_aspect('equal'); a1.set_title(r'$e^{-(x^2+y^2)} = e^{-r^2}$', fontsize=10)
    a1.tick_params(labelsize=7)
    a2.axis('off'); a2.set_xlim(0, 10); a2.set_ylim(0, 6)
    a2.text(5, 4.9, r'$I^2=\int\int e^{-x^2-y^2}dx\,dy$', fontsize=11, ha='center')
    a2.text(5, 3.5, r'$=\int_0^{2\pi}\int_0^\infty e^{-r^2}\,r\,dr\,d\theta$', fontsize=11, ha='center')
    a2.text(5, 2.1, r'$=2\pi\cdot\frac{1}{2}=\pi$', fontsize=11, ha='center')
    a2.text(5, 0.8, r'$I=\sqrt{\pi}$', fontsize=13, ha='center', color=GOAL)
    plt.tight_layout()


@fig('QM03-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    x = np.linspace(-6, 6, 600)
    p = 0.5 * np.exp(-np.abs(x))
    ax.plot(x, p, color=GOAL, lw=2, label=r'$\rho=\frac{1}{2}e^{-|x|}$')
    ax.fill_between(x, 0, p, color=GOAL, alpha=0.12)
    ax.axvline(np.sqrt(2), color=GIVEN, ls='--', lw=1); ax.axvline(-np.sqrt(2), color=GIVEN, ls='--', lw=1)
    ax.text(np.sqrt(2) + 0.1, 0.4, r'$\pm\sigma=\pm\sqrt{2}$', fontsize=9.5, color=GIVEN)
    ax.legend(fontsize=9, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM03-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    ax.plot([-0.3, 0, 0, 1, 1, 1.3], [0, 0, 1, 1, 0, 0], color=INK, lw=2)
    ax.fill_between([0, 1], 0, 1, color=GIVEN, alpha=0.2)
    ax.axvline(0.5, color=GOAL, lw=1.5)
    s = 1 / np.sqrt(12)
    ax.axvspan(0.5 - s, 0.5 + s, color=GOAL, alpha=0.1)
    ax.text(0.5, 1.07, r'$\langle x\rangle=L/2$', ha='center', fontsize=9.5, color=GOAL)
    ax.text(0.5 + s + 0.02, 0.55, r'$\sigma=L/\sqrt{12}$', fontsize=9.5, color=GOAL)
    ax.set_xticks([0, 1]); ax.set_xticklabels(['0', r'$L$']); ax.set_yticks([1]); ax.set_yticklabels([r'$1/L$'])
    ax.set_ylim(0, 1.25); ax.tick_params(labelsize=9)
    plt.tight_layout()


@fig('QM03-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    x = np.linspace(-4, 4, 500)
    for s, c in [(0.5, GOAL), (1.0, GIVEN), (2.0, AUX)]:
        ax.plot(x, np.exp(-x ** 2 / (2 * s ** 2)) / np.sqrt(2 * np.pi * s ** 2), color=c, lw=2,
                label=r'$\sigma=%.1f$' % s)
    ax.legend(fontsize=9, frameon=False); ax.tick_params(labelsize=8)
    ax.set_title('צר וגבוה או רחב ונמוך — השטח תמיד 1', fontsize=9)
    plt.tight_layout()


@fig('QM03-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    ks = np.linspace(0.2, 3, 50)
    ax.plot(ks, [_erf_q(k / np.sqrt(2)) for k in ks], color=GIVEN, lw=2, label='גאוסיאן')
    ax.plot(ks, [min(1, k / np.sqrt(3)) for k in ks], color=GOAL, lw=2, label='אחיד')
    ax.plot(ks, [1 - np.exp(-k * np.sqrt(2)) for k in ks], color=AUX, lw=2, label='לפלס')
    ax.axvline(1, color=GR, ls=':'); ax.set_xlabel(r'$k$', fontsize=10)
    ax.set_ylabel(r'$P(|x-\mu|<k\sigma)$', fontsize=10)
    ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM03-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    x = np.linspace(-3.5, 3.5, 500)
    ax.plot(x, np.exp(-x ** 2), color=GIVEN, lw=2, label=r'$e^{-x^2}$')
    ax.plot(x, x ** 2 * np.exp(-x ** 2), color=GOAL, lw=2, label=r'$x^2e^{-x^2}$')
    ax.fill_between(x, 0, x ** 2 * np.exp(-x ** 2), color=GOAL, alpha=0.15)
    ax.legend(fontsize=9, frameon=False); ax.tick_params(labelsize=8)
    ax.text(1.7, 0.75, r'$\int x^2e^{-x^2}dx=\frac{\sqrt{\pi}}{2}$', fontsize=10, color=GOAL)
    plt.tight_layout()
