# Quantum course, unit 18: scattering theory
from scipy.special import spherical_jn as _sj18, spherical_yn as _sy18


@fig('Q18-a')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.4))
    ax.set_xlim(-6, 6); ax.set_ylim(-3.4, 3.4); ax.set_aspect('equal'); ax.axis('off')
    for x in np.arange(-5.8, -0.6, 0.7):
        ax.plot([x, x], [-3.2, 3.2], color=GIVEN, lw=1.2, alpha=0.7)
    t = np.linspace(-1.2, 1.2, 100)
    for r in np.arange(1.0, 6.0, 0.7):
        ax.plot(r * np.cos(t), r * np.sin(t), color=GOAL, lw=1.2, alpha=0.8)
    ax.add_patch(_Ci_av((0, 0), 0.35, fc=INK))
    ax.annotate('', xy=(-1.0, 2.8), xytext=(-5.8, 2.8), arrowprops=dict(arrowstyle='-|>', color=GIVEN))
    ax.text(-5.8, 3.0, r'$e^{ikz}$', fontsize=11, color=GIVEN)
    ax.text(3.6, 2.6, r'$f(\theta)\frac{e^{ikr}}{r}$', fontsize=11, color=GOAL)
    ax.plot([0, 4.5], [0, 2.1], color=INK, ls='--', lw=1); ax.text(1.4, 0.25, r'$\theta$', fontsize=11)
    plt.tight_layout()


@fig('Q18-b')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    th = np.linspace(5, 175, 300)
    ax.semilogy(th, 1 / np.sin(np.radians(th) / 2) ** 4, color=GOAL, lw=2.2, label='רתרפורד')
    d = np.array([15, 30, 45, 60, 75, 105, 135, 150]); rng = np.random.default_rng(2)
    ax.semilogy(d, 1 / np.sin(np.radians(d) / 2) ** 4 * np.exp(rng.normal(0, 0.12, len(d))), 'o', color=INK, ms=5, label='מדידות (המחשה)')
    ax.set_xlabel('זווית פיזור (מעלות)'.replace('(מעלות)', 'במעלות'), fontsize=8.6); ax.set_ylabel(r'$d\sigma/d\Omega$', fontsize=10)
    ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q18-c')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    r = np.linspace(0, 12, 800); k = 1.0; a = 2.0; V0 = 1.2
    K = np.sqrt(k ** 2 + 2 * V0)
    d0 = np.arctan(k / K * np.tan(K * a)) - k * a
    u = np.where(r < a, np.sin(K * r) * np.sin(k * a + d0) / np.sin(K * a), np.sin(k * r + d0))
    ax.plot(r, np.sin(k * r), color=GR, lw=2, ls='--', label='בלי פוטנציאל')
    ax.plot(r, u, color=GOAL, lw=2, label='עם בור מושך')
    ax.axvspan(0, a, color=AUX, alpha=0.12)
    ax.axhline(0, color=GR, lw=0.6); ax.set_xlabel(r'$r$', fontsize=10); ax.set_ylabel(r'$u_0(r)$', fontsize=10)
    ax.legend(fontsize=8.5, frameon=False, loc='upper right', ncol=2); ax.tick_params(labelsize=8)
    ax.set_ylim(-1.3, 1.75)
    plt.tight_layout()


@fig('Q18-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    th = np.linspace(2, 180, 400); s = np.sin(np.radians(th) / 2)
    for mu, c in [(0.0, GOAL), (0.5, AUX), (2.0, GIVEN)]:
        ax.semilogy(th, 1 / (4 * s ** 2 + mu ** 2) ** 2, color=c, lw=2, label=r'$\mu/k=%g$' % mu)
    ax.set_xlabel('זווית במעלות', fontsize=8.6); ax.set_ylabel(r'$d\sigma/d\Omega$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q18-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    ka = np.linspace(0.02, 12, 300); sig = []
    for x in ka:
        s = 0
        for l in range(int(x) + 20):
            d = np.arctan2(_sj18(l, x), _sy18(l, x))
            s += (2 * l + 1) * np.sin(d) ** 2
        sig.append(4 * s / x ** 2)
    ax.plot(ka, sig, color=GOAL, lw=2.2)
    ax.axhline(4, color=GIVEN, ls='--'); ax.axhline(2, color=AUX, ls='--')
    ax.text(8, 4.1, r'$4\pi a^2$', fontsize=10, color=GIVEN); ax.text(8, 2.1, r'$2\pi a^2$', fontsize=10, color=AUX)
    ax.set_xlabel(r'$ka$', fontsize=10); ax.set_ylabel(r'$\sigma/\pi a^2$', fontsize=10); ax.set_ylim(0, 4.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q18-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    x = np.linspace(0.05, 14, 600)
    F = 3 * (np.sin(x) - x * np.cos(x)) / x ** 3
    ax.semilogy(x, F ** 2, color=GOAL, lw=2)
    ax.set_xlabel(r'$qR$', fontsize=10); ax.set_ylabel(r'$|F(q)|^2$', fontsize=10); ax.set_ylim(1e-6, 1.5); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q18-y2')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.8))
    E = np.linspace(0, 4, 500); E0, G = 2.0, 0.25
    d = np.arctan2(G / 2, E0 - E)
    a1.plot(E, np.degrees(d), color=GIVEN, lw=2); a1.axhline(90, color=GR, ls=':'); a1.set_ylabel(r'$\delta_\ell$  [deg]', fontsize=9.5)
    a2.plot(E, np.sin(d) ** 2, color=GOAL, lw=2); a2.set_ylabel(r'$\sin^2\delta_\ell$', fontsize=10)
    for ax in (a1, a2):
        ax.set_xlabel(r'$E$', fontsize=10); ax.tick_params(labelsize=8); ax.axvline(E0, color=GR, ls=':')
    plt.tight_layout()


@fig('Q18-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    a = 1.0; V0 = 12.0; k = np.linspace(0.02, 4, 600)
    K = np.sqrt(k ** 2 + 2 * V0)
    d0 = np.arctan(k / K * np.tan(K * a)) - k * a
    ax.plot(k, 4 * np.pi * np.sin(d0) ** 2 / k ** 2, color=GOAL, lw=2.2)
    ax.set_xlabel(r'$ka$', fontsize=10); ax.set_ylabel(r'$\sigma_0$', fontsize=10); ax.tick_params(labelsize=8); ax.set_ylim(0, 4)
    ax.text(2.2, 0.5, 'כמעט שקוף', fontsize=9)
    plt.tight_layout()
