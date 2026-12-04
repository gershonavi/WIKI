# Quantum course, math lesson M10: spherical coordinates and separation of variables
from scipy.special import jv as _J10, jn_zeros as _jz10, spherical_jn as _sj10


@fig('QM10-a')
def _():
    f, ax = plt.subplots(figsize=(4.6, 4.0))
    ax.axis('off'); ax.set_xlim(-1.6, 1.8); ax.set_ylim(-1.3, 1.7); ax.set_aspect('equal')
    def P3(x, y, z):
        return np.array([y - 0.55 * x, z - 0.35 * x])
    O = P3(0, 0, 0)
    for v, lab in [((1.4, 0, 0), 'x'), ((0, 1.5, 0), 'y'), ((0, 0, 1.5), 'z')]:
        e = P3(*v); ax.annotate('', xy=e, xytext=O, arrowprops=dict(arrowstyle='-|>', color=INK, lw=1.2))
        ax.text(*(e + 0.06), lab, fontsize=11)
    r, th, ph = 1.2, 0.8, 0.9
    pt = (r * np.sin(th) * np.cos(ph), r * np.sin(th) * np.sin(ph), r * np.cos(th))
    Pp = P3(*pt); Pb = P3(pt[0], pt[1], 0)
    ax.plot(*zip(O, Pp), color=GOAL, lw=2); ax.plot(*Pp, 'o', color=GOAL, ms=6)
    ax.plot(*zip(O, Pb), color=GR, ls='--'); ax.plot(*zip(Pb, Pp), color=GR, ls='--')
    ax.text(*(0.5 * Pp + np.array([-0.2, 0.05])), r'$r$', fontsize=12, color=GOAL)
    t = np.linspace(0, th, 30); arc = np.array([P3(0.45 * np.sin(a) * np.cos(ph), 0.45 * np.sin(a) * np.sin(ph), 0.45 * np.cos(a)) for a in t])
    ax.plot(arc[:, 0], arc[:, 1], color=GIVEN, lw=1.6); ax.text(*(arc[15] + np.array([0.05, 0.05])), r'$\theta$', fontsize=12, color=GIVEN)
    t = np.linspace(0, ph, 30); arc = np.array([P3(0.5 * np.cos(a), 0.5 * np.sin(a), 0) for a in t])
    ax.plot(arc[:, 0], arc[:, 1], color=AUX, lw=1.6); ax.text(*(arc[15] + np.array([0.0, -0.2])), r'$\varphi$', fontsize=12, color=AUX)
    plt.tight_layout()


@fig('QM10-b')
def _():
    f, axs = plt.subplots(2, 3, figsize=(6.2, 3.6))
    X, Y = np.meshgrid(np.linspace(0, 1, 120), np.linspace(0, 1, 120))
    for ax, (n, m) in zip(axs.flat, [(1, 1), (2, 1), (1, 2), (2, 2), (3, 1), (3, 2)]):
        ax.imshow(np.sin(n * np.pi * X) * np.sin(m * np.pi * Y), cmap='RdBu_r', origin='lower', vmin=-1, vmax=1)
        ax.set_xticks([]); ax.set_yticks([]); ax.set_title(r'$(%d,%d)$' % (n, m), fontsize=9)
    plt.tight_layout()


@fig('QM10-c')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.8))
    lev = {}
    for n in range(1, 6):
        for m in range(1, 6):
            lev.setdefault(n * n + m * m, []).append((n, m))
    for E, st in sorted(lev.items()):
        if E > 20:
            continue
        for k, s in enumerate(st):
            ax.plot([k * 0.6, k * 0.6 + 0.45], [E, E], color=GOAL if len(st) > 1 else GIVEN, lw=2)
        ax.text(1.4, E, ', '.join('(%d,%d)' % s for s in st), fontsize=8, va='center')
    ax.set_xlim(-0.2, 3.6); ax.set_xticks([]); ax.set_ylabel(r'$n^2+m^2$', fontsize=10); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM10-e1')
def _():
    f, axs = plt.subplots(1, 3, figsize=(6.4, 2.4))
    X, Y = np.meshgrid(np.linspace(-1, 1, 200), np.linspace(-1, 1, 200))
    R = np.hypot(X, Y); PH = np.arctan2(Y, X)
    for ax, (m, k) in zip(axs, [(0, 1), (1, 1), (0, 2)]):
        z = _jz10(m, k)[-1]
        F = np.where(R <= 1, _J10(m, z * R) * np.cos(m * PH), np.nan)
        ax.imshow(F, cmap='RdBu_r', origin='lower', vmin=-np.nanmax(np.abs(F)), vmax=np.nanmax(np.abs(F)))
        ax.set_xticks([]); ax.set_yticks([]); ax.set_title(r'$m=%d,\ k=%d$' % (m, k), fontsize=9)
        ax.axis('off')
    plt.tight_layout()


@fig('QM10-e2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    r = np.linspace(0.001, 15, 600)
    for l, c in [(0, GIVEN), (1, GOAL), (2, AUX)]:
        ax.plot(r, _sj10(l, r), color=c, lw=1.9, label=r'$j_%d(kr)$' % l)
    ax.axhline(0, color=GR, lw=0.6); ax.set_xlabel(r'$kr$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM10-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    r = np.linspace(0, 6, 400)
    ax.plot(r, np.exp(-2 * r) / np.pi, color=GIVEN, lw=1.8, ls='--', label=r'$|\psi|^2$')
    ax.plot(r, 4 * r ** 2 * np.exp(-2 * r), color=GOAL, lw=2.2, label=r'$4\pi r^2|\psi|^2$')
    ax.axvline(1, color=GR, ls=':'); ax.set_xlabel(r'$r/a$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM10-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.0))
    for N in range(5):
        g = (N + 1) * (N + 2) // 2
        for k in range(g):
            ax.plot([k * 0.5, k * 0.5 + 0.38], [N + 1.5, N + 1.5], color=GOAL, lw=2)
        ax.text(8.0, N + 1.5, f'{g}', fontsize=9, va='center')
    ax.set_xlim(-0.3, 8.6); ax.set_xticks([]); ax.set_ylabel(r'$E/\hbar\omega$', fontsize=10); ax.tick_params(labelsize=8)
    ax.text(7.2, 6.4, 'ניוון', fontsize=8.5)
    plt.tight_layout()


@fig('QM10-y3')
def _():
    f, axs = plt.subplots(1, 4, figsize=(6.6, 1.9), subplot_kw={'projection': 'polar'})
    ph = np.linspace(0, 2 * np.pi, 400)
    for ax, m, c in zip(axs, [0, 1, 2, 1.5], [GIVEN, GIVEN, GIVEN, GOAL]):
        ax.plot(ph, 1 + 0.35 * np.cos(m * ph), color=c, lw=2)
        ax.set_yticks([]); ax.set_xticks([]); ax.set_ylim(0, 1.5); ax.set_title(r'$m=%s$' % m, fontsize=9)
    plt.tight_layout()
