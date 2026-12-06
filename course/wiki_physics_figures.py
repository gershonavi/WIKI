"""Figures for the physics articles in wiki/ (translated from English Wikipedia and expanded).

    python3 course/wiki_physics_figures.py          # draw everything into course/img/
    python3 course/wiki_physics_figures.py DG       # only figures whose key starts with DG

Labels are Latin letters / math only; the Hebrew caption is in the article.
Every curve that is a theoretical prediction is computed here from the formula in the article;
every point marked as a measurement carries its error bar.
"""
import os, sys
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, Rectangle, Circle, Arc, Polygon
import numpy as np

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'img')
os.makedirs(OUT, exist_ok=True)
plt.rcParams.update({'svg.fonttype': 'none', 'font.size': 11, 'axes.spines.top': False,
                     'axes.spines.right': False, 'mathtext.fontset': 'stix'})
BLUE, RED, GREEN, ORANGE, INK, GREY = '#1f6feb', '#d1242f', '#1a7f37', '#e16f24', '#24292f', '#9a9a9a'
FIGS = {}

# exact SI constants and CODATA 2022 electron mass
h, e, kB, NA, c = 6.62607015e-34, 1.602176634e-19, 1.380649e-23, 6.02214076e23, 299792458.0
me = 9.1093837139e-31


def fig(key):
    def deco(f):
        FIGS[key] = f
        return f
    return deco


def save(key):
    plt.savefig(os.path.join(OUT, key + '.svg'), bbox_inches='tight', pad_inches=0.08)
    if os.environ.get('PREVIEW'):
        plt.savefig(os.path.join(os.environ['PREVIEW'], key + '.png'), dpi=70, bbox_inches='tight')
    plt.close('all')


def arrow(ax, A, B, c=INK, lw=1.6, ms=12, ls='-'):
    ax.add_patch(FancyArrowPatch(A, B, arrowstyle='-|>', mutation_scale=ms, color=c, lw=lw, ls=ls))


def blank(w=5.2, h=3.4):
    f, ax = plt.subplots(figsize=(w, h))
    ax.set_aspect('equal')
    ax.axis('off')
    return ax


# ===================================================================== Davisson–Germer
@fig('DG-1-apparatus')
def dg_apparatus():
    ax = blank(5.4, 3.6)
    # crystal
    ax.add_patch(Rectangle((-1.2, -0.5), 2.4, 0.5, fc='#c9d6e3', ec=INK))
    ax.text(0, -0.28, 'Ni single crystal', ha='center', va='center', fontsize=9)
    # gun
    ax.add_patch(Rectangle((-0.25, 2.6), 0.5, 0.7, fc='#f3e1c7', ec=INK))
    ax.text(0.35, 3.0, 'electron gun\n(accelerated by V)', fontsize=9, va='center')
    arrow(ax, (0, 2.55), (0, 0.05), c=BLUE, lw=2)
    ax.text(-0.12, 1.4, 'incident beam', rotation=90, ha='right', va='center', fontsize=9, color=BLUE)
    # detector on an arc
    th = np.radians(50)
    R = 2.4
    D = (R * np.sin(th), R * np.cos(th))
    arrow(ax, (0, 0.05), (D[0] * 0.93, D[1] * 0.93), c=RED, lw=2)
    ax.add_patch(Circle(D, 0.16, fc=RED, ec=INK))
    ax.text(D[0] + 0.22, D[1] + 0.05, 'detector\n(rotatable)', fontsize=9, va='center')
    tt = np.linspace(0, np.radians(80), 100)
    ax.plot(R * np.sin(tt), R * np.cos(tt), ls=':', color=GREY)
    ax.add_patch(Arc((0, 0.05), 1.4, 1.4, theta1=90 - 50, theta2=90, color=ORANGE, lw=1.6))
    ax.text(0.28, 0.85, r'$\theta$', color=ORANGE, fontsize=13)
    ax.set_xlim(-1.4, 3.6)
    ax.set_ylim(-0.7, 3.5)
    save('DG-1-apparatus')


@fig('DG-2-geometry')
def dg_geometry():
    ax = blank(5.2, 3.2)
    d = 1.6
    th = np.radians(50)
    for k in range(-1, 3):
        ax.add_patch(Circle((k * d, 0), 0.12, fc=GREY, ec=INK))
    for x0 in (0, d):
        arrow(ax, (x0, 2.0), (x0, 0.15), c=BLUE)
        arrow(ax, (x0, 0.15), (x0 + 2.0 * np.sin(th), 0.15 + 2.0 * np.cos(th)), c=RED)
    # path difference: from atom at 0, perpendicular foot on the ray from atom at d? show d sin(theta)
    foot = np.array([0, 0.15]) + d * np.sin(th) * np.array([np.sin(th), np.cos(th)])
    ax.plot([d, foot[0]], [0.15, foot[1]], ls='--', color=GREEN)
    ax.plot([0, foot[0]], [0.15, foot[1]], color=ORANGE, lw=3.5, alpha=0.6)
    ax.text(0.15, 0.95, r'$d\,\sin\theta$', color=ORANGE, fontsize=12)
    ax.annotate('', (0, -0.35), (d, -0.35), arrowprops=dict(arrowstyle='<->', color=INK))
    ax.text(d / 2, -0.6, r'$d$', ha='center', fontsize=12)
    ax.add_patch(Arc((d, 0.15), 1.0, 1.0, theta1=90 - 50, theta2=90, color=ORANGE))
    ax.text(d + 0.18, 0.75, r'$\theta$', color=ORANGE, fontsize=12)
    ax.set_xlim(-2.0, 4.6)
    ax.set_ylim(-0.8, 2.2)
    save('DG-2-geometry')


@fig('DG-3-wavelength')
def dg_wavelength():
    V = np.linspace(15, 200, 400)
    lam = h / np.sqrt(2 * me * e * V) * 1e10
    f, ax = plt.subplots(figsize=(5.4, 3.4))
    ax.plot(V, lam, color=BLUE, lw=2, label=r'theory: $\lambda=h/\sqrt{2m_e eV}$')
    ax.errorbar([54], [1.65], yerr=[0.025], fmt='o', color=RED, capsize=4,
                label=r'measured: $d\sin\theta$, $\theta=50^\circ\pm1^\circ$')
    ax.set_xlabel('accelerating voltage V (volt)')
    ax.set_ylabel(r'wavelength $\lambda$ (Å)')
    ax.set_xlim(0, 200)
    ax.set_ylim(0.5, 3.4)
    ax.legend(frameon=False, fontsize=9)
    ins = ax.inset_axes([0.55, 0.45, 0.4, 0.28])
    ins.plot(V, lam, color=BLUE)
    ins.errorbar([54], [1.65], yerr=[0.025], fmt='o', color=RED, capsize=3)
    ins.set_xlim(50, 58)
    ins.set_ylim(1.6, 1.71)
    ins.tick_params(labelsize=7)
    save('DG-3-wavelength')


@fig('DG-4-polar')
def dg_polar():
    # schematic: smooth background + a diffraction lobe at 50 degrees (shape only, not data)
    th = np.radians(np.linspace(0, 90, 400))
    bg = 0.55 * np.cos(th) ** 0.6 + 0.15
    lobe = 0.55 * np.exp(-((np.degrees(th) - 50) / 6) ** 2)
    f = plt.figure(figsize=(4.2, 3.6))
    ax = f.add_subplot(projection='polar')
    ax.set_theta_zero_location('N')
    ax.set_theta_direction(-1)
    ax.set_thetamin(0)
    ax.set_thetamax(90)
    ax.plot(th, bg, color=GREY, ls='--', label='polycrystal (before 1925)')
    ax.plot(th, bg + lobe, color=RED, lw=2, label='single crystal, V = 54 V')
    ax.set_yticklabels([])
    ax.legend(loc='lower left', bbox_to_anchor=(-0.1, -0.25), frameon=False, fontsize=8)
    save('DG-4-polar')


# ===================================================================== Elementary charge
@fig('EC-1-millikan')
def ec_millikan():
    # drop charges are integer multiples of e: illustrative set of drops q = n e plus noise
    rng = np.random.default_rng(3)
    n = rng.integers(1, 9, 40)
    q = n * e * (1 + rng.normal(0, 0.012, n.size))
    f, ax = plt.subplots(figsize=(5.4, 3.2))
    ax.plot(range(len(q)), q / 1e-19, 'o', color=BLUE, ms=5)
    for k in range(1, 10):
        ax.axhline(k * e / 1e-19, color=GREY, lw=0.7, ls=':')
        ax.text(len(q) + 0.5, k * e / 1e-19, f'{k}e', va='center', fontsize=8, color=GREY)
    ax.set_xlabel('drop number')
    ax.set_ylabel(r'charge $q$ ($10^{-19}$ C)')
    ax.set_xlim(-1, len(q) + 3)
    save('EC-1-millikan')


@fig('EC-2-history')
def ec_history():
    esu = 1 / (10 * c)
    names = ['Planck 1901', 'Millikan 1913', 'Millikan 1917', 'SI 2019 (exact)']
    vals = np.array([4.69e-10 * esu, 4.774e-10 * esu, 4.774e-10 * esu, e]) / 1e-19
    errs = np.array([0, 0.009e-10 * esu, 0.005e-10 * esu, 0]) / 1e-19
    f, ax = plt.subplots(figsize=(5.4, 2.8))
    y = np.arange(len(names))[::-1]
    ax.errorbar(vals, y, xerr=errs, fmt='o', color=BLUE, capsize=4)
    ax.axvline(e / 1e-19, color=RED, lw=1)
    ax.set_yticks(y)
    ax.set_yticklabels(names)
    ax.set_xlabel(r'$e$ ($10^{-19}$ C)')
    save('EC-2-history')


@fig('EC-3-quarks')
def ec_quarks():
    ax = blank(5.0, 2.4)
    for x0, name, qs in ((0, 'p = uud', ['+2/3', '+2/3', '-1/3']), (2.8, 'n = udd', ['+2/3', '-1/3', '-1/3'])):
        ax.add_patch(Circle((x0 + 1, 1), 0.95, fc='#eef3f8', ec=INK))
        for (dx, dy), q in zip([(-0.4, 0.25), (0.4, 0.25), (0, -0.4)], qs):
            col = RED if q.startswith('+') else BLUE
            ax.add_patch(Circle((x0 + 1 + dx, 1 + dy), 0.24, fc=col, ec=INK, alpha=0.8))
            ax.text(x0 + 1 + dx, 1 + dy, q, ha='center', va='center', fontsize=7, color='white')
        ax.text(x0 + 1, -0.2, name, ha='center', fontsize=11)
    ax.text(1, 2.15, r'$\frac{2}{3}+\frac{2}{3}-\frac{1}{3}=1$', ha='center', fontsize=11)
    ax.text(3.8, 2.15, r'$\frac{2}{3}-\frac{1}{3}-\frac{1}{3}=0$', ha='center', fontsize=11)
    ax.set_xlim(-0.2, 5.0)
    ax.set_ylim(-0.5, 2.5)
    save('EC-3-quarks')


# ===================================================================== Inertial frame
@fig('IF-1-cars')
def if_cars():
    t = np.linspace(0, 35, 200)
    x1 = 200 + 22 * t
    x2 = 30 * t
    f, axs = plt.subplots(1, 2, figsize=(7.4, 3.0))
    axs[0].plot(t, x1, color=BLUE, label='front car (22 m/s)')
    axs[0].plot(t, x2, color=RED, label='rear car (30 m/s)')
    axs[0].plot([25], [750], 'ko')
    axs[0].set_title('road frame', fontsize=10)
    axs[0].set_xlabel('t (s)')
    axs[0].set_ylabel('x (m)')
    axs[0].legend(frameon=False, fontsize=8)
    axs[1].plot(t, 0 * t + 200, color=BLUE)
    axs[1].plot(t, 8 * t, color=RED)
    axs[1].plot([25], [200], 'ko')
    axs[1].set_title("front-car frame: x' = x - 22t", fontsize=10)
    axs[1].set_xlabel('t (s)')
    axs[1].set_ylabel("x' (m)")
    for a in axs:
        a.axvline(25, color=GREY, ls=':')
    plt.tight_layout()
    save('IF-1-cars')


@fig('IF-2-rotating')
def if_rotating():
    # a free particle moving in a straight line, seen from a rotating frame
    t = np.linspace(0, 1.0, 300)
    x, y = -1 + 2 * t, 0.3 + 0 * t
    W = 2.2
    xr = x * np.cos(W * t) + y * np.sin(W * t)
    yr = -x * np.sin(W * t) + y * np.cos(W * t)
    f, axs = plt.subplots(1, 2, figsize=(7.0, 3.3))
    for a, (X, Y), ttl in ((axs[0], (x, y), 'inertial frame: straight line'),
                           (axs[1], (xr, yr), r'rotating frame ($\Omega$): curved path')):
        a.plot(X, Y, color=BLUE, lw=2)
        a.plot(X[0], Y[0], 'o', color=GREEN)
        a.plot(X[-1], Y[-1], 's', color=RED)
        a.set_aspect('equal')
        a.set_xlim(-1.3, 1.3)
        a.set_ylim(-1.3, 1.3)
        a.set_title(ttl, fontsize=10)
        a.plot([0], [0], '+', color=INK)
    plt.tight_layout()
    save('IF-2-rotating')


@fig('IF-3-forces')
def if_forces():
    ax = blank(4.8, 3.8)
    ax.add_patch(Circle((0, 0), 1.6, fc='none', ec=GREY, ls=':'))
    ax.add_patch(Circle((0, 0), 0.12, fc='white', ec=INK))
    ax.plot([0], [0], 'o', color=INK, ms=2.5)
    ax.text(-0.35, -0.38, r'$\mathbf{\Omega}\odot$', fontsize=11)
    P = np.array([1.0, 0.6])
    ax.plot(*P, 'o', color=INK)
    u = P / np.linalg.norm(P)
    v = np.array([-0.35, 0.8])
    arrow(ax, P, P + v, c=BLUE)
    ax.text(*(P + v + [-0.1, 0.08]), r"$\mathbf{v}'$", color=BLUE, fontsize=12)
    arrow(ax, P, P + 0.8 * u, c=RED)
    ax.text(*(P + 0.85 * u + [0.05, -0.05]), r'$-m\Omega\times(\Omega\times r)$', color=RED, fontsize=9)
    cor = np.array([v[1], -v[0]])
    arrow(ax, P, P + 0.7 * cor, c=ORANGE)
    ax.text(*(P + 0.7 * cor + [0.05, -0.2]), r"$-2m\Omega\times v'$", color=ORANGE, fontsize=9)
    ax.set_xlim(-1.8, 3.0)
    ax.set_ylim(-1.8, 1.9)
    save('IF-3-forces')


# ===================================================================== Laws of thermodynamics
@fig('TD-1-carnot')
def td_carnot():
    # Carnot cycle of 1 mol ideal monatomic gas between 500 K and 300 K
    R = kB * NA
    g = 5 / 3
    Th, Tc = 500.0, 300.0
    V1, V2 = 10e-3, 20e-3
    V3 = V2 * (Th / Tc) ** (1 / (g - 1))
    V4 = V1 * (Th / Tc) ** (1 / (g - 1))
    f, ax = plt.subplots(figsize=(5.2, 3.5))

    def iso(Va, Vb, T, col):
        V = np.linspace(Va, Vb, 200)
        ax.plot(V * 1e3, R * T / V / 1e3, color=col, lw=2)

    def adia(Va, Vb, Ta):
        V = np.linspace(Va, Vb, 200)
        pa = R * Ta / Va
        ax.plot(V * 1e3, pa * (Va / V) ** g / 1e3, color=INK, lw=2)
    iso(V1, V2, Th, RED)
    adia(V2, V3, Th)
    iso(V3, V4, Tc, BLUE)
    adia(V4, V1, Tc)
    for k, (V, T) in enumerate(((V1, Th), (V2, Th), (V3, Tc), (V4, Tc)), 1):
        ax.plot(V * 1e3, R * T / V / 1e3, 'o', color=INK, ms=4)
        ax.text(V * 1e3 + 0.6, R * T / V / 1e3 + 8, str(k), fontsize=10)
    ax.text(15, 300, r'$T_h=500$ K: $Q_h$ in', color=RED, fontsize=9)
    ax.text(27, 95, r'$T_c=300$ K: $Q_c$ out', color=BLUE, fontsize=9)
    ax.text(28, 200, r'$\eta = 1-\frac{T_c}{T_h} = 0.4$', fontsize=12)
    ax.set_xlabel('V (litre)')
    ax.set_ylabel('p (kPa)')
    save('TD-1-carnot')


@fig('TD-2-entropy')
def td_entropy():
    # two blocks of equal heat capacity approaching common temperature; total entropy rises
    C = 1.0
    T1, T2 = 400.0, 200.0
    s = np.linspace(0, 1, 200)
    Ta = T1 - (T1 - T2) / 2 * s
    Tb = T2 + (T1 - T2) / 2 * s
    S = C * np.log(Ta / T1) + C * np.log(Tb / T2)
    f, axs = plt.subplots(1, 2, figsize=(7.2, 2.9))
    axs[0].plot(s, Ta, color=RED, label='hot block')
    axs[0].plot(s, Tb, color=BLUE, label='cold block')
    axs[0].set_xlabel('progress of heat flow')
    axs[0].set_ylabel('T (K)')
    axs[0].legend(frameon=False, fontsize=8)
    axs[1].plot(s, S, color=GREEN, lw=2)
    axs[1].set_xlabel('progress of heat flow')
    axs[1].set_ylabel(r'$\Delta S_{total}/C$')
    plt.tight_layout()
    save('TD-2-entropy')


@fig('TD-3-third')
def td_third():
    # entropy of a two-level system vs temperature
    x = np.linspace(0.02, 5, 400)  # kT / gap

    def S(g0):
        Z = g0 + np.exp(-1 / x)
        E = np.exp(-1 / x) / Z
        return np.log(Z) + E / x
    f, ax = plt.subplots(figsize=(5.0, 3.0))
    ax.plot(x, S(1), color=BLUE, lw=2, label='unique ground state: S(0) = 0')
    ax.plot(x, S(2), color=RED, ls='--', lw=2, label=r'twofold ground state: S(0) = $k_B\ln 2$')
    ax.axhline(np.log(2), color=GREY, ls=':')
    ax.set_xlabel(r'$k_BT/\Delta$')
    ax.set_ylabel(r'$S/k_B$')
    ax.set_ylim(0, 1.25)
    ax.legend(frameon=False, fontsize=8, loc='lower right')
    save('TD-3-third')


# ===================================================================== Thermodynamic temperature
@fig('TT-1-scales')
def tt_scales():
    pts = [('absolute zero', 0), ('N$_2$ boils', 77.36), ('water freezes', 273.15),
           ('body', 310.15), ('water boils', 373.124)]
    f, ax = plt.subplots(figsize=(5.8, 3.0))
    ax.axis('off')
    cols = ['', 'K', r'$^\circ$C', r'$^\circ$F', r'$^\circ$R']
    for j2, cname in enumerate(cols):
        ax.text(0.30 + 0.17 * j2, 1.0, cname, ha='center', fontsize=10, weight='bold')
    for i2, (n, T) in enumerate(pts):
        y = 0.82 - 0.17 * i2
        vals = [T, T - 273.15, 1.8 * (T - 273.15) + 32, 1.8 * T]
        ax.text(0.0, y, n, fontsize=10)
        for j2, v in enumerate(vals):
            ax.text(0.47 + 0.17 * j2, y, f'{v:.2f}', ha='center', fontsize=10, color=BLUE if j2 in (0, 3) else INK)
    ax.set_xlim(0, 1.15)
    ax.set_ylim(0.1, 1.08)
    save('TT-1-scales')


@fig('TT-2-maxwell')
def tt_maxwell():
    M = 0.028838
    v = np.linspace(0, 1600, 500)
    f, ax = plt.subplots(figsize=(5.6, 3.3))
    for T, col in ((100, BLUE), (296.15, GREEN), (1000, RED)):
        a = M / (2 * kB * NA * T)
        fv = 4 * np.pi * (a / np.pi) ** 1.5 * v ** 2 * np.exp(-a * v ** 2)
        ax.plot(v, fv * 1e3, color=col, label=f'T = {T:g} K')
    T = 296.15
    for k, name, ls in ((2, r'$v_p$', ':'), (8 / np.pi, r'$\bar v$', '--'), (3, r'$v_{rms}$', '-.')):
        vv = np.sqrt(k * kB * NA * T / M)
        ax.axvline(vv, color=GREEN, ls=ls, lw=1)
        ax.text(vv + 8, {2: 3.3, 8 / np.pi: 2.9, 3: 2.5}[k], name + f' = {vv:.0f} m/s', fontsize=8, color=GREEN)
    ax.set_xlabel('v (m/s), air')
    ax.set_ylabel(r'$f(v)$ ($10^{-3}$ s/m)')
    ax.legend(frameon=False, fontsize=8)
    save('TT-2-maxwell')


@fig('TT-3-wien')
def tt_wien():
    lam = np.linspace(0.1e-6, 30e-6, 2000)

    def B(T):
        return 2 * h * c ** 2 / lam ** 5 / (np.exp(h * c / (lam * kB * T)) - 1)
    f, ax = plt.subplots(figsize=(5.6, 3.2))
    for T, col in ((5772, ORANGE), (1000, RED), (288, BLUE)):
        y = B(T)
        ax.plot(lam * 1e6, y / y.max(), color=col, label=f'T = {T} K')
        lm = 2.897771955e-3 / T * 1e6
        ax.axvline(lm, color=col, ls=':', lw=1)
    ax.set_xscale('log')
    ax.set_xlabel(r'wavelength ($\mu$m)')
    ax.set_ylabel('spectral radiance (normalised)')
    ax.legend(frameon=False, fontsize=8)
    save('TT-3-wien')


# ===================================================================== Discovery of the neutron
@fig('NE-1-chadwick')
def ne_chadwick():
    ax = blank(6.4, 2.6)
    ax.add_patch(Rectangle((0, 0.6), 0.6, 0.8, fc='#f3e1c7', ec=INK))
    ax.text(0.3, 0.3, 'Po', ha='center')
    arrow(ax, (0.65, 1.0), (1.5, 1.0), c=INK)
    ax.text(1.05, 1.15, r'$\alpha$', ha='center')
    ax.add_patch(Rectangle((1.55, 0.6), 0.3, 0.8, fc='#c9d6e3', ec=INK))
    ax.text(1.7, 0.3, 'Be', ha='center')
    arrow(ax, (1.9, 1.0), (3.6, 1.0), c=RED, ls='--')
    ax.text(2.75, 1.15, 'neutral radiation', ha='center', color=RED, fontsize=9)
    ax.add_patch(Rectangle((3.65, 0.5), 0.35, 1.0, fc='#eaeaea', ec=INK))
    ax.text(3.82, 0.25, 'paraffin', ha='center', fontsize=9)
    arrow(ax, (4.05, 1.0), (5.4, 1.0), c=BLUE)
    ax.text(4.75, 1.15, 'protons ~5 MeV', ha='center', color=BLUE, fontsize=9)
    ax.add_patch(Rectangle((5.45, 0.6), 0.5, 0.8, fc='#dfeedd', ec=INK))
    ax.text(5.7, 0.3, 'counter', ha='center', fontsize=9)
    ax.set_xlim(-0.1, 6.1)
    ax.set_ylim(0, 1.7)
    save('NE-1-chadwick')


@fig('NE-2-recoil')
def ne_recoil():
    # head-on elastic collision: a projectile of mass m and speed u gives a nucleus of mass M
    # the speed 2 m u / (m + M). Ratio of hydrogen to nitrogen recoil speeds: (m + 14) / (m + 1).
    m = np.linspace(0.4, 3, 300)
    f, ax = plt.subplots(figsize=(5.4, 3.3))
    ax.plot(m, (m + 14) / (m + 1), color=BLUE, lw=2, label=r'$u_H/u_N=(m+14)/(m+1)$')
    lo, hi = 3.3 / (4.7 * 1.1) * 10, 3.3 / (4.7 * 0.9) * 10
    ax.axhspan(lo, hi, color=RED, alpha=0.15, label='measured 3.3e9 / 4.7e8 (N speed ±10%)')
    ax.axhline(3.3 / 4.7 * 10, color=RED, ls='--')
    ax.axvline(1.0, color=GREEN, ls=':', label='m = proton mass')
    ax.set_xlabel(r'projectile mass $m$ (units of proton mass)')
    ax.set_ylabel(r'$u_{H}/u_{N}$')
    ax.legend(frameon=False, fontsize=8)
    save('NE-2-recoil')


# ===================================================================== Symmetry
@fig('SY-1-noether')
def sy_noether():
    # pendulum-free example: projectile under gravity, energy constant (time-translation symmetry)
    g, m = 9.81, 1.0
    t = np.linspace(0, 2.0, 200)
    vx, vy0 = 3.0, 9.0
    y = vy0 * t - g * t ** 2 / 2
    vy = vy0 - g * t
    K = 0.5 * m * (vx ** 2 + vy ** 2)
    U = m * g * y
    f, ax = plt.subplots(figsize=(5.4, 3.2))
    ax.plot(t, K, color=RED, label='kinetic')
    ax.plot(t, U, color=BLUE, label='potential')
    ax.plot(t, K + U, color=INK, lw=2.4, label='total (conserved)')
    ax.set_xlabel('t (s)')
    ax.set_ylabel('energy (J)')
    ax.legend(frameon=False, fontsize=8)
    save('SY-1-noether')


@fig('SY-2-parity')
def sy_parity():
    ax = blank(5.2, 3.2)
    ax.plot([-2.2, 2.2], [0, 0], color=GREY, lw=0.8)
    ax.plot([0, 0], [-1.4, 1.4], color=GREY, lw=0.8)
    P = np.array([1.3, 0.8])
    for Q, col, lab in ((P, BLUE, r'$\mathbf{r}$'), (np.array([-P[0], P[1]]), GREEN, 'mirror'),
                        (-P, RED, r'$-\mathbf{r}$ (parity)')):
        arrow(ax, (0, 0), Q, c=col)
        ax.text(Q[0] * 1.08, Q[1] * 1.08 + 0.05, lab, color=col, fontsize=10, ha='center')
    ax.set_xlim(-2.4, 2.4)
    ax.set_ylim(-1.4, 1.4)
    save('SY-2-parity')


@fig('SY-3-u1')
def sy_u1():
    ax = blank(3.6, 3.4)
    th = np.linspace(0, 2 * np.pi, 300)
    ax.plot(np.cos(th), np.sin(th), color=INK)
    for a, col, lab in ((0.6, BLUE, r'$\theta$'), (0.6 + 1.4, RED, r'$\theta+\varphi$')):
        ax.plot([0, np.cos(a)], [0, np.sin(a)], color=col, lw=2)
        ax.text(1.15 * np.cos(a), 1.15 * np.sin(a), lab, color=col, ha='center', fontsize=12)
    ax.add_patch(Arc((0, 0), 0.8, 0.8, theta1=np.degrees(0.6), theta2=np.degrees(2.0), color=ORANGE))
    ax.text(0.05, 0.5, r'$\varphi$', color=ORANGE, fontsize=12)
    ax.text(0, -1.45, r'$U(1)$: $e^{i\theta}e^{i\varphi}=e^{i\varphi}e^{i\theta}$', ha='center', fontsize=11)
    ax.set_xlim(-1.4, 1.4)
    ax.set_ylim(-1.6, 1.4)
    save('SY-3-u1')


# ===================================================================== Background radiation
@fig('BR-1-doses')
def br_doses():
    cats = ['radon', 'food/water', 'ground', 'cosmic', 'medical', 'other artificial']
    data = {'World': [1.26, 0.29, 0.48, 0.39, 0.60, 0.0122],
            'USA': [2.28, 0.28, 0.21, 0.33, 3.00, 0.138],
            'Japan': [0.40, 0.40, 0.40, 0.30, 2.30, 0.031]}
    cols = [BLUE, GREEN, '#8c6d31', '#6f42c1', RED, GREY]
    f, ax = plt.subplots(figsize=(5.8, 3.0))
    for i2, (k, v) in enumerate(data.items()):
        left = 0
        for c2, val, col in zip(cats, v, cols):
            ax.barh(i2, val, left=left, color=col, label=c2 if i2 == 0 else None)
            left += val
        ax.text(left + 0.05, i2, f'{left:.2f}', va='center', fontsize=9)
    ax.set_yticks(range(3))
    ax.set_yticklabels(list(data))
    ax.set_xlabel('effective dose (mSv per year)')
    ax.legend(frameon=False, fontsize=7, ncol=3, loc='upper center', bbox_to_anchor=(0.5, -0.25))
    save('BR-1-doses')


@fig('BR-2-decay')
def br_decay():
    t = np.linspace(0, 4.5, 300)  # Gyr since formation of the Earth
    f, ax = plt.subplots(figsize=(5.4, 3.2))
    for half, col, lab in ((4.468, BLUE, 'U-238 (4.47 Gyr)'), (1.25, RED, 'K-40 (1.25 Gyr)'),
                           (14.0, GREEN, 'Th-232 (14 Gyr)')):
        ax.plot(t, 2 ** (-t / half), color=col, lw=2, label=lab)
    ax.set_xlabel('time since the Earth formed (Gyr)')
    ax.set_ylabel('fraction remaining')
    ax.set_ylim(0, 1.05)
    ax.axvline(4.5, color=GREY, ls=':')
    ax.legend(frameon=False, fontsize=8)
    save('BR-2-decay')


@fig('BR-3-altitude')
def br_altitude():
    # cosmic-ray dose roughly doubles every ~1.5 km near the ground (illustrative exponential)
    h2 = np.linspace(0, 12, 200)
    d0 = 0.33
    dose = d0 * 2 ** (h2 / 1.65)
    f, ax = plt.subplots(figsize=(5.0, 3.0))
    ax.semilogy(h2, dose, color=BLUE, lw=2)
    for hh, name in ((0, 'sea level'), (1.65, 'Denver'), (11, 'cruising altitude')):
        ax.plot([hh], [d0 * 2 ** (hh / 1.65)], 'o', color=RED)
        ax.text(hh + 0.2, d0 * 2 ** (hh / 1.65) * 0.7, name, fontsize=8)
    ax.set_xlabel('altitude (km)')
    ax.set_ylabel('cosmic dose rate (mSv/yr, schematic)')
    save('BR-3-altitude')


# ===================================================================== Causality
@fig('CA-1-lightcone')
def ca_lightcone():
    f, ax = plt.subplots(figsize=(4.6, 4.0))
    x = np.linspace(-2, 2, 10)
    ax.fill_between(x, np.abs(x), 2.2, color=BLUE, alpha=0.12)
    ax.fill_between(x, -2.2, -np.abs(x), color=RED, alpha=0.12)
    ax.plot(x, x, color=INK, lw=1)
    ax.plot(x, -x, color=INK, lw=1)
    ax.plot([0], [0], 'ko')
    ax.text(0, 1.6, 'future\n(can be affected)', ha='center', fontsize=9, color=BLUE)
    ax.text(0, -1.8, 'past\n(can be a cause)', ha='center', fontsize=9, color=RED)
    ax.text(1.55, 0.05, 'elsewhere\n(spacelike)', ha='center', fontsize=9)
    ax.set_xlabel('x')
    ax.set_ylabel(r'$ct$')
    ax.set_xlim(-2, 2)
    ax.set_ylim(-2.2, 2.2)
    ax.set_aspect('equal')
    save('CA-1-lightcone')


@fig('CA-2-boost')
def ca_boost():
    f, axs = plt.subplots(1, 2, figsize=(7.4, 3.6))
    beta = 0.75
    g = 1 / np.sqrt(1 - beta ** 2)
    for ax, (w, x), title in ((axs[0], (1.6, 0.8), 'timelike: order kept'), (axs[1], (1.0, 2.0), 'spacelike: order can flip')):
        wp, xp = g * (w - beta * x), g * (x - beta * w)
        L = 3.0
        xx = np.linspace(-L, L, 10)
        ax.plot(xx, xx, color=GREY, lw=0.8)
        ax.plot(xx, -xx, color=GREY, lw=0.8)
        ax.plot([0], [0], 'ko')
        ax.plot([x], [w], 'o', color=BLUE, ms=7, label='event B, frame S')
        ax.plot([xp], [wp], 's', color=RED, ms=7, label=f"event B, frame S' (beta={beta})")
        ax.axhline(0, color=INK, lw=0.6)
        ax.set_xlim(-L, L)
        ax.set_ylim(-L, L)
        ax.set_aspect('equal')
        ax.set_title(title, fontsize=10)
        ax.set_xlabel('x')
        ax.set_ylabel(r'$ct$')
    axs[0].legend(frameon=False, fontsize=7, loc='lower left')
    plt.tight_layout()
    save('CA-2-boost')


# ===================================================================== Atmospheric physics
@fig('AT-1-spectra')
def at_spectra():
    lam = np.logspace(-7, -4.3, 2000)

    def B(T):
        return 2 * h * c ** 2 / lam ** 5 / (np.exp(h * c / (lam * kB * T)) - 1)
    sun = B(5772) * (6.957e8 / 1.496e11) ** 2   # radiance diluted to Earth's distance
    earth = B(288)
    f, ax = plt.subplots(figsize=(5.8, 3.2))
    ax.plot(lam * 1e6, lam * sun / (lam * sun).max(), color=ORANGE, lw=2, label='sunlight (5772 K)')
    ax.plot(lam * 1e6, lam * earth / (lam * earth).max(), color=BLUE, lw=2, label='Earth (288 K)')
    ax.axvspan(0.4, 0.7, color=GREEN, alpha=0.12)
    ax.text(0.53, 1.04, 'visible', ha='center', fontsize=8, color=GREEN)
    ax.set_xscale('log')
    ax.set_xlabel(r'wavelength ($\mu$m)')
    ax.set_ylabel(r'$\lambda B_\lambda$ (each normalised)')
    ax.set_ylim(0, 1.12)
    ax.legend(frameon=False, fontsize=8)
    save('AT-1-spectra')


@fig('AT-2-tide')
def at_tide():
    t = np.linspace(0, 48, 500)
    # semidiurnal (12 h) dominates surface pressure tide in the tropics; maxima near 10 and 22 local time
    S2 = 1.2 * np.cos(2 * np.pi * (t - 10) / 12)
    S1 = 0.6 * np.cos(2 * np.pi * (t - 5) / 24)
    f, ax = plt.subplots(figsize=(5.8, 3.0))
    ax.plot(t, S2, color=BLUE, ls='--', label='12-hour component')
    ax.plot(t, S1, color=GREEN, ls=':', label='24-hour component')
    ax.plot(t, S1 + S2, color=INK, lw=2, label='sum (schematic, hPa)')
    ax.set_xticks(range(0, 49, 6))
    ax.set_xlabel('local solar time (h)')
    ax.set_ylabel('pressure anomaly (hPa)')
    ax.legend(frameon=False, fontsize=8, ncol=3, loc='upper center', bbox_to_anchor=(0.5, -0.25))
    save('AT-2-tide')


# ===================================================================== Physical property
@fig('PP-1-mixture')
def pp_mixture():
    r1, r2 = 0.79, 1.00   # ethanol-like and water (ideal mixing, no volume change)
    phi = np.linspace(0, 1, 100)
    f, axs = plt.subplots(1, 2, figsize=(7.0, 2.9))
    axs[0].plot(phi, r1 * (1 - phi) + r2 * phi, color=BLUE, lw=2)
    axs[0].set_xlabel('volume fraction of liquid 2')
    axs[0].set_ylabel(r'density (g/cm$^3$)')
    axs[0].set_title('intensive: average', fontsize=10)
    V = np.linspace(0, 2, 100)
    axs[1].plot(V, r1 * V, color=RED, lw=2, label='mass of liquid 1')
    axs[1].plot(V, r2 * V, color=GREEN, lw=2, label='mass of liquid 2')
    axs[1].set_xlabel('volume (litre)')
    axs[1].set_ylabel('mass (kg)')
    axs[1].set_title('extensive: proportional to size', fontsize=10)
    axs[1].legend(frameon=False, fontsize=8)
    plt.tight_layout()
    save('PP-1-mixture')


# ===================================================================== Gauge theory intro
@fig('GA-1-potential')
def ga_potential():
    x = np.linspace(-2, 2, 300)
    V = 1.0 / (1 + x ** 2)
    f, axs = plt.subplots(1, 2, figsize=(7.0, 2.9))
    axs[0].plot(x, V, color=BLUE, lw=2, label='V(x)')
    axs[0].plot(x, V + 0.6, color=RED, lw=2, ls='--', label='V(x) + C')
    axs[0].set_xlabel('x')
    axs[0].set_ylabel('potential')
    axs[0].legend(frameon=False, fontsize=8)
    E = 2 * x / (1 + x ** 2) ** 2
    axs[1].plot(x, E, color=INK, lw=2.5, label='E = -dV/dx (both)')
    axs[1].plot(x, E, color=RED, lw=1, ls='--')
    axs[1].set_xlabel('x')
    axs[1].set_ylabel('field')
    axs[1].legend(frameon=False, fontsize=8)
    plt.tight_layout()
    save('GA-1-potential')


@fig('GA-2-ab')
def ga_ab():
    ax = blank(5.6, 3.2)
    ax.plot([0], [0], 'o', color=INK)
    ax.text(-0.15, -0.35, 'source', fontsize=9)
    ax.plot([1.5, 1.5], [-1.5, -0.45], color=INK, lw=3)
    ax.plot([1.5, 1.5], [-0.25, 0.25], color=INK, lw=3)
    ax.plot([1.5, 1.5], [0.45, 1.5], color=INK, lw=3)
    ax.add_patch(Circle((2.3, 0), 0.22, fc=BLUE, ec=INK))
    ax.text(2.3, -0.5, 'solenoid\nB inside only', ha='center', fontsize=8, color=BLUE)
    tt = np.linspace(0, 1, 50)
    for sgn, col in ((1, RED), (-1, GREEN)):
        xs = 1.5 + 2.2 * tt
        ys = sgn * (0.35 + 0.25 * np.sin(np.pi * tt))
        ax.plot(np.r_[0, xs, 4.3], np.r_[0, ys, 0], color=col, lw=1.6)
    ax.plot([4.3, 4.3], [-1.4, 1.4], color=INK, lw=2)
    ax.text(4.4, 0.9, 'screen:\nfringes shift', fontsize=8)
    ax.set_xlim(-0.4, 5.4)
    ax.set_ylim(-1.6, 1.6)
    save('GA-2-ab')


# ===================================================================== Glass
@fig('GL-1-float')
def gl_float():
    ax = blank(7.0, 2.4)
    ax.add_patch(Rectangle((0, 0.3), 1.6, 1.1, fc='#f3c9a8', ec=INK))
    ax.text(0.8, 0.85, 'furnace\n~1500 C', ha='center', fontsize=8)
    ax.add_patch(Rectangle((1.6, 0.3), 2.6, 0.35, fc='#c0c0c0', ec=INK))
    ax.text(2.9, 0.42, 'molten tin bath (N2 + H2 above)', ha='center', fontsize=7)
    ax.add_patch(Rectangle((1.6, 0.65), 2.6, 0.08, fc='#7fb3d5', ec=INK))
    ax.text(1.75, 0.9, '1100 C', fontsize=7)
    ax.text(3.75, 0.9, '600 C', fontsize=7)
    ax.add_patch(Rectangle((4.2, 0.3), 1.8, 0.9, fc='#f7e3b5', ec=INK))
    ax.text(5.1, 0.75, 'annealing lehr', ha='center', fontsize=8)
    ax.add_patch(Rectangle((6.0, 0.5), 0.8, 0.12, fc='#7fb3d5', ec=INK))
    ax.text(6.4, 0.25, 'cutting', ha='center', fontsize=8)
    arrow(ax, (4.25, 1.35), (5.95, 1.35), c=INK)
    ax.text(5.1, 1.45, 'ribbon moves', ha='center', fontsize=8)
    ax.set_xlim(-0.1, 7.0)
    ax.set_ylim(0, 1.8)
    save('GL-1-float')


@fig('GL-2-viscosity')
def gl_viscosity():
    A, B, T0 = -2.585, 4215.0, 263.0
    T = np.linspace(450, 1450, 400)
    lg = A + B / (T - T0)
    f, ax = plt.subplots(figsize=(5.6, 3.4))
    ax.plot(T, lg, color=BLUE, lw=2)
    for val, name in ((4, 'working point'), (7.6, 'softening point'), (13, 'annealing point'), (14.5, 'strain point')):
        Tp = T0 + B / (val - A)
        ax.plot([Tp], [val], 'o', color=RED)
        ax.text(Tp + 15, val + 0.3, f'{name}: {Tp:.0f} C', fontsize=8)
    ax.set_xlabel('temperature (C)')
    ax.set_ylabel(r'$\log_{10}\eta$ (poise)')
    save('GL-2-viscosity')


@fig('GL-3-expansion')
def gl_expansion():
    names = ['fused quartz', 'LAS glass-ceramic', 'borosilicate', 'soda-lime']
    vals = [0.55, 0.0, 3.3, 9.0]
    f, ax = plt.subplots(figsize=(5.4, 2.6))
    ax.barh(range(4), vals, color=[BLUE, GREEN, ORANGE, RED])
    for i2, v in enumerate(vals):
        ax.text(v + 0.15, i2, f'{v:g}', va='center', fontsize=9)
    ax.set_yticks(range(4))
    ax.set_yticklabels(names)
    ax.set_xlabel(r'thermal expansion ($10^{-6}$/K)')
    save('GL-3-expansion')


@fig('GL-4-glassceramic')
def gl_glassceramic():
    x = np.linspace(0, 1, 200)   # crystalline fraction
    a_glass, a_cryst = 4.0, -6.0  # 1e-6/K, illustrative rule of mixtures
    a = (1 - x) * a_glass + x * a_cryst
    f, ax = plt.subplots(figsize=(5.2, 3.0))
    ax.plot(x * 100, a, color=BLUE, lw=2)
    ax.axhline(0, color=GREY, ls=':')
    x0 = a_glass / (a_glass - a_cryst)
    ax.plot([x0 * 100], [0], 'o', color=RED)
    ax.text(x0 * 100 + 2, 0.5, f'zero expansion at {x0*100:.0f}% crystal', fontsize=8, color=RED)
    ax.set_xlabel('crystalline fraction (%)')
    ax.set_ylabel(r'expansion ($10^{-6}$/K, schematic)')
    save('GL-4-glassceramic')


@fig('GL-5-tempered')
def gl_tempered():
    z = np.linspace(-1, 1, 200)   # position across thickness
    sig = 50 - 150 * z ** 2   # tension positive: core in tension, surfaces in compression; integral = 0
    f, ax = plt.subplots(figsize=(5.0, 3.0))
    ax.plot(z, sig, color=BLUE, lw=2)
    ax.axhline(0, color=GREY, lw=0.8)
    ax.fill_between(z, sig, 0, where=sig < 0, color=BLUE, alpha=0.15)
    ax.fill_between(z, sig, 0, where=sig > 0, color=RED, alpha=0.15)
    ax.text(0, 15, 'tension (core)', ha='center', color=RED, fontsize=9)
    ax.text(-0.98, -60, 'compression\n(surface)', color=BLUE, fontsize=9)
    ax.text(0.62, -60, 'compression\n(surface)', color=BLUE, fontsize=9)
    ax.set_xlabel('position across the thickness (surface = -1, +1)')
    ax.set_ylabel('residual stress (MPa, schematic)')
    save('GL-5-tempered')


@fig('GL-6-roman')
def gl_roman():
    f, ax = plt.subplots(figsize=(6.2, 2.2))
    events = [(-50, 'glassblowing\ninvented'), (-27, 'Augustus'), (70, 'colourless\nglass dominant'),
              (100, 'peak\nproduction'), (330, 'Constantinople'), (350, 'gold glass\nroundels')]
    ax.axhline(0, color=INK)
    for i2, (yr, lab) in enumerate(events):
        ax.plot([yr], [0], 'o', color=BLUE)
        ax.text(yr, 0.15 if i2 % 2 == 0 else -0.5, lab, ha='center', fontsize=8)
    ax.set_ylim(-0.7, 0.6)
    ax.set_yticks([])
    ax.spines['left'].set_visible(False)
    ax.set_xlabel('year (negative = BC)')
    save('GL-6-roman')


@fig('LU-1-timeline')
def lu_timeline():
    f, ax = plt.subplots(figsize=(6.2, 2.0))
    events = [(2015, 'spin-off\nfrom JDSU'), (2018, 'Oclaro'), (2022, 'NeoPhotonics'), (2023, 'Cloud Light'),
              (2026, 'S&P 500,\nNasdaq-100')]
    ax.axhline(0, color=INK)
    for i2, (yr, lab) in enumerate(events):
        ax.plot([yr], [0], 'o', color=BLUE)
        ax.text(yr, 0.15 if i2 % 2 == 0 else -0.55, lab, ha='center', fontsize=8)
    ax.set_ylim(-0.7, 0.6)
    ax.set_xlim(2014, 2027)
    ax.set_yticks([])
    ax.spines['left'].set_visible(False)
    save('LU-1-timeline')


@fig('HG-1-timeline')
def hg_timeline():
    ev = [(-2500, 'first beads'), (-2050, 'Eridu cobalt glass'), (-1500, 'core-formed vessels'),
          (-1320, 'Uluburun ingots'), (-650, 'Ashurbanipal manual'), (-50, 'glassblowing'),
          (100, 'clear glass (MnO2)'), (1000, 'potash glass N. Europe'), (1291, 'Murano'),
          (1674, 'lead crystal'), (1688, 'cast plate'), (1851, 'Crystal Palace'), (1903, 'Owens bottle machine'),
          (1959, 'float glass')]
    f, ax = plt.subplots(figsize=(7.6, 3.2))
    ax.axhline(0, color=INK)
    for i2, (yr, lab) in enumerate(ev):
        y = (0.25 + 0.22 * (i2 % 3)) * (1 if i2 % 2 == 0 else -1)
        ax.plot([yr], [0], 'o', color=BLUE, ms=4)
        ax.plot([yr, yr], [0, y], color=GREY, lw=0.6)
        ax.text(yr, y + (0.03 if y > 0 else -0.09), lab, ha='center', fontsize=7)
    ax.set_ylim(-0.9, 0.9)
    ax.set_yticks([])
    ax.spines['left'].set_visible(False)
    ax.set_xlabel('year (negative = BCE)')
    save('HG-1-timeline')


@fig('HG-2-crown')
def hg_crown():
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.0), gridspec_kw={'width_ratios': [1, 1.4]})
    ax = axs[0]
    ax.set_aspect('equal')
    ax.axis('off')
    ax.add_patch(Circle((0, 0), 0.75, fc='#d8ecf3', ec=INK))
    ax.add_patch(Circle((0, 0), 0.07, fc='#7fb3d5', ec=INK))
    for k in range(-2, 3):
        ax.add_patch(Rectangle((-0.6 + 0.25 * (k + 2) - 0.1, 0.2), 0.2, 0.25, fc='none', ec=RED, lw=0.8))
    ax.annotate('', (-0.75, -0.9), (0.75, -0.9), arrowprops=dict(arrowstyle='<->'))
    ax.text(0, -1.05, '1.5 m', ha='center', fontsize=9)
    ax.text(0.1, -0.15, 'bullseye', fontsize=8)
    ax.set_xlim(-0.9, 0.9)
    ax.set_ylim(-1.15, 0.9)
    r = np.linspace(0, 75, 300)
    t = 0.82 + 4.0 * np.exp(-(r / 4) ** 2)   # mm, schematic: thick centre, thin rim
    ax = axs[1]
    ax.plot(r, t, color=BLUE, lw=2)
    ax.axhline(0.9, color=RED, ls='--')
    ax.text(40, 1.05, 'mean 0.9 mm', color=RED, fontsize=8)
    ax.set_xlabel('distance from centre (cm)')
    ax.set_ylabel('thickness (mm, schematic)')
    save('HG-2-crown')


@fig('GW-1-shapes')
def gw_shapes():
    # schematic profiles (right half mirrored): (x, y) points of the outer outline, in cm
    shapes = {
        'tumbler': [(3.2, 0), (3.6, 9)],
        'highball': [(3.0, 0), (3.2, 15)],
        'shot': [(2.0, 0), (2.4, 6)],
        'pint': [(3.0, 0), (4.3, 15)],
        'flute': [(3.2, 0), (0.3, 0.4), (0.3, 9), (2.0, 11), (2.4, 15), (2.5, 22)],
        'coupe': [(3.5, 0), (0.3, 0.4), (0.3, 10), (5.5, 11.5), (6.0, 14)],
        'snifter': [(3.5, 0), (0.4, 0.4), (0.4, 4), (4.5, 7), (5.0, 10), (4.2, 13), (3.2, 14)],
        'wine': [(3.6, 0), (0.3, 0.4), (0.3, 9), (3.8, 12), (4.0, 17), (3.3, 21)],
    }
    f, ax = plt.subplots(figsize=(8.4, 2.9))
    x0 = 0
    for name, pts in shapes.items():
        xs = [p[0] for p in pts]
        ys = [p[1] for p in pts]
        if len(pts) == 2:
            xs = [pts[0][0], pts[1][0]]
            ax.plot([x0 - pts[0][0], x0 + pts[0][0]], [0, 0], color=INK)
        else:
            ax.plot([x0 - pts[0][0], x0 + pts[0][0]], [0, 0], color=INK)
            xs, ys = xs[1:], ys[1:]
        ax.plot([x0 + x for x in xs], ys, color=BLUE, lw=1.8)
        ax.plot([x0 - x for x in xs], ys, color=BLUE, lw=1.8)
        if len(pts) == 2:
            ax.plot([x0 + pts[0][0], x0 + pts[1][0]], [0, pts[1][1]], color=BLUE, lw=1.8)
            ax.plot([x0 - pts[0][0], x0 - pts[1][0]], [0, pts[1][1]], color=BLUE, lw=1.8)
        ax.text(x0, -2.5, name, ha='center', fontsize=8)
        x0 += 13
    ax.set_aspect('equal')
    ax.axis('off')
    save('GW-1-shapes')


@fig('GW-2-surface')
def gw_surface():
    f, ax = plt.subplots(figsize=(5.0, 3.0))
    r = np.linspace(1.5, 6.5, 200)
    ax.plot(r, np.pi * r ** 2, color=BLUE, lw=2)
    for rr, name in ((2.5, 'flute'), (5.5, 'coupe')):
        ax.plot([rr], [np.pi * rr ** 2], 'o', color=RED)
        ax.text(rr + 0.15, np.pi * rr ** 2 - 8, f'{name}: {np.pi*rr**2:.0f} cm$^2$', fontsize=9)
    ax.set_xlabel('radius of the liquid surface (cm)')
    ax.set_ylabel(r'surface area (cm$^2$)')
    save('GW-2-surface')


@fig('BA-1-multiplets')
def ba_multiplets():
    f, axs = plt.subplots(1, 2, figsize=(7.6, 3.6))
    # octet J=1/2: (I3, S, label)
    octet = [(-0.5, 0, 'n'), (0.5, 0, 'p'), (-1, -1, r'$\Sigma^-$'), (0, -1, r'$\Sigma^0$'), (1, -1, r'$\Sigma^+$'),
             (-0.5, -2, r'$\Xi^-$'), (0.5, -2, r'$\Xi^0$')]
    ax = axs[0]
    hexagon = [(-0.5, 0), (0.5, 0), (1, -1), (0.5, -2), (-0.5, -2), (-1, -1), (-0.5, 0)]
    ax.plot(*zip(*hexagon), color=GREY, lw=0.8)
    for x, y, lab in octet:
        ax.plot(x, y, 'o', color=BLUE, ms=9)
        ax.text(x, y + 0.22, lab, ha='center', fontsize=11)
    ax.plot(0.12, -1, 'o', color=RED, ms=7)
    ax.text(0.2, -1.3, r'$\Lambda$', color=RED, fontsize=11)
    ax.set_title(r'octet, $J^P=1/2^+$', fontsize=10)
    dec = [(-1.5, 0, r'$\Delta^-$'), (-0.5, 0, r'$\Delta^0$'), (0.5, 0, r'$\Delta^+$'), (1.5, 0, r'$\Delta^{++}$'),
           (-1, -1, r'$\Sigma^{*-}$'), (0, -1, r'$\Sigma^{*0}$'), (1, -1, r'$\Sigma^{*+}$'),
           (-0.5, -2, r'$\Xi^{*-}$'), (0.5, -2, r'$\Xi^{*0}$'), (0, -3, r'$\Omega^-$')]
    ax = axs[1]
    ax.plot([-1.5, 1.5, 0, -1.5], [0, 0, -3, 0], color=GREY, lw=0.8)
    for x, y, lab in dec:
        ax.plot(x, y, 'o', color=RED if lab == r'$\Omega^-$' else BLUE, ms=9)
        ax.text(x, y + 0.22, lab, ha='center', fontsize=11)
    ax.set_title(r'decuplet, $J^P=3/2^+$', fontsize=10)
    for ax in axs:
        ax.set_xlabel(r'isospin projection $I_3$')
        ax.set_ylabel('strangeness S')
        ax.set_xlim(-2, 2)
        ax.set_ylim(-3.5, 0.6)
        ax.set_yticks([0, -1, -2, -3])
    plt.tight_layout()
    save('BA-1-multiplets')


@fig('BA-2-spacing')
def ba_spacing():
    S = [0, -1, -2, -3]
    m = [1232, (1382.80 + 1383.7 + 1387.2) / 3, (1531.80 + 1535.0) / 2, 1672.45]
    f, ax = plt.subplots(figsize=(5.0, 3.2))
    ax.plot(S[:3], m[:3], 'o', color=BLUE, ms=8, label='measured (input)')
    step = ((m[1] - m[0]) + (m[2] - m[1])) / 2
    ax.plot([0, -3], [m[0], m[0] + 3 * step], ls='--', color=GREY)
    ax.plot([-3], [m[2] + step], 's', color=GREEN, ms=8, label=f'predicted: {m[2]+step:.0f} MeV')
    ax.errorbar([-3], [m[3]], yerr=[0.29], fmt='o', color=RED, capsize=4, label='measured 1672.45 MeV')
    ax.set_xlabel('strangeness S')
    ax.set_ylabel(r'mass (MeV/$c^2$)')
    ax.invert_xaxis()
    ax.legend(frameon=False, fontsize=8)
    for x, y, lab in zip(S, m, [r'$\Delta$', r'$\Sigma^*$', r'$\Xi^*$', r'$\Omega^-$']):
        ax.text(x + 0.15, y + 10, lab, fontsize=10)
    save('BA-2-spacing')


@fig('BA-3-masses')
def ba_masses():
    import importlib.util
    spec = importlib.util.spec_from_file_location('bd', os.path.join(os.path.dirname(OUT), '..', 'tools', 'baryons_data.py'))
    bd = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(bd)
    import re as _re
    f, ax = plt.subplots(figsize=(6.4, 3.4))
    for rows, col, lab, dx in ((bd.HALF, BLUE, r'$J=1/2$', -0.12), (bd.THREEHALF, RED, r'$J=3/2$', 0.12)):
        xs, ys = [], []
        for r in rows:
            mm = _re.match(r'[0-9.]+', r[3].replace(' ', ''))
            if not mm:
                continue
            nheavy = r[2].count('c') + r[2].count('b') * 1
            nb = r[2].count('b')
            nc = r[2].count('c')
            x = nc + 3 * nb
            xs.append(x + dx)
            ys.append(float(mm.group()))
        ax.plot(xs, ys, 'o', color=col, ms=5, label=lab)
    ax.set_xticks([0, 1, 2, 3])
    ax.set_xticklabels(['u, d, s only', 'one c', 'two c', 'one b'])
    ax.set_ylabel(r'mass (MeV/$c^2$)')
    ax.legend(frameon=False, fontsize=8)
    save('BA-3-masses')


@fig('ME-1-nonets')
def me_nonets():
    f, axs = plt.subplots(1, 2, figsize=(7.6, 3.6))
    ps = [(-0.5, 1, r'$K^0$'), (0.5, 1, r'$K^+$'), (-1, 0, r'$\pi^-$'), (1, 0, r'$\pi^+$'),
          (-0.5, -1, r'$K^-$'), (0.5, -1, r'$\bar K^0$')]
    vc = [(-0.5, 1, r'$K^{*0}$'), (0.5, 1, r'$K^{*+}$'), (-1, 0, r'$\rho^-$'), (1, 0, r'$\rho^+$'),
          (-0.5, -1, r'$K^{*-}$'), (0.5, -1, r'$\bar K^{*0}$')]
    for ax, pts, centre, title in ((axs[0], ps, [r'$\pi^0$', r'$\eta$', r"$\eta'$"], r'pseudoscalar, $J^P=0^-$'),
                                   (axs[1], vc, [r'$\rho^0$', r'$\omega$', r'$\phi$'], r'vector, $J^P=1^-$')):
        hexagon = [(-0.5, 1), (0.5, 1), (1, 0), (0.5, -1), (-0.5, -1), (-1, 0), (-0.5, 1)]
        ax.plot(*zip(*hexagon), color=GREY, lw=0.8)
        for x, y, lab in pts:
            ax.plot(x, y, 'o', color=BLUE, ms=9)
            ax.text(x, y + 0.2, lab, ha='center', fontsize=11)
        for k, lab in enumerate(centre):
            ax.plot(-0.18 + 0.18 * k, 0, 'o', color=RED, ms=7)
        ax.text(0, 0.22, ', '.join(centre), ha='center', fontsize=10, color=RED)
        ax.set_title(title, fontsize=10)
        ax.set_xlabel(r'$I_3$')
        ax.set_ylabel('strangeness S')
        ax.set_xlim(-1.6, 1.6)
        ax.set_ylim(-1.5, 1.6)
        ax.set_yticks([-1, 0, 1])
    plt.tight_layout()
    save('ME-1-nonets')


@fig('ME-2-decaylength')
def me_decaylength():
    p = np.logspace(-1, 2.5, 300)  # GeV/c
    f, ax = plt.subplots(figsize=(5.6, 3.4))
    for name, m, tau, col in (('$\\pi^\\pm$', 0.13957, 2.6033e-8, BLUE), ('$K^\\pm$', 0.493677, 1.2380e-8, GREEN),
                              ('$K^0_S$', 0.497614, 8.954e-11, RED), ('$K^0_L$', 0.497614, 5.116e-8, ORANGE),
                              ('$B^\\pm$', 5.27926, 1.638e-12, '#6f42c1')):
        L = p / m * c * tau
        ax.loglog(p, L, color=col, lw=2, label=name)
    ax.set_xlabel('momentum p (GeV/c)')
    ax.set_ylabel(r'mean decay length $\beta\gamma c\tau$ (m)')
    ax.legend(frameon=False, fontsize=8, ncol=2)
    save('ME-2-decaylength')


@fig('ME-3-quarkonium')
def me_quarkonium():
    f, axs = plt.subplots(1, 2, figsize=(6.0, 3.2))
    for ax, (m0, m1, n0, n1) in zip(axs, ((2983.6, 3096.916, r'$\eta_c(1S)$', r'$J/\psi$'),
                                          (9398.0, 9460.30, r'$\eta_b(1S)$', r'$\Upsilon(1S)$'))):
        ax.plot([0, 1], [m0, m0], color=BLUE, lw=3)
        ax.plot([0, 1], [m1, m1], color=RED, lw=3)
        ax.text(1.05, m0, n0 + r'  $0^{-+}$', va='center', fontsize=9, color=BLUE)
        ax.text(1.05, m1, n1 + r'  $1^{--}$', va='center', fontsize=9, color=RED)
        ax.annotate('', (0.5, m1), (0.5, m0), arrowprops=dict(arrowstyle='<->', color=INK))
        ax.text(0.55, (m0 + m1) / 2, f'{m1-m0:.0f} MeV', fontsize=9)
        ax.set_xlim(-0.1, 2.2)
        ax.set_ylim(m0 - 0.4 * (m1 - m0), m1 + 0.4 * (m1 - m0))
        ax.set_xticks([])
        ax.set_ylabel(r'mass (MeV/$c^2$)')
    plt.tight_layout()
    save('ME-3-quarkonium')


@fig('OP-1-domains')
def op_domains():
    f, ax = plt.subplots(figsize=(5.6, 4.0))
    ax.add_patch(Rectangle((0, 0), 1, 1, fc='#e8f0fb', ec=INK))
    ax.add_patch(Rectangle((1, 0), 1, 1, fc='#fbe8e8', ec=INK))
    ax.add_patch(Rectangle((0, 1), 1, 1, fc='#e8f7ea', ec=INK))
    ax.add_patch(Rectangle((1, 1), 1, 1, fc='#fff1dc', ec=INK))
    ax.text(0.5, 0.5, 'classical\nmechanics', ha='center', va='center', fontsize=11)
    ax.text(1.5, 0.5, 'relativistic\nmechanics', ha='center', va='center', fontsize=11)
    ax.text(0.5, 1.5, 'quantum\nmechanics', ha='center', va='center', fontsize=11)
    ax.text(1.5, 1.5, 'quantum field\ntheory', ha='center', va='center', fontsize=11)
    ax.set_xticks([0.5, 1.5])
    ax.set_xticklabels([r'$v \ll c$', r'$v \sim c$'])
    ax.set_yticks([0.5, 1.5])
    ax.set_yticklabels([r'$S \gg \hbar$', r'$S \sim \hbar$'])
    ax.set_xlabel('speed compared with light')
    ax.set_ylabel(r'action compared with $\hbar$')
    ax.set_xlim(0, 2)
    ax.set_ylim(0, 2)
    ax.set_aspect('equal')
    save('OP-1-domains')


@fig('OP-2-scales')
def op_scales():
    items = [(-35, 'Planck length'), (-18, 'quarks probed at LHC'), (-15, 'proton'), (-10, 'atom'),
             (-7, 'virus'), (-5, 'cell'), (0, 'human'), (7, 'Earth'), (11, 'Sun - Earth'),
             (16, 'light year'), (21, 'galaxy'), (26, 'observable universe')]
    f, ax = plt.subplots(figsize=(7.4, 2.4))
    ax.axhline(0, color=INK)
    for i2, (e, lab) in enumerate(items):
        ax.plot([e], [0], 'o', color=BLUE)
        y = 0.3 if i2 % 2 == 0 else -0.45
        ax.text(e, y, lab, ha='center', fontsize=7.5)
    ax.set_xlabel(r'$\log_{10}$(size / metre)')
    ax.set_yticks([])
    ax.set_ylim(-0.8, 0.7)
    ax.spines['left'].set_visible(False)
    save('OP-2-scales')

# ===================================================================== Glossary of physics
@fig('GP-1-spectrum')
def gp_spectrum():
    bands = [(-14, -11, 'gamma', '#6e40c9'), (-11, -8, 'X-ray', '#8250df'), (-8, -6.4, 'UV', '#a475f9'),
             (-6.4, -6.1, '', None), (-6.1, -3, 'infrared', '#d1242f'), (-3, -1, 'microwave', '#e16f24'),
             (-1, 3, 'radio', '#bf8700')]
    f, ax = plt.subplots(figsize=(7.6, 2.3))
    for a, b, lab, col in bands:
        if col:
            ax.add_patch(Rectangle((a, 0), b - a, 1, fc=col, ec='white', alpha=0.85))
            ax.text((a + b) / 2, 0.5, lab, ha='center', va='center', color='white', fontsize=9)
    vis = np.linspace(-6.4, -6.1, 40)
    cmap = plt.get_cmap('nipy_spectral')
    for i2 in range(39):
        ax.add_patch(Rectangle((vis[i2], 0), vis[i2 + 1] - vis[i2], 1, fc=cmap(0.15 + 0.7 * i2 / 39), ec='none'))
    ax.annotate('visible\n380-750 nm', xy=(-6.25, 1.0), xytext=(-6.25, 1.55), ha='center', fontsize=8.5,
                arrowprops=dict(arrowstyle='->', color=INK))
    ax.set_xlim(-14, 3)
    ax.set_ylim(-0.1, 2.1)
    ax.set_yticks([])
    ax.spines['left'].set_visible(False)
    ax.set_xlabel(r'$\log_{10}(\lambda$ / m$)$')
    sec = ax.secondary_xaxis('top', functions=(lambda x: np.log10(c) - x, lambda y: np.log10(c) - y))
    sec.set_xlabel(r'$\log_{10}(f$ / Hz$)$')
    save('GP-1-spectrum')


@fig('GP-2-stressstrain')
def gp_stressstrain():
    E = 200e3   # MPa
    eps = np.linspace(0, 0.25, 600)
    sy, su = 250.0, 420.0
    ey = sy / E
    sig = np.where(eps < ey, E * eps,
                   np.where(eps < 0.02, sy,
                            np.where(eps < 0.15, sy + (su - sy) * np.sin(np.pi / 2 * (eps - 0.02) / 0.13),
                                     su - 900 * (eps - 0.15) ** 2)))
    sig = np.where(eps <= 0.22, sig, np.nan)
    f, ax = plt.subplots(figsize=(5.6, 3.6))
    ax.plot(eps * 100, sig, color=BLUE, lw=2)
    ax.plot([22], [su - 900 * 0.07 ** 2], 'x', color=RED, ms=10, mew=2)
    ax.annotate('elastic: slope = E', xy=(0.06, 120), xytext=(3, 60), fontsize=9,
                arrowprops=dict(arrowstyle='->', color=INK))
    ax.annotate('yield point', xy=(0.5, sy), xytext=(3, 180), fontsize=9, arrowprops=dict(arrowstyle='->', color=INK))
    ax.annotate('strain hardening', xy=(9, 380), xytext=(4, 300), fontsize=9)
    ax.annotate('ultimate tensile strength', xy=(15, su), xytext=(9, 455), fontsize=9,
                arrowprops=dict(arrowstyle='->', color=INK))
    ax.annotate('fracture', xy=(22, 376), xytext=(19.5, 300), fontsize=9, arrowprops=dict(arrowstyle='->', color=INK))
    ax.axvspan(0, 22, ymax=0.0)
    ax.fill_between(eps * 100, 0, np.nan_to_num(sig), color=BLUE, alpha=0.08)
    ax.text(11, 120, 'area = toughness\n(energy per volume)', ha='center', fontsize=9, color=BLUE)
    ax.set_xlabel(r'strain $\varepsilon$ (%)')
    ax.set_ylabel(r'stress $\sigma$ (MPa)')
    ax.set_xlim(0, 25)
    ax.set_ylim(0, 500)
    save('GP-2-stressstrain')


@fig('GP-3-standing')
def gp_standing():
    x = np.linspace(0, 1, 400)
    f, axs = plt.subplots(3, 1, figsize=(5.4, 3.8), sharex=True)
    for n, ax in zip((1, 2, 3), axs):
        for ph in np.linspace(0, np.pi, 7):
            ax.plot(x, np.sin(n * np.pi * x) * np.cos(ph), color=BLUE, alpha=0.25 + 0.5 * (ph in (0, np.pi)), lw=1.2)
        nodes = np.arange(0, n + 1) / n
        ax.plot(nodes, 0 * nodes, 'o', color=RED, ms=5)
        ax.text(1.03, 0, rf'$n={n}$,  $\lambda={2}L/{n}$' if n > 1 else r'$n=1$,  $\lambda=2L$', va='center', fontsize=10)
        ax.set_yticks([])
        ax.set_ylim(-1.2, 1.2)
        ax.spines['left'].set_visible(False)
    axs[-1].set_xticks([0, 1])
    axs[-1].set_xticklabels(['0', 'L'])
    axs[0].text(0.5, 1.35, 'red dots: nodes', ha='center', fontsize=9, color=RED)
    save('GP-3-standing')


@fig('GP-4-phase')
def gp_phase():
    f, ax = plt.subplots(figsize=(5.4, 3.8))
    # schematic water diagram, log pressure
    Tt, pt = 273.16, 611.657
    Tc, pc = 647.1, 22.064e6
    T1 = np.linspace(200, Tt, 100)
    ps = pt * np.exp(-51059 / 8.314 * (1 / T1 - 1 / Tt))          # sublimation (Clausius-Clapeyron)
    T2 = np.linspace(Tt, Tc, 200)
    pv = pt * np.exp(-40700 / 8.314 * (1 / T2 - 1 / Tt))          # vaporisation (approx.)
    pv = pv * (pc / pv[-1]) ** ((T2 - Tt) / (Tc - Tt))            # pin to the critical point
    pm = np.logspace(np.log10(pt), 9, 50)
    Tm = Tt - 7.4e-8 * (pm - pt)                                  # melting line leans left (water)
    ax.semilogy(T1, ps, color=INK)
    ax.semilogy(T2, pv, color=INK)
    ax.semilogy(Tm, pm, color=INK)
    ax.plot([Tt], [pt], 'o', color=RED)
    ax.plot([Tc], [pc], 'o', color=BLUE)
    ax.annotate('triple point\n273.16 K, 611.657 Pa', xy=(Tt, pt), xytext=(300, 15), fontsize=8.5,
                arrowprops=dict(arrowstyle='->', color=RED))
    ax.annotate('critical point\n647 K, 22.1 MPa', xy=(Tc, pc), xytext=(520, 3e8), fontsize=8.5,
                arrowprops=dict(arrowstyle='->', color=BLUE))
    ax.text(220, 1e6, 'solid', fontsize=11)
    ax.text(400, 3e7, 'liquid', fontsize=11)
    ax.text(450, 3e2, 'gas', fontsize=11)
    ax.axhline(101325, color=GREY, ls=':', lw=1)
    ax.text(205, 1.4e5, '1 atm', fontsize=8, color=GREY)
    ax.set_xlabel('temperature T (K)')
    ax.set_ylabel('pressure p (Pa)')
    ax.set_xlim(200, 700)
    ax.set_ylim(1, 1e9)
    save('GP-4-phase')


@fig('GP-5-machines')
def gp_machines():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(7.4, 3.0))
    for a in (a1, a2):
        a.set_aspect('equal')
        a.axis('off')
    # lever
    a1.plot([-3, 1], [0.5, 0.5], color=INK, lw=4)
    a1.add_patch(Polygon([[0, 0.45], [-0.3, -0.1], [0.3, -0.1]], fc=GREY, ec=INK))
    a1.add_patch(Rectangle((0.55, 0.55), 0.4, 0.4, fc=ORANGE, ec=INK))
    arrow(a1, (0.75, 0.55), (0.75, -0.6), c=RED)
    arrow(a1, (-2.9, 1.6), (-2.9, 0.55), c=GREEN)
    a1.text(0.95, -0.6, r'$F_2$', color=RED)
    a1.text(-2.75, 1.4, r'$F_1$', color=GREEN)
    a1.annotate('', xy=(-3, 0.15), xytext=(0, 0.15), arrowprops=dict(arrowstyle='<->', color=INK))
    a1.text(-1.5, -0.2, r'$d_1$', ha='center')
    a1.annotate('', xy=(0, 1.1), xytext=(0.75, 1.1), arrowprops=dict(arrowstyle='<->', color=INK))
    a1.text(0.37, 1.2, r'$d_2$', ha='center')
    a1.text(-1, -0.8, r'$F_1 d_1 = F_2 d_2$', ha='center', fontsize=11)
    a1.set_xlim(-3.4, 1.5)
    a1.set_ylim(-1.0, 2.0)
    # block and tackle: fixed pulley above, movable pulley carries the load; 2 strands hold it
    a2.plot([-1.6, 1.6], [3, 3], color=INK, lw=3)
    a2.add_patch(Circle((0.45, 2.3), 0.45, fc='white', ec=INK, lw=1.5, zorder=3))
    a2.add_patch(Circle((-0.45, 0.9), 0.45, fc='white', ec=INK, lw=1.5, zorder=3))
    a2.plot([0.45, 0.45], [2.3, 3], color=INK, zorder=4)
    a2.add_patch(Arc((-0.45, 0.9), 0.9, 0.9, theta1=180, theta2=360, color=BLUE, lw=1.6, zorder=4))
    a2.add_patch(Arc((0.45, 2.3), 0.9, 0.9, theta1=0, theta2=180, color=BLUE, lw=1.6, zorder=4))
    a2.plot([-0.9, -0.9], [0.9, 3], color=BLUE, lw=1.6)        # strand 1: ceiling to movable pulley
    a2.plot([0.0, 0.0], [0.9, 2.3], color=BLUE, lw=1.6)        # strand 2: movable to fixed pulley
    a2.plot([0.9, 0.9], [2.3, 0.3], color=BLUE, lw=1.6)        # free end
    arrow(a2, (0.9, 0.3), (0.9, -0.4), c=GREEN)
    a2.text(1.0, -0.3, r'$F = W/2$', color=GREEN)
    a2.plot([-0.45, -0.45], [0.45, 0.1], color=INK)
    a2.add_patch(Rectangle((-0.85, -0.6), 0.8, 0.7, fc=ORANGE, ec=INK))
    a2.text(-0.45, -0.25, r'$W$', ha='center', va='center')
    a2.text(-1.9, 1.6, '2 strands\nhold the load', fontsize=8.5, color=BLUE, ha='center')
    a2.set_xlim(-2.6, 2.2)
    a2.set_ylim(-1.0, 3.2)
    save('GP-5-machines')


# ===================================================================== OPERA neutrino anomaly
@fig('OPN-1-chord')
def opn_chord():
    R, L = 6371.0, 731.278
    half = np.arcsin(L / 2 / R)
    f, ax = plt.subplots(figsize=(6.4, 3.0))
    th = np.linspace(-2.2 * half, 2.2 * half, 300)
    ax.plot(R * np.sin(th), R * np.cos(th) - R, color=GREEN, lw=2)
    xa, xb = -R * np.sin(half), R * np.sin(half)
    ya = R * np.cos(half) - R
    ax.plot([xa, xb], [ya, ya], color=RED, lw=2)
    ax.plot([xa, xb], [ya, ya], 'o', color=INK)
    ax.text(xa, ya + 4, 'CERN\n(Geneva)', ha='center', va='bottom', fontsize=9)
    ax.text(xb, ya + 4, 'LNGS\n(Gran Sasso)', ha='center', va='bottom', fontsize=9)
    ax.annotate('', xy=(0, ya), xytext=(0, 0), arrowprops=dict(arrowstyle='<->', color=INK))
    ax.text(8, ya / 2, r'$s \approx L^2/8R = 10.5$ km', fontsize=9.5, va='center')
    ax.text(0, ya - 3, r'$L = 731$ km, flight time $L/c = 2.44$ ms', ha='center', va='top', color=RED, fontsize=9.5)
    ax.text(xa - 40, ya - 12, r'beam tilted $3.3^\circ$ down', fontsize=8.5, color=INK)
    ax.text(-540, -24, "Earth's surface", color=GREEN, fontsize=9)
    ax.set_xlim(-560, 560)
    ax.set_ylim(-30, 22)
    ax.set_xlabel('km (vertical scale exaggerated)')
    ax.set_yticks([])
    ax.spines['left'].set_visible(False)
    save('OPN-1-chord')


@fig('OPN-2-timing')
def opn_timing():
    ax = blank(8.6, 3.8)
    def box(x, y, w, hh, t, fc='#eef3f8'):
        ax.add_patch(Rectangle((x, y), w, hh, fc=fc, ec=INK))
        ax.text(x + w / 2, y + hh / 2, t, ha='center', va='center', fontsize=8.5)
    box(0, 0, 1.7, 0.8, 'SPS protons\n10.5 us spill')
    box(2.2, 0, 1.3, 0.8, 'BCT\n(t = 0)', fc='#fff1e5')
    box(4.0, 0, 1.7, 0.8, 'graphite target\npions, kaons')
    box(6.2, 0, 1.7, 0.8, 'decay tunnel\n1 km')
    box(10.9, 0, 2.5, 0.8, 'OPERA detector\n1400 m under rock', fc='#e8f5ec')
    for a_, b_ in [(1.7, 2.2), (3.5, 4.0), (5.7, 6.2)]:
        arrow(ax, (a_, 0.4), (b_, 0.4))
    arrow(ax, (7.9, 0.4), (11.0, 0.4), c=RED)
    ax.text(9.45, 0.55, r'$\nu_\mu$, 731 km', ha='center', color=RED, fontsize=9)
    box(5.2, 2.9, 2.8, 0.7, 'GPS satellites (common view)', fc='#f3eefc')
    box(1.6, 1.7, 2.2, 0.7, 'GPS + Cs clock\nCERN', fc='#f3eefc')
    box(10.6, 1.7, 2.2, 0.7, 'GPS + Cs clock\nLNGS surface', fc='#f3eefc')
    arrow(ax, (5.8, 2.9), (3.2, 2.4), c='#8250df', ls='--')
    arrow(ax, (7.4, 2.9), (11.2, 2.4), c='#8250df', ls='--')
    arrow(ax, (2.85, 1.7), (2.85, 0.8), c='#8250df')
    ax.text(0.0, 1.15, '+10085 ns cables\n-580 ns BCT signal', fontsize=7.5, color='#8250df')
    arrow(ax, (12.1, 1.7), (12.1, 0.8), c='#8250df')
    ax.text(12.25, 1.15, '8.3 km fibre\n(about 40 us)', fontsize=7.5, color=RED)
    ax.set_xlim(-0.2, 14.0)
    ax.set_ylim(-0.3, 3.8)
    save('OPN-2-timing')


@fig('OPN-3-likelihood')
def opn_likelihood():
    rng = np.random.default_rng(3)
    t = np.linspace(-1.5, 12, 1500)          # microseconds
    def wave(x):
        env = 1 / (1 + np.exp(-(x - 0.0) / 0.03)) * 1 / (1 + np.exp((x - 10.5) / 0.03))
        return env * (1 + 0.25 * np.sin(2 * np.pi * x / 0.6) * np.exp(-x / 6))
    w = wave(t)
    shift = -0.0600                             # neutrinos 60 ns early (exaggerated in the zoom)
    # draw arrival times from the waveform
    cdf = np.cumsum(w); cdf /= cdf[-1]
    ts = np.interp(rng.random(15000), cdf, t) + shift
    f, (a1, a2) = plt.subplots(1, 2, figsize=(7.4, 3.0), gridspec_kw={'width_ratios': [2, 1]})
    a1.hist(ts, bins=120, density=True, color=GREEN, alpha=0.5, label='detected neutrinos')
    a1.plot(t, w / np.trapezoid(w, t), color=BLUE, lw=1.4, label='proton waveform PDF')
    a1.set_xlabel(r'time after $L/c$ ($\mu$s)')
    a1.set_yticks([])
    a1.legend(fontsize=8, loc='lower center')
    z = np.linspace(-0.3, 0.3, 400)
    edge = lambda x: 1 / (1 + np.exp(-x / 0.03))
    a2.plot(z * 1000, edge(z), color=BLUE, label='protons')
    a2.plot(z * 1000, edge(z - shift), color=GREEN, ls='--', label='neutrinos (fit)')
    a2.annotate('', xy=(shift * 1000, 0.5), xytext=(0, 0.5), arrowprops=dict(arrowstyle='<->', color=RED))
    a2.text(-30, 0.56, r'$\delta t$', color=RED, ha='center')
    a2.set_xlabel('leading edge (ns)')
    a2.set_yticks([])
    a2.legend(fontsize=7.5, loc='upper left')
    save('OPN-3-likelihood')


@fig('OPN-4-results')
def opn_results():
    rows = [('MINOS 2007', 126, 72, GREY), ('OPERA Sep 2011', 60.7, 10.1, RED),
            ('OPERA Nov 2011', 57.8, 10.5, RED), ('OPERA rerun Nov 2011\n(3 ns bunches)', 62.1, 3.7, RED),
            ('ICARUS Mar 2012', 0.1, 2.5, BLUE), ('OPERA final Jul 2012', 6.5, 11.4, BLUE)]
    f, ax = plt.subplots(figsize=(6.4, 3.4))
    for i2, (lab, v, err, col) in enumerate(rows):
        y = len(rows) - 1 - i2
        ax.errorbar([v], [y], xerr=[err], fmt='o', color=col, capsize=4)
        ax.text(-95, y, lab, va='center', ha='right', fontsize=8.5)
    ax.axvline(0, color=INK, lw=1)
    ax.text(2, len(rows) - 0.45, 'v = c', fontsize=8.5)
    ax.annotate('loose fibre connector:\n73 ns too early', xy=(60.7, 4.25), xytext=(105, 3.0), fontsize=8.5,
                arrowprops=dict(arrowstyle='->', color=ORANGE), color=ORANGE)
    ax.set_xlabel(r'early arrival $\delta t$ (ns), 1$\sigma$ (stat. and syst. combined)')
    ax.set_yticks([])
    ax.spines['left'].set_visible(False)
    ax.set_xlim(-90, 210)
    save('OPN-4-results')


# ===================================================================== Absolute space and time
@fig('AST-1-spheres')
def ast_spheres():
    ax = blank(5.6, 3.2)
    ax.plot([-1.6, 1.6], [0, 0], color=INK, lw=1.5)
    for x in (-1.6, 1.6):
        ax.add_patch(Circle((x, 0), 0.35, fc='#c9d6e3', ec=INK, zorder=3))
        ax.text(x, 0, 'm', ha='center', va='center', zorder=4)
    ax.plot([0], [0], '+', color=RED, ms=10, mew=2)
    ax.add_patch(Arc((0, 0), 4.4, 1.6, theta1=20, theta2=160, color=BLUE, lw=1.4))
    arrow(ax, (-1.9, 0.45), (-2.1, 0.2), c=BLUE)
    ax.text(0, 0.95, r'$\omega$', color=BLUE, ha='center', fontsize=13)
    arrow(ax, (1.2, -0.15), (0.55, -0.15), c=RED)
    arrow(ax, (-1.2, -0.15), (-0.55, -0.15), c=RED)
    ax.text(0.85, -0.45, r'$T = m\omega^2 r$', color=RED, fontsize=11, ha='center')
    ax.annotate('', xy=(0, -0.9), xytext=(1.6, -0.9), arrowprops=dict(arrowstyle='<->', color=INK))
    ax.text(0.8, -1.15, r'$r$', ha='center')
    ax.text(0, -1.55, 'rope tension measures rotation, with no reference body', ha='center', fontsize=9)
    ax.set_xlim(-2.6, 2.6)
    ax.set_ylim(-1.8, 1.3)
    save('AST-1-spheres')


@fig('AST-2-bucket')
def ast_bucket():
    g = 9.81
    R = 0.15
    r = np.linspace(-R, R, 200)
    f, ax = plt.subplots(figsize=(5.4, 3.4))
    for w, col in [(0, GREY), (6, BLUE), (10, GREEN), (13, RED)]:
        z0 = 0.10 - w ** 2 * R ** 2 / (4 * g)            # volume conserved: mean height stays 0.10 m
        z = z0 + w ** 2 * r ** 2 / (2 * g)
        ax.plot(r * 100, z * 100, color=col, lw=1.8, label=rf'$\omega$ = {w} rad/s')
    ax.plot([-R * 100, -R * 100, R * 100, R * 100], [22, 0, 0, 22], color=INK, lw=2.5)
    ax.text(0, 20.5, r'$z(r) = z_0 + \omega^2 r^2 / 2g$', ha='center', fontsize=11)
    ax.set_xlabel('r (cm)')
    ax.set_ylabel('water height z (cm)')
    ax.legend(fontsize=8, loc='lower right')
    ax.set_ylim(0, 23)
    save('AST-2-bucket')


@fig('AST-3-simultaneity')
def ast_simultaneity():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(7.6, 3.6))
    v = 0.5
    for a, title in ((a1, 'Newton: absolute time'), (a2, 'Einstein: relative simultaneity')):
        a.set_aspect('equal')
        a.set_xlim(-2, 2)
        a.set_ylim(-0.3, 2.2)
        a.axhline(0, color=INK, lw=0.8)
        a.axvline(0, color=INK, lw=0.8)
        a.set_xlabel('x')
        a.set_title(title, fontsize=10, pad=14)
        a.plot([0, v * 2.2], [0, 2.2], color=RED, lw=1.5)
        a.text(v * 2.2 + 0.05, 1.7, "worldline of\nframe S'", color=RED, fontsize=8)
    a1.set_ylabel('t')
    for t0 in (0.5, 1.0, 1.5):
        a1.plot([-2, 2], [t0, t0], color=BLUE, lw=1)
    a1.text(-1.95, 1.05, "t = t' = const\n(same for S and S')", color=BLUE, fontsize=8)
    gam = 1 / np.sqrt(1 - v ** 2)
    xs = np.linspace(-2, 2, 2)
    for tp in (0.5, 1.0, 1.5):
        a2.plot(xs, tp / gam + v * xs, color=BLUE, lw=1)        # t' = const lines: t = t'/gamma + v x
        a2.plot([-2, 2], [tp, tp], color=GREY, lw=0.7, ls=':')
    a2.plot([-1, 0, 1], [1.0, 1.0, 1.0], 'o', color=INK)
    a2.text(0.07, 0.85, 'A', fontsize=9)
    a2.text(-1.15, 1.12, 'B', fontsize=9)
    a2.text(1.05, 1.12, 'C', fontsize=9)
    a2.text(-1.95, 1.75, "blue: t' = const\n(slope v/c)", color=BLUE, fontsize=8)
    save('AST-3-simultaneity')


@fig('AST-4-foucault')
def ast_foucault():
    lat = np.linspace(5, 90, 300)
    Tsid = 23.934
    f, ax = plt.subplots(figsize=(5.4, 3.3))
    ax.plot(lat, Tsid / np.sin(np.radians(lat)), color=BLUE, lw=2)
    for name, phi in [('Jerusalem', 31.78), ('Paris (Pantheon)', 48.85), ('North Pole', 90)]:
        T = Tsid / np.sin(np.radians(phi))
        ax.plot([phi], [T], 'o', color=RED)
        ax.text(phi + 1.5, T + 6, f'{name}\n{T:.1f} h', fontsize=8.5)
    ax.set_xlabel(r'latitude $\varphi$ (degrees)')
    ax.set_ylabel('time for one full turn (hours)')
    ax.text(30, 230, r'$T = T_{\rm sidereal} / \sin\varphi$', fontsize=11)
    ax.set_ylim(0, 280)
    save('AST-4-foucault')


# ===================================================================== Absorption band
@fig('ABS-1-atmbands')
def abs_atmbands():
    rows = [('O$_2$', [(67, 100, 'Hopfield'), (101.9, 130, 'diffuse'), (135, 176, 'Schumann-Runge cont.'),
                        (176, 192.6, 'S-R bands'), (240, 260, 'Herzberg'), (538, 771, 'atmospheric (A, B, ...)'),
                        (990, 1010, '')]),
            ('O$_3$', [(200, 300, 'Hartley'), (320, 360, 'Huggins'), (375, 650, 'Chappuis')]),
            ('N$_2$', [(140, 170, 'Lyman-Birge-Hopfield')])]
    cols = {'O$_2$': BLUE, 'O$_3$': GREEN, 'N$_2$': ORANGE}
    f, ax = plt.subplots(figsize=(7.4, 2.8))
    for i2, (gas, bands) in enumerate(rows):
        y = len(rows) - i2
        for k, (a, b, lab) in enumerate(bands):
            ax.add_patch(Rectangle((a, y - 0.3), b - a, 0.6, fc=cols[gas], alpha=0.7, ec='white'))
            if lab:
                ax.text(np.sqrt(a * b), y + (0.38 if (k % 2 == 0 or lab.startswith('atmos')) else -0.55), lab, ha='center', fontsize=7)
        ax.text(55, y, gas, va='center', ha='right', fontsize=11)
    ax.axvspan(380, 750, color='#fff3b0', zorder=0)
    ax.text(530, 0.05, 'visible', ha='center', fontsize=8)
    ax.set_xscale('log')
    ax.set_xlim(60, 1200)
    ax.set_ylim(-0.1, 4)
    ax.set_yticks([])
    ax.spines['left'].set_visible(False)
    ax.set_xlabel('wavelength (nm)')
    ax.set_xticks([70, 100, 200, 300, 500, 700, 1000])
    ax.set_xticklabels(['70', '100', '200', '300', '500', '700', '1000'])
    save('ABS-1-atmbands')


@fig('ABS-2-lineshape')
def abs_lineshape():
    x = np.linspace(-5, 5, 600)
    G = 2.0
    L = (G / 2) ** 2 / (x ** 2 + (G / 2) ** 2)
    s = G / (2 * np.sqrt(2 * np.log(2)))
    Ga = np.exp(-x ** 2 / (2 * s ** 2))
    f, ax = plt.subplots(figsize=(5.4, 3.2))
    ax.plot(x, L, color=BLUE, lw=2, label='Lorentzian (lifetime)')
    ax.plot(x, Ga, color=RED, lw=2, ls='--', label='Gaussian (Doppler)')
    ax.annotate('', xy=(-1, 0.5), xytext=(1, 0.5), arrowprops=dict(arrowstyle='<->', color=INK))
    ax.text(0, 0.54, 'FWHM', ha='center', fontsize=9)
    ax.text(3.2, 0.15, 'long Lorentzian\nwings', color=BLUE, fontsize=8.5, ha='center')
    ax.set_xlabel(r'$(\nu - \nu_0)$ / (FWHM/2)')
    ax.set_ylabel('relative absorption')
    ax.legend(fontsize=8.5)
    save('ABS-2-lineshape')


@fig('ABS-3-levels')
def abs_levels():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(7.2, 3.4))
    for a in (a1, a2):
        a.axis('off')
        a.set_xlim(0, 4)
        a.set_ylim(-0.3, 4.4)
    a1.set_title('gas: discrete levels -> lines', fontsize=9.5)
    for E in (0.0, 0.25, 0.5):
        a1.plot([0.3, 1.6], [E, E], color=INK, lw=1)
    for E in (3.0, 3.25, 3.5, 3.75):
        a1.plot([0.3, 1.6], [E, E], color=INK, lw=1)
    a1.text(1.7, 0.2, 'ground state\n+ vibrational levels', fontsize=7.5, va='center')
    a1.text(1.7, 3.4, 'excited state', fontsize=7.5, va='center')
    for x0, Ef in [(0.5, 3.0), (0.8, 3.25), (1.1, 3.5), (1.4, 3.75)]:
        arrow(a1, (x0, 0.0), (x0, Ef), c=BLUE, lw=1.2, ms=8)
    a1.text(0.95, 1.6, r'$h\nu = E_f - E_i$', color=BLUE, fontsize=9, ha='center',
            bbox=dict(fc='white', ec='none'))
    a2.set_title('solid: bands of states -> broad band', fontsize=9.5)
    a2.add_patch(Rectangle((0.3, -0.2), 1.6, 1.0, fc='#c9d6e3', ec=INK))
    a2.add_patch(Rectangle((0.3, 2.6), 1.6, 1.6, fc='#f6f8fa', ec=INK))
    a2.text(1.1, 0.3, 'filled band', ha='center', fontsize=8)
    a2.text(1.1, 3.4, 'empty band', ha='center', fontsize=8)
    a2.annotate('', xy=(2.15, 2.6), xytext=(2.15, 0.8), arrowprops=dict(arrowstyle='<->', color=RED))
    a2.text(2.25, 1.7, r'gap $E_g$', color=RED, fontsize=9)
    for x0, y0, y1 in [(0.6, 0.6, 2.8), (1.0, 0.2, 3.6), (1.5, 0.7, 4.0)]:
        arrow(a2, (x0, y0), (x0, y1), c=BLUE, lw=1.2, ms=8)
    a2.text(2.25, 3.6, r'absorbs all $h\nu > E_g$', fontsize=8, color=BLUE)
    save('ABS-3-levels')


@fig('ABS-4-rotational')
def abs_rotational():
    B = 1.9225          # CO, cm^-1
    T = 300.0
    c2 = 1.4388         # hc/k in cm K
    J = np.arange(0, 40)
    nu = 2 * B * (J + 1)
    pop = (2 * J + 1) * np.exp(-B * J * (J + 1) * c2 / T)
    I = pop * nu * (1 - np.exp(-nu * c2 / T))
    I /= I.max()
    f, ax = plt.subplots(figsize=(5.8, 3.0))
    ax.vlines(nu, 0, I, color=BLUE, lw=2)
    ax.annotate('', xy=(nu[5], 1.05), xytext=(nu[6], 1.05), arrowprops=dict(arrowstyle='<->', color=RED))
    ax.text((nu[5] + nu[6]) / 2, 1.1, r'$2B$', color=RED, ha='center')
    ax.set_xlabel(r'wavenumber (cm$^{-1}$)')
    ax.set_ylabel('relative absorption')
    ax.set_ylim(0, 1.25)
    ax.text(110, 0.85, r'CO at 300 K, $B = 1.92$ cm$^{-1}$' + '\nlines at $2B(J+1)$', fontsize=9)
    save('ABS-4-rotational')


# ===================================================================== Acoustic resonance
@fig('ACR-1-pipes')
def acr_pipes():
    x = np.linspace(0, 1, 300)
    f, axs = plt.subplots(3, 2, figsize=(7.2, 4.2), sharex=True)
    for row in range(3):
        # open-open: displacement antinodes at both ends, mode n = row+1: |cos(n pi x)|
        n = row + 1
        a = axs[row, 0]
        a.fill_between(x, np.cos(n * np.pi * x), -np.cos(n * np.pi * x), color=BLUE, alpha=0.25)
        a.plot(x, np.cos(n * np.pi * x), color=BLUE)
        a.plot(x, -np.cos(n * np.pi * x), color=BLUE)
        a.text(1.03, 0, rf'$f_{n} = {n}\,v/2L$', va='center', fontsize=9)
        # closed (x=0) - open (x=1): node at 0, antinode at 1, odd quarter waves m = 2row+1
        m = 2 * row + 1
        b = axs[row, 1]
        b.fill_between(x, np.sin(m * np.pi * x / 2), -np.sin(m * np.pi * x / 2), color=GREEN, alpha=0.25)
        b.plot(x, np.sin(m * np.pi * x / 2), color=GREEN)
        b.plot(x, -np.sin(m * np.pi * x / 2), color=GREEN)
        b.axvline(0, color=INK, lw=4)
        b.text(1.03, 0, rf'$f_{m} = {m}\,v/4L$', va='center', fontsize=9)
        for a_ in (a, b):
            a_.set_yticks([])
            a_.set_ylim(-1.2, 1.2)
            a_.spines['left'].set_visible(False)
    axs[0, 0].set_title('open - open (flute)', fontsize=10)
    axs[0, 1].set_title('closed - open (clarinet, stopped pipe)', fontsize=10)
    for a_ in axs[-1]:
        a_.set_xticks([0, 1])
        a_.set_xticklabels(['0', 'L'])
    save('ACR-1-pipes')


@fig('ACR-2-resonance')
def acr_resonance():
    r = np.linspace(0.01, 2, 2000)
    f, ax = plt.subplots(figsize=(5.4, 3.3))
    for Q, col in [(2, GREY), (5, BLUE), (20, GREEN), (100, RED)]:
        A = 1 / np.sqrt((1 - r ** 2) ** 2 + (r / Q) ** 2)
        ax.semilogy(r, A, color=col, lw=1.6, label=f'Q = {Q}')
    ax.set_xlabel(r'driving frequency / natural frequency  $\omega/\omega_0$')
    ax.set_ylabel('amplitude / static amplitude')
    ax.legend(fontsize=8.5)
    ax.text(1.05, 60, r'peak $\approx Q$', color=RED, fontsize=9)
    ax.set_ylim(0.2, 200)
    save('ACR-2-resonance')


@fig('ACR-3-helmholtz')
def acr_helmholtz():
    ax = blank(6.4, 3.2)
    th = np.linspace(0, 2 * np.pi, 200)
    ax.plot(1.4 * np.cos(th), 1.4 * np.sin(th) - 0.3, color=INK, lw=2)
    ax.add_patch(Rectangle((-0.25, 1.05), 0.5, 0.75, fc='#c9d6e3', ec=INK))
    ax.text(0, 1.43, 'air plug\nmass\n' + r'$\rho A L$', ha='center', va='center', fontsize=7.5)
    ax.text(0, -0.4, r'air volume $V_0$' + '\n(spring)', ha='center', fontsize=10)
    arrow(ax, (0.5, 1.6), (0.5, 1.2), c=RED)
    arrow(ax, (0.5, 1.25), (0.5, 1.65), c=RED)
    ax.text(0.6, 1.4, r'$x$', color=RED)
    ax.text(-0.95, 1.9, r'neck: area $A$, length $L$', fontsize=8.5)
    # spring analogy
    ax.plot([3.2, 3.2], [-1.5, -1.3], color=INK, lw=2)
    ax.plot([2.7, 3.7], [-1.5, -1.5], color=INK, lw=3)
    zz = np.linspace(-1.3, 0.6, 9)
    ax.plot([3.2 + (0.2 if k % 2 else -0.2) * (0 < k < 8) for k in range(9)], zz, color=INK)
    ax.add_patch(Rectangle((2.85, 0.6), 0.7, 0.5, fc=ORANGE, ec=INK))
    ax.text(3.2, 0.85, 'm', ha='center', va='center')
    ax.text(3.75, -0.4, r'$k = \rho v^2 A^2 / V_0$', fontsize=9)
    ax.text(2.6, 1.55, r'$f = \frac{v}{2\pi}\sqrt{\frac{A}{V_0 L}}$', fontsize=12)
    ax.set_xlim(-1.8, 5.3)
    ax.set_ylim(-1.8, 2.1)
    save('ACR-3-helmholtz')


@fig('ACR-4-roommodes')
def acr_roommodes():
    v = 343.0
    Lx, Ly, Lz = 5.0, 4.0, 2.5
    fs = {'axial': [], 'tangential': [], 'oblique': []}
    for l in range(0, 6):
        for m in range(0, 6):
            for n in range(0, 4):
                if l == m == n == 0:
                    continue
                f_ = v / 2 * np.sqrt((l / Lx) ** 2 + (m / Ly) ** 2 + (n / Lz) ** 2)
                if f_ < 200:
                    k = (l > 0) + (m > 0) + (n > 0)
                    fs[['axial', 'tangential', 'oblique'][k - 1]].append(f_)
    f, ax = plt.subplots(figsize=(6.4, 2.6))
    for (name, vals), col, hgt in zip(fs.items(), (RED, BLUE, GREEN), (1.0, 0.7, 0.45)):
        ax.vlines(vals, 0, hgt, color=col, lw=1.6, label=f'{name} ({len(vals)})')
    ax.set_xlabel('frequency (Hz)  -  room 5 m x 4 m x 2.5 m')
    ax.set_yticks([])
    ax.set_xlim(0, 200)
    ax.set_ylim(0, 1.3)
    ax.legend(fontsize=8, loc='upper left', ncol=3)
    save('ACR-4-roommodes')


# ===================================================================== AdS/CFT
@fig('ADS-1-disk')
def ads_disk():
    ax = blank(4.6, 4.6)
    th = np.linspace(0, 2 * np.pi, 400)
    ax.plot(np.cos(th), np.sin(th), color=INK, lw=2)
    # geodesics: circles orthogonal to the unit circle, centred at distance 1/cos(a) at angle phi
    for phi in np.linspace(0, 2 * np.pi, 9)[:-1]:
        for a in (0.35, 0.7):
            c0 = 1 / np.cos(a)
            rad = np.tan(a)
            cx, cy = c0 * np.cos(phi), c0 * np.sin(phi)
            t = np.linspace(0, 2 * np.pi, 600)
            x, y = cx + rad * np.cos(t), cy + rad * np.sin(t)
            m = x ** 2 + y ** 2 <= 1.0001
            x, y = np.where(m, x, np.nan), np.where(m, y, np.nan)
            ax.plot(x, y, color=BLUE, lw=0.8, alpha=0.7)
    # points equally spaced in hyperbolic distance along a radius: r = tanh(d/2)
    for d in range(0, 8):
        r = np.tanh(d / 2)
        ax.plot([r], [0], 'o', color=RED, ms=4)
    ax.text(0.05, -0.12, 'd = 0, 1, 2, ...', color=RED, fontsize=8.5)
    ax.text(0, 1.08, 'boundary: infinitely far', ha='center', fontsize=9)
    ax.set_xlim(-1.15, 1.15)
    ax.set_ylim(-1.15, 1.2)
    save('ADS-1-disk')


@fig('ADS-2-cylinder')
def ads_cylinder():
    f = plt.figure(figsize=(4.4, 4.8))
    ax = f.add_subplot(projection='3d')
    th = np.linspace(0, 2 * np.pi, 80)
    z = np.linspace(0, 3, 2)
    T, Z = np.meshgrid(th, z)
    ax.plot_surface(np.cos(T), np.sin(T), Z, color=GREEN, alpha=0.18, linewidth=0)
    for z0 in (0, 1, 2, 3):
        ax.plot(np.cos(th), np.sin(th), z0, color=INK, lw=1)
        for a in np.linspace(0, 2 * np.pi, 7)[:-1]:
            rr = np.linspace(0, 1, 20)
            ax.plot(rr * np.cos(a), rr * np.sin(a), z0, color=BLUE, lw=0.5, alpha=0.6)
    ax.text2D(0.62, 0.86, 'boundary surface:\nCFT lives here', transform=ax.transAxes, color=GREEN, fontsize=9)
    ax.text2D(0.38, 0.12, 'bulk (inside): gravity', transform=ax.transAxes, color=BLUE, fontsize=9)
    ax.set_zlabel('time')
    ax.set_xticks([]); ax.set_yticks([]); ax.set_zticks([])
    ax.view_init(18, 30)
    save('ADS-2-cylinder')


@fig('ADS-3-regge')
def ads_regge():
    mesons = [('rho(770)', 0.7753, 1), ('a2(1320)', 1.3182, 2), ('rho3(1690)', 1.6888, 3), ('a4(1970)', 1.967, 4)]
    M2 = np.array([m ** 2 for _, m, _ in mesons])
    J = np.array([j for _, _, j in mesons])
    a, b = np.polyfit(M2, J, 1)
    f, ax = plt.subplots(figsize=(5.2, 3.4))
    x = np.linspace(0, 4.3, 50)
    ax.plot(x, a * x + b, color=BLUE, lw=1.4, label=rf"fit: $J = {b:.2f} + {a:.2f}\,M^2$")
    ax.plot(M2, J, 'o', color=RED)
    for (name, m, j) in mesons:
        ax.text(m ** 2 + 0.08, j - 0.15, name, fontsize=8.5)
    ax.set_xlabel(r'$M^2$ (GeV$^2$)')
    ax.set_ylabel('spin J')
    ax.legend(fontsize=8.5, loc='upper left')
    ax.set_xlim(0, 4.6)
    ax.set_ylim(0, 5)
    save('ADS-3-regge')


@fig('ADS-4-strongweak')
def ads_strongweak():
    f, ax = plt.subplots(figsize=(6.6, 2.2))
    lam = np.logspace(-2, 3, 400)
    ax.semilogx(lam, 0 * lam, color=INK)
    ax.axvspan(1e-2, 1, color=BLUE, alpha=0.15)
    ax.axvspan(10, 1e3, color=GREEN, alpha=0.15)
    ax.text(0.1, 0.45, 'gauge theory weakly coupled\nFeynman diagrams work', ha='center', fontsize=8.5, color=BLUE)
    ax.text(100, 0.45, 'gauge theory strongly coupled\n= classical gravity in AdS', ha='center', fontsize=8.5, color=GREEN)
    ax.text(3.2, -0.5, r"$\lambda = g^2_{YM} N = R^4/\ell_s^4$", ha='center', fontsize=10)
    ax.set_ylim(-0.8, 0.9)
    ax.set_yticks([])
    ax.spines['left'].set_visible(False)
    ax.set_xlabel(r"'t Hooft coupling $\lambda$")
    save('ADS-4-strongweak')


# ===================================================================== Amount of substance
@fig('AOS-1-fegold')
def aos_fegold():
    m = 100.0
    data = [('iron (Fe)', 55.845, 7.874, '#8c8c8c'), ('gold (Au)', 196.967, 19.30, '#d4a017')]
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.8))
    names = [d[0] for d in data]
    a1.bar(names, [m / d[1] for d in data], color=[d[3] for d in data])
    for i2, d in enumerate(data):
        a1.text(i2, m / d[1] + 0.05, f'{m / d[1]:.3f} mol\n= {m / d[1] * 6.02214076e23:.2e} atoms', ha='center', fontsize=8)
    a1.set_ylabel('amount n (mol)')
    a1.set_title('100 g of each: n = m / M', fontsize=10)
    a1.set_ylim(0, 2.4)
    a2.bar(names, [m / d[2] for d in data], color=[d[3] for d in data])
    for i2, d in enumerate(data):
        a2.text(i2, m / d[2] + 0.3, f'{m / d[2]:.1f} cm$^3$', ha='center', fontsize=8.5)
    a2.set_ylabel(r'volume (cm$^3$)')
    a2.set_title('volume = m / density', fontsize=10)
    a2.set_ylim(0, 15.5)
    save('AOS-1-fegold')


@fig('AOS-2-dulongpetit')
def aos_dulongpetit():
    el = [('Be', 9.012, 16.4), ('C (diamond)', 12.011, 6.11), ('Al', 26.98, 24.2), ('Si', 28.09, 19.8),
          ('Fe', 55.85, 25.10), ('Cu', 63.55, 24.44), ('Zn', 65.38, 25.39), ('Ag', 107.87, 25.35),
          ('Sn', 118.71, 27.11), ('W', 183.84, 24.27), ('Au', 196.97, 25.42), ('Pb', 207.2, 26.65)]
    R = 8.314462618
    f, ax = plt.subplots(figsize=(5.8, 3.4))
    ax.axhline(3 * R, color=RED, ls='--', lw=1.4)
    ax.text(130, 3 * R - 3.0, r'$3R = 24.94$ J/(mol K)', color=RED, fontsize=9)
    for name, A, C in el:
        ax.plot([A], [C], 'o', color=BLUE)
        ax.text(A + 3, C - 1.6 if name in ('Si', 'Be') else C + 0.5, name, fontsize=8)
    ax.set_xlabel('molar mass (g/mol)')
    ax.set_ylabel(r'molar heat capacity $C_{p,m}$ at 25 $^\circ$C (J/(mol K))')
    ax.set_ylim(0, 32)
    ax.set_xlim(0, 225)
    save('AOS-2-dulongpetit')


@fig('AOS-3-molarvolume')
def aos_molarvolume():
    R = 8.314462618
    T = np.linspace(200, 400, 100)
    f, ax = plt.subplots(figsize=(5.2, 3.2))
    for p, col, lab in [(101325, BLUE, '1 atm'), (100000, GREEN, '1 bar')]:
        ax.plot(T, R * T / p * 1000, color=col, lw=1.6, label=lab)
    for T0, lab in [(273.15, '22.414 L'), (298.15, '24.465 L')]:
        V = R * T0 / 101325 * 1000
        ax.plot([T0], [V], 'o', color=RED)
        ax.text(T0 + 4, V - 0.9, lab, fontsize=8.5, color=RED)
    ax.set_xlabel('temperature T (K)')
    ax.set_ylabel(r'molar volume $V_m = RT/p$ (L/mol)')
    ax.legend(fontsize=8.5)
    save('AOS-3-molarvolume')


# ===================================================================== Angular displacement
def _rx(t):
    return np.array([[1, 0, 0], [0, np.cos(t), -np.sin(t)], [0, np.sin(t), np.cos(t)]])


def _ry(t):
    return np.array([[np.cos(t), 0, np.sin(t)], [0, 1, 0], [-np.sin(t), 0, np.cos(t)]])


@fig('ANG-1-radian')
def ang_radian():
    ax = blank(4.6, 3.8)
    th = np.linspace(0, 2 * np.pi, 300)
    ax.plot(np.cos(th), np.sin(th), color=GREY, lw=1)
    t1 = 1.0
    ax.plot([0, 1], [0, 0], color=INK, lw=1.5)
    ax.plot([0, np.cos(t1)], [0, np.sin(t1)], color=INK, lw=1.5)
    a = np.linspace(0, t1, 60)
    ax.plot(np.cos(a), np.sin(a), color=RED, lw=3)
    ax.plot(0.25 * np.cos(a), 0.25 * np.sin(a), color=BLUE, lw=1.4)
    ax.text(0.3, 0.12, r'$\theta$', color=BLUE, fontsize=13)
    ax.text(1.02 * np.cos(0.5) + 0.05, 1.02 * np.sin(0.5), r'$s = r\theta$', color=RED, fontsize=12)
    ax.text(0.45, -0.12, r'$r$', fontsize=12)
    ax.text(-1.0, -1.35, r'$\theta = 1$ rad when the arc $s$ equals the radius $r$' + '\n'
            + r'full turn: $s = 2\pi r$, so $\theta = 2\pi$ rad $= 360^\circ$', fontsize=9)
    ax.set_xlim(-1.2, 1.6)
    ax.set_ylim(-1.55, 1.2)
    save('ANG-1-radian')


@fig('ANG-2-noncommute')
def ang_noncommute():
    from mpl_toolkits.mplot3d.art3d import Poly3DCollection
    # a flat "book": 2 x 1.4 x 0.3, with the spine coloured
    X = np.array([[x, y, z] for x in (-1, 1) for y in (-0.7, 0.7) for z in (-0.15, 0.15)])
    faces = [(0, 1, 3, 2), (4, 5, 7, 6), (0, 1, 5, 4), (2, 3, 7, 6), (0, 2, 6, 4), (1, 3, 7, 5)]
    cols = ['#c9d6e3', '#c9d6e3', '#f2cc8f', '#f2cc8f', RED, '#9be3a6']
    seqs = [('start', np.eye(3)), ('x 90', _rx(np.pi / 2)), ('then y 90', _ry(np.pi / 2) @ _rx(np.pi / 2)),
            ('start', np.eye(3)), ('y 90', _ry(np.pi / 2)), ('then x 90', _rx(np.pi / 2) @ _ry(np.pi / 2))]
    f = plt.figure(figsize=(7.2, 4.6))
    for k, (lab, Rm) in enumerate(seqs):
        ax = f.add_subplot(2, 3, k + 1, projection='3d')
        P = X @ Rm.T
        ax.add_collection3d(Poly3DCollection([[P[i] for i in fc] for fc in faces], facecolors=cols,
                                             edgecolors=INK, linewidths=0.6, alpha=0.95))
        for v, c in zip(np.eye(3), (RED, GREEN, BLUE)):
            ax.plot([0, 1.4 * v[0]], [0, 1.4 * v[1]], [0, 1.4 * v[2]], color=c, lw=0.8)
        ax.set_xlim(-1.2, 1.2); ax.set_ylim(-1.2, 1.2); ax.set_zlim(-1.2, 1.2)
        ax.set_xticks([]); ax.set_yticks([]); ax.set_zticks([])
        ax.set_title(lab, fontsize=9)
        ax.view_init(22, 35)
    f.text(0.02, 0.73, 'x then y', fontsize=9, rotation=90)
    f.text(0.02, 0.27, 'y then x', fontsize=9, rotation=90)
    save('ANG-2-noncommute')


@fig('ANG-3-commutator')
def ang_commutator():
    t = np.logspace(-3, 0, 60)
    err = [np.linalg.norm(_rx(a) @ _ry(a) - _ry(a) @ _rx(a)) for a in t]
    f, ax = plt.subplots(figsize=(5.0, 3.2))
    ax.loglog(t, err, color=BLUE, lw=2, label=r'$\|R_xR_y - R_yR_x\|$')
    ax.loglog(t, np.sqrt(2) * t ** 2, color=RED, ls='--', label=r'$\sqrt{2}\,\theta^2$ (slope 2)')
    ax.set_xlabel(r'rotation angle $\theta$ (rad)')
    ax.set_ylabel('difference of the two orders')
    ax.legend(fontsize=8.5)
    save('ANG-3-commutator')


# ===================================================================== Anomaly (physics)
@fig('ANO-1-triangle')
def ano_triangle():
    ax = blank(5.0, 3.6)
    P = np.array([[0, 1.0], [-0.95, -0.6], [0.95, -0.6]])
    for a_, b_ in [(0, 1), (1, 2), (2, 0)]:
        A, B = P[a_], P[b_]
        ax.plot([A[0], B[0]], [A[1], B[1]], color=INK, lw=2)
        M = (A + B) / 2
        d = (B - A) / np.linalg.norm(B - A)
        arrow(ax, tuple(M - 0.08 * d), tuple(M + 0.08 * d), c=INK, ms=14)
    def wavy(A, B, col):
        t = np.linspace(0, 1, 200)
        d = B - A
        nrm = np.array([-d[1], d[0]]) / np.linalg.norm(d)
        pts = A[None, :] + t[:, None] * d[None, :] + 0.06 * np.sin(2 * np.pi * 7 * t)[:, None] * nrm[None, :]
        ax.plot(pts[:, 0], pts[:, 1], color=col, lw=1.6)
    wavy(P[0], P[0] + np.array([0, 0.9]), RED)
    wavy(P[1], P[1] + np.array([-0.8, -0.5]), BLUE)
    wavy(P[2], P[2] + np.array([0.8, -0.5]), BLUE)
    ax.text(0.12, 1.75, r'axial current $J^\mu_5$ (or gauge field $B$)', fontsize=9, color=RED)
    ax.text(-1.9, -1.25, r'photon / $W^a$', fontsize=9, color=BLUE)
    ax.text(1.0, -1.25, r'photon / $W^b$', fontsize=9, color=BLUE)
    ax.text(0, -0.25, 'fermion\nloop', ha='center', fontsize=9)
    ax.set_xlim(-2.0, 2.4)
    ax.set_ylim(-1.4, 2.0)
    save('ANO-1-triangle')


@fig('ANO-2-running')
def ano_running():
    MZ, aZ = 91.1876, 0.118
    def alpha(Q, nf):
        b0 = 11 - 2 * nf / 3
        return 1 / (1 / aZ + b0 / (2 * np.pi) * np.log(Q / MZ))
    Q = np.logspace(np.log10(2), 3, 300)
    f, ax = plt.subplots(figsize=(5.4, 3.3))
    ax.semilogx(Q, alpha(Q, 5), color=BLUE, lw=2, label='one loop, 5 flavours')
    pts = [(5, 0.214, 0.01), (10, 0.177, 0.006), (91.19, 0.118, 0.001), (200, 0.105, 0.003), (500, 0.093, 0.004)]
    for q, a, e in pts:
        ax.errorbar([q], [a], yerr=[e], fmt='o', color=RED, capsize=3, ms=4)
    ax.set_xlabel('energy scale Q (GeV)')
    ax.set_ylabel(r'strong coupling $\alpha_s(Q)$')
    ax.text(30, 0.19, 'weak at short distances\n(asymptotic freedom)', fontsize=8.5)
    ax.legend(fontsize=8.5)
    save('ANO-2-running')


@fig('ANO-3-cancel')
def ano_cancel():
    # left-handed Weyl fields of one generation (right-handed counted with conjugate charge)
    fields = [('Q_L', 6, 1 / 6, BLUE), ('u_R', 3, -2 / 3, GREEN), ('d_R', 3, 1 / 3, '#7cc47f'),
              ('L_L', 2, -1 / 2, ORANGE), ('e_R', 1, 1, RED)]
    conds = [('grav-U(1): sum Y', lambda m, y: m * y), ('U(1)$^3$: sum Y$^3$', lambda m, y: m * y ** 3)]
    f, axs = plt.subplots(1, 2, figsize=(7.0, 3.0))
    for ax, (title, fn) in zip(axs, conds):
        vals = [fn(m, y) for _, m, y, _ in fields]
        ax.bar([n for n, *_ in fields], vals, color=[c for *_, c in fields])
        ax.axhline(0, color=INK, lw=0.8)
        ax.set_title(f'{title} = {sum(vals):.0f}', fontsize=10)
        for i2, v in enumerate(vals):
            ax.text(i2, v + (0.04 if v >= 0 else -0.12), f'{v:+.3f}', ha='center', fontsize=7.5)
    save('ANO-3-cancel')


@fig('ANO-4-pi0')
def ano_pi0():
    al, m, fpi = 1 / 137.036, 134.977, 92.1
    def gamma(Nc):
        return (Nc / 3) ** 2 * al ** 2 * m ** 3 / (64 * np.pi ** 3 * fpi ** 2) * 1e6   # eV
    f, ax = plt.subplots(figsize=(5.0, 3.2))
    N = np.arange(1, 5)
    ax.plot(N, [gamma(n) for n in N], 'o', color=BLUE, ms=8, label='anomaly prediction')
    ax.axhspan(7.80 - 0.12, 7.80 + 0.12, color=RED, alpha=0.25, label='measured 7.80 +- 0.12 eV')
    ax.set_xticks(N)
    ax.set_xlabel(r'number of quark colours $N_c$')
    ax.set_ylabel(r'$\Gamma(\pi^0\to\gamma\gamma)$ (eV)')
    ax.legend(fontsize=8.5, loc='upper left')
    save('ANO-4-pi0')


# ===================================================================== Applications of quantum mechanics
@fig('AQM-1-tunnel')
def aqm_tunnel():
    hbar = h / (2 * np.pi)
    d = np.linspace(0.2e-9, 3e-9, 300)
    f, ax = plt.subplots(figsize=(5.4, 3.3))
    for V, col in [(1.0, GREEN), (3.0, BLUE), (3.2, GREY)]:
        kappa = np.sqrt(2 * me * V * e) / hbar
        ax.semilogy(d * 1e9, np.exp(-2 * kappa * d), color=col, lw=1.8, label=f'barrier {V} eV')
    ax.set_xlabel('barrier thickness d (nm)')
    ax.set_ylabel(r'transmission $T \approx e^{-2\kappa d}$')
    ax.text(1.55, 1e-4, 'every extra 0.1 nm of oxide\ncuts the current ~6x (3 eV)', fontsize=8.5)
    ax.legend(fontsize=8.5)
    save('AQM-1-tunnel')


@fig('AQM-2-led')
def aqm_led():
    E = np.linspace(1.2, 3.6, 300)
    lam = 1239.84 / E
    f, ax = plt.subplots(figsize=(5.4, 3.3))
    ax.plot(E, lam, color=INK, lw=1.4)
    mats = [('GaAs', 1.42, '#7f0000'), ('AlGaInP', 1.91, '#e4002b'), ('GaP:N', 2.23, '#7ac143'),
            ('InGaN', 2.7, '#1f6feb'), ('GaN', 3.4, '#7b2cbf')]
    for name, Eg, col in mats:
        ax.plot([Eg], [1239.84 / Eg], 'o', color=col, ms=9)
        ax.text(Eg + 0.05, 1239.84 / Eg + 15, f'{name}\n{1239.84 / Eg:.0f} nm', fontsize=8)
    ax.axhspan(380, 750, color='#fff3b0', zorder=0)
    ax.text(3.2, 760, 'visible', fontsize=8)
    ax.set_xlabel(r'band gap $E_g$ (eV)')
    ax.set_ylabel(r'emission wavelength $\lambda = hc/E_g$ (nm)')
    save('AQM-2-led')


@fig('AQM-3-bb84')
def aqm_bb84():
    fr = np.linspace(0, 1, 50)
    f, ax = plt.subplots(figsize=(5.0, 3.1))
    ax.plot(fr * 100, fr / 4 * 100, color=RED, lw=2)
    ax.axhline(11, color=GREY, ls='--')
    ax.text(2, 12, 'about 11%: above this no secret key can be distilled', fontsize=8)
    ax.set_xlabel('fraction of photons Eve intercepts and resends (%)')
    ax.set_ylabel('error rate Bob sees (%)')
    ax.text(55, 8, 'error rate = f/4', color=RED, fontsize=10)
    save('AQM-3-bb84')


@fig('AQM-4-grover')
def aqm_grover():
    N = np.logspace(1, 12, 100)
    f, ax = plt.subplots(figsize=(5.0, 3.1))
    ax.loglog(N, N / 2, color=GREY, lw=2, label='classical search: N/2 tries on average')
    ax.loglog(N, np.pi / 4 * np.sqrt(N), color=BLUE, lw=2, label=r'Grover: $(\pi/4)\sqrt{N}$ queries')
    ax.set_xlabel('number of items N')
    ax.set_ylabel('queries needed')
    ax.legend(fontsize=8.5)
    save('AQM-4-grover')


# ===================================================================== Applied mechanics
@fig('APM-1-buoyancy')
def apm_buoyancy():
    ax = blank(4.8, 3.8)
    ax.add_patch(Rectangle((-2.2, -2.6), 4.4, 2.6, fc='#d8ecfb', ec='none'))
    ax.plot([-2.2, 2.2], [0, 0], color=BLUE, lw=1.5)
    ax.add_patch(Rectangle((-0.6, -1.8), 1.2, 1.0, fc='#f2cc8f', ec=INK))
    for x in np.linspace(-0.45, 0.45, 4):
        arrow(ax, (x, -0.35), (x, -0.78), c=RED, lw=1.2, ms=8)
        arrow(ax, (x, -2.45), (x, -1.82), c=RED, lw=1.6, ms=9)
    for y in (-1.05, -1.55):
        L = 0.25 + 0.25 * (-y)
        arrow(ax, (-0.6 - L, y), (-0.62, y), c=GREY, lw=1, ms=7)
        arrow(ax, (0.6 + L, y), (0.62, y), c=GREY, lw=1, ms=7)
    ax.text(0.75, -0.45, r'$p = \rho g h$', fontsize=10)
    ax.text(0.75, -2.35, r'$p = \rho g (h + a)$', fontsize=10)
    ax.text(-2.1, -2.95, r'net upward force $= \rho g a A = \rho_{fluid}\, V g$', fontsize=10)
    ax.text(-2.1, 0.12, 'water surface', fontsize=8.5, color=BLUE)
    ax.set_xlim(-2.3, 2.6)
    ax.set_ylim(-3.15, 0.5)
    save('APM-1-buoyancy')


@fig('APM-2-cantilever')
def apm_cantilever():
    L, P, E, I = 2.0, 1000.0, 200e9, 8.33e-6
    x = np.linspace(0, L, 200)
    y = P * x ** 2 * (3 * L - x) / (6 * E * I)
    f, ax = plt.subplots(figsize=(5.6, 3.0))
    ax.plot(x, -y * 1000, color=BLUE, lw=3)
    ax.plot([0, L], [0, 0], color=GREY, ls='--')
    ax.add_patch(Rectangle((-0.12, -1.2), 0.12, 1.6, fc='#bbbbbb', ec=INK, hatch='//'))
    arrow(ax, (L, 0.5), (L, -y[-1] * 1000 - 0.05), c=RED)
    ax.text(L - 0.45, 0.55, r'$P = 1$ kN', color=RED)
    ax.text(0.3, -1.0, r'$y(x) = \frac{P x^2 (3L - x)}{6EI}$, tip: $\frac{PL^3}{3EI}$', fontsize=10)
    ax.set_xlabel('x (m)')
    ax.set_ylabel('deflection (mm)')
    ax.set_xlim(-0.2, 2.3)
    save('APM-2-cantilever')


@fig('APM-3-buckling')
def apm_buckling():
    E, sy = 200e3, 250.0
    lam = np.linspace(10, 250, 400)
    euler = np.pi ** 2 * E / lam ** 2
    lam_c = np.sqrt(2 * np.pi ** 2 * E / sy)
    johnson = np.where(lam < lam_c, sy - (sy * lam / (2 * np.pi)) ** 2 / E, euler)
    f, ax = plt.subplots(figsize=(5.4, 3.3))
    ax.plot(lam, np.minimum(euler, 600), color=GREY, ls='--', label=r'Euler $\pi^2 E/\lambda^2$')
    ax.plot(lam, johnson, color=BLUE, lw=2, label='with yielding (Johnson)')
    ax.axhline(sy, color=RED, lw=0.8, ls=':')
    ax.text(180, sy + 10, 'yield stress 250 MPa', color=RED, fontsize=8)
    ax.set_xlabel(r'slenderness $\lambda = L_{eff}/r$')
    ax.set_ylabel('critical stress (MPa)')
    ax.set_ylim(0, 400)
    ax.legend(fontsize=8.5)
    save('APM-3-buckling')


# ===================================================================== Astronomia nova
def _kepler_nu(M, e):
    E = M.copy()
    for _ in range(60):
        E = M + e * np.sin(E)
    nu = 2 * np.arctan2(np.sqrt(1 + e) * np.sin(E / 2), np.sqrt(1 - e) * np.cos(E / 2))
    return E, nu


def _equant_lon(M, e):
    B, C = np.array([-e, 0.0]), np.array([-2 * e, 0.0])
    out = np.zeros_like(M)
    for i2, m in enumerate(M):
        d = np.array([np.cos(m), np.sin(m)])
        f_ = C - B
        b = 2 * f_ @ d
        c_ = f_ @ f_ - 1
        s_ = (-b + np.sqrt(b * b - 4 * c_)) / 2
        P = C + s_ * d
        out[i2] = np.arctan2(P[1], P[0])
    return out


@fig('ANV-1-equant')
def anv_equant():
    ax = blank(5.0, 4.2)
    e = 0.25                      # exaggerated
    A, B, C = np.array([0, 0]), np.array([-e, 0]), np.array([-2 * e, 0])
    th = np.linspace(0, 2 * np.pi, 300)
    ax.plot(B[0] + np.cos(th), B[1] + np.sin(th), color=GREY)
    ax.plot([-1.3, 0.8], [0, 0], color=INK, lw=0.8)
    m = np.radians(60)
    d = np.array([np.cos(m), np.sin(m)])
    f_ = C - B
    s_ = (-(2 * f_ @ d) + np.sqrt((2 * f_ @ d) ** 2 - 4 * (f_ @ f_ - 1))) / 2
    G = C + s_ * d
    for P_, lab, col, dy in [(A, 'A sun', ORANGE, -0.16), (B, 'B centre', INK, 0.08), (C, 'C equant', BLUE, -0.16)]:
        ax.plot(*P_, 'o', color=col)
        ax.text(P_[0], P_[1] + dy, lab, fontsize=8, ha='center', color=col)
    ax.plot(*G, 'o', color=RED, ms=8)
    ax.text(G[0] + 0.05, G[1] + 0.05, 'G Mars', color=RED, fontsize=9)
    ax.plot([C[0], G[0]], [C[1], G[1]], color=BLUE, lw=1.2)
    ax.plot([A[0], G[0]], [A[1], G[1]], color=ORANGE, lw=1.2)
    ax.text(0.78, 0.05, 'H', fontsize=9)
    ax.text(-1.33, 0.05, 'I', fontsize=9)
    ax.text(-0.95, 0.3, 'mean anomaly\n(uniform in time)', color=BLUE, fontsize=8)
    ax.text(0.25, 0.42, 'true\nanomaly', color=ORANGE, fontsize=8)
    ax.text(-1.25, -1.3, 'bisected eccentricity: AB = BC', fontsize=9)
    ax.set_xlim(-1.4, 1.0)
    ax.set_ylim(-1.4, 1.15)
    save('ANV-1-equant')


@fig('ANV-2-eightminutes')
def anv_eight():
    e = 0.0934
    M = np.linspace(0, 2 * np.pi, 721)
    E, nu = _kepler_nu(M, e)
    lon = _equant_lon(M, e)
    diff = np.angle(np.exp(1j * (lon - nu))) * 180 / np.pi * 60
    f, ax = plt.subplots(figsize=(5.6, 3.2))
    ax.plot(np.degrees(M), diff, color=RED, lw=2)
    ax.axhspan(-2, 2, color=GREEN, alpha=0.2)
    ax.text(10, 2.4, "Tycho's accuracy, about 2'", color=GREEN, fontsize=8.5)
    ax.set_xlabel('mean anomaly (degrees from perihelion)')
    ax.set_ylabel('circle + equant minus ellipse (arcmin)')
    ax.set_xlim(0, 360)
    ax.set_xticks([0, 90, 180, 270, 360])
    ax.text(200, 6.5, 'up to about 8-9 arcmin', color=RED, fontsize=9)
    save('ANV-2-eightminutes')


@fig('ANV-3-keplereq')
def anv_keplereq():
    ax = blank(5.4, 4.0)
    a, e = 1.0, 0.6               # exaggerated to show the construction
    b = a * np.sqrt(1 - e ** 2)
    th = np.linspace(0, 2 * np.pi, 300)
    ax.plot(a * np.cos(th), a * np.sin(th), color=GREY, lw=1)
    ax.plot(a * np.cos(th), b * np.sin(th), color=BLUE, lw=2)
    F = np.array([a * e, 0])
    E = np.radians(70)
    Q = np.array([a * np.cos(E), a * np.sin(E)])
    P = np.array([a * np.cos(E), b * np.sin(E)])
    tt = np.linspace(0, E, 50)
    sector = np.vstack([[F], np.column_stack([a * np.cos(tt), b * np.sin(tt)])])
    ax.fill(sector[:, 0], sector[:, 1], color=ORANGE, alpha=0.35)
    ax.plot([0, Q[0]], [0, Q[1]], color=GREY, ls='--')
    ax.plot([Q[0], Q[0]], [Q[1], 0], color=GREY, ls=':')
    ax.plot([F[0], P[0]], [F[1], P[1]], color=RED)
    ax.plot(*F, 'o', color=ORANGE, ms=9)
    ax.plot(0, 0, 'k+', ms=10)
    ax.plot(*P, 'o', color=RED)
    ax.plot(*Q, 'o', color=GREY)
    ax.add_patch(Arc((0, 0), 0.5, 0.5, theta1=0, theta2=70, color=INK))
    ax.text(0.2, 0.1, 'E', fontsize=11)
    ax.text(F[0] + 0.05, -0.15, 'sun (focus)', fontsize=8.5)
    ax.text(P[0] + 0.04, P[1] - 0.02, 'planet', color=RED, fontsize=8.5)
    ax.text(Q[0] + 0.04, Q[1] + 0.02, 'auxiliary circle', color=GREY, fontsize=8)
    ax.text(-1.05, -1.2, r'swept area $\propto$ time:  $M = E - e\sin E$', fontsize=10)
    ax.set_xlim(-1.15, 1.25)
    ax.set_ylim(-1.3, 1.15)
    save('ANV-3-keplereq')


@fig('ANV-4-thirdlaw')
def anv_third():
    pl = [('Mercury', 0.387, 0.241), ('Venus', 0.723, 0.615), ('Earth', 1.0, 1.0), ('Mars', 1.524, 1.881),
          ('Jupiter', 5.203, 11.86), ('Saturn', 9.537, 29.46)]
    f, ax = plt.subplots(figsize=(5.0, 3.4))
    a = np.array([p[1] for p in pl]); T = np.array([p[2] for p in pl])
    x = np.logspace(-0.6, 1.1, 50)
    ax.loglog(x, x ** 1.5, color=BLUE, lw=1.4, label=r'$T = a^{3/2}$')
    ax.loglog(a, T, 'o', color=RED)
    for name, ai, Ti in pl:
        ax.text(ai * 1.1, Ti * 0.8, name, fontsize=8)
    ax.set_xlabel('semi-major axis a (AU)')
    ax.set_ylabel('period T (years)')
    ax.legend(fontsize=9)
    save('ANV-4-thirdlaw')


# ===================================================================== Astronomical spectroscopy
@fig('ASP-1-blackbody')
def asp_blackbody():
    lam = np.linspace(100e-9, 3000e-9, 600)
    f, ax = plt.subplots(figsize=(5.6, 3.4))
    b = 2.897771955e-3
    for T, col in [(3500, RED), (5772, ORANGE), (10000, BLUE)]:
        B = 2 * h * c ** 2 / lam ** 5 / (np.exp(h * c / (lam * kB * T)) - 1)
        ax.plot(lam * 1e9, B / 1e12, color=col, lw=1.8, label=f'{T} K')
        ax.plot([b / T * 1e9], [2 * h * c ** 2 / (b / T) ** 5 / (np.exp(h * c / (b * kB)) - 1) / 1e12], 'o', color=col)
    ax.axvspan(380, 750, color='#fff3b0', zorder=0)
    ax.set_yscale('log')
    ax.set_ylim(1e-3, 1e3)
    ax.set_xlabel('wavelength (nm)')
    ax.set_ylabel(r'spectral radiance (TW m$^{-3}$ sr$^{-1}$)')
    ax.text(1500, 2e2, r'peaks: $\lambda_{max} T = b$', fontsize=10)
    ax.legend(fontsize=8.5, loc='lower right')
    save('ASP-1-blackbody')


@fig('ASP-2-fraunhofer')
def asp_fraunhofer():
    lines = [('A', 759.370), ('B', 686.719), ('C', 656.281), ('D', 589.3), ('E', 527.039), ('b', 517.3),
             ('F', 486.134), ('G', 430.790), ('h', 410.175), ('H', 396.847), ('K', 393.368)]
    lam = np.linspace(380, 770, 800)
    f, ax = plt.subplots(figsize=(7.2, 1.9))
    def wl_rgb(w):   # approximate visible colour (Bruton)
        if w < 440: r, g, b = -(w - 440) / 60, 0, 1
        elif w < 490: r, g, b = 0, (w - 440) / 50, 1
        elif w < 510: r, g, b = 0, 1, -(w - 510) / 20
        elif w < 580: r, g, b = (w - 510) / 70, 1, 0
        elif w < 645: r, g, b = 1, -(w - 645) / 65, 0
        else: r, g, b = 1, 0, 0
        fac = 0.3 + 0.7 * (w - 380) / 40 if w < 420 else (0.3 + 0.7 * (780 - w) / 80 if w > 700 else 1)
        return (r * fac, g * fac, b * fac)
    for i2 in range(len(lam) - 1):
        ax.axvspan(lam[i2], lam[i2 + 1], color=wl_rgb(lam[i2]), lw=0)
    for name, l in lines:
        ax.axvline(l, color='black', lw=2.2 if name in ('C', 'F', 'H', 'K', 'D') else 1.2)
        ax.text(l + (-3 if name == 'K' else 3 if name == 'H' else 0), 1.06, name, ha='center', fontsize=9,
                transform=ax.get_xaxis_transform())
    ax.set_xlim(385, 770)
    ax.set_yticks([])
    ax.set_xlabel('wavelength (nm)')
    save('ASP-2-fraunhofer')


@fig('ASP-3-grating')
def asp_grating():
    d = 1e-3 / 600
    ax = blank(5.4, 3.6)
    ax.plot([-0.05, 0.05], [-1.2, 1.2], color=INK, lw=3)
    arrow(ax, (-1.6, 0), (-0.05, 0), c=INK)
    ax.text(-1.55, 0.08, 'white light', fontsize=9)
    for m in range(-2, 3):
        for lam, col in [(420e-9, BLUE), (650e-9, RED)]:
            sn = m * lam / d
            if abs(sn) < 1:
                th = np.arcsin(sn)
                L = 1.6
                ax.plot([0.05, 0.05 + L * np.cos(th)], [0, L * np.sin(th)], color=col if m else INK, lw=1.4)
        if m:
            th = np.arcsin(m * 540e-9 / d)
            ax.text(0.05 + 1.75 * np.cos(th), 1.75 * np.sin(th), f'm = {m}', fontsize=8.5, va='center')
    ax.text(1.75, -0.1, 'm = 0', fontsize=8.5)
    ax.text(-1.55, -1.1, r'$d\,\sin\theta = m\lambda$' + '\n600 lines/mm', fontsize=10)
    ax.set_xlim(-1.7, 2.2)
    ax.set_ylim(-1.7, 1.7)
    save('ASP-3-grating')


@fig('ASP-4-binary')
def asp_binary():
    P = 10.0
    t = np.linspace(0, 2 * P, 400)
    K1, K2, g = 30.0, 60.0, 15.0
    f, ax = plt.subplots(figsize=(5.6, 3.2))
    ax.plot(t, g + K1 * np.sin(2 * np.pi * t / P), color=BLUE, lw=2, label='heavier star (2 M)')
    ax.plot(t, g - K2 * np.sin(2 * np.pi * t / P), color=RED, lw=2, label='lighter star (M)')
    ax.axhline(g, color=GREY, ls='--')
    ax.text(0.3, g + 3, 'centre-of-mass velocity', fontsize=8, color=GREY)
    ax.set_xlabel('time (days)')
    ax.set_ylabel('radial velocity (km/s)')
    ax.legend(fontsize=8.5, loc='lower left')
    ax.text(12, 70, r'$K_1/K_2 = M_2/M_1$', fontsize=10)
    save('ASP-4-binary')


# ===================================================================== Atomic Age
@fig('ATA-1-energydensity')
def ata_energy():
    items = [('TNT', 4.184), ('coal', 24.0), ('gasoline', 46.4), ('U-235 fission', 8.2e7), ('D-T fusion', 3.4e8)]
    f, ax = plt.subplots(figsize=(5.6, 3.0))
    cols = [GREY, GREY, GREY, RED, BLUE]
    ax.barh([n for n, _ in items], [v for _, v in items], color=cols)
    ax.set_xscale('log')
    for i2, (n, v) in enumerate(items):
        ax.text(v * 1.4, i2, f'{v:.3g} MJ/kg', va='center', fontsize=8.5)
    ax.set_xlim(1, 1e10)
    ax.set_xlabel('energy released per kilogram of fuel (MJ/kg, log scale)')
    save('ATA-1-energydensity')


@fig('ATA-2-chain')
def ata_chain():
    n = np.arange(0, 81)
    f, ax = plt.subplots(figsize=(5.4, 3.3))
    for k, col, lab in [(0.95, GREEN, 'k = 0.95 (subcritical: dies out)'), (1.0, ORANGE, 'k = 1 (reactor: steady)'),
                        (1.05, RED, 'k = 1.05'), (2.0, INK, 'k = 2 (bomb)')]:
        ax.semilogy(n, k ** n, color=col, lw=1.8, label=lab)
    ax.axhline(1.2e24, color=GREY, ls=':')
    ax.text(2, 3e24, '~1 kg of U-235 fissioned', fontsize=8, color=GREY)
    ax.set_xlabel('neutron generation (each ~10 ns in a bomb)')
    ax.set_ylabel('fissions per generation')
    ax.set_ylim(1e-2, 1e27)
    ax.legend(fontsize=8, loc='center right')
    save('ATA-2-chain')


@fig('ATA-3-warheads')
def ata_warheads():
    yrs = [1945, 1950, 1955, 1960, 1965, 1970, 1975, 1980, 1986, 1990, 1995, 2000, 2005, 2010, 2015, 2020, 2024]
    n = [2, 300, 2500, 20000, 37000, 38000, 47000, 55000, 70300, 55000, 41000, 31000, 26000, 22000, 16000, 13400, 12100]
    f, ax = plt.subplots(figsize=(5.8, 3.2))
    ax.plot(yrs, np.array(n) / 1000, color=RED, lw=2, marker='o', ms=3)
    ax.set_xlabel('year')
    ax.set_ylabel('nuclear warheads worldwide (thousands)')
    ax.annotate('peak 1986: ~70 000', xy=(1986, 70.3), xytext=(1995, 64), fontsize=8.5,
                arrowprops=dict(arrowstyle='->', color=INK))
    ax.text(1946, 66, 'approximate (FAS estimates)', fontsize=8, color=GREY)
    save('ATA-3-warheads')


@fig('ATA-4-binding')
def ata_binding():
    A = np.arange(2, 260)
    Z = np.round(A / (1.98 + 0.0155 * A ** (2 / 3)))
    aV, aS, aC, aA = 15.75, 17.8, 0.711, 23.7
    B = aV * A - aS * A ** (2 / 3) - aC * Z * (Z - 1) / A ** (1 / 3) - aA * (A - 2 * Z) ** 2 / A
    f, ax = plt.subplots(figsize=(5.6, 3.3))
    ax.plot(A[A > 10], (B / A)[A > 10], color=BLUE, lw=2, label='semi-empirical mass formula (A ≥ 12)')
    pts = [('He-4', 4, 7.074), ('C-12', 12, 7.680), ('O-16', 16, 7.976), ('Fe-56', 56, 8.790), ('U-235', 235, 7.591)]
    for name, a, b in pts:
        ax.plot([a], [b], 'o', color=RED)
        ax.text(a + 4, b - 0.35, name, fontsize=8)
    arrow(ax, (8, 6.3), (40, 8.4), c=GREEN, ms=10)
    ax.text(22, 5.7, 'fusion: light nuclei join,\nmove up the curve', fontsize=8, color=GREEN)
    arrow(ax, (235, 7.3), (125, 8.3), c=RED, ms=10)
    ax.text(150, 6.6, 'fission: a heavy nucleus\nsplits, moves up the curve', fontsize=8, color=RED)
    ax.set_xlabel('mass number A')
    ax.set_ylabel('binding energy per nucleon (MeV)')
    ax.set_ylim(5, 9.3)
    ax.legend(fontsize=8, loc='lower right')
    save('ATA-4-binding')


# ===================================================================== Atomic units
@fig('AU-1-bohr')
def au_bohr():
    ax = blank(4.4, 4.0)
    th = np.linspace(0, 2 * np.pi, 200)
    ax.plot(np.cos(th), np.sin(th), color=GREY, ls='--')
    ax.plot(0, 0, 'o', color=RED, ms=12)
    ax.text(0.08, -0.15, '+1', color=RED)
    ax.plot(np.cos(0.8), np.sin(0.8), 'o', color=BLUE, ms=8)
    ax.text(np.cos(0.8) + 0.06, np.sin(0.8) + 0.06, r'$-1$', color=BLUE)
    ax.plot([0, np.cos(0.8)], [0, np.sin(0.8)], color=INK, lw=1)
    ax.text(0.2, 0.42, r'$r = 1\ (a_0)$', fontsize=10)
    arrow(ax, (np.cos(0.8), np.sin(0.8)), (np.cos(0.8) - 0.45 * np.sin(0.8), np.sin(0.8) + 0.45 * np.cos(0.8)), c=GREEN)
    ax.text(0.05, 1.12, r'$v = 1$ (= $\alpha c$)', color=GREEN, fontsize=10)
    ax.text(-1.3, -1.35, 'mass 1, charge 1, angular momentum 1\nperiod $2\\pi$, energy $-1/2$ (hartree)', fontsize=9)
    ax.set_xlim(-1.4, 1.5)
    ax.set_ylim(-1.55, 1.4)
    save('AU-1-bohr')


@fig('AU-2-radial')
def au_radial():
    r = np.linspace(0, 16, 800)
    P1s = 4 * r ** 2 * np.exp(-2 * r)
    P2s = r ** 2 * (2 - r) ** 2 * np.exp(-r) / 8
    P2p = r ** 4 * np.exp(-r) / 24
    f, ax = plt.subplots(figsize=(5.4, 3.2))
    ax.plot(r, P1s, color=BLUE, lw=2, label='1s')
    ax.plot(r, P2s, color=GREEN, lw=2, label='2s')
    ax.plot(r, P2p, color=RED, lw=2, label='2p')
    ax.axvline(1, color=BLUE, ls=':', lw=1)
    ax.text(1.1, 0.5, r'most probable 1s radius $= 1\,a_0$', fontsize=8.5, color=BLUE)
    ax.set_xlabel(r'r (atomic units, $a_0$)')
    ax.set_ylabel(r'radial probability $r^2|R(r)|^2$')
    ax.legend(fontsize=9)
    save('AU-2-radial')


@fig('AU-3-levels')
def au_levels():
    f, ax = plt.subplots(figsize=(4.8, 3.6))
    for n in range(1, 7):
        E = -0.5 / n ** 2
        ax.plot([0, 1], [E, E], color=INK, lw=1.5)
        if n <= 3:
            ax.text(1.03, E, f'n = {n}: {E:.4f}', va='center', fontsize=8)
    ax.plot([0, 1], [0, 0], color=GREY, ls='--')
    ax.text(1.03, 0.012, 'n = 4, 5, ... crowd toward 0', fontsize=8, color=GREY)
    for n2, col in [(2, BLUE), (3, BLUE), (4, BLUE)]:
        arrow(ax, (0.1 + 0.08 * n2, -0.5 / n2 ** 2), (0.1 + 0.08 * n2, -0.5), c=col, ms=8, lw=1)
    for n2 in (3, 4, 5):
        arrow(ax, (0.55 + 0.08 * n2, -0.5 / n2 ** 2), (0.55 + 0.08 * n2, -0.125), c=RED, ms=8, lw=1)
    ax.text(0.15, -0.3, 'Lyman', color=BLUE, fontsize=8.5)
    ax.text(0.75, -0.08, 'Balmer', color=RED, fontsize=8.5)
    ax.set_xlim(0, 1.6)
    ax.set_ylim(-0.55, 0.05)
    ax.set_xticks([])
    ax.set_ylabel('energy (hartree)')
    ax.spines['bottom'].set_visible(False)
    save('AU-3-levels')


# ===================================================================== Barn (unit)
@fig('BRN-1-scale')
def brn_scale():
    items = [('Xe-135 thermal neutron capture', 2.6e6), ('Cd-113 thermal neutron capture', 2.06e4),
             ('U-235 thermal fission', 585), ('U-238 nucleus, geometric', 1.7), ('p-p total at the LHC', 0.11),
             ('He-4 nucleus, geometric', 0.09), ('Higgs production at 13 TeV', 55e-12),
             ('neutrino-nucleon, 1 GeV', 7e-15)]
    f, ax = plt.subplots(figsize=(6.4, 3.4))
    y = np.arange(len(items))[::-1]
    ax.barh(y, [v for _, v in items], color=[RED, RED, RED, GREY, BLUE, GREY, BLUE, GREEN], left=1e-16)
    ax.set_xscale('log')
    ax.set_yticks(y)
    ax.set_yticklabels([n for n, _ in items], fontsize=8.5)
    ax.axvline(1, color=INK, ls='--', lw=1)
    ax.text(1.3, 7.3, '1 barn', fontsize=8.5)
    ax.set_xlim(1e-16, 1e8)
    ax.set_xlabel('cross-section (barn, log scale)')
    save('BRN-1-scale')


@fig('BRN-2-slab')
def brn_slab():
    ax = blank(5.6, 3.2)
    ax.add_patch(Rectangle((0, -1.2), 1.0, 2.4, fc='#eef3f8', ec=INK))
    rng = np.random.default_rng(4)
    for _ in range(26):
        x, yy = rng.uniform(0.08, 0.92), rng.uniform(-1.1, 1.1)
        ax.add_patch(Circle((x, yy), 0.06, fc=RED, ec='none', alpha=0.7))
    for yy in np.linspace(-1.0, 1.0, 7):
        arrow(ax, (-1.4, yy), (-0.05, yy), c=BLUE, lw=1.2, ms=9)
    ax.text(-1.45, 1.35, 'beam', color=BLUE, fontsize=9)
    ax.text(0.15, 1.35, 'target: n nuclei per m$^3$, thickness L', fontsize=8.5)
    ax.text(1.15, 0.6, r'each nucleus blocks an area $\sigma$', color=RED, fontsize=9)
    ax.text(1.15, 0.0, r'probability to interact $= n\,\sigma\,L$', fontsize=10)
    ax.text(1.15, -0.6, r'(thin target)', fontsize=8.5, color=GREY)
    ax.set_xlim(-1.6, 3.6)
    ax.set_ylim(-1.4, 1.6)
    save('BRN-2-slab')


@fig('BRN-3-oneoverv')
def brn_onev():
    E = np.logspace(-3, 0, 200)
    s0, E0 = 585.0, 0.0253
    f, ax = plt.subplots(figsize=(5.0, 3.2))
    ax.loglog(E, s0 * np.sqrt(E0 / E), color=BLUE, lw=2, label=r'$\sigma \propto 1/v \propto E^{-1/2}$')
    ax.plot([E0], [s0], 'o', color=RED)
    ax.text(E0 * 1.2, s0 * 1.2, '585 b at 0.0253 eV\n(2200 m/s)', fontsize=8.5)
    ax.set_xlabel('neutron energy (eV)')
    ax.set_ylabel('U-235 fission cross-section (b)')
    ax.legend(fontsize=8.5)
    save('BRN-3-oneoverv')


# ===================================================================== Baryon asymmetry
@fig('BAS-1-sakharov')
def bas_sakharov():
    ax = blank(6.4, 3.0)
    boxes = [('1. baryon number\nviolation', 'B changes', BLUE),
             ('2. C and CP\nviolation', 'matter and antimatter\nprocesses at different rates', RED),
             ('3. departure from\nthermal equilibrium', 'reactions slower than\nthe expansion', GREEN)]
    for i, (t, sub, col) in enumerate(boxes):
        x = i * 2.2
        ax.add_patch(Rectangle((x, 0.3), 1.9, 1.1, fc='white', ec=col, lw=2))
        ax.text(x + 0.95, 0.85, t, ha='center', va='center', fontsize=9.5, color=col)
        ax.text(x + 0.95, -0.15, sub, ha='center', va='center', fontsize=8, color=INK)
    ax.text(3.2, 1.75, 'Sakharov (1967): all three are necessary', ha='center', fontsize=10)
    ax.set_xlim(-0.2, 6.6)
    ax.set_ylim(-0.6, 2.0)
    save('BAS-1-sakharov')


@fig('BAS-2-annihilation')
def bas_annih():
    f, axs = plt.subplots(1, 2, figsize=(6.4, 3.0))
    ax = axs[0]
    ax.bar([0, 1], [1e9 + 1, 1e9], color=[BLUE, RED], width=0.6)
    ax.set_xticks([0, 1])
    ax.set_xticklabels(['quarks', 'antiquarks'])
    ax.set_ylim(0, 1.25e9)
    ax.set_title('early universe', fontsize=10)
    ax.text(0, 1.05e9, '1 000 000 001', ha='center', fontsize=8.5)
    ax.text(1, 1.05e9, '1 000 000 000', ha='center', fontsize=8.5)
    ax.set_yticks([])
    ax = axs[1]
    ax.bar([0, 1, 2], [1, 0, 2e9], color=[BLUE, RED, ORANGE], width=0.6)
    ax.set_yscale('log')
    ax.set_ylim(0.5, 1e10)
    ax.set_xticks([0, 1, 2])
    ax.set_xticklabels(['quarks', 'antiquarks', 'photons'])
    ax.set_title('after annihilation (log scale)', fontsize=10)
    ax.text(0, 1.6, '1', ha='center', fontsize=9)
    ax.text(1, 1.6, '0', ha='center', fontsize=9)
    ax.text(2, 3e9, r'$\sim 2\times10^9$', ha='center', fontsize=9)
    f.tight_layout()
    save('BAS-2-annihilation')


@fig('BAS-3-planck')
def bas_planck():
    x = np.linspace(0.001, 12, 400)
    y = x ** 2 / np.expm1(x)
    f, ax = plt.subplots(figsize=(5.0, 3.0))
    ax.plot(x, y, color=BLUE, lw=2)
    ax.fill_between(x, y, color=BLUE, alpha=0.15)
    ax.text(4.2, 0.45, r'$\int_0^\infty \frac{x^2}{e^x-1}dx = 2\zeta(3) \approx 2.404$', fontsize=10)
    ax.axvline(x[np.argmax(y)], color=GREY, ls=':', lw=1)
    ax.text(1.75, 0.05, r'peak at $x\approx1.59$', fontsize=8, color=GREY)
    ax.set_xlabel(r'$x = E/k_BT$')
    ax.set_ylabel('photons per unit $x$ (arbitrary)')
    save('BAS-3-planck')


@fig('BAS-4-gstar')
def bas_gstar():
    # simplified Standard-Model step function for the effective number of relativistic degrees of freedom
    edges = [1e5, 170, 80, 4.2, 1.5, 0.15, 0.10, 0.0005, 1e-5]
    vals = [106.75, 96.25, 86.25, 72.25, 61.75, 17.25, 10.75, 3.36]
    f, ax = plt.subplots(figsize=(5.6, 3.3))
    for i, v in enumerate(vals):
        ax.hlines(v, edges[i + 1], edges[i], color=BLUE, lw=2)
        if i + 1 < len(vals):
            ax.vlines(edges[i + 1], vals[i + 1], v, color=BLUE, lw=1, ls=':')
    ax.set_xscale('log')
    ax.set_yscale('log')
    ax.invert_xaxis()
    ax.set_xlim(1e4, 1e-5)
    ax.set_ylim(2, 200)
    ax.set_xlabel('temperature $k_BT$ (GeV) — time runs to the right')
    ax.set_ylabel(r'$g_*(T)$')
    ax.text(3e3, 120, '106.75: all Standard Model particles', fontsize=8)
    ax.text(0.09, 25, 'QCD transition:\nquarks and gluons\nbind into hadrons', fontsize=8)
    ax.text(3e-4, 4.0, r'3.36 today ($g_{*s}=3.91$)', fontsize=8)
    ax.text(5e-3, 12.5, r'10.75: $\gamma$, $e^\pm$, 3 $\nu$', fontsize=8)
    save('BAS-4-gstar')


# ===================================================================== Bell test
@fig('BLT-1-setup')
def blt_setup():
    ax = blank(6.6, 2.8)
    ax.add_patch(Circle((0, 0), 0.25, fc=ORANGE, ec=INK))
    ax.text(0, -0.5, 'source S', ha='center', fontsize=9)
    for sgn, lab, setting in [(-1, 'Alice', 'a or a\''), (1, 'Bob', 'b or b\'')]:
        arrow(ax, (sgn * 0.3, 0), (sgn * 1.9, 0), c=RED, lw=1.4)
        ax.add_patch(Rectangle((sgn * 2.2 - 0.18, -0.35), 0.36, 0.7, fc='#eef3f8', ec=INK))
        ax.text(sgn * 2.2, 0.55, 'polariser\n' + setting, ha='center', fontsize=8)
        ax.text(sgn * 2.2, 1.15, lab, ha='center', fontsize=10, color=BLUE)
        for yy, sign in [(0.35, '+'), (-0.35, '-')]:
            ax.plot([sgn * 2.4, sgn * 3.0], [0, yy * 1.6], color=RED, lw=1)
            ax.add_patch(Rectangle((sgn * 3.05 - 0.12, yy * 1.6 - 0.12), 0.24, 0.24, fc=INK))
            ax.text(sgn * 3.4, yy * 1.6, sign, ha='center', va='center', fontsize=11)
        ax.plot([sgn * 3.05, sgn * 3.05, 0], [-0.68, -1.3, -1.3], color=GREY, lw=1)
    ax.add_patch(Rectangle((-0.45, -1.55), 0.9, 0.5, fc='white', ec=GREEN, lw=1.5))
    ax.text(0, -1.3, 'CM', ha='center', va='center', fontsize=9, color=GREEN)
    ax.text(0, -1.85, 'coincidence monitor: counts N++, N+-, N-+, N--', ha='center', fontsize=8.5)
    ax.set_xlim(-3.8, 3.8)
    ax.set_ylim(-2.1, 1.5)
    save('BLT-1-setup')


@fig('BLT-2-correlation')
def blt_corr():
    th = np.linspace(0, 90, 361)
    qm = np.cos(np.radians(2 * th))
    lhv = 1 - 4 * th / 180
    f, ax = plt.subplots(figsize=(5.4, 3.3))
    ax.plot(th, qm, color=BLUE, lw=2, label=r'quantum mechanics: $E=\cos 2\theta$')
    ax.plot(th, lhv, color=RED, lw=2, ls='--', label='simple local model (straight line)')
    for t in [22.5, 67.5]:
        ax.vlines(t, np.cos(np.radians(2 * t)), 1 - 4 * t / 180, color=GREEN, lw=2)
    ax.text(24, 0.6, 'gap at 22.5°', color=GREEN, fontsize=8.5)
    ax.axhline(0, color=GREY, lw=0.6)
    ax.set_xlabel(r'angle between polarisers $\theta = a-b$ (degrees)')
    ax.set_ylabel(r'correlation $E(a,b)$')
    ax.set_xticks([0, 22.5, 45, 67.5, 90])
    ax.legend(fontsize=8, loc='lower left')
    save('BLT-2-correlation')


@fig('BLT-3-S')
def blt_S():
    th = np.linspace(0, 90, 361)
    r = np.radians(th)
    S = 3 * np.cos(2 * r) - np.cos(6 * r)
    f, ax = plt.subplots(figsize=(5.4, 3.3))
    ax.plot(th, S, color=BLUE, lw=2, label=r'$S(\theta)=3\cos2\theta-\cos6\theta$ (quantum)')
    ax.axhspan(-2, 2, color=GREY, alpha=0.15)
    ax.axhline(2, color=RED, ls='--', lw=1)
    ax.axhline(-2, color=RED, ls='--', lw=1)
    ax.axhline(2 * np.sqrt(2), color=GREEN, ls=':', lw=1)
    ax.axhline(-2 * np.sqrt(2), color=GREEN, ls=':', lw=1)
    ax.text(48, 2.1, 'local limit |S| = 2', color=RED, fontsize=8.5)
    ax.text(48, 2.9, r'Tsirelson bound $2\sqrt{2}$', color=GREEN, fontsize=8.5)
    ax.text(60, 0.3, 'allowed for any\nlocal hidden variables', fontsize=8, color=INK)
    ax.plot([22.5, 67.5], [2 * np.sqrt(2), -2 * np.sqrt(2)], 'o', color=BLUE)
    ax.set_xticks([0, 22.5, 45, 67.5, 90])
    ax.set_xlabel('θ (degrees); settings a = 0, b = θ, a′ = 2θ, b′ = 3θ')
    ax.set_ylabel('S')
    ax.set_ylim(-3.3, 3.6)
    ax.legend(fontsize=8, loc='lower left')
    save('BLT-3-S')


@fig('BLT-4-lightcone')
def blt_cone():
    f, ax = plt.subplots(figsize=(5.4, 3.4))
    L, v = 1.3, 0.2998   # km, km per microsecond
    T = 9
    for x0, col in [(-L / 2, BLUE), (L / 2, RED)]:
        ax.fill_between([x0 - v * T, x0, x0 + v * T], [T, 0, T], [T, T, T], color=col, alpha=0.12)
        ax.plot([x0 - v * T, x0, x0 + v * T], [T, 0, T], color=col, lw=1)
        ax.plot([x0], [0], 'o', color=col)
        ax.plot([x0, x0], [0, 3.7], color=col, lw=3)
    ax.text(-L / 2 - 0.08, 0.6, 'Alice:\nsetting chosen,\nresult recorded', ha='right', fontsize=8, color=BLUE)
    ax.text(L / 2 + 0.05, 3.9, 'Bob', ha='left', fontsize=8, color=RED)
    ax.axhline(L / v, color=GREY, ls=':', lw=1)
    ax.text(1.05, L / v + 0.2, '4.3 μs: earliest time a light\nsignal can link the two', fontsize=8)
    ax.annotate('', xy=(L / 2, -0.4), xytext=(-L / 2, -0.4), arrowprops=dict(arrowstyle='<->', color=INK))
    ax.text(0, -1.1, '1.3 km', ha='center', fontsize=8)
    ax.set_xlim(-2.2, 2.6)
    ax.set_ylim(-1.5, T)
    ax.set_xlabel('position (km)')
    ax.set_ylabel('time (μs)')
    save('BLT-4-lightcone')


# ===================================================================== Berman flow
def _berman(Re):
    from scipy.integrate import solve_bvp
    def fun(x, y):
        return np.vstack([y[1], y[2], y[3], -Re * (y[1] * y[2] - y[0] * y[3])])
    def bc(a, b):
        return np.array([a[0], a[2], b[0] - 1, b[1]])
    x = np.linspace(0, 1, 200)
    y = np.vstack([(3 * x - x ** 3) / 2, 1.5 * (1 - x ** 2), -3 * x, -3 + 0 * x])
    return solve_bvp(fun, bc, x, y, tol=1e-8, max_nodes=100000).sol


@fig('BRF-1-channel')
def brf_channel():
    ax = blank(6.4, 3.0)
    for yy in [1, -1]:
        for xx in np.arange(0, 6.01, 0.25):
            ax.plot([xx, xx + 0.15], [yy, yy], color=INK, lw=3)
    for xx in np.arange(0.6, 6, 1.0):
        arrow(ax, (xx, 0.8), (xx, 1.45), c=RED, lw=1.3, ms=9)
        arrow(ax, (xx, -0.8), (xx, -1.45), c=RED, lw=1.3, ms=9)
    eta = np.linspace(-1, 1, 41)
    prof = 1.5 * (1 - eta ** 2)
    for x0, sc in [(0.2, 1.0), (3.2, 0.55)]:
        ax.plot(x0 + 0.9 * sc * prof, eta, color=BLUE, lw=1.6)
        ax.plot([x0, x0], [-1, 1], color=BLUE, lw=0.8)
        for e_ in np.linspace(-0.8, 0.8, 5):
            arrow(ax, (x0, e_), (x0 + 0.9 * sc * 1.5 * (1 - e_ ** 2), e_), c=BLUE, lw=0.9, ms=7)
    ax.text(3.0, 1.6, 'suction through both porous walls, speed V', ha='center', color=RED, fontsize=9)
    ax.text(6.3, 1.0, 'y = +h', fontsize=8.5, va='center')
    ax.text(6.3, -1.0, 'y = −h', fontsize=8.5, va='center')
    ax.text(6.3, 0, 'y = 0', fontsize=8.5, va='center', color=GREY)
    ax.plot([0, 6.2], [0, 0], color=GREY, ls=':', lw=0.8)
    ax.text(1.0, -1.85, 'axial flow decreases\nlinearly with x', fontsize=8.5, color=BLUE, ha='center')
    ax.set_xlim(-0.3, 7.0)
    ax.set_ylim(-2.2, 1.9)
    save('BRF-1-channel')


@fig('BRF-2-profiles')
def brf_profiles():
    eta = np.linspace(0, 1, 201)
    f, axs = plt.subplots(1, 2, figsize=(6.6, 3.2))
    cols = {-50: GREEN, -5: '#56a35b', 0: INK, 5: ORANGE, 20: RED}
    for Re, col in cols.items():
        sol = _berman(Re)
        y = sol(eta)
        axs[0].plot(y[1], eta, color=col, lw=1.6, label=f'Re = {Re}')
        axs[1].plot(y[0], eta, color=col, lw=1.6)
    axs[0].plot(np.pi / 2 * np.cos(np.pi * eta / 2), eta, color=GREEN, ls=':', lw=1.4, label=r'Re $\to -\infty$')
    axs[0].set_xlabel(r"$f'(\eta)$: axial velocity $u/U(x)$")
    axs[0].set_ylabel(r'$\eta = y/h$')
    axs[0].legend(fontsize=7.5, loc='lower left')
    axs[1].set_xlabel(r'$f(\eta)$: transverse velocity $v/V$')
    axs[0].set_xlim(0, 1.75)
    f.tight_layout()
    save('BRF-2-profiles')


@fig('BRF-3-streamlines')
def brf_stream():
    sol = _berman(5.0)
    eta = np.linspace(-1, 1, 201)
    fe = np.sign(eta) * sol(np.abs(eta))[0]
    x = np.linspace(0, 1, 201)
    X, E = np.meshgrid(x, eta)
    PSI = (1 - X) * np.interp(E, eta, fe)
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    ax.contour(X, E, PSI, levels=np.linspace(-0.95, 0.95, 20), colors=BLUE, linewidths=0.9, linestyles='solid')
    ax.axhline(1, color=INK, lw=3)
    ax.axhline(-1, color=INK, lw=3)
    ax.set_xlabel(r'$x\,V/(h\,\bar u_0)$ (all the inflow has left through the walls at 1)')
    ax.set_ylabel(r'$y/h$')
    ax.set_title('streamlines, Re = 5 (suction)', fontsize=10)
    save('BRF-3-streamlines')


# ===================================================================== Binding energy (general)
@fig('BEG-1-curve')
def beg_curve():
    A = np.arange(12, 260)
    Z = np.round(A / (1.98 + 0.0155 * A ** (2 / 3)))
    aV, aS, aC, aA = 15.75, 17.8, 0.711, 23.7
    B = aV * A - aS * A ** (2 / 3) - aC * Z * (Z - 1) / A ** (1 / 3) - aA * (A - 2 * Z) ** 2 / A
    pts = {'²H': (2, 1.112), '⁴He': (4, 7.074), '⁶Li': (6, 5.332), '¹²C': (12, 7.680), '¹⁶O': (16, 7.976),
           '⁵⁶Fe': (56, 8.790), '⁶²Ni': (62, 8.795), '¹²⁰Sn': (120, 8.505), '²⁰⁸Pb': (208, 7.868), '²³⁸U': (238, 7.570)}
    f, ax = plt.subplots(figsize=(5.8, 3.4))
    ax.plot(A, B / A, color=BLUE, lw=1.6, label='semi-empirical mass formula')
    offs = {'²H': (4, -0.1), '⁴He': (-3, 0.25), '⁶Li': (4, -0.15), '¹²C': (5, -0.45), '¹⁶O': (5, -0.05),
            '⁵⁶Fe': (-14, 0.25), '⁶²Ni': (4, 0.25), '¹²⁰Sn': (0, 0.25), '²⁰⁸Pb': (-6, 0.25), '²³⁸U': (2, 0.25)}
    for k, (a, b) in pts.items():
        ax.plot(a, b, 'o', color=RED, ms=4)
        dx, dy = offs[k]
        ax.text(a + dx, b + dy, k, fontsize=8)
    ax.annotate('fusion releases energy', xy=(20, 7.0), xytext=(40, 4.6), fontsize=8.5,
                arrowprops=dict(arrowstyle='->', color=GREEN), color=GREEN)
    ax.annotate('fission releases energy', xy=(220, 7.7), xytext=(130, 5.2), fontsize=8.5,
                arrowprops=dict(arrowstyle='->', color=ORANGE), color=ORANGE)
    ax.set_xlabel('mass number A')
    ax.set_ylabel('binding energy per nucleon (MeV)')
    ax.set_ylim(0, 9.6)
    ax.set_xlim(0, 255)
    ax.legend(fontsize=8, loc='lower right')
    save('BEG-1-curve')


@fig('BEG-2-scales')
def beg_scales():
    items = [('gravitational, Earth of H (per atom)', 0.39), ('C–C chemical bond', 3.6),
             ('Cs outer electron (ionisation)', 3.89), ('He atom, both electrons', 79.0),
             ('gravitational, Sun of H (per atom)', 1196), ('Cu innermost electron', 1.157e4),
             ('deuteron (whole nucleus)', 2.2246e6), ('⁶²Ni, per nucleon', 8.795e6),
             ('proton: mass not in quark masses', 9.29e8)]
    f, ax = plt.subplots(figsize=(6.2, 3.5))
    y = np.arange(len(items))[::-1]
    cols = [GREY, GREEN, BLUE, BLUE, GREY, BLUE, RED, RED, ORANGE]
    ax.barh(y, [v for _, v in items], color=cols, left=0.05)
    ax.set_xscale('log')
    ax.set_xlim(0.05, 5e9)
    ax.set_yticks(y)
    ax.set_yticklabels([n for n, _ in items], fontsize=8)
    ax.set_xlabel('energy (eV, log scale)')
    for x_, lab in [(1, '1 eV'), (1e3, '1 keV'), (1e6, '1 MeV'), (1e9, '1 GeV')]:
        ax.axvline(x_, color=GREY, lw=0.5, ls=':')
    save('BEG-2-scales')


@fig('BEG-3-defect')
def beg_defect():
    f, axs = plt.subplots(1, 2, figsize=(6.4, 3.2), gridspec_kw={'width_ratios': [1.2, 1]})
    ax = axs[0]
    r = np.linspace(0.3, 6, 300)
    V = -3.0 * np.exp(-(r / 1.6) ** 2) * 1.0
    ax.plot(r, V, color=INK, lw=1.6)
    ax.axhline(0, color=GREY, lw=0.8)
    ax.hlines(-1.0, 0.3, 2.0, color=BLUE, lw=2)
    ax.annotate('', xy=(2.5, 0), xytext=(2.5, -1.0), arrowprops=dict(arrowstyle='<->', color=RED))
    ax.text(2.65, -0.55, 'binding\nenergy', color=RED, fontsize=8.5)
    ax.text(0.4, -1.3, 'bound state', color=BLUE, fontsize=8.5)
    ax.text(3.6, 0.15, 'free parts (E = 0)', fontsize=8.5)
    ax.set_xlabel('separation')
    ax.set_ylabel('energy')
    ax.set_xticks([])
    ax.set_yticks([])
    ax.set_ylim(-3.3, 0.8)
    ax = axs[1]
    mp, mn, md = 1.007276467, 1.008664916, 2.013553213
    ax.bar([0], [mp + mn], color=BLUE, width=0.6)
    ax.bar([1], [md], color=GREEN, width=0.6)
    ax.set_ylim(2.010, 2.0168)
    ax.set_xticks([0, 1])
    ax.set_xticklabels(['proton +\nneutron', 'deuteron'], fontsize=8.5)
    ax.set_ylabel('mass (u), axis cut')
    ax.annotate('', xy=(1.4, mp + mn), xytext=(1.4, md), arrowprops=dict(arrowstyle='<->', color=INK))
    ax.text(1.5, 2.0147, 'Δm = 0.002388 u\n= 2.2246 MeV/c²', fontsize=8, ha='left', va='center')
    ax.set_xlim(-0.5, 2.6)
    f.tight_layout()
    save('BEG-3-defect')


@fig('BEG-4-size')
def beg_size():
    sys_ = [('H₂ molecule (bond)', 0.074e-9, 4.48), ('H atom', 0.053e-9, 13.6),
            ('Cu 1s electron', 0.053e-9 / 29, 1.157e4), ('deuteron', 2.1e-15, 2.22e6),
            ('⁴He nucleus', 1.68e-15, 28.3e6)]
    f, ax = plt.subplots(figsize=(5.4, 3.3))
    for n, r_, E in sys_:
        ax.plot(r_, E, 'o', color=RED)
        ax.text(r_ * 1.4, E * 0.6, n, fontsize=8)
    rr = np.logspace(-15.5, -9.5, 50)
    hbarc = 197.327e-9   # eV m
    ax.plot(rr, hbarc ** 2 / (2 * 0.511e6 * rr ** 2), color=BLUE, ls='--', lw=1,
            label=r'$\hbar^2/2m_er^2$ (electron)')
    ax.plot(rr, hbarc ** 2 / (2 * 938.3e6 / 2 * rr ** 2), color=GREEN, ls='--', lw=1,
            label=r'$\hbar^2/2\mu r^2$ (two nucleons)')
    ax.set_xscale('log')
    ax.set_yscale('log')
    ax.set_xlabel('size of the bound system (m)')
    ax.set_ylabel('binding energy (eV)')
    ax.legend(fontsize=8)
    ax.set_ylim(0.3, 1e9)
    save('BEG-4-size')


# ===================================================================== BKS theory
@fig('BKS-1-timeline')
def bks_timeline():
    ev = [('1900', 'Planck:\nquantum of action'), ('1905', 'Einstein:\nlight quantum'),
          ('1913', 'Bohr atom'), ('1923', 'Compton\neffect'), ('Jan 1924', 'BKS paper'),
          ('Apr 1925', 'Bothe–Geiger;\nCompton–Simon'), ('Jul 1925', 'Heisenberg:\nmatrix mechanics'),
          ('1926', 'Born: probability\ninterpretation')]
    f, ax = plt.subplots(figsize=(6.8, 2.2))
    ax.axis('off')
    ax.plot([-0.4, len(ev) - 0.6], [0, 0], color=INK, lw=1.5)
    for k, (yr, lab) in enumerate(ev):
        col = RED if 'BKS' in lab else (GREEN if 'Bothe' in lab else BLUE)
        side = 1 if k % 2 == 0 else -1
        ax.plot(k, 0, 'o', color=col, ms=6)
        ax.text(k, -0.18 * side, yr, ha='center', va='top' if side > 0 else 'bottom', fontsize=7.5, color=GREY)
        ax.text(k, 0.22 * side, lab, ha='center', va='bottom' if side > 0 else 'top', fontsize=7.5, color=col)
    ax.set_xlim(-0.6, len(ev) - 0.4)
    ax.set_ylim(-1.0, 1.0)
    ax.text(len(ev) - 0.5, -0.95, '(not to scale)', fontsize=7, color=GREY, ha='right')
    save('BKS-1-timeline')


@fig('BKS-2-coincidence')
def bks_coinc():
    ax = blank(6.0, 3.0)
    arrow(ax, (-2.6, 0), (-0.25, 0), c=ORANGE, lw=2)
    ax.text(-2.5, 0.18, 'X-rays', color=ORANGE, fontsize=9)
    ax.add_patch(Circle((0, 0), 0.22, fc='#dddddd', ec=INK))
    ax.text(0, -0.45, 'scatterer\n(hydrogen gas)', ha='center', va='top', fontsize=8)
    arrow(ax, (0.15, 0.15), (1.6, 1.2), c=ORANGE, lw=1.6)
    ax.text(0.7, 0.95, 'scattered\nX-ray', fontsize=8, color=ORANGE, ha='right')
    arrow(ax, (0.15, -0.1), (1.7, -0.9), c=BLUE, lw=1.6)
    ax.text(1.25, -1.15, 'recoil\nelectron', fontsize=8, color=BLUE, ha='right', va='top')
    for (x, y_, lab) in [(1.95, 1.35, 'counter 1'), (2.05, -1.05, 'counter 2')]:
        ax.add_patch(Rectangle((x - 0.25, y_ - 0.22), 0.5, 0.44, fc='white', ec=INK))
        ax.text(x + 0.35, y_, lab, fontsize=8, va='center')
    ax.plot([2.2, 3.3, 3.3], [1.35, 1.35, 0.25], color=GREY, lw=1)
    ax.plot([2.3, 3.3, 3.3], [-1.05, -1.05, -0.25], color=GREY, lw=1)
    ax.add_patch(Rectangle((2.95, -0.25), 0.7, 0.5, fc='white', ec=GREEN, lw=1.5))
    ax.text(3.3, 0, 'same\ninstant?', ha='center', va='center', fontsize=7.5, color=GREEN)
    ax.set_xlim(-2.8, 4.2)
    ax.set_ylim(-1.6, 1.8)
    save('BKS-2-coincidence')


@fig('BKS-3-prediction')
def bks_pred():
    t = np.linspace(-5, 5, 400)
    f, ax = plt.subplots(figsize=(5.2, 3.0))
    ax.plot(t, 1 + 6 * np.exp(-t ** 2 / 0.3), color=BLUE, lw=2, label='photon picture: excess at zero delay')
    ax.plot(t, 1 + 0 * t, color=RED, lw=2, ls='--', label='BKS: no correlation, random level only')
    ax.set_xlabel('delay between the two counters (arbitrary units)')
    ax.set_ylabel('coincidence rate')
    ax.set_yticks([])
    ax.set_ylim(0, 8.5)
    ax.legend(fontsize=8)
    ax.set_title('schematic', fontsize=9, color=GREY)
    save('BKS-3-prediction')


@fig('BKS-4-angles')
def bks_angles():
    th = np.linspace(0.01, np.pi, 300)
    f, axs = plt.subplots(1, 2, figsize=(6.4, 3.0))
    for a, col in [(0.05, BLUE), (0.2, GREEN), (1.0, RED)]:
        Ep = 1 / (1 + a * (1 - np.cos(th)))
        phi = np.arctan(1 / ((1 + a) * np.tan(th / 2)))
        axs[0].plot(np.degrees(th), Ep, color=col, lw=1.6, label=f'α = {a}')
        axs[1].plot(np.degrees(th), np.degrees(phi), color=col, lw=1.6)
    axs[0].set_xlabel('photon scattering angle θ (°)')
    axs[0].set_ylabel("E′ / E")
    axs[0].legend(fontsize=8)
    axs[1].set_xlabel('photon scattering angle θ (°)')
    axs[1].set_ylabel('electron recoil angle φ (°)')
    for ax in axs:
        ax.set_xticks([0, 45, 90, 135, 180])
    f.tight_layout()
    save('BKS-4-angles')


# ===================================================================== Boiling water reactor
@fig('BWR-1-loop')
def bwr_loop():
    ax = blank(6.6, 3.4)
    ax.add_patch(Rectangle((0, 0), 1.3, 2.6, fc='#eef3f8', ec=INK, lw=1.5))
    ax.add_patch(Rectangle((0.25, 0.3), 0.8, 1.0, fc='#f3c9c9', ec=RED))
    for xx in np.linspace(0.35, 0.95, 5):
        ax.plot([xx, xx], [0.35, 1.25], color=RED, lw=1)
    ax.text(0.65, 0.12, 'core', ha='center', fontsize=8, color=RED)
    rng = np.random.default_rng(1)
    for _ in range(25):
        ax.add_patch(Circle((rng.uniform(0.15, 1.15), rng.uniform(1.4, 2.0)), 0.04, fc='white', ec=BLUE, lw=0.6))
    ax.text(0.65, 2.3, 'steam–water\nmixture', ha='center', fontsize=7.5)
    ax.text(0.65, -0.35, 'reactor pressure vessel\n7 MPa, 286 °C', ha='center', fontsize=8)
    ax.plot([1.3, 3.0, 3.0], [2.4, 2.4, 2.1], color=ORANGE, lw=2.5)
    ax.text(2.0, 2.55, 'steam', color=ORANGE, fontsize=9, ha='center')
    ax.add_patch(Polygon([[2.7, 2.1], [3.3, 2.1], [3.6, 1.3], [2.4, 1.3]], fc='#dddddd', ec=INK))
    ax.text(3.0, 1.65, 'turbine', ha='center', fontsize=8.5)
    ax.plot([3.6, 4.2], [1.7, 1.7], color=INK, lw=2)
    ax.add_patch(Circle((4.5, 1.7), 0.3, fc='white', ec=INK))
    ax.text(4.5, 1.7, 'G', ha='center', va='center', fontsize=10)
    ax.add_patch(Rectangle((2.4, 0.2), 1.2, 0.8, fc='#dff0df', ec=GREEN))
    ax.text(3.0, 0.6, 'condenser', ha='center', fontsize=8.5, color=GREEN)
    ax.plot([3.0, 3.0], [1.3, 1.0], color=ORANGE, lw=2)
    for yy in [0.4, 0.75]:
        ax.plot([3.6, 4.6], [yy, yy], color=BLUE, lw=1.2)
    ax.text(4.65, 0.57, 'cooling water\n(sea / river)', fontsize=7.5, color=BLUE, va='center')
    ax.plot([2.4, 1.9, 1.9, 1.3], [0.6, 0.6, 1.9, 1.9], color=BLUE, lw=2.5)
    ax.add_patch(Circle((1.9, 1.2), 0.13, fc='white', ec=BLUE))
    ax.text(2.08, 1.2, 'feedwater\npump', fontsize=7, va='center', color=BLUE)
    ax.set_xlim(-0.3, 5.6)
    ax.set_ylim(-0.8, 2.9)
    save('BWR-1-loop')


@fig('BWR-2-void')
def bwr_void():
    rl, rg = 739.7, 36.5
    x = np.linspace(0.0005, 0.3, 300)
    f, ax = plt.subplots(figsize=(5.2, 3.2))
    for S, col, lab in [(1, BLUE, 'homogeneous (slip S = 1)'), (2, GREEN, 'slip S = 2')]:
        a = 1 / (1 + (1 - x) / x * rg / rl * S)
        ax.plot(x * 100, a * 100, color=col, lw=2, label=lab)
    ax.axvline(14.4, color=GREY, ls=':', lw=1)
    ax.text(15, 20, 'core exit\nquality 14.4%', fontsize=8, color=GREY)
    ax.set_xlabel('steam quality x (% of mass that is steam)')
    ax.set_ylabel('void fraction α (% of volume)')
    ax.set_title('saturated water at 7 MPa', fontsize=9)
    ax.legend(fontsize=8, loc='lower right')
    ax.set_ylim(0, 100)
    save('BWR-2-void')


@fig('BWR-3-saturation')
def bwr_sat():
    P = [0.1, 0.5, 1, 2, 4, 6, 7, 8, 10, 12, 14, 15.5, 16, 18, 20, 22.064]
    T = [99.6, 151.8, 179.9, 212.4, 250.4, 275.6, 285.8, 295.0, 311.0, 324.7, 336.7, 344.8, 347.4, 357.0, 365.8, 373.95]
    f, ax = plt.subplots(figsize=(5.2, 3.2))
    ax.plot(T, P, color=INK, lw=2)
    ax.fill_between(T, P, 25, color=BLUE, alpha=0.08)
    ax.text(200, 15, 'liquid', color=BLUE, fontsize=10)
    ax.text(330, 4, 'steam', color=ORANGE, fontsize=10)
    ax.plot(285.8, 7, 'o', color=RED, ms=8)
    ax.text(222, 7.6, 'BWR: boils at\n7 MPa, 286 °C', color=RED, fontsize=8.5)
    ax.plot([290, 325], [15.5, 15.5], color=GREEN, lw=4)
    ax.text(245, 17.2, 'PWR: 15.5 MPa, 290–325 °C,\nbelow boiling (345 °C)', color=GREEN, fontsize=8.5)
    ax.plot(373.95, 22.064, 's', color=INK)
    ax.text(352, 23, 'critical point', fontsize=8)
    ax.set_xlabel('temperature (°C)')
    ax.set_ylabel('pressure (MPa)')
    ax.set_xlim(100, 400)
    ax.set_ylim(0, 25)
    save('BWR-3-saturation')


@fig('BWR-4-decay')
def bwr_decay():
    t = np.logspace(0, 7, 300)
    T0 = 3.15e7
    frac = 0.066 * (t ** -0.2 - (t + T0) ** -0.2)
    f, ax = plt.subplots(figsize=(5.4, 3.2))
    ax.loglog(t, frac * 3300, color=RED, lw=2)
    for tt, lab in [(60, '1 min'), (3600, '1 h'), (86400, '1 day'), (2.6e6, '1 month')]:
        ax.axvline(tt, color=GREY, ls=':', lw=0.8)
        ax.text(tt * 1.15, 2.5, lab, fontsize=8, color=GREY)
    ax.set_xlabel('time after shutdown (s)')
    ax.set_ylabel('decay heat (MW)')
    ax.set_title('3300 MW-thermal core after a year at full power (Way–Wigner)', fontsize=9)
    save('BWR-4-decay')


@fig('BWR-5-pin')
def bwr_pin():
    q, k, R = 43e3, 3.0, 4.1e-3
    Ts, gapdT, cladR = 295.0, 120.0, 4.8e-3
    r = np.linspace(0, R, 100)
    Tsurf = Ts + 25 + gapdT
    Tp = Tsurf + q / (4 * np.pi * k) * (1 - (r / R) ** 2)
    f, ax = plt.subplots(figsize=(5.2, 3.2))
    ax.plot(r * 1e3, Tp, color=RED, lw=2, label='fuel pellet (UO$_2$)')
    ax.plot([R * 1e3, (R + 0.08e-3) * 1e3], [Tsurf, Ts + 25], color=ORANGE, lw=2, label='gas gap')
    ax.plot([(R + 0.08e-3) * 1e3, cladR * 1e3], [Ts + 25, Ts], color=GREY, lw=2, label='zirconium cladding')
    ax.axhline(286, color=BLUE, ls='--', lw=1)
    ax.text(0.2, 300, 'coolant 286 °C', color=BLUE, fontsize=8)
    ax.annotate('', xy=(0.15, Tp[0]), xytext=(0.15, Tsurf), arrowprops=dict(arrowstyle='<->', color=INK))
    ax.text(0.3, (Tp[0] + Tsurf) / 2, r"$\Delta T = q'/4\pi k \approx 1140$ K", fontsize=9)
    ax.set_xlabel('radius (mm)')
    ax.set_ylabel('temperature (°C)')
    ax.set_xlim(0, 5)
    ax.legend(fontsize=8, loc='upper right')
    ax.set_title("43 kW/m (the linear heat rate limit), k = 3 W/(m·K)", fontsize=9)
    save('BWR-5-pin')


# ===================================================================== Bonding in solids
@fig('BIS-1-classes')
def bis_classes():
    f, axs = plt.subplots(1, 4, figsize=(7.2, 2.3))
    for ax in axs:
        ax.set_aspect('equal'); ax.axis('off'); ax.set_xlim(-0.5, 3.5); ax.set_ylim(-0.5, 3.5)
    ax = axs[0]
    pts = [(i, j) for i in range(4) for j in range(4)]
    for (i, j) in pts:
        for (di, dj) in [(1, 0), (0, 1)]:
            if i + di < 4 and j + dj < 4:
                ax.plot([i, i + di], [j, j + dj], color=BLUE, lw=3, alpha=0.5)
        ax.add_patch(Circle((i, j), 0.18, fc=INK))
    ax.set_title('covalent network', fontsize=9)
    ax = axs[1]
    for (i, j) in pts:
        pos = (i + j) % 2 == 0
        ax.add_patch(Circle((i, j), 0.3 if pos else 0.42, fc=RED if pos else BLUE, alpha=0.8))
        ax.text(i, j, '+' if pos else '−', ha='center', va='center', color='white', fontsize=9)
    ax.set_title('ionic', fontsize=9)
    ax = axs[2]
    ax.add_patch(Rectangle((-0.5, -0.5), 4, 4, fc=ORANGE, alpha=0.25))
    for (i, j) in pts:
        ax.add_patch(Circle((i, j), 0.25, fc=GREY))
        ax.text(i, j, '+', ha='center', va='center', fontsize=8, color='white')
    rng = np.random.default_rng(2)
    for _ in range(30):
        ax.plot(*rng.uniform(-0.4, 3.4, 2), '.', color=ORANGE, ms=3)
    ax.set_title('metallic', fontsize=9)
    ax = axs[3]
    for (i, j) in [(0.4, 0.4), (2.2, 0.6), (0.7, 2.3), (2.6, 2.6), (1.5, 1.4)]:
        ax.add_patch(Circle((i - 0.22, j), 0.28, fc=GREEN, alpha=0.8))
        ax.add_patch(Circle((i + 0.22, j), 0.28, fc=GREEN, alpha=0.8))
    for (a, b) in [((0.4, 0.4), (1.5, 1.4)), ((2.2, 0.6), (1.5, 1.4)), ((0.7, 2.3), (1.5, 1.4)), ((2.6, 2.6), (1.5, 1.4))]:
        ax.plot([a[0], b[0]], [a[1], b[1]], color=GREY, ls=':', lw=1)
    ax.set_title('molecular', fontsize=9)
    f.tight_layout()
    save('BIS-1-classes')


@fig('BIS-2-cohesive')
def bis_cohesive():
    data = [('diamond', 7.37, 3800, BLUE), ('Si', 4.63, 1687, BLUE), ('W', 8.90, 3695, ORANGE),
            ('Cu', 3.49, 1358, ORANGE), ('Na', 1.113, 371, ORANGE), ('Hg', 0.67, 234, ORANGE),
            ('NaCl', 3.28, 1074, RED), ('Ar', 0.080, 84, GREEN), ('Kr', 0.116, 116, GREEN), ('Xe', 0.16, 161, GREEN)]
    f, ax = plt.subplots(figsize=(5.4, 3.4))
    for n, E, Tm, col in data:
        ax.plot(E, Tm, 'o', color=col, ms=6)
        dx, dy = {'diamond': (0.55, 1.12), 'W': (1.08, 0.80)}.get(n, (1.08, 0.93))
        ax.text(E * dx, Tm * dy, n, fontsize=8)
    ax.set_xscale('log'); ax.set_yscale('log')
    ax.set_xlabel('cohesive energy (eV per atom)')
    ax.set_ylabel('melting point (K)')
    for lab, col, y_ in [('covalent', BLUE, 0.95), ('metallic', ORANGE, 0.88), ('ionic', RED, 0.81), ('molecular', GREEN, 0.74)]:
        ax.text(0.03, y_, lab, color=col, transform=ax.transAxes, fontsize=9)
    E = np.logspace(-1.3, 1.1, 10)
    ax.plot(E, 400 * E, color=GREY, ls='--', lw=0.8)
    ax.text(0.5, 260, r'$T_m \approx E_{coh}\,/\,(30\,k_B)$', fontsize=8, color=GREY, rotation=28)
    save('BIS-2-cohesive')


@fig('BIS-3-potentials')
def bis_potentials():
    f, axs = plt.subplots(1, 2, figsize=(6.6, 3.0))
    k, M, n = 1.43996, 1.747565, 8
    r0 = 0.2814
    B = M * k * r0 ** (n - 1) / n
    r = np.linspace(0.19, 0.6, 300)
    axs[0].plot(r, -M * k / r + B / r ** n, color=INK, lw=2, label='total')
    axs[0].plot(r, -M * k / r, color=RED, ls='--', lw=1, label='Madelung attraction')
    axs[0].plot(r, B / r ** n, color=BLUE, ls='--', lw=1, label=r'repulsion $B/r^8$')
    axs[0].axvline(r0, color=GREY, ls=':', lw=0.8)
    axs[0].set_ylim(-14, 6)
    axs[0].set_xlabel('Na–Cl distance (nm)')
    axs[0].set_ylabel('energy per ion pair (eV)')
    axs[0].set_title('NaCl (Born–Landé)', fontsize=9)
    axs[0].legend(fontsize=7)
    x = np.linspace(0.92, 2.0, 300)
    A12, A6 = 12.13188, 14.45392
    axs[1].plot(x, 2 * (A12 * x ** -12 - A6 * x ** -6), color=GREEN, lw=2)
    axs[1].axhline(-8.61, color=GREY, ls=':', lw=0.8)
    axs[1].axvline(1.0902, color=GREY, ls=':', lw=0.8)
    axs[1].text(1.12, -8.2, r'$-8.61\,\varepsilon$ at $r_0 = 1.09\,\sigma$', fontsize=8)
    axs[1].set_ylim(-10, 6)
    axs[1].set_xlabel(r'nearest-neighbour distance $r/\sigma$')
    axs[1].set_ylabel(r'energy per atom ($\varepsilon$)')
    axs[1].set_title('noble-gas crystal (Lennard-Jones, fcc)', fontsize=9)
    f.tight_layout()
    save('BIS-3-potentials')


@fig('BIS-4-ionic')
def bis_ionic():
    d = np.linspace(0, 3.5, 200)
    f, ax = plt.subplots(figsize=(5.2, 3.2))
    ax.plot(d, 100 * (1 - np.exp(-d ** 2 / 4)), color=INK, lw=2)
    pts = [('C–C', 0.0), ('C–H', 0.35), ('H–Cl', 0.96), ('Si–O', 1.54), ('Al–O', 1.83), ('Na–Cl', 2.23),
           ('K–F', 3.16)]
    for n, dd in pts:
        y = 100 * (1 - np.exp(-dd ** 2 / 4))
        ax.plot(dd, y, 'o', color=RED)
        ax.text(dd + 0.06, y - 5, n, fontsize=8)
    ax.set_xlabel('electronegativity difference Δχ (Pauling)')
    ax.set_ylabel('ionic character (%)')
    ax.set_title(r'Pauling estimate $1-e^{-\Delta\chi^2/4}$', fontsize=9)
    ax.set_ylim(-3, 100)
    save('BIS-4-ionic')


# ===================================================================== Born rule
@fig('BRL-1-box')
def brl_box():
    x = np.linspace(0, 1, 400)
    f, axs = plt.subplots(1, 2, figsize=(6.4, 2.9))
    for n, col in [(1, BLUE), (2, GREEN)]:
        psi = np.sqrt(2) * np.sin(n * np.pi * x)
        axs[0].plot(x, psi, color=col, lw=1.8, label=f'n = {n}')
        axs[1].plot(x, psi ** 2, color=col, lw=1.8)
    m = x <= 0.25
    axs[1].fill_between(x[m], 2 * np.sin(np.pi * x[m]) ** 2, color=BLUE, alpha=0.3)
    axs[1].text(0.02, 2.15, 'P(0 < x < L/4) = 1/4 − 1/(2π) ≈ 9.1%', fontsize=8, color=BLUE)
    axs[1].set_ylim(0, 2.45)
    axs[0].axhline(0, color=GREY, lw=0.6)
    axs[0].set_title(r'amplitude $\psi(x)$', fontsize=9)
    axs[1].set_title(r'probability density $|\psi(x)|^2$', fontsize=9)
    for ax in axs:
        ax.set_xlabel('x / L')
    axs[0].legend(fontsize=8)
    f.tight_layout()
    save('BRL-1-box')


@fig('BRL-2-spin')
def brl_spin():
    th = np.linspace(0, 180, 300)
    f, ax = plt.subplots(figsize=(5.2, 3.2))
    ax.plot(th, np.cos(np.radians(th) / 2) ** 2, color=BLUE, lw=2, label=r'Born rule: $\cos^2(\theta/2)$')
    rng = np.random.default_rng(7)
    angs = np.arange(0, 181, 20)
    N = 200
    p = np.cos(np.radians(angs) / 2) ** 2
    k = rng.binomial(N, p)
    fr = k / N
    err = np.sqrt(fr * (1 - fr) / N)
    ax.errorbar(angs, fr, yerr=err, fmt='o', color=RED, ms=4, capsize=2, label=f'simulated: {N} spins per angle')
    ax.set_xlabel('angle θ between preparation and measurement axes (°)')
    ax.set_ylabel('fraction measured "up"')
    ax.set_xticks([0, 45, 90, 135, 180])
    ax.legend(fontsize=8)
    save('BRL-2-spin')


@fig('BRL-3-interference')
def brl_interf():
    x = np.linspace(-1, 1, 800)
    env = np.exp(-x ** 2 / 0.25)
    k = 25
    a1 = env * np.exp(1j * k * x / 2)
    a2 = env * np.exp(-1j * k * x / 2)
    f, ax = plt.subplots(figsize=(5.4, 3.0))
    ax.plot(x, np.abs(a1 + a2) ** 2 / 2, color=BLUE, lw=1.8, label=r'$|\psi_1+\psi_2|^2$: add amplitudes, then square')
    ax.plot(x, (np.abs(a1) ** 2 + np.abs(a2) ** 2) / 2, color=RED, ls='--', lw=1.8, label=r'$|\psi_1|^2+|\psi_2|^2$: add probabilities')
    ax.set_xlabel('position on the screen')
    ax.set_ylabel('probability density')
    ax.set_yticks([])
    ax.legend(fontsize=7.5, loc='upper right')
    ax.set_ylim(0, 2.6)
    save('BRL-3-interference')


@fig('BRL-4-trine')
def brl_trine():
    ax = blank(3.6, 3.4)
    ax.add_patch(Circle((0, 0), 1, fc='none', ec=GREY, ls=':'))
    for k_, col in zip(range(3), [BLUE, RED, GREEN]):
        a = np.radians(90 + 120 * k_)
        arrow(ax, (0, 0), (np.cos(a), np.sin(a)), c=col, lw=2)
        ax.text(1.22 * np.cos(a), 1.22 * np.sin(a), f'$F_{k_ + 1}$', ha='center', va='center', color=col, fontsize=11)
    ax.text(0, -1.45, r'$F_k=\frac{2}{3}|\phi_k\rangle\langle\phi_k|$,  $F_1+F_2+F_3=I$', ha='center', fontsize=9)
    ax.set_xlim(-1.5, 1.5)
    ax.set_ylim(-1.7, 1.45)
    save('BRL-4-trine')


# ===================================================================== Bound state
@fig('BST-1-levels')
def bst_levels():
    r = np.linspace(0.05, 12, 400)
    f, ax = plt.subplots(figsize=(5.4, 3.3))
    ax.plot(r, -1 / r, color=INK, lw=2)
    for n in range(1, 6):
        E = -0.5 / n ** 2
        ax.hlines(E, 0.05, min(12, 2 * n ** 2), color=BLUE, lw=1.4)
        if n <= 3:
            ax.text(12.2, E, f'n = {n}', fontsize=8, va='center', color=BLUE)
    ax.fill_between([0, 12], 0, 0.45, color=ORANGE, alpha=0.2)
    ax.text(5, 0.2, 'continuum: scattering states (E > 0)', fontsize=8.5, color=ORANGE)
    ax.text(5, -0.62, 'bound states: discrete, E < 0', fontsize=8.5, color=BLUE)
    ax.axhline(0, color=GREY, lw=0.8)
    ax.set_ylim(-0.75, 0.45)
    ax.set_xlim(0, 13.5)
    ax.set_xlabel('distance r (Bohr radii)')
    ax.set_ylabel('energy (Hartree)')
    ax.set_title('hydrogen atom: Coulomb potential and levels E = −1/(2n²)', fontsize=9)
    save('BST-1-levels')


@fig('BST-2-wellgraph')
def bst_wellgraph():
    z0 = 8.0
    z = np.linspace(0.001, z0, 2000)
    f, ax = plt.subplots(figsize=(5.4, 3.2))
    rhs = np.sqrt(z0 ** 2 - z ** 2) / z
    t = np.tan(z)
    t[np.abs(t) > 12] = np.nan
    ax.plot(z, t, color=BLUE, lw=1.6, label='tan z (even states)')
    c = -1 / np.tan(z)
    c[np.abs(c) > 12] = np.nan
    ax.plot(z, c, color=GREEN, lw=1.6, label='−cot z (odd states)')
    ax.plot(z, rhs, color=RED, lw=2, label=r'$\sqrt{z_0^2-z^2}/z$')
    from scipy.optimize import brentq
    roots = []
    for k in range(6):
        for g in (lambda x: np.tan(x) - np.sqrt(z0 ** 2 - x ** 2) / x, lambda x: -1 / np.tan(x) - np.sqrt(z0 ** 2 - x ** 2) / x):
            a, b = k * np.pi / 2 + 1e-6, (k + 1) * np.pi / 2 - 1e-6
            b = min(b, z0 - 1e-9)
            if a < b and g(a) * g(b) < 0:
                try:
                    roots.append(brentq(g, a, b))
                except Exception:
                    pass
    for r_ in sorted(set(np.round(roots, 6))):
        ax.plot(r_, np.sqrt(z0 ** 2 - r_ ** 2) / r_, 'o', color=INK, ms=5)
    ax.set_ylim(-2, 10)
    ax.set_xlim(0, 8.5)
    ax.set_xlabel(r'$z = a\sqrt{2m(E+V_0)}/\hbar$')
    ax.set_title(r'finite square well, $z_0 = 8$: 6 bound states', fontsize=9)
    ax.legend(fontsize=7.5, loc='upper right')
    save('BST-2-wellgraph')


@fig('BST-3-nodes')
def bst_nodes():
    from scipy.linalg import eigh_tridiagonal
    N = 1500
    x = np.linspace(-3, 3, N)
    h = x[1] - x[0]
    V = np.where(np.abs(x) < 1, -32.0, 0.0)
    d = 1 / h ** 2 + V
    e = -0.5 / h ** 2 * np.ones(N - 1)
    w, v = eigh_tridiagonal(d, e, select='i', select_range=(0, 3))
    f, ax = plt.subplots(figsize=(5.4, 3.4))
    ax.plot(x, V, color=INK, lw=1.5)
    for k in range(4):
        psi = v[:, k] / np.max(np.abs(v[:, k])) * 1.4
        if psi[N // 2 + 10] < 0 and k % 2 == 0:
            psi = -psi
        ax.plot(x, w[k] + psi, color=[BLUE, GREEN, ORANGE, RED][k], lw=1.5)
        ax.axhline(w[k], color=GREY, lw=0.5, ls=':')
        ax.text(2.1, w[k] + 0.6, f'n = {k + 1}: {k} node' + ('s' if k != 1 else ''), fontsize=8)
    ax.set_xlabel('x')
    ax.set_ylabel('energy (and ψ, offset)')
    ax.set_ylim(-34, 4)
    save('BST-3-nodes')


@fig('BST-4-yukawa')
def bst_yukawa():
    from scipy.linalg import eigh_tridiagonal
    def E0(D, R=80, N=8000):
        r = np.linspace(R / N, R, N); hh = r[1] - r[0]
        Vv = -np.exp(-r / D) / r
        return eigh_tridiagonal(1 / hh ** 2 + Vv, -0.5 / hh ** 2 * np.ones(N - 1), select='i', select_range=(0, 0))[0][0]
    Ds = np.logspace(np.log10(0.86), 2, 40)
    Es = np.array([E0(D) for D in Ds])
    f, ax = plt.subplots(figsize=(5.2, 3.2))
    ax.semilogx(Ds, -Es / 0.5, color=BLUE, lw=2)
    ax.axvline(0.84, color=RED, ls='--', lw=1)
    ax.text(0.62, 0.55, 'no bound\nstate', color=RED, fontsize=8.5)
    ax.axhline(1, color=GREY, ls=':', lw=1)
    ax.text(12, 1.03, 'Coulomb limit (massless carrier)', fontsize=8, color=GREY)
    ax.set_xlabel(r'$D = \alpha\mu c^2 / (m_\chi c^2)$ (log scale)')
    ax.set_ylabel('binding energy / Coulomb value')
    ax.set_ylim(0, 1.15)
    ax.set_xlim(0.6, 100)
    save('BST-4-yukawa')


# ===================================================================== Breaking wave
def _kh(h, L0):
    from scipy.optimize import brentq
    k0 = 2 * np.pi / L0
    return brentq(lambda k: k * np.tanh(k * h) - k0, 1e-9, 50 * k0 / np.sqrt(np.tanh(k0 * h) + 1e-12) + 100)


@fig('BRW-1-iribarren')
def brw_irib():
    f, ax = plt.subplots(figsize=(6.0, 2.4))
    regs = [(0.05, 0.5, 'spilling', BLUE), (0.5, 3.3, 'plunging', GREEN), (3.3, 20, 'collapsing / surging', RED)]
    for a, b, lab, col in regs:
        ax.axvspan(a, b, color=col, alpha=0.18)
        ax.text(np.sqrt(a * b), 0.62, lab, ha='center', fontsize=9, color=col)
    ax.set_xscale('log')
    ax.set_xlim(0.05, 20)
    ax.set_ylim(0, 1)
    ax.set_yticks([])
    ax.set_xlabel(r'Iribarren number $\xi = \tan\alpha\,/\,\sqrt{H/L_0}$')
    for xi, lab in [(0.25, 'gentle beach\n(1:50), swell'), (1.25, 'steep beach\n(1:10), swell')]:
        ax.plot(xi, 0.3, 'v', color=INK)
        ax.text(xi, 0.08, lab, ha='center', fontsize=7.5)
    save('BRW-1-iribarren')


@fig('BRW-2-shoaling')
def brw_shoal():
    g, T, H0 = 9.81, 10.0, 1.0
    L0 = g * T ** 2 / (2 * np.pi)
    hs = np.logspace(np.log10(0.5), np.log10(100), 200)
    cg0 = g * T / (4 * np.pi)
    H = []
    for h in hs:
        k = _kh(h, L0)
        c = 2 * np.pi / T / k
        n = 0.5 * (1 + 2 * k * h / np.sinh(2 * k * h))
        H.append(H0 * np.sqrt(cg0 / (n * c)))
    H = np.array(H)
    f, ax = plt.subplots(figsize=(5.4, 3.3))
    ax.plot(hs, H, color=BLUE, lw=2, label='wave height, linear shoaling (T = 10 s, H₀ = 1 m)')
    ax.plot(hs, 0.78 * hs, color=RED, ls='--', lw=1.5, label='breaking limit H = 0.78 h')
    i = np.argmin(np.abs(H - 0.78 * hs))
    ax.plot(hs[i], H[i], 'o', color=INK)
    ax.text(hs[i] * 6, H[i] * 1.12, f'breaks at h ≈ {hs[i]:.1f} m, H ≈ {H[i]:.2f} m', fontsize=8)
    ax.set_xscale('log')
    ax.invert_xaxis()
    ax.set_xlabel('water depth h (m) — the wave moves to the right')
    ax.set_ylabel('wave height H (m)')
    ax.set_ylim(0.8, 2.0)
    ax.legend(fontsize=7.5, loc='upper left')
    save('BRW-2-shoaling')


@fig('BRW-3-miche')
def brw_miche():
    hL = np.logspace(-2, 0, 200)
    f, ax = plt.subplots(figsize=(5.2, 3.2))
    ax.loglog(hL, 0.142 * np.tanh(2 * np.pi * hL), color=BLUE, lw=2, label=r'Miche: $H/L = 0.142\tanh(2\pi h/L)$')
    ax.loglog(hL, 0.78 * hL, color=RED, ls='--', lw=1.3, label='McCowan: H = 0.78 h')
    ax.axhline(0.142, color=GREY, ls=':', lw=1)
    ax.text(0.012, 0.155, 'deep water: H/L = 1/7 (Stokes, 120° crest)', fontsize=8, color=GREY)
    ax.set_xlabel('relative depth h / L')
    ax.set_ylabel('maximum steepness H / L')
    ax.legend(fontsize=7.5, loc='lower right')
    ax.set_ylim(5e-3, 0.3)
    save('BRW-3-miche')


@fig('BRW-4-capillary')
def brw_cap():
    g, sig, rho = 9.81, 0.0728, 1000.0
    lam = np.logspace(-3, 0, 300)
    k = 2 * np.pi / lam
    f, ax = plt.subplots(figsize=(5.2, 3.2))
    ax.loglog(lam * 100, np.sqrt(g / k + sig * k / rho) * 100, color=BLUE, lw=2, label='gravity + surface tension')
    ax.loglog(lam * 100, np.sqrt(g / k) * 100, color=GREY, ls='--', lw=1, label='gravity only')
    ax.loglog(lam * 100, np.sqrt(sig * k / rho) * 100, color=GREEN, ls='--', lw=1, label='surface tension only')
    ax.plot(1.71, 23.1, 'o', color=RED)
    ax.text(3.0, 12, 'minimum: 23 cm/s\nat λ = 1.7 cm', fontsize=8, color=RED)
    ax.axvspan(0.1, 7, color=GREEN, alpha=0.07)
    ax.set_xlabel('wavelength (cm)')
    ax.set_ylabel('phase speed (cm/s)')
    ax.set_ylim(5, 200)
    ax.legend(fontsize=7.5, loc='upper center')
    save('BRW-4-capillary')


# ===================================================================== Caesium standard
@fig('CSS-1-breitrabi')
def css_br():
    dE = 9.192631770   # GHz
    I = 3.5
    gJ, gI = 2.00254, -0.00039885
    muB = 13.99624   # GHz per tesla
    B = np.linspace(0, 0.12, 400)   # tesla
    x = (gJ - gI) * muB * B / dE
    f, ax = plt.subplots(figsize=(5.4, 3.4))
    for F_ in (4, 3):
        for m in range(-F_, F_ + 1):
            sgn = 1 if F_ == 4 else -1
            if F_ == 4 and abs(m) == 4:
                E = dE * (2 * I) / (2 * (2 * I + 1)) + np.sign(m) * 0.5 * (gJ + 2 * I * gI) * muB * B if False else \
                    -dE / (2 * (2 * I + 1)) + gI * muB * m * B + 0.5 * dE * (1 + np.sign(m) * x)
            else:
                E = -dE / (2 * (2 * I + 1)) + gI * muB * m * B + sgn * 0.5 * dE * np.sqrt(1 + 4 * m * x / (2 * I + 1) + x ** 2)
            col = RED if m == 0 else (BLUE if F_ == 4 else GREEN)
            ax.plot(B * 1e3, E, color=col, lw=1.8 if m == 0 else 0.8)
    ax.annotate('', xy=(5, 4.6), xytext=(5, -4.6), arrowprops=dict(arrowstyle='<->', color=RED))
    ax.text(7, 0, 'clock transition\n(F=3, m=0) ↔ (F=4, m=0)\n9 192 631 770 Hz', color=RED, fontsize=8, va='center')
    ax.text(70, 5.9, 'F = 4', color=BLUE, fontsize=9)
    ax.text(70, -6.6, 'F = 3', color=GREEN, fontsize=9)
    ax.set_xlabel('magnetic field (mT)')
    ax.set_ylabel('energy / h (GHz)')
    ax.set_title('caesium-133 ground state 6²S₁/₂ (Breit–Rabi)', fontsize=9)
    save('CSS-1-breitrabi')


@fig('CSS-2-ramsey')
def css_ramsey():
    T, tau = 0.5, 0.01
    d = np.linspace(-6, 6, 3000)   # Hz detuning
    Om = np.pi / (2 * tau)
    W = np.sqrt(Om ** 2 + (2 * np.pi * d) ** 2)
    th = W * tau
    a = 2 * np.pi * d * T / 2
    # standard Ramsey transition probability for two pulses of length tau separated by T
    P = 4 * (Om / W) ** 2 * np.sin(th / 2) ** 2 * (np.cos(a) * np.cos(th / 2) - (2 * np.pi * d / W) * np.sin(a) * np.sin(th / 2)) ** 2
    f, ax = plt.subplots(figsize=(5.4, 3.0))
    ax.plot(d, P, color=BLUE, lw=1.6)
    ax.annotate('', xy=(-0.5, 0.5), xytext=(0.5, 0.5), arrowprops=dict(arrowstyle='<->', color=RED))
    ax.text(0.6, 0.45, '1/(2T) = 1 Hz\nfull width', color=RED, fontsize=8)
    ax.set_xlabel('detuning from 9 192 631 770 Hz (Hz)')
    ax.set_ylabel('transition probability')
    ax.set_title('Ramsey fringes, fountain with T = 0.5 s between passages', fontsize=9)
    save('CSS-2-ramsey')


@fig('CSS-3-fountain')
def css_fountain():
    g = 9.81
    t = np.linspace(0, 1.0, 200)
    z = 4.905 * t - 0.5 * g * t ** 2 + 0.0
    f, axs = plt.subplots(1, 2, figsize=(6.4, 3.2), gridspec_kw={'width_ratios': [1, 1.4]})
    ax = axs[0]
    ax.axis('off')
    ax.set_xlim(-1, 1); ax.set_ylim(-0.25, 1.45)
    ax.add_patch(Circle((0, 0), 0.12, fc=ORANGE, alpha=0.6))
    ax.text(0.2, -0.05, 'laser-cooled\natom ball', fontsize=7.5)
    ax.add_patch(Rectangle((-0.25, 0.3), 0.5, 0.12, fc='#dddddd', ec=INK))
    ax.text(0.3, 0.33, 'microwave\ncavity', fontsize=7.5)
    ax.annotate('', xy=(-0.05, 1.2), xytext=(-0.05, 0.15), arrowprops=dict(arrowstyle='->', color=BLUE))
    ax.annotate('', xy=(0.05, 0.15), xytext=(0.05, 1.2), arrowprops=dict(arrowstyle='->', color=GREEN))
    ax.text(-0.5, 1.28, 'apex ≈ 1.2 m above launch', fontsize=7.5)
    ax.add_patch(Rectangle((-0.35, -0.22), 0.7, 0.08, fc=RED, alpha=0.5))
    ax.text(0.4, -0.2, 'detection', fontsize=7.5)
    ax = axs[1]
    ax.plot(t, z, color=BLUE, lw=2)
    ax.axhspan(0.3, 0.42, color=GREY, alpha=0.3)
    ax.text(0.42, 0.18, 'cavity: first and second passage', fontsize=8)
    ax.set_xlabel('time after launch (s)')
    ax.set_ylabel('height (m)')
    ax.set_title(r'$h = gT^2/8$ for a total flight time $T$', fontsize=9)
    f.tight_layout()
    save('CSS-3-fountain')


@fig('CSS-4-accuracy')
def css_accuracy():
    yrs = [1955, 1960, 1970, 1980, 1990, 2000, 2010, 2020]
    cs = [1e-10, 1e-11, 1e-12, 1e-13, 1e-14, 1e-15, 3e-16, 2e-16]
    opt_y = [2000, 2005, 2010, 2015, 2020]
    opt = [1e-14, 1e-16, 1e-17, 2e-18, 1e-18]
    f, ax = plt.subplots(figsize=(5.2, 3.2))
    ax.semilogy(yrs, cs, 'o-', color=BLUE, label='caesium (beam, then fountain)')
    ax.semilogy(opt_y, opt, 's-', color=RED, label='optical clocks')
    ax.set_xlabel('year')
    ax.set_ylabel('fractional uncertainty (order of magnitude)')
    ax.legend(fontsize=8)
    ax.set_title('approximate trend', fontsize=9, color=GREY)
    save('CSS-4-accuracy')


# ===================================================================== Canonical ensemble
@fig('CEN-1-boltzmann')
def cen_boltz():
    n = np.arange(0, 8)
    f, ax = plt.subplots(figsize=(5.4, 3.2))
    for kT, col, off in [(0.5, BLUE, -0.27), (1.5, GREEN, 0), (4.0, RED, 0.27)]:
        w = np.exp(-n / kT)
        ax.bar(n + off, w / w.sum(), width=0.26, color=col, label=f'kT = {kT} ε')
    ax.set_xlabel('level n (energy n·ε)')
    ax.set_ylabel('probability P(n) = e^{−E/kT} / Z')
    ax.set_ylabel(r'probability $e^{-E_n/kT}/Z$')
    ax.legend(fontsize=8)
    save('CEN-1-boltzmann')


@fig('CEN-2-twolevel')
def cen_two():
    t = np.linspace(0.02, 3, 400)
    x = 1 / t
    E = 1 / (np.exp(x) + 1)
    C = x ** 2 * np.exp(x) / (np.exp(x) + 1) ** 2
    f, ax = plt.subplots(figsize=(5.2, 3.2))
    ax.plot(t, E, color=BLUE, lw=2, label=r'$\langle E\rangle/\varepsilon$')
    ax.plot(t, C, color=RED, lw=2, label=r'$C/k$ (Schottky anomaly)')
    i = np.argmax(C)
    ax.plot(t[i], C[i], 'o', color=RED)
    ax.text(t[i] + 0.08, C[i] + 0.02, f'peak at kT ≈ {t[i]:.2f} ε', fontsize=8, color=RED)
    ax.axhline(0.5, color=GREY, ls=':', lw=0.8)
    ax.set_xlabel(r'temperature $kT/\varepsilon$')
    ax.legend(fontsize=8)
    ax.set_title('two-level system (levels 0 and ε)', fontsize=9)
    save('CEN-2-twolevel')


@fig('CEN-3-fluct')
def cen_fluct():
    from scipy.stats import gamma
    f, ax = plt.subplots(figsize=(5.4, 3.2))
    x = np.linspace(0, 3, 1500)
    for N, col in [(1, GREY), (10, BLUE), (100, GREEN), (1000, RED)]:
        k = 1.5 * N
        pdf = gamma.pdf(x * k, k) * k
        ax.plot(x, pdf / pdf.max(), color=col, lw=1.6, label=f'N = {N}: relative width {1 / np.sqrt(k):.2f}')
    ax.set_xlabel(r'total energy / mean energy')
    ax.set_ylabel('probability density (scaled)')
    ax.set_title('energy distribution of N ideal-gas atoms in a heat bath', fontsize=9)
    ax.legend(fontsize=7.5)
    save('CEN-3-fluct')


@fig('CEN-4-oscillator')
def cen_osc():
    t = np.linspace(0.02, 2.5, 400)
    x = 1 / t
    C = x ** 2 * np.exp(x) / (np.exp(x) - 1) ** 2
    f, ax = plt.subplots(figsize=(5.2, 3.0))
    ax.plot(t, C, color=BLUE, lw=2, label='quantum oscillator (Einstein)')
    ax.axhline(1, color=GREY, ls='--', lw=1, label='classical: C = k (equipartition)')
    ax.set_xlabel(r'temperature $kT/\hbar\omega$')
    ax.set_ylabel('heat capacity C / k')
    ax.legend(fontsize=8, loc='lower right')
    save('CEN-4-oscillator')


# ===================================================================== Cathode
@fig('CAT-1-cells')
def cat_cells():
    f, axs = plt.subplots(1, 2, figsize=(6.8, 3.1))
    for ax, title, cat_x, plus_left in [(axs[0], 'galvanic cell (battery discharging)', 1.6, False),
                                         (axs[1], 'electrolytic cell (battery charging)', 1.6, True)]:
        ax.set_aspect('equal'); ax.axis('off')
        ax.set_xlim(-2.4, 2.4); ax.set_ylim(-1.6, 2.1)
        ax.add_patch(Rectangle((-2, -1.3), 4, 1.9, fc='#eef3f8', ec=INK))
        for x0, lab, col in [(-1.6, 'anode', BLUE), (1.6, 'cathode', RED)]:
            ax.add_patch(Rectangle((x0 - 0.15, -1.0), 0.3, 1.9, fc=col, alpha=0.7))
            ax.text(x0, -1.5, lab, ha='center', fontsize=8.5, color=col)
        ax.plot([-1.6, -1.6, 1.6, 1.6], [0.9, 1.6, 1.6, 0.9], color=INK, lw=1)
        if plus_left:
            ax.add_patch(Circle((0, 1.6), 0.22, fc='white', ec=INK))
            ax.text(0, 1.6, '=', ha='center', va='center', fontsize=9)
            ax.text(0, 1.95, 'external source', ha='center', fontsize=7.5)
            ax.text(-1.95, 1.0, '+', fontsize=12, color=BLUE)
            ax.text(1.8, 1.0, '−', fontsize=12, color=RED)
        else:
            ax.add_patch(Rectangle((-0.3, 1.45), 0.6, 0.3, fc='white', ec=INK))
            ax.text(0, 1.95, 'load', ha='center', fontsize=7.5)
            ax.text(-1.95, 1.0, '−', fontsize=12, color=BLUE)
            ax.text(1.8, 1.0, '+', fontsize=12, color=RED)
        ax.annotate('', xy=(-0.4, 1.6), xytext=(-0.9, 1.6), arrowprops=dict(arrowstyle='->', color=ORANGE))
        ax.annotate('', xy=(0.95, 1.6), xytext=(0.45, 1.6), arrowprops=dict(arrowstyle='->', color=ORANGE))
        ax.text(0.65, 1.3, 'e⁻', color=ORANGE, fontsize=8)
        for yy in (-0.6, 0.1):
            ax.annotate('', xy=(1.3, yy), xytext=(0.4, yy), arrowprops=dict(arrowstyle='->', color=RED))
            ax.annotate('', xy=(-1.3, yy - 0.25), xytext=(-0.4, yy - 0.25), arrowprops=dict(arrowstyle='->', color=BLUE))
        ax.text(0.5, 0.3, 'cations', fontsize=7.5, color=RED)
        ax.text(-1.2, -1.05, 'anions', fontsize=7.5, color=BLUE)
        ax.set_title(title, fontsize=9)
    save('CAT-1-cells')


@fig('CAT-2-richardson')
def cat_rich():
    k = 8.617333e-5
    T = np.linspace(700, 3000, 400)
    f, ax = plt.subplots(figsize=(5.4, 3.3))
    for lab, phi, A, col in [('tungsten (φ = 4.5 eV)', 4.54, 6.0e5, BLUE),
                             ('thoriated tungsten (φ ≈ 2.6 eV)', 2.63, 3.0e4, GREEN),
                             ('Ba/Sr oxide coating (φ ≈ 1.1 eV)', 1.1, 1.0e3, RED)]:
        J = A * T ** 2 * np.exp(-phi / (k * T))
        ax.semilogy(T, J / 1e4, color=col, lw=2, label=lab)
    ax.axhline(0.1, color=GREY, ls=':', lw=1)
    ax.text(720, 0.13, 'useful: ~0.1 A/cm²', fontsize=8, color=GREY)
    ax.set_xlabel('cathode temperature (K)')
    ax.set_ylabel('emission current density (A/cm²)')
    ax.set_ylim(1e-8, 1e3)
    ax.legend(fontsize=7.5, loc='lower right')
    ax.set_title(r'Richardson–Dushman: $J = AT^2e^{-\phi/kT}$ (typical A values)', fontsize=9)
    save('CAT-2-richardson')


@fig('CAT-3-diode')
def cat_diode():
    V = np.linspace(-6.5, 0.8, 600)
    I = 1e-3 * (np.exp(V / 0.05) - 1)
    I = np.clip(I, -5, 30)
    VZ = -5.1
    I = np.where(V < VZ, -2.0 * (VZ - V) / 0.05 * 0.5, I)
    f, ax = plt.subplots(figsize=(5.4, 3.2))
    ax.plot(V, I, color=BLUE, lw=2)
    ax.axhline(0, color=GREY, lw=0.6); ax.axvline(0, color=GREY, lw=0.6)
    ax.set_ylim(-12, 30)
    ax.text(0.05, 20, 'forward:\ncurrent flows\nout of the cathode', fontsize=8, color=BLUE)
    ax.text(-4.6, 4, 'reverse: blocked', fontsize=8)
    ax.text(-6.4, -10.5, 'Zener breakdown', fontsize=8, color=RED)
    ax.set_xlabel('voltage, anode minus cathode (V)')
    ax.set_ylabel('current (mA)')
    save('CAT-3-diode')


# ===================================================================== Celestial mechanics
@fig('CLM-1-kepler')
def clm_kepler():
    a, e = 1.0, 0.6
    b = a * np.sqrt(1 - e ** 2)
    E = np.linspace(0, 2 * np.pi, 400)
    x = a * (np.cos(E) - e)
    y = b * np.sin(E)
    ax = blank(5.6, 3.4)
    ax.plot(x, y, color=INK, lw=1.5)
    ax.plot(0, 0, 'o', color=ORANGE, ms=12)
    ax.text(0.03, -0.2, 'Sun (focus)', fontsize=8)
    # equal areas: two sectors with equal time
    def pos(M):
        from scipy.optimize import brentq
        Ee = brentq(lambda Z: Z - e * np.sin(Z) - M, M - 2, M + 2)
        return a * (np.cos(Ee) - e), b * np.sin(Ee)
    for M0, col in [(-0.25, BLUE), (np.pi - 0.25, GREEN)]:
        pts = [pos(M0 + t) for t in np.linspace(0, 0.5, 30)]
        poly = [(0, 0)] + pts
        ax.add_patch(Polygon(poly, fc=col, alpha=0.35, ec=col))
    ax.text(0.45, 0.1, 'equal\nareas', fontsize=8, color=BLUE)
    ax.text(-1.45, 0.42, 'equal times', fontsize=8, color=GREEN)
    ax.plot([a * (1 - e)], [0], 'o', color=BLUE, ms=4)
    ax.text(a * (1 - e) + 0.03, 0.03, 'perihelion', fontsize=8)
    ax.plot([-a * (1 + e)], [0], 'o', color=GREEN, ms=4)
    ax.text(-a * (1 + e) - 0.05, -0.12, 'aphelion', fontsize=8, ha='right')
    ax.set_xlim(-1.9, 0.9)
    ax.set_ylim(-0.95, 0.95)
    save('CLM-1-kepler')


@fig('CLM-2-lagrange')
def clm_lagrange():
    mu = 0.1
    x = np.linspace(-1.6, 1.6, 500)
    X, Y = np.meshgrid(x, x)
    r1 = np.sqrt((X + mu) ** 2 + Y ** 2)
    r2 = np.sqrt((X - 1 + mu) ** 2 + Y ** 2)
    Om = 0.5 * (X ** 2 + Y ** 2) + (1 - mu) / r1 + mu / r2
    f, ax = plt.subplots(figsize=(4.8, 4.4))
    levels = np.sort(np.concatenate([np.linspace(1.5, 2.2, 14), [1.69, 1.73, 1.79]]))
    ax.contour(X, Y, np.minimum(Om, 3), levels=levels, colors=GREY, linewidths=0.7)
    from scipy.optimize import brentq
    def dOm(xx):
        return xx - (1 - mu) * (xx + mu) / abs(xx + mu) ** 3 - mu * (xx - 1 + mu) / abs(xx - 1 + mu) ** 3
    L1 = brentq(dOm, -mu + 0.05, 1 - mu - 0.05)
    L2 = brentq(dOm, 1 - mu + 0.05, 2)
    L3 = brentq(dOm, -2, -mu - 0.05)
    pts = {'L1': (L1, 0), 'L2': (L2, 0), 'L3': (L3, 0), 'L4': (0.5 - mu, np.sqrt(3) / 2), 'L5': (0.5 - mu, -np.sqrt(3) / 2)}
    for k, (px, py) in pts.items():
        ax.plot(px, py, 'x' if k in ('L1', 'L2', 'L3') else 'o', color=RED, ms=8, mew=2)
        ax.text(px + 0.05, py + 0.07, k, color=RED, fontsize=9)
    ax.plot(-mu, 0, 'o', color=ORANGE, ms=14)
    ax.plot(1 - mu, 0, 'o', color=BLUE, ms=7)
    ax.set_aspect('equal')
    ax.set_title('Lagrange points, rotating frame, mass ratio 0.1\n(×: unstable; ●: stable if ratio < 0.0385)', fontsize=8.5)
    ax.set_xticks([]); ax.set_yticks([])
    save('CLM-2-lagrange')


@fig('CLM-3-mercury')
def clm_mercury():
    items = [('Venus', 277.4), ('Jupiter', 153.6), ('Earth', 90.0), ('other planets', 10.6), ('solar oblateness', 0.03),
             ('general relativity', 43.0)]
    f, ax = plt.subplots(figsize=(5.6, 3.0))
    left = 0
    cols = [BLUE, GREEN, ORANGE, GREY, GREY, RED]
    for (n, v), c in zip(items, cols):
        ax.barh(0, v, left=left, color=c, edgecolor='white')
        if v > 80:
            ax.text(left + v / 2, 0, f'{n}\n{v:g}″', ha='center', va='center', fontsize=7.5, color='white')
        left += v
    ax.annotate('general relativity: 43″', xy=(553, -0.3), xytext=(420, -0.75), fontsize=8, color=RED,
                arrowprops=dict(arrowstyle='->', color=RED))
    ax.barh(1, 574.1, color=INK)
    ax.text(287, 1, 'observed: 574″ per century (relative to the stars)', ha='center', va='center', color='white', fontsize=8)
    ax.set_yticks([0, 1]); ax.set_yticklabels(['computed', 'observed'])
    ax.set_xlabel('advance of Mercury\'s perihelion (arcseconds per century)')
    ax.set_xlim(0, 600)
    ax.set_ylim(-0.9, 1.5)
    save('CLM-3-mercury')


@fig('CLM-4-chaos')
def clm_chaos():
    from scipy.integrate import solve_ivp
    m = np.array([3.0, 4.0, 5.0])
    def rhs(t, y):
        r = y[:6].reshape(3, 2); v = y[6:].reshape(3, 2)
        a = np.zeros((3, 2))
        for i in range(3):
            for j in range(3):
                if i != j:
                    d = r[j] - r[i]
                    a[i] += m[j] * d / (np.dot(d, d) + 1e-6) ** 1.5
        return np.concatenate([v.ravel(), a.ravel()])
    y0 = np.array([1, 3, -2, -1, 1, -1, 0, 0, 0, 0, 0, 0], float)
    f, ax = plt.subplots(figsize=(5.2, 3.6))
    for dx, col, ls in [(0, BLUE, '-'), (1e-3, RED, '--')]:
        yy = y0.copy(); yy[0] += dx
        sol = solve_ivp(rhs, (0, 40), yy, rtol=1e-10, atol=1e-12, max_step=0.01)
        ax.plot(sol.y[0], sol.y[1], color=col, lw=0.8, ls=ls, label=f'body of mass 3, start shifted by {dx:g}')
    ax.plot(1, 3, 'o', color=INK)
    ax.set_aspect('equal')
    ax.legend(fontsize=7.5, loc='lower left')
    ax.set_title('three-body problem (Burrau, masses 3, 4, 5): t = 0 to 40', fontsize=9)
    ax.set_xticks([]); ax.set_yticks([])
    for sp in ax.spines.values():
        sp.set_visible(False)
    save('CLM-4-chaos')


# ===================================================================== Chiral media
@fig('CHM-1-helix')
def chm_helix():
    from mpl_toolkits.mplot3d import Axes3D  # noqa: F401
    z = np.linspace(0, 4 * np.pi, 300)
    f = plt.figure(figsize=(6.4, 3.0))
    for k, (sgn, title, col) in enumerate([(1, 'one handedness', BLUE), (-1, 'the other (mirror image)', RED)]):
        ax = f.add_subplot(1, 2, k + 1, projection='3d')
        ax.plot(z, np.cos(z), sgn * np.sin(z), color=col, lw=2)
        for zz in z[::12]:
            ax.plot([zz, zz], [0, np.cos(zz)], [0, sgn * np.sin(zz)], color=col, lw=0.5, alpha=0.6)
        ax.plot([0, 4 * np.pi], [0, 0], [0, 0], color=INK, lw=1)
        ax.set_title(title, fontsize=9)
        ax.set_xticks([]); ax.set_yticks([]); ax.set_zticks([])
        ax.set_xlabel('propagation', fontsize=8)
    save('CHM-1-helix')


@fig('CHM-2-rotation')
def chm_rotation():
    t = np.linspace(0, 2 * np.pi, 200)
    f, axs = plt.subplots(1, 3, figsize=(6.8, 2.5))
    titles = ['left circular', 'right circular', 'sum: linear,\nrotated by half the phase difference']
    dphi = np.radians(60)
    for ax, k in zip(axs, range(3)):
        ax.set_aspect('equal'); ax.axis('off'); ax.set_xlim(-2.3, 2.3); ax.set_ylim(-2.3, 2.3)
        if k < 2:
            ax.add_patch(Circle((0, 0), 1, fc='none', ec=[BLUE, RED][k], lw=1.5))
            ang = (dphi / 2 if k == 0 else -dphi / 2)
            arrow(ax, (0, 0), (np.cos(ang), np.sin(ang)), c=[BLUE, RED][k])
            ax.annotate('', xy=(np.cos(ang + 0.7) * 1.25, np.sin(ang + 0.7) * 1.25 * (1 if k == 0 else -1)),
                        xytext=(np.cos(ang) * 1.25, np.sin(ang) * 1.25), arrowprops=dict(arrowstyle='->', color=GREY,
                        connectionstyle='arc3,rad=0.3'))
        else:
            ax.plot([-2 * np.cos(np.pi / 2), 2 * np.cos(np.pi / 2)], [-2, 2], color=GREY, ls=':', lw=1)
            th = np.pi / 2 - dphi / 2
            ax.plot([-2 * np.cos(th), 2 * np.cos(th)], [-2 * np.sin(th), 2 * np.sin(th)], color=GREEN, lw=2.5)
            ax.text(0.2, 1.9, 'before', fontsize=7.5, color=GREY)
            ax.text(1.0, 1.3, 'after', fontsize=7.5, color=GREEN)
        ax.set_title(titles[k], fontsize=8)
    save('CHM-2-rotation')


@fig('CHM-3-quartz')
def chm_quartz():
    lam = np.array([404.7, 435.8, 486.1, 546.1, 589.3, 656.3])
    rho = np.array([48.9, 41.5, 32.8, 25.5, 21.7, 17.3])
    f, ax = plt.subplots(figsize=(5.2, 3.2))
    ax.plot(lam, rho, 'o', color=RED, label='quartz, measured (along the optic axis)')
    L = np.linspace(390, 700, 200)
    A = np.sum(rho / lam ** 2) / np.sum(1 / lam ** 4)
    ax.plot(L, A / L ** 2, color=BLUE, lw=1.5, label=r'Biot: $\rho \propto 1/\lambda^2$')
    ax.set_xlabel('wavelength (nm)')
    ax.set_ylabel('rotatory power (degrees per mm)')
    ax.legend(fontsize=8)
    save('CHM-3-quartz')


# ===================================================================== Chirality (general)
@fig('CHI-1-tetromino')
def chi_tetro():
    ax = blank(6.0, 2.6)
    shapes = {'S': [(1, 0), (2, 0), (0, 1), (1, 1)], 'L': [(0, 0), (1, 0), (2, 0), (2, 1)]}
    x0 = 0
    for name, cells in shapes.items():
        for mirror, col in [(False, BLUE), (True, RED)]:
            for (cx, cy) in cells:
                xx = (2 - cx) if mirror else cx
                ax.add_patch(Rectangle((x0 + xx * 0.5, cy * 0.5), 0.48, 0.48, fc=col, alpha=0.8))
            x0 += 1.9
        ax.plot([x0 - 2.08, x0 - 2.08], [-0.2, 1.2], color=GREY, ls='--', lw=1)
        x0 += 0.6
    ax.text(0.7, -0.45, 'S and its mirror image Z', fontsize=8.5)
    ax.text(5.1, -0.45, 'L and its mirror image J', fontsize=8.5)
    ax.text(3.0, 1.45, 'no rotation within the plane turns blue into red', ha='center', fontsize=8.5)
    ax.set_xlim(-0.3, 8.6)
    ax.set_ylim(-0.7, 1.7)
    save('CHI-1-tetromino')


@fig('CHI-2-molecule')
def chi_mol():
    ax = blank(5.8, 3.0)
    subs = [((0, 1.0), RED, 'a'), ((-0.85, -0.45), GREEN, 'b'), ((0.85, -0.45), ORANGE, 'c'), ((0.25, -0.15), BLUE, 'd')]
    for cx, sgn in [(-1.6, 1), (1.6, -1)]:
        for (dx, dy), col, lab in subs:
            ax.plot([cx, cx + sgn * dx], [0, dy], color=INK, lw=3 if lab == 'd' else 1.5)
            ax.add_patch(Circle((cx + sgn * dx, dy), 0.22, fc=col, ec=INK))
            ax.text(cx + sgn * dx, dy, lab, ha='center', va='center', fontsize=8, color='white')
        ax.add_patch(Circle((cx, 0), 0.18, fc=INK))
    ax.plot([0, 0], [-1.2, 1.4], color=GREY, ls='--')
    ax.text(0.05, 1.3, 'mirror', fontsize=8, color=GREY)
    ax.text(-1.6, -1.25, 'one enantiomer', ha='center', fontsize=8.5)
    ax.text(1.6, -1.25, 'the other', ha='center', fontsize=8.5)
    ax.text(0, -1.6, 'a carbon atom with four different groups (d points toward the viewer)', ha='center', fontsize=8)
    ax.set_xlim(-3, 3)
    ax.set_ylim(-1.8, 1.6)
    save('CHI-2-molecule')


@fig('CHI-3-pion')
def chi_pion():
    f, axs = plt.subplots(1, 2, figsize=(6.6, 2.8), gridspec_kw={'width_ratios': [1.1, 1]})
    ax = axs[0]
    ax.set_aspect('equal'); ax.axis('off'); ax.set_xlim(-2.4, 2.4); ax.set_ylim(-1.2, 1.4)
    ax.add_patch(Circle((0, 0), 0.2, fc=GREY))
    ax.text(0, -0.45, 'π⁺ (spin 0)', ha='center', fontsize=8)
    for sgn, lab, col in [(1, 'ν (left-handed)', BLUE), (-1, 'μ⁺ / e⁺', RED)]:
        arrow(ax, (sgn * 0.3, 0), (sgn * 1.4, 0), c=col)
        ax.text(sgn * 1.5, 0.3, lab, ha='center', fontsize=8, color=col)
        ax.annotate('', xy=(sgn * 1.2 - 0.4, 0.75), xytext=(sgn * 1.2 + 0.4, 0.75),
                    arrowprops=dict(arrowstyle='->', color=GREEN, lw=2))
    ax.text(0, 1.15, 'spins (green) must cancel:\nthe charged lepton is forced to the "wrong" helicity', ha='center', fontsize=7.5)
    ax = axs[1]
    ax.bar([0, 1], [1, 1.23e-4], color=[RED, BLUE])
    ax.set_yscale('log')
    ax.set_xticks([0, 1]); ax.set_xticklabels(['π⁺→μ⁺ν', 'π⁺→e⁺ν'])
    ax.set_ylabel('branching ratio')
    ax.text(1, 3e-4, '1.23 × 10⁻⁴', ha='center', fontsize=8)
    ax.set_ylim(1e-5, 3)
    f.tight_layout()
    save('CHI-3-pion')


# ===================================================================== Classical limit
@fig('CLL-1-oscillator')
def cll_osc():
    from scipy.special import eval_hermite, gammaln
    n = 30
    x = np.linspace(-9, 9, 3000)
    lognorm = -0.5 * (n * np.log(2) + gammaln(n + 1) + 0.5 * np.log(np.pi))
    psi = np.exp(lognorm - x ** 2 / 2) * eval_hermite(n, x)
    A = np.sqrt(2 * n + 1)
    f, ax = plt.subplots(figsize=(5.6, 3.2))
    ax.plot(x, psi ** 2, color=BLUE, lw=1, label=r'quantum: $|\psi_{30}(x)|^2$')
    xc = np.linspace(-A + 1e-3, A - 1e-3, 1000)
    ax.plot(xc, 1 / (np.pi * np.sqrt(A ** 2 - xc ** 2)), color=RED, lw=2, label=r'classical: $1/(\pi\sqrt{A^2-x^2})$')
    ax.set_ylim(0, 0.3)
    ax.set_xlabel(r'position (units of $\sqrt{\hbar/m\omega}$)')
    ax.set_ylabel('probability density')
    ax.legend(fontsize=8)
    ax.set_title('harmonic oscillator, n = 30', fontsize=9)
    save('CLL-1-oscillator')


@fig('CLL-2-spreading')
def cll_spread():
    hbar = 1.054571817e-34
    t = np.logspace(-18, 17, 400)
    f, ax = plt.subplots(figsize=(5.6, 3.2))
    for lab, m, s0, col in [('electron, σ₀ = 0.1 nm', 9.109e-31, 1e-10, BLUE),
                             ('C₆₀ molecule, σ₀ = 1 nm', 1.2e-24, 1e-9, GREEN),
                             ('dust grain 1 μg, σ₀ = 1 μm', 1e-9, 1e-6, RED)]:
        sig = s0 * np.sqrt(1 + (hbar * t / (2 * m * s0 ** 2)) ** 2)
        ax.loglog(t, sig / s0, color=col, lw=2, label=lab)
    ax.axhline(2, color=GREY, ls=':', lw=1)
    ax.axvline(3.15e7, color=GREY, ls=':', lw=0.8)
    ax.text(4e7, 1e5, '1 year', fontsize=8, color=GREY)
    ax.set_xlabel('time (s)')
    ax.set_ylabel('width / initial width')
    ax.set_ylim(0.8, 1e8)
    ax.legend(fontsize=7.5, loc='upper left')
    ax.set_title('free spreading of a Gaussian wave packet', fontsize=9)
    save('CLL-2-spreading')


@fig('CLL-3-paths')
def cll_paths():
    a = np.linspace(-3, 3, 2000)
    f, axs = plt.subplots(1, 2, figsize=(6.4, 2.9))
    for hb, col in [(1.0, BLUE), (0.05, RED)]:
        axs[0].plot(a, np.cos(a ** 2 / hb), color=col, lw=0.8, label=f'ħ/S = {hb}')
    axs[0].set_xlabel('deviation of the path from the classical one')
    axs[0].set_ylabel(r'Re $e^{iS/\hbar}$')
    axs[0].legend(fontsize=7.5, loc='lower left')
    z = np.cumsum(np.exp(1j * a ** 2 / 0.05)) * (a[1] - a[0])
    axs[1].plot(z.real, z.imag, color=RED, lw=1)
    axs[1].set_aspect('equal')
    axs[1].set_title('running sum of the phases (ħ/S = 0.05):\nonly paths near the classical one add up', fontsize=8)
    axs[1].set_xticks([]); axs[1].set_yticks([])
    f.tight_layout()
    save('CLL-3-paths')


# ===================================================================== Classical unified field theories
@fig('CUF-1-timeline')
def cuf_timeline():
    ev = [('1912', 'Mie: field theory\nof matter'), ('1915', 'Einstein:\ngeneral relativity'),
          ('1918', 'Weyl: gauge\n(length) geometry'), ('1921', 'Kaluza: fifth\ndimension'),
          ('1921', 'Eddington: affine\nconnection'), ('1926', 'Klein: compact\nfifth dimension'),
          ('1928', 'Einstein: distant\nparallelism'), ('1938', 'Einstein–Infeld–\nHoffmann'),
          ('1945–55', 'Einstein: non-\nsymmetric field'), ('1940–51', 'Schrödinger:\npure affine')]
    f, ax = plt.subplots(figsize=(7.2, 2.4))
    ax.axis('off')
    ax.plot([-0.4, len(ev) - 0.6], [0, 0], color=INK, lw=1.5)
    for k, (yr, lab) in enumerate(ev):
        side = 1 if k % 2 == 0 else -1
        col = GREY if 'general relativity' in lab else BLUE
        ax.plot(k, 0, 'o', color=col, ms=5)
        ax.text(k, -0.16 * side, yr, ha='center', va='top' if side > 0 else 'bottom', fontsize=7, color=GREY)
        ax.text(k, 0.2 * side, lab, ha='center', va='bottom' if side > 0 else 'top', fontsize=7, color=col)
    ax.set_xlim(-0.6, len(ev) - 0.4)
    ax.set_ylim(-1.0, 1.0)
    save('CUF-1-timeline')


@fig('CUF-2-cylinder')
def cuf_cyl():
    from mpl_toolkits.mplot3d import Axes3D  # noqa: F401
    f = plt.figure(figsize=(5.2, 3.2))
    ax = f.add_subplot(111, projection='3d')
    th = np.linspace(0, 2 * np.pi, 60)
    xx = np.linspace(0, 10, 30)
    T, X = np.meshgrid(th, xx)
    ax.plot_surface(X, 0.6 * np.cos(T), 0.6 * np.sin(T), color=BLUE, alpha=0.25, linewidth=0)
    for x0 in (2, 5, 8):
        ax.plot(np.full_like(th, x0), 0.6 * np.cos(th), 0.6 * np.sin(th), color=RED, lw=1.5)
    ax.text(5, 0, -1.6, 'ordinary space-time (along the cylinder)', fontsize=8, ha='center')
    ax.text(5, 0, 1.2, 'tiny circle at every point: the fifth dimension', fontsize=8, color=RED, ha='center')
    ax.set_box_aspect((5, 1, 1))
    ax.set_axis_off()
    ax.view_init(18, -60)
    save('CUF-2-cylinder')


@fig('CUF-3-strength')
def cuf_strength():
    f, ax = plt.subplots(figsize=(5.2, 2.8))
    vals = [('electric force', 2.27e39), ('gravitational force', 1.0)]
    ax.barh([1, 0], [v for _, v in vals], color=[ORANGE, BLUE])
    ax.set_xscale('log')
    ax.set_yticks([1, 0]); ax.set_yticklabels([n for n, _ in vals])
    ax.set_xlabel('relative strength between a proton and an electron (log scale)')
    ax.text(2e39, 1, '2.3 × 10³⁹', va='center', ha='right', color='white', fontsize=9)
    ax.set_xlim(0.1, 1e41)
    save('CUF-3-strength')


# ===================================================================== Closed system
@fig('CLS-1-types')
def cls_types():
    f, axs = plt.subplots(1, 3, figsize=(7.0, 2.6))
    specs = [('open system', True, True), ('closed system', False, True), ('isolated system', False, False)]
    for ax, (title, mass, energy) in zip(axs, specs):
        ax.set_aspect('equal'); ax.axis('off'); ax.set_xlim(-2, 2); ax.set_ylim(-1.7, 1.7)
        ax.add_patch(Rectangle((-0.8, -0.8), 1.6, 1.6, fc='#eef3f8', ec=INK, lw=2 if not energy else 1.5,
                               ls='-' if mass is False else '--'))
        if mass:
            ax.annotate('', xy=(-0.85, 0.4), xytext=(-1.8, 0.4), arrowprops=dict(arrowstyle='->', color=GREEN, lw=2))
            ax.text(-1.9, 0.6, 'matter', fontsize=7.5, color=GREEN)
        if energy:
            ax.annotate('', xy=(1.8, 0.4), xytext=(0.85, 0.4), arrowprops=dict(arrowstyle='<->', color=RED, lw=2))
            ax.text(1.0, 0.6, 'heat', fontsize=7.5, color=RED)
            ax.annotate('', xy=(1.8, -0.4), xytext=(0.85, -0.4), arrowprops=dict(arrowstyle='<->', color=ORANGE, lw=2))
            ax.text(1.0, -0.75, 'work', fontsize=7.5, color=ORANGE)
        ax.set_title(title, fontsize=9)
    save('CLS-1-types')


@fig('CLS-2-isothermal')
def cls_iso():
    R, T, n = 8.314, 300, 1
    V = np.linspace(0.012, 0.05, 300)
    P = n * R * T / V
    f, ax = plt.subplots(figsize=(5.2, 3.2))
    ax.plot(V * 1000, P / 1000, color=BLUE, lw=2)
    m = (V >= 0.0249) & (V <= 0.0499)
    ax.fill_between(V[m] * 1000, P[m] / 1000, color=BLUE, alpha=0.2)
    ax.text(31, 40, r'$W = nRT\ln(V_2/V_1)$' + '\n≈ 1.73 kJ', fontsize=9)
    ax.set_xlabel('volume (litres)')
    ax.set_ylabel('pressure (kPa)')
    ax.set_title('1 mol of ideal gas in a sealed cylinder, 300 K: volume doubles', fontsize=8.5)
    save('CLS-2-isothermal')


# ===================================================================== Cockcroft–Walton generator
@fig('CWG-1-ladder')
def cwg_ladder():
    ax = blank(6.4, 3.4)
    N = 3
    dx = 1.6
    def cap(x0, y0, x1, y1, lab):
        mx, my = (x0 + x1) / 2, (y0 + y1) / 2
        ax.plot([x0, mx - 0.12], [y0, my], color=INK, lw=1.2)
        ax.plot([mx + 0.12, x1], [my, y1], color=INK, lw=1.2)
        ax.plot([mx - 0.12, mx - 0.12], [my - 0.2, my + 0.2], color=BLUE, lw=2.5)
        ax.plot([mx + 0.12, mx + 0.12], [my - 0.2, my + 0.2], color=BLUE, lw=2.5)
        ax.text(mx, my + 0.3, lab, ha='center', fontsize=8, color=BLUE)
    def diode(x0, y0, x1, y1, lab):
        mx, my = (x0 + x1) / 2, (y0 + y1) / 2
        ax.plot([x0, x1], [y0, y1], color=INK, lw=1.2)
        ang = np.arctan2(y1 - y0, x1 - x0)
        tri = np.array([[-0.15, -0.15], [-0.15, 0.15], [0.15, 0]])
        R = np.array([[np.cos(ang), -np.sin(ang)], [np.sin(ang), np.cos(ang)]])
        pts = tri @ R.T + [mx, my]
        ax.add_patch(Polygon(pts, fc=RED, ec=RED))
        ax.text(mx + 0.2, my, lab, fontsize=8, color=RED)
    ytop, ybot = 1.5, 0.0
    for k in range(N):
        x = k * dx
        cap(x, ytop, x + dx, ytop, f'C{2 * k + 1}')
        cap(x, ybot, x + dx, ybot, f'C{2 * k + 2}')
        diode(x, ybot, x, ytop, f'D{2 * k + 1}') if False else None
        diode(x, ybot, x + dx, ytop, f'D{2 * k + 2}')
        diode(x + dx, ytop, x + dx, ybot, f'D{2 * k + 3}') if k < N - 1 else None
    diode(0, ybot, 0, ytop, 'D1')
    ax.add_patch(Circle((-0.9, 0.75), 0.3, fc='white', ec=INK))
    ax.text(-0.9, 0.75, '~', ha='center', va='center', fontsize=14)
    ax.plot([-0.9, -0.9, 0], [1.05, ytop, ytop], color=INK, lw=1.2)
    ax.plot([-0.9, -0.9, 0], [0.45, ybot, ybot], color=INK, lw=1.2)
    ax.text(-1.4, 0.75, r'$V_p$', fontsize=10)
    ax.text(N * dx + 0.1, ybot - 0.1, r'output $V_o = 2NV_p$', fontsize=9, color=GREEN, va='top')
    ax.plot([0], [ybot], 'o', color=INK)
    ax.text(-0.1, -0.35, 'ground', fontsize=7.5, ha='center')
    ax.set_xlim(-1.8, N * dx + 1.6)
    ax.set_ylim(-0.8, 2.2)
    save('CWG-1-ladder')


@fig('CWG-2-load')
def cwg_load():
    N = np.arange(1, 31)
    Vp, I, f_, C = 10e3, 5e-3, 1e3, 1e-7
    k = I / (f_ * C)
    drop = k * (2 * N ** 3 / 3 + N ** 2 / 2 - N / 6)
    ripple = k * N * (N + 1) / 2
    f, axs = plt.subplots(1, 2, figsize=(6.6, 3.0))
    axs[0].plot(N, 2 * N * Vp / 1e3, color=GREY, ls='--', label='no load: 2NV_p')
    axs[0].plot(N, (2 * N * Vp - drop) / 1e3, color=BLUE, lw=2, label='with 5 mA load')
    i = np.argmax(2 * N * Vp - drop)
    axs[0].plot(N[i], (2 * N[i] * Vp - drop[i]) / 1e3, 'o', color=RED)
    axs[0].text(N[i] + 1, (2 * N[i] * Vp - drop[i]) / 1e3, f'best: N = {N[i]}', fontsize=8, color=RED)
    axs[0].set_xlabel('number of stages N')
    axs[0].set_ylabel('output voltage (kV)')
    axs[0].legend(fontsize=7.5)
    axs[0].set_ylim(0, 620)
    axs[1].plot(N, ripple / 1e3, color=ORANGE, lw=2)
    axs[1].set_xlabel('number of stages N')
    axs[1].set_ylabel('ripple (kV peak-to-peak)')
    f.suptitle('Vp = 10 kV, f = 1 kHz, C = 0.1 μF per capacitor', fontsize=8.5)
    f.tight_layout()
    save('CWG-2-load')


@fig('CWG-3-reaction')
def cwg_reaction():
    f, ax = plt.subplots(figsize=(4.8, 3.0))
    ax.hlines(8.023829, 0, 1, color=BLUE, lw=3)
    ax.hlines(8.005206, 2, 3, color=RED, lw=3)
    ax.text(0.5, 8.0255, 'p + ⁷Li\n8.02383 u', ha='center', fontsize=8.5)
    ax.text(2.5, 8.0068, '2 ⁴He\n8.00521 u', ha='center', fontsize=8.5)
    ax.annotate('', xy=(1.5, 8.005206), xytext=(1.5, 8.023829), arrowprops=dict(arrowstyle='<->', color=GREEN))
    ax.text(1.55, 8.0145, 'Q = 17.35 MeV\n(0.01862 u)', fontsize=8.5, color=GREEN)
    ax.set_xlim(-0.2, 3.2)
    ax.set_ylim(8.0, 8.03)
    ax.set_xticks([])
    ax.set_ylabel('total atomic mass (u)')
    ax.set_title('the first reaction from an accelerator (1932)', fontsize=9)
    save('CWG-3-reaction')


# ===================================================================== Computational fluid dynamics
@fig('CFD-1-hierarchy')
def cfd_hier():
    ax = blank(6.8, 3.6)
    boxes = {'NS': (0, 2.2, 'compressible\nNavier–Stokes'), 'INS': (-2.6, 1.0, 'incompressible\nNavier–Stokes'),
             'EU': (0, 1.0, 'Euler\n(no viscosity)'), 'RANS': (2.6, 1.0, 'RANS / LES\n(turbulence models)'),
             'ST': (-3.4, -0.3, 'Stokes\n(Re ≪ 1)'), 'BL': (-1.7, -0.3, 'boundary\nlayer'),
             'FP': (0, -0.3, 'full potential\n(no vorticity)'), 'LEE': (1.8, -0.3, 'linearized Euler\n(acoustics)'),
             'LP': (0, -1.5, 'linear potential\n(panel methods)'), 'WE': (1.8, -1.5, 'wave\nequation')}
    for k, (x, y, lab) in boxes.items():
        ax.add_patch(Rectangle((x - 0.75, y - 0.32), 1.5, 0.64, fc='#eef3f8', ec=INK))
        ax.text(x, y, lab, ha='center', va='center', fontsize=7)
    for a, b in [('NS', 'INS'), ('NS', 'EU'), ('NS', 'RANS'), ('INS', 'ST'), ('INS', 'BL'), ('EU', 'FP'),
                 ('EU', 'LEE'), ('FP', 'LP'), ('LEE', 'WE')]:
        xa, ya, _ = boxes[a]; xb, yb, _ = boxes[b]
        ax.annotate('', xy=(xb, yb + 0.33), xytext=(xa, ya - 0.33), arrowprops=dict(arrowstyle='->', color=GREY))
    ax.text(3.6, 2.2, 'more physics,\nmore cost', fontsize=7.5, color=RED, ha='center')
    ax.text(3.6, -1.5, 'simpler,\ncheaper', fontsize=7.5, color=GREEN, ha='center')
    ax.set_xlim(-4.4, 4.4)
    ax.set_ylim(-2.0, 2.7)
    save('CFD-1-hierarchy')


@fig('CFD-2-advection')
def cfd_adv():
    N, L = 200, 1.0
    dx = L / N
    x = np.arange(N) * dx
    u0 = np.where((x > 0.1) & (x < 0.3), 1.0, 0.0)
    nu = 0.5
    steps = int(0.5 / (nu * dx))
    up = u0.copy(); lw = u0.copy()
    for _ in range(steps):
        up = up - nu * (up - np.roll(up, 1))
        lw = lw - 0.5 * nu * (np.roll(lw, -1) - np.roll(lw, 1)) + 0.5 * nu ** 2 * (np.roll(lw, -1) - 2 * lw + np.roll(lw, 1))
    exact = np.roll(u0, int(round(0.5 / dx)))
    f, ax = plt.subplots(figsize=(5.6, 3.2))
    ax.plot(x, exact, color=INK, lw=1.5, label='exact (shifted pulse)')
    ax.plot(x, up, color=BLUE, lw=1.8, label='first-order upwind: smeared')
    ax.plot(x, lw, color=RED, lw=1.2, label='Lax–Wendroff: oscillations')
    ax.set_xlabel('x')
    ax.set_ylabel('u')
    ax.set_title(r'advection $u_t + a u_x = 0$, Courant number 0.5', fontsize=9)
    ax.legend(fontsize=7.5)
    save('CFD-2-advection')


@fig('CFD-3-stability')
def cfd_stab():
    N = 41
    x = np.linspace(0, 1, N)
    f, axs = plt.subplots(1, 2, figsize=(6.6, 2.9))
    for ax, r, col in [(axs[0], 0.45, BLUE), (axs[1], 0.55, RED)]:
        u = np.sin(np.pi * x) + 1e-4 * np.sin(39 * np.pi * x)
        for step in range(51):
            if step in (0, 25, 50):
                ax.plot(x, u, color=col, lw=1, alpha=0.4 + 0.3 * (step // 25), label=f'step {step}')
            u[1:-1] = u[1:-1] + r * (u[2:] - 2 * u[1:-1] + u[:-2])
        ax.set_title(f'r = αΔt/Δx² = {r}: ' + ('stable' if r <= 0.5 else 'unstable'), fontsize=9)
        ax.set_xlabel('x')
        ax.set_ylim(-1.2, 1.2)
    axs[0].set_ylabel('temperature')
    axs[1].legend(fontsize=7)
    f.tight_layout()
    save('CFD-3-stability')


@fig('CFD-4-dns')
def cfd_dns():
    Re = np.logspace(3, 9, 50)
    f, ax = plt.subplots(figsize=(5.4, 3.2))
    ax.loglog(Re, Re ** 2.25, color=BLUE, lw=2, label=r'grid points $\sim Re^{9/4}$')
    ax.loglog(Re, Re ** 3, color=RED, lw=2, label=r'total work $\sim Re^3$')
    for r_, lab in [(1e4, 'pipe flow'), (1e6, 'car'), (1e8, 'airliner wing')]:
        ax.axvline(r_, color=GREY, ls=':', lw=0.8)
        ax.text(r_ * 1.2, 1e5, lab, fontsize=8, rotation=90, color=GREY)
    ax.set_xlabel('Reynolds number')
    ax.set_ylabel('cost of direct numerical simulation')
    ax.legend(fontsize=8)
    save('CFD-4-dns')


# ===================================================================== Conformal field theory
@fig('CFT-1-conformal-map')
def cft_map():
    f, axs = plt.subplots(1, 2, figsize=(6.6, 3.2))
    t = np.linspace(0.05, 1.5, 300)
    for a in np.linspace(0.2, 1.4, 7):
        for ax, F, ttl in [(axs[0], lambda z: z, r'grid in $z$'), (axs[1], lambda z: z ** 2, r'image under $w = z^2$')]:
            w1 = F(a + 1j * t); w2 = F(t + 1j * a)
            ax.plot(w1.real, w1.imag, color=BLUE, lw=0.9)
            ax.plot(w2.real, w2.imag, color=RED, lw=0.9)
            ax.set_title(ttl, fontsize=9)
    for ax in axs:
        ax.set_aspect('equal')
        ax.set_xticks([]); ax.set_yticks([])
    axs[1].set_xlabel('curves still meet at right angles', fontsize=8)
    f.tight_layout()
    save('CFT-1-conformal-map')


@fig('CFT-2-minimal-models')
def cft_mm():
    m = np.arange(3, 16)
    c = 1 - 6 / (m * (m + 1))
    f, ax = plt.subplots(figsize=(5.4, 3.2))
    ax.plot(m, c, 'o', color=BLUE)
    ax.axhline(1, color=GREY, ls='--', lw=0.8)
    ax.text(14.6, 1.01, 'c = 1', fontsize=8, color=GREY, ha='right', va='bottom')
    for mm, lab in [(3, 'Ising  c = 1/2'), (4, 'tricritical Ising  7/10'), (5, '3-state Potts  4/5')]:
        cc = 1 - 6 / (mm * (mm + 1))
        ax.annotate(lab, (mm, cc), xytext=(mm + 1.2, cc - 0.08), fontsize=8, arrowprops=dict(arrowstyle='-', color=GREY))
    ax.set_xlabel('m')
    ax.set_ylabel('central charge c')
    ax.set_title(r'unitary minimal models: $c = 1 - 6/(m(m+1))$', fontsize=9)
    ax.set_ylim(0.4, 1.08)
    save('CFT-2-minimal-models')


@fig('CFT-3-crossing')
def cft_cross():
    ax = blank(6.4, 2.4)
    def chan(x0, horiz, lab):
        pts = {1: (x0 - 0.9, 0.7), 2: (x0 - 0.9, -0.7), 3: (x0 + 0.9, 0.7), 4: (x0 + 0.9, -0.7)}
        for k, (x, y) in pts.items():
            ax.text(x + (-0.18 if x < x0 else 0.18), y, str(k), ha='center', va='center', fontsize=9)
        if horiz:
            ax.plot([pts[1][0], x0 - 0.4, pts[2][0]], [pts[1][1], 0, pts[2][1]], color=INK)
            ax.plot([pts[3][0], x0 + 0.4, pts[4][0]], [pts[3][1], 0, pts[4][1]], color=INK)
            ax.plot([x0 - 0.4, x0 + 0.4], [0, 0], color=RED, lw=2)
            ax.text(x0, 0.15, r'$O_p$', color=RED, ha='center', fontsize=9)
        else:
            ax.plot([pts[1][0], x0, pts[3][0]], [pts[1][1], 0.35, pts[3][1]], color=INK)
            ax.plot([pts[2][0], x0, pts[4][0]], [pts[2][1], -0.35, pts[4][1]], color=INK)
            ax.plot([x0, x0], [0.35, -0.35], color=RED, lw=2)
            ax.text(x0 + 0.12, 0, r'$O_p$', color=RED, fontsize=9, va='center')
        ax.text(x0, -1.05, lab, ha='center', fontsize=8.5)
    chan(-1.8, True, r'$\sum_p C_{12p}C_{p34}\,G_p^{(s)}$  (s-channel)')
    ax.text(0, 0, '=', fontsize=18, ha='center', va='center')
    chan(1.8, False, r'$\sum_p C_{13p}C_{p24}\,G_p^{(t)}$  (other channel)')
    ax.set_xlim(-3.2, 3.2)
    ax.set_ylim(-1.3, 1.0)
    save('CFT-3-crossing')


@fig('CFT-4-two-point')
def cft_2pt():
    r = np.logspace(-1, 1, 100)
    f, ax = plt.subplots(figsize=(5.2, 3.2))
    for D, col, lab in [(0.125, BLUE, r'Ising spin $\sigma$, $\Delta = 1/8$'), (1.0, GREEN, r'Ising energy $\varepsilon$, $\Delta = 1$'),
                        (0.518, ORANGE, r'3D Ising $\sigma$, $\Delta \approx 0.518$')]:
        ax.loglog(r, r ** (-2 * D), color=col, lw=2, label=lab)
    ax.set_xlabel(r'distance $|x_1 - x_2|$')
    ax.set_ylabel(r'$\langle O(x_1)O(x_2)\rangle$')
    ax.set_title(r'two-point function $1/|x_{12}|^{2\Delta}$: a straight line on log-log axes', fontsize=9)
    ax.legend(fontsize=7.5)
    save('CFT-4-two-point')


# ===================================================================== Constant of motion
@fig('COM-1-pendulum')
def com_pend():
    th = np.linspace(-2 * np.pi, 2 * np.pi, 400)
    p_ = np.linspace(-3, 3, 300)
    T, P = np.meshgrid(th, p_)
    E = 0.5 * P ** 2 - np.cos(T)
    f, ax = plt.subplots(figsize=(5.8, 3.2))
    ax.contour(T, P, E, levels=[-0.9, -0.6, -0.2, 0.3, 0.7, 1.4, 2.2, 3.2], colors=BLUE, linewidths=0.9, linestyles='solid')
    ax.contour(T, P, E, levels=[1.0], colors=RED, linewidths=1.6)
    ax.set_xlabel(r'angle $\theta$')
    ax.set_ylabel(r'momentum $p$')
    ax.set_title(r'pendulum: every trajectory is a level curve of $E = p^2/2 - \cos\theta$', fontsize=9)
    ax.text(0, 0.15, 'oscillation', ha='center', fontsize=8)
    ax.text(0, 2.55, 'rotation', ha='center', fontsize=8)
    ax.text(-3.14, -2.75, 'separatrix (E = 1)', color=RED, fontsize=8, ha='center', bbox=dict(fc='white', ec='none', pad=1))
    save('COM-1-pendulum')


@fig('COM-2-poinsot')
def com_poinsot():
    from mpl_toolkits.mplot3d import Axes3D  # noqa
    I = np.array([1.0, 2.0, 3.0])
    f = plt.figure(figsize=(4.6, 4.2))
    ax = f.add_subplot(111, projection='3d')
    u, v = np.mgrid[0:2 * np.pi:40j, 0:np.pi:20j]
    ax.plot_wireframe(np.cos(u) * np.sin(v), np.sin(u) * np.sin(v), np.cos(v), color=GREY, lw=0.3, alpha=0.4)
    ph = np.linspace(0, 2 * np.pi, 400)
    for x0 in [0.3, 0.6, 0.85, 0.99]:
        for sgn in (1, -1):
            # orbits around L1 axis (smallest I): level sets near x = ±1
            a = np.sqrt(1 - x0 ** 2)
            # solve E constant: start (x0, a, 0) -> integrate Euler equations
            L = np.array([sgn * x0, a, 0.0]); pts = []
            for _ in range(16000):
                w = L / I
                k1 = np.cross(L, w)
                L2 = L + 0.005 * k1; w2 = L2 / I
                L = L + 0.0025 * (k1 + np.cross(L2, w2)); L /= np.linalg.norm(L)
                pts.append(L.copy())
            pts = np.array(pts)
            ax.plot(pts[:, 0], pts[:, 1], pts[:, 2], color=BLUE, lw=1)
    for z0 in [0.4, 0.75, 0.95]:
        for sgn in (1, -1):
            L = np.array([np.sqrt(1 - z0 ** 2), 0.0, sgn * z0]); pts = []
            for _ in range(16000):
                w = L / I
                k1 = np.cross(L, w)
                L2 = L + 0.005 * k1; w2 = L2 / I
                L = L + 0.0025 * (k1 + np.cross(L2, w2)); L /= np.linalg.norm(L)
                pts.append(L.copy())
            pts = np.array(pts)
            ax.plot(pts[:, 0], pts[:, 1], pts[:, 2], color=GREEN, lw=1)
    ax.set_xlabel(r'$L_1$'); ax.set_ylabel(r'$L_2$'); ax.set_zlabel(r'$L_3$')
    ax.set_title('angular momentum in the body frame:\nsphere |L| = const meets energy ellipsoids', fontsize=8.5)
    ax.set_box_aspect((1, 1, 1))
    save('COM-2-poinsot')


@fig('COM-3-lrl')
def com_lrl():
    ax = blank(5.6, 3.6)
    e, a = 0.6, 1.0
    b = a * np.sqrt(1 - e ** 2)
    t = np.linspace(0, 2 * np.pi, 400)
    ax.plot(a * np.cos(t) - a * e, b * np.sin(t), color=INK, lw=1.2)
    ax.plot(0, 0, 'o', color=ORANGE, ms=10)
    # A = p x L - mk r_hat, with m = k = 1; A = e along +x
    for E_ in [0.0, 1.3, 2.4, 3.6, 5.0]:
        x, y = a * np.cos(E_) - a * e, b * np.sin(E_)
        r = np.hypot(x, y)
        # velocity from vis-viva direction: derivative wrt eccentric anomaly scaled
        vx, vy = -a * np.sin(E_), b * np.cos(E_)
        sp = np.sqrt(2 / r - 1 / a); n = np.hypot(vx, vy); vx, vy = vx / n * sp, vy / n * sp
        Lz = x * vy - y * vx
        px, py = vy * Lz, -vx * Lz          # p x L
        rx, ry = -x / r, -y / r              # -r_hat
        arrow(ax, (x, y), (x + 0.5 * px, y + 0.5 * py), c=BLUE, lw=1.2)
        arrow(ax, (x + 0.5 * px, y + 0.5 * py), (x + 0.5 * (px + rx), y + 0.5 * (py + ry)), c=GREEN, lw=1.2)
        arrow(ax, (x, y), (x + 0.5 * (px + rx), y + 0.5 * (py + ry)), c=RED, lw=1.8)
    ax.text(-1.6, -1.05, r'$\mathbf{p}\times\mathbf{L}$', color=BLUE, fontsize=9)
    ax.text(-0.9, -1.05, r'$-mk\,\hat{\mathbf{r}}$', color=GREEN, fontsize=9)
    ax.text(-0.1, -1.05, r'$\mathbf{A}$: same at every point', color=RED, fontsize=9)
    ax.set_xlim(-2.0, 1.4)
    ax.set_ylim(-1.2, 1.0)
    ax.set_aspect('equal')
    save('COM-3-lrl')


@fig('COM-4-henon-heiles')
def com_hh():
    def rhs(z):
        x, y, px, py = z
        return np.array([px, py, -x - 2 * x * y, -y - x ** 2 + y ** 2])
    f, axs = plt.subplots(1, 2, figsize=(6.6, 3.2))
    rng = np.random.default_rng(1)
    for ax, E in [(axs[0], 1 / 12), (axs[1], 1 / 6)]:
        for _ in range(14):
            while True:
                y0 = rng.uniform(-0.4, 0.6); py0 = rng.uniform(-0.5, 0.5)
                rest = 2 * E - py0 ** 2 - y0 ** 2 + 2 * y0 ** 3 / 3
                if rest > 0:
                    break
            z = np.array([0.0, y0, np.sqrt(rest), py0]); h = 0.02
            ys, pys = [], []
            for _ in range(15000):
                k1 = rhs(z); k2 = rhs(z + h / 2 * k1); k3 = rhs(z + h / 2 * k2); k4 = rhs(z + h * k3)
                zn = z + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
                if z[0] < 0 <= zn[0] and zn[2] > 0:
                    ys.append(zn[1]); pys.append(zn[3])
                z = zn
            ax.plot(ys, pys, '.', ms=1.2, color=BLUE)
        ax.set_title(f'E = 1/{round(1 / E)}: ' + ('mostly regular' if E < 0.1 else 'largely chaotic'), fontsize=9)
        ax.set_xlabel('y')
    axs[0].set_ylabel(r'$p_y$')
    f.suptitle('Hénon–Heiles Poincaré sections (x = 0)', fontsize=9)
    f.tight_layout()
    save('COM-4-henon-heiles')


# ===================================================================== Contact mechanics
@fig('CTM-1-pressure')
def ctm_p():
    r = np.linspace(0, 0.999, 400)
    f, ax = plt.subplots(figsize=(5.6, 3.2))
    ax.plot(r, np.sqrt(1 - r ** 2), color=BLUE, lw=2, label=r'sphere (Hertz): $p_0\sqrt{1-r^2/a^2}$')
    ax.plot(r, 0.5 / np.sqrt(1 - r ** 2), color=RED, lw=2, label=r'flat punch: $\propto (1-r^2/a^2)^{-1/2}$')
    rr = np.linspace(0.01, 0.999, 400)
    ax.plot(rr, 0.4 * np.arccosh(1 / rr), color=GREEN, lw=2, label=r'cone: $\propto \cosh^{-1}(a/r)$')
    ax.set_xlabel(r'distance from centre $r/a$')
    ax.set_ylabel('contact pressure (arbitrary units)')
    ax.set_ylim(0, 2.2)
    ax.legend(fontsize=7.5, loc='upper center')
    save('CTM-1-pressure')


@fig('CTM-2-force-depth')
def ctm_fd():
    d = np.logspace(-2, 0, 100)
    f, ax = plt.subplots(figsize=(5.2, 3.2))
    ax.loglog(d, 2 * d, color=RED, lw=2, label=r'flat punch: $F = 2E^*Rd$  (slope 1)')
    ax.loglog(d, 4 / 3 * d ** 1.5, color=BLUE, lw=2, label=r'sphere: $F = \frac{4}{3}E^*R^{1/2}d^{3/2}$  (slope 3/2)')
    ax.loglog(d, 2 / np.pi * d ** 2, color=GREEN, lw=2, label=r'cone: $F \propto d^2$  (slope 2)')
    ax.set_xlabel('indentation depth d')
    ax.set_ylabel('normal force F')
    ax.legend(fontsize=7.5)
    save('CTM-2-force-depth')


@fig('CTM-3-subsurface')
def ctm_sub():
    z = np.linspace(0.001, 3, 400)
    nu = 0.3
    sz = -1 / (1 + z ** 2)
    sr = -(1 + nu) * (1 - z * np.arctan(1 / z)) + 1 / (2 * (1 + z ** 2))
    tau = 0.5 * np.abs(sz - sr)
    f, ax = plt.subplots(figsize=(5.4, 3.2))
    ax.plot(sz, z, color=BLUE, lw=2, label=r'$\sigma_z/p_0$')
    ax.plot(sr, z, color=GREEN, lw=2, label=r'$\sigma_r/p_0$')
    ax.plot(tau, z, color=RED, lw=2, label=r'max shear $\tau_1/p_0$')
    i = np.argmax(tau)
    ax.plot(tau[i], z[i], 'o', color=RED)
    ax.annotate(f'max {tau[i]:.2f} p0 at z = {z[i]:.2f} a', (tau[i], z[i]), xytext=(0.05, 1.3), fontsize=8,
                arrowprops=dict(arrowstyle='->', color=GREY))
    ax.invert_yaxis()
    ax.axvline(0, color=GREY, lw=0.6)
    ax.set_ylabel(r'depth below centre $z/a$')
    ax.set_xlabel(r'stress / $p_0$  (Hertz sphere, $\nu = 0.3$)')
    ax.legend(fontsize=8, loc='lower left')
    save('CTM-3-subsurface')


@fig('CTM-4-jkr')
def ctm_jkr():
    # units: R = 1, E* = 3/4 so that Hertz a^3 = F; gamma such that 3 pi gamma R = 1 (JKR pull-off = -1)
    f, ax = plt.subplots(figsize=(5.4, 3.3))
    F = np.linspace(0, 3, 200)
    ax.plot(F, F ** (1 / 3), color=GREY, lw=2, label='Hertz (no adhesion)')
    Fj = np.linspace(-1, 3, 400)
    ax.plot(Fj, (Fj + 2 + np.sqrt(4 * Fj + 4)) ** (1 / 3), color=BLUE, lw=2, label='JKR (stable branch)')
    ax.plot(Fj, np.cbrt(np.clip(Fj + 2 - np.sqrt(4 * Fj + 4), 0, None)), color=BLUE, lw=1.2, ls='--', label='JKR (unstable branch)')
    Fd = np.linspace(-4 / 3, 3, 200)
    ax.plot(Fd, np.cbrt(Fd + 4 / 3), color=GREEN, lw=2, label='DMT')
    ax.plot([-1], [1], 'o', color=BLUE); ax.plot([-4 / 3], [0], 'o', color=GREEN)
    ax.annotate(r'JKR pull-off $-\frac{3}{2}\pi R\Delta\gamma$', (-1, 1), xytext=(-1.3, 1.55), fontsize=8,
                arrowprops=dict(arrowstyle='->', color=GREY))
    ax.annotate(r'DMT pull-off $-2\pi R\Delta\gamma$', (-4 / 3, 0), xytext=(-0.6, 0.15), fontsize=8,
                arrowprops=dict(arrowstyle='->', color=GREY))
    ax.axvline(0, color=GREY, lw=0.6)
    ax.set_xlabel(r'load $F / (\frac{3}{2}\pi R\Delta\gamma)$')
    ax.set_ylabel('contact radius a (scaled)')
    ax.legend(fontsize=7.5, loc='lower right')
    save('CTM-4-jkr')


@fig('CTM-5-gw')
def ctm_gw():
    s = np.linspace(-6, 8, 4001); ds = s[1] - s[0]
    phi = np.exp(-s ** 2 / 2) / np.sqrt(2 * np.pi)
    h = np.linspace(0.0, 4.0, 60)
    F1 = np.array([np.sum(np.clip(s - hh, 0, None) * phi) * ds for hh in h])
    F32 = np.array([np.sum(np.clip(s - hh, 0, None) ** 1.5 * phi) * ds for hh in h])
    F0 = np.array([np.sum((s > hh) * phi) * ds for hh in h])
    f, axs = plt.subplots(1, 2, figsize=(6.6, 3.0))
    axs[0].loglog(F32, F1, color=BLUE, lw=2, label='real contact area')
    axs[0].loglog(F32, F32 / F32[0] * F1[0], color=GREY, ls='--', lw=1, label='exactly proportional')
    axs[0].set_xlabel(r'load  $\propto F_{3/2}(h)$')
    axs[0].set_ylabel(r'area  $\propto F_1(h)$')
    axs[0].legend(fontsize=7.5)
    axs[1].semilogx(F32, F32 / F1, color=RED, lw=2, label='mean pressure')
    axs[1].semilogx(F32, F1 / F0, color=GREEN, lw=2, label='mean spot size')
    axs[1].set_xlabel(r'load  $\propto F_{3/2}(h)$')
    axs[1].set_title('per micro-contact: only weakly load dependent', fontsize=8.5)
    axs[1].legend(fontsize=7.5)
    axs[0].set_title('Greenwood–Williamson, Gaussian asperities', fontsize=8.5)
    f.tight_layout()
    save('CTM-5-gw')


# ===================================================================== Cosmic variance
def _toy_cmb(l):
    # schematic TT spectrum D_l (muK^2): Sachs-Wolfe plateau + damped acoustic peaks (illustration only)
    base = 1000 + 4600 * np.exp(-((l - 220) / 110) ** 2)
    osc = 1 + 0.35 * np.cos(np.pi * (l - 220) / 300 * 1.0) * (l > 300)
    damp = np.exp(-(l / 1400) ** 2)
    peaks = 2600 * (np.exp(-((l - 540) / 90) ** 2) + 0.95 * np.exp(-((l - 810) / 100) ** 2))
    return (base + peaks) * damp + 0 * osc


@fig('CVR-1-band')
def cvr_band():
    l = np.arange(2, 1500)
    D = _toy_cmb(l)
    err = np.sqrt(2 / (2 * l + 1))
    f, ax = plt.subplots(figsize=(5.8, 3.2))
    ax.fill_between(l, D * (1 - err), D * (1 + err), color=BLUE, alpha=0.25, lw=0, label='cosmic variance (±1σ)')
    ax.plot(l, D, color=BLUE, lw=1.5, label='theory (schematic spectrum)')
    ax.set_xscale('log')
    ax.set_xlabel(r'multipole $\ell$')
    ax.set_ylabel(r'$\ell(\ell+1)C_\ell/2\pi$  (μK²)')
    ax.set_title(r'relative uncertainty $\sqrt{2/(2\ell+1)}$: large at low $\ell$, tiny at high $\ell$', fontsize=9)
    ax.legend(fontsize=8, loc='upper left')
    save('CVR-1-band')


@fig('CVR-2-realizations')
def cvr_real():
    rng = np.random.default_rng(3)
    ls = np.arange(2, 31)
    f, axs = plt.subplots(1, 2, figsize=(6.8, 3.1))
    for k in range(40):
        Ch = [np.mean(rng.normal(size=2 * l + 1) ** 2) for l in ls]
        axs[0].plot(ls, Ch, color=GREY, lw=0.5, alpha=0.6)
    axs[0].fill_between(ls, 1 - np.sqrt(2 / (2 * ls + 1)), 1 + np.sqrt(2 / (2 * ls + 1)), color=BLUE, alpha=0.25)
    axs[0].axhline(1, color=BLUE, lw=1.5)
    axs[0].set_xlabel(r'$\ell$')
    axs[0].set_ylabel(r'measured $\hat C_\ell / C_\ell$')
    axs[0].set_title('40 simulated skies, same theory', fontsize=9)
    x = rng.chisquare(5, size=200000) / 5
    axs[1].hist(x, bins=120, range=(0, 4), density=True, color=BLUE, alpha=0.7)
    axs[1].axvline(1, color=INK, lw=1)
    axs[1].set_xlabel(r'$\hat C_2 / C_2$ (quadrupole, 5 numbers)')
    axs[1].set_title(r'distribution: $\chi^2_5/5$', fontsize=9)
    frac = np.mean(x < 0.2)
    axs[1].text(1.6, 0.55, f'P(below 0.2) = {frac:.1%}', fontsize=8)
    f.tight_layout()
    save('CVR-2-realizations')


@fig('CVR-3-patches')
def cvr_patch():
    ax = blank(5.6, 3.2)
    rng = np.random.default_rng(7)
    x = rng.uniform(-3, 3, 900); y = rng.uniform(-1.7, 1.7, 900)
    w = 1 + 0.8 * np.sin(1.3 * x + 0.5) * np.cos(1.7 * y - 0.3)
    keep = rng.uniform(0, 2, 900) < w
    ax.plot(x[keep], y[keep], '.', ms=2, color=GREY)
    for cx, cy, col, lab in [(-1.6, 0.4, BLUE, 'survey A'), (1.4, -0.5, RED, 'survey B')]:
        ax.add_patch(Circle((cx, cy), 0.75, fill=False, ec=col, lw=2))
        n = np.sum(((x[keep] - cx) ** 2 + (y[keep] - cy) ** 2) < 0.75 ** 2)
        ax.text(cx, cy + 0.85, f'{lab}: {n} galaxies', ha='center', color=col, fontsize=8.5, bbox=dict(fc='white', ec='none', pad=1))
    ax.text(0, -1.95, 'same universe, same depth — counts differ by far more than √N because of large-scale structure',
            ha='center', fontsize=7.5)
    ax.set_xlim(-3, 3); ax.set_ylim(-2.1, 1.9)
    ax.set_aspect('equal')
    save('CVR-3-patches')


# ===================================================================== Cosmological principle
@fig('CPR-1-hom-iso')
def cpr_hi():
    rng = np.random.default_rng(11)
    f, axs = plt.subplots(1, 3, figsize=(7.0, 2.6))
    x, y = rng.uniform(-1, 1, (2, 700))
    axs[0].plot(x, y, '.', ms=2.5, color=BLUE)
    axs[0].set_title('homogeneous and isotropic', fontsize=8.5)
    for k in range(-6, 7):
        xs = rng.uniform(-1, 1, 70)
        axs[1].plot(xs, k / 6 + 0.01 * rng.normal(size=70), '.', ms=2.5, color=BLUE)
    axs[1].set_title('homogeneous, not isotropic\n(same everywhere, but has a direction)', fontsize=8.5)
    for rr in np.arange(0.12, 1.4, 0.18):
        th = rng.uniform(0, 2 * np.pi, int(60 * rr))
        axs[2].plot(rr * np.cos(th), rr * np.sin(th), '.', ms=2.5, color=BLUE)
    axs[2].plot(0, 0, '*', color=RED, ms=10)
    axs[2].set_title('isotropic about one point,\nnot homogeneous', fontsize=8.5)
    for ax in axs:
        ax.set_xlim(-1, 1); ax.set_ylim(-1, 1); ax.set_aspect('equal'); ax.set_xticks([]); ax.set_yticks([])
    f.tight_layout()
    save('CPR-1-hom-iso')


@fig('CPR-2-homogeneity-scale')
def cpr_scale():
    rng = np.random.default_rng(5)
    L = 1000.0
    # Neyman-Scott: cluster centres with power-law-ish nested clustering
    parents = rng.uniform(0, L, (300, 3))
    pts = []
    for p_ in parents:
        nchild = rng.poisson(40)
        rad = rng.uniform(5, 60)
        pts.append(p_ + rng.normal(scale=rad, size=(nchild, 3)))
    pts = np.concatenate(pts) % L
    centres = pts[rng.choice(len(pts), 600, replace=False)]
    rs = np.logspace(1.0, 2.6, 22)
    nbar = len(pts) / L ** 3
    ratio = []
    for r in rs:
        cnt = []
        for c in centres:
            d = np.abs(pts - c); d = np.minimum(d, L - d)
            cnt.append(np.sum(np.sum(d ** 2, axis=1) < r ** 2) - 1)
        ratio.append(np.mean(cnt) / (nbar * 4 / 3 * np.pi * r ** 3))
    ratio = np.array(ratio)
    D2 = 3 + np.gradient(np.log(ratio), np.log(rs))
    f, ax = plt.subplots(figsize=(5.4, 3.2))
    ax.semilogx(rs, D2, 'o-', color=BLUE, ms=3)
    ax.axhline(3, color=GREY, ls='--')
    ax.axhline(2.97, color=RED, ls=':', lw=1)
    ax.text(rs[-1], 3.03, 'D₂ = 3: homogeneous', fontsize=8, color=GREY, ha='right', va='bottom')
    ax.text(rs[0], 2.93, '1 % threshold (2.97)', fontsize=8, color=RED, va='top')
    ax.set_xlabel('sphere radius r (arbitrary length units)')
    ax.set_ylabel(r'correlation dimension $D_2(r)$')
    ax.set_ylim(1.3, 3.25)
    ax.set_title('clustered point set: fractal-like on small scales, homogeneous on large', fontsize=8.5)
    save('CPR-2-homogeneity-scale')


@fig('CPR-3-hubble')
def cpr_hubble():
    f, axs = plt.subplots(1, 2, figsize=(6.6, 3.1))
    g = np.array([(i, j) for i in range(-2, 3) for j in range(-2, 3)], dtype=float)
    for ax, obs, col, ttl in [(axs[0], np.array([0.0, 0.0]), BLUE, 'seen from galaxy A'),
                              (axs[1], np.array([1.0, 1.0]), RED, 'seen from galaxy B')]:
        for p_ in g:
            ax.plot(*p_, 'o', color=GREY, ms=4)
            if np.any(p_ != obs):
                v = 0.25 * (p_ - obs)
                ax.annotate('', xy=p_ + v, xytext=p_, arrowprops=dict(arrowstyle='->', color=col, lw=1))
        ax.plot(*obs, 'o', color=col, ms=8)
        ax.set_title(ttl + r': $\mathbf{v} = H\,\mathbf{r}$', fontsize=9)
        ax.set_xlim(-3, 3); ax.set_ylim(-3, 3); ax.set_aspect('equal'); ax.axis('off')
    f.tight_layout()
    save('CPR-3-hubble')


@fig('CPR-4-dipole')
def cpr_dip():
    th = np.linspace(0, np.pi, 300)
    T0 = 2.72548; beta = 369.82 / 299792.458; gam = 1 / np.sqrt(1 - beta ** 2)
    T = T0 / (gam * (1 - beta * np.cos(th)))
    f, ax = plt.subplots(figsize=(5.2, 3.1))
    ax.plot(np.degrees(th), (T - T0) * 1e3, color=RED, lw=2)
    ax.axhline(0, color=GREY, lw=0.6)
    ax.set_xlabel('angle from direction of motion (degrees)')
    ax.set_ylabel(r'$T - T_0$ (mK)')
    ax.set_title(r'CMB dipole: Sun moves at 370 km/s, $\Delta T \approx T_0 v/c \approx 3.36$ mK', fontsize=9)
    save('CPR-4-dipole')


# ===================================================================== Cosmos
@fig('CSM-1-anaximander')
def csm_anax():
    ax = blank(5.0, 5.0)
    for R, col, lab in [(9, GREY, 'stars: 9'), (18, BLUE, 'Moon: 18–19'), (27, ORANGE, 'Sun: 27–28')]:
        t = np.linspace(0, 2 * np.pi, 400)
        ax.plot(R * np.cos(t), R * np.sin(t), color=col, lw=3 if R > 9 else 1.5, ls='-' if R > 9 else '--')
        ax.text((R + 2.5) * np.cos(0.9), (R + 2.5) * np.sin(0.9), lab, color=col, fontsize=9, ha='left')
    ax.add_patch(Rectangle((-0.5, -1 / 6), 1, 1 / 3, color=GREEN))
    ax.plot([27], [0], 'o', color=ORANGE, ms=9)
    ax.plot([-18 * np.cos(0.3)], [18 * np.sin(0.3)], 'o', color=BLUE, ms=6)
    ax.annotate('Earth: a drum,\nwidth = 3 × height', (0, 0), xytext=(-12, -8), fontsize=8.5,
                arrowprops=dict(arrowstyle='->', color=GREY))
    ax.text(0, -31, 'radii in Earth diameters (after Hippolytus and Aëtius)', ha='center', fontsize=8)
    ax.set_xlim(-30, 30); ax.set_ylim(-33, 30); ax.set_aspect('equal')
    save('CSM-1-anaximander')


@fig('CSM-2-aristarchus')
def csm_arist():
    f, axs = plt.subplots(1, 2, figsize=(6.8, 3.0), gridspec_kw={'width_ratios': [1.2, 1]})
    ax = axs[0]
    ax.set_aspect('equal'); ax.axis('off')
    E = np.array([0, 0]); M = np.array([1, 0]); S = np.array([1, 3.2])
    ax.plot(*zip(E, M), color=INK); ax.plot(*zip(M, S), color=INK); ax.plot(*zip(E, S), color=INK)
    ax.plot(*E, 'o', color=GREEN, ms=9); ax.plot(*M, 'o', color=GREY, ms=7); ax.plot(*S, 'o', color=ORANGE, ms=14)
    ax.text(-0.1, -0.25, 'Earth', fontsize=8.5); ax.text(1.05, -0.25, 'half Moon', fontsize=8.5); ax.text(1.15, 3.15, 'Sun', fontsize=8.5)
    ax.text(1.04, 0.1, '90°', fontsize=8); ax.text(0.12, 0.08, 'θ', fontsize=10)
    ax.text(-1.4, 2.4, 'ES / EM = 1 / cos θ', fontsize=9)
    ax.set_title('the half-moon method (drawing not to scale)', fontsize=8.5)
    th = np.linspace(80, 89.9, 400)
    axs[1].semilogy(th, 1 / np.cos(np.radians(th)), color=BLUE, lw=2)
    for t_, lab, col in [(87, 'Aristarchus: 87° → 19', RED), (89.853, 'true: 89.85° → 390', GREEN)]:
        axs[1].plot(t_, 1 / np.cos(np.radians(t_)), 'o', color=col)
        axs[1].text(81.0, 1 / np.cos(np.radians(t_)) * 1.25, lab, color=col, fontsize=8)
    axs[1].set_xlabel('measured angle θ (degrees)')
    axs[1].set_ylabel('Sun distance / Moon distance')
    f.tight_layout()
    save('CSM-2-aristarchus')


@fig('CSM-3-retrograde')
def csm_retro():
    t = np.linspace(0, 8.0, 6000)  # years
    e = np.c_[np.cos(2 * np.pi * t), np.sin(2 * np.pi * t)]
    P = 1.881; a = 1.524
    m = a * np.c_[np.cos(2 * np.pi * t / P + 1.0), np.sin(2 * np.pi * t / P + 1.0)]
    rel = m - e
    f, axs = plt.subplots(1, 2, figsize=(6.6, 3.2))
    axs[0].plot(e[:, 0], e[:, 1], color=GREEN, lw=1); axs[0].plot(m[:, 0], m[:, 1], color=RED, lw=1)
    axs[0].plot(0, 0, 'o', color=ORANGE, ms=10)
    axs[0].set_title('heliocentric: simple circles', fontsize=9)
    axs[1].plot(rel[:, 0], rel[:, 1], color=RED, lw=1)
    axs[1].plot(0, 0, 'o', color=GREEN, ms=8)
    axs[1].set_title('Mars seen from Earth: loops\n(what epicycles described)', fontsize=9)
    for ax in axs:
        ax.set_aspect('equal'); ax.set_xticks([]); ax.set_yticks([])
    f.tight_layout()
    save('CSM-3-retrograde')


@fig('CSM-4-scales')
def csm_scales():
    items = [('Earth radius', 6.371e6), ('Earth–Moon', 3.844e8), ('Earth–Sun (1 au)', 1.496e11),
             ('Neptune orbit', 4.5e12), ('nearest star', 4.0e16), ('Milky Way disk', 9.5e20),
             ('Andromeda', 2.4e22), ('Virgo cluster', 5.0e23), ('Laniakea', 4.9e24),
             ('homogeneity scale', 1.2e25), ('observable universe (radius)', 4.4e26)]
    f, ax = plt.subplots(figsize=(6.2, 3.4))
    y = np.arange(len(items))
    ax.barh(y, [np.log10(v) for _, v in items], left=0, color=BLUE, alpha=0.75)
    ax.set_yticks(y); ax.set_yticklabels([n for n, _ in items], fontsize=8)
    ax.set_xlim(6, 27.5)
    ax.set_xlabel(r'$\log_{10}$(distance / m)')
    ax.set_title('the cosmos spans 20 orders of magnitude', fontsize=9)
    save('CSM-4-scales')


# ===================================================================== Coulomb scattering
@fig('CSC-1-trajectories')
def csc_traj():
    f, ax = plt.subplots(figsize=(5.8, 3.6))
    rmin = 1.0
    for b, col in zip([0.06, 0.15, 0.3, 0.5, 0.8, 1.2, 2.0, 3.0], plt.cm.viridis(np.linspace(0, 0.9, 8))):
        # integrate x'' = r_min/2 * r_hat / r^2 (units m v0^2 = 1, k q q = r_min/2)
        z = np.array([-8.0, b, 1.0, 0.0]); h = 0.002; xs = []; ys = []
        for _ in range(9000):
            def acc(p):
                r3 = (p[0] ** 2 + p[1] ** 2) ** 1.5
                return 0.5 * rmin * p[:2] / r3
            a1 = acc(z); zm = z.copy(); zm[:2] += h / 2 * z[2:]; zm[2:] += h / 2 * a1
            a2 = acc(zm); z[:2] += h * zm[2:]; z[2:] += h * a2
            xs.append(z[0]); ys.append(z[1])
            if abs(z[0]) > 8 or abs(z[1]) > 6:
                break
        ax.plot(xs, ys, color=col, lw=1.2)
        ax.plot(xs, -np.array(ys), color=col, lw=1.2)
    ax.plot(0, 0, 'o', color=RED, ms=7)
    ax.set_xlim(-8, 6); ax.set_ylim(-4.5, 4.5); ax.set_aspect('equal')
    ax.set_xlabel(r'$x / r_{min}$'); ax.set_ylabel(r'$y / r_{min}$')
    ax.set_title('hyperbolic orbits in a repulsive Coulomb field (same energy, different b)', fontsize=8.5)
    save('CSC-1-trajectories')


@fig('CSC-2-angle')
def csc_angle():
    x = np.logspace(-1.3, 1.5, 300)
    th = np.degrees(2 * np.arctan(1 / (2 * x)))
    f, ax = plt.subplots(figsize=(5.2, 3.2))
    ax.semilogx(x, th, color=BLUE, lw=2, label=r'$\theta = 2\arctan(r_{min}/2b)$')
    tb = [(10, 5.7), (5, 11.4), (2, 28), (1, 53), (0.5, 90), (0.25, 127), (0.125, 152)]
    ax.plot([t[0] for t in tb], [t[1] for t in tb], 'o', color=RED, label="Rutherford's 1911 table")
    ax.set_xlabel(r'impact parameter $b / r_{min}$')
    ax.set_ylabel('scattering angle (degrees)')
    ax.legend(fontsize=8)
    save('CSC-2-angle')


@fig('CSC-3-cross-section')
def csc_xs():
    th = np.linspace(2, 179, 400)
    ruth = 1 / np.sin(np.radians(th) / 2) ** 4
    f, ax = plt.subplots(figsize=(5.4, 3.3))
    ax.semilogy(th, ruth / ruth[-1], color=BLUE, lw=2, label=r'Rutherford: $\propto 1/\sin^4(\theta/2)$')
    sig = 0.8
    thomson = np.exp(-(th / sig) ** 2) / np.exp(-(2 / sig) ** 2) * ruth[0] / ruth[-1]
    ax.semilogy(th, np.clip(thomson, 1e-30, None), color=RED, lw=2, label='Thomson multiple scattering (0.8° spread)')
    ax.set_ylim(0.5, 1e8)
    ax.set_xlabel('scattering angle (degrees)')
    ax.set_ylabel('relative counts per solid angle')
    ax.legend(fontsize=7.5)
    ax.set_title('a point nucleus predicts back-scattering; a diffuse atom does not', fontsize=8.5)
    save('CSC-3-cross-section')


@fig('CSC-4-screened')
def csc_scr():
    th = np.linspace(0.2, 180, 600)
    f, ax = plt.subplots(figsize=(5.4, 3.2))
    for ka, col in [(2, RED), (5, ORANGE), (20, GREEN), (100, BLUE)]:
        q2 = (2 * ka * np.sin(np.radians(th) / 2)) ** 2
        ax.loglog(th, 1 / (q2 + 1) ** 2, color=col, lw=1.6, label=f'ka = {ka}')
    ax.loglog(th, 1 / (2 * 100 * np.sin(np.radians(th) / 2)) ** 4, color=INK, ls='--', lw=1, label='bare Coulomb (ka = 100)')
    ax.set_xlabel('scattering angle (degrees)')
    ax.set_ylabel(r'$|f(\theta)|^2$ (units of $(2\mu Z e^2 a^2/\hbar^2)^2$)')
    ax.set_title('screened Coulomb, Born approximation: finite forward peak', fontsize=8.5)
    ax.legend(fontsize=7.5)
    save('CSC-4-screened')


# ===================================================================== Cowan–Reines neutrino experiment
@fig('CRX-1-detector')
def crx_det():
    ax = blank(6.4, 4.0)
    for y, lab in zip([4.0, 2.0, 0.0], ['scintillator I', 'scintillator II', 'scintillator III']):
        ax.add_patch(Rectangle((0, y), 6, 0.8, fc='#fff4d6', ec=INK))
        ax.text(5.9, y + 0.4, lab, ha='right', va='center', fontsize=8)
        for xx in [-0.35, 6.05]:
            ax.add_patch(Rectangle((xx, y + 0.2), 0.3, 0.4, fc=GREY, ec=INK))
    for y, lab in zip([3.0, 1.0], ['target A: water + CdCl₂', 'target B: water + CdCl₂']):
        ax.add_patch(Rectangle((0.3, y), 5.4, 0.8, fc='#dbe9f8', ec=INK))
        ax.text(5.6, y + 0.4, lab, ha='right', va='center', fontsize=8)
    P = np.array([1.2, 3.4])
    arrow(ax, (-1.2, 5.3), P, c=GREEN, lw=1.5)
    ax.text(-1.3, 5.35, r'$\bar\nu_e$ from reactor', color=GREEN, fontsize=8.5, va='bottom')
    ax.plot(*P, 'o', color=INK, ms=4)
    arrow(ax, P, (1.2, 4.5), c=RED, lw=1.4); arrow(ax, P, (1.2, 2.3), c=RED, lw=1.4)
    ax.text(0.25, 4.45, 'γ', color=RED, fontsize=9); ax.text(0.25, 2.25, 'γ', color=RED, fontsize=9)
    N = np.array([2.9, 3.35])
    ax.plot([P[0], 1.7, 2.2, 2.5, N[0]], [P[1], 3.6, 3.2, 3.55, N[1]], color=BLUE, lw=1, ls=':')
    ax.plot(*N, 'o', color=BLUE, ms=4)
    arrow(ax, N, (3.3, 4.55), c=ORANGE, lw=1.4); arrow(ax, N, (3.6, 2.25), c=ORANGE, lw=1.4)
    ax.text(0.15, -0.45, 'red: two 511 keV photons from e⁺ annihilation (prompt)   ·   blue: neutron drifts a few μs',
            fontsize=7, color=INK)
    ax.text(0.15, -0.8, 'orange: γ cascade after capture on cadmium (delayed)   ·   grey: photomultipliers', fontsize=7, color=INK)
    ax.set_xlim(-1.6, 6.6); ax.set_ylim(-1.0, 5.8)
    save('CRX-1-detector')


@fig('CRX-2-spectrum')
def crx_spec():
    E = np.linspace(1.806, 9, 400)
    phi = np.exp(0.870 - 0.160 * E - 0.0910 * E ** 2)   # Vogel-Engel fit, 235U, per fission per MeV
    Ee = E - 1.293; pe = np.sqrt(np.clip(Ee ** 2 - 0.511 ** 2, 0, None))
    sig = 9.52e-44 * Ee * pe   # cm^2, zeroth order
    f, ax = plt.subplots(figsize=(5.6, 3.3))
    Ef = np.linspace(0.5, 9, 400)
    ax.plot(Ef, np.exp(0.870 - 0.160 * Ef - 0.0910 * Ef ** 2) / 1.5, color=BLUE, lw=1.6, label='reactor flux (scaled)')
    ax.plot(E, sig / sig.max(), color=GREEN, lw=1.6, label='cross-section (scaled)')
    prod = phi * sig
    ax.fill_between(E, 0, prod / prod.max(), color=RED, alpha=0.3, label='detected spectrum = flux × σ')
    ax.axvline(1.806, color=GREY, ls='--', lw=0.8)
    ax.text(1.85, 0.92, 'threshold\n1.806 MeV', fontsize=7.5, color=GREY)
    ax.set_xlabel('antineutrino energy (MeV)')
    ax.set_ylabel('arbitrary units')
    ax.legend(fontsize=7.5)
    save('CRX-2-spectrum')


@fig('CRX-3-delayed')
def crx_delay():
    rng = np.random.default_rng(2)
    sig = rng.exponential(5.0, 600)
    bkg = rng.uniform(0, 30, 260)
    f, ax = plt.subplots(figsize=(5.4, 3.1))
    ax.hist([bkg, sig], bins=np.arange(0, 31, 1), stacked=True, color=[GREY, BLUE], label=['accidental coincidences', 'neutron capture after e⁺'])
    ax.set_xlabel('delay between prompt and delayed pulse (μs)')
    ax.set_ylabel('events (simulated)')
    ax.set_title('delayed coincidence: the signature of inverse beta decay', fontsize=9)
    ax.legend(fontsize=8)
    save('CRX-3-delayed')


@fig('CRX-4-beta')
def crx_beta():
    Q = 0.782; me = 0.511
    T = np.linspace(0.0005, Q - 0.0005, 400)
    E = T + me; p = np.sqrt(E ** 2 - me ** 2)
    N = p * E * (Q - T) ** 2
    f, ax = plt.subplots(figsize=(5.4, 3.1))
    ax.plot(T * 1000, N / N.max(), color=BLUE, lw=2, label='observed: continuous (3 bodies)')
    ax.axvline(Q * 1000, color=RED, lw=2, label='expected if only e⁻ + p (2 bodies)')
    ax.set_xlabel('electron kinetic energy (keV), free-neutron decay')
    ax.set_ylabel('relative number')
    ax.legend(fontsize=8)
    save('CRX-4-beta')


# ===================================================================== Crystallization
@fig('CRY-1-barrier')
def cry_barrier():
    r = np.linspace(0, 3.2, 400)
    f, ax = plt.subplots(figsize=(5.4, 3.3))
    for dg, col in [(1.0, BLUE), (1.4, GREEN), (2.0, RED)]:
        G = -4 / 3 * np.pi * r ** 3 * dg + 4 * np.pi * r ** 2 * 1.0
        ax.plot(r, G, color=col, lw=2, label=fr'$\Delta g_v$ = {dg}')
        rs = 2 / dg; Gs = 16 * np.pi / (3 * dg ** 2)
        ax.plot(rs, Gs, 'o', color=col)
    ax.plot(r, 4 * np.pi * r ** 2, color=GREY, ls=':', lw=1, label=r'surface term $4\pi r^2\gamma$')
    ax.axhline(0, color=GREY, lw=0.6)
    ax.set_ylim(-25, 25)
    ax.set_xlabel(r'cluster radius $r$ (units of $\gamma$/[energy density])')
    ax.set_ylabel(r'$\Delta G(r)$')
    ax.set_title('classical nucleation: a barrier at the critical radius $r^* = 2\\gamma/\\Delta g_v$', fontsize=9)
    ax.legend(fontsize=7.5, loc='lower left')
    save('CRY-1-barrier')


@fig('CRY-2-rate')
def cry_rate():
    Tm = 1.0
    T = np.linspace(0.30, 0.995, 500)
    dT = Tm - T
    nuc = np.exp(-0.06 / (T * dT ** 2))
    mob = np.exp(-3.0 / (T - 0.2))
    J = nuc * mob
    f, ax = plt.subplots(figsize=(5.4, 3.2))
    ax.plot(T, J / J.max(), color=RED, lw=2, label='nucleation rate')
    ax.plot(T, nuc / nuc.max(), color=BLUE, lw=1, ls='--', label=r'thermodynamic factor $e^{-\Delta G^*/kT}$')
    ax.plot(T, mob / mob.max(), color=GREEN, lw=1, ls='--', label='molecular mobility')
    ax.set_xlabel(r'temperature $T/T_m$')
    ax.set_ylabel('relative value')
    ax.set_title('too little undercooling: no driving force; too much: no mobility', fontsize=9)
    ax.legend(fontsize=7.5, loc='upper left')
    save('CRY-2-rate')


@fig('CRY-3-sodium-sulfate')
def cry_na2so4():
    T = [0, 10, 20, 30, 32.4, 40, 50, 60, 80, 100]
    g = [4.9, 9.1, 19.5, 40.8, 49.7, 48.8, 46.7, 45.3, 43.7, 42.5]   # g per 100 g water
    w = [100 * x / (100 + x) for x in g]
    f, ax = plt.subplots(figsize=(5.2, 3.2))
    ax.plot(T, w, 'o-', color=BLUE, lw=2)
    ax.axvline(32.4, color=GREY, ls='--', lw=0.8)
    ax.text(5, 31, 'decahydrate\n(Glauber salt)\nprecipitates', fontsize=8)
    ax.text(55, 25, 'anhydrous Na₂SO₄:\nsolubility falls with T', fontsize=8)
    ax.annotate('', xy=(0, 4.7), xytext=(30, 29), arrowprops=dict(arrowstyle='->', color=RED, lw=1.5))
    ax.text(13, 11, 'cooling 30 → 0 °C', color=RED, fontsize=8, rotation=38)
    ax.set_xlabel('temperature (°C)')
    ax.set_ylabel('Na₂SO₄ in saturated solution (mass %)')
    save('CRY-3-sodium-sulfate')


@fig('CRY-4-gibbs')
def cry_gibbs():
    T = np.linspace(0.6, 1.4, 100)
    Gs = -1.0 * T + 0.0
    Gl = -1.6 * T + 0.6
    f, ax = plt.subplots(figsize=(5.0, 3.0))
    ax.plot(T, Gs, color=BLUE, lw=2, label=r'crystal: $G = H_s - TS_s$')
    ax.plot(T, Gl, color=RED, lw=2, label=r'liquid: $G = H_l - TS_l$ (steeper: larger $S$)')
    ax.axvline(1.0, color=GREY, ls='--')
    ax.text(1.01, -0.65, r'$T_m = \Delta H/\Delta S$', fontsize=8.5)
    ax.annotate('', xy=(0.8, -0.8), xytext=(0.8, -0.68), arrowprops=dict(arrowstyle='<->', color=GREEN))
    ax.text(0.62, -0.86, r'$\Delta G \approx \Delta S\,\Delta T$', color=GREEN, fontsize=8.5)
    ax.set_xlabel(r'temperature $T/T_m$'); ax.set_ylabel('Gibbs free energy')
    ax.legend(fontsize=7.5, loc='lower left')
    save('CRY-4-gibbs')


@fig('CRY-5-hetero')
def cry_hetero():
    th = np.linspace(0, 180, 300)
    c = np.cos(np.radians(th))
    fth = (2 + c) * (1 - c) ** 2 / 4
    f, ax = plt.subplots(figsize=(5.0, 3.0))
    ax.plot(th, fth, color=BLUE, lw=2)
    ax.set_xlabel('contact angle θ of the nucleus on the surface (degrees)')
    ax.set_ylabel(r'$\Delta G^*_{het} / \Delta G^*_{hom}$')
    ax.set_title(r'heterogeneous nucleation: $f(\theta) = (2+\cos\theta)(1-\cos\theta)^2/4$', fontsize=9)
    ax.plot(90, 0.5, 'o', color=RED); ax.text(93, 0.44, 'θ = 90°: barrier halved', fontsize=8, color=RED)
    save('CRY-5-hetero')


# ===================================================================== Crystallographic texture
def _rand_rot(rng, n):
    q = rng.normal(size=(n, 4)); q /= np.linalg.norm(q, axis=1)[:, None]
    w, x, y, z = q.T
    R = np.empty((n, 3, 3))
    R[:, 0, 0] = 1 - 2 * (y * y + z * z); R[:, 0, 1] = 2 * (x * y - z * w); R[:, 0, 2] = 2 * (x * z + y * w)
    R[:, 1, 0] = 2 * (x * y + z * w); R[:, 1, 1] = 1 - 2 * (x * x + z * z); R[:, 1, 2] = 2 * (y * z - x * w)
    R[:, 2, 0] = 2 * (x * z - y * w); R[:, 2, 1] = 2 * (y * z + x * w); R[:, 2, 2] = 1 - 2 * (x * x + y * y)
    return R


def _small_rot(rng, n, sigma):
    v = rng.normal(scale=sigma, size=(n, 3))
    th = np.linalg.norm(v, axis=1); k = v / np.maximum(th, 1e-12)[:, None]
    K = np.zeros((n, 3, 3))
    K[:, 0, 1] = -k[:, 2]; K[:, 0, 2] = k[:, 1]; K[:, 1, 0] = k[:, 2]; K[:, 1, 2] = -k[:, 0]; K[:, 2, 0] = -k[:, 1]; K[:, 2, 1] = k[:, 0]
    I = np.eye(3)[None]
    return I + np.sin(th)[:, None, None] * K + (1 - np.cos(th))[:, None, None] * (K @ K)


def _pole_fig(ax, R, title):
    poles = np.concatenate([R[:, :, i] for i in range(3)])  # crystal <100> axes in sample frame (columns)
    poles = np.concatenate([poles, -poles])
    up = poles[poles[:, 2] >= 0]
    X = up[:, 0] / (1 + up[:, 2]); Y = up[:, 1] / (1 + up[:, 2])
    ax.plot(X, Y, '.', ms=1.2, color=BLUE, alpha=0.6)
    t = np.linspace(0, 2 * np.pi, 200); ax.plot(np.cos(t), np.sin(t), color=INK, lw=0.8)
    ax.text(1.05, 0, 'RD', fontsize=7, va='center'); ax.text(0, 1.05, 'TD', fontsize=7, ha='center')
    ax.set_aspect('equal'); ax.axis('off'); ax.set_title(title, fontsize=8.5)


@fig('TEX-1-pole-figures')
def tex_pf():
    rng = np.random.default_rng(4)
    n = 1500
    f, axs = plt.subplots(1, 3, figsize=(7.0, 2.7))
    _pole_fig(axs[0], _rand_rot(rng, n), '{100} random: no texture')
    _pole_fig(axs[1], _small_rot(rng, n, 0.12), '{100} cube texture (001)[100]')
    # <111> fibre along ND: rotate crystal so [111] -> z, then random spin about z
    a = np.array([1, 1, 1]) / np.sqrt(3); z = np.array([0, 0, 1.0])
    v = np.cross(a, z); s_ = np.linalg.norm(v); c_ = a @ z
    K = np.array([[0, -v[2], v[1]], [v[2], 0, -v[0]], [-v[1], v[0], 0]])
    R0 = np.eye(3) + K + K @ K * ((1 - c_) / s_ ** 2)
    phi = rng.uniform(0, 2 * np.pi, n)
    Rz = np.zeros((n, 3, 3)); Rz[:, 0, 0] = np.cos(phi); Rz[:, 0, 1] = -np.sin(phi); Rz[:, 1, 0] = np.sin(phi); Rz[:, 1, 1] = np.cos(phi); Rz[:, 2, 2] = 1
    Rf = Rz @ R0[None] @ _small_rot(rng, n, 0.06)
    _pole_fig(axs[2], Rf, '{100} ⟨111⟩ fibre ∥ ND')
    f.tight_layout()
    save('TEX-1-pole-figures')


@fig('TEX-2-mackenzie')
def tex_mack():
    rng = np.random.default_rng(6)
    import itertools
    ops = []
    for perm in itertools.permutations(range(3)):
        for signs in itertools.product([1, -1], repeat=3):
            M = np.zeros((3, 3))
            for i, j in enumerate(perm):
                M[i, j] = signs[i]
            if np.linalg.det(M) > 0:
                ops.append(M)
    ops = np.array(ops)
    def mis(R):
        tr = np.einsum('kij,nji->nk', ops, R)
        c = np.clip((tr.max(axis=1) - 1) / 2, -1, 1)
        return np.degrees(np.arccos(c))
    rnd = mis(_rand_rot(rng, 40000))
    tex = mis(_small_rot(rng, 40000, 0.12))
    f, ax = plt.subplots(figsize=(5.4, 3.1))
    ax.hist(rnd, bins=63, range=(0, 63), density=True, color=GREY, alpha=0.7, label='random orientations (Mackenzie)')
    ax.hist(tex, bins=63, range=(0, 63), density=True, color=BLUE, alpha=0.6, label='cube texture, 7° spread')
    ax.axvline(62.8, color=RED, ls='--', lw=0.8)
    ax.text(61.5, 0.05, 'max 62.8°', color=RED, fontsize=8, ha='right')
    ax.set_xlabel('angle from the cube orientation (degrees, cubic symmetry)')
    ax.set_ylabel('probability density')
    ax.legend(fontsize=7.5)
    save('TEX-2-mackenzie')


@fig('TEX-3-anisotropy')
def tex_aniso():
    S11, S12, S44 = 7.67, -2.83, 8.57   # iron, 1/TPa
    th = np.linspace(0, 2 * np.pi, 721)
    n = np.c_[np.sin(th) / np.sqrt(2), np.sin(th) / np.sqrt(2), np.cos(th)]   # (1-10) plane
    J = (n[:, 0] * n[:, 1]) ** 2 + (n[:, 1] * n[:, 2]) ** 2 + (n[:, 2] * n[:, 0]) ** 2
    E = 1000 / (S11 - 2 * (S11 - S12 - S44 / 2) * J)
    f = plt.figure(figsize=(4.4, 4.0))
    ax = f.add_subplot(111, projection='polar')
    ax.plot(th, E, color=BLUE, lw=2)
    for ang, lab in [(0, '[001]'), (np.arctan(np.sqrt(2)), '[111]'), (np.pi / 2, '[110]')]:
        ax.plot([ang], [1000 / (S11 - 2 * (S11 - S12 - S44 / 2) * ((np.sin(ang) ** 2 / 2) ** 2 + 2 * (np.sin(ang) * np.cos(ang) / np.sqrt(2)) ** 2))], 'o', color=RED)
        ax.text(ang, 330, lab, fontsize=8, color=RED, ha='center')
    ax.set_rmax(340); ax.set_rticks([100, 200, 300])
    ax.set_title("Young's modulus of an iron crystal (GPa)\nin the (1-10) plane", fontsize=9)
    save('TEX-3-anisotropy')


# ===================================================================== Cyclotron radiation
@fig('CYR-1-pattern')
def cyr_pattern():
    th = np.linspace(0, 2 * np.pi, 400)
    f, axs = plt.subplots(1, 2, figsize=(6.6, 3.1))
    ax = axs[0]
    t = np.linspace(0, 6 * np.pi, 600)
    ax.plot(np.cos(t), 0.08 * t, color=BLUE, lw=1.2)
    ax.annotate('', xy=(0, 2.0), xytext=(0, -0.3), arrowprops=dict(arrowstyle='->', color=INK, lw=1.5))
    ax.text(0.08, 1.9, r'$\mathbf{B}$', fontsize=11)
    ax.set_title('electron spirals around the field line', fontsize=9)
    ax.set_xlim(-1.6, 1.6); ax.set_ylim(-0.4, 2.1); ax.set_aspect('equal'); ax.axis('off')
    ax = axs[1]
    r = 1 + np.cos(th) ** 2
    ax.plot(r * np.sin(th), r * np.cos(th), color=RED, lw=2)
    ax.annotate('', xy=(0, 2.4), xytext=(0, -2.4), arrowprops=dict(arrowstyle='->', color=INK, lw=1))
    ax.text(0.1, 2.25, r'$\mathbf{B}$', fontsize=10)
    ax.text(1.05, 0.15, 'circular orbit\n(edge-on)', fontsize=7.5)
    ax.plot([-1, 1], [0, 0], color=BLUE, lw=2)
    ax.set_title(r'radiated power per solid angle $\propto 1+\cos^2\theta$', fontsize=9)
    ax.set_xlim(-2.4, 2.4); ax.set_ylim(-2.5, 2.5); ax.set_aspect('equal'); ax.axis('off')
    f.tight_layout()
    save('CYR-1-pattern')


@fig('CYR-2-harmonics')
def cyr_harm():
    from math import factorial
    n = np.arange(1, 7)
    f, ax = plt.subplots(figsize=(5.4, 3.1))
    w = 0.25
    for k, (b, col) in enumerate([(0.1, BLUE), (0.3, GREEN), (0.6, RED)]):
        P = np.array([(m + 1) * m ** (2 * m + 1) / factorial(2 * m + 1) * b ** (2 * m) for m in n])
        ax.bar(n + (k - 1) * w, P / P[0], width=w, color=col, label=f'v/c = {b}')
    ax.set_yscale('log'); ax.set_ylim(1e-12, 3)
    ax.set_xlabel('harmonic number n (frequency n·ω_c)')
    ax.set_ylabel('power relative to fundamental')
    ax.set_title(r'harmonics grow with speed: $P_n/P_1 \sim \beta^{2(n-1)}$ (leading order)', fontsize=9)
    ax.legend(fontsize=8, loc='lower left')
    save('CYR-2-harmonics')


@fig('CYR-3-decay')
def cyr_decay():
    t = np.linspace(0, 6, 400)
    f, ax = plt.subplots(figsize=(5.2, 3.1))
    for B, col in [(1, BLUE), (2, GREEN), (5, RED)]:
        tau = 2.58 / B ** 2
        ax.plot(t, np.exp(-t / tau), color=col, lw=2, label=f'B = {B} T, τ = {tau:.2f} s')
    ax.set_xlabel('time (s)')
    ax.set_ylabel(r'perpendicular energy / initial')
    ax.set_title('radiative cooling of an electron: τ ≈ 2.58 s / B²[T]', fontsize=9)
    ax.legend(fontsize=8)
    save('CYR-3-decay')


@fig('CYR-4-cres')
def cyr_cres():
    K = np.linspace(17.0, 18.8, 300)   # keV
    me = 510.99895
    f0 = 27.99249   # GHz per tesla
    fr = f0 / (1 + K / me)
    f_, ax = plt.subplots(figsize=(5.2, 3.1))
    ax.plot(K, fr, color=BLUE, lw=2)
    ax.axvline(18.574, color=RED, ls='--', lw=1)
    ax.text(18.55, 27.06, 'tritium endpoint\n18.57 keV', color=RED, fontsize=8, ha='right')
    ax.set_xlabel('electron kinetic energy (keV)')
    ax.set_ylabel('cyclotron frequency at 1 T (GHz)')
    ax.set_title(r'$f = eB/(2\pi\gamma m_e)$: frequency measures energy', fontsize=9)
    save('CYR-4-cres')


# ===================================================================== D-brane
@fig('DBR-1-sectors')
def dbr_sectors():
    ax = blank(6.2, 3.6)
    for x0, lab in [(0.0, 'D-brane 1'), (3.0, 'D-brane 2')]:
        ax.add_patch(Polygon([[x0, 0], [x0 + 0.8, 0.8], [x0 + 0.8, 3.6], [x0, 2.8]], fc='#dbe9f8', ec=INK, alpha=0.9))
        ax.text(x0 + 0.4, -0.3, lab, ha='center', fontsize=8.5)
    def string(p, q, col, bow):
        t = np.linspace(0, 1, 60)
        x = p[0] + (q[0] - p[0]) * t; y = p[1] + (q[1] - p[1]) * t + bow * np.sin(np.pi * t)
        ax.plot(x, y, color=col, lw=1.8)
        ax.plot(*p, 'o', color=col, ms=4); ax.plot(*q, 'o', color=col, ms=4)
    string((0.4, 2.6), (0.45, 1.6), RED, 0.0); ax.text(-0.35, 2.1, '[1 1]', color=RED, fontsize=8)
    string((3.4, 1.0), (3.45, 2.0), RED, 0.0); ax.text(3.55, 1.4, '[2 2]', color=RED, fontsize=8)
    string((0.5, 2.0), (3.4, 2.6), BLUE, 0.25); ax.text(1.7, 2.75, '[1 2]', color=BLUE, fontsize=8)
    string((3.35, 1.4), (0.45, 1.0), GREEN, -0.25); ax.text(1.7, 0.75, '[2 1]', color=GREEN, fontsize=8)
    t = np.linspace(0, 2 * np.pi, 100)
    ax.plot(5.4 + 0.35 * np.cos(t), 2.8 + 0.2 * np.sin(t), color=ORANGE, lw=1.8)
    ax.text(5.4, 2.45, 'closed string\n(graviton)\nfree to leave', ha='center', va='top', fontsize=7.5, color=ORANGE)
    ax.annotate('', xy=(3.0, 0.15), xytext=(0.8, 0.15), arrowprops=dict(arrowstyle='<->', color=GREY))
    ax.text(1.9, 0.25, 'separation L', fontsize=7.5, ha='center', color=GREY)
    ax.set_xlim(-0.6, 6.2); ax.set_ylim(-0.5, 3.8)
    save('DBR-1-sectors')


@fig('DBR-2-tduality')
def dbr_td():
    R = np.logspace(-0.7, 0.7, 300)   # units of sqrt(alpha')
    f, ax = plt.subplots(figsize=(5.4, 3.3))
    for n, w, col in [(1, 0, BLUE), (0, 1, RED), (2, 0, BLUE), (0, 2, RED), (1, 1, GREEN)]:
        M2 = (n / R) ** 2 + (w * R) ** 2
        ax.loglog(R, M2, color=col, lw=1.6, ls='-' if n * w == 0 else '--')
    ax.axvline(1, color=GREY, ls=':', lw=0.8)
    ax.text(0.22, 30, 'momentum modes\n(n/R)²', color=BLUE, fontsize=8)
    ax.text(4.8, 4, 'winding modes\n(wR/α′)²', color=RED, fontsize=8, ha='right')
    ax.text(1.05, 0.25, r"self-dual radius $R=\sqrt{\alpha'}$", fontsize=8, color=GREY)
    ax.set_xlabel(r"radius $R / \sqrt{\alpha'}$"); ax.set_ylabel(r"mass² contribution (units of $1/\alpha'$)")
    from matplotlib.ticker import FixedLocator, FixedFormatter, NullLocator
    ax.xaxis.set_major_locator(FixedLocator([0.2, 0.5, 1, 2, 5])); ax.xaxis.set_major_formatter(FixedFormatter(['0.2', '0.5', '1', '2', '5']))
    ax.xaxis.set_minor_locator(NullLocator())
    ax.set_title(r"T-duality: the spectrum at $R$ equals the spectrum at $\alpha'/R$", fontsize=9)
    save('DBR-2-tduality')


@fig('DBR-3-hawking')
def dbr_hawk():
    M = np.logspace(10, 31, 200)   # kg
    T = 1.227e23 / M
    Ssun = 1.989e30
    S_over_k = 4 * np.pi * 6.674e-11 * M ** 2 / (1.0546e-34 * 2.998e8)
    f, ax1 = plt.subplots(figsize=(5.6, 3.3))
    ax1.loglog(M / Ssun, T, color=RED, lw=2, label='Hawking temperature (K)')
    ax1.loglog(M / Ssun, S_over_k, color=BLUE, lw=2, label=r'entropy $S/k_B$')
    ax1.axvline(1, color=GREY, ls=':'); ax1.text(0.5, 1e-9, '1 solar\nmass', fontsize=8, color=GREY, ha='right')
    ax1.axhline(2.725, color=GREEN, ls='--', lw=0.8); ax1.text(1e-19, 5, 'CMB 2.7 K', fontsize=8, color=GREEN)
    ax1.set_xlabel('black-hole mass (solar masses)')
    ax1.legend(fontsize=8, loc='center right')
    ax1.set_title(r'$T_H \propto 1/M$, $S_{BH} \propto M^2$ (area/4 in Planck units)', fontsize=9)
    save('DBR-3-hawking')


# ===================================================================== Daylight
@fig('DAY-1-illuminance')
def day_lux():
    items = [('brightest sunlight', 120000), ('AM1.5 global (1000 W/m²)', 109880), ('clear-sky shade, midday', 20000),
             ('overcast day, midday', 1500), ('sunrise/sunset, clear', 400), ('overcast, sunset', 40),
             ('full Moon', 0.25), ('quarter Moon', 0.01), ('starlight + airglow', 0.002), ('Venus at brightest', 0.00014),
             ('starlight, overcast', 0.0001)]
    f, ax = plt.subplots(figsize=(6.0, 3.6))
    y = np.arange(len(items))[::-1]
    cols = [ORANGE if v >= 40 else BLUE for _, v in items]
    ax.barh(y, [np.log10(v) + 4.5 for _, v in items], left=-4.5, color=cols, alpha=0.8)
    ax.set_yticks(y); ax.set_yticklabels([n for n, _ in items], fontsize=7.5)
    ax.set_xlabel(r'$\log_{10}$(illuminance / lux)')
    ax.set_xlim(-4.5, 5.5)
    ax.set_title('nine orders of magnitude between noon sun and an overcast night', fontsize=9)
    save('DAY-1-illuminance')


@fig('DAY-2-daylength')
def day_len():
    d = np.arange(1, 366)
    dec = np.radians(-23.44) * np.cos(2 * np.pi * (d + 10) / 365)
    f, ax = plt.subplots(figsize=(6.2, 3.3))
    for lat, col in [(0, GREY), (31.8, BLUE), (52, GREEN), (66.6, ORANGE), (78, RED)]:
        ph = np.radians(lat)
        x = (np.sin(np.radians(-0.833)) - np.sin(ph) * np.sin(dec)) / (np.cos(ph) * np.cos(dec))
        H = np.degrees(np.arccos(np.clip(x, -1, 1)))
        ax.plot(d, 2 * H / 15, color=col, lw=1.8, label=f'{lat}° N')
    ax.set_xlabel('day of the year'); ax.set_ylabel('hours of daylight')
    ax.set_ylim(0, 24.5); ax.set_xlim(1, 365)
    ax.legend(fontsize=7.5, loc='center left', bbox_to_anchor=(1.0, 0.5))
    ax.set_title('day length (Sun\'s upper limb above the horizon, with refraction)', fontsize=9)
    save('DAY-2-daylength')


@fig('DAY-3-elevation')
def day_elev():
    h = np.linspace(0.5, 90, 300)
    z = np.radians(90 - h)
    AM = 1 / (np.cos(z) + 0.50572 * (96.07995 - np.degrees(z)) ** -1.6364)   # Kasten-Young
    In = 1353 * 0.7 ** (AM ** 0.678)        # Meinel, W/m^2
    Edir = In * np.cos(z) * 93                # lux, luminous efficacy ~93 lm/W
    f, ax = plt.subplots(figsize=(5.4, 3.2))
    ax.plot(h, Edir / 1000, color=ORANGE, lw=2, label='direct sun on a horizontal surface')
    ax.plot(h, 1353 * 93 * np.cos(z) / 1000, color=GREY, ls='--', lw=1, label='same, without atmosphere')
    ax.set_xlabel('solar elevation (degrees)'); ax.set_ylabel('illuminance (thousand lux)')
    ax.legend(fontsize=8)
    ax.set_title('the atmosphere matters most when the Sun is low (air mass)', fontsize=9)
    save('DAY-3-elevation')


@fig('DAY-4-terminator')
def day_term():
    lon = np.linspace(-180, 180, 361); lat = np.linspace(-90, 90, 181)
    L, B = np.meshgrid(np.radians(lon), np.radians(lat))
    dec = np.radians(9.4)   # mid-April
    subsolar_lon = np.radians(-15.0)   # 13:00 UTC
    cosz = np.sin(B) * np.sin(dec) + np.cos(B) * np.cos(dec) * np.cos(L - subsolar_lon)
    f, ax = plt.subplots(figsize=(6.0, 3.1))
    ax.contourf(lon, lat, np.degrees(np.arcsin(np.clip(cosz, -1, 1))), levels=[-90, -18, -12, -6, -0.833, 90],
                colors=['#1b2a49', '#2f4b7c', '#4f6fa8', '#8fa8d6', '#fff2c6'])
    ax.plot(np.degrees(subsolar_lon), np.degrees(dec), '*', color=ORANGE, ms=12)
    ax.set_xlabel('longitude'); ax.set_ylabel('latitude')
    ax.set_title('daylight and twilight zones, mid-April, 13:00 UTC (no coastlines)', fontsize=9)
    ax.text(100, -70, 'night', color='white', fontsize=9); ax.text(-40, 20, 'day', fontsize=9)
    save('DAY-4-terminator')


# ===================================================================== Decay product
def _bateman(halflives, N0, t):
    from scipy.linalg import expm
    lam = np.log(2) / np.array(halflives, dtype=float)
    n = len(lam)
    M = np.zeros((n, n))
    for i in range(n):
        M[i, i] = -lam[i]
        if i > 0:
            M[i, i - 1] = lam[i - 1]
    out = np.array([expm(M * tt) @ N0 for tt in t])
    return out * lam[None, :]          # activities


@fig('DPR-1-equilibria')
def dpr_eq():
    f, axs = plt.subplots(1, 2, figsize=(6.8, 3.1))
    t = np.linspace(0, 150, 300)            # hours
    A = _bateman([65.94, 6.0067], np.array([1.0, 0.0]), t)
    A_tc = A[:, 1] * 0.876                  # branching to Tc-99m
    axs[0].plot(t, A[:, 0] / A[0, 0], color=BLUE, lw=2, label='parent ⁹⁹Mo (66 h)')
    axs[0].plot(t, A_tc / A[0, 0], color=RED, lw=2, label='daughter ⁹⁹ᵐTc (6 h)')
    axs[0].set_xlabel('time (hours)'); axs[0].set_ylabel('activity / initial parent activity')
    axs[0].set_title('transient equilibrium (technetium generator)', fontsize=8.5)
    axs[0].legend(fontsize=7.5)
    t2 = np.linspace(0, 30, 300)            # days
    A2 = _bateman([1600 * 365.25, 3.8235], np.array([1.0, 0.0]), t2)
    axs[1].plot(t2, A2[:, 0] / A2[0, 0], color=BLUE, lw=2, label='parent ²²⁶Ra (1600 y)')
    axs[1].plot(t2, A2[:, 1] / A2[0, 0], color=RED, lw=2, label='daughter ²²²Rn (3.8 d)')
    axs[1].set_xlabel('time (days)')
    axs[1].set_title('secular equilibrium', fontsize=8.5)
    axs[1].legend(fontsize=7.5, loc='lower right')
    f.tight_layout()
    save('DPR-1-equilibria')


@fig('DPR-2-u238-chain')
def dpr_chain():
    chain = [('²³⁸U', 92, 146, '4.47 Gy'), ('²³⁴Th', 90, 144, '24 d'), ('²³⁴ᵐPa', 91, 143, '1.2 min'),
             ('²³⁴U', 92, 142, '245 ky'), ('²³⁰Th', 90, 140, '75 ky'), ('²²⁶Ra', 88, 138, '1600 y'),
             ('²²²Rn', 86, 136, '3.8 d'), ('²¹⁸Po', 84, 134, '3.1 min'), ('²¹⁴Pb', 82, 132, '27 min'),
             ('²¹⁴Bi', 83, 131, '20 min'), ('²¹⁴Po', 84, 130, '164 μs'), ('²¹⁰Pb', 82, 128, '22 y'),
             ('²¹⁰Bi', 83, 127, '5.0 d'), ('²¹⁰Po', 84, 126, '138 d'), ('²⁰⁶Pb', 82, 124, 'stable')]
    f, ax = plt.subplots(figsize=(7.2, 4.6))
    for i, (lab, Z, N, hl) in enumerate(chain):
        col = GREEN if hl == 'stable' else BLUE
        ax.add_patch(Rectangle((N - 0.45, Z - 0.45), 0.9, 0.9, fc='#eef3f8' if col == BLUE else '#e6f4ea', ec=col))
        ax.text(N, Z + 0.12, lab, ha='center', va='center', fontsize=6.5)
        ax.text(N, Z - 0.22, hl, ha='center', va='center', fontsize=5.5, color=GREY)
        if i + 1 < len(chain):
            _, Z2, N2, _ = chain[i + 1]
            col2 = RED if Z2 < Z else ORANGE
            ax.annotate('', xy=(N2 + 0.3 * np.sign(N - N2) * (N != N2), Z2 + 0.3 * np.sign(Z - Z2)),
                        xytext=(N - 0.3 * np.sign(N - N2) * (N != N2), Z - 0.3 * np.sign(Z - Z2)),
                        arrowprops=dict(arrowstyle='->', color=col2, lw=1.6))
    ax.set_xlim(123, 147.5); ax.set_ylim(81, 93.8); ax.set_aspect('equal')
    ax.set_xlabel('neutron number N'); ax.set_ylabel('proton number Z')
    ax.text(124, 92.6, 'red: α (Z−2, N−2)   orange: β⁻ (Z+1, N−1)', fontsize=7.5)
    ax.set_title('uranium series: 8 α and 6 β⁻ decays from ²³⁸U to ²⁰⁶Pb', fontsize=9)
    save('DPR-2-u238-chain')


@fig('DPR-3-mantle')
def dpr_mantle():
    # Th-232, Ra-228, Ac-228, Th-228, Ra-224, Rn-220, Po-216, Pb-212, Bi-212 (years)
    y = 365.25
    hl = [1.405e10, 5.75, 6.15 / 24 / y, 1.9116, 3.6319 / y, 55.6 / 86400 / y, 0.145 / 86400 / y, 10.64 / 24 / y, 60.55 / 1440 / y]
    lam = np.log(2) / np.array(hl)
    N0 = np.zeros(9); N0[0] = 1 / lam[0]; N0[3] = 1 / lam[3]     # chemically pure thorium, equal Th activities
    t = np.concatenate([np.linspace(0, 0.2, 80), np.linspace(0.2, 40, 300)])
    A = _bateman(hl, N0, t)
    total = A.sum(axis=1)
    f, ax = plt.subplots(figsize=(5.4, 3.2))
    ax.plot(t, total / total[-1], color=BLUE, lw=2)
    ax.set_xscale('symlog', linthresh=0.2)
    ax.set_xlabel('years since the thorium was purified'); ax.set_ylabel('total activity / final equilibrium value')
    ax.set_title('thorium: short daughters grow in within weeks; Ra-228 refills over decades', fontsize=8.5)
    save('DPR-3-mantle')


# ===================================================================== Diffuse sky radiation
@fig('DSR-1-spectrum')
def dsr_spec():
    lam = np.linspace(0.38, 0.75, 300)   # micrometres
    h, c, k = 6.626e-34, 2.998e8, 1.381e-23
    B = 1 / (lam ** 5 * (np.exp(h * c / (lam * 1e-6 * k * 5778)) - 1))
    tau = 0.0088 * lam ** -4.05
    sky = B * lam ** -4
    sunset = B * np.exp(-tau * 38)
    f, ax = plt.subplots(figsize=(5.6, 3.3))
    ax.plot(lam * 1000, B / B.max(), color=ORANGE, lw=2, label='sunlight above the atmosphere')
    ax.plot(lam * 1000, sky / sky.max(), color=BLUE, lw=2, label=r'clear sky (Rayleigh, $\propto\lambda^{-4}$)')
    ax.plot(lam * 1000, sunset / sunset.max(), color=RED, lw=2, label='Sun at the horizon (air mass 38)')
    ax.set_xlabel('wavelength (nm)'); ax.set_ylabel('relative spectral radiance')
    ax.legend(fontsize=7.5)
    ax.set_title('scattering removes blue from the beam and puts it into the sky', fontsize=9)
    save('DSR-1-spectrum')


@fig('DSR-2-polarization')
def dsr_pol():
    th = np.linspace(0, 180, 300)
    t = np.radians(th)
    P = np.sin(t) ** 2 / (1 + np.cos(t) ** 2)
    I = (1 + np.cos(t) ** 2) / 2
    f, ax = plt.subplots(figsize=(5.2, 3.1))
    ax.plot(th, P, color=BLUE, lw=2, label=r'degree of polarization $\sin^2\theta/(1+\cos^2\theta)$')
    ax.plot(th, I, color=ORANGE, lw=2, label=r'scattered intensity $\propto(1+\cos^2\theta)$')
    ax.axvline(90, color=GREY, ls=':')
    ax.set_xlabel('scattering angle from the Sun (degrees)'); ax.set_ylim(0, 1.05)
    ax.legend(fontsize=7.5, loc='lower center')
    ax.set_title('Rayleigh scattering: sky light is most polarized 90° from the Sun', fontsize=9)
    save('DSR-2-polarization')


@fig('DSR-3-ghi')
def dsr_ghi():
    hrs = np.linspace(5.5, 18.5, 300)
    lat = np.radians(31.8); dec = np.radians(23.44)
    H = np.radians(15 * (hrs - 12))
    cz = np.sin(lat) * np.sin(dec) + np.cos(lat) * np.cos(dec) * np.cos(H)
    cz = np.clip(cz, 0, None)
    AM = np.where(cz > 0.01, 1 / (cz + 0.50572 * (96.07995 - np.degrees(np.arccos(np.clip(cz, 0, 1)))) ** -1.6364), np.inf)
    DNI = np.where(cz > 0.01, 1353 * 0.7 ** (AM ** 0.678), 0)
    DHI = np.where(cz > 0.01, 0.1 * 1353 * cz ** 0.8 + 20 * (cz > 0.01), 0)
    f, ax = plt.subplots(figsize=(7.0, 3.2))
    ax.plot(hrs, DNI, color=ORANGE, lw=1.5, ls='--', label='DNI (direct, normal to the beam)')
    ax.plot(hrs, DNI * cz, color=RED, lw=2, label='direct horizontal = DNI·cos z')
    ax.plot(hrs, DHI, color=BLUE, lw=2, label='DHI (diffuse horizontal, model)')
    ax.plot(hrs, DHI + DNI * cz, color=INK, lw=2, label='GHI = DHI + DNI·cos z')
    ax.set_xlabel('local solar time (hours)'); ax.set_ylabel('irradiance (W/m²)')
    ax.set_title('clear summer day at 31.8° N (simple model)', fontsize=9)
    ax.legend(fontsize=7, loc='upper left', bbox_to_anchor=(1.0, 1.0))
    save('DSR-3-ghi')


@fig('DSR-4-tilt')
def dsr_tilt():
    b = np.linspace(0, 90, 200)
    br = np.radians(b)
    f, ax = plt.subplots(figsize=(5.0, 3.0))
    ax.plot(b, (1 + np.cos(br)) / 2, color=BLUE, lw=2, label=r'sky view factor $R_d=(1+\cos\beta)/2$')
    ax.plot(b, 0.2 * (1 - np.cos(br)) / 2, color=GREEN, lw=2, label=r'ground reflection $R_r=\rho(1-\cos\beta)/2$, $\rho=0.2$')
    ax.set_xlabel(r'tilt of the surface $\beta$ (degrees)'); ax.set_ylabel('factor')
    ax.legend(fontsize=7.5)
    ax.set_title('isotropic sky: a vertical wall sees half the sky', fontsize=9)
    save('DSR-4-tilt')


# ===================================================================== Diffusion equation
@fig('DFE-1-gaussian')
def dfe_gauss():
    rng = np.random.default_rng(8)
    x = np.linspace(-6, 6, 400)
    f, ax = plt.subplots(figsize=(5.6, 3.3))
    walkers = np.zeros(20000)
    D = 0.5
    t_prev = 0
    for t, col in [(0.25, RED), (1.0, ORANGE), (4.0, BLUE)]:
        steps = int((t - t_prev) / 0.01)
        for _ in range(steps):
            walkers += rng.choice([-0.1, 0.1], size=walkers.size)
        t_prev = t
        ax.hist(walkers, bins=np.arange(-6.1, 6.11, 0.2), density=True, color=col, alpha=0.25)
        ax.plot(x, np.exp(-x ** 2 / (4 * D * t)) / np.sqrt(4 * np.pi * D * t), color=col, lw=2, label=f't = {t}')
    ax.set_xlabel('x'); ax.set_ylabel(r'density $\phi(x,t)$')
    ax.set_title(r'random walkers (histograms) vs $\phi=(4\pi Dt)^{-1/2}e^{-x^2/4Dt}$', fontsize=9)
    ax.legend(fontsize=8)
    save('DFE-1-gaussian')


@fig('DFE-2-msd')
def dfe_msd():
    rng = np.random.default_rng(9)
    f, axs = plt.subplots(1, 2, figsize=(6.8, 3.1))
    for k in range(6):
        steps = rng.normal(size=(2000, 2))
        path = np.cumsum(steps, axis=0)
        axs[0].plot(path[:, 0], path[:, 1], lw=0.6)
    axs[0].set_aspect('equal'); axs[0].set_title('six Brownian paths (2000 steps)', fontsize=9)
    axs[0].set_xticks([]); axs[0].set_yticks([])
    W = np.cumsum(rng.normal(size=(3000, 500)), axis=1)
    msd = (W ** 2).mean(axis=0)
    n = np.arange(1, 501)
    axs[1].loglog(n, msd, color=BLUE, lw=2, label='simulated ⟨x²⟩')
    axs[1].loglog(n, n, color=RED, ls='--', label='⟨x²⟩ = 2Dt (slope 1)')
    axs[1].set_xlabel('time (steps)'); axs[1].set_ylabel('mean-square displacement')
    axs[1].legend(fontsize=8)
    f.tight_layout()
    save('DFE-2-msd')


@fig('DFE-3-modes')
def dfe_modes():
    x = np.linspace(0, 1, 400)
    D = 1e-3
    f, ax = plt.subplots(figsize=(5.4, 3.2))
    for t, col in [(0, INK), (20, BLUE), (100, GREEN), (400, RED)]:
        u = np.sin(np.pi * x) * np.exp(-D * np.pi ** 2 * t) + 0.5 * np.sin(8 * np.pi * x) * np.exp(-D * (8 * np.pi) ** 2 * t)
        ax.plot(x, u, color=col, lw=1.6, label=f't = {t}')
    ax.set_xlabel('x'); ax.set_ylabel('φ')
    ax.set_title(r'each Fourier mode decays as $e^{-Dk^2t}$: fine detail disappears first', fontsize=9)
    ax.legend(fontsize=8)
    save('DFE-3-modes')


@fig('DFE-4-nonlinear')
def dfe_nonlin():
    x = np.linspace(-4, 4, 600)
    f, ax = plt.subplots(figsize=(5.4, 3.2))
    for t, col in [(0.2, RED), (1.0, BLUE)]:
        # Barenblatt for D = phi (m = 2), 1-D: phi = t^{-1/3} (C - x^2/(12 t^{2/3}))_+
        C = 1.0
        ph = t ** (-1 / 3) * np.clip(C - x ** 2 / (12 * t ** (2 / 3)), 0, None)
        mass = np.trapezoid(ph, x)
        ax.plot(x, ph, color=col, lw=2, label=f'nonlinear D ∝ φ, t = {t}')
        g = mass * np.exp(-x ** 2 / (4 * 0.5 * t)) / np.sqrt(4 * np.pi * 0.5 * t)
        ax.plot(x, g, color=col, lw=1, ls='--', label=f'linear, t = {t}')
    ax.set_xlabel('x'); ax.set_ylabel('φ')
    ax.set_title('nonlinear (porous-medium) diffusion: a sharp front moving at finite speed', fontsize=8.5)
    ax.legend(fontsize=7.5)
    save('DFE-4-nonlinear')


# ===================================================================== Discovery of nuclear fission
@fig('DNF-1-liquid-drop')
def dnf_drop():
    eps = np.linspace(0, 1.0, 300)
    f, ax = plt.subplots(figsize=(5.4, 3.2))
    for x, col in [(0.5, GREEN), (0.7, BLUE), (0.9, ORANGE), (1.05, RED)]:
        dE = (2 / 5) * eps ** 2 * (1 - x) - (4 / 105) * eps ** 3 * (1 + 2 * x)
        ax.plot(eps, dE * 100, color=col, lw=2, label=f'fissility x = {x}')
    ax.axhline(0, color=GREY, lw=0.6)
    ax.set_xlabel(r'deformation $\varepsilon$ (stretching of the drop)')
    ax.set_ylabel(r'energy change / $E_S$ (×100)')
    ax.set_title(r'liquid drop: surface tension resists stretching, charge favours it ($x = E_C/2E_S$)', fontsize=8.5)
    ax.legend(fontsize=7.5)
    save('DNF-1-liquid-drop')


@fig('DNF-2-binding')
def dnf_bind():
    A = np.arange(20, 260)
    Z = A / (1.98 + 0.0155 * A ** (2 / 3))
    av, as_, ac, aa = 15.75, 17.8, 0.711, 23.7
    B = av * A - as_ * A ** (2 / 3) - ac * Z * (Z - 1) / A ** (1 / 3) - aa * (A - 2 * Z) ** 2 / A
    f, ax = plt.subplots(figsize=(5.4, 3.2))
    ax.plot(A, B / A, color=BLUE, lw=2)
    def ba(a):
        z = a / (1.98 + 0.0155 * a ** (2 / 3))
        return (av * a - as_ * a ** (2 / 3) - ac * z * (z - 1) / a ** (1 / 3) - aa * (a - 2 * z) ** 2 / a) / a
    for a, lab in [(236, 'U-236'), (141, 'Ba-141'), (92, 'Kr-92')]:
        ax.plot(a, ba(a), 'o', color=RED)
        ax.text(a + 3, ba(a) + 0.05, lab, fontsize=8, color=RED)
    avg = (141 * ba(141) + 92 * ba(92)) / 233
    ax.axhline(avg, color=GREEN, ls='--', lw=0.8)
    ax.annotate('', xy=(236, avg), xytext=(236, ba(236)), arrowprops=dict(arrowstyle='<->', color=GREEN, lw=1.5))
    ax.text(150, 7.25, f'fragments: {avg:.2f}, uranium: {ba(236):.2f} MeV/nucleon\ndifference ≈ {avg - ba(236):.2f} MeV × 236 ≈ {236 * (avg - ba(236)):.0f} MeV', fontsize=7.5, color=GREEN)
    ax.set_xlabel('mass number A'); ax.set_ylabel('binding energy per nucleon (MeV)')
    ax.set_ylim(7.0, 9.0)
    ax.set_title('semi-empirical mass formula (liquid drop)', fontsize=9)
    save('DNF-2-binding')


@fig('DNF-3-yield')
def dnf_yield():
    A = np.arange(70, 166)
    y = 6.0 * (np.exp(-(A - 95) ** 2 / (2 * 5.8 ** 2)) + np.exp(-(A - 139) ** 2 / (2 * 5.8 ** 2))) + 0.01
    f, ax = plt.subplots(figsize=(5.4, 3.0))
    ax.semilogy(A, y, color=BLUE, lw=2)
    for a, lab in [(140, 'Ba-140'), (92, 'Kr-92'), (139, 'La-139')]:
        pass
    ax.axvline(140, color=RED, ls=':'); ax.text(141, 0.03, 'barium\n(Z = 56)', color=RED, fontsize=8)
    ax.axvline(92, color=GREEN, ls=':'); ax.text(76, 0.03, 'krypton\n(Z = 36)', color=GREEN, fontsize=8)
    ax.set_xlabel('mass number of fragment'); ax.set_ylabel('yield (% per fission)')
    ax.set_title('thermal-neutron fission of U-235: asymmetric split (schematic double hump)', fontsize=8.5)
    save('DNF-3-yield')


@fig('DNF-4-timeline')
def dnf_time():
    ev = [('1896', 'Becquerel: uranium salts emit rays'), ('1898', 'M. and P. Curie: polonium and radium'),
          ('1911', 'Rutherford: the atomic nucleus'), ('1918', 'Hahn and Meitner: protactinium'),
          ('1919', 'Rutherford: nitrogen transmuted into oxygen'), ('1932', 'Chadwick: the neutron'),
          ('1934', 'Fermi irradiates uranium with neutrons; Noddack objects'), ('1934', 'Meitner, Hahn, Strassmann begin'),
          ('Jul 1938', 'Meitner flees Germany'), ('Dec 1938', 'Hahn and Strassmann: the "radium" is barium'),
          ('Jan 1939', 'Meitner and Frisch: explanation, energy, the word "fission"'),
          ('Sep 1939', 'Bohr and Wheeler: theory of fission'), ('1940', 'McMillan and Abelson: neptunium'),
          ('Nov 1945', 'Nobel Prize in Chemistry (1944) to Hahn alone')]
    f, ax = plt.subplots(figsize=(6.0, 4.4))
    n = len(ev)
    ax.plot([0, 0], [0, n - 1], color=GREY, lw=1)
    for k, (yr, lab) in enumerate(ev):
        y = n - 1 - k
        ax.plot(0, y, 'o', color=RED if '193' in yr and yr not in ('1932',) else BLUE, ms=5)
        ax.text(-0.15, y, yr, ha='right', va='center', fontsize=7.5)
        ax.text(0.15, y, lab, ha='left', va='center', fontsize=7.5)
    ax.set_xlim(-1.6, 6.0); ax.set_ylim(-0.6, n - 0.4); ax.axis('off')
    ax.set_title('from radioactivity to fission', fontsize=9)
    save('DNF-4-timeline')


@fig('DWW-1-speeds')
def dww_speeds():
    hl = np.linspace(0.005, 1.0, 600)          # h / lambda
    kh = 2 * np.pi * hl
    th = np.tanh(kh)
    n = 0.5 * (1 + 2 * kh / np.sinh(2 * kh))
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.2))
    # left: normalised by sqrt(g h)
    cp = np.sqrt(th / kh)
    axs[0].plot(hl, cp, color=BLUE, lw=2, label='phase $c_p$')
    axs[0].plot(hl, n * cp, color=RED, lw=2, label='group $c_g$')
    axs[0].axhline(1, color=INK, ls='--', lw=1, label=r'$\sqrt{gh}$')
    axs[0].plot(hl, np.sqrt(1 / kh), color=BLUE, ls=':', lw=1)
    axs[0].plot(hl, 0.5 * np.sqrt(1 / kh), color=RED, ls=':', lw=1)
    axs[0].set_ylim(0, 1.15); axs[0].set_xlim(0, 1)
    axs[0].set_xlabel(r'$h/\lambda$'); axs[0].set_ylabel(r'$c\,/\sqrt{gh}$')
    axs[0].set_title('fixed depth, varying wavelength', fontsize=9)
    axs[0].legend(fontsize=8, loc='upper right')
    # right: normalised by deep-water speed sqrt(g lambda / 2 pi)
    cp2 = np.sqrt(th)
    axs[1].plot(hl, cp2, color=BLUE, lw=2, label='phase $c_p$')
    axs[1].plot(hl, n * cp2, color=RED, lw=2, label='group $c_g$')
    axs[1].plot(hl, np.sqrt(kh), color=INK, ls='--', lw=1, label=r'$\sqrt{gh}$')
    axs[1].axhline(1, color=BLUE, ls=':', lw=1); axs[1].axhline(0.5, color=RED, ls=':', lw=1)
    for x, lab in [(0.05, r'$\lambda/20$'), (0.5, r'$\lambda/2$')]:
        for a in axs:
            a.axvline(x, color=GREY, lw=0.8)
        axs[1].text(x + 0.01, 1.12, lab, fontsize=8, color=GREY)
    axs[1].set_ylim(0, 1.2); axs[1].set_xlim(0, 1)
    axs[1].set_xlabel(r'$h/\lambda$'); axs[1].set_ylabel(r'$c\,/\sqrt{g\lambda/2\pi}$')
    axs[1].set_title('fixed wavelength, varying depth', fontsize=9)
    axs[1].legend(fontsize=8, loc='lower right')
    f.tight_layout()
    save('DWW-1-speeds')


@fig('DWW-2-group')
def dww_group():
    g = 9.81
    k1, k2 = 1.0, 1.12
    w1, w2 = np.sqrt(g * k1), np.sqrt(g * k2)
    x = np.linspace(0, 160, 2000)
    t = np.linspace(0, 60, 1500)
    f, axs = plt.subplots(2, 1, figsize=(6.6, 4.2))
    eta = np.sin(k1 * x) + np.sin(k2 * x)
    env = 2 * np.abs(np.cos((k1 - k2) / 2 * x))
    axs[0].plot(x, eta, color=BLUE, lw=1)
    axs[0].plot(x, env, color=ORANGE, lw=1.2); axs[0].plot(x, -env, color=ORANGE, lw=1.2)
    axs[0].set_xlabel('x (m)  at t = 0'); axs[0].set_yticks([])
    Lg = 2 * np.pi / (k2 - k1)
    axs[0].set_title(f'in space: group length {Lg:.0f} m holds {Lg / (2*np.pi/((k1+k2)/2)):.1f} waves', fontsize=9)
    eta_t = np.sin(-w1 * t) + np.sin(-w2 * t)
    env_t = 2 * np.abs(np.cos((w1 - w2) / 2 * t))
    axs[1].plot(t, eta_t, color=BLUE, lw=1)
    axs[1].plot(t, env_t, color=ORANGE, lw=1.2); axs[1].plot(t, -env_t, color=ORANGE, lw=1.2)
    Tg = 2 * np.pi / (w2 - w1)
    axs[1].set_xlabel('t (s)  at x = 0'); axs[1].set_yticks([])
    axs[1].set_title(f'in time: group duration {Tg:.0f} s holds {Tg / (2*np.pi/((w1+w2)/2)):.1f} waves  (ratio $c_g/c_p$ = 1/2)', fontsize=9)
    f.tight_layout()
    save('DWW-2-group')


@fig('DWW-3-capillary')
def dww_capillary():
    g, sig, rho = 9.81, 0.074, 1000.0
    lam = np.logspace(-3.3, -0.7, 600)          # metres
    k = 2 * np.pi / lam
    w = np.sqrt(g * k + sig / rho * k ** 3)
    cp = w / k
    cg = (g + 3 * sig / rho * k ** 2) / (2 * w)
    f, ax = plt.subplots(figsize=(5.8, 3.4))
    ax.loglog(lam * 100, cp * 100, color=BLUE, lw=2, label='phase $c_p$')
    ax.loglog(lam * 100, cg * 100, color=RED, lw=2, label='group $c_g$')
    ax.loglog(lam * 100, np.sqrt(g / k) * 100, color=BLUE, ls='--', lw=1, label='gravity only')
    ax.loglog(lam * 100, np.sqrt(sig / rho * k) * 100, color=BLUE, ls='-.', lw=1, label='capillary only')
    km = np.sqrt(rho * g / sig)
    cmin = (4 * g * sig / rho) ** 0.25
    ax.plot([2 * np.pi / km * 100], [cmin * 100], 'o', color=INK)
    ax.annotate(f'minimum: {cmin*100:.1f} cm/s\nat λ = {2*np.pi/km*100:.2f} cm', (2*np.pi/km*100, cmin*100),
                xytext=(0.5, 12.5), fontsize=8, arrowprops=dict(arrowstyle='->', color=INK))
    ax.axvspan(lam[0] * 100, 0.4, color=GREEN, alpha=0.08); ax.axvspan(7, lam[-1] * 100, color=ORANGE, alpha=0.08)
    ax.text(0.06, 11, 'capillary', fontsize=8, color=GREEN); ax.text(9, 11, 'gravity', fontsize=8, color=ORANGE)
    ax.set_ylim(10, 200)
    ax.set_xlabel('wavelength λ (cm)'); ax.set_ylabel('speed (cm/s)')
    ax.set_title('gravity–capillary waves on deep water (σ = 0.074 N/m)', fontsize=9)
    ax.legend(fontsize=7, loc='upper right', ncol=2)
    save('DWW-3-capillary')


@fig('DWW-4-wavelength')
def dww_wavelength():
    from scipy.optimize import brentq
    g = 9.81
    T = np.linspace(2, 20, 200)
    f, ax = plt.subplots(figsize=(5.6, 3.3))
    for h, col in [(5, RED), (20, ORANGE), (50, GREEN), (200, BLUE)]:
        lam = [brentq(lambda L: g * T_ ** 2 / (2 * np.pi) * np.tanh(2 * np.pi * h / L) - L, 1e-3, 2000) for T_ in T]
        ax.plot(T, lam, color=col, lw=2, label=f'h = {h} m')
        ax.plot(T, T * np.sqrt(g * h), color=col, ls=':', lw=0.8)
    ax.plot(T, g * T ** 2 / (2 * np.pi), color=INK, ls='--', lw=1.2, label=r'deep water $gT^2/2\pi$')
    ax.set_xlim(2, 20); ax.set_ylim(0, 450)
    ax.set_xlabel('period T (s)'); ax.set_ylabel('wavelength λ (m)')
    ax.set_title(r'solving $\lambda = \frac{gT^2}{2\pi}\tanh\frac{2\pi h}{\lambda}$ (dotted: $T\sqrt{gh}$)', fontsize=9)
    ax.legend(fontsize=8)
    save('DWW-4-wavelength')


def _sellmeier(lam_um, B, C):
    l2 = np.asarray(lam_um) ** 2
    return np.sqrt(1 + sum(b * l2 / (l2 - c) for b, c in zip(B, C)))


_GLASS = {
    'N-BK7 (crown)': ([1.03961212, 0.231792344, 1.01046945], [0.00600069867, 0.0200179144, 103.560653]),
    'SF11 (dense flint)': ([1.73759695, 0.313747346, 1.89878101], [0.013188707, 0.0623068142, 155.23629]),
    'fused silica': ([0.6961663, 0.4079426, 0.8974794], [0.0684043 ** 2, 0.1162414 ** 2, 9.896161 ** 2]),
}


def _wl_rgb(nm):
    import colorsys
    hue = np.interp(nm, [400, 450, 490, 530, 580, 620, 700], [0.78, 0.66, 0.5, 0.33, 0.15, 0.05, 0.0])
    return colorsys.hsv_to_rgb(hue, 1, 0.9)


@fig('DPS-1-raytrace')
def dps_raytrace():
    B, C = _GLASS['SF11 (dense flint)']
    alpha = np.radians(60)
    # equilateral prism, apex at top
    A = np.array([0, np.sqrt(3) / 2]); L = np.array([-0.5, 0]); R = np.array([0.5, 0])
    f, ax = plt.subplots(figsize=(6.2, 3.6))
    ax.add_patch(Polygon([A, L, R], closed=True, facecolor='#dfe9f5', edgecolor=INK, lw=1.2))
    # left face normal (outward) and right face normal
    def unit(v): return v / np.linalg.norm(v)
    nL = unit(np.array([-np.sqrt(3) / 2, 0.5])); nR = unit(np.array([np.sqrt(3) / 2, 0.5]))
    def refract(d, nrm, n1, n2):
        cosi = -np.dot(nrm, d); r = n1 / n2
        k = 1 - r * r * (1 - cosi * cosi)
        return r * d + (r * cosi - np.sqrt(k)) * nrm
    def hit(p, d, a, b):
        M = np.array([d, a - b]).T
        t, u = np.linalg.solve(M, a - p)
        return p + t * d
    P = 0.55 * L + 0.45 * A
    n_ref = _sellmeier(0.589, B, C)
    th0 = np.arcsin(n_ref * np.sin(alpha / 2))        # minimum-deviation incidence for yellow
    din = np.array([np.cos(th0 - np.pi / 6), np.sin(th0 - np.pi / 6)])
    start = P - 1.0 * din
    ax.plot([start[0], P[0]], [start[1], P[1]], color=INK, lw=2.2)
    ends = {}
    for nm in np.linspace(410, 690, 15):
        n = _sellmeier(nm / 1000, B, C)
        d1 = refract(din, nL, 1.0, n)
        Q = hit(P, d1, A, R)
        d2 = refract(d1, -nR, n, 1.0)
        col = _wl_rgb(nm)
        ax.plot([P[0], Q[0]], [P[1], Q[1]], color=col, lw=0.8, alpha=0.8)
        E = Q + 1.25 * d2
        ax.plot([Q[0], E[0]], [Q[1], E[1]], color=col, lw=1.6)
        ends[round(nm)] = E
    ax.text(start[0] - 0.05, start[1] - 0.12, 'white light', fontsize=8)
    ax.text(ends[690][0] + 0.03, ends[690][1], 'red (690 nm)', fontsize=8, color=_wl_rgb(690), va='center')
    ax.text(ends[410][0] + 0.03, ends[410][1] - 0.05, 'violet (410 nm)', fontsize=8, color=_wl_rgb(410), va='center')
    ax.text(-0.08, 0.62, '60°', fontsize=8)
    ax.set_aspect('equal'); ax.set_xlim(-1.5, 2.3); ax.set_ylim(-0.95, 1.0); ax.axis('off')
    ax.set_title('SF11 equilateral prism near minimum deviation (rays traced with Snell\'s law)', fontsize=9)
    save('DPS-1-raytrace')


@fig('DPS-2-deviation')
def dps_deviation():
    B, C = _GLASS['N-BK7 (crown)']
    alpha = np.radians(60)
    th0 = np.radians(np.linspace(25, 89, 500))
    f, ax = plt.subplots(figsize=(5.8, 3.4))
    for nm in [436, 486, 589, 656, 760]:
        n = _sellmeier(nm / 1000, B, C)
        inner = alpha - np.arcsin(np.sin(th0) / n)
        arg = n * np.sin(inner)
        ok = np.abs(arg) < 1
        dlt = np.degrees(th0[ok] + np.arcsin(arg[ok]) - alpha)
        ax.plot(np.degrees(th0[ok]), dlt, color=_wl_rgb(min(nm, 699)), lw=2, label=f'{nm} nm  (n = {n:.4f})')
        dm = 2 * np.degrees(np.arcsin(n * np.sin(alpha / 2))) - 60
        tm = (dm + 60) / 2
        ax.plot([tm], [dm], 'o', color=INK, ms=3)
    ax.set_xlabel(r'angle of incidence $\theta_0$ (deg)'); ax.set_ylabel(r'deviation $\delta$ (deg)')
    ax.set_title('N-BK7, apex 60°: dots mark minimum deviation', fontsize=9)
    ax.legend(fontsize=7)
    save('DPS-2-deviation')


@fig('DPS-3-index')
def dps_index():
    lam = np.linspace(0.36, 1.6, 500)
    f, ax = plt.subplots(figsize=(5.8, 3.3))
    for (name, (B, C)), col in zip(_GLASS.items(), [BLUE, RED, GREEN]):
        ax.plot(lam * 1000, _sellmeier(lam, B, C), color=col, lw=2, label=name)
    ax.axvspan(400, 700, color=ORANGE, alpha=0.08)
    ax.text(470, 1.86, 'visible', fontsize=8, color=ORANGE)
    ax.set_xlabel('wavelength λ (nm)'); ax.set_ylabel('refractive index n')
    ax.set_title('Sellmeier dispersion curves: n falls with λ, steepest toward the UV', fontsize=9)
    ax.legend(fontsize=8)
    save('DPS-3-index')


@fig('DPS-4-newton')
def dps_newton():
    f, ax = plt.subplots(figsize=(6.6, 2.8))
    ax.add_patch(Rectangle((0, 0.9), 0.08, 0.6, color=INK))
    ax.add_patch(Rectangle((0, 0.0), 0.08, 0.8, color=INK))
    ax.text(-0.05, 1.6, 'shutter hole', fontsize=8)
    ax.plot([-0.8, 0.04], [0.85, 0.85], color='#c9a400', lw=2)
    ax.text(-0.8, 0.95, 'sunlight', fontsize=8)
    p1 = Polygon([[0.5, 0.45], [0.8, 1.25], [1.1, 0.45]], closed=True, facecolor='#dfe9f5', edgecolor=INK)
    ax.add_patch(p1)
    ax.plot([0.04, 0.68], [0.85, 0.85], color='#c9a400', lw=2)
    for nm, y in [(420, 0.05), (480, 0.2), (530, 0.35), (580, 0.5), (650, 0.68)]:
        ax.plot([0.68, 2.0], [0.85, y], color=_wl_rgb(nm), lw=1.5)
    ax.add_patch(Rectangle((2.0, -0.05), 0.05, 0.42, color=INK))
    ax.add_patch(Rectangle((2.0, 0.45), 0.05, 0.4, color=INK))
    ax.text(1.85, 0.92, 'board with small hole', fontsize=8)
    ax.add_patch(Rectangle((3.0, -0.05), 0.05, 0.3, color=INK))
    ax.add_patch(Rectangle((3.0, 0.32), 0.05, 0.5, color=INK))
    ax.plot([2.05, 3.0], [0.41, 0.285], color=_wl_rgb(580), lw=2)
    p2 = Polygon([[3.4, 0.0], [3.7, 0.8], [4.0, 0.0]], closed=True, facecolor='#dfe9f5', edgecolor=INK)
    ax.add_patch(p2)
    ax.plot([3.05, 3.58], [0.285, 0.25], color=_wl_rgb(580), lw=2)
    ax.plot([3.85, 4.8], [0.25, -0.15], color=_wl_rgb(580), lw=2)
    ax.text(3.95, 0.35, 'refracted again,\nbut no new colours', fontsize=8)
    ax.text(0.55, -0.25, 'first prism: spectrum', fontsize=8)
    ax.text(2.9, -0.4, 'second prism: one colour in, same colour out', fontsize=8)
    ax.set_xlim(-0.9, 5.0); ax.set_ylim(-0.5, 1.8); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title("Newton's experimentum crucis (1666–1672, schematic)", fontsize=9)
    save('DPS-4-newton')


@fig('DMD-1-ladder')
def dmd_ladder():
    objs = [('Hyades', 47.0), ('Pleiades', 136.0), ('Orion Nebula', 414.0), ('Galactic Centre', 8.2e3),
            ('LMC', 49.6e3), ('SMC', 62e3), ('Andromeda (M31)', 7.6e5), ('M81', 3.6e6),
            ('Virgo cluster', 16.5e6), ('Coma cluster', 1.0e8)]
    d = np.logspace(0, 9, 300)
    f, ax = plt.subplots(figsize=(6.0, 3.6))
    ax.semilogx(d, 5 * np.log10(d) - 5, color=BLUE, lw=2)
    for i, (name, dd) in enumerate(objs):
        mu = 5 * np.log10(dd) - 5
        ax.plot(dd, mu, 'o', color=RED, ms=4)
        off = (-62, 4) if name == 'SMC' else (6, -10 + (i % 2) * 2)
        ax.annotate(f'{name}  μ = {mu:.1f}', (dd, mu), xytext=off, textcoords='offset points', fontsize=7)
    ax.axhline(0, color=GREY, lw=0.8); ax.axvline(10, color=GREY, lw=0.8)
    ax.text(12, -4, 'd = 10 pc: μ = 0', fontsize=7, color=GREY)
    ax.set_xlabel('distance d (parsec)'); ax.set_ylabel('distance modulus μ = m − M')
    ax.set_title('every factor of 10 in distance adds 5 to μ', fontsize=9)
    ax.set_xlim(1, 1e10); ax.set_ylim(-6, 42)
    save('DMD-1-ladder')


@fig('DMD-2-visibility')
def dmd_visibility():
    d = np.logspace(0, 9, 300)
    mu = 5 * np.log10(d) - 5
    f, ax = plt.subplots(figsize=(6.0, 3.4))
    for M, lab, col in [(4.83, 'Sun-like star, M = +4.8', ORANGE), (-4.0, 'classical Cepheid, M ≈ −4', GREEN),
                        (-19.3, 'type Ia supernova, M ≈ −19.3', RED)]:
        ax.semilogx(d, M + mu, color=col, lw=2, label=lab)
    for m, lab in [(6, 'naked eye (m ≈ 6)'), (30, 'Hubble deep field (m ≈ 30)')]:
        ax.axhline(m, color=INK, ls='--', lw=0.9)
        ax.text(1e7 if m < 10 else 1.3, m - 1.3, lab, fontsize=7)
    ax.invert_yaxis()
    ax.set_xlabel('distance d (parsec)'); ax.set_ylabel('apparent magnitude m = M + μ')
    ax.set_title('how far each standard candle can be seen (brighter is up)', fontsize=9)
    ax.legend(fontsize=7, loc='lower left')
    save('DMD-2-visibility')


@fig('DMD-3-extinction')
def dmd_extinction():
    A = np.linspace(0, 30, 300)
    f, axs = plt.subplots(1, 2, figsize=(7.0, 3.0))
    axs[0].semilogy(A, 10 ** (A / 5), color=RED, lw=2)
    axs[0].set_xlabel(r'extinction $A_V$ (mag)'); axs[0].set_ylabel('naive distance / true distance')
    axs[0].set_title(r'ignoring extinction: $d_{naive}=d\,10^{A_V/5}$', fontsize=9)
    axs[0].axvline(30, color=GREY, lw=0.8)
    axs[0].text(17, 3, 'Galactic Centre\nin V band:\nA ≈ 30 mag', fontsize=7, color=GREY)
    lam = np.array([0.44, 0.55, 0.66, 0.80, 1.25, 1.65, 2.2])
    AV = 1.0
    x = 1 / lam
    rel = np.array([1.32, 1.0, 0.75, 0.60, 0.28, 0.18, 0.11])     # A_lambda / A_V, R_V = 3.1 (approx.)
    axs[1].plot(lam, rel * AV, 'o-', color=BLUE, lw=2)
    for l, r, b in zip(lam, rel, ['B', 'V', 'R', 'I', 'J', 'H', 'K']):
        axs[1].annotate(b, (l, r), xytext=(4, 4), textcoords='offset points', fontsize=8)
    axs[1].set_xlabel('wavelength (µm)'); axs[1].set_ylabel(r'$A_\lambda / A_V$')
    axs[1].set_title('dust dims blue light more than infrared', fontsize=9)
    f.tight_layout()
    save('DMD-3-extinction')


@fig('DMD-4-cosmology')
def dmd_cosmology():
    from scipy.integrate import quad
    c, H0 = 299792.458, 70.0
    z = np.logspace(-2, 0.3, 120)
    def dl(z, Om, OL):
        Ok = 1 - Om - OL
        I = quad(lambda x: 1 / np.sqrt(Om * (1 + x) ** 3 + Ok * (1 + x) ** 2 + OL), 0, z)[0]
        DH = c / H0
        if abs(Ok) < 1e-8:
            Dc = DH * I
        elif Ok > 0:
            Dc = DH / np.sqrt(Ok) * np.sinh(np.sqrt(Ok) * I)
        else:
            Dc = DH / np.sqrt(-Ok) * np.sin(np.sqrt(-Ok) * I)
        return (1 + z) * Dc
    mu = lambda d: 5 * np.log10(d) + 25
    ref = np.array([mu(dl(zz, 0.3, 0.7)) for zz in z])
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.1))
    axs[0].semilogx(z, ref, color=BLUE, lw=2, label='ΛCDM (Ωm = 0.3, ΩΛ = 0.7)')
    axs[0].semilogx(z, mu(c * z / H0), color=INK, ls='--', lw=1, label='Hubble law d = cz/H₀')
    axs[0].set_xlabel('redshift z'); axs[0].set_ylabel('μ (mag)')
    axs[0].set_title(r'$\mu = 5\log_{10}(d_L/\mathrm{Mpc}) + 25$', fontsize=9)
    axs[0].legend(fontsize=7)
    for (Om, OL), col, lab in [((1.0, 0.0), RED, 'matter only (Ωm = 1)'), ((0.0, 0.0), GREEN, 'empty (Ωm = 0)'),
                               ((0.3, 0.7), BLUE, 'ΛCDM')]:
        mm = np.array([mu(dl(zz, Om, OL)) for zz in z])
        axs[1].semilogx(z, mm - np.array([mu(dl(zz, 0.0, 0.0)) for zz in z]), color=col, lw=2, label=lab)
    axs[1].axhline(0, color=GREY, lw=0.8)
    axs[1].set_xlabel('redshift z'); axs[1].set_ylabel('μ − μ(empty), mag (+ = fainter)')
    axs[1].set_title('ΛCDM: distant SNe Ia fainter than in an empty universe', fontsize=8)
    axs[1].legend(fontsize=7)
    f.tight_layout()
    save('DMD-4-cosmology')


@fig('DUC-1-stress-strain')
def duc_stress_strain():
    K, n = 600.0, 0.22                     # Hollomon parameters (MPa), annealed steel-like
    et = np.linspace(1e-4, 0.55, 600)      # true strain
    st = K * et ** n
    e_eng = np.exp(et) - 1
    s_eng = st / np.exp(et)                # volume conservation: A = A0 exp(-eps)
    f, ax = plt.subplots(figsize=(6.0, 3.5))
    ax.plot(et, st, color=BLUE, lw=2, label='true stress vs true strain')
    iu = np.argmax(s_eng)
    ax.plot(e_eng[:iu + 1], s_eng[:iu + 1], color=RED, lw=2, label='engineering (nominal) curve')
    ax.plot(e_eng[iu], s_eng[iu], 'o', color=INK)
    ax.annotate(f'UTS: necking starts\n(true strain = n = {n})', (e_eng[iu], s_eng[iu]),
                xytext=(0.12, 140), fontsize=8, arrowprops=dict(arrowstyle='->', color=INK))
    # post-necking schematic drop of the nominal curve
    xd = np.linspace(e_eng[iu], 0.42, 60)
    yd = s_eng[iu] - 900 * (xd - e_eng[iu]) ** 2
    ax.plot(xd, yd, color=RED, lw=2, ls='--')
    ax.plot(xd[-1], yd[-1], 'x', color=RED, ms=8, mew=2)
    ax.text(xd[-1] + 0.015, yd[-1] - 10, 'fracture\n(%EL)', fontsize=8, color=RED)
    eb = np.linspace(0, 0.012, 50)
    ax.plot(eb, 30000 * eb, color=GREEN, lw=2, label='brittle (cast iron, glass)')
    ax.plot(eb[-1], 360, 'x', color=GREEN, ms=8, mew=2)
    ax.set_xlim(0, 0.6); ax.set_ylim(0, 620)
    ax.set_xlabel('strain'); ax.set_ylabel('stress (MPa)')
    ax.set_title(r'Hollomon law $\sigma = K\varepsilon^n$: ductile vs brittle', fontsize=9)
    ax.legend(fontsize=7, loc='lower right')
    save('DUC-1-stress-strain')


@fig('DUC-2-considere')
def duc_considere():
    K, n = 600.0, 0.22
    e = np.linspace(1e-3, 0.6, 400)                # engineering strain
    et = np.log1p(e)
    st = K * et ** n
    f, ax = plt.subplots(figsize=(5.6, 3.4))
    ax.plot(e, st, color=BLUE, lw=2, label='true stress vs engineering strain')
    eu = np.exp(n) - 1
    su = K * n ** n
    # tangent from (-1, 0)
    xx = np.linspace(-1, 0.6, 10)
    ax.plot(xx, su / (eu + 1) * (xx + 1), color=ORANGE, lw=1.2, ls='--', label='tangent from e = −1')
    ax.plot(eu, su, 'o', color=INK)
    ax.axhline(su / (eu + 1), color=GREY, lw=0.8)
    ax.text(-0.95, su / (eu + 1) + 12, 'intercept = UTS', fontsize=8, color=GREY)
    ax.annotate(f'tangent point: $e_u = e^n - 1$ = {eu:.3f}', (eu, su), xytext=(0.05, 150), fontsize=8,
                arrowprops=dict(arrowstyle='->', color=INK))
    ax.axvline(0, color=INK, lw=0.6)
    ax.set_xlim(-1.05, 0.6); ax.set_ylim(0, 650)
    ax.set_xlabel('engineering strain e'); ax.set_ylabel('true stress (MPa)')
    ax.set_title('Considère construction: necking where dσ/dε = σ', fontsize=9)
    ax.legend(fontsize=7, loc='upper left')
    save('DUC-2-considere')


@fig('DUC-3-dbtt')
def duc_dbtt():
    T = np.linspace(-200, 150, 400)
    f, ax = plt.subplots(figsize=(5.8, 3.4))
    for T0, w, col, lab in [(-10, 18, BLUE, 'bcc ferritic steel, coarse grain'),
                            (-70, 18, GREEN, 'same steel, fine grain')]:
        E = 10 + 140 * 0.5 * (1 + np.tanh((T - T0) / w))
        ax.plot(T, E, color=col, lw=2, label=lab)
        ax.plot([T0], [80], 'o', color=col)
    ax.plot(T, 100 + 0.02 * T, color=ORANGE, lw=2, label='fcc (austenitic steel, Al, Cu)')
    ax.plot(T, 12 + 0.01 * (T + 200), color=GREY, lw=2, label='high-strength / hcp: brittle')
    ax.text(-15, 60, 'DBTT', fontsize=8, color=BLUE)
    ax.set_xlabel('test temperature (°C)'); ax.set_ylabel('Charpy impact energy (J)')
    ax.set_title('ductile–brittle transition (schematic)', fontsize=9)
    ax.legend(fontsize=7, loc='center right', bbox_to_anchor=(1.0, 0.32))
    save('DUC-3-dbtt')


@fig('DUC-4-christensen')
def duc_christensen():
    nu = np.linspace(-0.6, 0.5, 500)
    di = (3 * nu / (1 + nu)) ** 2
    D = 3 * di ** 2 - 2 * di ** 3
    f, ax = plt.subplots(figsize=(5.8, 3.4))
    ax.plot(nu, D, color=BLUE, lw=2, label=r'$D = 3d_i^2 - 2d_i^3$')
    ax.plot(nu, np.clip(di, 0, 3), color=GREY, lw=1, ls='--', label=r'$d_i = [3\nu/(1+\nu)]^2$')
    for name, v in [('Be', 0.032), ('W', 0.28), ('Fe', 0.29), ('Cu', 0.34), ('Al', 0.35), ('Ag', 0.37),
                    ('Pt', 0.38), ('Au', 0.44), ('Pb', 0.44)]:
        d = (3 * v / (1 + v)) ** 2
        y = 3 * d ** 2 - 2 * d ** 3
        ax.plot(v, y, 'o', color=RED, ms=3)
        ax.annotate(name, (v, y), xytext=(-8 if name == 'Pb' else 3, 4), textcoords='offset points', fontsize=7)
    ax.axvline(0.26, color=GREEN, lw=0.8, ls=':')
    ax.text(0.15, 1.15, 'Pugh: K/G = 1.75', fontsize=7, color=GREEN)
    ax.axhline(0, color=GREY, lw=0.6)
    ax.set_ylim(-1.2, 1.35); ax.set_xlim(-0.6, 0.5)
    ax.set_xlabel("Poisson's ratio ν"); ax.set_ylabel('ductility measure')
    ax.set_title("Christensen's D(ν); strongly auxetic ν gives D < 0", fontsize=9)
    ax.legend(fontsize=7, loc='lower left')
    save('DUC-4-christensen')


@fig('DUC-5-barba')
def duc_barba():
    eu, beta = 0.20, 0.55
    r = np.linspace(1, 15, 200)            # L0 / sqrt(A0)
    f, ax = plt.subplots(figsize=(5.6, 3.2))
    ax.plot(r, 100 * (eu + beta / r), color=BLUE, lw=2, label=r'%EL $= e_u + \beta\sqrt{A_0}/L_0$')
    ax.axhline(100 * eu, color=GREY, ls='--', lw=1)
    ax.text(10, 100 * eu + 1.5, 'uniform elongation (size-independent)', fontsize=7, color=GREY)
    for rr, lab in [(5.65, 'ISO short\n$L_0=5.65\\sqrt{S_0}$'), (11.3, 'ISO long\n$11.3\\sqrt{S_0}$'),
                    (4.51, 'ASTM\n4D')]:
        ax.plot(rr, 100 * (eu + beta / rr), 'o', color=RED)
        ax.annotate(lab, (rr, 100 * (eu + beta / rr)), xytext=(4, 6), textcoords='offset points', fontsize=7)
    ax.set_xlabel(r'gauge length / $\sqrt{\mathrm{area}}$'); ax.set_ylabel('elongation at fracture (%)')
    ax.set_title("Barba's law: same metal, different 'ductility'", fontsize=9)
    ax.legend(fontsize=8)
    save('DUC-5-barba')


@fig('EDN-1-large-numbers')
def edn_large_numbers():
    items = [('Avogadro number', np.log10(6.022e23)),
             ('stars in observable universe (~)', 22.5),
             ('force ratio e²/(4πε₀G m_p m_e)', np.log10(2.27e39)),
             ('√N_Edd (Dirac)', np.log10(np.sqrt(136 * 2.0 ** 256))),
             ("Archimedes' grains of sand", 63.0),
             ('Eddington number 136·2²⁵⁶', np.log10(136 * 2.0 ** 256)),
             ('baryons in observable universe', np.log10(9.0e79)),
             ('CMB photons in observable universe', np.log10(1.5e89)),
             ('googol', 100.0)]
    f, ax = plt.subplots(figsize=(6.4, 3.6))
    y = np.arange(len(items))
    cols = [RED if 'Eddington' in n else (BLUE if 'baryons' in n else GREY) for n, _ in items]
    ax.barh(y, [v for _, v in items], color=cols)
    for yi, (n, v) in zip(y, items):
        ax.text(v + 1, yi, f'{n}:  10^{v:.1f}', va='center', fontsize=7)
    ax.set_yticks([]); ax.set_xlim(0, 150)
    ax.set_xlabel('log₁₀ of the number')
    ax.set_title('Eddington number among other large numbers', fontsize=9)
    save('EDN-1-large-numbers')


@fig('EDN-2-count')
def edn_count():
    rho_b = 0.02237 * 1.8783e-26                  # kg/m^3 (Omega_b h^2 x critical density / h^2)
    mp = 1.67262e-27
    gly = 9.4607e24                               # metres per Gly
    R = np.logspace(-3, np.log10(60), 300)
    N = rho_b * 4 / 3 * np.pi * (R * gly) ** 3 / mp
    f, ax = plt.subplots(figsize=(5.8, 3.4))
    ax.loglog(R, N, color=BLUE, lw=2, label='baryons within comoving radius R')
    for (r, lab), dy in zip([(14.4, 'Hubble radius c/H₀'), (46.5, 'particle horizon (observable universe)')],
                            [(0.0015, 1e74), (0.15, 1e67)]):
        n = rho_b * 4 / 3 * np.pi * (r * gly) ** 3 / mp
        ax.plot(r, n, 'o', color=INK)
        ax.annotate(f'{lab}\nR = {r} Gly: N ≈ {n:.1e}', (r, n), xytext=dy,
                    fontsize=7, arrowprops=dict(arrowstyle='->', color=INK))
    ax.axhline(136 * 2.0 ** 256, color=RED, ls='--', lw=1)
    ax.text(1.2e-3, 136 * 2.0 ** 256 * 0.02, 'Eddington: 1.57×10⁷⁹', fontsize=7, color=RED)
    ax.set_xlabel('comoving radius R (billion light-years)'); ax.set_ylabel('number of protons + neutrons')
    ax.set_title(r'$N = \Omega_b\rho_c\cdot\frac{4}{3}\pi R^3 / m_p$ (Planck: $\Omega_b h^2$ = 0.0224)', fontsize=9)
    ax.set_ylim(1e64, 1e83)
    ax.legend(fontsize=7, loc='upper left')
    save('EDN-2-count')


@fig('EDN-3-matrix')
def edn_matrix():
    f, ax = plt.subplots(figsize=(4.2, 4.2))
    for i in range(16):
        for j in range(16):
            col = BLUE if j >= i else '#eeeeee'
            ax.add_patch(Rectangle((j, 15 - i), 0.95, 0.95, color=col))
    ax.set_xlim(-0.2, 16.2); ax.set_ylim(-1.8, 16.2); ax.set_aspect('equal'); ax.axis('off')
    ax.text(8, -1.2, '16 × 17 / 2 = 136 independent entries of a symmetric 16×16 matrix', ha='center', fontsize=7)
    ax.set_title("Eddington's 136 (and 137 = 136 + 1)", fontsize=9)
    save('EDN-3-matrix')


def _weight_diagram(ax, parts, title, shape=None, mass=False):
    """parts: list of (label, I3, S, extra_label); S on the vertical axis."""
    if shape is not None:
        ax.add_patch(Polygon(shape, closed=True, fill=False, edgecolor=GREY, lw=1, ls='--'))
    seen = {}
    for lab, i3, sv, extra in parts:
        k = (i3, sv)
        n = seen.get(k, 0); seen[k] = n + 1
        ax.plot(i3, sv, 'o', color=BLUE if n == 0 else RED, ms=9 if n == 0 else 5, zorder=3)
        dy = 0.16 if n == 0 else -0.3
        ax.text(i3, sv + dy, lab, ha='center', fontsize=9)
        if extra:
            ax.text(i3 + 0.11, sv + dy + 0.02, extra, ha='left', fontsize=6.5, color=GREY)
    ax.set_xlabel('isospin projection $I_3$'); ax.set_ylabel('strangeness S')
    ax.set_title(title, fontsize=9)
    ax.set_aspect('equal')


@fig('EFW-1-octets')
def efw_octets():
    f, axs = plt.subplots(1, 2, figsize=(7.6, 3.8))
    mes = [('K⁰', -0.5, 1, '498'), ('K⁺', 0.5, 1, '494'), ('π⁻', -1, 0, '140'), ('π⁰', 0, 0, '135'),
           ('η', 0, 0, '548'), ('π⁺', 1, 0, '140'), ('K⁻', -0.5, -1, '494'), ('K̄⁰', 0.5, -1, '498')]
    hexm = [(-0.5, 1), (0.5, 1), (1, 0), (0.5, -1), (-0.5, -1), (-1, 0)]
    _weight_diagram(axs[0], mes, 'pseudoscalar mesons, J = 0 (masses in MeV)', hexm)
    axs[0].set_ylim(-1.7, 1.6); axs[0].set_xlim(-1.6, 1.6)
    bar = [('n', -0.5, 0, '940'), ('p', 0.5, 0, '938'), ('Σ⁻', -1, -1, '1197'), ('Σ⁰', 0, -1, '1193'),
           ('Λ', 0, -1, '1116'), ('Σ⁺', 1, -1, '1189'), ('Ξ⁻', -0.5, -2, '1322'), ('Ξ⁰', 0.5, -2, '1315')]
    hexb = [(-0.5, 0), (0.5, 0), (1, -1), (0.5, -2), (-0.5, -2), (-1, -1)]
    _weight_diagram(axs[1], bar, 'baryons, J = 1/2 (masses in MeV)', hexb)
    axs[1].set_ylim(-2.7, 0.6); axs[1].set_xlim(-1.6, 1.6)
    for a in axs:
        a.set_xticks([-1, -0.5, 0, 0.5, 1])
    f.tight_layout()
    save('EFW-1-octets')


@fig('EFW-2-decuplet')
def efw_decuplet():
    f, ax = plt.subplots(figsize=(5.0, 4.4))
    dec = [('Δ⁻', -1.5, 0, ''), ('Δ⁰', -0.5, 0, ''), ('Δ⁺', 0.5, 0, ''), ('Δ⁺⁺', 1.5, 0, ''),
           ('Σ*⁻', -1, -1, ''), ('Σ*⁰', 0, -1, ''), ('Σ*⁺', 1, -1, ''),
           ('Ξ*⁻', -0.5, -2, ''), ('Ξ*⁰', 0.5, -2, ''), ('Ω⁻', 0, -3, '')]
    _weight_diagram(ax, dec, 'baryon decuplet, J = 3/2', [(-1.5, 0), (1.5, 0), (0, -3)])
    for sv, m, d in [(0, 1232, None), (-1, 1385, 153), (-2, 1533, 148), (-3, 1672, 139)]:
        ax.text(2.0, sv, f'{m} MeV' + (f'   (+{d})' if d else ''), va='center', fontsize=8)
    ax.text(0.25, -3.35, 'predicted 1962 (≈1680 MeV),\nfound 1964 at Brookhaven', fontsize=7, color=RED)
    ax.set_xlim(-2.0, 3.6); ax.set_ylim(-3.8, 0.6)
    ax.set_xticks([-1.5, -1, -0.5, 0, 0.5, 1, 1.5])
    save('EFW-2-decuplet')


@fig('EFW-3-quarks')
def efw_quarks():
    f, axs = plt.subplots(1, 2, figsize=(6.6, 3.0))
    q = [('u', 0.5, 0, ''), ('d', -0.5, 0, ''), ('s', 0, -1, '')]
    _weight_diagram(axs[0], q, 'quark triplet 3', [(-0.5, 0), (0.5, 0), (0, -1)])
    aq = [('ū', -0.5, 0, ''), ('d̄', 0.5, 0, ''), ('s̄', 0, 1, '')]
    _weight_diagram(axs[1], aq, 'antiquark triplet 3̄', [(-0.5, 0), (0.5, 0), (0, 1)])
    axs[0].set_xlim(-1, 1); axs[0].set_ylim(-1.5, 0.6)
    axs[1].set_xlim(-1, 1); axs[1].set_ylim(-0.6, 1.5)
    f.suptitle(r'3 ⊗ 3̄ = 8 ⊕ 1 (mesons),   3 ⊗ 3 ⊗ 3 = 10 ⊕ 8 ⊕ 8 ⊕ 1 (baryons)', fontsize=9)
    f.tight_layout()
    save('EFW-3-quarks')


@fig('EFW-4-spacing')
def efw_spacing():
    f, ax = plt.subplots(figsize=(5.4, 3.3))
    S = np.array([0, -1, -2, -3])
    m = np.array([1232, 1384.6, 1533.4, 1672.45])
    ax.plot(-S, m, 'o', color=BLUE, ms=7, label='decuplet (isospin-averaged)')
    fit = np.polyfit(-S[:3], m[:3], 1)
    xx = np.linspace(0, 3, 10)
    ax.plot(xx, np.polyval(fit, xx), color=GREY, ls='--', lw=1, label='equal spacing from Δ, Σ*, Ξ*')
    ax.plot(3, np.polyval(fit, 3), 's', color=RED, ms=7, label=f'prediction for Ω⁻: {np.polyval(fit, 3):.0f} MeV')
    oc = {'N': (0, 938.9), 'Λ': (1, 1115.7), 'Σ': (1, 1193.2), 'Ξ': (2, 1318.3)}
    for k, (x, y) in oc.items():
        ax.plot(x, y, 'D', color=GREEN, ms=5)
        ax.annotate(k, (x, y), xytext=(5, -3), textcoords='offset points', fontsize=8, color=GREEN)
    ax.set_xticks([0, 1, 2, 3]); ax.set_xlabel('number of strange quarks (−S)')
    ax.set_ylabel('mass (MeV)')
    ax.set_title('each strange quark adds ~150 MeV; green: octet', fontsize=9)
    ax.legend(fontsize=7, loc='upper left')
    save('EFW-4-spacing')


@fig('ELS-1-kinematics')
def els_kinematics():
    th = np.linspace(0, np.pi, 300)
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.2))
    for A, col, lab in [(1, RED, 'A = 1 (hydrogen)'), (2, ORANGE, 'A = 2 (deuterium)'), (12, GREEN, 'A = 12 (carbon)'),
                        (238, BLUE, 'A = 238 (uranium)')]:
        r = (A ** 2 + 2 * A * np.cos(th) + 1) / (A + 1) ** 2
        axs[0].plot(np.degrees(th), r, color=col, lw=2, label=lab)
    axs[0].set_xlabel('scattering angle in CM frame (deg)'); axs[0].set_ylabel("E'/E of the neutron")
    axs[0].set_title('energy kept after one elastic collision', fontsize=9)
    axs[0].legend(fontsize=7)
    names = ['H', 'D', 'Be', 'C', 'O', 'U']
    As = np.array([1, 2, 9, 12, 16, 238])
    xi = []
    for A in As:
        if A == 1:
            xi.append(1.0)
        else:
            a = ((A - 1) / (A + 1)) ** 2
            xi.append(1 + a * np.log(a) / (1 - a))
    xi = np.array(xi)
    n = np.log(2e6 / 0.025) / xi
    axs[1].bar(names, n, color=[RED, ORANGE, GREY, GREEN, BLUE, INK])
    for i, v in enumerate(n):
        axs[1].text(i, v * 1.1, f'{v:.0f}', ha='center', fontsize=7)
    axs[1].set_yscale('log'); axs[1].set_ylim(5, 8000)
    axs[1].set_ylabel('collisions to thermalize')
    axs[1].set_title('2 MeV → 0.025 eV: n = ln(E₀/E)/ξ', fontsize=9)
    f.tight_layout()
    save('ELS-1-kinematics')


@fig('ELS-2-rutherford')
def els_rutherford():
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.3))
    d = 1.0
    for b in np.linspace(-3, 3, 25):
        if abs(b) < 1e-6:
            continue
        # hyperbolic orbit around a repulsive centre at origin (numerical integration)
        x, y = -8.0, b
        vx, vy = 1.0, 0.0
        xs, ys = [x], [y]
        dt = 0.01
        for _ in range(2400):
            r3 = (x * x + y * y) ** 1.5
            ax_, ay_ = 0.5 * d * x / r3, 0.5 * d * y / r3
            vx += ax_ * dt; vy += ay_ * dt
            x += vx * dt; y += vy * dt
            xs.append(x); ys.append(y)
            if abs(x) > 8 or abs(y) > 6:
                break
        axs[0].plot(xs, ys, color=BLUE, lw=0.7)
    axs[0].plot(0, 0, 'o', color=RED, ms=6)
    axs[0].set_xlim(-8, 6); axs[0].set_ylim(-6, 6); axs[0].set_aspect('equal')
    axs[0].set_xticks([]); axs[0].set_yticks([])
    axs[0].set_title('trajectories in a repulsive 1/r potential', fontsize=9)
    th = np.radians(np.linspace(5, 180, 300))
    axs[1].semilogy(np.degrees(th), 1 / np.sin(th / 2) ** 4, color=BLUE, lw=2)
    axs[1].set_xlabel('scattering angle θ (deg)'); axs[1].set_ylabel(r'$d\sigma/d\Omega$ (units of $(d/4)^2$)')
    axs[1].set_title(r'Rutherford: $\propto 1/\sin^4(\theta/2)$', fontsize=9)
    f.tight_layout()
    save('ELS-2-rutherford')


@fig('ELS-3-light')
def els_light():
    w = np.logspace(-2, 2, 600)          # omega / omega0
    gam = 0.05
    sig = w ** 4 / ((1 - w ** 2) ** 2 + (gam * w) ** 2)
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.2))
    axs[0].loglog(w, sig, color=BLUE, lw=2, label='bound electron (Lorentz oscillator)')
    axs[0].loglog(w[w < 0.5], w[w < 0.5] ** 4, color=RED, ls='--', lw=1, label=r'Rayleigh: $\propto\omega^4$')
    axs[0].axhline(1, color=GREEN, ls='--', lw=1, label='Thomson: σ = σ_T')
    axs[0].set_xlabel(r'$\omega/\omega_0$'); axs[0].set_ylabel(r'$\sigma/\sigma_T$')
    axs[0].set_ylim(1e-8, 1e4)
    axs[0].set_title('elastic scattering of light by one electron', fontsize=9)
    axs[0].legend(fontsize=7, loc='lower right')
    lam = np.linspace(380, 750, 300)
    rel = (550 / lam) ** 4
    pts = np.array([lam, rel]).T.reshape(-1, 1, 2)
    for i in range(len(lam) - 1):
        axs[1].plot(lam[i:i + 2], rel[i:i + 2], color=_wl_rgb(min(lam[i], 699)), lw=3)
    axs[1].set_xlabel('wavelength (nm)'); axs[1].set_ylabel('scattering relative to 550 nm')
    axs[1].set_title(r'Rayleigh $\lambda^{-4}$: blue (450) ×5.9 vs red (700)', fontsize=9)
    f.tight_layout()
    save('ELS-3-light')


@fig('EDS-1-levels')
def eds_levels():
    muB = 5.7883818e-5        # eV/T
    hbar_e = 1.054571817e-34 / 1.602176634e-19
    me = 9.1093837e-31
    B = np.linspace(0, 1.0, 200)
    mstar, g = 0.014, -51.0
    wc = 1.602176634e-19 * B / (mstar * me) * hbar_e * 1000      # meV
    ws = abs(g) * muB * B * 1000
    f, axs = plt.subplots(1, 2, figsize=(7.4, 3.4))
    for s_, col in [(0.5, BLUE), (-0.5, RED)]:
        axs[0].plot(B, s_ * 2.0023 * muB * B * 1e6, color=col, lw=2, label=f'$S_z$ = {"+" if s_ > 0 else "−"}1/2')
    b0 = 0.7
    axs[0].annotate('', (b0, -0.5 * 2.0023 * muB * b0 * 1e6), (b0, 0.5 * 2.0023 * muB * b0 * 1e6),
                    arrowprops=dict(arrowstyle='<->', color=INK))
    axs[0].text(b0 + 0.02, 0, r'$\hbar\omega_S = g\mu_B B$' + '\n(28 GHz at 1 T)', fontsize=8, va='center')
    axs[0].set_xlabel('magnetic field B (T)'); axs[0].set_ylabel('energy (µeV)')
    axs[0].set_title('free electron: Zeeman doublet (ESR)', fontsize=9)
    axs[0].legend(fontsize=7, loc='upper left')
    for n in range(3):
        for sg, ls in [(+1, '-'), (-1, '--')]:
            E = (n + 0.5) * wc + sg * 0.5 * ws * np.sign(g)
            axs[1].plot(B, E, color=[BLUE, GREEN, ORANGE][n], ls=ls, lw=1.6)
    bb = 0.8
    i = np.argmin(abs(B - bb))
    e00u = 0.5 * wc[i] - 0.5 * ws[i]; e00d = 0.5 * wc[i] + 0.5 * ws[i]
    e10u = 1.5 * wc[i] - 0.5 * ws[i]; e10d = 1.5 * wc[i] + 0.5 * ws[i]
    for (y1, y2, lab, dx) in [(e00u, e00d, r'$\omega_S$', -0.12), (e00u, e10u, r'$\omega_C$', 0.0),
                              (e00u, e10d, r'$\omega_C+\omega_S$', 0.1)]:
        axs[1].annotate('', (bb + dx, y2), (bb + dx, y1), arrowprops=dict(arrowstyle='->', color=INK, lw=1))
        axs[1].text(bb + dx + 0.01, (y1 + y2) / 2, lab, fontsize=7)
    axs[1].set_xlabel('magnetic field B (T)'); axs[1].set_ylabel('energy (meV)')
    axs[1].set_title('InSb electron: Landau levels ± spin (m* = 0.014, g = −51)', fontsize=8)
    axs[1].set_ylim(0, 25)
    f.tight_layout()
    save('EDS-1-levels')


@fig('EDS-2-dot')
def eds_dot():
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.2))
    x = np.linspace(-3, 3, 300)
    for x0, col, lab in [(-0.6, BLUE, 'E(t) < 0'), (0, GREY, 'E = 0'), (0.6, RED, 'E(t) > 0')]:
        axs[0].plot(x, 0.5 * (x - x0) ** 2, color=col, lw=2, label=lab)
        psi = np.exp(-(x - x0) ** 2)
        axs[0].fill_between(x, 0, 0.9 * psi, color=col, alpha=0.15)
    axs[0].set_ylim(0, 3); axs[0].set_xlabel('position x (units of dot size)'); axs[0].set_yticks([])
    axs[0].set_title('AC gate field shakes the electron: x₀(t) ∝ E(t)', fontsize=9)
    axs[0].legend(fontsize=7, loc='upper center')
    lso = 4.0
    xs = np.linspace(-2, 2, 9)
    for xv in xs:
        ang = 2 * xv / lso
        axs[1].arrow(xv, 0, 0.35 * np.sin(ang), 0.35 * np.cos(ang), width=0.02, color=GREEN, length_includes_head=True)
    axs[1].set_xlim(-2.5, 2.5); axs[1].set_ylim(-0.3, 0.6); axs[1].set_aspect('equal')
    axs[1].set_yticks([]); axs[1].set_xlabel('position x')
    axs[1].set_title('spin–orbit: effective field direction rotates with x\n(angle 2x/l_so): moving the electron wobbles the field', fontsize=8)
    f.tight_layout()
    save('EDS-2-dot')


@fig('EDS-3-chevron')
def eds_chevron():
    Om = 2 * np.pi * 5.0          # Rabi frequency, MHz (rad/us)
    det = np.linspace(-40, 40, 301) * 2 * np.pi
    t = np.linspace(0, 0.6, 301)
    D, T = np.meshgrid(det, t)
    W = np.sqrt(Om ** 2 + D ** 2)
    P = Om ** 2 / W ** 2 * np.sin(W * T / 2) ** 2
    f, axs = plt.subplots(1, 2, figsize=(7.4, 3.2), gridspec_kw={'width_ratios': [1.4, 1]})
    im = axs[0].pcolormesh(det / (2 * np.pi), t * 1000, P, cmap='Blues', shading='auto')
    axs[0].set_xlabel('detuning (MHz)'); axs[0].set_ylabel('microwave gate pulse (ns)')
    axs[0].set_title('spin-flip probability: Rabi "chevron"', fontsize=9)
    f.colorbar(im, ax=axs[0], fraction=0.05)
    axs[1].plot(t * 1000, np.sin(Om * t / 2) ** 2, color=BLUE, lw=2)
    axs[1].set_xlabel('pulse length (ns)'); axs[1].set_ylabel('P(spin flipped)')
    axs[1].set_title('on resonance: Rabi oscillation\n(π pulse = 100 ns at 5 MHz)', fontsize=8)
    f.tight_layout()
    save('EDS-3-chevron')


@fig('EDS-4-enhancement')
def eds_enhancement():
    mats = [('InSb', 0.014, 0.235), ('InAs', 0.023, 0.354), ('GaAs', 0.067, 1.519), ('Ge (L)', 0.12, 0.74),
            ('Si (Δ)', 0.26, 1.17)]
    names = [m[0] for m in mats]
    val = [(1 / ms) * (0.511e6 / eg) for _, ms, eg in mats]
    f, ax = plt.subplots(figsize=(5.4, 3.2))
    ax.bar(names, val, color=[BLUE, BLUE, GREEN, ORANGE, GREY])
    ax.set_yscale('log'); ax.set_ylim(1e5, 1e9)
    for i, v in enumerate(val):
        ax.text(i, v * 1.3, f'{v:.1e}', ha='center', fontsize=7)
    ax.set_ylabel(r'$(m_0/m^*)(m_0c^2/E_G)$')
    ax.set_title('crystal enhancement of spin–electric coupling (estimate)', fontsize=9)
    save('EDS-4-enhancement')


@fig('EFX-1-tilt')
def efx_tilt():
    f, axs = plt.subplots(1, 2, figsize=(7.0, 3.1))
    ax = axs[0]
    for y in np.linspace(-1.2, 1.2, 9):
        ax.annotate('', (1.6, y), (-1.6, y), arrowprops=dict(arrowstyle='->', color=BLUE, lw=0.8))
    th = np.radians(35)
    L = 1.0
    p1 = np.array([-L * np.sin(th), -L * np.cos(th)]); p2 = -p1
    ax.plot([p1[0], p2[0]], [p1[1], p2[1]], color=INK, lw=4)
    nrm = np.array([np.cos(th), -np.sin(th)]) * 0.9
    ax.annotate('', tuple(nrm), (0, 0), arrowprops=dict(arrowstyle='->', color=RED, lw=2))
    ax.text(nrm[0] + 0.05, nrm[1] - 0.15, r'$\hat n$', color=RED, fontsize=10)
    ax.text(0.25, -0.12, 'θ', fontsize=10)
    ax.text(-1.55, 1.35, r'uniform $\mathbf{E}$', color=BLUE, fontsize=9)
    ax.set_xlim(-1.7, 1.7); ax.set_ylim(-1.5, 1.6); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('surface of area A, tilted', fontsize=9)
    t = np.linspace(0, 180, 300)
    axs[1].plot(t, np.cos(np.radians(t)), color=BLUE, lw=2)
    axs[1].axhline(0, color=GREY, lw=0.8)
    for x, lab in [(0, 'max: E·A'), (90, 'zero: field\nparallel to surface'), (180, 'min: −E·A')]:
        axs[1].plot(x, np.cos(np.radians(x)), 'o', color=RED)
        axs[1].annotate(lab, (x, np.cos(np.radians(x))), xytext=(8 if x < 150 else -70, -18 if x != 90 else 12),
                        textcoords='offset points', fontsize=7)
    axs[1].set_xlabel('angle θ between E and the normal (deg)'); axs[1].set_ylabel(r'$\Phi_E / (EA) = \cos\theta$')
    axs[1].set_title('flux through a flat surface', fontsize=9)
    f.tight_layout()
    save('EFX-1-tilt')


@fig('EFX-2-gauss')
def efx_gauss():
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.5))
    ang = np.linspace(0, 2 * np.pi, 17)[:-1]
    for ax, title in zip(axs, ['charge inside: every line leaves once', 'charge outside: every line enters and leaves']):
        q = np.array([0.0, 0.0]) if 'inside' in title else np.array([-1.9, 0.0])
        for a in ang:
            ax.plot([q[0], q[0] + 3 * np.cos(a)], [q[1], q[1] + 3 * np.sin(a)], color=BLUE, lw=0.8)
        ax.plot(*q, 'o', color=RED, ms=8)
        ax.text(q[0] - 0.15, q[1] - 0.35, '+q', color=RED, fontsize=9)
        phi = np.linspace(0, 2 * np.pi, 400)
        r = 1.2 + 0.35 * np.sin(3 * phi) + 0.15 * np.cos(5 * phi)
        cx = 0.0 if 'inside' in title else 0.6
        ax.fill(cx + r * np.cos(phi), r * np.sin(phi), color=ORANGE, alpha=0.15)
        ax.plot(cx + r * np.cos(phi), r * np.sin(phi), color=ORANGE, lw=2)
        ax.set_xlim(-2.6, 2.6); ax.set_ylim(-2.2, 2.2); ax.set_aspect('equal'); ax.axis('off')
        ax.set_title(title, fontsize=9)
    axs[0].text(-1.0, -2.1, r'$\oint \mathbf{E}\cdot d\mathbf{A} = q/\varepsilon_0$', fontsize=10)
    axs[1].text(-0.3, -2.1, r'$\oint \mathbf{E}\cdot d\mathbf{A} = 0$', fontsize=10)
    save('EFX-2-gauss')


@fig('EFX-3-dipole-plane')
def efx_dipole_plane():
    x, y = np.meshgrid(np.linspace(-3, 3, 300), np.linspace(-2.5, 2.5, 250))
    def field(qx, q):
        dx, dy = x - qx, y
        r3 = (dx ** 2 + dy ** 2) ** 1.5 + 1e-9
        return q * dx / r3, q * dy / r3
    ex1, ey1 = field(-1, 1); ex2, ey2 = field(1, -1)
    ex, ey = ex1 + ex2, ey1 + ey2
    f, axs = plt.subplots(1, 2, figsize=(7.4, 3.3))
    axs[0].streamplot(x, y, ex, ey, color=BLUE, density=1.2, linewidth=0.7, arrowsize=0.6)
    axs[0].axvline(0, color=ORANGE, lw=3, alpha=0.6)
    axs[0].plot(-1, 0, 'o', color=RED, ms=8); axs[0].plot(1, 0, 'o', color=INK, ms=8)
    axs[0].text(-1.15, -0.45, '+q', color=RED); axs[0].text(0.9, -0.45, '−q')
    axs[0].set_aspect('equal'); axs[0].axis('off')
    axs[0].set_title('dipole: every line crosses the mid-plane', fontsize=9)
    rho = np.linspace(0, 10, 400)
    d = 1.0
    cum = 1 - d / np.sqrt(rho ** 2 + d ** 2)
    axs[1].plot(rho, cum, color=BLUE, lw=2, label='one charge, plane at distance d')
    axs[1].plot(rho, 2 * cum, color=RED, lw=2, label='dipole, mid-plane')
    axs[1].axhline(1, color=BLUE, ls=':', lw=1); axs[1].axhline(2, color=RED, ls=':', lw=1)
    axs[1].set_xlabel('radius ρ/d of the disc in the plane')
    axs[1].set_ylabel(r'flux through disc, units of $q/2\varepsilon_0$')
    axs[1].set_title('flux through the plane: q/2ε₀ and q/ε₀', fontsize=9)
    axs[1].legend(fontsize=7, loc='lower right')
    f.tight_layout()
    save('EFX-3-dipole-plane')


@fig('EHT-1-joule')
def eht_joule():
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.2))
    R = np.linspace(5, 200, 300)
    axs[0].plot(R, 230 ** 2 / R / 1000, color=BLUE, lw=2, label='fixed voltage 230 V: P = V²/R')
    axs[0].plot(R, 10 ** 2 * R / 1000, color=RED, lw=2, label='fixed current 10 A: P = I²R')
    axs[0].axhline(2, color=GREY, ls=':', lw=1)
    axs[0].axvline(26.45, color=GREY, ls=':', lw=1)
    axs[0].text(125, 3.0, '2 kW at 230 V\nneeds R = 26.5 Ω', fontsize=7)
    axs[0].set_xlabel('resistance R (Ω)'); axs[0].set_ylabel('power (kW)'); axs[0].set_ylim(0, 12)
    axs[0].set_title('Joule heating', fontsize=9)
    axs[0].legend(fontsize=7, loc='upper right')
    rho = 1.10e-6
    d = np.linspace(0.2, 1.5, 200) * 1e-3
    A = np.pi * d ** 2 / 4
    for P, col in [(1000, GREEN), (2000, BLUE), (3000, ORANGE)]:
        Rn = 230 ** 2 / P
        axs[1].plot(d * 1e3, Rn * A / rho, color=col, lw=2, label=f'{P / 1000:.0f} kW at 230 V')
    axs[1].plot(0.5, 26.45 * np.pi * 0.25e-6 / rho, 'o', color=INK)
    axs[1].annotate('0.5 mm wire: 4.7 m', (0.5, 26.45 * np.pi * 0.25e-6 / rho), xytext=(0.6, 30), fontsize=7,
                    arrowprops=dict(arrowstyle='->', color=INK))
    axs[1].set_xlabel('nichrome wire diameter (mm)'); axs[1].set_ylabel('wire length needed (m)')
    axs[1].set_title(r'element design: $L = RA/\rho$, $\rho_{NiCr}$ = 1.1 µΩ·m', fontsize=9)
    axs[1].legend(fontsize=7)
    f.tight_layout()
    save('EHT-1-joule')


@fig('EHT-2-heatpump')
def eht_heatpump():
    Tout = np.linspace(-20, 15, 200)
    f, ax = plt.subplots(figsize=(5.8, 3.4))
    for Tin, col, lab in [(35, BLUE, 'underfloor (35 °C)'), (55, RED, 'radiators (55 °C)')]:
        carnot = (Tin + 273.15) / (Tin - Tout)
        ax.plot(Tout, carnot, color=col, lw=1.2, ls='--', label=f'Carnot limit, {lab}')
        ax.plot(Tout, 0.5 * carnot, color=col, lw=2, label=f'typical (½ Carnot), {lab}')
    ax.axhline(1, color=INK, lw=2, label='resistance heater: COP = 1')
    ax.set_ylim(0, 15)
    ax.set_xlabel('outdoor (source) temperature (°C)'); ax.set_ylabel('coefficient of performance')
    ax.set_title(r'heat pump: $COP \leq T_h/(T_h - T_c)$', fontsize=9)
    ax.legend(fontsize=6.5, loc='upper left')
    save('EHT-2-heatpump')


@fig('EHT-3-primary')
def eht_primary():
    cases = [('gas boiler\n(η = 0.9)', 1 / 0.9, ORANGE),
             ('resistance heater,\nfossil power (η = 0.4)', 1 / 0.4, RED),
             ('heat pump COP 3,\nfossil power (η = 0.4)', 1 / (0.4 * 3), BLUE),
             ('heat pump COP 3,\nCCGT (η = 0.58)', 1 / (0.58 * 3), GREEN)]
    f, ax = plt.subplots(figsize=(6.0, 3.3))
    ax.bar(range(len(cases)), [c[1] for c in cases], color=[c[2] for c in cases])
    for i, c in enumerate(cases):
        ax.text(i, c[1] + 0.05, f'{c[1]:.2f}', ha='center', fontsize=8)
    ax.set_xticks(range(len(cases))); ax.set_xticklabels([c[0] for c in cases], fontsize=7)
    ax.set_ylabel('fuel energy per unit of delivered heat')
    ax.set_title('where the efficiency boundary is drawn matters', fontsize=9)
    save('EHT-3-primary')


@fig('EHT-4-skin')
def eht_skin():
    fr = np.logspace(1, 7, 300)
    mu0 = 4e-7 * np.pi
    f, ax = plt.subplots(figsize=(5.8, 3.4))
    for name, rho, mur, col in [('copper', 1.68e-8, 1, ORANGE), ('aluminium', 2.65e-8, 1, GREY),
                                ('steel (μr ≈ 100, below Curie point)', 1.5e-7, 100, BLUE),
                                ('steel above Curie point (μr = 1)', 1.2e-6, 1, RED)]:
        delta = np.sqrt(2 * rho / (2 * np.pi * fr * mu0 * mur))
        ax.loglog(fr, delta * 1000, color=col, lw=2, label=name)
    ax.axvline(50, color=GREY, ls=':', lw=1); ax.text(55, 30, '50 Hz', fontsize=7)
    ax.axvline(25e3, color=GREY, ls=':', lw=1); ax.text(27e3, 30, '25 kHz (cooktop)', fontsize=7)
    ax.set_xlabel('frequency (Hz)'); ax.set_ylabel('skin depth δ (mm)')
    ax.set_title(r'induction heating: $\delta = \sqrt{2\rho/(\omega\mu)}$', fontsize=9)
    ax.legend(fontsize=6.5, loc='lower left')
    save('EHT-4-skin')


@fig('EHT-5-shower')
def eht_shower():
    Q = np.linspace(2, 12, 200)           # L/min
    f, ax = plt.subplots(figsize=(5.6, 3.2))
    for dT, col in [(10, GREEN), (20, BLUE), (30, RED)]:
        P = 1000 * 4181 * Q / 60000 * dT / 1000
        ax.plot(Q, P, color=col, lw=2, label=f'ΔT = {dT} K')
    ax.axhspan(5, 6, color=ORANGE, alpha=0.15)
    ax.text(2.3, 5.2, 'typical "winter" setting 5–6 kW', fontsize=7, color=ORANGE)
    ax.set_xlabel('flow rate (litres per minute)'); ax.set_ylabel('electric power needed (kW)')
    ax.set_title(r'instantaneous water heating: $P = \rho c\,\dot V\,\Delta T$', fontsize=9)
    ax.legend(fontsize=8)
    save('EHT-5-shower')


@fig('EDF-1-wavelength')
def edf_wavelength():
    E = np.logspace(1, 6.7, 400)                 # eV
    hc = 1239.84198                              # eV nm
    mc2 = 510998.95
    lam_rel = hc / np.sqrt(E * (2 * mc2 + E))
    lam_nr = hc / np.sqrt(2 * mc2 * E)
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.2))
    axs[0].loglog(E, lam_rel * 1000, color=BLUE, lw=2, label='relativistic')
    axs[0].loglog(E, lam_nr * 1000, color=RED, ls='--', lw=1.2, label='non-relativistic')
    for e0, lab in [(54, 'Davisson–Germer\n54 eV'), (100, ''), (3e4, ''), (2e5, 'TEM 200 keV:\n2.51 pm')]:
        if lab:
            l0 = hc / np.sqrt(e0 * (2 * mc2 + e0)) * 1000
            axs[0].plot(e0, l0, 'o', color=INK)
            axs[0].annotate(lab, (e0, l0), xytext=(8, 6), textcoords='offset points', fontsize=7)
    axs[0].axvspan(30, 200, color=GREEN, alpha=0.1); axs[0].text(35, 0.6, 'LEED', fontsize=7, color=GREEN)
    axs[0].axvspan(6e4, 3e5, color=ORANGE, alpha=0.1); axs[0].text(6.5e4, 0.6, 'TEM', fontsize=7, color=ORANGE)
    axs[0].set_xlabel('electron energy E (eV)'); axs[0].set_ylabel('wavelength λ (pm)')
    axs[0].set_title('de Broglie wavelength of electrons', fontsize=9)
    axs[0].legend(fontsize=7, loc='lower left')
    gam = 1 + E / mc2
    sig_rel = gam * lam_rel / lam_rel[0]
    axs[1].semilogx(E, (gam * lam_rel) / (gam[0] * lam_rel[0]), color=BLUE, lw=2, label=r'with relativistic mass: $\propto\gamma\lambda$')
    axs[1].semilogx(E, lam_nr / lam_nr[0], color=RED, ls='--', lw=1.2, label=r'non-relativistic: $\propto\lambda\propto E^{-1/2}$')
    axs[1].set_yscale('log')
    axs[1].set_xlabel('electron energy E (eV)'); axs[1].set_ylabel('interaction strength σ (relative)')
    axs[1].set_title('interaction constant σ = 2πmeλ/h²: levels off', fontsize=9)
    axs[1].legend(fontsize=7)
    f.tight_layout()
    save('EDF-1-wavelength')


@fig('EDF-2-ewald')
def edf_ewald():
    f, axs = plt.subplots(1, 2, figsize=(7.4, 3.6))
    for ax, K, title in [(axs[0], 2.0, 'X-rays (λ ≈ 0.15 nm): small sphere'), (axs[1], 40.0, 'TEM electrons (λ ≈ 2.5 pm): almost a plane')]:
        for i in range(-4, 5):
            for j in range(-1, 4):
                ax.plot(i, j, 'o', color=GREY, ms=3)
        th = np.linspace(-np.pi, np.pi, 2000)
        cx, cy = 0, K
        ax.plot(cx + K * np.sin(th), cy - K * np.cos(th), color=BLUE, lw=1.5)
        ax.annotate('', (0, 0), (0, K), arrowprops=dict(arrowstyle='->', color=RED, lw=1.5))
        ax.text(0.1, min(K, 3.3) - 0.3 if K < 5 else 3.2, r'$\mathbf{k}_0$', color=RED)
        ax.set_xlim(-4.5, 4.5); ax.set_ylim(-2.0, 3.8); ax.set_aspect('equal')
        ax.set_xticks([]); ax.set_yticks([])
        ax.set_title(title, fontsize=8)
    axs[1].text(-4.2, -1.85, 'many reciprocal-lattice points lie close to\nthe sphere at once → a whole 2D spot pattern', fontsize=7)
    axs[1].annotate('excitation\nerror s', (2, 0.05), xytext=(2.4, 1.3), fontsize=7, arrowprops=dict(arrowstyle='->'))
    save('EDF-2-ewald')


@fig('EDF-3-thickness')
def edf_thickness():
    t = np.linspace(0, 100, 600)              # nm
    xi = 30.0                                  # extinction distance, nm
    f, axs = plt.subplots(1, 2, figsize=(7.4, 3.2))
    for s, col in [(0.0, BLUE), (0.01, GREEN), (0.03, ORANGE)]:
        kin = (np.pi * t / xi) ** 2 if s == 0 else (np.sin(np.pi * t * s) / (np.pi * s * xi)) ** 2 * np.pi ** 2
        kin = (np.sin(np.pi * t * s) / (s * xi)) ** 2 if s > 0 else (np.pi * t / xi) ** 2
        seff = np.sqrt(s ** 2 + 1 / xi ** 2)
        dyn = np.sin(np.pi * t * seff) ** 2 / (1 + (s * xi) ** 2)
        axs[1].plot(t, dyn, color=col, lw=2, label=f's = {s} nm⁻¹')
        axs[0].plot(t, np.clip(kin, 0, 3), color=col, lw=2, label=f's = {s} nm⁻¹')
    axs[0].set_ylim(0, 3); axs[0].axhline(1, color=GREY, ls=':', lw=1)
    axs[0].set_title('kinematical: I ∝ sin²(πts)/(πs)² (unbounded at s = 0)', fontsize=8)
    axs[1].set_title('dynamical two-beam: intensity rocks back and forth', fontsize=8)
    for a in axs:
        a.set_xlabel('sample thickness t (nm)'); a.set_ylabel('diffracted intensity (units of I₀)')
        a.legend(fontsize=7)
    axs[1].set_ylim(0, 1.05)
    f.tight_layout()
    save('EDF-3-thickness')


@fig('EDF-4-patterns')
def edf_patterns():
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.6))
    ax = axs[0]
    ax.set_facecolor('black')
    for h in range(-4, 5):
        for k in range(-4, 5):
            F = 1 + (-1) ** (h + k) + (-1) ** (h + 0) + (-1) ** (k + 0)
            if F != 0:
                g = np.hypot(h, k)
                I = 1.0 if (h, k) == (0, 0) else np.exp(-0.15 * g ** 2)
                ax.plot(h, k, 'o', color='white', ms=3 + 9 * I, alpha=0.9)
    ax.set_xlim(-4.6, 4.6); ax.set_ylim(-4.6, 4.6); ax.set_aspect('equal'); ax.set_xticks([]); ax.set_yticks([])
    ax.text(2.05, 0.35, '200', color=ORANGE, fontsize=7); ax.text(2.05, 2.35, '220', color=ORANGE, fontsize=7)
    ax.set_title('fcc crystal along [001]: odd/mixed spots absent', fontsize=8)
    ax = axs[1]
    ax.set_facecolor('black')
    a = 0.4078
    lam = 2.508e-3
    L = 1.0
    rings = [(1, 1, 1), (2, 0, 0), (2, 2, 0), (3, 1, 1), (2, 2, 2), (4, 0, 0), (3, 3, 1), (4, 2, 0)]
    phi = np.linspace(0, 2 * np.pi, 400)
    for (h, k, l) in rings:
        d = a / np.sqrt(h * h + k * k + l * l)
        R = lam * L / d * 100
        ax.plot(R * np.cos(phi), R * np.sin(phi), color='white', lw=1.6 - 0.12 * (h * h + k * k + l * l) / 3)
        ax.text(R * 0.72, R * 0.72, f'{h}{k}{l}', color=ORANGE, fontsize=6)
    ax.set_aspect('equal'); ax.set_xticks([]); ax.set_yticks([])
    ax.set_title('polycrystalline gold: rings at r ∝ √(h²+k²+l²)', fontsize=8)
    save('EDF-4-patterns')


@fig('EDF-5-davisson')
def edf_davisson():
    hc, mc2 = 1239.84198, 510998.95
    d = 0.215                                   # nm, Ni(111) surface row spacing
    E = np.linspace(34, 80, 300)
    lam = hc / np.sqrt(2 * mc2 * E)
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.1))
    phi = np.degrees(np.arcsin(np.clip(lam / d, -1, 1)))
    axs[0].plot(E, phi, color=BLUE, lw=2, label=r'$d\sin\varphi = \lambda$ (surface grating, n = 1)')
    axs[0].plot(54, 50, 'o', color=RED, ms=7, label='Davisson–Germer peak: 54 eV, 50°')
    axs[0].set_xlabel('electron energy (eV)'); axs[0].set_ylabel('reflection angle φ (deg)')
    axs[0].set_title('nickel, d = 0.215 nm', fontsize=9)
    axs[0].legend(fontsize=7)
    ang = np.radians(np.linspace(0, 90, 300))
    I = 0.35 + 0.65 * np.exp(-((np.degrees(ang) - 50) / 7) ** 2) + 0.2 * np.cos(ang) ** 2
    axp = f.add_subplot(1, 2, 2, projection='polar')
    axs[1].axis('off')
    axp.plot(ang, I, color=RED, lw=2)
    axp.set_thetamin(0); axp.set_thetamax(90)
    axp.set_title('scattered intensity vs angle (schematic)', fontsize=8)
    f.tight_layout()
    save('EDF-5-davisson')


@fig('ESI-1-rayleigh')
def esi_rayleigh():
    eps0, e = 8.854e-12, 1.602e-19
    r = np.logspace(-8, -4, 200)
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.2))
    for gam, col, lab in [(0.072, BLUE, 'water (γ = 0.072 N/m)'), (0.0225, ORANGE, 'methanol (γ = 0.0225 N/m)')]:
        q = 8 * np.pi * np.sqrt(eps0 * gam * r ** 3)
        axs[0].loglog(r * 1e6, q / e, color=col, lw=2, label=lab)
    axs[0].set_xlabel('droplet radius (µm)'); axs[0].set_ylabel('Rayleigh limit (elementary charges)')
    axs[0].set_title(r'$q_R = 8\pi\sqrt{\varepsilon_0\gamma r^3}$', fontsize=9)
    axs[0].legend(fontsize=7)
    gam = 0.072
    r0 = 1.0e-6
    q = 0.8 * 8 * np.pi * np.sqrt(eps0 * gam * r0 ** 3)
    rr, qq = [r0], [q]
    rad = r0
    for _ in range(6):
        qR = 8 * np.pi * np.sqrt(eps0 * gam * rad ** 3)
        rnew = (q / (8 * np.pi)) ** (2 / 3) / (eps0 * gam) ** (1 / 3)
        rs = np.linspace(rad, rnew, 30)
        rr += list(rs); qq += [q] * 30
        rad = rnew * 0.98 ** (1 / 3)
        q *= 0.85
        rr.append(rad); qq.append(q)
    rr, qq = np.array(rr), np.array(qq)
    rp = np.logspace(np.log10(rr.min() * 0.8), np.log10(r0 * 1.1), 100)
    axs[1].loglog(rp * 1e6, 8 * np.pi * np.sqrt(eps0 * gam * rp ** 3) / e, color=BLUE, ls='--', lw=1, label='Rayleigh limit')
    axs[1].loglog(rr * 1e6, qq / e, color=RED, lw=2, label='evaporate → fission (−2% mass, −15% charge)')
    axs[1].set_xlabel('droplet radius (µm)'); axs[1].set_ylabel('droplet charge (e)')
    axs[1].set_title('evaporation and Coulomb fission of the parent drop', fontsize=8)
    axs[1].legend(fontsize=6.5, loc='lower right')
    f.tight_layout()
    save('ESI-1-rayleigh')


@fig('ESI-2-envelope')
def esi_envelope():
    M = 16951.5
    mH = 1.00728
    f, axs = plt.subplots(1, 2, figsize=(7.4, 3.2), gridspec_kw={'width_ratios': [1.6, 1]})
    mz = np.linspace(600, 2300, 6000)
    spec = np.zeros_like(mz)
    for n in range(8, 26):
        pos = (M + n * mH) / n
        amp = np.exp(-((n - 17) / 4.0) ** 2)
        spec += amp * np.exp(-((mz - pos) / 1.2) ** 2)
        if n % 2 == 1 and amp > 0.25:
            axs[0].text(pos, amp + 0.04, f'{n}+', ha='center', fontsize=6.5)
    axs[0].plot(mz, spec, color=BLUE, lw=1)
    axs[0].set_xlabel('m/z'); axs[0].set_ylabel('relative intensity'); axs[0].set_ylim(0, 1.2)
    axs[0].set_title('simulated ESI spectrum of myoglobin (16.95 kDa): [M+nH]ⁿ⁺', fontsize=8)
    m1 = (M + 17 * mH) / 17; m2 = (M + 16 * mH) / 16
    n = (m2 - mH) / (m2 - m1)
    Ms = np.linspace(16800, 17100, 400)
    axs[1].plot(Ms, np.exp(-((Ms - M) / 4) ** 2), color=RED, lw=2)
    axs[1].set_xlabel('neutral mass M (Da)'); axs[1].set_yticks([])
    axs[1].set_title(f'deconvolution: from the 17+/16+ pair\nn = (m₂−m_H)/(m₂−m₁) = {n:.2f}', fontsize=8)
    f.tight_layout()
    save('ESI-2-envelope')


@fig('ESI-3-charge-residue')
def esi_charge_residue():
    M = np.logspace(3.5, 6.3, 200)
    f, ax = plt.subplots(figsize=(5.8, 3.3))
    ax.loglog(M / 1000, 0.078 * np.sqrt(M), color=BLUE, lw=2, label=r'Rayleigh charge of a protein-sized water drop, $z_R\approx0.078\sqrt{M}$')
    for name, m, z in [('ubiquitin', 8565, 6), ('cytochrome c', 12360, 7), ('myoglobin', 16950, 9), ('BSA', 66400, 17),
                       ('IgG', 150000, 26), ('GroEL', 801000, 68)]:
        ax.plot(m / 1000, z, 'o', color=RED, ms=5)
        ax.annotate(name, (m / 1000, z), xytext=(4, -10), textcoords='offset points', fontsize=7)
    ax.set_xlabel('protein mass (kDa)'); ax.set_ylabel('charge (native ESI)')
    ax.set_title('folded proteins: charge set by the shrinking drop (CRM)', fontsize=9)
    ax.legend(fontsize=6.5, loc='upper left')
    save('ESI-3-charge-residue')


@fig('ESI-4-taylor')
def esi_taylor():
    f, ax = plt.subplots(figsize=(6.0, 3.0))
    ax.add_patch(Rectangle((-3.0, -0.35), 2.5, 0.7, color=GREY))
    ax.text(-2.9, 0.45, 'capillary (+3 kV)', fontsize=8)
    th = np.radians(49.3)
    L = 1.2
    ax.add_patch(Polygon([[-0.5, -0.35], [-0.5, 0.35], [-0.5 + 0.35 / np.tan(th), 0.0]], closed=True, color=BLUE, alpha=0.7))
    ax.plot([-0.5 + 0.35 / np.tan(th), 1.0], [0, 0], color=BLUE, lw=2)
    rng = np.random.default_rng(3)
    for i in range(40):
        x = 1.0 + rng.exponential(1.2)
        y = rng.normal(0, 0.12 * (x - 0.9))
        ax.plot(x, y, 'o', color=BLUE, ms=max(1.0, 5 - 0.8 * x))
    ax.text(-0.45, -0.75, 'Taylor cone,\nhalf-angle 49.3°', fontsize=7, color=BLUE)
    ax.text(1.1, 0.35, 'jet → charged droplets', fontsize=7)
    ax.add_patch(Rectangle((5.2, -0.9), 0.15, 0.75, color=INK)); ax.add_patch(Rectangle((5.2, 0.15), 0.15, 0.75, color=INK))
    ax.text(4.6, 1.0, 'MS inlet (0 V)', fontsize=7)
    ax.annotate('', (5.15, 0), (4.4, 0), arrowprops=dict(arrowstyle='->', color=RED))
    ax.text(3.0, -0.75, 'evaporation + Coulomb fission → gas-phase ions', fontsize=7, color=RED)
    ax.set_xlim(-3.2, 5.6); ax.set_ylim(-1.1, 1.3); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('electrospray source (schematic)', fontsize=9)
    save('ESI-4-taylor')


@fig('EGN-1-vdg')
def egn_vdg():
    f, axs = plt.subplots(1, 2, figsize=(7.4, 3.4))
    ax = axs[0]
    ax.add_patch(Circle((0, 3.0), 1.0, facecolor='#dddddd', edgecolor=INK, lw=1.5))
    ax.add_patch(Rectangle((-0.35, 0.0), 0.7, 2.2, facecolor='#f3e6c8', edgecolor=INK))
    ax.plot([-0.25, -0.25], [0.3, 2.9], color=ORANGE, lw=3); ax.plot([0.25, 0.25], [0.3, 2.9], color=ORANGE, lw=3)
    ax.add_patch(Circle((0, 0.3), 0.25, facecolor='white', edgecolor=INK))
    ax.add_patch(Circle((0, 2.9), 0.25, facecolor='white', edgecolor=INK))
    for y in np.linspace(0.6, 2.6, 7):
        ax.text(-0.33, y, '+', color=RED, fontsize=8, ha='center', va='center')
    ax.annotate('', (-0.25, 2.5), (-0.25, 1.0), arrowprops=dict(arrowstyle='->', color=RED))
    ax.plot([-0.9, -0.3], [0.6, 0.6], color=INK, lw=1); ax.text(-1.95, 0.5, 'lower comb\n(sprays charge)', fontsize=6.5)
    ax.plot([-0.3, -0.6], [2.9, 3.3], color=INK, lw=1); ax.text(-1.95, 3.4, 'upper comb\n(collects)', fontsize=6.5)
    ang = np.linspace(0, 2 * np.pi, 16, endpoint=False)
    for a in ang:
        ax.text(1.12 * np.cos(a), 3.0 + 1.12 * np.sin(a), '+', color=RED, fontsize=7, ha='center', va='center')
    ax.text(1.2, 4.2, 'E = 0 inside the shell', fontsize=7)
    ax.set_xlim(-2.1, 2.3); ax.set_ylim(-0.2, 4.5); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('Van de Graaff generator', fontsize=9)
    R = np.linspace(0.05, 2.0, 200)
    for Eb, col, lab in [(3e6, BLUE, 'air, 1 atm (3 MV/m)'), (3e6 * 8, RED, 'SF₆/N₂ at ~8 atm (schematic ×8)')]:
        axs[1].plot(R, Eb * R / 1e6, color=col, lw=2, label=lab)
    axs[1].set_xlabel('terminal radius R (m)'); axs[1].set_ylabel('maximum voltage (MV)')
    axs[1].set_title(r'sphere: $V_{max} = E_{breakdown}\cdot R$', fontsize=9)
    axs[1].legend(fontsize=7)
    f.tight_layout()
    save('EGN-1-vdg')


@fig('EGN-2-influence')
def egn_influence():
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.2))
    n = np.arange(0, 21)
    axs[0].semilogy(n, 2.0 ** n, 'o-', color=BLUE, ms=3, label="Bennet's doubler: q × 2 per cycle")
    axs[0].semilogy(n, (1 + 2 / np.e) ** n * 0 + 1.0 * np.exp(0.5 * n), 's-', color=ORANGE, ms=3, label='leaky machine: growth rate reduced')
    axs[0].axhline(1e6, color=GREY, ls=':', lw=1); axs[0].text(0.5, 1.4e6, 'factor 10⁶', fontsize=7, color=GREY)
    axs[0].set_xlabel('cycles'); axs[0].set_ylabel('charge (units of the seed charge)')
    axs[0].set_title('influence machines amplify a tiny seed charge', fontsize=8)
    axs[0].legend(fontsize=7)
    t = np.linspace(0, 10, 300)
    k, Vb = 0.9, 15.0
    V = 0.01 * np.exp(k * t)
    V = np.where(V < Vb, V, np.nan)
    axs[1].plot(t, V, color=RED, lw=2)
    tb = np.log(Vb / 0.01) / k
    axs[1].axvline(tb, color=GREY, ls=':', lw=1)
    axs[1].text(tb - 3.6, 13, 'spark at\nbreakdown', fontsize=7)
    axs[1].set_xlabel('time (s)'); axs[1].set_ylabel('voltage (kV)')
    axs[1].set_title("Kelvin's water dropper: dV/dt = kV → exponential", fontsize=8)
    f.tight_layout()
    save('EGN-2-influence')


@fig('EGN-3-timeline')
def egn_timeline():
    events = [(1663, 'Guericke: sulphur globe'), (1706, 'Hauksbee: glass globe'), (1745, 'Leyden jar'),
              (1768, 'Ramsden: plate machine'), (1775, 'Volta: electrophorus'), (1787, 'Bennet: doubler'),
              (1788, 'Nicholson: rotating doubler'), (1865, 'Holtz, Toepler: influence machines'),
              (1867, 'Kelvin: water dropper'), (1883, 'Wimshurst machine'), (1893, 'Bonetti: sectorless'),
              (1929, 'Van de Graaff'), (1960, 'Pelletron (1960s)')]
    f, ax = plt.subplots(figsize=(6.6, 3.6))
    ax.axhline(0, color=INK, lw=1)
    hs = [1.0, -1.0, 2.6, -2.4, 1.2, -1.0, 2.0, -2.6, 1.0, -1.0, 2.3, -1.6, 1.0]
    for i, (y, lab) in enumerate(events):
        h = hs[i]
        ax.plot([y, y], [0, h], color=GREY, lw=0.8)
        ax.plot(y, 0, 'o', color=BLUE if y < 1800 else (GREEN if y < 1900 else RED), ms=5)
        ax.text(y, h + (0.1 if h > 0 else -0.3), f'{y}\n{lab}' if h > 0 else f'{lab}\n{y}', ha='center', fontsize=6.5,
                va='bottom' if h > 0 else 'top')
    ax.set_ylim(-3.9, 3.9); ax.set_xlim(1640, 1985); ax.set_yticks([])
    ax.set_title('electrostatic machines: friction (blue) → influence (green) → belt/chain (red)', fontsize=8)
    for sp in ['left', 'right', 'top']:
        ax.spines[sp].set_visible(False)
    save('EGN-3-timeline')


@fig('EMB-1-materials')
def emb_materials():
    mats = [('aggregate', 0.083, 2240), ('concrete', 1.11, 2400), ('brick', 3.0, 1700), ('timber', 8.5, 600),
            ('glass', 15.0, 2500), ('steel', 20.1, 7800), ('copper', 42.0, 8600), ('stainless steel', 56.7, 7850),
            ('PVC', 77.2, 1380), ('EPS insulation', 88.6, 20), ('aluminium', 155.0, 2700)]
    names = [m[0] for m in mats]
    f, axs = plt.subplots(1, 2, figsize=(7.6, 3.6))
    y = np.arange(len(mats))
    axs[0].barh(y, [m[1] for m in mats], color=BLUE)
    axs[0].set_xscale('log'); axs[0].set_yticks(y); axs[0].set_yticklabels(names, fontsize=7)
    axs[0].set_xlabel('MJ per kg'); axs[0].set_title('embodied energy per mass (ICE, Bath)', fontsize=8)
    axs[1].barh(y, [m[1] * m[2] / 1000 for m in mats], color=ORANGE)
    axs[1].set_xscale('log'); axs[1].set_yticks(y); axs[1].set_yticklabels([])
    axs[1].set_xlabel('GJ per m³'); axs[1].set_title('per volume (× density): insulation is cheap', fontsize=8)
    f.tight_layout()
    save('EMB-1-materials')


@fig('EMB-2-eroei')
def emb_eroei():
    R = np.linspace(1.05, 50, 400)
    f, ax = plt.subplots(figsize=(5.8, 3.3))
    ax.plot(R, 100 * (1 - 1 / R), color=BLUE, lw=2, label='net energy share: 1 − 1/EROEI')
    ax.plot(R, 100 / (R - 1), color=RED, lw=2, label='embodied add-on per unit of net energy: 1/(EROEI − 1)')
    ax.axvline(8, color=GREY, ls=':', lw=1); ax.text(8.5, 60, 'EROEI = 8:\nadd 1/7 = 14.3%', fontsize=7)
    ax.set_ylim(0, 100); ax.set_xlabel('EROEI'); ax.set_ylabel('%')
    ax.set_title('the "net energy cliff"', fontsize=9)
    ax.legend(fontsize=7, loc='center right')
    save('EMB-2-eroei')


@fig('EMB-3-pv')
def emb_pv():
    G = np.linspace(800, 2400, 200)          # kWh/m2/yr
    f, ax = plt.subplots(figsize=(5.8, 3.3))
    for name, E, eta, col in [('monocrystalline', 1319.5, 0.18, BLUE), ('polycrystalline', 1130.5, 0.16, GREEN),
                              ('thin film', 362.5, 0.11, ORANGE)]:
        ax.plot(G, E / (eta * 0.8 * G), color=col, lw=2, label=f'{name}: {E:.0f} kWh/m², η = {eta:.0%}')
    ax.axvspan(1000, 1150, color=GREY, alpha=0.15); ax.text(1010, 9.5, 'UK', fontsize=7)
    ax.axvspan(1900, 2200, color=ORANGE, alpha=0.12); ax.text(1950, 9.5, 'Israel', fontsize=7)
    ax.set_ylim(0, 10.5); ax.set_xlabel('solar irradiation (kWh per m² per year)'); ax.set_ylabel('energy payback time (years)')
    ax.set_title('PV energy payback = embodied energy / yearly output (0.8 system factor)', fontsize=8)
    ax.legend(fontsize=7)
    save('EMB-3-pv')


@fig('EMB-4-building')
def emb_building():
    yrs = np.linspace(0, 60, 300)
    f, ax = plt.subplots(figsize=(5.8, 3.3))
    for lab, E0, op, col in [('standard house', 1500, 150, RED), ('low-energy house (more insulation)', 2000, 50, BLUE),
                             ('passive house + heat pump', 2400, 20, GREEN)]:
        ax.plot(yrs, E0 + op * yrs, color=col, lw=2, label=lab)
    ax.set_xlabel('years in use'); ax.set_ylabel('cumulative energy (GJ, schematic)')
    ax.set_title('embodied (intercept) + operational (slope) energy', fontsize=9)
    ax.legend(fontsize=7)
    save('EMB-4-building')


@fig('END-1-map')
def end_map():
    pts = [('hydrogen (liquid)', 120, 8.49, BLUE), ('hydrogen 700 bar', 120, 4.5, BLUE), ('methane (1 atm)', 55.6, 0.0378, BLUE),
           ('LNG', 53.6, 22.2, BLUE), ('gasoline', 46.4, 34.2, RED), ('diesel', 45.6, 38.6, RED), ('jet fuel', 43, 35, RED),
           ('ethanol', 30, 24, ORANGE), ('methanol', 19.7, 15.6, ORANGE), ('coal (bituminous)', 30, 37, INK),
           ('wood', 18, 9, ORANGE), ('aluminium', 31, 83.8, GREY), ('iron (→Fe2O3)', 7.4, 57.7, GREY),
           ('TNT', 4.184, 6.92, GREY), ('Li-ion battery', 0.7, 2.0, GREEN), ('lead-acid', 0.17, 0.56, GREEN),
           ('alkaline cell', 0.48, 1.3, GREEN), ('supercapacitor', 0.02, 0.03, GREEN), ('compressed air 300 bar', 0.5, 0.2, '#8888cc')]
    f, ax = plt.subplots(figsize=(6.4, 4.0))
    side = {'diesel': 200, 'gasoline': 110, 'jet fuel': 60, 'coal (bituminous)': 33, 'ethanol': 18, 'methanol': 10}
    offs = {'aluminium': (8, 2), 'iron (→Fe2O3)': (-30, 10), 'wood': (8, -10), 'LNG': (8, -6)}
    for name, se, ed, col in pts:
        ax.loglog(se, ed, 'o', color=col, ms=6)
        if name in side:
            ax.annotate(name, (se, ed), xytext=(0.6, side[name]), textcoords='data', fontsize=6.5, va='center',
                        arrowprops=dict(arrowstyle='-', color=GREY, lw=0.5))
        else:
            ax.annotate(name, (se, ed), xytext=offs.get(name, (4, 3)), textcoords='offset points', fontsize=6.5)
    ax.set_xlabel('specific energy (MJ/kg)'); ax.set_ylabel('energy density (MJ/L)')
    ax.set_xlim(0.01, 400); ax.set_ylim(0.01, 400)
    ax.set_title('fuels and storage: per kilogram vs per litre (oxidiser not counted for fuels)', fontsize=8)
    save('END-1-map')


@fig('END-2-orders')
def end_orders():
    items = [('water, 100 m dam', 0.000981), ('flywheel', 0.4), ('compressed air 300 bar', 0.5), ('lead-acid battery', 0.17),
             ('Li-ion battery', 0.7), ('TNT', 4.18), ('wood', 18), ('gasoline', 46.4), ('hydrogen (LHV)', 120),
             ('Pu-238 decay (RTG)', 2.24e6), ('U fission (breeder)', 8.06e7), ('D–T fusion', 3.37e8),
             ('H → He fusion', 6.4e8), ('matter–antimatter', 8.99e10)]
    f, ax = plt.subplots(figsize=(6.4, 3.8))
    y = np.arange(len(items))
    cols = [GREEN if v < 1 else (ORANGE if v < 1e3 else (RED if v < 1e10 else INK)) for _, v in items]
    ax.barh(y, [v for _, v in items], color=cols)
    ax.set_xscale('log'); ax.set_yticks(y); ax.set_yticklabels([n for n, _ in items], fontsize=7)
    ax.set_xlabel('specific energy (MJ/kg), log scale')
    ax.set_title('14 orders of magnitude: mechanical → chemical → nuclear → E = mc²', fontsize=8)
    save('END-2-orders')


@fig('END-3-fields')
def end_fields():
    eps0, mu0 = 8.854e-12, 4e-7 * np.pi
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.2))
    E = np.logspace(3, 10, 200)
    axs[0].loglog(E, eps0 * E ** 2 / 2, color=BLUE, lw=2)
    for v, lab in [(3e6, 'air breakdown\n3 MV/m: 40 J/m³'), (1e9, 'inside a capacitor\nfilm ~1 GV/m')]:
        axs[0].plot(v, eps0 * v ** 2 / 2, 'o', color=RED)
        axs[0].annotate(lab, (v, eps0 * v ** 2 / 2), xytext=(6, -14), textcoords='offset points', fontsize=7)
    axs[0].set_xlabel('electric field (V/m)'); axs[0].set_ylabel('energy density (J/m³)')
    axs[0].set_title(r'$u = \varepsilon_0E^2/2$', fontsize=9)
    B = np.logspace(-5, 2, 200)
    axs[1].loglog(B, B ** 2 / (2 * mu0), color=ORANGE, lw=2)
    for v, lab in [(5e-5, "Earth's field"), (1.0, '1 T: 0.4 MJ/m³'), (8.3, 'LHC dipole'), (45, '45 T record')]:
        axs[1].plot(v, v ** 2 / (2 * mu0), 'o', color=RED)
        axs[1].annotate(lab, (v, v ** 2 / (2 * mu0)), xytext=(-60 if v > 10 else 6, -14 if v < 10 else 6),
                        textcoords='offset points', fontsize=7)
    axs[1].set_xlabel('magnetic field (T)'); axs[1].set_ylabel('energy density (J/m³) = magnetic pressure (Pa)')
    axs[1].set_title(r'$u = B^2/2\mu_0$', fontsize=9)
    f.tight_layout()
    save('END-3-fields')


@fig('END-4-resilience')
def end_resilience():
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.2))
    eps = np.linspace(0, 0.011, 100)
    E = 210e3   # MPa
    sig = E * eps
    axs[0].plot(eps * 100, sig, color=BLUE, lw=2)
    axs[0].fill_between(eps * 100, 0, sig, color=BLUE, alpha=0.2)
    axs[0].text(0.45, 600, r'area = $\sigma\varepsilon/2 = \sigma^2/2E$', fontsize=10)
    axs[0].set_xlabel('strain (%)'); axs[0].set_ylabel('stress (MPa)')
    axs[0].set_title('elastic energy per volume (spring steel)', fontsize=9)
    mats = [('rubber band', 4000), ('spring steel A228', 1600), ('acetal', 908), ('CuBe', 684), ('Al 7077-T8', 399),
            ('mild steel', 42.4), ('copper', 23.1), ('glass', 8)]
    y = np.arange(len(mats))
    axs[1].barh(y, [m[1] for m in mats], color=ORANGE)
    axs[1].set_xscale('log'); axs[1].set_yticks(y); axs[1].set_yticklabels([m[0] for m in mats], fontsize=7)
    axs[1].set_xlabel('J/kg (log)')
    axs[1].set_title('mechanical storage per mass', fontsize=9)
    f.tight_layout()
    save('END-4-resilience')


@fig('ENI-1-buildup')
def eni_buildup():
    rng = np.random.default_rng(7)
    x = np.linspace(-1, 1, 2001)
    pdf = np.cos(np.pi * 6 * x) ** 2 * np.sinc(2.2 * x) ** 2
    pdf /= pdf.sum()
    f, axs = plt.subplots(1, 4, figsize=(7.6, 2.6), sharey=True)
    for ax, n in zip(axs, [20, 200, 2000, 20000]):
        xs = rng.choice(x, size=n, p=pdf) + rng.normal(0, 0.004, n)
        ys = rng.uniform(0, 1, n)
        ax.scatter(xs, ys, s=0.6 if n > 2000 else 3, color=INK, alpha=0.6 if n > 2000 else 0.9, linewidths=0)
        ax.set_xlim(-1, 1); ax.set_ylim(0, 1); ax.set_xticks([]); ax.set_yticks([])
        ax.set_title(f'{n} electrons', fontsize=8)
    f.suptitle('each electron lands at one point; the fringes exist only in the ensemble', fontsize=8)
    f.tight_layout()
    save('ENI-1-buildup')


@fig('ENI-2-superposition')
def eni_superposition():
    x = np.linspace(-1, 1, 1500)
    env1 = np.exp(-((x + 0.08) / 0.45) ** 2)
    env2 = np.exp(-((x - 0.08) / 0.45) ** 2)
    k = 30
    a1 = np.sqrt(env1) * np.exp(1j * k * x / 2)
    a2 = np.sqrt(env2) * np.exp(-1j * k * x / 2)
    coh = np.abs(a1 + a2) ** 2 / 2
    mix = (np.abs(a1) ** 2 + np.abs(a2) ** 2) / 2
    f, ax = plt.subplots(figsize=(6.4, 3.0))
    ax.plot(x, coh, color=BLUE, lw=1.6, label='superposition (|1⟩+|2⟩)/√2: |a₁+a₂|²/2')
    ax.plot(x, mix, color=RED, lw=2, ls='--', label='50/50 mixture: (|a₁|²+|a₂|²)/2')
    ax.plot(x, np.abs(a1) ** 2 / 2, color=GREY, lw=0.8, ls=':', label='one slit only')
    ax.set_xlabel('position on screen (arb.)'); ax.set_ylabel('probability density')
    ax.legend(fontsize=7, loc='upper right', frameon=False); ax.set_ylim(0, 2.3)
    ax.set_title('same single-slit statistics, different ensembles: the cross term 2Re(a₁a₂*)', fontsize=8)
    save('ENI-2-superposition')


@fig('ENI-3-zeno')
def eni_zeno():
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.0))
    t = np.linspace(0, 1, 400)
    axs[0].plot(t, np.sin(np.pi * t / 2) ** 2, color=GREY, lw=1.5, label='no measurement')
    for N, col in [(4, ORANGE), (16, RED), (64, BLUE)]:
        tt = np.linspace(0, 1, 2000)
        k = np.floor(tt * N + 1e-12); tau = tt - k / N
        z = np.cos(np.pi / N) ** k * np.cos(np.pi * tau)
        axs[0].plot(tt, (1 - z) / 2, color=col, lw=1.3, label=f'N = {N} measurements')
    axs[0].set_xlabel('time / (π-pulse duration)'); axs[0].set_ylabel('probability of having made the transition')
    axs[0].legend(fontsize=7, frameon=False); axs[0].set_title('repeated measurement slows the transition', fontsize=8)
    Ns = np.array([1, 2, 4, 8, 16, 32, 64])
    P = (1 - np.cos(np.pi / Ns) ** Ns) / 2
    axs[1].loglog(Ns, P, 'o-', color=BLUE, label=r'$(1-\cos^N(\pi/N))/2$')
    nn = np.logspace(0.4, 2, 50)
    axs[1].loglog(nn, np.pi ** 2 / (4 * nn), '--', color=RED, label=r'bound $\pi^2/4N$')
    axs[1].set_xlabel('number of measurements N'); axs[1].set_ylabel('final transition probability')
    axs[1].legend(fontsize=7, frameon=False); axs[1].set_title('Itano et al. (1990) protocol', fontsize=8)
    f.tight_layout()
    save('ENI-3-zeno')


@fig('ENI-4-duane')
def eni_duane():
    f, ax = plt.subplots(figsize=(6.0, 3.2))
    ax.set_xlim(-0.5, 6.5); ax.set_ylim(-3.2, 3.2); ax.axis('off')
    for y in np.arange(-3, 3.01, 0.5):
        ax.plot([2, 2], [y + 0.08, y + 0.42], color=INK, lw=3)
    ax.annotate('', xy=(1.9, 0), xytext=(0, 0), arrowprops=dict(arrowstyle='->', lw=2, color=BLUE))
    ax.text(0.2, 0.25, 'p', color=BLUE, fontsize=11)
    for n, col in [(-2, GREY), (-1, ORANGE), (0, BLUE), (1, ORANGE), (2, GREY)]:
        th = np.arcsin(n * 0.3)
        ax.annotate('', xy=(2.1 + 3.8 * np.cos(th), 3.8 * np.sin(th)), xytext=(2.1, 0),
                    arrowprops=dict(arrowstyle='->', lw=1.6, color=col))
        ax.text(2.2 + 4.0 * np.cos(th), 4.0 * np.sin(th), f'n = {n}', fontsize=8, va='center')
    ax.text(-0.45, -2.5, 'grating, period d:\nmomentum transfer\nin quanta h/d', fontsize=8)
    ax.text(3.0, -3.1, r'$p\,\sin\theta_n = n\,h/d \;\Leftrightarrow\; d\,\sin\theta_n = n\,\lambda$', fontsize=10)
    save('ENI-4-duane')


@fig('ETC-1-icewater')
def etc_icewater():
    Tr, Tg = 293.15, 273.15
    t = np.linspace(0, 60, 300)          # minutes
    Q = 33400 * (1 - np.exp(-t / 15))     # J: 100 g of ice melting, saturating
    f, ax = plt.subplots(figsize=(6.2, 3.2))
    ax.plot(t, Q / Tg, color=BLUE, lw=2, label='glass of ice water: +Q/273.15 K')
    ax.plot(t, -Q / Tr, color=RED, lw=2, label='room: −Q/293.15 K')
    ax.plot(t, Q / Tg - Q / Tr, color=INK, lw=2.4, label='total (isolated system)')
    ax.axhline(0, color=GREY, lw=0.6)
    ax.set_xlabel('time (min)'); ax.set_ylabel('entropy change (J/K)')
    ax.legend(fontsize=7, frameon=False, loc='center', bbox_to_anchor=(0.62, 0.68))
    ax.set_title('100 g of ice melting in a 20 °C room: ΔS_total = Q(1/T_glass − 1/T_room) ≈ +8.3 J/K', fontsize=8)
    save('ETC-1-icewater')


@fig('ETC-2-paths')
def etc_paths():
    R = 8.314; Cp = 3.5 * R
    T0, P0, T1, P1 = 300.0, 1.0, 600.0, 10.0
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.2))
    ax = axs[0]
    ax.annotate('', xy=(T1, P0), xytext=(T0, P0), arrowprops=dict(arrowstyle='->', color=BLUE, lw=2))
    ax.annotate('', xy=(T1, P1), xytext=(T1, P0), arrowprops=dict(arrowstyle='->', color=BLUE, lw=2))
    ax.annotate('', xy=(T0, P1), xytext=(T0, P0), arrowprops=dict(arrowstyle='->', color=RED, lw=2))
    ax.annotate('', xy=(T1, P1), xytext=(T0, P1), arrowprops=dict(arrowstyle='->', color=RED, lw=2))
    TT = np.linspace(T0, T1, 50)
    ax.plot(TT, P0 * (P1 / P0) ** ((TT - T0) / (T1 - T0)), color=GREEN, lw=2, ls='--')
    ax.plot([T0, T1], [P0, P1], 'o', color=INK)
    ax.text(T0 - 5, P0 - 0.8, 'A (300 K, 1 bar)', fontsize=7, ha='left')
    ax.text(T1 - 5, P1 + 0.4, 'B (600 K, 10 bar)', fontsize=7, ha='right')
    ax.set_xlabel('T (K)'); ax.set_ylabel('P (bar)'); ax.set_ylim(-0.5, 11.5); ax.set_xlim(260, 640)
    ax.set_title('three paths from A to B', fontsize=8)
    ax = axs[1]
    u = np.linspace(0, 1, 101)
    pathA = np.where(u < 0.5, Cp * np.log((T0 + (T1 - T0) * 2 * u) / T0),
                     Cp * np.log(T1 / T0) - R * np.log((P0 + (P1 - P0) * (2 * u - 1).clip(0)) / P0))
    pathB = np.where(u < 0.5, -R * np.log((P0 + (P1 - P0) * 2 * u) / P0),
                     -R * np.log(P1 / P0) + Cp * np.log((T0 + (T1 - T0) * (2 * u - 1).clip(0)) / T0))
    Tu = T0 + (T1 - T0) * u; Pu = P0 * (P1 / P0) ** u
    pathC = Cp * np.log(Tu / T0) - R * np.log(Pu / P0)
    ax.plot(u, pathA, color=BLUE, lw=2, label='heat at 1 bar, then compress at 600 K')
    ax.plot(u, pathB, color=RED, lw=2, label='compress at 300 K, then heat at 10 bar')
    ax.plot(u, pathC, color=GREEN, lw=2, ls='--', label='diagonal')
    total = Cp * np.log(T1 / T0) - R * np.log(P1 / P0)
    ax.plot(1, total, 'o', color=INK); ax.text(0.97, total + 1.5, f'ΔS = {total:.2f} J/(mol·K)', fontsize=7, ha='right')
    ax.axhline(0, color=GREY, lw=0.6)
    ax.set_xlabel('progress along the path'); ax.set_ylabel('S − S(A)  (J/(mol·K))')
    ax.legend(fontsize=6.5, frameon=False, loc='lower left')
    ax.set_title('ideal diatomic gas: every path ends at the same ΔS', fontsize=8)
    f.tight_layout()
    save('ETC-2-paths')


@fig('ETC-3-TS-N2')
def etc_ts_n2():
    import CoolProp.CoolProp as CP
    fl = 'Nitrogen'
    Tt, Tc = CP.PropsSI('Ttriple', fl), CP.PropsSI('Tcrit', fl)
    f, ax = plt.subplots(figsize=(6.4, 4.2))
    Ts = np.linspace(Tt + 0.01, Tc - 0.05, 200)
    sl = np.array([CP.PropsSI('S', 'T', T, 'Q', 0, fl) for T in Ts]) / 1000
    sv = np.array([CP.PropsSI('S', 'T', T, 'Q', 1, fl) for T in Ts]) / 1000
    ax.plot(np.r_[sl, sv[::-1]], np.r_[Ts, Ts[::-1]], color=RED, lw=2)
    for P in [1, 5, 10, 20, 50, 100, 200]:
        TT = np.linspace(Tt + 0.5, 300, 300)
        ss = []
        for T in TT:
            try:
                ss.append(CP.PropsSI('S', 'T', T, 'P', P * 1e5, fl) / 1000)
            except ValueError:
                ss.append(np.nan)
        ax.plot(ss, TT, color=INK, lw=0.8)
        k = np.nanargmax(np.array(ss) > -1e9) if P < 50 else -1
        ax.text(ss[-1] + 0.02, 300, f'{P}', fontsize=6, va='bottom')
    for H in [0, 100, 200, 300]:
        Pg = np.logspace(5, np.log10(2e7), 200)
        pts = []
        for P in Pg:
            try:
                T = CP.PropsSI('T', 'H', H * 1e3, 'P', P, fl)
                s_ = CP.PropsSI('S', 'H', H * 1e3, 'P', P, fl) / 1000
                if Tt < T <= 300:
                    pts.append((s_, T))
            except ValueError:
                pass
        if pts:
            pts = np.array(pts)
            ax.plot(pts[:, 0], pts[:, 1], color=BLUE, lw=0.8)
            ax.text(pts[0, 0], pts[0, 1] + 3, f'{H}', color=BLUE, fontsize=6)
    ax.set_xlabel('specific entropy s (kJ/(kg·K))'); ax.set_ylabel('temperature T (K)')
    ax.set_ylim(60, 310)
    ax.set_title('T–s diagram of nitrogen: saturation dome (red), isobars in bar (black), isenthalps in kJ/kg (blue)', fontsize=7)
    save('ETC-3-TS-N2')


@fig('ETC-4-lostwork')
def etc_lostwork():
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.2))
    TH = np.linspace(300, 1500, 200); Ta = 300
    axs[0].plot(TH, 1 - Ta / TH, color=BLUE, lw=2, label='heat engine: W_max/Q_H = 1 − T_a/T_H')
    axs[0].set_xlabel('T_H (K), with T_a = 300 K'); axs[0].set_ylabel('W_max / Q_H')
    axs[0].set_title('Carnot limit for a heat engine', fontsize=8); axs[0].set_ylim(0, 1)
    Si = np.linspace(0, 1.0, 50); QH = 1000; THv = 600
    W = (1 - Ta / THv) * QH - Ta * Si
    axs[1].plot(Si, W, color=BLUE, lw=2, label='work W')
    axs[1].plot(Si, Ta / THv * QH + Ta * Si, color=RED, lw=2, label='heat to cold sink Q_a')
    axs[1].axhline((1 - Ta / THv) * QH, color=GREY, ls=':', lw=1)
    axs[1].text(0.6, (1 - Ta / THv) * QH + 15, 'W_max (Carnot)', fontsize=7)
    axs[1].set_xlabel('entropy produced per cycle S_i (J/K)'); axs[1].set_ylabel('energy per cycle (J)')
    axs[1].set_title('Q_H = 1000 J, T_H = 600 K, T_a = 300 K: lost work T_a·S_i', fontsize=8)
    axs[1].legend(fontsize=7, frameon=False, loc='center right')
    f.tight_layout()
    save('ETC-4-lostwork')


@fig('EDP-1-einstein')
def edp_einstein():
    from math import lgamma
    def lnOmega(N, q):
        return lgamma(q + N) - lgamma(q + 1) - lgamma(N)
    NA, NB, q = 300, 200, 100
    qa = np.arange(0, q + 1)
    la = np.array([lnOmega(NA, x) for x in qa]); lb = np.array([lnOmega(NB, q - x) for x in qa])
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.2))
    axs[0].plot(qa, la, color=BLUE, lw=1.8, label='ln Ω_A (300 oscillators)')
    axs[0].plot(qa, lb, color=RED, lw=1.8, label='ln Ω_B (200 oscillators)')
    axs[0].plot(qa, la + lb, color=INK, lw=2.2, label='ln Ω_A + ln Ω_B = S/k')
    k = np.argmax(la + lb)
    axs[0].axvline(qa[k], color=GREY, ls=':', lw=1)
    axs[0].text(qa[k] + 2, 120, f'max at q_A = {qa[k]}\n(energy shared ∝ size)', fontsize=7)
    axs[0].set_xlabel('quanta in solid A (of 100)'); axs[0].set_ylabel('ln (number of microstates)')
    axs[0].set_ylim(-110, 290)
    axs[0].legend(fontsize=6.5, frameon=False, loc='lower center')
    axs[0].set_title('two Einstein solids sharing 100 quanta', fontsize=8)
    P = np.exp(la + lb - (la + lb).max()); P /= P.sum()
    axs[1].bar(qa, P, color=BLUE, width=1.0)
    axs[1].set_xlabel('quanta in solid A'); axs[1].set_ylabel('probability')
    axs[1].set_title('all microstates equally likely ⇒ sharply peaked split', fontsize=8)
    f.tight_layout()
    save('EDP-1-einstein')


@fig('EDP-2-box')
def edp_box():
    f, axs = plt.subplots(1, 2, figsize=(6.8, 3.4), sharey=True)
    kT = 30.0
    for ax, L, title in [(axs[0], 1.0, 'box of length L'), (axs[1], 2.0, 'after expansion to 2L')]:
        n = np.arange(1, 60)
        E = n ** 2 / L ** 2
        w = np.exp(-E / kT); w /= w.sum()
        for En, wn in zip(E, w):
            if En < 120:
                ax.plot([0, 1], [En, En], color=GREY, lw=0.6)
                ax.plot([1.05, 1.05 + 6 * wn], [En, En], color=BLUE, lw=2)
        ax.set_xlim(0, 2.0); ax.set_ylim(0, 120); ax.set_xticks([])
        nacc = np.exp(-(w * np.log(w)).sum())
        ax.set_title(f'{title}\n≈ {nacc:.0f} levels effectively occupied', fontsize=8)
    axs[0].set_ylabel('energy (units of h²/8mL²)')
    f.suptitle('same temperature (free expansion of an ideal gas), levels 4× closer: the energy is spread over more states', fontsize=8)
    f.tight_layout()
    save('EDP-2-box')


@fig('EDP-3-qT')
def edp_qT():
    T = np.linspace(100, 1000, 200)
    f, ax = plt.subplots(figsize=(6.0, 3.0))
    ax.plot(T, 1000 / T, color=BLUE, lw=2)
    for Tv in [273.15, 373.15, 600]:
        ax.plot(Tv, 1000 / Tv, 'o', color=RED)
        ax.annotate(f'{1000 / Tv:.2f} J/K at {Tv:.0f} K', (Tv, 1000 / Tv), xytext=(8, 6), textcoords='offset points', fontsize=7)
    ax.set_xlabel('temperature at which 1000 J is added (K)'); ax.set_ylabel('entropy increase q/T (J/K)')
    ax.set_title('the same energy disperses "more" into a cold body than into a hot one', fontsize=8)
    save('EDP-3-qT')


@fig('EOD-1-box')
def eod_box():
    from math import lgamma, log
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.2))
    for N, col in [(10, ORANGE), (100, BLUE), (1000, INK)]:
        k = np.arange(0, N + 1)
        lnW = np.array([lgamma(N + 1) - lgamma(x + 1) - lgamma(N - x + 1) for x in k])
        P = np.exp(lnW - N * log(2))
        axs[0].plot(k / N, P * N, color=col, lw=1.6, label=f'N = {N}')
        axs[1].plot(k / N, lnW / N, color=col, lw=1.6, label=f'N = {N}')
    axs[0].set_xlabel('fraction of particles in the left half'); axs[0].set_ylabel('probability density')
    axs[0].set_title('random placement: the even split dominates', fontsize=8); axs[0].legend(fontsize=7, frameon=False)
    axs[1].axhline(np.log(2), color=GREY, ls=':', lw=1)
    axs[1].text(0.02, np.log(2) + 0.02, 'ln 2 per particle', fontsize=7)
    axs[1].set_xlabel('fraction of particles in the left half'); axs[1].set_ylabel('(ln W)/N = S/(N k_B)')
    axs[1].set_title('"all on one side" has W = 1, S = 0', fontsize=8); axs[1].set_ylim(0, 0.8)
    f.tight_layout()
    save('EOD-1-box')


@fig('EOD-2-water')
def eod_water():
    Tm, Tb = 273.15, 373.15
    T1 = np.linspace(5, Tm, 100); S_ice = 0.137 * T1 + 3.95
    T2 = np.linspace(Tm, Tb, 100); S_liq = 69.95 + 75.3 * np.log(T2 / 298.15)
    T3 = np.linspace(Tb, 500, 100); S_gas = 195.8 + 33.6 * np.log(T3 / Tb)
    f, ax = plt.subplots(figsize=(6.2, 3.6))
    ax.plot(T1, S_ice, color=BLUE, lw=2, label='ice')
    ax.plot(T2, S_liq, color=GREEN, lw=2, label='liquid water')
    ax.plot(T3, S_gas, color=RED, lw=2, label='steam (1 atm)')
    ax.plot([Tm, Tm], [S_ice[-1], S_liq[0]], color=GREY, ls='--')
    ax.plot([Tb, Tb], [S_liq[-1], S_gas[0]], color=GREY, ls='--')
    ax.text(Tm + 4, 25, 'melting: ΔS = 6010/273.15\n≈ 22.0 J/(mol·K)', fontsize=7)
    ax.text(Tb + 4, 140, 'boiling: ΔS = 40 660/373.15\n≈ 109 J/(mol·K)', fontsize=7)
    ax.annotate('residual entropy ≈ R ln(3/2)\n(proton disorder, Pauling)', (5, 4.6), xytext=(40, 40), textcoords='data',
                fontsize=7, arrowprops=dict(arrowstyle='->', color=GREY))
    ax.set_xlabel('temperature (K)'); ax.set_ylabel('molar entropy (J/(mol·K))')
    ax.legend(fontsize=7, frameon=False, loc='upper left'); ax.set_ylim(0, 230)
    ax.set_title('entropy of H₂O at 1 atm: solid < liquid < gas, with jumps at the transitions', fontsize=8)
    save('EOD-2-water')


@fig('EOD-3-demag')
def eod_demag():
    muB, kB = 9.274e-24, 1.380649e-23
    T = np.logspace(-3, 1, 400)
    def S(B, T):
        x = muB * B / (kB * T)
        return np.log(2 * np.cosh(x)) - x * np.tanh(x)
    f, ax = plt.subplots(figsize=(6.2, 3.6))
    Bi = 5.0
    for B, col, lab in [(Bi, BLUE, 'B = 5 T'), (0.01, RED, 'B = 0.01 T (residual internal field)')]:
        ax.semilogx(T, S(B, T), color=col, lw=2, label=lab)
    Ti = 2.0; Si = S(Bi, Ti); Tf = Ti * 0.01 / Bi
    ax.annotate('', xy=(Ti, Si), xytext=(Ti, np.log(2) * 0.998), arrowprops=dict(arrowstyle='->', color=INK, lw=1.5))
    ax.annotate('', xy=(Tf, Si), xytext=(Ti, Si), arrowprops=dict(arrowstyle='->', color=GREEN, lw=2))
    ax.text(2.3, 0.45, '1. magnetize at 2 K\n(heat to the helium bath)', fontsize=7)
    ax.text(0.03, Si + 0.05, '2. remove field adiabatically:\nS constant ⇒ B/T constant', fontsize=7, color=GREEN)
    ax.plot(Tf, Si, 'o', color=GREEN); ax.text(Tf * 1.15, Si + 0.02, f'{Tf * 1000:.0f} mK', fontsize=7)
    ax.axhline(np.log(2), color=GREY, ls=':', lw=1); ax.text(1.5e-3, np.log(2) + 0.01, 'ln 2 (random spins)', fontsize=7)
    ax.set_xlabel('temperature (K)'); ax.set_ylabel('spin entropy per ion, S/k_B')
    ax.legend(fontsize=7, frameon=False, loc='lower right'); ax.set_ylim(0, 0.8)
    ax.set_title('adiabatic demagnetization of a spin-½ paramagnet', fontsize=8)
    save('EOD-3-demag')


@fig('EOD-4-hardspheres')
def eod_hardspheres():
    phi = np.linspace(0.01, 0.53, 300)
    Zf = (1 + phi + phi ** 2 - phi ** 3) / (1 - phi) ** 3
    pcp = np.pi / (3 * np.sqrt(2))
    phis = np.linspace(0.50, 0.72, 300); z = phis / pcp
    Zs = 3 / (1 - z) - 0.5921 * (z - 0.7072) / (z - 0.601)
    f, ax = plt.subplots(figsize=(6.2, 3.6))
    ax.plot(phi, Zf, color=BLUE, lw=2, label='fluid (Carnahan–Starling)')
    ax.plot(phis, Zs, color=RED, lw=2, label='fcc crystal (Speedy)')
    ax.axvspan(0.494, 0.545, color=GREY, alpha=0.25)
    ax.text(0.497, 40, 'coexistence\n0.494–0.545', fontsize=7)
    ax.axvline(pcp, color=INK, ls=':', lw=1); ax.text(pcp - 0.005, 40, 'close packing\nπ/(3√2) = 0.7405', fontsize=7, ha='right')
    ax.set_xlabel('packing fraction φ'); ax.set_ylabel('compressibility factor PV/(Nk_BT)')
    ax.set_ylim(0, 50); ax.set_xlim(0, 0.76); ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('hard spheres: no energy at all, yet they crystallize — entropy-driven order', fontsize=8)
    save('EOD-4-hardspheres')


@fig('EST-1-coins')
def est_coins():
    from math import comb, log10
    n = np.arange(0, 101)
    W = np.array([comb(100, int(k)) for k in n], dtype=float)
    f, ax = plt.subplots(figsize=(6.2, 3.2))
    ax.semilogy(n, W, 'o', ms=2.5, color=BLUE)
    ax.annotate('50 heads: C(100,50) ≈ 1.009 × 10²⁹', (50, W[50]), xytext=(58, 3e29), fontsize=7,
                arrowprops=dict(arrowstyle='->', color=GREY))
    ax.annotate('100 heads: exactly 1 microstate', (100, 1), xytext=(62, 10), fontsize=7,
                arrowprops=dict(arrowstyle='->', color=GREY))
    ax.set_xlabel('number of heads (macrostate)'); ax.set_ylabel('number of microstates Ω (log)')
    ax.set_ylim(0.3, 1e31)
    ax.set_title('100 coins: S = k ln Ω is largest for the macrostate about which we know least', fontsize=8)
    save('EST-1-coins')


@fig('EST-2-twolevel')
def est_twolevel():
    t = np.linspace(0.02, 5, 400)          # kT/epsilon
    b = 1 / t
    Z = 1 + np.exp(-b)
    p1 = np.exp(-b) / Z
    S = np.log(Z) + b * p1
    C = b ** 2 * np.exp(-b) / Z ** 2
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.0))
    axs[0].plot(t, S, color=BLUE, lw=2, label='S/(N k_B) = ln Z + βε p₁')
    axs[0].axhline(np.log(2), color=GREY, ls=':', lw=1); axs[0].text(3.2, np.log(2) + 0.02, 'ln 2', fontsize=7)
    axs[0].plot(t, p1, color=ORANGE, lw=1.5, ls='--', label='upper-level population p₁')
    axs[0].set_xlabel('k_B T / ε'); axs[0].set_ylim(0, 0.8); axs[0].legend(fontsize=7, frameon=False, loc='center right')
    axs[0].set_title('two-level system in the canonical ensemble', fontsize=8)
    axs[1].plot(t, C, color=RED, lw=2)
    axs[1].set_xlabel('k_B T / ε'); axs[1].set_ylabel('C/(N k_B)')
    axs[1].set_title('Schottky peak: T dS/dT', fontsize=8)
    f.tight_layout()
    save('EST-2-twolevel')


@fig('EST-3-sackur')
def est_sackur():
    k = 1.380649e-23; h = 6.62607015e-34; NA = 6.02214076e23; u = 1.66053906660e-27
    gases = [('He', 4.002602, 126.153), ('Ne', 20.1797, 146.328), ('Ar', 39.948, 154.846),
             ('Kr', 83.798, 164.085), ('Xe', 131.293, 169.685)]
    T, P = 298.15, 1e5
    M = np.logspace(0.4, 2.3, 100)
    St = k * NA * (np.log((k * T / P) * (2 * np.pi * M * u * k * T / h ** 2) ** 1.5) + 2.5)
    f, ax = plt.subplots(figsize=(6.2, 3.4))
    ax.semilogx(M, St, color=BLUE, lw=1.5, label='Sackur–Tetrode, 298.15 K, 1 bar')
    for name, Mi, Si in gases:
        ax.plot(Mi, Si, 'o', color=RED, ms=6)
        ax.annotate(name, (Mi, Si), xytext=(5, -10), textcoords='offset points', fontsize=8)
    ax.plot([], [], 'o', color=RED, label='tabulated standard entropy (CODATA)')
    ax.set_xlabel('molar mass (g/mol)'); ax.set_ylabel('S° (J/(mol·K))')
    ax.legend(fontsize=7, frameon=False, loc='lower right')
    ax.set_title('noble gases: S rises by (3/2) R ln M — absolute entropy from counting states', fontsize=8)
    save('EST-3-sackur')


@fig('EST-4-gibbs')
def est_gibbs():
    p = np.linspace(1e-4, 1 - 1e-4, 400)
    H = -(p * np.log(p) + (1 - p) * np.log(1 - p))
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.0))
    axs[0].plot(p, H, color=BLUE, lw=2)
    axs[0].axhline(np.log(2), color=GREY, ls=':', lw=1); axs[0].text(0.02, np.log(2) + 0.02, 'ln 2 = Boltzmann value for Ω = 2', fontsize=7)
    axs[0].set_xlabel('probability p of state 1'); axs[0].set_ylabel('S/k_B = −Σ p ln p')
    axs[0].set_title('Gibbs entropy of two states', fontsize=8); axs[0].set_ylim(0, 0.8)
    n = np.arange(1, 41)
    axs[1].plot(n, np.log(n), 'o-', color=RED, ms=3, label='uniform: ln Ω')
    rng = np.random.default_rng(3)
    nonu = [-(q * np.log(q)).sum() for q in [rng.dirichlet(np.ones(int(m))) for m in n]]
    axs[1].plot(n, nonu, 's', color=GREY, ms=3, label='random (non-uniform) distributions')
    axs[1].set_xlabel('number of accessible states Ω'); axs[1].set_ylabel('S/k_B')
    axs[1].legend(fontsize=7, frameon=False); axs[1].set_title('uniform distribution maximizes S', fontsize=8)
    f.tight_layout()
    save('EST-4-gibbs')


@fig('EAT-1-ehrenfest')
def eat_ehrenfest():
    rng = np.random.default_rng(11)
    f, ax = plt.subplots(figsize=(6.4, 3.4))
    for N, col in [(10, ORANGE), (100, BLUE), (1000, INK)]:
        steps = 6 * N
        left = N; tr = [left / N]
        for _ in range(steps):
            if rng.random() < left / N:
                left -= 1
            else:
                left += 1
            tr.append(left / N)
        ax.plot(np.arange(steps + 1) / N, tr, color=col, lw=1.1, label=f'N = {N}')
    tt = np.linspace(0, 6, 200)
    ax.plot(tt, 0.5 + 0.5 * np.exp(-2 * tt), color=RED, ls='--', lw=1.2, label='mean: ½ + ½e^{−2t/N}')
    ax.set_xlabel('time (moves per particle)'); ax.set_ylabel('fraction in the left half')
    ax.legend(fontsize=7, frameon=False); ax.set_ylim(0, 1.05)
    ax.set_title('Ehrenfest urn: every move is reversible, yet large systems relax and stay relaxed', fontsize=8)
    save('EAT-1-ehrenfest')


@fig('EAT-2-kac')
def eat_kac():
    rng = np.random.default_rng(5)
    n, m = 500, 51
    markers = np.zeros(n, bool); markers[rng.choice(n, m, replace=False)] = True
    c = np.ones(n, bool)
    T = 2 * n + 60
    frac = []
    for t in range(T + 1):
        frac.append(c.mean())
        c = np.roll(c ^ markers, 1)
    tt = np.arange(T + 1)
    mu = m / n
    f, ax = plt.subplots(figsize=(6.4, 3.2))
    ax.plot(tt, frac, color=BLUE, lw=1, label='Kac ring, 500 sites, 51 markers')
    ax.plot(tt[:n], 0.5 + 0.5 * (1 - 2 * mu) ** tt[:n], color=RED, ls='--', lw=1.2, label='Boltzmann-style prediction ½ + ½(1−2μ)^t')
    ax.axvline(n, color=GREY, ls=':', lw=1); ax.axvline(2 * n, color=GREY, ls=':', lw=1)
    ax.text(n + 8, 0.08, 't = N: every colour\nflipped (51 markers, odd)', fontsize=6.5)
    ax.text(2 * n - 200, 0.92, 't = 2N: exact\nrecurrence →', fontsize=6.5)
    ax.set_xlabel('time step'); ax.set_ylabel('fraction of white balls')
    ax.legend(fontsize=6.5, frameon=False, loc='upper center', ncol=1); ax.set_ylim(-0.05, 1.35)
    ax.set_title('reversible, deterministic dynamics: relaxation, then recurrence', fontsize=8)
    save('EAT-2-kac')


@fig('EAT-3-baker')
def eat_baker():
    rng = np.random.default_rng(2)
    pts = rng.uniform(0, 0.25, (20000, 2)) + np.array([0.05, 0.05])
    def baker(p):
        x, y = p[:, 0], p[:, 1]
        left = x < 0.5
        xn = np.where(left, 2 * x, 2 * x - 1)
        yn = np.where(left, y / 2, y / 2 + 0.5)
        return np.c_[xn, yn]
    def cg_entropy(p, g=16):
        H, _, _ = np.histogram2d(p[:, 0], p[:, 1], bins=g, range=[[0, 1], [0, 1]])
        q = H.ravel() / H.sum(); q = q[q > 0]
        return -(q * np.log(q)).sum()
    f = plt.figure(figsize=(6.4, 5.0))
    gs = f.add_gridspec(2, 4, height_ratios=[1, 1.4])
    snaps = {0: None, 2: None, 4: None, 6: None}
    P = pts.copy(); S = []
    for t in range(13):
        if t in snaps: snaps[t] = P.copy()
        S.append(cg_entropy(P)); P = baker(P)
    for i, t in enumerate(snaps):
        ax = f.add_subplot(gs[0, i]); ax.scatter(snaps[t][:, 0], snaps[t][:, 1], s=0.05, color=BLUE)
        ax.set_xlim(0, 1); ax.set_ylim(0, 1); ax.set_xticks([]); ax.set_yticks([]); ax.set_aspect('equal')
        for sp in ax.spines.values(): sp.set_visible(True)
        ax.set_title(f'n = {t}', fontsize=8)
    ax = f.add_subplot(gs[1, :])
    ax.plot(range(13), S, 'o-', color=RED, ms=3, label='coarse-grained entropy (16×16 cells)')
    ax.axhline(np.log(256), color=GREY, ls=':', lw=1); ax.text(0.2, np.log(256) + 0.08, 'ln 256 (uniform over all cells)', fontsize=7)
    ax.axhline(np.log(16), color=INK, ls='--', lw=1); ax.text(6, np.log(16) + 0.08, 'fine-grained: ln 16, constant (area preserved)', fontsize=7)
    ax.set_xlabel("iteration of the baker's map"); ax.set_ylabel('entropy (nats)')
    ax.legend(fontsize=7, frameon=False, loc='center right'); ax.set_ylim(2.5, 6)
    f.suptitle("the baker's map is reversible and area-preserving, but coarse-grained entropy rises", fontsize=8)
    f.tight_layout()
    save('EAT-3-baker')


@fig('EAT-4-waiting')
def eat_waiting():
    N = np.arange(1, 201)
    tau = 1e-10
    tw = tau * 2.0 ** N
    f, ax = plt.subplots(figsize=(6.2, 3.2))
    ax.semilogy(N, tw, color=BLUE, lw=2, label='mean waiting time ≈ τ·2^N (τ = 0.1 ns)')
    for v, lab in [(1, '1 s'), (3.156e7, '1 year'), (4.35e17, 'age of the universe')]:
        ax.axhline(v, color=GREY, ls=':', lw=1); ax.text(2, v * 2, lab, fontsize=7)
    ax.set_xlabel('number of molecules N'); ax.set_ylabel('time until all are on one side (s)')
    ax.legend(fontsize=7, frameon=False, loc='lower right')
    ax.set_title('spontaneous "un-mixing": common for N = 10, never seen for N ≳ 100', fontsize=8)
    save('EAT-4-waiting')


@fig('EMX-1-ideal')
def emx_ideal():
    x = np.linspace(1e-4, 1 - 1e-4, 400)
    S = -(x * np.log(x) + (1 - x) * np.log(1 - x))
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.0))
    axs[0].plot(x, S, color=BLUE, lw=2)
    axs[0].axhline(np.log(2), color=GREY, ls=':', lw=1); axs[0].text(0.03, np.log(2) + 0.02, 'ln 2 ≈ 0.693 at x = ½', fontsize=7)
    axs[0].set_xlabel('mole fraction x₂'); axs[0].set_ylabel('ΔS_mix / (nR)')
    axs[0].set_title('ideal binary mixture', fontsize=8); axs[0].set_ylim(0, 0.8)
    for T, col in [(200, BLUE), (300, GREEN), (400, RED)]:
        axs[1].plot(x, -T * 8.314 * S / 1000, color=col, lw=1.8, label=f'T = {T} K')
    axs[1].set_xlabel('mole fraction x₂'); axs[1].set_ylabel('ΔG_mix = −TΔS_mix (kJ/mol)')
    axs[1].legend(fontsize=7, frameon=False, loc='lower center'); axs[1].set_title('always negative: spontaneous', fontsize=8)
    f.tight_layout()
    save('EMX-1-ideal')


@fig('EMX-2-regular')
def emx_regular():
    x = np.linspace(1e-4, 1 - 1e-4, 400)
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.2))
    for chi, col in [(1.0, BLUE), (2.0, GREEN), (2.5, ORANGE), (3.0, RED)]:
        g = x * np.log(x) + (1 - x) * np.log(1 - x) + chi * x * (1 - x)
        axs[0].plot(x, g, color=col, lw=1.8, label=f'χ = W/RT = {chi}')
    axs[0].set_xlabel('mole fraction x'); axs[0].set_ylabel('ΔG_mix / (nRT)')
    axs[0].legend(fontsize=6.5, frameon=False, loc='lower center'); axs[0].set_title('regular solution: double well for χ > 2', fontsize=8)
    xs = np.linspace(0.001, 0.499, 300)
    chib = np.log((1 - xs) / xs) / (1 - 2 * xs)
    chis = 1 / (2 * xs * (1 - xs))
    axs[1].plot(np.r_[xs, 1 - xs[::-1]], 2 / np.r_[chib, chib[::-1]], color=BLUE, lw=2, label='binodal (coexistence)')
    axs[1].plot(np.r_[xs, 1 - xs[::-1]], 2 / np.r_[chis, chis[::-1]], color=RED, lw=1.5, ls='--', label='spinodal: 2χ x(1−x) = 1')
    axs[1].plot(0.5, 1, 'o', color=INK); axs[1].text(0.52, 1.02, 'UCST: χ = 2, T_c = W/2R', fontsize=7)
    axs[1].text(0.5, 0.35, 'two phases', ha='center', fontsize=8); axs[1].text(0.12, 1.1, 'one phase', ha='center', fontsize=8)
    axs[1].set_xlabel('mole fraction x'); axs[1].set_ylabel('T / T_c'); axs[1].set_ylim(0, 1.2)
    axs[1].legend(fontsize=6.5, frameon=False, loc='lower center'); axs[1].set_title('miscibility gap', fontsize=8)
    f.tight_layout()
    save('EMX-2-regular')


@fig('EMX-3-stirling')
def emx_stirling():
    from math import lgamma
    N = np.arange(2, 2001, 2)
    exact = np.array([lgamma(n + 1) - 2 * lgamma(n / 2 + 1) for n in N])
    stir = N * np.log(2)
    f, ax = plt.subplots(figsize=(6.0, 3.0))
    ax.semilogx(N, (stir - exact) / exact * 100, color=BLUE, lw=2)
    ax.set_xlabel('number of molecules N (x = ½)'); ax.set_ylabel('error of N ln 2 vs ln C(N, N/2) (%)')
    ax.set_title('Stirling\'s approximation: the error falls like (ln N)/N', fontsize=8)
    for n in [10, 100, 1000]:
        i = np.argmin(abs(N - n)); ax.plot(N[i], (stir[i] - exact[i]) / exact[i] * 100, 'o', color=RED)
        ax.annotate(f'N = {n}: {(stir[i] - exact[i]) / exact[i] * 100:.1f}%', (N[i], (stir[i] - exact[i]) / exact[i] * 100),
                    xytext=(6, 4), textcoords='offset points', fontsize=7)
    save('EMX-3-stirling')


@fig('EMX-4-flory')
def emx_flory():
    phi = np.linspace(1e-4, 1 - 1e-4, 400)
    f, ax = plt.subplots(figsize=(6.0, 3.2))
    for Nn, col in [(1, BLUE), (10, GREEN), (100, ORANGE), (1000, RED)]:
        S = -(phi / Nn * np.log(phi) + (1 - phi) * np.log(1 - phi))
        ax.plot(phi, S, color=col, lw=1.8, label=f'chain length N = {Nn}')
    ax.set_xlabel('polymer volume fraction φ'); ax.set_ylabel('ΔS_mix / (k_B · lattice site)')
    ax.legend(fontsize=7, frameon=False); ax.set_title('Flory–Huggins: long chains have little entropy of mixing', fontsize=8)
    save('EMX-4-flory')


@fig('EIW-1-ghg')
def eiw_ghg():
    src = [('coal (PC)', 820), ('gas, combined cycle', 490), ('biomass (dedicated)', 230), ('solar PV, utility', 48),
           ('solar PV, rooftop', 41), ('geothermal', 38), ('concentrated solar', 27), ('hydropower', 24),
           ('nuclear', 12), ('wind, offshore', 12), ('wind, onshore', 11)]
    f, ax = plt.subplots(figsize=(6.2, 3.6))
    y = np.arange(len(src))
    cols = [GREY if 'wind' not in n else BLUE for n, _ in src]
    ax.barh(y, [v for _, v in src], color=cols)
    for yi, (n, v) in zip(y, src):
        ax.text(v * 1.08, yi, f'{v}', va='center', fontsize=7)
    ax.set_xscale('log'); ax.set_yticks(y); ax.set_yticklabels([n for n, _ in src], fontsize=7)
    ax.invert_yaxis(); ax.set_xlim(5, 2000)
    ax.set_xlabel('life-cycle emissions, median (g CO₂-eq per kWh)')
    ax.set_title('IPCC AR5 (2014), Annex III: wind is among the lowest-carbon sources', fontsize=8)
    save('EIW-1-ghg')


@fig('EIW-2-density')
def eiw_density():
    src = [('natural gas', 482.1), ('nuclear', 240.8), ('coal', 135.1), ('solar PV', 6.63), ('wind', 1.84),
           ('hydropower', 0.14), ('biomass', 0.08)]
    f, ax = plt.subplots(figsize=(6.2, 3.2))
    y = np.arange(len(src))
    ax.barh(y, [v for _, v in src], color=[BLUE if n == 'wind' else GREY for n, _ in src])
    for yi, (n, v) in zip(y, src):
        ax.text(v * 1.15, yi, f'{v:g}', va='center', fontsize=7)
    ax.set_xscale('log'); ax.set_yticks(y); ax.set_yticklabels([n for n, _ in src], fontsize=8)
    ax.invert_yaxis(); ax.set_xlim(0.03, 3000)
    ax.set_xlabel('life-cycle surface power density, median (W per m² of land)')
    ax.set_title('van Zalk & Behrens (2018): wind needs 70–260× more land than thermal plants', fontsize=8)
    save('EIW-2-density')


@fig('EIW-3-noise')
def eiw_noise():
    r = np.linspace(100, 3000, 300)
    LW = 105.0
    Lp = LW - 20 * np.log10(r) - 8
    Lpa = Lp - 0.002 * r
    f, ax = plt.subplots(figsize=(6.2, 3.4))
    ax.plot(r, Lp, color=BLUE, lw=2, label='hemispherical spreading only')
    ax.plot(r, Lpa, color=RED, lw=2, ls='--', label='with air absorption ≈ 2 dB/km')
    for v, lab in [(45, 'WHO 2018 guideline for wind turbines: 45 dB Lden'), (40, 'refrigerator ≈ 40 dB'), (30, 'quiet bedroom ≈ 30 dB')]:
        ax.axhline(v, color=GREY, ls=':', lw=1); ax.text(1250, v + 0.6, lab, fontsize=7)
    ax.plot(300, LW - 20 * np.log10(300) - 8, 'o', color=INK)
    ax.annotate('≈ 45–47 dB at 300 m', (300, LW - 20 * np.log10(300) - 8), xytext=(10, 6), textcoords='offset points', fontsize=7)
    ax.set_xlabel('distance from turbine (m)'); ax.set_ylabel('sound pressure level (dB(A))')
    ax.set_ylim(20, 60); ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title('one turbine, sound power 105 dB(A): L = L_W − 20 log₁₀ r − 8', fontsize=8)
    save('EIW-3-noise')


@fig('EIW-4-birds')
def eiw_birds():
    f, axs = plt.subplots(1, 2, figsize=(7.4, 3.2))
    src = [('wind', 0.269), ('nuclear', 0.416), ('fossil fuels', 5.18)]
    axs[0].bar([n for n, _ in src], [v for _, v in src], color=[BLUE, GREY, INK])
    for i, (_, v) in enumerate(src):
        axs[0].text(i, v + 0.1, f'{v}', ha='center', fontsize=8)
    axs[0].set_ylabel('bird deaths per GWh'); axs[0].set_title('Sovacool (2013)', fontsize=8)
    causes = [('cats', 2.4e9), ('buildings', 6.0e8), ('vehicles', 2.14e8), ('power lines', 3.0e7),
              ('communication towers', 6.6e6), ('wind turbines', 2.34e5)]
    y = np.arange(len(causes))
    axs[1].barh(y, [v for _, v in causes], color=[BLUE if n == 'wind turbines' else GREY for n, _ in causes])
    axs[1].set_xscale('log'); axs[1].set_yticks(y); axs[1].set_yticklabels([n for n, _ in causes], fontsize=7)
    axs[1].invert_yaxis(); axs[1].set_xlim(1e5, 5e9); axs[1].set_xlabel('birds killed per year, USA (median estimates)')
    axs[1].set_title('Loss, Will & Marra (2013–2015)', fontsize=8)
    f.tight_layout()
    save('EIW-4-birds')


@fig('EIW-5-wake')
def eiw_wake():
    CT = 0.8
    a0 = 1 - np.sqrt(1 - CT)
    x = np.linspace(2, 40, 300)
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.0))
    for k, col, lab in [(0.075, ORANGE, 'onshore, k = 0.075'), (0.04, BLUE, 'offshore, k = 0.04')]:
        d = a0 / (1 + 2 * k * x) ** 2
        axs[0].plot(x, d * 100, color=col, lw=2, label=lab)
        axs[1].plot(x, (1 - d) ** 3 * 100, color=col, lw=2, label=lab)
    for ax in axs:
        ax.axvline(7, color=GREY, ls=':', lw=1)
        ax.set_xlabel('downstream distance (rotor diameters)')
        ax.legend(fontsize=7, frameon=False)
    axs[0].set_ylabel('wind-speed deficit (%)'); axs[0].set_title('Jensen (Park) wake model, C_T = 0.8', fontsize=8)
    axs[1].set_ylabel('power of a turbine in the wake (%)'); axs[1].set_title('power ∝ u³', fontsize=8)
    f.tight_layout()
    save('EIW-5-wake')


@fig('EFB-1-strobe')
def efb_strobe():
    g = 9.80665
    t = np.arange(0, 0.501, 0.05)
    d = 0.5 * g * t ** 2
    f, axs = plt.subplots(1, 2, figsize=(7.0, 3.6), gridspec_kw={'width_ratios': [1, 1.6]})
    axs[0].scatter(np.zeros_like(t), -d * 100, s=60, color=BLUE)
    for ti, di in zip(t[1:], d[1:]):
        axs[0].text(0.15, -di * 100, f'{ti:.2f} s', va='center', fontsize=7)
    axs[0].set_xlim(-0.5, 1); axs[0].set_xticks([]); axs[0].set_ylabel('drop (cm)')
    axs[0].set_title('flash every 0.05 s', fontsize=8)
    n = np.arange(1, 11)
    axs[1].bar(n, (2 * n - 1), color=ORANGE)
    axs[1].set_xlabel('interval number n'); axs[1].set_ylabel('distance in interval (units of 12.3 mm)')
    axs[1].set_title("Galileo's odd-number rule: 1, 3, 5, 7, … (sum = n²)", fontsize=8)
    f.tight_layout()
    save('EFB-1-strobe')


@fig('EFB-2-drag')
def efb_drag():
    g = 9.80665
    t = np.linspace(0, 20, 400)
    f, ax = plt.subplots(figsize=(6.4, 3.6))
    ax.plot(t, g * t, color=GREY, ls='--', lw=1.5, label='vacuum: v = gt')
    for vt, col, lab in [(54, BLUE, 'belly-to-earth, v_t ≈ 54 m/s'), (90, RED, 'head-down, v_t ≈ 90 m/s')]:
        ax.plot(t, vt * np.tanh(g * t / vt), color=col, lw=2, label=lab)
    vt = 54
    for frac in [0.5, 0.9, 0.99]:
        tf = vt * np.arctanh(frac) / g
        ax.plot(tf, frac * vt, 'o', color=INK, ms=4)
        ax.annotate(f'{int(frac * 100)} % at {tf:.1f} s', (tf, frac * vt), xytext=(5, -12), textcoords='offset points', fontsize=7)
    ax.set_xlabel('time (s)'); ax.set_ylabel('speed (m/s)'); ax.set_ylim(0, 110)
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('quadratic drag: v(t) = v_t tanh(gt/v_t)', fontsize=8)
    save('EFB-2-drag')


@fig('EFB-3-nonuniform')
def efb_nonuniform():
    GM, R = 3.986004418e14, 6.371e6
    d = np.logspace(2, 8.5, 400)
    v_const = np.sqrt(2 * GM / R ** 2 * d)
    v_exact = np.sqrt(2 * GM * (1 / R - 1 / (R + d)))
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.2))
    axs[0].loglog(d / 1000, v_const / 1000, color=GREY, ls='--', lw=1.5, label='constant g: √(2gd)')
    axs[0].loglog(d / 1000, v_exact / 1000, color=BLUE, lw=2, label='inverse-square: √(2GM(1/R − 1/(R+d)))')
    axs[0].axhline(np.sqrt(2 * GM / R) / 1000, color=RED, ls=':', lw=1); axs[0].text(0.2, 12.5, 'escape speed 11.2 km/s', fontsize=7, color=RED)
    axs[0].set_xlabel('height of fall d (km)'); axs[0].set_ylabel('impact speed (km/s)')
    axs[0].legend(fontsize=6.5, frameon=False, loc='upper left')
    axs[1].semilogx(d / 1000, (v_const / v_exact - 1) * 100, color=BLUE, lw=2)
    for hh, lab in [(10e3, '10 km: 0.08 %'), (35786e3, 'geostationary altitude')]:
        y = (np.sqrt(2 * GM / R ** 2 * hh) / np.sqrt(2 * GM * (1 / R - 1 / (R + hh))) - 1) * 100
        axs[1].plot(hh / 1000, y, 'o', color=RED); axs[1].annotate(f'{lab}\n+{y:.2f} %' if y < 1 else f'{lab}\n+{y:.0f} %', (hh / 1000, y),
                                                                     xytext=(-80, 10) if y > 1 else (5, 25), textcoords='offset points', fontsize=7)
    axs[1].set_xlabel('height of fall d (km)'); axs[1].set_ylabel('overestimate by constant g (%)')
    f.tight_layout()
    save('EFB-3-nonuniform')


@fig('EFB-4-radial')
def efb_radial():
    mu = 3.986004418e14 + 4.9048695e12
    r = 3.844e8
    u = np.linspace(0, 1, 400)            # x/r
    t = (np.pi / 2 - np.arcsin(np.sqrt(u)) + np.sqrt(u * (1 - u))) / np.sqrt(2 * mu) * r ** 1.5
    f, ax = plt.subplots(figsize=(6.2, 3.4))
    ax.plot(t / 86400, u * r / 1e3, color=BLUE, lw=2, label='exact radial fall (inverse-square)')
    g0 = mu / r ** 2
    tt = np.linspace(0, np.sqrt(2 * r / g0), 200)
    ax.plot(tt / 86400, (r - 0.5 * g0 * tt ** 2) / 1e3, color=GREY, ls='--', lw=1.5, label='constant g (value at start)')
    tc = np.pi / 2 * np.sqrt(r ** 3 / (2 * mu))
    ax.axvline(tc / 86400, color=RED, ls=':', lw=1); ax.text(tc / 86400 - 0.1, 3e5, f'collision after\n{tc / 86400:.2f} days', fontsize=7, ha='right')
    ax.set_xlabel('time (days)'); ax.set_ylabel('distance between centres (km)')
    ax.legend(fontsize=7, frameon=False, loc='lower left')
    ax.set_title('if the Moon stopped in its orbit: t = (π/2)√(r³/2μ)', fontsize=8)
    save('EFB-4-radial')


@fig('EQT-1-gibbs')
def eqt_gibbs():
    R, T = 8.314462618, 298.15
    dG0 = 2 * 51.31e3 - 97.89e3
    xi = np.linspace(1e-4, 1 - 1e-4, 500)
    ntot = 1 + xi
    xA = (1 - xi) / ntot; xB = 2 * xi / ntot
    Gstd = (2 * xi * 51.31e3 + (1 - xi) * 97.89e3) / 1000
    Gmix = R * T * ((1 - xi) * np.log(xA) + 2 * xi * np.log(xB)) / 1000
    G = Gstd + Gmix
    K = np.exp(-dG0 / (R * T)); xe = np.sqrt(K / (4 + K))
    f, ax = plt.subplots(figsize=(6.4, 3.6))
    ax.plot(xi, Gstd, color=GREY, ls='--', lw=1.5, label='pure components: Σ nᵢ G°ᵢ')
    ax.plot(xi, Gmix + 97.89, color=ORANGE, ls=':', lw=1.5, label='mixing term (shifted): RT Σ nᵢ ln xᵢ')
    ax.plot(xi, G, color=BLUE, lw=2, label='total Gibbs energy G(ξ)')
    ax.axvline(xe, color=RED, lw=1); ax.text(xe + 0.02, 94.4, f'equilibrium ξ = {xe:.3f}\nK = {K:.3f}', fontsize=7, color=RED)
    ax.set_xlabel('extent of reaction ξ (mol), N₂O₄ ⇌ 2 NO₂, from 1 mol N₂O₄')
    ax.set_ylabel('G (kJ, relative to elements)')
    ax.set_ylim(94, 104); ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title('298.15 K, 1 bar: equilibrium is the minimum of G, not of G°', fontsize=8)
    save('EQT-1-gibbs')


@fig('EQT-2-piston')
def eqt_piston():
    R, T = 8.314, 300.0
    n1, n2, V = 1.0, 3.0, 0.1
    V1 = np.linspace(0.002, 0.098, 400)
    F = -n1 * R * T * np.log(V1) - n2 * R * T * np.log(V - V1)
    F = (F - F.min()) / 1000
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.0))
    axs[0].plot(V1 * 1000, F, color=BLUE, lw=2)
    v1e = n1 * V / (n1 + n2)
    axs[0].axvline(v1e * 1000, color=RED, lw=1); axs[0].text(v1e * 1000 + 2, 3, f'minimum at V₁ = {v1e * 1000:.0f} L\n(p₁ = p₂)', fontsize=7, color=RED)
    axs[0].set_xlabel('volume of left gas V₁ (L)'); axs[0].set_ylabel('F − F_min (kJ)')
    axs[0].set_title('free piston, 1 mol | 3 mol, T = 300 K: minimum of F', fontsize=8); axs[0].set_ylim(0, 8)
    p1 = n1 * R * T / V1 / 1e5; p2 = n2 * R * T / (V - V1) / 1e5
    axs[1].plot(V1 * 1000, p1, color=ORANGE, lw=2, label='p₁ = n₁RT/V₁')
    axs[1].plot(V1 * 1000, p2, color=GREEN, lw=2, label='p₂ = n₂RT/(V − V₁)')
    axs[1].axvline(v1e * 1000, color=RED, lw=1)
    axs[1].set_ylim(0, 6); axs[1].set_xlabel('V₁ (L)'); axs[1].set_ylabel('pressure (bar)')
    axs[1].legend(fontsize=7, frameon=False); axs[1].set_title('dF/dV₁ = p₂ − p₁', fontsize=8)
    f.tight_layout()
    save('EQT-2-piston')


@fig('EQT-3-fluct')
def eqt_fluct():
    N = np.logspace(0, 24, 200)
    rel = np.sqrt(2 / (3 * N))
    f, ax = plt.subplots(figsize=(6.0, 3.2))
    ax.loglog(N, rel, color=BLUE, lw=2, label='ideal monatomic gas: ΔE/⟨E⟩ = √(2/3N)')
    for n, lab in [(100, '100 atoms: 8 %'), (6.022e23, '1 mol: 10⁻¹²')]:
        ax.plot(n, np.sqrt(2 / (3 * n)), 'o', color=RED)
        ax.annotate(lab, (n, np.sqrt(2 / (3 * n))), xytext=(6, 6), textcoords='offset points', fontsize=7)
    ax.set_xlabel('number of particles N'); ax.set_ylabel('relative energy fluctuation (canonical)')
    ax.legend(fontsize=7, frameon=False)
    ax.set_title('why a large system in equilibrium has sharply defined state variables', fontsize=8)
    save('EQT-3-fluct')


@fig('EQP-1-charges')
def eqp_charges():
    x = np.linspace(-3, 3, 400); y = np.linspace(-2.2, 2.2, 300)
    X, Y = np.meshgrid(x, y)
    f, axs = plt.subplots(1, 2, figsize=(7.4, 3.0))
    for ax, (q2, title) in zip(axs, [(-1, 'dipole: +q and −q'), (1, 'two equal charges +q, +q')]):
        r1 = np.hypot(X + 1, Y); r2 = np.hypot(X - 1, Y)
        V = 1 / r1 + q2 / r2
        Ex = (X + 1) / r1 ** 3 + q2 * (X - 1) / r2 ** 3
        Ey = Y / r1 ** 3 + q2 * Y / r2 ** 3
        levels = np.array([-3, -2, -1.4, -1, -0.7, -0.45, -0.25, -0.1, 0, 0.1, 0.25, 0.45, 0.7, 1, 1.4, 2, 3]) if q2 < 0 else \
            np.array([0.6, 0.8, 0.95, 1.0, 1.1, 1.3, 1.6, 2, 2.6, 3.5])
        ax.contour(X, Y, np.clip(V, -5, 5), levels=levels, colors=BLUE, linewidths=0.9)
        ax.streamplot(x, y, Ex, Ey, color=GREY, density=0.8, linewidth=0.6, arrowsize=0.6)
        ax.plot([-1], [0], 'o', color=RED, ms=7); ax.plot([1], [0], 'o', color=RED if q2 > 0 else BLUE, ms=7)
        ax.set_aspect('equal'); ax.set_xticks([]); ax.set_yticks([]); ax.set_title(title, fontsize=8)
    f.suptitle('equipotentials (blue) cross field lines (grey) at right angles', fontsize=8)
    f.tight_layout()
    save('EQP-1-charges')


@fig('EQP-2-point')
def eqp_point():
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.2))
    th = np.linspace(0, 2 * np.pi, 200)
    for n in range(1, 7):
        r = 1 / (1 - 0.15 * (n - 1)) * 0.5 if n < 7 else 3
    Vs = [4, 3, 2, 1.5, 1.2, 1.0]
    for V in [8, 4, 2.67, 2, 1.6, 1.33]:
        r = 1 / V * 2
        axs[0].plot(r * np.cos(th), r * np.sin(th), color=BLUE, lw=1)
    axs[0].plot(0, 0, 'o', color=RED); axs[0].set_aspect('equal'); axs[0].set_xticks([]); axs[0].set_yticks([])
    axs[0].set_title('equal steps in V: spacing grows as r²', fontsize=8)
    r = np.linspace(0.2, 3, 300)
    axs[1].plot(r, 1 / r, color=BLUE, lw=2)
    for V in [4, 2, 4 / 3, 1]:
        axs[1].axhline(V, color=GREY, ls=':', lw=0.8); axs[1].plot(1 / V, V, 'o', color=RED, ms=4)
    axs[1].set_xlabel('r (units of kq/V₀)'); axs[1].set_ylabel('V / V₀'); axs[1].set_ylim(0, 5)
    axs[1].set_title('V = kq/r', fontsize=8)
    f.tight_layout()
    save('EQP-2-point')


@fig('EQP-3-geoid')
def eqp_geoid():
    GM, a, w, J2 = 3.986004418e14, 6.378137e6, 7.292115e-5, 1.08263e-3
    th = np.linspace(0, 2 * np.pi, 721)
    def Phi(r, colat):
        P2 = 0.5 * (3 * np.cos(colat) ** 2 - 1)
        return -GM / r * (1 - J2 * (a / r) ** 2 * P2) - 0.5 * w ** 2 * r ** 2 * np.sin(colat) ** 2
    U0 = Phi(a, np.pi / 2)
    rs = []
    for c in th:
        lo, hi = 6.3e6, 6.4e6
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            if Phi(mid, c) < U0: lo = mid
            else: hi = mid
        rs.append(0.5 * (lo + hi))
    rs = np.array(rs)
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.4))
    exag = 40
    rr = a + (rs - a) * exag
    axs[0].plot(rr * np.sin(th) / 1e6, rr * np.cos(th) / 1e6, color=BLUE, lw=2, label='equipotential (deviation ×40)')
    axs[0].plot(a * np.sin(th) / 1e6, a * np.cos(th) / 1e6, color=GREY, ls=':', lw=1, label='sphere')
    axs[0].set_aspect('equal'); axs[0].legend(fontsize=6.5, frameon=False, loc='lower center')
    axs[0].set_title('rotating Earth: the level surface is oblate', fontsize=8)
    lat = 90 - np.degrees(th[:181])
    axs[1].plot(lat, (rs[:181] - a) / 1000, color=BLUE, lw=2)
    axs[1].set_xlabel('latitude (°)'); axs[1].set_ylabel('radius − 6378.137 km (km)')
    fl = (a - rs[0]) / a
    axs[1].set_title(f'polar radius 21.4 km shorter: flattening ≈ 1/{1 / fl:.0f}', fontsize=8)
    f.tight_layout()
    save('EQP-3-geoid')


@fig('EQP-4-conductor')
def eqp_conductor():
    x = np.linspace(-3, 3, 500); y = np.linspace(-2.2, 2.2, 360)
    X, Y = np.meshgrid(x, y)
    R = 1.0
    r = np.hypot(X, Y)
    V = -X * (1 - R ** 3 / np.maximum(r, 1e-6) ** 3)
    V[r < R] = 0
    Ex = 1 + R ** 3 * (2 * X ** 2 - Y ** 2) / np.maximum(r, 1e-6) ** 5
    Ey = R ** 3 * 3 * X * Y / np.maximum(r, 1e-6) ** 5
    Ex[r < R] = np.nan; Ey[r < R] = np.nan
    f, ax = plt.subplots(figsize=(6.0, 3.6))
    ax.contour(X, Y, V, levels=np.linspace(-2.6, 2.6, 15), colors=BLUE, linewidths=0.9)
    ax.streamplot(x, y, Ex, Ey, color=GREY, density=1.0, linewidth=0.6, arrowsize=0.6)
    ax.add_patch(plt.Circle((0, 0), R, color=ORANGE, alpha=0.6))
    ax.text(0, 0, 'V = 0\nE = 0', ha='center', va='center', fontsize=8)
    ax.set_aspect('equal'); ax.set_xticks([]); ax.set_yticks([])
    ax.set_title('conducting sphere in a uniform field: surface = equipotential', fontsize=8)
    save('EQP-4-conductor')


@fig('FML-1-fd')
def fml_fd():
    kB = 8.617333e-5
    e = np.linspace(-0.3, 0.3, 600)
    f, axs = plt.subplots(1, 2, figsize=(7.2, 3.0))
    for T, col in [(10, INK), (77, BLUE), (300, GREEN), (1000, RED)]:
        x = e / (kB * T)
        fd = 1 / (np.exp(np.clip(x, -700, 700)) + 1)
        axs[0].plot(e, fd, color=col, lw=1.8, label=f'T = {T} K')
        axs[1].plot(e, fd * (1 - fd) / (kB * T), color=col, lw=1.8)
    axs[0].axhline(0.5, color=GREY, ls=':', lw=1); axs[0].axvline(0, color=GREY, ls=':', lw=1)
    axs[0].set_xlabel('ε − μ (eV)'); axs[0].set_ylabel('occupation f(ε)'); axs[0].legend(fontsize=7, frameon=False)
    axs[0].set_title('Fermi–Dirac: f(μ) = ½ at every temperature', fontsize=8)
    axs[1].set_xlabel('ε − μ (eV)'); axs[1].set_ylabel('−∂f/∂ε (1/eV)'); axs[1].set_ylim(0, 12)
    axs[1].set_title('the "thermal window": width ≈ 3.5 k_BT', fontsize=8)
    f.tight_layout()
    save('FML-1-fd')


@fig('FML-2-bands')
def fml_bands():
    kT = 0.025852
    f, axs = plt.subplots(1, 2, figsize=(7.4, 3.4), gridspec_kw={'width_ratios': [1.4, 1]})
    ax = axs[0]
    cases = [('metal', None), ('insulator', 5.0), ('intrinsic Si', 1.12), ('n-type Si', 1.12), ('p-type Si', 1.12)]
    mus = {'metal': 0.0, 'insulator': 0.0, 'intrinsic Si': 0.0, 'n-type Si': 0.56 - 0.205, 'p-type Si': -0.56 + 0.18}
    for i, (name, Eg) in enumerate(cases):
        x0 = i * 1.2
        if Eg is None:
            ax.add_patch(plt.Rectangle((x0, -2.5), 0.9, 2.5, color=BLUE, alpha=0.6))
            ax.add_patch(plt.Rectangle((x0, 0), 0.9, 2.0, color=BLUE, alpha=0.15))
        else:
            sc = 0.5 if Eg > 2 else 1
            ax.add_patch(plt.Rectangle((x0, -2.5), 0.9, 2.5 - Eg / 2 * sc, color=BLUE, alpha=0.6))
            ax.add_patch(plt.Rectangle((x0, Eg / 2 * sc), 0.9, 2.0 - Eg / 2 * sc, color=BLUE, alpha=0.15))
        ax.plot([x0 - 0.05, x0 + 0.95], [mus[name], mus[name]], color=RED, lw=2)
        ax.text(x0 + 0.45, -2.85, name, ha='center', fontsize=7)
    ax.text(5.9, 0.0, 'μ', color=RED, fontsize=10, va='center')
    ax.set_xlim(-0.2, 6.2); ax.set_ylim(-3.1, 2.2); ax.axis('off')
    ax.set_title('where μ (red) sits: filled bands dark, empty bands light', fontsize=8)
    ND = np.logspace(13, 19, 200)
    Nc = 2.8e19
    axs[1].semilogx(ND, kT * np.log(Nc / ND), color=BLUE, lw=2)
    axs[1].plot(1e16, kT * np.log(Nc / 1e16), 'o', color=RED)
    axs[1].annotate('N_D = 10¹⁶ cm⁻³:\n0.205 eV below E_C', (1e16, kT * np.log(Nc / 1e16)), xytext=(8, 8), textcoords='offset points', fontsize=7)
    axs[1].set_xlabel('donor density N_D (cm⁻³)'); axs[1].set_ylabel('E_C − μ (eV)')
    axs[1].set_title('n-type Si, 300 K: E_C − μ = k_BT ln(N_C/N_D)', fontsize=8)
    f.tight_layout()
    save('FML-2-bands')


@fig('FML-3-pn')
def fml_pn():
    q, eps, kT = 1.602e-19, 11.7 * 8.854e-12, 0.025852
    NA = ND = 1e22
    ni = 1e16
    Vbi = kT * np.log(NA * ND / ni ** 2)
    f, axs = plt.subplots(1, 2, figsize=(7.4, 3.2), sharey=True)
    for ax, Va, title in [(axs[0], 0.0, 'equilibrium: one flat Fermi level'), (axs[1], 0.4, 'forward bias 0.4 V: quasi-Fermi levels split')]:
        W = np.sqrt(2 * eps * (Vbi - Va) / q * (NA + ND) / (NA * ND))
        xp = W * ND / (NA + ND); xn = W * NA / (NA + ND)
        x = np.linspace(-3 * xp, 3 * xn, 600)
        psi = np.where(x < -xp, 0, np.where(x < 0, q * NA / (2 * eps) * (x + xp) ** 2,
              np.where(x < xn, (Vbi - Va) - q * ND / (2 * eps) * (xn - x) ** 2, Vbi - Va)))
        Ec = 1.12 / 2 + 0.56 - kT * np.log(1e22 / ni) * 0 - psi
        Ec = 0.56 - psi + (0.56 - kT * np.log(NA / ni))
        Ev = Ec - 1.12
        X = x * 1e6
        ax.plot(X, Ec, color=INK, lw=1.8); ax.plot(X, Ev, color=INK, lw=1.8)
        Efp = np.zeros_like(x); Efn = np.full_like(x, Va)
        ax.plot(X, Efp, color=RED, ls='--', lw=1.5, label='hole quasi-Fermi level' if Va else 'Fermi level μ')
        if Va:
            ax.plot(X, Efn, color=BLUE, ls='--', lw=1.5, label='electron quasi-Fermi level')
        ax.text(X[20], Ec[20] + 0.05, 'E_C', fontsize=7); ax.text(X[20], Ev[20] - 0.15, 'E_V', fontsize=7)
        ax.text(X[20], 1.05, 'p side', fontsize=7); ax.text(X[-120], 1.05, 'n side', fontsize=7)
        ax.set_xlabel('position (μm)'); ax.set_title(title, fontsize=8); ax.legend(fontsize=6.5, frameon=False, loc='lower left'); ax.set_ylim(-1.6, 1.25)
    axs[0].set_ylabel('electron energy (eV)')
    f.suptitle(f'abrupt Si p–n junction, N_A = N_D = 10¹⁶ cm⁻³: built-in potential {Vbi:.2f} V', fontsize=8)
    f.tight_layout()
    save('FML-3-pn')


@fig('FML-4-volta')
def fml_volta():
    f, ax = plt.subplots(figsize=(6.0, 3.2))
    phiAu, phiAl = 5.1, 4.28
    ax.add_patch(plt.Rectangle((0, -4), 2, 4, color='#d4af37', alpha=0.5)); ax.text(1, -2, 'gold', ha='center')
    ax.add_patch(plt.Rectangle((2, -4), 2, 4, color=GREY, alpha=0.5)); ax.text(3, -2, 'aluminium', ha='center')
    ax.plot([0, 4], [0, 0], color=RED, lw=2); ax.text(4.1, 0, 'common Fermi level μ', color=RED, fontsize=8, va='center')
    ax.plot([0, 2], [phiAu, phiAu], color=INK, lw=2); ax.plot([2, 4], [phiAl, phiAl], color=INK, lw=2)
    ax.plot([2, 2], [phiAl, phiAu], color=INK, lw=1, ls=':')
    ax.annotate('', xy=(0.5, phiAu), xytext=(0.5, 0), arrowprops=dict(arrowstyle='<->', color=BLUE))
    ax.text(0.6, phiAu / 2, 'W(Au) ≈ 5.1 eV', fontsize=8, color=BLUE)
    ax.annotate('', xy=(3.5, phiAl), xytext=(3.5, 0), arrowprops=dict(arrowstyle='<->', color=BLUE))
    ax.text(3.6, phiAl / 2, 'W(Al) ≈ 4.28 eV', fontsize=8, color=BLUE)
    ax.text(2.05, (phiAu + phiAl) / 2, 'Volta potential\n≈ 0.8 V', fontsize=7)
    ax.text(0.1, phiAu + 0.2, 'vacuum level just outside', fontsize=7)
    ax.set_xlim(-0.2, 6.2); ax.set_ylim(-4.2, 6.2); ax.axis('off')
    ax.set_title('two metals in contact: equal μ, unequal "vacuum levels"', fontsize=8)
    save('FML-4-volta')


@fig('FSF-1-harrison')
def fsf_harrison():
    f, axs = plt.subplots(1, 3, figsize=(7.6, 2.8))
    th = np.linspace(0, 2 * np.pi, 400)
    for ax, Z in zip(axs, [1, 2, 3]):
        kF = np.sqrt(Z / (2 * np.pi)) * 2 * np.pi
        for m in range(-2, 3):
            for n in range(-2, 3):
                ax.plot(kF * np.cos(th) + 2 * np.pi * m, kF * np.sin(th) + 2 * np.pi * n, color=GREY, lw=0.4, alpha=0.6)
        ax.plot(kF * np.cos(th), kF * np.sin(th), color=BLUE, lw=2)
        ax.add_patch(plt.Rectangle((-np.pi, -np.pi), 2 * np.pi, 2 * np.pi, fill=False, color=RED, lw=1.5))
        ax.add_patch(plt.Polygon([[2 * np.pi, 0], [0, 2 * np.pi], [-2 * np.pi, 0], [0, -2 * np.pi]], fill=False, color=ORANGE, lw=1, ls='--'))
        ax.set_xlim(-7, 7); ax.set_ylim(-7, 7); ax.set_aspect('equal'); ax.set_xticks([]); ax.set_yticks([])
        ax.set_title(f'valence {Z}: k_F = {kF / np.pi:.2f} π/a', fontsize=8)
    f.suptitle('free-electron Fermi circles in a square lattice: 1st zone (red), 2nd-zone boundary (orange dashed)', fontsize=8)
    f.tight_layout()
    save('FSF-1-harrison')


@fig('FSF-2-occupation')
def fsf_occupation():
    k = np.linspace(0, 1.6, 500)
    EF = 7.0; kB = 8.617333e-5
    f, ax = plt.subplots(figsize=(6.0, 3.0))
    for T, col in [(0, INK), (300, BLUE), (3000, ORANGE), (20000, RED)]:
        E = EF * k ** 2
        if T == 0:
            n = (E < EF).astype(float)
        else:
            n = 1 / (np.exp((E - EF) / (kB * T)) + 1)
        ax.plot(k, n, color=col, lw=1.8, label=f'T = {T} K')
    ax.axvline(1, color=GREY, ls=':', lw=1)
    ax.set_xlabel('|k| / k_F'); ax.set_ylabel('occupation ⟨n_k⟩'); ax.legend(fontsize=7, frameon=False)
    ax.set_title('free electrons with E_F = 7 eV (copper): the surface stays sharp until T ≳ 10⁴ K', fontsize=8)
    save('FSF-2-occupation')


@fig('FSF-3-dhva')
def fsf_dhva():
    Fb, Fn = 5.9e4, 2.2e3
    invB = np.linspace(1 / 10.0, 1 / 6.0, 400000)
    M = 0.25 * np.sin(2 * np.pi * Fn * invB) + np.sin(2 * np.pi * Fb * invB) * 0.6
    f, axs = plt.subplots(1, 2, figsize=(7.4, 3.0))
    w = invB < 0.1 + 0.0015
    axs[0].plot(invB[w], M[w], color=BLUE, lw=0.6)
    axs[0].set_xlabel('1/B (1/T), near B = 10 T'); axs[0].set_ylabel('magnetization (arb.)')
    axs[0].set_title('dHvA in copper, field along ⟨111⟩: neck + belly', fontsize=8)
    ff = np.fft.rfftfreq(len(invB), invB[1] - invB[0]); A = np.abs(np.fft.rfft(M * np.hanning(len(M))))
    axs[1].plot(ff / 1000, A / A.max(), color=RED, lw=1.2)
    axs[1].set_xlim(0, 70); axs[1].set_xlabel('dHvA frequency F (kT)'); axs[1].set_ylabel('Fourier amplitude')
    axs[1].text(2.5, 0.6, 'neck\n2.2 kT', fontsize=7); axs[1].text(52, 0.9, 'belly\n59 kT', fontsize=7)
    axs[1].set_title('Onsager: F = ħA/(2πe) gives the extremal areas', fontsize=8)
    f.tight_layout()
    save('FSF-3-dhva')


@fig('FSF-4-lindhard')
def fsf_lindhard():
    x = np.linspace(0.01, 2.5, 800)
    chi3 = 0.5 + (1 - x ** 2) / (4 * x) * np.log(np.abs((1 + x) / (1 - x + 1e-12)))
    chi2 = np.where(x < 1, 1, 1 - np.sqrt(np.clip(1 - 1 / x ** 2, 0, 1)))
    chi1 = np.log(np.abs((1 + x) / (1 - x + 1e-12))) / (2 * x)
    f, ax = plt.subplots(figsize=(6.2, 3.4))
    ax.plot(x, chi1, color=RED, lw=1.8, label='1D: diverges at 2k_F (perfect nesting)')
    ax.plot(x, chi2, color=ORANGE, lw=1.8, label='2D: kink at 2k_F')
    ax.plot(x, chi3, color=BLUE, lw=1.8, label='3D: smooth, infinite slope at 2k_F')
    ax.axvline(1, color=GREY, ls=':', lw=1)
    ax.set_ylim(0, 3); ax.set_xlabel('q / 2k_F'); ax.set_ylabel('χ(q) / χ(0)')
    ax.legend(fontsize=7, frameon=False)
    ax.set_title('Lindhard response: the Fermi surface shapes instabilities (Peierls, CDW/SDW)', fontsize=8)
    save('FSF-4-lindhard')



@fig('FOC-1-attenuation')
def foc_attenuation():
    lam = np.linspace(0.75, 1.70, 800)
    ray = 0.80 / lam ** 4
    ir = 7.81e11 * np.exp(-48.48 / lam)
    oh = 0.45 * np.exp(-((lam - 1.383) / 0.012) ** 2) + 0.06 * np.exp(-((lam - 1.24) / 0.015) ** 2) + 0.05 * np.exp(-((lam - 0.945) / 0.012) ** 2)
    tot = ray + ir + oh
    f, ax = plt.subplots(figsize=(6.4, 3.4))
    ax.semilogy(lam * 1000, ray, color=BLUE, lw=1.2, ls='--', label='Rayleigh scattering ∝ λ⁻⁴')
    ax.semilogy(lam * 1000, ir, color=RED, lw=1.2, ls='--', label='infrared (Si–O vibration) absorption')
    ax.semilogy(lam * 1000, tot, color=INK, lw=2, label='total (with OH⁻ water peaks)')
    for x, name in [(850, '1st window\n850 nm'), (1310, 'O-band\n1310 nm'), (1550, 'C-band\n1550 nm')]:
        ax.axvline(x, color=GREEN, lw=0.8, ls=':')
        ax.text(x + 8, 4.2, name, fontsize=7, color=GREEN, va='top')
    ax.set_ylim(0.01, 5); ax.set_xlim(750, 1700)
    ax.set_xlabel('wavelength (nm)'); ax.set_ylabel('attenuation (dB/km)')
    ax.legend(fontsize=7, frameon=False, loc='lower left')
    ax.set_title('silica fiber: loss is lowest between Rayleigh scattering and infrared absorption', fontsize=8)
    save('FOC-1-attenuation')


@fig('FOC-2-budget')
def foc_budget():
    f, ax = plt.subplots(figsize=(6.6, 3.2))
    x = [0.0]; P = [0.0]
    P0 = 0.0
    # transmitter connector
    P0 -= 0.6; x.append(0.0); P.append(P0)
    pos = 0.0
    for i in range(8):
        nxt = pos + 5.0
        P0 -= 5.0 * 0.25; x.append(nxt); P.append(P0)
        if i < 7:
            P0 -= 0.1; x.append(nxt); P.append(P0)
        pos = nxt
    P0 -= 0.6; x.append(pos); P.append(P0)
    ax.plot(x, P, color=BLUE, lw=2, label='optical power along the link')
    ax.axhline(-24, color=RED, lw=1.2, ls='--', label='receiver sensitivity (−24 dBm)')
    ax.annotate('', xy=(41.5, -24), xytext=(41.5, P0), arrowprops=dict(arrowstyle='<->', color=GREEN))
    ax.text(42.2, (P0 - 24) / 2, 'margin\n12 dB', fontsize=7, color=GREEN, va='center')
    ax.text(1.0, -5.5, 'connector at each end: 0.6 dB', fontsize=7, color=INK)
    ax.text(12.0, -7.5, 'fusion splice every 5 km: 0.1 dB', fontsize=7, color=INK)
    ax.set_xlim(-1, 47); ax.set_ylim(-27, 2)
    ax.set_xlabel('distance from transmitter (km)'); ax.set_ylabel('power (dBm)')
    ax.legend(fontsize=7, frameon=False, loc='lower left')
    ax.set_title('loss budget: 40 km of single-mode fiber at 1550 nm (0.25 dB/km)', fontsize=8)
    save('FOC-2-budget')


@fig('FOC-3-latency')
def foc_latency():
    f, axs = plt.subplots(1, 2, figsize=(7.6, 3.0))
    L = np.linspace(0, 5000, 200)
    cc = 299792.458
    for n, col, name in [(1.468, BLUE, 'solid silica core (n ≈ 1.468)'), (1.0003, ORANGE, 'hollow core (n ≈ 1.0003)')]:
        axs[0].plot(L, 2 * L * n / cc * 1000, color=col, lw=2, label=name)
    axs[0].set_xlabel('route length (km)'); axs[0].set_ylabel('round-trip delay (ms)')
    axs[0].legend(fontsize=7, frameon=False)
    axs[0].set_title('delay = 2Ln/c: about 4.9 μs per km of glass', fontsize=8)
    dB = np.linspace(0, 20, 200)
    axs[1].semilogy(dB, 10 ** (-dB / 10), color=INK, lw=2)
    for d, lab in [(3, '3 dB → 1/2'), (6, '6 dB → 1/4'), (10, '10 dB → 1/10'), (20, '20 dB → 1/100')]:
        axs[1].plot(d, 10 ** (-d / 10), 'o', color=RED, ms=4)
        axs[1].text(d + 0.6, 10 ** (-d / 10) * 1.15, lab, fontsize=7)
    axs[1].set_xlabel('loss (dB)'); axs[1].set_ylabel('fraction of power left')
    axs[1].set_title('decibels: losses add, fractions multiply', fontsize=8)
    f.tight_layout()
    save('FOC-3-latency')


@fig('FOC-4-guiding')
def foc_guiding():
    f, axs = plt.subplots(1, 2, figsize=(7.8, 3.0))
    ax = axs[0]
    ax.add_patch(plt.Rectangle((0, -1), 10, 2, color='#dbe9f7'))
    ax.add_patch(plt.Rectangle((0, 1), 10, 0.6, color='#eeeeee'))
    ax.add_patch(plt.Rectangle((0, -1.6), 10, 0.6, color='#eeeeee'))
    th = np.radians(20)
    xs = [0]; ys = [-0.3]
    y = -0.3; x = 0; d = 1
    while x < 10:
        dx = ((1 if d > 0 else -1) - y) / np.tan(th) * d
        x2 = min(x + dx, 10); y2 = y + d * np.tan(th) * (x2 - x)
        xs.append(x2); ys.append(y2); x, y, d = x2, y2, -d
    ax.plot(xs, ys, color=RED, lw=1.5)
    ax.plot([-2.2, 0], [-0.3 - 2.2 * np.tan(np.radians(29.6)), -0.3], color=RED, lw=1.5)
    ax.text(5, 0.1, 'core n₁', fontsize=8, ha='center')
    ax.text(5, 1.25, 'cladding n₂ < n₁', fontsize=7, ha='center')
    ax.text(-2.3, 0.6, 'acceptance\nangle θₐ', fontsize=7)
    ax.set_xlim(-2.5, 10); ax.set_ylim(-2, 2); ax.axis('off')
    ax.set_title('total internal reflection: NA = sin θₐ = √(n₁² − n₂²)', fontsize=8)
    ax = axs[1]
    p = np.linspace(40, 200, 200)
    for r, col in [(3.0, BLUE), (4.0, ORANGE), (5.0, RED)]:
        k = 2 * np.pi / p
        win = k ** 2 * r * 0.5 / (1 + (k * r) ** 2)
        ax.plot(p, 100 * win, color=col, lw=2, label=f'lay radius r = {r:.0f} mm')
    ax.set_xlabel('lay pitch p (mm)'); ax.set_ylabel('strain-free window (%)')
    ax.legend(fontsize=7, frameon=False)
    ax.set_title('loose tube, fiber free to move 0.5 mm inward', fontsize=8)
    f.tight_layout()
    save('FOC-4-guiding')



@fig('FLT-1-drag')
def flt_drag():
    W, S, AR, e, CD0, rho = 10e3, 16.0, 7.5, 0.8, 0.03, 1.225
    v = np.linspace(20, 90, 400)
    q = 0.5 * rho * v ** 2
    CL = W / (q * S)
    Dp = q * S * CD0
    Di = q * S * CL ** 2 / (np.pi * e * AR)
    f, axs = plt.subplots(1, 2, figsize=(7.8, 3.1))
    ax = axs[0]
    ax.plot(v, Dp / 1000, color=BLUE, lw=1.5, ls='--', label='parasite drag ∝ v²')
    ax.plot(v, Di / 1000, color=RED, lw=1.5, ls='--', label='induced drag ∝ 1/v²')
    ax.plot(v, (Dp + Di) / 1000, color=INK, lw=2, label='total drag')
    i = np.argmin(Dp + Di)
    ax.plot(v[i], (Dp + Di)[i] / 1000, 'o', color=GREEN)
    ax.annotate(f'minimum drag\nv = {v[i]:.0f} m/s, L/D = {W / (Dp + Di)[i]:.1f}', xy=(v[i], (Dp + Di)[i] / 1000), xytext=(62, 0.3), fontsize=7, color=GREEN, arrowprops=dict(arrowstyle='->', color=GREEN, lw=0.8))
    ax.set_ylim(0, 3); ax.set_xlabel('airspeed v (m/s)'); ax.set_ylabel('drag (kN)')
    ax.legend(fontsize=7, frameon=False, loc='upper center')
    ax.set_title('light aircraft, W = 10 kN: drag in level flight', fontsize=8)
    ax = axs[1]
    CLs = np.linspace(0.05, 1.5, 300)
    LD = CLs / (CD0 + CLs ** 2 / (np.pi * e * AR))
    ax.plot(CLs, LD, color=BLUE, lw=2)
    CLopt = np.sqrt(CD0 * np.pi * e * AR)
    ax.plot(CLopt, CLopt / (2 * CD0), 'o', color=GREEN)
    ax.text(0.45, 4.0, 'max L/D at C_L = √(C_D0 π e AR):\ninduced drag = parasite drag', fontsize=7, color=GREEN)
    ax.set_ylim(0, 15)
    ax.set_xlabel('lift coefficient C_L'); ax.set_ylabel('L/D')
    ax.set_title('lift-to-drag ratio along the drag polar', fontsize=8)
    f.tight_layout()
    save('FLT-1-drag')


@fig('FLT-2-glide')
def flt_glide():
    f, axs = plt.subplots(1, 2, figsize=(7.8, 3.0))
    ax = axs[0]
    for LD, col, name in [(4, RED, 'L/D = 4 (short wings)'), (10, ORANGE, 'L/D = 10'), (20, BLUE, 'L/D = 20 (airliner, engines off)'), (60, GREEN, 'L/D = 60 (high-performance sailplane)')]:
        x = np.linspace(0, LD * 1.0, 50)
        ax.plot(x, 1000 - 1000 * x / LD, color=col, lw=2, label=name)
    ax.set_xlim(0, 62); ax.set_ylim(0, 1050)
    ax.set_xlabel('distance (km)'); ax.set_ylabel('height (m)')
    ax.legend(fontsize=7, frameon=False)
    ax.set_title('glide from 1000 m: distance = height × L/D', fontsize=8)
    ax = axs[1]
    Ws = np.linspace(3, 6, 4)
    rho, S, CL = 1.225, 15.0, 0.9
    for W, col in zip([3000, 4500, 6000], [BLUE, ORANGE, RED]):
        v = np.sqrt(2 * W / (rho * S * CL))
        vs = v / 40
        t = np.linspace(0, 40000 / v, 50)
        ax.plot(t / 60, 1000 - t * v / 40, color=col, lw=2, label=f'W = {W / 1000:.1f} kN: v = {v:.0f} m/s, {40 / v * 1000 / 60:.0f} min')
    ax.set_xlabel('time (min)'); ax.set_ylabel('height (m)')
    ax.legend(fontsize=7, frameon=False)
    ax.set_title('same glider, L/D = 40, more ballast: same path, less time', fontsize=8)
    f.tight_layout()
    save('FLT-2-glide')


@fig('FLT-3-scaling')
def flt_scaling():
    m = np.logspace(-3, 2, 300)
    req = (m / 15.0) ** (1 / 6)
    av = (m / 15.0) ** (-1 / 3)
    f, ax = plt.subplots(figsize=(6.2, 3.2))
    ax.loglog(m, req, color=RED, lw=2, label='power needed per kg ∝ m^(1/6)')
    ax.loglog(m, av, color=BLUE, lw=2, label='muscle power available per kg ∝ m^(-1/3)')
    ax.axvline(15, color=GREY, ls=':', lw=1)
    ax.text(16, 3, 'upper limit for\nflapping flight\n(~15-20 kg)', fontsize=7)
    for name, mm in [('hummingbird', 0.004), ('sparrow', 0.03), ('pigeon', 0.4), ('swan', 10)]:
        ax.plot(mm, (mm / 15.0) ** (1 / 6), 'o', color=INK, ms=3)
        ax.text(mm, (mm / 15.0) ** (1 / 6) * 0.82, name, fontsize=7, ha='center', va='top')
    ax.set_xlabel('body mass (kg)'); ax.set_ylabel('relative specific power')
    ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title("scaling of bird flight (Pennycuick): why there are no 100 kg flying birds", fontsize=8)
    save('FLT-3-scaling')


@fig('FLT-4-mach')
def flt_mach():
    f, axs = plt.subplots(1, 2, figsize=(7.8, 3.0))
    ax = axs[0]
    M = np.linspace(0, 26, 300)
    T = 220.0
    ax.semilogy(M, T * (1 + 0.2 * M ** 2), color=RED, lw=2, label='ideal gas, γ = 1.4')
    for name, Mx in [('airliner M0.85', 0.85), ('Concorde M2.0', 2.04), ('SR-71 M3.2', 3.2), ('re-entry M25', 25)]:
        ax.plot(Mx, T * (1 + 0.2 * Mx ** 2), 'o', color=INK, ms=4)
        ax.text(Mx + 0.6, T * (1 + 0.2 * Mx ** 2) * 0.72, name, fontsize=7)
    ax.axhspan(2500, 40000, color=ORANGE, alpha=0.12)
    ax.text(13, 2900, 'O₂ and N₂ dissociate:\nhypersonic chemistry', fontsize=7, color=ORANGE)
    ax.set_ylim(150, 40000)
    ax.set_xlabel('Mach number'); ax.set_ylabel('stagnation temperature (K)')
    ax.set_title('T₀ = T(1 + 0.2 M²) for air at 220 K', fontsize=8)
    ax = axs[1]
    Mm = np.linspace(1.01, 6, 300)
    ax.plot(Mm, np.degrees(np.arcsin(1 / Mm)), color=BLUE, lw=2)
    ax.plot(2, 30, 'o', color=RED)
    ax.text(2.15, 32, 'M = 2: μ = 30°', fontsize=7, color=RED)
    ax.set_xlabel('Mach number'); ax.set_ylabel('Mach angle μ (deg)')
    ax.set_title('Mach cone: sin μ = 1/M', fontsize=8)
    f.tight_layout()
    save('FLT-4-mach')


@fig('FLT-5-buoyancy')
def flt_buoyancy():
    f, axs = plt.subplots(1, 2, figsize=(7.8, 3.0))
    ax = axs[0]
    names = ['hydrogen', 'helium', 'hot air\n(100 °C)', 'hot air\n(60 °C)']
    lift = [1.120, 1.038, 0.258, 0.144]
    ax.bar(names, lift, color=[BLUE, ORANGE, RED, RED])
    for i, v in enumerate(lift):
        ax.text(i, v + 0.03, f'{v:.2f}', ha='center', fontsize=7)
    ax.set_ylabel('net lift (kg per m³)'); ax.set_ylim(0, 1.3)
    ax.set_title('buoyant lift at 20 °C, 1 atm: ρ_air − ρ_gas', fontsize=8)
    ax = axs[1]
    dv = np.linspace(0, 12, 200)
    for ve, col, name in [(3.0, RED, 'v_e = 3.0 km/s (kerosene-oxygen, sea level)'), (4.4, BLUE, 'v_e = 4.4 km/s (hydrogen-oxygen, vacuum)')]:
        ax.semilogy(dv, np.exp(dv / ve), color=col, lw=2, label=name)
    ax.axvline(9.4, color=GREY, ls=':', lw=1)
    ax.text(9.5, 1.3, 'to low\nEarth orbit\n≈ 9.4 km/s', fontsize=7)
    ax.set_xlabel('Δv (km/s)'); ax.set_ylabel('mass ratio m₀/m_f')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('rocket equation: m₀/m_f = exp(Δv / v_e)', fontsize=8)
    f.tight_layout()
    save('FLT-5-buoyancy')



def _flu_drag(v, t_end, n=200000, dt=0.005, seed=1):
    rng = np.random.default_rng(seed)
    x = rng.normal(0, 1, n)
    W = np.zeros(n)
    steps = int(round(t_end / dt))
    for k in range(steps):
        lam = v * k * dt
        W += -(x - lam) * v * dt
        x += -(x - lam) * dt + np.sqrt(2 * dt) * rng.normal(0, 1, n)
    return W


@fig('FLU-1-distributions')
def flu_distributions():
    f, axs = plt.subplots(1, 2, figsize=(7.8, 3.1))
    v = 2.0
    cols = [BLUE, ORANGE, RED]
    for t_end, col in zip([0.25, 0.5, 1.0], cols):
        W = _flu_drag(v, t_end, n=400000, seed=int(t_end * 100))
        edges = np.linspace(-4.05, 8.05, 122)
        cnt, e = np.histogram(W, bins=edges)
        c = 0.5 * (e[1:] + e[:-1])
        h = cnt / (W.size * (e[1] - e[0]))
        axs[0].plot(c, h, color=col, lw=1.6, label=f't = {t_end}: ⟨Σ⟩ = {W.mean():.2f}')
        axs[0].fill_between(c[c < 0], h[c < 0], color=col, alpha=0.2)
        mid = int(np.argmin(np.abs(c)))
        for j in range(1, mid + 1):
            ip, im = mid + j, mid - j
            if cnt[ip] > 200 and cnt[im] > 200:
                axs[1].plot(c[ip], np.log(cnt[ip] / cnt[im]), 'o', ms=2.5, color=col)
        axs[1].plot([], [], 'o', ms=3, color=col, label=f't = {t_end}')
    axs[0].axvline(0, color=GREY, lw=0.8)
    axs[0].set_xlim(-2, 5)
    axs[0].set_xlabel('entropy production Σ (units of k)'); axs[0].set_ylabel('probability density')
    axs[0].legend(fontsize=7, frameon=False)
    axs[0].set_title('bead dragged in an optical trap (simulation): shaded = Σ < 0', fontsize=8)
    a = np.linspace(0, 3, 10)
    axs[1].plot(a, a, color=INK, lw=1.2, label='fluctuation theorem: slope 1')
    axs[1].set_xlabel('A'); axs[1].set_ylabel('ln[ P(Σ = A) / P(Σ = −A) ]')
    axs[1].legend(fontsize=7, frameon=False)
    axs[1].set_title('all durations fall on the same line', fontsize=8)
    f.tight_layout()
    save('FLU-1-distributions')


@fig('FLU-2-violation')
def flu_violation():
    from scipy.special import erfc
    mu = np.logspace(-2, 3, 300)
    P = 0.5 * erfc(np.sqrt(mu) / 2)
    f, ax = plt.subplots(figsize=(6.2, 3.1))
    ax.loglog(mu, P, color=RED, lw=2)
    for m in [1, 10, 100]:
        pm = 0.5 * erfc(np.sqrt(m) / 2)
        ax.plot(m, pm, 'o', color=INK, ms=4)
        ax.text(m * 1.3, pm, f'⟨Σ⟩ = {m}: P = {pm:.2g}', fontsize=7, va='center')
    ax.set_ylim(1e-14, 1)
    ax.set_xlabel('mean entropy production ⟨Σ⟩ (units of k)'); ax.set_ylabel('P(Σ < 0)')
    ax.set_title('Gaussian case (variance = 2·mean): "second-law violations" vanish exponentially', fontsize=8)
    save('FLU-2-violation')


@fig('FLU-3-crooks')
def flu_crooks():
    rng = np.random.default_rng(7)
    n, dt, tau = 200000, 0.002, 0.5
    steps = int(tau / dt)
    def run(k0, k1):
        x = rng.normal(0, 1 / np.sqrt(k0), n)
        W = np.zeros(n)
        for i in range(steps):
            ka = k0 + (k1 - k0) * i / steps
            kb = k0 + (k1 - k0) * (i + 1) / steps
            W += 0.5 * (kb - ka) * x ** 2
            x += -kb * x * dt + np.sqrt(2 * dt) * rng.normal(0, 1, n)
        return W
    WF = run(1.0, 4.0)
    WR = run(4.0, 1.0)
    dF = 0.5 * np.log(4.0)
    f, axs = plt.subplots(1, 2, figsize=(7.8, 3.1))
    bins = np.linspace(-3, 6, 150)
    hF, e = np.histogram(WF, bins=bins, density=True)
    hR, _ = np.histogram(-WR, bins=bins, density=True)
    c = 0.5 * (e[1:] + e[:-1])
    axs[0].plot(c, hF, color=BLUE, lw=1.6, label='forward: trap stiffened ×4, P_F(W)')
    axs[0].plot(c, hR, color=RED, lw=1.6, label='reverse: trap relaxed, P_R(−W)')
    axs[0].axvline(dF, color=GREEN, ls='--', lw=1)
    axs[0].text(dF + 0.1, axs[0].get_ylim()[1] * 0.85 if axs[0].get_ylim()[1] > 0 else 1, 'ΔF = ½ kT ln 4\n(curves cross here)', fontsize=7, color=GREEN)
    axs[0].set_xlim(-1.5, 4); axs[0].set_xlabel('work W (units of kT)'); axs[0].set_ylabel('probability density')
    axs[0].legend(fontsize=7, frameon=False, loc='upper right', bbox_to_anchor=(1.0, 0.75))
    axs[0].set_title('Crooks: P_F(W) / P_R(−W) = exp[(W − ΔF)/kT]', fontsize=8)
    Ns = np.unique(np.logspace(0.5, 5, 30).astype(int))
    est = [-np.log(np.mean(np.exp(-WF[:N]))) for N in Ns]
    mean = [np.mean(WF[:N]) for N in Ns]
    axs[1].semilogx(Ns, est, color=BLUE, lw=1.6, label='Jarzynski: −kT ln⟨e^(−W/kT)⟩')
    axs[1].semilogx(Ns, mean, color=ORANGE, lw=1.6, label='mean work ⟨W⟩')
    axs[1].axhline(dF, color=GREEN, ls='--', lw=1, label='exact ΔF = 0.693 kT')
    axs[1].set_xlabel('number of pulls'); axs[1].set_ylabel('kT')
    axs[1].legend(fontsize=7, frameon=False)
    axs[1].set_title('free energy from irreversible pulls; ⟨W⟩ ≥ ΔF', fontsize=8)
    f.tight_layout()
    save('FLU-3-crooks')


@fig('FLU-4-reversal')
def flu_reversal():
    f, ax = plt.subplots(figsize=(6.4, 3.0))
    rng = np.random.default_rng(3)
    t = np.linspace(0, 1, 200)
    base = 1.4 * t
    for k in range(6):
        noise = np.cumsum(rng.normal(0, 0.06, t.size))
        noise -= noise[0]
        y = base + noise - noise[-1] * t
        ax.plot(t, y, color=BLUE, lw=0.8, alpha=0.7)
        ax.plot(t, -y, color=RED, lw=0.8, alpha=0.5)
    ax.plot(t, base, color=BLUE, lw=2.2, label='trajectories: Σ_t = +A')
    ax.plot(t, -base, color=RED, lw=2.2, label='time-reversed (anti-)trajectories: Σ_t = −A')
    ax.annotate('', xy=(0.98, -1.33), xytext=(0.98, 1.33), arrowprops=dict(arrowstyle='<->', color=INK))
    ax.text(0.02, -1.45, 'probability ratio of the two bundles = exp(A)', fontsize=7)
    ax.set_xlabel('time t'); ax.set_ylabel('accumulated dissipation (units of k)')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('Evans–Searles: every trajectory has a time-reversed partner', fontsize=8)
    save('FLU-4-reversal')



@fig('FDT-1-johnson')
def fdt_johnson():
    kB, T, R, C = 1.380649e-23, 300.0, 1e3, 1e-12
    tau = R * C
    f, axs = plt.subplots(1, 2, figsize=(7.8, 3.0))
    rng = np.random.default_rng(5)
    dt = tau / 20
    n = 200000
    V = np.zeros(n)
    sig = np.sqrt(2 * kB * T / (R * C ** 2) * dt)
    v = 0.0
    xi = rng.normal(0, 1, n)
    for i in range(n):
        v += -v / tau * dt + sig * xi[i]
        V[i] = v
    t = np.arange(n) * dt
    axs[0].plot(t[:2000] * 1e9, V[:2000] * 1e6, color=BLUE, lw=0.7)
    rms = np.sqrt(np.mean(V ** 2))
    axs[0].axhline(np.sqrt(kB * T / C) * 1e6, color=RED, ls='--', lw=1)
    axs[0].axhline(-np.sqrt(kB * T / C) * 1e6, color=RED, ls='--', lw=1)
    axs[0].set_ylim(-230, 260)
    axs[0].text(1, 215, f'dashed: ±√(kT/C) = ±{np.sqrt(kB * T / C) * 1e6:.0f} μV; simulated rms {rms * 1e6:.0f} μV', fontsize=7, color=RED)
    axs[0].set_xlabel('time (ns)'); axs[0].set_ylabel('voltage on the capacitor (μV)')
    axs[0].set_title('R = 1 kΩ, C = 1 pF, T = 300 K (simulation)', fontsize=8)
    from scipy.signal import welch
    fr, P = welch(V, fs=1 / dt, nperseg=8192)
    axs[1].loglog(fr[1:], P[1:], color=BLUE, lw=1, label='simulated spectrum')
    axs[1].loglog(fr[1:], 4 * R * kB * T / (1 + (2 * np.pi * fr[1:] * R * C) ** 2), color=RED, lw=1.5, ls='--', label='4RkT / (1 + (ωRC)²)')
    axs[1].set_xlabel('frequency (Hz)'); axs[1].set_ylabel('one-sided PSD (V²/Hz)')
    axs[1].legend(fontsize=7, frameon=False, loc='lower left')
    axs[1].set_title('flat Johnson noise 4RkT, filtered by the RC circuit', fontsize=8)
    f.tight_layout()
    save('FDT-1-johnson')


@fig('FDT-2-response')
def fdt_response():
    rng = np.random.default_rng(11)
    n, dt, f0 = 200000, 0.01, 0.5
    x = rng.normal(f0, 1, n)
    ts = np.arange(0, 4.0, dt)
    mean_off = []
    for t in ts:
        mean_off.append(x.mean())
        x += -x * dt + np.sqrt(2 * dt) * rng.normal(0, 1, n)
    xe = np.zeros(400000)
    xe[0] = 0
    nz = rng.normal(0, 1, xe.size)
    for i in range(1, xe.size):
        xe[i] = xe[i - 1] - xe[i - 1] * dt + np.sqrt(2 * dt) * nz[i]
    lags = np.arange(0, ts.size, 10)
    A = [np.mean(xe[:-l or None] * xe[l:]) if l > 0 else np.mean(xe ** 2) for l in lags]
    f, ax = plt.subplots(figsize=(6.4, 3.1))
    ax.plot(ts, np.array(mean_off) / f0, color=BLUE, lw=2, label='response: ⟨x(t)⟩ / f₀ after the force is switched off')
    ax.plot(ts[lags], A, 'o', color=RED, ms=3, label='equilibrium autocorrelation A(t), no force applied')
    ax.plot(ts, np.exp(-ts), color=INK, lw=1, ls='--', label='e^(−t/τ)')
    ax.set_xlabel('time t / τ'); ax.set_ylabel('units of kT/κ')
    ax.legend(fontsize=7, frameon=False)
    ax.set_title('bead in a harmonic trap: relaxation from a push = decay of spontaneous fluctuations', fontsize=8)
    save('FDT-2-response')


@fig('FDT-3-quantum')
def fdt_quantum():
    f, axs = plt.subplots(1, 2, figsize=(7.8, 3.0))
    x = np.logspace(-2, 1.3, 300)
    axs[0].loglog(x, 0.5 * x / np.tanh(0.5 * x), color=RED, lw=2, label='quantum: (ħω/2) coth(ħω/2kT)')
    axs[0].loglog(x, np.ones_like(x), color=BLUE, lw=1.5, ls='--', label='classical: kT')
    axs[0].loglog(x, 0.5 * x, color=GREY, lw=1, ls=':', label='zero point: ħω/2')
    axs[0].set_xlabel('ħω / kT'); axs[0].set_ylabel('energy per mode (units of kT)')
    axs[0].legend(fontsize=7, frameon=False)
    axs[0].set_title('symmetrized fluctuation strength; at 300 K, ħω = kT at 6.25 THz', fontsize=8)
    w = np.linspace(-6, 6, 400)
    nbe = 1 / (np.exp(np.abs(w)) - 1 + 1e-12)
    Spos = np.where(w > 0, nbe + 1, nbe)
    axs[1].plot(w, Spos * np.abs(w) / (1 + w ** 2) * 2, color=RED, lw=2)
    axs[1].set_xlabel('ħω / kT'); axs[1].set_ylabel('S_x(ω) (arb.)')
    axs[1].text(0.68, 0.85, 'ω > 0: ∝ n + 1', fontsize=7, transform=axs[1].transAxes)
    axs[1].text(0.02, 0.85, 'ω < 0: ∝ n', fontsize=7, transform=axs[1].transAxes)
    axs[1].set_title('quantum noise is asymmetric: S(−ω) = e^(−ħω/kT) S(ω)', fontsize=8)
    f.tight_layout()
    save('FDT-3-quantum')


@fig('FDT-4-glass')
def fdt_glass():
    f, ax = plt.subplots(figsize=(5.6, 3.2))
    C = np.linspace(0, 1, 200)
    ax.plot(C, 1 - C, color=BLUE, lw=2, label='equilibrium: Tχ = 1 − C')
    q = 0.6
    X = 0.45
    y = np.where(C > q, 1 - C, (1 - q) + X * (q - C))
    ax.plot(C, y, color=RED, lw=2, ls='--', label='aging glass (schematic): slope −X, T_eff = T/X')
    ax.axvline(q, color=GREY, ls=':', lw=1)
    ax.text(q + 0.01, 0.85, 'q_EA', fontsize=7)
    ax.set_xlabel('correlation C(t + t_w, t_w)'); ax.set_ylabel('T χ(t + t_w, t_w)')
    ax.legend(fontsize=7, frameon=False, loc='lower left')
    ax.set_title('fluctuation–dissipation plot (Cugliandolo–Kurchan)', fontsize=8)
    save('FDT-4-glass')



@fig('FCL-1-rays')
def fcl_rays():
    f, axs = plt.subplots(2, 2, figsize=(7.6, 4.6))
    ys = [-0.6, -0.3, 0.0, 0.3, 0.6]
    F = 2.0
    ax = axs[0, 0]
    for y in ys:
        ax.plot([-3, 0], [y, y], color=RED, lw=1)
        ax.plot([0, 3.5], [y, y - y / F * 3.5], color=RED, lw=1)
    ax.add_patch(plt.matplotlib.patches.Ellipse((0, 0), 0.25, 1.6, color=BLUE, alpha=0.35))
    ax.plot(F, 0, 'o', color=INK, ms=4); ax.text(F, -0.25, 'F', ha='center', fontsize=8)
    ax.annotate('', xy=(F, 0.95), xytext=(0, 0.95), arrowprops=dict(arrowstyle='<->', color=GREEN))
    ax.text(F / 2, 1.02, 'f > 0', ha='center', fontsize=8, color=GREEN)
    ax.set_title('converging lens: parallel rays meet at F', fontsize=8)
    ax = axs[0, 1]
    for y in ys:
        ax.plot([-3, 0], [y, y], color=RED, lw=1)
        ax.plot([0, 3.0], [y, y + y / F * 3.0], color=RED, lw=1)
        ax.plot([-F, 0], [0, y], color=RED, lw=0.7, ls=':')
    ax.add_patch(plt.Polygon([[-0.15, -0.8], [0.15, -0.8], [0.05, 0], [0.15, 0.8], [-0.15, 0.8], [-0.05, 0]], color=BLUE, alpha=0.35))
    ax.plot(-F, 0, 'o', color=INK, ms=4); ax.text(-F, -0.25, 'F', ha='center', fontsize=8)
    ax.annotate('', xy=(-F, 0.95), xytext=(0, 0.95), arrowprops=dict(arrowstyle='<->', color=GREEN))
    ax.text(-F / 2, 1.02, 'f < 0', ha='center', fontsize=8, color=GREEN)
    ax.set_title('diverging lens: rays seem to come from F', fontsize=8)
    R = 4.0
    yy = np.linspace(-0.85, 0.85, 50)
    ax = axs[1, 0]
    ax.plot(-(R - np.sqrt(R ** 2 - yy ** 2)), yy, color=BLUE, lw=3)
    for y in ys:
        xm = -(R - np.sqrt(R ** 2 - y ** 2))
        ax.plot([-3, xm], [y, y], color=RED, lw=1)
        Fx = -R / 2
        slope = (0 - y) / (Fx - xm)
        ax.plot([xm, -3], [y, y + slope * (-3 - xm)], color=RED, lw=1)
    ax.plot(-R / 2, 0, 'o', color=INK, ms=4); ax.text(-R / 2, -0.25, 'F', ha='center', fontsize=8)
    ax.annotate('', xy=(-R / 2, 0.95), xytext=(0, 0.95), arrowprops=dict(arrowstyle='<->', color=GREEN))
    ax.text(-R / 4, 1.02, 'f = R/2 > 0', ha='center', fontsize=8, color=GREEN)
    ax.set_title('concave mirror: parallel rays reflect through F', fontsize=8)
    ax = axs[1, 1]
    ax.plot(R - np.sqrt(R ** 2 - yy ** 2), yy, color=BLUE, lw=3)
    for y in ys:
        xm = R - np.sqrt(R ** 2 - y ** 2)
        ax.plot([-3, xm], [y, y], color=RED, lw=1)
        Fx = R / 2
        slope = (y - 0) / (xm - Fx)
        ax.plot([xm, -3], [y, y + slope * (-3 - xm)], color=RED, lw=1)
        ax.plot([xm, Fx], [y, 0], color=RED, lw=0.7, ls=':')
    ax.plot(R / 2, 0, 'o', color=INK, ms=4); ax.text(R / 2, -0.25, 'F', ha='center', fontsize=8)
    ax.annotate('', xy=(R / 2, 0.95), xytext=(0, 0.95), arrowprops=dict(arrowstyle='<->', color=GREEN))
    ax.text(R / 4, 1.02, 'f < 0', ha='center', fontsize=8, color=GREEN)
    ax.set_title('convex mirror: rays seem to come from F behind it', fontsize=8)
    for a in axs.flat:
        a.axhline(0, color=GREY, lw=0.5)
        a.set_xlim(-3.2, 3.6); a.set_ylim(-1.2, 1.2); a.axis('off')
    f.tight_layout()
    save('FCL-1-rays')



@fig('FCL-2-thinlens')
def fcl_thinlens():
    f, axs = plt.subplots(1, 2, figsize=(7.8, 3.0))
    fl = 50.0
    u = np.linspace(55, 3000, 500)
    v = 1 / (1 / fl - 1 / u)
    ax = axs[0]
    ax.plot(u / 1000, v - fl, color=BLUE, lw=2)
    ax.plot(1.0, 1 / (1 / fl - 1 / 1000) - fl, 'o', color=RED)
    ax.text(1.05, 1 / (1 / fl - 1 / 1000) - fl + 0.6, 'subject at 1 m:\nextension 2.6 mm', fontsize=7, color=RED)
    ax.set_yscale('log'); ax.set_ylim(0.5, 60)
    ax.set_xlabel('subject distance s₁ (m)'); ax.set_ylabel('lens extension s₂ − f (mm)')
    ax.set_title('focusing a 50 mm lens: 1/s₁ + 1/s₂ = 1/f', fontsize=8)
    ax = axs[1]
    uu = np.linspace(-3, 6, 2000)
    vv = 1 / (1 - 1 / uu)
    vv[np.abs(uu - 1) < 0.01] = np.nan
    vv[np.abs(uu) < 0.01] = np.nan
    ax.plot(uu[uu > 0], vv[uu > 0], color=BLUE, lw=2)
    ax.axhline(1, color=GREY, lw=0.7, ls=':'); ax.axvline(1, color=GREY, lw=0.7, ls=':')
    for x, lab in [(2, 'u = 2f: v = 2f, m = −1'), (1.5, 'u = 1.5f: v = 3f, m = −2'), (0.5, 'u = f/2: v = −f (virtual), m = +2')]:
        y = 1 / (1 - 1 / x)
        ax.plot(x, y, 'o', color=RED, ms=4)
        ax.text(x + 0.15, y + (0.3 if x != 2 else -1.0), lab, fontsize=7)
    ax.set_xlim(0, 6); ax.set_ylim(-6, 8)
    ax.set_xlabel('object distance u / f'); ax.set_ylabel('image distance v / f')
    ax.set_title('converging lens: real images for u > f, virtual for u < f', fontsize=8)
    f.tight_layout()
    save('FCL-2-thinlens')


@fig('FCL-3-fov')
def fcl_fov():
    fl = np.linspace(10, 400, 400)
    d = np.hypot(36, 24)
    fov = 2 * np.degrees(np.arctan(d / (2 * fl)))
    f, ax = plt.subplots(figsize=(6.2, 3.1))
    ax.plot(fl, fov, color=BLUE, lw=2, label='diagonal angle of view 2 arctan(d/2f), full frame')
    ax.plot(fl, np.degrees(d / fl), color=RED, lw=1.2, ls='--', label='small-angle approximation d/f (∝ 1/f)')
    for x, lab in [(28, '28 mm'), (50, '50 mm'), (70, '70 mm'), (210, '210 mm')]:
        y = 2 * np.degrees(np.arctan(d / (2 * x)))
        ax.plot(x, y, 'o', color=INK, ms=4)
        ax.text(x + 6, y + 3, f'{lab}: {y:.0f}°', fontsize=7)
    ax.set_ylim(0, 180); ax.set_xlim(0, 400)
    ax.set_xlabel('focal length (mm)'); ax.set_ylabel('angle of view (degrees)')
    ax.legend(fontsize=7, frameon=False)
    ax.set_title('angle of view is not inversely proportional to f, except for long lenses', fontsize=8)
    save('FCL-3-fov')


@fig('FCL-4-thick')
def fcl_thick():
    f, axs = plt.subplots(1, 2, figsize=(7.8, 3.0))
    n, R1, R2 = 1.5, 50.0, -50.0
    d = np.linspace(0, 60, 200)
    P = (n - 1) * (1 / R1 - 1 / R2 + (n - 1) * d / (n * R1 * R2))
    fe = 1 / P
    bfd = fe * (1 - (n - 1) * d / (n * R1))
    ax = axs[0]
    ax.plot(d, fe, color=BLUE, lw=2, label='effective focal length f')
    ax.plot(d, bfd, color=RED, lw=2, label='back focal distance BFD')
    ax.plot(10, 1 / ((n - 1) * (2 / 50 - (n - 1) * 10 / (n * 2500))), 'o', color=INK, ms=4)
    ax.set_xlabel('lens thickness d (mm)'); ax.set_ylabel('mm')
    ax.legend(fontsize=7, frameon=False)
    ax.set_title('biconvex lens, n = 1.5, |R| = 50 mm', fontsize=8)
    ax = axs[1]
    sep = np.linspace(0, 1.0, 200)
    for P1, P2, col in [(2.0, 0.5, BLUE), (2.0, -2.0, RED), (5.0, 5.0, GREEN)]:
        Pt = P1 + P2 - sep * P1 * P2
        ax.plot(sep * 100, Pt, color=col, lw=2, label=f'{P1:+.1f} D and {P2:+.1f} D')
    ax.axhline(0, color=GREY, lw=0.6)
    ax.set_xlabel('separation (cm)'); ax.set_ylabel('combined power (dioptres)')
    ax.legend(fontsize=7, frameon=False)
    ax.set_title('two thin lenses: P = P₁ + P₂ − d P₁P₂', fontsize=8)
    f.tight_layout()
    save('FCL-4-thick')



@fig('FCM-1-geometry')
def fcm_geometry():
    def refl(d, n):
        n = n / np.linalg.norm(n)
        return d - 2 * np.dot(d, n) * n
    def rot(v, a):
        return np.array([v[0] * np.cos(a) - v[1] * np.sin(a), v[0] * np.sin(a) + v[1] * np.cos(a)])
    f, axs = plt.subplots(1, 2, figsize=(7.8, 3.2))
    S = np.array([-3.0, -1.5]); R = np.array([0.0, 0.0]); M = np.array([6.0, 0.0])
    din = (R - S) / np.linalg.norm(R - S)
    dout = np.array([1.0, 0.0])
    nrm = dout - din
    for ax, th, title in [(axs[0], 0.0, 'R at rest: the image returns to the slit S'), (axs[1], 0.10, 'R turned by θ during the round trip: image shifted by 2θ')]:
        ax.plot(*S, 's', color=INK, ms=5); ax.text(S[0] - 0.1, S[1] - 0.45, 'S', fontsize=8)
        ax.plot([S[0], R[0]], [S[1], R[1]], color=RED, lw=1.2)
        ax.plot([R[0], M[0]], [R[1], M[1]], color=RED, lw=1.2)
        tang = rot(nrm / np.linalg.norm(nrm), np.pi / 2)
        ax.plot([R[0] - 0.8 * tang[0], R[0] + 0.8 * tang[0]], [R[1] - 0.8 * tang[1], R[1] + 0.8 * tang[1]], color=BLUE, lw=3, alpha=0.4 if th else 1)
        n2 = rot(nrm, th)
        t2 = rot(tang, th)
        if th:
            ax.plot([R[0] - 0.8 * t2[0], R[0] + 0.8 * t2[0]], [R[1] - 0.8 * t2[1], R[1] + 0.8 * t2[1]], color=BLUE, lw=3)
        back = refl(np.array([-1.0, 0.0]), n2)
        ax.plot([R[0], R[0] + 3.6 * back[0]], [R[1], R[1] + 3.6 * back[1]], color=GREEN, lw=1.5, ls='--' if not th else '-')
        if th:
            end = R + 3.6 * back
            ax.plot(*end, 'o', color=GREEN, ms=4)
            ax.text(end[0] - 0.2, end[1] - 0.45, 'image', fontsize=7, color=GREEN)
            ax.text(-1.55, -0.45, '2θ', fontsize=8, color=GREEN)
        ax.plot([M[0], M[0]], [-0.8, 0.8], color=BLUE, lw=3)
        ax.text(M[0] + 0.15, 0.6, 'M', fontsize=8)
        ax.text(0.2, 0.55, 'R', fontsize=8)
        ax.annotate('', xy=(M[0] - 0.1, -1.0), xytext=(R[0] + 0.3, -1.0), arrowprops=dict(arrowstyle='<->', color=GREY))
        ax.text(3, -1.3, 'h', fontsize=8, color=GREY)
        ax.set_xlim(-3.8, 6.6); ax.set_ylim(-2.2, 1.2); ax.set_aspect('equal'); ax.axis('off')
        ax.set_title(title, fontsize=8)
    f.tight_layout()
    save('FCM-1-geometry')


@fig('FCM-2-displacement')
def fcm_displacement():
    c0 = 299792458.0
    f, axs = plt.subplots(1, 2, figsize=(7.8, 3.0))
    rps = np.linspace(10, 900, 100)
    for h, rs, col, name in [(20.0, 1.0, BLUE, 'Foucault 1862: h ≈ 20 m, slit 1 m from R'), (605.4, 10.0, RED, 'Michelson 1879: h = 605 m, slit 10 m from R')]:
        th = 2 * h * 2 * np.pi * rps / c0
        axs[0].plot(rps, 2 * th * rs * 1000, color=col, lw=2, label=name)
    axs[0].plot(257, 2 * 2 * 605.4 * 2 * np.pi * 257 / c0 * 10 * 1000, 'o', color=RED)
    axs[0].set_yscale('log'); axs[0].set_ylim(0.01, 1000)
    axs[0].set_xlabel('mirror rotation (rev/s)'); axs[0].set_ylabel('image displacement (mm)')
    axs[0].legend(fontsize=7, frameon=False, loc='lower right')
    axs[0].set_title('displacement = 2θ × (distance R to slit), θ = 2hω/c', fontsize=8)
    L, Lw, n = 4.0, 3.0, 1.333
    air = 2 * L
    wave = 2 * ((L - Lw) + n * Lw)
    emis = 2 * ((L - Lw) + Lw / n)
    names = ['air', 'water\n(wave theory)', 'water\n(emission theory)']
    vals = [1.0, wave / air, emis / air]
    axs[1].bar(names, vals, color=[GREY, BLUE, ORANGE])
    for i, v in enumerate(vals):
        axs[1].text(i, v + 0.03, f'{v:.2f}', ha='center', fontsize=7)
    axs[1].set_ylabel('shift relative to the air image')
    axs[1].set_ylim(0, 1.5)
    axs[1].tick_params(axis='x', labelsize=7)
    axs[1].set_title('1850: 3 m of water in a 4 m arm', fontsize=8)
    f.tight_layout()
    save('FCM-2-displacement')


@fig('FCM-3-history')
def fcm_history():
    c0 = 299792.458
    data = [('Foucault 1862', 1862, 298000, 500), ('Michelson 1879', 1879, 299944, 51),
            ('Michelson 1926', 1926, 299796, 4), ('Michelson, Pease, Pearson 1935', 1935, 299774, 11)]
    f, ax = plt.subplots(figsize=(6.4, 3.1))
    for name, yr, v, e in data:
        ax.errorbar(yr, v - c0, yerr=e, fmt='o', color=BLUE, capsize=3, ms=4)
        ax.text(yr + 1.5, v - c0 + (40 if v > c0 else -60), name, fontsize=7)
    ax.axhline(0, color=RED, lw=1, label='exact value since 1983: 299 792.458 km/s')
    ax.set_xlabel('year'); ax.set_ylabel('measured − exact (km/s)')
    ax.set_xlim(1855, 1950); ax.set_ylim(-2400, 400)
    ax.legend(fontsize=7, frameon=False, loc='lower right')
    ax.set_title('rotating-mirror measurements of the speed of light', fontsize=8)
    save('FCM-3-history')



@fig('FMO-1-hyperbola')
def fmo_hyperbola():
    f, ax = plt.subplots(figsize=(5.8, 3.6))
    pp = np.linspace(-3, 3, 300)
    for m, col in [(1.0, BLUE), (2.0, ORANGE)]:
        ax.plot(pp, np.sqrt(pp ** 2 + m ** 2), color=col, lw=2, label=f'mass shell E² = (pc)² + (mc²)², mc² = {m:g}')
    ax.plot(pp, np.abs(pp), color=RED, lw=1.5, ls='--', label='light cone: massless particles, E = |p|c')
    for b in [0, 0.6, 0.8, 0.9]:
        g = 1 / np.sqrt(1 - b ** 2)
        ax.plot(g * b, g, 'o', color=INK, ms=4)
        ax.text(g * b + 0.08, g - 0.12, f'v = {b}c', fontsize=7)
    ax.set_xlim(-3, 3); ax.set_ylim(0, 3.5)
    ax.set_xlabel('pc'); ax.set_ylabel('E')
    ax.legend(fontsize=7, frameon=False, loc='upper center')
    ax.set_title('every boost moves the four-momentum along its mass hyperbola', fontsize=8)
    save('FMO-1-hyperbola')


@fig('FMO-2-invmass')
def fmo_invmass():
    rng = np.random.default_rng(2)
    MZ, GZ = 91.19, 2.50
    n_sig = 60000
    m_sig = MZ + GZ / 2 * np.tan(np.pi * (rng.random(n_sig) - 0.5))
    m_sig = m_sig + rng.normal(0, 1.5, n_sig)
    m_bkg = 60 + rng.exponential(25, 30000)
    m_all = np.concatenate([m_sig, m_bkg])
    f, ax = plt.subplots(figsize=(6.2, 3.1))
    ax.hist(m_all, bins=120, range=(60, 120), color=BLUE, alpha=0.75, label='all muon pairs (simulated)')
    ax.hist(m_bkg, bins=120, range=(60, 120), color=GREY, alpha=0.6, label='pairs not from a Z (background)')
    ax.axvline(MZ, color=RED, ls='--', lw=1)
    ax.text(MZ + 1, ax.get_ylim()[1] * 0.85, 'M = 91.19 GeV/c²', fontsize=7, color=RED)
    ax.set_xlabel('invariant mass √((E₁+E₂)² − |p₁+p₂|²c²) / c² (GeV/c²)'); ax.set_ylabel('pairs per 0.5 GeV')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('reconstructing a decayed particle: a bump in the invariant-mass spectrum', fontsize=8)
    save('FMO-2-invmass')


@fig('FMO-3-compton')
def fmo_compton():
    f, axs = plt.subplots(1, 2, figsize=(7.8, 3.0))
    th = np.linspace(0, np.pi, 300)
    lc = 2.426
    axs[0].plot(np.degrees(th), lc * (1 - np.cos(th)), color=BLUE, lw=2)
    axs[0].set_xlabel('scattering angle θ (deg)'); axs[0].set_ylabel('Δλ (pm)')
    axs[0].set_title('Compton shift Δλ = (h/m_e c)(1 − cos θ)', fontsize=8)
    for E0, col in [(662.0, RED), (100.0, ORANGE), (1332.0, GREEN)]:
        E1 = E0 / (1 + E0 / 511.0 * (1 - np.cos(th)))
        axs[1].plot(np.degrees(th), E1, color=col, lw=2, label=f'E = {E0:g} keV')
    axs[1].text(92, 700, 'Cs-137 (662 keV) at 180°: 184 keV;\nelectron gets up to 478 keV\n(the Compton edge)', fontsize=7, color=RED)
    axs[1].set_xlabel('scattering angle θ (deg)'); axs[1].set_ylabel("scattered photon energy (keV)")
    axs[1].legend(fontsize=7, frameon=False, loc='upper right', bbox_to_anchor=(1.0, 1.0))
    axs[1].set_ylim(0, 1700)
    axs[1].set_title('energy after scattering off a free electron', fontsize=8)
    f.tight_layout()
    save('FMO-3-compton')


@fig('FMO-4-threshold')
def fmo_threshold():
    mp = 0.938
    M = np.linspace(2, 1000, 400)
    fixed = (M ** 2 - 2 * mp ** 2) / (2 * mp)
    coll = M / 2
    f, ax = plt.subplots(figsize=(6.0, 3.1))
    ax.loglog(M, fixed, color=RED, lw=2, label='proton beam on a proton at rest')
    ax.loglog(M, coll, color=BLUE, lw=2, label='two equal colliding proton beams (each)')
    ax.plot(4 * mp, 7 * mp, 'o', color=INK, ms=4)
    ax.text(2.2, 40, 'antiproton production:\nE = 7 m_p c² (6.6 GeV total,\n5.6 GeV kinetic)', fontsize=7)
    ax.set_xlabel('total final-state mass (GeV/c²)'); ax.set_ylabel('beam energy needed (GeV)')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('threshold from the invariant mass: why we build colliders', fontsize=8)
    save('FMO-4-threshold')



def _arrow(ax, x, y, dx, dy, col, lab=None, off=(0.05, 0.05), hatch=False):
    ax.annotate('', xy=(x + dx, y + dy), xytext=(x, y), arrowprops=dict(arrowstyle='-|>', color=col, lw=1.8))
    if hatch:
        mx, my = x + 0.5 * dx, y + 0.5 * dy
        nx, ny = -dy, dx
        L = np.hypot(nx, ny)
        nx, ny = 0.06 * nx / L, 0.06 * ny / L
        for k in (-0.04, 0.04):
            ax.plot([mx + k * dx - nx, mx + k * dx + nx], [my + k * dy - ny, my + k * dy + ny], color=col, lw=1)
    if lab:
        ax.text(x + dx + off[0], y + dy + off[1], lab, fontsize=8, color=col)


@fig('FBD-1-ramp')
def fbd_ramp():
    th = np.radians(25)
    f, axs = plt.subplots(1, 2, figsize=(7.6, 3.2))
    ax = axs[0]
    ax.fill([0, 3, 3], [0, 0, 3 * np.tan(th)], color='#dddddd')
    u = np.array([np.cos(th), np.sin(th)]); n = np.array([-np.sin(th), np.cos(th)])
    c0 = 1.6 * u
    corners = [c0, c0 + 0.7 * u, c0 + 0.7 * u + 0.5 * n, c0 + 0.5 * n]
    ax.fill([p[0] for p in corners], [p[1] for p in corners], color=BLUE, alpha=0.5)
    ax.text(0.45, 0.06, 'θ', fontsize=9)
    ax.set_xlim(-0.2, 3.2); ax.set_ylim(-0.2, 2.0); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('block resting on a ramp', fontsize=8)
    ax = axs[1]
    ctr = np.array([0.0, 0.0])
    sq = [ctr + a * u * 0.35 + b * n * 0.25 for a, b in [(-1, -1), (1, -1), (1, 1), (-1, 1)]]
    ax.fill([p[0] for p in sq], [p[1] for p in sq], color=BLUE, alpha=0.3)
    _arrow(ax, 0, 0, 0, -1.2, INK, 'mg', (0.05, -0.1))
    base = ctr - 0.25 * n
    _arrow(ax, base[0], base[1], 1.2 * np.cos(th) * n[0], 1.2 * np.cos(th) * n[1], RED, 'N', (-0.15, 0.05), hatch=True)
    _arrow(ax, base[0], base[1], 1.2 * np.sin(th) * u[0], 1.2 * np.sin(th) * u[1], GREEN, 'F_f', (0.05, -0.05), hatch=True)
    ax.annotate('', xy=(-1.3 + 0.5 * u[0], -1.0 + 0.5 * u[1]), xytext=(-1.3, -1.0), arrowprops=dict(arrowstyle='->', color=GREY))
    ax.annotate('', xy=(-1.3 - 0.5 * n[0] * -1, -1.0 + 0.5 * n[1]), xytext=(-1.3, -1.0), arrowprops=dict(arrowstyle='->', color=GREY))
    ax.text(-1.3 + 0.55 * u[0], -1.0 + 0.55 * u[1], 'x', fontsize=8, color=GREY)
    ax.text(-1.3 + 0.55 * n[0], -1.0 + 0.55 * n[1], 'y', fontsize=8, color=GREY)
    ax.set_xlim(-1.6, 1.4); ax.set_ylim(-1.5, 1.4); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('its free body diagram (reactions hatched)', fontsize=8)
    f.tight_layout()
    save('FBD-1-ramp')


@fig('FBD-2-incline')
def fbd_incline():
    f, axs = plt.subplots(1, 2, figsize=(7.8, 3.0))
    th = np.linspace(0, 60, 300)
    t = np.radians(th)
    ax = axs[0]
    ax.plot(th, np.cos(t), color=RED, lw=2, label='N / mg = cos θ')
    ax.plot(th, np.sin(t), color=GREEN, lw=2, label='friction needed F_f / mg = sin θ')
    ax.plot(th, 0.5 * np.cos(t), color=GREEN, lw=1.2, ls='--', label='largest static friction μ_s N, μ_s = 0.5')
    ts = np.degrees(np.arctan(0.5))
    ax.axvline(ts, color=GREY, ls=':', lw=1)
    ax.text(ts + 1, 1.08, f'slides above θ = arctan μ_s = {ts:.1f}°', fontsize=7)
    ax.set_ylim(0, 1.25)
    ax.set_xlabel('ramp angle θ (deg)'); ax.set_ylabel('force / mg')
    ax.legend(fontsize=7, frameon=False, loc='lower right')
    ax.set_title('equilibrium on a ramp', fontsize=8)
    ax = axs[1]
    mu = np.linspace(0.05, 1.5, 300)
    ax.plot(mu, np.degrees(np.arctan(mu)), color=GREEN, lw=2, label='sliding starts: tan θ = μ_s')
    for wh, col in [(0.5, RED), (1.0, ORANGE)]:
        ax.axhline(np.degrees(np.arctan(wh)), color=col, lw=1.5, ls='--', label=f'tipping starts: tan θ = w/h = {wh}')
    ax.set_xlabel('coefficient of static friction μ_s'); ax.set_ylabel('critical angle (deg)')
    ax.legend(fontsize=7, frameon=False, loc='lower right')
    ax.set_title('slide or tip? whichever angle is reached first', fontsize=8)
    f.tight_layout()
    save('FBD-2-incline')


@fig('FBD-3-ladder')
def fbd_ladder():
    f, axs = plt.subplots(1, 2, figsize=(7.8, 3.1))
    ax = axs[0]
    th = np.radians(60)
    L = 2.0
    A = np.array([0.0, 0.0]); B = np.array([L * np.cos(th), L * np.sin(th)])
    ax.plot([A[0], B[0]], [A[1], B[1]], color=ORANGE, lw=4)
    ax.plot([B[0] + 0.05] * 2, [0, 2.1], color=GREY, lw=3)
    ax.plot([-0.3, 1.4], [0, 0], color=GREY, lw=3)
    G = (A + B) / 2
    _arrow(ax, G[0], G[1], 0, -0.5, INK, 'W', (0.05, -0.05))
    _arrow(ax, A[0], A[1], 0, 0.7, RED, 'N₁', (0.05, 0), hatch=True)
    _arrow(ax, A[0], A[1], 0.5, 0, GREEN, 'F_f', (-0.1, -0.22), hatch=True)
    _arrow(ax, B[0], B[1], -0.5, 0, RED, 'N₂', (-0.25, 0.08), hatch=True)
    ax.text(0.25, 0.06, 'θ', fontsize=9)
    ax.set_xlim(-0.5, 1.6); ax.set_ylim(-0.3, 2.2); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('ladder against a smooth wall', fontsize=8)
    ax = axs[1]
    mu = np.linspace(0.1, 1.5, 300)
    ax.plot(mu, np.degrees(np.arctan(1 / (2 * mu))), color=BLUE, lw=2)
    ax.plot(0.4, np.degrees(np.arctan(1 / 0.8)), 'o', color=RED)
    ax.text(0.45, np.degrees(np.arctan(1 / 0.8)) + 2, f'μ = 0.4: θ_min = {np.degrees(np.arctan(1 / 0.8)):.0f}°', fontsize=7, color=RED)
    ax.set_xlabel('friction coefficient at the floor μ'); ax.set_ylabel('smallest safe angle θ (deg)')
    ax.set_title('torque balance about the foot: tan θ ≥ 1/(2μ)', fontsize=8)
    f.tight_layout()
    save('FBD-3-ladder')


@fig('FBD-4-polygon')
def fbd_polygon():
    P = np.array([[2.0, 0.5], [1.0, 1.5], [-0.5, 1.8], [-1.5, 0.6], [-0.8, -1.0], [0.6, -0.9]])
    f, axs = plt.subplots(1, 2, figsize=(7.8, 3.2))
    ax = axs[0]
    cols = [BLUE, ORANGE, GREEN, RED, INK, GREY]
    for k, (v, col) in enumerate(zip(P, cols)):
        _arrow(ax, 0, 0, v[0], v[1], col, f'P{k + 1}', (0.05, 0.05))
    ax.set_xlim(-2, 2.6); ax.set_ylim(-1.5, 2.3); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('six forces applied at point O', fontsize=8)
    ax = axs[1]
    pos = np.zeros(2)
    for k, (v, col) in enumerate(zip(P, cols)):
        _arrow(ax, pos[0], pos[1], v[0], v[1], col, f'P{k + 1}', (0.05, 0.05))
        pos = pos + v
    _arrow(ax, 0, 0, pos[0], pos[1], RED, 'R', (0.15, -0.6))
    ax.plot(0, 0, 'o', color=INK, ms=3); ax.text(-0.2, -0.25, 'O', fontsize=8)
    ax.set_xlim(-0.5, 3.6); ax.set_ylim(-0.6, 4.4); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title(f'force polygon: closing side R = ({pos[0]:.1f}, {pos[1]:.1f})', fontsize=8)
    f.tight_layout()
    save('FBD-4-polygon')



@fig('FNI-1-wiener')
def fni_wiener():
    rng = np.random.default_rng(4)
    D, T, n = 1.0, 1.0, 400
    t = np.linspace(0, T, n + 1)
    dt = T / n
    f, axs = plt.subplots(1, 2, figsize=(7.8, 3.0))
    for k in range(25):
        w = np.concatenate([[0], np.cumsum(rng.normal(0, np.sqrt(2 * D * dt), n))])
        axs[0].plot(t, w, lw=0.6, color=BLUE, alpha=0.5)
    axs[0].plot(t, 2 * np.sqrt(2 * D * t), color=RED, lw=1.5, ls='--', label='±2√(2Dt)')
    axs[0].plot(t, -2 * np.sqrt(2 * D * t), color=RED, lw=1.5, ls='--')
    axs[0].set_xlabel('t'); axs[0].set_ylabel('w(t)')
    axs[0].legend(fontsize=7, frameon=False, loc='upper left')
    axs[0].set_title('paths drawn from the Wiener measure (D = 1)', fontsize=8)
    N = 200000
    W = np.cumsum(rng.normal(0, np.sqrt(2 * D * dt), (N, 8)), axis=1)
    x = np.linspace(-6, 6, 300)
    for j, col in [(1, ORANGE), (3, GREEN), (7, BLUE)]:
        tt = (j + 1) * dt * 50
        Wj = np.cumsum(rng.normal(0, np.sqrt(2 * D * tt / (j + 1)), (N, j + 1)), axis=1)[:, -1]
        axs[1].hist(Wj, bins=120, range=(-6, 6), density=True, histtype='step', color=col)
        axs[1].plot(x, np.exp(-x ** 2 / (4 * D * tt)) / np.sqrt(4 * np.pi * D * tt), color=col, lw=1, ls='--', label=f't = {tt:.2f}: {j + 1} steps composed')
    axs[1].set_xlabel('w(t)'); axs[1].set_ylabel('density')
    axs[1].legend(fontsize=7, frameon=False)
    axs[1].set_title('composing Gaussian steps gives a Gaussian of variance 2Dt', fontsize=8)
    f.tight_layout()
    save('FNI-1-wiener')


@fig('FNI-2-oscillator')
def fni_oscillator():
    f, ax = plt.subplots(figsize=(6.2, 3.1))
    betaw = np.array([0.5, 1.0, 2.0, 4.0])
    Ns = np.arange(1, 65)
    cols = [BLUE, ORANGE, GREEN, RED]
    for bw, col in zip(betaw, cols):
        eps = bw / Ns
        th = np.arccosh(1 + eps ** 2 / 2)
        ZN = 1 / (2 * np.sinh(Ns * th / 2))
        Z = 1 / (2 * np.sinh(bw / 2))
        ax.plot(Ns, ZN / Z, 'o-', color=col, ms=2.5, lw=1, label=f'βħω = {bw:g}')
    ax.axhline(1, color=GREY, lw=0.8, ls=':')
    ax.set_xscale('log')
    ax.set_xlabel('number of time slices N'); ax.set_ylabel('Z_N / Z_exact')
    ax.legend(fontsize=7, frameon=False)
    ax.set_title('time-sliced path integral of the harmonic oscillator → 1/(2 sinh(βħω/2))', fontsize=8)
    save('FNI-2-oscillator')


@fig('FNI-3-field')
def fni_field():
    rng = np.random.default_rng(9)
    L, a, m = 200, 1.0, 0.25
    K = np.zeros((L, L))
    for i in range(L):
        K[i, i] = 2 / a ** 2 + m ** 2
        K[i, (i + 1) % L] = -1 / a ** 2
        K[i, (i - 1) % L] = -1 / a ** 2
    C = np.linalg.inv(K)
    Lc = np.linalg.cholesky(C)
    S = 4000
    fs = (Lc @ rng.normal(0, 1, (L, S))).T
    f_, axs = plt.subplots(1, 2, figsize=(7.8, 3.0))
    for k in range(3):
        axs[0].plot(fs[k], lw=0.8)
    axs[0].set_xlabel('lattice site x'); axs[0].set_ylabel('f(x)')
    axs[0].set_title('samples of the Gaussian measure exp(−½ f·K f), K = −∂² + m²', fontsize=8)
    r = np.arange(0, 30)
    emp = [np.mean(fs[:, 0] * fs[:, rr]) for rr in r]
    axs[1].plot(r, emp, 'o', color=BLUE, ms=3, label='⟨f(0) f(r)⟩ from the samples')
    axs[1].plot(r, C[0, r], color=RED, lw=1.5, label='K⁻¹(0; r)')
    axs[1].plot(r, np.exp(-m * r) / (2 * m), color=GREY, lw=1, ls='--', label='continuum e^(−m r)/(2m)')
    axs[1].set_xlabel('separation r'); axs[1].set_ylabel('correlation')
    axs[1].legend(fontsize=7, frameon=False)
    axs[1].set_title('the two-point function is the inverse kernel', fontsize=8)
    f_.tight_layout()
    save('FNI-3-field')



@fig('FTR-1-surface')
def ftr_surface():
    S = np.linspace(-1, 2.5, 300)
    V = np.linspace(0.3, 3, 300)
    SS, VV = np.meshgrid(S, V)
    U = VV ** (-2 / 3) * np.exp(2 * SS / 3)
    f, ax = plt.subplots(figsize=(6.0, 3.6))
    cs = ax.contour(SS, VV, U, levels=[0.5, 1, 1.5, 2, 3, 4, 6], colors=[BLUE], linewidths=1)
    ax.clabel(cs, fontsize=7, fmt='U=%g')
    s0, v0 = 1.0, 1.2
    u0 = v0 ** (-2 / 3) * np.exp(2 * s0 / 3)
    T = 2 * u0 / 3
    P = 2 * u0 / (3 * v0)
    ax.plot(s0, v0, 'o', color=RED)
    ax.annotate('', xy=(s0 + 0.5, v0), xytext=(s0, v0), arrowprops=dict(arrowstyle='->', color=RED))
    ax.annotate('', xy=(s0, v0 + 0.5), xytext=(s0, v0), arrowprops=dict(arrowstyle='->', color=GREEN))
    ax.text(s0 + 0.55, v0 + 0.05, f'∂U/∂S = T = {T:.2f}', fontsize=7, color=RED)
    ax.text(s0 + 0.05, v0 + 0.55, f'∂U/∂V = −P = −{P:.2f}', fontsize=7, color=GREEN)
    ax.set_xlabel('entropy S (units of Nk)'); ax.set_ylabel('volume V')
    ax.set_title('fundamental relation of a monatomic ideal gas, U ∝ V^(−2/3) e^(2S/3Nk)', fontsize=8)
    save('FTR-1-surface')


@fig('FTR-2-expansion')
def ftr_expansion():
    f, axs = plt.subplots(1, 2, figsize=(7.8, 3.0))
    r = np.linspace(1, 4, 200)
    axs[0].plot(r, np.log(r), color=BLUE, lw=2, label='ΔS / Nk = ln(V₂/V₁) — both processes')
    axs[0].plot(r, np.log(r), color=RED, lw=1.2, ls='--', label='∫δQ/T along the reversible isotherm')
    axs[0].plot(r, 0 * r, color=ORANGE, lw=1.5, label='∫δQ/T in free expansion (δQ = 0)')
    axs[0].plot(2, np.log(2), 'o', color=INK, ms=4)
    axs[0].text(2.05, np.log(2) - 0.15, 'doubling: ΔS = R ln 2 = 5.76 J/K per mol', fontsize=7)
    axs[0].set_xlabel('V₂ / V₁'); axs[0].set_ylabel('Nk units')
    axs[0].legend(fontsize=7, frameon=False, loc='upper left')
    axs[0].set_title('free expansion: dU = T dS − P dV still holds between end states', fontsize=8)
    N = np.logspace(0, 24, 100)
    axs[1].loglog(N, 2 / (3 * N), color=GREEN, lw=2)
    axs[1].set_xlabel('number of particles N'); axs[1].set_ylabel('(∂X/∂E) / (βX)')
    axs[1].set_title('ideal gas: the correction term is 2/(3N)', fontsize=8)
    f.tight_layout()
    save('FTR-2-expansion')


@fig('FTR-3-legendre')
def ftr_legendre():
    f, ax = plt.subplots(figsize=(5.8, 3.4))
    S = np.linspace(0.05, 3, 300)
    U = np.exp(2 * S / 3)
    ax.plot(S, U, color=BLUE, lw=2, label='U(S) at fixed V')
    s0 = 1.8
    u0 = np.exp(2 * s0 / 3)
    T = 2 * u0 / 3
    ax.plot(S, u0 + T * (S - s0), color=RED, lw=1.2, ls='--', label=f'tangent of slope T = {T:.2f}')
    ax.plot(s0, u0, 'o', color=INK, ms=4)
    F = u0 - T * s0
    ax.plot(0, F, 'o', color=GREEN, ms=5)
    ax.annotate('F = U − TS (intercept)', xy=(0, F), xytext=(0.4, F - 0.9), fontsize=7, color=GREEN, arrowprops=dict(arrowstyle='->', color=GREEN))
    ax.axvline(0, color=GREY, lw=0.6)
    ax.set_ylim(-2, 8)
    ax.set_xlabel('S'); ax.set_ylabel('U')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('Legendre transform: F(T) is the intercept of the tangent of slope T', fontsize=8)
    save('FTR-3-legendre')



# ===================================================================== Fusion power
_BH = {  # Bosch & Hale, Nucl. Fusion 32 (1992) 611: BG [sqrt keV], m_r c^2 [keV], C1..C7
    'DT':   (34.3827, 1124656, 1.17302e-9, 1.51361e-2, 7.51886e-2, 4.60643e-3, 1.35e-2, -1.0675e-4, 1.366e-5),
    'DHe3': (68.7508, 1124572, 5.51036e-10, 6.41918e-3, -2.02896e-3, -1.91080e-5, 1.35776e-4, 0, 0),
    'DDn':  (31.3970, 937814, 5.43360e-12, 5.85778e-3, 7.68222e-3, 0, -2.964e-6, 0, 0),
    'DDp':  (31.3970, 937814, 5.65718e-12, 3.41267e-3, 1.99167e-3, 0, 1.05060e-5, 0, 0),
}


def _sigv(key, T):
    """Maxwell-averaged reactivity <sigma v> in m^3/s, T in keV (valid 0.2-100 keV)."""
    BG, mr, C1, C2, C3, C4, C5, C6, C7 = _BH[key]
    th = T / (1 - T * (C2 + T * (C4 + T * C6)) / (1 + T * (C3 + T * (C5 + T * C7))))
    xi = (BG ** 2 / (4 * th)) ** (1 / 3)
    return C1 * th * np.sqrt(xi / (mr * T ** 3)) * np.exp(-3 * xi) * 1e-6


@fig('FUP-1-binding')
def fup_binding():
    A = np.arange(12, 241)
    Z = np.round(A / (1.98 + 0.0155 * A ** (2 / 3)))
    B = 15.75 * A - 17.8 * A ** (2 / 3) - 0.711 * Z * (Z - 1) / A ** (1 / 3) - 23.7 * (A - 2 * Z) ** 2 / A
    f, ax = plt.subplots(figsize=(6.2, 3.6))
    ax.plot(A, B / A, color=BLUE, lw=1.8, label='semi-empirical mass formula')
    meas = {'²H': (2, 1.112), '³H': (3, 2.827), '³He': (3, 2.573), '⁴He': (4, 7.074), '⁶Li': (6, 5.332),
            '⁷Li': (7, 5.606), '⁹Be': (9, 6.463), '¹²C': (12, 7.680), '¹⁶O': (16, 7.976),
            '⁵⁶Fe': (56, 8.790), '²³⁵U': (235, 7.591)}
    for k, (a, b) in meas.items():
        ax.plot(a, b, 'o', color=RED, ms=4)
        ax.text(a * 1.07, b - 0.05 if k not in ('³He', '⁵⁶Fe') else b + 0.25, k, fontsize=8, va='top')
    ax.annotate('', xy=(4, 7.074), xytext=(2.6, 2.0), arrowprops=dict(arrowstyle='->', color=GREEN, lw=1.6))
    ax.text(1.25, 4.6, 'fusion\nreleases\nenergy', color=GREEN, fontsize=8)
    ax.annotate('', xy=(110, 8.55), xytext=(235, 7.75), arrowprops=dict(arrowstyle='->', color=ORANGE, lw=1.6))
    ax.text(140, 8.95, 'fission releases energy', color=ORANGE, fontsize=8)
    ax.set_xscale('log'); ax.set_xlim(1, 300); ax.set_ylim(0, 9.6)
    ax.set_xlabel('mass number A'); ax.set_ylabel('binding energy per nucleon (MeV)')
    ax.plot([], [], 'o', color=RED, ms=4, label='measured')
    ax.legend(fontsize=8, frameon=False, loc='lower right')
    save('FUP-1-binding')


@fig('FUP-2-reactivity')
def fup_reactivity():
    T = np.logspace(np.log10(0.5), 2, 300)
    f, ax = plt.subplots(figsize=(6.0, 3.7))
    ax.loglog(T, _sigv('DT', T), color=RED, lw=2, label='D + T → ⁴He + n')
    ax.loglog(T, _sigv('DDn', T) + _sigv('DDp', T), color=BLUE, lw=2, label='D + D (both branches)')
    ax.loglog(T, _sigv('DHe3', T), color=GREEN, lw=2, label='D + ³He → ⁴He + p')
    i = np.argmax(_sigv('DT', T))
    ax.plot(T[i], _sigv('DT', T)[i], 'o', color=RED, ms=4)
    ax.text(T[i] * 0.55, _sigv('DT', T)[i] * 1.6, f'peak ≈ {_sigv("DT", T)[i]:.1e} m³/s at {T[i]:.0f} keV', fontsize=7)
    ax.axvspan(10, 20, color=GREY, alpha=0.15)
    ax.text(10.5, 2e-26, 'reactor\nwindow', fontsize=7, color=INK)
    ax.set_ylim(1e-26, 3e-21)
    ax.set_xlabel('ion temperature T (keV)   [1 keV ≈ 11.6 MK]'); ax.set_ylabel('⟨σv⟩ (m³/s)')
    ax.legend(fontsize=8, frameon=False, loc='lower right')
    save('FUP-2-reactivity')


@fig('FUP-3-lawson')
def fup_lawson():
    T = np.logspace(np.log10(3), 2, 300)
    req = 12 * T ** 2 / (_sigv('DT', T) * 3.5e3)
    f, ax = plt.subplots(figsize=(6.0, 3.6))
    ax.loglog(T, req, color=BLUE, lw=2)
    ax.fill_between(T, req, 1e25, color=GREEN, alpha=0.12)
    i = np.argmin(req)
    ax.plot(T[i], req[i], 'o', color=RED, ms=5)
    ax.text(T[i] * 1.1, req[i] * 0.45, f'minimum ≈ {req[i]:.1e} keV·s/m³ at T ≈ {T[i]:.0f} keV', fontsize=8, color=RED)
    ax.text(20, 3e23, 'ignition (self-heating)', color=GREEN, fontsize=9)
    ax.text(4, 1.5e21, 'no ignition', color=INK, fontsize=9)
    ax.set_ylim(1e21, 1e25)
    ax.set_xlabel('temperature T (keV)'); ax.set_ylabel('n T τ_E  (keV·s/m³)')
    ax.set_title('D–T ignition: n T τ_E ≥ 12 T² / (⟨σv⟩ E_α),  E_α = 3.5 MeV', fontsize=9)
    save('FUP-3-lawson')


@fig('FUP-4-gain')
def fup_gain():
    f, axs = plt.subplots(1, 2, figsize=(8.0, 3.3), gridspec_kw={'width_ratios': [1.5, 1]})
    Q = np.logspace(-1, 2.3, 300)
    for (ee, eh), col in zip([(0.45, 0.8), (0.4, 0.5), (0.3, 0.1)], [GREEN, BLUE, RED]):
        axs[0].loglog(Q, ee * eh * (Q + 1), color=col, lw=2, label=f'η_e = {ee}, η_h = {eh}')
        q1 = 1 / (ee * eh) - 1
        axs[0].plot(q1, 1, 'o', color=col, ms=4)
    axs[0].axhline(1, color=GREY, ls='--', lw=1)
    axs[0].text(0.12, 1.15, 'Q_E = 1: plant breaks even', fontsize=7)
    axs[0].set_xlabel('plasma gain Q'); axs[0].set_ylabel('engineering gain Q_E')
    axs[0].set_title('Q_E = η_e η_h (Q + 1)', fontsize=9)
    axs[0].legend(fontsize=7, frameon=False, loc='upper left')
    lab = ['laser on\ntarget', 'fusion\nyield', 'grid energy\nfor lasers']
    val = [2.05, 3.15, 300]
    axs[1].bar(lab, val, color=[BLUE, RED, GREY])
    axs[1].set_yscale('log'); axs[1].set_ylim(1, 1000)
    for i, v in enumerate(val):
        axs[1].text(i, v * 1.25, f'{v:g} MJ', ha='center', fontsize=8)
    axs[1].set_ylabel('energy (MJ)')
    axs[1].set_title('NIF, 5 Dec 2022: target gain 1.5', fontsize=9)
    axs[1].tick_params(axis='x', labelsize=8)
    f.tight_layout()
    save('FUP-4-gain')


@fig('FUP-5-fuels')
def fup_fuels():
    f, axs = plt.subplots(1, 2, figsize=(8.0, 3.2))
    fuels = ['D–T', 'D–D', 'D–³He', 'p–¹¹B']
    frac = [14.07 / 17.59, 2.45 / (3.27 + 4.03), 0, 0]
    b = axs[0].bar(fuels, frac, color=[RED, BLUE, GREEN, ORANGE])
    for i, v in enumerate(frac):
        axs[0].text(i, v + 0.02, f'{100 * v:.0f}%', ha='center', fontsize=8)
    axs[0].set_ylim(0, 1); axs[0].set_ylabel('fraction of energy in neutrons')
    axs[0].set_title('primary reactions only', fontsize=9)
    t = np.linspace(0, 40, 300)
    axs[1].plot(t, 100 * 0.5 ** (t / 12.32), color=BLUE, lw=2)
    for y in (12.32, 24.64):
        axs[1].plot(y, 100 * 0.5 ** (y / 12.32), 'o', color=RED, ms=4)
        axs[1].text(y + 0.8, 100 * 0.5 ** (y / 12.32) + 3, f'{100 * 0.5 ** (y / 12.32):.0f}% after {y:g} y', fontsize=7)
    axs[1].text(16, 80, 'loss ≈ 5.5% per year', fontsize=8, color=RED)
    axs[1].set_xlabel('years'); axs[1].set_ylabel('tritium remaining (%)')
    axs[1].set_title('tritium half-life 12.32 y', fontsize=9)
    f.tight_layout()
    save('FUP-5-fuels')



# ===================================================================== Gas laws
# Boyle 1662, "A Defence of the Doctrine Touching the Spring and Weight of the Air":
# length of the trapped air column (quarter-inches) and total pressure (inches of mercury).
_BOYLE = [(48, 29 + 2 / 16), (46, 30 + 9 / 16), (44, 31 + 15 / 16), (42, 33 + 8 / 16), (40, 35 + 5 / 16),
          (38, 37), (36, 39 + 5 / 16), (34, 41 + 10 / 16), (32, 44 + 3 / 16), (30, 47 + 1 / 16),
          (28, 50 + 5 / 16), (26, 54 + 5 / 16), (24, 58 + 13 / 16), (23, 61 + 5 / 16), (22, 64 + 1 / 16),
          (21, 67 + 1 / 16), (20, 70 + 11 / 16), (19, 74 + 2 / 16), (18, 77 + 14 / 16), (16, 87 + 14 / 16),
          (14, 100 + 7 / 16), (12, 117 + 9 / 16)]


@fig('GSL-1-boyle')
def gsl_boyle():
    V = np.array([v for v, _ in _BOYLE]); P = np.array([p for _, p in _BOYLE])
    k = np.mean(P * V)
    f, axs = plt.subplots(1, 2, figsize=(8.0, 3.3))
    vv = np.linspace(10, 50, 200)
    axs[0].plot(vv, k / vv, color=BLUE, lw=1.6, label=f'P = {k:.0f} / V')
    axs[0].errorbar(V, P, yerr=1 / 16, fmt='o', color=RED, ms=3.5, label='Boyle 1662')
    axs[0].set_xlabel('air column (quarter-inches)  ∝ V'); axs[0].set_ylabel('total pressure (inches Hg)')
    axs[0].legend(fontsize=8, frameon=False)
    axs[1].plot(V, P * V, 'o', color=RED, ms=3.5)
    axs[1].axhline(k, color=BLUE, lw=1.2)
    axs[1].fill_between([10, 50], k * 0.992, k * 1.008, color=BLUE, alpha=0.12)
    axs[1].set_ylim(1380, 1430); axs[1].set_xlim(10, 50)
    axs[1].text(12, 1424, f'mean PV = {k:.0f};  all points within ±0.8%', fontsize=8)
    axs[1].set_xlabel('air column (quarter-inches)'); axs[1].set_ylabel('P × V')
    f.tight_layout()
    save('GSL-1-boyle')


@fig('GSL-2-charles')
def gsl_charles():
    f, ax = plt.subplots(figsize=(6.2, 3.5))
    t = np.linspace(-300, 150, 300)
    for V0, col in zip([1.0, 0.7, 0.4], [BLUE, GREEN, ORANGE]):
        meas = np.linspace(-50, 120, 50)
        ax.plot(meas, V0 * (1 + meas / 273.15), color=col, lw=2.2)
        ax.plot(t, V0 * (1 + t / 273.15), color=col, lw=0.9, ls='--')
    ax.plot(-273.15, 0, 'o', color=RED)
    ax.text(-255, -0.08, 'all lines meet at −273.15 °C = 0 K', color=RED, fontsize=8)
    ax.plot(t, 1 + t / 266.66, color=INK, lw=0.9, ls='-.')
    ax.plot(-266.66, 0, 'x', color=INK)
    ax.text(-200, 1.2, 'Gay-Lussac 1802 (dash-dot):\nα = 1/266.66 per °C → zero at −266.66 °C', color=INK, fontsize=7)
    ax.axhline(0, color=INK, lw=0.6); ax.set_ylim(-0.15, 1.6); ax.set_xlim(-300, 150)
    ax.set_xlabel('temperature t (°C)'); ax.set_ylabel('volume (top line: V(0 °C) = 1)')
    ax.set_title('Charles: V ∝ T at constant P (solid: measurable gas; dashed: extrapolation)', fontsize=8)
    save('GSL-2-charles')


@fig('GSL-3-combined')
def gsl_combined():
    f, ax = plt.subplots(figsize=(5.8, 3.6))
    V = np.linspace(0.5, 3.4, 300)
    for T, col in [(300, BLUE), (450, RED)]:
        ax.plot(V, T / 300 / V, color=col, lw=1.2, label=f'isotherm T = {T} K')
    P1, V1, P2 = 1.0, 1.0, 0.6
    Vx = V1 * P1 / P2
    V2 = Vx * 450 / 300
    vv = np.linspace(V1, Vx, 50); ax.plot(vv, 1 / vv, color=GREEN, lw=4, alpha=0.6)
    ax.plot([Vx, V2], [P2, P2], color=ORANGE, lw=4, alpha=0.7)
    for (x, y, l, dx, dy) in [(V1, P1, '1: (P₁, V₁, T₁)', 0.06, 0.08), (Vx, P2, 'x: (P₂, Vₓ, T₁)', -0.35, -0.2),
                              (V2, P2, '2: (P₂, V₂, T₂)', 0.05, -0.17)]:
        ax.plot(x, y, 'o', color=INK, ms=4); ax.text(x + dx, y + dy, l, fontsize=8)
    ax.text(0.55, 0.45, 'Boyle (T₁ fixed):\nP₁V₁ = P₂Vₓ', color=GREEN, fontsize=8)
    ax.text(1.8, 0.66, 'Charles (P₂ fixed):\nVₓ/T₁ = V₂/T₂', color=ORANGE, fontsize=8)
    ax.set_xlabel('V'); ax.set_ylabel('P'); ax.set_ylim(0, 2.2)
    ax.legend(fontsize=8, frameon=False, loc='upper right')
    ax.set_title('combined law from a two-step path: P₁V₁/T₁ = P₂V₂/T₂', fontsize=9)
    save('GSL-3-combined')


@fig('GSL-4-vdw')
def gsl_vdw():
    a, b, R = 0.3640, 4.267e-5, 8.314462618
    Tc, Pc, Vc = 8 * a / (27 * R * b), a / (27 * b * b), 3 * b
    f, ax = plt.subplots(figsize=(6.0, 3.8))
    v = np.linspace(1.6 * b, 12 * b, 600)
    for T, col in [(0.9 * Tc, BLUE), (Tc, RED), (1.1 * Tc, GREEN), (1.3 * Tc, ORANGE)]:
        p = R * T / (v - b) - a / v ** 2
        ax.plot(v * 1e6, p / 1e6, color=col, lw=1.6, label=f'T = {T:.0f} K')
        ax.plot(v * 1e6, R * T / v / 1e6, color=col, lw=0.8, ls=':')
    ax.plot(Vc * 1e6, Pc / 1e6, 'o', color=RED)
    ax.text(Vc * 1e6 + 10, Pc / 1e6 + 0.5, f'critical point\n{Tc:.0f} K, {Pc / 1e6:.2f} MPa', fontsize=8, color=RED)
    ax.set_ylim(0, 14); ax.set_xlim(60, 500)
    ax.set_xlabel('molar volume v (cm³/mol)'); ax.set_ylabel('pressure (MPa)')
    ax.set_title('CO₂: van der Waals (solid) vs ideal gas (dotted)', fontsize=9)
    ax.legend(fontsize=7, frameon=False)
    save('GSL-4-vdw')



# ===================================================================== General covariance
@fig('GCV-1-polar')
def gcv_polar():
    t = np.linspace(-3, 3, 400)
    x, y = t, 0 * t + 1.0
    r, th = np.hypot(x, y), np.arctan2(y, x)
    f, axs = plt.subplots(1, 3, figsize=(9.6, 3.0))
    axs[0].plot(x, y, color=BLUE, lw=2)
    for tt in (-2, 0, 2):
        axs[0].plot(tt, 1, 'o', color=RED, ms=4)
    axs[0].plot(0, 0, '+', color=INK)
    axs[0].set_xlim(-3.2, 3.2); axs[0].set_ylim(-0.5, 2); axs[0].set_aspect('equal')
    axs[0].set_title('free particle: ẍ = ÿ = 0', fontsize=9); axs[0].set_xlabel('x'); axs[0].set_ylabel('y')
    axs[1].plot(t, r, color=GREEN, lw=2, label='r(t)')
    axs[1].plot(t, th, color=ORANGE, lw=2, label='θ(t)')
    axs[1].set_xlabel('t'); axs[1].legend(fontsize=8, frameon=False)
    axs[1].set_title('same motion in polar coordinates', fontsize=9)
    rd = np.gradient(r, t); rdd = np.gradient(rd, t); thd = np.gradient(th, t)
    axs[2].plot(t, rdd, color=GREEN, lw=2, label='r̈  (≠ 0)')
    axs[2].plot(t, r * thd ** 2, color=RED, lw=1.5, ls='--', label='r θ̇²')
    axs[2].plot(t, rdd - r * thd ** 2, color=INK, lw=1, label='r̈ − r θ̇²  (= 0)')
    axs[2].set_xlabel('t'); axs[2].legend(fontsize=7, frameon=False)
    axs[2].set_title('naive "r̈ = 0" fails; covariant form holds', fontsize=9)
    f.tight_layout()
    save('GCV-1-polar')


@fig('GCV-2-basis')
def gcv_basis():
    ax = blank(5.0, 4.4)
    for rr in (0.5, 1.0, 1.5, 2.0):
        ax.add_patch(Circle((0, 0), rr, fill=False, ec=GREY, lw=0.7))
    for a in np.linspace(0, 2 * np.pi, 12, endpoint=False):
        ax.plot([0, 2.1 * np.cos(a)], [0, 2.1 * np.sin(a)], color=GREY, lw=0.7)
    for (rr, a) in [(1.0, 0.3), (1.5, 1.9)]:
        P = np.array([rr * np.cos(a), rr * np.sin(a)])
        er = np.array([np.cos(a), np.sin(a)]) * 0.45
        eth = np.array([-np.sin(a), np.cos(a)]) * rr * 0.45
        arrow(ax, P, P + er, c=BLUE, lw=2)
        arrow(ax, P, P + eth, c=RED, lw=2)
        ax.plot(*P, 'o', color=INK, ms=3)
        ax.text(*(P + er * 1.15), 'e_r', color=BLUE, fontsize=9)
        ax.text(*(P + eth * 1.1), 'e_θ', color=RED, fontsize=9)
    ax.text(-2.2, -2.45, 'e_r keeps unit length but turns; e_θ = r × (unit vector) grows with r.\n'
            'Hence ∂e_r/∂θ = e_θ / r,  ∂e_θ/∂θ = −r e_r: the Christoffel symbols.', fontsize=8)
    ax.set_xlim(-2.3, 2.3); ax.set_ylim(-2.6, 2.3)
    save('GCV-2-basis')


@fig('GCV-3-hole')
def gcv_hole():
    f, axs = plt.subplots(1, 2, figsize=(8.0, 3.6))
    u = np.linspace(-2, 2, 9)
    def warp(X, Y):
        b = np.exp(-(X ** 2 + Y ** 2) / 0.5)
        return X + 0.35 * b * Y, Y - 0.35 * b * X
    s = np.linspace(-2, 2, 200)
    for k, ax in enumerate(axs):
        for c0 in u:
            X, Y = s, 0 * s + c0
            if k: X, Y = warp(X, Y)
            ax.plot(X, Y, color=BLUE, lw=0.9)
            X, Y = 0 * s + c0, s
            if k: X, Y = warp(X, Y)
            ax.plot(X, Y, color=BLUE, lw=0.9)
        ax.add_patch(Circle((0, 0), 1.0, fill=True, fc=ORANGE, alpha=0.12, ec=ORANGE, lw=1.5, ls='--'))
        ax.set_aspect('equal'); ax.axis('off')
        ax.set_title(['solution g', 'φ*g: same outside the hole, different inside'][k], fontsize=9)
        ax.text(0.65, -1.25, 'hole', color=ORANGE, fontsize=9)
    save('GCV-3-hole')



# ===================================================================== Generator (mathematics)
@fig('GEN-1-roots')
def gen_roots():
    from math import gcd
    n = 12
    f, axs = plt.subplots(1, 2, figsize=(8.0, 4.0))
    z = np.exp(2j * np.pi * np.arange(n) / n)
    for ax, k in zip(axs, (5, 4)):
        ax.add_patch(Circle((0, 0), 1, fill=False, ec=GREY, lw=0.7))
        for j in range(n):
            col = GREEN if gcd(j, n) == 1 else GREY
            ax.plot(z[j].real, z[j].imag, 'o', color=col, ms=7 if gcd(j, n) == 1 else 5)
            ax.text(1.17 * z[j].real, 1.17 * z[j].imag, str(j), ha='center', va='center', fontsize=8)
        path = [(k * m) % n for m in range(n + 1)]
        reached = sorted(set(path))
        for a, b in zip(path[:-1], path[1:]):
            if a == b: break
            arrow(ax, (0.92 * z[a].real, 0.92 * z[a].imag), (0.92 * z[b].real, 0.92 * z[b].imag), c=BLUE, lw=1, ms=8)
        ax.set_aspect('equal'); ax.axis('off'); ax.set_xlim(-1.4, 1.4); ax.set_ylim(-1.5, 1.4)
        ax.set_title(f'powers of ω^{k}: reaches {len(reached)} of 12' + (' → generator' if len(reached) == n else ''), fontsize=9)
    axs[1].text(-1.35, -1.45, 'green: the φ(12) = 4 generators ω^1, ω^5, ω^7, ω^11 (gcd(k,12) = 1)', fontsize=8, color=GREEN)
    save('GEN-1-roots')


@fig('GEN-2-rotation')
def gen_rotation():
    th = 2.0
    J = np.array([[0, -1], [1, 0]])
    v0 = np.array([1.0, 0.0])
    f, ax = plt.subplots(figsize=(5.4, 4.2))
    ax.add_patch(Circle((0, 0), 1, fill=False, ec=GREY, lw=0.7, ls='--'))
    term = v0.copy(); S = v0.copy(); pts = [S.copy()]
    for k in range(1, 13):
        term = th / k * (J @ term)
        S = S + term
        pts.append(S.copy())
    pts = np.array(pts)
    ax.plot(pts[:, 0], pts[:, 1], '-o', color=BLUE, ms=3, lw=1)
    for k in (0, 1, 2, 3):
        ax.text(pts[k, 0] + 0.06, pts[k, 1] + 0.04, f'N={k}', fontsize=7, color=BLUE)
    exact = np.array([np.cos(th), np.sin(th)])
    ax.plot(*exact, '*', color=RED, ms=12)
    ax.annotate('limit: exp(θJ)·e₁ = (cos θ, sin θ)', xy=exact, xytext=(-1.95, -0.75), color=RED, fontsize=8,
                arrowprops=dict(arrowstyle='->', color=RED, lw=0.8))
    ax.set_aspect('equal'); ax.set_xlim(-2.0, 1.6); ax.set_ylim(-1.2, 2.4)
    ax.axhline(0, color=GREY, lw=0.5); ax.axvline(0, color=GREY, lw=0.5)
    ax.set_title('partial sums Σ (θJ)ⁿ/n! · e₁ of the rotation generator, θ = 2', fontsize=9)
    save('GEN-2-rotation')


@fig('GEN-3-translation')
def gen_translation():
    from math import factorial
    x = np.linspace(-4, 4, 400)
    a = 1.5
    f, ax = plt.subplots(figsize=(6.2, 3.5))
    ax.plot(x, np.sin(x), color=GREY, lw=1.5, label='f(x) = sin x')
    ax.plot(x, np.sin(x + a), color=RED, lw=2.5, label='f(x + a), a = 1.5')
    ders = [np.sin, np.cos, lambda t: -np.sin(t), lambda t: -np.cos(t)]
    for N, col in [(1, ORANGE), (3, GREEN), (7, BLUE)]:
        S = sum(a ** n / factorial(n) * ders[n % 4](x) for n in range(N + 1))
        ax.plot(x, S, color=col, lw=1.2, ls='--', label=f'Σ_(n≤{N}) aⁿ/n! · dⁿf/dxⁿ')
    ax.set_ylim(-2.2, 2.6); ax.set_xlabel('x')
    ax.legend(fontsize=7, frameon=False, loc='upper left', ncol=2)
    ax.set_title('momentum generates translations: exp(a d/dx) f(x) = f(x + a)', fontsize=9)
    save('GEN-3-translation')



# ===================================================================== Geodesics in general relativity
def _rk4_orbit(f, y0, x):
    y = np.array(y0, float); out = [y.copy()]
    for i in range(len(x) - 1):
        h = x[i + 1] - x[i]
        k1 = f(x[i], y); k2 = f(x[i] + h / 2, y + h / 2 * k1)
        k3 = f(x[i] + h / 2, y + h / 2 * k2); k4 = f(x[i] + h, y + h * k3)
        y = y + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4); out.append(y.copy())
    return np.array(out)


@fig('GGR-1-precession')
def ggr_precession():
    M = 1.0
    rp, ra = 10.0, 30.0
    u1, u2 = 1 / ra, 1 / rp
    L2n = 2 * M * rp * ra / (rp + ra)                       # Newton: same turning points
    L2g = 1 / ((u1 + u2) / (2 * M) - (u1 ** 2 + u1 * u2 + u2 ** 2))   # Schwarzschild: same turning points
    phi = np.linspace(0, 6 * np.pi, 12000)
    newt = _rk4_orbit(lambda x, y: np.array([y[1], M / L2n - y[0]]), [u2, 0], phi)
    gr = _rk4_orbit(lambda x, y: np.array([y[1], M / L2g - y[0] + 3 * M * y[0] ** 2]), [u2, 0], phi)
    du = gr[:, 1]
    k = np.where((du[:-1] < 0) & (du[1:] >= 0))[0]           # u minima = apastra
    k2 = np.where((du[:-1] > 0) & (du[1:] <= 0) & (np.arange(len(du) - 1) > 10))[0]
    adv = np.degrees(phi[k2[0]] - 2 * np.pi) if len(k2) else float('nan')
    f, ax = plt.subplots(figsize=(5.4, 4.6))
    for sol, col, lab, lw in [(newt, GREY, 'Newton: closed ellipse', 1.4), (gr, BLUE, 'Schwarzschild geodesic', 1.1)]:
        r = 1 / sol[:, 0]
        ax.plot(r * np.cos(phi), r * np.sin(phi), color=col, lw=lw, label=lab)
    ax.plot(0, 0, 'o', color=ORANGE, ms=8)
    ax.set_title(f'same r_p = 10M, r_a = 30M: the perihelion advances ≈ {adv:.0f}° per orbit\n'
                 f'(weak-field formula 6πM/[a(1−e²)] = {np.degrees(6 * np.pi / 15):.0f}°; Mercury: 0.10″ per orbit)', fontsize=8)
    ax.set_aspect('equal'); ax.legend(fontsize=8, frameon=False, loc='lower left')
    ax.set_xlabel('x / M'); ax.set_ylabel('y / M')
    save('GGR-1-precession')


@fig('GGR-2-potential')
def ggr_potential():
    r = np.linspace(2.05, 40, 800)
    f, ax = plt.subplots(figsize=(6.0, 3.6))
    for L, col in [(3.0, GREY), (np.sqrt(12), RED), (4.0, BLUE), (4.5, GREEN)]:
        V = (1 - 2 / r) * (1 + L ** 2 / r ** 2)
        ax.plot(r, V, color=col, lw=1.6, label=f'L = {L:.2f} M')
    ax.axvline(6, color=RED, lw=0.8, ls=':')
    ax.text(6.3, 0.83, 'ISCO, r = 6M', color=RED, fontsize=8)
    ax.axhline(1, color=INK, lw=0.6)
    ax.set_ylim(0.8, 1.15); ax.set_xlim(2, 40)
    ax.set_xlabel('r / M'); ax.set_ylabel('V_eff = (1 − 2M/r)(1 + L²/r²)')
    ax.set_title('timelike geodesics in Schwarzschild: E² = ṙ² + V_eff', fontsize=9)
    ax.legend(fontsize=8, frameon=False)
    save('GGR-2-potential')


@fig('GGR-3-twins')
def ggr_twins():
    f, ax = plt.subplots(figsize=(4.6, 4.4))
    T, v = 10.0, 0.6
    ax.plot([0, 0], [0, T], color=BLUE, lw=2.5, label=f'geodesic (inertial): τ = {T:.0f}')
    ax.plot([0, v * T / 2, 0], [0, T / 2, T], color=RED, lw=2.5,
            label=f'v = 0.6 out and back: τ = {T * np.sqrt(1 - v ** 2):.0f}')
    vv = np.linspace(-0.99, 0.99, 7)
    ax.fill_between([-1, 6], [-1, 6], [1, -6], color=GREY, alpha=0.0)
    for x0 in (0,):
        ax.plot([0, 5], [0, 5], color=GREY, lw=0.6, ls='--'); ax.plot([0, -5], [0, 5], color=GREY, lw=0.6, ls='--')
    ax.plot([0, 0], [0, 0], 'o', color=INK); ax.plot([0], [T], 'o', color=INK)
    ax.text(0.15, -0.6, 'A', fontsize=9); ax.text(0.15, T + 0.2, 'B', fontsize=9)
    ax.set_xlim(-3, 6); ax.set_ylim(-1, 11.5); ax.set_aspect('equal')
    ax.set_xlabel('x (light-years)'); ax.set_ylabel('t (years)')
    ax.legend(fontsize=7, frameon=False, loc='upper center', bbox_to_anchor=(0.5, -0.14))
    ax.set_title('the timelike geodesic has the longest proper time', fontsize=9)
    save('GGR-3-twins')


@fig('GGR-4-light')
def ggr_light():
    M = 1.0
    f, ax = plt.subplots(figsize=(6.4, 4.4))
    for b, col in [(6.0, RED), (8.0, ORANGE), (12.0, GREEN), (20.0, BLUE)]:
        phi = np.linspace(0, np.pi + 1.2, 8000)
        sol = _rk4_orbit(lambda x, y: np.array([y[1], -y[0] + 3 * M * y[0] ** 2]), [0.0, 1 / b], phi)
        u = sol[:, 0]
        ok = np.argmax(u < 0) if np.any(u < 0) else len(u)
        u, ph = u[1:ok], phi[1:ok]
        r = 1 / u
        x, y = -r * np.cos(ph), r * np.sin(ph)
        sel = (np.abs(x) < 60) & (y > -20)
        ax.plot(x[sel], y[sel], color=col, lw=1.4, label=f'b = {b:.0f}M: δ ≈ {np.degrees(4 * M / b):.0f}° (4M/b)')
        ax.plot([-60, 60], [b, b], color=col, lw=0.5, ls=':')
    ax.add_patch(Circle((0, 0), 2 * M, color=INK))
    ax.add_patch(Circle((0, 0), 3 * M, fill=False, ec=GREY, ls='--'))
    ax.set_xlim(-60, 60); ax.set_ylim(-20, 28); ax.set_aspect('equal')
    ax.set_xlabel('x / M'); ax.set_ylabel('y / M')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('null geodesics past a mass M (photon sphere r = 3M dashed)', fontsize=9)
    save('GGR-4-light')



# ===================================================================== Geophysical survey (archaeology)
@fig('GSV-1-wenner')
def gsv_wenner():
    f, ax = plt.subplots(figsize=(6.6, 3.4))
    a = 1.0
    xs = {'C1': -1.5 * a, 'P1': -0.5 * a, 'P2': 0.5 * a, 'C2': 1.5 * a}
    X, Z = np.meshgrid(np.linspace(-3, 3, 400), np.linspace(-2.2, 0, 200))
    V = 1 / np.hypot(X - xs['C1'], Z) - 1 / np.hypot(X - xs['C2'], Z)
    ax.contour(X, Z, V, levels=[l for l in np.linspace(-4, 4, 17) if abs(l) > 1e-9], colors=[BLUE], linewidths=0.7, linestyles='solid')
    # current lines: stream function of a source/sink pair in the half-space
    psi = np.arctan2(-Z, X - xs['C2']) - np.arctan2(-Z, X - xs['C1'])
    ax.contour(X, Z, psi, levels=np.linspace(0.2, 3.0, 9), colors=[RED], linewidths=0.8, linestyles='--')
    ax.axhline(0, color=INK, lw=1.5)
    for k, x in xs.items():
        ax.plot([x, x], [0, 0.25], color=INK, lw=2)
        ax.text(x, 0.32, k, ha='center', fontsize=9)
    for i in range(3):
        ax.annotate('', xy=(xs[list(xs)[i + 1]], -0.08), xytext=(xs[list(xs)[i]], -0.08),
                    arrowprops=dict(arrowstyle='<->', color=GREY, lw=0.8))
        ax.text((xs[list(xs)[i]] + xs[list(xs)[i + 1]]) / 2, -0.25, 'a', ha='center', fontsize=8, color=GREY)
    ax.set_xlim(-3, 3); ax.set_ylim(-2.2, 0.85); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('Wenner array: current lines (dashed) and equipotentials;  ρ_a = 2π a V / I', fontsize=9)
    save('GSV-1-wenner')


@fig('GSV-2-magnetic')
def gsv_magnetic():
    mu0_4pi = 1e-7
    inc = np.radians(65)
    t_hat = np.array([np.cos(inc), -np.sin(inc)])          # (north, down) components of the field direction
    x = np.linspace(-6, 6, 600)                             # m along a south-north line
    def total_field(h, d=1.0, m=1.0):
        rx, rz = x - 0, -(d + h)                            # from dipole to sensor (z up)
        r = np.hypot(rx, rz)
        rh = np.stack([rx / r, rz / r])
        mvec = m * np.array([np.cos(inc), -np.sin(inc)])     # induced moment along the field
        B = mu0_4pi * (3 * (mvec @ rh) * rh - mvec[:, None]) / r ** 3
        return 1e9 * (B[0] * t_hat[0] + B[1] * t_hat[1])   # nT along the field
    regional = 3.0 * x                                      # 3 nT/m geological trend
    f, axs = plt.subplots(1, 2, figsize=(8.4, 3.2))
    for h, col in [(0.3, BLUE), (1.3, ORANGE)]:
        axs[0].plot(x, total_field(h) + regional, color=col, lw=1.6, label=f'sensor {h} m above ground')
    axs[0].set_xlabel('distance along a south → north line (m)'); axs[0].set_ylabel('total-field anomaly (nT)')
    axs[0].legend(fontsize=7, frameon=False); axs[0].set_title('total field: anomaly + regional trend', fontsize=9)
    axs[1].plot(x, total_field(0.3) - total_field(1.3), color=GREEN, lw=2)
    axs[1].axhline(0, color=GREY, lw=0.6)
    axs[1].set_xlabel('distance (m)'); axs[1].set_ylabel('lower − upper sensor (nT)')
    axs[1].set_title('gradiometer: regional trend cancels', fontsize=9)
    f.suptitle('buried fired-clay hearth: m = 1 A·m², 1 m deep, field inclination 65°', fontsize=9)
    f.tight_layout()
    save('GSV-2-magnetic')


@fig('GSV-3-gpr')
def gsv_gpr():
    f, axs = plt.subplots(1, 2, figsize=(8.4, 3.4))
    v = 0.1                                                 # m/ns, eps_r = 9
    x = np.linspace(-3, 3, 300)
    t = np.linspace(0, 60, 400)
    Xg, Tg = np.meshgrid(x, t)
    img = np.zeros_like(Xg)
    for x0, d in [(-1.2, 0.8), (1.5, 1.6)]:
        tt = 2 * np.hypot(Xg - x0, d) / v
        img += np.exp(-((Tg - tt) / 1.2) ** 2) * np.cos(2 * np.pi * (Tg - tt) / 3) * np.exp(-0.02 * tt)
    img += 0.8 * np.exp(-((Tg - 2 * 2.6 / v) / 1.2) ** 2) * np.cos(2 * np.pi * (Tg - 2 * 2.6 / v) / 3)
    axs[0].imshow(img, extent=[-3, 3, 60, 0], aspect='auto', cmap='gray')
    axs[0].set_xlabel('position (m)'); axs[0].set_ylabel('two-way time (ns)')
    axs[0].set_title('radargram: buried objects make hyperbolas', fontsize=9)
    sec = axs[0].secondary_yaxis('right', functions=(lambda tt: tt * v / 2, lambda dd: 2 * dd / v))
    sec.set_ylabel('depth for v = 0.1 m/ns (m)')
    sig = np.logspace(-4, -0.5, 200)
    for er, col in [(4, ORANGE), (9, BLUE), (25, GREEN)]:
        alpha = sig / 2 * 376.73 / np.sqrt(er)               # low-loss attenuation, Np/m
        axs[1].loglog(sig, 1 / alpha, color=col, lw=2, label=f'ε_r = {er}')
    axs[1].axvspan(1e-4, 1e-3, color=GREY, alpha=0.15); axs[1].text(1.2e-4, 0.03, 'dry sand', fontsize=7)
    axs[1].axvspan(3e-2, 3e-1, color=RED, alpha=0.08); axs[1].text(3.5e-2, 0.03, 'wet clay', fontsize=7)
    axs[1].set_xlabel('conductivity σ (S/m)'); axs[1].set_ylabel('1/e amplitude depth (m)')
    axs[1].set_title('why clay blinds GPR: δ = 2√ε / (σ Z₀)', fontsize=9)
    axs[1].legend(fontsize=7, frameon=False)
    f.tight_layout()
    save('GSV-3-gpr')



# ===================================================================== Gradient-index optics
def _ray_trace(n, grad, r0, d0, ds, steps, stop=None):
    """Integrate d/ds(n dr/ds) = grad n with r, p = n dr/ds (2-D)."""
    r = np.array(r0, float); p = n(r) * np.array(d0, float) / np.linalg.norm(d0)
    out = [r.copy()]
    f = lambda r, p: (p / n(r), grad(r))
    for _ in range(steps):
        k1 = f(r, p); k2 = f(r + ds / 2 * k1[0], p + ds / 2 * k1[1])
        k3 = f(r + ds / 2 * k2[0], p + ds / 2 * k2[1]); k4 = f(r + ds * k3[0], p + ds * k3[1])
        r = r + ds / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        p = p + ds / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        out.append(r.copy())
        if stop is not None and stop(r): break
    return np.array(out)


@fig('GRN-1-rod')
def grn_rod():
    n0, A = 1.6, 0.25                          # mm^-2; pitch 2π/√A = 12.6 mm
    a = 1.0                                    # rod radius, mm
    P = 2 * np.pi / np.sqrt(A)
    n = lambda r: n0 * (1 - A * r[1] ** 2 / 2)
    g = lambda r: np.array([0.0, -n0 * A * r[1]])
    f, axs = plt.subplots(1, 2, figsize=(8.6, 3.0), gridspec_kw={'width_ratios': [3, 1]})
    ax = axs[0]
    ax.add_patch(Rectangle((0, -a), P, 2 * a, fc='#dbe9f6', ec=INK, lw=0.8))
    for y0 in np.linspace(-0.7, 0.7, 7):
        ray = _ray_trace(n, g, [0, y0], [1, 0], 0.02, int(P / 0.02))
        ax.plot(ray[:, 0], ray[:, 1], color=RED, lw=0.9)
    ray = _ray_trace(n, g, [0, 0], [1, 0.25], 0.02, int(P / 0.02))
    ax.plot(ray[:, 0], ray[:, 1], color=GREEN, lw=1.2)
    for k, lab in [(0.25, 'P/4: focus'), (0.5, 'P/2: inverted'), (1.0, 'P: erect')]:
        ax.axvline(k * P, color=GREY, ls=':', lw=0.8); ax.text(k * P, 1.12, lab, ha='center', fontsize=7)
    ax.set_xlim(-0.3, P + 0.3); ax.set_ylim(-1.3, 1.35); ax.set_xlabel('z (mm)'); ax.set_ylabel('r (mm)')
    ax.set_title(f'parabolic GRIN rod: rays r(z) = r₀ cos(√A z) + …,  pitch P = 2π/√A = {P:.1f} mm', fontsize=8)
    rr = np.linspace(-a, a, 100)
    axs[1].plot(n0 * (1 - A * rr ** 2 / 2), rr, color=BLUE, lw=2)
    axs[1].set_xlabel('n(r)'); axs[1].set_yticks([]); axs[1].set_title('index profile', fontsize=8)
    f.tight_layout()
    save('GRN-1-rod')


@fig('GRN-2-mirage')
def grn_mirage():
    # air index n = 1 + 2.93e-4 * (273.15 / T); hot road: T falls from 50 °C to 30 °C in the bottom metre
    def T(h): return 303.15 + 20.0 * np.exp(-h / 0.25)
    def n_of(h): return 1 + 2.93e-4 * 273.15 / T(h)
    def dn(h): return 2.93e-4 * 273.15 / T(h) ** 2 * 20.0 / 0.25 * np.exp(-h / 0.25)
    n = lambda r: n_of(r[1]); g = lambda r: np.array([0.0, dn(r[1])])
    f, axs = plt.subplots(1, 2, figsize=(8.6, 3.2), gridspec_kw={'width_ratios': [3, 1]})
    ax = axs[0]
    eye = np.array([0.0, 1.6])
    for ang in np.radians(np.linspace(-0.55, -0.12, 8)):
        ray = _ray_trace(n, g, eye, [np.cos(ang), np.sin(ang)], 1.0, 900, stop=lambda r: r[1] < 0 or r[1] > 4)
        ax.plot(ray[:, 0], ray[:, 1], color=RED if ray[-1, 1] > 0 else GREY, lw=0.9)
    ax.axhline(0, color=INK, lw=2)
    ax.plot(*eye, 'o', color=INK)
    ax.text(5, 2.0, 'observer looks slightly down …', fontsize=8)
    ax.text(330, 2.8, '… and sees light from the sky (red)', fontsize=8, color=RED)
    ax.set_xlim(0, 900); ax.set_ylim(-0.2, 4); ax.set_xlabel('distance (m)'); ax.set_ylabel('height (m)')
    ax.set_title('road mirage: rays curve upward in the hot, low-index layer (note the different scales)', fontsize=8)
    h = np.linspace(0, 1.5, 100)
    axs[1].plot((n_of(h) - 1) * 1e6, h, color=BLUE, lw=2)
    axs[1].set_xlabel('(n − 1) × 10⁶'); axs[1].set_ylabel('height (m)'); axs[1].set_title('index profile', fontsize=8)
    f.tight_layout()
    save('GRN-2-mirage')


@fig('GRN-3-fiber')
def grn_fiber():
    n1, Delta, L = 1.48, 0.01, 1000.0
    c0 = 299792458.0
    th = np.linspace(0, np.arccos(1 - Delta), 200)          # ray angle in the core up to the critical angle
    x = (th / th[-1]) ** 2                                  # ≈ (mode number / number of modes)²
    t_step = L * n1 / c0 * (1 / np.cos(th) - 1) * 1e9
    t_par = L * n1 / c0 * Delta ** 2 / 2 * x * 1e12          # Gloge–Marcatili, α = 2
    f, axs = plt.subplots(1, 2, figsize=(8.6, 3.2))
    axs[0].plot(np.degrees(th), t_step, color=RED, lw=2, label='step index: up to L n₁Δ/c ≈ 49 ns')
    axs[0].plot(np.degrees(th), t_par / 1e3, color=BLUE, lw=2, label='parabolic: almost flat (≤ 0.25 ns)')
    axs[0].set_xlabel('ray angle inside the core (°)'); axs[0].set_ylabel('extra delay over 1 km (ns)')
    axs[0].legend(fontsize=7, frameon=False); axs[0].set_title('n₁ = 1.48, Δ = 1 %', fontsize=9)
    axs[1].plot(x, t_par, color=BLUE, lw=2, label='α = 2: up to L n₁Δ²/2c ≈ 247 ps')
    axs[1].axhline(L * n1 * Delta ** 2 / (8 * c0) * 1e12, color=GREEN, ls='--', lw=1.2,
                   label='optimal α ≈ 2 − 12Δ/5: L n₁Δ²/8c ≈ 62 ps')
    axs[1].set_xlabel('(mode number / number of modes)²'); axs[1].set_ylabel('extra delay over 1 km (ps)')
    axs[1].legend(fontsize=7, frameon=False); axs[1].set_title('graded index, zoomed ×1000', fontsize=9)
    f.tight_layout()
    save('GRN-3-fiber')


@fig('GRN-4-luneburg')
def grn_luneburg():
    n = lambda r: np.sqrt(2 - min(r @ r, 1.0)) if r @ r < 1 else 1.0
    g = lambda r: -r / n(r) if r @ r < 1 else np.zeros(2)
    f, ax = plt.subplots(figsize=(4.6, 3.6))
    ax.add_patch(Circle((0, 0), 1, fc='#dbe9f6', ec=INK))
    for y0 in np.linspace(-0.9, 0.9, 9):
        x0 = -np.sqrt(1 - y0 ** 2)
        ray = _ray_trace(n, g, [x0, y0], [1, 0], 0.004, 3000, stop=lambda r: r @ r > 1.0001 and r[0] > 0)
        ax.plot(np.r_[-1.6, ray[:, 0]], np.r_[y0, ray[:, 1]], color=RED, lw=0.9)
    ax.plot(1, 0, 'o', color=INK, ms=4)
    ax.set_aspect('equal'); ax.axis('off'); ax.set_xlim(-1.65, 1.2)
    ax.set_title('Luneburg lens, n(r) = √(2 − r²): parallel rays meet on the far surface', fontsize=8)
    save('GRN-4-luneburg')



# ===================================================================== Grand canonical ensemble
@fig('GCE-1-reservoir')
def gce_reservoir():
    from math import lgamma
    f, axs = plt.subplots(1, 2, figsize=(8.4, 3.4), gridspec_kw={'width_ratios': [1, 1.4]})
    ax = axs[0]
    ax.add_patch(Rectangle((0, 0), 4, 3, fc='#eef3f8', ec=INK, lw=1.2))
    ax.add_patch(Rectangle((1.3, 0.9), 1.4, 1.2, fc='#fde6d6', ec=RED, lw=1.5, ls='--'))
    rng = np.random.default_rng(3)
    pts = rng.uniform([0.1, 0.1], [3.9, 2.9], size=(140, 2))
    ax.plot(pts[:, 0], pts[:, 1], '.', color=BLUE, ms=3)
    ax.text(2.0, 1.5, 'system\n(V fixed)', ha='center', va='center', fontsize=8, color=RED)
    ax.text(2.0, 2.65, 'reservoir: T, μ', ha='center', fontsize=8)
    arrow(ax, (2.75, 1.5), (3.4, 1.5), c=ORANGE, lw=1.2); arrow(ax, (3.4, 1.2), (2.75, 1.2), c=ORANGE, lw=1.2)
    ax.text(3.3, 0.8, 'E, N', color=ORANGE, fontsize=8)
    ax.set_xlim(-0.1, 4.1); ax.set_ylim(-0.1, 3.1); ax.set_aspect('equal'); ax.axis('off')
    N = np.arange(0, 140)
    for Nbar, col in [(5, RED), (30, GREEN), (90, BLUE)]:
        logp = N * np.log(Nbar) - Nbar - np.array([lgamma(k + 1) for k in N])
        axs[1].plot(N, np.exp(logp), 'o-', color=col, ms=2.5, lw=1, label=f'⟨N⟩ = {Nbar}: ΔN = √⟨N⟩ = {np.sqrt(Nbar):.1f}')
    axs[1].set_xlabel('number of particles N in the system'); axs[1].set_ylabel('P(N)')
    axs[1].set_title('ideal gas: N is Poisson-distributed', fontsize=9)
    axs[1].legend(fontsize=7, frameon=False)
    f.tight_layout()
    save('GCE-1-reservoir')


@fig('GCE-2-occupancy')
def gce_occupancy():
    x = np.linspace(-4, 5, 500)
    f, ax = plt.subplots(figsize=(6.0, 3.6))
    ax.plot(x, 1 / (np.exp(x) + 1), color=BLUE, lw=2, label='Fermi–Dirac: 1/(e^x + 1)')
    xb = x[x > 0.05]
    ax.plot(xb, 1 / (np.exp(xb) - 1), color=RED, lw=2, label='Bose–Einstein: 1/(e^x − 1)')
    ax.plot(x, np.exp(-x), color=GREEN, lw=1.5, ls='--', label='Maxwell–Boltzmann: e^(−x)')
    ax.axhline(1, color=GREY, lw=0.6, ls=':'); ax.axvline(0, color=GREY, lw=0.6, ls=':')
    ax.set_ylim(0, 2.2); ax.set_xlabel('x = (ε − μ) / kT'); ax.set_ylabel('⟨N⟩ per orbital')
    ax.set_title('one orbital = one grand canonical system', fontsize=9)
    ax.legend(fontsize=8, frameon=False)
    save('GCE-2-occupancy')


@fig('GCE-3-cesium')
def gce_cesium():
    kT = 8.617333262e-5 * 1500
    IE, EA = 3.894, 0.472
    W = np.linspace(2.5, 5.5, 400)
    # weights relative to neutral (g0 = 2); cation (g = 1) and anion (g = 1)
    w_plus = 0.5 * np.exp((W - IE) / kT)
    w_minus = 0.5 * np.exp((EA - W) / kT)
    Z = 1 + w_plus + w_minus
    Nel = (55 * 1 + 54 * w_plus + 56 * w_minus) / Z
    f, ax = plt.subplots(figsize=(6.0, 3.4))
    ax.plot(W, Nel, color=BLUE, lw=2)
    ax.axvline(IE, color=RED, ls=':', lw=1); ax.text(IE + 0.03, 55.6, 'W = ionization energy 3.89 eV', fontsize=7, color=RED)
    for w, name in [(2.14, 'Cs'), (4.55, 'W (tungsten)'), (5.65, 'Pt')]:
        if 2.5 <= w <= 5.5:
            ax.annotate(name, xy=(w, 54.05), xytext=(w, 54.35), ha='center', fontsize=7,
                        arrowprops=dict(arrowstyle='->', color=GREY, lw=0.7))
    ax.set_xlabel('work function of the surface W = −qφ − μ (eV)'); ax.set_ylabel('average number of electrons')
    ax.set_title('caesium atom at 1500 K: neutral (55) or ion (54)?', fontsize=9)
    ax.set_ylim(53.9, 55.9)
    save('GCE-3-cesium')



# ===================================================================== Granular material
@fig('GRM-1-janssen')
def grm_janssen():
    rho, g, R, mu, K = 800.0, 9.81, 3.0, 0.4, 0.5
    lam = R / (2 * mu * K)
    z = np.linspace(0, 30, 300)
    f, ax = plt.subplots(figsize=(6.0, 3.6))
    ax.plot(rho * g * z / 1e3, z, color=GREY, lw=1.8, ls='--', label='hydrostatic ρgz (a liquid)')
    ax.plot(rho * g * lam * (1 - np.exp(-z / lam)) / 1e3, z, color=BLUE, lw=2.2, label=f'Janssen, λ = R/(2μK) = {lam:.1f} m')
    ax.axvline(rho * g * lam / 1e3, color=RED, lw=0.8, ls=':')
    ax.text(rho * g * lam / 1e3 + 3, 14, f'p∞ = ρgλ ≈ {rho * g * lam / 1e3:.0f} kPa', color=RED, fontsize=8)
    ax.invert_yaxis(); ax.set_xlabel('vertical stress (kPa)'); ax.set_ylabel('depth below the surface (m)')
    ax.set_title('wheat in a silo, R = 3 m, μ = 0.4, K = 0.5: the walls carry the weight', fontsize=8)
    ax.legend(fontsize=8, frameon=False, loc='upper right')
    save('GRM-1-janssen')


@fig('GRM-2-ulam')
def grm_ulam():
    rng = np.random.default_rng(1)
    N, steps = 20000, 120000
    eps = np.ones(N)
    m2 = []
    for k in range(steps):
        i, j = rng.integers(N, size=2)
        if i == j: continue
        s_ = eps[i] + eps[j]; z = rng.random()
        eps[i], eps[j] = z * s_, (1 - z) * s_
        if k % 2000 == 0: m2.append((k / N * 2, np.mean(eps ** 2)))
    f, axs = plt.subplots(1, 2, figsize=(8.4, 3.2))
    axs[0].hist(eps, bins=60, range=(0, 6), density=True, color=BLUE, alpha=0.6, label='simulation, 20 000 grains')
    e = np.linspace(0, 6, 200)
    axs[0].plot(e, np.exp(-e), color=RED, lw=2, label='Boltzmann e^(−ε/T), T = ⟨ε⟩ = 1')
    axs[0].set_xlabel('energy ε'); axs[0].set_ylabel('density'); axs[0].legend(fontsize=7, frameon=False)
    axs[0].set_title('Ulam model: energies become exponential', fontsize=9)
    m2 = np.array(m2)
    axs[1].plot(m2[:, 0], m2[:, 1], 'o', color=BLUE, ms=3, label='simulation')
    t = np.linspace(0, m2[-1, 0], 200)
    axs[1].plot(t, 2 - np.exp(-t / 3), color=RED, lw=1.8, label='2⟨ε⟩² − (2⟨ε⟩² − ⟨ε²⟩₀) e^(−Γt/3)')
    axs[1].set_xlabel('collisions per grain, Γt'); axs[1].set_ylabel('⟨ε²⟩'); axs[1].legend(fontsize=7, frameon=False)
    axs[1].set_title('second moment relaxes to 2⟨ε⟩²', fontsize=9)
    f.tight_layout()
    save('GRM-2-ulam')


@fig('GRM-3-discharge')
def grm_discharge():
    h = np.linspace(0.02, 1.0, 200)
    f, ax = plt.subplots(figsize=(5.8, 3.4))
    D = 0.02
    q_water = 1000 * np.pi * D ** 2 / 4 * np.sqrt(2 * 9.81 * h)
    q_sand = 0.58 * 1600 * np.sqrt(9.81) * (D - 1.4 * 0.0005) ** 2.5 * np.ones_like(h)
    ax.plot(h, q_water, color=BLUE, lw=2, label='water (Torricelli): ∝ √h')
    ax.plot(h, q_sand, color=ORANGE, lw=2, label='sand (Beverloo): independent of h')
    ax.set_xlabel('fill height h (m)'); ax.set_ylabel('mass flow through a 2 cm hole (kg/s)')
    ax.set_title('why an hourglass keeps time', fontsize=9)
    ax.legend(fontsize=8, frameon=False)
    save('GRM-3-discharge')


@fig('GRM-4-packing')
def grm_packing():
    labels = ['random loose\npacking', 'random close\npacking', 'sheared grains\ncrystallize', 'FCC / HCP\n(Kepler)']
    vals = [0.55, 0.64, 0.646, np.pi / (3 * np.sqrt(2))]
    f, ax = plt.subplots(figsize=(6.0, 3.2))
    b = ax.bar(labels, vals, color=[GREY, BLUE, GREEN, RED])
    for i, v in enumerate(vals):
        ax.text(i, v + 0.01, f'{v:.3f}', ha='center', fontsize=8)
    ax.set_ylim(0.4, 0.8); ax.set_ylabel('volume fraction φ of equal spheres')
    ax.set_title('how densely can grains pack?', fontsize=9)
    ax.tick_params(axis='x', labelsize=8)
    save('GRM-4-packing')



# ===================================================================== Graphane
@fig('GPN-1-structure')
def gpn_structure():
    d = 1.52
    th = np.radians(109.47)
    dp = d * np.sin(th)                 # in-plane projection of a C–C bond
    h = d * np.cos(np.pi - th)          # height difference between the sublattices (d/3)
    f, axs = plt.subplots(1, 2, figsize=(8.6, 3.8), gridspec_kw={'width_ratios': [1.1, 1]})
    ax = axs[0]
    a1 = np.array([np.sqrt(3) * dp, 0]); a2 = np.array([np.sqrt(3) * dp / 2, 1.5 * dp])
    A, B = [], []
    for i in range(-2, 4):
        for j in range(-2, 3):
            o = i * a1 + j * a2
            A.append(o); B.append(o + np.array([0, dp]))
    A, B = np.array(A), np.array(B)
    box = lambda P: (P[:, 0] > -0.1) & (P[:, 0] < 7.6) & (P[:, 1] > -0.1) & (P[:, 1] < 5.8)
    A, B = A[box(A)], B[box(B)]
    for p in A:
        for q in B:
            if abs(np.hypot(*(p - q)) - dp) < 1e-6:
                ax.plot([p[0], q[0]], [p[1], q[1]], color=INK, lw=1)
    ax.plot(A[:, 0], A[:, 1], 'o', color=RED, ms=7, label='C, H up')
    ax.plot(B[:, 0], B[:, 1], 'o', color=BLUE, ms=7, label='C, H down')
    ax.set_xlim(-0.5, 8); ax.set_ylim(-0.5, 6.2); ax.set_aspect('equal'); ax.axis('off')
    ax.legend(fontsize=8, frameon=False, loc='upper center', bbox_to_anchor=(0.5, -0.02), ncol=2)
    ax.set_title(f'chair graphane, top view: a = √3 · d · sin 109.5° = {np.sqrt(3) * dp:.2f} Å (ideal)', fontsize=8)
    ax = axs[1]
    xs = np.arange(0, 6) * dp * np.sqrt(3) / 2
    zs = np.array([0, h, 0, h, 0, h])
    ax.plot(xs, zs, '-', color=INK, lw=1.5)
    for x, z in zip(xs, zs):
        up = z > 0
        hz = z + (1.09 if up else -1.09)
        ax.plot([x, x], [z, hz], color=GREY, lw=1)
        ax.plot(x, hz, 'o', color='white', mec=INK, ms=6)
        ax.plot(x, z, 'o', color=RED if up else BLUE, ms=8)
    ax.annotate('', xy=(xs[2] + 0.45, h), xytext=(xs[2] + 0.45, 0), arrowprops=dict(arrowstyle='<->', lw=0.8))
    ax.text(xs[2] + 0.52, h / 2 - 0.05, f'{h:.2f} Å', fontsize=8, va='center')
    ax.text(xs[2], -1.75, 'C–C 1.52 Å (sp³), C–H 1.09 Å', ha='center', fontsize=8)
    ax.set_xlim(-0.6, xs[-1] + 0.8); ax.set_ylim(-2.0, 2.2); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('side view: buckled carbon sheet, H alternately up and down', fontsize=8)
    save('GPN-1-structure')


@fig('GPN-2-gap')
def gpn_gap():
    f, axs = plt.subplots(1, 2, figsize=(8.4, 3.2))
    names = ['graphene', 'hydrogenated\ngraphene (2009)', 'graphane\n(DFT)', 'graphane\n(GW)']
    lo = [0, 0, 3.5, 5.4]; hi = [0, 0.8, 3.5, 5.4]
    for i, (l, h_) in enumerate(zip(lo, hi)):
        if h_ > l:
            axs[0].bar(i, h_ - l, bottom=l, color=ORANGE, width=0.6)
        else:
            axs[0].plot([i - 0.3, i + 0.3], [l, l], color=RED if l else INK, lw=4)
        axs[0].text(i, h_ + 0.15, f'{l:g}' if h_ == l else f'{l:g}–{h_:g}', ha='center', fontsize=8)
    axs[0].axhspan(1.65, 3.26, color=GREEN, alpha=0.12)
    axs[0].text(3.45, 2.3, 'visible\nphotons', fontsize=7, color=GREEN, ha='right')
    axs[0].set_xticks(range(4)); axs[0].set_xticklabels(names, fontsize=7)
    axs[0].set_ylabel('band gap (eV)'); axs[0].set_ylim(0, 6.2)
    axs[0].set_title('hydrogen opens a gap in graphene', fontsize=9)
    labels = ['graphane (CH)ₙ', 'DOE 2025\nonboard target', 'liquid H₂\n(tank excluded)']
    vals = [100 * 1.008 / (12.011 + 1.008), 5.5, 100]
    axs[1].bar(labels[:2], vals[:2], color=[BLUE, GREY])
    for i, v in enumerate(vals[:2]):
        axs[1].text(i, v + 0.2, f'{v:.2f} wt%', ha='center', fontsize=8)
    axs[1].set_ylabel('hydrogen mass fraction (%)'); axs[1].set_ylim(0, 9.5)
    axs[1].set_title('hydrogen storage capacity', fontsize=9)
    axs[1].tick_params(axis='x', labelsize=8)
    f.tight_layout()
    save('GPN-2-gap')



# ===================================================================== Graphyne
def _graphyne(ax, n, L, title):
    rb = 1.40
    a1 = np.array([L, 0.0]); a2 = np.array([L / 2, L * np.sqrt(3) / 2])
    centers = [i * a1 + j * a2 for i in range(-1, 3) for j in range(-1, 3)]
    for c0 in centers:
        ang = np.radians(np.arange(6) * 60)
        V = c0 + rb * np.stack([np.cos(ang), np.sin(ang)], 1)
        ax.add_patch(Polygon(V, closed=True, fill=False, ec=INK, lw=1.2))
        ax.plot(V[:, 0], V[:, 1], 'o', color=BLUE, ms=3.2)
        for k in range(0, 6, 2):                       # chains along 0°, 120°, 240° to the neighbours
            u = np.array([np.cos(ang[k]), np.sin(ang[k])])
            p0, p1 = c0 + rb * u, c0 + (L - rb) * u
            pts = [p0 + (p1 - p0) * (m + 1) / (2 * n + 1) for m in range(2 * n)]
            ax.plot([p0[0], p1[0]], [p0[1], p1[1]], color=INK, lw=1)
            for m in range(0, 2 * n, 2):
                q0, q1 = pts[m], pts[m + 1]
                nrm = np.array([-u[1], u[0]]) * 0.12
                ax.plot([q0[0] + nrm[0], q1[0] + nrm[0]], [q0[1] + nrm[1], q1[1] + nrm[1]], color=INK, lw=0.8)
                ax.plot([q0[0] - nrm[0], q1[0] - nrm[0]], [q0[1] - nrm[1], q1[1] - nrm[1]], color=INK, lw=0.8)
            for q in pts:
                ax.plot(*q, 'o', color=RED, ms=3.2)
    ax.set_xlim(-1.5, 1.6 * L); ax.set_ylim(-1.5, 1.4 * L); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title(title, fontsize=8)


@fig('GYN-1-structure')
def gyn_structure():
    f, axs = plt.subplots(1, 2, figsize=(8.8, 4.2))
    _graphyne(axs[0], 1, 6.86, 'γ-graphyne (graphyne-1): a = 6.86 Å, 12 atoms per cell')
    _graphyne(axs[1], 2, 9.46, 'graphdiyne (graphyne-2): a = 9.46 Å, 18 atoms per cell')
    axs[1].plot([], [], 'o', color=BLUE, label='sp² (benzene rings)')
    axs[1].plot([], [], 'o', color=RED, label='sp (acetylenic links, ≡)')
    axs[1].legend(fontsize=8, frameon=False, loc='upper center', bbox_to_anchor=(0.0, -0.01), ncol=2)
    save('GYN-1-structure')


@fig('GYN-2-dirac')
def gyn_dirac():
    t, a = 2.7, 1.42
    a1 = a * np.array([1.5, np.sqrt(3) / 2]); a2 = a * np.array([1.5, -np.sqrt(3) / 2])
    G = np.array([0, 0]); K = np.array([2 * np.pi / (3 * a), 2 * np.pi / (3 * np.sqrt(3) * a)])
    M = np.array([2 * np.pi / (3 * a), 0])
    path = []; ticks = [0]
    for P, Q in [(G, K), (K, M), (M, G)]:
        seg = [P + (Q - P) * s for s in np.linspace(0, 1, 150)]
        path += seg; ticks.append(len(path) - 1)
    path = np.array(path)
    fk = np.abs(1 + np.exp(1j * path @ a1) + np.exp(1j * path @ a2))
    f, axs = plt.subplots(1, 2, figsize=(8.6, 3.3))
    x = np.arange(len(path))
    axs[0].plot(x, t * fk, color=BLUE, lw=2); axs[0].plot(x, -t * fk, color=RED, lw=2)
    axs[0].set_xticks(ticks); axs[0].set_xticklabels(['Γ', 'K', 'M', 'Γ'])
    axs[0].axhline(0, color=GREY, lw=0.6); axs[0].set_ylabel('E (eV)')
    axs[0].set_title('honeycomb tight binding (graphene, t = 2.7 eV): E = ±t|f(k)|', fontsize=8)
    q = np.linspace(-0.25, 0.25, 200)
    vf = 3 * t * a / 2                                   # eV·Å  (= ħ v_F)
    axs[1].plot(q, vf * np.abs(q), color=BLUE, lw=2, label=f'graphene: ħv_F = 3ta/2 = {vf:.2f} eV·Å')
    axs[1].plot(q, -vf * np.abs(q), color=RED, lw=2)
    Eg = 0.48
    axs[1].plot(q, np.sqrt((Eg / 2) ** 2 + (0.6 * vf * q) ** 2), color=GREEN, lw=1.5, ls='--',
                label='γ-graphyne (schematic): gap 0.48 eV')
    axs[1].plot(q, -np.sqrt((Eg / 2) ** 2 + (0.6 * vf * q) ** 2), color=GREEN, lw=1.5, ls='--')
    axs[1].set_xlabel('distance from K (Å⁻¹)'); axs[1].set_ylabel('E (eV)')
    axs[1].legend(fontsize=7, frameon=False, loc='upper center')
    axs[1].set_title('Dirac cone near K vs a gapped band edge', fontsize=8)
    axs[1].set_ylim(-1.6, 1.9)
    f.tight_layout()
    save('GYN-2-dirac')



# ===================================================================== Gravitational energy
@fig('GRE-1-potential')
def gre_potential():
    GM, R = 3.986004418e14, 6.371e6
    f, axs = plt.subplots(1, 2, figsize=(8.6, 3.4))
    r = np.linspace(R, 8 * R, 400)
    axs[0].plot(r / R, -GM / r / 1e6, color=BLUE, lw=2, label='U/m = −GM/r')
    h = r - R
    axs[0].plot(r / R, (-GM / R + GM / R ** 2 * h) / 1e6, color=RED, lw=1.4, ls='--', label='U/m ≈ −GM/R + g h')
    for rr, lab in [(R + 400e3, 'ISS'), (42164e3, 'GEO')]:
        axs[0].plot(rr / R, -GM / rr / 1e6, 'o', color=INK, ms=4)
        axs[0].text(rr / R + 0.12, -GM / rr / 1e6 - 3, lab, fontsize=8)
    axs[0].axhline(0, color=GREY, lw=0.6)
    axs[0].text(5.0, 2.5, 'escape: E ≥ 0', fontsize=8, color=GREEN)
    axs[0].set_ylim(-66, 10); axs[0].set_xlabel('r / R_E'); axs[0].set_ylabel('potential energy per kg (MJ/kg)')
    axs[0].legend(fontsize=7, frameon=False, loc='lower right')
    axs[0].set_title('Earth: exact −GMm/r and the linear mgh', fontsize=9)
    hh = np.logspace(0, 7, 300)
    axs[1].loglog(hh / 1e3, 100 * hh / R, color=BLUE, lw=2)
    for hv, lab in [(8.849e3, 'Everest'), (400e3, 'ISS'), (35786e3, 'GEO')]:
        axs[1].plot(hv / 1e3, 100 * hv / R, 'o', color=RED, ms=4)
        axs[1].text(hv / 1e3 * 1.3, 100 * hv / R * 0.5, lab, fontsize=8)
    axs[1].set_xlabel('height h (km)'); axs[1].set_ylabel('overestimate of mgh (%)')
    axs[1].set_title('mgh overestimates ΔU by the factor 1 + h/R', fontsize=9)
    f.tight_layout()
    save('GRE-1-potential')


@fig('GRE-2-binding')
def gre_binding():
    f, axs = plt.subplots(1, 2, figsize=(8.6, 3.4), gridspec_kw={'width_ratios': [1, 1.3]})
    ax = axs[0]
    ax.add_patch(Circle((0, 0), 1.0, fc='#dbe9f6', ec=BLUE))
    ax.add_patch(Circle((0, 0), 1.0, fill=False, ec=INK, lw=0.6))
    ax.add_patch(Circle((0, 0), 1.25, fill=False, ec=RED, lw=6, alpha=0.5))
    ax.text(0, 0, 'M(r) = (4/3)πr³ρ', ha='center', fontsize=8)
    ax.annotate('new shell\ndm = 4πr²ρ dr', xy=(0.9, 0.9), xytext=(1.25, 1.35), fontsize=8, color=RED,
                arrowprops=dict(arrowstyle='->', color=RED))
    ax.text(0, -1.7, 'dU = −G M(r) dm / r', ha='center', fontsize=9)
    ax.set_xlim(-1.8, 2.4); ax.set_ylim(-2.0, 2.0); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('assembling a sphere shell by shell', fontsize=9)
    G, c = 6.6743e-11, 299792458.0
    bodies = [('Earth', 5.972e24, 6.371e6), ('Sun', 1.989e30, 6.957e8), ('white dwarf', 1.989e30, 7e6),
              ('neutron star\n(1.4 M☉, 12 km)', 1.4 * 1.989e30, 1.2e4)]
    frac = [0.6 * G * M / (R * c ** 2) for _, M, R in bodies]
    axs[1].bar([b[0] for b in bodies], frac, color=[BLUE, ORANGE, GREY, RED])
    axs[1].set_yscale('log'); axs[1].set_ylim(1e-10, 1)
    for i, v in enumerate(frac):
        axs[1].text(i, v * 1.8, f'{v:.1e}', ha='center', fontsize=8)
    axs[1].set_ylabel('|U| / Mc²  (uniform sphere: 3GM/5Rc²)')
    axs[1].set_title('binding energy as a fraction of rest energy', fontsize=9)
    axs[1].tick_params(axis='x', labelsize=7)
    f.tight_layout()
    save('GRE-2-binding')



# ===================================================================== Gravitational field
@fig('GFD-1-earthmoon')
def gfd_earthmoon():
    GE, GM_, d = 3.986004418e14, 4.9028e12, 3.844e8
    x = np.linspace(-0.35, 1.3, 400) * d
    y = np.linspace(-0.6, 0.6, 300) * d
    X, Y = np.meshgrid(x, y)
    r1 = np.hypot(X, Y) + 1e-3; r2 = np.hypot(X - d, Y) + 1e-3
    Phi = -GE / r1 - GM_ / r2
    gx = -GE * X / r1 ** 3 - GM_ * (X - d) / r2 ** 3
    gy = -GE * Y / r1 ** 3 - GM_ * Y / r2 ** 3
    f, ax = plt.subplots(figsize=(7.2, 3.8))
    lev = -np.logspace(np.log10(9e5), np.log10(6e6), 12)[::-1]
    ax.contour(X / d, Y / d, Phi, levels=np.sort(lev), colors=[RED], linewidths=0.7)
    ax.streamplot(X / d, Y / d, gx, gy, color=BLUE, density=1.1, linewidth=0.6, arrowsize=0.7)
    xn = d / (1 + np.sqrt(GM_ / GE))
    ax.plot(xn / d, 0, 'o', color=INK, ms=5)
    ax.text(xn / d - 0.02, 0.07, f'g = 0 at {xn / 1e3:,.0f} km', fontsize=8, ha='right')
    ax.add_patch(Circle((0, 0), 6.371e6 / d * 3, color='#3b7dd8'))
    ax.add_patch(Circle((1, 0), 1.737e6 / d * 3, color=GREY))
    ax.set_aspect('equal'); ax.set_xlim(-0.35, 1.3); ax.set_ylim(-0.6, 0.6)
    ax.set_xlabel('distance along the Earth–Moon line / 384 400 km')
    ax.set_title('field lines g (blue) and equipotentials Φ (red) of the Earth and the Moon (bodies ×3)', fontsize=8)
    save('GFD-1-earthmoon')


@fig('GFD-2-inside')
def gfd_inside():
    R = 1.0
    r = np.linspace(0, 4, 400)
    f, axs = plt.subplots(1, 2, figsize=(8.6, 3.3))
    g_uni = np.where(r < R, r / R, 1 / np.maximum(r, 1e-9) ** 2)
    axs[0].plot(r, g_uni, color=BLUE, lw=2, label='uniform sphere: g ∝ r inside, ∝ 1/r² outside')
    axs[0].plot(r[r > 0.3], 1 / r[r > 0.3] ** 2, color=GREY, lw=1, ls=':', label='point mass')
    axs[0].axvline(R, color=GREY, lw=0.6, ls='--')
    axs[0].set_ylim(0, 1.6); axs[0].set_xlabel('r / R'); axs[0].set_ylabel('g / g(R)')
    axs[0].legend(fontsize=7, frameon=False); axs[0].set_title("Gauss's law: only the mass inside counts", fontsize=9)
    ax = axs[1]
    ax.add_patch(Circle((0, 0), 1, fc='#dbe9f6', ec=BLUE))
    for ang in np.linspace(0, 2 * np.pi, 12, endpoint=False):
        p = np.array([np.cos(ang), np.sin(ang)])
        tid = np.array([2 * np.cos(ang), -np.sin(ang)]) * 0.35
        arrow(ax, p, p + tid, c=RED, lw=1.4, ms=8)
    ax.annotate('', xy=(3.3, 0), xytext=(2.4, 0), arrowprops=dict(arrowstyle='->', color=GREY))
    ax.text(2.4, 0.15, 'to the Moon', fontsize=8, color=GREY)
    ax.set_xlim(-2, 3.5); ax.set_ylim(-1.7, 1.7); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('tidal field: g(here) − g(centre), stretched along the line', fontsize=9)
    f.tight_layout()
    save('GFD-2-inside')



# ===================================================================== Gravitational microlensing
@fig('GML-1-paczynski')
def gml_paczynski():
    f, axs = plt.subplots(1, 2, figsize=(8.8, 3.6), gridspec_kw={'width_ratios': [1, 1.3]})
    ax = axs[0]
    ax.add_patch(Circle((0, 0), 1, fill=False, ec=GREY, ls='--'))
    u = 0.45
    tp = (u + np.sqrt(u * u + 4)) / 2; tm = (u - np.sqrt(u * u + 4)) / 2
    ax.plot(0, 0, 'o', color=INK, ms=6); ax.text(0.05, -0.18, 'lens', fontsize=8)
    ax.plot(u, 0, '*', color=ORANGE, ms=11); ax.text(u - 0.05, 0.12, 'source', fontsize=8, color=ORANGE)
    for th, lab in [(tp, 'θ₊'), (tm, 'θ₋')]:
        mu = abs((th ** 4) / (th ** 4 - 1)) if abs(th) != 1 else 1
        ax.plot(th, 0, 'o', color=BLUE, ms=4 + 3 * np.sqrt(mu))
        ax.text(th, 0.2, lab, ha='center', fontsize=9, color=BLUE)
    ax.text(0, 1.08, 'Einstein ring θ_E', ha='center', fontsize=8, color=GREY)
    ax.set_xlim(-1.6, 1.8); ax.set_ylim(-1.3, 1.3); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('images of a point source (u = 0.45)', fontsize=9)
    t = np.linspace(-2.5, 2.5, 500)
    for u0, col in [(0.1, RED), (0.3, ORANGE), (0.6, GREEN), (1.0, BLUE)]:
        uu = np.sqrt(u0 ** 2 + t ** 2)
        A = (uu ** 2 + 2) / (uu * np.sqrt(uu ** 2 + 4))
        axs[1].plot(t, A, color=col, lw=2, label=f'u_min = {u0}')
    axs[1].axhline(3 / np.sqrt(5), color=GREY, lw=0.6, ls=':')
    axs[1].text(-2.45, 3 / np.sqrt(5) + 0.15, 'A(1) = 3/√5 = 1.34', fontsize=7, color=GREY)
    axs[1].set_xlabel('(t − t₀) / t_E'); axs[1].set_ylabel('magnification A')
    axs[1].set_ylim(0.9, 10.5); axs[1].legend(fontsize=7, frameon=False)
    axs[1].set_title('Paczyński light curves: A = (u² + 2)/(u√(u² + 4))', fontsize=9)
    f.tight_layout()
    save('GML-1-paczynski')


@fig('GML-2-planet')
def gml_planet():
    q, d = 4e-3, 1.2                         # planet/star mass ratio, separation (θ_E)
    m1, m2 = 1 / (1 + q), q / (1 + q)
    z1, z2 = -m2 * d, m1 * d                 # star and planet on the x axis (centre of mass at 0)
    n = 3200
    x = np.linspace(-2.2, 2.2, n)
    X, Y = np.meshgrid(x, x)
    Z = X + 1j * Y
    W = Z - m1 / np.conj(Z - z1) - m2 / np.conj(Z - z2)
    H, xe, ye = np.histogram2d(W.real.ravel(), W.imag.ravel(), bins=300, range=[[-1.2, 1.2], [-1.2, 1.2]])
    cell_img = (x[1] - x[0]) ** 2; cell_src = (xe[1] - xe[0]) ** 2
    A = H.T * cell_img / cell_src
    K = np.ones((3, 3)) / 9.0
    Ap = np.pad(A, 1, mode='edge')
    A = sum(Ap[i:i + 300, j:j + 300] * K[i, j] for i in range(3) for j in range(3))
    f, axs = plt.subplots(1, 2, figsize=(8.8, 3.8), gridspec_kw={'width_ratios': [1, 1.3]})
    axs[0].imshow(np.log10(np.maximum(A, 0.5)), extent=[-1.2, 1.2, -1.2, 1.2], origin='lower', cmap='magma', vmin=0, vmax=1.5)
    xc = d - 1 / d                       # planetary caustic on the star-planet axis
    ang = np.radians(35)
    s_ = np.linspace(-1.1, 1.1, 600)
    tx, ty = xc + s_ * np.cos(ang), s_ * np.sin(ang)
    axs[0].plot(tx, ty, color='white', lw=0.8)
    axs[0].set_title(f'magnification map (source plane), q = {q:g}', fontsize=8)
    axs[0].set_xlabel('β_x / θ_E'); axs[0].set_ylabel('β_y / θ_E')
    ix = np.clip(((tx + 1.2) / 2.4 * 300).astype(int), 0, 299); iy = np.clip(((ty + 1.2) / 2.4 * 300).astype(int), 0, 299)
    lc = A[iy, ix]
    uu = np.hypot(tx - 0.0, ty)
    A_single = (uu ** 2 + 2) / (uu * np.sqrt(uu ** 2 + 4))
    axs[1].plot(s_, A_single, color=GREY, lw=1.5, ls='--', label='star alone')
    axs[1].plot(s_, lc, color=RED, lw=1.2, label='star + planet (ray shooting)')
    axs[1].set_xlabel('position along the track (θ_E)'); axs[1].set_ylabel('A')
    axs[1].legend(fontsize=7, frameon=False); axs[1].set_title('a planet adds a short spike to the light curve', fontsize=9)
    f.tight_layout()
    save('GML-2-planet')



# ===================================================================== Gravitational potential
@fig('GPT-1-sphere')
def gpt_sphere():
    r = np.linspace(0, 4, 400)
    V = np.where(r <= 1, 0.5 * (r ** 2 - 3), -1 / np.maximum(r, 1e-9))
    f, ax = plt.subplots(figsize=(6.0, 3.5))
    ax.plot(r, V, color=BLUE, lw=2.2, label='uniform sphere')
    rr = r[r > 0.25]
    ax.plot(rr, -1 / rr, color=GREY, lw=1, ls=':', label='point mass −GM/r')
    ax.axvline(1, color=GREY, lw=0.6, ls='--')
    ax.plot(0, -1.5, 'o', color=RED); ax.text(0.05, -1.62, 'centre: −3GM/2R', fontsize=8, color=RED)
    ax.plot(1, -1, 'o', color=INK); ax.text(1.05, -1.08, 'surface: −GM/R (slopes match)', fontsize=8)
    ax.set_xlabel('r / R'); ax.set_ylabel('V / (GM/R)'); ax.set_ylim(-1.8, 0.05)
    ax.legend(fontsize=8, frameon=False, loc='lower right')
    ax.set_title('V = GM(r² − 3R²)/(2R³) inside, −GM/r outside', fontsize=9)
    save('GPT-1-sphere')


@fig('GPT-2-multipole')
def gpt_multipole():
    f, axs = plt.subplots(1, 2, figsize=(8.6, 3.8), gridspec_kw={'width_ratios': [1, 1.2]})
    x = np.linspace(-3, 3, 400); X, Y = np.meshgrid(x, x)
    pts = np.linspace(-1.2, 1.2, 25)
    Vrod = -sum(1 / 25 / np.hypot(X - p, Y) for p in pts)
    Vpt = -1 / np.hypot(X, Y)
    lev = [-1.2, -0.8, -0.6, -0.45, -0.35]
    axs[0].contour(X, Y, Vpt, levels=lev, colors=[GREY], linewidths=0.8, linestyles=':')
    axs[0].contour(X, Y, Vrod, levels=lev, colors=[BLUE], linewidths=1.2, linestyles='solid')
    axs[0].plot([-1.2, 1.2], [0, 0], color=INK, lw=4)
    axs[0].set_aspect('equal'); axs[0].axis('off')
    axs[0].set_title('elongated body (blue) vs point mass (dotted):\nequipotentials stretch along the long axis', fontsize=8)
    locs = ['Earth surface', 'LEO', 'GPS orbit', 'Voyager 1']
    GE, GS = 3.986004418e14, 1.32712440018e20
    rE = [6.371e6, 6.771e6, 2.656e7, 1.7e13]
    rS = [1.496e11, 1.496e11, 1.496e11, 1.7e13 + 1.496e11]
    vE = [GE / r for r in rE]; vS = [GS / r for r in rS]
    xx = np.arange(len(locs))
    axs[1].bar(xx - 0.2, vE, width=0.4, color=BLUE, label='|V| from the Earth')
    axs[1].bar(xx + 0.2, vS, width=0.4, color=ORANGE, label='|V| from the Sun')
    axs[1].set_yscale('log'); axs[1].set_xticks(xx); axs[1].set_xticklabels(locs, fontsize=8)
    axs[1].set_ylabel('|V| (J/kg)'); axs[1].legend(fontsize=7, frameon=False)
    axs[1].axhline(1.3e11, color=GREY, lw=0.8, ls='--'); axs[1].text(0, 1.6e11, 'Milky Way ≥ 130 GJ/kg', fontsize=7, color=GREY)
    axs[1].set_title('depth of the potential wells (|V| = v_esc²/2)', fontsize=9)
    f.tight_layout()
    save('GPT-2-multipole')



# ===================================================================== Gravitoelectromagnetism
@fig('GEM-1-dipole')
def gem_dipole():
    x = np.linspace(-3, 3, 300); X, Z = np.meshgrid(x, x)
    r = np.hypot(X, Z) + 1e-9
    # B_g ∝ (L − 3(L·r̂)r̂)/r³ with L along +z
    Bx = -3 * Z * X / r ** 5; Bz = (1 - 3 * Z ** 2 / r ** 2) / r ** 3
    inside = r < 1
    Bx[inside] = 0; Bz[inside] = 2.0           # uniform-ish field inside for display
    f, ax = plt.subplots(figsize=(5.4, 5.0))
    ax.streamplot(X, Z, Bx, Bz, color=BLUE, density=1.2, linewidth=0.7, arrowsize=0.8)
    ax.add_patch(Circle((0, 0), 1, color='#3b7dd8', zorder=3))
    arrow(ax, (0, -1.4), (0, 1.6), c=RED, lw=2)
    ax.text(0.1, 1.65, 'L', color=RED, fontsize=10)
    th = np.linspace(0, 2 * np.pi, 200)
    ax.plot(1.6 * np.cos(th), 1.6 * np.sin(th), color=ORANGE, lw=1, ls='--')
    ax.text(1.65, -1.2, 'polar orbit\n(Gravity Probe B)', fontsize=8, color=ORANGE)
    ax.set_xlim(-3, 3); ax.set_ylim(-3, 3); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('gravitomagnetic field of the rotating Earth: B_g ∝ (L − 3(L·r̂)r̂)/r³', fontsize=8)
    save('GEM-1-dipole')


@fig('GEM-2-gpb')
def gem_gpb():
    f, axs = plt.subplots(1, 2, figsize=(8.0, 3.2))
    axs[0].errorbar([0], [6601.8], yerr=[18.3], fmt='o', color=INK, capsize=4, label='Gravity Probe B (2011)')
    axs[0].axhline(6606.1, color=RED, lw=1.5, label='GR: 6606.1 mas/yr')
    axs[0].set_xlim(-1, 1); axs[0].set_xticks([]); axs[0].set_ylabel('mas / year')
    axs[0].set_title('geodetic precession', fontsize=9); axs[0].legend(fontsize=7, frameon=False)
    axs[1].errorbar([0], [37.2], yerr=[7.2], fmt='o', color=INK, capsize=4, label='Gravity Probe B (2011)')
    axs[1].axhline(39.2, color=BLUE, lw=1.5, label='GR: 39.2 mas/yr')
    axs[1].axhline(0, color=GREY, lw=0.8, ls=':', label='no frame dragging')
    axs[1].set_xlim(-1, 1); axs[1].set_xticks([]); axs[1].set_ylabel('mas / year')
    axs[1].set_title('frame dragging (gravitomagnetic)', fontsize=9); axs[1].legend(fontsize=7, frameon=False)
    f.tight_layout()
    save('GEM-2-gpb')


# ---------- Gravity of Earth ----------
_GOE_a, _GOE_b = 6378137.0, 6356752.314245
_GOE_Ge, _GOE_Gp = 9.7803253359, 9.8321849378


def _goe_som(p):
    k = (_GOE_b * _GOE_Gp - _GOE_a * _GOE_Ge) / (_GOE_a * _GOE_Ge)
    e2 = 1 - (_GOE_b / _GOE_a) ** 2
    s = np.sin(p) ** 2
    return _GOE_Ge * (1 + k * s) / np.sqrt(1 - e2 * s)


def _goe_grs(p):
    return 9.780327 * (1 + 0.0053024 * np.sin(p) ** 2 - 0.0000058 * np.sin(2 * p) ** 2)


# (name, latitude deg, elevation m, value quoted in the English article or None)
_GOE_CITIES = [('Anchorage', 61.22, 30, 9.826), ('Helsinki', 60.17, 15, 9.825), ('Oslo', 59.91, 20, 9.825),
               ('London', 51.51, 20, 9.816), ('Paris', 48.86, 35, 9.809), ('Rome', 41.90, 20, 9.803),
               ('New York', 40.71, 10, 9.802), ('Washington', 38.90, 30, 9.801), ('Denver', 39.74, 1616, 9.798),
               ('Tokyo', 35.68, 40, 9.798), ('Tel Aviv', 32.08, 20, None), ('Jerusalem', 31.78, 754, None),
               ('Hong Kong', 22.32, 30, 9.785), ('Mexico City', 19.43, 2240, 9.776), ('Bangkok', 13.75, 2, 9.780),
               ('Kotagiri', 11.42, 1980, 9.817), ('Kuala Lumpur', 3.14, 60, 9.776), ('Singapore', 1.35, 15, 9.776)]


def _goe_est(lat, h):
    # normal gravity plus the simple Bouguer gradient (free-air 3.086e-6 minus plate 1.119e-6 per metre)
    return _goe_grs(np.radians(abs(lat))) - 1.967e-6 * h


@fig('GOE-1-latitude')
def goe_latitude():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ph = np.linspace(0, 90, 361); p = np.radians(ph)
    axs[0].plot(ph, _goe_som(p), color=INK, lw=2, label='WGS 84 (Somigliana, closed form)')
    axs[0].plot(ph, _goe_grs(p), color=ORANGE, lw=1, ls='--', label='GRS 80 series')
    axs[0].axhline(9.80665, color=GREY, lw=0.8, ls=':')
    axs[0].text(2, 9.8074, r'$g_n = 9.80665$ (1901)', fontsize=8, color=GREY)
    for nm, lat, hh, w in _GOE_CITIES:
        if w is not None:
            axs[0].plot(abs(lat), w, 'o', ms=3.5, color=RED, zorder=4)
        axs[0].plot(abs(lat), _goe_est(lat, hh), 's', ms=3.5, mfc='none', color=BLUE, zorder=4)
    for nm, dx, dy in (('Kotagiri', 3, 0.002), ('Helsinki', 3, 0.004), ('Kuala Lumpur', 4, -0.004),
                       ('Mexico City', 6, 0.0015), ('Denver', 3, 0.004)):
        lat, hh, w = [(x[1], x[2], x[3]) for x in _GOE_CITIES if x[0] == nm][0]
        axs[0].annotate(nm, (abs(lat), w), (abs(lat) + dx, w + dy),
                        fontsize=7, color=RED, arrowprops=dict(arrowstyle='-', color=RED, lw=0.5))
    axs[0].plot([], [], 'o', ms=3.5, color=RED, label='city values quoted in en-wiki')
    axs[0].plot([], [], 's', ms=3.5, mfc='none', color=BLUE, label='formula + Bouguer height term')
    axs[0].set_xlabel('latitude (deg)'); axs[0].set_ylabel(r'$g$ (m/s$^2$)')
    axs[0].set_xlim(0, 90); axs[0].legend(fontsize=7, frameon=False, loc='lower right')
    # decomposition at sea level
    GM, om, J2 = 3.986004418e14, 7.292115e-5, 1.08263e-3
    a, b = _GOE_a, _GOE_b
    rr = a * b / np.sqrt((b * np.cos(p)) ** 2 + (a * np.sin(p)) ** 2)
    sph = GM / rr ** 2
    cen = om ** 2 * rr * np.cos(p) ** 2
    axs[1].plot(ph, sph - sph[0], color=BLUE, lw=1.6, label=r'$GM/r^2$: closer to the centre')
    axs[1].plot(ph, -(cen - cen[0]), color=GREEN, lw=1.6, label=r'$-\omega^2 r\cos^2\phi$: centrifugal')
    tot = _goe_som(p)
    axs[1].plot(ph, tot - tot[0], color=INK, lw=2.2, label='total (WGS 84)')
    axs[1].plot(ph, (tot - tot[0]) - (sph - sph[0]) + (cen - cen[0]), color=ORANGE, lw=1.2, ls='--',
                label=r'rest: mass of the bulge ($J_2$)')
    axs[1].axhline(0, color=GREY, lw=0.6)
    axs[1].set_xlabel('latitude (deg)'); axs[1].set_ylabel(r'$g(\phi)-g(0)$ (m/s$^2$)')
    axs[1].set_xlim(0, 90); axs[1].legend(fontsize=7, frameon=False, loc='upper left')
    f.tight_layout()
    save('GOE-1-latitude')


def _goe_prem(r):
    R = 6371.0
    L = [(0, 1221.5, [13.0885, 0, -8.8381, 0]), (1221.5, 3480, [12.5815, -1.2638, -3.6426, -5.5281]),
         (3480, 5701, [7.9565, -6.4761, 5.5283, -3.0807]), (5701, 5771, [5.3197, -1.4836, 0, 0]),
         (5771, 5971, [11.2494, -8.0298, 0, 0]), (5971, 6151, [7.1089, -3.8045, 0, 0]),
         (6151, 6346.6, [2.6910, 0.6924, 0, 0]), (6346.6, 6356, [2.9, 0, 0, 0]), (6356, 6368, [2.6, 0, 0, 0]),
         (6368, 6371, [1.02, 0, 0, 0])]
    rho = np.zeros_like(r)
    for lo, hi, cc in L:
        m = (r >= lo) & (r <= hi); x = r[m] / R
        rho[m] = cc[0] + cc[1] * x + cc[2] * x ** 2 + cc[3] * x ** 3
    return rho


@fig('GOE-2-depth')
def goe_depth():
    G, R = 6.674e-11, 6371.0
    r = np.linspace(0, R, 20001)
    rho = _goe_prem(r)
    dm = 4 * np.pi * (r * 1e3) ** 2 * rho * 1e3
    M = np.concatenate([[0], np.cumsum(0.5 * (dm[1:] + dm[:-1]) * np.diff(r * 1e3))])
    g = np.where(r > 0, G * M / np.maximum(r * 1e3, 1.0) ** 2, 0)
    rbar = M[-1] / (4 / 3 * np.pi * (R * 1e3) ** 3) / 1e3
    rho0 = 13.0885; d = 4 * (rho0 - rbar) / 3; rho1 = rho0 - d
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    axs[0].plot(r, rho, color=INK, lw=2, label='PREM')
    axs[0].axhline(rbar, color=GREEN, lw=1.2, ls='--', label=f'uniform ({rbar:.2f} g/cm$^3$)')
    axs[0].plot(r, rho0 - d * r / R, color=GREEN, lw=1.2, alpha=0.55, label=f'linear ({rho0:.1f} to {rho1:.2f})')
    for x, t in ((1221.5, 'inner\ncore'), (3480, 'outer core'), (5701, 'lower\nmantle')):
        axs[0].axvline(x, color=GREY, lw=0.5, ls=':')
    axs[0].text(300, 2.2, 'inner\ncore', fontsize=7); axs[0].text(1900, 2.2, 'outer core', fontsize=7)
    axs[0].text(3900, 2.2, 'mantle', fontsize=7); axs[0].text(5800, 8.5, 'crust\n& upper\nmantle', fontsize=6)
    axs[0].set_xlabel('distance from centre (km)'); axs[0].set_ylabel(r'density (g/cm$^3$)')
    axs[0].set_xlim(0, R); axs[0].set_ylim(0, 14); axs[0].legend(fontsize=7, frameon=False, loc='upper right')
    axs[1].plot(r, g, color=INK, lw=2, label='PREM')
    gs = g[-1]
    axs[1].plot(r, gs * r / R, color=GREEN, lw=1.2, ls='--', label='uniform: $g_0\\,r/R$')
    gl = 4 * np.pi / 3 * G * rho0 * 1e3 * r * 1e3 - np.pi * G * d * 1e3 * (r * 1e3) ** 2 / (R * 1e3)
    axs[1].plot(r, gl, color=GREEN, lw=1.2, alpha=0.55, label='linear density')
    i = np.argmax(g)
    axs[1].annotate(f'{g[i]:.2f} m/s$^2$ at the\ncore-mantle boundary', (r[i], g[i]), (700, 10.9),
                    fontsize=7, arrowprops=dict(arrowstyle='-', color=INK, lw=0.6))
    axs[1].axvline(3480, color=GREY, lw=0.5, ls=':')
    axs[1].set_xlabel('distance from centre (km)'); axs[1].set_ylabel(r'$g$ (m/s$^2$)')
    axs[1].set_xlim(0, R); axs[1].set_ylim(0, 12); axs[1].legend(fontsize=7, frameon=False, loc='lower right')
    f.tight_layout()
    save('GOE-2-depth')


@fig('GOE-3-altitude')
def goe_altitude():
    R = 6371.00877
    h = np.linspace(0, 36000, 2000)
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.4), gridspec_kw=dict(width_ratios=[1.6, 1]))
    axs[0].plot(h, 9.80665 * (R / (R + h)) ** 2, color=INK, lw=2)
    for hh, nm in ((400, 'ISS'), (20200, 'GPS'), (35786, 'geostationary')):
        gg = 9.80665 * (R / (R + hh)) ** 2
        axs[0].plot(hh, gg, 'o', color=RED, ms=4)
        axs[0].annotate(f'{nm}: {gg:.2f} m/s$^2$ ({100 * gg / 9.80665:.1f}%)', (hh, gg),
                        (hh + {400: 900, 20200: -9000}.get(hh, -15500), gg + {400: 0.9, 20200: 2.2}.get(hh, 1.0)), fontsize=7,
                        arrowprops=dict(arrowstyle='-', color=RED, lw=0.5))
    axs[0].set_xlabel('height above the surface (km)'); axs[0].set_ylabel(r'$g_h$ (m/s$^2$)')
    axs[0].set_xlim(0, 36000); axs[0].set_ylim(0, 10.5)
    hk = np.linspace(0, 20, 200)
    axs[1].plot(hk, 100 * (1 - (R / (R + hk)) ** 2), color=INK, lw=2, label='exact')
    axs[1].plot(hk, 100 * 2 * hk / R, color=ORANGE, lw=1.2, ls='--', label='$2h/R$')
    for hh, nm in ((8.849, 'Everest'), (9.144, '30,000 ft')):
        axs[1].plot(hh, 100 * (1 - (R / (R + hh)) ** 2), 'o', color=RED, ms=3.5)
    axs[1].annotate('30,000 ft: 0.29%', (9.144, 100 * (1 - (R / (R + 9.144)) ** 2)), (10.5, 0.17), fontsize=7,
                    arrowprops=dict(arrowstyle='-', color=RED, lw=0.5))
    axs[1].set_xlabel('height (km)'); axs[1].set_ylabel('decrease of $g$ (%)')
    axs[1].legend(fontsize=7, frameon=False, loc='upper left')
    f.tight_layout()
    save('GOE-3-altitude')


@fig('GOE-4-direction')
def goe_direction():
    a, b = 1.0, 0.82   # exaggerated flattening
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.8), gridspec_kw=dict(width_ratios=[1, 1.3]))
    ax = axs[0]
    t = np.linspace(0, 2 * np.pi, 400)
    ax.plot(a * np.cos(t), b * np.sin(t), color=INK, lw=1.6)
    ax.plot(np.cos(t), np.sin(t), color=GREY, lw=0.6, ls=':')
    phg = np.radians(45)  # geodetic latitude
    N = a / np.sqrt(1 - (1 - (b / a) ** 2) * np.sin(phg) ** 2)
    P = np.array([N * np.cos(phg), N * (b / a) ** 2 * np.sin(phg)])
    nrm = np.array([np.cos(phg), np.sin(phg)])
    ax.plot([0, P[0]], [0, P[1]], color=BLUE, lw=1.2)
    ax.plot([P[0] - 1.05 * nrm[0], P[0] + 0.3 * nrm[0]], [P[1] - 1.05 * nrm[1], P[1] + 0.3 * nrm[1]], color=RED, lw=1.2)
    arrow(ax, P, P - 0.3 * nrm, c=RED, lw=2)
    ax.plot(*P, 'o', color=INK, ms=4)
    ax.plot([-1.2, 1.2], [0, 0], color=GREY, lw=0.6)
    x0 = P[0] - P[1] / np.tan(phg)
    ax.text(0.12, 0.03, r'$\phi_c$', color=BLUE, fontsize=10)
    ax.text(x0 + 0.08, 0.03, r'$\phi$', color=RED, fontsize=10)
    ax.text(P[0] + 0.05, P[1] + 0.02, 'plumb line', color=RED, fontsize=8)
    ax.set_aspect('equal'); ax.set_xlim(-1.15, 1.4); ax.set_ylim(-1.0, 1.1); ax.axis('off')
    ax.set_title('flattening exaggerated', fontsize=8)
    A, B = _GOE_a, _GOE_b
    ph = np.linspace(0, 90, 901)
    pc = np.degrees(np.arctan((B / A) ** 2 * np.tan(np.radians(ph))))
    axs[1].plot(ph, (ph - pc) * 60, color=INK, lw=2)
    i = np.argmax(ph - pc)
    axs[1].annotate(f'max {60 * (ph - pc)[i]:.1f}′ at {ph[i]:.0f}°', (ph[i], 60 * (ph - pc)[i]), (55, 6),
                    fontsize=8, arrowprops=dict(arrowstyle='-', color=INK, lw=0.6))
    axs[1].set_xlabel(r'geodetic latitude $\phi$ (deg)')
    axs[1].set_ylabel(r'$\phi-\phi_c$ (arc minutes)')
    axs[1].set_xlim(0, 90); axs[1].set_ylim(0, 13)
    f.tight_layout()
    save('GOE-4-direction')


# ---------- Ground state ----------
@fig('GST-1-box')
def gst_box():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.8))
    x = np.linspace(0, 1, 400)
    cols = [INK, BLUE, GREEN, ORANGE]
    for n in range(1, 5):
        En = n ** 2
        axs[0].axhline(En, color=GREY, lw=0.6, ls=':')
        axs[0].plot(x, En + 0.9 * np.sin(n * np.pi * x), color=cols[n - 1], lw=2 if n == 1 else 1.3)
        axs[0].text(1.03, En, f'n={n}, {n - 1} node' + ('s' if n != 2 else ''), fontsize=7, va='center',
                    color=cols[n - 1])
    axs[0].plot([0, 0], [0, 17.5], color=INK, lw=2.5); axs[0].plot([1, 1], [0, 17.5], color=INK, lw=2.5)
    axs[0].set_xlim(-0.05, 1.45); axs[0].set_ylim(0, 17.5)
    axs[0].set_xlabel('$x/L$'); axs[0].set_ylabel(r'$E_n / E_1$  (wave functions offset)')
    axs[0].set_title('particle in a box: $E_n=n^2h^2/8mL^2$', fontsize=9)
    # harmonic oscillator
    xx = np.linspace(-4, 4, 400)
    axs[1].plot(xx, 0.5 * xx ** 2, color=GREY, lw=1.2)
    from numpy.polynomial.hermite import hermval
    import math
    for n in range(4):
        cc = np.zeros(n + 1); cc[n] = 1
        psi = hermval(xx, cc) * np.exp(-xx ** 2 / 2) / np.sqrt(2 ** n * math.factorial(n) * np.sqrt(np.pi))
        axs[1].axhline(n + 0.5, color=GREY, lw=0.6, ls=':')
        axs[1].plot(xx, n + 0.5 + 0.8 * psi, color=cols[n], lw=2 if n == 0 else 1.3)
    axs[1].annotate(r'ground state $E_0=\frac{1}{2}\hbar\omega$' + '\n(zero-point energy)', (0, 0.5), (1.6, 0.25),
                    fontsize=8, arrowprops=dict(arrowstyle='-', color=INK, lw=0.6))
    axs[1].set_xlim(-4, 4); axs[1].set_ylim(0, 4.4)
    axs[1].set_xlabel(r'$x\,\sqrt{m\omega/\hbar}$'); axs[1].set_ylabel(r'$E/\hbar\omega$')
    axs[1].set_title('harmonic oscillator', fontsize=9)
    f.tight_layout()
    save('GST-1-box')


def _gst_energy(x, psi):
    # <H> for H = -1/2 d2/dx2 + x^2/2 (units hbar = m = omega = 1), psi on a grid, normalised here
    dx = x[1] - x[0]
    nrm = np.sum(psi ** 2) * dx
    dpsi = np.gradient(psi, dx)
    return (0.5 * np.sum(dpsi ** 2) * dx + np.sum(0.5 * x ** 2 * psi ** 2) * dx) / nrm


@fig('GST-2-nodes')
def gst_nodes():
    x = np.linspace(-6, 6, 120001)
    psi = -x * np.exp(-x ** 2 / 2)             # first excited state, node at 0, E = 3/2
    c = 1.0
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    eps = 0.35
    defo = np.where(np.abs(x) > eps, np.abs(psi), np.abs(np.interp(eps, x, psi)))
    axs[0].plot(x, psi, color=GREY, lw=1.5, label=r'$\psi$ (node at 0), $E=1.5\,\hbar\omega$')
    axs[0].plot(x, np.abs(psi), color=BLUE, lw=1.2, ls='--', label=r'$|\psi|$: same energy')
    axs[0].plot(x, defo, color=RED, lw=2, label=r"$\psi'$: flattened on $[-\varepsilon,\varepsilon]$")
    axs[0].axvspan(-eps, eps, color=RED, alpha=0.08)
    axs[0].axhline(0, color=GREY, lw=0.5)
    axs[0].set_xlim(-3.5, 3.5); axs[0].set_xlabel(r'$x$'); axs[0].legend(fontsize=7, frameon=False, loc='lower left')
    axs[0].set_title(r'removing the node ($\varepsilon=0.35$, unnormalised)', fontsize=9)
    es = np.linspace(0.0, 0.6, 31)
    E = []
    for ep in es:
        if ep == 0:
            E.append(_gst_energy(x, np.abs(psi)))
        else:
            E.append(_gst_energy(x, np.where(np.abs(x) > ep, np.abs(psi), np.abs(np.interp(ep, x, psi)))))
    E = np.array(E)
    axs[1].plot(es, E, color=RED, lw=2, label=r"$\langle H\rangle$ of $\psi'$")
    axs[1].plot(es, 1.5 - (2 / np.sqrt(np.pi)) * es, color=INK, lw=1, ls='--',
                label=r'$1.5-\frac{2}{\sqrt{\pi}}\,\varepsilon$ (first order)')
    axs[1].axhline(0.5, color=GREEN, lw=1.2, label=r'true ground state, $0.5\,\hbar\omega$')
    axs[1].set_xlabel(r'$\varepsilon$'); axs[1].set_ylabel(r'energy ($\hbar\omega$)')
    axs[1].set_ylim(0.3, 1.6); axs[1].legend(fontsize=7, frameon=False, loc='upper right')
    axs[1].set_title('the energy drops linearly in $\\varepsilon$', fontsize=9)
    f.tight_layout()
    save('GST-2-nodes')


@fig('GST-3-hydrogen')
def gst_hydrogen():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6), gridspec_kw=dict(width_ratios=[1.4, 1]))
    r = np.linspace(0, 6, 600)
    axs[0].plot(r, np.exp(-2 * r), color=BLUE, lw=1.6, label=r'$|\psi_{1s}|^2 \propto e^{-2r/a_0}$')
    P = 4 * r ** 2 * np.exp(-2 * r)
    axs[0].plot(r, P, color=INK, lw=2, label=r'$P(r)=4\pi r^2|\psi|^2$ (per unit $r$)')
    axs[0].axvline(1, color=RED, lw=1, ls='--')
    axs[0].text(1.05, 0.85, r'peak at $r=a_0$', color=RED, fontsize=8)
    axs[0].axvline(1.5, color=GREEN, lw=1, ls=':')
    axs[0].text(1.55, 0.7, r'$\langle r\rangle=\frac{3}{2}a_0$', color=GREEN, fontsize=8)
    axs[0].set_xlabel(r'$r/a_0$'); axs[0].set_xlim(0, 6); axs[0].set_ylim(0, 1.05)
    axs[0].legend(fontsize=7, frameon=False, loc='upper right')
    axs[0].set_title('hydrogen 1s', fontsize=9)
    for n in range(1, 7):
        E = -13.6057 / n ** 2
        axs[1].plot([0, 1], [E, E], color=RED if n == 1 else INK, lw=2.2 if n == 1 else 1.2)
        if n <= 3:
            axs[1].text(1.05, E, f'n={n}: {E:.2f} eV', fontsize=8, va='center')
    axs[1].plot([0, 1], [0, 0], color=GREY, lw=1, ls='--'); axs[1].text(1.05, 0.3, 'ionisation (0)', fontsize=8)
    arrow(axs[1], (0.5, -13.6), (0.5, 0), c=GREEN, lw=1.5)
    axs[1].text(0.55, -7, '13.6 eV', color=GREEN, fontsize=8)
    axs[1].set_xlim(0, 2.2); axs[1].set_ylim(-14.5, 1.5); axs[1].set_xticks([])
    axs[1].set_ylabel('energy (eV)'); axs[1].set_title(r'$E_n=-13.6\,\mathrm{eV}/n^2$', fontsize=9)
    f.tight_layout()
    save('GST-3-hydrogen')


@fig('GST-4-caesium')
def gst_caesium():
    f, ax = plt.subplots(figsize=(6.4, 3.4))
    ax.plot([0, 1.4], [0, 0], color=INK, lw=2)
    ax.text(-0.05, 0, r'$6^2S_{1/2}$', ha='right', va='center', fontsize=10)
    for y, F, gF in ((1.0, 4, 1), (-1.0, 3, -1)):
        ax.plot([2.0, 3.4], [y, y], color=BLUE if F == 4 else RED, lw=2)
        ax.plot([1.4, 2.0], [0, y], color=GREY, lw=0.8, ls=':')
        ax.text(3.45, y, f'F = {F}', va='center', fontsize=9)
        for m in range(-F, F + 1):
            yy = y + 0.07 * gF * m
            ax.plot([4.3, 5.4], [yy, yy], color=BLUE if F == 4 else RED, lw=1)
        ax.plot([3.4, 4.3], [y, y], color=GREY, lw=0.6, ls=':')
    ax.annotate('', (2.7, 1.0), (2.7, -1.0), arrowprops=dict(arrowstyle='<->', color=GREEN, lw=1.6))
    ax.text(2.0, 0.15, '9 192 631 770 Hz\n(defines the second)', color=GREEN, fontsize=8, ha='right')
    ax.text(4.85, 1.55, 'small field:\nZeeman sublevels', fontsize=7, ha='center')
    ax.text(4.85, -1.55, r'clock uses $m_F=0 \leftrightarrow m_F=0$', fontsize=7, ha='center')
    ax.set_xlim(-0.8, 5.8); ax.set_ylim(-1.9, 1.9); ax.axis('off')
    ax.set_title('hyperfine splitting of the caesium-133 ground state (not to scale)', fontsize=9)
    save('GST-4-caesium')


# ---------- Gyromagnetic ratio ----------
_GYR_NUC = [('1H', 42.577478), ('2H', 6.536), ('3H', 45.415), ('3He', -32.434), ('7Li', 16.546),
            ('13C', 10.7084), ('14N', 3.077), ('15N', -4.316), ('17O', -5.772), ('19F', 40.078),
            ('23Na', 11.262), ('27Al', 11.103), ('29Si', -8.465), ('31P', 17.235), ('35Cl', 4.176),
            ('57Fe', 1.382), ('63Cu', 11.319), ('67Zn', 2.669), ('129Xe', -11.777)]


@fig('GYR-1-ring')
def gyr_ring():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.8))
    ax = axs[0]
    t = np.linspace(0, 2 * np.pi, 300)
    ax.plot(np.cos(t), 0.35 * np.sin(t), color=INK, lw=2)
    for th in (0.3, 2.0, 3.6, 5.0):
        P = np.array([np.cos(th), 0.35 * np.sin(th)]); T = np.array([-np.sin(th), 0.35 * np.cos(th)])
        T = T / np.linalg.norm(T)
        arrow(ax, P, P + 0.32 * T, c=BLUE, lw=1.6)
    arrow(ax, (0, 0), (0, 1.25), c=RED, lw=2.2)
    ax.text(0.06, 1.15, r'$\mathbf{L}=mvr\,\hat z$', color=RED, fontsize=10)
    arrow(ax, (0.25, 0), (0.25, 0.85), c=GREEN, lw=2.2)
    ax.text(0.31, 0.6, r'$\boldsymbol{\mu}=IA\,\hat z$', color=GREEN, fontsize=10)
    ax.plot([0, 1], [0, 0], color=GREY, lw=0.8, ls=':'); ax.text(0.45, -0.1, '$r$', fontsize=10)
    ax.text(-1.15, -0.62, r'$I=\frac{qv}{2\pi r},\ A=\pi r^2$' + '\n' + r'$\mu=\frac{qvr}{2}=\frac{q}{2m}L$', fontsize=9)
    ax.text(0.75, -0.45, '$q,\\ m$', color=BLUE, fontsize=10)
    ax.set_xlim(-1.3, 1.4); ax.set_ylim(-0.8, 1.45); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('charged ring: $\\gamma=q/2m$', fontsize=9)
    ax = axs[1]
    phi = np.radians(30)
    Lh = 1.3
    top = np.array([0, Lh * np.cos(phi)]); rr = Lh * np.sin(phi)
    ax.plot(rr * np.cos(t), top[1] + 0.3 * rr * np.sin(t), color=GREY, lw=1, ls='--')
    arrow(ax, (0, -0.2), (0, 1.55), c=INK, lw=1.4); ax.text(0.05, 1.5, r'$\mathbf{B}$', fontsize=11)
    tip = np.array([rr * np.cos(-0.5), top[1] + 0.3 * rr * np.sin(-0.5)])
    arrow(ax, (0, 0), tip, c=RED, lw=2.2); ax.text(tip[0] + 0.04, tip[1] - 0.12, r'$\mathbf{J},\ \boldsymbol{\mu}$', color=RED, fontsize=10)
    arrow(ax, tip, tip + np.array([0.28, 0.07]), c=BLUE, lw=1.8)
    ax.text(tip[0] + 0.3, tip[1] + 0.2, r'$\frac{d\mathbf{J}}{dt}=\boldsymbol{\mu}\times\mathbf{B}$', color=BLUE, fontsize=9)
    ax.plot([0, 0], [0, top[1]], color=GREY, lw=0.6)
    ax.text(0.04, 0.35, r'$\phi$', fontsize=10)
    ax.text(-1.05, -0.45, r'radius of the circle: $J\sin\phi$' + '\n' + r'$\omega=\frac{\mu B\sin\phi}{J\sin\phi}=\gamma B$', fontsize=9)
    ax.set_xlim(-1.1, 1.3); ax.set_ylim(-0.7, 1.7); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('Larmor precession ($\\gamma>0$)', fontsize=9)
    save('GYR-1-ring')


@fig('GYR-2-nuclei')
def gyr_nuclei():
    names = [n for n, _ in _GYR_NUC]; vals = [v for _, v in _GYR_NUC]
    order = np.argsort(vals)[::-1]
    f, ax = plt.subplots(figsize=(8.6, 3.6))
    cols = [BLUE if vals[i] > 0 else RED for i in order]
    ax.bar(range(len(order)), [vals[i] for i in order], color=cols)
    ax.set_xticks(range(len(order)))
    ax.set_xticklabels([names[i] for i in order], fontsize=8)
    for k, i in enumerate(order):
        ax.text(k, vals[i] + (1 if vals[i] > 0 else -1), f'{vals[i]:.1f}', ha='center',
                va='bottom' if vals[i] > 0 else 'top', fontsize=6.5)
    ax.axhline(0, color=INK, lw=0.8)
    ax.set_ylabel(r'$\bar\gamma=\gamma/2\pi$ (MHz/T)')
    ax.set_ylim(-40, 52)
    ax.text(len(order) - 0.5, 45, 'electron: -28 025 MHz/T\n(about 660 times the proton)', ha='right', fontsize=8)
    ax.set_title('gyromagnetic ratios of nuclei (blue: positive, red: negative)', fontsize=9)
    save('GYR-2-nuclei')


@fig('GYR-3-nmr')
def gyr_nmr():
    B = np.linspace(0, 12, 200)
    f, ax = plt.subplots(figsize=(6.8, 3.8))
    for n, g, c in (('1H', 42.577478, INK), ('19F', 40.078, ORANGE), ('31P', 17.235, GREEN),
                    ('13C', 10.7084, BLUE), ('2H', 6.536, GREY), ('15N', -4.316, RED)):
        ax.plot(B, abs(g) * B, color=c, lw=1.6, label=f'{n}' + (' (|γ|, γ<0)' if g < 0 else ''))
    for b in (1.5, 3.0, 7.0, 11.7):
        ax.axvline(b, color=GREY, lw=0.5, ls=':')
        ax.text(b + 0.1, 495, f'{b} T', fontsize=7, color=GREY)
    ax.annotate('1H at 1.5 T: 63.9 MHz', (1.5, 63.87), (0.2, 240), fontsize=7,
                arrowprops=dict(arrowstyle='-', lw=0.5))
    ax.annotate('1H at 11.7 T: 500 MHz\n("500 MHz spectrometer")', (11.74, 500), (6.2, 420), fontsize=7,
                arrowprops=dict(arrowstyle='-', lw=0.5))
    ax.set_xlabel('magnetic field $B$ (T)'); ax.set_ylabel(r'Larmor frequency $f=|\bar\gamma| B$ (MHz)')
    ax.set_xlim(0, 12); ax.set_ylim(0, 530); ax.legend(fontsize=7, frameon=False, loc='upper left')
    save('GYR-3-nmr')


@fig('GYR-4-qed')
def gyr_qed():
    a = 1 / 137.035999177; x = a / np.pi
    terms = [x / 2, -0.328478965579 * x ** 2, 1.181241456 * x ** 3, -1.9122457649 * x ** 4, 6.737 * x ** 5]
    meas = 0.00115965218059
    s = np.cumsum(terms)
    f, ax = plt.subplots(figsize=(6.8, 3.6))
    k = np.arange(1, 6)
    ax.semilogy(k, np.abs(s - meas), 'o-', color=INK, lw=1.6, label='|theory up to order $(\\alpha/\\pi)^n$ - measured|')
    ax.semilogy(k, np.abs(terms), 's--', color=BLUE, lw=1, label='size of the $n$-th term')
    ax.semilogy([6], [abs(s[-1] + 4.47e-12 - meas)], 'D', color=GREEN, ms=6,
                label=r'+ muon/tau loops, hadrons, weak ($4.5\times10^{-12}$)')
    ax.axhline(1.3e-13, color=RED, lw=1, ls=':', label='measurement uncertainty (2023)')
    ax.set_xticks([1, 2, 3, 4, 5, 6]); ax.set_xticklabels(['1', '2', '3', '4', '5', '5+'])
    ax.set_xlabel('order $n$ of the QED series')
    ax.set_ylabel(r'$a_e=(|g|-2)/2$')
    ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title('electron anomaly: each order brings theory closer to experiment', fontsize=9)
    save('GYR-4-qed')


# ---------- Hamiltonian (quantum mechanics) ----------
@fig('HAM-1-spectra')
def ham_spectra():
    f, ax = plt.subplots(figsize=(8.6, 4.0))
    cols = [INK, BLUE, RED, GREEN]
    titles = ['particle in a box\n$E_n\\propto n^2$', 'harmonic oscillator\n$E_n=(n+\\frac{1}{2})\\hbar\\omega$',
              'hydrogen\n$E_n=-13.6\\,\\mathrm{eV}/n^2$', 'rigid rotor\n$E_J=\\frac{\\hbar^2}{2I}J(J+1)$']
    levels = [([n ** 2 for n in range(1, 5)], [1] * 4),
              ([n + 0.5 for n in range(0, 7)], [1] * 7),
              ([-1 / n ** 2 for n in range(1, 7)], [n ** 2 for n in range(1, 7)]),
              ([J * (J + 1) for J in range(0, 5)], [2 * J + 1 for J in range(0, 5)])]
    for k, ((E, g), t) in enumerate(zip(levels, titles)):
        E = np.array(E, float)
        En = (E - E.min()) / (E.max() - E.min())
        x0 = 2.2 * k
        for e_, gg in zip(En, g):
            ax.plot([x0, x0 + 1.2], [e_, e_], color=cols[k], lw=2)
            if 1 < gg <= 9:
                ax.text(x0 + 1.25, e_, f'g={gg}', fontsize=6.5, va='center', color=cols[k])
        ax.text(x0 + 0.6, -0.17, t, ha='center', va='top', fontsize=8)
    ax.text(6.6 + 0.6, 1.05, 'degeneracy $g=2J+1$', ha='center', fontsize=7, color=GREEN)
    ax.text(4.4 + 0.6, 1.05, '$g=n^2$ (no spin)', ha='center', fontsize=7, color=RED)
    ax.set_xlim(-0.3, 8.6); ax.set_ylim(-0.45, 1.12); ax.axis('off')
    ax.set_title('the spectrum of the Hamiltonian = the possible results of an energy measurement (scaled)', fontsize=9)
    save('HAM-1-spectra')


@fig('HAM-2-variational')
def ham_variational():
    s = np.linspace(0.2, 2.5, 400)   # sigma in units sqrt(hbar/m omega)
    T = 1 / (8 * s ** 2); V = s ** 2 / 2
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.5))
    axs[0].plot(s, T, color=BLUE, lw=1.5, label=r'$\langle T\rangle=\hbar^2/8m\sigma^2$')
    axs[0].plot(s, V, color=GREEN, lw=1.5, label=r'$\langle V\rangle=m\omega^2\sigma^2/2$')
    axs[0].plot(s, T + V, color=INK, lw=2.2, label=r'$\langle H\rangle$')
    axs[0].axhline(0.5, color=RED, lw=1, ls='--', label=r'$\frac{1}{2}\hbar\omega$')
    axs[0].axhline(0, color=GREY, lw=0.8, ls=':', label=r'$V_{\min}=0$')
    axs[0].plot([np.sqrt(0.5)], [0.5], 'o', color=RED)
    axs[0].set_xlabel(r'width $\sigma$ of a Gaussian trial state ($\sqrt{\hbar/m\omega}$)')
    axs[0].set_ylabel(r'energy ($\hbar\omega$)'); axs[0].set_ylim(-0.1, 2.0)
    axs[0].legend(fontsize=7, frameon=False, loc='upper right')
    axs[0].set_title(r'$\langle H\rangle \geq \frac{1}{2}\hbar\omega > V_{\min}$', fontsize=9)
    x = np.linspace(-3, 3, 400)
    Vx = 0.5 * x ** 2 + 0.6 * np.exp(-4 * x ** 2) - 0.0
    axs[1].plot(x, Vx, color=GREY, lw=1.5, label='$V(x)$')
    # ground state numerically
    N = 800; xx = np.linspace(-6, 6, N); dx = xx[1] - xx[0]
    Vg = 0.5 * xx ** 2 + 0.6 * np.exp(-4 * xx ** 2)
    Hm = np.diag(1 / dx ** 2 + Vg) + np.diag(-0.5 / dx ** 2 * np.ones(N - 1), 1) + np.diag(-0.5 / dx ** 2 * np.ones(N - 1), -1)
    w, vv = np.linalg.eigh(Hm)
    psi = vv[:, 0] / np.sqrt(dx)
    axs[1].axhline(w[0], color=RED, lw=1.2, ls='--')
    axs[1].plot(xx, w[0] + 0.6 * psi ** 2, color=RED, lw=1.6, label=f'ground state, $E_0={w[0]:.3f}$')
    axs[1].axhline(Vg.min(), color=GREY, lw=0.8, ls=':')
    axs[1].text(-2.9, Vg.min() + 0.04, f'$V_{{\\min}}={Vg.min():.3f}$', fontsize=8, color=GREY)
    axs[1].set_xlim(-3, 3); axs[1].set_ylim(0, 2.5); axs[1].set_xlabel(r'$x$')
    axs[1].legend(fontsize=7, frameon=False, loc='upper center')
    axs[1].set_title('double-well-like potential: $E_0$ above the minimum', fontsize=9)
    f.tight_layout()
    save('HAM-2-variational')


@fig('HAM-3-twolevel')
def ham_twolevel():
    t = np.linspace(0, 4 * np.pi, 600)
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.4))
    for D, c in ((0.0, INK), (1.0, BLUE), (2.0, GREEN)):
        Om = 1.0
        W = np.sqrt(Om ** 2 + D ** 2)
        P = (Om / W) ** 2 * np.sin(W * t / 2) ** 2
        axs[0].plot(t, P, color=c, lw=1.8, label=f'$\\Delta/\\Omega={D:.0f}$')
    axs[0].set_xlabel(r'$\Omega t$'); axs[0].set_ylabel(r'$|a_2(t)|^2$')
    axs[0].legend(fontsize=7, frameon=False, loc='upper right'); axs[0].set_ylim(0, 1.25)
    axs[0].set_title('two-level system: Rabi oscillations', fontsize=9)
    # Hamilton's equations: detuned case, exact propagation
    Om, D = 1.0, 1.0
    Hm = np.array([[0, Om / 2], [Om / 2, D]], complex)
    w, V = np.linalg.eigh(Hm)
    psi = np.array([V @ (np.exp(-1j * w * tt) * (V.conj().T @ np.array([1, 0], complex))) for tt in t])
    a1, a2 = psi[:, 0], psi[:, 1]
    axs[1].plot(a1.real, a1.imag, color=INK, lw=2, label=r'$a_1(t)$')
    axs[1].plot(a2.real, a2.imag, color=RED, lw=2, label=r'$a_2(t)$')
    axs[1].plot(np.cos(t), np.sin(t), color=GREY, lw=0.6, ls=':')
    Hexp = np.real(np.einsum('ti,ij,tj->t', psi.conj(), Hm, psi))
    axs[1].text(-1.25, -1.22, f'spread of <H>(t): {np.ptp(Hexp):.0e} (conserved)', fontsize=7)
    axs[1].set_aspect('equal'); axs[1].set_xlim(-1.3, 1.3); axs[1].set_ylim(-1.3, 1.3)
    axs[1].set_xlabel('Re'); axs[1].set_ylabel('Im')
    axs[1].legend(fontsize=7, frameon=False, loc='upper right')
    axs[1].set_title(r'$\Delta=\Omega$: the coordinates $a_n(t)$ in the complex plane', fontsize=9)
    f.tight_layout()
    save('HAM-3-twolevel')


@fig('HAM-4-degeneracy')
def ham_degeneracy():
    f, axs = plt.subplots(1, 2, figsize=(8.6, 3.6))
    ax = axs[0]
    th = np.linspace(0, 2 * np.pi, 300)
    for kk, c in ((1.0, BLUE), (1.6, GREEN)):
        ax.plot(kk * np.cos(th), kk * np.sin(th), color=c, lw=1.5)
        ax.text(kk * 0.72, -kk * 0.72 - 0.15, f'$E\\propto k^2$', color=c, fontsize=8)
    for a in (0, 0.9, 2.2):
        arrow(ax, (0, 0), (1.6 * np.cos(a), 1.6 * np.sin(a)), c=GREEN, lw=1.4)
    ax.annotate('', (1.6 * np.cos(0.9), 1.6 * np.sin(0.9)), (1.6, 0.0),
                arrowprops=dict(arrowstyle='->', color=RED, lw=1.2, connectionstyle='arc3,rad=0.3'))
    ax.text(1.75, 0.75, 'rotation $U$', color=RED, fontsize=8)
    ax.set_xlabel('$k_x$'); ax.set_ylabel('$k_y$'); ax.set_aspect('equal')
    ax.set_xlim(-2.1, 2.6); ax.set_ylim(-2.1, 2.1)
    ax.set_title('free particle: all $\\mathbf{k}$ on a circle are degenerate', fontsize=9)
    ax = axs[1]
    ax.plot([0, 1], [1, 1], color=INK, lw=2.2); ax.plot([0, 1], [2, 2], color=INK, lw=2.2)
    ax.text(1.1, 1, r'$|1\rangle$, $U|1\rangle=+|1\rangle$', va='center', fontsize=9)
    ax.text(1.1, 2, r'$|2\rangle$, $U|2\rangle=-|2\rangle$', va='center', fontsize=9)
    ax.text(0.0, 2.75, r'$H=\mathrm{diag}(1,2)$, $U=\mathrm{diag}(1,-1)$', fontsize=9)
    ax.text(0.0, 0.25, '$[U,H]=0$, $U\\neq I$, yet no degeneracy:\n$U$ only multiplies each eigenstate by a phase',
            fontsize=8, color=RED)
    ax.set_xlim(-0.1, 3.2); ax.set_ylim(0, 3.1); ax.axis('off')
    ax.set_title('a commuting unitary is not enough', fontsize=9)
    f.tight_layout()
    save('HAM-4-degeneracy')


# ---------- Hamiltonian fluid mechanics ----------
def _hfm_run(amp, T=0.9, N=400, L=4.0, c=1.0, dt=None, snaps=(0, 0.3, 0.6, 0.9)):
    dx = L / N
    x = (np.arange(N) + 0.5) * dx
    rho = 1.0 + amp * np.exp(-((x - L / 2) / 0.12) ** 2)
    phi = np.zeros(N)

    def rhs(r, p):
        u = (np.roll(p, -1) - p) / dx                 # u_{i+1/2}
        rh = 0.5 * (r + np.roll(r, -1))               # rho_{i+1/2}
        flux = rh * u
        dr = (np.roll(flux, 1) - flux) / dx           # = dH/dphi_i / dx
        dp = -(0.25 * (u ** 2 + np.roll(u, 1) ** 2) + c ** 2 * (np.log(r) + 1))
        return dr, dp

    def energy(r, p):
        u = (np.roll(p, -1) - p) / dx
        rh = 0.5 * (r + np.roll(r, -1))
        return np.sum(0.5 * rh * u ** 2 + c ** 2 * r * np.log(r)) * dx

    dt = dt or 0.25 * dx / c
    out, E, ts, M = {}, [], [], []
    t = 0.0
    steps = int(round(T / dt))
    for n in range(steps + 1):
        for s in snaps:
            if abs(t - s) < dt / 2 and s not in out:
                out[s] = rho.copy()
        if n % 5 == 0:
            E.append(energy(rho, phi)); ts.append(t); M.append(np.sum(rho) * dx)
        k1 = rhs(rho, phi)
        k2 = rhs(rho + dt / 2 * k1[0], phi + dt / 2 * k1[1])
        k3 = rhs(rho + dt / 2 * k2[0], phi + dt / 2 * k2[1])
        k4 = rhs(rho + dt * k3[0], phi + dt * k3[1])
        rho = rho + dt / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        phi = phi + dt / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        t += dt
    return x, out, np.array(ts), np.array(E), np.array(M)


@fig('HFM-1-sound')
def hfm_sound():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6), sharey=False)
    cols = [GREY, BLUE, GREEN, INK]
    for ax, amp, ttl in ((axs[0], 0.02, 'small pulse: two sound waves at speed $c$'),
                         (axs[1], 0.6, 'large pulse: the fronts steepen')):
        x, out, *_ = _hfm_run(amp)
        for (s, r), col in zip(sorted(out.items()), cols):
            ax.plot(x, (r - 1) / amp, color=col, lw=1.6, label=f't = {s:.1f}')
        if amp < 0.1:
            for s in (0.3, 0.6, 0.9):
                for sg in (-1, 1):
                    ax.axvline(2 + sg * s, color=RED, lw=0.6, ls=':')
            ax.text(2.95, 0.6, '$x=L/2\\pm ct$', color=RED, fontsize=7)
        ax.set_xlabel('$x$'); ax.set_ylabel(r'$(\rho-\rho_0)/A$'); ax.set_xlim(0.6, 3.4)
        ax.set_title(ttl, fontsize=9); ax.legend(fontsize=7, frameon=False, loc='upper right')
    f.tight_layout()
    save('HFM-1-sound')


@fig('HFM-2-conservation')
def hfm_conservation():
    f, ax = plt.subplots(figsize=(6.6, 3.4))
    for amp, col in ((0.02, BLUE), (0.6, INK)):
        x, out, ts, E, M = _hfm_run(amp, T=0.9)
        ax.semilogy(ts[1:], np.abs(E[1:] - E[0]) / abs(E[0]) + 1e-17, color=col, lw=1.6,
                    label=f'energy $H$, A = {amp}')
        ax.semilogy(ts[1:], np.abs(M[1:] - M[0]) / M[0] + 1e-17, color=col, lw=1, ls='--',
                    label=f'mass, A = {amp}')
    ax.set_xlabel('time'); ax.set_ylabel('relative change')
    ax.set_ylim(1e-17, 1e-5)
    ax.legend(fontsize=7, frameon=False, loc='upper left', ncol=2)
    ax.set_title('the discretised Hamiltonian system conserves mass exactly and $H$ to RK4 accuracy', fontsize=8)
    save('HFM-2-conservation')


# ---------- Heat pump and refrigeration cycle ----------
def _hpr_cycle(Te=273.15, Tc=318.15, fluid='Propane'):
    import CoolProp.CoolProp as CP
    pe = CP.PropsSI('P', 'T', Te, 'Q', 1, fluid); pc = CP.PropsSI('P', 'T', Tc, 'Q', 0, fluid)
    s1 = CP.PropsSI('S', 'T', Te, 'Q', 1, fluid); h1 = CP.PropsSI('H', 'T', Te, 'Q', 1, fluid)
    h2 = CP.PropsSI('H', 'P', pc, 'S', s1, fluid); T2 = CP.PropsSI('T', 'P', pc, 'S', s1, fluid)
    h3 = CP.PropsSI('H', 'T', Tc, 'Q', 0, fluid); s3 = CP.PropsSI('S', 'T', Tc, 'Q', 0, fluid)
    s4 = CP.PropsSI('S', 'P', pe, 'H', h3, fluid)
    return dict(pe=pe, pc=pc, s1=s1, h1=h1, h2=h2, T2=T2, h3=h3, s3=s3, s4=s4, Te=Te, Tc=Tc, CP=CP, f=fluid)


@fig('HPR-1-vapour')
def hpr_vapour():
    d = _hpr_cycle(); CP = d['CP']; fl = d['f']
    Tcrit = CP.PropsSI('Tcrit', fl)
    Ts = np.linspace(200, Tcrit - 0.05, 300)
    sl = [CP.PropsSI('S', 'T', T, 'Q', 0, fl) / 1e3 for T in Ts]
    sv = [CP.PropsSI('S', 'T', T, 'Q', 1, fl) / 1e3 for T in Ts]
    f, axs = plt.subplots(1, 2, figsize=(9.2, 3.9))
    ax = axs[0]
    ax.plot(sl, Ts - 273.15, color=GREY, lw=1.2); ax.plot(sv, Ts - 273.15, color=GREY, lw=1.2)
    # 1 -> 2 isentropic compression
    ax.plot([d['s1'] / 1e3] * 2, [d['Te'] - 273.15, d['T2'] - 273.15], color=RED, lw=2)
    # 2 -> 3 at condenser pressure: desuperheat then condense
    s23 = np.linspace(d['s1'], d['s3'], 60)
    T23 = [CP.PropsSI('T', 'P', d['pc'], 'S', s, fl) - 273.15 for s in s23]
    ax.plot(s23 / 1e3, T23, color=ORANGE, lw=2)
    # 3 -> 4 throttling (isenthalpic, irreversible): dashed
    h3 = d['h3']; ps = np.linspace(d['pc'], d['pe'], 40)
    s34 = [CP.PropsSI('S', 'P', p, 'H', h3, fl) / 1e3 for p in ps]
    T34 = [CP.PropsSI('T', 'P', p, 'H', h3, fl) - 273.15 for p in ps]
    ax.plot(s34, T34, color=GREEN, lw=1.6, ls='--')
    # 4 -> 1 evaporation
    ax.plot([d['s4'] / 1e3, d['s1'] / 1e3], [d['Te'] - 273.15] * 2, color=BLUE, lw=2)
    for (s, T, lab, dx, dy) in ((d['s1'], d['Te'], '1', 0.03, -6), (d['s1'], d['T2'], '2', 0.03, 1),
                                (d['s3'], d['Tc'], '3', -0.12, 2), (d['s4'], d['Te'], '4', -0.05, -7)):
        ax.plot(s / 1e3, T - 273.15, 'o', color=INK, ms=4); ax.text(s / 1e3 + dx, T - 273.15 + dy, lab, fontsize=10)
    ax.set_xlabel('specific entropy $s$ (kJ/kg K)'); ax.set_ylabel(r'$T$ ($^\circ$C)')
    ax.set_xlim(0.8, 2.7); ax.set_ylim(-30, 110)
    ax.set_title('ideal cycle, propane (R290), 0 / 45 $^\\circ$C', fontsize=9)
    ax.text(1.75, 70, '1-2 compressor\n2-3 condenser\n3-4 expansion valve\n4-1 evaporator', fontsize=7)
    # p-h diagram
    ax = axs[1]
    hl = [CP.PropsSI('H', 'T', T, 'Q', 0, fl) / 1e3 for T in Ts]
    hv = [CP.PropsSI('H', 'T', T, 'Q', 1, fl) / 1e3 for T in Ts]
    pp = [CP.PropsSI('P', 'T', T, 'Q', 0, fl) / 1e5 for T in Ts]
    ax.semilogy(hl, pp, color=GREY, lw=1.2); ax.semilogy(hv, pp, color=GREY, lw=1.2)
    H = np.array([d['h1'], d['h2'], d['h3'], d['h3'], d['h1']]) / 1e3
    P = np.array([d['pe'], d['pc'], d['pc'], d['pe'], d['pe']]) / 1e5
    cols = [RED, ORANGE, GREEN, BLUE]
    for k in range(4):
        ax.semilogy(H[k:k + 2], P[k:k + 2], color=cols[k], lw=2, ls='--' if k == 2 else '-')
    qL = (d['h1'] - d['h3']) / 1e3; w = (d['h2'] - d['h1']) / 1e3; qH = (d['h2'] - d['h3']) / 1e3
    ax.text(330, 2.3, f'$q_L$ = {qL:.0f} kJ/kg', color=BLUE, fontsize=8)
    ax.text(330, 25, f'$q_H$ = {qH:.0f} kJ/kg', color=ORANGE, fontsize=8)
    ax.text(600, 8, f'$w$ = {w:.0f} kJ/kg', color=RED, fontsize=8)
    ax.text(150, 1.25, f'COP$_R$ = {qL / w:.2f}, COP$_{{HP}}$ = {qH / w:.2f}\nCarnot: 6.07 and 7.07', fontsize=8)
    ax.set_xlabel('specific enthalpy $h$ (kJ/kg)'); ax.set_ylabel('pressure (bar)')
    ax.set_xlim(100, 700); ax.set_ylim(1, 50)
    ax.set_title('the same cycle on the $p$-$h$ diagram', fontsize=9)
    f.tight_layout()
    save('HPR-1-vapour')


@fig('HPR-2-cop')
def hpr_cop():
    lift = np.linspace(5, 80, 300)
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    for TL, col in ((273.15 - 10, BLUE), (273.15, GREEN), (273.15 + 10, ORANGE)):
        TH = TL + lift
        axs[0].plot(lift, TH / (TH - TL), color=col, lw=1.8, label=f'$T_L$ = {TL - 273.15:.0f} $^\\circ$C')
    axs[0].set_yscale('log'); axs[0].set_xlabel(r'temperature lift $T_H-T_L$ (K)')
    axs[0].set_ylabel(r'COP$_{HP,\mathrm{Carnot}}=T_H/(T_H-T_L)$')
    axs[0].plot(45, 318.15 / 45, 'o', color=INK)
    axs[0].annotate('0 -> 45 C: Carnot 7.07,\nideal R290 cycle 5.61', (45, 7.07), (50, 15), fontsize=7,
                    arrowprops=dict(arrowstyle='-', lw=0.5))
    axs[0].legend(fontsize=7, frameon=False)
    axs[0].set_title('the Carnot limit falls with the lift', fontsize=9)
    # energy flow bars
    ax = axs[1]
    W, QL = 1.0, 4.61
    ax.bar([0], [QL], color=BLUE, width=0.5); ax.bar([0], [W], bottom=[QL], color=RED, width=0.5)
    ax.bar([1], [QL + W], color=ORANGE, width=0.5)
    ax.text(0, QL / 2, '$Q_L$\nfrom the\ncold side', ha='center', va='center', color='white', fontsize=8)
    ax.text(0, QL + W / 2, '$W$', ha='center', va='center', color='white', fontsize=9)
    ax.text(1, (QL + W) / 2, '$|Q_H|=Q_L+W$\nto the\nwarm side', ha='center', va='center', color='white', fontsize=8)
    ax.set_xticks([0, 1]); ax.set_xticklabels(['in', 'out'])
    ax.set_ylabel('energy per unit work')
    ax.set_title('first law: COP$_{HP}$ = 1 + COP$_R$', fontsize=9)
    f.tight_layout()
    save('HPR-2-cop')


@fig('HPR-3-carnot-brayton')
def hpr_carnot_brayton():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    TL, TH, s1, s2 = 1.0, 1.4, 1.0, 2.0
    ax.fill([s1, s2, s2, s1], [TL, TL, TH, TH], color=RED, alpha=0.12)
    ax.fill_between([s1, s2], [0.6, 0.6], [TL, TL], color=BLUE, alpha=0.15)
    xs = [s1, s2, s2, s1, s1]; ys = [TL, TL, TH, TH, TL]
    for k, col in zip(range(4), (BLUE, RED, ORANGE, GREEN)):
        arrow(ax, (xs[k], ys[k]), (xs[k + 1], ys[k + 1]), c=col, lw=2)
    ax.text(1.5, 0.8, '$Q_L=T_L\\Delta s$', ha='center', fontsize=9, color=BLUE)
    ax.text(1.5, 1.2, '$W=(T_H-T_L)\\Delta s$', ha='center', fontsize=9, color=RED)
    ax.text(0.65, TL, '$T_L$', fontsize=9, va='center'); ax.text(0.65, TH, '$T_H$', fontsize=9, va='center')
    ax.set_xlim(0.6, 2.3); ax.set_ylim(0.6, 1.6); ax.set_xticks([]); ax.set_yticks([])
    ax.set_xlabel('$s$'); ax.set_ylabel('$T$')
    ax.set_title('reversed Carnot: COP$_R=T_L/(T_H-T_L)$', fontsize=9)
    ax = axs[1]
    g = 1.4; r = 3.0 ** ((g - 1) / g)
    T1, T3 = 1.0, 1.15
    T2, T4 = T1 * r, T3 / r
    cp = 1.0
    sA = 0.0; sB = cp * np.log(T3 / T4)
    TT = np.linspace(T4, T1, 50); ax.plot(sA + cp * np.log(TT / T4), TT, color=BLUE, lw=2)
    ax.plot([sA + np.log(T1 / T4)] * 2, [T1, T2], color=RED, lw=2)
    TT = np.linspace(T2, T3, 50); ax.plot(sA + np.log(T1 / T4) + cp * np.log(TT / T2), TT, color=ORANGE, lw=2)
    ax.plot([0, 0], [T3, T4], color=GREEN, lw=2)
    for (s, T, lab) in ((np.log(T1 / T4), T1, '1'), (np.log(T1 / T4), T2, '2'), (0, T3, '3'), (0, T4, '4')):
        ax.plot(s, T, 'o', color=INK, ms=4); ax.text(s + 0.01, T + 0.01, lab, fontsize=9)
    ax.axhline(T1, color=BLUE, lw=0.6, ls=':'); ax.axhline(T3, color=ORANGE, lw=0.6, ls=':')
    ax.text(0.06, T1 - 0.03, 'cold space $T_1$', fontsize=7, color=BLUE)
    ax.text(0.03, T3 + 0.012, 'ambient $T_3$', fontsize=7, color=ORANGE)
    ax.set_xlabel('$s$ ($c_p$ units)'); ax.set_ylabel('$T/T_1$')
    ax.set_title(f'reversed Brayton (pressure ratio 3): COP = {1 / (r - 1):.2f}\nCarnot between $T_1$ and $T_3$: {T1 / (T3 - T1):.1f}', fontsize=8)
    f.tight_layout()
    save('HPR-3-carnot-brayton')


@fig('HPR-4-absorption')
def hpr_absorption():
    f, ax = plt.subplots(figsize=(9.4, 4.0))

    def box(x, y, w, h, txt, col):
        ax.add_patch(Rectangle((x, y), w, h, fc='white', ec=col, lw=1.8))
        ax.text(x + w / 2, y + h / 2, txt, ha='center', va='center', fontsize=8)
    box(0.2, 2.6, 1.6, 0.8, 'condenser\n(high p)', ORANGE)
    box(0.2, 0.2, 1.6, 0.8, 'evaporator\n(low p)', BLUE)
    box(3.4, 2.6, 1.8, 0.8, 'generator\n(heat in)', RED)
    box(3.4, 0.2, 1.8, 0.8, 'absorber\n(heat out)', GREEN)
    arrow(ax, (3.4, 3.0), (1.8, 3.0), c=INK); ax.text(2.6, 3.1, 'NH$_3$ vapour', ha='center', fontsize=7)
    arrow(ax, (1.0, 2.6), (1.0, 1.0), c=INK); ax.text(1.05, 1.8, 'liquid, valve', fontsize=7)
    arrow(ax, (1.8, 0.6), (3.4, 0.6), c=INK); ax.text(2.6, 0.7, 'NH$_3$ vapour', ha='center', fontsize=7)
    arrow(ax, (4.0, 1.0), (4.0, 2.6), c=INK); ax.text(3.45, 1.8, 'strong\nsolution,\npump', fontsize=7)
    arrow(ax, (4.6, 2.6), (4.6, 1.0), c=GREY); ax.text(4.65, 1.8, 'weak\nsolution,\nvalve', fontsize=7)
    arrow(ax, (4.3, 4.0), (4.3, 3.4), c=RED, lw=2); ax.text(4.35, 3.75, '$Q_G$', color=RED, fontsize=9)
    arrow(ax, (1.0, 3.4), (1.0, 4.0), c=ORANGE, lw=2); ax.text(1.05, 3.75, '$Q_C$', color=ORANGE, fontsize=9)
    arrow(ax, (1.0, -0.4), (1.0, 0.2), c=BLUE, lw=2); ax.text(1.05, -0.25, '$Q_L$', color=BLUE, fontsize=9)
    arrow(ax, (4.3, 0.2), (4.3, -0.4), c=GREEN, lw=2); ax.text(4.35, -0.25, '$Q_A$', color=GREEN, fontsize=9)
    ax.plot([2.9, 2.9], [-0.5, 4.1], color=GREY, lw=0.8, ls=':')
    ax.text(5.6, 2.9, 'the generator-absorber pair\nreplaces the compressor:\nit "compresses" the vapour\nby dissolving it at low pressure,\npumping the liquid,\nand boiling it off at high pressure', fontsize=7.5, va='center')
    ax.text(5.6, 0.6, 'ideal (reversible) COP with\nheat in at $T_G$, cold at $T_L$,\nambient at $T_0$:\n' +
            r'$\mathrm{COP}=\left(1-\frac{T_0}{T_G}\right)\frac{T_L}{T_0-T_L}$', fontsize=7.5, va='center')
    ax.set_xlim(0, 9.0); ax.set_ylim(-0.6, 4.3); ax.axis('off')
    ax.set_title('absorption refrigeration cycle (ammonia-water)', fontsize=9)
    save('HPR-4-absorption')


# ---------- Helium atom ----------
@fig('HEA-1-levels')
def hea_levels():
    # excitation energies above the ground state (eV), NIST ASD, rounded
    para = [('1¹S', 0.0), ('2¹S', 20.616), ('2¹P', 21.218), ('3¹S', 22.920), ('3¹P', 23.087), ('3¹D', 23.074)]
    ortho = [('2³S', 19.820), ('2³P', 20.964), ('3³S', 22.718), ('3³P', 23.007), ('3³D', 23.074)]
    f, axs = plt.subplots(1, 2, figsize=(9.0, 4.0), gridspec_kw=dict(width_ratios=[1, 1.5]))
    ax = axs[0]
    for lab, E in para:
        ax.plot([0, 1], [E, E], color=BLUE, lw=2)
    for lab, E in ortho:
        ax.plot([1.6, 2.6], [E, E], color=RED, lw=2)
    ax.axhline(24.587, color=GREY, lw=1, ls='--'); ax.text(0.05, 24.8, 'ionisation 24.587 eV', fontsize=7)
    ax.text(0.5, -3.2, 'parahelium\n(singlet, S=0)', ha='center', fontsize=8, color=BLUE)
    ax.text(2.1, -3.2, 'orthohelium\n(triplet, S=1)', ha='center', fontsize=8, color=RED)
    ax.text(1.05, 0, '1¹S', fontsize=8, va='center')
    ax.text(2.65, 19.82, '2³S (metastable)', fontsize=7, va='center')
    ax.set_xlim(-0.2, 3.9); ax.set_ylim(-5, 26); ax.set_xticks([]); ax.set_ylabel('energy above the ground state (eV)')
    ax.set_title('term scheme (no 1³S state)', fontsize=9)
    ax = axs[1]
    for k, (lab, E) in enumerate(para[1:]):
        pass
    lv = [('2S', 20.616, 19.820), ('2P', 21.218, 20.964), ('3S', 22.920, 22.718), ('3P', 23.087, 23.007)]
    for k, (lab, Es, Et) in enumerate(lv):
        ax.plot([k - 0.3, k + 0.3], [Es, Es], color=BLUE, lw=2.2)
        ax.plot([k - 0.3, k + 0.3], [Et, Et], color=RED, lw=2.2)
        ax.annotate('', (k + 0.35, Et), (k + 0.35, Es), arrowprops=dict(arrowstyle='<->', lw=0.8))
        ax.text(k + 0.4, (Es + Et) / 2, f'{1000 * (Es - Et):.0f} meV', fontsize=7, va='center')
    ax.set_xticks(range(4)); ax.set_xticklabels(['1s2s', '1s2p', '1s3s', '1s3p'])
    ax.set_ylabel('eV'); ax.set_ylim(19.5, 23.4)
    ax.plot([], [], color=BLUE, lw=2, label='singlet'); ax.plot([], [], color=RED, lw=2, label='triplet')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('the triplet is always lower: exchange splitting $2J$', fontsize=9)
    f.tight_layout()
    save('HEA-1-levels')


@fig('HEA-2-approximations')
def hea_approx():
    E1 = -13.6057
    Z = np.linspace(1.2, 2.3, 300)
    E = (-2 * Z ** 2 + 27 * Z / 4) * E1
    f, axs = plt.subplots(1, 2, figsize=(9.2, 3.7))
    ax = axs[0]
    ax.plot(Z, E, color=INK, lw=2, label=r'$\langle H\rangle(Z)=(-2Z^2+\frac{27}{4}Z)E_1$')
    zm = 27 / 16
    ax.plot(zm, 2 * zm ** 2 * E1, 'o', color=RED)
    ax.annotate(f'Z = 27/16 = {zm:.4f}\n{2 * zm ** 2 * E1:.2f} eV', (zm, 2 * zm ** 2 * E1), (1.25, -72.5), fontsize=8,
                arrowprops=dict(arrowstyle='-', lw=0.5))
    ax.axhline(-79.005, color=GREEN, lw=1.2, ls='--', label='measured: -79.005 eV')
    ax.plot(2, (-8 + 13.5) * E1, 's', color=BLUE, label='Z = 2 (first-order perturbation)')
    ax.set_xlabel('effective charge $Z$'); ax.set_ylabel('energy (eV)')
    ax.set_ylim(-80, -70); ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title('variational method', fontsize=9)
    ax = axs[1]
    labs = ['no e-e\nrepulsion', '1st-order\nperturbation', 'variational\n(screened)', 'Hartree-Fock\nlimit', 'exact\n(non-rel.)', 'measured']
    vals = [-108.85, -74.83, -77.49, -77.87, -79.004, -79.005]
    cols = [GREY, BLUE, ORANGE, GREEN, INK, RED]
    ax.barh(range(len(vals)), [-v for v in vals], color=cols)
    for k, v in enumerate(vals):
        ax.text(-v + 0.5, k, f'{v:.2f}', va='center', fontsize=8)
    ax.set_yticks(range(len(vals))); ax.set_yticklabels(labs, fontsize=7)
    ax.set_xlim(70, 115); ax.invert_yaxis()
    ax.set_xlabel('binding energy of both electrons (eV)')
    ax.set_title('ground-state energy: the ladder of approximations', fontsize=9)
    f.tight_layout()
    save('HEA-2-approximations')


def _hea_mc(sign, Z=2.0, nw=20000, nsteps=2000, seed=3):
    rng = np.random.default_rng(seed)

    def phi1(r):
        return np.exp(-Z * r)

    def phi2(r):
        return (2 - Z * r) * np.exp(-Z * r / 2)

    def psi(x1, x2):
        r1 = np.linalg.norm(x1, axis=1); r2 = np.linalg.norm(x2, axis=1)
        return phi1(r1) * phi2(r2) + sign * phi1(r2) * phi2(r1)
    x1 = rng.normal(scale=0.6, size=(nw, 3)); x2 = rng.normal(scale=1.5, size=(nw, 3))
    p = psi(x1, x2) ** 2
    out = []
    for n in range(nsteps):
        y1 = x1 + rng.normal(scale=0.35, size=(nw, 3)); y2 = x2 + rng.normal(scale=0.35, size=(nw, 3))
        q = psi(y1, y2) ** 2
        acc = rng.random(nw) < q / np.maximum(p, 1e-300)
        x1[acc] = y1[acc]; x2[acc] = y2[acc]; p[acc] = q[acc]
        if n > 400 and n % 10 == 0:
            out.append(np.linalg.norm(x1 - x2, axis=1))
    return np.concatenate(out)


@fig('HEA-3-exchange')
def hea_exchange():
    f, ax = plt.subplots(figsize=(6.8, 3.6))
    Ha = 27.211386
    bins = np.linspace(0, 8, 81)
    for sign, col, lab in ((+1, BLUE, 'singlet (symmetric space)'), (-1, RED, 'triplet (antisymmetric space)')):
        r12 = _hea_mc(sign)
        h, e = np.histogram(r12, bins=bins, density=True)
        c = 0.5 * (e[1:] + e[:-1])
        inv = np.mean(1 / r12) * Ha
        ax.plot(c, h, color=col, lw=2, label=f'{lab}: <1/r12> = {inv:.2f} eV')
    ax.text(4.2, 0.26, f'exact: I + J = {11.422 + 1.194:.2f} eV,  I - J = {11.422 - 1.194:.2f} eV', fontsize=8)
    ax.set_xlabel(r'distance between the electrons $r_{12}$ ($a_0$)'); ax.set_ylabel('probability density')
    ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title('1s2s helium (Z = 2, no screening): the triplet keeps the electrons apart', fontsize=9)
    save('HEA-3-exchange')


# ---------- Hierarchy problem ----------
@fig('HIE-1-scales')
def hie_scales():
    items = [('neutrino (~0.05 eV)', 5e-11), ('electron', 5.11e-4), ('proton', 0.938), ('W boson', 80.37),
             ('Higgs boson', 125.2), ('top quark', 172.6), ('LHC collisions (13.6 TeV)', 1.36e4),
             ('grand unification (~2e16)', 2e16), ('reduced Planck mass', 2.435e18), ('Planck mass', 1.221e19)]
    f, ax = plt.subplots(figsize=(8.4, 3.6))
    for k, (lab, m) in enumerate(items):
        col = RED if 'Higgs' in lab else (INK if m < 1e5 else BLUE)
        ax.plot(np.log10(m), 0, 'o', color=col, ms=6)
        ax.annotate(lab, (np.log10(m), 0), (np.log10(m), 0.35 + 0.28 * (k % 4)), rotation=0, fontsize=7,
                    ha='right' if 'reduced' in lab else 'center', arrowprops=dict(arrowstyle='-', lw=0.4, color=GREY))
    ax.annotate('', (np.log10(1.221e19), -0.35), (np.log10(125.2), -0.35),
                arrowprops=dict(arrowstyle='<->', color=RED, lw=1.4))
    ax.text((np.log10(125.2) + 19.1) / 2, -0.55, 'about 17 orders of magnitude: $M_{Pl}/m_H\\approx10^{17}$',
            ha='center', fontsize=8, color=RED)
    ax.set_yticks([]); ax.set_ylim(-0.8, 1.6); ax.set_xlim(-12, 21)
    ax.set_xlabel(r'$\log_{10}$(mass / GeV)')
    ax.spines['left'].set_visible(False)
    ax.set_title('the mass scales of particle physics', fontsize=9)
    save('HIE-1-scales')


@fig('HIE-2-tuning')
def hie_tuning():
    yt, mh = 0.992, 125.2
    L = np.logspace(3, 19.1, 300)
    dm2 = 3 * yt ** 2 / (8 * np.pi ** 2) * L ** 2
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    ax.loglog(L, dm2 / mh ** 2, color=INK, lw=2, label=r'$|\Delta m_H^2|/m_H^2$, top loop')
    ax.axhline(1, color=GREY, lw=0.8, ls=':')
    for Lx, t in ((1e4, '10 TeV'), (1.221e19, 'Planck')):
        v = 3 * yt ** 2 / (8 * np.pi ** 2) * Lx ** 2 / mh ** 2
        ax.plot(Lx, v, 'o', color=RED, ms=4)
        ax.annotate(f'{t}: 1 part in {v:.0e}', (Lx, v), (Lx / 3e3 if Lx > 1e10 else Lx * 10, v / 30 if Lx > 1e10 else v * 30),
                    fontsize=7, arrowprops=dict(arrowstyle='-', lw=0.5))
    ax.set_xlabel(r'cutoff $\Lambda_{UV}$ (GeV)'); ax.set_ylabel('required cancellation')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title(r'$\Delta m_H^2=-\frac{3y_t^2}{8\pi^2}\Lambda^2$: the fine-tuning grows as $\Lambda^2$', fontsize=8)
    ax = axs[1]
    Lam = 2e16
    ms = np.logspace(2.5, 4.5, 200)
    res = 3 * yt ** 2 / (8 * np.pi ** 2) * ms ** 2 * np.log(Lam ** 2 / ms ** 2)
    ax.loglog(ms / 1e3, res / mh ** 2, color=BLUE, lw=2, label='with stops (supersymmetry)')
    ax.axhline(3 * yt ** 2 / (8 * np.pi ** 2) * Lam ** 2 / mh ** 2, color=INK, lw=1.2, ls='--',
               label=r'without: $\sim10^{28}$')
    ax.axvspan(0.1, 1.3, color=RED, alpha=0.08); ax.text(0.35, 3, 'excluded\nby LHC\n(roughly)', fontsize=7, color=RED)
    ax.set_xlabel('stop mass (TeV)'); ax.set_ylabel(r'$|\Delta m_H^2|/m_H^2$')
    ax.set_xlim(ms[0] / 1e3, ms[-1] / 1e3); ax.set_ylim(1, 1e30)
    ax.legend(fontsize=7, frameon=False, loc='center right')
    ax.set_title(r'superpartners cut $\Lambda^2$ down to $m_{\tilde t}^2\ln(\Lambda^2/m_{\tilde t}^2)$', fontsize=8)
    f.tight_layout()
    save('HIE-2-tuning')


@fig('HIE-3-extra')
def hie_extra():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    r = np.logspace(-2, 2, 400)
    for d, col in ((1, BLUE), (2, GREEN), (3, ORANGE)):
        g = np.where(r < 1, r ** (-2 - d), r ** -2)
        ax.loglog(r, g * r ** 2, color=col, lw=1.8, label=f'$\\delta$ = {d}: $r^{{{-2 - d}}}$ inside')
    ax.axvline(1, color=GREY, lw=0.8, ls=':'); ax.text(1.1, 1e4, 'size $n$ of the\nextra dimensions', fontsize=7)
    ax.set_xlabel('$r/n$'); ax.set_ylabel(r'force $\times r^2$ (arb.)')
    ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title('Gauss law: the flux spreads into $3+\\delta$ dimensions below $n$', fontsize=8)
    ax = axs[1]
    hbarc = 1.97327e-16   # m GeV
    MPl = 1.221e19
    for Ms, col in ((1e3, INK), (1e4, BLUE)):
        ds = np.arange(1, 7)
        n = (MPl ** 2 / Ms ** (2 + ds)) ** (1 / ds) * hbarc
        ax.semilogy(ds, n, 'o-', color=col, lw=1.6, label=f'$M_*$ = {Ms / 1e3:.0f} TeV')
    ax.axhline(38.6e-6, color=RED, lw=1.2, ls='--')
    ax.text(3.2, 1e-4, "Newton's law tested to 38.6 $\\mu$m (torsion balance, 2020)", fontsize=7, color=RED)
    ax.axhline(1.5e11, color=GREY, lw=0.8, ls=':'); ax.text(3.2, 3e11, 'Earth-Sun distance', fontsize=7, color=GREY)
    ax.set_xlabel(r'number of extra dimensions $\delta$'); ax.set_ylabel('required size $n$ (m)')
    ax.legend(fontsize=7, frameon=False, loc='lower left')
    ax.set_title(r'$M_{Pl}^2=M_*^{2+\delta}n^\delta$', fontsize=9)
    f.tight_layout()
    save('HIE-3-extra')


# ---------- High-energy nuclear physics ----------
@fig('HEN-1-energies')
def hen_energies():
    mN = 0.9315
    fixed = [('Bevalac / Dubna\n~1 GeV/n', 1985, 1.0 + mN), ('AGS Au+Au\n11 GeV/n', 1992, 11.7 + mN),
             ('SPS Pb+Pb\n158 GeV/n', 1994, np.hypot(158, mN))]
    coll = [('RHIC Au+Au', 2000, 130), ('RHIC Au+Au', 2001, 200), ('LHC Pb+Pb', 2010, 2760),
            ('LHC Pb+Pb', 2015, 5020), ('LHC Pb+Pb', 2023, 5360)]
    f, ax = plt.subplots(figsize=(7.6, 3.8))
    for lab, yr, E in fixed:
        s = np.sqrt(2 * mN ** 2 + 2 * mN * E)
        ax.semilogy(yr, s, 's', color=BLUE, ms=7)
        ax.text(yr + 0.6, s, lab + f'\n$\\sqrt{{s_{{NN}}}}$ = {s:.1f} GeV', fontsize=7, va='center')
    offs = [(-0.8, 1.0, 'right'), (0.8, 1.0, 'left'), (-0.8, 1.0, 'right'), (-0.8, 1.7, 'right'), (0.0, 1.9, 'center')]
    for (lab, yr, s), (dx, fy, ha) in zip(coll, offs):
        ax.semilogy(yr, s, 'o', color=RED, ms=7)
        ax.text(yr + dx, s * fy, f'{lab} {s / 1000 if s > 1000 else s:g}' + (' TeV' if s > 1000 else ' GeV'),
                fontsize=7, ha=ha, va='center')
    ax.semilogy([], [], 's', color=BLUE, label='fixed target: $\\sqrt{s}=\\sqrt{2m^2+2mE}$')
    ax.semilogy([], [], 'o', color=RED, label='collider: $\\sqrt{s}=2E$')
    ax.set_xlabel('year'); ax.set_ylabel(r'$\sqrt{s_{NN}}$ (GeV)'); ax.set_xlim(1982, 2027); ax.set_ylim(1, 3e4)
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('centre-of-mass energy per nucleon pair in heavy-ion experiments', fontsize=9)
    save('HEN-1-energies')


def _hen_glauber(nev=400, A=208, R=6.62, a=0.546, sig_mb=67.6, seed=5):
    rng = np.random.default_rng(seed)
    d2max = sig_mb * 0.1 / np.pi   # fm^2 (1 mb = 0.1 fm^2)

    def nucleus():
        out = []
        while len(out) < A:
            r = rng.random(4 * A) * 3 * R
            keep = rng.random(4 * A) < r ** 2 / (1 + np.exp((r - R) / a)) / (3 * R) ** 2
            out.extend(r[keep].tolist())
        r = np.array(out[:A])
        ct = rng.uniform(-1, 1, A); ph = rng.uniform(0, 2 * np.pi, A); st = np.sqrt(1 - ct ** 2)
        return np.c_[r * st * np.cos(ph), r * st * np.sin(ph)]
    bs = np.linspace(0, 18, 19)
    Np, Nc = [], []
    for b in bs:
        npart, ncoll = [], []
        for _ in range(nev // 4):
            P = nucleus() + [b / 2, 0]; T = nucleus() - [b / 2, 0]
            d2 = ((P[:, None, :] - T[None, :, :]) ** 2).sum(-1)
            hit = d2 < d2max
            ncoll.append(hit.sum()); npart.append(hit.any(1).sum() + hit.any(0).sum())
        Np.append(np.mean(npart)); Nc.append(np.mean(ncoll))
    return bs, np.array(Np), np.array(Nc)


@fig('HEN-2-glauber')
def hen_glauber():
    bs, Np, Nc = _hen_glauber()
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6), gridspec_kw=dict(width_ratios=[1.3, 1]))
    ax = axs[0]
    ax.plot(bs, Np, 'o-', color=BLUE, lw=1.6, label='participants $N_{part}$')
    ax.plot(bs, Nc, 's-', color=RED, lw=1.6, label='binary collisions $N_{coll}$')
    ax.axhline(416, color=GREY, lw=0.8, ls=':'); ax.text(13, 430, '2 x 208 = 416', fontsize=7, color=GREY)
    ax.set_xlabel('impact parameter $b$ (fm)'); ax.set_ylabel('number'); ax.set_xlim(0, 18)
    ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title('Glauber Monte Carlo, Pb+Pb, $\\sigma_{NN}$ = 68 mb', fontsize=9)
    ax = axs[1]
    for x0, col in ((-0.6, BLUE), (0.6, RED)):
        ax.add_patch(Rectangle((x0 - 0.04, -1), 0.08, 2, color=col, alpha=0.7))
    arrow(ax, (-1.1, 0), (-0.75, 0), c=BLUE, lw=2); arrow(ax, (1.1, 0), (0.75, 0), c=RED, lw=2)
    ax.add_patch(Circle((-2.0, 1.3), 0.35, fc='none', ec=GREY)); ax.text(-1.55, 1.25, 'at rest', fontsize=7)
    ax.text(0, -1.35, 'Lorentz contraction $\\gamma\\approx2900$ at the LHC:\n14 fm $\\to$ 0.005 fm', ha='center', fontsize=7)
    ax.set_xlim(-2.6, 2.6); ax.set_ylim(-1.8, 1.8); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('two "pancakes" of nuclear matter', fontsize=9)
    f.tight_layout()
    save('HEN-2-glauber')


@fig('HEN-3-temperature')
def hen_temperature():
    kB = 8.617333e-11   # MeV/K
    f, ax = plt.subplots(figsize=(7.2, 3.6))
    items = [('centre of the Sun', 1.57e7), ('hottest fusion plasma (JT-60, ~5e8 K)', 5.2e8),
             ('QCD crossover, 155 MeV', 155 / kB), ('RHIC direct photons, 221 MeV', 221 / kB),
             ('ALICE direct photons, 297 MeV', 297 / kB)]
    for k, (lab, T) in enumerate(items):
        ax.barh(k, np.log10(T), color=[GREY, GREY, GREEN, BLUE, RED][k])
        ax.text(np.log10(T) + (0.4 if k == 4 else 0.1), k + (0.3 if k == 4 else 0), f'{T:.2g} K', va='center', fontsize=8)
    ax.errorbar(np.log10(297 / kB), 4, xerr=[[np.log10(297 / kB) - np.log10(254 / kB)], [np.log10(340 / kB) - np.log10(297 / kB)]],
                fmt='none', color=INK, capsize=3)
    ax.axvline(np.log10(5.5e12), color=INK, lw=1, ls='--'); ax.text(np.log10(5.5e12) + 0.05, 0.5, '"5.5 trillion K"\n(press reports)', fontsize=7)
    ax.set_yticks(range(len(items))); ax.set_yticklabels([i[0] for i in items], fontsize=8)
    ax.set_xlabel(r'$\log_{10}(T/\mathrm{K})$'); ax.set_xlim(6, 13.5)
    ax.set_title('temperatures: the measured photon slopes (inverse-slope temperatures)', fontsize=9)
    save('HEN-3-temperature')


# ---------- Hulse-Taylor pulsar ----------
_HTP = dict(mp=1.438, mc=1.390, Pb=0.322997448918 * 86400, e=0.6171340, Tsun=4.925490947e-6, GMsun=1.32712440018e20)


def _htp_pdot():
    d = _HTP; M = d['mp'] + d['mc']; e = d['e']
    fe = (1 + 73 / 24 * e ** 2 + 37 / 96 * e ** 4) / (1 - e ** 2) ** 3.5
    return -192 * np.pi / 5 * (d['Pb'] / (2 * np.pi)) ** (-5 / 3) * fe * d['Tsun'] ** (5 / 3) * d['mp'] * d['mc'] * M ** (-1 / 3)


@fig('HTP-1-shift')
def htp_shift():
    Pdot = _htp_pdot(); Pb = _HTP['Pb']
    yrs = np.linspace(1975, 2025, 400)
    t = (yrs - 1975) * 3.15576e7
    f, ax = plt.subplots(figsize=(6.8, 3.6))
    ax.plot(yrs, 0.5 * Pdot / Pb * t ** 2, color=INK, lw=2, label='general relativity (no free parameters)')
    ax.fill_between(yrs, 0.5 * Pdot / Pb * t ** 2 * (0.9983 - 0.0016), 0.5 * Pdot / Pb * t ** 2 * (0.9983 + 0.0016),
                    color=RED, alpha=0.4, label='measured rate: 0.9983 $\\pm$ 0.0016 of GR (2016)')
    ax.axhline(0, color=GREY, lw=0.8, ls=':', label='no gravitational radiation')
    for y in (2005, 2025):
        v = 0.5 * Pdot / Pb * ((y - 1975) * 3.15576e7) ** 2
        ax.plot(y, v, 'o', color=INK, ms=4); ax.text(y - 1, v - 9, f'{v:.0f} s', fontsize=8, ha='right')
    ax.set_xlabel('year'); ax.set_ylabel('cumulative shift of periastron time (s)')
    ax.set_xlim(1975, 2026); ax.set_ylim(-120, 8)
    ax.legend(fontsize=7, frameon=False, loc='lower left')
    ax.set_title(r'$\Delta T=\frac{1}{2}\frac{\dot P_b}{P_b}t^2$, $\dot P_b=-2.40\times10^{-12}$', fontsize=9)
    save('HTP-1-shift')


@fig('HTP-2-orbit')
def htp_orbit():
    d = _HTP; M = d['mp'] + d['mc']; e = d['e']
    a = (d['GMsun'] * M * d['Pb'] ** 2 / (4 * np.pi ** 2)) ** (1 / 3) / 6.957e8   # solar radii
    E = np.linspace(0, 2 * np.pi, 400)
    xr = a * (np.cos(E) - e); yr = a * np.sqrt(1 - e ** 2) * np.sin(E)   # relative orbit, focus at origin
    f, ax = plt.subplots(figsize=(7.4, 3.8))
    for m, col, lab, s in ((d['mc'] / M, BLUE, 'pulsar', 1), (d['mp'] / M, RED, 'companion', -1)):
        ax.plot(s * m * xr, s * m * yr, color=col, lw=1.6, label=lab)
    ax.plot(0, 0, '+', color=INK, ms=8)
    ax.add_patch(Circle((-3.5, 1.2), 1.0, fc='#f6c343', ec=ORANGE, alpha=0.6)); ax.text(-3.5, 1.2, 'Sun\n(to scale)', ha='center', va='center', fontsize=7)
    ax.annotate(f'periastron: {a * (1 - e):.2f} $R_\\odot$\n443 / 459 km/s', (d['mc'] / M * a * (1 - e), 0), (0.9, -1.4), fontsize=7,
                arrowprops=dict(arrowstyle='-', lw=0.5))
    ax.annotate(f'apastron: {a * (1 + e):.2f} $R_\\odot$\n105 / 109 km/s', (-d['mc'] / M * a * (1 + e), 0), (-2.4, -1.6), fontsize=7,
                arrowprops=dict(arrowstyle='-', lw=0.5))
    ax.set_aspect('equal'); ax.set_xlim(-4.7, 2.3); ax.set_ylim(-2.0, 2.3)
    ax.set_xlabel('$R_\\odot$'); ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title(f'the orbits about the centre of mass (P = 7.75 h, e = {e:.3f}, a = {a:.2f} $R_\\odot$)', fontsize=9)
    save('HTP-2-orbit')


@fig('HTP-3-eccentricity')
def htp_eccentricity():
    e = np.linspace(0, 0.9, 400)
    fe = (1 + 73 / 24 * e ** 2 + 37 / 96 * e ** 4) / (1 - e ** 2) ** 3.5
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.5))
    axs[0].semilogy(e, fe, color=INK, lw=2)
    e0 = _HTP['e']; f0 = (1 + 73 / 24 * e0 ** 2 + 37 / 96 * e0 ** 4) / (1 - e0 ** 2) ** 3.5
    axs[0].plot(e0, f0, 'o', color=RED); axs[0].annotate(f'B1913+16: f(e) = {f0:.2f}', (e0, f0), (0.15, 40), fontsize=8,
                                                          arrowprops=dict(arrowstyle='-', lw=0.5))
    axs[0].set_xlabel('eccentricity $e$'); axs[0].set_ylabel('enhancement $f(e)$')
    axs[0].set_title(r'$f(e)=\frac{1+\frac{73}{24}e^2+\frac{37}{96}e^4}{(1-e^2)^{7/2}}$', fontsize=9)
    # Peters evolution to merger
    from scipy.integrate import solve_ivp
    G, c = 6.6743e-11, 299792458.0
    m1 = _HTP['mp'] * _HTP['GMsun'] / G; m2 = _HTP['mc'] * _HTP['GMsun'] / G
    beta = 64 / 5 * G ** 3 * m1 * m2 * (m1 + m2) / c ** 5
    a0 = ((m1 + m2) * G * _HTP['Pb'] ** 2 / (4 * np.pi ** 2)) ** (1 / 3)

    def rhs(t, y):
        a_, e_ = y
        return [-beta / a_ ** 3 * (1 + 73 / 24 * e_ ** 2 + 37 / 96 * e_ ** 4) / (1 - e_ ** 2) ** 3.5,
                -19 / 12 * beta / a_ ** 4 * e_ * (1 + 121 / 304 * e_ ** 2) / (1 - e_ ** 2) ** 2.5]
    ev = lambda t, y: y[0] - 3e5
    ev.terminal = True
    s = solve_ivp(rhs, [0, 1e17], [a0, e0], events=ev, rtol=1e-9, max_step=3e13, dense_output=True)
    tt = np.linspace(0, s.t[-1], 600)
    y = s.sol(tt)
    Myr = 3.15576e13
    axs[1].plot(tt / Myr, y[0] / a0, color=BLUE, lw=2, label='$a/a_0$')
    axs[1].plot(tt / Myr, y[1], color=RED, lw=2, label='$e$')
    axs[1].set_xlabel('time from now (million years)'); axs[1].set_ylim(0, 1.05)
    axs[1].legend(fontsize=7, frameon=False, loc='upper right')
    axs[1].set_title(f'orbital decay (Peters 1964): merger in {s.t[-1] / Myr:.0f} Myr', fontsize=9)
    f.tight_layout()
    save('HTP-3-eccentricity')


# ---------- Hydrogen ion ----------
@fig('HIO-1-sizes')
def hio_sizes():
    items = [('proton H$^+$\n(charge radius)', 0.84075e-15), ('hydrogen atom\n(Bohr radius)', 52.9e-12),
             ('Na$^+$\n(ionic radius)', 102e-12), ('hydride H$^-$\n(ionic radius, ~)', 140e-12),
             ('H$_3$O$^+$\n(~)', 138e-12)]
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6), gridspec_kw=dict(width_ratios=[1.3, 1]))
    ax = axs[0]
    cols = [RED, INK, BLUE, GREEN, ORANGE]
    for k, ((lab, r), c) in enumerate(zip(items, cols)):
        ax.barh(k, np.log10(r) + 16, color=c, left=-16)
        ax.text(np.log10(r) + 0.1, k, f'{r * 1e12:.3g} pm' if r > 1e-13 else f'{r * 1e15:.3g} fm', va='center', fontsize=8)
    ax.set_xlim(-16, -8.5)
    ax.set_yticks(range(len(items))); ax.set_yticklabels([i[0] for i in items], fontsize=7)
    ax.set_xlabel(r'$\log_{10}(r/\mathrm{m})$')
    ax.set_title('the bare proton is 10$^5$ times smaller than any other ion', fontsize=9)
    ax = axs[1]
    rp, rna = 0.84075e-15, 102e-12
    labs = ['surface charge\ndensity $q/4\\pi r^2$', 'volume charge\ndensity $q/\\frac{4}{3}\\pi r^3$']
    vals = [np.log10((rna / rp) ** 2), np.log10((rna / rp) ** 3)]
    ax.bar(range(2), vals, color=[BLUE, RED])
    for k, v in enumerate(vals):
        ax.text(k, v + 0.3, f'$\\times10^{{{v:.1f}}}$', ha='center', fontsize=9)
    ax.set_xticks(range(2)); ax.set_xticklabels(labs, fontsize=8)
    ax.set_ylabel(r'$\log_{10}$ (proton / Na$^+$)'); ax.set_ylim(0, 17.5)
    ax.set_title('how much denser is the charge of H$^+$ than of Na$^+$?', fontsize=9)
    f.tight_layout()
    save('HIO-1-sizes')


@fig('HIO-2-carbonate')
def hio_carbonate():
    pK1, pK2 = 5.86, 8.92   # seawater, 25 C, S = 35
    pH = np.linspace(4, 11, 500)
    H = 10 ** -pH; K1 = 10 ** -pK1; K2 = 10 ** -pK2
    D = H ** 2 + K1 * H + K1 * K2
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6), gridspec_kw=dict(width_ratios=[1.4, 1]))
    ax = axs[0]
    ax.plot(pH, H ** 2 / D, color=GREY, lw=2, label='CO$_2$(aq) + H$_2$CO$_3$')
    ax.plot(pH, K1 * H / D, color=BLUE, lw=2, label='HCO$_3^-$')
    ax.plot(pH, K1 * K2 / D, color=RED, lw=2, label='CO$_3^{2-}$')
    ax.axvspan(8.1, 8.2, color=GREEN, alpha=0.25); ax.text(8.25, 0.85, 'ocean\n8.2 -> 8.1', fontsize=7, color=GREEN)
    ax.axvline(pK1, color=GREY, lw=0.6, ls=':'); ax.axvline(pK2, color=GREY, lw=0.6, ls=':')
    ax.text(pK1 + 0.05, 0.03, 'p$K_1$', fontsize=7); ax.text(pK2 + 0.05, 0.03, 'p$K_2$', fontsize=7)
    ax.set_xlabel('pH'); ax.set_ylabel('fraction of dissolved inorganic carbon')
    ax.legend(fontsize=7, frameon=False, loc='center left')
    ax.set_title('Bjerrum plot, seawater (25 $^\\circ$C)', fontsize=9)
    ax = axs[1]
    for p, col in ((8.2, BLUE), (8.1, RED)):
        h = 10 ** -p; d = h ** 2 + K1 * h + K1 * K2
        ax.bar([0 + (p == 8.1) * 0.35, 1 + (p == 8.1) * 0.35], [h * 1e9, 100 * K1 * K2 / d], width=0.35, color=col,
               label=f'pH {p}')
    ax.set_xticks([0.17, 1.17]); ax.set_xticklabels(['[H$^+$] (nmol/L)', 'CO$_3^{2-}$ share (%)'], fontsize=8)
    ax.legend(fontsize=7, frameon=False)
    ax.set_title('a drop of 0.1 in pH: +26% H$^+$, less carbonate', fontsize=9)
    f.tight_layout()
    save('HIO-2-carbonate')


@fig('HIO-3-levels')
def hio_levels():
    f, ax = plt.subplots(figsize=(6.0, 3.6))
    lv = [('H$^+$ + 2e$^-$ (free)', 0.0, RED), ('H + e$^-$', -13.6057, INK), ('H$^-$', -13.6057 - 0.75420, GREEN)]
    for k, (lab, E, c) in enumerate(lv):
        ax.plot([k, k + 0.8], [E, E], color=c, lw=3)
        ax.text(k + 0.4, E + 0.6, lab, ha='center', fontsize=8)
        ax.text(k + 0.4, E - 1.2, f'{E:.2f} eV', ha='center', fontsize=8, color=c)
    ax.annotate('', (0.9, -13.6057), (0.9, 0), arrowprops=dict(arrowstyle='<->', lw=0.8))
    ax.text(0.95, -6.8, 'ionisation\n13.6 eV', fontsize=7)
    ax.annotate('', (2.9, -14.36), (2.9, -13.6), arrowprops=dict(arrowstyle='<->', lw=0.8))
    ax.text(2.95, -14.6, 'electron affinity\n0.754 eV', fontsize=7)
    ax.set_xlim(-0.2, 3.9); ax.set_ylim(-17, 2.5); ax.set_xticks([]); ax.set_ylabel('energy (eV)')
    ax.set_title('the three charge states of hydrogen', fontsize=9)
    save('HIO-3-levels')


# ---------- Hydrogen spectral series ----------
_HSS_RH = 10973731.568157 / (1 + 1 / 1836.15267343)
_HSS_NAMES = ['Lyman', 'Balmer', 'Paschen', 'Brackett', 'Pfund', 'Humphreys']


def _hss_wl(n1, n2):
    return 1e9 / (_HSS_RH * (1 / n1 ** 2 - 1 / n2 ** 2))   # vacuum, nm


def _hss_rgb(wl):
    if wl < 380 or wl > 750:
        return (0.5, 0.5, 0.5)
    if wl < 440:
        r, g, b = -(wl - 440) / 60, 0, 1
    elif wl < 490:
        r, g, b = 0, (wl - 440) / 50, 1
    elif wl < 510:
        r, g, b = 0, 1, -(wl - 510) / 20
    elif wl < 580:
        r, g, b = (wl - 510) / 70, 1, 0
    elif wl < 645:
        r, g, b = 1, -(wl - 645) / 65, 0
    else:
        r, g, b = 1, 0, 0
    return (r, g, b)


@fig('HSS-1-spectrum')
def hss_spectrum():
    cols = [ORANGE, RED, BLUE, GREEN, INK, GREY]
    f, ax = plt.subplots(figsize=(9.0, 3.6))
    for k in range(6):
        n1 = k + 1
        y0 = 5 - k
        for n2 in range(n1 + 1, n1 + 40):
            wl = _hss_wl(n1, n2)
            h = 0.8 if n2 == n1 + 1 else 0.8 * (n1 + 1) ** 2 / n2 ** 2 + 0.15
            ax.plot([wl, wl], [y0, y0 + h], color=cols[k], lw=1.2 if n2 < n1 + 6 else 0.4)
        lim = 1e9 * n1 ** 2 / _HSS_RH
        ax.plot([lim, lim], [y0, y0 + 0.9], color=cols[k], lw=0.8, ls=':')
        ax.text(1.2e4 * 1.6, y0 + 0.35, f'{_HSS_NAMES[k]} ($n\'$={n1})', fontsize=8, color=cols[k], va='center')
    ax.axvspan(380, 750, color='#f2e600', alpha=0.15); ax.text(450, 6.05, 'visible', fontsize=7)
    ax.set_xscale('log'); ax.set_xlim(80, 4e4); ax.set_ylim(-0.2, 6.3); ax.set_yticks([])
    ax.set_xlabel('vacuum wavelength (nm)')
    ax.set_title('the hydrogen series: each converges (dotted) at $n\'^2/R_H$; from Paschen on they overlap', fontsize=9)
    save('HSS-1-spectrum')


@fig('HSS-2-levels')
def hss_levels():
    f, ax = plt.subplots(figsize=(8.4, 4.4))
    E = lambda n: -13.6057 / n ** 2
    for n in range(1, 8):
        ax.plot([0, 10], [E(n), E(n)], color=GREY, lw=1)
        if n <= 4:
            ax.text(10.1, E(n), f'n = {n}  ({E(n):.2f} eV)', va='center', fontsize=7)
    ax.plot([0, 10], [0, 0], color=INK, lw=1, ls='--'); ax.text(10.1, 0.3, 'n = 5, 6, 7 ... ionisation', fontsize=7)
    cols = [ORANGE, RED, BLUE, GREEN, INK]
    for k, n1 in enumerate(range(1, 6)):
        for j, n2 in enumerate(range(n1 + 1, 8)):
            x = 0.5 + 1.9 * k + 0.25 * j
            ax.annotate('', (x, E(n1)), (x, E(n2)), arrowprops=dict(arrowstyle='->', color=cols[k], lw=1.1))
        ax.text(0.5 + 1.9 * k, E(n1) - 0.7 if n1 == 1 else E(n1) - 0.45, _HSS_NAMES[k], fontsize=8, color=cols[k])
    ax.set_xlim(0, 12.2); ax.set_ylim(-14.8, 1.0); ax.set_xticks([]); ax.set_ylabel('energy (eV)')
    ax.set_title('transitions down to $n\'$ = 1 ... 5 (energies to scale)', fontsize=9)
    save('HSS-2-levels')


@fig('HSS-3-balmer')
def hss_balmer():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.4), gridspec_kw=dict(width_ratios=[1.4, 1]))
    ax = axs[0]
    ax.set_facecolor('black')
    for n2, lab in zip(range(3, 10), ['H$\\alpha$', 'H$\\beta$', 'H$\\gamma$', 'H$\\delta$', 'H$\\epsilon$', '', '']):
        wl = _hss_wl(2, n2) / 1.000277
        ax.plot([wl, wl], [0, 1], color=_hss_rgb(wl), lw=3 if n2 < 7 else 1.5)
        if lab:
            ax.text(wl, 1.05, f'{lab}\n{wl:.1f}', ha='center', fontsize=7, color='white')
    lim = 1e9 * 4 / _HSS_RH / 1.000277
    ax.plot([lim, lim], [0, 1], color='white', lw=0.8, ls=':')
    ax.set_xlim(350, 700); ax.set_ylim(0, 1.35); ax.set_yticks([])
    ax.set_xlabel('wavelength in air (nm)')
    ax.set_title('the Balmer lines (approximate colours)', fontsize=9)
    ax = axs[1]
    n = np.arange(3, 12)
    x = 1 / n ** 2; y = 1 / (_hss_wl(2, n) * 1e-9) / 1e6
    ax.plot(x, y, 'o', color=RED, ms=5)
    xx = np.linspace(0, 0.12, 10)
    ax.plot(xx, _HSS_RH / 1e6 * (0.25 - xx), color=INK, lw=1.2, label=r'$1/\lambda=R_H(\frac{1}{4}-\frac{1}{n^2})$')
    ax.set_xlabel('$1/n^2$'); ax.set_ylabel(r'$1/\lambda$ ($\mu$m$^{-1}$)')
    ax.text(0.06, 2.45, f'intercept $R_H/4$\nslope $-R_H$ = -{_HSS_RH / 1e6:.4f}', fontsize=7)
    ax.legend(fontsize=7, frameon=False, loc='lower left')
    ax.set_title('Rydberg: a straight line in $1/n^2$', fontsize=9)
    f.tight_layout()
    save('HSS-3-balmer')


# ---------- Hydrogen-alpha ----------
@fig('HAL-1-filter')
def hal_filter():
    lam0 = 656.28
    lam = np.linspace(650, 662, 6000)
    d = 0.2e6   # etalon gap in nm (0.2 mm)
    F = 4 * 15 ** 2 / np.pi ** 2 * 1.0   # coefficient of finesse for reflective finesse ~15
    m = np.round(2 * d / lam0)
    dd = m * lam0 / 2   # tune the gap so that one order sits on H-alpha
    T_et = 1 / (1 + F * np.sin(2 * np.pi * dd / lam) ** 2)
    T_block = np.exp(-0.5 * ((lam - lam0) / (1.0 / 2.355)) ** 2)
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    ax.plot(lam, T_et, color=BLUE, lw=1, label='etalon alone (gap 0.2 mm)')
    ax.plot(lam, T_block, color=GREY, lw=1.2, ls='--', label='blocking filter (1 nm)')
    ax.plot(lam, T_et * T_block, color=RED, lw=2, label='combined')
    ax.set_xlabel('wavelength in air (nm)'); ax.set_ylabel('transmission'); ax.set_xlim(651, 661.5)
    ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title(f'free spectral range $\\lambda^2/2d$ = {lam0 ** 2 / (2 * d):.2f} nm', fontsize=9)
    ax = axs[1]
    lz = np.linspace(655.6, 657.0, 3000)
    wth = 0.047 / 2.355
    line = 1 - 0.8 * np.exp(-0.5 * ((lz - lam0) / (0.05)) ** 2)   # solar absorption line (schematic)
    ax.plot(lz, line, color=INK, lw=1.6, label='solar H$\\alpha$ absorption (schematic)')
    shift = lam0 * 100e3 / 299792458
    ax.plot(lz, 1 - 0.8 * np.exp(-0.5 * ((lz - lam0 - shift) / 0.05) ** 2), color=ORANGE, lw=1.2, ls='--',
            label=f'gas receding at 100 km/s: +{shift:.2f} nm')
    pb = np.exp(-0.5 * ((lz - lam0) / (0.07 / 2.355)) ** 2)
    ax.fill_between(lz, 0, pb, color=RED, alpha=0.2, label='0.07 nm passband')
    ax.set_xlabel('wavelength in air (nm)'); ax.set_xlim(655.6, 657.0); ax.set_ylim(0, 1.25)
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('the passband is as narrow as the line itself', fontsize=9)
    f.tight_layout()
    save('HAL-1-filter')


@fig('HAL-2-recombination')
def hal_recombination():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.8), gridspec_kw=dict(width_ratios=[1.2, 1]))
    ax = axs[0]
    E = lambda n: -13.6057 / n ** 2
    for n in range(1, 7):
        ax.plot([0, 6], [E(n), E(n)], color=GREY, lw=1); ax.text(6.1, E(n), f'n={n}', fontsize=7, va='center')
    ax.plot([0, 6], [0, 0], color=INK, lw=1, ls='--'); ax.text(6.1, 0.4, 'p + e$^-$', fontsize=7)
    arrow(ax, (0.5, 1.2), (0.5, E(5)), c=GREEN, lw=1.4); ax.text(0.6, 0.6, 'recombination', fontsize=7, color=GREEN)
    arrow(ax, (1.3, E(5)), (1.3, E(3)), c=GREY, lw=1.2)
    arrow(ax, (2.1, E(3)), (2.1, E(2)), c=RED, lw=2.2); ax.text(2.2, -2.5, 'H$\\alpha$', fontsize=9, color=RED)
    arrow(ax, (2.9, E(2)), (2.9, E(1)), c=BLUE, lw=1.4); ax.text(3.0, -9, 'Ly$\\alpha$ (absorbed\nand re-emitted\nin the nebula)', fontsize=7, color=BLUE)
    ax.set_xlim(0, 7); ax.set_ylim(-14.5, 2); ax.set_xticks([]); ax.set_ylabel('energy (eV)')
    ax.set_title('recombination and cascade in an H II region', fontsize=9)
    ax = axs[1]
    labs = ['H$\\alpha$', 'H$\\beta$', 'H$\\gamma$', 'H$\\delta$']
    vals = [2.86, 1.0, 0.468, 0.259]
    ax.bar(range(4), vals, color=[RED, '#2aa198', BLUE, '#6c3fc1'])
    for k, v in enumerate(vals):
        ax.text(k, v + 0.05, f'{v}', ha='center', fontsize=8)
    ax.set_xticks(range(4)); ax.set_xticklabels(labs)
    ax.set_ylabel('intensity relative to H$\\beta$')
    ax.set_title('Balmer decrement, case B, $T$ = 10$^4$ K\n(Osterbrock & Ferland)', fontsize=9)
    f.tight_layout()
    save('HAL-2-recombination')


# ---------- Illuminance ----------
@fig('ILL-1-levels')
def ill_levels():
    items = [('reading large text (limit)', 1e8), ('direct sunlight', 1.0e5), ('shade on a sunny day', 1e4),
             ('overcast day', 1e3), ('office lighting (typical)', 500), ('very dark day', 100), ('twilight', 10),
             ('deep twilight', 1), ('full moon', 0.1), ('quarter moon', 0.01), ('starlight', 1e-3),
             ('overcast night', 1e-4), ('white objects just visible', 5e-5)]
    f, ax = plt.subplots(figsize=(7.6, 4.2))
    for k, (lab, E) in enumerate(items):
        ax.barh(k, np.log10(E) + 5, left=-5, color=ORANGE if E >= 1e3 else (BLUE if E < 1 else GREEN))
        ax.text(np.log10(E) + 0.15, k, f'{E:g} lx', va='center', fontsize=7)
    ax.set_yticks(range(len(items))); ax.set_yticklabels([i[0] for i in items], fontsize=7)
    ax.invert_yaxis(); ax.set_xlim(-5, 9.5)
    ax.set_xlabel(r'$\log_{10}(E_v/\mathrm{lx})$')
    ax.set_title('illuminance: the eye works over about 12 orders of magnitude', fontsize=9)
    save('ILL-1-levels')


@fig('ILL-2-laws')
def ill_laws():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    x = np.linspace(-5, 5, 400)
    for h, col in ((1.5, RED), (2.5, BLUE), (4.0, GREEN)):
        ax.plot(x, 1000 * h / (h ** 2 + x ** 2) ** 1.5, color=col, lw=1.8, label=f'lamp height {h} m')
    ax.set_xlabel('horizontal distance on the floor (m)'); ax.set_ylabel('illuminance (lx)')
    ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title(r'$E=\frac{I\cos\theta}{D^2}=\frac{Ih}{(h^2+x^2)^{3/2}}$, $I$ = 1000 cd', fontsize=9)
    ax = axs[1]
    m = np.linspace(-28, 7, 200)
    ax.semilogy(m, 10 ** ((-14.18 - m) / 2.5), color=INK, lw=1.6, label='$E_v=10^{(-14.18-m_V)/2.5}$')
    ax.semilogy(m, 10 ** ((-13.98 - m) / 2.5), color=RED, lw=1, ls='--', label='constant -13.98 (fits the Sun)')
    for nm, mv in (('Sun', -26.74), ('full Moon', -12.74), ('Venus', -4.6), ('Sirius', -1.46), ('naked-eye limit', 6.0)):
        E = 10 ** ((-14.18 - mv) / 2.5)
        ax.plot(mv, E, 'o', color=BLUE, ms=4); ax.text(mv + 0.8, E, nm, fontsize=7, va='center')
    ax.axhline(1.27e5, color=ORANGE, lw=0.8, ls=':'); ax.text(-10, 2.2e5, 'sunlight above the air: 1361 W/m$^2$ x 93 lm/W', fontsize=7, color=ORANGE)
    ax.set_xlabel('apparent V magnitude'); ax.set_ylabel('illuminance (lx)')
    ax.legend(fontsize=7, frameon=False, loc='lower left')
    ax.set_title('stars as illuminance', fontsize=9)
    f.tight_layout()
    save('ILL-2-laws')


# ---------- Impact (mechanics) ----------
def _imp_hertz(v=1.0, R=0.0125, E=210e9, nu=0.3, rho=7850.0):
    m = rho * 4 / 3 * np.pi * R ** 3
    ms = m / 2; Rs = R / 2; Es = E / (2 * (1 - nu ** 2))
    k = 4 / 3 * Es * np.sqrt(Rs)
    dt = 1e-8; x, u, t = 0.0, v, 0.0
    T, F = [0.0], [0.0]
    while True:
        a = -k * max(x, 0) ** 1.5 / ms
        u += a * dt; x += u * dt; t += dt
        if x <= 0 and t > 1e-6:
            break
        T.append(t); F.append(k * max(x, 0) ** 1.5)
    return np.array(T), np.array(F), ms


@fig('IMP-1-hertz')
def imp_hertz():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    for v, col in ((0.5, BLUE), (1.0, INK), (2.0, RED)):
        T, F, ms = _imp_hertz(v)
        ax.plot(T * 1e6, F, color=col, lw=1.8, label=f'{v} m/s: {T[-1] * 1e6:.0f} $\\mu$s, peak {F.max():.0f} N')
    ax.set_xlabel(r'time ($\mu$s)'); ax.set_ylabel('contact force (N)')
    ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title('two 25 mm steel balls (Hertz contact, $F=k\\delta^{3/2}$)', fontsize=9)
    ax = axs[1]
    T, F, ms = _imp_hertz(1.0)
    J = np.trapezoid(F, T)
    ax.plot(T * 1e3, F, color=INK, lw=1.8, label=f'steel on steel: impulse {J * 1e3:.1f} mN s')
    for tc, col, lab in ((2e-3, BLUE, 'padded, 2 ms'), (10e-3, GREEN, 'soft cushion, 10 ms')):
        tt = np.linspace(0, tc, 300)
        Fp = J * np.pi / (2 * tc) * np.sin(np.pi * tt / tc)
        ax.plot(tt * 1e3, Fp, color=col, lw=1.8, label=f'{lab}: peak {Fp.max():.0f} N')
    ax.set_xscale('symlog', linthresh=0.05); ax.set_yscale('log'); ax.set_ylim(1, 3e3)
    ax.set_xlabel('time (ms)'); ax.set_ylabel('force (N)')
    ax.legend(fontsize=7, frameon=False, loc='lower left')
    ax.set_title('same impulse, longer contact: smaller force', fontsize=9)
    f.tight_layout()
    save('IMP-1-hertz')


@fig('IMP-2-energy')
def imp_energy():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    e = np.linspace(0, 1, 200)
    ax.plot(e, 1 - e ** 2, color=INK, lw=2)
    for nm, ee in (('clay / car crash', 0.05), ('tennis ball', 0.75), ('steel balls', 0.95), ('superball', 0.9)):
        ax.plot(ee, 1 - ee ** 2, 'o', color=RED, ms=4); ax.text(ee + 0.02, 1 - ee ** 2 + 0.03, nm, fontsize=7)
    ax.set_xlabel('coefficient of restitution $e$'); ax.set_ylabel(r'$\Delta K\,/\,\frac{1}{2}\mu u_{rel}^2$')
    ax.set_title(r'kinetic energy lost: $\Delta K=\frac{1}{2}\mu(1-e^2)u_{rel}^2$', fontsize=9)
    ax = axs[1]
    s = np.linspace(0.2, 1.5, 200)
    for vk, col in ((30, GREEN), (50, BLUE), (80, RED)):
        v = vk / 3.6
        ax.plot(s, v ** 2 / (2 * s) / 9.80665, color=col, lw=1.8, label=f'{vk} km/h')
    ax.axhline(20, color=GREY, lw=0.8, ls=':'); ax.text(1.0, 21, 'about 20 g: serious injury risk rises', fontsize=7)
    ax.set_xlabel('crumple distance (m)'); ax.set_ylabel('mean deceleration (g)'); ax.set_ylim(0, 80)
    ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title(r'constant deceleration: $a=v^2/2s$', fontsize=9)
    f.tight_layout()
    save('IMP-2-energy')


@fig('INS-1-raman')
def ins_raman():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6), gridspec_kw={'width_ratios': [1, 1.5]})
    ax = axs[0]
    ax.set_xlim(0, 3.3); ax.set_ylim(-0.2, 3.3); ax.axis('off')
    for y in (0, 0.5):
        ax.plot([0.1, 3.2], [y, y], color=INK, lw=1.5)
    ax.plot([0.1, 3.2], [2.8, 2.8], color=GREY, lw=1, ls='--')
    ax.text(3.2, 2.88, 'virtual state', fontsize=7, ha='right', color=GREY)
    ax.text(3.2, 0.03, 'v = 0', fontsize=7, ha='right'); ax.text(3.2, 0.53, 'v = 1', fontsize=7, ha='right')
    def updown(x, y0, y1, col, lab):
        ax.annotate('', (x, 2.8), (x, y0), arrowprops=dict(arrowstyle='->', color=BLUE, lw=1.6))
        ax.annotate('', (x + 0.25, y1), (x + 0.25, 2.8), arrowprops=dict(arrowstyle='->', color=col, lw=1.6))
        ax.text(x + 0.12, -0.18, lab, fontsize=8, ha='center', color=col)
    updown(0.3, 0, 0, GREEN, 'Rayleigh')
    updown(1.25, 0, 0.5, RED, 'Stokes')
    updown(2.2, 0.5, 0, BLUE, 'anti-Stokes')
    ax.set_title('energy-level picture', fontsize=9)
    ax = axs[1]
    T = 300.0; nu0 = 1e7 / 532
    lines = ((218, 0.55), (314, 0.6), (459, 1.0), (762, 0.12), (790, 0.12))
    x = np.linspace(-900, 900, 4000)
    y = np.zeros_like(x)
    for nv, a in lines:
        bz = np.exp(-1.4388 * nv / T)
        s = a * ((nu0 - nv) / nu0) ** 4
        aS = a * bz * ((nu0 + nv) / nu0) ** 4
        y += s / (1 + ((x - nv) / 6) ** 2) + aS / (1 + ((x + nv) / 6) ** 2)
    ax.plot(x, y, color=INK, lw=1.2)
    ax.axvline(0, color=GREEN, lw=6, alpha=0.25); ax.text(0, 1.05, 'Rayleigh\n(off scale)', fontsize=7, ha='center')
    ax.text(459, 1.0, '459', fontsize=7, ha='center', va='bottom', color=RED)
    ax.text(-459, 0.13, '-459', fontsize=7, ha='center', va='bottom', color=BLUE)
    ax.text(450, 0.75, 'Stokes', color=RED, fontsize=8); ax.text(-700, 0.75, 'anti-Stokes', color=BLUE, fontsize=8)
    ax.set_ylim(0, 1.25); ax.set_xlim(-900, 900)
    ax.set_xlabel(r'Raman shift (cm$^{-1}$)'); ax.set_ylabel('intensity (arb.)')
    ax.set_title(r'CCl$_4$, 532 nm laser, 300 K: anti-Stokes/Stokes at 459 cm$^{-1}$ = 0.13', fontsize=9)
    f.tight_layout()
    save('INS-1-raman')


@fig('INS-2-kinematics')
def ins_kinematics():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    th = np.linspace(0, np.pi, 300)
    for E, col in ((17.4, BLUE), (100, GREEN), (511, INK), (5000, RED)):
        Ep = E / (1 + E / 511 * (1 - np.cos(th)))
        ax.plot(np.degrees(th), Ep / E, color=col, lw=1.8, label=f'{E:g} keV')
    ax.set_xlabel('scattering angle (degrees)'); ax.set_ylabel(r"$E'/E$")
    ax.set_xticks([0, 45, 90, 135, 180]); ax.set_ylim(0, 1.03)
    ax.legend(fontsize=7, frameon=False, loc='lower left', title='photon energy', title_fontsize=7)
    ax.set_title('Compton scattering off an electron', fontsize=9)
    ax = axs[1]
    r = np.logspace(-5, 1.3, 300)
    ax.plot(r, 1 / (1 + r), color=INK, lw=2)
    for nm, rr in (('e on Hg', 5.49e-4 / 200.6), ('n on C', 1.009 / 12), ('n on Fe', 1.009 / 56), ('n on H', 1.0), ('C on p', 12)):
        ax.plot(rr, 1 / (1 + rr), 'o', color=RED, ms=4)
        ax.text(rr * 1.4, 1 / (1 + rr) + 0.02, nm, fontsize=7)
    ax.set_xscale('log'); ax.set_ylim(0, 1.08)
    ax.set_xlabel('projectile mass / target mass  $m/M$')
    ax.set_ylabel(r'$E_{cm}/E_{lab}=M/(m+M)$')
    ax.set_title('energy available for excitation', fontsize=9)
    f.tight_layout()
    save('INS-2-kinematics')

def _irm_rot(axis, t):
    c, s = np.cos(t), np.sin(t)
    if axis == 'x':
        return np.array([[1, 0, 0], [0, c, -s], [0, s, c]])
    if axis == 'y':
        return np.array([[c, 0, s], [0, 1, 0], [-s, 0, c]])
    return np.array([[c, -s, 0], [s, c, 0], [0, 0, 1]])


@fig('IRM-1-order')
def irm_order():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    th = np.logspace(-4, 0, 60)
    Lx = np.array([[0, 0, 0], [0, 0, -1], [0, 1, 0]]); Ly = np.array([[0, 0, 1], [0, 0, 0], [-1, 0, 0]])
    comm = [np.linalg.norm(_irm_rot('x', t) @ _irm_rot('y', t) - _irm_rot('y', t) @ _irm_rot('x', t)) for t in th]
    orth = [np.linalg.norm((np.eye(3) + t * Lx).T @ (np.eye(3) + t * Lx) - np.eye(3)) for t in th]
    first = [np.linalg.norm(np.eye(3) + t * Lx - _irm_rot('x', t)) for t in th]
    ax.loglog(th, comm, color=RED, lw=2, label=r'$\|R_xR_y-R_yR_x\|$')
    ax.loglog(th, orth, color=BLUE, lw=2, ls='--', label=r'$\|(I+\theta L_x)^T(I+\theta L_x)-I\|$')
    ax.loglog(th, first, color=GREEN, lw=2, ls=':', label=r'$\|I+\theta L_x-R_x(\theta)\|$')
    ax.loglog(th, th, color=GREY, lw=1, label=r'$\theta$ (first order)')
    ax.set_xlabel(r'angle $\theta$ (rad)'); ax.set_ylabel('size of the error')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('all three errors are second order: slope 2', fontsize=9)
    ax = axs[1]
    v = np.array([1.0, 0.0, 0.0])
    for t in np.radians([10, 30, 60, 90]):
        a = _irm_rot('x', t) @ _irm_rot('y', t) @ v
        b = _irm_rot('y', t) @ _irm_rot('x', t) @ v
        ax.plot(np.degrees(t), np.degrees(np.arccos(np.clip(a @ b, -1, 1))), 'o', color=RED, ms=5)
    tt = np.radians(np.linspace(0.5, 90, 200))
    d = [np.degrees(np.arccos(np.clip((_irm_rot('x', t) @ _irm_rot('y', t) @ v) @ (_irm_rot('y', t) @ _irm_rot('x', t) @ v), -1, 1))) for t in tt]
    ax.plot(np.degrees(tt), d, color=RED, lw=1.5, label='exact')
    ax.plot(np.degrees(tt), np.degrees(tt) ** 2 * np.pi / 180, color=GREY, ls='--', lw=1, label=r'$\theta^2$')
    ax.set_xlabel(r'$\theta$ (degrees), rotate about $x$ and $y$'); ax.set_ylabel('angle between results (degrees)')
    ax.legend(fontsize=7, frameon=False, loc='upper left'); ax.set_ylim(0, 110)
    ax.set_title(r'final position of $\hat x$: order matters, by $\sim\theta^2$', fontsize=9)
    f.tight_layout()
    save('IRM-1-order')


@fig('IRM-2-exp')
def irm_exp():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.8))
    ax = axs[0]
    t = np.linspace(0, 2 * np.pi, 300)
    ax.plot(np.cos(t), np.sin(t), color=GREY, lw=1)
    theta = 2 * np.pi * 0.75
    for N, col in ((4, RED), (8, ORANGE), (32, BLUE)):
        M = np.array([[1, -theta / N], [theta / N, 1]])
        p = [np.array([1.0, 0.0])]
        for _ in range(N):
            p.append(M @ p[-1])
        p = np.array(p)
        ax.plot(p[:, 0], p[:, 1], 'o-', color=col, ms=3, lw=1.2, label=f'N = {N}')
    ax.plot(np.cos(theta), np.sin(theta), '*', color=INK, ms=12, label=r'$\exp(\theta A)\,\hat x$')
    ax.set_aspect('equal'); ax.set_xlim(-4.5, 3.5); ax.set_ylim(-5.5, 2.5)
    ax.legend(fontsize=7, frameon=False, loc='lower right')
    ax.set_title(r'$(I+\theta A/N)^N\hat x$, $\theta=270^\circ$', fontsize=9)
    ax = axs[1]
    Ns = np.unique(np.logspace(0, 4, 40).astype(int))
    th = np.pi / 2
    err = []; rad = []
    for N in Ns:
        M = np.linalg.matrix_power(np.array([[1, -th / N], [th / N, 1]]), N)
        err.append(np.linalg.norm(M - np.array([[0, -1], [1, 0]])))
        rad.append(np.sqrt(np.linalg.det(M)) - 1)
    ax.loglog(Ns, err, color=INK, lw=2, label=r'$\|(I+\theta A/N)^N-e^{\theta A}\|$')
    ax.loglog(Ns, rad, color=BLUE, lw=2, ls='--', label=r'length growth $(1+\theta^2/N^2)^{N/2}-1$')
    ax.loglog(Ns, th ** 2 / (2 * Ns), color=GREY, lw=1, ls=':', label=r'$\theta^2/2N$')
    ax.set_xlabel('number of steps N'); ax.set_ylabel('error')
    ax.legend(fontsize=7, frameon=False, loc='lower left')
    ax.set_title(r'quarter turn: error falls as $1/N$', fontsize=9)
    f.tight_layout()
    save('IRM-2-exp')

@fig('IST-1-types')
def ist_types():
    f, axs = plt.subplots(1, 3, figsize=(10.0, 3.4))
    ax = axs[0]
    x = np.linspace(-1.6, 1.6, 200)
    for off, y, lab, bx, by in ((0, x ** 2 / 2, 'stable', 0, 0.1), (4, -x ** 2 / 2 + 1.3, 'unstable', 4, 1.4), (8, 0 * x + 0.4, 'marginal', 8, 0.5)):
        ax.plot(x + off, y, color=INK, lw=1.8)
        ax.add_patch(Circle((bx, by), 0.1, color=RED))
        ax.text(off, -0.6, lab, ha='center', fontsize=8)
    ax.annotate('', (4.9, 0.75), (4.3, 1.25), arrowprops=dict(arrowstyle='->', color=RED))
    ax.set_xlim(-2, 10); ax.set_ylim(-0.8, 1.9); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('potential energy: small push', fontsize=9)
    ax = axs[1]
    t = np.linspace(0, 6, 300)
    ax.plot(t, 0.1 * np.exp(0.6 * t), color=RED, lw=1.8, label=r'Re$\,s>0$: $e^{0.6t}$')
    ax.plot(t, np.exp(-0.4 * t) * np.cos(3 * t), color=BLUE, lw=1.5, label=r'Re$\,s<0$: decays')
    ax.plot(t, 0.6 * np.cos(3 * t), color=GREEN, lw=1.2, ls='--', label=r'Re$\,s=0$, simple: bounded')
    ax.plot(t, 0.25 * t, color=ORANGE, lw=1.8, label=r'$s=0$ double: $x\propto t$')
    ax.set_ylim(-1.2, 3.5); ax.set_xlabel('time'); ax.set_ylabel('deviation $x(t)$')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('response of a linear system', fontsize=9)
    ax = axs[2]
    ax.axvspan(0, 2, color=RED, alpha=0.12); ax.axvspan(-2, 0, color=BLUE, alpha=0.08)
    th = np.linspace(0, 2 * np.pi, 200)
    ax.plot(np.cos(th), np.sin(th), color=INK, lw=1.5)
    ax.axhline(0, color=GREY, lw=0.6); ax.axvline(0, color=GREY, lw=0.6)
    ax.text(1.05, 1.55, 'unstable\n(continuous time)', fontsize=7, color=RED)
    ax.text(-1.9, 1.55, 'stable\n(continuous)', fontsize=7, color=BLUE)
    ax.text(-0.55, -0.15, 'inside: stable\n(discrete time)', fontsize=7, ha='center', va='top')
    ax.set_xlim(-2, 2); ax.set_ylim(-2, 2); ax.set_aspect('equal')
    ax.set_xlabel('Re'); ax.set_ylabel('Im')
    ax.set_title('where the eigenvalues must lie', fontsize=9)
    f.tight_layout()
    save('IST-1-types')


@fig('IST-2-growth')
def ist_growth():
    from scipy.special import iv
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    k = np.linspace(0.1, 800, 2000)
    rho1, rho2, sig = 1000.0, 1.2, 0.072
    A = (rho1 - rho2) / (rho1 + rho2)
    s2 = A * 9.81 * k - sig * k ** 3 / (rho1 + rho2)
    ax.plot(2 * np.pi / k * 100, np.sqrt(np.clip(s2, 0, None)), color=INK, lw=2)
    kc = np.sqrt((rho1 - rho2) * 9.81 / sig)
    ax.axvline(2 * np.pi / kc * 100, color=RED, ls='--', lw=1)
    ax.text(2 * np.pi / kc * 100 * 1.1, 2, f'cutoff {2 * np.pi / kc * 100:.1f} cm', color=RED, fontsize=8)
    ax.set_xscale('log'); ax.set_xlabel('wavelength (cm)'); ax.set_ylabel(r'growth rate (s$^{-1}$)')
    ax.set_title('Rayleigh-Taylor: water above air', fontsize=9)
    ax = axs[1]
    x = np.linspace(0.001, 1, 400)
    w2 = x * (1 - x ** 2) * iv(1, x) / iv(0, x)
    ax.plot(x, np.sqrt(w2), color=INK, lw=2)
    i = np.argmax(w2)
    ax.plot(x[i], np.sqrt(w2[i]), 'o', color=RED)
    ax.text(x[i], np.sqrt(w2[i]) + 0.02, f'fastest: $kR$ = {x[i]:.3f}, $\\lambda$ = {2 * np.pi / x[i]:.2f} R', ha='center', fontsize=8)
    ax.axvline(1, color=RED, ls='--', lw=1); ax.text(0.97, 0.05, r'$\lambda=2\pi R$', ha='right', fontsize=8, color=RED)
    ax.set_xlabel('$kR$'); ax.set_ylabel(r'growth rate / $\sqrt{\gamma/\rho R^3}$'); ax.set_ylim(0, 0.42)
    ax.set_title('Plateau-Rayleigh: a liquid jet breaks into drops', fontsize=9)
    f.tight_layout()
    save('IST-2-growth')

@fig('IPK-1-shape')
def ipk_shape():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    V = 1000 / 21.5
    x = np.logspace(-1, 1, 300)
    r = (V / (2 * np.pi * x)) ** (1 / 3)
    h = 2 * r * x
    A = 2 * np.pi * r ** 2 + 2 * np.pi * r * h
    Asph = 4 * np.pi * (3 * V / (4 * np.pi)) ** (2 / 3)
    ax.semilogx(x, A, color=INK, lw=2, label='cylinder')
    ax.axhline(Asph, color=BLUE, ls='--', lw=1.2, label=f'sphere: {Asph:.1f} cm$^2$')
    ax.plot(1, A[np.argmin(np.abs(x - 1))], 'o', color=RED)
    ax.text(1.1, A.min() - 3, f'h = d = {2 * r[np.argmin(np.abs(x - 1))] * 10:.1f} mm: {A.min():.1f} cm$^2$', color=RED, fontsize=8)
    ax.set_xlabel('height / diameter'); ax.set_ylabel(r'surface area (cm$^2$)'); ax.set_ylim(50, 120)
    ax.legend(fontsize=7, frameon=False, loc='upper center')
    ax.set_title('1 kg of Pt-10Ir (21.5 g/cm$^3$): least area at h = d', fontsize=9)
    ax = axs[1]
    t = np.linspace(0, 36, 400)
    m = np.where(t < 3, 1.11 * t, 1.11 * 3 + (t - 3) / 12)
    ax.plot(t, m, color=INK, lw=2)
    ax.axvline(3, color=GREY, ls=':', lw=1)
    ax.text(0.3, 4.6, r'1.11 $\mu$g per month', fontsize=8); ax.text(14, 4.6, r'then about 1 $\mu$g per year', fontsize=8)
    ax.set_xlabel('months after BIPM cleaning'); ax.set_ylabel(r'mass gained ($\mu$g)'); ax.set_ylim(0, 6.5)
    ax.set_title('BIPM model of surface contamination', fontsize=9)
    f.tight_layout()
    save('IPK-1-shape')


@fig('IPK-2-drift')
def ipk_drift():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6), gridspec_kw={'width_ratios': [1, 1.3]})
    ax = axs[0]
    ax.plot([1889, 1948, 1989], [-39, -19, -39], 'o-', color=BLUE, lw=1.6, label='K20 (US national standard)')
    ax.plot([1889, 1989, 1999], [-75, -106, -116], 's-', color=RED, lw=1.6, label='K4 (US check standard)')
    ax.axhline(0, color=GREY, lw=0.8); ax.text(1890, 3, 'IPK, by definition', fontsize=7, color=GREY)
    ax.set_xlabel('year of verification'); ax.set_ylabel(r'mass $-$ 1 kg ($\mu$g)'); ax.set_ylim(-130, 15)
    ax.legend(fontsize=7, frameon=False, loc='lower left')
    ax.set_title('two US prototypes against the IPK', fontsize=9)
    ax = axs[1]
    units = ['N', 'Pa', 'J', 'W', 'mol', 'cd', 'lm', 'kat', 'A', 'C', 'V', 'Wb', 'T', r'$\Omega$', 'F', 'S', 'H', 'Gy']
    ex = [1, 1, 1, 1, 1, 1, 1, 1, .5, .5, .5, .5, .5, 0, 0, 0, 0, 0]
    cols = [RED if e == 1 else (ORANGE if e == .5 else GREY) for e in ex]
    ax.bar(range(len(units)), ex, color=cols)
    ax.set_xticks(range(len(units))); ax.set_xticklabels(units, fontsize=8)
    ax.set_yticks([0, 0.5, 1]); ax.set_yticklabels(['0', '1/2', '1'])
    ax.set_ylabel(r'exponent $p$ in unit $\propto m_{IPK}^{\,p}$')
    ax.set_title('pre-2019 SI: how each unit followed the IPK', fontsize=9)
    f.tight_layout()
    save('IPK-2-drift')

@fig('QIM-1-bell')
def qim_bell():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    th = np.linspace(0, 180, 361)
    ax.plot(th, -np.cos(np.radians(th)), color=BLUE, lw=2, label=r'quantum: $E=-\cos\theta$')
    ax.plot(th, -1 + 2 * th / 180, color=RED, lw=1.8, ls='--', label='simplest local hidden variables')
    ax.set_xlabel(r'angle between the two analysers $\theta$ (degrees)'); ax.set_ylabel(r'correlation $E(\theta)$')
    ax.set_xticks([0, 45, 90, 135, 180]); ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('singlet pair: correlation of the two results', fontsize=9)
    ax = axs[1]
    ax.axhspan(0, 2, color=RED, alpha=0.10); ax.text(0.5, 1.0, 'allowed by any local\nhidden-variable theory', ha='center', fontsize=8, color=RED)
    ax.axhline(2 * np.sqrt(2), color=BLUE, ls='--', lw=1.2); ax.text(1.55, 2 * np.sqrt(2) + 0.04, r'quantum maximum $2\sqrt{2}$', fontsize=8, color=BLUE, ha='right')
    for x, S, e, lab in ((0.5, 2.73, 0.02, 'Weihs et al. 1998\n(locality loophole closed)'), (1.2, 2.42, 0.20, 'Hensen et al. 2015\n(loophole-free)')):
        ax.errorbar(x, S, yerr=e, fmt='o', color=INK, capsize=4)
        ax.text(x + 0.08, S - 0.38, lab, fontsize=7)
    ax.set_xlim(0, 1.8); ax.set_ylim(0, 3.2); ax.set_xticks([])
    ax.set_ylabel('CHSH value $S$')
    ax.set_title('experiment: local hidden variables excluded', fontsize=9)
    f.tight_layout()
    save('QIM-1-bell')


@fig('QIM-2-bohm')
def qim_bohm():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.8), gridspec_kw={'width_ratios': [1.4, 1]})
    ax = axs[0]
    # two Gaussian slits, units hbar = m = 1; free evolution of each packet
    d, s0 = 8.0, 0.5
    def psi(x, t):
        st = s0 * (1 + 1j * t / (2 * s0 ** 2))
        g = lambda x0: np.exp(-(x - x0) ** 2 / (4 * s0 * st)) / np.sqrt(st)
        return g(-d / 2) + g(d / 2)
    def vel(x, t, h=1e-5):
        p = psi(x, t)
        dp = (psi(x + h, t) - psi(x - h, t)) / (2 * h)
        return np.imag(dp / p)
    rng = np.random.default_rng(3)
    n = 3000
    x0 = np.concatenate([rng.normal(-d / 2, s0, n // 2), rng.normal(d / 2, s0, n // 2)])
    T = np.linspace(0, 6, 1500); dt = T[1] - T[0]
    X = np.empty((len(T), len(x0))); X[0] = x0
    for i in range(1, len(T)):
        x = X[i - 1]
        k1 = vel(x, T[i - 1]); k2 = vel(x + dt / 2 * k1, T[i - 1] + dt / 2)
        k3 = vel(x + dt / 2 * k2, T[i - 1] + dt / 2); k4 = vel(x + dt * k3, T[i])
        X[i] = x + dt / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
    show = np.concatenate([np.argsort(x0[:n // 2])[::50], n // 2 + np.argsort(x0[n // 2:])[::50]])
    for j in show:
        ax.plot(T, X[:, j], color=BLUE if x0[j] < 0 else RED, lw=0.6)
    ax.axhline(0, color=GREY, lw=0.6, ls=':')
    ax.set_xlabel(r'time ($m\sigma_0^2/\hbar$ units)'); ax.set_ylabel('transverse position')
    ax.set_ylim(-16, 16)
    ax.set_title('de Broglie-Bohm trajectories behind two slits', fontsize=9)
    ax = axs[1]
    xs = np.linspace(-16, 16, 1200)
    rho = np.abs(psi(xs, T[-1])) ** 2
    rho = rho / np.trapezoid(rho, xs)
    ax.hist(X[-1], bins=80, range=(-16, 16), orientation='horizontal', density=True, color=GREY, alpha=0.6,
            label='arrivals of 3000 trajectories')
    ax.plot(rho, xs, color=INK, lw=1.3, label=r'$|\psi|^2$ at the screen')
    ax.set_ylim(-16, 16); ax.set_xlabel('probability density')
    ax.legend(fontsize=7, frameon=False, loc='lower right')
    ax.set_title('the fringes are reproduced', fontsize=9)
    f.tight_layout()
    save('QIM-2-bohm')

@fig('INV-1-lorentz')
def inv_lorentz():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 4.0))
    ax = axs[0]
    eta = np.linspace(-1.6, 1.6, 300)
    for s2, col in ((1, BLUE), (4, BLUE), (-1, RED), (-4, RED)):
        r = np.sqrt(abs(s2))
        if s2 > 0:
            ax.plot(r * np.sinh(eta), r * np.cosh(eta), color=col, lw=1)
        else:
            ax.plot(r * np.cosh(eta), r * np.sinh(eta), color=col, lw=1)
    ax.plot([-3, 3], [-3, 3], color=ORANGE, lw=1.2); ax.plot([-3, 3], [3, -3], color=ORANGE, lw=1.2)
    x0, t0 = 0.5, 2.0
    for b in (-0.6, -0.3, 0, 0.3, 0.6):
        g = 1 / np.sqrt(1 - b ** 2)
        ax.plot(g * (x0 - b * t0), g * (t0 - b * x0), 'o', color=INK, ms=4)
    r0 = np.sqrt(t0 ** 2 - x0 ** 2)
    ax.plot(r0 * np.sinh(eta), r0 * np.cosh(eta), color=INK, lw=0.8, ls='--')
    ax.text(-2.9, 2.75, 'one event seen from 5 frames', fontsize=7)
    ax.text(1.6, 0.25, r'$s^2<0$', color=RED, fontsize=8); ax.text(-0.3, 1.2, r'$s^2>0$', color=BLUE, fontsize=8)
    ax.set_xlim(-3, 3); ax.set_ylim(-3, 3); ax.set_aspect('equal')
    ax.set_xlabel('$x$'); ax.set_ylabel('$ct$')
    ax.set_title(r'invariant interval: $s^2=(ct)^2-x^2$ is fixed', fontsize=9)
    ax = axs[1]
    b = np.linspace(0, 0.99, 300); g = 1 / np.sqrt(1 - b ** 2)
    E0 = 1.0
    Ep = g * E0; cBp = g * b * E0
    ax.plot(b, Ep, color=BLUE, lw=2, label=r"$E'_y=\gamma E$")
    ax.plot(b, cBp, color=RED, lw=2, label=r"$cB'_z=-\gamma\beta E$ (magnitude)")
    ax.plot(b, Ep ** 2 - cBp ** 2, color=INK, lw=2, ls='--', label=r"$E'^2-c^2B'^2$")
    ax.set_ylim(0, 5); ax.set_xlabel(r'frame speed $\beta=v/c$'); ax.set_ylabel('in units of the rest-frame $E$')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('a pure electric field seen from a moving frame', fontsize=9)
    f.tight_layout()
    save('INV-1-lorentz')


@fig('INV-2-michelson')
def inv_michelson():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6), gridspec_kw={'width_ratios': [1, 1.3]})
    ax = axs[0]
    ax.set_xlim(0, 10); ax.set_ylim(0, 10); ax.axis('off')
    ax.add_patch(Rectangle((0.3, 4.6), 1.0, 0.8, color=ORANGE)); ax.text(0.8, 3.9, 'lamp', ha='center', fontsize=7)
    ax.plot([1.3, 8.6], [5, 5], color=RED, lw=1.2); ax.plot([4.5, 4.5], [5, 9.2], color=RED, lw=1.2)
    ax.plot([4.5, 4.5], [5, 0.9], color=RED, lw=1.2, ls='--')
    ax.plot([4.0, 5.0], [4.5, 5.5], color=INK, lw=2.5); ax.text(5.1, 4.2, 'beam splitter', fontsize=7)
    ax.plot([8.7, 8.7], [4.3, 5.7], color=INK, lw=3); ax.plot([3.8, 5.2], [9.3, 9.3], color=INK, lw=3)
    ax.text(8.9, 5.0, 'mirror', fontsize=7, va='center'); ax.text(4.5, 9.6, 'mirror', fontsize=7, ha='center')
    ax.add_patch(Rectangle((4.1, 0.2), 0.8, 0.6, color=GREY)); ax.text(5.1, 0.4, 'fringes', fontsize=7)
    ax.annotate('', (8.5, 2.5), (6.0, 2.5), arrowprops=dict(arrowstyle='->', color=BLUE))
    ax.text(6.0, 1.8, 'assumed ether wind', fontsize=7, color=BLUE)
    ax.set_title('Michelson-Morley interferometer (1887)', fontsize=9)
    ax = axs[1]
    th = np.linspace(0, 360, 400)
    ax.plot(th, 0.2 * np.cos(np.radians(2 * th)), color=BLUE, lw=2, label='expected with an ether (0.4 fringe swing)')
    ax.axhspan(-0.01, 0.01, color=RED, alpha=0.25, label='observed: below 1/20 of expected')
    ax.axhline(0, color=INK, lw=1, ls=':')
    ax.set_xticks([0, 90, 180, 270, 360]); ax.set_ylim(-0.3, 0.35)
    ax.set_xlabel('rotation of the apparatus (degrees)'); ax.set_ylabel('fringe shift')
    ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title('the speed of light is the same in every direction', fontsize=9)
    f.tight_layout()
    save('INV-2-michelson')

@fig('IRR-1-geometry')
def irr_geometry():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    lat = np.radians(31.8)
    h = np.linspace(-6, 6, 400)
    for dec, col, lab in ((np.radians(23.44), RED, 'June 21'), (0.0, INK, 'equinox'), (np.radians(-23.44), BLUE, 'Dec 21')):
        cz = np.sin(lat) * np.sin(dec) + np.cos(lat) * np.cos(dec) * np.cos(np.radians(15 * h))
        cz = np.clip(cz, 0, None)
        am = np.where(cz > 0.02, 1 / np.maximum(cz, 0.02), np.inf)
        dni = np.where(cz > 0.02, 1353 * 0.7 ** (am ** 0.678), 0)
        ax.plot(h + 12, 1.1 * dni * cz, color=col, lw=1.8, label=f'{lab}: {np.trapezoid(1.1 * dni * cz, h) / 1000:.1f} kWh/m$^2$')
    ax.set_xlim(5, 19); ax.set_ylim(0, 1100)
    ax.set_xlabel('solar time (h)'); ax.set_ylabel(r'horizontal irradiance (W/m$^2$)')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title(r'clear sky at 31.8$^\circ$N (Jerusalem), simple model', fontsize=9)
    ax = axs[1]
    a = np.linspace(0, 90, 200)
    ax.plot(a, np.cos(np.radians(a)), color=INK, lw=2, label=r'$E_e=E_\perp\cos\alpha$')
    r = np.linspace(1, 3, 200)
    ax2 = ax.twiny()
    ax2.plot(r, 1 / r ** 2, color=RED, lw=2, ls='--')
    ax2.set_xlabel('distance from a point source ($r/r_0$)', color=RED, fontsize=8)
    ax2.tick_params(axis='x', colors=RED)
    ax.text(5, 0.12, r'red: $E\propto1/r^2$; at $\sqrt{2}\,r_0$ it halves', color=RED, fontsize=8)
    ax.set_xlabel(r'angle between beam and surface normal $\alpha$ (degrees)'); ax.set_ylabel(r'$E_e/E_\perp$')
    ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_ylim(0, 1.05)
    f.tight_layout()
    save('IRR-1-geometry')


@fig('IRR-2-spectral')
def irr_spectral():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    h_, c_, k_ = 6.62607015e-34, 299792458.0, 1.380649e-23
    T = 5772.0
    scale = (6.957e8 / 1.495978707e11) ** 2 * np.pi
    lam = np.linspace(100e-9, 3000e-9, 2000)
    El = scale * 2 * h_ * c_ ** 2 / lam ** 5 / np.expm1(h_ * c_ / (lam * k_ * T)) * 1e-9
    ax = axs[0]
    ax.plot(lam * 1e9, El, color=INK, lw=2)
    i = np.argmax(El); ax.plot(lam[i] * 1e9, El[i], 'o', color=RED)
    ax.text(lam[i] * 1e9 + 60, El[i], f'peak {lam[i] * 1e9:.0f} nm', fontsize=8, color=RED)
    ax.axvspan(380, 750, color=ORANGE, alpha=0.12)
    ax.set_xlabel('wavelength (nm)'); ax.set_ylabel(r'$E_{e,\lambda}$ (W m$^{-2}$ nm$^{-1}$)')
    lw = np.logspace(-7.5, -3, 20000)
    tot = np.trapezoid(scale * 2 * h_ * c_ ** 2 / lw ** 5 / np.expm1(h_ * c_ / (lw * k_ * T)), lw)
    ax.set_title(f'5772 K black body at 1 au: total {tot:.0f} W/m$^2$', fontsize=9)
    ax = axs[1]
    nu = np.linspace(1e13, 3e15, 3000)
    En = scale * 2 * h_ * nu ** 3 / c_ ** 2 / np.expm1(h_ * nu / (k_ * T)) * 1e12
    ax.plot(nu / 1e12, En, color=INK, lw=2)
    j = np.argmax(En); ax.plot(nu[j] / 1e12, En[j], 'o', color=RED)
    ax.text(nu[j] / 1e12 + 60, En[j], f'peak {nu[j] / 1e12:.0f} THz = {c_ / nu[j] * 1e9:.0f} nm', fontsize=8, color=RED)
    ax.set_xlabel('frequency (THz)'); ax.set_ylabel(r'$E_{e,\nu}$ (W m$^{-2}$ THz$^{-1}$)')
    ax.set_title('same spectrum per unit frequency: the peak moves', fontsize=9)
    f.tight_layout()
    save('IRR-2-spectral')

def _joj_rcsj(i_bias, Q, phi0=0.0, v0=0.0, steps=6000, dt=0.02, a=0.0, Om=0.0):
    # phi'' + phi'/Q + sin phi = i + a sin(Om t); returns mean phi' over the second half
    phi = np.full_like(i_bias, phi0, dtype=float); v = np.full_like(i_bias, v0, dtype=float)
    acc = np.zeros_like(i_bias, dtype=float); t = 0.0
    for k in range(steps):
        f = i_bias + a * np.sin(Om * t) - np.sin(phi) - v / Q
        v = v + dt * f; phi = phi + dt * v; t += dt
        if k >= steps // 2:
            acc += v
    return acc / (steps - steps // 2), phi, v


@fig('JOJ-1-washboard')
def joj_washboard():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    ph = np.linspace(-2 * np.pi, 4 * np.pi, 600)
    for i, col in ((0, INK), (0.5, BLUE), (0.9, GREEN), (1.2, RED)):
        ax.plot(ph / np.pi, -np.cos(ph) - i * ph, color=col, lw=1.6, label=f'$I/I_c$ = {i}')
    ax.set_xlabel(r'phase difference $\varphi/\pi$'); ax.set_ylabel(r'$U/E_J$')
    ax.legend(fontsize=7, frameon=False, loc='lower left')
    ax.set_title(r'tilted washboard: $U=-E_J\cos\varphi-(\hbar I/2e)\varphi$', fontsize=9)
    ax = axs[1]
    up = np.linspace(0, 2.0, 81)
    ii = np.linspace(0, 2.0, 400)
    ax.plot(np.sqrt(np.clip(ii ** 2 - 1, 0, None)), ii, color=BLUE, lw=1.8, label=r'overdamped (RSJ): $V=R\sqrt{I^2-I_c^2}$')
    for Q, col, lab in ((4.0, RED, r'underdamped, $Q=4$'),):
        vu = []; phi = 0.0; v = 0.0
        for i in up:
            m, phi_, v_ = _joj_rcsj(np.array([i]), Q, phi, v)
            vu.append(m[0]); phi, v = phi_[0], v_[0]
        vd = []
        for i in up[::-1]:
            m, phi_, v_ = _joj_rcsj(np.array([i]), Q, phi, v)
            vd.append(m[0]); phi, v = phi_[0], v_[0]
        ax.plot(np.array(vu) / Q, up, color=col, lw=1.6, label=lab + ' (sweep up)')
        ax.plot(np.array(vd) / Q, up[::-1], color=col, lw=1.0, ls='--')
    ax.plot([0, 2.0], [0, 2.0], color=GREY, lw=0.8, ls=':'); ax.text(1.45, 1.3, 'ohmic $V=IR$', fontsize=7, color=GREY)
    ax.set_xlabel(r'mean voltage $\langle V\rangle/I_cR$'); ax.set_ylabel(r'bias current $I/I_c$')
    ax.legend(fontsize=7, frameon=False, loc='lower right')
    ax.set_title('RCSJ model: current-voltage curve (dashed: sweep down)', fontsize=9)
    f.tight_layout()
    save('JOJ-1-washboard')


@fig('JOJ-2-squid')
def joj_squid():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    fl = np.linspace(-2, 2, 400)
    ax.plot(fl, 2 * np.abs(np.cos(np.pi * fl)), color=INK, lw=2, label='identical junctions')
    a = 0.2
    ax.plot(fl, 2 * np.sqrt(np.cos(np.pi * fl) ** 2 + a ** 2 * np.sin(np.pi * fl) ** 2), color=BLUE, lw=1.5, ls='--', label='20% asymmetry')
    ax.set_xlabel(r'flux through the loop $\Phi/\Phi_0$'); ax.set_ylabel(r'SQUID critical current / $I_c$')
    ax.legend(fontsize=7, frameon=False, loc='lower right'); ax.set_ylim(0, 2.2)
    ax.set_title(r'DC SQUID: $I_c(\Phi)=2I_c|\cos(\pi\Phi/\Phi_0)|$', fontsize=9)
    ax = axs[1]
    ib = np.linspace(0, 3.0, 500)
    Om = 1.0; a = 1.0; dt = 0.01
    phi = np.zeros_like(ib); t = 0.0
    nper = 300; nsteps = int(nper * 2 * np.pi / Om / dt)
    acc = np.zeros_like(ib)
    for k in range(nsteps):
        dphi = ib + a * np.sin(Om * t) - np.sin(phi)
        phi = phi + dt * dphi; t += dt
        if k >= nsteps // 3:
            acc += dphi
    m = acc / (nsteps - nsteps // 3)
    ax.plot(m / Om, ib, color=INK, lw=1.5)
    for n in range(0, 4):
        ax.axvline(n, color=RED, lw=0.6, ls=':')
    ax.set_xlabel(r'mean voltage in units of $\hbar\omega/2e$'); ax.set_ylabel(r'dc bias $I/I_c$'); ax.set_xlim(-0.1, 3.3)
    ax.set_title(r'Shapiro steps under microwaves: $V=n\,hf/2e$', fontsize=9)
    f.tight_layout()
    save('JOJ-2-squid')

@fig('LCO-1-contraction')
def lco_contraction():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.9))
    ax = axs[0]
    b = np.linspace(0, 0.9999, 2000)
    ax.plot(b, np.sqrt(1 - b ** 2), color=INK, lw=2)
    for bb, lab, dx, dy in ((0.0447, '0.0447c: 99.9%', 0.0, -0.10), (0.141, '0.141c: 99%', 0.05, -0.20), (0.866, '0.866c: 50%', -0.03, -0.03), (0.998, '0.998c (cosmic-ray muon): 6%', -0.03, 0.0)):
        y = np.sqrt(1 - bb ** 2)
        ax.plot(bb, y, 'o', color=RED, ms=4)
        ax.annotate(lab, (bb, y), (bb + dx - 0.02, y + dy), fontsize=7, ha='right' if bb > 0.5 else 'left', arrowprops=dict(arrowstyle='-', color=GREY, lw=0.5))
    ax.set_xlabel(r'$\beta=v/c$'); ax.set_ylabel(r'$L/L_0=\sqrt{1-\beta^2}$'); ax.set_ylim(0, 1.05)
    ax.set_title('measured length of a moving rod', fontsize=9)
    ax = axs[1]
    beta = 0.6; g = 1 / np.sqrt(1 - beta ** 2); L0 = 1.0
    t = np.linspace(-0.5, 3, 10)
    # rod at rest in S' : endpoints x' = 0 and x' = L0 ; in S they move with speed beta
    for xp in (0, L0):
        tt = np.linspace(-0.2, 2.8, 50)
        ax.plot(xp / g + beta * tt, tt, color=BLUE, lw=1.6)
    ax.fill_betweenx(np.linspace(-0.2, 2.8, 50), beta * np.linspace(-0.2, 2.8, 50), L0 / g + beta * np.linspace(-0.2, 2.8, 50), color=BLUE, alpha=0.10)
    ax.plot([0, L0 / g], [0, 0], color=RED, lw=3, label=r'S: ends at the same $t$: $L_0/\gamma$')
    tp = 1.2
    xs = np.array([0, L0]); x_ = (xs + beta * tp) * g; t_ = (tp + beta * xs) * g
    ax.plot(x_, t_, color=GREEN, lw=3, label=r"S': ends at the same $t'$: $L_0$")
    ax.plot([-0.3, 3], [0, 0], color=GREY, lw=0.6); ax.plot([0, 0], [-0.3, 3], color=GREY, lw=0.6)
    ax.set_xlim(-0.3, 3); ax.set_ylim(-0.3, 3); ax.set_aspect('equal')
    ax.set_xlabel('$x$'); ax.set_ylabel('$ct$')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title(r'world strip of a rod moving at 0.6c', fontsize=9)
    f.tight_layout()
    save('LCO-1-contraction')


@fig('LCO-2-terrell')
def lco_terrell():
    f, axs = plt.subplots(1, 3, figsize=(9.0, 3.2), sharey=True)
    for ax, beta in zip(axs, (0.0, 0.5, 0.9)):
        g = np.sqrt(1 - beta ** 2)
        # far-away camera looking along -y at a cube of side 1 moving along +x
        front = g; side = beta
        ax.add_patch(Rectangle((side, 0), front, 1, color=BLUE, alpha=0.6))
        if beta > 0:
            ax.add_patch(Rectangle((0, 0), side, 1, color=RED, alpha=0.5))
        ax.text(side + front / 2, 0.5, f'front\n{front:.2f}', ha='center', va='center', fontsize=8)
        if beta > 0:
            ax.text(side / 2, 0.5, f'rear\n{side:.2f}', ha='center', va='center', fontsize=7)
        ax.set_xlim(-0.1, 1.6); ax.set_ylim(-0.1, 1.3); ax.set_aspect('equal'); ax.axis('off')
        ax.set_title(fr'$\beta={beta}$: image width {front + side:.2f}', fontsize=9)
    f.suptitle('photograph of a unit cube passing a distant camera: rotated, not squashed', fontsize=9)
    f.tight_layout()
    save('LCO-2-terrell')

@fig('LAE-1-types')
def lae_types():
    f, ax = plt.subplots(figsize=(9.0, 3.8))
    ax.set_xlim(0, 10); ax.set_ylim(0, 4.6); ax.axis('off')
    y0 = 4.0
    for x, lab in ((0.6, '0'), (2.4, r'$\mathfrak{h}$'), (5.0, r'$\mathfrak{e}$'), (7.6, r'$\mathfrak{g}$'), (9.4, '0')):
        ax.text(x, y0, lab, fontsize=14, ha='center', va='center')
    for (a, b, lab) in ((0.8, 2.1, ''), (2.7, 4.7, r'$i$ (injective)'), (5.3, 7.3, r'$s$ (onto)'), (7.9, 9.2, '')):
        ax.annotate('', (b, y0), (a, y0), arrowprops=dict(arrowstyle='->', color=INK, lw=1.4))
        ax.text((a + b) / 2, y0 + 0.3, lab, ha='center', fontsize=8)
    ax.text(5.0, 3.35, r'exact: $\ker s=\mathrm{im}\,i$, so $\mathfrak{h}$ is an ideal and $\mathfrak{g}\cong\mathfrak{e}/\mathfrak{h}$', ha='center', fontsize=9)
    boxes = ((0.2, 'trivial', r'$\mathfrak{e}=\mathfrak{h}\oplus\mathfrak{g}$' + '\nboth are ideals', GREEN),
             (2.7, 'split (semidirect)', r'$\mathfrak{g}$ is a subalgebra' + '\n' + r'$[G,H]=\psi_G(H)$', BLUE),
             (5.2, 'central', r'$\mathfrak{h}\subset Z(\mathfrak{e})$' + '\n' + r'$[G_1,G_2]_{\mathfrak{e}}=$' + '\n' + r'$[G_1,G_2]+\varphi(G_1,G_2)C$', RED),
             (7.7, 'by a derivation', r'$\mathfrak{g}=\mathbb{C}\delta$' + '\n' + r'$[\delta,H]=\delta(H)$' + '\n(a special split)', ORANGE))
    for x, t, body, col in boxes:
        ax.add_patch(Rectangle((x, 0.3), 2.2, 2.4, fill=False, ec=col, lw=1.6))
        ax.text(x + 1.1, 2.4, t, ha='center', fontsize=9, color=col, weight='bold')
        ax.text(x + 1.1, 1.4, body, ha='center', va='center', fontsize=8)
    ax.text(2.55, 1.4, r'$\subset$', fontsize=14, ha='center', va='center')
    ax.text(5.0, 0.05, 'examples: Poincare = translations (split) by Lorentz;  Heisenberg = central extension of R^2;  affine Kac-Moody = loop algebra, central, then derivation', ha='center', fontsize=7, color=GREY)
    save('LAE-1-types')


@fig('LAE-2-virasoro')
def lae_virasoro():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    m = np.arange(-6, 7)
    ax.axhline(0, color=GREY, lw=0.6)
    mm = np.linspace(-6, 6, 300)
    ax.plot(mm, (mm ** 3 - mm) / 12, color=INK, lw=1.2)
    ax.plot(m, (m ** 3 - m) / 12, 'o', color=RED, ms=5, label=r'$(m^3-m)/12$')
    ax.plot(mm, mm / 12 * 3, color=BLUE, ls='--', lw=1.2, label=r'$\gamma m$: a coboundary (removable)')
    for k in (-1, 0, 1):
        ax.plot(k, 0, 's', color=GREEN, ms=7)
    ax.text(0.3, 2.5, r'zero at $m=0,\pm1$:' + '\n' + r'$\mathfrak{sl}(2)$ unextended', fontsize=8, color=GREEN)
    ax.set_xlabel('$m$'); ax.set_ylabel(r'central term in $[L_m,L_{-m}]$ per unit $c$')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('Virasoro 2-cocycle', fontsize=9)
    ax = axs[1]
    labels = ['26 bosons', 'b,c ghosts', 'total', '', '10 bosons', '10 fermions', 'ghosts', 'total']
    vals = [26, -26, 0, 0, 10, 5, -15, 0]
    cols = [BLUE, RED, INK, 'none', BLUE, GREEN, RED, INK]
    ax.bar(range(len(vals)), vals, color=cols)
    ax.axhline(0, color=GREY, lw=0.6)
    ax.set_xticks(range(len(vals))); ax.set_xticklabels(labels, rotation=30, ha='right', fontsize=7)
    ax.text(1, -33, 'bosonic string: D = 26', ha='center', fontsize=8)
    ax.text(5.5, -33, 'superstring: D = 10', ha='center', fontsize=8)
    ax.set_ylim(-36, 30)
    ax.set_ylabel('contribution to the central charge $c$')
    ax.set_title('anomaly cancellation fixes the dimension', fontsize=9)
    f.tight_layout()
    save('LAE-2-virasoro')

@fig('LSA-1-blocks')
def lsa_blocks():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.8), gridspec_kw={'width_ratios': [1, 1.2]})
    ax = axs[0]
    m, n = 3, 2
    ax.add_patch(Rectangle((0, n), m, m, color=BLUE, alpha=0.35)); ax.add_patch(Rectangle((m, 0), n, n, color=BLUE, alpha=0.35))
    ax.add_patch(Rectangle((m, n), n, m, color=RED, alpha=0.35)); ax.add_patch(Rectangle((0, 0), m, n, color=RED, alpha=0.35))
    ax.text(m / 2, n + m / 2, 'A\n(m x m)\neven', ha='center', va='center', fontsize=9)
    ax.text(m + n / 2, n / 2, 'D\n(n x n)\neven', ha='center', va='center', fontsize=9)
    ax.text(m + n / 2, n + m / 2, 'B\nodd', ha='center', va='center', fontsize=9)
    ax.text(m / 2, n / 2, 'C\nodd', ha='center', va='center', fontsize=9)
    ax.plot([0, m + n, m + n, 0, 0], [0, 0, m + n, m + n, 0], color=INK, lw=1)
    ax.set_xlim(-0.2, m + n + 0.2); ax.set_ylim(-0.6, m + n + 0.2); ax.set_aspect('equal'); ax.axis('off')
    ax.text((m + n) / 2, -0.45, r'$\mathfrak{gl}(3|2)$: str $=$ tr A $-$ tr D', ha='center', fontsize=9)
    ax.set_title('even and odd blocks', fontsize=9)
    ax = axs[1]; ax.axis('off')
    rows = [('even, even', r'$[x,y]=xy-yx$', 'commutator', BLUE), ('even, odd', r'$[x,y]=xy-yx$', 'commutator', BLUE),
            ('odd, odd', r'$[x,y]=xy+yx$', 'anticommutator', RED)]
    for k, (a, b, c, col) in enumerate(rows):
        y = 0.8 - 0.25 * k
        ax.text(0.02, y, a, fontsize=10); ax.text(0.35, y, b, fontsize=11, color=col); ax.text(0.75, y, c, fontsize=9, color=col)
    ax.text(0.02, 0.1, r'super Jacobi with signs $(-1)^{|x||z|}$; degree of $[x,y]$ = $|x|+|y|$ mod 2', fontsize=8)
    ax.set_title(r'supercommutator $[x,y]=xy-(-1)^{|x||y|}yx$', fontsize=9)
    save('LSA-1-blocks')


@fig('LSA-2-susyqm')
def lsa_susyqm():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.8), sharey=True)
    x = np.linspace(-3.5, 3.5, 400)
    for ax, sgn, lab, levels, col in ((axs[0], -1, r'$H_-=\frac{1}{2}(p^2+x^2-1)$', range(0, 5), BLUE),
                                     (axs[1], +1, r'$H_+=\frac{1}{2}(p^2+x^2+1)$', range(1, 5), RED)):
        ax.plot(x, 0.5 * (x ** 2 + sgn), color=INK, lw=1.5)
        for E in levels:
            xt = np.sqrt(max(2 * E - sgn, 0))
            ax.plot([-xt, xt], [E, E], color=col, lw=2)
            ax.text(xt + 0.1, E, f'E = {E}', fontsize=7, va='center')
        ax.set_ylim(-0.8, 5.5); ax.set_xlim(-3.5, 3.5); ax.set_xlabel('$x$')
        ax.set_title(lab, fontsize=9)
    axs[0].set_ylabel(r'energy ($\hbar\omega$)')
    axs[0].text(-3.3, 0.15, 'unpaired\nground state', fontsize=7, color=BLUE)
    f.suptitle(r'supersymmetric quantum mechanics: $\{Q,Q^\dagger\}=H$ pairs the levels of the two partners', fontsize=9)
    f.tight_layout()
    save('LSA-2-susyqm')

@fig('LDP-1-extraction')
def ldp_extraction():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.8))
    ax = axs[0]
    n = 3.5
    tc = np.arcsin(1 / n)
    ax.add_patch(Rectangle((-3, -2), 6, 2, color=BLUE, alpha=0.15))
    ax.axhline(0, color=INK, lw=1)
    ax.plot(0, -1.2, 'o', color=RED, ms=6)
    for th in np.linspace(-np.pi / 2 + 0.05, np.pi / 2 - 0.05, 25):
        x = 1.2 * np.tan(th)
        if abs(x) > 3:
            continue
        esc = abs(th) < tc
        ax.plot([0, x], [-1.2, 0], color=RED if esc else GREY, lw=1 if esc else 0.6)
        if esc:
            th_out = np.arcsin(n * np.sin(th))
            ax.plot([x, x + 1.5 * np.sin(th_out)], [0, 1.5 * np.cos(th_out)], color=RED, lw=1)
        else:
            ax.plot([x, 2 * x], [0, -1.2], color=GREY, lw=0.6, ls=':')
    ax.text(-2.9, -1.9, f'GaAs, n = {n}: critical angle {np.degrees(tc):.1f}°', fontsize=8)
    ax.text(-2.9, 1.3, 'air', fontsize=8)
    ax.set_xlim(-3, 3); ax.set_ylim(-2, 1.7); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('escape cone: only red rays leave the top face', fontsize=9)
    ax = axs[1]
    nn = np.linspace(1.6, 4.0, 300)
    f_air = (1 - np.sqrt(1 - 1 / nn ** 2)) / 2 * 4 * nn / (nn + 1) ** 2
    ne = 1.5
    f_epo = (1 - np.sqrt(1 - (ne / nn) ** 2)) / 2 * 4 * nn * ne / (nn + ne) ** 2
    ax.plot(nn, 100 * f_air, color=INK, lw=2, label='flat face into air (with Fresnel loss)')
    ax.plot(nn, 100 * f_epo, color=BLUE, lw=2, label='into an epoxy dome, n = 1.5')
    for name, v in (('GaN', 2.45), ('GaP', 3.3), ('GaAs', 3.5), ('Si', 3.96)):
        ax.axvline(v, color=GREY, lw=0.6, ls=':'); ax.text(v, 0.3, name, fontsize=7, ha='center')
    ax.set_xlabel('refractive index of the chip'); ax.set_ylabel('fraction of the light leaving one face (%)')
    ax.set_ylim(0, 10); ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title('light extraction through one flat face', fontsize=9)
    f.tight_layout()
    save('LDP-1-extraction')


@fig('LDP-2-droop')
def ldp_droop():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.8))
    ax = axs[0]
    A, B, C = 1e7, 1e-11, 1e-30
    nc = np.logspace(16, 20.5, 400)
    eta = B * nc ** 2 / (A * nc + B * nc ** 2 + C * nc ** 3)
    J = 1.602e-19 * 3e-7 * (A * nc + B * nc ** 2 + C * nc ** 3)
    ax.semilogx(J, eta, color=INK, lw=2)
    npk = np.sqrt(A / C); i = np.argmin(abs(nc - npk))
    ax.plot(J[i], eta[i], 'o', color=RED)
    ax.text(J[i] * 1.5, eta[i], f'peak {eta[i]:.2f} at n = (A/C)$^{{1/2}}$', fontsize=8, color=RED, va='center')
    ax.set_xlabel(r'current density (A/cm$^2$), 3 nm active layer'); ax.set_ylabel('internal quantum efficiency')
    ax.set_ylim(0, 1)
    ax.set_title(r'ABC model: $\eta=Bn^2/(An+Bn^2+Cn^3)$', fontsize=9)
    ax = axs[1]
    lam = np.linspace(360, 830, 400)
    V = np.exp(-0.5 * ((lam - 555) / 42) ** 2)
    ax.plot(lam, 683 * V, color=GREEN, lw=2, label=r'683 lm/W $\times V(\lambda)$ (approx.)')
    ax.set_xlabel('wavelength (nm)'); ax.set_ylabel('lm per optical watt')
    ax2 = ax.twinx()
    mats = (('GaAs', 1.42), ('AlGaAs', 1.8), ('GaP', 2.26), ('InGaN green', 2.4), ('InGaN blue', 2.7), ('GaN', 3.4))
    for k, (nm, Eg) in enumerate(mats):
        l = 1239.84 / Eg
        if l <= 830:
            ax2.plot(l, Eg, 's', color=RED, ms=5); ax2.text(l + 8, Eg, nm, fontsize=7, va='center')
    ax2.set_ylabel('band gap (eV)', color=RED); ax2.set_ylim(1.4, 3.6)
    ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title(r'$\lambda=hc/E_g=1239.8\,$nm$\,/E_g$[eV]', fontsize=9)
    f.tight_layout()
    save('LDP-2-droop')

@fig('LDN-1-rod')
def ldn_rod():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    L = 1.0
    x = np.linspace(0, L, 400)
    lam = 2.0 + 4.0 * x ** 2
    m = 2.0 * x + 4.0 / 3 * x ** 3
    ax = axs[0]
    ax.plot(x, m, color=INK, lw=2, label=r'mass to the left of $x$: $m(x)$')
    ax.plot(x, lam, color=BLUE, lw=2, ls='--', label=r'linear density $\lambda=dm/dx$')
    M = m[-1]; xc = np.trapezoid(x * lam, x) / M
    ax.axvline(xc, color=RED, lw=1, ls=':'); ax.text(xc + 0.02, 0.4, f'centre of mass {xc:.3f} L', color=RED, fontsize=8)
    ax.set_xlabel('$x/L$'); ax.set_ylabel('kg (or kg/m), L = 1 m')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title(r'rod with $\lambda(x)=2+4x^2$ kg/m: $M=10/3$ kg', fontsize=9)
    ax = axs[1]
    mu = np.logspace(-5, -1, 200)
    for T, col in ((10, GREEN), (70, BLUE), (500, RED)):
        ax.loglog(mu, np.sqrt(T / mu), color=col, lw=1.8, label=f'T = {T} N')
    for nm, m_, T in (('guitar E4 (0.010 in steel)', 3.96e-4, 72.1), ('guitar E2 (wound)', 6.4e-3, 78)):
        ax.plot(m_, np.sqrt(T / m_), 'o', color=INK, ms=4)
        ax.text(m_ * 1.3, np.sqrt(T / m_) * 1.05, nm, fontsize=7)
    ax.set_xlabel(r'linear density $\mu$ (kg/m)'); ax.set_ylabel(r'wave speed $\sqrt{T/\mu}$ (m/s)')
    ax.legend(fontsize=7, frameon=False, loc='lower left')
    ax.set_title('string waves: the basis of the vibroscope', fontsize=9)
    f.tight_layout()
    save('LDN-1-rod')

@fig('LMO-1-graphs')
def lmo_graphs():
    t = np.linspace(0, 20, 2001)
    a = np.where(t < 5, 2.0, np.where(t < 12, 0.0, np.where(t < 17, -2.0, 0.0)))
    v = np.concatenate([[0], np.cumsum((a[1:] + a[:-1]) / 2 * np.diff(t))])
    x = np.concatenate([[0], np.cumsum((v[1:] + v[:-1]) / 2 * np.diff(t))])
    f, axs = plt.subplots(3, 1, figsize=(7.5, 6.0), sharex=True)
    axs[0].plot(t, x, color=INK, lw=2); axs[0].set_ylabel('position x (m)')
    axs[0].text(7.5, x[1000] - 40, 'slope = velocity', fontsize=8, color=BLUE)
    axs[1].plot(t, v, color=BLUE, lw=2); axs[1].fill_between(t, 0, v, color=BLUE, alpha=0.12)
    axs[1].set_ylabel('velocity v (m/s)'); axs[1].text(8, 3, f'area = displacement = {x[-1]:.0f} m', fontsize=8, color=BLUE)
    axs[1].text(0.4, 7, 'slope = acceleration', fontsize=8, color=RED)
    axs[2].plot(t, a, color=RED, lw=2); axs[2].fill_between(t, 0, a, color=RED, alpha=0.12)
    axs[2].set_ylabel(r'a (m/s$^2$)'); axs[2].set_xlabel('time t (s)')
    axs[2].text(0.5, -1.5, 'area = change of velocity', fontsize=8, color=RED)
    axs[0].set_title('accelerate 2 m/s$^2$ for 5 s, cruise 7 s, brake 2 m/s$^2$ for 5 s', fontsize=9)
    f.tight_layout()
    save('LMO-1-graphs')


@fig('LMO-2-examples')
def lmo_examples():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    vmax, tau = 12.2, 1.27
    t = np.linspace(0, 11, 500)
    v = vmax * (1 - np.exp(-t / tau)); x = vmax * (t - tau * (1 - np.exp(-t / tau)))
    ax.plot(t, v, color=BLUE, lw=2, label='speed (m/s)')
    ax2 = ax.twinx(); ax2.plot(t, x, color=INK, lw=1.5, label='distance (m)'); ax2.axhline(100, color=GREY, ls=':', lw=1)
    t100 = t[np.argmin(abs(x - 100))]
    ax2.axvline(t100, color=RED, ls=':', lw=1); ax2.text(t100 - 0.1, 20, f'100 m at {t100:.2f} s', color=RED, fontsize=8, ha='right')
    ax.set_xlabel('time (s)'); ax.set_ylabel('speed (m/s)', color=BLUE); ax2.set_ylabel('distance (m)')
    ax.set_title(r'sprint model $v=v_{max}(1-e^{-t/\tau})$, 12.2 m/s, 1.27 s', fontsize=9)
    ax = axs[1]
    vk = np.linspace(0, 130, 200); vv = vk / 3.6
    react = vv * 1.0; brake = vv ** 2 / (2 * 7.0)
    ax.fill_between(vk, 0, react, color=ORANGE, alpha=0.5, label='reaction, 1 s')
    ax.fill_between(vk, react, react + brake, color=RED, alpha=0.4, label=r'braking, $v^2/2a$, a = 7 m/s$^2$')
    for s in (50, 90, 120):
        d = s / 3.6 + (s / 3.6) ** 2 / 14
        ax.plot(s, d, 'o', color=INK, ms=4); ax.text(s - 3, d + 4, f'{d:.0f} m', fontsize=7, ha='right')
    ax.set_xlabel('speed (km/h)'); ax.set_ylabel('stopping distance (m)')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('stopping a car: linear plus quadratic in speed', fontsize=9)
    f.tight_layout()
    save('LMO-2-examples')

@fig('LIN-1-drifttubes')
def lin_drifttubes():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    T = np.logspace(-3, 4, 400)  # MeV
    for nm, mc2, col in (('electron', 0.511, BLUE), ('proton', 938.27, RED)):
        g = 1 + T / mc2
        ax.semilogx(T, np.sqrt(1 - 1 / g ** 2), color=col, lw=2, label=nm)
    ax.axvline(6, color=GREY, ls=':', lw=1); ax.text(7, 0.3, '6 MeV: electron\nalready 0.997c', fontsize=7)
    ax.axvline(31.5, color=GREY, ls=':', lw=1); ax.text(40, 0.1, 'Alvarez 1947:\n31.5 MeV p, 0.25c', fontsize=7, color=RED)
    ax.set_xlabel('kinetic energy (MeV)'); ax.set_ylabel(r'$\beta=v/c$'); ax.set_ylim(0, 1.05)
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('why electrons and protons need different linacs', fontsize=9)
    ax = axs[1]
    f_rf = 200e6; lam = 299792458 / f_rf
    V = 1.0  # MeV per gap
    n = np.arange(1, 61)
    for nm, mc2, col in (('proton', 938.27, RED), ('electron', 0.511, BLUE)):
        Tk = 0.1 + n * V
        g = 1 + Tk / mc2
        beta = np.sqrt(1 - 1 / g ** 2)
        ax.plot(n, beta * lam / 2, 'o-', color=col, ms=2.5, lw=1, label=f'{nm}: L = βλ/2')
    ax.axhline(lam / 2, color=GREY, ls='--', lw=0.8); ax.text(2, lam / 2 + 0.02, r'$\lambda/2$ = 0.75 m (200 MHz)', fontsize=7)
    ax.set_xlabel('gap number (1 MeV per gap)'); ax.set_ylabel('drift-tube length (m)')
    ax.legend(fontsize=7, frameon=False, loc='center right')
    ax.set_title('Wideroe drift tubes: length grows with speed', fontsize=9)
    f.tight_layout()
    save('LIN-1-drifttubes')


@fig('LIN-2-phase')
def lin_phase():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    ph = np.linspace(-np.pi, np.pi, 400)
    ax.plot(np.degrees(ph), np.sin(ph), color=INK, lw=1.5)
    ps = np.radians(35)
    for d, col, lab in ((-0.35, BLUE, 'early: less kick'), (0, GREEN, 'reference'), (0.35, RED, 'late: more kick')):
        ax.plot(np.degrees(ps + d), np.sin(ps + d), 'o', color=col, ms=7)
        ax.text(np.degrees(ps + d) + 6, np.sin(ps + d) - 0.12, lab, fontsize=7, color=col)
    ax.axhline(0, color=GREY, lw=0.6)
    ax.set_xlabel('RF phase when the particle crosses the gap (degrees)'); ax.set_ylabel(r'gap voltage / $V_0$')
    ax.set_title('phase stability on the rising slope', fontsize=9)
    ax = axs[1]
    E = np.linspace(10, 250, 300)
    rho = 3100.0
    U = 88.46e-6 * E ** 4 / rho
    ax.semilogy(E, U, color=RED, lw=2, label='loss per turn, ring with ρ = 3.1 km')
    ax.semilogy(E, E, color=INK, lw=1, ls='--', label='beam energy itself')
    ax.plot(104.5, 88.46e-6 * 104.5 ** 4 / rho, 'o', color=RED); ax.text(108, 2.2, 'LEP, 104.5 GeV', fontsize=7)
    ax.set_xlabel('electron energy (GeV)'); ax.set_ylabel('energy (GeV)')
    ax.legend(fontsize=7, frameon=False, loc='lower right')
    ax.set_title(r'synchrotron radiation $\propto E^4/\rho$: why linear colliders', fontsize=9)
    f.tight_layout()
    save('LIN-2-phase')

@fig('LZN-1-tangent')
def lzn_tangent():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    x = np.linspace(0, 9, 400)
    ax.plot(x, np.sqrt(x), color=INK, lw=2, label=r'$f(x)=\sqrt{x}$')
    ax.plot(x, 2 + (x - 4) / 4, color=BLUE, lw=1.5, ls='--', label=r'$L(x)=2+(x-4)/4$')
    ax.plot(4, 2, 'o', color=RED)
    ax.annotate('', xy=(8, np.sqrt(8)), xytext=(8, 3), arrowprops=dict(arrowstyle='<->', color=RED))
    ax.text(6.4, 3.15, 'error 0.17', fontsize=7, color=RED)
    ax.set_xlabel('x'); ax.set_ylabel('y'); ax.set_ylim(0, 3.6)
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('tangent line at a = 4', fontsize=9)
    ax = axs[1]
    h = np.logspace(-4, 0.5, 200)
    err = np.abs(np.sqrt(4 + h) - (2 + h / 4))
    ax.loglog(h, err, color=INK, lw=2, label=r'$|\sqrt{4+h}-L(4+h)|$')
    ax.loglog(h, h ** 2 / 64, color=GREEN, lw=1, ls='--', label=r'$h^2/64 = |f^{\prime\prime}(4)|h^2/2$')
    ax.plot(0.001, abs(np.sqrt(4.001) - 2.00025), 'o', color=RED)
    ax.text(0.0013, 4e-9, 'h = 0.001:\nerror 1.6e-8', fontsize=7, color=RED)
    ax.set_xlabel('distance from the point, h'); ax.set_ylabel('error')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('the error shrinks like the square of h', fontsize=9)
    f.tight_layout()
    save('LZN-1-tangent')


@fig('LZN-2-pendulum')
def lzn_pendulum():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.8))
    ax = axs[0]
    th, om = np.meshgrid(np.linspace(-1.2 * np.pi, 2.2 * np.pi, 40), np.linspace(-3, 3, 30))
    ax.streamplot(th, om, om, -np.sin(th), color=GREY, density=1.0, linewidth=0.6, arrowsize=0.7)
    ax.plot([0, 2 * np.pi], [0, 0], 'o', color=GREEN, ms=7)
    ax.plot([np.pi, -np.pi], [0, 0], 'o', color=RED, ms=7)
    ax.text(0.15, 0.3, 'center\n' + r'$\lambda=\pm i\omega$', fontsize=8, color=GREEN, bbox=dict(fc='white', ec='none', alpha=0.8))
    ax.text(np.pi + 0.15, 0.3, 'saddle\n' + r'$\lambda=\pm\omega$', fontsize=8, color=RED, bbox=dict(fc='white', ec='none', alpha=0.8))
    ax.set_xlabel(r'angle $\theta$ (rad)'); ax.set_ylabel(r'$\dot\theta/\omega$')
    ax.set_title('pendulum phase plane and its two equilibria', fontsize=9)
    ax = axs[1]
    T = np.linspace(-50, 450, 300)
    A, B = 3.9083e-3, -5.775e-7
    ax.plot(T, 100 * (1 + A * T + B * T ** 2), color=INK, lw=2, label='Pt100 (IEC 60751)')
    ax.plot(T, 100 * (1 + 0.00385 * T), color=BLUE, lw=1.5, ls='--', label=r'linear, $\alpha$ = 0.00385 /°C')
    ax.plot(400, 100 * (1 + A * 400 + B * 400 ** 2), 'o', color=RED)
    ax.annotate('at 400 °C the linear\nmodel is off by 6.9 Ω (18 °C)', xy=(400, 247), xytext=(220, 110), fontsize=7, color=RED, arrowprops=dict(arrowstyle='->', color=RED, lw=0.8))
    ax.set_xlabel('temperature (°C)'); ax.set_ylabel('resistance (Ω)')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('a linearized thermometer is good only near 0–100 °C', fontsize=9)
    f.tight_layout()
    save('LZN-2-pendulum')


@fig('LHV-1-correlation')
def lhv_correlation():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    th = np.linspace(0, np.pi, 300)
    ax.plot(np.degrees(th), np.cos(th), color=BLUE, lw=3, alpha=0.5, label=r'quantum: $\langle\sigma_a\rangle=\cos\theta$')
    lam = np.random.default_rng(1).uniform(-0.5, 0.5, 4000)
    thd = np.linspace(0, np.pi, 19)
    ev = [np.mean(np.sign(lam + 0.5 * abs(np.cos(t))) * np.sign(np.cos(t) + 1e-12)) for t in thd]
    ax.plot(np.degrees(thd), ev, 'o', color=RED, ms=4, label='Bell 1964 model, 4000 runs')
    ax.set_xlabel(r'angle between state and measurement, $\theta$ (deg)'); ax.set_ylabel('mean outcome')
    ax.legend(fontsize=7, frameon=False, loc='lower left')
    ax.set_title('one qubit: a local model reproduces everything', fontsize=9)
    ax = axs[1]
    ax.plot(np.degrees(th), -np.cos(th), color=BLUE, lw=2, label=r'quantum singlet: $-\cos\theta$')
    ax.plot(np.degrees(th), -1 + 2 * th / np.pi, color=RED, lw=2, ls='--', label=r'local model: $-1+2\theta/\pi$')
    for t in (0, 90, 180):
        ax.plot(t, -np.cos(np.radians(t)), 'o', color=INK, ms=5)
    t0 = np.arcsin(2 / np.pi)
    ax.annotate('largest gap at 39.5° and 140.5°\n(where sin θ = 2/π)', xy=(np.degrees(t0), -np.cos(t0)), xytext=(60, -0.95), fontsize=7,
                arrowprops=dict(arrowstyle='->', lw=0.8))
    ax.set_xlabel(r'angle between the two detectors, $\theta$ (deg)'); ax.set_ylabel('correlation E')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('two qubits: agreement only at 0°, 90°, 180°', fontsize=9)
    f.tight_layout()
    save('LHV-1-correlation')


@fig('LHV-2-werner')
def lhv_werner():
    f, ax = plt.subplots(figsize=(8.0, 3.4))
    bands = [(0, 1 / 3, GREEN, 'separable'),
             (1 / 3, 0.6875, ORANGE, 'entangled,\nyet local model'),
             (0.6875, 0.6961, GREY, '?'),
             (0.6961, 1, RED, 'violates some\nBell inequality')]
    for a, b, col, lab in bands:
        ax.add_patch(Rectangle((a, -0.35), b - a, 0.3, color=col, alpha=0.35, lw=0))
        ax.text((a + b) / 2, -0.2, lab, ha='center', va='center', fontsize=7)
    p = np.linspace(0, 1, 200)
    ax.plot(p, 2 * np.sqrt(2) * p, color=BLUE, lw=2, label=r'CHSH value $S=2\sqrt{2}\,p$')
    ax.axhline(2, color=INK, ls='--', lw=1); ax.text(0.02, 2.06, 'local bound S = 2', fontsize=7)
    ax.axvline(1 / np.sqrt(2), color=BLUE, ls=':', lw=1); ax.text(0.715, 0.6, r'$p=1/\sqrt{2}$', fontsize=7, color=BLUE)
    ax.axvline(0.5, color=GREY, ls=':', lw=1); ax.text(0.505, 0.9, 'Werner 1989:\nlocal up to 1/2', fontsize=7)
    ax.axvspan(0.958, 0.972, color=RED, alpha=0.25)
    ax.text(0.95, 1.1, 'Weihs 1998, read as a\nWerner state: S = 2.73 ± 0.02', fontsize=7, color=RED, ha='right')
    ax.set_xlim(0, 1); ax.set_ylim(-0.4, 3.1)
    ax.set_xlabel('singlet weight p in the Werner state'); ax.set_ylabel('S')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('noisy singlets: entanglement is not the same as nonlocality', fontsize=9)
    f.tight_layout()
    save('LHV-2-werner')


@fig('LCV-1-minkowski')
def lcv_minkowski():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 4.0))
    ax = axs[0]
    b = 0.5; g = 1 / np.sqrt(1 - b ** 2)
    ax.plot([-3, 3], [-3, 3], color=ORANGE, lw=1, ls='--'); ax.plot([-3, 3], [3, -3], color=ORANGE, lw=1, ls='--')
    ax.text(2.1, 2.5, 'light cone', fontsize=7, color=ORANGE)
    ax.arrow(0, 0, 0, 2.8, color=INK, head_width=0.08, lw=1); ax.arrow(0, 0, 2.8, 0, color=INK, head_width=0.08, lw=1)
    ax.text(0.1, 2.85, 'ct', fontsize=8); ax.text(2.85, 0.1, 'x', fontsize=8)
    ax.plot([0, 2.6 * b], [0, 2.6], color=BLUE, lw=1.5); ax.plot([0, 2.6], [0, 2.6 * b], color=BLUE, lw=1.5)
    ax.text(2.6 * b + 0.05, 2.6, "ct'", fontsize=8, color=BLUE); ax.text(2.65, 2.6 * b, "x'", fontsize=8, color=BLUE)
    s = np.linspace(-1.6, 1.6, 200)
    for k in (1, 2):
        for sg in (1, -1):
            ax.plot(k * np.sinh(s), sg * k * np.cosh(s), color=GREEN, lw=1)
            ax.plot(sg * k * np.cosh(s), k * np.sinh(s), color=RED, lw=1)
    ax.text(-2.95, -2.9, r'green: $s^2=c^2t^2-x^2$ = 1, 4 (timelike)', fontsize=7, color=GREEN, bbox=dict(fc='white', ec='none', alpha=0.85))
    ax.text(-2.95, -2.55, r'red: $s^2$ = -1, -4 (spacelike)', fontsize=7, color=RED, bbox=dict(fc='white', ec='none', alpha=0.85))
    # an event and its two coordinate readings
    E = (1.2, 2.0)
    ax.plot(*E, 'o', color=INK)
    ax.text(E[0] + 0.1, E[1] + 0.1, 'event', fontsize=7)
    ax.set_xlim(-3, 3); ax.set_ylim(-3, 3); ax.set_aspect('equal')
    ax.set_xticks([]); ax.set_yticks([])
    ax.set_title(r'a boost (v = c/2) slides points along hyperbolas', fontsize=9)
    ax = axs[1]
    beta = np.linspace(-0.9, 0.9, 300); gam = 1 / np.sqrt(1 - beta ** 2)
    ey, bz = 1.0, 0.4
    eyp = gam * (ey - beta * bz); bzp = gam * (bz - beta * ey)
    ax.plot(beta, eyp, color=BLUE, lw=2, label=r"$E'_y/c$")
    ax.plot(beta, bzp, color=RED, lw=2, label=r"$B'_z$")
    ax.plot(beta, bzp ** 2 - eyp ** 2, color=INK, lw=2, ls='--', label=r"$B'^2-E'^2/c^2$ (invariant)")
    ax.axhline(0, color=GREY, lw=0.6)
    ax.set_xlabel(r'boost speed $\beta=v/c$ along x'); ax.set_ylabel('field (units of the original E/c)')
    ax.legend(fontsize=7, frameon=False, loc='upper center')
    ax.set_title('fields change, the invariant does not', fontsize=9)
    f.tight_layout()
    save('LCV-1-minkowski')


@fig('LCV-2-alvager')
def lcv_alvager():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    v = np.linspace(0, 1, 200)
    ax.plot(v, 1 + v, color=RED, lw=2, ls='--', label='Galileo / emission theory: c + v')
    ax.plot(v, np.ones_like(v), color=BLUE, lw=2, label=r'Lorentz: $(c+v)/(1+v/c)=c$')
    ax.errorbar([0.99975], [1 - 3e-5 * 0.99975], yerr=[13e-5], fmt='o', color=INK, ms=5, capsize=3,
                label=r'CERN 1964, $\pi^0\to\gamma\gamma$')
    ax.set_xlabel('source speed v / c'); ax.set_ylabel('photon speed / c')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('the speed of light does not add to the source speed', fontsize=9)
    ax = axs[1]
    k = np.linspace(-1e-3, 1e-3, 400)
    mu, sig = -3e-5, 13e-5
    ax.plot(k * 1e5, np.exp(-0.5 * ((k - mu) / sig) ** 2), color=INK, lw=2)
    ax.axvline(0, color=BLUE, lw=1.5); ax.text(5, 1.02, 'Lorentz: k = 0', fontsize=7, color=BLUE)
    ax.fill_between(k * 1e5, 0, np.exp(-0.5 * ((k - mu) / sig) ** 2), where=abs(k - mu) <= sig, color=GREY, alpha=0.3)
    ax.text(30, 0.5, 'emission theory: k = 1,\n100 000 on this axis —\n7700 error bars away', fontsize=7, color=RED)
    ax.set_xlabel("k in c' = c + k v   (units of 1e-5)"); ax.set_ylabel('likelihood')
    ax.set_ylim(0, 1.15)
    ax.set_title(r'measured k = $(-3\pm13)\times10^{-5}$', fontsize=9)
    f.tight_layout()
    save('LCV-2-alvager')


@fig('LGR-1-orbits')
def lgr_orbits():
    from mpl_toolkits.mplot3d import Axes3D  # noqa: F401
    f = plt.figure(figsize=(9.6, 3.6))
    u = np.linspace(0, 2 * np.pi, 60)
    titles = ['Q > 0: two-sheet hyperboloid\n(massive particles, timelike)',
              'Q = 0: light cone\n(massless particles)',
              'Q < 0: one-sheet hyperboloid\n(spacelike, tachyons)']
    for k in range(3):
        ax = f.add_subplot(1, 3, k + 1, projection='3d')
        if k == 0:
            s = np.linspace(0, 1.6, 30); S, U = np.meshgrid(s, u)
            for sg, col in ((1, BLUE), (-1, RED)):
                ax.plot_surface(np.sinh(S) * np.cos(U), np.sinh(S) * np.sin(U), sg * np.cosh(S), color=col, alpha=0.45, lw=0)
        elif k == 1:
            r = np.linspace(0, 2.5, 30); Rr, U = np.meshgrid(r, u)
            for sg, col in ((1, BLUE), (-1, RED)):
                ax.plot_surface(Rr * np.cos(U), Rr * np.sin(U), sg * Rr, color=col, alpha=0.45, lw=0)
        else:
            s = np.linspace(-1.6, 1.6, 30); S, U = np.meshgrid(s, u)
            ax.plot_surface(np.cosh(S) * np.cos(U), np.cosh(S) * np.sin(U), np.sinh(S), color=GREEN, alpha=0.45, lw=0)
        ax.set_xlabel('x', fontsize=7); ax.set_ylabel('y', fontsize=7); ax.set_zlabel('t', fontsize=7)
        ax.set_xticks([]); ax.set_yticks([]); ax.set_zticks([])
        ax.set_title(titles[k], fontsize=8)
        ax.view_init(elev=12, azim=35)
    f.tight_layout()
    save('LGR-1-orbits')


@fig('LGR-2-sky')
def lgr_sky():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 4.0))
    ax = axs[0]
    th = np.linspace(0, np.pi, 300)
    for b, col in ((0, GREY), (0.5, BLUE), (0.9, GREEN), (0.99, RED)):
        thp = np.arccos((np.cos(th) + b) / (1 + b * np.cos(th)))
        ax.plot(np.degrees(th), np.degrees(thp), color=col, lw=2, label=f'β = {b}')
    ax.set_xlabel('angle from the direction of motion, at rest (deg)')
    ax.set_ylabel('apparent angle while moving (deg)')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('aberration: the sky crowds forward', fontsize=9)
    ax = axs[1]
    rng = np.random.default_rng(3)
    n = 500
    z = rng.uniform(-1, 1, n); ph = rng.uniform(0, 2 * np.pi, n)
    thz = np.arccos(z)
    keep = thz < np.radians(150)
    r0 = np.tan(thz / 2)
    b = 0.8; k = np.sqrt((1 - b) / (1 + b))
    ax.scatter(r0[keep] * np.cos(ph[keep]), r0[keep] * np.sin(ph[keep]), s=4, color=GREY, label='at rest')
    ax.scatter(k * r0[keep] * np.cos(ph[keep]), k * r0[keep] * np.sin(ph[keep]), s=4, color=BLUE, label='same stars, moving at 0.8c toward the centre')
    tt = np.linspace(0, 2 * np.pi, 200)
    ax.plot(np.cos(tt), np.sin(tt), color=INK, lw=0.8, ls='--'); ax.text(0.72, 0.75, '90°', fontsize=7)
    ax.set_xlim(-3.7, 3.7); ax.set_ylim(-3.7, 3.7); ax.set_aspect('equal')
    ax.set_xticks([]); ax.set_yticks([])
    ax.legend(fontsize=7, frameon=False, loc='lower left')
    ax.set_title(r'stereographic map: the boost shrinks it by $e^{-\eta}$ = 1/3', fontsize=9)
    f.tight_layout()
    save('LGR-2-sky')


@fig('LUM-1-lambert')
def lum_lambert():
    f = plt.figure(figsize=(9.0, 3.8))
    ax = f.add_subplot(1, 2, 1, projection='polar')
    th = np.linspace(-np.pi / 2, np.pi / 2, 300)
    ax.plot(th, np.cos(th), color=BLUE, lw=2, label=r'intensity $I(\theta)=I_0\cos\theta$')
    ax.plot(th, np.ones_like(th), color=RED, lw=2, ls='--', label=r'luminance $L=I/(A\cos\theta)$ = const')
    ax.set_theta_zero_location('N'); ax.set_thetamin(-90); ax.set_thetamax(90)
    ax.set_rticks([0.5, 1]); ax.tick_params(labelsize=7)
    ax.legend(fontsize=7, frameon=False, loc='lower center', bbox_to_anchor=(0.5, -0.32))
    ax.set_title('Lambertian surface: same brightness from every angle', fontsize=9)
    ax = f.add_subplot(1, 2, 2)
    t = np.linspace(0, np.pi / 2, 300)
    ax.plot(np.degrees(t), np.cos(t) * np.sin(t) * 2 * np.pi, color=INK, lw=2,
            label=r'$2\pi\,\cos\theta\,\sin\theta$')
    ax.fill_between(np.degrees(t), 0, np.cos(t) * np.sin(t) * 2 * np.pi, color=BLUE, alpha=0.25)
    ax.text(30, 1.0, r'area = $\pi$' + '\n' + r'so $M = \pi L$', fontsize=9)
    ax.set_xlabel(r'emission angle $\theta$ (deg)'); ax.set_ylabel('weight per radian')
    ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title(r'why the factor is $\pi$, not $2\pi$', fontsize=9)
    f.tight_layout()
    save('LUM-1-lambert')


@fig('LUM-2-scale')
def lum_scale():
    f, ax = plt.subplots(figsize=(8.5, 3.8))
    items = [('dark-adapted eye threshold', 1e-6), ('moonless sky, 22 mag/arcsec²', 1.7e-4),
             ('office paper, 500 lx', 127), ('computer display', 250), ('HDR display peak', 1000),
             ('full Moon disc', 2.5e3), ('clear blue sky', 8e3), ('incandescent filament', 1e7),
             ('Sun at noon', 1.6e9)]
    y = np.arange(len(items))
    ax.barh(y, [np.log10(v) + 7 for _, v in items], left=-7, color=[GREY, GREY, BLUE, BLUE, BLUE, ORANGE, ORANGE, RED, RED])
    ax.set_yticks(y); ax.set_yticklabels([n for n, _ in items], fontsize=8)
    ax.set_xlabel(r'luminance, $\log_{10}$(cd/m²)')
    for yi, (_, v) in zip(y, items):
        ax.text(np.log10(v) + 0.15, yi, f'{v:.2g}', va='center', fontsize=7)
    ax.set_xlim(-7, 11)
    ax.set_title('fifteen orders of magnitude of luminance (approximate values)', fontsize=9)
    f.tight_layout()
    save('LUM-2-scale')


_V_LAM = np.arange(380, 781, 10)
_V_PHOT = np.array([0.000039, 0.00012, 0.000396, 0.00121, 0.004, 0.0116, 0.023, 0.038, 0.06, 0.09098, 0.13902,
                    0.20802, 0.323, 0.503, 0.71, 0.862, 0.954, 0.99495, 0.995, 0.952, 0.87, 0.757, 0.631, 0.503,
                    0.381, 0.265, 0.175, 0.107, 0.061, 0.032, 0.017, 0.00821, 0.004102, 0.002091, 0.001047,
                    0.00052, 0.000249, 0.00012, 0.00006, 0.00003, 0.000015])
_V_SCOT = np.array([0.000589, 0.002209, 0.00929, 0.03484, 0.0966, 0.1998, 0.3281, 0.455, 0.567, 0.676, 0.793,
                    0.904, 0.982, 0.997, 0.935, 0.811, 0.650, 0.481, 0.3288, 0.2076, 0.1212, 0.0655, 0.03315,
                    0.01593, 0.00737, 0.003335, 0.001497, 0.000677, 0.0003129, 0.000148, 0.0000715, 0.00003533,
                    0.0000178, 0, 0, 0, 0, 0, 0, 0, 0])


@fig('LFX-1-vlambda')
def lfx_vlambda():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    l = np.linspace(380, 780, 801)
    ax.plot(l, 683 * np.interp(l, _V_LAM, _V_PHOT), color=INK, lw=2, label=r'photopic: 683 V(λ)')
    ax.plot(l, 1700 * np.interp(l, _V_LAM, _V_SCOT), color=GREEN, lw=2, ls='--', label=r"scotopic: 1700 V'(λ)")
    ax.axvline(555, color=GREY, ls=':', lw=1); ax.text(560, 1500, '555 nm\n(540 THz)', fontsize=7)
    ax.plot(532, 683 * np.interp(532, _V_LAM, _V_PHOT), 'o', color=GREEN)
    ax.annotate('532 nm laser: ≈ 600 lm/W', xy=(532, 601), xytext=(600, 1000), fontsize=7, color=GREEN, arrowprops=dict(arrowstyle='->', color=GREEN, lw=0.8))
    ax.set_xlabel('wavelength (nm)'); ax.set_ylabel('lumens per watt')
    ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title('how many lumens one watt is worth', fontsize=9)
    ax = axs[1]
    lm = np.linspace(380, 780, 2001) * 1e-9
    Vi = np.interp(lm * 1e9, _V_LAM, _V_PHOT)
    T = np.linspace(1500, 15000, 200)
    h, c, k, s = 6.626e-34, 2.998e8, 1.381e-23, 5.670e-8
    K = []
    for Ti in T:
        B = 2 * np.pi * h * c ** 2 / lm ** 5 / (np.exp(h * c / (lm * k * Ti)) - 1)
        K.append(683 * np.trapezoid(Vi * B, lm) / (s * Ti ** 4))
    ax.plot(T, K, color=RED, lw=2)
    for Ti, lab in ((2800, 'incandescent\n2800 K: 15'), (5772, 'Sun 5772 K: 92')):
        Ki = np.interp(Ti, T, K); ax.plot(Ti, Ki, 'o', color=INK)
        ax.text(Ti + 300, Ki - 12, lab + ' lm/W', fontsize=7)
    ax.set_xlabel('black-body temperature (K)'); ax.set_ylabel('luminous efficacy (lm/W)')
    ax.set_title('a hot body is at best 96 lm/W (near 6600 K)', fontsize=9)
    f.tight_layout()
    save('LFX-1-vlambda')


@fig('LFX-2-sphere')
def lfx_sphere():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    ax.add_patch(Circle((0, 0), 1, fill=False, lw=2, color=INK))
    ax.add_patch(Circle((0, 0), 0.08, color=ORANGE))
    ax.add_patch(Rectangle((0.15, -0.35), 0.06, 0.7, color=GREY))
    ax.text(0.23, 0.38, 'baffle', fontsize=7)
    ax.add_patch(Rectangle((0.97, -0.08), 0.12, 0.16, color=BLUE))
    ax.text(1.12, 0.12, 'detector', fontsize=7, color=BLUE)
    rng = np.random.default_rng(2)
    p = np.array([0.0, 0.0])
    for i in range(7):
        a = rng.uniform(0, 2 * np.pi) if i == 0 else rng.uniform(0, 2 * np.pi)
        q = np.array([np.cos(a), np.sin(a)])
        ax.annotate('', xy=q, xytext=p, arrowprops=dict(arrowstyle='->', color=RED, lw=0.8, alpha=1 - i * 0.12))
        p = q
    ax.text(-0.95, -1.25, 'white diffuse coating, reflectance ρ', fontsize=7)
    ax.set_xlim(-1.3, 1.5); ax.set_ylim(-1.35, 1.2); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('integrating sphere: many diffuse bounces', fontsize=9)
    ax = axs[1]
    rho = np.linspace(0.5, 0.99, 200)
    ax.semilogy(rho, rho / (1 - rho), color=BLUE, lw=2, label=r'sphere multiplier $\rho/(1-\rho)$')
    for r in (0.9, 0.95, 0.98):
        ax.plot(r, r / (1 - r), 'o', color=INK); ax.text(r - 0.08, r / (1 - r) * 1.3, f'ρ = {r}: {r/(1-r):.0f}', fontsize=7)
    ax.set_xlabel('wall reflectance ρ'); ax.set_ylabel('gain over a single bounce')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title(r'$\rho + \rho^2 + \rho^3 + \dots = \rho/(1-\rho)$', fontsize=9)
    f.tight_layout()
    save('LFX-2-sphere')


@fig('LIT-1-inverse')
def lit_inverse():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    ax.plot(0, 0, 'o', color=ORANGE, ms=10)
    for r, col in ((1, BLUE), (2, GREEN), (3, RED)):
        ax.plot([r, r], [-0.25 * r, 0.25 * r], color=col, lw=3)
        ax.text(r - 0.1, 0.25 * r + 0.12, f'r = {r}\narea × {r*r}\nE ÷ {r*r}', fontsize=7, color=col)
    ax.plot([0, 3.3], [0, 0.825], color=GREY, lw=0.8); ax.plot([0, 3.3], [0, -0.825], color=GREY, lw=0.8)
    ax.text(0.15, -0.5, 'same solid angle,\nsame flux', fontsize=7)
    ax.set_xlim(-0.3, 3.8); ax.set_ylim(-1.1, 1.4); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title(r'inverse-square law: $E = I/r^2$', fontsize=9)
    ax = axs[1]
    th = np.linspace(0, 90, 200)
    ax.plot(th, np.cos(np.radians(th)), color=BLUE, lw=2, label=r'$E(\theta)/E(0)=\cos\theta$')
    ax.plot(th, np.cos(np.radians(th)) ** 3, color=RED, lw=2, ls='--',
            label=r'on a flat floor: $\cos^3\theta$ (also $r$ grows)')
    ax.set_xlabel(r'angle of incidence $\theta$ (deg)'); ax.set_ylabel('relative illuminance')
    ax.legend(fontsize=7, frameon=False, loc='lower left')
    ax.set_title('cosine law of illuminance', fontsize=9)
    f.tight_layout()
    save('LIT-1-inverse')


@fig('LIT-2-fivetimes')
def lit_fivetimes():
    f, ax = plt.subplots(figsize=(7.0, 3.4))
    x = np.linspace(0.2, 12, 400)  # r / D
    a = 0.5  # radius in units of D
    err = 1 - x ** 2 / (x ** 2 + a ** 2)
    ax.loglog(x, 100 * (1 / (1 - err) - 1), color=INK, lw=2, label='error of the point-source law (%)')
    ax.axvline(5, color=BLUE, ls='--', lw=1); ax.axhline(1, color=GREY, ls=':', lw=1)
    ax.text(5.3, 3, 'five-times rule:\nr = 5 D gives 1 %', fontsize=7, color=BLUE)
    ax.set_xlabel('distance / source diameter'); ax.set_ylabel('overestimate (%)')
    ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title(r'uniform disc: $E=\pi L\,a^2/(r^2+a^2)$ versus $I/r^2=\pi L\,a^2/r^2$', fontsize=9)
    f.tight_layout()
    save('LIT-2-fivetimes')


@fig('MAC-1-fluct')
def mac_fluct():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    N = np.logspace(0, 25, 300)
    ax.loglog(N, 1 / np.sqrt(N), color=INK, lw=2, label=r'relative fluctuation $1/\sqrt{N}$')
    pts = [(1, 'one molecule'), (1e4, 'protein (10⁴ atoms)'), (3.3e10, '1 µm³ of water'), (3.3e19, '1 mm³'), (6.02e23, '1 mole')]
    for n, lab in pts:
        ax.plot(n, 1 / np.sqrt(n), 'o', color=RED)
        ax.text(n * 1.8, 1 / np.sqrt(n) * 1.4, lab, fontsize=7)
    ax.set_xlabel('number of particles N'); ax.set_ylabel(r'$\Delta E / E$')
    ax.legend(fontsize=7, frameon=False, loc='lower left')
    ax.set_title('why averages become sharp: the law of large numbers', fontsize=9)
    ax = axs[1]
    rng = np.random.default_rng(5)
    for n, col in ((10, RED), (1000, GREEN), (100000, BLUE)):
        means = rng.exponential(1.0, size=(400, n)).mean(axis=1)
        ax.hist(means, bins=80, range=(0.3, 1.8), density=True, color=col, alpha=0.5, label=f'N = {n}')
    ax.set_xlabel('energy per particle / kT'); ax.set_ylabel('probability density')
    ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title('400 samples of the average energy', fontsize=9)
    f.tight_layout()
    save('MAC-1-fluct')


@fig('MAC-2-debroglie')
def mac_debroglie():
    f, ax = plt.subplots(figsize=(8.0, 3.8))
    u = 1.66054e-27; h = 6.626e-34; k = 1.381e-23
    m = np.logspace(-30, 0, 300)
    lam = h / np.sqrt(3 * m * k * 300)
    ax.loglog(m, lam, color=BLUE, lw=2, label='thermal de Broglie wavelength at 300 K')
    objs = [(9.109e-31, 'electron'), (1.675e-27, 'neutron'), (720 * u, r'C$_{60}$ (1999)'),
            (25000 * u, '25 000 u molecule (2019)'), (1e-15, 'bacterium'), (0.145, 'baseball')]
    for mi, lab in objs:
        li = h / np.sqrt(3 * mi * k * 300)
        ax.plot(mi, li, 'o', color=RED if mi < 1e-20 else INK)
        ax.text(mi * 2, li * 2, lab, fontsize=7)
    ax.axhspan(1e-10, 1e-9, color=GREEN, alpha=0.15); ax.text(1e-21, 2.2e-10, 'size of an atom', fontsize=7, color=GREEN)
    ax.set_xlabel('mass (kg)'); ax.set_ylabel('wavelength (m)')
    ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title('red: matter-wave interference observed', fontsize=9)
    f.tight_layout()
    save('MAC-2-debroglie')


@fig('MFX-1-generator')
def mfx_generator():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    th = np.linspace(0, 2 * np.pi, 200)
    ax.add_patch(Circle((0, 0), 1, fill=False, ls=':', color=GREY))
    for x in np.linspace(-1.5, 1.5, 7):
        ax.annotate('', xy=(x, 1.6), xytext=(x, -1.6), arrowprops=dict(arrowstyle='->', color=BLUE, lw=0.8))
    ang = np.radians(35)
    ax.plot([-np.cos(ang), np.cos(ang)], [-np.sin(ang), np.sin(ang)], color=RED, lw=4)
    ax.annotate('', xy=(-0.6 * np.sin(ang), 0.6 * np.cos(ang)), xytext=(0, 0), arrowprops=dict(arrowstyle='->', color=INK, lw=1.5))
    ax.text(-0.75, 0.55, r'normal $\hat n$', fontsize=8)
    ax.text(1.0, 1.35, r'$\mathbf{B}$', fontsize=10, color=BLUE)
    ax.text(0.15, -0.35, r'$\theta=\omega t$', fontsize=8)
    ax.text(-1.6, -1.95, 'coil seen edge-on, turning about an axis out of the page', fontsize=7)
    ax.set_xlim(-1.8, 1.8); ax.set_ylim(-2.1, 1.8); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title(r'flux $\Phi = BA\cos\omega t$', fontsize=9)
    ax = axs[1]
    t = np.linspace(0, 0.04, 400); w = 2 * np.pi * 50
    N, B, A = 100, 0.5, 0.01
    ax.plot(t * 1000, N * B * A * np.cos(w * t) * 1000, color=BLUE, lw=2, label=r'flux linkage $N\Phi$ (mWb)')
    ax.plot(t * 1000, N * B * A * w * np.sin(w * t), color=RED, lw=2, label=r'emf $-N\,d\Phi/dt$ (V)')
    ax.axhline(0, color=GREY, lw=0.6)
    ax.set_xlabel('time (ms)'); ax.legend(fontsize=7, frameon=False, loc='lower left')
    ax.set_title('100 turns, 0.5 T, 100 cm², 50 Hz: peak 157 V', fontsize=9)
    f.tight_layout()
    save('MFX-1-generator')


@fig('MFX-2-rod')
def mfx_rod():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.4))
    ax = axs[0]
    ax.plot([0, 3.2], [0, 0], color=INK, lw=2); ax.plot([0, 3.2], [1, 1], color=INK, lw=2)
    ax.plot([0, 0], [0, 1], color=INK, lw=2); ax.text(-0.35, 0.45, 'R', fontsize=9)
    ax.plot([2.0, 2.0], [-0.1, 1.1], color=RED, lw=4)
    ax.annotate('', xy=(2.7, 0.5), xytext=(2.05, 0.5), arrowprops=dict(arrowstyle='->', color=RED, lw=1.5))
    ax.text(2.25, 0.6, 'v', fontsize=9, color=RED)
    ax.add_patch(Rectangle((0, 0), 2.0, 1, color=BLUE, alpha=0.15))
    for x in np.arange(0.25, 3.2, 0.5):
        for y in (0.25, 0.75):
            ax.plot(x, y, 'x', color=BLUE, ms=5)
    ax.text(0.6, 1.2, r'B into the page; shaded area $= L\,x$', fontsize=7)
    ax.annotate('', xy=(2.0, -0.35), xytext=(0, -0.35), arrowprops=dict(arrowstyle='<->', lw=0.8))
    ax.text(0.9, -0.55, 'x(t)', fontsize=8)
    ax.text(2.1, 0.05, 'L', fontsize=8)
    ax.set_xlim(-0.6, 3.4); ax.set_ylim(-0.8, 1.5); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title(r'sliding rod: $\mathcal{E} = d(BLx)/dt = BLv$', fontsize=9)
    ax = axs[1]
    v = np.linspace(0, 10, 100)
    for B, col in ((0.1, BLUE), (0.5, GREEN), (1.0, RED)):
        ax.plot(v, B * 0.2 * v, color=col, lw=2, label=f'B = {B} T')
    ax.set_xlabel('rod speed v (m/s)'); ax.set_ylabel('emf (V), rod length 20 cm')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('motional emf grows linearly with speed', fontsize=9)
    f.tight_layout()
    save('MFX-2-rod')


@fig('MFQ-1-ring')
def mfq_ring():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.8))
    ax = axs[0]
    phi = np.linspace(0, 2 * np.pi, 400)
    for n, r, col in ((0, 0.6, GREY), (1, 1.0, BLUE), (2, 1.4, RED)):
        ax.plot(r * np.cos(phi), r * np.sin(phi), color=col, lw=1)
        for k in range(16):
            a = 2 * np.pi * k / 16
            th = n * a
            ax.arrow(r * np.cos(a), r * np.sin(a), 0.13 * np.cos(th), 0.13 * np.sin(th),
                     head_width=0.04, color=col, lw=0.8)
        ax.text(r * 0.72, -r * 0.72 - 0.12, f'n = {n}', fontsize=7, color=col)
    ax.set_xlim(-1.75, 1.75); ax.set_ylim(-1.75, 1.75); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title(r'phase arrows of $\Psi$ around the ring wind n times', fontsize=9)
    ax = axs[1]
    x = np.linspace(-0.2, 4.2, 800)
    ax.plot(x, np.round(x), color=BLUE, lw=2, label='trapped flux (superconductor, h/2e)')
    ax.plot(x, x, color=GREY, ls=':', lw=1, label='applied flux (normal metal)')
    ax.plot(x, np.round(x / 2) * 2, color=RED, lw=1.2, ls='--', label='London 1948 prediction (h/e)')
    ax.set_xlabel(r'field applied while cooling, in units of $h/2e$ through the hole')
    ax.set_ylabel(r'trapped flux / $\Phi_0$')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('1961: the steps are h/2e, not h/e', fontsize=9)
    f.tight_layout()
    save('MFQ-1-ring')


@fig('MFQ-2-vortex')
def mfq_vortex():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.8))
    ax = axs[0]
    a = 1.0
    pts = [(i * a + (j % 2) * a / 2, j * a * np.sqrt(3) / 2) for i in range(-1, 7) for j in range(-1, 7)]
    xs = np.linspace(-0.5, 6, 300); ys = np.linspace(-0.5, 5.2, 300)
    X, Y = np.meshgrid(xs, ys)
    Bmap = np.zeros_like(X)
    for px, py in pts:
        Bmap += np.exp(-((X - px) ** 2 + (Y - py) ** 2) / (2 * 0.22 ** 2))
    ax.imshow(Bmap, extent=(xs[0], xs[-1], ys[0], ys[-1]), origin='lower', cmap='Blues')
    ax.set_xlim(0, 5.5); ax.set_ylim(0, 4.7); ax.set_xticks([]); ax.set_yticks([])
    ax.set_title(r'Abrikosov lattice: one $\Phi_0$ per vortex', fontsize=9)
    ax = axs[1]
    B = np.logspace(-4, 1, 200)
    Phi0 = 2.067833848e-15
    spacing = np.sqrt(2 * Phi0 / (np.sqrt(3) * B))
    ax.loglog(B, spacing * 1e9, color=INK, lw=2)
    for Bi in (1e-3, 0.1, 1, 10):
        ax.plot(Bi, np.sqrt(2 * Phi0 / (np.sqrt(3) * Bi)) * 1e9, 'o', color=RED)
        ax.text(Bi * 1.3, np.sqrt(2 * Phi0 / (np.sqrt(3) * Bi)) * 1e9 * 1.15,
                f'{Bi:g} T: {np.sqrt(2*Phi0/(np.sqrt(3)*Bi))*1e9:.0f} nm', fontsize=7)
    ax.set_xlabel('magnetic field B (T)'); ax.set_ylabel('vortex spacing (nm)')
    ax.set_title(r'triangular lattice: $a=\sqrt{2\Phi_0/(\sqrt{3}B)}$', fontsize=9)
    f.tight_layout()
    save('MFQ-2-vortex')


@fig('MRS-1-rabi')
def mrs_rabi():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    t = np.linspace(0, 4 * np.pi, 400)  # in units of 1/Omega
    for d, col in ((0, BLUE), (1, GREEN), (2, RED)):
        W = np.sqrt(1 + d ** 2)
        ax.plot(t / np.pi, 1 / W ** 2 * np.sin(W * t / 2) ** 2, color=col, lw=2, label=f'detuning Δ = {d} Ω')
    ax.axvline(1, color=GREY, ls=':', lw=1); ax.text(1.05, 0.9, 'π pulse', fontsize=7)
    ax.set_xlabel(r'pulse length $\Omega t/\pi$'); ax.set_ylabel('probability of a spin flip')
    ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title('Rabi oscillations', fontsize=9)
    ax = axs[1]
    d = np.linspace(-6, 6, 400)
    ax.plot(d, 1 / (1 + d ** 2), color=INK, lw=2, label=r'maximum flip probability $\Omega^2/(\Omega^2+\Delta^2)$')
    ax.plot(d, np.sin(np.pi / 2 * np.sqrt(1 + d ** 2)) ** 2 / (1 + d ** 2), color=BLUE, lw=1.5, ls='--',
            label='after a π pulse')
    ax.set_xlabel(r'detuning $(\omega-\omega_0)/\Omega$'); ax.set_ylabel('probability')
    ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title('the resonance line: width set by Ω', fontsize=9)
    f.tight_layout()
    save('MRS-1-rabi')


@fig('MRS-2-larmor')
def mrs_larmor():
    f, ax = plt.subplots(figsize=(7.5, 3.6))
    B = np.logspace(-5, 1.5, 200)
    for g, lab, col in ((28024.95, 'electron (EPR)', RED), (42.577, r'$^1$H proton (NMR, MRI)', BLUE),
                        (10.708, r'$^{13}$C', GREEN), (4.316, r'$^{15}$N (|γ|)', ORANGE)):
        ax.loglog(B, g * B * 1e6, color=col, lw=2, label=lab)
    ax.plot(1.5, 42.577 * 1.5e6, 'o', color=INK); ax.text(1.8, 42.577 * 1.5e6 * 0.5, 'MRI 1.5 T: 64 MHz', fontsize=7)
    ax.plot(0.35, 28024.95 * 0.35e6, 'o', color=INK); ax.text(0.03, 28024.95 * 0.35e6 * 1.6, 'X-band EPR 0.35 T: 9.8 GHz', fontsize=7)
    ax.plot(5e-5, 42.577 * 5e-5 * 1e6, 'o', color=INK); ax.text(6e-5, 42.577 * 5e-5 * 1e6 * 0.35, "Earth's field: 2.1 kHz", fontsize=7)
    ax.set_xlabel('magnetic field B (T)'); ax.set_ylabel('resonance frequency (Hz)')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title(r'Larmor frequency $f = (\gamma/2\pi)\,B$', fontsize=9)
    f.tight_layout()
    save('MRS-2-larmor')


@fig('MSC-1-zener')
def msc_zener():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    p = np.logspace(19, 21.3, 200)
    for x, col in ((0.025, GREEN), (0.05, BLUE), (0.10, RED)):
        Tc = 110 * (x / 0.05) * (p / 3.5e20) ** (1 / 3)
        ax.semilogx(p, Tc, color=col, lw=2, label=f'x = {x:.3f}')
    ax.plot(3.5e20, 110, 'o', color=INK); ax.text(4.2e20, 95, '(Ga,Mn)As, x = 5 %:\n110 K', fontsize=7)
    ax.axhline(300, color=GREY, ls=':', lw=1); ax.text(1.2e19, 305, 'room temperature', fontsize=7)
    ax.set_xlabel(r'hole concentration p (cm$^{-3}$)'); ax.set_ylabel('Curie temperature (K)')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title(r'Zener mean-field scaling: $T_C \propto x\,p^{1/3}$', fontsize=9)
    ax = axs[1]
    yrs = [1996, 1998, 2002, 2004, 2008, 2011]
    tcs = [60, 110, 150, 173, 185, 200]
    ax.plot(yrs, tcs, 'o-', color=BLUE, lw=2)
    ax.axhline(300, color=GREY, ls=':', lw=1); ax.text(1996.2, 285, 'room temperature', fontsize=7)
    ax.set_xticks([1996, 2000, 2004, 2008, 2012])
    ax.set_ylim(0, 320); ax.set_xlabel('year'); ax.set_ylabel('record Curie temperature (K)')
    ax.set_title('(Ga,Mn)As record Curie temperature (approximate)', fontsize=9)
    f.tight_layout()
    save('MSC-1-zener')


@fig('MSC-2-spin')
def msc_spin():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    E = np.linspace(0, 1, 200)
    Ef = E[E <= 0.25]
    ax.fill_betweenx(Ef, 0, -np.sqrt(Ef), color=BLUE, alpha=0.4)
    ax.text(-0.45, 0.1, 'filled', fontsize=7, color=BLUE)
    ax.plot(-np.sqrt(E), E, color=BLUE, lw=2); ax.plot(np.sqrt(E), E + 0.35, color=RED, lw=2)
    ax.axhline(0.25, color=INK, ls='--', lw=1); ax.text(0.55, 0.27, 'Fermi level', fontsize=7)
    ax.text(-0.95, 1.1, 'spin ↑ band', fontsize=8, color=BLUE); ax.text(0.45, 1.25, 'spin ↓ band', fontsize=8, color=RED)
    ax.annotate('', xy=(0.05, 0.35), xytext=(0.05, 0.0), arrowprops=dict(arrowstyle='<->', lw=0.8))
    ax.text(0.08, 0.13, 'exchange\nsplitting', fontsize=7)
    ax.axvline(0, color=GREY, lw=0.6)
    ax.set_xlabel('density of states'); ax.set_ylabel('energy (arb.)'); ax.set_xticks([]); ax.set_yticks([])
    ax.set_title('only spin-↑ carriers below the Fermi level: P = 100 %', fontsize=9)
    ax = axs[1]
    P = np.linspace(0.05, 0.95, 200)
    ax.plot(P * 100, 2 * P ** 2 / (1 - P ** 2) * 100, color=INK, lw=2, label=r'Jullière: $2P^2/(1-P^2)$')
    ax.plot(50, 2 * 0.25 / 0.75 * 100, 'o', color=BLUE); ax.text(52, 50, 'iron-like, P = 50 %: 67 %', fontsize=7)
    ax.plot(90, 2 * 0.81 / 0.19 * 100, 'o', color=RED); ax.text(55, 900, 'P = 90 %: 850 %', fontsize=7)
    ax.set_yscale('log'); ax.set_xlabel('spin polarization of both electrodes P (%)')
    ax.set_ylabel('tunnel magnetoresistance (%)')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('why near-total polarization matters', fontsize=9)
    f.tight_layout()
    save('MSC-2-spin')


@fig('MST-1-orders')
def mst_orders():
    f, axs = plt.subplots(1, 5, figsize=(10.0, 1.6))
    titles = ['ferromagnet', 'antiferromagnet', 'ferrimagnet', 'helimagnet', 'spin-density wave']
    for k, ax in enumerate(axs):
        for i in range(8):
            x = i * 0.5
            if k == 0:
                dx, dy, L = 0, 1, 1
            elif k == 1:
                dx, dy, L = 0, (-1) ** i, 1
            elif k == 2:
                dx, dy, L = 0, (-1) ** i, 1 if i % 2 == 0 else 0.5
            elif k == 3:
                a = i * np.pi / 4; dx, dy, L = np.sin(a), np.cos(a), 1
            else:
                dx, dy, L = 0, (-1) ** i, abs(np.cos(i * np.pi / 4 * 0.9)) + 0.15
            col = BLUE if dy >= 0 else RED
            vx, vy = 0.42 * dx * L, 0.42 * dy * L
            ax.arrow(x - vx / 2, 1.5 - vy / 2, vx, vy, head_width=0.07, color=col, length_includes_head=True)
        ax.set_xlim(-0.35, 3.85); ax.set_ylim(1.2, 1.8); ax.set_aspect('equal'); ax.axis('off')
        ax.set_title(titles[k], fontsize=8)
    f.tight_layout()
    save('MST-1-orders')


@fig('MST-2-mno')
def mst_mno():
    f, ax = plt.subplots(figsize=(8.0, 3.4))
    a, lam = 4.445, 1.057
    tt = np.linspace(5, 45, 2000)

    def peak(h2, amp):
        d = a / np.sqrt(h2)
        th = 2 * np.degrees(np.arcsin(lam / (2 * d)))
        return amp * np.exp(-((tt - th) / 0.35) ** 2), th
    nuc = [(3, 0.7), (4, 1.0), (8, 0.8), (11, 0.4), (12, 0.35)]
    mag = [(0.75, 1.0), (2.75, 0.55), (4.75, 0.3), (6.75, 0.2)]
    above = sum(peak(h, A)[0] for h, A in nuc)
    below = above + sum(peak(h, A)[0] for h, A in mag)
    ax.plot(tt, above + 1.4, color=GREY, lw=1.5, label='300 K (paramagnetic)')
    ax.plot(tt, below, color=BLUE, lw=1.5, label='80 K (below the Néel temperature, 118 K)')
    th0 = peak(0.75, 1)[1]
    ax.annotate('magnetic (½ ½ ½)', xy=(th0, 1.0), xytext=(th0 + 3, 1.15), fontsize=7,
                arrowprops=dict(arrowstyle='->', lw=0.8))
    ax.set_xlabel(r'scattering angle 2$\theta$ (deg), λ = 1.057 Å'); ax.set_yticks([])
    ax.set_ylabel('neutron counts (illustrative)')
    ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title('MnO: new peaks at half-integer indices — the magnetic cell is twice the chemical one', fontsize=9)
    f.tight_layout()
    save('MST-2-mno')


@fig('MAG-1-scale')
def mag_scale():
    f, ax = plt.subplots(figsize=(9.0, 3.4))
    objs = [(-26.74, 'Sun'), (-12.7, 'full Moon'), (-4.6, 'Venus'), (-1.46, 'Sirius'), (0.03, 'Vega'),
            (2.0, 'Polaris'), (6.0, 'naked-eye limit'), (10, '7×50 binoculars'), (14, 'Pluto'),
            (27, '8 m telescopes'), (32, 'Hubble'), (34, 'JWST (near-IR)')]
    ax.axhline(0, color=GREY, lw=1)
    for k, (m, lab) in enumerate(objs):
        ax.plot(m, 0, 'o', color=ORANGE if m < -5 else BLUE, ms=6)
        y = 0.35 if k % 2 == 0 else -0.35
        ax.annotate(lab, xy=(m, 0), xytext=(m, y), fontsize=7, ha='center', va='center',
                    arrowprops=dict(arrowstyle='-', lw=0.5, color=GREY))
    ax.set_xlim(-30, 37); ax.set_ylim(-0.6, 0.6); ax.set_yticks([])
    ax2 = ax.secondary_xaxis('top', functions=(lambda m: -0.4 * m, lambda l: -2.5 * l))
    ax2.set_xlabel(r'$\log_{10}$ (flux relative to magnitude 0)', fontsize=8)
    ax.set_xlabel('apparent visual magnitude (brighter ←   → fainter)')
    ax.set_title('24 orders of magnitude in flux on one line', fontsize=9)
    f.tight_layout()
    save('MAG-1-scale')


@fig('MAG-2-modulus')
def mag_modulus():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    d = np.logspace(0, 4, 200)
    ax.semilogx(d, 5 * (np.log10(d) - 1), color=INK, lw=2, label='m − M = 5 log₁₀(d / 10 pc)')
    ax.semilogx(d, 5 * (np.log10(d) - 1) + 0.7e-3 * d, color=RED, lw=1.5, ls='--', label='with extinction 0.7 mag/kpc')
    for name, dd, mod in (('α Cen', 1.34, None), ('Betelgeuse', 168, None)):
        ax.plot(dd, 5 * (np.log10(dd) - 1), 'o', color=BLUE); ax.text(dd * 1.2, 5 * (np.log10(dd) - 1) - 1.2, name, fontsize=7)
    ax.axhline(0, color=GREY, lw=0.6); ax.axvline(10, color=GREY, lw=0.6, ls=':')
    ax.set_xlabel('distance d (pc)'); ax.set_ylabel('distance modulus m − M')
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('the distance modulus', fontsize=9)
    ax = axs[1]
    names = ['α Cen A', 'Betelgeuse']
    app = [0.01, 0.5]; ab = [4.38, -5.85]
    x = np.arange(2)
    ax.bar(x - 0.18, app, 0.35, color=BLUE, label='apparent m')
    ax.bar(x + 0.18, ab, 0.35, color=RED, label='absolute M')
    ax.set_xticks(x); ax.set_xticklabels(names); ax.invert_yaxis(); ax.axhline(0, color=GREY, lw=0.6)
    ax.set_ylabel('magnitude (up = brighter)')
    for xi, a_, b_ in zip(x, app, ab):
        ax.text(xi - 0.18, a_ - 0.3 if a_ < 0.3 else a_ + 0.6, f'{a_:+.2f}', ha='center', fontsize=7)
        ax.text(xi + 0.18, b_ + (0.6 if b_ > 0 else -0.3), f'{b_:+.2f}', ha='center', fontsize=7)
    ax.legend(fontsize=7, frameon=False, loc='upper left')
    ax.set_title('same brightness in the sky, 12 000× different luminosity', fontsize=9)
    f.tight_layout()
    save('MAG-2-modulus')


@fig('MGR-1-transport')
def mgr_transport():
    from mpl_toolkits.mplot3d import Axes3D  # noqa: F401
    f = plt.figure(figsize=(9.0, 4.0))
    ax = f.add_subplot(1, 2, 1, projection='3d')
    u, v = np.meshgrid(np.linspace(0, 2 * np.pi, 40), np.linspace(0, np.pi, 20))
    ax.plot_surface(np.cos(u) * np.sin(v), np.sin(u) * np.sin(v), np.cos(v), color=GREY, alpha=0.15, lw=0)
    # triangle: north pole -> equator at phi=0 -> equator at phi=pi/2 -> north pole
    t = np.linspace(0, np.pi / 2, 50)
    ax.plot(np.sin(t), 0 * t, np.cos(t), color=INK, lw=2)
    ax.plot(np.cos(t), np.sin(t), 0 * t, color=INK, lw=2)
    ax.plot(0 * t, np.sin(t[::-1]), np.cos(t[::-1]), color=INK, lw=2)
    def arrow(p, d, col):
        ax.quiver(*p, *d, length=0.55, color=col, lw=3, normalize=True, arrow_length_ratio=0.3)
    arrow((0, 0, 1), (1, 0, 0), BLUE)
    arrow((1, 0, 0), (0, 0, -1), BLUE)
    arrow((0, 1, 0), (0, 0, -1), BLUE)
    arrow((0, 0, 1), (0, 1, 0), RED)
    ax.text(-0.1, 0.6, 1.1, 'returns rotated', fontsize=7, color=RED)
    ax.text(0.1, 0.1, 1.25, 'start / end', fontsize=7)
    ax.set_box_aspect((1, 1, 1)); ax.axis('off'); ax.view_init(28, 45)
    ax.set_xlim(-0.8, 1.2); ax.set_ylim(-0.8, 1.2); ax.set_zlim(-0.6, 1.4)
    ax.set_title('parallel transport around a 90°-90°-90° triangle\nrotates the vector by 90° = area / a²', fontsize=8)
    ax = f.add_subplot(1, 2, 2)
    s = np.linspace(0, 1, 200)
    for x0 in (-0.6, -0.2, 0.2, 0.6):
        ax.plot(s, x0 * np.cos(1.2 * s), color=BLUE, lw=1.5)
        ax.plot(s, x0 * np.cosh(1.2 * s), color=RED, lw=1.5, ls='--')
    ax.text(0.65, 0.05, 'positive curvature:\ngeodesics converge', fontsize=7, color=BLUE)
    ax.text(0.02, 1.0, 'negative curvature: diverge', fontsize=7, color=RED)
    ax.set_xlabel('proper time'); ax.set_ylabel('separation')
    ax.set_title(r'geodesic deviation: $\ddot\xi = -R\,\xi$ (tides)', fontsize=9)
    f.tight_layout()
    save('MGR-1-transport')


@fig('MGR-2-tests')
def mgr_tests():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    ax.errorbar([0], [43.11], yerr=[0.45], fmt='o', color=INK, capsize=4, label='observed anomaly (Clemence 1947)')
    ax.axhline(42.98, color=BLUE, lw=2, label='general relativity: 42.98″')
    ax.axhline(0, color=RED, lw=2, ls='--', label='Newton: 0″')
    ax.set_xlim(-1, 1); ax.set_xticks([]); ax.set_ylabel('arcsec per century')
    ax.legend(fontsize=7, frameon=False, loc='center right')
    ax.set_title("Mercury's extra perihelion advance", fontsize=9)
    ax = axs[1]
    ax.errorbar([0], [1 + 2.1e-5], yerr=[2.3e-5], fmt='o', color=INK, capsize=4, label='Cassini 2003')
    ax.axhline(1, color=BLUE, lw=2, label='general relativity: γ = 1')
    ax.set_xlim(-1, 1); ax.set_xticks([]); ax.set_ylabel('γ (space curvature per unit mass)')
    ax.ticklabel_format(axis='y', useOffset=False)
    ax.text(-0.9, 1 + 6e-5, 'Newtonian (no space curvature): γ = 0,\n43 000 error bars below', fontsize=7, color=RED)
    ax.set_ylim(1 - 6e-5, 1 + 9e-5)
    ax.legend(fontsize=7, frameon=False, loc='lower right')
    ax.set_title('Shapiro delay of Cassini radio signals', fontsize=9)
    f.tight_layout()
    save('MGR-2-tests')


@fig('MBS-1-occupancy')
def mbs_occupancy():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    x = np.linspace(-3, 5, 400)
    ax.plot(x, np.exp(-x), color=INK, lw=2, label=r'Maxwell–Boltzmann $e^{-x}$')
    xb = x[x > 0.05]
    ax.plot(xb, 1 / (np.exp(xb) - 1), color=BLUE, lw=2, label=r'Bose–Einstein $1/(e^{x}-1)$')
    ax.plot(x, 1 / (np.exp(x) + 1), color=RED, lw=2, label=r'Fermi–Dirac $1/(e^{x}+1)$')
    ax.set_yscale('log'); ax.set_ylim(5e-3, 20)
    ax.axvspan(2, 5, color=GREY, alpha=0.15); ax.text(2.2, 8, 'all three agree:\n' + r'$\langle n\rangle \ll 1$', fontsize=7)
    ax.set_xlabel(r'$x = (\varepsilon-\mu)/k_BT$'); ax.set_ylabel(r'mean occupation $\langle n\rangle$')
    ax.legend(fontsize=7, frameon=False, loc='lower left')
    ax.set_title('one formula, three statistics', fontsize=9)
    ax = axs[1]
    labels = ['air, 300 K, 1 atm', 'He vapour, 4.2 K, 1 atm', 'Na atoms at BEC onset', 'electrons in Cu, 300 K']
    vals = [1.7e-7, 0.13, 2.612, 6.75e3]
    cols = [GREEN, GREEN, RED, RED]
    ax.barh(range(4), np.log10(vals), color=cols)
    ax.axvline(0, color=INK, lw=1); ax.text(0.1, 3.4, r'$n\lambda^3 = 1$', fontsize=7)
    ax.set_yticks(range(4)); ax.set_yticklabels(labels, fontsize=8)
    ax.set_xlabel(r'$\log_{10}(n\lambda_{th}^3)$  (green: classical, red: quantum)')
    ax.set_title('when Maxwell–Boltzmann statistics applies', fontsize=9)
    f.tight_layout()
    save('MBS-1-occupancy')


@fig('MBS-2-speeds')
def mbs_speeds():
    f, ax = plt.subplots(figsize=(7.5, 3.5))
    m = 32 * 1.66054e-27; k = 1.380649e-23
    v = np.linspace(0, 1500, 500)
    for Tc, col in ((-100, BLUE), (20, GREEN), (600, RED)):
        T = Tc + 273.15
        a = m / (2 * k * T)
        fv = (a / np.pi) ** 1.5 * 4 * np.pi * v ** 2 * np.exp(-a * v ** 2)
        ax.plot(v, fv * 1000, color=col, lw=2, label=f'{Tc} °C')
        vp = np.sqrt(2 * k * T / m)
        ax.axvline(vp, color=col, ls=':', lw=1)
        ax.text(vp + 10, (a / np.pi) ** 1.5 * 4 * np.pi * vp ** 2 * np.exp(-1) * 1000 * 1.03, f'{vp:.0f} m/s', fontsize=7, color=col)
    ax.set_xlabel('speed (m/s)'); ax.set_ylabel('probability density (per km/s)')
    ax.legend(fontsize=7, frameon=False, loc='upper right')
    ax.set_title(r'O$_2$ speeds: $f(v) \propto v^2 e^{-mv^2/2k_BT}$, peak at $\sqrt{2k_BT/m}$', fontsize=9)
    f.tight_layout()
    save('MBS-2-speeds')



@fig('MQM-1-stern-gerlach')
def mqm_sg():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.4), gridspec_kw={'width_ratios': [1.5, 1]})
    ax = axs[0]
    ax.add_patch(Rectangle((0, -0.35), 0.8, 0.7, color=GREY))
    ax.text(0.4, -0.6, 'oven (Ag)', ha='center', fontsize=8)
    ax.plot([0.8, 3.0], [0, 0], color=BLUE, lw=2)
    ax.add_patch(Polygon([[3.0, 0.45], [5.0, 0.45], [4.0, 0.15]], color=RED))
    ax.add_patch(Rectangle((3.0, -0.8), 2.0, 0.35, color=BLUE, alpha=0.5))
    ax.text(4.0, 0.6, 'N (pointed pole)', ha='center', fontsize=7, color=RED)
    ax.text(4.0, -0.95, 'S (flat pole)', ha='center', fontsize=7, color=BLUE)
    ax.plot([3.0, 5.0, 7.0], [0, 0.12, 0.62], color=BLUE, lw=2)
    ax.plot([3.0, 5.0, 7.0], [0, -0.12, -0.62], color=BLUE, lw=2)
    ax.plot([7.0, 7.0], [-1.0, 1.0], color=INK, lw=3)
    ax.text(7.1, 0.85, 'screen', fontsize=8)
    ax.text(5.3, 0.55, r'$m_s=+\frac{1}{2}$', fontsize=8); ax.text(5.3, -0.7, r'$m_s=-\frac{1}{2}$', fontsize=8)
    ax.set_xlim(-0.2, 8.0); ax.set_ylim(-1.15, 1.1); ax.axis('off')
    ax.set_title('field gradient along z: the force depends on the spin component', fontsize=9)
    ax = axs[1]
    z = np.linspace(-1.6, 1.6, 400)
    cl = np.where(np.abs(z) <= 1, 0.5, 0)
    qm = 0.5 * (np.exp(-(z - 1) ** 2 / (2 * 0.12 ** 2)) + np.exp(-(z + 1) ** 2 / (2 * 0.12 ** 2))) / (np.sqrt(2 * np.pi) * 0.12)
    ax.fill_between(z, cl, color=GREY, alpha=0.5, label='classical: random orientation')
    ax.plot(z, qm, color=RED, lw=2, label='observed: two spots')
    ax.set_xlabel('deflection on the screen (units of the maximum)'); ax.set_ylabel('density of hits')
    ax.legend(fontsize=7, frameon=False, loc='upper center')
    ax.set_title('what the screen shows', fontsize=9)
    f.tight_layout()
    save('MQM-1-stern-gerlach')


@fig('MQM-2-oscillator')
def mqm_osc():
    from numpy.polynomial.hermite import hermval
    from math import factorial
    f, axs = plt.subplots(1, 4, figsize=(9.6, 2.9), sharey=True)
    x = np.linspace(-4.5, 4.5, 800)
    for n, ax in enumerate(axs):
        c = np.zeros(n + 1); c[n] = 1
        psi = hermval(x, c) * np.exp(-x ** 2 / 2) / np.sqrt(2 ** n * factorial(n) * np.sqrt(np.pi))
        ax.fill_between(x, psi ** 2, color=BLUE, alpha=0.35)
        ax.plot(x, psi ** 2, color=BLUE, lw=1.5, label='quantum $|\\psi_n(x)|^2$')
        A = np.sqrt(2 * n + 1)
        xc = x[np.abs(x) < A * 0.999]
        ax.plot(xc, 1 / (np.pi * np.sqrt(A ** 2 - xc ** 2)), color=RED, lw=1.2, ls='--', label='classical, same energy')
        ax.axvline(A, color=GREY, lw=0.8, ls=':'); ax.axvline(-A, color=GREY, lw=0.8, ls=':')
        ax.set_title(f'n = {n},  E = {n}.5 ' + r'$\hbar\omega$', fontsize=9)
        ax.set_xlabel(r'$x\,/\sqrt{\hbar/m\omega}$')
        ax.set_ylim(0, 0.75)
    axs[0].set_ylabel('probability density')
    axs[0].legend(fontsize=6.5, frameon=False, loc='upper left')
    f.tight_layout()
    save('MQM-2-oscillator')


@fig('MQM-3-povm')
def mqm_povm():
    f, ax = plt.subplots(figsize=(5.2, 5.0))
    ax.add_patch(Circle((0, 0), 1, fill=False, color=INK, lw=1.2))
    ax.plot([-1.15, 1.15], [0, 0], color=GREY, lw=0.6); ax.plot([0, 0], [-1.15, 1.15], color=GREY, lw=0.6)
    def arrow(dx, dz, col, lw=2.2):
        ax.add_patch(FancyArrowPatch((0, 0), (dx, dz), arrowstyle='-|>', mutation_scale=14, color=col, lw=lw))
    arrow(0, 1, BLUE); ax.text(0.05, 1.05, r'$|\psi\rangle=|0\rangle$', color=BLUE, fontsize=10)
    arrow(1, 0, BLUE); ax.text(1.03, 0.06, r'$|\varphi\rangle=|+\rangle$', color=BLUE, fontsize=10)
    arrow(0, -1, RED); ax.text(0.05, -1.12, r'$E_1\propto|1\rangle\langle 1|$: "it was $\varphi$"', color=RED, fontsize=8.5)
    arrow(-1, 0, RED); ax.text(-1.15, 0.12, r'$E_2\propto|-\rangle\langle -|$' + '\n"it was ψ"', color=RED, fontsize=8.5, ha='left', va='bottom')
    arrow(0.7071, 0.7071, ORANGE); ax.text(0.62, 0.8, r'$E_?$' + ': "don’t know"', color=ORANGE, fontsize=8.5)
    ax.text(0, -1.45, r'success probability $1-|\langle\psi|\varphi\rangle| = 1-1/\sqrt{2}\approx 0.293$', ha='center', fontsize=9)
    ax.set_xlim(-1.5, 1.6); ax.set_ylim(-1.6, 1.3); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('Bloch sphere, x–z plane: unambiguous discrimination', fontsize=9)
    save('MQM-3-povm')


@fig('MQM-4-decoherence')
def mqm_deco():
    f, axs = plt.subplots(1, 2, figsize=(8.6, 3.3))
    ax = axs[0]
    t = np.linspace(0, 5, 300)
    ax.plot(t, 0.5 * np.ones_like(t), color=BLUE, lw=2, label=r'populations $\rho_{00}=\rho_{11}$')
    ax.plot(t, 0.5 * np.exp(-t), color=RED, lw=2, label=r'coherence $|\rho_{01}|$')
    ax.set_xlabel(r'time / $\tau_D$'); ax.set_ylabel('density-matrix element')
    ax.legend(fontsize=7.5, frameon=False); ax.set_ylim(0, 0.6)
    ax.set_title('environment records which-state: coherence decays', fontsize=9)
    ax = axs[1]
    th = np.linspace(-np.pi, np.pi, 500)
    for V, col, lab in ((1.0, BLUE, 'pure superposition'), (np.exp(-1), ORANGE, r'after $t=\tau_D$'), (np.exp(-5), RED, r'after $t=5\tau_D$')):
        ax.plot(th, 0.5 * (1 + V * np.cos(th)), color=col, lw=2, label=lab)
    ax.set_xlabel('interferometer phase (rad)'); ax.set_ylabel(r'probability of $|+\rangle$')
    ax.legend(fontsize=7.5, frameon=False, loc='lower center'); ax.set_ylim(0, 1.05)
    ax.set_title('fringe visibility = 2|ρ₀₁|', fontsize=9)
    f.tight_layout()
    save('MQM-4-decoherence')



@fig('MRE-1-response')
def mre_response():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    r = np.linspace(0.001, 2.5, 1200)
    cols = [RED, ORANGE, GREEN, BLUE, INK]
    for z, col in zip((0.05, 0.1, 0.2, 0.5, 1 / np.sqrt(2)), cols):
        A = 1 / np.sqrt((1 - r ** 2) ** 2 + (2 * z * r) ** 2)
        ph = np.degrees(np.arctan2(2 * z * r, 1 - r ** 2))
        lab = f'ζ = {z:.2f}' if z < 0.7 else 'ζ = 1/√2'
        axs[0].plot(r, A, color=col, lw=1.8, label=lab)
        axs[1].plot(r, ph, color=col, lw=1.8)
        if z < 0.5:
            rp = np.sqrt(1 - 2 * z ** 2)
            axs[0].plot([rp], [1 / (2 * z * np.sqrt(1 - z ** 2))], 'o', color=col, ms=3)
    axs[0].set_ylim(0, 11); axs[0].set_xlabel(r'$\omega/\omega_0$'); axs[0].set_ylabel(r'$A\,/\,(F_0/k)$')
    axs[0].legend(fontsize=7, frameon=False); axs[0].set_title('amplitude: peak height ≈ Q = 1/(2ζ)', fontsize=9)
    axs[1].set_xlabel(r'$\omega/\omega_0$'); axs[1].set_ylabel('phase lag (degrees)')
    axs[1].set_yticks([0, 45, 90, 135, 180]); axs[1].axvline(1, color=GREY, lw=0.8, ls=':')
    axs[1].set_title('phase: 90° behind the force exactly at ω₀', fontsize=9)
    f.tight_layout()
    save('MRE-1-response')


@fig('MRE-2-tmd')
def mre_tmd():
    f, ax = plt.subplots(figsize=(7.5, 3.6))
    r = np.linspace(0.6, 1.4, 2000)
    z1 = 0.01
    A0 = 1 / np.sqrt((1 - r ** 2) ** 2 + (2 * z1 * r) ** 2)
    ax.plot(r, A0, color=GREY, lw=1.8, label='building alone (ζ = 1%)')
    mu = 0.02
    fopt = 1 / (1 + mu); zopt = np.sqrt(3 * mu / (8 * (1 + mu) ** 3))
    w = r
    k1, m1, c1 = 1.0, 1.0, 2 * z1
    m2 = mu; k2 = m2 * fopt ** 2; c2 = 2 * zopt * m2 * fopt
    A = []
    for wi in w:
        M = np.array([[k1 + k2 - m1 * wi ** 2 + 1j * wi * (c1 + c2), -(k2 + 1j * wi * c2)],
                      [-(k2 + 1j * wi * c2), k2 - m2 * wi ** 2 + 1j * wi * c2]])
        x = np.linalg.solve(M, np.array([1.0, 0.0]))
        A.append(abs(x[0]))
    ax.plot(w, A, color=BLUE, lw=2, label='with a tuned pendulum, 2% of the mass')
    ax.set_xlabel(r'driving frequency / natural frequency of the building $\omega/\omega_1$')
    ax.set_ylabel(r'sway $A/(F_0/k)$'); ax.set_yscale('log'); ax.set_ylim(0.5, 80)
    ax.legend(fontsize=8, frameon=False)
    ax.set_title('tuned mass damper (Den Hartog tuning): one tall peak becomes two low ones', fontsize=9)
    f.tight_layout()
    save('MRE-2-tmd')


@fig('MRE-3-pendulum')
def mre_pendulum():
    from scipy.special import ellipk
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.4))
    ax = axs[0]
    th = np.radians(np.linspace(0.5, 170, 400))
    exact = 2 / np.pi * ellipk(np.sin(th / 2) ** 2)
    ax.plot(np.degrees(th), exact, color=BLUE, lw=2, label='exact (elliptic integral)')
    ax.plot(np.degrees(th), 1 + th ** 2 / 16, color=ORANGE, lw=1.5, ls='--', label=r'$1+\theta_0^2/16$')
    ax.axhline(1, color=GREY, lw=1, ls=':', label='small-angle formula')
    ax.set_xlabel('amplitude (degrees)'); ax.set_ylabel(r'period / $2\pi\sqrt{L/g}$')
    ax.set_ylim(0.95, 2.6); ax.legend(fontsize=7.5, frameon=False, loc='upper left')
    ax.set_title('the period of a pendulum grows with amplitude', fontsize=9)
    ax = axs[1]
    t = np.linspace(0, 2, 400)
    ax.plot(t, np.cos(2 * np.pi * t) ** 2, color=RED, lw=2, label='potential energy')
    ax.plot(t, np.sin(2 * np.pi * t) ** 2, color=GREEN, lw=2, label='kinetic energy')
    ax.plot(t, np.ones_like(t), color=INK, lw=1, ls='--', label='total')
    ax.set_xlabel('time / period'); ax.set_ylabel('fraction of total energy')
    ax.legend(fontsize=7.5, frameon=False, loc='lower right', ncol=3); ax.set_ylim(0, 1.25)
    ax.set_title('energy sloshes twice per period', fontsize=9)
    f.tight_layout()
    save('MRE-3-pendulum')


@fig('MRE-4-tacoma')
def mre_tacoma():
    f, ax = plt.subplots(figsize=(7.0, 2.8))
    ax.axvspan(0.18, 0.24, color=RED, alpha=0.25)
    ax.text(0.21, 0.82, 'observed torsion\n12–14 twists per minute', ha='center', fontsize=8, color=RED, transform=ax.get_xaxis_transform())
    ax.axvline(0.87, color=BLUE, lw=2.5)
    ax.text(0.9, 0.5, 'vortex shedding\n' + r'$f = St\,U/D = 0.11\times19/2.4$', fontsize=8, color=BLUE, transform=ax.get_xaxis_transform())
    ax.set_xlim(0, 1.4); ax.set_yticks([])
    ax.set_xlabel('frequency (Hz)')
    ax.set_title('Tacoma Narrows, 7 Nov 1940: the wind\'s own rhythm was four times too fast', fontsize=9)
    f.tight_layout()
    save('MRE-4-tacoma')



@fig('MSP-1-scales')
def msp_scales():
    f, ax = plt.subplots(figsize=(9.0, 3.6))
    ax.set_xscale('log'); ax.set_xlim(1e-10, 1e-3); ax.set_ylim(0, 7)
    ax.axvspan(1e-8, 1e-6, color=GREEN, alpha=0.12)
    ax.text(1e-7, 6.55, 'typical mesoscopic range (10 nm – 1 μm)', ha='center', fontsize=8, color=GREEN)
    items = [
        (6.0, [(1e-10, 3e-10)], 'atom', INK),
        (5.2, [(1e-7, 1e-7)], 'virus ~100 nm', INK),
        (5.2, [(1e-6, 1e-6)], 'bacterium ~1 μm', INK),
        (4.2, [(5e-10, 5e-10)], 'Fermi wavelength, copper', BLUE),
        (4.2, [(4e-8, 4e-8)], 'Fermi wavelength, GaAs 2DEG', BLUE),
        (3.2, [(4e-8, 4e-8)], 'mean free path, Cu 300 K', RED),
        (3.2, [(1e-5, 1e-4)], 'mean free path, GaAs 2DEG at 4 K', RED),
        (2.2, [(1e-6, 1e-5)], 'phase-coherence length at ~1 K', ORANGE),
        (1.2, [(1e-8, 3e-8)], 'smallest transistor features', GREY),
    ]
    for y, spans, lab, col in items:
        for a, b in spans:
            if a == b:
                ax.plot([a], [y], 'o', color=col, ms=6)
            else:
                ax.plot([a, b], [y, y], color=col, lw=6, solid_capstyle='butt')
            ax.text(b * 1.5, y, lab, va='center', fontsize=7.5, color=col)
    ax.set_yticks([]); ax.set_xlabel('length (m)')
    ax.set_title('length scales: mesoscopic = smaller than the coherence length, larger than an atom', fontsize=9)
    f.tight_layout()
    save('MSP-1-scales')


@fig('MSP-2-qpc')
def msp_qpc():
    f, ax = plt.subplots(figsize=(7.5, 3.6))
    Vg = np.linspace(-2.2, -0.4, 600)
    E = (Vg + 2.1) * 4.2
    for w, col, lab in ((0.35, RED, 'T ≈ 15 K'), (0.09, ORANGE, 'T ≈ 4 K'), (0.025, BLUE, 'T ≈ 0.6 K')):
        G = np.zeros_like(E)
        for n in range(9):
            G += 1 / (1 + np.exp(-(E - (n + 0.5)) / w))
        ax.plot(Vg, G, color=col, lw=2, label=lab)
    for n in range(1, 8):
        ax.axhline(n, color=GREY, lw=0.6, ls=':')
    ax.set_xlabel('gate voltage (V)  — less negative = wider constriction')
    ax.set_ylabel(r'conductance $G\,/\,(2e^2/h)$')
    ax.legend(fontsize=8, frameon=False, loc='upper left')
    ax.set_title('quantum point contact: conductance rises in steps of 2e²/h', fontsize=9)
    f.tight_layout()
    save('MSP-2-qpc')


@fig('MSP-3-confinement')
def msp_conf():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.4))
    ax = axs[0]
    L = np.logspace(-9, -6, 300)
    hbar = 1.054571817e-34; me = 9.1093837e-31; q = 1.602176634e-19
    for mrel, col, lab in ((1.0, BLUE, 'free-electron mass'), (0.067, RED, 'GaAs conduction electron')):
        E1 = np.pi ** 2 * hbar ** 2 / (2 * mrel * me * L ** 2) / q * 1000
        ax.plot(L * 1e9, E1, color=col, lw=2, label=lab)
    for T, ls in ((300, '--'), (4.2, ':')):
        ax.axhline(8.617e-2 * T, color=GREY, ls=ls, lw=1)
        ax.text(1.1, 8.617e-2 * T * 1.2, f'$k_BT$ at {T} K', fontsize=7, color=GREY)
    ax.set_xscale('log'); ax.set_yscale('log')
    ax.set_xlabel('box size L (nm)'); ax.set_ylabel(r'$E_1=\pi^2\hbar^2/2mL^2$ (meV)')
    ax.legend(fontsize=7.5, frameon=False); ax.set_title('confinement energy vs thermal energy', fontsize=9)
    ax = axs[1]
    n = np.arange(3, 4000)
    frac = 1 - ((n - 2) / n) ** 3
    ax.plot(n * 0.256, frac * 100, color=GREEN, lw=2)
    ax.set_xscale('log'); ax.set_yscale('log')
    ax.set_xlabel('cube edge (nm), copper-like lattice 0.256 nm'); ax.set_ylabel('atoms on the surface (%)')
    ax.axvline(1000, color=GREY, ls=':', lw=1); ax.text(1100, 30, '1 μm', fontsize=7, color=GREY)
    ax.set_title('surface fraction 1 − (1 − 2/n)³', fontsize=9)
    f.tight_layout()
    save('MSP-3-confinement')


@fig('MSP-4-coulomb')
def msp_coulomb():
    f, ax = plt.subplots(figsize=(7.5, 3.4))
    ng = np.linspace(0, 4, 1200)
    for t, col, lab in ((0.02, BLUE, r'$k_BT = 0.02\,E_C$'), (0.1, ORANGE, r'$k_BT = 0.1\,E_C$'), (0.5, RED, r'$k_BT = 0.5\,E_C$')):
        G = np.zeros_like(ng)
        for N in range(5):
            d = (ng - (N + 0.5)) * 2
            G += 1 / np.cosh(d / (2 * t)) ** 2
        G = G / G.max()
        ax.plot(ng, G, color=col, lw=2, label=lab)
    ax.set_xlabel(r'gate charge $C_g V_g / e$'); ax.set_ylabel('conductance (normalised)')
    ax.legend(fontsize=8, frameon=False, loc='upper right', bbox_to_anchor=(1.0, 1.18), ncol=3)
    ax.set_title('Coulomb blockade: one electron at a time', fontsize=9, pad=24)
    f.tight_layout()
    save('MSP-4-coulomb')



@fig('MHY-1-phase')
def mhy_phase():
    f, ax = plt.subplots(figsize=(8.4, 4.6))
    P = np.linspace(0, 600, 400)
    Tm = 14 + 1050 * (P / 90) * np.exp(1 - P / 90)
    Tm = np.where(P < 2, 14 + P * 50, Tm)
    ax.plot(P, Tm, color=INK, lw=2)
    ax.fill_between(P, 0, Tm, color=BLUE, alpha=0.08)
    ax.text(150, 300, 'molecular solid\n(phases I–IV)', fontsize=8, color=BLUE)
    Pl = np.linspace(90, 450, 200)
    Tl = np.interp(Pl, [90, 140, 200, 300, 450], [4500, 3000, 1800, 1000, 500])
    ax.plot(Pl, Tl, color=RED, lw=2, ls='--')
    ax.text(30, 3600, 'molecular fluid H₂', fontsize=9)
    ax.text(320, 3200, 'atomic metallic fluid', fontsize=9, color=RED)
    ax.axvspan(450, 600, ymax=0.08, color=ORANGE, alpha=0.35)
    ax.text(520, 250, 'solid\nmetal?', fontsize=8, color=ORANGE)
    pts = [(140, 3000, 'Weir et al. 1996 (shock)', 's', GREEN, (150, 3150)),
           (200, 1800, 'NIF 2018 (deuterium)', 'D', GREEN, (210, 1950)),
           (300, 1000, 'Z machine 2015 (deuterium)', '^', GREEN, (310, 1150)),
           (342, 100, 'Narayana et al. 1998:\nstill insulating', 'x', INK, (250, 650)),
           (425, 80, 'Loubeyre et al. 2020', 'o', ORANGE, (380, 900)),
           (495, 5.5, 'Dias & Silvera 2017', '*', ORANGE, (470, 1250))]
    for x, y, lab, mk, col, xy in pts:
        ax.plot([x], [max(y, 40)], mk, color=col, ms=8)
        ax.annotate(lab, xy=(x, max(y, 40)), xytext=xy, fontsize=7, color=col,
                    arrowprops=dict(arrowstyle='-', color=col, lw=0.6))
    ax.annotate('Wigner–Huntington 1935\nprediction: 25 GPa', xy=(25, 60), xytext=(40, 1500), fontsize=7.5,
                arrowprops=dict(arrowstyle='->', color=GREY), color=GREY)
    ax.set_xlim(0, 600); ax.set_ylim(0, 5000)
    ax.set_xlabel('pressure (GPa)'); ax.set_ylabel('temperature (K)')
    ax.set_title('hydrogen phase diagram (schematic): melting line has a maximum', fontsize=9)
    f.tight_layout()
    save('MHY-1-phase')


@fig('MHY-2-drude')
def mhy_drude():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.4))
    ax = axs[0]
    E = np.linspace(0.3, 45, 800)
    for wp, g, col, lab in ((30.1, 1.0, ORANGE, 'ħω_p = 30.1 eV (Dias & Silvera)'), (15.0, 1.0, BLUE, 'ħω_p = 15 eV')):
        eps = 1 - wp ** 2 / (E ** 2 + 1j * g * E)
        n = np.sqrt(eps)
        R = np.abs((n - 1) / (n + 1)) ** 2
        ax.plot(E, R, color=col, lw=2, label=lab)
    ax.axvspan(1.65, 3.26, color=GREY, alpha=0.2); ax.text(2.0, 0.08, 'visible', fontsize=7, rotation=90)
    ax.set_xlabel('photon energy (eV)'); ax.set_ylabel('reflectance')
    ax.set_xscale('log'); ax.legend(fontsize=7, frameon=False, loc='lower left')
    ax.set_title('Drude metal: mirror below the plasma edge', fontsize=9)
    ax = axs[1]
    labels = ['gap, H₂ at 1 atm', 'gap at 140 GPa\n(Weir et al.)', r'$k_BT$ at 3000 K']
    vals = [15, 0.3, 0.2585]
    ax.barh(range(3), vals, color=[BLUE, RED, ORANGE])
    ax.set_xscale('log'); ax.set_yticks(range(3)); ax.set_yticklabels(labels, fontsize=8)
    for i, v in enumerate(vals):
        ax.text(v * 1.1, i, f'{v:g} eV', va='center', fontsize=8)
    ax.set_xlim(0.1, 60); ax.set_xlabel('energy (eV)')
    ax.set_title('1996: the gap shrank to about k_BT', fontsize=9)
    f.tight_layout()
    save('MHY-2-drude')


@fig('MHY-3-jupiter')
def mhy_jupiter():
    f, ax = plt.subplots(figsize=(5.2, 5.0))
    ax.add_patch(Circle((0, 0), 1.0, color='#e8c39e'))
    ax.add_patch(Circle((0, 0), 0.85, color=RED, alpha=0.55))
    ax.add_patch(Circle((0, 0), 0.45, color='#8c564b', alpha=0.55))
    ax.add_patch(Circle((0, 0), 0.15, color=INK, alpha=0.7))
    ax.text(0, 0.91, 'molecular H₂ + He', ha='center', fontsize=8)
    ax.text(0, 0.6, 'liquid metallic hydrogen', ha='center', fontsize=8, color='white')
    ax.text(0, 0.25, 'dilute core\n(H, He + heavy elements)', ha='center', fontsize=7, color='white')
    ax.text(0, -0.05, 'compact\ncore?', ha='center', fontsize=6.5, color='white')
    ax.annotate('~0.85 R_J, ~1.5–2 Mbar', xy=(0.6, -0.6), xytext=(0.55, -1.15), fontsize=8, arrowprops=dict(arrowstyle='->'))
    ax.set_xlim(-1.2, 1.2); ax.set_ylim(-1.3, 1.15); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('Jupiter interior (schematic)', fontsize=9)
    save('MHY-3-jupiter')



@fig('MPR-1-elements')
def mpr_elements():
    f, ax = plt.subplots(figsize=(9.2, 4.2))
    data = [('As', 0.022, 0), ('Te', 0.04, 1), ('P', 0.048, 1), ('Ge', 0.11, 1), ('Si', 0.12, 1),
            ('I', 0.16, 1), ('Se', 0.23, 1), ('Br', 0.25, 1), ('S', 0.83, 1), ('O', 0.96, 1),
            ('Xe', 1.3, 1), ('B', 1.6, 1), ('Cl', 2.0, 1), ('Kr', 3.1, 0), ('H', 4.5, 0), ('Ar', 5.1, 0),
            ('C', 11, 0), ('F', 25, 0), ('He', 329, 0), ('Ne', 2084, 0)]
    x = np.arange(len(data))
    ax.bar(x, [d[1] for d in data], color=[GREEN if d[2] else ORANGE for d in data])
    ax.set_yscale('log'); ax.set_xticks(x); ax.set_xticklabels([d[0] for d in data])
    for y, lab, col, k in ((3.6, 'centre of the Earth', GREY, 0.72), (5.0, 'about the limit of diamond anvil cells', BLUE, 1.12), (40, 'centre of Jupiter (≈40–70 Mbar)', RED, 1.12)):
        ax.axhline(y, color=col, ls='--', lw=1); ax.text(-0.4, y * k, lab, fontsize=7, color=col)
    ax.set_ylabel('metallization pressure (Mbar = 100 GPa)')
    ax.plot([], [], 's', color=GREEN, label='measured'); ax.plot([], [], 's', color=ORANGE, label='calculated')
    ax.legend(fontsize=8, frameon=False, loc='upper left')
    ax.set_ylim(0.01, 5000)
    ax.set_title('metallization pressures of the non-metallic elements', fontsize=9)
    f.tight_layout()
    save('MPR-1-elements')


@fig('MPR-2-herzfeld')
def mpr_herzfeld():
    f, ax = plt.subplots(figsize=(7.2, 3.6))
    xx = np.linspace(0, 0.97, 400)
    ax.plot(xx, (1 + 2 * xx) / (1 - xx), color=BLUE, lw=2)
    ax.axvline(1, color=RED, lw=1.5, ls='--'); ax.text(0.86, 60, 'polarization\ncatastrophe', fontsize=8, color=RED)
    for xv, lab in ((2.02 / 23.0, 'solid H₂, 1 atm'), (10.2 / 35.0, 'solid Xe, 1 atm')):
        ax.plot([xv], [(1 + 2 * xv) / (1 - xv)], 'o', color=INK)
        ax.text(xv + 0.01, (1 + 2 * xv) / (1 - xv) + 3, lab, fontsize=7.5)
    ax.set_ylim(0, 80); ax.set_xlim(0, 1.05)
    ax.set_xlabel(r'$x = R_m/V_m = \frac{4\pi}{3} N_A \alpha \,/\, V_m$')
    ax.set_ylabel(r'dielectric constant $\varepsilon = (1+2x)/(1-x)$')
    ax.set_title('Herzfeld criterion: the insulator fails when x reaches 1', fontsize=9)
    f.tight_layout()
    save('MPR-2-herzfeld')



def _mcl_map(x, y, a, b):
    r = np.hypot(x, y); th = np.arctan2(y, x)
    rp = np.where(r < b, a + r * (b - a) / b, r)
    return rp * np.cos(th), rp * np.sin(th)


@fig('MCL-1-rays')
def mcl_rays():
    a, b = 1.0, 2.0
    f, axs = plt.subplots(1, 2, figsize=(9.4, 4.4))
    ax = axs[0]
    t = np.linspace(-3.2, 3.2, 400)
    for c in np.arange(-3, 3.01, 0.4):
        ax.plot(*_mcl_map(t, np.full_like(t, c), a, b), color=GREY, lw=0.7)
        ax.plot(*_mcl_map(np.full_like(t, c), t, a, b), color=GREY, lw=0.7)
    ax.add_patch(Circle((0, 0), a, color=RED, alpha=0.3)); ax.add_patch(Circle((0, 0), b, fill=False, color=BLUE, lw=1.5))
    ax.set_title('virtual Cartesian grid, squeezed into the shell a < r < b', fontsize=9)
    ax = axs[1]
    for c in np.linspace(-2.6, 2.6, 22):
        x = np.linspace(-3.4, 3.4, 800)
        ax.plot(*_mcl_map(x, np.full_like(x, c), a, b), color=ORANGE, lw=1.2)
    ax.add_patch(Circle((0, 0), a, color=RED, alpha=0.3)); ax.add_patch(Circle((0, 0), b, fill=False, color=BLUE, lw=1.5))
    ax.text(0, 0, 'hidden\nobject', ha='center', va='center', fontsize=8)
    ax.set_title('rays: straight lines of the virtual space, mapped', fontsize=9)
    for ax in axs:
        ax.set_aspect('equal'); ax.set_xlim(-3.2, 3.2); ax.set_ylim(-3.0, 3.0); ax.axis('off')
    f.tight_layout()
    save('MCL-1-rays')


@fig('MCL-2-params')
def mcl_params():
    a, b = 27.1, 58.9
    r = np.linspace(a + 0.01, b, 400)
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.5))
    ax = axs[0]
    ax.plot(r, (r - a) / r, color=BLUE, lw=2, label=r'$\varepsilon_r=\mu_r=(r-a)/r$')
    ax.plot(r, r / (r - a), color=RED, lw=2, label=r'$\varepsilon_\theta=\mu_\theta=r/(r-a)$')
    ax.plot(r, (b / (b - a)) ** 2 * (r - a) / r, color=GREEN, lw=2, label=r'$\varepsilon_z=\mu_z=(\frac{b}{b-a})^2\frac{r-a}{r}$')
    ax.set_yscale('log'); ax.set_ylim(1e-2, 1e2)
    ax.set_xlabel('r (mm)'); ax.legend(fontsize=7.5, frameon=False, loc='upper right')
    ax.set_title('ideal cylindrical cloak: ε_θ → ∞ at the inner wall', fontsize=9)
    ax = axs[1]
    ax.plot(r, ((r - a) / r) ** 2, color=BLUE, lw=2, label=r'$\mu_r=((r-a)/r)^2$')
    ax.axhline((b / (b - a)) ** 2, color=GREEN, lw=2, label=r'$\varepsilon_z=(b/(b-a))^2\approx3.43$')
    ax.axhline(1, color=RED, lw=2, label=r'$\mu_\theta=1$')
    ax.set_xlabel('r (mm)'); ax.legend(fontsize=7.5, frameon=False, loc='center right')
    ax.set_ylim(0, 4)
    ax.set_title('reduced parameters, 2006 microwave cloak (a = 27.1, b = 58.9 mm)', fontsize=9)
    f.tight_layout()
    save('MCL-2-params')


@fig('MCL-3-carpet')
def mcl_carpet():
    f, ax = plt.subplots(figsize=(8.0, 3.6))
    H = 1.6
    def h(x):
        return 0.45 * np.exp(-x ** 2 / 0.35)
    def m(x, y):
        return x, np.where(y < H, h(x) + y * (1 - h(x) / H), y)
    xx = np.linspace(-3, 3, 400)
    for k in np.linspace(0, H, 9):
        ax.plot(*m(xx, np.full_like(xx, k)), color=GREY, lw=0.6)
    for x0 in np.linspace(-2.8, -0.6, 7):
        xs = np.linspace(x0 - 0.8, x0 + 2.8, 600)
        ys = np.abs(3.2 - (xs - (x0 - 0.8)) * 3.2 / 2.4)
        ax.plot(*m(xs, ys), color=ORANGE, lw=1.1)
    ax.fill_between(xx, 0, h(xx), color=RED, alpha=0.35)
    ax.text(0, 0.1, 'hidden', ha='center', fontsize=8)
    ax.plot(xx, np.zeros_like(xx), color=INK, lw=2.5)
    ax.plot(xx, np.full_like(xx, H), color=BLUE, lw=1, ls='--'); ax.text(2.2, H + 0.08, 'edge of the cloak', fontsize=7.5, color=BLUE)
    ax.set_xlim(-3, 3); ax.set_ylim(-0.1, 3.3); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('carpet (ground-plane) cloak: the bump reflects like a flat mirror', fontsize=9)
    f.tight_layout()
    save('MCL-3-carpet')



@fig('MUG-1-scale')
def mug_scale():
    f, ax = plt.subplots(figsize=(8.4, 3.6))
    items = [('water droplet, 0.1 mm across', 0.52, BLUE), ('vitamin B12, daily need (adult)', 2.4, GREEN),
             ('vitamin D, daily need (adult)', 15, GREEN), ('selenium, daily need', 55, GREEN),
             ('iodine, daily need', 150, GREEN), ('folate, daily need', 400, GREEN),
             ('1 mm³ of water = 1 mg', 1000, BLUE), ('50 μg: drift between kilogram copies in a century', 50, RED)]
    items.sort(key=lambda t: t[1])
    y = np.arange(len(items))
    ax.barh(y, [t[1] for t in items], color=[t[2] for t in items])
    ax.set_xscale('log'); ax.set_yticks(y); ax.set_yticklabels([t[0] for t in items], fontsize=8)
    for i, t in enumerate(items):
        ax.text(t[1] * 1.15, i, f'{t[1]:g} μg', va='center', fontsize=7.5)
    ax.set_xlim(0.2, 5000); ax.set_xlabel('mass (micrograms)')
    ax.set_title('how much is a microgram (10⁻⁶ g)', fontsize=9)
    f.tight_layout()
    save('MUG-1-scale')


@fig('MUG-2-kibble')
def mug_kibble():
    f, ax = plt.subplots(figsize=(7.4, 3.0))
    h0 = 6.62607015
    v, u = (6.626070133 / h0 - 1) * 1e9, 0.000000060 / h0 * 1e9
    ax.errorbar([v], [1], xerr=[u], fmt='o', color=INK, capsize=5, label='NRC Kibble balance (2017)')
    ax.axvline(0, color=GREEN, lw=2, label='exact SI value since 2019')
    ax.axvline(50, color=RED, lw=2, ls='--', label='if the kilogram were off by 50 μg')
    ax.set_yticks([]); ax.set_ylim(0.5, 1.6); ax.set_xlim(-20, 60)
    ax.set_xlabel('deviation of the Planck constant from 6.62607015e-34 J s (parts per billion = μg per kg)')
    ax.legend(fontsize=7.5, frameon=False, loc='upper center', bbox_to_anchor=(0.5, -0.32), ncol=3)
    ax.set_title('a Kibble balance resolves about 9 μg per kilogram', fontsize=9)
    f.tight_layout()
    save('MUG-2-kibble')



@fig('MSM-1-unification')
def msm_unif():
    f, axs = plt.subplots(1, 2, figsize=(9.4, 3.8), sharey=True)
    a0 = np.array([59.0, 29.6, 8.47])
    bSM = np.array([41 / 10, -19 / 6, -7])
    bMS = np.array([33 / 5, 1, -3])
    lMZ = np.log(91.19)
    mu = np.linspace(np.log10(91.19), 18, 400)
    lm = mu * np.log(10)
    cols = [BLUE, GREEN, RED]; labs = [r'$\alpha_1^{-1}$', r'$\alpha_2^{-1}$', r'$\alpha_3^{-1}$']
    for i in range(3):
        axs[0].plot(mu, a0[i] - bSM[i] / (2 * np.pi) * (lm - lMZ), color=cols[i], lw=2, label=labs[i])
        lS = np.log(1000.0)
        aS = a0[i] - bSM[i] / (2 * np.pi) * (lS - lMZ)
        y = np.where(lm < lS, a0[i] - bSM[i] / (2 * np.pi) * (lm - lMZ), aS - bMS[i] / (2 * np.pi) * (lm - lS))
        axs[1].plot(mu, y, color=cols[i], lw=2, label=labs[i])
    axs[0].set_title('Standard Model: the three lines miss each other', fontsize=9)
    axs[1].set_title('MSSM (superpartners at 1 TeV): they meet near 2×10¹⁶ GeV', fontsize=9)
    axs[1].axvline(3, color=GREY, ls=':', lw=1)
    for ax in axs:
        ax.set_xlabel(r'$\log_{10}(\mu/\mathrm{GeV})$'); ax.set_ylim(0, 62); ax.legend(fontsize=8, frameon=False, loc='upper right')
    axs[0].set_ylabel('inverse coupling (one loop)')
    f.tight_layout()
    save('MSM-1-unification')


@fig('MSM-2-spectrum')
def msm_spectrum():
    f, ax = plt.subplots(figsize=(8.0, 3.8))
    rows = [(r'quarks  $q$  (spin 1/2)', r'squarks  $\tilde q$  (spin 0)'),
            (r'leptons  $\ell,\ \nu$  (spin 1/2)', r'sleptons  $\tilde\ell,\ \tilde\nu$  (spin 0)'),
            (r'gluon  $g$  (spin 1)', r'gluino  $\tilde g$  (spin 1/2)'),
            (r'$W,\ B$  (spin 1)', r'wino $\tilde W$, bino $\tilde B$  (spin 1/2)'),
            (r'Higgs doublets  $H_u,\ H_d$  (spin 0)', r'higgsinos  $\tilde H_u,\ \tilde H_d$  (spin 1/2)')]
    for i, (a, b) in enumerate(rows):
        y = 4 - i
        ax.text(0.02, y, a, fontsize=9, va='center', color=BLUE)
        ax.annotate('', xy=(0.58, y), xytext=(0.44, y), arrowprops=dict(arrowstyle='<->', color=GREY))
        ax.text(0.6, y, b, fontsize=9, va='center', color=RED)
    ax.text(0.02, 5.0, 'Standard Model (R = +1)', fontsize=10, color=BLUE, weight='bold')
    ax.text(0.6, 5.0, 'superpartners (R = −1)', fontsize=10, color=RED, weight='bold')
    ax.text(0.6, -0.9, r'mass eigenstates: 4 neutralinos $\tilde\chi^0$, 2 charginos $\tilde\chi^\pm$', fontsize=8, color=RED)
    ax.text(0.02, -0.9, r'after symmetry breaking: $h,\ H,\ A,\ H^\pm$', fontsize=8, color=BLUE)
    ax.set_xlim(0, 1); ax.set_ylim(-1.3, 5.5); ax.axis('off')
    save('MSM-2-spectrum')


@fig('MSM-3-higgs')
def msm_higgs():
    f, ax = plt.subplots(figsize=(7.4, 3.6))
    MS = np.logspace(np.log10(172.5), 4, 300)
    mt, v, MZ = 172.5, 246.0, 91.1876
    k = 3 * mt ** 4 / (np.pi ** 2 * v ** 2)
    ax.plot(MS, np.sqrt(MZ ** 2 + k * np.log(MS / mt)), color=BLUE, lw=2, label='tree + leading one-loop top/stop term (no mixing)')
    ax.axhline(MZ, color=GREY, ls='--', lw=1.2); ax.text(200, MZ + 1.5, 'tree-level ceiling: m_Z', fontsize=8, color=GREY)
    ax.axhspan(125.25 - 0.17 * 5, 125.25 + 0.17 * 5, color=RED, alpha=0.3)
    ax.text(200, 127.5, 'measured: 125.25 ± 0.17 GeV', fontsize=8, color=RED)
    ax.axhline(114.4, color=ORANGE, ls=':', lw=1.2); ax.text(2000, 110.5, 'LEP limit 114.4 GeV', fontsize=8, color=ORANGE)
    ax.axvline(905, color=INK, ls=':', lw=1); ax.text(950, 96, '≈ 0.9 TeV', fontsize=8)
    ax.set_xscale('log'); ax.set_xlabel('stop mass scale M_S (GeV)'); ax.set_ylabel('lightest Higgs mass (GeV)')
    ax.set_ylim(85, 140); ax.legend(fontsize=7.5, frameon=False, loc='lower right')
    ax.set_title('MSSM Higgs mass: the tree-level bound must be lifted by loops', fontsize=9)
    f.tight_layout()
    save('MSM-3-higgs')



@fig('MNK-1-lightcone')
def mnk_lightcone():
    f, ax = plt.subplots(figsize=(6.2, 6.0))
    L = 3
    ax.fill_between([-L, 0, L], [L, 0, L], [L, L, L], color=BLUE, alpha=0.12)
    ax.fill_between([-L, 0, L], [-L, 0, -L], [-L, -L, -L], color=RED, alpha=0.12)
    ax.plot([-L, L], [-L, L], color=ORANGE, lw=2); ax.plot([-L, L], [L, -L], color=ORANGE, lw=2)
    ax.text(0, 2.5, 'absolute future\n(timelike, t > 0)', ha='center', fontsize=8, color=BLUE)
    ax.text(0, -2.6, 'absolute past', ha='center', fontsize=8, color=RED)
    ax.text(2.0, 0.15, 'elsewhere\n(spacelike)', ha='center', fontsize=8)
    ax.text(-2.0, 0.15, 'elsewhere', ha='center', fontsize=8)
    ax.text(2.25, 2.7, 'light cone', fontsize=8, color=ORANGE, rotation=45)
    u = np.linspace(-1.8, 1.8, 200)
    for k in (1, 2):
        ax.plot(k * np.sinh(u), k * np.cosh(u), color=BLUE, lw=0.9, ls='--')
        ax.plot(k * np.cosh(u), k * np.sinh(u), color=GREY, lw=0.9, ls='--')
    ax.text(0.08, 1.05, r'$t^2-x^2=1$', fontsize=8, color=BLUE)
    v = 0.5
    ax.plot([-L * v, L * v], [-L, L], color=GREEN, lw=1.6); ax.plot([-L, L], [-L * v, L * v], color=GREEN, lw=1.6)
    ax.text(L * v + 0.05, L - 0.2, "t' (v = 0.5c)", fontsize=8, color=GREEN)
    ax.text(L - 0.45, L * v - 0.35, "x'", fontsize=9, color=GREEN)
    g = 1 / np.sqrt(1 - v * v)
    ax.plot([g * v], [g], 'o', color=GREEN); ax.plot([g], [g * v], 'o', color=GREEN)
    ax.axhline(0, color=INK, lw=0.8); ax.axvline(0, color=INK, lw=0.8)
    ax.text(L - 0.2, -0.3, 'x', fontsize=10); ax.text(0.1, L - 0.2, 'ct', fontsize=10)
    ax.set_xlim(-L, L); ax.set_ylim(-L, L); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('Minkowski diagram: cone, invariant hyperbolae, boosted axes', fontsize=9)
    save('MNK-1-lightcone')


@fig('MNK-2-twins')
def mnk_twins():
    f, ax = plt.subplots(figsize=(5.4, 5.6))
    ax.plot([0, 0], [0, 10], color=BLUE, lw=2.5, label='stays home: τ = 10 years')
    ax.plot([0, 4, 0], [0, 5, 10], color=RED, lw=2.5, label='travels at 0.8c: τ = 3 + 3 = 6 years')
    ax.plot([0, 5], [0, 5], color=ORANGE, lw=1, ls=':'); ax.plot([5, 0], [5, 10], color=ORANGE, lw=1, ls=':')
    for k in range(1, 4):
        ax.plot([4 * k / 3], [5 * k / 3], 'o', color=RED, ms=4)
        ax.plot([4 - 4 * k / 3], [5 + 5 * k / 3], 'o', color=RED, ms=4)
    for k in range(1, 10):
        ax.plot([0], [k], 'o', color=BLUE, ms=3)
    ax.text(4.1, 5, 'turn-around\n(4 light-years)', fontsize=8)
    ax.set_xlabel('x (light-years)'); ax.set_ylabel('t (years)')
    ax.set_xlim(-0.5, 6); ax.set_ylim(0, 10.5); ax.set_aspect('equal')
    ax.legend(fontsize=7.5, frameon=False, loc='upper right')
    ax.set_title('reversed triangle inequality: the straight path is longest', fontsize=9)
    f.tight_layout()
    save('MNK-2-twins')


@fig('MNK-3-hafele')
def mnk_hafele():
    f, ax = plt.subplots(figsize=(7.4, 3.6))
    xs = np.array([0, 1])
    pred = [-40, 275]; perr = [23, 21]; meas = [-59, 273]; merr = [10, 7]
    kin = [-184, 96]; grav = [144, 179]
    ax.bar(xs - 0.3, kin, 0.18, color=GREY, label='special relativity alone (flat spacetime)')
    ax.bar(xs - 0.1, grav, 0.18, color=GREEN, label='gravitational term alone')
    ax.errorbar(xs + 0.1, pred, yerr=perr, fmt='s', color=BLUE, capsize=4, label='prediction (both)')
    ax.errorbar(xs + 0.3, meas, yerr=merr, fmt='o', color=RED, capsize=4, label='measured (Hafele–Keating 1971)')
    ax.axhline(0, color=INK, lw=1); ax.text(1.35, 8, 'Newton: 0', fontsize=8)
    ax.set_xticks(xs); ax.set_xticklabels(['eastward flight', 'westward flight'])
    ax.set_ylabel('time gained by the flying clocks (ns)')
    ax.legend(fontsize=7, frameon=False, loc='upper left'); ax.set_xlim(-0.6, 1.6); ax.set_ylim(-260, 340)
    ax.set_title('atomic clocks round the world', fontsize=9)
    f.tight_layout()
    save('MNK-3-hafele')


@fig('MNK-4-hyperboloid')
def mnk_hyper():
    f, ax = plt.subplots(figsize=(6.0, 5.0))
    R = 1.0
    w = np.linspace(-1.6, 1.6, 300)
    ax.plot(R * np.sinh(w), R * np.cosh(w), color=GREEN, lw=2.5, label=r'hyperboloid $\tau^2-x^2=R^2$')
    ax.plot([-R, R], [0, 0], color=RED, lw=4, label='Poincaré disk |u| < R')
    S = (0, -R)
    ax.plot(*S, 'ko'); ax.text(0.05, -R - 0.15, 'S = (−R, 0)', fontsize=8)
    for uu in (-0.8, -0.5, 0.3, 0.7):
        lam = (R * R - uu * uu) / (2 * R * R)
        tau = R * (1 - lam) / lam; x = uu / lam
        ax.plot([S[0], x], [S[1], tau], color=GREY, lw=0.8)
        ax.plot([x], [tau], 'o', color=GREEN, ms=4); ax.plot([uu], [0], 'o', color=RED, ms=4)
    ax.plot([-2.5, 2.5], [-2.5, 2.5], color=ORANGE, lw=0.8, ls=':'); ax.plot([-2.5, 2.5], [2.5, -2.5], color=ORANGE, lw=0.8, ls=':')
    ax.set_xlim(-2.6, 2.6); ax.set_ylim(-1.3, 2.8); ax.set_aspect('equal')
    ax.set_xlabel('x'); ax.set_ylabel(r'$\tau = ct$')
    ax.legend(fontsize=8, frameon=False, loc='upper center')
    ax.set_title('hyperbolic stereographic projection', fontsize=9)
    f.tight_layout()
    save('MNK-4-hyperboloid')



@fig('MKS-1-timeline')
def mks_timeline():
    f, ax = plt.subplots(figsize=(9.4, 3.4))
    ev = [(1795, 'metric system\n(France)'), (1832, 'Gauss: mm–mg–s\nmagnetic units'), (1874, 'BAAS: CGS'),
          (1889, 'prototype metre\nand kilogram'), (1901, 'Giorgi: MKS +\none electric unit'), (1935, 'IEC adopts\nMKS (Giorgi)'),
          (1954, 'CGPM: ampere\nas 4th unit (MKSA)'), (1960, 'SI: + kelvin,\ncandela'), (1971, 'SI: + mole'), (2019, 'SI from fixed\nconstants')]
    ax.axhline(0, color=INK, lw=1.5)
    for i, (y, t) in enumerate(ev):
        h = 1 if i % 2 == 0 else -1
        if y == 1971:
            h = 1.9
        ax.plot([y, y], [0, 0.55 * h], color=GREY, lw=0.8)
        ax.plot([y], [0], 'o', color=BLUE if y < 1900 else (GREEN if y < 1960 else RED))
        ax.text(y, 0.62 * h, f'{y}\n{t}', ha='center', va='bottom' if h > 0 else 'top', fontsize=7)
    ax.set_xlim(1780, 2035); ax.set_ylim(-1.7, 2.3); ax.axis('off')
    ax.set_title('from the metric system to MKS and the SI', fontsize=9)
    f.tight_layout()
    save('MKS-1-timeline')


@fig('MKS-2-units')
def mks_units():
    f, ax = plt.subplots(figsize=(8.4, 3.8))
    groups = [('energy', [('erg (CGS)', 1e-7), ('joule (MKS)', 1)]),
              ('force', [('dyne (CGS)', 1e-5), ('newton (MKS)', 1)]),
              ('voltage', [('abvolt (EMU)', 1e-8), ('statvolt (ESU)', 299.792458), ('volt (MKS)', 1)]),
              ('resistance', [('abohm (EMU)', 1e-9), ('statohm (ESU)', 8.987551787e11), ('ohm (MKS)', 1)])]
    y = 0; ticks = []; labels = []
    for g, items in groups:
        for name, val in items:
            ax.barh(y, np.log10(val), color=GREEN if 'MKS' in name else ORANGE, left=0)
            ax.text(np.log10(val) + (0.2 if val >= 1 else -0.2), y, f'{val:.3g}', va='center', ha='left' if val >= 1 else 'right', fontsize=7)
            ticks.append(y); labels.append(f'{g}: {name}')
            y += 1
        y += 0.6
    ax.set_yticks(ticks); ax.set_yticklabels(labels, fontsize=7.5)
    ax.axvline(0, color=INK, lw=1)
    ax.set_xlim(-11, 14); ax.set_xlabel('log10(size of the unit in the practical/MKS unit)')
    ax.set_title('CGS units are far from the practical ones; MKS units coincide with them', fontsize=9)
    f.tight_layout()
    save('MKS-2-units')



@fig('MDF-1-spreading')
def mdf_spreading():
    from scipy.special import erfc
    rng = np.random.default_rng(3)
    f, axs = plt.subplots(1, 2, figsize=(9.2, 3.8))
    ax = axs[0]
    cols = [BLUE, RED, GREEN, ORANGE, INK]
    for k in range(5):
        st = rng.normal(0, 1, size=(2000, 2))
        path = np.cumsum(st, axis=0)
        ax.plot(path[:, 0], path[:, 1], color=cols[k], lw=0.5, alpha=0.8)
        ax.plot([0], [0], 'ko', ms=3)
    th = np.linspace(0, 2 * np.pi, 200)
    rr = np.sqrt(2 * 2000)
    ax.plot(rr * np.cos(th), rr * np.sin(th), color=GREY, ls='--', lw=1)
    ax.text(rr * 0.72, rr * 0.75, r'$\sqrt{\langle r^2\rangle}=\sqrt{2N}\,\ell$', fontsize=8, color=GREY)
    ax.set_aspect('equal'); ax.set_xticks([]); ax.set_yticks([])
    ax.set_title('five molecules, 2000 random steps each', fontsize=9)
    ax = axs[1]
    x = np.linspace(-6, 6, 400)
    for t, col in ((0.01, INK), (0.25, BLUE), (1, GREEN), (4, ORANGE)):
        c = 0.5 * erfc(x / (2 * np.sqrt(t)))
        ax.plot(x, c, color=col, lw=2, label=f'Dt = {t:g}')
    ax.set_xlabel('position x (arbitrary units)'); ax.set_ylabel('concentration / initial')
    ax.legend(fontsize=7.5, frameon=False)
    ax.set_title(r'removing a partition: $c=\frac{c_0}{2}\,\mathrm{erfc}(x/2\sqrt{Dt})$', fontsize=9)
    f.tight_layout()
    save('MDF-1-spreading')


@fig('MDF-2-msd')
def mdf_msd():
    rng = np.random.default_rng(7)
    f, ax = plt.subplots(figsize=(7.0, 3.4))
    N, T = 2000, 400
    st = rng.choice([-1.0, 1.0], size=(N, T))
    x = np.cumsum(st, axis=1)
    t = np.arange(1, T + 1)
    ax.plot(t, (x ** 2).mean(axis=0), color=BLUE, lw=2, label='simulation: mean of x² over 2000 walkers')
    ax.plot(t, t, color=RED, ls='--', lw=1.5, label=r'$\langle x^2\rangle = 2Dt$ with $D=\ell^2/2\tau$')
    for i in range(3):
        ax.plot(t, x[i] ** 2, color=GREY, lw=0.6, alpha=0.7)
    ax.set_xlabel(r'time (steps $\tau$)'); ax.set_ylabel(r'$x^2$ (in $\ell^2$)')
    ax.legend(fontsize=8, frameon=False, loc='upper left'); ax.set_ylim(0, 1200)
    ax.set_title('mean-square displacement grows linearly in time (grey: three single walkers)', fontsize=9)
    f.tight_layout()
    save('MDF-2-msd')


@fig('MDF-3-counter')
def mdf_counter():
    f, ax = plt.subplots(figsize=(7.0, 3.4))
    x = np.linspace(0, 1, 50)
    PA = 0.8 - 0.6 * x; PB = 1 - PA
    ax.plot(x, PA, color=BLUE, lw=2.2, label=r'$P_A$'); ax.plot(x, PB, color=RED, lw=2.2, label=r'$P_B$')
    ax.plot(x, PA + PB, color=INK, lw=1.2, ls='--', label='total pressure (constant)')
    ax.annotate('', xy=(0.75, 0.45), xytext=(0.35, 0.45), arrowprops=dict(arrowstyle='->', color=BLUE, lw=2))
    ax.text(0.45, 0.48, r'$N_A$', color=BLUE)
    ax.annotate('', xy=(0.35, 0.3), xytext=(0.75, 0.3), arrowprops=dict(arrowstyle='->', color=RED, lw=2))
    ax.text(0.5, 0.23, r'$N_B=-N_A$', color=RED)
    ax.set_xlabel(r'position $(x-x_1)/(x_2-x_1)$'); ax.set_ylabel('partial pressure / total')
    ax.legend(fontsize=8, frameon=False, loc='upper right'); ax.set_ylim(0, 1.15)
    ax.set_title('equimolar counter-diffusion: straight-line partial pressures', fontsize=9)
    f.tight_layout()
    save('MDF-3-counter')



@fig('MOM-1-lever')
def mom_lever():
    f, ax = plt.subplots(figsize=(7.4, 3.0))
    ax.plot([-1.3, 3.3], [0, 0], color=INK, lw=4)
    ax.add_patch(Polygon([[0, 0], [-0.25, -0.5], [0.25, -0.5]], color=GREY))
    ax.add_patch(Rectangle((-1.2, 0.03), 0.4, 0.6, color=BLUE)); ax.text(-1.0, 0.75, '3 kg', ha='center', fontsize=9)
    ax.add_patch(Rectangle((2.85, 0.03), 0.3, 0.25, color=RED)); ax.text(3.0, 0.4, '1 kg', ha='center', fontsize=9)
    ax.annotate('', xy=(-1.0, -0.2), xytext=(0, -0.2), arrowprops=dict(arrowstyle='<->', color=BLUE))
    ax.text(-0.5, -0.4, '1 m', ha='center', fontsize=9, color=BLUE)
    ax.annotate('', xy=(3.0, -0.2), xytext=(0, -0.2), arrowprops=dict(arrowstyle='<->', color=RED))
    ax.text(1.5, -0.4, '3 m', ha='center', fontsize=9, color=RED)
    ax.text(1.0, 0.9, '3 kg × 1 m = 1 kg × 3 m : equal moments, balance', ha='center', fontsize=9)
    ax.set_xlim(-1.6, 3.6); ax.set_ylim(-0.7, 1.15); ax.set_aspect('equal'); ax.axis('off')
    save('MOM-1-lever')


@fig('MOM-2-multipoles')
def mom_multipoles():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.8))
    ax = axs[0]
    r = np.logspace(0, 2, 200)
    for n, col, lab in ((1, BLUE, 'monopole  ~ 1/r'), (2, GREEN, 'dipole  ~ 1/r²'), (3, RED, 'quadrupole  ~ 1/r³')):
        ax.plot(r, r ** (-n), color=col, lw=2, label=lab)
    ax.set_xscale('log'); ax.set_yscale('log'); ax.set_xlabel('distance r / size of the source'); ax.set_ylabel('potential (arbitrary)')
    ax.legend(fontsize=8, frameon=False); ax.set_title('far away, the lowest non-zero moment wins', fontsize=9)
    ax = axs[1]
    X, Y = np.meshgrid(np.linspace(-3, 3, 300), np.linspace(-3, 3, 300))
    V = 1 / np.hypot(X, Y - 0.5) - 1 / np.hypot(X, Y + 0.5)
    ax.contour(X, Y, V, levels=np.linspace(-2, 2, 21), cmap='coolwarm', linewidths=0.8)
    ax.plot([0], [0.5], 'o', color=RED); ax.plot([0], [-0.5], 'o', color=BLUE)
    ax.text(0.15, 0.55, '+q', fontsize=9); ax.text(0.15, -0.65, '−q', fontsize=9)
    ax.set_aspect('equal'); ax.set_xticks([]); ax.set_yticks([])
    ax.set_title('equipotentials of a dipole p = q d', fontsize=9)
    f.tight_layout()
    save('MOM-2-multipoles')


@fig('MOM-3-earth')
def mom_earth():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.6))
    ax = axs[0]
    x = np.linspace(0, 1, 400)
    ax.plot(x, np.full_like(x, 5.51), color=GREY, lw=2, label='uniform')
    ax.plot(x, np.where(x < 0.546, 10.9, 4.45), color=ORANGE, lw=2, label='core + uniform mantle')
    prem = np.where(x < 0.19, 13.0 - 0.9 * (x / 0.19) ** 2, np.where(x < 0.546, 12.1 - 2.2 * ((x - 0.19) / 0.356), 5.6 - 2.3 * (x - 0.546) / 0.454))
    ax.plot(x, prem, color=BLUE, lw=2, label='seismic model (approx.)')
    ax.set_xlabel('r / R_Earth'); ax.set_ylabel('density (g/cm³)'); ax.legend(fontsize=7.5, frameon=False)
    ax.set_title('three density profiles, same total mass', fontsize=9)
    ax = axs[1]
    vals = [0.4, 0.3464, 0.3307]; labs = ['uniform', 'core + uniform\nmantle', 'measured\n(precession)']
    ax.bar(range(3), vals, color=[GREY, ORANGE, BLUE])
    for i, v in enumerate(vals):
        ax.text(i, v + 0.004, f'{v:.4f}', ha='center', fontsize=8)
    ax.set_xticks(range(3)); ax.set_xticklabels(labs, fontsize=8); ax.set_ylim(0.3, 0.42)
    ax.set_ylabel(r'$C/MR^2$'); ax.set_title('moment of inertia factor of the Earth', fontsize=9)
    f.tight_layout()
    save('MOM-3-earth')



def _mcs_sweep(S, beta, rng, mask):
    for m in mask:
        nb = np.roll(S, 1, 0) + np.roll(S, -1, 0) + np.roll(S, 1, 1) + np.roll(S, -1, 1)
        dE = 2 * S * nb
        acc = (rng.random(S.shape) < np.exp(-beta * dE)) & m
        S[acc] *= -1
    return S


def _mcs_masks(L):
    ii, jj = np.indices((L, L))
    return [((ii + jj) % 2 == 0), ((ii + jj) % 2 == 1)]


@fig('MCS-1-snapshots')
def mcs_snapshots():
    rng = np.random.default_rng(11)
    L = 96
    mask = _mcs_masks(L)
    f, axs = plt.subplots(1, 3, figsize=(9.0, 3.3))
    for ax, T in zip(axs, (1.8, 2.27, 3.2)):
        S = rng.choice([-1, 1], size=(L, L))
        for _ in range(600):
            _mcs_sweep(S, 1 / T, rng, mask)
        ax.imshow(S, cmap='coolwarm', interpolation='nearest')
        ax.set_xticks([]); ax.set_yticks([])
        ax.set_title(f'T = {T} J/k' + ('  (≈ T_c)' if T == 2.27 else ''), fontsize=9)
    f.suptitle('Metropolis single-spin-flip, 96×96 Ising lattice, 600 sweeps from a random start', fontsize=9)
    f.tight_layout()
    save('MCS-1-snapshots')


@fig('MCS-2-magnetization')
def mcs_magnetization():
    rng = np.random.default_rng(5)
    L = 32
    mask = _mcs_masks(L)
    Ts = np.linspace(1.2, 3.6, 17)
    mm = []
    for T in Ts:
        S = np.ones((L, L), dtype=int)
        acc = []
        for k in range(1500):
            _mcs_sweep(S, 1 / T, rng, mask)
            if k > 300:
                acc.append(abs(S.mean()))
        mm.append(np.mean(acc))
    f, ax = plt.subplots(figsize=(7.0, 3.5))
    Tf = np.linspace(1.0, 3.6, 400)
    Tc = 2 / np.log(1 + np.sqrt(2))
    Mex = np.where(Tf < Tc, np.clip(1 - np.sinh(2 / Tf) ** -4, 0, None) ** 0.125, 0)
    ax.plot(Tf, Mex, color=INK, lw=2, label='Onsager–Yang exact (infinite lattice)')
    ax.plot(Ts, mm, 'o', color=RED, label='Monte Carlo, 32×32')
    ax.axvline(Tc, color=GREY, ls=':'); ax.text(Tc + 0.03, 0.9, r'$T_c=2/\ln(1+\sqrt{2})\approx2.269$', fontsize=8)
    ax.axvline(4, color=ORANGE, ls='--'); ax.text(3.45, 0.55, 'mean field: 4', fontsize=8, color=ORANGE)
    ax.set_xlim(1, 4.2); ax.set_xlabel('temperature (J/k)'); ax.set_ylabel('|magnetization| per spin')
    ax.legend(fontsize=8, frameon=False, loc='lower left')
    ax.set_title('2D Ising model: simulation against the exact solution', fontsize=9)
    f.tight_layout()
    save('MCS-2-magnetization')



@fig('MPS-1-spinecho')
def mps_spinecho():
    f, ax = plt.subplots(figsize=(8.6, 4.2))
    t = np.linspace(0, 10, 2000)
    rows = [('RF', 4), ('slice select', 3), ('phase encode', 2), ('readout', 1), ('signal', 0)]
    for name, y in rows:
        ax.plot([0, 10], [y, y], color=GREY, lw=0.6); ax.text(-0.2, y, name, ha='right', va='center', fontsize=8)
    def pulse(c, w, h, y, col):
        tt = np.linspace(c - w, c + w, 200)
        ax.plot(tt, y + h * np.sinc((tt - c) / w * 3), color=col, lw=1.6)
    pulse(1.0, 0.35, 0.45, 4, BLUE); ax.text(1.0, 4.55, '90°', ha='center', fontsize=8)
    pulse(4.0, 0.35, 0.7, 4, RED); ax.text(4.0, 4.8, '180°', ha='center', fontsize=8)
    for c in (1.0, 4.0):
        ax.add_patch(Rectangle((c - 0.4, 3), 0.8, 0.3, color=GREEN, alpha=0.6))
    ax.add_patch(Rectangle((1.45, 2.7), 0.3, -0.25, color=GREEN, alpha=0.6))
    for k in np.linspace(-0.3, 0.3, 7):
        ax.plot([2.0, 2.0, 2.8, 2.8], [2, 2 + k, 2 + k, 2], color=ORANGE, lw=0.8)
    ax.add_patch(Rectangle((2.0, 1), 0.8, 0.25, color=GREEN, alpha=0.6))
    ax.add_patch(Rectangle((6.0, 1), 2.0, 0.25, color=GREEN, alpha=0.6))
    tt = np.linspace(6.0, 8.0, 400)
    ax.plot(tt, 0.4 * np.exp(-((tt - 7) / 0.35) ** 2) * np.cos(40 * (tt - 7)), color=INK, lw=1)
    ax.annotate('', xy=(7.0, -0.65), xytext=(1.0, -0.65), arrowprops=dict(arrowstyle='<->', color=INK))
    ax.text(4.0, -0.85, 'TE', ha='center', fontsize=9)
    ax.annotate('', xy=(4.0, -0.4), xytext=(1.0, -0.4), arrowprops=dict(arrowstyle='<->', color=GREY))
    ax.text(2.5, -0.33, 'TE/2', ha='center', fontsize=8, color=GREY)
    ax.set_xlim(-2.2, 10); ax.set_ylim(-1.1, 5.2); ax.axis('off')
    ax.set_title('spin-echo sequence: timing of RF pulses, gradients and the echo', fontsize=9)
    save('MPS-1-spinecho')


@fig('MPS-2-contrast')
def mps_contrast():
    tissues = [('white matter', 600, 80, 0.69, BLUE), ('grey matter', 950, 100, 0.80, GREEN), ('CSF', 4000, 2000, 1.0, RED)]
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.5))
    TR = np.linspace(0, 6000, 400)
    for name, T1, T2, PD, col in tissues:
        axs[0].plot(TR, PD * (1 - np.exp(-TR / T1)), color=col, lw=2, label=name)
    axs[0].axvline(500, color=GREY, ls=':'); axs[0].text(520, 0.05, 'short TR:\nT1 weighting', fontsize=7)
    axs[0].set_xlabel('repetition time TR (ms)'); axs[0].set_ylabel('available longitudinal magnetisation')
    axs[0].legend(fontsize=8, frameon=False); axs[0].set_title('T1 recovery (1.5 T)', fontsize=9)
    TE = np.linspace(0, 300, 400)
    for name, T1, T2, PD, col in tissues:
        axs[1].plot(TE, PD * np.exp(-TE / T2), color=col, lw=2, label=name)
    axs[1].axvline(100, color=GREY, ls=':'); axs[1].text(105, 0.9, 'long TE:\nT2 weighting', fontsize=7)
    axs[1].set_xlabel('echo time TE (ms), long TR'); axs[1].set_ylabel('signal')
    axs[1].set_title('T2 decay: CSF bright at long TE', fontsize=9)
    f.tight_layout()
    save('MPS-2-contrast')


@fig('MPS-3-inversion')
def mps_inversion():
    f, ax = plt.subplots(figsize=(7.4, 3.5))
    TI = np.linspace(0, 4500, 600)
    for name, T1, col in (('fat', 260, ORANGE), ('white matter', 600, BLUE), ('CSF', 3600, RED)):
        ax.plot(TI, 1 - 2 * np.exp(-TI / T1), color=col, lw=2, label=f'{name} (T1 = {T1} ms)')
        ax.plot([T1 * np.log(2)], [0], 'o', color=col)
    ax.axhline(0, color=INK, lw=0.8)
    ax.text(180, -0.25, 'STIR\n≈180 ms', fontsize=7, color=ORANGE)
    ax.text(2550, 0.1, 'FLAIR ≈2500 ms', fontsize=7, color=RED)
    ax.set_xlabel('inversion time TI (ms)'); ax.set_ylabel(r'$M_z/M_0$')
    ax.legend(fontsize=7.5, frameon=False, loc='lower right')
    ax.set_title(r'inversion recovery: $M_z=M_0(1-2e^{-TI/T_1})$ vanishes at $TI=T_1\ln 2$', fontsize=9)
    f.tight_layout()
    save('MPS-3-inversion')


@fig('MPS-4-diffusion')
def mps_diffusion():
    f, ax = plt.subplots(figsize=(7.0, 3.4))
    b = np.linspace(0, 3000, 300)
    for name, D, col in (('free water, 37 °C', 3.0e-3, RED), ('normal brain', 0.8e-3, BLUE), ('acute stroke', 0.4e-3, INK)):
        ax.plot(b, np.exp(-b * D), color=col, lw=2, label=f'{name}: ADC = {D * 1e3:g}×10⁻³ mm²/s')
    ax.axvline(1000, color=GREY, ls=':'); ax.text(1020, 0.9, 'clinical b = 1000', fontsize=8)
    ax.set_xlabel('b-value (s/mm²)'); ax.set_ylabel(r'$S/S_0=e^{-bD}$'); ax.legend(fontsize=7.5, frameon=False)
    ax.set_title('diffusion weighting: restricted water stays bright', fontsize=9)
    f.tight_layout()
    save('MPS-4-diffusion')



@fig('NPH-1-intuitions')
def nph_intuitions():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.8))
    ax = axs[0]
    ax.add_patch(Rectangle((-1.0, -2.0), 1.0, 2.0, color=GREY, alpha=0.5))
    x = np.linspace(0, 2.0, 200)
    ax.plot(x, -0.5 * x ** 2, color=BLUE, lw=2, label='real: parabola')
    ax.plot([0, 1.2, 1.2], [0, 0, -2.0], color=RED, lw=2, ls='--', label='"impetus" intuition')
    ax.plot([0], [0], 'ko')
    ax.set_xlim(-1.1, 2.4); ax.set_ylim(-2.1, 0.4); ax.set_aspect('equal'); ax.axis('off')
    ax.legend(fontsize=8, frameon=False, loc='upper right'); ax.set_title('a ball rolling off a table', fontsize=9)
    ax = axs[1]
    th = np.linspace(np.pi, 1.5 * np.pi, 100)
    ax.plot(np.cos(th), np.sin(th) + 1, color=INK, lw=6, alpha=0.3)
    ex, ey = np.cos(1.5 * np.pi), np.sin(1.5 * np.pi) + 1
    ax.plot([ex, ex + 1.4], [ey, ey], color=BLUE, lw=2, label='real: straight line (Newton I)')
    tt = np.linspace(1.5 * np.pi, 1.85 * np.pi, 60)
    ax.plot(np.cos(tt), np.sin(tt) + 1, color=RED, lw=2, ls='--', label='"curvilinear impetus" answer')
    ax.text(-1.05, 1.05, 'curved tube', fontsize=8)
    ax.set_xlim(-1.2, 1.6); ax.set_ylim(-0.3, 1.3); ax.set_aspect('equal'); ax.axis('off')
    ax.legend(fontsize=8, frameon=False, loc='upper right'); ax.set_title('a ball leaving a curved tube (seen from above)', fontsize=9)
    f.tight_layout()
    save('NPH-1-intuitions')


@fig('NPH-2-coriolis')
def nph_coriolis():
    f, ax = plt.subplots(figsize=(7.0, 3.5))
    h = np.linspace(0, 200, 200)
    om, g = 7.292e-5, 9.81
    for lat, col in ((0, RED), (32, ORANGE), (50.9, BLUE), (70, GREEN)):
        t = np.sqrt(2 * h / g)
        ax.plot(h, 1000 * om * g * t ** 3 * np.cos(np.radians(lat)) / 3, color=col, lw=2, label=f'latitude {lat}°')
    ax.errorbar([158.5], [28.4], yerr=[4.0], fmt='o', color=INK, capsize=4, label='Reich 1831, Freiberg mine shaft')
    ax.axhline(0, color=GREY, ls=':'); ax.text(5, 1.5, '"straight down"', fontsize=8, color=GREY)
    ax.set_xlabel('drop height (m)'); ax.set_ylabel('eastward deflection (mm)')
    ax.legend(fontsize=7.5, frameon=False, loc='upper left')
    ax.set_title(r'a dropped stone lands east of the plumb line: $\Delta x=\frac{1}{3}\omega g t^3\cos\lambda$', fontsize=9)
    f.tight_layout()
    save('NPH-2-coriolis')


@fig('NPH-3-falling')
def nph_falling():
    f, ax = plt.subplots(figsize=(7.4, 3.4))
    data = [(1687, 1e-3, 'Newton, pendulums'), (1832, 2e-5, 'Bessel'), (1922, 5e-9, 'Eötvös'), (1964, 1e-11, 'Roll, Krotkov, Dicke'),
            (1972, 1e-12, 'Braginsky, Panov'), (2008, 2e-13, 'Eöt-Wash'), (2022, 3e-15, 'MICROSCOPE (satellite)')]
    ys = [d[1] for d in data]; xs = [d[0] for d in data]
    ax.semilogy(xs, ys, 'o-', color=BLUE)
    for x, y, lab in data:
        ax.text(x + 3, y * 1.6, lab, fontsize=7)
    ax.axhline(0.3, color=RED, ls='--'); ax.text(1700, 0.45, 'Aristotle: heavier falls faster (difference of order 1)', fontsize=8, color=RED)
    ax.set_xlabel('year'); ax.set_ylabel('bound on |Δa|/a between materials'); ax.set_ylim(1e-16, 3)
    ax.set_title('do all bodies fall alike? tests of the universality of free fall', fontsize=9)
    f.tight_layout()
    save('NPH-3-falling')



@fig('NFF-1-terms')
def nff_terms():
    f, ax = plt.subplots(figsize=(7.2, 3.8))
    x = np.logspace(-1.3, 1.3, 400)
    ax.loglog(x, 1 / x ** 3, color=BLUE, lw=2, label=r'$1/(kr)^3$  quasi-static (electrostatic) term')
    ax.loglog(x, 1 / x ** 2, color=GREEN, lw=2, label=r'$1/(kr)^2$  induction term')
    ax.loglog(x, 1 / x, color=RED, lw=2, label=r'$1/(kr)$  radiation term')
    ax.axvline(1, color=GREY, ls='--')
    ax.axvspan(x[0], 1, color=BLUE, alpha=0.06); ax.axvspan(1, x[-1], color=RED, alpha=0.06)
    ax.text(0.08, 0.02, 'reactive near field', fontsize=9, color=BLUE)
    ax.text(2.2, 0.02, 'far field', fontsize=9, color=RED)
    ax.text(1.06, 3000, r'$r=\lambda/2\pi$', fontsize=9)
    ax.set_xlabel(r'$kr=2\pi r/\lambda$'); ax.set_ylabel('relative magnitude of the term')
    ax.legend(fontsize=8, frameon=False, loc='upper right')
    ax.set_title('the three terms in the field of an oscillating dipole are equal at kr = 1', fontsize=9)
    f.tight_layout()
    save('NFF-1-terms')


@fig('NFF-2-impedance')
def nff_impedance():
    f, ax = plt.subplots(figsize=(7.2, 4.0))
    eta = 376.73
    rl = np.logspace(-2.5, 1, 500)
    x = 2 * np.pi * rl
    zE = eta * np.sqrt((x ** 4 - x ** 2 + 1) / (x ** 4 + x ** 2))
    zM = eta ** 2 / zE
    ax.loglog(rl, zE, color=BLUE, lw=2, label='short rod (electric dipole): high, capacitive')
    ax.loglog(rl, zM, color=RED, lw=2, label='small loop (magnetic dipole): low, inductive')
    ax.loglog(rl, 60 / rl, color=BLUE, ls=':', lw=1)
    ax.loglog(rl, 2370 * rl, color=RED, ls=':', lw=1)
    ax.axhline(eta, color=INK, ls='--', lw=1); ax.text(0.004, eta * 1.15, r'$Z_0\approx377\ \Omega$', fontsize=9)
    ax.text(0.004, 60 / 0.004 * 0.35, r'$60\ \Omega\cdot\lambda/r$', fontsize=8, color=BLUE)
    ax.text(0.004, 2370 * 0.004 * 1.6, r'$2370\ \Omega\cdot r/\lambda$', fontsize=8, color=RED)
    ax.axvline(1 / (2 * np.pi), color=GREY, ls='--', lw=1)
    ax.set_xlabel(r'$r/\lambda$'); ax.set_ylabel(r'wave impedance $|E/H|$ ($\Omega$)')
    ax.set_ylim(3, 3e4); ax.legend(fontsize=8, frameon=False, loc='upper right')
    ax.set_title('wave impedance near a dipole tends to that of free space far away', fontsize=9)
    f.tight_layout()
    save('NFF-2-impedance')


@fig('NFF-3-aperture')
def nff_aperture():
    f, ax = plt.subplots(figsize=(7.2, 3.6))
    z = np.logspace(-2.2, 1.2, 4000)
    I = 4 * np.sin(np.pi / (8 * z)) ** 2
    ax.loglog(z, I, color=BLUE, lw=1.2, label='on-axis intensity behind a circular aperture of diameter D')
    ax.loglog(z, (np.pi / (8 * z)) ** 2 * 4, color=RED, ls='--', lw=1.5, label=r'far-field law $\propto 1/z^2$')
    ax.axvline(2, color=INK, ls=':', lw=1); ax.text(2.1, 4.5, r'$2D^2/\lambda$', fontsize=9)
    ax.axvspan(z[0], 2, color=GREEN, alpha=0.07)
    ax.text(0.01, 3e-2, 'Fresnel region:\nintensity oscillates', fontsize=8, color=GREEN)
    ax.text(3, 0.5, 'Fraunhofer\nregion', fontsize=8, color=RED)
    ax.set_xlabel(r'distance $z$ in units of $D^2/\lambda$'); ax.set_ylabel(r'$I/I_0$')
    ax.set_ylim(1e-4, 10); ax.legend(fontsize=7.5, frameon=False, loc='lower left')
    ax.set_title(r'$I(z)=4I_0\sin^2(\pi D^2/8\lambda z)$: the last maximum is at $D^2/4\lambda$; beyond $2D^2/\lambda$ the $1/z^2$ law holds', fontsize=9)
    f.tight_layout()
    save('NFF-3-aperture')


@fig('NFF-4-fieldlines')
def nff_fieldlines():
    f, ax = plt.subplots(figsize=(6.4, 5.2))
    n = 500
    X, Z = np.meshgrid(np.linspace(-12, 12, n), np.linspace(-10, 10, n))
    R = np.hypot(X, Z) + 1e-9
    s2 = (X / R) ** 2
    Q = s2 * (np.cos(R) - np.sin(R) / R)
    Q[R < 0.4] = np.nan
    ax.contour(X, Z, Q, levels=np.linspace(-0.9, 0.9, 16), colors=BLUE, linewidths=0.8)
    ax.add_patch(Rectangle((-0.12, -0.6), 0.24, 1.2, color=INK))
    th = np.linspace(0, 2 * np.pi, 200)
    ax.plot(np.cos(th), np.sin(th), color=RED, ls='--', lw=1)
    ax.text(1.0, 0.9, r'$kr=1$', color=RED, fontsize=9)
    ax.set_aspect('equal'); ax.set_xlabel(r'$kx$'); ax.set_ylabel(r'$kz$ (dipole axis)')
    ax.set_title('electric field lines of an oscillating dipole (snapshot): near the source the lines\nend on the charges; beyond about one wavelength closed loops detach and travel outward', fontsize=8.5)
    f.tight_layout()
    save('NFF-4-fieldlines')



@fig('NIM-1-refraction')
def nim_refraction():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 4.0))
    th1 = np.radians(40)
    for ax, n2, title in ((axs[0], 1.5, 'ordinary medium, n = +1.5'), (axs[1], -1.5, 'negative-index medium, n = -1.5')):
        ax.axhspan(-2, 0, color=(BLUE if n2 > 0 else RED), alpha=0.08)
        ax.axhline(0, color=INK, lw=1); ax.plot([0, 0], [-2, 2], color=GREY, ls=':', lw=1)
        ax.annotate('', xy=(0, 0), xytext=(-1.6 * np.sin(th1), 1.6 * np.cos(th1)), arrowprops=dict(arrowstyle='->', color=INK, lw=2))
        th2 = np.arcsin(np.sin(th1) / n2)
        end = (1.8 * np.sin(th2), -1.8 * np.cos(th2))
        ax.annotate('', xy=end, xytext=(0, 0), arrowprops=dict(arrowstyle='->', color=(BLUE if n2 > 0 else RED), lw=2))
        mid = (0.9 * np.sin(th2), -0.9 * np.cos(th2))
        kdir = np.array([np.sin(th2), -np.cos(th2)]) * (1 if n2 > 0 else -1)
        ax.annotate('', xy=(mid[0] + 0.45 * kdir[0] + 0.25, mid[1] + 0.45 * kdir[1]), xytext=(mid[0] + 0.25, mid[1]),
                    arrowprops=dict(arrowstyle='->', color=GREEN, lw=1.5))
        ax.text(mid[0] + 0.45 * kdir[0] + 0.3, mid[1] + 0.45 * kdir[1], 'k', color=GREEN, fontsize=10)
        ax.text(end[0] + 0.05, end[1], 'S (energy)', fontsize=8)
        ax.text(-1.9, 1.75, 'air, n = 1', fontsize=8)
        ax.set_xlim(-2, 2); ax.set_ylim(-2, 2); ax.set_aspect('equal'); ax.axis('off'); ax.set_title(title, fontsize=9)
    f.tight_layout()
    save('NIM-1-refraction')


@fig('NIM-2-epsmu')
def nim_epsmu():
    f, ax = plt.subplots(figsize=(7.4, 4.0))
    fr = np.linspace(8, 15, 800)
    fp, f0, F, g = 13.5, 10.0, 0.4, 0.03
    eps = 1 - fp ** 2 / fr ** 2
    mu = (1 - F * fr ** 2 / (fr ** 2 - f0 ** 2 + 1j * g * fr)).real
    fm = f0 / np.sqrt(1 - F)
    ax.plot(fr, eps, color=BLUE, lw=2, label=r'$\varepsilon_{\rm eff}=1-f_p^2/f^2$: wire array (Drude)')
    ax.plot(fr, mu, color=RED, lw=2, label=r'$\mu_{\rm eff}=1-Ff^2/(f^2-f_0^2)$: split rings')
    ax.axhline(0, color=INK, lw=0.8)
    ax.axvspan(f0, min(fm, fp), color=GREEN, alpha=0.12)
    ax.text(f0 + 0.1, 3.6, 'both negative:\nnegative index', fontsize=8, color=GREEN)
    for x, lab in ((f0, r'$f_0$'), (fm, r'$f_{\rm m}$'), (fp, r'$f_p$')):
        ax.axvline(x, color=GREY, ls=':'); ax.text(x + 0.05, 4.4, lab, fontsize=9)
    ax.set_ylim(-6, 5); ax.set_xlabel('frequency (GHz)'); ax.set_ylabel('relative value')
    ax.legend(fontsize=8, frameon=False, loc='lower right')
    ax.set_title('effective permittivity and permeability of a wire + split-ring metamaterial (model)', fontsize=9)
    f.tight_layout()
    save('NIM-2-epsmu')


@fig('NIM-3-lens')
def nim_lens():
    f, ax = plt.subplots(figsize=(8.0, 3.6))
    d, a = 2.0, 0.8
    ax.add_patch(Rectangle((0, -1.6), d, 3.2, color=RED, alpha=0.12))
    ax.text(d / 2, 1.45, 'slab, n = -1', ha='center', fontsize=9, color=RED)
    for th in np.radians([-50, -30, -15, 15, 30, 50]):
        t = np.tan(th)
        y1 = a * t
        ax.plot([-a, 0], [0, y1], color=BLUE, lw=1)
        ax.plot([0, d], [y1, y1 - d * t], color=BLUE, lw=1)
        ax.plot([d, d + (2 * d - 2 * a) / 1 if False else d + 2 * (d - a)], [y1 - d * t, y1 - d * t + 2 * (d - a) * t], color=BLUE, lw=1)
    ax.plot([-a], [0], 'o', color=INK); ax.text(-a - 0.1, -0.3, 'source', fontsize=8, ha='center')
    ax.plot([a], [0], 'o', color=ORANGE); ax.text(a, -0.3, 'internal\nfocus', fontsize=7, ha='center')
    ax.plot([2 * d - a], [0], 'o', color=GREEN); ax.text(2 * d - a, -0.3, 'image', fontsize=8, ha='center')
    ax.annotate('', xy=(0, -1.3), xytext=(-a, -1.3), arrowprops=dict(arrowstyle='<->', color=GREY)); ax.text(-a / 2, -1.25, 'a', fontsize=9, ha='center')
    ax.annotate('', xy=(d, -1.5), xytext=(0, -1.5), arrowprops=dict(arrowstyle='<->', color=GREY)); ax.text(d / 2, -1.45, 'd', fontsize=9, ha='center')
    ax.annotate('', xy=(2 * d - a, -1.3), xytext=(d, -1.3), arrowprops=dict(arrowstyle='<->', color=GREY)); ax.text(d + (d - a) / 2, -1.25, 'd - a', fontsize=9, ha='center')
    ax.set_xlim(-1.2, 4.6); ax.set_ylim(-1.7, 1.7); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('Veselago flat lens: a slab with n = -1 focuses a point source twice, with no curved surface', fontsize=9)
    f.tight_layout()
    save('NIM-3-lens')


@fig('NIM-4-prism')
def nim_prism():
    f, axs = plt.subplots(1, 2, figsize=(9.2, 3.8), gridspec_kw=dict(width_ratios=[1.1, 1]))
    ax = axs[0]
    al = np.arctan(1 / 3)
    ax.add_patch(Polygon([[0, 0], [3, 0], [3, 1], [0, 0]], closed=True, color=GREY, alpha=0.4))
    ax.annotate('', xy=(1.5, 0.25), xytext=(1.5, -1.2), arrowprops=dict(arrowstyle='->', color=INK, lw=2))
    ax.text(1.55, -1.1, 'incident\nbeam', fontsize=8)
    p0 = np.array([1.5, 0.5])
    nrm = np.array([-np.sin(al), np.cos(al)])
    ax.plot([p0[0] - 1.2 * nrm[0], p0[0] + 1.6 * nrm[0]], [p0[1] - 1.2 * nrm[1], p0[1] + 1.6 * nrm[1]], color=GREY, ls=':')
    for ang, col, lab in ((np.radians(-61), RED, 'metamaterial: -61°'), (np.radians(27), BLUE, 'Teflon: +27°')):
        R = np.array([[np.cos(ang), np.sin(ang)], [-np.sin(ang), np.cos(ang)]])
        v = R @ nrm
        ax.annotate('', xy=p0 + 2.0 * v, xytext=p0, arrowprops=dict(arrowstyle='->', color=col, lw=2))
        ax.text(*(p0 + 2.1 * v), lab, fontsize=8, color=col)
    ax.text(2.0, 0.05, r'$\alpha=18.4°$', fontsize=8)
    ax.set_xlim(-0.6, 4.2); ax.set_ylim(-1.3, 2.7); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('Shelby, Smith & Schultz 2001: wedge experiment', fontsize=9)
    ax = axs[1]
    th = np.linspace(-90, 90, 500)
    ax.plot(th, np.exp(-((th + 61) / 9) ** 2), color=RED, lw=2, label='left-handed metamaterial')
    ax.plot(th, 0.8 * np.exp(-((th - 27) / 9) ** 2), color=BLUE, lw=2, label='Teflon (n = 1.4)')
    ax.axvline(0, color=GREY, ls=':')
    ax.set_xlabel('exit angle from the surface normal (degrees)'); ax.set_ylabel('detected power (schematic)')
    ax.legend(fontsize=8, frameon=False, loc='upper right'); ax.set_ylim(0, 1.3)
    ax.set_title(r'Snell: $n=\sin\theta/\sin\alpha$ gives $n=-2.7\pm0.1$', fontsize=9)
    f.tight_layout()
    save('NIM-4-prism')


@fig('NIM-5-perfectlens')
def nim_perfect():
    f, ax = plt.subplots(figsize=(7.4, 3.4))
    a, d, kap = 0.5, 1.0, 3.0
    z = np.linspace(0, 2 * d, 400)
    amp = np.where(z < a, np.exp(-kap * z), np.where(z < a + d, np.exp(-kap * a) * np.exp(kap * (z - a)), np.exp(-kap * a + kap * d) * np.exp(-kap * (z - a - d))))
    ax.semilogy(z, amp, color=RED, lw=2, label='with the n = -1 slab')
    ax.semilogy(z, np.exp(-kap * z), color=GREY, ls='--', lw=1.5, label='free space only')
    ax.axvspan(a, a + d, color=RED, alpha=0.1); ax.text(a + d / 2, 3, 'slab', ha='center', fontsize=9, color=RED)
    ax.plot([0], [1], 'o', color=INK); ax.plot([2 * d], [1], 'o', color=GREEN)
    ax.text(0.03, 1.4, 'object', fontsize=8); ax.text(2 * d - 0.15, 1.4, 'image', fontsize=8)
    ax.set_xlabel('distance z'); ax.set_ylabel('amplitude of one evanescent component'); ax.set_ylim(1e-3, 10)
    ax.legend(fontsize=8, frameon=False, loc='lower left')
    ax.set_title("Pendry's perfect lens: the slab amplifies the evanescent waves that carry sub-wavelength detail", fontsize=9)
    f.tight_layout()
    save('NIM-5-perfectlens')



@fig('NPO-1-rabi')
def npo_rabi():
    f, ax = plt.subplots(figsize=(7.2, 3.6))
    t = np.linspace(0, 4, 600)
    W = 1.0
    for D, col in ((0, BLUE), (1.5, GREEN), (4, RED)):
        Om = np.sqrt(4 * W ** 2 + D ** 2)
        ax.plot(t, 4 * W ** 2 / Om ** 2 * np.sin(Om * t * np.pi / 2) ** 2, color=col, lw=2,
                label=r'$|E_1-E_2|=%g\,|W_{12}|$' % D)
    ax.set_xlabel(r'time (units of $\pi\hbar/|W_{12}|$)'); ax.set_ylabel(r'$P_{2\leftarrow1}(t)$')
    ax.set_ylim(0, 1.15); ax.legend(fontsize=8, frameon=False, loc='upper right', ncol=3)
    ax.set_title('Rabi formula: full conversion only when the unperturbed levels are degenerate', fontsize=9)
    f.tight_layout()
    save('NPO-1-rabi')


@fig('NPO-2-bmixing')
def npo_bmixing():
    f, axs = plt.subplots(1, 2, figsize=(9.0, 3.4), sharey=True)
    for ax, x, title in ((axs[0], 0.769, r'$B^0_d$: $x_d=\Delta m_d\,\tau\approx0.77$'), (axs[1], 27.0, r'$B^0_s$: $x_s\approx27$')):
        t = np.linspace(0, 4, 2000)
        ax.plot(t, np.exp(-t) * (1 + np.cos(x * t)) / 2, color=BLUE, lw=1.6, label='unmixed')
        ax.plot(t, np.exp(-t) * (1 - np.cos(x * t)) / 2, color=RED, lw=1.6, label='mixed (antiparticle)')
        ax.set_xlabel(r'proper time $t/\tau$'); ax.set_title(title, fontsize=9)
    axs[0].set_ylabel('probability density (units of 1/τ)')
    axs[0].legend(fontsize=8, frameon=False, loc='upper right')
    f.suptitle(r'particle–antiparticle oscillation with decay: $\frac{1}{2}e^{-\Gamma t}(1\pm\cos\Delta m\,t)$', fontsize=10)
    f.tight_layout()
    save('NPO-2-bmixing')


@fig('NPO-3-neutrino')
def npo_neutrino():
    f, ax = plt.subplots(figsize=(7.4, 3.6))
    LE = np.logspace(0, 5, 2000)
    for dm2, s2, col, lab in ((7.5e-5, 0.85, BLUE, r'solar/reactor: $\Delta m^2=7.5\times10^{-5}$ eV$^2$, $\sin^22\theta=0.85$'),
                              (2.5e-3, 0.99, RED, r'atmospheric: $\Delta m^2=2.5\times10^{-3}$ eV$^2$, $\sin^22\theta\approx1$')):
        ax.semilogx(LE, 1 - s2 * np.sin(1.267 * dm2 * LE) ** 2, color=col, lw=1.4, label=lab)
    ax.set_xlabel('L/E (km/GeV)'); ax.set_ylabel('survival probability')
    ax.set_ylim(0, 1.25); ax.legend(fontsize=7.5, frameon=False, loc='upper left')
    ax.set_title(r'two-flavour survival probability $1-\sin^22\theta\,\sin^2(1.27\,\Delta m^2L/E)$', fontsize=9)
    f.tight_layout()
    save('NPO-3-neutrino')


@fig('NPO-4-kaon')
def npo_kaon():
    f, ax = plt.subplots(figsize=(7.4, 3.6))
    t = np.linspace(0, 20, 2000)
    x, r = 0.474, 1 / 570.0
    gS, gL = 1.0, r
    G = (gS + gL) / 2
    K0 = 0.25 * (np.exp(-gS * t) + np.exp(-gL * t) + 2 * np.exp(-G * t) * np.cos(x * t))
    K0b = 0.25 * (np.exp(-gS * t) + np.exp(-gL * t) - 2 * np.exp(-G * t) * np.cos(x * t))
    ax.plot(t, K0, color=BLUE, lw=2, label=r'$K^0$ (strangeness +1)')
    ax.plot(t, K0b, color=RED, lw=2, label=r'$\bar K^0$ (strangeness −1)')
    ax.axhline(0.25, color=GREY, ls=':'); ax.text(14, 0.27, r'pure $K_L$: $K^0$ and $\bar K^0$ each 1/4', fontsize=8, color=GREY)
    ax.set_xlabel(r'proper time $t/\tau_S$'); ax.set_ylabel('probability')
    ax.legend(fontsize=8, frameon=False, loc='upper right')
    ax.set_title(r'a beam born as pure $K^0$: strangeness oscillates while the $K_S$ part decays away', fontsize=9)
    f.tight_layout()
    save('NPO-4-kaon')



def _pmns(t12, t13, t23, d=0.0):
    c12, s12, c13, s13, c23, s23 = np.cos(t12), np.sin(t12), np.cos(t13), np.sin(t13), np.cos(t23), np.sin(t23)
    e = np.exp(1j * d)
    return np.array([[c12 * c13, s12 * c13, s13 / e],
                     [-s12 * c23 - c12 * s23 * s13 * e, c12 * c23 - s12 * s23 * s13 * e, s23 * c13],
                     [s12 * s23 - c12 * c23 * s13 * e, -c12 * s23 - s12 * c23 * s13 * e, c23 * c13]])


def _probs(a, LE):
    U = _pmns(np.arcsin(np.sqrt(0.307)), np.arcsin(np.sqrt(0.022)), np.arcsin(np.sqrt(0.55)))
    m2 = np.array([0, 7.5e-5, 2.5e-3])
    ph = np.exp(-1j * 2 * 1.267 * np.outer(LE, m2))
    amp = (np.conj(U[a])[None, :] * ph) @ U.T
    return np.abs(amp) ** 2


@fig('NOS-1-twoflavour')
def nos_two():
    f, ax = plt.subplots(figsize=(7.2, 3.4))
    x = np.linspace(0, 3, 600)
    s2 = 0.8
    ax.plot(x, 1 - s2 * np.sin(np.pi * x) ** 2, color=BLUE, lw=2, label='survival: same flavour')
    ax.plot(x, s2 * np.sin(np.pi * x) ** 2, color=RED, lw=2, label='appearance: other flavour')
    ax.axhline(s2, color=GREY, ls=':'); ax.text(2.55, s2 + 0.03, r'$\sin^2 2\theta$', fontsize=9)
    ax.set_xlabel(r'distance $L$ in units of the oscillation length $L_{\rm osc}=\pi E/(1.27\,\Delta m^2)$')
    ax.set_ylabel('probability'); ax.set_ylim(0, 1.2); ax.legend(fontsize=8, frameon=False, loc='upper right', ncol=2)
    ax.set_title(r'two-flavour vacuum oscillation: amplitude set by $\theta$, length set by $\Delta m^2$', fontsize=9)
    f.tight_layout()
    save('NOS-1-twoflavour')


@fig('NOS-2-threeflavour')
def nos_three():
    f, axs = plt.subplots(1, 2, figsize=(10.0, 3.6))
    for ax, a, LE, title in ((axs[0], 0, np.linspace(0, 35000, 3000), r'start as $\nu_e$: long range (slow "solar" oscillation)'),
                             (axs[1], 1, np.linspace(0, 1500, 1500), r'start as $\nu_\mu$: short range (fast "atmospheric" oscillation)')):
        P = _probs(a, LE)
        for b, col, lab in ((0, INK, r'$\nu_e$'), (1, BLUE, r'$\nu_\mu$'), (2, RED, r'$\nu_\tau$')):
            ax.plot(LE, P[:, b], color=col, lw=1.1, label=lab)
        ax.set_xlabel('L/E (km/GeV)'); ax.set_ylim(0, 1.05); ax.set_title(title, fontsize=9)
    axs[0].set_ylabel('probability'); axs[0].legend(fontsize=8, frameon=False, loc='upper center')
    f.suptitle(r'three-flavour vacuum oscillation ($\sin^2\theta_{12}=0.307$, $\sin^2\theta_{13}=0.022$, $\sin^2\theta_{23}=0.55$, $\delta=0$, normal ordering)', fontsize=9)
    f.tight_layout()
    save('NOS-2-threeflavour')


@fig('NOS-3-pendulums')
def nos_pendulums():
    f, ax = plt.subplots(figsize=(7.4, 3.4))
    t = np.linspace(0, 60, 4000)
    w1, w2 = 1.0, 1.1
    xa = 0.5 * (np.cos(w1 * t) + np.cos(w2 * t))
    xb = 0.5 * (np.cos(w1 * t) - np.cos(w2 * t))
    ax.plot(t, xa + 1.3, color=BLUE, lw=1, label='pendulum a (started)')
    ax.plot(t, xb - 1.3, color=RED, lw=1, label='pendulum b (at rest at t = 0)')
    ax.plot(t, np.abs(np.cos((w2 - w1) * t / 2)) + 1.3, color=BLUE, ls='--', lw=0.8)
    ax.plot(t, np.abs(np.sin((w2 - w1) * t / 2)) - 1.3, color=RED, ls='--', lw=0.8)
    ax.set_yticks([]); ax.set_xlabel(r'time ($1/\omega_1$)')
    ax.legend(fontsize=8, frameon=False, loc='upper right', ncol=2); ax.set_ylim(-2.6, 2.9)
    ax.set_title('classical analogue: two weakly coupled pendulums trade their energy back and forth', fontsize=9)
    f.tight_layout()
    save('NOS-3-pendulums')


@fig('NOS-4-solar')
def nos_solar():
    f, ax = plt.subplots(figsize=(7.4, 3.6))
    E = np.logspace(-1, 1.3, 400)
    s2, dm2, V = 0.307, 7.5e-5, 7.6e-12
    c2 = 1 - 2 * s2; sn2 = 2 * np.sqrt(s2 * (1 - s2))
    A = 2 * E * 1e6 * V
    c2m = (dm2 * c2 - A) / np.sqrt((dm2 * c2 - A) ** 2 + (dm2 * sn2) ** 2)
    P = 0.5 + 0.5 * c2 * c2m
    ax.semilogx(E, P, color=BLUE, lw=2, label='MSW, adiabatic, produced at the solar centre')
    ax.axhline(1 - 0.5 * sn2 ** 2, color=GREEN, ls='--', lw=1.5, label=r'vacuum, averaged: $1-\frac{1}{2}\sin^22\theta_{12}$')
    ax.axhline(s2, color=GREY, ls=':', lw=1); ax.text(0.5, s2 + 0.02, r'$\sin^2\theta_{12}$', fontsize=8, color=GREY)
    ax.errorbar([10], [0.301], yerr=[0.033], fmt='o', color=RED, capsize=4, label=r'SNO: $\phi_{CC}/\phi_{NC}=0.301\pm0.033$')
    ax.axvline(1.9, color=GREY, ls=':'); ax.text(2.0, 0.85, 'resonance\n~2 MeV', fontsize=8)
    ax.set_xlabel('neutrino energy (MeV)'); ax.set_ylabel(r'$P(\nu_e\to\nu_e)$'); ax.set_ylim(0, 1)
    ax.legend(fontsize=7.5, frameon=False, loc='lower left')
    ax.set_title('solar electron-neutrino survival: vacuum-like at low energy, matter-dominated at high energy', fontsize=9)
    f.tight_layout()
    save('NOS-4-solar')


@fig('NOS-5-zenith')
def nos_zenith():
    f, ax = plt.subplots(figsize=(7.4, 3.6))
    R, h = 6371.0, 15.0
    cz = np.linspace(-1, 1, 300)
    L = np.sqrt((R + h) ** 2 - R ** 2 * (1 - cz ** 2)) - R * cz
    E = np.linspace(1.5, 10, 400)
    w = E ** -1.7
    P = (w[None, :] * (1 - np.sin(1.267 * 2.5e-3 * L[:, None] / E[None, :]) ** 2)).sum(1) / w.sum()
    ax.plot(cz, P, color=BLUE, lw=2, label=r'$\nu_\mu$ survival, $\Delta m^2=2.5\times10^{-3}$ eV$^2$, $\sin^22\theta=1$, E = 1.5–10 GeV')
    ax.axhline(1, color=GREY, ls='--', label='no oscillation')
    ax.text(-0.95, 0.12, 'up-going: crossed the Earth\n(L up to 12,700 km)', fontsize=8)
    ax.text(0.35, 0.82, 'down-going: from the sky above\n(L ~ 15–500 km)', fontsize=8)
    ax.set_xlabel(r'cos(zenith angle)  (−1 = from below, +1 = from above)'); ax.set_ylabel('flux / no-oscillation flux')
    ax.set_ylim(0, 1.25); ax.legend(fontsize=7.5, frameon=False, loc='upper left')
    ax.set_title('Super-Kamiokande 1998: multi-GeV muon neutrinos coming up through the Earth are missing', fontsize=9)
    f.tight_layout()
    save('NOS-5-zenith')



@fig('NRD-1-moderation')
def nrd_moderation():
    f, axs = plt.subplots(1, 2, figsize=(10.0, 3.8))
    ax = axs[0]
    A = np.logspace(0, np.log10(240), 300)
    ax.semilogx(A, 4 * A / (1 + A) ** 2, color=BLUE, lw=2)
    for a, lab in ((1, 'H'), (2, 'D'), (12, 'C'), (16, 'O'), (56, 'Fe'), (238, 'U')):
        ax.plot([a], [4 * a / (1 + a) ** 2], 'o', color=RED); ax.text(a * 1.08, 4 * a / (1 + a) ** 2 + 0.02, lab, fontsize=9)
    ax.set_xlabel('mass number A of the target nucleus'); ax.set_ylabel(r'maximum energy loss per collision, $1-\alpha$')
    ax.set_title(r'head-on elastic collision: $1-\alpha=4A/(1+A)^2$', fontsize=9)
    ax = axs[1]
    rng = np.random.default_rng(3)
    for a, col, lab in ((1, BLUE, 'hydrogen'), (12, RED, 'carbon (graphite)')):
        al = ((a - 1) / (a + 1)) ** 2
        for k in range(3):
            E = [2e6]
            while E[-1] > 0.025 and len(E) < 400:
                E.append(E[-1] * (al + (1 - al) * rng.random()))
            ax.semilogy(range(len(E)), E, color=col, lw=0.9, alpha=0.8, label=lab if k == 0 else None)
    ax.axhline(0.025, color=GREY, ls=':'); ax.text(60, 0.04, 'thermal, 0.025 eV', fontsize=8)
    ax.set_xlabel('number of collisions'); ax.set_ylabel('neutron energy (eV)')
    ax.legend(fontsize=8, frameon=False, loc='upper right')
    ax.set_title('slowing down from 2 MeV: about 18 collisions in hydrogen, about 115 in carbon', fontsize=9)
    f.tight_layout()
    save('NRD-1-moderation')


@fig('NRD-2-spectrum')
def nrd_spectrum():
    f, ax = plt.subplots(figsize=(7.6, 3.6))
    E = np.logspace(-4, 7.3, 800)
    kT = 0.0253
    th = E / kT ** 2 * np.exp(-E / kT)
    watt = np.exp(-E / 0.988e6) * np.sinh(np.sqrt(2.249e-6 * E))
    ax.loglog(E, E * th / (E * th).max(), color=BLUE, lw=2, label='thermal (Maxwell–Boltzmann, 20 °C)')
    ax.loglog(E, E * watt / (E * watt).max(), color=RED, lw=2, label='fission spectrum (Watt, U-235)')
    for x0, x1, lab in ((1e-4, 0.005, 'cold'), (0.005, 0.5, 'thermal'), (0.5, 1e5, 'epithermal /\nslowing down'), (1e5, 2e7, 'fast')):
        ax.axvspan(x0, x1, color=GREY, alpha=0.06 if lab != 'thermal' else 0.12)
        ax.text(np.sqrt(x0 * x1), 2.5, lab, ha='center', fontsize=8)
    ax.set_ylim(1e-3, 5); ax.set_xlabel('neutron energy (eV)'); ax.set_ylabel(r'$E\,\phi(E)$ (normalised)')
    ax.legend(fontsize=8, frameon=False, loc='lower center')
    ax.set_title('neutrons are born fast (~2 MeV) and are slowed by nine orders of magnitude in a thermal reactor', fontsize=9)
    f.tight_layout()
    save('NRD-2-spectrum')


@fig('NRD-3-lifetime')
def nrd_lifetime():
    f, ax = plt.subplots(figsize=(7.4, 3.8))
    data = [('Byrne et al. 1996 (beam)', 889.2, 4.8, RED), ('Yue et al. 2013 (beam)', 887.7, 2.2, RED),
            ('Serebrov et al. 2005 (bottle)', 878.5, 0.8, BLUE), ('Pichlmaier et al. 2010 (bottle)', 880.7, 1.8, BLUE),
            ('Arzumanov et al. 2015 (bottle)', 880.2, 1.2, BLUE), ('Serebrov et al. 2018 (bottle)', 881.5, 0.9, BLUE),
            ('UCNτ 2021 (magnetic bottle)', 877.75, 0.34, BLUE)]
    for i, (lab, v, e, col) in enumerate(data):
        ax.errorbar([v], [i], xerr=[e], fmt='o', color=col, capsize=3)
        ax.text(869.5, i, lab, fontsize=8, va='center')
    ax.axvspan(877.75 - 0.34, 877.75 + 0.34, color=BLUE, alpha=0.12)
    ax.axvspan(887.7 - 2.2, 887.7 + 2.2, color=RED, alpha=0.12)
    ax.set_xlim(869, 895); ax.set_yticks([]); ax.set_xlabel('free-neutron lifetime (s)')
    ax.set_title('the neutron-lifetime puzzle: counting surviving neutrons (bottle) vs counting decay protons (beam)', fontsize=9)
    f.tight_layout()
    save('NRD-3-lifetime')



def _duffing_roots(w, F2, w0=1.0, beta=-0.5, g=0.02):
    d = w0 ** 2 - w ** 2
    c = [beta ** 2, 2 * beta * d, d ** 2 + (g * w) ** 2, -F2]
    r = np.roots(c)
    return sorted([x.real for x in r if abs(x.imag) < 1e-9 and x.real > 0])


@fig('NLM-1-varactor')
def nlm_varactor():
    f, axs = plt.subplots(1, 2, figsize=(9.6, 3.6))
    V = np.linspace(0, 10, 300)
    C0, Vj, M = 2.7, 0.77, 0.5
    C = C0 / (1 + V / Vj) ** M
    axs[0].plot(V, C, color=BLUE, lw=2)
    axs[0].set_xlabel('reverse voltage across the diode (V)'); axs[0].set_ylabel('capacitance (pF)')
    axs[0].set_title(r'varactor: $C(V)=C_0/(1+V/V_j)^M$', fontsize=9)
    axs[1].plot(V, np.sqrt(C0 / C), color=RED, lw=2)
    axs[1].set_xlabel('reverse voltage across the diode (V)'); axs[1].set_ylabel(r'$\omega_0(V)/\omega_0(0)$')
    axs[1].set_title(r'resonance of the ring: $\omega_0=1/\sqrt{LC(V)}$ rises with the voltage', fontsize=9)
    f.tight_layout()
    save('NLM-1-varactor')


@fig('NLM-2-bistable')
def nlm_bistable():
    f, ax = plt.subplots(figsize=(7.4, 3.8))
    ws = np.linspace(0.8, 1.08, 900)
    for F2, col in ((1e-6, GREY), (2e-5, BLUE), (1.2e-4, RED)):
        xs, ys = [], []
        for w in ws:
            for r in _duffing_roots(w, F2):
                xs.append(w); ys.append(np.sqrt(r))
        ax.plot(xs, ys, '.', ms=1.5, color=col)
        ax.plot([], [], color=col, lw=2, label=r'drive $F^2=%.0e$' % F2)
    ax.annotate('', xy=(0.905, 0.07), xytext=(0.93, 0.23), arrowprops=dict(arrowstyle='->', color=INK))
    ax.text(0.81, 0.4, 'three solutions:\nbistability and\nhysteresis', fontsize=8)
    ax.set_xlabel(r'frequency $\omega/\omega_0$'); ax.set_ylabel('current amplitude in the ring (arb.)')
    ax.legend(fontsize=8, frameon=False, loc='upper right')
    ax.set_title('nonlinear split-ring resonator: the resonance bends as the field grows', fontsize=9)
    f.tight_layout()
    save('NLM-2-bistable')


@fig('NLM-3-switch')
def nlm_switch():
    f, ax = plt.subplots(figsize=(7.4, 3.8))
    w, F, g = 0.93, 0.3, 0.05
    P = np.linspace(5e-5, 2e-3, 800)
    def track(order):
        prev, out = None, []
        for F2 in order:
            r = _duffing_roots(w, F2, g=g)
            u = (min(r) if prev is None else min(r, key=lambda x: abs(x - prev)))
            out.append(u); prev = u
        return np.array(out)
    up = track(P); down = track(P[::-1])[::-1]
    mu = lambda u: (1 - F * w ** 2 / (w ** 2 - (1 - 0.5 * u) + 1j * g * w)).real
    ax.plot(P * 1e3, mu(up), color=BLUE, lw=2, label='power increasing')
    ax.plot(P * 1e3, mu(down), color=RED, lw=2, ls='--', label='power decreasing')
    ax.axhline(0, color=INK, lw=0.8)
    ax.text(0.1, 3.5, r'$\mu_{\rm eff}>0$: right-handed', fontsize=8); ax.text(1.2, -1.2, r'$\mu_{\rm eff}<0$: left-handed', fontsize=8); ax.set_ylim(-2.5, 4.5)
    ax.set_xlabel(r'incident power (arb.)'); ax.set_ylabel(r'Re $\mu_{\rm eff}$ at a fixed frequency')
    ax.legend(fontsize=8, frameon=False, loc='center right')
    ax.set_title('intensity-dependent permeability with hysteresis: the medium switches handedness', fontsize=9)
    f.tight_layout()
    save('NLM-3-switch')


@fig('NLM-4-shg')
def nlm_shg():
    f, axs = plt.subplots(2, 1, figsize=(7.4, 3.6))
    for ax, title, back in ((axs[0], 'ordinary medium: second harmonic generated forward', False),
                            (axs[1], 'negative-index medium (fundamental in the left-handed band): second harmonic travels backward', True)):
        ax.add_patch(Rectangle((0, -0.5), 10, 1.0, color=(RED if back else BLUE), alpha=0.08))
        ax.annotate('', xy=(4, 0.25), xytext=(1, 0.25), arrowprops=dict(arrowstyle='->', color=BLUE, lw=2))
        ax.text(1, 0.32, r'$\omega$: energy $\rightarrow$', fontsize=8, color=BLUE)
        if back:
            ax.annotate('', xy=(3.2, 0.05), xytext=(4.8, 0.05), arrowprops=dict(arrowstyle='->', color=GREEN, lw=1.5))
            ax.text(5.0, 0.0, r'$k_\omega$ (phase) $\leftarrow$', fontsize=8, color=GREEN)
            ax.annotate('', xy=(6, -0.25), xytext=(9, -0.25), arrowprops=dict(arrowstyle='->', color=RED, lw=2))
            ax.text(6, -0.45, r'$2\omega$: energy $\leftarrow$ (to the entrance face)', fontsize=8, color=RED)
        else:
            ax.annotate('', xy=(9, -0.25), xytext=(6, -0.25), arrowprops=dict(arrowstyle='->', color=RED, lw=2))
            ax.text(6, -0.45, r'$2\omega$: energy $\rightarrow$', fontsize=8, color=RED)
        ax.set_xlim(-0.5, 10.5); ax.set_ylim(-0.55, 0.55); ax.axis('off'); ax.set_title(title, fontsize=8.5)
    f.tight_layout()
    save('NLM-4-shg')



@fig('NPD-1-burgers')
def npd_burgers():
    f, axs = plt.subplots(1, 2, figsize=(10.0, 3.8))
    u0 = lambda x: np.exp(-x ** 2)
    x0 = np.linspace(-3, 4, 60)
    ax = axs[0]
    for xx in x0:
        t = np.linspace(0, 2, 2)
        ax.plot(xx + u0(xx) * t, t, color=BLUE, lw=0.7)
    ts = 1 / np.max(np.sqrt(2) * np.exp(-0.5))
    ax.axhline(ts, color=RED, ls='--'); ax.text(-2.9, ts + 0.04, r'$t^*=-1/\min u_0^\prime\approx1.17$', fontsize=8, color=RED, bbox=dict(fc='white', ec='none'))
    ax.set_xlim(-3, 4); ax.set_ylim(0, 2); ax.set_xlabel('x'); ax.set_ylabel('t')
    ax.set_title(r'characteristics $x=x_0+u_0(x_0)\,t$ of $u_t+uu_x=0$ cross', fontsize=9)
    ax = axs[1]
    X = np.linspace(-3, 4, 2000)
    nu = 0.02
    for t, col in ((0, GREY), (0.6, BLUE), (1.17, GREEN), (2.2, RED)):
        if t == 0:
            ax.plot(X, u0(X), color=col, lw=2, label='t = 0'); continue
        y = np.linspace(-8, 10, 6000)
        Fy = np.cumsum(u0(y)) * (y[1] - y[0])
        arg = -((X[:, None] - y[None, :]) ** 2 / (2 * t) + Fy[None, :]) / (2 * nu)
        arg -= arg.max(1, keepdims=True)
        w = np.exp(arg)
        u = (w * (X[:, None] - y[None, :]) / t).sum(1) / w.sum(1)
        ax.plot(X, u, color=col, lw=2, label='t = %.2f' % t)
    ax.set_xlabel('x'); ax.set_ylabel('u'); ax.legend(fontsize=8, frameon=False, loc='upper left')
    ax.set_title(r'viscous Burgers ($\nu=0.02$, exact via Cole–Hopf): the front steepens into a shock', fontsize=9)
    f.tight_layout()
    save('NPD-1-burgers')


@fig('NPD-2-kdv')
def npd_kdv():
    f, axs = plt.subplots(1, 2, figsize=(10.0, 3.8), gridspec_kw=dict(width_ratios=[1.2, 1]))
    k1, k2 = 1.6, 1.0
    A12 = ((k1 - k2) / (k1 + k2)) ** 2
    x = np.linspace(-25, 25, 4000)
    dx = x[1] - x[0]
    def u(t):
        e1 = k1 * (x + 10) - k1 ** 3 * t
        e2 = k2 * (x + 3) - k2 ** 3 * t
        lt = np.logaddexp.reduce([np.zeros_like(x), e1, e2, np.log(A12) + e1 + e2], axis=0)
        return 2 * np.gradient(np.gradient(lt, dx), dx)
    ax = axs[0]
    for i, (t, col) in enumerate(((0, BLUE), (3.5, GREEN), (7, RED))):
        ax.plot(x, u(t) + 1.6 * i, color=col, lw=1.8, label='t = %g' % t)
    ax.set_xlim(-20, 25); ax.set_xlabel('x'); ax.set_yticks([])
    ax.legend(fontsize=8, frameon=False, loc='upper left')
    ax.set_title('KdV two-soliton solution: the tall fast soliton overtakes the small one', fontsize=9)
    ax = axs[1]
    T = np.linspace(0, 8, 160)
    Z = np.array([u(t) for t in T])
    ax.imshow(Z, extent=[x[0], x[-1], T[0], T[-1]], origin='lower', aspect='auto', cmap='Blues')
    ax.set_xlim(-20, 20); ax.set_xlabel('x'); ax.set_ylabel('t')
    ax.set_title('space–time: both emerge unchanged, only shifted in phase', fontsize=9)
    f.tight_layout()
    save('NPD-2-kdv')


@fig('NPD-3-soliton')
def npd_soliton():
    f, ax = plt.subplots(figsize=(7.2, 3.4))
    x = np.linspace(-10, 10, 600)
    for c, col in ((0.5, GREY), (1.0, BLUE), (2.0, RED)):
        ax.plot(x, c / 2 / np.cosh(np.sqrt(c) / 2 * x) ** 2, color=col, lw=2, label=r'$c=%g$: amplitude $c/2$, width $\propto1/\sqrt{c}$' % c)
    ax.set_xlabel(r'$\xi=x-ct$'); ax.set_ylabel('u')
    ax.legend(fontsize=8, frameon=False, loc='upper right')
    ax.set_title(r'KdV solitary waves $u=\frac{c}{2}\,\mathrm{sech}^2\left(\frac{\sqrt{c}}{2}(x-ct)\right)$: taller is faster and narrower', fontsize=9)
    f.tight_layout()
    save('NPD-3-soliton')



def _fcb_paths(nsteps):
    import itertools
    out = []
    for seq in itertools.product('RL', repeat=nsteps):
        prev, turns, x, pts = 'R', 0, 0, [(0, 0)]
        for k, d in enumerate(seq):
            turns += d != prev; prev = d
            x += 1 if d == 'R' else -1
            pts.append((x, k + 1))
        out.append((seq, turns, pts))
    return out


@fig('FCB-1-paths')
def fcb_paths():
    paths = [p for p in _fcb_paths(4) if p[2][-1][0] == 0]
    f, axs = plt.subplots(1, len(paths), figsize=(11.0, 3.4))
    cols = {0: GREY, 1: BLUE, 2: GREEN, 3: ORANGE, 4: RED}
    for ax, (seq, turns, pts) in zip(axs, paths):
        for i in range(-4, 5):
            for j in range(0, 5):
                if (i + j) % 2 == 0:
                    ax.add_patch(Rectangle((i - 0.5, j - 0.5), 1, 1, color=GREY, alpha=0.18))
        xs, ts = zip(*pts)
        ax.plot(xs, ts, '-o', color=cols[turns], lw=2.2, ms=3)
        for k in range(1, 5):
            if k < 4 and seq[k] != seq[k - 1] or (k == 1 and seq[0] != 'R'):
                pass
        ax.annotate('', xy=(0.5, -0.3), xytext=(0, -0.3), arrowprops=dict(arrowstyle='->', color=INK))
        ax.set_xlim(-3.5, 3.5); ax.set_ylim(-0.6, 4.5); ax.set_aspect('equal'); ax.axis('off')
        ax.set_title(''.join(seq) + '\n%d turn%s: $a^{%d}$' % (turns, '' if turns == 1 else 's', turns), fontsize=8)
    f.suptitle(r'all 4-step paths from x = 0 back to x = 0, starting with direction R (time upward); amplitude $a$ per turn, $a=-i\epsilon mc^2/\hbar$', fontsize=9)
    f.tight_layout()
    save('FCB-1-paths')


@fig('FCB-2-propagator')
def fcb_propagator():
    from scipy.special import j0, j1
    em, T = 0.01, 10.0
    eps = em; N = int(T / eps)
    M = 2 * N + 3; R = np.zeros(M, complex); L = np.zeros(M, complex); c = N + 1; R[c] = 1; a = -1j * em
    for _ in range(N):
        R2 = np.zeros(M, complex); L2 = np.zeros(M, complex)
        R2[1:] = R[:-1] + a * L[:-1]; L2[:-1] = L[1:] + a * R[1:]; R, L = R2, L2
    n = np.arange(M) - c; x = n * eps
    sel = (n + N) % 2 == 0
    growth = (1 + em ** 2) ** (N / 2)
    f, axs = plt.subplots(1, 2, figsize=(10.0, 3.8))
    xx = np.linspace(-T + 1e-6, T - 1e-6, 2000); z = np.sqrt(T ** 2 - xx ** 2)
    axs[0].plot(x[sel], (L[sel] / (2 * eps) / growth).imag, '.', ms=2, color=BLUE, label='checkerboard sum (÷ growth factor)')
    axs[0].plot(xx, -0.5 * j0(z), color=RED, lw=1.2, label=r'continuum: $-\frac{m}{2}J_0(m\sqrt{t^2-x^2})$')
    axs[0].set_title(r'Im $K_{LR}$: turned an odd number of times', fontsize=9)
    axs[1].plot(x[sel], (R[sel] / (2 * eps) / growth).real, '.', ms=2, color=BLUE, label='checkerboard sum (÷ growth factor)')
    axs[1].plot(xx, -0.5 * np.sqrt((T + xx) / (T - xx)) * j1(z), color=RED, lw=1.2, label=r'continuum: $-\frac{m}{2}\sqrt{\frac{t+x}{t-x}}J_1$')
    axs[1].set_ylim(-1.2, 0.6)
    axs[1].set_title(r'Re $K_{RR}$: turned an even number of times', fontsize=9)
    for ax in axs:
        ax.set_xlabel(r'$x$ (units of $\hbar/mc$)'); ax.legend(fontsize=7.5, frameon=False, loc='lower left')
    f.suptitle(r'propagator at $t=10\,\hbar/mc^2$ from a checkerboard with $\epsilon=0.01\,\hbar/mc^2$ (1000 steps), and the Dirac continuum limit', fontsize=9)
    f.tight_layout()
    save('FCB-2-propagator')


@fig('FCB-3-dispersion')
def fcb_dispersion():
    f, ax = plt.subplots(figsize=(7.2, 3.8))
    p = np.linspace(-3, 3, 400)
    for em, col in ((0.5, ORANGE), (0.2, GREEN), (0.05, BLUE)):
        eps = em
        c = np.cos(p * eps)
        lam = c + 1j * np.sqrt(np.sin(p * eps) ** 2 + em ** 2)
        ax.plot(p, np.angle(lam) / eps, color=col, lw=1.6, label=r'checkerboard, $\epsilon m=%g$' % em)
    ax.plot(p, np.sqrt(p ** 2 + 1), color=RED, ls='--', lw=1.5, label=r'Dirac: $E=\sqrt{p^2+m^2}$')
    ax.plot(p, np.abs(p), color=GREY, ls=':', lw=1.2, label=r'massless: $E=|p|$')
    ax.set_xlabel(r'momentum $p$ (units of $mc$)'); ax.set_ylabel(r'energy (units of $mc^2$)')
    ax.legend(fontsize=8, frameon=False, loc='upper center')
    ax.set_title('the eigenvalues of the one-step transfer matrix give the relativistic energy–momentum relation', fontsize=9)
    f.tight_layout()
    save('FCB-3-dispersion')


@fig('FCB-4-zitter')
def fcb_zitter():
    f, ax = plt.subplots(figsize=(7.2, 3.4))
    em = 0.1; N = 80
    R, L = 1.0 + 0j, 0j
    tr, pr = [0], [1.0]
    for s in range(N):
        R, L = R + (-1j * em) * L, L + (-1j * em) * R
        n2 = abs(R) ** 2 + abs(L) ** 2
        tr.append((s + 1) * em); pr.append(abs(R) ** 2 / n2)
    t = np.linspace(0, N * em, 400)
    ax.plot(t, np.cos(t) ** 2, color=RED, lw=2, label=r'continuum: $P_R=\cos^2(mc^2t/\hbar)$')
    ax.plot(tr, pr, 'o', ms=3, color=BLUE, label=r'checkerboard, $\epsilon m=0.1$')
    ax.set_xlabel(r'time (units of $\hbar/mc^2$)'); ax.set_ylabel('probability of moving right')
    ax.legend(fontsize=8, frameon=False, loc='lower right'); ax.set_ylim(-0.05, 1.25)
    ax.set_title('a particle at rest keeps flipping its direction of motion (zitterbewegung) at rate mc²/ħ', fontsize=9)
    f.tight_layout()
    save('FCB-4-zitter')



@fig('NFC-1-cycle')
def nfc_cycle():
    f, ax = plt.subplots(figsize=(10.0, 4.2))
    boxes = [('mining &\nmilling', 0.5, 2.5, '~230 t U\n(as U3O8)'), ('conversion\nto UF6', 2.3, 2.5, '~230 t U'),
             ('enrichment', 4.1, 2.5, '~170,000 SWU\n→ 24.6 t at 4.5%\n+ 202 t tails'), ('fuel\nfabrication', 5.9, 2.5, '24.6 t U\nin fuel'),
             ('reactor\n1 GWe-year', 7.7, 2.5, '45 GWd/t\n≈1.1 t fissioned'), ('spent-fuel\nstorage', 7.7, 0.6, 'cooling\nin pools, casks'),
             ('reprocessing', 5.0, 0.6, 'U and Pu\nrecycled (MOX)'), ('geological\ndisposal', 9.5, 0.6, 'final\nrepository')]
    pos = {}
    for name, x, y, note in boxes:
        ax.add_patch(Rectangle((x - 0.75, y - 0.45), 1.5, 0.9, fc='white', ec=BLUE, lw=1.5))
        ax.text(x, y, name, ha='center', va='center', fontsize=8)
        ax.text(x, y + 0.75 if y > 1 else y - 0.85, note, ha='center', va='center', fontsize=7, color=GREY)
        pos[name.split('\n')[0]] = (x, y)
    def arr(a, b, col=INK):
        ax.add_patch(FancyArrowPatch(a, b, arrowstyle='->', mutation_scale=12, color=col, lw=1.3))
    for x0 in (0.5, 2.3, 4.1, 5.9):
        arr((x0 + 0.75, 2.5), (x0 + 1.05, 2.5))
    arr((7.7, 2.05), (7.7, 1.05))
    arr((6.95, 0.6), (5.75, 0.6), GREEN); arr((5.0, 1.05), (5.6, 2.05), GREEN)
    arr((8.45, 0.6), (8.75, 0.6), RED)
    ax.text(3.0, 1.35, 'front end', fontsize=9, color=BLUE); ax.text(8.6, 1.6, 'back end', fontsize=9, color=RED)
    ax.set_xlim(-0.4, 10.4); ax.set_ylim(-0.5, 3.6); ax.axis('off')
    ax.set_title('the nuclear fuel cycle, with yearly flows for a 1 GWe light-water reactor (33% efficiency, 4.5% fuel, 0.25% tails)', fontsize=9)
    f.tight_layout()
    save('NFC-1-cycle')


@fig('NFC-2-swu')
def nfc_swu():
    f, axs = plt.subplots(1, 2, figsize=(10.0, 3.8))
    V = lambda x: (2 * x - 1) * np.log(x / (1 - x))
    xf = 0.00711
    xp = np.linspace(0.01, 0.20, 300)
    for xt, col in ((0.002, BLUE), (0.0025, GREEN), (0.003, RED)):
        F = (xp - xt) / (xf - xt); T = F - 1
        axs[0].plot(100 * xp, F, color=col, lw=2, label='tails %.2f%%' % (100 * xt))
        axs[1].plot(100 * xp, V(xp) + T * V(xt) - F * V(xf), color=col, lw=2, label='tails %.2f%%' % (100 * xt))
    for ax in axs:
        ax.axvline(4.5, color=GREY, ls=':'); ax.set_xlabel('product enrichment (% U-235)')
        ax.legend(fontsize=8, frameon=False, loc='upper left')
    axs[0].set_ylabel('kg natural U per kg product'); axs[0].set_title(r'mass balance: $F/P=(x_p-x_t)/(x_f-x_t)$', fontsize=9)
    axs[1].set_ylabel('SWU per kg product'); axs[1].set_title('separative work per kg product', fontsize=9)
    axs[0].plot([4.5], [9.22], 'o', color=INK); axs[0].text(4.9, 8.4, '9.22 kg', fontsize=8)
    axs[1].plot([4.5], [6.87], 'o', color=INK); axs[1].text(4.9, 6.2, '6.87 SWU', fontsize=8)
    f.tight_layout()
    save('NFC-2-swu')


@fig('NFC-3-abundance')
def nfc_abundance():
    f, ax = plt.subplots(figsize=(7.2, 3.6))
    l5 = np.log(2) / 7.04e8; l8 = np.log(2) / 4.468e9; r0 = 0.7204 / 99.2742
    t = np.linspace(0, 4.5e9, 400)
    r = r0 * np.exp((l5 - l8) * t)
    ax.semilogy(t / 1e9, 100 * r / (1 + r), color=BLUE, lw=2)
    ax.axhline(0.72, color=GREY, ls=':'); ax.text(3.2, 0.8, 'today: 0.72%', fontsize=8)
    ax.axvspan(1.7, 2.0, color=GREEN, alpha=0.15); ax.text(1.72, 12, 'Oklo natural\nreactors', fontsize=8, color=GREEN)
    ax.axhspan(3, 5, color=ORANGE, alpha=0.12); ax.text(3.3, 3.4, 'LWR fuel today', fontsize=8, color=ORANGE)
    ax.set_xlabel('billions of years ago'); ax.set_ylabel('U-235 atom fraction (%)')
    ax.set_title('U-235 decays 6.3 times faster than U-238: two billion years ago natural uranium was "enriched"', fontsize=9)
    f.tight_layout()
    save('NFC-3-abundance')



@fig('NIS-1-weisskopf')
def nis_weisskopf():
    f, ax = plt.subplots(figsize=(7.4, 4.0))
    A = 100
    E = np.logspace(-2, 0.5, 200)
    lam = {r'E1': 1.0e14 * A ** (2 / 3) * E ** 3, r'E2': 7.3e7 * A ** (4 / 3) * E ** 5, r'E3': 34 * A ** 2 * E ** 7,
           r'E4': 1.1e-5 * A ** (8 / 3) * E ** 9, r'E5': 2.4e-12 * A ** (10 / 3) * E ** 11}
    cols = [BLUE, GREEN, ORANGE, RED, INK]
    for (k, v), col in zip(lam.items(), cols):
        ax.loglog(E * 1000, np.log(2) / v, color=col, lw=2, label=k)
    for y, lab in ((1e-9, '1 ns: "isomer" threshold'), (3600, '1 hour'), (3.15e7, '1 year')):
        ax.axhline(y, color=GREY, ls=':', lw=1); ax.text(11, y * 1.8, lab, fontsize=7, color=GREY)
    ax.set_xlabel('transition energy (keV)'); ax.set_ylabel('Weisskopf half-life (s)')
    ax.set_ylim(1e-17, 1e18); ax.legend(fontsize=8, frameon=False, loc='upper right', ncol=5)
    ax.set_title(r'single-particle (Weisskopf) estimates, A = 100: each extra unit of $L$ costs ~5 orders of magnitude', fontsize=9)
    f.tight_layout()
    save('NIS-1-weisskopf')


@fig('NIS-2-levels')
def nis_levels():
    f, axs = plt.subplots(1, 3, figsize=(10.0, 4.0))
    schemes = [('technetium-99', [(0, 0.0, '9/2+', 'ground (2.1×10⁵ y)'), (140.5, 0.82, '7/2+', ''), (142.7, 1.0, '1/2−', 'isomer, 6.01 h')],
                [(1.0, 0.82, 'E3, 2.2 keV (mostly by\nconversion electrons)'), (0.82, 0.0, 'M1, 140.5 keV\n(the medical gamma)')]),
               ('barium-137', [(0, 0.0, '3/2+', 'ground (stable)'), (661.7, 1.0, '11/2−', 'isomer, 2.55 min')],
                [(1.0, 0.0, 'M4, 661.7 keV')]),
               ('tantalum-180', [(0, 0.0, '1+', 'ground (8.15 h)'), (39.5, 0.51, '2+', ''), (77.2, 1.0, '9−', 'isomer, > 2.9×10¹⁷ y')],
                [(1.0, 0.51, 'would need E7 (or M8):\nnever observed')])]
    for ax, (name, levels, trans) in zip(axs, schemes):
        for E, y, J, lab in levels:
            ax.plot([0, 1], [y, y], color=INK, lw=2)
            ax.text(-0.05, y, J, ha='right', va='center', fontsize=9)
            ax.text(1.05, y, ('%.1f keV' % E if E else '0') + ('\n' + lab if lab else ''), ha='left', va='center', fontsize=7)
        for k, (y1, y2, lab) in enumerate(trans):
            x = 0.25 + 0.4 * k
            ax.add_patch(FancyArrowPatch((x, y1), (x, y2 + 0.01), arrowstyle='->', mutation_scale=10, color=RED, lw=1.5))
            ax.text(x + 0.03, (y1 + y2) / 2, lab, fontsize=7, color=RED)
        ax.set_xlim(-0.4, 1.9); ax.set_ylim(-0.12, 1.15); ax.axis('off'); ax.set_title(name, fontsize=9)
    f.suptitle('why isomers live long: a large spin difference between the isomer and the states below it (levels not to scale)', fontsize=9)
    f.tight_layout()
    save('NIS-2-levels')


@fig('NIS-3-shape')
def nis_shape():
    from scipy.interpolate import PchipInterpolator
    f, ax = plt.subplots(figsize=(7.2, 3.6))
    cs = PchipInterpolator([-0.1, 0.25, 0.5, 0.72, 0.98, 1.3, 1.6], [3, 0, 6, 2.4, 5.5, 0, -3])
    b = np.linspace(-0.1, 1.6, 400)
    ax.plot(b, cs(b), color=BLUE, lw=2)
    ax.plot([0.18, 0.32], [0.4, 0.4], color=INK, lw=2); ax.text(0.12, 0.9, 'ground state', fontsize=8)
    ax.plot([0.65, 0.79], [3.0, 3.0], color=RED, lw=2); ax.text(0.56, 3.4, 'shape (fission) isomer', fontsize=8, color=RED)
    ax.annotate('', xy=(1.32, -0.3), xytext=(0.82, 3.0), arrowprops=dict(arrowstyle='->', color=RED, ls='--'))
    ax.text(1.15, 2.2, 'tunnelling through\nthe outer barrier:\nfission (ns–ms)', fontsize=8, color=RED)
    ax.set_xlabel('elongation of the nucleus'); ax.set_ylabel('energy (MeV, schematic)'); ax.set_ylim(-3.5, 7.5)
    ax.set_title('double-humped fission barrier of an actinide: the second minimum holds a strongly deformed isomer', fontsize=9)
    f.tight_layout()
    save('NIS-3-shape')


def _lorentz(x, x0, w):
    return (w / 2) ** 2 / ((x - x0) ** 2 + (w / 2) ** 2)


@fig('NMR-1-larmor')
def nmr_larmor():
    f, axs = plt.subplots(1, 2, figsize=(10.0, 3.8))
    ax = axs[0]
    B = np.linspace(0, 10, 100)
    ax.plot(B, -0.5 * B, color=BLUE, lw=2); ax.plot(B, 0.5 * B, color=RED, lw=2)
    ax.text(7, -3.0, r'$m=+\frac{1}{2}$ (along $B_0$)', fontsize=9, color=BLUE); ax.text(6, 3.8, r'$m=-\frac{1}{2}$', fontsize=9, color=RED)
    ax.annotate('', xy=(8, 4), xytext=(8, -4), arrowprops=dict(arrowstyle='<->', color=INK))
    ax.text(8.2, 0, r'$\Delta E=\gamma\hbar B_0=h\nu_0$', fontsize=9)
    ax.set_xlabel(r'magnetic field $B_0$'); ax.set_ylabel('energy'); ax.set_yticks([])
    ax.set_title(r'Zeeman splitting of a spin-$\frac{1}{2}$ nucleus', fontsize=9)
    ax = axs[1]
    B = np.linspace(0, 25, 100)
    for g, col, lab in ((42.577, RED, '¹H'), (40.078, ORANGE, '¹⁹F'), (17.235, GREEN, '³¹P'), (10.708, BLUE, '¹³C'), (6.536, GREY, '²H'), (-4.316, INK, '¹⁵N')):
        ax.plot(B, abs(g) * B, color=col, lw=1.8, label=lab)
    ax.axvline(21.14, color=GREY, ls=':'); ax.text(17.2, 960, '"900 MHz" magnet', fontsize=8)
    ax.axvline(9.4, color=GREY, ls=':'); ax.text(6.3, 960, '"400 MHz"', fontsize=8)
    ax.set_xlabel('magnetic field (T)'); ax.set_ylabel(r'Larmor frequency $|\gamma|B_0/2\pi$ (MHz)')
    ax.legend(fontsize=8, frameon=False, loc='upper left'); ax.set_ylim(0, 1100)
    ax.set_title('each isotope resonates at its own frequency', fontsize=9)
    f.tight_layout()
    save('NMR-1-larmor')


@fig('NMR-2-ethanol')
def nmr_ethanol():
    f, axs = plt.subplots(2, 1, figsize=(8.0, 5.4))
    nu0 = 400.0
    J = 7.0
    lines = []
    for k, w in enumerate((1, 2, 1)):
        lines.append((1.18 * nu0 + (k - 1) * J, 3 * w / 4))
    for k, w in enumerate((1, 3, 3, 1)):
        lines.append((3.69 * nu0 + (k - 1.5) * J, 2 * w / 8))
    lines.append((2.61 * nu0, 1.0))
    t = np.linspace(0, 0.6, 6000)
    fid = sum(a * np.cos(2 * np.pi * (fq - 1000) * t) for fq, a in lines) * np.exp(-t / 0.25)
    axs[0].plot(t, fid, color=BLUE, lw=0.5)
    axs[0].set_xlabel('time (s)'); axs[0].set_yticks([]); axs[0].set_title('free induction decay (time domain; frequencies relative to 1000 Hz)', fontsize=9)
    d = np.linspace(0.6, 4.3, 20000)
    spec = sum(a * _lorentz(d * nu0, fq, 1.3) for fq, a in lines)
    axs[1].plot(d, spec, color=INK, lw=1)
    axs[1].set_xlim(4.3, 0.6); axs[1].set_xlabel('chemical shift δ (ppm)'); axs[1].set_yticks([])
    axs[1].text(3.69, 0.85, r'CH$_2$ quartet' + '\n1:3:3:1', ha='center', fontsize=8)
    axs[1].text(2.61, 1.05, 'OH singlet', ha='center', fontsize=8)
    axs[1].text(1.18, 1.65, r'CH$_3$ triplet' + '\n1:2:1', ha='center', fontsize=8)
    axs[1].set_ylim(0, 2.1)
    for (lo, hi, pos) in ((3.62, 3.76, [0.25, 0.52, 0.17, 0.45]), (1.11, 1.25, [0.62, 0.52, 0.17, 0.45])):
        ins = axs[1].inset_axes(pos)
        dd = np.linspace(lo, hi, 3000)
        ins.plot(dd, sum(a * _lorentz(dd * nu0, fq, 1.3) for fq, a in lines), color=BLUE, lw=1)
        ins.set_xlim(hi, lo); ins.set_yticks([]); ins.tick_params(labelsize=6)
    axs[1].set_title(r'Fourier transform: the ¹H spectrum of ethanol at 400 MHz (J = 7 Hz; areas 2 : 1 : 3)', fontsize=9)
    f.tight_layout()
    save('NMR-2-ethanol')


@fig('NMR-3-relaxation')
def nmr_relax():
    f, axs = plt.subplots(1, 2, figsize=(10.0, 3.6))
    t = np.linspace(0, 5, 300)
    axs[0].plot(t, 1 - 2 * np.exp(-t), color=BLUE, lw=2)
    axs[0].axhline(0, color=INK, lw=0.8); axs[0].axvline(np.log(2), color=RED, ls='--')
    axs[0].text(0.75, -0.6, r'null at $\tau=T_1\ln 2$', fontsize=9, color=RED)
    axs[0].set_xlabel(r'delay $\tau/T_1$'); axs[0].set_ylabel(r'$M_z/M_0$')
    axs[0].set_title(r'inversion recovery: $M_z=M_0(1-2e^{-\tau/T_1})$', fontsize=9)
    th = np.linspace(0, 400, 400)
    axs[1].plot(th, np.sin(np.radians(th)), color=GREEN, lw=2)
    for a in (90, 180, 270, 360):
        axs[1].axvline(a, color=GREY, ls=':')
    axs[1].set_xlabel(r'flip angle $\theta=\gamma B_1 t_p$ (degrees)'); axs[1].set_ylabel('signal (signed)')
    axs[1].set_title('pulse calibration: signal ∝ sin θ, zero at 180° and 360°', fontsize=9)
    f.tight_layout()
    save('NMR-3-relaxation')


@fig('NMR-4-ab')
def nmr_ab():
    f, ax = plt.subplots(figsize=(7.6, 4.2))
    J = 7.0
    x = np.linspace(-60, 60, 6000)
    for i, r in enumerate((10, 3, 1, 0.3)):
        dv = r * J
        D = np.sqrt(dv ** 2 + J ** 2)
        s2 = J / D
        lines = [(-D / 2 - J / 2, 1 - s2), (-D / 2 + J / 2, 1 + s2), (D / 2 - J / 2, 1 + s2), (D / 2 + J / 2, 1 - s2)]
        y = sum(a * _lorentz(x, fq, 0.8) for fq, a in lines)
        ax.plot(x, y / 2 + 2.3 * i, color=[BLUE, GREEN, ORANGE, RED][i], lw=1.2)
        ax.text(45, 2.3 * i + 0.4, r'$\Delta\nu/J=%g$' % r, fontsize=9)
    ax.set_yticks([]); ax.set_xlabel('frequency relative to the centre (Hz)')
    ax.set_title('two coupled protons (AB system): as Δν/J shrinks the doublets lean toward each other ("roofing")', fontsize=9)
    f.tight_layout()
    save('NMR-4-ab')


@fig('NMR-5-karplus')
def nmr_karplus():
    f, axs = plt.subplots(1, 2, figsize=(10.0, 3.6))
    phi = np.linspace(0, 180, 300)
    A, B, C = 7.76, -1.10, 1.40
    axs[0].plot(phi, A * np.cos(np.radians(phi)) ** 2 + B * np.cos(np.radians(phi)) + C, color=BLUE, lw=2)
    axs[0].set_xlabel('H–C–C–H dihedral angle φ (degrees)'); axs[0].set_ylabel(r'$^3J$ (Hz)')
    axs[0].set_title(r'Karplus relation $^3J=A\cos^2\varphi+B\cos\varphi+C$', fontsize=9)
    th = np.linspace(0, 90, 300)
    axs[1].plot(th, 3 * np.cos(np.radians(th)) ** 2 - 1, color=RED, lw=2)
    axs[1].axhline(0, color=INK, lw=0.8); axs[1].axvline(54.7356, color=GREY, ls='--')
    axs[1].text(56, 1.2, 'magic angle\n54.74°', fontsize=9)
    axs[1].set_xlabel('angle between spinning axis and $B_0$ (degrees)'); axs[1].set_ylabel(r'$3\cos^2\theta-1$')
    axs[1].set_title('dipolar couplings average to zero when spinning at the magic angle', fontsize=9)
    f.tight_layout()
    save('NMR-5-karplus')



@fig('NRX-1-binding')
def nrx_binding():
    f, ax = plt.subplots(figsize=(7.6, 4.0))
    A = np.arange(12, 260)
    Z = np.round(A / (1.98 + 0.0155 * A ** (2 / 3)))
    B = 15.75 * A - 17.8 * A ** (2 / 3) - 0.711 * Z * (Z - 1) / A ** (1 / 3) - 23.7 * (A - 2 * Z) ** 2 / A
    ax.plot(A, B / A, color=GREY, lw=1.5, label='semi-empirical mass formula')
    pts = [('²H', 2, 1.112), ('³He', 3, 2.573), ('⁴He', 4, 7.074), ('⁶Li', 6, 5.332), ('⁷Li', 7, 5.606), ('⁹Be', 9, 6.463),
           ('¹²C', 12, 7.680), ('¹⁶O', 16, 7.976), ('⁵⁶Fe', 56, 8.790), ('⁶²Ni', 62, 8.795), ('¹²⁰Sn', 120, 8.505),
           ('²⁰⁸Pb', 208, 7.868), ('²³⁵U', 235, 7.591)]
    for lab, a, b in pts:
        ax.plot([a], [b], 'o', color=BLUE, ms=4); ax.text(a * 1.06, b - 0.35, lab, fontsize=7)
    ax.annotate('', xy=(25, 3.2), xytext=(2.5, 3.2), arrowprops=dict(arrowstyle='->', color=RED)); ax.text(3, 3.4, 'fusion of light nuclei releases energy', fontsize=8, color=RED)
    ax.annotate('', xy=(110, 6.6), xytext=(235, 6.6), arrowprops=dict(arrowstyle='->', color=GREEN)); ax.text(70, 5.3, 'fission of heavy nuclei\nreleases energy', fontsize=8, color=GREEN)
    ax.set_xscale('log'); ax.set_xlabel('mass number A'); ax.set_ylabel('binding energy per nucleon (MeV)')
    ax.set_ylim(0, 9.4); ax.legend(fontsize=8, frameon=False, loc='lower right')
    ax.set_title('binding energy per nucleon: ⁴He stands far above its neighbours; the curve peaks near iron', fontsize=9)
    f.tight_layout()
    save('NRX-1-binding')


@fig('NRX-2-barrier')
def nrx_barrier():
    f, ax = plt.subplots(figsize=(7.4, 3.8))
    R = 1.2 * (4 ** (1 / 3) + 14 ** (1 / 3))
    r = np.linspace(0.1, 30, 600)
    V = np.where(r > R, 1.44 * 14 / r, -30)
    ax.plot(r, V, color=BLUE, lw=2)
    ax.axhline(7.69, color=RED, ls='--'); ax.text(18, 8.1, "Rutherford's α (7.69 MeV)", fontsize=8, color=RED)
    ax.axhline(1.44 * 14 / R, color=GREY, ls=':'); ax.text(9, 1.44 * 14 / R + 0.4, 'barrier top ≈ %.1f MeV at R = %.1f fm' % (1.44 * 14 / R, R), fontsize=8)
    ax.set_ylim(-32, 12); ax.set_xlabel('distance between centres (fm)'); ax.set_ylabel('potential energy (MeV)')
    ax.text(0.5, -27, 'nuclear\nattraction', fontsize=8)
    ax.set_title(r'Coulomb barrier for $\alpha$ + ¹⁴N: $V=1.44\,\mathrm{MeV\,fm}\cdot Z_1Z_2/r$', fontsize=9)
    f.tight_layout()
    save('NRX-2-barrier')


@fig('NRX-3-crosssection')
def nrx_cross():
    f, ax = plt.subplots(figsize=(7.4, 3.8))
    E = np.logspace(-3, 3, 600)
    ax.loglog(E, 3840 * np.sqrt(0.0253 / E), color=BLUE, lw=2, label=r'¹⁰B(n,α): $\sigma\propto1/v$')
    s0 = 680 * np.sqrt(0.0253 / E)
    Er, G = 6.67, 0.027
    bw = 2.2e4 * (G / 2) ** 2 / ((E - Er) ** 2 + (G / 2) ** 2) * np.sqrt(Er / E)
    ax.loglog(E, s0 + bw, color=RED, lw=1.5, label='²³⁸U(n,γ)-like: 1/v plus a Breit–Wigner resonance')
    ax.axvline(0.0253, color=GREY, ls=':'); ax.text(0.028, 8, 'thermal\n0.0253 eV', fontsize=8)
    ax.set_xlabel('neutron energy (eV)'); ax.set_ylabel('cross section (barn)')
    ax.legend(fontsize=8, frameon=False, loc='lower left')
    ax.set_title('neutron reactions: slow neutrons are caught more easily; resonances add sharp peaks', fontsize=9)
    f.tight_layout()
    save('NRX-3-crosssection')



@fig('NST-1-semf')
def nst_semf():
    f, ax = plt.subplots(figsize=(7.6, 4.2))
    A = np.arange(10, 251).astype(float)
    Z = np.round(A / (1.98 + 0.0155 * A ** (2 / 3)))
    vol = 15.8 * np.ones_like(A)
    surf = 18.3 * A ** (2 / 3) / A
    coul = 0.714 * Z * (Z - 1) / A ** (1 / 3) / A
    asym = 23.2 * (A - 2 * Z) ** 2 / A / A
    ax.plot(A, vol, color=BLUE, lw=1.5, label='volume  +15.8')
    ax.plot(A, vol - surf, color=GREEN, lw=1.5, label='− surface')
    ax.plot(A, vol - surf - coul, color=ORANGE, lw=1.5, label='− Coulomb')
    ax.plot(A, vol - surf - coul - asym, color=RED, lw=2, label='− asymmetry  = total')
    pts = [(12, 7.680), (16, 7.976), (56, 8.790), (120, 8.505), (208, 7.868), (238, 7.570)]
    ax.plot(*zip(*pts), 'o', color=INK, ms=4, label='measured')
    ax.set_ylim(0, 17); ax.set_xlabel('mass number A'); ax.set_ylabel('binding energy per nucleon (MeV)')
    ax.legend(fontsize=8, frameon=False, loc='upper right', ncol=2)
    ax.set_title('liquid-drop (Weizsäcker) formula, term by term, along the valley of stability', fontsize=9)
    f.tight_layout()
    save('NST-1-semf')


@fig('NST-2-shells')
def nst_shells():
    f, ax = plt.subplots(figsize=(8.0, 6.4))
    ho = [(0, '1s', 2), (1, '1p', 6), (2, '1d 2s', 12), (3, '1f 2p', 20), (4, '1g 2d 3s', 30), (5, '1h 2f 3p', 42), (6, '1i 2g 3d 4s', 56)]
    so = [('1s1/2', 2), ('1p3/2', 4), ('1p1/2', 2), ('1d5/2', 6), ('2s1/2', 2), ('1d3/2', 4), ('1f7/2', 8), ('2p3/2', 4), ('1f5/2', 6),
          ('2p1/2', 2), ('1g9/2', 10), ('1g7/2', 8), ('2d5/2', 6), ('2d3/2', 4), ('3s1/2', 2), ('1h11/2', 12), ('1h9/2', 10),
          ('2f7/2', 8), ('2f5/2', 6), ('3p3/2', 4), ('3p1/2', 2), ('1i13/2', 14)]
    tot = 0
    for N, lab, g in ho:
        y = N * 1.0
        tot += g
        ax.plot([0, 1.4], [y, y], color=BLUE, lw=2)
        ax.text(-0.1, y, 'N=%d  %s' % (N, lab), ha='right', va='center', fontsize=8)
        ax.text(1.45, y, '%d (%d)' % (g, tot), va='center', fontsize=8, color=BLUE)
    ax.text(0.7, 7.0, 'harmonic oscillator\nmagic: 2, 8, 20, 40, 70, 112', ha='center', fontsize=8, color=BLUE)
    gaps = {'1s1/2': 2, '1p1/2': 8, '1d3/2': 20, '1f7/2': 28, '1g9/2': 50, '1h11/2': 82, '1i13/2': 126}
    y, tot = 0, 0
    for k, (lab, g) in enumerate(so):
        tot += g
        ax.plot([3.4, 4.6], [y, y], color=RED, lw=2)
        ax.text(4.7, y, '%s (%d)' % (lab, g), va='center', fontsize=7)
        if lab in gaps:
            ax.text(5.9, y, str(gaps[lab]), va='center', fontsize=10, color=RED, weight='bold')
            y += 0.55
        else:
            y += 0.22
    ax.text(4.0, 7.0, 'with spin–orbit coupling\nmagic: 2, 8, 20, 28, 50, 82, 126', ha='center', fontsize=8, color=RED)
    ax.set_xlim(-2.6, 6.5); ax.set_ylim(-0.5, 7.6); ax.axis('off')
    ax.set_title('nuclear shell model: single-particle levels (schematic order; number of nucleons per level, cumulative)', fontsize=9)
    f.tight_layout()
    save('NST-2-shells')


@fig('NST-3-woodssaxon')
def nst_ws():
    f, ax = plt.subplots(figsize=(7.2, 3.6))
    A = 208; R = 1.25 * A ** (1 / 3); a = 0.65
    r = np.linspace(0, 12, 400)
    ax.plot(r, -50 / (1 + np.exp((r - R) / a)), color=BLUE, lw=2, label='Woods–Saxon potential (MeV)')
    ax2 = ax.twinx()
    rho = 0.16 / (1 + np.exp((r - 1.07 * A ** (1 / 3)) / 0.54))
    ax2.plot(r, rho, color=RED, lw=2, ls='--', label='density (nucleons/fm³)')
    ax2.set_ylim(0, 0.2); ax2.set_ylabel(r'density (fm$^{-3}$)', color=RED)
    ax.axvline(R, color=GREY, ls=':'); ax.text(R + 0.2, -45, 'R = 1.25 A$^{1/3}$ fm', fontsize=8)
    ax.set_xlabel('r (fm)'); ax.set_ylabel('potential (MeV)', color=BLUE); ax.set_ylim(-55, 5)
    ax.set_title('lead-208: a flat interior (≈0.16 nucleons/fm³) and a thin surface (diffuseness ≈ 0.5–0.65 fm)', fontsize=9)
    f.tight_layout()
    save('NST-3-woodssaxon')



@fig('OBS-1-sterngerlach')
def obs_sg():
    f, ax = plt.subplots(figsize=(8.4, 3.0))
    def box(x, lab):
        ax.add_patch(Rectangle((x, 0.6), 1.2, 0.8, fc='#eef3fb', ec=BLUE, lw=1.6))
        ax.text(x + 0.6, 1.0, lab, ha='center', va='center', fontsize=11)
    def arr(x0, y0, x1, y1, c=INK):
        ax.add_patch(FancyArrowPatch((x0, y0), (x1, y1), arrowstyle='-|>', mutation_scale=12, color=c, lw=1.4))
    ax.text(-0.2, 1.0, 'oven\n(unpolarised)', ha='right', va='center', fontsize=8)
    arr(0, 1.0, 0.8, 1.0)
    box(0.8, r'$S_z$')
    arr(2.0, 1.2, 3.0, 1.0, GREEN); ax.text(2.4, 1.32, r'$+\hbar/2$: 50%', fontsize=8, color=GREEN)
    arr(2.0, 0.8, 2.6, 0.2, GREY); ax.text(2.6, 0.08, r'$-\hbar/2$: blocked', fontsize=8, color=GREY)
    box(3.0, r'$S_x$')
    arr(4.2, 1.2, 5.2, 1.0, GREEN); ax.text(4.6, 1.32, r'$+\hbar/2$: 50%', fontsize=8, color=GREEN)
    arr(4.2, 0.8, 4.8, 0.2, GREY); ax.text(4.8, 0.08, r'$-\hbar/2$: blocked', fontsize=8, color=GREY)
    box(5.2, r'$S_z$')
    arr(6.4, 1.2, 7.3, 1.5, RED); ax.text(7.35, 1.5, r'$+\hbar/2$: 50%', fontsize=8, color=RED, va='center')
    arr(6.4, 0.8, 7.3, 0.5, RED); ax.text(7.35, 0.5, r'$-\hbar/2$: 50%', fontsize=8, color=RED, va='center')
    ax.text(4.0, 1.85, r'measuring $S_x$ erases the earlier $S_z$ result: $[S_z,S_x]\neq0$', ha='center', fontsize=9)
    ax.set_xlim(-1.6, 8.6); ax.set_ylim(-0.1, 2.05); ax.axis('off')
    f.tight_layout()
    save('OBS-1-sterngerlach')


@fig('OBS-2-born')
def obs_born():
    rng = np.random.default_rng(3)
    f, (a1, a2) = plt.subplots(1, 2, figsize=(8.6, 3.3))
    th = np.linspace(0, np.pi, 300)
    a1.plot(np.degrees(th), np.cos(th / 2) ** 2, color=BLUE, lw=2, label=r'$P(+\hbar/2)=\cos^2(\theta/2)$')
    a1.plot(np.degrees(th), np.cos(th), color=RED, lw=2, ls='--', label=r'$\langle S_z\rangle/(\hbar/2)=\cos\theta$')
    for t in (0, 60, 90, 180):
        a1.plot(t, np.cos(np.radians(t) / 2) ** 2, 'o', color=BLUE, ms=5)
    a1.axhline(0, color=GREY, lw=0.6)
    a1.set_xlabel(r'angle $\theta$ between the spin and the $z$ axis (degrees)'); a1.set_xticks([0, 45, 90, 135, 180])
    a1.legend(fontsize=8, loc='lower left'); a1.set_title('Born rule for a spin-1/2', fontsize=9)
    ns = np.array([10, 30, 100, 300, 1000, 3000, 10000])
    freq = [rng.binomial(n, 0.75) / n for n in ns]
    a2.semilogx(ns, freq, 'o-', color=GREEN, label='simulated frequency of +ħ/2')
    a2.axhline(0.75, color=BLUE, ls='--', label=r'$\cos^2(30^\circ)=0.75$')
    a2.fill_between(ns, 0.75 - np.sqrt(0.75 * 0.25 / ns), 0.75 + np.sqrt(0.75 * 0.25 / ns), color=BLUE, alpha=0.15,
                    label=r'$\pm\sqrt{p(1-p)/n}$')
    a2.set_xlabel('number of identically prepared spins n'); a2.set_ylim(0.4, 1.0)
    a2.legend(fontsize=8); a2.set_title(r'$\theta=60^\circ$: single results are random, frequencies are not', fontsize=9)
    f.tight_layout()
    save('OBS-2-born')


@fig('OBS-3-uncertainty')
def obs_unc():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(8.6, 3.3))
    x = np.linspace(-6, 6, 2001); dx = x[1] - x[0]
    g = np.exp(-x ** 2 / 4); g /= np.sqrt(np.sum(g ** 2) * dx)
    b = np.where(np.abs(x) < np.sqrt(3), 1.0, 0.0); b /= np.sqrt(np.sum(b ** 2) * dx)
    a1.plot(x, g ** 2, color=BLUE, lw=2, label=r'Gaussian, $\Delta x=1$')
    a1.plot(x, b ** 2, color=ORANGE, lw=2, label=r'flat, $\Delta x=1$')
    a1.set_xlabel(r'$x$'); a1.set_title(r'position distribution $|\psi(x)|^2$', fontsize=9); a1.legend(fontsize=8)
    k = np.linspace(-6, 6, 2001)
    G = np.exp(-2 * k ** 2) * np.sqrt(2 / np.pi)
    L = np.sqrt(3)
    B = np.where(np.abs(k) < 1e-9, 1.0, np.sin(k * L) / (k * L + 1e-300)) ** 2 * (2 * L) / (2 * np.pi)
    a2.plot(k, G, color=BLUE, lw=2, label=r'Gaussian: $\Delta p=\hbar/2$, $\Delta x\Delta p=\hbar/2$')
    a2.plot(k, B, color=ORANGE, lw=2, label=r'flat: $\Delta p=\infty$ (tails $\propto 1/p^2$)')
    a2.set_xlabel(r'$p$ (units of $\hbar$/length)'); a2.set_title(r'momentum distribution $|\tilde\psi(p)|^2$', fontsize=9)
    a2.legend(fontsize=8)
    f.tight_layout()
    save('OBS-3-uncertainty')



@fig('OCO-1-hubble')
def oco_hubble():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.5))
    d = np.linspace(0, 2.2, 50)
    for H, c, lab in ((500, GREY, 'Hubble 1929: 500'), (73.04, RED, 'Cepheids + SN Ia 2022: 73.0'),
                      (67.4, BLUE, 'Planck CMB 2018: 67.4')):
        a1.plot(d, H * d, color=c, lw=2, label=lab)
    a1.set_xlabel('distance (Mpc)'); a1.set_ylabel('recession velocity (km/s)'); a1.set_ylim(0, 1200)
    a1.set_title('Hubble law v = H0 d  (H0 in km/s/Mpc)', fontsize=9); a1.legend(fontsize=8)
    yrs = [1927, 1929, 1956, 1958, 1976, 1976, 2001, 2018, 2022]
    val = [625, 500, 180, 75, 55, 100, 72, 67.4, 73.04]
    err = [0, 0, 0, 0, 0, 0, 8, 0.5, 1.04]
    lab = ['Lemaître', 'Hubble', 'Humason–Mayall–Sandage', 'Sandage', 'Sandage–Tammann', 'de Vaucouleurs',
           'HST Key Project', 'Planck', 'SH0ES']
    a2.errorbar(yrs, val, yerr=err, fmt='o', color=INK, ms=4, capsize=3)
    offs = [(4, 2), (4, 2), (4, 2), (4, -8), (4, -8), (4, 2), (-58, 6), (4, -10), (4, 4)]
    for y, v, l, o in zip(yrs, val, lab, offs):
        a2.annotate(l, (y, v), xytext=o, textcoords='offset points', fontsize=6.5)
    a2.set_yscale('log'); a2.set_xlabel('year'); a2.set_ylabel('H0 (km/s/Mpc)')
    a2.set_title('a century of H0: from 500 to the 67 vs 73 "tension"', fontsize=9)
    a2.set_xlim(1920, 2040)
    f.tight_layout()
    save('OCO-1-hubble')


@fig('OCO-2-distances')
def oco_dist():
    from scipy.integrate import quad
    c = 299792.458; H0 = 70.0; DH = c / H0
    z = np.linspace(0.01, 1.5, 120)
    def dl(Om, OL):
        Ok = 1 - Om - OL
        out = []
        for zz in z:
            Dc = quad(lambda x: 1 / np.sqrt(Om * (1 + x) ** 3 + Ok * (1 + x) ** 2 + OL), 0, zz)[0]
            if Ok > 1e-9:
                Dm = np.sinh(np.sqrt(Ok) * Dc) / np.sqrt(Ok)
            else:
                Dm = Dc
            out.append(DH * Dm * (1 + zz))
        return np.array(out)
    milne = dl(0, 0)
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.5))
    for (Om, OL), col, lab in (((0.3, 0.7), BLUE, r'flat, $\Omega_m=0.3,\ \Omega_\Lambda=0.7$'),
                               ((1, 0), RED, r'matter only, $\Omega_m=1$'), ((0, 0), GREY, 'empty (coasting)')):
        a1.plot(z, 5 * np.log10(dl(Om, OL) / milne), color=col, lw=2, label=lab)
    a1.axvline(0.5, color=GREY, ls=':')
    a1.set_xlabel('redshift z'); a1.set_ylabel('magnitude difference from empty universe')
    a1.set_title('supernova Hubble diagram: accelerating = fainter', fontsize=9); a1.legend(fontsize=7.5)
    zz = np.linspace(0, 20, 300)
    Om, OL = 0.315, 0.685; tH = 977.79 / 67.4
    lb = [tH * quad(lambda x: 1 / ((1 + x) * np.sqrt(Om * (1 + x) ** 3 + OL)), 0, q)[0] for q in zz]
    a2.plot(zz, lb, color=GREEN, lw=2)
    a2.axhline(13.80, color=GREY, ls='--'); a2.text(14, 14.2, 'age 13.8 Gyr', fontsize=8)
    for q in (1, 3, 10):
        t = tH * quad(lambda x: 1 / ((1 + x) * np.sqrt(Om * (1 + x) ** 3 + OL)), 0, q)[0]
        a2.plot(q, t, 'o', color=GREEN); a2.annotate(f'z={q}: {t:.1f} Gyr', (q, t), xytext=(5, -12), textcoords='offset points', fontsize=7.5)
    a2.set_xlabel('redshift z'); a2.set_ylabel('lookback time (Gyr)'); a2.set_ylim(0, 15)
    a2.set_title('lookback time (Planck 2018 parameters)', fontsize=9)
    f.tight_layout()
    save('OCO-2-distances')


@fig('OCO-3-cmb')
def oco_cmb():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.5))
    h, k, c = 6.62607015e-34, 1.380649e-23, 2.99792458e8
    T = 2.72548
    nu = np.logspace(9, 12.5, 400)
    I = 2 * h * nu ** 3 / c ** 2 / np.expm1(h * nu / (k * T)) * 1e20
    a1.loglog(nu / 1e9, I, color=BLUE, lw=2, label='blackbody 2.725 K')
    a1.axvline(160.2, color=GREY, ls=':'); a1.text(175, 900, 'peak 160 GHz', fontsize=8)
    nupw = c / 0.0735
    Ipw = 2 * h * nupw ** 3 / c ** 2 / np.expm1(h * nupw / (k * 3.5)) * 1e20
    a1.errorbar([nupw / 1e9], [Ipw], fmt='s', color=RED, ms=6, label='Penzias–Wilson 1965 (7.35 cm, 3.5 ± 1 K)')
    a1.set_ylim(1e-2, 2e3); a1.set_xlabel('frequency (GHz)'); a1.set_ylabel(r'$I_\nu$ (10$^{-20}$ W m$^{-2}$ Hz$^{-1}$ sr$^{-1}$)')
    a1.set_title('cosmic microwave background spectrum', fontsize=9); a1.legend(fontsize=7.5, loc='lower center')
    Q = 1.293; tau = 878.4
    TMeV = np.logspace(np.log10(3), np.log10(0.06), 300)
    t = 1.32 / TMeV ** 2
    eq = np.exp(-Q / TMeV)
    frozen = np.where(TMeV > 0.72, eq, np.exp(-Q / 0.72) * np.exp(-(t - 1.32 / 0.72 ** 2) / tau))
    a2.semilogx(t, eq / (1 + eq), color=GREY, ls='--', lw=1.5, label=r'equilibrium $e^{-Q/kT}$')
    a2.semilogx(t, frozen / (1 + frozen), color=ORANGE, lw=2, label='freeze-out, then neutron decay')
    a2.axvline(180, color=GREY, ls=':'); a2.text(190, 0.35, 'deuterium\nbottleneck\nbreaks', fontsize=7.5)
    a2.set_xlabel('time after the Big Bang (s)'); a2.set_ylabel('neutron fraction n/(n+p)')
    a2.set_title('why the universe is 25% helium: Y = 2 n/(n+p)', fontsize=9); a2.legend(fontsize=7.5)
    f.tight_layout()
    save('OCO-3-cmb')



@fig('OHM-1-bands')
def ohm_bands():
    f, axs = plt.subplots(1, 3, figsize=(9.6, 3.4))
    titles = ['Schottky barrier (n-type, light doping)', 'ohmic: barrier below the band edge',
              'ohmic: heavy doping, thin barrier (tunneling)']
    for ax, title, mode in zip(axs, titles, ('schottky', 'accum', 'tunnel')):
        ax.add_patch(Rectangle((-1.0, -2.0), 1.0, 2.0, fc='#d8dee9', ec='none'))
        ax.plot([-1, 0], [0, 0], color=INK, lw=1.2)
        ax.text(-0.5, 0.12, r'$E_F$ (metal)', ha='center', fontsize=8)
        x = np.linspace(0, 3, 300)
        if mode == 'schottky':
            W = 1.6; Ec = np.where(x < W, 0.3 + 0.7 * (1 - x / W) ** 2, 0.3)
        elif mode == 'accum':
            Ec = 0.3 - 0.25 * np.exp(-x / 0.3)
        else:
            W = 0.18; Ec = np.where(x < W, 0.3 + 0.7 * (1 - x / W) ** 2, 0.3)
        Ec = Ec - 0.25 if mode != 'accum' else Ec - 0.25
        ax.plot(x, Ec, color=BLUE, lw=2); ax.plot(x, Ec - 1.12, color=RED, lw=2)
        ax.plot([0, 3], [0, 0], color=INK, ls='--', lw=1)
        ax.text(3.02, Ec[-1], r'$E_c$', color=BLUE, fontsize=9, va='center')
        ax.text(3.02, Ec[-1] - 1.12, r'$E_v$', color=RED, fontsize=9, va='center')
        ax.text(3.02, -0.16, r'$E_F$', fontsize=9, va='center')
        if mode == 'schottky':
            ax.annotate('', (0.05, Ec[0]), (0.05, 0), arrowprops=dict(arrowstyle='<->', color=GREEN))
            ax.text(0.12, Ec[0] / 2, r'$\Phi_B$', color=GREEN, fontsize=10)
            ax.annotate('', (0, 1.0), (1.6, 1.0), arrowprops=dict(arrowstyle='<->', color=GREY))
            ax.text(0.8, 1.05, 'depletion W', ha='center', fontsize=7.5, color=GREY)
        if mode == 'tunnel':
            ax.add_patch(FancyArrowPatch((-0.3, -0.05), (0.6, -0.05), arrowstyle='-|>', mutation_scale=10, color=GREEN))
            ax.text(0.7, -0.35, 'electrons tunnel\nthrough a few nm', fontsize=7.5, color=GREEN)
        if mode == 'accum':
            ax.add_patch(FancyArrowPatch((-0.3, 0.2), (1.2, 0.2), arrowstyle='<|-|>', mutation_scale=10, color=GREEN))
            ax.text(0.2, 0.32, 'no barrier', fontsize=7.5, color=GREEN)
        ax.text(-0.5, -1.0, 'metal', ha='center', fontsize=8)
        ax.text(1.8, -0.9, 'semiconductor', ha='center', fontsize=8)
        ax.set_xlim(-1.1, 3.5); ax.set_ylim(-1.8, 1.3); ax.axis('off')
        ax.set_title(title, fontsize=8.5)
    f.tight_layout()
    save('OHM-1-bands')


@fig('OHM-2-barrier')
def ohm_barrier():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.5))
    k = 8.617333e-5; T = 300; kT = k * T; A = 112
    V = np.linspace(-0.3, 0.3, 400)
    for phi, col, lab in ((0.72, RED, r'$\Phi_B=0.72$ eV (Al on lightly doped n-Si)'),
                          (0.30, ORANGE, r'$\Phi_B=0.30$ eV'), (0.10, GREEN, r'$\Phi_B=0.10$ eV')):
        Js = A * T ** 2 * np.exp(-phi / kT)
        J = Js * (np.exp(V / kT) - 1)
        a1.semilogy(V, np.abs(J) + 1e-30, color=col, lw=2, label=lab)
    a1.set_ylim(1e-8, 1e8)
    a1.set_xlabel('applied voltage (V)'); a1.set_ylabel(r'|current density| (A/cm$^2$)')
    a1.set_title('thermionic emission J = J_s (exp(qV/kT) - 1):\nevery 0.06 eV less barrier = 10x more current', fontsize=8.5)
    a1.legend(fontsize=7.5, loc='upper left')
    wf = {'Ti': (4.33, 0.50), 'Ag': (4.26, 0.78), 'Al': (4.28, 0.72), 'W': (4.55, 0.67), 'Cu': (4.65, 0.58),
          'Au': (5.10, 0.80), 'Pt': (5.65, 0.90)}
    x = np.linspace(4.0, 5.9, 10)
    a2.plot(x, x - 4.05, color=GREY, ls='--', lw=1.5, label=r'Schottky–Mott: $\Phi_B=\Phi_m-\chi$')
    for m, (w, b) in wf.items():
        a2.plot(w, b, 'o', color=BLUE); a2.annotate(m, (w, b), xytext=(4, 3), textcoords='offset points', fontsize=8)
    a2.axhline(1.12, color=RED, lw=0.8); a2.text(4.02, 1.15, 'band gap of Si', fontsize=7.5, color=RED)
    a2.set_xlabel('metal work function (eV)'); a2.set_ylabel('barrier height on n-Si (eV)')
    a2.set_ylim(0, 1.9); a2.legend(fontsize=7.5, loc='upper left')
    a2.set_title('Fermi-level pinning: measured barriers barely follow the metal', fontsize=8.5)
    f.tight_layout()
    save('OHM-2-barrier')


@fig('OHM-3-rhoc')
def ohm_rhoc():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.5))
    k = 8.617333e-5; T = 300; kT = k * T; A = 112; hb = 1.054571817e-34
    N = np.logspace(15, 20.5, 300)
    E00 = hb / 2 * np.sqrt(N * 1e6 / (0.26 * 9.1093837e-31 * 11.7 * 8.8541878128e-12))
    E0 = E00 / np.tanh(E00 / kT)
    for phi, col in ((0.72, RED), (0.5, ORANGE), (0.3, GREEN)):
        rho = kT / (A * T ** 2) * np.exp(phi / E0)
        a1.loglog(N, rho, color=col, lw=2, label=rf'$\Phi_B$ = {phi} eV')
    a1.axvline(1.3e19, color=GREY, ls=':'); a1.text(1.5e19, 1e3, r'$E_{00}=kT$', fontsize=8)
    a1.set_xlabel(r'donor concentration $N_D$ (cm$^{-3}$)'); a1.set_ylabel(r'specific contact resistivity (Ω cm$^2$)')
    a1.set_title('heavy doping turns a barrier into a tunnel\n(simplified thermionic-field model, n-Si)', fontsize=8.5)
    a1.legend(fontsize=7.5); a1.set_ylim(1e-9, 1e5)
    L = np.array([5, 10, 20, 40]); R = 2 + 100 * L / 100
    a2.plot(L, R, 'o', color=BLUE, ms=7, label='measured total resistance (example)')
    xx = np.linspace(-4, 45, 10)
    a2.plot(xx, 2 + xx, color=BLUE, lw=1.2)
    a2.axhline(0, color=GREY, lw=0.6); a2.axvline(0, color=GREY, lw=0.6)
    a2.plot(0, 2, 's', color=RED); a2.annotate(r'intercept $2R_c$ = 2 Ω', (0, 2), xytext=(14, 4), textcoords='data', fontsize=8, color=RED, arrowprops=dict(arrowstyle='->', color=RED))
    a2.plot(-2, 0, 's', color=GREEN); a2.annotate(r'$-2L_T$ = −2 µm', (-2, 0), xytext=(14, -4.5), textcoords='data', fontsize=8, color=GREEN, arrowprops=dict(arrowstyle='->', color=GREEN)); a2.set_ylim(-7, 47)
    a2.set_xlabel('gap between contacts L (µm)'); a2.set_ylabel('total resistance (Ω)')
    a2.set_title(r'transmission-line method: $R_T=2R_c+R_{sh}L/W$', fontsize=8.5); a2.legend(fontsize=7.5, loc='upper left')
    f.tight_layout()
    save('OHM-3-rhoc')



@fig('OPL-1-vortices')
def opl_vortices():
    f, ax = plt.subplots(figsize=(7.4, 4.2))
    R = 0.85
    centers = []
    for i in range(5):
        for j in range(3):
            x = i * np.sqrt(3) * R + (np.sqrt(3) * R / 2 if j % 2 else 0); y = j * 1.5 * R
            centers.append((x, y))
    for (x, y) in centers:
        ang = np.linspace(0, 2 * np.pi, 7) + np.pi / 6
        ax.add_patch(Polygon(np.c_[x + R * np.cos(ang), y + R * np.sin(ang)], closed=True, fc='#eef3fb', ec=BLUE, lw=1.2))
        ax.add_patch(Arc((x, y), 0.9, 0.9, theta1=30, theta2=320, color=BLUE, lw=1.2))
        ax.add_patch(FancyArrowPatch((x + 0.45 * np.cos(np.radians(320)), y + 0.45 * np.sin(np.radians(320))),
                                     (x + 0.45 * np.cos(np.radians(335)), y + 0.45 * np.sin(np.radians(335))),
                                     arrowstyle='-|>', mutation_scale=9, color=BLUE))
        ax.plot(x, y, 'o', color=BLUE, ms=2)
    for (x, y) in centers:
        for a in np.radians(np.arange(30, 390, 60)):
            px, py = x + R * np.cos(a), y + R * np.sin(a)
            ax.add_patch(Circle((px, py), 0.08, fc=ORANGE, ec=INK, lw=0.5, zorder=3))
    ax.text(3.9, -1.25, 'hexagonal cells: molecular vortices spinning about the magnetic field (out of the page)',
            ha='center', fontsize=8.5, color=BLUE)
    ax.text(3.9, 3.55, 'small orange particles: "idle wheels" between the vortices — their motion is the electric current',
            ha='center', fontsize=8.5, color=ORANGE)
    ax.set_xlim(-1.2, 8.8); ax.set_ylim(-1.5, 3.8); ax.set_aspect('equal'); ax.axis('off')
    f.tight_layout()
    save('OPL-1-vortices')


@fig('OPL-2-displacement')
def opl_disp():
    f, ax = plt.subplots(figsize=(7.4, 3.6))
    ax.plot([-4, -0.6], [0, 0], color=INK, lw=2.5); ax.plot([0.6, 4], [0, 0], color=INK, lw=2.5)
    ax.add_patch(Rectangle((-0.65, -1.2), 0.12, 2.4, fc=GREY, ec=INK))
    ax.add_patch(Rectangle((0.53, -1.2), 0.12, 2.4, fc=GREY, ec=INK))
    for yy in (-0.8, -0.4, 0, 0.4, 0.8):
        ax.add_patch(FancyArrowPatch((-0.5, yy), (0.5, yy), arrowstyle='-|>', mutation_scale=8, color=GREEN, lw=1))
    ax.add_patch(FancyArrowPatch((-3.5, 0.15), (-2.5, 0.15), arrowstyle='-|>', mutation_scale=12, color=RED))
    ax.text(-3.0, 0.3, 'I', color=RED, fontsize=12, ha='center')
    ax.add_patch(Arc((-2.0, 0), 0.5, 2.2, color=BLUE, lw=2))
    ax.text(-2.0, 1.3, 'Ampère loop', ha='center', fontsize=8.5, color=BLUE)
    ax.plot([-2.0, -2.0], [-1.1, 1.1], color=BLUE, ls=':', lw=1.5)
    ax.text(-2.0, -1.55, 'surface 1 (flat): pierced by I', ha='center', fontsize=8, color=BLUE)
    t = np.linspace(-np.pi / 2, np.pi / 2, 100)
    ax.plot(-2.0 + 2.0 * np.cos(t), 1.1 * np.sin(t), color=ORANGE, ls='--', lw=1.5)
    ax.text(1.0, -1.55, 'surface 2 (through the gap): no current, only changing E', ha='center', fontsize=8, color=ORANGE)
    ax.text(0, 1.45, r'$\varepsilon_0\,\partial E/\partial t$ fills the gap', ha='center', fontsize=9, color=GREEN)
    ax.set_xlim(-4.2, 4.2); ax.set_ylim(-1.9, 1.8); ax.set_aspect('equal'); ax.axis('off')
    f.tight_layout()
    save('OPL-2-displacement')


@fig('OPL-3-speeds')
def opl_speeds():
    f, ax = plt.subplots(figsize=(7.2, 3.4))
    names = ['Weber–Kohlrausch\nconstant (1856)', 'Maxwell 1862:\n1/sqrt(mu eps)', 'Fizeau 1849\n(toothed wheel)',
             'Foucault 1862\n(rotating mirror)', 'today (exact)']
    vals = [439450, 310740, 314858, 298000, 299792.458]
    cols = [GREY, BLUE, ORANGE, ORANGE, GREEN]
    ax.barh(range(5), vals, color=cols)
    for i, v in enumerate(vals):
        ax.text(v + 4000, i, f'{v:,.0f} km/s', va='center', fontsize=8.5)
    ax.set_yticks(range(5)); ax.set_yticklabels(names, fontsize=8)
    ax.set_xlim(0, 540000); ax.invert_yaxis()
    ax.set_xlabel('speed (km/s)')
    ax.set_title('the coincidence Maxwell noticed (Weber constant / sqrt 2 = speed of light)', fontsize=9)
    f.tight_layout()
    save('OPL-3-speeds')



@fig('OPR-1-expmap')
def opr_exp():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.8))
    th = np.pi / 2
    J = np.array([[0, -1], [1, 0]])
    a1.add_patch(Arc((0, 0), 2, 2, theta1=0, theta2=90, color=GREY, ls='--'))
    for N, c in ((1, RED), (2, ORANGE), (4, GREEN), (16, BLUE)):
        M = np.eye(2) + th / N * J
        v = np.array([1.0, 0.0]); pts = [v.copy()]
        for _ in range(N):
            v = M @ v; pts.append(v.copy())
        pts = np.array(pts)
        a1.plot(pts[:, 0], pts[:, 1], 'o-', color=c, ms=3, lw=1.2, label=f'N = {N}: end at ({pts[-1,0]:.2f}, {pts[-1,1]:.2f})')
    a1.plot(0, 1, '*', color=INK, ms=12, label='exact exp(θJ): (0, 1)')
    a1.set_aspect('equal'); a1.set_xlim(-1.9, 1.5); a1.set_ylim(-0.2, 2.6)
    a1.legend(fontsize=7, loc='upper left'); a1.set_title(r'rotation by 90° as $(I+\theta J/N)^N$', fontsize=9)
    x = np.linspace(-1, 2 * np.pi + 1, 400); a = 1.5
    a2.plot(x, np.sin(x), color=GREY, lw=1, label='f(x) = sin x')
    a2.plot(x, np.sin(x - a), color=INK, lw=2.5, label='f(x − a), a = 1.5')
    from math import factorial
    for nmax, c in ((1, RED), (3, ORANGE), (7, GREEN)):
        tot = np.zeros_like(x)
        for k in range(nmax + 1):
            dk = np.sin(x + k * np.pi / 2)
            tot += (-a) ** k / factorial(k) * dk
        a2.plot(x, tot, color=c, lw=1.4, ls='--', label=f'exp(−aD) to order {nmax}')
    a2.set_ylim(-2.5, 2.5); a2.legend(fontsize=7, loc='lower left')
    a2.set_title('translation = exponential of the derivative (Taylor series)', fontsize=9)
    f.tight_layout()
    save('OPR-1-expmap')


@fig('OPR-2-ccr')
def opr_ccr():
    N = 8
    a = np.diag(np.sqrt(np.arange(1, N)), 1)
    X = (a + a.T) / np.sqrt(2); P = (a - a.T) / (1j * np.sqrt(2))
    C = (X @ P - P @ X) / 1j
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.6))
    im = a1.imshow(C.real, cmap='RdBu_r', vmin=-7, vmax=7)
    for i in range(N):
        a1.text(i, i, f'{C[i,i].real:.0f}', ha='center', va='center', fontsize=8)
    a1.set_title(r'$[X,P]/i\hbar$ with the oscillator basis cut at 8 states', fontsize=9)
    a1.set_xticks(range(N)); a1.set_yticks(range(N)); f.colorbar(im, ax=a1, fraction=0.046)
    ns = np.arange(1, 41)
    a2.plot(ns, ns - 1, 'o', color=RED, ms=3, label='trace of [X,P] restricted to n states: 0 always')
    a2.plot(ns, np.zeros_like(ns), color=RED, lw=1)
    a2.plot(ns, ns, color=BLUE, lw=2, label=r'trace of $i\hbar I$ would be $n$ (in units of $i\hbar$)')
    a2.lines[0].set_data(ns, np.zeros_like(ns))
    a2.set_xlabel('matrix size n'); a2.set_ylabel(r'trace / $i\hbar$')
    a2.legend(fontsize=7.5); a2.set_title('why [x, p] = iħ needs infinite matrices', fontsize=9)
    f.tight_layout()
    save('OPR-2-ccr')


@fig('OPR-3-box')
def opr_box():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.4))
    x = np.linspace(0, 1, 400)
    for n, c in ((1, BLUE), (2, GREEN), (3, ORANGE)):
        a1.plot(x, 2 * np.sin(n * np.pi * x) ** 2 + 2.5 * (n - 1), color=c, lw=2)
        a1.text(1.02, 2.5 * (n - 1) + 0.3, f'n = {n}', color=c, fontsize=8)
    a1.set_xlabel('x / L'); a1.set_yticks([]); a1.set_title(r'probability densities $|\psi_n|^2$ in a box', fontsize=9)
    n = np.arange(1, 11)
    prod = np.sqrt(n ** 2 * np.pi ** 2 / 12 - 0.5)
    a2.plot(n, prod, 'o-', color=BLUE, label=r'$\Delta x\,\Delta p/\hbar=\sqrt{n^2\pi^2/12-1/2}$')
    a2.axhline(0.5, color=RED, ls='--', label=r'Robertson bound $1/2$')
    a2.annotate('n = 1: 0.568', (1, prod[0]), xytext=(2.2, 0.6), fontsize=8, arrowprops=dict(arrowstyle='->'))
    a2.set_xlabel('quantum number n'); a2.legend(fontsize=8); a2.set_ylim(0, 9.5)
    a2.set_title('uncertainty product in the box', fontsize=9)
    f.tight_layout()
    save('OPR-3-box')



@fig('OPU-1-kastler')
def opu_kastler():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.2, 3.8), gridspec_kw={'width_ratios': [1.1, 1]})
    for xm, lab, labu in ((-1, r'$m=-\frac{1}{2}$', r"$m'=-\frac{1}{2}$"), (1, r'$m=+\frac{1}{2}$', r"$m'=+\frac{1}{2}$")):
        a1.plot([xm - 0.4, xm + 0.4], [0, 0], color=INK, lw=2.5); a1.text(xm, -0.35, lab, ha='center', fontsize=10)
        a1.plot([xm - 0.4, xm + 0.4], [3, 3], color=INK, lw=2.5); a1.text(xm, 3.2, labu, ha='center', fontsize=10)
    a1.text(-2.1, 0, r'$^2S_{1/2}$', fontsize=10, va='center'); a1.text(-2.1, 3, r'$^2P_{1/2}$', fontsize=10, va='center')
    a1.add_patch(FancyArrowPatch((-1.25, 0.05), (0.75, 2.95), arrowstyle='-|>', mutation_scale=14, color=RED, lw=2.5))
    a1.text(-1.05, 1.7, r'$\sigma^+$ absorbed', color=RED, fontsize=9, rotation=55)
    a1.add_patch(FancyArrowPatch((1.08, 2.95), (1.08, 0.05), arrowstyle='-|>', mutation_scale=12, color=BLUE, lw=1.8, ls='--'))
    a1.text(1.15, 1.5, 'decay 1/3', color=BLUE, fontsize=9)
    a1.add_patch(FancyArrowPatch((1.0, 2.95), (-0.75, 0.08), arrowstyle='-|>', mutation_scale=12, color=GREEN, lw=1.5, ls='--'))
    a1.text(0.15, 0.95, 'decay 2/3', color=GREEN, fontsize=9, rotation=-55)
    a1.text(1, -0.85, 'dark state: no level\nwith m\' = 3/2 to absorb into', ha='center', fontsize=8, color=ORANGE)
    a1.set_xlim(-2.5, 2.3); a1.set_ylim(-1.4, 3.7); a1.axis('off')
    a1.set_title(r'Kastler pumping on the D1 line ($J=\frac{1}{2}\to J\'=\frac{1}{2}$, nuclear spin ignored)', fontsize=8.5)
    k = np.arange(0, 21)
    a2.semilogy(k, (2 / 3) ** k, 'o-', color=RED, label=r'left in $m=-\frac{1}{2}$ after k absorptions: $(2/3)^k$')
    r = np.logspace(-2, 2, 200)
    a3 = a2.twiny()
    a3.semilogx(r, (1 / 3) * r / ((1 / 3) * r + 1), color=BLUE, lw=2)
    a3.set_xlabel(r'pumping rate / relaxation rate  $R/\gamma$', color=BLUE, fontsize=8)
    a2.set_xlabel('number of absorbed photons k'); a2.set_ylabel('fraction (red, log)')
    a2.legend(fontsize=7.5, loc='lower left')
    a2.text(6, 0.012, r'steady polarisation $P=\frac{R/3}{R/3+\gamma}$ (blue)', fontsize=7.5, color=BLUE)
    f.tight_layout()
    save('OPU-1-kastler')


@fig('OPU-2-lasers')
def opu_lasers():
    f, axs = plt.subplots(1, 3, figsize=(9.6, 3.6), gridspec_kw={'width_ratios': [1, 1, 1.15]})
    def lev(ax, y, lab, x0=0, x1=1, c=INK):
        ax.plot([x0, x1], [y, y], color=c, lw=2.5); ax.text(x1 + 0.05, y, lab, va='center', fontsize=8)
    def arr(ax, x, y0, y1, c, ls='-'):
        ax.add_patch(FancyArrowPatch((x, y0), (x, y1), arrowstyle='-|>', mutation_scale=12, color=c, lw=2, ls=ls))
    a = axs[0]
    lev(a, 0, 'ground (1)'); lev(a, 2.3, 'laser level (2): τ = 3 ms'); lev(a, 3.1, 'pump bands (3)')
    arr(a, 0.2, 0, 3.1, GREEN); arr(a, 0.5, 3.1, 2.3, GREY, '--'); arr(a, 0.8, 2.3, 0, RED)
    a.text(0.85, 1.0, '694 nm', color=RED, fontsize=8); a.text(0.0, 1.5, 'pump', color=GREEN, fontsize=8, rotation=90)
    a.set_title('three-level (ruby)', fontsize=9); a.set_xlim(-0.2, 2.2); a.set_ylim(-0.4, 3.5); a.axis('off')
    a = axs[1]
    lev(a, 0, 'ground (0)'); lev(a, 0.6, 'lower laser level (1): empties in ns'); lev(a, 1.9, 'upper laser level (2): τ = 230 µs'); lev(a, 2.6, 'pump level (3)')
    arr(a, 0.2, 0, 2.6, GREEN); arr(a, 0.5, 2.6, 1.9, GREY, '--'); arr(a, 0.8, 1.9, 0.6, RED); arr(a, 0.95, 0.6, 0, GREY, '--')
    a.text(0.84, 1.15, '1064 nm', color=RED, fontsize=8); a.text(0.0, 1.0, '808 nm pump', color=GREEN, fontsize=8, rotation=90)
    a.set_title('four-level (Nd:YAG)', fontsize=9); a.set_xlim(-0.2, 2.2); a.set_ylim(-0.4, 3.5); a.axis('off')
    a = axs[2]
    W = np.logspace(-2, 2, 300)
    a.semilogx(W, -1 / (2 * W + 1), color=GREY, lw=2, label='two levels: never inverted')
    a.semilogx(W, (W - 1) / (W + 1), color=ORANGE, lw=2, label='three levels (ruby)')
    a.semilogx(W, W / (W + 1), color=BLUE, lw=2, label='four levels (Nd:YAG)')
    a.axhline(0, color=INK, lw=0.6)
    a.set_xlabel(r'pump rate × lifetime  $W\tau$'); a.set_ylabel(r'inversion $(N_2-N_1)/N$')
    a.set_ylim(-1.05, 1.05); a.legend(fontsize=7.5, loc='lower right')
    a.set_title('steady-state inversion (rate equations)', fontsize=9)
    f.tight_layout()
    save('OPU-2-lasers')


@fig('OPU-3-rfscan')
def opu_rf():
    f, ax = plt.subplots(figsize=(7.2, 3.3))
    B = np.linspace(-0.4, 2.8, 800)
    nu = 1.0; w = 0.04
    def dip(B0, depth):
        return depth * w ** 2 / ((B - B0) ** 2 + w ** 2)
    T = 1 - dip(0, 0.5) - dip(nu / 0.700, 0.28 * 0.6) - dip(nu / 0.4665, 0.72 * 0.6)
    ax.plot(B, T, color=BLUE, lw=2)
    ax.annotate('zero field: all\nsublevels degenerate', (0, 0.5), xytext=(0.25, 0.55), fontsize=8, arrowprops=dict(arrowstyle='->'))
    ax.annotate(r'$^{87}$Rb, $g_F=1/2$: 1.43 G', (1 / 0.7, 1 - 0.168), xytext=(0.95, 0.68), fontsize=8, arrowprops=dict(arrowstyle='->'))
    ax.annotate(r'$^{85}$Rb, $g_F=1/3$: 2.14 G', (1 / 0.4665, 1 - 0.432), xytext=(2.25, 0.62), fontsize=8, arrowprops=dict(arrowstyle='->'))
    ax.set_xlabel('magnetic field (gauss)'); ax.set_ylabel('transmitted pump light (relative)')
    ax.set_title('simulated undergraduate scan: RF fixed at 1 MHz, field swept', fontsize=9)
    ax.set_ylim(0.35, 1.05)
    f.tight_layout()
    save('OPU-3-rfscan')



@fig('ORB-1-conics')
def orb_conics():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.2, 3.9))
    p = 1.0
    for e, c, lab in ((0, BLUE, 'e = 0 circle'), (0.5, GREEN, 'e = 0.5 ellipse'), (1.0, ORANGE, 'e = 1 parabola'),
                      (1.5, RED, 'e = 1.5 hyperbola')):
        if e < 1:
            th = np.linspace(0, 2 * np.pi, 400)
        else:
            thmax = np.arccos(-1 / e) - 0.02 if e > 1 else np.pi - 0.35
            th = np.linspace(-thmax, thmax, 400)
        r = p / (1 + e * np.cos(th))
        a1.plot(r * np.cos(th), r * np.sin(th), color=c, lw=2, label=lab)
    a1.plot(0, 0, 'o', color=INK, ms=8); a1.text(0.05, -0.18, 'focus\n(planet)', fontsize=7.5)
    a1.set_aspect('equal'); a1.set_xlim(-2.3, 1.3); a1.set_ylim(-2.2, 2.2); a1.legend(fontsize=7.5, loc='upper left')
    a1.set_title(r'$r=p/(1+e\cos\theta)$, same semi-latus rectum p', fontsize=9)
    r = np.linspace(0.3, 6, 400); L = 1.0
    Ueff = -1 / r + L ** 2 / (2 * r ** 2)
    a2.plot(r, Ueff, color=INK, lw=2, label=r'$-\mu/r+h^2/2r^2$')
    a2.plot(r, -1 / r, color=GREY, ls=':', label=r'$-\mu/r$')
    for E, c, lab in ((-0.5, BLUE, 'circular (minimum)'), (-0.3, GREEN, 'elliptic: bounded'), (0.0, ORANGE, 'parabolic: E = 0'),
                      (0.25, RED, 'hyperbolic: E > 0')):
        ok = Ueff <= E + 1e-9
        rr = r[ok]
        if len(rr):
            a2.plot([rr.min(), rr.max() if E < 0 else 6], [E, E], color=c, lw=2, label=lab)
    a2.plot(1.0, -0.5, 'o', color=BLUE, ms=8)
    a2.set_ylim(-0.7, 0.5); a2.set_xlabel('r (units of p)'); a2.set_ylabel('specific energy')
    a2.legend(fontsize=7.5); a2.set_title('effective potential: energy decides the conic', fontsize=9)
    f.tight_layout()
    save('ORB-1-conics')


@fig('ORB-2-hohmann')
def orb_hohmann():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.2, 4.0))
    r1, r2 = 6678, 42164
    th = np.linspace(0, 2 * np.pi, 300)
    a1.add_patch(Circle((0, 0), 6378, fc='#cfe3f5', ec=BLUE))
    a1.plot(r1 * np.cos(th), r1 * np.sin(th), color=GREEN, lw=1.5, label='LEO 300 km')
    a1.plot(r2 * np.cos(th), r2 * np.sin(th), color=RED, lw=1.5, label='GEO 42 164 km')
    a = (r1 + r2) / 2; e = (r2 - r1) / (r2 + r1)
    t = np.linspace(0, np.pi, 200); rr = a * (1 - e ** 2) / (1 + e * np.cos(t))
    a1.plot(rr * np.cos(t), rr * np.sin(t), color=ORANGE, lw=2, ls='--', label='transfer ellipse (5.3 h)')
    a1.annotate('Δv₁ = 2.43 km/s', (r1, 0), xytext=(12000, -9000), fontsize=8, arrowprops=dict(arrowstyle='->'))
    a1.annotate('Δv₂ = 1.47 km/s', (-r2, 0), xytext=(-40000, -12000), fontsize=8, arrowprops=dict(arrowstyle='->'))
    a1.set_aspect('equal'); a1.set_xlim(-48000, 48000); a1.set_ylim(-46000, 46000); a1.axis('off')
    a1.legend(fontsize=7.5, loc='upper right'); a1.set_title('Hohmann transfer LEO → GEO (total 3.89 km/s)', fontsize=9)
    R = np.linspace(1.01, 60, 600)
    hoh = (np.sqrt(2 * R / (1 + R)) - 1) + (1 / np.sqrt(R)) * (1 - np.sqrt(2 / (1 + R)))
    a2.plot(R, hoh, color=ORANGE, lw=2, label='Hohmann')
    for Rb, c in ((15, GREY), (40, GREEN), (1e6, BLUE)):
        Rb_arr = np.maximum(Rb, R)
        bi = (np.sqrt(2 * Rb_arr / (1 + Rb_arr)) - 1) + np.sqrt(2 / Rb_arr) * (np.sqrt(1 / (1 + Rb_arr)) + np.sqrt(R / (R + Rb_arr)) * 0 + 0) * 0
        v1 = np.sqrt(2 * Rb_arr / (1 + Rb_arr)) - 1
        v2 = np.sqrt(2 / Rb_arr) * (np.sqrt(R / (R + Rb_arr)) - np.sqrt(1 / (1 + Rb_arr)))
        v3 = np.sqrt(2 * Rb_arr / (R * (R + Rb_arr))) - 1 / np.sqrt(R)
        lab = 'bi-elliptic, intermediate → ∞' if Rb > 1e5 else f'bi-elliptic, intermediate = {Rb}'
        a2.plot(R, v1 + v2 + np.abs(v3), color=c, lw=1.5, ls='--', label=lab)
    a2.axvline(11.94, color=GREY, lw=0.8, ls=':'); a2.axvline(15.58, color=GREY, lw=0.8, ls=':')
    a2.text(12.2, 0.32, '11.94', fontsize=7.5); a2.text(15.9, 0.34, '15.58', fontsize=7.5)
    a2.set_xlabel(r'radius ratio $r_2/r_1$'); a2.set_ylabel(r'total $\Delta v\,/\,v_{\rm circ}(r_1)$')
    a2.set_ylim(0.3, 0.6); a2.legend(fontsize=7); a2.set_title('Hohmann vs bi-elliptic', fontsize=9)
    f.tight_layout()
    save('ORB-2-hohmann')


@fig('ORB-3-kepler')
def orb_kepler():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.2, 3.7))
    E = np.linspace(0, 2 * np.pi, 400)
    for e, c in ((0, GREY), (0.5, BLUE), (0.9, RED)):
        a1.plot(E - e * np.sin(E), E, color=c, lw=2, label=f'e = {e}')
    a1.plot(1.0, 1.4987, 'o', color=BLUE); a1.annotate('M = 1, e = 0.5 → E = 1.4987', (1.0, 1.4987), xytext=(1.6, 0.6), fontsize=8,
                                                     arrowprops=dict(arrowstyle='->'))
    a1.set_xlabel('mean anomaly M (rad) — proportional to time'); a1.set_ylabel('eccentric anomaly E (rad)')
    a1.legend(fontsize=8); a1.set_title(r'Kepler equation $M=E-e\sin E$', fontsize=9)
    n = 2 * np.pi; t = np.linspace(0, 2, 500); dv = 1.0
    x = 2 * dv / n * (1 - np.cos(n * t)); y = 4 * dv / n * np.sin(n * t) - 3 * dv * t
    a2.plot(y, x, color=ORANGE, lw=2)
    a2.plot(0, 0, '*', color=RED, ms=12, label='target (and chaser at the burn)')
    for k in (1, 2):
        a2.plot(-3 * k, 0, 'o', color=ORANGE); a2.text(-3 * k, -0.08, f'after {k} orbit' + ('s' if k > 1 else ''), fontsize=7.5, ha='center', va='top')
    a2.annotate('', (0.5, 0.0), (0, 0), arrowprops=dict(arrowstyle='->', color=GREEN, lw=2)); a2.text(0.1, 0.05, 'push forward', color=GREEN, fontsize=7.5)
    a2.set_xlabel(r'along-track position (units of $\Delta v\,T$, + = ahead)'); a2.set_ylabel(r'radial (units of $\Delta v\,T$, + = up)')
    a2.set_ylim(-0.25, 0.8); a2.legend(fontsize=7.5, loc='upper left')
    a2.set_title('rendezvous paradox: speeding up makes you fall behind', fontsize=9)
    f.tight_layout()
    save('ORB-3-kepler')



@fig('OLR-1-spectra')
def olr_spectra():
    h, c, k = 6.62607015e-34, 2.99792458e8, 1.380649e-23
    lam = np.logspace(-7, -3.7, 600)
    def B(T):
        return 2 * h * c ** 2 / lam ** 5 / np.expm1(h * c / (lam * k * T))
    f, ax = plt.subplots(figsize=(7.6, 3.5))
    sun = B(5772) * np.pi * (6.957e8 / 1.496e11) ** 2 * (1 - 0.29) / 4
    earth = B(255) * np.pi
    ax.fill_between(lam * 1e6, lam * sun / np.max(lam * sun), color=ORANGE, alpha=0.5, label='sunlight (5772 K)')
    ax.fill_between(lam * 1e6, lam * earth / np.max(lam * earth), color=RED, alpha=0.4, label='Earth (255 K)')
    ax.axvline(4, color=INK, ls='--'); ax.text(4.3, 0.9, '4 µm', fontsize=9)
    ax.set_xscale('log'); ax.set_xlim(0.1, 200)
    ax.set_xlabel('wavelength (µm)'); ax.set_ylabel('normalised spectral flux per log λ')
    ax.text(0.65, 1.03, 'peak ≈ 0.65 µm (per log λ)', ha='center', fontsize=8); ax.text(15, 1.03, 'peak ≈ 15 µm (per log λ)', ha='center', fontsize=8)
    ax.set_ylim(0, 1.12); ax.legend(fontsize=8, loc='center right')
    ax.set_title('shortwave in, longwave out: under 1% overlap beyond 4 µm', fontsize=9)
    f.tight_layout()
    save('OLR-1-spectra')


@fig('OLR-2-olrspec')
def olr_spec():
    h, c, k = 6.62607015e-34, 2.99792458e8, 1.380649e-23
    nu = np.linspace(100, 2000, 1500)
    def Bn(T):
        nn = nu * 100
        return 2 * h * c ** 2 * nn ** 3 / np.expm1(h * c * nn / (k * T)) * 100 * np.pi * 1e3
    Te = np.full_like(nu, 288.0)
    Te = np.where(nu < 550, 260 - 0 * nu, Te)
    co2 = np.exp(-((nu - 667) / 55) ** 2)
    Te = np.where((nu > 550) & (nu < 800), 288 - (288 - 220) * np.clip(co2 * 1.4, 0, 1), Te)
    Te = np.where((nu > 1000) & (nu < 1070), 255, Te)
    Te = np.where(nu > 1300, 258, Te)
    olr = Bn(Te)
    f, ax = plt.subplots(figsize=(7.8, 3.6))
    ax.plot(nu, Bn(288), color=GREY, lw=1.5, label='blackbody 288 K (surface)')
    ax.plot(nu, Bn(220), color=BLUE, lw=1.2, ls='--', label='blackbody 220 K (tropopause)')
    ax.fill_between(nu, 0, olr, color=RED, alpha=0.35, label='outgoing (schematic)')
    ax.fill_between(nu, olr, Bn(288), color=ORANGE, alpha=0.25, label='greenhouse effect')
    mx = np.max(Bn(288))
    ax.text(667, 0.08 * mx, r'CO$_2$ 15 µm', ha='center', fontsize=8); ax.text(1035, 0.45 * mx, r'O$_3$', ha='center', fontsize=8)
    ax.text(900, 0.4 * mx, 'window\n8–12 µm', ha='center', fontsize=8); ax.text(300, 0.3 * mx, r'H$_2$O rotation', ha='center', fontsize=8)
    ax.text(1600, 0.1 * mx, r'H$_2$O 6.3 µm', ha='center', fontsize=8)
    ax.set_xlabel(r'wavenumber (cm$^{-1}$)'); ax.set_ylabel(r'flux density (mW m$^{-2}$ per cm$^{-1}$)')
    ax.legend(fontsize=7.5); ax.set_xlim(100, 2000); ax.set_ylim(0, 1.15 * np.max(Bn(288)))
    ax.set_title('clear-sky outgoing longwave spectrum (schematic emission temperatures)', fontsize=9)
    f.tight_layout()
    save('OLR-2-olrspec')


@fig('OLR-3-models')
def olr_models():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.6))
    eps = np.linspace(0, 1, 200); Te = 255.5
    a1.plot(eps, Te * (2 / (2 - eps)) ** 0.25, color=BLUE, lw=2)
    a1.axhline(288, color=RED, ls='--'); a1.text(0.02, 289.5, 'observed mean 288 K', fontsize=8, color=RED)
    a1.plot(0.771, 288, 'o', color=RED); a1.annotate('ε = 0.77', (0.771, 288), xytext=(0.5, 296), fontsize=8, arrowprops=dict(arrowstyle='->'))
    a1.set_xlabel('long-wave emissivity of the atmosphere layer ε'); a1.set_ylabel('surface temperature (K)')
    a1.set_title(r'one-layer model: $T_s=T_e\,[2/(2-\varepsilon)]^{1/4}$', fontsize=9)
    z = np.linspace(0, 12, 100); T = 288 - 6.5 * z
    a2.plot(T, z, color=INK, lw=2, label='troposphere, lapse rate 6.5 K/km')
    a2.axhline(5.08, color=BLUE, ls='--'); a2.text(222, 5.25, 'mean emission level 5.1 km (255 K)', fontsize=8, color=BLUE)
    a2.axhline(5.08 + 0.15, color=RED, ls=':'); a2.text(222, 3.9, r'after 2×CO$_2$: +150 m, 1 K colder', fontsize=8, color=RED)
    a2.set_xlabel('temperature (K)'); a2.set_ylabel('altitude (km)'); a2.legend(fontsize=7.5, loc='upper right')
    a2.set_title('why "saturation" does not stop the greenhouse effect', fontsize=9)
    f.tight_layout()
    save('OLR-3-models')



@fig('PNJ-1-equilibrium')
def pnj_eq():
    eps = 11.7 * 8.8541878128e-14; q = 1.602176634e-19; kT = 0.025852
    NA, ND, ni = 1e17, 1e15, 1e10
    Vbi = kT * np.log(NA * ND / ni ** 2)
    W = np.sqrt(2 * eps * Vbi * (NA + ND) / (q * NA * ND)); xn = W * NA / (NA + ND); xp = W * ND / (NA + ND)
    x = np.linspace(-0.5e-4, 2.0e-4, 2000)
    rho = np.where((x > -xp) & (x < 0), -q * NA, 0) + np.where((x >= 0) & (x < xn), q * ND, 0)
    E = np.where((x > -xp) & (x < 0), -q * NA * (x + xp) / eps, 0) + np.where((x >= 0) & (x < xn), -q * ND * (xn - x) / eps, 0)
    V = np.zeros_like(x); dx = x[1] - x[0]; V = -np.cumsum(E) * dx; V -= V[0]
    f, axs = plt.subplots(2, 2, figsize=(9.2, 5.2))
    um = x * 1e4
    axs[0, 0].plot(um, rho / q, color=INK, lw=2); axs[0, 0].set_yscale('symlog', linthresh=1e14)
    axs[0, 0].set_title(r'net charge density $\rho/q$ (cm$^{-3}$)', fontsize=9)
    axs[0, 1].plot(um, E / 1e3, color=RED, lw=2); axs[0, 1].set_title('electric field (kV/cm)', fontsize=9)
    axs[0, 1].annotate(f'peak {abs(E.min())/1e3:.1f} kV/cm', (0, E.min() / 1e3), xytext=(0.4, -12), fontsize=8, arrowprops=dict(arrowstyle='->'))
    axs[1, 0].plot(um, V, color=BLUE, lw=2); axs[1, 0].set_title(f'potential (V): built-in {Vbi:.3f} V', fontsize=9)
    n = np.where(x < 0, ni ** 2 / NA * np.exp(V / kT), ND * np.exp((V - Vbi) / kT))
    pc = ni ** 2 / n
    axs[1, 1].semilogy(um, n, color=BLUE, lw=2, label='electrons')
    axs[1, 1].semilogy(um, pc, color=RED, lw=2, label='holes')
    axs[1, 1].set_title(r'carrier concentrations (cm$^{-3}$), $np=n_i^2$', fontsize=9); axs[1, 1].legend(fontsize=8)
    for a in axs.flat:
        a.axvspan(-xp * 1e4, xn * 1e4, color=GREY, alpha=0.12); a.axvline(0, color=GREY, lw=0.6)
        a.set_xlabel('x (µm): p side (1e17) left, n side (1e15) right', fontsize=8)
    f.suptitle(f'one-sided silicon junction: depletion width {W*1e4:.3f} µm, almost all of it on the lightly doped n side', fontsize=9)
    f.tight_layout()
    save('PNJ-1-equilibrium')


@fig('PNJ-2-bands')
def pnj_bands():
    f, axs = plt.subplots(1, 3, figsize=(9.6, 3.4), sharey=True)
    x = np.linspace(-3, 3, 400)
    for ax, V, title in zip(axs, (0, 0.4, -0.8), ('equilibrium', 'forward bias (+0.4 V)', 'reverse bias (−0.8 V)')):
        Ecp = 0.97; Ecn = 0.25 + V
        barrier = Ecp - Ecn
        w = 0.5 * np.sqrt(max(barrier, 0.05) / 0.72)
        Ec = Ecp + (Ecn - Ecp) * (0.5 + 0.5 * np.tanh(x / w))
        ax.plot(x, Ec, color=BLUE, lw=2); ax.plot(x, Ec - 1.12, color=RED, lw=2)
        ax.plot([-3, -0.4], [0, 0], color=INK, ls='--', lw=1); ax.plot([0.4, 3], [V, V], color=INK, ls='--', lw=1)
        ax.text(-2.9, 0.05, r'$E_{F}$ (p)', fontsize=8); ax.text(2.0, V + 0.05, r'$E_{F}$ (n)', fontsize=8)
        ax.text(-2.9, Ecp + 0.05, r'$E_c$', fontsize=8, color=BLUE); ax.text(-2.9, Ecp - 1.12 + 0.05, r'$E_v$', fontsize=8, color=RED)
        ax.annotate('', (0.9, Ecp), (0.9, Ecn), arrowprops=dict(arrowstyle='<->', color=GREEN))
        ax.text(1.0, (Ecp + Ecn) / 2, f'{barrier:.2f} eV', fontsize=8, color=GREEN)
        if V != 0:
            ax.annotate('', (2.6, 0), (2.6, V), arrowprops=dict(arrowstyle='<->', color=ORANGE))
            ax.text(2.65, V / 2, f'qV', fontsize=8, color=ORANGE)
        ax.set_title(title, fontsize=9); ax.set_xticks([]); ax.set_xlabel('p side        |        n side')
    axs[0].set_ylabel('electron energy (eV)')
    f.suptitle('band diagrams: the applied voltage splits the Fermi levels by qV and changes the barrier to 0.72 − V eV', fontsize=9)
    f.tight_layout()
    save('PNJ-2-bands')


@fig('PNJ-3-iv')
def pnj_iv():
    kT = 0.025852; Is = 5.6e-15
    f, (a1, a2, a3) = plt.subplots(1, 3, figsize=(10.0, 3.4))
    V = np.linspace(-1, 0.75, 600)
    I = Is * (np.exp(V / kT) - 1)
    a1.plot(V, I * 1e3, color=BLUE, lw=2); a1.set_ylim(-0.5, 5); a1.axhline(0, color=GREY, lw=0.6); a1.axvline(0, color=GREY, lw=0.6)
    a1.set_xlabel('V (V)'); a1.set_ylabel('I (mA)'); a1.set_title('Shockley diode, 100 µm × 100 µm', fontsize=9)
    a1.annotate('0.7 V: 3.2 mA', (0.7, 3.2), xytext=(0.0, 3.5), fontsize=8, arrowprops=dict(arrowstyle='->'))
    Vf = np.linspace(0.2, 0.75, 200)
    a2.semilogy(Vf, Is * np.exp(Vf / kT), color=BLUE, lw=2, label='ideal (n = 1)')
    a2.semilogy(Vf, 1e-12 * np.exp(Vf / (2 * kT)), color=ORANGE, lw=1.5, ls='--', label='recombination (n = 2)')
    a2.set_xlabel('forward V (V)'); a2.set_ylabel('I (A)'); a2.legend(fontsize=7.5)
    a2.set_title('59.5 mV per decade at 300 K', fontsize=9)
    eps = 11.7 * 8.8541878128e-14; q = 1.602176634e-19; ND = 1e15; Vbi = 0.714
    Vr = np.linspace(-10, 0.3, 200)
    C = eps / np.sqrt(2 * eps * (Vbi - Vr) / (q * ND))
    a3.plot(Vr, 1 / C ** 2 / 1e16, color=GREEN, lw=2)
    a3.plot(Vbi, 0, 'o', color=RED); a3.annotate('intercept = built-in potential', (Vbi, 0), xytext=(-8, 0.4), fontsize=8, arrowprops=dict(arrowstyle='->'))
    a3.set_xlabel('V (V)'); a3.set_ylabel(r'$1/C^2$ (10$^{16}$ cm$^4$/F$^2$)')
    a3.set_title(r'C–V: slope gives the doping $N_D$', fontsize=9)
    f.tight_layout()
    save('PNJ-3-iv')



@fig('PDC-1-survival')
def pdc_surv():
    rng = np.random.default_rng(7)
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.5))
    tau = 2.197
    t = rng.exponential(tau, 20000)
    a1.hist(t, bins=60, range=(0, 15), color=BLUE, alpha=0.6, label='20 000 simulated decays')
    tt = np.linspace(0, 15, 200)
    a1.plot(tt, 20000 * 0.25 * np.exp(-tt / tau) / tau, color=RED, lw=2, label=r'$N_0\,e^{-t/\tau}/\tau$, τ = 2.197 µs')
    a1.set_xlabel('decay time (µs), muon at rest'); a1.set_ylabel('decays per 0.25 µs'); a1.legend(fontsize=8)
    a1.set_title('a Poisson process: exponential survival', fontsize=9)
    tt = np.linspace(0, 300, 400)
    a2.semilogy(tt, np.exp(-tt / tau), color=GREY, lw=2, label='at rest: τ = 2.197 µs')
    a2.semilogy(tt, np.exp(-tt / 64.38), color=BLUE, lw=2, label='γ = 29.30: γτ = 64.38 µs (theory)')
    a2.errorbar([64.419], [np.exp(-1)], xerr=[0.058], fmt='o', color=RED, ms=5, label='CERN storage ring 1977: 64.419 ± 0.058 µs')
    a2.set_ylim(1e-4, 1.5); a2.set_xlabel('lab time (µs)'); a2.set_ylabel('surviving fraction')
    a2.legend(fontsize=7.5); a2.set_title('time dilation of circulating muons', fontsize=9)
    f.tight_layout()
    save('PDC-1-survival')


@fig('PDC-2-zline')
def pdc_z():
    M = 91.1876; Gee = 0.08392; Ghad = 1.7444; Gnu = 0.1672; Gvis = 2.4952 - 3 * Gnu
    rs = np.linspace(87, 95, 400); s_ = rs ** 2
    f, ax = plt.subplots(figsize=(7.0, 3.6))
    for N, c in ((2, GREEN), (3, RED), (4, BLUE)):
        G = Gvis + N * Gnu
        sig0 = 12 * np.pi * Gee * Ghad / (M ** 2 * G ** 2) * 3.894e5
        sig = sig0 * s_ * G ** 2 / ((s_ - M ** 2) ** 2 + s_ ** 2 * G ** 2 / M ** 2)
        ax.plot(rs, sig, color=c, lw=2, label=f'{N} light neutrino species (Γ = {G*1000:.0f} MeV)')
    ax.set_xlabel('collision energy √s (GeV)'); ax.set_ylabel('σ(e⁺e⁻ → hadrons) (nb)')
    ax.legend(fontsize=8); ax.set_title('Breit–Wigner resonance of the Z (no radiative corrections)', fontsize=9)
    f.tight_layout()
    save('PDC-2-zline')


@fig('PDC-3-kinematics')
def pdc_kin():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.4))
    x = np.linspace(0, 1, 300)
    a1.plot(x * 52.8, 6 * x ** 2 * (3 - 2 * x) / 6, color=BLUE, lw=2, label=r'muon → e ν ν̄: Michel spectrum $x^2(3-2x)$')
    a1.axvline(29.79 * 0 + 4.12, color=RED, lw=3, label='pion → μ ν: one line, T = 4.12 MeV')
    a1.set_xlabel('kinetic energy of the charged daughter (MeV)'); a1.set_ylabel('relative rate')
    a1.legend(fontsize=7.5, loc='upper left'); a1.set_title('two-body: one energy; three-body: a spectrum', fontsize=9)
    th = np.linspace(0, np.pi, 300)
    bstar = 0.99
    for g, c in ((1.0, GREY), (2.0, GREEN), (5.0, ORANGE), (20.0, RED)):
        b = np.sqrt(1 - 1 / g ** 2)
        thl = np.arctan2(np.sin(th), g * (b / bstar + np.cos(th)))
        a2.plot(np.degrees(th), np.degrees(thl), color=c, lw=2, label=f'γ = {g:g}')
    a2.set_xlabel('angle in the parent rest frame (deg)'); a2.set_ylabel('angle in the lab (deg)')
    a2.legend(fontsize=8); a2.set_title(r"$\tan\theta'=\sin\theta/[\gamma(\beta/\beta^*+\cos\theta)]$, β* = 0.99", fontsize=9)
    f.tight_layout()
    save('PDC-3-kinematics')



@fig('PNU-1-fluct')
def pnu_fluct():
    rng = np.random.default_rng(11)
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.5))
    N = np.logspace(0, 23, 200)
    a1.loglog(N, 1 / np.sqrt(N), color=BLUE, lw=2)
    for n, lab in ((2.47e7, '1 µm³ of air'), (2.47e16, '1 mm³'), (2.47e22, '1 litre')):
        a1.plot(n, 1 / np.sqrt(n), 'o', color=RED); a1.annotate(lab, (n, 1 / np.sqrt(n)), xytext=(5, 5), textcoords='offset points', fontsize=8)
    a1.set_xlabel('mean number of molecules ⟨N⟩'); a1.set_ylabel(r'relative fluctuation $\Delta N/\langle N\rangle$')
    a1.set_title(r'ideal gas: $\Delta N=\sqrt{\langle N\rangle}$', fontsize=9)
    counts = rng.binomial(100000, 100 / 100000, size=20000)
    k = np.arange(60, 141)
    a2.hist(counts, bins=np.arange(59.5, 141.5), color=BLUE, alpha=0.6, density=True, label='molecules in a small box (simulation)')
    from math import lgamma
    pois = np.exp(k * np.log(100) - 100 - np.array([lgamma(x + 1) for x in k]))
    a2.plot(k, pois, color=RED, lw=2, label='Poisson, mean 100, σ = 10')
    a2.set_xlabel('N in the sub-volume'); a2.set_ylabel('probability'); a2.legend(fontsize=7.5)
    a2.set_title('an open sub-system: N fluctuates', fontsize=9)
    f.tight_layout()
    save('PNU-1-fluct')


@fig('PNU-2-mu')
def pnu_mu():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.5))
    k = 1.380649e-23; h = 6.62607015e-34; m = 4.002602 * 1.66053907e-27
    n = np.logspace(20, 30, 200)
    for T, c in ((300, BLUE), (30, GREEN), (4, RED)):
        lam = h / np.sqrt(2 * np.pi * m * k * T)
        a1.semilogx(n, np.log(n * lam ** 3), color=c, lw=2, label=f'helium, {T} K')
    a1.axhline(0, color=GREY, ls='--'); a1.text(1.5e20, 0.6, r'$n\lambda^3=1$: quantum effects', fontsize=8)
    a1.axvline(2.48e25, color=GREY, ls=':'); a1.text(3e25, -25, '1 atm, 23 °C', fontsize=8, rotation=90)
    a1.set_xlabel(r'number density n (m$^{-3}$)'); a1.set_ylabel(r'$\mu/kT=\ln(n\lambda^3)$')
    a1.legend(fontsize=8); a1.set_title('chemical potential of a classical ideal gas', fontsize=9)
    from math import lgamma
    kk = np.arange(0, 31); mean = 10
    pois = np.exp(kk * np.log(mean) - mean - np.array([lgamma(x + 1) for x in kk]))
    therm = (1 / (1 + mean)) * (mean / (1 + mean)) ** kk
    a2.bar(kk - 0.2, pois, width=0.4, color=BLUE, label='coherent (laser): Poisson, ΔN = √10')
    a2.bar(kk + 0.2, therm, width=0.4, color=ORANGE, label='thermal light: ΔN ≈ ⟨N⟩')
    a2.bar([10], [0.5], width=0.15, color=RED, label='Fock state |10⟩: ΔN = 0 (bar cut at 0.5)')
    a2.set_ylim(0, 0.5); a2.set_xlabel('photon number N'); a2.set_ylabel('probability')
    a2.legend(fontsize=7.5); a2.set_title('three states of light with ⟨N⟩ = 10', fontsize=9)
    f.tight_layout()
    save('PNU-2-mu')


@fig('PNU-3-counting')
def pnu_count():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.8))
    corners = [(x, y) for x in (0, 1) for y in (0, 1)]
    def proj(x, y, z):
        return x + 0.35 * z, y + 0.25 * z
    for (x0, y0, z0), (x1, y1, z1) in [((0, 0, 0), (1, 0, 0)), ((0, 0, 0), (0, 1, 0)), ((0, 0, 0), (0, 0, 1)),
                                       ((1, 1, 1), (0, 1, 1)), ((1, 1, 1), (1, 0, 1)), ((1, 1, 1), (1, 1, 0)),
                                       ((1, 0, 0), (1, 1, 0)), ((1, 0, 0), (1, 0, 1)), ((0, 1, 0), (1, 1, 0)),
                                       ((0, 1, 0), (0, 1, 1)), ((0, 0, 1), (1, 0, 1)), ((0, 0, 1), (0, 1, 1))]:
        p0 = proj(x0, y0, z0); p1 = proj(x1, y1, z1)
        a1.plot([p0[0], p1[0]], [p0[1], p1[1]], color=GREY, lw=1)
    pts_c = [(x, y, z) for x in (0, 1) for y in (0, 1) for z in (0, 1)]
    pts_f = [(0.5, 0.5, 0), (0.5, 0.5, 1), (0.5, 0, 0.5), (0.5, 1, 0.5), (0, 0.5, 0.5), (1, 0.5, 0.5)]
    pts_i = [(0.25, 0.25, 0.25), (0.75, 0.75, 0.25), (0.75, 0.25, 0.75), (0.25, 0.75, 0.75)]
    for pts, c, lab in ((pts_c, BLUE, '8 corners × 1/8 = 1'), (pts_f, GREEN, '6 faces × 1/2 = 3'), (pts_i, RED, '4 inside × 1 = 4')):
        P = np.array([proj(*q) for q in pts])
        a1.scatter(P[:, 0], P[:, 1], s=60, color=c, zorder=3, label=lab)
    a1.set_aspect('equal'); a1.axis('off'); a1.legend(fontsize=8, loc='lower right')
    a1.set_title('silicon (diamond cubic): 8 atoms per cubic cell', fontsize=9)
    labels = ['20 nm particles', '2.5 µm particles']
    vals = [2.39e5, 0.122]
    a2.bar(labels, vals, color=[RED, BLUE]); a2.set_yscale('log')
    for i, v in enumerate(vals):
        a2.text(i, v * 1.5, f'{v:.3g} per cm³', ha='center', fontsize=8.5)
    a2.set_ylabel('particles per cm³'); a2.set_ylim(0.01, 1e7)
    a2.set_title('same mass, 1 µg/m³ (density 1 g/cm³): number differs ×2 000 000', fontsize=9)
    f.tight_layout()
    save('PNU-3-counting')



@fig('PST-1-counting')
def pst_count():
    f, axs = plt.subplots(1, 3, figsize=(9.6, 3.6))
    configs = {
        'Maxwell–Boltzmann (labelled A, B): 4': [('AB', ''), ('', 'AB'), ('A', 'B'), ('B', 'A')],
        'Bose–Einstein (identical): 3': [('●●', ''), ('', '●●'), ('●', '●')],
        'Fermi–Dirac (identical, one per state): 1': [('●', '●')],
    }
    for ax, (title, cfg) in zip(axs, configs.items()):
        for r, (l, rr) in enumerate(cfg):
            y = 3 - r
            ax.add_patch(Rectangle((0, y), 1, 0.8, fc='#eef3fb', ec=BLUE)); ax.add_patch(Rectangle((1.2, y), 1, 0.8, fc='#eef3fb', ec=BLUE))
            ax.text(0.5, y + 0.4, l, ha='center', va='center', fontsize=12, color=RED)
            ax.text(1.7, y + 0.4, rr, ha='center', va='center', fontsize=12, color=RED)
        ax.text(0.5, 4.0, 'state 1', ha='center', fontsize=8); ax.text(1.7, 4.0, 'state 2', ha='center', fontsize=8)
        ax.set_xlim(-0.2, 2.4); ax.set_ylim(-0.3, 4.4); ax.axis('off'); ax.set_title(title, fontsize=8.5)
    f.suptitle('two particles, two states: probability that both share a state = 1/2, 2/3, 0', fontsize=9.5)
    f.tight_layout()
    save('PST-1-counting')


@fig('PST-2-occupation')
def pst_occ():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.5))
    x = np.linspace(-4, 6, 500)
    xb = x[x > 0.02]
    a1.semilogy(xb, 1 / (np.exp(xb) - 1), color=BLUE, lw=2, label='Bose–Einstein  1/(eˣ − 1)')
    a1.semilogy(x, np.exp(-x), color=GREY, lw=2, ls='--', label='Maxwell–Boltzmann  e⁻ˣ')
    a1.semilogy(x, 1 / (np.exp(x) + 1), color=RED, lw=2, label='Fermi–Dirac  1/(eˣ + 1)')
    a1.set_ylim(1e-3, 50); a1.set_xlabel(r'$x=(\varepsilon-\mu)/kT$'); a1.set_ylabel('mean occupation of a state')
    a1.legend(fontsize=8); a1.set_title('the three distributions agree when occupation ≪ 1', fontsize=9)
    E = np.linspace(0, 10, 400)
    for T, c in ((0.01, INK), (300 / 81600 * 7.03, ORANGE), (0.5, RED), (1.5, GREEN)):
        a2.plot(E, 1 / (np.exp((E - 7.03) / max(T, 1e-4)) + 1), color=c, lw=2, label=f'kT = {T:.3g} eV')
    a2.axvline(7.03, color=GREY, ls=':'); a2.text(7.2, 0.9, r'$E_F$ = 7.0 eV (copper)', fontsize=8)
    a2.set_xlabel('electron energy (eV)'); a2.set_ylabel('occupation'); a2.legend(fontsize=7.5, loc='lower left')
    a2.set_title('electrons in copper: room temperature (orange) is almost T = 0', fontsize=9)
    f.tight_layout()
    save('PST-2-occupation')


@fig('PST-3-degeneracy')
def pst_deg():
    f, ax = plt.subplots(figsize=(7.8, 3.2))
    sysv = [('nitrogen, room air', 1.7e-7), ('helium gas, room', 3.2e-6), ('liquid ⁴He at 2.17 K', 4.5),
            ('Rb gas at 100 nK (BEC)', 21), ('white dwarf electrons', 410), ('electrons in copper, 300 K', 6750)]
    for i, (lab, v) in enumerate(sysv):
        ax.plot(v, 0, 'o', color=RED if v > 1 else BLUE, ms=9)
        ax.annotate(lab, (v, 0), xytext=(0, [20, 40, 40, -45, 20, -45][i]), textcoords='offset points', ha='center', fontsize=8,
                    arrowprops=dict(arrowstyle='-', color=GREY))
    ax.axvline(1, color=INK, ls='--'); ax.axvline(2.612, color=GREEN, ls=':')
    ax.text(0.9, 0.06, 'classical ←', ha='right', fontsize=9, color=BLUE); ax.text(1.1, 0.06, '→ quantum', fontsize=9, color=RED)
    ax.text(1.5e-2, -0.05, 'dotted line 2.612: Bose–Einstein condensation (ideal gas)', fontsize=7.5, color=GREEN)
    ax.set_xscale('log'); ax.set_xlim(1e-8, 1e5); ax.set_ylim(-0.06, 0.08); ax.set_yticks([])
    ax.set_xlabel(r'degeneracy parameter $n\lambda^3$ (particles per thermal de Broglie volume)')
    ax.set_title('when does quantum statistics matter?', fontsize=9)
    f.tight_layout()
    save('PST-3-degeneracy')



@fig('PRT-1-dis')
def prt_dis():
    f, ax = plt.subplots(figsize=(7.2, 3.6))
    def arr(p0, p1, c, lw=2, ls='-'):
        ax.add_patch(FancyArrowPatch(p0, p1, arrowstyle='-|>', mutation_scale=13, color=c, lw=lw, ls=ls))
    arr((0, 3), (2, 2.2), BLUE); ax.text(0.2, 3.05, "electron  k", color=BLUE, fontsize=9)
    arr((2, 2.2), (4.2, 3.2), BLUE); ax.text(3.4, 3.25, "electron  k'", color=BLUE, fontsize=9)
    t = np.linspace(0, 1, 100); xs = 2 + 0.0 * t; ys = 2.2 - 1.1 * t
    ax.plot(xs + 0.08 * np.sin(t * 30), ys, color=ORANGE, lw=1.8); ax.text(2.15, 1.95, r'virtual photon $q$, $Q^2=-q^2$', color=ORANGE, fontsize=9)
    ax.add_patch(Circle((1.0, 0.6), 0.45, fc='#f6e0e0', ec=RED)); ax.text(0.15, 0.0, 'proton  P', color=RED, fontsize=9)
    arr((-0.6, 0.6), (0.55, 0.6), RED)
    arr((1.4, 0.8), (2.0, 1.1), GREEN); ax.text(1.05, 1.1, r'quark $xP$', color=GREEN, fontsize=9)
    arr((2.0, 1.1), (4.0, 1.5), GREEN); ax.text(3.5, 1.25, r'$xP+q$', color=GREEN, fontsize=9)
    arr((1.45, 0.5), (4.0, 0.2), GREY, ls='--'); ax.text(3.1, 0.0, 'remnant (other partons)', color=GREY, fontsize=8)
    ax.text(-0.6, -0.55, r'massless struck quark: $(xP+q)^2=0\ \Rightarrow\ x=Q^2/(2P\cdot q)$', fontsize=10)
    ax.set_xlim(-0.8, 4.8); ax.set_ylim(-0.8, 3.5); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('deep inelastic scattering in the parton picture', fontsize=9)
    f.tight_layout()
    save('PRT-1-dis')


@fig('PRT-2-pdfs')
def prt_pdf():
    from math import gamma
    x = np.logspace(-3, -0.0005, 400)
    Au = 2 / (gamma(0.5) * gamma(4) / gamma(4.5)); Ad = 1 / (gamma(0.5) * gamma(5) / gamma(5.5))
    xuv = Au * x ** 0.5 * (1 - x) ** 3; xdv = Ad * x ** 0.5 * (1 - x) ** 4
    xsea = 0.17 * 8 * (1 - x) ** 7
    xg = 0.517 / (gamma(0.9) * gamma(6) / gamma(6.9)) * x ** -0.1 * (1 - x) ** 5
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.6))
    a1.semilogx(x, xuv, color=GREEN, lw=2, label=r'$xu_v$ (2 quarks)')
    a1.semilogx(x, xdv, color=BLUE, lw=2, label=r'$xd_v$ (1 quark)')
    a1.semilogx(x, xsea, color=ORANGE, lw=2, label='x·sea (all flavours)')
    a1.semilogx(x, xg / 10, color=RED, lw=2, label=r'$xg/10$ (gluons)')
    a1.set_xlabel('momentum fraction x'); a1.set_ylabel('x · f(x)'); a1.legend(fontsize=7.5)
    a1.set_title('proton PDFs (illustrative shape obeying the sum rules)', fontsize=9)
    labels = ['u valence', 'd valence', 'sea quarks', 'gluons']
    vals = [0.222, 0.091, 0.170, 0.517]
    a2.pie(vals, labels=[f'{l}\n{v:.0%}' for l, v in zip(labels, vals)], colors=[GREEN, BLUE, ORANGE, RED],
           startangle=90, wedgeprops=dict(alpha=0.7), textprops=dict(fontsize=8))
    a2.set_title('momentum sum rule: gluons carry about half', fontsize=9)
    f.tight_layout()
    save('PRT-2-pdfs')


@fig('PRT-3-qcd')
def prt_qcd():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.4))
    Q = np.logspace(0.2, 3, 300)
    b0 = 23 / (12 * np.pi); Lam = 91.1876 * np.exp(-1 / (2 * b0 * 0.118))
    a1.semilogx(Q, 1 / (b0 * np.log(Q ** 2 / Lam ** 2)), color=RED, lw=2, label='one loop, 5 flavours')
    a1.plot(91.19, 0.118, 'o', color=INK); a1.annotate(r'$\alpha_s(M_Z)=0.118$', (91.19, 0.118), xytext=(150, 0.16), fontsize=8, arrowprops=dict(arrowstyle='->'))
    a1.set_xlabel('Q (GeV)'); a1.set_ylabel(r'$\alpha_s(Q)$'); a1.legend(fontsize=8)
    a1.set_title('asymptotic freedom: partons look free at large Q', fontsize=9)
    names = ['naive model\n(ū = d̄)', 'NMC 1994\n(measured)', 'with E866\nd̄ − ū = 0.118']
    vals = [1 / 3, 0.235, 1 / 3 - 2 / 3 * 0.118]; errs = [0, 0.026, 2 / 3 * 0.012]
    a2.bar(names, vals, yerr=errs, color=[GREY, RED, BLUE], capsize=5)
    a2.set_ylabel(r'Gottfried sum $\int (F_2^p-F_2^n)\,dx/x$'); a2.set_ylim(0, 0.4)
    a2.set_title('the proton sea has more d̄ than ū', fontsize=9)
    f.tight_layout()
    save('PRT-3-qcd')



@fig('PEN-1-minkowski')
def pen_mink():
    f, ax = plt.subplots(figsize=(4.6, 5.6))
    def tp(t, r):
        U = np.arctan(t - r); V = np.arctan(t + r)
        return V - U, V + U
    r = np.linspace(0, 60, 2000)
    for t0 in (-10, -3, -1, 0, 1, 3, 10):
        R, T = tp(t0 + 0 * r, r); ax.plot(R, T, color=BLUE, lw=0.9)
    t = np.linspace(-60, 60, 3000)
    for r0 in (0.5, 1, 2, 5, 20):
        R, T = tp(t, r0 + 0 * t); ax.plot(R, T, color=RED, lw=0.9)
    ax.plot([0, np.pi, 0], [-np.pi, 0, np.pi], color=INK, lw=2); ax.plot([0, 0], [-np.pi, np.pi], color=GREY, lw=1, ls=':')
    ax.text(0.05, np.pi + 0.12, r'$i^+$', fontsize=11); ax.text(0.05, -np.pi - 0.3, r'$i^-$', fontsize=11)
    ax.text(np.pi + 0.08, 0, r'$i^0$', fontsize=11, va='center')
    ax.text(1.75, 1.6, r'$\mathscr{I}^+$', fontsize=12); ax.text(1.75, -1.75, r'$\mathscr{I}^-$', fontsize=12)
    ax.text(-0.45, 0, 'r = 0', rotation=90, fontsize=8, va='center')
    ax.plot([0, np.pi / 2], [0, np.pi / 2], color=ORANGE, lw=2); ax.text(0.5, 0.75, 'light ray', color=ORANGE, fontsize=8, rotation=45)
    ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('Minkowski space: blue t = const, red r = const', fontsize=9)
    f.tight_layout()
    save('PEN-1-minkowski')


@fig('PEN-2-schwarzschild')
def pen_schw():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.2, 4.2))
    a = np.pi / 2
    a1.plot([-2 * a, 0, 2 * a], [0, 2 * a, 0], color=INK, lw=0)
    a1.plot([0, a, 2 * a, a, 0], [0, a, 0, -a, 0], color=INK, lw=2)
    a1.plot([0, -a, -2 * a, -a, 0], [0, a, 0, -a, 0], color=INK, lw=2)
    xs = np.linspace(-a, a, 200)
    a1.plot(xs, a + 0.05 * np.sin(40 * xs), color=RED, lw=2); a1.plot(xs, -a + 0.05 * np.sin(40 * xs), color=RED, lw=2)
    a1.plot([-a, a], [-a, a], color=ORANGE, lw=1.5, ls='--'); a1.plot([-a, a], [a, -a], color=ORANGE, lw=1.5, ls='--')
    a1.text(1.0, 0, 'I\nour universe', ha='center', va='center', fontsize=8)
    a1.text(-1.0, 0, 'III\nother\nexterior', ha='center', va='center', fontsize=8)
    a1.text(0, 0.95, 'II  black hole', ha='center', fontsize=8); a1.text(0, -1.05, 'IV  white hole', ha='center', fontsize=8)
    a1.text(0, a + 0.15, 'singularity r = 0', ha='center', color=RED, fontsize=8)
    a1.text(0.62, 0.42, 'horizon', color=ORANGE, fontsize=8, rotation=45)
    a1.add_patch(FancyArrowPatch((1.2, -0.25), (0.25, 1.45), arrowstyle='-|>', mutation_scale=10, color=GREEN, lw=1.5))
    a1.text(1.25, -0.4, 'infalling observer', color=GREEN, fontsize=7.5)
    a1.set_xlim(-3.4, 3.4); a1.set_ylim(-2.0, 2.0); a1.set_aspect('equal'); a1.axis('off')
    a1.set_title('maximally extended Schwarzschild (eternal black hole)', fontsize=9)
    a2.plot([0, 0], [-2, 1], color=GREY, lw=1, ls=':')
    a2.plot([0, 2, 1], [-2, 0, 1], color=INK, lw=2)
    xs2 = np.linspace(0, 1, 100); a2.plot(xs2, 1 + 0.04 * np.sin(40 * xs2), color=RED, lw=2)
    a2.plot([0, 1], [0, 1], color=ORANGE, lw=1.8, ls='--'); a2.text(0.55, 0.38, 'event horizon', color=ORANGE, fontsize=8, rotation=45)
    ys = np.linspace(-2, 1, 100); xsurf = 0.5 * np.sin(np.pi * (ys + 2) / 3.4)
    a2.fill_betweenx(ys, 0, xsurf, color='#f3d6b8'); a2.plot(xsurf, ys, color=ORANGE, lw=1)
    a2.text(0.05, -1.2, 'collapsing\nstar', fontsize=8); a2.text(0.3, 1.1, 'singularity', color=RED, fontsize=8)
    a2.text(1.55, 0.6, r'$\mathscr{I}^+$', fontsize=11); a2.text(1.05, -1.1, r'$\mathscr{I}^-$', fontsize=11)
    a2.text(1.02, 1.05, r'$i^+$', fontsize=10); a2.text(2.05, 0, r'$i^0$', fontsize=10)
    a2.set_xlim(-0.3, 2.4); a2.set_ylim(-2.2, 1.4); a2.set_aspect('equal'); a2.axis('off')
    a2.set_title('a real black hole from stellar collapse', fontsize=9)
    f.tight_layout()
    save('PEN-2-schwarzschild')


@fig('PEN-3-kruskal')
def pen_kruskal():
    f, ax = plt.subplots(figsize=(5.4, 5.0))
    X = np.linspace(-3, 3, 600)
    ax.plot(X, X, color=ORANGE, lw=2); ax.plot(X, -X, color=ORANGE, lw=2)
    ax.plot(X, np.sqrt(X ** 2 + 1), color=RED, lw=2); ax.plot(X, -np.sqrt(X ** 2 + 1), color=RED, lw=2)
    for rr in (2.2, 3, 5):
        c = (rr / 2 - 1) * np.exp(rr / 2)
        Xr = np.linspace(np.sqrt(c), 3, 200); ax.plot(Xr, np.sqrt(Xr ** 2 - c), color=BLUE, lw=0.8); ax.plot(Xr, -np.sqrt(Xr ** 2 - c), color=BLUE, lw=0.8)
    for rr in (1.0, 1.6):
        c = (1 - rr / 2) * np.exp(rr / 2)
        Xr = np.linspace(-3, 3, 400); ax.plot(Xr, np.sqrt(Xr ** 2 + c), color=BLUE, lw=0.8, ls='--')
    for tt in (-2, -1, 0, 1, 2):
        Xr = np.linspace(0, 3, 100); ax.plot(Xr, np.tanh(tt / 2) * Xr, color=GREY, lw=0.7)
    ax.text(1.9, 0.5, 'r = 2.2M, 3M, 5M', color=BLUE, fontsize=8); ax.text(-0.9, 1.6, 'r = 0 (singularity)', color=RED, fontsize=8)
    ax.text(1.4, 2.6, 'r = 2M, t = +∞', color=ORANGE, fontsize=8); ax.text(2.2, -0.9, 't = const', color=GREY, fontsize=8)
    ax.set_xlim(-3, 3); ax.set_ylim(-3, 3); ax.set_aspect('equal')
    ax.set_xlabel('Kruskal X'); ax.set_ylabel('Kruskal T')
    ax.set_title('Kruskal–Szekeres coordinates: light cones at 45° everywhere', fontsize=9)
    f.tight_layout()
    save('PEN-3-kruskal')



@fig('SIN-1-focusing')
def sin_focus():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.6))
    lam = np.linspace(0, 4, 800)
    for th0, c in ((-1.0, RED), (-0.5, ORANGE), (0.0, GREY), (0.5, BLUE)):
        th = 2 / (lam + 2 / th0) if th0 != 0 else 0 * lam
        if th0 < 0:
            m = lam < 2 / abs(th0) - 0.02
            a1.plot(lam[m], th[m], color=c, lw=2, label=f'θ₀ = {th0}: caustic at λ = {2/abs(th0):.0f}')
            a1.axvline(2 / abs(th0), color=c, ls=':', lw=1)
        else:
            a1.plot(lam, th, color=c, lw=2, label=f'θ₀ = {th0}')
    a1.set_ylim(-8, 1); a1.set_xlabel('affine parameter λ'); a1.set_ylabel('expansion θ')
    a1.legend(fontsize=7.5, loc='lower left'); a1.set_title(r'null Raychaudhuri, no shear or matter: $d\theta/d\lambda=-\theta^2/2$', fontsize=9)
    phi = np.linspace(-np.pi, np.pi, 400)
    a2.plot(np.cos(phi), np.sin(phi), color=GREY, lw=1)
    for ang in np.linspace(-0.6, 0.6, 9):
        t = np.linspace(0, np.pi, 200)
        x = np.cos(t); y = np.sin(t) * np.sin(ang); z = np.sin(t) * np.cos(ang)
        a2.plot(x, y + 0 * z, color=BLUE, lw=1)
    a2.plot([1, -1], [0, 0], 'o', color=RED)
    a2.text(1.05, 0.05, 'north pole', fontsize=8); a2.text(-1.5, 0.05, 'south pole', fontsize=8)
    a2.set_aspect('equal'); a2.axis('off')
    a2.set_title('positive curvature refocuses geodesics: meridians meet after πR', fontsize=9)
    f.tight_layout()
    save('SIN-1-focusing')


@fig('SIN-2-cosmo')
def sin_cosmo():
    from scipy.integrate import solve_ivp
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.2, 3.7))
    tau = np.linspace(-1.2, 0.6, 600)
    a_eds = np.where(1 + 1.5 * tau > 0, (np.maximum(1 + 1.5 * tau, 0)) ** (2 / 3), np.nan)
    a_rad = np.where(1 + 2 * tau > 0, np.sqrt(np.maximum(1 + 2 * tau, 0)), np.nan)
    a_milne = np.where(1 + tau > 0, 1 + tau, np.nan)
    a1.plot(tau, a_eds, color=BLUE, lw=2, label='matter only: age 2/(3H₀)')
    a1.plot(tau, a_rad, color=ORANGE, lw=2, label='radiation only: age 1/(2H₀)')
    a1.plot(tau, a_milne, color=GREY, lw=2, ls='--', label='empty (coasting): age 1/H₀')
    a1.plot(tau, np.exp(tau), color=GREEN, lw=2, label='de Sitter (Λ only): no a = 0')
    Om, OL = 0.315, 0.685
    sol = solve_ivp(lambda t, a: [np.sqrt(Om / a[0] + OL * a[0] ** 2)], [0, -0.96], [1.0], max_step=1e-3, events=lambda t, a: a[0] - 1e-3)
    a1.plot(sol.t, sol.y[0], color=RED, lw=2, label='ΛCDM (Planck): age 0.951/H₀')
    a1.axvline(-1, color=INK, lw=0.8, ls=':'); a1.text(-1.17, 1.6, '−1/H₀', fontsize=8)
    a1.set_xlabel(r'time from today, units of $1/H_0$ = 14.5 Gyr'); a1.set_ylabel('scale factor a')
    a1.set_ylim(0, 2); a1.legend(fontsize=7, loc='upper left'); a1.set_title('Hawking: with SEC, the past ends within 1/H₀', fontsize=9)
    rho = np.linspace(-1, 2, 300)
    a2.fill_between(rho, -rho, 3, where=rho >= 0, color=GREEN, alpha=0.12, label='WEC: ρ ≥ 0, ρ + p ≥ 0')
    a2.fill_between(rho, np.maximum(-rho, -rho / 3), 3, color=BLUE, alpha=0.12, label='SEC: ρ + 3p ≥ 0, ρ + p ≥ 0')
    a2.fill_between(rho, -np.abs(rho), np.abs(rho), where=rho >= 0, color=ORANGE, alpha=0.18, label='DEC: ρ ≥ |p|')
    a2.plot(rho, -rho, color=INK, lw=1); a2.text(-0.95, 1.05, 'NEC boundary p = −ρ', fontsize=7.5, rotation=-38)
    pts = {'dust': (1, 0), 'radiation': (1, 1 / 3), 'Λ / inflaton': (1, -1), 'stiff p = ρ': (1, 1)}
    for k, (r_, p_) in pts.items():
        a2.plot(r_, p_, 'o', color=RED); a2.annotate(k, (r_, p_), xytext=(5, 3), textcoords='offset points', fontsize=8)
    a2.set_xlim(-1, 2); a2.set_ylim(-2, 2); a2.set_xlabel('energy density ρ'); a2.set_ylabel('pressure p')
    a2.legend(fontsize=7, loc='lower right'); a2.set_title('energy conditions for a perfect fluid', fontsize=9)
    f.tight_layout()
    save('SIN-2-cosmo')



@fig('PGS-1-cp')
def pgs_cp():
    R = 8.314462618
    T = np.linspace(50, 3000, 500)
    x = 3374 / T
    Ev = x ** 2 * np.exp(x) / np.expm1(x) ** 2
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.6))
    a1.plot(T, 3.5 * R + R * Ev, color=BLUE, lw=2, label='thermally perfect: + vibration (θ = 3374 K)')
    a1.axhline(3.5 * R, color=RED, ls='--', lw=2, label='calorically perfect: (7/2)R = 29.1')
    a1.axhline(4.5 * R, color=GREY, ls=':', lw=1.5, label='classical equipartition: (9/2)R')
    for TT in (300, 1000, 2000):
        v = 3.5 * R + R * (3374 / TT) ** 2 * np.exp(3374 / TT) / np.expm1(3374 / TT) ** 2
        a1.plot(TT, v, 'o', color=BLUE); a1.annotate(f'{v:.1f}', (TT, v), xytext=(4, -12), textcoords='offset points', fontsize=8)
    a1.set_xlabel('temperature (K)'); a1.set_ylabel(r'$C_P$ of N$_2$ (J mol$^{-1}$ K$^{-1}$)')
    a1.legend(fontsize=7.5, loc='lower right'); a1.set_title('nitrogen: when does "constant heat capacity" fail?', fontsize=9)
    def cp(TT):
        xx = 3374 / TT
        return 3.5 * R + R * xx ** 2 * np.exp(xx) / np.expm1(xx) ** 2
    ratios = np.linspace(1, 45, 200)
    T_cal = 288 * ratios ** (2 / 7)
    T_th = []
    for r in ratios:
        lnP = np.linspace(0, np.log(r), 400); TT = 288.0
        for i in range(1, len(lnP)):
            TT += R * TT / cp(TT) * (lnP[i] - lnP[i - 1])
        T_th.append(TT)
    a2.plot(ratios, T_cal, color=RED, lw=2, ls='--', label='calorically perfect (γ = 1.4)')
    a2.plot(ratios, T_th, color=BLUE, lw=2, label='thermally perfect (C_P rises with T)')
    a2.set_xlabel('compressor pressure ratio'); a2.set_ylabel('outlet temperature (K), from 288 K')
    a2.legend(fontsize=8); a2.set_title('isentropic compression of air-like gas', fontsize=9)
    f.tight_layout()
    save('PGS-1-cp')


@fig('PGS-2-hierarchy')
def pgs_h():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.6))
    for (x0, y0, w, h, c, lab) in ((0, 0, 10, 6, GREY, 'real gases (intermolecular forces, P- and T-dependent C)'),
                                   (0.6, 0.5, 8.8, 4.6, BLUE, 'ideal gas: PV = nRT, U = U(T)'),
                                   (1.2, 1.0, 7.6, 3.1, GREEN, 'thermally perfect: C_V(T), C_P(T), no reactions'),
                                   (1.8, 1.5, 6.4, 1.5, RED, 'calorically perfect: C_V, C_P constant')):
        a1.add_patch(Rectangle((x0, y0), w, h, fc='none', ec=c, lw=2))
        a1.text(x0 + 0.15, y0 + h - 0.45, lab, fontsize=7.5, color=c)
    a1.set_xlim(-0.2, 10.2); a1.set_ylim(-0.2, 6.2); a1.axis('off'); a1.set_title('nested gas models', fontsize=9)
    T = np.linspace(200, 350, 100)
    R = 8.314462618; M = 0.0289647
    a2.plot(T - 273.15, np.sqrt(1.4 * R * T / M), color=BLUE, lw=2, label='Laplace: adiabatic, γ = 7/5')
    a2.plot(T - 273.15, np.sqrt(R * T / M), color=RED, lw=2, ls='--', label='Newton: isothermal')
    a2.errorbar([0], [331.29], yerr=[0.04], fmt='o', color=INK, label='measured, dry air, 0 °C: 331.29 m/s')
    a2.set_xlabel('temperature (°C)'); a2.set_ylabel('speed of sound (m/s)'); a2.legend(fontsize=7.5)
    a2.set_title('the speed of sound tests γ', fontsize=9)
    f.tight_layout()
    save('PGS-2-hierarchy')



@fig('PHS-1-water')
def phs_water():
    f, ax = plt.subplots(figsize=(7.0, 4.4))
    Tt, Pt = 273.16, 611.657
    T = np.linspace(Tt, 647.096, 300)
    # Wagner-type fit replaced by Clausius-Clapeyron with mildly T-dependent latent heat (illustrative)
    Lv = lambda TT: 45054 - 42.0 * (TT - 273.16)
    P = [Pt]
    for i in range(1, len(T)):
        Tm = 0.5 * (T[i] + T[i - 1])
        P.append(P[-1] * np.exp(Lv(Tm) / 8.314 * (1 / T[i - 1] - 1 / T[i])))
    P = np.array(P)
    ax.semilogy(T - 273.15, P, color=BLUE, lw=2, label='liquid–vapour (ends at the critical point)')
    Ts = np.linspace(200, Tt, 200)
    Psub = Pt * np.exp(51059 / 8.314 * (1 / Tt - 1 / Ts))
    ax.semilogy(Ts - 273.15, Psub, color=GREY, lw=2, label='solid–vapour (sublimation)')
    Pm = np.logspace(np.log10(Pt), 2e8 ** 0 * 8.3, 100)
    Pm = np.logspace(np.log10(Pt), np.log10(2.0e8), 200)
    Tm = Tt - 7.43e-8 * (Pm - Pt)
    ax.semilogy(Tm - 273.15, Pm, color=GREEN, lw=2, label='solid–liquid: negative slope, −7.4 mK per bar')
    ax.plot(0.01, Pt, 'o', color=RED); ax.annotate('triple point\n0.01 °C, 611.657 Pa', (0.01, Pt), xytext=(40, 40), fontsize=8, arrowprops=dict(arrowstyle='->'))
    ax.plot(373.946, 22.064e6, 'o', color=RED); ax.annotate('critical point\n374 °C, 22.06 MPa', (373.946, 22.064e6), xytext=(200, 1.5e8), fontsize=8, arrowprops=dict(arrowstyle='->'))
    ax.axhline(101325, color=INK, ls=':', lw=1); ax.text(-70, 1.2e5, '1 atm', fontsize=8)
    ax.text(-60, 1e7, 'ICE', fontsize=12, color=GREY); ax.text(150, 1e7, 'LIQUID', fontsize=12, color=BLUE); ax.text(250, 2e3, 'VAPOUR', fontsize=12, color=ORANGE)
    ax.set_xlim(-75, 420); ax.set_ylim(1, 1e9)
    ax.set_xlabel('temperature (°C)'); ax.set_ylabel('pressure (Pa)'); ax.legend(fontsize=7, loc='lower right')
    ax.set_title('phase diagram of water (schematic curves through the measured triple and critical points)', fontsize=9)
    f.tight_layout()
    save('PHS-1-water')


@fig('PHS-2-lever')
def phs_lever():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.7))
    x = np.linspace(0, 1, 200)
    liq_l = 1000 - 700 * x / 0.6
    liq_r = 300 + 250 * (x - 0.6) / 0.4
    a1.plot(x[x <= 0.6], liq_l[x <= 0.6], color=BLUE, lw=2); a1.plot(x[x >= 0.6], liq_r[x >= 0.6], color=BLUE, lw=2)
    a1.plot([0, 0.15], [1000, 300], color=GREEN, lw=2); a1.plot([0.92, 1], [300, 550], color=GREEN, lw=2)
    a1.plot([0.15, 0.92], [300, 300], color=INK, lw=2)
    a1.plot([0.08, 0.15], [300, 0], color=GREEN, lw=1); a1.plot([0.92, 0.96], [300, 0], color=GREEN, lw=1)
    a1.text(0.4, 800, 'liquid', fontsize=10); a1.text(0.01, 150, 'α', fontsize=12); a1.text(0.95, 150, 'β', fontsize=12)
    a1.text(0.45, 150, 'α + β', fontsize=10); a1.text(0.62, 320, 'eutectic', fontsize=8)
    T0 = 600; xl = (1000 - T0) * 0.6 / 700; xa = 0.15 * (1000 - T0) / 700
    a1.plot([xa, xl], [T0, T0], color=RED, lw=2); a1.plot(0.3, T0, 'o', color=RED)
    a1.text(xa, T0 + 25, 'tie line', color=RED, fontsize=8)
    a1.set_xlabel('composition (fraction of B)'); a1.set_ylabel('temperature (°C)'); a1.set_xlim(0, 1); a1.set_ylim(0, 1100)
    a1.set_title('binary eutectic: the lever rule on a tie line', fontsize=9)
    a2.barh(['ferrite (0.022 % C)', 'cementite Fe₃C (6.70 % C)'], [88.95, 11.05], color=[BLUE, ORANGE])
    for i, v in enumerate([88.95, 11.05]):
        a2.text(v + 1, i, f'{v:.1f} %', va='center', fontsize=9)
    a2.set_xlim(0, 105); a2.set_xlabel('mass fraction in eutectoid steel (0.76 % C)')
    a2.set_title('lever rule: (0.76 − 0.022)/(6.70 − 0.022) = 11 % cementite', fontsize=9)
    f.tight_layout()
    save('PHS-2-lever')


@fig('PHS-3-interface')
def phs_int():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.4))
    r = np.logspace(-9, -4, 300); g = 0.0728; Vm = 1.8e-5
    a1.loglog(r * 1e6, 2 * g / r / 101325, color=BLUE, lw=2)
    a1.plot(1, 1.44, 'o', color=RED); a1.annotate('1 µm droplet: 1.4 atm', (1, 1.44), xytext=(3, 20), fontsize=8, arrowprops=dict(arrowstyle='->'))
    a1.set_xlabel('droplet radius (µm)'); a1.set_ylabel('Laplace pressure 2γ/r (atm)')
    a1.set_title('the interface costs energy: pressure inside a drop', fontsize=9)
    a2.semilogx(r * 1e6, (np.exp(2 * g * Vm / (r * 8.314 * 293.15)) - 1) * 100, color=RED, lw=2)
    a2.set_xlabel('droplet radius (µm)'); a2.set_ylabel('vapour-pressure excess (%)'); a2.set_ylim(0, 200)
    a2.annotate('10 nm: +11 %', (0.01, 11.4), xytext=(0.05, 60), fontsize=8, arrowprops=dict(arrowstyle='->'))
    a2.set_title('Kelvin equation: why clouds need nuclei', fontsize=9)
    f.tight_layout()
    save('PHS-3-interface')



@fig('ICE-1-diagram')
def ice_diagram():
    f, ax = plt.subplots(figsize=(7.4, 5.0))
    tp = {'IhIIIL': (251.165, 209.9), 'IhIIIII': (238.55, 212.9), 'IIIIIV': (248.85, 344.3), 'IIIVL': (256.165, 350.1),
          'VVIL': (273.31, 632.4), 'IIVVI': (218.0, 620.0), 'VIVIIL': (355.0, 2216.0), 'VIVIIVIII': (278.0, 2100.0)}
    Pm = np.logspace(-1, np.log10(209.9), 60)
    Tm = 273.15 - (273.15 - 251.165) * (Pm / 209.9) ** 1.0
    ax.semilogy(Tm, Pm, color=BLUE, lw=2.5)
    melt = [tp['IhIIIL'], tp['IIIVL'], tp['VVIL'], tp['VIVIIL'], (450, 5000), (560, 10000), (640, 15000)]
    ax.semilogy([m[0] for m in melt], [m[1] for m in melt], color=BLUE, lw=2.5, label='melting curve')
    segs = [('IhIIIL', 'IhIIIII'), ('IhIIIII', 'IIIIIV'), ('IIIIIV', 'IIIVL'), ('IIIIIV', 'IIVVI'), ('VVIL', 'IIVVI'), ('VIVIIL', 'VIVIIVIII')]
    for a_, b_ in segs:
        ax.semilogy([tp[a_][0], tp[b_][0]], [tp[a_][1], tp[b_][1]], color=INK, lw=1.2)
    ax.semilogy([tp['IhIIIII'][0], 100], [212.9, 200], color=INK, lw=1.2)
    ax.semilogy([tp['IIVVI'][0], 100], [620, 700], color=INK, lw=1.2)
    ax.semilogy([tp['VIVIIVIII'][0], 100], [2100, 2100], color=INK, lw=1.2)
    ax.semilogy([278, 270], [2100, 15000], color=INK, lw=1.2)
    for v in tp.values():
        ax.plot(*v, 'o', color=RED, ms=4.5, zorder=5)
    for lab, t, p_, fs in [('Ih', 180, 3, 13), ('II', 170, 330, 11), ('V', 246, 470, 8), ('VI', 230, 1150, 11), ('VIII', 170, 5000, 11),
                           ('VII', 400, 7000, 11), ('liquid water', 320, 10, 11)]:
        ax.text(t, p_, lab, fontsize=fs, color=GREEN if lab == 'liquid water' else INK, ha='center')
    ax.annotate('III', xy=(250, 270), xytext=(300, 200), fontsize=10, arrowprops=dict(arrowstyle='->', color=INK))
    ax.set_xlim(100, 600); ax.set_ylim(1e-1, 1.5e4)
    ax.set_xlabel('temperature (K)'); ax.set_ylabel('pressure (MPa)')
    ax.set_title('stable phases of ice; red dots are measured triple points, blue is melting', fontsize=9)
    f.tight_layout()
    save('ICE-1-diagram')


@fig('ICE-2-pauling')
def ice_pauling():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.6))
    R = 8.314462618
    names = ['all 6 orientations\nindependent: R ln 6', 'Pauling 1935:\nR ln 1.5', 'hexagon\nrefinement', 'Nagle 1966:\nR ln 1.50685', 'perfect order:\n0']
    vals = [R * np.log(6), R * np.log(1.5), R * np.log(1.5 * (730 / 729) ** 2), R * np.log(1.50685), 0]
    cols = [GREY, BLUE, BLUE, GREEN, GREY]
    a1.bar(range(5), vals, color=cols)
    a1.axhspan(3.3, 3.5, color=RED, alpha=0.25, label='measured 3.4 ± 0.1 (Giauque & Stout)')
    a1.set_xticks(range(5)); a1.set_xticklabels(names, fontsize=7)
    a1.set_ylabel('residual entropy (J mol⁻¹ K⁻¹)'); a1.legend(fontsize=7.5); a1.set_ylim(0, 16)
    a1.set_title('residual entropy of ice at 0 K', fontsize=9)
    ang = np.linspace(0, 2 * np.pi, 7)[:-1] + np.pi / 6
    xs, ys = np.cos(ang), np.sin(ang)
    for i in range(6):
        a2.plot([xs[i], xs[(i + 1) % 6]], [ys[i], ys[(i + 1) % 6]], color=GREY, lw=1.5)
        a2.plot(xs[i], ys[i], 'o', color=RED, ms=14)
        a2.plot([xs[i], 1.45 * xs[i]], [ys[i], 1.45 * ys[i]], color=GREY, lw=1, ls=':')
    rng = np.random.default_rng(2)
    for i in range(6):
        t = 0.3 if i % 2 == 0 else 0.7
        hx = xs[i] + t * (xs[(i + 1) % 6] - xs[i]); hy = ys[i] + t * (ys[(i + 1) % 6] - ys[i])
        a2.plot(hx, hy, 'o', color=BLUE, ms=6)
    a2.text(0, 0, 'transfer matrix\n[[2, 1], [1, 2]]\ntrace(T⁶) = 3⁶ + 1 = 730', ha='center', va='center', fontsize=8)
    a2.set_aspect('equal'); a2.axis('off'); a2.set_xlim(-1.7, 1.7); a2.set_ylim(-1.7, 1.7)
    a2.set_title('a hexagonal ring: 730 allowed proton arrangements, not 729', fontsize=9)
    f.tight_layout()
    save('ICE-2-pauling')


@fig('ICE-3-density')
def ice_density():
    f, ax = plt.subplots(figsize=(7.2, 3.4))
    data = [('XVI (empty clathrate)', 0.81), ('Ih (ordinary)', 0.9167), ('liquid water, 0 °C', 0.9998), ('III', 1.16), ('V', 1.24),
            ('VI', 1.31), ('VII (2.2 GPa)', 1.65), ('X (≈60 GPa)', 2.79)]
    ax.barh([d[0] for d in data], [d[1] for d in data], color=[ORANGE, BLUE, GREEN, BLUE, BLUE, BLUE, BLUE, RED])
    for i, d in enumerate(data):
        ax.text(d[1] + 0.03, i, f'{d[1]:.2f} g/cm³', va='center', fontsize=8)
    ax.axvline(0.9998, color=GREEN, ls=':')
    ax.set_xlim(0, 3.3); ax.set_xlabel('density (g/cm³)')
    ax.set_title('only ice Ih (and the porous ices) float on water', fontsize=9)
    f.tight_layout()
    save('ICE-3-density')



@fig('PGA-1-spectrum')
def pga_spectrum():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 3.8))
    h_, k_, c_ = 6.62607015e-34, 1.380649e-23, 299792458.0
    nu = np.linspace(1e12, 6e14, 600)
    for T, col in [(3000, RED), (4000, ORANGE), (5000, BLUE)]:
        u = 8 * np.pi * h_ * nu ** 3 / c_ ** 3 / np.expm1(h_ * nu / (k_ * T))
        a1.plot(nu / 1e12, u * 1e15, color=col, label=f'T = {T} K')
        nupk = 2.821 * k_ * T / h_
        a1.axvline(nupk / 1e12, color=col, ls=':', lw=0.8)
    a1.set_xlabel('frequency (THz)'); a1.set_ylabel('u(ν, T)  (10⁻¹⁵ J m⁻³ Hz⁻¹)')
    a1.set_title('Planck spectrum; dotted: peak at hν = 2.821 kT', fontsize=9); a1.legend(fontsize=8)
    x = np.linspace(1e-3, 14, 600)
    be = x ** 3 / np.expm1(x); mb = x ** 3 * np.exp(-x); fd = x ** 3 / (np.exp(x) + 1)
    a2.plot(x, be, color=BLUE, lw=2, label='Bose–Einstein: area π⁴/15 = 6.494')
    a2.plot(x, mb, color=GREY, ls='--', label='Maxwell–Boltzmann: area 6')
    a2.plot(x, fd, color=RED, ls='-.', label='Fermi–Dirac: area 7π⁴/120 = 5.682')
    a2.fill_between(x, be, color=BLUE, alpha=0.12)
    a2.set_xlabel('x = hν / kT'); a2.set_ylabel('x³ × occupation')
    a2.set_title('the integrand behind U ∝ T⁴', fontsize=9); a2.legend(fontsize=7.5)
    f.tight_layout()
    save('PGA-1-spectrum')


@fig('PGA-2-pressure')
def pga_pressure():
    f, ax = plt.subplots(figsize=(7.2, 4.2))
    T = np.logspace(2, 9, 300)
    sig = 5.670374e-8; c_ = 299792458.0; k_ = 1.380649e-23
    prad = 4 * sig / (3 * c_) * T ** 4
    ax.loglog(T, prad, color=RED, lw=2.5, label='radiation pressure (4σ/3c) T⁴')
    for n, lab, col in [(2.5e25, 'gas, air density (2.5·10²⁵ m⁻³)', BLUE), (1.0e32, 'gas, solar-core density (≈10³² m⁻³)', GREEN)]:
        ax.loglog(T, n * k_ * T, color=col, ls='--', label=lab)
    ax.plot(1.57e7, 4 * sig / (3 * c_) * 1.57e7 ** 4, 'o', color=RED)
    ax.annotate('Sun’s centre: 1.5·10¹³ Pa\n(gas: ≈2.5·10¹⁶ Pa)', xy=(1.57e7, 1.5e13), xytext=(2e5, 1e5), fontsize=8,
                arrowprops=dict(arrowstyle='->', color=INK))
    ax.plot(500, 4 * sig / (3 * c_) * 500 ** 4, 'o', color=RED)
    ax.annotate('oven, 500 K: 1.6·10⁻⁵ Pa', xy=(500, 1.6e-5), xytext=(1.5e3, 1e-8), fontsize=8,
                arrowprops=dict(arrowstyle='->', color=INK))
    ax.set_xlabel('temperature (K)'); ax.set_ylabel('pressure (Pa)')
    ax.set_title('photon-gas pressure grows as T⁴, gas pressure only as T', fontsize=9)
    ax.legend(fontsize=8, loc='upper left')
    f.tight_layout()
    save('PGA-2-pressure')


@fig('PGA-3-pv')
def pga_pv():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.4, 3.8))
    V = np.linspace(0.2, 3, 200)
    for T, col in [(1.0, BLUE), (1.2, ORANGE), (1.4, RED)]:
        a1.plot(V, np.full_like(V, T ** 4 / 3), color=col, lw=2, label=f'isotherm T = {T}')
    for S in [0.6, 1.0, 1.6]:
        Tad = (S / V) ** (1 / 3)
        a1.plot(V, Tad ** 4 / 3, color=GREY, ls='--', lw=1)
    a1.plot([], [], color=GREY, ls='--', label='adiabats P V^(4/3) = const')
    a1.set_ylim(0, 1.6); a1.set_xlabel('volume V (arb.)'); a1.set_ylabel('pressure P (arb.)')
    a1.set_title('P depends on T only: isotherms are horizontal', fontsize=9); a1.legend(fontsize=7.5)
    a2.set_xlim(0, 10); a2.set_ylim(0, 6); a2.axis('off')
    a2.add_patch(Rectangle((0.5, 1.5), 7.0, 3.0, fill=False, lw=2, color=INK))
    a2.add_patch(Rectangle((0.5, 1.5), 4.0, 3.0, color=ORANGE, alpha=0.25))
    a2.add_patch(Rectangle((4.5, 1.4), 0.3, 3.2, color=GREY))
    a2.plot([4.8, 8.6], [3.0, 3.0], color=GREY, lw=4)
    rng = np.random.default_rng(3)
    for _ in range(18):
        x0, y0 = rng.uniform(0.8, 4.2), rng.uniform(1.8, 4.2); ang = rng.uniform(0, 2 * np.pi)
        a2.add_patch(FancyArrowPatch((x0, y0), (x0 + 0.35 * np.cos(ang), y0 + 0.35 * np.sin(ang)), arrowstyle='->', color=RED, mutation_scale=7))
    a2.text(2.5, 0.9, 'black walls at T', ha='center', fontsize=8)
    a2.text(7.0, 0.6, 'piston pulled out slowly:\nW = −P V₀,  Q = U + P V₀ = H', ha='center', fontsize=8)
    a2.text(2.5, 4.9, 'photon gas: U = a V T⁴', ha='center', fontsize=8)
    a2.set_title('isothermal creation of a photon gas', fontsize=9)
    f.tight_layout()
    save('PGA-3-pv')



@fig('BSM-1-running')
def bsm_running():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 3.9), sharey=True)
    inv0 = np.array([59.0, 29.6, 8.47]); MZ = 91.19
    lmu = np.linspace(np.log10(MZ), 19, 300); t = (lmu - np.log10(MZ)) * np.log(10)
    for ax, b, title in [(a1, (4.1, -19 / 6, -7), 'Standard Model'), (a2, (6.6, 1, -3), 'MSSM (superpartners from M_Z, schematic)')]:
        for i, (col, lab) in enumerate([(BLUE, '1/α₁ (hypercharge, GUT-normalised)'), (GREEN, '1/α₂ (weak)'), (RED, '1/α₃ (strong)')]):
            ax.plot(lmu, inv0[i] - b[i] / (2 * np.pi) * t, color=col, lw=2, label=lab)
        ax.set_xlabel('log₁₀(μ / GeV)'); ax.set_title(title, fontsize=9); ax.set_ylim(0, 65)
    a2.axvspan(16.2, 16.45, color=ORANGE, alpha=0.3)
    a2.text(16.3, 55, 'near-meeting\n≈2·10¹⁶ GeV', fontsize=8, ha='center')
    a1.set_ylabel('inverse coupling 1/α')
    a1.legend(fontsize=7.5, loc='upper left')
    f.tight_layout()
    save('BSM-1-running')


@fig('BSM-2-hierarchy')
def bsm_hierarchy():
    f, ax = plt.subplots(figsize=(7.0, 3.8))
    L = np.logspace(3, 19, 200)
    yt2 = 2 * 172.57 ** 2 / 246.22 ** 2
    r = 3 * yt2 / (8 * np.pi ** 2) * L ** 2 / 125.2 ** 2
    ax.loglog(L, r, color=RED, lw=2.5, label='top-loop correction δm²_H / m²_H')
    ax.axhline(1, color=GREY, ls=':')
    for Lm, lab in [(1e4, '10 TeV: ≈240'), (2e16, 'GUT: ≈10²⁷'), (1.22e19, 'Planck: ≈4·10³²')]:
        v = 3 * yt2 / (8 * np.pi ** 2) * Lm ** 2 / 125.2 ** 2
        ax.plot(Lm, v, 'o', color=INK); ax.annotate(lab, (Lm, v), xytext=(10, -14) if Lm < 1e5 else (-70, 8), textcoords='offset points', fontsize=8)
    ax.set_xlabel('cut-off scale Λ (GeV)'); ax.set_ylabel('required cancellation')
    ax.set_title('hierarchy problem: how finely must the bare Higgs mass cancel the loop?', fontsize=9)
    ax.legend(fontsize=8, loc='lower right')
    f.tight_layout()
    save('BSM-2-hierarchy')


@fig('BSM-3-seesaw')
def bsm_seesaw():
    f, ax = plt.subplots(figsize=(7.0, 4.0))
    mD = np.logspace(-4, 3, 200)
    for mnu, col in [(0.05e-9, RED), (0.0086e-9, ORANGE)]:
        ax.loglog(mD, mD ** 2 / mnu, color=col, lw=2, label=f'm_ν = {mnu * 1e9 * 1000:.1f} meV')
    for m, lab in [(0.000511, 'e'), (0.1057, 'μ'), (1.777, 'τ'), (4.18, 'b'), (172.6, 't')]:
        ax.axvline(m, color=GREY, ls=':', lw=0.8); ax.text(m * 1.1, 1e-2, lab, fontsize=9)
    ax.axhspan(1e15, 1e17, color=BLUE, alpha=0.12); ax.text(2e-4, 3e15, 'GUT scale', fontsize=8, color=BLUE)
    ax.axhline(1.22e19, color=INK, ls='--', lw=1); ax.text(2e-4, 2e19, 'Planck mass', fontsize=8)
    ax.set_xlabel('Dirac mass m_D (GeV)'); ax.set_ylabel('heavy Majorana mass M = m_D² / m_ν (GeV)')
    ax.set_title('seesaw: a top-like Dirac mass points to M ≈ 6·10¹⁴ GeV', fontsize=9)
    ax.set_ylim(1e-3, 1e22); ax.legend(fontsize=8, loc='lower right')
    f.tight_layout()
    save('BSM-3-seesaw')



@fig('EDU-1-atwood')
def edu_atwood():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.9))
    a1.set_xlim(0, 6); a1.set_ylim(0, 8); a1.axis('off'); a1.set_aspect('equal')
    a1.add_patch(Circle((3, 6.6), 0.8, fill=False, lw=2, color=INK))
    a1.plot([2.6, 3.4], [7.9, 7.9], color=INK, lw=3); a1.plot([3, 3], [7.4, 7.9], color=INK)
    a1.plot([2.2, 2.2], [6.6, 3.0], color=GREY, lw=1.5); a1.plot([3.8, 3.8], [6.6, 4.4], color=GREY, lw=1.5)
    a1.add_patch(Rectangle((1.75, 2.0), 0.9, 1.0, color=RED, alpha=0.8)); a1.text(2.2, 2.5, 'm₁', ha='center', va='center', color='white')
    a1.add_patch(Rectangle((3.4, 3.6), 0.8, 0.8, color=BLUE, alpha=0.8)); a1.text(3.8, 4.0, 'm₂', ha='center', va='center', color='white')
    a1.add_patch(FancyArrowPatch((1.3, 3.0), (1.3, 1.6), arrowstyle='->', color=RED, mutation_scale=12)); a1.text(0.9, 2.3, 'a', color=RED)
    a1.add_patch(FancyArrowPatch((4.7, 3.6), (4.7, 5.0), arrowstyle='->', color=BLUE, mutation_scale=12)); a1.text(4.9, 4.3, 'a', color=BLUE)
    a1.add_patch(FancyArrowPatch((2.2, 3.0), (2.2, 3.9), arrowstyle='->', color=GREEN, mutation_scale=12)); a1.text(1.6, 3.5, 'T', color=GREEN)
    a1.add_patch(FancyArrowPatch((2.2, 2.0), (2.2, 0.8), arrowstyle='->', color=INK, mutation_scale=12)); a1.text(2.4, 1.1, 'm₁g', fontsize=9)
    a1.set_title('Atwood machine: a = (m₁ − m₂) g / (m₁ + m₂)', fontsize=9)
    dm = np.linspace(0, 1, 200)
    a2.plot(dm, 9.81 * dm, color=RED, lw=2, label='acceleration a (m/s²)')
    a2.plot(dm, 9.81 * (1 - dm ** 2), color=GREEN, lw=2, label='tension T ÷ (M/2),  M = m₁ + m₂')
    a2.plot(0.1, 0.981, 'o', color=INK); a2.annotate('0.55 kg vs 0.45 kg:\na = 0.981 m/s²  (g/10)', (0.1, 0.981), xytext=(0.3, 5.5), fontsize=8,
                                                      arrowprops=dict(arrowstyle='->', color=INK))
    a2.set_xlabel('(m₁ − m₂)/(m₁ + m₂)'); a2.set_ylabel('m/s²')
    a2.set_title('slowing gravity down: a small mass difference gives a small a', fontsize=9)
    a2.legend(fontsize=7.5, loc='center left')
    f.tight_layout()
    save('EDU-1-atwood')


@fig('EDU-2-hake')
def edu_hake():
    f, ax = plt.subplots(figsize=(6.6, 4.4))
    pre = np.linspace(0, 100, 200)
    for g, col, lab in [(0.23, GREY, 'traditional, ⟨g⟩ = 0.23'), (0.48, GREEN, 'interactive engagement, ⟨g⟩ = 0.48')]:
        ax.plot(pre, g * (100 - pre), color=col, lw=2, label=lab)
    for g in (0.3, 0.7):
        ax.plot(pre, g * (100 - pre), color=INK, ls=':', lw=0.8)
        ax.text(5, g * 95 + 1, f'g = {g}', fontsize=7)
    rng = np.random.default_rng(1)
    pt = rng.uniform(25, 55, 14); ax.scatter(pt, np.clip(rng.normal(0.23, 0.04, 14), 0.1, 0.4) * (100 - pt), color=GREY, s=18)
    pi_ = rng.uniform(20, 70, 30); ax.scatter(pi_, np.clip(rng.normal(0.48, 0.14, 30), 0.2, 0.8) * (100 - pi_), color=GREEN, s=18)
    ax.plot([40, 40], [0, 30], color=RED); ax.plot([40, 40], [12, 30], 'o', color=RED, ms=4)
    ax.annotate('pre 40%: post 52% → g = 0.2\n             post 70% → g = 0.5', (40, 30), xytext=(55, 50), fontsize=8, color=RED, arrowprops=dict(arrowstyle='->', color=RED))
    ax.set_xlabel('pre-test score (%)'); ax.set_ylabel('gain: post − pre (percentage points)')
    ax.set_title('Hake’s normalized gain (illustrative points, real means and spreads)', fontsize=9)
    ax.set_xlim(0, 100); ax.set_ylim(0, 70); ax.legend(fontsize=8)
    f.tight_layout()
    save('EDU-2-hake')


@fig('EDU-3-duit')
def edu_duit():
    f, ax = plt.subplots(figsize=(6.8, 3.8))
    data = [('mechanics', 792), ('electricity', 444), ('optics', 234), ('particle model', 226), ('heat/temperature', 192),
            ('energy', 176), ('astronomy', 121), ('quantum', 77), ('chaos', 35), ('sound', 28), ('magnetism', 25), ('relativity', 8)]
    ax.barh([d[0] for d in data][::-1], [d[1] for d in data][::-1], color=BLUE)
    for i, d in enumerate(data[::-1]):
        ax.text(d[1] + 8, i, str(d[1]), va='center', fontsize=8)
    ax.set_xlabel('publications on students’ ideas (Duit bibliography, 2005)')
    ax.set_title('where students’ misconceptions have been studied most', fontsize=9)
    f.tight_layout()
    save('EDU-3-duit')



@fig('PPO-1-ladder')
def ppo_ladder():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.2, 3.9))
    for n in range(7):
        a1.plot([0.2, 1.2], [n, n], color=BLUE, lw=2)
        a1.text(1.3, n, f'n = {n}:  E = {n} hν', va='center', fontsize=8)
        w = np.exp(-n / 1.5)
        a1.barh(n, 1.2 * w, left=2.6, height=0.5, color=ORANGE)
    a1.text(3.2, 6.3, 'Boltzmann weight e^(−n hν / kT)\n(kT = 1.5 hν)', fontsize=7.5, ha='center')
    a1.plot([4.4, 4.4], [0, 6.5], color=GREY, lw=6, alpha=0.4); a1.text(4.6, 3.2, 'classical:\nany E', fontsize=8)
    a1.set_xlim(0, 5.4); a1.set_ylim(-0.6, 7.2); a1.axis('off')
    a1.set_title('allowed energies of a Planck oscillator', fontsize=9)
    x = np.linspace(0.02, 6, 300)
    a2.plot(x, np.ones_like(x), color=GREY, ls='--', label='equipartition: ⟨E⟩ = kT')
    a2.plot(x, x / np.expm1(x), color=BLUE, lw=2, label='Planck: ⟨E⟩/kT = x/(eˣ − 1)')
    a2.plot(x, 1 - x / 2, color=RED, ls=':', label='classical limit: 1 − x/2 + …')
    a2.set_ylim(0, 1.1); a2.set_xlabel('x = hν / kT'); a2.set_ylabel('mean energy / kT')
    a2.set_title('high-frequency oscillators are “frozen out”', fontsize=9); a2.legend(fontsize=7.5)
    f.tight_layout()
    save('PPO-1-ladder')


@fig('PPO-2-catastrophe')
def ppo_catastrophe():
    f, ax = plt.subplots(figsize=(7.0, 4.0))
    h_, k_, c_ = 6.62607015e-34, 1.380649e-23, 299792458.0
    T = 5000; nu = np.linspace(1e12, 1.2e15, 600)
    rj = 8 * np.pi * nu ** 2 / c_ ** 3 * k_ * T
    pl = 8 * np.pi * h_ * nu ** 3 / c_ ** 3 / np.expm1(h_ * nu / (k_ * T))
    ax.plot(nu / 1e12, pl * 1e15, color=BLUE, lw=2.5, label='Planck (oscillators: E = n hν)')
    ax.plot(nu / 1e12, rj * 1e15, color=RED, ls='--', lw=2, label='Rayleigh–Jeans (equipartition)')
    ax.axvspan(400, 790, color=ORANGE, alpha=0.15); ax.text(595, 2.6, 'visible', ha='center', fontsize=8)
    ax.set_ylim(0, 3); ax.set_xlabel('frequency (THz)'); ax.set_ylabel('u(ν) at 5000 K  (10⁻¹⁵ J m⁻³ Hz⁻¹)')
    ax.set_title('the ultraviolet catastrophe and its cure', fontsize=9); ax.legend(fontsize=8)
    f.tight_layout()
    save('PPO-2-catastrophe')


@fig('PPO-3-photoelectric')
def ppo_photo():
    f, ax = plt.subplots(figsize=(6.8, 4.0))
    h_eV = 4.135667696e-15
    nu = np.linspace(4e14, 1.2e15, 100)
    for W, col, lab in [(2.28, ORANGE, 'sodium, W = 2.28 eV'), (4.31, GREY, 'zinc, W ≈ 4.3 eV')]:
        K = h_eV * nu - W
        ax.plot(nu / 1e14, np.where(K > 0, K, np.nan), color=col, lw=2, label=lab)
        ax.plot(W / h_eV / 1e14, 0, 'o', color=col)
    nu4 = 299792458 / 400e-9
    ax.plot(nu4 / 1e14, h_eV * nu4 - 2.28, 's', color=RED)
    ax.annotate('400 nm on sodium:\nK = 3.10 − 2.28 = 0.82 eV', (nu4 / 1e14, 0.82), xytext=(8.3, 0.25), fontsize=8, arrowprops=dict(arrowstyle='->', color=INK))
    ax.set_xlabel('light frequency (10¹⁴ Hz)'); ax.set_ylabel('maximum kinetic energy (eV)')
    ax.set_title('Einstein 1905: K = hν − W, slope h for every metal', fontsize=9)
    ax.set_ylim(-0.1, 3.0); ax.legend(fontsize=8, loc='upper left')
    f.tight_layout()
    save('PPO-3-photoelectric')



@fig('PRL-1-spectrum')
def prl_spectrum():
    f, ax = plt.subplots(figsize=(9.0, 3.2))
    bands = [(1e-9, 1e-5, 'radio', GREY), (1e-5, 1e-3, 'microwave', ORANGE), (1e-3, 1.65, 'infrared', RED),
             (1.65, 3.26, 'visible', GREEN), (3.26, 124, 'ultraviolet', BLUE), (124, 1.24e5, 'X-ray', INK), (1.24e5, 1e9, 'gamma', '#7b3294')]
    for lo, hi, lab, col in bands:
        ax.axvspan(lo, hi, color=col, alpha=0.18)
        ax.text(np.sqrt(lo * hi), 0.85, lab, ha='center', fontsize=8, transform=ax.get_xaxis_transform())
    marks = [(5.87e-6, '21 cm H line\n5.9 µeV', 0.55, -1.2), (1.01e-5, 'microwave oven\n2.45 GHz (10 µeV)', 0.08, 0.6), (6.3e-4, 'CMB photon\n0.63 meV', 0.55, 0),
             (2.33, '532 nm laser\n2.33 eV', 0.08, 0), (6e4, 'dental X-ray\n≈60 keV', 0.55, 0), (5.11e5, 'e⁺e⁻ annihilation\n511 keV', 0.08, 0.5)]
    for E, lab, y, dx in marks:
        ax.plot(E, 0.4, 'v', color=INK, transform=ax.get_xaxis_transform())
        ax.text(E * 10 ** dx, y, lab, ha='center', fontsize=7, transform=ax.get_xaxis_transform())
    ax.set_xscale('log'); ax.set_xlim(1e-9, 1e9); ax.set_yticks([])
    ax.set_xlabel('photon energy E = hν (eV)')
    sec = ax.secondary_xaxis('top', functions=(lambda E: 1239.84 / np.maximum(E, 1e-30), lambda L: 1239.84 / np.maximum(L, 1e-30)))
    sec.set_xlabel('wavelength λ = hc/E (nm)')
    f.tight_layout()
    save('PRL-1-spectrum')


@fig('PRL-2-debroglie')
def prl_debroglie():
    f, ax = plt.subplots(figsize=(7.0, 4.2))
    h_, c_, e_ = 6.62607015e-34, 299792458.0, 1.602176634e-19
    E = np.logspace(-3, 6, 300)
    for m, col, lab in [(9.1093837e-31, BLUE, 'electron'), (1.67492750e-27, GREEN, 'neutron')]:
        p_ = np.sqrt((E * e_ / c_) ** 2 + 2 * m * E * e_)
        ax.loglog(E, h_ / p_ * 1e9, color=col, lw=2, label=lab + ':  λ = h/p')
    ax.loglog(E, h_ * c_ / (E * e_) * 1e9, color=ORANGE, lw=2, ls='--', label='photon:  λ = hc/E')
    ax.plot(54, 0.1669, 'o', color=RED); ax.annotate('Davisson–Germer: 54 eV → 0.167 nm', (54, 0.1669), xytext=(150, 2), fontsize=8, arrowprops=dict(arrowstyle='->', color=INK))
    ax.plot(0.0253, 0.1798, 's', color=GREEN); ax.annotate('thermal neutron 25 meV → 0.18 nm', (0.0253, 0.18), xytext=(0.002, 0.004), fontsize=8, arrowprops=dict(arrowstyle='->', color=INK))
    ax.axhspan(0.05, 0.5, color=GREY, alpha=0.15); ax.text(2e3, 0.3, 'interatomic distances', fontsize=8)
    ax.set_xlabel('kinetic energy (eV)'); ax.set_ylabel('wavelength (nm)')
    ax.set_title('same energy, very different wavelengths', fontsize=9); ax.legend(fontsize=8, loc='upper right')
    f.tight_layout()
    save('PRL-2-debroglie')


@fig('PRL-3-bohr')
def prl_bohr():
    f, ax = plt.subplots(figsize=(6.6, 4.2))
    R = 13.598
    for n in range(1, 8):
        En = -R / n ** 2
        ax.plot([0, 6.5], [En, En], color=INK, lw=1)
        if n <= 4:
            ax.text(6.6, En, f'n = {n}: {En:.2f} eV', va='center', fontsize=7.5)
    ax.text(6.6, -0.35, 'n = 5, 6, 7 …', va='center', fontsize=7.5)
    cols = {3: RED, 4: '#1f9bd6', 5: '#3b3bd6', 6: '#7b3294'}
    for i, (nu, col) in enumerate(cols.items()):
        x0 = 1.0 + i * 1.2
        E2, Eu = -R / 4, -R / nu ** 2
        ax.add_patch(FancyArrowPatch((x0, Eu), (x0, E2), arrowstyle='->', color=col, mutation_scale=12, lw=2))
        lam = 1239.84 / (Eu - E2)
        ax.text(x0 + 0.1, (E2 + Eu) / 2, f'{lam:.0f} nm\n{Eu - E2:.2f} eV', fontsize=7, color=col)
    ax.set_ylim(-14.2, 0.6); ax.set_xlim(0, 9); ax.set_xticks([])
    ax.set_ylabel('energy (eV)')
    ax.set_title('Bohr condition ΔE = hν: the Balmer lines of hydrogen', fontsize=9)
    f.tight_layout()
    save('PRL-3-bohr')



@fig('PPT-1-shell')
def ppt_shell():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.2, 3.8))
    a1.set_aspect('equal'); a1.axis('off')
    th = np.linspace(0, 2 * np.pi, 200)
    a1.plot(np.cos(th), np.sin(th), color=BLUE, lw=2)
    t0 = 0.9
    a1.plot([np.cos(t0), np.cos(t0)], [-np.sin(t0), np.sin(t0)], color=ORANGE, lw=3, label='ring at angle θ')
    P = (2.4, 0)
    a1.plot(*P, 'o', color=RED); a1.text(2.45, 0.08, 'P', fontsize=10)
    a1.plot([0, P[0]], [0, 0], color=GREY, ls=':'); a1.text(1.2, -0.15, 'r', fontsize=9)
    a1.plot([np.cos(t0), P[0]], [np.sin(t0), 0], color=INK, lw=1); a1.text(1.75, 0.45, 's', fontsize=9)
    a1.plot([0, np.cos(t0)], [0, np.sin(t0)], color=GREY, lw=1); a1.text(0.18, 0.42, 'R', fontsize=9)
    a1.add_patch(Arc((0, 0), 0.5, 0.5, theta1=0, theta2=np.degrees(t0), color=INK)); a1.text(0.3, 0.08, 'θ', fontsize=9)
    a1.set_xlim(-1.3, 2.8); a1.set_ylim(-1.3, 1.3); a1.legend(fontsize=8, loc='lower left')
    a1.set_title('shell theorem: summing rings of a thin shell', fontsize=9)
    r = np.linspace(0.02, 4, 400)
    g_ball = np.where(r < 1, r, 1 / r ** 2); g_shell = np.where(r < 1, 0, 1 / r ** 2)
    a2.plot(r, 1 / r ** 2, color=GREY, ls='--', label='point mass: GM/r²')
    a2.plot(r, g_ball, color=BLUE, lw=2, label='uniform ball')
    a2.plot(r, g_shell, color=ORANGE, lw=2, label='thin shell')
    a2.axvline(1, color=INK, ls=':', lw=0.8); a2.text(1.05, 2.6, 'surface r = R', fontsize=8)
    a2.set_ylim(0, 3); a2.set_xlabel('r / R'); a2.set_ylabel('field / (GM/R²)')
    a2.set_title('outside, a sphere is exactly a point', fontsize=9); a2.legend(fontsize=8)
    f.tight_layout()
    save('PPT-1-shell')


@fig('PPT-2-sizes')
def ppt_sizes():
    f, ax = plt.subplots(figsize=(8.6, 3.0))
    items = [(5.29e-11, 'Bohr radius\n52 900 fm', BLUE), (2.4263e-12, 'Compton wavelength\nof electron, 2426 fm', GREY),
             (2.818e-15, 'classical electron\nradius 2.82 fm', ORANGE), (0.841e-15, 'proton charge\nradius 0.84 fm', RED),
             (1e-18, 'electron: no structure\nseen above this', GREEN)]
    for i, (x, lab, col) in enumerate(items):
        ax.plot(x, 0, 'o', color=col, ms=9)
        ax.text(x, 0.35 if i % 2 == 0 else -0.6, lab, ha='center', fontsize=8, color=col)
    ax.set_xscale('log'); ax.set_xlim(1e-19, 1e-9); ax.set_ylim(-1, 1); ax.set_yticks([])
    ax.axhline(0, color=INK, lw=0.8)
    ax.set_xlabel('length (m)')
    ax.set_title('how “point-like” are the particles?', fontsize=9)
    f.tight_layout()
    save('PPT-2-sizes')


@fig('PPT-3-earnshaw')
def ppt_earnshaw():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.8))
    x = np.linspace(-0.9, 0.9, 200); X, Y = np.meshgrid(x, x)
    ch = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
    V = sum(1 / np.sqrt((X - a) ** 2 + (Y - b) ** 2) for a, b in ch)
    cs = a1.contour(X, Y, V, levels=20, cmap='viridis')
    a1.plot(0, 0, 'o', color=RED); a1.set_aspect('equal')
    a1.set_title('potential of 4 equal charges at (±1, ±1)', fontsize=9)
    a1.set_xlabel('x'); a1.set_ylabel('y')
    z = np.linspace(-0.9, 0.9, 200)
    Vx = sum(1 / np.sqrt((z - a) ** 2 + b ** 2 + 0 ** 2) for a, b in ch)
    Vz = sum(1 / np.sqrt(a ** 2 + b ** 2 + z ** 2) for a, b in ch)
    a2.plot(z, Vx - Vx[100], color=BLUE, lw=2, label='along x (in the plane): minimum')
    a2.plot(z, Vz - Vz[100], color=RED, lw=2, label='along z (out of the plane): maximum')
    a2.axhline(0, color=GREY, lw=0.8)
    a2.set_xlabel('displacement from centre'); a2.set_ylabel('V − V(0)  (arb.)')
    a2.set_title('Earnshaw: a saddle, never a minimum in 3D', fontsize=9); a2.legend(fontsize=8)
    f.tight_layout()
    save('PPT-3-earnshaw')



@fig('PSR-1-inverse')
def psr_inverse():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.2, 3.8))
    a1.set_aspect('equal'); a1.axis('off')
    a1.plot(0, 0, '*', color=ORANGE, ms=16)
    for r, col in [(1, BLUE), (2, GREEN), (3, RED)]:
        th = np.linspace(-0.35, 0.35, 50)
        a1.plot(r * np.cos(th), r * np.sin(th), color=col, lw=3)
        a1.text(r * np.cos(0.35) + 0.05, r * np.sin(0.35) + 0.12, f'r = {r}: area ×{r * r}', fontsize=8, color=col, ha='center')
    for th in (-0.35, 0.35):
        a1.plot([0, 3.3 * np.cos(th)], [0, 3.3 * np.sin(th)], color=GREY, ls=':')
    a1.set_xlim(-0.3, 4.8); a1.set_ylim(-1.6, 1.6)
    a1.set_title('the same power spreads over r² times more area', fontsize=9)
    r = np.logspace(0, 3, 200)
    a2.semilogx(r, 10 * np.log10(1 / (4 * np.pi * r ** 2) / 1e-12), color=BLUE, lw=2, label='1 W isotropic sound source')
    a2.plot(10, 89.0, 'o', color=RED); a2.annotate('10 m: 89 dB', (10, 89), xytext=(20, 95), fontsize=8, arrowprops=dict(arrowstyle='->', color=INK))
    a2.plot([100, 200], [69.0, 63.0], 'o-', color=GREEN); a2.text(120, 72, 'distance ×2: −6.02 dB', fontsize=8, color=GREEN)
    a2.set_xlabel('distance r (m)'); a2.set_ylabel('sound level (dB re 10⁻¹² W/m²)')
    a2.set_title('inverse square in decibels', fontsize=9); a2.legend(fontsize=8)
    f.tight_layout()
    save('PSR-1-inverse')


@fig('PSR-2-airy')
def psr_airy():
    from scipy.special import j1
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.6))
    x = np.linspace(-12, 12, 1000); xx = np.where(x == 0, 1e-9, x)
    airy = (2 * j1(xx) / xx) ** 2
    a1.plot(x / 3.8317, airy, color=BLUE, lw=2, label='point source (Airy pattern)')
    a1.plot((x + 3.8317) / 3.8317, (2 * j1(np.where(x == 0, 1e-9, x)) / np.where(x == 0, 1e-9, x)) ** 2 * 0.7, color=RED, lw=1.5, ls='--',
            label='second source at 1.22 λ/D')
    a1.set_xlabel('angle / (1.22 λ/D)'); a1.set_ylabel('intensity'); a1.legend(fontsize=7.5)
    a1.set_title('Rayleigh criterion: just resolved', fontsize=9)
    stars = [('Sirius', 6.0e-3), ('Proxima Cen', 1.0e-3), ('Betelgeuse', 0.05), ('R Doradus', 0.057), ('Sun at 10 pc', 9.3e-4)]
    for i, (n, th) in enumerate(stars):
        a2.barh(i, th * 1000, color=ORANGE)
        a2.text(th * 1000 * 1.1, i, f'{th * 1000:g} mas', va='center', fontsize=8)
    a2.set_yticks(range(len(stars))); a2.set_yticklabels([s_[0] for s_ in stars], fontsize=8)
    for lab, lim, col in [('Hubble 2.4 m', 57.7, BLUE), ('VLTI interferometer ≈130 m', 1.1, GREEN)]:
        a2.axvline(lim, color=col, ls=':'); a2.text(lim * 1.05, 4.3, lab, fontsize=7.5, color=col, rotation=90, va='top')
    a2.set_xscale('log'); a2.set_xlabel('angular diameter (milliarcseconds)')
    a2.set_title('almost every star is a point source', fontsize=9)
    f.tight_layout()
    save('PSR-2-airy')


@fig('PSR-3-rankine')
def psr_rankine():
    f, ax = plt.subplots(figsize=(7.2, 3.8))
    U = 1.0; m = 1.0
    x = np.linspace(-3, 6, 400); y = np.linspace(-3, 3, 300); X, Y = np.meshgrid(x, y)
    psi = U * Y + m / (2 * np.pi) * np.arctan2(Y, X)
    ax.contour(X, Y, psi, levels=np.linspace(-3, 3, 25), colors=[BLUE], linewidths=0.8, linestyles='solid')
    ax.contour(X, Y, psi, levels=[-m / 2 + 1e-3, m / 2 - 1e-3], colors=[RED], linewidths=2, linestyles='solid')
    a = m / (2 * np.pi * U)
    ax.plot(-a, 0, 'o', color=INK); ax.text(-a - 0.9, 0.25, 'stagnation\npoint', fontsize=8)
    ax.plot(0, 0, '*', color=ORANGE, ms=14)
    ax.text(2.5, 0.0, 'source fluid', fontsize=9, color=RED, ha='center')
    ax.set_aspect('equal'); ax.set_xlabel('x'); ax.set_ylabel('y')
    ax.set_title('a point source in a uniform stream: the Rankine half-body (2D)', fontsize=9)
    f.tight_layout()
    save('PSR-3-rankine')



@fig('POL-1-cloud')
def pol_cloud():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.2, 3.9))
    a1.set_aspect('equal'); a1.axis('off')
    for i in range(-4, 5):
        for j in range(-3, 4):
            x0, y0 = i, j
            r = np.hypot(x0 - 0.5, y0 - 0.5) + 1e-9
            pos = (i + j) % 2 == 0
            d = 0.28 * np.exp(-r / 2.0)
            dx, dy = ((x0 - 0.5) / r * d, (y0 - 0.5) / r * d)
            if pos:
                dx, dy = -dx, -dy
            a1.add_patch(Circle((x0 + dx, y0 + dy), 0.22, color=RED if pos else BLUE, alpha=0.85))
            a1.text(x0 + dx, y0 + dy, '+' if pos else '−', ha='center', va='center', color='white', fontsize=8)
    a1.add_patch(Circle((0.5, 0.5), 0.12, color=INK)); a1.text(0.72, 0.62, 'e⁻', fontsize=10)
    a1.add_patch(Circle((0.5, 0.5), 1.8, fill=False, ls='--', color=ORANGE, lw=1.5))
    a1.set_xlim(-4.6, 4.6); a1.set_ylim(-3.6, 3.6)
    a1.set_title('an electron in an ionic crystal: + ions pulled in, − ions pushed out', fontsize=9)
    r = np.linspace(-6, 6, 400)
    a2.plot(r, -1 / np.sqrt(r ** 2 + 1.0), color=BLUE, lw=2, label='self-induced polarization well')
    psi = np.exp(-r ** 2 / 4.0)
    a2.plot(r, 0.6 * psi ** 2 - 0.85, color=RED, lw=2, label='electron density |ψ|²')
    a2.axhline(-0.55, color=GREY, ls=':'); a2.text(2.5, -0.5, 'polaron level', fontsize=8)
    a2.set_xlabel('distance (arb.)'); a2.set_yticks([])
    a2.set_title('the distortion digs a well that traps its own electron', fontsize=9); a2.legend(fontsize=7.5, loc='lower right')
    f.tight_layout()
    save('POL-1-cloud')


@fig('POL-2-alpha')
def pol_alpha():
    f, ax = plt.subplots(figsize=(7.2, 4.2))
    data = [('InSb', 0.023), ('InAs', 0.052), ('GaAs', 0.068), ('GaP', 0.20), ('CdTe', 0.29), ('ZnSe', 0.43), ('CdS', 0.53),
            ('AgBr', 1.53), ('AgCl', 1.84), ('α-Al₂O₃', 2.40), ('KI', 2.5), ('TlBr', 2.55), ('KBr', 3.05), ('RbI', 3.16),
            ('Bi₁₂SiO₂₀', 3.18), ('CdF₂', 3.2), ('KCl', 3.44), ('CsI', 3.67), ('SrTiO₃', 3.77), ('RbCl', 3.81)]
    cols = [GREEN if a < 1 else (ORANGE if a < 3 else RED) for _, a in data]
    ax.barh([d[0] for d in data], [d[1] for d in data], color=cols)
    ax.set_xscale('log'); ax.set_xlabel('Fröhlich coupling constant α')
    ax.axvline(1, color=GREY, ls=':'); ax.axvline(6, color=GREY, ls=':')
    ax.set_ylim(-0.8, 21.2)
    ax.text(0.025, 20.2, 'weak: covalent / III–V', fontsize=8, color=GREEN)
    ax.text(1.05, 20.2, 'intermediate: ionic', fontsize=8, color=RED)
    ax.set_title('Fröhlich coupling in real materials', fontsize=9)
    f.tight_layout()
    save('POL-2-alpha')


@fig('POL-3-energy')
def pol_energy():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.2, 3.8))
    a = np.linspace(0, 12, 300)
    a1.plot(a, -a - 0.0159 * a ** 2, color=BLUE, lw=2, label='weak coupling: −α − 0.0159α²')
    a1.plot(a, -0.108513 * a ** 2, color=RED, lw=2, ls='--', label='strong coupling: −0.1085α² (Landau–Pekar)')
    aa = a[a > 4]
    a1.plot(aa, -aa ** 2 / (3 * np.pi) - 2.83, color=GREEN, lw=1.5, ls=':', label='Feynman, large α: −α²/3π − 2.83')
    a1.set_xlabel('α'); a1.set_ylabel('ground-state energy / ħω_LO'); a1.legend(fontsize=7)
    a1.set_title('polaron self-energy', fontsize=9)
    a2.plot(a[a < 4], (1 + a / 6 + 0.0236 * a ** 2)[a < 4], color=BLUE, lw=2, label='m*/m ≈ 1 + α/6 + 0.0236α²')
    for nm, al in [('GaAs', 0.068), ('AgBr', 1.53), ('KCl', 3.44)]:
        a2.plot(al, 1 + al / 6 + 0.0236 * al ** 2, 'o', color=RED); a2.text(al + 0.08, 1 + al / 6 + 0.0236 * al ** 2 - 0.05, nm, fontsize=8)
    a2.set_xlabel('α'); a2.set_ylabel('polaron mass / band mass'); a2.legend(fontsize=7.5)
    a2.set_title('heavier with stronger coupling', fontsize=9)
    f.tight_layout()
    save('POL-3-energy')



@fig('PLY-1-walks')
def ply_walks():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 4.2))
    rng = np.random.default_rng(7)
    N = 400
    steps = rng.integers(0, 4, N); dirs = np.array([[1, 0], [-1, 0], [0, 1], [0, -1]])
    xy = np.vstack([[0, 0], np.cumsum(dirs[steps], axis=0)])
    a1.plot(xy[:, 0], xy[:, 1], color=BLUE, lw=0.9)
    a1.plot(*xy[0], 'o', color=GREEN); a1.plot(*xy[-1], 'o', color=RED)
    a1.annotate('', xy[-1], xy[0], arrowprops=dict(arrowstyle='->', color=RED, lw=1.5))
    a1.set_aspect('equal'); a1.set_title(f'ideal chain (random walk), N = {N}\n√N = 20 steps expected end-to-end', fontsize=9)

    def saw(N, tries=5000):
        for _ in range(tries):
            pos = [(0, 0)]; occ = {(0, 0)}
            ok = True
            for _ in range(N):
                x, y = pos[-1]
                nb = [(x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)]
                nb = [q for q in nb if q not in occ]
                if not nb:
                    ok = False; break
                q = nb[rng.integers(len(nb))]
                pos.append(q); occ.add(q)
            if ok:
                return np.array(pos)
        return np.array(pos)
    sw = saw(150)
    a2.plot(sw[:, 0], sw[:, 1], color=ORANGE, lw=1.2)
    a2.plot(*sw[0], 'o', color=GREEN); a2.plot(*sw[-1], 'o', color=RED)
    a2.set_aspect('equal'); a2.set_title('self-avoiding walk, N = 150: no site visited twice\n(swollen: R ∝ N^ν, ν = 3/4 in 2D, ≈0.588 in 3D)', fontsize=9)
    f.tight_layout()
    save('PLY-1-walks')


@fig('PLY-2-scaling')
def ply_scaling():
    f, ax = plt.subplots(figsize=(6.8, 4.2))
    N = np.logspace(1, 6, 100)
    for nu, col, lab in [(1, GREY, 'rigid rod, ν = 1'), (0.588, RED, 'good solvent, ν ≈ 3/5 (Flory) / 0.588'),
                         (0.5, BLUE, 'θ solvent / ideal, ν = 1/2'), (1 / 3, GREEN, 'poor solvent (globule), ν = 1/3')]:
        ax.loglog(N, N ** nu, color=col, lw=2, label=lab)
    ax.set_xlabel('number of segments N'); ax.set_ylabel('size R / b')
    ax.set_title('the size of a polymer coil depends on the solvent', fontsize=9); ax.legend(fontsize=8)
    f.tight_layout()
    save('PLY-2-scaling')


@fig('PLY-3-spring')
def ply_spring():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 3.8))
    R = np.linspace(0, 3, 300)
    P = 4 * np.pi * R ** 2 * (3 / (2 * np.pi)) ** 1.5 * np.exp(-1.5 * R ** 2)
    a1.plot(R, P, color=BLUE, lw=2)
    a1.axvline(1, color=RED, ls=':'); a1.text(1.05, 0.9, '√⟨R²⟩ = b√N', fontsize=8, color=RED)
    a1.set_xlabel('end-to-end distance R / (b√N)'); a1.set_ylabel('probability density')
    a1.set_title('Gaussian chain: distribution of |R|', fontsize=9)
    a2.plot(R, 1.5 * R ** 2, color=RED, lw=2, label='ΔF / kT = 3R²/(2Nb²)')
    a2.plot(R, -np.log(np.maximum(np.exp(-1.5 * R ** 2), 1e-300)), color=INK, ls=':', lw=1, label='−ln P(R) (same curve)')
    a2.set_xlabel('R / (b√N)'); a2.set_ylabel('free energy / kT'); a2.legend(fontsize=8)
    a2.set_title('entropic spring: K = 3kT/(Nb²)', fontsize=9)
    f.tight_layout()
    save('PLY-3-spring')



@fig('PSC-1-timeline')
def psc_timeline():
    f, ax = plt.subplots(figsize=(9.6, 3.4))
    ev = [(1833, 'Berzelius: "polymer"'), (1844, 'Goodyear: vulcanised rubber'), (1884, 'Chardonnet: rayon'),
          (1907, 'Baekeland: Bakelite'), (1920, 'Staudinger: macromolecules'), (1935, 'Carothers: nylon'),
          (1938, 'Plunkett: Teflon'), (1953, 'Ziegler–Natta catalysts'), (1965, 'Kwolek: Kevlar'),
          (1977, 'conducting polyacetylene'), (1991, 'de Gennes: Nobel (physics)')]
    ax.axhline(0, color=INK, lw=1.5)
    hs = [0.5, -0.5, 0.5, -0.5, 0.5, -0.5, 0.85, -0.85, 0.5, -0.5, 0.85]
    for i, (y, lab) in enumerate(ev):
        h = hs[i]
        ax.plot([y, y], [0, h * 0.8], color=GREY, lw=0.8)
        ax.plot(y, 0, 'o', color=BLUE)
        ax.text(y, h, f'{y}\n{lab}', ha='center', va='center', fontsize=7)
    ax.set_xlim(1820, 2005); ax.set_ylim(-1.1, 1.1); ax.set_yticks([])
    ax.set_title('milestones of polymer science', fontsize=9)
    for sp in ('left', 'right', 'top'):
        ax.spines[sp].set_visible(False)
    f.tight_layout()
    save('PSC-1-timeline')


@fig('PSC-2-stepgrowth')
def psc_stepgrowth():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.2, 3.8))
    p = np.linspace(0, 0.999, 500)
    a1.semilogy(p, 1 / (1 - p), color=BLUE, lw=2, label='r = 1 (exact stoichiometry)')
    for r, col in [(0.99, ORANGE), (0.95, RED)]:
        a1.semilogy(p, (1 + r) / (1 + r - 2 * r * p), color=col, lw=2, label=f'r = {r}')
    a1.axvline(0.99, color=GREY, ls=':'); a1.text(0.93, 150, 'p = 0.99 → Xₙ = 100', fontsize=8, ha='right')
    a1.set_xlabel('extent of reaction p'); a1.set_ylabel('number-average degree of polymerization Xₙ')
    a1.set_title('Carothers: long chains need p → 1', fontsize=9); a1.legend(fontsize=8, loc='upper left')
    x = np.arange(1, 600)
    for pp, col in [(0.98, BLUE), (0.99, RED)]:
        w = x * (1 - pp) ** 2 * pp ** (x - 1)
        a2.plot(x, w, color=col, lw=2, label=f'p = {pp}: Xₙ = {1 / (1 - pp):.0f}, PDI = {1 + pp}')
    a2.set_xlabel('chain length x'); a2.set_ylabel('weight fraction w(x)')
    a2.set_title('Flory–Schulz distribution', fontsize=9); a2.legend(fontsize=8)
    f.tight_layout()
    save('PSC-2-stepgrowth')


@fig('PSC-3-floryfox')
def psc_floryfox():
    f, ax = plt.subplots(figsize=(6.4, 3.8))
    M = np.logspace(3, 6, 200)
    ax.semilogx(M, 373 - 1e5 / M, color=BLUE, lw=2, label='Flory–Fox: T_g = 373 K − 10⁵/Mₙ')
    ax.axhline(373, color=GREY, ls=':'); ax.text(1.5e3, 375, 'T_g∞ = 373 K (100 °C)', fontsize=8)
    ax.plot(1e4, 363, 'o', color=RED); ax.annotate('Mₙ = 10 000: 363 K', (1e4, 363), xytext=(2.5e4, 330), fontsize=8, arrowprops=dict(arrowstyle='->', color=INK))
    ax.set_xlabel('number-average molar mass Mₙ (g/mol)'); ax.set_ylabel('glass transition T_g (K)')
    ax.set_title('polystyrene: short chains have more chain ends → more free volume', fontsize=9)
    ax.set_ylim(260, 385); ax.legend(fontsize=8, loc='lower right')
    f.tight_layout()
    save('PSC-3-floryfox')



@fig('PMS-1-gaussian')
def pms_gaussian():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.2, 3.6))
    x = np.linspace(-6, 6, 400); k = np.linspace(-6, 6, 400)
    for s_, col in [(0.5, RED), (1.0, BLUE), (2.0, GREEN)]:
        a1.plot(x, np.exp(-x ** 2 / (2 * s_ ** 2)) / np.sqrt(2 * np.pi * s_ ** 2), color=col, lw=2, label=f'σₓ = {s_}')
        sk = 1 / (2 * s_)
        a2.plot(k, np.exp(-k ** 2 / (2 * sk ** 2)) / np.sqrt(2 * np.pi * sk ** 2), color=col, lw=2, label=f'σₖ = {sk:g}')
    a1.set_xlabel('x'); a1.set_ylabel('|ψ(x)|²'); a1.set_title('position space', fontsize=9); a1.legend(fontsize=8)
    a2.set_xlabel('k'); a2.set_ylabel('|φ(k)|²'); a2.set_title('momentum space: narrow ↔ wide, σₓσₖ = 1/2', fontsize=9); a2.legend(fontsize=8)
    f.tight_layout()
    save('PMS-1-gaussian')


@fig('PMS-2-phasespace')
def pms_phasespace():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.0, 4.0))
    th = np.linspace(0, 2 * np.pi, 200)
    for E in (0.5, 1, 2):
        a1.plot(np.sqrt(2 * E) * np.cos(th), np.sqrt(2 * E) * np.sin(th), color=BLUE)
    a1.add_patch(FancyArrowPatch((1.8, 0.3), (0.3, 1.8), connectionstyle='arc3,rad=0.4', arrowstyle='->', color=RED, mutation_scale=14))
    a1.text(1.3, 1.35, 'Fourier transform:\nrotate by 90°', fontsize=8, color=RED)
    a1.set_aspect('equal'); a1.set_xlabel('x'); a1.set_ylabel('p')
    a1.set_title('oscillator orbits in phase space (ħ = m = ω = 1)', fontsize=9)
    from numpy.polynomial.hermite import hermval
    xx = np.linspace(-4, 4, 400)
    for n, col in [(0, BLUE), (1, RED), (2, GREEN)]:
        c_ = np.zeros(n + 1); c_[n] = 1
        psi = hermval(xx, c_) * np.exp(-xx ** 2 / 2)
        psi /= np.sqrt(np.trapezoid(psi ** 2, xx))
        a2.plot(xx, psi + 1.2 * n, color=col, lw=2)
        a2.text(3.0, 1.2 * n + 0.25, f'n = {n}: FT = (−i)^{n} × same', fontsize=8, color=col)
    a2.set_xlabel('x or p'); a2.set_yticks([])
    a2.set_title('oscillator eigenfunctions look the same in x and p', fontsize=9)
    f.tight_layout()
    save('PMS-2-phasespace')


@fig('PMS-3-brillouin')
def pms_brillouin():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.2, 3.6))
    a = 1.0; k = np.linspace(-3 * np.pi, 3 * np.pi, 600)
    a1.plot(k, k ** 2, color=GREY, ls='--', label='free electron E = ħ²k²/2m')
    for G in (-2 * np.pi, 0, 2 * np.pi):
        a1.plot(k, (k - G) ** 2, color=BLUE, lw=1)
    a1.axvspan(-np.pi, np.pi, color=ORANGE, alpha=0.15); a1.text(0, 3, '1st Brillouin zone', fontsize=8, ha='center')
    a1.set_ylim(0, 100); a1.set_xlabel('k (units of 1/a)'); a1.set_ylabel('E (arb.)')
    a1.set_title('repeated-zone picture: k ≡ k + 2π/a', fontsize=9); a1.legend(fontsize=7, loc='upper center', bbox_to_anchor=(0.5, 1.0))
    n = np.arange(0, 9)
    xx = np.linspace(0, 8, 400)
    k1 = 0.6; k2 = 0.6 + 2 * np.pi
    a2.plot(xx, np.cos(k2 * xx), color=GREY, lw=0.8, label='cos((k + 2π/a)x)')
    a2.plot(xx, np.cos(k1 * xx), color=BLUE, lw=2, label='cos(kx)')
    a2.plot(n, np.cos(k1 * n), 'o', color=RED, label='values at the atoms x = na')
    a2.set_xlabel('x / a'); a2.legend(fontsize=7.5, loc='lower left')
    a2.set_title('on the lattice sites the two waves are identical (aliasing)', fontsize=9)
    f.tight_layout()
    save('PMS-3-brillouin')



@fig('MXE-1-binary')
def mxe_binary():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.2, 3.8))
    p = np.linspace(1e-4, 1 - 1e-4, 400)
    H = -p * np.log(p) - (1 - p) * np.log(1 - p)
    a1.plot(p, H, color=BLUE, lw=2, label='H(p) = −p ln p − (1−p) ln(1−p)')
    a1.axhline(np.log(2), color=RED, ls=':'); a1.text(0.02, np.log(2) + 0.02, 'ln 2 (uniform)', fontsize=8, color=RED)
    a1.plot(p, np.minimum(1, 1) * 0 + (np.log(2) + (p - 0.5) * 0), color='none')
    a1.set_xlabel('p'); a1.set_ylabel('entropy (nats)'); a1.legend(fontsize=8, loc='lower center')
    a1.set_title('two outcomes: entropy is largest at p = 1/2', fontsize=9)
    labels = ['(4,4,4)', '(5,4,3)', '(6,3,3)', '(6,6,0)', '(8,2,2)', '(12,0,0)']
    from math import factorial as F
    Ws = [F(12) // (F(a) * F(b) * F(c)) for a, b, c in [(4, 4, 4), (5, 4, 3), (6, 3, 3), (6, 6, 0), (8, 2, 2), (12, 0, 0)]]
    a2.bar(labels, Ws, color=[GREEN] + [BLUE] * 5)
    for i, w in enumerate(Ws):
        a2.text(i, w * 1.02 + 200, f'{w:,}', ha='center', fontsize=7.5)
    a2.set_ylabel('multiplicity W = 12!/(n₁!n₂!n₃!)')
    a2.set_title('Wallis: 12 quanta in 3 buckets', fontsize=9)
    f.tight_layout()
    save('MXE-1-binary')


@fig('MXE-2-dice')
def mxe_dice():
    f, ax = plt.subplots(figsize=(6.8, 3.8))
    faces = np.arange(1, 7)
    for mean, col in [(3.5, GREY), (4.5, RED), (2.5, BLUE)]:
        from scipy.optimize import brentq
        g = lambda x: (faces * x ** faces).sum() / (x ** faces).sum() - mean
        x = brentq(g, 0.2, 5.0)
        pr = x ** faces / (x ** faces).sum()
        off = {3.5: 0, 4.5: 0.27, 2.5: -0.27}[mean]
        ax.bar(faces + off, pr, width=0.25, color=col, label=f'mean {mean}: x = e^λ = {x:.4f}')
    ax.set_xlabel('face'); ax.set_ylabel('probability'); ax.legend(fontsize=8)
    ax.set_title('Jaynes’s Brandeis dice: the least-biased die with a given mean', fontsize=9)
    f.tight_layout()
    save('MXE-2-dice')


@fig('MXE-3-continuous')
def mxe_continuous():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.2, 3.6))
    x = np.linspace(0, 6, 300)
    a1.plot(x, np.exp(-x), color=BLUE, lw=2, label='max entropy, mean fixed: exponential')
    a1.plot(x, np.where(x < 2, 0.5, 0), color=GREY, ls='--', label='uniform on [0, 2] (same mean, lower H)')
    a1.set_xlabel('x ≥ 0'); a1.legend(fontsize=7.5); a1.set_title('Boltzmann: fix ⟨E⟩ → p ∝ e^(−βE)', fontsize=9)
    xx = np.linspace(-4, 4, 300)
    a2.plot(xx, np.exp(-xx ** 2 / 2) / np.sqrt(2 * np.pi), color=RED, lw=2, label='Gaussian: max H for fixed variance')
    a2.plot(xx, 0.5 * np.exp(-np.abs(xx) * np.sqrt(2)) * np.sqrt(2) / 1, color=GREEN, ls='--', label='Laplace, same variance')
    a2.set_xlabel('x'); a2.legend(fontsize=7.5); a2.set_title('fix mean and variance → Gaussian (Maxwell velocities)', fontsize=9)
    f.tight_layout()
    save('MXE-3-continuous')



@fig('PAM-1-doubleslit')
def pam_doubleslit():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.4, 3.8))
    y = np.linspace(-10, 10, 800)
    env = np.sinc(y / 8) ** 2
    phi = 2 * np.pi * y / 2.5
    p1 = env / 2; p2 = env / 2
    a1.plot(y, p1 + p2, color=GREY, ls='--', lw=2, label='|ψ₁|² + |ψ₂|²  (adding probabilities)')
    a1.plot(y, p1 + p2 + 2 * np.sqrt(p1 * p2) * np.cos(phi), color=BLUE, lw=2, label='|ψ₁ + ψ₂|²  (adding amplitudes)')
    a1.set_xlabel('position on the screen (arb.)'); a1.set_ylabel('probability density')
    a1.set_title('double slit: the interference term 2|ψ₁||ψ₂|cos(φ₁ − φ₂)', fontsize=9); a1.legend(fontsize=7.5, loc='upper right')
    a2.set_aspect('equal')
    for ph, col, lab in [(0, GREEN, 'φ = 0: |sum|² = 4'), (2 * np.pi / 3, ORANGE, 'φ = 120°: |sum|² = 1'), (np.pi, RED, 'φ = 180°: |sum|² = 0')]:
        a2.add_patch(FancyArrowPatch((0, 0), (1, 0), arrowstyle='->', color=INK, mutation_scale=12))
        a2.add_patch(FancyArrowPatch((1, 0), (1 + np.cos(ph), np.sin(ph)), arrowstyle='->', color=col, mutation_scale=12))
        a2.plot([0, 1 + np.cos(ph)], [0, np.sin(ph)], color=col, ls=':', lw=1.5)
        a2.text(1 + np.cos(ph) + 0.05, np.sin(ph) + 0.08, lab, fontsize=7.5, color=col)
    a2.set_xlim(-0.3, 2.9); a2.set_ylim(-0.4, 1.3); a2.axis('off')
    a2.set_title('two unit amplitudes added as arrows in the complex plane', fontsize=9)
    f.tight_layout()
    save('PAM-1-doubleslit')


@fig('PAM-2-step')
def pam_step():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.2, 3.8))
    E = np.linspace(1.0001, 5, 300)
    k1 = np.sqrt(E); k2 = np.sqrt(E - 1)
    R = ((k1 - k2) / (k1 + k2)) ** 2; T = k2 / k1 * (2 * k1 / (k1 + k2)) ** 2
    a1.plot(E, R, color=RED, lw=2, label='reflection R')
    a1.plot(E, T, color=BLUE, lw=2, label='transmission T = (k₂/k₁)|t|²')
    a1.plot(E, (2 * k1 / (k1 + k2)) ** 2, color=GREY, ls='--', label='|t|² alone (> 1!)')
    a1.plot(2, 17 - 12 * np.sqrt(2), 'o', color=RED); a1.text(2.1, 0.06, 'E = 2V₀: R = 0.029', fontsize=8)
    a1.set_xlabel('E / V₀'); a1.legend(fontsize=7.5); a1.set_ylim(0, 1.8)
    a1.set_title('step potential: the current, not |amplitude|², is conserved', fontsize=9)
    x = np.linspace(0, 1, 300)
    a2.fill_between(x[x < 1 / 3], 2 * np.sin(np.pi * x[x < 1 / 3]) ** 2, color=ORANGE, alpha=0.4, label='P(0 < x < L/3) = 0.196')
    a2.plot(x, 2 * np.sin(np.pi * x) ** 2, color=BLUE, lw=2, label='ground state |ψ₁|²')
    for t, col in [(0, GREEN), (0.5, RED)]:
        psi = (np.sqrt(2) * np.sin(np.pi * x) + np.sqrt(2) * np.sin(2 * np.pi * x) * np.exp(-1j * 2 * np.pi * t)) / np.sqrt(2)
        a2.plot(x, np.abs(psi) ** 2, color=col, lw=1.3, ls='--', label=f'(ψ₁ + ψ₂)/√2 at t = {t} T')
    a2.set_xlabel('x / L'); a2.set_ylabel('probability density'); a2.legend(fontsize=7)
    a2.set_title('particle in a box: superpositions slosh back and forth', fontsize=9)
    f.tight_layout()
    save('PAM-2-step')



@fig('PRJ-1-angles')
def prj_angles():
    f, ax = plt.subplots(figsize=(7.6, 3.8))
    U = 25.0; g = 9.81
    for deg, col in [(15, GREY), (30, BLUE), (45, RED), (60, GREEN), (75, ORANGE)]:
        th = np.radians(deg); T = 2 * U * np.sin(th) / g
        t = np.linspace(0, T, 200)
        ax.plot(U * np.cos(th) * t, U * np.sin(th) * t - g * t ** 2 / 2, color=col, lw=2, label=f'{deg}°: R = {U ** 2 * np.sin(2 * th) / g:.1f} m')
    ax.plot(27.59, 7.96, 'o', color=BLUE); ax.text(29, 6.4, '30°: peak 7.96 m', fontsize=8, color=BLUE)
    ax.set_xlabel('horizontal distance (m)'); ax.set_ylabel('height (m)')
    ax.set_title('25 m/s, no air: 30° and 60° land at the same point; 45° goes furthest', fontsize=9)
    ax.set_aspect('equal'); ax.legend(fontsize=7.5, loc='upper right')
    f.tight_layout()
    save('PRJ-1-angles')


@fig('PRJ-2-realistic')
def prj_realistic():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.4, 3.8))
    v = 13.7; h = 2.1; g = 9.81
    th = np.radians(np.linspace(20, 60, 300))
    R = v * np.cos(th) / g * (v * np.sin(th) + np.sqrt(v ** 2 * np.sin(th) ** 2 + 2 * g * h))
    a1.plot(np.degrees(th), R, color=BLUE, lw=2)
    i = np.argmax(R); a1.plot(np.degrees(th[i]), R[i], 'o', color=RED)
    a1.text(np.degrees(th[i]) + 1, R[i] - 0.3, f'optimum {np.degrees(th[i]):.1f}°: {R[i]:.2f} m', fontsize=8, color=RED)
    a1.axvline(45, color=GREY, ls=':'); a1.text(45.5, 19.1, '45°', fontsize=8)
    a1.set_xlabel('release angle (°)'); a1.set_ylabel('range (m)')
    a1.set_title('shot put from 2.1 m at 13.7 m/s: best angle is below 45°', fontsize=9)
    m = 0.145; k = 0.5 * 1.2 * 0.35 * 4.26e-3
    for drag, col, lab in [(0, GREY, 'vacuum'), (k, RED, 'with air drag')]:
        x, y = 0.0, 1.0; vx, vy = 40 * np.cos(np.radians(35)), 40 * np.sin(np.radians(35)); xs, ys = [x], [y]
        dt = 0.002
        while y >= 0:
            sp = np.hypot(vx, vy)
            ax_ = -drag / m * sp * vx; ay_ = -g - drag / m * sp * vy
            vx += ax_ * dt; vy += ay_ * dt; x += vx * dt; y += vy * dt
            xs.append(x); ys.append(y)
        a2.plot(xs, ys, color=col, lw=2, label=f'{lab}: {xs[-1]:.0f} m')
    a2.set_xlabel('distance (m)'); a2.set_ylabel('height (m)'); a2.legend(fontsize=8)
    a2.set_title('baseball hit at 40 m/s, 35°: drag shortens the flight a lot', fontsize=9)
    f.tight_layout()
    save('PRJ-2-realistic')



@fig('PLS-1-pulses')
def pls_pulses():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.4, 3.7))
    t = np.linspace(0, 50, 4000)
    T = 12.5; w = 0.4
    train = sum(np.exp(-((t - (k + 0.5) * T) / w) ** 2) for k in range(4))
    a1.plot(t, train * 100, color=RED, lw=1.5, label='pulse train (peak, arb.)')
    a1.axhline(100 * w * np.sqrt(np.pi) / T, color=BLUE, ls='--', label='average power')
    a1.annotate('', (0.5 * T, 105), (1.5 * T, 105), arrowprops=dict(arrowstyle='<->', color=INK))
    a1.text(T, 110, '1/f_rep = 12.5 ns', ha='center', fontsize=8)
    a1.set_xlabel('time (ns, schematic)'); a1.set_ylabel('power (arb.)'); a1.set_ylim(0, 125)
    a1.set_title('same average power, enormous peak power', fontsize=9); a1.legend(fontsize=7.5, loc='center right')
    tt = np.linspace(-60, 60, 2000)
    for dt, col in [(10, RED), (30, BLUE)]:
        a2.plot(tt, np.exp(-4 * np.log(2) * tt ** 2 / dt ** 2), color=col, lw=2, label=f'Δt = {dt} fs → Δν = {441 / dt:.1f} THz')
    a2.set_xlabel('time (fs)'); a2.set_ylabel('intensity'); a2.legend(fontsize=8)
    a2.set_title('Fourier limit: Δν·Δt ≥ 0.441 (Gaussian)', fontsize=9)
    f.tight_layout()
    save('PLS-1-pulses')


@fig('PLS-2-modelock')
def pls_modelock():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.4, 3.7))
    t = np.linspace(-1.5, 1.5, 3000)
    N = 15
    rng = np.random.default_rng(4)
    for phases, col, lab in [(np.zeros(N), RED, 'locked phases'), (rng.uniform(0, 2 * np.pi, N), GREY, 'random phases')]:
        E = sum(np.exp(1j * (2 * np.pi * n * t + phases[n])) for n in range(N))
        a1.plot(t, np.abs(E) ** 2 / N, color=col, lw=1.2, label=lab)
    a1.set_xlabel('time / round-trip time'); a1.set_ylabel('intensity / (N × one mode)')
    a1.set_title(f'{N} modes: in phase they add to sharp pulses', fontsize=9); a1.legend(fontsize=8)
    t2 = np.linspace(0, 1, 500)
    gain = 1 - np.exp(-t2 / 0.25)
    a2.plot(t2 * 200, gain, color=BLUE, lw=2, label='stored inversion (Q low)')
    tq = np.linspace(0, 0.15, 300)
    a2.plot(200 + tq * 200, np.exp(-((tq - 0.04) / 0.012) ** 2) * 1.0, color=RED, lw=2, label='Q-switched pulse')
    a2.axvline(200, color=GREY, ls=':'); a2.text(202, 0.5, 'switch\nopened', fontsize=8)
    a2.set_xlabel('time (µs, schematic)'); a2.set_yticks([])
    a2.set_title('Q-switching: store energy, then dump it in nanoseconds', fontsize=9); a2.legend(fontsize=7.5, loc='lower right')
    f.tight_layout()
    save('PLS-2-modelock')



@fig('QCM-1-phase')
def qcm_phase():
    f, a = plt.subplots(figsize=(7.2, 5.0))
    mu = np.linspace(0, 330, 200)
    Tb = 157 * np.sqrt(np.clip(1 - (mu / 360) ** 2, 0, 1))
    a.plot(mu, Tb, color=INK, lw=2, ls=':', label='crossover (lattice, μ < T)')
    mu2 = np.linspace(330, 420, 100)
    Tb2 = 157 * np.sqrt(np.clip(1 - (330 / 360) ** 2, 0, 1)) * (1 - (mu2 - 330) / 90) ** 0.6
    a.plot(mu2, Tb2, color=INK, lw=2.5, label='conjectured first-order line')
    a.plot([330], [157 * np.sqrt(1 - (330 / 360) ** 2)], marker='*', ms=16, color=RED, label='critical point (conjectured)')
    a.fill_between(np.r_[mu, mu2], 0, np.r_[Tb, Tb2], color=BLUE, alpha=0.10)
    a.text(60, 60, 'hadron gas\n(confined)', fontsize=10, color=BLUE)
    a.text(150, 210, 'quark–gluon plasma', fontsize=11, color=RED)
    a.text(440, 30, 'quark matter\n(colour-superconducting,\nCFL at very high μ)', fontsize=9, color=GREEN)
    a.plot([308], [0], marker='o', ms=8, color=ORANGE, clip_on=False, zorder=5)
    a.annotate('nuclear matter\nμ ≈ 308 MeV', (308, 2), (215, 45), fontsize=8.5, arrowprops=dict(arrowstyle='->', color=ORANGE))
    a.annotate('early universe', (3, 290), (60, 290), fontsize=9, arrowprops=dict(arrowstyle='->', color=GREY), va='center')
    a.annotate('', (3, 330), (3, 10), arrowprops=dict(arrowstyle='->', color=GREY, lw=1.5))
    a.plot([1, 8, 80], [156, 155, 150], ls='', marker='s', color=GREY, zorder=6)
    a.annotate('chemical freeze-out:\nLHC, RHIC, SPS', (80, 150), (120, 185), fontsize=8, color=GREY, arrowprops=dict(arrowstyle='->', color=GREY))
    a.set_xlim(0, 620); a.set_ylim(0, 340)
    a.set_xlabel('quark chemical potential μ (MeV)'); a.set_ylabel('temperature T (MeV)')
    a.set_title('schematic QCD phase diagram (only T_pc ≈ 156.5 MeV at μ = 0 is computed)', fontsize=9)
    a.legend(fontsize=8, loc='upper right')
    f.tight_layout()
    save('QCM-1-phase')


@fig('QCM-2-bag')
def qcm_bag():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.4, 3.8))
    T = np.linspace(60, 300, 600)
    for b, col in [(145, GREY), (218, RED)]:
        B = b ** 4
        pq = 37 * np.pi ** 2 / 90 * T ** 4 - B
        pp = 3 * np.pi ** 2 / 90 * T ** 4
        p = np.maximum(pq, pp)
        Tc = (90 * B / (34 * np.pi ** 2)) ** 0.25
        a1.plot(T, p / T ** 4, color=col, lw=2, label=f'bag model, B^(1/4) = {b} MeV: T_c = {Tc:.0f} MeV')
    a1.axhline(37 * np.pi ** 2 / 90, color=BLUE, ls='--', lw=1)
    a1.text(205, 37 * np.pi ** 2 / 90 + 0.1, 'free QGP (g = 37)', color=BLUE, fontsize=8)
    a1.axhline(3 * np.pi ** 2 / 90, color=GREEN, ls='--', lw=1)
    a1.text(205, 3 * np.pi ** 2 / 90 + 0.1, 'pion gas (g = 3)', color=GREEN, fontsize=8)
    a1.axvspan(155, 158, color=ORANGE, alpha=0.35, label='lattice T_pc = 156.5 ± 1.5 MeV')
    a1.set_xlabel('T (MeV)'); a1.set_ylabel('p / T⁴'); a1.set_ylim(0, 4.6); a1.legend(fontsize=7, loc='center right')
    a1.set_title('pressure: pions vs. quarks and gluons', fontsize=9)
    labels = ['pions', 'QGP u,d', 'QGP u,d,s']
    gl = [3, 16, 16]; gq = [0, 21, 31.5]
    a2.bar(labels, gl, color=[GREEN, BLUE, BLUE], label='bosons (pions / gluons)')
    a2.bar(labels, gq, bottom=gl, color=RED, label='quarks + antiquarks (× 7/8)')
    for i, tot in enumerate([3, 37, 47.5]):
        a2.text(i, tot + 1, f'g = {tot:g}', ha='center', fontsize=9)
    a2.set_ylabel('effective degrees of freedom g'); a2.set_ylim(0, 55); a2.legend(fontsize=8, loc='upper left')
    a2.set_title('deconfinement releases colour degrees of freedom', fontsize=9)
    f.tight_layout()
    save('QCM-2-bag')



@fig('QVA-1-ssb')
def qva_ssb():
    f = plt.figure(figsize=(9.6, 4.0))
    a1 = f.add_subplot(1, 2, 1, projection='3d')
    r = np.linspace(0, 1.3, 40); th = np.linspace(0, 2 * np.pi, 60)
    R, TH = np.meshgrid(r, th)
    V = (R ** 2 - 1) ** 2
    a1.plot_surface(R * np.cos(TH), R * np.sin(TH), V, cmap='Blues', alpha=0.75, linewidth=0)
    tt = np.linspace(0, 2 * np.pi, 100)
    a1.plot(np.cos(tt), np.sin(tt), 0 * tt, color=RED, lw=2.5)
    a1.scatter([1], [0], [0.02], color=INK, s=40)
    a1.set_title('broken vacuum: flat valley = Goldstone direction', fontsize=9)
    a1.set_axis_off(); a1.view_init(42, -60); a1.set_zlim(0, 1.0)
    a2 = f.add_subplot(1, 2, 2)
    names = ['π', 'K', 'η', "η′", 'ρ', 'K*', 'ω', 'φ']
    mass = [138, 496, 548, 958, 775, 892, 783, 1019]
    cols = [RED, RED, RED, ORANGE, BLUE, BLUE, BLUE, BLUE]
    a2.bar(range(8), mass, color=cols)
    for i, m in enumerate(mass):
        a2.text(i, m + 20, str(m), ha='center', fontsize=8)
    a2.set_xticks(range(8)); a2.set_xticklabels(names)
    a2.set_ylabel('mass (MeV)'); a2.set_ylim(0, 1400)
    from matplotlib.patches import Patch
    a2.legend(handles=[Patch(color=RED, label='pseudoscalar octet (pseudo-Goldstone)'), Patch(color=ORANGE, label='singlet η′ (U_A(1) anomaly)'),
                       Patch(color=BLUE, label='vector mesons')], fontsize=7.5, loc='upper left')
    a2.set_title('light mesons: the Goldstone octet is anomalously light', fontsize=9)
    f.tight_layout()
    save('QVA-1-ssb')


@fig('QVA-2-string')
def qva_string():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.4, 3.8))
    r = np.linspace(0.05, 2.0, 500)
    hbarc = 0.197327; sig = 0.44 ** 2 / hbarc; al = 0.3
    V = -4 / 3 * al * hbarc / r + sig * r
    a1.plot(r, V, color=BLUE, lw=1.2, ls='--', alpha=0.6)
    a1.plot(r, np.minimum(V, 1.1), color=BLUE, lw=2, label='Cornell: −(4/3)α_s ħc/r + σr, then broken')
    a1.plot(r, -4 / 3 * al * hbarc / r, color=GREY, ls='--', label='Coulomb part only')
    a1.axhline(1.1, color=RED, ls=':', lw=1.5)
    a1.text(0.08, 1.15, 'string breaks: a q q̄ pair is cheaper', color=RED, fontsize=8)
    a1.set_ylim(-1.2, 2.0); a1.set_xlabel('r (fm)'); a1.set_ylabel('V(r) (GeV, up to a constant)')
    a1.set_title('√σ = 440 MeV → σ ≈ 0.98 GeV/fm', fontsize=9); a1.legend(fontsize=7.5, loc='lower right')
    y, x = np.mgrid[-2:2:200j, -3:3:300j]
    for q, x0 in [(1, -1.5), (-1, 1.5)]:
        pass
    Ex = (x + 1.5) / ((x + 1.5) ** 2 + y ** 2) ** 1.5 - (x - 1.5) / ((x - 1.5) ** 2 + y ** 2) ** 1.5
    Ey = y / ((x + 1.5) ** 2 + y ** 2) ** 1.5 - y / ((x - 1.5) ** 2 + y ** 2) ** 1.5
    a2.streamplot(x, y + 0, Ex, Ey, color=GREY, density=0.9, linewidth=0.7, arrowsize=0.6)
    a2.add_patch(Rectangle((-1.5, -0.18), 3.0, 0.36, color=RED, alpha=0.6, zorder=3))
    a2.plot([-1.5], [0], 'o', color=BLUE, ms=11, zorder=4); a2.plot([1.5], [0], 'o', color=ORANGE, ms=11, zorder=4)
    a2.text(0, 0.35, 'chromo-electric flux tube', ha='center', color=RED, fontsize=8.5, zorder=5, bbox=dict(fc='white', ec='none', alpha=0.85))
    a2.text(0, -1.85, 'grey: dipole field lines of ordinary electrostatics', ha='center', color=INK, fontsize=8, zorder=5, bbox=dict(fc='white', ec='none', alpha=0.85))
    a2.set_xlim(-3, 3); a2.set_ylim(-2, 2); a2.set_aspect('equal'); a2.axis('off')
    a2.set_title('dual superconductor: flux squeezed into a tube', fontsize=9)
    f.tight_layout()
    save('QVA-2-string')



@fig('QCX-1-square')
def qcx_square():
    f, a = plt.subplots(figsize=(6.4, 5.0))
    M = [['X⊗I', 'I⊗X', 'X⊗X'], ['I⊗Y', 'Y⊗I', 'Y⊗Y'], ['X⊗Y', 'Y⊗X', 'Z⊗Z']]
    for i in range(3):
        for j in range(3):
            a.add_patch(Rectangle((j, 2 - i), 0.92, 0.92, fc='#eef3fb', ec=BLUE, lw=1.5))
            a.text(j + 0.46, 2 - i + 0.46, M[i][j], ha='center', va='center', fontsize=15, color=INK)
    for i in range(3):
        a.text(3.15, 2 - i + 0.46, '→ +I', va='center', fontsize=13, color=GREEN)
    for j, (t, col) in enumerate([('+I', GREEN), ('+I', GREEN), ('−I', RED)]):
        a.text(j + 0.46, -0.3, '↓ ' + t, ha='center', fontsize=13, color=col)
    a.text(1.5, 3.25, 'each row and column: three commuting observables (eigenvalues ±1)', ha='center', fontsize=9)
    a.text(1.5, -0.85, 'rows: product of all nine values = +1;  columns: product = −1  →  no ±1 assignment exists', ha='center', fontsize=8.5, color=RED)
    a.set_xlim(-0.3, 4.1); a.set_ylim(-1.05, 3.45); a.set_aspect('equal'); a.axis('off')
    f.tight_layout()
    save('QCX-1-square')


@fig('QCX-2-kcbs')
def qcx_kcbs():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.4, 4.0))
    phi = 4 * np.pi * np.arange(5) / 5
    pts = np.c_[np.cos(phi + np.pi / 2), np.sin(phi + np.pi / 2)]
    for k in range(5):
        p, q = pts[k], pts[(k + 1) % 5]
        a1.plot([p[0], q[0]], [p[1], q[1]], color=GREY, lw=1.2)
    for k in range(5):
        a1.annotate('', pts[k], (0, 0), arrowprops=dict(arrowstyle='->', color=BLUE, lw=2))
        a1.text(1.15 * pts[k][0], 1.15 * pts[k][1], f'v{k + 1}', ha='center', va='center', fontsize=10)
    a1.plot([0], [0], 'o', color=RED, ms=9)
    a1.text(0.08, -0.15, 'ψ (out of the page)', color=RED, fontsize=8)
    a1.set_title('KCBS: 5 vectors on a cone around ψ, top view\nconsecutive vectors (grey links) are orthogonal', fontsize=9)
    a1.set_xlim(-1.4, 1.4); a1.set_ylim(-1.35, 1.4); a1.set_aspect('equal'); a1.axis('off')
    cats = ['KCBS\n(Σ probabilities)', 'CHSH\n(|S|)', 'Mermin–Peres\n(χ)']
    cl = [2, 2, 4]; qm = [np.sqrt(5), 2 * np.sqrt(2), 6]; mx = [2.5, 4, 6]
    x = np.arange(3); w = 0.26
    a2.bar(x - w, np.array(cl) / np.array(mx), w, color=GREY, label='noncontextual bound')
    a2.bar(x, np.array(qm) / np.array(mx), w, color=BLUE, label='quantum maximum')
    a2.bar(x + w, np.ones(3), w, color=ORANGE, alpha=0.5, label='algebraic maximum')
    a2.errorbar([2 + 0.0], [5.46 / 6], yerr=[0.04 / 6], fmt='o', color=RED, capsize=4, label='ions 2009: 5.46 ± 0.04')
    for xi, c_, q_ in zip(x, cl, qm):
        a2.text(xi - w, c_ / mx[list(x).index(xi)] + 0.02, f'{c_:g}', ha='center', fontsize=8)
        a2.text(xi, q_ / mx[list(x).index(xi)] + 0.02, f'{q_:.3g}', ha='center', fontsize=8)
    a2.set_xticks(x); a2.set_xticklabels(cats, fontsize=8.5); a2.set_ylim(0, 1.25)
    a2.set_ylabel('fraction of algebraic maximum'); a2.legend(fontsize=7.5, loc='upper left', ncol=2)
    a2.set_title('classical vs. quantum in three contextuality tests', fontsize=9)
    f.tight_layout()
    save('QCX-2-kcbs')



@fig('QFL-1-oscillator')
def qfl_osc():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.4, 3.8))
    t = np.linspace(0.01, 3, 400)  # kT / (ħω)
    a1.plot(t, 0.5 / np.tanh(1 / (2 * t)), color=BLUE, lw=2, label='quantum: ½ coth(ħω/2kT)')
    a1.plot(t, t, color=RED, ls='--', label='classical: kT/ħω')
    a1.axhline(0.5, color=GREY, ls=':', label='zero-point floor ½')
    a1.set_xlabel('kT / ħω'); a1.set_ylabel('⟨x²⟩ / (ħ/mω)')
    a1.set_title('position fluctuations of an oscillator', fontsize=9); a1.legend(fontsize=8)
    a1.set_ylim(0, 3.2)
    x = np.linspace(-0.6, 0.6, 400)
    s = 0.0897
    a2.fill_between(x, np.exp(-x ** 2 / (2 * s ** 2)), color=BLUE, alpha=0.3)
    a2.plot(x, np.exp(-x ** 2 / (2 * s ** 2)), color=BLUE, lw=2, label='ground-state |ψ|² of the H₂ stretch')
    a2.axvspan(-s, s, color=ORANGE, alpha=0.25, label='±x_rms = ±0.09 Å')
    a2.set_xlabel('change in bond length (Å); equilibrium 0.74 Å'); a2.set_yticks([])
    a2.set_title('H₂ at 0 K: the bond still "jitters" by ~12%', fontsize=9); a2.legend(fontsize=7.5, loc='upper left')
    f.tight_layout()
    save('QFL-1-oscillator')


@fig('QFL-2-casimir')
def qfl_casimir():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.4, 3.8))
    for n in range(1, 9):
        xx = np.linspace(0, 1, 200)
        a1.plot(xx, 0.4 * np.sin(n * np.pi * xx) + n, color=BLUE, lw=1)
    a1.axvline(0, color=INK, lw=4); a1.axvline(1, color=INK, lw=4)
    a1.text(0.5, 9.3, 'inside: only λ = 2d/n fit', ha='center', fontsize=9)
    a1.text(1.15, 4.5, 'outside:\nall λ', fontsize=9, color=RED)
    a1.set_xlim(-0.3, 1.5); a1.set_ylim(0, 10); a1.axis('off')
    a1.set_title('plates remove long-wavelength vacuum modes', fontsize=9)
    d = np.logspace(-8.3, -5.3, 200)
    kc = np.pi * 6.62607015e-34 * 299792458 / 480
    a2.loglog(d * 1e6, kc / d ** 4, color=BLUE, lw=2, label='P = π²ħc / (240 d⁴)')
    a2.axhline(101325, color=GREY, ls=':'); a2.text(0.15, 1.6e5, '1 atm', fontsize=8, color=GREY)
    a2.axvspan(0.5, 3.0, color=ORANGE, alpha=0.25, label='Bressi et al. 2002 range')
    a2.plot([1], [kc / 1e-24], 'o', color=RED); a2.text(1.15, kc / 1e-24 * 1.6, '1.3 mPa at 1 µm', fontsize=8, color=RED)
    a2.set_xlabel('plate separation d (µm)'); a2.set_ylabel('attractive pressure (Pa)')
    a2.set_title('Casimir pressure between ideal plates', fontsize=9); a2.legend(fontsize=8, loc='upper right')
    f.tight_layout()
    save('QFL-2-casimir')



@fig('QHD-1-madelung')
def qhd_madelung():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.4, 3.8))
    x = np.linspace(-6, 6, 600)
    for tau, col in [(0, BLUE), (1.0, GREEN), (2.5, ORANGE)]:
        sig = np.sqrt(1 + tau ** 2)
        rho = np.exp(-x ** 2 / (2 * sig ** 2)) / sig
        a1.plot(x, rho, color=col, lw=2, label=f't = {tau:g} (σ = {sig:.2f} σ₀)')
        if tau > 0:
            xs = np.array([-3, -1.5, 1.5, 3]) * sig / 1.6
            v = xs * tau / (1 + tau ** 2)
            for xx, vv in zip(xs, v):
                a1.annotate('', (xx + 0.6 * vv, 0.06 + 0.1 * tau), (xx, 0.06 + 0.1 * tau), arrowprops=dict(arrowstyle='->', color=col))
    a1.set_xlabel('x / σ₀'); a1.set_ylabel('density ρ'); a1.legend(fontsize=7.5)
    a1.set_title('free packet: quantum pressure drives v = x·σ̇/σ', fontsize=9)
    x = np.linspace(-3, 3, 400)
    V = 0.5 * x ** 2; Q = -0.5 * x ** 2 + 0.5
    a2.plot(x, V, color=RED, lw=2, label='V = ½mω²x²')
    a2.plot(x, Q, color=BLUE, lw=2, label='Q (Bohm quantum potential)')
    a2.plot(x, V + Q, color=INK, lw=2.5, ls='--', label='V + Q = ħω/2 (flat: no force)')
    a2.fill_between(x, -2.2, -2.2 + 1.2 * np.exp(-x ** 2), color=GREY, alpha=0.3, label='ρ (ground state)')
    a2.set_xlabel('x / √(ħ/mω)'); a2.set_ylabel('energy / ħω'); a2.set_ylim(-2.3, 3); a2.legend(fontsize=7.5, loc='upper center')
    a2.set_title('oscillator ground state as a static quantum fluid', fontsize=9)
    f.tight_layout()
    save('QHD-1-madelung')


@fig('QHD-2-superfluid')
def qhd_superfluid():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.4, 3.8))
    k = np.linspace(0, 3.0, 600)  # 1/Å
    c = 238.0; hbar = 1.0545718e-34; kB = 1.380649e-23
    eph = hbar * c * k * 1e10 / kB
    D, k0, mu = 8.62, 1.92, 0.16
    erot = D + (hbar * (k - k0) * 1e10) ** 2 / (2 * mu * 6.6465e-27) / kB
    from scipy.interpolate import PchipInterpolator
    kk = [0, 0.3, 0.6, 0.9, 1.1, 1.4, 1.7, 1.92, 2.2, 2.5, 2.8, 3.0]
    ee = [0, 5.4, 10.3, 13.2, 13.8, 12.6, 9.9, 8.62, 10.6, 14.5, 17.0, 17.4]
    a1.plot(k, PchipInterpolator(kk, ee)(k), color=BLUE, lw=2, label='He II excitation spectrum (schematic)')
    a1.plot(k, D / k0 * k, color=RED, ls='--', label='Landau line: slope Δ/p₀ → v ≈ 59 m/s')
    a1.plot(k, eph, color=GREY, ls=':', label='phonons: ε = ħck, c = 238 m/s')
    a1.plot([k0], [D], 'o', color=RED); a1.text(k0 + 0.05, D - 1.5, 'roton\n(Δ = 8.6 K)', fontsize=8)
    a1.set_ylim(0, 18); a1.set_xlabel('wavenumber k (Å⁻¹)'); a1.set_ylabel('ε / k_B (K)')
    a1.set_title('Landau critical velocity = min ε(p)/p', fontsize=9); a1.legend(fontsize=7, loc='upper left')
    pts = []
    for i in range(-6, 7):
        for j in range(-6, 7):
            x0 = i + 0.5 * (j % 2); y0 = j * np.sqrt(3) / 2
            if x0 ** 2 + y0 ** 2 < 25:
                pts.append((x0, y0))
    pts = np.array(pts)
    a2.add_patch(Circle((0, 0), 5.3, fc='#eef3fb', ec=INK, lw=1.5))
    a2.plot(pts[:, 0], pts[:, 1], 'o', color=BLUE, ms=5)
    a2.text(0, -6.1, 'rotating bucket: n_v = 2Ω/κ ≈ 20 per mm² at Ω = 1 rad/s', ha='center', fontsize=8.5)
    a2.set_xlim(-6.5, 6.5); a2.set_ylim(-6.6, 5.8); a2.set_aspect('equal'); a2.axis('off')
    a2.set_title('quantized vortices form a triangular lattice', fontsize=9)
    f.tight_layout()
    save('QHD-2-superfluid')



@fig('QIN-1-spin')
def qin_spin():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.4, 3.8))
    th = np.linspace(0, 180, 300)
    a1.plot(th, np.cos(np.radians(th) / 2) ** 2, color=BLUE, lw=2, label='P(+1) = cos²(θ/2)')
    a1.plot(th, np.sin(np.radians(th) / 2) ** 2, color=RED, lw=2, label='P(−1) = sin²(θ/2)')
    for t0 in (60, 90):
        a1.plot([t0], [np.cos(np.radians(t0) / 2) ** 2], 'o', color=INK)
    a1.text(62, 0.78, '60°: 3/4', fontsize=8); a1.text(92, 0.53, '90°: 1/2', fontsize=8)
    a1.set_xlabel('angle θ between preparation and measurement axes (deg)'); a1.set_ylabel('probability')
    a1.set_title('spin ½ prepared "up" along one axis', fontsize=9); a1.legend(fontsize=8)
    rng = np.random.default_rng(7)
    n = 1000
    r1 = np.ones(n); r3 = rng.choice([1, -1], size=n)
    a2.bar([-0.2, 0.8], [np.sum(r1 == 1), np.sum(r1 == -1)], 0.35, color=BLUE, label='σ₁ on ψ = (1,1)/√2')
    a2.bar([0.2, 1.2], [np.sum(r3 == 1), np.sum(r3 == -1)], 0.35, color=ORANGE, label='σ₃ on the same ψ')
    a2.set_xticks([0, 1]); a2.set_xticklabels(['+1', '−1'])
    a2.set_ylabel(f'counts out of {n}'); a2.legend(fontsize=8)
    a2.set_title('same state: one sharp, one indeterminate observable', fontsize=9)
    f.tight_layout()
    save('QIN-1-spin')


@fig('QIN-2-singlet')
def qin_singlet():
    f, a = plt.subplots(figsize=(7.0, 4.0))
    th = np.linspace(0, 180, 400)
    a.plot(th, -np.cos(np.radians(th)), color=BLUE, lw=2, label='quantum: E(θ) = −cos θ')
    a.plot(th, -1 + 2 * th / 180, color=RED, ls='--', lw=2, label='simplest local model (linear)')
    for t0 in (45, 135):
        a.axvline(t0, color=GREY, ls=':')
        a.plot([t0, t0], [-np.cos(np.radians(t0)), -1 + 2 * t0 / 180], color=ORANGE, lw=3)
    a.text(46, 0.55, '45°', fontsize=8, color=GREY); a.text(136, -0.6, '135°', fontsize=8, color=GREY)
    a.set_xlabel('angle between Alice and Bob analysers θ (deg)'); a.set_ylabel('correlation E(θ)')
    a.set_title('singlet pair: at the CHSH angles quantum correlations exceed any local model\n(spin angles 45°, 135°: |S| = 2√2 ≈ 2.83 vs 2; photons, Aspect 1982: 2.697 ± 0.015)', fontsize=9)
    a.legend(fontsize=8, loc='lower right')
    f.tight_layout()
    save('QIN-2-singlet')



@fig('QIS-1-teleport')
def qis_teleport():
    f, a = plt.subplots(figsize=(8.6, 3.6))
    ys = [2, 1, 0]
    names = ['|ψ⟩ (Alice)', 'Alice half of |Φ⁺⟩', 'Bob half of |Φ⁺⟩']
    for y, n in zip(ys, names):
        a.plot([0.9, 7.6 if y == 0 else 4.6], [y, y], color=INK, lw=1.3)
        a.text(0.85, y, n, ha='right', va='center', fontsize=9)
    a.plot([1.6, 1.6], [-0.15, 1.15], color=GREY, ls=':')
    a.text(1.6, -0.45, 'shared earlier', ha='center', fontsize=8, color=GREY)
    a.plot([2.4, 2.4], [1, 2], color=INK, lw=1.3); a.plot([2.4], [2], 'o', color=INK, ms=6)
    a.add_patch(Circle((2.4, 1), 0.13, fc='white', ec=INK, lw=1.3)); a.plot([2.4, 2.4], [0.87, 1.13], color=INK); a.plot([2.27, 2.53], [1, 1], color=INK)
    a.add_patch(Rectangle((3.05, 1.75), 0.5, 0.5, fc='#eef3fb', ec=BLUE)); a.text(3.3, 2, 'H', ha='center', va='center', fontsize=11)
    for y, lab in [(2, 'm₁'), (1, 'm₂')]:
        a.add_patch(Rectangle((4.1, y - 0.25), 0.5, 0.5, fc='#fdecea', ec=RED)); a.text(4.35, y, 'M', ha='center', va='center', fontsize=10, color=RED)
        a.plot([4.6, 6.2 if y == 1 else 7.0], [y + 0.04, y + 0.04], color=RED, lw=1); a.plot([4.6, 6.2 if y == 1 else 7.0], [y - 0.04, y - 0.04], color=RED, lw=1)
        a.text(4.75, y + 0.2, lab, fontsize=9, color=RED)
    a.plot([6.2, 6.2], [0.25, 0.96], color=RED, lw=1.2); a.plot([7.0, 7.0], [0.25, 1.96], color=RED, lw=1.2)
    a.add_patch(Rectangle((5.95, -0.25), 0.5, 0.5, fc='#e9f6ee', ec=GREEN)); a.text(6.2, 0, 'X', ha='center', va='center', fontsize=11)
    a.add_patch(Rectangle((6.75, -0.25), 0.5, 0.5, fc='#e9f6ee', ec=GREEN)); a.text(7.0, 0, 'Z', ha='center', va='center', fontsize=11)
    a.text(7.7, 0, '|ψ⟩', va='center', fontsize=11, color=GREEN)
    a.text(4.4, 2.7, 'Bell measurement = CNOT + H + measure;  2 classical bits travel to Bob', ha='center', fontsize=8.5)
    a.set_xlim(-1.6, 8.4); a.set_ylim(-0.7, 3.0); a.axis('off')
    f.tight_layout()
    save('QIS-1-teleport')


@fig('QIS-2-grover-qec')
def qis_grover_qec():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.4, 3.8))
    N = 64; th = np.arcsin(1 / np.sqrt(N)); k = np.arange(0, 20)
    a1.plot(k, np.sin((2 * k + 1) * th) ** 2, 'o-', color=BLUE, label='quantum: sin²((2k+1)θ)')
    a1.plot(k, np.minimum((k + 1) / N, 1), 's--', color=GREY, ms=4, label='classical guessing: (k+1)/N')
    a1.axvline(6, color=RED, ls=':'); a1.text(6.3, 0.5, 'k ≈ (π/4)√N ≈ 6', color=RED, fontsize=8)
    a1.set_xlabel('iterations k'); a1.set_ylabel('success probability'); a1.legend(fontsize=8, loc='center right')
    a1.set_title('Grover search, N = 64', fontsize=9)
    p = np.logspace(-4, np.log10(0.5), 200)
    a2.loglog(p, p, color=GREY, ls='--', label='unprotected qubit: p')
    a2.loglog(p, 3 * p ** 2 - 2 * p ** 3, color=BLUE, lw=2, label='3-qubit code: 3p² − 2p³')
    a2.plot([0.01], [2.98e-4], 'o', color=RED); a2.text(0.012, 1.6e-4, 'p = 1%: 3·10⁻⁴', fontsize=8, color=RED)
    a2.set_xlabel('physical error probability p'); a2.set_ylabel('logical error probability')
    a2.set_title('repetition code helps whenever p < 1/2', fontsize=9); a2.legend(fontsize=8)
    f.tight_layout()
    save('QIS-2-grover-qec')



@fig('QLG-1-lattices')
def qlg_lattices():
    f, (a1, a2, a3) = plt.subplots(1, 3, figsize=(10.0, 3.7), gridspec_kw={'width_ratios': [1, 1.25, 1.1]})
    def node(a, x, y, t, col=INK):
        a.add_patch(Circle((x, y), 0.17, fc='white', ec=col, lw=1.5, zorder=3))
        a.text(x, y, t, ha='center', va='center', fontsize=9, zorder=4, color=col)
    def edge(a, p, q):
        a.plot([p[0], q[0]], [p[1], q[1]], color=GREY, lw=1, zorder=1)
    P = {'0': (0, 0), 'p': (-0.8, 1), 'np': (0.8, 1), '1': (0, 2)}
    for u, v in [('0', 'p'), ('0', 'np'), ('p', '1'), ('np', '1')]:
        edge(a1, P[u], P[v])
    for k, t in [('0', '⊥'), ('p', 'p'), ('np', '¬p'), ('1', '⊤')]:
        node(a1, *P[k], t)
    a1.set_title('classical: Boolean algebra\n(distributive)', fontsize=9)
    Q = {'0': (0, 0), '1': (0, 2), 'b': (-1.5, 1), 'c': (-0.5, 1), 'a': (0.5, 1), 'na': (1.5, 1)}
    for k in ['b', 'c', 'a', 'na']:
        edge(a2, Q['0'], Q[k]); edge(a2, Q[k], Q['1'])
    for k, t, col in [('0', '0', INK), ('1', 'ℝ²', INK), ('b', 'b', BLUE), ('c', 'c', BLUE), ('a', 'a', RED), ('na', 'a⊥', RED)]:
        node(a2, *Q[k], t, col)
    a2.set_title('qubit: lattice of subspaces (MO₂)\n(not distributive)', fontsize=9)
    for a in (a1, a2):
        a.set_xlim(-2, 2); a.set_ylim(-0.4, 2.4); a.set_aspect('equal'); a.axis('off')
    for v, col, lab in [((1, 0), BLUE, 'b = |0⟩'), ((0, 1), BLUE, 'c = |1⟩'), ((1, 1), RED, 'a = |+⟩'), ((1, -1), RED, 'a⊥ = |−⟩')]:
        v = np.array(v) / np.linalg.norm(v)
        a3.plot([-1.3 * v[0], 1.3 * v[0]], [-1.3 * v[1], 1.3 * v[1]], color=col, lw=2)
        a3.text(1.42 * v[0], 1.42 * v[1], lab, ha='center', va='center', fontsize=8.5, color=col)
    a3.text(0, -1.85, 'a ∧ (b ∨ c) = a,  but  (a ∧ b) ∨ (a ∧ c) = 0', ha='center', fontsize=8.5)
    a3.set_xlim(-1.8, 1.8); a3.set_ylim(-2.0, 1.7); a3.set_aspect('equal'); a3.axis('off')
    a3.set_title('the four lines in ℝ²', fontsize=9)
    f.tight_layout()
    save('QLG-1-lattices')


@fig('QLG-2-paley')
def qlg_paley():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.4, 3.6))
    p = np.linspace(-3, 3, 600)
    a1.fill_between(p, np.where(np.abs(p) <= 1, 0.5, 0), color=BLUE, alpha=0.35)
    a1.plot(p, np.where(np.abs(p) <= 1, 0.5, 0), color=BLUE, lw=2)
    a1.set_xlabel('momentum p'); a1.set_ylabel('|φ(p)|²'); a1.set_title('proposition a: |p| ≤ 1 holds with certainty', fontsize=9)
    x = np.linspace(-25, 25, 2000)
    psi = np.sinc(x / np.pi)
    a2.plot(x, psi ** 2, color=RED, lw=1.5)
    a2.axvspan(0, 25, color=GREY, alpha=0.15)
    a2.text(12, 0.7, 'x ≥ 0: |ψ|² > 0 except\nat isolated points', ha='center', fontsize=8.5)
    a2.set_xlabel('position x'); a2.set_ylabel('|ψ(x)|²')
    a2.set_title('its position wave function sin x / x cannot vanish on a half-line', fontsize=9)
    f.tight_layout()
    save('QLG-2-paley')



@fig('QNL-1-polytope')
def qnl_polytope():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 4.0))
    sq = np.array([[2, 0], [0, 2], [-2, 0], [0, -2], [2, 0]])
    dm = np.array([[4, 0], [0, 4], [-4, 0], [0, -4], [4, 0]])
    a1.fill(dm[:, 0], dm[:, 1], color=ORANGE, alpha=0.18, label='no-signalling (PR boxes at the tips)')
    t = np.linspace(0, 2 * np.pi, 400)
    a1.fill(2 * np.sqrt(2) * np.cos(t), 2 * np.sqrt(2) * np.sin(t), color=BLUE, alpha=0.25, label='quantum (radius 2√2)')
    a1.fill(sq[:, 0], sq[:, 1], color=GREY, alpha=0.6, label='local (|S| ≤ 2)')
    a1.plot([2 * np.sqrt(2)], [0], 'o', color=BLUE); a1.text(2.95, 0.15, 'Tsirelson', fontsize=8)
    a1.plot([4], [0], 's', color=ORANGE); a1.text(3.4, -0.45, 'PR', fontsize=8)
    a1.errorbar([2.42], [0.0], xerr=[0.20], fmt='D', color=RED, capsize=3, ms=4, label='Hensen 2015: 2.42 ± 0.20')
    a1.set_xlabel('S (one CHSH expression)'); a1.set_ylabel("S′ (a relabelled CHSH)")
    a1.set_aspect('equal'); a1.set_xlim(-4.4, 4.4); a1.set_ylim(-4.4, 4.4)
    a1.set_title('a 2D slice of correlation space (schematic)', fontsize=9); a1.legend(fontsize=7, loc='lower left')
    V = np.linspace(0, 1, 200)
    a2.plot(V, 2 * np.sqrt(2) * V, color=BLUE, lw=2, label='CHSH value of a Werner state: 2√2·V')
    a2.axhline(2, color=GREY, ls='--'); a2.text(0.02, 2.06, 'local bound', fontsize=8, color=GREY)
    a2.axvspan(1 / 3, 1 / np.sqrt(2), color=ORANGE, alpha=0.25, label='entangled but no CHSH violation')
    a2.axvline(1 / 3, color=ORANGE, ls=':'); a2.text(0.335, 0.2, 'V = 1/3', fontsize=8)
    a2.axvline(1 / np.sqrt(2), color=RED, ls=':'); a2.text(0.71, 0.2, 'V = 1/√2', fontsize=8)
    a2.set_xlabel('visibility V of V|Φ⁺⟩⟨Φ⁺| + (1−V) I/4'); a2.set_ylabel('S'); a2.set_ylim(0, 3)
    a2.set_title('entanglement ≠ nonlocality', fontsize=9); a2.legend(fontsize=7.5, loc='upper left')
    f.tight_layout()
    save('QNL-1-polytope')



@fig('QPT-1-twoslit')
def qpt_twoslit():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 4.2), gridspec_kw={'width_ratios': [1.5, 1]})
    d, s0 = 2.5, 0.7   # slit half-separation, width (units: hbar = m = 1)
    def psi(x, t):
        st = s0 * (1 + 1j * t / (2 * s0 ** 2))
        return sum(np.exp(-(x - c) ** 2 / (4 * s0 * st)) / np.sqrt(st) for c in (-d, d))
    def vel(x, t):
        h = 1e-5
        dps = (psi(x + h, t) - psi(x - h, t)) / (2 * h)
        return np.imag(dps / psi(x, t))
    T = np.linspace(0, 10, 1000); dt = T[1] - T[0]
    X0 = np.concatenate([np.linspace(-d - 2.2 * s0, -d + 2.2 * s0, 14), np.linspace(d - 2.2 * s0, d + 2.2 * s0, 14)])
    for x0 in X0:
        x = x0; xs = [x]
        for t in T[:-1]:
            k1 = vel(x, t); k2 = vel(x + 0.5 * dt * k1, t + 0.5 * dt); k3 = vel(x + 0.5 * dt * k2, t + 0.5 * dt); k4 = vel(x + dt * k3, t + dt)
            x = x + dt * (k1 + 2 * k2 + 2 * k3 + k4) / 6; xs.append(x)
        a1.plot(T, xs, color=BLUE, lw=0.7)
    a1.set_xlabel('time (ħ = m = 1)'); a1.set_ylabel('transverse position x')
    a1.set_title('Bohm trajectories behind two slits: they never cross', fontsize=9)
    yl = a1.get_ylim()
    xx = np.linspace(yl[0], yl[1], 1500)
    rho = np.abs(psi(xx, 10.0)) ** 2
    a2.plot(rho / rho.max(), xx, color=RED, lw=1.5)
    a2.set_xlabel('|ψ|² at the screen'); a2.set_ylim(a1.get_ylim()); a2.set_yticks([])
    a2.set_title('interference pattern = density of arrivals', fontsize=9)
    f.tight_layout()
    save('QPT-1-twoslit')


@fig('QPT-2-hydrogen')
def qpt_hydrogen():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.4, 3.8))
    r = np.linspace(0.05, 5, 400)
    V = -2 / r; Q = -1 + 2 / r
    a1.plot(r, V, color=RED, lw=2, label='Coulomb V = −e²/4πε₀r')
    a1.plot(r, Q, color=BLUE, lw=2, label='quantum potential Q')
    a1.plot(r, V + Q, color=INK, lw=2.5, ls='--', label='V + Q = −13.6 eV')
    a1.set_ylim(-6, 6); a1.set_xlabel('r / a₀'); a1.set_ylabel('energy / 13.6 eV')
    a1.set_title('hydrogen 1s: Q cancels the Coulomb force', fontsize=9); a1.legend(fontsize=7.5, loc='upper right')
    x = np.linspace(0.001, 0.999, 300)
    a2.plot(x, 0.75 * np.sin(np.pi * x) ** 2, color=GREY, lw=2, label='ρ = sin²(πx/L) (scaled)')
    a2.axhline(1.0, color=BLUE, lw=2, ls='--', label='Q = ħ²π²/2mL² = E')
    a2.set_xlabel('x / L'); a2.set_ylim(0, 1.3); a2.set_yticks([])
    a2.set_title('box ground state: Q constant, particle at rest', fontsize=9); a2.legend(fontsize=8, loc='lower center')
    f.tight_layout()
    save('QPT-2-hydrogen')



@fig('QSH-1-edges')
def qsh_edges():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 3.4))
    for a, title, helical in [(a1, 'quantum Hall (B field): one chiral channel per edge', False),
                              (a2, 'quantum spin Hall (B = 0): two counter-propagating spins per edge', True)]:
        a.add_patch(Rectangle((0, 0), 6, 2.4, fc='#eef3fb', ec=INK, lw=1.2))
        a.text(3, 1.2, 'insulating bulk', ha='center', va='center', fontsize=9, color=GREY)
        a.annotate('', (5.6, 2.2), (0.4, 2.2), arrowprops=dict(arrowstyle='->', color=RED, lw=2))
        a.annotate('', (0.4, 0.2), (5.6, 0.2), arrowprops=dict(arrowstyle='->', color=RED, lw=2))
        if helical:
            a.annotate('', (0.4, 1.95), (5.6, 1.95), arrowprops=dict(arrowstyle='->', color=BLUE, lw=2))
            a.annotate('', (5.6, 0.45), (0.4, 0.45), arrowprops=dict(arrowstyle='->', color=BLUE, lw=2))
            a.text(6.15, 2.2, 'spin ↑', color=RED, fontsize=8, va='center'); a.text(6.15, 1.92, 'spin ↓', color=BLUE, fontsize=8, va='center')
            a.text(3, -0.45, 'G = 2e²/h (two-terminal), charge Hall = 0', ha='center', fontsize=8.5)
        else:
            a.text(3, -0.45, 'σ_xy = e²/h', ha='center', fontsize=8.5)
        a.set_xlim(-0.3, 7.2); a.set_ylim(-0.8, 2.7); a.axis('off'); a.set_title(title, fontsize=9)
    f.tight_layout()
    save('QSH-1-edges')


@fig('QSH-2-bhz')
def qsh_bhz():
    f, (a1, a2, a3) = plt.subplots(1, 3, figsize=(10.0, 3.6))
    k = np.linspace(-0.06, 0.06, 400)  # 1/Å
    A, B = 3.65, -68.6
    for a, M, title in [(a1, 0.010, 'thin well (M > 0 here): normal'), (a2, -0.010, 'thick well (M < 0): inverted')]:
        Mk = M - B * k ** 2
        E = np.sqrt((A * k) ** 2 + Mk ** 2)
        a.fill_between(k, E, 0.08, color=BLUE, alpha=0.25); a.fill_between(k, -0.08, -E, color=RED, alpha=0.25)
        a.plot(k, E, color=BLUE); a.plot(k, -E, color=RED)
        if M < 0:
            a.plot(k, A * k, color=INK, lw=2, label='edge, spin ↑'); a.plot(k, -A * k, color=INK, lw=2, ls='--', label='edge, spin ↓')
            a.legend(fontsize=7, loc='lower right')
        a.set_ylim(-0.06, 0.06); a.set_xlabel('k (Å⁻¹)'); a.set_ylabel('E (eV)')
        a.set_title(title, fontsize=9)
    d = [5.5, 7.3, 7.3]; G = [0.0, 2.0, 0.3]
    a3.bar(['5.5 nm\n(normal)', '7.3 nm\nL = 1 µm', '7.3 nm\nL = 20 µm'], G, color=[GREY, GREEN, ORANGE])
    a3.axhline(2, color=INK, ls='--', lw=1); a3.text(2.45, 2.05, '2e²/h', fontsize=8, ha='right')
    a3.set_ylabel('G (units of e²/h), schematic'); a3.set_ylim(0, 2.5)
    a3.set_title('König et al. 2007 (schematic)', fontsize=9)
    f.tight_layout()
    save('QSH-2-bhz')



@fig('QRK-1-multiplets')
def qrk_multiplets():
    f, (a1, a2, a3) = plt.subplots(1, 3, figsize=(10.4, 3.9))
    def pts(a, items, title):
        for (x, y, lab, col) in items:
            a.plot([x], [y], 'o', ms=20, color=col, alpha=0.25)
            a.text(x, y, lab, ha='center', va='center', fontsize=9)
        a.set_xlabel('isospin I₃'); a.set_ylabel('strangeness S'); a.set_title(title, fontsize=9)
        a.set_xlim(-2, 2); a.grid(alpha=0.3)
    mes = [(-0.5, 1, 'K⁰', BLUE), (0.5, 1, 'K⁺', BLUE), (-1, 0, 'π⁻', BLUE), (1, 0, 'π⁺', BLUE), (0, 0.12, 'π⁰', BLUE), (0, -0.12, 'η', BLUE),
           (-0.5, -1, 'K⁻', BLUE), (0.5, -1, 'K̄⁰', BLUE), (0.55, 0.05, "η′", RED)]
    pts(a1, mes, 'pseudoscalar mesons: 3 ⊗ 3̄ = 8 ⊕ 1'); a1.set_ylim(-1.6, 1.6)
    bar = [(-0.5, 0, 'n', GREEN), (0.5, 0, 'p', GREEN), (-1, -1, 'Σ⁻', GREEN), (1, -1, 'Σ⁺', GREEN), (0, -0.88, 'Σ⁰', GREEN), (0, -1.12, 'Λ', GREEN),
           (-0.5, -2, 'Ξ⁻', GREEN), (0.5, -2, 'Ξ⁰', GREEN)]
    pts(a2, bar, 'baryon octet, J = 1/2'); a2.set_ylim(-2.6, 0.6)
    dec = [(-1.5, 0, 'Δ⁻', ORANGE), (-0.5, 0, 'Δ⁰', ORANGE), (0.5, 0, 'Δ⁺', ORANGE), (1.5, 0, 'Δ⁺⁺', ORANGE),
           (-1, -1, 'Σ*⁻', ORANGE), (0, -1, 'Σ*⁰', ORANGE), (1, -1, 'Σ*⁺', ORANGE), (-0.5, -2, 'Ξ*⁻', ORANGE), (0.5, -2, 'Ξ*⁰', ORANGE), (0, -3, 'Ω⁻', RED)]
    pts(a3, dec, 'baryon decuplet, J = 3/2 (Ω⁻ predicted 1962)'); a3.set_ylim(-3.6, 0.6)
    f.tight_layout()
    save('QRK-1-multiplets')


@fig('QRK-2-decuplet')
def qrk_decuplet():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.4, 3.8))
    S = [0, -1, -2, -3]; m = [1232, 1384.6, 1533.4, 1672.45]
    a1.plot(S, m, 'o', color=ORANGE, ms=9, label='measured')
    fit = np.polyfit(S[:3], m[:3], 1)
    ss = np.linspace(0.2, -3.2, 10)
    a1.plot(ss, np.polyval(fit, ss), '--', color=GREY, label='equal spacing from Δ, Σ*, Ξ*')
    a1.plot([-3], [np.polyval(fit, -3)], 's', color=GREY)
    a1.text(-1.7, 1700, f'equal spacing predicts ≈ {np.polyval(fit, -3):.0f}', fontsize=8, color=GREY); a1.text(-1.7, 1655, 'measured Ω⁻: 1672.5', fontsize=8, color=ORANGE)
    for s_, m_, lab in zip(S, m, ['Δ', 'Σ*', 'Ξ*', 'Ω⁻']):
        a1.text(s_ + 0.12, m_ + 15, lab, fontsize=9)
    a1.set_xlabel('strangeness S'); a1.set_ylabel('mass (MeV)'); a1.invert_xaxis(); a1.legend(fontsize=8, loc='upper left')
    a1.set_title('decuplet: ~150 MeV per strange quark', fontsize=9)
    labs = ['(m_N + m_Ξ)/2', '(3m_Λ + m_Σ)/4']
    vals = [1128.6, 1135.05]
    a2.bar(labs, vals, color=[BLUE, GREEN]); a2.set_ylim(1100, 1145)
    for i, v in enumerate(vals):
        a2.text(i, v + 1, f'{v:.1f}', ha='center', fontsize=9)
    a2.set_ylabel('MeV'); a2.set_title('Gell-Mann–Okubo for the octet: agree to 0.6 %', fontsize=9)
    f.tight_layout()
    save('QRK-2-decuplet')



@fig('RAD-1-definition')
def rad_definition():
    f = plt.figure(figsize=(9.6, 4.0))
    a1 = f.add_subplot(1, 2, 1)
    a1.plot([-1.6, 1.6], [0, 0], color=INK, lw=3)
    a1.text(0, -0.18, 'surface element dA', ha='center', fontsize=9)
    a1.annotate('', (0, 1.5), (0, 0), arrowprops=dict(arrowstyle='->', color=GREY))
    a1.text(0.05, 1.55, 'normal', fontsize=8, color=GREY)
    th = np.radians(40)
    d = np.array([np.sin(th), np.cos(th)])
    a1.annotate('', 2.2 * d, (0, 0), arrowprops=dict(arrowstyle='->', color=RED, lw=2))
    for sgn in (-1, 1):
        dd = np.array([np.sin(th + sgn * 0.12), np.cos(th + sgn * 0.12)])
        a1.plot([0, 2.3 * dd[0]], [0, 2.3 * dd[1]], color=RED, lw=0.8, ls='--')
    a1.text(1.6, 1.95, 'cone dΩ', color=RED, fontsize=9)
    a1.add_patch(Arc((0, 0), 1.0, 1.0, theta1=50, theta2=90, color=INK))
    a1.text(0.12, 0.62, 'θ', fontsize=11)
    c0 = 0.35 * d
    a1.plot([c0[0] - 0.5 * np.cos(th), c0[0] + 0.5 * np.cos(th)], [c0[1] + 0.5 * np.sin(th), c0[1] - 0.5 * np.sin(th)], color=BLUE, lw=3)
    a1.text(-1.5, 1.1, 'projected area\ndA cos θ', color=BLUE, fontsize=9)
    a1.text(-1.6, 2.35, 'L = d²Φ / (dΩ · dA cos θ)', fontsize=10)
    a1.set_xlim(-1.8, 2.6); a1.set_ylim(-0.4, 2.6); a1.set_aspect('equal'); a1.axis('off')
    a2 = f.add_subplot(1, 2, 2, projection='polar')
    t = np.linspace(-np.pi / 2, np.pi / 2, 200)
    a2.plot(t, np.cos(t), color=BLUE, lw=2, label='intensity dΦ/dΩ ∝ cos θ')
    a2.plot(t, np.ones_like(t), color=RED, lw=2, ls='--', label='radiance L: constant')
    a2.set_thetamin(-90); a2.set_thetamax(90); a2.set_theta_zero_location('N')
    a2.set_title('Lambertian surface', fontsize=9); a2.legend(fontsize=8, loc='lower center', bbox_to_anchor=(0.5, -0.25))
    f.tight_layout()
    save('RAD-1-definition')


@fig('RAD-2-compare')
def rad_compare():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 3.9))
    names = ['full Moon', 'clear blue sky', 'tungsten\nfilament 3000 K', 'Sun', '1 mW laser\npointer']
    vals = [1361 * 0.12 / np.pi, 30, 0.4 * 5.670374419e-8 * 3000 ** 4 / np.pi, 2.0e7, 4.05e8]
    a1.barh(names, vals, color=[GREY, BLUE, ORANGE, RED, GREEN]); a1.set_xscale('log')
    for i, v in enumerate(vals):
        a1.text(v * 1.3, i, f'{v:.1e}', va='center', fontsize=8)
    a1.set_xlabel('radiance (W sr⁻¹ m⁻², order of magnitude)'); a1.set_xlim(1, 1e10)
    a1.set_title('radiance ("brightness") of common sources', fontsize=9)
    x = np.linspace(-1, 1, 10)
    a2.plot([0, 0], [-1.4, 1.4], color=INK, lw=2); a2.add_patch(Rectangle((-0.06, -1.4), 0.12, 2.8, fc='#eef3fb', ec=BLUE))
    for y0 in np.linspace(-1.2, 1.2, 7):
        a2.plot([-3, 0], [y0, y0], color=ORANGE, lw=0.8)
        a2.plot([0, 2.0], [y0, 0], color=ORANGE, lw=0.8)
    a2.text(-2.9, 1.5, 'Sun: L, small solid angle', fontsize=8.5)
    a2.text(1.0, 1.0, 'image: same L,\nlarger solid angle,\nhigher irradiance', fontsize=8.5)
    a2.plot([2.0], [0], 'o', color=RED)
    a2.set_xlim(-3.2, 3.2); a2.set_ylim(-1.8, 1.9); a2.axis('off')
    a2.set_title('a lens concentrates power but cannot raise radiance', fontsize=9)
    f.tight_layout()
    save('RAD-2-compare')



@fig('RFQ-1-bands')
def rfq_bands():
    f, a = plt.subplots(figsize=(10, 3.4))
    bands = [('ELF', 3, 30), ('SLF', 30, 300), ('ULF', 300, 3e3), ('VLF', 3e3, 3e4), ('LF', 3e4, 3e5), ('MF', 3e5, 3e6), ('HF', 3e6, 3e7),
             ('VHF', 3e7, 3e8), ('UHF', 3e8, 3e9), ('SHF', 3e9, 3e10), ('EHF', 3e10, 3e11), ('THF', 3e11, 3e12)]
    cols = [BLUE, GREEN]
    for i, (n, lo, hi) in enumerate(bands):
        a.axvspan(lo, hi, ymin=0.55, ymax=0.85, color=cols[i % 2], alpha=0.25)
        a.text(np.sqrt(lo * hi), 0.7, n, ha='center', va='center', fontsize=9)
    ex = [(50, 'mains\n50 Hz'), (20e3, 'submarine\nVLF'), (1e6, 'AM radio'), (13.56e6, 'RFID /\nindustrial'), (1e8, 'FM radio'),
          (2.4e9, 'Wi-Fi,\nmicrowave oven'), (1e10, 'radar,\nsatellite'), (7.7e10, 'car radar')]
    for i, (fr, lab) in enumerate(ex):
        a.annotate(lab, (fr, 0.52), (fr, 0.12 + 0.18 * (i % 2)), ha='center', fontsize=7.5, arrowprops=dict(arrowstyle='->', color=GREY))
    ax2 = a.twiny(); ax2.set_xscale('log'); ax2.set_xlim(3e8 / 3, 3e8 / 3e12)
    ax2.set_xlabel('wavelength (m)')
    a.set_xscale('log'); a.set_xlim(3, 3e12); a.set_ylim(0, 1); a.set_yticks([])
    a.axvspan(9e3, 3e11, ymin=0.88, ymax=0.92, color=RED)
    a.text(1.6e7, 0.95, 'usual "radio frequency" range: 9 kHz – 300 GHz', color=RED, fontsize=8.5, ha='center')
    a.set_xlabel('frequency (Hz)')
    f.tight_layout()
    save('RFQ-1-bands')


@fig('RFQ-2-skin')
def rfq_skin():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 3.8))
    fr = np.logspace(1, 10.5, 200)
    rho = 1.68e-8; mu = 4e-7 * np.pi
    d = np.sqrt(2 * rho / (2 * np.pi * fr * mu))
    a1.loglog(fr, d * 1e6, color=BLUE, lw=2)
    for f0, lab in [(60, '60 Hz: 8.4 mm'), (1e6, '1 MHz: 65 µm'), (1e9, '1 GHz: 2.1 µm')]:
        d0 = np.sqrt(2 * rho / (2 * np.pi * f0 * mu)) * 1e6
        a1.plot([f0], [d0], 'o', color=RED); a1.text(f0 * 1.6, d0 * 1.3, lab, fontsize=8)
    a1.set_xlabel('frequency (Hz)'); a1.set_ylabel('skin depth in copper (µm)')
    a1.set_title('skin depth δ = √(2ρ / ωμ₀)', fontsize=9)
    a2.loglog(fr, 1 / (2 * np.pi * fr * 1e-9), color=GREEN, lw=2, label='1 nF capacitor: 1/ωC')
    a2.loglog(fr, 2 * np.pi * fr * 1e-7, color=ORANGE, lw=2, label='100 nH (≈10 cm of wire): ωL')
    a2.axhline(50, color=GREY, ls=':'); a2.text(15, 60, '50 Ω', fontsize=8, color=GREY)
    a2.set_xlabel('frequency (Hz)'); a2.set_ylabel('|reactance| (Ω)'); a2.legend(fontsize=8)
    a2.set_title('at RF, capacitors conduct and wires choke', fontsize=9)
    f.tight_layout()
    save('RFQ-2-skin')



@fig('RSR-1-decay')
def rsr_decay():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 3.8))
    t = np.linspace(0, 30, 600)
    for name, T, col in [('Ir-192 (73.8 d)', 73.83 / 365.25, RED), ('Co-60 (5.27 y)', 5.2714, BLUE), ('Cs-137 (30.1 y)', 30.08, GREEN), ('Am-241 (432 y)', 432.6, ORANGE)]:
        a1.plot(t, 100 * 2 ** (-t / T), color=col, lw=2, label=name)
    a1.axhline(25, color=GREY, ls=':'); a1.text(20, 27, '25 % (two half-lives)', fontsize=8, color=GREY)
    a1.set_xlabel('years'); a1.set_ylabel('activity (% of initial)'); a1.legend(fontsize=8)
    a1.set_title('activity A(t) = A₀ · 2^(−t/T½)', fontsize=9)
    x = np.linspace(0, 6, 300)
    for name, hvl, col in [('Cs-137, HVL ≈ 0.65 cm', 0.65, GREEN), ('Co-60, HVL ≈ 1.2 cm', 1.2, BLUE)]:
        a2.semilogy(x, 2 ** (-x / hvl), color=col, lw=2, label=name)
    a2.set_xlabel('lead thickness (cm)'); a2.set_ylabel('transmitted fraction (narrow beam)')
    a2.set_title('shielding: each half-value layer halves the beam', fontsize=9); a2.legend(fontsize=8)
    f.tight_layout()
    save('RSR-1-decay')



@fig('RPD-1-hyperbola')
def rpd_hyperbola():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 4.2))
    w = np.linspace(-1.6, 1.6, 300)
    a1.plot(np.sinh(w), np.cosh(w), color=BLUE, lw=2, label='unit hyperbola (ct)² − x² = 1')
    a1.plot(np.cosh(w), np.sinh(w), color=GREEN, lw=1.5, ls='--', label='x² − (ct)² = 1')
    a1.plot([-2.5, 2.5], [-2.5, 2.5], color=GREY, lw=0.8); a1.plot([-2.5, 2.5], [2.5, -2.5], color=GREY, lw=0.8)
    w0 = 0.7
    a1.annotate('', (np.sinh(w0), np.cosh(w0)), (0, 0), arrowprops=dict(arrowstyle='->', color=RED, lw=2))
    a1.annotate('', (np.cosh(w0), np.sinh(w0)), (0, 0), arrowprops=dict(arrowstyle='->', color=RED, lw=2))
    a1.text(np.sinh(w0) + 0.05, np.cosh(w0) + 0.08, "ct′ axis: (sinh w, cosh w)", fontsize=8, color=RED)
    a1.text(np.cosh(w0) + 0.05, np.sinh(w0) - 0.25, "x′ axis", fontsize=8, color=RED)
    ww = np.linspace(0, w0, 50)
    a1.fill(np.r_[0, np.sinh(ww), 0], np.r_[0, np.cosh(ww), 0], color=ORANGE, alpha=0.3)
    a1.text(0.1, 0.55, 'area = w/2', fontsize=8, color=ORANGE)
    a1.set_xlim(-2.2, 2.6); a1.set_ylim(-0.5, 2.6); a1.set_aspect('equal')
    a1.set_xlabel('x'); a1.set_ylabel('ct'); a1.legend(fontsize=7, loc='lower right')
    a1.set_title('rapidity w = hyperbolic angle (w = 0.7: v = 0.60c)', fontsize=9)
    w = np.linspace(0, 3, 300)
    a2.plot(w, np.tanh(w), color=BLUE, lw=2, label='β = v/c = tanh w')
    a2.plot(w, w, color=GREY, ls=':', label='Newtonian: β = w')
    a2.plot(w, np.cosh(w) / 5, color=RED, lw=2, label='γ = cosh w (÷5)')
    a2.axhline(1, color=INK, lw=0.8, ls='--')
    a2.plot([np.arctanh(0.5), 2 * np.arctanh(0.5)], [0.5, 0.8], 'o', color=GREEN)
    a2.annotate('0.5c ⊕ 0.5c = 0.8c\n(w: 0.549 + 0.549 = 1.099)', (2 * np.arctanh(0.5), 0.8), (1.35, 0.35), fontsize=8,
                arrowprops=dict(arrowstyle='->', color=GREEN))
    a2.set_xlabel('rapidity w'); a2.set_ylim(0, 2.1); a2.legend(fontsize=8, loc='upper left')
    a2.set_title('velocities saturate, rapidities add', fontsize=9)
    f.tight_layout()
    save('RPD-1-hyperbola')



@fig('ROP-1-snell')
def rop_snell():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 4.0))
    a1.axhspan(-2, 0, color=BLUE, alpha=0.12); a1.axhline(0, color=INK, lw=1)
    a1.text(-1.9, 0.15, 'air, n = 1', fontsize=9); a1.text(-1.9, -0.35, 'glass, n = 1.5', fontsize=9)
    ti = np.radians(30); tt = np.arcsin(np.sin(ti) / 1.5)
    a1.annotate('', (0, 0), (-1.8 * np.sin(ti), 1.8 * np.cos(ti)), arrowprops=dict(arrowstyle='->', color=RED, lw=2))
    a1.annotate('', (1.8 * np.sin(ti), 1.8 * np.cos(ti)), (0, 0), arrowprops=dict(arrowstyle='->', color=ORANGE, lw=1.5))
    a1.annotate('', (1.9 * np.sin(tt), -1.9 * np.cos(tt)), (0, 0), arrowprops=dict(arrowstyle='->', color=RED, lw=2))
    a1.plot([0, 0], [-2, 2], color=GREY, ls=':')
    for k in range(1, 6):   # wavefronts perpendicular to rays
        d = 0.33 * k
        c1 = np.array([-np.sin(ti), np.cos(ti)]) * d
        if c1[1] > 0:
            t1 = np.array([np.cos(ti), np.sin(ti)]) * 0.35
            a1.plot([c1[0] - t1[0], c1[0] + t1[0]], [c1[1] - t1[1], c1[1] + t1[1]], color=BLUE, lw=1)
        c2 = np.array([np.sin(tt), -np.cos(tt)]) * d * 0.667
        t2 = np.array([np.cos(tt), np.sin(tt)]) * 0.35
        a1.plot([c2[0] - t2[0], c2[0] + t2[0]], [c2[1] - t2[1], c2[1] + t2[1]], color=BLUE, lw=1)
    a1.text(0.05, 1.1, '30°', fontsize=9); a1.text(0.12, -1.2, '19.5°', fontsize=9)
    a1.text(0.95, 1.45, 'reflected 4 %', fontsize=8, color=ORANGE)
    a1.set_xlim(-2, 2); a1.set_ylim(-2, 2); a1.set_aspect('equal'); a1.axis('off')
    a1.set_title('rays ⊥ wavefronts; Snell: sin 30° = 1.5 sin θₜ', fontsize=9)
    th = np.linspace(-80, 80, 400)
    T = lambda x: np.sqrt((x + 0.5) ** 2 + 1) + 1.5 * np.sqrt((1.5 - x) ** 2 + 1)
    x = np.linspace(-1.5, 2.5, 400)
    a2.plot(x, T(x), color=BLUE, lw=2)
    xm = x[np.argmin(T(x))]
    a2.plot([xm], [T(xm)], 'o', color=RED)
    a2.text(xm + 0.1, T(xm) + 0.1, 'stationary (here: minimum)\n→ Snell\'s law', fontsize=8)
    a2.set_xlabel('crossing point x on the interface'); a2.set_ylabel('optical path n₁ℓ₁ + n₂ℓ₂ (c · time)')
    a2.set_title('Fermat: the ray makes the optical path stationary', fontsize=9)
    f.tight_layout()
    save('ROP-1-snell')


@fig('ROP-2-rays')
def rop_rays():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(10.0, 3.8), gridspec_kw={'width_ratios': [1.6, 1]})
    u, fl = 200.0, 50.0; v = 1 / (1 / fl - 1 / u); r = 12.5; h = 30.0
    a1.axhline(0, color=GREY, lw=0.8)
    a1.annotate('', (-u, h), (-u, 0), arrowprops=dict(arrowstyle='->', color=INK, lw=2)); a1.text(-u - 5, h + 3, 'object', fontsize=8)
    a1.add_patch(FancyArrowPatch((0, -r - 6), (0, r + 6), arrowstyle='<->', color=BLUE, lw=2))
    a1.plot([0, 0], [r, r + 4], color=INK, lw=4); a1.plot([0, 0], [-r, -r - 4], color=INK, lw=4)
    yi = -h * v / u
    a1.plot([-u, 0, v], [0, r, 0], color=RED, lw=1.5, label='marginal ray')
    a1.plot([-u, 0, v], [0, -r, 0], color=RED, lw=1.5)
    a1.plot([-u, 0, v], [h, 0, yi], color=GREEN, lw=1.5, label='chief ray (through stop centre)')
    a1.annotate('', (v, yi), (v, 0), arrowprops=dict(arrowstyle='->', color=INK, lw=2)); a1.text(v - 10, yi - 8, 'image', fontsize=8)
    a1.set_xlim(-u - 20, v + 30); a1.set_ylim(-40, 40); a1.legend(fontsize=7.5, loc='upper right')
    a1.set_xlabel('mm'); a1.set_title(f'thin lens f = 50 mm, stop at the lens (object at 200 mm → image at {v:.1f} mm)', fontsize=8.5)
    n1, n2 = 1.48, 1.46
    L = 30
    a2.add_patch(Rectangle((0, -1), L, 2, fc='#eef3fb', ec=BLUE)); a2.add_patch(Rectangle((0, -1.4), L, 0.4, fc='#f3f3f3', ec=GREY)); a2.add_patch(Rectangle((0, 1), L, 0.4, fc='#f3f3f3', ec=GREY))
    tc = np.arcsin(n2 / n1); ang = np.pi / 2 - tc
    x, y, dy = 0, -0.6, np.tan(ang)
    pts = [(x, y)]
    while x < L:
        xn = x + ((1 if dy > 0 else -1) - y) / dy
        if xn > L:
            pts.append((L, y + dy * (L - x))); break
        pts.append((xn, 1 if dy > 0 else -1)); x, y, dy = xn, (1 if dy > 0 else -1), -dy
    pts = np.array(pts); a2.plot(pts[:, 0], pts[:, 1], color=RED, lw=1.5)
    th0 = np.arcsin(np.sqrt(n1 ** 2 - n2 ** 2))
    a2.plot([-6, 0], [-0.6 - 6 * np.tan(th0), -0.6], color=RED, lw=1.5)
    a2.text(-6.0, 1.7, f'acceptance half-angle {np.degrees(th0):.0f}°, NA = {np.sqrt(n1**2 - n2**2):.3f}', fontsize=8)
    a2.set_xlim(-6.5, L + 0.5); a2.set_ylim(-2.4, 2.3); a2.axis('off')
    a2.set_title('guided ray in a step-index fibre', fontsize=9)
    f.tight_layout()
    save('ROP-2-rays')



@fig('RAY-1-profiles')
def ray_profiles():
    from scipy.special import erfc
    f, (a1, a2, a3) = plt.subplots(1, 3, figsize=(10.4, 3.7))
    nu = 1e-6; y = np.linspace(0, 0.03, 400)
    for t, col in [(1, RED), (10, ORANGE), (60, GREEN), (300, BLUE)]:
        a1.plot(erfc(y / np.sqrt(4 * nu * t)), y * 1e3, color=col, lw=2, label=f't = {t} s')
    a1.set_xlabel('u / U'); a1.set_ylabel('distance from plate y (mm)'); a1.legend(fontsize=8)
    a1.set_title('water above an impulsively started plate', fontsize=9)
    eta = np.linspace(0, 6, 300)
    for t, col in [(1, RED), (10, ORANGE), (60, GREEN), (300, BLUE)]:
        yy = eta * np.sqrt(nu * t)
        a2.plot(erfc(yy / np.sqrt(4 * nu * t)), eta, color=col, lw=4 - 0.7 * [1, 10, 60, 300].index(t), alpha=0.6)
    a2.axhline(3.64, color=GREY, ls=':'); a2.text(0.45, 3.75, 'u = 0.01U at η = 3.64', fontsize=8)
    a2.set_xlabel('u / U'); a2.set_ylabel('η = y / √(νt)')
    a2.set_title('all profiles collapse: u = U erfc(η/2)', fontsize=9)
    om = 2 * np.pi; d = np.sqrt(2 * nu / om); yy = np.linspace(0, 6 * d, 300)
    for ph, col in zip(np.linspace(0, np.pi, 5), [RED, ORANGE, GREEN, BLUE, GREY]):
        a3.plot(np.exp(-yy / d) * np.cos(ph - yy / d), yy * 1e3, color=col, lw=1.8)
    a3.plot(np.exp(-yy / d), yy * 1e3, color=INK, ls='--', lw=1); a3.plot(-np.exp(-yy / d), yy * 1e3, color=INK, ls='--', lw=1)
    a3.set_xlabel('u / U'); a3.set_ylabel('y (mm)')
    a3.set_title("Stokes' second problem, 1 Hz: δ = √(2ν/ω) = 0.56 mm", fontsize=9)
    f.tight_layout()
    save('RAY-1-profiles')



@fig('NTL-1-pairs')
def ntl_pairs():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 4.2))
    a1.add_patch(Rectangle((-1.5, -0.2), 3, 0.2, fc='#d9c7a6', ec=INK))
    a1.add_patch(Rectangle((-0.5, 0), 1, 0.4, fc='#eef3fb', ec=BLUE))
    a1.text(0, 0.2, 'book', ha='center', va='center', fontsize=9)
    a1.text(1.2, -0.45, 'table', fontsize=9)
    a1.add_patch(Circle((0, -2.6), 0.5, fc='#e9f6ee', ec=GREEN)); a1.text(0, -2.6, 'Earth', ha='center', va='center', fontsize=8)
    arr = dict(arrowstyle='->', lw=2)
    a1.annotate('', (-0.25, -0.6), (-0.25, 0.2), arrowprops=dict(color=RED, **arr)); a1.text(-1.75, -0.85, 'F₁: Earth on book', color=RED, fontsize=8)
    a1.annotate('', (-0.25, -1.75), (-0.25, -2.1), arrowprops=dict(color=RED, **arr)); a1.text(-1.6, -1.9, 'F₂: book on Earth', color=RED, fontsize=8)
    a1.annotate('', (0.25, 0.95), (0.25, 0.15), arrowprops=dict(color=BLUE, **arr)); a1.text(0.35, 0.85, 'F₃: table on book', color=BLUE, fontsize=8)
    a1.annotate('', (0.6, -0.55), (0.6, 0.0), arrowprops=dict(color=BLUE, **arr)); a1.text(0.7, -0.75, 'F₄: book on table', color=BLUE, fontsize=8)
    a1.text(-1.6, 1.35, 'third-law pairs: (F₁, F₂) red, (F₃, F₄) blue\nF₁ = F₃ only because the book is at rest (second law)', fontsize=8)
    a1.set_xlim(-1.8, 2.2); a1.set_ylim(-3.2, 1.7); a1.set_aspect('equal'); a1.axis('off')
    t = np.linspace(0, 24, 600)
    a2.plot(t, 12.5 * np.sin(2 * np.pi * t / 11.86), color=ORANGE, lw=2, label='Jupiter: K ≈ 12.5 m/s, P = 11.9 y')
    a2.plot(t, 0.089 * 50 * np.sin(2 * np.pi * t / 1.0), color=BLUE, lw=0.8, label='Earth: K ≈ 0.09 m/s (×50)')
    a2.set_xlabel('years'); a2.set_ylabel("Sun's reflex velocity toward a distant observer (m/s)")
    a2.set_title('the reaction on the Sun: how exoplanets are found', fontsize=9); a2.legend(fontsize=8, loc='upper right')
    f.tight_layout()
    save('NTL-1-pairs')



@fig('REC-1-history')
def rec_history():
    import math
    from scipy.integrate import quad
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 3.9))
    d = np.load('/home/claude/WIKI/course/data/peebles.npy')
    kB = 8.617333e-5; me = 9.1093837e-31; hbar = 1.054571817e-34; kJ = 1.380649e-23; T0 = 2.7255; nH0 = 0.21
    def saha(z):
        T = T0 * (1 + z); S = (me * kJ * T / (2 * math.pi * hbar ** 2)) ** 1.5 * math.exp(-13.6057 / (kB * T)) / (nH0 * (1 + z) ** 3)
        return (-S + math.sqrt(S * S + 4 * S)) / 2
    zz = np.linspace(1700, 200, 400)
    a1.plot(zz, [saha(z) for z in zz], color=GREY, lw=2, ls='--', label='Saha equilibrium')
    a1.plot(d[:, 0], d[:, 1], color=BLUE, lw=2, label='Peebles three-level atom (numerical)')
    a1.axvline(1089.9, color=RED, ls=':'); a1.text(1070, 0.2, 'last scattering\nz* = 1090 (Planck)', fontsize=8, color=RED, ha='left')
    a1.set_xlim(1700, 200); a1.set_yscale('log'); a1.set_ylim(1e-4, 1.5)
    a1.set_xlabel('redshift z'); a1.set_ylabel('free-electron fraction xₑ'); a1.legend(fontsize=8, loc='lower left')
    a1.set_title('hydrogen recombination: equilibrium vs. reality', fontsize=9)
    T = np.linspace(2500, 9000, 200)
    eta = 6.1e-10
    def frac(x):
        return quad(lambda u: u * u / np.expm1(u), x, 200)[0] / (2 * 1.2020569)
    r = [frac(13.6057 / (kB * t)) / eta for t in T]
    a2.semilogy(T, r, color=ORANGE, lw=2)
    a2.axhline(1, color=GREY, ls=':'); a2.text(2600, 1.6, 'one ionizing photon per baryon', fontsize=8)
    a2.set_xlabel('temperature (K)'); a2.set_ylabel('photons with E > 13.6 eV per baryon')
    a2.set_title('η ≈ 6·10⁻¹⁰: the Wien tail outnumbers baryons down to ≈ 5600 K', fontsize=9)
    f.tight_layout()
    save('REC-1-history')


@fig('RCR-1-solubility')
def rcr_solubility():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 3.9))
    T = np.array([0, 18, 25, 40, 75, 100.]); S = np.array([1.7, 2.7, 3.44, 5.51, 21.45, 56.31])
    p = np.polyfit(1 / (T + 273.15), np.log(S), 2)
    tt = np.linspace(0, 100, 200)
    a1.plot(tt, np.exp(np.polyval(p, 1 / (tt + 273.15))), color=BLUE, lw=2, label='smooth fit of ln S against 1/T')
    a1.plot(T, S, 'o', color=INK, label='measured (benzoic acid in water)')
    V = 0.090
    a1.annotate('', xy=(100, 4.75 / V), xytext=(100, 0), arrowprops=dict(arrowstyle='-', color=GREY, ls=':'))
    a1.plot([100], [4.75 / V], 's', color=RED); a1.text(97, 4.75 / V + 2, '4.75 g in 90 mL\n(52.8 g/L) at 100 °C', ha='right', fontsize=8, color=RED)
    a1.annotate('', xy=(2, 4), xytext=(96, 50), arrowprops=dict(arrowstyle='->', color=RED, lw=1.5))
    a1.text(45, 33, 'cool:\ncrystals form', fontsize=8, color=RED)
    a1.plot([0], [1.7], 's', color=GREEN); a1.text(2, 24, 'ice bath: 1.7 g/L stays\n→ 0.153 g lost, 96.8 % recovered', fontsize=8, color=GREEN)
    a1.set_xlabel('temperature (°C)'); a1.set_ylabel('solubility (g / L)'); a1.set_ylim(0, 65)
    a1.legend(fontsize=7.5, loc='upper left'); a1.set_title('a steep solubility curve is what makes recrystallization work', fontsize=9)
    R = 8.314; Tm = 353.35; H = 19000
    TT = np.linspace(250, Tm, 200)
    a2.plot(TT - 273.15, np.exp(-H / R * (1 / TT - 1 / Tm)), color=ORANGE, lw=2, label='ideal solubility, naphthalene')
    Tm2 = 395.5; H2 = 18000; TT2 = np.linspace(250, Tm2, 200)
    a2.plot(TT2 - 273.15, np.exp(-H2 / R * (1 / TT2 - 1 / Tm2)), color=BLUE, lw=2, ls='--', label='ideal solubility, benzoic acid')
    a2.plot([25], [0.302], 'o', color=RED); a2.text(40, 0.2, 'x = 0.302 at 25 °C', fontsize=8, color=RED)
    a2.set_xlabel('temperature (°C)'); a2.set_ylabel('mole fraction in solution'); a2.set_ylim(0, 1.05)
    a2.legend(fontsize=8, loc='upper left'); a2.set_title('ln x = −(ΔH_fus/R)(1/T − 1/T_m)', fontsize=9)
    f.tight_layout()
    save('RCR-1-solubility')


@fig('RCR-2-methods')
def rcr_methods():
    f, ax = plt.subplots(1, 4, figsize=(10, 3.4))
    def vial(a, x, y, w, h, fill, frac=0.6, lw=1.5):
        a.add_patch(Rectangle((x, y), w, h, fill=False, ec=INK, lw=lw))
        a.add_patch(Rectangle((x, y), w, h * frac, fc=fill, ec='none', alpha=0.55))
    def xtals(a, x, y, n=5, w=0.5):
        for i in range(n):
            a.add_patch(Polygon([[x + i * w / n, y], [x + i * w / n + 0.04, y + 0.09], [x + i * w / n + 0.08, y]], fc=ORANGE, ec=INK, lw=0.5))
    for a in ax:
        a.set_xlim(0, 2); a.set_ylim(0, 2); a.set_aspect('equal'); a.axis('off')
    a = ax[0]; vial(a, 0.6, 0.3, 0.8, 1.3, ORANGE); xtals(a, 0.75, 0.3)
    a.text(1, 1.85, 'slow cooling', ha='center', fontsize=9); a.text(1, 0.05, 'hot saturated → cold', ha='center', fontsize=8)
    a = ax[1]; vial(a, 0.6, 0.3, 0.8, 1.3, ORANGE, 0.5); a.add_patch(Rectangle((0.92, 1.6), 0.16, 0.05, fc=INK))
    a.annotate('', xy=(1, 1.95), xytext=(1, 1.66), arrowprops=dict(arrowstyle='->', color=GREY))
    xtals(a, 0.75, 0.3); a.text(1, 0.05, 'solvent leaves via a pinhole', ha='center', fontsize=8)
    a.text(1.12, 1.78, 'vapour', ha='left', fontsize=7, color=GREY); a.text(1, 2.05, 'slow evaporation', ha='center', fontsize=9)
    a = ax[2]; a.add_patch(Rectangle((0.2, 0.3), 1.6, 1.4, fill=False, ec=INK, lw=1.5)); a.add_patch(Rectangle((0.2, 0.3), 1.6, 0.3, fc=BLUE, alpha=0.4, ec='none'))
    vial(a, 0.75, 0.3, 0.5, 0.9, ORANGE, 0.5); xtals(a, 0.8, 0.3, 4, 0.4)
    a.annotate('', xy=(1.0, 1.0), xytext=(1.5, 0.75), arrowprops=dict(arrowstyle='->', color=BLUE, connectionstyle='arc3,rad=-0.4'))
    a.text(1, 1.85, 'vapour diffusion', ha='center', fontsize=9); a.text(1, 0.05, 'antisolvent enters as gas', ha='center', fontsize=8)
    a = ax[3]; a.add_patch(Rectangle((0.8, 0.2), 0.4, 1.5, fill=False, ec=INK, lw=1.5))
    a.add_patch(Rectangle((0.8, 0.2), 0.4, 0.6, fc=ORANGE, alpha=0.55, ec='none')); a.add_patch(Rectangle((0.8, 0.8), 0.4, 0.6, fc=BLUE, alpha=0.4, ec='none'))
    a.add_patch(Rectangle((0.8, 0.72), 0.4, 0.16, fc=GREEN, alpha=0.5, ec='none')); xtals(a, 0.85, 0.76, 3, 0.3)
    a.text(1, 1.85, 'layering', ha='center', fontsize=9); a.text(1.3, 1.1, 'antisolvent\n(lighter)', fontsize=7); a.text(1.3, 0.4, 'solution\n(denser)', fontsize=7)
    a.text(1, 0.02, 'crystals at the interface', ha='center', fontsize=8)
    f.tight_layout()
    save('RCR-2-methods')


@fig('RVL-1-classical')
def rvl_classical():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 4.0))
    t = np.linspace(0, 2, 50)
    a1.plot([0, 20], [0, 0], 'o', color=INK)
    a1.plot(0 * t, 10 * t, color=BLUE, lw=2, label='ship A: (0, 10t)')
    a1.plot(20 - 10 * t, 0 * t, color=RED, lw=2, label='ship B: (20 − 10t, 0)')
    a1.plot([0, 10], [10, 0], color=GREEN, ls='--'); a1.plot([0, 10], [10, 0], 'o', color=GREEN)
    a1.text(5.5, 6, 'closest at t = 1 h\nd = √200 ≈ 14.1 km', fontsize=8, color=GREEN)
    a1.set_xlabel('x (km)'); a1.set_ylabel('y (km)'); a1.set_aspect('equal'); a1.set_xlim(-3, 23); a1.set_ylim(-3, 21)
    a1.legend(fontsize=8, loc='upper right'); a1.set_title('ground frame', fontsize=9)
    rx, ry = 20 - 10 * t, -10 * t
    a2.plot(rx, ry, color=ORANGE, lw=2, label='B as seen from A:  r₀ + (v_B − v_A) t')
    a2.plot([0], [0], 'o', color=BLUE); a2.text(0.6, 0.6, 'A (at rest)', fontsize=8, color=BLUE)
    a2.plot([0, 10], [0, -10], color=GREEN, ls='--'); a2.plot([10], [-10], 'o', color=GREEN)
    a2.add_patch(FancyArrowPatch((20, 0), (15, -5), arrowstyle='->', mutation_scale=14, color=INK))
    a2.text(16, -1.5, 'v_rel = (−10, −10)', fontsize=8)
    a2.set_xlabel('x (km)'); a2.set_ylabel('y (km)'); a2.set_aspect('equal'); a2.set_xlim(-3, 23); a2.set_ylim(-22, 4)
    a2.legend(fontsize=8, loc='lower right'); a2.set_title('rest frame of A: a straight line', fontsize=9)
    f.tight_layout()
    save('RVL-1-classical')


@fig('RVL-2-relativistic')
def rvl_relativistic():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 4.0))
    u = np.linspace(0, 1, 200)
    a1.plot(u, 2 * u, color=GREY, ls='--', lw=2, label='Galilean: 2u')
    a1.plot(u, 2 * u / (1 + u * u), color=BLUE, lw=2, label='relativistic: 2u / (1 + u²)')
    a1.axhline(1, color=RED, ls=':'); a1.text(0.02, 1.05, 'c', color=RED)
    a1.plot([0.6], [15 / 17], 'o', color=ORANGE); a1.text(0.62, 0.8, '0.6c each → 0.882c', fontsize=8, color=ORANGE)
    a1.set_xlabel('speed of each ship in the lab (units of c)'); a1.set_ylabel('relative speed (units of c)')
    a1.set_ylim(0, 2.05); a1.legend(fontsize=8, loc='upper left'); a1.set_title('head-on approach', fontsize=9)
    def arr(a, v, col, lab, dx, dy):
        a.add_patch(FancyArrowPatch((0, 0), v, arrowstyle='->', mutation_scale=16, color=col, lw=2))
        a.text(v[0] + dx, v[1] + dy, lab, color=col, fontsize=8)
    arr(a2, (-0.6, 0.64), BLUE, 'v(B|A) = (−0.60, 0.64)', -0.55, 0.05)
    arr(a2, (-0.36, 0.8), RED, '−v(A|B) = (−0.36, 0.80)', -0.25, 0.05)
    th = np.linspace(np.arctan2(0.8, -0.36), np.arctan2(0.64, -0.6), 30); r = 0.45
    a2.plot(r * np.cos(th), r * np.sin(th), color=GREEN)
    a2.text(-0.12, 0.2, 'θ = 18.9°', color=GREEN, fontsize=8)
    a2.add_patch(Circle((0, 0), np.sqrt(0.7696), fill=False, ec=GREY, ls=':'))
    a2.text(0.2, 0.9, '|v| = 0.877c for both', fontsize=8, color=GREY)
    a2.set_xlim(-1.2, 0.8); a2.set_ylim(-0.2, 1.1); a2.set_aspect('equal'); a2.axhline(0, color=GREY, lw=0.5); a2.axvline(0, color=GREY, lw=0.5)
    a2.set_title('A at 0.6c along x, B at 0.8c along y', fontsize=9)
    f.tight_layout()
    save('RVL-2-relativistic')


@fig('RDE-1-factor')
def rde_factor():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 4.0))
    b = np.linspace(-0.95, 0.95, 400)
    a1.plot(b, np.sqrt((1 - b) / (1 + b)), color=BLUE, lw=2.2, label='relativistic  √((1−β)/(1+β))')
    a1.plot(b, 1 / (1 + b), color=ORANGE, ls='--', lw=1.6, label='classical, moving source  1/(1+β)')
    a1.plot(b, 1 - b, color=GREEN, ls='--', lw=1.6, label='classical, moving receiver  1−β')
    a1.plot([0.6], [0.5], 'o', color=RED); a1.text(0.25, 0.3, 'β = 0.6 → ½', color=RED, fontsize=8)
    a1.set_xlabel('β = v/c  (positive: receding)'); a1.set_ylabel('f_r / f_s'); a1.set_yscale('log'); a1.set_ylim(0.03, 40)
    a1.legend(fontsize=8, loc='upper right'); a1.set_title('longitudinal Doppler factor', fontsize=9)
    th = np.linspace(0, np.pi, 300)
    for bb, col in [(0.3, GREEN), (0.6, BLUE), (0.9, RED)]:
        g = 1 / np.sqrt(1 - bb * bb)
        a2.plot(np.degrees(th), 1 / (g * (1 + bb * np.cos(th))), color=col, lw=2, label='β = %.1f' % bb)
        a2.plot([90], [1 / g], 'o', color=col)
    a2.axhline(1, color=GREY, ls=':')
    a2.axvline(90, color=GREY, lw=0.6); a2.text(5, 1.25, 'dots at θ_r = 90°: f_s/γ\n(transverse redshift)', fontsize=8)
    a2.set_yscale('log'); a2.set_yticks([0.25, 0.5, 1, 2, 4]); a2.set_yticklabels(['0.25', '0.5', '1', '2', '4']); a2.minorticks_off(); a2.set_xlabel('angle θ_r in the receiver frame (0° = receding)'); a2.set_ylabel('f_r / f_s')
    a2.legend(fontsize=8, loc='lower right'); a2.set_title('f_r = f_s / [γ(1 + β cos θ_r)]', fontsize=9)
    f.tight_layout()
    save('RDE-1-factor')


@fig('RDE-2-starfield')
def rde_starfield():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 4.0))
    b = 0.89; g = 1 / np.sqrt(1 - b * b)
    th = np.linspace(0.001, np.pi - 0.001, 400)
    rel_ang = np.degrees(np.arccos((np.cos(th) + b) / (1 + b * np.cos(th))))
    rel_lam = 570 / (g * (1 + b * np.cos(th)))
    cl_ang = np.degrees(np.arctan2(np.sin(th), np.cos(th) + b))
    cl_lam = 570 / (1 + b * np.cos(th))
    a1.plot(rel_ang, rel_lam, color=BLUE, lw=2, label='relativistic')
    a1.plot(cl_ang, cl_lam, color=ORANGE, lw=2, ls='--', label='non-relativistic (moving through a medium)')
    a1.axhspan(380, 750, color='#f2e600', alpha=0.15); a1.text(150, 450, 'visible', fontsize=8)
    a1.set_yscale('log'); a1.set_xlabel('apparent direction (0° = straight ahead)'); a1.set_ylabel('observed wavelength (nm)')
    a1.legend(fontsize=8, loc='upper left'); a1.set_title('570 nm stars seen at 0.89c', fontsize=9)
    for lam, ang, col in [(137.5, 0, BLUE), (2363, 180, BLUE), (301.6, 0, ORANGE), (5182, 180, ORANGE)]:
        a1.plot([ang], [lam], 'o', color=col)
    a1.text(5, 125, '137 nm', fontsize=8, color=BLUE); a1.text(150, 2000, '2360 nm', fontsize=8, color=BLUE)
    a1.text(5, 330, '302 nm', fontsize=8, color=ORANGE); a1.text(150, 6200, '5180 nm', fontsize=8, color=ORANGE)
    rest = np.radians(np.arange(5, 180, 10))
    for t0 in rest:
        a2.plot([0, np.cos(t0)], [1.1, 1.1 + np.sin(t0) * 0], color=GREY, lw=0)
    a2.set_xlim(-1.2, 1.2); a2.set_ylim(-0.1, 1.25); a2.set_aspect('equal'); a2.axis('off')
    for t0 in np.radians(np.arange(0, 181, 15)):
        a2.plot([np.cos(t0)], [np.sin(t0)], 'o', color=GREY, ms=4)
        tr = np.arccos((np.cos(t0) + b) / (1 + b * np.cos(t0)))
        a2.plot([np.cos(tr)], [np.sin(tr)], 'o', color=BLUE, ms=4)
    a2.add_patch(FancyArrowPatch((0, 0), (0.5, 0), arrowstyle='->', mutation_scale=14, color=RED, lw=2))
    a2.text(0.15, 0.05, 'v = 0.89c', color=RED, fontsize=8)
    t90 = np.arccos(b); a2.plot([0, np.cos(t90)], [0, np.sin(t90)], color=BLUE, ls=':')
    a2.plot([0, 0], [0, 1], color=GREY, ls=':'); a2.text(0.03, 0.6, '63°', color=BLUE, fontsize=8)
    a2.text(-1.15, 1.15, 'grey: directions at rest   blue: seen by the moving observer', fontsize=8)
    a2.set_title('relativistic aberration: the sky crowds forward', fontsize=9)
    f.tight_layout()
    save('RDE-2-starfield')


@fig('RMC-1-electron')
def rmc_electron():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 4.0))
    m = 0.51099895
    K = np.linspace(0.001, 5, 400)
    a1.plot(K, np.sqrt(1 - (m / (K + m)) ** 2), color=BLUE, lw=2, label='relativistic  √(1 − (mc²/(K+mc²))²)')
    a1.plot(K, np.sqrt(2 * K / m), color=ORANGE, ls='--', lw=2, label='Newtonian  √(2K/m)')
    a1.axhline(1, color=RED, ls=':'); a1.text(3.6, 1.05, 'v = c', color=RED, fontsize=8)
    a1.plot([1], [0.9411], 'o', color=BLUE); a1.text(1.1, 0.82, '1 MeV: 0.941c', fontsize=8, color=BLUE)
    a1.plot([1], [1.978], 'o', color=ORANGE); a1.text(1.1, 2.0, 'Newton: 1.98c', fontsize=8, color=ORANGE)
    a1.set_xlabel('kinetic energy K (MeV)'); a1.set_ylabel('v / c'); a1.set_ylim(0, 3)
    a1.legend(fontsize=8, loc='lower right'); a1.set_title('electron speed vs. kinetic energy', fontsize=9)
    b = np.linspace(0, 0.95, 300); g = 1 / np.sqrt(1 - b * b)
    a2.plot(b, g, color=BLUE, lw=2, label='γ  (transverse mass / m₀)')
    a2.plot(b, g ** 3, color=RED, lw=2, label='γ³  (longitudinal mass / m₀)')
    a2.plot(b, g * b, color=GREEN, lw=2, label='p / (m₀c) = γβ')
    a2.plot(b, b, color=GREY, ls='--', label='Newtonian p / (m₀c) = β')
    a2.set_yscale('log'); a2.set_ylim(0.05, 40); a2.set_xlabel('β = v/c'); a2.set_ylabel('ratio')
    a2.legend(fontsize=8, loc='upper left'); a2.set_title('inertia grows with speed', fontsize=9)
    f.tight_layout()
    save('RMC-1-electron')


@fig('RMC-2-invariant')
def rmc_invariant():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 4.0))
    th = np.linspace(0, np.pi, 300)
    a1.plot(np.degrees(th), np.sqrt(2 * 1 * 1 * (1 - np.cos(th))), color=BLUE, lw=2)
    a1.set_xlabel('angle between two 1 GeV photons'); a1.set_ylabel('invariant mass of the pair (GeV/c²)')
    a1.plot([180], [2], 'o', color=RED); a1.text(120, 1.25, 'head-on: 2 GeV/c²', fontsize=8, color=RED)
    a1.plot([0], [0], 'o', color=GREY); a1.text(5, 0.1, 'parallel: 0', fontsize=8)
    a1.set_title('M²c⁴ = 2E₁E₂(1 − cos θ): mass of a system ≠ sum of masses', fontsize=9)
    b = np.logspace(-3, -0.05, 300); g = 1 / np.sqrt(1 - b * b)
    exact = b * b / (np.sqrt(1 - b * b) * (1 + np.sqrt(1 - b * b)))
    coef = [1.0]
    for k in range(1, 200):
        coef.append(coef[-1] * (2 * k - 1) / (2 * k))
    def rem(n):
        return sum(coef[k] * b ** (2 * k) for k in range(n + 1, 200)) / exact
    a2.loglog(b, rem(1), color=ORANGE, lw=2, label='½β² (Newton)')
    a2.loglog(b, rem(2), color=BLUE, lw=2, label='+ (3/8)β⁴')
    a2.loglog(b, rem(3), color=GREEN, lw=2, label='+ (5/16)β⁶')
    a2.axvline(0.1, color=GREY, ls=':'); a2.text(0.11, 1e-9, 'β = 0.1:\nNewton off by 0.75 %', fontsize=8)
    a2.set_xlabel('β = v/c'); a2.set_ylabel('relative error in kinetic energy'); a2.set_ylim(1e-12, 1)
    a2.legend(fontsize=8, loc='upper left'); a2.set_title('Newtonian limit: series for (γ − 1)m₀c²', fontsize=9)
    f.tight_layout()
    save('RMC-2-invariant')


@fig('RQM-1-spectrum')
def rqm_spectrum():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 4.0))
    p = np.linspace(-3, 3, 400)
    a1.plot(p, np.sqrt(p * p + 1), color=BLUE, lw=2, label='E = +√(p²c² + m²c⁴)')
    a1.plot(p, -np.sqrt(p * p + 1), color=RED, lw=2, label='E = −√(p²c² + m²c⁴)')
    a1.plot(p, 1 + p * p / 2, color=GREY, ls='--', label='mc² + p²/2m (Schrödinger)')
    a1.plot(p, np.abs(p), color=GREY, ls=':', lw=1); a1.plot(p, -np.abs(p), color=GREY, ls=':', lw=1)
    a1.annotate('', xy=(0, 1), xytext=(0, -1), arrowprops=dict(arrowstyle='<->', color=GREEN))
    a1.text(0.1, 0.1, 'gap 2mc²\n= 1.022 MeV', color=GREEN, fontsize=8)
    a1.set_xlabel('momentum pc / mc²'); a1.set_ylabel('energy E / mc²'); a1.set_ylim(-3.3, 3.6)
    a1.legend(fontsize=8, loc='lower right'); a1.set_title('free-particle spectrum: two branches', fontsize=9)
    Ebohr = -13.6057 / 4
    a2.set_xlim(0, 10); a2.set_ylim(-0.4, 4.4); a2.axis('off')
    def lvl(x0, y, lab, col=INK):
        a2.plot([x0, x0 + 2.2], [y, y], color=col, lw=2); a2.text(x0 + 2.3, y, lab, fontsize=8, va='center', color=col)
    lvl(0.2, 2, 'n = 2  (Bohr / Schrödinger)')
    a2.plot([2.4, 3.6], [2, 3.4], color=GREY, lw=0.6); a2.plot([2.4, 3.6], [2, 0.8], color=GREY, lw=0.6)
    lvl(3.6, 3.4, '2P₃/₂', BLUE); lvl(3.6, 0.8, '2S₁/₂, 2P₁/₂', BLUE); a2.text(3.7, 0.45, '(degenerate in Dirac)', fontsize=7, color=BLUE)
    a2.annotate('', xy=(4.7, 3.35), xytext=(4.7, 0.85), arrowprops=dict(arrowstyle='<->', color=BLUE))
    a2.text(4.8, 2.1, 'fine structure\n10.95 GHz\n(Dirac: mc²α⁴/32)', fontsize=8, color=BLUE)
    a2.plot([6.3, 7.3], [0.8, 1.15], color=GREY, lw=0.6); a2.plot([6.3, 7.3], [0.8, 0.6], color=GREY, lw=0.6)
    lvl(7.3, 1.15, '2S₁/₂', RED); lvl(7.3, 0.6, '2P₁/₂', RED)
    a2.text(7.0, -0.2, 'Lamb shift 1.058 GHz\n(QED, not Dirac)', fontsize=8, color=RED)
    a2.set_title('hydrogen n = 2 (not to scale)', fontsize=9)
    f.tight_layout()
    save('RQM-1-spectrum')


@fig('RQM-2-gold')
def rqm_gold():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 4.0))
    Z = np.arange(1, 101); a = 1 / 137.036
    g = 1 / np.sqrt(1 - (Z * a) ** 2)
    a1.plot(Z, (1 - 1 / g) * 100, color=BLUE, lw=2)
    for z, name in [(29, 'Cu'), (47, 'Ag'), (79, 'Au'), (80, 'Hg')]:
        y = (1 - np.sqrt(1 - (z * a) ** 2)) * 100
        a1.plot([z], [y], 'o', color=RED); a1.text(z - 6 + (8 if name == 'Hg' else 0), y + (2 if name != 'Hg' else -3), name, fontsize=8, color=RED)
    a1.set_xlabel('nuclear charge Z'); a1.set_ylabel('1s contraction  1 − 1/γ  (%)')
    a1.set_title('1s electron: v/c ≈ Zα, radius ∝ 1/γ', fontsize=9)
    x = np.linspace(-6, 6, 600)
    a2.plot(x, 0.6 * x / 6 + 0.3 * np.sin(2 * np.pi * x * 1.0), color=BLUE, lw=1.5, label='Dirac position ⟨x⟩(t): drift + trembling')
    a2.plot(x, 0.6 * x / 6, color=RED, ls='--', label='classical drift')
    a2.set_xlabel('time (units of h / 2mc² ≈ 4.0×10⁻²¹ s)'); a2.set_ylabel('position (units of ħ/mc)')
    a2.legend(fontsize=8, loc='upper left'); a2.set_title('Zitterbewegung (schematic): amplitude ħ/2mc ≈ 1.9×10⁻¹³ m', fontsize=9)
    a2.set_ylim(-1.2, 1.4)
    f.tight_layout()
    save('RQM-2-gold')


@fig('RGR-1-flows')
def rgr_flows():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 4.2))
    K = np.linspace(0, 2, 400)
    a1.plot(K, np.arctanh(np.tanh(K) ** 2), color=BLUE, lw=2, label="1D Ising: tanh K′ = tanh²K")
    a1.plot(K, K, color=GREY, ls='--', label="K′ = K")
    k = 1.6; xs, ys = [k], [0]
    for i in range(6):
        k2 = np.arctanh(np.tanh(k) ** 2); xs += [k, k2]; ys += [k2, k2]; k = k2
    a1.plot(xs, ys, color=RED, lw=1)
    a1.set_xlabel('K = J / k_BT'); a1.set_ylabel("K′ after one decimation"); a1.set_xlim(0, 2); a1.set_ylim(0, 2)
    a1.legend(fontsize=8, loc='upper left'); a1.set_title('1D: every coupling flows to K = 0 (disorder)', fontsize=9)
    K = np.linspace(0, 0.8, 400)
    a2.plot(K, 0.5 * np.log(np.cosh(4 * K)), color=BLUE, lw=2, label="2D Migdal–Kadanoff: K′ = ½ ln cosh 4K")
    a2.plot(K, K, color=GREY, ls='--')
    Ks = 0.3046889
    a2.plot([Ks], [Ks], 'o', color=RED); a2.text(Ks + 0.02, Ks - 0.06, 'K* = 0.305\n(exact K_c = 0.441)', fontsize=8, color=RED)
    for k0, col in [(0.33, ORANGE), (0.28, GREEN)]:
        k = k0; xs, ys = [k], [0]
        for i in range(5):
            k2 = 0.5 * np.log(np.cosh(4 * k)); xs += [k, k2]; ys += [k2, k2]; k = min(k2, 0.8)
        a2.plot(xs, ys, color=col, lw=1)
    a2.set_xlim(0, 0.8); a2.set_ylim(0, 0.8); a2.set_xlabel('K'); a2.set_ylabel("K′")
    a2.legend(fontsize=8, loc='upper left'); a2.set_title('2D: an unstable fixed point = the critical point', fontsize=9)
    f.tight_layout()
    save('RGR-1-flows')


@fig('RGR-2-running')
def rgr_running():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 4.0))
    Q = np.logspace(-3, 3, 400)
    ms = [0.000511, 0.10566, 1.77686]
    inv = np.array([137.036 - 2 / (3 * np.pi) * sum(np.log(q / m) for m in ms if q > m) for q in Q])
    a1.semilogx(Q, inv, color=BLUE, lw=2, label='one loop, leptons only')
    a1.plot([91.19], [128.9], 'o', color=RED); a1.text(0.02, 128.5, 'measured at M_Z ≈ 128.9\n(quarks add the rest)', fontsize=8, color=RED)
    a1.set_xlabel('energy scale Q (GeV)'); a1.set_ylabel('1/α(Q)'); a1.set_ylim(126, 138)
    a1.legend(fontsize=8, loc='lower left'); a1.set_title('QED: charge grows at short distance', fontsize=9)
    b0 = 23 / (12 * np.pi); Q = np.logspace(np.log10(1.5), 3.5, 300)
    a2.semilogx(Q, 1 / (1 / 0.118 + b0 * np.log(Q ** 2 / 91.1876 ** 2)), color=ORANGE, lw=2, label='one loop, 5 flavours')
    a2.plot([91.19], [0.118], 'o', color=RED); a2.text(100, 0.125, 'α_s(M_Z) = 0.118', fontsize=8, color=RED)
    a2.set_xlabel('energy scale Q (GeV)'); a2.set_ylabel('α_s(Q)'); a2.legend(fontsize=8)
    a2.set_title('QCD: asymptotic freedom', fontsize=9)
    f.tight_layout()
    save('RGR-2-running')


@fig('RTL-1-table')
def rtl_table():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.8, 4.4), gridspec_kw={'width_ratios': [1.1, 1]})
    names = {(0, 0): 'scalar', (1, 0): 'Weyl L', (0, 1): 'Weyl R', (1, 1): '4-vector', (2, 0): 'self-dual\n2-form',
             (0, 2): 'anti-self-\ndual 2-form', (2, 2): 'traceless\nsym. tensor'}
    for i in range(4):
        for j in range(4):
            d = (i + 1) * (j + 1)
            spin = (i + j) % 2 == 1
            a1.add_patch(Rectangle((i, 3 - j), 1, 1, fc=(ORANGE if spin else BLUE), alpha=0.18 + 0.04 * d / 4, ec='white'))
            a1.text(i + 0.5, 3 - j + 0.62, str(d), ha='center', fontsize=11, color=INK)
            if (i, j) in names:
                a1.text(i + 0.5, 3 - j + 0.25, names[(i, j)], ha='center', fontsize=6.5, color=INK)
    a1.set_xlim(0, 4); a1.set_ylim(0, 4); a1.set_aspect('equal')
    a1.set_xticks([0.5, 1.5, 2.5, 3.5]); a1.set_xticklabels(['0', '1/2', '1', '3/2']); a1.set_xlabel('m')
    a1.set_yticks([3.5, 2.5, 1.5, 0.5]); a1.set_yticklabels(['0', '1/2', '1', '3/2']); a1.set_ylabel('n')
    a1.set_title('(m, n): dimension (2m+1)(2n+1); orange = spinorial (m+n half-integer)', fontsize=8)
    reps = [('(1/2,1/2)', [0, 1]), ('(1,1/2)', [0.5, 1.5]), ('(1,1)', [0, 1, 2]), ('(3/2,1/2)', [1, 2])]
    y = 0
    for lab, js in reps:
        x = 0
        for jj in js:
            w = 2 * jj + 1
            a2.add_patch(Rectangle((x, y), w, 0.7, fc=GREEN, alpha=0.3 + 0.15 * jj, ec='white'))
            a2.text(x + w / 2, y + 0.35, 'j=%s' % ({0: '0', 0.5: '1/2', 1: '1', 1.5: '3/2', 2: '2'}[jj]), ha='center', va='center', fontsize=8)
            x += w
        a2.text(-0.3, y + 0.35, lab, ha='right', va='center', fontsize=9)
        a2.text(x + 0.2, y + 0.35, '= %d' % x, va='center', fontsize=9)
        y += 1
    a2.set_xlim(-2.5, 11); a2.set_ylim(-0.3, 4); a2.axis('off')
    a2.set_title('restriction to rotations: spins |m−n| … m+n, each once', fontsize=9)
    f.tight_layout()
    save('RTL-1-table')


@fig('RTL-2-spinor')
def rtl_spinor():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 3.9))
    th = np.linspace(0, 4 * np.pi, 400)
    a1.plot(np.degrees(th), np.cos(th / 2), color=ORANGE, lw=2, label='spinor component: cos(θ/2)')
    a1.plot(np.degrees(th), np.cos(th), color=BLUE, lw=2, label='vector component: cos θ')
    for x in [360, 720]:
        a1.axvline(x, color=GREY, ls=':')
    a1.text(370, -1.22, '360°: spinor → −spinor', fontsize=8, color=ORANGE); a1.set_ylim(-1.3, 1.3)
    a1.set_xlabel('rotation angle θ (degrees)'); a1.set_xticks([0, 180, 360, 540, 720])
    a1.legend(fontsize=8, loc='upper center', ncol=2); a1.set_ylim(-1.3, 1.55); a1.set_title('SU(2) → SO(3) is 2 : 1', fontsize=9)
    al = np.linspace(0, 1500, 600)
    a2.plot(al, 1 + np.cos(np.radians(al) / 2), color=ORANGE, lw=2, label='spin ½: period 720°')
    a2.plot(al, 1 + np.cos(np.radians(al)), color=BLUE, lw=1.2, ls='--', label='if single-valued: period 360°')
    a2.axvspan(716.8 - 3.8, 716.8 + 3.8, color=RED, alpha=0.3)
    a2.text(740, 2.15, 'measured 716.8 ± 3.8° (Rauch et al. 1978)', fontsize=8, color=RED); a2.set_ylim(0, 2.9)
    a2.set_xlabel('neutron spin precession angle α (degrees)'); a2.set_ylabel('interferometer intensity (arb.)')
    a2.legend(fontsize=8, loc='upper left', ncol=2); a2.set_title('neutron interferometry sees the sign', fontsize=9)
    f.tight_layout()
    save('RTL-2-spinor')


@fig('RSF-1-resultant')
def rsf_resultant():
    f, ax = plt.subplots(1, 3, figsize=(10.5, 3.8))
    def arr(a, p, v, col, lab=None, lw=2):
        a.add_patch(FancyArrowPatch(p, (p[0] + v[0], p[1] + v[1]), arrowstyle='-|>', mutation_scale=14, color=col, lw=lw))
        if lab:
            a.text(p[0] + v[0] * 1.05, p[1] + v[1] * 1.05 + 0.08, lab, color=col, fontsize=9)
    a = ax[0]
    a.plot([-0.5, 3], [1, 1], color=GREY, ls=':'); a.plot([2, 2], [-0.6, 2.6], color=GREY, ls=':')
    arr(a, (0, 1), (1.5, 0), BLUE); a.text(-0.4, 1.15, 'F₁ = (3,0) N', color=BLUE, fontsize=9)
    arr(a, (2, -0.6), (0, 1.6), BLUE); a.text(2.1, -0.5, 'F₂ = (0,4) N', color=BLUE, fontsize=9)
    arr(a, (2, 1), (1.5, 2.0), RED, 'F_R = (3,4) N')
    xx = np.linspace(0.4, 3.9, 10); a.plot(xx, (4 * xx - 5) / 3, color=RED, ls='--', lw=0.8)
    a.plot([2], [1], 'o', color=INK); a.text(2.15, 0.7, '(2,1)', fontsize=8)
    a.set_title('lines of action meet: 4x − 3y = 5', fontsize=9)
    a = ax[1]
    a.plot([0, 5], [0, 0], color=INK, lw=4)
    for x, F in [(0, 200), (2, 300), (5, 500)]:
        arr(a, (x, 1.2 * F / 500 + 0.05), (0, -1.2 * F / 500), BLUE)
        a.text(x + 0.1, 1.2 * F / 500 + 0.1, '%d N' % F, fontsize=8, color=BLUE)
    arr(a, (3.1, -0.15), (0, -1.6), RED); a.text(3.2, -1.6, '1000 N at x = 3.1 m', fontsize=8, color=RED)
    a.set_title('parallel loads on a beam', fontsize=9)
    a = ax[2]
    a.plot([0, 0], [-1, 1], color=GREY, ls=':'); a.plot([1.2, 1.2], [-1, 1], color=GREY, ls=':')
    arr(a, (0, -0.8), (0, 1.4), BLUE, 'F'); arr(a, (1.2, 0.8), (0, -1.4), BLUE, '−F')
    a.annotate('', xy=(1.2, -1.1), xytext=(0, -1.1), arrowprops=dict(arrowstyle='<->', color=GREY))
    a.text(0.5, -1.3, 'd', fontsize=10)
    a.add_patch(Arc((0.6, 0), 0.9, 0.9, theta1=20, theta2=320, color=RED, lw=1.5))
    a.text(0.25, 0.65, 'τ = F d', color=RED, fontsize=9)
    a.set_title('a couple: no resultant force', fontsize=9)
    for a in ax:
        a.set_aspect('equal'); a.axis('off')
    ax[0].set_xlim(-0.6, 4.2); ax[0].set_ylim(-0.8, 3.4)
    ax[1].set_xlim(-0.5, 6.5); ax[1].set_ylim(-2.0, 1.8)
    ax[2].set_xlim(-0.8, 2.0); ax[2].set_ylim(-1.5, 1.5)
    f.tight_layout()
    save('RSF-1-resultant')


@fig('RSF-2-moon')
def rsf_moon():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 3.9))
    R = 1.496e11; r = 3.844e8
    th = np.linspace(-0.27, 0.27, 4000)
    wE = 1.0; wM = 365.25 / 29.53
    xE, yE = R * np.cos(th), R * np.sin(th)
    xM, yM = xE + r * np.cos(wM * th), yE + r * np.sin(wM * th)
    a1.plot(yE / 1e9, (xE - R) / 1e9, color=BLUE, lw=1, label='Earth')
    a1.plot(yM / 1e9, (xM - R) / 1e9, color=GREY, lw=1.5, label='Moon')
    a1.set_xlabel('along the orbit (million km)'); a1.set_ylabel('toward the Sun ← (million km) → away')
    a1.legend(fontsize=8); a1.set_title('the Moon around the Sun: never convex', fontsize=9)
    a1.set_aspect('auto')
    lab = ['Sun pull\n5.93 mm/s²', 'Earth pull\n2.72 mm/s²', 'resultant\n3.21 mm/s²']
    vals = [5.93, -2.72, 3.21]; cols = [ORANGE, BLUE, RED]
    a2.barh([2, 1, 0], vals, color=cols, alpha=0.7)
    for y, v, l in zip([2, 1, 0], vals, lab):
        a2.text(v + (0.15 if v > 0 else -0.15), y, l, va='center', ha='left' if v > 0 else 'right', fontsize=8)
    a2.axvline(0, color=INK, lw=0.8); a2.set_xlim(-5, 9); a2.set_yticks([])
    a2.set_xlabel('acceleration of the Moon at full moon (mm/s², + toward the Sun)')
    a2.set_title('two opposite forces: the resultant points sunward', fontsize=9)
    f.tight_layout()
    save('RSF-2-moon')


@fig('RTT-1-leibniz')
def rtt_leibniz():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 4.0))
    t, dt = 1.0, 0.15
    x = np.linspace(0, 2.6, 300)
    a1.plot(x, x * t, color=BLUE, lw=2, label='f(x, t) = x t')
    a1.plot(x, x * (t + dt), color=ORANGE, lw=2, ls='--', label='f(x, t + dt)')
    xx = np.linspace(t, 2 * t, 100)
    a1.fill_between(xx, 0, xx * t, color=BLUE, alpha=0.15)
    a1.fill_between(xx, xx * t, xx * (t + dt), color=GREEN, alpha=0.35, label='∫ ∂f/∂t dx · dt')
    xb = np.linspace(2 * t, 2 * (t + dt), 30)
    a1.fill_between(xb, 0, xb * (t + dt), color=RED, alpha=0.35, label="b′ f(b) dt  (gained)")
    xa = np.linspace(t, t + dt, 30)
    a1.fill_between(xa, 0, xa * t, color=GREY, alpha=0.5, label="a′ f(a) dt  (lost)")
    a1.axvline(t, color=GREY, lw=0.6); a1.axvline(2 * t, color=GREY, lw=0.6)
    a1.text(t - 0.05, -0.25, 'a = t', fontsize=8, ha='right'); a1.text(2 * t + 0.02, -0.25, 'b = 2t', fontsize=8)
    a1.set_xlim(0, 2.6); a1.set_ylim(-0.4, 3.2); a1.set_xlabel('x'); a1.legend(fontsize=7.5, loc='upper left')
    a1.set_title('Leibniz rule: three ways the integral changes', fontsize=9)
    th = np.linspace(0, 2 * np.pi, 300)
    r0 = 1 + 0.15 * np.cos(3 * th); r1 = 1.15 + 0.2 * np.cos(3 * th + 0.3)
    a2.fill(r0 * np.cos(th), r0 * np.sin(th), color=BLUE, alpha=0.15)
    a2.plot(r0 * np.cos(th), r0 * np.sin(th), color=BLUE, lw=2, label='Ω(t)')
    a2.plot(r1 * np.cos(th), r1 * np.sin(th), color=ORANGE, lw=2, ls='--', label='Ω(t + dt)')
    for t0 in np.linspace(0, 2 * np.pi, 13)[:-1]:
        i = int(t0 / (2 * np.pi) * 299)
        p0 = np.array([r0[i] * np.cos(th[i]), r0[i] * np.sin(th[i])]); p1 = np.array([r1[i] * np.cos(th[i]), r1[i] * np.sin(th[i])])
        a2.add_patch(FancyArrowPatch(p0, p0 + 1.6 * (p1 - p0), arrowstyle='->', mutation_scale=9, color=RED))
    a2.text(0, 0, '∫ ∂f/∂t dV', ha='center', fontsize=9, color=BLUE)
    a2.text(0.75, 1.25, 'v_b · n dA', color=RED, fontsize=9)
    a2.set_aspect('equal'); a2.axis('off'); a2.legend(fontsize=8, loc='lower right')
    a2.set_title('3D: the boundary sweeps volume v_b·n dA per unit time', fontsize=9)
    f.tight_layout()
    save('RTT-1-leibniz')


@fig('RTT-2-tank')
def rtt_tank():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 3.9))
    A = 1.0; a = np.pi * 0.005 ** 2; g = 9.81; h0 = 1.0
    for C, col, lab in [(1.0, GREY, 'ideal jet, C = 1'), (0.61, BLUE, 'C = 0.61 (vena contracta)')]:
        T = A / (C * a) * np.sqrt(2 * h0 / g)
        t = np.linspace(0, T, 200)
        a1.plot(t / 3600, (np.sqrt(h0) - C * a / A * np.sqrt(g / 2) * t) ** 2, color=col, lw=2, label='%s: %.1f h' % (lab, T / 3600))
    a1.set_xlabel('time (h)'); a1.set_ylabel('water depth h (m)'); a1.legend(fontsize=8)
    a1.set_title('A dh/dt = −C a √(2gh): tank 1 m², hole 1 cm', fontsize=9)
    a2.add_patch(Rectangle((0, 0), 2, 3, fill=False, ec=INK, lw=2))
    a2.add_patch(Rectangle((0, 0), 2, 2.2, fc=BLUE, alpha=0.25, ec='none'))
    a2.plot([0, 2], [2.2, 2.2], color=BLUE)
    a2.plot([-0.15, 2.15, 2.15, -0.15, -0.15], [-0.15, -0.15, 2.35, 2.35, -0.15], color=RED, ls='--', lw=1)
    a2.text(2.25, 1.2, 'control\nvolume', color=RED, fontsize=8)
    yy = np.linspace(0, -1.6, 50); xx = 1.0 + 0.12 * np.sqrt(-yy + 0.02) * 0
    a2.plot(1.0 - 0.06 + 0 * yy, yy, color=BLUE, lw=1); a2.plot(1.0 + 0.06 + 0 * yy, yy, color=BLUE, lw=1)
    a2.annotate('', xy=(1.0, -1.5), xytext=(1.0, -0.2), arrowprops=dict(arrowstyle='->', color=BLUE))
    a2.text(1.15, -0.9, 'v = √(2gh)\nthrough C·a', fontsize=8, color=BLUE)
    a2.annotate('', xy=(2.5, 2.2), xytext=(2.5, 0), arrowprops=dict(arrowstyle='<->', color=GREY)); a2.text(2.6, 1.0, 'h', fontsize=9)
    a2.set_xlim(-0.5, 3.4); a2.set_ylim(-1.8, 3.3); a2.set_aspect('equal'); a2.axis('off')
    a2.set_title('mass balance on a control volume', fontsize=9)
    f.tight_layout()
    save('RTT-2-tank')


@fig('RMG-1-order')
def rmg_order():
    f, ax = plt.subplots(1, 5, figsize=(11, 3.0))
    titles = ['diamagnet', 'paramagnet', 'ferromagnet', 'ferrimagnet', 'canted\nantiferromagnet']
    rng = np.random.default_rng(3)
    for k, a in enumerate(ax):
        a.set_xlim(-0.5, 3.5); a.set_ylim(-0.6, 2.9); a.set_aspect('equal'); a.axis('off')
        a.set_title(titles[k], fontsize=9)
        for i in range(4):
            for j in range(2):
                x, y = i, 0.3 + 1.3 * j
                if k == 0:
                    a.add_patch(Circle((x, y + 0.3), 0.18, fill=False, ec=GREY))
                    continue
                if k == 1:
                    ang = rng.uniform(0, 2 * np.pi); L = 0.5; col = GREY
                elif k == 2:
                    ang = np.pi / 2; L = 0.6; col = BLUE
                elif k == 3:
                    up = (i + j) % 2 == 0; ang = np.pi / 2 if up else -np.pi / 2; L = 0.7 if up else 0.4; col = BLUE if up else RED
                else:
                    up = (i + j) % 2 == 0; ang = (np.pi / 2 - 0.3) if up else (-np.pi / 2 + 0.3); L = 0.6; col = BLUE if up else RED
                x0, y0 = x - 0.5 * L * np.cos(ang), y + 0.3 - 0.5 * L * np.sin(ang)
                a.add_patch(FancyArrowPatch((x0, y0), (x0 + L * np.cos(ang), y0 + L * np.sin(ang)), arrowstyle='-|>', mutation_scale=10, color=col, lw=1.6))
    ax[0].text(1.5, -0.45, 'no moments; χ < 0', ha='center', fontsize=8)
    ax[1].text(1.5, -0.45, 'random; χ = C/T', ha='center', fontsize=8)
    ax[2].text(1.5, -0.45, 'all parallel (Fe)', ha='center', fontsize=8)
    ax[3].text(1.5, -0.45, 'unequal, opposed (magnetite)', ha='center', fontsize=8)
    ax[4].text(1.5, -0.45, 'small net moment (hematite)', ha='center', fontsize=8)
    f.tight_layout()
    save('RMG-1-order')


@fig('RMG-2-blocking')
def rmg_blocking():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 3.9))
    kB = 1.380649e-23; K = 1.35e4; tau0 = 1e-9
    d = np.linspace(10e-9, 45e-9, 400); V = np.pi / 6 * d ** 3
    for T, col in [(300, BLUE), (500, ORANGE)]:
        tau = tau0 * np.exp(np.minimum(K * V / (kB * T), 700))
        a1.semilogy(d * 1e9, tau, color=col, lw=2, label='T = %d K' % T)
    a1.axhline(100, color=GREY, ls=':'); a1.text(10.5, 200, 'lab measurement (100 s)', fontsize=8)
    a1.axhline(3.156e16, color=RED, ls=':'); a1.text(10.5, 6e16, '1 billion years', fontsize=8, color=RED)
    a1.axvline(24.6, color=GREY, lw=0.6); a1.axvline(32.5, color=RED, lw=0.6)
    a1.set_ylim(1e-9, 1e30); a1.set_xlabel('magnetite grain diameter (nm)'); a1.set_ylabel('Néel relaxation time τ (s)')
    a1.legend(fontsize=8, loc='lower right'); a1.set_title('τ = τ₀ exp(KV / k_BT): superparamagnetic → stable', fontsize=9)
    T = np.linspace(0, 853, 400)
    Ms = np.where(T < 853, (1 - T / 853) ** 0.39, 0)
    a2.plot(T - 273, Ms, color=BLUE, lw=2, label='spontaneous magnetization of magnetite')
    TB = 500
    a2.axvline(TB - 273, color=RED, ls='--'); a2.text(TB - 268, 0.95, 'blocking\ntemperature', color=RED, fontsize=8)
    a2.axvline(580, color=GREY, ls=':'); a2.text(585, 0.35, 'Curie\n580 °C', fontsize=8)
    Tc = np.linspace(20, TB - 273, 100)
    a2.plot(Tc, 0.25 * np.ones_like(Tc), color=ORANGE, lw=3, label='TRM frozen in on cooling'); a2.set_xlim(0, 650)
    a2.set_xlabel('temperature (°C)'); a2.set_ylabel('relative magnetization'); a2.set_ylim(0, 1.1)
    a2.legend(fontsize=8, loc='upper right'); a2.set_title('thermoremanent magnetization', fontsize=9)
    f.tight_layout()
    save('RMG-2-blocking')


@fig('ROT-1-spin')
def rot_spin():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 3.9))
    th = np.linspace(0, 4 * np.pi, 400); deg = np.degrees(th)
    a1.plot(deg, np.cos(th / 2) ** 2, color=BLUE, lw=2, label='P(+z) = cos²(θ/2)')
    a1.plot(deg, np.sin(th / 2) ** 2, color=RED, lw=2, label='P(−z) = sin²(θ/2)')
    a1.plot(deg, np.cos(th / 2), color=GREY, ls='--', label='amplitude ⟨z+|D|z+⟩ = cos(θ/2)')
    for x, l in [(60, '¾'), (90, '½')]:
        a1.plot([x], [np.cos(np.radians(x) / 2) ** 2], 'o', color=BLUE); a1.text(x + 8, np.cos(np.radians(x) / 2) ** 2 + 0.03, l, color=BLUE)
    a1.axvline(360, color=GREY, lw=0.6); a1.text(365, -0.95, '360°: amplitude −1', fontsize=8)
    a1.set_xticks([0, 90, 180, 360, 540, 720]); a1.set_xlabel('rotation angle θ about y (degrees)')
    a1.set_ylim(-1.1, 1.35); a1.legend(fontsize=7.5, loc='upper right', ncol=1)
    a1.set_title('spin ½: D(y, θ) = exp(−iθσ_y/2) acting on |z+⟩', fontsize=9)
    x = np.linspace(-3, 3, 200); X, Y = np.meshgrid(x, x)
    def psi(X, Y):
        return np.exp(-(X - 1.2) ** 2 / 0.6 - Y ** 2 / 0.15)
    a2.contour(X, Y, psi(X, Y), levels=[0.2, 0.5, 0.8], colors=[BLUE])
    phi = np.radians(60)
    Xr = np.cos(phi) * X + np.sin(phi) * Y; Yr = -np.sin(phi) * X + np.cos(phi) * Y
    a2.contour(X, Y, psi(Xr, Yr), levels=[0.2, 0.5, 0.8], colors=[ORANGE])
    a2.add_patch(Arc((0, 0), 2.2, 2.2, theta1=5, theta2=55, color=RED, lw=1.5))
    a2.text(1.05, 0.6, '60°', color=RED, fontsize=9)
    a2.text(1.2, -0.75, 'ψ(r)', color=BLUE, fontsize=9); a2.text(-0.3, 1.9, '(R ψ)(r) = ψ(R⁻¹ r)', color=ORANGE, fontsize=9)
    a2.set_aspect('equal'); a2.set_xlabel('x'); a2.set_ylabel('y')
    a2.set_title('exp(−iφL_z/ħ) rotates a wave packet by φ', fontsize=9)
    f.tight_layout()
    save('ROT-1-spin')


@fig('RSP-1-co')
def rsp_co():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.8, 4.2), gridspec_kw={'width_ratios': [1, 1.4]})
    B = 57.635968; D = 0.0001835
    for J in range(6):
        E = B * J * (J + 1)
        a1.plot([0, 1], [E, E], color=INK, lw=1.5); a1.text(1.05, E, 'J = %d  (%d states)' % (J, 2 * J + 1), va='center', fontsize=8)
    for J in range(5):
        x = 0.15 + 0.15 * J
        a1.annotate('', xy=(x, B * (J + 1) * (J + 2)), xytext=(x, B * J * (J + 1)), arrowprops=dict(arrowstyle='->', color=RED))
        a1.text(x - 0.04, B * J * (J + 1) + B * (J + 1) - 30, '%.0f' % (2 * B * (J + 1)), fontsize=6.5, color=RED, rotation=90, ha='right')
    a1.set_xlim(0, 1.9); a1.axis('off'); a1.set_title('CO energy levels BJ(J+1); arrows: lines in GHz', fontsize=9)
    kT = 1.380649e-23 * 300 / 6.62607015e-34 / 1e9
    Js = np.arange(0, 30)
    nu = 2 * B * (Js + 1) - 4 * D * (Js + 1) ** 3
    pop = (2 * Js + 1) * np.exp(-B * Js * (Js + 1) / kT) * (1 - np.exp(-nu / kT))
    a2.vlines(nu, 0, pop / pop.max(), color=BLUE, lw=2)
    kT10 = 1.380649e-23 * 10 / 6.62607015e-34 / 1e9
    pop10 = (2 * Js + 1) * np.exp(-B * Js * (Js + 1) / kT10) * (1 - np.exp(-nu / kT10))
    a2.vlines(nu + 15, 0, pop10 / pop10.max(), color=ORANGE, lw=2)
    a2.plot([], [], color=BLUE, lw=2, label='300 K'); a2.plot([], [], color=ORANGE, lw=2, label='10 K (interstellar cloud)')
    a2.set_xlabel('frequency (GHz)'); a2.set_ylabel('relative absorption'); a2.set_xlim(0, 3000)
    a2.legend(fontsize=8); a2.set_title('lines every 2B = 115.3 GHz; envelope from (2J+1)e^(−E/kT)', fontsize=9)
    f.tight_layout()
    save('RSP-1-co')


@fig('RSP-2-distortion')
def rsp_distortion():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 3.8))
    B = 57635.968; D = 0.1835
    J = np.arange(0, 40)
    dev = -4 * D * (J + 1) ** 3
    a1.plot(J + 1, dev / 1000, 'o-', color=RED, ms=3)
    a1.set_xlabel('upper level J′'); a1.set_ylabel('shift from rigid rotor (GHz)')
    a1.set_title('centrifugal distortion: −4D(J+1)³', fontsize=9)
    a1.annotate('J = 2←1: −5.9 MHz', xy=(2, -0.0059), xytext=(8, -20), fontsize=8, arrowprops=dict(arrowstyle='->', color=GREY))
    T = np.array([10, 30, 100, 300, 1000])
    kTcm = 0.695 * T
    jmax = np.sqrt(kTcm / (2 * 1.9225)) - 0.5
    TT = np.linspace(5, 1200, 300)
    a2.plot(TT, np.sqrt(0.695 * TT / (2 * 1.9225)) - 0.5, color=BLUE, lw=2)
    a2.plot(T, jmax, 'o', color=BLUE)
    for t, j in zip(T, jmax):
        a2.text(t, j + 0.6, '%.1f' % j, fontsize=7, ha='center')
    a2.set_xscale('log'); a2.set_xlabel('temperature (K)'); a2.set_ylabel('most populated J')
    a2.set_title('J_max = √(kT / 2hcB) − ½ for CO', fontsize=9)
    f.tight_layout()
    save('RSP-2-distortion')


@fig('RYD-1-levels')
def ryd_levels():
    f, ax = plt.subplots(figsize=(9.6, 4.6))
    Ry = 13.598
    for n in range(1, 8):
        E = -Ry / n ** 2
        ax.plot([0, 10], [E, E], color=INK, lw=1)
        if n <= 4:
            ax.text(10.15, E, 'n = %d   %.2f eV' % (n, E), va='center', fontsize=7)
    ax.plot([0, 10], [0, 0], color=GREY, ls='--', lw=1)
    ax.text(10.15, 0.35, 'n → ∞ (ionization)', fontsize=7, color=GREY)
    RH = 10967758.34
    def lam(n1, n2):
        return 1e9 / (RH * (1 / n1 ** 2 - 1 / n2 ** 2))
    series = [(1, [2, 3, 4], 0.5, BLUE, 'Lyman (UV)'), (2, [3, 4, 5, 6], 3.9, RED, 'Balmer (visible)'), (3, [4, 5, 6], 7.4, GREEN, 'Paschen (IR)')]
    for n1, ups, x0, col, name in series:
        for i, n2 in enumerate(ups):
            x = x0 + 0.8 * i
            ax.add_patch(FancyArrowPatch((x, -Ry / n2 ** 2), (x, -Ry / n1 ** 2), arrowstyle='-|>', mutation_scale=9, color=col, lw=1.3))
            ax.text(x - 0.08, -Ry / n1 ** 2 - 0.15, '%.0f' % lam(n1, n2), fontsize=6.5, color=col, ha='right', va='top')
        ax.text(x0, -Ry / n1 ** 2 - 1.0, name, fontsize=8, color=col)
    ax.set_xlim(-0.3, 12.6); ax.set_ylim(-15, 1.2)
    ax.set_xticks([]); ax.set_ylabel('energy (eV)')
    ax.set_title('hydrogen: E_n = −hcR_H / n²; arrows labelled with vacuum wavelength in nm', fontsize=9)
    for sp in ['top', 'right', 'bottom']:
        ax.spines[sp].set_visible(False)
    f.tight_layout()
    save('RYD-1-levels')


@fig('RYD-2-reduced')
def ryd_reduced():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 3.9))
    M = np.logspace(-0.3, 5, 300)
    a1.plot(M, 1 / (1 + 1 / M), color=BLUE, lw=2)
    pts = [('positronium', 1.0), ('muonium', 206.77), ('H', 1836.15), ('D', 3670.48), ('T', 5496.92)]
    for name, m in pts:
        y = 1 / (1 + 1 / m)
        a1.plot(m, y, 'o', color=RED, ms=5)
        a1.text(m * 1.15, y - 0.045 if name != 'positronium' else y + 0.02, name, fontsize=7.5)
    a1.set_xscale('log'); a1.set_xlabel('nuclear mass M / m_e'); a1.set_ylabel('R_M / R∞ = 1/(1 + m_e/M)')
    a1.set_title('reduced-mass correction', fontsize=9)
    a1.axhline(1, color=GREY, ls=':', lw=1)
    labels = ['Bohr\n(reduced mass)', '+ Dirac\nfine structure', '+ Lamb\nshift', 'measured']
    vals = [-22.990, -22.990 + 30.094, -22.990 + 30.094 - 7.127, 0]
    cols = [GREY, ORANGE, GREEN, BLUE]
    a2.bar(range(4), vals, color=cols)
    for i, v in enumerate(vals):
        a2.text(i, v + (0.8 if v >= 0 else -2.2), '%+.2f' % v, ha='center', fontsize=8)
    a2.axhline(0, color=INK, lw=0.8)
    a2.set_xticks(range(4)); a2.set_xticklabels(labels, fontsize=7.5)
    a2.set_ylabel('prediction − measurement (GHz)')
    a2.set_title('hydrogen 1S–2S: 2 466 061.413 GHz', fontsize=9)
    a2.set_ylim(-27, 10)
    f.tight_layout()
    save('RYD-2-reduced')


if __name__ == '__main__':
    pref = sys.argv[1] if len(sys.argv) > 1 else ''
    for k, f in FIGS.items():
        if k.startswith(pref):
            f()
            print('drew', k)
