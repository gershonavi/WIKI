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


if __name__ == '__main__':
    pref = sys.argv[1] if len(sys.argv) > 1 else ''
    for k, f in FIGS.items():
        if k.startswith(pref):
            f()
            print('drew', k)
