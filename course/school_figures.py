"""Figures for the high-school courses (grades 9-12) and the plane-geometry course.

    python3 course/school_figures.py            # draw everything into course/img/
    python3 course/school_figures.py G05        # only figures whose key starts with G05

Colour code used in every geometry figure:
    blue  (GIVEN)  - what is given
    red   (GOAL)   - what has to be proved
    green (AUX)    - auxiliary construction (dashed)
    orange (KEY)   - the step the proof turns on
Labels are Latin letters / math, so they render the same everywhere; the Hebrew caption is in the lesson.
"""
import os, sys, math
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'img')
os.makedirs(OUT, exist_ok=True)
plt.rcParams.update({'svg.fonttype': 'none', 'font.size': 11, 'axes.spines.top': False,
                     'axes.spines.right': False, 'mathtext.fontset': 'stix'})
GIVEN, GOAL, AUX, KEY, INK, GR = '#1f6feb', '#d1242f', '#1a7f37', '#e16f24', '#24292f', '#9a9a9a'
FIGS = {}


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


# ------------------------------------------------------------------ geometry helpers
def P(x, y):
    return np.array([x, y], float)


def canvas(w=4.6, h=3.2):
    f, ax = plt.subplots(figsize=(w, h))
    ax.set_aspect('equal')
    ax.axis('off')
    return ax


def seg(ax, A, B, c=INK, lw=1.8, ls='-', z=2):
    ax.plot([A[0], B[0]], [A[1], B[1]], color=c, lw=lw, ls=ls, zorder=z, solid_capstyle='round')


def line(ax, A, B, t0=-0.3, t1=1.3, **kw):
    seg(ax, A + t0 * (B - A), A + t1 * (B - A), **kw)


def poly(ax, pts, c=INK, lw=1.8, fill=None, alpha=0.12, ls='-'):
    pts = [np.asarray(p) for p in pts]
    for i in range(len(pts)):
        seg(ax, pts[i], pts[(i + 1) % len(pts)], c=c, lw=lw, ls=ls)
    if fill:
        ax.fill([p[0] for p in pts], [p[1] for p in pts], color=fill, alpha=alpha, zorder=1, lw=0)


def deg(s):
    return s.replace('°', r'^{\circ}') if s and '$' in s else s


def lab(ax, p, s, d=(0, 0), c=INK, size=12):
    s = deg(s)
    ax.annotate(s, p, xytext=d, textcoords='offset points', ha='center', va='center',
                color=c, fontsize=size, zorder=5)


def dot(ax, p, c=INK, s=18):
    ax.scatter([p[0]], [p[1]], s=s, color=c, zorder=4)


def pts(ax, **named):
    """pts(ax, A=(A, (dx,dy)), ...) : dot + label for each point"""
    for name, (p, d) in named.items():
        dot(ax, p)
        lab(ax, p, f'${name}$', d)


def ang(V, A):
    d = A - V
    return math.degrees(math.atan2(d[1], d[0]))


def arc(ax, V, A, B, r=0.35, c=GIVEN, n=1, fill=True, text=None, tr=None, size=10):
    """mark angle AVB (counter-clockwise from VA to VB); n = number of arcs"""
    a1, a2 = ang(V, A), ang(V, B)
    if a2 < a1:
        a2 += 360
    if a2 - a1 > 180:
        a1, a2 = a2, a1 + 360
    th = np.radians(np.linspace(a1, a2, 40))
    if fill:
        ax.fill(np.r_[V[0], V[0] + r * np.cos(th)], np.r_[V[1], V[1] + r * np.sin(th)], color=c, alpha=0.18, lw=0, zorder=1)
    for k in range(n):
        rr = r * (1 - 0.16 * k)
        ax.plot(V[0] + rr * np.cos(th), V[1] + rr * np.sin(th), color=c, lw=1.4, zorder=3)
    if text:
        text = deg(text)
        m = np.radians((a1 + a2) / 2)
        rt = tr or r * 1.75
        ax.text(V[0] + rt * math.cos(m), V[1] + rt * math.sin(m), text, color=c, fontsize=size,
                ha='center', va='center', zorder=5)


def right(ax, V, A, B, s=0.22, c=INK):
    u = (A - V) / np.linalg.norm(A - V) * s
    w = (B - V) / np.linalg.norm(B - V) * s
    ax.plot([V[0] + u[0], V[0] + u[0] + w[0], V[0] + w[0]], [V[1] + u[1], V[1] + u[1] + w[1], V[1] + w[1]],
            color=c, lw=1.2, zorder=3)


def ticks(ax, A, B, n=1, c=GIVEN, s=0.13):
    M = (A + B) / 2
    d = (B - A) / np.linalg.norm(B - A)
    nrm = np.array([-d[1], d[0]])
    for k in range(n):
        C = M + d * (k - (n - 1) / 2) * 0.09
        seg(ax, C - nrm * s, C + nrm * s, c=c, lw=1.5, z=4)


def arrows(ax, A, B, n=1, c=INK):
    """parallel marks (small arrowheads) on segment AB"""
    M = (A + B) / 2
    d = (B - A) / np.linalg.norm(B - A)
    for k in range(n):
        C = M + d * (k - (n - 1) / 2) * 0.13
        ax.annotate('', C + d * 0.07, C - d * 0.07, arrowprops=dict(arrowstyle='->', color=c, lw=1.4), zorder=4)


def circ(ax, O, r, c=INK, lw=1.6, ls='-'):
    th = np.linspace(0, 2 * np.pi, 300)
    ax.plot(O[0] + r * np.cos(th), O[1] + r * np.sin(th), color=c, lw=lw, ls=ls, zorder=2)


def foot(P_, A, B):
    d = B - A
    return A + np.dot(P_ - A, d) / np.dot(d, d) * d


def inter(A, B, C, D):
    """intersection of lines AB and CD"""
    M = np.array([B - A, C - D]).T
    t = np.linalg.solve(M, C - A)
    return A + t[0] * (B - A)


def onc(O, r, deg):
    return O + r * np.array([math.cos(math.radians(deg)), math.sin(math.radians(deg))])


# ------------------------------------------------------------------ function-plot helpers
def axes(xr, yr, w=5.2, h=3.4, grid=True):
    f, ax = plt.subplots(figsize=(w, h))
    ax.set_xlim(*xr)
    ax.set_ylim(*yr)
    ax.spines['left'].set_position('zero')
    ax.spines['bottom'].set_position('zero')
    ax.spines['left'].set_color(GR)
    ax.spines['bottom'].set_color(GR)
    if grid:
        ax.grid(True, color='#eeeeee', lw=0.8, zorder=0)
    ax.tick_params(labelsize=9, colors='#57606a')
    ax.plot(1, 0, '>', color=GR, transform=ax.get_yaxis_transform(), clip_on=False, ms=5)
    ax.plot(0, 1, '^', color=GR, transform=ax.get_xaxis_transform(), clip_on=False, ms=5)
    return ax


def curve(ax, f, x0, x1, c=GIVEN, lw=2.2, label=None, n=600, **kw):
    x = np.linspace(x0, x1, n)
    with np.errstate(all='ignore'):
        y = f(x)
    ax.plot(x, y, color=c, lw=lw, label=label, zorder=3, **kw)


def mark(ax, x, y, s=None, c=GOAL, d=(6, 8), size=10):
    ax.scatter([x], [y], s=28, color=c, zorder=5)
    if s:
        ax.annotate(s, (x, y), xytext=d, textcoords='offset points', color=c, fontsize=size, zorder=5)


# ------------------------------------------------------------------ figures are defined in school_figs_*.py
_here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, _here)
for _f in sorted(os.listdir(_here)):
    if _f.startswith('school_figs_') and _f.endswith('.py'):
        exec(open(os.path.join(_here, _f), encoding='utf-8').read())

if __name__ == '__main__':
    pref = sys.argv[1] if len(sys.argv) > 1 else ''
    n = 0
    for k, f in FIGS.items():
        if k.startswith(pref):
            f()
            save(k)
            n += 1
    print(f'{n} figures')
