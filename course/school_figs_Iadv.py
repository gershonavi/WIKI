# Shared drawing helpers for bioinformatics units 31-42 (names suffixed _av to stay unique)
from matplotlib.patches import FancyBboxPatch as _Bx_av, Circle as _Ci_av, Rectangle as _Re_av
from matplotlib.patches import FancyArrow as _Ar_av, Polygon as _Po_av


def bx_av(ax, x, y, w, h, label, c=GIVEN, fs=8.5, alpha=0.16, tc=None):
    ax.add_patch(_Bx_av((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=alpha, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=(tc or INK))


def ar_av(ax, x1, y1, x2, y2, c=GR, lw=1.2, ls='-'):
    ax.annotate('', xy=(x2, y2), xytext=(x1, y1),
                arrowprops=dict(arrowstyle='-|>', color=c, lw=lw, ls=ls,
                                shrinkA=2, shrinkB=2))


def flow_av(ax, items, y=2.0, x0=1.1, dx=2.3, w=1.9, h=0.95, fs=8.2):
    """items: list of (label, colour). Draws a left-to-right pipeline with arrows."""
    xs = [x0 + i * dx for i in range(len(items))]
    for (lab, c), x in zip(items, xs):
        bx_av(ax, x, y, w, h, lab, c, fs)
    for a, b in zip(xs, xs[1:]):
        ar_av(ax, a + w / 2 + 0.05, y, b - w / 2 - 0.05, y)
    return xs


def note_av(ax, x, y, text, c=INK, fs=8.3, ha='center'):
    ax.text(x, y, text, ha=ha, va='center', fontsize=fs, color=c)


def net_av(ax, pos, edges, hot=(), c=GIVEN, hotc=GOAL, r=0.26, directed=False, lab=True):
    for e in edges:
        a, b = e[0], e[1]
        col = e[2] if len(e) > 2 else GR
        if directed:
            ar_av(ax, pos[a][0], pos[a][1], pos[b][0], pos[b][1], col, 1.2)
        else:
            ax.plot([pos[a][0], pos[b][0]], [pos[a][1], pos[b][1]], color=col, lw=1.1, zorder=1)
    for k, (x, y) in pos.items():
        col = hotc if k in hot else c
        ax.add_patch(_Ci_av((x, y), r, fc=col, alpha=(0.6 if k in hot else 0.25),
                            ec=col, lw=1.2, zorder=3))
        if lab:
            ax.text(x, y, str(k), ha='center', va='center', fontsize=7.5, color=INK, zorder=4)


def track_av(ax, y, segs, h=0.42, lw=1.0):
    """segs: list of (x0, x1, colour, label-or-None) drawn as a genomic track."""
    for s in segs:
        x0, x1, c = s[0], s[1], s[2]
        ax.add_patch(_Re_av((x0, y - h / 2), x1 - x0, h, fc=c, alpha=0.55, ec=c, lw=lw))
        if len(s) > 3 and s[3]:
            ax.text((x0 + x1) / 2, y, s[3], ha='center', va='center', fontsize=7.5, color=INK)


def arrowgene_av(ax, x0, x1, y, c=GIVEN, h=0.34, label=None, fs=7.5):
    """A gene drawn as an arrow; x1<x0 means minus strand."""
    d = 1 if x1 > x0 else -1
    tip = 0.22 * abs(x1 - x0)
    pts = [(x0, y - h / 2), (x1 - d * tip, y - h / 2), (x1, y),
           (x1 - d * tip, y + h / 2), (x0, y + h / 2)]
    ax.add_patch(_Po_av(pts, closed=True, fc=c, alpha=0.5, ec=c, lw=1.1))
    if label:
        ax.text((x0 + x1) / 2, y, label, ha='center', va='center', fontsize=fs, color=INK)


def ladder_av(ax, x, ytop, ybot, rows, c=GIVEN, fs=8.0, w=3.0):
    """A vertical list of labelled rows inside one rounded frame."""
    n = len(rows)
    ax.add_patch(_Bx_av((x - w / 2, ybot), w, ytop - ybot, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.08, ec=c, lw=1.1))
    for i, r in enumerate(rows):
        yy = ytop - (i + 0.5) * (ytop - ybot) / n
        ax.text(x, yy, r, ha='center', va='center', fontsize=fs, color=INK)
