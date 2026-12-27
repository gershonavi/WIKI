# P vs NP course: shared drawing helpers (no figures here)
from matplotlib.patches import FancyBboxPatch as _Bx_c, Rectangle as _Re_c, Circle as _Ci_c, Ellipse as _El_c


def cx_ax(w, h, xl, yl, eq=False):
    f, ax = plt.subplots(figsize=(w, h))
    ax.set_xlim(*xl); ax.set_ylim(*yl); ax.axis('off')
    if eq:
        ax.set_aspect('equal')
    return ax


def cx_box(ax, x, y, w, h, t, c=GIVEN, fs=10, a=0.14, tc=None, lw=1.4):
    """rounded box centred at (x, y)"""
    ax.add_patch(_Bx_c((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.02,rounding_size=0.08', fc=c, alpha=a, ec='none', zorder=2))
    ax.add_patch(_Bx_c((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.02,rounding_size=0.08', fc='none', ec=c, lw=lw, zorder=3))
    ax.text(x, y, t, ha='center', va='center', fontsize=fs, color=tc or INK, zorder=4)


def cx_arr(ax, a, b, c=INK, lw=1.5, rad=0.0, sh=0, ls='-', t=None, off=(0, 0), fs=9.5, both=False):
    ax.annotate('', xy=b, xytext=a, zorder=2,
                arrowprops=dict(arrowstyle='<|-|>' if both else '-|>', color=c, lw=lw, ls=ls, shrinkA=sh, shrinkB=sh,
                                connectionstyle=f'arc3,rad={rad}'))
    if t:
        ax.text((a[0] + b[0]) / 2 + off[0], (a[1] + b[1]) / 2 + off[1], t, ha='center', va='center', fontsize=fs, color=c, zorder=5)


def cx_graph(ax, pos, edges, cols=None, labels=None, ec=None, r=0.2, fs=10.5, directed=False, lw=1.6, elab=None):
    """pos: name -> (x, y); edges: pairs; cols: name -> fill; ec: edge -> colour"""
    cols, labels, ec, elab = cols or {}, labels or {}, ec or {}, elab or {}
    for e in edges:
        a, b = np.array(pos[e[0]], float), np.array(pos[e[1]], float)
        c = ec.get(e, ec.get((e[1], e[0]) if not directed else None, GR))
        w = lw + (1.0 if c != GR else 0)
        if directed:
            d = (b - a) / np.linalg.norm(b - a)
            rad = 0.18 if (e[1], e[0]) in edges else 0
            cx_arr(ax, tuple(a + d * r), tuple(b - d * r), c=c, lw=w, rad=rad)
        else:
            ax.plot([a[0], b[0]], [a[1], b[1]], color=c, lw=w, zorder=1)
        if e in elab:
            m = (a + b) / 2
            ax.text(m[0], m[1], elab[e], fontsize=9, ha='center', va='center', color=INK, bbox=dict(fc='white', ec='none', pad=1), zorder=3)
    for n, p in pos.items():
        fc = cols.get(n, 'white')
        ax.add_patch(_Ci_c(p, r, fc=fc, ec=INK, lw=1.4, zorder=4))
        ax.text(p[0], p[1], labels.get(n, str(n)), ha='center', va='center', fontsize=fs, zorder=5,
                color='white' if fc in (GIVEN, GOAL, AUX, KEY, INK) else INK)


def cx_table(ax, rows, x0=0, y0=0, w=1.0, h=0.5, cols=None, fs=10, widths=None, head=True):
    """rows of strings, first row at the top; cols: (row, col) -> fill colour"""
    cols = cols or {}
    widths = widths or [w] * len(rows[0])
    for i, row in enumerate(rows):
        x = x0
        for j, t in enumerate(row):
            fc = cols.get((i, j), '#eef2f6' if head and i == 0 else 'white')
            ax.add_patch(_Re_c((x, y0 - (i + 1) * h), widths[j], h, fc=fc, ec='#c9d1d9', lw=0.9))
            ax.text(x + widths[j] / 2, y0 - (i + 0.5) * h, t, ha='center', va='center', fontsize=fs, color=INK)
            x += widths[j]


def cx_tape(ax, s, x0=0, y=0, head=None, state=None, w=0.6, fs=12, cols=None):
    cols = cols or {}
    for i, c in enumerate(s):
        ax.add_patch(_Re_c((x0 + i * w, y), w, w, fc=cols.get(i, 'white'), ec=INK, lw=1.1))
        ax.text(x0 + (i + 0.5) * w, y + w / 2, c, ha='center', va='center', fontsize=fs)
    if head is not None:
        x = x0 + (head + 0.5) * w
        cx_arr(ax, (x, y + w + 0.45), (x, y + w + 0.02), c=GOAL, lw=1.8)
        if state:
            ax.text(x, y + w + 0.6, state, ha='center', va='center', fontsize=fs - 1, color=GOAL)


def cfig(key):
    """like @fig, but mixed Hebrew/Latin labels are wrapped in an explicit right-to-left embedding,
    so that browsers order them as Hebrew text"""
    import re as _re_c
    import matplotlib.text as _mt_c

    def deco(f):
        def g():
            f()
            for t in plt.gcf().findobj(_mt_c.Text):
                s = t.get_text()
                if '$' not in s and _re_c.search('[\u0590-\u05FF]', s) and _re_c.search('[^\u0590-\u05FF ]', s) and s[0] != '\u202b':
                    s = _re_c.sub(r'(\d)-(SAT|CNF)', '\u200e\\1-\\2', s)
                    t.set_text('\u202b' + s + '\u202c')
        FIGS[key] = g
        return f
    return deco
