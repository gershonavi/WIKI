# P vs NP course, background 2: propositional logic


@cfig('CR02-a')
def _():
    ax = cx_ax(7.4, 2.9, (-.05, 9.3), (-3.1, 0.6))
    heads = ['p', 'q', r'$\neg p$', r'$p\wedge q$', r'$p\vee q$', r'$p\;\oplus\;\;q$', r'$p\to q$', r'$p\leftrightarrow q$']
    rows = [heads]
    for p in (0, 1):
        for q in (0, 1):
            rows.append([str(v) for v in (p, q, 1 - p, p & q, p | q, p ^ q, (1 - p) | q, int(p == q))])
    cols = {(i, j): '#dff3e4' for i in range(1, 5) for j in range(2, 8) if rows[i][j] == '1'}
    cx_table(ax, rows, 0, 0.3, h=0.62, cols=cols, fs=12, widths=[.8, .8, 1.1, 1.3, 1.3, 1.3, 1.3, 1.3])


@cfig('CR02-b')
def _():
    ax = cx_ax(6.6, 3.5, (0, 9), (0, 5))
    pos = {'and': (4.5, 4.4), 'or': (2.2, 3.0), 'not': (6.8, 3.0), 'x': (1.1, 1.5), 'y': (3.3, 1.5), 'and2': (6.8, 1.6), 'x2': (5.7, .4), 'z': (7.9, .4)}
    val = {'and': 1, 'or': 1, 'not': 1, 'x': 1, 'y': 0, 'and2': 0, 'x2': 1, 'z': 0}
    lab = {'and': r'$\wedge$', 'or': r'$\vee$', 'not': r'$\neg$', 'x': r'$x$', 'y': r'$y$', 'and2': r'$\wedge$', 'x2': r'$x$', 'z': r'$z$'}
    for a, b in [('and', 'or'), ('and', 'not'), ('or', 'x'), ('or', 'y'), ('not', 'and2'), ('and2', 'x2'), ('and2', 'z')]:
        ax.plot([pos[a][0], pos[b][0]], [pos[a][1], pos[b][1]], color=GR, lw=1.5, zorder=1)
    for k, (x, y) in pos.items():
        ax.add_patch(_Ci_c((x, y), .34, fc='#dff3e4' if val[k] else '#ffe3e3', ec=INK, lw=1.3, zorder=3))
        ax.text(x, y, lab[k], ha='center', va='center', fontsize=14, zorder=4)
        ax.text(x + .5, y + .12, str(val[k]), fontsize=12, color=AUX if val[k] else GOAL, fontweight='bold', zorder=4)
    ax.set_aspect('equal')


@cfig('CR02-c')
def _():
    ax = cx_ax(7.4, 3.9, (0, 16.4), (-1.2, 7.6), eq=True)
    names = {0: '0', 1: 'NOR', 2: r'$\overline{a} b$', 3: r'$\overline{a}$', 4: r'$a\overline{b}$', 5: r'$\overline{b}$', 6: 'XOR', 7: 'NAND', 8: 'AND', 9: 'XNOR', 10: 'b', 11: r'$a\to b$', 12: 'a', 13: r'$b\to a$', 14: 'OR', 15: '1'}
    for f_ in range(16):
        i, j = f_ // 8, f_ % 8
        x, y = j * 2.05, 4.2 - i * 4.1
        for a in (0, 1):
            for b in (0, 1):
                v = f_ >> (2 * a + b) & 1
                ax.add_patch(_Re_c((x + b * .8, y + (1 - a) * .8), .8, .8, fc=GIVEN if v else 'white', ec=INK, lw=1, alpha=1 if not v else .75))
        ax.text(x + .8, y + 2.05, names[f_], ha='center', fontsize=9.5)


@cfig('CR02-d')
def _():
    ax = cx_ax(7.0, 3.1, (-.6, 9.4), (-.7, 3.6), eq=True)
    for ox, fn, t in ((0, lambda v: sum(v) >= 2, 'MAJ'), (5.4, lambda v: sum(v) % 2 == 1, 'PARITY')):
        P3 = {v: (ox + v[0] * 2 + v[1] * .85, v[2] * 2 + v[1] * .7) for v in [(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1)]}
        for u in P3:
            for w in P3:
                if u < w and sum(p != q for p, q in zip(u, w)) == 1:
                    ax.plot([P3[u][0], P3[w][0]], [P3[u][1], P3[w][1]], color=GR, lw=1.3, zorder=1)
        for v, (x, y) in P3.items():
            on = fn(v)
            ax.add_patch(_Ci_c((x, y), .16, fc=GIVEN if on else 'white', ec=INK, lw=1.3, zorder=3))
            ax.text(x + .2, y + .2, ''.join(map(str, v)), fontsize=9)
        ax.text(ox + 1.4, 3.2, t, ha='center', fontsize=11)
