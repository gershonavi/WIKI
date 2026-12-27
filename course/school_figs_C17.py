# P vs NP course, unit 17: space


@cfig('C17-a')
def _():
    ax = cx_ax(6.8, 3.8, (-6.2, 6.2), (-3.4, 3.5))
    for w, h, y, c, t in [(12, 6.4, 0, GR, 'EXP'), (10.2, 5.3, -.25, '#8250df', 'PSPACE = NPSPACE'), (7.6, 3.9, -.55, GIVEN, 'NP'), (5.6, 2.8, -.85, AUX, 'P'), (3.8, 1.75, -1.15, KEY, 'NL = coNL'), (1.9, .75, -1.45, GOAL, 'L')]:
        ax.add_patch(_El_c((0, y), w, h, fc=c, alpha=.09, ec='none')); ax.add_patch(_El_c((0, y), w, h, fc='none', ec=c, lw=1.6)); ax.text(0, y + h / 2 - (.42 if h > 1 else .37), t, ha='center', va='center', fontsize=11 if h > 1 else 10, color=c if c != GR else '#57606a')


@cfig('C17-b')
def _():
    ax = cx_ax(7.2, 3.2, (-.4, 14.4), (-.6, 4.6))
    def rec(x0, x1, y, k, on):
        ax.plot([x0, x1], [y, y], color=GOAL if on else GR, lw=3 if on else 1.6, solid_capstyle='round'); ax.plot([x0, x1], [y, y], '|', color=INK, ms=9)
        if k == 0: return
        m = (x0 + x1) / 2; ax.plot([m, m], [y, y - 1.15], color=GR, lw=.9, ls=':')
        rec(x0, m, y - 1.2, k - 1, on); rec(m, x1, y - 1.2, k - 1, False)
    rec(0, 14, 4.1, 3, True)
    for i, t in enumerate(('8', '4', '2', '1')): ax.text(-.35, 4.1 - i * 1.2, t, ha='right', va='center', fontsize=11)
    ax.text(0, 4.35, r'$u$', ha='center', fontsize=13); ax.text(14, 4.35, r'$v$', ha='center', fontsize=13); ax.text(7, 4.35, r'$m$', ha='center', fontsize=13)


@cfig('C17-c')
def _():
    ax = cx_ax(7.2, 3.7, (-.6, 14.6), (-.9, 5.0))
    f_ = lambda x, y, z: (x or y) and ((not x) or z) and ((not y) or (not z))
    def rec(d, x0, x1, bits, par):
        x, y = (x0 + x1) / 2, 4.5 - d * 1.35
        if d == 3: v = f_(*bits)
        else:
            a = rec(d + 1, x0, x, bits + [False], (x, y)); b = rec(d + 1, x, x1, bits + [True], (x, y)); v = (a and b) if d == 1 else (a or b)
        if par: ax.plot([par[0], x], [par[1], y], color=GR, lw=1.3, zorder=1)
        ax.add_patch(_Ci_c((x, y), .36, fc='#dff3e4' if v else '#ffe3e3', ec=INK, lw=1.2, zorder=3)); ax.text(x, y, '1' if v else '0', ha='center', va='center', fontsize=11, zorder=4)
        if d == 3: ax.text(x, y - .65, ''.join(str(int(b)) for b in bits), ha='center', fontsize=9)
        return v
    rec(0, 0, 14, [], None)
    for d, t in enumerate((r'$\exists x$', r'$\forall y$', r'$\exists z$')): ax.text(-.4, 4.5 - d * 1.35, t, fontsize=14, ha='center', va='center')


@cfig('C17-d')
def _():
    ax = cx_ax(6.8, 2.9, (-.6, 11.4), (-.6, 3.6), eq=True)
    p = {'s': (0, 1.5), 'a': (2, 2.7), 'b': (2, .3), 'c': (4.2, 2.7), 'd': (4.2, .3), 'e': (6.4, 1.5), 't': (9.2, 2.6), 'g': (9.2, .4)}
    E = [('s', 'a'), ('s', 'b'), ('a', 'c'), ('b', 'c'), ('b', 'd'), ('c', 'e'), ('t', 'e'), ('t', 'g'), ('g', 'e')]
    col = {'s': '#ffd8b5', 'a': '#dff3e4', 'b': '#dff3e4', 'c': '#d6e6ff', 'd': '#d6e6ff', 'e': '#ead9ff'}
    cx_graph(ax, p, E, cols=col, directed=True, r=.32, fs=12, ec={e: INK for e in E}, lw=.6)
