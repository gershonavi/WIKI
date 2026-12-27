# P vs NP course, unit 5: SAT, CNF, Tseitin


@cfig('C05-a')
def _():
    ax = cx_ax(7.0, 3.9, (-1.5, 9.4), (-4.4, 1.0))
    C = [(r'$C_1=x_1\vee x_2$', lambda a, b, c, d: a or b, '#d6e6ff'), (r'$C_2=\overline{x}_1\vee x_3$', lambda a, b, c, d: (not a) or c, '#ffd8b5'),
         (r'$C_3=\overline{x}_2\vee\overline{x}_3$', lambda a, b, c, d: (not b) or (not c), '#ead9ff'), (r'$C_4=\overline{x}_3\vee x_4$', lambda a, b, c, d: (not c) or d, '#ffe3e3')]
    O = [(0, 0), (0, 1), (1, 1), (1, 0)]
    ax.text(-.75, .35, r'$x_1x_2$', ha='center', fontsize=10); ax.text(2, .75, r'$x_3x_4$', ha='center', fontsize=10)
    for i, (a, b) in enumerate(O):
        ax.text(-.4, -i - .5, f'{a}{b}', ha='center', va='center', fontsize=11); ax.text(i + .5, .25, f'{a}{b}', ha='center', va='center', fontsize=11)
        for j, (c, d) in enumerate(O):
            bad = [k for k, (_n, f_, _c) in enumerate(C) if not f_(a, b, c, d)]
            fc = C[bad[0]][2] if bad else 'white'
            ax.add_patch(_Re_c((j, -i - 1), 1, 1, fc=fc, ec=INK if bad else AUX, lw=.9 if bad else 2.8, zorder=2 if bad else 4))
            ax.text(j + .5, -i - .5, ','.join(str(k + 1) for k in bad) if bad else f'{a}{b}{c}{d}', ha='center', va='center', fontsize=11 if not bad else 10, color=AUX if not bad else INK, fontweight='bold' if not bad else 'normal', zorder=5)
    for k, (nm, _f, c) in enumerate(C):
        ax.add_patch(_Re_c((5.0, -.75 - k * .85), .6, .5, fc=c, ec=INK, lw=.9)); ax.text(5.85, -.5 - k * .85, nm, fontsize=12.5, va='center')


@cfig('C05-b')
def _():
    ax = cx_ax(6.8, 3.0, (-.6, 10.2), (-.5, 4.1))
    for y, t in ((3.4, 'x'), (2.0, 'y'), (.4, 'z')): ax.text(-.2, y, t, fontsize=14, ha='center', va='center')
    def g(x, y, t, n): cx_box(ax, x, y, 1.3, .9, t, c=GIVEN, fs=11); ax.text(x + (.85 if n != r'$g_3$' else .55), y + (.32 if n != r'$g_3$' else -.62), n, fontsize=12.5, color=GOAL)
    g(3, 2.9, 'OR', r'$g_1$'); g(3, .7, 'AND', r'$g_2$'); g(5.6, .7, 'NOT', r'$g_3$'); g(8.2, 1.9, 'AND', r'$g_4$')
    for a, b in [((0, 3.4), (2.3, 3.1)), ((0, 2.0), (2.3, 2.7)), ((0, 3.3), (2.3, .95)), ((0, .4), (2.3, .55)), ((3.7, .7), (4.9, .7)), ((6.3, .7), (7.5, 1.7)), ((3.7, 2.9), (7.5, 2.1)), ((8.9, 1.9), (10.1, 1.9))]:
        cx_arr(ax, a, b, lw=1.4)


@cfig('C05-c')
def _():
    f, ax = plt.subplots(figsize=(5.8, 3.0))
    n = np.arange(1, 21)
    ax.semilogy(n, 2.0 ** n, 'o-', color=GOAL, ms=4, label='פילוג: הכפלה של סוגריים'); ax.semilogy(n, 3 * n + (3 * (n - 1)) + 1, 's-', color=AUX, ms=4, label='צייטין')
    ax.set_xlabel('n', fontsize=10); ax.set_ylabel('מספר הפסוקיות', fontsize=10); ax.legend(frameon=False, fontsize=10); ax.set_xticks([1, 5, 10, 15, 20]); ax.tick_params(labelsize=9)


@cfig('C05-d')
def _():
    ax = cx_ax(6.4, 2.8, (-.6, 10.6), (-.6, 3.3), eq=True)
    P0 = {1: (0, 2.6), 2: (2.6, 2.6), 3: (2.6, 0), 4: (0, 0)}
    E = [(1, 2), (2, 3), (3, 4), (1, 4), (1, 3)]
    c = {1: GIVEN, 3: AUX, 2: KEY, 4: KEY}
    cx_graph(ax, P0, E, cols=c, r=.3, fs=12)
    cx_graph(ax, {k: (x + 6.5, y) for k, (x, y) in P0.items()}, E + [(2, 4)], cols={1: GIVEN, 3: AUX, 2: KEY, 4: '#ffffff'}, labels={4: '?'}, ec={(2, 4): GOAL}, r=.3, fs=12)
