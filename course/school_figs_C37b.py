# P vs NP course, unit 37b: the universal sum of note 000139


@cfig('C37b-a')
def _():
    ax = cx_ax(6.6, 3.3, (-1.6, 13.2), (-1.0, 6.6), eq=True)
    rows = (('V', '$y_a$', GIVEN), ('$c_1$', '', KEY), ('$c_2$', '', KEY), ('g', '', AUX)); Y = [5.4, 3.7, 2.0, .3]
    for s, x in ((0, 2.2), (1, 8.8)):
        ax.text(x, 6.3, f'אתר {s}', fontsize=11, ha='center')
        for (t, _t, c), y in zip(rows, Y):
            ax.add_patch(_Ci_c((x, y), .5, fc=c, alpha=.2, ec=c, lw=1.6, zorder=3)); ax.text(x, y, t, fontsize=12, ha='center', va='center', zorder=5)
        cx_arr(ax, (x, Y[0] - .52), (x, Y[1] + .52), c=GOAL, lw=2)
    for a, b in ((2.2, 8.8), (8.8, 2.2)):
        d = 1 if b > a else -1
        cx_arr(ax, (a + d * .45, Y[1] - .25), (b - d * .5, Y[2] + (.2 if d > 0 else -.05)), c=GOAL, lw=2)
        cx_arr(ax, (a + d * .1, Y[2] + .5) if False else (a + d * .4, Y[2] + .32), (b - d * .5, Y[0] - .1), c=GOAL, lw=1.5, ls=(0, (4, 2)))


@cfig('C37b-b')
def _():
    ax = cx_ax(8.0, 3.0, (-1.8, 15.6), (-1.4, 4.6))
    P = ['00', '01', '10', '11']; y = {p: 3.6 - 1.1 * i for i, p in enumerate(P)}; col = dict(zip(P, (GIVEN, GOAL, AUX, KEY)))
    L = [lambda p: p, lambda p: p, lambda p: p[0] + str(1 - int(p[1])) if p[0] == '0' else p, lambda p: p, lambda p: {'00': '10', '10': '00'}.get(p, p)]
    cap = ['אתר', 'שמאל', 'ימין', 'ימין', 'שמאל']
    for i in range(5):
        ax.text(1.4 + 2.8 * i, -.85, cap[i], fontsize=10, ha='center', color='#57606a')
    for p in P:
        q = p
        for i in range(5):
            r = L[i](q); ax.plot([2.8 * i + .35, 2.8 * (i + 1) - .35], [y[q], y[r]], color=col[p], lw=2.4 if q != r else 1.8, zorder=2)
            if i == 0 and p in ('01', '10'): ax.text(1.4, y[q] + .18, '+1', fontsize=9.5, ha='center', color=col[p])
            q = r
    for i in range(6):
        for p in P:
            ax.add_patch(_Ci_c((2.8 * i, y[p]), .34, fc='white', ec=GR, lw=1.1, zorder=4)); ax.text(2.8 * i, y[p], p, fontsize=9, ha='center', va='center', zorder=5)
