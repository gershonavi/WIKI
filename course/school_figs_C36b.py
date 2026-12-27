# P vs NP course, unit 36b: signed selections and load balancing in note 000139


@cfig('C36b-a')
def _():
    ax = cx_ax(7.4, 2.6, (-1, 14.2), (-1.6, 4.4), eq=True)
    for x0, E, R, cap in ((0, {'1': 'xy', '2': 'yz'}, 'xyz', 'סכום הסימנים 1'), (8.2, {'1': 'xy', '2': 'xy'}, 'xy', 'סכום הסימנים 2')):
        yl = {'1': 3, '2': 1}; yr = {t: 3.6 - 1.6 * k for k, t in enumerate(R)}
        cnt = {t: sum(t in v for v in E.values()) for t in R}
        for j, v in E.items():
            for t in v: ax.plot([x0, x0 + 3.6], [yl[j], yr[t]], color=AUX if cnt[t] == 1 else GR, lw=2.6 if cnt[t] == 1 else 1.6, zorder=1)
        for j, y in yl.items():
            ax.add_patch(_Ci_c((x0, y), .42, fc=GIVEN, ec=INK, lw=1.2, zorder=4)); ax.text(x0, y, j, color='white', fontsize=12, ha='center', va='center', zorder=5)
        for t, y in yr.items():
            ax.add_patch(_Ci_c((x0 + 3.6, y), .42, fc='white', ec=INK, lw=1.2, zorder=4)); ax.text(x0 + 3.6, y, f'${t}$', fontsize=13, ha='center', va='center', zorder=5)
        ax.text(x0 + 1.8, -1.3, cap, fontsize=11, ha='center')


@cfig('C36b-b')
def _():
    ax = cx_ax(8.4, 4.4, (-.6, 17.4), (-.6, 9.6))
    L = [16, 0, 0, 1, 0, 2, 0, 1]
    for i, v in enumerate(L): cx_box(ax, 1 + 2.05 * i, 8.8, 1.5, .95, str(v), c=GOAL if v == 16 else GIVEN, fs=12, a=.35 if v == 16 else .12)
    for k, t in ((0, 1), (1, 3)): cx_box(ax, 11 + 3.6 * k, 5.4, 2.4, .95, f'סל: {t}', c=AUX, fs=11)
    for i in range(1, 8): cx_arr(ax, (1 + 2.05 * i, 8.25), (11 + 3.6 * (i >= 4), 5.95), c=GR, lw=1)
    for k, v in enumerate((0, 16, 0, 0)): cx_box(ax, 1 + 2.05 * k, 5.4, 1.5, .95, str(v), c=GOAL if v == 16 else GIVEN, fs=12, a=.35 if v == 16 else .12)
    cx_arr(ax, (1, 8.25), (3.05, 5.95), c=GOAL, lw=2.4)
    for k, t in ((0, 0), (1, 0)): cx_box(ax, 11 + 3.6 * k, 2.0, 2.4, .95, f'סל: {t}', c=AUX, fs=11)
    for i, b in ((0, 0), (2, 1), (3, 1)): cx_arr(ax, (1 + 2.05 * i, 4.85), (11 + 3.6 * b, 2.55), c=GR, lw=1)
    for k, v in enumerate((16, 0)): cx_box(ax, 1 + 2.05 * k, 2.0, 1.5, .95, str(v), c=GOAL if v == 16 else GIVEN, fs=12, a=.35 if v == 16 else .12)
    cx_arr(ax, (3.05, 4.85), (1, 2.55), c=GOAL, lw=2.4)
    ax.text(8, .5, 'שישה מארחים, ובכל אחד לכל היותר 16', fontsize=11, ha='center')


@cfig('C36b-c')
def _():
    ax = cx_ax(8.0, 2.8, (-.6, 14.6), (-3.0, 2.6))
    X = [2 * i for i in range(8)]
    ax.plot([0, 14], [0, 0], color=GR, lw=1.6, zorder=1); ax.plot([6, 8], [0, 0], color=GOAL, lw=4, zorder=2)
    for a, b, r, c in ((6, 0, .32, GIVEN), (0, 14, .3, AUX), (14, 8, .32, KEY)): cx_arr(ax, (a, .12 if c != AUX else -.12), (b, .12 if c != AUX else -.12), c=c, lw=2.2, rad=r, sh=5)
    for x in X: ax.plot([x], [0], 'o', color=INK, ms=6, zorder=5)
    for x, t in ((0, '$v_0$'), (6, '$v_t$'), (8, '$v_{t+1}$'), (14, '$v_R$')): ax.text(x, -.62, t, fontsize=12.5, ha='center')
    ax.text(3, 1.75, 'קישור ראשון', fontsize=10.5, ha='center', color=GIVEN); ax.text(11, 1.75, 'קישור אחרון', fontsize=10.5, ha='center', color=KEY); ax.text(7, -2.75, 'קישור אמצעי', fontsize=10.5, ha='center', color=AUX); ax.text(7, .3, 'החוט', fontsize=10, ha='center', color=GOAL)
