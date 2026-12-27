# P vs NP course, unit 22: one-way functions


@cfig('C22-a')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    p, g = 1019, 2; v = [pow(g, k, p) for k in range(1, 400)]
    ax.plot(range(1, 400), v, '.', ms=3.5, color=GIVEN); ax.set_xlabel('המעריך x', fontsize=10); ax.set_ylabel(r'$2^x\ \mathrm{mod}\ 1019$', fontsize=11); ax.tick_params(labelsize=9)


@cfig('C22-b')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    lab = [format(i, '03b') for i in range(8)]; v = [2, -2, -2, 2, 2, 6, -2, 2]
    ax.bar(lab, [x / 8 for x in v], color=[GOAL if x == 6 else GIVEN for x in v], width=.6); ax.axhline(0, color=INK, lw=.9); ax.set_ylabel('מתאם', fontsize=10); ax.set_xlabel('מועמד y', fontsize=10); ax.tick_params(labelsize=10); ax.set_ylim(-.4, .9)


@cfig('C22-c')
def _():
    ax = cx_ax(7.4, 2.2, (0, 14), (0, 3))
    it = [('פונקציה חד-כיוונית', GIVEN), ('ביט קשה', AUX), ('מחולל\nפסאודו-אקראי', KEY), ('הצפנה, חתימות,\nהתחייבות', GOAL)]
    for k, (t, c) in enumerate(it):
        cx_box(ax, 1.8 + k * 3.45, 1.5, 2.7, 1.2, t, c=c, fs=9.2)
        if k: cx_arr(ax, (1.8 + (k - 1) * 3.45 + 1.4, 1.5), (1.8 + k * 3.45 - 1.4, 1.5), lw=1.6)
