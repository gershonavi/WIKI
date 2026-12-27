# P vs NP course, unit 11: random k-SAT. Data: 200 random formulas per point, toy CDCL solver (seeds fixed).
_C11C = [2 + .25 * i for i in range(19)]
_C11S = {20: [1, 1, 1, 1, 1, .995, .96, .935, .845, .715, .535, .415, .285, .215, .155, .09, .025, .015, .025], 40: [1, 1, 1, 1, 1, 1, .99, .955, .84, .685, .39, .23, .155, .035, .02, .015, 0, 0, 0],
         80: [1, 1, 1, 1, 1, 1, 1, .995, .925, .57, .18, .075, .015, 0, 0, 0, 0, 0, 0]}
_C11W = {40: [.39, .705, .96, 1.785, 2.79, 4.155, 8.385, 12.09, 18.86, 25.24, 28.405, 29.235, 28.06, 27.285, 25.61, 23.395, 22.87, 20.655, 18.895], 60: [.485, .76, 1.32, 2.05, 3.59, 7.455, 13.725, 23.24, 47.485, 70.375, 70.015, 68.705, 65.765, 57.595, 54.71, 48.315, 44.115, 39.205, 37.395],
         80: [.415, .91, 1.39, 2.3, 4.11, 9.185, 19.23, 46.9, 89.845, 156.225, 181.25, 153.535, 136.49, 118.715, 99.88, 94.525, 80.82, 73.42, 67.085]}


@cfig('C11-a')
def _():
    f, ax = plt.subplots(figsize=(6.4, 3.3))
    for n, c in ((20, GR), (40, GIVEN), (80, GOAL)): ax.plot(_C11C, _C11S[n], 'o-', color=c, lw=1.9, ms=3.8, label=f'n = {n}')
    ax.axvline(4.267, color=AUX, ls='--', lw=1.4); ax.text(4.32, .93, '4.267', color=AUX, fontsize=10.5)
    ax.set_xlabel('צפיפות: מספר הפסוקיות חלקי מספר המשתנים', fontsize=10); ax.set_ylabel('חלק הנוסחאות הספיקות', fontsize=10); ax.legend(frameon=False, fontsize=10, loc='lower left'); ax.tick_params(labelsize=9)


@cfig('C11-b')
def _():
    f, ax = plt.subplots(figsize=(6.4, 3.3))
    for n, c in ((40, GR), (60, GIVEN), (80, GOAL)): ax.plot(_C11C, _C11W[n], 'o-', color=c, lw=1.9, ms=3.8, label=f'n = {n}')
    ax.axvline(4.267, color=AUX, ls='--', lw=1.4)
    ax.set_xlabel('צפיפות: מספר הפסוקיות חלקי מספר המשתנים', fontsize=10); ax.set_ylabel('סתירות בממוצע', fontsize=10); ax.legend(frameon=False, fontsize=10, loc='upper left'); ax.tick_params(labelsize=9)


@cfig('C11-c')
def _():
    f, ax = plt.subplots(figsize=(6.4, 3.2))
    c = np.linspace(0, 7, 200)
    ax.plot(c, 1 + c * np.log2(7 / 8), color=GIVEN, lw=2.3); ax.axhline(0, color=INK, lw=.9); ax.fill_between(c, 0, 1 + c * np.log2(7 / 8), where=1 + c * np.log2(7 / 8) < 0, color=GOAL, alpha=.18)
    ax.axvline(5.191, color=GOAL, ls='--', lw=1.4); ax.text(5.25, .5, '5.191', color=GOAL, fontsize=11)
    ax.set_xlabel('צפיפות c', fontsize=10); ax.set_ylabel(r'$\frac{1}{n}\,\log_2 E[X]$', fontsize=12); ax.set_xlim(0, 7); ax.tick_params(labelsize=9)


@cfig('C11-d')
def _():
    ax = cx_ax(7.4, 2.5, (-.6, 12.6), (-.9, 2.8), eq=True)
    xs = [0, 2, 4, 6, 8, 10, 12]; lab = [r'$w_0=\overline{w}_3$', r'$w_1$', r'$w_2$', r'$w_3$', r'$w_4$', r'$w_5$', r'$w_6=\overline{w}_2$']
    for i in range(6): cx_arr(ax, (xs[i] + .32, 1), (xs[i + 1] - .32, 1), lw=1.6)
    for i, x in enumerate(xs):
        e = i in (0, 6); ax.add_patch(_Ci_c((x, 1), .32, fc='#ffd8b5' if e else 'white', ec=INK, lw=1.3, zorder=4)); ax.text(x, .25, lab[i], ha='center', fontsize=12)
    cx_arr(ax, (0, 1.35), (6, 1.35), c=GOAL, lw=1.3, rad=-.28, ls='--', both=True); cx_arr(ax, (12, .1), (4, .1), c=GOAL, lw=1.3, rad=-.12, ls='--', both=True)


@cfig('C11-e')
def _():
    ax = cx_ax(7.4, 1.9, (0, 6.4), (-1.0, 1.25))
    ax.plot([.2, 6.2], [0, 0], color=INK, lw=1.4)
    for a, b, c, t in ((.2, 3.52, AUX, 'מוכח: ספיקה'), (3.52, 4.4898, '#d9a400', 'הסף נמצא כאן'), (4.4898, 6.2, GOAL, 'מוכח: לא ספיקה')):
        ax.plot([a, b], [0, 0], color=c, lw=9, alpha=.45, solid_capstyle='butt'); ax.text((a + b) / 2, .42, t, ha='center', fontsize=10)
    for x, t in ((1, '1'), (3.52, '3.52'), (4.267, '4.267'), (4.4898, '4.49'), (5.191, '5.19')):
        ax.plot([x, x], [-.16, .16], color=INK, lw=1.3); ax.text(x + (.1 if t == '4.49' else (-.08 if t == '4.267' else 0)), -.52, t, ha='center', fontsize=10, color=GOAL if t == '4.267' else INK)
