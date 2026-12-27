# P vs NP course, unit 36: the price of moving data


@cfig('C36-a')
def _():
    ax = cx_ax(7.8, 2.9, (-.2, 15.6), (-.7, 4.6))
    B = [(13.6, 'סכום מחזורי', INK), (9.6, 'רשת, חוטים דקים', GIVEN), (5.6, 'צמתים ענקיים', KEY), (1.7, 'סכומים, חצי גודל', AUX)]
    for x, t, c in B: cx_box(ax, x, 2.4, 3.1, 1.3, t, c=c, fs=9.6, a=.14 if c != INK else .08)
    for (x, _a, _b), (x2, _c, _d) in zip(B, B[1:]): cx_arr(ax, (x - 1.62, 2.4), (x2 + 1.62, 2.4), lw=2)
    ax.text(11.6, 3.5, 'שערים לצמתים', fontsize=9.6, ha='center'); ax.text(7.6, 3.9, 'הצטלבויות', fontsize=9.6, ha='center'); ax.text(7.6, 3.35, 'והזזות', fontsize=10, ha='center', color=GOAL); ax.text(3.6, 3.5, 'חיפושים בטבלה', fontsize=10, ha='center', color=GOAL)
    cx_arr(ax, (6.6, 1.65), (8.7, 1.65), c=GR, lw=1.5, rad=.55); ax.text(7.6, .45, 'חוזרים J פעמים', fontsize=9.6, ha='center', color='#57606a')


@cfig('C36-b')
def _():
    ax = cx_ax(6.8, 3.1, (-1.4, 12.6), (-.6, 5.4)); C = ['#eef2f6', '#d6e6ff', '#d7f5dd', '#fde3d3']; L = ['00', '01', '10', '11']
    for x0, tr in ((0, 0), (7.4, 1)):
        for r in range(4):
            for f in range(4):
                a, b = (f, r) if tr else (r, f); ax.add_patch(_Re_c((x0 + f, 3 - r), 1, 1, fc=C[r ^ f], ec='#8b949e', lw=1)); ax.text(x0 + f + .5, 3.5 - r, f'{L[a]},{L[b]}', fontsize=8.5, ha='center', va='center')
            ax.text(x0 - .45, 3.5 - r, L[r], fontsize=10, ha='center', va='center', color='#57606a'); ax.text(x0 + r + .5, 4.35, L[r], fontsize=10, ha='center', va='center', color='#57606a')
    cx_arr(ax, (4.4, 2), (6.4, 2), lw=2.2)
    for k in range(4): ax.add_patch(_Re_c((2.6 + k * 1.9, -.5), .35, .35, fc=C[k], ec='#8b949e')); ax.text(3.1 + k * 1.9, -.33, f'g={L[k]}', fontsize=9.5, va='center')


@cfig('C36-c')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.0)); x = np.linspace(0, 200, 300)
    ax.plot(x, x, color=GOAL, lw=2.2, label='מיון: p'); ax.plot(x, .1 * x, color=AUX, lw=2.4, label='החיסכון: חזקה קטנה של p'); ax.plot(x, .04 * x + 5, color=GIVEN, lw=2.2, label='הזזות זולות, כולל קבוע')
    ax.plot(5 / .06, .5 / .06, 'o', color=INK, ms=6, zorder=5); ax.set_ylim(0, 30); ax.set_xlim(0, 200); ax.set_xlabel('לוגריתם של אורך הכתובת p', fontsize=10); ax.set_ylabel('לוגריתם של הגורם', fontsize=10); ax.legend(frameon=False, fontsize=9.5, loc='upper right'); ax.tick_params(labelsize=9)
