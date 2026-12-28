# P vs NP course, unit 38: a weak guess is enough


@cfig('C38-a')
def _():
    ax = cx_ax(7.8, 2.3, (-.2, 15.6), (-.5, 3.4))
    B = [(13.6, 'ניחוש חלש', KEY), (9.6, 'ניחוש חלש, אחיד', GIVEN), (5.6, 'זוגיות מדויקת', GIVEN), (1.7, 'הרשימה עצמה', AUX)]
    for x, t, c in B: cx_box(ax, x, 1.7, 3.0, 1.2, t, c=c, fs=10)
    for (x, _a, _b), (x2, _c, _d) in zip(B, B[1:]): cx_arr(ax, (x - 1.58, 1.7), (x2 + 1.58, 1.7), lw=2)
    for x, t in ((11.6, 'מסכות'), (7.6, 'חלוקה בקבוע'), (3.65, 'ממוצע על Z')): ax.text(x, 2.7, t, fontsize=10, ha='center', color='#57606a')


@cfig('C38-b')
def _():
    ax = cx_ax(7.6, 3.2, (-.4, 15.4), (-.8, 5.6))
    cx_box(ax, 2.0, 4.5, 3.2, 1.1, 'מילים ארוכות', c=INK, fs=10, a=.07); cx_box(ax, 13.0, 4.5, 3.2, 1.1, 'מילים ביעד', c=INK, fs=10, a=.07)
    cx_box(ax, 7.5, 4.5, 2.6, 1.1, 'מנחש', c=KEY, fs=11)
    cx_arr(ax, (3.7, 4.5), (6.1, 4.5), lw=3.2); cx_arr(ax, (8.9, 4.5), (11.3, 4.5), lw=3.2)
    cx_box(ax, 2.0, 1.9, 3.2, .95, 'זרעים קצרים', c=AUX, fs=10); cx_box(ax, 13.0, 1.9, 3.2, .95, 'זרעים ביעד', c=AUX, fs=10)
    cx_arr(ax, (3.7, 1.9), (11.3, 1.9), c=AUX, lw=1.6); ax.text(7.5, 2.25, 'תמורה של מילים קצרות', fontsize=9.5, ha='center', color=AUX)
    for x in (2.0, 13.0): cx_arr(ax, (x, 2.42), (x, 3.92), c=AUX, lw=1.4); ax.text(x + .25, 3.12, 'מחולל', fontsize=9.5, ha='left', color=AUX)
    cx_box(ax, 2.0, .1, 3.2, .8, 'מעט חריגים', c=GOAL, fs=10); cx_box(ax, 13.0, .1, 3.2, .8, 'חריגים ביעד', c=GOAL, fs=10)
    cx_arr(ax, (3.7, .1), (11.3, .1), c=GOAL, lw=1.6); ax.text(7.5, .42, 'מסכות שלמות', fontsize=9.5, ha='center', color=GOAL)
