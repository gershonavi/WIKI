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
    ax = cx_ax(7.8, 3.1, (-.4, 15.6), (-.6, 5.4)); xs = [2.2, 4.9, 10.3, 13.0]
    for x in xs: cx_box(ax, x, 3.9, 1.9, 1.0, 'מנחש', c=KEY, fs=10)
    cx_box(ax, 7.6, 3.9, 1.7, 1.0, 'הזזה', c=INK, fs=10, a=.08); cx_box(ax, 7.6, .7, 13.6, 1.1, 'הרקורסיה: כתובות קצרות פי L', c=GIVEN, fs=11)
    P = [-.1] + [v for x, h in ((2.2, .97), (4.9, .97), (7.6, .87), (10.3, .97), (13.0, .97)) for v in (x - h, x + h)] + [15.2]
    for a, b in zip(P[0::2], P[1::2]): ax.annotate('', xy=(b, 3.9), xytext=(a, 3.9), arrowprops=dict(arrowstyle='-|>', color=INK, lw=3.6, shrinkA=0, shrinkB=0))
    for x in xs: cx_arr(ax, (x, 3.35), (x, 1.3), c=AUX, lw=1.2, both=True); ax.text(x + .2, 2.3, 'זרעים', fontsize=9, ha='left', color=AUX)
    ax.annotate('', xy=(7.6, 1.3), xytext=(7.6, 3.35), arrowprops=dict(arrowstyle='<|-|>', color=INK, lw=3.6, shrinkA=0, shrinkB=0)); ax.text(7.95, 2.3, 'מילים', fontsize=9, ha='left')


@cfig('C38-c')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.9)); J = np.arange(6, 81)
    ax.plot(J, np.ones_like(J), color=GOAL, lw=2.2, label='רקורסיה פשוטה'); ax.plot(J, 6 / J, color=GIVEN, lw=2.4, label='עם מנחשים'); ax.axhline(.12, color=GR, ls='--', lw=1.3); ax.text(5, .14, r'$\delta$', fontsize=13)
    ax.set_ylim(0, 1.15); ax.set_xlabel('מספר הרמות J', fontsize=10); ax.set_ylabel('המעריך של התקורה', fontsize=10); ax.legend(frameon=False, fontsize=10, loc='center right'); ax.tick_params(labelsize=9)
