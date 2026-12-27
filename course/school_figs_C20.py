# P vs NP course, unit 20: counting


@cfig('C20-a')
def _():
    ax = cx_ax(7.4, 2.5, (-.7, 16.2), (-.6, 3.4), eq=True)
    E = [('1', 'a'), ('1', 'b'), ('2', 'a'), ('2', 'b'), ('2', 'c'), ('3', 'b'), ('3', 'c')]
    for k, M in enumerate([[], [('1', 'a'), ('2', 'b'), ('3', 'c')], [('1', 'a'), ('2', 'c'), ('3', 'b')], [('1', 'b'), ('2', 'a'), ('3', 'c')]]):
        ox = k * 4.4; p = {str(i + 1): (ox, 2.8 - 1.4 * i) for i in range(3)}; p.update({c: (ox + 2.2, 2.8 - 1.4 * i) for i, c in enumerate('abc')})
        cx_graph(ax, p, E if k == 0 else E, ec={e: AUX for e in M} if M else {e: INK for e in E}, r=.3, fs=11, lw=1.2 if M else .6)


@cfig('C20-b')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.1))
    D = {1: [1, .5, .23, .13, .06, .03, .01, .01, 0, 0, 0, 0], 8: [0, .03, .27, .4, .32, .19, .12, .06, .03, .02, .01, 0], 50: [0, 0, 0, .01, .13, .32, .36, .27, .16, .09, .04, .02], 300: [0, 0, 0, 0, 0, 0, .03, .18, .34, .3, .22, .13]}
    for (N, y), c in zip(D.items(), (GR, GIVEN, AUX, GOAL)): ax.plot(range(12), y, 'o-', color=c, lw=1.8, ms=4, label=f'{N}')
    ax.axhline(.125, color=INK, ls='--', lw=1); ax.text(11.05, .135, '1/8', fontsize=10, ha='right')
    ax.set_xlabel('מספר אילוצי הזוגיות k', fontsize=10); ax.set_ylabel('הסיכוי שנשאר פתרון יחיד', fontsize=10); ax.legend(title='מספר הפתרונות', frameon=False, fontsize=9.5, title_fontsize=9.5); ax.tick_params(labelsize=9)


@cfig('C20-c')
def _():
    ax = cx_ax(7.4, 4.2, (0, 13), (-.2, 7.4))
    ax.text(2.0, 7.0, 'מוכיח', ha='center', fontsize=12, color=GOAL); ax.text(11.0, 7.0, 'מוודא', ha='center', fontsize=12, color=AUX)
    for x in (2.0, 11.0): ax.plot([x, x], [0, 6.7], color=GR, lw=1.2)
    S = [(6.1, 1, r'$g_1(x)=1+x-x^2$', r'$g_1(0)+g_1(1)=2$'), (5.2, 0, r'$r_1=3$', ''), (4.3, 1, r'$g_2(y)=2y^2+12y+10$', r'$g_2(0)+g_2(1)=8=g_1(3)$'), (3.4, 0, r'$r_2=5$', ''), (2.5, 1, r'$g_3(z)=z^2+1$', r'$g_3(0)+g_3(1)=3=g_2(5)$'), (1.5, 2, '', r'$r_3=2:\ g_3(2)=5=P(3,5,2)$')]
    for y, d, t, v in S:
        if d == 1: cx_arr(ax, (2.05, y), (8.0, y), c=GOAL, lw=1.6); ax.text(5.0, y + .18, t, ha='center', fontsize=12)
        if d == 0: cx_arr(ax, (10.95, y), (2.05, y), c=AUX, lw=1.6); ax.text(5.0, y + .18, t, ha='center', fontsize=12)
        if v: ax.text(10.6, y, v, ha='center', va='center', fontsize=10.5, bbox=dict(fc='white', ec=AUX, lw=.9, boxstyle='round,pad=.25'))


@cfig('C20-d')
def _():
    ax = cx_ax(6.6, 3.5, (-5.6, 5.6), (-.4, 6.2))
    N = [(0, .2, 'P', AUX), (-2, 1.5, 'NP', GIVEN), (2, 1.5, 'coNP', KEY), (0, 2.9, 'PH', GOAL), (0, 4.3, 'P עם שאלה אחת ל-#P', '#8250df'), (0, 5.7, 'PSPACE', GR)]
    for a, b in ((0, 1), (0, 2), (1, 3), (2, 3), (3, 4), (4, 5)): ax.plot([N[a][0], N[b][0]], [N[a][1], N[b][1]], color=GR if (a, b) != (3, 4) else GOAL, lw=1.4 if (a, b) != (3, 4) else 2.8, zorder=1)
    for x, y, t, c in N:
        w = 4.2 if len(t) > 8 else 1.6; ax.add_patch(_Re_c((x - w / 2, y - .32), w, .64, fc='white', ec='none', zorder=1.5)); cx_box(ax, x, y, w, .64, t, c=c, fs=11)
    ax.text(.35, 3.6, 'טודה', fontsize=11, color=GOAL, ha='left', va='center')
