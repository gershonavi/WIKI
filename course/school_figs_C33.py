# P vs NP course, unit 33: circuit lower bounds


@cfig('C33-a')
def _():
    f, ax = plt.subplots(figsize=(6.6, 3.1)); X = [1974, 1977, 1984, 2016, 2021, 2026.2]; Y = [2, 2.5, 3, 3 + 1 / 86, 3.1, 4.56]
    ax.step(X + [2026.85], Y + [4.56], where='post', color=GIVEN, lw=2.2); ax.plot(X, Y, 'o', color=GIVEN, ms=6)
    for x, y, t, dx, dy in ((1974, 2, '2n', -.6, -.45), (1977, 2.5, '2.5n', -4.4, .15), (1984, 3, '3n', 0, .22), (2016, 3.01, '3.01n', -5, .25), (2021, 3.1, '3.1n', -1.5, .32), (2026.2, 4.56, '4.56n', -6.4, 0)): ax.text(x + dx, y + dy, t, fontsize=10)
    ax.annotate('', xy=(2026.9, 6.5), xytext=(2026.9, 4.6), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=2.6)); ax.text(2025.6, 6.0, r'$n(\log n)^c$', fontsize=13, color=GOAL, ha='right')
    ax.set_ylim(0, 6.7); ax.set_xlim(1971, 2029); ax.set_ylabel('שערים לכל ביט קלט', fontsize=10); ax.tick_params(labelsize=9)


@cfig('C33-b')
def _():
    ax = cx_ax(7.2, 2.7, (-.6, 13.8), (-.4, 4.6))
    ax.text(0, 3.6, '$x_i$', fontsize=15, ha='center', va='center', color=GOAL); ax.text(0, 2.0, '$x_j$', fontsize=15, ha='center', va='center'); ax.text(0, .4, '$x_k$', fontsize=15, ha='center', va='center')
    cx_box(ax, 2.4, 3.0, 1.1, .8, '$G$', c=GOAL, fs=13); cx_box(ax, 2.4, 1.2, 1.1, .8, '$H$', c=GOAL, fs=13); cx_box(ax, 4.8, 2.1, 1.1, .8, '$K$', c=GIVEN, fs=13)
    for a, b, c in (((.35, 3.6), (1.8, 3.15), GOAL), ((.35, 2.0), (1.8, 2.8), INK), ((.3, 3.4), (1.8, 1.4), GOAL), ((.35, .4), (1.8, 1.0), INK), ((3.0, 3.0), (4.2, 2.3), INK), ((3.0, 1.2), (4.2, 1.9), INK)): cx_arr(ax, a, b, c=c, lw=1.5)
    cx_arr(ax, (6.3, 2.1), (8.2, 2.1), lw=2.2); ax.text(7.25, 2.55, '$x_i=0$', fontsize=13, ha='center', color=GOAL)
    ax.text(9.4, 2.9, '$x_j$', fontsize=15, ha='center', va='center'); ax.text(9.4, 1.3, '$x_k$', fontsize=15, ha='center', va='center'); cx_box(ax, 12.0, 2.1, 1.1, .8, "$K'$", c=GIVEN, fs=13); cx_arr(ax, (9.75, 2.9), (11.4, 2.3), lw=1.5); cx_arr(ax, (9.75, 1.3), (11.4, 1.9), lw=1.5)


@cfig('C33-c')
def _():
    ax = cx_ax(7.6, 3.1, (-.2, 15.2), (-.5, 5.2)); R = [(12.6, 'גאומטריה של טנזורים', '24.11', GIVEN), (7.5, 'אלכסון מפוזר', '13.12', AUX), (2.4, 'סכום אוניברסלי', '22.12', KEY)]
    cx_box(ax, 7.5, 4.4, 8.4, 1.0, 'הנחה: מעגל זול שמזיז מידע', c=INK, fs=11, a=.08)
    for x, t, d, c in R: cx_arr(ax, (7.5 + (x - 7.5) * .55, 3.85), (x, 3.0), c=c, lw=1.7); cx_box(ax, x, 2.4, 4.4, 1.05, t, c=c, fs=10.5); ax.text(x, 1.42, d, fontsize=10, ha='center', color=c); cx_arr(ax, (x, 1.12), (7.5 + (x - 7.5) * .45, .55), c=c, lw=1.7)
    ax.text(7.5, .1, 'סתירה', fontsize=13, ha='center', va='center', color=GOAL)
