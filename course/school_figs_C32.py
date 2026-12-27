# P vs NP course, unit 32: VP versus VNP


@cfig('C32-a')
def _():
    ax = cx_ax(7.2, 2.7, (-1.8, 11.4), (-1.9, 1.9), eq=True); S = {0, 1, 2}
    pos = {i: (1.5 * math.cos(math.pi / 2 + 2 * math.pi * i / 8), 1.5 * math.sin(math.pi / 2 + 2 * math.pi * i / 8)) for i in range(8)}
    for a in range(8):
        for b in range(a):
            x = (a in S) != (b in S); ax.plot([pos[a][0], pos[b][0]], [pos[a][1], pos[b][1]], color=KEY if x else GR, lw=1.5 if x else .8, alpha=1 if x else .7, zorder=1)
    for i, p in pos.items(): ax.add_patch(_Ci_c(p, .17, fc=INK if i in S else 'white', ec=INK, lw=1.3, zorder=4))
    for i in range(8):
        x = 3.6 + i * 1.0
        if i < 7: ax.plot([x, x + 1], [0, 0], color=KEY if i == 2 else GR, lw=2.6 if i == 2 else 1.2, zorder=1)
        ax.add_patch(_Ci_c((x, 0), .17, fc=INK if i in S else 'white', ec=INK, lw=1.3, zorder=4))
    ax.text(7.1, -1.0, 'במסלול: חוט חוצה אחד', ha='center', fontsize=10); ax.text(7.1, 1.0, 'ברשת המלאה: 15 חוטים חוצים', ha='center', fontsize=10)


@cfig('C32-b')
def _():
    ax = cx_ax(7.2, 2.9, (-1.4, 9.8), (-1.6, 1.7), eq=True); A = [35, 60, 88, 118, 145]
    for x0, hub in ((0, 0), (6.6, 1)):
        for a in A:
            t = math.radians(a); p = (x0 + 1.25 * math.cos(t), 1.25 * math.sin(t)); q = (2 * x0 - p[0], -p[1])
            if hub: ax.plot([p[0], x0], [p[1], .33], color=GIVEN, lw=1.5); ax.plot([q[0], x0], [q[1], -.33], color=AUX, lw=1.5)
            else: ax.plot([p[0], q[0]], [p[1], q[1]], color=GR, lw=1.5)
            ax.plot(*p, 'o', color=GIVEN, ms=7, zorder=4); ax.plot(*q, 'o', color=AUX, ms=7, zorder=4)
        if hub: ax.plot([x0, x0], [-.33, .33], color=GOAL, lw=4, zorder=5); ax.plot([x0, x0], [.33, -.33], 's', color=GOAL, ms=7, zorder=6); ax.text(x0 + .3, 0, r'$\log L$', fontsize=13, color=GOAL, va='center')
    cx_arr(ax, (2.2, 0), (4.4, 0), lw=2); ax.text(8.6, .75, '$o_S$', fontsize=13, color=GIVEN); ax.text(8.6, -.9, "$o'_S$", fontsize=13, color=AUX)


@cfig('C32-c')
def _():
    ax = cx_ax(7.4, 2.9, (-.2, 14.4), (-.4, 5.2))
    cx_box(ax, 7.1, 4.4, 5.8, 1.0, 'מחיר של חוט הוא מרחק', c=INK, fs=10.5, a=.1)
    cx_arr(ax, (8.4, 3.85), (10.6, 3.0), lw=1.7); cx_arr(ax, (5.8, 3.85), (3.6, 3.0), lw=1.7)
    cx_box(ax, 11.0, 2.4, 5.2, 1.0, 'יש מחירים אוקלידיים', c=GIVEN, fs=10.5); cx_box(ax, 3.2, 2.4, 5.2, 1.0, 'אפשר לחסוך בחוטים', c=KEY, fs=10.5)
    cx_arr(ax, (11, 1.85), (11, 1.2), lw=1.7); cx_arr(ax, (3.2, 1.85), (3.2, 1.2), lw=1.7)
    cx_box(ax, 11.0, .6, 5.2, 1.0, 'רכזות: כל חתך יקר', c=GIVEN, fs=10.5); cx_box(ax, 3.2, .6, 5.2, 1.0, r'$V=1+V$', c=KEY, fs=14)
