# P vs NP course, unit 28: the algorithmic method


@cfig('C28-a')
def _():
    ax = cx_ax(7.4, 2.9, (-.4, 14.2), (-.3, 4.8))
    ax.text(.1, 2.2, '$i$', fontsize=16, ha='center', va='center'); cx_arr(ax, (.4, 2.2), (1.4, 2.2))
    cx_box(ax, 2.7, 2.2, 2.4, 2.6, '$C_x$', c=GIVEN, fs=17); ax.text(2.7, .3, 'הפסוקית ה-i', ha='center', fontsize=10, color=GIVEN)
    for k, y in enumerate((3.6, 2.2, .8)):
        cx_arr(ax, (3.95, 2.2 + (y - 2.2) * .7), (6.0, y)); ax.text(4.9, (3.42, 2.45, .72)[k], f'$j_{k + 1}$', fontsize=12, ha='center'); cx_box(ax, 7.0, y, 1.9, .95, '$W$', c=KEY, fs=15); cx_arr(ax, (8.0, y), (9.9, 2.2 + (y - 2.2) * .4))
    cx_box(ax, 11.0, 2.2, 2.1, 1.9, 'מופרת?', c=GOAL, fs=11.5); cx_arr(ax, (12.1, 2.2), (13.3, 2.2)); ax.text(13.7, 2.2, '0/1', fontsize=12, ha='center', va='center')


@cfig('C28-b')
def _():
    ax = cx_ax(6.6, 2.7, (-2.6, 8.2), (-5 * .56, .1))
    P = [(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1)]; ix = {p: i for i, p in enumerate(P)}
    N = [0] * 8
    for s in ((1, 0, 0), (0, 1, 0), (0, 1, 1), (1, 1, 1)): N[ix[s]] += 1
    rows = [['$x_1x_2x_3$'] + [''.join(map(str, p)) for p in P], ['$c$'] + N[:]]; cols = {}
    for i in range(3):
        for j, p in enumerate(P):
            if p[i]:
                q = list(p); q[i] = 0; N[j] += N[ix[tuple(q)]]; cols[len(rows), j + 1] = '#d6e6ff'
        rows.append([f'$i={i + 1}$'] + N[:])
    cx_table(ax, [[str(t) for t in r] for r in rows], x0=-2.4, h=.56, widths=[1.9] + [1.05] * 8, cols=cols, fs=11.5)


@cfig('C28-c')
def _():
    ax = cx_ax(7.4, 2.9, (-.2, 14.2), (-.2, 5.0))
    cx_box(ax, 11.6, 3.9, 4.0, 1.1, 'אלגוריתם SAT למעגלים', c=GIVEN, fs=10.5); cx_box(ax, 11.6, 1.2, 4.0, 1.1, 'הנחה: מעגלים קטנים', c=GOAL, fs=10.5)
    cx_box(ax, 6.6, 2.55, 3.8, 1.3, 'ניחוש ובדיקה מהירים', c=KEY, fs=10.5); cx_box(ax, 1.9, 2.55, 3.4, 1.3, 'סתירה להיררכיה', c=INK, fs=10.5, a=.1)
    cx_arr(ax, (9.5, 3.7), (8.6, 3.05), lw=1.8); cx_arr(ax, (9.5, 1.4), (8.6, 2.05), lw=1.8); cx_arr(ax, (4.6, 2.55), (3.7, 2.55), lw=1.8)
    ax.text(6.6, .3, 'לכן אחת משתי ההנחות שגויה, והאלגוריתם קיים', ha='center', fontsize=10, color='#57606a')
