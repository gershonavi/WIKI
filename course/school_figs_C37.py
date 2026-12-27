# P vs NP course, unit 37: the sum that equals itself plus one half


@cfig('C37-a')
def _():
    ax = cx_ax(6.2, 3.3, (-2.6, 8.6), (-1.0, 5.4)); P = {'00': (0, 4), '01': (6, 4), '10': (0, .4), '11': (6, .4)}
    for a, b in (('00', '01'), ('10', '11')): ax.plot([P[a][0], P[b][0]], [P[a][1], P[b][1]], color=GR, lw=1.6, zorder=1)
    for a, b in (('00', '10'), ('01', '11')): ax.plot([P[a][0], P[b][0]], [P[a][1], P[b][1]], color=GR, lw=1.6, zorder=1)
    for a, (x, y) in P.items():
        ax.add_patch(_Bx_c((x - .95, y - .62), 1.9, 1.24, boxstyle='round,pad=0.02,rounding_size=0.15', fc='#e9f1ff', ec=GIVEN, lw=1.5, zorder=3)); ax.text(x, y, r'$\sigma$', fontsize=19, ha='center', va='center', zorder=4)
        ax.text(x + (-1.6 if x == 0 else 1.6), y, a, fontsize=12, ha='center', va='center', color='#57606a')
    ax.text(3, 2.2, 'אותו מעגל,', fontsize=11, ha='center', color=GIVEN); ax.text(3, 1.6, 'אותם היסטים', fontsize=11, ha='center', color=GIVEN)


@cfig('C37-b')
def _():
    ax = cx_ax(6.8, 2.6, (-2.4, 11.8), (-2.3, 2.3), eq=True)
    for x0, v, ok in ((0, '1111', 1), (8.6, '1101', 0)):
        for i in range(4):
            t = math.radians(90 - 90 * i); p = (x0 + 1.4 * math.cos(t), 1.4 * math.sin(t)); t2 = math.radians(90 - 90 * (i + 1)); q = (x0 + 1.4 * math.cos(t2), 1.4 * math.sin(t2))
            d = np.array(q) - np.array(p); d = d / np.linalg.norm(d); bad = v[i] != v[(i + 1) % 4]
            cx_arr(ax, tuple(np.array(p) + d * .45), tuple(np.array(q) - d * .45), c=GOAL if bad else AUX, lw=1.8, rad=-.25)
            ax.add_patch(_Ci_c(p, .38, fc=KEY if i == 0 else 'white', ec=INK, lw=1.4, zorder=4)); ax.text(p[0], p[1], v[i], fontsize=13, ha='center', va='center', zorder=5, color='white' if i == 0 else INK)
    ax.text(4.3, .5, 'משמאל: אין שינוי', fontsize=10, ha='center', color=AUX); ax.text(4.3, -.4, 'מימין: הסיבוב משנה', fontsize=10, ha='center', color=GOAL)


@cfig('C37-c')
def _():
    ax = cx_ax(7.4, 3.0, (-.4, 14.8), (-.9, 4.8))
    ax.add_patch(_Re_c((11.0, .5), 3.4, 3.4, fc=KEY, alpha=.2, ec=KEY, lw=1.8)); ax.text(12.7, 2.2, '$V$', fontsize=22, ha='center', va='center')
    for x0, n, w in ((6.6, 2, 1.55), (2.6, 4, .72)):
        for i in range(n):
            for j in range(n): ax.add_patch(_Re_c((x0 + j * (w + .1), .55 + i * (w + .1)), w, w, fc=GIVEN if n == 4 else AUX, alpha=.2, ec=GIVEN if n == 4 else AUX, lw=1.3))
    cx_arr(ax, (10.7, 2.2), (10.0, 2.2), lw=2); cx_arr(ax, (6.3, 2.2), (6.0, 2.2), lw=2); ax.text(1.6, 2.2, '...', fontsize=18, ha='center', va='center')
    cx_arr(ax, (1.2, 1.2), (12.7, .35), c=GOAL, lw=2, rad=.12); ax.text(6.6, -.65, 'כשהחלקים קטנים מספיק, מזינים את תיאורם ל-V', fontsize=10.5, ha='center', color=GOAL)
