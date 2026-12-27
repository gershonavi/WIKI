# P vs NP course, background 6: arithmetic circuits


@cfig('CR06-a')
def _():
    ax = cx_ax(6.8, 3.2, (-1.2, 12.2), (-.8, 5.2))
    L = {'x': (0, 4.2, '2', '12'), 'y': (0, 2.2, '3', '32'), 'z': (0, .2, '4', '15')}
    G = {'g1': (3.6, 3.4, '+', '5', '12'), 'g2': (6.8, 2.6, r'$\times$', '15', '4'), 'g3': (10.0, 1.6, r'$\times$', '60', '1')}
    for a, b in (((.5, 4.2), (3.0, 3.6)), ((.5, 2.3), (3.0, 3.2)), ((4.2, 3.3), (6.2, 2.8)), ((.5, 2.1), (6.2, 2.4)), ((7.4, 2.5), (9.4, 1.8)), ((.5, .2), (9.4, 1.4))): cx_arr(ax, a, b, lw=1.4)
    for k, (x, y, v, d) in L.items(): ax.add_patch(_Ci_c((x, y), .45, fc='#e9f1ff', ec=GIVEN, lw=1.5, zorder=4)); ax.text(x, y, f'${k}$', fontsize=14, ha='center', va='center', zorder=5); ax.text(x - .8, y + .22, v, fontsize=12, ha='center', va='center'); ax.text(x - .8, y - .32, d, fontsize=12, ha='center', va='center', color=GOAL)
    for k, (x, y, t, v, d) in G.items(): ax.add_patch(_Ci_c((x, y), .55, fc='#fdeee4', ec=KEY, lw=1.6, zorder=4)); ax.text(x, y, t, fontsize=17, ha='center', va='center', zorder=5); ax.text(x - .32, y + .95, v, fontsize=12, ha='center'); ax.text(x + .42, y + .95, d, fontsize=12, ha='center', color=GOAL)


@cfig('CR06-b')
def _():
    ax = cx_ax(7.0, 2.5, (-.4, 13.2), (-1.0, 3.6))
    import itertools as it
    for k, p in enumerate(it.permutations(range(3))):
        x0 = k * 2.2; inv = sum(p[i] > p[j] for i in range(3) for j in range(i + 1, 3)); s = '+' if inv % 2 == 0 else r'$-$'
        for i in range(3):
            for j in range(3): ax.add_patch(_Re_c((x0 + j * .55, 2.6 - i * .55), .55, .55, fc=KEY if p[i] == j else 'white', ec='#8b949e', lw=.9, alpha=.85 if p[i] == j else 1))
        ax.text(x0 + .82, .75, s, fontsize=17, ha='center', va='center', color=GIVEN if inv % 2 == 0 else GOAL); ax.text(x0 + .82, -.25, '+', fontsize=17, ha='center', va='center', color=AUX)
    ax.text(13.1, .75, 'det', fontsize=13, ha='center', va='center'); ax.text(13.1, -.25, 'per', fontsize=13, ha='center', va='center')
