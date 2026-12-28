# P vs NP course, unit 38b: exact data movement from small permutations


@cfig('C38b-a')
def _():
    ax = cx_ax(8.0, 3.6, (-1.4, 15.4), (-1.3, 7.0))
    pi = [6, 4, 7, 1, 5, 0, 2, 3]; r = [0, 1, 0, 0, 0, 0, 1, 0]; col = lambda i: GIVEN if pi[i] >= 4 else KEY
    y = lambda k: 6.1 - .72 * k - (.5 if k >= 4 else 0)
    mid = {}; slots = [(c, s) for c in (0, 1) for s in range(4)]
    k = {0: 0, 1: 0}; pos = {}
    for i in range(8): pos[i] = (r[i], k[r[i]]); k[r[i]] += 1
    my = lambda c, s: (6.1 - .6 * s) if c == 0 else (1.2 - .72 * s)
    for a, b, x in ((0, 4, 0), (4, 8, 0), (0, 4, 13.4), (4, 8, 13.4)):
        ax.add_patch(_Bx_c((x - .5, y(b - 1) - .38), 1.0, y(a) - y(b - 1) + .76, boxstyle='round,pad=0.02,rounding_size=0.15', fc='#8c959f', alpha=.12, ec=GR, lw=1))
    ax.add_patch(_Bx_c((6.2, my(0, 5) - .36), 1.0, 3.72, boxstyle='round,pad=0.02,rounding_size=0.15', fc=AUX, alpha=.12, ec=AUX, lw=1)); ax.add_patch(_Bx_c((6.2, my(1, 1) - .38), 1.0, 1.5, boxstyle='round,pad=0.02,rounding_size=0.15', fc=AUX, alpha=.12, ec=AUX, lw=1))
    for i in range(8):
        c, s = pos[i]; m = my(c, s); d = pi[i]
        ax.plot([.35, 6.35], [y(i), m], color=col(i), lw=1.7); ax.plot([7.05, 13.05], [m, y(d)], color=col(i), lw=1.7)
        for x, yy, t in ((0, y(i), str(i)), (6.7, m, str(i)), (13.4, y(d), str(i))): ax.text(x, yy, t, fontsize=10.5, ha='center', va='center', color=col(i), fontweight='bold')
    for x, t in ((0, 'גושי המוצא'), (6.7, 'תאי ביניים'), (13.4, 'גושי היעד')): ax.text(x, -.95, t, fontsize=10, ha='center')
