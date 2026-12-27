# P vs NP course, background 7: sorting networks and moving data


@cfig('CR07-a')
def _():
    ax = cx_ax(6.4, 2.7, (-.6, 11.4), (-.5, 3.6)); v = [3, 1, 4, 2]; xs = [2.0, 2.0, 4.6, 5.4, 8.0]; C = [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)]; y = lambda i: 3 - i
    for i in range(4): ax.plot([.2, 10.6], [y(i)] * 2, color=INK, lw=1.4, zorder=1); ax.text(-.2, y(i), str(v[i]), fontsize=14, ha='center', va='center')
    cur = v[:]; stages = [(0, 2, 3.3), (2, 4, 6.7), (4, 5, 9.3)]
    for a, b, x in stages:
        for c in C[a:b]:
            if cur[c[0]] > cur[c[1]]: cur[c[0]], cur[c[1]] = cur[c[1]], cur[c[0]]
        for i in range(4): ax.text(x, y(i) + .2, str(cur[i]), fontsize=12, ha='center', va='center', color=GIVEN)
    for (i, j), x in zip(C, xs): ax.plot([x, x], [y(i), y(j)], color=KEY, lw=2.4, zorder=3); ax.plot([x, x], [y(i), y(j)], 'o', color=KEY, ms=7, zorder=4)
    for i in range(4): ax.text(11.0, y(i), str(cur[i]), fontsize=14, ha='center', va='center', color=AUX)


@cfig('CR07-b')
def _():
    ax = cx_ax(7.2, 3.4, (-.6, 13.4), (-.7, 8.0)); X = [0, 3, 6, 9, 12]; y = lambda i: 7 - i
    ax.add_patch(_Re_c((2.0, 3.55), 8.0, 3.95, fc=GIVEN, alpha=.09, ec=GIVEN, lw=1.2)); ax.add_patch(_Re_c((2.0, -.45), 8.0, 3.95, fc=AUX, alpha=.09, ec=AUX, lw=1.2))
    def perm(i, n, base): j = i - base; return base + (j // 2 + (n // 2 if j % 2 else 0))
    links = []
    for s, n in ((0, 8), (1, 4)):
        for i in range(8): b = i // n * n; links.append((s, i, perm(i, n, b)))
    for s, n in ((2, 4), (3, 8)):
        for i in range(8): b = i // n * n; links.append((s, perm(i, n, b), i))
    for s, i, j in links: ax.plot([X[s] + .45, X[s + 1] - .45], [y(i), y(j)], color=GR, lw=1.1, zorder=1)
    for x in X:
        for k in range(4): cx_box(ax, x, y(2 * k) - .5, .9, 1.35, '', c=KEY)


@cfig('CR07-c')
def _():
    ax = cx_ax(7.4, 2.6, (-.2, 14.2), (-.2, 4.8)); O, B = '#fde3d3', '#dbe8ff'
    T = [('0', '1'), ('1', '0'), ('2', '0'), ('3', '1')]; Q = ['2', '3', '0', '3']
    rows = [[a for a, _ in T] + Q, [f for _, f in T] + ['?'] * 4]; cx_table(ax, rows, x0=0, y0=3.4, w=.62, h=.62, head=False, fs=12, cols={(i, j): O if j < 4 else B for i in range(2) for j in range(8)})
    cx_arr(ax, (5.3, 2.8), (7.6, 2.8), lw=2); ax.text(6.45, 3.25, 'מיון', fontsize=10.5, ha='center')
    S = [('0', '1', 0), ('0', '1', 1), ('1', '0', 0), ('2', '0', 0), ('2', '0', 1), ('3', '1', 0), ('3', '1', 1), ('3', '1', 1)]
    cx_table(ax, [[s[0] for s in S], [s[1] for s in S]], x0=8.0, y0=3.4, w=.62, h=.62, head=False, fs=12, cols={(i, j): B if S[j][2] else O for i in range(2) for j in range(8)})
    for j, s in enumerate(S):
        if s[2]: cx_arr(ax, (8.0 + (j - 1) * .62 + .31, 2.1), (8.0 + j * .62 + .31, 2.1), c=GOAL, lw=1.5, rad=.5)
    ax.text(2.5, 1.2, 'כתובת, ומתחתיה ערך', fontsize=10, ha='center', color='#57606a'); ax.text(10.5, 1.2, 'הערך עובר לבקשות', fontsize=10, ha='center', color=GOAL)


@cfig('CR07-d')
def _():
    ax = cx_ax(5.6, 3.3, (-1.2, 7.2), (-.9, 6.6))
    P = {'s1': (0, 5.6), 's2': (6, 5.6), 'm1': (3, 4.0), 'm2': (3, 1.8), 't1': (0, 0), 't2': (6, 0)}
    for a, b, t, o, c in (('s1', 'm1', 'a', (.25, .3), GIVEN), ('s2', 'm1', 'b', (-.25, .3), AUX), ('m1', 'm2', r'a\;\oplus\;\;b', (.85, 0), KEY), ('m2', 't1', r'a\;\oplus\;\;b', (.55, -.35), KEY), ('m2', 't2', r'a\;\oplus\;\;b', (-.55, -.35), KEY), ('s1', 't1', 'a', (-.4, 0), GIVEN), ('s2', 't2', 'b', (.4, 0), AUX)): cx_arr(ax, P[a], P[b], c=c, lw=2, sh=9, t=f'${t}$', off=o, fs=13)
    for k, p in P.items(): ax.add_patch(_Ci_c(p, .33, fc='white', ec=INK, lw=1.5, zorder=4))
    for k, t in (('s1', 'a'), ('s2', 'b'), ('t1', 'b'), ('t2', 'a')): ax.text(P[k][0], P[k][1], f'${t}$', fontsize=13, ha='center', va='center', zorder=5)
