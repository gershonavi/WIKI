# P vs NP course, unit 9: 2-SAT and Horn
_C9L = {'1': r'$x_1$', '2': r'$x_2$', '3': r'$x_3$', '4': r'$x_4$', '-1': r'$\overline{x}_1$', '-2': r'$\overline{x}_2$', '-3': r'$\overline{x}_3$', '-4': r'$\overline{x}_4$'}
_C9P = {'1': (0, 2.6), '3': (2.3, 2.6), '-2': (1.15, .9), '4': (4.4, 2.6), '-4': (5.6, .9), '-3': (7.7, .9), '-1': (10.0, .9), '2': (8.85, 2.6)}
_C9E = [('-1', '2'), ('-2', '1'), ('1', '3'), ('-3', '-1'), ('2', '-3'), ('3', '-2'), ('3', '4'), ('-4', '-3')]


@cfig('C09-a')
def _():
    ax = cx_ax(7.2, 2.6, (-.6, 10.6), (.3, 3.2), eq=True)
    c = {k: '#dff3e4' for k in ('1', '3', '-2')}; c.update({k: '#ffe3e3' for k in ('-1', '-3', '2')}); c.update({'4': '#d6e6ff', '-4': '#fff3bf'})
    cx_graph(ax, _C9P, _C9E, cols=c, labels=_C9L, directed=True, r=.38, fs=13, ec={e: INK for e in _C9E}, lw=.6)


@cfig('C09-b')
def _():
    ax = cx_ax(7.2, 3.6, (-1.0, 9.6), (-.6, 4.3), eq=True)
    p = {'1': (1.2, 2.0), '3': (2.9, 3.6), '4': (5.1, 3.6), '-1': (6.8, 2.0), '2': (4.0, .4), '-2': (8.8, 3.6), '-3': (8.8, .4), '-4': (-.4, .4)}
    cyc = [('1', '3'), ('3', '4'), ('4', '-1'), ('-1', '2'), ('2', '1')]
    oth = [('-2', '1'), ('-3', '-1'), ('-4', '-3'), ('1', '-4'), ('-1', '-2')]
    cx_graph(ax, p, cyc, cols={'1': '#ffd8b5', '-1': '#ffd8b5'}, labels=_C9L, directed=True, r=.38, fs=13, ec={e: GOAL for e in cyc})
    cx_graph(ax, {k: p[k] for k in ('-2', '-3', '-4')}, [], labels=_C9L, r=.38, fs=13)
    for a, b in (('-3', '-1'), ('1', '-4'), ('-1', '-2')):
        u, v = np.array(p[a]), np.array(p[b]); d = (v - u) / np.linalg.norm(v - u); cx_arr(ax, tuple(u + .38 * d), tuple(v - .38 * d), c=GR, lw=1.2)


@cfig('C09-c')
def _():
    ax = cx_ax(7.2, 3.0, (-.6, 11), (-.6, 4.0))
    n = {'a': (0.3, 3), 'b': (0.3, 1), 'c': (3, 2), 'd': (5.5, 2), 'g': (8, 2), 'e': (8, .2), 'f': (10.4, .9)}
    for a, b in (('a', 'c'), ('b', 'c'), ('c', 'd'), ('d', 'g')): cx_arr(ax, n[a], n[b], c=AUX, lw=1.8, sh=16)
    cx_arr(ax, n['c'], n['g'], c=AUX, lw=1.8, sh=16, rad=-.45); cx_arr(ax, n['e'], n['f'], c=GR, lw=1.3, sh=16); cx_arr(ax, n['d'], n['f'], c=GR, lw=1.3, sh=16, rad=.15)
    for k, (x, y) in n.items():
        on = k in 'abcdg'
        ax.plot([x], [y], 'o', ms=27, mfc='#dff3e4' if on else 'white', mec=AUX if on else GR, mew=1.6, zorder=4); ax.text(x, y, k, ha='center', va='center', fontsize=14, zorder=5)
    for x, t in ((.3, '0'), (3, '1'), (5.5, '2'), (8, '3')): ax.text(x, 3.75, t, ha='center', fontsize=11, color=GOAL)


@cfig('C09-d')
def _():
    ax = cx_ax(7.2, 3.0, (0, 12), (-.2, 5))
    it = [('כל פסוקית נכונה ב-0', 0), ('כל פסוקית נכונה ב-1', 0), ('2-SAT', 1), ('הורן', 1), ('הורן הפוך', 1), ('משוואות XOR', 1)]
    for k, (t, _k) in enumerate(it): cx_box(ax, 2.0 + (k % 3) * 2.9, 3.9 - (k // 3) * 1.1, 2.6, .8, t, c=AUX, fs=8.8)
    ax.text(10.6, 3.35, 'ב-P', fontsize=13, color=AUX, ha='center', va='center')
    cx_box(ax, 4.9, 1.0, 8.4, .9, 'כל אוסף אחר של סוגי פסוקיות, למשל 3-SAT', c=GOAL, fs=11); ax.text(10.6, 1.0, 'NP-שלם', fontsize=12, color=GOAL, ha='center', va='center')
