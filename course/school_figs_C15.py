# P vs NP course, unit 15: Hamiltonian cycle, subset sum, 3-colouring


def _c15ham():
    """clauses C1 = (x or y), C2 = (not x or y); rows of 3m+3 = 9 nodes"""
    pos, E = {}, []
    m = 2; F = [{'x': 1, 'y': 1}, {'x': 0, 'y': 1}]
    for r, v in enumerate('xy'):
        y0 = 4.6 - r * 3.0
        pos['s' + str(r)] = (4.0, y0 + 1.25)
        names = [v + 'L', v + 'p0'] + sum([[f'{v}a{j}', f'{v}b{j}', f'{v}p{j + 1}'] for j in range(m)], []) + [v + 'R']
        for k, nm in enumerate(names): pos[nm] = (k * 1.0, y0)
        for p, q in zip(names, names[1:]): E += [(p, q), (q, p)]
        nx_ = 's' + str(r + 1)
        E += [('s' + str(r), v + 'L'), ('s' + str(r), v + 'R'), (v + 'L', nx_), (v + 'R', nx_)]
        for j, cl in enumerate(F):
            if v in cl: E += [(f'{v}a{j}', f'c{j}'), (f'c{j}', f'{v}b{j}')] if cl[v] else [(f'{v}b{j}', f'c{j}'), (f'c{j}', f'{v}a{j}')]
    pos['s2'] = (4.0, 4.6 - 3.0 - 1.25); E.append(('s2', 's0'))
    pos['c0'] = (9.9, 4.2); pos['c1'] = (9.9, 2.0)
    return pos, E


@cfig('C15-a')
def _():
    ax = cx_ax(7.4, 4.3, (-1.1, 11.0), (-.3, 6.5))
    pos, E = _c15ham()
    H = ['s0', 'xL', 'xp0', 'xa0', 'c0', 'xb0', 'xp1', 'xa1', 'xb1', 'xp2', 'xR', 's1', 'yL', 'yp0', 'ya0', 'yb0', 'yp1', 'ya1', 'c1', 'yb1', 'yp2', 'yR', 's2', 's0']
    hs = set(zip(H, H[1:])); assert hs <= set(E) and len(set(H)) == len(pos)
    done = set()
    for p, q in E:
        a, b = pos[p], pos[q]; on = (p, q) in hs
        if (p, q) == ('s2', 's0'):
            ax.plot([4, -.9, -.9, 4], [a[1] - .28, a[1] - .28, b[1] + .28, b[1] + .28], color=GOAL, lw=2); continue
        if (q, p) in E and (q, p) in hs: continue
        if (q, p) in E and not on and (q, p) in done: continue
        done.add((p, q)); far = 'c' == p[0] or 'c' == q[0]
        cx_arr(ax, a, b, c=GOAL if on else GR, lw=2.0 if on else .9, sh=8 if not far else 9, rad=(.18 if far else 0), both=((q, p) in E and not on))
    for k, (x, y) in pos.items():
        big = k[0] in 'sc'
        ax.plot(x, y, 'o', ms=19 if big else 13, mfc='#ffd8b5' if k[0] == 'c' else ('#d6e6ff' if k[0] == 's' else 'white'), mec=INK, mew=1.1, zorder=4)
        if big: ax.text(x, y, f'$C_{int(k[1]) + 1}$' if k[0] == 'c' else f'$s_{int(k[1]) + 1}$', ha='center', va='center', fontsize=10, zorder=5)
    ax.text(-.45, 4.6, r'$x$', fontsize=14, ha='center', va='center'); ax.text(-.45, 1.6, r'$y$', fontsize=14, ha='center', va='center')


@cfig('C15-b')
def _():
    ax = cx_ax(6.8, 4.9, (-.1, 10.2), (-7.5, .1))
    rows = [['', 'a', 'b', 'c', r'$C_1$', r'$C_2$', r'$C_3$', '']]
    D = [(r'$a$', '100100', 0), (r'$\overline{a}$', '100011', 1), (r'$b$', '010101', 1), (r'$\overline{b}$', '010010', 0), (r'$c$', '001110', 1), (r'$\overline{c}$', '001001', 0), (r'$g_1$', '000100', 0), (r'$h_1$', '000200', 1), (r'$g_2$', '000010', 0), (r'$h_2$', '000020', 1), (r'$g_3$', '000001', 0), (r'$h_3$', '000002', 1)]
    cols = {}
    for i, (n, d, on) in enumerate(D):
        rows.append([n] + list(d) + ['✓' if on else ''])
        if on:
            for j in range(8): cols[(i + 1, j)] = '#dff3e4'
    rows.append([r'$t$'] + list('111444') + ['']); cols.update({(13, j): '#ffd8b5' for j in range(8)})
    cx_table(ax, rows, 0, 0, w=1.25, h=.53, cols=cols, fs=10.5)


@cfig('C15-c')
def _():
    ax = cx_ax(7.4, 3.6, (-.6, 12.6), (-.8, 5.0), eq=True)
    T, Fc, B = '#bfe5c8', '#ffc9c9', '#cfe0ff'
    p = {'T': (0, 4.4), 'F': (2, 4.4), 'B': (1, 2.9), 'x': (.1, 1.2), 'nx': (1.9, 1.2)}
    cx_graph(ax, p, [('T', 'F'), ('F', 'B'), ('T', 'B'), ('x', 'nx'), ('x', 'B'), ('nx', 'B')], cols={'T': T, 'F': Fc, 'B': B, 'x': T, 'nx': Fc}, labels={'x': r'$x$', 'nx': r'$\overline{x}$'}, r=.33, fs=12)
    g = {'p': (4.6, 4.2), 'q': (4.6, 2.4), 'r': (7.6, .3), 'u': (6.1, 4.2), 'v': (6.1, 2.4), 'w': (7.6, 3.3), "u'": (9.1, 3.3), "v'": (9.1, 1.1), "w'": (10.6, 2.2), 'F': (12.1, 3.1), 'B': (12.1, 1.3)}
    E = [('p', 'u'), ('q', 'v'), ('u', 'v'), ('u', 'w'), ('v', 'w'), ('w', "u'"), ('r', "v'"), ("u'", "v'"), ("u'", "w'"), ("v'", "w'"), ("w'", 'F'), ("w'", 'B')]
    cx_graph(ax, g, E, cols={'p': Fc, 'q': T, 'r': Fc, 'u': T, 'v': Fc, 'w': B, 'F': Fc, 'B': B, "w'": T, "u'": Fc, "v'": B}, r=.33, fs=11)
