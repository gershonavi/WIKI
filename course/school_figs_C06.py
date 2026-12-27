# P vs NP course, unit 6: the class NP


@cfig('C06-a')
def _():
    ax = cx_ax(7.4, 3.8, (-2.4, 8.0), (-2.4, 2.4), eq=True)
    ring = lambda r, o: [(r * math.cos(math.radians(90 + o + 72 * i)), r * math.sin(math.radians(90 + o + 72 * i))) for i in range(5)]
    pos = {}
    for i, p in enumerate(ring(2.2, 0)): pos[i] = p
    for i, p in enumerate(ring(1.55, 0)): pos[5 + i] = p
    for i, p in enumerate(ring(1.2, 36)): pos[10 + i] = p
    for i, p in enumerate(ring(.6, 36)): pos[15 + i] = p
    E = [(i, (i + 1) % 5) for i in range(5)] + [(i, 5 + i) for i in range(5)] + [(5 + i, 10 + i) for i in range(5)] + [(10 + i, 5 + (i + 1) % 5) for i in range(5)] + [(10 + i, 15 + i) for i in range(5)] + [(15 + i, 15 + (i + 1) % 5) for i in range(5)]
    adj = {v: set() for v in pos}
    for a, b in E: adj[a].add(b); adj[b].add(a)
    path = [0]
    def go():
        if len(path) == 20: return 0 in adj[path[-1]]
        for w in sorted(adj[path[-1]]):
            if w not in path:
                path.append(w)
                if go(): return True
                path.pop()
        return False
    assert go()
    hc = {tuple(sorted(e)) for e in zip(path, path[1:] + path[:1])}
    cx_graph(ax, pos, E, r=.1, labels={v: '' for v in pos})
    p2 = {v: (x + 5.6, y) for v, (x, y) in pos.items()}
    cx_graph(ax, p2, E, r=.13, labels={v: str(path.index(v) + 1) for v in pos}, ec={e: GOAL for e in E if tuple(sorted(e)) in hc}, fs=6.8, cols={v: '#fff' for v in pos})
    cx_arr(ax, (2.45, 0), (3.2, 0), c=GOAL, lw=2)


@cfig('C06-b')
def _():
    ax = cx_ax(7.2, 3.5, (-.4, 16.4), (-1.0, 4.6))
    def rec(d, x0, x1, par, bits):
        x, y = (x0 + x1) / 2, 4.2 - d * 1.05
        if par: ax.plot([par[0], x], [par[1], y], color=GOAL if '1011'.startswith(bits) else GR, lw=2.4 if '1011'.startswith(bits) else 1.1, zorder=1)
        if d == 4:
            ok = bits in ('1011', '0100', '0101')
            ax.text(x, y - .3, '✓' if ok else '✗', ha='center', va='center', fontsize=12, color=AUX if ok else GR); ax.text(x, y - .75, bits, ha='center', fontsize=6.8, color=AUX if ok else '#57606a'); return
        ax.add_patch(_Ci_c((x, y), .13, fc='white', ec=INK, lw=1.2, zorder=3))
        rec(d + 1, x0, x, (x, y), bits + '0'); rec(d + 1, x, x1, (x, y), bits + '1')
    rec(0, 0, 16, None, '')


@cfig('C06-c')
def _():
    ax = cx_ax(7.0, 3.7, (-.8, 11), (-.5, 4.6))
    P0 = {'8243': (5.2, 4.1), '2': (1.4, 2.9), '13': (4.0, 2.9), '317': (8.2, 2.9), '2a': (3.2, 1.7), '3': (4.8, 1.7), '2b': (7.0, 1.7), '79': (9.2, 1.7), '2c': (8.0, .4), "3'": (9.2, .4), "13'": (10.4, .4)}
    par = {'2': '8243', '13': '8243', '317': '8243', '2a': '13', '3': '13', '2b': '317', '79': '317', '2c': '79', "3'": '79', "13'": '79'}
    lab = {'8243': '8243: a=2', '317': '317: a=2', '79': '79: a=3', '13': '13: a=2', '3': '3: a=2', "3'": '3', "13'": '13', '2': '2', '2a': '2', '2b': '2', '2c': '2'}
    for k, v in par.items(): ax.plot([P0[k][0], P0[v][0]], [P0[k][1], P0[v][1]], color=GR, lw=1.4, zorder=1)
    for k, (x, y) in P0.items():
        big = ':' in lab[k]
        ax.add_patch(_Re_c((x - (.75 if big else .3), y - .25), 1.5 if big else .6, .5, fc='white', ec='none', zorder=1.5))
        cx_box(ax, x, y, 1.5 if big else .6, .5, lab[k], c=GIVEN if big else AUX, fs=10)


@cfig('C06-d')
def _():
    ax = cx_ax(7.2, 3.0, (-.2, 12.2), (-2.9, 2.6))
    ax.add_patch(_El_c((2.7, -.2), 5.2, 4.6, fc=GIVEN, alpha=.12, ec='none')); ax.add_patch(_El_c((2.7, -.2), 5.2, 4.6, fc='none', ec=GIVEN, lw=1.7)); ax.add_patch(_El_c((2.7, -1.1), 2.8, 1.9, fc=AUX, alpha=.18, ec=AUX, lw=1.7))
    ax.text(2.7, 1.1, 'NP', ha='center', fontsize=14, color=GIVEN); ax.text(2.7, -1.15, 'P', ha='center', va='center', fontsize=14, color=AUX); ax.text(2.7, .25, 'SAT', ha='center', fontsize=11)
    ax.add_patch(_El_c((9.3, -.2), 5.2, 4.6, fc=AUX, alpha=.15, ec=AUX, lw=1.7)); ax.text(9.3, .2, 'P = NP', ha='center', fontsize=14, color=AUX); ax.text(9.3, -.7, 'SAT', ha='center', fontsize=11)
    ax.text(2.7, 2.35, 'אפשרות א', ha='center', fontsize=10.5); ax.text(9.3, 2.35, 'אפשרות ב', ha='center', fontsize=10.5); ax.text(6, -.2, 'או', ha='center', fontsize=13, color=GOAL)
