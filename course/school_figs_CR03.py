# P vs NP course, background 3: graphs
_G3P = {'A': (0, 1.5), 'B': (1.6, 2.6), 'C': (1.6, .4), 'D': (3.4, 2.6), 'E': (3.4, .4), 'F': (5.1, 1.7), 'G': (5.1, -.3), 'H': (6.8, 2.2), 'I': (6.8, .8)}
_G3E = [('A', 'B'), ('A', 'C'), ('B', 'D'), ('C', 'D'), ('C', 'E'), ('D', 'F'), ('E', 'F'), ('E', 'G'), ('H', 'I')]


@cfig('CR03-a')
def _():
    ax = cx_ax(6.6, 3.2, (-.5, 7.4), (-.9, 3.2), eq=True)
    dist = dict(A=0, B=1, C=1, D=2, E=2, F=3, G=3)
    col = ['#ffd8b5', '#dff3e4', '#d6e6ff', '#ead9ff']
    tree = [('A', 'B'), ('A', 'C'), ('B', 'D'), ('C', 'E'), ('D', 'F'), ('E', 'G')]
    cx_graph(ax, _G3P, _G3E, cols={k: col[v] for k, v in dist.items()}, ec={e: GIVEN for e in tree}, r=.27, fs=11)
    for k, v in dist.items():
        ax.text(_G3P[k][0], _G3P[k][1] + .42, str(v), ha='center', fontsize=10, color=GOAL, fontweight='bold')


@cfig('CR03-b')
def _():
    ax = cx_ax(7.2, 2.9, (-.5, 12.6), (-.9, 3.4), eq=True)
    P0 = {k: v for k, v in _G3P.items() if k in 'ABCDEFG'}
    E0 = [e for e in _G3E if 'H' not in e]
    two = {k: (GIVEN if k in 'ADE' else KEY) for k in P0}
    cx_graph(ax, P0, E0, cols=two, r=.27, fs=11)
    P1 = {k: (v[0] + 7, v[1]) for k, v in P0.items()}
    cx_graph(ax, P1, E0 + [('D', 'E')], cols={k: '#ffe3e3' if k in 'CDE' else 'white' for k in P1}, ec={e: GOAL for e in [('C', 'D'), ('C', 'E'), ('D', 'E')]}, r=.27, fs=11)


@cfig('CR03-c')
def _():
    ax = cx_ax(7.4, 2.8, (-1.6, 12.4), (-1.7, 1.9), eq=True)
    th = [math.radians(90 + 60 * i) for i in range(6)]
    base = {i + 1: (1.3 * math.cos(t), 1.3 * math.sin(t)) for i, t in enumerate(th)}
    E = CR03_E
    I = {1, 3, 5}
    nonE = [(a, b) for a in range(1, 7) for b in range(a + 1, 7) if (a, b) not in E]
    for k, (ox, ed, cs, hl) in enumerate([(0, E, {v: AUX for v in I}, None), (5.4, E, {v: KEY for v in range(1, 7) if v not in I}, None), (10.8, nonE, {v: AUX for v in I}, AUX)]):
        cx_graph(ax, {v: (x + ox, y) for v, (x, y) in base.items()}, ed, cols=cs, ec={e: AUX for e in ed if hl and set(e) <= I}, r=.26, fs=11)


CR03_E = [(1, 2), (2, 3), (3, 4), (4, 5), (1, 6), (2, 6), (4, 6), (2, 4)]


@cfig('CR03-d')
def _():
    ax = cx_ax(7.0, 3.0, (-.6, 11.2), (-.7, 3.4), eq=True)
    bow = {'a': (0, 2.6), 'b': (0, .2), 'c': (2, 1.4), 'd': (4, 2.6), 'e': (4, .2)}
    order = [('a', 'b'), ('b', 'c'), ('c', 'd'), ('d', 'e'), ('e', 'c'), ('c', 'a')]
    cx_graph(ax, bow, order, ec={e: AUX for e in order}, elab={e: str(i + 1) for i, e in enumerate(order)}, r=.25)
    cu = {}
    for x in (0, 1):
        for y in (0, 1):
            for z in (0, 1):
                cu[f'{x}{y}{z}'] = (6.7 + x * 2.2 + y * 1.1, z * 2.1 + y * .7)
    E = [(u, v) for u in cu for v in cu if u < v and sum(p != q for p, q in zip(u, v)) == 1]
    gray = ['000', '001', '011', '010', '110', '111', '101', '100', '000']
    hc = {tuple(sorted(p)): GOAL for p in zip(gray, gray[1:])}
    cx_graph(ax, cu, E, ec=hc, r=.25, fs=8.5)


@cfig('CR03-e')
def _():
    ax = cx_ax(5.8, 2.7, (-.5, 7.2), (-.6, 2.7), eq=True)
    p = {1: (0, 2), 2: (2, 2), 3: (1, .3), 4: (3.6, 1.2), 5: (5.2, 2), 6: (6.6, .6), 7: (4.6, .1)}
    e = [(1, 2), (2, 3), (3, 1), (2, 4), (4, 5), (5, 6), (6, 7), (7, 5), (3, 4)]
    c = {1: '#dff3e4', 2: '#dff3e4', 3: '#dff3e4', 4: '#ffd8b5', 5: '#d6e6ff', 6: '#d6e6ff', 7: '#d6e6ff'}
    cx_graph(ax, p, e, cols=c, directed=True, r=.27, fs=11, ec={q: INK for q in e}, lw=.6)
