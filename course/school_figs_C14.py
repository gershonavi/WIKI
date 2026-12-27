# P vs NP course, unit 14: independent set, clique, vertex cover
_C14F = [['a', 'b', 'c'], ['-a', '-b', 'c'], ['-a', 'b', '-c']]


def _c14g(ox=0):
    pos, E, lab = {}, [], {}
    for i, cl in enumerate(_C14F):
        cx = 1.7 + i * 4.4 + ox
        for j, (dx, dy) in enumerate(((0, 1.25), (-1.1, -.55), (1.1, -.55))):
            pos[(i, j)] = (cx + dx, 1.8 + dy); lab[(i, j)] = ('$' + (r'\overline{' + cl[j][1] + '}' if cl[j][0] == '-' else cl[j]) + '$')
        E += [((i, 0), (i, 1)), ((i, 1), (i, 2)), ((i, 0), (i, 2))]
    con = [(p, q) for p in pos for q in pos if p[0] < q[0] and _C14F[p[0]][p[1]].lstrip('-') == _C14F[q[0]][q[1]].lstrip('-') and _C14F[p[0]][p[1]] != _C14F[q[0]][q[1]]]
    return pos, E, lab, con


@cfig('C14-a')
def _():
    ax = cx_ax(7.4, 3.6, (-.2, 12.4), (-1.6, 4.4), eq=True)
    pos, E, lab, con = _c14g()
    for p, q in con:
        up = pos[p][1] > 2 and pos[q][1] > 2
        cx_arr(ax, pos[p], pos[q], c=GOAL, lw=1.2, rad=(-.25 if up else .28), sh=13, both=True)
    pick = {(0, 1), (1, 2), (2, 1)}
    cx_graph(ax, pos, E, cols={k: '#bfe5c8' for k in pick}, labels=lab, r=.36, fs=13, ec={e: INK for e in E}, lw=.7)


@cfig('C14-b')
def _():
    ax = cx_ax(6.6, 3.0, (-.6, 11.4), (-.7, 3.7), eq=True)
    U = {'1': (0, 3), '2': (1.4, 3), '3': (2.8, 3), '4': (4.2, 3), '5': (5.6, 3)}
    S = {'A': (0.7, .3), 'B': (2.1, .3), 'C': (3.5, .3), 'D': (4.9, .3)}
    M = {'A': '12', 'B': '235', 'C': '34', 'D': '145'}  # edges 1=AD 2=AB 3=BC 4=CD 5=BD
    E = [(s, u) for s in M for u in M[s]]
    cx_graph(ax, {**U, **S}, E, cols={**{k: '#bfe5c8' for k in 'BD'}}, ec={e: AUX for e in E if e[0] in 'BD'}, r=.3, fs=12)
    ax.text(6.6, 3, 'צלעות', fontsize=10.5, va='center'); ax.text(6.6, .3, 'צמתים', fontsize=10.5, va='center')


@cfig('C14-c')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.1))
    k = np.arange(1, 61); n = 200.0
    ax.plot(k, k * np.log2(n) - np.array([math.lgamma(int(i) + 1) / math.log(2) for i in k]), color=GOAL, lw=2.2, label='חיפוש ממצה: כל הקבוצות'); ax.plot(k, k + np.log2(n), color=GIVEN, lw=2.2, label='הסתעפות פשוטה'); ax.plot(k, k * math.log2(1.4656) + np.log2(n), color=AUX, lw=2.2, label='הסתעפות לפי דרגה 3')
    ax.set_xlabel('גודל הכיסוי k (200 צמתים)', fontsize=10); ax.set_ylabel('לוגריתם של מספר הצעדים', fontsize=9.5); ax.legend(frameon=False, fontsize=10); ax.tick_params(labelsize=9)
