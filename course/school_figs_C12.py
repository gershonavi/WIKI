# P vs NP course, unit 12: reductions


@cfig('C12-a')
def _():
    ax = cx_ax(7.4, 2.7, (0, 13), (0, 4))
    ax.add_patch(_Bx_c((2.2, .5), 8.2, 2.9, boxstyle='round,pad=0.02,rounding_size=0.15', fc='#fafbfc', ec=INK, lw=1.4)); ax.text(6.3, 3.6, 'אלגוריתם לבעיה A', ha='center', fontsize=10.5)
    ax.text(.8, 1.95, r'$x$', fontsize=16, ha='center', va='center'); cx_arr(ax, (1.1, 1.95), (2.9, 1.95), lw=1.7)
    cx_box(ax, 4.0, 1.95, 2.0, 1.1, r'$f$', c=KEY, fs=16); cx_arr(ax, (5.05, 1.95), (7.1, 1.95), lw=1.7); ax.text(6.1, 2.3, r'$f(x)$', fontsize=13, ha='center')
    cx_box(ax, 8.5, 1.95, 2.6, 1.1, 'פותר ל-B', c=GIVEN, fs=11); cx_arr(ax, (9.85, 1.95), (11.6, 1.95), lw=1.7); ax.text(12.2, 1.95, 'כן / לא', fontsize=11, ha='center', va='center')
    ax.text(4.0, .85, 'תרגום פולינומי', ha='center', fontsize=9.5, color=KEY)


@cfig('C12-b')
def _():
    ax = cx_ax(7.2, 2.8, (-.6, 13.4), (-.9, 3.6), eq=True)
    p = {'v': (0, 1.4), 'a': (1.6, 2.9), 'b': (3.6, 2.5), 'c': (3.6, .3), 'd': (1.6, -.1)}
    E = [('v', 'a'), ('a', 'b'), ('b', 'c'), ('c', 'd'), ('d', 'v'), ('a', 'c'), ('v', 'c')]; H = E[:5]
    cx_graph(ax, p, E, cols={'v': '#ffd8b5'}, ec={e: AUX for e in H}, r=.28, fs=12)
    cx_arr(ax, (4.6, 1.4), (5.9, 1.4), c=KEY, lw=2)
    q = {'s': (6.6, 2.3), 'v': (8, 2.3), 'w': (8, .5), 't': (6.6, .5), 'a': (9.7, 2.9), 'b': (11.7, 2.5), 'c': (11.7, .3), 'd': (9.7, -.1)}
    E2 = [('s', 'v'), ('w', 't'), ('v', 'a'), ('w', 'a'), ('a', 'b'), ('b', 'c'), ('c', 'd'), ('d', 'v'), ('d', 'w'), ('a', 'c'), ('v', 'c'), ('w', 'c')]
    cx_graph(ax, q, E2, cols={'v': '#ffd8b5', 'w': '#ffd8b5', 's': '#d6e6ff', 't': '#d6e6ff'}, labels={'w': "v'"}, ec={e: AUX for e in [('s', 'v'), ('v', 'a'), ('a', 'b'), ('b', 'c'), ('c', 'd'), ('d', 'w'), ('w', 't')]}, r=.28, fs=12)


@cfig('C12-c')
def _():
    ax = cx_ax(7.2, 2.0, (-2, 246), (-.3, 2.5))
    for y, row in ((1.35, [(176, KEY), (12, GIVEN), (23, GIVEN), (31, GIVEN)]), (.2, [(187, KEY), (17, AUX), (38, AUX)])):
        x = 0
        for w, c in row:
            ax.add_patch(_Re_c((x, y), w, .8, fc=c, alpha=.25, ec='none')); ax.add_patch(_Re_c((x, y), w, .8, fc='none', ec=c, lw=1.5)); ax.text(x + w / 2, y + .4, str(w), ha='center', va='center', fontsize=11); x += w
    ax.plot([242, 242], [0, 2.3], color=GOAL, ls='--', lw=1.4); ax.text(240, 2.32, '242', color=GOAL, ha='right', fontsize=11)


@cfig('C12-d')
def _():
    ax = cx_ax(7.4, 4.0, (-.2, 13.4), (.6, 7.2))
    P0 = {'NP': (6.5, 6.6, 'כל NP', GR), 'SAT': (6.5, 5.3, 'SAT', GOAL), '3SAT': (6.5, 4.0, '\u200e3-SAT', GOAL), 'IS': (2.6, 2.7, 'קבוצה בלתי תלויה', GIVEN), 'CL': (1.4, 1.2, 'קליקה', GIVEN), 'VC': (4.3, 1.2, 'כיסוי צמתים', GIVEN), 'HAM': (6.75, 2.7, 'מעגל המילטון', KEY), 'TSP': (6.75, 1.2, 'הסוכן הנוסע', KEY), 'SS': (9.65, 2.7, 'סכום חלקי', AUX), 'PAR': (9.65, 1.2, 'חלוקה', AUX), 'COL': (12.2, 2.7, '3-צביעה', '#8250df')}
    for a, b in [('NP', 'SAT'), ('SAT', '3SAT'), ('3SAT', 'IS'), ('IS', 'CL'), ('IS', 'VC'), ('3SAT', 'HAM'), ('HAM', 'TSP'), ('3SAT', 'SS'), ('SS', 'PAR'), ('3SAT', 'COL')]:
        cx_arr(ax, (P0[a][0], P0[a][1] - .38), (P0[b][0], P0[b][1] + .4), lw=1.4)
    for x, y, t, c in P0.values(): cx_box(ax, x, y, 2.75 if len(t) > 11 else 2.1, .68, t, c=c, fs=9.8)
    ax.text(7.0, 5.95, 'קוק–לוין', fontsize=9.5, ha='left', va='center', color='#57606a')
