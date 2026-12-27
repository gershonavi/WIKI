# P vs NP course, unit 7: UNSAT and coNP


@cfig('C07-a')
def _():
    ax = cx_ax(7.2, 3.7, (-6.0, 6.0), (-3.1, 3.0))
    for cx, c, t, tx in ((-1.7, GIVEN, 'NP', -4.6), (1.7, KEY, 'coNP', 4.6)):
        ax.add_patch(_El_c((cx, 0), 8.0, 4.9, fc=c, alpha=.11, ec='none')); ax.add_patch(_El_c((cx, 0), 8.0, 4.9, fc='none', ec=c, lw=1.8)); ax.text(tx, 2.25, t, fontsize=14, color=c, ha='center')
    ax.add_patch(_El_c((0, -.9), 3.3, 2.1, fc=AUX, alpha=.2, ec=AUX, lw=1.6)); ax.text(0, -.55, 'P', ha='center', fontsize=14, color=AUX)
    ax.text(0, -1.25, 'שידוך, 2-צביעה', ha='center', fontsize=9); ax.text(0, .85, 'פירוק לגורמים', ha='center', fontsize=9.5); ax.text(0, .42, '(גרסת הכרעה)', ha='center', fontsize=8.5)
    ax.text(-3.9, .25, 'SAT', ha='center', fontsize=12, color=GIVEN); ax.text(-3.7, -.6, 'המילטון', ha='center', fontsize=10, color=GIVEN)
    ax.text(3.9, .25, 'UNSAT', ha='center', fontsize=12, color=KEY); ax.text(3.8, -.6, 'טאוטולוגיות', ha='center', fontsize=10, color=KEY)


@cfig('C07-b')
def _():
    ax = cx_ax(5.6, 3.6, (-1.1, 6.4), (-.5, 4.6))
    L = {c: (0.6, 4 - i) for i, c in enumerate('abcde')}; R = {str(i + 1): (4.6, 4 - i) for i in range(5)}
    E = [('a', '1'), ('a', '2'), ('b', '1'), ('b', '2'), ('c', '2'), ('d', '2'), ('d', '3'), ('d', '4'), ('e', '3'), ('e', '4'), ('e', '5')]
    M = [('a', '1'), ('b', '2'), ('d', '3'), ('e', '5')]
    cx_graph(ax, {**L, **R}, E, cols={**{k: '#ffe3e3' for k in 'abc'}, '1': '#ffd8b5', '2': '#ffd8b5'}, ec={e: GIVEN for e in M}, r=.25, fs=11)
    ax.text(-.35, 3, r'$S$', fontsize=15, color=GOAL, ha='center', va='center'); ax.text(5.6, 3.5, r'$N(S)$', fontsize=14, color=KEY, ha='center', va='center')


@cfig('C07-c')
def _():
    ax = cx_ax(7.4, 2.9, (-.1, 11.4), (-4.5, .1))
    rows = [['', 'p1', 'p2', 'p3', 'סכום העמודות'], ['חור 1', r'$x_{11}$', r'$x_{21}$', r'$x_{31}$', r'$\leq 1$'], ['חור 2', r'$x_{12}$', r'$x_{22}$', r'$x_{32}$', r'$\leq 1$'], ['סכום השורות', r'$\geq 1$', r'$\geq 1$', r'$\geq 1$', r'$3\leq\ \Sigma\ \leq 2$']]
    cx_table(ax, rows, 0, 0, h=1.05, widths=[2.1, 1.9, 1.9, 1.9, 3.4], fs=12.5, cols={(3, 4): '#ffe3e3', (1, 4): '#ffd8b5', (2, 4): '#ffd8b5', (3, 1): '#dff3e4', (3, 2): '#dff3e4', (3, 3): '#dff3e4'})


@cfig('C07-d')
def _():
    ax = cx_ax(7.2, 3.9, (0, 12), (0, 6.4))
    it = [(0.7, 'טבלת אמת', GR, 'תמיד מעריכית'), (1.9, 'רזולוציה', GIVEN, 'חסם מעריכי: האקן 1985'), (3.1, 'מישורים חותכים', GIVEN, 'חסם מעריכי: פודלק 1997'), (4.3, 'פרגה (כללי היסק רגילים)', KEY, 'לא ידוע חסם על-פולינומי'), (5.5, 'פרגה מורחבת (עם הגדרות)', GOAL, 'לא ידוע חסם על-פולינומי')]
    for k, (y, t, c, n) in enumerate(it):
        cx_box(ax, 3.1, y, 4.9, .78, t, c=c, fs=10.5); ax.text(6.2, y, n, fontsize=10, va='center', ha='left', color=INK)
        if k: cx_arr(ax, (3.1, y - .78), (3.1, y - .42), lw=1.4)
