# P vs NP course, unit 16: search vs decision, Ladner, meaning


@cfig('C16-a')
def _():
    ax = cx_ax(7.2, 3.2, (-1.4, 13.4), (-.7, 4.6))
    path = [('?', 6, 4.1), ('0', 3, 3.0), ('01', 4.6, 1.9), ('010', 3.8, .8), ('0100', 3.2, -.3)]
    sib = [('1', 9, 3.0), ('00', 1.6, 1.9), ('011', 5.6, .8), ('0101', 4.8, -.3)]
    for (a, x, y), (b, u, v) in zip(path, path[1:]): cx_arr(ax, (x, y - .22), (u, v + .25), c=AUX, lw=2)
    for (a, x, y), (b, u, v) in zip(path, sib): ax.plot([x, u], [y - .22, v + .25], color=GR, lw=1.1, ls='--' if b != '00' else '-')
    for b, u, v in path: cx_box(ax, u, v, 1.15, .5, b, c=AUX, fs=10.5)
    for b, u, v in sib: cx_box(ax, u, v, 1.15, .5, b, c=GOAL if b == '00' else GR, fs=10.5)
    ax.text(10.2, 1.9, 'ירוק: "יש המשך מספק"', fontsize=10, color=AUX, ha='center'); ax.text(10.2, 1.3, 'אדום: "אין"', fontsize=10, color=GOAL, ha='center'); ax.text(10.2, .7, 'אפור: לא נשאל', fontsize=10, color='#57606a', ha='center')


@cfig('C16-b')
def _():
    ax = cx_ax(6.8, 3.5, (-5.6, 5.6), (-3.0, 3.0))
    ax.add_patch(_El_c((0, 0), 10.6, 5.5, fc=GIVEN, alpha=.1, ec='none')); ax.add_patch(_El_c((0, 0), 10.6, 5.5, fc='none', ec=GIVEN, lw=1.7))
    ax.add_patch(_El_c((0, -1.45), 5.2, 1.9, fc=AUX, alpha=.2, ec=AUX, lw=1.6)); ax.add_patch(_El_c((0, 1.6), 5.2, 1.6, fc=GOAL, alpha=.15, ec=GOAL, lw=1.6))
    ax.text(0, -1.5, 'P', ha='center', va='center', fontsize=15, color=AUX); ax.text(0, 1.6, 'NP-שלמות', ha='center', va='center', fontsize=12, color=GOAL)
    ax.text(0, .12, 'בעיות ביניים (לדנר): קיימות אם P שונה מ-NP', ha='center', va='center', fontsize=9.8); ax.text(4.35, 1.95, 'NP', fontsize=14, color=GIVEN)
    ax.text(-3.4, -.55, 'פירוק?', fontsize=10, ha='center'); ax.text(3.4, -.55, 'איזומורפיזם גרפים?', fontsize=10, ha='center')


@cfig('C16-c')
def _():
    ax = cx_ax(7.2, 3.3, (-.2, 12.6), (-.4, 5.4))
    r = [(1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1)]
    col = [GIVEN, AUX, KEY, GOAL]
    for t, (p, _w) in enumerate(r): ax.add_patch(_Re_c((1.4 + t * .72, 4.4 - (p - 1) * 1.15), .66, .8, fc=col[p - 1], alpha=.35, ec=col[p - 1], lw=1.2))
    for p in range(4): ax.text(.9, 4.8 - p * 1.15, f'$M_{p + 1}$', ha='center', va='center', fontsize=13, color=col[p])
    cx_arr(ax, (1.4, .05), (12.3, .05), lw=1.2); ax.text(6.8, -.3, 'זמן', ha='center', fontsize=10)


@cfig('C16-d')
def _():
    ax = cx_ax(7.4, 3.0, (0, 14.4), (0, 4.4))
    W = [('אלגוריתמיקה', 'P = NP', AUX), ('היוריסטיקה', 'NP קשה, אבל קל בממוצע', '#6aa84f'), ('פסילנד', 'קשה בממוצע, אין חד-כיווניות', '#d9a400'), ('מיניקריפט', 'יש הצפנה סימטרית', KEY), ('קריפטומניה', 'יש מפתח ציבורי', GOAL)]
    for k, (t, d, c) in enumerate(W):
        x = 13.0 - k * 2.85; cx_box(ax, x, 2.9, 2.55, 1.0, t, c=c, fs=11)
        w = d.split(); mid = (len(w) + 1) // 2
        ax.text(x, 1.7, ' '.join(w[:mid]), ha='center', fontsize=9.2); ax.text(x, 1.2, ' '.join(w[mid:]), ha='center', fontsize=9.2)
    cx_arr(ax, (13.6, .5), (.8, .5), lw=1.2); ax.text(7.2, .1, 'יותר קושי', ha='center', fontsize=10)
