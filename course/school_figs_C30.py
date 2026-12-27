# P vs NP course, unit 30: ETH, SETH and sparsification


@cfig('C30-a')
def _():
    ax = cx_ax(7.4, 3.0, (-.2, 14.4), (-.4, 5.2))
    cx_box(ax, 7.1, 4.3, 7.2, .9, r'$(x\vee a\vee b)\;(x\vee c\vee d)\;(x\vee e\vee f)$', c=GIVEN, fs=14)
    cx_arr(ax, (8.6, 3.8), (11.2, 2.1), c=AUX, lw=1.9); cx_arr(ax, (5.6, 3.8), (3.6, 2.1), c=GOAL, lw=1.9)
    ax.text(10.7, 3.2, 'הלב אמת', fontsize=10.5, ha='left', color=AUX); ax.text(3.7, 3.2, 'הלב שקר', fontsize=10.5, ha='right', color=GOAL)
    cx_box(ax, 11.4, 1.6, 2.2, .9, '$(x)$', c=AUX, fs=15); cx_box(ax, 3.5, 1.6, 6.4, .9, r'$(a\vee b)\;(c\vee d)\;(e\vee f)$', c=GOAL, fs=14)
    ax.text(11.4, .4, 'פסוקית אחת נוספה', fontsize=10, ha='center', color='#57606a'); ax.text(3.5, .4, 'הרבה פסוקיות נוספו, כל אחת קצרה יותר', fontsize=10, ha='center', color='#57606a')


@cfig('C30-b')
def _():
    ax = cx_ax(7.4, 2.1, (-.2, 14.4), (-.6, 3.2))
    for x, t, u, c in ((2.2, 'SETH', 'הופרכה 2026', GOAL), (7.1, 'ETH', 'הופרכה 2026', GOAL), (12.0, r'$P\neq NP$', 'פתוח', KEY)):
        cx_box(ax, x, 1.9, 3.2, 1.3, t, c=c, fs=15); ax.text(x, .55, u, ha='center', fontsize=10.5, color=c)
    cx_arr(ax, (3.95, 1.9), (5.35, 1.9), lw=2); cx_arr(ax, (8.85, 1.9), (10.25, 1.9), lw=2)
    ax.text(7.1, -.4, 'אין חצים בכיוון ההפוך', ha='center', fontsize=10, color='#57606a')


@cfig('C30-c')
def _():
    ax = cx_ax(5.6, 3.0, (0, 8.6), (-5.2, .2))
    C = [((0, 1), (2, 1)), ((1, 0), (3, 1)), ((0, 0), (3, 0))]; P = ['00', '01', '10', '11']
    v = lambda bits, off: ''.join('0' if any(i - off in (0, 1) and int(bits[i - off]) == b for i, b in cl) else '1' for cl in C)
    L = {p: v(p, 0) for p in P}; R = {p: v(p, 2) for p in P}
    rows = [['', '$x_3x_4$'] + P, ['$x_1x_2$', ''] + [R[p] for p in P]]; cols = {(1, j): '#eef2f6' for j in range(6)}
    for i, p in enumerate(P):
        row = [p, L[p]]
        for j, q in enumerate(P):
            s = sum(int(a) * int(b) for a, b in zip(L[p], R[q])); row.append(str(s)); cols[i + 2, j + 2] = '#d7f5dd' if s == 0 else 'white'
        cols[i + 2, 0] = cols[i + 2, 1] = '#eef2f6'; rows.append(row)
    cx_table(ax, rows, w=1.4, h=.8, cols=cols, fs=12)
