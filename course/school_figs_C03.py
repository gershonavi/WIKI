# P vs NP course, unit 3: the class P


@cfig('C03-a')
def _():
    x, y = 'GATTACA', 'GCATGCA'
    D = [[i + j if i * j == 0 else 0 for j in range(8)] for i in range(8)]
    for i in range(1, 8):
        for j in range(1, 8):
            D[i][j] = min(D[i - 1][j] + 1, D[i][j - 1] + 1, D[i - 1][j - 1] + (x[i - 1] != y[j - 1]))
    path, i, j = {(7, 7)}, 7, 7
    while i or j:
        if i and j and D[i][j] == D[i - 1][j - 1] + (x[i - 1] != y[j - 1]): i, j = i - 1, j - 1
        elif i and D[i][j] == D[i - 1][j] + 1: i -= 1
        else: j -= 1
        path.add((i, j))
    ax = cx_ax(4.9, 4.4, (-.1, 9.1), (-7.4, .1))
    rows = [['', ''] + list(y)] + [[('' + (x[r - 1] if r else ''))] + [str(v) for v in D[r]] for r in range(8)]
    cols = {(r + 1, c + 1): '#dff3e4' for r, c in path}
    cols.update({(r, 0): '#eef2f6' for r in range(9)})
    cx_table(ax, rows, 0, 0, w=1, h=.8, cols=cols, fs=12)


@cfig('C03-b')
def _():
    ax = cx_ax(7.6, 2.5, (-.2, 15.6), (-2.7, .8))
    M = [['1110|1', '1011|0', '0111|1', '1101|1'], ['1110|1', '0101|1', '0111|1', '0011|0'], ['1110|1', '0101|1', '0010|0', '0011|0'], ['1110|1', '0101|1', '0010|0', '0001|0']]
    ch = [set(), {1, 3}, {2}, {3}]
    for k, m in enumerate(M):
        ox = k * 4
        for r, row in enumerate(m):
            a, b = row.split('|')
            for c, v in enumerate(a + b):
                xx = ox + c * .55 + (.2 if c == 4 else 0)
                ax.add_patch(_Re_c((xx, -r * .6 - .3), .55, .6, fc='#ffd8b5' if r in ch[k] else 'white', ec='#c9d1d9', lw=.8))
                ax.text(xx + .275, -r * .6, v, ha='center', va='center', fontsize=11, color=INK if v == '1' else GR, fontweight='bold' if c == r and v == '1' and k >= r else 'normal')
        if k < 3: cx_arr(ax, (ox + 3.1, -.9), (ox + 3.85, -.9), c=GIVEN, lw=1.8)


@cfig('C03-c')
def _():
    ax = cx_ax(6.9, 3.2, (-.3, 1071 + 40), (-15, 480), eq=True)
    a, b, x, y, hor, k = 1071, 462, 0, 0, True, 0
    c = [GIVEN, KEY, AUX]
    while b:
        for _q in range(a // b):
            ax.add_patch(_Re_c((x, y), b, b, fc=c[k % 3], alpha=.18, ec='none')); ax.add_patch(_Re_c((x, y), b, b, fc='none', ec=c[k % 3], lw=1.5))
            if b > 100: ax.text(x + b / 2, y + b / 2, str(b), ha='center', va='center', fontsize=12)
            if hor: x += b
            else: y += b
        a, b, hor, k = b, a % b, not hor, k + 1
    ax.annotate('21', xy=(924 + 10, 451), xytext=(1090, 300), fontsize=12, color=AUX, arrowprops=dict(arrowstyle='->', color=AUX)); ax.set_xlim(-5, 1130)


@cfig('C03-d')
def _():
    ax = cx_ax(6.8, 3.5, (-5.6, 5.6), (-3, 2.9))
    ax.add_patch(_El_c((0, 0), 11, 5.6, fc=GR, alpha=.12, ec='none')); ax.add_patch(_El_c((0, 0), 11, 5.6, fc='none', ec=GR, lw=1.6))
    ax.add_patch(_El_c((0, -.7), 7.2, 3.5, fc=GIVEN, alpha=.13, ec='none')); ax.add_patch(_El_c((0, -.7), 7.2, 3.5, fc='none', ec=GIVEN, lw=1.8))
    ax.text(0, 2.1, 'EXP', ha='center', fontsize=14, color='#57606a'); ax.text(0, .55, 'P', ha='center', fontsize=16, color=GIVEN, fontweight='bold')
    for x, y, t in [(-1.7, -.2, 'מסלול קצר'), (1.7, -.2, 'מחלק משותף'), (-1.8, -1.0, 'משוואות לינאריות'), (1.8, -1.0, 'ראשוניות (2002)'), (0, -1.75, 'שיבוץ בגרף, מיון, מרחק עריכה')]:
        ax.text(x, y, t, ha='center', fontsize=9.8)
    ax.text(-2.9, 1.42, 'פירוק לגורמים: לא ידוע', ha='center', fontsize=9.3, color=GOAL); ax.text(2.9, 1.42, 'סכום חלקי: לא ידוע', ha='center', fontsize=9.3, color=GOAL)
