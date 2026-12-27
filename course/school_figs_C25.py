# P vs NP course, unit 25: parity is not in AC0


@cfig('C25-a')
def _():
    ax = cx_ax(7.4, 3.7, (-.4, 14.4), (-1.0, 6.0))
    cx_box(ax, 7, 5.4, 1.5, .7, 'OR', c=KEY, fs=11)
    xs = (2.2, 5.4, 8.6, 11.8); pat = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1))
    names = {(i, s): (rf'$y_{i + 1}$' if s else rf'$\overline{{y}}_{i + 1}$') for i in range(3) for s in (0, 1)}
    bx = {}
    for i in range(3):
        for s in (1, 0):
            bx[i, s] = 1.2 + (2 * i + (1 - s)) * 2.32
    for x, q in zip(xs, pat):
        cx_box(ax, x, 3.6, 1.6, .7, 'AND', c=GIVEN, fs=11); ax.plot([x, 7], [3.95, 5.05], color=GR, lw=1.3, zorder=1)
        for i in range(3): ax.plot([x, bx[i, q[i]]], [3.25, 1.75], color=[GIVEN, AUX, GOAL][i], lw=1.1, zorder=1, alpha=.75)
    for (i, s), x in bx.items():
        cx_box(ax, x, 1.35, 1.95, .75, '4 OR', c=[GIVEN, AUX, GOAL][i], fs=10); ax.text(x, .55, names[i, s], ha='center', fontsize=12)
    for i, t in enumerate(('$x_1,x_2,x_3$', '$x_4,x_5,x_6$', '$x_7,x_8,x_9$')): ax.text((bx[i, 1] + bx[i, 0]) / 2, -.35, t, ha='center', fontsize=12, color=[GIVEN, AUX, GOAL][i])


@cfig('C25-b')
def _():
    ax = cx_ax(6.6, 2.7, (0, 11.6), (-2.9, 0.1))
    X = [(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1)]
    f = lambda S, x: sum(x[i] for i in S) ** 2 % 3
    A = [f((0, 1, 2), x) for x in X]; B = [f((0, 1), x) for x in X]; C = [(1 - (1 - f((0, 1), x)) * (1 - f((1, 2), x))) % 3 for x in X]; O = [int(any(x)) for x in X]
    rows = [[r'$x_1x_2x_3$'] + [''.join(map(str, x)) for x in X], ['OR'] + O, ['{1,2,3}'] + A, ['{1,2}'] + B, ['{1,2}, {2,3}'] + C]
    cols = {(i, j + 1): ('#ffd7d9' if r[j] != O[j] else '#d7f5dd') for i, r in ((2, A), (3, B), (4, C)) for j in range(8)}
    cx_table(ax, [[str(t) for t in r] for r in rows], h=.56, widths=[2.6] + [1.1] * 8, cols=cols, fs=11)


@cfig('C25-c')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.1))
    for n, c in ((100, GIVEN), (400, AUX), (2500, GOAL)):
        cum = [0]; t = 0
        D = np.arange(0, 61); v = []
        tot = 2 ** n
        b = [math.comb(n, i) for i in range(n // 2 + 61)] if n < 3000 else []
        s0 = sum(b[:n // 2]); s = s0
        for d in D:
            s = s + b[n // 2 + d]; v.append(s / tot)
        ax.plot(D, v, color=c, lw=2.2, label=f'n = {n}')
        ax.plot(math.sqrt(n) / 8, v[0] + (v[int(math.sqrt(n) / 8) + 1] - v[0]) * (math.sqrt(n) / 8) / (int(math.sqrt(n) / 8) + 1), 'o', color=c, ms=6)
    ax.axhline(.65, color=GR, ls='--', lw=1.2); ax.text(59, .655, '0.65', fontsize=9.5, ha='right', va='bottom', color='#57606a')
    ax.set_ylim(.48, 1.02); ax.set_xlabel('מעלת הפולינום D', fontsize=10); ax.set_ylabel('חלק ההסכמה המרבי', fontsize=10); ax.legend(frameon=False, fontsize=10, loc='lower right'); ax.tick_params(labelsize=9)


@cfig('C25-d')
def _():
    ax = cx_ax(7.6, 2.6, (-.2, 15.2), (-1.6, 3.0))
    L = [('$AC^0$', AUX, 'זוגיות', '1981-1987'), ('$AC^0[3]$', AUX, 'זוגיות', '1987'), ('$ACC^0$', KEY, 'שפה ב-NEXP', '2010'), ('$TC^0$', GOAL, 'פתוח ל-NEXP', ''), ('$P/poly$', GOAL, 'פתוח ל-NEXP', '')]
    for i, (t, c, u, y) in enumerate(L):
        x = 1.4 + i * 3.05; cx_box(ax, x, 1.8, 2.3, 1.2, t, c=c, fs=14)
        if i < 4: ax.text(x + 1.52, 1.8, r'$\subseteq$', fontsize=15, ha='center', va='center')
        ax.text(x, .45, u, ha='center', fontsize=10.5, color=c); ax.text(x, -.3, y, ha='center', fontsize=9.5, color='#57606a')
    ax.text(7.5, -1.3, 'מתחת לכל מחלקה: דוגמה שהוכח שאינה בה, אם ידועה', ha='center', fontsize=10)
