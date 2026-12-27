# P vs NP course, unit 1: problem, algorithm, input size
from itertools import combinations as _comb_c01

C01_CLUES = {(0, 0), (0, 3), (3, 1), (3, 2)}


@cfig('C01-a')
def _():
    ax = cx_ax(7.2, 3.3, (0, 11.4), (-0.7, 5))
    sol = [[1, 2, 3, 4], [3, 4, 1, 2], [2, 1, 4, 3], [4, 3, 2, 1]]
    clue = C01_CLUES
    for bx, full in ((0.3, False), (7.0, True)):
        for i in range(4):
            for j in range(4):
                g = (i, j) in clue
                ax.add_patch(_Re_c((bx + j, 3 - i), 1, 1, fc='#e7f0ff' if g else 'white', ec='#c9d1d9', lw=0.8))
                if g or full:
                    ax.text(bx + j + .5, 3.5 - i, sol[i][j], ha='center', va='center', fontsize=15, color=GIVEN if g else GOAL)
        for k in (0, 2, 4):
            ax.plot([bx + k] * 2, [0, 4], color=INK, lw=2); ax.plot([bx, bx + 4], [k] * 2, color=INK, lw=2)
    cx_arr(ax, (4.6, 2.5), (6.7, 2.5), c=GOAL, lw=2); ax.text(5.65, 2.85, 'לפתור', ha='center', fontsize=11, color=GOAL)
    cx_arr(ax, (6.7, 1.3), (4.6, 1.3), c=AUX, lw=2); ax.text(5.65, 0.8, 'לבדוק', ha='center', fontsize=11, color=AUX)
    ax.text(2.3, 4.35, 'חידה', ha='center', fontsize=11); ax.text(9, 4.35, 'פתרון מוצע', ha='center', fontsize=11)





@cfig('C01-b')
def _():
    a = [12, 17, 23, 31, 38]
    subs = [c for r in range(6) for c in _comb_c01(a, r)]
    ax = cx_ax(7.6, 4.3, (0, 8), (0, 8.4))
    for k, c in enumerate(subs):
        i, j = k % 8, k // 8
        hit = sum(c) == 66
        x, y = j * 2, 7.6 - i
        ax.add_patch(_Re_c((x + .05, y - .42), 1.9, .86, fc='#dff3e4' if hit else 'white', ec=AUX if hit else '#c9d1d9', lw=2 if hit else .9))
        ax.text(x + .14, y, '+'.join(map(str, c)) if c else '(empty)', fontsize=7.6, va='center', ha='left', color=INK)
        ax.text(x + 1.86, y, str(sum(c)), fontsize=9.5, va='center', ha='right', color=AUX if hit else GOAL, fontweight='bold')


@cfig('C01-c')
def _():
    f, ax = plt.subplots(figsize=(6.4, 3.3))
    n = np.arange(4, 129)
    ax.semilogy(n, 2 ** (n / 2), color=GOAL, lw=2.3, label=r'$\sqrt{N}=2^{n/2}$')
    ax.semilogy(n, n ** 2.0, color=GIVEN, lw=2.3, label=r'$n^2$')
    ax.axhline(3.2e16, color=GR, ls='--', lw=1); ax.text(5, 7e16, 'שנה במיליארד צעדים לשנייה', fontsize=9, color='#57606a', ha='left')
    ax.set_xlabel('מספר הביטים n', fontsize=10); ax.set_ylabel('מספר הצעדים', fontsize=10); ax.legend(frameon=False, fontsize=11, loc='center right', bbox_to_anchor=(1.0, 0.42))
    ax.set_xlim(4, 128); ax.tick_params(labelsize=9)


@cfig('C01-d')
def _():
    ax = cx_ax(7.2, 3.3, (-6, 93), (-6.6, 0.9))
    lo, hi, k = 2, 91, 0
    while lo < hi:
        m = (lo + hi) // 2
        yes = 7 <= m
        ax.plot([lo, hi], [-k, -k], color=GIVEN, lw=5, solid_capstyle='butt', alpha=.45)
        ax.scatter([m], [-k], color=AUX if yes else GOAL, s=40, zorder=4)
        ax.text(m, -k + .28, f'{m}: ' + ('כן' if yes else 'לא'), fontsize=9, ha='center', color=AUX if yes else GOAL)
        ax.text(-2, -k, f'{k + 1}', fontsize=10, ha='center', va='center')
        if yes: hi = m
        else: lo = m + 1
        k += 1
    ax.plot([lo], [-k], 's', color=KEY, ms=9); ax.text(lo + 3, -k, 'd = 7', fontsize=11, va='center', color=KEY)
