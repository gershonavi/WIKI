# P vs NP course, unit 4: diagonalisation and undecidability


@cfig('C04-a')
def _():
    r = np.random.RandomState(7); B = r.randint(0, 2, (6, 7))
    ax = cx_ax(6.4, 4.2, (-1.7, 9.2), (-8.4, 1.1), eq=True)
    for j in range(7): ax.text(j + .5, .35, str(j), ha='center', fontsize=11, color='#57606a')
    for i in range(6):
        ax.text(-.35, -i - .5, f'$f_{i}$', ha='center', va='center', fontsize=13)
        for j in range(7):
            on = i == j
            ax.add_patch(_Re_c((j, -i - 1), 1, 1, fc='#ffd8b5' if on else 'white', ec='#c9d1d9', lw=1)); ax.text(j + .5, -i - .5, str(B[i, j]), ha='center', va='center', fontsize=13, fontweight='bold' if on else 'normal')
        ax.text(7.5, -i - .5, '...', ha='center', va='center')
    ax.text(-.35, -7.4, r'$d$', ha='center', va='center', fontsize=14, color=GOAL)
    for j in range(6):
        ax.add_patch(_Re_c((j, -7.9), 1, 1, fc='#ffe3e3', ec=GOAL, lw=1.3)); ax.text(j + .5, -7.4, str(1 - B[j, j]), ha='center', va='center', fontsize=13, color=GOAL, fontweight='bold')
    ax.text(6.6, -7.4, '...', ha='center', va='center')


@cfig('C04-b')
def _():
    ax = cx_ax(7.2, 2.9, (0, 12), (0, 4.4))
    ax.add_patch(_Bx_c((2.2, .5), 7.4, 3.3, boxstyle='round,pad=0.02,rounding_size=0.15', fc='#fafbfc', ec=INK, lw=1.5)); ax.text(2.5, 3.45, 'D', fontsize=14, fontweight='bold')
    ax.text(.55, 2.1, r'$\langle M\rangle$', fontsize=14, ha='center', va='center'); cx_arr(ax, (1.1, 2.1), (3.1, 2.1), lw=1.8)
    cx_box(ax, 4.3, 2.1, 2.2, 1.2, 'H', c=GIVEN, fs=15); ax.text(4.3, .95, r'$H(\langle M\rangle,\langle M\rangle)$', ha='center', fontsize=10.5, color=GIVEN)
    cx_arr(ax, (5.45, 2.4), (7.0, 3.0), c=AUX, lw=1.8); cx_arr(ax, (5.45, 1.8), (7.0, 1.2), c=GOAL, lw=1.8)
    ax.text(6.0, 3.05, 'עוצרת', fontsize=10, color=AUX, ha='center'); ax.text(6.0, 1.12, 'לא עוצרת', fontsize=10, color=GOAL, ha='center')
    cx_box(ax, 8.2, 3.0, 2.2, .8, 'לולאה אינסופית', c=GOAL, fs=10); cx_box(ax, 8.2, 1.2, 2.2, .8, 'עצירה', c=AUX, fs=10)


@cfig('C04-c')
def _():
    ax = cx_ax(6.8, 3.4, (-5.6, 5.6), (-2.9, 2.9))
    for cx, c, t, tx in ((-1.5, GIVEN, 'RE', -4.2), (1.5, KEY, 'co-RE', 4.2)):
        ax.add_patch(_El_c((cx, 0), 7.4, 3.9, fc=c, alpha=.13, ec='none')); ax.add_patch(_El_c((cx, 0), 7.4, 3.9, fc='none', ec=c, lw=1.8)); ax.text(tx, 1.95, t, fontsize=13, color=c, ha='center')
    ax.text(0, .25, 'שפות כריעות', ha='center', fontsize=11); ax.text(0, -.45, '(כאן נמצאת P)', ha='center', fontsize=9.5)
    ax.text(-3.6, .1, 'HALT', ha='center', fontsize=11.5, color=GIVEN); ax.text(3.6, .1, 'לא עוצרת', ha='center', fontsize=11, color=KEY)
    ax.text(0, 2.45, 'לא כאן ולא כאן: "עוצרת על כל קלט"', ha='center', fontsize=9.8, color='#57606a')


@cfig('C04-d')
def _():
    f, ax = plt.subplots(figsize=(5.6, 3.1))
    v = [1, 6, 21, 107, 47176870]
    ax.bar(range(1, 6), v, color=[GIVEN] * 4 + [GOAL], width=.6); ax.set_yscale('log'); ax.set_ylim(.6, 2e9)
    for i, x in enumerate(v): ax.text(i + 1, x * 1.6, f'{x:,}', ha='center', fontsize=10)
    ax.set_xlabel('מספר המצבים', fontsize=10); ax.set_ylabel('מספר הצעדים', fontsize=10); ax.tick_params(labelsize=9)
