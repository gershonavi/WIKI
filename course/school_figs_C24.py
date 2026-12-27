# P vs NP course, unit 24: relativisation


@cfig('C24-a')
def _():
    ax = cx_ax(6.8, 2.6, (-.3, 11.6), (-.3, 4.2))
    cx_box(ax, 2.4, 2.1, 3.4, 2.0, 'מכונה', c=GIVEN, fs=12); cx_box(ax, 9.2, 2.1, 3.4, 2.0, 'אורקל A', c=INK, fs=12, a=.75, tc='white')
    cx_arr(ax, (4.2, 2.6), (7.4, 2.6), c=KEY, lw=1.8); ax.text(5.8, 2.9, r'$y\in A?$', fontsize=13, ha='center', color=KEY)
    cx_arr(ax, (7.4, 1.6), (4.2, 1.6), c=AUX, lw=1.8); ax.text(5.8, .95, 'כן או לא, בצעד אחד', fontsize=10, ha='center', color=AUX)


@cfig('C24-b')
def _():
    ax = cx_ax(7.4, 2.7, (-1.6, 16.3), (-1.4, 3.6))
    q = {2, 5, 7, 11, 14}
    for y, t, hid in ((2.2, 'תשובת המכונה: "לא"', 9), (.3, 'תשובת המכונה: "כן"', None)):
        for i in range(16):
            c = GOAL if i == hid else ('#d6e6ff' if i in q else 'white')
            ax.add_patch(_Re_c((i, y), 1, .85, fc=c, ec=INK, lw=1)); ax.text(i + .5, y + .42, format(i, '04b'), ha='center', va='center', fontsize=6.8, color='white' if i == hid else INK)
        ax.text(8, y + 1.05, t, ha='center', fontsize=10)
    ax.text(8, -.55, 'כחול: מילים שהמכונה שאלה עליהן. אדום: מילה שהוכנסה ל-B, במקום שלא נשאל', ha='center', fontsize=9.5)


@cfig('C24-c')
def _():
    ax = cx_ax(7.2, 2.8, (0, 13), (0, 4.6))
    for x, t, u, c in ((3.2, r'$A=TQBF$', r'$P^A=NP^A$', AUX), (9.8, r'$B$', r'$P^B\neq NP^B$', GOAL)):
        ax.add_patch(_El_c((x, 2.3), 5.6, 3.9, fc=c, alpha=.12, ec=c, lw=1.7)); ax.text(x, 3.3, t, ha='center', fontsize=14, color=c); ax.text(x, 1.9, u, ha='center', fontsize=16)
    ax.text(6.5, .1, 'טיעון שעובד בכל עולם אינו יכול להכריע', ha='center', fontsize=10.5)
