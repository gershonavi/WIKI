# P vs NP course, unit 39: consequences, barriers and what Lean checks


@cfig('C39-a')
def _():
    ax = cx_ax(7.4, 3.2, (-.3, 14.2), (-.9, 4.6))
    def block(x, y, w, h, t, c): ax.add_patch(_Re_c((x, y), w, h, fc=c, alpha=.2, ec=c, lw=1.6)); ax.text(x + w / 2, y + h / 2, t, fontsize=14, ha='center', va='center')
    ax.text(3.0, 4.2, 'כל המטריצה: מזיזים מילים', fontsize=10.5, ha='center', color=GOAL); ax.text(10.7, 4.2, 'רק הכפל: מזיזים ביטים', fontsize=10.5, ha='center', color=AUX)
    block(.2, 1.6, 2.4, 1.2, r'$Z^T$', KEY); block(3.0, .6, 1.2, 3.2, r'$\pi Y$', GOAL); ax.text(4.7, 2.2, '$=$', fontsize=17, ha='center', va='center'); block(5.2, 1.6, 1.2, 1.2, '$M$', INK)
    block(7.9, 1.6, 2.4, 1.2, r'$Z^T$', KEY); block(10.9, .6, .3, 3.2, '', AUX); ax.text(11.05, .1, r'$\pi(Yu)$', fontsize=13, ha='center', color=AUX); ax.text(11.9, 2.2, '$=$', fontsize=17, ha='center', va='center'); block(12.5, 1.6, .3, 1.2, '', INK); ax.text(12.65, 1.1, '$Mu$', fontsize=13, ha='center')


@cfig('C39-b')
def _():
    ax = cx_ax(7.4, 2.6, (-.2, 14.4), (-.5, 4.2))
    cx_box(ax, 11.9, 2.4, 4.0, 1.3, 'הטענה במאמר, במילים', c=KEY, fs=10.5); cx_box(ax, 6.6, 2.4, 3.4, 1.3, 'הטענה בקוד', c=GIVEN, fs=10.5); cx_box(ax, 1.8, 2.4, 3.2, 1.3, 'הוכחה בקוד', c=AUX, fs=10.5)
    cx_arr(ax, (9.85, 2.4), (8.35, 2.4), both=True, lw=2); cx_arr(ax, (4.85, 2.4), (3.45, 2.4), both=True, lw=2)
    ax.text(9.1, 1.1, 'אדם קורא', fontsize=10.5, ha='center', color=KEY); ax.text(9.1, .45, '240 שורות', fontsize=9.5, ha='center', color='#57606a'); ax.text(4.15, 1.1, 'הגרעין של Lean', fontsize=10.5, ha='center', color=AUX); ax.text(4.15, .45, 'שלוש אקסיומות', fontsize=9.5, ha='center', color='#57606a')


@cfig('C39-c')
def _():
    ax = cx_ax(7.4, 2.4, (-.4, 14.6), (-1.3, 3.2)); ax.plot([0, 14], [1, 1], color=INK, lw=1.6)
    for x, t, c, up in ((1.0, '$n$', INK, 1), (2.0, r'$n(\log n)^c$', GOAL, 0), (4.4, r'$n\log n$', INK, 1), (6.4, '$n^2$', INK, 1), (9.3, r'$n^{\log n}$', KEY, 1), (12.6, r'$2^n/n$', INK, 1)):
        ax.plot([x, x], [.8, 1.2], color=c, lw=2); ax.text(x, 1.7 if up else .2, t, fontsize=14, ha='center', va='center', color=c)
    ax.text(2.0, -.5, 'כאן אנחנו', fontsize=10, ha='center', color=GOAL); ax.text(10.4, .2, 'על-פולינומי, לבעיה ב-NP: לא ידוע', fontsize=10, ha='center', color=KEY); ax.text(12.6, 2.6, 'רוב הפונקציות', fontsize=9.5, ha='center', color='#57606a')
