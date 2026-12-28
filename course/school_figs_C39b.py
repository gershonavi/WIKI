# P vs NP course, unit 39b: harder to solve than to check


@cfig('C39b-a')
def _():
    ax = cx_ax(8.0, 2.9, (-.6, 16.4), (-1.3, 4.9))
    cx_box(ax, 14.0, 3.6, 3.6, 1.1, 'מנחש של u', c=KEY, fs=11); cx_box(ax, 8.0, 3.6, 4.4, 1.1, 'צירוף מדרגה גבוהה', c=GIVEN, fs=11); cx_box(ax, 1.9, 3.6, 3.9, 1.1, 'מנחש תמורות', c=GOAL, fs=11)
    cx_arr(ax, (12.1, 3.6), (10.3, 3.6), lw=2); cx_arr(ax, (5.7, 3.6), (4.0, 3.6), lw=2)
    ax.text(11.2, 4.55, 'למה 1', fontsize=10, ha='center', color='#57606a'); ax.text(4.85, 4.55, 'שינוי בסיס', fontsize=10, ha='center', color='#57606a')
    for x, w, h, t, c in ((1.1, 1.1, 2.6, '$Z$', AUX), (3.6, 1.1, 2.6, '$\\pi Y$', AUX), (8.0, 1.5, 1.5, '$M$', GIVEN)):
        ax.add_patch(_Re_c((x - w / 2, .75 - h / 2), w, h, fc='white', ec='none', zorder=1)); ax.add_patch(_Re_c((x - w / 2, .75 - h / 2), w, h, fc=c, alpha=.15, ec=c, lw=1.4, zorder=2)); ax.text(x, .75, t, fontsize=14, ha='center', va='center', zorder=4)
    cx_arr(ax, (4.5, .75), (7.0, .75), lw=1.6); cx_arr(ax, (8.0, 1.6), (8.0, 2.95), lw=1.6)
    ax.text(5.8, 1.1, 'כפל', fontsize=10, ha='center', color='#57606a')
