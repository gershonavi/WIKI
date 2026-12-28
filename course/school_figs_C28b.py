# P vs NP course, unit 28b: ACC0 as a function of one sum; easy witnesses


@cfig('C28b-a')
def _():
    ax = cx_ax(7.8, 1.9, (-.4, 16.2), (-1.2, 2.6))
    for x, t, c, w in ((14.4, 'שער מודולו 3', KEY, 3.0), (10.3, 'נכון מודולו 3', GIVEN, 3.0), (6.1, 'נכון מודולו 9', GIVEN, 3.0), (1.7, 'סכום של שערי וגם', AUX, 3.6)): cx_box(ax, x, 1, w, 1.2, t, c=c, fs=10.5)
    for a, b in ((12.85, 11.85), (8.75, 7.65), (4.55, 3.55)): cx_arr(ax, (a, 1), (b, 1), lw=2)
    for x, t in ((12.35, '$1-S^2$'), (8.2, '$P_2$')): ax.text(x, -.35, t, fontsize=12, ha='center')
    ax.text(4.05, -.35, 'פתיחת סוגריים', fontsize=9.5, ha='center')


@cfig('C28b-b')
def _():
    ax = cx_ax(8.0, 2.1, (-.4, 16.8), (-.4, 2.9))
    B = [(15.0, 'עד שכולו קשה', GOAL), (10.9, 'מחולל, בלי מטבעות', GIVEN), (6.4, 'מעגלים קטנים ל-EXP', KEY), (1.6, 'סתירה לאלכסון', GOAL)]
    W = [2.9, 3.7, 4.0, 2.9]
    for (x, t, c), w in zip(B, W): cx_box(ax, x, 1.3, w, 1.2, t, c=c, fs=10)
    for (a, w1), (b, w2) in zip(zip([b[0] for b in B], W), list(zip([b[0] for b in B], W))[1:]): cx_arr(ax, (a - w1 / 2 - .05, 1.3), (b + w2 / 2 + .05, 1.3), lw=2)
