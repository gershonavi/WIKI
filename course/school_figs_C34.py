# P vs NP course, unit 34: the theorem of note 000139


@cfig('C34-a')
def _():
    ax = cx_ax(6.6, 3.0, (-2.6, 9.2), (-.6, 5.0)); Y = ['01', '11', '10', '00']; a = [2, 0, 3, 1]; Z = ['11', '10', '01', '11']; w = 1.7
    for j in range(4):
        x = j * w + .6
        cx_box(ax, x, 4.2, 1.2, .75, Y[j], c=GIVEN, fs=13); cx_box(ax, x, 1.6, 1.2, .75, Y[a[j]], c=AUX, fs=13); cx_box(ax, x, .4, 1.2, .75, Z[j], c=KEY, fs=13)
        cx_arr(ax, (a[j] * w + .6, 3.78), (x, 2.02), c=GR, lw=1.7)
        r = sum(int(p) * int(q) for p, q in zip(Y[a[j]], Z[j])) % 2
    for y, t in ((4.2, '$Y$'), (2.9, '$a=2,0,3,1$'), (1.6, r'$\pi Y$'), (.4, '$Z$')): ax.text(-1.3, y, t, fontsize=13, ha='center', va='center')
    ax.text(8.3, 1.0, '= 1', fontsize=16, ha='left', va='center', color=GOAL); ax.text(7.55, 1.0, r'$\langle\cdot,\cdot\rangle$', fontsize=14, ha='center', va='center')


@cfig('C34-b')
def _():
    ax = cx_ax(7.6, 3.3, (-.2, 15.4), (-.6, 5.6))
    B = [(13.2, 'ניחוש זול של זוגיות', KEY, '34'), (9.4, 'הזזת מידע זולה', GIVEN, '38'), (5.6, 'חציית סכומים', AUX, '35, 36'), (1.8, r'$V=V+\frac{1}{2}$', GOAL, '37')]
    for x, t, c, u in B: cx_box(ax, x, 3.6, 3.3, 1.3, t, c=c, fs=10.5 if '$' not in t else 14)
    for (x, _t, _c, _u), (x2, _t2, _c2, u2) in zip(B, B[1:]): cx_arr(ax, (x - 1.75, 3.6), (x2 + 1.75, 3.6), lw=2)
    for x, u in ((11.3, '38'), (7.5, '36-35'), (3.7, '37')): ax.text(x, 2.55, 'יחידה ' + u if '-' not in u else 'יחידות 35, 36', fontsize=9.5, ha='center', color='#57606a')
    ax.text(7.5, 1.2, 'כל החצים נכונים, והסוף בלתי אפשרי', fontsize=11, ha='center'); ax.text(7.5, .2, 'לכן אין ניחוש זול לכל אורך מילה', fontsize=11, ha='center', color=GOAL)
