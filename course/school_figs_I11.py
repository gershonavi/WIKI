# Bioinformatics degree, unit 11: molecular phylogenetics
from matplotlib.patches import FancyBboxPatch as _Bx_iB, FancyArrowPatch as _Ar_iB, Rectangle as _R_iB


def _bx_iB(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_iB((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


def _ar_iB(ax, p, q, c=GR, lw=1.3, ls='-'):
    ax.add_patch(_Ar_iB(p, q, arrowstyle='-|>', mutation_scale=10, color=c, lw=lw,
                        linestyle=ls, shrinkA=2, shrinkB=2))


def _clade(ax, segs, c=INK, lw=1.6):
    for (x1, y1, x2, y2) in segs:
        ax.plot([x1, x2], [y1, y2], color=c, lw=lw, solid_capstyle='round')


@fig('I11-a')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.8); ax.set_aspect('auto')
    ax.text(2.6, 3.5, 'עץ מושרש', ha='center', fontsize=9, color=GIVEN)
    _clade(ax, [(0.7, 1.9, 1.5, 1.9), (1.5, 1.0, 1.5, 2.8), (1.5, 2.8, 2.6, 2.8),
                (2.6, 2.4, 2.6, 3.1), (2.6, 3.1, 3.6, 3.1), (2.6, 2.4, 3.6, 2.4),
                (1.5, 1.0, 3.6, 1.0)])
    for y, lab in ((3.1, 'A'), (2.4, 'B'), (1.0, 'C')):
        ax.text(3.8, y, lab, fontsize=9, color=INK, va='center')
    ax.text(0.55, 1.6, 'שורש', fontsize=8, color=GOAL, ha='center')
    ax.text(8.4, 3.5, 'אותו עץ, לא מושרש', ha='center', fontsize=9, color=KEY)
    _clade(ax, [(6.6, 2.0, 7.8, 2.0), (7.8, 2.0, 8.7, 2.8), (7.8, 2.0, 8.7, 1.2),
                (6.6, 2.0, 6.0, 2.7), (6.6, 2.0, 6.0, 1.3)])
    for x, y, lab in ((8.9, 2.85, 'A'), (8.9, 1.15, 'B'), (5.75, 2.75, 'C'), (5.75, 1.25, 'D')):
        ax.text(x, y, lab, fontsize=9, color=INK, va='center')
    ax.text(5.5, 0.45, 'בלי שורש העץ מתאר קרבה בלבד — אין בו כיוון זמן',
            ha='center', fontsize=8.5, color=GOAL)


@fig('I11-b')
def _():
    ax = canvas(6.4, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.2); ax.set_aspect('auto')
    names = ['A', 'B', 'C', 'D']
    D = [[0, 2, 7, 8], [2, 0, 7, 8], [7, 7, 0, 3], [8, 8, 3, 0]]
    for j, n in enumerate(names):
        ax.text(1.5 + j * 0.7, 3.7, n, ha='center', fontsize=9, color=GIVEN)
        ax.text(0.9, 3.2 - j * 0.6, n, ha='center', fontsize=9, color=GIVEN)
    for i in range(4):
        for j in range(4):
            v = D[i][j]
            ax.add_patch(_R_iB((1.5 + j * 0.7 - 0.3, 3.2 - i * 0.6 - 0.24), 0.6, 0.48,
                               fc=(KEY if v and v <= 3 else GIVEN), alpha=(0.3 if v and v <= 3 else 0.1),
                               ec=GR, lw=0.7))
            ax.text(1.5 + j * 0.7, 3.2 - i * 0.6, str(v), ha='center', va='center',
                    fontsize=8.5, color=INK)
    _ar_iB(ax, (4.6, 2.2), (5.6, 2.2), GOAL, 1.6)
    _clade(ax, [(6.4, 2.2, 7.2, 2.2), (7.2, 1.4, 7.2, 3.0), (7.2, 3.0, 8.2, 3.0),
                (7.2, 1.4, 8.2, 1.4), (8.2, 2.7, 8.2, 3.3), (8.2, 3.3, 9.0, 3.3),
                (8.2, 2.7, 9.0, 2.7), (8.2, 1.1, 8.2, 1.7), (8.2, 1.7, 9.0, 1.7),
                (8.2, 1.1, 9.0, 1.1)])
    for y, lab in ((3.3, 'A'), (2.7, 'B'), (1.7, 'C'), (1.1, 'D')):
        ax.text(9.2, y, lab, fontsize=9, color=INK, va='center')
    ax.text(5.5, 0.4, 'שיטות מרחק מצמצמות את הנתונים למטריצה — מהיר, אך מאבד מידע על אתרים',
            ha='center', fontsize=8.5, color=INK)


@fig('I11-c')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.8))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.1, 1)
    ax.text(0.05, 0.93, 'שיטה', fontsize=8.5, color=GR)
    ax.text(0.33, 0.93, 'בסיס', fontsize=8.5, color=GR)
    ax.text(0.60, 0.93, 'מהירות', fontsize=8.5, color=GR)
    ax.text(0.80, 0.93, 'דיוק', fontsize=8.5, color=GR)
    rows = [('UPGMA', 'מרחקים', 'מהיר מאוד', 'נמוך', GR),
            ('צירוף שכן', 'מרחקים', 'מהיר', 'בינוני', GIVEN),
            ('מקסימום חסכנות', 'אתרים', 'בינוני', 'בינוני', KEY),
            ('נראות מקסימלית', 'אתרים + מודל', 'איטי', 'גבוה', AUX),
            ('בייסיאני', 'אתרים + מודל', 'איטי מאוד', 'גבוה', AUX)]
    for i, (n, b, s, a, c) in enumerate(rows):
        y = 0.78 - i * 0.165
        ax.text(0.05, y, n, fontsize=8.5, color=c, va='center')
        ax.text(0.33, y, b, fontsize=8.5, color=INK, va='center')
        ax.text(0.60, y, s, fontsize=8.5, color=INK, va='center')
        ax.text(0.80, y, a, fontsize=8.5, color=INK, va='center')
    ax.text(0.5, -0.06, 'שיטות מרחק לעצים גדולים; נראות ובייסיאני לפרסום',
            ha='center', fontsize=8, color=GOAL)


@fig('I11-e1')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.8); ax.set_aspect('auto')
    ax.text(5.5, 3.5, 'הנוסחה של צירוף השכן', ha='center', fontsize=9.5, color=INK)
    ax.text(5.5, 2.8, 'Q(i,j) = d(i,j) − u(i) − u(j)', ha='center', fontsize=12,
            family='monospace', color=GOAL)
    ax.text(5.5, 2.1, 'u(i) = סכום מרחקי i מכולם, מנורמל', ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 1.45, 'בלי התיקון: מצרפים את הקרובים — וזו בדיוק הטעות של UPGMA',
            ha='center', fontsize=8.5, color=GR)
    ax.text(5.5, 0.9, 'עם התיקון: מצרפים את הזוג שמקטין את אורך העץ הכולל',
            ha='center', fontsize=8.5, color=AUX)
    ax.text(5.5, 0.3, 'ולכן טקסון שרחוק מכולם אינו נענש על כך שהוא רחוק גם משכנו',
            ha='center', fontsize=8, color=INK)


@fig('I11-e2')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.8); ax.set_aspect('auto')
    ax.text(2.8, 3.5, 'העץ האמיתי', ha='center', fontsize=9, color=AUX)
    _clade(ax, [(0.8, 2.0, 1.6, 2.0), (1.6, 1.2, 1.6, 2.8), (1.6, 2.8, 2.2, 2.8),
                (2.2, 2.5, 2.2, 3.1), (2.2, 3.1, 4.4, 3.1), (2.2, 2.5, 2.7, 2.5),
                (1.6, 1.2, 2.2, 1.2), (2.2, 0.9, 2.2, 1.5), (2.2, 1.5, 4.4, 1.5),
                (2.2, 0.9, 2.7, 0.9)])
    for y, lab, c in ((3.1, 'A (ענף ארוך)', GOAL), (2.5, 'B', INK),
                      (1.5, 'C (ענף ארוך)', GOAL), (0.9, 'D', INK)):
        ax.text(4.6, y, lab, fontsize=8, color=c, va='center')
    ax.text(8.4, 3.5, 'מה שחסכנות מחזירה', ha='center', fontsize=9, color=GOAL)
    _clade(ax, [(6.2, 2.0, 7.0, 2.0), (7.0, 1.2, 7.0, 2.8), (7.0, 2.8, 7.6, 2.8),
                (7.6, 2.5, 7.6, 3.1), (7.6, 3.1, 8.6, 3.1), (7.6, 2.5, 8.6, 2.5),
                (7.0, 1.2, 7.6, 1.2), (7.6, 0.9, 7.6, 1.5), (7.6, 1.5, 8.6, 1.5),
                (7.6, 0.9, 8.6, 0.9)])
    for y, lab, c in ((3.1, 'A', GOAL), (2.5, 'C', GOAL), (1.5, 'B', INK), (0.9, 'D', INK)):
        ax.text(8.8, y, lab, fontsize=8.5, color=c, va='center')
    ax.text(5.5, 0.25, 'שני ענפים ארוכים צוברים שינויים מקבילים ונראים קרובים — בטעות',
            ha='center', fontsize=8.5, color=GOAL)


@fig('I11-y1')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(0, 4.2)
    _clade(ax, [(1.0, 2.1, 2.2, 2.1), (2.2, 1.1, 2.2, 3.1), (2.2, 3.1, 3.6, 3.1),
                (3.6, 2.7, 3.6, 3.5), (3.6, 3.5, 5.6, 3.5), (3.6, 2.7, 5.6, 2.7),
                (2.2, 1.1, 3.6, 1.1), (3.6, 0.7, 3.6, 1.5), (3.6, 1.5, 5.6, 1.5),
                (3.6, 0.7, 5.6, 0.7)])
    for y, lab in ((3.5, 'A'), (2.7, 'B'), (1.5, 'C'), (0.7, 'D')):
        ax.text(5.8, y, lab, fontsize=9, color=INK, va='center')
    for x, y, v, c in ((2.3, 2.25, '98', AUX), (3.7, 3.25, '99', AUX), (3.7, 1.25, '54', GOAL)):
        ax.text(x, y, v, fontsize=8.5, color=c)
    ax.text(7.9, 2.6, 'מעל 95 — תמיכה גבוהה', fontsize=8.5, color=AUX, ha='center')
    ax.text(7.9, 2.0, 'מתחת ל-70 — אין לפרש', fontsize=8.5, color=GOAL, ha='center')
    ax.text(5.0, 0.15, 'בוטסטרפ מודד יציבות כלפי דגימת העמודות — לא נכונות',
            ha='center', fontsize=8, color=INK)


@fig('I11-y2')
def _():
    ax = canvas(6.2, 2.8)
    ax.set_xlim(0, 10); ax.set_ylim(0, 3.8); ax.set_aspect('auto')
    _clade(ax, [(1.2, 2.0, 2.4, 2.0), (2.4, 0.8, 2.4, 3.2), (2.4, 3.2, 4.0, 3.2),
                (4.0, 2.8, 4.0, 3.6), (4.0, 3.6, 5.6, 3.6), (4.0, 2.8, 5.6, 2.8),
                (2.4, 0.8, 5.6, 0.8)])
    for y, lab, c in ((3.6, 'מין א', INK), (2.8, 'מין ב', INK), (0.8, 'קבוצת חוץ', GOAL)):
        ax.text(5.8, y, lab, fontsize=8.5, color=c, va='center')
    ax.text(1.05, 1.7, 'שורש', fontsize=8, color=GOAL, ha='center')
    ax.text(8.2, 2.6, 'קבוצת חוץ קרובה מדי —\nלא תשריש היטב', fontsize=8, color=INK, ha='center')
    ax.text(8.2, 1.5, 'רחוקה מדי — ענף ארוך\nומשיכת ענפים', fontsize=8, color=GOAL, ha='center')


@fig('I11-y3')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.8); ax.set_aspect('auto')
    ax.text(2.8, 3.5, 'עץ המינים', ha='center', fontsize=9, color=GIVEN)
    _clade(ax, [(0.9, 2.0, 1.8, 2.0), (1.8, 1.1, 1.8, 2.9), (1.8, 2.9, 2.8, 2.9),
                (2.8, 2.5, 2.8, 3.3), (2.8, 3.3, 4.2, 3.3), (2.8, 2.5, 4.2, 2.5),
                (1.8, 1.1, 4.2, 1.1)], GIVEN)
    for y, lab in ((3.3, 'אדם'), (2.5, 'שימפנזה'), (1.1, 'עכבר')):
        ax.text(4.4, y, lab, fontsize=8, color=INK, va='center')
    ax.text(8.4, 3.5, 'עץ של גן מסוים', ha='center', fontsize=9, color=GOAL)
    _clade(ax, [(6.3, 2.0, 7.2, 2.0), (7.2, 1.1, 7.2, 2.9), (7.2, 2.9, 8.2, 2.9),
                (8.2, 2.5, 8.2, 3.3), (8.2, 3.3, 9.4, 3.3), (8.2, 2.5, 9.4, 2.5),
                (7.2, 1.1, 9.4, 1.1)], GOAL)
    for y, lab in ((3.3, 'אדם'), (2.5, 'עכבר'), (1.1, 'שימפנזה')):
        ax.text(9.6, y, lab, fontsize=8, color=INK, va='center')
    ax.text(5.5, 0.35, 'עץ גן אינו עץ מינים: הכפלות, איבוד גנים ומיון שושלות משנים אותו',
            ha='center', fontsize=8.5, color=INK)
