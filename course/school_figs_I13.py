# Bioinformatics degree, unit 13: gene prediction and annotation
from matplotlib.patches import FancyBboxPatch as _Bx_iD, FancyArrowPatch as _Ar_iD, Rectangle as _R_iD


def _bx_iD(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_iD((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


def _ar_iD(ax, p, q, c=GR, lw=1.3, ls='-', rad=0.0):
    ax.add_patch(_Ar_iD(p, q, arrowstyle='-|>', mutation_scale=9, color=c, lw=lw,
                        linestyle=ls, shrinkA=3, shrinkB=3,
                        connectionstyle=f'arc3,rad={rad}'))


@fig('I13-a')
def _():
    ax = canvas(6.4, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    ax.plot([0.6, 10.4], [2.3, 2.3], color=GR, lw=1.2)
    ax.add_patch(_R_iD((1.6, 2.1), 0.5, 0.4, fc=AUX, alpha=0.5, ec=AUX, lw=1.1))
    ax.text(1.85, 2.72, 'ATG', ha='center', fontsize=8, color=AUX, family='monospace')
    ax.add_patch(_R_iD((2.1, 2.1), 6.0, 0.4, fc=GIVEN, alpha=0.3, ec=GIVEN, lw=1.1))
    ax.add_patch(_R_iD((8.1, 2.1), 0.5, 0.4, fc=GOAL, alpha=0.5, ec=GOAL, lw=1.1))
    ax.text(8.35, 2.72, 'TAA', ha='center', fontsize=8, color=GOAL, family='monospace')
    ax.text(5.1, 2.3, 'מסגרת קריאה פתוחה — מאות קודונים', ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 1.3, 'בגנום חיידקי אין אינטרונים, וכ-90% מהרצף מקודד', ha='center',
            fontsize=8.5, color=INK)
    ax.text(5.5, 0.75, 'לכן מסגרת ארוכה היא עדות חזקה — ההסתברות למקרה נופלת אקספוננציאלית',
            ha='center', fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.25, 'ומוסיפים שני אותות: שימוש בקודונים, ואתר הקישור לריבוזום',
            ha='center', fontsize=8, color=AUX)


@fig('I13-b')
def _():
    ax = canvas(6.6, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.8); ax.set_aspect('auto')
    sts = [('בין-גני', GR, 1.3), ('אקסון\nראשון', GIVEN, 3.4), ('אינטרון', KEY, 5.5),
           ('אקסון\nפנימי', GIVEN, 7.6), ('אקסון\nאחרון', AUX, 9.7)]
    for lab, c, x in sts:
        _bx_iD(ax, x, 2.6, 1.8, 0.95, lab, c, 8)
    for i in range(4):
        _ar_iD(ax, (sts[i][2] + 0.95, 2.6), (sts[i + 1][2] - 0.95, 2.6))
    _ar_iD(ax, (7.6, 2.1), (5.5, 2.1), KEY, 1.2, rad=0.35)
    ax.text(6.55, 1.45, 'אקסון ← אינטרון ← אקסון, שוב ושוב', ha='center', fontsize=8, color=KEY)
    ax.text(5.5, 0.75, 'המצבים הם חלקי הגן; המעברים מקודדים את דקדוק מבנה הגן',
            ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.25, 'וויטרבי מוצא את הפירוק הסביר ביותר של הרצף כולו', ha='center',
            fontsize=8, color=GOAL)


@fig('I13-c')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.08, 1)
    rows = [('ab initio', 'מהרצף בלבד, מודל מאומן', 'מהיר; שגיאות בגבולות', GIVEN),
            ('מבוסס עדויות', 'יישור RNA-seq וחלבונים', 'מדויק; דורש נתונים', AUX),
            ('השוואתי', 'אזורים שמורים בין מינים', 'מגלה גנים חדשים', KEY),
            ('קונצנזוס', 'שילוב של כולם', 'התקן בפועל', GOAL)]
    ax.text(0.5, 0.95, 'שלוש אסטרטגיות וצירופן', ha='center', fontsize=9.5, color=INK)
    for i, (n, how, note, c) in enumerate(rows):
        y = 0.76 - i * 0.2
        ax.text(0.04, y, n, fontsize=9, color=c, va='center',
                **({'family': 'monospace'} if n.isascii() else {}))
        ax.text(0.30, y, how, fontsize=8.5, color=INK, va='center')
        ax.text(0.68, y, note, fontsize=8.5, color=GR, va='center')


@fig('I13-e1')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    L = np.arange(1, 400)
    p = (61 / 64.0) ** L
    ax.semilogy(L, p, color=GIVEN, lw=2)
    ax.axhline(1 / 4.6e6, color=GOAL, ls='--', lw=1.3)
    ax.text(200, 1 / 2e6, 'אחת לגנום חיידקי', fontsize=8, color=GOAL)
    ax.set_xlabel('אורך המסגרת (קודונים)', fontsize=9)
    ax.set_ylabel('הסתברות שלא יופיע קודון עצירה', fontsize=9)
    ax.grid(alpha=0.25, which='both'); ax.tick_params(labelsize=8); ax.set_ylim(1e-12, 1.5)


@fig('I13-e2')
def _():
    ax = canvas(6.6, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    ax.plot([0.6, 10.4], [2.9, 2.9], color=GR, lw=1.1)
    for x, w in ((1.2, 1.4), (4.6, 1.2), (8.0, 1.6)):
        ax.add_patch(_R_iD((x, 2.7), w, 0.4, fc=GIVEN, alpha=0.35, ec=GIVEN, lw=1.1))
    ax.text(5.5, 3.35, 'גנום', ha='center', fontsize=8.5, color=GR)
    for i, (x1, x2, y) in enumerate(((2.2, 4.8, 2.1), (5.4, 8.4, 1.6), (2.4, 5.0, 1.1))):
        ax.plot([x1, x1 + 0.5], [y, y], color=GOAL, lw=4, solid_capstyle='butt')
        ax.plot([x2 - 0.5, x2], [y, y], color=GOAL, lw=4, solid_capstyle='butt')
        ax.plot([x1 + 0.5, x2 - 0.5], [y, y], color=GOAL, lw=0.9, ls='--')
    ax.text(5.5, 0.6, 'קריאה שחוצה צומת שחבור היא עדות ישירה לגבולות האקסון',
            ha='center', fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.15, 'ולכן ניבוי מבוסס עדויות מדויק בהרבה מניבוי מהרצף בלבד',
            ha='center', fontsize=8, color=INK)


@fig('I13-y1')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    cods = ['CTG', 'TTA', 'CTA', 'CTT', 'TTG', 'CTC']
    ec = [0.50, 0.13, 0.04, 0.10, 0.13, 0.10]
    hs = [0.40, 0.07, 0.07, 0.13, 0.13, 0.20]
    x = np.arange(len(cods)); w = 0.38
    ax.bar(x - w / 2, ec, w, color=GIVEN, alpha=0.85, label='E. coli')
    ax.bar(x + w / 2, hs, w, color=KEY, alpha=0.85, label='אדם')
    ax.set_xticks(x); ax.set_xticklabels(cods, fontsize=8.5, family='monospace')
    ax.set_ylabel('שיעור מקודוני לאוצין', fontsize=9)
    ax.legend(fontsize=8); ax.tick_params(labelsize=8); ax.grid(alpha=0.2, axis='y')


@fig('I13-y2')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    lv = ['נוקלאוטיד', 'אקסון', 'גן שלם']
    ab = [0.95, 0.78, 0.45]
    ev = [0.98, 0.92, 0.75]
    y = np.arange(3); h = 0.36
    ax.barh(y - h / 2, ab, h, color=GIVEN, alpha=0.85, label='ab initio')
    ax.barh(y + h / 2, ev, h, color=AUX, alpha=0.85, label='מבוסס עדויות')
    ax.set_yticks(y); ax.set_yticklabels(lv, fontsize=8.5)
    ax.set_xlabel('דיוק משוער', fontsize=9); ax.set_xlim(0, 1.05)
    ax.legend(fontsize=8); ax.tick_params(labelsize=8); ax.grid(alpha=0.2, axis='x')


@fig('I13-y3')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    steps = [('מיסוך\nחזרות', GR), ('ניבוי\nגנים', GIVEN), ('יישור\nעדויות', AUX),
             ('קונצנזוס', KEY), ('אנוטציה\nתפקודית', GOAL)]
    for i, (lab, c) in enumerate(steps):
        _bx_iD(ax, 1.2 + i * 2.2, 2.4, 1.8, 1.0, lab, c, 8)
        if i:
            _ar_iD(ax, (0.2 + i * 2.2, 2.4), (0.35 + i * 2.2, 2.4))
    ax.text(5.5, 1.1, 'בלי מיסוך חזרות, המנבא "ימצא" גנים בתוך טרנספוזונים',
            ha='center', fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.55, 'והאנוטציה התפקודית נעשית בהעברה מהומולוגים — ולכן יורשת גם שגיאות',
            ha='center', fontsize=8, color=INK)
