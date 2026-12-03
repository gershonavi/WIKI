# Bioinformatics degree, unit 18: variant calling
from matplotlib.patches import FancyBboxPatch as _Bx_iJ, FancyArrowPatch as _Ar_iJ, Rectangle as _R_iJ


def _bx_iJ(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_iJ((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


def _ar_iJ(ax, p, q, c=GR, lw=1.3, ls='-'):
    ax.add_patch(_Ar_iJ(p, q, arrowstyle='-|>', mutation_scale=10, color=c, lw=lw,
                        linestyle=ls, shrinkA=3, shrinkB=3))


@fig('I18-a')
def _():
    ax = canvas(6.4, 3.0)
    ax.set_xlim(0, 12.6); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    ref = 'ACGTACGTAC'
    for i, ch in enumerate(ref):
        ax.text(2.4 + i * 0.6, 3.6, ch, ha='center', fontsize=10, family='monospace', color=GR)
    ax.text(1.3, 3.6, 'ייחוס', ha='center', fontsize=8.5, color=GR)
    rng = np.random.default_rng(5)
    for r in range(8):
        y = 3.1 - r * 0.33
        alt = r < 4
        for i, ch in enumerate(ref):
            c2 = ch
            if i == 5 and alt:
                c2 = 'T'
            col = GOAL if (i == 5 and alt) else INK
            ax.text(2.4 + i * 0.6, y, c2, ha='center', fontsize=9, family='monospace', color=col)
    ax.add_patch(_R_iJ((2.4 + 5 * 0.6 - 0.3, 0.55), 0.6, 3.3, fc=GOAL, alpha=0.1, ec=GOAL, lw=1.0))
    ax.text(10.4, 2.4, '4 קריאות עם T\n4 קריאות עם C', ha='center', fontsize=8.5, color=INK)
    ax.text(10.4, 1.4, 'כ-50% → הטרוזיגוט', ha='center', fontsize=8.5, color=GOAL)
    ax.text(6.3, 0.2, 'השאלה אינה אם יש הבדל, אלא אם ההבדל אמיתי', ha='center',
            fontsize=8.5, color=INK)


@fig('I18-b')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    af = np.linspace(0, 1, 200)
    import math as _m
    n, k = 20, 10
    L = np.array([_m.comb(n, k) * p ** k * (1 - p) ** (n - k) for p in af])
    ax.plot(af, L / L.max(), color=GIVEN, lw=2)
    for p, lab, c in ((0.0, '0/0', GR), (0.5, '0/1', GOAL), (1.0, '1/1', GR)):
        ax.axvline(p, color=c, ls='--', lw=1.2)
        ax.text(p, 1.06, lab, ha='center', fontsize=9, color=c)
    ax.set_xlabel('שיעור האלל החלופי', fontsize=9)
    ax.set_ylabel('נראות יחסית', fontsize=9)
    ax.set_ylim(0, 1.2); ax.grid(alpha=0.25); ax.tick_params(labelsize=8)
    ax.set_title('10 מתוך 20 קריאות: הגנוטיפ ההטרוזיגוטי הוא הסביר', fontsize=9)


@fig('I18-c')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    x = np.linspace(0, 1, 300)
    germ = np.exp(-((x - 0.5) / 0.06) ** 2) + np.exp(-((x - 1.0) / 0.05) ** 2)
    som = np.exp(-((x - 0.12) / 0.05) ** 2) * 0.8 + np.exp(-((x - 0.3) / 0.07) ** 2) * 0.5
    ax.plot(x, germ, color=GIVEN, lw=2, label='גרמינלי')
    ax.plot(x, som, color=GOAL, lw=2, label='סומטי (גידול)')
    ax.set_xlabel('שיעור האלל בקריאות', fontsize=9); ax.set_ylabel('שכיחות', fontsize=9)
    ax.legend(fontsize=8); ax.grid(alpha=0.25); ax.tick_params(labelsize=8); ax.set_yticks([])


@fig('I18-e1')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.06, 1)
    ax.text(0.5, 0.94, 'רשומת VCF', ha='center', fontsize=9.5, color=INK)
    row1 = [('CHROM', 'chr7'), ('POS', '140753336'), ('REF', 'A'), ('ALT', 'T'),
            ('QUAL', '980'), ('FILTER', 'PASS')]
    row2 = [('INFO', 'DP=42;AF=0.5'), ('FORMAT', 'GT:DP:GQ'), ('הדגימה', '0/1:42:99')]
    for i, (c, v) in enumerate(row1):
        x = 0.03 + i * 0.165
        ax.text(x, 0.72, c, fontsize=7.5, color=GR)
        ax.text(x, 0.60, v, fontsize=8.5, family='monospace', color=GIVEN)
    for i, (c, v) in enumerate(row2):
        x = 0.05 + i * 0.32
        ax.text(x, 0.36, c, fontsize=7.5, color=GR)
        ax.text(x, 0.24, v, fontsize=8.5, family='monospace', color=GIVEN)
    ax.text(0.5, -0.02, '0/1 = הטרוזיגוט; GQ 99 = ביטחון גבוה בגנוטיפ', ha='center',
            fontsize=8.5, color=GOAL)


@fig('I18-e2')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    ref = 'ACGTTTTTTTTGC'
    ax.text(1.2, 2.9, 'ייחוס', ha='center', fontsize=8.5, color=GR)
    for i, ch in enumerate(ref):
        ax.text(2.4 + i * 0.5, 2.9, ch, ha='center', fontsize=10, family='monospace', color=GR)
    ax.text(1.2, 2.3, 'דגימה', ha='center', fontsize=8.5, color=GOAL)
    alt = 'ACGTTTTTTTGC'
    for i, ch in enumerate(alt):
        ax.text(2.4 + i * 0.5, 2.3, ch, ha='center', fontsize=10, family='monospace', color=INK)
    ax.text(5.5, 1.6, 'מחיקה של T אחד מתוך שמונה — איזה T נמחק?', ha='center',
            fontsize=8.5, color=INK)
    ax.text(5.5, 1.05, 'שמונה ייצוגים שקולים, וכל כלי יבחר אחרת', ha='center',
            fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.5, 'לכן נדרש נרמול: ייצוג קנוני, השמאלי ביותר ובצורה המקוצרת',
            ha='center', fontsize=8.5, color=AUX)
    ax.text(5.5, 0.1, 'בלעדיו, אותו אינדל יופיע כשתי רשומות שונות בשני קבצים',
            ha='center', fontsize=8, color=GR)


@fig('I18-y1')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.8))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.06, 1)
    rows = [('DP', 'עומק', 'נמוך — אין עדות; גבוה מדי — אזור חזרתי', GIVEN),
            ('AB', 'שיעור האלל', 'סטייה מ-50% בהטרוזיגוט חשודה', KEY),
            ('FS / SOR', 'הטיית גדיל', 'אלל רק בגדיל אחד = ארטיפקט', GOAL),
            ('MQ', 'איכות מיפוי', 'נמוכה — האזור אינו ייחודי', AUX),
            ('QD', 'איכות לעומק', 'מנרמל את QUAL לעומק', GR)]
    ax.text(0.5, 0.94, 'מדדי סינון וריאנטים', ha='center', fontsize=9.5, color=INK)
    for i, (n, w, note, c) in enumerate(rows):
        y = 0.75 - i * 0.165
        ax.text(0.04, y, n, fontsize=9, family='monospace', color=c, va='center')
        ax.text(0.20, y, w, fontsize=8.5, color=INK, va='center')
        ax.text(0.42, y, note, fontsize=8.5, color=GR, va='center')


@fig('I18-y2')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    _bx_iJ(ax, 2.4, 2.8, 4.0, 0.75, 'סינון קשיח', GIVEN, 9)
    for i, s in enumerate(['ספים מוחלטים לכל מדד', 'פשוט ושקוף', 'מתאים לדגימה בודדת']):
        ax.text(2.4, 2.1 - i * 0.45, s, ha='center', fontsize=8.5, color=INK)
    _bx_iJ(ax, 8.2, 2.8, 4.0, 0.75, 'VQSR / מודל נלמד', KEY, 9)
    for i, s in enumerate(['לומד מווריאנטים ידועים', 'מאפשר לבחור רגישות', 'דורש הרבה דגימות']):
        ax.text(8.2, 2.1 - i * 0.45, s, ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.45, 'הבחירה בין רגישות לסגוליות היא החלטה מדעית, ותלויה בשימוש',
            ha='center', fontsize=8.5, color=GOAL)


@fig('I18-y3')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    rec = np.linspace(0.5, 1.0, 50)
    for name, a, c in (('החלפות בסיס', 12, GIVEN), ('אינדלים', 4, GOAL)):
        prec = 1 - np.exp(a * (rec - 1.02))
        ax.plot(rec, np.clip(prec, 0, 1), color=c, lw=2, label=name)
    ax.set_xlabel('רגישות', fontsize=9); ax.set_ylabel('דיוק', fontsize=9)
    ax.legend(fontsize=8); ax.grid(alpha=0.25); ax.tick_params(labelsize=8)
    ax.set_ylim(0, 1.05)
    ax.set_title('אינדלים קשים בהרבה מהחלפות', fontsize=9)
