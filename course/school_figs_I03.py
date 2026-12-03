# Bioinformatics degree, unit 3: databases and formats
from matplotlib.patches import FancyBboxPatch as _Bx_i3, FancyArrowPatch as _Ar_i3, Rectangle as _R_i3


def _bx_i3(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_i3((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


def _ar_i3(ax, p, q, c=GR, lw=1.3, ls='-'):
    ax.add_patch(_Ar_i3(p, q, arrowstyle='-|>', mutation_scale=10, color=c, lw=lw,
                        linestyle=ls, shrinkA=3, shrinkB=3))


def _mono_i3(ax, x, y, s, c=INK, fs=9):
    ax.text(x, y, s, ha='left', va='center', fontsize=fs, color=c, family='monospace')


@fig('I03-a')
def _():
    ax = canvas(6.6, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.6); ax.set_aspect('auto')
    _bx_i3(ax, 5.5, 4.1, 9.4, 0.62, 'שלושת מאגרי הרצפים הראשוניים מסנכרנים ביניהם מדי יום', GR, 8)
    for i, (n, c) in enumerate([('GenBank\nארה״ב', GIVEN), ('ENA\nאירופה', GIVEN), ('DDBJ\nיפן', GIVEN)]):
        _bx_i3(ax, 2.0 + i * 3.5, 3.0, 2.6, 0.95, n, c)
    for i in range(2):
        _ar_i3(ax, (3.3 + i * 3.5, 3.0), (4.2 + i * 3.5, 3.0))
        _ar_i3(ax, (4.2 + i * 3.5, 2.78), (3.3 + i * 3.5, 2.78))
    _bx_i3(ax, 2.0, 1.5, 2.6, 0.95, 'RefSeq\nרשומות מתוקננות', AUX)
    _bx_i3(ax, 5.5, 1.5, 2.6, 0.95, 'UniProt\nחלבונים', KEY)
    _bx_i3(ax, 9.0, 1.5, 2.6, 0.95, 'PDB\nמבנים', KEY)
    _ar_i3(ax, (2.0, 2.5), (2.0, 2.0)); _ar_i3(ax, (5.5, 2.5), (5.5, 2.0))
    ax.text(5.5, 0.5, 'מאגר ראשוני = מה שהוגש; מאגר אוצר = מה שנבדק ותוקנן',
            ha='center', fontsize=8, color=GOAL)


@fig('I03-b')
def _():
    ax = canvas(6.6, 3.2)
    ax.set_xlim(0, 11); ax.set_ylim(0, 5.0); ax.set_aspect('auto')
    ax.text(0.3, 4.75, 'FASTA', fontsize=9.5, color=GIVEN)
    _mono_i3(ax, 0.3, 4.25, '>NM_000546.6  TP53 mRNA', GIVEN)
    _mono_i3(ax, 0.3, 3.85, 'ATGGAGGAGCCGCAGTCAGAT...', INK)
    ax.text(7.6, 4.25, '← כותרת: מזהה ואחריו תיאור', fontsize=7.5, color=GR)
    ax.text(7.6, 3.85, '← רצף, לרוב בשורות של 60–80', fontsize=7.5, color=GR)
    ax.plot([0.2, 10.8], [3.4, 3.4], color=GR, lw=0.8, ls=':')
    ax.text(0.3, 3.05, 'FASTQ', fontsize=9.5, color=KEY)
    for i, (ln, c, note) in enumerate([
            ('@SRR123.1 length=12', KEY, '← שורה 1: מזהה, פותח ב-@'),
            ('ACGTACGTAAGC', INK, '← שורה 2: הרצף'),
            ('+', GR, '← שורה 3: מפריד'),
            ("IIIIIII4!''+", GOAL, '← שורה 4: איכות, תו לכל בסיס')]):
        y = 2.6 - i * 0.5
        _mono_i3(ax, 0.3, y, ln, c)
        ax.text(6.4, y, note, fontsize=7.5, color=GR)
    ax.text(5.5, 0.35, 'אורך שורת האיכות = אורך הרצף, תמיד', ha='center', fontsize=8, color=GOAL)


@fig('I03-c')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.6))
    ax.axis('off')
    rows = [('NM_', 'תמליל מקודד חלבון', AUX), ('NR_', 'תמליל שאינו מקודד', AUX),
            ('NP_', 'חלבון', KEY), ('NC_', 'כרומוזום שלם', GIVEN),
            ('XM_ / XP_', 'ניבוי חישובי, לא אומת', GOAL)]
    for i, (p, d, c) in enumerate(rows):
        y = 0.85 - i * 0.18
        ax.text(0.04, y, p, fontsize=10, color=c, family='monospace', va='center')
        ax.text(0.30, y, d, fontsize=9, color=INK, va='center')
    ax.text(0.5, 0.96, 'קידומות RefSeq', ha='center', fontsize=9.5, color=INK)
    ax.text(0.5, -0.08, 'הקידומת אומרת מה הרשומה, והספרה אחרי הנקודה אומרת איזו גרסה',
            ha='center', fontsize=8, color=GOAL)
    ax.set_xlim(0, 1); ax.set_ylim(-0.15, 1.02)


@fig('I03-e1')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.8))
    q = "IIIIIII4!''+"
    vals = [ord(ch) - 33 for ch in q]
    ax.bar(range(len(vals)), vals, color=[GOAL if v < 20 else GIVEN for v in vals], alpha=0.8)
    ax.axhline(20, color=GR, ls='--', lw=1.2)
    ax.text(len(vals) - 0.3, 21, 'סף Q20', ha='right', fontsize=8, color=GR)
    ax.set_xticks(range(len(vals)))
    ax.set_xticklabels(list('ACGTACGTAAGC'), fontsize=8, family='monospace')
    ax.set_ylabel('ציון פרד', fontsize=9); ax.set_ylim(0, 45)
    ax.tick_params(labelsize=8); ax.grid(alpha=0.2, axis='y')
    ax.set_title('הקריאה טובה בתחילתה ומתדרדרת בסופה', fontsize=9)


@fig('I03-e2')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.8); ax.set_aspect('auto')
    ax.plot([0.6, 10.4], [2.6, 2.6], color=GR, lw=1.1)
    for i in range(10):
        ax.plot([0.6 + i * 0.98, 0.6 + i * 0.98], [2.5, 2.7], color=GR, lw=0.9)
    for i in range(10):
        ax.text(0.6 + (i + 0.5) * 0.98, 2.95, str(i + 1), ha='center', fontsize=8, color=GIVEN)
        ax.text(0.6 + i * 0.98, 2.25, str(i), ha='center', fontsize=8, color=GOAL)
    ax.text(5.5, 3.45, 'אותו קטע, שתי שיטות מספור', ha='center', fontsize=9, color=INK)
    ax.add_patch(_R_i3((0.6 + 2 * 0.98, 1.55), 3 * 0.98, 0.45, fc=KEY, alpha=0.3, ec=KEY, lw=1.1))
    ax.text(5.5, 1.1, 'הקטע הזה: בשיטה מבוססת-1 הוא 3–5, בשיטה מבוססת-0 הוא 2–5',
            ha='center', fontsize=8, color=INK)
    ax.text(5.5, 0.55, 'GFF, VCF, SAM — מבוססי 1   |   BED, BAM פנימי — מבוססי 0',
            ha='center', fontsize=8, color=GOAL)
    ax.text(5.5, 0.1, 'אי-התאמה כאן מזיזה את כל התוצאות בבסיס אחד', ha='center', fontsize=7.5, color=GR)


@fig('I03-y1')
def _():
    ax = canvas(6.2, 2.8)
    ax.set_xlim(0, 10); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    _bx_i3(ax, 5.0, 3.4, 3.4, 0.7, 'gene', GIVEN)
    for i, x in enumerate((2.6, 7.4)):
        _bx_i3(ax, x, 2.2, 3.0, 0.7, f'mRNA {i+1}', AUX)
        _ar_i3(ax, (5.0, 3.05), (x, 2.55))
    for x0 in (1.3, 2.6, 3.9):
        _bx_i3(ax, x0, 1.0, 1.1, 0.6, 'exon', KEY, 7.5)
        _ar_i3(ax, (2.6, 1.85), (x0, 1.3))
    for x0 in (6.5, 8.3):
        _bx_i3(ax, x0, 1.0, 1.1, 0.6, 'exon', KEY, 7.5)
        _ar_i3(ax, (7.4, 1.85), (x0, 1.3))
    ax.text(5.0, 0.25, 'GFF3: כל שורה אלמנט, ושדה Parent בונה את ההיררכיה',
            ha='center', fontsize=8, color=GOAL)


@fig('I03-y2')
def _():
    ax = canvas(6.2, 2.6)
    ax.set_xlim(0, 10); ax.set_ylim(0, 3.4); ax.set_aspect('auto')
    _bx_i3(ax, 2.2, 2.5, 3.6, 0.8, 'NM_000546.5\nגרסה ישנה', GR, 8)
    _bx_i3(ax, 7.6, 2.5, 3.6, 0.8, 'NM_000546.6\nגרסה נוכחית', GIVEN, 8)
    _ar_i3(ax, (4.1, 2.5), (5.7, 2.5), GOAL, 1.5)
    ax.text(4.9, 2.9, 'עודכן', ha='center', fontsize=8, color=GOAL)
    ax.text(5.0, 1.4, 'הפניה בלי גרסה (NM_000546) תמיד מפנה לנוכחית', ha='center', fontsize=8.5, color=INK)
    ax.text(5.0, 0.85, 'ולכן ניתוח שנעשה אשתקד לא יחזור בדיוק היום', ha='center', fontsize=8, color=GOAL)
    ax.text(5.0, 0.3, 'בכל פרסום: מהדורת גנום, גרסת אנוטציה, גרסאות כלים', ha='center', fontsize=8, color=AUX)


@fig('I03-y3')
def _():
    ax = canvas(6.0, 2.8)
    ax.set_xlim(0, 10); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    _bx_i3(ax, 5.0, 3.4, 3.0, 0.75, 'גן TP53', GIVEN)
    tg = [('NM_000546', 'RefSeq – תמליל', AUX, 1.6), ('P04637', 'UniProt – חלבון', KEY, 4.0),
          ('ENSG00000141510', 'Ensembl – גן', AUX, 6.6), ('1TUP', 'PDB – מבנה', GOAL, 9.0)]
    for mid, lab, c, x in tg:
        _bx_i3(ax, x, 1.7, 2.3, 0.95, mid + '\n' + lab, c, 7.5)
        _ar_i3(ax, (5.0, 3.0), (x, 2.2))
    ax.text(5.0, 0.6, 'אותה ישות, ארבעה מזהים — ולכן צריך טבלת המרה', ha='center', fontsize=8, color=GOAL)
