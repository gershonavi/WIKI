# Bioinformatics degree, unit 2: molecular biology background
from matplotlib.patches import FancyBboxPatch as _Bx_i2, FancyArrowPatch as _Ar_i2, Rectangle as _R_i2


def _bx_i2(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_i2((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


def _ar_i2(ax, p, q, c=GR, lw=1.4, ls='-'):
    ax.add_patch(_Ar_i2(p, q, arrowstyle='-|>', mutation_scale=11, color=c, lw=lw,
                        linestyle=ls, shrinkA=3, shrinkB=3))


def _seqrow_i2(ax, x0, y, s, c=INK, fs=9.5, dx=0.26):
    for i, ch in enumerate(s):
        ax.text(x0 + i * dx, y, ch, ha='center', va='center', fontsize=fs, color=c,
                family='monospace')
    return x0 + len(s) * dx


@fig('I02-a')
def _():
    ax = canvas(6.4, 2.4)
    ax.set_xlim(0, 10); ax.set_ylim(0, 3); ax.set_aspect('auto')
    _bx_i2(ax, 1.5, 2.0, 2.3, 1.0, 'DNA\nהגנום', GIVEN)
    _bx_i2(ax, 5.0, 2.0, 2.3, 1.0, 'RNA\nתמליל', AUX)
    _bx_i2(ax, 8.5, 2.0, 2.3, 1.0, 'חלבון\nתוצר', KEY)
    _ar_i2(ax, (2.7, 2.0), (3.8, 2.0)); _ar_i2(ax, (6.2, 2.0), (7.3, 2.0))
    ax.text(3.25, 2.35, 'שעתוק', ha='center', fontsize=8, color=INK)
    ax.text(6.75, 2.35, 'תרגום', ha='center', fontsize=8, color=INK)
    ax.text(5.0, 0.7, '4 אותיות  →  4 אותיות  →  20 אותיות', ha='center', fontsize=8.5, color=GOAL)
    ax.text(5.0, 0.25, 'בכל שלב הייצוג משתנה, ולכן גם הניתוח החישובי', ha='center', fontsize=7.5, color=GR)


@fig('I02-b')
def _():
    ax = canvas(6.6, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    ax.plot([0.4, 10.6], [2.4, 2.4], color=GR, lw=1.2)
    ex = [(0.8, 1.1), (3.2, 1.6), (6.4, 0.9), (8.6, 1.5)]
    for i, (x, w) in enumerate(ex):
        ax.add_patch(_R_i2((x, 2.1), w, 0.6, fc=GIVEN, alpha=0.35, ec=GIVEN, lw=1.2))
        ax.text(x + w / 2, 2.4, f'E{i+1}', ha='center', va='center', fontsize=7.5, color=INK)
    ax.text(5.5, 3.3, 'גן בגנום', ha='center', fontsize=9, color=INK)
    for (x1, w1), (x2, _) in zip(ex[:-1], ex[1:]):
        ax.annotate('', xy=(x2, 2.72), xytext=(x1 + w1, 2.72),
                    arrowprops=dict(arrowstyle='-', color=GOAL, lw=1.1,
                                    connectionstyle='arc3,rad=-0.5'))
    ax.text(5.5, 1.62, 'אינטרונים מוסרים בשחבור', ha='center', fontsize=8, color=GOAL)
    x = 1.6
    for i, (_, w) in enumerate(ex):
        ax.add_patch(_R_i2((x, 0.6), w, 0.55, fc=AUX, alpha=0.35, ec=AUX, lw=1.2))
        ax.text(x + w / 2, 0.875, f'E{i+1}', ha='center', va='center', fontsize=7.5, color=INK)
        x += w
    ax.text(5.5, 0.15, 'mRNA בשל — רצף רציף', ha='center', fontsize=8, color=INK)


@fig('I02-c')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.6))
    ax.axis('off')
    counts = {'Leu': 6, 'Ser': 6, 'Arg': 6, 'Ala': 4, 'Gly': 4, 'Pro': 4, 'Thr': 4,
              'Val': 4, 'Stop': 3, 'Met': 1, 'Trp': 1}
    names = list(counts); vals = [counts[n] for n in names]
    cols = [GOAL if v == 1 else (KEY if v >= 6 else GIVEN) for v in vals]
    ax.barh(range(len(names)), vals, color=cols, alpha=0.75)
    for i, (n, v) in enumerate(zip(names, vals)):
        ax.text(v + 0.12, i, f'{n}  ({v})', va='center', fontsize=8, color=INK)
    ax.set_xlim(0, 8.5); ax.set_ylim(-0.7, len(names) - 0.3)
    ax.set_title('כמה קודונים מקודדים אותה חומצת אמינו', fontsize=9)


@fig('I02-e1')
def _():
    ax = canvas(6.8, 3.0)
    ax.set_xlim(0, 12); ax.set_ylim(-0.35, 4.4); ax.set_aspect('auto')
    s = 'ATGCGTACGGCTTAAGC'
    _seqrow_i2(ax, 0.9, 3.9, s, INK, 9.5, 0.3)
    ax.text(0.3, 3.9, "5'", fontsize=8, color=GR)
    for k in range(3):
        y = 3.2 - k * 0.55
        ax.text(0.3, y, f'+{k+1}', fontsize=8, color=GIVEN)
        i = k
        while i + 3 <= len(s):
            ax.add_patch(_R_i2((0.9 + i * 0.3 - 0.14, y - 0.2), 0.88, 0.4,
                               fc=GIVEN, alpha=0.14, ec=GIVEN, lw=0.9))
            i += 3
    rc = 'GCTTAAGCCGTACGCAT'
    _seqrow_i2(ax, 0.9, 1.35, rc, GR, 9.5, 0.3)
    ax.text(0.3, 1.35, "3'", fontsize=8, color=GR)
    for k in range(3):
        y = 0.95 - k * 0.3
        ax.text(0.3, y, f'-{k+1}', fontsize=7.5, color=AUX)
        i = k
        while i + 3 <= len(rc):
            ax.add_patch(_R_i2((0.9 + i * 0.3 - 0.14, y - 0.11), 0.88, 0.22,
                               fc=AUX, alpha=0.14, ec=AUX, lw=0.8))
            i += 3
    ax.text(6.2, 1.78, 'משלים הפוך — עוד שלוש מסגרות', ha='center', fontsize=8, color=AUX)
    ax.text(6.2, -0.15, 'בסך הכול שש מסגרות קריאה בכל רצף DNA', ha='center', fontsize=8.5, color=GOAL)


@fig('I02-e2')
def _():
    ax = canvas(6.4, 2.4)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3); ax.set_aspect('auto')
    s = 'ATGCGTAC'
    ax.text(0.4, 2.5, "5'", fontsize=8, color=GR)
    _seqrow_i2(ax, 1.0, 2.5, s, GIVEN, 11, 0.42)
    ax.text(4.6, 2.5, "3'", fontsize=8, color=GR)
    ax.text(0.4, 1.9, "3'", fontsize=8, color=GR)
    _seqrow_i2(ax, 1.0, 1.9, 'TACGCATG', GR, 11, 0.42)
    ax.text(4.6, 1.9, "5'", fontsize=8, color=GR)
    for i in range(8):
        ax.plot([1.0 + i * 0.42, 1.0 + i * 0.42], [2.3, 2.1], color=GR, lw=0.8)
    _ar_i2(ax, (5.3, 2.2), (6.3, 2.2), GOAL, 1.6)
    ax.text(5.8, 2.55, 'משלים הפוך', ha='center', fontsize=8, color=GOAL)
    ax.text(6.7, 2.2, "5'", fontsize=8, color=GR)
    _seqrow_i2(ax, 7.2, 2.2, 'GTACGCAT', GOAL, 11, 0.42)
    ax.text(10.7, 2.2, "3'", fontsize=8, color=GR)
    ax.text(5.5, 0.9, 'קודם משלימים כל בסיס, אחר כך הופכים את הסדר', ha='center', fontsize=8, color=INK)
    ax.text(5.5, 0.4, 'חיפוש מוטיב חייב לבדוק את שני הגדילים', ha='center', fontsize=8, color=GOAL)


@fig('I02-y1')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 10.8); ax.set_ylim(0, 4.2); ax.set_aspect('auto')
    rows = [('DNA – גן בגנום', GIVEN, 3.6), ('קדם-mRNA – כולל אינטרונים', GR, 2.7),
            ('mRNA בשל – אקסונים + כובע + זנב', AUX, 1.8), ('חלבון', KEY, 0.9)]
    for lab, c, y in rows:
        _bx_i2(ax, 5.0, y, 7.2, 0.68, lab, c, 8.5)
    for y in (3.6, 2.7, 1.8):
        _ar_i2(ax, (1.1, y - 0.36), (1.1, y - 0.56), GR, 1.2)
    ax.text(9.4, 3.15, 'שעתוק', fontsize=7.5, color=INK, rotation=90, va='center')
    ax.text(9.4, 2.25, 'שחבור', fontsize=7.5, color=INK, rotation=90, va='center')
    ax.text(9.4, 1.35, 'תרגום', fontsize=7.5, color=INK, rotation=90, va='center')
    ax.text(5.0, 0.22, 'גן אחד → כמה תמלילים → לפעמים כמה חלבונים', ha='center', fontsize=8, color=GOAL)


@fig('I02-y2')
def _():
    ax = canvas(6.2, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    ax.text(5.5, 2.95, 'ארבעת הקודונים של גליצין', ha='center', fontsize=9, color=INK)
    for i, cod in enumerate(['GGT', 'GGC', 'GGA', 'GGG']):
        x = 1.4 + i * 2.6
        for j, ch in enumerate(cod):
            c = GIVEN if j < 2 else GOAL
            ax.add_patch(_R_i2((x + j * 0.42 - 0.2, 1.75), 0.4, 0.5, fc=c, alpha=0.2, ec=c, lw=1.0))
            ax.text(x + j * 0.42, 2.0, ch, ha='center', va='center', fontsize=10,
                    family='monospace', color=INK)
    ax.text(5.5, 1.1, 'שני הבסיסים הראשונים קובעים; השלישי כמעט חופשי', ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.55, 'לכן החלפה בבסיס השלישי לרוב שקטה — והשוואה ברמת החלבון רגישה יותר',
            ha='center', fontsize=8, color=GOAL)


@fig('I02-y3')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    names = ['HIV', 'E. coli', 'שמרים', 'זבוב', 'אדם', 'חיטה']
    size = [9.7e3, 4.6e6, 1.2e7, 1.4e8, 3.1e9, 1.7e10]
    genes = [9, 4300, 6000, 14000, 20000, 110000]
    ax.scatter(size, genes, s=60, color=GIVEN, zorder=3)
    for n, s, g in zip(names, size, genes):
        ax.annotate(n, (s, g), xytext=(5, 6), textcoords='offset points', fontsize=8, color=INK)
    ax.set_xscale('log'); ax.set_yscale('log')
    ax.set_xlabel('גודל הגנום (בסיסים)', fontsize=9)
    ax.set_ylabel('מספר גנים', fontsize=9)
    ax.grid(alpha=0.25, which='both'); ax.tick_params(labelsize=8)


@fig('I02-e3')
def _():
    ax = canvas(6.4, 2.4)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.0); ax.set_aspect('auto')
    top, bot = 'GAATTC', 'CTTAAG'
    for i, (a, b) in enumerate(zip(top, bot)):
        x = 3.4 + i * 0.62
        ax.text(x, 2.3, a, ha='center', fontsize=13, family='monospace', color=GIVEN)
        ax.text(x, 1.7, b, ha='center', fontsize=13, family='monospace', color=KEY)
        ax.plot([x, x], [2.12, 1.88], color=GR, lw=0.8)
    ax.text(2.9, 2.3, "5'", fontsize=8, color=GR); ax.text(7.3, 2.3, "3'", fontsize=8, color=GR)
    ax.text(2.9, 1.7, "3'", fontsize=8, color=GR); ax.text(7.3, 1.7, "5'", fontsize=8, color=GR)
    ax.text(5.5, 1.05, 'המשלים ההפוך של הרצף הוא הרצף עצמו', ha='center',
            fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.55, 'פלינדרום הפוך — ולכן אופייני לאתרי אנזימי הגבלה', ha='center',
            fontsize=8.5, color=INK)
    ax.text(5.5, 0.15, 'האנזים פועל כדימר, וכל יחידה מזהה גדיל אחד', ha='center',
            fontsize=8, color=GR)
