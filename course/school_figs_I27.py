# Bioinformatics degree, unit 27: metagenomics and microbiome
from matplotlib.patches import FancyBboxPatch as _Bx_iT, Rectangle as _R_iT


def _bx_iT(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_iT((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


@fig('I27-a')
def _():
    ax = canvas(6.6, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    ax.plot([1.0, 10.0], [2.8, 2.8], color=GR, lw=1.4)
    regions = [(1.3, 0.5, 'V1'), (2.2, 0.5, 'V2'), (3.6, 0.6, 'V3'), (4.8, 0.6, 'V4'),
               (6.0, 0.5, 'V5'), (7.0, 0.5, 'V6'), (8.0, 0.5, 'V7'), (8.9, 0.5, 'V8')]
    for x, w, lab in regions:
        ax.add_patch(_R_iT((x, 2.63), w, 0.34, fc=GOAL, alpha=0.45, ec=GOAL, lw=1.0))
        ax.text(x + w / 2, 3.15, lab, ha='center', fontsize=7, color=GOAL)
    ax.text(0.7, 2.8, "5'", fontsize=8, color=GR)
    ax.text(5.5, 1.95, 'אזורים שמורים (הקו) מאפשרים פריימרים אוניברסליים',
            ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 1.4, 'אזורים היפר-וריאביליים (המלבנים) מזהים את המין',
            ha='center', fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.75, 'בפועל מכפילים אזור אחד או שניים — למשל V4', ha='center',
            fontsize=8.5, color=AUX)
    ax.text(5.5, 0.25, 'ולכן תוצאות של אזורים שונים אינן בנות השוואה', ha='center',
            fontsize=8, color=GR)


@fig('I27-b')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.06, 1)
    rows = [('רזולוציה', 'סוג, לעתים משפחה', 'מין וזן', ),
            ('תפקוד', 'ניבוי עקיף בלבד', 'גנים ישירות'),
            ('אוקריוטים ווירוסים', 'לא', 'כן'),
            ('עלות', 'נמוכה', 'גבוהה פי כמה'),
            ('הרכבת גנומים', 'לא', 'כן (MAGs)')]
    ax.text(0.3, 0.93, '16S', ha='center', fontsize=9, color=GIVEN)
    ax.text(0.72, 0.93, 'שוטגאן', ha='center', fontsize=9, color=AUX)
    for i, (a, b, c) in enumerate(rows):
        y = 0.75 - i * 0.165
        ax.text(0.03, y, a, fontsize=8.5, color=GR, va='center')
        ax.text(0.3, y, b, fontsize=8.5, color=INK, va='center', ha='center')
        ax.text(0.72, y, c, fontsize=8.5, color=INK, va='center', ha='center')
    ax.text(0.5, -0.03, 'סקר רחב → 16S;  רזולוציה או תפקוד → שוטגאן',
            ha='center', fontsize=8, color=GOAL)


@fig('I27-c')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.0, 2.7))
    rng = np.random.default_rng(7)
    n = np.arange(0, 30000, 300)
    for lam, c, lab in ((2200, GIVEN, 'דגימה עשירה'), (600, GOAL, 'דגימה דלה')):
        obs = lam * (1 - np.exp(-n / 9000.0))
        a1.plot(n, obs, color=c, lw=2, label=lab)
    a1.set_xlabel('מספר קריאות', fontsize=8.5)
    a1.set_ylabel('טקסונים שנצפו', fontsize=8.5)
    a1.legend(fontsize=7.5); a1.grid(alpha=0.25); a1.tick_params(labelsize=8)
    a1.set_title('עקומת רוויה', fontsize=9)
    labels = ['בריאים', 'חולים']
    data = [rng.normal(3.4, 0.35, 40), rng.normal(2.6, 0.5, 40)]
    a2.boxplot(data, tick_labels=labels, patch_artist=True,
               boxprops=dict(facecolor=GIVEN, alpha=0.4),
               medianprops=dict(color=GOAL, lw=1.6))
    a2.set_ylabel('מדד שאנון', fontsize=8.5); a2.tick_params(labelsize=8)
    a2.grid(alpha=0.2, axis='y'); a2.set_title('מגוון אלפא', fontsize=9)


@fig('I27-e1')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    taxa = ['Bacteroides', 'Prevotella', 'Faecali.', 'Escherichia', 'אחרים']
    s1 = np.array([30, 25, 20, 5, 20])
    s2 = np.array([15, 12, 10, 50, 13])
    x = np.arange(5); w = 0.38
    ax.bar(x - w / 2, s1, w, color=GIVEN, alpha=0.85, label='לפני')
    ax.bar(x + w / 2, s2, w, color=GOAL, alpha=0.85, label='אחרי')
    ax.set_xticks(x); ax.set_xticklabels(taxa, fontsize=7.5, rotation=15)
    ax.set_ylabel('שיעור (%)', fontsize=9)
    ax.legend(fontsize=8); ax.tick_params(labelsize=8); ax.grid(alpha=0.2, axis='y')
    ax.set_title('הסכום קבוע — ולכן עלייה באחד מורידה את כל השאר', fontsize=8.5)


@fig('I27-e2')
def _():
    ax = canvas(6.4, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    _bx_iT(ax, 2.0, 2.4, 3.0, 0.8, 'קריאה', GIVEN, 9)
    _bx_iT(ax, 5.5, 2.4, 2.6, 0.8, 'k-merים', KEY, 9)
    _bx_iT(ax, 9.0, 2.4, 3.0, 0.8, 'הצומת המשותף\nהנמוך ביותר', GOAL, 8)
    for a, b in ((3.6, 4.1), (6.9, 7.4)):
        ax.annotate('', xy=(b, 2.4), xytext=(a, 2.4),
                    arrowprops=dict(arrowstyle='->', color=GR, lw=1.3))
    ax.text(5.5, 1.3, 'קריאה מאזור שמור מתאימה לאלפי מינים', ha='center',
            fontsize=8.5, color=INK)
    ax.text(5.5, 0.75, 'ולכן היא מסווגת לרמה גבוהה — משפחה או מערכה', ha='center',
            fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.25, 'הורדת ספים כדי לקבל שם מין מייצרת שמות שגויים', ha='center',
            fontsize=8, color=AUX)


@fig('I27-y1')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    rng = np.random.default_rng(23)
    for lab, mx, my, c in (('מעי', -1.5, 0.6, GIVEN), ('עור', 1.6, 0.9, KEY),
                           ('פה', 0.2, -1.4, AUX)):
        ax.scatter(rng.normal(mx, 0.45, 35), rng.normal(my, 0.4, 35),
                   s=16, color=c, alpha=0.85, label=lab)
    ax.set_xlabel('PCoA 1', fontsize=9); ax.set_ylabel('PCoA 2', fontsize=9)
    ax.legend(fontsize=8); ax.grid(alpha=0.2); ax.tick_params(labelsize=8)
    ax.set_title('מגוון בטא: מרחק בריי-קרטיס בין דגימות', fontsize=9)


@fig('I27-y2')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    reads = np.array([1e2, 1e3, 1e4, 1e5, 1e6])
    contam = np.array([85, 55, 22, 6, 1.2])
    ax.semilogx(reads, contam, 'o-', color=GOAL, lw=2)
    ax.set_xlabel('ביומסה בדגימה (קריאות אמיתיות)', fontsize=9)
    ax.set_ylabel('שיעור הזיהום מהתוצאה (%)', fontsize=9)
    ax.grid(alpha=0.25, which='both'); ax.tick_params(labelsize=8)
    ax.set_title('בדגימות דלות ביומסה, הריאגנטים הם עיקר האות', fontsize=9)


@fig('I27-y3')
def _():
    ax = canvas(6.4, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    ax.text(2.8, 2.9, 'מעי בריא', ha='center', fontsize=9, color=AUX)
    ax.text(2.8, 2.35, 'מגוון גבוה', ha='center', fontsize=8.5, color=INK)
    ax.text(8.2, 2.9, 'ואגינה בריאה', ha='center', fontsize=9, color=AUX)
    ax.text(8.2, 2.35, 'מגוון נמוך', ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 1.5, 'אין כלל אחד — "מגוון גבוה" אינו שם נרדף ל"בריא"',
            ha='center', fontsize=9, color=GOAL)
    ax.text(5.5, 0.9, 'הפירוש תלוי בסביבה הנחקרת ובשאלה', ha='center',
            fontsize=8.5, color=INK)
    ax.text(5.5, 0.35, 'ובכל מקרה: מתאם, לא סיבתיות', ha='center', fontsize=8.5, color=AUX)
