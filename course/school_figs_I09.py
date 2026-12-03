# Bioinformatics degree, unit 9: BLAST
from matplotlib.patches import FancyBboxPatch as _Bx_i9, FancyArrowPatch as _Ar_i9, Rectangle as _R_i9


def _bx_i9(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_i9((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


def _ar_i9(ax, p, q, c=GR, lw=1.3, ls='-'):
    ax.add_patch(_Ar_i9(p, q, arrowstyle='-|>', mutation_scale=10, color=c, lw=lw,
                        linestyle=ls, shrinkA=2, shrinkB=2))


@fig('I09-a')
def _():
    ax = canvas(6.6, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.4); ax.set_aspect('auto')
    ax.add_patch(_R_i9((0.6, 3.5), 9.8, 0.34, fc=GR, alpha=0.18, ec=GR, lw=1.0))
    ax.text(5.5, 4.1, 'המאגר', ha='center', fontsize=8.5, color=GR)
    for x in (2.2, 4.6, 7.9):
        ax.add_patch(_R_i9((x, 3.5), 0.55, 0.34, fc=KEY, alpha=0.6, ec=KEY, lw=1.0))
    ax.text(5.5, 3.05, 'שלב 1 — זרעים: התאמות קצרות ומדויקות מהאינדקס', ha='center',
            fontsize=8.5, color=KEY)
    ax.add_patch(_R_i9((1.5, 2.1), 2.0, 0.34, fc=GOAL, alpha=0.4, ec=GOAL, lw=1.1))
    ax.add_patch(_R_i9((7.3, 2.1), 1.8, 0.34, fc=GOAL, alpha=0.4, ec=GOAL, lw=1.1))
    ax.text(5.5, 1.65, 'שלב 2 — הרחבה לשני הצדדים עד צניחת הציון', ha='center',
            fontsize=8.5, color=GOAL)
    ax.add_patch(_R_i9((1.5, 0.75), 2.0, 0.34, fc=AUX, alpha=0.5, ec=AUX, lw=1.2))
    ax.text(5.5, 0.3, 'שלב 3 — תכנון דינמי מדויק רק באזורים ששרדו', ha='center',
            fontsize=8.5, color=AUX)


@fig('I09-b')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    S = np.linspace(20, 120, 200)
    for n, c, lab in ((1e6, AUX, 'מאגר קטן'), (1e8, KEY, 'מאגר בינוני'), (1e11, GOAL, 'מאגר ענק')):
        E = 0.1 * 300 * n * np.exp(-0.267 * S)
        ax.semilogy(S, E, color=c, lw=2, label=lab)
    ax.axhline(1e-5, color=GR, ls='--', lw=1.2)
    ax.text(22, 2e-5, 'סף מובהקות מקובל', fontsize=8, color=GR)
    ax.set_xlabel('ציון היישור', fontsize=9); ax.set_ylabel('ערך E', fontsize=9)
    ax.set_ylim(1e-20, 1e6); ax.legend(fontsize=8); ax.grid(alpha=0.25, which='both')
    ax.tick_params(labelsize=8)


@fig('I09-c')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.6))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.08, 1)
    rows = [('blastn', 'DNA', 'DNA', GIVEN), ('blastp', 'חלבון', 'חלבון', KEY),
            ('blastx', 'DNA מתורגם', 'חלבון', AUX), ('tblastn', 'חלבון', 'DNA מתורגם', AUX),
            ('tblastx', 'DNA מתורגם', 'DNA מתורגם', GOAL)]
    ax.text(0.08, 0.93, 'תוכנית', fontsize=8.5, color=GR)
    ax.text(0.40, 0.93, 'שאילתה', fontsize=8.5, color=GR)
    ax.text(0.72, 0.93, 'מאגר', fontsize=8.5, color=GR)
    for i, (p, q, d, c) in enumerate(rows):
        y = 0.78 - i * 0.16
        ax.text(0.08, y, p, fontsize=9, family='monospace', color=c, va='center')
        ax.text(0.40, y, q, fontsize=8.5, color=INK, va='center')
        ax.text(0.72, y, d, fontsize=8.5, color=INK, va='center')
    ax.text(0.5, -0.05, 'תרגום מגדיל רגישות — ולכן גם את זמן הריצה פי שישה',
            ha='center', fontsize=8, color=GOAL)


@fig('I09-e1')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    ax.text(5.5, 3.25, 'E = K · m · n · e^(−λS)', ha='center', fontsize=12,
            family='monospace', color=GOAL)
    items = [('m', 'אורך השאילתה', GIVEN, 1.9), ('n', 'גודל המאגר', KEY, 4.3),
             ('S', 'ציון היישור', AUX, 6.7), ('K, λ', 'קבועי המטריצה', GR, 9.1)]
    for sym, lab, c, x in items:
        ax.text(x, 2.4, sym, ha='center', fontsize=11, family='monospace', color=c)
        ax.text(x, 1.85, lab, ha='center', fontsize=8, color=INK)
    ax.text(5.5, 1.0, 'הציון נכנס באקספוננט — ולכן תוספת קטנה בציון מורידה את E בסדרי גודל',
            ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.45, 'אורך השאילתה וגודל המאגר נכנסים לינארית', ha='center', fontsize=8, color=GOAL)


@fig('I09-e2')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    years = np.array([2000, 2005, 2010, 2015, 2020, 2025])
    size = np.array([1e9, 5e10, 3e11, 1e12, 5e12, 2e13])
    ax.semilogy(years, size, 'o-', color=GIVEN, lw=2)
    ax.set_xlabel('שנה', fontsize=9); ax.set_ylabel('בסיסים במאגר', fontsize=9)
    ax.grid(alpha=0.25, which='both'); ax.tick_params(labelsize=8)
    ax.annotate('אותו יישור בדיוק —\nערך E גדול פי 20,000', xy=(2025, 2e13), xytext=(2002, 1e12),
                arrowprops=dict(arrowstyle='->', color=GOAL, lw=1.3), fontsize=8, color=GOAL)


@fig('I09-y1')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    w = np.array([7, 11, 16, 20, 28])
    speed = np.array([1, 4, 20, 60, 180])
    sens = np.array([1.0, 0.95, 0.75, 0.55, 0.3])
    ax.plot(w, speed / speed.max(), 'o-', color=AUX, lw=2, label='מהירות יחסית')
    ax.plot(w, sens, 's-', color=GOAL, lw=2, label='רגישות יחסית')
    ax.set_xlabel('אורך הזרע', fontsize=9); ax.set_ylabel('יחסי', fontsize=9)
    ax.legend(fontsize=8); ax.grid(alpha=0.25); ax.tick_params(labelsize=8)


@fig('I09-y2')
def _():
    ax = canvas(6.4, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.4); ax.set_aspect('auto')
    s = 'MKTAYIAKQRQISFVKSHFSRQPPPPPPPPPPQLLYS'
    for i, ch in enumerate(s):
        x = 0.7 + i * 0.27
        c = GOAL if 22 <= i <= 31 else INK
        ax.text(x, 2.6, ch, ha='center', fontsize=8, family='monospace', color=c)
    ax.add_patch(_R_i9((0.7 + 22 * 0.27 - 0.14, 2.35), 10 * 0.27, 0.5,
                       fc=GOAL, alpha=0.2, ec=GOAL, lw=1.1))
    ax.text(5.5, 1.75, 'אזור מורכבות נמוכה — רצף פרולינים', ha='center', fontsize=8.5, color=GOAL)
    ax.text(5.5, 1.2, 'הוא ייתן ציון גבוה מול כל חלבון עשיר בפרולין — בלי שום הומולוגיה',
            ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.6, 'לכן BLAST מסנן אזורים כאלה כברירת מחדל (SEG, DUST)',
            ha='center', fontsize=8, color=AUX)
    ax.text(5.5, 0.15, 'הסטטיסטיקה מניחה רצף אקראי בהרכב קבוע — והם מפרים את ההנחה',
            ha='center', fontsize=7.5, color=GR)


@fig('I09-y3')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.8); ax.set_aspect('auto')
    for i, (lab, n, c) in enumerate([('סבב 1', 12, GIVEN), ('סבב 2', 38, KEY), ('סבב 3', 96, GOAL)]):
        x = 1.9 + i * 3.6
        _bx_i9(ax, x, 2.9, 2.6, 0.7, lab, c, 8.5)
        ax.text(x, 2.1, f'{n} הומולוגים', ha='center', fontsize=8.5, color=INK)
        if i < 2:
            _ar_i9(ax, (x + 1.4, 2.9), (x + 2.2, 2.9), GR, 1.4)
    ax.text(5.5, 1.3, 'כל סבב בונה פרופיל מהתוצאות וסורק שוב — רגישות גדלה',
            ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.75, 'הסיכון: רצף לא הומולוגי שנכנס מוקדם גורר אחריו את קרוביו',
            ha='center', fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.25, 'ולכן מעלים את הסף בסבבים הראשונים ובודקים את התוצאות',
            ha='center', fontsize=8, color=AUX)
