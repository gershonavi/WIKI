# Biotechnology grade 11, lessons 9-14
from matplotlib.patches import Circle as _C11c, Rectangle as _R11c, Wedge as _W11c, Polygon as _Pg11c, FancyBboxPatch as _F11c
import math as _m11c


def _phage(ax, x, y, s=1.0, c=GOAL):
    """Bacteriophage lambda cartoon centred on (x, y)."""
    ax.add_patch(_Pg11c([[x - 0.3 * s, y + 0.5 * s], [x + 0.3 * s, y + 0.5 * s], [x + 0.42 * s, y + 0.85 * s],
                         [x, y + 1.1 * s], [x - 0.42 * s, y + 0.85 * s]], closed=True, fc=c, alpha=0.3, ec=c, lw=1.2))
    ax.plot([x, x], [y - 0.25 * s, y + 0.5 * s], color=c, lw=2)
    for d in (-1, 1):
        ax.plot([x, x + 0.3 * s * d], [y - 0.25 * s, y - 0.55 * s], color=c, lw=1.2)


def _cas9(ax, x, y, s=1.0, c=PURP, lab='Cas9'):
    ax.add_patch(_W11c((x, y), 0.62 * s, 35, 325, fc=c, alpha=0.22, ec=c, lw=1.4))
    ax.text(x - 0.08 * s, y, lab, ha='center', va='center', fontsize=8, color=c)


# ---------- B11-09 vectors and phages ----------
@fig('B11-09-a')
def _():
    ax = canvas(5.0, 2.8); _lim(ax, -3.2, 3.2, -1.7, 1.7)
    _plasmid(ax, 0, 0, 1.0, [(75, 105, GOAL, 'MCS'), (150, 215, KEY, 'ampR'), (255, 300, AUX, 'ori'), (20, 55, GIVEN, 'lacZ')], 'pUC19\n2,686 bp')


@fig('B11-09-b')
def _():
    ax = canvas(5.8, 2.4); _lim(ax, -0.4, 10.0, -1.4, 1.6)
    _phage(ax, 0.8, 0.2, 0.9)
    ax.text(0.8, -1.05, 'פאג׳ למדא', ha='center', fontsize=8)
    ax.annotate('', (3.0, 0.3), (1.8, 0.3), arrowprops=dict(arrowstyle='-|>', color=GR))
    ax.text(2.4, 0.6, 'הזרקת DNA', ha='center', fontsize=8)
    ax.add_patch(_R11c((3.2, -0.5), 2.6, 1.5, fc=AUX, alpha=0.12, ec=AUX, lw=1.2))
    ax.text(4.5, 0.85, 'תא E. coli', ha='center', fontsize=8, color=AUX)
    ax.add_patch(_C11c((4.5, 0.15), 0.42, fill=False, ec=GOAL, lw=2))
    ax.text(4.5, 0.15, 'DNA\nהפאג׳', ha='center', va='center', fontsize=7)
    ax.annotate('', (7.2, 0.3), (6.0, 0.3), arrowprops=dict(arrowstyle='-|>', color=GR))
    ax.text(6.6, 0.6, 'הכפלה', ha='center', fontsize=8)
    for i, (dx, dy) in enumerate(((0, 0.55), (0.75, 0.55), (0.37, -0.25), (1.12, -0.25))):
        _phage(ax, 7.5 + dx, dy - 0.2, 0.5)
    ax.text(8.0, -1.05, 'פאגים חדשים', ha='center', fontsize=8)


@fig('B11-09-e1')
def _():
    ax = canvas(5.6, 2.2); _lim(ax, -0.3, 9.6, -1.3, 1.5)
    ax.add_patch(_R11c((0, 0.1), 9.0, 0.5, fc='#d0d7de', ec=GR))
    ax.text(4.5, 0.95, 'הגנום של פאג׳ למדא: כ-48,500 bp', ha='center', fontsize=9)
    ax.add_patch(_R11c((0, 0.1), 2.6, 0.5, fc=AUX, alpha=0.6, ec='white'))
    ax.add_patch(_R11c((2.6, 0.1), 3.0, 0.5, fc=GOAL, alpha=0.45, ec='white'))
    ax.add_patch(_R11c((5.6, 0.1), 3.4, 0.5, fc=AUX, alpha=0.6, ec='white'))
    ax.text(1.3, -0.3, 'חיוני: ראש וזנב', ha='center', fontsize=8, color=AUX)
    ax.text(4.1, -0.3, 'לא חיוני:\nכ-15,000 bp', ha='center', fontsize=8, color=GOAL)
    ax.text(7.3, -0.3, 'חיוני: שכפול ופירוק התא', ha='center', fontsize=8, color=AUX)
    ax.text(4.1, -1.05, 'כאן נכנס ה-DNA הזר', ha='center', fontsize=8, color=GOAL)


@fig('B11-09-e2')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.3))
    _hbars(ax, ['פלסמיד', 'פאג׳ למדא', 'קוסמיד', 'BAC'], [10, 20, 45, 300], [GIVEN, GOAL, KEY, AUX], unit=' kb', fmt='{:g}')
    ax.set_xscale('log'); ax.set_xlim(5, 1200)
    ax.set_title('גודל מרבי של קטע מוכנס (בקירוב)', fontsize=9)


@fig('B11-09-y1')
def _():
    ax = canvas(5.2, 2.8); _lim(ax, -3.4, 3.4, -1.7, 1.7)
    _plasmid(ax, -1.7, 0, 0.8, [(70, 110, GOAL, 'MCS'), (170, 230, KEY, 'ampR'), (260, 310, AUX, 'ori')], 'נשא')
    _plasmid(ax, 1.7, 0, 0.8, [(170, 230, KEY, 'ampR'), (260, 310, AUX, 'ori')], 'בלי MCS')
    ax.text(1.7, -1.45, '✗ אין לאן להכניס', ha='center', fontsize=8, color=GOAL)
    ax.text(-1.7, -1.45, '✓ נשא תקין', ha='center', fontsize=8, color=AUX)


@fig('B11-09-y2')
def _():
    ax = canvas(5.6, 2.0); _lim(ax, -0.3, 9.6, -1.0, 1.3)
    _flow(ax, ['חיתוך הנשא\nוה-DNA הזר', 'אחוי (ליגאז)', 'אריזה\nבמעטפת הפאג׳', 'הדבקת\nE. coli', 'רקיקים\nעל הצלחת'],
          w=1.55, gap=0.45, size=8, cols=[GIVEN, AUX, GOAL, KEY, PURP])


@fig('B11-09-y3')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.3))
    ax.bar(['פלסמיד\n(טרנספורמציה)', 'פאג׳\n(הדבקה)'], [1e6, 1e9], color=[GIVEN, GOAL], alpha=0.75)
    ax.set_yscale('log'); ax.set_ylabel('מושבות לכל µg DNA', fontsize=8); ax.tick_params(labelsize=8)
    ax.text(1, 2e9, 'פי 1000 יעיל יותר', ha='center', fontsize=8, color=GOAL)


# ---------- B11-10 reporter genes, RT, Western ----------
@fig('B11-10-a')
def _():
    ax = canvas(5.6, 2.2); _lim(ax, -0.3, 9.4, -1.2, 1.5)
    ax.add_patch(_R11c((0.2, 0.3), 2.0, 0.55, fc=GIVEN, alpha=0.5, ec=GIVEN))
    ax.text(1.2, 0.575, 'פרומוטור', ha='center', va='center', fontsize=8)
    ax.add_patch(_R11c((2.2, 0.3), 2.2, 0.55, fc=AUX, alpha=0.5, ec=AUX))
    ax.text(3.3, 0.575, 'גן מדווח (GFP)', ha='center', va='center', fontsize=8)
    ax.annotate('', (5.4, 0.55), (4.6, 0.55), arrowprops=dict(arrowstyle='-|>', color=GR))
    ax.add_patch(_C11c((6.3, 0.55), 0.6, fc='#39d353', alpha=0.75, ec=AUX))
    ax.text(6.3, 0.55, 'GFP', ha='center', va='center', fontsize=8)
    ax.annotate('', (8.0, 0.55), (7.0, 0.55), arrowprops=dict(arrowstyle='-|>', color=GR))
    ax.text(8.7, 0.55, 'פלואורסצנציה\nירוקה', ha='center', va='center', fontsize=8, color=AUX)
    ax.text(2.6, -0.5, 'הפרומוטור פעיל ⟵ יש חלבון ירוק ⟵ רואים את הביטוי', ha='center', fontsize=8)


@fig('B11-10-b')
def _():
    ax = canvas(5.6, 2.2); _lim(ax, -0.3, 9.6, -1.1, 1.4)
    _seqrow(ax, 'AUGCCAUGG', 0.5, 0.8, dx=0.42, size=8)
    ax.text(4.6, 0.8, 'mRNA (בלי אינטרונים)', fontsize=8, va='center')
    ax.annotate('', (1.9, 0.25), (1.9, 0.55), arrowprops=dict(arrowstyle='-|>', color=PURP))
    ax.text(2.15, 0.35, 'רוורס טרנסקריפטאז', fontsize=8, color=PURP, va='center')
    _seqrow(ax, 'TACGGTACC', 0.5, -0.1, dx=0.42, size=8)
    ax.text(4.6, -0.1, 'cDNA', fontsize=8, va='center')
    ax.text(4.6, -0.8, 'ה-cDNA מייצג רק גנים שבוטאו בתא הזה', ha='center', fontsize=8, color=AUX)


@fig('B11-10-e1')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(5.4, 2.3))
    for a in (a1, a2):
        a.set_aspect('equal'); a.axis('off'); a.set_xlim(-1.3, 1.3); a.set_ylim(-1.3, 1.3)
        a.add_patch(_C11c((0, 0), 1.15, fc='#111820', ec=GR))
    rng = np.random.default_rng(5)
    for k, (a, n, c, t) in enumerate(((a1, 3, '#2a3340', 'בלי ארבינוז: אין ביטוי'), (a2, 3, '#39d353', 'עם ארבינוז: ביטוי GFP'))):
        pts = rng.uniform(-0.65, 0.65, (n * 6, 2))
        for px, py in pts:
            a.add_patch(_C11c((px, py), 0.075, fc=c, ec='none'))
        a.set_title(t, fontsize=8, color=AUX if k else GR)


@fig('B11-10-e2')
def _():
    ax = canvas(5.6, 2.6); _lim(ax, -0.3, 9.6, -0.6, 3.2)
    _gel(ax, [[2.4], [2.4, 1.5], [1.5]], x0=0.3, w=0.9, gap=0.4, top=2.8, bottom=0.4,
         labels=['שריר', 'כבד', 'מוח'])
    ax.text(5.6, 2.45, 'פס 2.4: הגן שנבדק', fontsize=8, color=GIVEN)
    ax.text(5.6, 1.55, 'פס 1.5: גן בקרה (אקטין)', fontsize=8, color=GIVEN)
    ax.text(5.6, 0.5, 'במוח הגן לא מבוטא;\nגן הבקרה מראה\nשה-RNA היה תקין', fontsize=8, va='bottom')


@fig('B11-10-y1')
def _():
    ax = canvas(5.6, 2.4); _lim(ax, -0.3, 9.6, -1.0, 2.0)
    _flow(ax, ['הפרדת\nחלבונים בג׳ל', 'העברה\nלממברנה', 'נוגדן ראשוני\n(לחלבון שלנו)', 'נוגדן שניוני\n+ אנזים', 'פס צבוע\nאו מואר'],
          w=1.55, gap=0.45, size=8, cols=[GIVEN, GR, AUX, KEY, GOAL])
    ax.text(4.6, 1.55, 'תספיג מערבי (Western blot): מזהה חלבון מסוים בתערובת', ha='center', fontsize=8)


@fig('B11-10-y2')
def _():
    ax = canvas(5.0, 2.2); _lim(ax, -0.4, 8.2, -1.2, 1.4)
    for i, (t, c, ok) in enumerate((('mRNA', GOAL, 'רק גנים מבוטאים'), ('DNA גנומי', GIVEN, 'כל הגנים, עם אינטרונים'))):
        y = 0.55 - i * 1.1
        ax.add_patch(_R11c((0.2, y - 0.22), 1.7, 0.44, fc=c, alpha=0.4, ec=c))
        ax.text(1.05, y, t, ha='center', va='center', fontsize=8)
        ax.text(2.2, y, ok, fontsize=8, va='center')
    ax.text(6.3, 0.0, 'לכן ספריית cDNA\nשונה בין רקמות,\nוספריית DNA גנומי\nזהה בכולן', fontsize=8, va='center', color=AUX)


@fig('B11-10-y3')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.4))
    t = np.linspace(0, 10, 200)
    ax.plot(t, 100 * (1 - np.exp(-t / 1.6)), color=AUX, lw=2, label='mRNA (שעתוק)')
    ax.plot(t, 100 * (1 - np.exp(-np.clip(t - 1.5, 0, None) / 2.4)), color=PURP, lw=2, label='חלבון')
    ax.legend(fontsize=8, frameon=False); _axstyle(ax, 'זמן אחרי ההשראה (שעות)', '% מהמקסימום')


# ---------- B11-11 qPCR and DNA chips ----------
@fig('B11-11-a')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.6))
    c = np.linspace(0, 40, 300)
    for n0, col, lab, ct in ((1.0, GIVEN, 'ריכוז התחלתי גבוה', 18), (0.1, AUX, 'בינוני', 21.3), (0.01, GOAL, 'נמוך', 24.6)):
        y = 100 / (1 + np.exp(-(c - ct - 6) / 1.6))
        ax.plot(c, y, color=col, lw=2, label=lab)
        ax.plot([ct, ct], [0, 12], color=col, ls=':', lw=1)
    ax.axhline(12, color=KEY, ls='--', lw=1.2); ax.text(1, 15, 'סף (threshold)', fontsize=8, color=KEY)
    ax.legend(fontsize=8, frameon=False, loc='center right'); _axstyle(ax, 'מספר מחזורים', 'פלואורסצנציה')


@fig('B11-11-b')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.4))
    ct = np.array([18.0, 21.3, 24.6, 27.9]); logn = np.array([2, 1, 0, -1])
    ax.plot(logn, ct, 'o-', color=GIVEN)
    _axstyle(ax, 'log₁₀ של כמות ה-DNA ההתחלתית', 'Ct')
    ax.text(-0.9, 19.5, 'ירידה של ~3.3 מחזורים\nלכל פי 10', fontsize=8, color=GOAL)


@fig('B11-11-e1')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.4))
    ax.bar(['בריא', 'גידול'], [1.0, 8.0], color=[GR, GOAL], alpha=0.8)
    ax.set_ylabel('ביטוי יחסי', fontsize=8); ax.tick_params(labelsize=8)
    ax.text(1, 8.4, 'ΔΔCt = −3 ⟵ פי 8', ha='center', fontsize=9, color=GOAL)
    for s in ('top', 'right'):
        ax.spines[s].set_visible(False)


@fig('B11-11-e2')
def _():
    ax = canvas(4.6, 3.0); _lim(ax, -0.4, 5.0, -0.6, 4.6)
    rng = np.random.default_rng(3)
    for i in range(8):
        for j in range(8):
            v = rng.normal()
            c = (0.85, 0.1, 0.1) if v > 0.4 else ((0.1, 0.65, 0.2) if v < -0.4 else (0.85, 0.82, 0.1))
            ax.add_patch(_C11c((0.4 + j * 0.55, 0.4 + i * 0.5), 0.2, fc=c, alpha=0.85, ec='none'))
    ax.add_patch(_R11c((0.05, 0.05), 4.4, 4.0, fill=False, ec=GR))
    ax.text(2.25, 4.35, 'שבב DNA: כל נקודה = גן אחד', ha='center', fontsize=9)
    for x, c, s in ((0.4, (0.85, 0.1, 0.1), 'עלה בחולה'), (2.0, (0.1, 0.65, 0.2), 'ירד'), (3.4, (0.85, 0.82, 0.1), 'ללא שינוי')):
        ax.add_patch(_C11c((x, -0.35), 0.13, fc=c, ec='none')); ax.text(x + 0.2, -0.35, s, fontsize=7, va='center')


@fig('B11-11-y1')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.5))
    c = np.linspace(0, 40, 300)
    for ct, col, lab in ((20, GIVEN, 'דגימה א׳: Ct = 20'), (30, GOAL, 'דגימה ב׳: Ct = 30')):
        ax.plot(c, 100 / (1 + np.exp(-(c - ct - 6) / 1.6)), color=col, lw=2, label=lab)
    ax.axhline(12, color=KEY, ls='--', lw=1.2)
    ax.legend(fontsize=8, frameon=False, loc='center right'); _axstyle(ax, 'מחזורים', 'פלואורסצנציה')
    ax.text(2, 70, 'הפרש 10 מחזורים\n= פי 2¹⁰ ≈ 1000', fontsize=8, color=GOAL)


@fig('B11-11-y2')
def _():
    ax = canvas(5.4, 2.0); _lim(ax, -0.3, 9.0, -1.1, 1.3)
    for i, (t, s, c) in enumerate((('PCR רגיל', 'מודדים בסוף:\nיש / אין', GIVEN), ('qPCR', 'מודדים בכל מחזור:\nכמה היה בהתחלה', AUX), ('RT-qPCR', 'מ-RNA ל-cDNA\nואז qPCR', PURP))):
        _bx(ax, i * 3.0, 0, 2.7, 0.95, c, s, size=8)
        ax.text(i * 3.0 + 1.35, 1.1, t, ha='center', fontsize=9, color=c)


@fig('B11-11-y3')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.4))
    g = ['גן 1', 'גן 2', 'גן 3', 'גן 4', 'גן 5']
    v = [3.2, 0.1, -2.8, 0.0, 1.1]
    ax.barh(g, v, color=[GOAL if x > 0.5 else (AUX if x < -0.5 else GR) for x in v], alpha=0.8)
    ax.axvline(0, color=INK, lw=0.8); ax.axvline(0.5, color=GR, ls=':'); ax.axvline(-0.5, color=GR, ls=':')
    ax.set_xlabel('log₂ של יחס הביטוי (חולה / בריא)', fontsize=8); ax.tick_params(labelsize=8)
    for s in ('top', 'right'):
        ax.spines[s].set_visible(False)


# ---------- B11-12 CRISPR ----------
@fig('B11-12-a')
def _():
    ax = canvas(5.8, 2.4); _lim(ax, -0.3, 9.8, -1.4, 1.6)
    _phage(ax, 0.7, 0.3, 0.7)
    ax.text(0.7, -0.95, 'פאג׳ תוקף', ha='center', fontsize=8)
    ax.annotate('', (2.6, 0.4), (1.5, 0.4), arrowprops=dict(arrowstyle='-|>', color=GR))
    ax.add_patch(_R11c((2.8, 0.15), 4.4, 0.5, fc='#d0d7de', ec=GR))
    for i in range(4):
        ax.add_patch(_R11c((3.1 + i * 1.05, 0.15), 0.42, 0.5, fc=GOAL, alpha=0.5, ec='white'))
        ax.add_patch(_Pg11c([[3.62 + i * 1.05, 0.15], [4.04 + i * 1.05, 0.15], [3.83 + i * 1.05, 0.65]], closed=True, fc=AUX, alpha=0.5, ec='none'))
    ax.text(5.0, 0.95, 'מערך CRISPR בחיידק', ha='center', fontsize=9)
    ax.text(3.3, -0.35, 'מרווחים: זיכרון\nמפאגים קודמים', fontsize=8, color=GOAL)
    ax.text(6.4, -0.35, 'חזרות', fontsize=8, color=AUX)
    ax.annotate('', (8.4, 0.4), (7.4, 0.4), arrowprops=dict(arrowstyle='-|>', color=GR))
    ax.text(9.1, 0.4, 'RNA מנחה\n+ Cas9', ha='center', va='center', fontsize=8, color=PURP)


@fig('B11-12-b')
def _():
    ax = canvas(5.6, 2.6); _lim(ax, -0.4, 9.4, -1.6, 1.6)
    _cas9(ax, 2.6, 0.25, 1.5)
    _seqrow(ax, 'ACGTTCAAGCTGATCGTACC', 0.4, 0.25, dx=0.33, size=7)
    ax.text(0.4 + 19 * 0.33 + 0.75, 0.25, 'TGG', ha='center', va='center', fontsize=8, color=GOAL)
    ax.add_patch(_R11c((0.4 + 19 * 0.33 + 0.28, 0.03), 0.94, 0.44, fill=False, ec=GOAL, lw=1.4))
    ax.text(0.4 + 19 * 0.33 + 0.75, 0.78, 'PAM', ha='center', fontsize=8, color=GOAL)
    ax.text(3.6, -0.45, 'RNA מנחה: 20 בסיסים שמתאימים למטרה', ha='center', fontsize=8, color=PURP)
    ax.plot([0.4 + 16.2 * 0.33, 0.4 + 16.2 * 0.33], [-0.15, -1.1], color=GOAL, lw=1.6)
    ax.text(0.4 + 16.2 * 0.33 + 0.15, -1.15, 'החיתוך: 3 בסיסים לפני ה-PAM', fontsize=8, color=GOAL, va='top')


@fig('B11-12-e1')
def _():
    ax = canvas(5.4, 2.4); _lim(ax, -0.3, 9.2, -1.6, 1.4)
    ax.text(4.5, 1.15, 'שבר דו-גדילי', ha='center', fontsize=9, color=GOAL)
    _bx(ax, 0.1, 0.1, 4.0, 0.85, KEY, 'NHEJ: חיבור קצוות\nחסרים או נוספים בסיסים', size=8)
    _bx(ax, 4.9, 0.1, 4.0, 0.85, AUX, 'HDR: תיקון לפי תבנית\nמכניסים רצף מתוכנן', size=8)
    ax.text(2.1, -0.4, '⟵ שיבוש הגן (knockout)', ha='center', fontsize=8, color=KEY)
    ax.text(6.9, -0.4, '⟵ תיקון או החלפת גן', ha='center', fontsize=8, color=AUX)
    ax.text(4.5, -1.15, 'NHEJ נפוץ יותר בתאים; HDR דורש תבנית ופעיל בעיקר בחלוקה', ha='center', fontsize=8, color=GR)


@fig('B11-12-e2')
def _():
    ax = canvas(5.6, 2.2); _lim(ax, -0.3, 9.6, -1.2, 1.3)
    _seqrow(ax, 'ATGGCTCAGTTAGGACTTCG', 0.4, 0.65, dx=0.42, size=7)
    ax.text(9.0, 0.65, 'מקור', fontsize=8, va='center')
    _seqrow(ax, 'ATGGCTCAG', 0.4, -0.35, dx=0.42, size=7)
    _seqrow(ax, 'ATTAGGACTTC', 0.4 + 9 * 0.42, -0.35, dx=0.42, size=7, cmap={'A': GOAL, 'T': GOAL, 'G': GOAL, 'C': GOAL})
    ax.text(9.0, -0.35, '‎+A', fontsize=8, va='center', color=GOAL)
    ax.text(4.6, -0.95, 'תוספת בסיס אחד ⟵ הזזת מסגרת הקריאה ⟵ חלבון שגוי', ha='center', fontsize=8, color=GOAL)


@fig('B11-12-y1')
def _():
    ax = canvas(5.6, 2.0); _lim(ax, -0.3, 9.6, -1.1, 1.2)
    _flow(ax, ['בוחרים מטרה\nליד PAM', 'מתכננים\nRNA מנחה', 'מכניסים\nCas9 + gRNA', 'שבר\nדו-גדילי', 'תיקון:\nNHEJ / HDR'],
          w=1.55, gap=0.45, size=8, cols=[GIVEN, PURP, AUX, GOAL, KEY])


@fig('B11-12-y2')
def _():
    ax = canvas(5.4, 2.2); _lim(ax, -0.3, 9.0, -1.2, 1.4)
    _seqrow(ax, 'ACGTTCAAGCTGATCGTACC', 0.4, 0.5, dx=0.33, size=7)
    ax.text(7.5, 0.5, 'מטרה מדויקת', fontsize=8, va='center', color=AUX)
    _seqrow(ax, 'ACGTTCAAGCTGATCCTACG', 0.4, -0.5, dx=0.33, size=7)
    for i in (15, 19):
        ax.add_patch(_R11c((0.4 + i * 0.33 - 0.15, -0.72), 0.3, 0.44, fill=False, ec=GOAL, lw=1.4))
    ax.text(7.5, -0.5, 'אתר מחוץ למטרה:\n2 אי-התאמות', fontsize=8, va='center', color=GOAL)


@fig('B11-12-y3')
def _():
    ax = canvas(5.4, 2.2); _lim(ax, -0.3, 9.0, -1.0, 1.5)
    for i, (t, s, c) in enumerate((('תאים סומטיים', 'חולה אחד\nלא עובר לצאצאים', AUX), ('תאי מין / עובר', 'כל התאים\nעובר לדורות הבאים', GOAL))):
        _bx(ax, i * 4.7, 0.1, 4.2, 1.0, c, s, size=8)
        ax.text(i * 4.7 + 2.1, 1.25, t, ha='center', fontsize=9, color=c)
    ax.text(4.5, -0.6, 'אותו כלי מולקולרי, שאלה אתית שונה לגמרי', ha='center', fontsize=8, color=GR)


# ---------- B11-13 lab 7: pGLO ----------
@fig('B11-13-a')
def _():
    ax = canvas(5.0, 2.8); _lim(ax, -3.2, 3.2, -1.8, 1.8)
    _plasmid(ax, 0, 0, 1.05, [(55, 115, AUX, 'GFP'), (10, 50, KEY, 'pBAD'), (140, 205, GOAL, 'bla (ampR)'), (235, 290, GIVEN, 'araC'), (300, 345, PURP, 'ori')], 'pGLO')


@fig('B11-13-b')
def _():
    ax = canvas(5.8, 2.0); _lim(ax, -0.3, 9.8, -1.0, 1.3)
    _flow(ax, ['תאים ב-CaCl₂\nעל קרח', 'הוספת\npGLO', 'הלם חום\n42°C, 50 שנ׳', 'קרח\nואז מצע', 'דגירה\nבצלחות'],
          w=1.55, gap=0.45, size=8, cols=[GIVEN, PURP, GOAL, GIVEN, AUX])


@fig('B11-13-e1')
def _():
    f, axs = plt.subplots(1, 4, figsize=(6.0, 2.1))
    specs = [('LB', '+pGLO', 60, 'white', 'מדשאה'), ('LB/amp', '+pGLO', 14, 'white', 'מושבות'),
             ('LB/amp/ara', '+pGLO', 14, '#39d353', 'ירוקות'), ('LB/amp', 'בלי pGLO', 0, 'white', 'אין גידול')]
    rng = np.random.default_rng(7)
    for a, (m, p, n, col, note) in zip(axs, specs):
        a.set_aspect('equal'); a.axis('off'); a.set_xlim(-1.35, 1.35); a.set_ylim(-1.6, 1.35)
        a.add_patch(_C11c((0, 0), 1.15, fc='#f6f1dd', ec=GR, lw=1.2))
        if n > 40:
            a.add_patch(_C11c((0, 0), 1.05, fc='#ded6ae', ec='none'))
        else:
            for _ in range(n):
                while True:
                    px, py = rng.uniform(-0.9, 0.9, 2)
                    if px * px + py * py < 0.8:
                        break
                a.add_patch(_C11c((px, py), 0.09, fc=col, ec=GR, lw=0.5))
        a.text(0, -1.3, f'{m}\n{p} · {note}', ha='center', va='top', fontsize=7)


@fig('B11-13-e2')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.3))
    _hbars(ax, ['0.1 µg DNA', '200 מושבות'], [0.1, 200], [GIVEN, AUX], unit='', fmt='{:g}')
    ax.set_xscale('log'); ax.set_xlim(0.02, 4000)
    ax.set_title('יעילות = 200 / 0.1 = 2,000 מושבות ל-µg', fontsize=9, color=GOAL)


@fig('B11-13-y1')
def _():
    ax = canvas(5.4, 2.2); _lim(ax, -0.3, 9.2, -1.3, 1.4)
    ax.add_patch(_R11c((0.3, 0.2), 3.6, 0.7, fc=KEY, alpha=0.15, ec=KEY))
    ax.text(2.1, 0.55, 'בלי ארבינוז: araC חוסם', ha='center', va='center', fontsize=8)
    ax.add_patch(_R11c((5.3, 0.2), 3.6, 0.7, fc=AUX, alpha=0.2, ec=AUX))
    ax.text(7.1, 0.55, 'עם ארבינוז: שעתוק GFP', ha='center', va='center', fontsize=8)
    ax.annotate('', (5.2, 0.55), (4.0, 0.55), arrowprops=dict(arrowstyle='-|>', color=GR))
    ax.text(4.6, 0.95, 'ארבינוז', ha='center', fontsize=8, color=GOAL)
    ax.text(4.6, -0.65, 'הגן נמצא בתא בכל מקרה; הארבינוז קובע אם הוא מבוטא', ha='center', fontsize=8)


@fig('B11-13-y2')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.3))
    ax.bar(['−pGLO\nLB', '−pGLO\nLB/amp', '+pGLO\nLB', '+pGLO\nLB/amp'], [1e9, 0, 1e9, 2e2], color=[GR, GOAL, GR, AUX], alpha=0.8)
    ax.set_yscale('symlog', linthresh=1); ax.set_ylabel('מושבות', fontsize=8); ax.tick_params(labelsize=7)
    for s in ('top', 'right'):
        ax.spines[s].set_visible(False)


@fig('B11-13-y3')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.3))
    ax.bar(['ללא\nהלם חום', 'הלם חום\n42°C', 'בלי\nCaCl₂'], [5, 200, 2], color=[KEY, AUX, GOAL], alpha=0.8)
    ax.set_ylabel('מושבות', fontsize=8); ax.tick_params(labelsize=8)
    for s in ('top', 'right'):
        ax.spines[s].set_visible(False)


# ---------- B11-14 lab 8: CRISPR in E. coli ----------
@fig('B11-14-a')
def _():
    ax = canvas(5.8, 2.0); _lim(ax, -0.3, 9.8, -1.0, 1.3)
    _flow(ax, ['תאים עם\nlacZ תקין', 'הכנסת\nCas9 + gRNA', 'שבר\nב-lacZ', 'תיקון NHEJ\nעם שגיאה', 'מושבות\nלבנות'],
          w=1.55, gap=0.45, size=8, cols=[GIVEN, PURP, GOAL, KEY, GR])


@fig('B11-14-b')
def _():
    ax = canvas(5.2, 2.6); _lim(ax, -0.4, 6.4, -1.0, 2.4)
    _bwplate(ax, 1.5, 0.9, 1.25, 0, 18, seed=2, lab_='בקרה: בלי gRNA')
    _bwplate(ax, 4.6, 0.9, 1.25, 11, 7, seed=4, lab_='ניסוי: עם gRNA')
    ax.text(3.0, 2.25, 'סינון כחול-לבן על X-gal', ha='center', fontsize=9)


@fig('B11-14-e1')
def _():
    ax = canvas(5.4, 2.2); _lim(ax, -0.3, 9.2, -1.2, 1.3)
    _bx(ax, 0.2, 0.3, 2.6, 0.7, GIVEN, 'lacZ תקין', size=9)
    ax.annotate('', (3.6, 0.65), (2.9, 0.65), arrowprops=dict(arrowstyle='-|>', color=GR))
    _bx(ax, 3.7, 0.3, 2.3, 0.7, AUX, 'בטא-גלקטוזידאז', size=8)
    ax.annotate('', (6.8, 0.65), (6.1, 0.65), arrowprops=dict(arrowstyle='-|>', color=GR))
    ax.text(6.95, 0.65, 'X-gal ⟵ כחול', fontsize=8, va='center', color='#1f4fbf')
    ax.text(4.6, -0.55, 'lacZ משובש ⟵ אין אנזים ⟵ מושבה לבנה', ha='center', fontsize=8, color=GOAL)


@fig('B11-14-e2')
def _():
    f, ax = plt.subplots(figsize=(4.2, 2.4))
    ax.bar(['כחולות', 'לבנות'], [7, 11], color=['#1f4fbf', GR], alpha=0.8)
    ax.set_ylabel('מספר מושבות', fontsize=8); ax.tick_params(labelsize=8)
    ax.text(0.5, 12.2, 'יעילות עריכה: 11 / 18 ≈ 61%', ha='center', fontsize=9, color=GOAL)
    ax.set_ylim(0, 14)
    for s in ('top', 'right'):
        ax.spines[s].set_visible(False)


@fig('B11-14-y1')
def _():
    ax = canvas(5.2, 2.2); _lim(ax, -0.4, 6.4, -1.0, 2.0)
    _bwplate(ax, 1.5, 0.8, 1.2, 1, 17, seed=11, lab_='בקרה: 1 לבנה מתוך 18')
    _bwplate(ax, 4.6, 0.8, 1.2, 11, 7, seed=4, lab_='ניסוי: 11 לבנות מתוך 18')
    ax.text(3.0, 1.95, 'חשוב להשוות לרקע הטבעי', ha='center', fontsize=8, color=GOAL)


@fig('B11-14-y2')
def _():
    ax = canvas(5.6, 2.2); _lim(ax, -0.3, 9.6, -1.1, 1.3)
    _seqrow(ax, 'GGCACCGATCGCCCTTCC', 0.4, 0.55, dx=0.44, size=7)
    ax.text(8.9, 0.55, 'תקין', fontsize=8, va='center', color=AUX)
    _seqrow(ax, 'GGCACCGAT', 0.4, -0.45, dx=0.44, size=7)
    _seqrow(ax, 'CCCTTCC', 0.4 + 9 * 0.44, -0.45, dx=0.44, size=7, cmap={'A': GOAL, 'T': GOAL, 'G': GOAL, 'C': GOAL})
    ax.text(8.9, -0.45, 'חסר C', fontsize=8, va='center', color=GOAL)


@fig('B11-14-y3')
def _():
    ax = canvas(5.6, 1.8); _lim(ax, -0.2, 9.8, -0.7, 1.1)
    _flow(ax, ['בחירת\nמושבה לבנה', 'PCR על\nאזור המטרה', 'ריצוף', 'השוואה\nלרצף המקורי'], w=2.1, gap=0.5, size=8,
          cols=[GR, GIVEN, PURP, AUX])
