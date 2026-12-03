# Biotechnology grade 12, lessons 7-10: immunology
from matplotlib.patches import Circle as _C12b, Rectangle as _R12b, Ellipse as _E12b, Polygon as _Pg12b, Wedge as _W12b


def _ab(ax, x, y, s=1.0, c=GIVEN, fc=None, lw=2.2):
    """Y-shaped antibody centred near (x, y)."""
    ax.plot([x, x], [y - 0.55 * s, y], color=c, lw=lw)
    ax.plot([x, x - 0.4 * s], [y, y + 0.5 * s], color=c, lw=lw)
    ax.plot([x, x + 0.4 * s], [y, y + 0.5 * s], color=c, lw=lw)
    if fc:
        ax.add_patch(_C12b((x - 0.4 * s, y + 0.52 * s), 0.1 * s, fc=fc, ec='none'))
        ax.add_patch(_C12b((x + 0.4 * s, y + 0.52 * s), 0.1 * s, fc=fc, ec='none'))


def _agn(ax, x, y, s=1.0, c=GOAL):
    ax.add_patch(_Pg12b([[x - 0.16 * s, y + 0.1 * s], [x + 0.16 * s, y + 0.1 * s], [x, y - 0.18 * s]], closed=True, fc=c, alpha=0.75, ec='none'))


def _well(ax, x, y, r, c, a=0.8):
    ax.add_patch(_C12b((x, y), r, fc=c, alpha=a, ec=GR, lw=0.8))


# ---------- B12-07 immune response ----------
@fig('B12-07-a')
def _():
    ax = canvas(5.8, 2.4); _lim(ax, -0.3, 9.6, -1.4, 1.6)
    _bx(ax, 0.1, 0.1, 4.2, 1.1, GIVEN, 'מולדת (טבעית)\nמחסומים, בלענים, דלקת\nמהירה, לא ספציפית, בלי זיכרון', size=8)
    _bx(ax, 5.2, 0.1, 4.2, 1.1, AUX, 'נרכשת (סגולית)\nתאי B ו-T, נוגדנים\nאיטית, ספציפית, עם זיכרון', size=8)
    ax.annotate('', (5.1, 0.65), (4.4, 0.65), arrowprops=dict(arrowstyle='-|>', color=GR))
    ax.text(4.75, 0.95, 'ימים', ha='center', fontsize=7, color=GR)
    ax.text(4.8, -0.75, 'שתי הזרועות פועלות יחד: המולדת קונה זמן, הנרכשת מחסלת ומזכרת', ha='center', fontsize=8)


@fig('B12-07-b')
def _():
    f, ax = plt.subplots(figsize=(5.0, 2.6))
    t = np.linspace(0, 60, 500)
    p1 = 18 * np.exp(-((t - 17) / 7.5) ** 2)
    p2 = 170 * np.exp(-((t - 38) / 6.5) ** 2)
    ax.semilogy(t, np.clip(p1 + p2, 0.4, None), color=GIVEN, lw=2)
    for x, lab, c in ((10, 'מפגש ראשון', GR), (31, 'מפגש שני', GOAL)):
        ax.axvline(x, color=c, ls=':', lw=1.2)
        ax.text(x + 0.8, 0.6, lab, fontsize=8, color=c, rotation=90, va='bottom')
    ax.text(17, 26, 'תגובה ראשונית', ha='center', fontsize=8)
    ax.text(40, 230, 'תגובה שניונית:\nמהירה וחזקה', ha='center', fontsize=8, color=GOAL)
    _axstyle(ax, 'ימים', 'ריכוז נוגדנים (לוגריתמי)')
    ax.set_ylim(0.4, 900)


@fig('B12-07-c')
def _():
    ax = canvas(5.6, 2.6); _lim(ax, -0.4, 9.4, -1.6, 1.6)
    ax.add_patch(_C12b((1.1, 0.3), 0.6, fc=GIVEN, alpha=0.25, ec=GIVEN))
    ax.text(1.1, 0.3, 'תא B', ha='center', va='center', fontsize=8)
    _agn(ax, 1.1, 1.15, 1.2)
    ax.text(1.1, -0.65, 'מזהה אנטיגן\nבצורתו המקורית', ha='center', fontsize=7)
    ax.add_patch(_C12b((4.6, 0.3), 0.6, fc=AUX, alpha=0.25, ec=AUX))
    ax.text(4.6, 0.3, 'תא T', ha='center', va='center', fontsize=8)
    ax.plot([4.1, 4.3], [1.05, 1.05], color=KEY, lw=3)
    ax.plot([4.9, 5.1], [1.05, 1.05], color=KEY, lw=3)
    _agn(ax, 4.6, 1.12, 1.0)
    ax.text(4.6, -0.65, 'מזהה רק פפטיד\nמוצג על MHC', ha='center', fontsize=7)
    ax.text(7.9, 0.3, 'לכן תא T מגלה\nגם זיהום בתוך תא', ha='center', va='center', fontsize=8, color=AUX)


@fig('B12-07-e1')
def _():
    ax = canvas(5.6, 2.4); _lim(ax, -0.4, 9.4, -1.5, 1.6)
    ax.text(2.1, 1.3, 'מפגש ראשון', ha='center', fontsize=9, color=GR)
    ax.add_patch(_C12b((0.8, 0.45), 0.3, fc=GIVEN, alpha=0.3, ec=GIVEN))
    ax.annotate('', (2.4, 0.45), (1.3, 0.45), arrowprops=dict(arrowstyle='-|>', color=GR))
    ax.text(1.85, 0.75, 'ימים', ha='center', fontsize=7, color=GR)
    for k, (dx, dy) in enumerate(((0, 0.75), (0, 0.15), (0.62, 0.45))):
        ax.add_patch(_C12b((2.75 + dx, dy), 0.22, fc=PURP, alpha=0.35, ec=PURP))
    ax.text(3.0, -0.45, 'מעט תאים ⟵ תגובה\nאיטית וחלשה (IgM)', ha='center', fontsize=8)
    ax.plot([4.75, 4.75], [-0.9, 1.15], color='#d0d7de', lw=1.2, ls='--')
    ax.text(7.2, 1.3, 'מפגש שני', ha='center', fontsize=9, color=GOAL)
    rng = np.random.default_rng(3)
    for k in range(12):
        ax.add_patch(_C12b((5.6 + (k % 4) * 0.42, 0.9 - (k // 4) * 0.45), 0.19, fc=PURP, alpha=0.45, ec=PURP))
    ax.annotate('', (8.6, 0.45), (7.5, 0.45), arrowprops=dict(arrowstyle='-|>', color=GOAL))
    ax.text(8.05, 0.75, 'יום', ha='center', fontsize=7, color=GOAL)
    ax.add_patch(_C12b((9.0, 0.45), 0.3, fc=GOAL, alpha=0.4, ec=GOAL))
    ax.text(6.9, -0.45, 'תאי זיכרון רבים ⟵ תגובה\nמהירה וחזקה (IgG)', ha='center', fontsize=8, color=GOAL)
    ax.text(4.7, -1.2, 'תאי הזיכרון הם ההבדל: הם רבים יותר וזיקתם גבוהה יותר', ha='center', fontsize=8, color=GR)


@fig('B12-07-e2')
def _():
    ax = canvas(5.8, 2.2); _lim(ax, -0.3, 9.8, -1.1, 1.4)
    _flow(ax, ['אנטיגן נכנס', 'תא מציג\nאנטיגן', 'הפעלת\nתא T עוזר', 'שגשוג\nתאי B', 'תאי פלסמה\n+ תאי זיכרון'],
          w=1.55, gap=0.45, size=8, cols=[GOAL, KEY, AUX, GIVEN, PURP])


@fig('B12-07-y1')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.5))
    t = np.linspace(0, 40, 400)
    ax.plot(t, 60 * np.exp(-((t - 12) / 5) ** 2) + 1, color=GOAL, lw=2, label='IgM')
    ax.plot(t, 110 * np.exp(-((t - 22) / 8) ** 2) + 1, color=GIVEN, lw=2, label='IgG')
    ax.legend(fontsize=8, frameon=False); _axstyle(ax, 'ימים מההדבקה', 'ריכוז בדם')


@fig('B12-07-y2')
def _():
    ax = canvas(5.4, 2.4); _lim(ax, -0.3, 9.0, -1.3, 1.4)
    for i, (t, s, c) in enumerate((('תא B', 'מייצר נוגדנים\nחסינות הומורלית', GIVEN), ('T עוזר (CD4)', 'מפעיל B ו-T\nרכז המערכת', AUX), ('T רוצח (CD8)', 'הורג תאים נגועים\nוסרטניים', GOAL))):
        _bx(ax, i * 3.0, 0, 2.7, 1.0, c, s, size=8)
        ax.text(i * 3.0 + 1.35, 1.2, t, ha='center', fontsize=9, color=c)


@fig('B12-07-y3')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.4))
    ax.bar(['זיהוי', 'מהירות', 'זיכרון'], [1, 1, 1], color=[GIVEN, AUX, GOAL], alpha=0.2)
    ax.set_yticks([]); ax.tick_params(labelsize=8)
    for i, (a, b) in enumerate((('מולדת: דפוסים\nכלליים', 'נרכשת: אנטיגן\nמסוים'), ('דקות עד שעות', 'ימים'), ('אין', 'יש'))):
        ax.text(i, 0.72, a, ha='center', fontsize=7, color=GR)
        ax.text(i, 0.28, b, ha='center', fontsize=7, color=GOAL)
    for s in ('top', 'right', 'left'):
        ax.spines[s].set_visible(False)


# ---------- B12-08 antibodies ----------
@fig('B12-08-a')
def _():
    ax = canvas(5.2, 2.8); _lim(ax, -2.6, 2.6, -1.6, 1.8)
    _ab(ax, 0, -0.35, 1.9, GIVEN, lw=5)
    ax.text(-1.45, 1.3, 'אזור משתנה (V)\nנקשר לאנטיגן', ha='center', fontsize=8, color=GOAL)
    ax.add_patch(_C12b((-0.76, 0.62), 0.17, fc=GOAL, alpha=0.5, ec='none'))
    ax.add_patch(_C12b((0.76, 0.62), 0.17, fc=GOAL, alpha=0.5, ec='none'))
    ax.text(1.45, -0.05, 'אזור קבוע (C)\nנקשר לתאי החיסון', ha='center', fontsize=8, color=AUX)
    ax.annotate('שרשרת כבדה', (0.0, -0.9), (-1.45, -1.15), fontsize=7, color=GR, arrowprops=dict(arrowstyle='->', color=GR, lw=0.8))
    ax.annotate('שרשרת קלה', (0.62, 0.42), (1.85, 1.1), fontsize=7, color=GR, ha='center', arrowprops=dict(arrowstyle='->', color=GR, lw=0.8))


@fig('B12-08-b')
def _():
    ax = canvas(5.8, 2.4); _lim(ax, -0.4, 9.6, -1.5, 1.6)
    ax.text(2.2, 1.3, 'רב-שבטיים (פוליקלונליים)', ha='center', fontsize=9, color=GIVEN)
    _agn(ax, 2.2, 0.25, 2.4)
    for dx, c in ((-1.3, GIVEN), (-0.45, AUX), (0.45, KEY), (1.3, PURP)):
        _ab(ax, 2.2 + dx, -0.95, 0.7, c)
    ax.text(2.2, -1.35, 'אתרים שונים על אותו אנטיגן', ha='center', fontsize=7)
    ax.text(7.2, 1.3, 'חד-שבטיים (מונוקלונליים)', ha='center', fontsize=9, color=GOAL)
    _agn(ax, 7.2, 0.25, 2.4)
    for dx in (-1.3, -0.45, 0.45, 1.3):
        _ab(ax, 7.2 + dx, -0.95, 0.7, GOAL)
    ax.text(7.2, -1.35, 'כולם זהים, אתר אחד בדיוק', ha='center', fontsize=7)


@fig('B12-08-e1')
def _():
    ax = canvas(5.8, 2.2); _lim(ax, -0.3, 9.8, -1.1, 1.4)
    _flow(ax, ['חיסון עכבר\nבאנטיגן', 'תאי B\nמהטחול', 'מיזוג עם\nתאי מיאלומה', 'מצע HAT:\nרק היברידומות', 'בידוד שבט\nיחיד'],
          w=1.55, gap=0.45, size=8, cols=[GOAL, GIVEN, PURP, KEY, AUX])


@fig('B12-08-e2')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.4))
    lab = ['תא B\nרגיל', 'מיאלומה', 'היברידומה']
    live = [0, 0, 1]
    ax.bar(lab, [1, 1, 1], color=[GR, GR, AUX], alpha=0.25)
    ax.bar(lab, live, color=[GR, GR, AUX], alpha=0.85)
    ax.set_yticks([]); ax.tick_params(labelsize=8)
    for i, s in enumerate(('מת תוך ימים\n(אינו בן-אלמוות)', 'מת ב-HAT\n(חסר האנזים)', 'חי: בן-אלמוות\n+ האנזים מתא B')):
        ax.text(i, 1.08, s, ha='center', fontsize=7)
    ax.set_ylim(0, 1.45)
    for s in ('top', 'right', 'left'):
        ax.spines[s].set_visible(False)


@fig('B12-08-y1')
def _():
    ax = canvas(5.6, 2.2); _lim(ax, -0.3, 9.4, -1.2, 1.4)
    for i, (t, c, frac) in enumerate((('עכברי\n(-omab)', GOAL, 1.0), ('כימרי\n(-ximab)', KEY, 0.33), ('מואנש\n(-zumab)', AUX, 0.08), ('אנושי\n(-umab)', GIVEN, 0.0))):
        x = 0.3 + i * 2.4
        _ab(ax, x + 0.5, -0.3, 1.05, GIVEN if frac == 0 else c)
        ax.text(x + 0.5, -0.95, t, ha='center', fontsize=8, color=c)
        ax.text(x + 0.5, 1.0, f'{int(frac * 100)}% עכבר', ha='center', fontsize=7, color=GR)
    ax.text(4.9, 1.35, 'ככל שפחות עכברי, כך פחות תגובה חיסונית נגד התרופה', ha='center', fontsize=8)


@fig('B12-08-y2')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.4))
    ax.bar(['רב-שבטיים', 'חד-שבטיים'], [1, 1], color=[GIVEN, GOAL], alpha=0.2)
    ax.set_yticks([]); ax.tick_params(labelsize=8)
    ax.text(0, 0.72, 'זול ומהיר\nקושר חזק (אתרים רבים)', ha='center', fontsize=7)
    ax.text(0, 0.3, 'שונה בין מנות\nפחות סגולי', ha='center', fontsize=7, color=GOAL)
    ax.text(1, 0.72, 'אחיד לנצח\nסגולי מאוד', ha='center', fontsize=7)
    ax.text(1, 0.3, 'יקר ואיטי לפיתוח', ha='center', fontsize=7, color=GOAL)
    for s in ('top', 'right', 'left'):
        ax.spines[s].set_visible(False)


@fig('B12-08-y3')
def _():
    ax = canvas(5.2, 2.2); _lim(ax, -0.3, 8.6, -1.2, 1.3)
    _ab(ax, 1.0, -0.3, 1.2, GIVEN)
    ax.text(1.0, -0.95, 'נוגדן שלם', ha='center', fontsize=8)
    ax.plot([2.2, 2.2], [-0.5, 0.9], color=GR, ls=':')
    ax.plot([2.8, 3.4], [0.4, 0.75], color=KEY, lw=2.2); ax.plot([3.4, 2.8], [0.75, 0.4], color=KEY, lw=2.2)
    ax.plot([2.8, 3.4], [0.4, 0.05], color=KEY, lw=2.2)
    ax.text(3.1, -0.95, 'Fab', ha='center', fontsize=8, color=KEY)
    ax.add_patch(_C12b((5.2, 0.4), 0.3, fc=PURP, alpha=0.35, ec=PURP))
    ax.text(5.2, -0.95, 'ננו-נוגדן', ha='center', fontsize=8, color=PURP)
    ax.text(7.2, 0.3, 'קטן יותר =\nחודר טוב יותר\nלרקמות', ha='center', va='center', fontsize=8, color=GR)


# ---------- B12-09 immunodiagnostics ----------
@fig('B12-09-a')
def _():
    ax = canvas(5.8, 2.6); _lim(ax, -0.6, 10.0, -1.6, 1.6)
    for i, (lab, c) in enumerate((('1. ציפוי\nבאנטיגן', GIVEN), ('2. דגימה:\nנוגדן נקשר', GOAL), ('3. נוגדן שני\n+ אנזים', PURP), ('4. מצע:\nצבע', KEY))):
        x = 0.4 + i * 2.4
        ax.add_patch(_R12b((x, -0.75), 1.6, 1.3, fc='#eef3f8', ec=GR))
        ax.add_patch(_R12b((x, -0.75), 1.6, 0.14, fc=GIVEN, alpha=0.8, ec='none'))
        if i >= 1:
            _ab(ax, x + 0.8, -0.45, 0.42, GOAL)
        if i >= 2:
            _ab(ax, x + 0.8, 0.12, 0.38, PURP)
        if i == 3:
            ax.add_patch(_R12b((x + 0.05, -0.7), 1.5, 1.2, fc=KEY, alpha=0.35, ec='none'))
        ax.text(x + 0.8, -1.25, lab, ha='center', fontsize=8, color=c)


@fig('B12-09-b')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.5))
    c = np.logspace(-1, 3, 200)
    ax.semilogx(c, 2.2 * c / (30 + c) + 0.03, color=PURP, lw=2)
    ax.axhline(0.15, color=GR, ls=':'); ax.text(0.12, 0.2, 'סף חיוביות', fontsize=8, color=GR)
    _axstyle(ax, 'ריכוז האנטיגן (יחידות שרירותיות)', 'בליעה')


@fig('B12-09-e1')
def _():
    ax = canvas(5.0, 2.6); _lim(ax, -0.4, 6.4, -1.0, 2.2)
    cols = [[KEY, KEY, GIVEN, '#f0f0f0'], [KEY, GIVEN, '#f0f0f0', '#f0f0f0'], [KEY, KEY, KEY, GIVEN]]
    rows = ['דגימה 1', 'דגימה 2', 'בקרה +']
    for r in range(3):
        for c_ in range(4):
            _well(ax, 1.4 + c_ * 1.1, 1.6 - r * 0.75, 0.3, cols[r][c_])
        ax.text(0.9, 1.6 - r * 0.75, rows[r], ha='right', va='center', fontsize=8)
    for c_, s in enumerate(('1:10', '1:100', '1:1000', '1:10⁴')):
        ax.text(1.4 + c_ * 1.1, 2.05, s, ha='center', fontsize=7)
    ax.text(3.2, -0.75, 'הטיטר = המיהול הגבוה ביותר שעדיין חיובי', ha='center', fontsize=8)


@fig('B12-09-e2')
def _():
    ax = canvas(5.4, 2.4); _lim(ax, -0.3, 9.0, -1.3, 1.3)
    data = [('חיובי אמיתי', 90, AUX), ('שלילי כוזב', 10, GOAL), ('חיובי כוזב', 45, GOAL), ('שלילי אמיתי', 855, AUX)]
    for i, (lab, n, c) in enumerate(data):
        x = 0.2 + (i % 2) * 4.5
        y = 0.25 - (i // 2) * 1.15
        _bx(ax, x, y, 4.0, 0.8, c, f'{lab}: {n}', size=9)
    ax.text(4.5, -1.15, 'רגישות = 90/100 = 90% · סגוליות = 855/900 = 95%', ha='center', fontsize=8, color=GOAL)


@fig('B12-09-y1')
def _():
    ax = canvas(5.6, 2.2); _lim(ax, -0.3, 9.6, -1.2, 1.3)
    ax.add_patch(_R12b((0.4, -0.3), 8.6, 0.9, fc='#f6f8fa', ec=GR))
    for x, lab, c in ((1.4, 'דגימה', GR), (4.6, 'T', GOAL), (6.6, 'C', AUX)):
        if lab != 'דגימה':
            ax.add_patch(_R12b((x, -0.25), 0.22, 0.8, fc=c, alpha=0.8, ec='none'))
        ax.text(x + 0.11 if lab != 'דגימה' else x, 0.75, lab, ha='center', fontsize=8, color=c)
    ax.annotate('', (8.6, 0.15), (2.2, 0.15), arrowprops=dict(arrowstyle='-|>', color=GR, lw=1))
    ax.text(5.4, -0.85, 'זרימה צדדית: הנוזל נע ימינה; פס C מוכיח שהבדיקה תקינה', ha='center', fontsize=8)


@fig('B12-09-y2')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.5))
    pr = np.logspace(-3, -0.3, 200)
    ppv = 0.9 * pr / (0.9 * pr + 0.05 * (1 - pr))
    ax.semilogx(100 * pr, 100 * ppv, color=GOAL, lw=2)
    ax.scatter([1], [100 * 0.9 * 0.01 / (0.9 * 0.01 + 0.05 * 0.99)], color=GIVEN, zorder=5)
    ax.text(1.1, 14, 'שכיחות 1%:\nערך ניבוי ≈ 15%', fontsize=8, color=GIVEN)
    _axstyle(ax, 'שכיחות המחלה באוכלוסייה (%)', 'ערך ניבוי חיובי (%)')


@fig('B12-09-y3')
def _():
    ax = canvas(5.6, 2.2); _lim(ax, -0.3, 9.4, -1.2, 1.3)
    for i, (t, s, c) in enumerate((('אגלוטינציה', 'גושים נראים לעין\nסיווג סוגי דם', GIVEN), ('ELISA', 'אנזים וצבע\nכמותי ורגיש', PURP), ('Western', 'אחרי הפרדה בג׳ל\nמאשר גודל החלבון', AUX))):
        _bx(ax, i * 3.15, 0, 2.85, 1.0, c, s, size=8)
        ax.text(i * 3.15 + 1.42, 1.15, t, ha='center', fontsize=9, color=c)


# ---------- B12-10 vaccines and immunotherapy ----------
@fig('B12-10-a')
def _():
    ax = canvas(5.6, 2.4); _lim(ax, -0.3, 9.4, -1.4, 1.5)
    _bx(ax, 0.1, 0.1, 4.2, 1.1, AUX, 'חיסון פעיל\nנותנים אנטיגן; הגוף מייצר\nנוגדנים וזיכרון. איטי, ארוך טווח', size=8)
    _bx(ax, 5.1, 0.1, 4.2, 1.1, GOAL, 'חיסון סביל\nנותנים נוגדנים מוכנים.\nמיידי, בלי זיכרון, קצר טווח', size=8)
    ax.text(4.7, -0.8, 'דוגמה לסביל: נוגדנים מהאם לעובר, או נסיוב נגד ארס נחש', ha='center', fontsize=8)


@fig('B12-10-b')
def _():
    ax = canvas(5.8, 2.2); _lim(ax, -0.3, 9.8, -1.2, 1.4)
    _flow(ax, ['רצף הגן\nשל החלבון', 'סינתזת\nmRNA', 'אריזה\nבננו-חלקיק שומני', 'התא מייצר\nאת החלבון', 'תגובה\nחיסונית'],
          w=1.55, gap=0.45, size=8, cols=[GIVEN, PURP, KEY, AUX, GOAL])


@fig('B12-10-e1')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.5))
    t = np.linspace(0, 100, 500)
    act = 3 * np.exp(-((t - 20) / 9) ** 2) + 60 * np.exp(-((t - 55) / 11) ** 2) + 0.5
    pas = 120 * np.exp(-t / 14) + 0.5
    ax.semilogy(t, act, color=AUX, lw=2, label='פעיל (שתי מנות)')
    ax.semilogy(t, pas, color=GOAL, lw=2, label='סביל')
    ax.legend(fontsize=8, frameon=False); _axstyle(ax, 'ימים', 'נוגדנים (לוגריתמי)')
    ax.set_ylim(0.4, 400)


@fig('B12-10-e2')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.5))
    v = np.linspace(0, 100, 200)
    R0 = 12
    ax.plot(v, np.clip(R0 * (1 - v / 100), 0, None), color=GOAL, lw=2)
    ax.axhline(1, color=GR, ls='--')
    thr = 100 * (1 - 1 / R0)
    ax.axvline(thr, color=AUX, ls=':')
    ax.text(thr + 2, 7, f'סף ≈ {thr:.0f}%', fontsize=9, color=AUX)
    ax.text(5, 1.4, 'R = 1', fontsize=8, color=GR)
    _axstyle(ax, 'אחוז מחוסנים', 'R (מספר הנדבקים מכל חולה)')


@fig('B12-10-y1')
def _():
    ax = canvas(5.6, 2.3); _lim(ax, -0.3, 9.4, -1.3, 1.3)
    for i, (t, s, c) in enumerate((('מוחלש', 'נגיף חי מוחלש\nחזק וארוך; לא\nלמדוכאי חיסון', GIVEN), ('מומת / תת-יחידה', 'נגיף מומת או\nחלבון בודד; בטוח,\nלרוב דרוש דחף', AUX), ('mRNA / נשא', 'הוראות לייצור\nהחלבון בתא;\nפיתוח מהיר', PURP))):
        _bx(ax, i * 3.15, 0, 2.85, 1.05, c, s, size=8)
        ax.text(i * 3.15 + 1.42, 1.2, t, ha='center', fontsize=9, color=c)


@fig('B12-10-y2')
def _():
    ax = canvas(5.8, 2.0); _lim(ax, -0.3, 9.8, -1.0, 1.3)
    _flow(ax, ['איסוף תאי T\nמהחולה', 'הכנסת גן\nלקולטן CAR', 'ריבוי\nבתרבית', 'החזרה\nלחולה', 'התאים תוקפים\nאת הגידול'],
          w=1.55, gap=0.45, size=8, cols=[GIVEN, PURP, AUX, KEY, GOAL])


@fig('B12-10-y3')
def _():
    ax = canvas(5.2, 2.6); _lim(ax, -0.4, 6.6, -1.3, 1.6)
    _ab(ax, 1.2, -0.2, 1.3, GIVEN)
    for dx in (-0.52, 0.52):
        ax.add_patch(_C12b((1.2 + dx, 0.52), 0.14, fc=GOAL, alpha=0.6, ec='none'))
    ax.plot([1.2, 1.2], [-0.95, -0.75], color=PURP, lw=2)
    ax.add_patch(_C12b((1.2, -1.08), 0.15, fc=PURP, alpha=0.8, ec='none'))
    ax.text(2.3, -1.08, 'תרופה רעילה', fontsize=8, color=PURP, va='center')
    ax.text(1.2, 1.25, 'נוגדן מכוון לסמן הגידול', ha='center', fontsize=8, color=GOAL)
    ax.text(4.9, 0.1, 'ADC: הנוגדן\nמביא את הרעל\nרק לתא הגידול', ha='center', va='center', fontsize=8, color=GR)
