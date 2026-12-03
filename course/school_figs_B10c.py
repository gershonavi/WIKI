# Biotechnology grade 10, lessons 9-12. Uses helpers from earlier biotech figure files
from matplotlib.patches import Circle as _C10c, Rectangle as _R10c, Ellipse as _E10c, FancyBboxPatch as _F10c


# ---------- B10-09 genome ----------
@fig('B10-09-a')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(5.8, 2.4), gridspec_kw={'width_ratios': [1, 1.4]})
    for a in (a1, a2):
        a.set_aspect('equal'); a.axis('off')
    a1.set_xlim(-1.6, 1.6); a1.set_ylim(-1.5, 1.4); a1.set_title('פרוקריוט', fontsize=9)
    a1.add_patch(_C10c((0, 0), 1.0, fill=False, ec=GOAL, lw=2.5)); a1.add_patch(_C10c((0.95, 0.85), 0.22, fill=False, ec=PURP, lw=1.6))
    a1.text(0, 0, 'כרומוזום\nטבעתי', ha='center', va='center', fontsize=8); a1.text(1.2, 1.15, 'פלסמיד', fontsize=7, color=PURP)
    a1.text(0, -1.35, 'מעט DNA לא מקודד, אין אינטרונים', ha='center', fontsize=7)
    a2.set_xlim(-2.2, 2.2); a2.set_ylim(-1.5, 1.4); a2.set_title('אאוקריוט', fontsize=9)
    a2.add_patch(_C10c((0, 0), 1.25, fc=GOAL, alpha=0.07, ec=GOAL)); a2.text(0, 1.05, 'גרעין', ha='center', fontsize=7, color=GOAL)
    for k, x in enumerate((-0.6, -0.2, 0.2, 0.6)):
        a2.plot([x, x + 0.1], [-0.6, 0.6], color=GIVEN, lw=3); a2.plot([x + 0.08, x - 0.02], [-0.6, 0.6], color=GIVEN, lw=3, alpha=0.5)
    a2.text(0, -1.35, 'כרומוזומים ליניאריים על היסטונים; אינטרונים; הרבה DNA לא מקודד', ha='center', fontsize=7)


@fig('B10-09-b')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.2))
    names = ['אדם', 'שמר', 'E. coli']; sz = [3100, 12, 4.6]; genes = [20000, 6000, 4300]
    y = np.arange(3)
    ax.barh(y, sz, color=[GIVEN, AUX, KEY], alpha=0.75); ax.set_xscale('log'); ax.set_yticks(y); ax.set_yticklabels(names, fontsize=9)
    for yi, s, g in zip(y, sz, genes):
        ax.text(s * 1.15, yi, f'{s:g} Mbp · ~{g:,} גנים', va='center', fontsize=8)
    ax.set_xlim(1, 1e5); ax.set_xlabel('גודל הגנום (Mbp, ציר לוגריתמי)', fontsize=8); ax.tick_params(labelsize=7)


@fig('B10-09-e1')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(5.4, 2.4))
    for a, frac, t in ((a1, 0.9, 'E. coli: ~90% מקודד'), (a2, 0.01, 'אדם: ~1% מקודד לחלבון')):
        a.pie([frac, 1 - frac], colors=[GOAL, '#d0d7de'], startangle=90, wedgeprops=dict(ec='white')); a.set_title(t, fontsize=9)


@fig('B10-09-e2')
def _():
    ax = canvas(5.6, 2.0); _lim(ax, -0.3, 9.4, -1.1, 1.3)
    xs = [(0, 1.4, 'E'), (1.4, 1.2, 'I'), (2.6, 1.0, 'E'), (3.6, 1.6, 'I'), (5.2, 1.2, 'E')]
    for x, w, k in xs:
        ax.add_patch(_R10c((x, 0.5), w, 0.4, fc=GIVEN if k == 'E' else '#d0d7de', alpha=0.7, ec='white'))
    ax.text(-0.25, 0.7, 'גן', fontsize=8, ha='right'); ax.text(3.2, 1.05, 'אקסונים (כחול) ואינטרונים (אפור)', ha='center', fontsize=8)
    x = 0
    for w in (1.4, 1.0, 1.2):
        ax.add_patch(_R10c((x + 1.5, -0.6), w, 0.4, fc=GIVEN, alpha=0.7, ec='white')); x += w
    ax.text(1.25, -0.4, 'cDNA', fontsize=8, ha='right', color=AUX); ax.text(6.7, -0.4, 'בלי אינטרונים: מתאים לחיידק', fontsize=8, color=AUX)


@fig('B10-09-y1')
def _():
    f, ax = plt.subplots(figsize=(4.4, 1.9))
    _hbars(ax, ['אדם', 'שמר', 'E. coli'], [155, 2, 1.07], [GIVEN, AUX, KEY], unit=' kb לגן', fmt='{:g}')
    ax.set_xscale('log'); ax.set_xlim(0.5, 2000); ax.set_title('גודל הגנום ÷ מספר הגנים', fontsize=9)


@fig('B10-09-y2')
def _():
    f, ax = plt.subplots(figsize=(4.6, 1.8))
    ax.set_xscale('log')
    ax.scatter([1e-5, 2], [0, 0], s=[60, 60], color=[GOAL, GIVEN]); ax.text(1e-5, 0.25, 'גרעין ≈ 10 µm', ha='center', fontsize=8); ax.text(2, 0.25, 'DNA ≈ 2 m', ha='center', fontsize=8)
    ax.annotate('', (1.2, 0.1), (2e-5, 0.1), arrowprops=dict(arrowstyle='<->', color=GR)); ax.text(5e-3, -0.35, 'פי 200,000', ha='center', fontsize=9, color=GOAL)
    ax.set_ylim(-0.6, 0.6); ax.set_yticks([]); ax.set_xlim(1e-6, 20); ax.tick_params(labelsize=7); ax.set_xlabel('מטרים', fontsize=8)
    for s in ('top', 'left', 'right'):
        ax.spines[s].set_visible(False)


@fig('B10-09-y3')
def _():
    ax = canvas(4.6, 2.4); _lim(ax, -2.6, 2.6, -1.5, 1.5)
    ax.add_patch(_E10c((-0.85, 0), 2.8, 2.5, fc=KEY, alpha=0.12, ec=KEY)); ax.add_patch(_E10c((0.85, 0), 2.8, 2.5, fc=GIVEN, alpha=0.12, ec=GIVEN))
    ax.text(-1.6, 1.0, 'פרוקריוט', ha='center', color=KEY, fontsize=9); ax.text(1.6, 1.0, 'אאוקריוט', ha='center', color=GIVEN, fontsize=9)
    ax.text(-1.5, 0.2, 'אופרונים', ha='center', fontsize=8); ax.text(-1.5, -0.3, 'כרומוזום טבעתי', ha='center', fontsize=8)
    ax.text(0, 0.2, 'פלסמידים*', ha='center', fontsize=8, color=AUX); ax.text(0, -0.3, 'DNA', ha='center', fontsize=8, color=AUX)
    ax.text(1.5, 0.2, 'אינטרונים', ha='center', fontsize=8); ax.text(1.5, -0.3, 'היסטונים', ha='center', fontsize=8)


# ---------- B10-10 enzymes in industry ----------
@fig('B10-10-a')
def _():
    f, axs = plt.subplots(1, 4, figsize=(6.0, 1.9))
    for a, t in zip(axs, ('ספיחה', 'קשר קוולנטי', 'לכידה בג׳ל', 'קישור צולב')):
        a.set_aspect('equal'); a.axis('off'); a.set_xlim(-1.1, 1.1); a.set_ylim(-1.1, 1.0); a.set_title(t, fontsize=8)
    axs[0].add_patch(_R10c((-1, -0.9), 2, 0.4, fc=GR, alpha=0.4))
    for x in (-0.6, 0, 0.6):
        axs[0].add_patch(_C10c((x, -0.3), 0.18, fc=AUX, alpha=0.7))
    axs[1].add_patch(_R10c((-1, -0.9), 2, 0.4, fc=GR, alpha=0.4))
    for x in (-0.6, 0, 0.6):
        axs[1].plot([x, x], [-0.5, -0.2], color=INK, lw=1.5); axs[1].add_patch(_C10c((x, 0.0), 0.18, fc=AUX, alpha=0.7))
    axs[2].add_patch(_C10c((0, -0.1), 0.85, fc='#fff3b0', ec=KEY))
    for (x, y) in ((-0.3, 0.2), (0.3, 0.1), (0, -0.4), (-0.35, -0.45), (0.4, -0.4)):
        axs[2].add_patch(_C10c((x, y), 0.12, fc=AUX, alpha=0.8))
    for (x, y) in ((-0.5, 0.2), (0, 0.3), (0.5, 0.15), (-0.3, -0.35), (0.3, -0.4)):
        axs[3].add_patch(_C10c((x, y), 0.15, fc=AUX, alpha=0.7))
    for (a_, b_) in (((-0.5, 0.2), (0, 0.3)), ((0, 0.3), (0.5, 0.15)), ((-0.5, 0.2), (-0.3, -0.35)), ((-0.3, -0.35), (0.3, -0.4)), ((0.5, 0.15), (0.3, -0.4))):
        axs[3].plot([a_[0], b_[0]], [a_[1], b_[1]], color=INK, lw=1)


@fig('B10-10-b')
def _():
    ax = canvas(5.6, 2.0); _lim(ax, -0.3, 9.4, -0.8, 1.6)
    ax.add_patch(_R10c((3.4, -0.3), 1.6, 1.6, fc='#f6f8fa', ec=INK))
    rng = np.random.default_rng(2)
    for _ in range(40):
        ax.add_patch(_C10c((3.5 + rng.random() * 1.4, -0.2 + rng.random() * 1.4), 0.07, fc=AUX, alpha=0.7))
    _bx(ax, 0, 0.2, 2.4, 0.6, GIVEN, 'מצע נכנס', size=8); _bx(ax, 6.0, 0.2, 2.6, 0.6, GOAL, 'תוצר יוצא (בלי אנזים)', size=8)
    ax.annotate('', (3.35, 0.5), (2.45, 0.5), arrowprops=dict(arrowstyle='-|>', color=GR)); ax.annotate('', (5.95, 0.5), (5.05, 0.5), arrowprops=dict(arrowstyle='-|>', color=GR))
    ax.text(4.2, -0.65, 'עמודה עם אנזים מקובע', ha='center', fontsize=8)


@fig('B10-10-e1')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.3))
    v = [0.9 ** k for k in range(5)]
    ax.bar(range(1, 6), v, color=AUX, alpha=0.75); ax.bar([0], [1], color=GR, alpha=0.6)
    ax.set_xticks(range(6)); ax.set_xticklabels(['חופשי', '1', '2', '3', '4', '5']); ax.set_ylabel('תוצר במחזור (יחסי)', fontsize=8)
    ax.set_title('5 מחזורים עם אנזים מקובע: 4.1 "מנות" של תוצר', fontsize=9, color=GOAL); ax.tick_params(labelsize=8)


@fig('B10-10-e2')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(5.6, 2.2))
    T = np.linspace(10, 80, 200); a1.plot(T, np.exp(-((T - 37) / 9) ** 2), color=GR, lw=2, label="א'"); a1.plot(T, np.exp(-((T - 60) / 11) ** 2), color=AUX, lw=2, label="ב'")
    a1.axvspan(40, 60, color=KEY, alpha=0.1); _axstyle(a1, '°C', 'פעילות'); a1.legend(fontsize=8, frameon=False)
    p = np.linspace(4, 12, 200); a2.plot(p, np.exp(-((p - 7) / 1.2) ** 2), color=GR, lw=2); a2.plot(p, np.exp(-((p - 10) / 1.3) ** 2), color=AUX, lw=2)
    a2.axvspan(9, 11, color=KEY, alpha=0.1); _axstyle(a2, 'pH', ''); a1.set_title('תנאי הכביסה (כתום)', fontsize=8)


@fig('B10-10-y1')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.3))
    k = np.arange(1, 21); v = 0.95 ** (k - 1)
    ax.bar(k, v, color=AUX, alpha=0.75); ax.set_xlabel('מחזור', fontsize=8); ax.set_ylabel('פעילות שנותרה', fontsize=8)
    ax.set_title('סכום 20 המחזורים ≈ 12.8 מנות', fontsize=9, color=GOAL); ax.tick_params(labelsize=7)


@fig('B10-10-y2')
def _():
    ax = canvas(5.0, 2.0); _lim(ax, -0.3, 8.2, -0.8, 1.6)
    ax.add_patch(_R10c((0, 0), 1.6, 1.2, fc=KEY, alpha=0.15, ec=INK)); ax.text(0.8, -0.35, 'אלגינט + שמרים', ha='center', fontsize=8)
    ax.annotate('', (3.0, 0.6), (1.7, 0.6), arrowprops=dict(arrowstyle='-|>', color=GR)); ax.text(2.35, 0.8, 'טפטוף', ha='center', fontsize=8)
    ax.add_patch(_R10c((3.2, 0), 2.0, 1.2, fc=GIVEN, alpha=0.12, ec=INK)); ax.text(4.2, -0.35, 'CaCl₂', ha='center', fontsize=8)
    for (x, y) in ((3.6, 0.3), (4.2, 0.5), (4.8, 0.3), (3.9, 0.85), (4.5, 0.85)):
        ax.add_patch(_C10c((x, y), 0.18, fc='#fff3b0', ec=KEY))
    ax.text(5.6, 0.6, 'חרוזים: התאים\nכלואים ונשאבים\nבקלות מהתמיסה', fontsize=8, va='center', color=AUX)


@fig('B10-10-y3')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.3))
    t = np.linspace(0, 6, 200); fr = 0.42 * (1 - np.exp(-t / 1.2))
    ax.plot(t, 100 * fr, color=GOAL, lw=2, label='פרוקטוז'); ax.plot(t, 100 * (1 - fr), color=GIVEN, lw=2, label='גלוקוז')
    ax.axhline(42, color=GR, ls=':', lw=1); ax.text(4.0, 44, 'שיווי משקל ≈ 42%', fontsize=8, color=GR)
    _axstyle(ax, 'זמן', '% מהסוכר'); ax.legend(fontsize=8, frameon=False, loc='upper right')


# ---------- B10-11 ethics ----------
@fig('B10-11-a')
def _():
    ax = canvas(5.8, 1.6); _lim(ax, -0.2, 9.8, -0.6, 1.1)
    _flow(ax, ['העובדות', 'בעלי העניין', 'ערכים\nמתנגשים', 'אפשרויות\nפעולה', 'החלטה\nונימוק'], w=1.55, gap=0.45, size=8)


@fig('B10-11-b')
def _():
    ax = canvas(5.4, 2.8); _lim(ax, -3.1, 3.1, -1.6, 1.6)
    _bx(ax, -0.7, -0.25, 1.4, 0.5, GOAL, 'הנבדקת', size=9)
    for (x, y), s, c in (((-2.0, 1.0), 'משפחה', GIVEN), ((0, 1.25), 'רופא ויועץ גנטי', AUX), ((2.0, 1.0), 'חברת ביטוח', KEY), ((-2.0, -1.1), 'מעסיק', GR), ((2.0, -1.1), 'מחקר ומאגר מידע', PURP)):
        _bx(ax, x - 0.75, y - 0.22, 1.5, 0.44, c, s, size=8)
        ax.plot([0, x * 0.75], [0, y * 0.75], color='#d0d7de', lw=1, zorder=0)


@fig('B10-11-e1')
def _():
    ax = canvas(5.6, 2.6); _lim(ax, -3.1, 3.1, -1.5, 1.5)
    _bx(ax, -0.8, -0.25, 1.6, 0.5, GOAL, 'בדיקת BRCA', size=9)
    for (x, y), s, c in (((-1.9, 0.95), 'האישה: ידיעה\nומניעה', GIVEN), ((1.9, 0.95), 'בני משפחה:\nסיכון משותף', AUX), ((-1.9, -1.0), 'פרטיות\n(חוק המידע הגנטי)', KEY), ((1.9, -1.0), 'משאבים\nומימון הבדיקה', GR)):
        _bx(ax, x - 0.8, y - 0.3, 1.6, 0.6, c, s, size=7)
        ax.plot([0, x * 0.7], [0, y * 0.7], color='#d0d7de', lw=1, zorder=0)


@fig('B10-11-e2')
def _():
    ax = canvas(5.6, 1.8); _lim(ax, -0.2, 9.6, -0.8, 1.2)
    for i, (t, s, c) in enumerate((('Replace', 'החלפה:\nתרביות, מודלים', GIVEN), ('Reduce', 'צמצום:\nפחות בעלי חיים', AUX), ('Refine', 'עידון:\nפחות סבל', KEY))):
        _bx(ax, i * 3.2, 0, 2.8, 0.9, c, s, size=8); ax.text(i * 3.2 + 1.4, 1.05, t, ha='center', fontsize=9, color=c)


@fig('B10-11-y1')
def _():
    ax = canvas(5.4, 2.4); _lim(ax, -0.2, 8.4, -0.4, 2.8)
    _bx(ax, 0, 0, 4.0, 2.5, AUX, '', a=0.08); _bx(ax, 4.2, 0, 4.0, 2.5, GOAL, '', a=0.08)
    ax.text(2.0, 2.2, 'בעד', ha='center', fontsize=9, color=AUX); ax.text(6.2, 2.2, 'נגד / חששות', ha='center', fontsize=9, color=GOAL)
    for i, s in enumerate(('יבול גבוה, פחות ריסוס', 'עמידות ליובש', 'ערך תזונתי (אורז זהוב)')):
        ax.text(2.0, 1.6 - i * 0.5, s, ha='center', fontsize=8)
    for i, s in enumerate(('מעבר גנים לצמחי בר', 'תלות בחברות זרעים', 'עמידות מזיקים')):
        ax.text(6.2, 1.6 - i * 0.5, s, ha='center', fontsize=8)


@fig('B10-11-y2')
def _():
    ax = canvas(5.4, 2.2); _lim(ax, -0.2, 8.4, -0.6, 2.2)
    _bx(ax, 0, 0.3, 3.8, 1.5, AUX, '', a=0.1); _bx(ax, 4.4, 0.3, 3.8, 1.5, GOAL, '', a=0.1)
    ax.text(1.9, 1.5, 'סומטית', ha='center', fontsize=9, color=AUX); ax.text(1.9, 0.9, 'תאי גוף של חולה אחד', ha='center', fontsize=8); ax.text(1.9, 0.5, 'לא עוברת לצאצאים', ha='center', fontsize=8)
    ax.text(6.3, 1.5, 'בתאי מין / עובר', ha='center', fontsize=9, color=GOAL); ax.text(6.3, 0.9, 'כל תאי האדם', ha='center', fontsize=8); ax.text(6.3, 0.5, 'עוברת לדורות הבאים', ha='center', fontsize=8)


@fig('B10-11-y3')
def _():
    ax = canvas(5.6, 1.7); _lim(ax, -0.2, 9.8, -0.6, 1.1)
    _flow(ax, ['מידע מלא\nומובן', 'סיכונים\nותועלות', 'חלופות', 'רצון חופשי', 'זכות לפרוש'], w=1.55, gap=0.45, size=8, cols=[GIVEN, KEY, AUX, PURP, GOAL])


# ---------- B10-12 experimental design ----------
@fig('B10-12-a')
def _():
    ax = canvas(5.8, 2.2); _lim(ax, -0.4, 10.0, -1.3, 1.5)
    for i, (T, c) in enumerate(((10, GIVEN), (25, AUX), (37, KEY), (50, GOAL), (70, PURP))):
        x = i * 1.25
        for r in range(3):
            ax.add_patch(_R10c((x + r * 0.32, 0), 0.25, 0.9, fc=c, alpha=0.3, ec=INK, lw=0.7))
        ax.text(x + 0.45, -0.3, f'{T}°C', ha='center', fontsize=8)
    ax.text(3.0, 1.15, 'משתנה בלתי תלוי: טמפרטורה · 3 חזרות בכל טמפרטורה', ha='center', fontsize=8)
    x = 6.8
    ax.add_patch(_R10c((x, 0), 0.3, 0.9, fc=GR, alpha=0.3, ec=INK, lw=0.7)); ax.text(x + 0.15, -0.3, 'בקרה −', ha='center', fontsize=7)
    ax.add_patch(_R10c((x + 1.0, 0), 0.3, 0.9, fc=AUX, alpha=0.5, ec=INK, lw=0.7)); ax.text(x + 1.15, -0.3, 'בקרה +', ha='center', fontsize=7)
    ax.text(7.6, -0.85, 'אנזים מורתח / אנזים בתנאים ידועים', ha='center', fontsize=7, color=GR)


@fig('B10-12-b')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(5.8, 2.2))
    x = [10, 25, 37, 50, 70]; y = [0.12, 0.35, 0.61, 0.48, 0.05]
    a1.plot(x, y, color=GR); a1.set_title('חסר: כותרות, יחידות, נקודות', fontsize=8, color=GOAL); a1.tick_params(labelsize=7)
    a2.plot(x, y, 'o-', color=GIVEN); a2.set_title('השפעת הטמפרטורה על פעילות האנזים', fontsize=8, color=AUX)
    _axstyle(a2, 'טמפרטורה (°C)', 'בליעה ב-540 nm')


@fig('B10-12-e1')
def _():
    ax = canvas(5.6, 1.8); _lim(ax, -0.2, 9.6, -0.6, 1.2)
    for i, (t, s, c) in enumerate((('בלתי תלוי', 'טמפרטורה', GIVEN), ('תלוי', 'כמות תוצר / בליעה', GOAL), ('קבועים', 'ריכוז אנזים ומצע,\npH, זמן, נפח', AUX))):
        _bx(ax, i * 3.2, 0, 2.8, 0.85, c, s, size=8); ax.text(i * 3.2 + 1.4, 1.0, t, ha='center', fontsize=9, color=c)


@fig('B10-12-e2')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.6))
    x = np.array([0, 2, 4, 6, 8]); y = np.array([0, 0.21, 0.39, 0.62, 0.80])
    ax.plot(x, y, 'o', color=GIVEN); xx = np.linspace(0, 8.5, 10); ax.plot(xx, 0.1005 * xx + 0.002, color=GIVEN, lw=1.2)
    ax.text(0.3, 0.75, 'y = 0.1005x + 0.002\nR² = 0.999', fontsize=8)
    ax.plot([0, 4.95, 4.95], [0.5, 0.5, 0], color=GOAL, ls='--', lw=1.2); ax.scatter([4.95], [0.5], color=GOAL, zorder=5); ax.text(5.1, 0.04, '≈ 4.95', fontsize=9, color=GOAL)
    _axstyle(ax, 'ריכוז (mg/mL)', 'A')


@fig('B10-12-y1')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(5.6, 2.1))
    a1.plot([0, 10, 20, 30, 40], [0.05, 0.11, 0.22, 0.41, 0.75], 'o-', color=GIVEN); _axstyle(a1, 'זמן (דקות)', 'OD'); a1.set_title('נתון רציף: גרף קו', fontsize=8)
    a2.bar(['גלוקוז', 'סוכרוז', 'לקטוז'], [42, 38, 2], color=[GIVEN, AUX, GR], alpha=0.8); _axstyle(a2, '', 'CO₂ (mL)'); a2.set_title('קטגוריות: גרף עמודות', fontsize=8)


@fig('B10-12-y2')
def _():
    f, ax = plt.subplots(figsize=(3.6, 2.4))
    r = [0.42, 0.45, 0.39]
    ax.scatter([0, 0, 0], r, color=GR, zorder=3); ax.bar([0], [0.42], width=0.5, color=GIVEN, alpha=0.4, yerr=[0.03], capsize=8)
    ax.text(0.3, 0.42, 'ממוצע 0.42\nסטיית תקן 0.03', fontsize=8, va='center'); ax.set_xlim(-0.6, 1.2); ax.set_xticks([]); _axstyle(ax, '', 'A')


@fig('B10-12-y3')
def _():
    ax = canvas(5.4, 1.8); _lim(ax, -0.2, 9.0, -0.8, 1.3)
    for i, (t, s, c) in enumerate((('ניסוי', 'אנזים + מצע', GIVEN), ('בקרה שלילית', 'אנזים מורתח + מצע\n(או בלי אנזים)', GR), ('בקרה חיובית', 'אנזים פעיל ידוע\nבתנאים אופטימליים', AUX))):
        _bx(ax, i * 3.0, 0, 2.7, 0.9, c, s, size=8); ax.text(i * 3.0 + 1.35, 1.05, t, ha='center', fontsize=9, color=c)
