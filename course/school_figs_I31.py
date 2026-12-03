# Bioinformatics degree, unit 31: comparative genomics


@fig('I31-a')
def _():
    ax = canvas(6.6, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    # species tree (left)
    note_av(ax, 2.2, 3.7, 'עץ המינים', AUX, 9)
    seg(ax, P(1.0, 1.0), P(1.0, 2.6), GR, 1.4)
    seg(ax, P(1.0, 2.6), P(3.4, 2.6), GR, 1.4)
    seg(ax, P(3.4, 2.6), P(3.4, 1.0), GR, 1.4)
    seg(ax, P(2.2, 2.6), P(2.2, 3.3), GR, 1.4)
    note_av(ax, 1.0, 0.7, 'A', INK, 9); note_av(ax, 3.4, 0.7, 'B', INK, 9)
    ax.add_patch(_Ci_av((2.2, 2.6), 0.11, fc=KEY, ec=KEY))
    note_av(ax, 2.2, 2.25, 'התפצלות', KEY, 8)
    # gene tree (right)
    note_av(ax, 7.8, 3.7, 'עץ הגנים', AUX, 9)
    xs = [5.4, 6.6, 8.6, 9.8]
    for x in xs:
        seg(ax, P(x, 1.0), P(x, 1.9), GR, 1.3)
    seg(ax, P(5.4, 1.9), P(6.6, 1.9), GR, 1.3); seg(ax, P(6.0, 1.9), P(6.0, 2.6), GR, 1.3)
    seg(ax, P(8.6, 1.9), P(9.8, 1.9), GR, 1.3); seg(ax, P(9.2, 1.9), P(9.2, 2.6), GR, 1.3)
    seg(ax, P(6.0, 2.6), P(9.2, 2.6), GR, 1.3); seg(ax, P(7.6, 2.6), P(7.6, 3.3), GR, 1.3)
    for x, lab, c in [(5.4, 'A1', GIVEN), (6.6, 'A2', GIVEN), (8.6, 'B1', GOAL), (9.8, 'B2', GOAL)]:
        ax.add_patch(_Ci_av((x, 1.0), 0.2, fc=c, alpha=0.4, ec=c, lw=1.2))
        note_av(ax, x, 1.0, lab, INK, 7.5)
    for x in (6.0, 9.2):
        ax.add_patch(_Ci_av((x, 1.9), 0.11, fc=GOAL, ec=GOAL))
    note_av(ax, 7.6, 2.95, 'התפצלות', KEY, 8)
    ax.add_patch(_Ci_av((7.6, 2.6), 0.11, fc=KEY, ec=KEY))
    note_av(ax, 6.0, 1.58, 'הכפלה', GOAL, 8); note_av(ax, 9.2, 1.58, 'הכפלה', GOAL, 8)
    note_av(ax, 5.5, 0.45, 'A1–B1 אורתולוגים · A1–A2 פרלוגים', GIVEN, 8.6, 'left')
    note_av(ax, 5.5, 0.1, 'צומת ההתפצלות קובע, לא הדמיון', GOAL, 8.4, 'left')


@fig('I31-b')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 2.9))
    rng = np.random.default_rng(3)
    # collinear + inversion + translocation
    blocks = [((0, 20), (0, 20), GIVEN), ((22, 45), (22, 45), GIVEN),
              ((48, 62), (62, 48), GOAL), ((65, 80), (88, 103), KEY)]
    for (x0, x1), (y0, y1), c in blocks:
        a1.plot([x0, x1], [y0, y1], color=c, lw=2.6, solid_capstyle='round')
    a1.scatter(rng.uniform(0, 105, 160), rng.uniform(0, 105, 160), s=2, color=GR, alpha=0.4)
    a1.set_xlim(0, 105); a1.set_ylim(0, 105)
    a1.set_xlabel('מין א‏', fontsize=8.5); a1.set_ylabel('מין ב‏', fontsize=8.5)
    a1.set_title('תרשים נקודות', fontsize=9)
    a1.tick_params(labelsize=7.5)
    a2.axis('off'); a2.set_xlim(0, 10); a2.set_ylim(0, 6)
    rows = [('אלכסון רצוף', 'בלוק סינטני', GIVEN), ('אלכסון יורד', 'היפוך', GOAL),
            ('אלכסון מוזז', 'העברה', KEY), ('נקודות מפוזרות', 'חזרות ורעש', GR)]
    for i, (a, b, c) in enumerate(rows):
        yy = 5.1 - i * 1.15
        a2.plot([0.4, 1.5], [yy, yy], color=c, lw=2.6)
        a2.text(1.9, yy, a + '  →  ' + b, fontsize=8.6, va='center', color=INK)
    a2.set_title('איך קוראים את התרשים', fontsize=9)
    plt.tight_layout()


@fig('I31-c')
def _():
    ax = canvas(6.4, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.4); ax.set_aspect('auto')
    cols = [('ברירה מנקה', GIVEN, 1.9, 'שימור תפקיד'),
            ('ניטרלי', GR, 5.5, 'ללא לחץ'),
            ('ברירה חיובית', GOAL, 9.1, 'שינוי מועדף')]
    for lab, c, x, sub in cols:
        bx_av(ax, x, 2.3, 3.0, 1.0, lab + '\n' + sub, c, 8.4)
    ax.annotate('', xy=(10.6, 1.2), xytext=(0.5, 1.2),
                arrowprops=dict(arrowstyle='-|>', color=INK, lw=1.2))
    for x, t in [(1.9, '< 1'), (5.5, '= 1'), (9.1, '> 1')]:
        ax.plot([x, x], [1.1, 1.3], color=INK, lw=1.2)
        ax.text(x, 0.82, t, ha='center', fontsize=9, color=INK)
    note_av(ax, 5.5, 0.35, 'היחס בין החלפות משנות חומצת אמינו לשקטות', INK, 8.6)


@fig('I31-e1')
def _():
    ax = canvas(6.6, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    note_av(ax, 2.6, 3.7, 'המקרה הפשוט', GIVEN, 9)
    bx_av(ax, 1.2, 2.7, 1.5, 0.8, 'גן a‏', GIVEN, 8.5)
    bx_av(ax, 4.0, 2.7, 1.5, 0.8, 'גן b‏', GIVEN, 8.5)
    ar_av(ax, 1.95, 2.85, 3.25, 2.85, GIVEN, 1.3)
    ar_av(ax, 3.25, 2.55, 1.95, 2.55, GIVEN, 1.3)
    note_av(ax, 2.6, 2.05, 'כל אחד ההתאמה הטובה של השני', GIVEN, 8)
    note_av(ax, 2.6, 1.7, 'מסקנה: אורתולוגים', INK, 8.2)
    seg(ax, P(5.6, 0.4), P(5.6, 3.6), GR, 1.0, ':')
    note_av(ax, 8.4, 3.7, 'מקרה הכישלון', GOAL, 9)
    bx_av(ax, 7.0, 2.9, 1.4, 0.7, 'גן a‏', GIVEN, 8.5)
    bx_av(ax, 9.8, 3.2, 1.4, 0.6, 'פרלוג', GOAL, 8.2)
    bx_av(ax, 9.8, 2.4, 1.4, 0.6, 'אורתולוג', AUX, 8.2)
    ar_av(ax, 7.7, 2.95, 9.1, 3.2, GOAL, 1.5)
    ar_av(ax, 7.7, 2.8, 9.1, 2.45, GR, 1.0, ':')
    note_av(ax, 8.4, 1.75, 'האורתולוג התפצל מהר ולכן דומה פחות', GOAL, 8)
    note_av(ax, 8.4, 1.4, 'מסקנה שגויה — נדרשת סינטניה או עץ', INK, 8.2)
    note_av(ax, 5.5, 0.55, 'דמיון גבוה אינו ראיה מכרעת לאורתולוגיה', GOAL, 8.8)


@fig('I31-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    x = np.linspace(0, 2.2, 500)
    bg = 0.9 * np.exp(-x / 0.25)
    pk = 0.55 * np.exp(-((x - 0.85) ** 2) / (2 * 0.11 ** 2))
    ax.fill_between(x, 0, bg, color=GR, alpha=0.3, label='הכפלות גן בודדות')
    ax.fill_between(x, 0, pk, color=GOAL, alpha=0.35, label='הכפלת גנום')
    ax.plot(x, bg + pk, color=GIVEN, lw=1.8)
    ax.annotate('פסגה: כל הזוגות נוצרו באותו רגע', xy=(0.85, 0.62), xytext=(1.25, 0.85),
                fontsize=8.4, color=GOAL,
                arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=1.1))
    ax.set_xlabel('מספר החלפות שקטות בין פרלוגים', fontsize=8.6)
    ax.set_ylabel('צפיפות זוגות', fontsize=8.6)
    ax.legend(fontsize=8, frameon=False)
    ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('I31-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    n = np.arange(1, 61)
    core = 1800 + 1400 * np.exp(-n / 6)
    pan = 2600 + 520 * np.log(n) + 16 * n
    ax.plot(n, pan, color=GOAL, lw=2.0, label='פאן-גנום')
    ax.plot(n, core, color=GIVEN, lw=2.0, label='גנום ליבה')
    ax.fill_between(n, core, pan, color=KEY, alpha=0.12)
    ax.text(32, 3400, 'גנום נלווה', fontsize=8.6, color=KEY)
    ax.set_xlabel('מספר הגנומים שנותחו', fontsize=8.6)
    ax.set_ylabel('מספר משפחות גנים', fontsize=8.6)
    ax.legend(fontsize=8, frameon=False, loc='center right')
    ax.tick_params(labelsize=8)
    ax.set_title('פאן-גנום פתוח: העקומה אינה מגיעה לרוויה', fontsize=9)
    plt.tight_layout()


@fig('I31-y2')
def _():
    f, (a1, a2) = plt.subplots(2, 1, figsize=(6.2, 3.0), sharex=True,
                               gridspec_kw={'height_ratios': [1, 1.6]})
    a1.axis('off'); a1.set_xlim(0, 100); a1.set_ylim(0, 1)
    for x0, x1, c, lab in [(8, 20, GIVEN, 'אקסון'), (30, 42, GIVEN, 'אקסון'),
                           (62, 70, KEY, 'אלמנט שמור'), (80, 92, GIVEN, 'אקסון')]:
        a1.add_patch(_Re_av((x0, 0.35), x1 - x0, 0.32, fc=c, alpha=0.5, ec=c))
        a1.text((x0 + x1) / 2, 0.51, lab, ha='center', va='center', fontsize=7.4, color=INK)
    a1.plot([0, 100], [0.51, 0.51], color=GR, lw=0.8, zorder=0)
    rng = np.random.default_rng(11)
    x = np.arange(0, 100, 0.4)
    y = rng.normal(0.15, 0.22, x.size)
    for x0, x1, amp in [(8, 20, 2.3), (30, 42, 2.4), (62, 70, 1.9), (80, 92, 2.2)]:
        m = (x >= x0) & (x <= x1)
        y[m] += amp
    a2.fill_between(x, 0, np.maximum(y, 0), color=AUX, alpha=0.6, lw=0)
    a2.axhline(0, color=GR, lw=0.8)
    a2.set_ylabel('ציון שימור', fontsize=8.6)
    a2.set_xlabel('מקום בגנום', fontsize=8.6)
    a2.tick_params(labelsize=8)
    a2.annotate('שמור ואינו מקודד', xy=(66, 2.1), xytext=(40, 2.9), fontsize=8.4, color=KEY,
                arrowprops=dict(arrowstyle='-|>', color=KEY, lw=1.1))
    plt.tight_layout()


@fig('I31-y3')
def _():
    ax = canvas(6.4, 2.9)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.8); ax.set_aspect('auto')
    seg(ax, P(2.6, 1.2), P(2.6, 2.4), GR, 1.4)
    seg(ax, P(2.6, 2.4), P(7.4, 2.4), GR, 1.4)
    seg(ax, P(7.4, 2.4), P(7.4, 1.9), GR, 1.4)
    seg(ax, P(5.0, 2.4), P(5.0, 3.2), GR, 1.4)
    ax.add_patch(_Ci_av((5.0, 2.4), 0.11, fc=KEY, ec=KEY))
    note_av(ax, 5.0, 2.72, 'התפצלות המינים', KEY, 8.2)
    seg(ax, P(6.6, 1.9), P(8.2, 1.9), GR, 1.3)
    seg(ax, P(6.6, 1.9), P(6.6, 1.2), GR, 1.3)
    seg(ax, P(8.2, 1.9), P(8.2, 1.2), GR, 1.3)
    ax.add_patch(_Ci_av((7.4, 1.9), 0.11, fc=GOAL, ec=GOAL))
    note_av(ax, 8.9, 1.9, 'הכפלה אחרי ההתפצלות', GOAL, 8.2, 'left')
    for x, lab, c in [(2.6, 'A', GIVEN), (6.6, 'B1', AUX), (8.2, 'B2', AUX)]:
        ax.add_patch(_Ci_av((x, 1.2), 0.22, fc=c, alpha=0.4, ec=c, lw=1.2))
        note_av(ax, x, 1.2, lab, INK, 7.6)
    note_av(ax, 0.4, 0.62, 'A אורתולוג גם ל-B1 וגם ל-B2 — יחס אחד לרבים', GIVEN, 8.6, 'left')
    note_av(ax, 0.4, 0.25, 'ולכן העברת אנוטציה אינה חד-חד-ערכית', GOAL, 8.4, 'left')
