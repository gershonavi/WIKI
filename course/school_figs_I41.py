# Bioinformatics degree, unit 41: dynamic models in systems biology


@fig('I41-a')
def _():
    ax = canvas(6.8, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    kinds = [('בוליאני', GIVEN, 1.8, 'דלוק או כבוי'),
             ('משוואות\nדיפרנציאליות', KEY, 5.5, 'ריכוזים רציפים'),
             ('סטוכסטי', GOAL, 9.2, 'מולקולות בודדות')]
    for lab, c, x, sub in kinds:
        bx_av(ax, x, 2.5, 2.9, 1.1, lab, c, 8.8)
        note_av(ax, x, 1.6, sub, c, 8.3)
    note_av(ax, 1.8, 1.1, 'ללא פרמטרים', INK, 8.0)
    note_av(ax, 5.5, 1.1, 'דורש קצבים', INK, 8.0)
    note_av(ax, 9.2, 1.1, 'דורש קצבים ומספרים', INK, 8.0)
    note_av(ax, 5.5, 0.4, 'ככל שהמודל מפורט יותר — כך הוא דורש יותר ידע שאין לנו', GOAL, 8.6)


@fig('I41-b')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 2.9))
    x = np.linspace(0, 3, 300)
    for n, c in [(1, GR), (2, AUX), (4, GIVEN), (8, GOAL)]:
        a1.plot(x, x ** n / (1 + x ** n), color=c, lw=1.8, label='n = ' + str(n))
    a1.set_xlabel('ריכוז יחסי', fontsize=8.5)
    a1.set_ylabel('תגובה', fontsize=8.5)
    a1.legend(fontsize=7.6, frameon=False)
    a1.tick_params(labelsize=8)
    a1.set_title('חוק היל: מקור הלא-ליניאריות', fontsize=8.8)
    t = np.linspace(0, 10, 400)
    a2.plot(t, 1 - np.exp(-t), color=GIVEN, lw=1.8, label='ללא משוב')
    a2.plot(t, 1 - np.exp(-2.6 * t), color=KEY, lw=1.8, label='משוב שלילי')
    a2.plot(t, 1 / (1 + np.exp(-(t - 5))), color=GOAL, lw=1.8, label='משוב חיובי')
    a2.set_xlabel('זמן', fontsize=8.5); a2.set_ylabel('ביטוי', fontsize=8.5)
    a2.legend(fontsize=7.6, frameon=False, loc='lower right')
    a2.tick_params(labelsize=8)
    a2.set_title('המשוב קובע את צורת התגובה', fontsize=8.8)
    plt.tight_layout()


@fig('I41-c')
def _():
    ax = canvas(6.8, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    pos = {'A': (2.0, 3.0), 'B': (5.0, 3.0), 'C': (3.5, 1.6)}
    net_av(ax, pos, [('A', 'B'), ('A', 'C'), ('B', 'C')], directed=True, r=0.3)
    note_av(ax, 3.5, 0.85, 'לולאת הזנה קדימה', GIVEN, 8.6)
    rows = [('קוהרנטית עם AND', 'מסנן השהיה', KEY),
            ('קוהרנטית עם OR', 'זיכרון בכיבוי', AUX),
            ('בלתי קוהרנטית', 'תגובה דחפית', GOAL)]
    for i, (a, b, c) in enumerate(rows):
        yy = 3.2 - i * 0.75
        note_av(ax, 6.6, yy, a, c, 8.4, 'left')
        note_av(ax, 9.0, yy, b, INK, 8.4, 'left')
    note_av(ax, 5.5, 0.3, 'אותו תת-גרף — התנהגויות שונות לפי הסימנים והשער הלוגי', INK, 8.4)


@fig('I41-e1')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 3.0))
    x = np.linspace(0, 2.2, 400)
    prod = 1.4 * x ** 4 / (0.9 ** 4 + x ** 4)
    deg = 1.05 * x
    a1.plot(x, prod, color=GIVEN, lw=2.0, label='ייצור')
    a1.plot(x, deg, color=KEY, lw=2.0, label='פירוק')
    idx = np.where(np.diff(np.sign(prod - deg)))[0]
    for k, i in enumerate(idx):
        stable = k != 1
        a1.plot(x[i], deg[i], 'o', ms=8, mfc=(GOAL if stable else 'white'),
                mec=(GOAL if stable else INK), mew=1.6)
    a1.set_xlabel('ריכוז', fontsize=8.5); a1.set_ylabel('קצב', fontsize=8.5)
    a1.legend(fontsize=7.8, frameon=False); a1.tick_params(labelsize=8)
    a1.set_title('שלוש חציות = שני מצבים יציבים', fontsize=8.6)
    p = np.linspace(0, 2, 400)
    up = 0.15 + 0.1 * p
    dn = 1.6 + 0.1 * p
    mid = 0.9 - 0.35 * (p - 1)
    a2.plot(p[p < 1.35], up[p < 1.35], color=GOAL, lw=2.0)
    a2.plot(p[p > 0.6], dn[p > 0.6], color=GOAL, lw=2.0)
    a2.plot(p[(p > 0.6) & (p < 1.35)], mid[(p > 0.6) & (p < 1.35)],
            color=INK, lw=1.6, ls='--')
    a2.set_xlabel('פרמטר הבקרה', fontsize=8.5)
    a2.set_ylabel('מצב יציב', fontsize=8.5)
    a2.tick_params(labelsize=8)
    a2.set_title('דיאגרמת סעף', fontsize=8.6)
    a2.text(1.0, 1.75, 'יציב', fontsize=8.2, color=GOAL)
    a2.text(0.95, 0.55, 'בלתי יציב', fontsize=8.2, color=INK)
    plt.tight_layout()


@fig('I41-e2')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 2.9))
    a1.axis('off'); a1.set_xlim(0, 10); a1.set_ylim(0, 6)
    a1.text(5, 5.6, 'מרחב המצבים', ha='center', fontsize=9, color=INK)
    rng = np.random.default_rng(81)
    centers = [(2.6, 2.4), (7.2, 3.4)]
    for cx, cy in centers:
        a1.add_patch(_Ci_av((cx, cy), 0.26, fc=GOAL, alpha=0.8, ec=GOAL))
    for i in range(40):
        x, y = rng.uniform(0.6, 9.4), rng.uniform(0.6, 5.0)
        cx, cy = min(centers, key=lambda c: (c[0] - x) ** 2 + (c[1] - y) ** 2)
        a1.plot([x, cx], [y, cy], color=GR, lw=0.5, alpha=0.6)
        a1.plot(x, y, '.', ms=3, color=GIVEN)
    a1.text(2.6, 1.6, 'מושך א‏', ha='center', fontsize=8.3, color=GOAL)
    a1.text(7.2, 2.6, 'מושך ב‏', ha='center', fontsize=8.3, color=GOAL)
    a2.axis('off'); a2.set_xlim(0, 10); a2.set_ylim(0, 6)
    a2.text(5, 5.6, 'הפרשנות', ha='center', fontsize=9, color=INK)
    for i, t in enumerate(['נקודה קבועה = סוג תא', 'מחזור = תהליך מחזורי',
                           'אגן משיכה = יציבות הזהות',
                           'מעבר בין מושכים = התמיינות']):
        a2.text(0.4, 4.5 - i * 0.95, '•  ' + t, fontsize=8.5, color=INK, va='center')
    plt.tight_layout()


@fig('I41-y1')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    methods = ['מתאם', 'רגרסיה', 'גרף מכוון', 'הפרעה ישירה']
    sim = [52, 71, 66, 95]
    real = [31, 44, 39, 88]
    x = np.arange(4)
    ax.bar(x - 0.19, sim, 0.38, color=GR, alpha=0.75, label='נתונים מדומים')
    ax.bar(x + 0.19, real, 0.38, color=GIVEN, alpha=0.85, label='נתונים אמיתיים')
    ax.set_xticks(x); ax.set_xticklabels(methods, fontsize=8.4)
    ax.set_ylabel('ביצועים יחסיים', fontsize=8.5)
    ax.legend(fontsize=8, frameon=False)
    ax.tick_params(labelsize=8)
    ax.set_title('הפער בין מדומה לאמיתי הוא התוצאה המרכזית', fontsize=9)
    plt.tight_layout()


@fig('I41-y2')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 2.9))
    rng = np.random.default_rng(91)
    mu = np.logspace(0, 3.4, 300)
    cv2 = 1 / mu * 4 + 0.02
    obs = cv2 * rng.lognormal(0, 0.45, 300)
    a1.scatter(mu, obs, s=8, color=GIVEN, alpha=0.5)
    a1.plot(mu, cv2, color=GOAL, lw=1.8)
    a1.set_xscale('log'); a1.set_yscale('log')
    a1.set_xlabel('ביטוי ממוצע', fontsize=8.5)
    a1.set_ylabel('רעש (ריבוע מקדם השונות)', fontsize=8.5)
    a1.tick_params(labelsize=7.5)
    a1.set_title('רעש יורד עם הממוצע — בהכרח', fontsize=8.6)
    t = np.linspace(0, 60, 1200)
    sig = np.zeros_like(t)
    on = False
    rngs = np.random.default_rng(93)
    lvl = 0.0
    for i, tt in enumerate(t):
        if rngs.random() < 0.004:
            on = not on
        lvl += ((3.0 if on else 0.0) - lvl) * 0.06
        sig[i] = lvl + rngs.normal(0, 0.06)
    a2.plot(t, sig, color=KEY, lw=1.2)
    a2.set_xlabel('זמן', fontsize=8.5); a2.set_ylabel('מספר עותקים', fontsize=8.5)
    a2.tick_params(labelsize=7.5)
    a2.set_title('פרצי שעתוק', fontsize=8.6)
    plt.tight_layout()


@fig('I41-y3')
def _():
    ax = canvas(6.8, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    bx_av(ax, 2.2, 3.1, 3.4, 0.8, 'מודל בוליאני', GIVEN, 8.8)
    bx_av(ax, 8.4, 3.1, 3.4, 0.8, 'מודל דיפרנציאלי', KEY, 8.8)
    rows = [('מושך', 'מצב יציב'), ('מחזור מושכים', 'מחזור גבול'),
            ('אגן משיכה', 'אגן של מצב יציב'), ('מעבר בין מושכים', 'סעף')]
    for i, (a, b) in enumerate(rows):
        yy = 2.35 - i * 0.5
        note_av(ax, 2.2, yy, a, GIVEN, 8.3)
        note_av(ax, 8.4, yy, b, KEY, 8.3)
        ar_av(ax, 3.6, yy, 7.0, yy, GR, 0.9)
    note_av(ax, 5.5, 0.25, 'אותה תמונה מושגית — שתי רמות פירוט', INK, 8.6)
