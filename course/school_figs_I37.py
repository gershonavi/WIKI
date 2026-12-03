# Bioinformatics degree, unit 37: quantitative genetics


@fig('I37-a')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 2.9))
    rng = np.random.default_rng(12)
    a1.hist(rng.normal(170, 9, 4000), bins=40, color=GIVEN, alpha=0.75)
    a1.set_title('תכונה כמותית', fontsize=9, color=GIVEN)
    a1.set_xlabel('ערך התכונה', fontsize=8.5); a1.tick_params(labelsize=8)
    a2.bar(['בריא', 'חולה'], [3600, 400], color=[GR, GOAL], alpha=0.75)
    a2.set_title('תכונה בדידה', fontsize=9, color=GOAL)
    a2.set_ylabel('מספר פרטים', fontsize=8.5); a2.tick_params(labelsize=8)
    plt.tight_layout()


@fig('I37-b')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    rng = np.random.default_rng(29)
    freq = np.logspace(-3.2, -0.3, 400)
    eff = 0.09 / np.sqrt(freq * 2 * (1 - freq)) * rng.uniform(0.25, 1.0, 400)
    ax.scatter(freq, eff, s=10, color=GIVEN, alpha=0.55)
    ax.set_xscale('log'); ax.set_yscale('log')
    ax.set_xlabel('תדירות האלל', fontsize=8.6)
    ax.set_ylabel('גודל האפקט', fontsize=8.6)
    ax.tick_params(labelsize=8)
    ax.text(0.0012, 0.08, 'נדירים ובעלי אפקט גדול', fontsize=8.3, color=GOAL)
    ax.text(0.06, 0.012, 'נפוצים ובעלי אפקט זעיר', fontsize=8.3, color=GIVEN)
    ax.set_title('מה שרואים בכל תכונה מורכבת', fontsize=9)
    plt.tight_layout()


@fig('I37-c')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    cats = ['תאומים', 'כל הסמנים הנפוצים', 'אתרים מובהקים']
    vals = [0.80, 0.52, 0.16]
    ax.bar(cats, vals, color=[GR, GIVEN, GOAL], alpha=0.8)
    for x, v in enumerate(vals):
        ax.text(x, v + 0.02, str(int(v * 100)) + '%', ha='center', fontsize=9, color=INK)
    ax.set_ylim(0, 0.95)
    ax.set_ylabel('שיעור השונות המוסבר', fontsize=8.6)
    ax.tick_params(labelsize=8.4)
    ax.annotate('', xy=(2, 0.52), xytext=(2, 0.16),
                arrowprops=dict(arrowstyle='<->', color=KEY, lw=1.4))
    ax.text(1.7, 0.33, 'מתחת לסף', fontsize=8.4, color=KEY, ha='right')
    plt.tight_layout()


@fig('I37-e1')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 2.9))
    rng = np.random.default_rng(45)
    n = 9000
    for a, infl, title, c in [(a1, 1.45, 'ללא תיקון', GOAL), (a2, 1.03, 'עם מודל מעורב', GIVEN)]:
        p = rng.random(n) ** infl
        obs = -np.log10(np.sort(p))
        exp = -np.log10((np.arange(1, n + 1) - 0.5) / n)
        a.plot(exp, obs, '.', ms=2, color=c)
        a.plot([0, 4.2], [0, 4.2], color=GR, lw=1.0)
        a.set_title(title, fontsize=8.8, color=c)
        a.set_xlabel('צפוי בלוג', fontsize=8.4)
        a.set_ylabel('נצפה בלוג', fontsize=8.4)
        a.tick_params(labelsize=7.5)
        a.set_xlim(0, 4.2); a.set_ylim(0, 5.5)
    plt.tight_layout()


@fig('I37-e2')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 3.0), sharex=True)
    rng = np.random.default_rng(55)
    x = np.arange(200)
    cz = 100
    ld = np.exp(-((x - cz) / 22) ** 2)
    base = rng.random(200) * 1.2
    g1 = base + 7.5 * ld
    e1 = base[::-1] * 0 + rng.random(200) * 1.0 + 6.8 * ld
    e2 = rng.random(200) * 1.0 + 6.4 * np.exp(-((x - 150) / 18) ** 2)
    a1.scatter(x, g1, s=9, color=GIVEN); a1.set_ylabel('אות המחלה', fontsize=8.4)
    a1.set_title('אותה תבנית — קולוקליזציה', fontsize=8.8, color=GIVEN)
    a1.plot([], [])
    a2.scatter(x, g1, s=9, color=GIVEN)
    a2.set_title('תבנית אחרת — אין קולוקליזציה', fontsize=8.8, color=GOAL)
    a1_t = a1.twinx(); a1_t.scatter(x, e1, s=9, color=AUX, alpha=0.6)
    a1_t.set_yticks([])
    a2_t = a2.twinx(); a2_t.scatter(x, e2, s=9, color=GOAL, alpha=0.6)
    a2_t.set_yticks([])
    for a in (a1, a2):
        a.set_xlabel('מקום באזור', fontsize=8.4); a.tick_params(labelsize=7.5)
    plt.tight_layout()


@fig('I37-y1')
def _():
    ax = canvas(6.8, 2.9)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.8); ax.set_aspect('auto')
    bx_av(ax, 2.0, 2.8, 2.2, 0.8, 'וריאנט', GIVEN, 8.8)
    bx_av(ax, 5.5, 2.8, 2.2, 0.8, 'חשיפה', KEY, 8.8)
    bx_av(ax, 9.0, 2.8, 2.2, 0.8, 'תוצאה', GOAL, 8.8)
    ar_av(ax, 3.15, 2.8, 4.35, 2.8, INK, 1.4)
    ar_av(ax, 6.65, 2.8, 7.85, 2.8, INK, 1.4)
    bx_av(ax, 7.2, 1.4, 2.4, 0.7, 'מבלבל', GR, 8.4)
    ar_av(ax, 7.2, 1.78, 5.9, 2.4, GR, 1.0, ':')
    ar_av(ax, 7.2, 1.78, 8.6, 2.4, GR, 1.0, ':')
    xs = np.linspace(2.4, 8.6, 50)
    ax.plot(xs, 3.55 + 0.0 * xs, color=GOAL, lw=1.4, ls='--')
    note_av(ax, 5.5, 3.72, 'הנחה: אין מסלול ישיר כזה', GOAL, 8.2)
    note_av(ax, 5.5, 0.6, 'ההגרלה בהתעברות היא שמנטרלת את המבלבל', INK, 8.6)
    note_av(ax, 5.5, 0.2, 'והחולשה היא ההנחה שאין פלייוטרופיה אופקית', GOAL, 8.4)


@fig('I37-y2')
def _():
    f, ax = plt.subplots(figsize=(5.8, 3.0))
    rng = np.random.default_rng(61)
    bx = rng.uniform(0.02, 0.09, 24)
    by = bx * 1.7 + rng.normal(0, 0.012, 24)
    bad = [3, 11, 19]
    by[bad] += np.array([0.08, -0.06, 0.09])
    ax.errorbar(bx, by, yerr=0.012, fmt='o', ms=5, color=GIVEN, ecolor=GR, lw=1)
    ax.scatter(bx[bad], by[bad], s=55, facecolors='none', edgecolors=GOAL, lw=1.5)
    xs = np.linspace(0, 0.1, 10)
    ax.plot(xs, 1.7 * xs, color=KEY, lw=1.6, label='אמדן משוקלל')
    ax.set_xlabel('אפקט על החשיפה', fontsize=8.6)
    ax.set_ylabel('אפקט על התוצאה', fontsize=8.6)
    ax.legend(fontsize=8, frameon=False)
    ax.tick_params(labelsize=8)
    ax.text(0.015, 0.16, 'קיצונים: חשד לפלייוטרופיה', fontsize=8.3, color=GOAL)
    plt.tight_layout()


@fig('I37-y3')
def _():
    ax = canvas(6.8, 2.9)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.8); ax.set_aspect('auto')
    note_av(ax, 5.5, 3.55, 'חמש ההשערות של מבחן הקולוקליזציה', INK, 9)
    rows = [('H0', 'אין אסוציאציה לאף תכונה', GR, 2.9),
            ('H1 / H2', 'רק לאחת מהן', GR, 2.3),
            ('H3', 'לשתיהן — וריאנטים סיבתיים שונים', GOAL, 1.7),
            ('H4', 'לשתיהן — אותו וריאנט סיבתי', GIVEN, 1.1)]
    for name, sub, c, y in rows:
        bx_av(ax, 1.8, y, 2.0, 0.5, name, c, 8.6)
        note_av(ax, 3.1, y, sub, INK, 8.3, 'left')
    note_av(ax, 5.5, 0.5, 'ערך גבוה ל-H3 הוא תוצאה משמעותית בפני עצמה: הגן כנראה אינו המתווך', GOAL, 8.2)
    note_av(ax, 5.5, 0.15, 'ומדגם קטן מוריד את H4 גם כשהקולוקליזציה אמיתית', AUX, 8.2)
