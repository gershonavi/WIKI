# Bioinformatics degree, unit 40: immunoinformatics


@fig('I40-a')
def _():
    ax = canvas(6.8, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    ax.add_patch(_Re_av((0.8, 0.5), 9.4, 1.0, fc=GR, alpha=0.18, ec=GR))
    note_av(ax, 5.5, 1.0, 'קרום התא', GR, 8.4)
    for x, c in [(3.2, GIVEN), (7.6, AUX)]:
        ax.add_patch(_Re_av((x - 0.3, 1.5), 0.6, 1.1, fc=c, alpha=0.4, ec=c))
    note_av(ax, 3.2, 1.35, 'מחלקה I', GIVEN, 8.2)
    note_av(ax, 7.6, 1.35, 'מחלקה II', AUX, 8.2)
    for x, n, c in [(3.2, 9, KEY), (7.6, 14, KEY)]:
        for i in range(n):
            ax.add_patch(_Ci_av((x - 0.26 + i * 0.52 / max(n - 1, 1) * 1.0, 2.75),
                                0.07, fc=c, ec=c))
    note_av(ax, 3.2, 3.1, 'פפטיד בן 8–11', KEY, 8.2)
    note_av(ax, 7.6, 3.1, 'פפטיד ארוך יותר', KEY, 8.2)
    note_av(ax, 3.2, 3.55, 'לתא T רצחני', INK, 8.4)
    note_av(ax, 7.6, 3.55, 'לתא T מסייע', INK, 8.4)
    note_av(ax, 5.5, 0.15, 'אלפי אללים — ולכן התשובה שונה לכל אדם', GOAL, 8.6)


@fig('I40-b')
def _():
    ax = canvas(7.0, 2.8)
    ax.set_xlim(0, 13); ax.set_ylim(0, 3.4); ax.set_aspect('auto')
    flow_av(ax, [('מוטציות\nסומטיות', GIVEN), ('טיפוס\nHLA', KEY),
                 ('פפטידים\nמוטנטיים', AUX), ('ניבוי\nקשירה', GOAL),
                 ('סינון לפי\nביטוי ושיעור', GIVEN)],
            y=2.3, x0=1.3, dx=2.6, w=2.2, h=1.0, fs=8.0)
    note_av(ax, 6.5, 1.2, 'הטיפוס נדרש מפני שהתוצאה תלויה לחלוטין באללים של החולה', KEY, 8.5)
    note_av(ax, 6.5, 0.72, 'ובסוף מסננים פפטידים הדומים לעצמי', AUX, 8.3)
    note_av(ax, 6.5, 0.25, 'הפלט הוא רשימת מועמדים — לא ניאו-אנטיגנים מאומתים', GOAL, 8.3)


@fig('I40-c')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    gens = ['מטריצת\nמשקלים', 'רשת\nעצבית', 'למידה\nפאן-ספציפית', 'נתוני\nאלואציה']
    acc = [62, 74, 86, 93]
    cov = [12, 30, 98, 99]
    x = np.arange(4)
    ax.bar(x - 0.19, acc, 0.38, color=GIVEN, alpha=0.8, label='דיוק יחסי')
    ax.bar(x + 0.19, cov, 0.38, color=KEY, alpha=0.8, label='כיסוי אללים (%)')
    ax.set_xticks(x); ax.set_xticklabels(gens, fontsize=8.2)
    ax.legend(fontsize=8, frameon=False)
    ax.tick_params(labelsize=8)
    ax.set_title('מה שינתה הקידוד של כיס הקישור עצמו', fontsize=9)
    plt.tight_layout()


@fig('I40-e1')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 2.9))
    rng = np.random.default_rng(71)
    for a, name, c, mu in [(a1, 'אלל א‏', GIVEN, 1.9), (a2, 'אלל ב‏', GOAL, 3.1)]:
        vals = 10 ** rng.normal(mu, 0.75, 3000)
        a.hist(np.log10(vals), bins=40, color=c, alpha=0.7)
        a.axvline(np.log10(np.percentile(vals, 0.5)), color=KEY, lw=1.6, ls='--')
        a.set_title(name, fontsize=8.8, color=c)
        a.set_xlabel('זיקה בלוג (ננומולר)', fontsize=8.4)
        a.set_ylabel('מספר פפטידים', fontsize=8.4)
        a.tick_params(labelsize=7.5)
        a.set_xlim(0, 5.5)
    a1.text(0.2, 230, 'הסף נקבע\nלכל אלל בנפרד', fontsize=8.0, color=KEY)
    plt.tight_layout()


@fig('I40-e2')
def _():
    ax = canvas(6.8, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    steps = [('קושר ל-HLA', 1200, GIVEN, 3.3), ('נחתך ומוצג', 300, AUX, 2.5),
             ('קיים תא T מתאים', 60, KEY, 1.7), ('תגובה נמדדת', 8, GOAL, 0.9)]
    for name, n, c, y in steps:
        w = 0.8 + 6.4 * (np.log10(n) / np.log10(1200))
        ax.add_patch(_Bx_av((1.4, y - 0.3), w, 0.6, boxstyle='round,pad=0.04',
                            fc=c, alpha=0.4, ec=c, lw=1.2))
        note_av(ax, 1.6, y, name, INK, 8.3, 'left')
        note_av(ax, 1.4 + w + 0.3, y, str(n), c, 8.6, 'left')
    note_av(ax, 5.5, 0.3, 'הניבוי חזק בשלב הראשון — ולא בשאר', GOAL, 8.8)


@fig('I40-y1')
def _():
    ax = canvas(6.8, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    for i, (lab, c, x) in enumerate([('V', GIVEN, 2.0), ('D', KEY, 4.4),
                                     ('J', AUX, 6.8)]):
        for k in range(4):
            ax.add_patch(_Re_av((x - 0.9 + k * 0.45, 3.1), 0.35, 0.35,
                                fc=c, alpha=0.35 + 0.1 * k, ec=c))
        note_av(ax, x, 3.65, lab, c, 9)
    note_av(ax, 9.3, 3.3, 'מאגר גנומי', GR, 8.4)
    for x, c in [(3.2, GIVEN), (4.6, KEY), (6.0, AUX)]:
        ax.add_patch(_Re_av((x, 1.9), 1.2, 0.4, fc=c, alpha=0.5, ec=c))
    ax.add_patch(_Re_av((4.4, 1.9), 0.25, 0.4, fc=GOAL, alpha=0.8, ec=GOAL))
    ax.add_patch(_Re_av((5.8, 1.9), 0.25, 0.4, fc=GOAL, alpha=0.8, ec=GOAL))
    note_av(ax, 4.6, 1.45, 'בסיסים מקריים בצומת', GOAL, 8.3)
    note_av(ax, 5.1, 2.6, 'הקולטן שנוצר', INK, 8.4)
    note_av(ax, 5.5, 0.85, 'מרבית המגוון מגיע מהצומת ולא מהקומבינטוריקה', GOAL, 8.6)
    note_av(ax, 5.5, 0.4, 'והאזור הזה הוא CDR3 — שקובע את זיהוי האנטיגן', KEY, 8.4)


@fig('I40-y2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    depth = np.array([1e4, 3e4, 1e5, 3e5, 1e6, 3e6])
    rich = 1400 * np.log10(depth) ** 1.9 / 10
    ax.plot(depth, rich, 'o-', color=GOAL, lw=2.0)
    ax.set_xscale('log')
    ax.set_xlabel('מספר הקריאות שנדגמו', fontsize=8.6)
    ax.set_ylabel('מספר קלונוטיפים ייחודיים', fontsize=8.6)
    ax.tick_params(labelsize=8)
    ax.set_title('מדדי מגוון תלויים בעומק הדגימה', fontsize=9)
    ax.text(2e4, rich[-1] * 0.78, 'ולכן השוואה מחייבת\nדילול לעומק אחיד',
            fontsize=8.4, color=INK)
    plt.tight_layout()


@fig('I40-y3')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    ns = np.arange(1, 16)
    cov = 1 - np.exp(-ns / 3.4)
    ax.plot(ns, cov * 100, 'o-', color=GIVEN, lw=2.0)
    ax.axhline(90, color=GOAL, lw=1.2, ls='--')
    ax.text(9.5, 91.5, 'יעד כיסוי', fontsize=8.4, color=GOAL)
    ax.set_xlabel('מספר האפיטופים בתרכיב', fontsize=8.6)
    ax.set_ylabel('שיעור האוכלוסייה המכוסה (%)', fontsize=8.6)
    ax.tick_params(labelsize=8)
    ax.set_title('בעיית כיסוי קבוצות', fontsize=9)
    ax.text(1.2, 30, 'והתדירויות תועדו\nבעיקר באוכלוסיות מסוימות',
            fontsize=8.3, color=GR)
    plt.tight_layout()
