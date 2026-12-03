# Bioinformatics degree, unit 38: cancer genomics


@fig('I38-a')
def _():
    ax = canvas(6.8, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    note_av(ax, 2.8, 3.75, 'נבטית', GIVEN, 9)
    note_av(ax, 8.2, 3.75, 'סומטית', GOAL, 9)
    rng = np.random.default_rng(7)
    for cx, c, frac in [(2.8, GIVEN, 1.0), (8.2, GOAL, 0.45)]:
        for i in range(24):
            x = cx - 1.6 + (i % 6) * 0.64
            y = 1.6 + (i // 6) * 0.52
            hot = rng.random() < frac
            ax.add_patch(_Ci_av((x, y), 0.2, fc=(c if hot else GR),
                                alpha=(0.55 if hot else 0.18), ec='none'))
    note_av(ax, 2.8, 1.1, 'בכל תא ועוברת בתורשה', GIVEN, 8.3)
    note_av(ax, 8.2, 1.1, 'בחלק מהתאים בלבד', GOAL, 8.3)
    note_av(ax, 5.5, 0.55, 'ולכן בסומטית אין שיעור אלל צפוי', INK, 8.8)
    note_av(ax, 5.5, 0.15, 'הוא תלוי בטוהר, במספר עותקים ובגודל השבט', AUX, 8.4)


@fig('I38-b')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 2.9))
    rng = np.random.default_rng(15)
    pos = np.arange(1, 300)
    onc = rng.random(299) < 0.012
    h = np.zeros(299); h[onc] = rng.integers(1, 3, onc.sum())
    h[120] = 42
    a1.vlines(pos, 0, h, color=GIVEN, lw=1.0)
    a1.vlines(120, 0, 42, color=GOAL, lw=2.0)
    a1.set_title('אונקוגן: נקודה חמה', fontsize=8.8, color=GOAL)
    ts = np.zeros(299)
    idx = rng.choice(299, 48, replace=False)
    ts[idx] = rng.integers(1, 4, 48)
    a2.vlines(pos, 0, ts, color=KEY, lw=1.0)
    a2.set_title('מדכא גידול: מפוזר', fontsize=8.8, color=KEY)
    for a in (a1, a2):
        a.set_xlabel('מיקום בחלבון', fontsize=8.4)
        a.set_ylabel('מספר גידולים', fontsize=8.4)
        a.tick_params(labelsize=7.5)
    plt.tight_layout()


@fig('I38-c')
def _():
    f, ax = plt.subplots(figsize=(6.4, 2.9))
    labs = ['C>A', 'C>G', 'C>T', 'T>A', 'T>C', 'T>G']
    cols = [GIVEN, INK, GOAL, GR, AUX, KEY]
    rng = np.random.default_rng(25)
    vals = []
    colors = []
    for i, c in enumerate(cols):
        base = rng.random(16) * 0.2
        if i == 2:
            base += 0.55 * np.exp(-((np.arange(16) - 11) / 1.4) ** 2)
        vals.extend(base); colors.extend([c] * 16)
    ax.bar(np.arange(96), vals, color=colors, width=0.95)
    for i, (l, c) in enumerate(zip(labs, cols)):
        ax.text(i * 16 + 8, max(vals) * 1.06, l, ha='center', fontsize=8.4, color=c)
    ax.set_ylim(0, max(vals) * 1.2)
    ax.set_xticks([])
    ax.set_ylabel('שיעור המוטציות', fontsize=8.6)
    ax.tick_params(labelsize=8)
    ax.set_xlabel('96 מחלקות: החלפה בתוך הקשר של שני שכנים', fontsize=8.6)
    plt.tight_layout()


@fig('I38-e1')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    rng = np.random.default_rng(35)
    length = np.logspace(2.6, 4.2, 300)
    muts = length * 1.2e-3 * rng.uniform(0.4, 2.0, 300)
    ax.scatter(length, muts, s=9, color=GR, alpha=0.5)
    ax.scatter([9000, 14000], [11, 16], s=55, color=GOAL, marker='x')
    ax.scatter([1300], [15], s=70, color=GIVEN, marker='*')
    ax.set_xscale('log')
    ax.set_xlabel('אורך הגן', fontsize=8.6)
    ax.set_ylabel('מספר מוטציות בקוהורטה', fontsize=8.6)
    ax.tick_params(labelsize=8)
    ax.annotate('גנים ארוכים — התראה כזובה', xy=(11000, 14), xytext=(1700, 22),
                fontsize=8.3, color=GOAL,
                arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=1.0))
    ax.annotate('מניע אמיתי: הרבה מעל הרקע לאורכו', xy=(1300, 15), xytext=(500, 4),
                fontsize=8.3, color=GIVEN,
                arrowprops=dict(arrowstyle='-|>', color=GIVEN, lw=1.0))
    plt.tight_layout()


@fig('I38-e2')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 3.0))
    rng = np.random.default_rng(47)
    ccf = np.concatenate([rng.normal(1.0, 0.05, 420), rng.normal(0.55, 0.05, 180),
                          rng.normal(0.22, 0.04, 140)])
    a1.hist(np.clip(ccf, 0, 1.2), bins=46, color=GIVEN, alpha=0.75)
    a1.axvline(1.0, color=GOAL, lw=1.3, ls='--')
    a1.text(0.62, 58, 'גזעית', fontsize=8.3, color=GOAL, rotation=0)
    a1.text(0.3, 36, 'תתי-שבטים', fontsize=8.3, color=KEY)
    a1.set_xlabel('שיעור התאים הסרטניים', fontsize=8.4)
    a1.set_ylabel('מספר מוטציות', fontsize=8.4)
    a1.tick_params(labelsize=7.5)
    a2.axis('off'); a2.set_xlim(0, 10); a2.set_ylim(0, 6)
    a2.plot([5, 5], [5.3, 4.0], color=GIVEN, lw=2.2)
    a2.plot([3, 7], [4.0, 4.0], color=GIVEN, lw=2.2)
    a2.plot([3, 3], [4.0, 2.4], color=KEY, lw=2.0)
    a2.plot([7, 7], [4.0, 3.0], color=KEY, lw=2.0)
    a2.plot([6, 8], [3.0, 3.0], color=AUX, lw=1.8)
    a2.plot([6, 6], [3.0, 2.0], color=AUX, lw=1.8)
    a2.plot([8, 8], [3.0, 2.0], color=AUX, lw=1.8)
    for x, y, lab in [(5, 5.5, 'שבט מכונן'), (3, 2.1, 'תת-שבט'),
                      (6, 1.7, 'תת-שבט'), (8, 1.7, 'תת-שבט')]:
        a2.text(x, y, lab, ha='center', fontsize=8.2, color=INK)
    a2.set_title('עץ השבטים המשוחזר', fontsize=8.8)
    plt.tight_layout()


@fig('I38-y1')
def _():
    ax = canvas(6.8, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    flow_av(ax, [('גידול\nותקין', GIVEN), ('קריאת\nווריאנטים', AUX),
                 ('סינון\nארטיפקטים', KEY), ('אנוטציה\nופירוש', GOAL)],
            y=2.8, x0=1.5, dx=2.9, w=2.3, h=1.05, fs=8.2)
    note_av(ax, 5.5, 1.75, 'הסינונים: הטיית גדיל, קצה קריאה, מיפוי ירוד,', INK, 8.4)
    note_av(ax, 5.5, 1.38, 'חמצון בהכנת הספרייה ורשימת שגיאות חוזרות', INK, 8.4)
    note_av(ax, 5.5, 0.85, 'בלי דגימה תקינה נותרות שאריות נבטיות בתוצאה', GOAL, 8.6)
    note_av(ax, 5.5, 0.4, 'ולכן ניתוח גידול בלבד מחייב זהירות בפרשנות', GOAL, 8.4)


@fig('I38-y2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    kinds = ['ילדים', 'לבלב', 'שד', 'מעי', 'ריאה', 'מלנומה']
    tmb = [0.4, 1.1, 1.6, 3.5, 9.0, 16.0]
    ax.bar(kinds, tmb, color=[GR, GR, GIVEN, GIVEN, KEY, GOAL], alpha=0.8)
    ax.set_yscale('log')
    ax.set_ylabel('מוטציות למגה-בסיס', fontsize=8.6)
    ax.tick_params(labelsize=8.2)
    ax.text(4.2, 11, 'מוטגן חיצוני ניכר', fontsize=8.4, color=GOAL)
    ax.set_title('העומס המוטציוני משתנה בסדרי גודל', fontsize=9)
    plt.tight_layout()


@fig('I38-y3')
def _():
    ax = canvas(6.8, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    bx_av(ax, 2.2, 3.0, 3.4, 0.8, 'חסר בשחבור הומולוגי', GIVEN, 8.6)
    bx_av(ax, 2.2, 1.6, 3.4, 0.8, 'אי-יציבות מיקרו-סטליטית', KEY, 8.6)
    bx_av(ax, 8.4, 3.0, 3.4, 0.8, 'מעכבי PARP', GOAL, 8.6)
    bx_av(ax, 8.4, 1.6, 3.4, 0.8, 'אימונותרפיה', GOAL, 8.6)
    ar_av(ax, 3.95, 3.0, 6.65, 3.0, INK, 1.4)
    ar_av(ax, 3.95, 1.6, 6.65, 1.6, INK, 1.4)
    note_av(ax, 5.3, 3.3, 'קטלניות סינתטית', AUX, 8.2)
    note_av(ax, 5.3, 1.9, 'ניאו-אנטיגנים רבים', AUX, 8.2)
    note_av(ax, 5.5, 0.75, 'סימן גנומי שקובע טיפול — בלי תלות באתר הגידול', INK, 8.8)
    note_av(ax, 5.5, 0.3, 'והציונים נבנים אחרת בכלים שונים, ולכן הסף אינו אחיד', GOAL, 8.3)
