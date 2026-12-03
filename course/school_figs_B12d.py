# Biotechnology grade 12, lessons 17-20: the research project (יישומי ביוטכנולוגיה)
from matplotlib.patches import Circle as _C12d, Rectangle as _R12d, Polygon as _Pg12d, FancyBboxPatch as _F12d


def _funnel(ax, x, y, w, h, c, s, size=8):
    ax.add_patch(_Pg12d([[x, y + h], [x + w, y + h], [x + w * 0.72, y], [x + w * 0.28, y]], closed=True,
                        fc=c, alpha=0.18, ec=c, lw=1.2))
    ax.text(x + w / 2, y + h / 2, s, ha='center', va='center', fontsize=size)


# ---------- B12-17 research question ----------
@fig('B12-17-a')
def _():
    ax = canvas(5.4, 2.8); _lim(ax, -0.3, 8.6, -0.4, 4.6)
    _funnel(ax, 0.6, 3.2, 7.2, 1.0, GIVEN, 'הרקע הרחב: מה ידוע בתחום', 9)
    _funnel(ax, 1.4, 2.0, 5.6, 1.0, AUX, 'הצטמצמות: מה ידוע על המערכת שלנו', 8)
    _funnel(ax, 2.2, 0.8, 4.0, 1.0, KEY, 'הפער במחקר', 8)
    _bx(ax, 2.9, 0.0, 2.6, 0.65, GOAL, 'שאלת החקר', size=9)
    ax.text(8.4, 2.3, 'שיטת המשפך', fontsize=9, color=GR, rotation=90, va='center')


@fig('B12-17-b')
def _():
    ax = canvas(5.6, 2.4); _lim(ax, -0.3, 9.4, -1.5, 1.4)
    for i, (t, s, c) in enumerate((('תקציר', 'מה נעשה\nומה נמצא', GR), ('מבוא', 'רקע ושאלה', GIVEN), ('שיטות', 'איך בדיוק', AUX), ('תוצאות', 'מה התקבל', KEY), ('דיון', 'מה זה אומר', GOAL))):
        _bx(ax, i * 1.9, 0, 1.7, 0.95, c, s, size=8)
        ax.text(i * 1.9 + 0.85, 1.1, t, ha='center', fontsize=8, color=c)
    ax.text(4.6, -0.8, 'קריאה יעילה: תקציר ⟵ איורים ⟵ דיון ⟵ ורק אם צריך, שיטות', ha='center', fontsize=8)


@fig('B12-17-e1')
def _():
    ax = canvas(5.6, 2.4); _lim(ax, -0.3, 9.4, -1.4, 1.3)
    _bx(ax, 0.1, 0.2, 4.1, 1.0, GOAL, '"האם אנזימים\nמעניינים?"', size=9)
    ax.text(2.15, -0.25, '✗ לא ניתנת לבדיקה', ha='center', fontsize=8, color=GOAL)
    _bx(ax, 5.0, 0.2, 4.2, 1.0, AUX, '"מה השפעת pH\nעל פעילות האינברטאז?"', size=9)
    ax.text(7.1, -0.25, '✓ משתנים מוגדרים ומדידים', ha='center', fontsize=8, color=AUX)
    ax.text(4.7, -1.0, 'שאלה טובה: משתנה אחד משתנה, משתנה אחד נמדד, והשאר קבוע', ha='center', fontsize=8, color=GR)


@fig('B12-17-e2')
def _():
    ax = canvas(5.6, 2.2); _lim(ax, -0.3, 9.4, -1.2, 1.3)
    _flow(ax, ['מחקר גג\nשל המנחה', 'קריאת\nספרות', 'זיהוי פער', 'שאלת חקר\nוהשערה'], w=2.0, gap=0.5, size=8,
          cols=[GR, GIVEN, KEY, GOAL])
    ax.text(4.6, -0.75, 'עבודת הגמר היא נדבך אחד בתוך מחקר רחב יותר של המעבדה', ha='center', fontsize=8, color=GR)


@fig('B12-17-y1')
def _():
    ax = canvas(5.4, 2.4); _lim(ax, -0.3, 9.0, -1.3, 1.3)
    for i, (t, s, c) in enumerate((('ראשוני', 'מאמר מחקר:\nתוצאות חדשות\nשלא פורסמו', AUX), ('משני', 'סקירה:\nמסכם מאמרים\nשל אחרים', GIVEN), ('שלישוני', 'ספר לימוד,\nויקיפדיה:\nידע מבוסס', GR))):
        _bx(ax, i * 3.0, 0, 2.7, 1.1, c, s, size=8)
        ax.text(i * 3.0 + 1.35, 1.2, t, ha='center', fontsize=9, color=c)


@fig('B12-17-y2')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.4))
    ax.bar(['כתב עת\nעם שיפוט', 'preprint', 'אתר\nמסחרי'], [1, 1, 1], color=[AUX, KEY, GOAL], alpha=0.25)
    ax.set_yticks([]); ax.tick_params(labelsize=8)
    for i, s in enumerate(('נבדק בידי\nמומחים', 'טרם נבדק;\nזמין מהר', 'אינטרס\nמסחרי')):
        ax.text(i, 0.5, s, ha='center', va='center', fontsize=8)
    for s in ('top', 'right', 'left'):
        ax.spines[s].set_visible(False)


@fig('B12-17-y3')
def _():
    ax = canvas(5.6, 2.0); _lim(ax, -0.3, 9.4, -1.0, 1.2)
    ax.add_patch(_R12d((0.3, -0.7), 8.8, 1.7, fc='#f6f8fa', ec=GR))
    ax.text(4.7, 0.62, 'Cohen, S. N., Chang, A. C. Y., Boyer, H. W., Helling, R. B. (1973).', ha='center', fontsize=8)
    ax.text(4.7, 0.2, 'Construction of biologically functional bacterial plasmids in vitro.', ha='center', fontsize=8, style='italic')
    ax.text(4.7, -0.22, 'PNAS, 70(11), 3240-3244.', ha='center', fontsize=8)
    ax.text(4.7, -0.58, 'מחברים · שנה · כותרת · כתב עת · כרך(גיליון) · עמודים', ha='center', fontsize=7, color=GR)


# ---------- B12-18 experimental design ----------
@fig('B12-18-a')
def _():
    ax = canvas(5.8, 2.4); _lim(ax, -0.3, 9.6, -1.4, 1.5)
    for i, (t, s, c) in enumerate((('בלתי תלוי', 'מה שאנחנו\nמשנים', GIVEN), ('תלוי', 'מה שאנחנו\nמודדים', GOAL), ('מבוקרים', 'מה שחייב\nלהישאר קבוע', AUX), ('מתערב', 'משתנה נסתר\nשמשפיע', KEY))):
        _bx(ax, i * 2.4, 0, 2.2, 1.0, c, s, size=8)
        ax.text(i * 2.4 + 1.1, 1.15, t, ha='center', fontsize=9, color=c)
    ax.text(4.7, -0.9, 'משתנה מתערב הוא הסיבה שצריך בקרות: אחרת נייחס לו את ההשפעה הלא נכונה', ha='center', fontsize=8, color=GR)


@fig('B12-18-b')
def _():
    ax = canvas(5.8, 2.2); _lim(ax, -0.4, 9.8, -1.3, 1.4)
    for i, (T, c) in enumerate(((4, GIVEN), (25, AUX), (37, KEY), (50, GOAL))):
        x = i * 1.5
        for r in range(3):
            ax.add_patch(_R12d((x + r * 0.33, 0), 0.26, 0.95, fc=c, alpha=0.3, ec=INK, lw=0.7))
        ax.text(x + 0.46, -0.3, f'{T}°C', ha='center', fontsize=8)
    ax.text(2.9, 1.2, 'הטיפולים: 3 חזרות בכל אחד', ha='center', fontsize=8)
    for j, (lab, c) in enumerate((('בקרה −', GR), ('בקרה +', AUX))):
        x = 6.6 + j * 1.3
        ax.add_patch(_R12d((x, 0), 0.3, 0.95, fc=c, alpha=0.35, ec=INK, lw=0.7))
        ax.text(x + 0.15, -0.3, lab, ha='center', fontsize=8, color=c)
    ax.text(7.5, 1.2, 'בקרות', ha='center', fontsize=8)
    ax.text(4.7, -0.95, 'חזרות טכניות: אותה דגימה · חזרות ביולוגיות: דגימות שונות', ha='center', fontsize=8, color=GR)


@fig('B12-18-e1')
def _():
    ax = canvas(5.6, 2.2); _lim(ax, -0.3, 9.4, -1.2, 1.3)
    _bx(ax, 0.1, 0.2, 2.9, 1.0, GIVEN, 'ניסוי:\nאנזים + מצע', size=8)
    _bx(ax, 3.3, 0.2, 2.9, 1.0, GR, 'בקרה שלילית:\nאנזים מורתח', size=8)
    _bx(ax, 6.5, 0.2, 2.8, 1.0, AUX, 'בקרה חיובית:\nאנזים מסחרי ידוע', size=8)
    ax.text(4.7, -0.7, 'אם בבקרה השלילית יש תוצאה — משהו אחר גורם לה', ha='center', fontsize=8)


@fig('B12-18-e2')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(5.6, 2.4))
    rng = np.random.default_rng(5)
    for a, n, t in ((a1, 2, 'n = 2'), (a2, 8, 'n = 8')):
        for i, (m, c) in enumerate(((1.0, GIVEN), (1.25, GOAL))):
            v = rng.normal(m, 0.25, n)
            a.scatter([i] * n + rng.normal(0, 0.04, n), v, color=c, s=18, zorder=3)
            a.errorbar([i], [v.mean()], yerr=[v.std(ddof=1) / np.sqrt(n)], fmt='_', color=c, markersize=22, capsize=6, lw=2)
        a.set_xticks([0, 1]); a.set_xticklabels(['בקרה', 'טיפול'], fontsize=8)
        a.set_title(t, fontsize=9); a.tick_params(labelsize=7); a.set_ylim(0.2, 2.0)
        for s in ('top', 'right'):
            a.spines[s].set_visible(False)
    a1.set_ylabel('מדידה', fontsize=8)


@fig('B12-18-y1')
def _():
    ax = canvas(5.4, 2.2); _lim(ax, -0.3, 9.0, -1.2, 1.3)
    for i, (t, s, c) in enumerate((('טכנית', 'אותה דגימה\nנמדדת 3 פעמים\n⟵ דיוק המדידה', GIVEN), ('ביולוגית', '3 תרביות שונות\nשגודלו בנפרד\n⟵ שונות אמיתית', AUX))):
        _bx(ax, i * 4.7, 0, 4.2, 1.1, c, s, size=8)
        ax.text(i * 4.7 + 2.1, 1.2, 'חזרה ' + t, ha='center', fontsize=9, color=c)


@fig('B12-18-y2')
def _():
    ax = canvas(5.6, 2.0); _lim(ax, -0.3, 9.4, -1.0, 1.2)
    _flow(ax, ['ניסוי מקדים\nבקנה מידה קטן', 'כיול התנאים', 'הניסוי המלא\nעם חזרות', 'ניתוח'], w=2.0, gap=0.5, size=8,
          cols=[KEY, GIVEN, AUX, GOAL])


@fig('B12-18-y3')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.4))
    x = np.array([0, 1, 2, 3, 4, 5])
    ax.plot(x, 2 + 1.5 * x, 'o-', color=GIVEN, label='מדידה')
    ax.plot(x, 2 + 0 * x, 's--', color=GR, label='בקרה')
    _axstyle(ax, 'זמן (דקות)', 'אות')
    ax.legend(fontsize=8, frameon=False)
    ax.text(0.2, 9, 'נטו = מדידה − בקרה', fontsize=8, color=GOAL)


# ---------- B12-19 data analysis ----------
@fig('B12-19-a')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.5))
    rng = np.random.default_rng(1)
    v = rng.normal(10, 1.4, 400)
    ax.hist(v, bins=26, color=GIVEN, alpha=0.55, edgecolor='white')
    ax.axvline(v.mean(), color=GOAL, lw=2)
    ax.axvspan(v.mean() - v.std(), v.mean() + v.std(), color=KEY, alpha=0.12)
    ax.text(v.mean() + 0.1, 42, 'ממוצע', fontsize=8, color=GOAL)
    ax.text(v.mean() + 1.55, 25, 'ממוצע ± s\n≈ 68% מהתצפיות', fontsize=8, color=KEY)
    _axstyle(ax, 'ערך המדידה', 'שכיחות')


@fig('B12-19-b')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.5))
    n = np.arange(2, 31)
    ax.plot(n, 1.4 / np.sqrt(n), color=AUX, lw=2, label='שגיאת תקן (SE)')
    ax.axhline(1.4, color=GR, ls='--', lw=1.5)
    ax.text(16, 1.46, 'סטיית תקן (s): לא תלויה ב-n', fontsize=8, color=GR)
    ax.legend(fontsize=8, frameon=False); _axstyle(ax, 'מספר חזרות (n)', 'גודל')


@fig('B12-19-e1')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.5))
    v = [0.42, 0.45, 0.39, 0.44, 0.40]
    m = np.mean(v); s = np.std(v, ddof=1)
    ax.scatter([0] * 5, v, color=GR, zorder=4)
    ax.errorbar([0], [m], yerr=[s], fmt='_', color=GIVEN, markersize=40, capsize=10, lw=2)
    ax.errorbar([0.5], [m], yerr=[s / np.sqrt(5)], fmt='_', color=AUX, markersize=40, capsize=10, lw=2)
    ax.text(0.08, m + s, f's = {s:.3f}', fontsize=8, color=GIVEN)
    ax.text(0.58, m + s / np.sqrt(5), f'SE = {s / np.sqrt(5):.3f}', fontsize=8, color=AUX)
    ax.set_xlim(-0.4, 1.2); ax.set_xticks([]); _axstyle(ax, '', 'בליעה')


@fig('B12-19-e2')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(5.6, 2.4))
    rng = np.random.default_rng(8)
    for a, d, t, c in ((a1, 0.15, 'חפיפה ⟵ כנראה אין הבדל', GR), (a2, 1.1, 'אין חפיפה ⟵ הבדל אמיתי', GOAL)):
        for i, m in enumerate((1.0, 1.0 + d)):
            a.bar([i], [m], color=[GIVEN, c][i], alpha=0.6, yerr=[0.22], capsize=7)
        a.set_xticks([0, 1]); a.set_xticklabels(['בקרה', 'טיפול'], fontsize=8)
        a.set_title(t, fontsize=8, color=c); a.tick_params(labelsize=7); a.set_ylim(0, 2.6)
        for s in ('top', 'right'):
            a.spines[s].set_visible(False)


@fig('B12-19-y1')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.5))
    x = np.array([0, 2, 4, 6, 8, 10])
    y = np.array([0.02, 0.25, 0.48, 0.74, 0.97, 1.21])
    ax.plot(x, y, 'o', color=GIVEN)
    a, b = np.polyfit(x, y, 1)
    xx = np.linspace(0, 10.5, 10); ax.plot(xx, a * xx + b, color=GIVEN, lw=1.2)
    ax.text(0.3, 1.05, f'y = {a:.3f}x + {b:.3f}\nR² = 0.999', fontsize=8)
    _axstyle(ax, 'ריכוז (mg/mL)', 'A')


@fig('B12-19-y2')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.4))
    rng = np.random.default_rng(2)
    v = np.concatenate([rng.normal(0.5, 0.03, 9), [0.92]])
    ax.scatter(np.arange(1, 11), v, color=[GR] * 9 + [GOAL], zorder=3)
    ax.axhline(v[:9].mean(), color=GIVEN, ls='--')
    ax.annotate('חריג', (10, 0.92), (7.6, 0.86), fontsize=8, color=GOAL, arrowprops=dict(arrowstyle='->', color=GOAL))
    _axstyle(ax, 'מספר המדידה', 'ערך')


@fig('B12-19-y3')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.4))
    ax.bar([0, 1], [100, 180], color=[GIVEN, GOAL], alpha=0.7, yerr=[12, 15], capsize=8)
    ax.set_xticks([0, 1]); ax.set_xticklabels(['בקרה', 'טיפול'], fontsize=8)
    ax.set_ylabel('פעילות (%)', fontsize=8); ax.tick_params(labelsize=8)
    ax.text(0.5, 215, 'עלייה של 80% ± קווי שגיאה שאינם חופפים', ha='center', fontsize=8, color=GOAL)
    ax.set_ylim(0, 240)
    for s in ('top', 'right'):
        ax.spines[s].set_visible(False)


# ---------- B12-20 thesis, poster, defence ----------
@fig('B12-20-a')
def _():
    ax = canvas(5.6, 2.6); _lim(ax, -0.3, 9.4, -1.6, 1.5)
    items = [('שער ותקציר', GR), ('מבוא', GIVEN), ('שאלה והשערה', KEY), ('שיטות', AUX), ('תוצאות', GOAL), ('דיון ומסקנות', PURP), ('מקורות', GR)]
    for i, (t, c) in enumerate(items):
        x = (i % 4) * 2.35
        y = 0.5 - (i // 4) * 1.0
        _bx(ax, x, y, 2.15, 0.65, c, t, size=8)
    ax.text(4.6, -1.35, 'כ-30 עמודים; התוצאות והדיון הם הלב', ha='center', fontsize=8, color=GR)


@fig('B12-20-b')
def _():
    ax = canvas(5.0, 3.0); _lim(ax, -0.3, 6.6, -0.3, 4.4)
    ax.add_patch(_R12d((0.2, 0.1), 6.2, 4.0, fc='white', ec=INK, lw=1.4))
    ax.add_patch(_R12d((0.2, 3.4), 6.2, 0.7, fc=GIVEN, alpha=0.25, ec='none'))
    ax.text(3.3, 3.75, 'כותרת · שמות · בית ספר', ha='center', fontsize=9)
    for i, (t, c) in enumerate((('מבוא', GIVEN), ('שיטות', AUX), ('תוצאות', GOAL))):
        ax.add_patch(_R12d((0.4 + i * 2.05, 1.5), 1.85, 1.7, fc=c, alpha=0.12, ec=c))
        ax.text(1.32 + i * 2.05, 3.0, t, ha='center', fontsize=8, color=c)
    ax.add_patch(_R12d((0.4, 1.9), 1.85, 0.8, fc='white', ec=GR, ls=':'))
    for i in range(2):
        ax.add_patch(_R12d((2.6 + i * 0.95, 1.75), 0.75, 1.0, fc=GOAL, alpha=0.18, ec=GOAL))
    ax.add_patch(_R12d((4.5, 1.75), 1.6, 1.0, fc=GOAL, alpha=0.3, ec=GOAL))
    ax.add_patch(_R12d((0.4, 0.3), 5.8, 1.0, fc=PURP, alpha=0.1, ec=PURP))
    ax.text(3.3, 0.8, 'מסקנות עיקריות', ha='center', fontsize=9, color=PURP)
    ax.text(3.3, -0.15, 'כרזה: בעיקר איורים, מעט טקסט, קריאה ממרחק', ha='center', fontsize=8, color=GR)


@fig('B12-20-e1')
def _():
    ax = canvas(5.6, 2.2); _lim(ax, -0.3, 9.4, -1.2, 1.3)
    _flow(ax, ['מה שאלנו', 'איך בדקנו', 'מה מצאנו', 'מה המשמעות'], w=2.0, gap=0.5, size=9,
          cols=[GIVEN, AUX, GOAL, PURP])
    ax.text(4.6, -0.75, 'מצגת הגנה: ארבע השאלות האלה, בסדר הזה', ha='center', fontsize=8)


@fig('B12-20-e2')
def _():
    ax = canvas(5.4, 2.4); _lim(ax, -0.3, 9.0, -1.3, 1.3)
    _bx(ax, 0.1, 0.2, 4.1, 1.0, GOAL, '"הניסוי נכשל"', size=9)
    ax.text(2.15, -0.3, '✗ אין דבר כזה', ha='center', fontsize=8, color=GOAL)
    _bx(ax, 4.9, 0.2, 4.0, 1.0, AUX, '"ההשערה לא אוששה,\nוזו תוצאה"', size=9)
    ax.text(6.9, -0.3, '✓ תוצאה שלילית היא תוצאה', ha='center', fontsize=8, color=AUX)
    ax.text(4.6, -1.0, 'הציון ניתן על איכות החקר, לא על כיוון התוצאה', ha='center', fontsize=8, color=GR)


@fig('B12-20-c')
def _():
    ax = canvas(5.4, 2.4); _lim(ax, -0.3, 9.0, -1.3, 1.3)
    for i, (t, s, c) in enumerate((('מבוא', 'מהכללי לשאלה\nעם מקורות', GIVEN), ('תוצאות', 'מה התקבל,\nבלי פרשנות', GOAL), ('דיון', 'פירוש, השוואה\nלספרות, מגבלות', PURP))):
        _bx(ax, i * 3.0, 0, 2.7, 1.1, c, s, size=8)
        ax.text(i * 3.0 + 1.35, 1.2, t, ha='center', fontsize=9, color=c)


@fig('B12-20-y2')
def _():
    ax = canvas(5.4, 2.2); _lim(ax, -0.3, 9.0, -1.2, 1.3)
    for i, (t, s, c) in enumerate((('מותר', 'ניסוח, הגהה,\nהסבר מושג,\nרעיונות לניתוח', AUX), ('אסור', 'לכתוב במקומך,\nלהמציא נתונים,\nבלי לציין שימוש', GOAL))):
        _bx(ax, i * 4.7, 0, 4.2, 1.1, c, s, size=8)
        ax.text(i * 4.7 + 2.1, 1.2, t, ha='center', fontsize=9, color=c)


@fig('B12-20-y3')
def _():
    ax = canvas(5.6, 2.0); _lim(ax, -0.3, 9.4, -1.0, 1.2)
    _flow(ax, ['עבודה\nכתובה', 'כרזה', 'חשיפה\nלקהילה', 'בחינת\nהגנה'], w=2.0, gap=0.5, size=9,
          cols=[GIVEN, AUX, KEY, GOAL])


@fig('B12-17-y4')
def _():
    ax = canvas(5.6, 2.2); _lim(ax, -0.3, 9.4, -1.2, 1.3)
    for i, (t_, s, c) in enumerate((('בלתי תלוי', 'ריכוז האלגינט\n1%–4%', GIVEN), ('תלוי', 'נפח CO₂\nבשעה', GOAL), ('קבועים', 'מסת שמרים, גלוקוז,\nטמפרטורה, גודל חרוז', AUX))):
        _bx(ax, i * 3.15, 0, 2.85, 1.0, c, s, size=8)
        ax.text(i * 3.15 + 1.42, 1.15, t_, ha='center', fontsize=9, color=c)
    ax.text(4.7, -0.8, '3 חזרות לכל ריכוז', ha='center', fontsize=8, color=GR)


@fig('B12-20-y1')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(5.6, 2.6))
    for a in (a1, a2):
        a.set_aspect('equal'); a.axis('off'); a.set_xlim(0, 6.4); a.set_ylim(-0.6, 4.4)
        a.add_patch(_R12d((0.2, 0.1), 6.0, 4.0, fc='white', ec=INK, lw=1.2))
    a1.set_title('לפני', fontsize=9, color=GOAL)
    for r in range(14):
        a1.plot([0.5, 5.9], [3.8 - r * 0.26, 3.8 - r * 0.26], color=GR, lw=2.2, alpha=0.5)
    for i in range(6):
        a1.add_patch(_R12d((0.5 + (i % 3) * 1.85, 0.35 + (i // 3) * 0.8), 1.6, 0.7, fc=GIVEN, alpha=0.25, ec=GIVEN))
    a1.text(3.2, -0.45, '2,000 מילים · 6 גרפים זהים', ha='center', fontsize=8, color=GOAL)
    a2.set_title('אחרי', fontsize=9, color=AUX)
    a2.add_patch(_R12d((0.2, 3.4), 6.0, 0.7, fc=GIVEN, alpha=0.25, ec='none'))
    for r in range(4):
        a2.plot([0.5, 2.1], [3.1 - r * 0.3, 3.1 - r * 0.3], color=GR, lw=2.2, alpha=0.5)
    a2.add_patch(_R12d((2.4, 1.2), 3.6, 2.1, fc=GOAL, alpha=0.22, ec=GOAL))
    a2.add_patch(_R12d((0.5, 1.2), 1.6, 1.0, fc=AUX, alpha=0.18, ec=AUX))
    a2.add_patch(_R12d((0.5, 0.35), 5.5, 0.7, fc=PURP, alpha=0.14, ec=PURP))
    a2.text(3.25, 0.7, 'מסקנה אחת', ha='center', va='center', fontsize=8, color=PURP)
    a2.text(3.2, -0.45, '800 מילים · איור מרכזי אחד', ha='center', fontsize=8, color=AUX)
