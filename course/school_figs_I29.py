# Bioinformatics degree, unit 29: reproducibility and workflows
from matplotlib.patches import FancyBboxPatch as _Bx_iV, Rectangle as _R_iV


def _bx_iV(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_iV((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


@fig('I29-a')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.06, 1)
    rows = [('שחזוריות', 'אותם נתונים + אותו קוד', 'אותן תוצאות', GIVEN),
            ('רובוסטיות', 'אותם נתונים, שיטה אחרת', 'אותה מסקנה', KEY),
            ('שכפול', 'נתונים חדשים', 'אותה מסקנה', AUX)]
    ax.text(0.5, 0.94, 'שלוש רמות שמבלבלים ביניהן', ha='center', fontsize=9.5, color=INK)
    for i, (n, w, res, c) in enumerate(rows):
        y = 0.7 - i * 0.22
        ax.text(0.05, y, n, fontsize=9, color=c, va='center')
        ax.text(0.28, y, w, fontsize=8.5, color=INK, va='center')
        ax.text(0.72, y, res, fontsize=8.5, color=GR, va='center')
    ax.text(0.5, -0.02, 'כשל בשחזוריות הוא כשל טכני — ואין לו שום הצדקה מדעית',
            ha='center', fontsize=8, color=GOAL)


@fig('I29-b')
def _():
    ax = canvas(6.6, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    _bx_iV(ax, 1.4, 2.9, 2.0, 0.7, 'דגימה 1', GIVEN, 8)
    _bx_iV(ax, 1.4, 1.9, 2.0, 0.7, 'דגימה 2', GIVEN, 8)
    _bx_iV(ax, 1.4, 0.9, 2.0, 0.7, 'דגימה 3', GIVEN, 8)
    for y in (2.9, 1.9, 0.9):
        _bx_iV(ax, 4.4, y, 2.2, 0.7, 'עיבוד', AUX, 8)
        ax.annotate('', xy=(3.2, y), xytext=(2.5, y),
                    arrowprops=dict(arrowstyle='->', color=GR, lw=1.2))
        ax.annotate('', xy=(6.3, y), xytext=(5.6, y),
                    arrowprops=dict(arrowstyle='->', color=GR, lw=1.2))
        _bx_iV(ax, 7.4, y, 1.9, 0.7, 'כימות', KEY, 8)
        ax.annotate('', xy=(9.0, 1.9), xytext=(8.4, y),
                    arrowprops=dict(arrowstyle='->', color=GR, lw=1.2))
    _bx_iV(ax, 9.9, 1.9, 1.6, 2.6, 'מיזוג\nוניתוח', GOAL, 8)
    ax.text(5.5, 0.2, 'המנהל יודע מה הושלם, מריץ במקביל, וממשיך מנקודת כשל',
            ha='center', fontsize=8.5, color=INK)


@fig('I29-c')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.06, 1)
    rows = [('גרסת כלי שונה', 'תוצאה שונה', GOAL),
            ('מהדורת גנום או אנוטציה', 'מקומות ושמות שונים', GOAL),
            ('זרע אקראי לא נקבע', 'קלסטרינג שונה בכל הרצה', KEY),
            ('עריכה ידנית בגיליון', 'אינה מתועדת ואינה חוזרת', GOAL),
            ('נתיבים מקומיים', 'לא רץ אצל אחרים', GR)]
    ax.text(0.5, 0.94, 'מה שובר שחזוריות', ha='center', fontsize=9.5, color=INK)
    for i, (a, b, c) in enumerate(rows):
        y = 0.75 - i * 0.165
        ax.text(0.05, y, a, fontsize=8.5, color=INK, va='center')
        ax.text(0.48, y, '→', fontsize=9, color=GR, va='center')
        ax.text(0.54, y, b, fontsize=8.5, color=c, va='center')


@fig('I29-e1')
def _():
    ax = canvas(6.4, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    _bx_iV(ax, 2.4, 2.4, 3.8, 0.8, 'סקריפט בלולאה', GR, 9)
    for i, s in enumerate(['נופל ומתחיל מחדש', 'רץ טורית', 'גרסאות לא מתועדות']):
        ax.text(2.4, 1.75 - i * 0.42, s, ha='center', fontsize=8.5, color=INK)
    _bx_iV(ax, 8.0, 2.4, 3.8, 0.8, 'מנהל זרימה', GIVEN, 9)
    for i, s in enumerate(['ממשיך מנקודת כשל', 'מקביליות אוטומטית', 'דוח גרסאות מלא']):
        ax.text(8.0, 1.75 - i * 0.42, s, ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.3, 'החזרתיות, לא הגודל, היא שמכתיבה את המעבר', ha='center',
            fontsize=8.5, color=GOAL)


@fig('I29-e2')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    layers = [('מכולה: מערכת + כלים בגרסאות קבועות', GIVEN, 2.9),
              ('מנהל זרימה: סדר, תלויות, מקביליות', AUX, 2.15),
              ('בקרת גרסאות: הקוד והקונפיגורציה', KEY, 1.4),
              ('מאגר ציבורי: הנתונים הגולמיים', GOAL, 0.65)]
    for lab, c, y in layers:
        _bx_iV(ax, 5.5, y, 8.6, 0.6, lab, c, 8.5)
    ax.text(5.5, 0.15, 'ארבע השכבות יחד — ואף אחת מהן אינה מספיקה לבדה',
            ha='center', fontsize=8, color=INK)


@fig('I29-y1')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    yrs = np.array([0, 2, 4, 6, 8, 10])
    avail = np.array([100, 78, 58, 42, 30, 20])
    ax.plot(yrs, avail, 'o-', color=GOAL, lw=2)
    ax.set_xlabel('שנים מאז הפרסום', fontsize=9)
    ax.set_ylabel('שיעור הנתונים שעדיין זמינים (%)', fontsize=9)
    ax.set_ylim(0, 105); ax.grid(alpha=0.25); ax.tick_params(labelsize=8)
    ax.set_title('"זמין לפי בקשה" אינו שיתוף', fontsize=9)


@fig('I29-y2')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.06, 1)
    rows = [('F', 'ניתן למצוא', 'מזהה קבוע ומטא-נתונים', GIVEN),
            ('A', 'נגיש', 'פרוטוקול פתוח; גם למוגבלים', AUX),
            ('I', 'בר-פעולה-הדדית', 'פורמטים ואוצר מילים תקניים', KEY),
            ('R', 'בר-שימוש-מחדש', 'רישיון, מקור ותיעוד', GOAL)]
    ax.text(0.5, 0.94, 'עקרונות FAIR', ha='center', fontsize=9.5, color=INK)
    for i, (l, n, d, c) in enumerate(rows):
        y = 0.73 - i * 0.19
        ax.text(0.06, y, l, fontsize=12, family='monospace', color=c, va='center')
        ax.text(0.15, y, n, fontsize=8.5, color=INK, va='center')
        ax.text(0.45, y, d, fontsize=8.5, color=GR, va='center')
    ax.text(0.5, -0.03, 'FAIR אינו "פתוח": נתון מוגבל יכול להיות FAIR לגמרי',
            ha='center', fontsize=8, color=GOAL)


@fig('I29-y3')
def _():
    ax = canvas(6.4, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    ax.text(2.8, 2.9, 'שחזוריות חישובית', ha='center', fontsize=9, color=GIVEN)
    for i, s in enumerate(['מבטיחה שהתוצאה תחזור', 'אינה מבטיחה שהיא נכונה']):
        ax.text(2.8, 2.3 - i * 0.45, s, ha='center', fontsize=8.5, color=INK)
    ax.text(8.2, 2.9, 'מה עוד נדרש', ha='center', fontsize=9, color=GOAL)
    for i, s in enumerate(['רישום מוקדם של תוכנית הניתוח', 'דיווח כל הניתוחים שנעשו']):
        ax.text(8.2, 2.3 - i * 0.45, s, ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 1.1, 'אפשר לשחזר במדויק ניתוח מוטעה', ha='center', fontsize=9, color=GOAL)
    ax.text(5.5, 0.5, 'וחופש הבחירה בניתוח שובר את תקפות המובהקות גם בצינור מתועד',
            ha='center', fontsize=8.5, color=INK)


@fig('I29-y4')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.06, 1)
    rows = [('גרסאות כלים', 'python 3.11.4, לא "python 3"', GIVEN),
            ('מהדורת ייחוס', 'GRCh38.p14, GENCODE v44', AUX),
            ('זרע אקראי', 'בכל מקום שיש בו אקראיות', KEY),
            ('קונפיגורציה', 'נפרדת מהקוד, בלי נתיבים', GR),
            ('נתוני בדיקה', 'מריצים את כל הצינור בדקות', GOAL)]
    ax.text(0.5, 0.94, 'מה מתעדים', ha='center', fontsize=9.5, color=INK)
    for i, (a, b, c) in enumerate(rows):
        y = 0.75 - i * 0.165
        ax.text(0.05, y, a, fontsize=8.5, color=c, va='center')
        ax.text(0.38, y, '→', fontsize=9, color=GR, va='center')
        ax.text(0.44, y, b, fontsize=8.5, color=INK, va='center')
