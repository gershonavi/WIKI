# Bioinformatics degree, unit 17: read mapping
from matplotlib.patches import FancyBboxPatch as _Bx_iH, FancyArrowPatch as _Ar_iH, Rectangle as _R_iH


def _bx_iH(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_iH((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


def _ar_iH(ax, p, q, c=GR, lw=1.3, ls='-'):
    ax.add_patch(_Ar_iH(p, q, arrowstyle='-|>', mutation_scale=10, color=c, lw=lw,
                        linestyle=ls, shrinkA=3, shrinkB=3))


@fig('I17-a')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    ax.text(2.8, 3.3, 'הרכבה', ha='center', fontsize=9, color=GOAL)
    ax.text(8.2, 3.3, 'מיפוי לייחוס', ha='center', fontsize=9, color=GIVEN)
    for i, y in enumerate((2.6, 2.25, 1.9)):
        ax.add_patch(_R_iH((1.2 + i * 0.7, y), 1.8, 0.24, fc=GR, alpha=0.4, ec=GR, lw=0.9))
    ax.text(2.8, 1.35, 'מרכיבים את הפאזל בלי תמונה', ha='center', fontsize=8, color=INK)
    ax.add_patch(_R_iH((6.2, 2.7), 4.2, 0.3, fc=GIVEN, alpha=0.3, ec=GIVEN, lw=1.1))
    for i, (x, y) in enumerate(((6.5, 2.3), (7.6, 2.3), (8.8, 2.3), (7.1, 1.95), (9.3, 1.95))):
        ax.add_patch(_R_iH((x, y), 0.9, 0.22, fc=GOAL, alpha=0.45, ec=GOAL, lw=0.9))
    ax.text(8.2, 1.35, 'ממקמים כל חלק על התמונה הידועה', ha='center', fontsize=8, color=INK)
    ax.text(5.5, 0.7, 'מיפוי פשוט בהרבה — אבל מה שאינו בייחוס לא יתגלה',
            ha='center', fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.2, 'זו הטיית הייחוס, והיא חוזרת בכל ניתוח שמבוסס עליו',
            ha='center', fontsize=8, color=INK)


@fig('I17-b')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.8))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.08, 1)
    ax.text(0.5, 0.94, 'חיפוש אחורה באינדקס FM', ha='center', fontsize=9.5, color=INK)
    rows = [('התבנית', 'ANA', GR), ('שלב 1 — A', 'טווח של 3 שורות', GIVEN),
            ('שלב 2 — NA', 'טווח של 2 שורות', KEY),
            ('שלב 3 — ANA', 'טווח של 2 שורות', GOAL)]
    for i, (a, b, c) in enumerate(rows):
        y = 0.72 - i * 0.18
        ax.text(0.08, y, a, fontsize=9, color=c, va='center')
        ax.text(0.45, y, b, fontsize=9, color=INK, va='center')
    ax.text(0.5, -0.03, 'גודל הטווח בסוף = מספר ההופעות; הזמן תלוי רק באורך התבנית',
            ha='center', fontsize=8.5, color=GOAL)


@fig('I17-c')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    ax.plot([0.6, 10.4], [2.7, 2.7], color=GR, lw=1.1)
    for x in (2.0, 5.2, 8.0):
        ax.add_patch(_R_iH((x, 2.53), 1.3, 0.34, fc=GOAL, alpha=0.4, ec=GOAL, lw=1.0))
    ax.text(5.5, 3.25, 'שלושה עותקים כמעט זהים', ha='center', fontsize=8.5, color=INK)
    ax.add_patch(_R_iH((4.9, 1.75), 0.9, 0.26, fc=GIVEN, alpha=0.6, ec=GIVEN, lw=1.0))
    for x in (2.1, 8.1):
        ax.plot([5.3, x + 0.45], [1.75, 2.4], color=GR, lw=0.9, ls=':')
    ax.text(5.5, 1.25, 'הקריאה מתאימה באותה מידה לשלושה מקומות → MAPQ = 0',
            ha='center', fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.7, 'סינון לפי MAPQ הוא תקני — ומעלים אזורים חזרתיים מהניתוח',
            ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.2, 'וזו החלטה מדעית, לא פרט טכני', ha='center', fontsize=8, color=AUX)


@fig('I17-e1')
def _():
    ax = canvas(6.6, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    steps = [('זרע מדויק\nבאינדקס FM', GIVEN), ('הרחבה\nבתכנון דינמי', KEY),
             ('בחירת\nהיישור הטוב', AUX), ('MAPQ\nופלט SAM', GOAL)]
    for i, (lab, c) in enumerate(steps):
        _bx_iH(ax, 1.5 + i * 2.7, 2.4, 2.2, 1.0, lab, c, 8)
        if i:
            _ar_iH(ax, (0.4 + i * 2.7, 2.4), (0.6 + i * 2.7, 2.4))
    ax.text(5.5, 1.2, 'האינדקס מוצא התאמות מדויקות; התכנון הדינמי מטפל בשגיאות ובאינדלים',
            ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.6, 'כך גנום האדם נכנס בכ-3 ג״ב ומיפוי רץ על מחשב רגיל',
            ha='center', fontsize=8.5, color=GOAL)


@fig('I17-e2')
def _():
    ax = canvas(6.6, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    ax.plot([0.6, 10.4], [2.7, 2.7], color=GR, lw=1.1)
    for x, w in ((1.4, 1.6), (5.0, 1.4), (8.4, 1.6)):
        ax.add_patch(_R_iH((x, 2.53), w, 0.34, fc=GIVEN, alpha=0.4, ec=GIVEN, lw=1.0))
    ax.text(5.5, 3.25, 'גנום: אקסונים ואינטרונים', ha='center', fontsize=8.5, color=INK)
    ax.plot([2.3, 2.9], [1.9, 1.9], color=GOAL, lw=5, solid_capstyle='butt')
    ax.plot([5.2, 5.8], [1.9, 1.9], color=GOAL, lw=5, solid_capstyle='butt')
    ax.plot([2.9, 5.2], [1.9, 1.9], color=GOAL, lw=1.0, ls='--')
    ax.text(4.05, 1.5, 'קריאת RNA אחת', ha='center', fontsize=8, color=GOAL)
    ax.text(5.5, 0.95, 'הקריאה אינה מתיישרת רצוף — חלקיה מרוחקים אלפי בסיסים',
            ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.4, 'לכן נדרש מיישר מפוצל (STAR, HISAT2); מיישר גנומי רגיל יקטע אותה',
            ha='center', fontsize=8.5, color=GOAL)


@fig('I17-y1')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    kinds = ['התאמה לייחוס', 'אלל חלופי', 'אינדל 5 בסיסים', 'אינדל 50 בסיסים']
    rate = [0.99, 0.96, 0.88, 0.52]
    ax.barh(kinds, rate, color=[AUX, GIVEN, KEY, GOAL], alpha=0.85)
    for i, v in enumerate(rate):
        ax.text(v + 0.012, i, f'{v:.0%}', va='center', fontsize=8.5, color=INK)
    ax.set_xlim(0, 1.12); ax.set_xlabel('שיעור קריאות שמופו בהצלחה', fontsize=9)
    ax.tick_params(labelsize=8.5); ax.grid(alpha=0.2, axis='x')
    ax.set_title('ככל שהקריאה רחוקה מהייחוס, כך היא נעלמת', fontsize=9)


@fig('I17-y2')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.06, 1)
    rows = [('100M', 'יישור רצוף בן 100 בסיסים', GIVEN),
            ('30S70M', '30 בסיסים לא יושרו — אולי נקודת שבר', GOAL),
            ('50M200N50M', 'חצה אינטרון — קריאת RNA', KEY),
            ('40M2D60M', 'מחיקה של שני בסיסים', AUX)]
    ax.text(0.5, 0.94, 'קריאת מחרוזת CIGAR', ha='center', fontsize=9.5, color=INK)
    for i, (c, d, col) in enumerate(rows):
        y = 0.73 - i * 0.2
        ax.text(0.06, y, c, fontsize=10, family='monospace', color=col, va='center')
        ax.text(0.34, y, d, fontsize=8.5, color=INK, va='center')
    ax.text(0.5, -0.03, 'שימו לב: M אינו מבדיל בין התאמה לאי-התאמה', ha='center',
            fontsize=8, color=GOAL)


@fig('I17-y3')
def _():
    ax = canvas(6.6, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.0); ax.set_aspect('auto')
    steps = ['מיפוי', 'מיון', 'סימון\nכפילויות', 'אינדוקס', 'כיול\nציונים']
    cs = [GIVEN, GR, GOAL, GR, KEY]
    for i, (s, c) in enumerate(zip(steps, cs)):
        _bx_iH(ax, 1.1 + i * 2.2, 2.0, 1.8, 0.9, s, c, 8)
        if i:
            _ar_iH(ax, (0.15 + i * 2.2, 2.0), (0.3 + i * 2.2, 2.0))
    ax.text(5.5, 1.0, 'הפלט: BAM ממוין ומאונדקס — הקלט של כל ניתוח שבא אחריו',
            ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.45, 'האינדקס (.bai) הוא שמאפשר לשלוף אזור בלי לקרוא את כל הקובץ',
            ha='center', fontsize=8, color=AUX)
