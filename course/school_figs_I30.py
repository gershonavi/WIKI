# Bioinformatics degree, unit 30: ethics, privacy and regulation
from matplotlib.patches import FancyBboxPatch as _Bx_iW, Circle as _C_iW


def _bx_iW(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_iW((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


@fig('I30-a')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.06, 1)
    rows = [('מזהה ייחודי ובלתי מתחלף', 'אי אפשר "להחליף" גנום שדלף', GOAL),
            ('מידע על קרובים', 'הסכמה אישית אינה מכסה אותם', GOAL),
            ('מידע עתידי', 'נטיות שטרם התפרצו', KEY),
            ('משמעות מתפתחת', 'וריאנט ניטרלי היום, משמעותי מחר', KEY)]
    ax.text(0.5, 0.94, 'ארבע תכונות שאין לשום נתון אישי אחר', ha='center',
            fontsize=9.5, color=INK)
    for i, (a, b, c) in enumerate(rows):
        y = 0.73 - i * 0.19
        ax.text(0.05, y, a, fontsize=8.5, color=c, va='center')
        ax.text(0.48, y, '→', fontsize=9, color=GR, va='center')
        ax.text(0.54, y, b, fontsize=8.5, color=INK, va='center')


@fig('I30-b')
def _():
    ax = canvas(6.6, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    _bx_iW(ax, 1.8, 2.7, 2.8, 0.8, 'גנום "אנונימי"', GR, 8.5)
    _bx_iW(ax, 5.5, 2.7, 3.0, 0.8, 'מאגר גנאלוגיה\nפתוח', KEY, 8)
    _bx_iW(ax, 9.2, 2.7, 2.8, 0.8, 'שם משפחה', GOAL, 8.5)
    for a, b in ((3.3, 3.9), (7.1, 7.7)):
        ax.annotate('', xy=(b, 2.7), xytext=(a, 2.7),
                    arrowprops=dict(arrowstyle='->', color=GR, lw=1.3))
    ax.text(5.5, 1.75, 'ובצירוף גיל ומדינה — זיהוי מלא', ha='center',
            fontsize=9, color=GOAL)
    ax.text(5.5, 1.15, 'ומספיקות כמה עשרות וריאנטים כדי לזהות אדם באופן ייחודי',
            ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.55, 'לכן הסרת שם ומזהים אינה הופכת גנום לאנונימי', ha='center',
            fontsize=8.5, color=GOAL)


@fig('I30-c')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.06, 1)
    rows = [('גישה מבוקרת', 'ועדה מאשרת כל בקשה', GIVEN),
            ('העברת הניתוח לנתונים', 'הקוד נוסע, הנתונים נשארים', AUX),
            ('חישוב מאובטח', 'הצפנה הומומורפית, MPC', KEY),
            ('פרטיות דיפרנציאלית', 'רעש מכויל לתוצאות מצרפיות', GOAL),
            ('רגולציה', 'GINA, GDPR, חוק מידע גנטי', GR)]
    ax.text(0.5, 0.94, 'דרכי הגנה', ha='center', fontsize=9.5, color=INK)
    for i, (a, b, c) in enumerate(rows):
        y = 0.75 - i * 0.165
        ax.text(0.05, y, a, fontsize=8.5, color=c, va='center')
        ax.text(0.45, y, '→', fontsize=9, color=GR, va='center')
        ax.text(0.51, y, b, fontsize=8.5, color=INK, va='center')


@fig('I30-e1')
def _():
    ax = canvas(6.4, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    ax.add_patch(_C_iW((2.6, 2.0), 0.4, fc=GOAL, alpha=0.6, ec=GOAL, lw=1.2))
    ax.text(2.6, 2.0, 'את', ha='center', va='center', fontsize=8, color=INK)
    rel = [(1.3, 1.1), (2.6, 0.9), (3.9, 1.1), (1.5, 2.9), (3.7, 2.9)]
    for x, y in rel:
        ax.add_patch(_C_iW((x, y), 0.3, fc=KEY, alpha=0.35, ec=KEY, lw=1.0))
        ax.plot([2.6, x], [2.0, y], color=GR, lw=0.9)
    ax.text(2.6, 0.25, 'הורים, אחים, ילדים', ha='center', fontsize=8, color=KEY)
    ax.text(7.8, 2.4, 'בדיקה גנטית שלך חושפת מידע', ha='center', fontsize=8.5, color=INK)
    ax.text(7.8, 1.9, 'על קרובים שלא נתנו הסכמה', ha='center', fontsize=8.5, color=GOAL)
    ax.text(7.8, 1.2, 'ולכן ההסכמה אינה אישית לחלוטין', ha='center', fontsize=8.5, color=INK)


@fig('I30-e2')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    eps = np.array([0.1, 0.5, 1, 2, 5, 10])
    priv = 1 / eps
    util = 1 - np.exp(-eps / 2.5)
    ax.plot(eps, priv / priv.max(), 'o-', color=GOAL, lw=2, label='רמת ההגנה')
    ax.plot(eps, util, 's-', color=AUX, lw=2, label='דיוק התוצאה')
    ax.set_xscale('log')
    ax.set_xlabel('פרמטר הפרטיות ε', fontsize=9)
    ax.set_ylabel('יחסי', fontsize=9)
    ax.legend(fontsize=8); ax.grid(alpha=0.25, which='both'); ax.tick_params(labelsize=8)


@fig('I30-y1')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.06, 1)
    rows = [('GINA (ארה״ב)', 'ביטוח בריאות ותעסוקה', 'לא: ביטוח חיים', GIVEN),
            ('GDPR (אירופה)', 'נתון גנטי = קטגוריה מיוחדת', 'הגנה מוגברת', AUX),
            ('בריטניה', 'הסכם וולונטרי עם מבטחים', 'לא חקיקה', KEY),
            ('ישראל', 'חוק מידע גנטי, התשס״א-2000', 'הסכמה והעברת מידע', GOAL)]
    ax.text(0.5, 0.94, 'רגולציה', ha='center', fontsize=9.5, color=INK)
    for i, (a, b, c, col) in enumerate(rows):
        y = 0.73 - i * 0.19
        ax.text(0.04, y, a, fontsize=8.5, color=col, va='center')
        ax.text(0.33, y, b, fontsize=8.5, color=INK, va='center')
        ax.text(0.73, y, c, fontsize=8.5, color=GR, va='center')


@fig('I30-y2')
def _():
    ax = canvas(6.4, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    ax.text(2.8, 2.9, 'הסכמה צרה', ha='center', fontsize=9, color=GOAL)
    for i, s in enumerate(['למחקר אחד בלבד', 'הנתונים נעולים לשימוש נוסף']):
        ax.text(2.8, 2.3 - i * 0.45, s, ha='center', fontsize=8.5, color=INK)
    ax.text(8.2, 2.9, 'הסכמה רחבה', ha='center', fontsize=9, color=AUX)
    for i, s in enumerate(['שימוש מחקרי עתידי', 'דורשת אמון ופיקוח ועדה']):
        ax.text(8.2, 2.3 - i * 0.45, s, ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 1.1, 'הסכמה דינמית: אפשרות לעדכן את ההסכמה לאורך הזמן',
            ha='center', fontsize=8.5, color=KEY)
    ax.text(5.5, 0.5, 'והשאלה אינה רק משפטית — היא שאלה של אמון', ha='center',
            fontsize=8.5, color=INK)


@fig('I30-y3')
def _():
    ax = canvas(6.6, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    items = [('ייצוג במחקר', GIVEN, 1.8), ('ריבונות נתונים', KEY, 4.4),
             ('שקיפות אלגוריתמית', AUX, 7.0), ('החזרת ממצאים', GOAL, 9.4)]
    for lab, c, x in items:
        _bx_iW(ax, x, 2.2, 2.2, 0.8, lab, c, 8.5)
    ax.text(5.5, 1.2, 'ארבע סוגיות שמלוות כל פרויקט גנומי גדול', ha='center',
            fontsize=8.5, color=INK)
    ax.text(5.5, 0.6, 'והן אינן נספח לעבודה הטכנית אלא חלק ממנה', ha='center',
            fontsize=8.5, color=GOAL)
