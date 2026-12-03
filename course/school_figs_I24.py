# Bioinformatics degree, unit 24: machine learning in biology
from matplotlib.patches import FancyBboxPatch as _Bx_iQ, Rectangle as _R_iQ


def _bx_iQ(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_iQ((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


@fig('I24-a')
def _():
    ax = canvas(6.4, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    _bx_iQ(ax, 2.8, 2.6, 4.2, 0.7, 'למידה מונחית', GIVEN, 9)
    for i, s in enumerate(['יש תוויות', 'סיווג או רגרסיה',
                           'ניבוי פתוגניות, אתרי שחבור']):
        ax.text(2.8, 1.95 - i * 0.45, s, ha='center', fontsize=8.5, color=INK)
    _bx_iQ(ax, 8.2, 2.6, 4.2, 0.7, 'למידה לא מונחית', KEY, 9)
    for i, s in enumerate(['אין תוויות', 'קלסטרינג והורדת ממדים',
                           'סוגי תאים, מבנה אוכלוסייה']):
        ax.text(8.2, 1.95 - i * 0.45, s, ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.35, 'בביולוגיה התוויות יקרות ונדירות — ולכן הרבה עבודה לא מונחית',
            ha='center', fontsize=8.5, color=GOAL)


@fig('I24-b')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    c = np.linspace(0.5, 10, 100)
    train = 0.42 * np.exp(-0.45 * c) + 0.02
    test = 0.42 * np.exp(-0.45 * c) + 0.02 + 0.012 * (c - 2.5) ** 2 * (c > 2.5)
    ax.plot(c, train, color=GIVEN, lw=2, label='שגיאה על נתוני האימון')
    ax.plot(c, test, color=GOAL, lw=2, label='שגיאה על נתונים חדשים')
    i = int(np.argmin(test))
    ax.axvline(c[i], color=GR, ls='--', lw=1.2)
    ax.text(c[i] + 0.2, 0.3, 'נקודת האיזון', fontsize=8, color=GR)
    ax.set_xlabel('מורכבות המודל', fontsize=9); ax.set_ylabel('שגיאה', fontsize=9)
    ax.legend(fontsize=8); ax.grid(alpha=0.25); ax.tick_params(labelsize=8)
    ax.set_xticks([])


@fig('I24-c')
def _():
    ax = canvas(6.4, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.4); ax.set_aspect('auto')
    for r in range(5):
        y = 2.9 - r * 0.45
        for c in range(5):
            x = 2.0 + c * 1.4
            test = (c == r)
            ax.add_patch(_R_iQ((x, y - 0.16), 1.3, 0.32,
                               fc=(GOAL if test else GIVEN), alpha=(0.55 if test else 0.2),
                               ec=(GOAL if test else GIVEN), lw=1.0))
        ax.text(1.4, y, f'סבב {r+1}', ha='right', fontsize=7.5, color=GR)
    ax.text(5.5, 0.6, 'כל חלק משמש פעם אחת כמערך בדיקה; התוצאה היא ממוצע',
            ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.15, 'הדגימות חייבות להיות בלתי תלויות — אחרת המדידה מנופחת',
            ha='center', fontsize=8, color=GOAL)


@fig('I24-e1')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.0, 2.7))
    fpr = np.linspace(0, 1, 200)
    for a_, lab, c in ((4.0, 'מודל טוב', AUX), (1.6, 'מודל בינוני', GIVEN)):
        a1.plot(fpr, 1 - (1 - fpr) ** a_, color=c, lw=2, label=lab)
    a1.plot(fpr, fpr, color=GR, ls='--', lw=1.2, label='מקרי')
    a1.set_xlabel('שיעור חיוביים כזב', fontsize=8.5)
    a1.set_ylabel('שיעור חיוביים אמת', fontsize=8.5)
    a1.legend(fontsize=7.5); a1.tick_params(labelsize=8); a1.grid(alpha=0.25)
    a1.set_title('עקומת ROC', fontsize=9)
    rec = np.linspace(0.02, 1, 200)
    a2.plot(rec, 0.9 * np.exp(-1.6 * rec) + 0.08, color=AUX, lw=2, label='מודל טוב')
    a2.axhline(0.05, color=GR, ls='--', lw=1.2, label='שיעור החיוביים בנתונים')
    a2.set_xlabel('רגישות', fontsize=8.5); a2.set_ylabel('דיוק', fontsize=8.5)
    a2.legend(fontsize=7.5); a2.tick_params(labelsize=8); a2.grid(alpha=0.25)
    a2.set_title('עקומת דיוק-רגישות', fontsize=9)


@fig('I24-e2')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.08, 1)
    ax.text(0.5, 0.94, '1,000 דגימות: 50 חולים, 950 בריאים', ha='center',
            fontsize=9.5, color=INK)
    rows = [('מודל שמנבא "בריא" תמיד', 'דיוק 95%', GOAL),
            ('אותו מודל', 'רגישות 0%', GOAL),
            ('AUC של ROC', 'נראה סביר למרות הכול', KEY),
            ('AUPRC', 'חושף את הבעיה', AUX)]
    for i, (a, b, c) in enumerate(rows):
        y = 0.72 - i * 0.18
        ax.text(0.06, y, a, fontsize=8.5, color=INK, va='center')
        ax.text(0.56, y, '→', fontsize=9, color=GR, va='center')
        ax.text(0.62, y, b, fontsize=8.5, color=c, va='center')
    ax.text(0.5, -0.04, 'בנתונים לא מאוזנים, "דיוק" הוא המדד הפחות אינפורמטיבי',
            ha='center', fontsize=8, color=GOAL)


@fig('I24-y1')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    ax.text(2.8, 3.3, 'שגוי', ha='center', fontsize=9, color=GOAL)
    for i, s in enumerate(['בחירת גנים על כל הנתונים', 'ואז אימות צולב עליהם',
                           'התוצאה: "מסווג" מנתונים אקראיים']):
        ax.text(2.8, 2.7 - i * 0.5, s, ha='center', fontsize=8.5, color=INK)
    ax.text(8.2, 3.3, 'נכון', ha='center', fontsize=9, color=AUX)
    for i, s in enumerate(['חלוקה לקיפולים תחילה', 'בחירת גנים בתוך כל קיפול',
                           'כל שלב שלומד — בתוך הצינור']):
        ax.text(8.2, 2.7 - i * 0.5, s, ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.7, 'דליפת נתונים אינה מקלקלת את המודל — היא מקלקלת את המדידה',
            ha='center', fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.2, 'ולכן הביצועים נראים מצוינים עד שמגיעים לנתונים אמיתיים',
            ha='center', fontsize=8, color=INK)


@fig('I24-y2')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    n = np.array([20, 50, 100, 300, 1000])
    p = 20000
    auc_naive = np.array([0.98, 0.95, 0.92, 0.88, 0.86])
    auc_real = np.array([0.58, 0.63, 0.70, 0.78, 0.84])
    ax.plot(n, auc_naive, 'o-', color=GOAL, lw=2, label='עם דליפה')
    ax.plot(n, auc_real, 's-', color=AUX, lw=2, label='אימות נכון')
    ax.set_xscale('log')
    ax.set_xlabel('מספר הדגימות (מול 20,000 גנים)', fontsize=9)
    ax.set_ylabel('AUC מדווח', fontsize=9)
    ax.legend(fontsize=8); ax.grid(alpha=0.25, which='both'); ax.tick_params(labelsize=8)
    ax.set_ylim(0.5, 1.02)


@fig('I24-y3')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.06, 1)
    rows = [('רגרסיה לוגיסטית', 'נמוכה', 'גבוהה מאוד', AUX),
            ('יער אקראי', 'בינונית', 'בינונית', GIVEN),
            ('הגברת גרדיאנט', 'גבוהה', 'בינונית', KEY),
            ('רשת עמוקה', 'גבוהה מאוד', 'נמוכה', GOAL)]
    ax.text(0.04, 0.93, 'מודל', fontsize=8, color=GR)
    ax.text(0.40, 0.93, 'יכולת', fontsize=8, color=GR)
    ax.text(0.65, 0.93, 'פרשנות', fontsize=8, color=GR)
    for i, (n, cap, interp, c) in enumerate(rows):
        y = 0.73 - i * 0.2
        ax.text(0.04, y, n, fontsize=8.5, color=c, va='center')
        ax.text(0.40, y, cap, fontsize=8.5, color=INK, va='center')
        ax.text(0.65, y, interp, fontsize=8.5, color=INK, va='center')
    ax.text(0.5, -0.03, 'בשאלות קליניות, פרשנות אינה מותרות', ha='center',
            fontsize=8, color=GOAL)


@fig('I24-y4')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    x = np.linspace(-4, 8, 400)
    tr = np.exp(-((x - 0.5) / 1.1) ** 2)
    te = np.exp(-((x - 3.4) / 1.3) ** 2)
    ax.plot(x, tr, color=GIVEN, lw=2, label='נתוני האימון')
    ax.plot(x, te, color=GOAL, lw=2, label='נתוני המעבדה החדשה')
    ax.fill_between(x, 0, np.minimum(tr, te), color=AUX, alpha=0.25)
    ax.set_xlabel('מרחב התכונות', fontsize=9); ax.set_ylabel('צפיפות', fontsize=9)
    ax.set_yticks([]); ax.legend(fontsize=8); ax.grid(alpha=0.2); ax.tick_params(labelsize=8)
    ax.set_title('הסחת התפלגות: המודל נשאל על מה שלא ראה', fontsize=9)
