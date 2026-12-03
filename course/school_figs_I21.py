# Bioinformatics degree, unit 21: protein structure prediction
from matplotlib.patches import FancyBboxPatch as _Bx_iM, FancyArrowPatch as _Ar_iM, Rectangle as _R_iM, Circle as _C_iM


def _bx_iM(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_iM((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


def _ar_iM(ax, p, q, c=GR, lw=1.3, ls='-'):
    ax.add_patch(_Ar_iM(p, q, arrowstyle='-|>', mutation_scale=10, color=c, lw=lw,
                        linestyle=ls, shrinkA=3, shrinkB=3))


@fig('I21-a')
def _():
    ax = canvas(6.6, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    for i, ch in enumerate('MKTAYIAKQR'):
        ax.text(0.9 + i * 0.3, 2.9, ch, ha='center', fontsize=8.5,
                family='monospace', color=INK)
    ax.text(2.2, 2.35, 'ראשוני: הרצף', ha='center', fontsize=8, color=GIVEN)
    th = np.linspace(0, 4 * np.pi, 120)
    ax.plot(5.0 + 0.22 * np.cos(th), 2.35 + th / 12, color=AUX, lw=2)
    xs = np.linspace(6.0, 7.2, 40)
    ax.plot(xs, 2.6 + 0.12 * np.sign(np.sin((xs - 6.0) * 12)), color=KEY, lw=2)
    ax.text(5.0, 1.75, 'משני: סליל וגדיל', ha='center', fontsize=8, color=AUX)
    th2 = np.linspace(0, 2 * np.pi, 200)
    ax.plot(9.3 + 0.7 * np.cos(th2) + 0.2 * np.cos(3 * th2),
            2.55 + 0.5 * np.sin(th2) + 0.2 * np.sin(2 * th2), color=GOAL, lw=2)
    ax.text(9.3, 1.75, 'שלישוני: הקיפול', ha='center', fontsize=8, color=GOAL)
    ax.text(5.5, 1.1, 'הרצף קובע את הקיפול, והקיפול קובע את התפקוד', ha='center',
            fontsize=8.5, color=INK)
    ax.text(5.5, 0.55, 'ולכן ניבוי המבנה הוא הגשר בין רצף לתפקוד', ha='center',
            fontsize=8.5, color=GOAL)


@fig('I21-b')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.08, 1)
    rows = [('מודלינג בהומולוגיה', 'תבנית בעלת מבנה ידוע', 'מעל 30% זהות', GIVEN),
            ('זיהוי קיפול', 'השחלה לקיפולים ידועים', 'זהות נמוכה', KEY),
            ('ab initio', 'מזעור אנרגיה בלי תבנית', 'חלבונים קטנים', GR),
            ('מגעים מזווגים', 'יישור עמוק', 'דרושות אלפי שורות', AUX),
            ('AlphaFold', 'למידה עמוקה + יישור', 'כמעט תמיד', GOAL)]
    ax.text(0.04, 0.93, 'שיטה', fontsize=8, color=GR)
    ax.text(0.34, 0.93, 'על מה נשענת', fontsize=8, color=GR)
    ax.text(0.70, 0.93, 'מתי עובדת', fontsize=8, color=GR)
    for i, (n, b, w, c) in enumerate(rows):
        y = 0.75 - i * 0.165
        ax.text(0.04, y, n, fontsize=8.5, color=c, va='center',
                **({'family': 'monospace'} if n.isascii() else {}))
        ax.text(0.34, y, b, fontsize=8.5, color=INK, va='center')
        ax.text(0.70, y, w, fontsize=8.5, color=INK, va='center')


@fig('I21-c')
def _():
    ax = canvas(6.6, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.8); ax.set_aspect('auto')
    rows = ['ARKLDEWF', 'AKKLDEWF', 'ARRLDEWF', 'AKRLDEWF']
    for r, s in enumerate(rows):
        for c, ch in enumerate(s):
            col = GOAL if c in (1, 2) else INK
            ax.text(1.4 + c * 0.42, 3.2 - r * 0.42, ch, ha='center', fontsize=10,
                    family='monospace', color=col)
    ax.add_patch(_R_iM((1.4 + 1 * 0.42 - 0.22, 1.35), 0.88, 2.2,
                       fc=GOAL, alpha=0.12, ec=GOAL, lw=1.0))
    ax.text(2.6, 1.05, 'שני אתרים שמשתנים יחד', ha='center', fontsize=8, color=GOAL)
    ax.add_patch(_C_iM((7.6, 2.5), 1.0, fc=GR, alpha=0.1, ec=GR, lw=1.2))
    ax.add_patch(_C_iM((7.15, 2.75), 0.17, fc=GOAL, alpha=0.7, ec=GOAL, lw=1.0))
    ax.add_patch(_C_iM((8.05, 2.3), 0.17, fc=GOAL, alpha=0.7, ec=GOAL, lw=1.0))
    ax.plot([7.15, 8.05], [2.75, 2.3], color=GOAL, lw=1.6, ls='--')
    ax.text(7.6, 1.2, 'במבנה הם במגע', ha='center', fontsize=8, color=GOAL)
    ax.text(5.5, 0.5, 'שינוי בשייר אחד "מפוצה" בשני — ולכן השימור המשותף מגלה מגע',
            ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.1, 'זה הרעיון שאפשר את הפריצה בניבוי מבנה', ha='center',
            fontsize=8, color=GOAL)


@fig('I21-e1')
def _():
    ax = canvas(6.6, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.0); ax.set_aspect('auto')
    steps = ['רצף', 'חיפוש\nיישור עמוק', 'ייצוג זוגות\nשיירים', 'מודול\nמבני', 'מבנה\n+ pLDDT']
    cs = [GR, GIVEN, KEY, AUX, GOAL]
    for i, (s, c) in enumerate(zip(steps, cs)):
        _bx_iM(ax, 1.1 + i * 2.2, 2.0, 1.85, 0.95, s, c, 7.5)
        if i:
            _ar_iM(ax, (0.2 + i * 2.2, 2.0), (0.3 + i * 2.2, 2.0))
    ax.text(5.5, 0.85, 'היישור העמוק הוא הקלט הקריטי — בלעדיו הדיוק צונח',
            ha='center', fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.35, 'ולכן חלבוני יתום ורצפים מתוכננים נותרים קשים', ha='center',
            fontsize=8, color=INK)


@fig('I21-e2')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    x = np.arange(1, 201)
    pl = 95 - 45 * np.exp(-((x - 100) / 60) ** 2) * 0 + 0
    pl = np.where((x > 60) & (x < 95), 45 + 10 * np.sin(x / 4.0), 92 - 3 * np.cos(x / 9.0))
    ax.plot(x, pl, color=GIVEN, lw=1.8)
    ax.axhspan(90, 100, color=AUX, alpha=0.12)
    ax.axhspan(70, 90, color=KEY, alpha=0.1)
    ax.axhspan(0, 70, color=GOAL, alpha=0.1)
    ax.text(5, 95, 'מאוד אמין', fontsize=8, color=AUX)
    ax.text(5, 78, 'אמין', fontsize=8, color=KEY)
    ax.text(120, 25, 'נמוך — לעתים אזור בלתי מסודר', fontsize=8, color=GOAL)
    ax.set_xlabel('מקום בשרשרת', fontsize=9); ax.set_ylabel('pLDDT', fontsize=9)
    ax.set_ylim(0, 105); ax.grid(alpha=0.2); ax.tick_params(labelsize=8)


@fig('I21-y1')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.06, 1)
    rows = [('RMSD', 'מרחק ממוצע אחרי הצבה', 'תלוי בגודל, רגיש לחריגים', GOAL),
            ('GDT_TS', 'אחוז שיירים בתוך ספים', 'המדד הרשמי ב-CASP', GIVEN),
            ('TM-score', 'מנורמל לאורך', 'מעל 0.5 = אותו קיפול', AUX),
            ('lDDT / pLDDT', 'שימור מרחקים מקומי', 'גם מדד ביטחון', KEY)]
    ax.text(0.5, 0.94, 'ארבעה מדדי השוואת מבנים', ha='center', fontsize=9.5, color=INK)
    for i, (n, w, note, c) in enumerate(rows):
        y = 0.73 - i * 0.2
        ax.text(0.04, y, n, fontsize=8.5, family='monospace', color=c, va='center')
        ax.text(0.28, y, w, fontsize=8.5, color=INK, va='center')
        ax.text(0.62, y, note, fontsize=8.5, color=GR, va='center')


@fig('I21-y2')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    yr = np.array([1994, 1998, 2002, 2006, 2010, 2014, 2016, 2018, 2020, 2022])
    gdt = np.array([22, 28, 32, 36, 38, 40, 42, 58, 87, 88])
    ax.plot(yr, gdt, 'o-', color=GIVEN, lw=2)
    ax.annotate('AlphaFold2', xy=(2020, 87), xytext=(2006, 72),
                arrowprops=dict(arrowstyle='->', color=GOAL, lw=1.3), fontsize=9, color=GOAL)
    ax.set_xlabel('שנת CASP', fontsize=9); ax.set_ylabel('GDT_TS במטרות הקשות', fontsize=9)
    ax.grid(alpha=0.25); ax.tick_params(labelsize=8); ax.set_ylim(0, 100)


@fig('I21-y3')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    ax.text(2.8, 3.3, 'נפתר במידה רבה', ha='center', fontsize=9, color=AUX)
    for i, s in enumerate(['קיפול של חלבון בודד', 'מבנה משני', 'מתחמים פשוטים']):
        ax.text(2.8, 2.7 - i * 0.5, s, ha='center', fontsize=8.5, color=INK)
    ax.text(8.2, 3.3, 'עדיין פתוח', ha='center', fontsize=9, color=GOAL)
    for i, s in enumerate(['חלבונים בלתי מסודרים', 'שינוי קונפורמציה בזמן',
                           'השפעת מוטציה על יציבות']):
        ax.text(8.2, 2.7 - i * 0.5, s, ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.7, 'תחזית אחת היא תצלום בודד — והחלבון בתא נע', ha='center',
            fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.2, 'ולכן דינמיקה מולקולרית וניסוי לא התייתרו', ha='center',
            fontsize=8, color=INK)


@fig('I21-y4')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    ident = np.linspace(5, 80, 200)
    acc = 1 / (1 + np.exp(-(ident - 28) / 5.0))
    ax.plot(ident, acc, color=GIVEN, lw=2.2)
    ax.axvspan(20, 30, color=GOAL, alpha=0.14)
    ax.text(25, 0.12, 'אזור הדמדומים', ha='center', fontsize=8.5, color=GOAL)
    ax.axvline(30, color=GR, ls='--', lw=1.2)
    ax.set_xlabel('אחוז זהות בין המטרה לתבנית', fontsize=9)
    ax.set_ylabel('אמינות המודל', fontsize=9)
    ax.set_yticks([]); ax.grid(alpha=0.2); ax.tick_params(labelsize=8)
    ax.set_title('מתחת ל-30% היישור עצמו נשבר, ואיתו המודל', fontsize=9)
