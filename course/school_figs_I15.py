# Bioinformatics degree, unit 15: next-generation sequencing
from matplotlib.patches import FancyBboxPatch as _Bx_iF, FancyArrowPatch as _Ar_iF, Rectangle as _R_iF, Circle as _C_iF


def _bx_iF(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_iF((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


def _ar_iF(ax, p, q, c=GR, lw=1.3, ls='-'):
    ax.add_patch(_Ar_iF(p, q, arrowstyle='-|>', mutation_scale=10, color=c, lw=lw,
                        linestyle=ls, shrinkA=3, shrinkB=3))


@fig('I15-a')
def _():
    ax = canvas(6.6, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    steps = ['קיטוע\nוחיבור מתאמים', 'יצירת\nאשכולות', 'הוספת בסיס\nמסומן', 'צילום', 'הסרת הסימון']
    cs = [GIVEN, AUX, KEY, GOAL, GR]
    for i, (s, c) in enumerate(zip(steps, cs)):
        _bx_iF(ax, 1.1 + i * 2.2, 2.2, 1.9, 0.95, s, c, 7.5)
        if i:
            _ar_iF(ax, (0.2 + i * 2.2, 2.2), (0.3 + i * 2.2, 2.2))
    _ar_iF(ax, (9.2, 1.6), (5.5, 1.6), KEY, 1.3, '--')
    ax.text(7.3, 1.25, 'חוזר, בסיס אחד למחזור', ha='center', fontsize=8, color=KEY)
    ax.text(5.5, 0.45, 'מיליוני אשכולות נקראים במקביל — וזה כל החידוש', ha='center',
            fontsize=8.5, color=GOAL)


@fig('I15-b')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    names = ['סנגר', 'איליומינה', 'PacBio HiFi', 'Nanopore']
    ln = [800, 150, 20000, 100000]
    acc = [99.99, 99.9, 99.9, 97.0]
    ax.scatter(ln, acc, s=90, color=[GR, GIVEN, AUX, KEY], zorder=3)
    for n, l, a in zip(names, ln, acc):
        ax.annotate(n, (l, a), xytext=(6, 6), textcoords='offset points', fontsize=8.5, color=INK)
    ax.set_xscale('log'); ax.set_xlabel('אורך קריאה (בסיסים)', fontsize=9)
    ax.set_ylabel('דיוק לבסיס (%)', fontsize=9)
    ax.set_ylim(95, 100.3); ax.grid(alpha=0.25, which='both'); ax.tick_params(labelsize=8)


@fig('I15-c')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    pos = np.arange(1, 151)
    q = 38 - 0.0006 * pos ** 2 - 0.02 * pos
    ax.plot(pos, q, color=GIVEN, lw=2)
    ax.fill_between(pos, q - 3, q + 2, color=GIVEN, alpha=0.18)
    ax.axhline(30, color=AUX, ls='--', lw=1.2); ax.axhline(20, color=GOAL, ls='--', lw=1.2)
    ax.text(5, 31, 'Q30', fontsize=8, color=AUX); ax.text(5, 21, 'Q20', fontsize=8, color=GOAL)
    ax.set_xlabel('מקום בקריאה', fontsize=9); ax.set_ylabel('ציון פרד', fontsize=9)
    ax.set_ylim(0, 42); ax.grid(alpha=0.25); ax.tick_params(labelsize=8)


@fig('I15-e1')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    Q = np.arange(0, 45)
    P = 10.0 ** (-Q / 10.0)
    ax.semilogy(Q, P, color=GIVEN, lw=2)
    for q, lab in ((10, 'Q10'), (20, 'Q20'), (30, 'Q30'), (40, 'Q40')):
        ax.scatter([q], [10.0 ** (-q / 10)], color=GOAL, zorder=4, s=35)
        ax.annotate(lab, (q, 10.0 ** (-q / 10)), xytext=(4, 6), textcoords='offset points',
                    fontsize=8, color=GOAL)
    ax.set_xlabel('ציון פרד', fontsize=9); ax.set_ylabel('הסתברות לשגיאה', fontsize=9)
    ax.grid(alpha=0.25, which='both'); ax.tick_params(labelsize=8)


@fig('I15-e2')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    cov = np.arange(1, 41)
    miss = np.exp(-cov) * 3.1e9
    ax.semilogy(cov, miss, color=GOAL, lw=2)
    ax.axvline(30, color=GR, ls='--', lw=1.2)
    ax.text(30.4, 1e6, 'התקן: 30×', fontsize=8, color=GR)
    ax.set_xlabel('עומק כיסוי ממוצע', fontsize=9)
    ax.set_ylabel('בסיסים ללא כיסוי (מודל פואסון)', fontsize=9)
    ax.grid(alpha=0.25, which='both'); ax.tick_params(labelsize=8); ax.set_ylim(1e-6, 1e10)


@fig('I15-y1')
def _():
    ax = canvas(6.4, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    ax.plot([0.6, 10.4], [2.4, 2.4], color=GR, lw=1.1)
    ax.add_patch(_R_iF((2.0, 2.25), 1.0, 0.3, fc=GIVEN, alpha=0.6, ec=GIVEN, lw=1.0))
    ax.add_patch(_R_iF((6.4, 2.25), 1.0, 0.3, fc=GIVEN, alpha=0.6, ec=GIVEN, lw=1.0))
    ax.plot([3.0, 6.4], [2.4, 2.4], color=GIVEN, lw=1.0, ls=':')
    ax.text(4.7, 2.72, 'מרחק ידוע בקירוב', ha='center', fontsize=8, color=GIVEN)
    ax.add_patch(_R_iF((4.2, 2.0), 1.6, 0.3, fc=GOAL, alpha=0.3, ec=GOAL, lw=1.0))
    ax.text(5.0, 1.7, 'אזור חזרתי', ha='center', fontsize=8, color=GOAL)
    ax.text(5.5, 1.1, 'קריאה אחת נופלת בחזרה — ובן זוגה באזור ייחודי', ha='center',
            fontsize=8.5, color=INK)
    ax.text(5.5, 0.55, 'ולכן זוג הקריאות מאפשר למפות גם את מה שלבדו אינו ניתן למיפוי',
            ha='center', fontsize=8, color=GOAL)
    ax.text(5.5, 0.12, 'מרחק או כיוון חריג = סימן לשינוי מבני', ha='center', fontsize=8, color=AUX)


@fig('I15-y2')
def _():
    ax = canvas(6.2, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    ax.plot([0.6, 10.4], [2.5, 2.5], color=GR, lw=1.1)
    for i, y in enumerate((2.1, 1.75, 1.4)):
        ax.add_patch(_R_iF((3.0, y), 1.6, 0.26, fc=GOAL, alpha=0.5, ec=GOAL, lw=1.0))
    ax.add_patch(_R_iF((6.2, 2.1), 1.6, 0.26, fc=AUX, alpha=0.5, ec=AUX, lw=1.0))
    ax.add_patch(_R_iF((6.8, 1.75), 1.6, 0.26, fc=AUX, alpha=0.5, ec=AUX, lw=1.0))
    ax.text(3.8, 1.05, 'שלוש קריאות זהות = עותקי PCR', ha='center', fontsize=8, color=GOAL)
    ax.text(7.2, 1.05, 'מולקולות שונות', ha='center', fontsize=8, color=AUX)
    ax.text(5.5, 0.5, 'כפילויות אינן עדות בלתי תלויה — ולכן מסמנים אותן ומתעלמים',
            ha='center', fontsize=8.5, color=INK)


@fig('I15-y3')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.06, 1)
    rows = [('איכות לפי מקום בקריאה', 'קיצוץ קצוות', GIVEN),
            ('שאריות מתאמים', 'הסרה בקיצוץ', GIVEN),
            ('תכולת GC חריגה', 'חשד לזיהום', GOAL),
            ('שיעור כפילויות גבוה', 'ספרייה דלה', GOAL),
            ('התפלגות אורכים', 'בעיה בהכנה', KEY)]
    ax.text(0.5, 0.95, 'בקרת איכות: מה בודקים ומה זה אומר', ha='center', fontsize=9.5, color=INK)
    for i, (a, b, c) in enumerate(rows):
        y = 0.76 - i * 0.18
        ax.text(0.05, y, a, fontsize=8.5, color=INK, va='center')
        ax.text(0.52, y, '→', fontsize=9, color=GR, va='center')
        ax.text(0.58, y, b, fontsize=8.5, color=c, va='center')
