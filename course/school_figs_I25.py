# Bioinformatics degree, unit 25: deep learning on sequences
from matplotlib.patches import FancyBboxPatch as _Bx_iR, FancyArrowPatch as _Ar_iR, Rectangle as _R_iR, Circle as _C_iR


def _bx_iR(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_iR((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


def _ar_iR(ax, p, q, c=GR, lw=1.3, ls='-'):
    ax.add_patch(_Ar_iR(p, q, arrowstyle='-|>', mutation_scale=10, color=c, lw=lw,
                        linestyle=ls, shrinkA=3, shrinkB=3))


@fig('I25-a')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.8); ax.set_aspect('auto')
    s = 'ACGTACGT'
    for i, ch in enumerate(s):
        ax.text(1.2 + i * 0.5, 3.3, ch, ha='center', fontsize=10,
                family='monospace', color=INK)
    for r, b in enumerate('ACGT'):
        ax.text(0.6, 2.75 - r * 0.33, b, ha='center', fontsize=8,
                family='monospace', color=GR)
        for i, ch in enumerate(s):
            on = (ch == b)
            ax.add_patch(_R_iR((1.2 + i * 0.5 - 0.18, 2.75 - r * 0.33 - 0.13), 0.36, 0.26,
                               fc=(GIVEN if on else GR), alpha=(0.7 if on else 0.12),
                               ec='none'))
    ax.text(3.0, 1.2, 'קידוד חם-אחד', ha='center', fontsize=8.5, color=GIVEN)
    ax.text(3.0, 0.7, 'הרצף הופך למטריצה מספרית', ha='center', fontsize=8, color=INK)
    _bx_iR(ax, 7.2, 2.9, 2.4, 0.6, 'קונבולוציות', KEY, 8.5)
    _bx_iR(ax, 7.2, 2.0, 2.4, 0.6, 'איגום', AUX, 8.5)
    _bx_iR(ax, 7.2, 1.1, 2.4, 0.6, 'שכבה צפופה', GOAL, 8.5)
    _ar_iR(ax, (7.2, 2.6), (7.2, 2.3)); _ar_iR(ax, (7.2, 1.7), (7.2, 1.4))
    ax.text(9.8, 2.0, 'מסנן קונבולוציה\nהוא בעצם\nמטריצת משקלים נלמדת',
            ha='center', fontsize=7.5, color=INK)


@fig('I25-b')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    L = np.array([100, 1000, 10000, 100000, 200000])
    cnn = np.array([0.9, 0.75, 0.45, 0.2, 0.12])
    attn = np.array([0.9, 0.88, 0.85, 0.78, 0.72])
    ax.semilogx(L, cnn, 'o-', color=GIVEN, lw=2, label='רשת קונבולוציה')
    ax.semilogx(L, attn, 's-', color=GOAL, lw=2, label='מנגנון קשב')
    ax.set_xlabel('מרחק בין האתרים (בסיסים)', fontsize=9)
    ax.set_ylabel('יכולת ללכוד את הקשר', fontsize=9)
    ax.legend(fontsize=8); ax.grid(alpha=0.25, which='both'); ax.tick_params(labelsize=8)
    ax.set_ylim(0, 1.05)


@fig('I25-c')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.8))
    rng = np.random.default_rng(21)
    n = 24
    M = np.exp(-((np.arange(n)[:, None] - np.arange(n)[None, :]) / 3.0) ** 2) * 0.5
    for a, b in ((3, 19), (7, 15), (10, 22)):
        M[a, b] += 1.0; M[b, a] += 1.0
    M += rng.random((n, n)) * 0.08
    im = ax.imshow(M, cmap='Blues')
    ax.set_xlabel('שייר', fontsize=9); ax.set_ylabel('שייר', fontsize=9)
    ax.tick_params(labelsize=8)
    ax.set_title('מפת קשב: גם שיירים רחוקים ברצף מקבלים משקל', fontsize=9)
    f.colorbar(im, ax=ax, fraction=0.045, pad=0.02).ax.tick_params(labelsize=7)


@fig('I25-e1')
def _():
    ax = canvas(6.6, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.0); ax.set_aspect('auto')
    s = ['M', 'K', 'T', '?', 'Y', 'I', 'A', 'K']
    for i, ch in enumerate(s):
        c = GOAL if ch == '?' else INK
        ax.add_patch(_R_iR((1.6 + i * 0.9 - 0.3, 2.1), 0.6, 0.5,
                           fc=(GOAL if ch == '?' else GIVEN), alpha=0.2, ec='none'))
        ax.text(1.6 + i * 0.9, 2.35, ch, ha='center', va='center', fontsize=11,
                family='monospace', color=c)
    ax.text(5.5, 1.5, 'המודל מאומן לנבא את השייר המוסתר מתוך ההקשר',
            ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.95, 'אין צורך בתיוג — ולכן אפשר ללמוד ממאות מיליוני רצפים',
            ha='center', fontsize=8.5, color=AUX)
    ax.text(5.5, 0.4, 'ומה שהוא נאלץ ללמוד הוא האילוצים האמיתיים: מגעים, שימור, הידרופוביות',
            ha='center', fontsize=8, color=GOAL)


@fig('I25-e2')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    aa = list('ACDEFGHIKLMNPQRSTVWY')
    rng = np.random.default_rng(31)
    score = rng.normal(-2.5, 1.6, 20)
    score[aa.index('L')] = 0.3; score[aa.index('I')] = -0.2; score[aa.index('V')] = -0.6
    score[aa.index('D')] = -6.5; score[aa.index('P')] = -7.2
    cols = [AUX if v > -1.5 else (KEY if v > -4 else GOAL) for v in score]
    ax.bar(range(20), score, color=cols, alpha=0.85)
    ax.set_xticks(range(20)); ax.set_xticklabels(aa, fontsize=7.5)
    ax.axhline(0, color=GR, lw=1)
    ax.set_ylabel('ציון המודל להחלפה', fontsize=9)
    ax.tick_params(labelsize=8); ax.grid(alpha=0.2, axis='y')
    ax.set_title('ניבוי השפעת מוטציה בלי אימון ייעודי', fontsize=9)


@fig('I25-y1')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    n = np.logspace(1, 6, 60)
    simple = 0.55 + 0.25 * (1 - np.exp(-n / 300))
    deep = 0.35 + 0.60 * (1 - np.exp(-n / 60000))
    ax.semilogx(n, simple, color=GIVEN, lw=2, label='מודל פשוט')
    ax.semilogx(n, deep, color=GOAL, lw=2, label='רשת עמוקה')
    ax.set_xlabel('מספר דגימות האימון', fontsize=9)
    ax.set_ylabel('ביצועים', fontsize=9)
    ax.legend(fontsize=8); ax.grid(alpha=0.25, which='both'); ax.tick_params(labelsize=8)
    ax.set_ylim(0.3, 1.0)


@fig('I25-y2')
def _():
    ax = canvas(6.4, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    ax.text(2.8, 2.9, 'הגדלת נתונים ברצפים', ha='center', fontsize=9, color=AUX)
    for i, s in enumerate(['משלים הפוך', 'הזזת החלון', 'רעש בציוני איכות']):
        ax.text(2.8, 2.3 - i * 0.45, s, ha='center', fontsize=8.5, color=INK)
    ax.text(8.2, 2.9, 'מה אסור', ha='center', fontsize=9, color=GOAL)
    for i, s in enumerate(['ערבול שמשנה הרכב', 'הגדלה לפני החלוקה',
                           'שום דבר שמשנה את התווית']):
        ax.text(8.2, 2.3 - i * 0.45, s, ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.5, 'הגדלה לפני החלוקה מכניסה את אותה דגימה לאימון ולבדיקה',
            ha='center', fontsize=8.5, color=GOAL)


@fig('I25-y3')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    rng = np.random.default_rng(17)
    x = np.arange(120)
    sal = np.abs(rng.normal(0, 0.25, 120))
    sal[52:62] += np.linspace(0.2, 1.6, 10)
    sal[85:92] += 0.8
    ax.fill_between(x, 0, sal, color=GIVEN, alpha=0.6)
    ax.axvspan(52, 62, color=GOAL, alpha=0.12)
    ax.text(57, sal.max() * 0.95, 'מוטיב ידוע', ha='center', fontsize=8, color=GOAL)
    ax.text(88, sal.max() * 0.7, '?', ha='center', fontsize=11, color=KEY)
    ax.set_xlabel('מקום ברצף', fontsize=9); ax.set_ylabel('חשיבות מיוחסת', fontsize=9)
    ax.tick_params(labelsize=8); ax.grid(alpha=0.2)
    ax.set_title('מפת חשיבות: רמז לבדיקה, לא הסבר', fontsize=9)
