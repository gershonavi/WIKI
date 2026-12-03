# Bioinformatics degree, unit 6: algorithms and data structures
from matplotlib.patches import FancyBboxPatch as _Bx_i6, FancyArrowPatch as _Ar_i6, Rectangle as _R_i6, Circle as _C_i6


def _bx_i6(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_i6((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


def _ar_i6(ax, p, q, c=GR, lw=1.3, ls='-'):
    ax.add_patch(_Ar_i6(p, q, arrowstyle='-|>', mutation_scale=10, color=c, lw=lw,
                        linestyle=ls, shrinkA=3, shrinkB=3))


@fig('I06-a')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.8))
    n = np.logspace(0, 4, 60)
    ax.loglog(n, np.log2(n + 1), color=AUX, lw=2, label='O(log n) – חיפוש בינארי')
    ax.loglog(n, n, color=GIVEN, lw=2, label='O(n) – סריקה')
    ax.loglog(n, n * np.log2(n + 1), color=KEY, lw=2, label='O(n log n) – מיון')
    ax.loglog(n, n ** 2, color=GOAL, lw=2, label='O(n²) – יישור זוגי')
    ax.set_xlabel('גודל הקלט', fontsize=9); ax.set_ylabel('פעולות', fontsize=9)
    ax.legend(fontsize=7.5, loc='upper left'); ax.grid(alpha=0.25, which='both')
    ax.tick_params(labelsize=8); ax.set_ylim(1, 1e8)


@fig('I06-b')
def _():
    ax = canvas(6.4, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.4); ax.set_aspect('auto')
    pos = {5: (5.5, 3.8), 4: (3.4, 2.9), 3: (7.6, 2.9), 2: (2.0, 2.0), 1: (4.6, 2.0),
           0: (6.4, 2.0), 'x': (9.0, 2.0)}
    for v, (x, y) in pos.items():
        c = GOAL if v in (3, 0, 'x') else GIVEN
        ax.add_patch(_C_i6((x, y), 0.36, fc=c, alpha=0.2, ec=c, lw=1.2))
        ax.text(x, y, str(v) if v != 'x' else '3', ha='center', va='center', fontsize=9, color=INK)
    for a, b in [(5, 4), (5, 3), (4, 2), (4, 1), (3, 0), (3, 'x')]:
        _ar_i6(ax, pos[a], pos[b])
    ax.text(5.5, 1.2, 'בלי זיכרון: אותה תת-בעיה מחושבת שוב ושוב — זמן אקספוננציאלי',
            ha='center', fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.65, 'עם טבלה: כל תת-בעיה נפתרת פעם אחת — זמן לינארי',
            ha='center', fontsize=8.5, color=AUX)
    ax.text(5.5, 0.15, 'זהו כל הרעיון של תכנון דינמי', ha='center', fontsize=8, color=INK)


@fig('I06-c')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.8); ax.set_aspect('auto')
    _bx_i6(ax, 2.6, 3.1, 4.4, 0.6, 'טבלת גיבוב', GIVEN, 9)
    for i, s in enumerate(['חיפוש מדויק: זמן קבוע', 'אין סדר ואין טווחים',
                           'זיכרון גדול לגנום שלם']):
        ax.text(2.6, 2.4 - i * 0.5, s, ha='center', fontsize=8, color=INK)
    _bx_i6(ax, 8.2, 3.1, 4.4, 0.6, 'מערך סיומות ואינדקס FM', KEY, 9)
    for i, s in enumerate(['חיפוש כל תת-מחרוזת', 'תומך בטווחים ובחזרות',
                           'דחוס — נכנס בזיכרון']):
        ax.text(8.2, 2.4 - i * 0.5, s, ha='center', fontsize=8, color=INK)
    ax.text(5.5, 0.45, 'הבחירה נקבעת לפי השאלה: התאמה מדויקת קצרה, או כל תת-מחרוזת',
            ha='center', fontsize=8, color=GOAL)


@fig('I06-e1')
def _():
    ax = canvas(6.4, 3.2)
    ax.set_xlim(0, 11); ax.set_ylim(0, 5.0); ax.set_aspect('auto')
    s = 'BANANA$'
    suf = [(i, s[i:]) for i in range(len(s))]
    srt = sorted(suf, key=lambda t: t[1])
    ax.text(2.4, 4.6, 'הסיומות', ha='center', fontsize=9, color=INK)
    ax.text(7.6, 4.6, 'אחרי מיון', ha='center', fontsize=9, color=GOAL)
    for i, (idx, t) in enumerate(suf):
        ax.text(1.0, 4.05 - i * 0.52, f'{idx+1}', fontsize=8.5, color=GR, family='monospace')
        ax.text(1.6, 4.05 - i * 0.52, t, fontsize=10, color=INK, family='monospace')
    for i, (idx, t) in enumerate(srt):
        ax.text(6.2, 4.05 - i * 0.52, f'{idx+1}', fontsize=8.5, color=GOAL, family='monospace')
        ax.text(6.8, 4.05 - i * 0.52, t, fontsize=10, color=INK, family='monospace')
    ax.text(5.5, 0.18, 'מערך הסיומות = עמודת האינדקסים הימנית', ha='center', fontsize=8.5, color=GOAL)


@fig('I06-e2')
def _():
    ax = canvas(6.2, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    ax.text(5.5, 3.3, 'חמדן מול תכנון דינמי', ha='center', fontsize=9.5, color=INK)
    ax.text(2.6, 2.7, 'בחירה מקומית טובה', ha='center', fontsize=8.5, color=GIVEN)
    ax.text(8.4, 2.7, 'הפתרון הגלובלי', ha='center', fontsize=8.5, color=GOAL)
    for i, (x, v) in enumerate([(1.4, '+5'), (2.6, '+1'), (3.8, '+1')]):
        ax.add_patch(_R_i6((x - 0.4, 1.9), 0.8, 0.45, fc=GIVEN, alpha=0.2, ec=GIVEN, lw=1.1))
        ax.text(x, 2.12, v, ha='center', va='center', fontsize=9, color=INK)
    ax.text(2.6, 1.5, 'סכום 7', ha='center', fontsize=8.5, color=GIVEN)
    for i, (x, v) in enumerate([(7.2, '+2'), (8.4, '+4'), (9.6, '+4')]):
        ax.add_patch(_R_i6((x - 0.4, 1.9), 0.8, 0.45, fc=GOAL, alpha=0.2, ec=GOAL, lw=1.1))
        ax.text(x, 2.12, v, ha='center', va='center', fontsize=9, color=INK)
    ax.text(8.4, 1.5, 'סכום 10', ha='center', fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.8, 'הצעד הטוב ביותר עכשיו אינו בהכרח חלק מהפתרון הטוב ביותר',
            ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.3, 'ולכן ביישור רצפים אי אפשר להסתפק בחמדנות', ha='center', fontsize=8, color=GOAL)


@fig('I06-y1')
def _():
    f, ax = plt.subplots(figsize=(5.2, 2.6))
    labels = ['עץ סיפות', 'מערך סיומות', 'אינדקס FM']
    gb = [40, 13, 3.5]
    ax.barh(labels, gb, color=[GOAL, KEY, AUX], alpha=0.8)
    for i, v in enumerate(gb):
        ax.text(v + 0.6, i, f'{v} ג״ב', va='center', fontsize=8.5, color=INK)
    ax.set_xlim(0, 50); ax.set_xlabel('זיכרון משוער לגנום האדם', fontsize=9)
    ax.tick_params(labelsize=8.5); ax.grid(alpha=0.2, axis='x')


@fig('I06-y2')
def _():
    ax = canvas(6.2, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    cells = [[0, 1, 2, 3], [1, 0, 1, 2], [2, 1, 0, 1], [3, 2, 1, 1]]
    for r in range(4):
        for c in range(4):
            x, y = 3.2 + c * 0.95, 3.1 - r * 0.72
            hot = (r, c) in [(3, 3), (2, 2), (1, 1), (0, 0)]
            ax.add_patch(_R_i6((x - 0.42, y - 0.3), 0.84, 0.6,
                               fc=(KEY if hot else GIVEN), alpha=0.18,
                               ec=(KEY if hot else GR), lw=1.0))
            ax.text(x, y, str(cells[r][c]), ha='center', va='center', fontsize=9, color=INK)
    for c, ch in enumerate('–ACT'):
        ax.text(3.2 + c * 0.95, 3.75, ch, ha='center', fontsize=9, family='monospace', color=GIVEN)
    for r, ch in enumerate('–AGT'):
        ax.text(2.45, 3.1 - r * 0.72, ch, ha='center', fontsize=9, family='monospace', color=GIVEN)
    ax.text(8.6, 2.4, 'כל תא תלוי בשלושת\nשכניו בלבד', ha='center', fontsize=8.5, color=INK)
    ax.text(8.6, 1.2, 'ולכן ממלאים מלמעלה\nלמטה, משמאל לימין', ha='center', fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.25, 'טבלת מרחק עריכה: התא הימני התחתון הוא התשובה', ha='center', fontsize=8, color=INK)


@fig('I06-y3')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.05, 1)
    rows = [('לבדוק אם רצף קצר קיים בגנום', 'אינדקס FM', AUX),
            ('למצוא את כל החזרות בגנום', 'מערך סיומות + LCP', KEY),
            ('לספור k-merים', 'טבלת גיבוב או מסנן בלום', GIVEN),
            ('ליישר שני רצפים', 'תכנון דינמי', GOAL),
            ('ליישר רצף למאגר ענק', 'זריעה והרחבה', GOAL)]
    for i, (q, a, c) in enumerate(rows):
        y = 0.85 - i * 0.19
        ax.text(0.02, y, q, fontsize=8.5, color=INK, va='center')
        ax.text(0.56, y, '→', fontsize=9, color=GR, va='center')
        ax.text(0.62, y, a, fontsize=8.5, color=c, va='center')
    ax.text(0.5, 0.97, 'איזה מבנה נתונים לאיזו שאלה', ha='center', fontsize=9.5, color=INK)
