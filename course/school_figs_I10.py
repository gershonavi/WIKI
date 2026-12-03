# Bioinformatics degree, unit 10: multiple sequence alignment
from matplotlib.patches import FancyBboxPatch as _Bx_iA, FancyArrowPatch as _Ar_iA, Rectangle as _R_iA


def _bx_iA(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_iA((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


def _ar_iA(ax, p, q, c=GR, lw=1.3, ls='-'):
    ax.add_patch(_Ar_iA(p, q, arrowstyle='-|>', mutation_scale=10, color=c, lw=lw,
                        linestyle=ls, shrinkA=2, shrinkB=2))


_MSA = ['MKTAYIAKQR', 'MKTAFIAKQR', 'MRTAYIAKQK', 'MKTAYVAKQR', 'LKTAYIAEQR']


def _draw_msa(ax, rows, x0=1.2, y0=3.0, dx=0.52, dy=0.42, names=True):
    cons = []
    for c in range(len(rows[0])):
        col = [r[c] for r in rows]
        cons.append(all(ch == col[0] for ch in col))
    for r, s in enumerate(rows):
        if names:
            ax.text(x0 - 0.75, y0 - r * dy, f'seq{r+1}', ha='right', va='center',
                    fontsize=7.5, color=GR)
        for c, ch in enumerate(s):
            ax.text(x0 + c * dx, y0 - r * dy, ch, ha='center', va='center',
                    fontsize=9.5, family='monospace', color=INK)
    for c, ok in enumerate(cons):
        if ok:
            ax.add_patch(_R_iA((x0 + c * dx - dx / 2 + 0.03, y0 - (len(rows) - 1) * dy - dy / 2),
                               dx - 0.06, len(rows) * dy, fc=AUX, alpha=0.16, ec='none'))
        ax.text(x0 + c * dx, y0 - len(rows) * dy, '*' if ok else ' ',
                ha='center', va='center', fontsize=10, color=AUX, family='monospace')
    return cons


@fig('I10-a')
def _():
    ax = canvas(6.2, 2.8)
    ax.set_xlim(0, 8.0); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    _draw_msa(ax, _MSA, x0=1.6, y0=3.3)
    ax.text(4.0, 0.75, 'עמודה שמורה לחלוטין מסומנת בכוכבית', ha='center', fontsize=8.5, color=AUX)
    ax.text(4.0, 0.3, 'היישור המרובה הוא שמגלה מה שמור ומה משתנה', ha='center', fontsize=8, color=INK)


@fig('I10-b')
def _():
    ax = canvas(6.4, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.4); ax.set_aspect('auto')
    _bx_iA(ax, 1.6, 3.6, 2.6, 0.7, 'מרחקים זוגיים', GIVEN, 8.5)
    _bx_iA(ax, 5.0, 3.6, 2.6, 0.7, 'עץ מנחה', AUX, 8.5)
    _bx_iA(ax, 8.6, 3.6, 2.6, 0.7, 'יישור לפי העץ', KEY, 8.5)
    _ar_iA(ax, (2.9, 3.6), (3.7, 3.6)); _ar_iA(ax, (6.3, 3.6), (7.3, 3.6))
    pts = {'A': (2.2, 2.3), 'B': (3.4, 2.3), 'C': (5.4, 2.3), 'D': (6.6, 2.3)}
    for k, (x, y) in pts.items():
        ax.text(x, y, k, ha='center', fontsize=9, color=INK)
    ax.plot([2.2, 2.2, 3.4, 3.4], [2.5, 2.9, 2.9, 2.5], color=GR, lw=1.2)
    ax.plot([5.4, 5.4, 6.6, 6.6], [2.5, 2.9, 2.9, 2.5], color=GR, lw=1.2)
    ax.plot([2.8, 2.8, 6.0, 6.0], [2.9, 3.2, 3.2, 2.9], color=GR, lw=1.2)
    ax.text(8.8, 2.5, 'מיישרים קודם את\nהקרובים, ואז מצרפים', ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 1.3, 'חסר שהוכנס בשלב מוקדם נשאר עד הסוף', ha='center', fontsize=9, color=GOAL)
    ax.text(5.5, 0.75, 'ולכן שגיאה מוקדמת, כששני רצפים בלבד יושרו, משפיעה על כולם',
            ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.25, 'עידון איטרטיבי — פירוק היישור ובנייתו מחדש — מתקן חלק מכך',
            ha='center', fontsize=8, color=AUX)


@fig('I10-c')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    cols = ['M', 'K/R', 'T', 'A', 'Y/F', 'I/V', 'A', 'K/E', 'Q', 'R/K']
    info = [1.9, 0.9, 2.0, 2.0, 0.9, 0.9, 2.0, 0.9, 2.0, 0.9]
    ax.bar(range(len(cols)), info, color=[AUX if v > 1.5 else KEY for v in info], alpha=0.8)
    ax.set_xticks(range(len(cols))); ax.set_xticklabels(cols, fontsize=8.5, family='monospace')
    ax.set_ylabel('תוכן אינפורמציה (ביטים)', fontsize=9)
    ax.set_ylim(0, 2.3); ax.tick_params(labelsize=8); ax.grid(alpha=0.2, axis='y')
    ax.set_title('גובה העמודה בלוגו רצף', fontsize=9)


@fig('I10-e1')
def _():
    ax = canvas(6.4, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.2); ax.set_aspect('auto')
    ax.text(2.8, 3.9, 'יישור מרובה נכון', ha='center', fontsize=9, color=AUX)
    ax.text(8.2, 3.9, 'יישור עם שגיאה מוקדמת', ha='center', fontsize=9, color=GOAL)
    good = ['ACGT-TAC', 'ACGTATAC', 'ACGT-TAC']
    bad = ['ACGT-TAC', 'ACG-TATAC'[:8], 'AC-GTTAC']
    for r, s in enumerate(good):
        for c, ch in enumerate(s):
            ax.text(1.4 + c * 0.42, 3.3 - r * 0.45, ch, ha='center', fontsize=10,
                    family='monospace', color=INK)
    for r, s in enumerate(bad):
        for c, ch in enumerate(s):
            ax.text(6.8 + c * 0.42, 3.3 - r * 0.45, ch, ha='center', fontsize=10,
                    family='monospace', color=(GOAL if ch == '-' else INK))
    ax.text(5.5, 1.5, 'באיור הימני החסר הוכנס במקום אחר בכל רצף, ולכן העמודות אינן הומולוגיות',
            ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.95, 'כל ניתוח שייבנה על היישור הזה — עץ, פרופיל, ניבוי — יישא את השגיאה',
            ha='center', fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.4, 'ולכן בדיקת היישור בעין, או לפחות של אזוריו השמורים, היא שלב חובה',
            ha='center', fontsize=8, color=AUX)


@fig('I10-e2')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    n = np.arange(2, 9)
    exact = 300.0 ** n
    prog = n ** 2 * 300 ** 2
    ax.semilogy(n, exact, 'o-', color=GOAL, lw=2, label='יישור מדויק')
    ax.semilogy(n, prog, 's-', color=AUX, lw=2, label='יישור הדרגתי')
    ax.set_xlabel('מספר הרצפים', fontsize=9); ax.set_ylabel('פעולות (סדר גודל)', fontsize=9)
    ax.legend(fontsize=8); ax.grid(alpha=0.25, which='both'); ax.tick_params(labelsize=8)


@fig('I10-y1')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.08, 1)
    rows = [('ClustalW', 'ותיק, פשוט, פחות מדויק', GR),
            ('Clustal Omega', 'עשרות אלפי רצפים, מבוסס HMM', GIVEN),
            ('MAFFT L-INS-i', 'מדויק מאוד, מעט רצפים', AUX),
            ('MUSCLE', 'עידון איטרטיבי, איזון טוב', KEY),
            ('T-Coffee', 'שוקל מידע מכל הרצפים', KEY)]
    ax.text(0.5, 0.95, 'כלי יישור מרובה', ha='center', fontsize=9.5, color=INK)
    for i, (n, d, c) in enumerate(rows):
        y = 0.78 - i * 0.17
        ax.text(0.05, y, n, fontsize=9, family='monospace', color=c, va='center')
        ax.text(0.42, y, d, fontsize=8.5, color=INK, va='center')
    ax.text(0.5, -0.04, 'הרבה רצפים → Omega;  דיוק מרבי → MAFFT או T-Coffee',
            ha='center', fontsize=8, color=GOAL)


@fig('I10-y2')
def _():
    ax = canvas(6.2, 2.8)
    ax.set_xlim(0, 8.0); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    rows = ['MKTAYIAKQR', 'MKTAFIAKQR', 'MKTAYIAKQR', 'MKTAYIAKQR', 'LRTAFVAEQK']
    _draw_msa(ax, rows, x0=1.6, y0=3.3)
    ax.text(4.0, 0.8, 'ארבעה רצפים כמעט זהים ורצף אחד שונה', ha='center', fontsize=8.5, color=INK)
    ax.text(4.0, 0.32, 'בלי שקלול, הקבוצה הדומה שולטת ביישור ובפרופיל בכוח המספרים',
            ha='center', fontsize=8, color=GOAL)


@fig('I10-y3')
def _():
    ax = canvas(6.4, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.4); ax.set_aspect('auto')
    _bx_iA(ax, 2.4, 2.6, 4.0, 0.8, 'יישור מרובה', GIVEN, 9)
    outs = [('עץ פילוגנטי', AUX, 7.0, 3.0), ('פרופיל HMM', KEY, 7.0, 2.1),
            ('לוגו רצף ושימור', GOAL, 7.0, 1.2)]
    for lab, c, x, y in outs:
        _bx_iA(ax, x, y, 3.4, 0.65, lab, c, 8.5)
        _ar_iA(ax, (4.5, 2.6), (5.3, y))
    ax.text(5.5, 0.4, 'שלושתם יורשים כל שגיאה שביישור — ולכן הוא השלב הקריטי',
            ha='center', fontsize=8.5, color=GOAL)
