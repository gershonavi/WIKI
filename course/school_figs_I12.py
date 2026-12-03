# Bioinformatics degree, unit 12: HMMs and profiles
from matplotlib.patches import FancyBboxPatch as _Bx_iC, FancyArrowPatch as _Ar_iC, Circle as _C_iC, Rectangle as _R_iC


def _bx_iC(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_iC((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


def _ar_iC(ax, p, q, c=GR, lw=1.3, ls='-', rad=0.0):
    ax.add_patch(_Ar_iC(p, q, arrowstyle='-|>', mutation_scale=9, color=c, lw=lw,
                        linestyle=ls, shrinkA=3, shrinkB=3,
                        connectionstyle=f'arc3,rad={rad}'))


@fig('I12-a')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.8); ax.set_aspect('auto')
    for x, lab, c in ((3.6, 'בתוך אי CpG', KEY), (7.4, 'מחוץ לאי', GIVEN)):
        ax.add_patch(_C_iC((x, 2.7), 0.72, fc=c, alpha=0.2, ec=c, lw=1.4))
        ax.text(x, 2.7, lab, ha='center', va='center', fontsize=8, color=INK)
    _ar_iC(ax, (4.35, 2.85), (6.65, 2.85), GR, 1.3, rad=-0.25)
    _ar_iC(ax, (6.65, 2.55), (4.35, 2.55), GR, 1.3, rad=-0.25)
    ax.text(5.5, 3.45, '0.02', ha='center', fontsize=8, color=GR)
    ax.text(5.5, 1.95, '0.01', ha='center', fontsize=8, color=GR)
    ax.text(3.6, 1.5, 'CG שכיח', ha='center', fontsize=8, color=KEY)
    ax.text(7.4, 1.5, 'CG נדיר', ha='center', fontsize=8, color=GIVEN)
    ax.text(5.5, 0.85, 'המצב חבוי — רואים רק את הרצף, לא באיזה מצב הוא נוצר',
            ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.3, 'והאלגוריתם משחזר את רצף המצבים הסביר ביותר', ha='center',
            fontsize=8, color=GOAL)


@fig('I12-b')
def _():
    ax = canvas(6.6, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.8); ax.set_aspect('auto')
    seq = 'C G C G A T T A'
    xs = [1.3 + i * 1.2 for i in range(8)]
    for x, ch in zip(xs, seq.split()):
        ax.text(x, 3.45, ch, ha='center', fontsize=10, family='monospace', color=INK)
    path = [1, 1, 1, 1, 0, 0, 0, 0]
    for r, (y, c, lab) in enumerate(((2.6, KEY, 'אי'), (1.5, GIVEN, 'חוץ'))):
        ax.text(0.5, y, lab, ha='center', fontsize=8, color=c)
        for i, x in enumerate(xs):
            on = (path[i] == (1 - r))
            ax.add_patch(_C_iC((x, y), 0.26, fc=(GOAL if on else c),
                               alpha=(0.55 if on else 0.14), ec=(GOAL if on else c), lw=1.0))
    for i in range(7):
        y1 = 2.6 if path[i] else 1.5
        y2 = 2.6 if path[i + 1] else 1.5
        ax.plot([xs[i] + 0.26, xs[i + 1] - 0.26], [y1, y2], color=GOAL, lw=1.6)
    ax.text(5.5, 0.75, 'ויטרבי בוחר את המסלול הסביר ביותר דרך השבכה', ha='center',
            fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.25, 'כל תא: המקסימום על המצב הקודם, בדיוק כמו בתכנון דינמי',
            ha='center', fontsize=8, color=INK)


@fig('I12-c')
def _():
    ax = canvas(6.6, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.2); ax.set_aspect('auto')
    for i in range(4):
        x = 1.8 + i * 2.4
        ax.add_patch(_R_iC((x - 0.38, 2.0), 0.76, 0.66, fc=GIVEN, alpha=0.25, ec=GIVEN, lw=1.2))
        ax.text(x, 2.33, 'M', ha='center', va='center', fontsize=9, color=INK)
        ax.add_patch(_C_iC((x, 3.3), 0.3, fc=KEY, alpha=0.25, ec=KEY, lw=1.2))
        ax.text(x, 3.3, 'I', ha='center', va='center', fontsize=9, color=INK)
        ax.add_patch(_C_iC((x, 1.1), 0.3, fc=GOAL, alpha=0.22, ec=GOAL, lw=1.2))
        ax.text(x, 1.1, 'D', ha='center', va='center', fontsize=9, color=INK)
        if i < 3:
            _ar_iC(ax, (x + 0.4, 2.33), (x + 2.0, 2.33))
            _ar_iC(ax, (x + 0.3, 1.1), (x + 2.1, 1.1), GOAL, 1.1)
        _ar_iC(ax, (x, 2.68), (x, 3.0), KEY, 1.1)
        _ar_iC(ax, (x, 2.0), (x, 1.4), GOAL, 1.1)
    ax.text(10.4, 2.33, 'M = התאמה', fontsize=7.5, color=GIVEN, ha='center')
    ax.text(10.4, 3.3, 'I = הוספה', fontsize=7.5, color=KEY, ha='center')
    ax.text(10.4, 1.1, 'D = מחיקה', fontsize=7.5, color=GOAL, ha='center')
    ax.text(5.5, 0.4, 'לכל עמודה ביישור יש מצב משלה — ולכן קנס חסר משלה',
            ha='center', fontsize=8.5, color=INK)


@fig('I12-e1')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.05, 1)
    ax.text(0.5, 0.95, 'שתי העמודות הראשונות של ויטרבי בלוגריתמים', ha='center',
            fontsize=9, color=INK)
    rows = [('מצב', 'C (ראשון)', 'G (שני)'),
            ('אי', 'log 0.5 + log 0.3', 'max( אי→אי , חוץ→אי )'),
            ('חוץ', 'log 0.5 + log 0.2', 'max( חוץ→חוץ , אי→חוץ )')]
    for i, r in enumerate(rows):
        y = 0.74 - i * 0.2
        for j, cell in enumerate(r):
            ax.text(0.04 + j * 0.33, y, cell, fontsize=8.5,
                    color=(GR if i == 0 else INK), va='center')
    ax.text(0.5, 0.05, 'עובדים בלוגריתמים כדי שמכפלות הסתברויות לא יתאפסו',
            ha='center', fontsize=8, color=GOAL)


@fig('I12-e2')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    x = np.arange(1, 21)
    post = 1 / (1 + np.exp(-(x - 7) * 1.1)) * 1 / (1 + np.exp((x - 14) * 1.1))
    ax.plot(x, post, color=GIVEN, lw=2, label='הסתברות אחורית (קדימה-אחורה)')
    vit = (x >= 8) & (x <= 13)
    ax.step(x, vit.astype(float), where='mid', color=GOAL, lw=2, label='מסלול ויטרבי')
    ax.set_xlabel('מקום ברצף', fontsize=9); ax.set_ylabel('הסתברות להיות בתוך אי', fontsize=9)
    ax.legend(fontsize=7.5); ax.grid(alpha=0.25); ax.tick_params(labelsize=8)
    ax.set_ylim(-0.05, 1.15)


@fig('I12-y1')
def _():
    ax = canvas(6.2, 2.8)
    ax.set_xlim(0, 10); ax.set_ylim(0, 3.8); ax.set_aspect('auto')
    _bx_iC(ax, 2.2, 2.9, 3.2, 0.72, 'פרמטרים נוכחיים', GIVEN, 8.5)
    _bx_iC(ax, 7.4, 2.9, 3.2, 0.72, 'שלב E: תוחלות', KEY, 8.5)
    _bx_iC(ax, 7.4, 1.4, 3.2, 0.72, 'שלב M: אמידה מחדש', AUX, 8.5)
    _ar_iC(ax, (3.9, 2.9), (5.7, 2.9), GR, 1.4)
    _ar_iC(ax, (7.4, 2.5), (7.4, 1.8), GR, 1.4)
    _ar_iC(ax, (5.7, 1.4), (2.2, 2.5), GR, 1.4, rad=0.25)
    ax.text(5.0, 0.6, 'הנראות אינה יורדת באף איטרציה — אבל מתכנסת למקסימום מקומי',
            ha='center', fontsize=8.5, color=GOAL)
    ax.text(5.0, 0.15, 'ולכן מריצים כמה אתחולים ובוחרים את הטוב', ha='center',
            fontsize=8, color=INK)


@fig('I12-y2')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    aa = list('ACDEFGHIKLMNPQRSTVWY')
    counts = np.zeros(20); counts[aa.index('L')] = 6; counts[aa.index('I')] = 3
    counts[aa.index('V')] = 1
    prob0 = counts / counts.sum()
    pseudo = (counts + 0.5) / (counts.sum() + 10)
    w = 0.4
    ax.bar(np.arange(20) - w / 2, prob0, w, color=GOAL, alpha=0.8, label='בלי פסאודו-מניות')
    ax.bar(np.arange(20) + w / 2, pseudo, w, color=AUX, alpha=0.8, label='עם פסאודו-מניות')
    ax.set_xticks(range(20)); ax.set_xticklabels(aa, fontsize=7)
    ax.set_ylabel('הסתברות', fontsize=9); ax.legend(fontsize=7.5)
    ax.tick_params(labelsize=8); ax.grid(alpha=0.2, axis='y')


@fig('I12-y3')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    ax.text(2.8, 3.3, 'מטריצת החלפה', ha='center', fontsize=9, color=GR)
    for i, s in enumerate(['אותו ניקוד לכל עמודה', 'קנס חסר אחיד', 'מהיר ופשוט']):
        ax.text(2.8, 2.7 - i * 0.5, s, ha='center', fontsize=8.5, color=INK)
    ax.text(8.2, 3.3, 'פרופיל HMM', ha='center', fontsize=9, color=KEY)
    for i, s in enumerate(['התפלגות לכל עמודה', 'קנס חסר תלוי-מקום', 'רגיש בהרבה להומולוגיה רחוקה']):
        ax.text(8.2, 2.7 - i * 0.5, s, ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.75, 'ההבדל: מודל של משפחה, ולא ניקוד אחיד של זוגות', ha='center',
            fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.25, 'ולכן האתר הפעיל נשקל כבדות והלולאה החשופה כמעט לא', ha='center',
            fontsize=8, color=INK)
