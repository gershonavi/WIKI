# Bioinformatics degree, unit 19: RNA-seq
from matplotlib.patches import FancyBboxPatch as _Bx_iK, FancyArrowPatch as _Ar_iK, Rectangle as _R_iK


def _bx_iK(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_iK((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


def _ar_iK(ax, p, q, c=GR, lw=1.3, ls='-'):
    ax.add_patch(_Ar_iK(p, q, arrowstyle='-|>', mutation_scale=10, color=c, lw=lw,
                        linestyle=ls, shrinkA=3, shrinkB=3))


@fig('I19-a')
def _():
    ax = canvas(6.6, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.0); ax.set_aspect('auto')
    steps = ['RNA\nוספרייה', 'קריאות\nFASTQ', 'כימות\nאו מיפוי', 'מטריצת\nספירות', 'ביטוי\nדיפרנציאלי']
    cs = [GR, GIVEN, AUX, KEY, GOAL]
    for i, (s, c) in enumerate(zip(steps, cs)):
        _bx_iK(ax, 1.1 + i * 2.2, 2.0, 1.85, 0.95, s, c, 7.5)
        if i:
            _ar_iK(ax, (0.2 + i * 2.2, 2.0), (0.3 + i * 2.2, 2.0))
    ax.text(5.5, 0.85, 'רוב השגיאות נכנסות בשני הקצוות: תכנון הניסוי, ופירוש הרשימה',
            ha='center', fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.35, 'השלבים האמצעיים הם כיום סטנדרטיים למדי', ha='center',
            fontsize=8, color=INK)


@fig('I19-b')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.8))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.06, 1)
    rows = [('CPM', 'עומק', 'לא', 'תצוגה מהירה', GR),
            ('FPKM', 'עומק + אורך', 'לא', 'ותיק; סכום לא קבוע', GR),
            ('TPM', 'אורך + עומק', 'לא', 'השוואת גנים בדגימה', GIVEN),
            ('median of ratios', 'הרכב ספרייה', 'כן', 'DESeq2', AUX),
            ('TMM', 'הרכב ספרייה', 'כן', 'edgeR', AUX)]
    ax.text(0.04, 0.93, 'שיטה', fontsize=8, color=GR)
    ax.text(0.33, 0.93, 'מתקן', fontsize=8, color=GR)
    ax.text(0.56, 0.93, 'הרכב?', fontsize=8, color=GR)
    ax.text(0.70, 0.93, 'למה מתאים', fontsize=8, color=GR)
    for i, (n, w, comp, use, c) in enumerate(rows):
        y = 0.75 - i * 0.165
        ax.text(0.04, y, n, fontsize=8.5, color=c, va='center',
                **({'family': 'monospace'} if n.isascii() else {}))
        ax.text(0.33, y, w, fontsize=8.5, color=INK, va='center')
        ax.text(0.58, y, comp, fontsize=8.5, color=(AUX if comp == 'כן' else GOAL), va='center')
        ax.text(0.70, y, use, fontsize=8.5, color=INK, va='center')


@fig('I19-c')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    rng = np.random.default_rng(1)
    mu = 10 ** rng.uniform(0, 4.5, 400)
    trend = 0.02 + 4.0 / mu
    disp = trend * np.exp(rng.normal(0, 0.45, 400))
    ax.loglog(mu, disp, '.', color=GR, ms=4, alpha=0.6, label='אומדן לכל גן')
    o = np.argsort(mu)
    ax.loglog(mu[o], trend[o], color=GOAL, lw=2.2, label='מגמה כללית')
    shr = np.exp(0.65 * np.log(disp) + 0.35 * np.log(trend))
    ax.loglog(mu, shr, '.', color=GIVEN, ms=4, alpha=0.7, label='אחרי כיווץ')
    ax.set_xlabel('ממוצע הביטוי', fontsize=9); ax.set_ylabel('פיזור', fontsize=9)
    ax.legend(fontsize=7.5); ax.grid(alpha=0.2, which='both'); ax.tick_params(labelsize=8)


@fig('I19-e1')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.06, 1)
    ax.text(0.5, 0.94, 'חישוב TPM לשני גנים', ha='center', fontsize=9.5, color=INK)
    hdr = ['גן', 'קריאות', 'אורך (ק״ב)', 'RPK', 'TPM']
    rows = [('A', '1,000', '2.0', '500', '333,333'),
            ('B', '1,000', '1.0', '1,000', '666,667')]
    for j, h in enumerate(hdr):
        ax.text(0.06 + j * 0.2, 0.74, h, fontsize=8, color=GR)
    for i, r in enumerate(rows):
        for j, v in enumerate(r):
            ax.text(0.06 + j * 0.2, 0.56 - i * 0.16, v, fontsize=9,
                    color=(GIVEN if i == 0 else KEY), va='center')
    ax.text(0.5, 0.12, 'אותו מספר קריאות — אך גן B מבוטא פי שניים', ha='center',
            fontsize=8.5, color=GOAL)
    ax.text(0.5, 0.0, 'כי הוא קצר פי שניים ולכן לוכד פחות קריאות לאותה כמות', ha='center',
            fontsize=8, color=INK)


@fig('I19-e2')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.8))
    rng = np.random.default_rng(11)
    n = 1200
    lfc = rng.normal(0, 0.6, n)
    p = rng.uniform(0, 1, n) ** 3
    idx = rng.choice(n, 40, replace=False)
    lfc[idx] = rng.normal(0, 1, 40) * 2.5
    p[idx] = 10 ** (-rng.uniform(4, 14, 40))
    sig = (p < 0.01) & (np.abs(lfc) > 1)
    ax.scatter(lfc[~sig], -np.log10(p[~sig]), s=6, color=GR, alpha=0.5)
    ax.scatter(lfc[sig], -np.log10(p[sig]), s=12, color=GOAL)
    ax.axvline(1, color=GIVEN, ls='--', lw=1); ax.axvline(-1, color=GIVEN, ls='--', lw=1)
    ax.axhline(2, color=GIVEN, ls='--', lw=1)
    ax.set_xlabel('log2 fold change', fontsize=9)
    ax.set_ylabel('−log10 של ערך p מתוקן', fontsize=9)
    ax.grid(alpha=0.2); ax.tick_params(labelsize=8)


@fig('I19-y1')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    n = np.arange(2, 13)
    ax.plot(n, 1 - np.exp(-0.42 * (n - 1)), 'o-', color=AUX, lw=2, label='הוספת חזרות')
    d = np.arange(2, 13)
    ax.plot(d, 0.45 + 0.1 * np.log(d), 's-', color=GOAL, lw=2, label='הכפלת עומק בלבד')
    ax.set_xlabel('גורם המאמץ (חזרות או עומק יחסי)', fontsize=9)
    ax.set_ylabel('עוצמה לגילוי אפקט', fontsize=9)
    ax.legend(fontsize=8); ax.grid(alpha=0.25); ax.tick_params(labelsize=8)
    ax.set_ylim(0, 1.05)


@fig('I19-y2')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.0, 2.7))
    rng = np.random.default_rng(4)
    for a, title, sep in ((a1, 'אצווה מעורבבת בין הקבוצות', False),
                          (a2, 'אצווה מתואמת עם הקבוצה', True)):
        for gi, (c, m) in enumerate(((GIVEN, 'o'), (GOAL, 's'))):
            x = rng.normal(gi * 2.2 if not sep else gi * 4.0, 0.5, 6)
            y = rng.normal(0, 0.6, 6)
            if sep:
                y = y + gi * 2.5
            a.scatter(x, y, color=c, marker=m, s=40)
        a.set_title(title, fontsize=8.5); a.set_xticks([]); a.set_yticks([])
        a.set_xlabel('PC1', fontsize=8); a.set_ylabel('PC2', fontsize=8)
    a2.text(0.5, -0.32, 'כאן אי אפשר להפריד בין אפקט ביולוגי לאפקט טכני',
            transform=a2.transAxes, ha='center', fontsize=8, color=GOAL)


@fig('I19-y3')
def _():
    ax = canvas(6.4, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    _bx_iK(ax, 2.6, 2.5, 4.4, 0.7, 'ספירות גולמיות', GIVEN, 9)
    _bx_iK(ax, 8.4, 2.5, 4.4, 0.7, 'TPM או FPKM', KEY, 9)
    for i, s in enumerate(['ביטוי דיפרנציאלי', 'DESeq2 ו-edgeR', 'המודל מנרמל בעצמו']):
        ax.text(2.6, 1.8 - i * 0.42, s, ha='center', fontsize=8.5, color=INK)
    for i, s in enumerate(['השוואת גנים בדגימה', 'מפות חום ותצוגה', 'לא להזין למודל ספירות']):
        ax.text(8.4, 1.8 - i * 0.42, s, ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.3, 'הזנת TPM למודל ספירות מפרה את הנחות המודל ומניבה ערכי p שגויים',
            ha='center', fontsize=8.5, color=GOAL)
