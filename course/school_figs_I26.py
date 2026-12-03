# Bioinformatics degree, unit 26: population genomics and GWAS
from matplotlib.patches import FancyBboxPatch as _Bx_iS, Rectangle as _R_iS


def _bx_iS(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_iS((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


@fig('I26-a')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.7))
    rng = np.random.default_rng(5)
    pos, logp, cols = [], [], []
    x0 = 0
    for ch in range(1, 23):
        n = int(400 * (1.2 - ch / 30))
        p = x0 + np.sort(rng.uniform(0, n, n))
        lp = -np.log10(rng.uniform(0, 1, n))
        if ch in (2, 6, 11, 16):
            k = rng.integers(50, n - 50)
            lp[k - 6:k + 6] += np.linspace(2, 9, 12)[::1] * rng.uniform(0.7, 1.4)
        pos.append(p); logp.append(lp)
        cols.append(GIVEN if ch % 2 else GR)
        x0 += n + 30
    for p, lp, c in zip(pos, logp, cols):
        ax.scatter(p, lp, s=3, color=c, alpha=0.75)
    ax.axhline(-np.log10(5e-8), color=GOAL, ls='--', lw=1.3)
    ax.text(50, -np.log10(5e-8) + 0.4, 'סף מובהקות גנומי', fontsize=8, color=GOAL)
    ax.set_xticks([]); ax.set_xlabel('מקום בגנום, לפי כרומוזום', fontsize=9)
    ax.set_ylabel('−log10 של ערך p', fontsize=9); ax.tick_params(labelsize=8)


@fig('I26-b')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    rng = np.random.default_rng(3)
    for (mx, my), c, lab in (((-1.6, 0.8), GIVEN, 'אוכלוסייה א'),
                             ((1.4, 0.3), KEY, 'אוכלוסייה ב'),
                             ((0.1, -1.5), AUX, 'אוכלוסייה ג')):
        ax.scatter(rng.normal(mx, 0.45, 60), rng.normal(my, 0.4, 60),
                   s=14, color=c, alpha=0.8, label=lab)
    ax.set_xlabel('PC1', fontsize=9); ax.set_ylabel('PC2', fontsize=9)
    ax.legend(fontsize=8); ax.tick_params(labelsize=8); ax.grid(alpha=0.2)
    ax.set_title('רכיבים עיקריים על גנוטיפים משחזרים גאוגרפיה', fontsize=9)


@fig('I26-c')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    d = np.linspace(0, 500, 200)
    for hl, c, lab in ((40, GIVEN, 'אוכלוסייה עם צוואר בקבוק'),
                       (12, GOAL, 'אוכלוסייה גדולה וותיקה')):
        ax.plot(d, np.exp(-d / hl), color=c, lw=2, label=lab)
    ax.set_xlabel('מרחק בין אתרים (ק״ב)', fontsize=9)
    ax.set_ylabel('תיאום r²', fontsize=9)
    ax.legend(fontsize=8); ax.grid(alpha=0.25); ax.tick_params(labelsize=8)


@fig('I26-e1')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.06, 1)
    ax.text(0.5, 0.94, 'מניין מגיע הסף 5×10⁻⁸', ha='center', fontsize=9.5, color=INK)
    rows = [('מספר הווריאנטים הנפוצים', 'כ-10 מיליון'),
            ('בגלל תיאום, מספר הבדיקות האפקטיבי', 'כמיליון'),
            ('תיקון בונפרוני', '0.05 / 10⁶'),
            ('התוצאה', '5×10⁻⁸')]
    for i, (a, b) in enumerate(rows):
        y = 0.74 - i * 0.18
        ax.text(0.06, y, a, fontsize=8.5, color=INK, va='center')
        ax.text(0.64, y, b, fontsize=9, color=(GOAL if i == 3 else GIVEN), va='center')
    ax.text(0.5, -0.02, 'הסף הזה הוא שהציל את התחום מכשלונות מחקרי גן-מועמד',
            ha='center', fontsize=8, color=AUX)


@fig('I26-e2')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    rng = np.random.default_rng(13)
    x = np.linspace(0, 300, 300)
    lp = -np.log10(rng.uniform(0.02, 1, 300))
    peak = np.exp(-((x - 150) / 18) ** 2) * 11
    lp = np.maximum(lp, peak + rng.normal(0, 0.6, 300))
    ax.scatter(x, lp, s=10, color=GR, alpha=0.7)
    sel = (x > 125) & (x < 175)
    ax.scatter(x[sel], lp[sel], s=16, color=GOAL)
    ax.axhline(-np.log10(5e-8), color=GIVEN, ls='--', lw=1.2)
    ax.set_xlabel('מקום בלוקוס (ק״ב)', fontsize=9)
    ax.set_ylabel('−log10 של ערך p', fontsize=9)
    ax.tick_params(labelsize=8); ax.grid(alpha=0.2)
    ax.set_title('כל הווריאנטים בבלוק מובהקים — מי הסיבתי?', fontsize=9)


@fig('I26-y1')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    rng = np.random.default_rng(2)
    pgs = rng.normal(0, 1, 6000)
    risk = 1 / (1 + np.exp(-(pgs * 0.75 - 2.2)))
    bins = np.linspace(-3, 3, 11)
    idx = np.digitize(pgs, bins)
    xs, ys = [], []
    for b in range(1, len(bins)):
        m = idx == b
        if m.sum() > 10:
            xs.append((bins[b - 1] + bins[b]) / 2); ys.append(risk[m].mean() * 100)
    ax.plot(xs, ys, 'o-', color=GIVEN, lw=2)
    ax.set_xlabel('ציון פוליגני (סטיות תקן)', fontsize=9)
    ax.set_ylabel('שיעור חולים (%)', fontsize=9)
    ax.grid(alpha=0.25); ax.tick_params(labelsize=8)


@fig('I26-y2')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    pops = ['אירופי', 'דרום אסייתי', 'מזרח אסייתי', 'אפריקאי']
    acc = [1.0, 0.75, 0.62, 0.42]
    ax.barh(pops, acc, color=[AUX, GIVEN, KEY, GOAL], alpha=0.85)
    for i, v in enumerate(acc):
        ax.text(v + 0.015, i, f'{v:.0%}', va='center', fontsize=8.5, color=INK)
    ax.set_xlim(0, 1.15)
    ax.set_xlabel('דיוק יחסי של ציון שאומן באוכלוסייה אירופית', fontsize=9)
    ax.tick_params(labelsize=8.5); ax.grid(alpha=0.2, axis='x')


@fig('I26-y3')
def _():
    ax = canvas(6.4, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    ax.text(2.8, 2.9, 'מה GWAS כן נותן', ha='center', fontsize=9, color=AUX)
    for i, s in enumerate(['לוקוסים מתואמים', 'אסמכתה גנטית למטרה', 'ציון פוליגני']):
        ax.text(2.8, 2.3 - i * 0.45, s, ha='center', fontsize=8.5, color=INK)
    ax.text(8.2, 2.9, 'מה הוא לא נותן', ha='center', fontsize=9, color=GOAL)
    for i, s in enumerate(['את הווריאנט הסיבתי', 'את הגן הסיבתי', 'מנגנון או סיבתיות']):
        ax.text(8.2, 2.3 - i * 0.45, s, ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.45, 'ולכן אחרי GWAS באים מיפוי עדין, נתונים תפקודיים ורנדומיזציה מנדליאנית',
            ha='center', fontsize=8.5, color=INK)
