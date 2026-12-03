# Bioinformatics degree, unit 20: functional genomics and enrichment
from matplotlib.patches import FancyBboxPatch as _Bx_iL, FancyArrowPatch as _Ar_iL, Rectangle as _R_iL, Circle as _C_iL


def _bx_iL(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_iL((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


def _ar_iL(ax, p, q, c=GR, lw=1.3, ls='-'):
    ax.add_patch(_Ar_iL(p, q, arrowstyle='-|>', mutation_scale=10, color=c, lw=lw,
                        linestyle=ls, shrinkA=3, shrinkB=3))


@fig('I20-a')
def _():
    ax = canvas(6.2, 2.8)
    ax.set_xlim(0, 10); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    ax.add_patch(_C_iL((3.6, 2.3), 1.7, fc=GIVEN, alpha=0.16, ec=GIVEN, lw=1.4))
    ax.add_patch(_C_iL((6.2, 2.3), 1.7, fc=KEY, alpha=0.16, ec=KEY, lw=1.4))
    ax.text(2.6, 3.6, 'הרשימה שנמצאה', ha='center', fontsize=8.5, color=GIVEN)
    ax.text(7.2, 3.6, 'קבוצת הגנים', ha='center', fontsize=8.5, color=KEY)
    ax.text(2.5, 2.3, 'n − k', ha='center', fontsize=9, color=INK)
    ax.text(7.3, 2.3, 'K − k', ha='center', fontsize=9, color=INK)
    ax.text(4.9, 2.3, 'k', ha='center', fontsize=11, color=GOAL)
    ax.text(5.0, 0.85, 'האם החפיפה k גדולה מהצפוי במקרה?', ha='center',
            fontsize=8.5, color=INK)
    ax.text(5.0, 0.35, 'מבחן פישר המדויק, או התפלגות היפרגאומטרית', ha='center',
            fontsize=8.5, color=GOAL)


@fig('I20-b')
def _():
    f, (a1, a2) = plt.subplots(2, 1, figsize=(5.6, 2.9),
                               gridspec_kw={'height_ratios': [3, 1]}, sharex=True)
    rng = np.random.default_rng(6)
    n = 400
    hits = np.sort(rng.choice(n, 35, replace=False, p=np.linspace(3, 0.2, n) / np.linspace(3, 0.2, n).sum()))
    score = np.zeros(n)
    inc = np.sqrt((n - len(hits)) / len(hits))
    dec = np.sqrt(len(hits) / (n - len(hits)))
    run = 0.0
    for i in range(n):
        run += inc if i in hits else -dec
        score[i] = run
    score = score / np.abs(score).max()
    a1.plot(score, color=GOAL, lw=1.8)
    a1.axhline(0, color=GR, lw=0.8)
    a1.scatter([np.argmax(score)], [score.max()], color=KEY, zorder=4, s=30)
    a1.text(np.argmax(score) + 8, score.max(), 'ציון ההעשרה', fontsize=8, color=KEY)
    a1.set_ylabel('ציון רץ', fontsize=8.5); a1.tick_params(labelsize=8)
    a2.vlines(hits, 0, 1, color=GIVEN, lw=1.0)
    a2.set_yticks([]); a2.set_xlabel('כל הגנים, מדורגים', fontsize=8.5)
    a2.tick_params(labelsize=8)


@fig('I20-c')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.8); ax.set_aspect('auto')
    _bx_iL(ax, 5.5, 3.3, 3.6, 0.6, 'תהליך ביולוגי', GIVEN, 8.5)
    for x, lab in ((2.6, 'מטבוליזם'), (5.5, 'תגובה לגירוי'), (8.4, 'מחזור התא')):
        _bx_iL(ax, x, 2.3, 2.6, 0.6, lab, AUX, 8)
        _ar_iL(ax, (5.5, 3.0), (x, 2.6))
    for x, lab in ((1.6, 'גליקוליזה'), (3.6, 'מחזור קרבס'), (7.4, 'מיטוזה'), (9.4, 'בקרת G1')):
        _bx_iL(ax, x, 1.2, 1.8, 0.55, lab, KEY, 7.5)
    for x0, xs in ((2.6, (1.6, 3.6)), (8.4, (7.4, 9.4))):
        for x in xs:
            _ar_iL(ax, (x0, 2.0), (x, 1.5))
    ax.text(5.5, 0.4, 'המונחים היררכיים וחופפים — ולכן הבדיקות אינן בלתי תלויות',
            ha='center', fontsize=8.5, color=GOAL)


@fig('I20-e1')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.08, 1)
    ax.text(0.5, 0.94, 'מבחן פישר: טבלת 2×2', ha='center', fontsize=9.5, color=INK)
    ax.text(0.42, 0.78, 'ברשימה', fontsize=8.5, color=GR, ha='center')
    ax.text(0.68, 0.78, 'לא ברשימה', fontsize=8.5, color=GR, ha='center')
    ax.text(0.22, 0.62, 'במסלול', fontsize=8.5, color=GR, ha='right')
    ax.text(0.22, 0.46, 'לא במסלול', fontsize=8.5, color=GR, ha='right')
    vals = [['12', '38'], ['188', '11,762']]
    for i in range(2):
        for j in range(2):
            ax.text(0.42 + j * 0.26, 0.62 - i * 0.16, vals[i][j], fontsize=10,
                    ha='center', color=(GOAL if i == 0 and j == 0 else INK))
    ax.text(0.5, 0.2, 'ברשימה 6% מהגנים במסלול, ברקע 1.6% — העשרה פי 3.8',
            ha='center', fontsize=8.5, color=GOAL)
    ax.text(0.5, 0.06, 'ואת המובהקות נותן מבחן פישר על הטבלה הזאת', ha='center',
            fontsize=8, color=INK)


@fig('I20-e2')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    terms = ['מסלול א', 'מסלול ב', 'מסלול ג', 'מסלול ד']
    wrong = [9.2, 7.8, 6.4, 5.1]
    right = [4.1, 1.2, 0.8, 2.6]
    y = np.arange(4); h = 0.36
    ax.barh(y - h / 2, wrong, h, color=GOAL, alpha=0.85, label='רקע = כל הגנום')
    ax.barh(y + h / 2, right, h, color=AUX, alpha=0.85, label='רקע = הגנים שנבדקו')
    ax.axvline(1.3, color=GR, ls='--', lw=1.2)
    ax.set_yticks(y); ax.set_yticklabels(terms, fontsize=8.5)
    ax.set_xlabel('−log10 של ערך p', fontsize=9)
    ax.legend(fontsize=8); ax.tick_params(labelsize=8); ax.grid(alpha=0.2, axis='x')


@fig('I20-y1')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.06, 1)
    rows = [('רקע שגוי', 'העשרות שקריות שיטתיות', GOAL),
            ('בלי תיקון לבדיקות מרובות', 'אלפי מונחים נבדקים', GOAL),
            ('הטיית ידע', 'מסלולים נחקרים יוצאים מועשרים', KEY),
            ('הטיית אורך גנים', 'גנים ארוכים מובהקים יותר', KEY),
            ('חפיפה בין קבוצות', 'התוצאות מתואמות', GR)]
    ax.text(0.5, 0.94, 'חמש מלכודות בניתוח העשרה', ha='center', fontsize=9.5, color=INK)
    for i, (a, b, c) in enumerate(rows):
        y = 0.75 - i * 0.165
        ax.text(0.05, y, a, fontsize=8.5, color=c, va='center')
        ax.text(0.44, y, '→', fontsize=9, color=GR, va='center')
        ax.text(0.50, y, b, fontsize=8.5, color=INK, va='center')


@fig('I20-y2')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.8))
    rng = np.random.default_rng(9)
    M = np.vstack([rng.normal(1.2, 0.4, (6, 4)), rng.normal(-1.0, 0.4, (6, 4))])
    M = np.hstack([M, -M + rng.normal(0, 0.3, M.shape)])
    im = ax.imshow(M, cmap='RdBu_r', vmin=-2, vmax=2, aspect='auto')
    ax.set_xticks(range(8))
    ax.set_xticklabels(['ב1', 'ב2', 'ב3', 'ב4', 'ט1', 'ט2', 'ט3', 'ט4'], fontsize=8)
    ax.set_yticks([]); ax.set_ylabel('גנים', fontsize=9)
    f.colorbar(im, ax=ax, fraction=0.04, pad=0.02).ax.tick_params(labelsize=7)
    ax.set_title('מפת חום על ערכים מתוקנן z לפי שורה', fontsize=9)


@fig('I20-y3')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    nodes = [(1.6, 2.6), (3.6, 2.6), (5.6, 2.6), (7.6, 3.0), (7.6, 2.1), (9.6, 2.6)]
    hot = {1, 2, 4}
    for i, (x, y) in enumerate(nodes):
        c = GOAL if i in hot else GR
        ax.add_patch(_C_iL((x, y), 0.34, fc=c, alpha=(0.5 if i in hot else 0.18), ec=c, lw=1.2))
    pairs = [(0, 1), (1, 2), (2, 3), (2, 4), (3, 5), (4, 5)]
    for a, b in pairs:
        ax.annotate('', xy=nodes[b], xytext=nodes[a],
                    arrowprops=dict(arrowstyle='->', color=GR, lw=1.1,
                                    shrinkA=12, shrinkB=12))
    ax.text(5.5, 1.3, 'הגנים שנמצאו מסומנים על גבי המסלול', ha='center',
            fontsize=8.5, color=INK)
    ax.text(5.5, 0.75, 'כך רואים אם הם מרוכזים בענף אחד או משני צדי צומת בקרה',
            ha='center', fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.25, 'וזה היתרון של מפת מסלול על רשימת מונחים שטוחה', ha='center',
            fontsize=8, color=AUX)
