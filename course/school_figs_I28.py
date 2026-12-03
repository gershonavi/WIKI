# Bioinformatics degree, unit 28: single-cell genomics
from matplotlib.patches import FancyBboxPatch as _Bx_iU, Rectangle as _R_iU, Circle as _C_iU


def _bx_iU(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_iU((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


@fig('I28-a')
def _():
    ax = canvas(6.4, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    ax.add_patch(_C_iU((2.6, 2.2), 1.0, fc=GR, alpha=0.18, ec=GR, lw=1.3))
    ax.text(2.6, 2.2, 'ממוצע', ha='center', va='center', fontsize=9, color=INK)
    ax.text(2.6, 0.9, 'ריצוף רקמה שלמה', ha='center', fontsize=8.5, color=GR)
    rng = np.random.default_rng(3)
    for c, (mx, my) in zip((GIVEN, KEY, AUX), ((7.0, 2.6), (8.4, 2.0), (7.4, 1.5))):
        for _ in range(7):
            ax.add_patch(_C_iU((mx + rng.normal(0, 0.35), my + rng.normal(0, 0.28)),
                               0.17, fc=c, alpha=0.6, ec=c, lw=0.8))
    ax.text(7.8, 0.9, 'ריצוף תא בודד', ha='center', fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.4, 'הממוצע יכול להסתיר שלוש אוכלוסיות שונות לגמרי',
            ha='center', fontsize=8.5, color=INK)


@fig('I28-b')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    rng = np.random.default_rng(10)
    counts = rng.negative_binomial(0.25, 0.25, 4000)
    ax.hist(np.minimum(counts, 25), bins=np.arange(0, 27) - 0.5, color=GIVEN, alpha=0.8)
    ax.set_xlabel('ספירות לגן בתא', fontsize=9); ax.set_ylabel('מספר מקרים', fontsize=9)
    ax.tick_params(labelsize=8); ax.grid(alpha=0.2, axis='y')
    ax.set_title('רוב התאים באפס — דלילות של מעל 90%', fontsize=9)


@fig('I28-c')
def _():
    ax = canvas(6.6, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.0); ax.set_aspect('auto')
    steps = ['בקרת\nאיכות', 'נרמול', 'גנים\nמשתנים', 'PCA', 'גרף\nשכנים', 'קלסטרינג']
    cs = [GR, GIVEN, GIVEN, KEY, KEY, GOAL]
    for i, (s, c) in enumerate(zip(steps, cs)):
        _bx_iU(ax, 1.0 + i * 1.85, 2.0, 1.6, 0.9, s, c, 7.5)
        if i:
            ax.annotate('', xy=(0.25 + i * 1.85, 2.0), xytext=(0.0 + i * 1.85, 2.0),
                        arrowprops=dict(arrowstyle='->', color=GR, lw=1.2))
    ax.text(5.5, 0.9, 'הקלסטרינג נעשה על רכיבי PCA, לא על UMAP', ha='center',
            fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.35, 'ו-UMAP משמש רק כקנבס לצביעת התוצאה', ha='center',
            fontsize=8, color=INK)


@fig('I28-e1')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.8))
    rng = np.random.default_rng(15)
    clusters = [((-4, 3), 90, GIVEN, 'תאי T'), ((3.5, 3.6), 70, KEY, 'תאי B'),
                ((0, -2.5), 110, AUX, 'מונוציטים'), ((5, -1.0), 50, GOAL, 'NK')]
    for (mx, my), n, c, lab in clusters:
        x = rng.normal(mx, 1.0, n); y = rng.normal(my, 0.9, n)
        ax.scatter(x, y, s=7, color=c, alpha=0.75, label=lab)
    ax.set_xticks([]); ax.set_yticks([])
    ax.set_xlabel('UMAP 1', fontsize=9); ax.set_ylabel('UMAP 2', fontsize=9)
    ax.legend(fontsize=7.5, markerscale=2, loc='upper left')


@fig('I28-e2')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.06, 1)
    rows = [('מספר גנים נמוך מאוד', 'טיפה ריקה או תא מת', GOAL),
            ('מספר גנים גבוה חריג', 'דופלט — שני תאים בטיפה', GOAL),
            ('אחוז מיטוכונדריאלי גבוה', 'תא פגום', GOAL),
            ('ספירות נמוכות אך תקינות', 'תא קטן — לא לזרוק', AUX)]
    ax.text(0.5, 0.94, 'בקרת איכות ברמת התא', ha='center', fontsize=9.5, color=INK)
    for i, (a, b, c) in enumerate(rows):
        y = 0.73 - i * 0.19
        ax.text(0.05, y, a, fontsize=8.5, color=INK, va='center')
        ax.text(0.52, y, '→', fontsize=9, color=GR, va='center')
        ax.text(0.58, y, b, fontsize=8.5, color=c, va='center')
    ax.text(0.5, -0.03, 'ספים אגרסיביים מסירים דווקא את סוגי התאים הקטנים והנדירים',
            ha='center', fontsize=8, color=GOAL)


@fig('I28-y1')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.0, 2.7))
    rng = np.random.default_rng(19)
    for a, nn, title in ((a1, 0.4, 'שכנים מעטים'), (a2, 1.4, 'שכנים רבים')):
        for (mx, my), c in zip(((-2.5, 1.5), (2.5, 1.2), (0, -2)), (GIVEN, KEY, AUX)):
            x = rng.normal(mx, 0.75 * nn + 0.4, 70)
            y = rng.normal(my, 0.7 * nn + 0.4, 70)
            a.scatter(x, y, s=6, color=c, alpha=0.8)
        a.set_xticks([]); a.set_yticks([]); a.set_title(title, fontsize=9)
    a1.set_xlabel('UMAP 1', fontsize=8.5); a2.set_xlabel('UMAP 1', fontsize=8.5)


@fig('I28-y2')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    t = np.linspace(0, 10, 200)
    g1 = 1 / (1 + np.exp((t - 3) * 1.4))
    g2 = np.exp(-((t - 5) / 1.4) ** 2)
    g3 = 1 / (1 + np.exp(-(t - 7) * 1.4))
    ax.plot(t, g1, color=GIVEN, lw=2, label='גן מצב מוצא')
    ax.plot(t, g2, color=KEY, lw=2, label='גן מעבר')
    ax.plot(t, g3, color=GOAL, lw=2, label='גן מצב סופי')
    ax.set_xlabel('פסאודו-זמן', fontsize=9); ax.set_ylabel('ביטוי', fontsize=9)
    ax.legend(fontsize=8); ax.grid(alpha=0.25); ax.tick_params(labelsize=8)


@fig('I28-y3')
def _():
    ax = canvas(6.4, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    ax.text(2.8, 2.9, 'מה אפשר להסיק', ha='center', fontsize=9, color=AUX)
    for i, s in enumerate(['אילו סוגי תאים יש', 'אילו גנים מבדילים ביניהם',
                           'סדר אפשרי לאורך תהליך']):
        ax.text(2.8, 2.3 - i * 0.45, s, ha='center', fontsize=8.5, color=INK)
    ax.text(8.2, 2.9, 'מה אי אפשר', ha='center', fontsize=9, color=GOAL)
    for i, s in enumerate(['מרחק בין אשכולות ב-UMAP', 'כיוון הזמן בלי סמן',
                           'סיבתיות בין גנים']):
        ax.text(8.2, 2.3 - i * 0.45, s, ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.45, 'ניסוי תא בודד הוא תצלום — והסדר מוסק, לא נמדד',
            ha='center', fontsize=8.5, color=GOAL)


@fig('I28-y4')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    genes = ['CD3E', 'CD19', 'LYZ', 'NKG7', 'PPBP']
    clusters = ['אשכול 1', 'אשכול 2', 'אשכול 3', 'אשכול 4']
    M = np.array([[2.4, 0.1, 0.2, 0.3],
                  [0.1, 2.6, 0.1, 0.2],
                  [0.2, 0.2, 2.8, 0.4],
                  [0.5, 0.1, 0.2, 2.3],
                  [0.1, 0.1, 0.3, 0.2]])
    im = ax.imshow(M, cmap='Reds', aspect='auto')
    ax.set_xticks(range(4)); ax.set_xticklabels(clusters, fontsize=8)
    ax.set_yticks(range(5)); ax.set_yticklabels(genes, fontsize=8, family='monospace')
    f.colorbar(im, ax=ax, fraction=0.04, pad=0.02).ax.tick_params(labelsize=7)
    ax.set_title('סמנים ידועים לפי אשכול — PPBP אינו מזהה אף אחד', fontsize=8.5)
