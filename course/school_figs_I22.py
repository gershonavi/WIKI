# Bioinformatics degree, unit 22: docking and drug design
from matplotlib.patches import FancyBboxPatch as _Bx_iN, FancyArrowPatch as _Ar_iN, Polygon as _P_iN, Circle as _C_iN


def _bx_iN(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_iN((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


def _ar_iN(ax, p, q, c=GR, lw=1.3, ls='-'):
    ax.add_patch(_Ar_iN(p, q, arrowstyle='-|>', mutation_scale=10, color=c, lw=lw,
                        linestyle=ls, shrinkA=3, shrinkB=3))


def _pocket_iN(ax, cx, cy, c=GIVEN):
    th = np.linspace(0.35 * np.pi, 1.65 * np.pi, 120)
    ax.plot(cx + 1.1 * np.cos(th), cy + 0.9 * np.sin(th), color=c, lw=2.4)


@fig('I22-a')
def _():
    ax = canvas(6.4, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    _pocket_iN(ax, 3.0, 2.0)
    ax.text(3.0, 0.95, 'כיס קישור בחלבון', ha='center', fontsize=8.5, color=GIVEN)
    for dx, dy in ((0, 0), (0.42, 0.18), (-0.38, 0.22)):
        ax.add_patch(_C_iN((7.6 + dx, 2.1 + dy), 0.2, fc=GOAL, alpha=0.6, ec=GOAL, lw=1.0))
    ax.text(7.6, 0.95, 'ליגנד — מולקולה קטנה', ha='center', fontsize=8.5, color=GOAL)
    _ar_iN(ax, (6.4, 2.1), (4.4, 2.1), KEY, 1.6)
    ax.text(5.4, 2.55, 'עגינה', ha='center', fontsize=8.5, color=KEY)
    ax.text(5.5, 0.35, 'השאלה: באיזו תנוחה, ובאיזו עוצמה', ha='center', fontsize=8.5, color=INK)


@fig('I22-b')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    _bx_iN(ax, 2.8, 2.9, 4.2, 0.7, 'אלגוריתם חיפוש', GIVEN, 9)
    for i, s in enumerate(['3 הזזות + 3 סיבובים', 'ועוד אחת לכל קשר מסתובב',
                           'מרחב עצום → חיפוש היוריסטי']):
        ax.text(2.8, 2.25 - i * 0.45, s, ha='center', fontsize=8.5, color=INK)
    _bx_iN(ax, 8.2, 2.9, 4.2, 0.7, 'פונקציית ניקוד', GOAL, 9)
    for i, s in enumerate(['מדרגת כל תנוחה', 'אומדת אנרגיה חופשית בקירוב',
                           'זו החוליה החלשה']):
        ax.text(8.2, 2.25 - i * 0.45, s, ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.5, 'חיפוש טוב עם ניקוד גרוע יחזיר את התנוחה הלא נכונה בביטחון',
            ha='center', fontsize=8.5, color=GOAL)


@fig('I22-c')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.8))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.05, 1)
    levels = [('ספרייה: מיליארדי מולקולות', 0.94, GR),
              ('סינון כימי מקדים', 0.74, GIVEN),
              ('עגינה מהירה', 0.56, GIVEN),
              ('עגינה מדויקת', 0.40, KEY),
              ('MM-GBSA', 0.26, AUX),
              ('FEP — יקר ומדויק', 0.12, GOAL)]
    for i, (lab, y, c) in enumerate(levels):
        w = 0.78 - i * 0.12
        ax.add_patch(_P_iN([[0.5 - w / 2, y - 0.055], [0.5 + w / 2, y - 0.055],
                            [0.5 + w / 2 - 0.05, y + 0.055], [0.5 - w / 2 + 0.05, y + 0.055]],
                           closed=True, fc=c, alpha=0.2, ec=c, lw=1.2))
        ax.text(0.5, y, lab, ha='center', va='center', fontsize=8.5, color=INK)
    ax.text(0.5, -0.02, 'ככל שיורדים — פחות מולקולות, חישוב יקר ומדויק יותר',
            ha='center', fontsize=8, color=GOAL)


@fig('I22-e1')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    terms = ['ואן דר ואלס', 'אלקטרוסטטיקה', 'קשרי מימן', 'הידרופובי', 'עיוות הליגנד', 'אנטרופיה']
    good = [-4.2, -1.8, -2.4, -3.1, 1.6, 2.5]
    cols = [AUX if v < 0 else GOAL for v in good]
    ax.barh(terms, good, color=cols, alpha=0.85)
    ax.axvline(0, color=GR, lw=1)
    ax.set_xlabel('תרומה לאנרגיה (יחידות שרירותיות)', fontsize=9)
    ax.tick_params(labelsize=8.5); ax.grid(alpha=0.2, axis='x')
    ax.set_title('האיברים המחושבים — והשניים הקשים הם מים ואנטרופיה', fontsize=8.5)


@fig('I22-e2')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.0, 2.7))
    rng = np.random.default_rng(2)
    rmsd = np.abs(rng.normal(1.1, 0.8, 60))
    a1.hist(rmsd, bins=14, color=AUX, alpha=0.8)
    a1.axvline(2.0, color=GOAL, ls='--', lw=1.4)
    a1.set_xlabel('RMSD של התנוחה (Å)', fontsize=8.5)
    a1.set_ylabel('מספר מקרים', fontsize=8.5)
    a1.set_title('שחזור תנוחה — מצליח', fontsize=8.5); a1.tick_params(labelsize=8)
    exp = rng.uniform(4, 11, 60)
    pred = exp * 0.25 + rng.normal(6, 1.3, 60)
    a2.scatter(exp, pred, s=18, color=GOAL, alpha=0.8)
    a2.set_xlabel('זיקה מדודה', fontsize=8.5); a2.set_ylabel('ציון עגינה', fontsize=8.5)
    a2.set_title('דירוג זיקות — נכשל', fontsize=8.5); a2.tick_params(labelsize=8)
    a2.grid(alpha=0.2)


@fig('I22-y1')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    x = np.linspace(0, 1, 100)
    ax.plot(x, x, color=GR, ls='--', lw=1.4, label='מקרי')
    ax.plot(x, 1 - (1 - x) ** 3.2, color=GIVEN, lw=2, label='סינון סביר')
    ax.plot(x, 1 - (1 - x) ** 9.0, color=AUX, lw=2, label='סינון טוב')
    ax.set_xlabel('שיעור הספרייה שנבדק', fontsize=9)
    ax.set_ylabel('שיעור הפעילים שנמצאו', fontsize=9)
    ax.legend(fontsize=8); ax.grid(alpha=0.25); ax.tick_params(labelsize=8)


@fig('I22-y2')
def _():
    ax = canvas(6.4, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    _pocket_iN(ax, 2.8, 2.0, GR)
    ax.text(2.8, 0.95, 'כיס פנוי', ha='center', fontsize=8.5, color=GR)
    th = np.linspace(0.3 * np.pi, 1.7 * np.pi, 120)
    ax.plot(7.6 + 1.35 * np.cos(th), 2.0 + 1.1 * np.sin(th), color=GOAL, lw=2.4)
    for dx, dy in ((0, 0), (0.45, 0.2), (-0.4, 0.25)):
        ax.add_patch(_C_iN((7.6 + dx, 2.0 + dy), 0.2, fc=GOAL, alpha=0.6, ec=GOAL, lw=1.0))
    ax.text(7.6, 0.95, 'הכיס נפתח סביב הליגנד', ha='center', fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.4, 'ברוב השיטות המטרה קבועה — והיא בפועל גמישה', ha='center',
            fontsize=8.5, color=INK)


@fig('I22-y3')
def _():
    ax = canvas(6.6, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.0); ax.set_aspect('auto')
    steps = ['זיהוי\nמטרה', 'מציאת\nלהיט', 'מלהיט\nלמוביל', 'פרה-\nקליניקה', 'קליניקה']
    cs = [GIVEN, AUX, KEY, GR, GOAL]
    for i, (s, c) in enumerate(zip(steps, cs)):
        _bx_iN(ax, 1.1 + i * 2.2, 2.0, 1.8, 0.95, s, c, 7.5)
        if i:
            _ar_iN(ax, (0.2 + i * 2.2, 2.0), (0.3 + i * 2.2, 2.0))
    ax.text(5.5, 0.85, 'עשר עד חמש עשרה שנה, ורוב המועמדים נושרים', ha='center',
            fontsize=8.5, color=INK)
    ax.text(5.5, 0.35, 'ורוב הכשלים אינם בזיקה למטרה אלא ביעילות וברעילות',
            ha='center', fontsize=8.5, color=GOAL)
