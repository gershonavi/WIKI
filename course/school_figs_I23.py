# Bioinformatics degree, unit 23: systems biology and networks
from matplotlib.patches import FancyBboxPatch as _Bx_iP, Circle as _C_iP


def _bx_iP(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_iP((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


def _net_iP(ax, pos, edges, hot=(), c=GIVEN, hotc=GOAL, r=0.26):
    for a, b in edges:
        ax.plot([pos[a][0], pos[b][0]], [pos[a][1], pos[b][1]], color=GR, lw=1.0, zorder=1)
    for k, (x, y) in pos.items():
        col = hotc if k in hot else c
        ax.add_patch(_C_iP((x, y), r, fc=col, alpha=(0.6 if k in hot else 0.25),
                           ec=col, lw=1.2, zorder=3))


@fig('I23-a')
def _():
    ax = canvas(6.6, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    kinds = [('אינטראקציות\nחלבונים', GIVEN, 1.6), ('בקרת\nשעתוק', KEY, 4.0),
             ('מסלולים\nמטבוליים', AUX, 6.4), ('קו-אקספרסיה', GOAL, 8.8)]
    for lab, c, x in kinds:
        _bx_iP(ax, x, 2.3, 2.1, 0.95, lab, c, 8)
    ax.text(5.5, 1.3, 'בכל רשת: הצמתים והקשתות מייצגים דברים שונים לגמרי',
            ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.75, 'קו-אקספרסיה מודדת מתאם — ולא אינטראקציה', ha='center',
            fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.25, 'ולכן שאלה ראשונה בכל ניתוח רשת: מה הקשת אומרת',
            ha='center', fontsize=8, color=AUX)


@fig('I23-b')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.0, 2.7))
    rng = np.random.default_rng(8)
    deg = np.floor(1 + (rng.pareto(1.6, 4000) * 3))
    bins = np.arange(1, 60)
    h, _ = np.histogram(deg, bins=bins)
    a1.bar(bins[:-1], h, color=GIVEN, alpha=0.8)
    a1.set_xlim(0, 40); a1.set_xlabel('דרגה', fontsize=8.5)
    a1.set_ylabel('מספר צמתים', fontsize=8.5); a1.tick_params(labelsize=8)
    a1.set_title('רוב הצמתים בדרגה נמוכה', fontsize=8.5)
    nz = h > 0
    a2.loglog(bins[:-1][nz], h[nz], 'o', color=GOAL, ms=4)
    a2.set_xlabel('דרגה', fontsize=8.5); a2.set_ylabel('מספר צמתים', fontsize=8.5)
    a2.tick_params(labelsize=8); a2.grid(alpha=0.25, which='both')
    a2.set_title('זנב כבד — ומעטים בדרגה גבוהה מאוד', fontsize=8.5)


@fig('I23-c')
def _():
    ax = canvas(6.6, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    pos = {i: p for i, p in enumerate([(1.0, 2.6), (1.0, 1.6), (2.1, 2.1), (3.3, 2.1),
                                       (4.5, 2.1), (5.6, 2.6), (5.6, 1.6)])}
    edges = [(0, 2), (1, 2), (2, 3), (3, 4), (4, 5), (4, 6), (5, 6)]
    _net_iP(ax, pos, edges, hot={3}, c=GIVEN, hotc=GOAL)
    ax.text(3.3, 1.35, 'דרגה 2 בלבד', ha='center', fontsize=8, color=GOAL)
    ax.text(3.3, 3.2, 'אבל כל מסלול בין שני הצדדים עובר דרכו', ha='center',
            fontsize=8.5, color=GOAL)
    ax.text(8.6, 2.6, 'דרגה — כמה שכנים', ha='center', fontsize=8.5, color=GIVEN)
    ax.text(8.6, 2.1, 'תיווך — צוואר בקבוק', ha='center', fontsize=8.5, color=GOAL)
    ax.text(8.6, 1.6, 'קרבה — התפשטות אות', ha='center', fontsize=8.5, color=KEY)
    ax.text(8.6, 1.1, 'וקטור עצמי — חשוב בין חשובים', ha='center', fontsize=8.5, color=AUX)
    ax.text(5.5, 0.4, 'אין מידה "נכונה" — כל אחת מגדירה חשיבות אחרת', ha='center',
            fontsize=8.5, color=INK)


@fig('I23-e1')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    rng = np.random.default_rng(12)
    pos, edges = {}, []
    centers = [(2.4, 2.3), (5.6, 2.6), (8.6, 2.0)]
    idx = 0
    groups = []
    for cx, cy in centers:
        g = []
        for _ in range(5):
            pos[idx] = (cx + rng.normal(0, 0.55), cy + rng.normal(0, 0.45))
            g.append(idx); idx += 1
        groups.append(g)
        for i in range(len(g)):
            for j in range(i + 1, len(g)):
                if rng.random() < 0.75:
                    edges.append((g[i], g[j]))
    edges += [(groups[0][0], groups[1][0]), (groups[1][2], groups[2][1])]
    _net_iP(ax, pos, edges, c=GIVEN, r=0.2)
    for (cx, cy), c in zip(centers, (GIVEN, KEY, GOAL)):
        ax.add_patch(_C_iP((cx, cy), 1.15, fc=c, alpha=0.07, ec=c, lw=1.1, ls='--'))
    ax.text(5.5, 0.6, 'מודולים: קשרים צפופים בפנים, דלילים בחוץ', ha='center',
            fontsize=8.5, color=INK)
    ax.text(5.5, 0.15, 'ומודול הוא השערה — לא ממצא; מאששים בהעשרה ובמערך בלתי תלוי',
            ha='center', fontsize=8, color=GOAL)


@fig('I23-e2')
def _():
    ax = canvas(6.2, 2.6)
    ax.set_xlim(0, 10); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    pos = {i: p for i, p in enumerate([(2.0, 2.4), (2.6, 1.6), (3.6, 2.4),
                                       (4.2, 1.5), (5.2, 2.1), (6.2, 1.7)])}
    edges = [(0, 1), (0, 2), (1, 3), (2, 4), (3, 4), (4, 5), (2, 3)]
    _net_iP(ax, pos, edges, hot={5}, c=AUX, hotc=GOAL)
    ax.text(6.2, 1.1, 'חלבון לא מאופיין', ha='center', fontsize=8, color=GOAL)
    ax.text(3.0, 3.0, 'מודול בעל תפקוד ידוע', ha='center', fontsize=8.5, color=AUX)
    ax.text(5.0, 0.55, 'אם הוא מקושר למודול — סביר שתפקודו דומה', ha='center',
            fontsize=8.5, color=INK)
    ax.text(5.0, 0.15, 'וזו הסקה שימושית, שאינה הוכחה', ha='center', fontsize=8, color=GOAL)


@fig('I23-y1')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    rng = np.random.default_rng(14)
    pubs = 10 ** rng.uniform(0, 3.2, 300)
    deg = pubs ** 0.55 * np.exp(rng.normal(0, 0.4, 300))
    ax.loglog(pubs, deg, '.', color=GOAL, ms=5, alpha=0.7)
    ax.set_xlabel('מספר הפרסומים על החלבון', fontsize=9)
    ax.set_ylabel('דרגה ברשת', fontsize=9)
    ax.grid(alpha=0.25, which='both'); ax.tick_params(labelsize=8)
    ax.set_title('הרשת מייצגת מה שנבדק, לא מה שקיים', fontsize=9)


@fig('I23-y2')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.06, 1)
    steps = [('מטריצת ביטוי', GIVEN), ('מתאם בין גנים', GIVEN),
             ('מודולים', KEY), ('גן ייצוגי למודול', AUX),
             ('מתאם מודול–תכונה', GOAL)]
    for i, (s, c) in enumerate(steps):
        y = 0.82 - i * 0.17
        ax.text(0.1, y, s, fontsize=9, color=c, va='center')
        if i < len(steps) - 1:
            ax.annotate('', xy=(0.07, y - 0.13), xytext=(0.07, y - 0.03),
                        arrowprops=dict(arrowstyle='->', color=GR, lw=1.2))
    ax.text(0.62, 0.55, 'עשרות אלפי גנים\nמצטמצמים לעשרות מודולים',
            ha='center', fontsize=8.5, color=INK)
    ax.text(0.62, 0.3, 'ולכן בעיית הבדיקות המרובות\nקטנה בסדרי גודל',
            ha='center', fontsize=8.5, color=GOAL)


@fig('I23-y3')
def _():
    ax = canvas(6.4, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    uses = [('ניבוי תפקוד', GIVEN, 1.8), ('גנים של מחלות', KEY, 4.4),
            ('מטרות לתרופות', AUX, 7.0), ('רה-פרופיל', GOAL, 9.4)]
    for lab, c, x in uses:
        _bx_iP(ax, x, 2.2, 2.2, 0.75, lab, c, 8.5)
    ax.text(5.5, 1.2, 'גנים של אותה מחלה נוטים להיות שכנים ברשת', ha='center',
            fontsize=8.5, color=INK)
    ax.text(5.5, 0.65, 'וזו ההנחה שעליה נשענת "רפואת רשתות"', ha='center',
            fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.2, 'שימו לב: הנחה, ולא חוק', ha='center', fontsize=8, color=AUX)
