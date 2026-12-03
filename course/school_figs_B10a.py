# Biotechnology grade 10, lessons 1-4. Uses helpers from school_figs_B09a.py
from matplotlib.patches import Circle as _C10, Rectangle as _R10, Ellipse as _E10, FancyBboxPatch as _F10


def _flow(ax, steps, y=0, w=1.6, gap=0.45, h=0.8, size=8, cols=None):
    cols = cols or [GIVEN, AUX, KEY, GOAL, PURP, GR]
    x = 0
    for i, s in enumerate(steps):
        _bx(ax, x, y, w, h, cols[i % len(cols)], s, size=size)
        if i < len(steps) - 1:
            ax.annotate('', (x + w + gap - 0.03, y + h / 2), (x + w + 0.03, y + h / 2), arrowprops=dict(arrowstyle='-|>', color=GR))
        x += w + gap
    return x


def _plate(ax, x, y, r, n, seed=0, c='#d4a72c', label='', size=8):
    ax.add_patch(_C10((x, y), r, fc='#fff8e1', ec=GR, lw=1.2))
    rng = np.random.default_rng(seed)
    k = 0
    while k < n:
        px, py = rng.uniform(-r, r, 2)
        if px * px + py * py < (r * 0.9) ** 2:
            ax.add_patch(_C10((x + px, y + py), r * 0.035, fc=c, ec='none')); k += 1
    if label:
        ax.text(x, y - r - 0.15, label, ha='center', va='top', fontsize=size)


# ---------- B10-01 ----------
@fig('B10-01-a')
def _():
    f, ax = plt.subplots(figsize=(5.8, 1.9))
    ev = [(-6000, 'בירה ולחם', GR), (1857, 'פסטר: תסיסה\nבידי שמרים', GIVEN), (1928, 'פלמינג:\nפניצילין', AUX), (1953, 'הסליל\nהכפול', KEY), (1973, 'DNA\nרקומביננטי', GOAL), (1982, 'אינסולין\nרקומביננטי', GOAL), (2012, 'CRISPR', PURP)]
    xs = [0, 1.6, 2.6, 3.6, 4.6, 5.6, 6.8]
    ax.plot([-0.3, 7.2], [0, 0], color=GR, lw=1)
    for x, (yr, s, c) in zip(xs, ev):
        ax.scatter([x], [0], s=40, color=c, zorder=5); ax.text(x, 0.18, s, ha='center', va='bottom', fontsize=7)
        ax.text(x, -0.18, 'לפני אלפי שנים' if yr < 0 else str(yr), ha='center', va='top', fontsize=7, color=c)
    ax.set_xlim(-0.6, 7.4); ax.set_ylim(-0.6, 1.2); ax.axis('off')


@fig('B10-01-b')
def _():
    ax = canvas(5.8, 1.6); _lim(ax, -0.2, 9.8, -0.6, 1.1)
    _flow(ax, ['אורגניזם\nומצע גידול', 'ביוריאקטור', 'מיצוי וטיהור', 'בקרת איכות', 'מוצר'], w=1.55, gap=0.45, size=8)
    ax.text(1.6, -0.45, 'שלב עליון (upstream)', ha='center', fontsize=8, color=GIVEN); ax.text(5.9, -0.45, 'שלב תחתון (downstream)', ha='center', fontsize=8, color=KEY)


@fig('B10-01-e1')
def _():
    ax = canvas(5.4, 2.2); _lim(ax, -0.2, 8.4, -0.4, 2.4)
    for i, (t, c, item) in enumerate((('אדומה: רפואה', GOAL, 'אינסולין'), ('ירוקה: חקלאות', AUX, 'תירס Bt'), ('לבנה: תעשייה', GR, 'אנזימי כביסה'), ('כחולה: ים', GIVEN, 'אומגה 3 מאצות'))):
        x = i * 2.1
        _bx(ax, x, 0.9, 1.9, 1.2, c, '', a=0.15)
        ax.text(x + 0.95, 1.8, t, ha='center', fontsize=8, color=c); ax.text(x + 0.95, 1.25, item, ha='center', fontsize=9)


@fig('B10-01-e2')
def _():
    ax = canvas(5.8, 1.6); _lim(ax, -0.2, 9.8, -0.4, 1.1)
    _flow(ax, ['1. בחירת זן\nמייצר', '2. הכנת מצע\nועיקור', '3. גידול\nבביוריאקטור', '4. הפרדת\nתאים', '5. טיהור\nהאנזים'], w=1.55, gap=0.45, size=7)


@fig('B10-01-y1')
def _():
    f, ax = plt.subplots(figsize=(4.0, 2.2))
    _hbars(ax, ['זן משופר', 'זן מקורי'], [50, 2], [AUX, GR], unit=' g/L')
    ax.set_xlim(0, 62); ax.set_title('פי 25', fontsize=10, color=GOAL)


@fig('B10-01-y2')
def _():
    ax = canvas(5.4, 2.4); _lim(ax, -0.2, 8.4, -0.3, 2.7)
    items = [('חיסון', GOAL), ('אורז זהוב', AUX), ('ביודיזל', GR), ('בדיקת הריון', GOAL), ('צמח עמיד ליובש', AUX), ('אנזים לנייר', GR)]
    for i, (s, c) in enumerate(items):
        x, y = (i % 3) * 2.8, 1.6 - (i // 3) * 1.1
        _bx(ax, x, y, 2.4, 0.8, c, s, a=0.2, size=9)


@fig('B10-01-y3')
def _():
    ax = canvas(5.8, 2.0); _lim(ax, -0.2, 9.8, -0.9, 1.5)
    xe = _flow(ax, ['הנדסת הזן', 'הכנת מצע', 'תסיסה', 'צנטריפוגה', 'כרומטוגרפיה'], w=1.55, gap=0.45, size=8, cols=[GIVEN, GIVEN, GIVEN, KEY, KEY])
    ax.plot([0, 5.9], [1.15, 1.15], color=GIVEN, lw=3); ax.text(2.95, 1.3, 'upstream', ha='center', fontsize=8, color=GIVEN)
    ax.plot([6.0, 9.75], [1.15, 1.15], color=KEY, lw=3); ax.text(7.9, 1.3, 'downstream', ha='center', fontsize=8, color=KEY)


# ---------- B10-02 ----------
@fig('B10-02-a')
def _():
    ax = canvas(5.4, 1.9); _lim(ax, -0.3, 7.6, -0.9, 1.3)
    for (x, y) in ((0.1, 0.3), (0.5, 0.3), (0.3, 0.65), (0.75, 0.65)):
        ax.add_patch(_C10((x, y), 0.17, fc=GIVEN, alpha=0.4, ec=GIVEN))
    ax.text(0.45, -0.4, 'קוקוס (כדורי)', ha='center', fontsize=8)
    for k in range(3):
        ax.add_patch(_F10((2.2 + 0.1 * k, 0.05 + 0.32 * k), 1.1, 0.25, boxstyle='round,pad=0,rounding_size=0.12', fc=AUX, alpha=0.4, ec=AUX))
    ax.text(2.8, -0.4, 'בציל (מתג)', ha='center', fontsize=8)
    t = np.linspace(0, 1, 100); ax.plot(4.6 + 1.6 * t, 0.45 + 0.18 * np.sin(t * 6 * np.pi), color=KEY, lw=3)
    ax.text(5.4, -0.4, 'ספירילום (סליל)', ha='center', fontsize=8)
    ax.text(3.6, 1.15, 'צורות של חיידקים', ha='center', fontsize=9)


@fig('B10-02-b')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(5.6, 2.2))
    for a, t, layers in ((a1, 'גראם חיובי: נצבע סגול', [('דופן פפטידוגליקן עבה', PURP, 0.9)]), (a2, 'גראם שלילי: נצבע ורוד', [('פפטידוגליקן דק', PURP, 0.18), ('קרום חיצוני', GOAL, 0.25)])):
        a.axis('off'); a.set_xlim(0, 4); a.set_ylim(-0.2, 2.4); a.set_title(t, fontsize=9)
        y = 0.4
        a.add_patch(_R10((0.3, y), 3.4, 0.25, fc=GIVEN, alpha=0.4)); a.text(3.75, y + 0.12, 'קרום התא', fontsize=7, va='center')
        y += 0.3
        for s, c, h in layers:
            a.add_patch(_R10((0.3, y), 3.4, h, fc=c, alpha=0.35)); a.text(2.0, y + h / 2, s, ha='center', va='center', fontsize=7); y += h + 0.05


@fig('B10-02-c')
def _():
    ax = canvas(4.6, 2.2); _lim(ax, -0.3, 6.5, -0.8, 1.8)
    ax.add_patch(_F10((0, 0), 4.0, 1.4, boxstyle='round,pad=0,rounding_size=0.6', fc='#fff8c5', ec=KEY, lw=1.5))
    ax.text(2.0, 0.7, 'חיידק ≈ 2 µm', ha='center', va='center', fontsize=9)
    ax.add_patch(plt.Polygon([(4.6, 0.8), (4.75, 0.9), (4.75, 1.05), (4.6, 1.15), (4.45, 1.05), (4.45, 0.9)], fc=GOAL, alpha=0.6))
    ax.plot([4.6, 4.6], [0.8, 0.6], color=GOAL, lw=1.2); ax.text(4.9, 0.95, 'פאג׳ ≈ 0.1 µm', fontsize=8, color=GOAL, va='center')
    ax.text(3.0, -0.5, 'נגיף: חומר תורשתי במעטפת חלבון; לא תא', ha='center', fontsize=8)


@fig('B10-02-e1')
def _():
    ax = canvas(4.4, 1.8); _lim(ax, -0.2, 6.6, -0.8, 1.2)
    _flow(ax, ['סגול קריסטל', 'יוד', 'שטיפה בכוהל', 'ספרנין (אדום)'], w=1.3, gap=0.35, size=7, cols=[PURP, KEY, GR, GOAL])
    ax.text(3.2, -0.55, 'דופן עבה שומרת את הסגול ← גראם חיובי', ha='center', fontsize=8, color=PURP)


@fig('B10-02-e2')
def _():
    ax = canvas(5.2, 1.3); _lim(ax, -0.2, 8.2, -0.7, 0.7)
    ax.add_patch(_F10((0, -0.15), 6.0, 0.5, boxstyle='round,pad=0,rounding_size=0.25', fc='#fff8c5', ec=KEY))
    for i in range(20):
        ax.add_patch(_C10((0.15 + i * 0.3, 0.1), 0.12, fc=GOAL, alpha=0.6))
    ax.text(6.4, 0.1, '× 20', fontsize=11, color=GOAL, va='center'); ax.text(3.0, -0.5, '2 µm ÷ 0.1 µm = 20', ha='center', fontsize=9)


@fig('B10-02-y1')
def _():
    ax = canvas(5.0, 1.6); _lim(ax, -0.3, 7.6, -0.6, 1.0)
    for x0, kind in ((0, 'א'), (2.6, 'ב'), (5.2, 'ג')):
        if kind == 'א':
            for k in range(4):
                ax.add_patch(_C10((x0 + 0.3 * k + 0.3, 0.3), 0.14, fc=GIVEN, alpha=0.45))
        elif kind == 'ב':
            ax.add_patch(_F10((x0, 0.18), 1.6, 0.28, boxstyle='round,pad=0,rounding_size=0.14', fc=AUX, alpha=0.45))
        else:
            t = np.linspace(0, 1, 80); ax.plot(x0 + 1.8 * t, 0.3 + 0.15 * np.sin(t * 5 * np.pi), color=KEY, lw=3)
        ax.text(x0 + 0.8, -0.35, kind, ha='center', fontsize=10)


@fig('B10-02-y2')
def _():
    ax = canvas(5.0, 2.0); _lim(ax, -0.2, 7.2, -0.6, 1.8)
    _bx(ax, 0, 0.2, 3.0, 1.3, KEY, '', a=0.12)
    ax.text(1.5, 1.2, 'חיידק', ha='center', fontsize=9); ax.text(1.5, 0.7, 'דופן · ריבוזומים · אנזימים', ha='center', fontsize=8); ax.text(1.5, 0.35, '← מטרות לאנטיביוטיקה', ha='center', fontsize=8, color=AUX)
    _bx(ax, 4.0, 0.2, 3.0, 1.3, GOAL, '', a=0.12)
    ax.text(5.5, 1.2, 'נגיף', ha='center', fontsize=9); ax.text(5.5, 0.7, 'חומר תורשתי + מעטפת', ha='center', fontsize=8); ax.text(5.5, 0.35, 'משתמש במנגנוני התא המאכסן', ha='center', fontsize=8, color=GOAL)


@fig('B10-02-y3')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.2))
    t = np.arange(0, 7) * 1.5 * 60 / 60
    ax.step(np.arange(0, 5) * 1.5, 2 ** np.arange(5), where='post', color=GIVEN, lw=2)
    for k in range(5):
        ax.text(k * 1.5 + 0.1, 2 ** k + 0.4, str(2 ** k), fontsize=9)
    ax.set_xticks([0, 1.5, 3, 4.5, 6]); ax.set_xlabel('שעות', fontsize=9); ax.set_ylabel('תאים', fontsize=9); ax.tick_params(labelsize=8); ax.set_ylim(0, 19)


# ---------- B10-03 ----------
def _gcurve(t, lag=1.5, mu=1.2, top=9.0, start=6.0, death=11.0, drop=0.25):
    y = np.where(t < lag, start, np.minimum(start + mu * (t - lag), top))
    y = np.where(t > death, top - drop * (t - death), y)
    return y


@fig('B10-03-a')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.6))
    t = np.linspace(0, 16, 400); y = _gcurve(t)
    ax.plot(t, y, color=GIVEN, lw=2.2)
    for x0, x1, s, c in ((0, 1.5, 'השהיה', GR), (1.5, 4.0, 'מעריכי\n(לוגריתמי)', AUX), (4.0, 11, 'נייח', KEY), (11, 16, 'מוות', GOAL)):
        ax.axvspan(x0, x1, color=c, alpha=0.08); ax.text((x0 + x1) / 2, 9.4, s, ha='center', fontsize=8, color=c, va='bottom')
    ax.set_ylim(5.5, 10.4); ax.set_xlabel('זמן (שעות)', fontsize=9); ax.set_ylabel('log₁₀(תאים/mL)', fontsize=9); ax.tick_params(labelsize=8)


@fig('B10-03-b')
def _():
    ax = canvas(5.0, 1.6); _lim(ax, -0.4, 8.0, -0.7, 1.0)
    for g in range(4):
        n = 2 ** g; x0 = g * 2.0
        for k in range(n):
            ax.add_patch(_F10((x0 + (k % 4) * 0.38, 0.15 + (k // 4) * 0.35 - 0.15), 0.32, 0.18, boxstyle='round,pad=0,rounding_size=0.09', fc=AUX, alpha=0.5))
        ax.text(x0 + 0.6, -0.45, f'{n}', ha='center', fontsize=9)
        if g < 3:
            ax.annotate('', (x0 + 1.85, 0.2), (x0 + 1.55, 0.2), arrowprops=dict(arrowstyle='-|>', color=GR))
    ax.text(3.6, 0.75, 'בכל זמן דור (g) מספר התאים מוכפל', ha='center', fontsize=8)


@fig('B10-03-e1')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.4))
    t = np.arange(0, 7) * 20
    ax.plot(t, 100 * 2 ** np.arange(7), 'o-', color=GIVEN, lw=2)
    ax.annotate('6400', (120, 6400), xytext=(-40, -8), textcoords='offset points', color=GOAL, fontsize=10)
    ax.set_xticks(t); ax.set_xlabel('דקות', fontsize=9); ax.set_ylabel('תאים', fontsize=9); ax.tick_params(labelsize=8); ax.grid(True, color='#eeeeee')


@fig('B10-03-e2')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.4))
    ax.semilogy([0, 5], [1e3, 1e6], 'o-', color=GIVEN, lw=2)
    ax.set_xlabel('שעות', fontsize=9); ax.set_ylabel('תאים/mL', fontsize=9); ax.tick_params(labelsize=8); ax.grid(True, color='#eeeeee', which='both')
    ax.text(0.3, 2e5, '×1000 ≈ 2¹⁰\n10 דורות ב-5 שעות\ng ≈ 30 דקות', fontsize=9, color=GOAL)


@fig('B10-03-y1')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.4))
    t = np.linspace(0, 16, 400); ax.plot(t, _gcurve(t), color=GIVEN, lw=2)
    ax.annotate('מזון אוזל,\nפסולת מצטברת', (5.5, 9.0), xytext=(6.5, 7.2), fontsize=8, color=KEY, arrowprops=dict(arrowstyle='-|>', color=KEY))
    ax.set_ylim(5.5, 9.8); ax.set_xlabel('זמן (שעות)', fontsize=9); ax.set_ylabel('log₁₀(תאים/mL)', fontsize=9); ax.tick_params(labelsize=8)


@fig('B10-03-y2')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.4))
    t = np.linspace(0, 16, 100); ax.semilogy(t, 2 ** (2 * t), color=GIVEN, lw=2)
    ax.axhline(1e9, color=GOAL, ls='--', lw=1); ax.scatter([15], [2 ** 30], color=GOAL, zorder=5)
    ax.text(0.5, 3e8, '10⁹', color=GOAL, fontsize=9); ax.text(9, 1e4, '30 דורות × 30 דק׳\n≈ 15 שעות', fontsize=9, color=GOAL)
    ax.set_xlabel('שעות', fontsize=9); ax.set_ylabel('תאים', fontsize=9); ax.tick_params(labelsize=8); ax.grid(True, color='#eeeeee')


@fig('B10-03-y3')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.4))
    t = [0, 1, 2, 3, 4, 5]; od = [0.05, 0.06, 0.12, 0.24, 0.48, 0.60]
    ax.semilogy(t, od, 'o-', color=GIVEN, lw=2); ax.axvspan(1, 4, color=AUX, alpha=0.12); ax.text(2.5, 0.5, 'מוכפל כל שעה', ha='center', fontsize=8, color=AUX)
    ax.set_xlabel('שעות', fontsize=9); ax.set_ylabel('OD₆₀₀', fontsize=9); ax.tick_params(labelsize=8); ax.grid(True, color='#eeeeee', which='both')


# ---------- B10-04 ----------
@fig('B10-04-a')
def _():
    ax = canvas(5.8, 2.4); _lim(ax, -0.3, 9.4, -1.6, 1.8)
    for i in range(4):
        x = i * 2.3
        ax.add_patch(_R10((x, 0.2), 0.5, 1.2, fc=KEY, alpha=0.35 / (i + 1), ec=INK)); ax.text(x + 0.25, 1.55, ['דגימה', '10⁻¹', '10⁻²', '10⁻³'][i], ha='center', fontsize=8)
        if i < 3:
            ax.annotate('', (x + 2.2, 0.9), (x + 0.6, 0.9), arrowprops=dict(arrowstyle='-|>', color=GR)); ax.text(x + 1.4, 1.05, '1 mL → 9 mL', ha='center', fontsize=7, color=GR)
        if i:
            _plate(ax, x + 0.25, -0.9, 0.5, [400, 60, 6][i - 1], seed=i)
            ax.plot([x + 0.25, x + 0.25], [0.15, -0.35], color=GR, ls=':', lw=1)
    ax.text(-0.2, -0.9, 'זריעה\n0.1 mL', fontsize=7, color=GR, va='center')


@fig('B10-04-b')
def _():
    ax = canvas(3.2, 2.6); _lim(ax, -1.5, 1.5, -1.4, 1.4)
    ax.add_patch(_C10((0, 0), 1.3, fc='#fff8e1', ec=GR, lw=1.2))
    rng = np.random.default_rng(5)
    for zone, (cx, cy, n, spread) in enumerate(((-0.55, 0.55, 120, 0.35), (0.6, 0.45, 40, 0.3), (0.45, -0.6, 12, 0.35))):
        for _ in range(n):
            ax.add_patch(_C10((cx + rng.normal(0, spread * 0.5), cy + rng.normal(0, spread * 0.3)), 0.03 if zone < 2 else 0.06, fc='#d4a72c', ec='none'))
    ax.text(0, -1.38, 'זריעה בפסים: בפס האחרון מושבות בודדות', ha='center', fontsize=8, va='top')


@fig('B10-04-e1')
def _():
    ax = canvas(5.0, 2.0); _lim(ax, -1.0, 7.2, -1.0, 1.2)
    _plate(ax, 0, 0.1, 0.85, 150, seed=2, label='150 מושבות')
    ax.text(1.3, 0.55, 'מיהול 10⁻⁶, זרעו 0.1 mL', fontsize=9)
    ax.text(1.3, -0.05, '150 ÷ (10⁻⁶ · 0.1)', fontsize=9); ax.text(1.3, -0.6, '= 1.5·10⁹ CFU/mL', fontsize=11, color=GOAL)


@fig('B10-04-e2')
def _():
    ax = canvas(5.4, 1.9); _lim(ax, -0.9, 6.9, -1.2, 0.9)
    for i, (n, lab_, c) in enumerate(((900, '10⁻⁴: אין אפשרות לספור', GR), (230, '10⁻⁵: 230 ✓', AUX), (25, '10⁻⁶: 25 (מעט מדי)', GR))):
        _plate(ax, i * 2.7, 0, 0.8, n, seed=10 + i, label=lab_)


@fig('B10-04-y1')
def _():
    f, ax = plt.subplots(figsize=(4.8, 1.7))
    ax.set_xscale('log')
    ax.axvline(0.22, color=GOAL, lw=2); ax.text(0.22, 0.9, ' נקבובית 0.22 µm', color=GOAL, fontsize=8, va='top')
    for v, s, c, y in ((0.02, 'נגיף קטן', PURP, 0.3), (0.1, 'נגיף', PURP, 0.55), (1.0, 'חיידק', KEY, 0.3), (5, 'שמר', AUX, 0.55)):
        ax.scatter([v], [y], s=60, color=c); ax.text(v, y + 0.13, s, ha='center', fontsize=8)
    ax.text(0.04, 0.05, 'עוברים', fontsize=8, color=PURP); ax.text(1.5, 0.05, 'נעצרים', fontsize=8, color=KEY)
    ax.set_xlim(0.01, 20); ax.set_ylim(0, 1); ax.set_yticks([]); ax.set_xlabel('µm', fontsize=8); ax.tick_params(labelsize=7)


@fig('B10-04-y2')
def _():
    ax = canvas(4.8, 2.0); _lim(ax, -1.0, 7.0, -1.0, 1.2)
    _plate(ax, 0, 0.1, 0.85, 87, seed=4, label='87 מושבות')
    ax.text(1.3, 0.55, 'מיהול 10⁻³, זרעו 1 mL', fontsize=9); ax.text(1.3, -0.15, '87 ÷ (10⁻³ · 1) = 8.7·10⁴ CFU/mL', fontsize=10, color=GOAL)


@fig('B10-04-y3')
def _():
    ax = canvas(5.6, 1.8); _lim(ax, -0.3, 9.4, -1.0, 1.4)
    for i, s in enumerate(('10⁸', '10⁷', '10⁶', '10⁵', '10⁴')):
        x = i * 1.5
        ax.add_patch(_R10((x, 0), 0.45, 1.0, fc=KEY, alpha=0.4 / (i + 1), ec=INK)); ax.text(x + 0.22, 1.15, s, ha='center', fontsize=8)
    _plate(ax, 8.2, 0.4, 0.65, 100, seed=7)
    ax.annotate('', (7.5, 0.4), (6.5, 0.4), arrowprops=dict(arrowstyle='-|>', color=GR)); ax.text(7.0, -0.55, '0.1 mL → ≈100', ha='center', fontsize=8, color=GOAL)
    ax.text(3.0, -0.6, 'מיהול 10⁻⁵ (חמש מהילות של 1:10)', ha='center', fontsize=8)
