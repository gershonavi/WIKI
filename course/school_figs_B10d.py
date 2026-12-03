# Biotechnology grade 10, labs 1-6 (lessons 13-18)
from matplotlib.patches import Rectangle as _R10d, Circle as _C10d, Wedge as _W10d, RegularPolygon as _P10d, Polygon as _Pg10d


def _ltube(ax, x, y, w, h, c, a=0.6, label='', size=8):
    """Test tube with rounded bottom at (x, y), liquid colour c."""
    r = w / 2
    ax.add_patch(_W10d((x + r, y + r), r, 180, 360, fc=c, alpha=a, ec=INK, lw=0.9))
    ax.add_patch(_R10d((x, y + r), w, h * 0.7, fc=c, alpha=a, ec='none'))
    ax.plot([x, x, x + w, x + w], [y + r + h, y + r, y + r, y + r + h], color=INK, lw=0.9)
    if label:
        ax.text(x + r, y - 0.12, label, ha='center', va='top', fontsize=size)


def _kmno4(lam):
    g = lambda m, s, h: h * np.exp(-((lam - m) / s) ** 2)
    return g(507, 9, 0.50) + g(526, 10, 0.92) + g(546, 10, 0.95) + g(566, 9, 0.55) + g(535, 48, 0.28)


KM_C = np.array([0, 0.05, 0.1, 0.2, 0.3, 0.4]); KM_A = np.array([0, 0.12, 0.24, 0.49, 0.73, 0.97])


def _calib(ax, x, y, xl, yl, read=None, xmax=None, col=GIVEN):
    a, b = np.polyfit(x, y, 1)
    ax.plot(x, y, 'o', color=col); xx = np.linspace(0, xmax or x.max() * 1.05, 10); ax.plot(xx, a * xx + b, color=col, lw=1.2)
    if read is not None:
        xr = (read - b) / a
        ax.plot([0, xr, xr], [read, read, 0], color=GOAL, ls='--', lw=1.2); ax.scatter([xr], [read], color=GOAL, zorder=5)
    _axstyle(ax, xl, yl)
    return a, b


# ---------- B10-13 lab 1: KMnO4 ----------
@fig('B10-13-a')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.5))
    lam = np.linspace(400, 700, 400); A = _kmno4(lam)
    for l0, l1, c in ((400, 450, '#7c4dff'), (450, 495, '#1f6feb'), (495, 570, '#1a7f37'), (570, 590, '#d4b106'), (590, 620, '#e16f24'), (620, 700, '#d1242f')):
        ax.axvspan(l0, l1, color=c, alpha=0.08)
    ax.plot(lam, A, color=PURP, lw=2); i = A.argmax(); ax.annotate(f'λmax ≈ {lam[i]:.0f} nm', (lam[i], A[i]), (600, 0.9), fontsize=8, arrowprops=dict(arrowstyle='->', color=GR))
    _axstyle(ax, 'אורך גל (nm)', 'בליעה'); ax.set_title('ספקטרום הבליעה של KMnO₄: בולע ירוק', fontsize=9)


@fig('B10-13-b')
def _():
    f, ax = plt.subplots(figsize=(4.2, 2.5))
    a, b = _calib(ax, KM_C, KM_A, 'ריכוז KMnO₄ (mM)', 'A₅₂₅')
    ax.text(0.02, 0.85, f'y = {a:.2f}x + {b:.3f}', fontsize=8)


@fig('B10-13-e1')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.4))
    lam = np.linspace(400, 700, 400); ax.plot(lam, _kmno4(lam), color=PURP, lw=2)
    for l, c in ((450, GR), (525, AUX), (620, GR)):
        v = _kmno4(np.array([l]))[0]; ax.plot([l, l], [0, v], color=c, ls='--'); ax.scatter([l], [v], color=c, zorder=5); ax.text(l + 4, v + 0.05, f'{l} nm: A = {v:.2f}', fontsize=7, color=c)
    _axstyle(ax, 'אורך גל (nm)', 'בליעה')


@fig('B10-13-e2')
def _():
    f, ax = plt.subplots(figsize=(4.2, 2.5))
    _calib(ax, KM_C, KM_A, 'ריכוז KMnO₄ (mM)', 'A₅₂₅', read=0.61); ax.text(0.262, 0.03, '≈ 0.25 mM', fontsize=8, color=GOAL)


@fig('B10-13-y1')
def _():
    ax = canvas(3.6, 3.0); _lim(ax, -1.6, 1.6, -1.35, 1.35)
    cols = [('סגול', '#8250df'), ('כחול', '#1f6feb'), ('ירוק', '#1a7f37'), ('צהוב', '#d4b106'), ('כתום', '#e16f24'), ('אדום', '#d1242f')]
    for i, (n, c) in enumerate(cols):
        a0 = 90 + i * 60
        ax.add_patch(_W10d((0, 0), 1.1, a0, a0 + 60, fc=c, alpha=0.75, ec='white'))
        t = np.radians(a0 + 30); ax.text(0.72 * np.cos(t), 0.72 * np.sin(t), n, ha='center', va='center', fontsize=8, color='white')
    p0 = 0.55 * np.array([np.cos(np.radians(240)), np.sin(np.radians(240))]); ax.annotate('', -p0, p0, arrowprops=dict(arrowstyle='<->', color=INK, lw=1.4))
    ax.text(0, 1.25, 'צבעים משלימים: זה מול זה', ha='center', fontsize=8)


@fig('B10-13-y2')
def _():
    f, ax = plt.subplots(figsize=(4.2, 2.5))
    a, b = _calib(ax, KM_C, KM_A, 'ריכוז (mM)', 'A')
    ax.plot([0.1, 0.3, 0.3], [0.24, 0.24, 0.73], color=KEY, lw=1.5); ax.text(0.2, 0.17, 'Δc = 0.2 mM', ha='center', fontsize=8, color=KEY); ax.text(0.31, 0.47, 'ΔA = 0.49', fontsize=8, color=KEY)
    ax.text(0.02, 0.85, 'שיפוע ≈ 2.43 לכל mM', fontsize=8, color=GOAL)


@fig('B10-13-y3')
def _():
    ax = canvas(5.6, 2.0); _lim(ax, -0.3, 9.6, -0.8, 1.7)
    _ltube(ax, 0.2, 0, 0.5, 1.2, PURP, 0.95, 'A = 1.9'); ax.text(0.45, 1.55, 'מחוץ לתחום', ha='center', fontsize=8, color=GOAL)
    ax.annotate('', (2.4, 0.6), (1.0, 0.6), arrowprops=dict(arrowstyle='-|>', color=GR)); ax.text(1.7, 0.8, 'מיהול 1:5', ha='center', fontsize=8)
    _ltube(ax, 2.6, 0, 0.5, 1.2, PURP, 0.3, 'A = 0.38')
    ax.annotate('', (4.6, 0.6), (3.3, 0.6), arrowprops=dict(arrowstyle='-|>', color=GR)); ax.text(3.95, 0.8, 'עקומה', ha='center', fontsize=8)
    _bx(ax, 4.7, 0.3, 1.6, 0.6, GIVEN, '0.156 mM', size=8)
    ax.annotate('', (7.3, 0.6), (6.4, 0.6), arrowprops=dict(arrowstyle='-|>', color=GR)); ax.text(6.85, 0.8, '× 5', ha='center', fontsize=8)
    _bx(ax, 7.4, 0.3, 1.9, 0.6, GOAL, '0.78 mM', size=9)


# ---------- B10-14 lab 2: biuret ----------
BI_C = np.array([0, 2, 4, 6, 8, 10]); BI_A = np.array([0, 0.09, 0.18, 0.27, 0.36, 0.45])


@fig('B10-14-a')
def _():
    ax = canvas(5.8, 2.1); _lim(ax, -0.3, 10.2, -0.8, 1.9)
    for i, c in enumerate(BI_C):
        col = tuple(np.array([0.35, 0.55, 0.95]) * (1 - i / 7) + np.array([0.5, 0.2, 0.7]) * (i / 7))
        _ltube(ax, i * 0.8, 0, 0.45, 1.2, col, 0.4 + i * 0.08, f'{c}')
    ax.text(2.2, 1.65, 'תקני BSA ‏(mg/mL) + מגיב ביורט', ha='center', fontsize=8)
    _ltube(ax, 5.4, 0, 0.45, 1.2, (0.48, 0.3, 0.75), 0.6, '?'); ax.text(5.62, 1.65, 'דגימה', ha='center', fontsize=8)
    ax.annotate('', (7.3, 0.6), (6.1, 0.6), arrowprops=dict(arrowstyle='-|>', color=GR)); ax.text(6.7, 0.8, '30 דק׳', ha='center', fontsize=8)
    _bx(ax, 7.4, 0.25, 2.6, 0.7, PURP, 'מדידה ב-540 nm', size=8)


@fig('B10-14-b')
def _():
    f, ax = plt.subplots(figsize=(4.2, 2.5))
    a, b = _calib(ax, BI_C, BI_A, 'חלבון (mg/mL)', 'A₅₄₀', col=PURP); ax.text(0.3, 0.4, f'y = {a:.3f}x', fontsize=8)


@fig('B10-14-e1')
def _():
    ax = canvas(5.0, 2.0); _lim(ax, -0.3, 8.0, -0.8, 1.8)
    _ltube(ax, 0.3, 0, 0.5, 1.2, (0.35, 0.55, 0.95), 0.45, 'בלנק: 0 חלבון'); ax.text(0.55, 1.6, 'כחול בהיר', ha='center', fontsize=8, color=GIVEN)
    ax.annotate('', (3.0, 0.6), (1.2, 0.6), arrowprops=dict(arrowstyle='-|>', color=GR)); ax.text(2.1, 0.8, 'מכניסים ראשון', ha='center', fontsize=8)
    _bx(ax, 3.1, 0.2, 2.2, 0.8, AUX, 'מאפסים:\nA = 0.000', size=8)
    ax.text(5.6, 0.6, 'כך מנכים את הבליעה\nשל המגיב עצמו', fontsize=8, va='center')


@fig('B10-14-e2')
def _():
    f, ax = plt.subplots(figsize=(4.2, 2.5))
    _calib(ax, BI_C, BI_A, 'חלבון (mg/mL)', 'A₅₄₀', read=0.15, col=PURP); ax.text(3.5, 0.02, '3.33 × 10 = 33 mg/mL', fontsize=8, color=GOAL)


@fig('B10-14-y1')
def _():
    ax = canvas(5.6, 2.0); _lim(ax, -0.3, 10.0, -0.9, 1.3)
    for k, (n, lab, ok) in enumerate(((1, 'חומצת אמינו', False), (2, 'דיפפטיד: קשר 1', False), (3, 'טריפפטיד: 2 קשרים', True))):
        x0 = k * 3.4
        for j in range(n):
            ax.add_patch(_C10d((x0 + 0.4 + j * 0.8, 0.4), 0.28, fc=GIVEN, alpha=0.5))
            if j:
                ax.plot([x0 + 0.68 + (j - 1) * 0.8, x0 + 0.12 + j * 0.8], [0.4, 0.4], color=GOAL, lw=3)
        ax.text(x0 + 1.2, -0.25, lab, ha='center', fontsize=8); ax.text(x0 + 1.2, 1.0, '✓ סגול' if ok else '✗', ha='center', fontsize=10, color=AUX if ok else GR)


@fig('B10-14-y2')
def _():
    f, ax = plt.subplots(figsize=(4.2, 2.5))
    _calib(ax, BI_C, BI_A, 'חלבון (mg/mL)', 'A₅₄₀', read=0.31, xmax=14, col=PURP)
    ax.axhline(0.62, color=GR, ls=':'); ax.text(0.3, 0.64, 'A = 0.62: מעל התקן הגבוה', fontsize=8, color=GR); ax.text(7.2, 0.02, '6.9 × 2 ≈ 13.8', fontsize=8, color=GOAL)


@fig('B10-14-y3')
def _():
    f, ax = plt.subplots(figsize=(4.2, 2.5))
    ax.plot(BI_C, BI_A, 'o-', color=PURP, label='עם בלנק'); ax.plot(BI_C, BI_A + 0.04, 's--', color=GR, label='בלי בלנק (+0.04)')
    ax.legend(fontsize=8, frameon=False); _axstyle(ax, 'חלבון (mg/mL)', 'A₅₄₀')


# ---------- B10-15 lab 3: trypsin and temperature ----------
TR_T = np.array([10, 20, 30, 40, 50, 60, 70]); TR_R = np.array([0.05, 0.10, 0.19, 0.30, 0.22, 0.06, 0.01])


@fig('B10-15-a')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.5))
    t = np.linspace(0, 5, 50)
    for T, r, c in ((10, 0.01, GIVEN), (40, 0.06, AUX), (70, 0.002, GOAL)):
        ax.plot(t, 0.8 - r * t, color=c, lw=2, label=f'{T}°C')
    ax.legend(fontsize=8, frameon=False); _axstyle(ax, 'זמן (דקות)', 'עכירות (A)'); ax.set_ylim(0.4, 0.85); ax.set_title('הקזאין מתפרק והתמיסה מתבהרת', fontsize=9)


@fig('B10-15-b')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.5))
    ax.plot(TR_T, TR_R, 'o-', color=AUX, lw=2); _axstyle(ax, 'טמפרטורה (°C)', 'ירידה בעכירות ב-5 דק׳')
    ax.annotate('אופטימום', (40, 0.30), (52, 0.29), fontsize=8, arrowprops=dict(arrowstyle='->', color=GR))


@fig('B10-15-e1')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.5))
    t = np.arange(0, 6); A = np.array([0.80, 0.74, 0.68, 0.62, 0.56, 0.50])
    ax.plot(t, A, 'o-', color=AUX); ax.plot([0, 5, 5], [0.80, 0.80, 0.50], color=KEY, ls='--'); ax.text(5.1, 0.65, 'ΔA = 0.30', fontsize=8, color=KEY); ax.text(2.5, 0.785, '5 דקות', ha='center', fontsize=8, color=KEY)
    _axstyle(ax, 'זמן (דקות)', 'עכירות (A)'); ax.set_title('40°C: קצב = 0.06 לדקה', fontsize=9, color=GOAL)


@fig('B10-15-e2')
def _():
    f, ax = plt.subplots(figsize=(4.0, 2.4))
    ax.bar(['10°C', '20°C', '30°C'], [0.05, 0.10, 0.19], color=GIVEN, alpha=0.75)
    for i, (a, b) in enumerate(((0.05, 0.10), (0.10, 0.19))):
        ax.annotate('', (i + 1, b + 0.01), (i, a + 0.01), arrowprops=dict(arrowstyle='->', color=GOAL, connectionstyle='arc3,rad=-0.3'))
        ax.text(i + 0.5, max(a, b) + 0.03, f'×{b / a:.1f}', ha='center', fontsize=9, color=GOAL)
    _axstyle(ax, '', 'קצב'); ax.set_ylim(0, 0.26)


@fig('B10-15-y1')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.5))
    T = np.linspace(5, 75, 200); act = np.exp(0.065 * (T - 40)) / (1 + np.exp((T - 48) / 4)); act /= act.max()
    ax.plot(T, act, color=AUX, lw=2); ax.axvspan(5, 40, color=GIVEN, alpha=0.06); ax.axvspan(48, 75, color=GOAL, alpha=0.06)
    ax.text(20, 0.85, 'יותר התנגשויות\n(אנרגיה קינטית)', ha='center', fontsize=8, color=GIVEN); ax.text(62, 0.85, 'דנטורציה', ha='center', fontsize=8, color=GOAL)
    _axstyle(ax, '°C', 'פעילות יחסית')


@fig('B10-15-y2')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.4))
    ax.bar(['4°C ⟵ 37°C', '50°C ⟵ 37°C', '70°C ⟵ 37°C'], [0.29, 0.20, 0.03], color=[AUX, KEY, GOAL], alpha=0.75)
    _axstyle(ax, 'חימום מוקדם ואז מדידה ב-37°C', 'קצב'); ax.tick_params(labelsize=7)


@fig('B10-15-y3')
def _():
    ax = canvas(5.6, 1.6); _lim(ax, -0.2, 9.8, -0.6, 1.1)
    _flow(ax, ['אנזים במבחנה\nבאמבט', 'מצע במבחנה\nבאמבט', '5 דק׳\nהשוואת חום', 'ערבוב\nוהפעלת שעון', 'מדידה כל\nדקה'], w=1.55, gap=0.45, size=8)


# ---------- B10-16 lab 4: invertase and pH ----------
IN_P = np.array([3, 4, 4.5, 5, 6, 7, 8]); IN_A = np.array([0.30, 0.62, 0.75, 0.70, 0.48, 0.25, 0.08])


@fig('B10-16-a')
def _():
    ax = canvas(5.8, 2.2); _lim(ax, -0.3, 10.2, -1.2, 1.5)
    _bx(ax, 0, 0.5, 1.6, 0.6, GIVEN, 'סוכרוז', size=9)
    ax.annotate('', (3.0, 0.8), (1.7, 0.8), arrowprops=dict(arrowstyle='-|>', color=GR)); ax.text(2.35, 1.0, 'אינברטאז', ha='center', fontsize=8, color=AUX)
    _bx(ax, 3.1, 0.5, 2.8, 0.6, KEY, 'גלוקוז + פרוקטוז', size=9)
    ax.text(4.5, 0.2, 'סוכרים מחזרים', ha='center', fontsize=8, color=KEY)
    ax.annotate('', (7.2, 0.8), (6.0, 0.8), arrowprops=dict(arrowstyle='-|>', color=GR)); ax.text(6.6, 1.0, 'DNS + רתיחה', ha='center', fontsize=8)
    _ltube(ax, 7.5, 0.1, 0.5, 1.0, (0.8, 0.45, 0.15), 0.7); _ltube(ax, 8.4, 0.1, 0.5, 1.0, (0.95, 0.85, 0.3), 0.6)
    ax.text(7.75, -0.3, 'כתום-חום', ha='center', fontsize=7); ax.text(8.65, -0.3, 'צהוב', ha='center', fontsize=7); ax.text(8.2, -0.75, 'נמדד ב-540 nm', ha='center', fontsize=8)


@fig('B10-16-b')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.5))
    ax.plot(IN_P, IN_A, 'o-', color=AUX, lw=2); _axstyle(ax, 'pH', 'A₅₄₀ (סוכר מחזר)')
    ax.annotate('אופטימום ≈ 4.5', (4.5, 0.75), (6, 0.7), fontsize=8, arrowprops=dict(arrowstyle='->', color=GR))


@fig('B10-16-e1')
def _():
    ax = canvas(5.4, 2.2); _lim(ax, -0.4, 8.6, -1.0, 1.4)
    _hex(ax, 0.6, 0.3, 0.45, GIVEN, 'Glc'); ax.add_patch(_P10d((1.85, 0.3), 5, radius=0.42, fc=KEY, alpha=0.25, ec=KEY)); ax.text(1.85, 0.3, 'Fru', ha='center', va='center', fontsize=8)
    ax.plot([1.05, 1.45], [0.3, 0.3], color=GOAL, lw=2.5); ax.text(1.25, 0.95, 'הקשר מחבר את שני\nהקצוות המחזרים', ha='center', fontsize=7, color=GOAL)
    ax.text(1.25, -0.65, 'סוכרוז: ✗ אינו מגיב עם DNS', ha='center', fontsize=8)
    _hex(ax, 5.0, 0.3, 0.45, GIVEN, 'Glc'); ax.add_patch(_P10d((6.9, 0.3), 5, radius=0.42, fc=KEY, alpha=0.25, ec=KEY)); ax.text(6.9, 0.3, 'Fru', ha='center', va='center', fontsize=8)
    for x in (5.45, 7.3):
        ax.scatter([x], [0.3], color=AUX, s=40, zorder=5)
    ax.text(6.0, -0.65, 'גלוקוז ופרוקטוז: ✓ קצה מחזר חופשי', ha='center', fontsize=8, color=AUX)


@fig('B10-16-e2')
def _():
    f, ax = plt.subplots(figsize=(4.2, 2.5))
    _calib(ax, np.array([0, 1, 2, 3, 4]), np.array([0, 0.25, 0.5, 0.75, 1.0]), 'סוכר מחזר (mg/mL)', 'A₅₄₀', read=0.75)
    ax.text(3.1, 0.05, '3 mg/mL', fontsize=8, color=GOAL)


@fig('B10-16-y1')
def _():
    f, ax = plt.subplots(figsize=(4.8, 1.6))
    ax.barh([1], [5.6 - 3.0], left=[3.0], color=KEY, alpha=0.5); ax.text(4.3, 1, 'ציטרט / אצטט', ha='center', va='center', fontsize=8)
    ax.barh([0], [8.0 - 5.8], left=[5.8], color=GIVEN, alpha=0.5); ax.text(6.9, 0, 'פוספט', ha='center', va='center', fontsize=8)
    ax.set_xlim(2.5, 8.5); ax.set_yticks([]); ax.set_xlabel('pH', fontsize=8); ax.tick_params(labelsize=8)
    for s in ('top', 'left', 'right'):
        ax.spines[s].set_visible(False)


@fig('B10-16-y2')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.4))
    lab = ['ניסוי', 'אנזים\nבלי סוכרוז', 'סוכרוז\nבלי אנזים', 'נטו']; v = [0.30, 0.04, 0.06, 0.20]
    ax.bar(lab, v, color=[GIVEN, GR, GR, AUX], alpha=0.8); _axstyle(ax, '', 'A₅₄₀ ב-pH 3'); ax.tick_params(labelsize=7)
    ax.text(3, 0.215, '0.30 − 0.04 − 0.06', ha='center', fontsize=7, color=AUX)


@fig('B10-16-y3')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.2))
    _hbars(ax, ['גלוקוז', 'סוכרוז', 'סוכר אינוורטי', 'פרוקטוז'], [0.75, 1.0, 1.2, 1.7], [GIVEN, GR, KEY, GOAL], fmt='{:g}')
    ax.set_title('מתיקות יחסית לסוכרוז (ערכים משוערים)', fontsize=9)


# ---------- B10-17 lab 5: beta-amylase kinetics ----------
BA_S = np.array([0.5, 1, 2, 4, 8])


@fig('B10-17-a')
def _():
    ax = canvas(5.8, 2.2); _lim(ax, -0.3, 10.4, -1.3, 1.4)
    for row, (y, t, cuts) in enumerate(((0.7, 'בטא-עמילאז: חותך זוגות מהקצה', [7.7, 8.5, 9.3]), (-0.6, 'אלפא-עמילאז: חותך באמצע השרשרת', [2.1, 4.5, 6.9]))):
        for i in range(12):
            ax.add_patch(_C10d((0.3 + i * 0.8, y), 0.22, fc=GIVEN, alpha=0.45))
        for c in cuts:
            ax.plot([c, c], [y - 0.32, y + 0.32], color=GOAL, lw=1.8)
        ax.text(5.0, y + 0.42, t, ha='center', fontsize=8, color=GOAL if row else AUX)
    ax.text(10.2, 0.7, 'קצה לא\nמחזר', fontsize=7, va='center', ha='left', color=GR)


@fig('B10-17-b')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.5))
    _mmplot(ax, 0.2, 1.5, 9, c=AUX); ax.plot(BA_S, _mm(BA_S, 0.2, 1.5), 'o', color=AUX)
    _axstyle(ax, 'עמילן (mg/mL)', 'v₀ (מלטוז, mg/mL לדקה)')


@fig('B10-17-e1')
def _():
    f, ax = plt.subplots(figsize=(4.2, 2.5))
    _calib(ax, np.array([0, 0.5, 1, 1.5, 2]), np.array([0, 0.18, 0.36, 0.54, 0.72]), 'מלטוז (mg/mL)', 'A₅₄₀', read=0.205)
    ax.text(0.62, 0.03, '0.57 mg/mL ב-5 דק׳', fontsize=8, color=GOAL)


@fig('B10-17-e2')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.6))
    x = 1 / BA_S; y = 1 / _mm(BA_S, 0.2, 1.5)
    ax.plot(x, y, 'o', color=AUX); xx = np.linspace(-0.75, 2.1, 10); ax.plot(xx, 7.5 * xx + 5, color=AUX, lw=1.2)
    ax.axhline(0, color=INK, lw=0.8); ax.axvline(0, color=INK, lw=0.8)
    ax.scatter([0, -0.667], [5, 0], color=GOAL, zorder=5); ax.text(0.05, 3.2, '1/Vmax = 5', fontsize=8, color=GOAL); ax.text(-0.72, 1.4, '−1/Km', fontsize=8, color=GOAL)
    _axstyle(ax, '1/[S]', '1/v₀'); ax.text(1.0, 18, 'שיפוע = Km/Vmax = 7.5', fontsize=8)


@fig('B10-17-y1')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.5))
    _mmplot(ax, 0.2, 1.5, 12, c=AUX); ax.axhline(0.2, color=GR, ls='--'); ax.axhline(0.1, color=KEY, ls=':')
    ax.plot([1.5, 1.5], [0, 0.1], color=KEY, ls=':'); ax.text(11, 0.205, 'Vmax', fontsize=8, color=GR); ax.text(1.6, 0.02, 'Km', fontsize=9, color=KEY); ax.text(5, 0.085, 'Vmax/2', fontsize=8, color=KEY)
    _axstyle(ax, '[S]', 'v₀')


@fig('B10-17-y2')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.5))
    t = np.linspace(0, 40, 200); P = 1.8 * (1 - np.exp(-t / 12))
    ax.plot(t, P, color=GIVEN, lw=2); ax.plot([0, 12], [0, 1.8], color=GOAL, ls='--'); ax.axvspan(0, 5, color=KEY, alpha=0.1)
    ax.text(2.5, 1.55, 'קצב\nהתחלתי', ha='center', fontsize=8, color=KEY); _axstyle(ax, 'זמן (דקות)', 'מלטוז')


@fig('B10-17-y3')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.5))
    _mmplot(ax, 0.2, 1.5, 15, c=AUX, label='בלי מעכב'); _mmplot(ax, 0.2, 4.5, 15, c=GOAL, label='עם מעכב תחרותי')
    ax.axhline(0.2, color=GR, ls='--'); ax.legend(fontsize=8, frameon=False, loc='lower right'); _axstyle(ax, '[S]', 'v₀')


# ---------- B10-18 lab 6: immobilized yeast ----------
@fig('B10-18-a')
def _():
    ax = canvas(5.8, 1.6); _lim(ax, -0.2, 9.8, -0.6, 1.1)
    _flow(ax, ['אלגינט 2%\n+ שמרים', 'טפטוף\nל-CaCl₂', 'התקשות\n15 דק׳', 'שטיפה\nבמים', 'בתמיסת סוכר:\nמדידת CO₂'], w=1.55, gap=0.45, size=8)


@fig('B10-18-b')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.5))
    t = np.linspace(0, 60, 200)
    ax.plot(t, 45 * (1 - np.exp(-t / 22)), color=GIVEN, lw=2, label='שמרים חופשיים'); ax.plot(t, 40 * (1 - np.exp(-t / 30)), color=AUX, lw=2, label='שמרים מקובעים')
    ax.legend(fontsize=8, frameon=False); _axstyle(ax, 'זמן (דקות)', 'CO₂ מצטבר (mL)')


@fig('B10-18-e1')
def _():
    ax = canvas(4.6, 2.6); _lim(ax, -0.3, 6.6, -0.5, 3.0)
    ax.add_patch(_R10d((0, 0), 1.6, 1.6, fc=KEY, alpha=0.1, ec=INK))
    for (x, y) in ((0.4, 0.3), (0.8, 0.5), (1.2, 0.3), (0.6, 0.9), (1.0, 0.95)):
        ax.add_patch(_C10d((x, y), 0.15, fc='#fff3b0', ec=KEY))
    ax.plot([0.8, 0.8, 4.4, 4.4], [1.6, 2.5, 2.5, 1.3], color=INK, lw=1.2); ax.text(2.6, 2.65, 'צינור', ha='center', fontsize=8)
    ax.add_patch(_R10d((3.4, 0), 2.4, 0.9, fc=GIVEN, alpha=0.12, ec=INK)); ax.add_patch(_R10d((4.1, 0.3), 0.6, 2.0, fill=False, ec=INK)); ax.add_patch(_R10d((4.1, 1.5), 0.6, 0.8, fc='white', ec='none'))
    ax.text(4.95, 1.9, 'גז\n(CO₂)', fontsize=8, va='center'); ax.text(0.8, -0.3, 'חרוזים בסוכר', ha='center', fontsize=8); ax.text(4.6, -0.3, 'משורה הפוכה במים', ha='center', fontsize=8)


@fig('B10-18-e2')
def _():
    f, ax = plt.subplots(figsize=(4.2, 2.4))
    ax.bar(['1', '2', '3', '4'], [40, 38, 37, 35], color=AUX, alpha=0.75); _axstyle(ax, 'מחזור שימוש באותם חרוזים', 'CO₂ ב-60 דק׳ (mL)')
    ax.set_ylim(0, 48); ax.text(1.5, 43, 'ירידה קטנה בכל מחזור', ha='center', fontsize=8, color=GR)


@fig('B10-18-y1')
def _():
    ax = canvas(4.8, 2.0); _lim(ax, -0.2, 7.6, -0.9, 1.5)
    ax.add_patch(_C10d((1.0, 0.4), 0.9, fc='#fff3b0', ec=KEY)); ax.text(1.0, -0.75, 'r = 2 mm: S/V = 1.5', ha='center', fontsize=8)
    for (x, y) in ((3.6, 0.85), (4.6, 0.85), (3.6, -0.05), (4.6, -0.05)):
        ax.add_patch(_C10d((x, y), 0.45, fc='#fff3b0', ec=KEY))
    ax.text(4.1, -0.75, 'r = 1 mm: S/V = 3', ha='center', fontsize=8, color=AUX); ax.text(6.0, 0.4, 'שטח פנים\nכפול לאותו\nנפח ג׳ל', fontsize=8, va='center', color=AUX)


@fig('B10-18-y2')
def _():
    ax = canvas(5.0, 1.9); _lim(ax, -0.2, 8.0, -0.9, 1.4)
    ax.add_patch(_R10d((0, 0), 3.2, 1.0, fc=GIVEN, alpha=0.1, ec=INK)); ax.add_patch(_R10d((4.4, 0), 3.2, 1.0, fc=GIVEN, alpha=0.1, ec=INK))
    for x in (0.6, 1.4, 2.2):
        ax.add_patch(_C10d((x, 0.45), 0.25, fc='#fff3b0', ec=KEY))
    for x in (5.0, 5.8, 6.6):
        ax.add_patch(_C10d((x, 0.45), 0.25, fc='#fff3b0', ec=KEY, alpha=0.35, ls='--'))
    ax.text(1.6, -0.35, 'מים / תמיסת סוכר: יציב', ha='center', fontsize=8, color=AUX); ax.text(6.0, -0.35, 'בופר פוספט: החרוזים מתמוססים', ha='center', fontsize=8, color=GOAL)


@fig('B10-18-y3')
def _():
    f, ax = plt.subplots(figsize=(3.8, 2.3))
    ax.bar(['תיאורטי', 'נמדד'], [267, 200], color=[GR, AUX], alpha=0.8); ax.text(1, 205, '75%', ha='center', fontsize=10, color=GOAL)
    _axstyle(ax, '', 'CO₂ מגרם גלוקוז (mL)'); ax.set_ylim(0, 300)
