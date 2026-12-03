# Biotechnology grade 10, lessons 5-8. Uses helpers from school_figs_B09a.py / B10a
from matplotlib.patches import Circle as _C10b, Rectangle as _R10b, Ellipse as _E10b, FancyBboxPatch as _F10b


def _mm(S, Vm, Km):
    return Vm * S / (Km + S)


def _mmplot(ax, Vm, Km, smax, c=GIVEN, label=None, lw=2.2):
    S = np.linspace(0, smax, 300); ax.plot(S, _mm(S, Vm, Km), color=c, lw=lw, label=label)


def _axstyle(ax, xl, yl):
    ax.set_xlabel(xl, fontsize=9); ax.set_ylabel(yl, fontsize=9); ax.tick_params(labelsize=8); ax.grid(True, color='#eeeeee')
    for s in ('top', 'right'):
        ax.spines[s].set_visible(False)


# ---------- B10-05 enzymes ----------
@fig('B10-05-a')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.6))
    x = np.linspace(0, 10, 300)
    base = 3 - 1.5 * (x / 10)
    ax.plot(x, base + 4.0 * np.exp(-((x - 5) / 1.3) ** 2), color=GOAL, lw=2, label='בלי אנזים')
    ax.plot(x, base + 1.8 * np.exp(-((x - 5) / 1.3) ** 2), color=AUX, lw=2, label='עם אנזים')
    ax.annotate('', (5, 2.25 + 4.0), (5, 2.25), arrowprops=dict(arrowstyle='<->', color=GOAL)); ax.annotate('', (4.4, 2.3 + 1.7), (4.4, 2.3), arrowprops=dict(arrowstyle='<->', color=AUX))
    ax.text(0.3, 3.2, 'מגיבים', fontsize=8); ax.text(8.6, 1.7, 'תוצרים', fontsize=8)
    _axstyle(ax, 'מהלך התגובה', 'אנרגיה'); ax.set_xticks([]); ax.set_yticks([]); ax.legend(fontsize=8, frameon=False, loc='upper right')


@fig('B10-05-b')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.6))
    _mmplot(ax, 100, 2, 20)
    ax.axhline(100, color=GR, ls='--', lw=1); ax.axhline(50, color=GR, ls=':', lw=1); ax.axvline(2, color=GOAL, ls=':', lw=1)
    ax.text(14, 103, 'Vmax', fontsize=9, color=GR); ax.text(2.2, 8, 'Km', fontsize=9, color=GOAL); ax.text(14, 53, 'Vmax/2', fontsize=8, color=GR)
    _axstyle(ax, '[S] ריכוז המצע', 'v מהירות התגובה'); ax.set_ylim(0, 112)


@fig('B10-05-c')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(5.6, 2.2))
    T = np.linspace(0, 70, 300); act = np.exp(-((T - 37) / 12) ** 2) * (T < 45) + np.exp(-((T - 37) / 12) ** 2) * np.exp(-((T - 45) / 4) ** 2) * (T >= 45)
    a1.plot(T, act / act.max(), color=KEY, lw=2); _axstyle(a1, 'טמפרטורה (°C)', 'פעילות'); a1.axvline(37, color=GR, ls=':', lw=1); a1.set_title('אופטימום טמפרטורה', fontsize=9)
    p = np.linspace(0, 12, 300)
    a2.plot(p, np.exp(-((p - 2) / 1.0) ** 2), color=GOAL, lw=2, label='פפסין (קיבה)'); a2.plot(p, np.exp(-((p - 8) / 1.2) ** 2), color=GIVEN, lw=2, label='טריפסין (מעי)')
    _axstyle(a2, 'pH', ''); a2.legend(fontsize=7, frameon=False); a2.set_title('אופטימום pH', fontsize=9)


@fig('B10-05-e1')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.6))
    _mmplot(ax, 100, 2, 25)
    for s, c in ((2, AUX), (18, GOAL)):
        v = _mm(s, 100, 2); ax.scatter([s], [v], color=c, zorder=5); ax.annotate(f'[S]={s}: v={v:g}', (s, v), xytext=(6, -14), textcoords='offset points', fontsize=9, color=c)
    ax.axhline(100, color=GR, ls='--', lw=1); _axstyle(ax, '[S] (mM)', 'v'); ax.set_ylim(0, 110)


@fig('B10-05-e2')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.4))
    p = np.linspace(0, 12, 300)
    ax.plot(p, np.exp(-((p - 2) / 1.0) ** 2), color=GOAL, lw=2, label='פפסין')
    ax.plot(p, np.exp(-((p - 8) / 1.2) ** 2), color=GIVEN, lw=2, label='טריפסין')
    ax.axvspan(1.5, 3, color=GOAL, alpha=0.08); ax.text(2.2, 1.05, 'קיבה', ha='center', fontsize=8, color=GOAL)
    ax.axvspan(7, 8.5, color=GIVEN, alpha=0.08); ax.text(7.7, 1.05, 'מעי דק', ha='center', fontsize=8, color=GIVEN)
    _axstyle(ax, 'pH', 'פעילות יחסית'); ax.legend(fontsize=8, frameon=False, loc='center right'); ax.set_ylim(0, 1.2)


@fig('B10-05-y1')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.6))
    _mmplot(ax, 80, 5, 50)
    ax.axhline(80, color=GR, ls='--', lw=1); ax.axhline(40, color=GOAL, ls=':', lw=1); ax.plot([5, 5], [0, 40], color=GOAL, ls=':', lw=1)
    ax.text(40, 83, 'Vmax = 80', fontsize=9, color=GR); ax.text(6, 3, 'Km = ?', fontsize=10, color=GOAL)
    _axstyle(ax, '[S] (mM)', 'v'); ax.set_ylim(0, 90)


@fig('B10-05-y2')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.6))
    _mmplot(ax, 100, 2, 40, label='בלי מעכב')
    _mmplot(ax, 100, 8, 40, c=GOAL, label='מעכב תחרותי')
    _mmplot(ax, 50, 2, 40, c=KEY, label='מעכב לא תחרותי', lw=1.6)
    ax.axhline(100, color=GR, ls='--', lw=1); _axstyle(ax, '[S]', 'v'); ax.legend(fontsize=8, frameon=False, loc='lower right'); ax.set_ylim(0, 110)


@fig('B10-05-y3')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.6))
    _mmplot(ax, 100, 2, 20)
    ax.axhline(75, color=GOAL, ls=':', lw=1); ax.plot([6, 6], [0, 75], color=GOAL, ls=':', lw=1); ax.scatter([6], [75], color=GOAL, zorder=5)
    ax.text(6.4, 68, '[S] = 3Km', fontsize=9, color=GOAL); ax.text(2.2, 46, 'Km', fontsize=8, color=GR); ax.scatter([2], [50], color=GR, zorder=5)
    _axstyle(ax, '[S] (mM)', 'v (% מ-Vmax)'); ax.set_ylim(0, 105)


# ---------- B10-06 respiration and fermentation ----------
@fig('B10-06-a')
def _():
    ax = canvas(5.8, 2.8); _lim(ax, -0.3, 9.6, -2.0, 2.0)
    _bx(ax, 0, -0.4, 1.4, 0.8, GIVEN, 'גלוקוז', size=9)
    ax.annotate('', (2.3, 0), (1.45, 0), arrowprops=dict(arrowstyle='-|>', color=GR)); ax.text(1.85, 0.2, 'גליקוליזה', ha='center', fontsize=7); ax.text(1.85, -0.35, '+2 ATP', ha='center', fontsize=7, color=KEY)
    _bx(ax, 2.35, -0.4, 1.4, 0.8, KEY, '2 פירובט', size=9)
    ax.annotate('', (5.0, 1.2), (3.8, 0.3), arrowprops=dict(arrowstyle='-|>', color=AUX)); ax.text(4.0, 1.0, 'עם O₂', fontsize=8, color=AUX)
    _bx(ax, 5.05, 0.8, 4.2, 0.9, AUX, 'מיטוכונדריה: CO₂ + H₂O\n≈ 30 ATP נוספים', size=8)
    ax.annotate('', (5.0, -1.2), (3.8, -0.3), arrowprops=dict(arrowstyle='-|>', color=GOAL)); ax.text(4.0, -1.1, 'בלי O₂', fontsize=8, color=GOAL)
    _bx(ax, 5.05, -1.7, 2.0, 0.9, GOAL, 'שמרים:\nאתנול + CO₂', size=8); _bx(ax, 7.25, -1.7, 2.0, 0.9, PURP, 'שריר, חיידקים:\nחומצה לקטית', size=8)


@fig('B10-06-b')
def _():
    f, ax = plt.subplots(figsize=(4.4, 1.8))
    _hbars(ax, ['נשימה אירובית', 'תסיסה'], [30, 2], [AUX, GOAL], unit=' ATP')
    ax.set_xlim(0, 38); ax.set_title('ATP לכל מולקולת גלוקוז (בקירוב)', fontsize=9)


@fig('B10-06-e1')
def _():
    f, ax = plt.subplots(figsize=(4.8, 1.6))
    x = 0
    for s, v, c in (('180 g גלוקוז', 180, GIVEN),):
        ax.barh(1, v, color=c, alpha=0.6); ax.text(v / 2, 1, s, ha='center', va='center', fontsize=9)
    ax.barh(0, 92, color=GOAL, alpha=0.6); ax.text(46, 0, '92 g אתנול', ha='center', va='center', fontsize=9)
    ax.barh(0, 88, left=92, color=GR, alpha=0.5); ax.text(136, 0, '88 g CO₂', ha='center', va='center', fontsize=9)
    ax.set_xlim(0, 190); ax.axis('off'); ax.set_title('C₆H₁₂O₆ → 2 C₂H₅OH + 2 CO₂ (המסה נשמרת)', fontsize=9)


@fig('B10-06-e2')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.0))
    ax.barh([1], [1], color=AUX, alpha=0.7); ax.text(1.1, 1, 'גלוקוז אחד: 30 ATP (נשימה)', va='center', fontsize=9)
    ax.barh([0], [15], color=GOAL, alpha=0.6); ax.text(15.3, 0, '15 גלוקוז: 30 ATP (תסיסה)', va='center', fontsize=9)
    ax.set_xlim(0, 28); ax.set_yticks([]); ax.set_xlabel('מולקולות גלוקוז', fontsize=9); ax.tick_params(labelsize=8)
    for s in ('top', 'right', 'left'):
        ax.spines[s].set_visible(False)


@fig('B10-06-y1')
def _():
    ax = canvas(4.4, 2.4); _lim(ax, -0.3, 6.3, -0.4, 2.8)
    ax.add_patch(_F10b((0.3, 0), 3.2, 1.6, boxstyle='round,pad=0,rounding_size=0.6', fc='#f6e7c8', ec=KEY))
    rng = np.random.default_rng(1)
    for _ in range(30):
        x, y = 0.6 + rng.random() * 2.6, 0.2 + rng.random() * 1.2
        ax.add_patch(_C10b((x, y), 0.05 + rng.random() * 0.08, fc='white', ec=GR, lw=0.6))
    ax.text(1.9, 2.0, 'בועות CO₂ מנפחות את הבצק', ha='center', fontsize=8, color=GIVEN)
    ax.text(4.0, 1.0, 'האתנול מתאדה\nבאפייה', fontsize=8, color=GOAL)


@fig('B10-06-y2')
def _():
    ax = canvas(5.0, 1.6); _lim(ax, -0.2, 9.6, -0.8, 1.1)
    for i, (s, c, w) in enumerate((('90 g גלוקוז', GIVEN, 1.8), ('0.5 mol', AUX, 1.4), ('1 mol CO₂', KEY, 1.6), ('≈ 22.4 L (0°C)\n≈ 24 L (20°C)', GOAL, 2.4))):
        x = [0, 2.3, 4.2, 6.3][i]; _bx(ax, x, 0, w, 0.8, c, s, size=8)
    for x0, x1 in ((1.85, 2.25), (3.75, 4.15), (5.85, 6.25)):
        ax.annotate('', (x1, 0.4), (x0, 0.4), arrowprops=dict(arrowstyle='-|>', color=GR))


@fig('B10-06-y3')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.4))
    t = np.linspace(0, 10, 300)
    o2 = np.clip(1 - t / 3, 0, 1); eth = np.clip((t - 2.5) / 6, 0, 1); cells = 0.1 + 0.8 / (1 + np.exp(-(t - 3)))
    ax.plot(t, o2, color=GIVEN, lw=2, label='חמצן'); ax.plot(t, eth, color=GOAL, lw=2, label='אתנול'); ax.plot(t, cells, color=AUX, lw=1.6, ls='--', label='תאי שמר')
    ax.axvspan(0, 3, color=GIVEN, alpha=0.06); ax.text(1.5, 1.05, 'נשימה', ha='center', fontsize=8, color=GIVEN); ax.text(6.5, 1.05, 'תסיסה', ha='center', fontsize=8, color=GOAL)
    _axstyle(ax, 'זמן (שעות)', 'כמות יחסית'); ax.legend(fontsize=8, frameon=False, loc='center right'); ax.set_ylim(0, 1.15)


# ---------- B10-07 food ----------
@fig('B10-07-a')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.4))
    t = np.linspace(0, 8, 300); ph = 4.5 + 2.0 / (1 + np.exp((t - 3.5) * 1.3))
    ax.plot(t, ph, color=GOAL, lw=2); ax.axhline(4.6, color=GR, ls=':', lw=1); ax.text(6.0, 4.7, 'הקזאין נקרש', fontsize=8, color=GR)
    _axstyle(ax, 'שעות בטמפרטורת הדגירה', 'pH'); ax.set_ylim(4.2, 6.8)


@fig('B10-07-b')
def _():
    ax = canvas(5.8, 1.6); _lim(ax, -0.2, 9.8, -0.6, 1.1)
    _flow(ax, ['חלב', 'חיידקי חומצה\nלקטית', 'רנט\n(כימוזין)', 'קריש\nונסיוב', 'כבישה\nוהבשלה'], w=1.55, gap=0.45, size=8, cols=[GIVEN, AUX, KEY, GR, PURP])


@fig('B10-07-e1')
def _():
    f, ax = plt.subplots(figsize=(4.0, 2.2))
    ax.bar([0, 1], [10 ** -6.5, 10 ** -4.5], color=[GIVEN, GOAL], alpha=0.8); ax.set_yscale('log')
    ax.set_xticks([0, 1]); ax.set_xticklabels(['חלב pH 6.5', 'יוגורט pH 4.5']); ax.set_ylabel('[H⁺] (M)', fontsize=9); ax.tick_params(labelsize=8)
    ax.set_title('פי 100', fontsize=10, color=GOAL)


@fig('B10-07-e2')
def _():
    ax = canvas(5.4, 1.7); _lim(ax, -0.2, 9.6, -0.8, 1.0)
    for i, (s, c, w) in enumerate((('200 g סוכר\nבליטר', GIVEN, 1.6), ('≈102 g אתנול', GOAL, 1.7), ('÷ 0.79 g/mL\n≈ 129 mL', KEY, 1.8), ('≈ 13% כוהל\n(נפח לנפח)', PURP, 1.9))):
        x = [0, 2.2, 4.5, 6.9][i]; _bx(ax, x, 0, w, 0.85, c, s, size=8)
    for x0, x1 in ((1.65, 2.15), (3.95, 4.45), (6.35, 6.85)):
        ax.annotate('', (x1, 0.42), (x0, 0.42), arrowprops=dict(arrowstyle='-|>', color=GR))
    ax.text(2.0, -0.55, '× 92/180', fontsize=8, color=GR)


@fig('B10-07-y1')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.4))
    T = np.linspace(20, 60, 300); g = np.exp(-((T - 43) / 6) ** 2)
    ax.plot(T, g, color=AUX, lw=2); ax.axvspan(42, 45, color=AUX, alpha=0.12); ax.text(43.5, 1.03, 'דגירה', ha='center', fontsize=8, color=AUX)
    ax.axvspan(20, 25, color=GR, alpha=0.1); ax.text(22.5, 0.5, 'חדר', ha='center', fontsize=8)
    _axstyle(ax, 'טמפרטורה (°C)', 'קצב יצירת חומצה'); ax.set_ylim(0, 1.15)


@fig('B10-07-y2')
def _():
    ax = canvas(5.6, 1.8); _lim(ax, -0.2, 9.6, -0.8, 1.2)
    _flow(ax, ['עמילן\n(בשעורה)', 'עמילאזות\nמהלתת', 'מלטוז\nוגלוקוז', 'שמרים', 'אתנול\n+ CO₂'], w=1.55, gap=0.45, size=8, cols=[GR, KEY, GIVEN, AUX, GOAL])
    ax.text(4.8, -0.6, 'השמרים לא מפרקים עמילן בעצמם', ha='center', fontsize=8, color=GOAL)


@fig('B10-07-y3')
def _():
    ax = canvas(5.8, 1.6); _lim(ax, -0.2, 9.8, -0.6, 1.1)
    _flow(ax, ['גן הכימוזין\n(מעגל)', 'החדרה\nלמיקרואורגניזם', 'תסיסה', 'טיהור', 'כימוזין\nלגבינה'], w=1.55, gap=0.45, size=8, cols=[GOAL, PURP, AUX, KEY, GIVEN])


# ---------- B10-08 spectrophotometry ----------
@fig('B10-08-a')
def _():
    ax = canvas(5.8, 1.8); _lim(ax, -0.3, 9.8, -0.7, 1.3)
    ax.add_patch(_C10b((0.3, 0.4), 0.3, fc='#fff3b0', ec=KEY)); ax.text(0.3, -0.25, 'מקור אור', ha='center', fontsize=8)
    ax.add_patch(plt.Polygon([(1.6, 0.0), (2.3, 0.4), (1.6, 0.8)], fc=PURP, alpha=0.3, ec=PURP)); ax.text(1.9, -0.25, 'בורר אורך גל', ha='center', fontsize=8)
    ax.add_patch(_R10b((4.0, 0.0), 0.7, 0.8, fc=GIVEN, alpha=0.25, ec=INK)); ax.text(4.35, -0.25, 'קובטה (l)', ha='center', fontsize=8)
    ax.add_patch(_R10b((6.6, 0.1), 0.5, 0.6, fc=GR, alpha=0.4)); ax.text(6.85, -0.25, 'גלאי', ha='center', fontsize=8)
    ax.plot([0.6, 1.6], [0.4, 0.4], color=KEY, lw=3); ax.plot([2.3, 4.0], [0.4, 0.4], color=GOAL, lw=3); ax.plot([4.7, 6.6], [0.4, 0.4], color=GOAL, lw=1.2)
    ax.text(3.15, 0.6, 'I₀', fontsize=9, color=GOAL); ax.text(5.6, 0.6, 'I', fontsize=9, color=GOAL)
    ax.text(8.2, 0.4, 'A = log(I₀/I)\n= ε·l·c', fontsize=10, va='center')


@fig('B10-08-b')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.6))
    c = np.array([0, 2, 4, 6, 8, 10]); a = 0.05 * c + np.array([0.0, 0.01, -0.01, 0.015, -0.005, 0.0])
    ax.plot(c, a, 'o', color=GIVEN); ax.plot([0, 10], [0, 0.5], color=GIVEN, lw=1.4)
    ax.plot([0, 7, 7], [0.35, 0.35, 0], color=GOAL, ls='--', lw=1.2); ax.scatter([7], [0.35], color=GOAL, zorder=5)
    ax.text(0.3, 0.37, 'דגימה: A = 0.35', fontsize=8, color=GOAL); ax.text(7.2, 0.03, '7', fontsize=10, color=GOAL)
    _axstyle(ax, 'ריכוז (µg/mL)', 'בליעה A')


@fig('B10-08-e1')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.4))
    T = np.linspace(0.005, 1, 300); ax.plot(100 * T, -np.log10(T), color=GIVEN, lw=2)
    for t, c in ((10, GOAL), (1, KEY), (50, AUX)):
        ax.scatter([t], [-math.log10(t / 100)], color=c, zorder=5); ax.annotate(f'T={t}%: A={-math.log10(t / 100):.1f}', (t, -math.log10(t / 100)), xytext=(8, 2), textcoords='offset points', fontsize=8, color=c)
    _axstyle(ax, 'העברה T (%)', 'בליעה A')


@fig('B10-08-e2')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.6))
    c = np.array([0, 2, 4, 6, 8, 10]); ax.plot(c, 0.05 * c, 'o-', color=GIVEN)
    ax.plot([0, 7, 7], [0.35, 0.35, 0], color=GOAL, ls='--', lw=1.2); ax.scatter([7], [0.35], color=GOAL, zorder=5)
    ax.text(7.2, 0.37, 'c = 0.35 / 0.05 = 7 µg/mL', fontsize=8, color=GOAL, ha='right', va='bottom')
    _axstyle(ax, 'ריכוז (µg/mL)', 'A')


@fig('B10-08-y1')
def _():
    ax = canvas(5.0, 1.6); _lim(ax, -0.2, 9.0, -0.6, 1.1)
    for i, (s, c, w) in enumerate((('A = 0.6', GIVEN, 1.4), ('ε = 6220 M⁻¹cm⁻¹\nl = 1 cm', AUX, 2.6), ('c = 0.6/6220\n≈ 96 µM', GOAL, 2.2))):
        x = [0, 2.0, 5.2][i]; _bx(ax, x, 0, w, 0.85, c, s, size=8)
    ax.annotate('', (1.95, 0.42), (1.45, 0.42), arrowprops=dict(arrowstyle='-|>', color=GR)); ax.annotate('', (5.15, 0.42), (4.65, 0.42), arrowprops=dict(arrowstyle='-|>', color=GR))


@fig('B10-08-y2')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.6))
    c = np.linspace(0, 40, 300); a = 2.2 * (1 - np.exp(-c / 22))
    ax.plot(c, a, color=GIVEN, lw=2); ax.plot([0, 20], [0, 1.2], color=GR, ls=':', lw=1)
    ax.axhspan(0, 1.2, color=AUX, alpha=0.07); ax.text(1, 1.25, 'תחום ליניארי', fontsize=8, color=AUX)
    ax.scatter([31], [1.8], color=GOAL, zorder=5); ax.text(31.5, 1.65, '1.8 (מחוץ לתחום)', fontsize=8, color=GOAL)
    ax.scatter([7.5], [0.45], color=AUX, zorder=5); ax.text(8.2, 0.38, 'אחרי מיהול 1:4: 0.45', fontsize=8, color=AUX)
    _axstyle(ax, 'ריכוז', 'A')


@fig('B10-08-y3')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.4))
    t = np.array([0, 0.5, 1.0, 1.5]); od = 0.1 * 2 ** (t / 0.5)
    ax.semilogy(t, od, 'o-', color=GIVEN, lw=2)
    for x, y in zip(t, od):
        ax.text(x + 0.03, y * 1.1, f'{y:g}', fontsize=8)
    _axstyle(ax, 'שעות', 'OD₆₀₀'); ax.set_title('3 הכפלות ב-1.5 שעות: g = 30 דקות', fontsize=9, color=GOAL)
