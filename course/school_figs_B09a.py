# Biotechnology grade 9, lessons 1-4 (B09-0x-...)
from matplotlib.patches import Circle as _Ci, Rectangle as _Re, FancyBboxPatch as _Fb, Ellipse as _El

PURP = '#8250df'


def _bx(ax, x, y, w, h, c, s='', a=0.25, size=10, tc=INK, ec=None, r=0.08):
    ax.add_patch(_Fb((x, y), w, h, boxstyle=f'round,pad=0,rounding_size={r}', fc=c, alpha=a, ec=ec or c, lw=1.2))
    if s:
        ax.text(x + w / 2, y + h / 2, s, ha='center', va='center', fontsize=size, color=tc)


def _lim(ax, x0, x1, y0, y1):
    ax.set_xlim(x0, x1); ax.set_ylim(y0, y1)


def _atom(ax, cx, cy, shells, label, nuc='', r0=0.32, dr=0.32, ec=GIVEN, size=9):
    ax.add_patch(_Ci((cx, cy), r0 * 0.8, fc=KEY, alpha=0.35, ec=KEY))
    ax.text(cx, cy, nuc or label, ha='center', va='center', fontsize=size)
    for i, n in enumerate(shells):
        r = r0 + dr * (i + 1)
        ax.add_patch(_Ci((cx, cy), r, fill=False, ec=GR, lw=0.8, ls='--'))
        for k in range(n):
            a = 2 * math.pi * k / n + 0.3 * i
            ax.add_patch(_Ci((cx + r * math.cos(a), cy + r * math.sin(a)), 0.06, fc=ec, ec=ec))


def _hbars(ax, labels, vals, cols, unit='', fmt='{:g}'):
    y = np.arange(len(labels))[::-1]
    ax.barh(y, vals, color=cols, alpha=0.8)
    ax.set_yticks(y); ax.set_yticklabels(labels, fontsize=9)
    for yi, v in zip(y, vals):
        ax.text(v, yi, ' ' + fmt.format(v) + unit, va='center', fontsize=9)
    for s in ('top', 'right'):
        ax.spines[s].set_visible(False)
    ax.tick_params(labelsize=8)


# ---------- lesson 1: atoms and bonds ----------
@fig('B09-01-a')
def _():
    ax = canvas(3.6, 3.0); _lim(ax, -1.8, 1.8, -1.6, 1.6)
    _atom(ax, 0, 0, [2, 4], 'C', nuc='6p\n6n', r0=0.42, dr=0.45, size=8)
    ax.text(0, -1.5, 'פחמן: 6 פרוטונים, 6 נייטרונים, 6 אלקטרונים (2, 4)', ha='center', fontsize=8)


@fig('B09-01-b')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(5.6, 2.4))
    for a in (a1, a2):
        a.set_aspect('equal'); a.axis('off')
    _lim(a1, -2.4, 2.4, -1.4, 1.5)
    _atom(a1, -1.2, 0, [2, 8, 1], 'Na', r0=0.18, dr=0.2, size=8)
    _atom(a1, 1.2, 0, [2, 8, 7], 'Cl', r0=0.18, dr=0.2, size=8)
    a1.annotate('', (0.55, 0.55), (-0.45, 0.62), arrowprops=dict(arrowstyle='-|>', color=GOAL, connectionstyle='arc3,rad=-0.4', lw=1.5))
    a1.text(0, 1.3, 'קשר יוני: אלקטרון עובר', ha='center', fontsize=9, color=GOAL)
    a1.text(-1.2, -1.25, 'Na⁺', ha='center', fontsize=10); a1.text(1.2, -1.25, 'Cl⁻', ha='center', fontsize=10)
    _lim(a2, -2.2, 2.2, -1.4, 1.5)
    O, H1, H2 = (0, 0.2), (-1.0, -0.55), (1.0, -0.55)
    for c, (x, y), s in ((GOAL, O, 'O'), (GIVEN, H1, 'H'), (GIVEN, H2, 'H')):
        a2.add_patch(_Ci((x, y), 0.45 if s == 'O' else 0.32, fc=c, alpha=0.25, ec=c)); a2.text(x, y, s, ha='center', va='center', fontsize=11)
    for H in (H1, H2):
        mx, my = (O[0] + H[0]) / 2, (O[1] + H[1]) / 2
        a2.add_patch(_Ci((mx - 0.08, my + 0.05), 0.05, fc=INK)); a2.add_patch(_Ci((mx + 0.08, my - 0.05), 0.05, fc=INK))
    a2.text(0, 1.3, 'קשר קוולנטי: זוג אלקטרונים משותף', ha='center', fontsize=9, color=GIVEN)
    a2.text(0, -1.25, 'H₂O', ha='center', fontsize=10)


@fig('B09-01-e1')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.0))
    _hbars(ax, ['¹⁴C', '¹²C'], [0, 0], ['w', 'w'])
    ax.cla()
    for y, (p, n, s) in enumerate(((6, 8, '¹⁴C'), (6, 6, '¹²C'))):
        ax.barh(y, p, color=KEY, alpha=0.7); ax.barh(y, n, left=p, color=GR, alpha=0.5)
        ax.text(p / 2, y, f'{p} p', ha='center', va='center', fontsize=9); ax.text(p + n / 2, y, f'{n} n', ha='center', va='center', fontsize=9)
        ax.text(p + n + 0.3, y, f'A = {p + n}', va='center', fontsize=9, color=GOAL if s == '¹⁴C' else INK)
    ax.set_yticks([0, 1]); ax.set_yticklabels(['¹⁴C', '¹²C'], fontsize=11); ax.set_xlim(0, 17); ax.set_xticks([])
    for s in ('top', 'right', 'bottom'):
        ax.spines[s].set_visible(False)
    ax.set_title('אותו יסוד (6 פרוטונים), מספר נייטרונים שונה', fontsize=9)


@fig('B09-01-e2')
def _():
    f, ax = plt.subplots(figsize=(4.8, 1.6))
    parts = [('C: 6·12 = 72', 72, GR), ('H: 12·1 = 12', 12, GIVEN), ('O: 6·16 = 96', 96, GOAL)]
    x = 0
    for s, v, c in parts:
        ax.barh(0, v, left=x, color=c, alpha=0.6); ax.text(x + v / 2, 0, s, ha='center', va='center', fontsize=8); x += v
    ax.text(180, 0.5, '180 g/mol', ha='right', fontsize=10, color=KEY)
    ax.set_xlim(0, 182); ax.set_ylim(-0.6, 0.8); ax.axis('off')


@fig('B09-01-y1')
def _():
    ax = canvas(4.4, 2.2); _lim(ax, -3.2, 3.2, -1.3, 1.3)
    _atom(ax, -1.6, 0, [2, 8, 2], 'Mg', nuc='12+', r0=0.2, dr=0.25, size=8)
    _atom(ax, 1.6, 0, [2, 8], 'Mg', nuc='12+', r0=0.2, dr=0.25, size=8, ec=GOAL)
    ax.annotate('', (0.6, 0), (-0.5, 0), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=1.6))
    ax.text(0.05, 0.25, '− 2e⁻', ha='center', color=GOAL, fontsize=9)
    ax.text(-1.6, -1.2, 'Mg (2, 8, 2)', ha='center', fontsize=9); ax.text(1.6, -1.2, 'Mg²⁺ (2, 8)', ha='center', fontsize=9, color=GOAL)


@fig('B09-01-y2')
def _():
    f, ax = plt.subplots(figsize=(4.8, 1.9))
    ax.axvspan(0, 0.4, color=GR, alpha=0.12); ax.axvspan(0.4, 1.7, color=GIVEN, alpha=0.1); ax.axvspan(1.7, 3.2, color=GOAL, alpha=0.1)
    ax.text(0.2, 1.05, 'קוולנטי\nלא קוטבי', ha='center', fontsize=8); ax.text(1.05, 1.05, 'קוולנטי קוטבי', ha='center', fontsize=8, color=GIVEN); ax.text(2.45, 1.05, 'יוני', ha='center', fontsize=8, color=GOAL)
    for s, d, y in (('CH₄', 0.35, 0.3), ('H₂O', 1.24, 0.3), ('MgO', 2.13, 0.3), ('NaCl', 2.23, 0.65)):
        ax.scatter([d], [y], s=40, color=INK, zorder=5); ax.text(d, y + 0.12, s, ha='center', fontsize=9)
    ax.set_xlim(0, 3.2); ax.set_ylim(0, 1.35); ax.set_yticks([]); ax.set_xlabel('הפרש האלקטרושליליות', fontsize=9); ax.tick_params(labelsize=8)


@fig('B09-01-y3')
def _():
    f, ax = plt.subplots(figsize=(5.0, 1.5))
    ax.axis('off'); _lim(ax, -0.2, 10.4, -0.8, 1.1)
    for x, w, s, c in ((0, 1.6, '36 g מים', GIVEN), (3.0, 1.6, '2 mol', AUX), (6.0, 4.2, '≈ 1.2·10²⁴ מולקולות', GOAL)):
        _bx(ax, x, 0, w, 0.7, c, s, size=9)
    for x0, x1, s in ((1.65, 2.95, '÷ 18'), (4.65, 5.95, '× 6.02·10²³')):
        ax.annotate('', (x1, 0.35), (x0, 0.35), arrowprops=dict(arrowstyle='-|>', color=GR)); ax.text((x0 + x1) / 2, -0.4, s, ha='center', fontsize=8, color=GR)


# ---------- lesson 2: water and solutions ----------
def _water(ax, x, y, ang=0, s=0.35, lab_=True):
    ca, sa = math.cos(ang), math.sin(ang)
    rot = lambda dx, dy: (x + dx * ca - dy * sa, y + dx * sa + dy * ca)
    ax.add_patch(_Ci((x, y), s, fc=GOAL, alpha=0.3, ec=GOAL))
    hs = [rot(-0.55 * s * 2, -0.45 * s * 2), rot(0.55 * s * 2, -0.45 * s * 2)]
    for h in hs:
        ax.add_patch(_Ci(h, s * 0.6, fc=GIVEN, alpha=0.3, ec=GIVEN))
    if lab_:
        ax.text(x, y, 'δ−', ha='center', va='center', fontsize=8, color=GOAL)
        for h in hs:
            ax.text(*h, 'δ+', ha='center', va='center', fontsize=7, color=GIVEN)
    return hs


@fig('B09-02-a')
def _():
    ax = canvas(4.2, 2.6); _lim(ax, -2.2, 2.6, -1.4, 1.5)
    hs = _water(ax, -0.9, 0.3, 0)
    O2 = (1.2, -0.2)
    _water(ax, O2[0], O2[1], 2.4)
    ax.plot([hs[1][0], O2[0]], [hs[1][1], O2[1]], color=AUX, ls=':', lw=2)
    ax.text(0.15, -0.75, 'קשר מימן', color=AUX, fontsize=9, ha='center')
    ax.text(0.2, -1.3, 'החמצן מושך אלקטרונים: מולקולה קוטבית', ha='center', fontsize=8)


@fig('B09-02-b')
def _():
    ax = canvas(4.6, 2.2); _lim(ax, -0.2, 6.4, -0.8, 2.4)
    for x0, n, lbl in ((0, 30, 'מרוכז'), (3.6, 30, 'מהול')):
        w = 1.4 if x0 == 0 else 2.6
        ax.add_patch(_Re((x0, 0), w, 1.6 if x0 == 0 else 2.0, fill=False, ec=INK, lw=1.4))
        ax.add_patch(_Re((x0, 0), w, 1.3 if x0 == 0 else 1.9, fc=GIVEN, alpha=0.12))
        rng = np.random.default_rng(3)
        xs = x0 + 0.1 + rng.random(10) * (w - 0.2); ys = 0.1 + rng.random(10) * (1.1 if x0 == 0 else 1.7)
        ax.scatter(xs, ys, s=14, color=GOAL)
        ax.text(x0 + w / 2, -0.4, lbl, ha='center', fontsize=9)
    ax.annotate('', (3.4, 1.0), (1.6, 1.0), arrowprops=dict(arrowstyle='-|>', color=AUX, lw=1.6)); ax.text(2.5, 1.2, '+ מים', ha='center', color=AUX, fontsize=9)
    ax.text(3.2, 2.25, 'כמות המומס לא משתנה: C₁V₁ = C₂V₂', ha='center', fontsize=9, color=GOAL)


def _flask(ax, x, y, w, h, fill, c=GIVEN, label=''):
    ax.add_patch(_Re((x, y), w, h, fill=False, ec=INK, lw=1.3))
    ax.add_patch(_Re((x, y), w, h * fill, fc=c, alpha=0.2))
    if label:
        ax.text(x + w / 2, y - 0.25, label, ha='center', va='top', fontsize=9)


@fig('B09-02-e1')
def _():
    ax = canvas(4.6, 2.0); _lim(ax, -0.2, 7.2, -1.0, 1.8)
    _bx(ax, 0, 0.4, 1.8, 0.8, KEY, '2.93 g NaCl', size=9)
    ax.annotate('', (2.6, 0.8), (1.9, 0.8), arrowprops=dict(arrowstyle='-|>', color=GR))
    _flask(ax, 2.8, 0, 1.4, 1.6, 0.85, label='250 mL')
    ax.text(5.0, 1.2, 'n = 0.2 · 0.25 = 0.05 mol', fontsize=9); ax.text(5.0, 0.6, 'm = 0.05 · 58.5 ≈ 2.93 g', fontsize=9, color=GOAL)


@fig('B09-02-e2')
def _():
    ax = canvas(4.6, 2.0); _lim(ax, -0.2, 7.0, -0.9, 2.0)
    _flask(ax, 0, 0, 0.7, 1.6, 0.9, c=GOAL, label='1 M')
    ax.annotate('', (1.6, 0.6), (0.8, 0.6), arrowprops=dict(arrowstyle='-|>', color=GR)); ax.text(1.2, 0.8, '10 mL', ha='center', fontsize=9, color=GOAL)
    _flask(ax, 1.8, 0, 1.6, 1.6, 0.9, c=GIVEN, label='100 mL של 0.1 M')
    ax.text(4.0, 1.1, '10 mL מהמלאי', fontsize=9, color=GOAL); ax.text(4.0, 0.5, '+ 90 mL מים', fontsize=9, color=GIVEN)


@fig('B09-02-y1')
def _():
    ax = canvas(4.4, 1.8); _lim(ax, -0.2, 7.0, -0.8, 1.6)
    _bx(ax, 0, 0.3, 1.5, 0.8, KEY, '20 g', size=10)
    ax.text(1.8, 0.7, '÷ 180 →', fontsize=9, color=GR); _bx(ax, 3.0, 0.3, 1.6, 0.8, AUX, '0.111 mol', size=9)
    ax.text(4.8, 0.7, '÷ 0.5 L →', fontsize=9, color=GR); ax.text(6.0, 0.7, '0.222 M', fontsize=11, color=GOAL)


@fig('B09-02-y2')
def _():
    ax = canvas(4.8, 2.0); _lim(ax, -0.3, 8.0, -1.0, 2.1)
    for i, c in enumerate(('1', '0.1', '0.01', '0.001')):
        x = i * 2.1
        _flask(ax, x, 0, 0.8, 1.6, 0.8, c=GOAL, label=f'{c} M')
        ax.add_patch(_Re((x, 0), 0.8, 1.28, fc=GOAL, alpha=0.5 / (i + 1) ** 1.2))
        if i < 3:
            ax.annotate('', (x + 1.95, 1.0), (x + 0.9, 1.0), arrowprops=dict(arrowstyle='-|>', color=GR))
            ax.text(x + 1.45, 1.2, '1:10', ha='center', fontsize=8, color=GR)


@fig('B09-02-y3')
def _():
    ax = canvas(3.8, 2.4); _lim(ax, -0.2, 6.0, -0.6, 2.6)
    ax.add_patch(_Fb((0.4, 0), 1.8, 2.2, boxstyle='round,pad=0,rounding_size=0.3', fc=GIVEN, alpha=0.12, ec=GIVEN))
    ax.text(1.3, 1.1, 'NaCl\n0.9%', ha='center', va='center', fontsize=11)
    ax.text(3.0, 1.5, '200 mL · 0.9/100', fontsize=9); ax.text(3.0, 0.8, '= 1.8 g NaCl', fontsize=11, color=GOAL)


# ---------- lesson 3: acids, bases, pH ----------
PH_EX = [(1.5, 'חומצת קיבה'), (2.2, 'מיץ לימון'), (5, 'קפה'), (7, 'מים טהורים'), (7.4, 'דם'), (8.3, 'סודה לשתייה'), (11.5, 'אמוניה'), (12.8, 'אקונומיקה')]


@fig('B09-03-a')
def _():
    f, ax = plt.subplots(figsize=(5.6, 1.9))
    cmap = plt.get_cmap('RdYlBu')
    for p in range(15):
        ax.add_patch(_Re((p - 0.5, 0), 1, 0.5, fc=cmap(p / 14), ec='white'))
        ax.text(p, 0.25, str(p), ha='center', va='center', fontsize=8)
    for i, (p, s) in enumerate(PH_EX):
        y = 0.7 + 0.36 * (i % 3)
        ax.plot([p, p], [0.5, y - 0.05], color=GR, lw=0.8); ax.text(p, y, s, ha='center', fontsize=8)
    ax.text(0, -0.35, 'חומצי', fontsize=9, color=GOAL); ax.text(14, -0.35, 'בסיסי', fontsize=9, color=GIVEN, ha='right')
    ax.set_xlim(-0.6, 14.6); ax.set_ylim(-0.5, 1.6); ax.axis('off')


@fig('B09-03-b')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.6))
    v = np.linspace(0, 10, 200)
    ax.plot(v, np.clip(7 - 4 * np.log10(1 + v), 2, 7), color=GOAL, lw=2, label='מים')
    ax.plot(v, 7.4 - 0.06 * v - 0.0003 * v ** 3, color=GIVEN, lw=2, label='בופר')
    ax.set_xlabel('חומצה שהוספה (טיפות)', fontsize=9); ax.set_ylabel('pH', fontsize=9); ax.set_ylim(1.5, 8)
    ax.legend(fontsize=9, frameon=False); ax.tick_params(labelsize=8); ax.grid(True, color='#eeeeee')


@fig('B09-03-e1')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.4))
    ph = [3, 4, 5]; c = [10.0 ** -p for p in ph]
    ax.bar([0, 1, 2], c, color=[GOAL, KEY, GIVEN], alpha=0.8); ax.set_yscale('log')
    ax.set_xticks([0, 1, 2]); ax.set_xticklabels([f'pH {p}' for p in ph]); ax.set_ylabel('[H⁺] (M)', fontsize=9)
    ax.annotate('', (2, 1.2e-5), (0, 1.2e-3), arrowprops=dict(arrowstyle='-|>', color=GR, connectionstyle='arc3,rad=-0.3'))
    ax.text(1.3, 3e-4, 'פי 100', fontsize=9, color=GR); ax.tick_params(labelsize=8)


def _titr(ax, veq, vmax, c=GIVEN):
    v = np.linspace(0, vmax, 400)
    ph = 1 + 12 / (1 + np.exp(-(v - veq) * 2.2))
    ax.plot(v, ph, color=c, lw=2); ax.axvline(veq, color=GOAL, ls='--', lw=1); ax.axhline(7, color=GR, ls=':', lw=1)
    ax.set_ylabel('pH', fontsize=9); ax.tick_params(labelsize=8); ax.grid(True, color='#eeeeee')


@fig('B09-03-e2')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.6))
    _titr(ax, 10, 20)
    ax.set_xlabel('NaOH 0.2 M שהוספו (mL)', fontsize=9); ax.text(10.4, 3, 'נקודת הסתירה: 10 mL', color=GOAL, fontsize=9)


@fig('B09-03-y1')
def _():
    f, ax = plt.subplots(figsize=(5.2, 1.4))
    cmap = plt.get_cmap('RdYlBu')
    for p in range(15):
        ax.add_patch(_Re((p - 0.5, 0), 1, 0.5, fc=cmap(p / 14), ec='white')); ax.text(p, 0.25, str(p), ha='center', va='center', fontsize=8)
    ax.annotate('HCl 0.01 M = 10⁻² M', (2, 0.5), xytext=(2, 1.0), ha='center', fontsize=9, color=GOAL, arrowprops=dict(arrowstyle='-|>', color=GOAL))
    ax.set_xlim(-0.6, 14.6); ax.set_ylim(-0.1, 1.3); ax.axis('off')


@fig('B09-03-y2')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.2))
    ax.bar([0, 1], [1e-2, 1e-3], color=[GOAL, KEY], alpha=0.8); ax.set_yscale('log')
    ax.set_xticks([0, 1]); ax.set_xticklabels(['מיץ לימון pH 2', 'מהול פי 10 → pH 3']); ax.set_ylabel('[H⁺] (M)', fontsize=9); ax.tick_params(labelsize=8)


@fig('B09-03-y3')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.4))
    ax.bar([0, 0.9], [7, 7], width=0.35, color=GR, alpha=0.4, label='לפני')
    ax.bar([0.35, 1.25], [3, 6.8], width=0.35, color=[GOAL, GIVEN], alpha=0.85, label='אחרי')
    ax.set_xticks([0.18, 1.08]); ax.set_xticklabels(["מבחנה א'", "מבחנה ב' (בופר)"]); ax.set_ylabel('pH', fontsize=9)
    ax.text(0.35, 3.2, '×10⁴ H⁺', ha='center', fontsize=8, color=GOAL); ax.text(1.25, 7.0, '×1.6', ha='center', fontsize=8, color=GIVEN)
    ax.legend(fontsize=8, frameon=False, loc='upper right'); ax.set_ylim(0, 9); ax.tick_params(labelsize=8)


# ---------- lesson 4: carbohydrates and lipids ----------
def _hex(ax, x, y, r=0.32, c=GIVEN, s=''):
    pts = [(x + r * math.cos(math.radians(60 * k + 30)), y + r * math.sin(math.radians(60 * k + 30))) for k in range(6)]
    ax.add_patch(plt.Polygon(pts, fc=c, alpha=0.25, ec=c, lw=1.2))
    if s:
        ax.text(x, y, s, ha='center', va='center', fontsize=7)


def _drop(ax, x, y, s='H₂O'):
    ax.add_patch(_Ci((x, y), 0.17, fc=AUX, alpha=0.3, ec=AUX)); ax.text(x, y - 0.32, s, ha='center', fontsize=7, color=AUX)


@fig('B09-04-a')
def _():
    ax = canvas(5.0, 2.2); _lim(ax, -0.5, 7.4, -1.3, 1.2)
    _hex(ax, 0, 0.3); ax.text(0.5, 0.3, '+', fontsize=12); _hex(ax, 1.0, 0.3)
    ax.annotate('', (2.9, 0.55), (1.6, 0.55), arrowprops=dict(arrowstyle='-|>', color=AUX, lw=1.5)); ax.text(2.25, 0.75, 'עיבוי', ha='center', color=AUX, fontsize=9)
    ax.annotate('', (1.6, 0.05), (2.9, 0.05), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=1.5)); ax.text(2.25, -0.25, 'הידרוליזה', ha='center', color=GOAL, fontsize=9)
    _hex(ax, 3.4, 0.3); _hex(ax, 4.0, 0.3); ax.plot([3.68, 3.72], [0.3, 0.3], color=INK, lw=2)
    ax.text(4.6, 0.3, '+', fontsize=12); _drop(ax, 5.1, 0.3)
    ax.text(0.5, -0.9, 'מונומרים', ha='center', fontsize=9); ax.text(3.7, -0.9, 'דימר', ha='center', fontsize=9)


@fig('B09-04-b')
def _():
    ax = canvas(4.8, 2.4); _lim(ax, -0.4, 6.4, -0.4, 2.6)
    _bx(ax, 0, 0.1, 0.9, 2.2, KEY, 'גליצרול', size=9)
    for i, kink in enumerate((False, False, True)):
        y = 0.4 + i * 0.75
        xs = np.linspace(1.0, 5.6, 14); ys = y + 0.12 * (-1) ** np.arange(14)
        if kink:
            ys = ys + np.where(xs > 3.2, (xs - 3.2) * 0.25, 0)
        ax.plot(xs, ys, color=GOAL if kink else GIVEN, lw=1.8)
    ax.text(5.8, 0.4, 'רווית', fontsize=8, color=GIVEN, va='center'); ax.text(5.8, 2.2, 'בלתי רווית', fontsize=8, color=GOAL, va='center')
    ax.text(3.2, -0.3, 'טריגליצריד: גליצרול + 3 חומצות שומן', ha='center', fontsize=9)


@fig('B09-04-e1')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.2))
    el = ['C', 'H', 'O']; g = [6, 12, 6]; m = [12, 22, 11]
    x = np.arange(3)
    ax.bar(x - 0.2, [2 * v for v in g], width=0.38, color=GR, alpha=0.5, label='2 גלוקוז')
    ax.bar(x + 0.2, m, width=0.38, color=GIVEN, alpha=0.85, label='מלטוז')
    for xi, a, b in zip(x, [2 * v for v in g], m):
        ax.text(xi - 0.2, a + 0.3, str(a), ha='center', fontsize=8); ax.text(xi + 0.2, b + 0.3, str(b), ha='center', fontsize=8)
    ax.set_xticks(x); ax.set_xticklabels(el); ax.legend(fontsize=8, frameon=False); ax.set_title('ההפרש: H₂ ו-O אחד = מולקולת מים', fontsize=9)
    ax.tick_params(labelsize=8)


@fig('B09-04-e2')
def _():
    ax = canvas(5.0, 1.6); _lim(ax, -0.5, 8.5, -0.9, 0.8)
    for i in range(6):
        _hex(ax, i * 0.62, 0.2, r=0.28)
    ax.text(4.0, 0.2, '…', fontsize=14, va='center')
    for i in range(2):
        _hex(ax, 4.6 + i * 0.62, 0.2, r=0.28)
    for i in range(5):
        _drop(ax, i * 0.62 + 0.31, -0.35, '')
    ax.text(7.6, 0.2, 'n = 1000', fontsize=9, va='center'); ax.text(7.6, -0.4, '999 מים', fontsize=9, va='center', color=AUX)


@fig('B09-04-y1')
def _():
    ax = canvas(4.8, 1.8); _lim(ax, -0.5, 6.8, -0.9, 1.0)
    _hex(ax, 0, 0.2, c=PURP, s='גלקטוז'); _hex(ax, 0.62, 0.2, c=GIVEN, s='גלוקוז'); ax.text(0.3, -0.45, 'לקטוז', ha='center', fontsize=9)
    ax.annotate('', (2.4, 0.2), (1.2, 0.2), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=1.5)); ax.text(1.8, 0.45, 'לקטאז + H₂O', ha='center', fontsize=8, color=GOAL)
    _hex(ax, 3.0, 0.2, c=PURP, s='גלקטוז'); ax.text(3.55, 0.2, '+', fontsize=12, va='center'); _hex(ax, 4.1, 0.2, c=GIVEN, s='גלוקוז')


@fig('B09-04-y2')
def _():
    ax = canvas(4.8, 2.2); _lim(ax, -0.4, 6.6, -0.3, 2.5)
    _bx(ax, 0, 0.1, 0.8, 2.1, KEY, 'גליצרול', size=8)
    for i in range(3):
        y = 0.4 + i * 0.7
        ax.plot(np.linspace(1.4, 4.6, 10), y + 0.1 * (-1) ** np.arange(10), color=GIVEN, lw=1.6)
        _drop(ax, 1.1, y + 0.12, ''); ax.plot([0.8, 0.95], [y, y], color=INK)
    ax.text(5.4, 1.1, '3 H₂O', fontsize=11, color=AUX, va='center')


@fig('B09-04-y3')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.0))
    _hbars(ax, ['10 g שומן', '10 g סוכר'], [90, 40], [KEY, GIVEN], unit=' kcal')
    ax.set_xlim(0, 110)


