# Biotechnology grade 9, lessons 5-8. Uses helpers from school_figs_B09a.py
from matplotlib.patches import Circle as _Ci2, Rectangle as _Re2, Ellipse as _El2, FancyBboxPatch as _Fb2

BASEC = {'A': '#1a7f37', 'T': '#d1242f', 'G': '#e16f24', 'C': '#1f6feb', 'U': '#8250df'}
PAIR = {'A': 'T', 'T': 'A', 'G': 'C', 'C': 'G'}


# ---------- lesson 5: proteins ----------
@fig('B09-05-a')
def _():
    ax = canvas(3.8, 2.6); _lim(ax, -2.2, 2.4, -1.5, 1.5)
    C = (0, 0)
    ax.add_patch(_Ci2(C, 0.28, fc=GR, alpha=0.3, ec=GR)); ax.text(0, 0, 'C', ha='center', va='center')
    for (x, y), s, c in [((-1.3, 0), 'H₂N', GIVEN), ((1.4, 0), 'COOH', GOAL), ((0, 1.05), 'H', GR), ((0, -1.05), 'R', KEY)]:
        ax.plot([C[0], x * 0.72], [C[1], y * 0.72], color=INK, lw=1.4)
        _bx(ax, x - 0.42, y - 0.22, 0.84, 0.44, c, s, size=9)
    ax.text(-1.3, -0.5, 'קבוצת אמינו', ha='center', fontsize=8, color=GIVEN); ax.text(1.4, -0.5, 'קבוצת קרבוקסיל', ha='center', fontsize=8, color=GOAL)
    ax.text(0.65, -1.05, 'שייר: שונה בכל אחת מ-20', fontsize=8, color=KEY, va='center')


@fig('B09-05-b')
def _():
    f, axs = plt.subplots(1, 4, figsize=(6.2, 1.9))
    for a, t in zip(axs, ('ראשוני', 'שניוני', 'שלישוני', 'רבעוני')):
        a.set_aspect('equal'); a.axis('off'); a.set_title(t, fontsize=9); a.set_xlim(-1.2, 1.2); a.set_ylim(-1.1, 1.1)
    cols = [GIVEN, GOAL, AUX, KEY, PURP]
    for i in range(7):
        axs[0].add_patch(_Ci2((-1.0 + i * 0.33, 0), 0.15, fc=cols[i % 5], alpha=0.6))
    t = np.linspace(0, 6 * np.pi, 300); axs[1].plot(0.35 * np.cos(t), -0.9 + t / (6 * np.pi) * 1.8, color=GIVEN, lw=2)
    t = np.linspace(0, 1, 300); axs[2].plot(0.7 * np.sin(9 * t) * np.cos(3 * t), 0.7 * np.cos(7 * t) * np.sin(4 * t + 0.5), color=AUX, lw=1.8)
    for (x, y), c in zip([(-0.4, 0.4), (0.4, 0.4), (-0.4, -0.4), (0.4, -0.4)], (GOAL, GIVEN, GIVEN, GOAL)):
        axs[3].add_patch(_El2((x, y), 0.7, 0.65, fc=c, alpha=0.35, ec=c))


@fig('B09-05-e1')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.4))
    n = np.arange(1, 6); v = 20.0 ** n
    ax.bar(n, v, color=[GOAL if k == 3 else GIVEN for k in n], alpha=0.8); ax.set_yscale('log')
    for k, x in zip(n, v):
        ax.text(k, x * 1.5, f'{int(x):,}', ha='center', fontsize=8)
    ax.set_xlabel('אורך הפפטיד (חומצות אמינו)', fontsize=9); ax.set_ylabel('מספר רצפים אפשריים', fontsize=9); ax.tick_params(labelsize=8); ax.set_ylim(1, 1e8)


@fig('B09-05-e2')
def _():
    ax = canvas(5.0, 1.5); _lim(ax, -0.4, 9.4, -0.9, 0.9)
    cols = [GIVEN, GOAL, AUX, KEY, PURP]
    for i in range(6):
        ax.add_patch(_Ci2((i * 0.8, 0.2), 0.25, fc=cols[i % 5], alpha=0.55)); ax.text(i * 0.8, 0.2, str(i + 1), ha='center', va='center', fontsize=8)
        if i:
            ax.plot([i * 0.8 - 0.55, i * 0.8 - 0.25], [0.2, 0.2], color=INK, lw=2)
    ax.text(5.1, 0.2, '…', fontsize=14, va='center'); ax.add_patch(_Ci2((6.0, 0.2), 0.25, fc=GIVEN, alpha=0.55)); ax.text(6.0, 0.2, '300', ha='center', va='center', fontsize=7)
    ax.text(7.0, 0.45, '299 קשרים פפטידיים', fontsize=9, color=INK); ax.text(7.0, -0.1, '≈ 300·110 ≈ 33 kDa', fontsize=9, color=GOAL)


@fig('B09-05-y1')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.4))
    T = np.linspace(30, 75, 200); fr = 1 / (1 + np.exp((T - 58) / 2.5))
    ax.plot(T, 100 * fr, color=GIVEN, lw=2); ax.axvspan(36, 38, color=AUX, alpha=0.15); ax.axvspan(41, 43, color=GOAL, alpha=0.12)
    ax.text(37, 30, 'גוף', ha='center', fontsize=8, color=AUX); ax.text(42, 30, 'חום גבוה', ha='center', fontsize=8, color=GOAL)
    ax.set_xlabel('טמפרטורה (°C)', fontsize=9); ax.set_ylabel('% חלבון במבנה תקין', fontsize=9); ax.tick_params(labelsize=8); ax.grid(True, color='#eeeeee')
    ax.set_title('דוגמה סכמטית: אחרי סף מסוים החלבון מאבד את המבנה', fontsize=8)


@fig('B09-05-y2')
def _():
    f, ax = plt.subplots(figsize=(3.0, 3.0))
    names = ['Gly', 'Ala', 'Ser', 'Lys', '…']
    for i in range(5):
        for j in range(5):
            c = GOAL if (i, j) in ((1, 2), (2, 1)) else '#f0f3f6'
            ax.add_patch(_Re2((j, 4 - i), 1, 1, fc=c, alpha=0.5 if c == GOAL else 1, ec='white'))
            if i < 4 and j < 4:
                ax.text(j + 0.5, 4.5 - i, f'{names[i][0]}-{names[j][0]}', ha='center', va='center', fontsize=7)
    ax.set_xlim(0, 5); ax.set_ylim(0, 5); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title('20 × 20 = 400 (A-S ≠ S-A)', fontsize=9)


@fig('B09-05-y3')
def _():
    ax = canvas(3.6, 2.6); _lim(ax, -1.6, 1.8, -1.4, 1.4)
    for (x, y), c, s in zip([(-0.55, 0.5), (0.55, 0.5), (-0.55, -0.5), (0.55, -0.5)], (GOAL, GIVEN, GIVEN, GOAL), ('α', 'β', 'β', 'α')):
        ax.add_patch(_El2((x, y), 1.0, 0.9, fc=c, alpha=0.3, ec=c)); ax.text(x, y, s, ha='center', va='center', fontsize=11)
        ax.add_patch(_Ci2((x * 0.6, y * 0.6), 0.09, fc=KEY))
    ax.text(0, -1.3, 'המוגלובין: 4 שרשראות, 4 קבוצות הם (כתום)', ha='center', fontsize=8)


# ---------- lesson 6: nucleic acids ----------
def _ladder(ax, seq, x0=0, y0=0, dx=0.55, top=True, show_comp=True, hb=False):
    for i, b in enumerate(seq):
        x = x0 + i * dx
        ax.add_patch(_Re2((x - 0.22, y0), 0.44, 0.45, fc=BASEC[b], alpha=0.45, ec=BASEC[b]))
        ax.text(x, y0 + 0.22, b, ha='center', va='center', fontsize=9)
        if show_comp:
            c = PAIR[b]
            ax.add_patch(_Re2((x - 0.22, y0 - 0.75), 0.44, 0.45, fc=BASEC[c], alpha=0.45, ec=BASEC[c]))
            ax.text(x, y0 - 0.53, c, ha='center', va='center', fontsize=9)
            nb = 3 if b in 'GC' else 2
            for k in range(nb):
                xx = x - 0.12 + 0.24 * k / max(nb - 1, 1)
                ax.plot([xx, xx], [y0 - 0.28, y0 - 0.02], color=GR, lw=0.9, ls=':' if hb else '-')
    ax.plot([x0 - 0.3, x0 + (len(seq) - 1) * dx + 0.3], [y0 + 0.52] * 2, color=INK, lw=2)
    if show_comp:
        ax.plot([x0 - 0.3, x0 + (len(seq) - 1) * dx + 0.3], [y0 - 0.82] * 2, color=INK, lw=2)


@fig('B09-06-a')
def _():
    ax = canvas(5.0, 2.0); _lim(ax, -1.2, 5.8, -1.4, 1.2)
    _ladder(ax, 'ATGCGTAC', hb=True)
    ax.text(-0.75, 0.25, "5'", fontsize=9); ax.text(4.4, 0.25, "3'", fontsize=9); ax.text(-0.75, -0.55, "3'", fontsize=9); ax.text(4.4, -0.55, "5'", fontsize=9)
    ax.text(2.0, -1.3, 'A–T: שני קשרי מימן · G–C: שלושה', ha='center', fontsize=9)


@fig('B09-06-b')
def _():
    ax = canvas(4.2, 2.0); _lim(ax, -0.4, 6.2, -0.8, 1.4)
    ax.add_patch(_Ci2((0.5, 0.5), 0.42, fc=KEY, alpha=0.35, ec=KEY)); ax.text(0.5, 0.5, 'P', ha='center', va='center')
    pts = [(2.0 + 0.55 * math.cos(math.radians(90 + 72 * k)), 0.5 + 0.55 * math.sin(math.radians(90 + 72 * k))) for k in range(5)]
    ax.add_patch(plt.Polygon(pts, fc=GIVEN, alpha=0.25, ec=GIVEN)); ax.text(2.0, 0.45, 'סוכר', ha='center', va='center', fontsize=8)
    _bx(ax, 3.3, 0.15, 1.2, 0.7, AUX, 'בסיס', size=9)
    ax.plot([0.92, 1.5], [0.5, 0.5], color=INK); ax.plot([2.55, 3.3], [0.5, 0.5], color=INK)
    ax.text(0.5, -0.4, 'פוספט', ha='center', fontsize=8); ax.text(2.0, -0.4, 'דאוקסיריבוז / ריבוז', ha='center', fontsize=8); ax.text(3.9, -0.4, 'A, G, C, T / U', ha='center', fontsize=8)
    ax.text(5.0, 0.5, '= נוקלאוטיד', fontsize=10, va='center')


@fig('B09-06-e1')
def _():
    ax = canvas(5.0, 1.8); _lim(ax, -1.2, 5.0, -1.2, 1.0)
    _ladder(ax, 'ATGGCTTA')
    ax.text(-0.95, 0.2, "5'", fontsize=9); ax.text(4.2, 0.2, "3'", fontsize=9); ax.text(-0.95, -0.55, "3'", fontsize=9, color=GOAL); ax.text(4.2, -0.55, "5'", fontsize=9, color=GOAL)


@fig('B09-06-e2')
def _():
    f, ax = plt.subplots(figsize=(3.4, 2.4))
    ax.pie([30, 30, 20, 20], labels=['A 30%', 'T 30%', 'G 20%', 'C 20%'], colors=[BASEC[b] for b in 'ATGC'], wedgeprops=dict(alpha=0.55, ec='white'), textprops=dict(fontsize=9), startangle=90)


@fig('B09-06-y1')
def _():
    f, ax = plt.subplots(figsize=(3.8, 2.2))
    v = [35, 35, 15, 15]
    ax.bar(range(4), v, color=[BASEC[b] for b in 'ATGC'], alpha=0.6)
    for i, x in enumerate(v):
        ax.text(i, x + 1, f'{x}%', ha='center', fontsize=9, color=GOAL if i < 2 else INK)
    ax.set_xticks(range(4)); ax.set_xticklabels(list('ATGC')); ax.set_ylim(0, 45); ax.tick_params(labelsize=9)
    ax.set_title('G = C = 15%  ⇒  A = T = (100 − 30)/2', fontsize=9)


@fig('B09-06-y2')
def _():
    ax = canvas(5.6, 1.8); _lim(ax, -0.6, 6.0, -1.3, 1.0)
    _ladder(ax, 'AGCTTGATCA', dx=0.58)
    ax.text(2.6, -1.2, '4 זוגות G–C · 3 + 6 זוגות A–T · 2 = 24', ha='center', fontsize=9, color=GOAL)


@fig('B09-06-y3')
def _():
    f, ax = plt.subplots(figsize=(4.6, 1.8))
    ax.set_xscale('log')
    for v, s, y in ((0.34e-9, 'זוג בסיסים 0.34 nm', 0.0), (1e-6, 'חיידק ≈ 1 µm', 0.5), (1e-5, 'גרעין התא ≈ 10 µm', 0.0), (1.05, 'DNA אנושי (סט אחד) ≈ 1 m', 0.5)):
        ax.scatter([v], [y], s=50, color=GOAL if v > 0.5 else GIVEN, zorder=5); ax.text(v, y + 0.18, s, ha='center', fontsize=8)
    ax.set_ylim(-0.3, 1.0); ax.set_yticks([]); ax.set_xlim(1e-10, 10); ax.set_xlabel('מטרים (סקלה לוגריתמית)', fontsize=8); ax.tick_params(labelsize=7)
    for s in ('top', 'left', 'right'):
        ax.spines[s].set_visible(False)


# ---------- lesson 7: the cell ----------
@fig('B09-07-a')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(5.8, 2.6), gridspec_kw={'width_ratios': [1, 1.6]})
    for a in (a1, a2):
        a.set_aspect('equal'); a.axis('off')
    _lim(a1, -1.5, 1.5, -1.3, 1.3); a1.set_title('פרוקריוט (חיידק)', fontsize=9)
    a1.add_patch(_Fb2((-1.2, -0.55), 2.4, 1.1, boxstyle='round,pad=0,rounding_size=0.5', fc='#fff8c5', ec=KEY, lw=2))
    t = np.linspace(0, 1, 200); a1.plot(-0.4 + 0.5 * np.sin(14 * t) * t, -0.2 + 0.4 * np.cos(11 * t), color=GOAL, lw=1)
    a1.add_patch(_Ci2((0.6, 0.15), 0.12, fill=False, ec=PURP, lw=1.2))
    for x in np.linspace(-0.9, 0.9, 7):
        a1.add_patch(_Ci2((x, -0.38), 0.03, fc=INK))
    a1.text(-0.4, 0.75, 'DNA חופשי', fontsize=7, color=GOAL, ha='center'); a1.text(0.75, 0.6, 'פלסמיד', fontsize=7, color=PURP); a1.text(0, -0.95, 'דופן + קרום, ריבוזומים', fontsize=7, ha='center')
    _lim(a2, -2.2, 2.2, -1.6, 1.6); a2.set_title('אאוקריוט (תא בעל חיים)', fontsize=9)
    a2.add_patch(_El2((0, 0), 4.0, 2.8, fc='#ddf4ff', ec=GIVEN, lw=1.5))
    a2.add_patch(_Ci2((-0.3, 0.2), 0.6, fc=GOAL, alpha=0.2, ec=GOAL)); a2.text(-0.3, 0.2, 'גרעין', ha='center', va='center', fontsize=8)
    for (x, y) in ((1.0, 0.5), (0.8, -0.7)):
        a2.add_patch(_El2((x, y), 0.6, 0.3, fc=KEY, alpha=0.4, ec=KEY)); 
    a2.text(1.35, -0.25, 'מיטוכונדריה', fontsize=7, ha='center', color=KEY)
    for k in range(3):
        a2.plot(np.linspace(-1.5, -0.9, 20), -0.6 - 0.15 * k + 0.05 * np.sin(np.linspace(0, 8, 20)), color=AUX, lw=1.2)
    a2.text(-1.2, -1.15, 'גולג׳י / ER', fontsize=7, color=AUX, ha='center')


@fig('B09-07-b')
def _():
    f, ax = plt.subplots(figsize=(5.0, 1.8))
    ax.set_xscale('log')
    items = [(1e-9 * 2, 'חלבון ~2 nm'), (1e-7, 'נגיף ~100 nm'), (2e-6, 'חיידק ~2 µm'), (2e-5, 'תא אנושי ~20 µm'), (1e-4, 'ביצית ~0.1 mm')]
    for i, (v, s) in enumerate(items):
        ax.scatter([v], [0], s=60, color=[PURP, GOAL, KEY, GIVEN, AUX][i], zorder=5); ax.text(v, 0.25 + 0.3 * (i % 2), s, ha='center', fontsize=8)
    ax.axvspan(2e-7, 1e-3, color=GIVEN, alpha=0.06); ax.text(1e-5, -0.55, 'נראה במיקרוסקופ אור (מעל ~0.2 µm)', ha='center', fontsize=8, color=GIVEN)
    ax.set_ylim(-0.8, 1.0); ax.set_yticks([]); ax.set_xlim(5e-10, 1e-3); ax.tick_params(labelsize=7)
    for s in ('top', 'left', 'right'):
        ax.spines[s].set_visible(False)


def _scalebar(ax, x, y, L, s, c=INK):
    ax.plot([x, x + L], [y, y], color=c, lw=3, solid_capstyle='butt'); ax.text(x + L / 2, y - 0.25, s, ha='center', fontsize=9, color=c)


@fig('B09-07-e1')
def _():
    ax = canvas(4.4, 2.0); _lim(ax, -0.4, 7.0, -0.8, 2.0)
    ax.add_patch(_El2((1.3, 0.9), 2.4, 1.6, fc='#ddf4ff', ec=GIVEN)); ax.add_patch(_Ci2((1.0, 1.0), 0.35, fc=GOAL, alpha=0.2))
    ax.annotate('', (2.5, -0.1), (0.1, -0.1), arrowprops=dict(arrowstyle='<->', color=INK)); ax.text(1.3, -0.45, '4 mm בתמונה', ha='center', fontsize=9)
    ax.text(3.2, 1.3, 'הגדלה: 40 × 10 = 400', fontsize=9); ax.text(3.2, 0.7, '4 mm ÷ 400 = 0.01 mm', fontsize=9); ax.text(3.2, 0.1, '= 10 µm', fontsize=11, color=GOAL)


@fig('B09-07-e2')
def _():
    ax = canvas(5.0, 1.3); _lim(ax, -0.2, 10.4, -0.8, 0.9)
    for i in range(12):
        ax.add_patch(_Fb2((i * 0.6, 0), 0.52, 0.3, boxstyle='round,pad=0,rounding_size=0.15', fc='#fff8c5', ec=KEY))
    ax.text(7.5, 0.15, '…', fontsize=14, va='center'); ax.text(8.2, 0.15, '× 500', fontsize=11, color=GOAL, va='center')
    _scalebar(ax, 0, -0.35, 7.2, '1 mm = 1000 µm; כל חיידק 2 µm')


@fig('B09-07-y1')
def _():
    ax = canvas(4.6, 2.6); _lim(ax, -2.8, 2.8, -1.6, 1.6)
    ax.add_patch(_El2((-0.9, 0), 3.0, 2.6, fc=KEY, alpha=0.12, ec=KEY)); ax.add_patch(_El2((0.9, 0), 3.0, 2.6, fc=GIVEN, alpha=0.12, ec=GIVEN))
    ax.text(-1.7, 1.15, 'פרוקריוט', ha='center', color=KEY, fontsize=9); ax.text(1.7, 1.15, 'אאוקריוט', ha='center', color=GIVEN, fontsize=9)
    for s, y in (('DNA חופשי', 0.4), ('תא קטן', -0.1), ('פלסמידים', -0.6)):
        ax.text(-1.55, y, s, ha='center', fontsize=8)
    for s, y in (('ריבוזומים', 0.45), ('קרום תא', 0.0), ('DNA', -0.45)):
        ax.text(0, y, s, ha='center', fontsize=8, color=AUX)
    for s, y in (('גרעין', 0.4), ('מיטוכונדריה', -0.1), ('ER, גולג׳י', -0.6)):
        ax.text(1.55, y, s, ha='center', fontsize=8)


@fig('B09-07-y2')
def _():
    ax = canvas(4.2, 2.0); _lim(ax, -0.4, 6.4, -0.8, 1.8)
    ax.add_patch(_El2((1.5, 0.9), 1.5, 0.8, fc=KEY, alpha=0.35, ec=KEY)); ax.annotate('', (2.25, 0.25), (0.75, 0.25), arrowprops=dict(arrowstyle='<->', color=INK))
    ax.text(1.5, -0.1, '1.5 cm בציור', ha='center', fontsize=9)
    _scalebar(ax, 3.2, 1.2, 2.5, '5 cm = 10 µm', c=GIVEN); ax.text(3.2, 0.3, '1.5 · (10/5) = 3 µm', fontsize=10, color=GOAL)


@fig('B09-07-y3')
def _():
    ax = canvas(4.4, 2.4); _lim(ax, -0.2, 6.2, -1.3, 1.3)
    ax.add_patch(_Ci2((1.2, 0), 1.1, fc=GIVEN, alpha=0.2, ec=GIVEN)); ax.text(1.2, 0, '20 µm', ha='center', va='center', fontsize=9)
    ax.add_patch(_Ci2((3.0, 0), 0.11, fc=KEY, alpha=0.6, ec=KEY)); ax.text(3.0, -0.35, '2 µm', ha='center', fontsize=8)
    ax.text(3.6, 0.5, 'קוטר פי 10', fontsize=9); ax.text(3.6, -0.1, 'נפח פי 10³ = 1000', fontsize=10, color=GOAL)


# ---------- lesson 8: membrane and transport ----------
def _bilayer(ax, x0, x1, y, n=None, h=0.9):
    n = n or int((x1 - x0) / 0.25)
    for i in range(n):
        x = x0 + i * (x1 - x0) / (n - 1)
        for s in (1, -1):
            yy = y + s * h / 2
            ax.add_patch(_Ci2((x, yy), 0.09, fc=GIVEN, alpha=0.6, ec=GIVEN))
            ax.plot([x - 0.03, x - 0.03], [yy - s * 0.09, yy - s * 0.4], color=KEY, lw=1); ax.plot([x + 0.03, x + 0.03], [yy - s * 0.09, yy - s * 0.4], color=KEY, lw=1)


@fig('B09-08-a')
def _():
    ax = canvas(5.0, 2.2); _lim(ax, -0.3, 6.3, -1.3, 1.3)
    _bilayer(ax, 0, 6, 0, n=24)
    ax.add_patch(_Fb2((2.6, -0.65), 0.8, 1.3, boxstyle='round,pad=0,rounding_size=0.2', fc=PURP, alpha=0.4, ec=PURP))
    ax.text(3.0, 0, 'חלבון', ha='center', va='center', fontsize=8)
    ax.text(5.0, 0.85, 'ראש קוטבי', fontsize=8, color=GIVEN); ax.text(5.0, -0.15, 'זנבות לא קוטביים', fontsize=8, color=KEY)
    ax.text(0.2, 1.05, 'חוץ התא (מים)', fontsize=8); ax.text(0.2, -1.2, 'פנים התא (מים)', fontsize=8)


@fig('B09-08-b')
def _():
    f, axs = plt.subplots(1, 3, figsize=(5.8, 2.0))
    for a, (t, r, arr) in zip(axs, (('היפוטונית', 1.15, 1), ('איזוטונית', 0.9, 0), ('היפרטונית', 0.6, -1))):
        a.set_aspect('equal'); a.axis('off'); a.set_xlim(-1.6, 1.6); a.set_ylim(-1.5, 1.5); a.set_title(t, fontsize=9)
        a.add_patch(_Ci2((0, 0), r, fc=GOAL, alpha=0.3, ec=GOAL))
        for ang in (0, 90, 180, 270):
            ca, sa = math.cos(math.radians(ang)), math.sin(math.radians(ang))
            if arr:
                p0, p1 = (1.45 * ca, 1.45 * sa), ((r + 0.05) * ca, (r + 0.05) * sa)
                if arr < 0:
                    p0, p1 = (r * 0.8 * ca, r * 0.8 * sa), (1.45 * ca, 1.45 * sa)
                a.annotate('', p1, p0, arrowprops=dict(arrowstyle='-|>', color=GIVEN, lw=1.2))
    axs[0].text(0, -1.45, 'מים נכנסים', ha='center', fontsize=8); axs[2].text(0, -1.45, 'מים יוצאים', ha='center', fontsize=8)


@fig('B09-08-e1')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(5.4, 2.2), gridspec_kw={'width_ratios': [1.3, 1]})
    a1.set_aspect('equal'); a1.axis('off'); a1.set_xlim(-0.2, 8.2); a1.set_ylim(-0.8, 4.4)
    x = 0
    for L, c in ((1, GOAL), (2, KEY), (4, GIVEN)):
        a1.add_patch(_Re2((x, 0), L, L, fc=c, alpha=0.25, ec=c)); a1.text(x + L / 2, -0.5, f'{L} µm', ha='center', fontsize=8); x += L + 0.5
    a2.bar([0, 1, 2], [6, 3, 1.5], color=[GOAL, KEY, GIVEN], alpha=0.8); a2.set_xticks([0, 1, 2]); a2.set_xticklabels(['1', '2', '4']); a2.set_title('שטח / נפח', fontsize=9); a2.tick_params(labelsize=8)


@fig('B09-08-e2')
def _():
    f, axs = plt.subplots(1, 3, figsize=(5.8, 1.9))
    for a, (t, sc, extra) in zip(axs, (('0.3% NaCl', 1.25, 'מתנפח ומתפוצץ'), ('0.9% NaCl', 1.0, 'תקין'), ('3% NaCl', 0.7, 'מתכווץ'))):
        a.set_aspect('equal'); a.axis('off'); a.set_xlim(-1.5, 1.5); a.set_ylim(-1.4, 1.3); a.set_title(t, fontsize=9)
        a.add_patch(_El2((0, 0), 2 * sc, 1.2 * sc if sc < 1.2 else 1.9, fc=GOAL, alpha=0.35, ec=GOAL, ls='--' if sc > 1.2 else '-'))
        if sc <= 1.0:
            a.add_patch(_El2((0, 0), 0.9 * sc, 0.45 * sc, fc='white', alpha=0.5, ec='none'))
        a.text(0, -1.3, extra, ha='center', fontsize=8)


@fig('B09-08-y1')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.6))
    c = [0, 0.2, 0.4, 0.6]; d = [12, 5, -2, -8]
    ax.plot(c, d, 'o-', color=GIVEN, lw=2); ax.axhline(0, color=GR, lw=1)
    x0 = 0.2 + 0.2 * 5 / 7; ax.scatter([x0], [0], s=60, color=GOAL, zorder=5); ax.annotate(f'≈ {x0:.2f} M', (x0, 0), xytext=(6, 10), textcoords='offset points', color=GOAL, fontsize=9)
    ax.set_xlabel('ריכוז סוכרוז (M)', fontsize=9); ax.set_ylabel('שינוי במסה (%)', fontsize=9); ax.tick_params(labelsize=8); ax.grid(True, color='#eeeeee')


@fig('B09-08-y2')
def _():
    ax = canvas(5.2, 2.4); _lim(ax, -0.3, 6.3, -1.4, 1.5)
    _bilayer(ax, 0, 6, 0, n=24)
    ax.add_patch(_Fb2((2.7, -0.6), 0.6, 1.2, boxstyle='round,pad=0,rounding_size=0.15', fc=AUX, alpha=0.4, ec=AUX))
    ax.add_patch(_Fb2((4.6, -0.6), 0.7, 1.2, boxstyle='round,pad=0,rounding_size=0.15', fc=GOAL, alpha=0.4, ec=GOAL))
    ax.annotate('', (1.0, -1.1), (1.0, 1.1), arrowprops=dict(arrowstyle='-|>', color=GIVEN, lw=1.5)); ax.text(1.0, 1.25, 'O₂: דיפוזיה', ha='center', fontsize=8, color=GIVEN)
    ax.annotate('', (3.0, -1.1), (3.0, 1.1), arrowprops=dict(arrowstyle='-|>', color=AUX, lw=1.5)); ax.text(3.0, 1.25, 'גלוקוז: דרך נשא', ha='center', fontsize=8, color=AUX)
    ax.annotate('', (4.95, 1.1), (4.95, -1.1), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=1.5)); ax.text(4.95, 1.25, 'Na⁺ החוצה: משאבה + ATP', ha='center', fontsize=8, color=GOAL)


@fig('B09-08-y3')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.4))
    r = np.linspace(1, 100, 300); ax.plot(r, 3 / r, color=GIVEN, lw=2)
    for rr in (10, 100):
        ax.scatter([rr], [3 / rr], color=GOAL, zorder=5); ax.annotate(f'r={rr}: {3 / rr:g}', (rr, 3 / rr), xytext=(4, 8), textcoords='offset points', fontsize=8, color=GOAL)
    ax.set_xlabel('רדיוס (µm)', fontsize=9); ax.set_ylabel('שטח / נפח = 3/r', fontsize=9); ax.set_yscale('log'); ax.tick_params(labelsize=8); ax.grid(True, color='#eeeeee')
