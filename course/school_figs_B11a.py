# Biotechnology grade 11, lessons 1-4. Uses helpers from B09a/B09b/B10a/B10b
from matplotlib.patches import Circle as _C11, Rectangle as _R11, Ellipse as _E11, FancyBboxPatch as _F11

CODE_BASES = "UCAG"
CODE_AA = "FFLLSSSSYY**CC*WLLLLPPPPHHQQRRRRIIIMTTTTNNKKSSRRVVVVAAAADDEEGGGG"
GCODE = {a + b + c: CODE_AA[16 * i + 4 * j + k] for i, a in enumerate(CODE_BASES) for j, b in enumerate(CODE_BASES) for k, c in enumerate(CODE_BASES)}
AA3 = {'M': 'Met', 'A': 'Ala', 'F': 'Phe', 'G': 'Gly', 'E': 'Glu', 'V': 'Val', 'L': 'Leu', '*': 'עצירה', 'K': 'Lys', 'S': 'Ser', 'P': 'Pro', 'R': 'Arg', 'T': 'Thr', 'Y': 'Tyr', 'I': 'Ile', 'H': 'His', 'D': 'Asp', 'C': 'Cys', 'W': 'Trp', 'N': 'Asn', 'Q': 'Gln'}


def _seqrow(ax, seq, x0, y, dx=0.36, cmap=None, size=9, alpha=0.4, h=0.42):
    cmap = cmap or BASEC
    for i, b in enumerate(seq):
        x = x0 + i * dx
        c = cmap.get(b, GR)
        ax.add_patch(_R11((x - dx / 2 + 0.02, y - h / 2), dx - 0.04, h, fc=c, alpha=alpha, ec=c, lw=0.8))
        ax.text(x, y, b, ha='center', va='center', fontsize=size)


def _codons(ax, mrna, x0, y, dx=0.36, show_aa=True, size=9):
    _seqrow(ax, mrna, x0, y, dx=dx, size=size)
    for k in range(len(mrna) // 3):
        xa, xb = x0 + 3 * k * dx - dx / 2, x0 + (3 * k + 2) * dx + dx / 2
        ax.plot([xa + 0.04, xb - 0.04], [y - 0.32, y - 0.32], color=GR, lw=1)
        if show_aa:
            a = GCODE[mrna[3 * k:3 * k + 3]]
            ax.text((xa + xb) / 2, y - 0.6, AA3[a], ha='center', va='center', fontsize=size - 1, color=GOAL if a == '*' else KEY)


# ---------- B11-01 DNA and replication ----------
@fig('B11-01-a')
def _():
    ax = canvas(5.6, 2.6); _lim(ax, -0.4, 8.4, -1.8, 1.8)
    ax.plot([0, 3.2], [0.12, 0.12], color=INK, lw=2.5); ax.plot([0, 3.2], [-0.12, -0.12], color=INK, lw=2.5)
    ax.plot([3.2, 8.0], [0.12, 1.3], color=INK, lw=2.5); ax.plot([3.2, 8.0], [-0.12, -1.3], color=INK, lw=2.5)
    ax.add_patch(_C11((3.4, 0), 0.3, fc=PURP, alpha=0.35, ec=PURP)); ax.text(3.4, -0.6, 'הליקאז', ha='center', fontsize=8, color=PURP)
    ax.annotate('', (4.2, 0.55), (7.6, 1.4), arrowprops=dict(arrowstyle='-|>', color=AUX, lw=2.2)); ax.text(6.2, 1.55, "גדיל מוביל (רציף)", ha='center', fontsize=8, color=AUX)
    for x0 in (4.2, 5.4, 6.6):
        ax.annotate('', (x0 + 1.0, -0.55 - (x0 + 1.0 - 3.2) * 0.25 + 0.15), (x0, -0.55 - (x0 - 3.2) * 0.25 + 0.15), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=2))
    ax.text(6.0, -1.65, "גדיל מפגר: מקטעי אוקזקי", ha='center', fontsize=8, color=GOAL)
    ax.text(1.6, 0.45, 'DNA הורי', ha='center', fontsize=8)


@fig('B11-01-b')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.4))
    ax.axis('off'); ax.set_xlim(-0.5, 3.6); ax.set_ylim(-0.6, 3.2)
    for i, (t, bands) in enumerate((('דור 0\n(¹⁵N)', [(2.4, 1.0)]), ('דור 1', [(1.6, 1.0)]), ('דור 2', [(1.6, 0.5), (0.8, 0.5)]))):
        x = i * 1.2
        ax.add_patch(_R11((x, 0.3), 0.8, 2.7, fc='#f6f8fa', ec=GR))
        for y, frac in bands:
            ax.add_patch(_R11((x + 0.05, y), 0.7, 0.12 * (0.5 + frac), fc=GIVEN, alpha=0.4 + 0.5 * frac))
        ax.text(x + 0.4, -0.1, t, ha='center', va='top', fontsize=8)
    for y, s in ((2.45, 'כבד'), (1.65, 'היברידי'), (0.85, 'קל')):
        ax.text(3.55, y, s, ha='right', fontsize=8, color=GR)


@fig('B11-01-e1')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.2))
    gens = [1, 2, 3]; hyb = [1, 0.5, 0.25]; light = [0, 0.5, 0.75]
    ax.bar(gens, hyb, color=GIVEN, alpha=0.6, label='היברידי'); ax.bar(gens, light, bottom=hyb, color=GR, alpha=0.4, label='קל')
    for g, h in zip(gens, hyb):
        ax.text(g, h / 2, f'{h:g}', ha='center', va='center', fontsize=9)
    ax.set_xticks(gens); ax.set_xticklabels(['דור 1', 'דור 2', 'דור 3']); ax.set_ylabel('חלק מה-DNA', fontsize=9); ax.legend(fontsize=8, frameon=False, loc='upper right'); ax.tick_params(labelsize=8)


@fig('B11-01-e2')
def _():
    ax = canvas(3.6, 2.6); _lim(ax, -1.8, 1.8, -1.5, 1.5)
    ax.add_patch(_C11((0, 0), 1.2, fill=False, ec=INK, lw=2))
    ax.scatter([0], [1.2], s=50, color=AUX, zorder=5); ax.text(0, 1.38, 'ori', ha='center', fontsize=9, color=AUX)
    for s in (1, -1):
        t = np.linspace(math.pi / 2, math.pi / 2 - s * 0.9 * math.pi, 50)
        ax.plot(1.32 * np.cos(t), 1.32 * np.sin(t), color=GOAL, lw=2)
        ax.annotate('', (1.32 * math.cos(t[-1]), 1.32 * math.sin(t[-1])), (1.32 * math.cos(t[-3]), 1.32 * math.sin(t[-3])), arrowprops=dict(arrowstyle='-|>', color=GOAL))
    ax.text(0, 0.1, '4.6 Mbp', ha='center', fontsize=9); ax.text(0, -0.35, '2 מזלגות × 1000 nt/s', ha='center', fontsize=8, color=GOAL)


@fig('B11-01-y1')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.2))
    ax.axis('off'); ax.set_xlim(-0.3, 4.0); ax.set_ylim(-0.7, 3.2)
    for i, (t, bands) in enumerate((('חצי-שמרני', [(1.6, 1.0)]), ('שמרני', [(2.4, 0.5), (0.8, 0.5)]), ('מפוזר', [(1.6, 1.0)]))):
        x = i * 1.3
        ax.add_patch(_R11((x, 0.3), 0.8, 2.7, fc='#f6f8fa', ec=GR))
        for y, frac in bands:
            ax.add_patch(_R11((x + 0.05, y), 0.7, 0.14, fc=GIVEN if t != 'שמרני' else GOAL, alpha=0.4 + 0.5 * frac))
        ax.text(x + 0.4, 0.1, t, ha='center', va='top', fontsize=8)
    ax.text(1.95, -0.55, 'החיזוי לדור 1; בניסוי: פס היברידי יחיד', ha='center', fontsize=8, color=GOAL)


@fig('B11-01-y2')
def _():
    ax = canvas(5.0, 1.6); _lim(ax, -0.8, 3.0, -1.0, 0.8)
    _seqrow(ax, 'TACG', 0, 0.35); ax.text(-0.55, 0.35, "3'", fontsize=9); ax.text(1.4, 0.35, "5'", fontsize=9)
    _seqrow(ax, 'ATGC', 0, -0.35); ax.text(-0.55, -0.35, "5'", fontsize=9, color=GOAL); ax.text(1.4, -0.35, "3'", fontsize=9, color=GOAL)
    ax.annotate('', (1.9, -0.35), (1.55, -0.35), arrowprops=dict(arrowstyle='-|>', color=GOAL)); ax.text(2.0, -0.35, 'הכיוון שבו\nהגדיל גדל', fontsize=8, color=GOAL, va='center')


@fig('B11-01-y3')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.0))
    _hbars(ax, ['מוצא אחד', 'אלפי מוצאים'], [58, 0.04], [GOAL, AUX], unit=' ימים', fmt='{:g}')
    ax.set_xlim(0, 75); ax.set_title('כרומוזום של 250 Mbp, ב-50 נוקלאוטידים לשנייה', fontsize=9)


# ---------- B11-02 transcription and translation ----------
@fig('B11-02-a')
def _():
    ax = canvas(5.6, 1.6); _lim(ax, -0.2, 9.4, -0.7, 1.0)
    _bx(ax, 0, 0, 1.8, 0.8, GIVEN, 'DNA', size=11); _bx(ax, 3.6, 0, 1.8, 0.8, PURP, 'mRNA', size=11); _bx(ax, 7.2, 0, 2.0, 0.8, KEY, 'חלבון', size=11)
    ax.annotate('', (3.55, 0.4), (1.85, 0.4), arrowprops=dict(arrowstyle='-|>', color=GR, lw=1.6)); ax.text(2.7, 0.6, 'שעתוק', ha='center', fontsize=8)
    ax.annotate('', (7.15, 0.4), (5.45, 0.4), arrowprops=dict(arrowstyle='-|>', color=GR, lw=1.6)); ax.text(6.3, 0.6, 'תרגום', ha='center', fontsize=8)
    ax.text(2.7, -0.45, 'RNA פולימראז, בגרעין', ha='center', fontsize=7, color=GR); ax.text(6.3, -0.45, 'ריבוזום', ha='center', fontsize=7, color=GR)


@fig('B11-02-b')
def _():
    ax = canvas(5.6, 2.2); _lim(ax, -0.6, 6.4, -1.4, 1.4)
    ax.add_patch(_E11((2.1, 0.55), 2.4, 1.3, fc=GR, alpha=0.15, ec=GR)); ax.text(0.8, 1.05, 'ריבוזום', fontsize=8, color=GR)
    _codons(ax, 'AUGUUUGGCAAA', 0, 0, dx=0.42)
    for k, (anti, x) in enumerate((('UAC', 0.42), ('AAA', 1.68))):
        ax.add_patch(_F11((x - 0.55, 0.38), 1.1, 0.5, boxstyle='round,pad=0,rounding_size=0.1', fc=AUX, alpha=0.25, ec=AUX))
        ax.text(x, 0.63, anti, ha='center', va='center', fontsize=8)
        ax.text(x, 1.02, 'Met' if k == 0 else 'Phe', ha='center', fontsize=8, color=KEY)
    ax.text(5.5, 0.6, 'tRNA עם\nאנטיקודון', fontsize=8, color=AUX)


@fig('B11-02-e1')
def _():
    ax = canvas(5.4, 2.0); _lim(ax, -1.2, 4.8, -1.4, 1.2)
    _seqrow(ax, 'ATGGCATTTTAA', 0, 0.7, dx=0.36); ax.text(-1.1, 0.7, 'DNA (מקודד)', fontsize=7)
    _codons(ax, 'AUGGCAUUUUAA', 0, -0.1, dx=0.36); ax.text(-1.1, -0.1, 'mRNA', fontsize=7, color=PURP)


@fig('B11-02-e2')
def _():
    f, ax = plt.subplots(figsize=(4.0, 2.2))
    ax.bar([0, 1, 2], [4, 16, 64], color=[GR, GOAL, AUX], alpha=0.8); ax.axhline(20, color=KEY, ls='--', lw=1.2); ax.text(2.4, 21, '20 חומצות אמינו', fontsize=8, color=KEY, ha='right')
    ax.set_xticks([0, 1, 2]); ax.set_xticklabels(['אות אחת\n4¹', 'זוג\n4²', 'שלישייה\n4³']); ax.tick_params(labelsize=8); ax.set_ylabel('מספר "מילים"', fontsize=9)


@fig('B11-02-y1')
def _():
    ax = canvas(5.4, 2.0); _lim(ax, -1.2, 4.8, -1.4, 1.2)
    _seqrow(ax, 'TACAAACCGATT', 0, 0.7, dx=0.36); ax.text(-1.15, 0.7, "תבנית 3'→5'", fontsize=7)
    _codons(ax, 'AUGUUUGGCUAA', 0, -0.1, dx=0.36); ax.text(-1.15, -0.1, "mRNA 5'→3'", fontsize=7, color=PURP)


@fig('B11-02-y2')
def _():
    ax = canvas(5.2, 1.4); _lim(ax, -0.2, 9.2, -0.7, 0.9)
    ax.add_patch(_R11((0, 0), 7.2, 0.4, fc=PURP, alpha=0.2, ec=PURP))
    for k in range(0, 24):
        ax.plot([k * 0.3, k * 0.3], [0, 0.4], color='white', lw=1)
    ax.add_patch(_R11((6.9, 0), 0.3, 0.4, fc=GOAL, alpha=0.5)); ax.text(7.05, 0.65, 'עצירה', ha='center', fontsize=7, color=GOAL)
    ax.text(3.6, -0.35, '300 קודונים לחומצות אמינו + קודון עצירה = 301 · 3 = 903 נוקלאוטידים', ha='center', fontsize=8)


@fig('B11-02-y3')
def _():
    ax = canvas(3.8, 1.8); _lim(ax, -0.8, 2.6, -1.0, 1.0)
    _seqrow(ax, 'GCA', 0.4, -0.35, dx=0.42); ax.text(-0.6, -0.35, "mRNA 5'", fontsize=8, color=PURP); ax.text(1.55, -0.35, "3'", fontsize=8, color=PURP)
    _seqrow(ax, 'CGU', 0.4, 0.35, dx=0.42); ax.text(-0.6, 0.35, "tRNA 3'", fontsize=8, color=AUX); ax.text(1.55, 0.35, "5'", fontsize=8, color=AUX)
    ax.text(2.0, 0.0, 'Ala', fontsize=10, color=KEY, va='center')


# ---------- B11-03 gene regulation ----------
def _operon(ax, y, on, ind=False):
    _bx(ax, 0, y, 1.0, 0.5, GR, 'מקדם', size=8); _bx(ax, 1.0, y, 0.9, 0.5, KEY, 'אופרטור', size=8)
    for i, g in enumerate(('lacZ', 'lacY', 'lacA')):
        _bx(ax, 2.0 + i * 1.2, y, 1.1, 0.5, GIVEN, g, size=8)
    if not on:
        ax.add_patch(_E11((1.45, y + 0.6), 1.0, 0.55, fc=GOAL, alpha=0.5, ec=GOAL)); ax.text(1.45, y + 0.6, 'מדכא', ha='center', va='center', fontsize=8)
    else:
        ax.add_patch(_E11((1.2, y + 0.95), 1.0, 0.55, fc=GOAL, alpha=0.25, ec=GOAL)); ax.text(1.2, y + 0.95, 'מדכא', ha='center', va='center', fontsize=8)
        ax.add_patch(_C11((1.62, y + 0.85), 0.12, fc=PURP)); ax.text(1.85, y + 0.85, 'אלולקטוז' if not ind else 'IPTG', fontsize=7, color=PURP, va='center')
        ax.add_patch(_E11((0.5, y + 0.25), 0.9, 0.7, fc=AUX, alpha=0.3, ec=AUX))
        ax.annotate('', (5.6, y + 0.68), (0.9, y + 0.68), arrowprops=dict(arrowstyle='-|>', color=AUX, lw=1.5)); ax.text(4.0, y + 0.85, 'שעתוק', fontsize=8, color=AUX)


@fig('B11-03-a')
def _():
    ax = canvas(5.4, 3.0); _lim(ax, -0.3, 6.0, -1.3, 2.9)
    _operon(ax, 1.4, on=False); ax.text(5.9, 2.2, 'אין לקטוז: כבוי', ha='right', fontsize=8, color=GOAL)
    _operon(ax, -0.6, on=True); ax.text(5.9, -1.15, 'יש לקטוז: פועל', ha='right', fontsize=8, color=AUX)


@fig('B11-03-b')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.4))
    t = np.linspace(0, 6, 300)
    ax.plot(t, np.where(t < 2, 0.03, 0.03 + 0.97 * (1 - np.exp(-(t - 2) / 1.2))), color=AUX, lw=2, label='עם IPTG (נוסף בזמן 2)')
    ax.plot(t, 0.03 + 0 * t, color=GR, lw=2, label='בלי IPTG')
    ax.axvline(2, color=PURP, ls=':', lw=1); _axstyle(ax, 'שעות', 'כמות החלבון הרצוי'); ax.legend(fontsize=8, frameon=False, loc='center right')


@fig('B11-03-e1')
def _():
    f, ax = plt.subplots(figsize=(3.6, 2.6))
    vals = [[0.0, 0.0], [0.05, 1.0]]
    for i in range(2):
        for j in range(2):
            v = vals[i][j]; ax.add_patch(_R11((j, 1 - i), 1, 1, fc=AUX, alpha=0.1 + 0.6 * v, ec='white', lw=2))
            ax.text(j + 0.5, 1.5 - i, ['כבוי', 'כמעט כבוי', 'גבוה'][0 if v == 0 else (1 if v < 0.5 else 2)], ha='center', va='center', fontsize=9)
    ax.set_xlim(0, 2); ax.set_ylim(0, 2); ax.set_xticks([0.5, 1.5]); ax.set_xticklabels(['יש גלוקוז', 'אין גלוקוז']); ax.set_yticks([0.5, 1.5]); ax.set_yticklabels(['יש לקטוז', 'אין לקטוז'])
    ax.tick_params(labelsize=8, length=0)
    for s in ax.spines.values():
        s.set_visible(False)


@fig('B11-03-e2')
def _():
    ax = canvas(5.4, 1.9); _lim(ax, -0.3, 6.0, -0.4, 1.9)
    _operon(ax, 0, on=True, ind=True)
    _bx(ax, 2.0, 1.25, 3.4, 0.5, GIVEN, 'הגן הרצוי במקום lacZ', size=8, a=0.15)


@fig('B11-03-y1')
def _():
    ax = canvas(5.4, 1.6); _lim(ax, -0.3, 6.0, -0.4, 1.4)
    _bx(ax, 0, 0, 1.0, 0.5, GR, 'מקדם', size=8); _bx(ax, 1.0, 0, 0.9, 0.5, GOAL, 'אופרטור ✗', size=8)
    for i, g in enumerate(('lacZ', 'lacY', 'lacA')):
        _bx(ax, 2.0 + i * 1.2, 0, 1.1, 0.5, GIVEN, g, size=8)
    ax.add_patch(_E11((1.45, 1.05), 1.0, 0.5, fc=GOAL, alpha=0.3, ec=GOAL)); ax.text(1.45, 1.05, 'מדכא', ha='center', va='center', fontsize=8)
    ax.annotate('', (1.45, 0.55), (1.45, 0.78), arrowprops=dict(arrowstyle='-[', color=GOAL)); ax.annotate('', (5.6, 0.7), (2.0, 0.7), arrowprops=dict(arrowstyle='-|>', color=AUX))
    ax.text(3.8, 0.85, 'שעתוק תמיד', fontsize=8, color=AUX)


@fig('B11-03-y2')
def _():
    ax = canvas(5.4, 1.8); _lim(ax, -0.3, 6.0, -0.4, 1.6)
    _operon(ax, 0, on=False)
    ax.add_patch(_C11((2.4, 1.0), 0.12, fc=PURP)); ax.text(2.6, 1.0, 'אלולקטוז לא נקשר', fontsize=8, color=PURP, va='center')


@fig('B11-03-y3')
def _():
    ax = canvas(5.0, 2.2); _lim(ax, -0.3, 7.3, -0.6, 2.2)
    for x0, t, on in ((0, 'תא כבד', {2, 4}), (3.8, 'תא עין', {0, 3})):
        ax.add_patch(_E11((x0 + 1.6, 0.9), 3.2, 2.0, fc='#ddf4ff', ec=GIVEN)); ax.text(x0 + 1.6, 2.0, t, ha='center', fontsize=9)
        for k in range(5):
            c = AUX if k in on else '#d0d7de'; ax.add_patch(_R11((x0 + 0.45 + k * 0.48, 0.7), 0.4, 0.35, fc=c, alpha=0.7))
        ax.text(x0 + 1.6, 0.25, 'אותו DNA, גנים פעילים שונים', ha='center', fontsize=7)


# ---------- B11-04 mutations ----------
@fig('B11-04-a')
def _():
    ax = canvas(5.6, 3.2); _lim(ax, -2.0, 5.0, -3.6, 0.9)
    rows = (('מקור', 'AUGGAGCUUUAA'), ('שקטה', 'AUGGAACUUUAA'), ('שגויה', 'AUGGUGCUUUAA'), ('נונסנס', 'AUGUAGCUUUAA'))
    for i, (t, m) in enumerate(rows):
        y = 0.5 - i * 1.15
        ax.text(-1.9, y, t, fontsize=8, va='center')
        _codons(ax, m, 0, y, dx=0.36, size=8)
    ax.text(4.6, -0.65, '← Glu', fontsize=7, color=AUX); ax.text(4.6, -1.8, '← Val', fontsize=7, color=GOAL); ax.text(4.6, -2.95, '← נעצר', fontsize=7, color=GOAL)


@fig('B11-04-b')
def _():
    ax = canvas(5.6, 2.2); _lim(ax, -2.0, 5.0, -1.9, 0.9)
    ax.text(-1.9, 0.4, 'מקור', fontsize=8, va='center'); _codons(ax, 'AUGGCAUUUGGC', 0, 0.4, dx=0.36, size=8)
    ax.text(-1.9, -1.0, 'הכנסת U', fontsize=8, va='center', color=GOAL); _codons(ax, 'AUGUGCAUUUGG', 0, -1.0, dx=0.36, size=8)
    ax.add_patch(_R11((3 * 0.36 - 0.18, -1.21), 0.36, 0.42, fill=False, ec=GOAL, lw=2))


@fig('B11-04-e1')
def _():
    ax = canvas(5.0, 2.2); _lim(ax, -2.0, 3.6, -1.9, 0.9)
    ax.text(-1.95, 0.4, 'תקין', fontsize=8, va='center'); _codons(ax, 'CCUGAGGAG', 0, 0.4, dx=0.36, size=8)
    ax.text(-1.95, -1.0, 'חרמשית', fontsize=8, va='center', color=GOAL); _codons(ax, 'CCUGUGGAG', 0, -1.0, dx=0.36, size=8)
    ax.add_patch(_R11((4 * 0.36 - 0.18, -1.21), 0.36, 0.42, fill=False, ec=GOAL, lw=2))
    ax.text(3.3, 0.4, 'קודונים 5–7', fontsize=8, color=GR, va='center')


@fig('B11-04-e2')
def _():
    ax = canvas(5.6, 2.2); _lim(ax, -2.0, 5.0, -1.9, 0.9)
    ax.text(-1.9, 0.4, 'מקור', fontsize=8, va='center'); _codons(ax, 'AUGGCAUUUGGCUAA', -0.3, 0.4, dx=0.33, size=8)
    ax.text(-1.9, -1.0, 'חסר C', fontsize=8, va='center', color=GOAL); _codons(ax, 'AUGGAUUUGGCUAA', -0.3, -1.0, dx=0.33, size=8)


@fig('B11-04-y1')
def _():
    ax = canvas(5.6, 2.6); _lim(ax, -2.0, 5.0, -2.6, 0.9)
    rows = (('מקור', 'AUGUUUAAAUGG'), ('א', 'AUGUUCAAAUGG'), ('ב', 'AUGUUUUAAUGG'), ('ג', 'AUGUUUAAAUGU'))
    for i, (t, m) in enumerate(rows):
        y = 0.5 - i * 0.95
        ax.text(-1.9, y, t, fontsize=8, va='center'); _codons(ax, m, 0, y, dx=0.36, size=7)


@fig('B11-04-y2')
def _():
    ax = canvas(5.6, 2.0); _lim(ax, -2.0, 5.0, -1.9, 0.9)
    ax.text(-1.9, 0.4, 'מקור', fontsize=8, va='center'); _codons(ax, 'AUGGCAUUUGGC', 0, 0.4, dx=0.36, size=8)
    ax.text(-1.9, -1.0, 'חסרים 3', fontsize=8, va='center', color=GOAL); _codons(ax, 'AUGUUUGGC', 0, -1.0, dx=0.36, size=8)


@fig('B11-04-y3')
def _():
    ax = canvas(5.0, 1.4); _lim(ax, -0.2, 9.0, -0.6, 1.0)
    for i, (s, c, w) in enumerate((('3·10⁹ bp', GIVEN, 1.6), ('× 10⁻⁹ לכל bp', KEY, 1.9), ('≈ 3 שינויים חדשים\nבכל חלוקה', GOAL, 2.6))):
        x = [0, 2.2, 4.7][i]; _bx(ax, x, 0, w, 0.8, c, s, size=8)
