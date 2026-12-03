# Bioinformatics degree, unit 14: motifs and binding sites
from matplotlib.patches import FancyBboxPatch as _Bx_iE, FancyArrowPatch as _Ar_iE, Rectangle as _R_iE


def _bx_iE(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_iE((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


def _ar_iE(ax, p, q, c=GR, lw=1.3, ls='-', rad=0.0):
    ax.add_patch(_Ar_iE(p, q, arrowstyle='-|>', mutation_scale=9, color=c, lw=lw,
                        linestyle=ls, shrinkA=3, shrinkB=3,
                        connectionstyle=f'arc3,rad={rad}'))


_SITES = ['TATAAT', 'TATAAT', 'TACAAT', 'TATTAT', 'TATAAG', 'GATAAT']
_COL = {'A': GIVEN, 'C': GOAL, 'G': KEY, 'T': AUX}


@fig('I14-a')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    ax.text(2.8, 3.3, 'אזור שמור', ha='center', fontsize=9, color=AUX)
    ax.add_patch(_R_iE((0.8, 2.5), 4.0, 0.4, fc=GR, alpha=0.18, ec=GR, lw=1.0))
    ax.add_patch(_R_iE((1.8, 2.5), 2.0, 0.4, fc=AUX, alpha=0.45, ec=AUX, lw=1.1))
    ax.text(2.8, 2.0, 'קטע ארוך ששמור בין מינים', ha='center', fontsize=8, color=INK)
    ax.text(8.2, 3.3, 'מוטיב', ha='center', fontsize=9, color=GOAL)
    ax.add_patch(_R_iE((6.2, 2.5), 4.0, 0.4, fc=GR, alpha=0.18, ec=GR, lw=1.0))
    for x in (6.6, 7.9, 9.4):
        ax.add_patch(_R_iE((x, 2.5), 0.45, 0.4, fc=GOAL, alpha=0.55, ec=GOAL, lw=1.1))
    ax.text(8.2, 2.0, 'תבנית קצרה שחוזרת פעמים רבות', ha='center', fontsize=8, color=INK)
    ax.text(5.5, 1.15, 'שימור מעיד על תפקוד; מוטיב מעיד על אתר קישור', ha='center',
            fontsize=8.5, color=INK)
    ax.text(5.5, 0.6, 'המוטיב קצר ומעורפל, ולכן אי אפשר לחפשו בהתאמה מדויקת',
            ha='center', fontsize=8.5, color=GOAL)


@fig('I14-b')
def _():
    f, ax = plt.subplots(figsize=(5.8, 3.0))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.1, 1)
    for r, s in enumerate(_SITES):
        for c, ch in enumerate(s):
            ax.text(0.14 + c * 0.055, 0.88 - r * 0.075, ch, fontsize=10,
                    family='monospace', color=_COL[ch], ha='center')
    ax.text(0.06, 0.6, 'אתרים\nידועים', fontsize=8, color=GR, ha='center')
    counts = {b: [sum(1 for s in _SITES if s[c] == b) for c in range(6)] for b in 'ACGT'}
    for i, b in enumerate('ACGT'):
        ax.text(0.47, 0.37 - i * 0.075, b, fontsize=9, family='monospace', color=_COL[b])
        for c in range(6):
            ax.text(0.55 + c * 0.055, 0.37 - i * 0.075, str(counts[b][c]), fontsize=9,
                    ha='center', color=INK)
    ax.text(0.68, 0.48, 'מטריצת ספירות', fontsize=8.5, color=INK, ha='center')
    ax.text(0.5, -0.05, 'ספירה → שכיחות (עם פסאודו-מניות) → לוג יחס מול הרקע',
            ha='center', fontsize=8.5, color=GOAL)


@fig('I14-c')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.8))
    import math as _m
    n = len(_SITES)
    for c in range(6):
        freq = {b: sum(1 for s in _SITES if s[c] == b) / n for b in 'ACGT'}
        H = -sum(p * _m.log2(p) for p in freq.values() if p > 0)
        R = 2 - H
        y = 0.0
        for b, p in sorted(freq.items(), key=lambda kv: kv[1]):
            if p == 0:
                continue
            h = p * R
            ax.text(c, y + h / 2, b, ha='center', va='center',
                    fontsize=6 + 26 * h / 2.0, color=_COL[b], family='monospace')
            y += h
    ax.set_xlim(-0.6, 5.6); ax.set_ylim(0, 2.1)
    ax.set_xticks(range(6)); ax.set_xticklabels([str(i + 1) for i in range(6)], fontsize=8.5)
    ax.set_ylabel('ביטים', fontsize=9); ax.tick_params(labelsize=8)
    ax.set_title('לוגו רצף: גובה האות = שכיחות × תוכן אינפורמציה', fontsize=9)


@fig('I14-e1')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.08, 1)
    cand = 'TATAAT'
    scores = [1.6, 1.4, 0.9, 1.4, 1.6, 0.9]
    ax.text(0.5, 0.93, 'ניקוד רצף מועמד', ha='center', fontsize=9.5, color=INK)
    for c, ch in enumerate(cand):
        ax.text(0.2 + c * 0.1, 0.68, ch, fontsize=13, family='monospace',
                color=_COL[ch], ha='center')
        ax.text(0.2 + c * 0.1, 0.46, f'{scores[c]:+.1f}', fontsize=9, color=INK, ha='center')
    ax.text(0.09, 0.46, 'ציון', fontsize=8.5, color=GR, ha='center')
    ax.text(0.5, 0.22, 'סכום = ' + f'{sum(scores):+.1f}' + '  ביטים',
            ha='center', fontsize=10, color=GOAL)
    ax.text(0.5, 0.04, 'מותר לחבר רק תחת הנחת אי-תלות בין העמודות',
            ha='center', fontsize=8, color=INK)


@fig('I14-e2')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    x = np.linspace(-4, 14, 400)
    bg = np.exp(-(x - 2) ** 2 / 4) / np.sqrt(4 * np.pi)
    ax.plot(x, bg, color=GR, lw=2, label='רצפי רקע')
    sig = np.exp(-(x - 9) ** 2 / 2.5) / np.sqrt(2.5 * np.pi) * 0.35
    ax.plot(x, sig, color=GOAL, lw=2, label='אתרים אמיתיים')
    ax.axvline(6.5, color=KEY, ls='--', lw=1.4)
    ax.text(6.7, 0.22, 'סף', fontsize=8.5, color=KEY)
    ax.set_xlabel('ציון המוטיב', fontsize=9); ax.set_ylabel('שכיחות', fontsize=9)
    ax.legend(fontsize=8); ax.grid(alpha=0.25); ax.tick_params(labelsize=8); ax.set_yticks([])


@fig('I14-y1')
def _():
    ax = canvas(6.2, 2.8)
    ax.set_xlim(0, 10); ax.set_ylim(0, 3.8); ax.set_aspect('auto')
    _bx_iE(ax, 2.2, 3.0, 3.2, 0.7, 'מקומות נוכחיים', GIVEN, 8.5)
    _bx_iE(ax, 7.4, 3.0, 3.2, 0.7, 'בונים PWM בלי רצף אחד', KEY, 8)
    _bx_iE(ax, 7.4, 1.6, 3.2, 0.7, 'דוגמים מקום חדש בו', AUX, 8)
    _ar_iE(ax, (3.9, 3.0), (5.7, 3.0), GR, 1.4)
    _ar_iE(ax, (7.4, 2.6), (7.4, 2.0), GR, 1.4)
    _ar_iE(ax, (5.7, 1.6), (2.2, 2.6), GR, 1.4, rad=0.25)
    ax.text(5.0, 0.8, 'דוגמים בהסתברות, ולא בוחרים את הטוב ביותר', ha='center',
            fontsize=8.5, color=GOAL)
    ax.text(5.0, 0.3, 'וזה מה שמאפשר לצאת ממקסימום מקומי', ha='center', fontsize=8, color=INK)


@fig('I14-y2')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    bits = np.arange(6, 20)
    exp_hits = 3e9 / 2.0 ** bits
    ax.semilogy(bits, exp_hits, 'o-', color=GOAL, lw=2, label='אתרים צפויים בגנום האדם')
    ax.axhline(2e4, color=GR, ls='--', lw=1.2)
    ax.text(6.3, 3e4, 'אתרי קישור אמיתיים (סדר גודל)', fontsize=8, color=GR)
    ax.set_xlabel('תוכן אינפורמציה של המוטיב (ביטים)', fontsize=9)
    ax.set_ylabel('מספר אתרים', fontsize=9)
    ax.grid(alpha=0.25, which='both'); ax.legend(fontsize=8); ax.tick_params(labelsize=8)


@fig('I14-y3')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    ax.plot([0.6, 10.4], [1.0, 1.0], color=GR, lw=1.1)
    rng = np.random.default_rng(3)
    for x0, h in ((2.0, 1.6), (4.6, 2.1), (7.9, 1.3)):
        xs = np.linspace(x0 - 0.5, x0 + 0.5, 40)
        ys = 1.0 + h * np.exp(-((xs - x0) / 0.22) ** 2)
        ax.fill_between(xs, 1.0, ys, color=GIVEN, alpha=0.5)
        ax.add_patch(_R_iE((x0 - 0.12, 0.72), 0.24, 0.22, fc=GOAL, alpha=0.7, ec=GOAL, lw=1.0))
    ax.text(5.5, 3.3, 'פסגות ChIP-seq והמוטיב שבתוכן', ha='center', fontsize=9, color=INK)
    ax.text(5.5, 0.35, 'המוטיב מסביר היכן הגורם נקשר — אך נגישות הכרומטין קובעת לא פחות',
            ha='center', fontsize=8.5, color=GOAL)
