# Bioinformatics degree, unit 5: probability and statistics
from matplotlib.patches import Rectangle as _R_i5


@fig('I05-a')
def _():
    import math as _m
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.2, 2.5))
    k = np.arange(0, 13)
    n, p = 20, 0.15
    bino = np.array([_m.comb(n, int(i)) * p ** int(i) * (1 - p) ** (n - int(i)) for i in k])
    a1.bar(k, bino, color=GIVEN, alpha=0.8)
    a1.set_title('בינומית: n=20, p=0.15', fontsize=9)
    lam = 3.0
    pois = np.array([lam ** int(i) * np.exp(-lam) / _m.factorial(int(i)) for i in k])
    a2.bar(k, pois, color=AUX, alpha=0.8)
    a2.set_title('פואסון: λ=3', fontsize=9)
    for a in (a1, a2):
        a.set_xlabel('מספר אירועים', fontsize=8.5); a.tick_params(labelsize=8)
        a.grid(alpha=0.2, axis='y')
    a1.set_ylabel('הסתברות', fontsize=8.5)


@fig('I05-b')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    x = np.linspace(-4, 7, 400)
    y = np.exp(-x ** 2 / 2) / np.sqrt(2 * np.pi)
    ax.plot(x, y, color=GIVEN, lw=2)
    obs = 2.6
    ax.fill_between(x[x >= obs], y[x >= obs], color=GOAL, alpha=0.5)
    ax.axvline(obs, color=GOAL, lw=1.8)
    ax.text(obs + 0.15, 0.22, 'הערך שנצפה', color=GOAL, fontsize=8.5)
    ax.annotate('ערך p = השטח הזה', xy=(3.2, 0.012), xytext=(4.0, 0.12),
                arrowprops=dict(arrowstyle='->', color=GOAL, lw=1.2), fontsize=8.5, color=GOAL)
    ax.text(-3.6, 0.33, 'התפלגות תחת השערת האפס', fontsize=8.5, color=GIVEN)
    ax.set_yticks([]); ax.set_xlabel('ערך הסטטיסטי', fontsize=9); ax.tick_params(labelsize=8)


@fig('I05-c')
def _():
    f, ax = plt.subplots(figsize=(5.2, 2.6))
    ax.axis('off')
    ax.set_xlim(0, 1); ax.set_ylim(0, 1)
    ax.add_patch(_R_i5((0.28, 0.18), 0.32, 0.3, fc=GOAL, alpha=0.22, ec=GOAL, lw=1.2))
    ax.add_patch(_R_i5((0.60, 0.48), 0.32, 0.3, fc=KEY, alpha=0.22, ec=KEY, lw=1.2))
    ax.add_patch(_R_i5((0.28, 0.48), 0.32, 0.3, fc=AUX, alpha=0.15, ec=AUX, lw=1.0))
    ax.add_patch(_R_i5((0.60, 0.18), 0.32, 0.3, fc=AUX, alpha=0.15, ec=AUX, lw=1.0))
    ax.text(0.44, 0.33, 'שגיאה\nמסוג I', ha='center', va='center', fontsize=8.5, color=GOAL)
    ax.text(0.76, 0.63, 'שגיאה\nמסוג II', ha='center', va='center', fontsize=8.5, color=KEY)
    ax.text(0.44, 0.63, 'נכון', ha='center', va='center', fontsize=8.5, color=AUX)
    ax.text(0.76, 0.33, 'נכון (עוצמה)', ha='center', va='center', fontsize=8.5, color=AUX)
    ax.text(0.44, 0.84, 'האפס נכון', ha='center', fontsize=8.5, color=INK)
    ax.text(0.76, 0.84, 'האפס שגוי', ha='center', fontsize=8.5, color=INK)
    ax.text(0.24, 0.63, 'לא נדחה', ha='right', va='center', fontsize=8.5, color=INK)
    ax.text(0.24, 0.33, 'נדחה', ha='right', va='center', fontsize=8.5, color=INK)
    ax.text(0.6, 0.05, 'הסף α שולט בשגיאה מסוג I; גודל המדגם בשגיאה מסוג II',
            ha='center', fontsize=8, color=INK)


@fig('I05-e1')
def _():
    import math as _m
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    k = np.arange(0, 20)
    for lam, c, lab in ((5, GOAL, 'כיסוי ממוצע 5'), (10, KEY, 'כיסוי ממוצע 10'), (30, GIVEN, 'כיסוי ממוצע 30')):
        kk = np.arange(0, 60)
        p = np.array([lam ** int(i) * np.exp(-lam) / _m.factorial(int(i)) for i in kk])
        ax.plot(kk, p, 'o-', ms=3, color=c, lw=1.6, label=lab)
    ax.axvline(0, color=GR, lw=1)
    ax.set_xlim(-1, 50)
    ax.set_xlabel('מספר קריאות באתר', fontsize=9); ax.set_ylabel('הסתברות', fontsize=9)
    ax.legend(fontsize=8); ax.grid(alpha=0.25); ax.tick_params(labelsize=8)


@fig('I05-e2')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    m = np.array([1, 10, 100, 1000, 20000])
    fw = 1 - 0.95 ** m
    ax.semilogx(m, fw, 'o-', color=GOAL, lw=2)
    ax.axhline(0.05, color=GIVEN, ls='--', lw=1.3)
    ax.text(1.2, 0.09, 'מה שהתכוונו אליו: 5%', fontsize=8, color=GIVEN)
    ax.set_xlabel('מספר הבדיקות', fontsize=9)
    ax.set_ylabel('הסתברות לטעות אחת לפחות', fontsize=9)
    ax.set_ylim(0, 1.05); ax.grid(alpha=0.25, which='both'); ax.tick_params(labelsize=8)


@fig('I05-y1')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    rng = np.random.default_rng(7)
    m = 60
    p = np.sort(np.concatenate([rng.uniform(0, 1, m - 8), rng.uniform(0, 0.004, 8)]))
    k = np.arange(1, m + 1)
    ax.plot(k, p, 'o', ms=4, color=GIVEN, label='ערכי p ממוינים')
    ax.plot(k, k / m * 0.05, '-', color=GOAL, lw=1.8, label='הקו של בנימיני-הוכברג')
    ax.axhline(0.05 / m, color=GR, ls='--', lw=1.3, label='סף בונפרוני')
    ax.set_xlim(0, 25); ax.set_ylim(0, 0.06)
    ax.set_xlabel('דירוג', fontsize=9); ax.set_ylabel('ערך p', fontsize=9)
    ax.legend(fontsize=7.5); ax.grid(alpha=0.25); ax.tick_params(labelsize=8)


@fig('I05-y2')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    n = np.arange(3, 61)
    for d, c, lab in ((0.5, GOAL, 'אפקט קטן'), (1.0, KEY, 'אפקט בינוני'), (2.0, GIVEN, 'אפקט גדול')):
        pw = 1 - np.exp(-0.5 * d ** 2 * n / 4)
        ax.plot(n, pw, color=c, lw=2, label=lab)
    ax.axhline(0.8, color=GR, ls='--', lw=1.2)
    ax.text(50, 0.83, 'עוצמה 0.8', fontsize=8, color=GR)
    ax.set_xlabel('מספר חזרות בכל קבוצה', fontsize=9); ax.set_ylabel('עוצמה', fontsize=9)
    ax.set_ylim(0, 1.05); ax.legend(fontsize=8); ax.grid(alpha=0.25); ax.tick_params(labelsize=8)


@fig('I05-y3')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.6))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(0, 1)
    rows = [('ערך p הוא ההסתברות שהשערת האפס נכונה', False),
            ('ערך p הוא ההסתברות לקבל תוצאה קיצונית כזו אם האפס נכון', True),
            ('ערך p קטן יותר פירושו אפקט חזק יותר', False),
            ('ערך p קטן תלוי גם בגודל האפקט וגם בגודל המדגם', True),
            ('ערך p מעל הסף מוכיח שאין אפקט', False)]
    for i, (txt, ok) in enumerate(rows):
        y = 0.86 - i * 0.19
        ax.text(0.06, y, '✓' if ok else '✗', fontsize=12, color=AUX if ok else GOAL, va='center')
        ax.text(0.13, y, txt, fontsize=8.5, color=INK, va='center')
    ax.text(0.5, 0.98, 'מה ערך p אומר ומה לא', ha='center', fontsize=9.5, color=INK)
