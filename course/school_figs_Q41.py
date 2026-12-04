# Quantum course, unit 41: seminar - reading a quantum computing paper
from scipy.optimize import curve_fit as _cf41


@fig('Q41-a')
def _():
    f, ax = plt.subplots(figsize=(6.6, 3.0))
    ax.axis('off'); ax.set_xlim(0, 11); ax.set_ylim(0, 3.6)
    parts = [('תקציר', GIVEN), ('מבוא', GIVEN), ('שיטות', AUX), ('תוצאות', GOAL), ('דיון', GIVEN), ('נספחים', GR)]
    for k, (t, c) in enumerate(parts):
        bx_av(ax, 1.0 + k * 1.8, 2.6, 1.5, 0.7, t, c=c, fs=9)
    ax.text(5.5, 1.7, 'קריאה ראשונה: תקציר, איורים, מסקנות', ha='center', fontsize=9)
    ax.text(5.5, 1.1, 'קריאה שנייה: מבוא, תוצאות, דיון', ha='center', fontsize=9)
    ax.text(5.5, 0.5, 'קריאה שלישית: שיטות ונספחים — לשחזר', ha='center', fontsize=9)
    plt.tight_layout()


@fig('Q41-b')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    m = np.array([1, 2, 4, 8, 16, 32, 64, 128, 256]); p = 0.99
    rng = np.random.default_rng(5); y = 0.5 * p ** m + 0.5 + rng.normal(0, 0.01, len(m))
    ax.semilogx(m, y, 'o', color=INK, ms=5)
    mm = np.logspace(0, 2.5, 200); ax.semilogx(mm, 0.5 * p ** mm + 0.5, color=GOAL, lw=2)
    ax.set_xlabel('מספר שערים אקראיים ברצף', fontsize=8.6); ax.set_ylabel('הסתברות לחזור', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q41-c')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    labs = ['קוונטי', 'קלאסי פשוט', 'קלאסי מתקדם']; v = [0.92, 0.80, 0.93]; e = [0.02, 0.01, 0.01]
    ax.bar(range(3), v, yerr=e, color=[GOAL, GR, GIVEN], capsize=5, width=0.55)
    ax.set_xticks(range(3)); ax.set_xticklabels(labs, fontsize=9); ax.set_ylim(0.7, 1.0); ax.set_ylabel('איכות הפתרון', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q41-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    m = np.array([1, 2, 4, 8, 16, 32, 64, 128, 256, 512]); rng = np.random.default_rng(8)
    y = 0.48 * 0.995 ** m + 0.5 + rng.normal(0, 0.008, len(m))
    (A, p, B), _c = _cf41(lambda x, A, p, B: A * p ** x + B, m, y, p0=[0.5, 0.99, 0.5])
    ax.semilogx(m, y, 'o', color=INK, ms=5); mm = np.logspace(0, 2.75, 200)
    ax.semilogx(mm, A * p ** mm + B, color=GOAL, lw=2)
    ax.text(2, 0.6, r'$p=%.4f$' % p, fontsize=10.5, color=GOAL)
    ax.set_xlabel('אורך הרצף', fontsize=8.6); ax.set_ylabel('הסתברות לחזור', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q41-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    d = np.arange(2, 31); n = 50; eps = 0.003
    F = np.exp(-eps * n * d)
    ax.semilogy(d, F, 'o-', color=GOAL, ms=4, lw=1.6)
    ax.set_xlabel('עומק המעגל', fontsize=8.6); ax.set_ylabel('נאמנות XEB', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q41-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    S = np.logspace(1, 6, 200); p = 0.9
    ax.loglog(S, 1.96 * np.sqrt(p * (1 - p) / S), color=GOAL, lw=2.2)
    ax.set_xlabel('מספר הרצות', fontsize=8.6); ax.set_ylabel('חצי רוחב רווח סמך', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q41-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    n = np.array([4, 6, 8, 10, 12]); rng = np.random.default_rng(3)
    t = 0.05 * n ** 3 * np.exp(rng.normal(0, 0.1, len(n)))
    ax.loglog(n, t, 'o', color=INK, ms=6)
    nn = np.linspace(4, 60, 200)
    (a, b), _c = _cf41(lambda x, a, b: a * np.exp(b * x), n, t, p0=[1, 0.3])
    ax.loglog(nn, a * np.exp(b * nn), color=GIVEN, lw=2, label='התאמה מעריכית')
    (c, k), _c = _cf41(lambda x, c, k: c * x ** k, n, t, p0=[0.05, 3])
    ax.loglog(nn, c * nn ** k, color=GOAL, lw=2, label='התאמה פולינומית')
    ax.axvspan(4, 12, color=GR, alpha=0.15)
    ax.set_xlabel('גודל הבעיה', fontsize=8.6); ax.set_ylabel('זמן ריצה', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q41-y3')
def _():
    f, ax = plt.subplots(figsize=(6.4, 3.0))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(0, 4.4)
    flags = ['השוואה לקלאסי חלש בלבד', 'גודל בעיה קטן מכדי לקבוע מגמה', 'בלי שגיאות סטטיסטיות', 'מדד הצלחה שהוגדר אחרי הניסוי', 'בחירה של מקרים נוחים']
    for k, t in enumerate(flags):
        bx_av(ax, 5.0, 3.9 - k * 0.85, 8.0, 0.6, t, c=GOAL, fs=9)
    plt.tight_layout()
