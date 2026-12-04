# Quantum course, unit 40: quantum hardware


@fig('Q40-a')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.2))
    phi = np.linspace(-np.pi, np.pi, 600); EJ = 20.0; EC = 1.0
    V = EJ * (1 - np.cos(phi)); ax.plot(phi, V, color=INK, lw=1.8, label='טרנזמון')
    ax.plot(phi, EJ * phi ** 2 / 2, color=GR, lw=1.2, ls='--', label='הרמוני')
    w = np.sqrt(8 * EJ * EC)
    for n in range(4):
        E = w * (n + 0.5) - EC / 12 * (6 * n ** 2 + 6 * n + 3)
        x = np.arccos(1 - E / EJ)
        ax.plot([-x, x], [E, E], color=[GIVEN, GOAL, AUX, KEY][n], lw=2)
    E0 = w * 0.5 - EC / 4; E1 = w * 1.5 - EC / 12 * 15
    ax.text(np.arccos(1 - E0 / EJ) + 0.1, E0, r'$|0\rangle$', fontsize=10, color=GIVEN, va='center'); ax.text(np.arccos(1 - E1 / EJ) + 0.1, E1, r'$|1\rangle$', fontsize=10, color=GOAL, va='center')
    ax.set_ylim(0, 30); ax.set_xlabel(r'$\varphi$', fontsize=10); ax.set_yticks([]); ax.legend(fontsize=8.5, frameon=False, loc='upper center'); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q40-b')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    pts = [('מוליכי-על', 5e-8, 0.997, GOAL), ('יונים לכודים', 2e-4, 0.999, GIVEN), ('אטומים ניטרליים', 5e-7, 0.995, AUX), ('ספינים בסיליקון', 1e-7, 0.99, KEY)]
    for n, t, F, c in pts:
        ax.semilogx(t, (1 - F) * 100, 'o', color=c, ms=11)
        ax.text(t * 1.4, (1 - F) * 100, n, fontsize=8.6, va='center')
    ax.set_xlim(1e-8, 3e-2); ax.set_ylim(0, 1.2); ax.invert_yaxis()
    ax.set_xlabel('זמן שער של שני קיוביטים, שניות', fontsize=8.6); ax.set_ylabel('שגיאה באחוזים', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q40-c')
def _():
    f, ax = plt.subplots(figsize=(6.4, 2.6))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(0, 3)
    ax.add_patch(_Re_av((0.5, 2.2), 9, 0.25, fc=GR, alpha=0.5)); ax.add_patch(_Re_av((0.5, 0.55), 9, 0.25, fc=GR, alpha=0.5))
    for k in range(8):
        ax.add_patch(_Ci_av((1.4 + k * 1.03, 1.5), 0.2, fc=GIVEN))
    ax.annotate('', xy=(3.46, 1.75), xytext=(3.0, 2.9), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=2))
    ax.annotate('', xy=(5.52, 1.75), xytext=(6.0, 2.9), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=2))
    ax.text(4.5, 2.75, 'לייזרים', ha='center', fontsize=9, color=GOAL); ax.text(5.0, 0.2, 'אלקטרודות', ha='center', fontsize=8.6)
    plt.tight_layout()


@fig('Q40-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    n = np.arange(0, 6); w01 = 5.0; a = -0.22
    ax.bar(n[:-1], w01 + a * n[:-1], color=[GOAL] + [GIVEN] * 4, width=0.55)
    for k in range(5):
        ax.text(k, w01 + a * k + 0.05, f'{w01 + a * k:.2f}', ha='center', fontsize=9)
    ax.set_xticks(n[:-1]); ax.set_xticklabels([f'{k}→{k + 1}' for k in range(5)], fontsize=9)
    ax.set_ylim(3.5, 5.4); ax.set_ylabel('GHz', fontsize=9); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q40-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    n = np.arange(20, 71)
    ax.semilogy(n, 1e-7 * 2.0 ** n, color=GIVEN, lw=2.2, label='סימולציה קלאסית (המחשה)')
    ax.semilogy(n, 200 + 0 * n, color=GOAL, lw=2.2, label='מחשב קוונטי')
    ax.axvline(53, color=GR, ls=':'); ax.text(53.5, 1e6, '53', fontsize=9)
    ax.set_xlabel('מספר קיוביטים', fontsize=8.6); ax.set_ylabel('זמן בשניות', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q40-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    r = np.linspace(1, 20, 400); C6 = 5e5; Om = 2.0
    ax.loglog(r, C6 / r ** 6, color=GOAL, lw=2.2, label='אינטראקציית רידברג')
    ax.axhline(Om, color=GIVEN, ls='--', lw=1.5, label='תדירות רבי')
    rb = (C6 / Om) ** (1 / 6); ax.axvline(rb, color=GR, ls=':'); ax.text(rb * 1.05, 1e3, 'רדיוס החסימה', fontsize=8.6)
    ax.set_xlabel('מרחק במיקרומטרים', fontsize=8.6); ax.set_ylabel('MHz', fontsize=9); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q40-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    n = np.arange(2, 61)
    ax.semilogy(n, n * 2.0 ** n, color=GIVEN, lw=2.2)
    ax.axhline(1e15, color=GR, ls=':'); ax.text(3, 2e15, 'שנייה במחשב-על', fontsize=8.6)
    ax.set_xlabel('מספר פוטונים', fontsize=8.6); ax.set_ylabel('פעולות לחישוב פרמננט', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q40-y3')
def _():
    f, ax = plt.subplots(figsize=(5.6, 3.6))
    W = np.arange(2, 201); D = np.arange(1, 201); WW, DD = np.meshgrid(W, D)
    F = (1 - 1e-3) ** (WW * DD / 2)
    cs = ax.contour(WW, DD, F, levels=[0.01, 0.1, 0.5], colors=[GR, GIVEN, GOAL])
    ax.clabel(cs, fmt={0.01: '1%', 0.1: '10%', 0.5: '50%'}, fontsize=8)
    ax.set_xlabel('מספר קיוביטים', fontsize=8.6); ax.set_ylabel('עומק', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()
