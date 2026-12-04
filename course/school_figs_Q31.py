# Quantum course, unit 31: Deutsch-Jozsa, Bernstein-Vazirani, Simon


def _wh31(f, n):
    N = 2 ** n; x = np.arange(N)
    amp = np.array([np.sum((-1.0) ** (f(x) + np.array([bin(y & xx).count('1') for xx in x]))) / N for y in range(N)])
    return amp


@fig('Q31-a')
def _():
    f, ax = plt.subplots(figsize=(6.4, 2.8))
    ax.axis('off'); ax.set_xlim(-1.0, 5.6); ax.set_ylim(-0.6, 3.6); ax.set_aspect('equal')
    g = []
    for q in range(3):
        g += [(0, 'g', q, 'H'), (2, 'g', q, 'H'), (3, 'm', q, '')]
    g += [(0, 'g', 3, 'H'), (1, 'G', (0, 1, 2, 3), r'$U_f$')]
    circ_q(ax, 4, g, labels=[r'$|0\rangle$', r'$|0\rangle$', r'$|0\rangle$', r'$|1\rangle$'])
    plt.tight_layout()


@fig('Q31-b')
def _():
    f, axs = plt.subplots(1, 2, figsize=(6.4, 2.6), sharey=True)
    n = 3
    for ax, (fn, t) in zip(axs, [(lambda x: np.zeros_like(x), 'פונקציה קבועה'), (lambda x: (x >> 2) & 1, 'פונקציה מאוזנת')]):
        a = _wh31(fn, n)
        ax.bar(range(8), a ** 2, color=[GOAL if k == 0 else GIVEN for k in range(8)])
        ax.set_xticks(range(8)); ax.set_xticklabels([format(k, '03b') for k in range(8)], fontsize=7, rotation=90); ax.set_title(t, fontsize=9.5)
    axs[0].set_ylabel('הסתברות', fontsize=8.6)
    plt.tight_layout()


@fig('Q31-c')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    n = np.arange(2, 31)
    ax.semilogy(n, 2.0 ** (n - 1) + 1, color=GIVEN, lw=2, label='דויטש–ג׳וזה, קלאסי דטרמיניסטי')
    ax.semilogy(n, 2.0 ** (n / 2), color=AUX, lw=2, label='סיימון, קלאסי')
    ax.semilogy(n, n.astype(float), color=KEY, lw=2, ls='--', label='ברנשטיין–וזירני, קלאסי')
    ax.semilogy(n, n.astype(float), color=GOAL, lw=2.2, ls=':', label='סיימון, קוונטי')
    ax.semilogy(n, np.ones_like(n, dtype=float), color=GOAL, lw=2.2, label='דויטש–ג׳וזה וברנשטיין–וזירני, קוונטי')
    ax.set_xlabel(r'$n$', fontsize=10); ax.set_ylabel('מספר קריאות', fontsize=8.6); ax.legend(fontsize=7.5, frameon=False, loc='upper left'); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q31-e1')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.6))
    n = 4; s = 0b1011
    a = _wh31(lambda x: np.array([bin(s & xx).count('1') % 2 for xx in x]), n)
    ax.bar(range(16), a ** 2, color=[GOAL if k == s else GIVEN for k in range(16)])
    ax.set_xticks(range(16)); ax.set_xticklabels([format(k, '04b') for k in range(16)], fontsize=7, rotation=90)
    ax.set_ylabel('הסתברות', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q31-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.6))
    s = 0b110; ys = [y for y in range(8) if bin(y & s).count('1') % 2 == 0]
    ax.bar(range(8), [0.25 if y in ys else 0 for y in range(8)], color=GOAL)
    ax.set_xticks(range(8)); ax.set_xticklabels([format(k, '03b') for k in range(8)], fontsize=9)
    ax.set_ylabel('הסתברות', fontsize=8.6); ax.tick_params(labelsize=8); ax.set_ylim(0, 0.32)
    plt.tight_layout()


@fig('Q31-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.6))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(0, 4.2)
    rows = [('f(0)=0, f(1)=0', 'קבועה', GOAL), ('f(0)=1, f(1)=1', 'קבועה', GOAL), ('f(0)=0, f(1)=1', 'מאוזנת', GIVEN), ('f(0)=1, f(1)=0', 'מאוזנת', GIVEN)]
    for k, (a, b, c) in enumerate(rows):
        y = 3.5 - k * 0.9
        ax.text(1.0, y, a, fontsize=10, va='center'); ax.text(5.6, y, b, fontsize=10, va='center', color=c)
        ax.text(8.0, y, '0' if b == 'קבועה' else '1', fontsize=12, va='center', color=c)
    ax.text(8.0, 4.1, 'פלט', ha='center', fontsize=9)
    plt.tight_layout()


@fig('Q31-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.6))
    k = np.arange(1, 16)
    ax.semilogy(k, 2.0 ** (-(k - 1)), 'o-', color=GOAL, lw=1.8, ms=4)
    ax.set_xlabel('מספר קריאות אקראיות', fontsize=8.6); ax.set_ylabel('הסתברות לטעות', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q31-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.6))
    n = 10; m = np.arange(n - 1, 3 * n)
    p = []
    for M in m:
        prod = 1.0
        for i in range(n - 1):
            prod *= 1 - 2.0 ** (i - M)
        p.append(prod)
    ax.plot(m, p, 'o-', color=GOAL, lw=1.8, ms=4)
    ax.set_xlabel('מספר הרצות', fontsize=8.6); ax.set_ylabel('הסתברות להצלחה', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()
