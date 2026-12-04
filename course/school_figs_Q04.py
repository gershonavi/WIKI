# Quantum course, unit 4: free particle and the infinite well


def _bx_q(n, x):
    return np.sqrt(2) * np.sin(n * np.pi * x)


@fig('Q04-a')
def _():
    f, ax = plt.subplots(figsize=(5.6, 3.6))
    x = np.linspace(0, 1, 400)
    ax.plot([0, 0], [0, 19], color=INK, lw=2.5); ax.plot([1, 1], [0, 19], color=INK, lw=2.5); ax.plot([0, 1], [0, 0], color=INK, lw=2.5)
    cols = [GIVEN, GOAL, AUX, KEY]
    for n in range(1, 5):
        E = n ** 2
        ax.axhline(E, xmin=0.08, xmax=0.92, color=cols[n - 1], lw=0.7, ls=':')
        ax.plot(x, E + 0.55 * _bx_q(n, x), color=cols[n - 1], lw=1.8)
        ax.text(1.04, E, r'$n=%d,\ E=%dE_1$' % (n, E), fontsize=8.5, va='center', color=cols[n - 1])
    ax.set_xlim(-0.1, 1.55); ax.set_ylim(-0.5, 18.5); ax.set_xticks([0, 1]); ax.set_xticklabels(['0', r'$L$'])
    ax.set_yticks([]); ax.tick_params(labelsize=9)
    plt.tight_layout()


@fig('Q04-b')
def _():
    f, axs = plt.subplots(1, 3, figsize=(6.6, 2.6), sharey=True)
    x = np.linspace(0, 1, 1000)
    for a, n, c in zip(axs, (1, 2, 20), (GIVEN, AUX, GOAL)):
        a.plot(x, _bx_q(n, x) ** 2, color=c, lw=1.2 if n > 5 else 2)
        a.axhline(1, color=INK, ls='--', lw=1)
        a.set_title(r'$n=%d$' % n, fontsize=9.5); a.set_xticks([0, 1]); a.set_xticklabels(['0', r'$L$']); a.tick_params(labelsize=8)
    axs[0].set_ylabel(r'$|\psi_n|^2$', fontsize=10)
    plt.tight_layout()


@fig('Q04-c')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.8))
    x = np.linspace(-10, 10, 1000)
    a1.plot(x, np.cos(2 * x), color=GIVEN, lw=1.2); a1.plot(x, np.ones_like(x), color=GOAL, lw=2)
    a1.set_title('גל מישורי: לא מנורמל', fontsize=9); a1.set_ylim(-1.3, 1.6); a1.set_yticks([])
    psi = np.exp(-x ** 2 / 8) * np.cos(2 * x)
    a2.plot(x, psi, color=GIVEN, lw=1.2); a2.plot(x, np.exp(-x ** 2 / 4), color=GOAL, lw=2)
    a2.set_title('חבילת גלים: מנורמלת', fontsize=9); a2.set_ylim(-1.3, 1.6); a2.set_yticks([])
    for a in (a1, a2):
        a.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q04-e1')
def _():
    ax = canvas(5.8, 3.4)
    ax.set_xlim(0, 10); ax.set_ylim(-0.3, 6.6); ax.set_aspect('auto')
    E1 = 0.376
    for n in range(1, 5):
        E = E1 * n ** 2
        ax.plot([1, 4.5], [E, E], color=INK, lw=1.6)
        ax.text(4.7, E, f'n={n}:  {E:.2f} eV', fontsize=9, va='center')
    ax.annotate('', xy=(2.5, E1), xytext=(2.5, 4 * E1), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=2))
    ax.text(1.0, 2.6 * E1, '1.13 eV', fontsize=10, color=GOAL)
    note_av(ax, 7.7, 5.8, 'אלקטרון בקופסה של ננומטר', INK, 9)
    note_av(ax, 7.7, 5.1, 'מעבר 2→1: כ-1100 ננומטר', GOAL, 9)


@fig('Q04-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    ns = [1, 2, 3, 10, 50]
    P = [1 / 3 - np.sin(2 * n * np.pi / 3) / (2 * n * np.pi) for n in ns]
    ax.bar([str(n) for n in ns], P, color=[GIVEN, AUX, KEY, GR, GR], alpha=0.85)
    ax.axhline(1 / 3, color=GOAL, ls='--', lw=1.5); ax.text(4.3, 0.345, '1/3', color=GOAL, fontsize=9.5)
    for i, p in enumerate(P):
        ax.text(i, p + 0.01, f'{p:.3f}', ha='center', fontsize=9)
    ax.set_xlabel(r'$n$', fontsize=10); ax.set_ylabel('הסתברות בשליש השמאלי', fontsize=8.5); ax.tick_params(labelsize=8.5)
    ax.set_ylim(0, 0.47)
    plt.tight_layout()


@fig('Q04-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    x = np.linspace(0, 1, 500)
    pr = _bx_q(1, x) * _bx_q(2, x)
    ax.plot(x, pr, color=INK, lw=1.6)
    ax.fill_between(x, 0, pr, where=pr > 0, color=GIVEN, alpha=0.3)
    ax.fill_between(x, 0, pr, where=pr < 0, color=GOAL, alpha=0.3)
    ax.text(0.25, 0.4, '+', fontsize=16, color=GIVEN, ha='center'); ax.text(0.75, -0.5, '−', fontsize=16, color=GOAL, ha='center')
    ax.axhline(0, color=GR, lw=0.6); ax.set_xticks([0, 1]); ax.set_xticklabels(['0', r'$L$'])
    ax.set_title(r'$\psi_1\psi_2$', fontsize=10); ax.tick_params(labelsize=9)
    plt.tight_layout()


@fig('Q04-y2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.8))
    x = np.linspace(0, 1, 400)
    ns = np.arange(1, 60)
    psi0 = np.exp(-(x - 0.3) ** 2 / (2 * 0.04 ** 2)) * np.exp(1j * 40 * x)
    psi0 /= np.sqrt(np.trapezoid(np.abs(psi0) ** 2, x))
    c = np.array([np.trapezoid(_bx_q(n, x) * psi0, x) for n in ns])
    E = ns ** 2 * np.pi ** 2 / 2
    t = np.linspace(0, 1.4, 1500)
    A = np.abs((np.abs(c) ** 2)[None, :] @ np.exp(-1j * np.outer(E, t))).ravel() ** 2
    ax.plot(t, A, color=GOAL, lw=1.2)
    Tr = 4 / np.pi
    ax.axvline(Tr, color=GIVEN, ls='--', lw=1.2)
    ax.text(Tr + 0.01, 0.85, 'זמן התחייה', fontsize=9, color=GIVEN)
    ax.set_xlabel(r'$t\ \ (mL^2/\hbar)$', fontsize=9.5); ax.set_ylabel(r'$|\langle\psi(0)|\psi(t)\rangle|^2$', fontsize=9.5)
    ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q04-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    L = np.linspace(2, 8, 200)
    ax.plot(L, 0.376 / L ** 2, color=GOAL, lw=2.2)
    ax.set_xlabel('גודל (ננומטר)', fontsize=8.6); ax.set_ylabel(r'$E_1$ (eV)', fontsize=9)
    ax.tick_params(labelsize=8)
    ax.set_title('קטן יותר — אנרגיה גבוהה יותר', fontsize=9)
    plt.tight_layout()
