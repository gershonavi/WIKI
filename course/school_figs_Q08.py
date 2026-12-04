# Quantum course, unit 8: Dirac notation and the postulates


@fig('Q08-a')
def _():
    f, ax = plt.subplots(figsize=(6.6, 2.6))
    ax.axis('off'); ax.set_xlim(0, 11); ax.set_ylim(0, 3)
    items = [('מצב', GIVEN, r'$|\psi\rangle$'), ('התפתחות', AUX, r'$e^{-iHt/\hbar}$'), ('מדידה', KEY, r'$A=\sum a_k|a_k\rangle\langle a_k|$'),
             ('תוצאה', GOAL, r'$|\langle a_k|\psi\rangle|^2$'), ('מצב חדש', GIVEN, r'$|a_k\rangle$')]
    xs = [1.0, 3.2, 5.5, 7.8, 10.0]
    for (lab, c, m), x in zip(items, xs):
        bx_av(ax, x, 1.9, 1.75, 0.8, lab, c=c, fs=9.5)
        ax.text(x, 0.85, m, ha='center', fontsize=9.5, color=c)
    for a, b in zip(xs[:-1], xs[1:]):
        ar_av(ax, a + 0.9, 1.9, b - 0.9, 1.9, c=INK)
    plt.tight_layout()


@fig('Q08-b')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.8), sharey=True)
    p = np.array([0.15, 0.45, 0.25, 0.1, 0.05]); k = np.arange(5)
    a1.bar(k, p, color=GIVEN); a1.set_title('לפני המדידה', fontsize=9); a1.set_xlabel(r'$k$', fontsize=10)
    q = np.zeros(5); q[2] = 1
    a2.bar(k, q, color=GOAL); a2.set_title('אחרי שהתקבל k=2', fontsize=9); a2.set_xlabel(r'$k$', fontsize=10)
    for ax in (a1, a2):
        ax.tick_params(labelsize=8)
    a1.set_ylabel(r'$|\langle a_k|\psi\rangle|^2$', fontsize=10)
    plt.tight_layout()


@fig('Q08-c')
def _():
    f, ax = plt.subplots(figsize=(6.6, 2.6))
    ax.axis('off'); ax.set_xlim(0, 11); ax.set_ylim(0, 3)
    bx_av(ax, 1.2, 1.5, 1.8, 0.9, 'מודדים A', c=GIVEN, fs=9.5)
    bx_av(ax, 4.6, 1.5, 1.8, 0.9, 'מודדים B', c=AUX, fs=9.5)
    bx_av(ax, 8.0, 1.5, 1.8, 0.9, 'שוב A', c=GIVEN, fs=9.5)
    ar_av(ax, 2.2, 1.5, 3.6, 1.5, c=INK); ar_av(ax, 5.6, 1.5, 7.0, 1.5, c=INK)
    ax.text(2.9, 1.8, r'$a_1$', ha='center', fontsize=10); ax.text(6.3, 1.8, r'$b_1$', ha='center', fontsize=10)
    ax.text(9.2, 2.1, r'$a_1$', fontsize=10, color=GOAL); ax.text(9.2, 0.9, r'$a_2$', fontsize=10, color=GOAL)
    ar_av(ax, 8.95, 1.6, 9.15, 2.1, c=GOAL); ar_av(ax, 8.95, 1.4, 9.15, 0.95, c=GOAL)
    ax.text(9.8, 2.1, '50%', fontsize=9); ax.text(9.8, 0.9, '50%', fontsize=9)
    ax.text(5.5, 0.3, 'המדידה של B מחקה את המידע על A', ha='center', fontsize=9, color=INK)
    plt.tight_layout()


@fig('Q08-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    ax.bar([0, 1], [0.36, 0.64], color=[GIVEN, GOAL], width=0.5)
    ax.set_xticks([0, 1]); ax.set_xticklabels([r'$E_1=1$', r'$E_2=3$'], fontsize=10)
    ax.axhline(0, color=GR); ax.tick_params(labelsize=8)
    ax.text(0, 0.38, '0.36', ha='center', fontsize=9); ax.text(1, 0.66, '0.64', ha='center', fontsize=9)
    ax.set_ylim(0, 0.8); ax.set_title(r'$\langle H\rangle=2.28$', fontsize=10)
    plt.tight_layout()


@fig('Q08-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    n = np.arange(1, 9)
    ax.plot(n, np.sqrt(n ** 2 * np.pi ** 2 / 12 - 0.5), 'o-', color=GOAL, lw=2, label='בור אינסופי')
    ax.axhline(0.5, color=GIVEN, ls='--', lw=1.5, label='גבול תחתון (גאוסיאן)')
    ax.set_xlabel(r'$n$', fontsize=10); ax.set_ylabel(r'$\sigma_x\sigma_p/\hbar$', fontsize=10)
    ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8); ax.set_ylim(0, 8)
    plt.tight_layout()


@fig('Q08-y1')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    x = np.linspace(-3.5, 3.5, 600); g = np.exp(-x ** 2 / 2); dg = -x * g
    ax.plot(x, x * dg, color=GIVEN, lw=1.8, label=r'$x\,f^{\prime}$')
    ax.plot(x, g + x * dg, color=AUX, lw=1.8, label=r'$(xf)^{\prime}$')
    ax.plot(x, g, color=GOAL, lw=2.4, ls='--', label='ההפרש = f')
    ax.axhline(0, color=GR, lw=0.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q08-y2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    x = np.linspace(-6, 6, 1200)
    ax.fill_between(x, 0.4 * np.exp(-x ** 2 / 8), color=GIVEN, alpha=0.35, lw=0, label='לפני')
    ax.plot(x, 2.2 * np.exp(-(x - 1.2) ** 2 / (2 * 0.03)), color=GOAL, lw=2, label='מיד אחרי')
    s2 = 0.03 + 0.6
    ax.plot(x, 2.2 * np.sqrt(0.03 / s2) * np.exp(-(x - 1.2) ** 2 / (2 * s2)), color=AUX, lw=2, label='קצת אחר כך')
    ax.set_ylim(0, 2.4); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8); ax.set_yticks([])
    ax.set_xlabel(r'$x$', fontsize=10)
    plt.tight_layout()


@fig('Q08-y3')
def _():
    f, ax = plt.subplots(figsize=(4.0, 3.6))
    bloch_q(ax, [(1, 0, 0)], labels=[r'$|+\rangle$'])
    ax.text(0.3, 1.1, '50%', fontsize=9, color=GIVEN); ax.text(0.3, -1.22, '50%', fontsize=9, color=GIVEN)
    plt.tight_layout()
