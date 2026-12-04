# Quantum course, unit 30: qubits and quantum gates


@fig('Q30-a')
def _():
    f, axs = plt.subplots(1, 2, figsize=(6.4, 3.2))
    bloch_q(axs[0], [(0, 0, 1), (0, 0, -1)], labels=[r'$|0\rangle$', r'$X|0\rangle$'], cols=[GIVEN, GOAL])
    axs[0].set_title('X: חצי סיבוב סביב x', fontsize=9.5)
    bloch_q(axs[1], [(0, 0, 1), (1, 0, 0)], labels=['', r'$H|0\rangle$'], cols=[GIVEN, GOAL])
    axs[1].set_title('H: מ-z ל-x', fontsize=9.5)
    plt.tight_layout()


@fig('Q30-b')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.4), gridspec_kw={'width_ratios': [1.3, 1]})
    a1.axis('off'); a1.set_xlim(-0.8, 3.6); a1.set_ylim(-0.6, 1.6)
    circ_q(a1, 2, [(0, 'g', 0, 'H'), (1, 'c', (0, 1), ''), (2, 'm', 0, ''), (2, 'm', 1, '')], labels=[r'$|0\rangle$', r'$|0\rangle$'])
    a2.bar(range(4), [0.5, 0, 0, 0.5], color=GOAL); a2.set_xticks(range(4)); a2.set_xticklabels(['00', '01', '10', '11'], fontsize=9)
    a2.set_ylabel('הסתברות', fontsize=8.6); a2.tick_params(labelsize=8); a2.set_ylim(0, 0.6)
    plt.tight_layout()


@fig('Q30-c')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    e = np.logspace(-1, -12, 200)
    ax.semilogx(e, 3 * np.log2(1 / e), color=GOAL, lw=2.2, label='אופטימלי, בערך 3 log(1/ε)')
    ax.semilogx(e, 4 * np.log2(1 / e) ** 1.5, color=GIVEN, lw=2, ls='--', label='סולובאי–קיטאייב')
    ax.invert_xaxis(); ax.set_xlabel(r'$\epsilon$', fontsize=10); ax.set_ylabel('מספר שערים', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q30-e1')
def _():
    f, (a1, a2, a3) = plt.subplots(1, 3, figsize=(6.4, 1.6), gridspec_kw={'width_ratios': [3.2, 0.5, 1.4]})
    for ax in (a1, a2, a3):
        ax.axis('off')
    a1.set_xlim(-0.2, 3.4); a1.set_ylim(-0.6, 0.6); a1.set_aspect('equal')
    circ_q(a1, 1, [(0, 'g', 0, 'H'), (1, 'g', 0, 'Z'), (2, 'g', 0, 'H')], x0=0.2, dx=1.0)
    a2.text(0.5, 0.5, '=', fontsize=18, ha='center', va='center', transform=a2.transAxes)
    a3.set_xlim(-0.2, 1.6); a3.set_ylim(-0.6, 0.6); a3.set_aspect('equal')
    circ_q(a3, 1, [(0, 'g', 0, 'X')], x0=0.2, dx=1.0)
    plt.tight_layout()


@fig('Q30-e2')
def _():
    f, ax = plt.subplots(figsize=(4.4, 4.0))
    v0 = (0, 0, 1); v1 = (np.sin(0.9), 0, np.cos(0.9)); v2 = (np.sin(0.9) * np.cos(2.6), np.sin(0.9) * np.sin(2.6), np.cos(0.9))
    bloch_q(ax, [v0, v1, v2], labels=[r'$|0\rangle$', r'$R_y$', r'$R_z$'], cols=[GIVEN, AUX, GOAL])
    plt.tight_layout()


@fig('Q30-y1')
def _():
    f, ax = plt.subplots(figsize=(6.4, 2.2))
    ax.axis('off'); ax.set_xlim(-1.0, 4.6); ax.set_ylim(-0.6, 1.6); ax.set_aspect('equal')
    circ_q(ax, 2, [(0, 'c', (0, 1), '')], labels=[r'$|+\rangle$', r'$|-\rangle$'], x0=0.4)
    ax.text(1.8, 1, r'$\to\ |-\rangle$', fontsize=12, va='center', color=GOAL); ax.text(1.8, 0, r'$\to\ |-\rangle$', fontsize=12, va='center')
    plt.tight_layout()


@fig('Q30-y2')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.6), gridspec_kw={'width_ratios': [1.2, 1]})
    a1.axis('off'); a1.set_xlim(-0.8, 3.8); a1.set_ylim(-0.6, 2.6)
    circ_q(a1, 3, [(0, 'g', 0, 'H'), (1, 'c', (0, 1), ''), (2, 'c', (1, 2), '')], labels=[r'$|0\rangle$'] * 3)
    a2.bar(range(8), [0.5, 0, 0, 0, 0, 0, 0, 0.5], color=GOAL); a2.set_xticks(range(8)); a2.set_xticklabels([format(i, '03b') for i in range(8)], fontsize=7, rotation=90)
    a2.set_ylim(0, 0.6); a2.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q30-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    rng = np.random.default_rng(11); s = rng.choice([0, 3], size=1000)
    c = np.bincount(s, minlength=4)
    ax.bar(range(4), c, color=[GOAL, GR, GR, GOAL]); ax.set_xticks(range(4)); ax.set_xticklabels(['00', '01', '10', '11'], fontsize=9)
    for i, v in enumerate(c):
        ax.text(i, v + 10, str(v), ha='center', fontsize=9.5)
    ax.set_ylabel('מספר הרצות', fontsize=8.6); ax.tick_params(labelsize=8); ax.set_ylim(0, 620)
    plt.tight_layout()
