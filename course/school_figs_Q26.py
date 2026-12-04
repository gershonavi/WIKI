# Quantum course, unit 26: density matrix and entanglement


def _hm26(ax, M, ttl, labels=None, fs=9):
    ax.imshow(M, cmap='RdBu_r', vmin=-1, vmax=1)
    for i in range(M.shape[0]):
        for j in range(M.shape[1]):
            v = M[i, j]
            if abs(v) > 1e-9:
                ax.text(j, i, ('%.2f' % v).rstrip('0').rstrip('.'), ha='center', va='center', fontsize=fs, color='white' if abs(v) > 0.6 else INK)
    ax.set_xticks([]); ax.set_yticks([]); ax.set_title(ttl, fontsize=10)
    if labels:
        ax.set_xticks(range(len(labels))); ax.set_xticklabels(labels, fontsize=8); ax.set_yticks(range(len(labels))); ax.set_yticklabels(labels, fontsize=8)


@fig('Q26-a')
def _():
    f, axs = plt.subplots(1, 2, figsize=(5.6, 2.8))
    _hm26(axs[0], 0.5 * np.ones((2, 2)), r'$|+\rangle\langle+|$', ['0', '1'])
    _hm26(axs[1], 0.5 * np.eye(2), r'$I/2$', ['0', '1'])
    axs[0].set_xlabel('טהור: יש קוהרנטיות', fontsize=8.6); axs[1].set_xlabel('מעורב: אין', fontsize=8.6)
    plt.tight_layout()


@fig('Q26-b')
def _():
    f, axs = plt.subplots(1, 4, figsize=(6.6, 2.0))
    s = 1 / np.sqrt(2)
    for ax, (v, t) in zip(axs, [((s, 0, 0, s), r'$\Phi^+$'), ((s, 0, 0, -s), r'$\Phi^-$'), ((0, s, s, 0), r'$\Psi^+$'), ((0, s, -s, 0), r'$\Psi^-$')]):
        ax.bar(range(4), v, color=[GOAL if x > 0 else GIVEN for x in v])
        ax.set_xticks(range(4)); ax.set_xticklabels(['00', '01', '10', '11'], fontsize=7.5); ax.set_ylim(-0.8, 0.8); ax.axhline(0, color=GR, lw=0.6)
        ax.set_title(t, fontsize=10); ax.set_yticks([])
    plt.tight_layout()


@fig('Q26-c')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    th = np.linspace(0, np.pi / 2, 300); p = np.cos(th) ** 2
    S = -(p * np.log2(np.clip(p, 1e-12, 1)) + (1 - p) * np.log2(np.clip(1 - p, 1e-12, 1)))
    ax.plot(np.degrees(th), S, color=GOAL, lw=2.2)
    ax.set_xlabel(r'$\theta$  [deg]', fontsize=10); ax.set_ylabel(r'$S(\rho_A)$  [bit]', fontsize=10); ax.tick_params(labelsize=8); ax.set_xticks([0, 15, 30, 45, 60, 75, 90])
    plt.tight_layout()


@fig('Q26-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    p = np.linspace(0, 1, 300)
    ax.plot(p, (1 - 3 * p) / 4, color=GOAL, lw=2.2)
    ax.axhline(0, color=GR, lw=0.8); ax.axvline(1 / 3, color=GIVEN, ls='--'); ax.text(0.35, 0.15, 'p = 1/3', fontsize=9.5, color=GIVEN)
    ax.fill_between(p, (1 - 3 * p) / 4, 0, where=p > 1 / 3, color=GOAL, alpha=0.15)
    ax.text(0.65, -0.2, 'שזור', fontsize=10); ax.text(0.05, 0.05, 'פריד', fontsize=10)
    ax.set_xlabel(r'$p$', fontsize=10); ax.set_ylabel('ערך עצמי מינימלי', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q26-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    r = np.linspace(0, 1, 300)
    ax.plot(r, (1 + r ** 2) / 2, color=GOAL, lw=2.2, label=r'$\mathrm{Tr}\,\rho^2$')
    p = (1 + r) / 2; S = -(p * np.log2(p) + (1 - p) * np.log2(np.clip(1 - p, 1e-12, 1)))
    ax.plot(r, S, color=GIVEN, lw=2.2, label=r'$S(\rho)$')
    ax.set_xlabel(r'$|\mathbf{r}|$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q26-y1')
def _():
    f, axs = plt.subplots(1, 2, figsize=(6.0, 2.8), sharey=True)
    for ax, v, t in [(axs[0], [0.5, 0.5], 'מדידת z'), (axs[1], [1.0, 0.0], 'מדידת x')]:
        ax.bar([0, 1], v, 0.35, color=GOAL, label=r'$|+\rangle$' if ax is axs[0] else None)
        ax.bar([0.38, 1.38], [0.5, 0.5], 0.35, color=GIVEN, label='תערובת' if ax is axs[0] else None)
        ax.set_xticks([0.19, 1.19]); ax.set_xticklabels(['+', '−'] if t == 'מדידת x' else ['0', '1'], fontsize=10); ax.set_title(t, fontsize=9.5); ax.tick_params(labelsize=8)
    axs[0].legend(fontsize=8.5, frameon=False)
    plt.tight_layout()


@fig('Q26-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    a = np.linspace(0, 1, 300); p = a ** 2
    S = -(p * np.log2(np.clip(p, 1e-12, 1)) + (1 - p) * np.log2(np.clip(1 - p, 1e-12, 1)))
    ax.plot(a, S, color=GOAL, lw=2.2, label='אנטרופיית שזירה')
    ax.plot(a, 2 * a * np.sqrt(1 - a ** 2), color=GIVEN, lw=2.2, ls='--', label='קונקורנס')
    ax.set_xlabel(r'$|\alpha|$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q26-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    t = np.linspace(0, 5, 300)
    ax.plot(t, np.exp(-t), color=GOAL, lw=2.2, label=r'$|\rho_{01}|$ / $r_x$'.replace(' / ', ', '))
    ax.plot(t, 0.6 + 0 * t, color=GIVEN, lw=2.2, label=r'$r_z$')
    ax.set_xlabel(r'$t/T_2$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()
