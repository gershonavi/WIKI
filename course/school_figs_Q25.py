# Quantum course, unit 25: the Dirac equation


@fig('Q25-a')
def _():
    f, ax = plt.subplots(figsize=(5.4, 3.6))
    ax.axis('off'); ax.set_xlim(0, 6); ax.set_ylim(-4, 4)
    ax.add_patch(_Re_av((1, 1), 3.4, 2.8, fc=GIVEN, alpha=0.08)); ax.add_patch(_Re_av((1, -3.8), 3.4, 2.8, fc=GIVEN, alpha=0.45))
    ax.plot([1, 4.4], [1, 1], color=INK, lw=1.4); ax.plot([1, 4.4], [-1, -1], color=INK, lw=1.4)
    ax.text(4.6, 1, r'$+mc^2$', fontsize=10, va='center'); ax.text(4.6, -1, r'$-mc^2$', fontsize=10, va='center')
    ax.text(2.7, 3.3, 'רצף חיובי', ha='center', fontsize=9); ax.text(2.7, -3.5, 'ים דירק (מלא)', ha='center', fontsize=9, color='white')
    ax.add_patch(_Ci_av((2.2, -2.0), 0.18, fc='white', ec=INK)); ax.text(1.4, -2.1, 'חור', fontsize=8.5)
    ax.add_patch(_Ci_av((2.2, 2.0), 0.18, fc=GOAL)); ax.text(1.2, 2.0, 'אלקטרון', fontsize=8.5)
    ax.annotate('', xy=(2.2, 1.8), xytext=(2.2, -1.8), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=1.6))
    xx = np.linspace(3.0, 3.8, 60); ax.plot(xx, 0.15 * np.sin(20 * xx), color=AUX, lw=1.6); ax.text(3.4, -0.5, r'$\gamma$', fontsize=11, color=AUX)
    plt.tight_layout()


@fig('Q25-b')
def _():
    f, axs = plt.subplots(1, 4, figsize=(6.6, 1.9))
    I2 = np.eye(2); Z = np.zeros((2, 2))
    sx = np.array([[0, 1], [1, 0]]); sy = np.array([[0, -1], [1, 0]]); sz = np.diag([1, -1])
    mats = [(np.block([[Z, sx], [sx, Z]]), r'$\alpha_x$'), (np.block([[Z, sy], [sy, Z]]), r'$\alpha_y/i$'), (np.block([[Z, sz], [sz, Z]]), r'$\alpha_z$'), (np.block([[I2, Z], [Z, -I2]]), r'$\beta$')]
    for ax, (M, t) in zip(axs, mats):
        ax.imshow(M, cmap='RdBu_r', vmin=-1.2, vmax=1.2)
        for i in range(4):
            for j in range(4):
                if M[i, j]:
                    ax.text(j, i, '%d' % M[i, j], ha='center', va='center', fontsize=8)
        ax.set_xticks([]); ax.set_yticks([]); ax.set_title(t, fontsize=10)
        ax.axhline(1.5, color=INK, lw=0.6); ax.axvline(1.5, color=INK, lw=0.6)
    plt.tight_layout()


@fig('Q25-c')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.2))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(-0.4, 3.6)
    ax.plot([0.5, 2.5], [3, 3], color=INK, lw=2); ax.text(1.5, 3.2, 'שרדינגר', ha='center', fontsize=9)
    for y, lab, c in [(3.3, r'$2p_{3/2}$', GOAL), (2.7, r'$2s_{1/2},2p_{1/2}$', GIVEN)]:
        ax.plot([4, 6], [y, y], color=c, lw=2); ax.text(6.2, y, lab, fontsize=10, va='center')
    ax.plot([2.5, 4], [3, 3.3], color=GR, ls=':'); ax.plot([2.5, 4], [3, 2.7], color=GR, ls=':')
    ax.text(5.0, 3.55, 'דירק', ha='center', fontsize=9)
    ax.plot([0.5, 2.5], [0.3, 0.3], color=INK, lw=2); ax.plot([4, 6], [0.15, 0.15], color=GIVEN, lw=2); ax.text(6.2, 0.15, r'$1s_{1/2}$', fontsize=10, va='center')
    ax.text(1.5, 0.5, 'n=1', ha='center', fontsize=9); ax.text(1.5, 2.6, 'n=2', ha='center', fontsize=9)
    plt.tight_layout()


@fig('Q25-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    p = np.linspace(0, 5, 300)
    ax.plot(p, p / (np.sqrt(p ** 2 + 1) + 1), color=GOAL, lw=2.2, label='מדויק')
    ax.plot(p[p < 2.5], p[p < 2.5] / 2, color=GIVEN, lw=1.6, ls='--', label=r'$p/2mc$')
    ax.axhline(1, color=GR, ls=':')
    ax.set_xlabel(r'$p/mc$', fontsize=10); ax.set_ylabel('יחס הרכיבים', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q25-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    vals = [1, 2, 2.00231930436]
    ax.bar([0, 1, 2], vals, color=[GR, GIVEN, GOAL], width=0.55)
    ax.set_xticks([0, 1, 2]); ax.set_xticklabels(['קלאסי', 'דירק', 'ניסוי'], fontsize=9)
    ax.text(2, 2.08, '2.00232', ha='center', fontsize=9.5); ax.text(1, 2.08, '2', ha='center', fontsize=9.5); ax.text(0, 1.08, '1', ha='center', fontsize=9.5)
    ax.set_ylabel(r'$g$', fontsize=10); ax.set_ylim(0, 2.5); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q25-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    t = np.linspace(0, 6, 800)
    ax.plot(t, 0.6 * t + 0.25 * np.sin(12 * t) * np.exp(-t / 8), color=GOAL, lw=1.8)
    ax.plot(t, 0.6 * t, color=GR, ls='--')
    ax.set_xlabel('זמן', fontsize=8.6); ax.set_ylabel(r'$\langle x\rangle$', fontsize=10); ax.tick_params(labelsize=8); ax.set_xticks([]); ax.set_yticks([])
    plt.tight_layout()


@fig('Q25-y2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.2))
    ax.set_xlim(-3, 3); ax.set_ylim(-3, 5.5)
    ax.fill_between([-3, 0], 1, 5.5, color=GOAL, alpha=0.2); ax.fill_between([-3, 0], -3, -1, color=GIVEN, alpha=0.35)
    V0 = 3.4
    ax.fill_between([0, 3], 1 + V0, 5.5, color=GOAL, alpha=0.2); ax.fill_between([0, 3], -3, -1 + V0, color=GIVEN, alpha=0.35)
    ax.axhline(1.8, color=INK, lw=1.6, ls='--'); ax.text(-2.9, 1.95, r'$E$', fontsize=11)
    ax.text(0.3, 0.6, 'מצבים של אנטי-חלקיק', fontsize=8.5)
    ax.set_xticks([0]); ax.set_xticklabels(['מדרגה'], fontsize=8.6); ax.set_yticks([]); ax.set_ylabel('אנרגיה', fontsize=8.6)
    plt.tight_layout()


@fig('Q25-y3')
def _():
    f, ax = plt.subplots(figsize=(4.4, 4.0))
    t = np.linspace(0, 2 * np.pi, 400)
    ax.plot(1.6 * np.cos(t), 1.6 * np.sin(t), color=INK, lw=6, alpha=0.25)
    ax.add_patch(_Ci_av((0.25, 0.15), 0.6, fc=AUX, alpha=0.25)); ax.plot(0.3, 0.2, 'o', color=GOAL, ms=6)
    a = 0.6
    ax.annotate('', xy=(0.3 + 1.3 * np.cos(a), 0.2 + 1.3 * np.sin(a)), xytext=(0.3, 0.2), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=2))
    ax.annotate('', xy=(0.3 - 1.3 * np.cos(a), 0.2 - 1.3 * np.sin(a)), xytext=(0.3, 0.2), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=2))
    ax.text(1.1, 1.15, '511 keV', fontsize=9, color=GOAL); ax.text(-1.4, -0.85, '511 keV', fontsize=9, color=GOAL)
    ax.set_xlim(-2, 2); ax.set_ylim(-2, 2); ax.set_aspect('equal'); ax.axis('off')
    plt.tight_layout()
