# Quantum course, unit 24: superconductivity and BCS theory


@fig('Q24-a')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    T = np.linspace(3.9, 4.5, 400)
    R = np.where(T < 4.2, 0, 0.12 + 0.02 * (T - 4.2))
    ax.plot(T, R, color=GOAL, lw=2.4)
    ax.set_xlabel('טמפרטורה בקלווין', fontsize=8.6); ax.set_ylabel('התנגדות (אוהם)'.replace('(אוהם)', 'באוהם'), fontsize=8.6); ax.tick_params(labelsize=8)
    ax.text(4.22, 0.06, 'כספית', fontsize=9)
    plt.tight_layout()


@fig('Q24-b')
def _():
    f, ax = plt.subplots(figsize=(4.4, 4.0))
    t = np.linspace(0, 2 * np.pi, 300)
    ax.fill(np.cos(t), np.sin(t), color=GIVEN, alpha=0.2); ax.plot(np.cos(t), np.sin(t), color=GIVEN, lw=1.6)
    ax.plot(1.12 * np.cos(t), 1.12 * np.sin(t), color=GR, ls=':', lw=1)
    a = 0.6
    for s, c in [(1, GOAL), (-1, AUX)]:
        p = s * 1.06 * np.array([np.cos(a), np.sin(a)])
        ax.annotate('', xy=p, xytext=(0, 0), arrowprops=dict(arrowstyle='-|>', color=c, lw=2))
        ax.add_patch(_Ci_av(tuple(p), 0.06, fc=c))
    ax.text(0.75, 0.75, r'$\mathbf{k}\uparrow$', fontsize=11, color=GOAL); ax.text(-1.05, -0.85, r'$-\mathbf{k}\downarrow$', fontsize=11, color=AUX)
    ax.text(-0.35, 0.1, 'ים פרמי', fontsize=9)
    ax.set_xlim(-1.4, 1.4); ax.set_ylim(-1.4, 1.4); ax.set_aspect('equal'); ax.axis('off')
    plt.tight_layout()


@fig('Q24-c')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    T = np.linspace(0.001, 0.999, 300)
    ax.plot(T, np.tanh(1.74 * np.sqrt(1 / T - 1)), color=GOAL, lw=2.2)
    ax.set_xlabel(r'$T/T_c$', fontsize=10); ax.set_ylabel(r'$\Delta(T)/\Delta(0)$', fontsize=10); ax.tick_params(labelsize=8); ax.set_xlim(0, 1.05)
    plt.tight_layout()


@fig('Q24-e1')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.8))
    xi = np.linspace(-3, 3, 400); D = 1.0
    a1.plot(xi, np.sqrt(xi ** 2 + D ** 2), color=GOAL, lw=2.2, label='מוליך-על'); a1.plot(xi, np.abs(xi), color=GR, ls='--', label='מתכת רגילה')
    a1.set_xlabel(r'$\xi_k/\Delta$', fontsize=10); a1.set_ylabel(r'$E_k/\Delta$', fontsize=10); a1.legend(fontsize=8, frameon=False); a1.tick_params(labelsize=8)
    E = np.linspace(1.001, 4, 300)
    a2.plot(E, E / np.sqrt(E ** 2 - 1), color=GIVEN, lw=2.2); a2.plot([0, 1], [0, 0], color=GIVEN, lw=2.2); a2.axhline(1, color=GR, ls='--')
    a2.set_ylim(0, 4); a2.set_xlabel(r'$E/\Delta$', fontsize=10); a2.set_ylabel(r'$N(E)/N_0$', fontsize=10); a2.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q24-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    xi = np.linspace(-5, 5, 400); E = np.sqrt(xi ** 2 + 1)
    ax.plot(xi, 0.5 * (1 - xi / E), color=GOAL, lw=2.2, label=r'$v_k^2$')
    ax.plot(xi, 0.5 * (1 + xi / E), color=GIVEN, lw=2.2, label=r'$u_k^2$')
    ax.plot(xi, (xi < 0).astype(float), color=GR, ls=':', lw=1.4)
    ax.set_xlabel(r'$\xi_k/\Delta$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q24-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    x = np.linspace(-2, 5, 400)
    ax.plot(x, np.where(x < 0, 1, np.exp(-x)), color=GOAL, lw=2.4)
    ax.axvspan(0, 5, color=GIVEN, alpha=0.12); ax.text(2.2, 0.8, 'מוליך-על', fontsize=9.5)
    ax.set_xlabel(r'$x/\lambda_L$', fontsize=10); ax.set_ylabel(r'$B/B_0$', fontsize=10); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q24-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    ph = np.linspace(-2 * np.pi, 2 * np.pi, 400)
    ax.plot(ph / np.pi, np.sin(ph), color=GOAL, lw=2.2)
    ax.axhline(0, color=GR, lw=0.6); ax.set_xlabel(r'$\varphi/\pi$', fontsize=10); ax.set_ylabel(r'$I/I_c$', fontsize=10); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q24-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    p = np.linspace(-2, 2, 400)
    ax.plot(p, np.abs(np.cos(np.pi * p)), color=GOAL, lw=2.2)
    ax.set_xlabel(r'$\Phi/\Phi_0$', fontsize=10); ax.set_ylabel(r'$I_{\max}/2I_c$', fontsize=10); ax.tick_params(labelsize=8)
    plt.tight_layout()
