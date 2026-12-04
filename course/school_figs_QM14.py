# Quantum course, math lesson M14: tensor products and partial trace


def _hm14(ax, M, ttl, fmt='%.2f', vmax=1.0, fs=8):
    ax.imshow(M, cmap='RdBu_r', vmin=-vmax, vmax=vmax)
    n, m = M.shape
    for i in range(n):
        for j in range(m):
            if abs(M[i, j]) > 1e-9:
                ax.text(j, i, (fmt % M[i, j]).rstrip('0').rstrip('.') if '.' in (fmt % M[i, j]) else fmt % M[i, j], ha='center', va='center', fontsize=fs, color='white' if abs(M[i, j]) > 0.6 * vmax else INK)
    ax.set_xticks([]); ax.set_yticks([]); ax.set_title(ttl, fontsize=10)


@fig('QM14-a')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(0, 3.4)
    for i, s in enumerate([r'$|0\rangle$', r'$|1\rangle$']):
        ax.text(0.6, 2.4 - i * 1.0, s, fontsize=11, va='center', color=GIVEN)
    for j, s in enumerate([r'$|a\rangle$', r'$|b\rangle$', r'$|c\rangle$']):
        ax.text(2.3 + j * 0.0, 2.6 - j * 0.7, s, fontsize=11, va='center', color=AUX)
    ax.text(1.4, 1.9, r'$\otimes$', fontsize=14); ax.text(3.0, 1.9, '=', fontsize=14)
    labs = [[r'$|0a\rangle$', r'$|0b\rangle$', r'$|0c\rangle$'], [r'$|1a\rangle$', r'$|1b\rangle$', r'$|1c\rangle$']]
    for i in range(2):
        for j in range(3):
            ax.add_patch(_Re_av((3.8 + j * 1.3, 2.0 - i * 1.0), 1.1, 0.8, fc=GOAL, alpha=0.18, ec=GOAL))
            ax.text(4.35 + j * 1.3, 2.4 - i * 1.0, labs[i][j], ha='center', va='center', fontsize=10)
    ax.text(5.9, 0.4, r'$2\times3=6$', ha='center', fontsize=11)
    plt.tight_layout()


@fig('QM14-b')
def _():
    f, axs = plt.subplots(1, 3, figsize=(6.6, 2.4), gridspec_kw={'width_ratios': [1, 1, 2]})
    A = np.array([[1, 2], [0, -1]]) / 2; B = np.array([[0, 1], [1, 0]])
    _hm14(axs[0], A, r'$A$', '%.1f'); _hm14(axs[1], B, r'$B$', '%.0f'); _hm14(axs[2], np.kron(A, B), r'$A\otimes B$', '%.1f')
    for x in (1.5,):
        axs[2].axhline(x, color=INK, lw=0.6); axs[2].axvline(x, color=INK, lw=0.6)
    plt.tight_layout()


@fig('QM14-c')
def _():
    f, axs = plt.subplots(1, 2, figsize=(5.6, 2.8))
    s = 1 / np.sqrt(2)
    P = np.outer([np.cos(0.5), np.sin(0.5)], [s, s])
    Bl = np.array([[s, 0], [0, s]])
    _hm14(axs[0], P, 'מכפלה: דרגה 1'); _hm14(axs[1], Bl, 'בל: דרגה 2')
    for ax in axs:
        ax.set_xlabel('קיוביט ב', fontsize=8.6); ax.set_ylabel('קיוביט א', fontsize=8.6)
    plt.tight_layout()


@fig('QM14-e1')
def _():
    f, axs = plt.subplots(1, 3, figsize=(6.6, 2.5), gridspec_kw={'width_ratios': [2, 0.4, 1]})
    v = np.array([1, 0, 0, 1]) / np.sqrt(2); rho = np.outer(v, v)
    _hm14(axs[0], rho, r'$|\Phi^+\rangle\langle\Phi^+|$', '%.1f')
    axs[1].axis('off'); axs[1].text(0.5, 0.5, r'$\mathrm{Tr}_B$', ha='center', va='center', fontsize=12)
    _hm14(axs[2], np.eye(2) / 2, r'$\rho_A$', '%.1f')
    plt.tight_layout()


@fig('QM14-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    rng = np.random.default_rng(4)
    M = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4)); M /= np.linalg.norm(M)
    sv = np.linalg.svd(M, compute_uv=False)
    ax.bar(np.arange(4) - 0.18, sv ** 2, 0.36, color=GOAL, label='מצב אקראי')
    ax.bar(np.arange(4) + 0.18, [1, 0, 0, 0], 0.36, color=GIVEN, label='מצב מכפלה')
    ax.set_xticks(range(4)); ax.set_xlabel(r'$i$', fontsize=10); ax.set_ylabel(r'$\lambda_i^2$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM14-y1')
def _():
    f, ax = plt.subplots(figsize=(3.6, 3.4))
    C = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]])
    _hm14(ax, C, 'CNOT', '%.0f', fs=10)
    ax.set_xticks(range(4)); ax.set_xticklabels(['00', '01', '10', '11'], fontsize=8); ax.set_yticks(range(4)); ax.set_yticklabels(['00', '01', '10', '11'], fontsize=8)
    plt.tight_layout()


@fig('QM14-y2')
def _():
    f, ax = plt.subplots(figsize=(4.4, 4.0))
    t = np.linspace(0, 2 * np.pi, 300)
    ax.fill(np.cos(t), np.sin(t), color=GIVEN, alpha=0.12); ax.plot(np.cos(t), np.sin(t), color=GIVEN, lw=2)
    for (x, y), lab, c in [((0.0, 1.0), 'טהור', GOAL), ((0.45, 0.25), 'מעורב', AUX), ((0, 0), r'$I/2$', INK)]:
        ax.plot(x, y, 'o', color=c, ms=7); ax.text(x + 0.07, y + 0.05, lab, fontsize=9.5, color=c)
    ax.set_xlim(-1.3, 1.3); ax.set_ylim(-1.3, 1.3); ax.set_aspect('equal'); ax.axis('off')
    ax.text(-0.9, -1.2, 'חתך של כדור בלוך', fontsize=8.6)
    plt.tight_layout()


@fig('QM14-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    n = np.arange(1, 61)
    ax.semilogy(n, 16 * 2.0 ** n, color=GOAL, lw=2.2)
    for b, lab in [(16e9, 'מחשב נייד'), (1e15 * 16, 'מחשב-על')]:
        ax.axhline(b, color=GR, ls=':'); ax.text(2, b * 2, lab, fontsize=8.6)
    ax.set_xlabel('מספר קיוביטים', fontsize=8.6); ax.set_ylabel('זיכרון בבתים', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()
