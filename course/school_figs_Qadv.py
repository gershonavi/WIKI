# Shared helpers for the quantum mechanics course (names suffixed _q to stay unique)


def fd_eigs_q(V, x, k=6):
    """Finite-difference eigenpairs of -1/2 d2/dx2 + V (hbar = m = 1), hard walls at the ends."""
    h = x[1] - x[0]
    n = len(x)
    main = 1.0 / h ** 2 + V
    off = -0.5 / h ** 2 * np.ones(n - 1)
    Hm = np.diag(main) + np.diag(off, 1) + np.diag(off, -1)
    E, U = np.linalg.eigh(Hm)
    U = U / np.sqrt(h)
    for j in range(U.shape[1]):
        i = np.argmax(np.abs(U[:, j]) > 1e-3 * np.abs(U[:, j]).max())
        if U[i, j] < 0:
            U[:, j] *= -1
    return E[:k], U[:, :k]


def levels_q(ax, x, V, E, U, scale=0.35, colors=None, xlim=None, vmax=None, lab=True, fs=8):
    """Draw a potential, its levels as lines, and wave functions offset at their energies."""
    ax.plot(x, V, color=INK, lw=1.6)
    cols = colors or [GIVEN, GOAL, AUX, KEY, '#8250df', GR]
    for j in range(len(E)):
        c = cols[j % len(cols)]
        ax.axhline(E[j], color=c, lw=0.6, ls=':', alpha=0.8)
        ax.plot(x, E[j] + scale * U[:, j] / np.abs(U[:, j]).max(), color=c, lw=1.5)
        if lab:
            ax.text(x[-1], E[j], f'  n={j}', va='center', fontsize=fs, color=c)
    if xlim:
        ax.set_xlim(*xlim)
    if vmax is not None:
        ax.set_ylim(min(V.min(), E.min()) - 0.3 * scale, vmax)
    ax.tick_params(labelsize=7.5)


def bloch_q(ax, vecs, labels=None, cols=None, elev=0.35):
    """2-D projected Bloch sphere with state arrows (oblique projection)."""
    t = np.linspace(0, 2 * np.pi, 200)
    ax.plot(np.cos(t), np.sin(t), color=GR, lw=1.1)
    ax.plot(np.cos(t), elev * np.sin(t), color=GR, lw=0.8, ls=':')
    ax.plot([0, 0], [-1, 1], color=GR, lw=0.6, ls=':')
    ax.text(0, 1.1, r'$|0\rangle$', ha='center', fontsize=10, color=INK)
    ax.text(0, -1.22, r'$|1\rangle$', ha='center', fontsize=10, color=INK)
    cols = cols or [GOAL, GIVEN, AUX, KEY]
    for i, (vx, vy, vz) in enumerate(vecs):
        px, py = vx * 0.95 + vy * 0.45 * 0.0, vz + vy * elev * 0.6
        px = vx - 0.35 * vy
        ax.annotate('', xy=(px, py), xytext=(0, 0),
                    arrowprops=dict(arrowstyle='-|>', color=cols[i % len(cols)], lw=2))
        if labels:
            ax.text(px * 1.12, py * 1.12, labels[i], fontsize=9.5, color=cols[i % len(cols)],
                    ha='center', va='center')
    ax.set_xlim(-1.4, 1.4); ax.set_ylim(-1.35, 1.3); ax.set_aspect('equal'); ax.axis('off')


def circ_q(ax, nq, gates, x0=0.6, dx=1.0, labels=None, fs=9):
    """Simple circuit drawer. gates: list of (col, kind, qubits, text).
    kind: 'g' box on qubit, 'c' control-target (qubits=(ctrl, tgt)), 'm' measurement, 'cz' (two dots)."""
    ncol = max(g[0] for g in gates) + 1 if gates else 1
    x1 = x0 + ncol * dx + 0.3
    for q in range(nq):
        y = nq - 1 - q
        ax.plot([x0 - 0.3, x1], [y, y], color=INK, lw=1.0)
        if labels:
            ax.text(x0 - 0.45, y, labels[q], ha='right', va='center', fontsize=fs, color=INK)
    for col, kind, qs, txt in gates:
        x = x0 + col * dx + 0.4
        if kind == 'g':
            y = nq - 1 - qs
            ax.add_patch(_Re_av((x - 0.28, y - 0.28), 0.56, 0.56, fc='white', ec=GIVEN, lw=1.3, zorder=3))
            ax.text(x, y, txt, ha='center', va='center', fontsize=fs, color=INK, zorder=4)
        elif kind == 'G':  # multi-qubit box
            ys = [nq - 1 - q for q in qs]
            ax.add_patch(_Re_av((x - 0.32, min(ys) - 0.32), 0.64, max(ys) - min(ys) + 0.64,
                                fc='white', ec=KEY, lw=1.3, zorder=3))
            ax.text(x, (min(ys) + max(ys)) / 2, txt, ha='center', va='center', fontsize=fs, color=INK, zorder=4)
        elif kind in ('c', 'cz'):
            yc, yt = nq - 1 - qs[0], nq - 1 - qs[1]
            ax.plot([x, x], [yc, yt], color=INK, lw=1.1, zorder=2)
            ax.add_patch(_Ci_av((x, yc), 0.09, fc=INK, ec=INK, zorder=3))
            if kind == 'c':
                ax.add_patch(_Ci_av((x, yt), 0.2, fc='white', ec=INK, lw=1.1, zorder=3))
                ax.plot([x - 0.2, x + 0.2], [yt, yt], color=INK, lw=1.1, zorder=4)
                ax.plot([x, x], [yt - 0.2, yt + 0.2], color=INK, lw=1.1, zorder=4)
            else:
                ax.add_patch(_Ci_av((x, yt), 0.09, fc=INK, ec=INK, zorder=3))
        elif kind == 'm':
            y = nq - 1 - qs
            ax.add_patch(_Re_av((x - 0.28, y - 0.25), 0.56, 0.5, fc='#f6f8fa', ec=INK, lw=1.1, zorder=3))
            t = np.linspace(np.pi * 0.15, np.pi * 0.85, 30)
            ax.plot(x + 0.18 * np.cos(t), y - 0.12 + 0.18 * np.sin(t), color=INK, lw=0.9, zorder=4)
            ax.plot([x, x + 0.15], [y - 0.12, y + 0.12], color=INK, lw=0.9, zorder=4)
    ax.set_xlim(x0 - 1.2, x1 + 0.2); ax.set_ylim(-0.7, nq - 0.3); ax.axis('off')
