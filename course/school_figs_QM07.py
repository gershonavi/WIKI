# Quantum course, math lesson M7: linear algebra


def _arr7(ax, v, c, lab=None, o=(0, 0), fs=11, off=(0.08, 0.08)):
    ax.annotate('', xy=(o[0] + v[0], o[1] + v[1]), xytext=o, arrowprops=dict(arrowstyle='-|>', color=c, lw=2))
    if lab:
        ax.text(o[0] + v[0] + off[0], o[1] + v[1] + off[1], lab, color=c, fontsize=fs)


def _sq7(ax, lim=1.6):
    ax.set_xlim(-lim, lim); ax.set_ylim(-lim, lim); ax.set_aspect('equal')
    ax.axhline(0, color=GR, lw=0.6); ax.axvline(0, color=GR, lw=0.6); ax.tick_params(labelsize=7)


@fig('QM07-a')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 3.2))
    v = np.array([1.0, 0.6])
    for ax, th, ttl in [(a1, 0, 'בסיס א'), (a2, np.pi / 3, 'בסיס ב')]:
        _sq7(ax)
        e1 = np.array([np.cos(th), np.sin(th)]); e2 = np.array([-np.sin(th), np.cos(th)])
        _arr7(ax, e1, GR); _arr7(ax, e2, GR)
        c1, c2 = v @ e1, v @ e2
        ax.plot([0, c1 * e1[0], v[0]], [0, c1 * e1[1], v[1]], color=AUX, ls='--', lw=1.2)
        _arr7(ax, v, GOAL, r'$|v\rangle$')
        ax.set_title(ttl, fontsize=9)
        ax.text(-1.5, -1.4, r'$(%.2f,\ %.2f)$' % (c1, c2), fontsize=10, color=GOAL)
    plt.tight_layout()


@fig('QM07-b')
def _():
    f, ax = plt.subplots(figsize=(4.2, 3.6))
    A = np.array([[2.0, 0.8], [0.8, 1.0]])
    t = np.linspace(0, 2 * np.pi, 300); C = np.vstack([np.cos(t), np.sin(t)])
    ax.plot(C[0], C[1], color=GR, lw=1.2); D = A @ C; ax.plot(D[0], D[1], color=GIVEN, lw=2)
    w, U = np.linalg.eigh(A)
    for k in range(2):
        _arr7(ax, w[k] * U[:, k] * np.sign(U[0, k] + 1e-9), GOAL, r'$\lambda_%d=%.2f$' % (k + 1, w[k]), fs=9)
    _sq7(ax, 2.6)
    plt.tight_layout()


@fig('QM07-c')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 3.2))
    th = 0.6; R = np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]])
    t = np.linspace(0, 2 * np.pi, 300); C = np.vstack([np.cos(t), np.sin(t)])
    a1.plot(C[0], C[1], color=GIVEN, lw=2)
    for v, c in [(np.array([1, 0.0]), AUX), (np.array([0.3, 0.95]), GOAL)]:
        _arr7(a1, v, c); _arr7(a1, R @ v, c)
        a1.plot([v[0], (R @ v)[0]], [v[1], (R @ v)[1]], color=c, ls=':', lw=1)
    _sq7(a1, 1.4); a1.set_title('אורכים וזוויות נשמרים', fontsize=9)
    a2.plot(np.cos(t), np.sin(t), color=GR, lw=1)
    rng = np.random.default_rng(3); M = rng.normal(size=(6, 6)) + 1j * rng.normal(size=(6, 6))
    Q, _ = np.linalg.qr(M); ev = np.linalg.eigvals(Q)
    a2.plot(ev.real, ev.imag, 'o', color=GOAL, ms=7)
    _sq7(a2, 1.4); a2.set_title('ערכים עצמיים על מעגל היחידה', fontsize=9)
    a2.set_xlabel('Re', fontsize=8); a2.set_ylabel('Im', fontsize=8)
    plt.tight_layout()


@fig('QM07-e1')
def _():
    f, ax = plt.subplots(figsize=(4.2, 3.6))
    A = np.array([[2.0, 1.0], [1.0, 2.0]])
    t = np.linspace(0, 2 * np.pi, 300); C = np.vstack([np.cos(t), np.sin(t)])
    ax.plot(C[0], C[1], color=GR, lw=1.2); D = A @ C; ax.plot(D[0], D[1], color=GIVEN, lw=2)
    s = 1 / np.sqrt(2)
    _arr7(ax, (3 * s, 3 * s), GOAL, r'$3$', fs=11); _arr7(ax, (s, -s), AUX, r'$1$', fs=11)
    _sq7(ax, 3.2)
    plt.tight_layout()


@fig('QM07-e2')
def _():
    f, axs = plt.subplots(1, 5, figsize=(6.6, 1.9), gridspec_kw={'width_ratios': [1, 0.25, 1, 0.25, 1]})
    A = np.array([[2.0, 1.0], [1.0, 2.0]])
    P1 = 0.5 * np.array([[1, 1], [1, 1]]); P2 = 0.5 * np.array([[1, -1], [-1, 1]])
    for ax, M, ttl in [(axs[0], A, r'$A$'), (axs[2], 3 * P1, r'$3P_1$'), (axs[4], P2, r'$1\cdot P_2$')]:
        ax.imshow(M, cmap='RdBu_r', vmin=-3, vmax=3)
        for i in range(2):
            for j in range(2):
                ax.text(j, i, f'{M[i, j]:g}', ha='center', va='center', fontsize=10)
        ax.set_xticks([]); ax.set_yticks([]); ax.set_title(ttl, fontsize=10)
    for ax, s in [(axs[1], '='), (axs[3], '+')]:
        ax.axis('off'); ax.text(0.5, 0.5, s, fontsize=18, ha='center', va='center')
    plt.tight_layout()


@fig('QM07-y1')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 3.0))
    v1 = np.array([1.2, 0.3]); v2 = np.array([0.7, 1.0])
    _sq7(a1, 1.5); _arr7(a1, v1, GIVEN, r'$v_1$'); _arr7(a1, v2, AUX, r'$v_2$')
    a1.set_title('לפני', fontsize=9)
    e1 = v1 / np.linalg.norm(v1); p = (v2 @ e1) * e1; u2 = v2 - p; e2 = u2 / np.linalg.norm(u2)
    _sq7(a2, 1.5); _arr7(a2, v2, GR, r'$v_2$'); _arr7(a2, p, GR)
    a2.plot([p[0], v2[0]], [p[1], v2[1]], color=GR, ls=':', lw=1)
    _arr7(a2, e1, GIVEN, r'$e_1$'); _arr7(a2, e2, GOAL, r'$e_2$')
    a2.set_title('אחרי', fontsize=9)
    plt.tight_layout()


@fig('QM07-y2')
def _():
    f, ax = plt.subplots(figsize=(4.0, 3.6))
    t = np.linspace(0, 2 * np.pi, 300); ax.plot(np.cos(t), np.sin(t), color=GR, lw=1)
    for z, lab in [(1, r'$+1$'), (-1, r'$-1$'), (1j, r'$+i$'), (-1j, r'$-i$')]:
        ax.plot(z.real if isinstance(z, complex) else z, z.imag if isinstance(z, complex) else 0, 'o', color=GOAL, ms=9)
        zz = complex(z); ax.text(zz.real * 1.25 - 0.1, zz.imag * 1.25 - 0.05, lab, fontsize=10)
    _sq7(ax, 1.5)
    plt.tight_layout()


@fig('QM07-y3')
def _():
    f, axs = plt.subplots(1, 4, figsize=(6.6, 2.0))
    s = 1 / np.sqrt(2); U = np.array([[s, s], [s, -s]])
    A = U @ np.diag([3, 1]) @ U.T; B = U @ np.diag([-1, 2]) @ U.T
    for ax, M, ttl in [(axs[0], A, r'$A$'), (axs[1], B, r'$B$'), (axs[2], U.T @ A @ U, r'$U^\dagger AU$'), (axs[3], U.T @ B @ U, r'$U^\dagger BU$')]:
        ax.imshow(M, cmap='RdBu_r', vmin=-3, vmax=3)
        for i in range(2):
            for j in range(2):
                ax.text(j, i, f'{M[i, j] + 0:.1f}'.replace('-0.0', '0.0'), ha='center', va='center', fontsize=9)
        ax.set_xticks([]); ax.set_yticks([]); ax.set_title(ttl, fontsize=10)
    plt.tight_layout()
