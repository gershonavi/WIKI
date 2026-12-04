# Quantum course, unit 35: quantum simulation
from scipy.linalg import expm as _expm35


def _tfim_terms35(N, J=1.0, h=1.0):
    dim = 2 ** N; st = np.arange(dim)
    bits = ((st[:, None] >> np.arange(N)) & 1) * 2 - 1
    Hzz = np.diag(-J * sum(bits[:, i] * bits[:, i + 1] for i in range(N - 1))).astype(complex)
    Hx = np.zeros((dim, dim), complex)
    for i in range(N):
        Hx[st, st ^ (1 << i)] += -h
    return Hzz, Hx, bits


@fig('Q35-a')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    A, B, _b = _tfim_terms35(4); H = A + B; t = 2.0; U = _expm35(-1j * H * t)
    rs = np.array([1, 2, 4, 8, 16, 32, 64]); e1 = []; e2 = []
    for r in rs:
        dt = t / r
        S1 = np.linalg.matrix_power(_expm35(-1j * A * dt) @ _expm35(-1j * B * dt), r)
        S2 = np.linalg.matrix_power(_expm35(-1j * A * dt / 2) @ _expm35(-1j * B * dt) @ _expm35(-1j * A * dt / 2), r)
        e1.append(np.linalg.norm(S1 - U, 2)); e2.append(np.linalg.norm(S2 - U, 2))
    ax.loglog(rs, e1, 'o-', color=GIVEN, lw=2, label='סדר ראשון')
    ax.loglog(rs, e2, 's-', color=GOAL, lw=2, label='סדר שני')
    ax.set_xlabel('מספר צעדים', fontsize=8.6); ax.set_ylabel('שגיאה', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q35-b')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.8))
    N = 6; A, B, bits = _tfim_terms35(N, 1.0, 1.0); H = A + B
    psi0 = np.zeros(2 ** N, complex); psi0[-1] = 1.0
    ts = np.linspace(0, 4, 81); z0 = bits[:, 0]
    ex = [np.real(np.vdot(p, z0 * p)) for p in [_expm35(-1j * H * t) @ psi0 for t in ts]]
    ax.plot(ts, ex, color=GR, lw=3.5, alpha=0.7, label='מדויק')
    dt = 0.2; UA = _expm35(-1j * A * dt); UB = _expm35(-1j * B * dt); p = psi0.copy(); tr = [np.real(np.vdot(p, z0 * p))]; tt = [0]
    for k in range(20):
        p = UB @ (UA @ p); tr.append(np.real(np.vdot(p, z0 * p))); tt.append((k + 1) * dt)
    ax.plot(tt, tr, 'o', color=GOAL, ms=4, label='טרוטר')
    ax.set_xlabel(r'$Jt$', fontsize=10); ax.set_ylabel(r'$\langle\sigma^z_1\rangle$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q35-c')
def _():
    f, ax = plt.subplots(figsize=(6.4, 2.8))
    ax.axis('off'); ax.set_xlim(-0.8, 7.6); ax.set_ylim(-0.6, 5.6)
    N = 6
    for q in range(N):
        ax.plot([-0.4, 7.2], [q, q], color=INK, lw=1)
    for layer in range(4):
        off = layer % 2
        for q in range(off, N - 1, 2):
            ax.add_patch(_Re_av((0.3 + layer * 1.7, q - 0.2), 1.0, 1.4, fc=[GIVEN, AUX][off], alpha=0.5, ec=INK, lw=0.8))
    ax.text(3.6, 5.5, 'שכבות של שערים מקומיים', ha='center', fontsize=9)
    plt.tight_layout()


@fig('Q35-e1')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    R = np.linspace(0.45, 3.0, 300); D, a, re = 4.75, 1.94, 0.741
    Eex = D * (1 - np.exp(-a * (R - re))) ** 2 - D
    Ehf = Eex + 0.55 * (1 - np.exp(-1.2 * (R - 0.45)) ) * (R > 0.45) * (1 + 0.6 * np.clip(R - 0.74, 0, None)) 
    ax.plot(R, Eex, color=GOAL, lw=2.2, label='מדויק')
    ax.plot(R, Ehf, color=GIVEN, lw=2, ls='--', label='הרטרי–פוק (המחשה)')
    ax.set_ylim(-5, 1.5); ax.set_xlabel('מרחק באנגסטרם', fontsize=8.6); ax.set_ylabel('אנרגיה', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q35-e2')
def _():
    f, ax = plt.subplots(figsize=(6.4, 2.4))
    ax.axis('off'); ax.set_xlim(-0.5, 9.5); ax.set_ylim(-0.8, 1.6)
    for j in range(9):
        lab, c = ('Z', GIVEN) if j < 5 else (('σ', GOAL) if j == 5 else ('I', GR))
        ax.add_patch(_Re_av((j, 0), 0.8, 0.8, fc=c, alpha=0.4, ec=INK, lw=0.8)); ax.text(j + 0.4, 0.4, lab, ha='center', va='center', fontsize=11)
        ax.text(j + 0.4, -0.35, str(j + 1), ha='center', fontsize=8)
    ax.text(2.4, 1.2, 'מחרוזת יורדן–וינגר', ha='center', fontsize=9, color=GIVEN)
    plt.tight_layout()


@fig('Q35-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    n = np.arange(4, 101)
    ax.semilogy(n, 2.0 ** n, color=GIVEN, lw=2.2, label='ליכסון מדויק, קלאסי')
    ax.semilogy(n, n ** 4.0, color=GOAL, lw=2.2, label='סימולציה קוונטית')
    ax.set_xlabel('מספר אורביטלים', fontsize=8.6); ax.set_ylabel('עלות (סדר גודל)', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    ax.set_ylabel('סדר גודל של עלות', fontsize=8.6)
    plt.tight_layout()


@fig('Q35-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    r = np.logspace(0, 3, 50)
    ax.loglog(r, 1 / r, color=GIVEN, lw=2.2, label=r'$\propto 1/r$')
    ax.loglog(r, 0.3 / r ** 2, color=GOAL, lw=2.2, label=r'$\propto 1/r^2$')
    ax.set_xlabel('מספר צעדים', fontsize=8.6); ax.set_ylabel('שגיאה', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q35-y3')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.7))
    N = 6; A, B, bits = _tfim_terms35(N, 1.0, 0.7); H = A + B
    E, V = np.linalg.eigh(H)
    psi = np.zeros(2 ** N, complex); psi[0] = 1.0
    c = np.abs(V.conj().T @ psi) ** 2
    ts = np.linspace(0, 30, 600)
    sig = np.array([np.sum(c * np.exp(-1j * E * t)) for t in ts])
    a1.plot(ts, sig.real, color=GIVEN, lw=1); a1.set_xlabel(r'$t$', fontsize=10); a1.set_ylabel(r'${\rm Re}\langle\psi|e^{-iHt}|\psi\rangle$', fontsize=9); a1.tick_params(labelsize=8)
    w = np.fft.fftfreq(len(ts), ts[1] - ts[0]) * 2 * np.pi
    S = np.abs(np.fft.fft(sig * np.hanning(len(ts))))
    m = (w > 0) & (w < 10)
    a2.plot(w[m], S[m], color=GOAL, lw=1.6)
    for e in E[c > 0.02]:
        a2.axvline(-e, color=GR, ls=':', lw=0.8)
    a2.set_xlabel(r'$-E$', fontsize=10); a2.set_yticks([]); a2.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q35-y4')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    n = np.arange(2, 41)
    ax.semilogy(n, 4.0 ** n, color=GIVEN, lw=2.2, label='אוניטרי כללי')
    ax.semilogy(n, 20.0 * n * 50, color=GOAL, lw=2.2, label='טרוטר להמילטוניאן מקומי')
    ax.set_xlabel('מספר קיוביטים', fontsize=8.6); ax.set_ylabel('מספר שערים', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()
