# Quantum course, unit 36: adiabatic quantum computing and quantum annealing
from scipy.linalg import expm as _expm36

_E36 = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2)]


def _ham36(n=5, E=_E36):
    dim = 2 ** n; st = np.arange(dim)
    bits = ((st[:, None] >> np.arange(n)) & 1) * 2 - 1
    HP = np.diag(sum(bits[:, a] * bits[:, b] for a, b in E) + 0.3 * bits[:, 0] + 0.15 * bits[:, 1]).astype(complex)
    HB = np.zeros((dim, dim), complex)
    for i in range(n):
        HB[st, st ^ (1 << i)] += -1.0
    return HB, HP


def _run36(T, steps=None):
    HB, HP = _ham36(); dim = HB.shape[0]
    psi = np.ones(dim, complex) / np.sqrt(dim)
    steps = steps or max(50, int(T * 8))
    dt = T / steps
    for k in range(steps):
        s = (k + 0.5) / steps
        psi = _expm36(-1j * dt * ((1 - s) * HB + s * HP)) @ psi
    return psi


@fig('Q36-a')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    HB, HP = _ham36(); ss = np.linspace(0, 1, 101)
    E = np.array([np.linalg.eigvalsh((1 - s) * HB + s * HP)[:6] for s in ss])
    for j in range(6):
        ax.plot(ss, E[:, j], color=[GOAL, GIVEN, AUX, KEY, INK, GR][j], lw=1.6)
    gap = E[:, 1] - E[:, 0]
    k = np.argmin(gap[5:]) + 5
    ax.annotate('', xy=(ss[k], E[k, 1]), xytext=(ss[k], E[k, 0]), arrowprops=dict(arrowstyle='<->', color=INK))
    ax.text(ss[k] - 0.02, E[k, 0] - 0.45, 'פער מינימלי', fontsize=8.6, ha='right')
    ax.set_xlabel(r'$s=t/T$', fontsize=10); ax.set_ylabel('אנרגיה', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q36-b')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    HB, HP = _ham36(); d = np.real(np.diag(HP)); gs = d == d.min()
    Ts = np.array([0.5, 1, 2, 4, 8, 16, 32, 64, 100])
    P = [np.sum(np.abs(_run36(T)[gs]) ** 2) for T in Ts]
    ax.semilogx(Ts, P, 'o-', color=GOAL, lw=2, ms=5)
    ax.axhline(gs.sum() / len(d), color=GR, ls=':'); ax.text(0.55, gs.sum() / len(d) + 0.03, 'ניחוש אקראי', fontsize=8.6)
    ax.set_xlabel('זמן כולל', fontsize=8.6); ax.set_ylabel('הסתברות לפתרון', fontsize=8.6); ax.tick_params(labelsize=8); ax.set_ylim(0, 1.05)
    plt.tight_layout()


@fig('Q36-c')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.8))
    x = np.linspace(-2, 2, 400); V = (x ** 2 - 1) ** 2 * 2 + 0.25 * x
    ax.plot(x, V, color=INK, lw=1.8)
    ax.annotate('', xy=(-0.9, 0.1), xytext=(0.95, 0.4), arrowprops=dict(arrowstyle='-|>', color=GIVEN, lw=2, connectionstyle='arc3,rad=0.0'))
    ax.annotate('', xy=(-1.0, 0.05), xytext=(1.0, 0.3), arrowprops=dict(arrowstyle='-|>', color=AUX, lw=2, connectionstyle='arc3,rad=0.7'))
    ax.text(-0.2, 0.55, 'מנהור', fontsize=9.5, color=GIVEN); ax.text(-0.35, 2.3, 'קפיצה תרמית', fontsize=9.5, color=AUX)
    ax.set_xticks([]); ax.set_yticks([]); ax.set_ylim(-0.6, 3)
    plt.tight_layout()


@fig('Q36-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    s = np.linspace(0, 1, 400)
    for N, c in [(16, GIVEN), (64, AUX), (1024, GOAL)]:
        ax.plot(s, np.sqrt(1 - 4 * (1 - 1 / N) * s * (1 - s)), color=c, lw=2, label=r'$N=%d$' % N)
    ax.set_xlabel(r'$s$', fontsize=10); ax.set_ylabel('פער', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q36-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    s = np.linspace(0, 1, 300)
    ax.plot(s, 6 * np.exp(-6 * s) - 6 * np.exp(-6), color=GIVEN, lw=2.2, label='שדה רוחבי')
    ax.plot(s, 0.2 + 5 * s ** 2, color=GOAL, lw=2.2, label='בעיה')
    ax.set_xlabel(r'$s$', fontsize=10); ax.set_ylabel('עוצמה', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q36-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    N = np.logspace(1, 8, 100)
    ax.loglog(N, N, color=GIVEN, lw=2.2, label='לוח זמנים אחיד')
    ax.loglog(N, np.sqrt(N), color=GOAL, lw=2.2, label='לוח זמנים מקומי')
    ax.set_xlabel(r'$N$', fontsize=10); ax.set_ylabel('זמן', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q36-y2')
def _():
    f, axs = plt.subplots(1, 2, figsize=(6.6, 2.6), sharey=True)
    HB, HP = _ham36(); d = np.real(np.diag(HP)); gs = d == d.min()
    for ax, T, t in [(axs[0], 1.0, 'מהיר'), (axs[1], 100.0, 'איטי')]:
        p = np.abs(_run36(T)) ** 2
        ax.bar(range(32), p, color=[GOAL if g else GIVEN for g in gs]); ax.set_xticks([]); ax.set_title(t, fontsize=9.5)
    axs[0].set_ylabel('הסתברות', fontsize=8.6)
    plt.tight_layout()


@fig('Q36-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    n = np.arange(4, 41)
    ax.semilogy(n, 2.0 ** (n / 2), color=GOAL, lw=2.2, label='פער מעריכי קטן')
    ax.semilogy(n, n ** 2.0, color=GIVEN, lw=2.2, label='פער פולינומי')
    ax.set_xlabel('מספר קיוביטים', fontsize=8.6); ax.set_ylabel('זמן נדרש', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()
