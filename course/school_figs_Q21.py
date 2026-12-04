# Quantum course, unit 21: second quantization
from math import comb as _cb21


@fig('Q21-a')
def _():
    f, ax = plt.subplots(figsize=(6.4, 2.8))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(0, 3.2)
    occ = [2, 0, 1, 3, 0, 1]
    for k, n in enumerate(occ):
        x = 0.8 + k * 1.4
        ax.add_patch(_Re_av((x, 0.6), 1.0, 1.8, fc='white', ec=INK, lw=1.2))
        for j in range(n):
            ax.add_patch(_Ci_av((x + 0.5, 0.95 + j * 0.45), 0.17, fc=GIVEN))
        ax.text(x + 0.5, 0.25, r'$n_%d=%d$' % (k + 1, n), ha='center', fontsize=10)
    ax.text(5.0, 2.8, r'$|2,0,1,3,0,1\rangle$', ha='center', fontsize=12, color=GOAL)
    plt.tight_layout()


@fig('Q21-b')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 3.0))
    for ax, ttl, N in [(a1, 'בוזונים', 5), (a2, 'פרמיונים', 2)]:
        ax.axis('off'); ax.set_xlim(0, 4); ax.set_ylim(-0.4, 5.2); ax.set_title(ttl, fontsize=9.5)
        for n in range(N):
            ax.plot([1, 3], [n, n], color=INK, lw=1.6); ax.text(0.7, n, r'$|%d\rangle$' % n, ha='right', va='center', fontsize=10)
        for n in range(N - 1):
            ax.annotate('', xy=(1.6, n + 0.9), xytext=(1.6, n + 0.1), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=1.6))
            ax.annotate('', xy=(2.4, n + 0.1), xytext=(2.4, n + 0.9), arrowprops=dict(arrowstyle='-|>', color=GIVEN, lw=1.6))
    a1.text(2, 4.6, '...', ha='center', fontsize=14)
    a2.text(2, 2.0, r'$c^\dagger c^\dagger=0$', ha='center', fontsize=11, color=GOAL)
    plt.tight_layout()


@fig('Q21-c')
def _():
    f, ax = plt.subplots(figsize=(6.4, 2.4))
    ax.axis('off'); ax.set_xlim(-0.5, 9.5); ax.set_ylim(-1.2, 1.6)
    for i in range(8):
        ax.add_patch(_Ci_av((i * 1.2, 0), 0.22, fc=GR, alpha=0.6))
        ax.text(i * 1.2, -0.55, f'{i + 1}', ha='center', fontsize=9)
    ax.add_patch(_Ci_av((3 * 1.2, 0), 0.12, fc=GIVEN))
    ax.annotate('', xy=(4 * 1.2 - 0.25, 0.25), xytext=(3 * 1.2 + 0.15, 0.25), arrowprops=dict(arrowstyle='-|>', color=GOAL, connectionstyle='arc3,rad=-0.5', lw=1.6))
    ax.annotate('', xy=(2 * 1.2 + 0.25, 0.25), xytext=(3 * 1.2 - 0.15, 0.25), arrowprops=dict(arrowstyle='-|>', color=GOAL, connectionstyle='arc3,rad=0.5', lw=1.6))
    ax.text(3.6, 1.1, r'$-t\,c_{i+1}^\dagger c_i$', fontsize=11, color=GOAL, ha='center')
    plt.tight_layout()


@fig('Q21-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    k = np.linspace(-np.pi, np.pi, 300)
    ax.plot(k, -2 * np.cos(k), color=GIVEN, lw=2)
    N = 12; kk = 2 * np.pi * np.arange(-N // 2 + 1, N // 2 + 1) / N
    ax.plot(kk, -2 * np.cos(kk), 'o', color=GOAL, ms=6)
    ax.set_xlabel(r'$ka$', fontsize=10); ax.set_ylabel(r'$E/t$', fontsize=10); ax.tick_params(labelsize=8)
    ax.set_xticks([-np.pi, 0, np.pi]); ax.set_xticklabels([r'$-\pi$', '0', r'$\pi$'])
    plt.tight_layout()


@fig('Q21-e2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    U = np.linspace(0, 12, 300); t = 1.0
    ax.plot(U, (U - np.sqrt(U ** 2 + 16 * t ** 2)) / 2, color=GIVEN, lw=2.2, label='סינגלט (יסוד)')
    ax.plot(U, 0 * U, color=GOAL, lw=2.2, label='טריפלט')
    ax.plot(U, U, color=GR, lw=1.4, ls='--'); ax.plot(U, (U + np.sqrt(U ** 2 + 16 * t ** 2)) / 2, color=GR, lw=1.4, ls='--')
    ax.plot(U[U > 3], -4 / U[U > 3], color=AUX, lw=1.2, ls=':', label=r'$-4t^2/U$')
    ax.set_xlabel(r'$U/t$', fontsize=10); ax.set_ylabel(r'$E/t$', fontsize=10); ax.set_ylim(-2.5, 3); ax.legend(fontsize=8.5, frameon=False, loc='upper left'); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q21-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    M = 20; N = np.arange(0, 21)
    ax.semilogy(N, [_cb21(n + M - 1, n) for n in N], 'o-', color=GIVEN, ms=4, label='בוזונים')
    ax.semilogy(N, [max(_cb21(M, n), 0.5) for n in N], 's-', color=GOAL, ms=4, label='פרמיונים')
    ax.set_xlabel(r'$N$', fontsize=10); ax.set_ylabel('ממד המרחב', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q21-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    d = np.logspace(-8, -5.5, 200)
    P = np.pi ** 2 * 1.0546e-34 * 3e8 / (240 * d ** 4)
    ax.loglog(d * 1e9, P, color=GOAL, lw=2.2)
    ax.set_xlabel('מרחק בננומטרים', fontsize=8.6); ax.set_ylabel('לחץ בפסקל', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q21-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    U = np.linspace(0, 16, 300); t = 1.0
    E0 = (U - np.sqrt(U ** 2 + 16)) / 2
    a = 4 * t / (U - 2 * E0 + 1e-12)  # ratio of covalent to ionic amplitude
    D = 1 / (1 + (U / 4 + np.sqrt(U ** 2 / 16 + 1)) ** 2 / 1.0)
    ax.plot(U, D, color=GOAL, lw=2.2); ax.axhline(0.5, color=GR, ls=':')
    ax.set_xlabel(r'$U/t$', fontsize=10); ax.set_ylabel('הסתברות לאכלוס כפול', fontsize=8.6); ax.tick_params(labelsize=8); ax.set_ylim(0, 0.55)
    plt.tight_layout()
