# P vs NP course, background 1: growth rates


@cfig('CR01-a')
def _():
    f, ax = plt.subplots(figsize=(6.6, 3.8))
    n = np.linspace(2, 100, 400)
    for y, lab, c in [(np.log2(n), r'$\log_2 n$', GR), (n, r'$n$', INK), (n * np.log2(n), r'$n\log_2 n$', AUX), (n ** 2, r'$n^2$', GIVEN),
                      (n ** 3, r'$n^3$', KEY), (2.0 ** n, r'$2^n$', GOAL)]:
        ax.semilogy(n, y, color=c, lw=2.2)
        k = -1 if lab != r'$2^n$' else np.argmax(y > 3e13)
        ax.text(n[k] + 1.2, min(y[k], 2e13), lab, color=c, fontsize=11, va='center')
    ax.set_ylim(1, 1e14); ax.set_xlim(2, 100); ax.set_xlabel('גודל הקלט n', fontsize=10); ax.set_ylabel('מספר הצעדים', fontsize=10); ax.tick_params(labelsize=9)


@cfig('CR01-b')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.4))
    n = np.linspace(0, 20, 300)
    ax.plot(n, 3 * n ** 2 + 10 * n + 5, color=GOAL, lw=2.3, label=r'$3n^2+10n+5$')
    ax.plot(n, 4 * n ** 2, color=GIVEN, lw=2.3, label=r'$4n^2$')
    ax.plot(n, 3 * n ** 2, color=GR, lw=1.6, ls='--', label=r'$3n^2$')
    ax.axvline(11, color=AUX, lw=1.4, ls=':'); ax.text(11.3, 60, r'$n_0=11$', color=AUX, fontsize=12)
    ax.set_xlim(0, 20); ax.set_ylim(0, 1600); ax.set_xlabel('n', fontsize=10); ax.legend(frameon=False, fontsize=11); ax.tick_params(labelsize=9)


@cfig('CR01-c')
def _():
    ax = cx_ax(7.4, 3.5, (-0.2, 13.2), (-0.5, 4.6))
    def rec(n, x0, x1, d, par):
        x, y = (x0 + x1) / 2, 4.1 - d
        if par: ax.plot([par[0], x], [par[1], y], color=GR, lw=1.3, zorder=1)
        leaf = n <= 1
        ax.add_patch(_Ci_c((x, y), 0.27, fc='#dff3e4' if leaf else 'white', ec=AUX if leaf else INK, lw=1.4, zorder=3))
        ax.text(x, y, str(n), ha='center', va='center', fontsize=11, zorder=4)
        if not leaf:
            F = [1, 1, 2, 3, 5, 8]; m = x0 + (x1 - x0) * F[n - 1] / F[n]
            rec(n - 1, x0, m, d + 1, (x, y)); rec(n - 2, m, x1, d + 1, (x, y))
    rec(5, 0, 13, 0, None)


@cfig('CR01-d')
def _():
    f, ax = plt.subplots(figsize=(6.6, 3.7))
    n = np.linspace(4, 400, 500); L = np.log2(n)
    for y, lab, c in [(n, r'$2^{n}$', GOAL), (n / 2, r'$2^{n/2}$', KEY), (n / L, r'$2^{n/\log n}$', GIVEN), (np.sqrt(n), r'$2^{\sqrt{n}}$', AUX), (L ** 2 / 2, r'$n^{(\log n)/2}$', '#8250df'), (3 * L, r'$n^3$', INK)]:
        ax.plot(n, y, color=c, lw=2.2)
        k = -1 if y[-1] < 130 else np.argmax(y > 128)
        dy = {r'$2^{n/\log n}$': 4, r'$n^{(\log n)/2}$': -1, r'$n^3$': -2, r'$2^{\sqrt{n}}$': -8}.get(lab, 0)
        ax.text(n[k] + 5, y[k] + dy, lab, color=c, fontsize=11.5, va='center')
    ax.set_ylim(0, 135); ax.set_xlim(4, 400); ax.set_xlabel('n', fontsize=10); ax.set_ylabel('לוגריתם של מספר הצעדים (בסיס 2)', fontsize=9.5); ax.tick_params(labelsize=9)
