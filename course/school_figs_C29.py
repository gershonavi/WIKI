# P vs NP course, unit 29: exponential algorithms for k-SAT


@cfig('C29-a')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.2)); n = np.arange(0, 101)
    for b, t, c, y in ((2, '2', INK, 0), (1.839, '1.839', GR, -2), (1.587, '1.588', AUX, 0), (1.3334, '1.334', KEY, 1.2), (1.3071, '1.308', GIVEN, -1.6)):
        ax.plot(n, n * math.log10(b), color=c, lw=2.1); ax.text(101.5, 100 * math.log10(b) + y * .55, t + '$^n$', fontsize=11, color=c, va='center')
    ax.axhline(math.log10(86400 * 1e9), color=GOAL, ls='--', lw=1.1); ax.text(1, math.log10(86400 * 1e9) + .5, 'יממה במיליארד צעדים לשנייה', fontsize=9.5, color=GOAL)
    ax.set_xlim(0, 112); ax.set_yticks([0, 10, 20, 30]); ax.set_yticklabels(['1', '$10^{10}$', '$10^{20}$', '$10^{30}$']); ax.set_xlabel('מספר המשתנים', fontsize=10); ax.set_ylabel('מספר הצעדים', fontsize=10); ax.tick_params(labelsize=9.5)


@cfig('C29-b')
def _():
    ax = cx_ax(7.0, 2.3, (-.8, 12.6), (-1.5, 2.2))
    X = [0, 2.6, 5.2, 7.8, 10.4]
    for i, x in enumerate(X):
        ax.add_patch(_Ci_c((x, 0), .55, fc=AUX if i == 0 else 'white', ec=INK, lw=1.4, zorder=4)); ax.text(x, 0, str(i), ha='center', va='center', fontsize=13, zorder=5, color='white' if i == 0 else INK)
        if i:
            cx_arr(ax, (x - .45, .4), (X[i - 1] + .45, .4), c=AUX, lw=1.4, rad=.35); ax.text(x - 1.3, 1.25, r'$\geq 1/3$', ha='center', fontsize=11, color=AUX)
        if 0 < i < 4:
            cx_arr(ax, (x + .45, -.4), (X[i + 1] - .45, -.4), c=GOAL, lw=2.4, rad=.35); ax.text(x + 1.3, -1.3, r'$\leq 2/3$', ha='center', fontsize=11, color=GOAL)
    ax.text(11.8, 0, '...', fontsize=16, ha='center', va='center'); ax.text(0, -1.1, 'פתרון', ha='center', fontsize=10, color=AUX)


@cfig('C29-c')
def _():
    f, ax = plt.subplots(figsize=(5.6, 3.0)); r = np.linspace(0, 1, 400); q = np.where(r < .5, (r / np.maximum(1 - r, 1e-9)) ** 2, 1)
    ax.fill_between(r, q, color=GIVEN, alpha=.16); ax.plot(r, q, color=GIVEN, lw=2.3, label='PPSZ'); ax.fill_between(r, r ** 2, color=GR, alpha=.35); ax.plot(r, r ** 2, color='#57606a', lw=1.8, label='PPZ')
    ax.set_xlabel('זמן ההגעה של המשתנה', fontsize=10); ax.set_ylabel('הסיכוי שהוא מוכרח', fontsize=10); ax.set_xlim(0, 1); ax.set_ylim(0, 1.05); ax.legend(frameon=False, fontsize=10, loc='upper left'); ax.tick_params(labelsize=9)


@cfig('C29-d')
def _():
    f, ax = plt.subplots(figsize=(5.8, 3.0)); K = list(range(3, 13))
    def mu(k): # PPSZ forced fraction by numeric integration
        r = np.linspace(0, 1, 4001); q = np.zeros_like(r)
        for _i in range(4000): q = r + (1 - r) * q ** (k - 1)
        v = q ** (k - 1); return float((v[1:] + v[:-1]).sum() / 2 * (r[1] - r[0]))
    ax.plot(K, [2 ** (1 - 1 / k) for k in K], 'o-', color=AUX, lw=1.6, ms=5, label='PPZ'); ax.plot(K, [2 - 2 / k for k in K], 's-', color=KEY, lw=1.6, ms=5, label='Schoening'); ax.plot(K, [2 ** (1 - mu(k)) for k in K], 'd-', color=GIVEN, lw=1.6, ms=5, label='PPSZ')
    ax.axhline(2, color=INK, ls='--', lw=1.1); ax.set_xlabel('k', fontsize=11); ax.set_ylabel('בסיס המעריך', fontsize=10); ax.set_xticks(K); ax.set_ylim(1.2, 2.05); ax.legend(frameon=False, fontsize=10, loc='lower right'); ax.tick_params(labelsize=9)
