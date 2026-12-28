# P vs NP course, unit 38d: removing the oracles


@cfig('C38d-a')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.9)); J = np.arange(6, 81)
    ax.plot(J, np.ones_like(J), color=GOAL, lw=2.2, label='רקורסיה פשוטה'); ax.plot(J, 6 / J, color=GIVEN, lw=2.4, label='עם מנחשים'); ax.axhline(.12, color=GR, ls='--', lw=1.3); ax.text(5, .14, r'$\delta$', fontsize=13)
    ax.set_ylim(0, 1.15); ax.set_xlabel('מספר הרמות J', fontsize=10); ax.set_ylabel('המעריך של התקורה', fontsize=10); ax.legend(frameon=False, fontsize=10, loc='center right'); ax.tick_params(labelsize=9)


@cfig('C38d-b')
def _():
    ax = cx_ax(8.0, 2.9, (-.8, 16.2), (-1.0, 4.9))
    T = [('רמה 2', KEY, 'T'), ('רמה 1', GIVEN, 'cT'), ('רמה 0', AUX, 'ccT'), ('סכום מסומן', INK, '')]
    X = [14.2, 9.9, 5.6, 1.3]
    for (t, c, s), x, h in zip(T, X, (1.0, 1.35, 1.8, 1.8)):
        cx_box(ax, x, 2.4, 2.6, h, t, c=c, fs=11, a=.16)
        if s: ax.text(x, 2.4 - h / 2 - .55, {'T': '$T$', 'cT': '$(4c_4+3)\\,T$', 'ccT': '$(4c_4+3)^2\\,T$'}[s], fontsize=11, ha='center')
    for a, b in zip(X, X[1:]): cx_arr(ax, (a - 1.4, 2.4), (b + 1.4, 2.4), lw=2)
    for x, t in ((12.05, 'קירוב'), (7.75, 'קירוב'), (3.45, 'מיון')): ax.text(x, 3.0, t, fontsize=10, ha='center', color='#57606a')
