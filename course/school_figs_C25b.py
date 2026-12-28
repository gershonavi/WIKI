# P vs NP course, unit 25b: the switching lemma


@cfig('C25b-a')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.8)); t = np.arange(1, 6)
    ax.semilogy(t, [.7905, .683, .564, .464, .36975], 'o-', color=GOAL, lw=2, ms=5, label='15 משתנים חופשיים'); ax.semilogy(t, [.45275, .223, .0865, .03, .00675], 's-', color=GIVEN, lw=2, ms=5, label='6 משתנים חופשיים')
    ax.set_xticks(t); ax.set_xlabel('עומק העץ t', fontsize=10); ax.set_ylabel('ההסתברות לעומק t לפחות', fontsize=10); ax.legend(frameon=False, fontsize=10, loc='lower left'); ax.tick_params(labelsize=9)
