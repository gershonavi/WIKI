# P vs NP course, unit 23: PCP


@cfig('C23-a')
def _():
    ax = cx_ax(7.4, 2.9, (-.4, 14.2), (-.4, 4.6))
    r = np.random.RandomState(3); b = r.randint(0, 2, 20)
    for i in range(20): ax.add_patch(_Re_c((i * .7, .2), .7, .8, fc='#ffd8b5' if i in (3, 9, 16) else 'white', ec=INK, lw=1)); ax.text(i * .7 + .35, .6, str(b[i]), ha='center', va='center', fontsize=11)
    cx_box(ax, 7, 3.4, 2.6, 1.0, 'מוודא', c=GIVEN, fs=12)
    for i in (3, 9, 16): cx_arr(ax, (7, 2.85), (i * .7 + .35, 1.08), c=KEY, lw=1.6)
    cx_arr(ax, (3.4, 3.4), (5.6, 3.4), lw=1.4); ax.text(3.3, 3.4, 'מטבעות', ha='right', va='center', fontsize=10.5); ax.text(7, -.25, 'ההוכחה: ארוכה, ונקראים ממנה רק שלושה ביטים', ha='center', fontsize=10)


@cfig('C23-b')
def _():
    ax = cx_ax(7.2, 2.1, (.62, 1.03), (-1.0, 1.7))
    ax.plot([.65, 1], [0, 0], color=INK, lw=1.4)
    ax.plot([.65, .88], [0, 0], color=GOAL, lw=9, alpha=.4, solid_capstyle='butt'); ax.plot([.88, .998], [0, 0], color=GR, lw=9, alpha=.35, solid_capstyle='butt'); ax.plot(1, 0, 'o', color=AUX, ms=10)
    for x, t in ((.875, '7/8'), (1, '1')): ax.text(x, -.6, t, ha='center', fontsize=11)
    ax.text(.765, .5, 'נוסחאות לא ספיקות', ha='center', fontsize=10, color=GOAL); ax.text(.94, .5, 'הפער: אין כאן כלום', ha='center', fontsize=10, color='#57606a'); ax.text(1.0, 1.1, 'ספיקות', ha='center', fontsize=10, color=AUX)
    ax.text(.82, -.95, 'החלק הגדול ביותר של הפסוקיות שאפשר לקיים יחד', ha='center', fontsize=9.5)


@cfig('C23-c')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.0))
    d = np.linspace(0, .5, 100); ax.plot(d, 1 - d, color=GIVEN, lw=2.2, label='חסם: סיכוי לעבור לכל היותר'); ax.plot([.125], [46 / 64], 'o', color=GOAL, ms=8, label='הדוגמה: 46/64')
    ax.set_xlabel('מרחק מהפונקציה הלינארית הקרובה', fontsize=10); ax.set_ylabel('סיכוי לעבור את המבחן', fontsize=10); ax.legend(frameon=False, fontsize=10); ax.tick_params(labelsize=9); ax.set_ylim(.45, 1.03)
