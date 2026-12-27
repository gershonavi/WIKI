# P vs NP course, unit 40: where things stand


@cfig('C40-a')
def _():
    ax = cx_ax(8.2, 4.3, (-.3, 16.4), (-.4, 8.5))
    cols = ['פורמליזציה', 'הרצה חוזרת', 'הצגה בידי אחר', 'שיפוט עמיתים']
    rows = [('הפרכת ETH, OpenAI', (1, 1, 1, 0)), ('הפרכת ETH, Anthropic', (1, 0, .5, 0)), ('VP ו-VNP', (1, 0, .5, 0)), ('שונות רשימה', (.5, 1, 1, 0)), ('זיכרון לינארי, ויליאמס', (0, 0, 0, 0)), ('הערה 139', (1, 1, 0, 0))]
    X = [9.6, 7.0, 4.3, 1.4]
    for x, c in zip(X, cols): ax.text(x, 7.9, c, fontsize=10, ha='center', va='center')
    for i, (n, v) in enumerate(rows):
        y = 6.6 - i * 1.2; ax.plot([0, 16.2], [y + .6, y + .6], color='#d0d7de', lw=.8)
        ax.text(16.1, y, n, fontsize=10.5, ha='right', va='center')
        for x, a in zip(X, v):
            ax.add_patch(_Re_c((x - .32, y - .32), .64, .64, fc='white', ec=INK, lw=1.2))
            if a: ax.add_patch(_Re_c((x - .32, y - .32), .64, .64 * a, fc=AUX, ec=INK, lw=1.2))


@cfig('C40-b')
def _():
    ax = cx_ax(8.0, 4.4, (-.4, 15.6), (-.5, 8.1))
    cx_box(ax, 12.4, 6.9, 4.6, 1.2, '', c=GOAL); ax.text(12.4, 6.9, 'ETH', fontsize=13, ha='center', va='center', zorder=6)
    cx_box(ax, 12.4, 3.9, 4.6, 1.3, 'לכל בעיה ב-P\nמעגלים לינאריים', c=GOAL, fs=10.5)
    cx_box(ax, 5.6, 5.4, 3.6, 1.3, '', c=GIVEN); ax.text(5.6, 5.4, r'$P\neq NP$', fontsize=15, ha='center', va='center', zorder=6)
    cx_box(ax, 5.6, 1.0, 4.4, 1.3, '', c=GIVEN); ax.text(5.6, 1.0, r'$NP\;\nsubseteq\;\;P/poly$', fontsize=14, ha='center', va='center', zorder=6)
    cx_box(ax, 12.4, 1.0, 4.6, 1.3, '', c=AUX); ax.text(12.4, 1.0, r'$VP\neq VNP$', fontsize=14, ha='center', va='center', zorder=6)
    cx_arr(ax, (10.0, 6.8), (7.5, 5.8), lw=2.2); cx_arr(ax, (10.0, 4.0), (7.5, 5.0), lw=2.2); cx_arr(ax, (5.6, 1.75), (5.6, 4.65), lw=2.2); cx_arr(ax, (7.9, 1.0), (10.0, 1.0), lw=2.2)
    ax.text(12.4, 7.85, 'הופרכה', fontsize=9.5, ha='center', va='center', color=GOAL); ax.text(12.4, 2.95, 'הופרכה', fontsize=9.5, ha='center', va='center', color=GOAL); ax.text(12.4, 0.0, 'הוכרזה כמוכחת', fontsize=9.5, ha='center', va='center', color=AUX)
    ax.text(2.0, 5.4, 'פתוח', fontsize=11, ha='center', va='center', color=GIVEN); ax.text(2.0, 1.0, 'פתוח', fontsize=11, ha='center', va='center', color=GIVEN)


@cfig('C40-c')
def _():
    f, ax = plt.subplots(figsize=(7.2, 3.8)); n = np.logspace(2, 12, 300)
    for y, c, t, at in ((n, INK, '$2^n$', 2.6e10), (.3874 * n, KEY, '$1.308^n$', None), (n / np.sqrt(np.log(n)), GOAL, r'$2^{\,n/\sqrt{\ln n}}$', None), (100 * np.log2(n), AUX, '$n^{100}$', None)): ax.loglog(n, y, color=c, lw=2.2)
    ax.text(3e9, 3.2e10, '$2^n$', fontsize=13, color=INK, ha='center'); ax.text(1.3e12, 9e11, '$1.308^n$', fontsize=13, color=KEY, va='center'); ax.text(1.3e12, 7e10, r'$2^{n/\sqrt{\ln n}}$', fontsize=13, color=GOAL, va='center'); ax.text(1.3e12, 4e3, '$n^{100}$', fontsize=13, color=AUX, va='center')
    ax.set_xlim(100, 1e12); ax.set_ylim(30, 2e12); ax.set_xlabel('מספר המשתנים', fontsize=10); ax.set_ylabel('לוגריתם זמן הריצה', fontsize=10); ax.tick_params(labelsize=9); ax.grid(alpha=.25)
