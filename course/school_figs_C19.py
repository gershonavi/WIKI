# P vs NP course, unit 19: randomness


def _c19nw(N):
    d, s = N - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    c = 0
    for a in range(1, N):
        x = pow(a, d, N)
        ok = x in (1, N - 1)
        for _ in range(s - 1):
            x = x * x % N; ok = ok or x == N - 1
        c += ok
    return c


@cfig('C19-a')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.1))
    X, Y = [], []
    for N in range(9, 1200, 2):
        if any(N % q == 0 for q in range(3, int(N ** .5) + 1, 2)): X.append(N); Y.append(_c19nw(N) / (N - 1))
    ax.scatter(X, Y, s=7, color=GIVEN); ax.axhline(.25, color=GOAL, ls='--', lw=1.4); ax.text(1205, .252, '1/4', color=GOAL, fontsize=11, ha='right', va='bottom')
    ax.set_xlabel('מספר פריק N', fontsize=10); ax.set_ylabel('חלק ההטלות שמטעות', fontsize=10); ax.tick_params(labelsize=9); ax.set_ylim(0, .3)


@cfig('C19-b')
def _():
    ax = cx_ax(7.2, 2.9, (0, 13), (-.6, 4.4))
    for ox, frac, t in ((.3, .9, 'x בשפה: כמעט כולם מקבלים'), (7.0, .08, 'x אינו בשפה: כמעט אף אחד')):
        ax.add_patch(_Re_c((ox, .4), 5.4, 2.6, fc='white', ec=INK, lw=1.4)); r = np.random.RandomState(5 if frac > .5 else 6)
        xs = r.uniform(ox + .2, ox + 5.2, 170); ys = r.uniform(.6, 2.8, 170); on = r.uniform(size=170) < frac
        ax.scatter(xs[on], ys[on], s=12, color=AUX); ax.scatter(xs[~on], ys[~on], s=12, facecolor='white', edgecolor=GR, lw=.8); ax.text(ox + 2.7, 3.35, t, ha='center', fontsize=10)
    ax.text(6.35, -.25, 'כל נקודה היא סדרת הטלות אחת', ha='center', fontsize=9.5, color='#57606a')


@cfig('C19-c')
def _():
    ax = cx_ax(7.2, 2.7, (0, 13), (-.4, 4.0))
    r = np.random.RandomState(1)
    for ox, big in ((.3, True), (7.0, False)):
        ax.add_patch(_Re_c((ox, .3), 5.4, 2.6, fc='white', ec=INK, lw=1.4))
        cs = [(.8, 1.2), (2.4, 2.0), (4.2, 1.0), (4.7, 2.2), (1.3, 2.3), (3.0, .9)]
        for i, (x, y) in enumerate(cs):
            e = _El_c((ox + x, y), 2.9 if big else .55, 2.2 if big else .45, fc=[GIVEN, AUX, KEY, GOAL, '#8250df', '#d9a400'][i], alpha=.3, ec='none'); ax.add_patch(e); e.set_clip_path(_Re_c((ox, .3), 5.4, 2.6, transform=ax.transData))
        ax.text(ox + 2.7, 3.25, 'קבוצה גדולה: מעט הזזות מכסות' if big else 'קבוצה קטנה: שום הזזות לא יכסו', ha='center', fontsize=10)


@cfig('C19-d')
def _():
    ax = cx_ax(6.6, 3.4, (-5.6, 5.6), (-2.9, 2.9))
    for cx, cy, w, h, c, t, tx, ty in [(0, 0, 10.8, 5.4, GR, r'$\Sigma_2\cap\Pi_2$', 0, 2.25), (0, -.1, 8.2, 3.7, KEY, 'BPP', 0, 1.35), (-1.3, -.35, 4.4, 2.3, GIVEN, 'RP', -2.75, -.35), (1.3, -.35, 4.4, 2.3, GOAL, 'coRP', 2.7, -.35), (0, -.35, 1.35, 1.1, AUX, 'P', 0, -.4)]:
        ax.add_patch(_El_c((cx, cy), w, h, fc=c, alpha=.1, ec='none')); ax.add_patch(_El_c((cx, cy), w, h, fc='none', ec=c, lw=1.5)); ax.text(tx, ty, t, ha='center', va='center', fontsize=12, color=c if c != GR else '#57606a')
