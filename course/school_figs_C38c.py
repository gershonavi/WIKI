# P vs NP course, unit 38c: one level of the recursion


@cfig('C38c-a')
def _():
    ax = cx_ax(7.8, 3.1, (-.4, 15.6), (-.6, 5.4)); xs = [2.2, 4.9, 10.3, 13.0]
    for x in xs: cx_box(ax, x, 3.9, 1.9, 1.0, 'מנחש', c=KEY, fs=10)
    cx_box(ax, 7.6, 3.9, 1.7, 1.0, 'הזזה', c=INK, fs=10, a=.08); cx_box(ax, 7.6, .7, 13.6, 1.1, 'הרקורסיה: כתובות קצרות פי L', c=GIVEN, fs=11)
    P = [-.1] + [v for x, h in ((2.2, .97), (4.9, .97), (7.6, .87), (10.3, .97), (13.0, .97)) for v in (x - h, x + h)] + [15.2]
    for a, b in zip(P[0::2], P[1::2]): ax.annotate('', xy=(b, 3.9), xytext=(a, 3.9), arrowprops=dict(arrowstyle='-|>', color=INK, lw=3.6, shrinkA=0, shrinkB=0))
    for x in xs: cx_arr(ax, (x, 3.35), (x, 1.3), c=AUX, lw=1.2, both=True); ax.text(x + .2, 2.3, 'זרעים', fontsize=9, ha='left', color=AUX)
    ax.annotate('', xy=(7.6, 1.3), xytext=(7.6, 3.35), arrowprops=dict(arrowstyle='<|-|>', color=INK, lw=3.6, shrinkA=0, shrinkB=0)); ax.text(7.95, 2.3, 'מילים', fontsize=9, ha='left')


@cfig('C38c-b')
def _():
    import itertools as it
    ps = list(it.permutations(range(4)))
    def ok(al): return len({(al[i] >> 1 << 1) | (i & 1) for i in range(4)}) == 4
    R = {p for p in ps if ok(p)}
    def w(pi):
        c = 0
        for al in R:
            inv = [0] * 4
            for i in range(4): inv[al[i]] = i
            c += tuple(pi[inv[v]] for v in range(4)) in R
        return c
    v = sorted((w(p) for p in ps), reverse=True); f, ax = plt.subplots(figsize=(5.8, 2.6))
    ax.bar(range(24), v, color=[GIVEN if x == 12 else KEY for x in v], width=.75); ax.axhline(256 / 24, color=AUX, ls='--', lw=1.8)
    ax.text(23.6, 256 / 24 + .25, 'אחרי ההזזה: שווה לכולן', fontsize=9.5, ha='right', color=AUX); ax.set_ylim(0, 14); ax.set_xticks([]); ax.set_xlabel('24 התמורות של ארבעה מקומות', fontsize=10); ax.set_ylabel('מספר יעדי הביניים', fontsize=10); ax.tick_params(labelsize=9)
