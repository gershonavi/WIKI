# P vs NP course, background 5: polynomials and finite fields


@cfig('CR05-a')
def _():
    ax = cx_ax(4.6, 4.0, (-.1, 7.2), (-6.4, .1))
    rows = [['×'] + [str(i) for i in range(1, 7)]] + [[str(a)] + [str(a * b % 7) for b in range(1, 7)] for a in range(1, 7)]
    cols = {(a, b): '#dff3e4' for a in range(1, 7) for b in range(1, 7) if a * b % 7 == 1}; cols.update({(a, 0): '#eef2f6' for a in range(7)})
    cx_table(ax, rows, 0, 0, w=1, h=.9, cols=cols, fs=12)


@cfig('CR05-b')
def _():
    ax = cx_ax(7.2, 3.0, (-.8, 18.4), (-1.4, 7.4), eq=True)
    for ox, g, t in ((0, lambda x, y: (x * y - 1) % 7, r'$xy-1$'), (9.6, lambda x, y: x * (x - 1) * (y - 1) % 7, r'$x(x-1)(y-1)$')):
        for x in range(7):
            for y in range(7):
                z = g(x, y) == 0; ax.add_patch(_Re_c((ox + x, y), 1, 1, fc=GOAL if z else 'white', alpha=.55 if z else 1, ec='#c9d1d9', lw=.8))
        ax.text(ox + 3.5, -.9, t, ha='center', fontsize=13)


@cfig('CR05-c')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.0))
    r = np.arange(11); v = [(sum(c * int(i) ** k for k, c in enumerate([1, 0, 1, 1, 0])) - sum(c * int(i) ** k for k, c in enumerate([1, 0, 0, 1, 1]))) % 11 for i in r]
    ax.bar(r, [x if x else .15 for x in v], color=[GOAL if x == 0 else GIVEN for x in v], width=.7); ax.set_xticks(r); ax.set_xlabel('r', fontsize=11); ax.set_ylabel('ההפרש מודולו 11', fontsize=10); ax.tick_params(labelsize=9)
