# P vs NP course, unit 2: Turing machines


def cx_pal():
    d = {('q0', '0'): ('_', 1, 'a0'), ('q0', '1'): ('_', 1, 'a1'), ('q0', '_'): ('_', 0, 'acc')}
    for b in '01':
        o = '1' if b == '0' else '0'
        for c in '01':
            d[('a' + b, c)] = (c, 1, 'a' + b)
        d[('a' + b, '_')] = ('_', -1, 'b' + b)
        d[('b' + b, b)] = ('_', -1, 'c'); d[('b' + b, o)] = (o, 0, 'rej'); d[('b' + b, '_')] = ('_', 0, 'acc')
        d[('c', b)] = (b, -1, 'c')
    d[('c', '_')] = ('_', 1, 'q0')
    return d


def cx_run(d, w, q='q0', cap=5000):
    t, h, H = dict(enumerate(w)), 0, []
    H.append((q, h, dict(t)))
    while q not in ('acc', 'rej') and len(H) < cap:
        s, m, q = d[(q, t.get(h, '_'))]; t[h] = s; h += m; H.append((q, h, dict(t)))
    return H


@cfig('C02-a')
def _():
    ax = cx_ax(6.8, 2.7, (-.3, 9.2), (-1.0, 2.9))
    cx_tape(ax, ['_', '0', '1', '1', '0', '_', '_', '_'], 0.4, 0, w=.95, fs=14)
    for x in (0.1, 8.35): ax.text(x, .45, '...', fontsize=14, ha='center')
    cx_box(ax, 2.78, 2.1, 1.5, .8, r'$q_0$', c=GOAL, fs=14); cx_arr(ax, (2.78, 1.65), (2.78, 1.0), c=GOAL, lw=2)
    ax.text(4.0, 2.1, 'מצב פנימי: מספר סופי של אפשרויות', fontsize=10, va='center'); ax.text(3.0, 1.32, 'ראש קורא וכותב', fontsize=10, va='center', color=GOAL)
    ax.text(4.2, -.55, 'סרט: תא אחד לכל סימן, בלי הגבלה', fontsize=10, ha='center')


@cfig('C02-b')
def _():
    H = cx_run(cx_pal(), '0110')
    ax = cx_ax(7.0, 6.2, (-2.6, 9.6), (-.3, len(H) + .9))
    lab = {'q0': r'$q_0$', 'a0': r'$a_0$', 'a1': r'$a_1$', 'b0': r'$b_0$', 'b1': r'$b_1$', 'c': r'$c$', 'acc': 'accept'}
    fc = {'q0': '#ffd8b5', 'a0': '#d6e6ff', 'a1': '#d6e6ff', 'b0': '#ead9ff', 'b1': '#ead9ff', 'c': '#fff3bf', 'acc': '#dff3e4'}
    for k, (q, h, t) in enumerate(H):
        y = len(H) - 1 - k
        ax.text(-.6, y + .45, str(k), ha='right', va='center', fontsize=9, color='#57606a')
        for i in range(-1, 5):
            on = i == h
            ax.add_patch(_Re_c((i + 1, y), 1, .92, fc=fc[q] if on else 'white', ec=INK if on else '#c9d1d9', lw=1.6 if on else .8, zorder=3 if on else 2))
            s = t.get(i, '_')
            ax.text(i + 1.5, y + .45, '' if s == '_' else s, ha='center', va='center', fontsize=11, zorder=4)
        ax.text(6.4, y + .45, lab[q], va='center', fontsize=11.5)
    ax.text(-.6, len(H) + .35, 'צעד', ha='right', fontsize=9.5); ax.text(6.4, len(H) + .35, 'מצב', ha='left', fontsize=9.5)


@cfig('C02-c')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.2))
    n = np.arange(0, 41); d = cx_pal()
    s = [len(cx_run(d, '0' * int(k))) - 1 for k in n]
    ax.plot(n, s, 'o', ms=4, color=GOAL, label='סרט אחד (הרצה בפועל)'); ax.plot(n, 3 * n + 3, '-', color=GIVEN, lw=2, label='שני סרטים')
    ax.set_xlabel('אורך הקלט n', fontsize=10); ax.set_ylabel('מספר הצעדים', fontsize=10); ax.legend(frameon=False, fontsize=10); ax.tick_params(labelsize=9)


@cfig('C02-d')
def _():
    ax = cx_ax(7.2, 3.3, (-.2, 12.4), (-3.4, 1.7))
    for i, (t, c) in enumerate([(r'$u$', '#d6e6ff'), (r'$0\,0\,0\,0$', 'white'), (r'$u^R$', '#d6e6ff')]):
        ax.add_patch(_Re_c((i * 4, .4), 4, .8, fc=c, ec=INK, lw=1.3)); ax.text(i * 4 + 2, .8, t, ha='center', va='center', fontsize=13)
    xs = [1, 5.6, 4.6, 9.5, 7, 3, 6.4, 11, 10.5]
    ys = np.linspace(.1, -3, len(xs)); ax.plot(xs, ys, color=INK, lw=1.6)
    b = 6
    ax.plot([b, b], [1.5, -3.2], color=GOAL, lw=1.6, ls='--')
    k = 0
    for (x1, y1), (x2, y2) in zip(zip(xs, ys), list(zip(xs, ys))[1:]):
        if (x1 - b) * (x2 - b) < 0:
            k += 1; y = y1 + (y2 - y1) * (b - x1) / (x2 - x1)
            ax.scatter([b], [y], color=GOAL, s=30, zorder=5); ax.text(b + .22, y + .1, f'$p_{k}$', color=GOAL, fontsize=12)
    ax.text(.1, -1.7, 'תנועת הראש', fontsize=9.5, ha='left'); ax.text(b, 1.52, r'$i$', color=GOAL, fontsize=12, ha='center')


@cfig('C02-e')
def _():
    ax = cx_ax(7.0, 3.6, (-.2, 11.4), (-.6, 5.2))
    rows = [('0110', 1), ('1_10', 3), ('001_', 0)]
    for r, (s, h) in enumerate(rows):
        for i, c in enumerate(s):
            ax.add_patch(_Re_c((i * .8, 4 - r * 1.05), .8, .8, fc='#ffd8b5' if i == h else 'white', ec=INK, lw=1.1)); ax.text(i * .8 + .4, 4.4 - r * 1.05, '' if c == '_' else c, ha='center', va='center', fontsize=12)
    cx_arr(ax, (3.6, 3.3), (4.8, 3.3), c=GIVEN, lw=2)
    for i in range(4):
        ax.add_patch(_Re_c((5.1 + i * 1.5, 1.95), 1.4, 2.8, fc='white', ec=INK, lw=1.3))
        for r, (s, h) in enumerate(rows):
            c = s[i]
            ax.add_patch(_Re_c((5.2 + i * 1.5, 3.95 - r * .92), 1.2, .72, fc='#ffd8b5' if i == h else 'white', ec='#c9d1d9', lw=.8))
            ax.text(5.8 + i * 1.5, 4.3 - r * .92, ('' if c == '_' else c) + ('  ▼' if i == h else ''), ha='center', va='center', fontsize=11)
    ax.text(1.6, .9, 'שלושה סרטים, שלושה ראשים', ha='center', fontsize=10); ax.text(8.1, .9, 'סרט אחד: כל תא מחזיק שלישייה וסימני ראש', ha='center', fontsize=10)
