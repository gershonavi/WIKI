# P vs NP course, unit 10: DPLL and CDCL


@cfig('C10-a')
def _():
    ax = cx_ax(7.4, 4.0, (-.4, 14.6), (-.6, 5.6))
    pos = {'': (9.2, 5.1), '1': (5.2, 4.0), '0': (13.4, 4.0), '11': (3.0, 2.8), '10': (8.6, 2.8), '111': (1.4, 1.6), '110': (4.8, 1.6), '1111': (.6, .3), '1110': (2.3, .3), '1101': (4.0, .3), '1100': (5.7, .3), '101': (7.8, 1.0), '100': (9.5, 1.0)}
    par = {'1': '', '0': '', '11': '1', '10': '1', '111': '11', '110': '11', '1111': '111', '1110': '111', '1101': '110', '1100': '110', '101': '10', '100': '10'}
    for k, p in par.items():
        a, b = pos[p], pos[k]; ax.plot([a[0], b[0]], [a[1], b[1]], color=GR, lw=1.4, zorder=1); ax.text((a[0] + b[0]) / 2, (a[1] + b[1]) / 2, k[-1], fontsize=9.5, ha='center', va='center', bbox=dict(fc='white', ec='none', pad=1), zorder=2)
    for k, t in {'': r'$x_1$', '1': r'$x_2$', '11': r'$x_3$', '111': r'$x_4$', '110': r'$x_4$', '10': r'$x_4$'}.items():
        ax.plot(*pos[k], 'o', ms=23, mfc='white', mec=INK, mew=1.3, zorder=3); ax.text(*pos[k], t, ha='center', va='center', fontsize=12, zorder=4)
    for k in ('1111', '1110', '1101', '1100', '101', '100'): ax.add_patch(_Re_c((pos[k][0] - .45, pos[k][1] - .3), .9, .6, fc='white', ec='none', zorder=1.5)); cx_box(ax, *pos[k], .9, .6, '✗', c=GOAL, fs=12)
    ax.add_patch(_Re_c((pos['0'][0] - .65, pos['0'][1] - .35), 1.3, .7, fc='white', ec='none', zorder=1.5)); cx_box(ax, *pos['0'], 1.3, .7, 'SAT', c=AUX, fs=11)


@cfig('C10-b')
def _():
    ax = cx_ax(7.2, 3.4, (-.8, 11), (-.5, 4.4))
    n = {'x1': (1, 3.4, r'$x_1$', KEY), 'x2': (1, .2, r'$x_2$', GR), 'x3': (2.8, .2, r'$x_3$', GR), 'x4': (3.2, 1.7, r'$x_4$', KEY), 'x5': (5.6, 1.7, r'$x_5$', GIVEN), 'x6': (7.7, 3.0, r'$x_6$', GIVEN)}
    E = [('x1', 'x5', r'$C_3$'), ('x4', 'x5', r'$C_3$'), ('x1', 'x6', r'$C_5$'), ('x5', 'x6', r'$C_5$')]
    for a, b, t in E: cx_arr(ax, n[a][:2], n[b][:2], lw=1.4, sh=15, c=INK); ax.text((n[a][0] + n[b][0]) / 2, (n[a][1] + n[b][1]) / 2 + .2, t, fontsize=10, color='#57606a', ha='center')
    for a in ('x1', 'x5', 'x6'): cx_arr(ax, n[a][:2], (10, 1.7), lw=1.4, sh=15, c=GOAL, rad=-.28 if a == 'x1' else 0)
    for k, (x, y, t, c) in n.items(): ax.plot(x, y, 'o', ms=27, mfc='white', mec=c, mew=2, zorder=3); ax.text(x, y, t, ha='center', va='center', fontsize=13, zorder=4)
    cx_box(ax, 10, 1.7, 1.1, .8, r'$C_7$', c=GOAL, fs=13)
    ax.plot([4.5, 4.5, 6.4, 6.4], [.7, .7, .7, .7], lw=0); t = np.linspace(-1.1, 1.25, 40); ax.plot(6.35 + .25 * np.cos(t * 2), 1.7 + t * 1.6, color=AUX, lw=2, ls='--'); ax.text(6.4, -.35, 'החתך', color=AUX, fontsize=10.5, ha='center')


@cfig('C10-c')
def _():
    ax = cx_ax(7.4, 2.9, (-1.3, 12.4), (-.7, 4.7))
    for l in range(5): ax.plot([0, 12.2], [l, l], color='#e6eaef', lw=1, zorder=0); ax.text(-.25, l, str(l), ha='right', va='center', fontsize=10)
    ax.text(-1.0, 2, 'רמה', rotation=90, va='center', ha='center', fontsize=10)
    xs = [0, 1, 2, 3, 4, 5.2, 6.4, 7.6, 8.8, 10.0]; ys = [0, 1, 2, 3, 4, 4, 1, 1, 0, 0]
    ax.step(xs, ys, where='post', color=GIVEN, lw=2.2)
    for x, y, t in [(1.5, 1, r'$x_1$'), (2.5, 2, r'$x_2$'), (3.5, 3, r'$x_3$'), (4.5, 4, r'$x_4$')]: ax.text(x, y + .28, t, ha='center', fontsize=12)
    for x, y in ((6.4, 4), (8.8, 1)): ax.plot(x, y, 'X', color=GOAL, ms=11, zorder=4)
    ax.text(6.75, 3.3, 'לומדים L1 וקופצים לרמה 1', fontsize=10, color=GOAL); ax.text(9.15, 1.15, 'לומדים L2', fontsize=10, color=GOAL); ax.text(10.9, .28, r'$\overline{x}_1,\,x_2$', fontsize=12)


@cfig('C10-d')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.2))
    d = {3: 2, 4: 9, 5: 52, 6: 375, 7: 3246, 8: 32781}; c = {3: 2, 4: 8, 5: 36, 6: 139, 7: 709, 8: 2595, 9: 11705}
    ax.semilogy(list(d), list(d.values()), 'o-', color=GOAL, lw=2, label='DPLL'); ax.semilogy(list(c), list(c.values()), 's-', color=GIVEN, lw=2, label='CDCL')
    ax.set_xlabel('מספר היונים n', fontsize=10); ax.set_ylabel('מספר הסתירות עד להפרכה', fontsize=10); ax.legend(frameon=False, fontsize=11); ax.tick_params(labelsize=9)
