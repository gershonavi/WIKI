# P vs NP course, unit 8: resolution and the pigeonhole principle


@cfig('C08-a')
def _():
    ax = cx_ax(7.2, 4.0, (-.4, 12.4), (-.5, 5.6))
    P0 = {'C1': (1.2, 5, r'$x_1\vee x_2$'), 'C5': (3.8, 5, r'$x_1\vee\overline{x}_2$'), 'C2': (6.2, 4.0, r'$\overline{x}_1\vee x_3$'), 'C4': (8.8, 2.9, r'$\overline{x}_3\vee x_4$'), 'C6': (.9, 2.6, r'$\overline{x}_1\vee\overline{x}_4$'),
          'R1': (2.5, 3.7, r'$x_1$'), 'R2': (5.0, 2.7, r'$x_3$'), 'R3': (7.2, 1.6, r'$x_4$'), 'R4': (2.8, 1.5, r'$\overline{x}_4$'), 'E': (5.0, .1, '□')}
    for a, b in [('C1', 'R1'), ('C5', 'R1'), ('R1', 'R2'), ('C2', 'R2'), ('R2', 'R3'), ('C4', 'R3'), ('R1', 'R4'), ('C6', 'R4'), ('R3', 'E'), ('R4', 'E')]:
        cx_arr(ax, (P0[a][0], P0[a][1] - .28), (P0[b][0], P0[b][1] + .3), lw=1.3)
    for k, (x, y, t) in P0.items(): cx_box(ax, x, y, 1.9 if k[0] == 'C' else 1.0, .56, t, c=GOAL if k == 'E' else (KEY if k[0] == 'R' else GIVEN), fs=12)


@cfig('C08-b')
def _():
    ax = cx_ax(7.2, 3.9, (-.4, 12.6), (-.9, 5.7))
    cl = {'x1': (6, 5), '0x2': (2.6, 3.7), '1x3': (9, 3.7), '11x4': (10.6, 2.2)}
    def nd(k, t): cx_graph(ax, {k: cl[k]}, [], r=.42, labels={k: t}, fs=11)
    leaf = {'00': (1.2, 2.2, r'$C_1$'), '01': (4.0, 2.2, r'$C_5$'), '10': (7.4, 2.2, r'$C_2$'), '110': (9.4, .7, r'$C_4$'), '111': (11.8, .7, r'$C_6$')}
    for a, b, t in [((6, 5), (2.6, 3.7), '0'), ((6, 5), (9, 3.7), '1'), ((2.6, 3.7), (1.2, 2.2), '0'), ((2.6, 3.7), (4.0, 2.2), '1'), ((9, 3.7), (7.4, 2.2), '0'), ((9, 3.7), (10.6, 2.2), '1'), ((10.6, 2.2), (9.4, .7), '0'), ((10.6, 2.2), (11.8, .7), '1')]:
        ax.plot([a[0], b[0]], [a[1], b[1]], color=GR, lw=1.5, zorder=1); ax.text((a[0] + b[0]) / 2, (a[1] + b[1]) / 2, t, fontsize=10, ha='center', va='center', bbox=dict(fc='white', ec='none', pad=1.2), zorder=2)
    for k, t in (('x1', r'$x_1$'), ('0x2', r'$x_2$'), ('1x3', r'$x_3$'), ('11x4', r'$x_4$')): nd(k, t)
    for x, y, t in leaf.values(): ax.add_patch(_Re_c((x - .45, y - .3), .9, .6, fc='white', ec='none', zorder=1.5)); cx_box(ax, x, y, .9, .6, t, c=GOAL, fs=12)
    for x, y, t in [(6.75, 5.25, '□'), (1.6, 4.0, r'$x_1$'), (10.0, 4.0, r'$\overline{x}_1$'), (12.0, 2.35, r'$\overline{x}_1\vee\overline{x}_3$')]: ax.text(x, y, t, fontsize=12.5, color=AUX, ha='center', va='center')


@cfig('C08-c')
def _():
    ax = cx_ax(7.4, 3.3, (-1.4, 14.2), (-1.2, 5.6), eq=True)
    def grid(ox, on, hl):
        for i in range(5):
            ax.text(ox - .35, 4.5 - i, str(i + 1), ha='center', va='center', fontsize=10)
            for j in range(4):
                k = (i + 1, j + 1); v = k in on
                ax.add_patch(_Re_c((ox + j, 4 - i), 1, 1, fc=hl.get(k, 'white'), ec='#c9d1d9', lw=1)); ax.text(ox + j + .5, 4.5 - i, '1' if v else '0', ha='center', va='center', fontsize=12, color=INK if v else '#b6bdc4', fontweight='bold' if v else 'normal')
    grid(0, {(2, 1), (3, 2), (4, 3), (5, 4)}, {(4, 3): '#ffe3e3', (1, 3): '#dff3e4'}); grid(8, {(2, 1), (3, 2), (1, 3), (5, 4)}, {(4, 3): '#ffe3e3', (1, 3): '#dff3e4'})
    cx_arr(ax, (4.6, 2.5), (7.0, 2.5), c=KEY, lw=2); ax.text(2, -.6, r'$\alpha$', fontsize=15, ha='center'); ax.text(10, -.6, r"$\alpha'$", fontsize=15, ha='center'); ax.text(2, 5.25, 'חורים 1 עד 4', ha='center', fontsize=9.5); ax.text(10, 5.25, 'חורים 1 עד 4', ha='center', fontsize=9.5)


@cfig('C08-d')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.1))
    n = np.arange(20, 1001, 5)
    ax.plot(n, n / 20, color=GOAL, lw=2.3, label='רזולוציה: חסם תחתון'); ax.plot(n, 3 * np.log2(n), color=AUX, lw=2.3, label='אי-שוויונות: חסם עליון')
    ax.set_xlabel('מספר היונים n', fontsize=10); ax.set_ylabel('לוגריתם של אורך ההוכחה (בסיס 2)', fontsize=9); ax.legend(frameon=False, fontsize=10); ax.tick_params(labelsize=9); ax.set_xlim(20, 1000)
