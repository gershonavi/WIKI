# P vs NP course, unit 31: a subexponential algorithm for 3-SAT


@cfig('C31-a')
def _():
    ax = cx_ax(6.6, 3.2, (-2.4, 10.4), (-.6, 5.4))
    P = {1: (0, 4.2), 2: (0, .8), 3: (8, 4.2), 4: (8, .8)}
    T = {1: r'$x\vee y$', 2: r'$\overline{x}\vee z$', 3: r'$\overline{y}\vee\overline{z}\vee w$', 4: r'$\overline{w}\vee x$'}
    for a, b, t, o, c in ((1, 2, 'x', (-.35, 0), GR), (1, 3, 'y', (0, .3), KEY), (2, 3, 'z', (.1, .45), KEY), (2, 4, 'x', (0, -.35), KEY), (3, 4, 'w', (.35, 0), GR)):
        p, q = P[a], P[b]; ax.plot([p[0], q[0]], [p[1], q[1]], color=c, lw=2.2, zorder=1); ax.text((p[0] + q[0]) / 2 + o[0], (p[1] + q[1]) / 2 + o[1], f'${t}$', fontsize=14, ha='center', va='center', color=c if c == KEY else INK)
    for k, p in P.items(): cx_box(ax, p[0], p[1], 3.2, 1.1, '', c=GIVEN); ax.add_patch(_Re_c((p[0] - 1.55, p[1] - .5), 3.1, 1.0, fc='#e9f1ff', ec='none', zorder=3.5)); ax.text(p[0], p[1], T[k], fontsize=13, ha='center', va='center', zorder=5)
    ax.plot([2.6, 2.6], [-.4, 5.2], color=GOAL, ls='--', lw=1.8)


def _c31cross(ax, x0, kind):
    P = {'x': (x0, 2.4), 'y': (x0 + 2.4, 2.4), 'u': (x0, 0), 'v': (x0 + 2.4, 0)}
    if kind == 'X': ax.plot([x0, x0 + 2.4], [2.4, 0], color=INK, lw=2); ax.plot([x0 + 2.4, x0], [2.4, 0], color=INK, lw=2)
    else:
        for a, b in ((('x', 'y'), ('u', 'v')) if kind == 'R' else (('x', 'u'), ('y', 'v'))):
            ax.plot([P[a][0], P[b][0]], [P[a][1], P[b][1]], color=KEY, lw=3.2)
        for p in P.values(): ax.plot([p[0], x0 + 1.2], [p[1], 1.2], color=GR, lw=1.2, ls=':')
        ax.plot(x0 + 1.2, 1.2, 'o', color=GR, ms=6)
    for n, p in P.items(): ax.add_patch(_Ci_c(p, .36, fc='white', ec=INK, lw=1.4, zorder=4)); ax.text(p[0], p[1], f'${n}$', fontsize=13, ha='center', va='center', zorder=5)


@cfig('C31-b')
def _():
    ax = cx_ax(7.2, 2.5, (-1.8, 13.4), (-1.5, 3.1), eq=True)
    ax.text(-1.2, 1.2, '$2\\times$', fontsize=17, ha='center', va='center'); _c31cross(ax, 0, 'X'); ax.text(3.8, 1.2, '$=$', fontsize=19, ha='center', va='center'); _c31cross(ax, 5.2, 'R'); ax.text(9.0, 1.2, '$+$', fontsize=19, ha='center', va='center'); _c31cross(ax, 10.4, 'C')
    ax.text(6.4, -1.1, r'$\sigma(x,y)\,\sigma(v,u)$', fontsize=12.5, ha='center', color=KEY); ax.text(11.6, -1.1, r'$\sigma(x,u)\,\sigma(v,y)$', fontsize=12.5, ha='center', color=KEY)


@cfig('C31-c')
def _():
    ax = cx_ax(7.4, 2.9, (-.8, 17.6), (-1.6, 5.6), eq=True)
    def grid(x0):
        for i in range(6):
            for j in range(6): ax.plot(x0 + j * .95, i * .95, 'o', color=INK, ms=4, zorder=4)
    grid(0); C = [(1, 4), (4, 4), (1, 1), (4, 1)]
    q = lambda x0, c: (x0 + c[0] * .95, c[1] * .95)
    for a, b in ((0, 3), (1, 2)): p, r = q(0, C[a]), q(0, C[b]); ax.plot([p[0], r[0]], [p[1], r[1]], color=KEY, lw=2.4)
    for c in C: ax.plot(*q(0, c), 'o', color=KEY, ms=8, zorder=5)
    for i in range(6): ax.add_patch(_Bx_c((6.3 - .15, i * .95 - .22), 5.05, .44, boxstyle='round,pad=0.02,rounding_size=0.2', fc=GIVEN, alpha=.18, ec=GIVEN, lw=1.2))
    grid(6.3)
    for j in range(6): ax.add_patch(_Bx_c((12.6 + j * .95 - .22, -.15), .44, 5.05, boxstyle='round,pad=0.02,rounding_size=0.2', fc=AUX, alpha=.18, ec=AUX, lw=1.2))
    grid(12.6)
    for x, t in ((2.4, 'אלכסונים מצטלבים'), (8.7, 'מיזוג שורות'), (15, 'מיזוג עמודות')): ax.text(x, -1.2, t, fontsize=10.5, ha='center')


@cfig('C31-d')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.9)); e = [1.0]; K = 64.0; iK = 1 / 64
    for l in range(60): e.append((11 / 12 + 2 * iK) * e[-1] + 5 * iK); iK = iK ** 10 / 400 if iK > 1e-30 else 0
    ax.semilogy(range(61), e, 'o-', color=GIVEN, ms=3, lw=1.6); ax.axhline(.01, color=GR, ls='--', lw=1.1); ax.plot(55, e[55], 'o', color=GOAL, ms=7); ax.text(54.5, .0062, '55', color=GOAL, fontsize=11, ha='center')
    ax.set_yticks([1, .1, .01]); ax.set_yticklabels(['1', '0.1', '0.01']); ax.set_xlabel('מספר הרמות', fontsize=10); ax.set_ylabel('המעריך', fontsize=10); ax.tick_params(labelsize=9); ax.minorticks_off()
