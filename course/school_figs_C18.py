# P vs NP course, unit 18: hierarchies


@cfig('C18-a')
def _():
    ax = cx_ax(6.6, 3.9, (-.6, 8.2), (-6.0, 1.0))
    rows = ['acc', 'rej', '...', 'acc', 'rej']
    import random as _r; r = _r.Random(4)
    for j in range(5): ax.text(j * 1.35 + 1.6, .35, rf'$\langle M_{j + 1}\rangle$', ha='center', fontsize=11)
    for i in range(5):
        ax.text(.4, -i * .85 - .45, rf'$M_{i + 1}$', ha='center', va='center', fontsize=12)
        for j in range(5):
            v = r.choice('01'); on = i == j
            ax.add_patch(_Re_c((j * 1.35 + .95, -i * .85 - .85), 1.3, .8, fc='#ffd8b5' if on else 'white', ec='#c9d1d9', lw=1)); ax.text(j * 1.35 + 1.6, -i * .85 - .45, v, ha='center', va='center', fontsize=12, fontweight='bold' if on else 'normal')
            if on:
                ax.add_patch(_Re_c((j * 1.35 + .95, -5.55), 1.3, .8, fc='#ffe3e3', ec=GOAL, lw=1.3)); ax.text(j * 1.35 + 1.6, -5.15, str(1 - int(v)), ha='center', va='center', fontsize=12, color=GOAL, fontweight='bold')
    ax.text(.4, -5.15, r'$D$', ha='center', va='center', fontsize=13, color=GOAL)


@cfig('C18-b')
def _():
    ax = cx_ax(6.4, 4.4, (-4.6, 4.6), (-.5, 7.2))
    N = {'P': (0, 0, 'P'), 'S1': (-2, 1.5, r'$\Sigma_1=NP$'), 'P1': (2, 1.5, r'$\Pi_1=coNP$'), 'S2': (-2, 3.3, r'$\Sigma_2$'), 'P2': (2, 3.3, r'$\Pi_2$'), 'S3': (-2, 5.1, r'$\Sigma_3$'), 'P3': (2, 5.1, r'$\Pi_3$'), 'X': (0, 6.6, 'PSPACE')}
    for a, b in [('P', 'S1'), ('P', 'P1'), ('S1', 'S2'), ('S1', 'P2'), ('P1', 'S2'), ('P1', 'P2'), ('S2', 'S3'), ('S2', 'P3'), ('P2', 'S3'), ('P2', 'P3'), ('S3', 'X'), ('P3', 'X')]: ax.plot([N[a][0], N[b][0]], [N[a][1], N[b][1]], color=GR, lw=1.3, zorder=1)
    for k, (x, y, t) in N.items():
        ax.add_patch(_Re_c((x - .95, y - .3), 1.9, .6, fc='white', ec='none', zorder=1.5)); cx_box(ax, x, y, 1.9, .6, t, c={'P': AUX, 'X': '#8250df'}.get(k, GIVEN if k[0] == 'S' else KEY), fs=11.5)


@cfig('C18-c')
def _():
    ax = cx_ax(7.2, 2.6, (-.3, 13), (-.8, 3.4))
    x = 0
    for k, (w, c) in enumerate(((2.2, GIVEN), (3.0, AUX), (4.0, KEY))):
        cx_box(ax, 1.2 + k * 4.2, 1.6, 2.6, 1.3, (r'$TIME(n)$', r'$TIME(n^2)$', r'$TIME(n^3)$')[k], c=c, fs=12.5)
        if k: ax.text(1.2 + k * 4.2 - 2.1, 1.6, r'$\subsetneq$', fontsize=20, ha='center', va='center', color=GOAL)
    ax.text(11.9, 1.6, '...', fontsize=18, ha='center', va='center'); ax.text(5.4, .2, 'כל ההפרדות האלה מוכחות', ha='center', fontsize=10.5)
