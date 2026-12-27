# P vs NP course, unit 26: monotone circuits and cliques


@cfig('C26-a')
def _():
    ax = cx_ax(7.2, 3.3, (-1.6, 9.0), (-1.75, 1.75), eq=True)
    ang = [math.pi / 2 - 2 * math.pi * i / 8 for i in range(8)]
    for x0, kind in ((0, 'Y'), (6.8, 'N')):
        pos = {i: (x0 + 1.35 * math.cos(a), 1.35 * math.sin(a)) for i, a in enumerate(ang)}
        if kind == 'Y':
            K = (0, 2, 3, 6); E = [(a, b) for a in K for b in K if a < b]; cols = {i: KEY if i in K else 'white' for i in range(8)}; ec = {e: KEY for e in E}
        else:
            col = [0, 1, 2, 0, 1, 2, 0, 1]; E = [(a, b) for a in range(8) for b in range(a + 1, 8) if col[a] != col[b]]; cols = {i: [GIVEN, GOAL, AUX][col[i]] for i in range(8)}; ec = {}
        cx_graph(ax, pos, E, cols=cols, labels={i: str(i + 1) for i in range(8)}, ec=ec, r=.19, fs=10, lw=1.1)
    ax.text(3.4, .3, 'חיובי: קליקה אחת', ha='center', fontsize=10, color=KEY); ax.text(3.4, -.3, 'שלילי: 3 צבעים', ha='center', fontsize=10, color=GIVEN)
    ax.text(2.3, .3, '', fontsize=5)


@cfig('C26-b')
def _():
    ax = cx_ax(7.2, 3.0, (-3.2, 9.4), (-2.6, 2.6), eq=True)
    for k in range(4):
        a = 90 * k + 45; t = math.radians(a)
        ax.add_patch(_El_c((1.15 * math.cos(t), 1.15 * math.sin(t)), 3.2, 1.15, angle=a, fc=[GIVEN, GOAL, AUX, KEY][k], alpha=.18, ec=[GIVEN, GOAL, AUX, KEY][k], lw=1.6))
        ax.text(1.75 * math.cos(t), 1.75 * math.sin(t), rf'$Z_{k + 1}$', fontsize=12, ha='center', va='center')
    ax.add_patch(_Ci_c((0, 0), .42, fc=INK, ec='none', zorder=5)); ax.text(0, 0, '$Z$', color='white', fontsize=12, ha='center', va='center', zorder=6)
    for x0, s in ((5.1, 0), (7.9, 3)):
        pos = {s + i: (x0 + 1.05 * math.cos(math.pi / 2 + 2 * math.pi * i / 3), -.15 + 1.05 * math.sin(math.pi / 2 + 2 * math.pi * i / 3)) for i in range(3)}
        cx_graph(ax, pos, [(s, s + 1), (s + 1, s + 2), (s, s + 2)], labels={s + i: str(s + i + 1) for i in range(3)}, r=.24)


@cfig('C26-c')
def _():
    ax = cx_ax(7.4, 2.7, (-.2, 14.4), (-.4, 4.4))
    ax.plot([.6, 13.6], [2.2, 2.2], color=GR, lw=1.4, zorder=1); ax.text(.5, 2.45, 'קטנה יותר', fontsize=9.5, ha='left', color='#57606a'); ax.text(13.6, 2.45, 'גדולה יותר', fontsize=9.5, ha='right', color='#57606a')
    cx_box(ax, 7, 2.2, 2.6, .9, 'השער המדויק', c=INK, fs=10.5, a=.1); ax.add_patch(_Re_c((5.7, 1.75), 2.6, .9, fc='white', ec='none', zorder=1.5))
    cx_arr(ax, (5.6, 3.1), (2.2, 3.1), c=GOAL, lw=2.2); ax.text(3.9, 3.55, 'זריקת קבוצות גדולות', ha='center', fontsize=10.5, color=GOAL); ax.text(3.0, 1.1, r'$\Pr\leq m^2(k/n)^{\ell+1}$', ha='center', fontsize=12.5); ax.text(3.0, .2, 'טעות על גרפים חיוביים', ha='center', fontsize=10)
    cx_arr(ax, (8.4, 3.1), (11.8, 3.1), c=GIVEN, lw=2.2); ax.text(10.1, 3.55, 'קטיפת חמניות', ha='center', fontsize=10.5, color=GIVEN); ax.text(11.0, 1.1, r'$\Pr\leq m^2\,2^{-p}$', ha='center', fontsize=12.5); ax.text(11.0, .2, 'טעות על גרפים שליליים', ha='center', fontsize=10)
