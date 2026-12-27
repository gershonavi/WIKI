# P vs NP course, unit 35b: one saving step of note 000139


@cfig('C35b-a')
def _():
    ax = cx_ax(8.6, 3.2, (-1.2, 18.2), (-1.7, 4.6), eq=True)
    def host(x, y, w, h, c):
        ax.add_patch(_Bx_c((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.02,rounding_size=0.35', fc=c, alpha=.15, ec=c, lw=1.5, zorder=1))
    def dots(x0, P):
        for t, (x, y) in P.items():
            ax.plot([x0 + x], [y], 'o', color=INK, ms=5, zorder=5)
    P = {"a": (0, 0), "a'": (3, 0), "b'": (0, 3), "b": (3, 3)}
    # original
    ax.plot([0, 3], [0, 3], color=INK, lw=2.4); ax.plot([3, 0], [0, 3], color=INK, lw=2.4); dots(0, P)
    for t, x, y in (('$a$', -.45, 0), ("$a'$", 3.5, 0), ("$b'$", -.45, 3), ('$b$', 3.45, 3)): ax.text(x, y, t, fontsize=13, ha='center', va='center')
    ax.text(.75, .35, '$p_0$', fontsize=12, color=GOAL); ax.text(1.8, .35, '$p_1$', fontsize=12, color=GOAL)
    ax.text(1.5, -1.35, 'זוג החוטים', fontsize=11, ha='center')
    # outward
    x0 = 7; host(x0, 1.5, 1.5, 4.3, KEY); host(x0 + 3.2, 1.5, 1.5, 4.3, KEY)
    for t, x, y in (('$a$', x0, 0), ("$b'$", x0, 3), ("$a'$", x0 + 3.2, 0), ('$b$', x0 + 3.2, 3)): ax.text(x, y, t, fontsize=13, ha='center', va='center')
    for y in (1.15, 1.85): ax.plot([x0 + .78, x0 + 2.42], [y, y], color=INK, lw=2.4)
    ax.text(x0 + 1.6, 2.25, '$s/2$', fontsize=12, ha='center', color=GOAL); ax.text(x0 + 1.6, .5, '$s/2$', fontsize=12, ha='center', color=GOAL); ax.text(x0 + 1.6, -1.35, 'מתאם החוצה', fontsize=11, ha='center')
    # inward
    x0 = 13.5; host(x0 + 1.6, 0, 4.6, 1.3, GIVEN); host(x0, 3, 1.3, 1.3, GIVEN); host(x0 + 3.2, 3, 1.3, 1.3, GIVEN)
    for t, x, y in (('$a$', x0, 0), ("$b'$", x0, 3), ("$a'$", x0 + 3.2, 0), ('$b$', x0 + 3.2, 3)): ax.text(x, y, t, fontsize=13, ha='center', va='center')
    ax.plot([x0 + 3.2] * 2, [.68, 2.32], color=INK, lw=2.4); ax.plot([x0 + .68, x0 + 2.52], [3, 3], color=INK, lw=2.4)
    ax.text(x0 + 3.55, 1.5, '$t$', fontsize=12, color=GOAL); ax.text(x0 + 1.6, 3.35, '$p_1$', fontsize=12, ha='center', color=GOAL); ax.text(x0 + 1.6, -1.35, 'מתאם פנימה', fontsize=11, ha='center')


@cfig('C35b-b')
def _():
    ax = cx_ax(8.6, 3.9, (-.8, 20.4), (-2.0, 6.6))
    names = ['1,0', '1,1', '2,0', '2,1']; cc = [GIVEN, GIVEN, KEY, KEY]
    X = [1.2 + 2.1 * i for i in range(4)]
    ax.add_patch(_Bx_c((.2, -.7), 8.2, 1.4, boxstyle='round,pad=0.02,rounding_size=0.35', fc='#8c959f', alpha=.12, ec=GR, lw=1.2))
    for t, x, c in (('$v$', 2.0, GIVEN), ("$v'$", 6.6, KEY)):
        ax.add_patch(_Bx_c((x - 1.7, 4.4), 3.4, 1.3, boxstyle='round,pad=0.02,rounding_size=0.35', fc=c, alpha=.15, ec=c, lw=1.3)); ax.text(x, 5.05, t, fontsize=14, ha='center', va='center')
    for i, x in enumerate(X):
        for k, (tx, c) in enumerate(((2.0, GIVEN), (6.6, KEY))):
            diag = (i < 2) == (k == 0); j = i % 2
            xe = tx - 1.2 + .8 * i
            ax.plot([x, xe], [.35, 4.4], color=GR if diag else (GOAL if j == 0 else AUX), lw=1.3 if diag else 2.6, ls=(0, (4, 2)) if diag else '-', zorder=2)
        ax.add_patch(_Ci_c((x, 0), .52, fc=cc[i], ec=INK, lw=1.2, zorder=4)); ax.text(x, 0, names[i], color='white', fontsize=9.5, ha='center', va='center', zorder=5)
    ax.text(4.3, -1.5, 'הסיב של u: ארבעה עותקים', fontsize=10.5, ha='center')
    # after outward merge
    x0 = 12.2
    for t, x, c, s in (('$v$', x0, GIVEN, '1,0   1,1'), ("$v'$", x0 + 6, KEY, '2,0   2,1')):
        ax.add_patch(_Bx_c((x - 1.6, 1.2), 3.2, 3.2, boxstyle='round,pad=0.02,rounding_size=0.35', fc=c, alpha=.15, ec=c, lw=1.4)); ax.text(x, 3.6, t, fontsize=14, ha='center', va='center')
        ax.text(x, 2.1, s, fontsize=10.5, ha='center', va='center', color=c)
    for y, c in ((3.5, GOAL), (3.1, GOAL), (2.4, AUX), (2.0, AUX)): ax.plot([x0 + 1.62, x0 + 4.38], [y, y], color=c, lw=2.4)
    ax.text(x0 + 3, .3, 'אחרי מיזוג החוצה: האלכסוניים נעלמו', fontsize=10.5, ha='center')


@cfig('C35b-c')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.9)); t = np.linspace(0, .15, 100); a, b = 1.81 * (1 - t) + 5 * t, 2 * (1 - t) + (511 / 256) ** 2 / 2 * t
    ax.plot(t, a, color=GIVEN, lw=2.2, label='מיזוג פנימה'); ax.plot(t, b, color=KEY, lw=2.2, label='מיזוג החוצה'); ax.axhline(2, color=GR, ls='--', lw=1.1)
    ax.fill_between(t, 1.78, np.minimum(a, b), color=AUX, alpha=.12); ax.set_ylim(1.78, 2.3)
    ax.set_xlabel('חלק הזוגות שבחרו באיבר השני', fontsize=10); ax.set_ylabel('אנרגיה לזוג', fontsize=10); ax.legend(frameon=False, fontsize=10, loc='upper left'); ax.tick_params(labelsize=9)
