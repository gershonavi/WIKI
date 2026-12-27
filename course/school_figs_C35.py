# P vs NP course, unit 35: the crossing identity of note 000139


@cfig('C35-a')
def _():
    ax = cx_ax(7.4, 2.5, (-1.0, 15.4), (-1.3, 3.5), eq=True)
    N = lambda x0: {'a': (x0, 2.4), "a'": (x0 + 2.4, 2.4), "b'": (x0, 0), 'b': (x0 + 2.4, 0)}
    for x0, k in ((0, 0), (5.6, 1), (11.4, 2)):
        P = N(x0)
        if k == 0:
            for p, q in (('a', 'b'), ("a'", "b'")): ax.plot([P[p][0], P[q][0]], [P[p][1], P[q][1]], color=INK, lw=2.2)
        else:
            for p, q in ((('a', "a'"), ("b'", 'b')) if k == 1 else (('a', "b'"), ("a'", 'b'))):
                w = 3.4 if k == 1 else 1.1; h = 1.1 if k == 1 else 3.4; cx = (P[p][0] + P[q][0]) / 2; cy = (P[p][1] + P[q][1]) / 2; c = GIVEN if k == 1 else KEY
                ax.add_patch(_Bx_c((cx - w / 2, cy - h / 2), w, h, boxstyle='round,pad=0.02,rounding_size=0.3', fc=c, alpha=.18, ec=c, lw=1.5))
        for t, p in P.items():
            if k == 0: ax.add_patch(_Ci_c(p, .36, fc='white', ec=INK, lw=1.3, zorder=4))
            ax.text(p[0], p[1], f'${t}$', fontsize=13, ha='center', va='center', zorder=5)
    ax.text(3.9, 1.2, '$=$', fontsize=19, ha='center', va='center'); ax.text(9.5, 1.2, r'$-$', fontsize=21, ha='center', va='center')
    ax.text(6.8, -1.15, r"$[a=a']\,[b=b']$", fontsize=12, ha='center', color=GIVEN); ax.text(12.6, -1.15, r"$(a-b')\,(a'-b)$", fontsize=12, ha='center', color=KEY)


@cfig('C35-b')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0)); X = [16 * 2 ** i for i in range(9)]; U, V = [], []
    lg = lambda v: (v.bit_length() - 53) + math.log2(v >> (v.bit_length() - 53)) if v.bit_length() > 60 else math.log2(v)
    for n in X:
        j0, j1 = 3 * n // 16, 21 * n // 64; b = [1]
        for i in range(n): b.append(b[-1] * (n - i) // (i + 1))
        U.append(lg(sum(b[i] * 4 ** i for i in range(j1 - j0 + 1))) / n); V.append(lg(4 ** n - sum(b[s] * 3 ** (n - s) for s in range(j0, j1 + 1))) / n)
    ax.semilogx(X, U, 'o-', color=GIVEN, lw=2, ms=5, base=2, label='האיבר הראשון'); ax.semilogx(X, V, 's-', color=KEY, lw=2, ms=5, base=2, label='האיבר השני')
    ax.axhline(2, color=GR, ls='--', lw=1.1); ax.axhline(1, color=GR, ls=':', lw=1.1); ax.set_ylim(.5, 2.15); ax.set_xlabel('N', fontsize=11); ax.set_ylabel('ביטים שעוברים, חלקי N', fontsize=10); ax.legend(frameon=False, fontsize=10, loc='center right'); ax.tick_params(labelsize=9)


@cfig('C35-c')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.9)); t = np.linspace(0, .3, 100)
    ax.plot(t, 1.9 + 1.1 * t, color=GIVEN, lw=2.2, label='מיזוג למעלה'); ax.plot(t, 2 - .003 * t, color=KEY, lw=2.2, label='מיזוג הצדדים'); ax.axvline(.05, color=GR, ls=':', lw=1.2)
    ax.fill_between(t, 1.88, np.where(t < .05, 1.9 + 1.1 * t, 2 - .003 * t), color=AUX, alpha=.12); ax.text(.052, 1.885, '1/20', fontsize=10, color='#57606a')
    ax.set_ylim(1.88, 2.16); ax.set_xlabel('חלק הזוגות שבחרו באיבר השני', fontsize=10); ax.set_ylabel('ביטים לזוג, חלקי N', fontsize=10); ax.legend(frameon=False, fontsize=10, loc='upper left'); ax.tick_params(labelsize=9)
