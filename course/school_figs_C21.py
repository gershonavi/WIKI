# P vs NP course, unit 21: Boolean circuits


@cfig('C21-a')
def _():
    ax = cx_ax(6.8, 3.2, (-.6, 10.4), (-.3, 5.0))
    for y, t in ((4.4, 'a'), (3.2, 'b'), (1.0, 'c')): ax.text(-.2, y, t, fontsize=14, ha='center', va='center')
    G = [(2.6, 3.8, 'XOR', GIVEN, 1), (5.6, 3.2, 'XOR', GIVEN, 2), (2.6, 2.2, 'AND', AUX, 3), (5.6, 1.4, 'AND', AUX, 4), (8.0, 1.8, 'OR', KEY, 5)]
    for a, b in [((0, 4.4), (2.0, 4.0)), ((0, 3.2), (2.0, 3.6)), ((0, 4.3), (2.0, 2.4)), ((0, 3.1), (2.0, 2.0)), ((3.2, 3.8), (5.0, 3.4)), ((3.9, 1.12), (5.05, 2.85)), ((3.2, 3.7), (5.0, 1.6)), ((0, .95), (5.0, 1.2)), ((3.2, 2.2), (7.4, 2.0)), ((6.2, 1.4), (7.4, 1.6)), ((6.2, 3.2), (9.6, 3.2)), ((8.6, 1.8), (9.6, 1.8))]: cx_arr(ax, a, b, lw=1.2)
    ax.plot(3.9, 1.12, 'o', color=INK, ms=4, zorder=3)
    for x, y, t, c, i in G: cx_box(ax, x, y, 1.15, .72, t, c=c, fs=10); ax.text(x - .5, y + .5, str(i), fontsize=8.5, color='#57606a')
    ax.text(10.0, 3.2, 'סכום', fontsize=10.5, ha='center', va='center'); ax.text(10.0, 1.8, 'נשא', fontsize=10.5, ha='center', va='center')


@cfig('C21-b')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.2))
    n = np.arange(3, 31); lo = []
    for k in n:
        a, b = 1, 2 ** int(k)
        while a < b:
            m = (a + b + 1) // 2
            if m * (4 + 2 * math.log2(m + int(k) + 2)) < 2 ** int(k): a = m
            else: b = m - 1
        lo.append(a)
    ax.semilogy(n, 12 * 2.0 ** n / n + 6 * 2 ** (n / 2), color=AUX, lw=2.2, label='חסם עליון לכל פונקציה'); ax.semilogy(n, lo, color=GOAL, lw=2.2, label='חסם תחתון לרוב הפונקציות'); ax.semilogy(n, 4.56 * n, color=GIVEN, lw=2.2, ls='--', label='הטוב ביותר לפונקציה מפורשת: 4.56n')
    ax.set_xlabel('מספר הכניסות n', fontsize=10); ax.set_ylabel('מספר השערים', fontsize=10); ax.legend(frameon=False, fontsize=9.5); ax.tick_params(labelsize=9)


@cfig('C21-c')
def _():
    ax = cx_ax(7.0, 3.3, (-.4, 13.4), (-1.1, 5.2))
    def rec(d, x0, x1, bits):
        x, y = (x0 + x1) / 2, 4.6 - d * 1.35
        if d == 2: cx_box(ax, x, y, 2.2, .7, f'$f_{{{bits}}}(z)$', c=KEY, fs=11.5); return (x, y)
        for i, (a, b) in enumerate(((x0, x), (x, x1))):
            p = rec(d + 1, a, b, bits + str(i)); ax.plot([x, p[0]], [y - .3, p[1] + .35], color=GR, lw=1.4, zorder=1); ax.text((x + p[0]) / 2, (y + p[1]) / 2 + .08, str(i), fontsize=10, ha='center', va='center', bbox=dict(fc='white', ec='none', pad=1), zorder=2)
        cx_box(ax, x, y, 1.5, .62, ['$y_1$', '$y_2$'][d], c=GIVEN, fs=12); return (x, y)
    rec(0, 0, 13, '')
    cx_box(ax, 6.5, -.4, 12.6, .7, 'מאגר משותף: כל הפונקציות של z, כל אחת מחושבת פעם אחת', c=AUX, fs=10)
    for x in (1.6, 4.9, 8.1, 11.4): cx_arr(ax, (x, 0), (x, 1.5), lw=1.2)


@cfig('C21-d')
def _():
    ax = cx_ax(7.2, 2.7, (0, 13.2), (-.3, 4.0))
    cx_box(ax, 2.2, 2.2, 3.0, 1.5, 'מכונה אחת', c=GIVEN, fs=11.5); ax.text(2.2, .8, 'תיאור סופי, לכל n', ha='center', fontsize=10)
    for k in range(4):
        w = .7 + k * .38; x = 6.2 + k * 1.75; cx_box(ax, x, 2.2, w, w, f'$C_{k + 1}$', c=KEY, fs=11)
    ax.text(12.8, 2.2, '...', fontsize=16, ha='center', va='center'); ax.text(9.0, .8, 'מעגל נפרד לכל אורך, בלי קשר ביניהם', ha='center', fontsize=10)
