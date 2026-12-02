# Figures for the solved examples, grade 11 (S11-xx-eN)
from matplotlib.patches import Rectangle as _R11


@fig('S11-01-e1')
def _():
    ax = canvas(2.8, 2.8)
    k = 4
    for i in range(k + 1):
        for j in range(k + 1):
            new = i == k or j == k
            ax.add_patch(_R11((i, j), 1, 1, fc=GOAL if new else GIVEN, alpha=0.5 if new else 0.3, ec='white', lw=1.5))
    lab(ax, P(2, 2), '$k^2$', size=14); lab(ax, P(4.5, 2.5), '$2k+1$', c=GOAL, size=10)
    ax.text(2.5, 5.35, '$(k+1)^2$', ha='center', fontsize=11)
    ax.set_xlim(-0.2, 5.3); ax.set_ylim(-0.2, 5.8)


@fig('S11-01-e2')
def _():
    ax = canvas(5.0, 1.8)
    for i in range(7):
        ax.add_patch(_R11((i * 0.72, 0), 0.62, 0.9, fc=GIVEN, alpha=0.3, ec=GIVEN))
        ax.text(i * 0.72 + 0.31, 0.45, '$6m$', ha='center', va='center', fontsize=9)
    ax.add_patch(_R11((7 * 0.72 + 0.25, 0), 0.62, 0.9, fc=GOAL, alpha=0.35, ec=GOAL))
    ax.text(7 * 0.72 + 0.56, 0.45, '6', ha='center', va='center', fontsize=11)
    ax.text(7 * 0.72 + 0.1, 0.45, '+', ha='center', va='center', fontsize=13)
    ax.text(2.5, 1.2, r'$7^{k+1}-1 = 7\,(7^k-1)+6$', ha='center', fontsize=11)
    ax.text(2.5, -0.35, 'כל חלק מתחלק ב-6', ha='center', fontsize=9, color=GR)
    ax.set_xlim(-0.1, 6.0); ax.set_ylim(-0.6, 1.5)


@fig('S11-01-e3')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.6))
    n = np.arange(1, 9)
    ax.plot(n, 2.0 ** n, 'o-', color=GIVEN, label='$2^n$'); ax.plot(n, n ** 2, 's-', color=AUX, label='$n^2$')
    ax.axvspan(4.5, 8.5, color=GOAL, alpha=0.08); ax.text(6.5, 200, 'n ≥ 5', color=GOAL, ha='center')
    ax.set_yscale('log'); ax.set_xticks(n); ax.tick_params(labelsize=9)
    ax.legend(loc='upper left', fontsize=10, frameon=False)


@fig('S11-02-e1')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.4))
    s = np.cumsum([0.27 * 0.01 ** k for k in range(5)])
    ax.plot(range(1, 6), s, 'o-', color=GIVEN)
    ax.axhline(3 / 11, color=GOAL, ls='--', lw=1.2); ax.text(3.4, 0.2735, '3/11 = 0.272727…', color=GOAL, fontsize=9, va='bottom')
    for i, v in enumerate(s[:3]):
        ax.text(i + 1.1, v - 0.0012, f'{v:.6f}'.rstrip('0'), fontsize=8, color=GR)
    ax.set_ylim(0.2685, 0.2745); ax.set_xticks(range(1, 6)); ax.tick_params(labelsize=8); ax.set_xlabel('מספר איברים', fontsize=9)


@fig('S11-02-e2')
def _():
    ax = axes((-0.2, 6.2), (-0.5, 11))
    x0 = 0; h = 10
    ax.plot([0, 0], [10, 0], color=GIVEN, lw=2)
    for k in range(7):
        h /= 2; w = 0.9 * (0.82 ** k)
        xs = np.linspace(0, w, 40)
        ax.plot(x0 + xs, 4 * h * xs / w * (1 - xs / w), color=GIVEN if k % 2 == 0 else AUX, lw=2)
        if k < 3:
            ax.text(x0 + w / 2, h + 0.3, f'{h:g}', ha='center', fontsize=9, color=GOAL)
        x0 += w
    ax.text(2.6, 8.5, 'למטה 10+5+2.5+… = 20\nלמעלה 5+2.5+… = 10', fontsize=9, color=INK)
    ax.set_xticks([])


@fig('S11-02-e3')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.5))
    n = np.arange(1, 6); a = [2]
    for _ in range(4):
        a.append(3 * a[-1] - 2)
    ax.bar(n, a, color=GIVEN, alpha=0.75, label='$a_n$')
    ax.plot(n, 3.0 ** (n - 1) + 1, 'o', color=GOAL, label='$3^{n-1}+1$')
    for x, v in zip(n, a):
        ax.text(x, v + 2, str(v), ha='center', fontsize=9)
    ax.set_xticks(n); ax.tick_params(labelsize=9); ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S11-03-e1')
def _():
    ax = canvas(3.8, 2.8)
    C = P(0, 0); B = P(3.5, 0); A = P(4 * math.cos(math.radians(60)), 4 * math.sin(math.radians(60)))
    poly(ax, (A, B, C)); seg(ax, A, B, c=GOAL, lw=2.2)
    arc(ax, C, B, A, r=0.5, c=GIVEN, text='60°', tr=0.85)
    lab(ax, (C + B) / 2, 'a = 7', (0, -11), c=GIVEN, size=10); lab(ax, (C + A) / 2, 'b = 8', (-20, 4), c=GIVEN, size=10)
    lab(ax, (A + B) / 2, r'$c=\sqrt{57}$', (26, 6), c=GOAL, size=10)
    lab(ax, P(2.0, 0.9), r'$S=14\sqrt{3}$', c=KEY, size=10)
    pts(ax, A=(A, (0, 9)), B=(B, (8, -6)), C=(C, (-8, -6)))


@fig('S11-03-e2')
def _():
    ax = canvas(4.0, 2.6)
    A, B = P(0, 0), P(4.0, 0)
    a1, b1 = math.radians(40), math.radians(75)
    t = 4.0 * math.sin(b1) / math.sin(math.radians(65))
    Cp = P(t * math.cos(a1), t * math.sin(a1))
    poly(ax, (A, B, Cp)); seg(ax, B, Cp, c=GOAL, lw=2.2)
    arc(ax, A, B, Cp, r=0.55, c=GIVEN, text='40°', tr=0.9)
    arc(ax, B, Cp, A, r=0.45, c=GIVEN, text='75°', tr=0.8)
    arc(ax, Cp, A, B, r=0.4, c=AUX, text='65°', tr=0.72)
    lab(ax, (A + B) / 2, 'c = 10', (0, -11), c=GIVEN, size=10); lab(ax, (B + Cp) / 2, 'a ≈ 7.09', (34, 4), c=GOAL, size=10)
    pts(ax, A=(A, (-8, -6)), B=(B, (8, -6)), C=(Cp, (0, 9)))


@fig('S11-03-e3')
def _():
    ax = canvas(3.8, 2.6)
    A, C = P(0, 0), P(8 / 2, 0)
    # sides: AC=8 (scaled /2), AB=5, BC=7  -> angle at A is opposite 7 (beta in text): 60 deg
    B = P(2.5 * math.cos(math.radians(60)), 2.5 * math.sin(math.radians(60)))
    poly(ax, (A, B, C))
    arc(ax, A, C, B, r=0.5, c=GOAL, text='60°', tr=0.85)
    arc(ax, C, B, A, r=0.55, c=GIVEN, text='38.2°', tr=1.05, size=9)
    arc(ax, B, A, C, r=0.3, c=AUX, text='81.8°', tr=0.62, size=9)
    lab(ax, (A + C) / 2, '8', (0, -10)); lab(ax, (A + B) / 2, '5', (-8, 6)); lab(ax, (B + C) / 2, '7', (8, 6))


@fig('S11-04-e2')
def _():
    ax = canvas(4.0, 3.2)
    def p3(x, y, z):
        return P(x + 0.45 * y, z + 0.3 * y)
    s = 3.0
    base = [p3(-s, -s, 0), p3(s, -s, 0), p3(s, s, 0), p3(-s, s, 0)]
    T = p3(0, 0, 4); O = p3(0, 0, 0); M = p3(s, 0, 0)
    for i in range(4):
        hidden = i in (2, 3)
        seg(ax, base[i], base[(i + 1) % 4], c=GR if hidden else INK, ls='--' if hidden else '-', lw=1.3)
    for i, Vv in enumerate(base):
        seg(ax, T, Vv, c=GR if i == 3 else INK, ls='--' if i == 3 else '-', lw=1.3)
    seg(ax, T, O, c=AUX, ls='--', lw=1.5); seg(ax, O, base[1], c=GIVEN, ls='--', lw=1.6); seg(ax, O, M, c=KEY, ls='--', lw=1.6); seg(ax, T, M, c=KEY, lw=1.6)
    arc(ax, base[1], T, O, r=0.9, c=GIVEN, text=r'$\theta$', tr=1.3)
    arc(ax, M, T, O, r=0.7, c=KEY, text=r'$\varphi$', tr=1.05)
    lab(ax, (T + O) / 2, '4', (-8, 0), c=AUX, size=10)
    pts(ax, T=(T, (0, 9)), O=(O, (-10, -4)), M=(M, (10, -4)))


@fig('S11-05-e1')
def _():
    ax = axes((-1.5, 1.8), (-8, 10))
    curve(ax, lambda x: (x * x + 1) * (3 * x - 2), -1.4, 1.75, label='$f$')
    curve(ax, lambda x: 9 * x * x - 4 * x + 3, -1.1, 1.5, c=GOAL, lw=1.6, label="$f'$")
    ax.legend(loc='upper left', fontsize=10, frameon=False)
    ax.text(0.2, -6.5, "f' > 0: הפונקציה עולה תמיד", color=GOAL, fontsize=9)


@fig('S11-05-e2')
def _():
    ax = axes((-4, 10), (-10, 12))
    for x in (np.linspace(-4, 2.6, 200), np.linspace(3.4, 10, 200)):
        ax.plot(x, (2 * x + 1) / (x - 3), color=GIVEN, lw=2.2)
    for x in (np.linspace(-4, 2.0, 200), np.linspace(4.0, 10, 200)):
        ax.plot(x, -7 / (x - 3) ** 2, color=GOAL, lw=1.6)
    ax.axvline(3, color=GR, ls='--', lw=1)
    ax.text(5, 7, '$f$', color=GIVEN, fontsize=12); ax.text(5, -4.5, "$f'<0$", color=GOAL, fontsize=12)


@fig('S11-05-e3')
def _():
    ax = axes((-6, 6), (-1.5, 7))
    curve(ax, lambda x: np.sqrt(x * x + 9), -6, 6, label=r'$f=\sqrt{x^2+9}$')
    curve(ax, lambda x: x / np.sqrt(x * x + 9), -6, 6, c=GOAL, lw=1.6, label="$f'$")
    ax.axhline(1, color=GR, ls=':', lw=1); ax.axhline(-1, color=GR, ls=':', lw=1)
    mark(ax, 0, 3, '(0,3)', c=GIVEN, d=(6, 4))
    ax.legend(loc='upper center', fontsize=9, frameon=False)


@fig('S11-06-e3')
def _():
    ax = axes((-2, 4.6), (-7, 4.5))
    curve(ax, lambda x: x * np.sqrt(4 - x), -2, 4)
    mark(ax, 8 / 3, 16 / (3 * math.sqrt(3)), r'max $(\frac{8}{3},\,3.08)$', c=GOAL, d=(-40, 8))
    mark(ax, 4, 0, None, c=AUX); ax.plot([4, 4], [-1.2, 1.2], color=AUX, lw=1.6, ls='--')
    ax.text(4.1, -2.2, 'משיק\nאנכי', color=AUX, fontsize=9)


@fig('S11-07-e2')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(5.4, 2.6), gridspec_kw={'width_ratios': [1, 1.4]})
    a1.set_aspect('equal'); a1.axis('off')
    a1.add_patch(_R11((0, 0), 12, 12, fc=GIVEN, alpha=0.15, ec=INK))
    for (x, y) in [(0, 0), (10, 0), (0, 10), (10, 10)]:
        a1.add_patch(_R11((x, y), 2, 2, fc='white', ec=GOAL, ls='--'))
    a1.plot([2, 10, 10, 2, 2], [2, 2, 10, 10, 2], color=GR, ls=':', lw=1)
    a1.text(1, -1.3, 'x', ha='center', color=GOAL); a1.text(6, -1.3, '12 − 2x', ha='center', fontsize=9)
    a1.set_xlim(-0.5, 12.5); a1.set_ylim(-2.2, 12.5)
    x = np.linspace(0, 6, 200)
    a2.plot(x, x * (12 - 2 * x) ** 2, color=GIVEN, lw=2.2)
    a2.scatter([2], [128], color=GOAL, zorder=5); a2.annotate('(2,128)', (2, 128), xytext=(6, 4), textcoords='offset points', color=GOAL, fontsize=9)
    a2.set_xlabel('x', fontsize=9); a2.set_ylabel('V', fontsize=9); a2.tick_params(labelsize=8); a2.set_ylim(0, 145)


@fig('S11-07-e3')
def _():
    ax = axes((-0.5, 5.5), (-0.5, 3))
    ax.set_aspect('equal')
    curve(ax, np.sqrt, 0, 5.5, label=r'$y=\sqrt{x}$')
    Q = (2.5, math.sqrt(2.5)); r = math.sqrt(11) / 2
    t = np.linspace(0, np.pi, 200)
    ax.plot(3 + r * np.cos(t), r * np.sin(t), color=GR, ls=':', lw=1.2)
    ax.plot([3, Q[0]], [0, Q[1]], color=GOAL, lw=1.8)
    mark(ax, 3, 0, '(3,0)', c=INK, d=(4, -14)); mark(ax, *Q, r'$(2.5,\sqrt{2.5})$', c=GOAL, d=(-70, 8))
    ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S11-08-e1')
def _():
    f, ax = plt.subplots(figsize=(5.0, 1.9))
    ax.barh([1], [95], color=GOAL, alpha=0.85); ax.barh([1], [495], left=[95], color=GR, alpha=0.55)
    ax.barh([0], [100], color=GOAL, alpha=0.35); ax.barh([0], [9900], left=[100], color=GR, alpha=0.2)
    ax.set_xlim(0, 600); ax.set_yticks([0, 1]); ax.set_yticklabels(['כולם\n(חלק)', 'חיוביים'], fontsize=9)
    ax.text(47, 1, '95', ha='center', va='center', color='white', fontsize=9)
    ax.text(340, 1, '495 בריאים', ha='center', va='center', fontsize=9)
    ax.text(50, 0, '100 חולים', ha='center', va='center', fontsize=8)
    ax.text(590, 0, '9,900 בריאים →', ha='right', va='center', fontsize=8, color=GR)
    ax.set_title('95 / 590 ≈ 16%', fontsize=10, color=GOAL); ax.tick_params(labelsize=8)


@fig('S11-08-e2')
def _():
    from math import comb
    f, ax = plt.subplots(figsize=(4.4, 2.4))
    k = np.arange(7); p = [comb(6, i) / 64 for i in k]
    ax.bar(k, p, color=[GR if i == 0 else GOAL if i == 4 else GIVEN for i in k], alpha=0.85)
    for i in k:
        ax.text(i, p[i] + 0.008, f'{comb(6, i)}/64', ha='center', fontsize=8)
    ax.set_xticks(k); ax.tick_params(labelsize=9); ax.set_xlabel('מספר "עץ"', fontsize=9)


@fig('S11-08-e3')
def _():
    f, ax = plt.subplots(figsize=(3.0, 3.0))
    for i in range(1, 7):
        for j in range(1, 7):
            inA, inB = i % 2 == 0, i + j == 7
            c = KEY if inA and inB else GIVEN if inA else GOAL if inB else '#f6f8fa'
            ax.add_patch(_R11((i - 0.5, j - 0.5), 1, 1, fc=c, alpha=0.55 if c != '#f6f8fa' else 1, ec='white'))
    ax.set_xlim(0.5, 6.5); ax.set_ylim(0.5, 6.5); ax.set_aspect('equal')
    ax.set_xticks(range(1, 7)); ax.set_yticks(range(1, 7)); ax.tick_params(labelsize=8, length=0)
    ax.set_xlabel('הקובייה הראשונה', fontsize=9)
    for s in ax.spines.values():
        s.set_visible(False)


@fig('S11-09-e3')
def _():
    ax = axes((-1, 7), (-2.8, 2.8), w=4.6, h=2.6, grid=False)
    ax.set_aspect('equal')
    t = np.linspace(0, 2 * np.pi, 300)
    ax.plot(4 + 2 * np.cos(t), 2 * np.sin(t), color=GIVEN, lw=2)
    Pp = (4 + 2 * math.cos(2.0), 2 * math.sin(2.0))
    ax.plot([0, Pp[0]], [0, Pp[1]], color=GOAL, lw=1.6); ax.plot([3, Pp[0]], [0, Pp[1]], color=AUX, lw=1.6)
    mark(ax, 0, 0, 'A', c=INK, d=(-12, -12)); mark(ax, 3, 0, 'B', c=INK, d=(4, -12)); mark(ax, 4, 0, '(4,0)', c=GR, d=(4, 4))
    mark(ax, *Pp, 'P', c=GOAL, d=(-4, 8))
    ax.text(4.6, 2.2, 'PA = 2·PB', color=GOAL, fontsize=10)


@fig('S11-10-e1')
def _():
    ax = axes((-0.3, 2.6), (-0.3, 4.6), w=3.6, h=3.4)
    x = np.linspace(0, 2, 200)
    ax.fill_between(x, 0, x * x, color=GIVEN, alpha=0.3); ax.fill_between(x, x * x, 4, color=AUX, alpha=0.15)
    curve(ax, lambda x: x * x, 0, 2.2)
    ax.plot([0, 2, 2], [4, 4, 0], color=INK, lw=1)
    ax.text(1.45, 0.8, '8/3', color=GIVEN, fontsize=12); ax.text(0.45, 2.8, '16/3', color=AUX, fontsize=12)
    ax.text(0.1, 4.25, 'מלבן 2×4 = 8', fontsize=9)


@fig('S11-10-e2')
def _():
    ax = axes((-1.5, 2.5), (-2, 12))
    for C in (0, 2, 4, 6, 8):
        curve(ax, lambda x, C=C: 3 * x * x - 2 * x + C, -1.5, 2.5, c=GOAL if C == 4 else GR, lw=2.2 if C == 4 else 1)
    mark(ax, 1, 5, '(1,5)', c=GOAL, d=(8, -6))
    ax.text(-1.4, 10.5, '3x² − 2x + C', color=GR, fontsize=10)
