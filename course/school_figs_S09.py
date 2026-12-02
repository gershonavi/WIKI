# Grade 9 lessons (S09-xx)

@fig('S09-01-a')
def _():  # (a+b)^2 area model
    ax = canvas(3.2, 3.2)
    a, b = 2.0, 1.1
    s = a + b
    for (x, y, w, h, c, t) in ((0, b, a, a, GIVEN, '$a^2$'), (a, b, b, a, KEY, '$ab$'), (0, 0, a, b, KEY, '$ab$'), (a, 0, b, b, GOAL, '$b^2$')):
        poly(ax, (P(x, y), P(x + w, y), P(x + w, y + h), P(x, y + h)), fill=c, alpha=0.18, lw=1.4)
        lab(ax, P(x + w / 2, y + h / 2), t, c=c, size=13)
    lab(ax, P(a / 2, s), '$a$', (0, 9)); lab(ax, P(a + b / 2, s), '$b$', (0, 9))
    lab(ax, P(0, b + a / 2), '$a$', (-9, 0)); lab(ax, P(0, b / 2), '$b$', (-9, 0))


@fig('S09-01-b')
def _():  # a^2 - b^2 = (a-b)(a+b)
    ax = canvas(5.4, 2.6)
    a, b = 2.2, 0.9
    poly(ax, (P(0, 0), P(a, 0), P(a, a), P(0, a)), fill=GIVEN, alpha=0.15, lw=1.4)
    poly(ax, (P(a - b, a - b), P(a, a - b), P(a, a), P(a - b, a)), fill='white', alpha=1, lw=1.4)
    lab(ax, P(a - b / 2, a - b / 2), '$b^2$', c=GR)
    lab(ax, P(a / 2, -0.15), '$a$', (0, -6))
    # rearranged rectangle
    x0 = 3.0
    poly(ax, (P(x0, 0), P(x0 + a + b, 0), P(x0 + a + b, a - b), P(x0, a - b)), fill=GOAL, alpha=0.15, lw=1.4)
    seg(ax, P(x0 + a, 0), P(x0 + a, a - b), c=GR, ls='--', lw=1)
    lab(ax, P(x0 + (a + b) / 2, 0), '$a+b$', (0, -10), c=GOAL); lab(ax, P(x0 + a + b, (a - b) / 2), '$a-b$', (18, 0), c=GOAL)
    lab(ax, P(2.6, a / 2), r'$\Rightarrow$', size=16)


@fig('S09-02-a')
def _():  # number line solution of inequality
    f, ax = plt.subplots(figsize=(5.0, 1.0))
    ax.set_xlim(-3.5, 6.5); ax.set_ylim(-1, 1); ax.axis('off')
    ax.annotate('', (6.4, 0), (-3.4, 0), arrowprops=dict(arrowstyle='->', color=INK, lw=1.2))
    for k in range(-3, 7):
        ax.plot([k, k], [-0.12, 0.12], color=INK, lw=1); ax.text(k, -0.5, str(k), ha='center', fontsize=9)
    ax.plot([-3.4, 2], [0, 0], color=GOAL, lw=4, alpha=0.6)
    ax.scatter([2], [0], s=60, facecolor='white', edgecolor=GOAL, lw=2, zorder=5)
    ax.text(-1, 0.45, '$x<2$', color=GOAL, ha='center')


@fig('S09-03-a')
def _():  # slope
    ax = axes((-3, 5), (-2, 6))
    curve(ax, lambda x: 2 * x - 1, -3, 5, c=GIVEN, label='$y=2x-1$')
    curve(ax, lambda x: -0.5 * x + 3, -3, 5, c=GOAL, label=r'$y=-\frac{1}{2}x+3$')
    ax.plot([1, 2, 2], [1, 1, 3], color=KEY, lw=1.6, ls='--')
    ax.text(1.5, 0.55, '1', color=KEY, ha='center'); ax.text(2.15, 2, '2', color=KEY)
    mark(ax, 0, -1, '(0,−1)', c=GIVEN, d=(6, -12)); mark(ax, 0, 3, '(0,3)', c=GOAL, d=(6, 4))
    ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S09-04-a')
def _():  # system of equations
    ax = axes((-1, 7), (-1, 7))
    curve(ax, lambda x: 6 - x, -1, 7, c=GIVEN, label='$x+y=6$')
    curve(ax, lambda x: 2 * x - 3, -1, 7, c=GOAL, label='$2x-y=3$')
    mark(ax, 3, 3, '(3,3)', c=KEY, d=(8, -4))
    ax.legend(loc='upper right', fontsize=9, frameon=False)


@fig('S09-04-b')
def _():  # three cases
    f, axs = plt.subplots(1, 3, figsize=(6.6, 2.1))
    for a_, (title, fs) in zip(axs, (('one solution', ((1, 0), (-1, 4))), ('no solution', ((1, 0), (1, 2))), ('infinitely many', ((1, 1), (1, 1))))):
        a_.set_xlim(-1, 5); a_.set_ylim(-1, 5); a_.set_xticks([]); a_.set_yticks([])
        a_.spines['top'].set_visible(False); a_.spines['right'].set_visible(False)
        for (m, b), c, lw in zip(fs, (GIVEN, GOAL), (3.5, 1.8)):
            x = np.linspace(-1, 5, 50); a_.plot(x, m * x + b, color=c, lw=lw)
        a_.set_title(title, fontsize=9)


@fig('S09-05-a')
def _():  # completing the square
    ax = canvas(3.2, 3.2)
    x, h = 2.0, 0.8   # x^2 + 2*h*x, missing h^2
    poly(ax, (P(0, 0), P(x, 0), P(x, x), P(0, x)), fill=GIVEN, alpha=0.18, lw=1.4)
    poly(ax, (P(x, 0), P(x + h, 0), P(x + h, x), P(x, x)), fill=KEY, alpha=0.18, lw=1.4)
    poly(ax, (P(0, x), P(x, x), P(x, x + h), P(0, x + h)), fill=KEY, alpha=0.18, lw=1.4)
    poly(ax, (P(x, x), P(x + h, x), P(x + h, x + h), P(x, x + h)), c=GOAL, fill=GOAL, alpha=0.25, lw=1.4, ls='--')
    lab(ax, P(x / 2, x / 2), '$x^2$', c=GIVEN, size=13); lab(ax, P(x + h / 2, x / 2), r'$\frac{b}{2}x$', c=KEY)
    lab(ax, P(x / 2, x + h / 2), r'$\frac{b}{2}x$', c=KEY); lab(ax, P(x + h / 2, x + h / 2), '?', c=GOAL)
    lab(ax, P(x / 2, 0), '$x$', (0, -9)); lab(ax, P(x + h / 2, 0), r'$\frac{b}{2}$', (0, -11))


@fig('S09-05-b')
def _():
    ax = axes((-3, 6), (-8, 8))
    curve(ax, lambda x: x * x - 3 * x - 4, -2.5, 5.5, c=GIVEN, label='$y=x^2-3x-4$')
    mark(ax, -1, 0, '−1', d=(-14, 8)); mark(ax, 4, 0, '4', d=(4, 8))
    ax.legend(loc='upper left', fontsize=9, frameon=False)


@fig('S09-06-a')
def _():  # parabola anatomy
    ax = axes((-2, 6), (-5, 6))
    f = lambda x: (x - 2) ** 2 - 4
    curve(ax, f, -1.2, 5.2, c=GIVEN, label='$y=x^2-4x$')
    ax.axvline(2, color=AUX, ls='--', lw=1.2)
    mark(ax, 2, -4, 'vertex (2,−4)', c=GOAL, d=(8, -4))
    mark(ax, 0, 0, '0', c=KEY, d=(-12, 6)); mark(ax, 4, 0, '4', c=KEY, d=(4, 6))
    ax.text(2.1, 5, '$x=2$', color=AUX, fontsize=9)
    ax.legend(loc='upper right', fontsize=9, frameon=False)


@fig('S09-06-b')
def _():  # effect of a
    ax = axes((-3, 3), (-4, 6))
    for a_, c, t in ((1, GIVEN, 'x^2'), (2, GOAL, '2x^2'), (0.5, KEY, '0.5x^2'), (-1, AUX, '-x^2')):
        curve(ax, lambda x, a_=a_: a_ * x * x, -3, 3, c=c, lw=1.8, label=f'$y={t}$')
    ax.legend(loc='lower right', fontsize=8, frameon=False)


@fig('S09-07-a')
def _():  # sqrt(2) on number line via Pythagoras
    ax = canvas(4.6, 2.2)
    seg(ax, P(-0.3, 0), P(2.6, 0))
    for k in range(3):
        seg(ax, P(k, -0.06), P(k, 0.06)); lab(ax, P(k, 0), f'${k}$', (0, -11))
    poly(ax, (P(0, 0), P(1, 0), P(1, 1), P(0, 1)), c=GIVEN, lw=1.4)
    seg(ax, P(0, 0), P(1, 1), c=GOAL, lw=2.2)
    th = np.linspace(0, np.pi / 4, 50)
    ax.plot(math.sqrt(2) * np.cos(th), math.sqrt(2) * np.sin(th), color=AUX, ls='--')
    dot(ax, P(math.sqrt(2), 0), c=GOAL); lab(ax, P(math.sqrt(2), 0), r'$\sqrt{2}$', (2, -12), c=GOAL)


@fig('S09-08-a')
def _():
    ax = axes((-3, 5), (-6, 6))
    x1 = np.linspace(-3, 0.9, 200); x2 = np.linspace(1.1, 5, 200)
    for x in (x1, x2):
        ax.plot(x, 2 / (x - 1), color=GIVEN, lw=2.2)
    ax.axvline(1, color=GOAL, ls='--', lw=1.2)
    ax.text(1.1, 5.2, '$x\\neq1$', color=GOAL, fontsize=10)
    ax.text(2.2, 3.4, r'$y=\frac{2}{x-1}$', color=GIVEN, fontsize=11)


@fig('S09-09-a')
def _():  # bar chart, mean vs median
    f, ax = plt.subplots(figsize=(5.0, 2.6))
    grades = [55, 60, 70, 70, 75, 80, 80, 80, 90, 100]
    vals, counts = np.unique(grades, return_counts=True)
    ax.bar(vals, counts, width=4, color=GIVEN, alpha=0.7)
    ax.axvline(np.mean(grades), color=GOAL, lw=2, label=f'mean {np.mean(grades):g}')
    ax.axvline(np.median(grades), color=KEY, lw=2, ls='--', label=f'median {np.median(grades):g}')
    ax.set_xticks(vals); ax.set_yticks([0, 1, 2, 3]); ax.legend(fontsize=9, frameon=False)
    ax.tick_params(labelsize=9)


@fig('S09-09-b')
def _():  # probability tree
    ax = canvas(5.0, 2.8)
    R = P(0, 0)
    L1 = {'R': P(1.8, 0.9), 'B': P(1.8, -0.9)}
    seg(ax, R, L1['R'], c=GOAL); seg(ax, R, L1['B'], c=GIVEN)
    lab(ax, (R + L1['R']) / 2, '3/5', (-6, 9), c=GOAL); lab(ax, (R + L1['B']) / 2, '2/5', (-6, -9), c=GIVEN)
    ends = {('R', 'R'): ('2/4', GOAL), ('R', 'B'): ('2/4', GIVEN), ('B', 'R'): ('3/4', GOAL), ('B', 'B'): ('1/4', GIVEN)}
    for (a_, b_), (pr, c) in ends.items():
        base = L1[a_]
        tgt = base + P(1.8, 0.45 if b_ == 'R' else -0.45)
        seg(ax, base, tgt, c=c)
        lab(ax, (base + tgt) / 2, pr, (0, 8 if b_ == 'R' else -8), c=c, size=9)
        lab(ax, tgt, a_ + b_, (14, 0), size=10)
    for k, p in L1.items():
        dot(ax, p); lab(ax, p, k, (0, 10 if k == 'R' else -10))
    dot(ax, R)
