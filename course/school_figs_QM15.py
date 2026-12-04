# Quantum course, math lesson M15: computation and complexity
from fractions import Fraction as _Fr15


@fig('QM15-a')
def _():
    f, ax = plt.subplots(figsize=(6.4, 2.6))
    ax.axis('off'); ax.set_xlim(-0.5, 12); ax.set_ylim(-0.4, 3.0)
    tape = list('1011001') + ['_'] * 4
    for i, c in enumerate(tape):
        ax.add_patch(_Re_av((i, 0), 0.95, 0.9, fc='white', ec=INK)); ax.text(i + 0.47, 0.45, c, ha='center', va='center', fontsize=12)
    ax.annotate('', xy=(3.47, 0.95), xytext=(3.47, 1.6), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=2))
    bx_av(ax, 3.47, 2.15, 2.0, 0.8, 'מצב: q2', c=GOAL, fs=10)
    ax.text(7.5, 2.15, 'טבלת מעברים', fontsize=9, ha='center', color=INK)
    ax.text(7.5, 1.6, r'$(q,s)\to(q^{\prime},s^{\prime},\leftarrow/\rightarrow)$', fontsize=10, ha='center')
    plt.tight_layout()


@fig('QM15-b')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    n = np.linspace(1, 60, 300)
    for y, lab, c in [(n, 'n', GIVEN), (n * np.log2(n), 'n log n', AUX), (n ** 3, 'n³', KEY), (2 ** n, '2ⁿ', GOAL)]:
        ax.semilogy(n, y, color=c, lw=2, label=lab)
    ax.set_xlabel('גודל הקלט', fontsize=8.6); ax.set_ylabel('צעדים', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM15-c')
def _():
    f, ax = plt.subplots(figsize=(5.6, 3.8))
    from matplotlib.patches import Ellipse as _E
    for (cx, cy, w, h, c, lab, tx, ty) in [(0, 0, 9, 6.4, GR, 'PSPACE', 0, 2.75), (-0.9, -0.5, 5.6, 4.2, GIVEN, 'NP', -2.6, 1.2), (0.9, -0.5, 5.4, 4.0, GOAL, 'BQP', 2.6, 1.2), (0, -0.9, 2.4, 2.0, AUX, 'P', 0, -0.9)]:
        ax.add_patch(_E((cx, cy), w, h, fc=c, alpha=0.15, ec=c, lw=1.8)); ax.text(tx, ty, lab, ha='center', fontsize=11, color=c)
    ax.text(0, 0.55, 'פירוק לגורמים', ha='center', fontsize=8.6)
    ax.text(-2.7, -1.4, 'SAT', ha='center', fontsize=9)
    ax.set_xlim(-4.8, 4.8); ax.set_ylim(-3.6, 3.4); ax.set_aspect('equal'); ax.axis('off')
    plt.tight_layout()


@fig('QM15-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    x = 0.71424
    cf = []; y = x
    for _ in range(8):
        a = int(np.floor(y)); cf.append(a); fr = y - a
        if fr < 1e-9: break
        y = 1 / fr
    conv = []
    for k in range(1, len(cf) + 1):
        v = _Fr15(cf[k - 1])
        for a in reversed(cf[:k - 1]):
            v = a + 1 / v
        if v.denominator > 40: break
        conv.append(v)
    ax.semilogy(range(1, len(conv) + 1), [abs(float(c) - x) for c in conv], 'o-', color=GOAL, lw=2)
    for i, c in enumerate(conv):
        ax.text(i + 1.08, abs(float(c) - x) * 1.4, f'{c.numerator}/{c.denominator}', fontsize=10)
    ax.set_xticks(range(1, len(conv) + 1)); ax.set_xlabel('שלב', fontsize=8.6); ax.set_ylabel('שגיאה', fontsize=8.6); ax.tick_params(labelsize=8)
    ax.set_xlim(0.6, len(conv) + 0.8)
    plt.tight_layout()


@fig('QM15-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    b = np.linspace(64, 4096, 300); n = b * np.log(2)
    gnfs = np.exp(1.923 * n ** (1 / 3) * np.log(n) ** (2 / 3))
    ax.semilogy(b, gnfs, color=GIVEN, lw=2.2, label='הטוב הקלאסי (GNFS)')
    ax.semilogy(b, b ** 3, color=GOAL, lw=2.2, label='שור')
    ax.set_xlabel('ביטים במספר', fontsize=8.6); ax.set_ylabel('סדר גודל של פעולות', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM15-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    x = np.arange(0, 13)
    ax.plot(x, [pow(7, int(k), 15) for k in x], 'o-', color=GOAL, lw=1.6, ms=6)
    ax.set_xlabel(r'$x$', fontsize=10); ax.set_ylabel(r'$7^x\ \mathrm{mod}\ 15$', fontsize=10); ax.tick_params(labelsize=8)
    for k in range(0, 13, 4):
        ax.axvline(k, color=GR, ls=':')
    plt.tight_layout()


@fig('QM15-y2')
def _():
    f, ax = plt.subplots(figsize=(3.8, 3.6))
    M = np.eye(8); M[[6, 7]] = M[[7, 6]]
    ax.imshow(M, cmap='Reds', vmin=0, vmax=1.3)
    labs = [format(i, '03b') for i in range(8)]
    ax.set_xticks(range(8)); ax.set_xticklabels(labs, fontsize=7, rotation=90); ax.set_yticks(range(8)); ax.set_yticklabels(labs, fontsize=7)
    ax.set_title('Toffoli', fontsize=10)
    plt.tight_layout()


@fig('QM15-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    a, b = 1071, 462; rs = [a, b]
    while rs[-1]:
        rs.append(rs[-2] % rs[-1])
    ax.bar(range(len(rs) - 1), rs[:-1], color=[GIVEN] * (len(rs) - 2) + [GOAL])
    for i, r in enumerate(rs[:-1]):
        ax.text(i, r + 15, str(r), ha='center', fontsize=9.5)
    ax.set_xticks(range(len(rs) - 1)); ax.set_xlabel('שלב', fontsize=8.6); ax.tick_params(labelsize=8); ax.set_ylim(0, 1200)
    plt.tight_layout()
