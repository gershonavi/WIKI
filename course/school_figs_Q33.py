# Quantum course, unit 33: Shor's algorithm
from math import gcd as _g33


def _order33(a, N):
    r, x = 1, a % N
    while x != 1:
        x = x * a % N; r += 1
    return r


def _shor_dist33(a, N, t):
    Q = 2 ** t; r = _order33(a, N)
    y = np.arange(Q); P = np.zeros(Q)
    for x0 in range(r):
        m = len(range(x0, Q, r))
        amp = np.exp(2j * np.pi * np.outer(y, np.arange(m)) * r / Q).sum(axis=1) * np.exp(2j * np.pi * y * x0 / Q)
        P += np.abs(amp) ** 2 / (Q * m) / r
    return P / P.sum()


@fig('Q33-a')
def _():
    f, ax = plt.subplots(figsize=(6.6, 2.4))
    ax.axis('off'); ax.set_xlim(0, 11); ax.set_ylim(0, 2.6)
    items = [('בחירת a אקראי', GIVEN), ('מציאת סדר r (קוונטי)', GOAL), ('שברים משולבים', AUX), ('gcd: הגורמים', GIVEN)]
    xs = [1.3, 4.1, 6.9, 9.6]
    for (t, c), x in zip(items, xs):
        bx_av(ax, x, 1.4, 2.3, 0.9, t, c=c, fs=8.6)
    for a, b in zip(xs[:-1], xs[1:]):
        ar_av(ax, a + 1.15, 1.4, b - 1.15, 1.4, c=INK)
    ax.text(4.1, 0.45, 'החלק היחיד שקשה קלאסית', ha='center', fontsize=8.5, color=GOAL)
    plt.tight_layout()


@fig('Q33-b')
def _():
    f, ax = plt.subplots(figsize=(6.6, 2.8))
    ax.axis('off'); ax.set_xlim(-1.0, 6.6); ax.set_ylim(-0.6, 3.6); ax.set_aspect('equal')
    g = [(0, 'g', 0, 'H'), (0, 'g', 1, 'H'), (0, 'g', 2, 'H'), (1, 'G', (0, 1, 2, 3), r'$a^x$ mod $N$'), (2, 'G', (0, 1, 2), r'QFT$^{-1}$'), (3, 'm', 0, ''), (3, 'm', 1, ''), (3, 'm', 2, '')]
    circ_q(ax, 4, g, labels=[r'$|0\rangle$', r'$|0\rangle$', r'$|0\rangle$', r'$|1\rangle$'])
    plt.tight_layout()


@fig('Q33-c')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.8))
    P = _shor_dist33(2, 21, 9)
    ax.bar(np.arange(512), P, width=1.0, color=GOAL)
    for s in range(6):
        ax.axvline(s * 512 / 6, color=GR, ls=':', lw=0.8)
    ax.set_xlabel(r'$y$', fontsize=10); ax.set_ylabel('הסתברות', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q33-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.6))
    P = _shor_dist33(7, 15, 4)
    ax.bar(range(16), P, color=[GOAL if k % 4 == 0 else GR for k in range(16)])
    ax.set_xticks(range(16)); ax.set_xlabel(r'$y$', fontsize=10); ax.set_ylabel('הסתברות', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q33-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.6))
    P = _shor_dist33(2, 21, 9)
    peaks = [0, 85, 171, 256, 341, 427]
    vals = [P[p] for p in peaks]
    ax.bar(range(6), vals, color=GOAL)
    ax.set_xticks(range(6)); ax.set_xticklabels([str(p) for p in peaks], fontsize=9)
    for i, (p, v) in enumerate(zip(peaks, vals)):
        from fractions import Fraction
        fr = Fraction(p, 512).limit_denominator(21)
        ax.text(i, v + 0.005, f'{fr.numerator}/{fr.denominator}', ha='center', fontsize=9)
    ax.set_xlabel(r'$y$', fontsize=10); ax.set_ylabel('הסתברות', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q33-y1')
def _():
    f, ax = plt.subplots(figsize=(6.6, 2.6))
    ax.axis('off'); ax.set_xlim(0, 11); ax.set_ylim(0, 3)
    bx_av(ax, 1.4, 2.0, 2.4, 0.8, 'הודעה: 65', c=GIVEN, fs=9.5)
    bx_av(ax, 5.5, 2.0, 2.4, 0.8, 'מוצפן: 2790', c=GOAL, fs=9.5)
    bx_av(ax, 9.6, 2.0, 2.4, 0.8, 'מפוענח: 65', c=GIVEN, fs=9.5)
    ar_av(ax, 2.6, 2.0, 4.3, 2.0, c=INK); ar_av(ax, 6.7, 2.0, 8.4, 2.0, c=INK)
    ax.text(3.45, 0.9, r'$m^{17}\ \mathrm{mod}\ 3233$', ha='center', fontsize=10)
    ax.text(7.55, 0.9, r'$c^{2753}\ \mathrm{mod}\ 3233$', ha='center', fontsize=10)
    plt.tight_layout()


@fig('Q33-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    yrs = ['2012', '2019', '2025']; q = [1e9, 2e7, 1e6]
    ax.bar(range(3), q, color=[GR, AUX, GOAL]); ax.set_yscale('log')
    ax.set_xticks(range(3)); ax.set_xticklabels(yrs, fontsize=9.5)
    for i, v in enumerate(q):
        ax.text(i, v * 1.4, f'{v:.0e}'.replace('e+0', 'e'), ha='center', fontsize=9)
    ax.set_ylabel('קיוביטים פיזיים', fontsize=8.6); ax.tick_params(labelsize=8); ax.set_ylim(1e5, 1e10)
    plt.tight_layout()


@fig('Q33-y3')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.6))
    N = 21; As = [a for a in range(2, N) if _g33(a, N) == 1]
    for a in As:
        r = _order33(a, N); good = r % 2 == 0 and pow(a, r // 2, N) != N - 1
        ax.bar(a, r, color=GOAL if good else GR)
        ax.text(a, r + 0.15, str(r), ha='center', fontsize=8)
    ax.set_xticks(As); ax.set_xlabel(r'$a$', fontsize=10); ax.set_ylabel(r'$r$', fontsize=10); ax.tick_params(labelsize=8)
    plt.tight_layout()
