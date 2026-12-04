# Quantum course, unit 39: quantum error correction


@fig('Q39-a')
def _():
    f, ax = plt.subplots(figsize=(6.6, 3.0))
    ax.axis('off'); ax.set_xlim(-1.0, 7.6); ax.set_ylim(-0.6, 4.6); ax.set_aspect('equal')
    g = [(0, 'c', (0, 1), ''), (1, 'c', (0, 2), ''), (2, 'g', 1, 'E'), (3, 'c', (0, 3), ''), (4, 'c', (1, 3), ''), (5, 'c', (1, 4), ''), (6, 'c', (2, 4), ''), (7, 'm', 3, ''), (7, 'm', 4, '')]
    circ_q(ax, 5, g, labels=[r'$|\psi\rangle$', r'$|0\rangle$', r'$|0\rangle$', r'$|0\rangle$', r'$|0\rangle$'], dx=0.85, fs=8)
    ax.text(0.9, 4.45, 'קידוד', fontsize=8.5, ha='center'); ax.text(2.9, 4.45, 'שגיאה', fontsize=8.5, ha='center', color=GOAL); ax.text(5.2, 4.45, 'תסמונת', fontsize=8.5, ha='center')
    plt.tight_layout()


@fig('Q39-b')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    p = np.linspace(0, 0.6, 300)
    ax.plot(p, p, color=GIVEN, lw=2, label='קיוביט בודד')
    ax.plot(p, 3 * p ** 2 - 2 * p ** 3, color=GOAL, lw=2.2, label='קוד חזרה בשלושה')
    ax.axvline(0.5, color=GR, ls=':')
    ax.set_xlabel('הסתברות שגיאה פיזית', fontsize=8.6); ax.set_ylabel('הסתברות שגיאה לוגית', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q39-c')
def _():
    f, ax = plt.subplots(figsize=(4.6, 4.4))
    d = 5
    for i in range(d - 1):
        for j in range(d - 1):
            c = GIVEN if (i + j) % 2 == 0 else GOAL
            ax.add_patch(_Re_av((i, j), 1, 1, fc=c, alpha=0.35, ec='white'))
    for k in range(d - 1):
        if k % 2:
            ax.add_patch(_Po_av([[k, 0], [k + 1, 0], [k + 0.5, -0.5]], closed=True, fc=GOAL, alpha=0.35))
            ax.add_patch(_Po_av([[k, d - 1], [k + 1, d - 1], [k + 0.5, d - 0.5]], closed=True, fc=GOAL, alpha=0.35))
        else:
            ax.add_patch(_Po_av([[0, k], [0, k + 1], [-0.5, k + 0.5]], closed=True, fc=GIVEN, alpha=0.35))
            ax.add_patch(_Po_av([[d - 1, k], [d - 1, k + 1], [d - 0.5, k + 0.5]], closed=True, fc=GIVEN, alpha=0.35))
    for i in range(d):
        for j in range(d):
            ax.add_patch(_Ci_av((i, j), 0.12, fc=INK))
    ax.set_xlim(-0.8, d - 0.2); ax.set_ylim(-0.8, d - 0.2); ax.set_aspect('equal'); ax.axis('off')
    ax.text(-0.6, d - 0.45, 'X', fontsize=11, color=GIVEN); ax.text(d - 0.9, d - 0.45, 'Z', fontsize=11, color=GOAL)
    plt.tight_layout()


@fig('Q39-e1')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.6))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(0, 4.6)
    bx_av(ax, 2.0, 4.1, 2.6, 0.55, 'שגיאה', c=GOAL, fs=9); bx_av(ax, 5.5, 4.1, 2.6, 0.55, 'תסמונת', c=GIVEN, fs=9); bx_av(ax, 8.6, 4.1, 2.2, 0.55, 'תיקון', c=AUX, fs=9)
    rows = [('אין', '00', '—'), (r'$X_1$', '10', r'$X_1$'), (r'$X_2$', '11', r'$X_2$'), (r'$X_3$', '01', r'$X_3$')]
    for k, (a, b, c) in enumerate(rows):
        y = 3.2 - k * 0.8
        ax.text(2.0, y, a, ha='center', fontsize=11); ax.text(5.5, y, b, ha='center', fontsize=11); ax.text(8.6, y, c, ha='center', fontsize=11)
    plt.tight_layout()


@fig('Q39-e2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.4))
    ax.axis('off'); ax.set_xlim(-0.5, 11); ax.set_ylim(-0.6, 2.2); ax.set_aspect('equal')
    for b in range(3):
        ax.add_patch(_Re_av((b * 3.7 - 0.2, -0.35), 3.2, 1.3, fc=[GIVEN, AUX, GOAL][b], alpha=0.15, ec=INK, lw=0.8))
        for q in range(3):
            ax.add_patch(_Ci_av((b * 3.7 + 0.4 + q * 1.0, 0.3), 0.22, fc=GR))
    ax.text(5.3, 1.6, 'שלוש קבוצות של קוד חזרה: נגד היפוך ביט בתוך קבוצה, נגד היפוך פאזה בין קבוצות', ha='center', fontsize=8.4)
    plt.tight_layout()


@fig('Q39-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    p = np.logspace(-4, -1.3, 200); pth = 0.01
    for d, c in [(3, GIVEN), (5, AUX), (7, GOAL)]:
        ax.loglog(p, 0.1 * (p / pth) ** ((d + 1) / 2), color=c, lw=2, label=r'$d=%d$' % d)
    ax.axvline(pth, color=GR, ls=':'); ax.text(pth * 1.1, 1e-12, 'סף', fontsize=9)
    ax.set_ylim(1e-14, 1); ax.set_xlabel('שגיאה פיזית', fontsize=8.6); ax.set_ylabel('שגיאה לוגית', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q39-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    target = np.logspace(-3, -15, 200)
    for p, c in [(1e-3, GOAL), (3e-3, GIVEN)]:
        d = np.ceil(2 * np.log(target / 0.1) / np.log(p / 0.01) - 1); d = np.maximum(d + (d % 2 == 0), 3)
        ax.semilogx(target, 2 * d ** 2, color=c, lw=2, label='שגיאה פיזית %g' % p)
    ax.invert_xaxis(); ax.set_xlabel('שגיאה לוגית נדרשת', fontsize=8.6); ax.set_ylabel('קיוביטים פיזיים לקיוביט לוגי', fontsize=8.0); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q39-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    d = np.array([3, 5, 7]); e = 0.143 * 2.14 ** ((7 - d) / 2)
    ax.semilogy(d, e, 'o-', color=GOAL, lw=2, ms=7)
    for x, y in zip(d, e):
        ax.text(x + 0.1, y * 1.1, f'{y:.2f}%', fontsize=9)
    ax.set_yticks([0.15, 0.3, 0.6]); ax.set_yticklabels(['0.15', '0.3', '0.6']); ax.minorticks_off()
    ax.set_xticks(d); ax.set_xlabel('מרחק הקוד', fontsize=8.6); ax.set_ylabel('שגיאה לוגית לסבב, %', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()
