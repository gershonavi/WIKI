# Quantum course, unit 34: Grover search and amplitude amplification


@fig('Q34-a')
def _():
    f, ax = plt.subplots(figsize=(4.8, 4.2))
    th = np.arcsin(1 / np.sqrt(16))
    ax.annotate('', xy=(1.25, 0), xytext=(0, 0), arrowprops=dict(arrowstyle='-|>', color=INK, lw=1))
    ax.annotate('', xy=(0, 1.25), xytext=(0, 0), arrowprops=dict(arrowstyle='-|>', color=INK, lw=1))
    ax.text(1.27, -0.06, r"$|s'\rangle$", fontsize=11); ax.text(-0.06, 1.28, r'$|w\rangle$', fontsize=11)
    cols = [GIVEN, AUX, KEY, GOAL]
    for k in range(4):
        a = (2 * k + 1) * th
        ax.annotate('', xy=(np.cos(a), np.sin(a)), xytext=(0, 0), arrowprops=dict(arrowstyle='-|>', color=cols[k], lw=2))
        ax.text(1.06 * np.cos(a) + 0.02, 1.06 * np.sin(a), r'$k=%d$' % k, fontsize=9, color=cols[k])
    t = np.linspace(0, np.pi / 2, 100); ax.plot(np.cos(t), np.sin(t), color=GR, lw=0.8, ls=':')
    ax.set_xlim(-0.15, 1.5); ax.set_ylim(-0.15, 1.45); ax.set_aspect('equal'); ax.axis('off')
    plt.tight_layout()


@fig('Q34-b')
def _():
    f, axs = plt.subplots(1, 3, figsize=(6.6, 2.4), sharey=True)
    N = 16; w = 6; a = np.ones(N) / 4
    b = a.copy(); b[w] *= -1
    c = 2 * b.mean() - b
    for ax, v, t in zip(axs, [a, b, c], ['התחלה', 'אחרי האורקל', 'היפוך סביב הממוצע']):
        ax.bar(range(N), v, color=[GOAL if k == w else GIVEN for k in range(N)])
        ax.axhline(v.mean(), color=INK, ls=':', lw=1); ax.axhline(0, color=GR, lw=0.6)
        ax.set_xticks([]); ax.set_title(t, fontsize=9.5)
    plt.tight_layout()


@fig('Q34-c')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    N = 64; th = np.arcsin(1 / np.sqrt(N)); k = np.arange(0, 13)
    ax.plot(k, np.sin((2 * k + 1) * th) ** 2, 'o-', color=GOAL, lw=1.8, ms=5)
    ax.axvline(np.pi / 4 * np.sqrt(N), color=GR, ls=':'); ax.text(6.4, 0.2, r'$\frac{\pi}{4}\sqrt{N}$', fontsize=11)
    ax.set_xlabel('מספר איטרציות', fontsize=8.6); ax.set_ylabel('הסתברות הצלחה', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q34-e1')
def _():
    f, axs = plt.subplots(1, 2, figsize=(6.0, 2.4), sharey=True)
    for ax, v, t in [(axs[0], [0.25] * 4, 'לפני'), (axs[1], [0, 0, 1, 0], 'אחרי איטרציה אחת')]:
        ax.bar(range(4), v, color=[GOAL if k == 2 else GIVEN for k in range(4)])
        ax.set_xticks(range(4)); ax.set_xticklabels(['00', '01', '10', '11'], fontsize=9); ax.set_title(t, fontsize=9.5)
    axs[0].set_ylabel('הסתברות', fontsize=8.6)
    plt.tight_layout()


@fig('Q34-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    N = np.logspace(1, 12, 200)
    ax.loglog(N, N / 2, color=GIVEN, lw=2.2, label='קלאסי')
    ax.loglog(N, np.pi / 4 * np.sqrt(N), color=GOAL, lw=2.2, label='גרובר')
    ax.set_xlabel(r'$N$', fontsize=10); ax.set_ylabel('מספר שאילתות', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q34-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    N = 4096; M = np.arange(1, 400)
    ax.semilogx(M, np.round(np.pi / 4 * np.sqrt(N / M)), color=GOAL, lw=2)
    ax.set_xlabel('מספר הפתרונות', fontsize=8.6); ax.set_ylabel('איטרציות אופטימליות', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q34-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    N = 1024; th = np.arcsin(1 / np.sqrt(N)); k = np.arange(0, 80)
    ax.plot(k, np.sin((2 * k + 1) * th) ** 2, color=GOAL, lw=1.8)
    ax.axvline(25, color=GR, ls=':'); ax.set_xlabel('מספר איטרציות', fontsize=8.6); ax.set_ylabel('הסתברות הצלחה', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q34-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    p = np.logspace(-6, -0.5, 200)
    ax.loglog(p, 1 / p, color=GIVEN, lw=2.2, label='חזרה קלאסית')
    ax.loglog(p, np.pi / 4 / np.sqrt(p), color=GOAL, lw=2.2, label='הגברת משרעת')
    ax.set_xlabel('הסתברות הצלחה של ניסיון בודד', fontsize=8.6); ax.set_ylabel('מספר חזרות', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()
