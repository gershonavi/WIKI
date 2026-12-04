# Quantum course, unit 29: quantum cryptography
from math import factorial as _f29


@fig('Q29-a')
def _():
    f, ax = plt.subplots(figsize=(6.6, 2.9))
    ax.axis('off'); ax.set_xlim(-2.4, 9.9); ax.set_ylim(-0.6, 4.6)
    rng = np.random.default_rng(0)
    bits = rng.integers(0, 2, 10); ab = rng.integers(0, 2, 10); bb = rng.integers(0, 2, 10)
    sym = {(0, 0): r'$\uparrow$', (1, 0): r'$\rightarrow$', (0, 1): r'$\nearrow$', (1, 1): r'$\searrow$'}
    rows = ['ביט של אליס', 'בסיס של אליס', 'פוטון', 'בסיס של בוב', 'נשמר?']
    for r, lab in enumerate(rows):
        ax.text(-0.3, 4 - r, lab, ha='right', va='center', fontsize=8.6)
    for i in range(10):
        x = 0.8 + i * 0.92
        ax.text(x, 4, str(bits[i]), ha='center', va='center', fontsize=10)
        ax.text(x, 3, '+' if ab[i] == 0 else '×', ha='center', va='center', fontsize=11)
        ax.text(x, 2, sym[(bits[i], ab[i])], ha='center', va='center', fontsize=13, color=GIVEN)
        ax.text(x, 1, '+' if bb[i] == 0 else '×', ha='center', va='center', fontsize=11)
        ok = ab[i] == bb[i]
        ax.add_patch(_Re_av((x - 0.38, -0.35), 0.76, 0.7, fc=GOAL if ok else GR, alpha=0.5 if ok else 0.15))
        ax.text(x, 0, str(bits[i]) if ok else '', ha='center', va='center', fontsize=10)
    plt.tight_layout()


@fig('Q29-b')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    ax.bar([0, 1], [0, 25], color=[GIVEN, GOAL], width=0.5)
    ax.set_xticks([0, 1]); ax.set_xticklabels(['בלי מצותת', 'מצותת: יירוט ושליחה'], fontsize=9)
    ax.text(1, 26, '25%', ha='center', fontsize=10); ax.text(0, 1, '0%', ha='center', fontsize=10)
    ax.set_ylabel('שיעור השגיאות במפתח', fontsize=8.6); ax.set_ylim(0, 32); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q29-c')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    Q = np.linspace(0.0005, 0.15, 300); h = -(Q * np.log2(Q) + (1 - Q) * np.log2(1 - Q))
    r = 1 - 2 * h
    ax.plot(Q * 100, np.clip(r, 0, None), color=GOAL, lw=2.2)
    ax.axvline(11, color=GIVEN, ls='--'); ax.text(11.3, 0.6, '11%', fontsize=10, color=GIVEN)
    ax.set_xlabel('שיעור שגיאות באחוזים', fontsize=8.6); ax.set_ylabel('קצב מפתח סודי', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q29-e1')
def _():
    f, ax = plt.subplots(figsize=(6.6, 2.4))
    ax.axis('off'); ax.set_xlim(-0.5, 16); ax.set_ylim(-0.8, 2.2)
    rng = np.random.default_rng(3)
    a = rng.integers(0, 2, 16); b = rng.integers(0, 2, 16)
    for i in range(16):
        c = GOAL if a[i] == b[i] else GR
        ax.add_patch(_Re_av((i, 0), 0.85, 1.4, fc=c, alpha=0.55 if a[i] == b[i] else 0.15))
        ax.text(i + 0.42, 1.05, '+' if a[i] == 0 else '×', ha='center', fontsize=10)
        ax.text(i + 0.42, 0.35, '+' if b[i] == 0 else '×', ha='center', fontsize=10)
    ax.text(8, -0.55, 'בסיסים תואמים: %d מתוך 16' % int(np.sum(a == b)), ha='center', fontsize=9)
    plt.tight_layout()


@fig('Q29-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    L = np.linspace(0, 600, 300); eta = 10 ** (-0.02 * L)
    ax.semilogy(L, eta, color=GOAL, lw=2.2, label='העברה בסיב')
    ax.semilogy(L, np.sqrt(eta), color=GIVEN, lw=2, ls='--', label='שורש ההעברה')
    ax.set_xlabel('אורך בקילומטרים', fontsize=8.6); ax.set_ylabel('קצב יחסי', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q29-y1')
def _():
    f, ax = plt.subplots(figsize=(6.4, 2.4))
    ax.axis('off'); ax.set_xlim(-2.5, 9); ax.set_ylim(-0.5, 3.4)
    m = [1, 0, 1, 1, 0, 0, 1, 0]; k = [0, 1, 1, 0, 1, 0, 0, 1]
    for r, (row, lab) in enumerate([(m, 'הודעה'), (k, 'מפתח'), ([x ^ y for x, y in zip(m, k)], 'מוצפן')]):
        ax.text(-0.4, 2.6 - r * 1.1, lab, ha='right', va='center', fontsize=9)
        for i, v in enumerate(row):
            ax.add_patch(_Re_av((i, 2.25 - r * 1.1), 0.8, 0.7, fc=[GIVEN, AUX, GOAL][r], alpha=0.25 + 0.4 * v))
            ax.text(i + 0.4, 2.6 - r * 1.1, str(v), ha='center', va='center', fontsize=10)
    ax.text(8.5, 1.5, r'$\oplus$', fontsize=16)
    plt.tight_layout()


@fig('Q29-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    mu = np.linspace(0.01, 1.0, 200)
    p1 = mu * np.exp(-mu); pm = 1 - np.exp(-mu) - mu * np.exp(-mu)
    ax.plot(mu, p1, color=GIVEN, lw=2.2, label='פוטון אחד')
    ax.plot(mu, pm, color=GOAL, lw=2.2, label='שניים או יותר')
    ax.set_xlabel(r'$\mu$', fontsize=10); ax.set_ylabel('הסתברות לפולס', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q29-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    items = [('סיב, 2023', 1002), ('לוויין, 2017', 1200), ('בין יבשות, 2017', 7600)]
    ax.barh(range(3), [v for _, v in items], color=[GIVEN, AUX, GOAL])
    ax.set_yticks(range(3)); ax.set_yticklabels([n for n, _ in items], fontsize=9)
    for i, (_, v) in enumerate(items):
        ax.text(v + 100, i, f'{v} km', va='center', fontsize=9)
    ax.set_xlim(0, 9000); ax.tick_params(labelsize=8); ax.set_xlabel('מרחק', fontsize=8.6)
    plt.tight_layout()
