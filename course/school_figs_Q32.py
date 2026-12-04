# Quantum course, unit 32: quantum Fourier transform and phase estimation


def _pe32(phi, t):
    T = 2 ** t; k = np.arange(T)
    amp = np.array([np.sum(np.exp(2j * np.pi * np.arange(T) * (phi - y / T))) / T for y in k])
    return np.abs(amp) ** 2


@fig('Q32-a')
def _():
    f, ax = plt.subplots(figsize=(6.6, 2.6))
    ax.axis('off'); ax.set_xlim(-0.8, 7.6); ax.set_ylim(-0.6, 2.6); ax.set_aspect('equal')
    g = [(0, 'g', 0, 'H'), (1, 'cz', (1, 0), ''), (2, 'cz', (2, 0), ''), (3, 'g', 1, 'H'), (4, 'cz', (2, 1), ''), (5, 'g', 2, 'H')]
    circ_q(ax, 3, g, labels=[r'$x_1$', r'$x_2$', r'$x_3$'])
    for col, lab, y in [(1, r'$R_2$', 2.25), (2, r'$R_3$', 2.25), (4, r'$R_2$', 1.25)]:
        ax.text(0.6 + col * 1.0 + 0.4, y, lab, ha='center', fontsize=9, color=GOAL)
    ax.text(6.9, -0.45, 'ואחר כך החלפת הסדר', fontsize=8.5, ha='center')
    plt.tight_layout()


@fig('Q32-b')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.6))
    N = 16; r = 4; x = np.arange(N)
    psi = np.where(x % r == 1, 1.0, 0.0); psi /= np.linalg.norm(psi)
    phi = np.fft.fft(psi) / np.sqrt(N)
    a1.bar(x, psi ** 2, color=GIVEN); a1.set_title('לפני: מחזור 4', fontsize=9.5)
    a2.bar(x, np.abs(phi) ** 2, color=GOAL); a2.set_title('אחרי: פסגות כל 16/4', fontsize=9.5)
    for ax in (a1, a2):
        ax.set_xticks(range(0, 16, 4)); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q32-c')
def _():
    f, ax = plt.subplots(figsize=(6.6, 2.8))
    ax.axis('off'); ax.set_xlim(-1.0, 7.6); ax.set_ylim(-0.6, 3.6); ax.set_aspect('equal')
    g = [(0, 'g', 0, 'H'), (0, 'g', 1, 'H'), (0, 'g', 2, 'H'), (1, 'cz', (2, 3), ''), (2, 'cz', (1, 3), ''), (3, 'cz', (0, 3), ''), (4, 'G', (0, 1, 2), r'QFT$^{-1}$'), (5, 'm', 0, ''), (5, 'm', 1, ''), (5, 'm', 2, '')]
    circ_q(ax, 4, g, labels=[r'$|0\rangle$', r'$|0\rangle$', r'$|0\rangle$', r'$|u\rangle$'])
    for col, lab in [(1, r'$U$'), (2, r'$U^2$'), (3, r'$U^4$')]:
        ax.text(0.6 + col * 1.0 + 0.4, -0.45, lab, ha='center', fontsize=9, color=GOAL)
    plt.tight_layout()


@fig('Q32-e1')
def _():
    f, ax = plt.subplots(figsize=(4.4, 4.0))
    t = np.linspace(0, 2 * np.pi, 300); ax.plot(np.cos(t), np.sin(t), color=GR, lw=1)
    for k in range(8):
        a = 2 * np.pi * k / 8
        ax.annotate('', xy=(np.cos(a), np.sin(a)), xytext=(0, 0), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=1.6))
        ax.text(1.18 * np.cos(a), 1.18 * np.sin(a), str(k), ha='center', va='center', fontsize=9)
    ax.set_xlim(-1.4, 1.4); ax.set_ylim(-1.4, 1.4); ax.set_aspect('equal'); ax.axis('off')
    plt.tight_layout()


@fig('Q32-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    t = 5; p = _pe32(0.3, t)
    ax.bar(range(2 ** t), p, color=[GOAL if k in (9, 10) else GIVEN for k in range(2 ** t)])
    ax.axvline(0.3 * 32, color=INK, ls=':'); ax.text(10.2, 0.6, r'$2^t\varphi=9.6$', fontsize=10)
    ax.set_xlabel(r'$y$', fontsize=10); ax.set_ylabel('הסתברות', fontsize=8.6); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q32-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    n = np.arange(1, 41)
    ax.semilogy(n, n * 2.0 ** n, color=GIVEN, lw=2.2, label='FFT קלאסי')
    ax.semilogy(n, n * (n + 1) / 2, color=GOAL, lw=2.2, label='QFT')
    ax.set_xlabel('מספר קיוביטים', fontsize=8.6); ax.set_ylabel('פעולות', fontsize=8.6); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q32-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    ex = np.arange(0, 8)
    ax.plot(ex, 1 - 1 / (2 * (2.0 ** ex - 2) + 1e-9).clip(1e-9) * (ex > 1) - (ex <= 1) * (1 - 4 / np.pi ** 2), 'o-', color=GOAL, lw=1.8)
    ax.set_xlabel('קיוביטי עזר נוספים', fontsize=8.6); ax.set_ylabel('חסם להצלחה', fontsize=8.6); ax.tick_params(labelsize=8); ax.set_ylim(0, 1.05)
    plt.tight_layout()


@fig('Q32-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    t = 6; T = 2 ** t
    p = 0.7 * _pe32(0.15, t) + 0.3 * _pe32(0.62, t)
    ax.bar(np.arange(T) / T, p, width=1 / T * 0.9, color=GOAL)
    ax.set_xlabel(r'$y/2^t$', fontsize=10); ax.set_ylabel('הסתברות', fontsize=8.6); ax.tick_params(labelsize=8)
    ax.text(0.17, 0.36, '70%', fontsize=10); ax.text(0.65, 0.19, '30%', fontsize=10)
    plt.tight_layout()
