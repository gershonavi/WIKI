# Quantum course, math lesson M12: statistical mechanics in brief
from scipy.special import gammaln as _gl12


@fig('QM12-a')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    n = np.arange(0, 8)
    for k, (T, c) in enumerate([(0.5, GIVEN), (1.5, AUX), (4.0, GOAL)]):
        p = np.exp(-n / T); p /= p.sum()
        ax.bar(n + (k - 1) * 0.27, p, 0.27, color=c, label=r'$kT=%g\,\hbar\omega$' % T)
    ax.set_xlabel(r'$n$', fontsize=10); ax.set_ylabel(r'$P_n$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM12-b')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    p = np.linspace(0.001, 0.999, 300)
    ax.plot(p, -(p * np.log(p) + (1 - p) * np.log(1 - p)), color=GOAL, lw=2.2)
    ax.axhline(np.log(2), color=GR, ls=':'); ax.text(0.02, np.log(2) + 0.02, r'$\ln 2$', fontsize=10)
    ax.set_xlabel('שבר החלקיקים ברמה העליונה', fontsize=8.6); ax.set_ylabel(r'$S/Nk$', fontsize=10); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM12-c')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    T = np.linspace(0.02, 3, 400); x = 1 / T
    ax.plot(T, x ** 2 * np.exp(x) / (1 + np.exp(x)) ** 2, color=GOAL, lw=2.2)
    ax.set_xlabel(r'$kT/\Delta$', fontsize=10); ax.set_ylabel(r'$C/Nk$', fontsize=10); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM12-e1')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.8))
    T = np.linspace(0.02, 2.5, 300); x = 1 / T
    a1.plot(T, 0.5 + 1 / np.expm1(x), color=GOAL, lw=2.2, label='קוונטי')
    a1.plot(T, T, color=GR, ls='--', lw=1.5, label='קלאסי')
    a1.set_xlabel(r'$kT/\hbar\omega$', fontsize=10); a1.set_ylabel(r'$\langle E\rangle/\hbar\omega$', fontsize=10); a1.legend(fontsize=8.5, frameon=False); a1.tick_params(labelsize=8)
    a2.plot(T, x ** 2 * np.exp(x) / np.expm1(x) ** 2, color=GIVEN, lw=2.2); a2.axhline(1, color=GR, ls='--')
    a2.set_xlabel(r'$kT/\hbar\omega$', fontsize=10); a2.set_ylabel(r'$C/k$', fontsize=10); a2.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM12-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    y = np.linspace(0, 4, 300)
    ax.plot(y, np.tanh(y), color=GOAL, lw=2.2, label=r'$\tanh(\mu B/kT)$')
    ax.plot(y[y < 1.4], y[y < 1.4], color=GIVEN, ls='--', lw=1.5, label='קירוב קירי')
    ax.set_xlabel(r'$\mu B/kT$', fontsize=10); ax.set_ylabel(r'$M/N\mu$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM12-y1')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    T = np.logspace(0.7, 4.2, 400)
    trans = 1.5 + 0 * T
    xr = 85.0 / T; rot = np.where(T > 1, 1 / (1 + np.exp(-(np.log(T) - np.log(85)) * 3)), 0)
    xv = 6000.0 / T; vib = xv ** 2 * np.exp(xv) / np.expm1(xv) ** 2
    ax.semilogx(T, trans + rot + vib, color=GOAL, lw=2.2)
    for v, lab in [(1.5, '3/2'), (2.5, '5/2'), (3.5, '7/2')]:
        ax.axhline(v, color=GR, ls=':'); ax.text(6, v + 0.05, lab, fontsize=9)
    ax.set_xlabel('טמפרטורה בקלווין', fontsize=8.6); ax.set_ylabel(r'$C_V/Nk$', fontsize=10); ax.tick_params(labelsize=8); ax.set_ylim(1, 4)
    plt.tight_layout()


@fig('QM12-y2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    x = np.linspace(-4, 5, 400)
    ax.plot(x, 1 / (np.exp(x) + 1), color=GOAL, lw=2.2, label='פרמי–דירק')
    xb = x[x > 0.08]
    ax.plot(xb, 1 / np.expm1(xb), color=GIVEN, lw=2.2, label='בוזה–איינשטיין')
    ax.plot(x, np.exp(-x), color=GR, lw=1.6, ls='--', label='בולצמן')
    ax.set_ylim(0, 2.2); ax.set_xlabel(r'$(E-\mu)/kT$', fontsize=10); ax.set_ylabel(r'$\langle n\rangle$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM12-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    N = np.arange(1, 61)
    ax.plot(N, (N * np.log(N) - N - _gl12(N + 1)) / _gl12(N + 1).clip(1e-9), 'o', color=GOAL, ms=3.5)
    ax.axhline(0, color=GR, lw=0.6)
    ax.set_xlabel(r'$N$', fontsize=10); ax.set_ylabel('שגיאה יחסית', fontsize=8.6); ax.tick_params(labelsize=8); ax.set_ylim(-0.5, 0.05)
    plt.tight_layout()
