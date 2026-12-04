# Quantum course, unit 2: the wave function and the Schroedinger equation


@fig('Q02-a')
def _():
    f, ax = plt.subplots(figsize=(6.4, 2.9))
    x = np.linspace(-6, 6, 1200)
    psi = (2 * np.pi) ** -0.25 * np.exp(-x ** 2 / 4) * np.exp(1j * 3 * x)
    ax.plot(x, psi.real, color=GIVEN, lw=1.1, label=r'$\mathrm{Re}\,\psi$')
    ax.plot(x, psi.imag, color=AUX, lw=1.1, label=r'$\mathrm{Im}\,\psi$')
    ax.plot(x, np.abs(psi) ** 2, color=GOAL, lw=2.4, label=r'$|\psi|^2$')
    ax.legend(fontsize=8.5, frameon=False, ncol=3, loc='upper right'); ax.tick_params(labelsize=8)
    ax.set_xlabel(r'$x$', fontsize=10); ax.set_ylim(-0.75, 0.85)
    plt.tight_layout()


@fig('Q02-b')
def _():
    ax = canvas(6.8, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    bx_av(ax, 2.0, 3.1, 3.4, 0.8, r'$\psi=e^{i(kx-\omega t)}$', GIVEN, 10)
    bx_av(ax, 5.6, 3.1, 3.0, 0.8, r'$E=\hbar\omega,\ p=\hbar k$', KEY, 10)
    bx_av(ax, 9.2, 3.1, 3.0, 0.8, r'$E=p^2/2m$', AUX, 10)
    bx_av(ax, 2.6, 1.6, 4.0, 0.8, r'$i\hbar\,\partial_t\psi = \hbar\omega\,\psi$', GIVEN, 10)
    bx_av(ax, 8.2, 1.6, 4.4, 0.8, r'$-\frac{\hbar^2}{2m}\partial_x^2\psi = \frac{\hbar^2k^2}{2m}\psi$', GIVEN, 10)
    for x in (2.0, 9.2):
        ar_av(ax, x, 2.68, (2.6 if x < 5 else 8.2), 2.02, GR, 1.1)
    bx_av(ax, 5.5, 0.45, 8.6, 0.7, r'$i\hbar\,\partial_t\psi = -\frac{\hbar^2}{2m}\partial_x^2\psi + V\psi$', GOAL, 11)
    ar_av(ax, 2.6, 1.18, 4.0, 0.82, GR, 1.1); ar_av(ax, 8.2, 1.18, 7.0, 0.82, GR, 1.1)


@fig('Q02-c')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.8))
    x = np.linspace(-6, 6, 500)
    for s, c in [(0.4, GOAL), (1.5, GIVEN)]:
        a1.plot(x, np.exp(-x ** 2 / (2 * s ** 2)), color=c, lw=2)
        sp = 1 / (2 * s)
        a2.plot(x, np.exp(-x ** 2 / (2 * sp ** 2)), color=c, lw=2)
    a1.set_title(r'$|\psi(x)|^2$', fontsize=10); a2.set_title(r'$|\phi(p)|^2$', fontsize=10)
    for a in (a1, a2):
        a.set_yticks([]); a.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q02-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    a = 1.0
    x = np.linspace(-4, 4, 800)
    p = np.exp(-2 * np.abs(x) / a) / a
    ax.plot(x, p, color=GOAL, lw=2)
    ax.fill_between(x, 0, p, where=np.abs(x) < a, color=GIVEN, alpha=0.3)
    ax.text(0, 0.35, '86.5%', ha='center', fontsize=10, color=GIVEN)
    ax.set_xticks([-a, 0, a]); ax.set_xticklabels([r'$-a$', '0', r'$a$'])
    ax.set_ylabel(r'$|\psi|^2$', fontsize=10); ax.tick_params(labelsize=9)
    plt.tight_layout()


@fig('Q02-e2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.8))
    x = np.linspace(-6, 14, 800)
    k = 1.5
    for t, c in [(0, GIVEN), (3, AUX), (6, GOAL)]:
        st = np.sqrt(1 + (t / 2) ** 2)
        rho = np.exp(-(x - k * t) ** 2 / (2 * st ** 2)) / np.sqrt(2 * np.pi * st ** 2)
        ax.plot(x, rho, color=c, lw=2, label=r'$t=%d$' % t)
    ax.annotate('', xy=(11, 0.33), xytext=(1, 0.33), arrowprops=dict(arrowstyle='-|>', color=INK, lw=1.2))
    ax.text(6, 0.355, r'$j=\frac{\hbar k}{m}\,|\psi|^2$', ha='center', fontsize=10)
    ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8); ax.set_ylim(0, 0.42)
    plt.tight_layout()


@fig('Q02-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    t = np.linspace(0, 6, 100)
    ax.plot(t, 1.5 * t, color=GOAL, lw=2.2, label=r'$\langle x\rangle$')
    ax.fill_between(t, 1.5 * t - np.sqrt(1 + (t / 2) ** 2), 1.5 * t + np.sqrt(1 + (t / 2) ** 2), color=GOAL, alpha=0.15,
                    label=r'$\langle x\rangle\pm\sigma_x$')
    ax.set_xlabel(r'$t$', fontsize=10); ax.legend(fontsize=9, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q02-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    names = ['גאוסיאן', 'מצב יסוד בקופסה', 'מעריך דו-צדדי']
    v = [0.5, 0.5679, 1 / np.sqrt(2)]
    ax.bar(names, v, color=[GIVEN, AUX, KEY], alpha=0.85)
    ax.axhline(0.5, color=GOAL, lw=1.5, ls='--')
    for i, val in enumerate(v):
        ax.text(i, val + 0.02, f'{val:.3f}', ha='center', fontsize=9.5)
    ax.set_ylabel(r'$\sigma_x\sigma_p\ /\ \hbar$', fontsize=10); ax.set_ylim(0, 0.85); ax.tick_params(labelsize=8.5)
    plt.tight_layout()


@fig('Q02-y3')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    x = np.linspace(0, 1, 400)
    p1 = np.sqrt(2) * np.sin(np.pi * x); p2 = np.sqrt(2) * np.sin(2 * np.pi * x)
    for ph, c, lab in [(0, GIVEN, r'$t=0$'), (np.pi / 2, AUX, r'$t=T/4$'), (np.pi, GOAL, r'$t=T/2$')]:
        psi = (p1 + np.exp(-1j * ph) * p2) / np.sqrt(2)
        ax.plot(x, np.abs(psi) ** 2, color=c, lw=2, label=lab)
    ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    ax.set_xticks([0, 1]); ax.set_xticklabels(['0', r'$L$'])
    plt.tight_layout()
