# Quantum course, math lesson M1: complex numbers


def _cplane_q(ax, lim=2.2):
    ax.axhline(0, color=GR, lw=0.8); ax.axvline(0, color=GR, lw=0.8)
    ax.set_xlim(-lim, lim); ax.set_ylim(-lim, lim); ax.set_aspect('equal')
    ax.set_xlabel('Re', fontsize=8.5); ax.set_ylabel('Im', fontsize=8.5)
    ax.tick_params(labelsize=7.5)


@fig('QM01-a')
def _():
    f, ax = plt.subplots(figsize=(4.2, 4.0))
    _cplane_q(ax, 2.6)
    z = 1.8 + 1.2j
    ax.annotate('', xy=(z.real, z.imag), xytext=(0, 0), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=2))
    ax.plot([z.real, z.real], [0, z.imag], color=GIVEN, ls='--', lw=1)
    ax.plot([0, z.real], [z.imag, z.imag], color=GIVEN, ls='--', lw=1)
    ax.text(z.real + 0.08, z.imag + 0.12, r'$z = x + iy$', fontsize=10, color=GOAL)
    ax.text(z.real / 2, -0.25, r'$x$', fontsize=10, color=GIVEN, ha='center')
    ax.text(z.real + 0.1, z.imag / 2, r'$y$', fontsize=10, color=GIVEN)
    ax.text(0.55, 0.95, r'$r=|z|$', fontsize=10, color=GOAL, rotation=33)
    t = np.linspace(0, np.angle(z), 40)
    ax.plot(0.6 * np.cos(t), 0.6 * np.sin(t), color=KEY, lw=1.4)
    ax.text(0.72, 0.18, r'$\theta$', fontsize=11, color=KEY)
    ax.plot(z.real, -z.imag, 'o', color=AUX)
    ax.text(z.real + 0.08, -z.imag - 0.2, r'$\bar z$', fontsize=10, color=AUX)
    plt.tight_layout()


@fig('QM01-b')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 3.0), gridspec_kw={'width_ratios': [1, 1.5]})
    _cplane_q(a1, 1.4)
    t = np.linspace(0, 2 * np.pi, 200)
    a1.plot(np.cos(t), np.sin(t), color=GR, lw=1)
    th = 0.9
    a1.annotate('', xy=(np.cos(th), np.sin(th)), xytext=(0, 0), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=2))
    a1.plot([np.cos(th)] * 2, [0, np.sin(th)], color=AUX, lw=1.5)
    a1.plot([0, np.cos(th)], [0, 0], color=GIVEN, lw=2.5)
    a1.text(0.62, 0.95, r'$e^{i\theta}$', fontsize=11, color=GOAL)
    a1.text(0.25, -0.22, r'$\cos\theta$', fontsize=9, color=GIVEN)
    a1.text(0.66, 0.35, r'$\sin\theta$', fontsize=9, color=AUX)
    x = np.linspace(0, 4 * np.pi, 400)
    a2.plot(x, np.cos(x), color=GIVEN, lw=1.8, label=r'$\mathrm{Re}\,e^{i\theta}=\cos\theta$')
    a2.plot(x, np.sin(x), color=AUX, lw=1.8, label=r'$\mathrm{Im}\,e^{i\theta}=\sin\theta$')
    a2.set_xlabel(r'$\theta$', fontsize=10); a2.legend(fontsize=7.8, frameon=False, loc='lower left')
    a2.set_xticks([0, np.pi, 2 * np.pi, 3 * np.pi, 4 * np.pi])
    a2.set_xticklabels(['0', r'$\pi$', r'$2\pi$', r'$3\pi$', r'$4\pi$'])
    a2.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM01-c')
def _():
    f, ax = plt.subplots(figsize=(4.4, 4.0))
    _cplane_q(ax, 2.4)
    z1 = 1.2 * np.exp(1j * 0.5); z2 = 1.5 * np.exp(1j * 0.9); p = z1 * z2
    for z, c, lab in [(z1, GIVEN, r'$z_1$'), (z2, AUX, r'$z_2$'), (p, GOAL, r'$z_1 z_2$')]:
        ax.annotate('', xy=(z.real, z.imag), xytext=(0, 0), arrowprops=dict(arrowstyle='-|>', color=c, lw=2))
        ax.text(z.real * 1.1, z.imag * 1.1, lab, fontsize=10, color=c)
    ax.text(-2.2, -1.6, 'אורכים: מכפילים\nזוויות: מחברים', fontsize=9, color=INK)
    plt.tight_layout()


@fig('QM01-e1')
def _():
    f, ax = plt.subplots(figsize=(4.4, 4.0))
    _cplane_q(ax, 17)
    z = 1 + 1j
    for k in range(9):
        w = z ** k
        c = GOAL if k == 8 else GIVEN
        ax.plot(w.real, w.imag, 'o', color=c, ms=5 if k < 8 else 8)
        if k in (0, 2, 4, 6, 8):
            ax.text(w.real + 0.6, w.imag + 0.6, r'$z^{%d}$' % k, fontsize=8.5, color=c)
    t = np.linspace(0, 2 * np.pi, 300)
    for k in range(9):
        r = np.sqrt(2) ** k
        if r < 17:
            ax.plot(r * np.cos(t), r * np.sin(t), color=GR, lw=0.4, alpha=0.5)
    ax.text(-16, 14, r'$z=1+i=\sqrt{2}\,e^{i\pi/4}$', fontsize=9.5, color=INK)
    ax.text(-16, 11.5, r'$z^8 = 16\,e^{2\pi i} = 16$', fontsize=9.5, color=GOAL)
    plt.tight_layout()


@fig('QM01-e2')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 3.0))
    _cplane_q(a1, 2.3)
    phi = 2.1
    a1.annotate('', xy=(1, 0), xytext=(0, 0), arrowprops=dict(arrowstyle='-|>', color=GIVEN, lw=2))
    a1.annotate('', xy=(1 + np.cos(phi), np.sin(phi)), xytext=(1, 0), arrowprops=dict(arrowstyle='-|>', color=AUX, lw=2))
    a1.annotate('', xy=(1 + np.cos(phi), np.sin(phi)), xytext=(0, 0), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=2))
    a1.text(0.4, -0.3, '1', color=GIVEN, fontsize=10)
    a1.text(1.0, 0.6, r'$e^{i\varphi}$', color=AUX, fontsize=10)
    a1.text(-0.4, 0.55, r'$1+e^{i\varphi}$', color=GOAL, fontsize=10)
    p = np.linspace(0, 4 * np.pi, 400)
    a2.plot(p, np.abs(1 + np.exp(1j * p)) ** 2, color=GOAL, lw=2)
    a2.axhline(2, color=GR, lw=0.8, ls=':')
    a2.set_xticks([0, np.pi, 2 * np.pi, 3 * np.pi, 4 * np.pi]); a2.set_xticklabels(['0', r'$\pi$', r'$2\pi$', r'$3\pi$', r'$4\pi$'])
    a2.set_xlabel(r'$\varphi$', fontsize=10); a2.set_ylabel(r'$|1+e^{i\varphi}|^2$', fontsize=9)
    a2.text(0.3, 4.15, 'בונה', fontsize=8.5, color=AUX); a2.text(np.pi - 0.5, 0.25, 'הורסת', fontsize=8.5, color=GOAL)
    a2.set_ylim(0, 4.6); a2.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM01-y1')
def _():
    f, ax = plt.subplots(figsize=(4.2, 4.0))
    _cplane_q(ax, 1.5)
    t = np.linspace(0, 2 * np.pi, 200)
    ax.plot(np.cos(t), np.sin(t), color=GR, lw=1)
    n = 6
    for k in range(n):
        w = np.exp(2j * np.pi * k / n)
        ax.plot([0, w.real], [0, w.imag], color=GIVEN, lw=1, alpha=0.6)
        ax.plot(w.real, w.imag, 'o', color=GOAL, ms=7)
        ax.text(1.2 * w.real, 1.2 * w.imag, r'$\omega^{%d}$' % k, fontsize=9, ha='center', va='center', color=GOAL)
    ax.text(-1.45, -1.42, r'$\omega = e^{2\pi i/6},\ \sum_k \omega^k = 0$', fontsize=9, color=INK)
    plt.tight_layout()


@fig('QM01-y2')
def _():
    f, axs = plt.subplots(1, 3, figsize=(6.6, 2.5))
    th = 1.1
    cases = [((1, 0.0), (0.8, 0.6), 'מקורי'), ((np.exp(1j * th), 0), (0.8 * np.exp(1j * (0.6 + th)), 0), 'פאזה גלובלית'),
             ((1, 0), (0.8, 0.6 + th), 'פאזה יחסית')]
    for a, (A, B, title) in zip(axs, cases):
        _cplane_q(a, 1.3)
        a.set_xlabel(''); a.set_ylabel('')
        za = A[0] if isinstance(A[0], complex) else complex(A[0])
        if title == 'פאזה גלובלית':
            zb = B[0]
        elif title == 'פאזה יחסית':
            zb = 0.8 * np.exp(1j * (0.6 + th))
        else:
            zb = 0.8 * np.exp(1j * 0.6)
        for z, c in [(za, GIVEN), (zb, GOAL)]:
            a.annotate('', xy=(z.real, z.imag), xytext=(0, 0), arrowprops=dict(arrowstyle='-|>', color=c, lw=2))
        rel = np.angle(zb) - np.angle(za)
        a.set_title(title, fontsize=8.8)
        a.text(-1.2, -1.2, r'$\Delta\varphi=%.2f$' % rel, fontsize=8.5, color=KEY)
    plt.tight_layout()


@fig('QM01-y3')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.8))
    t = np.linspace(0, 4 * np.pi, 500)
    a = 0.8
    ax.plot(t, a * np.cos(t), color=GIVEN, lw=1.6, label=r'$\mathrm{Re}\,\psi$')
    ax.plot(t, -a * np.sin(t), color=AUX, lw=1.6, label=r'$\mathrm{Im}\,\psi$')
    ax.plot(t, a ** 2 * np.ones_like(t), color=GOAL, lw=2.2, label=r'$|\psi|^2$')
    ax.set_xlabel(r'$Et/\hbar$', fontsize=9.5)
    ax.set_xticks([0, np.pi, 2 * np.pi, 3 * np.pi, 4 * np.pi]); ax.set_xticklabels(['0', r'$\pi$', r'$2\pi$', r'$3\pi$', r'$4\pi$'])
    ax.legend(fontsize=8, frameon=False, ncol=3, loc='lower center')
    ax.set_ylim(-1.1, 1.1); ax.tick_params(labelsize=8)
    plt.tight_layout()
