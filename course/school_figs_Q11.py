# Quantum course, unit 11: two-level systems and spin 1/2


@fig('Q11-a')
def _():
    f, ax = plt.subplots(figsize=(6.6, 2.9))
    ax.axis('off'); ax.set_xlim(0, 11); ax.set_ylim(0, 4)
    ax.add_patch(_Re_av((0.2, 1.75), 0.8, 0.5, fc=GR, alpha=0.4)); ax.text(0.6, 1.4, 'תנור', fontsize=8.5, ha='center')
    ax.plot([1.0, 5.4], [2, 2], color=INK, lw=1.5)
    ax.add_patch(_Po_av([[3.2, 2.6], [5.4, 2.6], [4.9, 3.2], [3.7, 3.2]], closed=True, fc=GIVEN, alpha=0.5))
    ax.add_patch(_Po_av([[3.2, 1.2], [5.4, 1.2], [5.4, 1.6], [4.3, 1.4], [3.2, 1.6]], closed=True, fc=GOAL, alpha=0.5))
    ax.text(4.3, 3.45, 'מגנט לא אחיד', fontsize=8.5, ha='center')
    ax.plot([5.4, 8.5], [2.0, 2.9], color=INK, lw=1.2); ax.plot([5.4, 8.5], [2.0, 1.1], color=INK, lw=1.2)
    ax.plot([8.5, 8.5], [0.4, 3.6], color=GR, lw=2)
    ax.add_patch(_Ci_av((8.5, 2.9), 0.16, fc=GOAL)); ax.add_patch(_Ci_av((8.5, 1.1), 0.16, fc=GOAL))
    ax.text(8.8, 2.85, 'מעלה', fontsize=8.5); ax.text(8.8, 1.05, 'מטה', fontsize=8.5)
    ax.plot([10.0, 10.0], [0.4, 3.6], color=GR, lw=2); ax.plot([10.0, 10.0], [1.1, 2.9], color=AUX, lw=6, alpha=0.6)
    ax.text(10.0, 0.1, 'ציפייה קלאסית', fontsize=8, ha='center', color=AUX)
    ax.text(8.5, 0.1, 'תוצאה', fontsize=8, ha='center', color=GOAL)
    plt.tight_layout()


@fig('Q11-b')
def _():
    f, ax = plt.subplots(figsize=(4.4, 4.0))
    bloch_q(ax, [(1, 0, 0), (0, 1, 0), (np.sin(1.0) * np.cos(0.6), np.sin(1.0) * np.sin(0.6), np.cos(1.0))],
            labels=[r'$|+\rangle$', r'$|{+i}\rangle$', r'$|\psi\rangle$'], cols=[GIVEN, AUX, GOAL])
    plt.tight_layout()


@fig('Q11-c')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 3.0), gridspec_kw={'width_ratios': [1, 1.3]})
    th = 0.8; vecs = [(np.sin(th) * np.cos(p), np.sin(th) * np.sin(p), np.cos(th)) for p in np.linspace(0, 2 * np.pi, 7)[:-1]]
    bloch_q(a1, vecs, cols=[GOAL, AUX, KEY, GIVEN, INK, GR])
    t = np.linspace(0, 3, 300)
    a2.plot(t, np.sin(th) * np.cos(2 * np.pi * t), color=GIVEN, lw=2, label=r'$\langle\sigma_x\rangle$')
    a2.plot(t, np.sin(th) * np.sin(2 * np.pi * t), color=AUX, lw=2, label=r'$\langle\sigma_y\rangle$')
    a2.plot(t, np.cos(th) + 0 * t, color=GOAL, lw=2, label=r'$\langle\sigma_z\rangle$')
    a2.set_xlabel('מחזורי לרמור', fontsize=8.6); a2.legend(fontsize=8, frameon=False, loc='upper center', ncol=3); a2.tick_params(labelsize=8)
    a2.set_ylim(-1.1, 1.45)
    plt.tight_layout()


@fig('Q11-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    th = np.linspace(0, np.pi, 300)
    ax.plot(np.degrees(th), np.cos(th / 2) ** 2, color=GOAL, lw=2.2, label='מעלה')
    ax.plot(np.degrees(th), np.sin(th / 2) ** 2, color=GIVEN, lw=2.2, label='מטה')
    ax.set_xlabel('הזווית בין הכיוונים (מעלות)', fontsize=8.6); ax.set_ylabel('הסתברות', fontsize=8.6)
    ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8); ax.set_xticks([0, 45, 90, 135, 180])
    plt.tight_layout()


@fig('Q11-e2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    t = np.linspace(0, 4 * np.pi, 600); Om = 1.0
    for D, c in [(0, GOAL), (1, GIVEN), (2, AUX)]:
        W = np.sqrt(Om ** 2 + D ** 2)
        ax.plot(t / (2 * np.pi), Om ** 2 / W ** 2 * np.sin(W * t / 2) ** 2, color=c, lw=2, label=r'$\Delta=%d\,\Omega$' % D if D else r'$\Delta=0$')
    ax.set_xlabel(r'$\Omega t/2\pi$', fontsize=10); ax.set_ylabel(r'$P_{\uparrow\to\downarrow}$', fontsize=10)
    ax.legend(fontsize=8.5, frameon=False, loc='upper right'); ax.tick_params(labelsize=8); ax.set_ylim(0, 1.25)
    plt.tight_layout()


@fig('Q11-y1')
def _():
    f, ax = plt.subplots(figsize=(6.6, 2.7))
    ax.axis('off'); ax.set_xlim(0, 11); ax.set_ylim(0, 3.2)
    bx_av(ax, 1.0, 1.6, 1.3, 0.8, 'z', c=GIVEN, fs=11)
    bx_av(ax, 4.6, 2.3, 1.3, 0.8, 'x', c=AUX, fs=11)
    bx_av(ax, 8.2, 2.7, 1.3, 0.8, 'z', c=GIVEN, fs=11)
    ar_av(ax, 1.7, 1.8, 3.9, 2.3, c=INK); ax.text(2.4, 2.25, 'מעלה', fontsize=8.5)
    ar_av(ax, 1.7, 1.4, 3.6, 0.7, c=GR); ax.text(3.7, 0.6, 'נחסם', fontsize=8.5, color=GR)
    ar_av(ax, 5.3, 2.5, 7.5, 2.7, c=INK); ax.text(5.9, 2.85, 'מעלה (x)', fontsize=8.5)
    ar_av(ax, 5.3, 2.1, 7.2, 1.4, c=GR); ax.text(7.3, 1.3, 'נחסם', fontsize=8.5, color=GR)
    ar_av(ax, 8.9, 2.9, 10.2, 3.1, c=GOAL); ar_av(ax, 8.9, 2.5, 10.2, 2.0, c=GOAL)
    ax.text(10.3, 3.05, '50%', fontsize=9, color=GOAL); ax.text(10.3, 1.9, '50%', fontsize=9, color=GOAL)
    plt.tight_layout()


@fig('Q11-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    D = np.linspace(-6, 6, 500)
    for Om, c in [(0.5, GOAL), (1.5, GIVEN)]:
        ax.plot(D, Om ** 2 / (Om ** 2 + D ** 2), color=c, lw=2, label=r'$\Omega=%g$' % Om)
    ax.set_xlabel(r'$\Delta=\omega-\omega_0$', fontsize=10); ax.set_ylabel('הסתברות מרבית', fontsize=8.6)
    ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q11-y3')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.8))
    D = np.linspace(-12, 12, 1500); T = 2.0; tp = 0.15
    ax.plot(D, np.cos(D * T / 2) ** 2 * np.exp(-(D * tp) ** 2 / 2), color=GOAL, lw=1.8)
    ax.set_xlabel(r'$\Delta$', fontsize=10); ax.set_ylabel('הסתברות', fontsize=8.6); ax.tick_params(labelsize=8)
    ax.annotate('', xy=(np.pi / T * 2, 1.05), xytext=(0, 1.05), arrowprops=dict(arrowstyle='<->', color=INK))
    ax.text(0.6, 1.1, r'$2\pi/T$', fontsize=10); ax.set_ylim(0, 1.25)
    plt.tight_layout()
