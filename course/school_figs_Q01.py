# Quantum course, unit 1: the crisis of classical physics
_h_q, _c_q, _k_q, _e_q = 6.62607015e-34, 2.99792458e8, 1.380649e-23, 1.602176634e-19


def _planck_q(lam, T):
    return 2 * _h_q * _c_q ** 2 / lam ** 5 / np.expm1(_h_q * _c_q / (lam * _k_q * T))


@fig('Q01-a')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    lam = np.linspace(100e-9, 3000e-9, 600)
    for T, c in [(3500, GOAL), (4500, KEY), (5800, GIVEN)]:
        ax.plot(lam * 1e9, _planck_q(lam, T) / 1e13, color=c, lw=2, label=f'{T} K')
    T = 5800
    rj = 2 * _c_q * _k_q * T / lam ** 4
    ax.plot(lam * 1e9, rj / 1e13, color=INK, lw=1.3, ls='--', label='ריילי–ג\'ינס')
    ax.set_ylim(0, 3.2); ax.set_xlim(100, 3000)
    ax.set_xlabel('אורך גל (ננומטר)', fontsize=8.6); ax.set_ylabel('עוצמה (יחסית)', fontsize=8.6)
    ax.axvspan(380, 750, color='#ffd33d', alpha=0.15)
    ax.legend(fontsize=8, frameon=False); ax.tick_params(labelsize=8)
    ax.text(160, 2.7, 'קטסטרופת\nהעל-סגול', fontsize=8.5, color=INK)
    plt.tight_layout()


@fig('Q01-b')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    nu = np.linspace(0, 15, 200)  # 1e14 Hz
    for W, c, name in [(2.28, GIVEN, 'נתרן'), (4.3, GOAL, 'אבץ')]:
        K = _h_q * nu * 1e14 / _e_q - W
        m = K > 0
        ax.plot(nu[m], K[m], color=c, lw=2, label=name)
        ax.plot(nu[~m], 0 * nu[~m], color=c, lw=1, ls=':')
        nu0 = W * _e_q / _h_q / 1e14
        ax.plot(nu0, 0, 'o', color=c)
    ax.set_xlabel('תדר האור (10^14 הרץ)', fontsize=8.6)
    ax.set_ylabel('אנרגיה קינטית מרבית (eV)', fontsize=8.6)
    ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    ax.text(9.5, 0.4, 'שיפוע = h', fontsize=9, color=INK)
    plt.tight_layout()


@fig('Q01-c')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 3.0), gridspec_kw={'width_ratios': [1, 1.4]})
    for n in range(1, 7):
        E = -13.6 / n ** 2
        a1.plot([0, 1], [E, E], color=INK if n > 1 else GOAL, lw=1.4)
        a1.text(1.05, E, f'n={n}', fontsize=7.5, va='center')
    for n, c in [(3, '#d1242f'), (4, '#1a7f37'), (5, '#1f6feb'), (6, '#8250df')]:
        a1.annotate('', xy=(0.2 + 0.12 * (n - 3), -13.6 / 4), xytext=(0.2 + 0.12 * (n - 3), -13.6 / n ** 2),
                    arrowprops=dict(arrowstyle='-|>', color=c, lw=1.4))
    a1.set_ylabel('אנרגיה (eV)', fontsize=8.5); a1.set_xticks([]); a1.set_ylim(-14.5, 0.5); a1.tick_params(labelsize=8)
    a1.set_title('רמות בוהר', fontsize=9)
    R = 1.0973731568e7
    a2.set_facecolor('#111'); a2.set_xlim(380, 680); a2.set_ylim(0, 1)
    for n, c in [(3, '#ff4d4d'), (4, '#33ddff'), (5, '#6f6fff'), (6, '#b45cff')]:
        lam = 1e9 / (R * (1 / 4 - 1 / n ** 2))
        a2.axvline(lam, color=c, lw=3)
        a2.text(lam, 1.03, f'{lam:.0f}', fontsize=7.5, ha='center', color=INK)
    a2.set_yticks([]); a2.set_xlabel('אורך גל (ננומטר)', fontsize=8.5); a2.tick_params(labelsize=8)
    a2.set_title('סדרת בלמר', fontsize=9)
    plt.tight_layout()


@fig('Q01-e1')
def _():
    ax = canvas(6.2, 3.0)
    ax.set_xlim(0, 10); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    E = 1239.84 / 400; W = 2.28; K = E - W
    sc = 1.0
    ax.add_patch(_Re_av((1.0, 0.4), 2.2, W * sc, fc=GR, alpha=0.3, ec=GR))
    ax.add_patch(_Re_av((1.0, 0.4 + W * sc), 2.2, K * sc, fc=AUX, alpha=0.45, ec=AUX))
    ax.annotate('', xy=(0.6, 0.4 + E * sc), xytext=(0.6, 0.4), arrowprops=dict(arrowstyle='<->', color=GOAL, lw=1.6))
    ax.text(0.45, 0.4 + E * sc / 2, f'{E:.2f}', fontsize=9, color=GOAL, ha='right')
    ax.text(2.1, 0.4 + W / 2, f'{W:.2f}', fontsize=9.5, ha='center')
    ax.text(2.1, 0.4 + W + K / 2, f'{K:.2f}', fontsize=9.5, ha='center')
    note_av(ax, 6.6, 3.3, 'אנרגיית הפוטון (eV)', GOAL, 9)
    note_av(ax, 6.6, 2.6, 'פונקציית העבודה של נתרן', INK, 9)
    note_av(ax, 6.6, 1.9, 'אנרגיה קינטית של האלקטרון', AUX, 9)
    note_av(ax, 6.6, 1.0, 'אור באורך 400 ננומטר על נתרן', INK, 8.6)
    plt.tight_layout() if False else None


@fig('Q01-e2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    names = ['אלקטרון\n100 eV', 'נייטרון\nתרמי', 'אטום הליום\nבחדר', 'כדור טניס\n30 מ/ש']
    lam = [1.226e-10, 1.8e-10, 7.3e-11, 6.626e-34 / (0.057 * 30)]
    cols = [GIVEN, AUX, KEY, GOAL]
    ax.bar(names, lam, color=cols, alpha=0.8)
    ax.set_yscale('log'); ax.set_ylabel('אורך גל דה ברויי (מטר)', fontsize=8.5)
    ax.axhline(1e-10, color=INK, lw=0.8, ls=':')
    ax.text(3.3, 1.5e-10, 'גודל אטום', fontsize=8.5, color=INK, ha='right')
    ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q01-y1')
def _():
    f, axs = plt.subplots(1, 4, figsize=(6.8, 2.6), sharey=True)
    rng = np.random.default_rng(2)
    x = np.linspace(-1, 1, 400)
    I = np.cos(9 * x) ** 2 * np.sinc(2.2 * x) ** 2
    p = I / I.sum()
    for a, n in zip(axs, (20, 200, 2000, 20000)):
        xs = rng.choice(x, n, p=p) + rng.normal(0, 0.004, n)
        ys = rng.random(n)
        a.scatter(xs, ys, s=0.6 if n > 2000 else 2.5, color=GIVEN, alpha=0.6)
        a.set_title(f'{n} חלקיקים', fontsize=8.5)
        a.set_xticks([]); a.set_yticks([])
    plt.tight_layout()


@fig('Q01-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    th = np.linspace(0, np.pi, 300)
    lc = 2.426
    ax.plot(np.degrees(th), lc * (1 - np.cos(th)), color=GOAL, lw=2)
    ax.axhline(2 * lc, color=GR, lw=0.8, ls=':')
    ax.text(5, 2 * lc + 0.15, '4.85 פיקומטר', fontsize=8.5, color=INK)
    ax.set_xlabel('זווית הפיזור (מעלות)', fontsize=8.6); ax.set_ylabel('שינוי אורך הגל (פיקומטר)', fontsize=8.6)
    ax.tick_params(labelsize=8); ax.set_xlim(0, 180)
    plt.tight_layout()


@fig('Q01-y3')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    b = 2.898e-3
    for T, c, name in [(5778, GIVEN, 'השמש'), (3000, KEY, 'נורת להט'), (310, GOAL, 'גוף האדם')]:
        lam = np.logspace(-7, -4.3, 600)
        B = _planck_q(lam, T)
        ax.plot(lam * 1e6, B / B.max(), color=c, lw=2, label=name)
        ax.axvline(b / T * 1e6, color=c, lw=0.8, ls=':')
    ax.set_xscale('log'); ax.set_xlabel('אורך גל (מיקרומטר)', fontsize=8.6)
    ax.set_ylabel('עוצמה (מנורמלת)', fontsize=8.6)
    ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()
