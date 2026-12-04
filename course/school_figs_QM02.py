# Quantum course, math lesson M2: ordinary differential equations


@fig('QM02-a')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    x = np.linspace(0, 3, 300)
    for c in (0.5, 1.0, 1.5, 2.0):
        ax.plot(x, c * np.exp(-0.9 * x), color=GIVEN, lw=1.4, alpha=0.4 + 0.25 * (c / 2))
    for c in (0.2, 0.35, 0.5):
        ax.plot(x, c * np.exp(0.7 * x), color=GOAL, lw=1.4, alpha=0.6)
    ax.text(2.2, 0.35, r"$y'=-\lambda y$", fontsize=10, color=GIVEN)
    ax.text(2.0, 3.4, r"$y'=+\lambda y$", fontsize=10, color=GOAL)
    ax.set_xlabel(r'$x$', fontsize=10); ax.set_ylabel(r'$y$', fontsize=10)
    ax.set_ylim(0, 4.2); ax.tick_params(labelsize=8)
    ax.set_title('משפחת פתרונות: הקבוע נקבע מתנאי ההתחלה', fontsize=9)
    plt.tight_layout()


@fig('QM02-b')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.8))
    x = np.linspace(0, 4 * np.pi, 400)
    a1.plot(x, np.sin(x), color=GIVEN, lw=1.8); a1.plot(x, np.cos(x), color=AUX, lw=1.8)
    a1.set_title("מתנודד", fontsize=9, color=GIVEN); a1.text(0.3, 0.75, r"$y''=-k^2y$", fontsize=10, color=GIVEN)
    a1.set_xticks([]); a1.tick_params(labelsize=8)
    x2 = np.linspace(-2, 2, 300)
    a2.plot(x2, np.exp(x2), color=GOAL, lw=1.8, label=r'$e^{\kappa x}$')
    a2.plot(x2, np.exp(-x2), color=KEY, lw=1.8, label=r'$e^{-\kappa x}$')
    a2.set_title("מעריכי", fontsize=9, color=GOAL); a2.text(-0.9, 4.6, r"$y''=+\kappa^2y$", fontsize=10, color=GOAL)
    a2.legend(fontsize=8, frameon=False); a2.set_ylim(0, 6); a2.set_xticks([]); a2.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM02-c')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    bx_av(ax, 5.5, 3.0, 6.4, 0.7, r"$y''+by'+cy=0\ \Rightarrow\ y=e^{rx}\ \Rightarrow\ r^2+br+c=0$", GIVEN, 9)
    for x, t, c in [(1.9, 'שני שורשים ממשיים\nצירוף מעריכים', GOAL),
                    (5.5, 'שורש כפול\nמעריך כפול פולינום', KEY),
                    (9.1, 'שורשים מרוכבים\nתנודה', AUX)]:
        bx_av(ax, x, 1.5, 3.0, 1.1, t, c, 8.6)
        ar_av(ax, 5.5, 2.62, x, 2.08, GR, 1.0)
    note_av(ax, 5.5, 0.35, 'המשוואה הדיפרנציאלית הופכת למשוואה ריבועית', INK, 8.8)


@fig('QM02-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    x = np.linspace(0, 2 * np.pi, 400)
    ax.plot(x, np.cos(2 * x), color=GOAL, lw=2.2, label=r'$y=\cos 2x$')
    ax.plot([0], [1], 'o', color=GIVEN, ms=7)
    ax.annotate(r"$y(0)=1,\ y'(0)=0$", xy=(0, 1), xytext=(0.6, 1.25), fontsize=9, color=GIVEN,
                arrowprops=dict(arrowstyle='-|>', color=GIVEN, lw=1))
    ax.plot(x, 0.5 * np.sin(2 * x), color=GR, lw=1, ls='--', label=r'$\frac{1}{2}\sin 2x$')
    ax.axhline(0, color=GR, lw=0.6)
    ax.set_xlabel(r'$x$', fontsize=10); ax.set_ylim(-1.3, 1.5)
    ax.legend(fontsize=8, frameon=False, loc='lower right'); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM02-e2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    L = 1.0
    x = np.linspace(0, L, 300)
    for k, c, lw in [(np.pi, GIVEN, 2.0), (2 * np.pi, AUX, 2.0), (3 * np.pi, KEY, 2.0), (2.4, GR, 1.2), (5.0, GR, 1.2)]:
        ax.plot(x, np.sin(k * x), color=c, lw=lw, ls='-' if c != GR else '--')
    ax.axhline(0, color=INK, lw=0.6)
    ax.axvline(L, color=GOAL, lw=1.4)
    ax.text(L + 0.01, 0.8, r'$y(L)=0$?', fontsize=9, color=GOAL)
    ax.text(0.02, -1.15, 'רציף: מקיים את התנאי ; מקווקו: נכשל', fontsize=8.5, color=INK)
    ax.set_xlim(0, 1.18); ax.set_ylim(-1.25, 1.15); ax.set_xticks([0, 1]); ax.set_xticklabels(['0', r'$L$'])
    ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM02-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    x = np.linspace(0, 4, 300)
    ax.plot(x, np.exp(-1.2 * x), color=GIVEN, lw=2.2, label=r'$e^{-\kappa x}$')
    ax.plot(x, 0.02 * np.exp(1.2 * x), color=GOAL, lw=1.8, ls='--', label=r'$e^{+\kappa x}$')
    ax.set_ylim(0, 1.6); ax.set_xlabel(r'$x$', fontsize=10)
    ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    ax.set_title('דרישת התנהגות באינסוף בוחרת פתרון אחד', fontsize=9)
    plt.tight_layout()


@fig('QM02-y2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    t = np.linspace(0, 12, 600)
    w = 1.0
    for g, c, lab in [(0.15, GIVEN, 'ריסון חלש'), (1.0, KEY, 'קריטי'), (2.5, GOAL, 'ריסון חזק')]:
        if g < w:
            wd = np.sqrt(w ** 2 - g ** 2)
            y = np.exp(-g * t) * (np.cos(wd * t) + g / wd * np.sin(wd * t))
        elif g == w:
            y = (1 + w * t) * np.exp(-w * t)
        else:
            r1 = -g + np.sqrt(g ** 2 - w ** 2); r2 = -g - np.sqrt(g ** 2 - w ** 2)
            A = r2 / (r2 - r1); B = 1 - A
            y = A * np.exp(r1 * t) + B * np.exp(r2 * t)
        ax.plot(t, y, color=c, lw=1.8, label=lab)
    ax.axhline(0, color=GR, lw=0.6); ax.set_xlabel(r'$t$', fontsize=10)
    ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('QM02-y3')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.8))
    x = np.linspace(0, 4 * np.pi, 500)
    y1 = np.cos(x); y2 = 0.6 * np.sin(3 * x)
    ax.plot(x, y1, color=GIVEN, lw=1.2, alpha=0.8, label=r'$y_1$')
    ax.plot(x, y2, color=AUX, lw=1.2, alpha=0.8, label=r'$y_2$')
    ax.plot(x, y1 + y2, color=GOAL, lw=2.2, label=r'$y_1+y_2$')
    ax.legend(fontsize=8.5, frameon=False, ncol=3, loc='upper right'); ax.set_xticks([]); ax.tick_params(labelsize=8)
    ax.set_ylim(-2, 2.2)
    plt.tight_layout()
