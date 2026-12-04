# Quantum course, unit 27: Bell inequalities, teleportation, no-cloning


@fig('Q27-a')
def _():
    f, ax = plt.subplots(figsize=(6.4, 3.0))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(-1.6, 1.6); ax.set_aspect('equal')
    ax.add_patch(_Ci_av((5, 0), 0.3, fc=GR, alpha=0.6)); ax.text(5, -0.65, 'מקור', ha='center', fontsize=8.5)
    ar_av(ax, 4.7, 0, 2.4, 0, c=INK); ar_av(ax, 5.3, 0, 7.6, 0, c=INK)
    t = np.linspace(0, 2 * np.pi, 200)
    for cx, name, angs, labs, c in [(1.4, 'אליס', [0, 90], ['a', "a'"], GIVEN), (8.6, 'בוב', [45, 135], ['b', "b'"], GOAL)]:
        ax.plot(cx + np.cos(t), np.sin(t), color=GR, lw=1)
        for a, l in zip(angs, labs):
            r = np.radians(a); ax.annotate('', xy=(cx + np.cos(r), np.sin(r)), xytext=(cx, 0), arrowprops=dict(arrowstyle='-|>', color=c, lw=1.8))
            ax.text(cx + 1.2 * np.cos(r), 1.2 * np.sin(r), r'$%s$' % l, fontsize=11, color=c, ha='center', va='center')
        ax.text(cx, -1.45, name, ha='center', fontsize=9.5)
    plt.tight_layout()


@fig('Q27-b')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    th = np.linspace(0, 180, 400)
    ax.plot(th, -np.cos(np.radians(th)), color=GOAL, lw=2.2, label='קוונטים')
    ax.plot(th, -1 + 2 * th / 180, color=GIVEN, lw=2, ls='--', label='מודל משתנים חבויים')
    ax.set_xlabel('הזווית בין המגלים במעלות', fontsize=8.6); ax.set_ylabel(r'$E(\theta)$', fontsize=10); ax.legend(fontsize=8.5, frameon=False); ax.tick_params(labelsize=8)
    ax.set_xticks([0, 45, 90, 135, 180])
    plt.tight_layout()


@fig('Q27-c')
def _():
    f, ax = plt.subplots(figsize=(6.6, 2.6))
    ax.axis('off'); ax.set_xlim(-0.6, 7.6); ax.set_ylim(-0.6, 2.6)
    circ_q(ax, 3, [(0, 'c', (0, 1), ''), (1, 'g', 0, 'H'), (2, 'm', 0, ''), (2, 'm', 1, ''), (3, 'g', 2, 'X'), (4, 'g', 2, 'Z')],
           labels=[r'$|\psi\rangle$', r'$A$', r'$B$'])
    ax.plot([3.8, 3.8], [1, 0.25], color=INK, lw=0.8, ls='--'); ax.plot([4.8, 4.8], [2, 0.25], color=INK, lw=0.8, ls='--')
    ax.text(-0.3, 0.5, r'$|\Phi^+\rangle$', fontsize=10, color=GOAL, ha='right')
    ax.text(6.3, 0, r'$|\psi\rangle$', fontsize=11, color=GOAL)
    plt.tight_layout()


@fig('Q27-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    th = np.linspace(0, 90, 400); r = np.radians(th)
    ax.plot(th, np.abs(3 * np.cos(r) - np.cos(3 * r)), color=GOAL, lw=2.2)
    ax.axhline(2, color=GIVEN, ls='--', lw=1.5); ax.text(70, 2.08, 'גבול מקומי', fontsize=9, color=GIVEN)
    ax.axhline(2 * np.sqrt(2), color=GR, ls=':'); ax.text(52, 2.9, r'$2\sqrt{2}$', fontsize=10)
    ax.set_xlabel('הזווית בין ההגדרות במעלות', fontsize=8.6); ax.set_ylabel(r'$|S|$', fontsize=10); ax.tick_params(labelsize=8); ax.set_ylim(0, 3.2)
    plt.tight_layout()


@fig('Q27-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(0, 4.4)
    rows = [('00', 'I'), ('01', 'X'), ('10', 'Z'), ('11', 'ZX')]
    bx_av(ax, 2.5, 4.0, 3.0, 0.55, 'תוצאת אליס', c=GIVEN, fs=9); bx_av(ax, 7.0, 4.0, 3.0, 0.55, 'תיקון של בוב', c=GOAL, fs=9)
    for k, (a, b) in enumerate(rows):
        y = 3.1 - k * 0.8
        ax.text(2.5, y, a, ha='center', fontsize=12); ax.text(7.0, y, b, ha='center', fontsize=12)
        ar_av(ax, 3.6, y, 5.8, y, c=GR)
    plt.tight_layout()


@fig('Q27-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    ax.bar([0, 1, 2], [0.5 + 1 / 6, 5 / 6, 1.0], color=[GR, GOAL, GIVEN], width=0.55)
    ax.set_xticks([0, 1, 2]); ax.set_xticklabels(['מדידה וניחוש', 'משכפל אופטימלי', 'שכפול מושלם: אסור'], fontsize=8.6)
    for x, v, s in [(0, 2 / 3, '2/3'), (1, 5 / 6, '5/6'), (2, 1, '1')]:
        ax.text(x, v + 0.02, s, ha='center', fontsize=10)
    ax.set_ylabel('נאמנות', fontsize=8.6); ax.set_ylim(0, 1.15); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q27-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    ex = [('1982', 2.697, 0.015), ('2015', 2.42, 0.20)]
    for k, (y, v, e) in enumerate(ex):
        ax.errorbar(k, v, yerr=e, fmt='o', color=GOAL, ms=7, capsize=5)
        ax.text(k + 0.08, v + 0.03, y, fontsize=9.5)
    ax.axhline(2, color=GIVEN, ls='--'); ax.axhline(2 * np.sqrt(2), color=GR, ls=':')
    ax.set_xticks([0, 1]); ax.set_xticklabels(['אספה, פריז', 'דלפט, ללא פרצות'], fontsize=8.6); ax.set_xlim(-0.6, 1.6); ax.set_ylim(1.8, 3.0)
    ax.set_ylabel(r'$S$', fontsize=10); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q27-y3')
def _():
    f, ax = plt.subplots(figsize=(6.4, 2.3))
    ax.axis('off'); ax.set_xlim(-0.6, 6.6); ax.set_ylim(-0.6, 1.6)
    circ_q(ax, 2, [(0, 'g', 0, 'X/Z'), (2, 'c', (0, 1), ''), (3, 'g', 0, 'H'), (4, 'm', 0, ''), (4, 'm', 1, '')], labels=[r'$A$', r'$B$'])
    ax.text(-0.35, 0.5, r'$|\Phi^+\rangle$', fontsize=10, color=GOAL, ha='right')
    ax.text(2.0, 0.5, 'הקיוביט נשלח', fontsize=8.5, ha='center')
    plt.tight_layout()
