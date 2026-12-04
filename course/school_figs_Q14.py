# Quantum course, unit 14: spin and addition of angular momenta


@fig('Q14-a')
def _():
    f, ax = plt.subplots(figsize=(6.4, 3.2))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(-0.4, 4.2)
    prod = [r'$|{\uparrow\uparrow}\rangle$', r'$|{\uparrow\downarrow}\rangle$', r'$|{\downarrow\uparrow}\rangle$', r'$|{\downarrow\downarrow}\rangle$']
    for k, s in enumerate(prod):
        ax.text(1.2, 3.4 - k * 1.0, s, fontsize=12, va='center')
    ax.text(1.4, 4.05, 'בסיס מכפלה', fontsize=9, ha='center')
    trip = [(r'$|1,1\rangle=|{\uparrow\uparrow}\rangle$', 3.4), (r'$|1,0\rangle=\frac{1}{\sqrt{2}}(|{\uparrow\downarrow}\rangle+|{\downarrow\uparrow}\rangle)$', 2.4), (r'$|1,-1\rangle=|{\downarrow\downarrow}\rangle$', 1.4)]
    for s, y in trip:
        ax.text(4.2, y, s, fontsize=11, va='center', color=GOAL)
    ax.text(4.2, 0.2, r'$|0,0\rangle=\frac{1}{\sqrt{2}}(|{\uparrow\downarrow}\rangle-|{\downarrow\uparrow}\rangle)$', fontsize=11, va='center', color=GIVEN)
    ax.text(9.6, 2.4, 'טריפלט', fontsize=9.5, color=GOAL, ha='right'); ax.text(9.6, -0.3, 'סינגלט', fontsize=9.5, color=GIVEN, ha='right')
    ar_av(ax, 2.7, 2.0, 3.9, 2.0, c=INK)
    plt.tight_layout()


@fig('Q14-b')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.0))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(0, 3.4)
    for k in range(6):
        ax.add_patch(_Re_av((0.6 + k * 0.5, 1.6), 0.4, 0.4, fc=AUX, alpha=0.6))
    ax.text(2.1, 2.4, r'$3\times2=6$', fontsize=12, ha='center')
    ax.text(2.1, 1.1, r'$\ell=1,\ s=\frac{1}{2}$', fontsize=11, ha='center')
    ar_av(ax, 3.9, 1.8, 5.0, 1.8, c=INK)
    for k in range(4):
        ax.add_patch(_Re_av((5.4 + k * 0.5, 2.3), 0.4, 0.4, fc=GOAL, alpha=0.6))
    for k in range(2):
        ax.add_patch(_Re_av((5.4 + k * 0.5, 1.0), 0.4, 0.4, fc=GIVEN, alpha=0.6))
    ax.text(8.0, 2.5, r'$j=3/2$', fontsize=12, color=GOAL)
    ax.text(8.0, 1.2, r'$j=1/2$', fontsize=12, color=GIVEN)
    plt.tight_layout()


@fig('Q14-c')
def _():
    f, ax = plt.subplots(figsize=(5.4, 3.6))
    rows = [r'$|1,\uparrow\rangle$', r'$|1,\downarrow\rangle$', r'$|0,\uparrow\rangle$', r'$|0,\downarrow\rangle$', r'$|-1,\uparrow\rangle$', r'$|-1,\downarrow\rangle$']
    cols = [r'$\frac{3}{2},\frac{3}{2}$', r'$\frac{3}{2},\frac{1}{2}$', r'$\frac{3}{2},-\frac{1}{2}$', r'$\frac{3}{2},-\frac{3}{2}$', r'$\frac{1}{2},\frac{1}{2}$', r'$\frac{1}{2},-\frac{1}{2}$']
    a, b = np.sqrt(1 / 3), np.sqrt(2 / 3)
    M = np.zeros((6, 6))
    M[0, 0] = 1; M[1, 1] = a; M[2, 1] = b; M[3, 2] = b; M[4, 2] = a; M[5, 3] = 1
    M[1, 4] = b; M[2, 4] = -a; M[3, 5] = a; M[4, 5] = -b
    ax.imshow(M, cmap='RdBu_r', vmin=-1, vmax=1)
    for i in range(6):
        for j in range(6):
            if abs(M[i, j]) > 1e-9:
                ax.text(j, i, '%+.2f' % M[i, j], ha='center', va='center', fontsize=8)
    ax.set_xticks(range(6)); ax.set_xticklabels(cols, fontsize=9.5); ax.set_yticks(range(6)); ax.set_yticklabels(rows, fontsize=8)
    ax.xaxis.tick_top()
    plt.tight_layout()


@fig('Q14-e1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.0))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(-1.2, 1.2)
    ax.plot([0.5, 3], [0, 0], color=INK, lw=2); ax.text(1.75, 0.12, '4 מצבים', ha='center', fontsize=9)
    ax.plot([5, 7.5], [0.25, 0.25], color=GOAL, lw=2.4); ax.text(7.7, 0.25, r'$S=1:\ +J/4$', fontsize=10.5, va='center', color=GOAL)
    ax.plot([5, 7.5], [-0.75, -0.75], color=GIVEN, lw=2.4); ax.text(7.7, -0.75, r'$S=0:\ -3J/4$', fontsize=10.5, va='center', color=GIVEN)
    ax.plot([3, 5], [0, 0.25], color=GR, ls=':'); ax.plot([3, 5], [0, -0.75], color=GR, ls=':')
    ax.annotate('', xy=(4.6, -0.75), xytext=(4.6, 0.25), arrowprops=dict(arrowstyle='<->', color=INK))
    ax.text(4.35, -0.25, r'$J$', fontsize=11, ha='right')
    plt.tight_layout()


@fig('Q14-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.0))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(-0.5, 3.4)
    ax.plot([0.5, 2.5], [0, 0], color=INK, lw=2); ax.text(1.5, -0.35, '3s', ha='center', fontsize=10)
    ax.plot([0.5, 2.5], [2.4, 2.4], color=INK, lw=2); ax.text(1.5, 2.55, '3p', ha='center', fontsize=10)
    ax.plot([4, 6], [2.7, 2.7], color=GOAL, lw=2); ax.text(6.2, 2.7, r'$j=\frac{3}{2}$', fontsize=10.5, va='center')
    ax.plot([4, 6], [2.1, 2.1], color=GIVEN, lw=2); ax.text(6.2, 2.1, r'$j=\frac{1}{2}$', fontsize=10.5, va='center')
    ax.plot([2.5, 4], [2.4, 2.7], color=GR, ls=':'); ax.plot([2.5, 4], [2.4, 2.1], color=GR, ls=':')
    ax.plot([4, 6], [0, 0], color=INK, lw=2)
    ax.annotate('', xy=(4.6, 0.05), xytext=(4.6, 2.65), arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=1.8))
    ax.annotate('', xy=(5.4, 0.05), xytext=(5.4, 2.05), arrowprops=dict(arrowstyle='-|>', color=GIVEN, lw=1.8))
    ax.text(7.6, 1.4, r'D$_2$: 589.0 nm', fontsize=10, color=GOAL); ax.text(7.6, 0.8, r'D$_1$: 589.6 nm', fontsize=10, color=GIVEN)
    plt.tight_layout()


@fig('Q14-y1')
def _():
    f, ax = plt.subplots(figsize=(4.6, 3.4))
    M = np.array([[0, 0.5], [0.5, 0]])
    ax.imshow(M, cmap='Reds', vmin=0, vmax=0.7)
    for i in range(2):
        for j in range(2):
            ax.text(j, i, f'{M[i, j]:.1f}', ha='center', va='center', fontsize=12)
    ax.set_xticks([0, 1]); ax.set_xticklabels([r'$\uparrow$', r'$\downarrow$'], fontsize=12)
    ax.set_yticks([0, 1]); ax.set_yticklabels([r'$\uparrow$', r'$\downarrow$'], fontsize=12)
    ax.set_xlabel('חלקיק ב', fontsize=9); ax.set_ylabel('חלקיק א', fontsize=9)
    plt.tight_layout()


@fig('Q14-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    ax.bar([0, 1], [2 / 3, 1 / 3], color=[GOAL, GIVEN], width=0.5)
    ax.set_xticks([0, 1]); ax.set_xticklabels([r'$|m_\ell=0,\uparrow\rangle$', r'$|m_\ell=1,\downarrow\rangle$'], fontsize=10)
    ax.text(0, 0.69, '2/3', ha='center', fontsize=10); ax.text(1, 0.36, '1/3', ha='center', fontsize=10)
    ax.set_ylim(0, 0.8); ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('Q14-y3')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    for k, (j, c) in enumerate([(2, GOAL), (1, AUX), (0, GIVEN)]):
        for m in range(2 * j + 1):
            ax.add_patch(_Re_av((m * 0.55, 2 - k), 0.45, 0.6, fc=c, alpha=0.7))
        ax.text(5.6, 2.3 - k, r'$j=%d$:  %d' % (j, 2 * j + 1), fontsize=10.5, va='center')
    ax.set_xlim(-0.2, 7.5); ax.set_ylim(-0.2, 2.8); ax.axis('off')
    ax.text(0, -0.15, r'$3\times3=5+3+1$', fontsize=11)
    plt.tight_layout()
