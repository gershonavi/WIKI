# P vs NP course, unit 27: natural proofs and algebrisation


@cfig('C27-a')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    L = [('n=2, k=1', 2, 16), ('n=3, k=1', 2, 256), ('n=3, k=2', 136, 256), ('n=4, k=2', 7842, 65536), ('n=4, k=3', 62022, 65536)]
    v = [100 * a / b for _, a, b in L]
    ax.barh(range(5)[::-1], v, color=[GR, GR, GIVEN, GIVEN, AUX], height=.6)
    for i, (t, a, b) in enumerate(L): ax.text(v[i] + 1.5, 4 - i, f'{a:,} / {b:,}', va='center', fontsize=9.5)
    ax.set_yticks(range(5)[::-1]); ax.set_yticklabels([t for t, _, _ in L], fontsize=10); ax.set_xlim(0, 125); ax.set_xticks([0, 25, 50, 75, 100]); ax.set_xlabel('אחוז הפונקציות שמקיימות את התכונה', fontsize=10); ax.tick_params(labelsize=9)


@cfig('C27-b')
def _():
    ax = cx_ax(7.4, 3.0, (-.2, 14.4), (-.4, 5.0))
    for y, t, c, r, rc in ((3.9, 'פונקציה פסאודו-אקראית', GIVEN, 'תמיד: לא', GOAL), (1.1, 'פונקציה אקראית', KEY, 'לעיתים קרובות: כן', AUX)):
        cx_box(ax, 2.2, y, 4.2, 1.2, t, c=c, fs=10.5); cx_arr(ax, (4.4, y), (5.7, y), lw=1.5); cx_table(ax, [list('0110') if y > 2 else list('1011')], x0=5.8, y0=y + .3, w=.5, h=.6, head=False, fs=11)
        cx_arr(ax, (7.9, y), (9.0, 2.5 + (.45 if y > 2 else -.45)), lw=1.5); cx_arr(ax, (11.4, 2.5 + (.45 if y > 2 else -.45)), (12.1, y - (.3 if y > 2 else -.3)), lw=1.5); ax.text(12.4, y + (.15 if y > 2 else -.35), r, ha='center', fontsize=10.5, color=rc)
    cx_box(ax, 10.2, 2.5, 2.2, 1.5, 'התכונה', c=INK, fs=11, a=.1); ax.text(6.8, 2.5, 'טבלת אמת', ha='center', fontsize=9.5, color='#57606a')


@cfig('C27-c')
def _():
    ax = cx_ax(4.0, 3.6, (-1.1, 5.2), (-1.0, 5.2), eq=True)
    q = lambda x, y: (1 + 2 * x) * (1 - x) * (1 - y) % 5
    for x in range(5):
        for y in range(5):
            fc = '#fff3e0' if (x, y) == (2, 3) else ('#d6e6ff' if x < 2 and y < 2 else 'white'); ax.add_patch(_Re_c((x, y), 1, 1, fc=fc, ec='#c9d1d9', lw=1)); ax.text(x + .5, y + .5, str(q(x, y)), ha='center', va='center', fontsize=13, color=GOAL if (x, y) == (2, 3) else INK, fontweight='bold' if x < 2 and y < 2 or (x, y) == (2, 3) else 'normal')
        ax.text(x + .5, -.35, str(x), ha='center', va='center', fontsize=10, color='#57606a'); ax.text(-.35, x + .5, str(x), ha='center', va='center', fontsize=10, color='#57606a')
    ax.add_patch(_Re_c((0, 0), 2, 2, fc='none', ec=GIVEN, lw=2.4, zorder=5)); ax.text(5.1, -.35, 'x', fontsize=11, va='center'); ax.text(-.35, 5.08, 'y', fontsize=11, ha='center')
