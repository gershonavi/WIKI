# P vs NP course, unit 13: the Cook-Levin theorem


@cfig('C13-a')
def _():
    ax = cx_ax(7.2, 4.0, (-1.8, 11.4), (-7.2, 1.0))
    rows = [['q0,1', '0', '1', 'w1', 'w2', '', ''], ['1', 'a,0', '1', 'w1', 'w2', '', ''], ['1', '0', 'a,1', 'w1', 'w2', '', ''], ['·', '·', '·', '·', '·', '·', '·'], ['0', '1', '1', '0', 'acc,1', '', '']]
    for i, r in enumerate(rows):
        for j, t in enumerate(r):
            fc = 'white'
            if ',' in t: fc = '#ffd8b5' if 'acc' not in t else '#dff3e4'
            elif i == 0 and t.startswith('w'): fc = '#fff3bf'
            elif i == 0 and t: fc = '#d6e6ff'
            ax.add_patch(_Re_c((j * 1.5, -i * 1.05 - 1.05), 1.5, 1.05, fc=fc, ec='#9aa4ae', lw=1)); ax.text(j * 1.5 + .75, -i * 1.05 - .53, t, ha='center', va='center', fontsize=10.5)
    ax.text(5.2, .35, 'מקום על הסרט', ha='center', fontsize=10.5); ax.text(-.5, -2.6, 'זמן', ha='center', va='center', rotation=90, fontsize=10.5); cx_arr(ax, (-.95, -.3), (-.95, -5.0), lw=1.3)
    for x, c, t in ((0.2, '#d6e6ff', 'הקלט x'), (3.4, '#fff3bf', 'העד w (חופשי)'), (7.4, '#ffd8b5', 'מקום הראש')):
        ax.add_patch(_Re_c((x, -6.6), .5, .5, fc=c, ec=INK, lw=.8)); ax.text(x + .65, -6.35, t, fontsize=10, va='center', ha='left')


@cfig('C13-b')
def _():
    ax = cx_ax(6.6, 2.6, (-.3, 11.4), (-.4, 3.8))
    def win(ox, a, b, c, d):
        for k, t in enumerate((a, b, c)): ax.add_patch(_Re_c((ox + k * 1.05, 2.1), 1.05, 1.0, fc='#ffd8b5' if ',' in t else 'white', ec=INK, lw=1.1)); ax.text(ox + k * 1.05 + .52, 2.6, t, ha='center', va='center', fontsize=10.5)
        ax.add_patch(_Re_c((ox + 1.05, .3), 1.05, 1.0, fc='#ffd8b5' if ',' in d else 'white', ec=GOAL, lw=2)); ax.text(ox + 1.57, .8, d, ha='center', va='center', fontsize=10.5)
        cx_arr(ax, (ox + 1.57, 2.05), (ox + 1.57, 1.36), c=GOAL, lw=1.6)
    win(0, 'q0,1', '0', '1', 'a,0'); win(4, '1', 'a,0', '1', '0'); win(8, '0', '1', '1', '1')


@cfig('C13-c')
def _():
    ax = cx_ax(7.0, 2.7, (-.6, 13.0), (-3.6, .9))
    for ox, w, res in ((0, '1', 'acc,1'), (7.4, '0', 'rej,0')):
        R = [['s,1', w], ['1', 'p1,' + w], ['1', res]]
        for i, r in enumerate(R):
            for j, t in enumerate(r):
                fc = '#ffd8b5' if t[0] in 'sp' else ('#dff3e4' if 'acc' in t else ('#ffe3e3' if 'rej' in t else ('#fff3bf' if i == 0 else 'white')))
                ax.add_patch(_Re_c((ox + j * 1.8, -i - 1), 1.8, 1, fc=fc, ec=INK, lw=1.1)); ax.text(ox + j * 1.8 + .9, -i - .5, t, ha='center', va='center', fontsize=12)
            ax.text(ox - .3, -i - .5, str(i), ha='center', va='center', fontsize=10, color='#57606a')
        ax.text(ox + 1.8, .35, f'w = {w}', ha='center', fontsize=11.5)


@cfig('C13-d')
def _():
    ax = cx_ax(7.4, 1.9, (0, 14.2), (0, 2.6))
    it = [('שפה ב-NP', GR), ('מוודא V', GIVEN), ('טבלת חישוב', KEY), ('נוסחת CNF', KEY), ('\u200e3-CNF', GOAL)]
    for k, (t, c) in enumerate(it):
        cx_box(ax, 1.35 + k * 2.85, 1.3, 2.1, 1.0, t, c=c, fs=10.5)
        if k: cx_arr(ax, (1.35 + (k - 1) * 2.85 + 1.1, 1.3), (1.35 + k * 2.85 - 1.1, 1.3), lw=1.6)
