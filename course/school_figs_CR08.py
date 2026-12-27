# P vs NP course, background 8: signs, parity and correlation


@cfig('CR08-a')
def _():
    ax = cx_ax(5.6, 3.0, (0, 8.4), (-4.2, .2)); P = ['00', '01', '10', '11']
    rows = [['$y$ \\ $z$'] + P + ['']]; cols = {}
    for i, y in enumerate(P):
        s = [(-1) ** sum(int(a) * int(b) for a, b in zip(y, z)) for z in P]; rows.append([y] + ['+1' if v > 0 else '-1' for v in s] + [str(sum(s) // 4)])
        for j, v in enumerate(s): cols[i + 1, j + 1] = '#d6e6ff' if v > 0 else '#ffd7d9'
        cols[i + 1, 5] = '#d7f5dd' if i == 0 else '#eef2f6'
    rows[0][0] = '$y,\\ z$'; rows[0][5] = 'E'
    cx_table(ax, rows, w=1.4, h=.8, cols=cols, fs=12.5)


@cfig('CR08-b')
def _():
    ax = cx_ax(7.4, 3.0, (-.4, 14.4), (-.5, 5.2))
    cx_box(ax, 1.4, 3.9, 2.4, .9, r'$y\;\oplus\;\;r$', c=GIVEN, fs=14); cx_box(ax, 1.4, 2.5, 2.4, .9, r'$z\;\oplus\;\;s$', c=GIVEN, fs=14)
    cx_box(ax, 5.6, 3.2, 2.8, 1.8, 'מנחש', c=KEY, fs=12); cx_arr(ax, (2.7, 3.9), (4.1, 3.5), lw=1.5); cx_arr(ax, (2.7, 2.5), (4.1, 2.9), lw=1.5)
    cx_box(ax, 4.0, .5, 7.4, .95, r'$B(r,z)\;\oplus\;\;B(y,s)\;\oplus\;\;B(r,s)$', c=AUX, fs=14)
    cx_box(ax, 9.4, 2.4, .95, .95, r'$\oplus$', c=INK, fs=15, a=.08); cx_arr(ax, (7.1, 3.2), (8.8, 2.6), lw=1.5); cx_arr(ax, (7.8, .9), (8.85, 1.95), lw=1.5)
    cx_arr(ax, (9.95, 2.4), (11.1, 2.4), lw=1.7); ax.text(12.7, 2.4, r'$\rho\cdot\chi(B(y,z))$', fontsize=14, ha='center', va='center'); ax.text(12.7, 1.6, 'בממוצע על המסכות', fontsize=9.5, ha='center', color='#57606a')
