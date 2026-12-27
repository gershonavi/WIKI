# P vs NP course, background 4: discrete probability
from math import comb as _comb_r4


@cfig('CR04-a')
def _():
    f, ax = plt.subplots(figsize=(6.4, 3.1))
    k = np.arange(0, 101); p = np.array([_comb_r4(100, int(i)) / 2 ** 100 for i in k])
    ax.bar(k, p, color=[GOAL if i >= 65 else GIVEN for i in k], width=.85)
    ax.set_xlim(25, 80); ax.set_xlabel('מספר ההצלחות ב-100 הטלות', fontsize=10); ax.set_ylabel('הסתברות', fontsize=10); ax.tick_params(labelsize=9)
    ax.annotate('0.0018', xy=(66.5, .0015), xytext=(69, .02), fontsize=11, color=GOAL, arrowprops=dict(arrowstyle='->', color=GOAL))


@cfig('CR04-b')
def _():
    f, ax = plt.subplots(figsize=(6.2, 3.2))
    a = np.arange(1, 41); t = 100
    ex = [sum(_comb_r4(t, j) for j in range(50 + int(i), 101)) / 2 ** 100 for i in a]
    ax.semilogy(50 + a, 50 / (50 + a), color=GR, lw=2, label='מרקוב'); ax.semilogy(50 + a, np.minimum(1, 25 / a ** 2.0), color=KEY, lw=2, label="צ'בישב"); ax.semilogy(50 + a, np.exp(-2 * a ** 2 / t), color=GIVEN, lw=2, label="צ'רנוף"); ax.semilogy(50 + a, ex, color=GOAL, lw=2, ls='--', label='הערך המדויק')
    ax.set_ylim(1e-17, 3); ax.set_xlabel('k', fontsize=10); ax.set_ylabel('הסתברות ללפחות k הצלחות', fontsize=10); ax.legend(frameon=False, fontsize=10, loc='lower left'); ax.tick_params(labelsize=9)


@cfig('CR04-c')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.1))
    t = np.arange(1, 302, 10); err = [sum(_comb_r4(int(T), k) * (1 / 3) ** k * (2 / 3) ** (int(T) - k) for k in range(int(T) // 2 + 1, int(T) + 1)) for T in t]
    ax.semilogy(t, err, 'o-', color=GOAL, ms=4, label='שגיאת הרוב (מדויק)'); ax.semilogy(t, np.exp(-t / 18), color=GIVEN, lw=2, label="חסם צ'רנוף")
    ax.set_xlabel('מספר החזרות', fontsize=10); ax.set_ylabel('הסתברות לטעות', fontsize=10); ax.legend(frameon=False, fontsize=10); ax.tick_params(labelsize=9)


@cfig('CR04-d')
def _():
    ax = cx_ax(6.8, 2.9, (-.4, 11.2), (-1.2, 3.8), eq=True)
    p = {'a': (0, 3), 'b': (2.2, 3.2), 'c': (3.4, 1.4), 'd': (1.7, 0), 'e': (-.1, 1.1)}
    E = [('a', 'b'), ('b', 'c'), ('c', 'd'), ('d', 'e'), ('e', 'a'), ('a', 'c'), ('b', 'd')]
    S = {'a': 0, 'b': 1, 'c': 1, 'd': 0, 'e': 1}
    cx_graph(ax, p, E, r=.28, fs=11)
    q = {k: ((6.6 if S[k] == 0 else 10.2), y) for k, y in zip('adbce', (2.6, .6, 3.2, 1.6, 0))}
    cx_graph(ax, q, E, cols={k: '#d6e6ff' if S[k] == 0 else '#ffd8b5' for k in q}, ec={e: GOAL for e in E if S[e[0]] != S[e[1]]}, r=.28, fs=11)
    cx_arr(ax, (4.3, 1.6), (5.6, 1.6), c=GIVEN, lw=2)
