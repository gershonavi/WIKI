# P vs NP course, unit 36c: one stage and the halving of note 000139


@cfig('C36c-a')
def _():
    import itertools as it
    f, ax = plt.subplots(figsize=(5.8, 2.9))
    def Pj(j, z): return z if j == 0 else math.comb(2 * j - 1, j) * (2 * z - 1) * (z - z * z) ** j
    q = list(range(1, 7)); z = .97
    a = [1 - z ** k for k in q]; b = [1 - sum(math.prod(Pj(j, z) for j in js) for js in it.product(range(k), repeat=k) if sum(js) < k) for k in q]
    ax.semilogy(q, a, 'o-', color=GOAL, lw=2, ms=5, label='מכפלה פשוטה'); ax.semilogy(q, b, 's-', color=GIVEN, lw=2, ms=5, label='הפולינום החסין')
    ax.set_xlabel('מספר הקירובים q', fontsize=10); ax.set_ylabel('השגיאה', fontsize=10); ax.legend(frameon=False, fontsize=10, loc='lower left'); ax.tick_params(labelsize=9)


@cfig('C36c-b')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.0)); J = np.arange(0, 41); lp = math.log2(129) + 6 + 2 * J
    ax.plot(J, -J, color=AUX, lw=1.8, ls='--', label='הקיבולת אחרי השלבים'); ax.plot(J, .1 * lp - J, color=GIVEN, lw=2.4, label='עם חיפושים זולים'); ax.plot(J, lp - J, color=GOAL, lw=2.2, label='עם מיון')
    ax.axhline(-1, color=GR, lw=1, ls=':'); ax.set_xlabel('מספר השלבים J', fontsize=10); ax.set_ylabel('לוג הגודל היחסי', fontsize=10); ax.legend(frameon=False, fontsize=9.5, loc='upper left', bbox_to_anchor=(1, 1)); ax.tick_params(labelsize=9)
