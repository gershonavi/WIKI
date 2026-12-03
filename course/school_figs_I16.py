# Bioinformatics degree, unit 16: genome assembly
from matplotlib.patches import FancyBboxPatch as _Bx_iG, FancyArrowPatch as _Ar_iG, Rectangle as _R_iG, Circle as _C_iG


def _bx_iG(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_iG((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


def _ar_iG(ax, p, q, c=GR, lw=1.3, ls='-', rad=0.0):
    ax.add_patch(_Ar_iG(p, q, arrowstyle='-|>', mutation_scale=9, color=c, lw=lw,
                        linestyle=ls, shrinkA=8, shrinkB=8,
                        connectionstyle=f'arc3,rad={rad}'))


def _node_iG(ax, x, y, lab, c=GIVEN, r=0.33, fs=7.5):
    ax.add_patch(_C_iG((x, y), r, fc=c, alpha=0.2, ec=c, lw=1.2))
    ax.text(x, y, lab, ha='center', va='center', fontsize=fs, family='monospace', color=INK)


@fig('I16-a')
def _():
    ax = canvas(6.4, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    ax.plot([0.6, 10.4], [2.5, 2.5], color=GR, lw=1.2)
    for x in (2.2, 5.4, 8.2):
        ax.add_patch(_R_iG((x, 2.33), 1.2, 0.34, fc=GOAL, alpha=0.45, ec=GOAL, lw=1.1))
    ax.text(5.5, 2.95, 'גנום עם שלושה עותקי חזרה', ha='center', fontsize=8.5, color=INK)
    for x in (2.4, 5.6, 8.4):
        ax.add_patch(_R_iG((x, 1.6), 0.8, 0.24, fc=GIVEN, alpha=0.6, ec=GIVEN, lw=1.0))
    ax.text(5.5, 1.15, 'קריאה שנופלת בתוך החזרה אינה יודעת לאיזה עותק היא שייכת',
            ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.6, 'ולכן ההרכבה אינה ניתנת להכרעה שם — מעיקרון, לא בגלל האלגוריתם',
            ha='center', fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.15, 'זהו הגורם שמסביר כמעט כל קושי בהרכבת גנומים', ha='center',
            fontsize=8, color=AUX)


@fig('I16-b')
def _():
    ax = canvas(6.6, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.8); ax.set_aspect('auto')
    ax.text(1.6, 3.5, 'הקריאה', ha='center', fontsize=8.5, color=GR)
    ax.text(1.6, 3.0, 'ACGTAC', ha='center', fontsize=11, family='monospace', color=INK)
    ax.text(1.6, 2.3, 'k = 4', ha='center', fontsize=8.5, color=GOAL)
    kmers = ['ACGT', 'CGTA', 'GTAC']
    for i, km in enumerate(kmers):
        ax.text(1.6, 1.7 - i * 0.45, km, ha='center', fontsize=10, family='monospace', color=GIVEN)
    nodes = ['ACG', 'CGT', 'GTA', 'TAC']
    for i, n in enumerate(nodes):
        _node_iG(ax, 4.3 + i * 1.9, 2.3, n)
        if i:
            _ar_iG(ax, (4.3 + (i - 1) * 1.9, 2.3), (4.3 + i * 1.9, 2.3), GOAL, 1.4)
    ax.text(7.2, 3.3, 'צמתים: (k−1)-merים   |   קשתות: k-merים', ha='center',
            fontsize=8.5, color=INK)
    ax.text(7.2, 1.3, 'ההרכבה = מסלול שעובר בכל קשת פעם אחת (מסלול אוילר)',
            ha='center', fontsize=8.5, color=GOAL)
    ax.text(7.2, 0.75, 'ואותו אפשר למצוא בזמן לינארי', ha='center', fontsize=8, color=AUX)
    ax.text(5.5, 0.25, 'המחיר: זהות הקריאה נמחקת — לא יודעים אילו k-merים באו יחד',
            ha='center', fontsize=8, color=GR)


@fig('I16-c')
def _():
    ax = canvas(6.6, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    _node_iG(ax, 1.0, 2.4, '', GIVEN, 0.22)
    _node_iG(ax, 2.2, 2.4, '', GIVEN, 0.22)
    _node_iG(ax, 2.9, 3.0, '', GOAL, 0.2)
    ax.plot([1.0, 2.2], [2.4, 2.4], color=GR, lw=1.3)
    ax.plot([2.2, 2.9], [2.4, 3.0], color=GOAL, lw=1.3)
    ax.text(1.9, 1.75, 'קצה מבוי סתום', ha='center', fontsize=8, color=GOAL)
    ax.text(1.9, 1.3, 'שגיאת ריצוף בקצה קריאה', ha='center', fontsize=7.5, color=GR)
    for dx in (0, 1.2):
        _node_iG(ax, 4.6 + dx, 2.4, '', GIVEN, 0.22)
    ax.plot([4.6, 5.2, 5.8], [2.4, 2.9, 2.4], color=KEY, lw=1.3)
    ax.plot([4.6, 5.2, 5.8], [2.4, 1.9, 2.4], color=KEY, lw=1.3)
    ax.text(5.2, 1.4, 'בועה', ha='center', fontsize=8, color=KEY)
    ax.text(5.2, 0.98, 'שגיאה או אתר הטרוזיגוטי —\nמכריעים לפי עומק', ha='center',
            fontsize=7.5, color=GR)
    _node_iG(ax, 8.4, 2.4, '', GIVEN, 0.22)
    for dy in (0.7, 0, -0.7):
        ax.plot([8.4, 9.6], [2.4, 2.4 + dy], color=GOAL, lw=1.3)
        _node_iG(ax, 9.6, 2.4 + dy, '', GOAL, 0.18)
    ax.text(9.0, 1.4, 'צומת מסועף', ha='center', fontsize=8, color=GOAL)
    ax.text(9.0, 0.98, 'חזרה — כאן הגרף\nאינו מכריע', ha='center', fontsize=7.5, color=GR)
    ax.text(5.5, 0.3, 'שלושת המבנים שמופיעים בכל גרף דה ברוין אמיתי', ha='center',
            fontsize=8.5, color=INK)


@fig('I16-e1')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    lens = [400, 300, 200, 60, 40]
    cum = np.cumsum(lens)
    ax.bar(range(len(lens)), lens, color=[KEY if i < 2 else GIVEN for i in range(len(lens))],
           alpha=0.8)
    ax2 = ax.twinx()
    ax2.plot(range(len(lens)), cum, 'o-', color=GOAL, lw=1.8)
    ax2.axhline(500, color=GR, ls='--', lw=1.2)
    ax2.text(2.6, 530, 'מחצית ההרכבה', fontsize=8, color=GR)
    ax2.set_ylabel('סכום מצטבר', fontsize=9, color=GOAL)
    ax.set_xticks(range(len(lens)))
    ax.set_xticklabels([str(v) for v in lens], fontsize=8.5)
    ax.set_xlabel('אורכי הקונטיגים, מהארוך לקצר', fontsize=9)
    ax.set_ylabel('אורך', fontsize=9)
    ax.tick_params(labelsize=8); ax2.tick_params(labelsize=8)
    ax.set_title('N50 = 300: בו הסכום המצטבר חצה את המחצית', fontsize=9)


@fig('I16-e2')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    k = np.array([21, 31, 41, 55, 77, 99])
    conn = np.array([0.98, 0.95, 0.9, 0.8, 0.6, 0.35])
    simple = np.array([0.3, 0.45, 0.6, 0.75, 0.88, 0.95])
    ax.plot(k, conn, 'o-', color=GIVEN, lw=2, label='קישוריות הגרף')
    ax.plot(k, simple, 's-', color=GOAL, lw=2, label='פשטות הגרף (פריסת חזרות)')
    ax.set_xlabel('ערך k', fontsize=9); ax.set_ylabel('יחסי', fontsize=9)
    ax.legend(fontsize=8); ax.grid(alpha=0.25); ax.tick_params(labelsize=8)


@fig('I16-y1')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.08, 1)
    ax.text(0.28, 0.93, 'גרף חפיפה (OLC)', ha='center', fontsize=9, color=KEY)
    ax.text(0.75, 0.93, 'גרף דה ברוין', ha='center', fontsize=9, color=GIVEN)
    L = ['צומת לכל קריאה', 'שומר זהות קריאה', 'מסלול המילטון — קשה',
         'מתאים לקריאות ארוכות ומעטות']
    R = ['צומת לכל k-mer', 'מוחק זהות קריאה', 'מסלול אוילר — לינארי',
         'מתאים למיליארדי קריאות קצרות']
    for i, (a, b) in enumerate(zip(L, R)):
        y = 0.74 - i * 0.18
        ax.text(0.28, y, a, ha='center', fontsize=8.5, color=INK)
        ax.text(0.75, y, b, ha='center', fontsize=8.5, color=INK)
    ax.text(0.5, -0.04, 'הבחירה נקבעת לפי הנתונים, לא לפי אופנה', ha='center',
            fontsize=8, color=GOAL)


@fig('I16-y2')
def _():
    ax = canvas(6.4, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    xs = [(1.0, 2.2), (4.2, 1.6), (7.0, 2.6)]
    for x, w in xs:
        ax.add_patch(_R_iG((x, 2.3), w, 0.34, fc=GIVEN, alpha=0.45, ec=GIVEN, lw=1.1))
    for (x1, w1), (x2, _) in zip(xs[:-1], xs[1:]):
        ax.plot([x1 + w1, x2], [2.47, 2.47], color=GR, lw=1.2, ls=':')
        ax.text((x1 + w1 + x2) / 2, 2.78, 'NNN', ha='center', fontsize=8,
                family='monospace', color=GOAL)
    ax.text(5.5, 1.7, 'קונטיגים שסודרו וכוונו — והפערים מסומנים ב-N', ha='center',
            fontsize=8.5, color=INK)
    ax.text(5.5, 1.15, 'הסדר נקבע מקריאות זוגיות, קריאות ארוכות או Hi-C', ha='center',
            fontsize=8.5, color=AUX)
    ax.text(5.5, 0.55, 'מספר ה-N הוא אומדן לאורך הפער — לא מדידה', ha='center',
            fontsize=8, color=GOAL)


@fig('I16-y3')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.06, 1)
    rows = [('N50 / NG50', 'רציפות', 'אפשר לנפח בהשמטת קצרים', GIVEN),
            ('BUSCO', 'שלמות', 'גנים שמורים שנמצאו שלמים', AUX),
            ('QV (Merqury)', 'דיוק לבסיס', 'מ-k-merים בקריאות הגולמיות', KEY),
            ('שגיאות מיזוג', 'נכונות', 'מיזוג שגוי מעלה את N50', GOAL)]
    ax.text(0.5, 0.95, 'ארבעה מדדים — ואף אחד לא מספיק לבדו', ha='center',
            fontsize=9.5, color=INK)
    for i, (n, w, note, c) in enumerate(rows):
        y = 0.75 - i * 0.2
        ax.text(0.04, y, n, fontsize=8.5, color=c, va='center',
                **({'family': 'monospace'} if n.isascii() else {}))
        ax.text(0.32, y, w, fontsize=8.5, color=INK, va='center')
        ax.text(0.5, y, note, fontsize=8.5, color=GR, va='center')
