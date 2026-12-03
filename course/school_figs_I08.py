# Bioinformatics degree, unit 8: scoring matrices
from matplotlib.patches import FancyBboxPatch as _Bx_i8, Rectangle as _R_i8


def _bx_i8(ax, x, y, w, h, label, c=GIVEN, fs=8.5):
    ax.add_patch(_Bx_i8((x - w / 2, y - h / 2), w, h, boxstyle='round,pad=0.05',
                        fc=c, alpha=0.16, ec=c, lw=1.3))
    ax.text(x, y, label, ha='center', va='center', fontsize=fs, color=INK)


_B62_AA = list('ARNDCQEGHILKMFPSTWYV')
_B62 = [
 [4,-1,-2,-2,0,-1,-1,0,-2,-1,-1,-1,-1,-2,-1,1,0,-3,-2,0],
 [-1,5,0,-2,-3,1,0,-2,0,-3,-2,2,-1,-3,-2,-1,-1,-3,-2,-3],
 [-2,0,6,1,-3,0,0,0,1,-3,-3,0,-2,-3,-2,1,0,-4,-2,-3],
 [-2,-2,1,6,-3,0,2,-1,-1,-3,-4,-1,-3,-3,-1,0,-1,-4,-3,-3],
 [0,-3,-3,-3,9,-3,-4,-3,-3,-1,-1,-3,-1,-2,-3,-1,-1,-2,-2,-1],
 [-1,1,0,0,-3,5,2,-2,0,-3,-2,1,0,-3,-1,0,-1,-2,-1,-2],
 [-1,0,0,2,-4,2,5,-2,0,-3,-3,1,-2,-3,-1,0,-1,-3,-2,-2],
 [0,-2,0,-1,-3,-2,-2,6,-2,-4,-4,-2,-3,-3,-2,0,-2,-2,-3,-3],
 [-2,0,1,-1,-3,0,0,-2,8,-3,-3,-1,-2,-1,-2,-1,-2,-2,2,-3],
 [-1,-3,-3,-3,-1,-3,-3,-4,-3,4,2,-3,1,0,-3,-2,-1,-3,-1,3],
 [-1,-2,-3,-4,-1,-2,-3,-4,-3,2,4,-2,2,0,-3,-2,-1,-2,-1,1],
 [-1,2,0,-1,-3,1,1,-2,-1,-3,-2,5,-1,-3,-1,0,-1,-3,-2,-2],
 [-1,-1,-2,-3,-1,0,-2,-3,-2,1,2,-1,5,0,-2,-1,-1,-1,-1,1],
 [-2,-3,-3,-3,-2,-3,-3,-3,-1,0,0,-3,0,6,-4,-2,-2,1,3,-1],
 [-1,-2,-2,-1,-3,-1,-1,-2,-2,-3,-3,-1,-2,-4,7,-1,-1,-4,-3,-2],
 [1,-1,1,0,-1,0,0,0,-1,-2,-2,0,-1,-2,-1,4,1,-3,-2,-2],
 [0,-1,0,-1,-1,-1,-1,-2,-2,-1,-1,-1,-1,-2,-1,1,5,-2,-2,0],
 [-3,-3,-4,-4,-2,-2,-3,-2,-2,-3,-2,-3,-1,1,-4,-3,-2,11,2,-3],
 [-2,-2,-2,-3,-2,-1,-2,-3,2,-1,-1,-2,-1,3,-3,-2,-2,2,7,-1],
 [0,-3,-3,-3,-1,-2,-2,-3,-3,3,1,-2,1,-1,-2,-2,0,-3,-1,4]]


@fig('I08-a')
def _():
    ax = canvas(6.4, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.8); ax.set_aspect('auto')
    _bx_i8(ax, 2.6, 3.0, 4.2, 0.9, 'כמה פעמים הזוג נצפה\nביישורים אמיתיים', GIVEN, 8)
    _bx_i8(ax, 8.4, 3.0, 4.2, 0.9, 'כמה פעמים היה צפוי\nאילו היה מקרי', GR, 8)
    ax.text(5.5, 1.95, 'ציון = לוג של היחס ביניהם', ha='center', fontsize=10, color=GOAL)
    ax.text(5.5, 1.3, 'חיובי: הזוג נפוץ בין הומולוגים יותר מבמקרה', ha='center', fontsize=8.5, color=AUX)
    ax.text(5.5, 0.8, 'שלילי: הזוג נדיר יותר מבמקרה', ha='center', fontsize=8.5, color=GOAL)
    ax.text(5.5, 0.25, 'ומכיוון שאלה לוגריתמים — סכום הציונים שקול למכפלת ההסתברויות',
            ha='center', fontsize=8, color=INK)


@fig('I08-b')
def _():
    f, ax = plt.subplots(figsize=(5.6, 5.0))
    M = np.array(_B62, float)
    im = ax.imshow(M, cmap='RdBu', vmin=-6, vmax=6)
    ax.set_xticks(range(20)); ax.set_xticklabels(_B62_AA, fontsize=7.5)
    ax.set_yticks(range(20)); ax.set_yticklabels(_B62_AA, fontsize=7.5)
    for i in range(20):
        for j in range(20):
            ax.text(j, i, str(int(M[i, j])), ha='center', va='center', fontsize=5.4,
                    color='white' if abs(M[i, j]) >= 4 else INK)
    ax.set_title('BLOSUM62', fontsize=10)
    f.colorbar(im, ax=ax, fraction=0.04, pad=0.02).ax.tick_params(labelsize=7)


@fig('I08-c')
def _():
    f, ax = plt.subplots(figsize=(5.6, 2.6))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(0, 1)
    ax.annotate('', xy=(0.95, 0.68), xytext=(0.05, 0.68),
                arrowprops=dict(arrowstyle='->', color=GR, lw=1.6))
    ax.text(0.5, 0.82, 'מרחק אבולוציוני', ha='center', fontsize=9, color=INK)
    ax.text(0.08, 0.6, 'קרוב', fontsize=8.5, color=GR)
    ax.text(0.88, 0.6, 'רחוק', fontsize=8.5, color=GR)
    for x, lab in [(0.14, 'BLOSUM80'), (0.5, 'BLOSUM62'), (0.86, 'BLOSUM45')]:
        ax.text(x, 0.45, lab, ha='center', fontsize=9, color=GIVEN)
    for x, lab in [(0.14, 'PAM30'), (0.5, 'PAM120'), (0.86, 'PAM250')]:
        ax.text(x, 0.25, lab, ha='center', fontsize=9, color=GOAL)
    ax.text(0.5, 0.06, 'ב-BLOSUM מספר גבוה = רצפים קרובים; ב-PAM הפוך',
            ha='center', fontsize=8.5, color=KEY)


@fig('I08-e1')
def _():
    ax = canvas(6.2, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    pairs = [('L', 'I', 2, AUX), ('L', 'D', -4, GOAL), ('W', 'W', 11, AUX), ('A', 'A', 4, AUX)]
    ax.text(5.5, 3.3, 'ציוני BLOSUM62 לדוגמה', ha='center', fontsize=9.5, color=INK)
    for i, (a, b, s, c) in enumerate(pairs):
        x = 1.6 + i * 2.6
        ax.text(x, 2.5, f'{a} ↔ {b}', ha='center', fontsize=11, family='monospace', color=INK)
        ax.add_patch(_R_i8((x - 0.5, 1.75), 1.0, 0.5, fc=c, alpha=0.25, ec=c, lw=1.1))
        ax.text(x, 2.0, f'{s:+d}', ha='center', va='center', fontsize=11, color=INK)
    ax.text(5.5, 1.1, 'שתי הידרופוביות דומות — חיובי; טעונה מול הידרופובית — שלילי מאוד',
            ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 0.55, 'ושיירים נדירים ושמורים כמו טריפטופן מקבלים ציון אלכסון גבוה במיוחד',
            ha='center', fontsize=8, color=GOAL)


@fig('I08-e2')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    ident = np.linspace(10, 95, 100)
    for name, peak, c in (('BLOSUM80', 80, GIVEN), ('BLOSUM62', 60, KEY), ('BLOSUM45', 35, GOAL)):
        sens = np.exp(-((ident - peak) / 22.0) ** 2)
        ax.plot(ident, sens, color=c, lw=2, label=name)
    ax.set_xlabel('אחוז זהות בין הרצפים', fontsize=9)
    ax.set_ylabel('רגישות יחסית', fontsize=9)
    ax.legend(fontsize=8); ax.grid(alpha=0.25); ax.tick_params(labelsize=8)
    ax.set_yticks([])


@fig('I08-y1')
def _():
    ax = canvas(6.2, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.2); ax.set_aspect('auto')
    groups = [('הידרופוביות', 'I L V M F', AUX, 3.4),
              ('טעונות שלילית', 'D E', GOAL, 2.6),
              ('טעונות חיובית', 'K R H', GOAL, 1.8),
              ('קטנות', 'G A S', GIVEN, 1.0),
              ('מיוחדות', 'C P W', KEY, 0.3)]
    for name, aas, c, y in groups:
        ax.text(3.2, y, name, ha='right', fontsize=8.5, color=INK)
        ax.text(3.6, y, aas, fontsize=11, family='monospace', color=c)
        ax.add_patch(_R_i8((3.45, y - 0.22), 2.4, 0.44, fc=c, alpha=0.12, ec=c, lw=0.9))
    ax.text(8.6, 2.1, 'החלפה בתוך קבוצה\nמקבלת ציון גבוה;\nבין קבוצות — נמוך',
            ha='center', fontsize=8.5, color=INK)
    ax.text(5.5, 3.95, 'תכונות כימיות וקבוצות החלפה', ha='center', fontsize=9.5, color=INK)


@fig('I08-y2')
def _():
    f, ax = plt.subplots(figsize=(5.4, 2.7))
    pam = np.linspace(0, 300, 200)
    obs = 0.75 * (1 - np.exp(-pam / 100.0 * 1.33))
    ax.plot(pam, 100 * (1 - obs), color=GIVEN, lw=2)
    ax.axhline(25, color=GR, ls='--', lw=1.2)
    ax.text(200, 27, 'רצף אקראי: כ-25% זהות', fontsize=8, color=GR)
    ax.set_xlabel('מרחק PAM', fontsize=9); ax.set_ylabel('אחוז זהות נצפה', fontsize=9)
    ax.grid(alpha=0.25); ax.tick_params(labelsize=8); ax.set_ylim(0, 100)
    ax.annotate('100 PAM ≈ 50% זהות', xy=(100, 50), xytext=(130, 70),
                arrowprops=dict(arrowstyle='->', color=GOAL, lw=1.2), fontsize=8, color=GOAL)


@fig('I08-y3')
def _():
    ax = canvas(6.4, 2.6)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.4); ax.set_aspect('auto')
    ax.text(2.8, 3.1, 'השוואה ברמת DNA', ha='center', fontsize=9, color=GOAL)
    ax.text(8.2, 3.1, 'השוואה ברמת החלבון', ha='center', fontsize=9, color=AUX)
    for i, s in enumerate(['4 אותיות — 25% זהות במקרה', 'החלפות שקטות מוסיפות רעש',
                           'מאבד אות כבר ב-80 מיליון שנה']):
        ax.text(2.8, 2.4 - i * 0.55, s, ha='center', fontsize=8, color=INK)
    for i, s in enumerate(['20 אותיות — 5% זהות במקרה', 'בסיס שלישי אינו משפיע',
                           'שומר אות מאות מיליוני שנים']):
        ax.text(8.2, 2.4 - i * 0.55, s, ha='center', fontsize=8, color=INK)
    ax.text(5.5, 0.35, 'ברצף מקודד — תמיד להשוות ברמת החלבון', ha='center', fontsize=8.5, color=GOAL)


@fig('I08-y4')
def _():
    f, ax = plt.subplots(figsize=(5.8, 2.7))
    ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(-0.06, 1)
    rows = [('JC69', 'כל ההחלפות שוות', 'פשוט; מוטה', GR),
            ('K80', 'טרנזיציה מול טרנסוורסיה', 'תיקון חשוב', GIVEN),
            ('HKY85', 'ועוד שכיחויות בסיס', 'מציאותי יותר', KEY),
            ('GTR', 'שישה קצבים חופשיים', 'התקן בפילוגנטיקה', AUX),
            ('+Γ  +I', 'שונות בין אתרים', 'התיקון המשמעותי ביותר', GOAL)]
    ax.text(0.5, 0.94, 'מודלי החלפה, מהפשוט למורכב', ha='center', fontsize=9.5, color=INK)
    for i, (n, w, note, c) in enumerate(rows):
        y = 0.75 - i * 0.165
        ax.text(0.05, y, n, fontsize=9, family='monospace', color=c, va='center')
        ax.text(0.28, y, w, fontsize=8.5, color=INK, va='center')
        ax.text(0.66, y, note, fontsize=8.5, color=GR, va='center')
