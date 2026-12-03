# Bioinformatics degree, unit 32: RNA structure and non-coding RNA


def _hairpin_av(ax, x, y, n=6, loop=4, c=GIVEN, w=0.34, h=0.3, lc=GOAL):
    for i in range(n):
        yy = y + i * h
        ax.plot([x - w, x + w], [yy, yy], color=c, lw=1.4)
        ax.add_patch(_Ci_av((x - w, yy), 0.07, fc=c, ec=c))
        ax.add_patch(_Ci_av((x + w, yy), 0.07, fc=c, ec=c))
    th = np.linspace(0, np.pi, 40)
    ax.plot(x + w * np.cos(th[::-1]) * 1.0, y + (n - 1) * h + 0.42 * np.sin(th),
            color=lc, lw=1.6)
    for k in range(loop):
        a = np.pi * (k + 0.5) / loop
        ax.add_patch(_Ci_av((x + w * np.cos(np.pi - a), y + (n - 1) * h + 0.42 * np.sin(a)),
                            0.07, fc=lc, ec=lc))
    ax.plot([x - w, x - w], [y - 0.35, y], color=GR, lw=1.2)
    ax.plot([x + w, x + w], [y - 0.35, y], color=GR, lw=1.2)


@fig('I32-a')
def _():
    ax = canvas(6.6, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.2); ax.set_aspect('auto')
    _hairpin_av(ax, 1.6, 0.9, 6, 4)
    note_av(ax, 1.6, 0.35, 'לולאת סיכה', INK, 8.4)
    _hairpin_av(ax, 4.2, 0.9, 3, 4)
    for i in range(3):
        yy = 1.8 + i * 0.3
        ax.plot([4.2 - 0.34, 4.2 + 0.34], [yy, yy], color=GIVEN, lw=1.4)
    ax.add_patch(_Ci_av((4.2 - 0.52, 1.72), 0.08, fc=KEY, ec=KEY))
    ax.add_patch(_Ci_av((4.2 - 0.52, 1.56), 0.08, fc=KEY, ec=KEY))
    note_av(ax, 4.2, 0.35, 'בליטה', INK, 8.4)
    note_av(ax, 8.0, 3.9, 'סימון סוגריים ונקודות', AUX, 9)
    ax.text(8.0, 3.3, 'GGGAAACCC', ha='center', fontsize=11, color=INK, family='monospace')
    ax.text(8.0, 2.85, '(((...)))', ha='center', fontsize=11, color=GIVEN, family='monospace')
    note_av(ax, 8.0, 2.3, 'סוגר תואם = זוג בסיסים', GIVEN, 8.4)
    note_av(ax, 8.0, 1.95, 'נקודה = בסיס חופשי', GR, 8.4)
    note_av(ax, 8.0, 1.35, 'המבנה מקונן, ולכן ניתן לייצוג כך', INK, 8.4)
    note_av(ax, 8.0, 0.95, 'פסאודו-קשר מצטלב — ואינו מיוצג', GOAL, 8.4)


@fig('I32-b')
def _():
    ax = canvas(6.6, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    pairs = [('G – C', GIVEN, 1.6, 'שלושה קשרי מימן'),
             ('A – U', KEY, 5.1, 'שני קשרי מימן'),
             ('G – U', GOAL, 8.6, 'זוג מתנדנד')]
    for lab, c, x, sub in pairs:
        bx_av(ax, x, 2.4, 2.9, 1.1, lab + '\n' + sub, c, 9)
    note_av(ax, 5.5, 1.3, 'הזוג המתנדנד הוא מה שמייחד RNA', GOAL, 8.8)
    note_av(ax, 5.5, 0.85, 'הוא מרחיב מאוד את מרחב הקיפולים האפשריים', INK, 8.4)
    note_av(ax, 5.5, 0.4, 'ובו בזמן מקשה על הניבוי', GR, 8.4)


@fig('I32-c')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 2.8))
    kinds = ['tRNA', 'rRNA', 'miRNA', 'snoRNA', 'lncRNA']
    acc = [96, 95, 88, 80, 22]
    a1.barh(kinds, acc, color=[GIVEN, GIVEN, GIVEN, KEY, GOAL], alpha=0.75)
    a1.set_xlim(0, 100); a1.set_xlabel('איכות הזיהוי המבני (יחסית)', fontsize=8.4)
    a1.tick_params(labelsize=8)
    a1.set_title('לא כל משפחות ה-RNA שוות', fontsize=9)
    a2.axis('off'); a2.set_xlim(0, 10); a2.set_ylim(0, 6)
    a2.text(5, 5.4, 'למה lncRNA קשה', ha='center', fontsize=9, color=INK)
    for i, t in enumerate(['שימור רצף נמוך', 'שפע ביטוי נמוך',
                           'אין מבנה משותף מובהק', 'גבול מטושטש מול רעש שעתוק']):
        a2.text(0.4, 4.3 - i * 0.95, '•  ' + t, fontsize=8.6, color=INK, va='center')
    plt.tight_layout()


@fig('I32-e1')
def _():
    ax = canvas(6.4, 3.2)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.4); ax.set_aspect('auto')
    note_av(ax, 5.5, 4.1, 'שלוש המטריצות של זוקר', AUX, 9)
    bx_av(ax, 2.0, 3.1, 3.2, 0.95, 'V(i,j)\nזוג סגור', GOAL, 8.4)
    bx_av(ax, 5.6, 3.1, 3.2, 0.95, 'W(i,j)\nמינימום כללי', GIVEN, 8.4)
    bx_av(ax, 9.2, 3.1, 3.0, 0.95, 'מטריצות עזר\nללולאה מרובה', KEY, 8.4)
    note_av(ax, 5.5, 2.3, 'הנסיגה ב-V בוחרת את הזול מבין ארבע אפשרויות', INK, 8.6)
    opts = [('לולאת סיכה', GOAL), ('גדיל עם ערמה', GIVEN),
            ('לולאה פנימית', KEY), ('לולאה מרובת ענפים', AUX)]
    for i, (lab, c) in enumerate(opts):
        bx_av(ax, 1.6 + i * 2.6, 1.4, 2.3, 0.75, lab, c, 8.2)
    note_av(ax, 5.5, 0.6, 'ולכן האנרגיה מחושבת לפי סוג הלולאה ולא לכל זוג בנפרד', INK, 8.4)
    note_av(ax, 5.5, 0.2, 'זמן בסדר גודל של n בשלישית', GR, 8.2)


@fig('I32-e2')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 2.9))
    rng = np.random.default_rng(5)
    n = 70
    M = np.zeros((n, n))
    for (i0, j0, k, p) in [(5, 64, 12, 0.95), (22, 45, 9, 0.6), (8, 30, 6, 0.35)]:
        for t in range(k):
            M[i0 + t, j0 - t] = p * (1 - 0.03 * t)
    M += rng.random((n, n)) * 0.04
    a1.imshow(M, cmap='Blues', vmin=0, vmax=1, origin='lower')
    a1.set_title('הסתברות זיווג', fontsize=9)
    a1.set_xlabel('מקום', fontsize=8.4); a1.set_ylabel('מקום', fontsize=8.4)
    a1.tick_params(labelsize=7.5)
    pos = np.arange(n)
    ent = np.clip(0.9 - 0.8 * M.max(axis=1) - 0.8 * M.max(axis=0), 0, None) + 0.05
    a2.fill_between(pos, 0, ent, color=GOAL, alpha=0.5, lw=0)
    a2.set_title('אנטרופיית מיקום', fontsize=9)
    a2.set_xlabel('מקום ברצף', fontsize=8.4)
    a2.set_ylabel('אי-ודאות', fontsize=8.4)
    a2.tick_params(labelsize=7.5)
    a2.annotate('כאן הניבוי אינו בטוח', xy=(50, ent[50]), xytext=(18, 0.78),
                fontsize=8.2, color=GOAL,
                arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=1.0))
    plt.tight_layout()


@fig('I32-y1')
def _():
    ax = canvas(6.4, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    note_av(ax, 2.6, 3.7, 'מין א‏', AUX, 9); note_av(ax, 8.4, 3.7, 'מין ב‏', AUX, 9)
    for x, a, b in [(2.6, 'G', 'C'), (8.4, 'A', 'U')]:
        ax.text(x - 0.9, 2.9, a, ha='center', fontsize=13, color=GIVEN)
        ax.text(x + 0.9, 2.9, b, ha='center', fontsize=13, color=GIVEN)
        ax.plot([x - 0.65, x + 0.65], [2.9, 2.9], color=GR, lw=1.3, ls=':')
    note_av(ax, 5.5, 2.1, 'שני הבסיסים השתנו יחד — והזיווג נשמר', KEY, 9)
    note_av(ax, 5.5, 1.6, 'זו החלפה מתואמת, והראיה החזקה ביותר לקיום הזוג', INK, 8.6)
    note_av(ax, 5.5, 1.0, 'החלפה בצד אחד בלבד הייתה שוברת את הגדיל', GOAL, 8.4)
    note_av(ax, 5.5, 0.5, 'על הרעיון הזה בנוי מודל הקווריאנס', AUX, 8.4)


@fig('I32-y2')
def _():
    ax = canvas(6.6, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    note_av(ax, 2.8, 3.8, 'ללא הליגנד', GIVEN, 9)
    note_av(ax, 8.2, 3.8, 'עם הליגנד', GOAL, 9)
    _hairpin_av(ax, 2.0, 1.3, 4, 4, GIVEN)
    bx_av(ax, 3.9, 1.9, 1.5, 0.7, 'תרגום\nנמשך', AUX, 8.2)
    _hairpin_av(ax, 7.4, 1.3, 6, 4, GOAL, lc=KEY)
    ax.add_patch(_Ci_av((6.75, 2.0), 0.17, fc=KEY, alpha=0.7, ec=KEY))
    note_av(ax, 6.2, 2.4, 'ליגנד', KEY, 8)
    bx_av(ax, 9.3, 1.9, 1.5, 0.7, 'תרגום\nנחסם', GOAL, 8.2)
    note_av(ax, 5.5, 0.55, 'אותו רצף, שני מבנים — והמבנה הוא שמבקר', INK, 8.8)
    note_av(ax, 5.5, 0.15, 'בקרה ללא חלבון כלל', AUX, 8.4)


@fig('I32-y3')
def _():
    ax = canvas(6.6, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    xs = flow_av(ax, [('רצף גנום\nחדש', GIVEN), ('ניבוי גנים\nמקודדים', AUX),
                      ('סריקת Rfam\nב-Infernal', KEY), ('אנוטציית\nRNA לא מקודד', GOAL)],
                 y=2.7, x0=1.4, dx=2.9, w=2.4, h=1.1, fs=8.2)
    note_av(ax, 5.5, 1.6, 'שני המסלולים משלימים: חלבונים דרך הרצף, RNA דרך המבנה', INK, 8.6)
    note_av(ax, 5.5, 1.15, 'ולכן חיפוש BLAST לבדו מפספס את מרבית ה-RNA המתפקד', GOAL, 8.4)
    note_av(ax, 5.5, 0.6, 'הכיסוי אינו אחיד: מצוין ל-tRNA, חלקי מאוד ל-lncRNA', GR, 8.4)
