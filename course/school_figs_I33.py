# Bioinformatics degree, unit 33: structural bioinformatics


@fig('I33-a')
def _():
    f, ax = plt.subplots(figsize=(6.4, 2.9))
    ax.axis('off'); ax.set_xlim(0, 10); ax.set_ylim(0, 6)
    cols = ['גביש', 'תמיסה', 'הקפאה']
    rows = [('גודל החלבון', 'כל גודל', 'קטן בלבד', 'גדול דווקא'),
            ('רזולוציה', 'גבוהה מאוד', 'בינונית', 'גבוהה'),
            ('תנועה', 'כמעט לא', 'כן', 'מצבים אחדים'),
            ('המכשול', 'גיבוש', 'גודל', 'הומוגניות')]
    xs = [4.3, 6.3, 8.3]
    ax.text(1.9, 5.4, 'שיטה', fontsize=9, color=INK, ha='center')
    for x, c, name in zip(xs, [GIVEN, KEY, AUX],
                          ['קריסטלוגרפיה', 'תהודה גרעינית', 'קריו-EM']):
        ax.text(x, 5.4, name, fontsize=8.6, color=c, ha='center')
        ax.text(x, 5.0, c if False else '', fontsize=8)
    for i, r in enumerate(rows):
        yy = 4.3 - i * 0.95
        ax.text(1.9, yy, r[0], fontsize=8.5, color=INK, ha='center')
        for x, v, c in zip(xs, r[1:], [GIVEN, KEY, AUX]):
            ax.text(x, yy, v, fontsize=8.3, color=c, ha='center')
        ax.plot([0.4, 9.4], [yy + 0.47, yy + 0.47], color=GR, lw=0.6)
    ax.plot([0.4, 9.4], [0.5, 0.5], color=GR, lw=0.6)
    plt.tight_layout()


@fig('I33-b')
def _():
    f, ax = plt.subplots(figsize=(4.6, 4.0))
    rng = np.random.default_rng(4)
    hel = rng.multivariate_normal([-63, -43], [[90, 30], [30, 110]], 420)
    sht = rng.multivariate_normal([-120, 133], [[260, -60], [-60, 230]], 300)
    lft = rng.multivariate_normal([57, 42], [[70, 10], [10, 90]], 40)
    out = rng.uniform(-180, 180, (8, 2))
    ax.scatter(hel[:, 0], hel[:, 1], s=7, color=GIVEN, alpha=0.6)
    ax.scatter(sht[:, 0], sht[:, 1], s=7, color=KEY, alpha=0.6)
    ax.scatter(lft[:, 0], lft[:, 1], s=7, color=AUX, alpha=0.6)
    ax.scatter(out[:, 0], out[:, 1], s=26, color=GOAL, marker='x')
    ax.set_xlim(-180, 180); ax.set_ylim(-180, 180)
    ax.axhline(0, color=GR, lw=0.6); ax.axvline(0, color=GR, lw=0.6)
    ax.set_xticks([-180, -90, 0, 90, 180]); ax.set_yticks([-180, -90, 0, 90, 180])
    ax.tick_params(labelsize=8)
    ax.set_xlabel(r'$\phi$', fontsize=11); ax.set_ylabel(r'$\psi$', fontsize=11)
    ax.text(-170, 165, 'יריעה', fontsize=8.6, color=KEY)
    ax.text(-170, -35, 'סליל ימני', fontsize=8.6, color=GIVEN)
    ax.text(30, 30, 'סליל שמאלי', fontsize=8.6, color=AUX)
    ax.text(30, -165, 'חריגות', fontsize=8.6, color=GOAL)
    plt.tight_layout()


@fig('I33-c')
def _():
    ax = canvas(6.2, 3.2)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.4); ax.set_aspect('auto')
    lv = [('מחלקה', 'כולו סליל, כולו יריעה, מעורב', GR, 3.8),
          ('קיפול', 'אותה טופולוגיה — לא בהכרח מקור משותף', KEY, 2.9),
          ('על-משפחה', 'מקור משותף סביר, זהות רצף נמוכה', GOAL, 2.0),
          ('משפחה', 'קרבה ברורה ברצף', GIVEN, 1.1)]
    for name, sub, c, y in lv:
        bx_av(ax, 2.0, y, 3.0, 0.75, name, c, 9)
        note_av(ax, 3.8, y, sub, INK, 8.3, 'left')
    for y in (3.35, 2.45, 1.55):
        ar_av(ax, 2.0, y + 0.03, 2.0, y - 0.03, GR, 1.1)
    note_av(ax, 5.5, 0.45, 'יחידת הניתוח היא תחום, לא חלבון שלם', AUX, 8.8)


@fig('I33-e1')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 2.9))
    rng = np.random.default_rng(9)
    n = 60
    t = np.linspace(0, 4 * np.pi, n)
    A = np.c_[np.cos(t), np.sin(t) + t * 0.12]
    B = A + rng.normal(0, 0.06, A.shape)
    B[-8:] += np.c_[np.linspace(0, 1.6, 8), np.linspace(0, 1.2, 8)]
    a1.plot(A[:, 0], A[:, 1], color=GIVEN, lw=2.0, label='מבנה א‏')
    a1.plot(B[:, 0], B[:, 1], color=GOAL, lw=2.0, label='מבנה ב‏')
    a1.axis('off'); a1.legend(fontsize=8, frameon=False, loc='upper left')
    a1.set_title('זנב גמיש אחד', fontsize=9)
    d = np.linalg.norm(A - B, axis=1)
    a2.bar(np.arange(n), d, color=[GOAL if x > 0.5 else GIVEN for x in d], width=1.0)
    a2.axhline(np.sqrt((d ** 2).mean()), color=KEY, lw=1.4, ls='--')
    a2.text(2, np.sqrt((d ** 2).mean()) + 0.08, 'שורש ממוצע הריבועים', fontsize=8.2, color=KEY)
    a2.set_xlabel('שארית', fontsize=8.5); a2.set_ylabel('מרחק', fontsize=8.5)
    a2.tick_params(labelsize=8)
    a2.set_title('שמונה שאריות מושכות את המדד', fontsize=9)
    plt.tight_layout()


@fig('I33-e2')
def _():
    ax = canvas(6.6, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    xs = flow_av(ax, [('מבנה\nתלת-ממדי', GIVEN), ('אלפבית\nמבני', KEY),
                      ('יישור רצפים\nמהיר', AUX), ('התאמות\nמבניות', GOAL)],
                 y=2.4, x0=1.4, dx=2.9, w=2.3, h=1.0, fs=8.2)
    note_av(ax, 5.5, 1.35, 'במקום להשוות קואורדינטות — להשוות מחרוזות', INK, 8.8)
    note_av(ax, 5.5, 0.9, 'וכך לסרוק מאות מיליוני מבנים מנובאים', AUX, 8.4)
    note_av(ax, 5.5, 0.4, 'המחיר: רזולוציה גסה יותר מיישור מבני מלא', GOAL, 8.4)


@fig('I33-y1')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    ax.axis('off'); ax.set_xlim(0, 11); ax.set_ylim(0, 4.0)
    for x, lab, c, sub in [(1.9, 'שני היברידים', GIVEN, 'זוגות ישירים'),
                           (4.6, 'משיכה וספקטרומטר', KEY, 'מתחם שלם'),
                           (7.3, 'קישור צולב', AUX, 'אילוצי מרחק'),
                           (10.0, 'קריו-EM', GOAL, 'מבנה ישיר')]:
        bx_av(ax, x, 2.8, 2.3, 1.0, lab, c, 8.3)
        note_av(ax, x, 2.0, sub, c, 8.0)
    note_av(ax, 5.8, 1.2, 'שתי הטיות הפוכות: משיכה מביאה שותפים עקיפים,', INK, 8.4)
    note_av(ax, 5.8, 0.8, 'ושני היברידים מביא זוגות שאינם פיזיולוגיים', GOAL, 8.4)
    note_av(ax, 5.8, 0.3, 'ולכן מתחם מוסק דורש אישוש בשיטה שנייה', AUX, 8.4)
    plt.tight_layout()


@fig('I33-y2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.8))
    rng = np.random.default_rng(21)
    t = np.linspace(0, 200, 900)
    y = 0.3 + 1.1 * (1 - np.exp(-t / 12)) + rng.normal(0, 0.07, t.size)
    y[t > 120] += 0.9 * (1 - np.exp(-(t[t > 120] - 120) / 8))
    ax.plot(t, y, color=GIVEN, lw=1.0)
    ax.axhline(1.45, color=GR, lw=0.8, ls=':')
    ax.annotate('התייצבות', xy=(70, 1.42), xytext=(40, 2.5), fontsize=8.4, color=AUX,
                arrowprops=dict(arrowstyle='-|>', color=AUX, lw=1.0))
    ax.annotate('מעבר קונפורמציה', xy=(140, 2.3), xytext=(145, 0.6), fontsize=8.4, color=GOAL,
                arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=1.0))
    ax.set_xlabel('זמן הסימולציה (ננו-שניות)', fontsize=8.6)
    ax.set_ylabel('סטייה מהמבנה ההתחלתי', fontsize=8.6)
    ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('I33-y3')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 2.8))
    res = np.array([1.2, 1.8, 2.4, 3.0, 3.6, 4.2])
    pref = np.array([98.6, 97.9, 96.4, 93.8, 90.1, 85.2])
    a1.plot(res, pref, 'o-', color=GIVEN, lw=1.8)
    a1.axhline(98, color=GOAL, lw=1.2, ls='--')
    a1.text(2.6, 98.4, 'רף מבנה טוב', fontsize=8.2, color=GOAL)
    a1.set_xlabel('רזולוציה (אנגסטרם)', fontsize=8.5)
    a1.set_ylabel('אחוז באזור המועדף', fontsize=8.5)
    a1.tick_params(labelsize=8)
    a2.axis('off'); a2.set_xlim(0, 10); a2.set_ylim(0, 6)
    a2.text(5, 5.4, 'מה לבדוק בדוח האימות', ha='center', fontsize=9, color=INK)
    for i, t in enumerate(['רזולוציה', 'ערך R ו-R חופשי', 'חריגות בתרשים רמכנדרן',
                           'התנגשויות אטומים', 'התאמה לצפיפות באתר הפעיל']):
        a2.text(0.4, 4.4 - i * 0.85, '•  ' + t, fontsize=8.5, color=INK, va='center')
    plt.tight_layout()
