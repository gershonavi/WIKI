# Bioinformatics degree, unit 34: proteomics and mass spectrometry


@fig('I34-a')
def _():
    ax = canvas(7.0, 2.6)
    ax.set_xlim(0, 13); ax.set_ylim(0, 3.2); ax.set_aspect('auto')
    flow_av(ax, [('עיכול\nבטריפסין', GIVEN), ('הפרדה\nבכרומטוגרפיה', AUX),
                 ('יינון', GR), ('סריקת\nמסות', KEY), ('פיצול\nורסיסים', GOAL)],
            y=2.2, x0=1.3, dx=2.6, w=2.2, h=1.0, fs=8.2)
    note_av(ax, 6.5, 1.2, 'הפלט אינו רצף אלא ספקטרום — והזיהוי נעשה בחיפוש', INK, 8.8)
    note_av(ax, 6.5, 0.7, 'הפרשי המסות בין פסגות עוקבות הם חומצות האמינו', GIVEN, 8.4)
    note_av(ax, 6.5, 0.25, 'ולכן פיצול הוא מה שהופך מסה לרצף', GOAL, 8.4)


@fig('I34-b')
def _():
    f, ax = plt.subplots(figsize=(6.4, 2.9))
    res = ['P', 'E', 'P', 'T', 'I', 'D', 'E']
    mass = {'P': 97.05, 'E': 129.04, 'T': 101.05, 'I': 113.08, 'D': 115.03}
    b = np.cumsum([mass[r] for r in res]) + 1.0
    y = np.cumsum([mass[r] for r in res[::-1]]) + 18.0
    for v in b[:-1]:
        ax.vlines(v, 0, 0.55 + 0.3 * np.random.default_rng(int(v)).random(), color=GIVEN, lw=1.6)
    for v in y[:-1]:
        ax.vlines(v, 0, 0.5 + 0.35 * np.random.default_rng(int(v) + 7).random(), color=GOAL, lw=1.6)
    for i in range(len(b) - 2):
        ax.annotate('', xy=(b[i + 1], 0.95), xytext=(b[i], 0.95),
                    arrowprops=dict(arrowstyle='<->', color=KEY, lw=0.9))
        ax.text((b[i] + b[i + 1]) / 2, 1.02, res[i + 1], ha='center', fontsize=8.5, color=KEY)
    ax.set_ylim(0, 1.25); ax.set_xlim(60, 760)
    ax.set_xlabel('יחס מסה למטען', fontsize=8.6)
    ax.set_ylabel('עוצמה', fontsize=8.6)
    ax.tick_params(labelsize=8)
    ax.plot([], [], color=GIVEN, lw=2, label='סדרת יוני b')
    ax.plot([], [], color=GOAL, lw=2, label='סדרת יוני y')
    ax.legend(fontsize=8, frameon=False)
    plt.tight_layout()


@fig('I34-c')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 2.9))
    rng = np.random.default_rng(13)
    for a, name, miss, c in [(a1, 'דגימה תלוית נתונים', 0.42, GOAL),
                             (a2, 'דגימה בלתי תלויה', 0.08, GIVEN)]:
        M = rng.random((14, 10)) * 0.8 + 0.1
        mask = rng.random((14, 10)) < miss
        M[mask] = np.nan
        a.imshow(M, cmap='Blues', vmin=0, vmax=1, aspect='auto')
        a.set_title(name + '\nערכים חסרים: ' + str(int(miss * 100)) + '%',
                    fontsize=8.8, color=c)
        a.set_xlabel('דגימה', fontsize=8.3); a.set_ylabel('חלבון', fontsize=8.3)
        a.tick_params(labelsize=7)
    plt.tight_layout()


@fig('I34-e1')
def _():
    ax = canvas(6.8, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    xs = flow_av(ax, [('עיכול\nווירטואלי', GIVEN), ('סינון לפי\nמסת המקדים', AUX),
                      ('ניקוד מול\nהספקטרום', KEY), ('בקרת\nשגיאות', GOAL)],
                 y=2.8, x0=1.4, dx=2.9, w=2.4, h=1.1, fs=8.2)
    note_av(ax, 5.5, 1.75, 'השלב השני הוא שמקטין את החיפוש בסדרי גודל', AUX, 8.6)
    note_av(ax, 5.5, 1.25, 'מה שאינו במאגר לא יימצא: שינוי, וריאנט או מין אחר', GOAL, 8.6)
    note_av(ax, 5.5, 0.75, 'כל שינוי שמוסיפים מכפיל את מרחב החיפוש', KEY, 8.4)
    note_av(ax, 5.5, 0.3, 'ולכן חיפוש פתוח פוגע ברגישות לכל השאר', INK, 8.4)


@fig('I34-e2')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 2.9))
    rng = np.random.default_rng(2)
    tgt = np.concatenate([rng.normal(3.4, 0.9, 900), rng.normal(0.9, 0.6, 1400)])
    dec = rng.normal(0.9, 0.6, 1400)
    bins = np.linspace(-1, 7, 44)
    a1.hist(tgt, bins=bins, color=GIVEN, alpha=0.6, label='מאגר אמיתי')
    a1.hist(dec, bins=bins, color=GOAL, alpha=0.5, label='מאגר הפוך')
    a1.axvline(2.3, color=KEY, lw=1.5, ls='--')
    a1.text(2.4, 190, 'סף', fontsize=8.4, color=KEY)
    a1.set_xlabel('ציון ההתאמה', fontsize=8.5); a1.set_ylabel('מספר ספקטרה', fontsize=8.5)
    a1.legend(fontsize=7.8, frameon=False); a1.tick_params(labelsize=8)
    th = np.linspace(0.5, 5, 80)
    fdr = np.array([(dec > t).sum() / max((tgt > t).sum(), 1) for t in th])
    a2.plot(th, fdr * 100, color=GIVEN, lw=1.8)
    a2.axhline(1, color=GOAL, lw=1.2, ls='--')
    a2.text(3.2, 2.2, 'אחוז אחד', fontsize=8.4, color=GOAL)
    a2.set_xlabel('סף הציון', fontsize=8.5)
    a2.set_ylabel('שיעור תגליות כזובות (%)', fontsize=8.5)
    a2.set_ylim(0, 30); a2.tick_params(labelsize=8)
    plt.tight_layout()


@fig('I34-y1')
def _():
    ax = canvas(6.6, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    note_av(ax, 5.5, 3.75, 'אותו פפטיד — שלושה חלבונים', INK, 9)
    bx_av(ax, 5.5, 3.0, 2.0, 0.6, 'פפטיד', KEY, 8.6)
    for x, lab, c in [(2.2, 'איזופורם א‏', GIVEN), (5.5, 'איזופורם ב‏', GIVEN),
                      (8.8, 'פרלוג', GOAL)]:
        bx_av(ax, x, 1.9, 2.4, 0.75, lab, c, 8.3)
        ar_av(ax, 5.5, 2.7, x, 2.3, GR, 1.1)
    note_av(ax, 5.5, 1.05, 'ולכן מדווחת קבוצת חלבונים ולא חלבון יחיד', INK, 8.8)
    note_av(ax, 5.5, 0.6, 'זיהוי שנשען על פפטיד אחד הוא נקודת הכישלון', GOAL, 8.4)
    note_av(ax, 5.5, 0.2, 'ולכן נדרשת בקרת שגיאות נפרדת ברמת החלבון', AUX, 8.4)


@fig('I34-y2')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 2.9))
    a1.axis('off'); a1.set_xlim(0, 10); a1.set_ylim(0, 6)
    a1.text(5, 5.5, 'שלוש אסטרטגיות כימות', ha='center', fontsize=9, color=INK)
    rows = [('ללא תיוג', 'כל דגימה בנפרד', GIVEN),
            ('תיוג מטבולי', 'דגימות מעורבות', KEY),
            ('תיוג איזובארי', 'עד עשרות בהרצה אחת', AUX)]
    for i, (a, b, c) in enumerate(rows):
        yy = 4.4 - i * 1.3
        a1.text(0.4, yy + 0.25, a, fontsize=8.8, color=c)
        a1.text(0.7, yy - 0.25, b, fontsize=8.2, color=INK)
    true = np.array([1, 2, 4, 8])
    meas = true ** 0.72
    a2.plot(true, true, color=GR, lw=1.2, ls='--', label='יחס אמיתי')
    a2.plot(true, meas, 'o-', color=GOAL, lw=1.8, label='יחס נמדד')
    a2.set_xlabel('יחס אמיתי', fontsize=8.5); a2.set_ylabel('יחס נמדד', fontsize=8.5)
    a2.set_title('דחיסת יחסים בתיוג איזובארי', fontsize=8.8)
    a2.legend(fontsize=7.8, frameon=False); a2.tick_params(labelsize=8)
    plt.tight_layout()


@fig('I34-y3')
def _():
    ax = canvas(6.8, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    note_av(ax, 2.7, 3.7, 'בלי העשרה', GR, 9)
    note_av(ax, 8.3, 3.7, 'אחרי העשרה', GIVEN, 9)
    rng = np.random.default_rng(6)
    for cx, frac, c in [(2.7, 0.04, GR), (8.3, 0.75, GIVEN)]:
        pts = rng.random((120, 2))
        for i, (px, py) in enumerate(pts):
            x = cx - 1.5 + px * 3.0
            y = 1.6 + py * 1.6
            hot = i < 120 * frac
            ax.add_patch(_Ci_av((x, y), 0.055, fc=(KEY if hot else GR),
                                alpha=(0.95 if hot else 0.3), ec='none'))
    note_av(ax, 5.5, 1.1, 'פפטידים נושאי שינוי הם מיעוט זעיר בדגימה', INK, 8.8)
    note_av(ax, 5.5, 0.65, 'ולכן בלי שלב העשרה ייעודי כמעט לא יזוהו', GOAL, 8.4)
    note_av(ax, 5.5, 0.22, 'ומיקום השינוי בשארית דורש ציון משלו', AUX, 8.4)
