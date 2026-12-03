# Bioinformatics degree, unit 42: how to read a bioinformatics paper


@fig('I42-a')
def _():
    ax = canvas(6.8, 3.4)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.8); ax.set_aspect('auto')
    secs = [('תקציר', 1, GIVEN), ('מבוא', 6, GR), ('שיטות', 4, KEY),
            ('תוצאות', 2, GIVEN), ('דיון', 5, GR), ('חומר משלים', 3, GOAL)]
    for i, (name, order, c) in enumerate(secs):
        yy = 4.3 - i * 0.68
        bx_av(ax, 2.4, yy, 2.6, 0.52, name, c, 8.6)
        ax.add_patch(_Ci_av((4.3, yy), 0.21, fc=c, alpha=0.75, ec=c))
        note_av(ax, 4.3, yy, str(order), 'white', 8.4)
    note_av(ax, 5.1, 4.68, 'סדר הקריאה', INK, 8.6, 'left')
    steps = ['תקציר ומסקנה', 'האיור המרכזי והכיתוב שלו',
             'הטבלה המשלימה: גודל אפקט ומדגם',
             'השיטות: גרסאות, פרמטרים, בקרות', 'הדיון: מה הם עצמם מסייגים']
    for i, s in enumerate(steps):
        note_av(ax, 5.4, 3.9 - i * 0.62, str(i + 1) + '.  ' + s, INK, 8.3, 'left')
    note_av(ax, 5.4, 0.55, 'והצהרות הסיום: זמינות נתונים, מימון, ניגוד עניינים', AUX, 8.2, 'left')


@fig('I42-b')
def _():
    f, axs = plt.subplots(2, 2, figsize=(6.4, 4.4))
    rng = np.random.default_rng(101)
    a = axs[0, 0]
    lf = rng.normal(0, 0.7, 1500); pv = rng.random(1500) ** 1.6
    hit = rng.random(1500) < 0.05
    lf[hit] += rng.choice([-1, 1], hit.sum()) * rng.uniform(1.5, 3, hit.sum())
    pv[hit] *= 0.001
    a.scatter(lf, -np.log10(pv), s=4, color=GR, alpha=0.45)
    a.scatter(lf[hit], -np.log10(pv[hit]), s=8, color=GOAL, alpha=0.8)
    a.set_title('הר געש', fontsize=8.6); a.set_xlabel('שינוי בלוג', fontsize=8)
    a.set_ylabel('מובהקות', fontsize=8)
    b = axs[0, 1]
    for cx, cy, c, lab in [(-2, 0.5, GIVEN, 'קבוצה א‏'), (2.4, -0.6, GOAL, 'קבוצה ב‏')]:
        p = rng.multivariate_normal([cx, cy], [[0.5, 0], [0, 0.4]], 30)
        b.scatter(p[:, 0], p[:, 1], s=14, color=c, alpha=0.75, label=lab)
    b.set_title('רכיבים ראשיים', fontsize=8.6)
    b.set_xlabel('רכיב 1', fontsize=8); b.set_ylabel('רכיב 2', fontsize=8)
    b.legend(fontsize=7, frameon=False)
    c_ = axs[1, 0]
    rec = np.linspace(0.01, 1, 100)
    for pr, col, lab in [(0.9, GIVEN, 'מאוזן'), (0.25, GOAL, 'בלתי מאוזן')]:
        c_.plot(rec, pr * (1 - rec ** 2.2) + 0.03, color=col, lw=1.8, label=lab)
    c_.set_title('דיוק מול היזכרות', fontsize=8.6)
    c_.set_xlabel('היזכרות', fontsize=8); c_.set_ylabel('דיוק', fontsize=8)
    c_.legend(fontsize=7, frameon=False); c_.set_ylim(0, 1.05)
    d = axs[1, 1]
    data = [rng.normal(m, s, 60) for m, s in [(1.0, 0.25), (1.08, 0.9)]]
    d.boxplot(data, tick_labels=['בקרה', 'טיפול'])
    for i, dd in enumerate(data):
        d.scatter(np.full(dd.size, i + 1) + rng.normal(0, 0.05, dd.size), dd,
                  s=5, color=GIVEN, alpha=0.5)
    d.set_title('הנקודות, לא רק הקופסה', fontsize=8.6)
    for a_ in axs.ravel():
        a_.tick_params(labelsize=7)
    plt.tight_layout()


@fig('I42-c')
def _():
    ax = canvas(6.8, 3.2)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.4); ax.set_aspect('auto')
    flags = ['מובהקות בלי גודל אפקט', 'אין בקרה או דגימת ייחוס',
             'מספר דגימות שאינו מופיע', 'ספים שנבחרו בדיעבד',
             'בנצ\'מרק שהריצו מפתחי השיטה', 'אין גרסאות ואין פרמטרים',
             'אין זמינות נתונים או קוד']
    for i, t in enumerate(flags):
        yy = 4.0 - i * 0.56
        ax.add_patch(_Ci_av((1.2, yy), 0.13, fc=GOAL, alpha=0.8, ec=GOAL))
        note_av(ax, 1.6, yy, t, INK, 8.5, 'left')
    note_av(ax, 1.2, 0.2, 'אף אחד מהם אינו פוסל לבדו — אך כולם דורשים שאלה', AUX, 8.3, 'left')


@fig('I42-e1')
def _():
    f, axs = plt.subplots(1, 3, figsize=(6.6, 2.5))
    rng = np.random.default_rng(111)
    sets = [(rng.random(4000), 'אין אות', GR),
            (np.concatenate([rng.random(3600), rng.random(400) ** 6]), 'אות אמיתי', GIVEN),
            (rng.random(4000) ** 0.45, 'משהו שגוי', GOAL)]
    for a, (p, t, c) in zip(axs, sets):
        a.hist(p, bins=20, color=c, alpha=0.75)
        a.set_title(t, fontsize=8.6, color=c)
        a.set_xlabel('ערך p', fontsize=8)
        a.tick_params(labelsize=7)
    axs[0].set_ylabel('מספר בדיקות', fontsize=8)
    plt.tight_layout()


@fig('I42-e2')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    tools = ['שיטה א‏', 'שיטה ב‏', 'שיטה ג‏', 'שיטה ד‏']
    own = [92, 88, 90, 86]
    indep = [71, 74, 69, 77]
    x = np.arange(4)
    ax.bar(x - 0.19, own, 0.38, color=GOAL, alpha=0.8, label='הערכה של המפתחים')
    ax.bar(x + 0.19, indep, 0.38, color=GIVEN, alpha=0.85, label='הערכה עצמאית')
    ax.set_xticks(x); ax.set_xticklabels(tools, fontsize=8.4)
    ax.set_ylabel('ביצועים מדווחים', fontsize=8.5)
    ax.set_ylim(50, 100)
    ax.legend(fontsize=8, frameon=False)
    ax.tick_params(labelsize=8)
    ax.set_title('כל שיטה מנצחת במאמר שמציג אותה', fontsize=9)
    plt.tight_layout()


@fig('I42-y1')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 2.9))
    rng = np.random.default_rng(121)
    a = rng.normal(10.0, 2.0, 40)
    b = rng.normal(10.3, 2.0, 40)
    a1.boxplot([a, b], tick_labels=['בקרה', 'טיפול'])
    a1.set_title('n = 40: לא מובהק', fontsize=8.8, color=GR)
    a2_a = rng.normal(10.0, 2.0, 4000)
    a2_b = rng.normal(10.3, 2.0, 4000)
    a2.boxplot([a2_a, a2_b], tick_labels=['בקרה', 'טיפול'])
    a2.set_title('n = 4000: מובהק מאוד', fontsize=8.8, color=GOAL)
    for a_ in (a1, a2):
        a_.set_ylabel('ערך', fontsize=8.4); a_.tick_params(labelsize=8)
        a_.set_ylim(3, 17)
    plt.tight_layout()


@fig('I42-y2')
def _():
    ax = canvas(7.0, 2.8)
    ax.set_xlim(0, 13); ax.set_ylim(0, 3.4); ax.set_aspect('auto')
    flow_av(ax, [('נתונים\nגלמיים', GIVEN), ('קוד\nמתויג', AUX),
                 ('סביבה\nנעולה', KEY), ('צינור\nמנוהל', GOAL), ('האיור\nמחדש', GIVEN)],
            y=2.3, x0=1.3, dx=2.6, w=2.2, h=1.0, fs=8.0)
    note_av(ax, 6.5, 1.2, 'מספר גישה למאגר, תגית גרסה בקוד, מכולה או קובץ סביבה', INK, 8.4)
    note_av(ax, 6.5, 0.75, 'ובדיקת הקצה: הרצה מחדש שמחזירה את אותו מספר', GOAL, 8.4)
    note_av(ax, 6.5, 0.3, 'שחזור אינו "הנתונים זמינים לפי בקשה"', GR, 8.3)


@fig('I42-y3')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 2.9))
    rng = np.random.default_rng(131)
    for a, split, title, c2 in [(a1, 'batch', 'הצביעה לפי אצווה', GOAL),
                                (a2, 'bio', 'הצביעה לפי קבוצה', GIVEN)]:
        g1 = rng.multivariate_normal([-2, 0], [[0.6, 0], [0, 0.6]], 24)
        g2 = rng.multivariate_normal([2, 0.4], [[0.6, 0], [0, 0.6]], 24)
        pts = np.vstack([g1, g2])
        if split == 'batch':
            col = [GOAL] * 24 + [KEY] * 24
            labs = ['אצווה 1', 'אצווה 2']
        else:
            col = ([GIVEN] * 12 + [AUX] * 12) * 2
            labs = ['בקרה', 'טיפול']
        a.scatter(pts[:, 0], pts[:, 1], s=16, c=col, alpha=0.8)
        a.set_title(title, fontsize=8.8, color=c2)
        a.set_xlabel('רכיב 1', fontsize=8.4); a.set_ylabel('רכיב 2', fontsize=8.4)
        a.tick_params(labelsize=7.5)
        for cc, ll in zip(sorted(set(col), key=col.index), labs):
            a.scatter([], [], s=16, c=cc, label=ll)
        a.legend(fontsize=7, frameon=False)
    plt.tight_layout()
