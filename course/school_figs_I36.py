# Bioinformatics degree, unit 36: regulatory genomics and epigenomics


@fig('I36-a')
def _():
    f, ax = plt.subplots(figsize=(6.6, 3.2))
    ax.set_xlim(0, 100); ax.set_ylim(-0.6, 6.4); ax.axis('off')
    rng = np.random.default_rng(14)
    x = np.arange(0, 100, 0.5)
    tracks = [('H3K4me3', GIVEN, [(14, 20)], 5.2),
              ('H3K27ac', KEY, [(14, 20), (55, 63)], 4.0),
              ('H3K4me1', AUX, [(55, 63), (78, 86)], 2.8),
              ('H3K36me3', GR, [(22, 48)], 1.6),
              ('H3K27me3', GOAL, [(88, 99)], 0.4)]
    for name, c, peaks, y in tracks:
        sig = rng.normal(0.04, 0.03, x.size)
        for a, b in peaks:
            m = (x >= a) & (x <= b)
            sig[m] += 0.9 * np.hanning(m.sum()) if m.sum() > 2 else 0.9
        ax.fill_between(x, y, y + np.maximum(sig, 0), color=c, alpha=0.65, lw=0)
        ax.text(-1, y + 0.25, name, ha='right', fontsize=8.2, color=c, va='center')
    for a, b, lab, c in [(14, 20, 'פרומוטור פעיל', GIVEN), (55, 63, 'משפר פעיל', KEY),
                         (78, 86, 'משפר דרוך', AUX), (22, 48, 'גוף גן', GR),
                         (88, 99, 'מושתק', GOAL)]:
        ax.text((a + b) / 2, 6.1, lab, ha='center', fontsize=7.8, color=c)
    plt.tight_layout()


@fig('I36-b')
def _():
    ax = canvas(6.8, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    kinds = [('ChIP-seq', GIVEN, 1.7, 'מי קושר'),
             ('ATAC-seq', KEY, 4.3, 'מה פתוח'),
             ('מתילציה', AUX, 6.9, 'מה מסומן'),
             ('Hi-C', GOAL, 9.5, 'מה נוגע במה')]
    for lab, c, x, sub in kinds:
        bx_av(ax, x, 2.4, 2.2, 1.0, lab + '\n' + sub, c, 8.6)
    note_av(ax, 5.5, 1.3, 'ארבע שאלות שונות — ולכן ארבעה ניסויים שונים', INK, 8.8)
    note_av(ax, 5.5, 0.85, 'נגישות אינה פעילות, ופעילות אינה זהות הקושר', GOAL, 8.4)
    note_av(ax, 5.5, 0.35, 'ולכן השילוב הוא שמגדיר מצב כרומטין', AUX, 8.4)


@fig('I36-c')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 2.9))
    rng = np.random.default_rng(19)
    sizes = np.concatenate([rng.normal(55, 18, 2600), rng.normal(190, 28, 1700),
                            rng.normal(370, 36, 700), rng.normal(550, 44, 220)])
    a1.hist(sizes, bins=90, color=GIVEN, alpha=0.75)
    a1.set_xlim(0, 700)
    a1.set_xlabel('אורך הקטע (בסיסים)', fontsize=8.5)
    a1.set_ylabel('מספר קטעים', fontsize=8.5)
    a1.set_title('בקרת איכות: מחזוריות נוקלאוזומלית', fontsize=8.8)
    a1.tick_params(labelsize=8)
    x = np.linspace(-500, 500, 400)
    prof = np.exp(-(x / 170) ** 2) * 1.0
    foot = 0.55 * np.exp(-((x - 0) / 22) ** 2)
    a2.plot(x, prof, color=GR, lw=1.6, label='ללא קישור')
    a2.plot(x, prof - foot, color=GOAL, lw=1.8, label='עם חלבון קושר')
    a2.set_xlabel('מרחק ממרכז המוטיב', fontsize=8.5)
    a2.set_ylabel('חיתוכי האנזים', fontsize=8.5)
    a2.set_title('טביעת רגל', fontsize=8.8)
    a2.legend(fontsize=7.8, frameon=False); a2.tick_params(labelsize=8)
    plt.tight_layout()


@fig('I36-e1')
def _():
    f, ax = plt.subplots(figsize=(6.4, 3.0))
    rng = np.random.default_rng(27)
    x = np.arange(0, 200, 0.5)
    base = 1.0 + 0.5 * np.exp(-((x - 60) / 28) ** 2) + 0.8 * np.exp(-((x - 150) / 20) ** 2)
    sig = base + rng.normal(0, 0.18, x.size)
    sig += 3.2 * np.exp(-((x - 150) / 4) ** 2)
    ctrl = base + rng.normal(0, 0.18, x.size)
    ax.fill_between(x, 0, np.maximum(sig, 0), color=GIVEN, alpha=0.55, label='דגימת ניסוי')
    ax.plot(x, np.maximum(ctrl, 0), color=GOAL, lw=1.3, label='בקרת קלט')
    ax.annotate('פסגה אמיתית', xy=(150, 4.2), xytext=(165, 3.6), fontsize=8.4, color=KEY,
                arrowprops=dict(arrowstyle='-|>', color=KEY, lw=1.1))
    ax.annotate('עלייה שגם בבקרה — לא פסגה', xy=(60, 1.5), xytext=(10, 3.3),
                fontsize=8.4, color=GOAL,
                arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=1.1))
    ax.set_xlabel('מקום בגנום', fontsize=8.6)
    ax.set_ylabel('כיסוי קריאות', fontsize=8.6)
    ax.legend(fontsize=8, frameon=False, loc='upper left')
    ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('I36-e2')
def _():
    f, ax = plt.subplots(figsize=(6.0, 3.2))
    rng = np.random.default_rng(37)
    n = 60
    M = np.zeros((n, n))
    for i in range(n):
        for j in range(n):
            M[i, j] = 1.0 / (1 + abs(i - j)) ** 0.9
    for a, b in [(4, 20), (22, 38), (40, 57)]:
        M[a:b, a:b] += 0.35
    M[8, 17] += 1.2; M[17, 8] += 1.2
    M += rng.random((n, n)) * 0.03
    ax.imshow(np.log1p(M), cmap='Reds', origin='lower')
    for a, b in [(4, 20), (22, 38), (40, 57)]:
        ax.plot([a, b, b, a, a], [a, a, b, b, a], color=GIVEN, lw=1.2)
    ax.plot(17, 8, 'o', mfc='none', mec=KEY, ms=11, mew=1.6)
    ax.text(20, 6, 'לולאה', fontsize=8.4, color=KEY)
    ax.text(26, 30, 'תחום טופולוגי', fontsize=8.4, color=GIVEN)
    ax.set_xlabel('חלון גנומי', fontsize=8.6); ax.set_ylabel('חלון גנומי', fontsize=8.6)
    ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('I36-y1')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 2.9))
    rng = np.random.default_rng(41)
    x = np.arange(0, 120, 0.5)
    sharp = rng.normal(0.1, 0.07, x.size)
    for c in (20, 58, 92):
        sharp += 1.6 * np.exp(-((x - c) / 2.2) ** 2)
    a1.fill_between(x, 0, sharp, color=GIVEN, alpha=0.6, lw=0)
    a1.set_title('פסגות חדות', fontsize=8.8, color=GIVEN)
    broad = rng.normal(0.1, 0.07, x.size)
    broad += 0.9 * ((x > 18) & (x < 70)).astype(float)
    broad += 0.75 * ((x > 84) & (x < 112)).astype(float)
    a2.fill_between(x, 0, broad, color=GOAL, alpha=0.5, lw=0)
    a2.set_title('פסגות רחבות', fontsize=8.8, color=GOAL)
    for a, t in [(a1, 'גורם שעתוק, CTCF'), (a2, 'סימני היסטונים נרחבים')]:
        a.set_xlabel(t, fontsize=8.4)
        a.set_ylabel('כיסוי', fontsize=8.4)
        a.tick_params(labelsize=7.5)
        a.set_ylim(0, 2.1)
    plt.tight_layout()


@fig('I36-y2')
def _():
    ax = canvas(6.8, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    ax.plot([0.6, 10.4], [2.6, 2.6], color=GR, lw=1.1)
    for x0, x1, c, lab in [(1.2, 2.2, KEY, 'משפר'), (7.6, 8.6, GIVEN, 'גן א‏'),
                           (3.4, 4.4, GIVEN, 'גן ב‏')]:
        ax.add_patch(_Re_av((x0, 2.42), x1 - x0, 0.36, fc=c, alpha=0.55, ec=c))
        note_av(ax, (x0 + x1) / 2, 2.6, lab, INK, 7.8)
    th = np.linspace(0, np.pi, 60)
    ax.plot(1.7 + (8.1 - 1.7) / 2 * (1 - np.cos(th)) / 2 * 2 - (8.1 - 1.7) / 2 + (1.7 + 8.1) / 2 - (1.7 + 8.1) / 2 + 1.7 + (8.1 - 1.7) * (th / np.pi) * 0,
            2.6 + 0.0 * th, alpha=0)
    xs = np.linspace(1.7, 8.1, 60)
    ax.plot(xs, 2.6 + 0.9 * np.sin(np.pi * (xs - 1.7) / (8.1 - 1.7)), color=KEY, lw=1.6)
    note_av(ax, 4.9, 3.75, 'המשפר פועל על הגן הרחוק', KEY, 8.8)
    ax.plot([2.0, 3.4], [2.15, 2.15], color=GOAL, lw=1.4, ls=':')
    note_av(ax, 2.7, 1.85, 'לא על הקרוב', GOAL, 8.2)
    note_av(ax, 5.5, 1.15, 'ולכן כלל "הגן הקרוב" שגוי לעיתים קרובות', GOAL, 8.6)
    note_av(ax, 5.5, 0.7, 'ההכרעה: נתוני מגע, קולוקליזציה עם eQTL או מסך תפקודי', AUX, 8.4)
    note_av(ax, 5.5, 0.25, 'והכלל המועיל: בתוך אותו תחום טופולוגי', INK, 8.4)


@fig('I36-y3')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    cats = ['דם', 'מוח', 'כבד', 'שריר', 'מעי']
    vals = [7.8, 1.2, 2.1, 1.0, 1.6]
    cols = [GOAL if v > 4 else GR for v in vals]
    ax.bar(cats, vals, color=cols, alpha=0.75)
    ax.axhline(1, color=GR, lw=0.9, ls='--')
    ax.set_ylabel('העשרה של אותות GWAS\nבאזורים פתוחים', fontsize=8.5)
    ax.tick_params(labelsize=8.2)
    ax.set_title('באיזה סוג תא יושבים הווריאנטים', fontsize=9)
    ax.annotate('הרקמה הרלוונטית למחלה', xy=(0, 7.8), xytext=(1.2, 6.6),
                fontsize=8.4, color=GOAL,
                arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=1.1))
    plt.tight_layout()
