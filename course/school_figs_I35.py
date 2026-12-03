# Bioinformatics degree, unit 35: metabolomics and metabolic modelling


@fig('I35-a')
def _():
    ax = canvas(6.8, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    layers = [('גנום', 'מה ייתכן', GR, 3.3), ('תעתיקים', 'מה הופעל', AUX, 2.5),
              ('חלבונים', 'מה נבנה', GIVEN, 1.7), ('מטבוליטים', 'מה קרה בפועל', GOAL, 0.9)]
    for name, sub, c, y in layers:
        bx_av(ax, 2.6, y, 3.4, 0.68, name, c, 9)
        note_av(ax, 4.6, y, sub, c, 8.5, 'left')
    for y in (3.0, 2.2, 1.4):
        ar_av(ax, 2.6, y - 0.04, 2.6, y - 0.26, GR, 1.1)
    note_av(ax, 8.6, 3.3, 'ככל שיורדים', INK, 8.6)
    note_av(ax, 8.6, 2.9, 'קרובים יותר לפנוטיפ', INK, 8.6)
    note_av(ax, 8.6, 2.4, 'ורחוקים יותר מרצף', GOAL, 8.6)
    note_av(ax, 8.6, 1.9, 'ולכן אין אלפבית', GOAL, 8.6)
    note_av(ax, 8.6, 1.4, 'ואין מאגר שלם', GOAL, 8.6)


@fig('I35-b')
def _():
    ax = canvas(6.8, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    lv = [('תקן אנליטי', 'אותו זמן אצירה ואותו פיצול', GIVEN, 3.0),
          ('ספריית ספקטרה', 'התאמת פיצול בלבד', KEY, 2.25),
          ('מחלקה כימית', 'ידוע הסוג, לא הזהות', AUX, 1.5),
          ('נוסחה בלבד', 'מהמסה המדויקת', GOAL, 0.75)]
    for i, (name, sub, c, y) in enumerate(lv):
        bx_av(ax, 2.2, y, 3.2, 0.62, 'רמה ' + str(i + 1) + ': ' + name, c, 8.6)
        note_av(ax, 4.1, y, sub, INK, 8.2, 'left')
    note_av(ax, 5.5, 0.2, 'רק רמה 1 נחשבת ודאית — וכל טענה ביולוגית תלויה בכך', GOAL, 8.4)


@fig('I35-c')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    rng = np.random.default_rng(17)
    n = 1400
    lfc = rng.normal(0, 0.6, n)
    p = rng.random(n) ** 2
    hit = rng.random(n) < 0.04
    lfc[hit] += rng.choice([-1, 1], hit.sum()) * rng.uniform(1.2, 2.8, hit.sum())
    p[hit] *= 0.002
    y = -np.log10(np.clip(p, 1e-12, 1))
    known = hit & (rng.random(n) < 0.12)
    ax.scatter(lfc[~hit], y[~hit], s=5, color=GR, alpha=0.4)
    ax.scatter(lfc[hit & ~known], y[hit & ~known], s=12, color=KEY, alpha=0.8,
               label='תכונה מובהקת שלא זוהתה')
    ax.scatter(lfc[known], y[known], s=22, color=GOAL, alpha=0.9,
               label='מטבוליט מזוהה ברמה 1')
    ax.set_xlabel('שינוי בלוג', fontsize=8.6)
    ax.set_ylabel('מובהקות בלוג', fontsize=8.6)
    ax.legend(fontsize=7.8, frameon=False, loc='upper left')
    ax.tick_params(labelsize=8)
    plt.tight_layout()


@fig('I35-e1')
def _():
    ax = canvas(6.6, 3.2)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.4); ax.set_aspect('auto')
    pos = {'A': (1.6, 3.3), 'B': (4.0, 3.3), 'C': (6.4, 3.3),
           'D': (4.0, 2.0), 'E': (8.6, 2.6)}
    edges = [('A', 'B'), ('B', 'C'), ('B', 'D'), ('C', 'E'), ('D', 'E')]
    net_av(ax, pos, edges, directed=True, r=0.3)
    note_av(ax, 5.5, 1.25, 'לכל תגובה מקדמים — ולכן אפשר לדרוש שימור מסה', INK, 8.8)
    ax.text(5.5, 0.72, r'$S\,v = 0$', ha='center', fontsize=13, color=GOAL)
    note_av(ax, 5.5, 0.25, 'יותר תגובות ממטבוליטים, ולכן אינסוף פתרונות', GOAL, 8.4)


@fig('I35-e2')
def _():
    f, ax = plt.subplots(figsize=(5.4, 3.4))
    pts = np.array([[0, 0], [4, 0], [4.6, 2.0], [2.4, 3.6], [0.4, 2.6]])
    ax.add_patch(_Po_av(pts, closed=True, fc=GIVEN, alpha=0.16, ec=GIVEN, lw=1.6))
    c = np.array([0.55, 0.85])
    for t in (0.6, 1.4, 2.2, 3.0):
        xs = np.array([-0.6, 5.4])
        ax.plot(xs, (t * 3 - c[0] * xs) / c[1], color=GR, lw=0.8, ls=':')
    opt = pts[2]
    ax.plot(*opt, 'o', color=GOAL, ms=9)
    ax.annotate('פתרון אופטימלי', xy=opt, xytext=(opt[0] - 2.6, opt[1] + 1.3),
                fontsize=8.6, color=GOAL,
                arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=1.1))
    ax.annotate('', xy=(3.6, 3.2), xytext=(1.6, 1.9),
                arrowprops=dict(arrowstyle='-|>', color=KEY, lw=1.6))
    ax.text(2.0, 2.9, 'פונקציית המטרה', fontsize=8.4, color=KEY)
    ax.text(1.4, 0.8, 'מרחב השטפים\nהאפשריים', fontsize=8.6, color=GIVEN, ha='center')
    ax.set_xlim(-0.8, 5.6); ax.set_ylim(-0.6, 4.4)
    ax.axis('off')
    plt.tight_layout()


@fig('I35-y1')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    rng = np.random.default_rng(23)
    names = ['תגובה 1', 'תגובה 2', 'תגובה 3', 'תגובה 4', 'תגובה 5', 'תגובה 6']
    lo = np.array([2.0, 0.0, 1.4, -3.0, 0.8, 0.0])
    hi = np.array([2.0, 5.2, 1.4, 3.0, 4.6, 0.3])
    y = np.arange(len(names))
    ax.hlines(y, lo, hi, color=GIVEN, lw=7, alpha=0.5)
    fixed = (hi - lo) < 0.4
    ax.hlines(y[fixed], lo[fixed] - 0.08, hi[fixed] + 0.08, color=GOAL, lw=7)
    ax.set_yticks(y); ax.set_yticklabels(names, fontsize=8.4)
    ax.set_xlabel('טווח השטף האפשרי באותו ערך מטרה', fontsize=8.6)
    ax.tick_params(labelsize=8)
    ax.text(3.4, 4.6, 'טווח רחב = לא נקבע', fontsize=8.4, color=GIVEN)
    ax.text(2.2, 0.55, 'טווח אפס = נקבע', fontsize=8.4, color=GOAL)
    plt.tight_layout()


@fig('I35-y2')
def _():
    ax = canvas(6.8, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    flow_av(ax, [('אנוטציה\nגנומית', GIVEN), ('טיוטת\nרשת', AUX),
                 ('אצירה\nידנית', KEY), ('מילוי\nפערים', GOAL), ('אימות\nמול נתונים', GIVEN)],
            y=2.7, x0=1.2, dx=2.4, w=2.0, h=1.05, fs=8.0)
    note_av(ax, 5.5, 1.6, 'האצירה הידנית היא ההבדל בין טיוטה למודל פורסם', KEY, 8.6)
    note_av(ax, 5.5, 1.15, 'מילוי הפערים מכניס הנחות — ולכן הוא מקור אי-ודאות עיקרי', GOAL, 8.4)
    note_av(ax, 5.5, 0.6, 'האימות: גידול על מצעים, חיוניות גנים וקצבי הפרשה', INK, 8.4)
    note_av(ax, 5.5, 0.18, 'ומדווח ציון איכות סטנדרטי למודל', AUX, 8.2)


@fig('I35-y3')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 2.9))
    a1.axis('off'); a1.set_xlim(0, 10); a1.set_ylim(0, 6)
    a1.text(5, 5.5, 'מודל גנרי לאדם', ha='center', fontsize=9, color=GR)
    rng = np.random.default_rng(31)
    for i in range(70):
        a1.add_patch(_Ci_av((rng.uniform(0.6, 9.4), rng.uniform(0.6, 4.6)), 0.16,
                            fc=GR, alpha=0.35, ec='none'))
    a1.text(5, 0.1, 'כל התגובות בכל הרקמות', ha='center', fontsize=8.4, color=GR)
    a2.axis('off'); a2.set_xlim(0, 10); a2.set_ylim(0, 6)
    a2.text(5, 5.5, 'אחרי התאמה לרקמה', ha='center', fontsize=9, color=GIVEN)
    rng = np.random.default_rng(31)
    for i in range(70):
        x, y = rng.uniform(0.6, 9.4), rng.uniform(0.6, 4.6)
        keep = rng.random() < 0.55
        a2.add_patch(_Ci_av((x, y), 0.16, fc=(GIVEN if keep else GR),
                            alpha=(0.55 if keep else 0.08), ec='none'))
    a2.text(5, 0.1, 'הוחרגו תגובות של גנים שאינם מבוטאים', ha='center',
            fontsize=8.4, color=GIVEN)
    plt.tight_layout()
