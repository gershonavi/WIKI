# Biotechnology grade 12, lessons 1-6: animal and plant cell culture
from matplotlib.patches import Circle as _C12a, Rectangle as _R12a, Ellipse as _E12a, Wedge as _W12a, Polygon as _Pg12a


def _dish(ax, x, y, r, c='#eef3f8', ec=GR):
    ax.add_patch(_C12a((x, y), r, fc=c, ec=ec, lw=1.3))


def _acell(ax, x, y, s=1.0, c=GIVEN, spread=True):
    """Adherent (flat) or suspension (round) animal cell."""
    if spread:
        ax.add_patch(_Pg12a([[x - 0.55 * s, y], [x - 0.2 * s, y + 0.3 * s], [x + 0.3 * s, y + 0.26 * s],
                             [x + 0.6 * s, y - 0.05 * s], [x + 0.15 * s, y - 0.3 * s], [x - 0.3 * s, y - 0.24 * s]],
                            closed=True, fc=c, alpha=0.35, ec=c, lw=1.0))
    else:
        ax.add_patch(_C12a((x, y), 0.3 * s, fc=c, alpha=0.35, ec=c, lw=1.0))
    ax.add_patch(_C12a((x, y), 0.11 * s, fc=c, alpha=0.8, ec='none'))


# ---------- B12-01 animal cell culture ----------
@fig('B12-01-a')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(5.6, 2.4))
    for a, t in ((a1, 'צמודי משטח'), (a2, 'בתרחיף')):
        a.set_aspect('equal'); a.axis('off'); a.set_xlim(-1.5, 1.5); a.set_ylim(-1.5, 1.5); a.set_title(t, fontsize=9)
        _dish(a, 0, 0, 1.25)
    rng = np.random.default_rng(4)
    for px, py in rng.uniform(-0.75, 0.75, (9, 2)):
        _acell(a1, px, py, 0.62, GIVEN, True)
    for px, py in rng.uniform(-0.8, 0.8, (14, 2)):
        _acell(a2, px, py, 0.72, AUX, False)
    a1.text(0, -1.42, 'נצמדים לתחתית, גדלים בשכבה אחת', ha='center', fontsize=7)
    a2.text(0, -1.42, 'מרחפים במצע, גדלים בכל הנפח', ha='center', fontsize=7)


@fig('B12-01-b')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.6))
    t = np.linspace(0, 10, 300)
    N = 1 + 0 * t
    N = np.where(t < 1.5, 1.0, 1.0)
    y = np.piecewise(t, [t < 1.5, (t >= 1.5) & (t < 6.5), t >= 6.5],
                     [lambda u: 1.0 + 0 * u, lambda u: 2 ** ((u - 1.5) / 1.1), lambda u: 2 ** (5 / 1.1) * (1 - 0.0 * (u - 6.5))])
    ax.semilogy(t, y, color=GIVEN, lw=2)
    for x0, x1, c, lab in ((0, 1.5, GR, 'השהיה'), (1.5, 6.5, AUX, 'מעריכי'), (6.5, 10, KEY, 'רוויה\n(מגע)')):
        ax.axvspan(x0, x1, color=c, alpha=0.08)
        ax.text((x0 + x1) / 2, 40, lab, ha='center', fontsize=8, color=c)
    _axstyle(ax, 'ימים', 'מספר תאים (לוגריתמי)')


@fig('B12-01-e1')
def _():
    ax = canvas(5.8, 2.0); _lim(ax, -0.3, 9.8, -1.0, 1.3)
    _flow(ax, ['מדשאה\n~80%', 'שטיפה\nב-PBS', 'טריפסין\n(ניתוק)', 'נטרול\nבמצע + סרום', 'זריעה\nבמיהול 1:4'],
          w=1.55, gap=0.45, size=8, cols=[GIVEN, GR, GOAL, AUX, PURP])


@fig('B12-01-e2')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.4))
    p = np.arange(0, 9)
    ax.plot(p, 4.0 ** p, 'o-', color=GIVEN)
    ax.set_yscale('log'); _axstyle(ax, "מספר פסז'ים (מיהול 1:4)", 'תאים ביחס להתחלה')
    ax.text(0.3, 2e4, "אחרי 5 פסז'ים: פי 1024", fontsize=8, color=GOAL)


@fig('B12-01-y1')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(5.4, 2.3))
    for a, n, t, c in ((a1, 8, 'מדשאה חלקית (~40%)', GIVEN), (a2, 22, 'מדשאה מלאה (~100%)', GOAL)):
        a.set_aspect('equal'); a.axis('off'); a.set_xlim(-1.4, 1.4); a.set_ylim(-1.6, 1.4)
        _dish(a, 0, 0, 1.2)
        rng = np.random.default_rng(n)
        for px, py in rng.uniform(-0.78, 0.78, (n, 2)):
            _acell(a, px, py, 0.52, c, True)
        a.text(0, -1.45, t, ha='center', fontsize=8, color=c)


@fig('B12-01-y2')
def _():
    ax = canvas(5.4, 2.2); _lim(ax, -0.3, 9.0, -1.1, 1.4)
    for i, (t, s, c) in enumerate((('G1', 'גדילה\nוסינתזת חלבונים', GIVEN), ('S', 'שכפול\nה-DNA', GOAL), ('G2', 'הכנה\nלחלוקה', KEY), ('M', 'מיטוזה', AUX))):
        _bx(ax, i * 2.25, 0, 2.0, 0.9, c, s, size=8)
        ax.text(i * 2.25 + 1.0, 1.05, t, ha='center', fontsize=9, color=c)
    ax.text(4.3, -0.75, 'נקודת ביקורת בסוף G1: בלי אישור התא נכנס למנוחה (G0)', ha='center', fontsize=8, color=GR)


@fig('B12-01-y3')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.5))
    p = np.arange(0, 60)
    ax.plot(p, np.where(p < 50, 1.0, 0.0) * (1 - 0.004 * p), color=GIVEN, lw=2, label='תאים ראשוניים')
    ax.axhline(0.95, color=AUX, lw=2, ls='--')
    ax.text(5, 0.97, 'קו תאים בן-אלמוות', fontsize=8, color=AUX)
    ax.axvline(50, color=GOAL, ls=':'); ax.text(51, 0.4, 'גבול הייפליק\n~50 חלוקות', fontsize=8, color=GOAL)
    ax.set_ylim(0, 1.15); _axstyle(ax, 'מספר חלוקות', 'יכולת חלוקה')


# ---------- B12-02 infrastructure and bioreactors ----------
@fig('B12-02-a')
def _():
    ax = canvas(5.8, 2.2); _lim(ax, -0.3, 9.8, -1.2, 1.5)
    _bx(ax, 0.1, 0.25, 2.2, 0.8, GIVEN, 'מנדף ביולוגי\nזרימה למינרית', size=8)
    _bx(ax, 2.6, 0.25, 2.2, 0.8, AUX, 'אינקובטור\n37°C, ‏5% CO₂', size=8)
    _bx(ax, 5.1, 0.25, 2.2, 0.8, KEY, 'צנטריפוגה\nומיקרוסקופ הפוך', size=8)
    _bx(ax, 7.6, 0.25, 2.1, 0.8, PURP, 'מקפיא −196°C\n(חנקן נוזלי)', size=8)
    ax.text(4.9, -0.65, 'כל עבודה עם תרבית נעשית במנדף, בעבודה אספטית', ha='center', fontsize=8)


@fig('B12-02-b')
def _():
    ax = canvas(5.0, 2.8); _lim(ax, -0.4, 6.0, -1.5, 1.6)
    ax.add_patch(_R12a((0.3, -1.1), 2.2, 2.4, fc=GIVEN, alpha=0.08, ec=INK, lw=1.3))
    ax.add_patch(_R12a((0.3, -1.1), 2.2, 1.9, fc=GIVEN, alpha=0.12, ec='none'))
    ax.plot([1.4, 1.4], [0.8, 1.45], color=INK, lw=2)
    for y in (-0.6, -0.1, 0.4):
        ax.plot([1.0, 1.8], [y, y], color=INK, lw=2.5)
    ax.plot([0.55, 0.55], [-1.1, 1.3], color=GR, lw=1.2); ax.plot([2.25, 2.25], [-1.1, 1.3], color=GR, lw=1.2)
    ax.text(1.4, -1.35, 'ביוריאקטור במערבל', ha='center', fontsize=8)
    for i, (s, c) in enumerate((('pH', GOAL), ('O₂', AUX), ('טמפ׳', KEY))):
        ax.plot([2.5, 3.1], [0.7 - i * 0.55, 0.7 - i * 0.55], color=c, lw=1.2)
        ax.text(3.2, 0.7 - i * 0.55, 'חיישן ' + s, fontsize=8, color=c, va='center')
    ax.text(4.3, -1.25, 'בקרה רציפה ושמירה על תנאים קבועים', ha='center', fontsize=8, color=GR)


@fig('B12-02-e1')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.4))
    ax.plot([0, 10], [7.4, 7.4], color=AUX, lw=2, label='עם 5% CO₂')
    t = np.linspace(0, 10, 100)
    ax.plot(t, 7.4 + 0.9 * (1 - np.exp(-t / 1.5)), color=GOAL, lw=2, label='בלי CO₂')
    ax.axhspan(7.2, 7.6, color=AUX, alpha=0.1)
    ax.legend(fontsize=8, frameon=False); _axstyle(ax, 'זמן מחוץ לאינקובטור (דקות)', 'pH של המצע')


@fig('B12-02-e2')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.3))
    _hbars(ax, ['בקבוק T-75', 'מגש רב-שכבתי', 'מיקרונשאים\nבביוריאקטור 2 ליטר'], [75, 1200, 24000], [GIVEN, KEY, AUX], unit=' cm²', fmt='{:g}')
    ax.set_xscale('log'); ax.set_xlim(30, 2e5)
    ax.set_title('שטח גידול זמין לתאים צמודי משטח', fontsize=9)


@fig('B12-02-y1')
def _():
    ax = canvas(5.2, 2.2); _lim(ax, -0.3, 8.6, -1.1, 1.4)
    for i, (t, s, c) in enumerate((('בדידה', 'batch:\nהכול בהתחלה', GIVEN), ('מוזנת', 'fed-batch:\nמוסיפים מצע', KEY), ('רציפה', 'כמוסטט:\nנכנס ויוצא', AUX))):
        _bx(ax, i * 2.9, 0, 2.6, 0.95, c, s, size=8)
        ax.text(i * 2.9 + 1.3, 1.1, t, ha='center', fontsize=9, color=c)


@fig('B12-02-y2')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.4))
    t = np.linspace(0, 12, 200)
    ax.plot(t, 100 * (1 - np.exp(-t / 2.2)) * np.exp(-t / 30), color=GIVEN, lw=2, label='תאים')
    ax.plot(t, 100 * np.clip(t - 4, 0, None) / 8 * np.exp(-np.clip(t - 11, 0, None)), color=GOAL, lw=2, label='תוצר')
    ax.legend(fontsize=8, frameon=False); _axstyle(ax, 'ימים', 'יחסי')


@fig('B12-02-y3')
def _():
    ax = canvas(4.8, 2.4); _lim(ax, -0.4, 6.2, -1.3, 1.4)
    ax.add_patch(_C12a((1.2, 0), 1.0, fc=KEY, alpha=0.15, ec=KEY, lw=1.2))
    rng = np.random.default_rng(9)
    for ang in np.linspace(0, 2 * np.pi, 14, endpoint=False):
        _acell(ax, 1.2 + 1.0 * np.cos(ang), 1.0 * np.sin(ang), 0.3, GIVEN, True)
    ax.text(1.2, -1.2, 'מיקרונשא (~200 µm)', ha='center', fontsize=8)
    ax.text(3.6, 0.2, 'התאים גדלים על פני\nחרוזים מרחפים: שטח\nפנים עצום בנפח קטן', fontsize=8, va='center', color=AUX)


# ---------- B12-03 stem cells and 3D ----------
@fig('B12-03-a')
def _():
    ax = canvas(5.8, 2.6); _lim(ax, -0.4, 9.6, -1.5, 1.6)
    ax.add_patch(_C12a((1.0, 0.2), 0.75, fc=GOAL, alpha=0.2, ec=GOAL, lw=1.4))
    ax.text(1.0, 0.2, 'תא גזע', ha='center', va='center', fontsize=8)
    ax.text(1.0, -0.95, 'פלוריפוטנטי', ha='center', fontsize=8, color=GOAL)
    for i, (lab, c) in enumerate((('תא עצב', GIVEN), ('תא שריר', AUX), ('תא דם', KEY), ('תא כבד', PURP))):
        y = 1.15 - i * 0.72
        ax.annotate('', (4.2, y), (1.85, 0.2), arrowprops=dict(arrowstyle='-|>', color='#d0d7de'))
        _bx(ax, 4.3, y - 0.26, 2.0, 0.52, c, lab, size=8)
    ax.text(7.6, 0.2, 'התמיינות', fontsize=9, color=GR, va='center')


@fig('B12-03-b')
def _():
    ax = canvas(5.8, 2.0); _lim(ax, -0.3, 9.8, -1.0, 1.3)
    _flow(ax, ['תא עור\nשל מטופל', 'הכנסת 4\nגורמי שעתוק', 'תא iPS\n(פלוריפוטנטי)', 'התמיינות\nמכוונת', 'תא לב\nשל המטופל'],
          w=1.55, gap=0.45, size=8, cols=[GIVEN, PURP, GOAL, AUX, KEY])


@fig('B12-03-e1')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(5.4, 2.4))
    for a, t in ((a1, 'דו-ממד: שכבה אחת'), (a2, 'תלת-ממד: אורגנואיד')):
        a.set_aspect('equal'); a.axis('off'); a.set_xlim(-1.4, 1.4); a.set_ylim(-1.5, 1.4); a.set_title(t, fontsize=9)
    a1.plot([-1.2, 1.2], [-0.5, -0.5], color=INK, lw=2)
    for x in np.linspace(-1.0, 1.0, 6):
        _acell(a1, x, -0.32, 0.5, GIVEN, True)
    a1.text(0, -1.3, 'כל התאים באותה סביבה', ha='center', fontsize=7)
    a2.add_patch(_C12a((0, 0), 0.95, fc=AUX, alpha=0.1, ec=AUX))
    rng = np.random.default_rng(6)
    for _ in range(26):
        while True:
            px, py = rng.uniform(-0.85, 0.85, 2)
            if px * px + py * py < 0.72:
                break
        _acell(a2, px, py, 0.4, AUX, False)
    a2.text(0, -1.3, 'שיפוע חמצן וחומרים כמו ברקמה', ha='center', fontsize=7)


@fig('B12-03-e2')
def _():
    ax = canvas(5.4, 2.4); _lim(ax, -0.3, 9.0, -1.3, 1.4)
    for i, (t, s, c) in enumerate((('עובריות', 'מכל סוגי התאים\n(פלוריפוטנטי)\nשאלות אתיות', GOAL), ('בוגרות', 'מספר סוגים מוגבל\n(מולטיפוטנטי)\nמהמטופל עצמו', AUX), ('iPS', 'תא בוגר שתוכנת\nמחדש; בלי עובר\nובלי דחייה', PURP))):
        _bx(ax, i * 3.0, 0, 2.7, 1.1, c, s, size=8)
        ax.text(i * 3.0 + 1.35, 1.25, t, ha='center', fontsize=9, color=c)


@fig('B12-03-y1')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.4))
    r = np.linspace(0, 400, 200)
    ax.plot(r, 100 * np.exp(-r / 160), color=GOAL, lw=2)
    ax.axvline(200, color=GR, ls=':'); ax.text(205, 70, 'מעבר ל-~200 µm\nהמרכז מתחיל למות', fontsize=8, color=GR)
    _axstyle(ax, 'מרחק מפני השטח (µm)', 'חמצן (%)')


@fig('B12-03-y2')
def _():
    ax = canvas(5.2, 2.2); _lim(ax, -0.3, 8.6, -1.1, 1.3)
    _flow(ax, ['פיגום\n(hydrogel)', 'זריעת\nתאים', 'גורמי\nגידול', 'רקמה\nתלת-ממדית'], w=2.0, gap=0.5, size=8,
          cols=[GR, GIVEN, AUX, GOAL])


@fig('B12-03-y3')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.4))
    ax.bar(['בדיקת\nתרופות', 'מודל\nמחלה', 'רפואה\nמשחזרת'], [1, 1, 1], color=[GIVEN, AUX, GOAL], alpha=0.75)
    ax.set_yticks([]); ax.tick_params(labelsize=8)
    for i, s in enumerate(('פחות ניסויים\nבבעלי חיים', 'תאים של\nהמטופל עצמו', 'תחליף\nלרקמה פגועה')):
        ax.text(i, 0.5, s, ha='center', va='center', fontsize=8)
    for s in ('top', 'right', 'left'):
        ax.spines[s].set_visible(False)


# ---------- B12-04 gene delivery into cells ----------
@fig('B12-04-a')
def _():
    f, axs = plt.subplots(1, 4, figsize=(6.0, 2.0))
    titles = ['ליפוזום', 'אלקטרופורציה', 'מיקרו-הזרקה', 'נגיף']
    for a, t in zip(axs, titles):
        a.set_aspect('equal'); a.axis('off'); a.set_xlim(-1.2, 1.2); a.set_ylim(-1.3, 1.2); a.set_title(t, fontsize=8)
        a.add_patch(_C12a((0, -0.1), 0.75, fc=GIVEN, alpha=0.12, ec=GIVEN, lw=1.2))
    axs[0].add_patch(_C12a((0, 0.75), 0.25, fc=KEY, alpha=0.4, ec=KEY))
    axs[0].annotate('', (0, 0.3), (0, 0.6), arrowprops=dict(arrowstyle='-|>', color=GR))
    for ang in (30, 150, 270):
        x, y = 0.75 * np.cos(np.radians(ang)), -0.1 + 0.75 * np.sin(np.radians(ang))
        axs[1].plot([x * 0.85, x * 1.25], [(y + 0.1) * 0.85 - 0.1, (y + 0.1) * 1.25 - 0.1], color=GOAL, lw=2)
    axs[1].text(0, -1.15, 'פתחים זמניים', ha='center', fontsize=7, color=GOAL)
    axs[2].plot([-1.1, -0.1], [0.8, 0.1], color=INK, lw=1.6)
    axs[2].add_patch(_C12a((0, -0.1), 0.18, fc=GOAL, alpha=0.5, ec='none'))
    _phage_like = _C12a((0.0, 0.85), 0.22, fc=PURP, alpha=0.4, ec=PURP)
    axs[3].add_patch(_phage_like)
    axs[3].annotate('', (0, 0.35), (0, 0.6), arrowprops=dict(arrowstyle='-|>', color=PURP))


@fig('B12-04-b')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.4))
    m = ['ליפוזום', 'אלקטרו-\nפורציה', 'מיקרו-\nהזרקה', 'נגיף']
    eff = [25, 45, 95, 85]
    ax.bar(m, eff, color=[GIVEN, AUX, KEY, PURP], alpha=0.8)
    ax.set_ylabel('יעילות החדרה (%)', fontsize=8); ax.tick_params(labelsize=7)
    ax.text(2, 99, 'תא אחד בכל פעם', ha='center', fontsize=7, color=KEY)
    for s in ('top', 'right'):
        ax.spines[s].set_visible(False)


@fig('B12-04-e1')
def _():
    ax = canvas(5.4, 2.2); _lim(ax, -0.3, 9.0, -1.1, 1.4)
    for i, (t, s, c) in enumerate((('חולפת', 'ה-DNA נשאר\nחופשי בגרעין;\nנעלם תוך ימים', GIVEN), ('יציבה', 'ה-DNA משתלב\nבכרומוזום;\nעובר לתאי הבת', AUX))):
        _bx(ax, i * 4.7, 0, 4.2, 1.1, c, s, size=8)
        ax.text(i * 4.7 + 2.1, 1.25, 'טרנספקציה ' + t, ha='center', fontsize=9, color=c)


@fig('B12-04-e2')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.4))
    t = np.linspace(0, 20, 200)
    ax.plot(t, 100 * np.exp(-t / 4) * (1 - np.exp(-t / 0.8)), color=GIVEN, lw=2, label='חולפת')
    ax.plot(t, 100 * (1 - np.exp(-t / 1.2)) * 0.9, color=AUX, lw=2, label='יציבה (אחרי ברירה)')
    ax.legend(fontsize=8, frameon=False); _axstyle(ax, 'ימים', '% תאים שמבטאים')


@fig('B12-04-y1')
def _():
    ax = canvas(5.6, 2.0); _lim(ax, -0.3, 9.8, -1.0, 1.3)
    _flow(ax, ['סריקת\nהתא', 'שכבות\nתאים ופיגום', 'דיו ביולוגי\n(תאים בג׳ל)', 'הדפסה\nשכבה-שכבה', 'הבשלה\nבאינקובטור'],
          w=1.55, gap=0.45, size=8, cols=[GR, GIVEN, AUX, GOAL, KEY])


@fig('B12-04-y2')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.3))
    _hbars(ax, ['רטרו-נגיף', 'לנטי-נגיף', 'אדנו-נגיף', 'AAV'], [8, 9, 36, 4.7], [GOAL, KEY, GIVEN, AUX], unit=' kb', fmt='{:g}')
    ax.set_title('קיבולת ה-DNA של נשאים נגיפיים (בקירוב)', fontsize=9)


@fig('B12-04-y3')
def _():
    ax = canvas(5.4, 2.2); _lim(ax, -0.3, 9.0, -1.2, 1.3)
    _bx(ax, 0.1, 0.2, 2.4, 0.8, GIVEN, 'תאים\nשטופלו', size=8)
    ax.annotate('', (3.2, 0.6), (2.6, 0.6), arrowprops=dict(arrowstyle='-|>', color=GR))
    _bx(ax, 3.3, 0.2, 2.6, 0.8, KEY, 'מצע עם\nג׳נטיצין (G418)', size=8)
    ax.annotate('', (6.6, 0.6), (6.0, 0.6), arrowprops=dict(arrowstyle='-|>', color=GR))
    _bx(ax, 6.7, 0.2, 2.2, 0.8, AUX, 'רק תאים עם\nגן העמידות', size=8)
    ax.text(4.5, -0.75, 'ברירה: מי שלא קלט את הגן מת', ha='center', fontsize=8, color=GR)


# ---------- B12-05 plant cell culture ----------
@fig('B12-05-a')
def _():
    ax = canvas(5.8, 2.0); _lim(ax, -0.3, 9.8, -1.0, 1.3)
    _flow(ax, ['חלק מהצמח\n(אקספלנט)', 'חיטוי\nשטח', 'מצע MS\n+ הורמונים', 'קאלוס', 'שחזור\nצמח שלם'],
          w=1.55, gap=0.45, size=8, cols=[AUX, GR, GIVEN, KEY, GOAL])


@fig('B12-05-b')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.6))
    ratios = np.array([0.1, 0.5, 1.0, 3.0, 10.0])
    ax.semilogx(ratios, [0.1, 0.5, 0.9, 0.5, 0.1], 'o-', color=KEY, label='קאלוס')
    ax.semilogx(ratios, [0.9, 0.5, 0.15, 0.05, 0.02], 's-', color=AUX, label='שורשים')
    ax.semilogx(ratios, [0.02, 0.07, 0.15, 0.6, 0.92], '^-', color=GOAL, label='נצרים')
    ax.legend(fontsize=8, frameon=False); _axstyle(ax, 'יחס ציטוקינין / אוקסין', 'נטייה להתפתחות')


@fig('B12-05-e1')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(5.4, 2.4))
    for a, t in ((a1, 'תא צמח'), (a2, 'פרוטופלסט')):
        a.set_aspect('equal'); a.axis('off'); a.set_xlim(-1.3, 1.3); a.set_ylim(-1.4, 1.3); a.set_title(t, fontsize=9)
    a1.add_patch(_R12a((-0.95, -0.75), 1.9, 1.5, fc=AUX, alpha=0.1, ec=AUX, lw=3))
    a1.add_patch(_C12a((0, 0), 0.3, fc=GIVEN, alpha=0.5, ec=GIVEN))
    a1.text(0, -1.15, 'עם דופן תאית', ha='center', fontsize=8)
    a2.add_patch(_C12a((0, 0), 0.85, fc=GIVEN, alpha=0.12, ec=GIVEN, lw=1.2))
    a2.add_patch(_C12a((0, 0), 0.3, fc=GIVEN, alpha=0.5, ec=GIVEN))
    a2.text(0, -1.15, 'הדופן פורקה באנזימים', ha='center', fontsize=8, color=GOAL)


@fig('B12-05-e2')
def _():
    ax = canvas(5.4, 2.0); _lim(ax, -0.3, 9.2, -1.0, 1.3)
    _flow(ax, ['צלולאז\nופקטינאז', 'פרוטופלסטים', 'מיזוג\n(PEG / חשמל)', 'תא היברידי', 'צמח חדש'],
          w=1.6, gap=0.33, size=8, cols=[GR, GIVEN, GOAL, KEY, AUX])


@fig('B12-05-y1')
def _():
    ax = canvas(5.0, 2.4); _lim(ax, -0.3, 7.8, -1.3, 1.4)
    ax.add_patch(_Pg12a([[0.9, -1.0], [0.6, 0.2], [0.9, 1.1], [1.2, 0.2]], closed=True, fc=AUX, alpha=0.3, ec=AUX))
    ax.add_patch(_C12a((0.9, 1.05), 0.2, fc=GOAL, alpha=0.5, ec=GOAL))
    ax.text(0.9, -1.2, 'מריסטמה בקצה', ha='center', fontsize=8, color=GOAL)
    ax.annotate('', (3.0, 0.2), (1.8, 0.2), arrowprops=dict(arrowstyle='-|>', color=GR))
    _bx(ax, 3.1, -0.3, 2.0, 1.0, GIVEN, 'תרבית\nנקייה מנגיף', size=8)
    ax.annotate('', (6.1, 0.2), (5.3, 0.2), arrowprops=dict(arrowstyle='-|>', color=GR))
    ax.text(7.0, 0.2, 'אלפי שתילים\nזהים גנטית', ha='center', va='center', fontsize=8, color=AUX)


@fig('B12-05-y2')
def _():
    f, ax = plt.subplots(figsize=(4.4, 2.3))
    ax.bar(['זרעים', 'ייחורים', 'מיקרו-ריבוי'], [1, 50, 50000], color=[GR, GIVEN, AUX], alpha=0.8)
    ax.set_yscale('log'); ax.set_ylabel('צמחים לשנה מצמח אם', fontsize=8); ax.tick_params(labelsize=8)
    ax.text(0, 2, 'שונות גנטית', ha='center', fontsize=7, color=GR)
    for s in ('top', 'right'):
        ax.spines[s].set_visible(False)


@fig('B12-05-y3')
def _():
    ax = canvas(5.2, 2.2); _lim(ax, -0.3, 8.6, -1.1, 1.4)
    for i, (t, s, c) in enumerate((('טוטיפוטנטיות', 'תא צמח בודד יכול\nלהצמיח צמח שלם', AUX), ('באדם', 'תא בוגר אינו\nטוטיפוטנטי; נדרש\nתכנות מחדש', GOAL))):
        _bx(ax, i * 4.5, 0, 4.0, 1.1, c, s, size=8)
        ax.text(i * 4.5 + 2.0, 1.25, t, ha='center', fontsize=9, color=c)


# ---------- B12-06 plant genetic engineering ----------
@fig('B12-06-a')
def _():
    ax = canvas(5.6, 2.6); _lim(ax, -0.4, 9.2, -1.5, 1.6)
    ax.add_patch(_E12a((1.3, 0.1), 2.0, 1.0, fc=AUX, alpha=0.15, ec=AUX, lw=1.2))
    ax.text(1.3, 0.1, 'אגרובקטריום', ha='center', va='center', fontsize=8)
    ax.add_patch(_C12a((1.75, 0.3), 0.2, fill=False, ec=GOAL, lw=1.6))
    ax.text(1.3, -1.25, 'נושא פלסמיד Ti', ha='center', fontsize=8, color=GOAL)
    ax.annotate('', (3.6, 0.1), (2.5, 0.1), arrowprops=dict(arrowstyle='-|>', color=GR))
    ax.text(3.05, 0.45, 'הדבקה', ha='center', fontsize=8)
    ax.add_patch(_R12a((3.8, -0.9), 2.0, 2.0, fc=GIVEN, alpha=0.1, ec=GIVEN, lw=2.5))
    ax.add_patch(_C12a((4.8, 0.1), 0.42, fc=GIVEN, alpha=0.3, ec=GIVEN))
    ax.text(4.8, 0.1, 'גרעין', ha='center', va='center', fontsize=7)
    ax.text(4.8, -1.25, 'תא צמח', ha='center', fontsize=8)
    ax.annotate('', (4.8, 0.55), (4.8, 1.25), arrowprops=dict(arrowstyle='-|>', color=GOAL))
    ax.text(4.8, 1.42, 'T-DNA משתלב בגנום', ha='center', fontsize=8, color=GOAL)
    ax.text(7.8, -0.3, 'שחזור צמח\nשלם מהתא', ha='center', fontsize=8, color=AUX)


@fig('B12-06-b')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(5.6, 2.3))
    for a, t in ((a1, 'אגרובקטריום'), (a2, 'אקדח גנים')):
        a.set_aspect('equal'); a.axis('off'); a.set_xlim(-1.3, 1.3); a.set_ylim(-1.3, 1.2); a.set_title(t, fontsize=9)
    a1.add_patch(_E12a((0, 0.55), 0.7, 0.33, fc=AUX, alpha=0.3, ec=AUX))
    a1.add_patch(_R12a((-0.7, -0.95), 1.4, 1.1, fc=GIVEN, alpha=0.1, ec=GIVEN, lw=2))
    a1.annotate('', (0, -0.15), (0, 0.35), arrowprops=dict(arrowstyle='-|>', color=GOAL))
    a1.text(0, -1.2, 'דו-פסיגיים', ha='center', fontsize=7)
    a2.add_patch(_R12a((-0.75, -0.95), 1.5, 1.1, fc=GIVEN, alpha=0.1, ec=GIVEN, lw=2))
    for dx in (-0.3, 0, 0.3):
        a2.annotate('', (dx, -0.3), (dx * 1.6, 0.95), arrowprops=dict(arrowstyle='-|>', color=KEY, lw=1.2))
    a2.text(0, -1.2, 'חד-פסיגיים (תירס, חיטה)', ha='center', fontsize=7)


@fig('B12-06-e1')
def _():
    ax = canvas(5.0, 2.8); _lim(ax, -3.2, 3.2, -1.8, 1.8)
    _plasmid(ax, 0, 0, 1.05, [(60, 130, GOAL, 'T-DNA'), (160, 215, KEY, 'vir'), (250, 310, AUX, 'ori')], 'פלסמיד Ti')
    ax.text(0, -1.65, 'בפלסמיד המהונדס: גני הגידול הוחלפו בגן הרצוי', ha='center', fontsize=8)


@fig('B12-06-e2')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.4))
    ax.bar(['Bt', 'עמיד לקוטל\nעשבים', 'עמיד ליובש', 'ערך תזונתי'], [1, 1, 1, 1], color=[AUX, GIVEN, KEY, GOAL], alpha=0.75)
    ax.set_yticks([]); ax.tick_params(labelsize=7)
    for i, s in enumerate(('רעלן חיידקי\nנגד זחלים', 'ריסוס סלקטיבי', 'פחות השקיה', 'אורז זהוב')):
        ax.text(i, 0.5, s, ha='center', va='center', fontsize=7)
    for s in ('top', 'right', 'left'):
        ax.spines[s].set_visible(False)


@fig('B12-06-y1')
def _():
    ax = canvas(5.4, 2.2); _lim(ax, -0.3, 9.0, -1.2, 1.3)
    _bx(ax, 0.1, 0.2, 2.6, 0.85, GIVEN, 'תאים שהודבקו', size=8)
    ax.annotate('', (3.4, 0.6), (2.8, 0.6), arrowprops=dict(arrowstyle='-|>', color=GR))
    _bx(ax, 3.5, 0.2, 2.6, 0.85, KEY, 'מצע + קנאמיצין\n+ צפוטקסים', size=8)
    ax.annotate('', (6.8, 0.6), (6.2, 0.6), arrowprops=dict(arrowstyle='-|>', color=GR))
    _bx(ax, 6.9, 0.2, 2.0, 0.85, AUX, 'קאלוס\nמהונדס', size=8)
    ax.text(4.6, -0.75, 'קנאמיצין בורר תאי צמח; צפוטקסים הורג את האגרובקטריום', ha='center', fontsize=8, color=GR)


@fig('B12-06-y2')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.4))
    yrs = np.arange(1996, 2020, 2)
    ax.plot(yrs, 1.7 * (1 - np.exp(-(yrs - 1995) / 7.0)) * 110, color=AUX, lw=2)
    _axstyle(ax, 'שנה', 'מיליוני הקטרים בעולם')
    ax.set_title('שטח הגידול של צמחים מהונדסים (מגמה כללית)', fontsize=9)


@fig('B12-06-y3')
def _():
    ax = canvas(5.4, 2.4); _lim(ax, -0.3, 9.0, -1.3, 1.4)
    _bx(ax, 0.1, 0.1, 4.0, 1.1, AUX, 'הנדסה גנטית:\nמכניסים גן זר\n(לרוב ממין אחר)', size=8)
    _bx(ax, 4.9, 0.1, 4.0, 1.1, PURP, 'עריכה (CRISPR):\nמשנים גן קיים\nבלי DNA זר', size=8)
    ax.text(4.5, -0.85, 'הרגולציה מתייחסת אליהן אחרת במדינות שונות', ha='center', fontsize=8, color=GR)
