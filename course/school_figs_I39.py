# Bioinformatics degree, unit 39: clinical genomics and variant interpretation


@fig('I39-a')
def _():
    f, ax = plt.subplots(figsize=(5.6, 3.4))
    steps = ['כל הווריאנטים', 'נדירים', 'משנים חלבון', 'בגן מתאים',
             'תואמים תורשה', 'תואמים פנוטיפ']
    vals = [4.2e6, 9000, 450, 38, 6, 1]
    y = np.arange(len(steps))[::-1]
    w = np.log10(np.array(vals)) + 1
    ax.barh(y, w, color=[GR, GR, AUX, KEY, GIVEN, GOAL], alpha=0.8, height=0.65)
    for yy, s, v in zip(y, steps, vals):
        ax.text(0.15, yy, s, fontsize=8.4, va='center', color=INK)
        ax.text(w[list(y).index(yy)] + 0.15, yy,
                ('{:,}'.format(int(v)) if v >= 1 else str(v)), fontsize=8.2,
                va='center', color=INK)
    ax.set_xlim(0, 9.5); ax.axis('off')
    ax.set_title('משפך הסינון (סדר גודל)', fontsize=9)
    plt.tight_layout()


@fig('I39-b')
def _():
    ax = canvas(6.8, 2.8)
    ax.set_xlim(0, 11); ax.set_ylim(0, 3.6); ax.set_aspect('auto')
    cls = [('שפיר', GIVEN, 1.3), ('ייתכן שפיר', GIVEN, 3.3), ('VUS', GR, 5.5),
           ('ייתכן פתוגני', GOAL, 7.7), ('פתוגני', GOAL, 9.7)]
    for lab, c, x in cls:
        bx_av(ax, x, 2.4, 1.95, 0.85, lab, c, 8.3)
    ax.annotate('', xy=(10.6, 1.5), xytext=(0.4, 1.5),
                arrowprops=dict(arrowstyle='<->', color=INK, lw=1.2))
    note_av(ax, 5.5, 1.05, 'VUS הוא המצב הנפוץ — לא "אין ממצא" ולא "יש"', GR, 8.8)
    note_av(ax, 5.5, 0.55, '"ייתכן" מוגדר כוודאות של 90% ומעלה — רף, לא התרשמות', INK, 8.4)
    note_av(ax, 5.5, 0.15, 'והסיווג מתעדכן עם הזמן', AUX, 8.2)


@fig('I39-c')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    pops = ['אירופה', 'מזרח אסיה', 'דרום אסיה', 'אפריקה', 'אמריקה']
    share = [72, 10, 7, 6, 5]
    ax.bar(pops, share, color=[GIVEN, GR, GR, GOAL, GR], alpha=0.8)
    ax.set_ylabel('שיעור בקוהורטות (%)', fontsize=8.6)
    ax.tick_params(labelsize=8.2)
    ax.set_title('הטיית הייצוג במאגרים', fontsize=9)
    ax.annotate('כאן ייראה וריאנט נפוץ כנדיר', xy=(3, 6), xytext=(2.0, 42),
                fontsize=8.4, color=GOAL,
                arrowprops=dict(arrowstyle='-|>', color=GOAL, lw=1.1))
    plt.tight_layout()


@fig('I39-e1')
def _():
    ax = canvas(6.8, 3.2)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.4); ax.set_aspect('auto')
    note_av(ax, 3.0, 4.1, 'תומך בפתוגניות', GOAL, 9)
    note_av(ax, 8.4, 4.1, 'תומך בשפירות', GIVEN, 9)
    left = [('PVS1', 'אובדן תפקוד בגן מתאים', 3.3), ('PS', 'חזק — דה-נובו, מבחן תפקודי', 2.6),
            ('PM', 'בינוני — היעדר מהאוכלוסייה', 1.9), ('PP', 'תומך — ניבוי, הפרדה', 1.2)]
    right = [('BA1', 'תדירות גבוהה — עצמאי', 3.3), ('BS', 'חזק — הופיע בבריאים', 2.6),
             ('BP', 'תומך — ניבוי שפיר', 1.9)]
    for code, sub, y in left:
        bx_av(ax, 1.3, y, 1.5, 0.52, code, GOAL, 8.3)
        note_av(ax, 2.2, y, sub, INK, 8.0, 'left')
    for code, sub, y in right:
        bx_av(ax, 6.7, y, 1.5, 0.52, code, GIVEN, 8.3)
        note_av(ax, 7.6, y, sub, INK, 8.0, 'left')
    note_av(ax, 5.5, 0.55, 'הצירוף נקבע בטבלת כללים — ולא בשיקול דעת חופשי', INK, 8.6)
    note_av(ax, 5.5, 0.15, 'ו-ClinGen מפרסמת מפרט ייעודי לקבוצות גנים', AUX, 8.3)


@fig('I39-e2')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 2.9))
    a1.axis('off'); a1.set_xlim(0, 10); a1.set_ylim(0, 6)
    a1.text(5, 5.5, 'מצב סקירה בכוכבים', ha='center', fontsize=9, color=INK)
    rows = [('4', 'הנחיה מקצועית', GIVEN), ('3', 'פאנל מומחים', GIVEN),
            ('2', 'כמה מגישים בהסכמה', KEY), ('1', 'מגיש יחיד עם קריטריונים', GR),
            ('0', 'דיווח בלי קריטריונים', GOAL)]
    for i, (n, t, c) in enumerate(rows):
        yy = 4.4 - i * 0.85
        a1.text(0.5, yy, n, fontsize=10, color=c, va='center')
        a1.text(1.4, yy, t, fontsize=8.4, color=INK, va='center')
    a2.axis('off'); a2.set_xlim(0, 10); a2.set_ylim(0, 6)
    a2.text(5, 5.5, 'מה עוד לבדוק', ha='center', fontsize=9, color=INK)
    for i, t in enumerate(['מספר מגישים עצמאיים', 'תאריך הסיווג',
                           'לאיזה פנוטיפ הסיווג מתייחס', 'האם יש סיווג סותר']):
        a2.text(0.5, 4.4 - i * 0.9, '•  ' + t, fontsize=8.5, color=INK, va='center')
    plt.tight_layout()


@fig('I39-y1')
def _():
    f, ax = plt.subplots(figsize=(6.0, 2.9))
    age = np.arange(20, 81)
    fam = 1 - np.exp(-((age - 20) / 34) ** 2.4)
    bio = 0.42 * (1 - np.exp(-((age - 20) / 44) ** 2.2))
    ax.plot(age, fam * 100, color=GOAL, lw=2.0, label='אמדן ממשפחות שהגיעו לאבחון')
    ax.plot(age, bio * 100, color=GIVEN, lw=2.0, label='אמדן מביובנק לא מוברר')
    ax.fill_between(age, bio * 100, fam * 100, color=KEY, alpha=0.12)
    ax.set_xlabel('גיל', fontsize=8.6)
    ax.set_ylabel('שיעור שחלו (%)', fontsize=8.6)
    ax.legend(fontsize=8, frameon=False, loc='upper left')
    ax.tick_params(labelsize=8)
    ax.text(58, 42, 'הטיית ברירה', fontsize=8.5, color=KEY)
    plt.tight_layout()


@fig('I39-y2')
def _():
    ax = canvas(6.8, 3.0)
    ax.set_xlim(0, 11); ax.set_ylim(0, 4.0); ax.set_aspect('auto')
    bx_av(ax, 2.6, 3.0, 3.6, 0.85, 'הניתוח העיקרי\nלפי השאלה הקלינית', GIVEN, 8.4)
    bx_av(ax, 8.4, 3.0, 3.6, 0.85, 'סריקת ממצאים משניים\nברשימת גנים מוגדרת', GOAL, 8.4)
    note_av(ax, 2.6, 2.1, 'יש פנוטיפ תומך', GIVEN, 8.3)
    note_av(ax, 8.4, 2.1, 'אין פנוטיפ תומך', GOAL, 8.3)
    note_av(ax, 5.5, 1.5, 'ולכן הערך המנבא החיובי נמוך יותר במסלול הימני', INK, 8.6)
    note_av(ax, 5.5, 1.05, 'ובהתאם מדווחים שם רק פתוגני וייתכן פתוגני', AUX, 8.4)
    note_av(ax, 5.5, 0.55, 'הקריטריון לרשימה הוא יכולת פעולה — לא חומרת המחלה', KEY, 8.6)
    note_av(ax, 5.5, 0.15, 'והבחירה לקבל אותם נעשית מראש בהסכמה מדעת', INK, 8.3)


@fig('I39-y3')
def _():
    f, ax = plt.subplots(figsize=(6.2, 2.9))
    years = np.array([0, 1, 2, 3, 4, 5])
    rate = np.array([34, 36.5, 39, 41, 42.5, 43.5])
    ax.plot(years, rate, 'o-', color=GIVEN, lw=2.0)
    ax.fill_between(years, 34, rate, color=KEY, alpha=0.15)
    ax.set_xlabel('שנים מאז הניתוח הראשון', fontsize=8.6)
    ax.set_ylabel('שיעור אבחנה (%)', fontsize=8.6)
    ax.set_ylim(30, 47)
    ax.tick_params(labelsize=8)
    ax.text(2.1, 36.4, 'גנים חדשים וסיווגים שהשתנו', fontsize=8.4, color=KEY)
    ax.set_title('ניתוח חוזר מניב אבחנות נוספות', fontsize=9)
    plt.tight_layout()
