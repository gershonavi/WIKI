"""Build wiki/מילון מונחים בפיזיקה.wiki from the entry files g01..g07.

    python3 tools/glossary/make_glossary.py
"""
import glob, os, re, runpy

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
OUT = os.path.join(ROOT, 'wiki', 'מילון מונחים בפיזיקה.wiki')

E = []
for f in sorted(glob.glob(os.path.join(HERE, 'g0*.py'))):
    E += runpy.run_path(f)['E']

FIGS = {  # entry → figure shown right after it
    'הספקטרום האלקטרומגנטי': ('GP-1-spectrum.svg', 'הספקטרום האלקטרומגנטי בסולם לוגריתמי: אורך הגל למטה והתדירות למעלה (<math>f = c/\\lambda</math>). האור הנראה הוא פס צר של 380–750 ננומטר.'),
    'עקומת מאמץ–מעוות': ('GP-2-stressstrain.svg', 'עקומת מאמץ–מעוות טיפוסית לפלדה מבנית: קטע אלסטי (שיפוע = מודול יאנג), נקודת כניעה, התקשות, חוזק מתיחה מרבי ושבר. השטח מתחת לעקומה הוא קשיחות השבר.'),
    'גל עומד': ('GP-3-standing.svg', 'שלוש ההרמוניות הראשונות של מיתר באורך L שקצותיו קבועים: <math>\\lambda_n = 2L/n</math>. הנקודות האדומות הן הצמתים.'),
    'נקודה משולשת': ('GP-4-phase.svg', 'דיאגרמת הפאזות של מים (סכמטית, לחץ בסולם לוגריתמי). שלושת קווי הדו-קיום נפגשים בנקודה המשולשת; קו הנוזל-גז מסתיים בנקודה הקריטית. קו ההיתוך של מים נוטה שמאלה — בלחץ גבוה הקרח נמס בטמפרטורה נמוכה יותר.'),
    'מכונה פשוטה': ('GP-5-machines.svg', 'שתיים מהמכונות הפשוטות. משמאל — מנוף: בשיווי משקל המומנטים שווים, <math>F_1d_1 = F_2d_2</math>. מימין — מערכת גלגלות שבה שני קטעי חבל נושאים את המשא, ולכן <math>F = W/2</math>, אבל צריך למשוך חבל כפול באורכו.'),
}

LETTERS = 'אבגדהוזחטיכלמנסעפצקרשת'
FINAL = {'ך': 'כ', 'ם': 'מ', 'ן': 'נ', 'ף': 'פ', 'ץ': 'צ'}


def key(t):
    s = ''.join(FINAL.get(ch, ch) for ch in t if 'א' <= ch <= 'ת' or ch == ' ')
    return [LETTERS.index(ch) if ch in LETTERS else -1 for ch in s]


def clean(d):
    # in-page anchors are not kept by the converter: keep the label as plain text
    return re.sub(r'\[\[#[^|\]]*\|([^\]]*)\]\]', r'\1', d)


def main():
    rows = sorted(E, key=lambda r: key(r[0]))
    by = {}
    for r in rows:
        by.setdefault(FINAL.get(r[0][0], r[0][0]), []).append(r)
    L = []
    L.append("'''מילון מונחים בפיזיקה''' ({{אנגלית|glossary of physics}}) הוא רשימה של הגדרות למונחים "
             "ולמושגים בסיסיים ב[[פיזיקה]] ובתחומים הקרובים לה — [[מכניקה]], [[תרמודינמיקה]], "
             "[[אלקטרומגנטיות]], [[אופטיקה]], [[מכניקת הקוונטים]], [[פיזיקה גרעינית]] ו[[פיזיקת חלקיקים]] — "
             "וגם במונחים מתמטיים והנדסיים שהפיזיקה משתמשת בהם.")
    L.append('')
    L.append(f'המילון מכיל {len(rows)} מונחים, מסודרים לפי סדר האלף-בית העברי. ליד כל מונח מופיע המונח המקביל באנגלית. '
             'במקומות רבים ההגדרה מורחבת: מופיעה הנוסחה המרכזית, גזירה קצרה שלה בכמה צעדים, וערכים מספריים טיפוסיים. '
             'מונחים שיש להם ערך מלא במאגר מקושרים אליו.')
    L.append('')
    L.append('== איך משתמשים במילון ==')
    L.append('* כל מונח מודגש, ואחריו המונח האנגלי בסוגריים.')
    L.append('* "ראו ..." מפנה למונח אחר במילון שבו מופיעה ההגדרה.')
    L.append('* יחידות הן יחידות [[מערכת היחידות הבין-לאומית|SI]], אלא אם נאמר אחרת. הקבועים <math>h, e, k_B, N_A, c</math> מדויקים מאז 2019.')
    L.append('* חמישה איורים משולבים ליד המונחים שהם מסבירים: הספקטרום האלקטרומגנטי, עקומת מאמץ–מעוות, גלים עומדים, דיאגרמת פאזות ומכונות פשוטות.')
    L.append('')
    for ch in LETTERS:
        if ch not in by:
            continue
        L.append(f'== {ch} ==')
        for t, en, d in by[ch]:
            L.append(f"* '''{t}''' ({en}) — {clean(d)}")
            if t in FIGS:
                fn, cap = FIGS[t]
                L.append('')
                L.append(f'[[קובץ:{fn}|ממוזער|{cap}]]')
                L.append('')
        L.append('')
    L.append('== אימות פורמלי ==')
    L.append('המספרים שבכמה מההגדרות מוכחים ב-[[Lean (שפת תכנות)|Lean]], בקובץ '
             '[https://github.com/gershonavi/WIKI/blob/main/lean/WikiPhysics/Glossary.lean Glossary.lean]: '
             'הממוצע ההרמוני (48 קמ"ש), קו H-α בנוסחת רידברג (בתוך פס השגיאה של המדידה), הפעילות של גרם רדיום-226 '
             '(בין <math>3.6\\times10^{10}</math> ל-<math>3.7\\times10^{10}</math> בקרל — מקור הקירי), מהירות הקול באוויר '
             '(בתוך פס השגיאה), גובה הגישתא המרבי, מודול הגזירה של פלדה, ושימור העבודה במנוף ובגלגלות.')
    L.append('')
    L.append('== ראו גם ==')
    L.append('* [[סקירת הפיזיקה]]')
    L.append('* [[רשימת בריונים]]')
    L.append('* [[רשימת מזונים]]')
    L.append('* [[מבוא לתורת הכיול]]')
    L.append('')
    L.append('[[קטגוריה:פיזיקה]]')
    open(OUT, 'w').write('\n'.join(L) + '\n')
    print(OUT, len(rows))


if __name__ == '__main__':
    main()
