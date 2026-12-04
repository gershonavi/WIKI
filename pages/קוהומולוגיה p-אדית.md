# קוהומולוגיה p-אדית

ב[מתמטיקה](https://he.wikipedia.org/wiki/%D7%9E%D7%AA%D7%9E%D7%98%D7%99%D7%A7%D7%94), **קוהומולוגיה p-אדית** (באנגלית: **p-adic cohomology**) היא תורת קוהומולוגיה ליריעות ממאפיין $`p`$ שערכיה מודולים מעל חוג של שלמים p-אדיים. בניגוד לקוהומולוגיה האטאלית ה-$`\ell`$-אדית, שערכיה מודולים מעל $`\mathbb Z_\ell`$ עבור $`\ell\ne p`$, אי אפשר לבנות תורה כזו בצורה נאיבית עבור $`\ell=p`$: הקוהומולוגיה האטאלית עם מקדמים $`\mathbb Z/p`$ של יריעה ממאפיין $`p`$ "קטנה מדי" (למשל לעקום אליפטי סופר-סינגולרי $`E[p](\overline{\mathbb F}_p)=0`$), ונדרשות בניות אחרות.

דוגמאות (בסדר היסטורי בקירוב):

- קוהומולוגיית וקטורי ויט של סר;
- קוהומולוגיית מונסקי–וושניצר;
- קוהומולוגיה אינפיניטסימלית;
- קוהומולוגיה קריסטלית (גרותנדיק, ברתלו);
- [קוהומולוגיה קשיחה](%D7%A7%D7%95%D7%94%D7%95%D7%9E%D7%95%D7%9C%D7%95%D7%92%D7%99%D7%94%20%D7%A7%D7%A9%D7%99%D7%97%D7%94.md) (ברתלו);
- [קוהומולוגיה פריזמטית](%D7%A7%D7%95%D7%94%D7%95%D7%9E%D7%95%D7%9C%D7%95%D7%92%D7%99%D7%94%20%D7%A4%D7%A8%D7%99%D7%96%D7%9E%D7%98%D7%99%D7%AA.md) (בהט ושולצה);
- קוהומולוגיית הביברו;
- קוהומולוגיית דנינגר.

תורות אלה נותנות את המבנה ה"p-אדי" הדרוש להוכחות p-אדיות של רציונליות פונקציות זטא (דווורק השתמש בשיטות p-אדיות כבר ב-1960), לחישוב יעיל של פונקציות זטא של עקומים (אלגוריתם קדלאיה, דרך קוהומולוגיית מונסקי–וושניצר), ול[תורת הודג' ה-p-אדית](%D7%AA%D7%95%D7%A8%D7%AA%20%D7%94%D7%95%D7%93%D7%92%27%20%D7%94-p-%D7%90%D7%93%D7%99%D7%AA.md), המשווה אותן לקוהומולוגיה האטאלית ה-p-אדית של יריעות ממאפיין 0.

## נוסחת העקבה

כמו בכל קוהומולוגיית וייל, נוסחת העקבה של לפשץ נותנת עבור עקום $`C`$ מעל $`\mathbb F_q`$: $`\#C(\mathbb F_{q^n})=1-\mathrm{tr}(F^n\mid H^1)+q^n`$. עבור עקום אליפטי מעל $`\mathbb F_p`$, $`H^1`$ דו-ממדי (בקוהומולוגיה הקריסטלית: מודול דיודונה של העקום), עם $`\det(1-FT\mid H^1)=1-a_pT+pT^2`$. הקוד מוודא זאת בספירת נקודות מעל $`\mathbb F_{p^n}`$, $`n\le8`$, לארבעה עקומים, כולל עקום סופר-סינגולרי מעל $`\mathbb F_3`$ ($`a_3=-3\equiv0\pmod3`$), שעבורו הקוהומולוגיה האטאלית עם מקדמים $`\mathbb Q_3`$ אינה רואה את $`H^1`$ כלל.

## קוד

    # What a p-adic (or l-adic) Weil cohomology computes: for a curve C over F_q, the Lefschetz trace formula
    #   #C(F_{q^n}) = 1 - tr(F^n | H^1) + q^n
    # so the zeta function is (det(1 - F T | H^1)) / ((1 - T)(1 - qT)).  For an elliptic curve over F_p, H^1 is 2-dimensional
    # (in crystalline cohomology: the Dieudonne module, with det(1 - F T) = 1 - a_p T + p T^2).  Checked by counting points.
    import cypari2
    pari = cypari2.Pari()
    for p, coeffs in ((5, [1, 1]), (7, [0, 3]), (2, [1, 0, 1, 0, 1]), (3, [0, 0, 0, -1, 1])):
        E = pari.ellinit(coeffs, p)
        a = int(pari.ellap(E))
        traces = [2, a]                                   # tr(F^n | H^1) = alpha^n + beta^n
        for n in range(2, 9): traces.append(a * traces[-1] - p * traces[-2])
        counts = [int(pari.ellcard(pari.ellinit(coeffs, pari.ffgen(pari(p) ** n, 'w')))) for n in range(1, 9)]
        ok = all(counts[n - 1] == 1 - traces[n] + p ** n for n in range(1, 9))
        print("E = %s over F_%d: a_p = %d; #E(F_{p^n}) = 1 - (alpha^n + beta^n) + p^n for n = 1..8: %s;  counts %s" % (coeffs, p, a, ok, counts[:4]))

פלט:

    E = [1, 1] over F_5: a_p = -3; #E(F_{p^n}) = 1 - (alpha^n + beta^n) + p^n for n = 1..8: True;  counts [9, 27, 108, 675]
    E = [0, 3] over F_7: a_p = -5; #E(F_{p^n}) = 1 - (alpha^n + beta^n) + p^n for n = 1..8: True;  counts [13, 39, 364, 2379]
    E = [1, 0, 1, 0, 1] over F_2: a_p = 1; #E(F_{p^n}) = 1 - (alpha^n + beta^n) + p^n for n = 1..8: True;  counts [2, 8, 14, 16]
    E = [0, 0, 0, -1, 1] over F_3: a_p = -3; #E(F_{p^n}) = 1 - (alpha^n + beta^n) + p^n for n = 1..8: True;  counts [7, 7, 28, 91]

## ראו גם

- [השערות וייל](%D7%94%D7%A9%D7%A2%D7%A8%D7%95%D7%AA%20%D7%95%D7%99%D7%99%D7%9C.md)
- [פרובניוס אריתמטי וגאומטרי](%D7%A4%D7%A8%D7%95%D7%91%D7%A0%D7%99%D7%95%D7%A1%20%D7%90%D7%A8%D7%99%D7%AA%D7%9E%D7%98%D7%99%20%D7%95%D7%92%D7%90%D7%95%D7%9E%D7%98%D7%A8%D7%99.md)

## הערות שוליים




---
**בקורס:** [שיעור 22: פונקציות זטא גאומטריות – ספירת נקודות, מסלולים וגרפים](../course/22-%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%95%D7%AA-%D7%96%D7%98%D7%90-%D7%92%D7%90%D7%95%D7%9E%D7%98%D7%A8%D7%99%D7%95%D7%AA.md) · [שיעור 22: פונקציות זטא גאומטריות: ספירת נקודות, מסלולים וגרפים](../course/22-%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%95%D7%AA-%D7%96%D7%98%D7%90-%D7%92%D7%90%D7%95%D7%9E%D7%98%D7%A8%D7%99%D7%95%D7%AA.md)


---
קטגוריות: [מספרים p-אדיים](../categories/%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D%20p-%D7%90%D7%93%D7%99%D7%99%D7%9D.md)


---
<sub>מבוסס על הערך [P-adic cohomology](https://en.wikipedia.org/wiki/P-adic_cohomology) בוויקיפדיה האנגלית ([היסטוריית העריכות ומחברים](https://en.wikipedia.org/w/index.php?title=P-adic_cohomology&action=history)). התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/%D7%A7%D7%95%D7%94%D7%95%D7%9E%D7%95%D7%9C%D7%95%D7%92%D7%99%D7%94%20p-%D7%90%D7%93%D7%99%D7%AA.wiki)</sub>
