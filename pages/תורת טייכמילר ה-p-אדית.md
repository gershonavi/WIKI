# תורת טייכמילר ה-p-אדית

ב[מתמטיקה](https://he.wikipedia.org/wiki/%D7%9E%D7%AA%D7%9E%D7%98%D7%99%D7%A7%D7%94), **תורת טייכמילר ה-p-אדית** (באנגלית: **p-adic Teichmüller theory**) מתארת את ה"האחדה" (uniformization) של עקומים $`p`$-אדיים ושל מרחבי המודולים שלהם, ומכלילה את תורת טייכמילר הרגילה, המתארת את ההאחדה של [משטחי רימן](https://he.wikipedia.org/wiki/%D7%9E%D7%A9%D7%98%D7%97_%D7%A8%D7%99%D7%9E%D7%9F) ושל מרחבי המודולים שלהם. את התורה הציג ופיתח שיניצ'י מוצ'יזוקי.[^1][^2]

הבעיה הראשונה היא לנסח מחדש את ההאחדה הפוקסיאנית של משטח רימן מרוכב (איזומורפיזם מ[חצי המישור העליון](%D7%97%D7%A6%D7%99%20%D7%94%D7%9E%D7%99%D7%A9%D7%95%D7%A8%20%D7%94%D7%A2%D7%9C%D7%99%D7%95%D7%9F.md) למרחב הכיסוי האוניברסלי של המשטח) בדרך שיש לה משמעות גם לעקומים $`p`$-אדיים. קיום של האחדה פוקסיאנית שקול לקיום של **אגד ילידי** (indigenous bundle) קנוני מעל משטח רימן: האגד הילידי היחיד שאינווריאנטי תחת [הצמדה מרוכבת](https://he.wikipedia.org/wiki/%D7%A6%D7%9E%D7%95%D7%93_%D7%9E%D7%A8%D7%95%D7%9B%D7%91) ושהצגת המונודרומיה שלו קוואזי-פוקסיאנית (ולכן, בשילוב שני התנאים, פוקסיאנית). אגד ילידי הוא אגד של ישרים פרויקטיביים ($`\mathbb P^1`$-אגד) עם קשר, המקיים תנאי טרנסוורסליות מסוים, ולא אגד קווי.[^3]

בעקומים $`p`$-אדיים, האנלוג של ההצמדה המרוכבת הוא [אנדומורפיזם פרובניוס](%D7%A4%D7%A8%D7%95%D7%91%D7%A0%D7%99%D7%95%D7%A1%20%D7%90%D7%A8%D7%99%D7%AA%D7%9E%D7%98%D7%99%20%D7%95%D7%92%D7%90%D7%95%D7%9E%D7%98%D7%A8%D7%99.md), והאנלוג של התנאי הקוואזי-פוקסיאני הוא תנאי שלמות על האגד הילידי. לכן בתורת טייכמילר ה-$`p`$-אדית, האנלוג ה-$`p`$-אדי של ההאחדה הפוקסיאנית של תורת טייכמילר הוא חקר האגדים הילידיים השלמים והאינווריאנטיים תחת פרובניוס.

המקרה הבסיסי הוא של עקומים **רגילים** (ordinary). בגנוס 1 הוא מתאים לתורה של סר וטייט: עקום אליפטי רגיל מעל שדה סופי (כלומר, לא [על-סינגולרי](%D7%A2%D7%A7%D7%95%D7%9D%20%D7%90%D7%9C%D7%99%D7%A4%D7%98%D7%99%20%D7%A2%D7%9C-%D7%A1%D7%99%D7%A0%D7%92%D7%95%D7%9C%D7%A8%D7%99.md)) יש הרמה קנונית ל-$`\mathbb Z_p`$, שאליה מורם גם הפרובניוס. מוצ'יזוקי בנה הרמות קנוניות מסוג זה לעקומים רגילים מגנוס גבוה יותר.

## קוד

הקוד עוסק במקרה של גנוס 1. עקום אליפטי $`y^2 = f(x)`$ מעל $`\mathbb F_p`$ הוא רגיל אם ורק אם אינווריאנט הסה שלו, המקדם של $`x^{p-1}`$ ב-$`f(x)^{(p-1)/2}`$, שונה מאפס. הקוד סופר את אינווריאנטי j העל-סינגולריים בעזרת משפחת לז'נדר $`y^2 = x(x-1)(x-\lambda)`$ מעל $`\mathbb F_{p^2}`$, ומשווה לנוסחה של דויירינג, $`\lfloor p/12\rfloor + (0, 1, 1, 2)`$ לפי $`p \bmod 12 = 1, 5, 7, 11`$. אחר כך הוא בודק שהעקום $`y^2 = x^3 - x`$, בעל כפל מרוכב ב-$`\mathbb Z[i]`$, רגיל בדיוק כאשר $`p \equiv 1 \pmod 4`$.

    # Genus-1 shadow of "ordinary p-adic curves": an elliptic curve E: y^2 = f(x) over F_p is ordinary iff its Hasse invariant
    # (the coefficient of x^{p-1} in f(x)^{(p-1)/2}) is nonzero; otherwise it is supersingular.  Ordinary curves have a
    # canonical Frobenius-compatible lift (Serre-Tate), the model that Mochizuki's theory generalizes to higher genus.
    # Deuring: the number of supersingular j-invariants in F_pbar is floor(p/12) + (0, 1, 1, 2) for p = 1, 5, 7, 11 mod 12.
    from cypari2 import Pari
    pari = Pari()

    def hasse(a, b, p):
        f = pari('Mod(1,%d)*(x^3 + %d*x + %d)^%d' % (p, a, b, (p - 1) // 2))
        return int(pari.lift(pari.polcoef(f, p - 1)))

    def ss_count(p):
        """number of supersingular j-invariants, via the Legendre family over F_{p^2}"""
        x = pari('x')
        H = sum(pari.binomial((p - 1) // 2, i) ** 2 * x ** i for i in range((p - 1) // 2 + 1))   # Hasse poly in lambda
        # supersingular Legendre curves y^2 = x(x-1)(x-lambda) are the roots of H (Igusa); all lie in F_{p^2}
        F = pari.ffgen(pari.ffinit(p, 2), 't')
        js = set()
        for u in range(p):
            for v in range(p):
                lam = u + v * F
                if lam == 0 or lam == 1:
                    continue
                if pari.subst(H, x, lam) == 0:
                    j = 256 * (lam ** 2 - lam + 1) ** 3 / (lam ** 2 * (lam - 1) ** 2)
                    js.add(str(j))
        return len(js)

    for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        deuring = p // 12 + {1: 0, 5: 1, 7: 1, 11: 2}[p % 12]
        print("p = %2d: supersingular j-invariants = %d, Deuring's formula %d" % (p, ss_count(p), deuring))

    print("\nE: y^2 = x^3 - x (CM by Z[i]): ordinary exactly when p = 1 mod 4")
    print("   ", [(p, "ordinary" if hasse(-1, 0, p) else "supersingular") for p in (5, 7, 11, 13, 17, 19, 23, 29)])

פלט:

    p =  5: supersingular j-invariants = 1, Deuring's formula 1
    p =  7: supersingular j-invariants = 1, Deuring's formula 1
    p = 11: supersingular j-invariants = 2, Deuring's formula 2
    p = 13: supersingular j-invariants = 1, Deuring's formula 1
    p = 17: supersingular j-invariants = 2, Deuring's formula 2
    p = 19: supersingular j-invariants = 2, Deuring's formula 2
    p = 23: supersingular j-invariants = 3, Deuring's formula 3
    p = 29: supersingular j-invariants = 3, Deuring's formula 3
    p = 31: supersingular j-invariants = 3, Deuring's formula 3
    p = 37: supersingular j-invariants = 3, Deuring's formula 3

    E: y^2 = x^3 - x (CM by Z[i]): ordinary exactly when p = 1 mod 4
        [(5, 'ordinary'), (7, 'supersingular'), (11, 'supersingular'), (13, 'ordinary'), (17, 'ordinary'), (19, 'supersingular'), (23, 'supersingular'), (29, 'ordinary')]

## ראו גם

- [תורת טייכמילר הבין-אוניברסלית](%D7%AA%D7%95%D7%A8%D7%AA%20%D7%98%D7%99%D7%99%D7%9B%D7%9E%D7%99%D7%9C%D7%A8%20%D7%94%D7%91%D7%99%D7%9F-%D7%90%D7%95%D7%A0%D7%99%D7%91%D7%A8%D7%A1%D7%9C%D7%99%D7%AA.md)
- [חבורה פוקסיאנית](%D7%97%D7%91%D7%95%D7%A8%D7%94%20%D7%A4%D7%95%D7%A7%D7%A1%D7%99%D7%90%D7%A0%D7%99%D7%AA.md)
- [עקום אליפטי על-סינגולרי](%D7%A2%D7%A7%D7%95%D7%9D%20%D7%90%D7%9C%D7%99%D7%A4%D7%98%D7%99%20%D7%A2%D7%9C-%D7%A1%D7%99%D7%A0%D7%92%D7%95%D7%9C%D7%A8%D7%99.md)

## הערות שוליים



[^1]: <span dir="ltr">S. Mochizuki, A theory of ordinary p-adic curves, Publications of the Research Institute for Mathematical Sciences 32 (1996), 957–1152.</span>

[^2]: <span dir="ltr">S. Mochizuki, Foundations of p-adic Teichmüller Theory, AMS/IP Studies in Advanced Mathematics 11, American Mathematical Society, 1999.</span>

[^3]: בערך האנגלי מדובר בהמשך על "תנאי שלמות על **האגד הקווי** הילידי". אגדים ילידיים (במובן של גונינג ושל מוצ'יזוקי) הם $`\mathbb P^1`$-אגדים, או אגדים וקטוריים מדרגה 2 עד כדי טנזור באגד קווי, עם קשר; הם אינם אגדים קוויים.


---
**בקורס:** [שיעור 20: עקומים אליפטיים](../course/20-%D7%A2%D7%A7%D7%95%D7%9E%D7%99%D7%9D-%D7%90%D7%9C%D7%99%D7%A4%D7%98%D7%99%D7%99%D7%9D.md)


---
קטגוריות: [מספרים p-אדיים](../categories/%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D%20p-%D7%90%D7%93%D7%99%D7%99%D7%9D.md)


---
<sub>מבוסס על הערך [P-adic Teichmüller theory](https://en.wikipedia.org/wiki/P-adic_Teichm%C3%BCller_theory) בוויקיפדיה האנגלית ([היסטוריית העריכות ומחברים](https://en.wikipedia.org/w/index.php?title=P-adic_Teichm%C3%BCller_theory&action=history)). התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/%D7%AA%D7%95%D7%A8%D7%AA%20%D7%98%D7%99%D7%99%D7%9B%D7%9E%D7%99%D7%9C%D7%A8%20%D7%94-p-%D7%90%D7%93%D7%99%D7%AA.wiki)</sub>
