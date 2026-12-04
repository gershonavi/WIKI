# אינווריאנט u

ב[מתמטיקה](https://he.wikipedia.org/wiki/%D7%9E%D7%AA%D7%9E%D7%98%D7%99%D7%A7%D7%94), **האינווריאנט האוניברסלי** או **אינווריאנט u** (באנגלית: **u-invariant**) של שדה מתאר את מבנה ה[תבניות הריבועיות](https://he.wikipedia.org/wiki/%D7%AA%D7%91%D7%A0%D7%99%D7%AA_%D7%A8%D7%99%D7%91%D7%95%D7%A2%D7%99%D7%AA) מעל השדה.[^1]

האינווריאנט האוניברסלי $`u(F)`$ של שדה $`F`$ הוא הממד הגדול ביותר של מרחב ריבועי אנאיזוטרופי מעל $`F`$, או $`\infty`$ אם אין כזה. מכיוון שבשדות ממשיים פורמלית (ראו [שדה סדור](https://he.wikipedia.org/wiki/%D7%A9%D7%93%D7%94_%D7%A1%D7%93%D7%95%D7%A8)) יש תבניות אנאיזוטרופיות (סכומי ריבועים) בכל ממד, האינווריאנט מעניין רק בשדות אחרים. ניסוח שקול: $`u`$ הוא המספר הקטן ביותר כך שכל תבנית ממימד גדול מ-$`u`$ [איזוטרופית](%D7%AA%D7%91%D7%A0%D7%99%D7%AA%20%D7%A8%D7%99%D7%91%D7%95%D7%A2%D7%99%D7%AA%20%D7%90%D7%99%D7%96%D7%95%D7%98%D7%A8%D7%95%D7%A4%D7%99%D7%AA.md), או כך שכל תבנית ממימד $`u`$ לפחות אוניברסלית.

## דוגמאות

- עבור המספרים המרוכבים $`u(\mathbb C)=1`$.
- אם $`F`$ סגור ריבועית, $`u(F)=1`$.
- לשדה הפונקציות של עקום אלגברי מעל שדה סגור אלגברית $`u\le2`$; זה נובע ממשפט צנג, שלפיו שדה כזה [כמעט סגור אלגברית](%D7%A9%D7%93%D7%94%20%D7%9B%D7%9E%D7%A2%D7%98%20%D7%A1%D7%92%D7%95%D7%A8%20%D7%90%D7%9C%D7%92%D7%91%D7%A8%D7%99%D7%AA.md).
- אם $`F`$ [שדה גלובלי](https://he.wikipedia.org/wiki/%D7%A9%D7%93%D7%94_%D7%92%D7%9C%D7%95%D7%91%D7%9C%D7%99) או מקומי שאינו ממשי, או באופן כללי יותר [שדה מקושר](%D7%A9%D7%93%D7%94%20%D7%9E%D7%A7%D7%95%D7%A9%D7%A8.md), אז $`u(F)`$ הוא 1, 2, 4 או 8.

## תכונות

- אם $`F`$ אינו ממשי פורמלית ומאפיינו אינו 2, אז $`u(F)`$ לכל היותר $`q(F)=|F^*/F^{*2}|`$, האינדקס של הריבועים בחבורה הכפלית של $`F`$.
- $`u(F)`$ אינו יכול לקבל את הערכים 3, 5 או 7. יש שדות עם $`u=6`$ (מרקורייב; ראו לאם 1989) ועם $`u=9`$ (איז'בולדין 2001).
- [מרקורייב](https://he.wikipedia.org/wiki/%D7%90%D7%9C%D7%9B%D7%A1%D7%A0%D7%93%D7%A8_%D7%9E%D7%A8%D7%A7%D7%95%D7%A8%D7%99%D7%99%D7%91) הראה שכל מספר זוגי הוא ערך של $`u(F)`$ עבור שדה $`F`$ כלשהו.
- אלכסנדר וישיק הוכיח שיש שדות עם אינווריאנט u השווה ל-$`2^r+1`$ לכל $`r>3`$.[^2]
- האינווריאנט חסום בהרחבות ממעלה סופית: אם $`E/F`$ הרחבה ממעלה $`n`$, אז $`u(E)\le\frac{n+1}2u(F)`$. עבור הרחבות ריבועיות $`u(F)-2\le u(E)\le\frac32u(F)`$, וכל הערכים בטווח מתקבלים.

## האינווריאנט הכללי

מכיוון שאינווריאנט u אינו מעניין במיוחד בשדות ממשיים פורמלית, מגדירים אינווריאנט u כללי כממד המקסימלי של תבנית אנאיזוטרופית בתת-חבורת הפיתול של [חוג ויט](https://he.wikipedia.org/wiki/%D7%97%D7%95%D7%92_%D7%95%D7%99%D7%98) של $`F`$, או $`\infty`$ אם אין כזה. בשדות שאינם ממשיים פורמלית חוג ויט הוא חבורת פיתול, ולכן ההגדרה מתלכדת עם הקודמת. בשדה ממשי פורמלית האינווריאנט הכללי זוגי או $`\infty`$.

- $`u(F)\le1`$ אם ורק אם $`F`$ [שדה פיתגורי](https://he.wikipedia.org/wiki/%D7%A9%D7%93%D7%94_%D7%A4%D7%99%D7%AA%D7%92%D7%95%D7%A8%D7%99).

## בדיקה מספרית

הקוד מחשב את $`u(\mathbb F_p)=2`$ (יש תבנית בינארית אנאיזוטרופית, וכל תבנית בשלושה משתנים איזוטרופית) ואת $`u(\mathbb Q_p)=4`$ עבור $`p=3,5`$: הוא מוצא את התבניות הקווטרנריות האנאיזוטרופיות עד כדי מחלקות ריבועים (למשל $`\langle1,2,5,10\rangle`$ מעל $`\mathbb Q_5`$) ומוודא שכל תבנית ב-5 משתנים איזוטרופית, בעזרת הקריטריון: $`f_0+pf_1`$, עם $`f_0,f_1`$ אלכסוניות במקדמים יחידות, איזוטרופית אם ורק אם $`f_0`$ או $`f_1`$ איזוטרופית מודולו $`p`$. בשני המקרים $`u=q`$.

## קוד

    # u-invariants: u(F_p) = 2, u(Q_p) = 4 for odd p, and the bound u(F) <= q(F) = |F^* / F^*2|.
    import itertools

    def isotropic_Fp(coeffs, p):
        return any(sum(c * x * x for c, x in zip(coeffs, v)) % p == 0 for v in itertools.product(range(p), repeat=len(coeffs)) if any(v))
    for p in (3, 5, 7, 11):
        ns = next(a for a in range(2, p) if pow(a, (p - 1) // 2, p) == p - 1)
        classes = (1, ns)                                         # F_p^* / F_p^*2 has 2 elements: q(F_p) = 2
        aniso2 = [c for c in itertools.product(classes, repeat=2) if not isotropic_Fp(c, p)]
        iso3 = all(isotropic_Fp(c, p) for c in itertools.product(classes, repeat=3))
        print("F_%d: q = 2, anisotropic binary forms (up to square classes): %s, all ternary forms isotropic: %s  =>  u = 2" % (p, aniso2, iso3))

    def isotropic_Qp(coeffs, p):
        """diagonal form sum a_i x_i^2 over Q_p, p odd, each a_i = unit or p * unit (square classes 1, n, p, pn).
        Write it as f0 + p f1 with f0, f1 unit diagonal forms; it is isotropic iff f0 or f1 has a nontrivial zero mod p
        (Hensel lifts it), or ... the standard criterion: isotropic iff f0 or f1 is isotropic over F_p."""
        f0 = [c for c in coeffs if c % p]; f1 = [c // p for c in coeffs if c % p == 0]
        return (len(f0) > 0 and isotropic_Fp(f0, p)) or (len(f1) > 0 and isotropic_Fp(f1, p))
    def isotropic_brute(coeffs, p, k=2):
        """search for a primitive zero mod p^k (necessary condition for isotropy)"""
        M = p ** k
        return any(sum(c * x * x for c, x in zip(coeffs, v)) % M == 0 for v in itertools.product(range(M), repeat=len(coeffs)) if any(x % p for x in v))
    for p in (3, 5):
        ns = next(a for a in range(2, p) if pow(a, (p - 1) // 2, p) == p - 1)
        classes = (1, ns, p, p * ns)                              # q(Q_p) = 4
        forms4 = list(itertools.combinations_with_replacement(classes, 4))
        an4 = [c for c in forms4 if not isotropic_Qp(c, p)]
        agree = all(isotropic_Qp(c, p) == isotropic_brute(c, p) for c in itertools.combinations_with_replacement(classes, 3))
        iso5 = all(isotropic_Qp(c, p) for c in itertools.combinations_with_replacement(classes, 5))
        print("Q_%d: q = 4; anisotropic quaternary forms: %s; all forms in 5 variables isotropic: %s  =>  u = 4; criterion agrees with search mod p^2 on ternary forms: %s"
              % (p, an4, iso5, agree))
    print("u(Q_p) = 4 = q(Q_p) for odd p (for Q_2, q = 8 while u = 4; not checked here)")

פלט:

    F_3: q = 2, anisotropic binary forms (up to square classes): [(1, 1), (2, 2)], all ternary forms isotropic: True  =>  u = 2
    F_5: q = 2, anisotropic binary forms (up to square classes): [(1, 2), (2, 1)], all ternary forms isotropic: True  =>  u = 2
    F_7: q = 2, anisotropic binary forms (up to square classes): [(1, 1), (3, 3)], all ternary forms isotropic: True  =>  u = 2
    F_11: q = 2, anisotropic binary forms (up to square classes): [(1, 1), (2, 2)], all ternary forms isotropic: True  =>  u = 2
    Q_3: q = 4; anisotropic quaternary forms: [(1, 1, 3, 3), (1, 1, 6, 6), (2, 2, 3, 3), (2, 2, 6, 6)]; all forms in 5 variables isotropic: True  =>  u = 4; criterion agrees with search mod p^2 on ternary forms: True
    Q_5: q = 4; anisotropic quaternary forms: [(1, 2, 5, 10)]; all forms in 5 variables isotropic: True  =>  u = 4; criterion agrees with search mod p^2 on ternary forms: True
    u(Q_p) = 4 = q(Q_p) for odd p (for Q_2, q = 8 while u = 4; not checked here)

## ראו גם

- [תבנית ריבועית איזוטרופית](%D7%AA%D7%91%D7%A0%D7%99%D7%AA%20%D7%A8%D7%99%D7%91%D7%95%D7%A2%D7%99%D7%AA%20%D7%90%D7%99%D7%96%D7%95%D7%98%D7%A8%D7%95%D7%A4%D7%99%D7%AA.md)
- [שדה כמעט סגור אלגברית](%D7%A9%D7%93%D7%94%20%D7%9B%D7%9E%D7%A2%D7%98%20%D7%A1%D7%92%D7%95%D7%A8%20%D7%90%D7%9C%D7%92%D7%91%D7%A8%D7%99%D7%AA.md)
- [דרגת צנג](%D7%93%D7%A8%D7%92%D7%AA%20%D7%A6%D7%A0%D7%92.md)

## הערות שוליים



[^1]: <span dir="ltr">T. Y. Lam, Introduction to Quadratic Forms over Fields, Graduate Studies in Mathematics 67, AMS (2005), ch. XI; A. R. Rajwade, Squares, LMS Lecture Note Series 171, Cambridge University Press (1993); R. Elman, N. Karpenko, A. Merkurjev, The Algebraic and Geometric Theory of Quadratic Forms, AMS Colloquium Publications 56 (2008).</span>

[^2]: <span dir="ltr">T. Y. Lam, Fields of u-invariant 6 after A. Merkurjev, in: Ring Theory 1989, Israel Math. Conf. Proc. 1 (1989), 12–30; O. T. Izhboldin, Fields of u-invariant 9, Annals of Mathematics 154 (2001), 529–587; A. Vishik, Fields of u-invariant 2^r + 1, in: Algebra, Arithmetic, and Geometry, Progress in Mathematics 270, Birkhäuser (2009), 661–685.</span>


---
**בקורס:** [שיעור 8: משוואות דיופנטיות וסכומי ריבועים](../course/08-%D7%9E%D7%A9%D7%95%D7%95%D7%90%D7%95%D7%AA-%D7%93%D7%99%D7%95%D7%A4%D7%A0%D7%98%D7%99%D7%95%D7%AA.md)


---
קטגוריות: [תבניות ריבועיות](../categories/%D7%AA%D7%91%D7%A0%D7%99%D7%95%D7%AA%20%D7%A8%D7%99%D7%91%D7%95%D7%A2%D7%99%D7%95%D7%AA.md)


---
<sub>מבוסס על הערך [U-invariant](https://en.wikipedia.org/wiki/U-invariant) בוויקיפדיה האנגלית ([היסטוריית העריכות ומחברים](https://en.wikipedia.org/w/index.php?title=U-invariant&action=history)). התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/%D7%90%D7%99%D7%A0%D7%95%D7%95%D7%A8%D7%99%D7%90%D7%A0%D7%98%20u.wiki)</sub>
