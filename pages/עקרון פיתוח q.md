# עקרון פיתוח q

ב[מתמטיקה](https://he.wikipedia.org/wiki/%D7%9E%D7%AA%D7%9E%D7%98%D7%99%D7%A7%D7%94), **עקרון פיתוח q** (באנגלית: **q-expansion principle**) קובע שלתבנית מודולרית $`f`$ יש מקדמים במודול $`M`$ אם פיתוח ה-q שלה בכמות מספקת של חודים "דומה" לפיתוח ה-q של תבנית מודולרית $`g`$ עם מקדמים ב-$`M`$. העיקרון הוצג על ידי ניקולס כץ ב-1973.[^1]

## ניסוח

בתורה של כץ, תבנית מודולרית מרמה $`N`$ מעל חוג $`R`$ (שבו $`N`$ הפיך) היא כלל המצמיד ערך לכל עקום אליפטי עם מבנה רמה מעל כל $`R`$-אלגברה, ולכל תבנית יש פיתוח q בעקום טייט $`\mathrm{Tate}(q)`$. עקרון פיתוח q אומר:

1.  **יחידות**: אם הפיתוח של $`f`$ מתאפס בחוד אחד על כל רכיב קשירות של עקום המודולים, אז $`f=0`$.
2.  **ירידה**: אם $`R_0\subseteq R`$, ו-$`f`$ תבנית מעל $`R`$ שפיתוח ה-q שלה (בחוד אחד על כל רכיב) הוא בעל מקדמים ב-$`R_0`$, אז $`f`$ מוגדרת מעל $`R_0`$. באופן כללי יותר, מקדמים בתת-מודול $`M`$ גוררים ש-$`f`$ שייכת למודול התבניות עם מקדמים ב-$`M`$.

כך שאלות על שדה ההגדרה או על שלמות של תבנית, ועל קונגרואנציות בין תבניות, מצטמצמות לשאלות על המקדמים.

## שימושים

העיקרון הוא נקודת המוצא לתורת [התבניות המודולריות ה-p-אדיות](%D7%AA%D7%91%D7%A0%D7%99%D7%AA%20%D7%9E%D7%95%D7%93%D7%95%D7%9C%D7%A8%D7%99%D7%AA%20p-%D7%90%D7%93%D7%99%D7%AA.md) של כץ ושל סר: הוא מאפשר להגדיר את שלמות התבניות דרך פיתוחי q, ולהשוות תבניות ממשקלים שונים מודולו $`p`$. דוגמה מרכזית היא אינווריאנט האסה: טור אייזנשטיין $`E_{p-1}`$ מקיים $`E_{p-1}\equiv1\pmod p`$ כפיתוח q (לפי משפט פון שטאוט–קלאוזן), ומייצג את אינווריאנט האסה; לכן $`f`$ ו-$`fE_{p-1}`$ קונגרואנטיות מודולו $`p`$ אף שמשקליהן שונים.

## בדיקה

הקוד מראה ש-$`E_4,E_6`$ בעלי פיתוחים שלמים, ש-$`E_4^3-E_6^2`$ מתחלק ב-1728 מקדם-מקדם (ולכן $`\Delta=(E_4^3-E_6^2)/1728`$ בעלת פיתוח שלם — ולפי העיקרון היא תבנית מעל $`\mathbb Z`$), ש-$`E_{p-1}\equiv1`$ ו-$`\Delta E_{p-1}\equiv\Delta\pmod p`$ עבור $`p=5,7,11,13`$, ושפיתוח $`j=E_4^3/\Delta=q^{-1}+744+196884q+\cdots`$ שלם.

## קוד

    # The q-expansion principle in action: properties of modular forms (integrality, congruences) can be read off and
    # transported through q-expansions.
    from fractions import Fraction as F
    from sympy import bernoulli, divisors
    N = 40
    sigma = lambda k, n: sum(d ** k for d in divisors(n))
    def E(k):
        c = F(-2 * k) / F(str(bernoulli(k)))
        return [F(1)] + [c * sigma(k - 1, n) for n in range(1, N + 1)]
    def mul(a, b):
        return [sum(a[i] * b[n - i] for i in range(n + 1)) for n in range(N + 1)]
    E4, E6 = E(4), E(6)
    integral = lambda f: all(x.denominator == 1 for x in f)
    print("E_4 and E_6 have integer q-expansions:", integral(E4), integral(E6))
    D1728 = [x - y for x, y in zip(mul(mul(E4, E4), E4), mul(E6, E6))]
    Delta = [x / 1728 for x in D1728]
    print("E_4^3 - E_6^2 is divisible by 1728 coefficientwise, so Delta = (E_4^3 - E_6^2)/1728 has integer coefficients:", integral(Delta))
    print("Delta =", [int(x) for x in Delta[:8] ], "...  (Ramanujan's tau)")
    # the Hasse invariant: E_{p-1} = 1 (mod p) as q-expansions, although E_{p-1} - 1 is not a modular form of any weight;
    # hence f and f * E_{p-1} are congruent mod p in different weights (k and k + p - 1)
    for p in (5, 7, 11, 13):
        Ep = E(p - 1)
        cong = all(x.denominator % p != 0 and (x - (1 if i == 0 else 0)).numerator % p == 0 for i, x in enumerate(Ep))
        DE = mul(Delta, Ep)
        print("p = %2d: E_%d = 1 (mod %d): %s;  Delta * E_%d = Delta (mod %d): %s" % (p, p - 1, p, cong, p - 1, p,
              all((x - y).numerator % p == 0 for x, y in zip(DE, Delta))))
    # j = E_4^3 / Delta = q^{-1} + 744 + 196884 q + ...: integrality of the q-expansion of a quotient
    inv = [F(0)] * (N + 1)                     # 1/(Delta/q) as a power series
    Dq = Delta[1:] + [F(0)]
    inv[0] = 1 / Dq[0]
    for n in range(1, N):
        inv[n] = -sum(Dq[i] * inv[n - i] for i in range(1, n + 1)) / Dq[0]
    j = mul(mul(mul(E4, E4), E4), inv)         # coefficients of q * j
    print("q*j(q) =", [int(x) for x in j[:5] ], "... integral:", integral(j[:N - 1]))

פלט:

    E_4 and E_6 have integer q-expansions: True True
    E_4^3 - E_6^2 is divisible by 1728 coefficientwise, so Delta = (E_4^3 - E_6^2)/1728 has integer coefficients: True
    Delta = [0, 1, -24, 252, -1472, 4830, -6048, -16744] ...  (Ramanujan's tau)
    p =  5: E_4 = 1 (mod 5): True;  Delta * E_4 = Delta (mod 5): True
    p =  7: E_6 = 1 (mod 7): True;  Delta * E_6 = Delta (mod 7): True
    p = 11: E_10 = 1 (mod 11): True;  Delta * E_10 = Delta (mod 11): True
    p = 13: E_12 = 1 (mod 13): True;  Delta * E_12 = Delta (mod 13): True
    q*j(q) = [1, 744, 196884, 21493760, 864299970] ... integral: True

## ראו גם

- [טור אייזנשטיין](https://he.wikipedia.org/wiki/%D7%98%D7%95%D7%A8_%D7%90%D7%99%D7%99%D7%96%D7%A0%D7%A9%D7%98%D7%99%D7%99%D7%9F)
- [אינווריאנט j](%D7%90%D7%99%D7%A0%D7%95%D7%95%D7%A8%D7%99%D7%90%D7%A0%D7%98%20j.md)

## הערות שוליים



[^1]: <span dir="ltr">N. M. Katz, p-adic properties of modular schemes and modular forms, in: Modular Functions of One Variable III (Antwerp, 1972), Lecture Notes in Mathematics 350, Springer, Berlin–New York (1973), 69–190, Corollaries 1.6.2 and 1.12.2.</span>


---
**בקורס:** [שיעור 21: תבניות מודולריות](../course/21-%D7%AA%D7%91%D7%A0%D7%99%D7%95%D7%AA-%D7%9E%D7%95%D7%93%D7%95%D7%9C%D7%A8%D7%99%D7%95%D7%AA.md)


---
קטגוריות: [תבניות מודולריות](../categories/%D7%AA%D7%91%D7%A0%D7%99%D7%95%D7%AA%20%D7%9E%D7%95%D7%93%D7%95%D7%9C%D7%A8%D7%99%D7%95%D7%AA.md)


---
<sub>מבוסס על הערך [Q-expansion principle](https://en.wikipedia.org/wiki/Q-expansion_principle) בוויקיפדיה האנגלית ([היסטוריית העריכות ומחברים](https://en.wikipedia.org/w/index.php?title=Q-expansion_principle&action=history)). התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/%D7%A2%D7%A7%D7%A8%D7%95%D7%9F%20%D7%A4%D7%99%D7%AA%D7%95%D7%97%20q.wiki)</sub>
