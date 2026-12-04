# ישר ה-j

בחקר האריתמטיקה של [עקומים אליפטיים](https://he.wikipedia.org/wiki/%D7%A2%D7%A7%D7%95%D7%9D_%D7%90%D7%9C%D7%99%D7%A4%D7%98%D7%99), **ישר ה-j** (באנגלית: **j-line**) מעל חוג $`R`$ הוא סכמת המודולים הגסה (coarse moduli scheme) של בעיית המודולים השולחת חוג $`R`$ לקבוצת מחלקות האיזומורפיזם של עקומים אליפטיים מעל $`R`$. מכיוון ששני עקומים אליפטיים מעל שדה סגור אלגברית (למשל מעל המספרים המרוכבים) איזומורפיים אם ורק אם [אינווריאנטי ה-j](%D7%90%D7%99%D7%A0%D7%95%D7%95%D7%A8%D7%99%D7%90%D7%A0%D7%98%20j.md) שלהם שווים, המרחב האפיני $`\mathbb A^1_j`$ המפרמטר את אינווריאנטי ה-j הוא מרחב מודולים גס. אבל הוא אינו מרחב מודולים עדין, בגלל קיומם של עקומים אליפטיים בעלי אוטומורפיזמים, ולכן יש צורך לבנות את [מחסנית המודולים של עקומים אליפטיים](%D7%9E%D7%97%D7%A1%D7%A0%D7%99%D7%AA%20%D7%94%D7%9E%D7%95%D7%93%D7%95%D7%9C%D7%99%D7%9D%20%D7%A9%D7%9C%20%D7%A2%D7%A7%D7%95%D7%9E%D7%99%D7%9D%20%D7%90%D7%9C%D7%99%D7%A4%D7%98%D7%99%D7%99%D7%9D.md).

הקשר ל[תת-חבורת הקונגרואנציה](%D7%AA%D7%AA-%D7%97%D7%91%D7%95%D7%A8%D7%AA%20%D7%A7%D7%95%D7%A0%D7%92%D7%A8%D7%95%D7%90%D7%A0%D7%A6%D7%99%D7%94.md) $`\Gamma(1)`$ הוא[^1]

  
$`M([\Gamma(1)])=\mathrm{Spec}(R[j]).`$

כאן אינווריאנט ה-j מנורמל כך שלעקום עם $`j=0`$ יש [כפל מרוכב](%D7%9B%D7%A4%D7%9C%20%D7%9E%D7%A8%D7%95%D7%9B%D7%91.md) ב-$`\mathbb Z[\zeta_3]`$, ולעקום עם $`j=1728`$ כפל מרוכב ב-$`\mathbb Z[i]`$.

ישר ה-j נותן מערכת קואורדינטות על ה[עקום המודולרי הקלאסי](%D7%94%D7%A2%D7%A7%D7%95%D7%9D%20%D7%94%D7%9E%D7%95%D7%93%D7%95%D7%9C%D7%A8%D7%99%20%D7%94%D7%A7%D7%9C%D7%90%D7%A1%D7%99.md) מרמה 1, $`X(1)`$, האיזומורפי לישר הפרויקטיבי המרוכב $`\mathbb P^1_{/\mathbb C}`$.[^2]

## דוגמה: מעל שדה סופי

מעל שדה שאינו סגור אלגברית, לכל ערך של $`j`$ מתאימים כמה עקומים שאינם איזומורפיים מעל השדה (פיתולים), והם נעשים איזומורפיים רק מעל הסגור האלגברי. הקוד ממיין את העקומים $`y^2=x^3+ax+b`$ מעל $`\mathbb F_p`$ ($`(a,b)\sim(u^4a,u^6b)`$):

- לכל $`j\ne0,1728`$ יש בדיוק שני פיתולים;
- ל-$`j=0`$ יש 6 פיתולים כש-$`p\equiv1\pmod3`$ (האוטומורפיזמים $`\mu_6`$ מוגדרים מעל $`\mathbb F_p`$) ו-2 אחרת;
- ל-$`j=1728`$ יש 4 פיתולים כש-$`p\equiv1\pmod4`$ (האוטומורפיזמים $`\mu_4`$) ו-2 אחרת;

ולכן מספר מחלקות האיזומורפיזם הוא $`2p+6,\ 2p+2,\ 2p+4,\ 2p`$ כש-$`p\equiv1,5,7,11\pmod{12}`$. לעומת זאת, סכום $`1/|\mathrm{Aut}(E)|`$ על כל המחלקות הוא בדיוק $`p`$, מספר הנקודות של ישר ה-j מעל $`\mathbb F_p`$; זהו ביטוי לכך שישר ה-j הוא המרחב הגס של מחסנית שבה לכל נקודה משקל $`1/|\mathrm{Aut}|`$.

מעל המרוכבים, $`j(\tau)=1728E_4^3/(E_4^3-E_6^2)`$, והקוד מחשב $`j(i)=1728`$, $`j(e^{2\pi i/3})=0`$ ו-$`j\bigl((1+\sqrt{-7})/2\bigr)=-3375`$.

## קוד

    # The j-line: j classifies elliptic curves up to isomorphism over an algebraically closed field,
    # but over a non-closed field each j carries several twists, and curves with extra automorphisms
    # (j = 0, 1728) prevent A^1_j from being a fine moduli space.
    import cmath
    from fractions import Fraction as Fr

    def j_inv(a, b, p):
        """j = 1728 * 4a^3 / (4a^3 + 27b^2) for y^2 = x^3 + a x + b over F_p"""
        num = 1728 * 4 * a ** 3 % p; den = (4 * a ** 3 + 27 * b * b) % p
        return num * pow(den, -1, p) % p

    def classes(p):
        """isomorphism classes over F_p of curves y^2 = x^3 + a x + b ((a, b) ~ (u^4 a, u^6 b)), with automorphism group sizes"""
        curves = [(a, b) for a in range(p) for b in range(p) if (4 * a ** 3 + 27 * b * b) % p]
        seen, out = set(), []
        for a, b in curves:
            if (a, b) in seen: continue
            orbit = {(pow(u, 4, p) * a % p, pow(u, 6, p) * b % p) for u in range(1, p)}
            seen |= orbit
            aut = sum(1 for u in range(1, p) if (pow(u, 4, p) * a % p, pow(u, 6, p) * b % p) == (a, b))
            out.append(((a, b), j_inv(a, b, p), aut))
        return out
    for p in (5, 7, 11, 13, 17, 19, 23, 37):
        C = classes(p)
        per_j = {}
        for (ab, j, aut) in C: per_j.setdefault(j, []).append(aut)
        mass = sum(Fr(1, aut) for (_, _, aut) in C)
        print("p = %2d (p mod 12 = %2d): %3d classes (2p + %d), j values: %d, twists of j=0: %d, of j=1728: %d, others: %s; sum of 1/|Aut| = %s"
              % (p, p % 12, len(C), len(C) - 2 * p, len(per_j), len(per_j.get(0, [])), len(per_j.get(1728 % p, [])),
                 sorted({len(v) for j, v in per_j.items() if j not in (0, 1728 % p)}), mass))

    # the complex j-function: j(i) = 1728, j(rho) = 0 (rho = e^{2 pi i / 3}), from q-expansions
    def sigma(n, k): return sum(d ** k for d in range(1, n + 1) if n % d == 0)
    def j_of_tau(tau, terms=60):
        q = cmath.exp(2j * cmath.pi * tau)
        E4 = 1 + 240 * sum(sigma(n, 3) * q ** n for n in range(1, terms))
        E6 = 1 - 504 * sum(sigma(n, 5) * q ** n for n in range(1, terms))
        return 1728 * E4 ** 3 / (E4 ** 3 - E6 ** 2)
    rho = cmath.exp(2j * cmath.pi / 3)
    print("j(i) =", j_of_tau(1j), "; j(rho) =", abs(j_of_tau(rho)), "; j((1 + sqrt(-7))/2) =", j_of_tau((1 + cmath.sqrt(-7)) / 2), "(= -3375)")
    print("j(tau + 1) = j(tau), j(-1/tau) = j(tau) at tau = 0.3 + 1.1i:", abs(j_of_tau(0.3 + 1.1j) - j_of_tau(1.3 + 1.1j)) < 1e-6 * abs(j_of_tau(0.3 + 1.1j)),
          abs(j_of_tau(0.3 + 1.1j) - j_of_tau(-1 / (0.3 + 1.1j))) < 1e-6 * abs(j_of_tau(0.3 + 1.1j)))

פלט:

    p =  5 (p mod 12 =  5):  12 classes (2p + 2), j values: 5, twists of j=0: 2, of j=1728: 4, others: [2]; sum of 1/|Aut| = 5
    p =  7 (p mod 12 =  7):  18 classes (2p + 4), j values: 7, twists of j=0: 6, of j=1728: 2, others: [2]; sum of 1/|Aut| = 7
    p = 11 (p mod 12 = 11):  22 classes (2p + 0), j values: 11, twists of j=0: 2, of j=1728: 2, others: [2]; sum of 1/|Aut| = 11
    p = 13 (p mod 12 =  1):  32 classes (2p + 6), j values: 13, twists of j=0: 6, of j=1728: 4, others: [2]; sum of 1/|Aut| = 13
    p = 17 (p mod 12 =  5):  36 classes (2p + 2), j values: 17, twists of j=0: 2, of j=1728: 4, others: [2]; sum of 1/|Aut| = 17
    p = 19 (p mod 12 =  7):  42 classes (2p + 4), j values: 19, twists of j=0: 6, of j=1728: 2, others: [2]; sum of 1/|Aut| = 19
    p = 23 (p mod 12 = 11):  46 classes (2p + 0), j values: 23, twists of j=0: 2, of j=1728: 2, others: [2]; sum of 1/|Aut| = 23
    p = 37 (p mod 12 =  1):  80 classes (2p + 6), j values: 37, twists of j=0: 6, of j=1728: 4, others: [2]; sum of 1/|Aut| = 37
    j(i) = (1728+0j) ; j(rho) = 6.559055765081018e-43 ; j((1 + sqrt(-7))/2) = (-3374.9999999999977-4.930593493087921e-13j) (= -3375)
    j(tau + 1) = j(tau), j(-1/tau) = j(tau) at tau = 0.3 + 1.1i: True True

## ראו גם

- [אינווריאנט j](%D7%90%D7%99%D7%A0%D7%95%D7%95%D7%A8%D7%99%D7%90%D7%A0%D7%98%20j.md)
- [עקום מודולרי](%D7%A2%D7%A7%D7%95%D7%9D%20%D7%9E%D7%95%D7%93%D7%95%D7%9C%D7%A8%D7%99.md)
- [כפל מרוכב](%D7%9B%D7%A4%D7%9C%20%D7%9E%D7%A8%D7%95%D7%9B%D7%91.md)

## הערות שוליים



[^1]: <span dir="ltr">N. M. Katz, B. Mazur, Arithmetic Moduli of Elliptic Curves, Annals of Mathematics Studies 108, Princeton University Press (1985), p. 228.</span>

[^2]: <span dir="ltr">F. Q. Gouvêa, Deformations of Galois representations, in: Arithmetic Algebraic Geometry (Park City, UT, 1999), IAS/Park City Math. Ser. 9, AMS (2001), 233–406, p. 378.</span>


---
**בקורס:** [שיעור 20: עקומים אליפטיים](../course/20-%D7%A2%D7%A7%D7%95%D7%9E%D7%99%D7%9D-%D7%90%D7%9C%D7%99%D7%A4%D7%98%D7%99%D7%99%D7%9D.md)


---
קטגוריות: [עקומים אליפטיים](../categories/%D7%A2%D7%A7%D7%95%D7%9E%D7%99%D7%9D%20%D7%90%D7%9C%D7%99%D7%A4%D7%98%D7%99%D7%99%D7%9D.md)


---
<sub>מבוסס על הערך [J-line](https://en.wikipedia.org/wiki/J-line) בוויקיפדיה האנגלית ([היסטוריית העריכות ומחברים](https://en.wikipedia.org/w/index.php?title=J-line&action=history)). התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/%D7%99%D7%A9%D7%A8%20%D7%94-j.wiki)</sub>
