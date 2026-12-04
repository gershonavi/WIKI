# שורש יחידה מודולו n

ב[תורת המספרים](https://he.wikipedia.org/wiki/%D7%AA%D7%95%D7%A8%D7%AA_%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D), **שורש יחידה מסדר k מודולו n** (באנגלית: **Root of unity modulo n**), עבור שלמים חיוביים $`k,n\ge2`$, הוא [שורש יחידה](https://he.wikipedia.org/wiki/%D7%A9%D7%95%D7%A8%D7%A9_%D7%99%D7%97%D7%99%D7%93%D7%94) בחוג השלמים מודולו $`n`$; כלומר, פתרון $`x`$ של הקונגרואנציה



```math
x^k\equiv1\pmod n.
```

 אם $`k`$ הוא המעריך הקטן ביותר כזה עבור $`x`$, אז $`x`$ נקרא **שורש יחידה פרימיטיבי מסדר k** מודולו $`n`$.[^1]

## שורשי יחידה

שורשי היחידה מודולו $`n`$ הם בדיוק המספרים הזרים ל-$`n`$. אכן, לפי [משפט אוילר](https://he.wikipedia.org/wiki/%D7%9E%D7%A9%D7%A4%D7%98_%D7%90%D7%95%D7%99%D7%9C%D7%A8) כל מספר כזה הוא שורש יחידה מסדר $`\varphi(n)`$, ומספרים אחרים אינם יכולים להיות שורשי יחידה, כי הם מחלקי אפס מודולו $`n`$. [שורש פרימיטיבי](https://he.wikipedia.org/wiki/%D7%A9%D7%95%D7%A8%D7%A9_%D7%A4%D7%A8%D7%99%D7%9E%D7%99%D7%98%D7%99%D7%91%D7%99) מודולו $`n`$ הוא יוצר של חבורת האיברים ההפיכים; יש שורשים פרימיטיביים מודולו $`n`$ אם ורק אם $`\lambda(n)=\varphi(n)`$, כאשר $`\lambda`$ היא פונקציית כרמייקל ו-$`\varphi`$ היא [פונקציית אוילר](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA_%D7%90%D7%95%D7%99%D7%9C%D7%A8).

תכונות:

- אם $`x`$ הפיך, אז הוא שורש יחידה פרימיטיבי מסדר $`k`$, כאשר $`k`$ הוא ה[סדר הכפלי](%D7%A1%D7%93%D7%A8%20%D7%9B%D7%A4%D7%9C%D7%99.md) של $`x`$ מודולו $`n`$.
- אם $`x`$ הוא שורש יחידה מסדר $`k`$ ו-$`x-1`$ אינו מחלק אפס, אז $`\sum_{j=0}^{k-1}x^j\equiv0\pmod n`$, כי $`(x-1)\sum_{j=0}^{k-1}x^j=x^k-1\equiv0`$.
- המעריך המקסימלי האפשרי לשורש יחידה פרימיטיבי מודולו $`n`$ הוא $`\lambda(n)`$, וכל סדר של שורש יחידה פרימיטיבי מחלק את $`\lambda(n)`$. מצד שני, כל מחלק $`k`$ של $`\lambda(n)`$ הוא סדר של שורש יחידה פרימיטיבי: אם $`y`$ מסדר $`\lambda(n)`$, אז $`y^{\lambda(n)/k}`$ מסדר $`k`$.
- אם $`x`$ הוא שורש יחידה פרימיטיבי מסדר $`k`$ וגם שורש יחידה (לא בהכרח פרימיטיבי) מסדר $`l`$, אז $`k\mid l`$.

## מספר שורשי היחידה

נסמן ב-$`f(n,k)`$ את מספר שורשי היחידה מסדר $`k`$ מודולו $`n`$ (אין לכך סימון מקובל). מתקיים:

- $`f(n,1)=1`$ עבור $`n\ge2`$.
- $`f(n,\lambda(n))=\varphi(n)`$.
- $`f(n,ab)=f(n,a)f(n,b)`$ כאשר $`\gcd(a,b)=1`$ (כפליות ב-$`k`$), ו-$`f(mn,k)=f(m,k)f(n,k)`$ כאשר $`\gcd(m,n)=1`$, לפי [משפט השאריות הסיני](https://he.wikipedia.org/wiki/%D7%9E%D7%A9%D7%A4%D7%98_%D7%94%D7%A9%D7%90%D7%A8%D7%99%D7%95%D7%AA_%D7%94%D7%A1%D7%99%D7%A0%D7%99).
- במפורש: עבור ראשוני אי-זוגי $`p`$, $`f(p^e,k)=\gcd(k,\varphi(p^e))`$, כי החבורה ציקלית; ועבור חזקות של 2: $`f(2,k)=1`$, $`f(4,k)=\gcd(k,2)`$, ו-$`f(2^e,k)=\gcd(k,2)\gcd(k,2^{e-2})`$ עבור $`e\ge3`$, כי $`(\mathbb Z/2^e)^\times\cong\mathbb Z/2\times\mathbb Z/2^{e-2}`$.

## מספר שורשי היחידה הפרימיטיביים

נסמן ב-$`g(n,k)`$ את מספר שורשי היחידה הפרימיטיביים מסדר $`k`$ מודולו $`n`$. כל שורש יחידה מסדר $`k`$ הוא שורש פרימיטיבי מסדר $`d`$ עבור מחלק יחיד $`d\mid k`$, ולכן



```math
f(n,k)=\sum_{d\mid k}g(n,d),\qquad g(n,k)=\sum_{d\mid k}\mu\left(\frac kd\right)f(n,d),
```

 כאשר השוויון השני שקול ל[נוסחת ההיפוך של מביוס](https://he.wikipedia.org/wiki/%D7%A0%D7%95%D7%A1%D7%97%D7%AA_%D7%94%D7%94%D7%99%D7%A4%D7%95%D7%9A_%D7%A9%D7%9C_%D7%9E%D7%91%D7%99%D7%95%D7%A1). בנוסף, $`g(n,k)\gt0`$ אם ורק אם $`k\mid\lambda(n)`$, ו-$`\sum_{d\mid\lambda(n)}g(n,d)=\varphi(n)`$.

## מציאת שורש יחידה פרימיטיבי

**בדיקה**: בעזרת [העלאה מהירה בחזקה](%D7%94%D7%A2%D7%9C%D7%90%D7%94%20%D7%91%D7%97%D7%96%D7%A7%D7%94%20%D7%A2%D7%9C%20%D7%99%D7%93%D7%99%20%D7%A8%D7%99%D7%91%D7%95%D7%A2%20%D7%97%D7%95%D7%96%D7%A8.md) בודקים ש-$`x^k\equiv1`$; אז $`x`$ הוא שורש יחידה מסדר $`k`$, אבל לא בהכרח פרימיטיבי. כדי לוודא שהוא פרימיטיבי, בודקים בנוסף ש-$`x^{k/q}\not\equiv1`$ לכל מחלק ראשוני $`q`$ של $`k`$.

**מציאה**: מבין שורשי היחידה הפרימיטיביים, אלה מסדר $`\lambda(n)`$ הם השכיחים ביותר. לכן אפשר לבחור $`x`$ הפיך אקראי ולבדוק אם הוא מסדר $`\lambda(n)`$; אחרי שמוצאים $`y`$ כזה, $`y^{\lambda(n)/k}`$ הוא שורש יחידה פרימיטיבי מסדר $`k`$. שורשי יחידה מסדר גבוה מודולו ראשוניים משמשים בהתמרת פורייה התורת-מספרית, גרסה מודולרית של [התמרת פורייה המהירה](https://he.wikipedia.org/wiki/%D7%94%D7%AA%D7%9E%D7%A8%D7%AA_%D7%A4%D7%95%D7%A8%D7%99%D7%99%D7%94_%D7%9E%D7%94%D7%99%D7%A8%D7%94).

## דוגמה

מודולו $`n=15`$: $`\varphi(15)=8`$ ו-$`\lambda(15)=4`$, ולכן אין שורש פרימיטיבי. שורשי היחידה מסדר 2 הם $`1,4,11,14`$ (ארבעה – יותר מאשר בכל שדה), ושורשי היחידה הפרימיטיביים מסדר 4 הם $`2,7,8,13`$. החישוב שלהלן מוודא את הנוסחה המפורשת ל-$`f(n,k)`$ ואת נוסחת ההיפוך ל-$`g(n,k)`$ לכל $`n,k\le120`$ (בדקנו בחישוב).

## קוד

    from math import gcd
    import random
    from sympy import factorint, totient, divisors, mobius, primefactors, reduced_totient

    def f_brute(n, k):
        return sum(1 for x in range(1, n) if pow(x, k, n) == 1) if n > 1 else 1

    def f_formula(n, k):
        total = 1
        for p, e in factorint(n).items():
            if p > 2:
                total *= gcd(k, (p - 1) * p ** (e - 1))
            elif e == 2:
                total *= gcd(k, 2)
            elif e >= 3:
                total *= gcd(k, 2) * gcd(k, 2 ** (e - 2))
        return total

    def g_brute(n, k):
        return sum(1 for x in range(1, n) if gcd(x, n) == 1 and
                   pow(x, k, n) == 1 and all(pow(x, k // q, n) != 1 for q in primefactors(k)))

    ok = True
    for n in range(2, 121):
        lam = int(reduced_totient(n))
        for k in range(1, 121):
            fk = f_formula(n, k)
            ok &= fk == f_brute(n, k)
            g = sum(mobius(k // d) * f_formula(n, d) for d in divisors(k))
            ok &= g == g_brute(n, k)
            ok &= (g > 0) == (lam % k == 0)
        ok &= f_formula(n, lam) == totient(n)
    print("formulas for f(n,k), g(n,k) and the criterion g > 0 <=> k | lambda(n) hold for n, k <= 120:", ok)

    n = 15
    print("n = 15: phi =", totient(n), " lambda =", reduced_totient(n),
          " square roots of 1:", [x for x in range(1, n) if x * x % n == 1],
          " primitive 4th roots:", [x for x in range(1, n) if gcd(x, n) == 1 and pow(x, 4, n) == 1 and pow(x, 2, n) != 1])

    # find a primitive k-th root of unity modulo a prime used for number-theoretic transforms
    p, k = 998244353, 2 ** 23
    lam = p - 1
    random.seed(0)
    while True:
        y = random.randrange(2, p)
        if all(pow(y, lam // q, p) != 1 for q in primefactors(lam)):
            break
    w = pow(y, lam // k, p)
    print("p = 998244353 = 119 * 2^23 + 1: w =", w, " w^(2^23) =", pow(w, k, p), " w^(2^22) =", pow(w, k // 2, p))

פלט:

    formulas for f(n,k), g(n,k) and the criterion g > 0 <=> k | lambda(n) hold for n, k <= 120: True
    n = 15: phi = 8  lambda = 4  square roots of 1: [1, 4, 11, 14]  primitive 4th roots: [2, 7, 8, 13]
    p = 998244353 = 119 * 2^23 + 1: w = 479563318  w^(2^23) = 1  w^(2^22) = 998244352

## הערות שוליים



[^1]: <span dir="ltr">Root of unity modulo n, English Wikipedia.</span>


---
**בקורס:** [שיעור 7: שורשים פרימיטיביים ושאריות ריבועיות](../course/07-%D7%A9%D7%90%D7%A8%D7%99%D7%95%D7%AA-%D7%A8%D7%99%D7%91%D7%95%D7%A2%D7%99%D7%95%D7%AA.md)


---
קטגוריות: [חשבון מודולרי](../categories/%D7%97%D7%A9%D7%91%D7%95%D7%9F%20%D7%9E%D7%95%D7%93%D7%95%D7%9C%D7%A8%D7%99.md)


---
<sub>מבוסס על הערך [Root of unity modulo n](https://en.wikipedia.org/wiki/Root_of_unity_modulo_n) בוויקיפדיה האנגלית ([היסטוריית העריכות ומחברים](https://en.wikipedia.org/w/index.php?title=Root_of_unity_modulo_n&action=history)). התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/%D7%A9%D7%95%D7%A8%D7%A9%20%D7%99%D7%97%D7%99%D7%93%D7%94%20%D7%9E%D7%95%D7%93%D7%95%D7%9C%D7%95%20n.wiki)</sub>
