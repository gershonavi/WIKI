# פונקציית גמא ה-p-אדית

ב[מתמטיקה](https://he.wikipedia.org/wiki/%D7%9E%D7%AA%D7%9E%D7%98%D7%99%D7%A7%D7%94), **פונקציית גמא ה-p-אדית** $`\Gamma_p`$ (באנגלית: **p-adic gamma function**) היא פונקציה של משתנה [p-אדי](https://he.wikipedia.org/wiki/%D7%9E%D7%A1%D7%A4%D7%A8_p-%D7%90%D7%93%D7%99), שהיא האנלוג של [פונקציית גמא](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA_%D7%92%D7%9E%D7%90). היא הוגדרה במפורש לראשונה על ידי יאסואו מוריטה ב-1975, אף שבוירסקי (שם עט של ברנרד דווורק) הצביע ב-1980 על כך שדוורק השתמש באותה פונקציה באופן מובלע כבר ב-1964.[^1][^2]

## הגדרה

פונקציית גמא ה-p-אדית (של מוריטה) היא הפונקציה הרציפה היחידה של שלם p-אדי $`x`$ (עם ערכים ב-$`\mathbb Z_p`$) שמקיימת



```math
\Gamma_p(n)=(-1)^n\prod_{\substack{0\lt j\lt n\\p\nmid j} }j
```

 לכל שלם חיובי $`n`$, כאשר המכפלה מוגבלת לשלמים שאינם מתחלקים ב-$`p`$. כלומר, לוקחים את העצרת $`(n-1)!`$, משמיטים ממנה את הכפולות של $`p`$, ומוסיפים סימן. את $`\Gamma_p(x)`$ לשלם p-אדי כלשהו מגדירים כגבול $`\lim\Gamma_p(n)`$ כאשר $`n`$ שואף ל-$`x`$ במובן ה-p-אדי.

ההשמטה של הכפולות של $`p`$ הכרחית: בלעדיה $`(n-1)!`$ שואף ל-0 p-אדית כש-$`n\to\infty`$, ולא היה גבול מעניין. ההשמטה הופכת את הפונקציה ל[רציפה](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%94_%D7%A8%D7%A6%D7%99%D7%A4%D7%94): אם $`x\equiv y\pmod{p^k}`$, אז $`\Gamma_p(x)\equiv\Gamma_p(y)\pmod{p^k}`$ (עבור $`p`$ אי-זוגי). זו בעצם הכללה של [משפט וילסון](https://he.wikipedia.org/wiki/%D7%9E%D7%A9%D7%A4%D7%98_%D7%95%D7%99%D7%9C%D7%A1%D7%95%D7%9F): מכפלת המספרים הזרים ל-$`p`$ בקטע באורך $`p^k`$ שקולה ל-$`-1`$ מודולו $`p^k`$.

## תכונות

- **משוואה פונקציונלית**: בדומה ל-$`\Gamma(x+1)=x\,\Gamma(x)`$,



```math
\Gamma_p(x+1)=\begin{cases}-x\,\Gamma_p(x),&x\in\mathbb Z_p^\times,\\-\Gamma_p(x),&x\in p\mathbb Z_p,\end{cases}
```



  
כאשר $`\mathbb Z_p^\times`$ היא קבוצת השלמים ה-p-אדיים ההפיכים.

- **נוסחת שיקוף**: $`\Gamma_p(x)\,\Gamma_p(1-x)=(-1)^{x_0}`$, כאשר $`x_0\in\{1,2,\dots,p\}`$ ו-$`x_0\equiv x\pmod p`$.
- **ערך ב-$`\tfrac12`$**: מנוסחת השיקוף נובע שעבור $`p`$ אי-זוגי, $`\Gamma_p\left(\tfrac12\right)^2=-\left(\tfrac{-1}p\right)`$, כאשר $`\left(\tfrac{-1}p\right)`$ הוא [סימן לז'נדר](https://he.wikipedia.org/wiki/%D7%A1%D7%99%D7%9E%D7%9F_%D7%9C%D7%96%27%D7%A0%D7%93%D7%A8). כלומר $`\Gamma_p(\tfrac12)^2=-1`$ אם $`p\equiv1\pmod4`$ ו-$`+1`$ אם $`p\equiv3\pmod4`$ – אנלוג p-אדי לשוויון $`\Gamma(\tfrac12)^2=\pi`$.
- $`\Gamma_p(0)=1`$, $`\Gamma_p(1)=-1`$, $`\Gamma_p(2)=1`$.

בדקנו את כל התכונות בחישוב מודולו חזקות גבוהות של $`p`$.

## נוסחת גרוס–קובליץ

ערכים מיוחדים מעניינים נוספים נובעים מ**[נוסחת גרוס–קובליץ](%D7%A0%D7%95%D7%A1%D7%97%D7%AA%20%D7%92%D7%A8%D7%95%D7%A1%E2%80%93%D7%A7%D7%95%D7%91%D7%9C%D7%99%D7%A5.md)** (1979), שמבטאת [סכום גאוס](%D7%A1%D7%9B%D7%95%D7%9D%20%D7%92%D7%90%D7%95%D7%A1.md) בעזרת מכפלה של ערכים של $`\Gamma_p`$ בנקודות רציונליות.[^3] הנוסחה הוכחה לראשונה בכלים קוהומולוגיים, ומאוחר יותר בשיטות אלמנטריות יותר. לפי אנרי כהן, היא נותנת את הדרך הטובה ביותר לחישוב סכומי גאוס וסכומי יעקובי. דוגמה מוחשית (מתרגיל של אנרי כהן): $`\Gamma_5\left(-\tfrac14\right)^2/16`$ הוא שורש 5-אדי של הפולינום $`5X^2+4X+1`$.[^4] בדקנו בחישוב שזה נכון מודולו $`5^8`$.

## קוד

הקוד מחשב את $`\Gamma_p(x)`$ מודולו $`p^k`$ לכל מספר רציונלי $`x`$ שהמכנה שלו זר ל-$`p`$: מוצאים שלם חיובי $`n\equiv x\pmod{p^k}`$, ומחשבים את המכפלה הסופית.

    from fractions import Fraction
    from sympy import legendre_symbol, primerange

    def gamma_p_integer(n, p, mod):
        r = 1
        for j in range(1, n):
            if j % p:
                r = r * j % mod
        return (-1) ** n * r % mod

    def residue(x, p, k):
        x = Fraction(x)
        return x.numerator * pow(x.denominator, -1, p ** k) % p ** k

    def gamma_p(x, p, k):        # Gamma_p(x) modulo p^k
        n = residue(x, p, k) or p ** k
        return gamma_p_integer(n, p, p ** k)

    p, k = 5, 6
    m = p ** k
    points = [Fraction(1, 3), Fraction(2, 7), Fraction(-1, 4), Fraction(5, 3), Fraction(10), Fraction(7)]
    ok = True
    for x in points:
        u = residue(x, p, k)
        rhs = (-u * gamma_p(x, p, k)) % m if u % p else (-gamma_p(x, p, k)) % m
        ok &= gamma_p(x + 1, p, k) == rhs
    print("functional equation (p = 5, mod 5^6):", ok)

    def x0(x, p):
        return residue(x, p, 1) or p
    print("reflection formula:",
          all(gamma_p(x, p, k) * gamma_p(1 - x, p, k) % m == (-1) ** x0(x, p) % m for x in points + [Fraction(1, 2)]))
    print("Gamma_p(1/2)^2 = -(-1/p):",
          all(gamma_p(Fraction(1, 2), q, 4) ** 2 % q ** 4 == -legendre_symbol(q - 1, q) % q ** 4
              for q in primerange(3, 60)))
    print("continuity mod 7^3:",
          all((gamma_p_integer(a, 7, 7 ** 4) - gamma_p_integer(a + 7 ** 3 * t, 7, 7 ** 4)) % 7 ** 3 == 0
              for a in range(1, 60) for t in range(1, 4)))
    print("Gamma_p(0), Gamma_p(1), Gamma_p(2) mod 7^4:",
          [gamma_p(v, 7, 4) for v in (0, 1, 2)], " (7^4 - 1 =", 7 ** 4 - 1, ")")
    k8 = 8
    g = gamma_p(Fraction(-1, 4), 5, k8)
    X = g * g * pow(16, -1, 5 ** k8) % 5 ** k8
    print("5X^2 + 4X + 1 with X = Gamma_5(-1/4)^2/16, mod 5^8:", (5 * X * X + 4 * X + 1) % 5 ** k8)

פלט:

    functional equation (p = 5, mod 5^6): True
    reflection formula: True
    Gamma_p(1/2)^2 = -(-1/p): True
    continuity mod 7^3: True
    Gamma_p(0), Gamma_p(1), Gamma_p(2) mod 7^4: [1, 2400, 1]  (7^4 - 1 = 2400 )
    5X^2 + 4X + 1 with X = Gamma_5(-1/4)^2/16, mod 5^8: 0

## ראו גם

- [פונקציית גמא](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA_%D7%92%D7%9E%D7%90)
- [משפט וילסון](https://he.wikipedia.org/wiki/%D7%9E%D7%A9%D7%A4%D7%98_%D7%95%D7%99%D7%9C%D7%A1%D7%95%D7%9F)

## הערות שוליים



[^1]: <span dir="ltr">p-adic gamma function, English Wikipedia.</span>

[^2]: <span dir="ltr">Y. Morita, A p-adic analogue of the Γ-function, Journal of the Faculty of Science, University of Tokyo 22 (1975), 255–266.</span>

[^3]: <span dir="ltr">B. H. Gross, N. Koblitz, Gauss sums and the p-adic Γ-function, Annals of Mathematics 109 (1979), 569–581.</span>

[^4]: <span dir="ltr">H. Cohen, Computational Number Theory in Relation with L-Functions, arXiv:1809.10904, Exercise 5.6.</span>


---
**בקורס:** [שיעור 19: תורת המספרים האלגברית – שדות מספרים, אידיאלים וחבורת המחלקות](../course/19-%D7%AA%D7%95%D7%A8%D7%AA-%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D-%D7%94%D7%90%D7%9C%D7%92%D7%91%D7%A8%D7%99%D7%AA.md) · [שיעור 19: תורת המספרים האלגברית: שדות מספרים, אידיאלים וחבורת המחלקות](../course/19-%D7%AA%D7%95%D7%A8%D7%AA-%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D-%D7%94%D7%90%D7%9C%D7%92%D7%91%D7%A8%D7%99%D7%AA.md)


---
קטגוריות: [תורת המספרים האלגברית](../categories/%D7%AA%D7%95%D7%A8%D7%AA%20%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D%20%D7%94%D7%90%D7%9C%D7%92%D7%91%D7%A8%D7%99%D7%AA.md)


---
<sub>מבוסס על הערך [P-adic gamma function](https://en.wikipedia.org/wiki/P-adic_gamma_function) בוויקיפדיה האנגלית ([היסטוריית העריכות ומחברים](https://en.wikipedia.org/w/index.php?title=P-adic_gamma_function&action=history)). התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA%20%D7%92%D7%9E%D7%90%20%D7%94-p-%D7%90%D7%93%D7%99%D7%AA.wiki)</sub>
