# התפלגות p-אדית

ב[מתמטיקה](https://he.wikipedia.org/wiki/%D7%9E%D7%AA%D7%9E%D7%98%D7%99%D7%A7%D7%94), **התפלגות p-אדית** (באנגלית: **p-adic distribution**) היא אנלוג של התפלגויות רגילות (כלומר פונקציות מוכללות) המקבל ערכים בחוג של [מספרים p-אדיים](https://he.wikipedia.org/wiki/%D7%9E%D7%A1%D7%A4%D7%A8_p-%D7%90%D7%93%D7%99).[^1][^2]

## הגדרה

אם $`X`$ [מרחב טופולוגי](https://he.wikipedia.org/wiki/%D7%9E%D7%A8%D7%97%D7%91_%D7%98%D7%95%D7%A4%D7%95%D7%9C%D7%95%D7%92%D7%99), התפלגות על $`X`$ עם ערכים ב[חבורה אבלית](https://he.wikipedia.org/wiki/%D7%97%D7%91%D7%95%D7%A8%D7%94_%D7%90%D7%91%D7%9C%D7%99%D7%AA) $`G`$ היא פונקציה אדיטיבית סופית מהקבוצות הקומפקטיות הפתוחות של $`X`$ ל-$`G`$.[^3] באופן שקול, אם מגדירים את מרחב פונקציות המבחן כפונקציות הקבועות מקומית, בעלות תומך קומפקטי וערכים שלמים, אז התפלגות היא העתקה אדיטיבית מפונקציות המבחן ל-$`G`$. זה דומה מבחינה פורמלית להגדרה הרגילה של התפלגויות, שהן העתקות ליניאריות רציפות ממרחב של פונקציות מבחן על יריעה למספרים הממשיים.

על $`X=\mathbb Z_p`$ כל קבוצה קומפקטית פתוחה היא איחוד זר סופי של כדורים $`a+p^n\mathbb Z_p`$, ולכן התפלגות נקבעת על ידי ערכיה $`\mu(a+p^n\mathbb Z_p)`$, בתנאי התאימות

  
$`\mu(a+p^n\mathbb Z_p)=\sum_{b=0}^{p-1}\mu(a+bp^n+p^{n+1}\mathbb Z_p).`$

## מידות p-אדיות

מידה p-אדית היא מקרה פרטי של התפלגות p-אדית, בדומה ל[מידה](https://he.wikipedia.org/wiki/%D7%9E%D7%99%D7%93%D7%94_%28%D7%9E%D7%AA%D7%9E%D7%98%D7%99%D7%A7%D7%94%29) על מרחב מדיד. התפלגות p-אדית המקבלת ערכים ב[מרחב נורמי](https://he.wikipedia.org/wiki/%D7%9E%D7%A8%D7%97%D7%91_%D7%A0%D7%95%D7%A8%D7%9E%D7%99) נקראת מידה p-אדית אם ערכיה על הקבוצות הקומפקטיות הפתוחות חסומים. מידה מאפשרת לבצע אינטגרציה של כל פונקציה רציפה $`f:\mathbb Z_p\to\mathbb C_p`$, כגבול של סכומי רימן $`\sum_a f(a)\mu(a+p^N\mathbb Z_p)`$.

## דוגמאות

- **התפלגות האר** $`\mu(a+p^n\mathbb Z_p)=p^{-n}`$ היא התפלגות, אך אינה מידה, שהרי $`|p^{-n}|_p=p^n`$ אינו חסום. בניגוד למקרה הממשי, אין ל-$`\mathbb Z_p`$ [מידת האר](https://he.wikipedia.org/wiki/%D7%9E%D7%99%D7%93%D7%AA_%D7%94%D7%90%D7%A8) עם ערכים p-אדיים.
- **מידת דיראק** $`\delta_x(U)=1`$ אם $`x\in U`$ ו-0 אחרת היא מידה.
- **התפלגויות ברנולי** של מזור: $`\mu_k(a+p^n\mathbb Z_p)=p^{n(k-1)}B_k(a/p^n)`$ עבור $`0\le a\lt p^n`$, כאשר $`B_k`$ [פולינום ברנולי](%D7%A4%D7%95%D7%9C%D7%99%D7%A0%D7%95%D7%9E%D7%99%20%D7%91%D7%A8%D7%A0%D7%95%D7%9C%D7%99.md). תנאי התאימות נובע מנוסחת הכפל $`B_k(x)=m^{k-1}\sum_{j=0}^{m-1}B_k\left(\frac{x+j}{m}\right)`$. אלו אינן מידות, אבל הרגולריזציה $`E_c(U)=\mu_1(U)-c\,\mu_1(c^{-1}U)`$, עבור $`c`$ זר ל-$`p`$, היא מידה עם ערכים ב-$`\mathbb Z_p`$.[^4]
- האינטגרלים $`\int_{\mathbb Z_p^\times}x^{k-1}\,dE_c=(1-c^k)(1-p^{k-1})\frac{B_k}{k}`$ הם (עד גורם) ערכי [פונקציית הזטא ה-p-אדית](%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA%20L%20p-%D7%90%D7%93%D7%99%D7%AA.md) של קובוטה–לאופולדט, ומהם נובעות [קונגרואנציות קומר](%D7%A7%D7%95%D7%A0%D7%92%D7%A8%D7%95%D7%90%D7%A0%D7%A6%D7%99%D7%95%D7%AA%20%D7%A7%D7%95%D7%9E%D7%A8.md): מכיוון ש-$`x^{k-1}`$ ו-$`x^{k'-1}`$ קרובות זו לזו על $`\mathbb Z_p^\times`$ כאשר $`k\equiv k'`$ מודולו $`(p-1)p^m`$, גם האינטגרלים קרובים.

הקוד (עם $`p=5`$ ו-$`c=2`$) בודק את תנאי התאימות לכל הדוגמאות, את החסימות, משווה סכומי רימן ברמה $`5^6`$ לערכים $`(1-c^k)(1-p^{k-1})B_k/k`$, ובודק את קונגרואנציות קומר.

## קוד

    # p-adic distributions on Z_p: a distribution is determined by values on the balls a + p^n Z_p,
    # subject to the additivity  mu(a + p^n Z_p) = sum_{b = 0}^{p-1} mu(a + b p^n + p^{n+1} Z_p).
    from fractions import Fraction as F
    from sympy import bernoulli, Poly, symbols
    p = 5
    x = symbols('x')
    def vp(q):
        q = F(q)
        if q == 0: return 99
        v, a, b = 0, q.numerator, q.denominator
        while a % p == 0: a //= p; v += 1
        while b % p == 0: b //= p; v -= 1
        return v
    def additive(mu, levels=4):
        return all(mu(a, n) == sum(mu(a + b * p ** n, n + 1) for b in range(p))
                   for n in range(levels) for a in range(p ** n))
    haar = lambda a, n: F(1, p ** n)
    dirac = lambda a, n, x0=17: F(int((x0 - a) % p ** n == 0))
    Bk = {k: Poly(bernoulli(k, x), x) for k in range(1, 8)}
    def bernoulli_dist(k):
        """Mazur's Bernoulli distribution mu_k(a + p^n Z_p) = p^{n(k-1)} B_k(a / p^n), 0 <= a < p^n"""
        return lambda a, n: F(p ** (n * (k - 1))) * F(str(Bk[k].eval(F(a % p ** n, p ** n))))
    print("Haar distribution additive:", additive(haar), "; min valuation of its values up to level 6:", min(vp(haar(0, n)) for n in range(7)), "-> unbounded, not a measure")
    print("Dirac distribution at 17 additive:", additive(dirac), "; values in {0,1}: a measure")
    for k in (1, 2, 3, 4):
        mu = bernoulli_dist(k)
        print("Bernoulli distribution mu_%d additive:" % k, additive(mu), "; min valuation on level-4 balls:", min(vp(mu(a, 4)) for a in range(p ** 4)))
    # regularisation: E_c(U) = mu_1(U) - c mu_1(c^{-1} U) is a measure with values in Z_p
    c = 2
    def E(a, n):
        ci = pow(c, -1, p ** n) if n else 0
        return bernoulli_dist(1)(a, n) - c * bernoulli_dist(1)((ci * a) % p ** n if n else 0, n)
    print("regularised measure E_%d additive:" % c, additive(E), "; all values p-integral:", all(vp(E(a, n)) >= 0 for n in range(6) for a in range(p ** n)))
    # integrating x^{k-1} over Z_p^* against E_c gives Kubota-Leopoldt values: (1 - c^k)(1 - p^{k-1}) B_k / k
    N = 6
    for k in (2, 4, 6, 8, 10):
        riemann = sum(F(a) ** (k - 1) * E(a, N) for a in range(p ** N) if a % p)
        target = (1 - F(c) ** k) * (1 - F(p) ** (k - 1)) * F(str(bernoulli(k))) / k
        v = vp(riemann - target)
        print("k = %2d: Riemann sum at level %d agrees with (1-c^k)(1-p^(k-1)) B_k/k" % (k, N), "exactly" if v == 99 else "modulo p^%d" % v)
    # Kummer congruence as a consequence: k = k' mod (p-1) gives close integrals
    for k1, k2 in ((2, 6), (2, 22), (6, 26), (2, 102)):   # k not divisible by p - 1
        f = lambda k: (1 - F(p) ** (k - 1)) * F(str(bernoulli(k))) / k
        print("(1 - p^(k-1)) B_k / k for k = %d, %d: difference has valuation %d, and v_p(k2 - k1) + 1 = %d" % (k1, k2, vp(f(k1) - f(k2)), vp(k2 - k1) + 1))

פלט:

    Haar distribution additive: True ; min valuation of its values up to level 6: -6 -> unbounded, not a measure
    Dirac distribution at 17 additive: True ; values in {0,1}: a measure
    Bernoulli distribution mu_1 additive: True ; min valuation on level-4 balls: -4
    Bernoulli distribution mu_2 additive: True ; min valuation on level-4 balls: -4
    Bernoulli distribution mu_3 additive: True ; min valuation on level-4 balls: -4
    Bernoulli distribution mu_4 additive: True ; min valuation on level-4 balls: -4
    regularised measure E_2 additive: True ; all values p-integral: True
    k =  2: Riemann sum at level 6 agrees with (1-c^k)(1-p^(k-1)) B_k/k exactly
    k =  4: Riemann sum at level 6 agrees with (1-c^k)(1-p^(k-1)) B_k/k modulo p^12
    k =  6: Riemann sum at level 6 agrees with (1-c^k)(1-p^(k-1)) B_k/k modulo p^13
    k =  8: Riemann sum at level 6 agrees with (1-c^k)(1-p^(k-1)) B_k/k modulo p^12
    k = 10: Riemann sum at level 6 agrees with (1-c^k)(1-p^(k-1)) B_k/k modulo p^12
    (1 - p^(k-1)) B_k / k for k = 2, 6: difference has valuation 1, and v_p(k2 - k1) + 1 = 1
    (1 - p^(k-1)) B_k / k for k = 2, 22: difference has valuation 2, and v_p(k2 - k1) + 1 = 2
    (1 - p^(k-1)) B_k / k for k = 6, 26: difference has valuation 2, and v_p(k2 - k1) + 1 = 2
    (1 - p^(k-1)) B_k / k for k = 2, 102: difference has valuation 3, and v_p(k2 - k1) + 1 = 3

## ראו גם

- [פונקציית L p-אדית](%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA%20L%20p-%D7%90%D7%93%D7%99%D7%AA.md)
- [קונגרואנציות קומר](%D7%A7%D7%95%D7%A0%D7%92%D7%A8%D7%95%D7%90%D7%A0%D7%A6%D7%99%D7%95%D7%AA%20%D7%A7%D7%95%D7%9E%D7%A8.md)

## הערות שוליים



[^1]: <span dir="ltr">N. Koblitz, p-adic Numbers, p-adic Analysis, and Zeta-Functions, Graduate Texts in Mathematics 58, Springer, Berlin–New York (1984).</span>

[^2]: <span dir="ltr">P. Colmez, Fontaine's rings and p-adic L-functions, lecture notes (2004).</span>

[^3]: ההגדרה בערך באנגלית ניתנת לכל מרחב טופולוגי, אך היא בעלת תוכן רק כשיש מספיק קבוצות קומפקטיות פתוחות, כלומר כש-$`X`$ אי-קשיר לחלוטין (ובדרך כלל קומפקטי מקומית), כמו $`\mathbb Z_p`$, $`\mathbb Q_p`$ או $`\mathbb Z_p^\times`$. למשל ב-$`\mathbb R`$ הקבוצה הקומפקטית הפתוחה היחידה היא הקבוצה הריקה, ולכן ההתפלגות היחידה היא האפס.

[^4]: <span dir="ltr">B. Mazur, P. Swinnerton-Dyer, Arithmetic of Weil curves, Inventiones Mathematicae 25 (1974), 1–61.</span>


---
**בקורס:** [שיעור 19: תורת המספרים האלגברית – שדות מספרים, אידיאלים וחבורת המחלקות](../course/19-%D7%AA%D7%95%D7%A8%D7%AA-%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D-%D7%94%D7%90%D7%9C%D7%92%D7%91%D7%A8%D7%99%D7%AA.md) · [שיעור 19: תורת המספרים האלגברית: שדות מספרים, אידיאלים וחבורת המחלקות](../course/19-%D7%AA%D7%95%D7%A8%D7%AA-%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D-%D7%94%D7%90%D7%9C%D7%92%D7%91%D7%A8%D7%99%D7%AA.md)


---
קטגוריות: [מספרים p-אדיים](../categories/%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D%20p-%D7%90%D7%93%D7%99%D7%99%D7%9D.md)


---
<sub>מבוסס על הערך [P-adic distribution](https://en.wikipedia.org/wiki/P-adic_distribution) בוויקיפדיה האנגלית ([היסטוריית העריכות ומחברים](https://en.wikipedia.org/w/index.php?title=P-adic_distribution&action=history)). התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/%D7%94%D7%AA%D7%A4%D7%9C%D7%92%D7%95%D7%AA%20p-%D7%90%D7%93%D7%99%D7%AA.wiki)</sub>
