# הפונקציה המעריכית ה-p-אדית

ב[מתמטיקה](https://he.wikipedia.org/wiki/%D7%9E%D7%AA%D7%9E%D7%98%D7%99%D7%A7%D7%94), ובפרט ב[אנליזה p-אדית](%D7%90%D7%A0%D7%9C%D7%99%D7%96%D7%94%20p-%D7%90%D7%93%D7%99%D7%AA.md), **הפונקציה המעריכית ה-p-אדית** (באנגלית: **p-adic exponential function**) היא אנלוג p-אדי של ה[פונקציה המעריכית](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%94_%D7%9E%D7%A2%D7%A8%D7%99%D7%9B%D7%99%D7%AA) הרגילה על המספרים המרוכבים. כמו במקרה המרוכב, יש לה פונקציה הפוכה, **הלוגריתם ה-p-אדי**.[^1]

## הגדרה

הפונקציה המעריכית הרגילה על $`\mathbb C`$ מוגדרת על ידי הטור $`\exp(z)=\sum_{n=0}^\infty\frac{z^n}{n!}`$. באופן אנלוגי לגמרי מגדירים את הפונקציה המעריכית על $`\mathbb C_p`$, ההשלמה של הסגור האלגברי של $`\mathbb Q_p`$ (ראו [מספר p-אדי](https://he.wikipedia.org/wiki/%D7%9E%D7%A1%D7%A4%D7%A8_p-%D7%90%D7%93%D7%99)):

  
$`\exp_p(z)=\sum_{n=0}^\infty\frac{z^n}{n!}.`$

אבל בעוד ש-$`\exp`$ מתכנסת בכל $`\mathbb C`$, הטור $`\exp_p`$ מתכנס רק בעיגול

  
$`|z|_p\lt p^{-1/(p-1)}.`$

הסיבה היא שטור p-אדי מתכנס אם ורק אם איבריו שואפים לאפס, וה-$`n!`$ במכנה נוטה להגדיל אותם p-אדית, ולכן צריך $`z`$ קטן במונה. מ[נוסחת לז'נדר](https://he.wikipedia.org/wiki/%D7%A0%D7%95%D7%A1%D7%97%D7%AA_%D7%9C%D7%96%27%D7%A0%D7%93%D7%A8), $`v_p(n!)=\frac{n-s_p(n)}{p-1}`$, נובע שאם $`|z|_p\lt p^{-1/(p-1)}`$ אז $`z^n/n!\to0`$ p-אדית, ועל השפה $`v_p(z)=\tfrac1{p-1}`$ הערך $`v_p(z^n/n!)=s_p(n)/(p-1)`$ אינו שואף לאינסוף (למשל הוא קבוע עבור $`n=p^k`$). עבור $`p=2`$ פירוש הדבר שהטור מתכנס על $`4\mathbb Z_2`$ ולא ב-2.

אף שהפונקציה המעריכית ה-p-אדית מסומנת לפעמים $`e^x`$, למספר $`e`$ עצמו (ראו [e](https://he.wikipedia.org/wiki/E_%28%D7%A7%D7%91%D7%95%D7%A2_%D7%9E%D7%AA%D7%9E%D7%98%D7%99%29)) אין אנלוג p-אדי, כי הטור $`\exp_p(x)`$ אינו מתכנס ב-$`x=1`$. אפשר לבחור את $`e`$ כשורש מסדר $`p`$ של $`\exp_p(p)`$ כש-$`p\ne2`$ (או כשורש רביעי של $`\exp_2(4)`$ כש-$`p=2`$), אבל יש כמה שורשים כאלה ואין בחירה קנונית ביניהם.

## הלוגריתם ה-p-אדי

טור החזקות

  
$`\log_p(1+x)=\sum_{n=1}^\infty\frac{(-1)^{n+1}x^n}{n}`$

מתכנס עבור $`x\in\mathbb C_p`$ עם $`|x|_p<1`$, ולכן מגדיר את הלוגריתם ה-p-אדי $`\log_p(z)`$ עבור $`|z-1|_p<1`$, המקיים את התכונה הרגילה $`\log_p(zw)=\log_p(z)+\log_p(w)`$. אפשר להרחיב את $`\log_p`$ לכל $`\mathbb C_p^\times`$ (האיברים השונים מאפס של $`\mathbb C_p`$) על ידי הדרישה שהתכונה הזו תמשיך להתקיים, יחד עם $`\log_p(p)=0`$. כלומר, כל איבר $`w\in\mathbb C_p^\times`$ אפשר לכתוב כ-$`w=p^r\cdot\zeta\cdot z`$, עם $`r`$ רציונלי, $`\zeta`$ [שורש יחידה](https://he.wikipedia.org/wiki/%D7%A9%D7%95%D7%A8%D7%A9_%D7%99%D7%97%D7%99%D7%93%D7%94) ו-$`|z-1|_p<1`$, ואז $`\log_p(w)=\log_p(z)`$. (בפירוק הזה יש בחירה של שורש בכתיבת $`p^r`$, אבל בחירות שונות נבדלות רק בשורש יחידה, שנבלע בגורם $`\zeta`$.) לפונקציה הזו קוראים לפעמים **הלוגריתם של איוואסאווה**, כדי להדגיש את הבחירה $`\log_p(p)=0`$. למעשה, לכל בחירה של $`\log_p(p)\in\mathbb C_p`$ יש הרחבה של הלוגריתם מ-$`|z-1|_p<1`$ לכל $`\mathbb C_p^\times`$.

## תכונות

אם $`z`$ ו-$`w`$ בתחום ההתכנסות של $`\exp_p`$, גם סכומם שם, ומתקיימת נוסחת החיבור $`\exp_p(z+w)=\exp_p(z)\exp_p(w)`$. באופן דומה, אם $`z,w\in\mathbb C_p^\times`$, אז $`\log_p(zw)=\log_p(z)+\log_p(w)`$. עבור $`z`$ בתחום של $`\exp_p`$ מתקיים $`\exp_p(\log_p(1+z))=1+z`$ ו-$`\log_p(\exp_p(z))=z`$.

האפסים של הלוגריתם של איוואסאווה הם בדיוק האיברים מהצורה $`p^r\cdot\zeta`$, עם $`r`$ רציונלי ו-$`\zeta`$ שורש יחידה. אין ב-$`\mathbb C_p`$ אנלוג ל[זהות אוילר](https://he.wikipedia.org/wiki/%D7%96%D7%94%D7%95%D7%AA_%D7%90%D7%95%D7%99%D7%9C%D7%A8) $`e^{2\pi i}=1`$; זו מסקנה של משפט שטרסמן.

הבדל מהותי נוסף מהמקרה המרוכב הוא שתחום ההתכנסות של $`\exp_p`$ קטן בהרבה משל $`\log_p`$. במקומה אפשר להשתמש ב[אקספוננט של ארטין–האסה](%D7%94%D7%90%D7%A7%D7%A1%D7%A4%D7%95%D7%A0%D7%A0%D7%98%20%D7%A9%D7%9C%20%D7%90%D7%A8%D7%98%D7%99%D7%9F%E2%80%93%D7%94%D7%90%D7%A1%D7%94.md), המתכנס ב-$`|z|_p<1`$, כי מקדמיו p-שלמים (הקוד בודק זאת עד $`x^{40}`$ עבור $`p=2,3,5`$).

## בדיקה מספרית

הקוד מחשב את $`\exp_5`$ ו-$`\log_5`$ מודולו $`5^8`$ ובודק את נוסחת החיבור, את היות הפונקציות הפוכות זו לזו, את $`\log(uv)=\log u+\log v`$, ואת הלוגריתם של איוואסאווה על יחידות: $`\log_5(2)=\log_5\bigl(2/\omega(2)\bigr)=\tfrac14\log_5(2^4)`$, כאשר $`\omega(2)`$ שורש היחידה מסדר 4 השקול ל-2 מודולו 5.

## קוד

    # p-adic exponential and logarithm, computed in Z/p^N (Z_p to N digits)
    from fractions import Fraction as Fr
    from math import factorial

    def vp(n, p):
        if n == 0: return float("inf")
        v = 0
        while n % p == 0: n //= p; v += 1
        return v
    def to_zp(q, p, N):
        """the rational q (p-integral) as an integer mod p^N"""
        q = Fr(q); assert vp(q.denominator, p) == 0
        return q.numerator * pow(q.denominator, -1, p ** N) % p ** N

    def exp_p(z, p, N):
        """exp_p(z) mod p^N for z in p Z_p (4 Z_2 when p = 2); terms z^n/n! have valuation >= n v(z) - v(n!)"""
        M = p ** (N + 40); s, term, n = 0, Fr(1), 0
        while True:
            if n > 0: term = term * z / n
            if n > 5 and vp(term.numerator, p) - vp(term.denominator, p) >= N + 2: break
            s += term; n += 1
        return to_zp(s, p, N)
    def log_p(u, p, N):
        """log_p(u) mod p^N for u = 1 (mod p)"""
        x = Fr(u - 1); s, n = Fr(0), 1
        while True:
            t = (-1) ** (n + 1) * x ** n / n
            if n > 3 and vp(t.numerator, p) - vp(t.denominator, p) >= N + 2: break
            s += t; n += 1
        return to_zp(s, p, N)

    p, N = 5, 8
    a, b = 5 * 7, 25 * 3
    print("p = 5, mod 5^8: exp(35) exp(75) = exp(110):", exp_p(a, p, N) * exp_p(b, p, N) % p ** N == exp_p(a + b, p, N))
    print("log(exp(35)) = 35:", log_p(exp_p(a, p, N), p, N) == a % p ** N, "; exp(log(1 + 10)) = 11:", exp_p(Fr(log_p(11, p, N + 2)), p, N) == 11)
    print("log(u v) = log u + log v for u = 6, v = 21:", (log_p(6, p, N) + log_p(21, p, N)) % p ** N == log_p(6 * 21, p, N))
    # Iwasawa logarithm on units: write w = omega(w) * <w> with omega(w) a root of unity and <w> = 1 (mod p);
    # log w = log <w>. Equivalently log w = log(w^(p-1)) / (p-1), since roots of unity have logarithm 0.
    M = p ** N
    omega = pow(2, p ** N, M)                          # the 4th root of unity congruent to 2 mod 5
    unit_part = 2 * pow(omega, -1, M) % M              # <2> = 2 / omega(2) = 1 mod 5
    print("omega(2) = %d, omega^4 = 1 mod 5^8: %s; log<2> = log(2^4)/4: %s" % (omega, pow(omega, 4, M) == 1,
          log_p(unit_part, p, N) == log_p(16, p, N + 1) * pow(4, -1, M) % M))
    # the number e: a p-th root of exp_p(p)
    E = exp_p(p, p, N)
    print("exp_5(5) mod 5^8 =", E, "; first terms of the expansion of exp_5(1) have valuations v(1/n!) =", [-vp(factorial(n), p) for n in range(1, 30, 4)], "-> diverges")
    # convergence radius: v(z^n/n!) = n v(z) - (n - s_p(n))/(p - 1) (Legendre)
    def s_p(n, p):
        t = 0
        while n: t += n % p; n //= p
        return t
    print("Legendre: v(n!) = (n - s_p(n))/(p - 1) for n < 200, p = 2, 3, 5, 7:", all(vp(factorial(n), q) == (n - s_p(n, q)) // (q - 1) for q in (2, 3, 5, 7) for n in range(1, 200)))
    print("on the boundary v(z) = 1/(p-1), v(z^n/n!) = s_p(n)/(p-1) does not tend to infinity; for p = 3, n = 3^k: s = 1:", [s_p(3 ** k, 3) for k in range(6)])
    # p = 2: exp_2 converges on 4 Z_2 but not at 2
    print("p = 2: valuations of 2^n/n! for n = 2^k:", [n - vp(factorial(n), 2) for n in (1, 2, 4, 8, 16, 32, 64)], "(stays at 1)")

    # Artin-Hasse exponential exp(x + x^p/p + x^(p^2)/p^2 + ...) has p-integral coefficients
    def artin_hasse(p, D):
        # power series exponential of g = sum x^(p^k)/p^k, via E' = g' E
        g = [Fr(0)] * (D + 1); k = 0
        while p ** k <= D: g[p ** k] = Fr(1, p ** k); k += 1
        E = [Fr(1)] + [Fr(0)] * D
        for n in range(1, D + 1):
            E[n] = sum(j * g[j] * E[n - j] for j in range(1, n + 1)) / n
        return E
    for q in (2, 3, 5):
        AH = artin_hasse(q, 40)
        print("Artin-Hasse, p = %d: all coefficients up to x^40 are p-integral: %s; first: %s" % (q, all(vp(c.denominator, q) == 0 for c in AH), [str(c) for c in AH[:6] ]))
        ex = [Fr(1, factorial(n)) for n in range(41)]
        print("   while 1/n! has p in the denominator from n = p on:", [n for n in range(1, 12) if vp(ex[n].denominator, q) > 0][:4])

פלט:

    p = 5, mod 5^8: exp(35) exp(75) = exp(110): True
    log(exp(35)) = 35: True ; exp(log(1 + 10)) = 11: True
    log(u v) = log u + log v for u = 6, v = 21: True
    omega(2) = 280182, omega^4 = 1 mod 5^8: True; log<2> = log(2^4)/4: True
    exp_5(5) mod 5^8 = 349831 ; first terms of the expansion of exp_5(1) have valuations v(1/n!) = [0, -1, -1, -2, -3, -4, -6, -6] -> diverges
    Legendre: v(n!) = (n - s_p(n))/(p - 1) for n < 200, p = 2, 3, 5, 7: True
    on the boundary v(z) = 1/(p-1), v(z^n/n!) = s_p(n)/(p-1) does not tend to infinity; for p = 3, n = 3^k: s = 1: [1, 1, 1, 1, 1, 1]
    p = 2: valuations of 2^n/n! for n = 2^k: [1, 1, 1, 1, 1, 1, 1] (stays at 1)
    Artin-Hasse, p = 2: all coefficients up to x^40 are p-integral: True; first: ['1', '1', '1', '2/3', '2/3', '7/15']
       while 1/n! has p in the denominator from n = p on: [2, 3, 4, 5]
    Artin-Hasse, p = 3: all coefficients up to x^40 are p-integral: True; first: ['1', '1', '1/2', '1/2', '3/8', '7/40']
       while 1/n! has p in the denominator from n = p on: [3, 4, 5, 6]
    Artin-Hasse, p = 5: all coefficients up to x^40 are p-integral: True; first: ['1', '1', '1/2', '1/6', '1/24', '5/24']
       while 1/n! has p in the denominator from n = p on: [5, 6, 7, 8]

## ראו גם

- [האקספוננט של ארטין–האסה](%D7%94%D7%90%D7%A7%D7%A1%D7%A4%D7%95%D7%A0%D7%A0%D7%98%20%D7%A9%D7%9C%20%D7%90%D7%A8%D7%98%D7%99%D7%9F%E2%80%93%D7%94%D7%90%D7%A1%D7%94.md)
- [מספר p-אדי](https://he.wikipedia.org/wiki/%D7%9E%D7%A1%D7%A4%D7%A8_p-%D7%90%D7%93%D7%99)

## הערות שוליים



[^1]: <span dir="ltr">J. W. S. Cassels, Local Fields, LMS Student Texts 3, Cambridge University Press (1986), ch. 12; H. Cohen, Number Theory, Volume I, GTM 239, Springer (2007); A. M. Robert, A Course in p-adic Analysis, Springer (2000).</span>


---
**בקורס:** [שיעור 19: תורת המספרים האלגברית – שדות מספרים, אידיאלים וחבורת המחלקות](../course/19-%D7%AA%D7%95%D7%A8%D7%AA-%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D-%D7%94%D7%90%D7%9C%D7%92%D7%91%D7%A8%D7%99%D7%AA.md) · [שיעור 19: תורת המספרים האלגברית: שדות מספרים, אידיאלים וחבורת המחלקות](../course/19-%D7%AA%D7%95%D7%A8%D7%AA-%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D-%D7%94%D7%90%D7%9C%D7%92%D7%91%D7%A8%D7%99%D7%AA.md)


---
קטגוריות: [מספרים p-אדיים](../categories/%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D%20p-%D7%90%D7%93%D7%99%D7%99%D7%9D.md)


---
<sub>מבוסס על הערך [P-adic exponential function](https://en.wikipedia.org/wiki/P-adic_exponential_function) בוויקיפדיה האנגלית ([היסטוריית העריכות ומחברים](https://en.wikipedia.org/w/index.php?title=P-adic_exponential_function&action=history)). התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/%D7%94%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%94%20%D7%94%D7%9E%D7%A2%D7%A8%D7%99%D7%9B%D7%99%D7%AA%20%D7%94-p-%D7%90%D7%93%D7%99%D7%AA.wiki)</sub>
