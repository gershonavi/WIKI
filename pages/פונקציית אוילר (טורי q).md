# פונקציית אוילר (טורי q)

ב[מתמטיקה](https://he.wikipedia.org/wiki/%D7%9E%D7%AA%D7%9E%D7%98%D7%99%D7%A7%D7%94), **פונקציית אוילר** (באנגלית: **Euler function**) היא



```math
\phi(q)=\prod_{k=1}^\infty (1-q^k),\qquad |q|\lt 1.
```

 (אין לבלבל אותה עם [פונקציית אוילר](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA_%D7%90%D7%95%D7%99%D7%9C%D7%A8) של תורת המספרים, $`\varphi(n)`$.) הפונקציה קרויה על שם [לאונרד אוילר](https://he.wikipedia.org/wiki/%D7%9C%D7%90%D7%95%D7%A0%D7%A8%D7%93_%D7%90%D7%95%D7%99%D7%9C%D7%A8), והיא דוגמה מרכזית לטור q, ודוגמה אב-טיפוסית לקשר בין [קומבינטוריקה](https://he.wikipedia.org/wiki/%D7%A7%D7%95%D7%9E%D7%91%D7%99%D7%A0%D7%98%D7%95%D7%A8%D7%99%D7%A7%D7%94) ל[אנליזה מרוכבת](https://he.wikipedia.org/wiki/%D7%90%D7%A0%D7%9C%D7%99%D7%96%D7%94_%D7%9E%D7%A8%D7%95%D7%9B%D7%91%D7%AA).

## תכונות

המקדם $`p(k)`$ בפיתוח של $`1/\phi(q)`$ לטור חזקות פורמלי הוא מספר ה[חלוקות](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA_%D7%94%D7%97%D7%9C%D7%95%D7%A7%D7%94_%28%D7%AA%D7%95%D7%A8%D7%AA_%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D%29) של $`k`$:



```math
\frac{1}{\phi(q)}=\sum_{k=0}^\infty p(k) q^k = 1+q+2q^2+3q^3+5q^4+7q^5+\cdots
```



**זהות אוילר**, שנקראת גם [משפט המספרים המחומשים](https://he.wikipedia.org/wiki/%D7%9E%D7%A9%D7%A4%D7%98_%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D_%D7%94%D7%9E%D7%97%D7%95%D7%9E%D7%A9%D7%99%D7%9D), היא



```math
\phi(q)=\sum_{n=-\infty}^\infty (-1)^n q^{(3n^2-n)/2}=1-q-q^2+q^5+q^7-q^{12}-q^{15}+\cdots
```

 המעריכים $`\tfrac{3n^2-n}{2}`$ הם [מספרים מחומשים](https://he.wikipedia.org/wiki/%D7%9E%D7%A1%D7%A4%D7%A8_%D7%9E%D7%97%D7%95%D7%9E%D7%A9) (מוכללים).

פונקציית אוילר קשורה ל**פונקציית אטא של דדקינד** דרך



```math
\phi(e^{2\pi i\tau})= e^{-\pi i\tau/12}\, \eta(\tau).
```

 אפשר לכתוב אותה גם כ[סימן פוכהמר q](%D7%A1%D7%99%D7%9E%D7%9F%20%D7%A4%D7%95%D7%9B%D7%94%D7%9E%D7%A8%20q.md): $`\phi(q) = (q;q)_{\infty}`$.

### הלוגריתם

ה[לוגריתם](https://he.wikipedia.org/wiki/%D7%9C%D7%95%D7%92%D7%A8%D7%99%D7%AA%D7%9D) של פונקציית אוילר הוא סכום הלוגריתמים של הגורמים במכפלה. כשמפתחים כל אחד מהם סביב $`q=0`$ מתקבל



```math
\ln\phi(q) = -\sum_{n=1}^\infty\frac{1}{n}\,\frac{q^n}{1-q^n},
```

 שהוא [טור למברט](https://he.wikipedia.org/wiki/%D7%98%D7%95%D7%A8_%D7%9C%D7%9E%D7%91%D7%A8%D7%98) עם המקדמים $`-1/n`$. לכן אפשר לכתוב



```math
\ln\phi(q) = \sum_{n=1}^\infty b_n q^n,\qquad b_n=-\sum_{d\mid n}\frac{1}{d},
```

 כלומר $`-b_n`$ הם $`\tfrac11,\tfrac32,\tfrac43,\tfrac74,\tfrac65,\tfrac{12}6,\tfrac87,\tfrac{15}8,\tfrac{13}9,\tfrac{18}{10},\dots`$. בגלל הזהות $`\sigma(n) = \sum_{d\mid n} d = \sum_{d\mid n} \tfrac{n}{d}`$, כאשר $`\sigma(n)`$ היא [פונקציית סכום המחלקים](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA_%D7%9E%D7%97%D7%9C%D7%A7%D7%99%D7%9D), אפשר לכתוב גם



```math
\ln\phi(q) = -\sum_{n=1}^\infty \frac{\sigma(n)}{n}\, q^n.
```



### משוואה פונקציונלית

אם $`a,b\gt 0`$ ו-$`ab=\pi ^2`$, אז[^1]



```math
a^{1/4}e^{-a/12}\phi (e^{-2a})=b^{1/4}e^{-b/12}\phi (e^{-2b}).
```

 זו הצורה הממשית של התכונה המודולרית של פונקציית אטא, $`\eta(-1/\tau)=\sqrt{-i\tau}\,\eta(\tau)`$.

## ערכים מיוחדים

הזהויות הבאות לקוחות מהמחברות של [רמנוג'אן](https://he.wikipedia.org/wiki/%D7%A1%D7%A8%D7%99%D7%A0%D7%99%D7%95%D7%95%D7%90%D7%A1%D7%94_%D7%A8%D7%9E%D7%A0%D7%95%D7%92%27%D7%90%D7%9F):[^2]



```math
\phi(e^{-\pi})=\frac{e^{\pi/24}\Gamma\left(\frac14\right)}{2^{7/8}\pi^{3/4} },\qquad \phi(e^{-2\pi})=\frac{e^{\pi/12}\Gamma\left(\frac14\right)}{2\pi^{3/4} },
```





```math
\phi(e^{-4\pi})=\frac{e^{\pi/6}\Gamma\left(\frac14\right)}{2^{11/8}\pi^{3/4} },\qquad \phi(e^{-8\pi})=\frac{e^{\pi/3}\Gamma\left(\frac14\right)}{2^{29/16}\pi^{3/4} }(\sqrt{2}-1)^{1/4}.
```

 כאן $`\Gamma`$ היא [פונקציית גמא](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA_%D7%92%D7%9E%D7%90).

בעזרת משפט המספרים המחומשים, החלפת סדר הסכום והאינטגרל, ושימוש בשיטות של אנליזה מרוכבת, מקבלים (סדרה A258232 ב-OEIS)



```math
\int_0^1\phi(q)\,\mathrm{d}q = \frac{8 \sqrt{\frac{3}{23} }\, \pi \sinh \left(\frac{\sqrt{23}\, \pi }{6}\right)}{2 \cosh \left(\frac{\sqrt{23}\, \pi }{3}\right)-1}\approx 0.368412535931.
```



## בדיקה בחישוב

התוכנית הבאה (שרצה כדקה) בודקת את משפט המספרים המחומשים, את ארבעת הערכים של רמנוג'אן, את המשוואה הפונקציונלית, את הפיתוח של הלוגריתם ואת האינטגרל.

    from mpmath import mp, mpf, exp, pi, gamma, sqrt, sinh, cosh, quad, log, nsum, inf

    mp.dps = 30
    def phi(q):
        r, t = mpf(1), q
        while abs(t) > mpf(10) ** -40:
            r *= 1 - t
            t *= q
        return r

    q = mpf("0.37")
    pent = nsum(lambda n: (-1) ** int(n) * q ** ((3 * n * n - n) / 2), [-inf, inf])
    print(mp.nstr(phi(q) - pent, 3))

    G = gamma(mpf(1) / 4)
    special = [(exp(-pi),     exp(pi / 24) * G / (2 ** (mpf(7) / 8) * pi ** 0.75)),
               (exp(-2 * pi), exp(pi / 12) * G / (2 * pi ** 0.75)),
               (exp(-4 * pi), exp(pi / 6) * G / (2 ** (mpf(11) / 8) * pi ** 0.75)),
               (exp(-8 * pi), exp(pi / 3) * G / (2 ** (mpf(29) / 16) * pi ** 0.75)
                              * (sqrt(2) - 1) ** 0.25)]
    print([mp.nstr(phi(x) - v, 3) for x, v in special])

    a = mpf("1.3"); b = pi ** 2 / a
    print(mp.nstr(a ** 0.25 * exp(-a / 12) * phi(exp(-2 * a))
                  - b ** 0.25 * exp(-b / 12) * phi(exp(-2 * b)), 3))

    sigma = lambda n: sum(d for d in range(1, n + 1) if n % d == 0)
    print(mp.nstr(log(phi(q)) + sum(sigma(n) * q ** n / n for n in range(1, 150)), 3))

    I = quad(phi, [0, 0.5, 0.9, 0.99, 0.9999])
    rhs = 8 * sqrt(mpf(3) / 23) * pi * sinh(sqrt(23) * pi / 6) / (2 * cosh(sqrt(23) * pi / 3) - 1)
    print(mp.nstr(I, 12), mp.nstr(rhs, 12))

הפלט הוא

    -9.86e-32
    ['-1.97e-31', '-9.86e-32', '9.86e-32', '1.97e-31']
    0.0
    -3.94e-31
    0.368412535931 0.368412535931

## לקריאה נוספת

- <span dir="ltr">T. M. Apostol, Introduction to Analytic Number Theory, Springer, 1976.</span>

## הערות שוליים



[^1]: <span dir="ltr">B. C. Berndt et al., The Rogers–Ramanujan Continued Fraction.</span>

[^2]: <span dir="ltr">B. C. Berndt, Ramanujan's Notebooks Part V, Springer, 1998, p. 326.</span>


---
**בקורס:** [שיעור 6: פונקציות אריתמטיות](../course/06-%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%95%D7%AA-%D7%90%D7%A8%D7%99%D7%AA%D7%9E%D7%98%D7%99%D7%95%D7%AA.md)


---
קטגוריות: [פונקציות אריתמטיות](../categories/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%95%D7%AA%20%D7%90%D7%A8%D7%99%D7%AA%D7%9E%D7%98%D7%99%D7%95%D7%AA.md) · [תבניות מודולריות](../categories/%D7%AA%D7%91%D7%A0%D7%99%D7%95%D7%AA%20%D7%9E%D7%95%D7%93%D7%95%D7%9C%D7%A8%D7%99%D7%95%D7%AA.md)


---
<sub>מבוסס על הערך [Euler function](https://en.wikipedia.org/wiki/Euler_function) בוויקיפדיה האנגלית ([היסטוריית העריכות ומחברים](https://en.wikipedia.org/w/index.php?title=Euler_function&action=history)). התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA%20%D7%90%D7%95%D7%99%D7%9C%D7%A8%20%28%D7%98%D7%95%D7%A8%D7%99%20q%29.wiki)</sub>
