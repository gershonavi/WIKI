# פונקציית q-תטא

ב[מתמטיקה](https://he.wikipedia.org/wiki/%D7%9E%D7%AA%D7%9E%D7%98%D7%99%D7%A7%D7%94), **פונקציית q-תטא** (באנגלית: **q-theta function**), או **פונקציית התטא של יעקובי המתוקנת**, היא סוג של טור q המשמש להגדרת טורים היפרגאומטריים אליפטיים.[^1] היא נתונה על ידי



```math
\theta(z; q) := \prod_{n=0}^\infty (1 - q^n z)\left(1 - \frac{q^{n+1} }{z}\right)
```

 כאשר $`0 \le |q| < 1`$. היא מקיימת את הזהויות



```math
\theta(z; q) = \theta\left(\frac qz; q\right) = -z\,\theta\left(\frac1z; q\right).
```

 אפשר לבטא אותה גם כ-



```math
\theta(z; q) = (z; q)_\infty\,(q/z; q)_\infty
```

 כאשר $`(\cdot\,;\cdot)_\infty`$ סמל q-פוכהאמר.

לפי [זהות המכפלה המשולשת של יעקובי](https://he.wikipedia.org/wiki/%D7%96%D7%94%D7%95%D7%AA_%D7%94%D7%9E%D7%9B%D7%A4%D7%9C%D7%94_%D7%94%D7%9E%D7%A9%D7%95%D7%9C%D7%A9%D7%AA_%D7%A9%D7%9C_%D7%99%D7%A2%D7%A7%D7%95%D7%91%D7%99),



```math
(q; q)_\infty\,\theta(z; q) = \sum_{n=-\infty}^{\infty} (-1)^n q^{n(n-1)/2} z^n,
```

 ולכן $`\theta(z; q)`$ היא, עד כדי גורם שאינו תלוי ב-$`z`$ ושינוי משתנים, פונקציית התטא של יעקובי. בפרט היא מקיימת את חוק הטרנספורמציה $`\theta(qz; q) = -z^{-1}\theta(z; q)`$, כלומר היא כמעט מחזורית ביחס לכפל ב-$`q`$, וזה מה שהופך אותה לאבן הבניין של פונקציות אליפטיות בכתיב כפלי.

## קוד

הקוד מחשב את $`\theta(z; q)`$ כמכפלה אינסופית בדיוק של 30 ספרות, עבור שלוש בחירות של $`z`$ ו-$`q`$ מרוכבים, ובודק את הזהויות $`\theta(z; q) = \theta(q/z; q)`$, $`\theta(z; q) = -z\theta(1/z; q)`$, $`\theta(qz; q) = -\theta(z; q)/z`$, ואת זהות המכפלה המשולשת.

    # q-theta function  theta(z; q) = prod_{n>=0} (1 - q^n z)(1 - q^(n+1)/z),  0 <= |q| < 1.
    # Checks: theta(z;q) = theta(q/z;q) = -z theta(1/z;q),   theta(qz;q) = -theta(z;q)/z,
    # and the Jacobi triple product  (q;q)_oo theta(z;q) = sum_n (-1)^n q^(n(n-1)/2) z^n.
    from mpmath import mp, mpc, nprod, nsum, inf
    mp.dps = 30
    theta = lambda z, q: nprod(lambda n: (1 - q ** n * z) * (1 - q ** (n + 1) / z), [0, inf])
    poch = lambda q: nprod(lambda n: 1 - q ** (n + 1), [0, inf])                     # (q; q)_oo
    for z, q in ((mpc(0.7, 0.4), mpc(0.3, 0.2)), (mpc(-1.3, 0.5), mpc(-0.5, 0.1)), (mpc(2.0, -1.0), mpc(0.1, 0.6))):
        t = theta(z, q)
        e1 = abs(t - theta(q / z, q)); e2 = abs(t + z * theta(1 / z, q)); e3 = abs(theta(q * z, q) + t / z)
        s = nsum(lambda n: (-1) ** n * q ** (n * (n - 1) / 2) * z ** n, [-inf, inf])
        e4 = abs(poch(q) * t - s)
        print("z=%s, q=%s: theta=%s; errors %.1e %.1e %.1e %.1e"
              % (mp.nstr(z, 3), mp.nstr(q, 3), mp.nstr(t, 12), e1, e2, e3, e4))

פלט:

    z=(0.7 + 0.4j), q=(0.3 + 0.2j): theta=(-0.0059664606148 - 0.234518558008j); errors 3.9e-33 3.4e-32 2.5e-32 1.2e-32
    z=(-1.3 + 0.5j), q=(-0.5 + 0.1j): theta=(1.0361690517 + 0.412035501045j); errors 4.9e-32 0.0e+00 0.0e+00 0.0e+00
    z=(2.0 - 1.0j), q=(0.1 + 0.6j): theta=(2.55726406403 + 2.84428295242j); errors 3.9e-31 5.6e-31 4.9e-32 0.0e+00

## ראו גם

- [זהות המכפלה המשולשת של יעקובי](https://he.wikipedia.org/wiki/%D7%96%D7%94%D7%95%D7%AA_%D7%94%D7%9E%D7%9B%D7%A4%D7%9C%D7%94_%D7%94%D7%9E%D7%A9%D7%95%D7%9C%D7%A9%D7%AA_%D7%A9%D7%9C_%D7%99%D7%A2%D7%A7%D7%95%D7%91%D7%99)
- [פונקציית תטא](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA_%D7%AA%D7%98%D7%90)

## הערות שוליים



[^1]: <span dir="ltr">G. Gasper, M. Rahman, Basic Hypergeometric Series, 2nd ed., Encyclopedia of Mathematics and its Applications 96, Cambridge University Press, 2004, chapter 11.</span>


---
**בקורס:** [שיעור 21: תבניות מודולריות](../course/21-%D7%AA%D7%91%D7%A0%D7%99%D7%95%D7%AA-%D7%9E%D7%95%D7%93%D7%95%D7%9C%D7%A8%D7%99%D7%95%D7%AA.md)


---
קטגוריות: [פונקציות תטא](../categories/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%95%D7%AA%20%D7%AA%D7%98%D7%90.md)


---
<sub>מבוסס על הערך [Q-theta function](https://en.wikipedia.org/wiki/Q-theta_function) בוויקיפדיה האנגלית ([היסטוריית העריכות ומחברים](https://en.wikipedia.org/w/index.php?title=Q-theta_function&action=history)). התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA%20q-%D7%AA%D7%98%D7%90.wiki)</sub>
