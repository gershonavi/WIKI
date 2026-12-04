# פונקציית G של בארנס

ב[מתמטיקה](https://he.wikipedia.org/wiki/%D7%9E%D7%AA%D7%9E%D7%98%D7%99%D7%A7%D7%94), **פונקציית G של בארנס** (באנגלית: **Barnes G-function**), המסומנת $`G(z)`$, היא פונקציה שמרחיבה את ה[סופר-עצרות](%D7%A1%D7%95%D7%A4%D7%A8-%D7%A2%D7%A6%D7%A8%D7%AA.md) למספרים המרוכבים. היא קשורה ל[פונקציית גמא](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA_%D7%92%D7%9E%D7%90), ל[קבוע גלייזר–קינקלין](%D7%A7%D7%91%D7%95%D7%A2%20%D7%92%D7%9C%D7%99%D7%99%D7%96%D7%A8%E2%80%93%D7%A7%D7%99%D7%A0%D7%A7%D7%9C%D7%99%D7%9F.md) ול[היפר-עצרת](%D7%94%D7%99%D7%A4%D7%A8-%D7%A2%D7%A6%D7%A8%D7%AA.md). היא נקראת על שם המתמטיקאי האנגלי ארנסט ויליאם בארנס, והיא ההופכית של **פונקציית גמא הכפולה**.[^1]

## הגדרה

פורמלית, פונקציית G של בארנס מוגדרת על ידי [מכפלת ויירשטראס](https://he.wikipedia.org/wiki/%D7%9E%D7%A9%D7%A4%D7%98_%D7%94%D7%A4%D7%99%D7%A8%D7%95%D7%A7_%D7%A9%D7%9C_%D7%95%D7%99%D7%99%D7%A8%D7%A9%D7%98%D7%A8%D7%90%D7%A1)



```math
G(1+z)=(2\pi)^{z/2}\exp\left(-\frac{z+z^2(1+\gamma)}2\right)\prod_{k=1}^\infty\left\{\left(1+\frac zk\right)^k\exp\left(\frac{z^2}{2k}-z\right)\right\},
```

 כאשר $`\gamma`$ הוא [קבוע אוילר-מסקרוני](https://he.wikipedia.org/wiki/%D7%A7%D7%91%D7%95%D7%A2_%D7%90%D7%95%D7%99%D7%9C%D7%A8-%D7%9E%D7%A1%D7%A7%D7%A8%D7%95%D7%A0%D7%99). זו [פונקציה שלמה](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%94_%D7%A9%D7%9C%D7%9E%D7%94) מסדר 2. המכפלה מתכנסת לאט: אחרי $`K`$ גורמים השגיאה היחסית היא בערך $`1/K`$ (בדקנו בחישוב).

## משוואה פונקציונלית וערכים בשלמים

פונקציית G מקיימת את המשוואה הפונקציונלית



```math
G(z+1)=\Gamma(z)\,G(z),\qquad G(1)=1,
```

 בדומה למשוואה $`\Gamma(z+1)=z\,\Gamma(z)`$ של פונקציית גמא. מכאן שבמספרים שלמים



```math
G(n)=\prod_{k=0}^{n-2}k!=\mathit{sf}(n-2)\qquad(n\ge2),
```

 כלומר הערכים 1, 1, 1, 2, 12, 288, 34560, 24883200, … (בדקנו בחישוב). כמו שמשפט בוהר–מולרופ מאפיין את פונקציית גמא, $`G`$ היא הפתרון היחיד של המשוואה הפונקציונלית עם $`G(1)=1`$ שמקיים את תנאי הקמירות $`\tfrac{d^3}{dz^3}\log G(z)\ge0`$ עבור $`z\gt0`$.

הקשר להיפר-עצרת: $`\dfrac{(n!)^n}{G(n+1)}=1^1\cdot2^2\cdots n^n=H(n)`$.

## נוסחת השיקוף

מהמשוואה הפונקציונלית, יחד עם נוסחת השיקוף של פונקציית גמא, מתקבלת נוסחת השיקוף של פונקציית G (שהוכיח לראשונה הרמן קינקלין):



```math
\log\frac{G(1-z)}{G(1+z)}=\int_0^z\pi t\cot(\pi t)\,dt-z\log2\pi.
```

 הסבר קצר: גוזרים את $`\log G(1+z)-\log G(1-z)`$ ומשתמשים ב-$`\Gamma(1+z)\Gamma(1-z)=\tfrac{\pi z}{\sin\pi z}`$; מתקבל $`\log2\pi-\pi z\cot\pi z`$, ואינטגרציה נותנת את הנוסחה. בדקנו אותה בחישוב נומרי.

## ערכים מיוחדים ואסימפטוטיקה

- $`G\left(\tfrac12\right)=2^{1/24}\,e^{\frac32\zeta'(-1)}\,\pi^{-1/4}=A^{-3/2}\pi^{-1/4}e^{1/8}2^{1/24}\approx0.603244`$, כאשר $`A`$ הוא קבוע גלייזר–קינקלין.
- לפונקציה יש פיתוח אסימפטוטי בסגנון [נוסחת סטירלינג](https://he.wikipedia.org/wiki/%D7%A0%D7%95%D7%A1%D7%97%D7%AA_%D7%A1%D7%98%D7%99%D7%A8%D7%9C%D7%99%D7%A0%D7%92):



```math
\log G(z+1)=\frac{z^2}2\log z-\frac34z^2+\frac z2\log2\pi-\frac1{12}\log z+\zeta'(-1)+O\!\left(\frac1{z^2}\right).
```



  
בחישוב, השגיאה עבור $`z=10,50,200`$ היא בערך $`-1/(240z^2)`$ (בדקנו בחישוב).

## קוד

    import mpmath as mp

    mp.mp.dps = 30
    G = mp.barnesg
    print("G(1..9):", [int(mp.nint(G(n))) for n in range(1, 10)])
    z = mp.mpf("0.37") + 0.21j
    print("G(z+1) - Gamma(z) G(z) =", mp.nstr(G(z + 1) - mp.gamma(z) * G(z), 3))

    def weierstrass(z, K):
        head = (2 * mp.pi) ** (z / 2) * mp.e ** (-(z + z ** 2 * (1 + mp.euler)) / 2)
        tail = mp.fsum(k * mp.log(1 + z / k) + z ** 2 / (2 * k) - z for k in range(1, K + 1))
        return head * mp.e ** tail
    for K in (10 ** 3, 10 ** 4, 10 ** 5):
        print("product with %6d factors, error at z = 0.7: %s" % (K, mp.nstr(weierstrass(mp.mpf("0.7"), K) - G(1.7), 4)))

    print("G(1/2) =", mp.nstr(G(0.5), 20), " formula:",
          mp.nstr(2 ** (mp.mpf(1) / 24) * mp.e ** (1.5 * mp.zeta(-1, derivative=1)) * mp.pi ** -0.25, 20))
    for w in (mp.mpf("0.3"), mp.mpf("0.45")):
        lhs = mp.log(G(1 - w) / G(1 + w))
        rhs = mp.quad(lambda t: mp.pi * t * mp.cot(mp.pi * t), [0, w]) - w * mp.log(2 * mp.pi)
        print("reflection formula at z = %s: difference %s" % (w, mp.nstr(lhs - rhs, 3)))
    for x in (10, 50, 200):
        x = mp.mpf(x)
        asym = x ** 2 / 2 * mp.log(x) - 0.75 * x ** 2 + x / 2 * mp.log(2 * mp.pi) - mp.log(x) / 12 + mp.zeta(-1, derivative=1)
        print("z = %3d: error %s, -1/(240 z^2) = %s" % (x, mp.nstr(mp.log(G(x + 1)) - asym, 4), mp.nstr(-1 / (240 * x ** 2), 4)))

פלט:

    G(1..9): [1, 1, 1, 2, 12, 288, 34560, 24883200, 125411328000]
    G(z+1) - Gamma(z) G(z) = (-1.97e-31 + 3.01e-32j)
    product with   1000 factors, error at z = 0.7: -0.0001197
    product with  10000 factors, error at z = 0.7: -1.197e-5
    product with 100000 factors, error at z = 0.7: -1.197e-6
    G(1/2) = 0.60324428120944620619  formula: 0.60324428120944620619
    reflection formula at z = 0.3: difference -4.93e-32
    reflection formula at z = 0.45: difference 4.93e-32
    z =  10: error -4.157e-5, -1/(240 z^2) = -4.167e-5
    z =  50: error -1.667e-6, -1/(240 z^2) = -1.667e-6
    z = 200: error -1.042e-7, -1/(240 z^2) = -1.042e-7

## ראו גם

- [סופר-עצרת](%D7%A1%D7%95%D7%A4%D7%A8-%D7%A2%D7%A6%D7%A8%D7%AA.md)
- [היפר-עצרת](%D7%94%D7%99%D7%A4%D7%A8-%D7%A2%D7%A6%D7%A8%D7%AA.md)
- [קבוע גלייזר–קינקלין](%D7%A7%D7%91%D7%95%D7%A2%20%D7%92%D7%9C%D7%99%D7%99%D7%96%D7%A8%E2%80%93%D7%A7%D7%99%D7%A0%D7%A7%D7%9C%D7%99%D7%9F.md)

## הערות שוליים



[^1]: <span dir="ltr">Barnes G-function, English Wikipedia.</span>


---
**בקורס:** [שיעור 11: טורי דיריכלה ופונקציית זטא](../course/11-%D7%98%D7%95%D7%A8%D7%99-%D7%93%D7%99%D7%A8%D7%99%D7%9B%D7%9C%D7%94-%D7%95%D7%96%D7%98%D7%90.md)


---
קטגוריות: [פונקציות זטא](../categories/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%95%D7%AA%20%D7%96%D7%98%D7%90.md)


---
<sub>מבוסס על הערך [Barnes G-function](https://en.wikipedia.org/wiki/Barnes_G-function) בוויקיפדיה האנגלית ([היסטוריית העריכות ומחברים](https://en.wikipedia.org/w/index.php?title=Barnes_G-function&action=history)). התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA%20G%20%D7%A9%D7%9C%20%D7%91%D7%90%D7%A8%D7%A0%D7%A1.wiki)</sub>
