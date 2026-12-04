# המשוואה x^y=y^x

ב[מתמטיקה](https://he.wikipedia.org/wiki/%D7%9E%D7%AA%D7%9E%D7%98%D7%99%D7%A7%D7%94), פעולת ה[חזקה](https://he.wikipedia.org/wiki/%D7%97%D7%96%D7%A7%D7%94_%28%D7%9E%D7%AA%D7%9E%D7%98%D7%99%D7%A7%D7%94%29) אינה [קומוטטיבית](https://he.wikipedia.org/wiki/%D7%A4%D7%A2%D7%95%D7%9C%D7%94_%D7%A7%D7%95%D7%9E%D7%95%D7%98%D7%98%D7%99%D7%91%D7%99%D7%AA) באופן כללי: בדרך כלל $`x^y\ne y^x`$. עם זאת, ל**משוואה** (באנגלית: **Equation x<sup>y</sup> = y<sup>x</sup>**)



```math
x^y = y^x
```

 יש אינסוף פתרונות. במספרים הממשיים החיוביים הם מורכבים מהישר $`x=y`$ ומעקום חלק שחותך את הישר בנקודה $`(e,e)`$, כאשר $`e`$ הוא [בסיס הלוגריתם הטבעי](https://he.wikipedia.org/wiki/E_%28%D7%A7%D7%91%D7%95%D7%A2_%D7%9E%D7%AA%D7%9E%D7%98%D7%99%29). הפתרון היחיד בשלמים חיוביים שנמצא על העקום הוא $`2^4=4^2`$.[^1]

## היסטוריה

המשוואה מוזכרת במכתב של [דניאל ברנולי](https://he.wikipedia.org/wiki/%D7%93%D7%A0%D7%99%D7%90%D7%9C_%D7%91%D7%A8%D7%A0%D7%95%D7%9C%D7%99) ל[כריסטיאן גולדבך](https://he.wikipedia.org/wiki/%D7%9B%D7%A8%D7%99%D7%A1%D7%98%D7%99%D7%90%D7%9F_%D7%92%D7%95%D7%9C%D7%93%D7%91%D7%9A) מ-29 ביוני 1728.[^2] במכתב נטען שכאשר $`x\ne y`$, הפתרונות היחידים ב[מספרים טבעיים](https://he.wikipedia.org/wiki/%D7%9E%D7%A1%D7%A4%D7%A8_%D7%98%D7%91%D7%A2%D7%99) הם $`(2,4)`$ ו-$`(4,2)`$, אף שיש אינסוף פתרונות ב[מספרים רציונליים](https://he.wikipedia.org/wiki/%D7%9E%D7%A1%D7%A4%D7%A8_%D7%A8%D7%A6%D7%99%D7%95%D7%A0%D7%9C%D7%99), כמו $`\left(\tfrac{27}{8}, \tfrac{9}{4}\right)`$ ו-$`\left(\tfrac{9}{4}, \tfrac{27}{8}\right)`$.[^3][^4] יש גם זוגות של [מספרים אלגבריים](https://he.wikipedia.org/wiki/%D7%9E%D7%A1%D7%A4%D7%A8_%D7%90%D7%9C%D7%92%D7%91%D7%A8%D7%99), כמו $`\sqrt 3`$ ו-$`3\sqrt 3`$, או $`\sqrt[3]4`$ ו-$`4\sqrt[3]4`$.

התשובה של גולדבך (31 בינואר 1729) מכילה פתרון כללי של המשוואה, שהתקבל מההצבה $`y=vx`$. פתרון דומה מצא [לאונרד אוילר](https://he.wikipedia.org/wiki/%D7%9C%D7%90%D7%95%D7%A0%D7%A8%D7%93_%D7%90%D7%95%D7%99%D7%9C%D7%A8).

י. ואן הנגל הראה שאם $`r,n`$ שלמים חיוביים ו-$`r\ge3`$, אז $`r^{r+n} \gt (r+n)^r`$.[^5] לכן, כדי למצוא פתרונות בטבעיים עם $`x\lt y`$, מספיק לבדוק את $`x=1`$ (אין פתרון, כי $`1^y=1\lt y`$) ואת $`x=2`$ (שנותן רק $`y=4`$, כי $`2^y\gt y^2`$ לכל $`y\ge5`$).

הבעיה נדונה בפרסומים רבים. ב-1960 היא הופיעה בתחרות פטנם,[^6] ובעקבות זאת הרחיב אלווין האוסנר את התוצאות ל[שדות מספרים](https://he.wikipedia.org/wiki/%D7%A9%D7%93%D7%94_%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D).[^7]

## פתרונות ממשיים חיוביים

### הצגה פרמטרית

הדרך הפשוטה ביותר למצוא את הפתרונות הלא-טריוויאליים היא להניח $`x\ne y`$ ולהציב $`y=vx`$. אז



```math
(vx)^x = x^{vx} = \left(x^v\right)^x.
```

 העלאה של שני האגפים בחזקת $`1/x`$ וחלוקה ב-$`x`$ נותנות $`v = x^{v-1}`$. לכן הפתרונות הלא-טריוויאליים במספרים ממשיים חיוביים נתונים על ידי ההצגה הפרמטרית



```math
x = v^{1/(v-1)}, \qquad y = v^{v/(v-1)}, \qquad v\gt0,\ v\ne1.
```

 קבוצת הפתרונות המלאה היא אפוא



```math
\{(x,y) : y=x\} \cup \left\{\left(v^{1/(v-1)},v^{v/(v-1)}\right) : v \gt 0,\ v \neq 1\right\}.
```

 החלפת $`v`$ ב-$`1/v`$ מחליפה בין $`x`$ ל-$`y`$. הבחירה $`v=2`$ (או $`v=\tfrac12`$) נותנת את הפתרון בשלמים $`4^2=2^4`$, $`v=3`$ נותנת $`\left(\sqrt3,3\sqrt3\right)`$, ו-$`v=4`$ נותנת $`\left(\sqrt[3]4,4\sqrt[3]4\right)`$.

### פתרונות רציונליים

הבחירה $`v=1+\tfrac1n`$ עבור $`n`$ טבעי נותנת את הפתרונות הרציונליים



```math
x=\left(1+\frac1n\right)^n,\qquad y=\left(1+\frac1n\right)^{n+1}.
```

 עבור $`n=1`$ מתקבל $`(2,4)`$, ועבור $`n=2`$ מתקבל $`\left(\tfrac94,\tfrac{27}8\right)`$. ידוע שאלה כל הפתרונות הרציונליים החיוביים עם $`x\lt y`$.

### נקודת החיתוך

הפתרונות הטריוויאליים והלא-טריוויאליים נפגשים כאשר $`v=1`$. אי אפשר להציב $`v=1`$ בנוסחאות ישירות, אבל אפשר לקחת [גבול](https://he.wikipedia.org/wiki/%D7%92%D7%91%D7%95%D7%9C_%D7%A9%D7%9C_%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%94). נוח להציב $`v=1+1/n`$ ולשאוף עם $`n\to\infty`$:



```math
x = \lim_{v\to 1}v^{1/(v-1)} = \lim_{n\to\infty}\left(1+\frac 1n\right)^n = e.
```

 לכן הישר $`y=x`$ והעקום הלא-טריוויאלי נחתכים בנקודה $`x=y=e`$.

### נגזרת ותכונה גאומטרית

על הישר $`y=x`$ הנגזרת היא 1. על העקום אפשר לחשב אותה כ-$`\tfrac{dy/dv}{dx/dv}`$, ומתקבל



```math
\frac{dy}{dx} = v^2\,\frac{v-1-\ln v}{v-1-v\ln v},\qquad v\gt0,\ v\ne1.
```



מההצגה הפרמטרית נובעת תכונה גאומטרית של העקום: הוא ה**איזוקלינה** שבה פונקציות החזקה $`y=t^v`$ (כפונקציה של $`t`$) הן בעלות שיפוע $`v^2`$. אכן, השיפוע של $`t^v`$ הוא $`v\,t^{v-1}`$, והוא שווה ל-$`v^2`$ בדיוק כאשר $`t^{v-1}=v`$, כלומר בנקודה $`t=v^{1/(v-1)}`$, שבה $`t^v=v^{v/(v-1)}`$. למשל, ל-$`y=t^8`$ יש שיפוע $`8^2=64`$ בנקודה $`\left(\sqrt[7]{8},\ \sqrt[7]{8}^{\,8}\right)`$, שנמצאת על העקום $`x^y=y^x`$.

### הצגה מפורשת בעזרת פונקציית W של למברט

אפשר לכתוב את הפתרונות הלא-טריוויאליים במפורש בעזרת [פונקציית W של למברט](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA_W_%D7%A9%D7%9C_%D7%9C%D7%9E%D7%91%D7%A8%D7%98), שמוגדרת על ידי $`W(c)e^{W(c)}=c`$. נכתוב את המשוואה בצורה $`ae^a=c`$:



```math
y^x = x^y = e^{y\ln x}\ \Longrightarrow\ y\,e^{-y\frac{\ln x}{x} } = 1\ \Longrightarrow\ \left(-y\frac{\ln x}{x}\right)e^{-y\frac{\ln x}{x} } = -\frac{\ln x}{x}.
```

 (השוויון השני מתקבל מכפל ב-$`e^{-y\ln x}`$ והעלאה בחזקת $`1/x`$, והשלישי מכפל ב-$`-\tfrac{\ln x}{x}`$.) לכן



```math
-y\frac{\ln x}{x}=W\left(-\frac{\ln x}{x}\right),\qquad y=\exp\left(-W\left(-\frac{\ln x}{x}\right)\right),
```

 כאשר בשלב האחרון השתמשנו בזהות $`W(z)/z=e^{-W(z)}`$.

לפונקציה $`W`$ יש שני ענפים ממשיים על הקטע $`\left[-\tfrac1e,0\right)`$: הענף הראשי $`W_0\ge-1`$ והענף $`W_{-1}\le-1`$. מתקיים $`W_0\left(-\tfrac{\ln x}{x}\right)=-\ln x`$ עבור $`0\lt x\le e`$, ו-$`W_{-1}\left(-\tfrac{\ln x}{x}\right)=-\ln x`$ עבור $`x\ge e`$. הענפים האלה נותנים את הפתרון הטריוויאלי $`y=x`$, ולכן הפתרונות הלא-טריוויאליים הם



```math
y = \begin{cases} \exp\left(-W_0\left(-\frac{\ln x}{x}\right)\right), & x \gt e,\\ \exp\left(-W_{-1}\left(-\frac{\ln x}{x}\right)\right), & 1 \lt x \lt e. \end{cases}
```

 עבור $`0\lt x\le1`$ מתקיים $`-\tfrac{\ln x}{x}\ge0`$, ושם יש רק הענף $`W_0`$, שנותן את הפתרון הטריוויאלי.

### אסימפטוטה

כאשר $`x \to \infty`$, לפתרון הלא-טריוויאלי יש [אסימפטוטה](https://he.wikipedia.org/wiki/%D7%90%D7%A1%D7%99%D7%9E%D7%A4%D7%98%D7%95%D7%98%D7%94) אופקית $`y = 1`$. פיתוח מדויק יותר הוא



```math
y = 1 + \frac{\ln x}{x} + \frac{3}{2} \frac{(\ln x)^2}{x^2} + \cdots.
```

 הוא נובע מהטור $`W_0(z)=z-z^2+\tfrac32z^3-\cdots`$: עם $`L=\tfrac{\ln x}{x}`$ מתקבל $`-W_0(-L)=L+L^2+\cdots`$, ו-$`e^{L+L^2}=1+L+\tfrac32L^2+\cdots`$.

## פתרונות ממשיים אחרים

יש גם פתרונות שבהם $`x`$ או $`y`$ שליליים. בשלמים, הפתרונות היחידים עם $`x\ne y`$ ו-$`|x|,|y|\le30`$ הם $`(2,4)`$, $`(4,2)`$, $`(-2,-4)`$ ו-$`(-4,-2)`$. אכן, $`(-2)^{-4}=\tfrac1{16}=(-4)^{-2}`$. בדקנו זאת בחישוב. כמו כן, הפתרון הטריוויאלי $`y=x`$ נותן פתרונות עם $`x\lt0`$ בכל פעם ש-$`x^x`$ ממשי, למשל $`x=y=-1`$.[^8]

## גרפים דומים

### המשוואה $`\sqrt[x]y = \sqrt[y]x`$

העלאה בחזקת $`xy`$ מראה שהמשוואה $`y^{1/x}=x^{1/y}`$ שקולה ל-$`y^y=x^x`$. הגרף שלה מורכב מהישר $`y=x`$ ומעקום שחותך אותו בנקודה $`\left(\tfrac1e,\tfrac1e\right)`$, שבה לפונקציה $`x^x`$ יש מינימום. העקום מסתיים בנקודות $`(0,1)`$ ו-$`(1,0)`$, ואינו ממשיך לאינסוף. אפשר לכתוב אותו במפורש:



```math
y=e^{W_0(x\ln x)}
```

 עבור $`0\lt x\lt \tfrac1e`$,



```math
y=e^{W_{-1}(x\ln x)}
```

 עבור $`\tfrac1e\lt x\lt 1`$. העקום הזה הוא האיזוקלינה שבה לפונקציות החזקה $`t^v`$ יש שיפוע 1: השיפוע $`v\,t^{v-1}`$ שווה ל-1 בנקודה $`t=v^{-1/(v-1)}`$, וזו הנקודה $`\left(\tfrac1X,\tfrac1Y\right)`$ כאשר $`(X,Y)`$ נקודה על העקום $`X^Y=Y^X`$. באופן דומה, המשוואה $`\sqrt[y]{y}=\sqrt[x]{x}`$ שקולה ל-$`x^y = y^x`$.

### המשוואה $`\log_x y = \log_y x`$

המשוואה שקולה ל-$`(\ln y)^2=(\ln x)^2`$, כלומר ל-$`y=x`$ או $`y=1/x`$. הישר והעקום נחתכים ב-$`(1,1)`$, והעקום שואף ל-0 (ולא ל-1).

## קוד

התוכנית מחשבת את העקום בעזרת פונקציית W ובעזרת ההצגה הפרמטרית, בודקת את נוסחת הנגזרת ואת הפיתוח האסימפטוטי, את אי-השוויון של ואן הנגל, ומוצאת את כל הפתרונות השלמים בתחום קטן.

    from fractions import Fraction as F
    from mpmath import mp, mpf, lambertw, log, exp, e, diff

    mp.dps = 30
    print("Lambert W form:")
    for x in (mpf("1.5"), mpf(2), mpf(4), mpf(10), mpf(100)):
        branch = 0 if x > e else -1
        y = exp(-lambertw(-log(x) / x, branch)).real
        L = log(x) / x
        print(f"  x={mp.nstr(x, 4):5} y={mp.nstr(y, 12):15} x^y-y^x={mp.nstr(x ** y - y ** x, 2):9}",
              "asymptotic:", mp.nstr(1 + L + 1.5 * L ** 2, 8) if x > 5 else "")

    X = lambda v: v ** (1 / (v - 1))
    Y = lambda v: v ** (v / (v - 1))
    for v in (mpf(2), mpf(3), mpf("0.3")):
        print("v =", v, " dy/dx numeric:", mp.nstr(diff(Y, v) / diff(X, v), 10),
              " formula:", mp.nstr(v ** 2 * (v - 1 - log(v)) / (v - 1 - v * log(v)), 10))
    print("near v=1:", mp.nstr(X(1 + mpf(10) ** -12), 8), " e =", mp.nstr(e, 8))

    print("rational solutions:", [(str(F(n + 1, n) ** n), str(F(n + 1, n) ** (n + 1))) for n in range(1, 5)])
    print("van Hengel r^(r+n) > (r+n)^r for 3<=r<60, 1<=n<200:",
          all(r ** (r + n) > (r + n) ** r for r in range(3, 60) for n in range(1, 200)))
    print("integer solutions x!=y, |x|,|y|<=30:",
          [(x, y) for x in range(-30, 31) for y in range(-30, 31) if x and y and x != y and F(x) ** y == F(y) ** x])

הפלט הוא

    Lambert W form:
      x=1.5   y=7.40876468697   x^y-y^x=3.2e-30   asymptotic: 
      x=2.0   y=4.0             x^y-y^x=0.0       asymptotic: 
      x=4.0   y=2.0             x^y-y^x=0.0       asymptotic: 
      x=10.0  y=1.37128857424   x^y-y^x=0.0       asymptotic: 1.309787
      x=100.0 y=1.04951918981   x^y-y^x=-9.6e-28  asymptotic: 1.0492328
    v = 2.0  dy/dx numeric: -3.177398899  formula: -3.177398899
    v = 3.0  dy/dx numeric: -6.260424915  formula: -6.260424915
    v = 0.3  dy/dx numeric: -0.1338738493  formula: -0.1338738493
    near v=1: 2.7182818  e = 2.7182818
    rational solutions: [('2', '4'), ('9/4', '27/8'), ('64/27', '256/81'), ('625/256', '3125/1024')]
    van Hengel r^(r+n) > (r+n)^r for 3<=r<60, 1<=n<200: True
    integer solutions x!=y, |x|,|y|<=30: [(-4, -2), (-2, -4), (2, 4), (4, 2)]

## ראו גם

- [משוואה דיופנטית](https://he.wikipedia.org/wiki/%D7%9E%D7%A9%D7%95%D7%95%D7%90%D7%94_%D7%93%D7%99%D7%95%D7%A4%D7%A0%D7%98%D7%99%D7%AA)
- [המשוואה האופטית](%D7%94%D7%9E%D7%A9%D7%95%D7%95%D7%90%D7%94%20%D7%94%D7%90%D7%95%D7%A4%D7%98%D7%99%D7%AA.md)

## הערות שוליים



[^1]: <span dir="ltr">L. Lóczi, On commutative and associative powers, KöMaL (translation of: Mikor kommutatív, illetve asszociatív a hatványozás?).</span>

[^2]: <span dir="ltr">D. Singmaster, Sources in recreational mathematics: an annotated bibliography, 8th preliminary edition.</span>

[^3]: <span dir="ltr">M. Sved, On the rational solutions of x<sup>y</sup> = y<sup>x</sup>, Mathematics Magazine 63 (1990), 30–33.</span>

[^4]: <span dir="ltr">L. E. Dickson, History of the Theory of Numbers, Vol. II, Washington, 1920, p. 687.</span>

[^5]: <span dir="ltr">J. van Hengel, Beweis des Satzes, dass unter allen reellen positiven ganzen Zahlen nur das Zahlenpaar 4 und 2 für a und b der Gleichung a<sup>b</sup> = b<sup>a</sup> genügt, Pr. Gymn. Emmerich, 1888.</span>

[^6]: <span dir="ltr">A. M. Gleason, R. E. Greenwood, L. M. Kelly, The William Lowell Putnam Mathematical Competition Problems and Solutions: 1938–1964, MAA, 1980, p. 59 (1960, afternoon session, problem 1).</span>

[^7]: <span dir="ltr">A. Hausner, Algebraic number fields and the Diophantine equation m<sup>n</sup> = n<sup>m</sup>, American Mathematical Monthly 68 (1961), 856–861.</span>

[^8]: בערך האנגלי מובאת כדוגמה הנקודה $`x=1/\sqrt[3]{-2}`$, $`y=-2/\sqrt[3]{-2}`$, שמתקבלת מההצגה הפרמטרית עם $`v=-2`$. אבל כאן $`x=-2^{-1/3}\lt0`$ ו-$`y=2^{2/3}`$ אי-רציונלי, ולכן $`x^y`$ אינו מספר ממשי. ההצגה הפרמטרית אינה תקפה עבור $`v\lt0`$, כי בגזירתה העלינו בחזקת $`1/x`$.


---
**בקורס:** [שיעור 8: משוואות דיופנטיות וסכומי ריבועים](../course/08-%D7%9E%D7%A9%D7%95%D7%95%D7%90%D7%95%D7%AA-%D7%93%D7%99%D7%95%D7%A4%D7%A0%D7%98%D7%99%D7%95%D7%AA.md)


---
קטגוריות: [משוואות דיופנטיות](../categories/%D7%9E%D7%A9%D7%95%D7%95%D7%90%D7%95%D7%AA%20%D7%93%D7%99%D7%95%D7%A4%D7%A0%D7%98%D7%99%D7%95%D7%AA.md)


---
<sub>מבוסס על הערך [Equation xy = yx](https://en.wikipedia.org/wiki/Equation_xy_%3D_yx) בוויקיפדיה האנגלית ([היסטוריית העריכות ומחברים](https://en.wikipedia.org/w/index.php?title=Equation_xy_%3D_yx&action=history)). התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/%D7%94%D7%9E%D7%A9%D7%95%D7%95%D7%90%D7%94%20x%5Ey%3Dy%5Ex.wiki)</sub>
