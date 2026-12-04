# מכניקת קוונטים p-אדית

**מכניקת קוונטים $`p`$-אדית** (באנגלית: **p-adic quantum mechanics**) היא אוסף של מאמצי מחקר קשורים בפיזיקה קוונטית, המחליפים את המספרים הממשיים ב[מספרים $`p`$-אדיים](https://he.wikipedia.org/wiki/%D7%9E%D7%A1%D7%A4%D7%A8_p-%D7%90%D7%93%D7%99). מבחינה היסטורית, המחקר הזה נוצר בעקבות הגילוי שאמפליטודת ונציאנו של המיתר הבוזוני הפתוח, המחושבת בעזרת אינטגרל על המספרים הממשיים, ניתנת להכללה למספרים ה-$`p`$-אדיים.[^1] ההבחנה הזו פתחה את חקר תורת המיתרים ה-$`p`$-אדית.[^2]

גישה אחרת בוחנת חלקיקים בבור פוטנציאל $`p`$-אדי, במטרה למצוא פתרונות עם פונקציות גל מרוכבות המשתנות באופן חלק. לחלופין, אפשר לבחון חלקיקים בבורות פוטנציאל $`p`$-אדיים ולחפש פונקציות גל עם ערכים $`p`$-אדיים; אז מתעוררת הבעיה של הפירוש ההסתברותי של פונקציית הגל ה-$`p`$-אדית. מכיוון שאין משוואת שרדינגר $`p`$-אדית מתאימה, משתמשים במקום זאת באינטגרלי מסלול. כמה מערכות חד-ממדיות נחקרו בעזרת ניסוח אינטגרל המסלול, ובהן החלקיק החופשי, החלקיק בשדה קבוע והמתנד ההרמוני.[^3]

## אמפליטודות אדליות

אמפליטודת ונציאנו המקומית במקום $`v`$ של $`\mathbb Q`$ (ממשי או $`p`$-אדי) היא



```math
A_v(a, b) = \int_{\mathbb Q_v}|x|_v^{a-1}|1-x|_v^{b-1}\,dx = \frac{Z_v(a)Z_v(b)Z_v(c)}{Z_v(1-a)Z_v(1-b)Z_v(1-c)}, \qquad a + b + c = 1,
```

 כאשר $`Z_p(s) = (1 - p^{-s})^{-1}`$ ו-$`Z_\infty(s) = \pi^{-s/2}\Gamma(s/2)`$. מכיוון ש-$`\prod_p Z_p = \zeta`$ ו-$`\xi = Z_\infty\zeta`$ מקיימת את משוואת הפונקציה $`\xi(s) = \xi(1-s)`$ של [פונקציית הזטא של רימן](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA_%D7%96%D7%98%D7%90_%D7%A9%D7%9C_%D7%A8%D7%99%D7%9E%D7%9F), מתקבלת **נוסחת המכפלה של פרוינד וויטן**: $`A_\infty(a, b)\prod_p A_p(a, b) = 1`$ (במובן של המשכה אנליטית).

## קוד

הקוד מחשב את האמפליטודה הממשית בשתי דרכים (אינטגרציה נומרית, וסכום שלושה אינטגרלי בטא של אוילר), ואת האמפליטודות ה-$`p`$-אדיות כסכום על הקליפות $`|x|_p = p^k`$, שמידת האר שלהן $`(1 - 1/p)p^k`$, ומשווה לנוסחאות. לבסוף הוא בודק את נוסחת המכפלה האדלית, גם עבור ערכים מרוכבים של $`a, b`$.

    # p-adic string amplitudes and the Freund-Witten adelic product formula.
    # Local Veneziano amplitudes (with c = 1 - a - b):
    #   A_v(a, b) = int_{Q_v} |x|_v^(a-1) |1-x|_v^(b-1) dx = Z_v(a) Z_v(b) Z_v(c) / (Z_v(1-a) Z_v(1-b) Z_v(1-c)),
    # with Z_p(s) = 1/(1 - p^(-s)) and Z_inf(s) = pi^(-s/2) Gamma(s/2).  Since prod_p Z_p = zeta and xi = Z_inf * zeta
    # satisfies xi(s) = xi(1 - s), the product over all places is 1.
    from mpmath import mp, mpf, mpc, quad, gamma, pi, zeta, inf, nsum, beta
    mp.dps = 20
    Zp = lambda s, p: 1 / (1 - mpf(p) ** (-s))
    Zinf = lambda s: pi ** (-s / 2) * gamma(s / 2)
    formula = lambda Z, a, b: Z(a) * Z(b) * Z(1 - a - b) / (Z(1 - a) * Z(1 - b) * Z(a + b))

    a, b = mpf('0.3'), mpf('0.4')
    # real place: integrate directly (the integrand is |x|^(a-1)|1-x|^(b-1), singular at 0 and 1)
    f = lambda x: abs(x) ** (a - 1) * abs(1 - x) ** (b - 1)
    g = lambda t: f(1 / t) / t ** 2                       # x = 1/t maps |x| > 1 to |t| < 1
    real = quad(f, [-1, 0, 0.5, 1]) + quad(g, [-1, 0]) + quad(g, [0, 1])
    # the three pieces x < 0, 0 < x < 1, x > 1 are Euler beta integrals: B(a, c) + B(a, b) + B(b, c)
    exact = beta(a, b) + beta(a, 1 - a - b) + beta(b, 1 - a - b)
    print("real place:  numerical integral = %s, three beta integrals = %s, Gamma-formula = %s"
          % (mp.nstr(real, 8), mp.nstr(exact, 15), mp.nstr(formula(Zinf, a, b), 15)))

    # p-adic place: sum over shells |x| = p^k (Haar measure of {|x| = p^k} is (1 - 1/p) p^k)
    for p in (2, 3, 5, 7):
        s_small = (1 - mpf(1) / p) * nsum(lambda k: mpf(p) ** (-k * a), [1, inf])            # |x| < 1
        s_large = (1 - mpf(1) / p) * nsum(lambda k: mpf(p) ** (k * (a + b - 1)), [1, inf])    # |x| > 1, |1-x| = |x|
        s_unit = mpf(p - 2) / p + (1 - mpf(1) / p) * nsum(lambda j: mpf(p) ** (-j * b), [1, inf])  # |x| = 1
        print("p = %d:  integral = %s, zeta_p-formula = %s" % (p, mp.nstr(s_small + s_large + s_unit, 12),
                                                             mp.nstr(formula(lambda s: Zp(s, p), a, b), 12)))

    # adelic product: A_inf * prod_p A_p = 1, with prod_p computed through zeta(s) = prod_p Z_p(s)
    for a, b in ((mpf('0.3'), mpf('0.4')), (mpc('0.2', '1.5'), mpc('0.35', '-0.7'))):
        glob = formula(zeta, a, b)
        print("a = %s, b = %s:  A_inf * prod_p A_p = %s" % (a, b, mp.nstr(formula(Zinf, a, b) * glob, 12)))

פלט:

    real place:  numerical integral = 16.233806, three beta integrals = 16.2338061726457, Gamma-formula = 16.2338061726457
    p = 2:  integral = 5.89120615363, zeta_p-formula = 5.89120615363
    p = 3:  integral = 4.95679605715, zeta_p-formula = 4.95679605715
    p = 5:  integral = 4.06320973269, zeta_p-formula = 4.06320973269
    p = 7:  integral = 3.6043144158, zeta_p-formula = 3.6043144158
    a = 0.3, b = 0.4:  A_inf * prod_p A_p = 1.0
    a = (0.2 + 1.5j), b = (0.35 - 0.7j):  A_inf * prod_p A_p = (1.0 + 2.36872654863e-21j)

## ראו גם

- [אנליזה p-אדית](%D7%90%D7%A0%D7%9C%D7%99%D7%96%D7%94%20p-%D7%90%D7%93%D7%99%D7%AA.md)
- [מספר p-אדי](https://he.wikipedia.org/wiki/%D7%9E%D7%A1%D7%A4%D7%A8_p-%D7%90%D7%93%D7%99)

## הערות שוליים



[^1]: <span dir="ltr">P. G. O. Freund, M. Olson, Non-archimedean strings, Physics Letters B 199 (1987), 186–190.</span>

[^2]: <span dir="ltr">P. G. O. Freund, E. Witten, Adelic string amplitudes, Physics Letters B 199 (1987), 191–194.</span>

[^3]: <span dir="ltr">V. S. Vladimirov, I. V. Volovich, E. I. Zelenov, p-Adic Analysis and Mathematical Physics, World Scientific, 1994.</span>


---
**בקורס:** [שיעור 19: תורת המספרים האלגברית – שדות מספרים, אידיאלים וחבורת המחלקות](../course/19-%D7%AA%D7%95%D7%A8%D7%AA-%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D-%D7%94%D7%90%D7%9C%D7%92%D7%91%D7%A8%D7%99%D7%AA.md) · [שיעור 19: תורת המספרים האלגברית: שדות מספרים, אידיאלים וחבורת המחלקות](../course/19-%D7%AA%D7%95%D7%A8%D7%AA-%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D-%D7%94%D7%90%D7%9C%D7%92%D7%91%D7%A8%D7%99%D7%AA.md)


---
קטגוריות: [מספרים p-אדיים](../categories/%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D%20p-%D7%90%D7%93%D7%99%D7%99%D7%9D.md)


---
<sub>מבוסס על הערך [P-adic quantum mechanics](https://en.wikipedia.org/wiki/P-adic_quantum_mechanics) בוויקיפדיה האנגלית ([היסטוריית העריכות ומחברים](https://en.wikipedia.org/w/index.php?title=P-adic_quantum_mechanics&action=history)). התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/%D7%9E%D7%9B%D7%A0%D7%99%D7%A7%D7%AA%20%D7%A7%D7%95%D7%95%D7%A0%D7%98%D7%99%D7%9D%20p-%D7%90%D7%93%D7%99%D7%AA.wiki)</sub>
