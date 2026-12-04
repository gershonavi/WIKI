# חבילת L

בתחום המתמטיקה הנקרא [תורת ההצגות](https://he.wikipedia.org/wiki/%D7%94%D7%A6%D7%92%D7%94_%D7%9C%D7%99%D7%A0%D7%99%D7%90%D7%A8%D7%99%D7%AA), **חבילת L** (באנגלית: **L-packet**) היא אוסף של (מחלקות איזומורפיזם של) הצגות אי-פריקות של חבורה רדוקטיבית מעל שדה מקומי, שאינן ניתנות להבחנה באמצעות L: יש להן אותו פרמטר לנגלנדס, ולכן אותה פונקציית L ואותם גורמי ε. את חבילות ה-L הציג [רוברט לנגלנדס](https://he.wikipedia.org/wiki/%D7%A8%D7%95%D7%91%D7%A8%D7%98_%D7%9C%D7%A0%D7%92%D7%9C%D7%A0%D7%93%D7%A1).[^1][^2]

סיווג ההצגות האי-פריקות מתפצל לשני חלקים: קודם מסווגים את חבילות ה-L, ואחר כך את ההצגות בכל חבילת L. השערות לנגלנדס המקומיות קובעות (בקירוב) שחבילות ה-L של חבורה רדוקטיבית $`G`$ מעל שדה מקומי $`F`$ מפורמטות על ידי הומומורפיזמים מסוימים מחבורת לנגלנדס של $`F`$ לחבורת ה-L של $`G`$, וג'יימס ארתור נתן תיאור משוער של ההצגות בחבילת L נתונה.

## האיברים של חבילת L

עבור הצגות אי-פריקות של חבורות רדוקטיביות מרוכבות קשירות, וולך הוכיח שכל חבילות ה-L מכילות הצגה אחת בלבד. חבילות ה-L, ולכן ההצגות האי-פריקות, מתאימות לקוואזי-קרקטרים של תת-חבורת קרטן, עד כדי צמידות תחת חבורת ויל. גם עבור החבורות הליניאריות הכלליות מעל שדות מקומיים, בכל חבילת L יש הצגה אחת בלבד (עד כדי איזומורפיזם).

דוגמה לחבילת L היא קבוצת ההצגות מהסדרה הבדידה עם קרקטר אינפיניטסימלי נתון וקרקטר מרכזי נתון. למשל, ההצגות מהסדרה הבדידה של $`\mathrm{SL}_2(\mathbb R)`$ מתקבצות לחבילות L בנות שני איברים.

ארתור (2006) נתן פרמטריזציה משוערת של האיברים של חבילת L במונחי רכיבי הקשירות של $`C/Z`$, כאשר $`Z`$ המרכז של חבורת ה-L, ו-$`C`$ המרכז (centralizer) בחבורת ה-L של $`\mathrm{Im}(\phi)`$, ו-$`\phi`$ ההומומורפיזם מחבורת לנגלנדס לחבורת ה-L המתאים לחבילה.[^3] למשל, בחבורה הליניארית הכללית המרכז של כל תת-קבוצה קשיר בטופולוגיית זריצקי, ולכן לכל חבילות ה-L של החבורה הליניארית הכללית יש איבר אחד. מצד שני, למרכז של תת-קבוצה של החבורה הליניארית הפרויקטיבית הכללית יכול להיות יותר מרכיב אחד, וזה מתאים לכך שלחבילות L של החבורה הליניארית המיוחדת יכול להיות יותר מאיבר אחד.

## קוד

הקוד בודק שתי עובדות הקשורות לחבילות של $`\mathrm{SL}_2`$. מעל שדה סופי, אחרי צמצום מ-$`\mathrm{GL}_2(\mathbb F_q)`$ ל-$`\mathrm{SL}_2(\mathbb F_q)`$ שתי הצגות מתפצלות כל אחת לשני חלקים ממימד $`(q \pm 1)/2`$; הקוד בודק שרשימת המימדים של $`\mathrm{SL}_2(\mathbb F_q)`$ נותנת סכום ריבועים $`|\mathrm{SL}_2(\mathbb F_q)|`$ ומספר הצגות השווה למספר מחלקות הצמידות (שנספר ישירות). בנוסף הוא בודק את התופעה שארתור מתאר: למרכז של חבורת קליין $`\{1, \mathrm{diag}(1,-1), w, w\,\mathrm{diag}(1,-1)\}`$ בחבורה $`\mathrm{PGL}_2`$ (חבורת ה-L של $`\mathrm{SL}_2`$) יש 4 איברים, ומכאן חבילה בת 4 הצגות (לבס ולנגלנדס), ואילו המרכז של ההרמות ב-$`\mathrm{GL}_2`$ הוא הסקלרים בלבד.

    # L-packets and component groups.
    # (1) Finite-field shadow: GL_2(F_q) has "packets" of size 1, but restricting to SL_2(F_q) two irreducible representations
    #     of GL_2(F_q) each split into two pieces of dimension (q +- 1)/2.  Check the dimension list of SL_2(F_q):
    #     1, q, (q-3)/2 x (q+1), (q-1)/2 x (q-1), 2 x (q+1)/2, 2 x (q-1)/2:  sum of squares = |SL_2(F_q)| and count = q + 4.
    # (2) Arthur's description: the size of a packet is governed by pi_0 of the centralizer C of Im(phi) modulo the center.
    #     For SL_2 the L-group is PGL_2(C); if Im(phi) is the Klein four-group {1, diag(1,-1), w, w diag(1,-1)},
    #     its centralizer in PGL_2 is finite of order 4 (packet of size 4, Labesse-Langlands), while the centralizer of the
    #     lift in GL_2 is just the scalars (connected: packets of size 1).  We count centralizers over F_p as a proxy.
    from itertools import product

    def class_count(q):
        G = [g for g in product(range(q), repeat=4) if (g[0] * g[3] - g[1] * g[2]) % q == 1]
        m = lambda x, y: ((x[0]*y[0] + x[1]*y[2]) % q, (x[0]*y[1] + x[1]*y[3]) % q, (x[2]*y[0] + x[3]*y[2]) % q, (x[2]*y[1] + x[3]*y[3]) % q)
        inv = lambda x: (x[3], (-x[1]) % q, (-x[2]) % q, x[0])
        seen, n = set(), 0
        for g in G:
            if g not in seen:
                n += 1
                seen |= {m(m(h, g), inv(h)) for h in G}
        return n

    for q in (3, 5, 7, 11, 13):
        dims = [1, q] + [q + 1] * ((q - 3) // 2) + [q - 1] * ((q - 1) // 2) + [(q + 1) // 2] * 2 + [(q - 1) // 2] * 2
        cc = class_count(q) if q <= 7 else None
        print("q = %2d: SL_2(F_q): %d irreducible representations%s, sum of squares %d = |SL_2(F_q)| = %d: %s"
              % (q, len(dims), (" (= %d conjugacy classes, counted)" % cc) if cc else "", sum(d * d for d in dims),
                 q * (q * q - 1), sum(d * d for d in dims) == q * (q * q - 1)))

    p = 7
    mul = lambda x, y: ((x[0]*y[0] + x[1]*y[2]) % p, (x[0]*y[1] + x[1]*y[3]) % p, (x[2]*y[0] + x[3]*y[2]) % p, (x[2]*y[1] + x[3]*y[3]) % p)
    GL = [g for g in product(range(p), repeat=4) if (g[0] * g[3] - g[1] * g[2]) % p]
    def proj_equal(x, y):                                  # equal in PGL_2: x = c y for a scalar c
        return any(all((c * b - a) % p == 0 for a, b in zip(x, y)) for c in range(1, p))
    h1, h2 = (1, 0, 0, p - 1), (0, 1, 1, 0)
    cent_PGL = [g for g in GL if proj_equal(mul(g, h1), mul(h1, g)) and proj_equal(mul(g, h2), mul(h2, g))]
    cent_GL = [g for g in GL if mul(g, h1) == mul(h1, g) and mul(g, h2) == mul(h2, g)]
    print("\nover F_%d: centralizer of the Klein four-group in PGL_2 has order %d (= %d elements of GL_2 / %d scalars);"
          % (p, len(cent_PGL) // (p - 1), len(cent_PGL), p - 1))
    print("        centralizer of the lifted elements in GL_2: %d elements = the %d scalars" % (len(cent_GL), p - 1))

פלט:

    q =  3: SL_2(F_q): 7 irreducible representations (= 7 conjugacy classes, counted), sum of squares 24 = |SL_2(F_q)| = 24: True
    q =  5: SL_2(F_q): 9 irreducible representations (= 9 conjugacy classes, counted), sum of squares 120 = |SL_2(F_q)| = 120: True
    q =  7: SL_2(F_q): 11 irreducible representations (= 11 conjugacy classes, counted), sum of squares 336 = |SL_2(F_q)| = 336: True
    q = 11: SL_2(F_q): 15 irreducible representations, sum of squares 1320 = |SL_2(F_q)| = 1320: True
    q = 13: SL_2(F_q): 17 irreducible representations, sum of squares 2184 = |SL_2(F_q)| = 2184: True

    over F_7: centralizer of the Klein four-group in PGL_2 has order 4 (= 24 elements of GL_2 / 6 scalars);
            centralizer of the lifted elements in GL_2: 6 elements = the 6 scalars

## ראו גם

- [חבורה אנדוסקופית](%D7%97%D7%91%D7%95%D7%A8%D7%94%20%D7%90%D7%A0%D7%93%D7%95%D7%A1%D7%A7%D7%95%D7%A4%D7%99%D7%AA.md)
- [הלמה היסודית (תוכנית לנגלנדס)](%D7%94%D7%9C%D7%9E%D7%94%20%D7%94%D7%99%D7%A1%D7%95%D7%93%D7%99%D7%AA%20%28%D7%AA%D7%95%D7%9B%D7%A0%D7%99%D7%AA%20%D7%9C%D7%A0%D7%92%D7%9C%D7%A0%D7%93%D7%A1%29.md)
- [תוכנית לנגלנדס](https://he.wikipedia.org/wiki/%D7%AA%D7%95%D7%9B%D7%A0%D7%99%D7%AA_%D7%9C%D7%A0%D7%92%D7%9C%D7%A0%D7%93%D7%A1)

## לקריאה נוספת

- <span dir="ltr">J.-P. Labesse, Introduction to endoscopy, in: Representation Theory of Real Reductive Lie Groups, Contemp. Math. 472, AMS, 2008, 175–213.</span>

## הערות שוליים



[^1]: <span dir="ltr">R. P. Langlands, On the classification of irreducible representations of real algebraic groups, in: Representation Theory and Harmonic Analysis on Semisimple Lie Groups, Math. Surveys Monogr. 31, AMS, 1989, 101–170 (preprint 1973).</span>

[^2]: <span dir="ltr">J.-P. Labesse, R. P. Langlands, L-indistinguishability for SL(2), Canadian Journal of Mathematics 31 (1979), 726–785.</span>

[^3]: <span dir="ltr">J. Arthur, A note on L-packets, Pure and Applied Mathematics Quarterly 2 (2006), 199–217.</span>


---
**בקורס:** [שיעור 23: תבניות אוטומורפיות ותוכנית לנגלנדס](../course/23-%D7%AA%D7%95%D7%9B%D7%A0%D7%99%D7%AA-%D7%9C%D7%A0%D7%92%D7%9C%D7%A0%D7%93%D7%A1.md)


---
קטגוריות: [תבניות אוטומורפיות](../categories/%D7%AA%D7%91%D7%A0%D7%99%D7%95%D7%AA%20%D7%90%D7%95%D7%98%D7%95%D7%9E%D7%95%D7%A8%D7%A4%D7%99%D7%95%D7%AA.md)


---
<sub>מבוסס על הערך [L-packet](https://en.wikipedia.org/wiki/L-packet) בוויקיפדיה האנגלית ([היסטוריית העריכות ומחברים](https://en.wikipedia.org/w/index.php?title=L-packet&action=history)). התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/%D7%97%D7%91%D7%99%D7%9C%D7%AA%20L.wiki)</sub>
