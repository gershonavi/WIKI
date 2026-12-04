# אלגוריתם LLL

**אלגוריתם LLL** (על שם **לנסטרה–לנסטרה–לובאס**, באנגלית: **Lenstra–Lenstra–Lovász lattice basis reduction algorithm**) הוא אלגוריתם ל[צמצום בסיס של סריג](%D7%A6%D7%9E%D7%A6%D7%95%D7%9D%20%D7%A1%D7%A8%D7%99%D7%92.md) הרץ בזמן פולינומי. האלגוריתם הומצא ב-1982 על ידי ארייה לנסטרה, הנדריק לנסטרה ו[לסלו לובאס](https://he.wikipedia.org/wiki/%D7%9C%D7%A1%D7%9C%D7%95_%D7%9C%D7%95%D7%91%D7%90%D7%A1).[^1] בהינתן בסיס $`\mathbf B=\{\mathbf b_1,\dots,\mathbf b_d\}`$ בעל קואורדינטות שלמות ב-$`\mathbb Z^n`$ של [סריג](https://he.wikipedia.org/wiki/%D7%A1%D7%A8%D7%99%D7%92_%28%D7%92%D7%90%D7%95%D7%9E%D7%98%D7%A8%D7%99%D7%94%29) $`L`$, כאשר $`d\le n`$, האלגוריתם מחשב בסיס **מצומצם-LLL** – בסיס של וקטורים קצרים ו"כמעט אורתוגונליים" – בזמן $`O(d^5n\log^3B)`$, כאשר $`B`$ הוא האורך האוקלידי הגדול ביותר של וקטור בבסיס.[^2]

השימושים המקוריים של האלגוריתם היו אלגוריתמים בזמן פולינומי לפירוק פולינומים עם מקדמים רציונליים, למציאת קירובים רציונליים סימולטניים למספרים ממשיים ולפתרון בעיית התכנון הלינארי בשלמים בממד קבוע.

## בסיס מצומצם-LLL

יהי $`\mathbf B=\{\mathbf b_1,\dots,\mathbf b_n\}`$ בסיס, ויהי $`\mathbf B^*=\{\mathbf b_1^*,\dots,\mathbf b_n^*\}`$ הבסיס האורתוגונלי המתקבל ממנו ב[תהליך גרם-שמידט](https://he.wikipedia.org/wiki/%D7%AA%D7%94%D7%9C%D7%99%D7%9A_%D7%92%D7%A8%D7%9D-%D7%A9%D7%9E%D7%99%D7%93%D7%98) (ללא נרמול), עם המקדמים



```math
\mu_{i,j}=\frac{\langle\mathbf b_i,\mathbf b_j^*\rangle}{\langle\mathbf b_j^*,\mathbf b_j^*\rangle},\qquad 1\le j\lt i\le n,
```

 כך ש-$`\mathbf b_i=\mathbf b_i^*+\sum_{j\lt i}\mu_{i,j}\mathbf b_j^*`$. הבסיס נקרא **מצומצם-LLL** עם פרמטר $`\delta\in(1/4,1]`$ אם מתקיימים שני תנאים:

- **צמצום גודל**: $`|\mu_{i,j}|\le1/2`$ לכל $`1\le j\lt i\le n`$.
- **תנאי לובאס**: $`\delta\|\mathbf b_{k-1}^*\|^2\le\|\mathbf b_k^*\|^2+\mu_{k,k-1}^2\|\mathbf b_{k-1}^*\|^2`$ לכל $`2\le k\le n`$.

ערך גדול יותר של $`\delta`$ נותן צמצום חזק יותר. במאמר המקורי נבחר $`\delta=3/4`$. הצמצום מוגדר היטב גם עבור $`\delta=1`$, אך זמן הריצה הפולינומי מובטח רק עבור $`\delta\in(1/4,1)`$.

לא ידוע אלגוריתם יעיל לחישוב בסיס שבו וקטורי הבסיס קצרים ככל האפשר בסריגים מממד גדול מ-4. אולם בסיס מצומצם-LLL הוא "כמעט" קצר ככל האפשר: יש חסמים מוחלטים $`c_i\gt1`$ כך שהווקטור הראשון בבסיס ארוך לכל היותר פי $`c_1`$ מהווקטור הקצר ביותר בסריג, הווקטור השני ארוך לכל היותר פי $`c_2`$ מהמינימום העוקב השני, וכן הלאה.

## תכונות

יהי $`\mathbf B`$ בסיס מצומצם-LLL עם פרמטר $`\delta`$ של סריג $`\mathcal L`$, ויהי $`\lambda_1(\mathcal L)`$ אורך הווקטור הקצר ביותר השונה מאפס בסריג. אז:

- $`\|\mathbf b_1\|\le\left(2/\sqrt{4\delta-1}\right)^{n-1}\lambda_1(\mathcal L)`$; בפרט, עבור $`\delta=3/4`$ מתקבל $`\|\mathbf b_1\|\le2^{(n-1)/2}\lambda_1(\mathcal L)`$.
- $`\|\mathbf b_1\|\le\left(2/\sqrt{4\delta-1}\right)^{(n-1)/2}\det(\mathcal L)^{1/n}`$; עבור $`\delta=3/4`$: $`\|\mathbf b_1\|\le2^{(n-1)/4}\det(\mathcal L)^{1/n}`$.
- עבור $`\delta=3/4`$: $`\prod_{i=1}^n\|\mathbf b_i\|\le2^{n(n-1)/4}\det(\mathcal L)`$.

## האלגוריתם

התיאור הבא מבוסס על הספר של הופשטיין, פייפר וסילברמן (עם התיקונים מרשימת הטעויות שלו).[^3] הקלט הוא בסיס $`\mathbf b_1,\dots,\mathbf b_n\in\mathbb Z^m`$ ופרמטר $`1/4\lt\delta\lt1`$ (לרוב $`\delta=3/4`$).

1.  מחשבים את $`\mathbf B^*`$ ואת המקדמים $`\mu_{i,j}`$, ומציבים $`k=2`$.
2.  כל עוד $`k\le n`$:
    1.  עבור $`j=k-1,k-2,\dots,1`$: אם $`|\mu_{k,j}|\gt1/2`$, מחליפים את $`\mathbf b_k`$ ב-$`\mathbf b_k-\lfloor\mu_{k,j}\rceil\mathbf b_j`$ (עיגול לשלם הקרוב) ומעדכנים את המקדמים.
    2.  אם $`\|\mathbf b_k^*\|^2\ge(\delta-\mu_{k,k-1}^2)\|\mathbf b_{k-1}^*\|^2`$ (תנאי לובאס), מגדילים את $`k`$ ב-1.
    3.  אחרת, מחליפים את $`\mathbf b_k`$ ו-$`\mathbf b_{k-1}`$, מעדכנים את $`\mathbf B^*`$, ומציבים $`k=\max(k-1,2)`$.
3.  מחזירים את הבסיס המצומצם.

## דוגמאות

### דוגמה ב-$`\mathbb Z^3`$

נניח שבסיס הסריג נתון על ידי עמודות המטריצה



```math
\begin{pmatrix}1&-1&3\\1&0&5\\1&2&6\end{pmatrix};
```

 אז הבסיס המצומצם הוא העמודות של



```math
\begin{pmatrix}0&1&-1\\1&0&0\\0&1&2\end{pmatrix},
```

 שהוא מצומצם-גודל ומקיים את תנאי לובאס, ולכן מצומצם-LLL (בדקנו בחישוב עם $`\delta=3/4`$).[^4]

### מציאת יחס שלם

האלגוריתם הוא הבסיס לאחד מאלגוריתמי היחס השלם. נניח שמשערים ש-$`r=1.618034`$ הוא קירוב (מעוגל מעט) לשורש של משוואה ריבועית לא ידועה עם מקדמים שלמים. מפעילים את LLL על הסריג ב-$`\mathbb R^4`$ הנפרש על ידי $`[1,0,0,10000r^2]`$, $`[0,1,0,10000r]`$ ו-$`[0,0,1,10000]`$. הווקטור הראשון בבסיס המצומצם הוא צירוף לינארי שלם של שלושת אלה, ולכן הוא מהצורה $`[a,b,c,10000(ar^2+br+c)]`$; וקטור כזה "קצר" רק אם $`a,b,c`$ קטנים ו-$`ar^2+br+c`$ קטן עוד יותר. לכן שלושת הרכיבים הראשונים הם כנראה המקדמים של הפולינום. במקרה זה LLL מוצא את הווקטור $`[1,-1,-1,0.00025]`$ (עד כדי סימן; הרכיב האחרון הוא $`-0.00025156`$), ואכן לפולינום $`x^2-x-1`$ יש שורש השווה ל[יחס הזהב](https://he.wikipedia.org/wiki/%D7%99%D7%97%D7%A1_%D7%94%D7%96%D7%94%D7%91) $`1.6180339887\ldots`$ (בדקנו בחישוב). באותה דרך, מתוך 30 ספרות של $`\sqrt2+\sqrt3`$, האלגוריתם משחזר את הפולינום המינימלי $`x^4-10x^2+1`$ (בדקנו בחישוב).

## שימושים

שימוש מוצלח מוקדם של האלגוריתם היה בהפרכת [השערת מרטנס](%D7%94%D7%A9%D7%A2%D7%A8%D7%AA%20%D7%9E%D7%A8%D7%98%D7%A0%D7%A1.md) על ידי [אנדרו אודליצקו](https://he.wikipedia.org/wiki/%D7%90%D7%A0%D7%93%D7%A8%D7%95_%D7%90%D7%95%D7%93%D7%9C%D7%99%D7%A6%D7%A7%D7%95) והרמן טה רילה ב-1985.[^5] לאלגוריתם שימושים רבים נוספים, בהם אלגוריתמי גילוי באותות MIMO ו[קריפטואנליזה](https://he.wikipedia.org/wiki/%D7%A7%D7%A8%D7%99%D7%A4%D7%98%D7%95%D7%90%D7%A0%D7%9C%D7%99%D7%96%D7%94) של שיטות [הצפנת מפתח ציבורי](https://he.wikipedia.org/wiki/%D7%94%D7%A6%D7%A4%D7%A0%D7%AA_%D7%9E%D7%A4%D7%AA%D7%97_%D7%A6%D7%99%D7%91%D7%95%D7%A8%D7%99): הצפנות מבוססות [בעיית תרמיל הגב](https://he.wikipedia.org/wiki/%D7%91%D7%A2%D7%99%D7%99%D7%AA_%D7%AA%D7%A8%D7%9E%D7%99%D7%9C_%D7%94%D7%92%D7%91), [RSA](https://he.wikipedia.org/wiki/RSA) בהגדרות מסוימות, [NTRU](https://he.wikipedia.org/wiki/NTRU) ועוד. האלגוריתם מאפשר למצוא פתרונות בשלמים לבעיות רבות.

האלגוריתם הוכלל גם לחוגים אוקלידיים ולסדרים;[^6] למשל, יש דוגמאות לצמצום-LLL של בסיס מעל השלמים הגאוסיים $`\mathbb Z[i]`$.

## מימושים

האלגוריתם ממומש בין השאר ב-fpLLL, ב-FLINT (fmpz_lll), ב-GAP (LLLReducedBasis), ב-Magma, ב-Maple, ב-Mathematica (LatticeReduce), ב-NTL, ב-PARI/GP (qflll) וב-SageMath. קיימת גם הוכחת נכונות פורמלית ב-Isabelle/HOL.

## קוד

מימוש מדויק ב[מספרים רציונליים](https://he.wikipedia.org/wiki/%D7%9E%D7%A1%D7%A4%D7%A8_%D7%A8%D7%A6%D7%99%D7%95%D7%A0%D7%9C%D7%99), הבודק את שתי הדוגמאות ואת תנאי ההגדרה:

    from fractions import Fraction as F
    from math import floor, isqrt
    import random

    def dot(u, v):
        return sum(a * b for a, b in zip(u, v))

    def gram_schmidt(B):
        Bs, mu = [], [ [F(0)] * len(B) for _ in B]
        for i, b in enumerate(B):
            v = [F(x) for x in b]
            for j in range(i):
                mu[i][j] = dot(b, Bs[j]) / dot(Bs[j], Bs[j])
                v = [x - mu[i][j] * y for x, y in zip(v, Bs[j])]
            Bs.append(v)
        return Bs, mu

    def lll(B, delta=F(3, 4)):
        B = [list(b) for b in B]
        n, k = len(B), 1
        Bs, mu = gram_schmidt(B)
        while k < n:
            for j in range(k - 1, -1, -1):
                if abs(mu[k][j]) > F(1, 2):
                    q = floor(mu[k][j] + F(1, 2))
                    B[k] = [x - q * y for x, y in zip(B[k], B[j])]
                    Bs, mu = gram_schmidt(B)
            if dot(Bs[k], Bs[k]) >= (delta - mu[k][k - 1] ** 2) * dot(Bs[k - 1], Bs[k - 1]):
                k += 1
            else:
                B[k], B[k - 1] = B[k - 1], B[k]
                Bs, mu = gram_schmidt(B)
                k = max(k - 1, 1)
        return B

    def is_lll_reduced(B, delta=F(3, 4)):
        Bs, mu = gram_schmidt(B)
        size = all(abs(mu[i][j]) <= F(1, 2) for i in range(len(B)) for j in range(i))
        lovasz = all(delta * dot(Bs[k-1], Bs[k-1]) <= dot(Bs[k], Bs[k]) + mu[k][k-1] ** 2 * dot(Bs[k-1], Bs[k-1])
                     for k in range(1, len(B)))
        return size and lovasz

    # example in Z^3: basis vectors are the columns
    R = lll([(1, 1, 1), (-1, 0, 2), (3, 5, 6)])
    print("reduced basis (columns):", R, " LLL-reduced:", is_lll_reduced(R))

    # integer relation for r = 1.618034
    r = F("1.618034")
    R = lll([(1, 0, 0, 10000 * r * r), (0, 1, 0, 10000 * r), (0, 0, 1, 10000)])
    print("first vector:", [str(x) for x in R[0] ], "=", [float(x) for x in R[0] ])

    # minimal polynomial of sqrt(2) + sqrt(3) from 30 digits
    from mpmath import mp, sqrt
    mp.dps = 40
    x = F(str(mp.nstr(sqrt(2) + sqrt(3), 30)))
    C = 10 ** 20
    rows = [ [1 if j == i else 0 for j in range(5)] + [round(C * x ** (4 - i))] for i in range(5)]
    v = lll(rows)[0]
    print("coefficients of x^4..x^0:", v[:5])

    # random check of the bound |b1|^2 <= 2^(n-1) * lambda_1^2 in dimension 3
    random.seed(1)
    worst = 0
    for _ in range(200):
        B = [ [random.randint(-30, 30) for _ in range(3)] for _ in range(3)]
        Bs, _ = gram_schmidt(B)
        if any(dot(b, b) == 0 for b in Bs):
            continue
        b1 = lll(B)[0]
        lam = min(dot(v, v) for c in [(a, b, c) for a in range(-6, 7) for b in range(-6, 7) for c in range(-6, 7)] if any(c)
                  for v in [ [c[0]*B[0][t] + c[1]*B[1][t] + c[2]*B[2][t] for t in range(3)] ])
        worst = max(worst, F(dot(b1, b1), lam))
    print("max |b1|^2 / lambda_1^2 over 200 random lattices:", worst, "(bound 2^(n-1) = 4)")

פלט:

    reduced basis (columns): [ [0, 1, 0], [1, 0, 1], [-1, 0, 2] ]  LLL-reduced: True
    first vector: ['-1', '1', '1', '-6289/25000000'] = [-1.0, 1.0, 1.0, -0.00025156]
    coefficients of x^4..x^0: [1, 0, -10, 0, 1]
    max |b1|^2 / lambda_1^2 over 200 random lattices: 593/419 (bound 2^(n-1) = 4)

## הערות שוליים



[^1]: <span dir="ltr">A. K. Lenstra, H. W. Lenstra Jr., L. Lovász, Factoring polynomials with rational coefficients, Mathematische Annalen 261 (1982), 515–534.</span>

[^2]: <span dir="ltr">S. Galbraith, Mathematics of Public Key Cryptography, Cambridge (2012), chapter 17; P. Q. Nguyen, D. Stehlé, An LLL algorithm with quadratic complexity, SIAM J. Comput. 39 (2009), 874–903.</span>

[^3]: <span dir="ltr">J. Hoffstein, J. Pipher, J. H. Silverman, An Introduction to Mathematical Cryptography, Springer (2008), Theorem 6.68, with errata.</span>

[^4]: <span dir="ltr">W. Bosma, 4. LLL, lecture notes (Radboud University Nijmegen).</span>

[^5]: <span dir="ltr">A. M. Odlyzko, H. J. J. te Riele, Disproof of the Mertens conjecture, J. reine angew. Math. 357 (1985), 138–160.</span>

[^6]: <span dir="ltr">H. Napias, A generalization of the LLL algorithm over euclidean rings or orders, J. Théor. Nombres Bordeaux 8 (1996), 387–396.</span>


---
**בקורס:** [שיעור 19: תורת המספרים האלגברית – שדות מספרים, אידיאלים וחבורת המחלקות](../course/19-%D7%AA%D7%95%D7%A8%D7%AA-%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D-%D7%94%D7%90%D7%9C%D7%92%D7%91%D7%A8%D7%99%D7%AA.md) · [שיעור 19: תורת המספרים האלגברית: שדות מספרים, אידיאלים וחבורת המחלקות](../course/19-%D7%AA%D7%95%D7%A8%D7%AA-%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D-%D7%94%D7%90%D7%9C%D7%92%D7%91%D7%A8%D7%99%D7%AA.md)


---
קטגוריות: [אלגוריתמים בתורת המספרים](../categories/%D7%90%D7%9C%D7%92%D7%95%D7%A8%D7%99%D7%AA%D7%9E%D7%99%D7%9D%20%D7%91%D7%AA%D7%95%D7%A8%D7%AA%20%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D.md) · [גאומטריה של מספרים](../categories/%D7%92%D7%90%D7%95%D7%9E%D7%98%D7%A8%D7%99%D7%94%20%D7%A9%D7%9C%20%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D.md)


---
<sub>מבוסס על הערך [Lenstra–Lenstra–Lovász lattice basis reduction algorithm](https://en.wikipedia.org/wiki/Lenstra%E2%80%93Lenstra%E2%80%93Lov%C3%A1sz_lattice_basis_reduction_algorithm) בוויקיפדיה האנגלית ([היסטוריית העריכות ומחברים](https://en.wikipedia.org/w/index.php?title=Lenstra%E2%80%93Lenstra%E2%80%93Lov%C3%A1sz_lattice_basis_reduction_algorithm&action=history)). התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/%D7%90%D7%9C%D7%92%D7%95%D7%A8%D7%99%D7%AA%D7%9D%20LLL.wiki)</sub>
