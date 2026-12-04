# סימן פוכהמר q

ב[קומבינטוריקה](https://he.wikipedia.org/wiki/%D7%A7%D7%95%D7%9E%D7%91%D7%99%D7%A0%D7%98%D7%95%D7%A8%D7%99%D7%A7%D7%94), **סימן פוכהמר q** (באנגלית: **q-Pochhammer symbol**), שנקרא גם **העצרת המוזזת q**, הוא המכפלה



```math
(a;q)_n = \prod_{k=0}^{n-1} (1-aq^k)=(1-a)(1-aq)(1-aq^2)\cdots(1-aq^{n-1}),
```

 עם $`(a;q)_0 = 1`$. זהו אנלוג q של סימן פוכהמר (העצרת העולה) $`x^{(n)} = x(x+1)\cdots(x+n-1)`$, במובן ש-



```math
\lim_{q\to1} \frac{(q^x;q)_n}{(1-q)^n} = x^{(n)}.
```

 אכן, $`\tfrac{1-q^{x+k} }{1-q}\to x+k`$ כש-$`q\to 1`$. סימן פוכהמר q הוא אבן בניין מרכזית בבניית אנלוגים q; למשל, בתורת ה[טורים ההיפרגאומטריים](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%94_%D7%94%D7%99%D7%A4%D7%A8%D7%92%D7%90%D7%95%D7%9E%D7%98%D7%A8%D7%99%D7%AA) הבסיסיים הוא ממלא את התפקיד שסימן פוכהמר הרגיל ממלא בתורת הטורים ההיפרגאומטריים המוכללים.

בניגוד לסימן פוכהמר הרגיל, אפשר להרחיב את סימן פוכהמר q למכפלה אינסופית:



```math
(a;q)_\infty = \prod_{k=0}^{\infty} (1-aq^k).
```

 זו [פונקציה אנליטית](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%94_%D7%90%D7%A0%D7%9C%D7%99%D7%98%D7%99%D7%AA) של $`q`$ בתוך [עיגול היחידה](https://he.wikipedia.org/wiki/%D7%9E%D7%A2%D7%92%D7%9C_%D7%94%D7%99%D7%97%D7%99%D7%93%D7%94), ואפשר להתייחס אליה גם כאל [טור חזקות](https://he.wikipedia.org/wiki/%D7%98%D7%95%D7%A8_%D7%97%D7%96%D7%A7%D7%95%D7%AA) פורמלי ב-$`q`$. המקרה הפרטי



```math
\phi(q) = (q;q)_\infty=\prod_{k=1}^\infty (1-q^k)
```

 נקרא **[פונקציית אוילר](%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA%20%D7%90%D7%95%D7%99%D7%9C%D7%A8%20%28%D7%98%D7%95%D7%A8%D7%99%20q%29.md)** (אין לבלבל עם [פונקציית אוילר](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA_%D7%90%D7%95%D7%99%D7%9C%D7%A8) של תורת המספרים), והוא חשוב בקומבינטוריקה, בתורת המספרים ובתורת ה[תבניות המודולריות](https://he.wikipedia.org/wiki/%D7%AA%D7%91%D7%A0%D7%99%D7%AA_%D7%9E%D7%95%D7%93%D7%95%D7%9C%D7%A8%D7%99%D7%AA). למשל, לפי [משפט המספרים המחומשים](https://he.wikipedia.org/wiki/%D7%9E%D7%A9%D7%A4%D7%98_%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D_%D7%94%D7%9E%D7%97%D7%95%D7%9E%D7%A9%D7%99%D7%9D) של אוילר, $`\phi(q)=1-q-q^2+q^5+q^7-q^{12}-q^{15}+\cdots`$.

## זהויות

אפשר לבטא את המכפלה הסופית בעזרת המכפלה האינסופית:



```math
(a;q)_n = \frac{(a;q)_\infty} {(aq^n;q)_\infty},
```

 וזה מרחיב את ההגדרה גם ל-$`n`$ שלם שלילי. כך, עבור $`n`$ אי-שלילי,



```math
(a;q)_{-n} = \frac{1}{(aq^{-n};q)_n}=\prod_{k=1}^n \frac{1}{1-a/q^k}=\frac{(-q/a)^n q^{n(n-1)/2} } {(q/a;q)_n}.
```

 בנוסף,



```math
\prod_{k=n}^\infty (1-aq^k)=(aq^n;q)_\infty = \frac{(a;q)_\infty} {(a;q)_n},
```

 וזה שימושי בפונקציות יוצרות של פונקציות חלוקה.

סימן פוכהמר q מופיע בזהויות רבות של טורי q, במיוחד בפיתוחים לטורים אינסופיים



```math
(x;q)_\infty = \sum_{n=0}^\infty \frac{(-1)^n q^{n(n-1)/2} }{(q;q)_n} x^n,\qquad \frac{1}{(x;q)_\infty}=\sum_{n=0}^\infty \frac{x^n}{(q;q)_n},
```

 ששניהם מקרים פרטיים של **משפט הבינום q**:



```math
\frac{(ax;q)_\infty}{(x;q)_\infty} = \sum_{n=0}^\infty \frac{(a;q)_n}{(q;q)_n} x^n.
```

 פרידריך קרפלביץ' מצא את הזהות הבאה:[^1]



```math
\frac{(q;q)_{\infty} }{(z;q)_{\infty} }=\sum_{n=0}^{\infty}\frac{(-1)^{n}q^{n(n+1)/2} }{(q;q)_n(1-zq^{n})},\qquad |z|\lt 1.
```

 בדקנו בחישוב את כל הזהויות בסעיף הזה בערכים מספריים.

## פירוש קומבינטורי

סימן פוכהמר q קשור קשר הדוק לספירת [חלוקות](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA_%D7%94%D7%97%D7%9C%D7%95%D7%A7%D7%94_%28%D7%AA%D7%95%D7%A8%D7%AA_%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D%29). המקדם של $`q^m a^n`$ ב-



```math
(a;q)_\infty^{-1} = \prod_{k=0}^{\infty} (1-aq^k)^{-1}
```

 הוא מספר החלוקות של $`m`$ ללכל היותר $`n`$ חלקים: כל גורם $`(1-aq^k)^{-1}`$ קובע כמה פעמים מופיע חלק בגודל $`k`$, והחזקה של $`a`$ סופרת את מספר החלקים (כשמותר גם חלק בגודל 0). לפי הצמדה של חלוקות, זה גם מספר החלוקות של $`m`$ לחלקים בגודל לכל היותר $`n`$, ומהשוואת הפונקציות היוצרות מתקבלת הזהות



```math
(a;q)_\infty^{-1} = \sum_{k=0}^\infty \left(\prod_{j=1}^k \frac{1}{1-q^j} \right) a^k = \sum_{k=0}^\infty \frac{a^k}{(q;q)_k},
```

 כמו בסעיף הקודם.

בדומה, המקדם של $`q^m a^n`$ ב-



```math
(-a;q)_\infty = \prod_{k=0}^{\infty} (1+aq^k)
```

 הוא מספר החלוקות של $`m`$ ל-$`n`$ או ל-$`n-1`$ חלקים שונים (כי מותר "חלק" אחד בגודל 0). אם מסירים מחלוקה כזו חלוקה משולשית $`0,1,\dots,n-1`$, נשארת חלוקה כלשהי ללכל היותר $`n`$ חלקים. כך מתקבלת התאמה חד-חד-ערכית ועל ששומרת משקל, ומהשוואת הפונקציות היוצרות:



```math
(-a;q)_\infty = \prod_{k=0}^\infty (1+aq^k) = \sum_{k=0}^\infty \frac{q^{k(k-1)/2} }{(q;q)_k} a^k.
```



ההופכי של $`(q)_\infty := (q; q)_\infty`$ הוא ה[פונקציה היוצרת](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%94_%D7%99%D7%95%D7%A6%D7%A8%D7%AA) של פונקציית החלוקה $`p(n)`$, ויש לו גם הפיתוחים:[^2]



```math
\frac{1}{(q; q)_{\infty} } = \sum_{n \ge 0} p(n) q^n = \sum_{n \ge 0} \frac{q^n}{(q; q)_n} = \sum_{n \ge 0} \frac{q^{n^2} }{(q; q)_n^2}.
```

 הפיתוח האחרון מתקבל מ"ריבוע דורפי": לכל חלוקה יש ריבוע $`n\times n`$ מקסימלי בפינת דיאגרמת יאנג שלה, ושני החלקים שנשארים הם חלוקות ללכל היותר $`n`$ חלקים ולחלקים בגודל לכל היותר $`n`$.

בדומה,



```math
(q; q)_{\infty} = 1 - \sum_{n \ge 0} q^{n+1}(q; q)_n = \sum_{n \ge 0} \frac{(-1)^n q^{n(n+1)/2} }{(q; q)_n}.
```

 השוויון הראשון טלסקופי: $`(q;q)_n-(q;q)_{n+1}=q^{n+1}(q;q)_n`$.

## סימון עם כמה ארגומנטים

מכיוון שזהויות עם סימני פוכהמר q כוללות לעיתים קרובות מכפלות של סימנים רבים, נהוג לכתוב מכפלה כסימן אחד עם כמה ארגומנטים:



```math
(a_1,a_2,\ldots,a_m;q)_n = (a_1;q)_n (a_2;q)_n \cdots (a_m;q)_n.
```



## טורי q

**טור q** הוא טור שבו המקדמים הם פונקציות של $`q`$, בדרך כלל ביטויים ב-$`(a; q)_{n}`$. התוצאות הראשונות הן של [אוילר](https://he.wikipedia.org/wiki/%D7%9C%D7%90%D7%95%D7%A0%D7%A8%D7%93_%D7%90%D7%95%D7%99%D7%9C%D7%A8), [גאוס](https://he.wikipedia.org/wiki/%D7%A7%D7%A8%D7%9C_%D7%A4%D7%A8%D7%99%D7%93%D7%A8%D7%99%D7%9A_%D7%92%D7%90%D7%95%D7%A1) ו[קושי](https://he.wikipedia.org/wiki/%D7%90%D7%95%D7%92%D7%95%D7%A1%D7%98%D7%9F_%D7%9C%D7%95%D7%90%D7%99_%D7%A7%D7%95%D7%A9%D7%99). המחקר השיטתי מתחיל ב[אדוארד היינה](https://he.wikipedia.org/wiki/%D7%90%D7%93%D7%95%D7%90%D7%A8%D7%93_%D7%94%D7%99%D7%99%D7%A0%D7%94).[^3]

## קשר לפונקציות q אחרות

**אנלוג q של $`n`$**, שנקרא גם **סוגר q** או **מספר q**, מוגדר כ-



```math
[n]_q=\frac{1-q^n}{1-q}=1+q+\cdots+q^{n-1}.
```

 ממנו מגדירים את האנלוג q של ה[עצרת](https://he.wikipedia.org/wiki/%D7%A2%D7%A6%D7%A8%D7%AA), **העצרת q**:



```math
[n]!_q = \prod_{k=1}^n [k]_q = 1 \cdot (1+q)\cdots (1+q+\cdots + q^{n-1}) = \frac{(q;q)_n}{(1-q)^n}.
```

 אלה אנלוגים במובן ש-$`\lim_{q\to 1}[n]_q = n`$, ולכן גם $`\lim_{q\to 1}[n]!_q = n!`$.

הערך הגבולי $`n!`$ סופר [תמורות](https://he.wikipedia.org/wiki/%D7%AA%D7%9E%D7%95%D7%A8%D7%94) של קבוצה $`S`$ בת $`n`$ איברים. באופן שקול, הוא סופר שרשראות של קבוצות מוכלות $`E_1 \subset E_2 \subset \cdots \subset E_n = S`$ שבהן ב-$`E_i`$ יש בדיוק $`i`$ איברים.[^4] לעומת זאת, כאשר $`q`$ [חזקה של ראשוני](%D7%97%D7%96%D7%A7%D7%94%20%D7%A9%D7%9C%20%D7%A8%D7%90%D7%A9%D7%95%D7%A0%D7%99.md) ו-$`V`$ [מרחב וקטורי](https://he.wikipedia.org/wiki/%D7%9E%D7%A8%D7%97%D7%91_%D7%95%D7%A7%D7%98%D7%95%D7%A8%D7%99) ממימד $`n`$ מעל השדה בן $`q`$ האיברים, האנלוג $`[n]!_q`$ הוא מספר **הדגלים השלמים** ב-$`V`$, כלומר מספר השרשראות $`V_1 \subset V_2 \subset \cdots \subset V_n = V`$ של תת-מרחבים שבהן $`\dim V_i=i`$. לכן אפשר לחשוב על שרשרת של קבוצות מוכלות כעל דגל מעל "השדה בן האיבר האחד" ההשערתי. למשל, עבור $`n=2`$, $`q=2`$: $`[2]!_2=1+2=3`$, ואכן במישור $`\mathbb{F}_2^2`$ יש 3 ישרים דרך הראשית.

מכפלה של סוגרי q של שלמים שליליים ניתנת לביטוי בעזרת העצרת q:



```math
\prod_{k=1}^n [-k]_q = \frac{(-1)^n\,[n]!_q}{q^{n(n+1)/2} }.
```



מהעצרות q אפשר להגדיר את **מקדמי הבינום q**, שנקראים גם [מקדמים בינומיים גאוסיים](https://he.wikipedia.org/wiki/%D7%9E%D7%A7%D7%93%D7%9D_%D7%91%D7%99%D7%A0%D7%95%D7%9E%D7%99_%D7%92%D7%90%D7%95%D7%A1%D7%99):



```math
\begin{bmatrix}n\\k\end{bmatrix}_q=\frac{[n]!_q}{[n-k]!_q\, [k]!_q}.
```

 קל לראות שהם סימטריים: $`\left[\begin{smallmatrix} n \\ m \end{smallmatrix}\right]_q = \left[\begin{smallmatrix} n \\ n-m \end{smallmatrix}\right]_q`$ לכל $`0 \le m \le n`$. הם מקיימים שתי גרסאות של נוסחת פסקל:



```math
\begin{bmatrix}n+1\\k\end{bmatrix}_q=\begin{bmatrix}n\\k\end{bmatrix}_q+q^{n-k+1}\begin{bmatrix}n\\k-1\end{bmatrix}_q=\begin{bmatrix} n \\ k-1 \end{bmatrix}_q + q^k \begin{bmatrix} n \\ k \end{bmatrix}_q.
```

 מנוסחאות הנסיגה האלה נובעות הגרסאות הבאות של משפט הבינום q:[^5]



```math
\begin{align}
(z; q)_n & = \sum_{j=0}^n \begin{bmatrix} n \\ j \end{bmatrix}_q (-z)^j q^{j(j-1)/2}, &
(-q; q)_n & = \sum_{j=0}^n \begin{bmatrix} n \\ j \end{bmatrix}_{q^2} q^j, \\
(q; q^2)_n & = \sum_{j=0}^{2n} \begin{bmatrix} 2n \\ j \end{bmatrix}_q (-1)^j, &
\frac{1}{(z; q)_{m+1} } & = \sum_{n \ge 0} \begin{bmatrix} n+m \\ n \end{bmatrix}_q z^n.
\end{align}
```



אפשר להגדיר גם את **מקדמי המולטינום q**:



```math
\begin{bmatrix}n\\k_1, \ldots ,k_m\end{bmatrix}_q=\frac{[n]!_q}{[k_1]!_q \cdots [k_m]!_q},
```

 כאשר $`k_1,\dots,k_m\ge 0`$ שלמים ו-$`\sum k_i = n`$. המקדם הזה סופר את הדגלים $`V_1 \subset \cdots \subset V_m`$ של תת-מרחבים במרחב וקטורי ממימד $`n`$ מעל השדה בן $`q`$ האיברים, שבהם $`\dim V_i = \sum_{j=1}^i k_j`$. הגבול $`q\to 1`$ נותן את ה[מקדם המולטינומי](https://he.wikipedia.org/wiki/%D7%9E%D7%A9%D7%A4%D7%98_%D7%94%D7%9E%D7%95%D7%9C%D7%98%D7%99%D7%A0%D7%95%D7%9D) הרגיל, שסופר מילים ב-$`n`$ אותיות מתוך $`\{s_1,\dots,s_m\}`$ שבהן כל $`s_i`$ מופיע $`k_i`$ פעמים.

לבסוף, מתקבל גם אנלוג q של [פונקציית גמא](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA_%D7%92%D7%9E%D7%90), **פונקציית גמא q**:



```math
\Gamma_q(x)=\frac{(1-q)^{1-x} (q;q)_\infty}{(q^x;q)_\infty}.
```

 היא שואפת לפונקציית גמא הרגילה כש-$`q`$ שואף ל-1 מתוך עיגול היחידה. מתקיים $`\Gamma_q(x+1)=[x]_q\Gamma_q(x)`$ לכל $`x`$, ו-$`\Gamma_q(n+1)=[n]!_q`$ לכל $`n`$ שלם אי-שלילי. אפשר לראות בכך הרחבה של העצרת q למספרים הממשיים.

## בדיקה בחישוב

התוכנית הבאה בודקת כמה מהזהויות על טורי חזקות קטועים (במקדמים שלמים מדויקים), ומחשבת את פונקציית גמא q קרוב ל-$`q=1`$.

    N = 40                                   # work modulo q^N

    def mul(a, b):
        c = [0] * N
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b[:N - i]):
                    c[i + j] += x * y
        return c

    def inv(a):                              # a[0] == 1
        b = [0] * N
        b[0] = 1
        for n in range(1, N):
            b[n] = -sum(a[k] * b[n - k] for k in range(1, n + 1))
        return b

    def one_minus_qk(k):                     # 1 - q^k
        p = [0] * N
        p[0] = 1
        if k < N:
            p[k] -= 1
        return p

    def qq(n):                               # (q;q)_n, n may be "infinite"
        p = [1] + [0] * (N - 1)
        for k in range(1, min(n, N) + 1):
            p = mul(p, one_minus_qk(k))
        return p

    phi = qq(N)
    print(phi[:16])                          # pentagonal number theorem

    pn = inv(phi)
    print(pn[:12])                           # partition numbers

    s1 = [0] * N                             # sum q^n / (q;q)_n
    s2 = [0] * N                             # sum q^(n^2) / (q;q)_n^2
    for n in range(N):
        t = inv(qq(n))
        s1 = [x + y for x, y in zip(s1, ([0] * n + t)[:N])]
        if n * n < N:
            u = mul(t, t)
            s2 = [x + y for x, y in zip(s2, ([0] * (n * n) + u)[:N])]
    print(s1 == pn, s2 == pn)

    # (q;q)_inf = 1 - sum q^(n+1) (q;q)_n
    t = [1] + [0] * (N - 1)
    for n in range(N):
        term = ([0] * (n + 1) + qq(n))[:N]
        t = [x - y for x, y in zip(t, term)]
    print(t == phi)

    from mpmath import mp, mpf, gamma
    mp.dps = 20
    def gamma_q(x, q, K=200000):
        num, den, a, b = mpf(1), mpf(1), q, q ** x
        for _ in range(K):
            num *= 1 - a; den *= 1 - b
            a *= q; b *= q
        return (1 - q) ** (1 - x) * num / den
    print(mp.nstr(gamma_q(mpf(3.5), mpf("0.999")), 6), mp.nstr(gamma(3.5), 6))

הפלט הוא

    [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1]
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56]
    True True
    True
    3.32024 3.32335

## ראו גם

- [מקדם בינומי גאוסי](https://he.wikipedia.org/wiki/%D7%9E%D7%A7%D7%93%D7%9D_%D7%91%D7%99%D7%A0%D7%95%D7%9E%D7%99_%D7%92%D7%90%D7%95%D7%A1%D7%99)
- [משפט המספרים המחומשים](https://he.wikipedia.org/wiki/%D7%9E%D7%A9%D7%A4%D7%98_%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D_%D7%94%D7%9E%D7%97%D7%95%D7%9E%D7%A9%D7%99%D7%9D)
- [זהויות רוג'רס–רמנוג'אן](%D7%96%D7%94%D7%95%D7%99%D7%95%D7%AA%20%D7%A8%D7%95%D7%92%27%D7%A8%D7%A1%E2%80%93%D7%A8%D7%9E%D7%A0%D7%95%D7%92%27%D7%90%D7%9F.md)
- [השבר המשולב של רוג'רס–רמנוג'אן](%D7%94%D7%A9%D7%91%D7%A8%20%D7%94%D7%9E%D7%A9%D7%95%D7%9C%D7%91%20%D7%A9%D7%9C%20%D7%A8%D7%95%D7%92%27%D7%A8%D7%A1%E2%80%93%D7%A8%D7%9E%D7%A0%D7%95%D7%92%27%D7%90%D7%9F.md)
- [טור למברט](https://he.wikipedia.org/wiki/%D7%98%D7%95%D7%A8_%D7%9C%D7%9E%D7%91%D7%A8%D7%98)
- [פונקציית תטא](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA_%D7%AA%D7%98%D7%90)

## הערות שוליים



[^1]: <span dir="ltr">M. A. Olshanetsky, V. B. K. Rogov, The Modified q-Bessel Functions and the q-Bessel-Macdonald Functions, arXiv:q-alg/9509013 (1995).</span>

[^2]: <span dir="ltr">B. C. Berndt, What is a q-series?, in: Ramanujan Rediscovered, Ramanujan Mathematical Society, Mysore, 2010, pp. 31–51.</span>

[^3]: <span dir="ltr">E. Heine, Untersuchungen über die Reihe…, J. Reine Angew. Math. 34 (1847), 285–328.</span> בערך האנגלי נכתב שהמחקר השיטתי מתחיל ב-1843, אבל המאמר של היינה שמובא שם כמקור פורסם ב-1847.

[^4]: <span dir="ltr">R. P. Stanley, Enumerative Combinatorics, Vol. 1, 2nd ed., Cambridge University Press, 2011, Section 1.10.2.</span>

[^5]: <span dir="ltr">F. W. J. Olver et al., NIST Handbook of Mathematical Functions, 2010, Section 17.2, p. 421.</span>


---
**בקורס:** [שיעור 6: פונקציות אריתמטיות](../course/06-%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%95%D7%AA-%D7%90%D7%A8%D7%99%D7%AA%D7%9E%D7%98%D7%99%D7%95%D7%AA.md)


---
קטגוריות: [פונקציות אריתמטיות](../categories/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%95%D7%AA%20%D7%90%D7%A8%D7%99%D7%AA%D7%9E%D7%98%D7%99%D7%95%D7%AA.md) · [קומבינטוריקה](../categories/%D7%A7%D7%95%D7%9E%D7%91%D7%99%D7%A0%D7%98%D7%95%D7%A8%D7%99%D7%A7%D7%94.md)


---
<sub>מבוסס על הערך [Q-Pochhammer symbol](https://en.wikipedia.org/wiki/Q-Pochhammer_symbol) בוויקיפדיה האנגלית ([היסטוריית העריכות ומחברים](https://en.wikipedia.org/w/index.php?title=Q-Pochhammer_symbol&action=history)). התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/%D7%A1%D7%99%D7%9E%D7%9F%20%D7%A4%D7%95%D7%9B%D7%94%D7%9E%D7%A8%20q.wiki)</sub>
