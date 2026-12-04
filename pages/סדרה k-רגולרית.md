# סדרה k-רגולרית

ב[מתמטיקה](https://he.wikipedia.org/wiki/%D7%9E%D7%AA%D7%9E%D7%98%D7%99%D7%A7%D7%94) ובמדעי המחשב התאורטיים, **סדרה k-רגולרית** (באנגלית: **k-regular sequence**) היא סדרה המקיימת משוואות נסיגה לינאריות המשקפות את הייצוג של האינדקסים בבסיס $`k`$. ההגדרה כוללת את משפחת ה[סדרות ה-k-אוטומטיות](%D7%A1%D7%93%D7%A8%D7%94%20%D7%90%D7%95%D7%98%D7%95%D7%9E%D7%98%D7%99%D7%AA.md) ומרחיבה אותה לסדרות שאינן חסומות. המושג נחקר לראשונה בשני מאמרים של ז'אן-פול אלוש וג'פרי שליט (1992); לפני כן חקרו ברסטל ורויטנאואר את תורת הטורים הרציונליים, הקשורה אליו הדוקות.[^1]

## הגדרה

יהי $`k\ge2`$. ה-**k-גרעין** של סדרה $`s(n)`$ הוא קבוצת תת-הסדרות



```math
K_k(s)=\left\{\big(s(k^en+r)\big)_{n\ge0}:\ e\ge0,\ 0\le r\lt k^e\right\}.
```

 הסדרה נקראת $`k`$-רגולרית אם ה[מודול](https://he.wikipedia.org/wiki/%D7%9E%D7%95%D7%93%D7%95%D7%9C_%28%D7%9E%D7%91%D7%A0%D7%94_%D7%90%D7%9C%D7%92%D7%91%D7%A8%D7%99%29) (מעל $`\mathbb Z`$, או מרחב וקטורי מעל $`\mathbb Q`$) הנוצר על ידי $`K_k(s)`$ נוצר סופית. סדרה היא $`k`$-אוטומטית אם ורק אם ה-$`k`$-גרעין שלה **סופי**; לכן כל סדרה $`k`$-אוטומטית היא $`k`$-רגולרית. להפך, סדרה $`k`$-רגולרית המקבלת מספר סופי של ערכים בלבד היא $`k`$-אוטומטית.

אפיון שקול (אלוש ושליט): סדרה שלמה $`s`$ היא $`k`$-רגולרית אם ורק אם יש $`d\ge1`$, וקטורים $`u,v\in\mathbb Z^d`$ ומטריצות $`A_0,\dots,A_{k-1}\in\mathbb Z^{d\times d}`$ כך ש-



```math
s(n)=u^TA_{i_0}A_{i_1}\cdots A_{i_m}v,
```

 כאשר $`i_m\cdots i_1i_0`$ הוא הייצוג של $`n`$ בבסיס $`k`$.

## דוגמאות

- **סכום הספרות הבינאריות** $`s_2(n)`$: אם $`0\le b\lt2^i`$ אז $`s_2(2^in+b)=s_2(n)+s_2(b)`$, ולכן כל איבר בגרעין הוא צירוף לינארי של $`s_2`$ ושל הסדרה הקבועה 1. זו דוגמה אב-טיפוסית של סדרה 2-רגולרית.
- **סדרת הסרגל** $`\nu_2(n+1)`$ – המעריך של 2 ב-$`n+1`$ – היא 2-רגולרית.
- **הסדרה הדיאטומית של שטרן**, $`s(0)=0`$, $`s(1)=1`$, $`s(2n)=s(n)`$, $`s(2n+1)=s(n)+s(n+1)`$: הגרעין שלה אינסופי, אבל הוא פורש מרחב בן שני ממדים, הנפרש על ידי $`s(n)`$ ו-$`s(n+1)`$. היחסים $`s(n)/s(n+1)`$ מונים את כל הרציונליים האי-שליליים, כל אחד פעם אחת (ראו [עץ שטרן–ברוקו](%D7%A2%D7%A5%20%D7%A9%D7%98%D7%A8%D7%9F%E2%80%93%D7%91%D7%A8%D7%95%D7%A7%D7%95.md)).
- [סדרת תואה–מורס](%D7%94%D7%A7%D7%91%D7%95%D7%A2%20%D7%A9%D7%9C%20%D7%A4%D7%A8%D7%95%D7%90%D7%94%E2%80%93%D7%AA%D7%95%D7%90%D7%94%E2%80%93%D7%9E%D7%95%D7%A8%D7%A1.md) היא 2-אוטומטית, ולכן 2-רגולרית; הגרעין שלה מורכב משתי סדרות בלבד, הסדרה עצמה והמשלימה שלה.
- כל פולינום בעל ערכים שלמים $`p(n)`$ הוא $`k`$-רגולרי לכל $`k`$.
- סדרה $`k`$-רגולרית גדלה לכל היותר באופן פולינומי, $`s(n)=O(n^c)`$; לכן, למשל, $`n!`$ אינה $`k`$-רגולרית.

## תכונות

הסדרות ה-$`k`$-רגולריות סגורות לחיבור, לכפל איבר-איבר ולמכפלת קושי, והן יוצרות חוג. סדרה היא $`k`$-רגולרית אם ורק אם היא $`k^m`$-רגולרית, לכל $`m\ge1`$.

## חישוב

בפועל אפשר לבדוק רגולריות באופן ניסויי: מחשבים את הדרגה של המרחב הנפרש על ידי איברי הגרעין (כווקטורים קטועים ארוכים). עבור סדרה רגולרית הדרגה מתייצבת, ואילו עבור סדרה שאינה רגולרית היא ממשיכה לגדול. החישוב שלהלן נותן את הדרגות הסופיות: 2 עבור $`s_2(n)`$, 2 עבור סדרת הסרגל, 2 עבור שטרן, 2 עבור תואה–מורס, 3 עבור $`n^2`$; ואילו עבור $`n!`$ הדרגה גדלה עם רמת הגרעין – 3, 7, 15, 31, 63 – כלומר כל איברי הגרעין בלתי תלויים, כצפוי (בדקנו בחישוב).

## קוד

    from math import factorial
    from sympy import Matrix

    P = 2 ** 61 - 1                               # ranks are computed modulo a large prime
    N = 64                                        # truncation length of each kernel sequence

    def rank_mod_p(rows):
        rows = [ [x % P for x in r] for r in rows]
        rank, col = 0, 0
        while rank < len(rows) and col < N:
            piv = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
            if piv is not None:
                rows[rank], rows[piv] = rows[piv], rows[rank]
                inv = pow(rows[rank][col], -1, P)
                for i in range(len(rows)):
                    if i != rank and rows[i][col]:
                        c = rows[i][col] * inv % P
                        rows[i] = [(a - c * b) % P for a, b in zip(rows[i], rows[rank])]
                rank += 1
            col += 1
        return rank

    def kernel_rank(f, k=2, levels=5):
        """rank of the span of { (f(k^e n + r))_{n < N} : e <= levels, 0 <= r < k^e }"""
        return rank_mod_p([ [f(k ** e * n + r) for n in range(N)] for e in range(levels + 1) for r in range(k ** e)])

    s2 = lambda n: bin(n).count("1")
    ruler = lambda n: ((n + 1) & -(n + 1)).bit_length() - 1
    stern_cache = {0: 0, 1: 1}
    def stern(n):
        if n not in stern_cache:
            stern_cache[n] = stern(n // 2) if n % 2 == 0 else stern(n // 2) + stern(n // 2 + 1)
        return stern_cache[n]
    thue_morse = lambda n: bin(n).count("1") % 2
    square = lambda n: n * n

    for name, f in [("s_2(n)", s2), ("ruler", ruler), ("Stern", stern), ("Thue-Morse", thue_morse), ("n^2", square)]:
        print("%-11s kernel ranks for levels 1..5:" % name, [kernel_rank(f, levels=e) for e in range(1, 6)])
    print("n!          kernel ranks for levels 1..5:", [kernel_rank(factorial, levels=e) for e in range(1, 6)])

    # matrix representation of s_2: s_2(n) = u^T A_{i0} ... A_{im} v  over the binary digits of n
    A = {0: Matrix([ [1, 0], [0, 1] ]), 1: Matrix([ [1, 0], [1, 1] ])}
    u, v = Matrix([0, 1]), Matrix([1, 0])
    def s2_matrix(n):
        M = Matrix.eye(2)
        for bit in bin(n)[2:]:
            M = A[int(bit)] * M
        return (u.T * M * v)[0]
    print("matrix form agrees with s_2 for n < 200:", all(s2_matrix(n) == s2(n) for n in range(200)))

פלט:

    s_2(n)      kernel ranks for levels 1..5: [2, 2, 2, 2, 2]
    ruler       kernel ranks for levels 1..5: [2, 2, 2, 2, 2]
    Stern       kernel ranks for levels 1..5: [2, 2, 2, 2, 2]
    Thue-Morse  kernel ranks for levels 1..5: [2, 2, 2, 2, 2]
    n^2         kernel ranks for levels 1..5: [2, 3, 3, 3, 3]
    n!          kernel ranks for levels 1..5: [3, 7, 15, 31, 63]
    matrix form agrees with s_2 for n < 200: True

## הערות שוליים



[^1]: <span dir="ltr">J.-P. Allouche, J. Shallit, The ring of k-regular sequences, Theoretical Computer Science 98 (1992), 163–197; J.-P. Allouche, J. Shallit, Automatic Sequences, Cambridge (2003), chapter 16; K-regular sequence, English Wikipedia.</span>


---
קטגוריות: [סדרות של מספרים שלמים](../categories/%D7%A1%D7%93%D7%A8%D7%95%D7%AA%20%D7%A9%D7%9C%20%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D%20%D7%A9%D7%9C%D7%9E%D7%99%D7%9D.md)


---
<sub>מבוסס על הערך [K-regular sequence](https://en.wikipedia.org/wiki/K-regular_sequence) בוויקיפדיה האנגלית ([היסטוריית העריכות ומחברים](https://en.wikipedia.org/w/index.php?title=K-regular_sequence&action=history)). התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/%D7%A1%D7%93%D7%A8%D7%94%20k-%D7%A8%D7%92%D7%95%D7%9C%D7%A8%D7%99%D7%AA.wiki)</sub>
