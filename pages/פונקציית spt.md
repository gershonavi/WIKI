# פונקציית spt

**פונקציית spt** (באנגלית: **spt function**, קיצור של smallest parts – "החלקים הקטנים ביותר") היא פונקציה ב[תורת המספרים](https://he.wikipedia.org/wiki/%D7%AA%D7%95%D7%A8%D7%AA_%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D) הסופרת את הסכום של מספרי החלקים הקטנים ביותר בכל ה[חלוקות](https://he.wikipedia.org/wiki/%D7%97%D7%9C%D7%95%D7%A7%D7%94_%28%D7%AA%D7%95%D7%A8%D7%AA_%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D%29) של מספר שלם חיובי. היא קשורה ל[פונקציית החלוקה](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA_%D7%94%D7%97%D7%9C%D7%95%D7%A7%D7%94_%28%D7%AA%D7%95%D7%A8%D7%AA_%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D%29) $`p(n)`$. הפונקציה הוגדרה על ידי ג'ורג' אנדרוז ב-2008.[^1]

הערכים הראשונים של $`\mathrm{spt}(n)`$ הם (סדרה A092269 ב-OEIS):

  
1, 3, 5, 10, 14, 26, 35, 57, 80, 119, 161, 238, 315, 440, 589, 801, …

## דוגמה

יש חמש חלוקות של 4 (החלקים הקטנים ביותר מודגשים):

  
**4**,   3 + **1**,   **2** + **2**,   2 + **1** + **1**,   **1** + **1** + **1** + **1**.

בחלוקות האלה יש 1, 1, 2, 2 ו-4 חלקים קטנים ביותר, בהתאמה. לכן $`\mathrm{spt}(4)=1+1+2+2+4=10`$.

## תכונות

בדומה לפונקציית החלוקה, ל-$`\mathrm{spt}(n)`$ יש [פונקציה יוצרת](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%94_%D7%99%D7%95%D7%A6%D7%A8%D7%AA):



```math
\sum_{n\ge1}\mathrm{spt}(n)q^n=\sum_{n\ge1}\frac{q^n}{(1-q^n)^2\prod_{m\ge n+1}(1-q^m)}.
```

 (האיבר ה-$`n`$ סופר את החלוקות שהחלק הקטן ביותר שלהן הוא $`n`$, עם משקל לפי מספר המופעים של $`n`$.)

אנדרוז הוכיח את הנוסחה



```math
\mathrm{spt}(n)=np(n)-\tfrac12N_2(n),
```

 כאשר $`N_2(n)=\sum_\lambda\mathrm{rank}(\lambda)^2`$ הוא המומנט השני של ה[דרגה](%D7%93%D7%A8%D7%92%D7%94%20%D7%A9%D7%9C%20%D7%97%D7%9C%D7%95%D7%A7%D7%94.md) על פני כל החלוקות של $`n`$. בעזרתה הוכיח שלוש קונגרואנציות בסגנון רמנוג'ן:



```math
\mathrm{spt}(5n+4)\equiv0\pmod5,\qquad\mathrm{spt}(7n+5)\equiv0\pmod7,\qquad\mathrm{spt}(13n+6)\equiv0\pmod{13}.
```



`(השוו לקונגרואנציות של רמנוג'ן לפונקציית החלוקה: `$`p(5n+4)\equiv0\pmod5`$`, `$`p(7n+5)\equiv0\pmod7`$`, `$`p(11n+6)\equiv0\pmod{11}`$`.)`

מאז נמצאו קונגרואנציות רבות נוספות: פרנק גרבן מצא קונגרואנציות מודולו חזקות של 5, 7 ו-13; פולסום ואונו מצאו קונגרואנציות מודולו 2 ו-3; ואנדרוז, גרבן וליאנג הגדירו "spt-crank" שנותן הסבר קומבינטורי לקונגרואנציות מודולו 5 ו-7.[^2] לפי מאמרים מ-2026, 5, 7 ו-13 הם הראשוניים היחידים שעבורם יש קונגרואנציה "קנונית" מהצורה $`\mathrm{spt}(\ell n+\beta)\equiv0\pmod\ell`$, עם $`24\beta\equiv1\pmod\ell`$.[^3]

החישוב שלהלן מחשב את $`\mathrm{spt}(n)`$ עד 600 מן הפונקציה היוצרת, ומאמת את שלוש הקונגרואנציות (ומראה שאין קונגרואנציה מקבילה ל-$`p(11n+6)\equiv0\pmod{11}`$); את הנוסחה של אנדרוז עם המומנט של הדרגה הוא מאמת בספירה ישירה של כל החלוקות עד 30 (בדקנו בחישוב).

## קוד

    N = 600

    # 1 / prod_{m >= n+1} (1 - q^m), built for n = N, N-1, ..., 1
    spt = [0] * (N + 1)
    tail = [1] + [0] * N                     # 1 / prod_{m > n} (1 - q^m), starts as 1 for n = N
    for n in range(N, 0, -1):
        # term q^n / (1 - q^n)^2 * tail  =  sum_{k>=1} k q^{kn} * tail
        for k in range(1, N // n + 1):
            for j in range(0, N + 1 - k * n):
                spt[k * n + j] += k * tail[j]
        # tail <- tail / (1 - q^n)
        for j in range(n, N + 1):
            tail[j] += tail[j - n]
    print("spt(1..16):", spt[1:17])
    for m, r in [(5, 4), (7, 5), (13, 6)]:
        print("spt(%dn+%d) = 0 mod %d for all %dn+%d <= %d:" % (m, r, m, m, r, N),
              all(spt[k] % m == 0 for k in range(r, N + 1, m)))
    print("spt(11n+6) = 0 mod 11 for all 11n+6 <= %d:" % N, all(spt[k] % 11 == 0 for k in range(6, N + 1, 11)))

    def partitions(n, largest=None):
        if largest is None:
            largest = n
        if n == 0:
            yield []
            return
        for k in range(min(n, largest), 0, -1):
            for rest in partitions(n - k, k):
                yield [k] + rest

    ok = True
    for n in range(1, 31):
        parts = list(partitions(n))
        s = sum(p.count(min(p)) for p in parts)
        N2 = sum((p[0] - len(p)) ** 2 for p in parts)          # rank = largest part - number of parts
        ok &= s == spt[n] and 2 * s == 2 * n * len(parts) - N2
    print("direct count and Andrews' formula spt(n) = n p(n) - N2(n)/2 agree for n <= 30:", ok)

פלט:

    spt(1..16): [1, 3, 5, 10, 14, 26, 35, 57, 80, 119, 161, 238, 315, 440, 589, 801]
    spt(5n+4) = 0 mod 5 for all 5n+4 <= 600: True
    spt(7n+5) = 0 mod 7 for all 7n+5 <= 600: True
    spt(13n+6) = 0 mod 13 for all 13n+6 <= 600: True
    spt(11n+6) = 0 mod 11 for all 11n+6 <= 600: False
    direct count and Andrews' formula spt(n) = n p(n) - N2(n)/2 agree for n <= 30: True

## הערות שוליים



[^1]: <span dir="ltr">G. E. Andrews, The number of smallest parts in the partitions of n, J. reine angew. Math. 624 (2008), 133–142; Spt function, English Wikipedia.</span>

[^2]: <span dir="ltr">F. G. Garvan, Congruences for Andrews' spt-function modulo powers of 5, 7 and 13, Trans. AMS (2012), arXiv:1011.1955; G. E. Andrews, F. G. Garvan, J. Liang, Combinatorial interpretations of congruences for the spt-function, Ramanujan J. (2012).</span>

[^3]: <span dir="ltr">L. Rolen, Ramanujan-type congruences for the smallest parts function, arXiv:2611.04178; Class polynomial obstructions to canonical congruences for the smallest parts function, arXiv:2610.27145.</span>


---
**בקורס:** [שיעור 6: פונקציות אריתמטיות](../course/06-%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%95%D7%AA-%D7%90%D7%A8%D7%99%D7%AA%D7%9E%D7%98%D7%99%D7%95%D7%AA.md)


---
קטגוריות: [פונקציות אריתמטיות](../categories/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%95%D7%AA%20%D7%90%D7%A8%D7%99%D7%AA%D7%9E%D7%98%D7%99%D7%95%D7%AA.md) · [קומבינטוריקה](../categories/%D7%A7%D7%95%D7%9E%D7%91%D7%99%D7%A0%D7%98%D7%95%D7%A8%D7%99%D7%A7%D7%94.md)


---
<sub>מבוסס על הערך [Spt function](https://en.wikipedia.org/wiki/Spt_function) בוויקיפדיה האנגלית ([היסטוריית העריכות ומחברים](https://en.wikipedia.org/w/index.php?title=Spt_function&action=history)). התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA%20spt.wiki)</sub>
