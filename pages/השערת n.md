# השערת n

ב[תורת המספרים](https://he.wikipedia.org/wiki/%D7%AA%D7%95%D7%A8%D7%AA_%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D), **השערת n** (באנגלית: **n conjecture**) היא השערה שניסחו יז'י ברובקין ויוליוש בז'זינסקי ב-1994 כהכללה של [השערת abc](https://he.wikipedia.org/wiki/%D7%94%D7%A9%D7%A2%D7%A8%D7%AA_abc) ליותר משלושה מספרים שלמים.[^1]

## ניסוחים

יהי $`n\ge3`$, ויהיו $`a_1,a_2,\dots,a_n\in\mathbb Z`$ המקיימים שלושה תנאים:

1.  $`\gcd(a_1,a_2,\dots,a_n)=1`$;
2.  $`a_1+a_2+\cdots+a_n=0`$;
3.  אף תת-סכום אמיתי של $`a_1,\dots,a_n`$ אינו שווה ל-0.

**ניסוח ראשון.** השערת n קובעת שלכל $`\varepsilon>0`$ יש קבוע $`C_{n,\varepsilon}`$ כך ש

  
$`\max(|a_1|,\dots,|a_n|)\lt C_{n,\varepsilon}\mathrm{rad}(|a_1\cdots a_n|)^{2n-5+\varepsilon},`$

כאשר $`\mathrm{rad}(m)`$ הרדיקל של $`m`$, מכפלת הגורמים הראשוניים השונים שלו.

**ניסוח שני.** נגדיר את האיכות

  
$`q(a_1,\dots,a_n)=\frac{\log\max(|a_1|,\dots,|a_n|)}{\log\mathrm{rad}(|a_1\cdots a_n|)}.`$

השערת n קובעת ש-$`\limsup q(a_1,\dots,a_n)=2n-5`$. עבור $`n=3`$ מתקבלת השערת abc. ברובקין ובז'זינסקי הראו שהגבול העליון הוא לפחות $`2n-5`$; התנאי של זרות כוללת בלבד מאפשר לכמה מהמספרים לחלוק גורמים, וזה מה שמגדיל את המעריך.

## צורה חזקה

וריאנט הנקרא **השערת n החזקה** או **השערת רמקרס** הוצע על ידי קון רמקרס ב-2009.[^2] הוא מחליף את הנחת הזרות הכוללת בזרות בזוגות, ובמקום $`2n-5`$ מופיע 1: לכל $`\varepsilon>0`$, $`\max|a_i|\lt C_{n,\varepsilon}\mathrm{rad}(|a_1\cdots a_n|)^{1+\varepsilon}`$, כלומר $`\limsup q=1`$.

הלצל, קליינה ושטפן הראו ב-2025 שעבור $`n\ge5`$ הגבול העליון הוא לפחות $`5/3`$ עבור $`n`$ אי-זוגי ולפחות $`5/4`$ עבור $`n`$ זוגי.[^3] עבור המקרים $`n=3`$ (השערת abc) ו-$`n=4`$ לא נמצאו חסמים תחתונים לא טריוויאליים. לא ידוע אם יש חסם עליון קבוע משותף לגבולות העליונים עבור כל $`n\ge3`$.[^4]

## חיפוש מספרי

הקוד עובר על כל הרביעיות עם סכום אפס, ללא תת-סכום מתאפס, ואיברים עד 400, ומחשב את האיכות. הרביעייה הטובה ביותר בזרות כוללת היא $`1+12+243=256`$, עם רדיקל $`6`$ ואיכות $`3.09`$ (מעט מעל $`2n-5=3`$; ההשערה עוסקת בגבול העליון ולא בכל דוגמה), והטובה ביותר בזרות בזוגות היא $`1+1+25=27`$ עם איכות $`1.22`$.

## קוד

    # The n conjecture for n = 4: zero-sum quadruples with no vanishing proper subsum.  Search all small quadruples and
    # compare the qualities log max|a_i| / log rad(a_1 a_2 a_3 a_4) for setwise coprime and for pairwise coprime ones.
    from math import gcd, log
    M = 400
    rad = [1] * (2 * M + 1)
    for p in range(2, 2 * M + 1):
        if rad[p] == 1:
            for m in range(p, 2 * M + 1, p): rad[m] *= p
    best = {"setwise": (0, None), "pairwise": (0, None)}
    def consider(t):
        if gcd(gcd(t[0], t[1]), gcd(t[2], t[3])) != 1: return
        R = rad[t[0] ] * rad[t[1] ] * rad[t[2] ] * rad[t[3] ]
        if R == 1: return
        r = 1
        # radical of the product (primes shared between entries counted once)
        for p in set(f for x in t for f in factor(x)): r *= p
        q = log(max(t)) / log(r)
        kind = "pairwise" if all(gcd(t[i], t[j]) == 1 for i in range(4) for j in range(i + 1, 4)) else "setwise"
        for k in ("setwise",) + (("pairwise",) if kind == "pairwise" else ()):
            if q > best[k][0]: best[k] = (q, t)
    spf = list(range(2 * M + 1))
    for p in range(2, 2 * M + 1):
        if spf[p] == p:
            for m in range(p * p, 2 * M + 1, p):
                if spf[m] == m: spf[m] = p
    def factor(n):
        s = set()
        while n > 1: s.add(spf[n]); n //= spf[n]
        return s
    # type 1: x + y + z = w   (signs +,+,+,-)
    for x in range(1, M):
        for y in range(x, M - x):
            for z in range(y, M - x - y + 1):
                consider((x, y, z, x + y + z))
    # type 2: x + y = z + w with {x, y} and {z, w} disjoint (no proper vanishing subsum)
    for s in range(3, M + 1):
        pairs = [(x, s - x) for x in range(1, s // 2 + 1)]
        for i in range(len(pairs)):
            for j in range(i + 1, len(pairs)):
                consider(pairs[i] + pairs[j])
    for k, (q, t) in best.items():
        print("best %-8s coprime quadruple with entries <= %d: %s, quality %.4f" % (k, M, t, q))
    print("n conjecture: limsup quality = 2n - 5 = 3 for setwise coprime; strong n conjecture (Ramaekers): 1 for pairwise coprime")

פלט:

    best setwise  coprime quadruple with entries <= 400: (1, 12, 243, 256), quality 3.0948
    best pairwise coprime quadruple with entries <= 400: (1, 1, 25, 27), quality 1.2171
    n conjecture: limsup quality = 2n - 5 = 3 for setwise coprime; strong n conjecture (Ramaekers): 1 for pairwise coprime

## ראו גם

- [השערת abc](https://he.wikipedia.org/wiki/%D7%94%D7%A9%D7%A2%D7%A8%D7%AA_abc)
- [השערת וויטה](%D7%94%D7%A9%D7%A2%D7%A8%D7%AA%20%D7%95%D7%95%D7%99%D7%98%D7%94.md)

## הערות שוליים



[^1]: <span dir="ltr">J. Browkin, J. Brzeziński, Some remarks on the abc-conjecture, Mathematics of Computation 62 (1994), no. 206, 931–939.</span>

[^2]: <span dir="ltr">C. Ramaekers, The abc-conjecture and the n-conjecture, Bachelor's thesis, Eindhoven University of Technology (2009).</span>

[^3]: <span dir="ltr">R. Hölzl, S. Kleine, F. Stephan, Improved lower bounds for strong n-conjectures, Journal of the Australian Mathematical Society 119 (2025), 61–81.</span>

[^4]: בערך באנגלית השערת n החזקה מנוסחת כ-$`\limsup q=1`$, ומיד אחר כך מובאים החסמים התחתונים $`5/3`$ ו-$`5/4`$ בלי לציין את המשמעות: הם מפריכים את ההשערה בצורתה המקורית לכל $`n\ge5`$. השאלות הפתוחות הן המקרים $`n=3,4`$, והאם הגבול העליון סופי ומהו.


---
**בקורס:** [שיעור 16: השערות פתוחות על מספרים ראשוניים](../course/16-%D7%94%D7%A9%D7%A2%D7%A8%D7%95%D7%AA-%D7%A2%D7%9C-%D7%A8%D7%90%D7%A9%D7%95%D7%A0%D7%99%D7%99%D7%9D.md)


---
קטגוריות: [תורת המספרים](../categories/%D7%AA%D7%95%D7%A8%D7%AA%20%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D.md)


---
<sub>מבוסס על הערך [N conjecture](https://en.wikipedia.org/wiki/N_conjecture) בוויקיפדיה האנגלית ([היסטוריית העריכות ומחברים](https://en.wikipedia.org/w/index.php?title=N_conjecture&action=history)). התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/%D7%94%D7%A9%D7%A2%D7%A8%D7%AA%20n.wiki)</sub>
