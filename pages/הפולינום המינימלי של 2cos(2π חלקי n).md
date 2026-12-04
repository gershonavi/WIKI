# הפולינום המינימלי של 2cos(2π חלקי n)

ב[תורת המספרים](https://he.wikipedia.org/wiki/%D7%AA%D7%95%D7%A8%D7%AA_%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D), החלקים הממשיים של [שורשי היחידה](https://he.wikipedia.org/wiki/%D7%A9%D7%95%D7%A8%D7%A9_%D7%99%D7%97%D7%99%D7%93%D7%94) הפרימיטיביים קשורים זה לזה דרך ה[פולינום המינימלי](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%9C%D7%99%D7%A0%D7%95%D7%9D_%D7%9E%D7%99%D7%A0%D7%99%D7%9E%D7%9C%D7%99) של $`2\cos(2\pi/n)`$ (באנגלית: **minimal polynomial of 2cos(2π/n)**). שורשי הפולינום הזה הם פעמיים החלקים הממשיים של שורשי היחידה הפרימיטיביים מסדר $`n`$, כלומר המספרים $`2\cos(2k\pi/n)`$ עם $`k`$ זר ל-$`n`$.

## הגדרה

עבור שלם $`n \ge 1`$, הפולינום המינימלי $`\Psi_n(x)`$ של $`2\cos(2\pi/n)`$ הוא [פולינום מתוקן](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%9C%D7%99%D7%A0%D7%95%D7%9D_%D7%9E%D7%AA%D7%95%D7%A7%D7%9F) עם מקדמים שלמים, מהמעלה הקטנה ביותר, שמקיים $`\Psi_n\!\left(2\cos(2\pi/n)\right) = 0`$.

לכל $`n`$, הפולינום $`\Psi_n(x)`$ מתוקן, בעל מקדמים שלמים, ו[אי-פריק](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%9C%D7%99%D7%A0%D7%95%D7%9D_%D7%90%D7%99_%D7%A4%D7%A8%D7%99%D7%A7) מעל השלמים ומעל הרציונליים. כל שורשיו ממשיים: אלה המספרים $`2\cos\left(2k\pi/n\right)`$ עם $`k`$ זר ל-$`n`$, וגם $`1 \le k \le n/2`$ או $`k=n=1`$. מספר השלמים $`1\le k\le n`$ הזרים ל-$`n`$ הוא $`\varphi(n)`$ ([פונקציית אוילר](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%99%D7%AA_%D7%90%D7%95%D7%99%D7%9C%D7%A8)), ו-$`k`$ ו-$`n-k`$ נותנים את אותו קוסינוס. לכן המעלה של $`\Psi_n(x)`$ היא 1 עבור $`n=1,2`$ ו-$`\varphi(n)/2`$ עבור $`n\ge 3`$.

הפולינומים $`\Psi_n(x)`$ הם דוגמאות טיפוסיות לפולינומים אי-פריקים שכל שורשיהם ממשיים ו[חבורת גלואה](https://he.wikipedia.org/wiki/%D7%97%D7%91%D7%95%D7%A8%D7%AA_%D7%92%D7%9C%D7%95%D7%90%D7%94) שלהם אבלית. חבורת גלואה איזומורפית למנה $`(\mathbb{Z}/n\mathbb{Z})^\times/\{\pm1\}`$, ולכן היא [ציקלית](https://he.wikipedia.org/wiki/%D7%97%D7%91%D7%95%D7%A8%D7%94_%D7%A6%D7%99%D7%A7%D7%9C%D7%99%D7%AA) כאשר $`n`$ הוא חזקה של ראשוני, או פעמיים חזקה של ראשוני אי-זוגי, ובעוד מקרים רבים, אבל לא תמיד. בדקנו בחישוב שעד 40 היא אינה ציקלית רק עבור $`n=24`$ ו-$`n=40`$. למשל עבור $`n=24`$ היא איזומורפית ל-$`\mathbb{Z}/2\times\mathbb{Z}/2`$.[^1]

## דוגמאות

הפולינומים הראשונים הם



```math
\begin{align}
\Psi_1(x) &= x - 2, & \Psi_{11}(x) &= x^5 + x^4 - 4x^3 - 3x^2 +3x + 1,\\
\Psi_2(x) &= x + 2, & \Psi_{12}(x) &= x^2 - 3,\\
\Psi_3(x) &= x + 1, & \Psi_{13}(x) &= x^6 + x^5 - 5 x^4 - 4 x^3 + 6 x^2 + 3 x - 1,\\
\Psi_4(x) &= x, & \Psi_{14}(x) &= x^3 - x^2 - 2 x + 1,\\
\Psi_5(x) &= x^2 + x - 1, & \Psi_{15}(x) &= x^4 - x^3 - 4 x^2 + 4 x + 1,\\
\Psi_6(x) &= x - 1, & \Psi_{16}(x) &= x^4 - 4 x^2 + 2,\\
\Psi_7(x) &= x^3 + x^2 - 2x - 1, & \Psi_{17}(x) &= x^8 + x^7 - 7 x^6 - 6 x^5 + 15 x^4 + 10 x^3 - 10 x^2 - 4 x + 1,\\
\Psi_8(x) &= x^2 - 2, & \Psi_{18}(x) &= x^3 - 3 x - 1,\\
\Psi_9(x) &= x^3 - 3x + 1, & \Psi_{19}(x) &= x^9 + x^8 - 8 x^7 - 7 x^6 + 21 x^5 + 15 x^4 - 20 x^3 - 10 x^2 + 5 x + 1,\\
\Psi_{10}(x) &= x^2 - x - 1, & \Psi_{20}(x) &= x^4 - 5 x^2 + 5.
\end{align}
```



**דוגמה: $`n=5`$.** $`2\cos(2\pi/5)=\tfrac{\sqrt5-1}{2}\approx 0.618`$, ו-$`2\cos(4\pi/5)=-\tfrac{\sqrt5+1}{2}\approx -1.618`$. סכומם 1- ומכפלתם 1-, ולכן הם שורשי $`x^2+x-1`$. זה מסביר את הקשר בין המחומש המשוכלל ל[יחס הזהב](https://he.wikipedia.org/wiki/%D7%99%D7%97%D7%A1_%D7%94%D7%96%D7%94%D7%91).

## צורה מפורשת עבור n אי-זוגי

אם $`n`$ ראשוני אי-זוגי, אפשר לכתוב את $`\Psi_n(x)`$ בעזרת [מקדמים בינומיים](https://he.wikipedia.org/wiki/%D7%9E%D7%A7%D7%93%D7%9D_%D7%91%D7%99%D7%A0%D7%95%D7%9E%D7%99) לאורך "מסלול זיגזג" ב[משולש פסקל](https://he.wikipedia.org/wiki/%D7%9E%D7%A9%D7%95%D7%9C%D7%A9_%D7%A4%D7%A1%D7%A7%D7%9C). נכתוב $`n=2m+1`$ ונגדיר



```math
\begin{align}
\chi_{n}(x)&= \binom {m}{0}x^{m}+\binom {m-1}{0}x^{m-1}-\binom {m-1}{1}x^{m-2}-\binom {m-2}{1}x^{m-3}+\binom {m-2}{2}x^{m-4}+\binom {m-3}{2}x^{m-5}-\cdots\\
&= \sum_{k=0}^m (-1)^{\lfloor k/2\rfloor}\binom {m-\lfloor (k+1)/2\rfloor}{\lfloor k/2\rfloor} x^{m-k}
= \sum_{k=0}^m (-1)^{\lfloor (m-k)/2\rfloor}\binom {\lfloor (m+k)/2\rfloor}{k} x^{k}.
\end{align}
```

 (הסימנים חוזרים בתבנית $`++--++--\cdots`$.) אז $`\Psi_{p}(x)=\chi_{p}(x)`$ לכל ראשוני אי-זוגי $`p`$.

**דוגמה.** עבור $`p=7`$, $`m=3`$: $`\chi_7(x)=\binom30x^3+\binom20x^2-\binom21x-\binom11=x^3+x^2-2x-1=\Psi_7(x)`$.

אם $`n`$ אי-זוגי אבל לא ראשוני, הפולינום $`\chi_n(x)`$ פריק, כצפוי. בהתאם למבנה של ה[פולינומים הציקלוטומיים](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%9C%D7%99%D7%A0%D7%95%D7%9D_%D7%A6%D7%99%D7%A7%D7%9C%D7%95%D7%98%D7%95%D7%9E%D7%99) $`\Phi_d(x)`$, שמתבטא בנוסחה $`\prod_{d\mid n}\Phi_d(x) = x^n - 1`$, מתברר ש-$`\chi_n(x)`$ הוא מכפלת כל $`\Psi_d(x)`$ עבור המחלקים $`d\gt 1`$ של $`n`$, כולל $`n`$ עצמו:



```math
\prod_{d\mid n,\ d\gt 1}\Psi_{d}(x)=\chi_{n}(x).
```

 כלומר, $`\Psi_d(x)`$ הם בדיוק הגורמים האי-פריקים של $`\chi_n(x)`$, וכך אפשר לקבל בקלות את $`\Psi_d(x)`$ לכל $`d`$ אי-זוגי, כשיודעים שמעלתו $`\tfrac12\varphi(d)`$. למשל,



```math
\chi_{15}(x)= x^7 + x^6 - 6x^5 - 5x^4 + 10x^3 + 6x^2 - 4x - 1= (x + 1)(x^2 + x - 1)(x^4 - x^3 - 4x^2 + 4x + 1)=\Psi_{3}(x)\,\Psi_{5}(x)\,\Psi_{15}(x).
```



## צורה מפורשת עבור n זוגי

מהנוסחה בעזרת פולינומי צ'בישב (בהמשך) ומנוסחת המכפלה עבור $`n`$ אי-זוגי אפשר להסיק, עבור $`n`$ זוגי,



```math
\prod_{d\mid n,\ d\gt 1}\Psi_{d}(x)= \chi_{n+1}(x)+\chi_{n-1}(x).
```

 באופן בלתי תלוי, אם $`n=2^k`$, יש עבור $`k\ge 2`$ את נוסחת הנסיגה



```math
\Psi_{2^{k+1} }(x)=\Psi_{2^k}(x)^2-2,\qquad \Psi_{4}(x)=x.
```

 למשל $`\Psi_8(x)=x^2-2`$ ו-$`\Psi_{16}(x)=(x^2-2)^2-2=x^4-4x^2+2`$. הנוסחה נובעת מהזהות $`(2\cos\theta)^2-2=2\cos 2\theta`$.

## שורשים

עבור $`n\ge 3`$, שורשי $`\Psi_n(x)`$ הם $`2\cos\left(\tfrac{2\pi k}{n}\right)`$, כאשר $`1 \le k \lt \tfrac{n}{2}`$ ו-$`\gcd(k, n) = 1`$.[^2] מכיוון ש-$`\Psi_n(x)`$ מתוקן,



```math
\Psi_n(x) = \prod_{1 \le k \lt n/2,\ \gcd(k, n) = 1} \left(x - 2\cos\left(\frac{2\pi k}{n}\right)\right).
```

 יחד עם העובדה שהקוסינוס הוא [פונקציה זוגית](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%95%D7%AA_%D7%96%D7%95%D7%92%D7%99%D7%95%D7%AA_%D7%95%D7%90%D7%99-%D7%96%D7%95%D7%92%D7%99%D7%95%D7%AA), נובע ש-$`2\cos\left(\tfrac{2\pi k}{n}\right)`$ הוא [שלם אלגברי](https://he.wikipedia.org/wiki/%D7%9E%D7%A1%D7%A4%D7%A8_%D7%90%D7%9C%D7%92%D7%91%D7%A8%D7%99) לכל שלם חיובי $`n`$ ולכל שלם $`k`$.

## הקשר לפולינומים הציקלוטומיים

עבור $`n`$ שלם חיובי, יהי $`\zeta_n = e^{2\pi i/n}= \cos\tfrac{2\pi}{n} + i\sin\tfrac{2\pi}{n}`$ שורש יחידה פרימיטיבי מסדר $`n`$. הפולינום המינימלי של $`\zeta_n`$ הוא הפולינום הציקלוטומי ה-$`n`$-י $`\Phi_n(x)`$. מכיוון ש-$`\zeta_n^{-1} = \cos\tfrac{2\pi}{n} - i\sin\tfrac{2\pi}{n}`$, מתקיים $`2\cos\tfrac{2\pi}{n} = \zeta_n + \zeta_n^{-1}`$. הקשר הזה מתבטא בזהות הבאה של להמר, שנכונה לכל [מספר מרוכב](https://he.wikipedia.org/wiki/%D7%9E%D7%A1%D7%A4%D7%A8_%D7%9E%D7%A8%D7%95%D7%9B%D7%91) $`z\ne 0`$ ולכל $`n\ge 3`$:[^3]



```math
\Psi_n\left(z + z^{-1}\right) = z^{-\varphi(n)/2}\,\Phi_n(z).
```

 [^4]

**דוגמה.** עבור $`n=5`$: $`\Psi_5(z+z^{-1})=(z+z^{-1})^2+(z+z^{-1})-1=z^2+z+1+z^{-1}+z^{-2}=z^{-2}(z^4+z^3+z^2+z+1)=z^{-2}\Phi_5(z)`$.

## הקשר לפולינומי צ'בישב

ב-1993 מצאו ווטקינס וזייטלין את הקשר הבא בין $`\Psi_n(x)`$ ל[פולינומי צ'בישב](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%9C%D7%99%D7%A0%D7%95%D7%9E%D7%99_%D7%A6%27%D7%91%D7%99%D7%A9%D7%91) מהסוג הראשון $`T_k`$. אם $`n = 2s + 1`$ אי-זוגי, אז



```math
\prod_{d \mid n}\Psi_d(2x) = 2\big(T_{s + 1}(x) - T_s(x)\big),
```

 ואם $`n = 2s`$ זוגי, אז



```math
\prod_{d \mid n}\Psi_d(2x) = 2\big(T_{s + 1}(x) - T_{s - 1}(x)\big).
```

 (כאן המכפלה כוללת גם את $`d=1`$.) אם $`n`$ חזקה של 2, מתקיים גם ישירות



```math
\Psi_{2^{k+1} }(2x) = 2T_{2^{k-1} }(x),\qquad k\ge 1.
```

 בדקנו בחישוב את שלוש הנוסחאות לכל $`n\le 24`$ ולחזקות של 2 עד 32.

## הערך המוחלט של המקדם החופשי

הערך המוחלט של המקדם החופשי של $`\Psi_n(x)`$ נתון על ידי:[^5]

- $`|\Psi_n(0)|=0`$ אם $`n=4`$;
- $`|\Psi_n(0)|=2`$ אם $`n=2^k`$ עם $`k\ge 0`$, $`k\ne 2`$;
- $`|\Psi_n(0)|=p`$ אם $`n=4p^k`$ עם $`k\ge1`$ ו-$`p\gt 2`$ ראשוני;
- $`|\Psi_n(0)|=1`$ בכל מקרה אחר.

למשל $`\Psi_{12}(0)=-3`$ ($`12=4\cdot 3`$) ו-$`\Psi_{20}(0)=5`$ ($`20=4\cdot 5`$).

## השדה הנוצר

השדה $`K_n = \mathbb{Q}\left(\zeta_n + \zeta_n^{-1}\right)`$ הוא תת-השדה הממשי המקסימלי של ה[שדה הציקלוטומי](%D7%A9%D7%93%D7%94%20%D7%A6%D7%99%D7%A7%D7%9C%D7%95%D7%98%D7%95%D7%9E%D7%99.md) $`\mathbb{Q}(\zeta_n)`$. אם $`\mathcal{O}_{K_n}`$ הוא [חוג השלמים](https://he.wikipedia.org/wiki/%D7%97%D7%95%D7%92_%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D_%D7%94%D7%A9%D7%9C%D7%9E%D7%99%D7%9D) של $`K_n`$, אז $`\mathcal{O}_{K_n} = \mathbb{Z}\left[\zeta_n + \zeta_n^{-1}\right]`$. במילים אחרות, הקבוצה $`\left\{1, \zeta_n + \zeta_n^{-1}, \ldots, \left(\zeta_n + \zeta_n^{-1}\right)^{\varphi(n)/2 - 1}\right\}`$ היא בסיס שלם של $`\mathcal{O}_{K_n}`$. לכן ה[דיסקרימיננטה](https://he.wikipedia.org/wiki/%D7%93%D7%99%D7%A1%D7%A7%D7%A8%D7%99%D7%9E%D7%99%D7%A0%D7%A0%D7%98%D7%94) של השדה $`K_n`$ שווה לדיסקרימיננטה של הפולינום $`\Psi_n(x)`$, כלומר[^6]



```math
D_{K_n} = \begin{cases}2^{(m - 1)2^{m - 2} - 1}, & n = 2^m,\ m \gt 2,\\[4pt] p^{(mp^m - (m + 1)p^{m - 1} - 1)/2}, & n \in \{p^m,\ 2p^m\},\ p \gt 2,\\[4pt] \left(\prod_{i = 1}^{\omega(n)}p_i^{e_i - 1/(p_i - 1)}\right)^{\varphi(n)/2}, & \omega(n) \gt 1,\ n \ne 2p^m,\end{cases}
```

 כאשר $`n=\prod p_i^{e_i}`$ ו-$`\omega(n)`$ הוא מספר הגורמים הראשוניים השונים של $`n`$. בדקנו בחישוב את הנוסחה לכל $`5\le n\le 40`$.

## בדיקה בחישוב

התוכנית הבאה מחשבת את $`\Psi_n`$ ישירות, ובודקת את נוסחת הזיגזג, את נוסחאות המכפלה, את הקשר לצ'בישב ואת חבורת גלואה (כמנת $`(\mathbb{Z}/n\mathbb{Z})^\times/\{\pm1\}`$).

    from math import gcd
    from sympy import (symbols, minimal_polynomial, cos, pi, binomial, expand,
                       chebyshevt, divisors, discriminant)

    x = symbols("x")
    Psi = {n: minimal_polynomial(2 * cos(2 * pi / n), x) for n in range(1, 41)}
    print(Psi[7], "|", Psi[15], "|", Psi[20])

    def chi(n):                      # zigzag through Pascal's triangle, n odd
        m = (n - 1) // 2
        return sum((-1) ** (k // 2) * binomial(m - (k + 1) // 2, k // 2)
                   * x ** (m - k) for k in range(m + 1))

    def prod_psi(n, start=2):
        r = 1
        for d in divisors(n):
            if d >= start:
                r *= Psi[d]
        return expand(r)

    print(all(expand(chi(n) - prod_psi(n)) == 0 for n in range(3, 40, 2)))
    print(all(expand(chi(n + 1) + chi(n - 1) - prod_psi(n)) == 0
              for n in range(2, 40, 2)))
    print(all(expand(prod_psi(2*s + 1, 1).subs(x, 2*x)
                     - 2 * (chebyshevt(s + 1, x) - chebyshevt(s, x))) == 0
              for s in range(1, 12)))
    print(all(expand(prod_psi(2*s, 1).subs(x, 2*x)
                     - 2 * (chebyshevt(s + 1, x) - chebyshevt(s - 1, x))) == 0
              for s in range(1, 12)))
    print(discriminant(Psi[7], x), discriminant(Psi[15], x))

    def galois_is_cyclic(n):
        """(Z/n)^*/{+-1} is cyclic iff some class has order phi(n)/2."""
        units = [a for a in range(1, n) if gcd(a, n) == 1]
        h = len(units) // 2
        def order(a):
            k, b = 1, a
            while b not in (1, n - 1):
                b, k = b * a % n, k + 1
            return k
        return any(order(a) == h for a in units)

    print([n for n in range(3, 41) if not galois_is_cyclic(n)])

הפלט הוא

    x**3 + x**2 - 2*x - 1 | x**4 - x**3 - 4*x**2 + 4*x + 1 | x**4 - 5*x**2 + 5
    True
    True
    True
    True
    49 1125
    [24, 40]

## הערות שוליים



[^1]: בערך האנגלי נכתב שלפולינומים האלה יש חבורת גלואה ציקלית, בלי סייג. הטענה נכונה לרוב ה-$`n`$ הקטנים, אבל לא לכולם: עבור $`n=24`$ כל האיברים של $`(\mathbb{Z}/24\mathbb{Z})^\times`$ הם מסדר 2, ולכן המנה ב-$`\{\pm1\}`$ אינה ציקלית.

[^2]: <span dir="ltr">W. Watkins, J. Zeitlin, The minimal polynomial of cos(2π/n), American Mathematical Monthly 100 (1993), 471–474.</span>

[^3]: <span dir="ltr">D. H. Lehmer, A note on trigonometric algebraic numbers, American Mathematical Monthly 40 (1933), 165–166.</span>

[^4]: בערך האנגלי הזהות מנוסחת לכל $`n`$ חיובי. עבור $`n=1,2`$ היא אינה נכונה: למשל $`\Psi_1(z+z^{-1})=z+z^{-1}-2=\tfrac{(z-1)^2}{z}`$, ואילו $`\Phi_1(z)=z-1`$, והמעריך $`\varphi(1)/2=\tfrac12`$ אינו שלם. בדקנו בחישוב שהזהות נכונה לכל $`3\le n\lt 30`$.

[^5]: <span dir="ltr">C. Adiga, I. N. Cangul, H. N. Ramaswamy, On the constant term of the minimal polynomial of cos(2π/n) over Q, Filomat 30 (2016), 1097–1102.</span>

[^6]: <span dir="ltr">J. J. Liang, On the integral basis of the maximal real subfield of a cyclotomic field, J. Reine Angew. Math. 286–287 (1976), 223–226.</span>


---
**בקורס:** [שיעור 4: חשבון מודולרי](../course/04-%D7%97%D7%A9%D7%91%D7%95%D7%9F-%D7%9E%D7%95%D7%93%D7%95%D7%9C%D7%A8%D7%99.md)


---
קטגוריות: [שדות ציקלוטומיים](../categories/%D7%A9%D7%93%D7%95%D7%AA%20%D7%A6%D7%99%D7%A7%D7%9C%D7%95%D7%98%D7%95%D7%9E%D7%99%D7%99%D7%9D.md) · [תורת המספרים האלגברית](../categories/%D7%AA%D7%95%D7%A8%D7%AA%20%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D%20%D7%94%D7%90%D7%9C%D7%92%D7%91%D7%A8%D7%99%D7%AA.md)


---
<sub>מבוסס על הערך [Minimal polynomial of 2cos(2pi/n)](https://en.wikipedia.org/wiki/Minimal_polynomial_of_2cos%282pi/n%29) בוויקיפדיה האנגלית ([היסטוריית העריכות ומחברים](https://en.wikipedia.org/w/index.php?title=Minimal_polynomial_of_2cos%282pi/n%29&action=history)). התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/%D7%94%D7%A4%D7%95%D7%9C%D7%99%D7%A0%D7%95%D7%9D%20%D7%94%D7%9E%D7%99%D7%A0%D7%99%D7%9E%D7%9C%D7%99%20%D7%A9%D7%9C%202cos%282%CF%80%20%D7%97%D7%9C%D7%A7%D7%99%20n%29.wiki)</sub>
