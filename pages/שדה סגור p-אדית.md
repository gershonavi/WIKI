# שדה סגור p-אדית

ב[מתמטיקה](https://he.wikipedia.org/wiki/%D7%9E%D7%AA%D7%9E%D7%98%D7%99%D7%A7%D7%94), **שדה סגור p-אדית** (באנגלית: **p-adically closed field**) הוא שדה בעל תכונת סגירות שהיא אנלוג קרוב, עבור שדות p-אדיים, למה שסגירות ממשית היא לשדה הממשי (ראו [שדה סגור ממשית](https://he.wikipedia.org/wiki/%D7%A9%D7%93%D7%94_%D7%A1%D7%92%D7%95%D7%A8_%D7%9E%D7%9E%D7%A9%D7%99%D7%AA)). השדות הוצגו על ידי ג'יימס אקס וסיימון קוכן ב-1965.[^1]

## הגדרה

יהי $`K`$ שדה המספרים הרציונליים $`\mathbb Q`$ ו-$`v`$ ההערכה ה-$`p`$-אדית הרגילה שלו (עם $`v(p)=1`$). אם $`F`$ שדה הרחבה (לא בהכרח אלגברית) של $`K`$, המצויד ב[הערכה](https://he.wikipedia.org/wiki/%D7%94%D7%A2%D7%A8%D7%9B%D7%94_%28%D7%90%D7%9C%D7%92%D7%91%D7%A8%D7%94%29) $`w`$, אומרים ש-$`(F,w)`$ **p-אדי פורמלית** אם:

- $`w`$ מרחיבה את $`v`$ (כלומר $`w(x)=v(x)`$ לכל $`x\in K`$);
- שדה השאריות של $`w`$ מתלכד עם שדה השאריות של $`v`$ (שדה השאריות הוא המנה של [חוג ההערכה](https://he.wikipedia.org/wiki/%D7%AA%D7%97%D7%95%D7%9D_%D7%94%D7%A2%D7%A8%D7%9B%D7%94_%28%D7%AA%D7%95%D7%A8%D7%AA_%D7%94%D7%97%D7%95%D7%92%D7%99%D7%9D%29) $`\{x\in F:w(x)\ge0\}`$ באידיאל המקסימלי $`\{x\in F:w(x)>0\}`$);
- הערך החיובי הקטן ביותר של $`w`$ מתלכד עם הערך החיובי הקטן ביותר של $`v`$ (כלומר 1, כי $`v`$ מנורמלת): במילים אחרות, מפריד מקומי (uniformizer) של $`K`$ נשאר מפריד מקומי של $`F`$.

שימו לב שחבורת הערכים של $`F`$ עשויה להיות גדולה מזו של $`K`$, כי היא עשויה להכיל איברים גדולים לאין שיעור ביחס לה.[^2]

כך אפשר לראות בשדות ה-p-אדיים פורמלית אנלוג לשדות הממשיים פורמלית. למשל, שדה הרציונליים הגאוסיים $`\mathbb Q(i)`$, עם ההערכה $`w`$ הנתונה על ידי $`w(2+i)=1`$ (ו-$`w(2-i)=0`$), הוא 5-אדי פורמלית (המקום $`v=5`$ של הרציונליים מתפצל לשני מקומות של הרציונליים הגאוסיים כי $`x^2+1`$ מתפרק מעל שדה השאריות בן 5 האיברים, ו-$`w`$ הוא אחד מהם). גם שדה המספרים ה-5-אדיים (המכיל את הרציונליים ואת הרציונליים הגאוסיים, המשוכנים לפי המקום $`w`$) הוא 5-אדי פורמלית. לעומת זאת, שדה הרציונליים הגאוסיים אינו 3-אדי פורמלית לאף הערכה, כי ההערכה היחידה עליו המרחיבה את ההערכה ה-3-אדית נתונה על ידי $`w(3)=1`$ ושדה השאריות שלה בן 9 איברים.

אם $`F`$ p-אדי פורמלית ואין לו הרחבה אלגברית אמיתית p-אדית פורמלית, אומרים ש-$`F`$ **סגור p-אדית**. למשל, שדה המספרים ה-p-אדיים סגור p-אדית, וכך גם הסגור האלגברי של הרציונליים בתוכו (שדה המספרים האלגבריים ה-p-אדיים).

אם $`F`$ סגור p-אדית, אז:[^3]

- יש על $`F`$ הערכה יחידה $`w`$ ההופכת אותו לסגור p-אדית (ולכן מותר לומר ש-$`F`$, ולא הזוג $`(F,w)`$, סגור p-אדית);
- $`F`$ הנזלי ביחס להערכה זו (כלומר חוג ההערכה שלו הנזלי);
- חוג ההערכה של $`F`$ הוא בדיוק התמונה של אופרטור קוכן (ראו להלן);
- חבורת הערכים של $`F`$ היא הרחבה על ידי $`\mathbb Z`$ (חבורת הערכים של $`K`$) של חבורה חליקה, עם [הסדר המילוני](https://he.wikipedia.org/wiki/%D7%99%D7%97%D7%A1_%D7%A1%D7%93%D7%A8_%D7%9E%D7%99%D7%9C%D7%95%D7%A0%D7%99).

הטענה הראשונה היא אנלוג לכך שהסדר של שדה סגור ממשית נקבע ביחידות על ידי המבנה האלגברי.

את ההגדרות אפשר להעתיק להקשר כללי יותר: אם $`K`$ שדה עם הערכה $`v`$ כך ש-

- שדה השאריות של $`K`$ סופי (נסמן ב-$`q`$ את גודלו וב-$`p`$ את המאפיין שלו),
- לחבורת הערכים של $`v`$ יש איבר חיובי קטן ביותר (נקרא לו 1, ויהי $`\pi`$ מפריד מקומי, $`v(\pi)=1`$),
- ל-$`K`$ סיעוף מוחלט סופי, כלומר $`v(p)`$ סופי (כפולה סופית של $`v(\pi)=1`$),

אפשר לדבר על שדות $`v`$-אדיים פורמלית (או $`\mathfrak p`$-אדיים, כאשר $`\mathfrak p`$ האידיאל המתאים ל-$`v`$) ועל שדות סגורים $`v`$-אדית. ההנחות האלה מתקיימות למשל בשדה הרציונליים, עם $`q=\pi=p`$ בעל ערך 1.

## אופרטור קוכן

אם $`K`$ שדה עם הערכה $`v`$ המקיימת את ההנחות, מגדירים את **אופרטור קוכן**

  
$`\gamma(z)=\frac1\pi\,\frac{z^q-z}{(z^q-z)^2-1}`$

(כש-$`z^q-z\ne\pm1`$). קל לבדוק שתמיד $`\gamma(z)`$ בעל ערך אי-שלילי: אם $`v(z)\ge0`$ אז $`v(z^q-z)\ge1`$, ואם $`v(z)<0`$ אז $`v(\gamma(z))=-1-qv(z)\ge q-1`$. את אופרטור קוכן אפשר לראות כאנלוג p-אדי (או $`v`$-אדי) של פונקציית הריבוע במקרה הממשי. שדה הרחבה $`F`$ של $`K`$ הוא $`v`$-אדי פורמלית אם ורק אם $`1/\pi`$ אינו שייך לתת-החוג הנוצר מעל חוג ההערכה של $`K`$ על ידי התמונה של אופרטור קוכן על $`F`$. זהו אנלוג לטענה ששדה ממשי פורמלית אם ורק אם $`-1`$ אינו סכום של ריבועים.[^4]

## התורה מסדר ראשון

התורה מסדר ראשון של השדות הסגורים p-אדית (כאן במקרה ה-p-אדי, כלומר $`K`$ שדה הרציונליים ו-$`v`$ ההערכה ה-p-אדית) שלמה ושלמה-מודלית, ואם מעשירים מעט את השפה יש לה [חילוץ כמתים](https://he.wikipedia.org/wiki/%D7%97%D7%99%D7%9C%D7%95%D7%A5_%D7%9B%D7%9E%D7%AA%D7%99%D7%9D). לכן אפשר להגדיר שדות סגורים p-אדית כשדות שהתורה מסדר ראשון שלהם שקולה אלמנטרית לזו של $`\mathbb Q_p`$ (ראו גם [משפט אקס–קוכן](%D7%9E%D7%A9%D7%A4%D7%98%20%D7%90%D7%A7%D7%A1%E2%80%93%D7%A7%D7%95%D7%9B%D7%9F.md)).

## בדיקה מספרית

הקוד בודק שלאופרטור קוכן על $`\mathbb Q`$ עם ההערכה ה-$`p`$-אדית ($`p=2,3,5,7`$) תמיד ערך אי-שלילי, ושאותו דבר נכון ב-$`\mathbb Q(i)`$ עם המקום $`w(2+i)=1`$ מעל 5. לעומת זאת, ב-$`\mathbb Q(i)`$ מעל 3, $`\gamma(i)=\tfrac{2}{15}i`$ בעל ערך 3-אדי $`-1`$, כך ש-$`1/3`$ שייך לחוג שיוצרים ערכי האופרטור, ו-$`\mathbb Q(i)`$ אינו 3-אדי פורמלית.

## קוד

    # The Kochen operator gamma(z) = (1/pi) (z^q - z) / ((z^q - z)^2 - 1), a p-adic analogue of squaring.
    from fractions import Fraction as Fr
    import random
    random.seed(4)

    def vp(x, p):
        x = Fr(x)
        if x == 0: return float("inf")
        v = 0; a, b = x.numerator, x.denominator
        while a % p == 0: a //= p; v += 1
        while b % p == 0: b //= p; v -= 1
        return v
    def kochen(z, q, pi):
        t = z ** q - z
        return Fr(1, 1) / pi * t / (t * t - 1)
    for p in (2, 3, 5, 7):
        vals = []
        for _ in range(2000):
            z = Fr(random.randrange(-10 ** 6, 10 ** 6), random.choice([1, p, p * p, random.randrange(1, 10 ** 4)]))
            t = z ** p - z
            if t * t == 1: continue
            vals.append(vp(kochen(z, p, p), p))
        print("Q with the %d-adic valuation: min valuation of gamma(z) over 2000 random rationals = %d (never negative)" % (p, min(vals)))

    # Gaussian rationals: formally 5-adic for the place w(2 + i) = 1, but not formally 3-adic (residue field F_9).
    class G:
        """Gaussian rational a + b i with Fraction coefficients"""
        def __init__(s, a, b=0): s.a, s.b = Fr(a), Fr(b)
        def __add__(s, o): o = o if isinstance(o, G) else G(o); return G(s.a + o.a, s.b + o.b)
        def __sub__(s, o): o = o if isinstance(o, G) else G(o); return G(s.a - o.a, s.b - o.b)
        def __mul__(s, o): o = o if isinstance(o, G) else G(o); return G(s.a * o.a - s.b * o.b, s.a * o.b + s.b * o.a)
        def __truediv__(s, o):
            o = o if isinstance(o, G) else G(o); n = o.a * o.a + o.b * o.b
            return s * G(o.a / n, -o.b / n)
        def __pow__(s, k):
            r = G(1)
            for _ in range(k): r = r * s
            return r
        def __eq__(s, o): o = o if isinstance(o, G) else G(o); return s.a == o.a and s.b == o.b
    def w_2plus_i(z):
        """valuation at the prime 2 + i of Z[i] (5 = (2+i)(2-i))"""
        if z == 0: return float("inf")
        v = 0; pi = G(2, 1)
        # clear denominators
        den = z.a.denominator * z.b.denominator // __import__("math").gcd(z.a.denominator, z.b.denominator)
        x = z * den; d = den
        def div_ok(x):
            y = x / pi; return y.a.denominator == 1 and y.b.denominator == 1, y
        while True:
            ok, y = div_ok(x)
            if not ok: break
            x = y; v += 1
        # denominator: d is a rational integer; v_{2+i}(d) = v_5(d)
        return v - vp(d, 5)
    def v3(z):
        if z == 0: return float("inf")
        return min(vp(z.a, 3), vp(z.b, 3))           # 3 is inert in Z[i]
    vals5, vals3 = [], []
    for _ in range(500):
        z = G(Fr(random.randrange(-300, 300), random.randrange(1, 60)), Fr(random.randrange(-300, 300), random.randrange(1, 60)))
        t5 = z ** 5 - z; t3 = z ** 3 - z
        if not (t5 * t5 - 1 == 0): vals5.append(w_2plus_i((t5 / (t5 * t5 - 1)) / G(2, 1)))
        if not (t3 * t3 - 1 == 0): vals3.append(v3((t3 / (t3 * t3 - 1)) / G(3)))
    print("Q(i), place w(2 + i) = 1 above 5, uniformizer 2 + i: min w(gamma(z)) over 500 random z = %d" % min(vals5))
    i = G(0, 1); t = i ** 3 - i
    g = (t / (t * t - 1)) / G(3)
    print("Q(i) at 3 (residue field F_9): gamma(i) = %s + %s i, with 3-adic valuation %d < 0, so 1/3 lies in the ring generated by the Kochen values"
          % (g.a, g.b, v3(g)))
    print("   min v_3(gamma(z)) over 500 random z:", min(vals3))

פלט:

    Q with the 2-adic valuation: min valuation of gamma(z) over 2000 random rationals = 0 (never negative)
    Q with the 3-adic valuation: min valuation of gamma(z) over 2000 random rationals = 0 (never negative)
    Q with the 5-adic valuation: min valuation of gamma(z) over 2000 random rationals = 0 (never negative)
    Q with the 7-adic valuation: min valuation of gamma(z) over 2000 random rationals = 0 (never negative)
    Q(i), place w(2 + i) = 1 above 5, uniformizer 2 + i: min w(gamma(z)) over 500 random z = 0
    Q(i) at 3 (residue field F_9): gamma(i) = 0 + 2/15 i, with 3-adic valuation -1 < 0, so 1/3 lies in the ring generated by the Kochen values
       min v_3(gamma(z)) over 500 random z: -1

## ראו גם

- [משפט אקס–קוכן](%D7%9E%D7%A9%D7%A4%D7%98%20%D7%90%D7%A7%D7%A1%E2%80%93%D7%A7%D7%95%D7%9B%D7%9F.md)
- [שדה סגור ממשית](https://he.wikipedia.org/wiki/%D7%A9%D7%93%D7%94_%D7%A1%D7%92%D7%95%D7%A8_%D7%9E%D7%9E%D7%A9%D7%99%D7%AA)
- [מספר p-אדי](https://he.wikipedia.org/wiki/%D7%9E%D7%A1%D7%A4%D7%A8_p-%D7%90%D7%93%D7%99)

## הערות שוליים



[^1]: <span dir="ltr">J. Ax, S. Kochen, Diophantine problems over local fields II. A complete set of axioms for p-adic number theory, American Journal of Mathematics 87 (1965), 631–648.</span>

[^2]: <span dir="ltr">The English article says that "the value group of K may be larger than that of F since it may contain infinitely large elements over the latter". It is the other way round: K = Q has value group Z, and the value group of the extension F contains that of K and may be larger, containing elements infinitely large compared to Z (as in the description of the value group of a p-adically closed field below).</span>

[^3]: <span dir="ltr">M. Jarden, P. Roquette, The Nullstellensatz over p-adically closed fields, Journal of the Mathematical Society of Japan 32 (1980), 425–460, lemma 4.1.</span>

[^4]: <span dir="ltr">S. Kochen, Integer valued rational functions over the p-adic numbers: A p-adic analogue of the theory of real fields, in: Number Theory, Proc. Sympos. Pure Math. 12, AMS (1969), 57–73; F.-V. Kuhlmann, p-adically closed field, Encyclopedia of Mathematics.</span>


---
**בקורס:** [שיעור 19: תורת המספרים האלגברית – שדות מספרים, אידיאלים וחבורת המחלקות](../course/19-%D7%AA%D7%95%D7%A8%D7%AA-%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D-%D7%94%D7%90%D7%9C%D7%92%D7%91%D7%A8%D7%99%D7%AA.md) · [שיעור 19: תורת המספרים האלגברית: שדות מספרים, אידיאלים וחבורת המחלקות](../course/19-%D7%AA%D7%95%D7%A8%D7%AA-%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D-%D7%94%D7%90%D7%9C%D7%92%D7%91%D7%A8%D7%99%D7%AA.md)


---
קטגוריות: [מספרים p-אדיים](../categories/%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D%20p-%D7%90%D7%93%D7%99%D7%99%D7%9D.md)


---
<sub>מבוסס על הערך [P-adically closed field](https://en.wikipedia.org/wiki/P-adically_closed_field) בוויקיפדיה האנגלית ([היסטוריית העריכות ומחברים](https://en.wikipedia.org/w/index.php?title=P-adically_closed_field&action=history)). התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/%D7%A9%D7%93%D7%94%20%D7%A1%D7%92%D7%95%D7%A8%20p-%D7%90%D7%93%D7%99%D7%AA.wiki)</sub>
