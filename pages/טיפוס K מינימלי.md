# טיפוס K מינימלי

ב[מתמטיקה](https://he.wikipedia.org/wiki/%D7%9E%D7%AA%D7%9E%D7%98%D7%99%D7%A7%D7%94), **טיפוס K מינימלי** (באנגלית: **minimal K-type**) הוא הצגה של תת-חבורה קומפקטית מקסימלית $`K`$ של חבורת לי חצי-פשוטה $`G`$, שהיא במובן מסוים ההצגה ה"קטנה ביותר" של $`K`$ המופיעה במודול הריש-צ'נדרה של $`G`$. טיפוסי K מינימליים הוצגו על ידי דייוויד ווגן כחלק מתיאור אלגברי של סיווג לנגלנדס.[^1]

## הגדרה

יהי $`\mathfrak t`$ תת-אלגברת קרטן של $`\mathfrak k`$, ו-$`\rho_c`$ חצי סכום השורשים החיוביים של $`K`$. לכל הצגה אי-פריקה של $`K`$ עם משקל עליון $`\mu`$ מתאימים את הנורמה של ווגן $`\|\mu\|=\langle\mu+2\rho_c,\mu+2\rho_c\rangle`$. טיפוס K של מודול $`(\mathfrak g,K)`$ אי-פריק $`X`$ נקרא מינימלי אם הנורמה שלו מינימלית מבין טיפוסי K המופיעים ב-$`X`$. ווגן הוכיח שלכל מודול כזה יש מספר סופי של טיפוסי K מינימליים, שכולם מופיעים בריבוי 1, ושהם קובעים במידה רבה את המודול: בניית ההצגות האי-פריקות מתוך טיפוס K מינימלי נותנת סיווג אלגברי המקביל לסיווג לנגלנדס. עבור הצגות הסדרה הבדידה, טיפוס K המינימלי הוא "פרמטר בלטנר" $`\lambda+\rho_n-\rho_c`$, כאשר $`\lambda`$ פרמטר הריש-צ'נדרה ו-$`\rho_n`$ חצי סכום השורשים הלא קומפקטיים החיוביים.

## דוגמה: $`\mathrm{SL}_2(\mathbb R)`$

עבור $`G=\mathrm{SL}_2(\mathbb R)`$ ו-$`K=\mathrm{SO}(2)`$, טיפוסי K הם הקרקטרים $`e^{in\theta}`$, והנורמה היא $`n^2`$. הקוד בונה מודולי $`(\mathfrak g,K)`$ מתוך פעולת $`\mathfrak{sl}_2`$ על וקטורי משקל, ומוצא:

- לסדרה הבדידה ההולומורפית $`D_k^+`$: טיפוסי K הם $`k,k+2,\dots`$, והמינימלי הוא $`k=(k-1)+1-0`$, פרמטר בלטנר.
- להצגה הסופית ממימד $`d`$: טיפוסי K הם $`-(d-1),\dots,d-1`$, והמינימלי 0 או 1.
- לסדרה העיקרית הספרית: כל המשקלים הזוגיים, והמינימלי 0.

בכל מקרה הוא מוודא שאופרטור קזימיר פועל כסקלר ($`k(k-2)`$ ל-$`D_k^+`$, $`d^2-1`$ להצגה ממימד $`d`$), ורואים ש-$`D_k^+`$ וההצגה ממימד $`k-1`$ חולקות את אותו קרקטר אינפיניטסימלי, אבל נבדלות בטיפוס K המינימלי.

## קוד

    # Minimal K-types for G = SL_2(R), K = SO(2): K-types are characters e^{i n theta}, and Vogan's norm is |n + 2 rho_c|^2 = n^2
    # (rho_c = 0 since K is abelian).  We build the (g, K)-modules from the sl_2 action on weight vectors v_n
    # (H v_n = n v_n, E v_n = a_n v_{n+2}, F v_n = b_n v_{n-2}) and read off the K-types and the minimal one.
    from fractions import Fraction as F
    def casimir_on(weights, a, b):
        """Casimir H^2/4 + (E F + F E)/2 ... computed as H^2 + 2EF + 2FE on each weight vector (proportional to the usual one)"""
        vals = {}
        for n in weights:
            ef = a(n - 2) * b(n) if (n - 2) in weights else 0      # E F v_n = b_n a_{n-2} v_n
            fe = b(n + 2) * a(n) if (n + 2) in weights else 0      # F E v_n = a_n b_{n+2} v_n
            vals[n] = n * n + 2 * ef + 2 * fe
        return vals
    reps = {}
    # holomorphic discrete series D_k^+ (k >= 2): weights k, k+2, ...; E v_n = v_{n+2}, F v_n = -(n-k)(n+k-2)/4 v_{n-2}
    for k in (2, 3, 4, 6):
        W = list(range(k, k + 40, 2))
        reps["D_%d^+" % k] = (W, lambda n: 1, lambda n, k=k: F(-(n - k) * (n + k - 2), 4))
    # finite-dimensional representation of dimension d: weights -(d-1), ..., d-1
    for d in (1, 2, 3, 4):
        W = list(range(-(d - 1), d, 2))
        reps["F_%d" % d] = (W, lambda n, d=d: 1, lambda n, d=d: F((d - 1 - n + 2) * (d - 1 + n), 4))
    # spherical principal series with parameter s: all even weights, E v_n = (s + 1 + n) v_{n+2}/2, F v_n = (s + 1 - n) v_{n-2}/2
    for s in (F(1, 3), F(5, 2)):
        W = list(range(-40, 41, 2))
        reps["PS(s=%s)" % s] = (W, lambda n, s=s: (s + 1 + n) / 2, lambda n, s=s: (s + 1 - n) / 2)
    for name, (W, a, b) in reps.items():
        cas = casimir_on(W, a, b)
        inner = W[1:-1] if len(W) > 2 else W                    # ignore the truncation at the ends of long lists
        const = len({cas[n] for n in inner}) == 1
        minimal = min(W, key=lambda n: (n * n, -n))
        print("%-10s K-types %s...  Casimir constant: %s (= %s)  minimal K-type: %d" % (name, W[:4], const, cas[inner[0] ], minimal))
    print("discrete series D_k^+: minimal K-type k = (Harish-Chandra parameter k-1) + rho_n - rho_c = (k-1) + 1 - 0  (Blattner)")

פלט:

    D_2^+      K-types [2, 4, 6, 8]...  Casimir constant: True (= 0)  minimal K-type: 2
    D_3^+      K-types [3, 5, 7, 9]...  Casimir constant: True (= 3)  minimal K-type: 3
    D_4^+      K-types [4, 6, 8, 10]...  Casimir constant: True (= 8)  minimal K-type: 4
    D_6^+      K-types [6, 8, 10, 12]...  Casimir constant: True (= 24)  minimal K-type: 6
    F_1        K-types [0]...  Casimir constant: True (= 0)  minimal K-type: 0
    F_2        K-types [-1, 1]...  Casimir constant: True (= 3)  minimal K-type: 1
    F_3        K-types [-2, 0, 2]...  Casimir constant: True (= 8)  minimal K-type: 0
    F_4        K-types [-3, -1, 1, 3]...  Casimir constant: True (= 15)  minimal K-type: 1
    PS(s=1/3)  K-types [-40, -38, -36, -34]...  Casimir constant: True (= -8/9)  minimal K-type: 0
    PS(s=5/2)  K-types [-40, -38, -36, -34]...  Casimir constant: True (= 21/4)  minimal K-type: 0
    discrete series D_k^+: minimal K-type k = (Harish-Chandra parameter k-1) + rho_n - rho_c = (k-1) + 1 - 0  (Blattner)

## הערות שוליים



[^1]: <span dir="ltr">D. A. Vogan, The algebraic structure of the representations of semisimple Lie groups I, Annals of Mathematics 109 (1979), no. 1, 1–60.</span>


---
**בקורס:** [שיעור 23: תבניות אוטומורפיות ותוכנית לנגלנדס](../course/23-%D7%AA%D7%95%D7%9B%D7%A0%D7%99%D7%AA-%D7%9C%D7%A0%D7%92%D7%9C%D7%A0%D7%93%D7%A1.md)


---
קטגוריות: [תבניות מודולריות](../categories/%D7%AA%D7%91%D7%A0%D7%99%D7%95%D7%AA%20%D7%9E%D7%95%D7%93%D7%95%D7%9C%D7%A8%D7%99%D7%95%D7%AA.md)


---
<sub>מבוסס על הערך [Minimal K-type](https://en.wikipedia.org/wiki/Minimal_K-type) בוויקיפדיה האנגלית ([היסטוריית העריכות ומחברים](https://en.wikipedia.org/w/index.php?title=Minimal_K-type&action=history)). התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/%D7%98%D7%99%D7%A4%D7%95%D7%A1%20K%20%D7%9E%D7%99%D7%A0%D7%99%D7%9E%D7%9C%D7%99.wiki)</sub>
