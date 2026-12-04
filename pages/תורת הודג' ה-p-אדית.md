# תורת הודג' ה-p-אדית

ב[מתמטיקה](https://he.wikipedia.org/wiki/%D7%9E%D7%AA%D7%9E%D7%98%D7%99%D7%A7%D7%94), **תורת הודג' ה-p-אדית** (באנגלית: **p-adic Hodge theory**) היא תורה שנותנת דרך לסווג ולחקור ייצוגי גלואה p-אדיים של [שדות מקומיים](https://he.wikipedia.org/wiki/%D7%A9%D7%93%D7%94_%D7%9E%D7%A7%D7%95%D7%9E%D7%99) ממאפיין 0 עם שדה שאריות ממאפיין $`p`$ (כמו $`\mathbb Q_p`$). ראשית התורה בעבודה של [ז'אן-פייר סר](https://he.wikipedia.org/wiki/%D7%96%27%D7%90%D7%9F-%D7%A4%D7%99%D7%99%D7%A8_%D7%A1%D7%A8) וג'ון טייט על [מודולי טייט](%D7%9E%D7%95%D7%93%D7%95%D7%9C%20%D7%98%D7%99%D7%99%D7%98.md) של [יריעות אבליות](https://he.wikipedia.org/wiki/%D7%99%D7%A8%D7%99%D7%A2%D7%94_%D7%90%D7%91%D7%9C%D7%99%D7%AA) ועל מושג **ייצוג הודג'–טייט**. ייצוגי הודג'–טייט קשורים לפירוקים מסוימים של תורות קוהומולוגיה p-אדיות, שמקבילים לפירוק הודג', ומכאן השם. התפתחויות נוספות נבעו מתכונות של ייצוגי גלואה p-אדיים שמתקבלים מהקוהומולוגיה האטאלית של יריעות. ז'אן-מרק פונטן הציג רבים מהמושגים הבסיסיים של התחום.

## סיווג כללי של ייצוגים p-אדיים

יהי $`K`$ שדה מקומי עם שדה שאריות $`k`$ ממאפיין $`p`$. בערך הזה, **ייצוג p-אדי** של $`K`$ (או של $`G_K`$, חבורת גלואה המוחלטת של $`K`$) הוא ייצוג רציף $`\rho: G_K \to \mathrm{GL}(V)`$, כאשר $`V`$ [מרחב וקטורי](https://he.wikipedia.org/wiki/%D7%9E%D7%A8%D7%97%D7%91_%D7%95%D7%A7%D7%98%D7%95%D7%A8%D7%99) ממימד סופי מעל $`\mathbb Q_p`$. כל הייצוגים ה-p-אדיים של $`K`$ יוצרים קטגוריה אבלית, שנסמן $`\mathrm{Rep}_{\mathbb Q_p}(K)`$. תורת הודג' ה-p-אדית נותנת תת-אוספים של ייצוגים p-אדיים לפי מידת ה"נחמדות" שלהם, וגם [פונקטורים](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A0%D7%A7%D7%98%D7%95%D7%A8) נאמנים לקטגוריות של אובייקטים של אלגברה ליניארית, שקל יותר לחקור. הסיווג הבסיסי הוא:



```math
\mathrm{Rep}_{\mathrm{crys} }(K) \subsetneq \mathrm{Rep}_{\mathrm{st} }(K) \subsetneq \mathrm{Rep}_{\mathrm{dR} }(K) \subsetneq \mathrm{Rep}_{\mathrm{HT} }(K) \subsetneq \mathrm{Rep}_{\mathbb Q_p}(K),
```

 כאשר כל אוסף הוא תת-קטגוריה מלאה שמוכלת ממש בבאה אחריה. לפי הסדר, אלה הקטגוריות של הייצוגים **הקריסטליים**, **החצי-יציבים**, **של דה ראם**, **של הודג'–טייט**, ושל כל הייצוגים ה-p-אדיים. בנוסף אפשר להגדיר עוד שתי קטגוריות: הייצוגים **הקריסטליים פוטנציאלית** $`\mathrm{Rep}_{\mathrm{pcrys} }(K)`$ והייצוגים **החצי-יציבים פוטנציאלית** $`\mathrm{Rep}_{\mathrm{pst} }(K)`$. השנייה מכילה ממש את הראשונה, שבדרך כלל מכילה ממש את $`\mathrm{Rep}_{\mathrm{crys} }(K)`$. בנוסף, $`\mathrm{Rep}_{\mathrm{pst} }(K)`$ מכילה בדרך כלל ממש את $`\mathrm{Rep}_{\mathrm{st} }(K)`$, ומוכלת ב-$`\mathrm{Rep}_{\mathrm{dR} }(K)`$, עם שוויון כששדה השאריות של $`K`$ סופי. הטענה האחרונה נקראת **משפט המונודרומיה ה-p-אדי** (ברז'ה, 2002).

דוגמאות: ה[קרקטר הציקלוטומי](%D7%A7%D7%A8%D7%A7%D7%98%D7%A8%20%D7%A6%D7%99%D7%A7%D7%9C%D7%95%D7%98%D7%95%D7%9E%D7%99.md) ה-p-אדי $`\chi`$, כלומר הייצוג $`\mathbb Q_p(1)`$ על מודול טייט של $`\mu_{p^\infty}`$, קריסטלי. המודול $`V_p(E) = T_p(E) \otimes \mathbb Q_p`$ של עקום אליפטי $`E`$ מעל $`K`$ קריסטלי אם ל-$`E`$ יש רדוקציה טובה, וחצי-יציב אבל לא קריסטלי אם ל-$`E`$ יש רדוקציה כפלית מפוצלת ([עקום טייט](%D7%A2%D7%A7%D7%95%D7%9D%20%D7%98%D7%99%D7%99%D7%98.md)). לפי משפטים של טייט ושל סן, קרקטר $`\psi: G_K \to \mathbb Q_p^*`$ הוא הודג'–טייט אם ורק אם $`\psi\chi^i`$ בעל תמונה סופית על חבורת האינרציה עבור $`i`$ שלם כלשהו; למשל, חזקה $`\chi^s`$ (המוגדרת על תת-חבורה פתוחה) עם $`s \in \mathbb Z_p \setminus \mathbb Z`$ אינה הודג'–טייט.

## חוגי מחזורים ואיזומורפיזמי השוואה בגאומטריה אריתמטית

האסטרטגיה הכללית של תורת הודג' ה-p-אדית, שהציג פונטן, היא לבנות **חוגי מחזורים** (period rings), כמו $`B_{\mathrm{dR} }, B_{\mathrm{st} }, B_{\mathrm{cris} }`$ ו-$`B_{\mathrm{HT} }`$, שיש להם גם פעולה של $`G_K`$ וגם מבנה אלגברי-ליניארי כלשהו, ולהתבונן ב**מודולי דיודונה**



```math
D_B(V) = (B \otimes_{\mathbb Q_p} V)^{G_K}
```

 (כאשר $`B`$ חוג מחזורים ו-$`V`$ ייצוג p-אדי). למודולים האלה כבר אין פעולה של $`G_K`$, אבל יש להם מבנים אלגבריים-ליניאריים שעוברים בירושה מ-$`B`$. בפרט, הם מרחבים וקטוריים מעל השדה הקבוע $`E := B^{G_K}`$. הבנייה הזאת היא חלק מהפורמליזם של **ייצוגים $`B`$-קבילים** של פונטן. עבור חוג מחזורים $`B_*`$ מהרשימה ($`* = \mathrm{HT}, \mathrm{dR}, \mathrm{st}, \mathrm{cris}`$), הקטגוריה $`\mathrm{Rep}_*(K)`$ שהוזכרה למעלה היא קטגוריית הייצוגים ה-$`B_*`$-קבילים, כלומר הייצוגים ה-p-אדיים $`V`$ שעבורם



```math
\dim_E D_{B_*}(V) = \dim_{\mathbb Q_p} V,
```

 או, באופן שקול, שעבורם מורפיזם ההשוואה



```math
\alpha_V: B_* \otimes_E D_{B_*}(V) \longrightarrow B_* \otimes_{\mathbb Q_p} V
```

 הוא איזומורפיזם. (תמיד מתקיים $`\le`$.)

הפורמליזם הזה (והשם "חוג מחזורים") צמח מכמה תוצאות והשערות על איזומורפיזמי השוואה בגאומטריה אריתמטית ובגאומטריה מרוכבת:

- אם $`X`$ סכמה חלקה ונאותה מעל $`\mathbb C`$, יש איזומורפיזם השוואה קלאסי בין הקוהומולוגיה של דה ראם האלגברית של $`X`$ מעל $`\mathbb C`$ לבין הקוהומולוגיה הסינגולרית של $`X(\mathbb C)`$:



```math
H^*_{\mathrm{dR} }(X/\mathbb C) \cong H^*(X(\mathbb C), \mathbb Q) \otimes_{\mathbb Q} \mathbb C.
```



  
את האיזומורפיזם הזה אפשר לקבל מזיווג שמתקבל מאינטגרציה של תבניות דיפרנציאליות מהקוהומולוגיה של דה ראם האלגברית על מחזורים מה[הומולוגיה](https://he.wikipedia.org/wiki/%D7%97%D7%91%D7%95%D7%A8%D7%95%D7%AA_%D7%94%D7%94%D7%95%D7%9E%D7%95%D7%9C%D7%95%D7%92%D7%99%D7%94) הסינגולרית. התוצאה של אינטגרציה כזו נקראת **מחזור** (period), ובאופן כללי היא מספר מרוכב. זה מסביר למה צריך להכפיל טנזורית את הקוהומולוגיה הסינגולרית ב-$`\mathbb C`$; מנקודת המבט הזאת, $`\mathbb C`$ מכיל את כל המחזורים הדרושים להשוואה בין הקוהומולוגיה של דה ראם האלגברית לקוהומולוגיה הסינגולרית, ולכן אפשר לקרוא לו חוג מחזורים במצב הזה.

- באמצע שנות ה-60 שיער טייט שאיזומורפיזם דומה צריך להתקיים עבור סכמות חלקות ונאותות $`X`$ מעל $`K`$, בין הקוהומולוגיה של דה ראם האלגברית לקוהומולוגיה האטאלית ה-p-אדית (**השערת הודג'–טייט**, שנקראת גם $`C_{\mathrm{HT} }`$). במפורש: יהי $`\mathbb C_K`$ ההשלמה של סגור אלגברי של $`K`$, ויהי $`\mathbb C_K(i)`$ השדה $`\mathbb C_K`$ עם הפעולה $`g \cdot z = \chi(g)^i g(z)`$ של $`G_K`$ (כאשר $`\chi`$ הקרקטר הציקלוטומי ה-p-אדי ו-$`i`$ שלם), ויהי $`B_{\mathrm{HT} } := \bigoplus_{i\in\mathbb Z}\mathbb C_K(i)`$. אז יש איזומורפיזם פונקטוריאלי



```math
B_{\mathrm{HT} } \otimes_K \mathrm{gr}\,H^*_{\mathrm{dR} }(X/K) \cong B_{\mathrm{HT} } \otimes_{\mathbb Q_p} H^*_{\mathrm{\acute et} }(X \times_K \overline K, \mathbb Q_p)
```



  
של מרחבים וקטוריים מדורגים עם פעולה של $`G_K`$ (הקוהומולוגיה של דה ראם מצוידת בסינון הודג', ו-$`\mathrm{gr}\,H^*_{\mathrm{dR} }`$ הוא המדורג המתאים). את ההשערה הזאת הוכיח [גרד פלטינגס](https://he.wikipedia.org/wiki/%D7%92%D7%A8%D7%93_%D7%A4%D7%90%D7%9C%D7%98%D7%99%D7%A0%D7%92%D7%A1) בסוף שנות ה-80, אחרי תוצאות חלקיות של כמה מתמטיקאים (וביניהם טייט עצמו). למשל, עבור עקום אליפטי $`E`$ מעל $`K`$ מתקבל פירוק הודג'–טייט $`V_p(E) \otimes \mathbb C_K \cong \mathbb C_K \oplus \mathbb C_K(1)`$: **משקלי הודג'–טייט** של $`V_p(E)`$ הם 0 ו-1.

- עבור יריעה אבלית $`X`$ עם רדוקציה טובה מעל שדה p-אדי $`K`$, אלכסנדר גרותנדיק ניסח מחדש משפט של טייט כך: הקוהומולוגיה הקריסטלית $`H^1(X/W(k)) \otimes \mathbb Q_p`$ של הסיב המיוחד (עם אנדומורפיזם פרובניוס על החבורה הזאת ועם סינון הודג' על החבורה הזאת אחרי הכפלה טנזורית ב-$`K`$), והקוהומולוגיה האטאלית ה-p-אדית $`H^1(X, \mathbb Q_p)`$ (עם הפעולה של חבורת גלואה של $`K`$), מכילות אותו מידע. שתיהן שקולות לחבורה ה-p-חליקה המתאימה ל-$`X`$, עד איזוגניה. גרותנדיק שיער שצריכה להיות דרך לעבור ישירות מהקוהומולוגיה האטאלית ה-p-אדית לקוהומולוגיה הקריסטלית (ובחזרה), לכל היריעות עם רדוקציה טובה מעל שדות p-אדיים. היחס המשוער הזה נודע בשם **הפונקטור המסתורי**.

כדי לשפר את השערת הודג'–טייט להשערה על הקוהומולוגיה של דה ראם עצמה (ולא רק על המדורג שלה), בנה פונטן חוג מסונן $`B_{\mathrm{dR} }`$ שהמדורג שלו הוא $`B_{\mathrm{HT} }`$, ושיער את הדבר הבא (שנקרא $`C_{\mathrm{dR} }`$) לכל סכמה חלקה ונאותה $`X`$ מעל $`K`$:



```math
B_{\mathrm{dR} } \otimes_K H^*_{\mathrm{dR} }(X/K) \cong B_{\mathrm{dR} } \otimes_{\mathbb Q_p} H^*_{\mathrm{\acute et} }(X \times_K \overline K, \mathbb Q_p)
```

 כמרחבים וקטוריים מסוננים עם פעולה של $`G_K`$. כך אפשר לומר ש-$`B_{\mathrm{dR} }`$ מכיל את כל המחזורים (ה-p-אדיים) הדרושים להשוואה בין הקוהומולוגיה של דה ראם האלגברית לקוהומולוגיה האטאלית ה-p-אדית, בדיוק כמו שהמספרים המרוכבים שימשו בהשוואה עם הקוהומולוגיה הסינגולרית למעלה. מכאן השם של $`B_{\mathrm{dR} }`$: **חוג המחזורים ה-p-אדיים**.

באופן דומה, כדי לנסח השערה שמסבירה את הפונקטור המסתורי של גרותנדיק, הציג פונטן חוג $`B_{\mathrm{cris} }`$ עם פעולה של $`G_K`$, "פרובניוס" $`\varphi`$, וסינון אחרי הרחבת הסקלרים מ-$`K_0`$ ל-$`K`$ (כאן $`K_0 = W(k)[1/p]`$ תת-השדה הלא מסועף המקסימלי). הוא שיער את הדבר הבא (שנקרא $`C_{\mathrm{cris} }`$) לכל סכמה חלקה ונאותה $`X`$ מעל $`K`$ עם רדוקציה טובה:



```math
B_{\mathrm{cris} } \otimes_{K_0} H^*_{\mathrm{dR} }(X/K) \cong B_{\mathrm{cris} } \otimes_{\mathbb Q_p} H^*_{\mathrm{\acute et} }(X \times_K \overline K, \mathbb Q_p)
```

 כמרחבים וקטוריים עם פעולת $`\varphi`$, פעולת $`G_K`$, וסינון אחרי הרחבת הסקלרים ל-$`K`$ (כאן $`H^*_{\mathrm{dR} }(X/K)`$ נתפס כמרחב וקטורי מעל $`K_0`$ עם פעולת $`\varphi`$, דרך ההשוואה שלו לקוהומולוגיה הקריסטלית של הסיב המיוחד).[^1] את שתי ההשערות, $`C_{\mathrm{dR} }`$ ו-$`C_{\mathrm{cris} }`$, הוכיח פלטינגס.

כשמשווים את שתי ההשערות האלה עם מושג הייצוגים ה-$`B_*`$-קבילים שלמעלה, רואים שאם $`X`$ סכמה חלקה ונאותה מעל $`K`$ (עם רדוקציה טובה), ו-$`V`$ ייצוג גלואה ה-p-אדי שמתקבל כחבורת הקוהומולוגיה האטאלית ה-p-אדית ה-$`i`$-ית שלה, אז



```math
D_{B_*}(V) = H^i_{\mathrm{dR} }(X/K).
```

 במילים אחרות, יש לחשוב על מודולי דיודונה כעל התורות הקוהומולוגיות האחרות שקשורות ל-$`V`$.

בסוף שנות ה-80 ניסחו פונטן ואווה יאנסן השערת השוואה נוספת, $`C_{\mathrm{st} }`$, שהפעם מתירה ל-$`X`$ רדוקציה חצי-יציבה. פונטן בנה חוג $`B_{\mathrm{st} }`$ עם פעולה של $`G_K`$, "פרובניוס" $`\varphi`$, סינון אחרי הרחבת הסקלרים מ-$`K_0`$ ל-$`K`$ (ואחרי קיבוע הרחבה של הלוגריתם ה-p-אדי), ו**אופרטור מונודרומיה** $`N`$. כש-$`X`$ בעלת רדוקציה חצי-יציבה, אפשר לצייד את הקוהומולוגיה של דה ראם בפעולת $`\varphi`$ ובאופרטור מונודרומיה, דרך ההשוואה שלה עם הקוהומולוגיה הלוג-קריסטלית שהציג לראשונה אוסמו היודו. ההשערה אומרת אז ש-



```math
B_{\mathrm{st} } \otimes_{K_0} H^*_{\mathrm{log\text{-}cris} }(X/K) \cong B_{\mathrm{st} } \otimes_{\mathbb Q_p} H^*_{\mathrm{\acute et} }(X \times_K \overline K, \mathbb Q_p)
```

 כמרחבים וקטוריים עם פעולת $`\varphi`$, פעולת $`G_K`$, סינון אחרי הרחבת הסקלרים ל-$`K`$, ואופרטור מונודרומיה $`N`$. את ההשערה הזאת הוכיח טקשי צוג'י בסוף שנות ה-90.

## קבילות חלשה ומצולעי ניוטון והודג'

עבור ייצוג קריסטלי $`V`$, המודול $`D = D_{\mathrm{cris} }(V)`$ הוא **מודול φ מסונן**: מרחב וקטורי מעל $`K_0`$ עם פרובניוס $`\varphi`$ (חצי-ליניארי) וסינון יורד על $`D_K = D \otimes_{K_0} K`$. לכל מודול כזה יש שני מצולעים: **מצולע ניוטון**, שהשיפועים שלו הם ההערכות ה-p-אדיות של הערכים העצמיים של $`\varphi`$, ו**מצולע הודג**', שהשיפועים שלו הם הקפיצות של הסינון (משקלי הודג'–טייט). משפט של קולמז' ופונטן (2000) אומר שמודולי φ מסוננים שמתקבלים מייצוגים קריסטליים הם בדיוק המודולים **הקבילים החלשים**: לכל תת-מודול $`D'`$ שיציב תחת $`\varphi`$ (עם הסינון המושרה), נקודת הקצה של מצולע ניוטון שלו אינה מתחת לנקודת הקצה של מצולע הודג' שלו, ובמודול כולו שתי נקודות הקצה מתלכדות. מזה נובע שמצולע ניוטון כולו נמצא מעל מצולע הודג'. עבור $`V = H^1_{\mathrm{\acute et} }`$ של עקום מגנוס $`g`$ עם רדוקציה טובה, הערכים העצמיים של $`\varphi`$ הם הערכים העצמיים של פרובניוס על הרדוקציה, ומשקלי הודג' הם 0 ($`g`$ פעמים) ו-1 ($`g`$ פעמים); מכאן מתקבל ש"מצולע ניוטון נמצא מעל מצולע הודג'" (אי-שוויון של מאזור).

## דוגמה חישובית

הקוד בודק, בעזרת PARI/GP (דרך cypari2), את אי-השוויון בין המצולעים עבור $`H^1`$ של עקומים עם רדוקציה טובה: מחשבים את הפולינום האופייני של פרובניוס ($`x^2 - a_px + p`$ לעקומים האליפטיים 11a1 ו-37a1, ופולינום ממעלה 4 לעקומים מגנוס 2) ואת השיפועים של מצולע ניוטון שלו, ומשווים למצולע הודג'. מופיעים כל הסוגים: רגיל (שיפועים 0 ו-1), על-סינגולרי (כל השיפועים $`1/2`$) ומעורב ($`0, 1/2, 1/2, 1`$ עבור $`y^2 = x^5 - x + 1`$ ב-$`p = 7`$). בסוף, העקום 11a1 ב-$`p = 11`$ הוא בעל רדוקציה כפלית מפוצלת: פרמטר טייט שלו מקיים $`v_{11}(q) = 5 \gt 0`$, ולכן $`V_{11}(E)`$ חצי-יציב ולא קריסטלי.

    # תורת הודג' ה-p-אדית: מצולע ניוטון מעל מצולע הודג' עבור D_cris(H^1)
    # עבור עקום עם רדוקציה טובה ב-p, הפרובניוס phi על D_cris(H^1) הוא בעל הפולינום
    # האופייני של פרובניוס על העקום המצומצם, ועקבי הודג' של H^1 הם 0 (g פעמים) ו-1 (g פעמים).
    # קבילות חלשה (משפט קולמז'-פונטן) דורשת: מצולע ניוטון מעל מצולע הודג', עם אותן נקודות קצה.
    from fractions import Fraction as Fr
    from cypari2 import Pari
    pari = Pari()
    pari.allocatemem(10**8, 2*10**9, silent=True)

    def slopes(P, p):
        """הערכות p-אדיות של השורשים (שיפועי מצולע ניוטון), בסדר עולה"""
        return sorted(Fr(str(s)) for s in pari.newtonpoly(P, p))

    def polygon(sl):
        pts, y = [(0, Fr(0))], Fr(0)
        for k, s in enumerate(sl):
            y += s; pts.append((k + 1, y))
        return pts

    def check(name, P, p, g):
        newton = slopes(P, p)
        hodge = [Fr(0)] * g + [Fr(1)] * g
        N, H = polygon(newton), polygon(hodge)
        above = all(n[1] >= h[1] for n, h in zip(N, H))
        same_end = N[-1] == H[-1]
        kind = "ordinary" if newton.count(0) == g else ("supersingular" if all(s == Fr(1, 2) for s in newton) else "mixed")
        print(f"{name:>14} p={p:>2}: Newton slopes {[str(s) for s in newton]}, Hodge {[0]*g + [1]*g}, "
              f"Newton above Hodge: {above}, same endpoints: {same_end}, {kind}")
        return above and same_end

    ok = True
    x = pari('x')
    # עקומים אליפטיים: x^2 - a_p x + p
    for coeffs, name in [([0, -1, 1, -10, -20], "11a1"), ([0, 0, 1, -1, 0], "37a1")]:
        E = pari.ellinit(coeffs)
        N = int(pari.ellglobalred(E)[0])
        for p in [2, 3, 5, 7, 13, 17, 19, 23, 29]:
            if N % p == 0: continue
            a = int(pari.ellap(E, p))
            ok &= check(name, x**2 - a*x + p, p, 1)
    # עקומים מגנוס 2: פולינום פרובניוס ממעלה 4, עקבי הודג' 0, 0, 1, 1
    for fs, primes in [("x^5 + x + 1", [5, 11, 13]), ("x^5 - x + 1", [7])]:
        f = pari(fs)
        for p in primes:
            if pari.poldisc(f) % p == 0: continue
            P = pari.hyperellcharpoly(f * pari.Mod(1, p))
            ok &= check("y^2=" + fs.replace(" ", ""), P, p, 2)
    print("all checks passed:", ok)

    # עקום עם רדוקציה כפלית מפוצלת (עקום טייט) הוא חצי-יציב ולא קריסטלי:
    # 11a1 ב-p = 11: a_11 = 1 והפרמטר q של טייט מקיים v(q) = 5 > 0; אופרטור המונודרומיה N שונה מאפס.
    E = pari.ellinit([0, -1, 1, -10, -20])
    print("11a1 at p=11: a_11 =", pari.ellap(E, 11), "; v_11(q_Tate) =",
          pari.valuation(pari('ellinit([0,-1,1,-10,-20], O(11^20)).tate')[2], 11))

פלט:

              11a1 p= 2: Newton slopes ['1/2', '1/2'], Hodge [0, 1], Newton above Hodge: True, same endpoints: True, supersingular
              11a1 p= 3: Newton slopes ['0', '1'], Hodge [0, 1], Newton above Hodge: True, same endpoints: True, ordinary
              11a1 p= 5: Newton slopes ['0', '1'], Hodge [0, 1], Newton above Hodge: True, same endpoints: True, ordinary
              11a1 p= 7: Newton slopes ['0', '1'], Hodge [0, 1], Newton above Hodge: True, same endpoints: True, ordinary
              11a1 p=13: Newton slopes ['0', '1'], Hodge [0, 1], Newton above Hodge: True, same endpoints: True, ordinary
              11a1 p=17: Newton slopes ['0', '1'], Hodge [0, 1], Newton above Hodge: True, same endpoints: True, ordinary
              11a1 p=19: Newton slopes ['1/2', '1/2'], Hodge [0, 1], Newton above Hodge: True, same endpoints: True, supersingular
              11a1 p=23: Newton slopes ['0', '1'], Hodge [0, 1], Newton above Hodge: True, same endpoints: True, ordinary
              11a1 p=29: Newton slopes ['1/2', '1/2'], Hodge [0, 1], Newton above Hodge: True, same endpoints: True, supersingular
              37a1 p= 2: Newton slopes ['1/2', '1/2'], Hodge [0, 1], Newton above Hodge: True, same endpoints: True, supersingular
              37a1 p= 3: Newton slopes ['1/2', '1/2'], Hodge [0, 1], Newton above Hodge: True, same endpoints: True, supersingular
              37a1 p= 5: Newton slopes ['0', '1'], Hodge [0, 1], Newton above Hodge: True, same endpoints: True, ordinary
              37a1 p= 7: Newton slopes ['0', '1'], Hodge [0, 1], Newton above Hodge: True, same endpoints: True, ordinary
              37a1 p=13: Newton slopes ['0', '1'], Hodge [0, 1], Newton above Hodge: True, same endpoints: True, ordinary
              37a1 p=17: Newton slopes ['1/2', '1/2'], Hodge [0, 1], Newton above Hodge: True, same endpoints: True, supersingular
              37a1 p=19: Newton slopes ['1/2', '1/2'], Hodge [0, 1], Newton above Hodge: True, same endpoints: True, supersingular
              37a1 p=23: Newton slopes ['0', '1'], Hodge [0, 1], Newton above Hodge: True, same endpoints: True, ordinary
              37a1 p=29: Newton slopes ['0', '1'], Hodge [0, 1], Newton above Hodge: True, same endpoints: True, ordinary
       y^2=x^5+x+1 p= 5: Newton slopes ['1/2', '1/2', '1/2', '1/2'], Hodge [0, 0, 1, 1], Newton above Hodge: True, same endpoints: True, supersingular
       y^2=x^5+x+1 p=11: Newton slopes ['0', '0', '1', '1'], Hodge [0, 0, 1, 1], Newton above Hodge: True, same endpoints: True, ordinary
       y^2=x^5+x+1 p=13: Newton slopes ['0', '0', '1', '1'], Hodge [0, 0, 1, 1], Newton above Hodge: True, same endpoints: True, ordinary
       y^2=x^5-x+1 p= 7: Newton slopes ['0', '1/2', '1/2', '1'], Hodge [0, 0, 1, 1], Newton above Hodge: True, same endpoints: True, mixed
    all checks passed: True
    11a1 at p=11: a_11 = 1 ; v_11(q_Tate) = 5

## ראו גם

- [תורת ארקלוב](%D7%AA%D7%95%D7%A8%D7%AA%20%D7%90%D7%A8%D7%A7%D7%9C%D7%95%D7%91.md)
- [תורת הודג'–ארקלוב](%D7%AA%D7%95%D7%A8%D7%AA%20%D7%94%D7%95%D7%93%D7%92%27%E2%80%93%D7%90%D7%A8%D7%A7%D7%9C%D7%95%D7%91.md)
- [תורת טייכמילר ה-p-אדית](%D7%AA%D7%95%D7%A8%D7%AA%20%D7%98%D7%99%D7%99%D7%9B%D7%9E%D7%99%D7%9C%D7%A8%20%D7%94-p-%D7%90%D7%93%D7%99%D7%AA.md)
- [עקום טייט](%D7%A2%D7%A7%D7%95%D7%9D%20%D7%98%D7%99%D7%99%D7%98.md)

## לקריאה נוספת

- <span dir="ltr">J. Tate, p-Divisible Groups, in: Proceedings of a Conference on Local Fields, Springer, 1967, 158–183.</span>
- <span dir="ltr">G. Faltings, p-adic Hodge theory, Journal of the American Mathematical Society 1 (1988), 255–299.</span>
- <span dir="ltr">G. Faltings, Crystalline cohomology and p-adic Galois representations, in: Algebraic Analysis, Geometry, and Number Theory, Johns Hopkins University Press, 1989, 25–80.</span>
- <span dir="ltr">J.-M. Fontaine, Sur certains types de représentations p-adiques du groupe de Galois d'un corps local; construction d'un anneau de Barsotti–Tate, Annals of Mathematics 115 (1982), 529–577.</span>
- <span dir="ltr">P. Colmez, J.-M. Fontaine, Construction des représentations p-adiques semi-stables, Inventiones Mathematicae 140 (2000), 1–43.</span>
- <span dir="ltr">T. Tsuji, p-adic étale cohomology and crystalline cohomology in the semi-stable reduction case, Inventiones Mathematicae 137 (1999), 233–411.</span>
- <span dir="ltr">O. Brinon, B. Conrad, CMI Summer School notes on p-adic Hodge theory, 2009.</span>

## הערות שוליים



[^1]: בערך האנגלי ההשוואה כתובה עם $`H^*_{\mathrm{dR} }(X/K)`$, שהוא מרחב וקטורי מעל $`K`$ ולא מעל $`K_0`$, וההסבר שבסוגריים מנסה לגשר על כך. בניסוח המקובל, הצד השמאלי הוא $`B_{\mathrm{cris} } \otimes_{K_0} H^*_{\mathrm{cris} }(X_k/W(k))[1/p]`$, כלומר הקוהומולוגיה הקריסטלית של הסיב המיוחד, שהיא מרחב וקטורי מעל $`K_0`$ עם פרובניוס. היא נעשית $`H^*_{\mathrm{dR} }(X/K)`$ אחרי הכפלה טנזורית ב-$`K`$ (איזומורפיזם ברתלו–אוגוס), ושם מוגדר הסינון.


---
**בקורס:** [שיעור 22: פונקציות זטא גאומטריות – ספירת נקודות, מסלולים וגרפים](../course/22-%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%95%D7%AA-%D7%96%D7%98%D7%90-%D7%92%D7%90%D7%95%D7%9E%D7%98%D7%A8%D7%99%D7%95%D7%AA.md) · [שיעור 22: פונקציות זטא גאומטריות: ספירת נקודות, מסלולים וגרפים](../course/22-%D7%A4%D7%95%D7%A0%D7%A7%D7%A6%D7%99%D7%95%D7%AA-%D7%96%D7%98%D7%90-%D7%92%D7%90%D7%95%D7%9E%D7%98%D7%A8%D7%99%D7%95%D7%AA.md)


---
קטגוריות: [גאומטריה אריתמטית](../categories/%D7%92%D7%90%D7%95%D7%9E%D7%98%D7%A8%D7%99%D7%94%20%D7%90%D7%A8%D7%99%D7%AA%D7%9E%D7%98%D7%99%D7%AA.md) · [תורת המספרים](../categories/%D7%AA%D7%95%D7%A8%D7%AA%20%D7%94%D7%9E%D7%A1%D7%A4%D7%A8%D7%99%D7%9D.md)


---
<sub>מבוסס על הערך [P-adic Hodge theory](https://en.wikipedia.org/wiki/P-adic_Hodge_theory) בוויקיפדיה האנגלית ([היסטוריית העריכות ומחברים](https://en.wikipedia.org/w/index.php?title=P-adic_Hodge_theory&action=history)). התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/%D7%AA%D7%95%D7%A8%D7%AA%20%D7%94%D7%95%D7%93%D7%92%27%20%D7%94-p-%D7%90%D7%93%D7%99%D7%AA.wiki)</sub>
