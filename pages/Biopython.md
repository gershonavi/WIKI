# Biopython

**Biopython** היא ספריית קוד פתוח ב[פייתון](https://he.wikipedia.org/wiki/%D7%A4%D7%99%D7%99%D7%AA%D7%95%D7%9F) לעבודה עם נתונים ביולוגיים. היא אוסף של כלים לקריאת פורמטים, לעיבוד רצפים, לגישה למאגרים ולניתוח מבנים, והיא אחת הספריות הנפוצות בביואינפורמטיקה מעשית.[^1]

## המודולים העיקריים

- **Bio.Seq** ו-**Bio.SeqRecord**: אובייקט רצף ואובייקט רצף עם מטא-נתונים (מזהה, תיאור, תכונות). פעולות: משלים הפוך, [תרגום](https://he.wikipedia.org/wiki/%D7%AA%D7%A8%D7%92%D7%95%D7%9D_%28%D7%91%D7%99%D7%95%D7%9C%D7%95%D7%92%D7%99%D7%94%29), [שעתוק](https://he.wikipedia.org/wiki/%D7%A9%D7%A2%D7%AA%D7%95%D7%A7_%28%D7%91%D7%99%D7%95%D7%9C%D7%95%D7%92%D7%99%D7%94%29), חישוב GC.
- **Bio.SeqIO**: קריאה וכתיבה של עשרות פורמטים — [FASTA](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A8%D7%9E%D7%98_FASTA), [FASTQ](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A8%D7%9E%D7%98_FASTQ), [GenBank](https://he.wikipedia.org/wiki/GenBank), EMBL, Swiss-Prot — בממשק אחד. זהו המודול הנפוץ ביותר, ובו שתי פונקציות עיקריות: parse לקובץ מרובה רשומות (מחזירה איטרטור, ולכן חסכונית בזיכרון) ו-read לקובץ בן רשומה אחת.
- **Bio.AlignIO** ו-**Bio.Align**: קריאת [יישורים](%D7%99%D7%99%D7%A9%D7%95%D7%A8%20%D7%A8%D7%A6%D7%A4%D7%99%D7%9D%20%D7%9E%D7%A8%D7%95%D7%91%D7%94.md), ומודול PairwiseAligner שמיישם [אלגוריתם ניידלמן-וונש](%D7%90%D7%9C%D7%92%D7%95%D7%A8%D7%99%D7%AA%D7%9D%20%D7%A0%D7%99%D7%99%D7%93%D7%9C%D7%9E%D7%9F-%D7%95%D7%95%D7%A0%D7%A9.md) ו[סמית-ווטרמן](%D7%90%D7%9C%D7%92%D7%95%D7%A8%D7%99%D7%AA%D7%9D%20%D7%A1%D7%9E%D7%99%D7%AA-%D7%95%D7%95%D7%98%D7%A8%D7%9E%D7%9F.md) עם [מטריצות](%D7%9E%D7%98%D7%A8%D7%99%D7%A6%D7%AA%20%D7%94%D7%97%D7%9C%D7%A4%D7%94.md) ו[קנסות](%D7%A7%D7%A0%D7%A1%20%D7%97%D7%A1%D7%A8.md) מלאים.
- **Bio.Entrez**: גישה למאגרי NCBI ב-API — חיפוש והורדה של רצפים ושל תקצירים. מחייב לציין כתובת דואר ולעמוד במגבלת הקצב.
- **Bio.PDB**: קריאת מבנים מ[בנק מידע החלבונים](https://he.wikipedia.org/wiki/%D7%91%D7%A0%D7%A7_%D7%9E%D7%99%D7%93%D7%A2_%D7%94%D7%97%D7%9C%D7%91%D7%95%D7%A0%D7%99%D7%9D), חישוב מרחקים וזוויות, [RMSD](RMSD.md) והצבה.
- **Bio.Phylo**: קריאה, ציור ועיבוד של [עצים](https://he.wikipedia.org/wiki/%D7%A2%D7%A5_%D7%A4%D7%99%D7%9C%D7%95%D7%92%D7%A0%D7%98%D7%99) בפורמטים Newick ו-Nexus.
- **Bio.motifs**: [מטריצת משקלים](%D7%9E%D7%98%D7%A8%D7%99%D7%A6%D7%AA%20%D7%9E%D7%A9%D7%A7%D7%9C%D7%99%D7%9D.md), [לוגו רצף](https://he.wikipedia.org/wiki/%D7%9C%D7%95%D7%92%D7%95_%D7%A8%D7%A6%D7%A3) וסריקה.
- **Bio.Restriction**, **Bio.SeqUtils**, **Bio.Blast** (פענוח פלט XML של [BLAST](BLAST.md)) ועוד.

## מה מתאים לה

Biopython היא כלי **דבק** ועיבוד מטא-נתונים: המרת פורמטים, סינון רצפים לפי קריטריון, חילוץ אזורים מאנוטציה, בניית צינורות שמריצים כלים חיצוניים ומעבדים את פלטם. היא נוחה במיוחד בעבודה עם קובצי GenBank, שבהם המטא-נתונים מורכבים.

## מה פחות מתאים לה

לעיבוד כבד של מיליוני קריאות היא איטית, מפני שהיא בפייתון טהור ברובה. שם מקובל להשתמש בכלים מקומפלים (samtools, seqkit) או בספריות מהירות (pysam לקובצי [BAM](%D7%A4%D7%95%D7%A8%D7%9E%D7%98%20SAM.md), pyfastx), ובניתוח מספרי להשתמש ב-NumPy, ב-pandas וב-scikit-learn. אקוסיסטם רחב יותר כולל את scanpy לתא בודד ו-Biotite כאלטרנטיבה מודרנית.

## ראו גם

- [פורמט FASTA](https://he.wikipedia.org/wiki/%D7%A4%D7%95%D7%A8%D7%9E%D7%98_FASTA)
- [GenBank](https://he.wikipedia.org/wiki/GenBank)
- [זרימת עבודה מדעית](%D7%96%D7%A8%D7%99%D7%9E%D7%AA%20%D7%A2%D7%91%D7%95%D7%93%D7%94%20%D7%9E%D7%93%D7%A2%D7%99%D7%AA.md)

## הערות שוליים



[^1]: Cock, P. J. A. et al., Biopython: freely available Python tools for computational molecular biology and bioinformatics, *Bioinformatics*, 25, 1422–1423, 2009, [<doi:10.1093/bioinformatics/btp163>](https://doi.org/10.1093/bioinformatics/btp163).


---
**בקורס:** [ביואינפורמטיקה, יחידה 4: תכנות מדעי וכלי עבודה](../course/I04-%D7%9B%D7%9C%D7%99%D7%9D.md)


---
קטגוריות: [ביואינפורמטיקה](../categories/%D7%91%D7%99%D7%95%D7%90%D7%99%D7%A0%D7%A4%D7%95%D7%A8%D7%9E%D7%98%D7%99%D7%A7%D7%94.md) · [כלי תוכנה](../categories/%D7%9B%D7%9C%D7%99%20%D7%AA%D7%95%D7%9B%D7%A0%D7%94.md)


---
<sub>התוכן מופץ ברישיון [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/): מותר להעתיק ולשנות, גם בחזרה לוויקיפדיה, בתנאי שמציינים את המקורות — הערך האנגלי ו-WIKI — gershonavi ([פרטים](../LICENSE-CONTENT.md)). [קוד הוויקי של הדף](../wiki/Biopython.wiki)</sub>
