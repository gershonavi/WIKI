# Biotechnology grade 12, lessons 11-16: bioinformatics and recombinant protein production
from matplotlib.patches import Circle as _C12c, Rectangle as _R12c, Wedge as _W12c, Polygon as _Pg12c, FancyArrow as _FA12c


def _mono(ax, x, y, s, size=8, c=INK, ha='left'):
    ax.text(x, y, s, fontsize=size, color=c, ha=ha, va='center', family='DejaVu Sans Mono')


def _helixbit(ax, x, y, w=1.6, h=0.5, c=GOAL, n=3):
    xs = np.linspace(x, x + w, 120)
    ax.plot(xs, y + h / 2 * np.sin(2 * np.pi * n * (xs - x) / w), color=c, lw=2.4)


# ---------- B12-11 databases ----------
@fig('B12-11-a')
def _():
    ax = canvas(5.8, 2.4); _lim(ax, -0.3, 9.8, -1.5, 1.6)
    _bx(ax, 0.1, 0.5, 2.2, 0.8, GIVEN, 'GenBank / ENA\nרצפי DNA', size=8)
    _bx(ax, 2.6, 0.5, 2.2, 0.8, AUX, 'RefSeq\nרצף ייחוס מנופה', size=8)
    _bx(ax, 5.1, 0.5, 2.2, 0.8, PURP, 'UniProt\nרצפי חלבון', size=8)
    _bx(ax, 7.6, 0.5, 2.1, 0.8, KEY, 'PDB\nמבנים תלת-ממדיים', size=8)
    ax.annotate('', (2.55, 0.9), (2.35, 0.9), arrowprops=dict(arrowstyle='-|>', color=GR))
    ax.annotate('', (5.05, 0.9), (4.85, 0.9), arrowprops=dict(arrowstyle='-|>', color=GR))
    ax.annotate('', (7.55, 0.9), (7.35, 0.9), arrowprops=dict(arrowstyle='-|>', color=GR))
    ax.text(4.9, -0.35, 'מה-DNA אל החלבון ואל המבנה: כל מאגר מוסיף שכבת מידע', ha='center', fontsize=8)
    ax.text(4.9, -1.0, 'ב-GenBank כל חוקר מפקיד ואין ניפוי; ב-RefSeq יש רשומה אחת מנופה לכל גן', ha='center', fontsize=8, color=GR)


@fig('B12-11-b')
def _():
    ax = canvas(5.6, 2.2); _lim(ax, -0.3, 9.4, -1.2, 1.2)
    ax.add_patch(_R12c((0.2, -1.0), 9.0, 2.0, fc='#f6f8fa', ec=GR))
    _mono(ax, 0.5, 0.72, '>NM_000518.5 HBB globin mRNA', 8, GOAL)
    for i, s in enumerate(('ACATTTGCTTCTGACACAACTGTGTTCACTAGC', 'AACCTCAAACAGACACCATGGTGCATCTGACTC', 'CTGAGGAGAAGTCTGCCGTTACTGCCCTGTGGG')):
        _mono(ax, 0.5, 0.3 - i * 0.42, s, 8)
    ax.text(9.0, -0.85, 'FASTA', fontsize=8, color=GR, ha='right')


@fig('B12-11-e1')
def _():
    ax = canvas(5.6, 2.2); _lim(ax, -0.3, 9.4, -1.3, 1.3)
    _bx(ax, 0.1, 0.2, 2.5, 0.9, GIVEN, 'חיפוש ב-Entrez:\n"insulin AND human"', size=8)
    ax.annotate('', (3.3, 0.65), (2.7, 0.65), arrowprops=dict(arrowstyle='-|>', color=GR))
    _bx(ax, 3.4, 0.2, 2.6, 0.9, AUX, 'סינון:\nRefSeq, Homo sapiens', size=8)
    ax.annotate('', (6.7, 0.65), (6.1, 0.65), arrowprops=dict(arrowstyle='-|>', color=GR))
    _bx(ax, 6.8, 0.2, 2.4, 0.9, GOAL, 'NM_000207\n(mRNA של INS)', size=8)
    ax.text(4.7, -0.8, 'הקידומת מלמדת על סוג הרשומה: NM_ ל-mRNA, ‏NP_ לחלבון, ‏NC_ לכרומוזום', ha='center', fontsize=8, color=GR)


@fig('B12-11-e2')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.3))
    _hbars(ax, ['PDB (מבנים)', 'UniProt מנופה', 'UniProt כולו', 'GenBank'], [2.3e5, 5.7e5, 2.5e8, 2.5e9],
           [KEY, AUX, PURP, GIVEN], unit='', fmt='{:.0e}')
    ax.set_xscale('log'); ax.set_xlim(1e4, 1e11)
    ax.set_title('סדרי גודל של רשומות במאגרים', fontsize=9)


@fig('B12-11-y1')
def _():
    ax = canvas(5.6, 2.0); _lim(ax, -0.3, 9.4, -1.0, 1.1)
    ax.add_patch(_R12c((0.2, -0.8), 9.0, 1.7, fc='#f6f8fa', ec=GR))
    _mono(ax, 0.5, 0.55, '>seq1 sample', 8, GOAL)
    _mono(ax, 0.5, 0.15, 'ATGGCTCAGTTAGGACTTCGTAAAGCT', 8)
    _mono(ax, 0.5, -0.25, '>seq2 sample', 8, GOAL)
    _mono(ax, 0.5, -0.6, 'ATGGCTCAGTTAGGACTTCGTAAATAA', 8)


@fig('B12-11-y2')
def _():
    ax = canvas(5.4, 2.2); _lim(ax, -0.3, 9.0, -1.1, 1.3)
    for i, (t, s, c) in enumerate((('GenBank', 'מפקידים: כל חוקר\nאותו גן: רשומות רבות\nכולל שגיאות', GIVEN), ('RefSeq', 'מנופה בידי NCBI\nרשומה אחת לגן\nייחוס אמין', AUX))):
        _bx(ax, i * 4.7, 0, 4.2, 1.1, c, s, size=8)
        ax.text(i * 4.7 + 2.1, 1.2, t, ha='center', fontsize=9, color=c)


@fig('B12-11-y3')
def _():
    ax = canvas(5.4, 1.8); _lim(ax, -0.3, 9.0, -0.8, 1.1)
    _flow(ax, ['שאלה\nביולוגית', 'מאגר\nמתאים', 'הורדת\nFASTA', 'ניתוח\n(BLAST וכו׳)'], w=2.0, gap=0.5, size=8,
          cols=[GR, GIVEN, AUX, GOAL])


# ---------- B12-12 sequence to structure ----------
@fig('B12-12-a')
def _():
    ax = canvas(5.8, 2.2); _lim(ax, -0.3, 9.6, -1.2, 1.3)
    ax.add_patch(_R12c((0.2, 0.25), 9.0, 0.45, fc='#d0d7de', ec=GR))
    ax.add_patch(_R12c((1.6, 0.25), 4.2, 0.45, fc=AUX, alpha=0.7, ec='none'))
    ax.text(3.7, 0.475, 'ORF: ממתחיל ועד עצירה', ha='center', va='center', fontsize=8)
    ax.text(1.6, 0.95, 'ATG', ha='center', fontsize=8, color=AUX)
    ax.text(5.8, 0.95, 'TAA', ha='center', fontsize=8, color=GOAL)
    for i, y in enumerate((-0.25, -0.6, -0.95)):
        ax.plot([0.2, 9.2], [y, y], color='#eaeef2', lw=6)
        ax.text(0.0, y, f'{i + 1}', fontsize=7, color=GR, ha='right', va='center')
    ax.add_patch(_R12c((1.6, -0.37), 4.2, 0.24, fc=AUX, alpha=0.7, ec='none'))
    ax.text(9.3, -0.6, 'שלוש מסגרות קריאה בכל כיוון', fontsize=7, color=GR, ha='right', va='center')


@fig('B12-12-b')
def _():
    ax = canvas(5.6, 2.2); _lim(ax, -0.3, 9.4, -1.2, 1.3)
    ax.add_patch(_R12c((0.3, 0.1), 8.8, 0.5, fc='#eaeef2', ec=GR))
    for x0, w, c, lab in ((1.2, 1.3, GOAL, 'אתר קשירה\nל-ATP'), (4.0, 1.0, KEY, 'אתר פעיל'), (6.6, 1.5, PURP, 'מוטיב\nמעבר קרום')):
        ax.add_patch(_R12c((x0, 0.1), w, 0.5, fc=c, alpha=0.6, ec='none'))
        ax.text(x0 + w / 2, -0.35, lab, ha='center', fontsize=8, color=c)
    ax.text(4.7, 0.95, 'מוטיבים: קטעים קצרים ושמורים עם תפקיד ידוע', ha='center', fontsize=8)


@fig('B12-12-e1')
def _():
    ax = canvas(5.8, 2.4); _lim(ax, -0.3, 9.6, -1.5, 1.4)
    _mono(ax, 0.3, 0.95, '5\'-ATG GCT CAG TTA GGA CTT CGT AAA GCT TGA-3\'', 8, AUX)
    ax.text(9.3, 0.95, 'מסגרת 1 ✓', fontsize=8, color=AUX, ha='right', va='center')
    _mono(ax, 0.3, 0.25, '   TGG CTC AGT TAG ...', 8, GR)
    ax.text(9.3, 0.25, 'מסגרת 2: עצירה מוקדמת', fontsize=8, color=GR, ha='right', va='center')
    _mono(ax, 0.3, -0.45, '    GGC TCA GTT AGG ...', 8, GR)
    ax.text(9.3, -0.45, 'מסגרת 3: אין ATG מתאים', fontsize=8, color=GR, ha='right', va='center')
    ax.text(4.8, -1.15, 'ORF אמיתי: מתחיל ב-ATG, מסתיים בקודון עצירה, ובלי עצירה באמצע', ha='center', fontsize=8, color=GOAL)


@fig('B12-12-e2')
def _():
    ax = canvas(5.0, 2.6); _lim(ax, -0.4, 6.4, -1.4, 1.5)
    _helixbit(ax, 0.4, 0.6, 1.8, 0.55, GOAL, 3)
    ax.text(1.3, -0.1, 'סליל אלפא', ha='center', fontsize=8, color=GOAL)
    for i, dx in enumerate((3.1, 3.5, 3.9)):
        ax.add_patch(_FA12c(dx, -0.1, 0, 1.15, width=0.1, head_width=0.26, head_length=0.22, fc=GIVEN, ec='none'))
    ax.text(3.5, -0.5, 'פיסה בטא', ha='center', fontsize=8, color=GIVEN)
    ax.text(5.5, 0.6, 'ממבנה\nמשני למבנה\nשלישוני', ha='center', va='center', fontsize=8, color=GR)
    ax.text(3.0, -1.1, 'את המבנה אפשר לראות ב-PDB, או לנבא (AlphaFold)', ha='center', fontsize=8)


@fig('B12-12-y1')
def _():
    ax = canvas(5.6, 2.0); _lim(ax, -0.3, 9.4, -1.0, 1.1)
    s1 = 'ATGAAACGCATTGCACTGGCACTCTTACCGTTACTG'
    s2 = 'CCGGCATGGCCTGATAAGCCTGGCAATGCACCTTGA'
    _mono(ax, 0.3, 0.6, s1, 8)
    _mono(ax, 0.3, 0.25, '^^^' + ' ' * (len(s1) - 3), 8, AUX)
    ax.text(9.2, 0.42, 'ATG פותח', fontsize=8, color=AUX, ha='right', va='center')
    _mono(ax, 0.3, -0.3, s2, 8)
    _mono(ax, 0.3, -0.65, ' ' * (len(s2) - 3) + '^^^', 8, GOAL)
    ax.text(9.2, -0.48, 'TGA סוגר', fontsize=8, color=GOAL, ha='right', va='center')


@fig('B12-12-y2')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.4))
    x = np.arange(1, 7)
    ax.bar(x, [95, 92, 40, 88, 35, 91], color=[AUX, AUX, GR, AUX, GR, AUX], alpha=0.8)
    ax.set_xticks(x); ax.set_xticklabels(['A1', 'A2', 'B1', 'A3', 'B2', 'A4'], fontsize=8)
    ax.set_ylabel('% זהות לאזור', fontsize=8); ax.tick_params(labelsize=8)
    ax.axhline(70, color=GOAL, ls='--'); ax.text(0.7, 73, 'אזורים שמורים = כנראה חשובים לתפקוד', fontsize=7, color=GOAL)
    for s in ('top', 'right'):
        ax.spines[s].set_visible(False)


@fig('B12-12-y3')
def _():
    ax = canvas(5.4, 2.2); _lim(ax, -0.3, 9.0, -1.1, 1.3)
    for i, (t, s, c) in enumerate((('ניסיוני', 'קריסטלוגרפיה,\nNMR, ‏cryo-EM\n⟵ PDB', KEY), ('חישובי', 'ניבוי מרצף\n(AlphaFold)\nמהיר וזול', PURP))):
        _bx(ax, i * 4.7, 0, 4.2, 1.1, c, s, size=8)
        ax.text(i * 4.7 + 2.1, 1.2, t, ha='center', fontsize=9, color=c)


# ---------- B12-13 BLAST and alignment ----------
@fig('B12-13-a')
def _():
    ax = canvas(5.8, 2.2); _lim(ax, -0.3, 9.6, -1.2, 1.2)
    q = 'ACGTTGCAATGCCTAGG'
    s = 'ACGTTGCTATGCCAAGG'
    _mono(ax, 0.4, 0.6, 'Query  ' + ' '.join(q), 8)
    mid = ''.join('|' if a == b else ' ' for a, b in zip(q, s))
    _mono(ax, 0.4, 0.15, '       ' + ' '.join(mid), 8, GR)
    _mono(ax, 0.4, -0.3, 'Sbjct  ' + ' '.join(s), 8)
    ax.text(4.8, -0.95, 'יישור: 15 התאמות מתוך 17 ⟵ 88% זהות', ha='center', fontsize=8, color=GOAL)


@fig('B12-13-b')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.4))
    ident = np.array([98, 92, 76, 55, 38, 30])
    E = np.array([1e-120, 1e-80, 1e-40, 1e-12, 0.004, 2.5])
    ax.semilogy(ident, E, 'o-', color=GIVEN)
    ax.axhline(1e-5, color=GOAL, ls='--'); ax.text(32, 3e-5, 'סף מקובל: E < 10⁻⁵', fontsize=8, color=GOAL)
    _axstyle(ax, '% זהות', 'ערך E (לוגריתמי)')
    ax.invert_xaxis()


@fig('B12-13-e1')
def _():
    ax = canvas(5.6, 2.4); _lim(ax, -0.3, 9.4, -1.4, 1.4)
    for i, (t, s, c) in enumerate((('blastn', 'שאילתת DNA\nמול מאגר DNA', GIVEN), ('blastp', 'שאילתת חלבון\nמול מאגר חלבונים', PURP), ('blastx', 'DNA מתורגם\nמול חלבונים', KEY))):
        _bx(ax, i * 3.15, 0, 2.85, 1.0, c, s, size=8)
        ax.text(i * 3.15 + 1.42, 1.2, t, ha='center', fontsize=9, color=c)
    ax.text(4.7, -0.85, 'ברמת החלבון הדמיון נשמר רחוק יותר באבולוציה מאשר ברמת ה-DNA', ha='center', fontsize=8, color=GR)


@fig('B12-13-e2')
def _():
    ax = canvas(5.8, 2.4); _lim(ax, -0.3, 9.6, -1.5, 1.3)
    seqs = [('אדם', 'MVHLTPEEKSAVTALWGKV'), ('שימפנזה', 'MVHLTPEEKSAVTALWGKV'),
            ('עכבר', 'MVHLTDAEKAAVSGLWGKV'), ('תרנגולת', 'MVHWTAEEKQLITGLWGKV')]
    for i, (n, s_) in enumerate(seqs):
        y = 0.9 - i * 0.42
        ax.text(0.2, y, n, fontsize=8, va='center')
        _mono(ax, 2.1, y, s_, 8)
    cons = ''.join('*' if all(x[1][k] == seqs[0][1][k] for x in seqs) else ' ' for k in range(len(seqs[0][1])))
    _mono(ax, 2.1, -0.85, cons, 8, AUX)
    ax.text(0.2, -0.85, 'שמור', fontsize=8, color=AUX, va='center')
    ax.text(4.9, -1.3, 'כוכבית: עמודה זהה בכל ארבעת המינים', ha='center', fontsize=8, color=AUX)


@fig('B12-13-y1')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.4))
    names = ['חלבון לא מאופיין\nמחיידק X', 'DNA ליגאז\nמחיידק Y', 'חלבון אקראי']
    e = [1e-95, 1e-60, 0.8]
    ax.barh(names, [-np.log10(v) for v in e], color=[AUX, GIVEN, GR], alpha=0.8)
    ax.set_xlabel('log₁₀(E)−', fontsize=8); ax.tick_params(labelsize=7)
    for s in ('top', 'right'):
        ax.spines[s].set_visible(False)


@fig('B12-13-y2')
def _():
    ax = canvas(5.6, 2.2); _lim(ax, -0.3, 9.4, -1.2, 1.2)
    _mono(ax, 0.4, 0.55, 'Query  A C G T - - T G C A', 8)
    _mono(ax, 0.4, 0.1, '       | | | |     | | | |', 8, GR)
    _mono(ax, 0.4, -0.35, 'Sbjct  A C G T A A T G C A', 8)
    ax.text(4.8, -0.95, 'מקף = חסר (gap): נוסף כדי ליישר; מחיר בציון', ha='center', fontsize=8, color=GOAL)


@fig('B12-13-y3')
def _():
    ax = canvas(5.4, 1.8); _lim(ax, -0.3, 9.0, -0.8, 1.1)
    _flow(ax, ['רצף\nלא מוכר', 'BLAST\nמול המאגר', 'הפגיעה\nהטובה ביותר', 'השערה\nעל התפקיד'], w=2.0, gap=0.5, size=8,
          cols=[GR, GIVEN, AUX, GOAL])


# ---------- B12-14 primers and case studies ----------
@fig('B12-14-a')
def _():
    ax = canvas(5.8, 2.4); _lim(ax, -0.3, 9.6, -1.4, 1.4)
    ax.plot([0.5, 9.1], [0.55, 0.55], color=GR, lw=2.5)
    ax.plot([0.5, 9.1], [-0.25, -0.25], color=GR, lw=2.5)
    ax.add_patch(_FA12c(1.2, 0.55, 1.3, 0, width=0.12, head_width=0.3, head_length=0.3, fc=GIVEN, ec='none'))
    ax.add_patch(_FA12c(8.3, -0.25, -1.3, 0, width=0.12, head_width=0.3, head_length=0.3, fc=GOAL, ec='none'))
    ax.text(1.9, 0.95, 'פריימר קדמי', ha='center', fontsize=8, color=GIVEN)
    ax.text(7.6, -0.7, 'פריימר הפוך', ha='center', fontsize=8, color=GOAL)
    ax.annotate('', (8.3, 1.15), (1.2, 1.15), arrowprops=dict(arrowstyle='<->', color=KEY))
    ax.text(4.75, 1.3, 'התוצר (אמפליקון)', ha='center', fontsize=8, color=KEY)
    ax.text(4.75, -1.15, 'הפריימרים מגדירים את גבולות הקטע שיוגבר', ha='center', fontsize=8)


@fig('B12-14-b')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.4))
    gc = np.arange(20, 85, 5)
    tm = 64.9 + 0.41 * gc - 500 / 20
    ax.plot(gc, tm, color=GIVEN, lw=2)
    ax.axhspan(55, 65, color=AUX, alpha=0.12)
    ax.text(22, 66, 'טווח רצוי: 55–65°C', fontsize=8, color=AUX)
    _axstyle(ax, '% GC בפריימר (באורך 20)', 'Tm (°C)')


@fig('B12-14-e1')
def _():
    ax = canvas(5.8, 2.2); _lim(ax, -0.3, 9.6, -1.3, 1.2)
    _mono(ax, 0.4, 0.55, "5'-ATGGCTCAGTTAGGACTTCG-3'", 8, GIVEN)
    ax.text(9.3, 0.55, 'קדמי: 20 בסיסים, 50% GC', fontsize=8, color=GIVEN, ha='right', va='center')
    _mono(ax, 0.4, -0.15, "5'-CGAAGTCCTAACTGAGCCAT-3'", 8, GOAL)
    ax.text(9.3, -0.15, 'הפוך: משלים הפוך לקצה השני', fontsize=8, color=GOAL, ha='right', va='center')
    ax.text(4.8, -0.95, 'הפריימר ההפוך נכתב תמיד בכיוון 5׳⟵3׳ של הגדיל שלו', ha='center', fontsize=8, color=GR)


@fig('B12-14-e2')
def _():
    ax = canvas(5.6, 2.4); _lim(ax, -0.3, 9.4, -1.5, 1.3)
    ax.plot([0.5, 9.0], [0.5, 0.5], color=GR, lw=2.5)
    for x0, w, c, lab in ((1.0, 1.6, AUX, 'E'), (2.6, 1.3, '#d0d7de', 'I'), (3.9, 1.5, AUX, 'E'), (5.4, 1.4, '#d0d7de', 'I'), (6.8, 1.7, AUX, 'E')):
        ax.add_patch(_R12c((x0, 0.3), w, 0.4, fc=c, alpha=0.75, ec='white'))
    ax.add_patch(_FA12c(4.3, 0.95, 0.7, 0, width=0.1, head_width=0.26, head_length=0.22, fc=GIVEN, ec='none'))
    ax.add_patch(_FA12c(7.9, -0.05, -0.7, 0, width=0.1, head_width=0.26, head_length=0.22, fc=GOAL, ec='none'))
    ax.text(4.75, -0.75, 'פריימרים על גבול אקסונים: מגבירים רק cDNA, ולא DNA גנומי', ha='center', fontsize=8, color=GOAL)
    ax.text(4.75, -1.25, 'כך מוודאים שהתוצר מגיע מ-RNA ולא מזיהום DNA', ha='center', fontsize=8, color=GR)


@fig('B12-14-y1')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.4))
    ax.bar(['Tm קדמי', 'Tm הפוך'], [62, 54], color=[GIVEN, GOAL], alpha=0.8)
    ax.axhspan(55, 65, color=AUX, alpha=0.12)
    ax.set_ylabel('Tm (°C)', fontsize=8); ax.set_ylim(45, 70); ax.tick_params(labelsize=8)
    ax.text(0.5, 67, 'הפרש של 8°C: גדול מדי', ha='center', fontsize=8, color=GOAL)
    for s in ('top', 'right'):
        ax.spines[s].set_visible(False)


@fig('B12-14-y2')
def _():
    ax = canvas(5.6, 2.2); _lim(ax, -0.3, 9.4, -1.2, 1.2)
    _mono(ax, 0.4, 0.55, "5'-GCGCTAGCCGGATCGCCGCG-3'", 8, GOAL)
    _mono(ax, 0.4, 0.05, "3'-GCGCCGCTAGGCCGATCGCG-5'", 8, GOAL)
    for k in range(20):
        ax.plot([0.95 + k * 0.385, 0.95 + k * 0.385], [0.2, 0.42], color=KEY, lw=0.9)
    ax.text(4.8, -0.65, 'שני פריימרים שמזווגים זה לזה: דימר, שמבזבז מגיבים', ha='center', fontsize=8, color=GOAL)


@fig('B12-14-y3')
def _():
    ax = canvas(5.6, 2.0); _lim(ax, -0.3, 9.4, -1.0, 1.2)
    _flow(ax, ['רצף הגן\nמ-RefSeq', 'Primer3:\nTm, ‏GC, אורך', 'BLAST\nלבדיקת ייחודיות', 'הזמנה\nוניסוי'], w=2.0, gap=0.5, size=8,
          cols=[GIVEN, PURP, AUX, GOAL])


# ---------- B12-15 recombinant proteins ----------
@fig('B12-15-a')
def _():
    ax = canvas(5.8, 2.0); _lim(ax, -0.3, 9.8, -1.0, 1.3)
    _flow(ax, ['בחירת\nהגן', 'נשא עם\nפרומוטור חזק', 'החדרה\nלמארח', 'גידול\nוהשראה', 'קציר\nוטיהור'],
          w=1.55, gap=0.45, size=8, cols=[GIVEN, PURP, AUX, KEY, GOAL])


@fig('B12-15-b')
def _():
    ax = canvas(5.8, 2.6); _lim(ax, -0.3, 9.6, -1.6, 1.5)
    rows = [('חיידק (E. coli)', 'מהיר וזול', 'בלי גליקוזילציה', GIVEN),
            ('שמר', 'מהיר, גליקוזילציה', 'שונה מהאנושית', AUX),
            ('תאי יונקים (CHO)', 'כמו בגוף', 'איטי ויקר מאוד', KEY),
            ('צמחים / חלב', 'זול בקנה מידה', 'רגולציה מורכבת', PURP)]
    for i, (n, pro, con, c) in enumerate(rows):
        y = 1.0 - i * 0.65
        _bx(ax, 0.2, y - 0.25, 2.8, 0.5, c, n, size=8)
        ax.text(3.3, y, '✓ ' + pro, fontsize=8, color=AUX, va='center')
        ax.text(6.4, y, '✗ ' + con, fontsize=8, color=GOAL, va='center')


@fig('B12-15-e1')
def _():
    ax = canvas(5.8, 2.4); _lim(ax, -0.3, 9.6, -1.5, 1.3)
    ax.plot([0.6, 4.0], [0.65, 0.65], color=GIVEN, lw=3)
    ax.plot([5.4, 8.8], [0.65, 0.65], color=GOAL, lw=3)
    ax.text(2.3, 1.0, 'שרשרת A (21 ח״א)', ha='center', fontsize=8, color=GIVEN)
    ax.text(7.1, 1.0, 'שרשרת B (30 ח״א)', ha='center', fontsize=8, color=GOAL)
    ax.annotate('', (5.3, 0.1), (4.1, 0.1), arrowprops=dict(arrowstyle='<->', color=KEY))
    ax.text(4.7, -0.25, 'קשרים דו-גופריתיים', ha='center', fontsize=8, color=KEY)
    ax.text(4.7, -1.0, 'בעבר: ייצור נפרד של כל שרשרת וחיבור; היום: פרו-אינסולין אחד', ha='center', fontsize=8)


@fig('B12-15-e2')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.4))
    ax.bar(['חיידק', 'שמר', 'CHO'], [1, 1, 1], color=[GIVEN, AUX, KEY], alpha=0.2)
    ax.set_yticks([]); ax.tick_params(labelsize=8)
    for i, (a, b) in enumerate((('זמן דור 20 דק׳', 'בלי גליקוזילציה'), ('זמן דור 90 דק׳', 'סוכרים שונים'), ('זמן דור 24 ש׳', 'זהה לאנושי'))):
        ax.text(i, 0.72, a, ha='center', fontsize=8)
        ax.text(i, 0.3, b, ha='center', fontsize=8, color=GOAL)
    for s in ('top', 'right', 'left'):
        ax.spines[s].set_visible(False)


@fig('B12-15-y1')
def _():
    ax = canvas(5.6, 2.2); _lim(ax, -0.3, 9.4, -1.2, 1.3)
    ax.add_patch(_R12c((0.4, 0.2), 2.2, 0.8, fc=GIVEN, alpha=0.2, ec=GIVEN))
    ax.text(1.5, 0.6, 'גוף הכללה\n(חלבון מקופל שגוי)', ha='center', va='center', fontsize=8)
    ax.annotate('', (3.5, 0.6), (2.8, 0.6), arrowprops=dict(arrowstyle='-|>', color=GR))
    _bx(ax, 3.6, 0.2, 2.3, 0.8, KEY, 'פירוק\n(אוריאה)', size=8)
    ax.annotate('', (6.5, 0.6), (6.0, 0.6), arrowprops=dict(arrowstyle='-|>', color=GR))
    _bx(ax, 6.6, 0.2, 2.6, 0.8, AUX, 'קיפול מחדש\nומיהול איטי', size=8)
    ax.text(4.8, -0.8, 'הפתרון עולה בתשואה: חלק מהחלבון לא מתקפל נכון', ha='center', fontsize=8, color=GR)


@fig('B12-15-y2')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.4))
    t = np.linspace(0, 14, 200)
    ax.plot(t, 100 / (1 + np.exp(-(t - 5) / 1.2)), color=GIVEN, lw=2, label='ביומסה')
    ind = 6
    ax.plot(t, np.where(t < ind, 0, 100 * (1 - np.exp(-(t - ind) / 2.2))), color=GOAL, lw=2, label='חלבון מטרה')
    ax.axvline(ind, color=KEY, ls=':'); ax.text(ind + 0.2, 20, 'השראה (IPTG)', fontsize=8, color=KEY, rotation=90)
    ax.legend(fontsize=8, frameon=False, loc='upper left'); _axstyle(ax, 'שעות', '% מהמקסימום')


@fig('B12-15-y3')
def _():
    ax = canvas(5.4, 2.2); _lim(ax, -0.3, 9.0, -1.1, 1.3)
    for i, (t, s, c) in enumerate((('בטיחות', 'בלי נגיפים\nאנושיים', AUX), ('אספקה', 'כמות בלתי\nמוגבלת', GIVEN), ('זהות', 'רצף אנושי\nמדויק', KEY))):
        _bx(ax, i * 3.0, 0, 2.7, 1.0, c, s, size=8)
        ax.text(i * 3.0 + 1.35, 1.2, t, ha='center', fontsize=9, color=c)


# ---------- B12-16 production and purification ----------
@fig('B12-16-a')
def _():
    ax = canvas(5.8, 2.0); _lim(ax, -0.3, 9.8, -1.0, 1.3)
    _flow(ax, ['קציר\n(צנטריפוגה)', 'פירוק תאים\n/ איסוף מצע', 'טיהור גס\n(שיקוע)', 'כרומטוגרפיה', 'ניסוח\nואריזה'],
          w=1.55, gap=0.45, size=8, cols=[GIVEN, AUX, KEY, PURP, GOAL])


@fig('B12-16-b')
def _():
    ax = canvas(5.8, 2.6); _lim(ax, -0.3, 9.6, -1.6, 1.5)
    for i, (t, s, c) in enumerate((('זיקה', 'תג His + עמודת ניקל\nסגולי מאוד', AUX), ('מחליפי יונים', 'לפי מטען\nמופרד ב-pH / מלח', GIVEN), ('סינון ג׳ל', 'לפי גודל\nהגדול יוצא ראשון', KEY))):
        _bx(ax, i * 3.15, 0.1, 2.85, 1.1, c, s, size=8)
        ax.text(i * 3.15 + 1.42, 1.3, t, ha='center', fontsize=9, color=c)
    ax.text(4.7, -0.85, 'בתהליך תעשייתי משלבים כמה עמודות בזו אחר זו', ha='center', fontsize=8, color=GR)


@fig('B12-16-e1')
def _():
    f, (a1, a2) = plt.subplots(1, 2, figsize=(5.6, 2.4))
    steps = ['תמצית', 'שיקוע', 'יונים', 'זיקה']
    tot = [1000, 620, 310, 140]
    act = [5000, 4400, 3800, 3300]
    a1.plot(steps, [a / t for a, t in zip(act, tot)], 'o-', color=AUX)
    _axstyle(a1, '', 'פעילות סגולית (U/mg)'); a1.tick_params(labelsize=7)
    a2.plot(steps, [100 * a / act[0] for a in act], 'o-', color=GOAL)
    _axstyle(a2, '', '% תשואה'); a2.set_ylim(0, 105); a2.tick_params(labelsize=7)


@fig('B12-16-e2')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.4))
    v = np.linspace(0, 30, 300)
    ax.plot(v, 90 * np.exp(-((v - 8) / 1.6) ** 2) + 25 * np.exp(-((v - 12) / 2.2) ** 2) + 70 * np.exp(-((v - 21) / 1.4) ** 2), color=PURP, lw=2)
    ax.axvspan(19.5, 22.5, color=AUX, alpha=0.12)
    ax.text(21, 80, 'החלבון שלנו', ha='center', fontsize=8, color=AUX)
    _axstyle(ax, 'נפח האלוציה (mL)', 'בליעה ב-280 nm')


@fig('B12-16-y1')
def _():
    f, ax = plt.subplots(figsize=(4.6, 2.4))
    ax.bar(['תמצית גולמית', 'אחרי שיקוע', 'אחרי יונים', 'אחרי זיקה'], [5, 7.1, 12.3, 23.6], color=AUX, alpha=0.8)
    ax.set_ylabel('פעילות סגולית (U/mg)', fontsize=8); ax.tick_params(labelsize=7)
    ax.text(3, 24.6, 'טיהור פי 4.7', ha='center', fontsize=8, color=GOAL)
    for s in ('top', 'right'):
        ax.spines[s].set_visible(False)


@fig('B12-16-y2')
def _():
    ax = canvas(5.4, 2.4); _lim(ax, -0.4, 6.6, -1.4, 1.5)
    ax.add_patch(_R12c((0.5, -1.0), 1.4, 2.2, fc='#eef3f8', ec=GR))
    rng = np.random.default_rng(12)
    for _ in range(26):
        ax.add_patch(_C12c((0.6 + rng.random() * 1.2, -0.9 + rng.random() * 2.0), 0.07, fc=GR, alpha=0.6, ec='none'))
    for _ in range(6):
        ax.add_patch(_C12c((0.6 + rng.random() * 1.2, -0.9 + rng.random() * 2.0), 0.1, fc=AUX, ec='none'))
    ax.text(1.2, -1.25, 'תערובת', ha='center', fontsize=8)
    ax.annotate('', (3.0, 0.1), (2.1, 0.1), arrowprops=dict(arrowstyle='-|>', color=GR))
    ax.add_patch(_R12c((3.2, -1.0), 1.4, 2.2, fc='#fff3b0', ec=KEY))
    for y in (-0.5, 0.0, 0.5):
        ax.add_patch(_C12c((3.9, y), 0.1, fc=AUX, ec='none'))
        ax.plot([3.75, 3.9], [y, y], color=KEY, lw=1.4)
    ax.text(3.9, -1.25, 'עמודת ניקל', ha='center', fontsize=8, color=KEY)
    ax.text(5.6, 0.1, 'תג His נקשר;\nהשאר נשטף', ha='center', va='center', fontsize=8, color=AUX)


@fig('B12-16-y3')
def _():
    f, ax = plt.subplots(figsize=(4.8, 2.4))
    ax.plot(['בדידה', 'מוזנת', 'רציפה'], [1.0, 4.5, 6.2], 'o-', color=GIVEN)
    _axstyle(ax, '', 'תשואה יחסית (g/L)'); ax.tick_params(labelsize=8)
