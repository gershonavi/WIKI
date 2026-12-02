# Figures for the solved examples, plane geometry (Gxx-eN)


def _note(ax, p, s, c=INK, size=10):
    ax.plot([p[0]], [p[1]], alpha=0)
    lab(ax, p, s, c=c, size=size)


def _gtri(ax, A, B, C, names='ABC', offs=((-8, -6), (8, -6), (0, 9))):
    poly(ax, (A, B, C))
    pts(ax, **{n: (p, o) for n, p, o in zip(names, (A, B, C), offs)})


@fig('G01-e1')
def _():
    ax = canvas(4.0, 1.0)
    A, B = P(0, 0), P(4, 0); M = (A + B) / 2
    seg(ax, A, B, c=GIVEN, lw=2)
    ticks(ax, A, M, 1, c=GOAL); ticks(ax, M, B, 1, c=GOAL)
    dot(ax, M, c=GOAL)
    lab(ax, (A + M) / 2, 'd/2', (0, -12), c=GOAL, size=10); lab(ax, (M + B) / 2, 'd/2', (0, -12), c=GOAL, size=10)
    pts(ax, A=(A, (0, 9)), M=(M, (0, 9)), B=(B, (0, 9)))


@fig('G01-e2')
def _():
    ax = canvas(3.2, 2.4)
    O = P(0, 0); A = onc(O, 2.6, 0); B = onc(O, 2.6, 70); C = onc(O, 2.6, 35)
    seg(ax, O, A, c=GIVEN, lw=2); seg(ax, O, B, c=GIVEN, lw=2); seg(ax, O, C, c=GOAL, lw=2, ls='--')
    arc(ax, O, A, C, r=0.8, c=GOAL, text=r'$\frac{\alpha}{2}$', tr=1.15)
    arc(ax, O, C, B, r=0.65, c=GOAL, text=r'$\frac{\alpha}{2}$', tr=1.0)
    pts(ax, O=(O, (-8, -6)), A=(A, (8, -4)), B=(B, (0, 9)), C=(C, (8, 4)))


@fig('G02-e1')
def _():
    ax = canvas(3.6, 1.8)
    O = P(0, 0); L, R = P(-2, 0), P(2, 0); Q = onc(O, 1.9, 36)
    seg(ax, L, R, c=INK); seg(ax, O, Q, c=INK)
    arc(ax, O, R, Q, r=0.6, c=GIVEN, text='x', tr=0.95)
    arc(ax, O, Q, L, r=0.45, c=GOAL, text='4x', tr=0.8)
    _note(ax, P(0, -0.4), 'x + 4x = 180°')


@fig('G02-e2')
def _():
    ax = canvas(3.0, 2.4)
    O = P(0, 0)
    a1, a2 = 0, 47
    for a in (a1, a2):
        seg(ax, onc(O, 1.6, a + 180), onc(O, 1.6, a), c=INK)
    arc(ax, O, onc(O, 1, 0), onc(O, 1, 47), r=0.45, c=GIVEN, text='47°', tr=0.8)
    arc(ax, O, onc(O, 1, 180), onc(O, 1, 227), r=0.45, c=GOAL, text='?', tr=0.75)
    arc(ax, O, onc(O, 1, 47), onc(O, 1, 180), r=0.35, c=GOAL, text='?', tr=0.65)
    arc(ax, O, onc(O, 1, 227), onc(O, 1, 360), r=0.35, c=GOAL, text='?', tr=0.65)


@fig('G03-e1')
def _():
    ax = canvas(3.8, 2.4)
    a0, a1 = P(-1.8, 1.4), P(2.2, 1.4); b0, b1 = P(-1.8, 0), P(2.2, 0)
    seg(ax, a0, a1, c=GIVEN, lw=2); seg(ax, b0, b1, c=GIVEN, lw=2)
    arrows(ax, a0, a1); arrows(ax, b0, b1)
    X, Y = P(0.51, 1.4), P(0, 0)
    line(ax, Y, X, t0=-0.5, t1=1.5, c=INK, lw=1.6)
    arc(ax, X, a1, X + (X - Y), r=0.35, c=GIVEN, text='70°', tr=0.62)
    arc(ax, Y, b1, X, r=0.35, c=GOAL, text='70°', tr=0.62)
    arc(ax, Y, X, b0, r=0.3, c=AUX, text='110°', tr=0.62)
    lab(ax, a0, 'a', (-8, 0), c=GIVEN); lab(ax, b0, 'b', (-8, 0), c=GIVEN)


@fig('G03-e2')
def _():
    ax = canvas(3.8, 2.4)
    a0, a1 = P(-1.8, 1.4), P(2.2, 1.4); b0, b1 = P(-1.8, 0), P(2.2, 0)
    seg(ax, a0, a1, c=GOAL, lw=2); seg(ax, b0, b1, c=GOAL, lw=2)
    X, Y = P(0.45, 1.4), P(0, 0)
    line(ax, Y, X, t0=-0.5, t1=1.5, c=INK, lw=1.6)
    arc(ax, X, X + (Y - X), a1, r=0.35, c=GIVEN, text='108°', tr=0.66)
    arc(ax, Y, b1, X, r=0.35, c=GIVEN, text='72°', tr=0.62)
    _note(ax, P(0.2, -0.5), '72° + 108° = 180°  ⇒  a ∥ b', c=GOAL)


@fig('G04-e1')
def _():
    ax = canvas(3.2, 2.0)
    A, B, C = P(0, 0), P(3, 0), P(3, 2.1)
    poly(ax, (A, B, C)); right(ax, B, A, C, s=0.2)
    arc(ax, A, B, C, r=0.6, c=GIVEN, text='35°', tr=0.95)
    arc(ax, C, A, B, r=0.45, c=GOAL, text='?', tr=0.75)


@fig('G04-e2')
def _():
    ax = canvas(2.8, 2.6)
    O = P(0, 0); V = [onc(O, 1.4, 60 * k) for k in range(6)]
    poly(ax, V, fill=GIVEN, alpha=0.1)
    for k in (1, 2, 3, 4):
        seg(ax, V[0], V[k + 1] if k + 1 < 6 else V[5], c=AUX, ls='--', lw=1)
    arc(ax, V[1], V[2], V[0], r=0.35, c=GOAL, text='120°', tr=0.62, size=9)
    _note(ax, P(0, -1.65), '4 משולשים: 4·180° = 720°', c=AUX, size=9)


def _gisos(ax, top=None, base=None, h=2.3, w=1.6):
    A, B, C = P(0, h), P(-w, 0), P(w, 0)
    poly(ax, (A, B, C)); ticks(ax, A, B, 1); ticks(ax, A, C, 1)
    pts(ax, A=(A, (0, 9)), B=(B, (-8, -6)), C=(C, (8, -6)))
    return A, B, C


@fig('G05-e1')
def _():
    ax = canvas(2.8, 2.4)
    A, B, C = _gisos(ax)
    arc(ax, A, B, C, r=0.5, c=GIVEN, text='50°', tr=0.85)
    arc(ax, B, C, A, r=0.4, c=GOAL, text='?', tr=0.7); arc(ax, C, A, B, r=0.4, c=GOAL, text='?', tr=0.7)


@fig('G05-e2')
def _():
    ax = canvas(2.8, 2.4)
    A, B, C = _gisos(ax, h=1.9)
    arc(ax, B, C, A, r=0.4, c=GIVEN, text='50°', tr=0.75)
    arc(ax, A, B, C, r=0.45, c=GOAL, text='?', tr=0.8)


@fig('G05-e3')
def _():
    ax = canvas(3.0, 2.4)
    A, B, C = _gisos(ax, h=2.0, w=1.5)
    D = P(0, 0)
    seg(ax, A, D, c=GOAL, lw=2, ls='--'); right(ax, D, C, A, s=0.15, c=GOAL)
    lab(ax, (A + B) / 2, '10', (-10, 4), c=GIVEN, size=10); lab(ax, (A + C) / 2, '10', (10, 4), c=GIVEN, size=10)
    lab(ax, (B + D) / 2, '6', (0, -9), c=GIVEN, size=10); lab(ax, (D + C) / 2, '6', (0, -9), c=GIVEN, size=10)
    lab(ax, (A + D) / 2, '?', (8, 0), c=GOAL); lab(ax, D, 'D', (0, -10))


@fig('G06-e1')
def _():
    ax = canvas(3.6, 2.4)
    A, C = P(0, 0), P(3.4, 0); B, D = P(1.0, 1.1), P(1.0, -1.1)
    poly(ax, (A, B, C, D)); seg(ax, A, C, c=AUX, ls='--')
    ticks(ax, A, B, 1); ticks(ax, A, D, 1); ticks(ax, C, B, 2); ticks(ax, C, D, 2)
    arc(ax, A, C, B, r=0.4, c=GOAL); arc(ax, A, D, C, r=0.4, c=GOAL)
    arc(ax, C, B, A, r=0.45, c=KEY); arc(ax, C, A, D, r=0.45, c=KEY)
    pts(ax, A=(A, (-8, 0)), B=(B, (0, 9)), C=(C, (8, 0)), D=(D, (0, -10)))


@fig('G06-e2')
def _():
    ax = canvas(4.2, 1.8)
    for dx in (0, 2.4):
        A, B, C = P(dx, 0), P(dx + 1.8, 0), P(dx + 1.8, 1.2)
        poly(ax, (A, B, C)); right(ax, B, A, C, s=0.15)
        seg(ax, A, C, c=GIVEN, lw=2.2); ticks(ax, A, C, 1)
        arc(ax, A, B, C, r=0.45, c=GIVEN)
        arc(ax, C, A, B, r=0.3, c=GOAL)


@fig('G07-e2')
def _():
    ax = canvas(4.4, 1.9)
    A, B = P(0, 0), P(4.0, 0)
    seg(ax, A, B, c=GIVEN, lw=2); lab(ax, (A + B) / 2, '9', (0, -10), c=GIVEN)
    for d, c in [(65, GOAL), (120, GR)]:
        Cp = onc(A, 1.8, d)
        seg(ax, A, Cp, c=GIVEN, lw=1.6); seg(ax, Cp, B, c=c, ls='--', lw=1.4)
    lab(ax, onc(A, 0.9, 65), '4', (-8, 4), c=GIVEN)
    lab(ax, P(2.9, 1.2), '5 < x < 13', c=GOAL, size=11)
    t = np.linspace(0, np.pi, 100); ax.plot(1.8 * np.cos(t), 1.8 * np.sin(t), color=GR, ls=':', lw=1)


@fig('G08-e2')
def _():
    ax = canvas(3.2, 2.6)
    A, B = P(-1.5, 0), P(1.5, 0); C = onc(P(0, 0), 1.5, 115)
    O = P(0, 0)
    circ(ax, O, 1.5, c=AUX, ls='--', lw=1.2)
    _gtri(ax, A, B, C, offs=((-8, -6), (8, -6), (-6, 9)))
    right(ax, C, A, B, s=0.15)
    for X in (A, B, C):
        seg(ax, O, X, c=GOAL, lw=1.2, ls=':')
    dot(ax, O, c=GOAL); lab(ax, O, 'O', (0, -10), c=GOAL)


@fig('G09-e2')
def _():
    ax = canvas(3.6, 2.2)
    w, h = 5 * math.sqrt(3) / 2.2, 5 / 2.2
    A, B, C, D = P(0, 0), P(0, h), P(w, h), P(w, 0)
    poly(ax, (A, D, C, B)); seg(ax, A, C, c=GIVEN); seg(ax, B, D, c=GIVEN)
    O = (A + C) / 2
    arc(ax, O, B, A, r=0.35, c=GIVEN, text='60°', tr=0.6, size=9)
    seg(ax, A, B, c=GOAL, lw=2.4); lab(ax, (A + B) / 2, '?', (-10, 0), c=GOAL)
    lab(ax, (O + C) / 2, '5', (0, 8), c=GIVEN, size=10); lab(ax, (O + A) / 2, '5', (6, -6), c=GIVEN, size=10)
    pts(ax, A=(A, (-8, -6)), B=(B, (-8, 6)), C=(C, (8, 6)), D=(D, (8, -6)), O=(O, (0, -11)))


@fig('G10-e1')
def _():
    ax = canvas(3.6, 2.0)
    A, B, C, D = P(0, 0), P(4.2, 0), P(3.0, 1.8), P(0.7, 1.8)
    poly(ax, (A, B, C, D))
    M, N = (A + D) / 2, (B + C) / 2
    seg(ax, M, N, c=GOAL, lw=2.2, ls='--')
    lab(ax, (A + B) / 2, '13', (0, -10), c=GIVEN); lab(ax, (C + D) / 2, '7', (0, 9), c=GIVEN)
    lab(ax, (M + N) / 2, '(7+13)/2 = 10', (0, 9), c=GOAL, size=10)


@fig('G11-e1')
def _():
    ax = canvas(3.6, 2.2)
    A, C = P(0, 0), P(3.5, 0); B = P(3.5 * 0.25, 3.5 * math.sqrt(3) / 4)
    poly(ax, (A, B, C)); right(ax, B, A, C, s=0.17)
    arc(ax, C, B, A, r=0.55, c=GIVEN, text='30°', tr=0.95, size=9)
    arc(ax, A, C, B, r=0.4, c=GIVEN, text='60°', tr=0.7, size=9)
    lab(ax, (A + C) / 2, '14', (0, -10), c=GIVEN); seg(ax, A, B, c=GOAL, lw=2.4)
    lab(ax, (A + B) / 2, '? = 7', (-18, 4), c=GOAL, size=10)
    pts(ax, A=(A, (-8, -6)), B=(B, (0, 9)), C=(C, (8, -6)))


@fig('G12-e2')
def _():
    ax = canvas(3.8, 2.6)
    B, Cc = P(0, 0), P(10 / 2.5, 0)
    # AB=6, AC=9, BC=10 (scaled 1/2.5)
    a, b, c = 10, 9, 6
    x = (c * c - b * b + a * a) / (2 * a); y = math.sqrt(c * c - x * x)
    A = P(x / 2.5, y / 2.5); D = P(4 / 2.5, 0)
    _gtri(ax, B, Cc, A, names='BCA', offs=((-8, -6), (8, -6), (0, 9)))
    seg(ax, A, D, c=AUX, ls='--', lw=1.6)
    arc(ax, A, B, D, r=0.45, c=AUX); arc(ax, A, D, Cc, r=0.5, c=AUX)
    lab(ax, (A + B) / 2, '6', (-8, 4), c=GIVEN); lab(ax, (A + Cc) / 2, '9', (8, 4), c=GIVEN)
    lab(ax, (B + D) / 2, '4', (0, -10), c=GOAL); lab(ax, (D + Cc) / 2, '6', (0, -10), c=GOAL); lab(ax, D, 'D', (0, -10))


@fig('G13-e2')
def _():
    ax = canvas(4.2, 2.0)
    T = [P(0, 0), P(1.8, 0), P(0.6, 1.2)]
    poly(ax, T, fill=GIVEN, alpha=0.18)
    k = 5 / 3
    T2 = [P(2.4, 0) + (p - T[0]) * k for p in T]
    poly(ax, T2, fill=GOAL, alpha=0.12)
    lab(ax, P(0.8, 0.4), '18', c=GIVEN, size=11); lab(ax, T2[0] + P(1.3, 0.6), '50', c=GOAL, size=11)
    _note(ax, P(2.4, -0.4), 'k² = 50/18 = 25/9  ⇒  k = 5/3', c=GOAL)


@fig('G14-e2')
def _():
    ax = canvas(3.6, 1.6)
    A, B = P(0, 0), P(24 / 7, 0); C = P(24 / 7, 1)
    poly(ax, (A, B, C)); right(ax, B, A, C, s=0.13, c=GOAL)
    lab(ax, (A + B) / 2, '24', (0, -10)); lab(ax, (B + C) / 2, '7', (8, 0)); lab(ax, (A + C) / 2, '25', (-6, 8))
    _note(ax, P(1.7, -0.5), '7² + 24² = 25²', c=GOAL)


@fig('G14-e3')
def _():
    ax = canvas(3.6, 2.2)
    A, B = P(0, 0), P(13 / 4, 0); H = P(9 / 4, 0); C = P(9 / 4, 6 / 4)
    poly(ax, (A, B, C)); right(ax, C, A, B, s=0.15); seg(ax, C, H, c=GOAL, ls='--', lw=1.8); right(ax, H, B, C, s=0.12, c=GOAL)
    lab(ax, (A + H) / 2, '9', (0, -10), c=GIVEN); lab(ax, (H + B) / 2, '4', (0, -10), c=GIVEN)
    lab(ax, (C + H) / 2, 'h = 6', (-18, 0), c=GOAL, size=10)
    pts(ax, A=(A, (-8, -6)), B=(B, (8, -6)), C=(C, (0, 9)))


@fig('G15-e2')
def _():
    ax = canvas(3.6, 2.0)
    O = P(0, 0); r = 1.0; Pp = P(2.6, 0)
    circ(ax, O, r)
    T = onc(O, r, math.degrees(math.acos(r / 2.6)))
    seg(ax, O, Pp, c=GIVEN); seg(ax, O, T, c=GIVEN); seg(ax, Pp, T, c=GOAL, lw=2.2)
    right(ax, T, O, Pp, s=0.13)
    lab(ax, (O + T) / 2, '5', (-8, 2), c=GIVEN); lab(ax, (O + Pp) / 2, '13', (0, -10), c=GIVEN); lab(ax, (Pp + T) / 2, '? = 12', (12, 8), c=GOAL, size=10)
    pts(ax, O=(O, (-8, -6)), P=(Pp, (8, -4)), T=(T, (0, 9)))


@fig('G16-e2')
def _():
    ax = canvas(3.0, 2.6)
    O = P(0, 0); A, B = onc(O, 1.3, 180), onc(O, 1.3, 0); C = onc(O, 1.3, 70)
    circ(ax, O, 1.3); seg(ax, A, B, c=GIVEN)
    poly(ax, (A, B, C)); right(ax, C, A, B, s=0.15, c=AUX)
    arc(ax, A, B, C, r=0.45, c=GIVEN, text='35°', tr=0.75, size=9)
    arc(ax, B, C, A, r=0.35, c=GOAL, text='?', tr=0.6)
    pts(ax, A=(A, (-8, -4)), B=(B, (8, -4)), C=(C, (0, 9)), O=(O, (0, -9)))


@fig('G17-e1')
def _():
    ax = canvas(2.8, 2.6)
    O = P(0, 0); r = 1.3
    A, B, C, D = onc(O, r, 200), onc(O, r, 300), onc(O, r, 20), onc(O, r, 115)
    circ(ax, O, r, c=GR, lw=1.2); poly(ax, (A, B, C, D))
    arc(ax, A, B, D, r=0.35, c=GIVEN, text='70°', tr=0.62, size=9)
    arc(ax, B, C, A, r=0.3, c=GIVEN, text='105°', tr=0.6, size=9)
    arc(ax, C, D, B, r=0.3, c=GOAL, text='?', tr=0.55); arc(ax, D, A, C, r=0.3, c=GOAL, text='?', tr=0.55)
    pts(ax, A=(A, (-8, -4)), B=(B, (4, -9)), C=(C, (8, 0)), D=(D, (0, 9)))


@fig('G17-e2')
def _():
    ax = canvas(3.4, 2.2)
    r = 1.0; a, b = 4 / 2.2, 9 / 2.2
    A, B = P(-b / 2, -r), P(b / 2, -r); C, D = P(a / 2, r), P(-a / 2, r)
    poly(ax, (A, B, C, D)); circ(ax, P(0, 0), r, c=AUX)
    lab(ax, (A + B) / 2, '9', (0, -10), c=GIVEN); lab(ax, (C + D) / 2, '4', (0, 9), c=GIVEN)
    lab(ax, (B + C) / 2, '?', (10, 0), c=GOAL); lab(ax, (A + D) / 2, '?', (-10, 0), c=GOAL)
    ticks(ax, B, C, 1, c=GOAL); ticks(ax, A, D, 1, c=GOAL)


@fig('G18-e1')
def _():
    ax = canvas(3.4, 2.4)
    B, C, A = P(0, 0), P(3.4, 0), P(1.1, 2.4)
    _gtri(ax, B, C, A, names='BCA', offs=((-8, -6), (8, -6), (0, 9)))
    M = (B + C) / 2; G = (A + B + C) / 3
    seg(ax, A, M, c=GIVEN, lw=2); dot(ax, G, c=GOAL); dot(ax, M)
    seg(ax, A, G, c=GOAL, lw=2.6)
    lab(ax, (A + G) / 2, '? = 8', (22, 4), c=GOAL, size=10); lab(ax, G, 'G', (10, 0), c=GOAL)
    lab(ax, M, 'M', (0, -10)); lab(ax, P(2.6, 1.6), 'AM = 12', c=GIVEN, size=10)


@fig('G18-e2')
def _():
    ax = canvas(3.4, 2.4)
    C, A, B = P(0, 0), P(3.4, 0), P(0, 2.2)
    _gtri(ax, A, B, C, names='ABC', offs=((8, -6), (0, 9), (-8, -6)))
    right(ax, C, A, B, s=0.18)
    O = (A + B) / 2
    dot(ax, O, c=GOAL); lab(ax, O, 'O', (8, 6), c=GOAL)
    dot(ax, C, c=AUX); lab(ax, C, 'H', (-6, 10), c=AUX)
    seg(ax, C, O, c=KEY, ls='--', lw=1.8); lab(ax, (C + O) / 2, 'ישר אוילר', (10, -10), c=KEY, size=9)


@fig('G19-e1')
def _():
    ax = canvas(3.0, 2.8)
    O = P(0, 0); r = 1.4
    circ(ax, O, r, c=GR, lw=1.2)
    A, B = onc(O, r, 160), onc(O, r, 340)
    X = A + (B - A) * 0.4
    d = np.array([math.cos(math.radians(70)), math.sin(math.radians(70))])
    # chord through X in direction d
    import numpy.linalg as la
    bq = 2 * np.dot(X - O, d); cq = np.dot(X - O, X - O) - r * r
    t1 = (-bq + math.sqrt(bq * bq - 4 * cq)) / 2; t2 = (-bq - math.sqrt(bq * bq - 4 * cq)) / 2
    C, D = X + t1 * d, X + t2 * d
    seg(ax, A, B, c=GIVEN, lw=2); seg(ax, C, D, c=GOAL, lw=2)
    lab(ax, (A + X) / 2, '4', (0, 9), c=GIVEN); lab(ax, (X + B) / 2, '6', (0, 9), c=GIVEN)
    lab(ax, (X + C) / 2, '3', (8, 0), c=GOAL); lab(ax, (X + D) / 2, 'x', (8, 0), c=GOAL)
    _note(ax, P(0, -1.75), '4·6 = 3·x', c=GOAL)


@fig('G19-e2')
def _():
    ax = canvas(4.2, 2.4)
    O = P(0, 0); r = 1.0; Pp = P(-3.0, -0.3)
    circ(ax, O, r, c=GR, lw=1.2)
    d = (O + P(0.0, -0.45) - Pp); d = d / np.linalg.norm(d)
    bq = 2 * np.dot(Pp - O, d); cq = np.dot(Pp - O, Pp - O) - r * r
    tA = (-bq - math.sqrt(bq * bq - 4 * cq)) / 2; tB = (-bq + math.sqrt(bq * bq - 4 * cq)) / 2
    A, B = Pp + tA * d, Pp + tB * d
    seg(ax, Pp, B, c=GIVEN, lw=1.8)
    dist = np.linalg.norm(Pp - O); ang0 = math.degrees(math.atan2(Pp[1] - O[1], Pp[0] - O[0]))
    T = onc(O, r, ang0 - math.degrees(math.acos(r / dist)))
    seg(ax, Pp, T, c=GOAL, lw=2.2)
    lab(ax, (Pp + A) / 2, '4', (0, 9), c=GIVEN); lab(ax, (A + B) / 2, '5', (0, 9), c=GIVEN); lab(ax, (Pp + T) / 2, '? = 6', (0, -12), c=GOAL, size=10)
    pts(ax, P=(Pp, (-8, 0)), A=(A, (-4, 9)), B=(B, (8, 4)), T=(T, (4, -9)))


@fig('G20-e1')
def _():
    ax = canvas(3.6, 2.6)
    B, C = P(0, 0), P(14 / 4, 0); A = P(5 / 4, 12 / 4)
    _gtri(ax, B, C, A, names='BCA', offs=((-8, -6), (8, -6), (0, 9)))
    I = (14 * A + 15 * B + 13 * C) / 42
    circ(ax, I, 1.0, c=AUX, lw=1.2); dot(ax, I, c=AUX)
    lab(ax, (A + B) / 2, '13', (-10, 2), c=GIVEN); lab(ax, (B + C) / 2, '14', (0, -10), c=GIVEN); lab(ax, (A + C) / 2, '15', (10, 4), c=GIVEN)
    lab(ax, I, 'r = 4', (0, 22), c=AUX, size=9); lab(ax, P(2.6, 2.6), 'S = 84', c=GOAL, size=11)


@fig('G20-e2')
def _():
    ax = canvas(3.6, 2.0)
    A, B, C, D = P(0, 0), P(10 / 3, 0), P(8.5 / 3, 5 / 3), P(2.5 / 3, 5 / 3)
    poly(ax, (A, B, C, D), fill=GIVEN, alpha=0.12)
    H = P(D[0], 0); seg(ax, D, H, c=AUX, ls='--'); right(ax, H, B, D, s=0.12, c=AUX)
    lab(ax, (A + B) / 2, '10', (0, -10), c=GIVEN); lab(ax, (C + D) / 2, '6', (0, 9), c=GIVEN); lab(ax, (D + H) / 2, '5', (-8, 0), c=AUX)
    lab(ax, P(1.9, 0.8), 'S = 40', c=GOAL, size=11)
