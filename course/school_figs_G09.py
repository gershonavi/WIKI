# Geometry lessons G09-G12

def _pgram(w=3.4, h=1.8, s=0.9):
    return P(0, 0), P(w, 0), P(w + s, h), P(s, h)   # A B C D


@fig('G09-t1')
def _():
    ax = canvas(4.4, 2.4)
    A, B, C, D = _pgram()
    poly(ax, (A, B, C, D))
    ax.fill(*zip(A, B, C), color=GIVEN, alpha=0.08); ax.fill(*zip(A, C, D), color=AUX, alpha=0.08)
    seg(ax, A, C, c=AUX, ls='--')
    arrows(ax, A, B); arrows(ax, D, C); arrows(ax, A, D, 2); arrows(ax, B, C, 2)
    arc(ax, A, B, C, r=0.5, c=KEY); arc(ax, C, D, A, r=0.5, c=KEY)
    arc(ax, A, C, D, r=0.7, c=GIVEN, n=2, fill=False); arc(ax, C, A, B, r=0.7, c=GIVEN, n=2, fill=False)
    ticks(ax, A, B, 1, c=GOAL); ticks(ax, D, C, 1, c=GOAL); ticks(ax, A, D, 2, c=GOAL); ticks(ax, B, C, 2, c=GOAL)
    pts(ax, A=(A, (-8, -8)), B=(B, (8, -8)), C=(C, (8, 8)), D=(D, (-8, 8)))


@fig('G09-t1c')
def _():  # diagonals bisect
    ax = canvas(4.4, 2.4)
    A, B, C, D = _pgram()
    O = (A + C) / 2
    poly(ax, (A, B, C, D)); seg(ax, A, C, c=GIVEN); seg(ax, B, D, c=GIVEN)
    ticks(ax, A, O, 1, c=GOAL); ticks(ax, O, C, 1, c=GOAL); ticks(ax, B, O, 2, c=GOAL); ticks(ax, O, D, 2, c=GOAL)
    pts(ax, A=(A, (-8, -8)), B=(B, (8, -8)), C=(C, (8, 8)), D=(D, (-8, 8)), O=(O, (0, -12)))


@fig('G09-t5')
def _():  # rhombus
    ax = canvas(3.8, 3.0)
    A, B, C, D = P(0, 1.3), P(1.9, 0), P(3.8, 1.3), P(1.9, 2.6)
    O = (A + C) / 2
    poly(ax, (A, B, C, D)); seg(ax, A, C, c=AUX, ls='--'); seg(ax, B, D, c=AUX, ls='--')
    for X, Y in ((A, B), (B, C), (C, D), (D, A)):
        ticks(ax, X, Y, 1)
    right(ax, O, C, D, c=GOAL)
    arc(ax, A, B, O, r=0.45, c=GOAL); arc(ax, A, O, D, r=0.45, c=GOAL)
    pts(ax, A=(A, (-9, 0)), B=(B, (0, -11)), C=(C, (9, 0)), D=(D, (0, 10)), O=(O, (8, 8)))


@fig('G09-t3')
def _():  # rectangle diagonals
    ax = canvas(4.0, 2.4)
    A, B, C, D = P(0, 0), P(3.4, 0), P(3.4, 1.8), P(0, 1.8)
    poly(ax, (A, B, C, D))
    seg(ax, A, C, c=GOAL); seg(ax, B, D, c=GOAL)
    for V, X, Y in ((A, B, D), (B, C, A), (C, D, B), (D, A, C)):
        right(ax, V, X, Y, s=0.18)
    pts(ax, A=(A, (-8, -8)), B=(B, (8, -8)), C=(C, (8, 8)), D=(D, (-8, 8)))


@fig('G09-x1')
def _():
    ax = canvas(4.4, 2.4)
    A, B, C, D = _pgram()
    poly(ax, (A, B, C, D))
    arc(ax, A, B, D, r=0.45, c=GIVEN, text='$2x$', tr=0.8)
    arc(ax, B, C, A, r=0.45, c=GIVEN, text='$3x$', tr=0.8)
    pts(ax, A=(A, (-8, -8)), B=(B, (8, -8)), C=(C, (8, 8)), D=(D, (-8, 8)))


# ---------------------------------------------------------------- G10 midsegment, trapezoid
@fig('G10-t1')
def _():
    ax = canvas(4.4, 3.0)
    B, C, A = P(0, 0), P(3.6, 0), P(1.2, 2.4)
    D, E = (A + B) / 2, (A + C) / 2
    F = E + (E - D)
    poly(ax, (A, B, C))
    seg(ax, D, E, c=GOAL, lw=2.4); seg(ax, E, F, c=AUX, ls='--'); seg(ax, C, F, c=AUX, ls='--')
    ticks(ax, A, D, 1); ticks(ax, D, B, 1); ticks(ax, A, E, 2); ticks(ax, E, C, 2)
    ticks(ax, D, E, 3, c=AUX); ticks(ax, E, F, 3, c=AUX)
    pts(ax, A=(A, (0, 10)), B=(B, (-8, -8)), C=(C, (8, -8)), D=(D, (-10, 2)), E=(E, (2, 10)), F=(F, (8, 6)))


@fig('G10-t2')
def _():  # trapezoid midsegment
    ax = canvas(4.6, 2.6)
    A, B, C, D = P(0, 0), P(4, 0), P(2.9, 1.8), P(0.8, 1.8)
    M, N = (A + D) / 2, (B + C) / 2
    poly(ax, (A, B, C, D))
    seg(ax, M, N, c=GOAL, lw=2.4); seg(ax, A, C, c=AUX, ls='--')
    K = (A + C) / 2
    arrows(ax, A, B); arrows(ax, D, C)
    ticks(ax, A, M, 1); ticks(ax, M, D, 1); ticks(ax, B, N, 2); ticks(ax, N, C, 2)
    pts(ax, A=(A, (-8, -8)), B=(B, (8, -8)), C=(C, (8, 8)), D=(D, (-8, 8)), M=(M, (-10, 0)), N=(N, (10, 0)), K=(K, (0, 10)))
    lab(ax, (A + B) / 2, '$a$', (0, -11), c=GIVEN); lab(ax, (D + C) / 2, '$b$', (0, 10), c=GIVEN)


@fig('G10-t3')
def _():  # isosceles trapezoid with heights
    ax = canvas(4.6, 2.6)
    A, B, C, D = P(0, 0), P(4, 0), P(3, 1.8), P(1, 1.8)
    poly(ax, (A, B, C, D))
    E, F = P(1, 0), P(3, 0)
    seg(ax, D, E, c=AUX, ls='--'); seg(ax, C, F, c=AUX, ls='--')
    right(ax, E, B, D, s=0.18, c=AUX); right(ax, F, C, A, s=0.18, c=AUX)
    ticks(ax, A, D, 1); ticks(ax, B, C, 1)
    arc(ax, A, B, D, r=0.45, c=GOAL); arc(ax, B, C, A, r=0.45, c=GOAL)
    pts(ax, A=(A, (-8, -8)), B=(B, (8, -8)), C=(C, (8, 8)), D=(D, (-8, 8)), E=(E, (0, -11)), F=(F, (0, -11)))


@fig('G10-x1')
def _():  # midpoint quadrilateral
    ax = canvas(4.0, 3.0)
    A, B, C, D = P(0, 0), P(3.6, 0.3), P(3.0, 2.6), P(0.6, 2.0)
    poly(ax, (A, B, C, D))
    Ms = [(A + B) / 2, (B + C) / 2, (C + D) / 2, (D + A) / 2]
    poly(ax, Ms, c=GOAL, fill=GOAL, alpha=0.08)
    seg(ax, A, C, c=AUX, ls='--')
    pts(ax, A=(A, (-8, -8)), B=(B, (8, -8)), C=(C, (8, 8)), D=(D, (-8, 8)))


# ---------------------------------------------------------------- G11 right triangle
def _rt():
    return P(0, 0), P(3.6, 0), P(0, 2.2)   # C (right angle), A, B ... we use C=(0,0)


@fig('G11-t1')
def _():  # median to hypotenuse, rectangle completion
    ax = canvas(4.2, 2.8)
    C, A, B = _rt()
    D = A + B - C
    M = (A + B) / 2
    poly(ax, (C, A, B), fill=GIVEN, alpha=0.06)
    seg(ax, A, D, c=AUX, ls='--'); seg(ax, B, D, c=AUX, ls='--'); seg(ax, C, D, c=AUX, ls='--')
    seg(ax, C, M, c=GOAL, lw=2.4)
    right(ax, C, A, B)
    ticks(ax, A, M, 1, c=GOAL); ticks(ax, M, B, 1, c=GOAL); ticks(ax, C, M, 1, c=GOAL)
    pts(ax, C=(C, (-8, -8)), A=(A, (8, -8)), B=(B, (-8, 8)), M=(M, (8, 6)), D=(D, (8, 8)))


@fig('G11-t1b')
def _():  # proof B: midsegment = perpendicular bisector
    ax = canvas(4.2, 2.8)
    C, A, B = _rt()
    M = (A + B) / 2
    N = (C + A) / 2
    poly(ax, (C, A, B))
    seg(ax, M, N, c=AUX, ls='--'); seg(ax, C, M, c=GOAL, lw=2.2); seg(ax, M, A, c=GOAL, lw=2.2)
    right(ax, C, A, B); right(ax, N, A, M, s=0.18, c=AUX)
    ticks(ax, C, N, 2, c=AUX); ticks(ax, N, A, 2, c=AUX)
    pts(ax, C=(C, (-8, -8)), A=(A, (8, -8)), B=(B, (-8, 8)), M=(M, (8, 6)), N=(N, (0, -11)))


@fig('G11-t3')
def _():  # 30-60-90 by reflection
    ax = canvas(3.6, 3.4)
    C, A = P(0, 0), P(0, 2.8)
    B = P(2.8 * math.tan(math.radians(30)), 0)
    D = P(-B[0], 0)
    poly(ax, (A, B, C), fill=GIVEN, alpha=0.06)
    seg(ax, A, D, c=AUX, ls='--'); seg(ax, C, D, c=AUX, ls='--')
    right(ax, C, B, A)
    arc(ax, A, C, B, r=0.6, c=GIVEN, text='$30°$', tr=1.0)
    arc(ax, A, D, C, r=0.5, c=AUX, text='$30°$', tr=0.9)
    ticks(ax, B, C, 1, c=GOAL); ticks(ax, C, D, 1, c=AUX)
    seg(ax, A, B, c=GOAL, lw=2.2)
    pts(ax, A=(A, (0, 10)), B=(B, (8, -8)), C=(C, (0, -11)), D=(D, (-8, -8)))


@fig('G11-x1')
def _():
    ax = canvas(4.2, 2.8)
    C, A, B = _rt()
    M = (A + B) / 2
    poly(ax, (C, A, B)); seg(ax, C, M, c=GIVEN)
    right(ax, C, A, B)
    arc(ax, A, B, C, r=0.6, c=GIVEN, text='$34°$', tr=1.0)
    arc(ax, M, B, C, r=0.3, c=GOAL, text='$?$', tr=0.55)
    pts(ax, C=(C, (-8, -8)), A=(A, (8, -8)), B=(B, (-8, 8)), M=(M, (8, 6)))


# ---------------------------------------------------------------- G12 Thales, angle bisector
def _abc():
    return P(1.2, 2.6), P(0, 0), P(3.8, 0)   # A, B, C


@fig('G12-t1')
def _():
    ax = canvas(4.4, 3.0)
    A, B, C = _abc()
    t = 0.4
    D, E = A + t * (B - A), A + t * (C - A)
    poly(ax, (A, B, C))
    seg(ax, D, E, c=GIVEN, lw=2.2)
    arrows(ax, D, E); arrows(ax, B, C)
    seg(ax, B, E, c=AUX, ls='--'); seg(ax, C, D, c=AUX, ls='--')
    ax.fill(*zip(D, E, B), color=KEY, alpha=0.15); ax.fill(*zip(D, E, C), color=AUX, alpha=0.12)
    seg(ax, A, D, c=GOAL, lw=2.6); seg(ax, A, E, c=GOAL, lw=2.6)
    pts(ax, A=(A, (0, 10)), B=(B, (-8, -8)), C=(C, (8, -8)), D=(D, (-10, 2)), E=(E, (10, 2)))


@fig('G12-t1b')
def _():  # equal intercepts
    ax = canvas(4.4, 3.0)
    A, B, C = _abc()
    poly(ax, (A, B, C))
    n = 5
    for k in range(1, n):
        D, E = A + k / n * (B - A), A + k / n * (C - A)
        seg(ax, D, E, c=AUX if k != 2 else GIVEN, ls='--' if k != 2 else '-', lw=1.2 if k != 2 else 2.2)
    for k in range(n):
        ticks(ax, A + k / n * (B - A), A + (k + 1) / n * (B - A), 1, s=0.1)
        ticks(ax, A + k / n * (C - A), A + (k + 1) / n * (C - A), 2, c=GOAL, s=0.1)
    pts(ax, A=(A, (0, 10)), B=(B, (-8, -8)), C=(C, (8, -8)))


@fig('G12-t3')
def _():  # angle bisector theorem via parallel
    ax = canvas(4.6, 3.4)
    A, B, C = P(1.0, 2.0), P(0, 0), P(4.0, 0)
    b, c = np.linalg.norm(A - C), np.linalg.norm(A - B)
    D = B + (C - B) * c / (b + c)
    E = A + (A - B) / c * b
    poly(ax, (A, B, C))
    seg(ax, A, D, c=GIVEN, lw=2.2)
    seg(ax, A, E, c=AUX, ls='--'); seg(ax, C, E, c=AUX, ls='--')
    arrows(ax, A, D); arrows(ax, E, C)
    arc(ax, A, D, B, r=0.4, c=GIVEN) if False else None
    arc(ax, A, C, D, r=0.45, c=GIVEN); arc(ax, A, D, B, r=0.45, c=GIVEN)
    ticks(ax, A, C, 1, c=KEY); ticks(ax, A, E, 1, c=KEY)
    seg(ax, B, D, c=GOAL, lw=2.6); seg(ax, D, C, c=GOAL, lw=1.4)
    pts(ax, A=(A, (-10, 4)), B=(B, (-8, -8)), C=(C, (8, -8)), D=(D, (0, -11)), E=(E, (0, 10)))


@fig('G12-x1')
def _():
    ax = canvas(4.4, 3.0)
    A, B, C = _abc()
    t = 0.375
    D, E = A + t * (B - A), A + t * (C - A)
    poly(ax, (A, B, C)); seg(ax, D, E, c=GIVEN); arrows(ax, D, E); arrows(ax, B, C)
    lab(ax, (A + D) / 2, '$3$', (-9, 0), c=GIVEN); lab(ax, (D + B) / 2, '$5$', (-9, 0), c=GIVEN)
    lab(ax, (A + E) / 2, '$4.5$', (12, 0), c=GIVEN); lab(ax, (E + C) / 2, '$x$', (10, 0), c=GOAL)
    pts(ax, A=(A, (0, 10)), B=(B, (-8, -8)), C=(C, (8, -8)), D=(D, (-10, 2)), E=(E, (10, 4)))


# ---------------------------------------------------------------- G13 similarity
@fig('G13-t1')
def _():
    ax = canvas(5.4, 2.8)
    A, B, C = P(0.9, 2.2), P(0, 0), P(3.0, 0)
    k = 0.6
    A2 = P(4.2, 0) + k * (A - B); B2 = P(4.2, 0); C2 = B2 + k * (C - B)
    poly(ax, (A, B, C), fill=GIVEN, alpha=0.06); poly(ax, (A2, B2, C2), fill=GOAL, alpha=0.06)
    for X, Y, Z in ((A, B, C), (A2, B2, C2)):
        arc(ax, X, Y, Z, r=0.35, c=GIVEN); arc(ax, Y, Z, X, r=0.35, c=GIVEN, n=2)
    D = A + k * (B - A); E = A + k * (C - A)
    seg(ax, D, E, c=AUX, ls='--')
    pts(ax, A=(A, (0, 10)), B=(B, (-8, -8)), C=(C, (8, -8)), D=(D, (-10, 2)), E=(E, (10, 2)))
    lab(ax, A2, "$A'$", (0, 10)); lab(ax, B2, "$B'$", (-8, -8)); lab(ax, C2, "$C'$", (8, -8))
    for p in (A2, B2, C2):
        dot(ax, p)


@fig('G13-t4')
def _():  # area ratio
    ax = canvas(5.4, 2.8)
    A, B, C = P(0.9, 2.2), P(0, 0), P(3.0, 0)
    H = P(0.9, 0)
    k = 0.6
    A2 = P(4.2, 0) + k * (A - B); B2 = P(4.2, 0); C2 = B2 + k * (C - B); H2 = B2 + k * (H - B)
    poly(ax, (A, B, C), fill=GIVEN, alpha=0.08); poly(ax, (A2, B2, C2), fill=GOAL, alpha=0.08)
    seg(ax, A, H, c=AUX, ls='--'); seg(ax, A2, H2, c=AUX, ls='--')
    right(ax, H, C, A, s=0.16); right(ax, H2, C2, A2, s=0.12)
    lab(ax, (A + H) / 2, '$h$', (8, 0), c=AUX); lab(ax, (A2 + H2) / 2, '$kh$', (12, 0), c=AUX)
    lab(ax, (B + C) / 2, '$a$', (0, -10), c=GIVEN); lab(ax, (B2 + C2) / 2, '$ka$', (0, -10), c=GOAL)


@fig('G13-x1')
def _():  # shadow problem
    ax = canvas(5.0, 2.6)
    G = P(0, 0)
    seg(ax, P(-0.2, 0), P(5, 0), c=GR)
    T, Tb = P(1.0, 0), P(1.0, 2.2)
    S, Sb = P(3.6, 0), P(3.6, 0.8)
    seg(ax, T, Tb, c=GOAL, lw=3); seg(ax, S, Sb, c=GIVEN, lw=3)
    E = P(4.85, 0)
    seg(ax, Tb, E, c=KEY, ls='--')
    lab(ax, (T + Tb) / 2, '$h$', (-10, 0), c=GOAL); lab(ax, (S + Sb) / 2, '$1.6$', (-14, 0), c=GIVEN)
    lab(ax, (S + E) / 2, '$2.4$', (0, -10), c=GIVEN); lab(ax, (T + S) / 2, '$9$', (0, -10), c=GIVEN)


# ---------------------------------------------------------------- G14 Pythagoras
@fig('G14-t1')
def _():  # altitude to hypotenuse
    ax = canvas(4.6, 2.8)
    A, B = P(0, 0), P(4.2, 0)
    C = P(1.3, math.sqrt(1.3 * (4.2 - 1.3)))
    H = P(1.3, 0)
    poly(ax, (A, B, C))
    ax.fill(*zip(A, H, C), color=GIVEN, alpha=0.12); ax.fill(*zip(H, B, C), color=GOAL, alpha=0.10)
    seg(ax, C, H, c=AUX, ls='--')
    right(ax, C, A, B); right(ax, H, B, C, s=0.16, c=AUX)
    lab(ax, (A + C) / 2, '$b$', (-9, 4)); lab(ax, (B + C) / 2, '$a$', (9, 4))
    lab(ax, (A + H) / 2, '$q$', (0, -10), c=GIVEN); lab(ax, (H + B) / 2, '$p$', (0, -10), c=GOAL)
    lab(ax, (C + H) / 2, '$h$', (7, 0), c=AUX)
    pts(ax, A=(A, (-8, -8)), B=(B, (8, -8)), C=(C, (0, 10)), H=(H, (0, -22)))


@fig('G14-t1b')
def _():  # area rearrangement
    ax = canvas(3.4, 3.4)
    a, b = 1.1, 2.1
    s = a + b
    Q = [P(0, 0), P(s, 0), P(s, s), P(0, s)]
    poly(ax, Q)
    inner = [P(a, 0), P(s, a), P(b, s), P(0, b)]
    poly(ax, inner, c=GOAL, fill=GOAL, alpha=0.12, lw=2.2)
    for i in range(4):
        tri = (Q[i], inner[i], inner[i - 1])
        ax.fill(*zip(*tri), color=GIVEN, alpha=0.18)
    lab(ax, P(a / 2, 0), '$a$', (0, -10)); lab(ax, P(a + b / 2, 0), '$b$', (0, -10))
    lab(ax, P(s, a / 2), '$a$', (10, 0)); lab(ax, P(s, a + b / 2), '$b$', (10, 0))
    lab(ax, P(s / 2, s / 2), '$c^2$', c=GOAL, size=14)


@fig('G14-x1')
def _():
    ax = canvas(4.0, 2.6)
    A, B, C = P(0, 0), P(3.6, 0), P(3.6, 2.1)
    poly(ax, (A, B, C)); right(ax, B, C, A)
    lab(ax, (A + B) / 2, '$12$', (0, -10), c=GIVEN); lab(ax, (B + C) / 2, '$5$', (10, 0), c=GIVEN)
    lab(ax, (A + C) / 2, '$?$', (-6, 10), c=GOAL)
