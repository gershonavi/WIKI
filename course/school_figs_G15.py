# Geometry lessons G15-G20 (circle, special points, power of a point, areas)
_O = P(0, 0)


@fig('G15-t1')
def _():  # perpendicular from center bisects chord
    ax = canvas(3.4, 3.2)
    R = 1.5
    circ(ax, _O, R)
    A, B = onc(_O, R, 200), onc(_O, R, 340)
    M = (A + B) / 2
    seg(ax, A, B); seg(ax, _O, A, c=AUX, ls='--'); seg(ax, _O, B, c=AUX, ls='--')
    seg(ax, _O, M, c=GIVEN, lw=2.2); right(ax, M, B, _O, s=0.14, c=GIVEN)
    ticks(ax, A, M, 1, c=GOAL); ticks(ax, M, B, 1, c=GOAL)
    pts(ax, O=(_O, (0, 10)), A=(A, (-8, -6)), B=(B, (8, -6)), M=(M, (0, -11)))


@fig('G15-t3')
def _():  # tangent perpendicular to radius
    ax = canvas(3.8, 3.0)
    R = 1.2
    circ(ax, _O, R)
    T = onc(_O, R, 270)
    seg(ax, P(-2, -R), P(2, -R), c=GIVEN)
    seg(ax, _O, T, c=GOAL, lw=2.2); right(ax, T, P(2, -R), _O, s=0.14, c=GOAL)
    X = P(1.4, -R)
    seg(ax, _O, X, c=AUX, ls='--')
    pts(ax, O=(_O, (0, 10)), T=(T, (0, -11)), X=(X, (6, -10)))


@fig('G15-t4')
def _():  # two tangents from a point
    ax = canvas(4.4, 3.0)
    R = 1.1
    circ(ax, _O, R)
    Pp = P(2.8, 0)
    d = np.linalg.norm(Pp)
    th = math.degrees(math.acos(R / d))
    T1, T2 = onc(_O, R, th), onc(_O, R, -th)
    seg(ax, Pp, T1, c=GOAL, lw=2.2); seg(ax, Pp, T2, c=GOAL, lw=2.2)
    seg(ax, _O, T1, c=GIVEN); seg(ax, _O, T2, c=GIVEN); seg(ax, _O, Pp, c=AUX, ls='--')
    right(ax, T1, Pp, _O, s=0.14); right(ax, T2, _O, Pp, s=0.14)
    ticks(ax, Pp, T1, 1, c=GOAL); ticks(ax, Pp, T2, 1, c=GOAL)
    pts(ax, O=(_O, (-8, 6)), P=(Pp, (10, 0)), A=(T1, (0, 10)), B=(T2, (0, -11)))


@fig('G15-x1')
def _():
    ax = canvas(3.4, 3.2)
    R = 1.5
    circ(ax, _O, R)
    A, B = onc(_O, R, 215), onc(_O, R, 325)
    M = (A + B) / 2
    seg(ax, A, B); seg(ax, _O, M, c=GIVEN); seg(ax, _O, B, c=GIVEN)
    right(ax, M, B, _O, s=0.14)
    lab(ax, (_O + B) / 2, '$5$', (8, 6), c=GIVEN); lab(ax, (_O + M) / 2, '$3$', (-8, 0), c=GIVEN)
    lab(ax, (A + B) / 2, '$?$', (0, -11), c=GOAL)
    pts(ax, O=(_O, (0, 10)), A=(A, (-8, -6)), B=(B, (8, -6)))


# ---------------------------------------------------------------- G16 angles in a circle
@fig('G16-t1')
def _():  # inscribed = half central (center inside)
    ax = canvas(3.4, 3.4)
    R = 1.5
    circ(ax, _O, R)
    A, B, C = onc(_O, R, 200), onc(_O, R, 330), onc(_O, R, 95)
    D = onc(_O, R, 275)
    seg(ax, C, A); seg(ax, C, B); seg(ax, _O, A, c=GOAL); seg(ax, _O, B, c=GOAL)
    seg(ax, C, D, c=AUX, ls='--')
    arc(ax, C, A, B, r=0.45, c=GIVEN, text=r'$\alpha$', tr=0.75)
    arc(ax, _O, A, B, r=0.35, c=GOAL, text=r'$2\alpha$', tr=0.62)
    pts(ax, O=(_O, (-10, 6)), A=(A, (-8, -6)), B=(B, (8, -6)), C=(C, (0, 10)), D=(D, (0, -11)))


@fig('G16-t2')
def _():  # inscribed angles on same arc; diameter
    ax = canvas(3.4, 3.4)
    R = 1.5
    circ(ax, _O, R)
    A, B = onc(_O, R, 180), onc(_O, R, 0)
    C1, C2 = onc(_O, R, 60), onc(_O, R, 125)
    seg(ax, A, B, c=GIVEN)
    for C in (C1, C2):
        seg(ax, A, C); seg(ax, B, C)
        right(ax, C, A, B, s=0.16, c=GOAL)
    pts(ax, A=(A, (-9, 0)), B=(B, (9, 0)), O=(_O, (0, -10)), C=(C1, (6, 8)), D=(C2, (-6, 8)))


@fig('G16-t3')
def _():  # tangent-chord angle
    ax = canvas(3.8, 3.4)
    R = 1.5
    circ(ax, _O, R)
    A = onc(_O, R, 270)
    B = onc(_O, R, 20)
    C = onc(_O, R, 145)
    seg(ax, P(-2.3, -R), P(2.3, -R), c=GIVEN)
    seg(ax, A, B); seg(ax, C, A); seg(ax, C, B)
    arc(ax, A, P(2, -R), B, r=0.45, c=GOAL, text=r'$\theta$', tr=0.75)
    arc(ax, C, A, B, r=0.4, c=GIVEN, text=r'$\theta$', tr=0.7)
    pts(ax, A=(A, (0, -11)), B=(B, (9, 2)), C=(C, (-8, 8)), O=(_O, (-8, 0)))


@fig('G16-x1')
def _():
    ax = canvas(3.4, 3.4)
    R = 1.5
    circ(ax, _O, R)
    A, B, C = onc(_O, R, 210), onc(_O, R, 330), onc(_O, R, 110)
    seg(ax, C, A); seg(ax, C, B); seg(ax, _O, A); seg(ax, _O, B)
    arc(ax, _O, A, B, r=0.35, c=GIVEN, text='$130°$', tr=0.7)
    arc(ax, C, A, B, r=0.4, c=GOAL, text='$?$', tr=0.7)
    pts(ax, O=(_O, (0, 10)), A=(A, (-8, -6)), B=(B, (8, -6)), C=(C, (0, 10)))


# ---------------------------------------------------------------- G17 cyclic / tangential quadrilaterals
@fig('G17-t1')
def _():
    ax = canvas(3.4, 3.4)
    R = 1.5
    circ(ax, _O, R)
    A, B, C, D = onc(_O, R, 200), onc(_O, R, 300), onc(_O, R, 30), onc(_O, R, 120)
    poly(ax, (A, B, C, D), fill=GIVEN, alpha=0.06)
    arc(ax, A, B, D, r=0.4, c=GOAL, text=r'$\alpha$', tr=0.7)
    arc(ax, C, D, B, r=0.4, c=GOAL, text=r'$\gamma$', tr=0.7)
    seg(ax, _O, B, c=AUX, ls='--'); seg(ax, _O, D, c=AUX, ls='--')
    pts(ax, A=(A, (-8, -6)), B=(B, (6, -9)), C=(C, (9, 4)), D=(D, (-6, 8)), O=(_O, (8, 0)))


@fig('G17-t3')
def _():  # tangential quadrilateral
    ax = canvas(3.6, 3.4)
    r = 1.0
    circ(ax, _O, r)
    angs = [235, 330, 60, 150]
    T = [onc(_O, r, a) for a in angs]
    def tl(a):
        p = onc(_O, r, a); d = np.array([-math.sin(math.radians(a)), math.cos(math.radians(a))])
        return p, p + d
    L = [tl(a) for a in angs]
    V = [inter(*L[i], *L[(i + 1) % 4]) for i in range(4)]
    poly(ax, V)
    cols = [GIVEN, GOAL, KEY, AUX]
    for i in range(4):
        # vertex V[i] lies between tangency T[i] and T[i+1]
        seg(ax, V[i], T[i], c=cols[i], lw=3); seg(ax, V[i], T[(i + 1) % 4], c=cols[i], lw=3)
    for p in T:
        dot(ax, p, s=10)
    names = 'ABCD'
    for i, p in enumerate(V):
        dot(ax, p); lab(ax, p, f'${names[i]}$', tuple(10 * (p / np.linalg.norm(p))))


# ---------------------------------------------------------------- G18 special points
@fig('G18-t1')
def _():  # centroid
    ax = canvas(3.8, 3.0)
    A, B, C = P(0, 0), P(3.6, 0), P(1.0, 2.6)
    G = (A + B + C) / 3
    poly(ax, (A, B, C))
    Ma, Mb, Mc = (B + C) / 2, (A + C) / 2, (A + B) / 2
    for X, M in ((A, Ma), (B, Mb), (C, Mc)):
        seg(ax, X, M, c=GIVEN)
    seg(ax, Ma, Mb, c=AUX, ls='--')
    ticks(ax, A, G, 2, c=GOAL); ticks(ax, G, Ma, 1, c=GOAL)
    pts(ax, A=(A, (-8, -8)), B=(B, (8, -8)), C=(C, (0, 10)), G=(G, (10, -2)),
        **{'M_a': (Ma, (10, 4)), 'M_b': (Mb, (-12, 4))})


@fig('G18-t2')
def _():  # orthocenter via anticomplementary triangle
    ax = canvas(4.4, 3.6)
    A, B, C = P(0, 0), P(3.0, 0), P(1.0, 2.0)
    A2, B2, C2 = B + C - A, A + C - B, A + B - C
    poly(ax, (A, B, C)); poly(ax, (A2, B2, C2), c=AUX, ls='--', lw=1.2)
    H = np.linalg.solve(np.array([C - B, C - A]), np.array([(C - B) @ A, (C - A) @ B]))
    for X, Y, Z in ((A, B, C), (B, C, A), (C, A, B)):
        F = foot(X, Y, Z); seg(ax, X, F, c=GOAL, lw=1.6); right(ax, F, Z, X, s=0.12, c=GOAL)
    pts(ax, A=(A, (-10, 4)), B=(B, (10, 4)), C=(C, (-4, 10)), H=(H, (10, 2)))
    for p, nm in ((A2, "A'"), (B2, "B'"), (C2, "C'")):
        dot(ax, p, c=AUX); lab(ax, p, f'${nm}$', (8, 8), c=AUX)


@fig('G18-t3')
def _():  # Euler line
    ax = canvas(4.6, 3.8)
    A, B, C = P(0, 0), P(4.6, 0), P(0.9, 3.1)
    G = (A + B + C) / 3
    def cc(A, B, C):
        d = 2 * (A[0] * (B[1] - C[1]) + B[0] * (C[1] - A[1]) + C[0] * (A[1] - B[1]))
        ux = ((A @ A) * (B[1] - C[1]) + (B @ B) * (C[1] - A[1]) + (C @ C) * (A[1] - B[1])) / d
        uy = ((A @ A) * (C[0] - B[0]) + (B @ B) * (A[0] - C[0]) + (C @ C) * (B[0] - A[0])) / d
        return P(ux, uy)
    O = cc(A, B, C)
    H = A + B + C - 2 * O
    poly(ax, (A, B, C))
    line(ax, O, H, -0.4, 1.3, c=GOAL, lw=1.6)
    M = (B + C) / 2
    seg(ax, O, M, c=AUX, ls='--'); seg(ax, A, H, c=AUX, ls='--')
    for p, nm, cl, d in ((O, 'O', GIVEN, (9, -7)), (G, 'G', KEY, (-10, -6)), (H, 'H', GOAL, (-10, 6))):
        dot(ax, p, c=cl); lab(ax, p, f'${nm}$', d, c=cl)
    pts(ax, A=(A, (-8, -8)), B=(B, (8, -8)), C=(C, (0, 10)), M=(M, (9, 4)))


# ---------------------------------------------------------------- G19 power of a point
@fig('G19-t1')
def _():  # intersecting chords
    ax = canvas(3.4, 3.4)
    R = 1.5
    circ(ax, _O, R)
    A, B = onc(_O, R, 160), onc(_O, R, 350)
    C, D = onc(_O, R, 75), onc(_O, R, 245)
    X = inter(A, B, C, D)
    seg(ax, A, B, c=GIVEN); seg(ax, C, D, c=GOAL)
    seg(ax, A, C, c=AUX, ls='--'); seg(ax, D, B, c=AUX, ls='--')
    arc(ax, A, B, C, r=0.4, c=KEY); arc(ax, D, B, C, r=0.4, c=KEY)
    pts(ax, A=(A, (-9, 2)), B=(B, (9, 0)), C=(C, (2, 10)), D=(D, (-4, -10)), P=(X, (10, 6)))


@fig('G19-t2')
def _():  # secant-tangent
    ax = canvas(4.6, 3.2)
    R = 1.2
    circ(ax, _O, R)
    Pp = P(3.2, 0.2)
    d = np.linalg.norm(Pp)
    base = math.degrees(math.atan2(Pp[1], Pp[0]))
    th = math.degrees(math.acos(R / d))
    T = onc(_O, R, base + th)
    # secant through P at some angle
    u = np.array([math.cos(math.radians(195)), math.sin(math.radians(195))])
    # solve |P + t u| = R
    bq = 2 * Pp @ u; cq = Pp @ Pp - R * R
    t1 = (-bq - math.sqrt(bq * bq - 4 * cq)) / 2; t2 = (-bq + math.sqrt(bq * bq - 4 * cq)) / 2
    A, B = Pp + t1 * u, Pp + t2 * u
    seg(ax, Pp, T, c=GOAL, lw=2.2); seg(ax, Pp, B, c=GIVEN, lw=2.2)
    seg(ax, _O, T, c=AUX, ls='--'); seg(ax, _O, Pp, c=AUX, ls='--')
    right(ax, T, Pp, _O, s=0.13, c=AUX)
    pts(ax, P=(Pp, (10, 0)), T=(T, (0, 10)), A=(A, (4, -11)), B=(B, (-10, -4)), O=(_O, (-8, 6)))


# ---------------------------------------------------------------- G20 areas
@fig('G20-t1')
def _():  # parallelogram -> rectangle
    ax = canvas(4.6, 2.2)
    A, B, C, D = P(0, 0), P(3.0, 0), P(3.9, 1.6), P(0.9, 1.6)
    poly(ax, (A, B, C, D), fill=GIVEN, alpha=0.08)
    H, H2 = P(0.9, 0), P(3.9, 0)
    ax.fill(*zip(A, H, D), color=GOAL, alpha=0.25); ax.fill(*zip(B, H2, C), color=GOAL, alpha=0.25, hatch='//')
    seg(ax, D, H, c=AUX, ls='--'); seg(ax, B, H2, c=AUX, ls='--'); seg(ax, H2, C, c=AUX, ls='--')
    right(ax, H, B, D, s=0.13); right(ax, H2, C, A, s=0.13)
    lab(ax, (D + H) / 2, '$h$', (8, 0), c=AUX); lab(ax, (A + B) / 2, '$a$', (0, -10), c=GIVEN)
    pts(ax, A=(A, (-8, -8)), B=(B, (0, -11)), C=(C, (8, 8)), D=(D, (-8, 8)))


@fig('G20-t2')
def _():  # triangle area, incircle r*s
    ax = canvas(3.8, 3.2)
    A, B, C = P(0, 0), P(3.4, 0), P(1.2, 2.5)
    a, b, c = np.linalg.norm(B - C), np.linalg.norm(A - C), np.linalg.norm(A - B)
    I = (a * A + b * B + c * C) / (a + b + c)
    r = abs(I[1])
    poly(ax, (A, B, C))
    circ(ax, I, r, c=AUX, ls='--', lw=1.2)
    cols = [GIVEN, GOAL, KEY]
    for (X, Y), cl in zip(((A, B), (B, C), (C, A)), cols):
        ax.fill(*zip(I, X, Y), color=cl, alpha=0.12)
        F = foot(I, X, Y); seg(ax, I, F, c=cl, lw=1.4)
    lab(ax, I + P(0.08, -r / 2), '$r$', (6, 0), c=GIVEN)
    pts(ax, A=(A, (-8, -8)), B=(B, (8, -8)), C=(C, (0, 10)), I=(I, (8, 6)))
