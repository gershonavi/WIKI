# Geometry lessons G05-G08

def _iso(h=2.6, w=1.5):
    return P(0, h), P(-w, 0), P(w, 0)   # A apex, B, C


@fig('G05-t1')
def _():  # bisector from apex, SAS
    ax = canvas(3.6, 3.0)
    A, B, C = _iso()
    D = P(0, 0)
    poly(ax, (A, B, D), fill=GIVEN, alpha=0.08); poly(ax, (A, D, C), fill=AUX, alpha=0.08)
    seg(ax, A, D, c=AUX, ls='--')
    ticks(ax, A, B, 1); ticks(ax, A, C, 1)
    arc(ax, A, B, D, r=0.55, c=GIVEN); arc(ax, A, D, C, r=0.55, c=GIVEN)
    arc(ax, B, C, A, r=0.4, c=GOAL); arc(ax, C, A, B, r=0.4, c=GOAL)
    pts(ax, A=(A, (0, 10)), B=(B, (-8, -8)), C=(C, (8, -8)), D=(D, (0, -11)))


@fig('G05-t1b')
def _():  # Pappus: ABC and ACB
    ax = canvas(5.4, 2.8)
    A, B, C = _iso()
    A2, B2, C2 = A + P(4, 0), B + P(4, 0), C + P(4, 0)
    for (X, Y, Z), nm in (((A, B, C), ('A', 'B', 'C')), ((A2, C2, B2), ('A', 'C', 'B'))):
        poly(ax, (X, Y, Z), fill=GIVEN, alpha=0.06)
        ticks(ax, X, Y, 1); ticks(ax, X, Z, 2)
        arc(ax, X, Y, Z, r=0.45, c=GIVEN)
        arc(ax, Y, Z, X, r=0.4, c=GOAL) if Y[0] < Z[0] else arc(ax, Y, X, Z, r=0.4, c=GOAL)
    pts(ax, A=(A, (0, 10)), B=(B, (-8, -8)), C=(C, (8, -8)))
    lab(ax, A2, '$A$', (0, 10)); lab(ax, B2, '$C$', (-8, -8)); lab(ax, C2, '$B$', (8, -8))
    for p in (A2, B2, C2):
        dot(ax, p)
    lab(ax, P(2, -0.65), r'$\triangle ABC \;\cong\; \triangle ACB$', c=GOAL, size=11)


@fig('G05-t2')
def _():  # special segment
    ax = canvas(3.6, 3.0)
    A, B, C = _iso()
    D = P(0, 0)
    poly(ax, (A, B, C))
    seg(ax, A, D, c=GOAL, lw=2.4)
    ticks(ax, A, B, 1); ticks(ax, A, C, 1)
    ticks(ax, B, D, 2, c=GOAL); ticks(ax, D, C, 2, c=GOAL)
    arc(ax, A, B, D, r=0.55, c=GOAL); arc(ax, A, D, C, r=0.55, c=GOAL)
    right(ax, D, C, A, c=GOAL)
    pts(ax, A=(A, (0, 10)), B=(B, (-8, -8)), C=(C, (8, -8)), D=(D, (0, -11)))


@fig('G05-x1')
def _():
    ax = canvas(3.6, 3.0)
    A, B, C = _iso(2.8, 1.1)
    poly(ax, (A, B, C)); ticks(ax, A, B); ticks(ax, A, C)
    arc(ax, A, B, C, r=0.6, c=GIVEN, text='$40°$', tr=0.95)
    arc(ax, B, C, A, r=0.35, c=GOAL, text='$?$', tr=0.65)
    pts(ax, A=(A, (0, 10)), B=(B, (-8, -8)), C=(C, (8, -8)))


@fig('G05-x2')
def _():  # isosceles with extended base, exterior angle
    ax = canvas(4.4, 2.8)
    A, B, C = _iso(2.2, 1.3)
    E = C + P(1.3, 0)
    poly(ax, (A, B, C)); seg(ax, C, E, c=AUX, ls='--')
    ticks(ax, A, B); ticks(ax, A, C)
    arc(ax, C, E, A, r=0.45, c=GIVEN, text='$115°$', tr=0.85)
    arc(ax, A, B, C, r=0.45, c=GOAL, text='$?$', tr=0.8)
    pts(ax, A=(A, (0, 10)), B=(B, (-8, -8)), C=(C, (0, -11)), E=(E, (8, -8)))


# ---------------------------------------------------------------- G06 congruence
@fig('G06-t1')
def _():  # ASA from SAS
    ax = canvas(5.6, 2.8)
    A, B, C = P(0, 0), P(2.4, 0), P(0.9, 1.9)
    D = P(3.3, 0); E, F = D + (B - A), D + (C - A)
    Cp = A + (C - A) * 1.25
    poly(ax, (A, B, C)); poly(ax, (D, E, F))
    seg(ax, C, Cp, c=AUX, ls='--'); seg(ax, B, Cp, c=AUX, ls='--')
    for X, Y, Z in ((A, B, C), (D, E, F)):
        seg(ax, X, Y, c=GIVEN, lw=2.6); ticks(ax, X, Y, 1)
        arc(ax, X, Y, Z, r=0.4, c=GIVEN); arc(ax, Y, Z, X, r=0.35, c=GIVEN, n=2)
    pts(ax, A=(A, (-8, -8)), B=(B, (8, -8)), C=(C, (-10, 2)), D=(D, (-8, -8)), E=(E, (8, -8)), F=(F, (-6, 8)))
    dot(ax, Cp, c=AUX); lab(ax, Cp, "$C'$", (-8, 8), c=AUX)


@fig('G06-t2')
def _():  # converse of isosceles (Euclid I.6)
    ax = canvas(3.8, 3.0)
    B, C = P(0, 0), P(3, 0)
    A = P(1.5, 2.4)
    D = B + (A - B) * 0.72
    poly(ax, (A, B, C))
    seg(ax, D, C, c=AUX, ls='--')
    arc(ax, B, C, A, r=0.45, c=GIVEN); arc(ax, C, A, B, r=0.45, c=GIVEN)
    arc(ax, C, D, B, r=0.7, c=KEY, fill=False)
    ticks(ax, B, D, 1, c=AUX); ticks(ax, A, C, 1, c=AUX)
    pts(ax, A=(A, (0, 10)), B=(B, (-8, -8)), C=(C, (8, -8)), D=(D, (-9, 4)))


@fig('G06-t3')
def _():  # SSS kite proof
    ax = canvas(3.6, 3.4)
    A, B = P(0, 0), P(3, 0)
    C = P(1.1, 1.8)
    F = P(1.1, -1.8)
    poly(ax, (A, B, C), fill=GIVEN, alpha=0.06); poly(ax, (A, B, F), fill=AUX, alpha=0.06)
    seg(ax, C, F, c=AUX, ls='--')
    ticks(ax, A, C, 1); ticks(ax, A, F, 1); ticks(ax, B, C, 2); ticks(ax, B, F, 2)
    arc(ax, C, A, F, r=0.45, c=KEY, fill=True) if False else None
    arc(ax, C, F, A, r=0.45, c=KEY); arc(ax, F, A, C, r=0.45, c=KEY)
    arc(ax, C, B, F, r=0.32, c=GOAL, n=2); arc(ax, F, C, B, r=0.32, c=GOAL, n=2)
    pts(ax, A=(A, (-9, 0)), B=(B, (9, 0)), C=(C, (0, 10)), **{"F'": (F, (0, -11))})


@fig('G06-t4')
def _():  # median to base
    ax = canvas(3.6, 3.0)
    A, B, C = _iso()
    D = P(0, 0)
    poly(ax, (A, B, C))
    seg(ax, A, D, c=GIVEN, lw=2.2)
    ticks(ax, A, B, 1); ticks(ax, A, C, 1); ticks(ax, B, D, 2); ticks(ax, D, C, 2)
    arc(ax, A, B, D, r=0.55, c=GOAL); arc(ax, A, D, C, r=0.55, c=GOAL)
    right(ax, D, C, A, c=GOAL)
    pts(ax, A=(A, (0, 10)), B=(B, (-8, -8)), C=(C, (8, -8)), D=(D, (0, -11)))


@fig('G06-x1')
def _():  # two triangles sharing side, ASA
    ax = canvas(4.4, 2.8)
    A, B = P(0, 1.2), P(3.6, 1.2)
    C, D = P(1.6, 2.6), P(1.6, -0.2)
    poly(ax, (A, C, B)); poly(ax, (A, D, B)); seg(ax, A, B, c=GIVEN, lw=1.4)
    arc(ax, A, B, C, r=0.5, c=GIVEN); arc(ax, A, D, B, r=0.5, c=GIVEN)
    arc(ax, B, C, A, r=0.45, c=GIVEN, n=2); arc(ax, B, A, D, r=0.45, c=GIVEN, n=2)
    seg(ax, A, C, c=GOAL, lw=2.4); seg(ax, A, D, c=GOAL, lw=2.4)
    pts(ax, A=(A, (-9, 0)), B=(B, (9, 0)), C=(C, (0, 10)), D=(D, (0, -11)))


@fig('G06-x2')
def _():  # SSS: kite diagonal bisects
    ax = canvas(3.6, 3.2)
    A, C = P(0, 1.4), P(3.4, 1.4)
    B, D = P(1.1, 2.8), P(1.1, 0)
    poly(ax, (A, B, C, D)); seg(ax, A, C, c=AUX, ls='--')
    ticks(ax, A, B, 1); ticks(ax, A, D, 1); ticks(ax, C, B, 2); ticks(ax, C, D, 2)
    arc(ax, A, C, B, r=0.5, c=GOAL); arc(ax, A, D, C, r=0.5, c=GOAL)
    pts(ax, A=(A, (-9, 0)), B=(B, (0, 10)), C=(C, (9, 0)), D=(D, (0, -11)))


# ---------------------------------------------------------------- G07 inequalities
@fig('G07-t1')
def _():  # Euclid I.16
    ax = canvas(5.0, 3.0)
    A, B, C = P(0.9, 2.2), P(0, 0), P(3.0, 0)
    M = (A + C) / 2
    E = M + (M - B)
    D = C + P(1.4, 0)
    poly(ax, (A, B, C))
    seg(ax, C, D, c=INK, ls='--', lw=1.2)
    seg(ax, B, E, c=AUX, ls='--'); seg(ax, C, E, c=AUX, ls='--')
    ticks(ax, A, M, 1); ticks(ax, M, C, 1); ticks(ax, B, M, 2, c=AUX); ticks(ax, M, E, 2, c=AUX)
    arc(ax, A, B, C, r=0.4, c=GIVEN, text=r'$\alpha$', tr=0.7) if False else arc(ax, A, B, M, r=0.4, c=GIVEN, text=r'$\alpha$', tr=0.7)
    arc(ax, C, E, A, r=0.45, c=KEY, text=r'$\alpha$', tr=0.75)
    arc(ax, C, D, A, r=0.75, c=GOAL, fill=False)
    pts(ax, A=(A, (-4, 10)), B=(B, (-8, -8)), C=(C, (0, -11)), M=(M, (-11, 0)), E=(E, (8, 6)), D=(D, (8, -8)))


@fig('G07-t3')
def _():  # larger side, larger angle
    ax = canvas(4.4, 2.8)
    A, B, C = P(0.8, 2.3), P(0, 0), P(3.6, 0)
    poly(ax, (A, B, C))
    D = A + (C - A) * (np.linalg.norm(B - A) / np.linalg.norm(C - A))
    seg(ax, B, D, c=AUX, ls='--')
    ticks(ax, A, B, 1); ticks(ax, A, D, 1)
    arc(ax, B, C, D, r=0.55, c=KEY, fill=False)
    arc(ax, B, C, A, r=0.4, c=GOAL)
    arc(ax, D, A, B, r=0.3, c=KEY)
    arc(ax, C, A, B, r=0.5, c=GIVEN)
    pts(ax, A=(A, (0, 10)), B=(B, (-8, -8)), C=(C, (8, -8)), D=(D, (6, 8)))


@fig('G07-t5')
def _():  # triangle inequality, Euclid
    ax = canvas(4.4, 3.2)
    B, C = P(0, 0), P(3.4, 0)
    A = P(1.3, 1.6)
    D = A + (A - B) / np.linalg.norm(A - B) * np.linalg.norm(A - C)
    poly(ax, (A, B, C))
    seg(ax, A, D, c=AUX, ls='--'); seg(ax, C, D, c=AUX, ls='--')
    ticks(ax, A, C, 1); ticks(ax, A, D, 1, c=AUX)
    arc(ax, D, B, C, r=0.4, c=KEY); arc(ax, C, D, A, r=0.45, c=KEY)
    arc(ax, C, D, B, r=0.7, c=GOAL, fill=False)
    pts(ax, A=(A, (-10, 2)), B=(B, (-8, -8)), C=(C, (8, -8)), D=(D, (-4, 10)))


@fig('G07-t6')
def _():  # SSA
    ax = canvas(4.6, 2.8)
    B = P(0, 0); A = P(1.2, 2.0)
    C, C2 = P(3.8, 0), P(1.0, 0)
    r = np.linalg.norm(A - C)
    seg(ax, B, C); seg(ax, A, B); seg(ax, A, C)
    seg(ax, A, C2, c=AUX, ls='--')
    arc(ax, B, C, A, r=0.45, c=GIVEN)
    ticks(ax, A, C, 2); ticks(ax, A, C2, 2, c=AUX)
    pts(ax, A=(A, (0, 10)), B=(B, (-8, -8)), C=(C, (8, -8)), **{"C'": (C2, (0, -11))})


@fig('G07-x1')
def _():
    ax = canvas(4.2, 2.6)
    A, B, C = P(0.8, 2.0), P(0, 0), P(3.6, 0)
    poly(ax, (A, B, C))
    arc(ax, A, B, C, r=0.4, c=GIVEN, text='$85°$', tr=0.7)
    arc(ax, B, C, A, r=0.45, c=GIVEN, text='$60°$', tr=0.8)
    pts(ax, A=(A, (0, 10)), B=(B, (-8, -8)), C=(C, (8, -8)))


# ---------------------------------------------------------------- G08 loci
@fig('G08-t1')
def _():
    ax = canvas(4.0, 3.0)
    A, B = P(0, 0), P(3, 0)
    M = (A + B) / 2
    X = P(1.5, 2.1)
    seg(ax, A, B); line(ax, M, X, -0.25, 1.15, c=GIVEN)
    seg(ax, X, A, c=GOAL); seg(ax, X, B, c=GOAL)
    ticks(ax, A, M, 1); ticks(ax, M, B, 1)
    ticks(ax, X, A, 2, c=GOAL); ticks(ax, X, B, 2, c=GOAL)
    right(ax, M, B, X, c=GIVEN)
    pts(ax, A=(A, (-8, -8)), B=(B, (8, -8)), M=(M, (8, -10)), X=(X, (10, 4)))


@fig('G08-t3')
def _():
    ax = canvas(3.8, 3.6)
    A, B, C = P(0, 0), P(3.2, 0), P(1.1, 2.4)
    # circumcenter
    def cc(A, B, C):
        d = 2 * (A[0] * (B[1] - C[1]) + B[0] * (C[1] - A[1]) + C[0] * (A[1] - B[1]))
        ux = ((A @ A) * (B[1] - C[1]) + (B @ B) * (C[1] - A[1]) + (C @ C) * (A[1] - B[1])) / d
        uy = ((A @ A) * (C[0] - B[0]) + (B @ B) * (A[0] - C[0]) + (C @ C) * (B[0] - A[0])) / d
        return P(ux, uy)
    O = cc(A, B, C)
    R = np.linalg.norm(A - O)
    circ(ax, O, R, c=GOAL, ls='--', lw=1.2)
    poly(ax, (A, B, C))
    for X, Y in ((A, B), (B, C), (C, A)):
        M = (X + Y) / 2
        seg(ax, M, O, c=AUX, ls='--'); right(ax, M, Y, O, s=0.16, c=AUX)
    for X in (A, B, C):
        seg(ax, O, X, c=GOAL, lw=1.2)
    pts(ax, A=(A, (-8, -8)), B=(B, (8, -8)), C=(C, (0, 10)), O=(O, (10, 4)))


@fig('G08-t4')
def _():
    ax = canvas(4.2, 2.8)
    O = P(0, 0); A, B = onc(O, 4, 0), onc(O, 4, 50)
    X = onc(O, 2.8, 25)
    seg(ax, O, A); seg(ax, O, B); seg(ax, O, X, c=GIVEN, ls='--')
    F1, F2 = foot(X, O, A), foot(X, O, B)
    seg(ax, X, F1, c=GOAL); seg(ax, X, F2, c=GOAL)
    right(ax, F1, A, X, s=0.18); right(ax, F2, X, O, s=0.18)
    arc(ax, O, A, X, r=0.8, c=GIVEN); arc(ax, O, X, B, r=0.7, c=GIVEN)
    ticks(ax, X, F1, 1, c=GOAL); ticks(ax, X, F2, 1, c=GOAL)
    pts(ax, O=(O, (-8, -6)), X=(X, (10, 2)), E=(F1, (0, -11)), F=(F2, (-8, 6)))


@fig('G08-t6')
def _():
    ax = canvas(3.8, 3.2)
    A, B, C = P(0, 0), P(3.4, 0), P(1.2, 2.5)
    a, b, c = np.linalg.norm(B - C), np.linalg.norm(A - C), np.linalg.norm(A - B)
    I = (a * A + b * B + c * C) / (a + b + c)
    r = abs(I[1])
    poly(ax, (A, B, C))
    circ(ax, I, r, c=GOAL, ls='--', lw=1.2)
    for X in (A, B, C):
        seg(ax, X, I, c=AUX, ls='--')
    for X, Y in ((A, B), (B, C), (C, A)):
        F = foot(I, X, Y); seg(ax, I, F, c=GOAL, lw=1.2)
    pts(ax, A=(A, (-8, -8)), B=(B, (8, -8)), C=(C, (0, 10)), I=(I, (10, 6)))


@fig('G08-x1')
def _():
    ax = canvas(4.0, 2.8)
    A, B, C = P(0, 0), P(3.6, 0), P(2.4, 2.2)
    poly(ax, (A, B, C))
    M = (A + C) / 2
    nrm = np.array([-(C - A)[1], (C - A)[0]])
    D = inter(M, M + nrm, A, B)
    seg(ax, M, D, c=GIVEN); seg(ax, C, D, c=AUX, ls='--')
    right(ax, M, C, D, s=0.16, c=GIVEN)
    ticks(ax, A, M, 1); ticks(ax, M, C, 1)
    pts(ax, A=(A, (-8, -8)), B=(B, (8, -8)), C=(C, (0, 10)), D=(D, (0, -11)), M=(M, (-9, 6)))
