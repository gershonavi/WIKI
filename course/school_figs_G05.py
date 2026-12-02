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
