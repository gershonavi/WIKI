# Geometry lessons G01-G04.  Executed inside school_figures.py (helpers are in scope).

@fig('G01-a1')
def _():  # segment addition
    ax = canvas(4.6, 1.2)
    A, B, C = P(0, 0), P(1.6, 0), P(4, 0)
    seg(ax, A, B, c=GIVEN, lw=3); seg(ax, B, C, c=AUX, lw=3)
    pts(ax, A=(A, (0, -12)), B=(B, (0, -12)), C=(C, (0, -12)))
    lab(ax, (A + B) / 2, '$AB$', (0, 12), c=GIVEN); lab(ax, (B + C) / 2, '$BC$', (0, 12), c=AUX)
    lab(ax, C, '$AB+BC=AC$', (-40, 26), c=GOAL)
    ax.set_ylim(-0.5, 0.7)


@fig('G01-a2')
def _():  # angle addition
    ax = canvas(3.6, 2.6)
    O, A, B, C = P(0, 0), P(3, 0), P(2.3, 1.5), P(0.6, 2.6)
    for X in (A, B, C):
        seg(ax, O, X)
    arc(ax, O, A, B, r=0.8, c=GIVEN, text=r'$\alpha$')
    arc(ax, O, B, C, r=0.6, c=AUX, text=r'$\beta$')
    arc(ax, O, A, C, r=1.25, c=GOAL, fill=False, text=r'$\alpha+\beta$', tr=1.55)
    pts(ax, O=(O, (-8, -8)), A=(A, (8, -6)), B=(B, (8, 4)), C=(C, (6, 6)))


@fig('G01-a3')
def _():  # SAS axiom
    ax = canvas(5.6, 2.2)
    A, B, C = P(0, 0), P(2.2, 0), P(0.7, 1.5)
    D = P(3.2, 0); E, F = D + (B - A), D + (C - A)
    for T, cl in (((A, B, C), GIVEN), ((D, E, F), GIVEN)):
        poly(ax, T)
    for X, Y, Z in ((A, B, C), (D, E, F)):
        seg(ax, X, Y, c=GIVEN, lw=2.6); seg(ax, X, Z, c=GIVEN, lw=2.6)
        ticks(ax, X, Y, 1); ticks(ax, X, Z, 2)
        arc(ax, X, Y, Z, r=0.35)
        seg(ax, Y, Z, c=GOAL, lw=2.6)
    pts(ax, A=(A, (-8, -8)), B=(B, (8, -8)), C=(C, (-6, 8)), D=(D, (-8, -8)), E=(E, (8, -8)), F=(F, (-6, 8)))


@fig('G01-a4')
def _():  # Playfair
    ax = canvas(4.6, 2.2)
    seg(ax, P(-0.2, 0), P(4.2, 0), c=GIVEN)
    Pp = P(1.8, 1.3)
    seg(ax, P(-0.2, 1.3), P(4.2, 1.3), c=GOAL)
    seg(ax, P(-0.2, 1.05), P(4.2, 1.55), c=GR, ls='--', lw=1.2)
    pts(ax, P=(Pp, (0, 10)))
    lab(ax, P(4.2, 0), '$\\ell$', (10, 0), c=GIVEN); lab(ax, P(4.2, 1.3), '$m$', (10, 0), c=GOAL)


@fig('G01-x1')
def _():
    ax = canvas(4.6, 1.1)
    A, M, B = P(0, 0), P(1.5, 0), P(4, 0)
    seg(ax, A, B); pts(ax, A=(A, (0, -12)), M=(M, (0, -12)), B=(B, (0, -12)))
    lab(ax, (A + M) / 2, '$x$', (0, 10), c=GIVEN); lab(ax, (M + B) / 2, '$2x+1$', (0, 10), c=GIVEN)
    ax.set_ylim(-0.45, 0.5)


@fig('G01-x2')
def _():
    ax = canvas(3.6, 2.4)
    O = P(0, 0); A, B, C = onc(O, 3, 0), onc(O, 3, 50), onc(O, 3, 125)
    for X in (A, B, C):
        seg(ax, O, X)
    arc(ax, O, A, B, r=0.7, c=GIVEN, text='$50°$')
    arc(ax, O, B, C, r=0.55, c=GOAL, text='$?$')
    pts(ax, O=(O, (0, -10)), A=(A, (8, 0)), B=(B, (6, 6)), C=(C, (-6, 6)))


# ---------------------------------------------------------------- G02
def _adj(ax, deg=58, show=True):
    A, O, B = P(-2, 0), P(0, 0), P(2, 0)
    C = onc(O, 2, deg)
    seg(ax, A, B); seg(ax, O, C)
    pts(ax, A=(A, (0, -11)), O=(O, (0, -11)), B=(B, (0, -11)), C=(C, (6, 6)))
    return A, O, B, C


@fig('G02-t1')
def _():
    ax = canvas(4.2, 2.2)
    A, O, B, C = _adj(ax)
    arc(ax, O, B, C, r=0.55, c=GIVEN, text=r'$\alpha$')
    arc(ax, O, C, A, r=0.45, c=GOAL, text=r'$\beta$')
    lab(ax, P(0, -0.75), r'$\alpha+\beta=180°$', c=GOAL)


@fig('G02-t2')
def _():
    ax = canvas(4.2, 2.8)
    O = P(0, 0)
    A, A2, B, B2 = onc(O, 2, 25), onc(O, 2, 205), onc(O, 2, 120), onc(O, 2, 300)
    seg(ax, A2, A); seg(ax, B2, B)
    arc(ax, O, A, B, r=0.5, c=GIVEN, text='$1$')
    arc(ax, O, B, A2, r=0.4, c=KEY, text='$2$')
    arc(ax, O, A2, B2, r=0.5, c=GOAL, text='$3$')
    pts(ax, O=(O, (10, -4)), A=(A, (6, 6)), B=(B, (-6, 6)), C=(A2, (-6, -6)), D=(B2, (6, -6)))


@fig('G02-t3')
def _():  # bisectors of adjacent angles are perpendicular
    ax = canvas(4.2, 2.4)
    A, O, B, C = _adj(ax, 64)
    K = onc(O, 1.8, 32); L = onc(O, 1.8, 122)
    seg(ax, O, K, c=AUX, ls='--'); seg(ax, O, L, c=AUX, ls='--')
    arc(ax, O, B, K, r=0.6, c=GIVEN, n=1); arc(ax, O, K, C, r=0.6, c=GIVEN, n=1)
    arc(ax, O, C, L, r=0.5, c=KEY, n=2); arc(ax, O, L, A, r=0.5, c=KEY, n=2)
    right(ax, O, K, L, c=GOAL, s=0.25)
    pts(ax, K=(K, (8, 2)), L=(L, (-6, 6)))


@fig('G02-x1')
def _():
    ax = canvas(4.2, 2.2)
    A, O, B, C = _adj(ax, 70)
    arc(ax, O, B, C, r=0.55, c=GIVEN, text='$2x$')
    arc(ax, O, C, A, r=0.45, c=GIVEN, text='$3x+30°$', tr=1.0)


@fig('G02-x2')
def _():
    ax = canvas(4.2, 2.8)
    O = P(0, 0)
    A, A2, B, B2 = onc(O, 2, 15), onc(O, 2, 195), onc(O, 2, 105), onc(O, 2, 285)
    seg(ax, A2, A); seg(ax, B2, B)
    arc(ax, O, A, B, r=0.5, c=GIVEN, text='$4x$')
    arc(ax, O, A2, B2, r=0.5, c=GIVEN, text='$x+60°$', tr=1.05)
    arc(ax, O, B, A2, r=0.4, c=GOAL, text='$?$')


# ---------------------------------------------------------------- G03 parallel lines
def _par(ax, deg=60, y=1.6):
    l1a, l1b = P(-0.3, 0), P(4.3, 0)
    l2a, l2b = P(-0.3, y), P(4.3, y)
    seg(ax, l1a, l1b); seg(ax, l2a, l2b)
    X = P(1.6, 0); Y = X + P(y / math.tan(math.radians(deg)), y)
    line(ax, X, Y, -0.45, 1.45)
    lab(ax, l1b, '$a$', (10, 0)); lab(ax, l2b, '$b$', (10, 0))
    return X, Y, P(4, 0), P(4, y), P(0, 0), P(0, y)


@fig('G03-t1')
def _():  # corresponding angles
    ax = canvas(4.6, 2.6)
    X, Y, R1, R2, L1, L2 = _par(ax)
    arrows(ax, P(2.9, 0), P(3.9, 0)); arrows(ax, P(2.9, 1.6), P(3.9, 1.6))
    arc(ax, X, R1, Y, r=0.4, c=GIVEN, text=r'$\alpha$')
    arc(ax, Y, R2, Y + (Y - X), r=0.4, c=GOAL, text=r'$\alpha$')
    pts(ax, X=(X, (-4, -11)), Y=(Y, (-10, 6)))


@fig('G03-t1b')
def _():  # proof by uniqueness of parallel
    ax = canvas(4.6, 2.6)
    X, Y, R1, R2, L1, L2 = _par(ax)
    d = np.array([math.cos(math.radians(8)), math.sin(math.radians(8))])
    seg(ax, Y - 2.2 * d, Y + 2.6 * d, c=AUX, ls='--')
    lab(ax, Y + 2.6 * d, "$b'$", (10, 2), c=AUX)
    arc(ax, X, R1, Y, r=0.4, c=GIVEN, text=r'$\alpha$')
    arc(ax, Y, Y + d, Y + (Y - X), r=0.45, c=AUX, text=r'$\alpha$')
    pts(ax, X=(X, (-4, -11)), Y=(Y, (-12, 4)))


@fig('G03-t2')
def _():  # alternate angles
    ax = canvas(4.6, 2.6)
    X, Y, R1, R2, L1, L2 = _par(ax)
    arrows(ax, P(2.9, 0), P(3.9, 0)); arrows(ax, P(2.9, 1.6), P(3.9, 1.6))
    arc(ax, X, R1, Y, r=0.4, c=GIVEN, text='$1$')
    arc(ax, Y, X, L2, r=0.4, c=GOAL, text='$2$')
    arc(ax, Y, R2, Y + (Y - X), r=0.35, c=KEY, text='$3$')
    pts(ax, X=(X, (-4, -11)), Y=(Y, (6, 9)))


@fig('G03-t3')
def _():  # co-interior angles
    ax = canvas(4.6, 2.6)
    X, Y, R1, R2, L1, L2 = _par(ax)
    arrows(ax, P(2.9, 0), P(3.9, 0)); arrows(ax, P(2.9, 1.6), P(3.9, 1.6))
    arc(ax, X, R1, Y, r=0.4, c=GIVEN, text=r'$\alpha$')
    arc(ax, Y, X, R2, r=0.4, c=GOAL, text=r'$\beta$', tr=0.75)
    pts(ax, X=(X, (-4, -11)), Y=(Y, (-8, 8)))


@fig('G03-x1')
def _():
    ax = canvas(4.6, 2.6)
    X, Y, R1, R2, L1, L2 = _par(ax, 55)
    arrows(ax, P(2.9, 0), P(3.9, 0)); arrows(ax, P(2.9, 1.6), P(3.9, 1.6))
    arc(ax, X, Y, L1, r=0.4, c=GIVEN, text='$125°$', tr=0.8)
    arc(ax, Y, X, R2, r=0.35, c=GOAL, text='$x$')
    arc(ax, Y, R2, Y + (Y - X), r=0.35, c=GOAL, text='$y$')


@fig('G03-x2')
def _():  # zigzag angle
    ax = canvas(4.4, 2.8)
    seg(ax, P(0, 0), P(4, 0)); seg(ax, P(0, 2.2), P(4, 2.2))
    arrows(ax, P(3, 0), P(3.8, 0)); arrows(ax, P(3, 2.2), P(3.8, 2.2))
    A, E, B = P(0.6, 2.2), P(2.4, 1.0), P(0.9, 0)
    seg(ax, A, E, c=INK); seg(ax, E, B, c=INK)
    seg(ax, E, P(4, 1.0), c=AUX, ls='--')
    arc(ax, A, P(4, 2.2), E, r=0.4, c=GIVEN, text='$40°$', tr=0.8)
    arc(ax, B, E, P(4, 0), r=0.4, c=GIVEN, text='$35°$', tr=0.8)
    arc(ax, E, A, B, r=0.35, c=GOAL, text='$?$')
    pts(ax, A=(A, (-4, 9)), E=(E, (-10, 0)), B=(B, (-4, -10)))


# ---------------------------------------------------------------- G04 angle sum
def _tri():
    return P(0, 0), P(4, 0), P(1.4, 2.4)


@fig('G04-t1')
def _():  # proof A: parallel through C
    ax = canvas(4.6, 2.9)
    A, B, C = _tri()
    poly(ax, (A, B, C), fill=GIVEN, alpha=0.06)
    seg(ax, C + P(-1.6, 0), C + P(2.8, 0), c=AUX, ls='--')
    arc(ax, A, B, C, r=0.5, c=GIVEN, text=r'$\alpha$')
    arc(ax, B, C, A, r=0.5, c=KEY, text=r'$\beta$')
    arc(ax, C, A, B, r=0.42, c=GOAL, text=r'$\gamma$', tr=0.62)
    arc(ax, C, C + P(-1, 0), A, r=0.5, c=GIVEN, text=r'$\alpha$', tr=0.8)
    arc(ax, C, B, C + P(1, 0), r=0.5, c=KEY, text=r'$\beta$', tr=0.8)
    pts(ax, A=(A, (-8, -8)), B=(B, (8, -8)), C=(C, (0, 11)))


@fig('G04-t1b')
def _():  # proof B: extend AB, parallel to AC through B
    ax = canvas(5.2, 2.9)
    A, B, C = _tri()
    poly(ax, (A, B, C), fill=GIVEN, alpha=0.06)
    D = B + P(1.6, 0)
    seg(ax, B, D, c=AUX, ls='--')
    E = B + (C - A) * 0.75
    seg(ax, B, E, c=AUX, ls='--')
    arc(ax, A, B, C, r=0.5, c=GIVEN, text=r'$\alpha$')
    arc(ax, B, C, A, r=0.45, c=KEY, text=r'$\beta$', tr=0.75)
    arc(ax, C, A, B, r=0.42, c=GOAL, text=r'$\gamma$', tr=0.62)
    arc(ax, B, D, E, r=0.5, c=GIVEN, text=r'$\alpha$')
    arc(ax, B, E, C, r=0.6, c=GOAL, text=r'$\gamma$', tr=0.95)
    pts(ax, A=(A, (-8, -8)), B=(B, (0, -11)), C=(C, (0, 11)), D=(D, (6, -9)), E=(E, (6, 6)))


@fig('G04-t2')
def _():  # exterior angle
    ax = canvas(5, 2.9)
    A, B, C = _tri()
    poly(ax, (A, B, C))
    D = B + P(1.4, 0)
    seg(ax, B, D, c=AUX, ls='--')
    arc(ax, A, B, C, r=0.5, c=GIVEN, text=r'$\alpha$')
    arc(ax, C, A, B, r=0.42, c=GIVEN, text=r'$\gamma$', tr=0.65)
    arc(ax, B, D, C, r=0.5, c=GOAL, text=r'$\delta$')
    pts(ax, A=(A, (-8, -8)), B=(B, (0, -11)), C=(C, (0, 11)), D=(D, (6, -9)))


@fig('G04-t3')
def _():  # polygon split into triangles
    ax = canvas(3.8, 3.2)
    V = [onc(P(0, 0), 1.6, a) for a in (270, 335, 25, 95, 160, 215)]
    poly(ax, V, fill=GIVEN, alpha=0.05)
    for k in (2, 3, 4):
        seg(ax, V[0], V[k], c=AUX, ls='--')
    for i, p in enumerate(V):
        dot(ax, p)
    for k, cl in zip(range(4), (GIVEN, KEY, AUX, GOAL)):
        T = (V[0] + V[k + 1] + V[k + 2]) / 3
        lab(ax, T, f'${k + 1}$', c=cl)


@fig('G04-x1')
def _():
    ax = canvas(4.4, 2.6)
    A, B, C = _tri()
    poly(ax, (A, B, C))
    arc(ax, A, B, C, r=0.5, c=GIVEN, text='$x$')
    arc(ax, B, C, A, r=0.5, c=GIVEN, text='$2x$', tr=0.85)
    arc(ax, C, A, B, r=0.42, c=GIVEN, text='$3x$', tr=0.7)
    pts(ax, A=(A, (-8, -8)), B=(B, (8, -8)), C=(C, (0, 11)))


@fig('G04-x2')
def _():
    ax = canvas(4.4, 2.8)
    A, B, C = P(0, 0), P(4, 0), P(2.6, 2.4)
    poly(ax, (A, B, C))
    # bisectors from A and B meeting at I
    a = np.linalg.norm(B - C); b = np.linalg.norm(A - C); c = np.linalg.norm(A - B)
    I = (a * A + b * B + c * C) / (a + b + c)
    seg(ax, A, I, c=AUX, ls='--'); seg(ax, B, I, c=AUX, ls='--')
    arc(ax, C, A, B, r=0.42, c=GIVEN, text='$70°$', tr=0.75)
    arc(ax, I, B, A, r=0.3, c=GOAL, text='$?$', tr=0.55)
    pts(ax, A=(A, (-8, -8)), B=(B, (8, -8)), C=(C, (0, 11)), I=(I, (0, 10)))
