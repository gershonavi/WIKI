# Figures for the exercises, geometry G01-G09 (Gxx-xN)


def _n(ax, p, s, c=INK, size=10):
    ax.plot([p[0]], [p[1]], alpha=0)
    lab(ax, p, s, c=c, size=size)


@fig('G01-y3')
def _():
    ax = canvas(4.4, 1.9)
    for dx, nm in ((0, 'ABC'), (2.6, 'DEF')):
        A = P(dx, 0); B = A + P(1.25, 0); C = A + onc(P(0, 0), 1.75, 40)
        poly(ax, (A, B, C)); seg(ax, A, B, c=GIVEN, lw=2.2); seg(ax, A, C, c=GIVEN, lw=2.2); seg(ax, B, C, c=GOAL, lw=2, ls='--')
        arc(ax, A, B, C, r=0.4, c=GIVEN, text='40°', tr=0.7, size=9)
        lab(ax, (A + B) / 2, '5', (0, -10), c=GIVEN); lab(ax, (A + C) / 2, '7', (-8, 6), c=GIVEN); lab(ax, (B + C) / 2, '?', (10, 0), c=GOAL)
        pts(ax, **{nm[0]: (A, (-8, -6)), nm[1]: (B, (8, -6)), nm[2]: (C, (0, 9))})


@fig('G01-y4')
def _():
    ax = canvas(3.8, 1.6)
    for y, nm in zip((1.2, 0.6, 0.0), ('AB = 5', 'CD = 5', 'EF = 5')):
        x0 = 0.3 if y == 0.6 else 0.0
        seg(ax, P(x0, y), P(x0 + 2.5, y), c=GIVEN, lw=2.2)
        lab(ax, P(x0 + 2.5, y), nm, (30, 0), size=10)
    _n(ax, P(1.4, -0.45), 'אורכים הם מספרים: a=b, b=c ⇒ a=c', c=GOAL, size=9)


@fig('G02-y3')
def _():
    ax = canvas(3.4, 1.8)
    O = P(0, 0); seg(ax, P(-1.6, 0), P(1.6, 0)); seg(ax, O, P(0, 1.5), c=GIVEN, lw=2)
    arc(ax, O, P(1, 0), P(0, 1), r=0.45, c=GOAL, text=r'$\alpha$', tr=0.75)
    arc(ax, O, P(0, 1), P(-1, 0), r=0.45, c=GOAL, text=r'$\alpha$', tr=0.75)
    _n(ax, P(0, -0.4), '2α = 180°  ⇒  α = 90°', c=GOAL)


@fig('G02-y4')
def _():
    ax = canvas(2.8, 2.6)
    O = P(0, 0); seg(ax, P(-1.3, 0), P(1.3, 0)); seg(ax, P(0, -1.2), P(0, 1.2))
    right(ax, O, P(1, 0), P(0, 1), s=0.22, c=GIVEN)
    for a, b in [((0, 1), (-1, 0)), ((-1, 0), (0, -1)), ((0, -1), (1, 0))]:
        right(ax, O, P(*a), P(*b), s=0.22, c=GOAL)
    _n(ax, P(0.75, 0.6), 'נתון', c=GIVEN, size=9)


@fig('G03-y3')
def _():
    ax = canvas(3.8, 2.4)
    a0, a1 = P(-1.6, 1.6), P(2.4, 1.6); b0, b1 = P(-1.6, 0), P(2.4, 0)
    seg(ax, a0, a1, c=GIVEN, lw=1.8); seg(ax, b0, b1, c=GIVEN, lw=1.8); arrows(ax, a0, a1); arrows(ax, b0, b1)
    X, Y = P(0.6, 1.6), P(0, 0)
    line(ax, Y, X, t0=-0.3, t1=1.3, c=INK, lw=1.4)
    # bisectors of the two same-side interior angles (right side)
    angA = math.atan2(Y[1] - X[1], Y[0] - X[0]); bisA = (angA + 0) / 2
    angB = math.atan2(X[1] - Y[1], X[0] - Y[0]); bisB = angB / 2
    dA = np.array([math.cos(bisA), math.sin(bisA)]); dB = np.array([math.cos(bisB), math.sin(bisB)])
    # intersection
    M = np.array([[dA[0], -dB[0]], [dA[1], -dB[1]]]); s = np.linalg.solve(M, Y - X)
    K = X + s[0] * dA
    seg(ax, X, K, c=GOAL, lw=1.8); seg(ax, Y, K, c=GOAL, lw=1.8)
    right(ax, K, X, Y, s=0.15, c=GOAL)
    arc(ax, X, X + (Y - X), a1, r=0.35, c=AUX, text=r'$\alpha$', tr=0.62)
    arc(ax, Y, b1, X, r=0.35, c=AUX, text=r'$\beta$', tr=0.62)
    _n(ax, P(0.4, -0.45), 'α/2 + β/2 = 90°', c=GOAL)


@fig('G04-y3')
def _():
    ax = canvas(3.6, 1.8)
    A, B = P(0, 0), P(3.2, 0)
    seg(ax, A, B)
    seg(ax, A, onc(A, 1.2, 110), c=GOAL, lw=1.6, ls='--'); seg(ax, B, B + onc(P(0, 0), 1.2, 70), c=GOAL, lw=1.6, ls='--')
    arc(ax, A, B, onc(A, 1, 110), r=0.35, c=GOAL, text='>90°', tr=0.7, size=9)
    arc(ax, B, B + onc(P(0, 0), 1, 70), A, r=0.35, c=GOAL, text='>90°', tr=0.7, size=9)
    _n(ax, P(1.6, 1.25), 'הצלעות מתרחקות ולא נפגשות', c=GOAL, size=9)


@fig('G04-y4')
def _():
    ax = canvas(2.8, 2.8)
    O = P(0, 0); V = [onc(O, 1.3, 30 * k) for k in range(12)]
    poly(ax, V, fill=GIVEN, alpha=0.1)
    ext = V[0] + (V[0] - V[11]) * 0.7
    seg(ax, V[0], ext, c=AUX, ls='--')
    arc(ax, V[0], ext, V[1], r=0.3, c=AUX, text='30°', tr=0.55, size=8)
    arc(ax, V[0], V[1], V[11], r=0.22, c=GIVEN, text='150°', tr=-0.55, size=8)
    _n(ax, P(0, -1.6), '12 · 30° = 360°', c=GOAL)


@fig('G05-y3')
def _():
    ax = canvas(2.8, 2.5)
    A, B, C = P(0, 1.6 * math.sqrt(3)), P(-1.6, 0), P(1.6, 0)
    poly(ax, (A, B, C)); ticks(ax, A, B, 1); ticks(ax, A, C, 1); ticks(ax, B, C, 1, c=GOAL)
    arc(ax, A, B, C, r=0.45, c=GIVEN, text='60°', tr=0.8, size=9)
    arc(ax, B, C, A, r=0.4, c=GOAL, text='60°', tr=0.72, size=9); arc(ax, C, A, B, r=0.4, c=GOAL, text='60°', tr=0.72, size=9)
    pts(ax, A=(A, (0, 9)), B=(B, (-8, -6)), C=(C, (8, -6)))


@fig('G05-y4')
def _():
    ax = canvas(3.4, 2.3)
    A, B, C = P(0, 2.0), P(-1.7, 0), P(1.7, 0); D, E = P(-0.7, 0), P(0.7, 0)
    poly(ax, (A, B, C)); ticks(ax, A, B, 1); ticks(ax, A, C, 1)
    seg(ax, A, D, c=GOAL, lw=1.8); seg(ax, A, E, c=GOAL, lw=1.8)
    ticks(ax, B, D, 2, c=GIVEN); ticks(ax, E, C, 2, c=GIVEN)
    poly(ax, (A, B, D), c=GIVEN, fill=GIVEN, alpha=0.12, lw=0); poly(ax, (A, E, C), c=GIVEN, fill=GIVEN, alpha=0.12, lw=0)
    pts(ax, A=(A, (0, 9)), B=(B, (-8, -6)), C=(C, (8, -6)), D=(D, (0, -10)), E=(E, (0, -10)))


@fig('G06-y3')
def _():
    ax = canvas(3.2, 2.6)
    A, B, C = P(0, 2.4), P(-1.2, 0), P(1.2, 0)
    poly(ax, (A, B, C)); ticks(ax, A, B, 1); ticks(ax, A, C, 1)
    def ft(Pp, X, Y):
        d = (Y - X) / np.linalg.norm(Y - X); return X + np.dot(Pp - X, d) * d
    E, F = ft(B, A, C), ft(C, A, B)
    seg(ax, B, E, c=GOAL, lw=1.8); seg(ax, C, F, c=GOAL, lw=1.8)
    right(ax, E, C, B, s=0.12, c=GOAL); right(ax, F, A, C, s=0.12, c=GOAL)
    pts(ax, A=(A, (0, 9)), B=(B, (-8, -6)), C=(C, (8, -6)), E=(E, (8, 2)), F=(F, (-8, 2)))


@fig('G07-y1')
def _():
    ax = canvas(4.0, 1.5)
    seg(ax, P(0, 0), P(4.5, 0), c=GOAL, lw=2.4); lab(ax, P(2.25, 0), '9', (0, -11), c=GOAL)
    seg(ax, P(0, 0), P(1.5, 0.35), c=GIVEN, lw=2); seg(ax, P(4.5, 0), P(2.0, 0.35), c=GIVEN, lw=2)
    lab(ax, P(0.75, 0.18), '3', (0, 9), c=GIVEN); lab(ax, P(3.25, 0.18), '5', (0, 9), c=GIVEN)
    _n(ax, P(1.75, 0.6), 'פער: 3 + 5 = 8 < 9', c=GOAL, size=9)


@fig('G07-y2')
def _():
    ax = canvas(3.2, 2.4)
    A, B, C, D = P(0, 0), P(2.8, 0.2), P(3.1, 2.0), P(0.5, 2.2)
    poly(ax, (A, B, C, D)); seg(ax, A, C, c=GOAL); seg(ax, B, D, c=GOAL)
    O = np.array([[C[0] - A[0], -(D[0] - B[0])], [C[1] - A[1], -(D[1] - B[1])]]); s = np.linalg.solve(O, B - A); Oo = A + s[0] * (C - A)
    poly(ax, (Oo, A, B), c=GIVEN, fill=GIVEN, alpha=0.15, lw=0)
    pts(ax, A=(A, (-8, -6)), B=(B, (8, -6)), C=(C, (8, 4)), D=(D, (-8, 4)), O=(Oo, (0, -12)))


@fig('G07-y3')
def _():
    ax = canvas(3.6, 2.6)
    B, C, A = P(0, 0), P(3.0, 0), P(0.9, 1.6)
    M = (B + C) / 2; E = 2 * M - A
    poly(ax, (A, B, C)); seg(ax, A, E, c=GOAL, lw=1.8); seg(ax, C, E, c=AUX, ls='--', lw=1.6); seg(ax, B, E, c=GR, ls=':', lw=1)
    lab(ax, (A + B) / 2, '7', (-8, 4), c=GIVEN); lab(ax, (A + C) / 2, '5', (8, 4), c=GIVEN); lab(ax, (C + E) / 2, '7', (8, -2), c=AUX)
    ticks(ax, A, M, 1, c=GOAL); ticks(ax, M, E, 1, c=GOAL)
    pts(ax, A=(A, (0, 9)), B=(B, (-8, -4)), C=(C, (8, 4)), M=(M, (-10, -4)), E=(E, (0, -10)))


@fig('G08-y1')
def _():
    ax = canvas(3.6, 2.4)
    l0, l1 = P(-1.8, 0), P(2.0, 0)
    seg(ax, l0, l1, c=INK); lab(ax, l1, 'ℓ', (8, 0))
    A, B = P(-0.6, 1.0), P(1.2, -1.0)
    dot(ax, A, c=GIVEN); dot(ax, B, c=GIVEN)
    Mi = (A + B) / 2; d = B - A; n = np.array([-d[1], d[0]]) / np.linalg.norm(d)
    seg(ax, Mi - 1.3 * n, Mi + 1.3 * n, c=AUX, ls='--')
    t = -Mi[1] / n[1]; X = Mi + t * n
    seg(ax, X, A, c=GOAL, lw=1.2, ls=':'); seg(ax, X, B, c=GOAL, lw=1.2, ls=':'); dot(ax, X, c=GOAL)
    pts(ax, A=(A, (-8, 4)), B=(B, (8, -4)), X=(X, (6, 8)))


@fig('G08-y2')
def _():
    ax = canvas(3.4, 2.4)
    A = P(1.2, 2.2); B, C = P(0, 0), P(3.2, 0)
    a = np.linalg.norm(B - C); b = np.linalg.norm(A - C); c = np.linalg.norm(A - B)
    I = (a * A + b * B + c * C) / (a + b + c)
    poly(ax, (A, B, C)); seg(ax, B, I, c=AUX); seg(ax, C, I, c=AUX)
    arc(ax, A, B, C, r=0.35, c=GIVEN, text='50°', tr=0.65, size=9)
    arc(ax, I, B, C, r=0.3, c=GOAL, text='?', tr=0.5, size=10)
    pts(ax, A=(A, (0, 9)), B=(B, (-8, -6)), C=(C, (8, -6)), I=(I, (0, 9)))


@fig('G08-y3')
def _():
    ax = canvas(2.8, 2.6)
    O = P(0, 0); A, B, C = onc(O, 1.4, 90), onc(O, 1.4, 210), onc(O, 1.4, 330)
    circ(ax, O, 1.4, c=GIVEN, lw=1.2); circ(ax, O, 0.7, c=AUX, lw=1.2)
    poly(ax, (A, B, C)); dot(ax, O, c=GOAL)
    _n(ax, P(0, -1.75), 'מרכז משותף ⇒ שווה צלעות', c=GOAL, size=9)


@fig('G09-y1')
def _():
    ax = canvas(3.6, 2.0)
    A, B, C, D = P(0, 0), P(2.4, 0), P(3.2, 1.5), P(0.8, 1.5)
    poly(ax, (A, B, C, D))
    aA = math.atan2(D[1], D[0]) / 2; aB = (math.pi + math.atan2(C[1] - B[1], C[0] - B[0])) / 2
    dA = np.array([math.cos(aA), math.sin(aA)]); dB = np.array([math.cos(aB), math.sin(aB)])
    s = np.linalg.solve(np.array([[dA[0], -dB[0]], [dA[1], -dB[1]]]), B - A); K = A + s[0] * dA
    seg(ax, A, K, c=GOAL, lw=1.8); seg(ax, B, K, c=GOAL, lw=1.8); right(ax, K, A, B, s=0.13, c=GOAL)
    pts(ax, A=(A, (-8, -6)), B=(B, (8, -6)), C=(C, (8, 4)), D=(D, (-8, 4)))


@fig('G09-y2')
def _():
    ax = canvas(3.0, 2.4)
    O = P(0, 0); A, C = P(-1.4, 0), P(1.4, 0); B, D = P(0, -0.9), P(0, 0.9)
    poly(ax, (A, B, C, D)); seg(ax, A, C, c=GIVEN); seg(ax, B, D, c=GIVEN)
    ticks(ax, A, O, 1, c=GIVEN); ticks(ax, O, C, 1, c=GIVEN); ticks(ax, B, O, 2, c=GIVEN); ticks(ax, O, D, 2, c=GIVEN)
    right(ax, O, C, D, s=0.13, c=GIVEN)
    for X, Y in ((A, B), (B, C), (C, D), (D, A)):
        ticks(ax, X, Y, 3, c=GOAL)
    pts(ax, A=(A, (-8, 0)), B=(B, (0, -10)), C=(C, (8, 0)), D=(D, (0, 9)))


@fig('G09-y3')
def _():
    ax = canvas(3.8, 2.0)
    A, B, C, D = P(0, 0), P(3.0, 0), P(3.8, 1.6), P(0.8, 1.6)
    E, F = (A + B) / 2, (C + D) / 2
    poly(ax, (A, B, C, D))
    poly(ax, (A, E, C, F), c=GOAL, fill=GOAL, alpha=0.12, lw=2)
    ticks(ax, A, E, 1); ticks(ax, F, C, 1)
    pts(ax, A=(A, (-8, -6)), B=(B, (8, -6)), C=(C, (8, 4)), D=(D, (-8, 4)), E=(E, (0, -10)), F=(F, (0, 9)))
