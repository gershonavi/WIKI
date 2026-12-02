# Figures for the exercises, geometry G10-G20 (Gxx-yN)


def _n2(ax, p, s, c=INK, size=10):
    ax.plot([p[0]], [p[1]], alpha=0)
    lab(ax, p, s, c=c, size=size)


def _foot(Pp, X, Y):
    d = (Y - X) / np.linalg.norm(Y - X)
    return X + np.dot(Pp - X, d) * d


def _cut(O, r, X, d):
    d = d / np.linalg.norm(d); b = 2 * np.dot(X - O, d); c = np.dot(X - O, X - O) - r * r
    s = math.sqrt(b * b - 4 * c)
    return X + (-b - s) / 2 * d, X + (-b + s) / 2 * d


@fig('G10-y1')
def _():
    ax = canvas(3.2, 2.4)
    A, B, C = P(0, 0), P(3.2, 0), P(1.1, 2.3)
    poly(ax, (A, B, C), fill=GIVEN, alpha=0.08)
    poly(ax, ((A + B) / 2, (B + C) / 2, (C + A) / 2), c=GOAL, fill=GOAL, alpha=0.15, lw=2)
    _n2(ax, P(1.6, -0.35), 'היקף 30  →  היקף ?', c=GOAL)


@fig('G10-y2')
def _():
    ax = canvas(3.6, 2.0)
    A, B, C, D = P(0, 0), P(3.2, 0), P(2.4, 1.6), P(0.8, 1.6)
    poly(ax, (A, B, C, D)); seg(ax, (A + D) / 2, (B + C) / 2, c=GOAL, lw=2.2, ls='--')
    lab(ax, (A + B) / 2, '2b', (0, -10), c=GIVEN); lab(ax, (C + D) / 2, 'b', (0, 9), c=GIVEN); lab(ax, (A + D + B + C) / 4, '12', (0, 9), c=GOAL)


@fig('G10-y3')
def _():
    ax = canvas(3.6, 2.2)
    A, B, C, D = P(0, 0), P(3.4, 0), P(2.5, 1.8), P(0.9, 1.8)
    poly(ax, (A, B, C, D)); ticks(ax, A, D, 1); ticks(ax, B, C, 1)
    seg(ax, A, C, c=AUX); seg(ax, B, D, c=AUX)
    O = P(1.7, 1.8 * 1.7 / 2.5)
    poly(ax, (A, B, O), c=GOAL, fill=GOAL, alpha=0.15, lw=1.8)
    arc(ax, A, B, O, r=0.45, c=GOAL); arc(ax, B, O, A, r=0.45, c=GOAL)
    pts(ax, A=(A, (-8, -6)), B=(B, (8, -6)), C=(C, (8, 4)), D=(D, (-8, 4)), O=(O, (0, 9)))


@fig('G11-y1')
def _():
    ax = canvas(3.6, 2.2)
    A, B = P(0, 0), P(3.4, 0); M = (A + B) / 2
    C = M + onc(P(0, 0), 1.7, 120)
    poly(ax, (A, B, C)); right(ax, C, A, B, s=0.15); seg(ax, C, M, c=AUX, lw=1.6)
    arc(ax, M, B, C, r=0.35, c=GIVEN, text='60°', tr=0.62, size=9)
    ticks(ax, M, B, 1, c=AUX); ticks(ax, M, C, 1, c=AUX)
    arc(ax, A, B, C, r=0.5, c=GOAL, text='30°?', tr=0.85, size=9)
    pts(ax, A=(A, (-8, -6)), B=(B, (8, -6)), C=(C, (0, 9)), M=(M, (0, -10)))


@fig('G11-y2')
def _():
    ax = canvas(2.4, 3.0)
    W, F = P(0, 0), P(1.5, 0); T = P(0, 1.5 * math.sqrt(3))
    seg(ax, P(0, -0.1), P(0, 2.9), c=GR, lw=4); seg(ax, P(-0.2, 0), P(2.0, 0), c=GR, lw=4)
    seg(ax, F, T, c=GIVEN, lw=3)
    arc(ax, F, T, P(-1, 0), r=0.45, c=GIVEN, text='60°', tr=0.72, size=9)
    arc(ax, T, W, F, r=0.45, c=AUX, text='30°', tr=0.75, size=9)
    lab(ax, (F + T) / 2, '6', (10, 4), c=GIVEN); lab(ax, F / 2, '?', (0, -12), c=GOAL)


@fig('G11-y3')
def _():
    ax = canvas(3.6, 2.6)
    A, B, C = P(0, 0), P(3.4, 0), P(2.3, 2.2)
    poly(ax, (A, B, C)); M = (A + B) / 2
    D, E = _foot(A, B, C), _foot(B, A, C)
    seg(ax, A, D, c=AUX); seg(ax, B, E, c=AUX); right(ax, D, B, A, s=0.12, c=AUX); right(ax, E, A, B, s=0.12, c=AUX)
    t = np.linspace(0, np.pi, 100); ax.plot(M[0] + 1.7 * np.cos(t), 1.7 * np.sin(t), color=GR, ls=':', lw=1)
    seg(ax, M, D, c=GOAL, lw=1.8); seg(ax, M, E, c=GOAL, lw=1.8)
    pts(ax, A=(A, (-8, -6)), B=(B, (8, -6)), C=(C, (0, 9)), M=(M, (0, -10)), D=(D, (8, 2)), E=(E, (-8, 4)))


@fig('G12-y1')
def _():
    ax = canvas(3.8, 2.0)
    A, B = P(0, 0), P(3.6, 0); d = np.array([math.cos(0.5), math.sin(0.5)])
    Ps = [A + k * 1.0 * d for k in (1, 2, 3)]
    seg(ax, A, B, c=GIVEN, lw=2); seg(ax, A, Ps[2] + 0.3 * d, c=INK)
    seg(ax, Ps[2], B, c=AUX, lw=1.6)
    for k, Q in enumerate(Ps):
        dot(ax, Q); lab(ax, Q, f'$P_{k + 1}$', (-6, 9), size=9)
        if k < 2:
            X = A + (k + 1) / 3 * (B - A); seg(ax, Q, X, c=AUX, ls='--', lw=1.4); dot(ax, X, c=GOAL)
    ticks(ax, A, A + (B - A) / 3, 1, c=GOAL); ticks(ax, A + (B - A) / 3, A + 2 * (B - A) / 3, 1, c=GOAL); ticks(ax, A + 2 * (B - A) / 3, B, 1, c=GOAL)
    pts(ax, A=(A, (-8, -6)), B=(B, (8, -6)))


@fig('G12-y2')
def _():
    ax = canvas(3.6, 2.2)
    A, B, C, D = P(0, 0), P(3.4, 0), P(2.4, 1.8), P(0.9, 1.8)
    poly(ax, (A, B, C, D)); seg(ax, A, C, c=AUX); seg(ax, B, D, c=AUX)
    s = np.linalg.solve(np.array([[C[0] - A[0], -(D[0] - B[0])], [C[1] - A[1], -(D[1] - B[1])]]), B - A); O = A + s[0] * (C - A)
    seg(ax, A, O, c=GOAL, lw=2.2); seg(ax, O, C, c=GIVEN, lw=2.2)
    pts(ax, A=(A, (-8, -6)), B=(B, (8, -6)), C=(C, (8, 4)), D=(D, (-8, 4)), O=(O, (10, 0)))


@fig('G12-y3')
def _():
    ax = canvas(3.0, 2.4)
    A, B, C = P(0, 2.2), P(-1.4, 0), P(1.4, 0); D = P(0, 0)
    poly(ax, (A, B, C)); seg(ax, A, D, c=GIVEN, lw=1.8)
    arc(ax, A, B, D, r=0.5, c=GIVEN); arc(ax, A, D, C, r=0.55, c=GIVEN)
    ticks(ax, B, D, 1, c=GIVEN); ticks(ax, D, C, 1, c=GIVEN)
    ticks(ax, A, B, 2, c=GOAL); ticks(ax, A, C, 2, c=GOAL)
    pts(ax, A=(A, (0, 9)), B=(B, (-8, -6)), C=(C, (8, -6)), D=(D, (0, -10)))


@fig('G13-y1')
def _():
    ax = canvas(3.4, 2.6)
    A, B, C = P(1.3, 2.5), P(0, 0), P(3.2, 0)
    D, E = A + 0.4 * (B - A), A + 0.4 * (C - A)
    poly(ax, (A, D, E), c=GIVEN, fill=GIVEN, alpha=0.25, lw=0); poly(ax, (D, B, C, E), c=GOAL, fill=GOAL, alpha=0.15, lw=0)
    poly(ax, (A, B, C)); seg(ax, D, E, c=INK, lw=1.6)
    lab(ax, (A + D) / 2, '2', (-8, 0), c=GIVEN); lab(ax, (D + B) / 2, '3', (-8, 0), c=GIVEN)
    lab(ax, (A + D + E) / 3, '4', c=GIVEN, size=11); lab(ax, (D + B + C + E) / 4, '21', c=GOAL, size=11)
    pts(ax, A=(A, (0, 9)), B=(B, (-8, -6)), C=(C, (8, -6)), D=(D, (-8, 2)), E=(E, (8, 2)))


@fig('G13-y2')
def _():
    ax = canvas(3.6, 2.2)
    A, B, C, D = P(0, 0), P(3.4, 0), P(2.4, 1.8), P(1.0, 1.8)
    poly(ax, (A, B, C, D)); seg(ax, A, C, c=AUX); seg(ax, B, D, c=AUX)
    s = np.linalg.solve(np.array([[C[0] - A[0], -(D[0] - B[0])], [C[1] - A[1], -(D[1] - B[1])]]), B - A); O = A + s[0] * (C - A)
    poly(ax, (A, B, O), c=GIVEN, fill=GIVEN, alpha=0.2, lw=0); poly(ax, (C, D, O), c=GOAL, fill=GOAL, alpha=0.2, lw=0)
    pts(ax, A=(A, (-8, -6)), B=(B, (8, -6)), C=(C, (8, 4)), D=(D, (-8, 4)), O=(O, (12, 0)))


@fig('G13-y3')
def _():
    ax = canvas(3.6, 2.2)
    A, B = P(0, 0), P(3.4, 0); C = P(2.4, math.sqrt(2.4 * 1.0)); H = P(2.4, 0)
    poly(ax, (A, B, C), fill=GIVEN, alpha=0.06); right(ax, C, A, B, s=0.15)
    poly(ax, (A, H, C), c=GOAL, fill=GOAL, alpha=0.18, lw=0); seg(ax, C, H, c=GOAL, lw=1.6, ls='--'); right(ax, H, B, C, s=0.12, c=GOAL)
    arc(ax, A, B, C, r=0.55, c=AUX)
    pts(ax, A=(A, (-8, -6)), B=(B, (8, -6)), C=(C, (0, 9)), H=(H, (0, -10)))


@fig('G14-y1')
def _():
    ax = canvas(2.4, 2.4)
    A, B, C, D = P(0, 0), P(2, 0), P(2, 2), P(0, 2)
    poly(ax, (A, B, C, D), fill=GIVEN, alpha=0.08); seg(ax, A, C, c=GOAL, lw=2.2)
    lab(ax, (A + B) / 2, 's', (0, -10), c=GIVEN); lab(ax, (B + C) / 2, 's', (8, 0), c=GIVEN); lab(ax, (A + C) / 2, '?', (-8, 8), c=GOAL)


@fig('G14-y2')
def _():
    ax = canvas(2.8, 2.6)
    B, C = P(-1.2, 0), P(1.2, 0); A = P(0, 1.2 * math.sqrt(3)); H = P(0, 0)
    poly(ax, (A, B, C)); seg(ax, A, H, c=GOAL, lw=2, ls='--'); right(ax, H, C, A, s=0.13, c=GOAL)
    lab(ax, (A + B) / 2, 's', (-8, 4), c=GIVEN); lab(ax, (B + H) / 2, 's/2', (0, -10), c=GIVEN); lab(ax, (A + H) / 2, 'h', (8, 0), c=GOAL)


@fig('G14-y3')
def _():
    ax = canvas(3.8, 2.0)
    A, B, C, D = P(0, 0), P(2.6, 0), P(3.5, 1.5), P(0.9, 1.5)
    poly(ax, (A, B, C, D)); seg(ax, A, C, c=GOAL, lw=1.8); seg(ax, B, D, c=GOAL, lw=1.8)
    H1, H2 = P(0.9, 0), P(3.5, 0)
    seg(ax, D, H1, c=AUX, ls='--'); seg(ax, C, H2, c=AUX, ls='--'); seg(ax, B, H2, c=AUX, ls=':')
    lab(ax, (A + B) / 2, 'a', (0, -10), c=GIVEN); lab(ax, (A + D) / 2, 'b', (-8, 4), c=GIVEN)
    lab(ax, (A + H1) / 2, 'x', (0, 8), c=AUX); lab(ax, (D + H1) / 2, 'h', (6, 0), c=AUX)
    lab(ax, P(2.2, 1.0), r'$d_1$', c=GOAL); lab(ax, P(1.5, 1.0), r'$d_2$', c=GOAL)


@fig('G15-y1')
def _():
    ax = canvas(3.0, 3.0)
    O = P(0, 0); r = 1.25
    circ(ax, O, r, c=INK, lw=1.4)
    for d, half, c in [(0.8 * r, 0.6 * r, GIVEN), (-0.6 * r, 0.8 * r, GOAL), (0.6 * r, 0.8 * r, GR)]:
        seg(ax, P(-half, d), P(half, d), c=c, lw=2 if c != GR else 1.2, ls='-' if c != GR else '--')
    seg(ax, O, P(0, 0.8 * r), c=AUX, ls=':'); seg(ax, O, P(0, -0.6 * r), c=AUX, ls=':')
    lab(ax, P(0.6 * r, 0.8 * r), '12', (14, 4), c=GIVEN, size=9); lab(ax, P(0.8 * r, -0.6 * r), '16', (14, -2), c=GOAL, size=9)
    lab(ax, P(0, 0.4 * r), '8', (8, 0), c=AUX, size=9); lab(ax, P(0, -0.3 * r), '6', (8, 0), c=AUX, size=9)
    _n2(ax, P(0, -1.6), '8+6 = 14  או  8−6 = 2', c=GOAL, size=9)


@fig('G15-y2')
def _():
    ax = canvas(3.6, 2.6)
    a, b, c = 8, 9, 7  # BC=8, CA=9, AB=7
    B, C = P(0, 0), P(a / 2.5, 0)
    x = (c * c - b * b + a * a) / (2 * a); A = P(x / 2.5, math.sqrt(c * c - x * x) / 2.5)
    la, lb, lc = np.linalg.norm(B - C), np.linalg.norm(A - C), np.linalg.norm(A - B)
    I = (la * A + lb * B + lc * C) / (la + lb + lc); s = (la + lb + lc) / 2
    r = math.sqrt((s - la) * (s - lb) * (s - lc) / s)
    poly(ax, (A, B, C)); circ(ax, I, r, c=AUX, lw=1.2)
    for X, Y in ((A, B), (B, C), (C, A)):
        Tt = _foot(I, X, Y); dot(ax, Tt, c=AUX)
    for X, nm, col in ((A, 'x', GOAL), (B, 'y', GIVEN), (C, 'z', KEY)):
        for Y in (A, B, C):
            if Y is X:
                continue
            Tt = _foot(I, X, Y); seg(ax, X, Tt, c=col, lw=2.4)
            lab(ax, (X + Tt) / 2, nm, (-9, 7), c=col, size=11)
    pts(ax, A=(A, (0, 9)), B=(B, (-8, -6)), C=(C, (8, -6)))


@fig('G15-y3')
def _():
    ax = canvas(2.8, 2.6)
    O = P(0, 0); r = 1.2
    circ(ax, O, r, c=INK, lw=1.4)
    A, B = onc(O, r, 200), onc(O, r, 20)
    seg(ax, A, B, c=GOAL, lw=2.2)
    C, D = onc(O, r, 150), onc(O, r, 40)
    seg(ax, C, D, c=GIVEN, lw=1.6); seg(ax, O, C, c=AUX, ls='--'); seg(ax, O, D, c=AUX, ls='--')
    lab(ax, P(0, 0.3), 'R + R = 2R', (0, 0), c=GOAL, size=9)
    pts(ax, O=(O, (0, -10)))


@fig('G16-y1')
def _():
    ax = canvas(2.8, 2.8)
    O = P(0, 0); r = 1.25
    A, B, C, D = onc(O, r, 210), onc(O, r, 100), onc(O, r, 30), onc(O, r, -40)
    circ(ax, O, r, c=GR, lw=1.2)
    seg(ax, A, B); seg(ax, A, C); seg(ax, A, D); seg(ax, D, B, c=GOAL); seg(ax, D, C, c=GOAL); seg(ax, B, C, c=AUX)
    arc(ax, A, C, B, r=0.55, c=GIVEN, text='30°', tr=0.85, size=8)
    arc(ax, A, D, C, r=0.4, c=GIVEN, text='40°', tr=0.7, size=8)
    arc(ax, D, C, B, r=0.4, c=GOAL, text='?', tr=0.65)
    pts(ax, A=(A, (-8, -4)), B=(B, (0, 9)), C=(C, (8, 2)), D=(D, (4, -9)))


@fig('G16-y2')
def _():
    ax = canvas(2.8, 2.8)
    O = P(0, 0); r = 1.25
    circ(ax, O, r, c=GR, lw=1.2)
    A, B = onc(O, r, 150), onc(O, r, 30); C, D = onc(O, r, 220), onc(O, r, 320)
    seg(ax, A, B, c=GIVEN, lw=2); seg(ax, C, D, c=GIVEN, lw=2); arrows(ax, A, B); arrows(ax, C, D)
    seg(ax, A, C, c=GOAL, lw=2.2); seg(ax, B, D, c=GOAL, lw=2.2); ticks(ax, A, C, 1, c=GOAL); ticks(ax, B, D, 1, c=GOAL)
    pts(ax, A=(A, (-8, 4)), B=(B, (8, 4)), C=(C, (-8, -4)), D=(D, (8, -4)))


@fig('G16-y3')
def _():
    ax = canvas(3.4, 2.6)
    seg(ax, P(-0.6, 0), P(3.2, 0), c=INK)
    A = P(0.4, 0); O = P(1.3, 0.8); r = np.linalg.norm(A - O)
    circ(ax, O, r, c=AUX, lw=1.2, ls='--')
    B = P(2 * O[0] - A[0], 0); D = 2 * O - B
    seg(ax, B, D, c=AUX, lw=1.4); seg(ax, A, D, c=GOAL, lw=2.2); right(ax, A, B, D, s=0.15, c=GOAL)
    pts(ax, A=(A, (-8, -8)), B=(B, (6, -8)), D=(D, (-6, 9)), O=(O, (8, 2)))


@fig('G17-y1')
def _():
    ax = canvas(2.8, 2.6)
    O = P(0, 0); r = 1.25
    A, B, C, D = onc(O, r, 210), onc(O, r, 330), onc(O, r, 30), onc(O, r, 150)
    circ(ax, O, r, c=GR, lw=1.2); poly(ax, (A, B, C, D), fill=GIVEN, alpha=0.1)
    for V, X, Y in ((A, B, D), (B, C, A), (C, D, B), (D, A, C)):
        right(ax, V, X, Y, s=0.15, c=GOAL)


@fig('G17-y2')
def _():
    ax = canvas(3.0, 2.4)
    A, C = P(-1.4, 0), P(1.4, 0); B, D = P(0, -0.9), P(0, 0.9)
    poly(ax, (A, B, C, D)); seg(ax, A, C, c=AUX, ls='--'); seg(ax, B, D, c=AUX, ls='--')
    O = P(0, 0); rr = np.linalg.norm(_foot(O, A, B) - O)
    circ(ax, O, rr, c=GOAL, lw=1.6); dot(ax, O, c=GOAL)
    for X, Y in ((A, B), (B, C), (C, D), (D, A)):
        ticks(ax, X, Y, 1)


@fig('G17-y3')
def _():
    ax = canvas(3.4, 2.6)
    B, C, A = P(0, 0), P(3.2, 0), P(1.2, 2.2)
    poly(ax, (A, B, C)); E, F = _foot(B, A, C), _foot(C, A, B)
    seg(ax, B, E, c=AUX); seg(ax, C, F, c=AUX); right(ax, E, C, B, s=0.12, c=AUX); right(ax, F, A, C, s=0.12, c=AUX)
    M = (B + C) / 2; t = np.linspace(0, np.pi, 100)
    ax.plot(M[0] + 1.6 * np.cos(t), 1.6 * np.sin(t), color=GOAL, lw=1.6, ls='--')
    pts(ax, A=(A, (0, 9)), B=(B, (-8, -6)), C=(C, (8, -6)), E=(E, (8, 4)), F=(F, (-8, 4)))


@fig('G18-y1')
def _():
    ax = canvas(2.8, 2.6)
    A, B, C = P(0, 1.4 * math.sqrt(3)), P(-1.4, 0), P(1.4, 0)
    poly(ax, (A, B, C))
    for X, Y, Z in ((A, B, C), (B, C, A), (C, A, B)):
        M = (Y + Z) / 2; seg(ax, X, M, c=AUX, ls='--'); right(ax, M, Y, X, s=0.1, c=AUX)
    G = (A + B + C) / 3; dot(ax, G, c=GOAL); lab(ax, G, 'O = G = H = I', (42, 6), c=GOAL, size=9)


@fig('G18-y2')
def _():
    ax = canvas(3.4, 2.6)
    B, C = P(0, 0), P(3.0, 0); M = (B + C) / 2
    A = P(1.0, 2.4); G = (A + B + C) / 3
    poly(ax, (A, B, C)); seg(ax, M, A, c=AUX, ls='--'); dot(ax, G, c=GOAL); dot(ax, M)
    lab(ax, (M + G) / 2, '1', (8, 0), c=GOAL, size=9); lab(ax, (G + A) / 2, '2', (8, 0), c=GOAL, size=9)
    pts(ax, A=(A, (0, 9)), B=(B, (-8, -6)), C=(C, (8, -6)), G=(G, (10, 0)), M=(M, (0, -10)))


@fig('G18-y3')
def _():
    ax = canvas(3.4, 2.6)
    A, B, C = P(1.1, 2.6), P(0, 0), P(3.2, 0)
    G = (A + B + C) / 3
    cols = [GIVEN, AUX, GOAL, KEY, '#8250df', GR]
    mids = [(B + C) / 2, (C + A) / 2, (A + B) / 2]
    tris = [(G, B, mids[0]), (G, mids[0], C), (G, C, mids[1]), (G, mids[1], A), (G, A, mids[2]), (G, mids[2], B)]
    for T, c in zip(tris, cols):
        poly(ax, T, c=c, fill=c, alpha=0.25, lw=0)
    poly(ax, (A, B, C))
    for X, Mi in ((A, mids[0]), (B, mids[1]), (C, mids[2])):
        seg(ax, X, Mi, c=INK, lw=1)
    dot(ax, G, c=GOAL)


@fig('G19-y1')
def _():
    ax = canvas(3.0, 3.0)
    O = P(0, 0); R = 1.4; Pp = P(0.6, 0)
    circ(ax, O, R, c=GR, lw=1.2); dot(ax, O); dot(ax, Pp, c=GOAL)
    A_, B_ = _cut(O, R, Pp, np.array([math.cos(1.25), math.sin(1.25)]))
    seg(ax, A_, B_, c=GIVEN, lw=2); seg(ax, O, Pp, c=AUX, ls='--')
    lab(ax, (O + Pp) / 2, '3', (0, -10), c=AUX, size=9); lab(ax, P(-0.7, 0.6), 'R = 7', c=GR, size=9)
    lab(ax, (A_ + Pp) / 2, 'k', (8, 0), c=GIVEN, size=10); lab(ax, (B_ + Pp) / 2, '4k', (10, 0), c=GIVEN, size=10)
    pts(ax, O=(O, (-8, -6)), P=(Pp, (8, -6)))


@fig('G19-y2')
def _():
    ax = canvas(3.8, 2.6)
    O1, r1, O2, r2 = P(0, 0), 1.0, P(1.5, 0.2), 0.8
    circ(ax, O1, r1, c=GIVEN, lw=1.4); circ(ax, O2, r2, c=AUX, lw=1.4)
    # intersection points
    d = np.linalg.norm(O2 - O1); a = (r1 * r1 - r2 * r2 + d * d) / (2 * d); h = math.sqrt(r1 * r1 - a * a)
    e = (O2 - O1) / d; n = np.array([-e[1], e[0]]); X, Y = O1 + a * e + h * n, O1 + a * e - h * n
    # external tangent (lower): direction
    ang = math.atan2(O2[1] - O1[1], O2[0] - O1[0]); phi = math.acos((r1 - r2) / d)
    u = np.array([math.cos(ang - phi), math.sin(ang - phi)])
    T1, T2 = O1 + r1 * u, O2 + r2 * u
    seg(ax, T1 - 0.3 * (T2 - T1), T2 + 0.3 * (T2 - T1), c=INK, lw=1.4)
    dd = (X - Y) / np.linalg.norm(X - Y); tv = (T2 - T1)
    s = np.linalg.solve(np.array([[dd[0], -tv[0]], [dd[1], -tv[1]]]), T1 - Y); M = Y + s[0] * dd
    seg(ax, X, M, c=GOAL, ls='--', lw=1.6)
    seg(ax, T1, M, c=KEY, lw=2.6); seg(ax, M, T2, c=KEY, lw=2.6); ticks(ax, T1, M, 1, c=KEY); ticks(ax, M, T2, 1, c=KEY)
    pts(ax, X=(X, (6, 6)), Y=(Y, (8, 0)), M=(M, (0, -11)), **{'T_1': (T1, (-8, -8)), 'T_2': (T2, (8, -8))})


@fig('G19-y3')
def _():
    ax = canvas(3.6, 2.4)
    O = P(0, -1.2); R = 1.6
    t = np.linspace(0.1 * np.pi, 0.9 * np.pi, 200); ax.plot(O[0] + R * np.cos(t), O[1] + R * np.sin(t), color=GIVEN, lw=2)
    Ptop = P(0, O[1] + R + 0.55); S = P(0, O[1] + R)
    seg(ax, S, Ptop, c=GR, lw=4)
    dist = np.linalg.norm(Ptop - O); al = math.acos(R / dist)
    T = O + R * np.array([math.cos(math.pi / 2 - al), math.sin(math.pi / 2 - al)])
    seg(ax, Ptop, T, c=GOAL, lw=2); seg(ax, O, T, c=AUX, ls='--'); seg(ax, O, S, c=AUX, ls='--'); right(ax, T, Ptop, O, s=0.12, c=GOAL)
    lab(ax, (S + Ptop) / 2, 'h', (-8, 0), c=GR); lab(ax, (O + T) / 2, 'R', (8, -2), c=AUX); lab(ax, (Ptop + T) / 2, '?', (6, 8), c=GOAL)
    pts(ax, P=(Ptop, (0, 9)), T=(T, (8, 0)), O=(O, (0, -10)))


@fig('G20-y1')
def _():
    ax = canvas(3.4, 2.4)
    B, C, A = P(0, 0), P(3.2, 0), P(1.0, 2.2); M = (B + C) / 2
    poly(ax, (A, B, M), c=GIVEN, fill=GIVEN, alpha=0.2, lw=0); poly(ax, (A, M, C), c=GOAL, fill=GOAL, alpha=0.2, lw=0)
    poly(ax, (A, B, C)); seg(ax, A, M, c=INK, lw=1.6)
    H = P(1.0, 0); seg(ax, A, H, c=AUX, ls='--'); right(ax, H, C, A, s=0.12, c=AUX)
    ticks(ax, B, M, 1); ticks(ax, M, C, 1)
    pts(ax, A=(A, (0, 9)), B=(B, (-8, -6)), C=(C, (8, -6)), M=(M, (0, -10)))


@fig('G20-y2')
def _():
    ax = canvas(3.2, 2.4)
    A, C = P(-1.5, 0), P(1.5, 0); B, D = P(0, -1.0), P(0, 1.0); O = P(0, 0)
    for T, c in zip(((A, O, D), (O, C, D), (O, C, B), (A, O, B)), (GIVEN, AUX, GOAL, KEY)):
        poly(ax, T, c=c, fill=c, alpha=0.18, lw=0)
    poly(ax, (A, B, C, D)); seg(ax, A, C, c=INK, lw=1); seg(ax, B, D, c=INK, lw=1); right(ax, O, C, D, s=0.12)
    lab(ax, (O + C) / 2, r'$d_1/2$', (0, -10), size=9); lab(ax, (O + D) / 2, r'$d_2/2$', (16, 0), size=9)


@fig('G20-y3')
def _():
    ax = canvas(3.0, 2.6)
    C, A, B = P(0, 0), P(8 / 3, 0), P(0, 6 / 3)
    poly(ax, (A, B, C)); right(ax, C, A, B, s=0.15)
    I = P(2 / 3, 2 / 3); circ(ax, I, 2 / 3, c=AUX, lw=1.4); dot(ax, I, c=AUX)
    seg(ax, I, P(2 / 3, 0), c=GOAL, lw=1.6); lab(ax, P(2 / 3, 1 / 3), 'r', (8, 0), c=GOAL)
    lab(ax, (C + A) / 2, '8', (0, -10), c=GIVEN); lab(ax, (C + B) / 2, '6', (-8, 0), c=GIVEN); lab(ax, (A + B) / 2, '10', (8, 4), c=GIVEN)
