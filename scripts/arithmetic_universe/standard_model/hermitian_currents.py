# In which universe is the Standard Model group the only gauge group? The currents of the lattices of Hermitian forms.
#
# The reading. The universe Q(sqrt -d) acts on the binary Hermitian forms S = [[a, b], [conj b, c]] over its integers
# O_d, a, c in Z, b in O_d, with the form -2 det S: an even lattice L_d of signature (3, 1) and determinant -4, -8 or
# -d (charge_lattice.py, section 6). Read it as the charge lattice. A point of the universe is a primitive timelike n;
# its currents are the vectors of norm 2 orthogonal to n, the roots of a gauge algebra (enhanced_symmetry.py); the
# currents are full when they span a lattice of rank 3, so that with n they generate the charges over Q. Every point of
# an even lattice is bosonic, so no condition of characteristic is needed. Exact integer arithmetic; every claim is an
# assert or a printed table.
#   1. The full current algebras of the nine L_d: A1 + A1 + A1, A3 and A2 + A1 for d = 1; A3 and A1 + A1 + A1 for d = 2;
#      A2 + A1 and A3 for d = 3; A2 + A1 alone for d = 7; A3 alone for d = 11; A3 and A2 + A1 for d = 19, 43, 67, 163.
#      The list is complete. For d = 1 and 2 (a reviewer's argument): n . L = g Z with g dividing the exponent of
#      L^dual / L (2 or 4), and the roots' determinant 4, 6 or 8 is det n^perp = |det L| N / g^2 times a square, so
#      N <= 8 or 16; a positive form is equivalent under GL(2, O) to one with a its minimum, b = x + y w with
#      |x|, |y| <= a / 2, and c >= a, so ac - N(b) >= (3 - d) a^2 / 4, and the few such forms give the table. For
#      d = 3 mod 4 it is complete by 2.
#   2. Why, for d prime and 3 mod 4. Let n be primitive with three independent roots r_i orthogonal to it, N = -n . n,
#      e the Gram determinant of the r_i (4, 6 or 8: A3, A2 + A1, A1 + A1 + A1, by the products -1, 0, 1 of roots in a
#      positive-definite lattice), and n . L = g Z. Then g divides d (n / g lies in the dual, and L^dual / L = Z/d), and
#      with n . w = g, the vector g n - (n . n) w is orthogonal to n, so g det(r, n) = -N det(r, w), while
#      N e = d det(r, n)^2 from the Gram determinant. Hence e = d N det(r, w)^2 / g^2. For g = 1 that is at least d: only
#      d = 3 (e = 6, N = 2). For g = d it is N = d m, e = m det(r, w)^2, and n / d lies in the class k of L^dual / L,
#      where the discriminant form is 2 k^2 / d mod 2, so -m / d = 2 k^2 / d mod 2: m = -2 k^2 mod 2d. So A3 (m = 4)
#      occurs exactly when -2 is a square mod d, A2 + A1 (m = 6) exactly when -3 is, and A1 + A1 + A1 (m = 2 or 8)
#      never, since -1 is not; each allowed case is realised by an explicit n (and an even positive-definite lattice of
#      rank 3 and determinant 4 or 6 is A3 or A2 + A1).
#   3. For d = 7 mod 12, that is d = 7, 19, 43, 67, 163, L_d is the weight lattice of the Standard Model group
#      S(U(2) x U(3)) with the invariant form |colour|^2 + |isospin|^2 - 6 d Y^2: in the coordinates of charge_lattice.py
#      that is v . w - lam (v . K)(w . K), lam = (d - 1) / 6, even because lam is odd, of determinant -(1 + 6 lam) = -d.
#      An explicit isometry for each: a hyperbolic plane (e, f) splits off, and its complement, positive definite of
#      determinant d, is the norm form of O_d, since the class number is one. For d = 1 the self-dual form, lam = 0, is
#      Z^{3,1}, of which L_1 is the even sublattice.
#   4. In L_7 every point with full currents has N = 42 and n . L = 7 Z; n^perp is exactly A2 + A1, and L_7 / (n^perp + Z n)
#      is Z/6, mapped onto the centre Z/3 x Z/2 of SU(3) x SU(2): the group is (SU(3) x SU(2) x U(1)) / Z6 with Z6
#      embedded faithfully in each factor, which is S(U(2) x U(3)). Under the isometry of 3, K is such a point.
#   5. Why 7: A3 is excluded exactly when 2 splits in Q(sqrt -d) (-2 a non-square mod d: d = 7 mod 8), and A2 + A1 occurs
#      exactly when d = 1 mod 3. Of the nine, only d = 7 has both. The splitting of 2 is also what gives Q(sqrt -7) its
#      twists of odd dimension, through O_7 / p^2 = Z/4 and S4' = SL(2, Z/4) (README, "Which twisted fermions ring").
#   6. Up to the Bianchi group the Standard Model point is unique. A point of L_7 with full currents is, by 4 and Lean's
#      ChargeLattice.selected7, a positive form [[a, b], [conj b, c]] of determinant 21 with a, c in 7Z and b in
#      sqrt(-7) O, and these conditions are invariant. Its minimum m over primitive vectors is then a multiple of 7, and at
#      most sqrt(2) (det)^(1/4) of the quaternary Z-lattice, that is sqrt(2 * 21 * 7/4) < 9 (Hermite's constant
#      gamma_4 = sqrt 2, Korkine and Zolotarev), so m = 7. Moving a minimal vector to (1, 0) and b into the Voronoi cell of
#      7 O, where |b|^2 <= 49 * 4/7 = 28, gives c = (21 + |b|^2)/7 <= 7, so c = 7 and |b|^2 = 28. The forms
#      [[7, b], [conj b, 7]] with |b|^2 = 28 and b in sqrt(-7) O fall into one class under PGL(2, O), that of K, and two
#      under PSL(2, O), exchanged by diag(1, -1); a scan of the points with a, c <= 70 agrees. K's stabiliser in PSL(2, O)
#      is S3, of order 6 with elements of orders 2 and 3: the Standard Model point is a cone point of the ninth universe
#      PSL(2, O)\H^3, at z = b/a = -1/2 + (3 sqrt 7 / 14) i, height sqrt(21)/7.
#   7. The residual flavour symmetry there does not give masses. K's stabiliser in SL(2, O), of order 12, maps
#      injectively into S4' = SL(2, Z/4) by either reduction O -> O/p^2, O/pbar^2 = Z/4, and a triplet twist of S4'
#      restricted to it is a singlet plus a doublet. So a coupling invariant there, as a Lorentz scalar at the point must
#      be (README, "A twist of odd dimension is complex"), gives every Yukawa matrix of the four anomaly-free assignments
#      singular values with a degenerate pair, (y1, y2, y2) or (y, y, 0), up and down diagonal in the same split, and no
#      invariant Majorana mass for a triplet at all.
#   8. Nor does the universe's cusp. A twisted function's component on which a translation t = x + y w of the cusp acts by
#      e^(2 pi i s (x + 6y)/8) (through O -> O/p^3 = Z/8, w -> 6) has Fourier modes e^(2 pi i Re(mu conj z)), mu in a coset
#      of the dual of O, which decay like e^(-2 pi |mu| r) at height r. The least |mu|^2 are 0, 1/14, 1/7, 1/7, 2/7, 1/7,
#      1/7, 1/14 for s = 0, ..., 7: exponents 0, 1, sqrt 2, sqrt 2, 2, sqrt 2, sqrt 2, 1 in units of the least, where on
#      the upper half-plane q^(s/8) gives s. For the Yukawa couplings of the level-8 pairings (README, "At level 8 the cusp
#      gives a hierarchy"), every pairing of the four triplets with a Higgs of character 1 or chi^2, the generic masses
#      are 1 : e^a : e^b with b/a - 1 = ln(m2/m1)/ln(m3/m2) equal to 0 or sqrt 2 - 1, where the upper half-plane gives
#      2 or 6 and the data 1.1 (up), 0.74 (down) and 1.9 (charged leptons).
#   9. The weak angle. With roots of norm 2 and hypercharge term -gamma Y^2, Q's norm 7/6 - gamma/36 is an integer only
#      for gamma = 6 mod 36 (and then every product is, on all weights with small labels), so hypercharge has level
#      2/|gamma| <= 1/3 and sin^2 theta_W = 1/(1 + 2/|gamma|) >= 3/4 (Lean: ChargeLattice.weak_angle_bound). In rank 5
#      and 6 the same selection gives su(5) and so(10) (enhanced_symmetry.py, section 7), with hypercharge a Cartan
#      generator of level 5/3, so 3/8; at one loop from M_Z (1/alpha = 127.95, alpha_s = 0.118) that is 0.2309 with the
#      MSSM's particles and 0.2076 with the Standard Model's, against 0.2312.
# Run: python3 hermitian_currents.py   (about 4 s)
import itertools
import math
import sys

import numpy as np
import sympy as sp

sys.path.insert(0, __file__.rsplit('/', 1)[0])
from charge_lattice import K  # noqa: E402

NINE = (1, 2, 3, 7, 11, 19, 43, 67, 163)
TYPE = {4: 'A3', 6: 'A2 + A1', 8: 'A1 + A1 + A1'}


def herm_gram(d):
    """-2 det on (a, c, x, y), b = x + y w: w = sqrt(-d) for d = 1, 2, else (1 + sqrt(-d)) / 2."""
    nf = [[2, 0], [0, 2 * d]] if d in (1, 2) else [[2, 1], [1, (d + 1) // 2]]
    G = np.zeros((4, 4), dtype=np.int64)
    G[0, 1] = G[1, 0] = -1
    G[2:, 2:] = nf
    return G


def int_kernel(rows):
    """An integer basis of {v in Z^4 : rows . v = 0}, by column operations."""
    A = sp.Matrix(rows)
    U = sp.eye(4)
    M = A.copy()
    r = 0
    for i in range(A.rows):
        while True:
            nz = [j for j in range(r, 4) if M[i, j] != 0]
            if len(nz) <= 1:
                break
            p = min(nz, key=lambda j: abs(M[i, j]))
            for j in nz:
                if j != p:
                    q = M[i, j] // M[i, p]
                    M[:, j] -= q * M[:, p]
                    U[:, j] -= q * U[:, p]
        nz = [j for j in range(r, 4) if M[i, j] != 0]
        if nz:
            p = nz[0]
            M.col_swap(r, p)
            U.col_swap(r, p)
            r += 1
    return [np.array([int(x) for x in U[:, j]]) for j in range(r, 4)]


def kernel1(row):
    """An integer basis of {v : row . v = 0} for one row, by gcd steps."""
    vals = [int(x) for x in row]
    vecs = [np.eye(len(vals), dtype=np.int64)[i] for i in range(len(vals))]
    while sum(1 for x in vals if x) > 1:
        idx = [i for i in range(len(vals)) if vals[i]]
        i = min(idx, key=lambda j: abs(vals[j]))
        for j in idx:
            if j != i:
                q = vals[j] // vals[i]
                vals[j] -= q * vals[i]
                vecs[j] = vecs[j] - q * vecs[i]
    return [vecs[i] for i in range(len(vals)) if vals[i] == 0]


def bezout(row):
    """An integer vector c with row . c = gcd(row)."""
    vals = [int(x) for x in row]
    vecs = [np.eye(len(vals), dtype=np.int64)[i] for i in range(len(vals))]
    while sum(1 for x in vals if x) > 1:
        idx = [i for i in range(len(vals)) if vals[i]]
        i = min(idx, key=lambda j: abs(vals[j]))
        for j in idx:
            if j != i:
                q = vals[j] // vals[i]
                vals[j] -= q * vals[i]
                vecs[j] = vecs[j] - q * vecs[i]
    i = next(i for i in range(len(vals)) if vals[i])
    return vecs[i] * (1 if vals[i] > 0 else -1)


def currents(G, n):
    """The roots orthogonal to n, and the determinant of n^perp."""
    Kb = np.array(kernel1(np.array(n) @ G))
    Gk = Kb @ G @ Kb.T
    Gi = np.linalg.inv(Gk.astype(float))
    bd = [int(math.sqrt(2 * Gi[i, i]) + 1e-9) for i in range(3)]
    R = [tuple(int(x) for x in np.array(c) @ Kb) for c in itertools.product(*[range(-b, b + 1) for b in bd])
         if np.array(c) @ Gk @ np.array(c) == 2]
    return R, round(np.linalg.det(Gk))


def root_type(G, R):
    """A3, A2 + A1 or A1 + A1 + A1, from the number of roots (12, 8, 6) of a full system of rank 3."""
    assert np.linalg.matrix_rank(np.array(R, dtype=float)) == 3
    return {12: 'A3', 8: 'A2 + A1', 6: 'A1 + A1 + A1'}[len(R)]


def candidates(d, G, box=4):
    """Small vectors, and for d = 3 mod 4 the vectors n = d n* with n* dual: (d, d c, adj(B) z), N = d m."""
    yield from itertools.product(range(-box, box + 1), repeat=4)
    if d % 4 == 3:
        B = G[2:, 2:]
        adj = np.array([[B[1, 1], -B[0, 1]], [-B[1, 0], B[0, 0]]])
        for m in (2, 4, 6, 8):                                                # the first few of each kind
            hits = 0
            for z in sorted(itertools.product(range(-40, 41), repeat=2), key=lambda z: abs(z[0]) + abs(z[1])):
                Q = int(np.array(z) @ adj @ np.array(z))
                if any(z) and (Q + m) % (2 * d) == 0 and hits < 6:
                    hits += 1
                    yield (d, d * ((Q + m) // (2 * d))) + tuple(int(x) for x in adj @ np.array(z))


def table():
    print("1. the full current algebras of the lattice of Hermitian forms of each universe (N = -n . n, g: n . L = g Z)")
    out = {}
    for d in NINE:
        G = herm_gram(d)
        seen = {}
        for n in candidates(d, G):
            if not any(n) or math.gcd(*n) != 1:
                continue
            N = -int(np.array(n) @ G @ np.array(n))
            if N <= 0:
                continue
            R, det = currents(G, n)
            if len(R) < 6 or np.linalg.matrix_rank(np.array(R, dtype=float)) < 3:
                continue
            g = math.gcd(*[int(x) for x in np.array(n) @ G])
            seen.setdefault((root_type(G, R), N, g, det), n)
        out[d] = sorted(seen.items(), key=lambda kv: kv[0][1])
        print(f"   d = {d:3d}, det {round(np.linalg.det(G)):5d}: " + "; ".join(
            f"{t} at N = {N} (g = {g}, det n^perp {det}, e.g. n = {tuple(int(x) for x in n)})" for (t, N, g, det), n in out[d]))
    algs = {d: sorted({k[0] for k, _ in v}) for d, v in out.items()}
    assert algs == {1: ['A1 + A1 + A1', 'A2 + A1', 'A3'], 2: ['A1 + A1 + A1', 'A3'], 3: ['A2 + A1', 'A3'],
                    7: ['A2 + A1'], 11: ['A3'], 19: ['A2 + A1', 'A3'], 43: ['A2 + A1', 'A3'],
                    67: ['A2 + A1', 'A3'], 163: ['A2 + A1', 'A3']}, algs
    return out


def complete_small(out):
    """For d = 1 and 2 the table is complete: a bound on N, then Hermite reduction of the forms."""
    print("   complete for d = 1, 2: n . L = g Z with g | exponent of L^dual / L, and det n^perp = |det L| N / g^2")
    print("   is the roots' 4, 6 or 8 over a square, so N <= 8 g^2 / |det L|; a positive form is equivalent under")
    print("   GL(2, O) to one with a its minimum, b = x + y w reduced mod a O (|x|, |y| <= a / 2) and c >= a, so")
    print("   a c - N(b) >= (3 - d) a^2 / 4")
    for d in (1, 2):
        G = herm_gram(d)
        delta = -round(np.linalg.det(G))
        expo = int(sp.ilcm(*[x.q for x in sp.Matrix(G.tolist()).inv()]))
        Nmax = 8 * expo * expo // delta
        amax = math.isqrt(2 * Nmax // (3 - d))
        seen, count = set(), 0
        for a in range(1, amax + 1):
            for x, y in itertools.product(range(-(a // 2), a // 2 + 1), repeat=2):
                Nb = x * x + d * y * y
                for c in range(a, (Nmax // 2 + Nb) // a + 1):
                    n = (a, c, x, y)
                    if a * c - Nb < 1 or math.gcd(*n) != 1:
                        continue
                    count += 1
                    R, det = currents(G, n)
                    if len(R) < 6 or np.linalg.matrix_rank(np.array(R, dtype=float)) < 3:
                        continue
                    N = 2 * (a * c - Nb)
                    g = math.gcd(*[int(v) for v in np.array(n) @ G])
                    assert expo % g == 0 and det * g * g == delta * N <= 8 * g * g
                    seen.add((root_type(G, R), N))
        assert seen == {(t, N) for (t, N, g, det), _ in out[d]}, (d, seen)
        found = ", ".join(f"{t} at N = {N}" for t, N in sorted(seen, key=lambda s: s[1]))
        print(f"   d = {d}: |det L| = {delta}, exponent {expo}, so N <= {Nmax} and a <= {amax}; of the {count} "
              f"primitive reduced forms those with full currents give {found}")


def prediction(out):
    print("2. the prediction for d prime, 3 mod 4: g = 1 only for d = 3 (A2 + A1, N = 2); g = d: N = d m with m = -2 k^2 mod 2d,")
    print("   so A3 (m = 4) iff -2 is a square mod d, A2 + A1 (m = 6) iff -3 is, never A1 + A1 + A1")
    for d in (3, 7, 11, 19, 43, 67, 163):
        sq = {(k * k) % d for k in range(1, d)}
        pred = {('A2 + A1', 2, 1)} if d == 3 else set()
        for m, t in ((4, 'A3'), (6, 'A2 + A1'), (2, 'A1 + A1 + A1'), (8, 'A1 + A1 + A1')):
            if (-m // 2) % d in sq:
                pred.add((t, d * m, d))
        got = {(k[0], k[1], k[2]) for k, _ in out[d]}
        assert got == pred, (d, got, pred)
        # the discriminant form: the dual vector (0, 0, B^-1 (0, 1)) has norm 2/d, and generates L^dual / L
        B = sp.Matrix(herm_gram(d)[2:, 2:].tolist())
        v = B.inv() * sp.Matrix([0, 1])
        assert (v.T * B * v)[0] == sp.Rational(2, d)
        print(f"   d = {d:3d}: -2 {'is' if (-2) % d in sq else 'is not'} a square, -3 {'is' if (-3) % d in sq else 'is not'}"
              f" (d mod 8 = {d % 8}, d mod 3 = {d % 3}): " + ", ".join(f"{t} at N = {N}" for t, N, g in sorted(pred, key=lambda p: p[1])))


def isometries():
    print("3. for d = 7 mod 12, L_d is the weight lattice of S(U(2) x U(3)) with |colour|^2 + |isospin|^2 - 6 d Y^2, that is Z^4 with")
    print("   v . w - lam (v . K)(w . K), lam = (d - 1) / 6, in the coordinates (t; x, y, z) of charge_lattice.py:")
    eta = np.diag([-1, 1, 1, 1])
    eK = eta @ np.array(K)
    found = {}
    for d in (7, 19, 43, 67, 163):
        lam = (d - 1) // 6
        assert lam % 2 == 1
        Gp = eta - lam * np.outer(eK, eK)
        assert round(np.linalg.det(Gp)) == -d and all(Gp[i, i] % 2 == 0 for i in range(4))
        P = None
        for e in sorted(itertools.product(range(-6, 7), repeat=4), key=lambda v: sum(map(abs, v))):
            e = np.array(e)
            if not e.any() or math.gcd(*e) != 1 or e @ Gp @ e != 0 or math.gcd(*[int(x) for x in Gp @ e]) != 1:
                continue
            # f0 with e . f0 = -1, by Bezout on the entries of Gp e; then f = f0 + (f0 . f0 / 2) e is isotropic
            f0 = -bezout(Gp @ e)
            f = f0 + (int(f0 @ Gp @ f0) // 2) * e
            assert f @ Gp @ f == 0 and e @ Gp @ f == -1
            u, w = int_kernel([list(Gp @ e), list(Gp @ f)])
            # reduce the complement to the norm form [[2, 1], [1, (d + 1) / 2]]
            for _ in range(100):
                A, Bc, C = int(u @ Gp @ u), int(u @ Gp @ w), int(w @ Gp @ w)
                if A > C:
                    u, w = w, u
                    continue
                q = round(Bc / A)
                if q:
                    w = w - q * u
                    continue
                break
            if int(u @ Gp @ w) < 0:
                w = -w
            P = np.array([e, f, u, w])
            break
        assert P is not None and abs(round(np.linalg.det(P))) == 1
        assert (P @ Gp @ P.T == herm_gram(d)).all()
        found[d] = P
        e, f, u, w = (tuple(int(x) for x in r) for r in P)
        print(f"   d = {d:3d}, lam = {lam:2d}: (a, c, x, y) -> a e + c f + x u + y w, e = {e}, f = {f}, u = {u}, w = {w}")
    return found


def at_seven(iso):
    print("4. in L_7 every point with full currents has N = 42, g = 7, n^perp = A2 + A1 exactly, and the glue L_7 / (n^perp + Z n) is Z/6:")
    G = herm_gram(7)
    P = iso[7]
    Pinv = np.array(sp.Matrix(P.tolist()).inv().tolist(), dtype=np.int64)
    nK = np.array(K) @ Pinv                                                   # K in the coordinates (a, c, x, y)
    assert (nK @ P == np.array(K)).all()
    pts = []
    for n in candidates(7, G, box=7):
        if not any(n) or math.gcd(*n) != 1:
            continue
        N = -int(np.array(n) @ G @ np.array(n))
        if N <= 0:
            continue
        R, det = currents(G, n)
        if len(R) >= 6 and np.linalg.matrix_rank(np.array(R, dtype=float)) == 3:
            pts.append((n, N, math.gcd(*[int(x) for x in np.array(n) @ G]), det, root_type(G, R)))
    assert pts and all(p[1:] == (42, 7, 6, 'A2 + A1') for p in pts)
    assert any((np.array(p[0]) == nK).all() or (np.array(p[0]) == -nK).all() for p in pts)
    n = pts[0][0]
    Kb = np.array(kernel1(np.array(n) @ G))
    sub = sp.Matrix(np.vstack([Kb, np.array(n)]).tolist())
    snf = smith_normal_form(sub, domain=sp.ZZ)
    inv = sorted(abs(snf[i, i]) for i in range(4))
    assert inv == [1, 1, 1, 6]
    print(f"   {len(pts)} such points with small coordinates, all with these invariants, K among them (n = {tuple(int(x) for x in nK)});")
    print("   the glue Z/6 meets n^perp (x) Q only in n^perp, so it maps injectively, hence onto, the centre Z/3 x Z/2 of SU(3) x SU(2):")
    print("   the group is (SU(3) x SU(2) x U(1)) / Z6 with Z6 faithful on each factor, S(U(2) x U(3))")



# ---- 6 and 7: the classes of the Standard Model point and its stabiliser, over O = Z[w], w = (1 + sqrt -7)/2 ----
# an element x + y w is the pair (x, y); w^2 = w - 2, conj w = 1 - w, |x + y w|^2 = x^2 + x y + 2 y^2.
def omul(p, q): return (p[0] * q[0] - 2 * p[1] * q[1], p[0] * q[1] + p[1] * q[0] + p[1] * q[1])
def oadd(p, q): return (p[0] + q[0], p[1] + q[1])
def osub(p, q): return (p[0] - q[0], p[1] - q[1])
def oconj(p): return (p[0] + p[1], -p[1])
def onrm(p): return p[0] * p[0] + p[0] * p[1] + 2 * p[1] * p[1]
def ocx(p): return complex(p[0] + p[1] / 2, p[1] * math.sqrt(7) / 2)
OZ, O1 = (0, 0), (1, 0)


def disc(center, radius):
    """the elements of O within radius of center."""
    out = []
    ymax = int((radius + abs(center.imag)) * 2 / math.sqrt(7)) + 2
    for y in range(-ymax, ymax + 1):
        dy = y * math.sqrt(7) / 2 - center.imag
        if abs(dy) > radius + 1e-9:
            continue
        rest = math.sqrt(max(0.0, radius * radius - dy * dy))
        for x in range(math.ceil(center.real - y / 2 - rest - 1e-9), math.floor(center.real - y / 2 + rest + 1e-9) + 1):
            out.append((x, y))
    return out


def hact(S, g):
    """g* S g, for S = (a, b, c) = [[a, b], [conj b, c]] and g = ((p, q), (r, s))."""
    a, b, c = S
    (p, q), (r, s) = g
    cb = oconj(b)
    m11, m12 = oadd(omul((a, 0), p), omul(b, r)), oadd(omul((a, 0), q), omul(b, s))
    m21, m22 = oadd(omul(cb, p), omul((c, 0), r)), oadd(omul(cb, q), omul((c, 0), s))
    A = oadd(omul(oconj(p), m11), omul(oconj(r), m21))
    B = oadd(omul(oconj(p), m12), omul(oconj(r), m22))
    C = oadd(omul(oconj(q), m12), omul(oconj(s), m22))
    assert A[1] == 0 and C[1] == 0
    return (A[0], B, C[0])


def hval(S, u, v):
    a, b, c = S
    t = omul(omul(oconj(u), b), v)
    return a * onrm(u) + 2 * t[0] + t[1] + c * onrm(v)


def hdet(S): return S[0] * S[2] - onrm(S[1])


def complete(u, v):
    """(p, q) with u q - v p = 1, by Euclid in O (norm-Euclidean)."""
    def dm(x, y):
        t = min(disc(ocx(x) / ocx(y), 1.0), key=lambda t: onrm(osub(x, omul(t, y))))
        return t, osub(x, omul(t, y))
    r0, r1, s0, s1, t0, t1 = u, v, O1, OZ, OZ, O1
    while r1 != OZ:
        q, r = dm(r0, r1)
        r0, r1, s0, s1, t0, t1 = r1, r, s1, osub(s0, omul(q, s1)), t1, osub(t0, omul(q, t1))
    assert r0 in [(1, 0), (-1, 0)]
    s0, t0 = omul(s0, r0), omul(t0, r0)
    p, q = (-t0[0], -t0[1]), s0
    assert osub(omul(u, q), omul(v, p)) == O1
    return p, q


def minimal(S):
    a, b, c = S
    D, m0, vecs = hdet(S), min(a, c), []
    for v in disc(0j, math.sqrt(a * m0 / D) + 1e-9):
        for u in disc(-ocx(b) * ocx(v) / a, math.sqrt(m0 / a) + 1e-9):
            if (u, v) != (OZ, OZ) and hval(S, u, v) <= m0:
                vecs.append((hval(S, u, v), u, v))
    m = min(x[0] for x in vecs)
    return m, [(u, v) for val, u, v in vecs if val == m]


def canon(S, extra=()):
    """a canonical form of the class of S under SL(2, O), or under the group with the maps in extra."""
    keys = []
    for T in [S] + [f(S) for f in extra]:
        m, vecs = minimal(T)
        for u, v in vecs:
            p, q = complete(u, v)
            T2 = hact(T, ((u, p), (v, q)))
            reps = [osub(T2[1], omul((m, 0), t)) for t in disc(ocx(T2[1]) / m, 1.0)]
            k = min(onrm(r) for r in reps)
            keys += [(m, r, (hdet(T) + k) // m) for r in reps if onrm(r) == k]
    return min(keys)


def flipb(S): return (S[0], (-S[1][0], -S[1][1]), S[2])


def selected_forms(A):
    """the forms (a, b, c) with a, c in 7Z, 0 < a, c <= A, b = x + y w with x = 3y mod 7, ac - |b|^2 = 21, primitive."""
    out = []
    for a in range(7, A + 1, 7):
        for c in range(7, A + 1, 7):
            t = a * c - 21
            for y in range(-int(math.sqrt(4 * t / 7)) - 1, int(math.sqrt(4 * t / 7)) + 2):
                dd = y * y - 4 * (2 * y * y - t)
                if dd < 0 or math.isqrt(dd) ** 2 != dd:
                    continue
                for x in {(-y + math.isqrt(dd)) // 2, (-y - math.isqrt(dd)) // 2}:
                    if onrm((x, y)) == t and (x - 3 * y) % 7 == 0 and math.gcd(math.gcd(a, c), math.gcd(x, y)) == 1:
                        out.append((a, (x, y), c))
    return out


def unique_point():
    KH = (7, (-5, 3), 7)                       # K in these coordinates (section 3's isometry for d = 7)
    # the reduction: minimum 7, then c = 7 and |b|^2 = 28
    assert math.sqrt(2) * (21 * 7 / 4) ** 0.5 < 14 and 49 * 4 / 7 == 28
    reduced = [(7, b, 7) for b in disc(0j, math.sqrt(28) + 1e-9) if onrm(b) == 28 and (b[0] - 3 * b[1]) % 7 == 0]
    scan = selected_forms(70)
    assert KH in scan and all(S[0] == 7 and S[2] == 7 for S in reduced)
    out = {}
    for name, extra in [("PSL(2, O)", ()), ("PGL(2, O)", (flipb,))]:
        cr = {canon(S, extra) for S in reduced}
        cs = {canon(S, extra) for S in scan}
        assert cr == cs, (name, cr, cs)
        out[name] = cr
    assert len(out["PSL(2, O)"]) == 2 and len(out["PGL(2, O)"]) == 1
    assert canon(KH, (flipb,)) in out["PGL(2, O)"] and canon(flipb(KH)) != canon(KH)
    # the stabiliser of K in SL(2, O)
    m, vecs = minimal(KH)
    stab = []
    for (u, v), (p, q) in itertools.product(vecs, vecs):
        if osub(omul(u, q), omul(v, p)) == O1 and hact(KH, ((u, p), (v, q))) == KH:
            stab.append(((u, p), (v, q)))

    def gmul(g, h):
        (a, b), (c, d) = g; (e, f), (x, y) = h
        return ((oadd(omul(a, e), omul(b, x)), oadd(omul(a, f), omul(b, y))),
                (oadd(omul(c, e), omul(d, x)), oadd(omul(c, f), omul(d, y))))

    def porder(g):
        h, k = g, 1
        while not (h[0][1] == OZ and h[1][0] == OZ and h[0][0] == h[1][1]):
            h, k = gmul(h, g), k + 1
        return k
    orders = sorted(porder(g) for g in stab)
    assert len(stab) == 12 and orders == [1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]
    print(f"6. the points of L_7 with full currents reduce to [[7, b], [conj b, 7]] with |b|^2 = 28: {len(reduced)} forms,")
    print(f"   in one class under PGL(2, O), that of K, and two under PSL(2, O), exchanged by diag(1, -1); the {len(scan)}")
    print("   such points with a, c <= 70 agree. K's stabiliser in PSL(2, O) has order 6, with three elements of order 2 and")
    print("   two of order 3: S3. So the Standard Model point is unique up to the universe's group, and a cone point of it.")
    return KH, stab


def residual_flavour(stab):
    """the triplet twists of S4' = SL(2, Z/4) restricted to K's stabiliser, and the couplings invariant there."""
    def m4(x, y):
        a, b, c, d = x; e, f, g, h = y
        return ((a * e + b * g) % 4, (a * f + b * h) % 4, (c * e + d * g) % 4, (c * f + d * h) % 4)
    I4 = (1, 0, 0, 1)
    G, front = {I4}, [I4]
    while front:
        front = [y for x in front for y in (m4(x, (0, 3, 1, 0)), m4(x, (1, 1, 0, 1))) if y not in G and not G.add(y)]
    assert len(G) == 48

    def chi(g):                                    # level_one_twist.py, section 2
        a, b, c, d = g
        if c * c % 4 == 1: return c * (a + d + 1) % 4
        if b * b % 4 == 1: return -b * (a + d + 1) % 4
        return (a - 1 + b + c) % 4

    def pw(g, k):
        x = I4
        for _ in range(k): x = m4(x, g)
        return x
    inv4 = lambda x: (x[3] % 4, -x[1] % 4, -x[2] % 4, x[0] % 4)
    subs = sorted({frozenset([I4, g, m4(g, g)]) for g in G if pw(g, 3) == I4 and g != I4}, key=sorted)
    P = {g: tuple(subs.index(frozenset(m4(m4(g, x), inv4(g)) for x in s)) for s in subs) for g in G}
    Bm = np.array([[1, 0, 0], [0, 1, 0], [0, 0, 1], [-1, -1, -1]], float)
    Bp = np.linalg.pinv(Bm)

    def std(g):
        m = np.zeros((4, 4))
        for i in range(4): m[P[g][i], i] = 1
        return Bp @ m @ Bm
    w, V = np.linalg.eigh(sum(std(g).T @ std(g) for g in G))
    R = V @ np.diag(np.sqrt(w)) @ V.T
    rhoT = lambda g: (1j ** chi(g)) * (R @ std(g) @ np.linalg.inv(R))        # a triplet twist, unitary
    rhoTs = lambda g: np.conj(rhoT(g))                                       # its dual, the other triplet
    rng = np.random.default_rng(7)

    def invariant(ops):
        M = np.vstack([np.kron(C.T, A) - np.eye(9) for A, C in ops])
        u, s, vh = np.linalg.svd(M)
        return [n.reshape(3, 3, order="F") for n in vh[np.sum(s > 1e-9):].conj()]
    lines = []
    for wv, name in [(2, "p^2"), (3, "pbar^2")]:
        red = lambda z: (z[0] + z[1] * wv) % 4
        img = [(red(g[0][0]), red(g[0][1]), red(g[1][0]), red(g[1][1])) for g in stab]
        assert len(set(img)) == 12 and set(img) <= G
        norm = sum(abs(np.trace(rhoT(x))) ** 2 for x in img) / len(img)
        assert abs(norm - 2) < 1e-9                               # a singlet plus a doublet
        for hname, h in [("trivial", lambda x: 1), ("chi^2", lambda x: (-1) ** chi(x))]:
            for r1, r2 in [(rhoT, rhoTs), (rhoT, rhoT), (rhoTs, rhoTs)]:
                sp_ = invariant([(h(x) * r1(x).T, r2(x)) for x in img])
                assert 1 <= len(sp_) <= 2
                for _ in range(3):
                    Y = sum((rng.normal() + 1j * rng.normal()) * Z for Z in sp_)
                    sv = np.linalg.svd(Y, compute_uv=False)
                    assert min(abs(sv[0] - sv[1]), abs(sv[1] - sv[2])) < 1e-9 * sv[0]     # a degenerate pair
        for r in (rhoT, rhoTs):
            maj = [Z + Z.T for Z in invariant([(r(x).T, r(x)) for x in img])]
            assert all(np.abs(Z).max() < 1e-9 for Z in maj)                            # no Majorana mass
        lines.append(name)
    print(f"7. K's stabiliser in SL(2, O), of order 12, maps injectively into S4' = SL(2, Z/4) mod {' and mod '.join(lines)};")
    print("   a triplet twist restricted to it is a singlet plus a doublet, so with either triplet, a Higgs of character")
    print("   1 or chi^2 and every pairing (T x T*, T x T, T* x T*), each invariant Yukawa matrix has a degenerate pair of")
    print("   singular values, and a triplet has no invariant Majorana mass: the residual symmetry at the Standard Model")
    print("   point gives no hierarchy.")


def cusp_hierarchy():
    """least |mu|^2 per character of Z/8 at the cusp of SL(2, O)\\H^3, and the tropical masses of the level-8 pairings."""
    from fractions import Fraction as Fr
    def least(sv, N=8, wh=6):
        best = None
        for k in range(-N, N + 1):
            u = Fr(sv, N) + k
            for l in range(-3 * N, 3 * N + 1):
                n2 = u * u + (2 * (Fr(sv * wh, N) + l) - u) ** 2 / 7      # u^2 + v^2, v = (2(s wh/N + l) - u)/sqrt 7
                best = n2 if best is None or n2 < best else best
        return best
    mu2 = [least(sv) for sv in range(8)]
    assert mu2 == [0, Fr(1, 14), Fr(1, 7), Fr(1, 7), Fr(2, 7), Fr(1, 7), Fr(1, 7), Fr(1, 14)]
    e = [math.sqrt(m / mu2[1]) for m in mu2]
    trip = [(0, 1, 5), (0, 3, 7), (0, 4, 6), (0, 2, 4)]
    ratios = set()
    for t1, t2, h in itertools.product(trip, trip, (0, 4)):
        E = [[e[(a + b + h) % 8] for b in t2] for a in t1]
        p3 = min(min(row) for row in E)
        m2 = min(E[i][j] + E[k][l] for i, k in itertools.permutations(range(3), 2) for j, l in itertools.permutations(range(3), 2))
        d = min(sum(E[i][q[i]] for i in range(3)) for q in itertools.permutations(range(3)))
        if m2 - 2 * p3 > 1e-9:
            ratios.add(round((d - 2 * m2 + p3) / (m2 - 2 * p3), 9))
    assert ratios == {0.0, round(math.sqrt(2) - 1, 9)}
    print("8. at the cusp of the universe the characters s = 0, ..., 7 of Z/8 decay with least |mu|^2 =", ", ".join(str(m) for m in mu2) + ";")
    print("   the level-8 pairings give ln(m2/m1)/ln(m3/m2) = 0 or sqrt 2 - 1 (upper half-plane: 2 or 6; data 1.1, 0.74, 1.9)")


def weak_angle():
    from fractions import Fraction as Fr
    W = [v for v in itertools.product(range(-2, 3), range(-2, 3), range(-2, 3), range(-12, 13))
         if (2 * v[0] + 4 * v[1] + 3 * v[2] + v[3]) % 6 == 0]
    def B(v, w, g):
        a, b, c, q = v; a2, b2, c2, q2 = w
        return Fr(2, 3) * a * a2 + Fr(1, 3) * (a * b2 + b * a2) + Fr(2, 3) * b * b2 + Fr(1, 2) * c * c2 - Fr(g, 36) * q * q2
    ok = [g for g in range(-200, 201) if all(B(v, w, g).denominator == 1 for v in W[::3] for w in W[::5])]
    assert ok == [g for g in range(-200, 201) if g % 36 == 6]
    assert min(abs(g) for g in ok) == 6 and Fr(1) / (1 + Fr(2, 6)) == Fr(3, 4) and Fr(1) / (1 + Fr(2, 42)) == Fr(21, 22)
    Y = np.array([-1 / 3, -1 / 3, -1 / 3, 1 / 2, 1 / 2]); T3 = np.array([0, 0, 0, 1 / 2, -1 / 2])
    kY = 2 * Y @ Y / (2 * T3 @ T3)
    assert abs(kY - 5 / 3) < 1e-12 and abs(1 / (1 + kY) - 3 / 8) < 1e-12
    out = {}
    aem, a3 = 1 / 127.95, 0.118
    for name, (b1, b2, b3) in [("MSSM", (33 / 5, 1, -3)), ("SM", (41 / 10, -19 / 6, -7))]:
        A = np.array([[1, b3 / (2 * math.pi), 0], [1, b2 / (2 * math.pi), -1 / aem], [1, b1 / (2 * math.pi), 0.6 / aem]])
        x = np.linalg.solve(A, np.array([1 / a3, 0, 0.6 / aem]))
        out[name] = (x[2], 91.19 * math.exp(x[1]))
    assert abs(out["MSSM"][0] - 0.2309) < 5e-4 and abs(out["SM"][0] - 0.2076) < 5e-4
    print("9. integral forms need gamma = 6 mod 36, so sin^2 theta_W >= 3/4 in rank 4 (3/4 for Z^{3,1}, 21/22 for L_7);")
    print(f"   su(5) in rank 5 gives level 5/3 and 3/8, which runs to {out['MSSM'][0]:.4f} with the MSSM "
          f"(M_GUT {out['MSSM'][1]:.1e} GeV) and {out['SM'][0]:.4f} with the Standard Model, against 0.2312")

if __name__ == "__main__":
    from sympy.matrices.normalforms import smith_normal_form
    out = table()
    complete_small(out)
    prediction(out)
    iso = isometries()
    at_seven(iso)
    print("5. so exactly one universe, Q(sqrt -7), has su(3) + su(2) as the only full current algebra of its lattice:")
    print("   A3 is excluded there because 2 splits (d = 7 mod 8), and A2 + A1 occurs because d = 1 mod 3.")
    KH, stab = unique_point()
    residual_flavour(stab)
    cusp_hierarchy()
    weak_angle()
