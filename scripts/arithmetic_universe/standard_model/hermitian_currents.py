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
#      For d = 1 and 2 this is a scan of the vectors with coordinates up to 6; for d = 3 mod 4 it is complete, by 2.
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
# Run: python3 hermitian_currents.py   (about 2 s)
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


if __name__ == "__main__":
    from sympy.matrices.normalforms import smith_normal_form
    out = table()
    prediction(out)
    iso = isometries()
    at_seven(iso)
    print("5. so exactly one universe, Q(sqrt -7), has su(3) + su(2) as the only full current algebra of its lattice:")
    print("   A3 is excluded there because 2 splits (d = 7 mod 8), and A2 + A1 occurs because d = 1 mod 3.")
