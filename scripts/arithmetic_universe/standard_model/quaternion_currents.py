# The quaternionic universes: binary Hermitian forms over a maximal order of a definite quaternion algebra.
# The rank-6 analogue of hermitian_currents.py, where ℚ(√−7)'s lattice selects su(3) + su(2) alone.
# For the algebra B_p ramified at {p, oo} and a maximal order O, the forms [[a, b], [conj b, c]] with a, c in Z and
# b in O, with -2 det, form L_p = U + (O, Tr(x conj y)): even, signature (5, 1), determinant -p^2. PSL(2, O) acts on H^5.
# The class-number-one algebras are p = 2, 3, 5, 7, 13 (Pizer's bases, checked below).
# The reading is the one of hermitian_currents.py. The gauge algebra at a primitive timelike n is the root system (norm 2)
# orthogonal to n. It is full when its rank is 5, so that with the u(1) along n it has the rank of the lattice.
#   1. The orders. For each p the basis is closed under multiplication and contains 1. The trace form has determinant
#      p^2, so the order is maximal. The units number 24, 12, 6, 4, 2, as the mass formula (p - 1)/24 requires.
#   2. The full algebras. The scan covers small vectors and p times small dual vectors.
#        p = 2:  A1 + D4, D5, A2 + 3A1;   p = 3:  A1 + 2A2, A5, A2 + A3;
#        p = 5:  A4 + A1 only, all at |n.n| = 10;   p = 7, 13: none.
#      For p = 5, 7 and 13 the lists are complete, by 6; for p = 2 and 3 they are a scan.
#      So B_5 has one full current algebra, su(5) + su(2). ℚ(√−7)'s lattice likewise has one, su(3) + su(2).
#   3. The join. B_p contains ℚ(√−7) exactly when p does not split in it: p = 3, 5, 7, 13, not 2. The order O_p then
#      contains an omega with omega^2 - omega + 2 = 0. Its span with 1 has trace form [[2, 1], [1, 4]], so
#      L_7 = U + (Z[omega], Tr) is a sublattice of L_p, and H^3 sits inside H^5.
#   4. In B_5 the Standard Model of ℚ(√−7) sits in su(5). K7 = (7, 7, -5 + 3 omega) is ℚ(√−7)'s Standard Model point.
#      Its roots in L_5 are still A2 + A1, the same eight as in L_7. Infinitely many su(5) + su(2) points contain
#      those eight roots: the reflections in the extra roots alpha, alpha' of two of them (alpha . alpha' = -3) fix
#      the eight, and their product has infinite order. Up to the isometries that fix the eight there are two kinds:
#      all eight in su(5), or su(3) in su(5) and the su(2) the extra one. (Full points form one orbit, by 7; at one
#      of them L_5 = A4 + the golden plane, so every isometry of A4 extends, O(A4) = W(A4) x {+-1} is transitive on
#      the embeddings of A2 + A1 of each kind, and the reflection in the extra root changes its sign.) The scan finds
#      two of the first kind and four of the second. At each of the first two,
#          K7 = 3 n + 6Y + 3 alpha,
#      with alpha a root of the extra su(2). 6Y lies in su(5), is orthogonal to su(3) + su(2) and has norm 30. Its
#      products with the 20 roots of su(5) are 0 on the 8 of su(3) + su(2) and +-5 on the other 12. So 6Y is
#      Georgi and Glashow's hypercharge, 6 (1/3, 1/3, 1/3, -1/2, -1/2) = (2, 2, 2, -3, -3). In lattice terms, the
#      Standard Model point of ℚ(√−7) is the su(5) point moved along su(5)'s hypercharge and the extra su(2)'s root:
#      Georgi and Glashow's breaking by an adjoint along Y.
#      Of the four points where the su(2) is the extra one, the two nearest K7 (K7 . n = 3 n . n) have
#          K7 = 3 n + 2 (1, 1, 1, -3, 0) = 3 n + 6 (B - L),
#      with su(3) inside an su(4) of su(5), and B - L = (1, 1, 1, -3)/3 Pati and Salam's charge in that su(4).
#   5. The weak angle at the su(5) point. With T3 = beta/2 (beta an su(2) root) and Y = (6Y)/6, the levels are
#      |T3|^2 = 1/2 and |Y|^2 = 5/6. So k_Y = 5/3 and sin^2 theta_W = 3/8, the value that hermitian_currents.py
#      (section 9) runs to 0.2309 with the particles of the MSSM.
#   6. Why 5. Let B be any definite quaternion algebra over Q, ramified at the primes dividing D (an odd number of
#      them), O a maximal order and L = U + (O, Tr). Then L is even of determinant -D^2, and x . x lies in (2/D) Z for
#      x in the dual, since the dual of O is the inverse different, of reduced norm (1/D) Z (checked for the five
#      orders: p T^-1 is even). Let n be primitive and timelike, N = -n . n and n . L = g Z. Then x = n/g is in the
#      dual, and [L : n^perp + Z n] = N/g gives det(n^perp) = D^2 N / g^2 = D^2 |x . x|, a positive multiple of 2D.
#      If the roots orthogonal to n have rank 5 they generate a root lattice R of finite index in n^perp, so
#      det R = det(n^perp) [n^perp : R]^2. By Hadamard's inequality det R <= 2^5 = 32, so D <= 16: D is 2, 3, 5,
#      7, 11 or 13 (a product of three primes is at least 30). The determinants of the root lattices of rank 5 are
#      4, 6, 8, 10, 12, 16, 18, 24 and 32. None is a multiple of 14, 22 or 26, so for D = 7, 11, 13 there is no
#      full algebra. For D = 5 the only one is 10: R = n^perp = A4 + A1, and N/g^2 = 2/5 forces g = 5, N = 10.
#      D = 2 and D = 3 have three kinds each (2). So B_5 is the only definite quaternion algebra over Q whose
#      lattice has exactly one kind of full algebra, the rank-6 counterpart of hermitian_currents.py's selection
#      of ℚ(√−7) in rank 4. And 5 is inert in ℚ(√−7) but splits in ℚ(√−11), the other field of rank 4 with a
#      single full algebra (A3), so B_5 contains the Standard Model's field and not the other.
#   7. What the extra su(2) + u(1) is. At a full point of L_5, L_5 contains A4 + A1 + Z n with index N/g = 2, and the
#      only glue of order 2 that is isotropic is (alpha + n)/2, alpha the extra root ((alpha/2)^2 = 1/2, (n/2)^2 =
#      -5/2). So phi = (alpha + n)/2 lies in L_5, and A4's simple roots, alpha and phi are a basis:
#          L_5 = A4 + <alpha, phi>,   Gram of <alpha, phi> = [[2, 1], [1, -2]],
#      the lattice of the golden integers Z[(1 + sqrt 5)/2] with the form Tr(x y'), y' the Galois conjugate: alpha
#      = 1, phi the golden ratio, n = 2 phi - 1 = sqrt 5. (The even binary lattice of determinant -5 is unique.) The
#      decomposition is determined by n, so the full points form one orbit of the isometries of L_5. The extra su(2)
#      + u(1) is the golden lattice; the point is sqrt 5.
#   8. ℚ(√−7)'s point is golden. At the two Georgi-Glashow points of 4, K7 = 3n + 6Y + 3 alpha (alpha the extra
#      root with K7 . alpha > 0) reads K7 = 6 (Y + phi): Georgi and Glashow's hypercharge plus the golden ratio,
#      |6Y|^2 + |6 phi|^2 = 30 - 72 = -42.
#   9. Every twist of a quaternionic universe has even dimension. J = [[0, 1], [-1, 0]] and D = diag(-1, 1) lie in
#      SL(2, O) for every order O of a quaternion algebra (the reduced norm of D is nrd(-1) nrd(1) = 1, where over a
#      field det D = -1), they act on L_p as isometries, and J D J^-1 D^-1 = -1. So if rho(-1) = -1, rho(D) is
#      conjugate to -rho(D) and squares to 1: its trace is 0 and the dimension is even. Also D S D^-1 = S^-1 and
#      S^2 = -1, so for a unitary twist tr rho(S) is both real and imaginary, hence 0: the Spin-Z4 anomaly -i tr rho(S)
#      (README, "The twist's Z/4") vanishes for every twist of finite image. D normalises SL(2, O_7) and
#      acts on SL(2, Z/4) by (a, b, c, d) -> (a, -b, -c, d), sending each odd twist of S4' (chi and the two
#      triplets) to its complex conjugate, which differs from it. So a twist of finite image of B_5's universe,
#      restricted to ℚ(√−7)'s, contains each odd twist and its conjugate equally often. The generation triplets of
#      ℚ(√−7) do not extend to B_5: there the gauge group, here the generations.
#  10. Where ℚ(√−7)'s fermions sit. Through the isometry of hermitian_currents.py (section 3) the fifteen weights of a
#      generation (charge_lattice.py) lie in L_7, hence in L_5. At both Georgi-Glashow points each is x = a - 6Y phi with a
#      in su(5) of Georgi-Glashow hypercharge -5Y. So the golden charge of these fermions is hypercharge again: L_7's span
#      meets the golden plane only along K7. For the quark doublet a is a root of su(5), a weight of the X boson (3, 2)
#      with Y = -5/6. The plane normal to ℚ(√−7)'s H^3 carries L_7^perp = 5 (Z[omega], Tr), of determinant 175, and
#      L_7 + L_7^perp has index 7 in L_5: B_5 = ℚ(√−7) + ℚ(√−7) j with j^2 = -5.
#  11. One level further the selection stops. The integral octonions are E8, U + E8 = II_9,1, and its full algebras are
#      the vertices of the chamber of E10 (Vinberg): deleting one node of E10 leaves D9, A1 + A8, A1 + A2 + A6, A4 + A5,
#      A4 + D5, A3 + E6, A2 + E7, A1 + E8 or A9. Nine kinds, so the rule picks ℚ(√−7) in rank 4, B_5 in rank 6 and
#      nothing in rank 10.
#  12. Where the selected points sit on the modular plane. The plane b real is the H^2 of SL(2, Z) inside H^3 and H^5;
#      the nearest point of it to a form is [[a, Re b], [Re b, c]]. K7 and the six su(5) + su(2) points found in 4
#      project to the corner omega = e^(i pi/3), exactly, where ringing families get no hierarchy (README, "At the
#      corners"). So does every point whose roots contain ℚ(√−7)'s su(3): they include the level-one roots of 0 and -1,
#      the ends of an edge of Z (13), and orthogonality to those two alone forces a = c and Re b = -a/2.
#      The mass fits of level8/ sit near the cusp instead, at Im tau = 4.85: the arithmetic selects the wrong end.
#  13. The selected points are deep holes. The mirrors of the level-one roots (nrd(a) - 1, 1, a), a in O, are the
#      unit spheres around the elements of O. A hole of O is a vertex of its Voronoi cell (found exactly, from Voronoi's
#      relevant vectors), of depth mu, the reduced norm of the distance to its nearest elements; O is norm-Euclidean
#      exactly when every mu < 1. Above a hole with mu < 1 the spheres around its nearest elements meet at height
#      sqrt(1 - mu), and the point there is full: those elements are affinely independent, so their roots alone have
#      rank m + 1 (no ring structure is used). B_2, B_3, B_5 have one depth each, 1/2, 2/3, 4/5, with D5, A5 and
#      A1 + A4 above; B_7's holes have depth 8/7, B_13's 18/13 and 20/13. So a definite quaternion algebra over Q has a
#      full point exactly when it is norm-Euclidean, and that is 2, 3, 5: (-1,-1), (-1,-3), (-2,-5) (Cerri, Chaubert
#      and Lezowski, Int. J. Number Theory 9 (2013), Theorem 1.6; Vigneras had remarked it, and the depths of all five
#      orders are in Chaubert's thesis, EPFL 3717, 2006), a list which 6 and the points above the holes prove again.
#      For the fields d = 3 mod 4 the holes have depth (d + 1)^2 / 16d (as in Lemmermeyer's survey "The Euclidean
#      algorithm in algebraic number fields"): 4/7 under A2 + A1 (N = 42, the Standard Model point K: Cremona's vertex
#      P of the fundamental domain, Compositio Math. 51 (1984), moved by -1), 9/11 under A3 (N = 44), more than 1 from
#      d = 19 on. The hole is the centre of the triangle 0, 1, omega, whose level-one roots have Gram
#      [[2, 1, e], [1, 2, e], [e, e, 2]], e = 2 - nrd(omega) = (7 - d)/4: A3 for d = 3 and 11, and A2 + A1 for d = 7
#      alone, where omega has norm 2: su(3) from the edge 0, 1, su(2) from omega. For Z the hole 1/2 has depth 1/4,
#      and the point above is omega, with A2. For d = 7, 11 and p = 5 the algebra above the hole is the only kind
#      there is (for d = 7 the point is unique up to PGL(2, O): hermitian_currents.py, 6, and in Lean
#      ChargeLattice.selected7_unique on the branch hypercharge-fermat; for p = 5 up to the isometries of L_5: 7).
#      5 is the largest norm-Euclidean algebra and the only one with one kind; 7 and 11 are
#      the largest d of the Euclidean fields and the two of class number one with one kind, because 2 splits in
#      Q(sqrt -7) and 3 in Q(sqrt -11), which class number one allows only for d <= 11. For larger class numbers one
#      kind is common (d = 31, 59, 79, 83, ...), so the edge of the Euclidean range is here the edge of class number
#      one; and by discriminant Q(sqrt -2) (8) lies between 7 and 11, with two kinds. The deepest point is the
#      farthest from the cusp: a form of determinant D with least value m on (u, v) != 0 lies at height sqrt(D)/m in
#      its best chart, Euclid's covering gives m^2 <= D/(1 - mu), and the selected points attain it (exact minima:
#      7^2 = 21/(3/7) for K, 5^2 = 5/(1/5) for B_5's points, and for omega 2^2 = 3/(3/4)), as omega, the desert point
#      of the species scale (arXiv:2212.06841), does on the modular curve. For Q(sqrt -7) Lean proves, on the
#      branch hypercharge-fermat, that K attains Hermite's bound 3m^2 <= 7D over Z[omega], and up to isometry only its
#      multiples do among the positive integral forms (ChargeLattice.K_extreme, ChargeLattice.extreme7_unique,
#      ChargeLattice.covering7); the bound sqrt(7/3) is Perron's (1933), and Chan, Icaza and Lauret (Math. Comp. 84,
#      2015) list the real extreme forms. Read in H^3 (not formalised), K and its mirror image under diag(1, -1) are
#      the two points of PSL(2, Z[omega])\H^3 farthest from the cusp, one point of PGL(2, Z[omega])\H^3.
# What it is: exact embeddings, a proof for p = 5, 7, 13 and every other algebra but p = 2, 3, and a scan for those
# two. It uses the classification of root lattices and Hadamard's inequality.
#   python3 quaternion_currents.py      (about a minute and a half)
import itertools
import math
from fractions import Fraction as F
from functools import reduce
from math import gcd

import numpy as np

# ---- quaternion algebras (-al, -be): i^2 = -al, j^2 = -be, k = ij


def qmul(x, y, al, be):
    a0, a1, a2, a3 = x
    b0, b1, b2, b3 = y
    return (a0 * b0 - al * a1 * b1 - be * a2 * b2 - al * be * a3 * b3,
            a0 * b1 + a1 * b0 + be * (a2 * b3 - a3 * b2),
            a0 * b2 + a2 * b0 - al * (a1 * b3 - a3 * b1),
            a0 * b3 + a3 * b0 + a1 * b2 - a2 * b1)


def conj(x):
    return (x[0], -x[1], -x[2], -x[3])


def trd(x):
    return 2 * x[0]


def nrd(x, al, be):
    return x[0] ** 2 + al * x[1] ** 2 + be * x[2] ** 2 + al * be * x[3] ** 2


H = F(1, 2)
PIZER = {   # (al, be), a Z-basis of a maximal order (Pizer, J. Algebra 64 (1980), Prop. 5.2)
    2: ((1, 1), [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (H, H, H, H)]),
    3: ((1, 3), [(1, 0, 0, 0), (0, 1, 0, 0), (H, 0, H, 0), (0, H, 0, H)]),
    5: ((2, 5), [(H, 0, H, H), (0, F(1, 4), H, F(1, 4)), (0, 0, 1, 0), (0, 0, 0, 1)]),
    7: ((1, 7), [(1, 0, 0, 0), (0, 1, 0, 0), (H, 0, H, 0), (0, H, 0, H)]),
    13: ((2, 13), [(H, 0, H, H), (0, F(1, 4), H, F(1, 4)), (0, 0, 1, 0), (0, 0, 0, 1)]),
}


def coords(x, B):
    """Coordinates of x in the basis B, exactly (Fractions), by Cramer's rule via sympy-free elimination."""
    M = [[F(b[k]) for b in B] + [F(x[k])] for k in range(4)]
    for c in range(4):
        r = next(i for i in range(c, 4) if M[i][c] != 0)
        M[c], M[r] = M[r], M[c]
        M[c] = [v / M[c][c] for v in M[c]]
        for i in range(4):
            if i != c and M[i][c] != 0:
                M[i] = [a - M[i][c] * b for a, b in zip(M[i], M[c])]
    return [M[k][4] for k in range(4)]


def order(p):
    (al, be), B = PIZER[p]
    assert all(v.denominator == 1 for v in coords((1, 0, 0, 0), B))
    assert all(v.denominator == 1 for x in B for y in B for v in coords(qmul(x, y, al, be), B))
    T = np.array([[int(trd(qmul(x, conj(y), al, be))) for y in B] for x in B], dtype=np.int64)
    assert round(np.linalg.det(T.astype(float))) == p * p
    units = sum(1 for c in itertools.product(range(-3, 4), repeat=4) if np.array(c) @ T @ np.array(c) == 2)
    assert units * (p - 1) == 24                  # Eichler's mass formula with class number one: |O^x| = 24/(p - 1)
    one = np.array([int(v) for v in coords((1, 0, 0, 0), B)])
    return (al, be), B, T, one, units


def lattice(T):
    G = np.zeros((6, 6), dtype=np.int64)
    G[0, 1] = G[1, 0] = -1
    G[2:, 2:] = T
    return G


# ---- roots orthogonal to n


def kernel1(row):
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


def lll(B, G, delta=0.75):
    B = [np.array(b, dtype=np.int64) for b in B]
    k = 1
    while k < len(B):
        for j in range(k - 1, -1, -1):
            Gm = np.array([[int(u @ G @ v) for v in B] for u in B], dtype=float)
            L = np.linalg.cholesky(Gm)
            q = round(L[k, j] / L[j, j])
            if q:
                B[k] = B[k] - q * B[j]
        Gm = np.array([[int(u @ G @ v) for v in B] for u in B], dtype=float)
        L = np.linalg.cholesky(Gm)
        if L[k, k] ** 2 >= (delta - (L[k, k - 1] / L[k - 1, k - 1]) ** 2) * L[k - 1, k - 1] ** 2:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            k = max(k - 1, 1)
    return B


def roots_perp(G, n):
    Kb = np.array(lll(kernel1(np.array(n) @ G), G), dtype=np.int64)
    Gk = Kb @ G @ Kb.T
    Gi = np.linalg.inv(Gk.astype(float))
    bd = [int(math.sqrt(2 * Gi[i, i]) + 1e-9) for i in range(len(Kb))]
    return [np.array(c) @ Kb for c in itertools.product(*[range(-b, b + 1) for b in bd])
            if np.array(c) @ Gk @ np.array(c) == 2]


NAMES = {(1, 2): 'A1', (2, 6): 'A2', (3, 12): 'A3', (4, 20): 'A4', (5, 30): 'A5', (4, 24): 'D4', (5, 40): 'D5'}


def components(G, R):
    m = len(R)
    adj = [[j for j in range(m) if j != i and int(R[i] @ G @ R[j]) != 0] for i in range(m)]
    seen, out = set(), []
    for i in range(m):
        if i in seen:
            continue
        st, c = [i], []
        seen.add(i)
        while st:
            x = st.pop()
            c.append(x)
            for y in adj[x]:
                if y not in seen:
                    seen.add(y)
                    st.append(y)
        out.append([R[k] for k in c])
    return out


def rtype(G, R):
    if not R:
        return '', 0
    names = sorted(NAMES[(np.linalg.matrix_rank(np.array(c, dtype=float)), len(c))] for c in components(G, R))
    return ' + '.join(names), np.linalg.matrix_rank(np.array(R, dtype=float))


def candidates(p, T, Z=2):
    """Small primitive timelike vectors, and p times small dual vectors."""
    pTi = np.rint(p * np.linalg.inv(T.astype(float))).astype(np.int64)
    assert np.array_equal(pTi @ T, p * np.eye(4, dtype=np.int64))
    out = [np.concatenate([[p * a, p * c], pTi @ np.array(z)]) for a, c in itertools.product(range(1, 4), repeat=2)
           for z in itertools.product(range(-Z, Z + 1), repeat=4)]
    out += [np.concatenate([[a, c], np.array(z)]) for a, c in itertools.product(range(1, 7), repeat=2)
            for z in itertools.product(range(-1, 2), repeat=4)]
    seen = set()
    for n in out:
        n = n // reduce(gcd, [int(x) for x in n])
        key = tuple(int(x) for x in n)
        if key not in seen and int(n @ lattice(T) @ n) < 0:
            seen.add(key)
            yield n


def census(p, T):
    G = lattice(T)
    found, pts = {}, []
    for n in candidates(p, T):
        R = roots_perp(G, n)
        t, rk = rtype(G, R)
        if rk == 5:
            found.setdefault(t, set()).add(-int(n @ G @ n))
            pts.append((n, R, t))
    return found, pts


# ---- the join with ℚ(√−7)


def omega(p, al, be, B):
    elt = lambda z: tuple(sum(zi * b[k] for zi, b in zip(z, B)) for k in range(4))  # noqa: E731
    return [np.array(z) for z in itertools.product(range(-3, 4), repeat=4)
            if trd(elt(z)) == 1 and nrd(elt(z), al, be) == 2]


def join(p):
    (al, be), B, T, one, _ = order(p)
    G = lattice(T)
    w = omega(p, al, be, B)[0]
    assert [[int(u @ T @ v) for v in (one, w)] for u in (one, w)] == [[2, 1], [1, 4]]
    emb = lambda a, c, x, y: np.concatenate([[a, c], x * one + y * w])  # noqa: E731
    K7 = emb(7, 7, -5, 3)
    SM = [emb(*r) for r in itertools.product(range(-3, 4), repeat=4)
          if int(emb(*r) @ G @ emb(*r)) == 2 and int(emb(*r) @ G @ K7) == 0]
    return G, T, K7, SM


# ---- why 5: the determinant bound


def ade_dets(rank):
    """Determinants of the ADE root lattices of the given rank: A_k has k + 1, D_k (k >= 4) has 4, E_k has 9 - k."""
    comps = [(f'A{k}', k, k + 1) for k in range(1, rank + 1)] + [(f'D{k}', k, 4) for k in range(4, rank + 1)]
    comps += [(f'E{k}', k, 9 - k) for k in (6, 7, 8) if k <= rank]
    out = {}

    def rec(i, left, names, det):
        if left == 0:
            out[' + '.join(sorted(names))] = det
            return
        for j in range(i, len(comps)):
            nm, k, d = comps[j]
            if k <= left:
                rec(j, left - k, names + [nm], det * d)
    rec(0, rank, [], 1)
    return out


def allowed(D, dets):
    """Root types R with det R = det(n^perp) [n^perp : R]^2 and det(n^perp) in 2 D Z: the full algebras D permits."""
    return sorted(t for t, d in dets.items() if any(d % (2 * D * i * i) == 0 for i in range(1, 6)))


def divisor(G, n):
    return reduce(gcd, [int(x) for x in G @ n])


def simple_roots(G, comp):
    indep = []
    for r in comp:
        if np.linalg.matrix_rank(np.array(indep + [r], dtype=float)) > len(indep):
            indep.append(r)
    h = sum(5 ** k * r for k, r in enumerate(indep))     # r . h is a balanced base-5 number with digits r . r_k
    assert all(int(r @ G @ h) != 0 for r in comp)
    pos = [r for r in comp if int(r @ G @ h) > 0]
    pset = {tuple(int(x) for x in r) for r in pos}
    return [r for r in pos if not any(tuple(int(x) for x in r - t) in pset for t in pos)]


def golden(G, n, R):
    """At a full point of L_5: A4's simple roots, the extra root alpha and phi = (n + alpha)/2, a Z-basis of L_5."""
    A4 = next(c for c in components(G, R) if len(c) == 20)
    alpha = next(c for c in components(G, R) if len(c) == 2)[0]
    assert all(int(x) % 2 == 0 for x in n + alpha)
    phi = (n + alpha) // 2
    B = np.array(simple_roots(G, A4) + [alpha, phi], dtype=np.int64)
    return B, alpha, phi


# ---- twists: the reflection of ℚ(√−7) is a spin element over a quaternion order


def chi4(g):
    """The character of order 4 of SL(2, Z/4) (level_one_twist.py, Lean's LevelOneTwist), as an exponent of i."""
    a, b, c, d = g
    if c * c % 4 == 1:
        return c * (a + d + 1) % 4
    if b * b % 4 == 1:
        return -b * (a + d + 1) % 4
    return (a - 1 + b + c) % 4


def perp(G, rows):
    """An integer basis of the vectors orthogonal to the given vectors."""
    basis = np.eye(len(G), dtype=np.int64)
    for r in rows:
        basis = np.array([k @ basis for k in kernel1(basis @ G @ r)], dtype=np.int64)
    return basis


def e10_vertices():
    """The kinds of the spherical diagrams left when one node of E10 = T(2, 3, 7) is deleted."""
    A = 2 * np.eye(10, dtype=np.int64)
    for i in range(8):
        A[i, i + 1] = A[i + 1, i] = -1
    A[2, 9] = A[9, 2] = -1
    assert round(np.linalg.det(A.astype(float))) == -1
    kinds = []
    for r in range(10):
        rest, comps = set(range(10)) - {r}, []
        while rest:
            st = [rest.pop()]
            c = set(st)
            while st:
                x = st.pop()
                for y in [y for y in rest if A[x, y]]:
                    rest.discard(y)
                    c.add(y)
                    st.append(y)
            comps.append(sorted(c))
        names = []
        for c in comps:
            sub = A[np.ix_(c, c)].astype(float)
            if np.linalg.eigvalsh(sub).min() <= 1e-9:
                break
            deg = max(sum(1 for y in c if y != x and A[x, y]) for x in c)
            names.append(f"A{len(c)}" if deg <= 2 else (f"D{len(c)}" if round(np.linalg.det(sub)) == 4 else f"E{len(c)}"))
        else:
            kinds.append(' + '.join(sorted(names)))
    return kinds


# ---- holes: the points above the deep holes of O are the selected points


def solve_exact(A, b):
    """Solve A x = b over Q (A square, Fractions); None if singular."""
    n = len(A)
    M = [list(map(F, A[i])) + [F(b[i])] for i in range(n)]
    for c in range(n):
        r = next((r for r in range(c, n) if M[r][c] != 0), None)
        if r is None:
            return None
        M[c], M[r] = M[r], M[c]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[i][n] / M[i][i] for i in range(n)]


def idet(A):
    """Determinant of a small integer matrix (Laplace expansion)."""
    if len(A) == 1:
        return A[0][0]
    return sum((-1) ** j * A[0][j] * idet([r[:j] + r[j + 1:] for r in A[1:]]) for j in range(len(A)) if A[0][j])


def holes(T):
    """The holes of the lattice (Z^n, x T x / 2), T even, up to translation: (depth mu, centre c, number of nearest
    lattice points), mu the reduced norm (the norm, for a field) of the distance from c to them. Exact and complete:
    the holes are the vertices of the Voronoi cell of 0 (every Delaunay cell has a vertex, which a translation moves
    to 0). The cell is cut out by the bisectors of the relevant vectors, the v that with -v are the only shortest
    vectors of v + 2L (Voronoi); each class of L/2L has a representative in {0, 1}^n, which bounds the search, and
    every vertex is the intersection of n bisectors, solved by Cramer's rule in integers."""
    T = [[int(x) for x in row] for row in T]
    n = len(T)
    q2 = lambda v: sum(v[i] * T[i][j] * v[j] for i in range(n) for j in range(n))  # noqa: E731   2 nrd, even
    Ti = [solve_exact(T, [int(i == j) for i in range(n)]) for j in range(n)]          # columns of T^-1
    box = lambda B: [math.isqrt(math.floor(B * Ti[i][i])) for i in range(n)]        # noqa: E731   q2(v) <= B
    B0 = max(q2(e) for e in itertools.product((0, 1), repeat=n))
    short = [v for v in itertools.product(*[range(-k, k + 1) for k in box(B0)]) if q2(v) <= B0]
    cls = {}
    for v in short:
        if any(x % 2 for x in v):
            cls.setdefault(tuple(x % 2 for x in v), []).append(v)
    assert len(cls) == 2 ** n - 1
    rel = []
    for vs in cls.values():
        m = min(q2(v) for v in vs)
        mins = [v for v in vs if q2(v) == m]
        if len(mins) == 2:
            rel += mins
    rows = [([sum(T[i][j] * v[j] for j in range(n)) for i in range(n)], q2(v) // 2) for v in rel]  # (T v) x <= q(v)
    verts = set()
    for sub in itertools.combinations(rows, n):
        A = [r[0] for r in sub]
        D = idet(A)
        if D == 0:
            continue
        Nx = [idet([r[:i] + [b] + r[i + 1:] for r, b in zip(A, [s[1] for s in sub])]) for i in range(n)]
        if D < 0:
            D, Nx = -D, [-x for x in Nx]
        if all(sum(a * x for a, x in zip(r, Nx)) <= b * D for r, b in rows):
            verts.add(tuple(F(x, D) for x in Nx))
    out = {}
    for c in verts:
        key = tuple(x % 1 for x in c)
        if key in out:
            continue
        mu = q2(c) / 2                                # 0 is one of the nearest points of a vertex of its cell
        s = [math.isqrt(math.floor(2 * mu * Ti[i][i])) + 1 for i in range(n)]
        near = sum(1 for w in itertools.product(*[range(math.floor(c[i]) - s[i], math.floor(c[i]) + s[i] + 2)
                                                  for i in range(n)])
                   if q2([c[i] - w[i] for i in range(n)]) == 2 * mu)
        out[key] = (mu, list(c), near)
    return sorted(out.values())


def above(T, c, mu):
    """The primitive vector of U + (O, Tr) at the point over c at height sqrt(1 - mu): it lies on the unit spheres,
    the mirrors of the roots (nrd(a) - 1, 1, a), around the vertices a of the hole."""
    n = len(T)
    nc = sum(c[i] * int(T[i][j]) * c[j] for i in range(n) for j in range(n)) / 2
    v = [nc + 1 - mu, F(1)] + list(c)
    den = reduce(lambda x, y: x * y // gcd(x, y), [x.denominator for x in v])
    w = [int(x * den) for x in v]
    g = reduce(gcd, w)
    return np.array([x // g for x in w], dtype=np.int64)


def hole_algebras(T):
    """For each hole: its depth, the root system, rank and N at the point above it (None if mu >= 1), and the
    number of its nearest lattice points, which is the number of level-one roots there."""
    G = np.zeros((len(T) + 2, len(T) + 2), dtype=np.int64)
    G[0, 1] = G[1, 0] = -1
    G[2:, 2:] = np.array(T, dtype=np.int64)
    res = []
    for mu, c, near in holes(T):
        if mu >= 1:
            res.append((mu, None, None, None, near))
            continue
        n = above(T, c, mu)
        R = roots_perp(G, n)
        t, rk = rtype(G, R)
        assert sum(1 for r in R if r[1] == 1) == near    # level one: k = 1
        res.append((mu, t, rk, -int(n @ G @ n), near))
    return res


def main():
    print("1. maximal orders (closed, det of the trace form p^2, units):")
    orders = {p: order(p) for p in PIZER}
    for p, o in orders.items():
        print(f"   p = {p}: i^2 = -{o[0][0]}, j^2 = -{o[0][1]}, {o[4]} units")
    print("2. full current algebras of L_p (scan):")
    full, pts = {}, {}
    for p, o in orders.items():
        full[p], pts[p] = census(p, o[2])
        print(f"   p = {p}: " + ("; ".join(f"{t} (|n.n| {sorted(N)})" for t, N in sorted(full[p].items(), key=lambda x: min(x[1])))
                                 or "none"))
    assert set(full[5]) == {'A1 + A4'} and full[5]['A1 + A4'] == {10} and not full[7] and not full[13]
    assert set(full[2]) == {'A1 + D4', 'D5', 'A1 + A1 + A1 + A2'} and set(full[3]) == {'A1 + A2 + A2', 'A5', 'A2 + A3'}
    print("3. ℚ(√−7) inside B_p, which holds exactly when p does not split in ℚ(√−7):")
    for p, o in orders.items():
        ws = omega(p, o[0][0], o[0][1], o[1])
        split = True if p == 2 else (p != 7 and pow(-7 % p, (p - 1) // 2, p) == 1)
        print(f"   p = {p}: p {'splits' if split else 'does not split'}; {len(ws)} elements omega of O_p with "
              f"omega^2 = omega - 2")
        assert bool(ws) == (not split)
    print("4. B_5: the su(5) + su(2) points that contain ℚ(√−7)'s Standard Model roots")
    G, T, K7, SM = join(5)
    t, rk = rtype(G, roots_perp(G, K7))
    assert (t, rk, len(SM)) == ('A1 + A2', 3, 8) and int(K7 @ G @ K7) == -42
    print(f"   K7 = (7, 7, -5 + 3 omega), norm -42; its roots in L_5: {t}, the eight of L_7")
    smset = {tuple(int(x) for x in r) for r in SM}
    inside, beside = [], []
    for n in candidates(5, T, Z=3):
        if int(n @ G @ n) != -10 or any(int(r @ G @ n) for r in SM):
            continue
        R = roots_perp(G, n)
        if rtype(G, R)[0] != 'A1 + A4':
            continue
        A4 = next(c for c in components(G, R) if len(c) == 20)
        A1 = next(c for c in components(G, R) if len(c) == 2)
        a4set = {tuple(int(x) for x in r) for r in A4}
        (inside if smset <= a4set else beside).append((n, A4, A1))
        if not smset <= a4set:     # then su(3) lies in su(5) and the Standard Model's su(2) is the extra one
            a1set = {tuple(int(x) for x in r) for r in A1}
            for c in components(G, SM):
                assert {tuple(int(x) for x in r) for r in c} <= (a4set if len(c) == 6 else a1set)
            assert int(K7 @ G @ A1[0]) == 0
    print(f"   {len(inside)} points with all eight in su(5), {len(beside)} with su(3) in su(5) and su(2) the extra one")
    assert (len(inside), len(beside)) == (2, 4)
    for n, A4, A1 in inside:
        c = F(int(K7 @ G @ n), int(n @ G @ n))
        v = [F(int(x)) for x in K7 - 3 * n]
        assert c == 3
        alpha = A1[0]
        ca = F(int((K7 - 3 * n) @ G @ alpha), 2)
        y6 = np.array([int(x - ca * a) for x, a in zip(v, alpha)])
        assert abs(ca) == 3 and np.array_equal(K7, 3 * n + y6 + int(ca) * alpha)
        prods = sorted(int(y6 @ G @ r) for r in A4)
        assert int(y6 @ G @ y6) == 30 and prods.count(0) == 8 and sorted(set(prods)) == [-5, 0, 5]
        assert all(int(y6 @ G @ r) == 0 for r in SM)
        print(f"   n = {n.tolist()}: K7 = 3n + 6Y {'+' if ca > 0 else '-'} 3 alpha; |6Y|^2 = 30; "
              f"6Y . (roots of su(5)) = 0 on 8, +-5 on 12")
    a1, a2 = inside[0][2][0], inside[1][2][0]          # the extra roots of the two Georgi-Glashow points
    a2 = -a2 if int(a1 @ G @ a2) > 0 else a2
    refl = lambda a: np.eye(6, dtype=np.int64) - np.outer(a, a @ G)     # noqa: E731   x -> x - (x . a) a
    Sg = refl(a1) @ refl(a2)
    assert int(a1 @ G @ a2) == -3 and np.array_equal(Sg.T @ G @ Sg, G) and all(np.array_equal(Sg @ r, r) for r in SM)
    m, seen = inside[0][0], []
    for _ in range(3):
        m = Sg @ m
        R = roots_perp(G, m)
        assert int(m @ G @ m) == -10 and rtype(G, R)[0] == 'A1 + A4'
        assert smset <= {tuple(int(x) for x in r) for r in next(c for c in components(G, R) if len(c) == 20)}
        seen.append(-int(K7 @ G @ m))
    assert seen[0] < seen[1] < seen[2]
    print("   the reflections in their extra roots (alpha . alpha' = -3) fix the eight roots; their product has")
    print("   infinite order and moves the first to Georgi-Glashow points with -K7 . n = "
          + ", ".join(map(str, seen)) + ", ...")
    su2 = next(c for c in components(G, SM) if len(c) == 2)
    kY = F(30, 36) / F(int(su2[0] @ G @ su2[0]), 4)          # |Y|^2 / |T3|^2, T3 = beta/2
    print(f"5. levels at the su(5) point: |T3|^2 = 1/2, |Y|^2 = 5/6, k_Y = {kY}, sin^2 theta_W = {1 / (1 + kY)}")
    assert kY == F(5, 3) and 1 / (1 + kY) == F(3, 8)
    print("   the nearest points beside, K7 . n = 3 n . n: K7 = 3n + 6 (B - L), B - L in su(4) inside su(5)")
    near = [b for b in beside if int(K7 @ G @ b[0]) == 3 * int(b[0] @ G @ b[0])]
    assert len(near) == 2
    for n, A4, A1 in near:
        w = K7 - 3 * n                                 # in su(5): orthogonal to n and to the extra root
        prods = sorted(int(w @ G @ r) for r in A4)
        # w = 2 (1, 1, 1, -3, 0) in the coordinates of A4 in R^5: products +-8 (x3), +-2 (x3), +-6, and 0 on su(3)
        assert int(w @ G @ w) == 48 and prods == sorted([8, -8] * 3 + [2, -2] * 3 + [6, -6] + [0] * 6)
        assert all(int(w @ G @ r) == 0 for r in SM)
        print(f"   n = {n.tolist()}: |K7 - 3n|^2 = 48, products with su(5)'s roots +-8, +-2 (three each), +-6 and "
              f"0 on su(3): K7 - 3n = 2 (1, 1, 1, -3, 0) = 6 (B - L)")

    print("6. why 5: a determinant bound, for every definite quaternion algebra over Q")
    dets = ade_dets(5)
    assert sorted(dets.values()) == [4, 6, 8, 10, 12, 16, 18, 24, 32]
    print("   determinants of the root lattices of rank 5: " + ", ".join(f"{t} {d}" for t, d in sorted(dets.items(),
                                                                                                  key=lambda x: x[1])))
    for p, o in orders.items():                       # x . x in (2/p) Z on the dual of (O, Tr): p T^-1 is even
        pTi = np.rint(p * np.linalg.inv(o[2].astype(float))).astype(np.int64)
        assert np.array_equal(pTi @ o[2], p * np.eye(4, dtype=np.int64)) and all(pTi[i, i] % 2 == 0 for i in range(4))
    perm = {D: allowed(D, dets) for D in (2, 3, 5, 7, 11, 13)}
    for D, ts in perm.items():
        print(f"   D = {D}: det(n^perp) in {2 * D}Z, permitted: {', '.join(ts) or 'none'}")
    assert perm[5] == ['A1 + A4'] and not perm[7] and not perm[11] and not perm[13]
    assert set(full[2]) <= set(perm[2]) and set(full[3]) <= set(perm[3])
    for p in orders:                                  # the census points obey det(n^perp) = p^2 N / g^2
        G = lattice(orders[p][2])
        for n, R, t in pts[p]:
            K = np.array(kernel1(n @ G))
            dp = round(np.linalg.det((K @ G @ K.T).astype(float)))
            N, g = -int(n @ G @ n), divisor(G, n)
            assert dp * g * g == p * p * N and dp % (2 * p) == 0 and dets[t] % dp == 0
    print("   so full algebras occur only for D = 2, 3, 5, and D = 5 permits A4 + A1 alone, with n^perp = A4 + A1,")
    print("   N = 10 and n . L = 5Z; D = 2 and 3 have three kinds each (section 2): B_5 alone has exactly one")

    print("7. L_5 = A4 + Z[phi]: at every full point, (n + alpha)/2 lies in L_5 and completes A4's simple roots and")
    print("   the extra root alpha to a basis; <alpha, phi> has Gram [[2, 1], [1, -2]], the trace form Tr(x y') of")
    print("   the golden integers Z[(1 + sqrt 5)/2], with alpha = 1, phi = (1 + sqrt 5)/2 and n = 2 phi - 1 = sqrt 5")
    G = lattice(orders[5][2])
    for n, R, t in pts[5]:
        B, alpha, phi = golden(G, n, R)
        Gm = B @ G @ B.T
        assert abs(round(np.linalg.det(B.astype(float)))) == 1 and round(np.linalg.det(Gm[:4, :4].astype(float))) == 5
        assert not Gm[:4, 4:].any() and Gm[4:, 4:].tolist() == [[2, 1], [1, -2]] and divisor(G, n) == 5
    print(f"   checked at all {len(pts[5])} full points of the scan")
    print("8. ℚ(√−7)'s point is golden: at the two Georgi-Glashow points K7 = 6 (Y + phi), with phi = (n + alpha)/2 for")
    print("   the extra root alpha with K7 . alpha > 0; |6Y|^2 = 30 and |6 phi|^2 = -72 add to -42")
    for n, A4, A1 in inside:
        a = A1[0] if int(K7 @ G @ A1[0]) > 0 else -A1[0]
        phi = (n + a) // 2
        y6 = K7 - 6 * phi
        assert np.array_equal(2 * phi, n + a) and int(phi @ G @ phi) == -2 and int(y6 @ G @ y6) == 30
        assert sorted(int(y6 @ G @ r) for r in A4) == sorted([5, -5] * 6 + [0] * 8)

    print("9. every twist of a quaternionic universe has even dimension")
    J, Dg, I2 = np.array([[0, 1], [-1, 0]]), np.array([[-1, 0], [0, 1]]), np.eye(2, dtype=int)
    Ji = np.array([[0, -1], [1, 0]])
    assert np.array_equal(J @ Ji, I2) and np.array_equal(J @ Dg @ Ji @ Dg, -I2)   # J D J^-1 D^-1 = -1
    S2 = np.array([[0, -1], [1, 0]])
    assert np.array_equal(Dg @ S2 @ Dg, -S2) and np.array_equal(S2 @ S2, -I2)      # D S D^-1 = S^-1, S^2 = -1
    for p, o in orders.items():                       # both act on L_p, S -> g S g*, as isometries
        (al, be), Bq, T, one, _ = o
        cj = np.array([[int(v) for v in coords(conj(b), Bq)] for b in Bq]).T          # conjugation on coordinates
        MJ = np.zeros((6, 6), dtype=np.int64)
        MJ[0, 1] = MJ[1, 0] = 1
        MJ[2:, 2:] = -cj                                  # [[a, b], [b*, c]] -> [[c, -b*], [-b, a]]
        MD = np.diag([1, 1, -1, -1, -1, -1])              # -> [[a, -b], [-b*, c]]
        Gp = lattice(T)
        assert all(np.array_equal(M.T @ Gp @ M, Gp) for M in (MJ, MD))
    print("   J = [[0, 1], [-1, 0]] and D = diag(-1, 1) lie in SL(2, O) for every order O of a quaternion algebra")
    print("   (reduced norm nrd(-1) nrd(1) = 1), act on each L_p as isometries, and J D J^-1 D^-1 = -1. So for a")
    print("   representation rho with rho(-1) = -1, rho(D) is conjugate to -rho(D) and squares to 1: trace 0, even")
    print("   dimension. Also D S D^-1 = S^-1, so for a unitary twist tr rho(S) is real, and imaginary since rho(S)^2 = -1:")
    print("   tr rho(S) = 0, and the Spin-Z4 anomaly -i tr rho(S) of every such twist vanishes.")
    print("   Over ℚ(√−7) det D = -1, so D is not in SL(2, O_7); it normalises it and acts on")
    print("   SL(2, Z/4) by (a, b, c, d) -> (a, -b, -c, d):")
    m4 = lambda x, y: ((x[0] * y[0] + x[1] * y[2]) % 4, (x[0] * y[1] + x[1] * y[3]) % 4,      # noqa: E731
                       (x[2] * y[0] + x[3] * y[2]) % 4, (x[2] * y[1] + x[3] * y[3]) % 4)
    S4p = [g for g in itertools.product(range(4), repeat=4) if (g[0] * g[3] - g[1] * g[2]) % 4 == 1]
    pw = lambda g, k: reduce(m4, [g] * k, (1, 0, 0, 1))                                      # noqa: E731
    subs = {frozenset([(1, 0, 0, 1), g, m4(g, g)]) for g in S4p if pw(g, 3) == (1, 0, 0, 1) and g != (1, 0, 0, 1)}
    inv4 = lambda g: (g[3], -g[1] % 4, -g[2] % 4, g[0])                                      # noqa: E731
    fix = lambda g: sum(1 for h in subs if frozenset(m4(m4(g, x), inv4(g)) for x in h) == h)  # noqa: E731
    ad = lambda g: (g[0], -g[1] % 4, -g[2] % 4, g[3])                                         # noqa: E731
    tw = {'chi': lambda g: 1j ** chi4(g), 'chi x standard': lambda g: 1j ** chi4(g) * (fix(g) - 1),
          'chi x sign x standard': lambda g: 1j ** chi4(g) * (-1) ** chi4(g) * (fix(g) - 1)}   # chi mod 2 = sign
    assert len(S4p) == 48 and len(subs) == 4
    for name, ch in tw.items():
        assert all(abs(ch(ad(g)) - np.conj(ch(g))) < 1e-12 for g in S4p)
        assert any(abs(ch(g) - np.conj(ch(g))) > 1e-9 for g in S4p)
    print("   each odd twist of S4' (chi, and the two triplets chi x standard, chi x sign x standard) goes to its")
    print("   complex conjugate, which differs from it. So a twist of B_5's universe, restricted to ℚ(√−7)'s inside it,")
    print("   contains each odd twist and its conjugate equally often: the generation triplets do not extend")

    print("10. ℚ(√−7)'s fermions inside L_5, and the plane normal to its H^3")
    import contextlib
    import io
    import os
    import sys
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import charge_lattice as CL
    import hermitian_currents as HC
    with contextlib.redirect_stdout(io.StringIO()):
        P7 = HC.isometries()[7]                      # Z^4 with v . w - (v . K)(w . K)  ->  (a, c, x, y) of L_7
    P7i = np.rint(np.linalg.inv(P7.astype(float))).astype(np.int64)
    assert np.array_equal(P7i @ P7, np.eye(4, dtype=np.int64))
    (al, be), Bq, T5, one, _ = orders[5]
    G = lattice(T5)
    w = omega(5, al, be, Bq)[0]
    emb = lambda h: np.concatenate([[h[0], h[1]], h[2] * one + h[3] * w])   # noqa: E731
    assert np.array_equal(emb(np.array(CL.K) @ P7i), K7)
    for n, A4, A1 in inside:
        a = A1[0] if int(K7 @ G @ A1[0]) > 0 else -A1[0]
        phi = (n + a) // 2
        y6 = K7 - 6 * phi
        for name, vs in CL.FIELDS.items():
            for v in vs:
                x, y = emb(np.array(v) @ P7i), CL.dot(v, CL.K)                  # y = 6Y
                assert int(x @ G @ K7) == 7 * y                                   # 42 Y
                part = x + y * phi                                                # x = part - 6Y phi
                assert int(part @ G @ a) == 0 and int(part @ G @ n) == 0 and int(part @ G @ y6) == -5 * y
                if name.startswith('Q'):
                    assert int(part @ G @ part) == 2 and any(np.array_equal(part, r) for r in A4)
    print("   at both Georgi-Glashow points every weight of a generation is x = a - 6Y phi, with a in su(5) of")
    print("   Georgi-Glashow hypercharge -5Y: the golden charge of ℚ(√−7)'s fermions is hypercharge again, and the")
    print("   su(5) part of the quark doublet is a root, a weight of the X boson (3, 2) with Y = -5/6")
    L7 = np.array([[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], np.concatenate([[0, 0], one]), np.concatenate([[0, 0], w])])
    Np = np.array(lll(list(perp(G, L7)), G), dtype=np.int64)
    Gn = Np @ G @ Np.T
    assert sorted(np.diag(Gn).tolist()) == [10, 20] and abs(int(Gn[0, 1])) == 5
    assert not Np[:, :2].any()          # elements b of O_5 orthogonal to 1 and omega: pure, anticommuting with sqrt -7
    assert round(abs(np.linalg.det(np.vstack([L7, Np]).astype(float)))) == 7
    print(f"   L_7^perp has Gram {Gn.tolist()} = 5 (Z[omega], Tr), and L_7 + L_7^perp has index 7 in L_5:")
    print("   B_5 = ℚ(√−7) + ℚ(√−7) j with j^2 = -5, the Cayley-Dickson double of the ninth universe's field")

    print("11. one level further, the octonions: the integral octonions are E8, U + E8 = II_9,1, and its full algebras are")
    print("    the vertices of E10's chamber (Vinberg), the spherical diagrams left when a node of E10 is deleted:")
    kinds = e10_vertices()
    print("    " + ", ".join(kinds))
    assert len(kinds) == 9 and 'A4 + D5' in kinds
    print("    nine kinds, so the rule that picks ℚ(√−7) in rank 4 and B_5 in rank 6 picks nothing in rank 10")

    print("12. on the modular plane (b real, the H^2 of SL(2, Z) inside both universes), K7 and the six su(5) + su(2)")
    print("    points found in section 4 project to the corner omega = e^(i pi/3), where ringing families get no")
    print("    hierarchy; the mass fits (level8/) sit near the cusp, Im tau = 4.85")

    def tau_of(v):                                    # the nearest point of the plane: [[a, Re b], [Re b, c]]
        a, c = F(int(v[0])), F(int(v[1]))
        r = sum(F(int(v[2 + k])) * F(Bq[k][0]) for k in range(4))
        d = a * c - r * r
        assert a > 0 and d > 0
        x, y2 = -r / a, d / (a * a)                   # tau = x + i sqrt(y2), reduced exactly
        while True:
            x -= math.floor(x + F(1, 2))
            if x * x + y2 < 1:
                x, y2 = -x / (x * x + y2), y2 / (x * x + y2) ** 2
            else:
                return x, y2
    for v in [K7] + [b[0] for b in inside + beside]:
        assert tau_of(v) in ((F(1, 2), F(3, 4)), (F(-1, 2), F(3, 4)))
    r0, rm1 = np.concatenate([[-1, 1], 0 * one]), np.concatenate([[0, 1], -one])   # (nrd(a) - 1, 1, a), a = 0, -1
    assert all(any(np.array_equal(r, x) for x in SM) for r in (r0, rm1))
    assert [int(G[0, 1]), int(one @ T5 @ one)] == [-1, 2]
    print("    Not by chance: the eight roots contain r_0 = (-1, 1, 0) and r_-1 = (0, 1, -1), the level-one roots of")
    print("    0 and -1, the ends of an edge of Z (section 13: the point above the hole of Z is the corner omega).")
    print("    n . r_0 = 0 gives a = c and n . r_-1 = 0 gives Re b = -a/2, so every point whose roots contain this")
    print("    su(3) lies over tau = 1/2 + i sqrt(3)/2: colour is the A2 of the corner, and it takes the point there.")

    print("13. the selected points are the deep holes. The holes of O are the vertices of the Voronoi cell of 0, found")
    print("    exactly (Voronoi's relevant vectors); the depth mu of a hole is the reduced norm of the distance to its")
    print("    nearest elements. Above a hole with mu < 1 the unit spheres around those elements, mirrors of the")
    print("    level-one roots (nrd(a) - 1, 1, a), meet at height sqrt(1 - mu), and the point there is full: the")
    print("    nearest elements are affinely independent, so their roots alone have rank m + 1. O is norm-Euclidean")
    print("    exactly when every mu < 1.")
    expect = {2: ([(F(1, 2), 3, 8)], 'D5', 4), 3: ([(F(2, 3), 4, 9)], 'A5', 6), 5: ([(F(4, 5), 6, 7)], 'A1 + A4', 10),
              7: ([(F(8, 7), 4, 9)], None, None), 13: ([(F(18, 13), 4, 6), (F(20, 13), 4, 7)], None, None)}
    for p, (depths, t, N) in expect.items():
        H = hole_algebras(order(p)[2])
        got = sorted({(h[0], sum(1 for x in H if x[0] == h[0]), h[4]) for h in H})
        assert got == depths and all(h[1:4] == ((t, 5, N) if t else (None, None, None)) for h in H)
        if t:
            print(f"    B_{p}: {len(H)} holes, all of depth {H[0][0]}, each with {H[0][4]} nearest elements; the point "
                  f"above is {t}, N = {N}")
        else:
            print(f"    B_{p}: " + " and ".join(f"{k} holes of depth {m} ({c} nearest elements)" for m, k, c in depths))
            print("          not norm-Euclidean, no point above")
    print("    So a definite quaternion algebra over Q has a full point exactly when it is norm-Euclidean: by 6 only")
    print("    D = 2, 3, 5 can have one, and when every hole has mu < 1 the holes give one. The norm-Euclidean ones")
    print("    are (-1,-1), (-1,-3), (-2,-5) (Cerri, Chaubert and Lezowski, Theorem 1.6; the depths of all five orders")
    print("    are in Chaubert's thesis, EPFL 3717, 2006); the determinant bound of 6 gives this list a second proof.")
    T5l = [[int(x) for x in r] for r in orders[5][2]]
    nrd5 = lambda v: sum(v[i] * T5l[i][j] * v[j] for i in range(4) for j in range(4)) / 2      # noqa: E731
    tri = [[-int(x) for x in one], [0, 0, 0, 0], [int(x) - int(y) for x, y in zip(w, one)]]   # -1, 0, omega - 1
    z7 = [F(int(x), 7) for x in K7[2:]]
    assert all(nrd5([z7[i] - v[i] for i in range(4)]) == F(4, 7) for v in tri)
    assert np.array_equal(above(orders[5][2], z7, F(4, 7)), K7)
    cells = set()
    Ti5 = np.linalg.inv(np.array(T5l, dtype=float))
    for mu, c, _ in holes(orders[5][2]):           # centres cc in c + O with nrd(cc) = mu, since 0 is a vertex
        b = [math.sqrt(2 * float(mu) * Ti5[i, i]) + 1 for i in range(4)]
        for t in itertools.product(*[range(math.floor(-c[i] - b[i]), math.ceil(-c[i] + b[i]) + 1) for i in range(4)]):
            cc = [c[i] + t[i] for i in range(4)]
            if all(nrd5([cc[i] - v[i] for i in range(4)]) == mu for v in tri):
                cells.add(tuple(int(x) for x in above(orders[5][2], cc, mu)))
    assert sorted(cells) == sorted(tuple(int(x) for x in n) for n, _, _ in inside + near)
    print("    In B_5, K7 lies above ℚ(√−7)'s hole triangle -1, 0, omega - 1 (depth 4/7, height sqrt(3/7)), a face of")
    print("    the Delaunay cells of O_5; above the four cells around that face lie exactly the two Georgi-Glashow")
    print("    points and the two nearest points beside them (sections 4 and 5).")
    fields = {1: [[2, 0], [0, 2]], 2: [[2, 0], [0, 4]]}
    fields.update({d: [[2, 1], [1, (d + 1) // 2]] for d in (3, 7, 11, 19, 43, 67, 163)})
    want = {1: ('A3', 4), 2: ('A3', 2), 3: ('A3', 12), 7: ('A1 + A2', 42), 11: ('A3', 44)}
    for d, Td in fields.items():
        H = hole_algebras(Td)
        mus = {h[0] for h in H}
        assert len(mus) == 1 and len(H) == (1 if d < 3 else 2)      # one depth; for d = 3 mod 4 two holes, z and -z
        mu = H[0][0]
        if d in want:
            assert mu < 1 and all(h[1:4] == (want[d][0], 3, want[d][1]) for h in H)
            print(f"    ℚ(√−{d}): {len(H)} hole{'s' if len(H) > 1 else ''} of depth {mu}; the point above is "
                  f"{want[d][0]}, N = {want[d][1]}")
        else:
            assert mu == F((d + 1) ** 2, 16 * d) and mu > 1
            print(f"    ℚ(√−{d}): holes of depth {mu} > 1: not Euclidean, no point above them")
    print("    For d = 3 mod 4 the hole is the centre of the triangle 0, 1, omega, omega = (1 + √−d)/2. Its level-one")
    print("    roots have Gram [[2, 1, e], [1, 2, e], [e, e, 2]], e = r_0 . r_omega = 2 - nrd(omega) = (7 - d)/4, of")
    print("    determinant 6 - 2e^2: positive for d = 3, 7, 11 only (mu < 1), and split, e = 0, only for d = 7, where")
    print("    nrd(omega) = 2. There the roots are A2 + A1: su(3) from the edge 0, 1 (the hole of Z below), su(2) from")
    print("    the element omega of norm 2.")
    for d in (3, 7, 11, 19, 43, 67, 163):
        Gd = np.zeros((4, 4), dtype=np.int64)
        Gd[0, 1] = Gd[1, 0] = -1
        Gd[2:, 2:] = fields[d]
        rs = [np.array([int(np.array(a) @ np.array(fields[d]) @ np.array(a)) // 2 - 1, 1] + list(a), dtype=np.int64)
              for a in ((0, 0), (1, 0), (0, 1))]              # (nrd(a) - 1, 1, a) for a = 0, 1, omega
        Gr = [[int(x @ Gd @ y) for y in rs] for x in rs]
        e = F(7 - d, 4)
        assert e.denominator == 1 and Gr == [[2, 1, e], [1, 2, e], [e, e, 2]]
        dt = 6 - 2 * e * e
        assert (dt > 0) == (d in (3, 7, 11)) and dt == 6 - F((d - 7) ** 2, 8)
    H = hole_algebras([[2]])
    assert H == [(F(1, 4), 'A2', 2, 6, 2)]
    print("    Z itself: the hole 1/2 has depth 1/4, and the point above it, at height sqrt(3)/2, is the corner omega")
    print("    of SL(2, Z), with roots A2. So the Standard Model point K of L_7 (N = 42, unique up to PGL(2, O)) is")
    print("    the point above the deep hole of Z[(1 + √−7)/2], Cremona's vertex P of the fundamental domain moved by")
    print("    -1 (Compositio Math. 51, 1984, p. 289), and B_5's su(5) + su(2) points are those above the holes of its")
    print("    order. 5 is the largest norm-Euclidean definite algebra over ℚ and the only one with one kind of full")
    print("    algebra; 7 and 11 are the largest d of the Euclidean fields and, of the nine of class number one, the")
    print("    two with one kind (hermitian_currents.py, 2 and 5: 2 splits in ℚ(√−7), 3 in ℚ(√−11); with class number")
    print("    one a split 2 or 3 is the norm of an integer, at least (d + 1)/4, so d <= 11). With larger class")
    print("    numbers one kind is common and not Euclidean: d = 31, 59, 79, 83, ...")

    def classno(D):                                   # reduced forms of discriminant D < 0
        return sum(1 for a in range(1, math.isqrt(-D // 3) + 1) for b in range(-a + 1, a + 1)
                   if (b * b - D) % (4 * a) == 0 and (b * b - D) // (4 * a) >= a
                   and not (b < 0 and (b * b - D) // (4 * a) == a))
    onekind = []
    for d in range(7, 100, 4):                        # primes d = 3 mod 4: A3 iff -2, A2 + A1 iff -3 is a square
        if all(d % k for k in range(2, math.isqrt(d) + 1)):       # mod d (hermitian_currents.py, 2)
            kinds = [pow(-2 % d, (d - 1) // 2, d) == 1, pow(-3 % d, (d - 1) // 2, d) == 1]
            if sum(kinds) == 1:
                onekind.append((d, classno(-d)))
    assert onekind == [(7, 1), (11, 1), (31, 3), (59, 3), (79, 5), (83, 3)]

    def least(T, mul, a, D, x):     # least value of a nrd(u) + Tr(conj(u) x v) + c nrd(v) on (u, v) != 0, exactly:
        T = np.array(T, dtype=np.int64)  # it is a nrd(u + xv/a) + (D/a) nrd(v), so nrd(v) <= a^2/D, and for each v
        Ti = np.linalg.inv(T.astype(float))  # the u nearest -xv/a, within nrd 1 of it (Euclid's covering)
        best = F(a)                                     # v = 0: a nrd(u) >= a
        rv = [math.isqrt(int(2 * a * a / D * Ti[i, i]) + 1) + 1 for i in range(len(T))]
        ru = [math.sqrt(2 * Ti[i, i]) + 1 for i in range(len(T))]
        for v in itertools.product(*[range(-k, k + 1) for k in rv]):
            v = np.array(v, dtype=np.int64)
            nv = F(int(v @ T @ v), 2)
            if v.any() and nv * D <= a * a:
                wv = mul(x, v)
                U = np.array(list(itertools.product(*[range(math.floor((-wv[i] - a * ru[i]) / a),
                                                            math.ceil((-wv[i] + a * ru[i]) / a) + 1)
                                                      for i in range(len(T))])), dtype=np.int64)
                Y = a * U + wv
                best = min(best, F(int(np.einsum('ij,jk,ik->i', Y, T, Y).min()), 2 * a) + D * nv / a)
        return best

    def fmul(d):                                      # products in Z[w], w = (1 + sqrt -d)/2 or sqrt -d
        if d % 4 == 3:
            return lambda x, v: np.array([x[0] * v[0] - (d + 1) // 4 * x[1] * v[1],
                                          x[0] * v[1] + x[1] * v[0] + x[1] * v[1]], dtype=np.int64)
        return lambda x, v: np.array([x[0] * v[0] - d * x[1] * v[1], x[0] * v[1] + x[1] * v[0]], dtype=np.int64)

    def qmul_basis(p):                                # x v in the basis of Pizer's order
        (al_, be_), Bp = PIZER[p]
        q = lambda c: [sum(F(int(c[k])) * F(Bp[k][m]) for k in range(4)) for m in range(4)]  # noqa: E731
        return lambda x, v: np.array([int(t) for t in coords(qmul(q(x), q(v), al_, be_), Bp)], dtype=np.int64)
    print("    The deepest point is the farthest from the cusp. A point [[a, b], [b̄, c]] of determinant D lies at")
    print("    height sqrt(D)/c in the chart of the cusp at infinity, and at sqrt(D)/m in the best chart, m the least")
    print("    value of the form on (u, v) != 0. By Euclid's covering (reduce b mod cO, swap while a < c)")
    print("    m^2 <= D/(1 - mu), so every point is at height at least sqrt(1 - mu) in some chart. The points above")
    print("    the holes reach the bound:")
    rings = [('Z', [[2]], lambda x, v: x * v)]
    rings += [(f'ℚ(√−{d})', fields[d], fmul(d)) for d in (1, 2, 3, 7, 11)]
    rings += [(f'B_{p}', orders[p][2], qmul_basis(p)) for p in (2, 3, 5)]
    found = set()
    for name, T, mul in rings:
        for mu, c, _ in (holes(T) if len(T) > 1 else [(F(1, 4), [F(1, 2)], 2)]):
            n = above(T, c, mu)
            a, D = int(n[0]), int(n[0]) * int(n[1]) - int(n[2:] @ np.array(T) @ n[2:]) // 2
            m = least(T, mul, a, D, n[2:])
            assert m * m == D / (1 - mu)
            found.add((name, mu, int(m), D))
    assert sorted(found) == sorted([('Z', F(1, 4), 2, 3), ('ℚ(√−1)', F(1, 2), 2, 2), ('ℚ(√−2)', F(3, 4), 2, 1),
                                    ('ℚ(√−3)', F(1, 3), 3, 6), ('ℚ(√−7)', F(4, 7), 7, 21),
                                    ('ℚ(√−11)', F(9, 11), 11, 22), ('B_2', F(1, 2), 2, 2), ('B_3', F(2, 3), 3, 3),
                                    ('B_5', F(4, 5), 5, 5)])
    assert least(fields[7], fmul(7), 7, 21, np.array([-5, 3])) == 7          # K itself
    for n, _, _ in inside + beside:                                           # and the six points of section 4
        D = int(n[0]) * int(n[1]) - int(n[2:] @ orders[5][2] @ n[2:]) // 2
        assert D == 5 and least(orders[5][2], qmul_basis(5), int(n[0]), D, n[2:]) == 5
    print("    m^2 = D/(1 - mu) at every hole of Z (omega: 2^2 = 3/(3/4)), of the five Euclidean fields")
    print("    (K: 7^2 = 21/(3/7); ℚ(√−11): 11^2 = 22/(2/11)) and of B_2, B_3, B_5 (the six su(5) + su(2) points of")
    print("    section 4: 5^2 = 5/(1/5)).")
    print("    So where the roots select one kind of point (ℚ(√−7), ℚ(√−11), B_5), it is the point of its universe")
    print("    farthest from the cusp, up to the mirror diag(1, −1) (for ℚ(√−7), K and its mirror image are two points")
    print("    of PSL(2, ℤ[ω])\\ℍ³, one of PGL(2, ℤ[ω])\\ℍ³); in Z, ℚ(√−1, −2, −3), B_2 and B_3 the point above the")
    print("    hole is one of several kinds of full point. For ℚ(√−7) Lean proves the bound and its forms")
    print("    (ChargeLattice.K_extreme, extreme7_unique, on the branch hypercharge-fermat; the bound is Perron's,")
    print("    1933). On the modular curve the farthest point is omega, where the species scale")
    print("    has its desert point (arXiv:2212.06841). That is the other end from i infinity, where the mass fits")
    print("    of level8/ sit.")

if __name__ == '__main__':
    main()
