# The charge lattice of the Standard Model group is integer Minkowski space.
#
# G = S(U(2) x U(3)) = (SU(3) x SU(2) x U(1)) / Z6. Exact integer arithmetic throughout; every claim is an assert or a
# printed table.
#   1. Of the nine compact connected groups with Lie algebra su(3) + su(2) + u(1), G is the only one whose weight
#      lattice X carries a Weyl-invariant integral unimodular form b with every root of norm 2 (so that X = X^dual with
#      roots = coroots: the group is its own Goddard-Nuyts-Olive / Langlands dual). The form is
#      b = |colour weight|^2 + |isospin weight|^2 - 6 Y^2.
#   2. In the family S(U(m) x U(n)), m, n >= 2, such a form exists only for {m, n} = {2, 3}: its determinant is +-z, with
#      z the product across the two blocks, so z = +-1, and divisibility then leaves (2, 3) (the argument is in family()).
#      The table is computed for m <= n <= 9.
#   3. (X, b) is the odd unimodular lattice Z^{3,1}: x^2 + y^2 + z^2 - t^2 on Z^4. The positive weak root is (1; 1, 1, 1)
#      throughout, so an orthonormal basis is the three colours of u_L and e_L. Hypercharge is 6 Y(v) = v . K with
#      K = (3; 1, 1, 1), of norm -6; the eight roots are the vectors of norm 2 orthogonal to K.
#   4. Z^{3,1} is the lattice of identify/lorentz.py: its automorphism group is {+-1} x O+(3,1; Z), and O+(3,1; Z), the
#      integer Lorentz group, is the Coxeter group [3, 4, 4], which is PGL(2, Z[i]) with complex conjugation and contains
#      the Picard group PSL(2, Z[i]) with index 4. The chamber x >= y >= z >= 0, t >= x + y + z has the walls e1 - e2 and e2 - e3 (the simple roots of SU(3))
#      and -(1; 1, 1, 1) (minus the weak root), all long, and the short wall e3, a weight of the quark doublet. Its vertices
#      are (1; 0, 0, 0), a weight of L (e_L), (2; 1, 1, 0), a weight of u^c, and K, minus the weight of e^c; its cusp
#      (1; 1, 0, 0) is minus a weight of d^c. The stabiliser of K is the Weyl group S3 x Z2 of the Standard Model.
#   5. The binary Hermitian forms over Z[i], with -2 det, are the even sublattice (index 2): the weights with 6Y even
#      (u^c, d^c, e^c, the roots and K), not those of Q and L. K is equivalent to K' = |u|^2 + |v|^2 + |u + v|^2, at
#      z = -1/2, height sqrt 3 / 2 (a form [[a, b], [conj b, c]] is placed at z = -conj(b) / c, height sqrt(ac - |b|^2) / c):
#      the corner of angle pi / 3 of the image of the vertical plane over R, which is PGL(2, Z)\H^2, the modular surface folded
#      by its mirror. The three colours are the cusps infinity, 0 and -1 around it, the reflection in the weak-isospin root
#      is complex conjugation, the Galois group of Q(i), and in PSL(2, Z[i])\H^3 the class of K is two points.
#   6. Of the nine universes of class number one, only the Picard universe has a unimodular lattice of Hermitian forms.
#      Over O_d the forms with -2 det are U + 2 (norm form of O_d), of determinant -4, -8 or -d; over Q the space is
#      <-1, 1, 1, d>, and a lattice in it with the form scaled by c has determinant -d (c^2 det P)^2. So it is unimodular
#      only when d is a square, d = 1 (Lean: ChargeLattice.unimodular_bianchi on the branch hypercharge-fermat).
# Known: W. Tan (Zenodo, 22 Oct 2026, doi:10.5281/zenodo.23578556; found by a reviewer) has the self-duality of S(U(2) x U(3))
# with this form, and its uniqueness, with every root sent to its coroot, among the Z_k quotients and among S(U(m) x U(n)).
# Friedman and Morgan (arXiv:math/0009155, 2000, sections 1-2) have the lattice, with the canonical class (here K) as
# central direction, as H^2 of the sextic del Pezzo surface. The Standard Model readings are, as far as the reviewers
# found, new.
# What this is: an exact dictionary. What it is not: a derivation. Nothing known requires a gauge group to be self-dual.
#   python3 charge_lattice.py
import itertools, math
from fractions import Fraction as F
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form


def norm(v): return v[1] ** 2 + v[2] ** 2 + v[3] ** 2 - v[0] ** 2          # v = (t; x, y, z)
def dot(v, w): return v[1] * w[1] + v[2] * w[2] + v[3] * w[3] - v[0] * w[0]
def add(v, w, k=1): return tuple(a + k * b for a, b in zip(v, w))
def refl(v, r): return add(v, r, -F(2 * dot(v, r), norm(r)))


def row_basis(vectors):
    """A basis of the lattice spanned by integer vectors (row echelon form by gcd steps)."""
    rows = [list(v) for v in vectors if any(v)]; basis = []; ncol = len(rows[0])
    for col in range(ncol):
        piv = [r for r in rows if r[col]]; rest = [r for r in rows if not r[col]]
        while len(piv) > 1:
            piv.sort(key=lambda r: abs(r[col])); p0 = piv[0]; nxt = [p0]
            for r in piv[1:]:
                q = r[col] // p0[col]; r2 = [a - q * b for a, b in zip(r, p0)]
                (nxt if r2[col] else rest).append(r2)
            piv = nxt
        if piv: basis.append(piv[0])
        rows = [r for r in rest if any(r)]
    return basis


# ---- 1. the nine groups ----------------------------------------------------------------------------------------------
def nine_groups():
    """Weights (a, b, c, q): Dynkin labels (a, b) of SU(3), c of SU(2), U(1) charge q. Triality a - b mod 3, duality c mod 2.
    A group is a pair (H, chi): H a subgroup of Z3 x Z2 and chi a character of H; its weights are those on which the
    elements (h, chi(h)) act trivially. Up to isomorphism there are nine. The signs are those of section 3, a - b = q mod 3
    and c = q mod 2 for S(U(2) x U(3)) with q = 6Y, so that Q = (1, 0, 1, 1) is a weight (the form is even in q, so the
    conjugate embedding, a - b = -q, gives the same table)."""
    conds = {"SU(3) x SU(2) x U(1)": [], "SU(3) x SO(3) x U(1)": [((0, 0, 1, 0), 2)], "SU(3) x U(2)": [((0, 0, 1, 1), 2)],
             "PSU(3) x SU(2) x U(1)": [((1, -1, 0, 0), 3)], "U(3) x SU(2)": [((1, -1, 0, -1), 3)],
             "PSU(3) x SO(3) x U(1)": [((1, -1, 0, 0), 3), ((0, 0, 1, 0), 2)], "PSU(3) x U(2)": [((1, -1, 0, 0), 3), ((0, 0, 1, 1), 2)],
             "U(3) x SO(3)": [((1, -1, 0, -1), 3), ((0, 0, 1, 0), 2)], "S(U(2) x U(3))": [((1, -1, 0, -1), 3), ((0, 0, 1, 1), 2)]}
    assert all(sum(a * b for a, b in zip((1, 0, 1, 1), c)) % m == 0 for c, m in conds["S(U(2) x U(3))"])          # Q is a weight
    print("1. the nine groups with Lie algebra su(3) + su(2) + u(1): invariant forms b = (colour) + (isospin) + kappa q q', roots of norm 2")
    roots = [(2, -1, 0, 0), (-1, 2, 0, 0), (0, 0, 2, 0)]                     # simple roots in Dynkin-label coordinates
    GA = sp.Matrix([[2, 1], [1, 2]]) / 3                                     # (lambda, lambda') for A2 on Dynkin labels, roots of norm 2
    selfdual = []
    for name, cs in conds.items():
        box = [v for v in itertools.product(range(-3, 4), repeat=4) if all(sum(a * b for a, b in zip(v, c)) % m == 0 for c, m in cs)]
        Bm = sp.Matrix(row_basis(box + [tuple(6 * (i == j) for j in range(4)) for i in range(4)])); assert Bm.shape == (4, 4)
        idx = abs(Bm.det())
        kap = sp.symbols("kappa"); G0 = sp.diag(GA, sp.Matrix([[sp.Rational(1, 2)]]), sp.Matrix([[kap]]))
        gram = Bm * G0 * Bm.T; d = sp.factor(gram.det())
        sols = [k for sgn in (1, -1) for k in sp.solve(sp.Eq(d, sgn), kap)]
        good = [k for k in sols if all(e.is_integer for e in gram.subs(kap, k))]
        # torsion of X / (root lattice) and of X^dual / (coroot lattice), by Smith normal form
        rc = sp.Matrix([Bm.T.solve(sp.Matrix(r)).T for r in roots])          # roots in the basis of X
        t1 = [abs(x) for x in smith_normal_form(rc, domain=sp.ZZ).diagonal() if abs(x) not in (0, 1)]
        co = sp.Matrix([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]]) * Bm.T      # coroots as functionals on the basis of X
        t2 = [abs(x) for x in smith_normal_form(co, domain=sp.ZZ).diagonal() if abs(x) not in (0, 1)]
        print(f"   {name:24s} index {idx} in the weights of the simply connected group;  torsion of X/roots {t1 or '-'}, of X^dual/coroots {t2 or '-'};"
              f"  unimodular integral form: {('kappa = ' + ', '.join(str(k) for k in good)) if good else 'none'}")
        if good: selfdual.append((name, good))
    assert [s[0] for s in selfdual] == ["S(U(2) x U(3))"], selfdual
    print(f"   only S(U(2) x U(3)) has one: kappa = {selfdual[0][1][0]} in the charge q = 6Y, that is b = |colour|^2 + |isospin|^2 - 6 Y^2")


# ---- 2. the family S(U(m) x U(n)) -------------------------------------------------------------------------------------
def family(M=9):
    """Invariant integral forms on X = Z^(m+n) / Z(1, ..., 1): B(e_i, e_j) = s1 [i = j] + c (i, j <= m), s2 [i = j] + c'
    (i, j > m), z (mixed), with (1, ..., 1) in the radical, so c = -(s1 + n z) / m and c' = -(s2 + m z) / n. Roots have norm
    2 s1 and 2 s2. The determinant on X is -s1^(m-1) s2^(n-1) z: on Z^(m+n), B is s1 on the vectors of sum 0 in the first
    block (m - 1 of them), s2 on those of the second (n - 1), 0 on (1, ..., 1) and -(m + n) z on the remaining direction
    (the trace of B on the span of the two block sums), and X, projected to the orthogonal complement of (1, ..., 1), has
    covolume 1 / sqrt(m + n). So |det| = |z|, the range of z below is complete, and a unimodular form has z = +-1. With
    s1 = s2 = 1 integrality is m | 1 + n z and n | 1 + m z: for z = -1, n | m - 1 is impossible (0 < m - 1 < n); for z = 1,
    n | m + 1 <= n + 1 forces n = m + 1, and then m | m + 2 forces m = 2. So {m, n} = {2, 3} for all m, n >= 2."""
    print(f"2. the family S(U(m) x U(n)), 2 <= m <= n <= {M}: invariant unimodular forms with roots of norm +-2")
    found = []
    for m in range(2, M + 1):
        for n in range(m, M + 1):
            for s1, s2 in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
                for z in range(-8, 9):
                    c, cp = F(-(s1 + n * z), m), F(-(s2 + m * z), n)
                    if c.denominator != 1 or cp.denominator != 1: continue
                    N = m + n; B = sp.zeros(N, N)
                    for i in range(N):
                        for j in range(N):
                            B[i, j] = (s1 * (i == j) + int(c)) if (i < m and j < m) else (s2 * (i == j) + int(cp)) if (i >= m and j >= m) else z
                    P = sp.Matrix([[1 if j == i else 0 for j in range(N)] for i in range(N - 1)])       # X has basis e_1 .. e_{N-1} (e_N = -sum)
                    g = P * B * P.T; assert g.det() == -s1 ** (m - 1) * s2 ** (n - 1) * z
                    if abs(g.det()) == 1:
                        ev = g.eigenvals(); pos = sum(mult for e, mult in ev.items() if e > 0)
                        found.append((m, n, s1, s2, z, pos, N - 1 - pos, "odd" if any(g[i, i] % 2 for i in range(N - 1)) else "even"))
    for f in found: print(f"   (m, n) = ({f[0]}, {f[1]}): root norms ({2 * f[2]:+d}, {2 * f[3]:+d}), mixed product z = {f[4]:+d}, signature ({f[5]}, {f[6]}), {f[7]}")
    both = sorted({(f[0], f[1]) for f in found if f[2] == 1 and f[3] == 1})
    print("   pairs with a form positive on all roots:", both); assert both == [(2, 3)]
    print("   in every case above the determinant is -s1^(m-1) s2^(n-1) z, so |det| = |z| and z = +-1; with both root norms +2, integrality")
    div = [(m, n) for m in range(2, 300) for n in range(m, 300) for z in (1, -1) if (1 + n * z) % m == 0 and (1 + m * z) % n == 0]
    print(f"   is m | 1 + n z and n | 1 + m z, which leaves only {div} for all m, n >= 2 (the argument is in family(); checked for m <= n < 300)")
    assert div == [(2, 3)]


# ---- 3, 4. the lattice Z^{3,1} ----------------------------------------------------------------------------------------
K = (3, 1, 1, 1)
A1, A2, AW, SHORT = (0, 1, -1, 0), (0, 0, 1, -1), (1, 1, 1, 1), (0, 0, 0, 1)     # e1 - e2, e2 - e3, the weak root, e3
FIELDS = {"Q = (3, 2), Y = 1/6": [(0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (-1, 0, -1, -1), (-1, -1, 0, -1), (-1, -1, -1, 0)],
          "u^c = (3bar, 1), Y = -2/3": [(2, 1, 1, 0), (2, 1, 0, 1), (2, 0, 1, 1)],
          "d^c = (3bar, 1), Y = 1/3": [(-1, -1, 0, 0), (-1, 0, -1, 0), (-1, 0, 0, -1)],
          "L = (1, 2), Y = -1/2": [(1, 0, 0, 0), (2, 1, 1, 1)],
          "e^c = (1, 1), Y = 1": [(-3, -1, -1, -1)]}


def labels(v):
    """(Dynkin labels of SU(3), Dynkin label of SU(2), 6Y) of the weight v."""
    return (dot(v, A1), dot(v, A2), dot(v, AW), dot(v, K))


def lattice():
    print("3. the lattice Z^{3,1}, v = (t; x, y, z) with x^2 + y^2 + z^2 - t^2;  K = (3; 1, 1, 1), 6Y(v) = v . K")
    R = 3; box = [v for v in itertools.product(range(-R, R + 1), repeat=4)]
    roots = [v for v in box if norm(v) == 2 and dot(v, K) == 0]
    print(f"   K . K = {norm(K)};  K is characteristic (v . v = v . K mod 2 for all v): {all((norm(v) - dot(v, K)) % 2 == 0 for v in box)};"
          f"  vectors of norm 2 orthogonal to K: {len(roots)}")
    assert len(roots) == 8 and all(any(v == r or v == tuple(-a for a in r) for r in (A1, A2, add(A1, A2), AW)) for v in roots)
    assert dot(A1, A2) == -1 and dot(A1, AW) == 0 and dot(A2, AW) == 0 and norm(AW) == 2
    print("   they are +-(e_i - e_j), an A2, and +-(1; 1, 1, 1), an A1 orthogonal to it: the roots of SU(3) x SU(2)")
    qem = lambda v: F(labels(v)[2], 2) + F(labels(v)[3], 6)                       # T3 + Y, with (1; 1, 1, 1) the positive weak root
    assert [qem(e) for e in ((0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))] == [F(2, 3)] * 3 and qem((1, 0, 0, 0)) == -1
    print("   with (1; 1, 1, 1) the positive weak root (here and below), T3 + Y is 2/3 on e1, e2, e3 and -1 on (1; 0, 0, 0): u_L in three colours and e_L")
    Mmap = sp.Matrix([[dot(e, r) for e in ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))] for r in (A1, A2, AW, K)])
    print(f"   v -> (Dynkin labels, 6Y) has determinant {Mmap.det()}: the image has index 6 in Z^4, and it is cut out by 2a + 4b + 3c + 6Y = 0 mod 6:",
          all((2 * l[0] + 4 * l[1] + 3 * l[2] + l[3]) % 6 == 0 for l in map(labels, box)))
    print("   one generation as lattice vectors (norm; Dynkin labels of SU(3), of SU(2); 6Y):")
    tot = (0, 0, 0, 0); want = {"Q": ((1, 0), 1, 1), "u^c": ((0, 1), 0, -4), "d^c": ((0, 1), 0, 2), "L": ((0, 0), 1, -3), "e^c": ((0, 0), 0, 6)}
    for name, vs in FIELDS.items():
        ls = [labels(v) for v in vs]; (hw,) = [l for l in ls if min(l[:3]) >= 0]; key = name.split(" =")[0]          # the dominant weight
        assert ((hw[0], hw[1]), hw[2], hw[3]) == want[key], (name, hw); assert len({norm(v) for v in vs}) == 1
        # the weights form one orbit of the Weyl group S3 x Z2 (reflections in A1, A2, AW)
        orb = {vs[0]}
        for _ in range(4): orb |= {tuple(int(x) for x in refl(v, r)) for v in orb for r in (A1, A2, AW)}
        assert orb == set(vs), name
        for v in vs: tot = add(tot, v)
        print(f"      {name:26s} norm {norm(vs[0]):+d}   " + "  ".join(str(v) for v in vs))
    print("   sum of the fifteen weights:", tot, "  sum of 6Y:", sum(dot(v, K) for vs in FIELDS.values() for v in vs), "  sum of (6Y)^3:", sum(dot(v, K) ** 3 for vs in FIELDS.values() for v in vs))
    assert tot == (0, 0, 0, 0)
    print("4. the integer Lorentz group: simple roots e1 - e2, e2 - e3, e3, -(1; 1, 1, 1) (minus the weak root); chamber x >= y >= z >= 0, t >= x + y + z")
    simple = {"e1 - e2": A1, "e2 - e3": A2, "e3": SHORT, "-(1; 1, 1, 1)": tuple(-a for a in AW)}
    names = list(simple);
    for i in range(4):
        for j in range(i + 1, 4):
            a, b = simple[names[i]], simple[names[j]]; c2 = F(dot(a, b) ** 2, norm(a) * norm(b)); mlab = {F(0): 2, F(1, 4): 3, F(1, 2): 4, F(3, 4): 6}[c2]
            if mlab > 2: print(f"      bond {names[i]} -- {names[j]}: {mlab}")
    print("      so the diagram is the chain  (e1 - e2) -3- (e2 - e3) -4- (e3) -4- (-(1; 1, 1, 1)):  [3, 4, 4], with the short root e3 in the third place")
    verts = {"(1; 0, 0, 0)": (1, 0, 0, 0), "(2; 1, 1, 0)": (2, 1, 1, 0), "(3; 1, 1, 1)": (3, 1, 1, 1), "(1; 1, 0, 0)": (1, 1, 0, 0)}
    who, art = {}, {}                                                        # the field of a weight, and "the" or "a" by its multiplicity
    for name, vs in FIELDS.items():
        for v in vs:
            who[v] = name.split(" =")[0]; who[tuple(-a for a in v)] = "the conjugate of " + name.split(" =")[0]
            art[v] = art[tuple(-a for a in v)] = "the" if len(vs) == 1 else "a"
    for vn, v in verts.items():
        fixing = [nm for nm, r in simple.items() if dot(v, r) == 0]
        # order of the stabiliser: the group generated by the simple reflections that fix the vertex
        gens = [sp.Matrix([[int(x) for x in refl(e, simple[nm])] for e in ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))]).T for nm in fixing]
        if norm(v) < 0:
            grp = {sp.ImmutableMatrix(sp.eye(4))}; frontier = list(grp)
            while frontier:
                new = []
                for g in frontier:
                    for h in gens:
                        gh = sp.ImmutableMatrix(g * h)
                        if gh not in grp: grp.add(gh); new.append(gh)
                frontier = new
            size = str(len(grp))
        else: size = "infinite (a cusp)"
        print(f"      vertex {vn}: norm {norm(v):+d}, 6Y = {dot(v, K):+d}, fixed by {fixing}, stabiliser of order {size}:  {art[v]} weight of {who[v]}")
    print("      the short simple root e3 = (0; 0, 0, 1) is a weight of", who[(0, 0, 0, 1)])
    # the long roots through each finite vertex
    for vn, v in list(verts.items())[:3]:
        rts = [r for r in box if norm(r) == 2 and dot(r, v) == 0]
        print(f"      norm-2 vectors orthogonal to {vn}: {len(rts)}" + {12: "  (A3 = D3: so(6))", 6: "  (A1 + A1 + A1: so(4) + su(2))", 8: "  (A2 + A1: su(3) + su(2))"}.get(len(rts), ""))


# ---- 5. Hermitian forms over Z[i] ---------------------------------------------------------------------------------------
def gmul(x, y): return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])               # Gaussian integers as pairs (re, im)
def gdet(g): x, y = gmul(g[0][0], g[1][1]), gmul(g[0][1], g[1][0]); return (x[0] - y[0], x[1] - y[1])


def congruent(g, S):
    """g S g* for g = ((p, q), (r, s)) over Z[i] and the form S = (a, c, b1, b2), that is [[a, b1 + i b2], [b1 - i b2, c]]."""
    a, c, b1, b2 = S; M = (((a, 0), (b1, b2)), ((b1, -b2), (c, 0)))
    gs = [[tuple(map(sum, zip(*(gmul(g[i][k], M[k][j]) for k in range(2))))) for j in range(2)] for i in range(2)]
    out = [[tuple(map(sum, zip(*(gmul(gs[i][k], (g[j][k][0], -g[j][k][1])) for k in range(2))))) for j in range(2)] for i in range(2)]
    assert out[0][0][1] == out[1][1][1] == 0 and out[0][1] == (out[1][0][0], -out[1][0][1])
    return out[0][0][0], out[1][1][0], out[0][1][0], out[0][1][1]


def point(S, lorentz=False):
    """S = [[a, b], [conj b, c]] = c (|v - z u|^2 + r^2 |u|^2) with z = -conj(b) / c and r^2 = (ac - |b|^2) / c^2 is the point
    (z, r) of H^3; a form of rank one, |v - z u|^2, is the cusp z, and |u|^2 (c = 0) the cusp infinity. identify/lorentz.py
    places [[|z|^2 + y^2, z], [conj z, 1]] at (z, y), that is z = b / c (lorentz=True): the image of this under z -> -conj z."""
    a, c, b1, b2 = S
    if c == 0: return "infinity"
    x, y, r2 = F(b1 if lorentz else -b1, c), F(b2, c), F(a * c - b1 * b1 - b2 * b2, c * c)
    z = str(x) if y == 0 else f"{y} i" if x == 0 else f"{x} + {y} i"
    return z if r2 == 0 else f"z = {z}, height^2 = {r2}"


def hermitian():
    print("5. the model by binary Hermitian forms S = [[a, b], [conj b, c]] over Z[i], b = b1 + i b2, with -2 det, and (t; x, y, z) = (a + c + b1 + b2; a + b1 + b2, -c - b1 - b2, b1 - b2)")
    phi = lambda a, c, b1, b2: (a + c + b1 + b2, a + b1 + b2, -c - b1 - b2, b1 - b2)
    P = sp.Matrix([phi(*(int(i == j) for j in range(4))) for i in range(4)]).T
    assert all(norm(phi(*s)) == -2 * (s[0] * s[1] - s[2] ** 2 - s[3] ** 2) for s in itertools.product(range(-2, 3), repeat=4))
    assert abs(P.det()) == 2 and all(sum(P[:, j]) % 2 == 0 for j in range(4))          # every image has t + x + y + z even
    print(f"   an isometry of determinant {P.det()}: the forms are the even sublattice t + x + y + z = 0 mod 2, of index 2, that is 6Y = x + y + z - 3t even:")
    herm = {**{nm.split(" =")[0]: vs[0] for nm, vs in FIELDS.items()}, "the roots": AW, "K": K}
    print("      " + ", ".join(f"{nm} {'yes' if dot(v, K) % 2 == 0 else 'no'}" for nm, v in herm.items()))
    assert [nm for nm, v in herm.items() if dot(v, K) % 2] == ["Q", "L"]
    def reduce(v):
        """Into the chamber by the simple reflections; returns the reduced vector and the word."""
        v = tuple(v); word = []
        if v[0] < 0: v = tuple(-a for a in v)
        simple = [("e1-e2", A1), ("e2-e3", A2), ("e3", SHORT), ("w", tuple(-a for a in AW))]
        for _ in range(200):
            for nm, r in simple:
                if dot(v, r) < 0: v = tuple(int(x) for x in refl(v, r)); word.append(nm); break
            else: return v, word
        raise RuntimeError
    S1 = (2, 2, 1, 0); Kh = phi(*S1); print(f"   K' = [[2, 1], [1, 2]], the form |u|^2 + |v|^2 + |u + v|^2: vector {Kh}, norm {norm(Kh)}, reduces to {reduce(Kh)[0]}")
    assert reduce(Kh)[0] == K and point(S1) == "z = -1/2, height^2 = 3/4"
    print(f"   placing [[a, b], [conj b, c]] = c (|v - z u|^2 + r^2 |u|^2) at z = -conj(b) / c, height r = sqrt(ac - |b|^2) / c, K' is at {point(S1)}")
    print(f"   (identify/lorentz.py places a form at z = b / c, the image under z -> -conj z: there K' is at {point(S1, True)})")
    cusps = {"|u|^2": (1, 0, 0, 0), "|v|^2": (0, 1, 0, 0), "|u + v|^2": (1, 1, 1, 0)}
    for nm, S in cusps.items():
        v = phi(*S); print(f"   {nm:10s} the cusp {point(S):8s} (in lorentz.py {point(S, True):8s}) -> {v}, norm {norm(v)}, K' . v = {dot(v, Kh)}  (6Y = -2: the conjugate of d^c)")
    assert [point(S) for S in cusps.values()] == ["infinity", "0", "-1"] and all(norm(phi(*S)) == 0 and dot(phi(*S), Kh) == -2 for S in cusps.values())
    d = [add(phi(*a), phi(*b), -1) for a, b in itertools.permutations(cusps.values(), 2)]
    print("   their six differences have norm", {norm(v) for v in d}, "and K' . v =", {dot(v, Kh) for v in d}, ": the colour roots")
    # the weak root in this model, and its reflection against complex conjugation b -> conj b
    weak = [v for v in itertools.product(range(-3, 4), repeat=4) if norm(phi(*v)) == 2 and dot(phi(*v), Kh) == 0 and all(dot(phi(*v), x) == 0 for x in d)]
    print("   roots orthogonal to K' and to colour, as (a, c, b1, b2):", weak, " that is S = [[0, +-i], [-+i, 0]]")
    assert sorted(weak) == [(0, 0, 0, -1), (0, 0, 0, 1)]
    r = phi(0, 0, 0, 1); ok = all(tuple(int(x) for x in refl(phi(a, c, b1, b2), r)) == phi(a, c, b1, -b2) for a, c, b1, b2 in itertools.product(range(-3, 4), repeat=4))
    print("   the reflection in it is b -> conj b, complex conjugation, on all forms in a box:", ok); assert ok
    # the vertical plane over R (b real) and the mirror diag(i, -i), of determinant 1
    mir = (((0, 1), (0, 0)), ((0, 0), (0, -1)))
    assert gdet(mir) == (1, 0) and all(congruent(mir, S) == (S[0], S[1], -S[2], -S[3]) for S in itertools.product(range(-2, 3), repeat=4))
    print(f"   diag(i, -i), of determinant 1, maps b to -b, so (z, r) to (-z, r): K' to [[2, -1], [-1, 2]], at {point(congruent(mir, S1))}. It preserves the")
    print("   vertical plane over R (b real, the mirror of conjugation), as PSL(2, Z) does, and is the mirror x -> -x there: the image of the plane in")
    print("   PSL(2, Z[i])\\H^3 is PGL(2, Z)\\H^2 (argued, not computed), the modular surface folded by its mirror, and K' (x + i r = -1/2 + i sqrt 3 / 2) is its corner of angle pi / 3")
    # The class of K in PSL(2, Z[i])\H^3. O+(3,1; Z) is PGL(2, Z[i]) with conjugation (identify/lorentz.py), and
    # PGL(2, Z[i]) = PSL(2, Z[i]) u PSL(2, Z[i]) diag(1, i): det g is a unit, and scaling g by a unit u multiplies det g by
    # u^2 = +-1. So O+(3,1; Z) is the union of PSL(2, Z[i]) h for h = 1, diag(1, i), conj and diag(1, i) conj; conjugation
    # fixes K', so the class of K is the PSL(2, Z[i])-orbits of K' and K'' = diag(1, i) K' diag(1, i)*. If g K' g* is K'' or K',
    # each row w of g has |w|^2 <= w K' w* = 2, as K' - 1 = [[1, 1], [1, 1]] >= 0: its entries are x + i y with |x|, |y| <= 1.
    S2 = congruent((((1, 0), (0, 0)), ((0, 0), (0, 1))), S1); assert S2 == (2, 2, 0, -1) and reduce(phi(*S2))[0] == K
    ent = [(x, y) for x in (-1, 0, 1) for y in (-1, 0, 1)]
    sl = [g for g in itertools.product(itertools.product(ent, repeat=2), repeat=2) if gdet(g) == (1, 0)]
    to2 = [g for g in sl if congruent(g, S1) == S2]; stab = [g for g in sl if congruent(g, S1) == S1]
    assert not to2 and len(stab) == 12
    print(f"   in PSL(2, Z[i])\\H^3 the class of K is two points: K' and K'' = diag(1, i) K' diag(1, i)* = [[2, -i], [i, 2]], at {point(S2)} (over Re z = 0).")
    print("   O+(3,1; Z) = PSL(2, Z[i]) {1, diag(1, i), conj, diag(1, i) conj} (PGL(2, Z[i]) has index 2 over PSL(2, Z[i]), complex conjugation another 2),")
    print(f"   conjugation fixes K', and no g in SL(2, Z[i]) maps K' to K'': none of the {len(sl)} with entries x + i y, |x|, |y| <= 1, which every such g has.")
    print(f"   The same search gives the stabiliser of K' in PSL(2, Z[i]): order {len(stab) // 2}, all the rotations among the 12 elements fixing K (section 4)")


def universes():
    print("6. the nine universes of class number one: binary Hermitian forms [[a, b], [conj b, c]] over O_d, b = x + y w, with -2 det")
    sq = []
    for d in (1, 2, 3, 7, 11, 19, 43, 67, 163):
        # the norm form of O_d in the basis 1, w: w = sqrt(-d) for d = 1, 2, and w = (1 + sqrt(-d)) / 2 for d = 3 mod 4
        nf = sp.Matrix([[1, 0], [0, d]]) if d in (1, 2) else sp.Matrix([[1, sp.Rational(1, 2)], [sp.Rational(1, 2), sp.Rational(d + 1, 4)]])
        G = sp.diag(sp.Matrix([[0, -1], [-1, 0]]), 2 * nf)                     # v . v = 2 N(b) - 2 a c, basis (a, c, x, y)
        assert all(e.is_integer for e in G) and all(G[i, i] % 2 == 0 for i in range(4))   # an even lattice
        D = G.det(); core = sp.factorint(abs(D)); sqf = sp.prod(p for p, e in core.items() if e % 2)
        assert sqf == d                                                         # -det G is d times a square
        print(f"   d = {d:3d}: determinant {D}, = -{d} times a square; unimodular overlattice: {'yes, index ' + str(sp.sqrt(abs(D))) if sp.sqrt(abs(D)).is_integer else 'no'}")
        if sp.sqrt(abs(D)).is_integer: sq.append(d)
    assert sq == [1]
    print("   Over Q the space is <-1, 1, 1, d>: a lattice in it with the form scaled by c has Gram c P^T G P, of determinant c^4 det(P)^2 det G,")
    print("   -d times a rational square. The group is Zariski dense, so every lattice and form it preserves is of this kind: unimodular only for d = 1,")
    print("   where the forms are the even sublattice of Z^{3,1} (section 5), and signature (3, 1) forbids an even unimodular lattice: Z^{3,1} is the one.")


if __name__ == "__main__":
    nine_groups(); family(); lattice(); hermitian(); universes()
