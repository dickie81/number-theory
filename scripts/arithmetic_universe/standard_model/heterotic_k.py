# Is K a vacuum of a consistent string? The universe in the nine-dimensional heterotic string without supersymmetry.
#
# coupling_potential.py leaves open the spectrum of a consistent string with the currents massless at K. The
# nine-dimensional heterotic string without supersymmetry, the O(16) x O(16) string on a circle (to which five of the
# tachyonic ten-dimensional strings are T-dual), has the structure of Z^{3,1} and its shadow (Fraiman, Grana, Parra De
# Freitas and Sethi, arXiv:2307.13745, section 3). The charges of its bosons form an odd unimodular lattice of
# signature (17, 1), Gamma_v + Gamma_0 = U + E8 + Z^8, that is I_{17,1}: the even vectors (Gamma_v) carry vectors and
# their scalar partners, the odd ones (Gamma_0) scalars (v . v = 1) and right-moving vectors (v . v = -1). The charges
# of its fermions form the shadow (Gamma_s and Gamma_c). With p_R^2 = (v . u)^2 and P_L^2 = v . v + p_R^2 at a point
# u of the moduli space (radius and Wilson lines; u timelike, of norm -1), a vector of Gamma_v or of the shadow with
# v . v = 2 and p_R = 0 is a massless gauge boson or fermion, and a vector of Gamma_0 with v . v = 1 is a scalar of
# mass^2 -2 (1 - p_R^2), a tachyon when p_R^2 < 1 (their (3.39) to (3.42)). The script calls u a coupling, as
# enhanced_symmetry.py does.
#   The slice. Z^{3,1} is unimodular, so a copy of it in I_{17,1} splits off: I_{17,1} = Z^{3,1} + N, N unimodular,
#   positive definite, of rank 14, and odd, since 14 is not a multiple of 8. There are four such N: Z^14, E8 + Z^6,
#   D12+ + Z^2 and E7^2+ (Conway and Sloane, SPLAG, table 16.7). The couplings u in Z^{3,1} (x) R form a totally
#   geodesic H^3 in the moduli space H^17, on which the T-duality group contains O(Z^{3,1}): the universe of
#   enhanced_symmetry.py, with Wilson lines that leave the gauge symmetry of N unbroken. Gamma_v and Gamma_0 are the
#   even and odd vectors of Z^{3,1} + N, and the shadow is the sum of the shadows, (Z^4 + K/2) + shadow(N).
#   1. At K = (3; 1, 1, 1) every N gives a point of maximal enhancement (rank 17), with su(3) + su(2) from the eight
#      roots of A2 + A1 in K-perp. The script counts, for each N, the roots (N_b), the massless fermions (N_f) and the
#      non-positive masses^2 in Gamma_0, and finds four rows of Fraiman et al.'s table 8 of the 107 maximal
#      enhancements: no. 67 (A1 + A2 + D14, from Z^14), no. 102 (A1 + A2 + D6 + E8), no. 58 (A1 + 2 A1 + A2 + D12)
#      and no. 98 (A1 + A2 + 2 E7). All four are tachyonic: the twelve odd vectors v with v . v = 1 and v . K = +-1
#      give p_R^2 = 1/6 and m^2 = -5/3, a complex scalar with the quantum numbers of the quark doublet Q, (3, 2) with
#      6Y = v . K = 1 (charge_lattice.py). For E7^2+ it is the only tachyon, and the massless fermions are
#      (56, 1; 1, 2) + (1, 56; 1, 2) of e7 + e7 + su(3) + su(2). At K the right-moving direction is K itself, so
#      p_R = v . K / sqrt 6 = sqrt 6 Y: hypercharge is the charge of the right-moving U(1), the graviphoton. A massless
#      state needs p_R = 0, or p_R^2 = 1 for a scalar or right-moving vector of Gamma_0, which would need
#      (v . K)^2 = 6; so every massless state at K has Y = 0, whereas every chiral fermion of the Standard Model has
#      Y != 0.
#   2. Every point of the slice has a tachyon. At a chamber point u = (t; x, y, z), x >= y >= z >= 0, t >= x + y + z,
#      the odd vector (0; 0, 0, 1) has p_R = z, and 1 = t^2 - x^2 - y^2 - z^2 >= (x + y + z)^2 - x^2 - y^2 - z^2 =
#      2 (xy + yz + zx) >= 6 z^2, with equality only at K: every point has a tachyon of mass^2 at most -5/3. And z is
#      the least |p_R| over the vectors of norm 1 of Z^{3,1}: the simple roots (0; 1, -1, 0), (0; 0, 1, -1),
#      (0; 0, 0, 1) and -(1; 1, 1, 1) of Vinberg's chamber form a basis of Z^4 and have nonnegative products with u;
#      every vector of norm 1 is a root (all are equivalent, the orthogonal complement of each being I_{2,1}), so +- a
#      nonnegative combination of them, with coefficient at least 1 on the short root (0; 0, 0, 1), since a root
#      without it would be one of A2 + A1, of norm 2. So within the slice K is where the scalars charged under Z^{3,1}
#      alone are least tachyonic, the largest gap once more, now among the odd vectors. For E7^2+ these are the only
#      tachyons, since a vector (v, w) of norm 1 with w != 0 has v . v <= -1 and so p_R^2 >= 1; for the other three N
#      the vectors of norm 1 of N give tachyons of mass^2 -2 at every point of the slice. Off the slice, at u' = a + b
#      with b in N (x) R, the p_R^2 of every vector of Z^{3,1} grows by the factor 1 + b . b: Wilson lines that break
#      the symmetry of N lift these tachyons, so K is the least tachyonic point only within the slice.
#   3. The universe sits in the string a second way, through the even sublattice of Z^{3,1} alone, and then nothing is
#      tachyonic. Put the Wilson line in two directions of one block, A = (a1, a2, 0^14), in their coordinates
#      |w, n; pi>, <Z|Z> = 2nw + pi . pi, where p_R = (n - E w - pi . A) / (sqrt 2 R) and E = R^2 + A^2/2. The charges
#      in the plane of (w, n, pi1, pi2) form U + D2 (the first block of pi must be in the class 0, so pi1 + pi2 is
#      even), and psi(w, n, pi1, pi2) = (w - n + pi1; pi1 - n, w + pi1, -pi2) is an isometry of U + Z^2 onto Z^{3,1}
#      taking U + D2 to the even sublattice, the weights with 6Y even, which are the binary Hermitian forms over Z[i]
#      (charge_lattice.py), and the half-integral points to the shadow. The right-moving direction is psi(1, -E, -A) =
#      (1 + E - a1; E - a1, 1 - a1, a2), so the slice is this universe again, Vinberg's chamber being the Wilson lines
#      in the triangle 0 <= a2 <= a1 <= 1 - a2 with E >= 1: its walls x = y, y = z, z = 0 and t = x + y + z are E = 1,
#      a1 + a2 = 1, a2 = 0 and a1 = a2. Its corners are the triangle's at E = 1, where all eight tachyon-free maximal
#      enhancements lie (their table 3): V2 is A = 0 at the self-dual radius, E1 is A = (1, 0), K is A = (1/2, 1/2);
#      its cusp is R -> infinity, the ten-dimensional O(16) x O(16) string. The chamber's reflections are dualities of
#      the string: three are reflections in roots of Gamma_v, and a2 -> -a2 is, with pi3 -> -pi3, two sign changes in
#      one block.
#      Write a charge as x + y, x in the plane and y in its complement T, whose roots are D6 + D8, massless on the
#      whole slice. For a vector of Gamma_0, y . y >= 2 (at least 3, 2, 5/2, 5/2 as x is even, odd or in either class
#      of the shadow), so x . x = 1 - y . y <= -1 and p_R^2 = (x . u)^2 >= 1 (u of norm -1): no point of the slice has
#      a tachyon, and a massless scalar of Gamma_0 needs u = +-x of norm -1, which in the chamber is E1 alone. The
#      tachyon of section 1 had x odd, 6Y = +-1, and y = 0; here a charge with 6Y odd, a doublet's, comes with one of
#      T. A massless state needs x . u = 0, so x = 0 or x . x is 2 (x even), 1 (x odd) or 1/2 (x in the shadow), and
#      then x or 2x is a root of Z^{3,1}, whose mirror does not cross Vinberg's chamber: inside the chamber the
#      massless states are the 172 roots of T and 320 fermions, all with x = 0, and each wall adds those of its
#      reflection (on z = 0, so(12) becomes so(14)).
#      The corners are three of their eight tachyon-free maximal enhancements, recomputed here: K is their no. 40,
#      su(3) + su(2) + so(12) + so(16), the only one of the eight with su(3) + su(2) among its factors; V2 is no. 41,
#      su(2) + so(16) + so(16); E1 is no. 51, so(18) + so(16), with 256 massless scalars, half of which become tachyons
#      once a Wilson line off the slice breaks the so(16), the energy then dropping to -infinity (a knife edge). Their
#      table 5 gives the one-loop energy, 383.5, 431.4 and 305.0 in units of (4 pi^2 alpha')^(-9/2), and the
#      eigenvalues of its Hessian on the 17 moduli, of signatures (2+, 15-), (1+, 16-) and (9+, 8-). The Weyl group of
#      the gauge algebra fixes the point and acts on its tangent space as on the Cartan subalgebra, so the Hessian is a
#      multiple of the identity on the Cartan of each simple factor (Schur), and the multiplicities fix which: positive
#      on su(3) at K, on su(2) at V2 and on so(18) at E1, negative on the rest. (A sentence of their section 5.2.1
#      calls no. 40 a local minimum in a plot through it; these eigenvalues say otherwise.) The slice's directions are,
#      at K, the Cartan of su(3) and that of su(2), along W, the edge to E1; at V2 the su(2) and two in one so(16); at
#      E1 three in so(18). So on this slice the one-loop energy has a local minimum at E1, a saddle of index 1 at K,
#      falling towards E1 along W, and a saddle of index 2 at V2. With the stabilisers 48, 12 and 16,
#      1/48 - 1/12 + 1/16 = 0, the orbifold Euler characteristic of the chamber, as Morse theory requires if these are
#      the only critical points (the energy tends to +infinity at the cusp, their section 5.2.1): the count is
#      consistent with that, not a proof of it. At K the energy rises only along the Cartan of su(3): it is stable
#      against the Wilson lines that would break colour and unstable against those that break su(2) to u(1), or the
#      hidden so(12) + so(16). So it keeps colour and not isospin, as the Standard Model does, though by an adjoint
#      Wilson line, which keeps the rank, where the Standard Model uses a doublet. The free-particle energy with the
#      statistics of the first slice (coupling_potential.py, section 6) agrees in part: it too has a minimum at E1 and
#      falls from K along W, but in nine dimensions K is a saddle of index 1 only when the fermions outweigh the bosons
#      more than 2.17 to 1.
# Conclusion: the consistent string with this structure realises K in each slice, always with the currents of
# su(3) + su(2) massless and every massless state of hypercharge 0. Where Z^{3,1} itself is in the charges, K carries a
# tachyon with the quantum numbers of Q, and every point of that slice has a tachyon. Through the even sublattice alone
# nothing is tachyonic and K is the string's one tachyon-free point of maximal enhancement with su(3) + su(2) among its
# factors, but the one-loop energy has a saddle there, stable only along the Cartan of su(3), and falls from it towards
# E1, where the gauge algebra is so(18) + so(16). Either way the string does not hold the couplings at K.
# Run: python3 heterotic_k.py (pure Python, a few seconds).

import itertools
import random
from collections import Counter
from fractions import Fraction as Fr

K = (3, 1, 1, 1)
HALF = Fr(1, 2)


def dot(v, w):
    return -v[0] * w[0] + v[1] * w[1] + v[2] * w[2] + v[3] * w[3]


def counts(vectors):
    """Norm counts of a list of vectors (tuples of Fractions) in a positive definite lattice."""
    return Counter(sum(x * x for x in v) for v in vectors)


# Short vectors of the positive definite pieces, by class (even, odd, shadow), up to norm 2.
def small_ints(m):
    """The integer vectors of norm at most 2 in Z^m: at most two coordinates +-1."""
    yield (0,) * m
    for i in range(m):
        for s in (1, -1):
            yield tuple(s if k == i else 0 for k in range(m))
    for i, j in itertools.combinations(range(m), 2):
        for s, r in itertools.product((1, -1), repeat=2):
            yield tuple(s if k == i else r if k == j else 0 for k in range(m))


def z_classes(m):
    ints = counts(small_ints(m))
    even = Counter({n: c for n, c in ints.items() if n % 2 == 0})
    odd = Counter({n: c for n, c in ints.items() if n % 2 == 1})
    # the shadow Z^m + (1/2)^m: least norm m/4, from the 2^m vectors with every coordinate +-1/2, the next m/4 + 2
    shadow = Counter({Fr(m, 4): 2 ** m}) if m <= 8 else Counter()
    return even, odd, shadow


def e8_roots():
    ints = [v for v in itertools.product((-1, 0, 1), repeat=8) if sum(x * x for x in v) == 2]
    halves = [v for v in itertools.product((-HALF, HALF), repeat=8) if sum(1 for x in v if x < 0) % 2 == 0]
    roots = [tuple(Fr(x) for x in v) for v in ints] + halves
    assert len(roots) == 240
    return roots


def e8_classes():
    c = Counter({0: 1, 2: 240})
    return c, Counter(), c                    # even unimodular: no odd vectors, and the shadow is E8 itself


def d12plus_classes():
    ints = list(small_ints(12))
    even = counts(v for v in ints if sum(v) % 2 == 0)        # D12
    shadow = counts(v for v in ints if sum(v) % 2 == 1)      # D12 + the vector class
    # the two spinor classes, all coordinates +-1/2, have norm 3: one is the odd part of D12+, the other in the shadow
    return even, Counter(), shadow


def e7sq_classes():
    """E7 = roots of E8 orthogonal to a = (1/2)^8; E7* = projection of E8; class = (x . a) mod 2."""
    a = (HALF,) * 8
    proj = {0: Counter({0: 1}), 1: Counter()}
    for r in e8_roots():
        k = sum(x * y for x, y in zip(r, a))
        if k == 0:
            proj[0][2] += 1
        elif k == 1:                          # x - a/2 has norm 2 - 1/2 = 3/2
            proj[1][Fr(3, 2)] += 1
    assert proj[0][2] == 126 and proj[1][Fr(3, 2)] == 56
    def conv(A, B):
        C = Counter()
        for n, c in A.items():
            for m, d in B.items():
                if n + m <= 2:
                    C[n + m] += c * d
        return C
    even = conv(proj[0], proj[0])             # E7 + E7
    odd = conv(proj[1], proj[1])              # (56, 56) coset, norm >= 3
    shadow = conv(proj[1], proj[0]) + conv(proj[0], proj[1])
    return even, odd, shadow


def direct_sum(A, B):
    (ea, oa, sa), (eb, ob, sb) = A, B
    def conv(X, Y):
        C = Counter()
        for n, c in X.items():
            for m, d in Y.items():
                if n + m <= 2:
                    C[n + m] += c * d
        return C
    return conv(ea, eb) + conv(oa, ob), conv(ea, ob) + conv(oa, eb), conv(sa, sb)


COMPLEMENTS = {
    "Z^14": (z_classes(14), "67", "A1 + A2 + D14", 372, 0, {Fr(-2), Fr(-5, 3), Fr(-2, 3)}),
    "E8 + Z^6": (direct_sum(e8_classes(), z_classes(6)), "102", "A1 + A2 + D6 + E8", 308, 128,
                 {Fr(-2), Fr(-5, 3), Fr(-2, 3)}),
    "D12+ + Z^2": (direct_sum(d12plus_classes(), z_classes(2)), "58", "A1 + 2 A1 + A2 + D12", 276, 192,
                   {Fr(-2), Fr(-5, 3), Fr(-2, 3)}),
    "E7^2+": (e7sq_classes(), "98", "A1 + A2 + 2 E7", 260, 224, {Fr(-5, 3)}),
}


def z31_vectors(shift):
    rng = range(-5, 6)
    for v in itertools.product(rng, repeat=4):
        w = tuple(Fr(x) + shift for x in v)
        if dot(w, K) ** 2 <= 6 and dot(w, w) <= 2:       # p_R^2 <= 1 and P_L^2 <= 3: all that can matter
            yield w


def spectrum(N):
    even, odd, shadow = N
    allN = even + odd
    lat = list(z31_vectors(Fr(0)))
    sh = list(z31_vectors(HALF))
    nb = sum(allN[2 - dot(v, v)] for v in lat if dot(v, K) == 0 and dot(v, v) <= 2)
    nf = sum(shadow[2 - dot(v, v)] for v in sh if dot(v, K) == 0 and dot(v, v) <= 2)
    masses = Counter()
    for v in lat:
        n = 1 - dot(v, v)                     # the norm of the N part
        if n >= 0 and allN[n]:
            pr2 = Fr(dot(v, K) ** 2, 6)
            if pr2 <= 1:
                masses[-2 * (1 - pr2)] += allN[n]
    return nb, nf, masses


def check_k():
    print("1. The slice through Z^{3,1} at K, for each complement N (Fraiman et al., table 8):")
    for name, (N, row, alg, nb0, nf0, m0) in COMPLEMENTS.items():
        nb, nf, masses = spectrum(N)
        assert (nb, nf, set(masses)) == (nb0, nf0, m0), (name, nb, nf, masses)
        ms = ", ".join(f"{m} ({c})" for m, c in sorted(masses.items()))
        print(f"  N = {name:10s} no. {row:>3s}  {alg:22s} N_b = {nb}, N_f = {nf}, tachyon masses^2 (charges): {ms}")
    # the representation content at K, from the Z^{3,1} parts
    a1, a2, w = (0, 1, -1, 0), (0, 0, 1, -1), (-1, -1, -1, -1)        # simple roots of A2, and the root of A1
    tach = [v for v in z31_vectors(Fr(0)) if dot(v, v) == 1 and dot(v, K) == 1]
    labels = Counter((dot(v, a1), dot(v, a2), dot(v, w)) for v in tach)
    assert len(tach) == 6 and labels == Counter({(1, 0, 1): 1, (1, 0, -1): 1, (-1, 1, 1): 1, (-1, 1, -1): 1,
                                                 (0, -1, 1): 1, (0, -1, -1): 1}), labels
    ferm = [v for v in z31_vectors(HALF) if dot(v, K) == 0 and dot(v, v) == HALF]
    assert sorted(ferm) == sorted([(HALF,) * 4, (-HALF,) * 4])
    assert all((dot(v, a1), dot(v, a2), abs(dot(v, w))) == (0, 0, 1) for v in ferm)
    print("  the tachyons' Z^{3,1} parts, v . v = 1 and v . K = 1: Dynkin labels of the 3 of su(3) (each twice) times"
          " +-1 of su(2), so (3, 2) and its conjugate;")
    print("  the fermions' parts, +-(1/2; 1/2, 1/2, 1/2): su(3) singlets, su(2) doublets")


def coefficients(v):
    """v as a combination of the simple roots (0; 1, -1, 0), (0; 0, 1, -1), (0; 0, 0, 1), -(1; 1, 1, 1): integral, so
    they are a basis of Z^4."""
    t, x, y, z = v
    return (x - t, x + y - 2 * t, x + y + z - 3 * t, -t)


def check_slice(trials=20000):
    print("2. Every point of the slice has a tachyon:")
    simple = [(0, 1, -1, 0), (0, 0, 1, -1), (0, 0, 0, 1), (-1, -1, -1, -1)]
    for v in itertools.product(range(-3, 4), repeat=4):
        c = coefficients(v)
        assert tuple(sum(ci * a[k] for ci, a in zip(c, simple)) for k in range(4)) == v
    odd1 = [v for v in itertools.product(range(-6, 7), repeat=4) if dot(v, v) == 1]
    for v in odd1:                            # +- a positive root, with coefficient >= 1 on the short simple root
        c = coefficients(v)
        assert all(ci >= 0 for ci in c) and c[2] >= 1 or all(ci <= 0 for ci in c) and c[2] <= -1, (v, c)
    assert min(dot(v, K) ** 2 for v in odd1) == 1                # at K the least p_R^2 is exactly 1/6
    rnd = random.Random(1)
    done = 0
    while done < trials:
        z, y, x = sorted(rnd.uniform(0, 1.3) for _ in range(3))
        t2 = 1 + x * x + y * y + z * z
        if t2 < (x + y + z) ** 2 or t2 > 2.5 ** 2:
            continue
        u = (t2 ** 0.5, x, y, z)
        # a vector of norm 1 with |v . u| <= z has majorant 1 + 2 (v . u)^2 <= 4/3, and the least eigenvalue of the
        # majorant is (t - sqrt(t^2 - 1))^2, so every coordinate is at most sqrt(4/3) (t + sqrt(t^2 - 1)) < 6.5
        assert (4 / 3) ** 0.5 * (u[0] + (t2 - 1) ** 0.5) < 6.5
        assert z * z <= 1 / 6 + 1e-12
        assert abs(min(dot(v, u) ** 2 for v in odd1) - z * z) < 1e-9
        done += 1
    print(f"  the simple roots are a basis of Z^4, every vector of norm 1 with coordinates up to 6 is +- a positive"
          f" root with coefficient >= 1 on (0; 0, 0, 1), and at {trials} chamber points with t <= 2.5 the least p_R^2"
          f" over them is z^2 <= 1/6 (exhaustively), so m^2 <= -5/3, with equality only at K")


# 3. The even sublattice: the Wilson line in two directions of one block, in Fraiman et al.'s coordinates |w, n; pi>,
# pi in Q^16 = (first block | second block), with the sectors given by the classes of the two blocks.
SECTOR = {("0", "0"): "v", ("s", "s"): "v", ("v", "c"): "0", ("c", "v"): "0",
          ("s", "0"): "s", ("0", "s"): "s", ("v", "v"): "c", ("c", "c"): "c"}
CORNERS = {    # (R^2, a1, a2), their number, algebra by root counts, N_b, N_f, massless scalars; tables 3, 5 and 8
    "K": ((Fr(3, 4), HALF, HALF), "40", [2, 6, 60, 112], 180, 384, 0),
    "V2": ((Fr(1), Fr(0), Fr(0)), "41", [2, 112, 112], 226, 512, 0),
    "E1": ((Fr(1, 2), Fr(1), Fr(0)), "51", [112, 144], 256, 416, 256),
}
TABLE5 = {"K": (383.5, {544: 2, -307: 15}), "V2": (431.4, {831: 1, -306: 16}), "E1": (305.0, {588: 9, -1283: 8})}
RANK = {2: 1, 6: 2, 60: 6, 112: 8, 144: 9}                 # A1, A2, D6, D8, D9 by their numbers of roots
WALLS = {     # (R^2, a1, a2): (N_b, N_f), on the walls and edges of the chamber; inside it, 172 and 320
    (Fr(27, 32), HALF, Fr(1, 4)): (174, 320),          # x = y, E = 1: the root (0; 1, -1, 0)
    (Fr(11, 9), Fr(2, 3), Fr(1, 3)): (174, 320),       # y = z, a1 + a2 = 1: (0; 0, 1, -1)
    (Fr(11, 8), HALF, Fr(0)): (196, 352),              # z = 0, a2 = 0: so(12) becomes so(14)
    (Fr(25, 18), Fr(1, 3), Fr(1, 3)): (174, 384),      # t = x + y + z, a1 = a2: -(1; 1, 1, 1)
    (Fr(7, 8), HALF, Fr(0)): (198, 352),               # the edges from E1 to V2,
    (Fr(13, 18), Fr(2, 3), Fr(1, 3)): (178, 320),      # from E1 to K
    (Fr(15, 16), Fr(1, 4), Fr(1, 4)): (176, 384),      # and from V2 to K
}


def block_class(integral, parity):
    return ("0", "v")[parity] if integral else ("s", "c")[parity]


def psi(w, n, p1, p2):
    """U + Z^2 -> Z^{3,1}, an isometry: w (1; 0, 1, 0) + n (-1; -1, 0, 0) + p1 (1; 1, 1, 0) + p2 (0; 0, 0, -1)."""
    return (w - n + p1, p1 - n, w + p1, -p2)


def psi_inv(v):
    t, x, y, z = v
    return (t - x, y - t, x + y - t, -z)


def t_parts():
    """The parts (pi_3, .., pi_8 | pi_9, .., pi_16) of norm at most 3, as (twice the vector, norm, whether the first
    six are integral, the parity of their sum, the class of the second block)."""
    out = []
    six = [v for v in itertools.product((-2, 0, 2), repeat=6) if sum(x * x for x in v) <= 12]
    six += list(itertools.product((-1, 1), repeat=6))                       # half-integral: norm 3/2
    eight = [v for v in itertools.product((-2, 0, 2), repeat=8) if sum(x * x for x in v) <= 12]
    eight += list(itertools.product((-1, 1), repeat=8))                     # half-integral: norm 2
    for r in six:
        nr = sum(x * x for x in r)
        for s in eight:
            ns = sum(x * x for x in s)
            if nr + ns <= 12:
                cls2 = block_class(s[0] % 2 == 0, (sum(s) // 2) % 2)
                out.append((r + s, Fr(nr + ns, 4), r[0] % 2 == 0, (sum(r) // 2) % 2, cls2))
    return out


T_PARTS = t_parts()
T_COUNTS = {}
for _v, _n, _int, _par, _cls in T_PARTS:
    T_COUNTS.setdefault((_int, _par, _cls), Counter())[_n] += 1


def sector(plane_integral, plane_parity, t_key):
    integral, parity, cls2 = t_key
    if integral != plane_integral:
        return None
    return SECTOR.get((block_class(integral, (plane_parity + parity) % 2), cls2))


def plane_parts(R2, a1, a2):
    """The (w, n, pi1, pi2) that can carry a state with P_L^2 <= 2 and p_R^2 <= 1 at (R^2, a1, a2), with their norm
    and p_R^2, from p_R = (n - E w - pi . A) / (sqrt 2 R) and p_L - p_R = sqrt 2 R w."""
    E = R2 + (a1 * a1 + a2 * a2) / 2
    R = float(R2) ** 0.5
    W = int((2 ** 0.5 + 1) / (2 ** 0.5 * R)) + 1
    for w in range(-W, W + 1):
        for half in (Fr(0), HALF):
            def near(c):                  # |pi_i + w a_i| <= sqrt 2
                lo = int(float(c - half) - 2) - 1
                return [k + half for k in range(lo, lo + 6) if (k + half - c) ** 2 <= 2]
            for p1 in near(-w * a1):
                for p2 in near(-w * a2):
                    if (p1 + w * a1) ** 2 + (p2 + w * a2) ** 2 > 2:
                        continue
                    centre = E * w + a1 * p1 + a2 * p2
                    for n in range(int(float(centre) - 2 * R) - 1, int(float(centre) + 2 * R) + 2):
                        pr2 = (n - centre) ** 2 / (2 * R2)
                        xx = 2 * n * w + p1 * p1 + p2 * p2
                        if pr2 <= 1 and xx + pr2 <= 2:
                            yield (w, n, p1, p2), half == 0, int(p1 + p2) % 2, xx, pr2


def picard_spectrum(R2, a1, a2):
    nb = nf = 0
    scalars = Counter()
    for _, integral, parity, xx, pr2 in plane_parts(R2, a1, a2):
        for key, norms in T_COUNTS.items():
            sec = sector(integral, parity, key)
            if sec is None:
                continue
            for ny, c in norms.items():
                vv = xx + ny
                if vv == 2 and pr2 == 0:
                    if sec == "v":
                        nb += c
                    elif sec in "sc":
                        nf += c
                elif sec == "0" and vv == 1:
                    scalars[-2 * (1 - pr2)] += c
    return nb, nf, scalars


def picard_roots(R2, a1, a2):
    roots = []
    for x, integral, parity, xx, pr2 in plane_parts(R2, a1, a2):
        if pr2 != 0:
            continue
        for y, ny, i6, par6, cls2 in T_PARTS:
            if xx + ny == 2 and sector(integral, parity, (i6, par6, cls2)) == "v":
                roots.append((x, y))
    return roots


def components(roots):
    def ip(a, b):
        (w, n, p1, p2), y = a
        (w2, n2, q1, q2), y2 = b
        return n * w2 + n2 * w + p1 * q1 + p2 * q2 + Fr(sum(i * j for i, j in zip(y, y2)), 4)
    parent = list(range(len(roots)))
    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    for i, j in itertools.combinations(range(len(roots)), 2):
        if ip(roots[i], roots[j]) != 0:
            parent[find(i)] = find(j)
    comps = {}
    for i, r in enumerate(roots):
        comps.setdefault(find(i), []).append(r)
    return list(comps.values())


def coxeter_order(roots):
    """The order of the group generated by the reflections of Z^{3,1} in the given roots (a finite group)."""
    def refl(a):
        return lambda v: tuple(v[k] - Fr(2 * dot(v, a), dot(a, a)) * a[k] for k in range(4))
    gens = [refl(a) for a in roots]
    probe = (Fr(7), Fr(3), Fr(2), Fr(1))                 # a vector fixed by no reflection, so orbit = group
    seen, todo = {probe}, [probe]
    while todo:
        v = todo.pop()
        for g in gens:
            u = g(v)
            if u not in seen:
                seen.add(u)
                todo.append(u)
    return len(seen)


def check_picard(trials=40):
    print("3. The even sublattice in the string, Wilson line A = (a1, a2, 0^14):")
    rnd = random.Random(2)
    # the dictionary: psi is an isometry of U + Z^2 onto Z^{3,1}, and p_R is (x . u)^2 with u = psi(1, -E, -A)
    for _ in range(200):
        R2 = Fr(rnd.randint(20, 400), 100)
        a1, a2 = Fr(rnd.randint(-100, 100), 97), Fr(rnd.randint(-100, 100), 89)
        E = R2 + (a1 * a1 + a2 * a2) / 2
        z = (rnd.randint(-5, 5), rnd.randint(-5, 5)) + tuple(Fr(rnd.randint(-9, 9), 2) for _ in range(2))
        w, n, p1, p2 = z
        x, u = psi(*z), psi(1, -E, -a1, -a2)
        assert dot(x, x) == 2 * n * w + p1 * p1 + p2 * p2 and psi_inv(x) == z
        assert dot(u, u) == -2 * R2 and (n - E * w - a1 * p1 - a2 * p2) ** 2 / (2 * R2) == dot(x, u) ** 2 / -dot(u, u)
    basis = [psi(1, 0, 0, 0), psi(0, 1, 0, 0), psi(0, 0, 1, 0), psi(0, 0, 0, 1)]
    det = Fr(0)
    for perm in itertools.permutations(range(4)):
        sign = (-1) ** sum(1 for i, j in itertools.combinations(range(4), 2) if perm[i] > perm[j])
        prod = 1
        for i in range(4):
            prod *= basis[i][perm[i]]
        det += sign * prod
    assert abs(det) == 1                                       # onto Z^{3,1}
    for name, ((R2, a1, a2), *_rest) in CORNERS.items():
        E = R2 + (a1 * a1 + a2 * a2) / 2
        u = psi(1, -E, -a1, -a2)
        assert E == 1 and u == {"K": (Fr(3, 2), HALF, HALF, HALF), "V2": (2, 1, 1, 0), "E1": (1, 0, 0, 0)}[name]
    # the glue: the plane part x and the part y in the complement T; for Gamma_0, y . y >= 2 in every class of x
    least = {}
    for integral in (True, False):
        for parity in (0, 1):
            ns = [n for key, norms in T_COUNTS.items() if sector(integral, parity, key) == "0" for n in norms]
            least[(integral, parity)] = min(ns)
    assert least == {(True, 0): 3, (True, 1): 2, (False, 0): Fr(5, 2), (False, 1): Fr(5, 2)}, least
    t_roots = sum(c[2] for key, c in T_COUNTS.items() if sector(True, 0, key) == "v")
    assert t_roots == 60 + 112                                  # D6 + D8, massless everywhere on the slice
    print(f"  psi(1, -E, -A) = (1 + E - a1; E - a1, 1 - a1, a2); for Gamma_0 the complement's part has norm >= 2,"
          f" least {', '.join(str(v) for v in least.values())} by the class of the plane part, so p_R^2 >= 1")
    # the corners, against Fraiman et al.'s tables 3 and 8
    slice_dims = {}
    for name, ((R2, a1, a2), row, sizes, nb0, nf0, n00) in CORNERS.items():
        nb, nf, scalars = picard_spectrum(R2, a1, a2)
        assert (nb, nf) == (nb0, nf0) and all(m >= 0 for m in scalars) and scalars[0] == n00, (name, nb, nf, scalars)
        comps = components(picard_roots(R2, a1, a2))
        assert sorted(len(c) for c in comps) == sizes
        # the directions of the slice: the roots with no part in T, and the factors they fall in
        dims = Counter()
        for c in comps:
            plane = [psi(*x) for x, y in c if not any(y)]
            if plane:
                assert len(plane) in (len(c), 4, 12)            # a whole factor, or 2 A1 / a D3 inside a D
                rank = {2: 1, 4: 2, 6: 2, 12: 3}[len(plane)]
                dims[len(c)] += rank
        slice_dims[name] = dims
        print(f"  {name:2s} = no. {row} (R^2 = {R2}, A = ({a1}, {a2})): N_b = {nb}, N_f = {nf}, massless scalars"
              f" {scalars[0]}, factors by roots {sorted(len(c) for c in comps)}, slice directions in {dict(dims)}")
    assert slice_dims == {"K": {6: 2, 2: 1}, "V2": {2: 1, 112: 2}, "E1": {144: 3}}
    # inside the chamber, 0 < a2 < a1 < 1 - a2 and E > 1, no charge of the plane is massless: the spectrum is the
    # 172 roots of T and 320 fermions, with no tachyon; the walls and edges add the states of their reflections
    for _ in range(trials):
        a2 = Fr(rnd.randint(1, 49), 101)
        a1 = a2 + Fr(rnd.randint(1, 100), 101) * (1 - 2 * a2)
        R2 = 1 - (a1 * a1 + a2 * a2) / 2 + Fr(rnd.randint(1, 300), 100)
        assert picard_spectrum(R2, a1, a2) == (172, 320, Counter()), (R2, a1, a2)
    for (R2, a1, a2), (nb0, nf0) in WALLS.items():
        assert picard_spectrum(R2, a1, a2) == (nb0, nf0, Counter()), (R2, a1, a2)
    print(f"  inside the chamber N_b = 172, N_f = 320 at {trials} points; on its walls and edges (N_b, N_f) ="
          f" {sorted(set(WALLS.values()))}; no tachyon anywhere")
    # the Hessians of their table 5: a multiple of the identity on each simple factor (Schur); signs from multiplicities
    index, positives = {}, {}
    for name, (lam, eig) in TABLE5.items():
        sizes = CORNERS[name][2]
        npos = sum(m for e, m in eig.items() if e > 0)
        signs = set()
        for k in range(len(sizes) + 1):
            for pos in itertools.combinations(range(len(sizes)), k):
                if sum(RANK[sizes[i]] for i in pos) == npos:
                    signs.add(pos)                              # by factor, so isomorphic factors are told apart
        assert len(signs) == 1, (name, signs)
        positive = positives[name] = {sizes[i] for i in signs.pop()}
        dims = slice_dims[name]
        index[name] = sum(d for s, d in dims.items() if s not in positive)
    assert positives == {"K": {6}, "V2": {2}, "E1": {144}}       # su(3) at K, su(2) at V2, so(18) at E1
    assert index == {"E1": 0, "K": 1, "V2": 2}
    a1, a2, a3, a4 = (0, 1, -1, 0), (0, 0, 1, -1), (0, 0, 0, 1), (-1, -1, -1, -1)
    stab = {"E1": coxeter_order([a1, a2, a3]), "V2": coxeter_order([a1, a3, a4]), "K": coxeter_order([a1, a2, a4])}
    assert stab == {"E1": 48, "V2": 16, "K": 12}
    # the orbifold Euler characteristic of the chamber: its faces, with the orders of their stabilisers
    chi = Fr(0)
    for k in range(4):
        for S in itertools.combinations([a1, a2, a3, a4], k):
            if k == 3 and set(S) == {a2, a3, a4}:
                continue                                       # the cusp
            chi += Fr((-1) ** (3 - k), coxeter_order(list(S)) if S else 1)
    morse = sum(Fr((-1) ** index[c], stab[c]) for c in stab)
    assert chi == 0 and morse == 0
    print(f"  Table 5: energy {', '.join(f'{c} {TABLE5[c][0]}' for c in TABLE5)}; the Hessian is positive only on"
          f" the factor with {positives} roots (at K su(3)); on the slice it has index {index}; stabilisers {stab}:"
          f" sum of (-1)^index / |stabiliser| = {morse} = Euler characteristic {chi}")


if __name__ == "__main__":
    check_k()
    check_slice()
    check_picard()
