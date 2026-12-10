# Is K a vacuum of a consistent string? Z^{3,1} in the nine-dimensional heterotic string without supersymmetry (exact).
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
# Conclusion: the consistent string with this structure realises K four times, always with the currents of
# su(3) + su(2) massless and always with a tachyon with the quantum numbers of Q, so K is a point of maximal
# enhancement there but not a stable vacuum (the tachyon is there at tree level), no point of the slice is one, and
# the massless states at K carry no hypercharge. Off the slice the one tachyon-free maximal enhancement with
# su(3) + su(2) among its factors, A1 + A2 + D6 + D8 (their no. 40), is a saddle of the one-loop energy with fifteen
# unstable directions (their table 5).
# Run: python3 heterotic_k.py (pure Python, about a second).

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


if __name__ == "__main__":
    check_k()
    check_slice()
