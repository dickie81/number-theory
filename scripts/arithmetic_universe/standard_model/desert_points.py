# What sits at the deepest point of each universe? The gauge algebra at the point farthest from the cusp.
#
# The reading. hermitian_currents.py reads the binary Hermitian forms over O_d, with -2 det, as the charge lattice L_d
# of the universe Q(sqrt -d), and the roots orthogonal to a point n as its gauge algebra; it then selects the points
# whose roots have full rank. Here the point is chosen by the geometry instead: the point of the universe
# PSL(2, O_d)\H^3 farthest from the cusp. A positive form S of determinant D with least value m on nonzero (u, v) lies
# at height sqrt(D)/S(u, v) in the chart of the cusp u/v, so the farthest point is the form of largest m^2/D, the
# absolutely extreme form (Chan, Icaza and Lauret, Math. Comp. 84 (2015) 1883-1900, arXiv:1307.3714, Proposition 2.9
# and Tables 1-2, for all nine fields); for d other than 1 and 2 its mirror image, the conjugate form, is a second
# such point. Exact integer and rational arithmetic; every computed claim is an assert or a printed table.
#   1. The extreme forms E_d of the nine universes of class number one, as in Chan, Icaza and Lauret's Table 2, scaled
#      to O_d (in arXiv v2 the -67 entry has a typesetting slip, 20i/(sqrt 2 i) for 20i/sqrt 2, and a reviewer reads
#      the -3 entry as [sqrt 2/sqrt 3, +-i/sqrt 2, sqrt 2/sqrt 3], of determinant 1/6, for [sqrt 3/sqrt 2, ...]). They
#      are Speiser's for d = 1 and 3 (J. reine angew. Math. 167, 1932), Perron's for d <= 19 (Math. Z. 36, 1933) and
#      Oberseider's for d = 43, 67 and 163 (Math. Z. 38, 1934, 591-632, with their uniqueness, 67 and 163 sketched),
#      where E_163 = [163, 18 sqrt(-163), 326]; for the eight d other than 7 they are the equality forms of Oppenheim's
#      Theorem 1 (Math. Z. 38, 1934, 538-545), who found 43, 67 and 163 independently. Their least values, by a
#      complete search, give m^2/D = |d_K|/2 for every d but 7, and 7/3 for d = 7.
#   2. Read as quaternary Z-lattices (O_d^2 with the form S(u, v)), the eight are D4 (min^4/det = 4, 24 minimal vectors)
#      and K is A2 + A2 (16/9, 12, and its minimal vectors are two orthogonal hexagons that span it). Hermite's
#      constant in dimension 4 is gamma_4 = sqrt 2, attained only by D4 (Korkine and Zolotarev), and the quaternary
#      determinant of a binary form is (D |d_K| / 4)^2, so every form has m^2 <= (|d_K|/2) D (Oppenheim's bound, which
#      he derives this way), with equality exactly at D4. So the eight E_d are extreme without the tables, and d = 7 is
#      the one universe of the nine where the bound is not attained.
#   3. The roots of L_d orthogonal to E_d: A3 = su(4) for the eight, A2 + A1 = su(3) + su(2) for d = 7, where E_7 = K.
#      With the glue: for primitive n with n . L_d = g Z, L_d / (n^perp + Z n) = Z/k with k = 2D/g, and n^perp has
#      determinant det(L_d) n.n / g^2 (standard); that is 4 for A3 and 6 for A2 + A1, so n^perp is exactly the root
#      lattice, and the glue maps injectively into the centre. It is Z/6 at d = 7, with K itself as the u(1) direction
#      the Standard Model group S(U(2) x U(3)); Z/4 for d = 3 mod 8, (SU(4) x U(1))/Z4 = U(4); Z/2 for d = 1 and
#      trivial for d = 2. Which lattice sits at the deepest point is classical (Oppenheim); which roots are orthogonal
#      to it is computed here, and explained in section 6.
#   4. Why 7. D4 is similar to the Hurwitz order H with its reduced norm, and a structure of O_d-module on it,
#      multiplication by O_d acting by similarities, needs an element of H with the minimal polynomial of the generator
#      of O_d. For d = 3 mod 4 that is q = (1 + x i + y j + z k)/2 with x, y, z odd and x^2 + y^2 + z^2 = d, which
#      exists exactly when d = 3 mod 8 (Legendre's three-square theorem; the script checks the seven of the nine with
#      d = 3 mod 4); for d = 7 mod 8, where 2 splits in Q(sqrt -d), there is none (for d = 1, 2: i and i + j). With
#      class number one every O_d-lattice is free, so of the nine exactly d = 7 has no deepest point of type D4. (In
#      general Oppenheim's condition for equality is that every odd prime dividing d be 1 or 3 mod 8, which is also
#      Kramer's condition for an A4 in PSL(2, O_d), arXiv:1207.6460v7, Satz 6.8: Z[sqrt -5] embeds in H, by 2i + j,
#      and still falls short.) At d = 7 the constant drops to sqrt(7/3) (Perron; in Lean, for integral forms,
#      ChargeLattice.K_extreme and extreme7_unique on the branch hypercharge-fermat), and the roots there are
#      su(3) + su(2), where at the other eight they are su(4).
#   5. In PSL(2, O_d) the deepest point is the most symmetric one. An element of finite order of SL(2, O_d), other
#      than +-1, has a real trace in O_d of absolute value below 2, so 0 or +-1, and order 2 or 3 in PSL; so the finite
#      subgroups of PSL(2, O_d) are cyclic of order at most 3, D2 = Z/2 x Z/2, D3 = S3 or A4 (Klein, Math. Ann. 9,
#      1875; Kramer, arXiv:1207.6460v7, Lemma 6.2). The preimage of A4, the binary tetrahedral group, spans the Hurwitz
#      order (Kramer, Lemma 6.3), so A4 occurs only if (-1, -1) splits over Q(sqrt -d), that is, only if 2 does not
#      split. So does D2, which lifts to matrices A, B with A^2 = B^2 = -1 and AB = -BA (its preimage in SL(2) has
#      order 8 and the single involution -1): over O_7 there are none, even modulo 4 (in Lean,
#      LevelOneTwist.no_quaternion_pair_seven and quaternion_pairs on the branch hypercharge-fermat). At an A4 point
#      the lattice O_d^2 is a module over the Hurwitz order H, so it is free (H has class number one), and the
#      invariant form is a multiple of the norm: the point is D4, a deepest point. The script computes the stabiliser
#      of each E_d: the binary tetrahedral group (A4 in PSL) for the eight, the binary dihedral group of order 12 (S3)
#      for K; in each case it acts on L_d as exactly the rotations in the Weyl group of the roots orthogonal to E_d,
#      W(A3)+ = A4 and W(A2 + A1)+ = S3. For the five Euclidean universes it finds every point with a non-cyclic
#      stabiliser. Such a group cannot fix the cusp (it would fix a vertical axis and be cyclic), so it has an elliptic
#      element with c != 0, on whose isometric sphere, of radius 1/|c| <= 1, the point lies. Moved to the chart where
#      it is highest and translated into the Voronoi cell of O_d, the point has height t in [sqrt(1 - mu), 1] and
#      |z|^2 <= mu, so with P = [[sqrt t, z/sqrt t], [0, 1/sqrt t]] its stabiliser P SU(2) P^-1 has entries with
#      |g|_F^2 <= 2 s^4, s^2 + 1/s^2 = t + (|z|^2 + 1)/t (the script bounds the square roots by rationals). The points
#      with the largest stabiliser are then E_d and its mirror image (the conjugate form, equivalent under SL(2, O_d)
#      to [a, -b, c]): A4 for d = 1, 2, 3 and 11, one point of PSL(2, O_d)\H^3 for d = 1, 2 and two for d = 3, 11; and
#      S3 for d = 7, where there is no D2 and no A4, so K and its mirror image are the only two points of
#      PSL(2, O_7)\H^3 with a non-cyclic stabiliser. Kramer's counts (arXiv:1207.6460v7, Satz 7.5, which goes back to
#      his 1980 thesis, with Satz 6.8 for which groups occur; tabulated for d other than 1 and 3 by Rahm, J. Algebra
#      404 (2014), arXiv:1112.4262, Appendix A) agree, and give two classes of A4 for d = 19, 43, 67 and 163, which are
#      then E_d and its mirror image. In PGL(2, O_d) the groups change, named here by their element orders: E_1 and
#      E_2 have S4, while the corner [2, -1, 2] of the modular plane in Q(sqrt -7), above z = 1/2 at height sqrt(3)/2,
#      gains an involution of determinant -1 and has S3 like K, and the point j = [1, 0, 1] of Q(sqrt -3) has the
#      dihedral group of order 12, as many elements as E_3. So "largest symmetry" picks E_d in PSL, and not in PGL.
#   6. Why A3 and A2 + A1: the quaternion order of the deepest point. The Z-span of the stabiliser of E_d in SL(2, O_d)
#      is a ring of rank 4 on which det is a positive definite form, so an order in a definite quaternion algebra over
#      Q; its reduced discriminant is p, the least prime that does not split in Q(sqrt -d), so it is the maximal order
#      of B_p, the algebra ramified at p and infinity, and the stabiliser is its unit group. (Kramer proves that the
#      preimage of every A4, or S3, of a Bianchi group spans a maximal order of B_2, or B_3, and is its unit group,
#      arXiv:1207.6460v7, Lemma 6.3, and that such a group occurs only where 2, or 3, does not split, Satz 6.4; that at
#      E_d the prime is the least one that does not split is checked here. Maximality: if M is a maximal order
#      containing the span, then discrd(span) = [M : span] discrd(M) and discrd(M) = disc(B), the product of the
#      primes where B ramifies (Voight, Quaternion Algebras, GTM 288, chapter 15); a definite B ramifies at infinity
#      and so at an odd number of primes, disc(B) > 1, and a prime discrd forces span = M and disc(B) = p.) For the
#      eight p = 2, the Hurwitz order; for d = 7, where 2 splits and 3 is inert, p = 3. Its pure elements g of norm p
#      (g^2 = -p) give exactly the roots orthogonal to E_d, as r = sqrt(-d) E g / lam with lam^2 = d D p: g is in the
#      order, so E^-1 g^dagger E = adj g = -g and E g is anti-Hermitian; tr g = 0 makes r orthogonal to E, and
#      -2 det r = 2. The twelve pure Hurwitz quaternions of norm 2 (+-i +-j, ...) are A3, and the eight of norm 3 in
#      the order of B_3 are A2 + A1. So among the nine the algebra at the deepest point is fixed by the splitting of
#      the two smallest primes: su(4) where 2 does not split, su(3) + su(2) in Q(sqrt -7), where 2 splits and 3 does
#      not. Beyond class number one this need not hold: in Q(sqrt -6) it does (a reviewer's check: D4, A3 and A4), but
#      in Q(sqrt -15), where p = 3 too, PSL(2, O) has no S3 at all (Kramer, Satz 6.8).
# What it is: exact enumerations with proved bounds, for the nine fields. Quoted, not proved here: that the extreme
# forms are the points farthest from the cusp (Chan, Icaza and Lauret, Proposition 2.9); which forms are extreme, for d
# other than 7 (Korkine and Zolotarev's theorem) and for d = 7 (Perron; in Lean for integral forms); Oppenheim's
# condition for equality; Klein's list; Kramer's counts for d = 19, 43, 67 and 163; that the Hurwitz order has class
# number one; the facts on orders quoted in section 6; the three-square theorem beyond the seven d = 3 mod 4 of the
# nine; and the steps of sections 3 to 5 argued in words, not asserted (that the glue maps injectively into the centre,
# giving S(U(2) x U(3)) and U(4); that D2 lifts to a quaternion pair; that an A4 point is D4). Run: python3
# desert_points.py (under ten seconds).
from fractions import Fraction as F
from math import gcd, isqrt, lcm

NINE = (1, 2, 3, 7, 11, 19, 43, 67, 163)
# E_d = (a, c, b), b = x + y t in the basis (1, t) of O_d, t = (1 + sqrt -d)/2 for d = 3 mod 4, t = sqrt -d otherwise
DESERT = {1: (2, 2, (-1, -1)), 2: (2, 2, (-1, -1)), 3: (3, 3, (-1, -1)), 7: (7, 7, (-5, 3)), 11: (11, 11, (-3, -5)),
          19: (19, 38, (-6, 12)), 43: (43, 258, (-16, 32)), 67: (67, 402, (-20, 40)), 163: (163, 326, (-18, 36))}
DISC = {1: 4, 2: 8, 3: 3, 7: 7, 11: 11, 19: 19, 43: 43, 67: 67, 163: 163}       # |d_K|
DETL = {d: -DISC[d] for d in NINE}                                            # det L_d = -|d_K|


class O:
    """The ring of integers of Q(sqrt -d), elements as pairs (x, y) = x + y t."""

    def __init__(self, d):
        self.d, self.k = d, (d + 1) // 4

    def nrm(self, p):
        x, y = p
        return x * x + x * y + self.k * y * y if self.d % 4 == 3 else x * x + self.d * y * y

    def mul(self, p, q):
        if self.d % 4 == 3:                                   # t^2 = t - k
            return (p[0] * q[0] - self.k * p[1] * q[1], p[0] * q[1] + p[1] * q[0] + p[1] * q[1])
        return (p[0] * q[0] - self.d * p[1] * q[1], p[0] * q[1] + p[1] * q[0])

    def tr(self, p, q):                                        # 2 Re(p conj q)
        return self.nrm((p[0] + q[0], p[1] + q[1])) - self.nrm(p) - self.nrm(q)

    def box(self, B):
        """Every element of norm at most B (as 4N = (2x + y)^2 + d y^2, or x^2 + d y^2)."""
        Y = isqrt(4 * B // self.d) + 1
        X = isqrt(B) + Y + 1
        return [(x, y) for x in range(-X, X + 1) for y in range(-Y, Y + 1) if self.nrm((x, y)) <= B]

    def near(self, z, r2):
        """Every element within squared distance r2 of z = (zx, zy) (Fractions, basis (1, t)), by a box around z."""
        zx, zy = z
        R, Rx = isqrt(4 * r2 // self.d + 1) + 2, isqrt(int(r2) + 1) + 2
        out = []
        for y in range(int(zy) - R, int(zy) + R + 1):
            x0 = int(zx + (zy - y) / 2 if self.d % 4 == 3 else zx)
            for x in range(x0 - Rx - 2, x0 + Rx + 3):
                dx, dy = x - zx, y - zy
                n2 = dx * dx + dx * dy + self.k * dy * dy if self.d % 4 == 3 else dx * dx + self.d * dy * dy
                if n2 <= r2:
                    out.append((x, y))
        return out


def value(o, S, u, v):
    a, c, b = S
    return a * o.nrm(u) + o.tr(o.mul(b, v), u) + c * o.nrm(v)


def minimum(o, S):
    """Least value and minimal vectors over nonzero (u, v). For v != 0, S(u, v) = a|u + bv/a|^2 + (D/a)|v|^2, so only
    v with D|v|^2 <= a^2 can beat S(1, 0) = a, and then only u within distance 1 of -bv/a."""
    a, c, b = S
    D = a * c - o.nrm(b)
    best, vecs = a, []
    for v in o.box(a * a // D):
        bv = o.mul(b, v)
        for u in o.near((F(-bv[0], a), F(-bv[1], a)), 1):
            if u == (0, 0) and v == (0, 0):
                continue
            w = value(o, S, u, v)
            if w < best:
                best, vecs = w, []
            if w == best:
                vecs.append((u, v))
    # the vectors (u, 0): a|u|^2 = a only for units u
    assert all(value(o, S, u, (0, 0)) >= a for u in o.box(1) if u != (0, 0))
    vecs = sorted(set(vecs) | {(u, (0, 0)) for u in o.box(1) if o.nrm(u) == 1 and a == best})
    return best, vecs


def quaternary(o, S):
    """The Gram matrix of S(u, v) on the Z-basis (1, 0), (t, 0), (0, 1), (0, t) of O_d^2, and its determinant."""
    e = [((1, 0), (0, 0)), ((0, 1), (0, 0)), ((0, 0), (1, 0)), ((0, 0), (0, 1))]
    def add(p, q): return ((p[0][0] + q[0][0], p[0][1] + q[0][1]), (p[1][0] + q[1][0], p[1][1] + q[1][1]))
    G = [[F(value(o, S, *add(p, q)) - value(o, S, *p) - value(o, S, *q), 2) for q in e] for p in e]
    M, det = [row[:] for row in G], F(1)
    for i in range(4):
        p = next(r for r in range(i, 4) if M[r][i] != 0)
        if p != i:
            M[i], M[p], det = M[p], M[i], -det
        det *= M[i][i]
        for r in range(i + 1, 4):
            f = M[r][i] / M[i][i]
            M[r] = [M[r][s] - f * M[i][s] for s in range(4)]
    return G, det


def bil(o, S, T):                                              # the bilinear form of -2 det
    return o.tr(S[2], T[2]) - (S[0] * T[1] + T[0] * S[1])


def roots_perp(o, E):
    """Roots r = (a, c, b), |b|^2 - ac = 1, with bil(r, E) = 0. Eliminating c gives c_E a^2 - 2Re(b conj b_E) a +
    a_E (|b|^2 - 1) = 0, real only if |b|^2 <= a_E c_E / D_E (Cauchy-Schwarz), so the search over b is complete."""
    aE, cE, bE = E
    DE = aE * cE - o.nrm(bE)
    out = set()
    for b in o.box(aE * cE // DE):
        r = o.tr(b, bE)
        disc = r * r - 4 * cE * aE * (o.nrm(b) - 1)
        if disc < 0 or isqrt(disc) ** 2 != disc:
            continue
        for num in {r + isqrt(disc), r - isqrt(disc)}:
            if num % (2 * cE) == 0 and (r - num // (2 * cE) * cE) % aE == 0:
                a = num // (2 * cE)
                c = (r - a * cE) // aE
                assert o.nrm(b) - a * c == 1 and bil(o, (a, c, b), E) == 0
                out.add((a, c, b))
    return sorted(out)


def root_type(o, R):
    """Simple roots under a generic functional; components by the Cartan matrix; each named by rank and size."""
    f = (1, 1000, 1000003, 1000000007)
    def h(r): return f[0] * r[0] + f[1] * r[1] + f[2] * r[2][0] + f[3] * r[2][1]
    pos = [r for r in R if h(r) > 0]
    sums = {(p[0] + q[0], p[1] + q[1], (p[2][0] + q[2][0], p[2][1] + q[2][1])) for p in pos for q in pos}
    simple = [p for p in pos if p not in sums]
    n, comps, seen = len(simple), [], set()
    for i in range(n):
        if i not in seen:
            stack, cc = [i], []
            while stack:
                j = stack.pop()
                if j not in seen:
                    seen.add(j), cc.append(j)
                    stack += [k for k in range(n) if bil(o, simple[j], simple[k]) != 0 and k != j]
            comps.append(cc)
    names = []
    for cc in comps:
        m = len(cc)
        size = sum(1 for r in R if any(bil(o, r, simple[k]) for k in cc))
        names.append({m * (m + 1): f"A{m}"}.get(size, f"?{m}:{size}"))
    assert 2 * len(pos) == len(R)
    return ' + '.join(sorted(names, reverse=True)), n


def conj(o, p):
    return (p[0] + p[1], -p[1]) if o.d % 4 == 3 else (p[0], -p[1])


def add(p, q):
    return (p[0] + q[0], p[1] + q[1])


def sub(p, q):
    return (p[0] - q[0], p[1] - q[1])


def herm(o, S, p, q):
    """p^* S q for S = [[a, b], [conj b, c]] and column vectors p, q in O^2; herm(o, S, v, v) = (S(v), 0)."""
    a, c, b = S
    def sc(k, x): return (k * x[0], k * x[1])
    cp0, cp1 = conj(o, p[0]), conj(o, p[1])
    return add(add(sc(a, o.mul(cp0, q[0])), o.mul(o.mul(cp0, b), q[1])),
               add(o.mul(o.mul(cp1, conj(o, b)), q[0]), sc(c, o.mul(cp1, q[1]))))


def vectors(o, S, B):
    """Every nonzero v in O^2 with S(v) = B, by the bound of minimum()."""
    a, c, b = S
    D = a * c - o.nrm(b)
    out = []
    for v in o.box(B * a // D + 1):
        bv = o.mul(b, v)
        for u in o.near((F(-bv[0], a), F(-bv[1], a)), F(B, a)):
            if (u, v) != ((0, 0), (0, 0)) and value(o, S, u, v) == B:
                out.append((u, v))
    return out


def isometries(o, S, T, gl=False):
    """Every g in SL(2, O_d), or in GL(2, O_d) if gl, with columns p and q, such that g^* S g = T."""
    a, c, b = T
    P, Q = vectors(o, S, a), vectors(o, S, c)
    dets = [u for u in o.box(1) if o.nrm(u) == 1] if gl else [(1, 0)]
    return [(p, q) for p in P for q in Q
            if herm(o, S, p, q) == b and sub(o.mul(p[0], q[1]), o.mul(q[0], p[1])) in dets]


def mul2(o, X, Y):
    """Product of 2 x 2 matrices over O_d given by columns."""
    def col(v):
        return (add(o.mul(X[0][0], v[0]), o.mul(X[1][0], v[1])), add(o.mul(X[0][1], v[0]), o.mul(X[1][1], v[1])))
    return (col(Y[0]), col(Y[1]))


def order(o, X):
    """The order of X in PSL(2, O_d), up to 12, else None."""
    I, mI = (((1, 0), (0, 0)), ((0, 0), (1, 0))), (((-1, 0), (0, 0)), ((0, 0), (-1, 0)))
    Y, k = X, 1
    while Y not in (I, mI):
        Y, k = mul2(o, Y, X), k + 1
        if k > 12:
            return None
    return k


def as_matrix(f):
    """The map f of L_d (forms (a, c, b)) as the images of the Z-basis, a hashable 4 x 4 integer matrix."""
    basis = [(1, 0, (0, 0)), (0, 1, (0, 0)), (0, 0, (1, 0)), (0, 0, (0, 1))]
    return tuple((s[0], s[1], s[2][0], s[2][1]) for s in map(f, basis))


def weyl_rotations(o, R):
    """The rotations (even products of reflections) of the Weyl group of the roots R, as maps of L_d."""
    def refl(r):
        return as_matrix(lambda S: (S[0] - bil(o, S, r) * r[0], S[1] - bil(o, S, r) * r[1],
                                    sub(S[2], (bil(o, S, r) * r[2][0], bil(o, S, r) * r[2][1]))))
    gens = [refl(r) for r in R]
    def comp(M, N): return tuple(tuple(sum(N[i][k] * M[k][j] for k in range(4)) for j in range(4)) for i in range(4))
    ident = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
    W, frontier = {ident: 0}, [ident]
    while frontier:
        new = []
        for w in frontier:
            for s in gens:
                x = comp(s, w)
                if x not in W:
                    W[x] = 1 - W[w]
                    new.append(x)
        frontier = new
    return {w for w, parity in W.items() if parity == 0}, len(W)


def invariant_form(o, gs):
    """The primitive positive integral form fixed by the group generated by gs, if it is unique up to scale."""
    basis = [(1, 0, (0, 0)), (0, 1, (0, 0)), (0, 0, (1, 0)), (0, 0, (0, 1))]
    rows = []
    for g in gs:
        cols = []
        for H in basis:
            e11, e22, e12 = herm(o, H, g[0], g[0]), herm(o, H, g[1], g[1]), herm(o, H, g[0], g[1])
            cols.append([e11[0] - H[0], e11[1], e22[0] - H[1], e22[1], e12[0] - H[2][0], e12[1] - H[2][1]])
        rows += [[F(cols[k][r]) for k in range(4)] for r in range(6)]
    piv, row = [], 0
    for col in range(4):
        p = next((r for r in range(row, len(rows)) if rows[r][col] != 0), None)
        if p is None:
            continue
        rows[row], rows[p] = rows[p], rows[row]
        rows[row] = [x / rows[row][col] for x in rows[row]]
        for r in range(len(rows)):
            if r != row and rows[r][col] != 0:
                f = rows[r][col]
                rows[r] = [rows[r][k] - f * rows[row][k] for k in range(4)]
        piv.append(col)
        row += 1
    free = [c for c in range(4) if c not in piv]
    if len(free) != 1:
        return None
    v = [F(0)] * 4
    v[free[0]] = F(1)
    for i, pc in enumerate(piv):
        v[pc] = -rows[i][free[0]]
    L = lcm(*(x.denominator for x in v))
    w = [int(x * L) for x in v]
    g = gcd(*w)
    w = [x // g if w[0] > 0 else -x // g for x in w]
    H = (w[0], w[1], (w[2], w[3]))
    return H if H[0] > 0 and H[0] * H[1] - o.nrm(H[2]) > 0 else None


MU = {1: F(1, 2), 2: F(3, 4), 3: F(1, 3), 7: F(4, 7), 11: F(9, 11)}     # hole depths of the Euclidean rings


def sqrt_bounds(x, k=10 ** 12):
    """Rational lower and upper bounds, within 1/k, on the square root of a rational x >= 0."""
    r = isqrt(int(x * k * k))
    return F(r, k), F(r + 1, k)


def symmetric_points(d):
    """The invariant forms of every A4 and every D3 = S3 in PSL(2, O_d), d Euclidean, by the bound of section 5."""
    o, mu = O(d), MU[d]
    Smax = max(2 / sqrt_bounds(1 - mu)[0], 2 + mu)    # t + (|z|^2 + 1)/t is convex in t: its values at sqrt(1 - mu), 1
    s2 = (Smax + sqrt_bounds(Smax * Smax - 4)[1]) / 2                       # an upper bound on s^2
    bound = int(2 * s2 * s2)                                                 # |g|_F^2 <= 2 s^4; norms are integers
    els = o.box(bound)
    fin = []
    for a in els:
        for c in els:
            for tr in (-1, 0, 1):
                dd = sub((tr, 0), a)
                if o.nrm(a) + o.nrm(c) + o.nrm(dd) > bound:
                    continue
                num = sub(o.mul(a, dd), (1, 0))
                if c == (0, 0):
                    bs = els if num == (0, 0) else []
                else:
                    q, n = o.mul(num, conj(o, c)), o.nrm(c)
                    bs = [(q[0] // n, q[1] // n)] if q[0] % n == 0 and q[1] % n == 0 else []
                fin += [((a, c), (b, dd)) for b in bs if o.nrm(a) + o.nrm(b) + o.nrm(c) + o.nrm(dd) <= bound]
    o2 = [g for g in fin if order(o, g) == 2]
    o3 = [g for g in fin if order(o, g) == 3]
    A4, D3, D2 = set(), set(), set()
    for g3 in o3:
        for g2 in o2:
            k = order(o, mul2(o, g3, g2))                # (2, 3, 2) is D3 and (2, 3, 3) is A4
            if k in (2, 3):
                H = invariant_form(o, [g3, g2])
                if H:
                    (D3 if k == 2 else A4).add(H)
    for i, g in enumerate(o2):
        for h in o2[i + 1:]:
            if order(o, mul2(o, g, h)) == 2:             # (2, 2, 2) is D2
                H = invariant_form(o, [g, h])
                if H:
                    D2.add(H)
    return A4, D3, D2


def least_nonsplit(d):
    """The least prime that does not split in Q(sqrt -d): the minimal polynomial of t has no two roots mod it."""
    poly = (lambda x: x * x - x + (d + 1) // 4) if d % 4 == 3 else (lambda x: x * x + d)
    return next(p for p in (2, 3, 5, 7) if sum(poly(x) % p == 0 for x in range(p)) < 2)


def zbasis(vecs):
    """A Z-basis, in echelon form, of the span of integer vectors (Euclid's algorithm column by column)."""
    rows, basis = [list(v) for v in vecs if any(v)], []
    for col in range(len(vecs[0])):
        piv, rows = [r for r in rows if r[col]], [r for r in rows if not r[col]]
        while len(piv) > 1:
            piv.sort(key=lambda r: abs(r[col]))
            p, others, piv = piv[0], piv[1:], [piv[0]]
            for r in others:
                r = [x - r[col] // p[col] * y for x, y in zip(r, p)]
                if r[col]:
                    piv.append(r)
                elif any(r):
                    rows.append(r)
        basis += piv
    return basis


def solve(M, rhs=None):
    """Determinant of a square Fraction matrix, and M^-1 rhs (or M^-1) by Gauss-Jordan elimination."""
    n = len(M)
    A = [list(M[i]) + ([rhs[i]] if rhs else [F(int(i == j)) for j in range(n)]) for i in range(n)]
    det = F(1)
    for i in range(n):
        p = next(r for r in range(i, n) if A[r][i] != 0)
        if p != i:
            A[i], A[p], det = A[p], A[i], -det
        det *= A[i][i]
        A[i] = [x / A[i][i] for x in A[i]]
        for r in range(n):
            if r != i and A[r][i] != 0:
                A[r] = [x - A[r][i] * y for x, y in zip(A[r], A[i])]
    return det, [row[n:] for row in A]


def quaternion_order(o, E):
    """The Z-span of the stabiliser of E in SL(2, O_d), as 2 x 2 matrices over O_d: its basis, the Gram matrix of the
    reduced norm (det) on it, and every element of reduced norm n and trace 0 (if pure) for given n, completely, from
    the bounds |x_i| <= sqrt(n (G^-1)_ii) of a positive definite form."""
    G = isometries(o, E, E)
    flat = [(g[0][0][0], g[0][0][1], g[0][1][0], g[0][1][1], g[1][0][0], g[1][0][1], g[1][1][0], g[1][1][1])
            for g in G]
    B = zbasis(flat)
    X = [((tuple(b[0:2]), tuple(b[2:4])), (tuple(b[4:6]), tuple(b[6:8]))) for b in B]
    def tr(M): return add(M[0][0], M[1][1])
    def adj(M): return ((M[1][1], (-M[0][1][0], -M[0][1][1])), ((-M[1][0][0], -M[1][0][1]), M[0][0]))
    Gram = []
    for x in X:
        row = []
        for y in X:
            v = tr(mul2(o, x, adj(y)))                       # trd(x conj y) = 2 <x, y>
            assert v[1] == 0
            row.append(F(v[0], 2))
        Gram.append(row)
    det, inv = solve(Gram)
    def elements(n, pure):
        box = [isqrt(int(n * inv[i][i])) for i in range(len(X))]
        out = []
        def rec(i, acc):
            if i == len(X):
                M = from_flat(acc)
                if (not pure or tr(M) == (0, 0)) and sub(o.mul(M[0][0], M[1][1]), o.mul(M[1][0], M[0][1])) == (n, 0):
                    out.append(M)
                return
            for k in range(-box[i], box[i] + 1):
                rec(i + 1, [s + k * b for s, b in zip(acc, B[i])])
        rec(0, [0] * 8)
        return out
    return G, X, Gram, det, elements


def from_flat(v):
    return ((tuple(v[0:2]), tuple(v[2:4])), (tuple(v[4:6]), tuple(v[6:8])))


def main():
    print("1-3. the deepest point E_d of each universe (the extreme form), its least value m, the quaternary lattice,")
    print("     and the roots of L_d orthogonal to it (g: E . L = g Z; glue Z/k; det of E^perp in L_d)")
    rows = {}
    for d in NINE:
        o, E = O(d), DESERT[d]
        a, c, b = E
        D = a * c - o.nrm(b)
        m, mins = minimum(o, E)
        G, qdet = quaternary(o, E)
        assert qdet == F(D * DISC[d], 4) ** 2                    # the quaternary determinant (D |d_K| / 4)^2
        if d == 7:                                    # K is A2 + A2: its minimal vectors are two orthogonal hexagons
            def ip(x, y):
                s = (add(x[0], y[0]), add(x[1], y[1]))
                return F(value(o, E, *s) - value(o, E, *x) - value(o, E, *y), 2)
            hexA = [x for x in mins if ip(x, mins[0]) != 0]
            hexB = [x for x in mins if ip(x, mins[0]) == 0]
            a2 = next(x for x in hexA if ip(x, mins[0]) == -F(m, 2))
            b2 = next(x for x in hexB if ip(x, hexB[0]) == -F(m, 2))
            basis = (mins[0], a2, hexB[0], b2)
            assert len(hexA) == len(hexB) == 6 and all(ip(x, y) == 0 for x in hexA for y in hexB)
            assert solve([[ip(x, y) for y in basis] for x in basis])[0] == qdet         # and they span the lattice
        ratio = F(m) ** 4 / qdet
        R = roots_perp(o, E)
        typ, rank = root_type(o, R)
        g = gcd(gcd(c, a), gcd(o.tr((1, 0), b), o.tr((0, 1), b)))
        k, dperp = F(2 * D, g), F(DETL[d] * (-2 * D), g * g)
        assert gcd(gcd(a, c), gcd(*b)) == 1                      # E_d is primitive, so the glue is Z/k
        rows[d] = (m, F(m * m, D), len(mins), ratio, typ, rank, k, dperp)
        print(f"   d = {d:3}: E = [{a}, {b[0]} + {b[1]} t, {c}], D = {D}, m = {m}, m^2/D = {F(m * m, D)} "
              f"(|d_K|/2 = {F(DISC[d], 2)}); quaternary: {len(mins)} minimal vectors, min^4/det = {ratio}; "
              f"roots: {len(R)}, {typ}; g = {g}, glue Z/{k}, det E^perp = {dperp}")
    for d, (m, r2, kiss, ratio, typ, rank, k, dperp) in rows.items():
        if d == 7:
            assert (r2, kiss, ratio, typ, rank, k, dperp) == (F(7, 3), 12, F(16, 9), 'A2 + A1', 3, 6, 6)
        else:
            assert (r2, kiss, ratio, typ, rank, dperp) == (F(DISC[d], 2), 24, 4, 'A3', 3, 4)
            assert k == {1: 2, 2: 1}.get(d, 4) and (d in (1, 2) or d % 8 == 3)
    print("   so the eight are D4 (gamma_4^4 = 4, Korkine and Zolotarev) and attain Oppenheim's bound")
    print("   m^2 <= (|d_K|/2) D;")
    print("   at each the roots are A3 = su(4); with the glue Z/4 (d = 3 mod 8) the group is (SU(4) x U(1))/Z4 = U(4).")
    print("   At d = 7 the deepest point is K, A2 + A2, m^2/D = 7/3 < 7/2, and the roots are A2 + A1 = su(3) + su(2),")
    print("   with glue Z/6: the Standard Model group S(U(2) x U(3)).")
    print("4. O_d-structures on D4 = the Hurwitz order: elements (1 + x i + y j + z k)/2, x, y, z odd,")
    print("   x^2 + y^2 + z^2 = d")
    for d in NINE:
        if d % 4 != 3:
            continue
        reps = [(x, y, z) for x in range(-isqrt(d), isqrt(d) + 1, 1) for y in range(-isqrt(d), isqrt(d) + 1)
                for z in range(-isqrt(d), isqrt(d) + 1) if x % 2 and y % 2 and z % 2 and x * x + y * y + z * z == d]
        print(f"   d = {d:3} ({d % 8} mod 8): {len(reps)} such elements")
        assert (len(reps) == 0) == (d % 8 == 7) and (d % 8 == 7) == (d == 7)
    print("   none exactly for d = 7 mod 8, where 2 splits: among the nine only Q(sqrt -7), whose deepest point is")
    print("   not D4.")
    print("5. the stabiliser of E_d in SL(2, O_d) (element orders), as maps of L_d, against the Weyl group W of the")
    print("   roots orthogonal to E_d")
    I = (((1, 0), (0, 0)), ((0, 0), (1, 0)))
    def sl_order(o, X):
        Y, k = X, 1
        while Y != I:
            Y, k = mul2(o, Y, X), k + 1
        return k
    TET = {1: 1, 2: 1, 3: 8, 4: 6, 6: 8}                         # SL(2, 3), the binary tetrahedral group
    DIC = {1: 1, 2: 1, 3: 2, 4: 6, 6: 2}                         # the binary dihedral group of order 12
    for d in NINE:
        o, E = O(d), DESERT[d]
        G = isometries(o, E, E)
        prof = {}
        for g in G:
            k = sl_order(o, g)
            prof[k] = prof.get(k, 0) + 1
        Wp, nW = weyl_rotations(o, roots_perp(o, E))
        img = {as_matrix(lambda S, g=g: (herm(o, S, g[0], g[0])[0], herm(o, S, g[1], g[1])[0], herm(o, S, g[0], g[1])))
               for g in G}
        assert dict(sorted(prof.items())) == (DIC if d == 7 else TET) and img == Wp and len(G) == 2 * len(Wp)
        half, bar = (E[0], E[1], (-E[2][0], -E[2][1])), (E[0], E[1], conj(o, E[2]))
        same = bool(isometries(o, E, bar))                       # is the mirror image the same point?
        assert isometries(o, half, bar) and same == (d in (1, 2))
        print(f"   d = {d:3}: |Stab| = {len(G)}, orders {dict(sorted(prof.items()))}, "
              f"{'S3' if d == 7 else 'A4'} in PSL; its image in O(L_d) is the rotation group W+ of W, |W| = {nW}; "
              f"E_d and its mirror image are {'one point' if same else 'two points'} of PSL(2, O_d)\\H^3")
    print("   the points of largest symmetry of the five Euclidean universes (every A4 and S3, by the bound):")
    for d in (1, 2, 3, 7, 11):
        o, E = O(d), DESERT[d]
        A4, D3, D2 = symmetric_points(d)
        top = D3 if d == 7 else A4
        mirror = (E[0], E[1], (-E[2][0], -E[2][1]))
        assert (not A4) == (d == 7) == (not D2) and top
        assert all(isometries(o, H, E) or isometries(o, H, mirror) for H in top)
        print(f"   d = {d:3}: within the bound, {len(A4)} A4, {len(D3)} S3 and {len(D2)} D2 fixed points (as forms); "
              f"the {'S3' if d == 7 else 'A4'} points are E_d and its mirror")
    print("   so in each the deepest point is the most symmetric one; at d = 7, with no D2 and no A4, the only points")
    print("   with a non-cyclic stabiliser are K and its mirror.")
    print("   in PGL(2, O_d) = GL(2, O_d)/units the groups change: the stabilisers in PSL and in PGL, named by the")
    print("   orders of their elements")
    def profile(o, S, gl):
        units = [u for u in o.box(1) if o.nrm(u) == 1] if gl else [(1, 0), (-1, 0)]
        scalars = {((u, (0, 0)), ((0, 0), u)) for u in units}
        prof = {}
        for g in isometries(o, S, S, gl):
            Y, k = g, 1
            while Y not in scalars:
                Y, k = mul2(o, Y, g), k + 1
            prof[k] = prof.get(k, 0) + 1
        return {k: n // len(units) for k, n in sorted(prof.items())}
    NAMES = {'Z3': {1: 1, 3: 2}, 'S3': {1: 1, 2: 3, 3: 2}, 'A4': {1: 1, 2: 3, 3: 8},
             'D6': {1: 1, 2: 7, 3: 2, 6: 2}, 'S4': {1: 1, 2: 9, 3: 8, 4: 6}}   # D6: the dihedral group of order 12
    def groups(o, S):
        profs = [profile(o, S, gl) for gl in (False, True)]
        return tuple(next(n for n, p in NAMES.items() if p == q) for q in profs)
    pgl = {d: groups(O(d), DESERT[d]) for d in NINE}
    omega7, j3 = groups(O(7), (2, 2, (-1, 0))), groups(O(3), (1, 1, (0, 0)))
    assert pgl == {d: {1: ('A4', 'S4'), 2: ('A4', 'S4'), 7: ('S3', 'S3')}.get(d, ('A4', 'A4')) for d in NINE}
    assert omega7 == ('Z3', 'S3') and j3 == ('S3', 'D6')
    print(f"   E_d: {pgl}")
    print("   so in PGL E_1 and E_2 have S4; the corner [2, -1, 2] of the modular plane in Q(sqrt -7) has")
    print(f"   {omega7}, S3 in PGL like K; the point j = [1, 0, 1] of Q(sqrt -3) has {j3}, the dihedral group of")
    print("   order 12, as many elements as E_3: 'largest symmetry' picks E_d in PSL, and not in PGL.")
    print("6. the quaternion order of the deepest point: the Z-span of its stabiliser in SL(2, O_d), with the reduced")
    print("   norm det; p is the least prime that does not split in Q(sqrt -d)")
    for d in NINE:
        o, E = O(d), DESERT[d]
        a, c, b = E
        D = a * c - o.nrm(b)
        p = least_nonsplit(d)
        G, X, Gram, det, elements = quaternion_order(o, E)
        minors = [solve([row[:k] for row in Gram[:k]])[0] for k in range(1, len(X) + 1)]
        units, pure = elements(1, False), elements(p, True)
        sq = (-1, 2) if d % 4 == 3 else (0, 1)                 # sqrt(-d) in the basis (1, t)
        lam = isqrt(d * D * p)
        Em = (((a, 0), conj(o, b)), (b, (c, 0)))               # E by columns
        R = set()
        for g in pure:                                          # r = sqrt(-d) E g / lam is a root orthogonal to E
            M = mul2(o, Em, g)
            r = [[o.mul(sq, M[j][i]) for j in range(2)] for i in range(2)]
            assert all(x % lam == 0 for row in r for e in row for x in e)
            r = [[(e[0] // lam, e[1] // lam) for e in row] for row in r]
            assert r[0][0][1] == 0 and r[1][1][1] == 0 and r[1][0] == conj(o, r[0][1])
            R.add((r[0][0][0], r[1][1][0], r[0][1]))
        roots = set(roots_perp(o, E))
        assert lam * lam == d * D * p and len(X) == 4 and all(m > 0 for m in minors) and 16 * det == p * p
        assert p == (3 if d == 7 else 2) and len(units) == len(G) and R == roots and len(pure) == len(roots)
        print(f"   d = {d:3}: rank 4, positive definite, reduced discriminant {p} (16 det = {16 * det}): the maximal "
              f"order of B_{p}; {len(units)} units = the stabiliser; {len(pure)} pure elements of norm {p}, and "
              f"sqrt(-d) E g / {lam} carries them onto the {len(roots)} roots orthogonal to E_d")
    print("   so at the deepest point of each of the nine the stabiliser is the unit group of the maximal order of")
    print("   the definite quaternion algebra ramified at p, and the roots are its pure elements of norm p: A3 from")
    print("   the Hurwitz order (p = 2) in eight, A2 + A1 from the order of B_3 (p = 3) in Q(sqrt -7), where 2 splits")
    print("   and 3 is inert.")


if __name__ == '__main__':
    main()
