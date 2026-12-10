# The integer Lorentz orbifold O+(3,1; Z)\H^3 as a space of couplings, and where the Standard Model group sits in it.
#
# Z^{3,1} (charge_lattice.py) is the charge lattice of three left-moving and one right-moving complex (Weyl) fermions in
# 1 + 1 dimensions, exactly so at the point (1; 0, 0, 0), of which every other point is a current-current deformation:
# equally, of the edge of an integer quantum Hall state with K = diag(1, 1, 1, -1) (for an edge with a conserved charge
# vector t, only the stabiliser of t identifies points, so the quotient below is its parameter space only when no U(1)
# charge is conserved). The theory is chiral (c = 3, cbar = 1)
# and fermionic (the lattice is odd), so it is not modular invariant. A point of hyperbolic 3-space, a timelike direction
# n, splits a charge v into the part along n and the part orthogonal to it, and the operator of charge v has weights
#       hbar(v) = (v . n)^2 / (2 N),     h(v) = v . v / 2 + hbar(v),     N = -n . n:
# spin h - hbar = v . v / 2, which the lattice fixes, and dimension h + hbar, which depends on n. Points related by
# the integer Lorentz group give the same spectrum, so these theories are parametrised by O+(3,1; Z)\H^3: the [3, 4, 4]
# simplex, of volume Catalan / 12 = 0.07633, a quarter of the Picard orbifold PSL(2, Z[i])\H^3 (PGL(2, Z[i]) has index 2
# over PSL(2, Z[i]) and complex conjugation another 2; identify/lorentz.py, charge_lattice.py). The observer of
# identify/lorentz.py is the coupling of this one, a light ray is an operator of spin 0, and its energy squared is its
# dimension. Exact arithmetic, except the volume (numerical quadrature) and the partition sums (floating point); every
# claim is an assert or a table.
#   1. Currents. A vector with (h, hbar) = (1, 0) is a left-moving current: v . v = 2 and v . n = 0. These are the long
#      roots of the parabolic subgroup fixing n (the argument is in faces()), so they are the same on each open face of
#      the chamber: A3, A1 + A1 + A1 and A2 + A1 at the three vertices, A2 on the edge x = y = z, none on the wall z = 0
#      (which has one free fermion) and none inside. A right-moving current, (0, 1), is v = +-n with N = 2: only at
#      (2; 1, 1, 0), where the right-moving u(1) becomes su(2)_1; at (1; 0, 0, 0), N = 1, +-n is a right-moving free
#      fermion. At the vertex K = (3; 1, 1, 1) the currents are su(3)_1 + su(2)_1 on the left and only a u(1) on the
#      right: there, and only there, the symmetry is su(3) + su(2) + u(1).
#   2. At K the lattice is A2 + A1 + <-6> glued by Z6, every weight is that of a representation of level-one
#      su(3) + su(2) with hbar = 3 Y^2, and the lowest operator of each class with |6Y| < 5 is a field of one generation.
#   3. The partition sum at K is  sum over k mod 6 of  theta_{A2, k}(q) theta_{A1, k}(q) conj theta_{<6>, k}(q).
#   4. K is the shortest timelike characteristic vector, and n is characteristic exactly when its orthogonal complement
#      is an even lattice: K is the integral point of smallest N whose purely left-moving operators (v . n = 0) all have
#      integer spin. Selection: a bosonic point (n characteristic) has N = 6 mod 8, the roots at a point span a
#      sublattice of discriminant N times a square, and the root lattices of rank 3 are A3, A2 + A1, A1 + A1 + A1, of
#      discriminants 4, 6, 8. So K is the only bosonic point at which the currents have full rank, and su(3) + su(2) is
#      the largest current algebra of any bosonic point.
#   5. The fourteen weights of Q, u^c, d^c and L have first moment K and third moment K (x) K (x) K: one more weight,
#      -K, cancels both. That is every perturbative gauge and gravitational anomaly of one generation, and the weight is
#      e^c. (The global SU(2) anomaly is not a moment; it cancels because there are four doublets.)
#   6. The series Z^{k,1}, K_k = (3; 1, ..., 1), k = 3 .. 8: the roots orthogonal to K_k are A2 + A1, A4, D5, E6, E7, E8,
#      the glue group is Z_{9-k}, and the vectors of norm 1 with v . K_k = 1 are the 6, 10, 16, 27, 56, 240 lines of the
#      del Pezzo surfaces, one Weyl orbit each. The groups with character lattice Z^{k,1} and these roots are S(U(2) x U(3)),
#      the double cover of U(5), that is (SU(5) x U(1)) / Z5 with the 10 (not the 5) at unit charge, the group of flipped
#      SU(5) (U(5) itself has only the positive-definite self-dual form Z^5), (Spin(10) x U(1)) / Z4, (E6 x U(1)) / Z3,
#      (E7 x U(1)) / Z2 and E8 x U(1). Each is self-dual on Z^{k,1}. Of all compact connected groups with its Lie algebra
#      (enumerated in quotients()) it is the only self-dual one for k = 3, 6, 7, 8 (for k = 7, 8 with a second,
#      positive-definite form: E8, E8 + <1>), but not for k = 4 (U(5), on Z^5) or
#      k = 5 (SO(10) x U(1), on Z^5 + <+-1>). The Standard Model group is the case k = 3, the only one whose lattice has
#      signature (3, 1).
#   7. The selection in every rank: in Z^{k,1}, k <= 9, a point with k independent roots orthogonal to it is, up to the
#      group, a vertex of Vinberg's chamber, and the one with odd coordinates is K_k: the selection picks E_k for
#      k = 3 .. 8 and nothing for k = 1, 2, 9 (a scan of the chamber, t <= 11, agrees). Rank 4 is the least.
#   8. The gap, the least dimension h + hbar of an operator v != 0, of either spin. At every point some operator has
#      dimension at most 2/3: in the chamber N = t^2 - x^2 - y^2 - z^2 >= 2(xy + yz + zx) >= 6 z^2, so e3 has dimension
#      1/2 + z^2 / N <= 2/3, with equality only at K. At K none is lower: 6 (h + hbar) = 3 v . v + (v . K)^2 is
#      positive, even (K is characteristic) and a square mod 3, so at least 4. The 18 operators of dimension 2/3 carry
#      the charges of Q, twelve of spin 1/2, and of d^c, six of spin 0, with their conjugates. So, up to the group, K is
#      the one point of largest gap, with no condition of characteristic or of currents (Lean: ChargeLattice.max_gap,
#      at the rational points). This is not new: it is the rank-4 case of Bavard's theorem on the densest orthogonal
#      Lorentzian lattices, and the proof follows his. In Z^{k,1} the bound is 1/2 + 1/(9 - k), attained at K_k for
#      k = 3 .. 7, where the lightest operators are plus or minus the lines of the del Pezzo surface (with the three
#      conic classes at k = 3, and the roots of E7 and K_7 at k = 7, where twice the dimension is the norm of E8), and
#      not for k = 8, where K_8 itself has dimension 1/2. At K three times twice the dimension is A2 (x) A2, as at the
#      SU(3)_1 point of the c = 2 Narain theories, the point of largest gap there: the dimensions agree with their
#      multiplicities, and only the spins differ. The extremum needs the operators of half-integer spin: over the even
#      sublattice (the bosonic operators, and the Picard universe's own lattice) the largest gap is 1, at (1; 0, 0, 0),
#      where twice the dimension is the norm of D4, and K has 2/3. In the lattice of Hermitian forms of Q(sqrt -7), K's
#      gap is 1, the dimension of its own currents, and K is a local minimum of the gap there; the point (10; 3, 4, 2)
#      has gap 513/512. So the largest gap characterises K in Z^{3,1}, but not in the even sublattice or in the lattice
#      of Q(sqrt -7).
# Known: Friedman and Morgan (arXiv:math/0009155, 2000, sections 1-2) have the series, its k = 4 double cover included;
# Iqbal, Neitzke and Vafa (arXiv:hep-th/0111068, section 3.2) count the rational curve classes on dP6 by degree (compare the
# end of section 5 of the output).
# Bavard (Comment. Math. Helv. 82 (2007) 39-60, Theorem 1 and Table 1, sections 1.3 and 1.5) has the largest gap of
# section 8 for Z^{k,1}, k <= 11, its maximum at K_k for k = 3 .. 7, and the proof above but for the step mod 3 (he
# works through v . v = -1, 0, 1); Bavard (arXiv:1411.2142,
# 2014, section 4.7) has the lattice at K as the maximum for the c = 2 Narain type too, which Chu and Jung
# (arXiv:2610.22633, 2026, Theorem 1) prove for the Narain gap. The del Pezzo reading of the lightest operators was not
# found in the literature.
# The Standard Model readings are, as far as the reviewers found, new.
# What this is: an exact dictionary between three readings of one lattice. What it is not: a derivation of anything.
#   python3 enhanced_symmetry.py
import cmath, itertools, math
from fractions import Fraction as F
import mpmath as mp
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form
from sympy.utilities.iterables import multiset_permutations
from charge_lattice import norm, dot, add, refl, K, A1, A2, AW, SHORT, FIELDS

NEG = lambda v: tuple(-a for a in v)
SIMPLE = {"e1 - e2": A1, "e2 - e3": A2, "e3": SHORT, "-(1; 1, 1, 1)": NEG(AW)}        # the chamber is v . r >= 0 for all four; the
BOX = [v for v in itertools.product(range(-6, 7), repeat=4)]                            # positive weak root is AW = (1; 1, 1, 1) throughout
NORM2 = [v for v in BOX if norm(v) == 2]; NORM1 = [v for v in BOX if norm(v) == 1]      # left-moving currents and free fermions
NORMM2 = [v for v in BOX if norm(v) == -2]; NORMM1 = [v for v in BOX if norm(v) == -1]  # right-moving ones


def weights(v, n):
    """(h, hbar) of the charge v at the point n."""
    hb = F(dot(v, n) ** 2, -2 * norm(n)); return F(norm(v), 2) + hb, hb


def root_type(roots):
    """Type of a simply laced root system given by its roots (all of norm 2)."""
    left = set(roots); comps = []
    while left:
        comp = {left.pop()}; grew = True
        while grew:
            new = {r for r in left if any(dot(r, s) for s in comp)}; grew = bool(new); comp |= new; left -= new
        comps.append((sp.Matrix([list(r) for r in comp]).rank(), len(comp)))
    names = {(1, 2): "A1", (2, 6): "A2", (3, 12): "A3"}
    return " + ".join(sorted((names[c] for c in comps), key=lambda s: (-int(s[1:]), s))) if comps else "-"


# ---- 1. currents on the faces of the chamber ----------------------------------------------------------------------------
def faces():
    print("1. conserved currents on each face of the chamber x >= y >= z >= 0, t >= x + y + z (walls: the four simple roots)")
    # The chamber in the upper half-space model, with its cusp l = (1; 1, 0, 0) at infinity: (X, Y, r), r > 0, is the point
    # p = (l' + X e2 + Y e3 + (X^2 + Y^2 + r^2) l / 2) / r with l' = (1/2; -1/2, 0, 0), of norm -1, in the metric
    # (dX^2 + dY^2 + dr^2) / r^2, of volume dX dY dr / r^3; a wall s is r p . s = s . l' + X s . e2 + Y s . e3 + (X^2 + Y^2 + r^2) s . l / 2 >= 0.
    l, lp, e2, e3 = (1, 1, 0, 0), (F(1, 2), F(-1, 2), 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)
    assert norm(l) == norm(lp) == 0 and dot(l, lp) == -1 and dot(l, e2) == dot(l, e3) == dot(lp, e2) == dot(lp, e3) == 0
    wall = {nm: (dot(s, lp), dot(s, e2), dot(s, e3), dot(s, l)) for nm, s in SIMPLE.items()}
    assert wall == {"e1 - e2": (F(-1, 2), -1, 0, 1), "e2 - e3": (0, 1, -1, 0), "e3": (0, 0, 1, 0), "-(1; 1, 1, 1)": (1, -1, -1, 0)}
    with mp.workdps(30):
        vol = mp.quad(lambda Y: mp.quad(lambda X: 1 / (2 * (2 - Y ** 2 - (X - 1) ** 2)), [Y, 1 - Y]), [0, mp.mpf(1) / 2])
        humbert = 8 * mp.zeta(2) * mp.dirichlet(2, [0, 1, 0, -1]) / (4 * mp.pi ** 2)      # |d|^(3/2) zeta_Q(i)(2) / (4 pi^2), d = -4
        assert abs(vol - mp.catalan / 12) < mp.mpf(10) ** -25 and abs(4 * vol - humbert) < mp.mpf(10) ** -25
        print("   with its cusp (1; 1, 0, 0) at infinity of the upper half-space, the chamber is Y >= 0 (wall e3), X >= Y (e2 - e3), X + Y <= 1 (-(1; 1, 1, 1))")
        print("   and (X - 1)^2 + Y^2 + r^2 >= 2 (e1 - e2). Its volume, the integral of dX dY / (2 r^2) over the triangle (numerical quadrature), is")
        print(f"   {mp.nstr(vol, 12)} = Catalan / 12; four times it is {mp.nstr(4 * vol, 12)} = |d|^(3/2) zeta_Q(i)(2) / (4 pi^2), Humbert's volume of PSL(2, Z[i])\\H^3")
    print("   left-moving: a current, (h, hbar) = (1, 0), is a vector of norm 2 orthogonal to the point, a free fermion, (1/2, 0), one of norm 1;")
    print("   right-moving: a current, (0, 1), or a free fermion, (0, 1/2), has h = 0, so lies along n: v = +-n, with N = 2 or N = 1")
    # One sample point per face is enough. O+(3,1; Z) is the reflection group [3, 4, 4], whose diagram has no symmetry, so
    # the stabiliser of a point n of the closed chamber is the parabolic subgroup W_S generated by the reflections in the
    # walls S through n. A vector r of norm 2 or 1 orthogonal to n gives a reflection s_r in O+(3,1; Z) that fixes n, so s_r
    # is in W_S and r is a root, long or short, of the root system of S; conversely those roots are orthogonal to n. So the
    # left-moving currents and free fermions are the same at every point of an open face. Right-moving ones need N <= 2,
    # and in the chamber N >= (x + y + z)^2 - x^2 - y^2 - z^2 = 2 (xy + yz + zx): only (1; 0, 0, 0) and (2; 1, 1, 0) qualify.
    # The box |v_i| <= 6 holds every v with h + hbar <= 1: Cauchy-Schwarz for the majorant v . v + 2 (v . n)^2 / N = 2 (h + hbar)
    # gives |v_i|^2 <= 2 (h + hbar) (2 t^2 / N - 1).
    cands = sorted((v for v in itertools.product(range(0, 9), repeat=4) if all(dot(v, r) >= 0 for r in SIMPLE.values()) and math.gcd(*v) == 1),
                   key=lambda v: (F(v[0] ** 2, -norm(v)) if norm(v) < 0 else 10 ** 6, v))
    assert {v for v in cands if 0 < -norm(v) <= 2} == {(1, 0, 0, 0), (2, 1, 1, 0)}
    table = {}
    for size in (3, 2, 1, 0):
        for S in itertools.combinations(SIMPLE, size):
            pts = [v for v in cands if norm(v) < 0 and {nm for nm, r in SIMPLE.items() if dot(v, r) == 0} == set(S)]
            if not pts:
                nul = [v for v in cands if norm(v) == 0 and {nm for nm, r in SIMPLE.items() if dot(v, r) == 0} == set(S)]
                print(f"   walls {', '.join(S):34s} the cusp {nul[0]}"); continue
            n = pts[0]; N = -norm(n); assert 2 * (2 * F(n[0] ** 2, N) - 1) < 49             # so the box holds every v with h + hbar <= 1
            cur = [v for v in NORM2 if dot(v, n) == 0]; fer = [v for v in NORM1 if dot(v, n) == 0]
            rcur = [v for v in NORMM2 if weights(v, n) == (0, 1)]; rfer = [v for v in NORMM1 if weights(v, n) == (0, F(1, 2))]
            rk = sp.Matrix([list(r) for r in cur]).rank() if cur else 0
            left = " + ".join(([root_type(cur)] if cur else []) + ([{1: "u(1)", 2: "2 u(1)", 3: "3 u(1)"}[3 - rk]] if rk < 3 else []))
            table[S] = (n, root_type(cur), len(fer), len(rcur), len(rfer))
            kind = {3: "vertex", 2: "edge", 1: "wall", 0: "interior"}[size]
            print(f"   walls {', '.join(S) or '(none)':34s} {kind:8s} sample point {str(n):13s} N = {N:3d}  currents {len(cur):2d}: {root_type(cur):13s}"
                  f" free fermions {len(fer) // 2}   right-moving: currents {len(rcur)}, free fermions {len(rfer) // 2}   symmetry: left {left}, right {'A1' if rcur else 'u(1)'}")
    v = {S: t for S, t in table.items() if len(S) == 3}
    assert sorted(t[1] for t in v.values()) == ["A1 + A1 + A1", "A2 + A1", "A3"]
    (kv,) = [t for t in v.values() if t[1] == "A2 + A1"]; assert kv[0] == K and kv[2:] == (0, 0, 0)
    assert all("A2" not in t[1] or t[0][1] == t[0][2] == t[0][3] for t in table.values())
    assert {t[0]: t[3:] for t in table.values() if any(t[3:])} == {(1, 0, 0, 0): (0, 2), (2, 1, 1, 0): (2, 0)}
    print("   A2 + A1 occurs at one point of the orbifold, the vertex K = (3; 1, 1, 1): su(3)_1 + su(2)_1 on the left, u(1) on the right, no free fermion")
    print("   A2 occurs on the edge x = y = z that joins the vertex (1; 0, 0, 0), with A3 = so(6), to K")
    print("   right-moving: su(2)_1 at (2; 1, 1, 0) (N = 2, the vectors +-n), a free complex fermion at (1; 0, 0, 0) (N = 1), and u(1) at every other point")
    sc = {"A3": "SU(4)", "A1 + A1 + A1": "SU(2)^3", "A2 + A1": "SU(3) x SU(2)"}
    for n, name in (((1, 0, 0, 0), " = SO(6) x U(1)"), ((2, 1, 1, 0), ""), (K, " = S(U(2) x U(3))")):
        cur = [v for v in NORM2 if dot(v, n) == 0]; N = -norm(n)
        # simple roots: a basis of the root lattice, by taking roots positive for a generic functional and indecomposable
        f = lambda r: 1000 * r[0] + 100 * r[1] + 10 * r[2] + r[3]
        pos = [r for r in cur if f(r) > 0]; simp = [r for r in pos if not any(add(a, b) == r for a in pos for b in pos)]
        snf = smith_normal_form(sp.Matrix([list(r) for r in simp] + [list(n)]), domain=sp.ZZ)
        glue = " x ".join(f"Z{abs(snf[i, i])}" for i in range(4) if abs(snf[i, i]) != 1)
        rgt = "SU(2)" if any(weights(v, n) == (0, 1) for v in NORMM2) else "U(1)"
        inside = all(dot(e, n) % N == 0 for e in ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)))      # only when N = 1
        quot = glue if " x " not in glue else f"({glue})"
        print(f"   at {n}: Z^{{3,1}} / (left roots + Z n) = {glue}: the symmetry group is ({sc[root_type(cur)]} x {rgt}) / {quot}{name}, {rgt} right-moving"
              + (f"; every v . n is a multiple of N = {N}, so the {glue} lies in {sc[root_type(cur)]}" if inside else ""))


# ---- 2. the point K ---------------------------------------------------------------------------------------------------
def rep_name(v):
    a, b, c = dot(v, A1), dot(v, A2), dot(v, AW)
    orb = {v}
    for _ in range(4): orb |= {tuple(int(x) for x in refl(w, r)) for w in orb for r in (A1, A2, AW)}
    (dom,) = [w for w in orb if dot(w, A1) >= 0 and dot(w, A2) >= 0 and dot(w, AW) >= 0]
    col = {(0, 0): "1", (1, 0): "3", (0, 1): "3bar"}.get((dot(dom, A1), dot(dom, A2)), "?"); iso = {0: "1", 1: "2"}.get(dot(dom, AW), "?")
    return f"({col}, {iso})", len(orb)


def at_K():
    print("2. the point K: Z^{3,1} contains A2 + A1 + <-6> = (colour roots) + (weak root) + Z K with index 6")
    who = {}
    for name, vs in FIELDS.items():
        for v in vs: who[v] = name.split(" =")[0]; who[NEG(v)] = "conj " + name.split(" =")[0]
    small = [v for v in itertools.product(range(-4, 5), repeat=4)]; ground = {}
    for v in small:
        k = dot(v, K); h, hb = weights(v, K); assert hb == F(k * k, 12)
        hmin = (F(1, 3) if k % 3 else 0) + (F(1, 4) if k % 2 else 0)        # lowest weights of level-one su(3) and su(2) in the class of k
        d = h - hmin; assert d >= 0 and d.denominator == 1, (v, h, hmin)
        if d == 0: ground.setdefault(k, []).append(v)
    print("   for every v in a box: hbar = 3 Y^2, and h = (lowest weight of level-one su(3) + su(2) in the class 6Y mod 6) + a non-negative integer")
    print("   the operators with the lowest h in their class (the minuscule representations), by hypercharge:")
    print("      6Y   representation  number  norm     h    hbar  dimension  spin   field")
    for k in range(0, 8):
        vs = ground[k]; nm, size = rep_name(vs[0]); assert size == len(vs); h, hb = weights(vs[0], K)
        fld = who.get(vs[0], "the identity operator" if k == 0 else "not in a generation")
        print(f"      {k:+d}   {nm:14s} {size:4d}    {norm(vs[0]):+d}   {str(h):>5s}  {str(hb):>5s}  {str(h + hb):>6s}    {str(h - hb):>4s}   {fld}")
    print("   6Y mod 3 is triality and 6Y mod 2 is isospin parity: the quotient by Z6. The parity of the norm, the statistics of the operator, is 6Y mod 2")
    return ground


# ---- 3. the partition sum ---------------------------------------------------------------------------------------------
def partition():
    tau = complex(0.13, 0.9); q = lambda x: cmath.exp(2j * math.pi * tau * x); qb = lambda x: cmath.exp(-2j * math.pi * tau.conjugate() * x)
    R = 13; lhs = 0
    for v in itertools.product(range(-R, R + 1), repeat=4):
        k = dot(v, K); hb = k * k / 12; h = norm(v) / 2 + hb
        if h + hb < 40: lhs += q(h) * qb(hb)
    def th_A2(c): return sum(q((m + 2 * c / 3) ** 2 - (m + 2 * c / 3) * (n + c / 3) + (n + c / 3) ** 2) for m in range(-30, 31) for n in range(-30, 31))
    def th_A1(c): return sum(q((j + c / 2) ** 2) for j in range(-40, 41))
    def th_6(k): return sum(qb((6 * j + k) ** 2 / 12) for j in range(-40, 41))
    rhs = sum(th_A2(k % 3) * th_A1(k % 2) * th_6(k) for k in range(6))
    free = sum(q(j * j / 2) for j in range(-40, 41)) ** 3 * sum(qb(j * j / 2) for j in range(-40, 41))
    lhs0 = sum(q((v[1] ** 2 + v[2] ** 2 + v[3] ** 2) / 2) * qb(v[0] ** 2 / 2) for v in itertools.product(range(-R, R + 1), repeat=4))
    print(f"3. the partition sum at tau = {tau}: sum over the lattice of q^h conj(q)^hbar")
    print(f"   at K:             {lhs:.12f}")
    print(f"   sum over k mod 6 of theta_A2,k theta_A1,k conj theta_6,k:  {rhs:.12f}   difference {abs(lhs - rhs):.1e}")
    print(f"   at (1; 0, 0, 0):  {lhs0:.12f}  = theta_3^3 conj theta_3 = {free:.12f}: three left-moving and one right-moving free complex fermions")
    assert abs(lhs - rhs) < 1e-9 and abs(lhs0 - free) < 1e-9


# ---- 4. characteristic vectors -------------------------------------------------------------------------------------------
def perp_basis(n):
    """A basis of the integer vectors orthogonal to the primitive vector n, by unimodular column operations on v -> v . n."""
    a = [-n[0], n[1], n[2], n[3]]; U = [[int(i == j) for j in range(4)] for i in range(4)]       # v . n = a . v; keep a = a_0 U
    while sum(1 for x in a if x) > 1:
        p = min((i for i in range(4) if a[i]), key=lambda i: abs(a[i]))
        for i in range(4):
            if i != p and a[i]:
                q = a[i] // a[p]; a[i] -= q * a[p]
                for row in U: row[i] -= q * row[p]
    (p,) = [i for i in range(4) if a[i]]; assert abs(a[p]) == 1
    return [tuple(U[r][i] for r in range(4)) for i in range(4) if i != p]


def characteristic():
    print("4. characteristic vectors: n with v . v = v . n mod 2 for all v, that is, all four coordinates odd")
    for n in itertools.product(range(0, 8), repeat=4):
        if math.gcd(*n) != 1 or norm(n) >= 0 or not all(dot(n, r) >= 0 for r in SIMPLE.values()) or n[0] > 7: continue
        B = perp_basis(n); assert all(dot(b, n) == 0 for b in B) and sp.Matrix([[dot(a, b) for b in B] for a in B]).det() == -norm(n)
        even = all(norm(b) % 2 == 0 for b in B); char = all(c % 2 for c in n)                   # a lattice is even when a basis is
        assert even == char, n
    chars = sorted((-norm(n), n) for n in itertools.product(range(0, 12), repeat=4)
                   if all(c % 2 for c in n) and norm(n) < 0 and all(dot(n, r) >= 0 for r in SIMPLE.values()) and math.gcd(*n) == 1)
    print("   for every primitive timelike n in the chamber with t <= 7: the lattice orthogonal to n (an integer basis, of discriminant N) is even")
    print("   exactly when n is characteristic")
    print("   the characteristic ones, by N = -n . n (always 6 mod 8):", ", ".join(f"{n} N = {N}" for N, n in chars[:6]))
    assert chars[0] == (6, K) and all(N % 8 == 6 for N, _ in chars)
    print("   K is the shortest: the integral point of smallest N whose purely left-moving operators (v . n = 0) all have integer spin; its currents are A2 + A1")
    # selection: a bosonic point (n characteristic) with a current algebra of full rank 3
    print("   selection: the lattice orthogonal to a primitive timelike n is positive definite of rank 3 and discriminant N. If its roots have rank 3")
    print("   they form A3, A2 + A1 or A1 + A1 + A1, of discriminants 4, 6, 8, and the root lattice has discriminant N times the square of its index")
    print("   in it. A bosonic point has N = 6 mod 8, so N = 6, index 1, roots A2 + A1: the lattice orthogonal to n is the root lattice of SU(3) x SU(2)")
    tested = 0
    for n in itertools.product(range(0, 16), repeat=4):
        if math.gcd(*n) != 1 or norm(n) >= 0 or not all(dot(n, r) >= 0 for r in SIMPLE.values()): continue
        N = -norm(n); R = math.isqrt(2 * n[0] ** 2 // N) + 1
        cur = [v for v in itertools.product(range(-R, R + 1), repeat=3) if (n[1] * v[0] + n[2] * v[1] + n[3] * v[2]) % n[0] == 0]
        cur = [(t,) + v for v in cur for t in [(n[1] * v[0] + n[2] * v[1] + n[3] * v[2]) // n[0]] if v[0] ** 2 + v[1] ** 2 + v[2] ** 2 - t * t == 2]
        rk = sp.Matrix([list(r) for r in cur]).rank() if cur else 0; tested += 1
        if rk == 3:
            char = all(c % 2 for c in n)
            print(f"      full rank at {n}: N = {N}, {root_type(cur)}, {'bosonic' if char else 'with free fermions' if any(norm(v) == 1 and dot(v, n) == 0 for v in NORM1) else 'odd'}")
            assert (n, root_type(cur)) in [((1, 0, 0, 0), "A3"), ((2, 1, 1, 0), "A1 + A1 + A1"), (K, "A2 + A1")] and char == (n == K)
    print(f"   checked on all {tested} primitive timelike n in the chamber with coordinates below 16: full rank occurs only at the three vertices,")
    print("   and only K is bosonic. So su(3) + su(2) is the largest current algebra (in 1 + 1 dimensions, not a gauge algebra) of any bosonic")
    print("   point, and it occurs at one point of the orbifold")


# ---- 5. anomalies as moments ----------------------------------------------------------------------------------------------
def moments():
    print("5. anomalies as moments of the set of weights")
    def m1(vs): return tuple(sum(v[i] for v in vs) for i in range(4))
    def m3(vs): return {(i, j, k): sum(v[i] * v[j] * v[k] for v in vs) for i in range(4) for j in range(i, 4) for k in range(j, 4)}
    allv = [v for vs in FIELDS.values() for v in vs]; four = [v for name, vs in FIELDS.items() if not name.startswith("e^c") for v in vs]
    assert len(allv) == 15 and len(four) == 14
    assert m1(allv) == (0, 0, 0, 0) and not any(m3(allv).values())
    print("   the fifteen weights: first moment (sum of v) = 0 and third moment (sum of v (x) v (x) v, all twenty components) = 0")
    print("   these are the perturbative anomalies: the first moment the mixed gauge-gravitational one, the third every gauge anomaly of the")
    print("   maximal torus, hence of the group")
    nd = sum(1 for v in allv if dot(v, AW) % 2) // 2; assert nd == 4                    # weights with odd isospin label, two per doublet
    print(f"   the global SU(2) anomaly is not a moment; it cancels because the number of doublets, {nd}, is even")
    assert m1(four) == K and m3(four) == m3([K])
    print(f"   the fourteen weights of Q, u^c, d^c, L: first moment {m1(four)} = K, third moment = K (x) K (x) K exactly")
    print("   so one more weight w cancels both exactly when w = -K = (-3; -1, -1, -1): the weight of e^c, with 6Y = 6")
    # the fourteen as classes of rational curves: norm = 2 - |6Y| with |6Y| <= 4
    rat = [v for v in itertools.product(range(-4, 5), repeat=4) if 1 <= abs(dot(v, K)) <= 4 and norm(v) == 2 - abs(dot(v, K))]
    assert set(rat) == set(four) | {NEG(v) for v in four}
    print("   the fourteen and their conjugates are exactly the vectors with norm = 2 - |6Y| and |6Y| <= 4: on the sextic del Pezzo surface,")
    print("   (intersection form -b, canonical class K): rational curves C have C.C + C.K = -2, degree -K.C = 6Y; the fourteen are the classes of")
    print("   the 6 lines (Q), 3 pencils of conics (d^c), 2 nets of twisted cubics (conj L) and 3 families of rational quartics (conj u^c),")
    print("   and e^c = -K is the anticanonical class, of degree 6 and genus 1")
    five = [v for v in itertools.product(range(-5, 6), repeat=4) if dot(v, K) == 5 and norm(v) == -3]
    print(f"   the next class, |6Y| = 5 and norm -3: {len(five)} vectors, {rep_name(five[0])[0]} with Y = 5/6: the charges of the X boson of SU(5), not of a fermion")


# ---- 6. the series ------------------------------------------------------------------------------------------------------
def bk(v, w): return sum(a * b for a, b in zip(v[1:], w[1:])) - v[0] * w[0]           # the form of Z^{k,1}, v = (t; x_1, ..., x_k)


def tuples(k, s1, s2, lo=None):
    """Integer k-tuples in non-increasing order with sum s1 and sum of squares s2."""
    if k == 0:
        if s1 == 0 and s2 == 0: yield ()
        return
    top = math.isqrt(s2) if lo is None else min(lo, math.isqrt(s2))
    for x in range(top, -math.isqrt(s2) - 1, -1):
        r1, r2 = s1 - x, s2 - x * x
        if r2 < 0 or r1 * r1 > (k - 1) * r2 or r1 > (k - 1) * x: continue
        for rest in tuples(k - 1, r1, r2, x): yield (x,) + rest


def vectors(k, nrm, q):
    """All v in Z^{k,1} with v . v = nrm and v . K_k = q: sum x = q + 3 t and sum x^2 = nrm + t^2, so (q + 3 t)^2 <= k (nrm + t^2)
    by Cauchy-Schwarz; this quadratic condition on t holds on an interval around -3 q / (9 - k), inside -40 < t < 40."""
    assert all((q + 3 * t) ** 2 > k * (nrm + t * t) for t in (-40, 40)) and 3 * abs(q) < 40 * (9 - k)
    return [(t,) + tuple(p) for t in range(-40, 41) if (q + 3 * t) ** 2 <= k * (nrm + t * t)
            for x in tuples(k, q + 3 * t, nrm + t * t) for p in multiset_permutations(list(x))]


def simple_roots(roots):
    """The roots positive for a generic functional that are not sums of two positive roots: a basis of the root lattice."""
    f = lambda r: sum(c * 1000 ** (len(r) - i) for i, c in enumerate(r))
    pos = {r for r in roots if f(r) > 0}
    return sorted(r for r in pos if not any(tuple(a - b for a, b in zip(r, s)) in pos for s in pos))


def dynkin(simple):
    """The type of a simply laced system from its simple roots: A_m for a chain, D_m or E_m by the arms at the branch node."""
    n = len(simple); adj = {i: [j for j in range(n) if j != i and bk(simple[i], simple[j])] for i in range(n)}
    assert all(bk(s, s) == 2 for s in simple) and all(bk(simple[i], simple[j]) == -1 for i in range(n) for j in adj[i])
    seen, names = set(), []
    for i in range(n):
        if i in seen: continue
        comp, stack = {i}, [i]
        while stack:
            for j in adj[stack.pop()]:
                if j not in comp: comp.add(j); stack.append(j)
        seen |= comp; br = [u for u in comp if len(adj[u]) == 3]
        assert sum(len(adj[u]) for u in comp) == 2 * (len(comp) - 1) and len(br) <= 1 and all(len(adj[u]) <= 3 for u in comp)
        if not br: names.append(f"A{len(comp)}"); continue
        arms = []
        for j in adj[br[0]]:
            length, prev, cur = 1, br[0], j
            while [x for x in adj[cur] if x != prev]: prev, cur = cur, [x for x in adj[cur] if x != prev][0]; length += 1
            arms.append(length)
        names.append({(1, 1): "D", (1, 2): "E"}[tuple(sorted(arms)[:2])] + str(len(comp)))
    return " + ".join(sorted(names, key=lambda s: (-int(s[1:]), s)))


def weyl_orbit(v, simple):
    orb, new = {v}, [v]
    while new:
        new = [w for w in {tuple(a - bk(u, r) * b for a, b in zip(u, r)) for u in new for r in simple} if w not in orb]; orb |= set(new)
    return orb


def quotients(simple, line, n):
    """The compact connected groups with Lie algebra g + u(1), g with these simple roots, whose simply connected group G_sc has
    cyclic centre of order n. Each is (G_sc x U(1)) / Z_d, Z_d generated by (z^(n/d), exp(2 pi i a / d)) with d | n and a mod d,
    where z is the central element on which the line takes the value exp(2 pi i / n): a finite central subgroup meets U(1)
    trivially once U(1) is divided by the intersection, so it is the graph of a homomorphism on a subgroup of the centre. q -> -q
    takes a to -a and the automorphisms of g act on the centre by +-1, so a is taken up to sign. In the basis of fundamental
    weights (lam . lam' from the inverse Cartan matrix) the character lattice is {(lam, q) : [lam] + a q = 0 mod d}, [lam] the
    class in P / Q = Z_n with [line] = 1, of index d in P + Z. An invariant form with roots of norm 2 is lam . lam' + kappa q q',
    of determinant kappa d^2 / n there, so unimodular means kappa = +-n / d^2. Returns the number of pairs (d, a), and the
    (d, a, kappa, signature, parity) for which that form is integral, checked on a basis (Hermite normal form)."""
    r = len(simple); C = sp.Matrix([[bk(a, b) for b in simple] for a in simple]); Ci = C.inv()
    gen = [bk(line, s) for s in simple]                                               # the Dynkin labels of the line
    order = [t for t in range(1, n + 1) if all(x.is_integer for x in sp.Matrix([gen]) * Ci * t)][0]
    assert C.det() == n and Ci.is_positive_definite and order == n
    pairs, out = 0, []
    for d in [d for d in range(1, n + 1) if n % d == 0]:
        for a in range(d // 2 + 1):
            pairs += 1
            X = [list(C.row(i)) + [0] for i in range(r)] + [[0] * r + [d]] + \
                [[c * g for g in gen] + [q] for c in range(n) for q in range(d) if (c + a * q) % d == 0]
            B = hermite_normal_form(sp.Matrix(X).T); assert B.shape == (r + 1, r + 1) and abs(B.det()) == d
            for kappa in (-F(n, d * d), F(n, d * d)):
                gram = B.T * sp.diag(Ci, sp.Rational(kappa.numerator, kappa.denominator)) * B
                if all(x.is_integer for x in gram):
                    assert abs(gram.det()) == 1
                    out.append((d, a, kappa, (r + (kappa > 0), int(kappa < 0)), "even" if all(gram[i, i] % 2 == 0 for i in range(r + 1)) else "odd"))
    return pairs, out, gen, Ci


def series():
    print("6. the series Z^{k,1} with K_k = (3; 1, ..., 1), K_k . K_k = k - 9: the roots orthogonal to K_k and their type (from the simple roots of a")
    print("   generic functional), the glue group Z^{k,1} / (roots + Z K_k) (Smith normal form), and the vectors of norm 1 with v . K_k = 1 (unit charge)")
    print("      k   roots  type      glue   charge 1: vectors, one Weyl orbit, norm orthogonal to K_k   the group (character lattice Z^{k,1}, these roots)")
    sc = {"A2 + A1": "SU(3) x SU(2)", "A4": "SU(5)", "D5": "Spin(10)", "E6": "E6", "E7": "E7", "E8": "E8"}
    rep = {6: "(3, 2)", 10: "10", 16: "16", 27: "27", 56: "56"}             # minuscule representations: their weights are one orbit
    want = {3: (8, "A2 + A1", 6), 4: (20, "A4", 10), 5: (40, "D5", 16), 6: (72, "E6", 27), 7: (126, "E7", 56), 8: (240, "E8", 240)}
    quot = {}
    for k in range(3, 9):
        Kk = (3,) + (1,) * k
        roots = vectors(k, 2, 0); lines = vectors(k, 1, 1); simp = simple_roots(roots); typ = dynkin(simp)
        snf = smith_normal_form(sp.Matrix([list(r) for r in simp] + [list(Kk)]), domain=sp.ZZ)
        inv = [abs(snf[i, i]) for i in range(k + 1) if abs(snf[i, i]) != 1]; glue = " x ".join(f"Z{d}" for d in inv) or "1"
        orb = weyl_orbit(lines[0], simp); pn = 1 - F(1, bk(Kk, Kk))                    # v . v - (v . K_k)^2 / K_k . K_k for a line
        assert (len(roots), typ, len(lines)) == want[k] and inv == ([9 - k] if k < 8 else []) and orb == set(lines)
        grp = (f"({sc[typ]} x U(1)) / {glue} with the {rep[len(orb)]} at unit charge" if inv else f"{sc[typ]} x U(1)") + \
            {3: " = S(U(2) x U(3)), the Standard Model group", 4: ": the double cover of U(5)"}.get(k, "")
        print(f"      {k}   {len(roots):3d}    {typ:8s}  {glue:5s}  {len(lines):3d}   {str(orb == set(lines)):5s}   {str(pn):4s}       {grp}")
        quot[k] = quotients(simp, lines[0], 9 - k); gen, Ci = sp.Matrix([quot[k][2]]), quot[k][3]
        # v -> (Dynkin labels, v . K_k) maps Z^{k,1} isometrically, for kappa = -1/(9 - k), into the characters of (d, a) = (9 - k, -1):
        # both lattices are unimodular, so it is onto, and this group is (9 - k, 1) after q -> -q
        lam = lambda v: sp.Matrix([[bk(v, s) for s in simp]])
        basis = [tuple(int(i == j) for j in range(k + 1)) for i in range(k + 1)]
        assert all(all(x.is_integer for x in (lam(v) - bk(v, Kk) * gen) * Ci) for v in basis)
        assert all(bk(u, v) == (lam(u) * Ci * lam(v).T)[0] - sp.Rational(bk(u, Kk) * bk(v, Kk), 9 - k) for u in basis for v in basis)
        if k == 3: assert set(lines) == set(FIELDS["Q = (3, 2), Y = 1/6"])
        if k == 4:
            C = sp.Matrix([[bk(a, b) for b in simp] for a in simp]); fw = sorted({F(int(x.p), int(x.q)) for x in (C.inv()[i, i] for i in range(k))})
            q5 = [q for q in range(5) if (F(4, 5) - F(q * q, 5)) % 1 == 0]           # charges mod 5 at which the class of the 5 can occur
            assert fw == [F(4, 5), F(6, 5)] and [w for w in fw if (w - pn) % 1 == 0] == [F(6, 5)] and q5 == [2, 3]
    print("   so each group is self-dual: Z^{k,1} is unimodular and its roots have norm 2. At k = 3 the lines are the weights of Q.")
    print("   k = 4: a vector of charge q has a part orthogonal to K_4 of norm v . v + q^2 / 5, equal mod 1 to the norm of the fundamental weight of its")
    print(f"   class: {fw[0]} for the 5, 5bar and {fw[1]} for the 10, 10bar. So the 10 has unit charge and the 5 occurs only at charges +-2 mod 5: the group is not U(5),")
    c = sp.symbols("c"); dU = sp.expand((sp.eye(5) + c * sp.ones(5, 5)).det())
    cs = [s for e in (1, -1) for s in sp.solve(sp.Eq(dU, e), c) if s.is_integer]; assert dU == 5 * c + 1 and cs == [0]
    print(f"   which has the 5 at unit charge. The invariant forms of U(5) on its weight lattice Z^5 with roots e_i - e_j of norm 2 are I + c J, of")
    print(f"   determinant {dU}, integral and unimodular only for c = {cs[0]}: the positive-definite Z^5")
    print("   the compact connected groups with Lie algebra g + u(1), g the roots above, one for each pair (d, a): (G_sc x U(1)) / Z_d, d | n = 9 - k,")
    print("   Z_d generated by (z^(n/d), exp(2 pi i a / d)), z the central element on which the lines take exp(2 pi i / n), a mod d up to sign (the")
    print("   argument is in quotients()); characters (lam, q) with [lam] + a q = 0 mod d. The invariant form with roots of norm 2,")
    print("   lam . lam' + kappa q q', is unimodular only for kappa = +-n / d^2; the pairs (d, a) for which it is also integral (exact, on a basis):")
    print("      k   groups   self-dual: (d, a), kappa, signature, parity")
    for k, (pairs, out, gen, Ci) in quot.items():
        print(f"      {k}   {pairs:5d}    " + ";  ".join(f"({d}, {a}), {kap}, {sig}, {par}" for d, a, kap, sig, par in out))
    ours = {k: ((9 - k, 1) if k < 8 else (1, 0)) for k in quot}                     # [line] + a = 0 mod n: the group of the table above
    assert [p for p, _, _, _ in quot.values()] == [9, 4, 6, 3, 3, 1]
    assert all((ours[k][0], ours[k][1], -F(1, 9 - k), (k, 1), "odd") in quot[k][1] for k in quot)
    other = {k: sorted({(d, a) for d, a, _, _, _ in quot[k][1]} - {ours[k]}) for k in quot}
    assert other == {3: [], 4: [(5, 2)], 5: [(2, 0)], 6: [], 7: [], 8: []}
    # k = 4, (5, 2): the class at unit charge is -2 = 3 mod 5, whose weights have norm 4/5 mod 2, those of the 5: U(5) (q -> -q aside).
    # k = 5, (2, 0): Z_2 is the subgroup of order 2 of the centre, the kernel of the vector representation (the class 2, norm 1 mod 2),
    # and q is free: SO(10) x U(1)
    g4, C4 = quot[4][2], quot[4][3]; g5, C5 = quot[5][2], quot[5][3]
    assert ((sp.Matrix([g4]) * 3) * C4 * (sp.Matrix([g4]) * 3).T)[0] % 2 == sp.Rational(4, 5)
    assert ((sp.Matrix([g5]) * 2) * C5 * (sp.Matrix([g5]) * 2).T)[0] % 2 == 1
    assert [(kap, sig) for d, a, kap, sig, par in quot[7][1] if kap > 0] == [(F(1, 2), (8, 0))] and quot[7][1][-1][4] == "even"
    z5 = [v for v in itertools.product((-1, 0, 1), repeat=5) if sum(x * x for x in v) == 2]; assert len(z5) == 40 and sum(1 for v in z5 if sum(v) == 0) == 20
    print(f"   (d, a) = (n, 1) (for k = 8, (1, 0)), with kappa = -1/n, is the group of the table above: v -> (Dynkin labels, v . K_k) maps Z^{{k,1}}")
    print(f"   onto its characters. So that group is the only self-dual group with its Lie algebra for k = 3, 6, 7, 8 (for k = 7 and 8 with a second,")
    print(f"   positive-definite form: even unimodular of rank 8, E8, and E8 + <1>). It is not for k = 4, where (5, 2) is U(5) (the class of the 5 at")
    print(f"   unit charge), on Z^5 (roots the {sum(1 for v in z5 if sum(v) == 0)} vectors of norm 2 and sum 0), nor for k = 5, where (2, 0) is SO(10) x U(1), on Z^5 + <+-1>")
    print(f"   (roots the {len(z5)} vectors of norm 2 of Z^5; for the sign - that lattice is again Z^{{5,1}}, with other roots)")
    Mg = sp.Matrix([[dot(a, b) for b in ((1, 0, 0, 0), (0, 1, 1, 1))] for a in ((1, 0, 0, 0), (0, 1, 1, 1))])
    # the colour-blind plane: (a, b) = a (1; 0, 0, 0) + b (0; 1, 1, 1), Gram diag(-1, 3), 6Y = 3 (b - a), weak root (1, 1)
    plane = [(a, b) for a in range(-9, 10) for b in range(-9, 10)]
    gr = lambda u: -u[0] ** 2 + 3 * u[1] ** 2; y6 = lambda u: 3 * (u[1] - u[0])
    neutral2 = [u for u in plane if gr(u) == 2 and y6(u) == 0]
    # the nu = 2/3 edge (Kane-Fisher-Polchinski): electron lattice Z^2 with K = diag(1, -3), charge t . L with t = (1, 1) (Wen's convention)
    kfp = [(l1, l2) for l1 in range(-9, 10) for l2 in range(-9, 10)]
    iso = lambda u: (-u[0], u[1])                                             # (a, b) -> L = (-a, b): an isometry onto (Z^2, -K)
    assert all(gr(u) == -(iso(u)[0] ** 2 - 3 * iso(u)[1] ** 2) and y6(u) == 3 * (iso(u)[0] + iso(u)[1]) for u in plane)
    assert sorted(neutral2) == [(-1, -1), (1, 1)]
    print(f"   the colour-blind plane, spanned by (1; 0, 0, 0) and (0; 1, 1, 1), has Gram matrix {Mg.tolist()}; (a, b) -> (-a, b) carries it, with 2Y,")
    print("   onto the electron lattice of the quantum Hall edge at filling 2/3 with the form negated (Gram -K, K = diag(1, -3)) and its electric charge; the weak root")
    print("   (1; 1, 1, 1) is the only neutral vector of norm 2, the tunnelling current of that edge (a match of lattices only)")


def selection_series(T=11):
    """Section 7: in Z^{k,1}, k = 1 .. 9, the bosonic points (n primitive, timelike, characteristic) with currents of full rank."""
    print("7. the selection in every rank: in Z^{k,1}, the primitive timelike characteristic n (all coordinates odd) at which the")
    print("   vectors of norm 2 orthogonal to n span a lattice of rank k. Vinberg's chamber for k <= 9 is x1 >= .. >= xk >= 0, t >= x1 + x2 + x3,")
    print("   a simplex; a point on k independent mirrors is, up to the group, one of its vertices: (1; 0, ..), (2; 1, 1, 0, ..), the cusp (1; 1, 0, ..)")
    print("   and (3; 1^i, 0^(k-i)), 3 <= i <= k. The one with odd coordinates is K_k = (3; 1^k), timelike for k <= 8. Checked by a scan of the chamber:")
    def of_norm(k, m):
        out = []
        def rec(pre, left, i):
            if i == k:
                if left == 0: out.append(tuple(pre))
                return
            b = math.isqrt(left)
            for v in range(-b, b + 1): rec(pre + [v], left - v * v, i + 1)
        rec([], m, 0); return out
    def perp_roots(n):
        t, x = n[0], n[1:]; X2 = sum(v * v for v in x); amax = math.isqrt(2 * X2 // (t * t - X2)) + 1
        return [(a,) + y for a in range(-amax, amax + 1) for y in of_norm(len(x), a * a + 2) if sum(p * q for p, q in zip(x, y)) == t * a]
    found = {}
    for k in range(1, 10):
        hits = []
        for t in range(1, T + 1, 2):
            for x in itertools.product(range(1, t, 2), repeat=k):
                if any(x[i] < x[i + 1] for i in range(k - 1)) or sum(x[:3]) > t or sum(v * v for v in x) >= t * t or math.gcd(t, *x) != 1:
                    continue
                R = perp_roots((t,) + x)
                if R and sp.Matrix(R).rank() == k:
                    hits.append(((t,) + x, t * t - sum(v * v for v in x), dynkin(simple_roots(R))))
        found[k] = hits
        print(f"      k = {k}:  " + ("; ".join(f"n = {n}, N = {N}, currents {typ}" for n, N, typ in hits) or "none"))
    want = {3: "A2 + A1", 4: "A4", 5: "D5", 6: "E6", 7: "E7", 8: "E8"}
    assert all(found[k] == ([((3,) + (1,) * k, 9 - k, want[k])] if k in want else []) for k in found)
    print(f"   (scan: t <= {T}, beyond the vertices' t <= 3). So in every rank k from 3 to 8 the selection picks K_k and the del Pezzo root system E_k,")
    print("   and in ranks 1, 2 and 9 nothing: rank 4, integer Minkowski space of 3 + 1 dimensions, is the least rank with a selected point, and its")
    print("   currents are su(3) + su(2).")


# ---- 8. the gap -------------------------------------------------------------------------------------------------------
def chamber_points(k, T):
    """The primitive timelike integer points of Vinberg's chamber of Z^{k,1}, x1 >= .. >= xk >= 0, t >= x1 + x2 + x3, t <= T."""
    def desc(m, top):
        if m == 0: yield (); return
        for a in range(top, -1, -1):
            for rest in desc(m - 1, a): yield (a,) + rest
    return [(t,) + x for t in range(1, T + 1) for x in desc(k, t) if sum(x[:3]) <= t
            and t * t > sum(a * a for a in x) and math.gcd(t, *x) == 1]


def lorentz_gap(G, n, R):
    """Twice the least dimension, M(v) = v . v + 2 (v . n)^2 / N with N = -n . n, over the integer v != 0, for the
    Lorentzian Gram matrix G, exactly, with the values of M up to R and how often each occurs. Every v with M(v) <= R
    lies in the box v_i^2 <= R (M^-1)_ii, by Cauchy-Schwarz, and M^-1 = G^-1 M G^-1 since M G^-1 M = G."""
    Gs, ns = sp.Matrix(G), sp.Matrix(n); N = -(ns.T * Gs * ns)[0]; assert N > 0
    Ms = Gs + 2 * (Gs * ns) * (Gs * ns).T / N; Mi = Gs.inv() * Ms * Gs.inv()
    M = [[F(int(sp.numer(Ms[i, j])), int(sp.denom(Ms[i, j]))) for j in range(4)] for i in range(4)]
    box = [int(sp.floor(sp.sqrt(R * Mi[i, i]))) for i in range(4)]
    shells = {}
    for v in itertools.product(*[range(-b, b + 1) for b in box]):
        if any(v):
            m = sum(M[i][j] * v[i] * v[j] for i in range(4) for j in range(4))
            if m <= R: shells.setdefault(m, []).append(v)
    return dict(sorted(shells.items()))


def gap(T=40, Tk=7):
    """Section 8: the gap at n, the least dimension h + hbar = v . v / 2 + (v . n)^2 / N of an operator v != 0."""
    print("8. the gap: the least dimension h + hbar = v . v / 2 + (v . n)^2 / N of an operator v != 0 at the point n")
    dim = lambda v, n: sum(weights(v, n))
    # at K, 6 (h + hbar) = Fk(v) = 3 v . v + (v . K)^2, and 2 Fk = 3 (2t - s)^2 + s^2 + 2 ((x - y)^2 + (y - z)^2 +
    # (z - x)^2) with s = x + y + z: Fk <= 4 forces |s| <= 2, |2t - s| <= 1 and |x - y|, |y - z|, |z - x| <= 2, so
    # every coordinate is at most 2 in size
    Fk = lambda v: 3 * norm(v) + dot(v, K) ** 2
    sq = lambda v: (3 * (2 * v[0] - sum(v[1:])) ** 2 + sum(v[1:]) ** 2
                    + 2 * sum((v[i] - v[i % 3 + 1]) ** 2 for i in (1, 2, 3)))
    assert all(2 * Fk(v) == sq(v) and 6 * dim(v, K) == Fk(v) and Fk(v) % 2 == 0 and Fk(v) % 3 != 2 for v in BOX)
    low = [v for v in BOX if any(v) and Fk(v) <= 4]
    who = {}
    for name, vs in FIELDS.items():
        for v in vs: who[v] = name.split(" =")[0]; who[NEG(v)] = "conj " + name.split(" =")[0]
    assert len(low) == 18 and all(Fk(v) == 4 and max(map(abs, v)) <= 2 for v in low)
    assert sorted(who.get(v, "?") for v in low) == sorted(["Q"] * 6 + ["conj Q"] * 6 + ["d^c"] * 3 + ["conj d^c"] * 3)
    hh = sorted((who[v].replace("conj ", ""), weights(v, K)) for v in low)
    assert hh == [("Q", (F(7, 12), F(1, 12)))] * 12 + [("d^c", (F(1, 3), F(1, 3)))] * 6
    print("   at K, 6 (h + hbar) = 3 v . v + (v . K)^2 is positive, even and a square mod 3, so at least 4: the gap is")
    print("   2/3, and the 18 operators of dimension 2/3 carry the charges of Q, (h, hbar) = (7/12, 1/12), spin 1/2, and of")
    print("   d^c, (1/3, 1/3), spin 0, and their conjugates; the currents, at dimension 1, play no part")
    pts = chamber_points(3, T); e3 = (0, 0, 0, 1)
    assert all(dim(e3, n) <= F(2, 3) for n in pts) and [n for n in pts if dim(e3, n) == F(2, 3)] == [K]
    assert dim(e3, (1, 0, 0, 0)) == dim(e3, (2, 1, 1, 0)) == F(1, 2)
    print("   every point: in the chamber N >= 2(xy + yz + zx) >= 6 z^2, so e3 has dimension 1/2 + z^2 / N <= 2/3, equal")
    print(f"   only at K (checked at the {len(pts)} primitive timelike points of the chamber with t <= {T}; at the vertices")
    print("   (1; 0, 0, 0) and (2; 1, 1, 0), e3 has dimension 1/2). So K is the one point of the space of couplings with the")
    print("   largest gap: Bavard's theorem (2007) in rank 4. In Z^{k,1} the chamber gives N >= (9 - k) xk^2, so the gap is at")
    print("   most 1/2 + 1/(9 - k); at K_k (all classes (v . v, v . K_k) of dimension at most that, with every vector of each")
    print("   class), with the lightest operators by (v . v, |v . K_k|):")
    print("      k   bound    gap at K_k   lightest operators   attained   chamber points checked   by (v . v, |v . K_k|)")
    got, kinds = {}, {}
    for k in range(3, 9):
        Kk, Nk = (3,) + (1,) * k, 9 - k; bound = F(1, 2) + F(1, Nk)
        cls = {}
        for nrm in range(-3, 4):          # timelike v has (v . K_k)^2 >= -v . v Nk, so dimension >= -v . v / 2: |v . v| <= 3
            for q in range(-6, 7):        # and (v . K_k)^2 <= Nk (bound - v . v / 2) <= 18
                d = F(nrm, 2) + F(q * q, Nk)
                if d <= bound and (nrm, q) != (0, 0) and (nrm >= 0 or q * q >= -nrm * Nk):   # (0, 0) holds only v = 0
                    vs = vectors(k, nrm, q)
                    if vs: cls[(nrm, q)] = (d, len(vs))
        g = min(d for d, _ in cls.values()); cnt = sum(c for d, c in cls.values() if d == g)
        kinds[k] = {}
        for (nrm, q), (d, c) in cls.items():
            if d == g: kinds[k][(nrm, abs(q))] = kinds[k].get((nrm, abs(q)), 0) + c
        ck = chamber_points(k, Tk)
        dk = lambda n: F(1, 2) + F(n[-1] ** 2, -bk(n, n))
        assert all(dk(n) <= bound for n in ck) and [n for n in ck if dk(n) == bound] == [Kk]
        got[k] = (g, cnt)
        by = ", ".join(f"({a}, {b}): {c}" for (a, b), c in sorted(kinds[k].items(), key=lambda kv: -kv[1]))
        print(f"      {k}   {str(bound):5s}    {str(g):5s}        {cnt:4d}                 {str(g == bound):5s}"
              f"      {len(ck):4d} (t <= {Tk})            {by}")
    assert got == {3: (F(2, 3), 18), 4: (F(7, 10), 20), 5: (F(3, 4), 32), 6: (F(5, 6), 54), 7: (F(1), 240), 8: (F(1, 2), 2)}
    assert kinds == {3: {(1, 1): 12, (0, 2): 6}, 4: {(1, 1): 20}, 5: {(1, 1): 32}, 6: {(1, 1): 54},
                     7: {(1, 1): 112, (2, 0): 126, (-2, 2): 2}, 8: {(-1, 1): 2}}
    print("   the vectors (1, 1) are plus or minus the 6, 10, 16, 27, 56 lines of the del Pezzo surfaces (section 6), (0, 2) at")
    print("   k = 3 the three conic classes, (2, 0) at k = 7 the roots of E7 and (-2, 2) the vectors +-K_7. At k = 7 twice the")
    print("   dimension, v . v + (v . K_7)^2, is even (K_7 is characteristic) and unimodular with 240 vectors of norm 2: E8.")
    print("   At k = 8 the bound 3/2 is not attained: K_8 itself, of norm -1, has dimension 1/2")
    # at K three times twice the dimension, Fk, is A2 (x) A2, and so is the SU(3)_1 point of the c = 2 Narain theories,
    # whose majorant on the basis (roots, 0), (weights, weights) is [[C, I], [I, 2 C^-1]], C the Cartan matrix of A2
    C2 = [[2, -1], [-1, 2]]; A2A2 = [[C2[i // 2][j // 2] * C2[i % 2][j % 2] for j in range(4)] for i in range(4)]
    Fb = lambda v, w: 3 * dot(v, w) + dot(v, K) * dot(w, K)
    BK = [(-1, 0, -1, -1), (0, 0, 1, 0), (1, 0, 1, 0), (-1, -1, -1, 0)]
    assert [[Fb(a, b) for b in BK] for a in BK] == A2A2 and abs(sp.Matrix(BK).det()) == 1
    GN = [[6, -3, 3, 0], [-3, 6, 0, 3], [3, 0, 4, 2], [0, 3, 2, 4]]                     # 3 [[C, I], [I, 2 C^-1]]
    LN = [[2, -1, 1, 0], [-1, 2, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]]                     # pL^2 - pR^2: even, determinant 1
    BN = [(-1, -1, 0, 1), (0, 0, 1, -1), (0, 1, 1, -1), (0, 0, -1, 0)]
    gram = lambda G, B: [[sum(G[i][j] * a[i] * b[j] for i in range(4) for j in range(4)) for b in B] for a in B]
    assert gram(GN, BN) == A2A2 and abs(sp.Matrix(BN).det()) == 1 and sp.Matrix(LN).det() == 1
    minN = [v for v in itertools.product(range(-2, 3), repeat=4) if gram(GN, [v])[0][0] == 4]
    assert len(minN) == 18 and all(gram(LN, [v])[0][0] == 0 for v in minN)
    print("   at K, 3 (v . v + (v . K)^2 / 3) is A2 (x) A2 (an explicit basis), and so is 3 (pL^2 + pR^2) at the SU(3)_1 point")
    print("   of the c = 2 Narain theories, the point of largest gap there (Bavard 2014; Chu and Jung 2026): the same")
    print("   dimensions with the same multiplicities, but there the 18 lightest operators have spin 0, at K 12 of them 1/2")
    # the bosonic operators, v . v even: the even sublattice, which is the Picard universe's own lattice
    ev = [v for v in BOX if any(v) and norm(v) % 2 == 0]; E1 = (1, 0, 0, 0)
    gE = min(dim(v, E1) for v in ev); gK = min(dim(v, K) for v in ev)
    nE = sum(1 for v in ev if dim(v, E1) == gE); nK = sum(1 for v in ev if dim(v, K) == gK)
    assert (gE, nE, gK, nK) == (1, 24, F(2, 3), 6)
    f = (1, 1, 0, 0)     # in the chamber, with x the largest, 2tx >= 2x^2 + 2xy + 2xz >= 2x^2 + y^2 + z^2: (t - x)^2 <= N
    assert all(dim(f, n) <= 1 for n in pts) and [n for n in pts if dim(f, n) == 1] == [E1]
    print(f"   the bosonic operators alone, the even sublattice (the Picard universe's own lattice): at (1; 0, 0, 0) the gap")
    print(f"   is {gE}, with {nE} operators (twice the dimension is the norm of D4); at K it is {gK} ({nK}, the d^c). In the")
    print("   chamber the null vector (1; 1, 0, 0) has dimension (t - x)^2 / N <= 1, equal only at (1; 0, 0, 0): there the")
    print("   largest gap is at (1; 0, 0, 0), not at K, so the extremum at K needs the operators of half-integer spin")
    # the lattice of Hermitian forms of Q(sqrt -7): Z^4 with v . w - (v . K)(w . K) (hermitian_currents.py, section 3)
    b7 = lambda v, w: dot(v, w) - dot(v, K) * dot(w, K)
    E4 = [tuple(int(i == j) for j in range(4)) for i in range(4)]
    G7 = [[b7(a, b) for b in E4] for a in E4]
    atK = lorentz_gap(G7, K, F(5, 2))
    assert list(atK) == [2, F(7, 3)] and len(atK[2]) == 8 and all(b7(v, v) == 2 and b7(v, K) == 0 for v in atK[2])
    W = (10, 3, 4, 2); atW = lorentz_gap(G7, W, F(9, 4))
    assert b7(W, W) == -512 and min(atW) == F(513, 256) and len(atW[F(513, 256)]) == 6
    print("   in the lattice of Hermitian forms of Q(sqrt -7) the gap at K is 1, attained only by its 8 currents (the next")
    print("   dimension is 7/6); a root r has dimension 1 + (r . u)^2 >= 1 at every point u, so near K the gap is at least 1:")
    print("   K is a local minimum of the gap there, and the point (10; 3, 4, 2) has gap 513/512. The largest gap")
    print("   characterises K in Z^{3,1}, as the rank-4 case of a theorem about densest lattices, but not in the even")
    print("   sublattice or in the lattice of Q(sqrt -7)")


if __name__ == "__main__":
    faces(); at_K(); partition(); characteristic(); moments(); series(); selection_series(); gap()
