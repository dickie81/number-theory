# The Picard universe at the least level that keeps SL(2, Z) and admits odd twists.
#   R = Z[i]/(1+i)^3, a ring of order 8 containing Z/4 (Z meets (1+i)^3 in 4Z). G = SL(2, R) is the image of
#   SL(2, Z[i]) (checked: the images of S, T, [[1, i], [0, 1]] and diag(-i, i) generate it), H = SL(2, Z/4) inside it
#   is the image of SL(2, Z), and Gamma' = {g in SL(2, Z[i]) : g mod (1+i)^3 in H} is a subgroup of index [G : H] that
#   contains SL(2, Z) and -1. Every representation of SL(2, Z/4) pulls back to Gamma', so the five twists of S4' do.
#   1. Ring checks, |G|, |H|, the index, and that no smaller ideal n of Z[i] has Z meeting it in 4Z.
#   2. The cusps of Gamma' (double cosets H \ G / B, B the image of the stabiliser of infinity), their widths.
#   3. For each cusp and each representation rho of SL(2, Z/4): the invariants of the cusp group acting on
#      C^2 (x) V, the spinor factor of b = [[u, x], [0, 1/u]] being u on one component and 1/u on the other. A nonzero
#      invariant is a continuous-spectrum channel of the twisted Dirac operator (n+ on the component with u, n- on
#      the one with 1/u). Untwisted representations (rho(-1) = 1) have none, since -1 acts as -1 on spinors.
#   4. Complex conjugation of entries fixes H pointwise, so Gamma' and its twists are mirror-invariant.
#   5. The same count for SL(2, O), O the ring of Q(sqrt-7), at level one with the twists through w -> 2, for
#      comparison (one cusp, stabiliser +-[[1, x], [0, 1]], x in O, image <T> in SL(2, Z/4)).
#   python3 picard_level_twist.py
import itertools
import numpy as np


# ---------- the ring R = Z[i]/(1+i)^3: a + b i, a mod 4, b mod 2 (2i = 2 in R) ----------
def red(x, y):
    b = y % 2
    return ((x + y - b) % 4, b)


def radd(p, q): return red(p[0] + q[0], p[1] + q[1])
def rmul(p, q): return red(p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0])
def rneg(p): return red(-p[0], -p[1])


R = [(a, b) for a in range(4) for b in range(2)]
ZERO, ONE, I = (0, 0), (1, 0), (0, 1)


def ring_checks():
    rng = np.random.default_rng(1)
    ok = True
    for _ in range(2000):
        x1, y1, x2, y2 = (int(v) for v in rng.integers(-50, 50, 4))
        ok &= red(x1 * x2 - y1 * y2, x1 * y2 + y1 * x2) == rmul(red(x1, y1), red(x2, y2))
        ok &= red(x1 + x2, y1 + y2) == radd(red(x1, y1), red(x2, y2))
    kernel_gens = [red(-2, 2), red(4, 0)]          # (1+i)^3 = -2 + 2i, and 4 = -(1+i)^4
    nonzero = [red(2, 0), red(1, 1), red(0, 2)]    # 2, 1 + i, 2i are not in (1+i)^3
    units = [red(1, 0), red(0, 1), red(-1, 0), red(0, -1)]
    return ok, all(k == ZERO for k in kernel_gens), all(n != ZERO for n in nonzero), len(set(units)) == 4


# ---------- SL(2, R) ----------
def mmul(X, Y):
    (a, b), (c, d) = X
    (e, f), (g, h) = Y
    return ((radd(rmul(a, e), rmul(b, g)), radd(rmul(a, f), rmul(b, h))),
            (radd(rmul(c, e), rmul(d, g)), radd(rmul(c, f), rmul(d, h))))


def det(X):
    (a, b), (c, d) = X
    return radd(rmul(a, d), rneg(rmul(b, c)))


def minv(X):
    (a, b), (c, d) = X
    return ((d, rneg(b)), (rneg(c), a))


def closure(gens):
    one = ((ONE, ZERO), (ZERO, ONE))
    seen, frontier = {one}, [one]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mmul(x, g)
                if y not in seen:
                    seen.add(y)
                    new.append(y)
        frontier = new
    return seen


G = [((a, b), (c, d)) for a, b, c, d in itertools.product(R, repeat=4) if det(((a, b), (c, d))) == ONE]
M1 = ((red(-1, 0), ZERO), (ZERO, red(-1, 0)))
S = ((ZERO, red(-1, 0)), (ONE, ZERO))
T = ((ONE, ONE), (ZERO, ONE))
TI = ((ONE, I), (ZERO, ONE))
D = ((red(0, -1), ZERO), (ZERO, I))
H = sorted(closure([S, T]))
Hset = set(H)
is_int = lambda X: all(e[1] == 0 for row in X for e in row)


# ---------- SL(2, Z/4) and its representations ----------
def to4(X):  # an element of H as a tuple (a, b, c, d) mod 4
    (a, b), (c, d) = X
    return (a[0], b[0], c[0], d[0])


def chi(g):   # the Bruhat formula of lib/core/LevelOneTwist.lean
    a, b, c, d = g
    if (c * c) % 4 == 1:
        return (c * (a + d + 1)) % 4
    if (b * b) % 4 == 1:
        return (-b * (a + d + 1)) % 4
    return (a - 1 + b + c) % 4


def mul4(x, y):
    return ((x[0] * y[0] + x[1] * y[2]) % 4, (x[0] * y[1] + x[1] * y[3]) % 4,
            (x[2] * y[0] + x[3] * y[2]) % 4, (x[2] * y[1] + x[3] * y[3]) % 4)


def inv4(x):
    return (x[3], -x[1] % 4, -x[2] % 4, x[0])


G4 = [to4(h) for h in H]
order3 = [g for g in G4 if mul4(g, mul4(g, g)) == (1, 0, 0, 1) and g != (1, 0, 0, 1)]
subs = sorted({frozenset([g, mul4(g, g), (1, 0, 0, 1)]) for g in order3}, key=sorted)
assert len(subs) == 4
perm = {g: tuple(subs.index(frozenset(mul4(mul4(g, x), inv4(g)) for x in s)) for s in subs) for g in G4}


def permmat(p, n):
    P = np.zeros((n, n))
    for k, pk in enumerate(p):
        P[pk, k] = 1
    return P


def sign(p):
    s, seen = 1, set()
    for k in range(len(p)):
        if k in seen:
            continue
        j, L = k, 0
        while j not in seen:
            seen.add(j)
            j = p[j]
            L += 1
        s *= (-1) ** (L - 1)
    return s


pairings = [frozenset([frozenset([0, 1]), frozenset([2, 3])]), frozenset([frozenset([0, 2]), frozenset([1, 3])]),
            frozenset([frozenset([0, 3]), frozenset([1, 2])])]


def s3(p):
    return tuple(pairings.index(frozenset(frozenset(p[x] for x in pr) for pr in P)) for P in pairings)


E4 = np.array([[1, 0, 0], [0, 1, 0], [0, 0, 1], [-1, -1, -1]], float)       # basis of the sum-zero subspace
E3 = np.array([[1, 0], [0, 1], [-1, -1]], float)
std3 = lambda p: np.linalg.pinv(E4) @ permmat(p, 4) @ E4
std2 = lambda p: np.linalg.pinv(E3) @ permmat(s3(p), 3) @ E3
S4REPS = {'1': lambda p: np.eye(1), "1'": lambda p: np.eye(1) * sign(p), '2': std2,
          '3': std3, "3'": lambda p: std3(p) * sign(p)}


def rep(name, twisted):
    base = S4REPS[name]
    return {g: (1j ** chi(g) if twisted else 1) * base(perm[g]).astype(complex) for g in G4}


# NPP's names for the twists (Novichkov-Penedo-Petcov 2006.03058): chi = 1^', chi (x) sign = 1^, chi (x) 2 = 2^,
# chi (x) 3' = 3^ (the weight-one triplet), chi (x) 3 = 3^'.
NAMES = {('1', True): "1^' = chi", ("1'", True): '1^ = chi.sign', ('2', True): '2^', ("3'", True): '3^ = chi.3\'',
         ('3', True): "3^' = chi.3"}


def check_reps():
    out = []
    for name in S4REPS:
        for tw in (False, True):
            r = rep(name, tw)
            hom = max(np.abs(r[mul4(x, y)] - r[x] @ r[y]).max() for x in G4 for y in G4)
            chars = np.array([np.trace(r[g]) for g in G4])
            irr = np.vdot(chars, chars).real / len(G4)
            minus = r[(3, 0, 0, 3)]
            out.append((name, tw, hom < 1e-9, round(irr, 9), np.allclose(minus, -np.eye(len(minus)))))
    return out


# ---------- cusps of Gamma' and their channels ----------
UNITS = {red(1, 0): 1, red(0, 1): 1j, red(-1, 0): -1, red(0, -1): -1j}
uinv = lambda u: next(v for v in R if rmul(u, v) == ONE)
B = [((u, x), (ZERO, uinv(u))) for u in UNITS for x in R]
assert all(det(b) == ONE for b in B)
assert len(B) == 32


def cusps():
    seen, reps = set(), []
    for g in G:
        if g in seen:
            continue
        orbit = {mmul(mmul(h, g), b) for h in H for b in B}
        seen |= orbit
        reps.append((g, len(orbit)))
    return reps


def channels(g, r, dim):
    # cusp group image F = {b in B : g b g^-1 in H}; average sigma(b) (x) rho(g b g^-1) over F
    gi = minv(g)
    F = [b for b in B if mmul(mmul(g, b), gi) in Hset]
    Pp = sum(UNITS[b[0][0]] * r[to4(mmul(mmul(g, b), gi))] for b in F) / len(F)
    Pm = sum(np.conj(UNITS[b[0][0]]) * r[to4(mmul(mmul(g, b), gi))] for b in F) / len(F)
    return len(F), int(round(np.trace(Pp).real)), int(round(np.trace(Pm).real)), F


def rconj(p): return red(p[0], -p[1])
def mconj(X): return tuple(tuple(rconj(e) for e in row) for row in X)


def rotation_in(F):
    return sorted({UNITS[b[0][0]] ** 2 for b in F}, key=lambda z: (z.real, z.imag))


if __name__ == '__main__':
    ok, ker, nz, un = ring_checks()
    print(f"R = Z[i]/(1+i)^3: reduction is a ring map: {ok}; (1+i)^3 and 4 map to 0: {ker}; 2, 1+i, 2i do not: {nz};"
          f" the four units stay distinct: {un}")
    small = []
    for x in range(-4, 5):
        for y in range(-4, 5):
            n = x * x + y * y
            if 0 < n < 8:
                # the ideal (x + yi) meets Z in mZ with m the least positive integer it contains: m = n / gcd(x, y)
                g = np.gcd(x, y)
                small.append((n, n // g))
    print("ideals of norm < 8: (norm, generator of their intersection with Z):", sorted(set(small)),
          "; none is 4, so (1+i)^3, of norm 8, is the least ideal meeting Z in 4Z")
    print(f"|SL(2, R)| = {len(G)}; the images of S, T, [[1, i], [0, 1]], diag(-i, i) generate a group of order "
          f"{len(closure([S, T, TI, D]))}; H = <S, T> = SL(2, Z/4) of order {len(H)}, all integer: "
          f"{all(is_int(h) for h in H)}, every integer matrix of determinant 1 in it: "
          f"{len([g for g in G if is_int(g)]) == len(H)}; index [G : H] = {len(G) // len(H)}; -1 in H: {M1 in Hset}")
    print("diag(i, -i) in H:", D in Hset, "(so the commutator [S, diag(i, -i)] = -1 of level one is gone)")
    print("complex conjugation: is a ring automorphism of R:",
          all(rconj(rmul(p, q)) == rmul(rconj(p), rconj(q)) and rconj(radd(p, q)) == radd(rconj(p), rconj(q))
              for p in R for q in R),
          "; maps H to H fixing every element:", all(mconj(h) == h for h in H),
          "; so Gamma' and every twist pulled back to it are invariant under the mirror z -> conj(z)")
    print("representations of SL(2, Z/4) (S4 irrep, twisted by chi, homomorphism, <char, char>, rho(-1) = -1):")
    for row in check_reps():
        print("   ", row)
    cs = cusps()
    print(f"cusps of Gamma': {len(cs)}; double-coset sizes {[n for _, n in cs]} (sum {sum(n for _, n in cs)})")
    for k, (g, n) in enumerate(cs):
        _, _, _, F = channels(g, rep('1', True), 1)
        print(f"  cusp {k}: |H g B| = {n}, cusp group image of order {len(F)}, rotations u^2 in it: {rotation_in(F)}")
    print("channels (n+, n-) at each cusp, for the five twists, and the untwisted triplet for contrast:")
    for name in ['1', "1'", '2', "3'", '3']:
        r = rep(name, True)
        dim = r[(1, 0, 0, 1)].shape[0]
        per = [channels(g, r, dim)[1:3] for g, _ in cs]
        print(f"   {NAMES[(name, True)]:>18} (dim {dim}): {per}; total {sum(a for a, _ in per)} + {sum(b for _, b in per)}")
    r = rep('3', False)
    print("   untwisted 3:", [channels(g, r, 3)[1:3] for g, _ in cs])
    # Q(sqrt-7) at level one: one cusp, stabiliser +-[[1, x], [0, 1]], image {+-T^k}; spinor factor +-1
    print("Q(sqrt-7), level one, twists through w -> 2 (one cusp; cusp group image {+-T^k}):")
    for name in ['1', "1'", '2', "3'", '3']:
        r = rep(name, True)
        Fq = [(s, k) for s in (1, -1) for k in range(4)]
        Pp = sum(s * r[mul4((1, k, 0, 1), (1, 0, 0, 1) if s == 1 else (3, 0, 0, 3))] for s, k in Fq) / 8
        print(f"   {NAMES[(name, True)]:>18}: n+ = n- = {int(round(np.trace(Pp).real))}")
