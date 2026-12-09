# Which twists ring? For each of the nine imaginary quadratic fields of class number one, take the twisting group of
# least level, SL(2, O/n) (n the ideal of least norm with -1 != 1 modulo n), and each of its irreducible twists rho
# (rho(-1) = -1), pulled back to SL(2, O). The orbifold PSL(2, O)\H^3 has one cusp, with stabiliser
# {[[u, x], [0, 1/u]] : u a unit, x in O}. On the constant spinors along the cusp, b = [[u, x], [0, 1/u]] acts by u on
# one component and by 1/u on the other, and on the internal space by rho(b mod n). The twisted Dirac operator has a
# continuous-spectrum channel for each invariant (Baer's criterion, with the holonomy twisted by rho):
#   n+ = (1/|F|) sum_{b in F} u(b) chi_rho(b mod n),   n- = the same with 1/u(b),
# F the cusp group's image in (units) x SL(2, O/n), which is all pairs (u, [[u mod n, x], [0, 1/u mod n]]).
# The characters come from Burnside's algorithm (class multiplication coefficients). Also Q(sqrt-7) at other levels:
# p^3 (Z/8), (4) = p^2 pbar^2 (Z/4 x Z/4) and (3) (F_9); with --deep p^4 (Z/16); with --mixed the levels p^2 (sqrt-7)
# (Z/4 x F_7) and p^2 (3) (Z/4 x F_9), about a minute. At every level the twists of odd dimension that ring have
# dimension divisible by 3, and at the 2-power levels all twists that ring do.
#   python3 ringing_twists.py [--deep] [--mixed]
import sys
import cmath
import numpy as np


def burnside(elems, mul, inv):
    G = list(elems)
    cls, where = [], {}
    for g in G:
        if g in where:
            continue
        c = sorted({mul(mul(x, g), inv(x)) for x in G})
        for x in c:
            where[x] = len(cls)
        cls.append(c)
    r, reps = len(cls), [c[0] for c in cls]
    A = np.zeros((r, r, r))
    for i in range(r):
        for k in range(r):
            for x in cls[i]:
                A[i, where[mul(inv(x), reps[k])], k] += 1
    rng = np.random.default_rng(7)
    vals, vecs = np.linalg.eig(sum(rng.normal() * A[i] for i in range(r)))
    sizes = np.array([len(c) for c in cls], float)
    one = where[mul(G[0], inv(G[0]))]
    chars = []
    for v in vecs.T:
        v = v / v[one]
        d = int(round(np.sqrt((len(G) / np.sum(np.abs(v) ** 2 / sizes)).real)))
        chars.append(d * v / sizes)
    chars = np.array(chars)
    # orthogonality check: sum_g chi(g) conj(psi(g)) = |G| delta
    gram = (chars * sizes) @ chars.conj().T / len(G)
    assert np.allclose(gram, np.eye(r), atol=1e-6), "character table failed orthogonality"
    return where, chars


def sl2(R, rmul, radd, rneg, zero, one):
    E = [(a, b, c, d) for a in R for b in R for c in R for d in R if radd(rmul(a, d), rneg(rmul(b, c))) == one]
    mul = lambda x, y: (radd(rmul(x[0], y[0]), rmul(x[1], y[2])), radd(rmul(x[0], y[1]), rmul(x[1], y[3])),
                        radd(rmul(x[2], y[0]), rmul(x[3], y[2])), radd(rmul(x[2], y[1]), rmul(x[3], y[3])))
    inv = lambda x: (x[3], rneg(x[1]), rneg(x[2]), x[0])
    return E, mul, inv


def zmod(N):
    return list(range(N)), (lambda a, b: a * b % N), (lambda a, b: (a + b) % N), (lambda a: -a % N), 0, 1


def f9():  # F_9 = F_3[y]/(y^2 + 1)
    E = [(a, b) for a in range(3) for b in range(3)]
    return (E, (lambda u, v: ((u[0] * v[0] - u[1] * v[1]) % 3, (u[0] * v[1] + u[1] * v[0]) % 3)),
            (lambda u, v: ((u[0] + v[0]) % 3, (u[1] + v[1]) % 3)), (lambda u: (-u[0] % 3, -u[1] % 3)), (0, 0), (1, 0))


# Each field: O = Z[w] with w^2 = A + B w; the units as (complex value, element a + b w); the residue ring and the
# image of w in it (a root of x^2 - B x - A there).
FIELDS = {
    1: dict(A=-1, B=0, ring=zmod(5), w=3, units=[(1, (1, 0)), (1j, (0, 1)), (-1, (-1, 0)), (-1j, (0, -1))],
            level='a prime over 5 (split): i -> 3'),
    2: dict(A=-2, B=0, ring=zmod(3), w=1, units=[(1, (1, 0)), (-1, (-1, 0))], level='a prime over 3 (split): sqrt-2 -> 1'),
    3: dict(A=-1, B=1, ring=zmod(3), w=2,
            units=[(cmath.exp(1j * cmath.pi * k / 3), e) for k, e in
                   enumerate([(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)])],
            level='(sqrt-3) (ramified): w = e^(i pi/3) -> 2'),
    7: dict(A=-2, B=1, ring=zmod(4), w=2, units=[(1, (1, 0)), (-1, (-1, 0))], level='p^2, p over 2 (split): w -> 2 mod 4'),
    11: dict(A=-3, B=1, ring=zmod(3), w=1, units=[(1, (1, 0)), (-1, (-1, 0))], level='a prime over 3 (split): w -> 1'),
    19: dict(A=-5, B=1, ring=zmod(5), w=1, units=[(1, (1, 0)), (-1, (-1, 0))], level='a prime over 5 (split): w -> 1'),
}
for d, c in ((43, -11), (67, -17), (163, -41)):
    FIELDS[d] = dict(A=c, B=1, ring=f9(), w=None, units=[(1, (1, 0)), (-1, (-1, 0))], level='(3) (inert): O/3 = F_9')


def setup(d):
    F = FIELDS[d]
    R, rmul, radd, rneg, zero, one = F['ring']
    if F['w'] is None:   # find a root of x^2 - x - A in F_9
        F['w'] = next(x for x in R if radd(radd(rmul(x, x), rneg(x)), rneg(intc(F['A'], radd, rneg, zero, one))) == zero)
    w = F['w']
    # check w is a root of x^2 - B x - A
    lhs = radd(radd(rmul(w, w), rneg(rmul(intc(F['B'], radd, rneg, zero, one), w))), rneg(intc(F['A'], radd, rneg, zero, one)))
    assert lhs == zero, (d, lhs)
    red = lambda e: radd(intc(e[0], radd, rneg, zero, one), rmul(intc(e[1], radd, rneg, zero, one), w))
    return F, R, rmul, radd, rneg, zero, one, red


def product_ring(R1, R2):
    E1, m1, a1, n1, z1, o1 = R1
    E2, m2, a2, n2, z2, o2 = R2
    return ([(x, y) for x in E1 for y in E2], lambda u, v: (m1(u[0], v[0]), m2(u[1], v[1])),
            lambda u, v: (a1(u[0], v[0]), a2(u[1], v[1])), lambda u: (n1(u[0]), n2(u[1])), (z1, z2), (o1, o2))


def intc(n, radd, rneg, zero, one):
    x = zero
    for _ in range(abs(n)):
        x = radd(x, one)
    return x if n >= 0 else rneg(x)


def ring_twists(d, ring=None, w=None, units=None, label=None):
    if ring is None:
        F, R, rmul, radd, rneg, zero, one, red = setup(d)
        units = F['units']
    else:
        R, rmul, radd, rneg, zero, one = ring
        red = lambda e: radd(intc(e[0], radd, rneg, zero, one), rmul(intc(e[1], radd, rneg, zero, one), w))
    E, mul, inv = sl2(R, rmul, radd, rneg, zero, one)
    where, chars = burnside(E, mul, inv)
    I = (one, zero, zero, one)
    M1 = (rneg(one), zero, zero, rneg(one))
    uinv = lambda u: next(v for v in R if rmul(u, v) == one)
    # the cusp group's image: (u, [[ubar, x], [0, 1/ubar]]) for every unit u and every x in O/n
    Fc = [(uc, (red(ue), x, zero, uinv(red(ue)))) for uc, ue in units for x in R]
    out = []
    for ch in chars:
        dim = int(round(ch[where[I]].real))
        if ch[where[M1]].real > -dim + 0.5:
            continue  # not a twist
        npl = sum(uc * ch[where[b]] for uc, b in Fc) / len(Fc)
        nmi = sum(np.conj(uc) * ch[where[b]] for uc, b in Fc) / len(Fc)
        assert abs(npl - round(npl.real)) < 1e-6 and abs(nmi - round(nmi.real)) < 1e-6
        out.append((dim, int(round(npl.real)), int(round(nmi.real))))
    return len(E), sorted(out)


if __name__ == '__main__':
    print("field, least level, |SL(2, O/n)|, irreducible twists as (dimension, n+, n-), and the dimensions that ring:")
    for d in (1, 2, 3, 7, 11, 19, 43, 67, 163):
        n, tw = ring_twists(d)
        ringing = sorted(dim for dim, a, b in tw if a + b > 0)
        print(f"  Q(sqrt-{d}): {FIELDS[d]['level']}; order {n}; twists {tw}; ringing dimensions {ringing}")
    print("Q(sqrt-7) at other levels (w -> a root of x^2 - x + 2 in O/n; units +-1):")
    F9 = f9()
    R9, m9, a9, n9, z9, o9 = F9
    w9 = next(x for x in R9 if a9(a9(m9(x, x), n9(x)), intc(2, a9, n9, z9, o9)) == z9)
    Z44 = product_ring(zmod(4), zmod(4))
    levels = [("p^3, Z/8, w -> 6", zmod(8), 6), ("(4) = p^2 pbar^2, Z/4 x Z/4, w -> (2, 3)", Z44, (2, 3)),
              (f"(3), F_9, w -> {w9}", F9, w9)]
    if '--deep' in sys.argv:
        levels.append(("p^4, Z/16, w -> 6", zmod(16), 6))
    if '--mixed' in sys.argv:
        levels.append(("p^2 (sqrt-7), Z/4 x F_7, w -> (2, 4)", product_ring(zmod(4), zmod(7)), (2, 4)))
        levels.append((f"p^2 (3), Z/4 x F_9, w -> (2, {w9})", product_ring(zmod(4), F9), (2, w9)))
    for name, ring, w in levels:
        n, tw = ring_twists(7, ring=ring, w=w, units=[(1, (1, 0)), (-1, (-1, 0))])
        ringing = sorted(dim for dim, a, b in tw if a + b > 0)
        odd = [dm for dm in ringing if dm % 2]
        print(f"  level {name}: order {n}; {len(tw)} twists; ringing dimensions {ringing}; of odd dimension {odd}, "
              f"all divisible by 3: {all(dm % 3 == 0 for dm in odd)}")
