# The massless photon of the Q(sqrt-259) universe: the elliptic curves with good reduction everywhere over
# K = Q(sqrt-259) (LMFDB 2.0.259.1-1.1-a1 and -b1, a = (1 + sqrt-259)/2, a^2 - a + 65 = 0), whose Bianchi newforms are
# harmonic 1-forms (curl eigenvalue 0) on GL(2, O_K)\H^3. Checks: j-invariant, discriminant norm, and the Frobenius traces
# a_P = N(P) + 1 - #E(F_P) at split primes P (residue field F_p), i.e. the zero mode's Hecke eigenvalues.
from fractions import Fraction as Fr

def kron(D, p):          # Legendre symbol (D/p), p an odd prime
    r = pow(D % p, (p - 1) // 2, p); return -1 if r == p - 1 else r

# exact arithmetic in K: x + y a with a^2 = a - 65
def mul(u, v): x1, y1 = u; x2, y2 = v; return (x1 * x2 - 65 * y1 * y2, x1 * y2 + x2 * y1 + y1 * y2)
def add(*us): return (sum(u[0] for u in us), sum(u[1] for u in us))
def sc(c, u): return (c * u[0], c * u[1])
def norm(u): x, y = u; return x * x + x * y + 65 * y * y          # N(x + y a) with a + abar = 1, a abar = 65

def invariants(a1, a2, a3, a4, a6):
    b2 = add(mul(a1, a1), sc(4, a2)); b4 = add(sc(2, a4), mul(a1, a3)); b6 = add(mul(a3, a3), sc(4, a6))
    b8 = add(mul(mul(a1, a1), a6), sc(4, mul(a2, a6)), sc(-1, mul(mul(a1, a3), a4)), mul(a2, mul(a3, a3)), sc(-1, mul(a4, a4)))
    c4 = add(mul(b2, b2), sc(-24, b4))
    D = add(sc(-1, mul(mul(b2, b2), b8)), sc(-8, mul(b4, mul(b4, b4))), sc(-27, mul(b6, b6)), sc(9, mul(b2, mul(b4, b6))))
    return c4, D

curves = {"a1": [(0, 0), (1, 0), (1, 0), (3, -1), (-6, 0)],      # y^2 + y = x^3 + x^2 + (3 - a) x - 6
          "b1": [(0, 0), (1, 0), (1, 0), (2, 1), (-6, 0)]}       # y^2 + y = x^3 + x^2 + (2 + a) x - 6
for name, co in curves.items():
    c4, D = invariants(*co); c43 = mul(c4, mul(c4, c4))
    # j = c4^3 / D: compute c4^3 * conj(D) / N(D)
    Dc = (D[0] + D[1], -D[1]); num = mul(c43, Dc); nD = norm(D)
    j = (Fr(num[0], nD), Fr(num[1], nD))
    e5 = 0
    while nD % 5 ** (e5 + 1) == 0: e5 += 1
    above5 = [r for r in range(5) if (D[0] + D[1] * r) % 5 == 0]       # primes (5, a - r), r = 0, 1, dividing D
    print(f"{name}: N(disc) = 5^{e5} (rest {nD // 5 ** e5});  j = {j[0]} + {j[1]} a;  divisible by (5, a - r) for r in {above5}")
    # Good reduction everywhere: N(disc) is a power of 5 and only one prime above 5 divides disc, so (disc) = P5^12; j is
    # integral and a 5-unit, so v(c4) = 4, v(c6) >= 6 at P5 and the model is non-minimal there by exactly one step (p = 5 >= 5).
    assert nD // 5 ** e5 == 1 and e5 == 12 and len(above5) == 1 and j[1] == 0 and j[0].denominator == 1 and j[0] % 5 != 0

def count(co, p, r):     # #E(F_p) for the reduction at the prime P = (p, a - r), r a root of x^2 - x + 65 mod p
    ev = lambda u: (u[0] + u[1] * r) % p
    a1, a2, a3, a4, a6 = map(ev, co); n = 1
    for x in range(p):
        rhs = (x * x * x + a2 * x * x + a4 * x + a6) % p; b = (a1 * x + a3) % p
        disc = (b * b + 4 * rhs) % p                              # y^2 + b y - rhs = 0
        n += 1 if disc == 0 else (2 if kron(disc, p) == 1 else 0)
    return n

print("\nsplit primes p = P Pbar (Kronecker(-259/p) = +1): a_P = p + 1 - #E(F_P), for the two primes above p")
print("   p   r(P)  a_P(a1) a_Pbar(a1) | a_P(b1) a_Pbar(b1)   Hasse 2sqrt(p)   genus (-7/p)   a_Pbar / a_P")
for p in range(3, 400):
    if all(p % q for q in range(2, int(p ** 0.5) + 1)) and p not in (5, 7, 37) and kron(-259, p) == 1:
        rs = sorted(r for r in range(p) if (r * r - r + 65) % p == 0)
        ap = {nm: [p + 1 - count(co, p, r) for r in rs] for nm, co in curves.items()}
        ratio = "  0/0" if ap['a1'][0] == 0 else f"{ap['a1'][1] // ap['a1'][0]:+d}" if ap['a1'][1] % ap['a1'][0] == 0 else "  ?"
        print(f"  {p:3d}  {rs}  {ap['a1'][0]:+3d} {ap['a1'][1]:+3d}        | {ap['b1'][0]:+3d} {ap['b1'][1]:+3d}          {2 * p ** 0.5:.1f}"
              f"            {kron(-7, p):+d}            {ratio}")
