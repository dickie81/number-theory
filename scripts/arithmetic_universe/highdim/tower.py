# The ball tower inside the pure-zeta universes PO(II_{n,1})\H^n, n = 1 mod 8.
# With A(k) = 2 pi^(k/2) / Gamma(k/2) the area of the unit sphere S^(k-1) and V(n) = A(n)/n the volume of the unit ball:
#   (1) vol = zeta((n+1)/2) * zeta(2) zeta(4) ... zeta(n-1) / (A(2) A(3) ... A(n))          zeta values over sphere areas
#   (2) vol = mass(n-1) * zf / A(n),   zf = zeta((n+1)/2) zeta(n-1) / zeta((n-1)/2)          mass = sum over cusps of 1/|O(L)|
#   (3) cusp share = A(n) / ((n-1) 2^((n-1)/2) zf)                                            horoballs at every primitive
#       isotropic e, {|v.e| < sqrt(-v.v / 2)}: pairwise disjoint, tangent when e.e' = -1; in the half-space of a cusp, y > sqrt 2
# Both sides of (1) and (2) are computed independently: the left from Bernoulli numbers (Prasad's formula, as in ii_n1.py).
#   python3 tower.py [n ...]      default 9 17 25 33 41 209 217 225
import sys
from fractions import Fraction as Fr
import mpmath as mp
from sympy import bernoulli
mp.mp.dps = 60

B = lambda k: abs(Fr(int(bernoulli(k).p), int(bernoulli(k).q)))
A = lambda k: 2 * mp.pi ** (mp.mpf(k) / 2) / mp.gamma(mp.mpf(k) / 2)
V = lambda k: A(k) / k
fr = lambda q: mp.mpf(q.numerator) / mp.mpf(q.denominator)


def vol(n):
    m = (n + 1) // 2; q = Fr(1, 2 ** (m - 1))
    for i in range(1, m): q *= B(2 * i) / (4 * i)
    return mp.zeta(m) * fr(q)


def mass(N):
    q = B(N // 2) / N
    for i in range(1, N // 2): q *= B(2 * i) / (4 * i)
    return fr(q)


if __name__ == "__main__":
    ns = [int(a) for a in sys.argv[1:]] or [9, 17, 25, 33, 41, 209, 217, 225]
    print("  n   log10 vol   (1) rel.err  (2) rel.err   A(n) = |S^(n-1)|   vol/mass      cusp share")
    for n in ns:
        assert n % 8 == 1; m = (n + 1) // 2; v = vol(n)
        f1 = mp.zeta(m) * mp.fprod(mp.zeta(2 * i) for i in range(1, m)) / mp.fprod(A(k) for k in range(2, n + 1))
        zf = mp.zeta(m) * mp.zeta(n - 1) / mp.zeta((n - 1) // 2); M = mass(n - 1); f2 = M * zf / A(n)
        share = (M / ((n - 1) * mp.mpf(2) ** ((n - 1) / 2))) / v
        assert abs(share - A(n) / ((n - 1) * mp.mpf(2) ** (mp.mpf(n - 1) / 2) * zf)) < mp.mpf(10) ** -45 * share
        print(f"{n:>4} {mp.nstr(mp.log10(v), 8):>11} {mp.nstr(abs(f1 / v - 1), 2):>12} {mp.nstr(abs(f2 / v - 1), 2):>12} "
              f"{mp.nstr(A(n), 6):>18} {mp.nstr(v / M, 6):>12} {mp.nstr(share, 4):>14}")
    print("\nthe tower: ball volume largest at n =", max(range(1, 60), key=V), "; sphere area largest at n =", max(range(1, 60), key=A),
          "; A(n) < 1 first at n =", next(k for k in range(8, 400) if A(k) < 1),
          "; product A(2)...A(n) largest at n =", max(range(2, 60), key=lambda n: mp.fprod(A(k) for k in range(2, n + 1))))
    print("sphere of radius 2 sqrt(pi): area < 1 first at n =", next(k for k in range(100, 400) if A(k) * (4 * mp.pi) ** (mp.mpf(k - 1) / 2) < 1),
          "; unit ball: log10 V(216), V(217), V(218) =", ", ".join(mp.nstr(mp.log10(V(k)), 6) for k in (216, 217, 218)))
