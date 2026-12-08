# Hypercharge and Fermat's cubic (Lohitsiri-Tong), and the spin-1/2 cusp channels of the two rotating universes.
# The Lean theorem is lib/core/HyperchargeFermat.lean on the branch hypercharge-fermat; this script is the numerical side.
#   python3 hypercharge.py search     every integer solution of the three gauge anomaly equations in a box, N = 1..5 colours
#   python3 hypercharge.py curve      the Hecke characters of Z[w] and Z[i] against point counts on Fermat's two curves
#   python3 hypercharge.py lvalues    central values and the first zeros of the two L-functions
import sys
from fractions import Fraction as Fr
import mpmath as mp


def icbrt(n):
    s = -1 if n < 0 else 1; n = abs(n); r = round(n ** (1 / 3))
    for c in (r - 1, r, r + 1):
        if c ** 3 == n: return s * c
    return None


def search(B=60):
    """Charges (q, u, d, l, e) in Z^5, |q|, |u| <= B, with 2q + u + d = 0, Nq + l = 0 and the cubic anomaly zero."""
    for N in range(1, 6):
        fam = {"trivial": 0, "standard": 0, "swapped": 0, "other": 0}; bad_grav = 0
        for q in range(-B, B + 1):
            for u in range(-B, B + 1):
                d = -2 * q - u; l = -N * q
                e3 = -(2 * N * q ** 3 + N * u ** 3 + N * d ** 3 + 2 * l ** 3); e = icbrt(e3)
                if e is None: continue
                x, y = (N + 1) * q + u, (N - 1) * q - u; assert x ** 3 + y ** 3 == e ** 3
                grav = 2 * N * q + N * u + N * d + 2 * l + e; bad_grav += grav != 0
                if q == 0 and e == 0: fam["trivial"] += 1
                elif u == -(N + 1) * q and e == 2 * N * q: fam["standard"] += 1
                elif u == (N - 1) * q and e == 2 * N * q: fam["swapped"] += 1
                else: fam["other"] += 1
        print(f"N = {N}: {sum(fam.values())} solutions with |q|, |u| <= {B}: {fam}; gravitational anomaly nonzero in {bad_grav}")
    s2 = mp.sqrt(2); mp.mp.dps = 40
    print("irrational charges: (18 + 17 sqrt2)^3 + (18 - 17 sqrt2)^3 - 42^3 =", mp.nstr((18 + 17 * s2) ** 3 + (18 - 17 * s2) ** 3 - 42 ** 3, 5),
          "; gravitational anomaly of (6, -6 + 17 sqrt2, -6 - 17 sqrt2, -18, 42) = 42 - 36 = 6")
    q = Fr(1, 6); print("N = 3, q = 1/6: (u, d, l, e) =", (-4 * q, 2 * q, -3 * q, 6 * q))
    print("the three rational points of x^3 + y^3 = e^3 and their charges: [1 : -1 : 0] trivial; [0 : 1 : 1] standard; [1 : 0 : 1] swapped")


def primes(n):
    s = bytearray([1]) * (n + 1); s[:2] = b"\0\0"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def coeffs(field, M):
    """a_n = sum of the primary generators of the ideals of norm n (Hecke character of infinity type 1):
    Z[w]: alpha = a + b w with a = 1, b = 0 mod 3 (conductor 3);  Z[i]: alpha = a + b i, a odd, b even, a + b = 1 mod 4
    (conductor (1 + i)^3). The sum is real, so only Re(alpha) is added."""
    a = [Fr(0)] * (M + 1); R = int(M ** 0.5 * 1.2) + 3
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            if field == "w":
                if x % 3 != 1 or y % 3 != 0: continue
                n = x * x - x * y + y * y; re = Fr(2 * x - y, 2)
            else:
                if x % 2 != 1 or y % 2 != 0 or (x + y) % 4 != 1: continue
                n = x * x + y * y; re = Fr(x)
            if 0 < n <= M: a[n] += re
    assert all(v.denominator == 1 for v in a); return [int(v) for v in a]


def count_fermat(p):                      # projective points of x^3 + y^3 = z^3 over F_p
    cubes = {}
    for x in range(p): cubes[pow(x, 3, p)] = cubes.get(pow(x, 3, p), 0) + 1
    aff = sum(cubes.get(c, 0) * cubes.get((1 - c) % p, 0) for c in range(p))          # z = 1
    inf = cubes.get(p - 1, 0)                                                          # z = 0: (x/y)^3 = -1
    return aff + inf


def count_lemniscate(p):                  # projective points of y^2 = x^3 - x over F_p
    sq = {}
    for y in range(p): sq[y * y % p] = sq.get(y * y % p, 0) + 1
    return 1 + sum(sq.get((x ** 3 - x) % p, 0) for x in range(p))


def curve(P=1000):
    for field, name, cnt, bad, level in (("w", "x^3 + y^3 = z^3", count_fermat, 3, 27), ("i", "y^2 = x^3 - x", count_lemniscate, 2, 32)):
        a = coeffs(field, P); ps = [p for p in primes(P) if p != bad]; ok = sum(a[p] == p + 1 - cnt(p) for p in ps)
        print(f"{name} (conductor {level}), CM by Z[{field}]: a_p from the Hecke character = p + 1 - #E(F_p) at {ok} of {len(ps)} primes p < {P}")
        print("   a_p:", " ".join(f"{p}:{a[p]}" for p in ps[:14]))


def Lambda(a, N, s, eps=1):
    """Completed L-function of a weight-2 form of level N: (sqrt N / 2 pi)^s Gamma(s) L(s), by the incomplete-gamma series."""
    c = 2 * mp.pi / mp.sqrt(N); tot = mp.mpc(0)
    for n in range(1, len(a)):
        if a[n]: tot += a[n] * ((c * n) ** (-s) * mp.gammainc(s, c * n) + eps * (c * n) ** (s - 2) * mp.gammainc(2 - s, c * n))
    return tot


def lvalues():
    mp.mp.dps = 30
    for field, name, N in (("w", "x^3 + y^3 = z^3", 27), ("i", "y^2 = x^3 - x", 32)):
        a = coeffs(field, 700); L1 = Lambda(a, N, mp.mpf(1)) * 2 * mp.pi / mp.sqrt(N)
        closed = mp.gamma(mp.mpf(1) / 3) ** 3 / (6 * mp.pi * mp.sqrt(3)) if field == "w" else mp.gamma(mp.mpf(1) / 4) ** 2 / (8 * mp.sqrt(2 * mp.pi))
        Z = lambda t: mp.re(Lambda(a, N, mp.mpc(1, t)))                                   # real on the critical line (eps = +1)
        ts = [mp.mpf(k) / 10 for k in range(1, 201)]; vals = [Z(t) for t in ts]; zeros = []
        for (t0, v0), (t1, v1) in zip(zip(ts, vals), zip(ts[1:], vals[1:])):
            if v0 * v1 < 0: zeros.append(mp.findroot(Z, (t0, t1), solver="anderson"))
        print(f"{name} (conductor {N}): L(E, 1) = {mp.nstr(mp.re(L1), 15)}; closed form {mp.nstr(closed, 15)}; root number +1")
        print("   zeros 1 + i t, t =", " ".join(mp.nstr(z, 8) for z in zeros[:8]))


if __name__ == "__main__":
    {"search": search, "curve": curve, "lvalues": lvalues}[sys.argv[1] if len(sys.argv) > 1 else "search"]()
