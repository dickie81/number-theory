# The cusp channel of the generation triplets of the ninth universe. Over K = Q(sqrt-7), O = Z[w], w^2 = w - 2, the
# twists i^chi x 3 and i^chi x 3' of S4' = SL(2, O/p^2) each have one cusp channel, and both scatter through the Hecke
# character psi((a)) = eps(a) a / |a| of conductor p^2 = (w^2), with eps(a) = +-1 the class of a in (O/p^2)^x = (Z/4)^x
# (w -> 2, so x + y w -> x + 2y mod 4); a weak-wall reviewer found this and identified its theta series with the CM
# newform 28.2.d.a (weight 2, level 28 = 7 * 4, character (28/.), CM by -7). This script builds the theta series
#   f = sum over ideals (a) prime to p of eps(a) a q^N(a)
# from scratch, checks its level and character on the Fricke involution, reads the root number off it, and finds the
# zeros of L(f, s) on the line Re s = 1 (centre of weight 2). The channel rings at those zeros (with decay rate 3/2 if
# they lie on the line, which is GRH for psi). L(f, s) is not self-dual: its zeros at heights t and -t differ. The other
# helicity, whose rotation phase is conjugate, and the mirror universe, twisted through pbar^2 (w -> 3), hear L(fbar, s),
# whose zeros are the negatives.
#   python3 generation_channel.py [T]
import sys
import math
import mpmath as mp

mp.mp.dps = 25
T = float(sys.argv[1]) if len(sys.argv) > 1 else 20.0
N_LEVEL = 28
W = mp.mpc(mp.mpf(1) / 2, mp.sqrt(7) / 2)  # w = (1 + sqrt-7)/2, w^2 = w - 2


def coefficients(nmax):
    a = [mp.mpc(0)] * (nmax + 1)
    r = int(math.isqrt(4 * nmax)) + 3
    seen = set()
    for x in range(-r, r + 1):
        for y in range(-r, r + 1):
            n = x * x + x * y + 2 * y * y
            if n == 0 or n > nmax or x % 2 == 0:      # x + y w is a unit mod p iff x is odd
                continue
            key = (x, y) if (x, y) > (-x, -y) else (-x, -y)   # the ideal (a) = (-a): count it once
            if key in seen:
                continue
            seen.add(key)
            eps = 1 if (x + 2 * y) % 4 == 1 else -1
            a[n] += eps * (x + y * W)
    return a


def f_at(a, y):  # f(iy)
    return mp.fsum(a[n] * mp.exp(-2 * mp.pi * n * y) for n in range(1, len(a)))


def fbar_at(a, y):
    return mp.fsum(mp.conj(a[n]) * mp.exp(-2 * mp.pi * n * y) for n in range(1, len(a)))


def Lambda(a, s, w_eff, c=1, nterms=90):
    """Lambda(f, s) = N^{s/2} (2 pi)^{-s} Gamma(s) L(f, s), splitting the Mellin integral at y = c/sqrt(N); every
    c > 0 gives the same value, so a second c is an independent check."""
    x1, x2 = 2 * mp.pi * c / mp.sqrt(N_LEVEL), 2 * mp.pi / (c * mp.sqrt(N_LEVEL))
    rng = [n for n in range(1, min(len(a), nterms + 1)) if a[n] != 0]
    tot1 = mp.fsum(a[n] * (2 * mp.pi * n) ** (-s) * mp.gammainc(s, x1 * n) for n in rng)
    tot2 = mp.fsum(mp.conj(a[n]) * (2 * mp.pi * n) ** (-(2 - s)) * mp.gammainc(2 - s, x2 * n) for n in rng)
    return mp.sqrt(N_LEVEL) ** s * tot1 + w_eff * mp.sqrt(N_LEVEL) ** (2 - s) * tot2


if __name__ == '__main__':
    a = coefficients(400)
    # multiplicativity and the character: a_p for split p, a_{p^2} = a_p^2 - chi(p) p a_1 for p prime to 28
    chi28 = lambda n: mp.mpf(1) if (n % 28) in (1, 3, 9, 19, 25, 27) else (mp.mpf(-1) if math.gcd(n, 28) == 1 else 0)
    for p in (3, 5, 11, 23, 29, 37, 43, 53):
        if p * p <= 400:
            assert abs(a[p * p] - (a[p] ** 2 - chi28(p) * p)) < 1e-20, p
    for m, n in ((3, 5), (3, 11), (5, 11), (11, 23)):
        assert abs(a[m * n] - a[m] * a[n]) < 1e-20, (m, n)
    print("a_n for n <= 30 (nonzero):", [(n, mp.nstr(a[n], 6)) for n in range(1, 31) if a[n] != 0])
    # the Fricke involution: f(i/(N y)) = w_eff N y^2 fbar(iy), the same unimodular constant for every y
    ws = []
    for y in (0.15, 0.19, 0.23, 0.3):
        ws.append(f_at(a, 1 / (N_LEVEL * y)) / (N_LEVEL * y * y * fbar_at(a, y)))
    w_eff = ws[0]
    assert all(abs(w - w_eff) < 1e-15 for w in ws), ws
    print(f"Fricke constant w = {mp.nstr(w_eff, 12)}, |w| = {mp.nstr(abs(w_eff), 15)}: level 28 and character confirmed")
    # zeros on Re s = 1: Lambda(1 + it) / sqrt(w) is real
    root = mp.sqrt(w_eff)
    Z = lambda t: Lambda(a, mp.mpc(1, t), w_eff) / root
    for t in (0.7, 3.3, 9.1):
        z = Z(t)
        assert abs(z.imag) < 1e-12 * max(1, abs(z)), (t, z)
    print(f"L(f, 1) = {mp.nstr(Lambda(a, mp.mpf(1), w_eff) / (mp.sqrt(N_LEVEL) / (2 * mp.pi)), 12)}")
    zeros = []
    grid = [(-T + k * 0.1) for k in range(int(2 * T / 0.1) + 1)]
    prev = None
    for t in grid:
        v = Z(t).real
        if prev is not None and prev[1] * v < 0:
            zeros.append(mp.findroot(lambda u: Z(u).real, (prev[0], t), solver='bisect'))
        prev = (t, v)
    # an independent check at each zero: the split at c = 1.37 (nterms 140) must also vanish there
    for z in zeros:
        v = abs(Lambda(a, mp.mpc(1, z), w_eff, c=mp.mpf('1.37'), nterms=140))
        assert v < 1e-12, (z, v)
    print(f"{len(zeros)} zeros, each confirmed with a second split of the Mellin integral")
    pos = [mp.nstr(z, 10) for z in zeros if z > 0]
    neg = [mp.nstr(-z, 10) for z in sorted((z for z in zeros if z < 0), reverse=True)]
    print(f"zeros 1 + i t of L(f, s) with 0 < t < {T}: {pos}")
    print(f"zeros 1 - i t (t > 0), i.e. the zeros of L(fbar, s) at 1 + i t, heard by the other helicity and the mirror: {neg}")
