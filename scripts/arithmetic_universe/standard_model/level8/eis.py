"""Weight-one Eisenstein series of Gamma(8) (Hecke; Diamond-Shurman section 4.8).

For v = (c_v, d_v) in (Z/8)^2, v != 0,
    G_1^v(tau) = sum_{(c,d) = v mod 8} 1/(c tau + d)          (Hecke-regularised: |c tau+d|^{-2s}, s -> 0)
and we use the normalisation E^v = G_1^v / (-2 pi i / 8).  Derivation:
  c = 0 terms: zeta^{d_v}(1) = (pi/8) cot(pi d_v/8)                      (0 if d_v = 0);
  c != 0 terms, summed over d by  sum_m 1/(z+m) = pi cot(pi z)  and Hecke's limit for the constant
  sum_{c = c_v, c != 0} sgn(c) |c|^{-2s} -> 1 - 2 c_v/8 (0 < c_v < 8), 0 (c_v = 0).
Result, q_8 = exp(2 pi i tau/8), zeta = exp(2 pi i/8):
    E^v = c0(v) + sum_{n>=1} sigma^v(n) q_8^n,
    c0(v) = (1/2)(1 + zeta^d)/(1 - zeta^d) = (i/2) cot(pi d/8)   if c_v = 0  (d = d_v != 0),
          = 1/2 - c_v/8                                           if 0 < c_v < 8,
    sigma^v(n) = sum_{m | n, m > 0} ( [n/m = c_v] zeta^{d_v m} - [n/m = -c_v] zeta^{-d_v m} )  (mod 8),
equivalently the Lambert series
    E^v = c0 + sum_{c>0, c = c_v} zeta^d q8^c/(1 - zeta^d q8^c) - sum_{c>0, c = -c_v} zeta^-d q8^c/(1 - zeta^-d q8^c).

SL(2,Z) action, derived from the definition: (c' (g tau) + d') = ((c',d') g . (tau,1)) / (c tau + d) for
g = [[a,b],[c,d]], so
    E^v(g tau) = (c tau + d) E^{v g}(tau),     v g = (v1 a + v2 c, v1 b + v2 d)  (row vector),
i.e. E^v |_1 g = E^{v g}; and E^{-v} = -E^v (so E^v = 0 for the three v of order 2).  The E^v are
permuted with signs.  This file checks both numerically.

Exact data: 8 E^v has coefficients in Z[zeta], stored as integer 4-vectors in the basis 1, zeta, zeta^2, zeta^3
(zeta^4 = -1).
"""
import itertools
import random

import mpmath as mp
import numpy as np

N = 8

# ------------------------------------------------------------------ the 30 nonzero classes {v, -v}
NONZERO = [(c, d) for c in range(N) for d in range(N) if (c, d) != (0, 0)]


def neg(v):
    return ((-v[0]) % N, (-v[1]) % N)


def canon(v):
    """(w, s) with E^v = s E^w, w the lexicographically smaller of v, -v; (None, 0) if E^v = 0."""
    v = (v[0] % N, v[1] % N)
    w = neg(v)
    if v == w:
        return None, 0
    return (v, 1) if v < w else (w, -1)


VCLASSES = sorted({canon(v)[0] for v in NONZERO if canon(v)[0] is not None})
assert len(VCLASSES) == 30
VIDX = {v: i for i, v in enumerate(VCLASSES)}


def vact(v, g):
    """v g for a row vector v and g = (a,b,c,d) = [[a,b],[c,d]] mod 8."""
    a, b, c, d = g
    return ((v[0] * a + v[1] * c) % N, (v[0] * b + v[1] * d) % N)


# ------------------------------------------------------------------ exact coefficients (8 E^v in Z[zeta]^4)
def zpow(k):
    """zeta^k as an integer 4-vector."""
    k %= 8
    out = [0, 0, 0, 0]
    out[k % 4] = 1 if k < 4 else -1
    return out


_COT = {1: (1, 1), 2: (1, 0), 3: (-1, 1), 4: (0, 0), 5: (1, -1), 6: (-1, 0), 7: (-1, -1)}   # cot(pi d/8) = a + b sqrt2


def const8(v):
    """8 c0(v) as an integer 4-vector."""
    c, d = v
    if c % N == 0:
        a, b = _COT[d % N]
        # (i/2)(a + b sqrt2), sqrt2 = zeta - zeta^3, i = zeta^2:  (1/2)(b zeta + a zeta^2 + b zeta^3)
        return [0, 4 * b, 4 * a, 4 * b]
    return [4 - (c % N), 0, 0, 0]


def coeffs8(v, L):
    """Integer array (L, 4): q8-coefficients of 8 E^v for n = 0..L-1."""
    v = (v[0] % N, v[1] % N)
    out = np.zeros((L, 4), dtype=np.int64)
    out[0] = const8(v)
    c, d = v
    for n in range(1, L):
        acc = np.zeros(4, dtype=np.int64)
        for m in range(1, n + 1):
            if n % m:
                continue
            e = n // m
            if (e - c) % N == 0:
                acc += zpow(d * m)
            if (e + c) % N == 0:
                acc -= zpow(-d * m)
        out[n] = 8 * acc
    return out


# ------------------------------------------------------------------ numerics
def zeta8(k=1):
    return mp.expjpi(mp.mpf(k) / 4)


def z4_to_mpc(a, scale=1):
    """integer 4-vector in basis 1, zeta, zeta^2, zeta^3 -> mpc (divided by scale)."""
    z = zeta8(1)
    return (mp.mpf(int(a[0])) + int(a[1]) * z + int(a[2]) * mp.mpc(0, 1) + int(a[3]) * z ** 3) / scale


def E_lambert(v, tau, tol=None):
    """E^v(tau) by the Lambert series (mpmath)."""
    tau = mp.mpc(tau)
    v = (v[0] % N, v[1] % N)
    c, d = v
    if tol is None:
        tol = mp.mpf(10) ** (-mp.mp.dps - 3)
    if c == 0:
        if d == 0:
            raise ValueError('v = 0')
        zd = zeta8(d)
        val = (1 + zd) / (1 - zd) / 2
    else:
        val = mp.mpf(1) / 2 - mp.mpf(c) / 8
    q8 = mp.exp(2j * mp.pi * tau / 8)
    zp, zm = zeta8(d), zeta8(-d)
    k = 1
    while True:
        term = 0
        if (k - c) % N == 0:
            x = zp * q8 ** k
            term += x / (1 - x)
        if (k + c) % N == 0:
            x = zm * q8 ** k
            term -= x / (1 - x)
        val += term
        if k > 8 and abs(q8) ** k < tol:
            break
        k += 1
    return val


def E_series_eval(v, tau, L=600):
    """E^v(tau) by summing the exact divisor-sum coefficients (independent of E_lambert)."""
    co = coeffs8(v, L)
    q8 = mp.exp(2j * mp.pi * mp.mpc(tau) / 8)
    s = mp.mpc(0)
    p = mp.mpc(1)
    for n in range(L):
        s += z4_to_mpc(co[n]) * p
        p *= q8
    return s / 8


if __name__ == '__main__':
    import sys
    sys.path.insert(0, '.')

    mp.mp.dps = 40
    rnd = random.Random(8)
    lines = []

    def out(s):
        print(s)
        lines.append(s)
    out('E^v: weight-one Eisenstein series of Gamma(8), normalised E^v = G_1^v/(-2 pi i/8).  mp.dps = %d' % mp.mp.dps)
    # 1. exact coefficients vs Lambert series
    err = 0
    for v in NONZERO:
        tau = mp.mpc(rnd.uniform(-.5, .5), rnd.uniform(1.0, 1.6))
        a = E_lambert(v, tau)
        b = E_series_eval(v, tau, L=400)
        err = max(err, abs(a - b))
    out('[computed] divisor-sum coefficients vs Lambert series, all 63 v, random tau: max |diff| = %s' % mp.nstr(err, 3))
    # 2. E^-v = -E^v, E^v = 0 for order 2
    err = 0
    for v in NONZERO:
        tau = mp.mpc(rnd.uniform(-.5, .5), rnd.uniform(.8, 1.5))
        err = max(err, abs(E_lambert(v, tau) + E_lambert(neg(v), tau)))
    out('[computed] E^-v + E^v, all v: max = %s' % mp.nstr(err, 3))
    # 3. transformation law E^v(g tau) = (c tau + d) E^{v g}(tau) for S, T and random words (as integer matrices)
    def intmat(word):
        M = [[1, 0], [0, 1]]
        for ch in word:
            A = [[0, -1], [1, 0]] if ch == 'S' else [[1, 1], [0, 1]]
            M = [[M[0][0] * A[0][0] + M[0][1] * A[1][0], M[0][0] * A[0][1] + M[0][1] * A[1][1]],
                 [M[1][0] * A[0][0] + M[1][1] * A[1][0], M[1][0] * A[0][1] + M[1][1] * A[1][1]]]
        return M
    words = ['S', 'T', 'ST', 'TS', 'STS', 'TTS', 'STTTS'] + [''.join(rnd.choice('ST') for _ in range(rnd.randint(3, 9))) for _ in range(8)]
    worst = 0
    ntests = 0
    for w in words:
        M = intmat(w)
        (a, b), (c, d) = M
        gmod = (a % 8, b % 8, c % 8, d % 8)
        for trial in range(200):
            tau = mp.mpc(rnd.uniform(-.5, .5), rnd.uniform(.7, 1.6))
            gt = (a * tau + b) / (c * tau + d)
            if gt.imag > 0.12:
                break
        for v in NONZERO:
            lhs = E_lambert(v, gt)
            rhs = (c * tau + d) * E_lambert(vact(v, gmod), tau)
            worst = max(worst, abs(lhs - rhs) / max(1, abs(lhs)))
            ntests += 1
    out('[computed] E^v(g tau) = (c tau+d) E^{vg}(tau): %d tests (%d words incl. S, T; all 63 v), max rel err = %s'
        % (ntests, len(words), mp.nstr(worst, 3)))
    # 4. a wrong constant term would break S: show the size of the S-violation if c0 is replaced by 0
    open('eis_checks.txt', 'w').write('\n'.join(lines) + '\n')


def _negative_control():
    """The S-law has teeth: flip the sign of the Hecke constant 1/2 - c/8 (c != 0) and it fails."""
    mp.mp.dps = 30
    tau = mp.mpc(0.11, 1.03)
    worst = 0
    for v in [(1, 0), (3, 5), (2, 1)]:
        def Ebad(w, t):
            w = (w[0] % N, w[1] % N)
            val = E_lambert(w, t)
            if w[0] != 0:
                val -= 2 * (mp.mpf(1) / 2 - mp.mpf(w[0]) / 8)
            return val
        S = (0, N - 1, 1, 0)
        lhs = Ebad(v, -1 / tau)
        rhs = tau * Ebad(vact(v, S), tau)
        worst = max(worst, abs(lhs - rhs) / abs(lhs))
    return worst


if __name__ == '__main__':
    w = _negative_control()
    s = '[computed] negative control: with the constant term 1/2 - c/8 replaced by -(1/2 - c/8), E^v(-1/tau) = tau E^{vS}(tau) fails by %s (relative)' % mp.nstr(w, 3)
    print(s)
    with open('eis_checks.txt', 'a') as f:
        f.write(s + '\n')
