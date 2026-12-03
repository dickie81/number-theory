# The massless photon of the PSL(2, O_43) universe: the harmonic cusp 1-form found at mu = 0 by bianchi.py (one solution;
# odd under z -> -z, so absent from the PGL universe). Hypothesis: it is a twisted base change BC(g) (x) psi_K, psi_K the
# unitary CM character of K = Q(sqrt-43) of conductor (sqrt-43) (finite part: the Legendre symbol eps of O/sqrt-43 = F_43,
# odd, as it must be on the unit -1), g a weight-2 newform on Gamma_0(43^2) with trivial character. Then, for alpha = x + y th
# (th = (1 + sqrt-43)/2 = 1/2 mod sqrt-43, so eps(alpha) = (2/43)(2x + y / 43) = -((2x + y) / 43)):
#   split p = N(alpha):  a_g(p) = c(alpha) sqrt(p) eps(alpha)   (the same from alpha and from its conjugate: a check)
#   inert p:             a_g(p)^2 = c(p) p eps(p) + 2p          (c normalised so that c(p)^2 - c(p^2) = 1)
# Result: g = LMFDB 1849.2.a.g (coefficient field Q(sqrt 6), inner twist by chi_{-43}); the a_p below were checked against
# LMFDB's mf_hecke_nf record for that form (basis 1, beta = sqrt 6), printed here as (x, y) = x + y beta. Inert a_p are fixed
# only up to sign by the zero mode, as they must be: g and its conjugate (= g x chi_{-43}) have the same base change.
#   python3 zero43.py
import sys, os, time; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "gap"))
import numpy as np
from bianchi import Setup, photon_V

th = complex(0.5, np.sqrt(43) / 2); sD = 1j * np.sqrt(43); t0 = time.time()
LMFDB = {2: (0, 1), 3: (0, -1), 5: (0, -1), 7: (0, 1), 11: (-1, 0), 13: (-3, 0), 17: (-7, 0), 19: (0, 2), 23: (1, 0), 29: (0, -1),
         31: (-3, 0), 37: (0, -2), 41: (-5, 0), 47: (-10, 0), 53: (-1, 0), 59: (-10, 0)}          # 1849.2.a.g, a_p = x + y sqrt 6
def leg(a, p=43): a %= p; return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)
def eps(x, y): return -leg(2 * x + y)


def solve(R, Ys):
    S = Setup("43", R, Ys); V, sc = photon_V(S, 0.0); _, s, Vh = np.linalg.svd(V, full_matrices=False); c = Vh[-1].conj() / sc
    d = {m: c[i] for i, m in enumerate(S.ms)}
    def C(alpha):
        k = np.conj(2 * alpha / sD); m = tuple(int(round(v)) for v in S.L.E @ np.array([k.real, k.imag])); return d.get(m, np.nan)
    one = C(1); print(f"R={R} Ys={Ys}: smin={s[-1]:.1e} next={s[-2]:.2f}  ({time.time() - t0:.0f}s)", flush=True)
    return lambda a: (C(a) / one).real


cA, cB = solve(13, [0.17, 0.22]), solve(14, [0.16, 0.20]); tally = []
print("\n   p  type    alpha (x, y)     c(alpha)*sqrt N   setup diff   ->  a_g(p)  [check: from the conjugate]")
for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 53, 59]:
    if p == 43: continue
    sp = leg(-43, p) if p != 2 else -1                                           # 2 is inert (-43 = 5 mod 8)
    if sp == -1:
        if p * p / 43 * 4 > 13 ** 2: continue                                     # |k| = 2p / sqrt43 must be within R
        v = cA(p) * p; aa = v * eps(p, 0) + 2 * p
        x, y = LMFDB[p]; ok = x == 0 and abs(6 * y * y - aa) < 1e-2; tally.append(ok)
        print(f"  {p:2d}  inert   ({p}, 0)          {v:+.6f}       {abs(cA(p) - cB(p)) * p:.0e}       a_g(p)^2 = {aa:+.4f}     LMFDB {y:+d} sqrt6: {'match' if ok else 'MISMATCH'}")
    else:
        x, y = next((x, y) for y in range(1, 4) for x in range(-8, 9) if x * x + x * y + 11 * y * y == p)
        a, ab = x + y * th, (x + y) - y * th                                       # alpha and its conjugate
        xb, yb = x + y, -y
        g1 = cA(a) * np.sqrt(p) * eps(x, y); g2 = cA(ab) * np.sqrt(p) * eps(xb, yb)
        lx, ly = LMFDB[p]; ok = ly == 0 and abs(g1 - lx) < 1e-3 and abs(g2 - lx) < 1e-3; tally.append(ok)
        print(f"  {p:2d}  split   ({x}, {y}), ({xb}, {yb})   {cA(a) * np.sqrt(p):+.6f}       {abs(cA(a) - cB(a)) * np.sqrt(p):.0e}       a_g(p) = {g1:+.4f}   [{g2:+.4f}]   LMFDB {lx:+d}: {'match' if ok else 'MISMATCH'}")
print(f"{sum(tally)} of {len(tally)} primes match LMFDB 1849.2.a.g;  time {time.time() - t0:.0f}s")
