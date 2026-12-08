# Sato-Tate for light: the Hecke eigenvalues c(pi) of the six Picard photon modes, at the Gaussian primes of norm <= 200.
# Pre-registered in the README (commit 258bc14d): |c| <= 2; second moment 1 (semicircle), not 4/3 (uniform) or 2 (arcsine);
# Kolmogorov-Smirnov of |c| against the semicircle; no correlation between c(pi) and c(conj pi).
#   python3 sato_tate.py [Nmax]
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, time
from scipy import stats
from bianchi import Setup, photon_V

MODES = [8.64120, 9.20351, 9.85656, 11.42472, 11.77958, 12.21505]; Nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 200; t0 = time.time()
primes = []                                                                  # one generator per prime ideal, -pi/4 < arg <= pi/4
for a in range(1, int(Nmax ** 0.5) + 2):
    for b in range(-a, a + 1):
        n = a * a + b * b
        if n > Nmax or (b == -a): continue
        isprime = lambda m: m > 1 and all(m % q for q in range(2, int(m ** 0.5) + 1))
        if (b != 0 and isprime(n)) or (b == 0 and a % 4 == 3 and isprime(a)): primes.append(complex(a, b))
to_m = lambda al: (int(round((1j * np.conj(al)).real)), int(round((1j * np.conj(al)).imag)))      # k = i conj(alpha) on Z[i]
setups = [Setup("i", 20, [0.24, 0.31]), Setup("i", 22, [0.22, 0.28])]
print(f"{len(primes)} primes of norm <= {Nmax}; setups ready ({time.time() - t0:.0f}s)", flush=True)
rows = []
for mu in MODES:
    cs = []
    for S in setups:
        V, sc = photon_V(S, mu); _, s, Vh = np.linalg.svd(V, full_matrices=False); c = Vh[-1].conj() / sc
        d = {m: c[i] for i, m in enumerate(S.ms)}; one = d[to_m(1)]; cs.append(({p: (d[to_m(p)] / one) for p in primes}, s[-1], s[-2]))
    (cA, s1, s2), (cB, t1, t2) = cs; kept = [p for p in primes if abs(cA[p] - cB[p]) < 1e-3]
    print(f"mu = {mu}: smin {s1:.1e} / {t1:.1e} (next {s2:.2f} / {t2:.2f}); {len(kept)} of {len(primes)} primes agree to 1e-3; "
          f"max |Im c| {max(abs(cA[p].imag) for p in kept):.1e}; max |c| {max(abs(cA[p].real) for p in kept):.4f}  ({time.time() - t0:.0f}s)", flush=True)
    rows += [(mu, p, cA[p].real) for p in kept]
np.save("sato_tate.npy", np.array([(m, p.real, p.imag, c) for m, p, c in rows]))
c = np.array([r[2] for r in rows]); n = len(c)
print(f"\npooled sample: {n} eigenvalues")
print(f"1. Ramanujan: max |c| = {np.abs(c).max():.4f}  (bound 2)")
m2 = np.mean(c ** 2); se = np.std(c ** 2, ddof=1) / np.sqrt(n)
print(f"2. <c^2> = {m2:.3f} +- {se:.3f}:  {(m2 - 1) / se:+.1f} sigma from 1 (semicircle),  {(m2 - 4 / 3) / se:+.1f} from 4/3 (uniform),  {(m2 - 2) / se:+.1f} from 2 (arcsine);"
      f"   <c^4> = {np.mean(c ** 4):.3f} (semicircle 2),  <c> = {np.mean(c):+.3f} +- {np.std(c, ddof=1) / np.sqrt(n):.3f}")
F = lambda x: np.clip(x * np.sqrt(np.clip(4 - x * x, 0, None)) / (2 * np.pi) + 2 / np.pi * np.arcsin(np.clip(x / 2, 0, 1)), 0, 1)
ks = stats.kstest(np.abs(c), F); ku = stats.kstest(np.abs(c), lambda x: np.clip(x / 2, 0, 1)); ka = stats.kstest(np.abs(c), lambda x: 2 / np.pi * np.arcsin(np.clip(x / 2, 0, 1)))
print(f"3. Kolmogorov-Smirnov of |c|: semicircle D = {ks.statistic:.3f}, p = {ks.pvalue:.3f};   uniform p = {ku.pvalue:.3f};   arcsine p = {ka.pvalue:.1e}")
d = {(m, p): v for m, p, v in rows}; pairs = [(v, d[(m, np.conj(p))]) for (m, p), v in d.items() if p.imag > 0 and (m, np.conj(p)) in d]
x, y = np.array(pairs).T; r = np.corrcoef(x, y)[0, 1]
print(f"4. split primes: {len(pairs)} pairs (pi, conj pi); correlation of c(pi) with c(conj pi) = {r:+.3f} +- {1 / np.sqrt(len(pairs)):.3f}")
print(f"time {time.time() - t0:.0f}s")
