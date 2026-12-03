# Hecke tests for a Hejhal solution on PSL(2, O_K)\H^3 (K = Q(i) or Q(sqrt-3)), photon or scalar.
#   python3 hecke2.py K field mu R1 Ya Yb R2 Yc Yd
# Fourier index k (dual lattice, real pairing) <-> alpha in O_K by conj(k) = 2 alpha / sqrt(D)   (D = -4 or -3), so that
# c(alpha) is indexed by integral elements. Nothing about units is imposed by the solver, so the unit tests are genuine:
#   PSL rotation (alpha -> u^2 alpha) must fix c;  the extra isometry (alpha -> u alpha) gives a sign (even/odd form).
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, time
from bianchi import Setup, FIELD

K, field, mu = sys.argv[1], sys.argv[2], float(sys.argv[3])
R1, Ya, Yb, R2, Yc, Yd = map(float, sys.argv[4:10])
w = complex(-0.5, np.sqrt(3) / 2); sD = 2j if K == "i" else 1j * np.sqrt(3); u = 1j if K == "i" else -w  # unit generator


def solve(S):
    V, sc = FIELD[field](S, mu); _, s, Vh = np.linalg.svd(V, full_matrices=False); c = Vh[-1].conj() / sc
    return {m: c[i] for i, m in enumerate(S.ms)}, s[-1], s[-2]


def to_m(S, alpha):
    k = np.conj(2 * alpha / sD); v = np.array([k.real, k.imag]); return tuple(int(round(x)) for x in S.L.E @ v)


t0 = time.time(); out = []
for R, Ys in [(R1, [Ya, Yb]), (R2, [Yc, Yd])]:
    S = Setup(K, R, Ys); d, s1, s2 = solve(S); one = d[to_m(S, 1)]; out.append((S, {m: v / one for m, v in d.items()}))
    print(f"{field} K={K} mu={mu} R={R} Ys={Ys}: smin={s1:.1e} next={s2:.2f}  ({time.time() - t0:.0f}s)", flush=True)
(S1, c1), (S2, c2) = out


def C(alpha, which=2):
    S, c = (S2, c2) if which == 2 else (S1, c1); m = to_m(S, alpha); return c.get(m, np.nan)


def E(alpha): return abs(C(alpha, 1) - C(alpha, 2))


print("  PSL rotation  c(u^2)/c(1) =", np.round(C(u * u), 6), "   extra isometry c(u)/c(1) =", np.round(C(u), 6),
      "   max |Im c| over |alpha|<=4:", f"{max(abs(C(complex(a, b) if K == 'i' else a + b * w).imag) for a in range(-4, 5) for b in range(-4, 5) if 0 < abs(complex(a, b) if K == 'i' else a + b * w) <= 4):.1e}")
if K == "i": primes = [1 + 1j, 2 + 1j, 2 - 1j, 3, 3 + 2j, 3 - 2j]
else: primes = [1 - w, 2, 3 + w, 3 + w * w, 4 + w, 4 + w * w, 5]
print("  prime       N   c(p)        setup diff   c(p)^2 - c(p^2)")
for p in primes:
    n = round(abs(p) ** 2); cp = C(p); h = cp ** 2 - C(p * p)
    print(f"  {p:.3g}".ljust(14), f"{n:3d}  {cp.real:+.6f}  {E(p):.1e}     {h.real:+.5f}{h.imag:+.5f}i   (diff {E(p * p):.0e})")
pairs = [(primes[0], primes[1]), (primes[1], primes[2]), (primes[0], primes[3]), (primes[1], primes[3])]
print("  multiplicativity c(ab) vs c(a)c(b):", ", ".join(f"{(C(a * b)).real:+.5f}/{(C(a) * C(b)).real:+.5f}" for a, b in pairs))
print(f"time {time.time() - t0:.0f}s")
