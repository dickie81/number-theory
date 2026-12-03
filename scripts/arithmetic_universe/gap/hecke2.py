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
w = complex(-0.5, np.sqrt(3) / 2); base = K.rstrip("p")
sD = 1j * np.sqrt({"i": 4, "w": 3, "2": 8, "7": 7, "11": 11, "19": 19, "43": 43, "67": 67}[base]); u = {"i": 1j, "w": -w}.get(base, -1)    # unit generator
th = {"2": 1j * np.sqrt(2), **{d: complex(0.5, np.sqrt(int(d)) / 2) for d in ("7", "11", "19", "43", "67")}}.get(base)   # O_K = Z[th]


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
      "   max |Im c| over |alpha|<=4:", f"{max(abs(C(a + b * (th if th is not None else (1j if base == 'i' else w))).imag) for a in range(-4, 5) for b in range(-4, 5) if 0 < abs(a + b * (th if th is not None else (1j if base == 'i' else w))) <= 4):.1e}")
if base == "i": primes = [1 + 1j, 2 + 1j, 2 - 1j, 3, 3 + 2j, 3 - 2j]
elif base == "w": primes = [1 - w, 2, 3 + w, 3 + w * w, 4 + w, 4 + w * w, 5]
elif base == "2": primes = [th, 1 + th, 1 - th, 3 + th, 3 - th, 5]                          # N = 2, 3, 3, 11, 11, 25
elif base == "7": primes = [th, np.conj(th), 3, 2 * th - 1, 1 + 2 * th, 3 - 2 * th]          # N = 2, 2, 9, 7, 11, 11
elif base == "11": primes = [2, th, np.conj(th), 1 + th, 2 - th, 2 * th - 1]                 # N = 4, 3, 3, 5, 5, 11
elif base == "19": primes = [2, th, np.conj(th), 1 + th, 2 - th, 2 + th, 3 - th]             # N = 4, 5, 5, 7, 7, 11, 11
else: primes = [2, 3, th, np.conj(th), 1 + th, 2 - th]                  # d = 43: N = 4, 9, 11, 11, 13, 13; d = 67: 4, 9, 17, 17, 19, 19
print("  prime       N   c(p)        setup diff   c(p)^2 - c(p^2)")
for p in primes:
    n = round(abs(p) ** 2); cp = C(p); h = cp ** 2 - C(p * p)
    print(f"  {p:.3g}".ljust(14), f"{n:3d}  {cp.real:+.6f}  {E(p):.1e}     {h.real:+.5f}{h.imag:+.5f}i   (diff {E(p * p):.0e})")
pairs = [(primes[0], primes[1]), (primes[1], primes[2]), (primes[0], primes[3]), (primes[1], primes[3])]
print("  multiplicativity c(ab) vs c(a)c(b):", ", ".join(f"{(C(a * b)).real:+.5f}/{(C(a) * C(b)).real:+.5f}" for a, b in pairs))
print(f"time {time.time() - t0:.0f}s")
