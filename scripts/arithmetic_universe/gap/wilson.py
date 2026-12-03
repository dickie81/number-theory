# Wilson lines of a PGL-invariant (even) Picard photon mode between the cusp a/c and the cusp oo:
#   W(a/c) = int_0^oo w_y(a/c, y) dy  along the vertical geodesic over a/c.
# The part near a/c is moved to the cusp oo by gamma = [[x, y], [c, -a]] (x a + y c = -1), which maps the segment
# y in (0, y1] to the vertical line over x/c, from height 1/(|c|^2 y1) up to oo, with reversed orientation:
#   W(a/c) = I(a/c, y1) - I(x/c, 1/(|c|^2 y1)),   I(z, Y) = int_Y^oo w_y(z, y) dy  (Fourier expansion; fast decay).
# W must not depend on the split height y1 (a check of automorphy). Prediction: W(a/c) = 0 whenever some element of
# PGL(2, Z[i]) swaps a/c and oo, i.e. a^2 = -u mod c for a unit u (it reverses the geodesic); the rest are twisted
# central L-values L(1/2, f x chi), chi of order > 2 (quadratic twists keep root number -1).
#   python3 wilson.py [mu [R Y1 Y2]]      (default: the even Picard photon 9.20351 at R = 20, Ys = [0.24, 0.31])
import sys, os, time; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from bianchi import Setup, photon_V, Kq

mu = float(sys.argv[1]) if len(sys.argv) > 1 else 9.20351; t0 = time.time()
R, Y1, Y2 = map(float, sys.argv[2:5]) if len(sys.argv) > 4 else (20, 0.24, 0.31)
S = Setup("i", R, [Y1, Y2]); V, sc = photon_V(S, mu); _, s, Vh = np.linalg.svd(V, full_matrices=False)
c = Vh[-1].conj() / sc; c = c / c[S.ms.index((1, 0))]
print(f"mu={mu}: smin={s[-1]:.1e}; c(i)/c(1) = {c[S.ms.index((0, 1))].real:+.6f}  ({time.time() - t0:.0f}s)")
gl, gw = np.polynomial.legendre.leggauss(160)


def I(z, Y, span=7.0):
    y = Y + (gl + 1) * span / 2; w = gw * span / 2
    X = np.outer(y, S.kap); K, _ = Kq(mu, X.ravel()); K = K.reshape(X.shape)
    ph = np.exp(2j * np.pi * (S.kv[:, 0] * z.real + S.kv[:, 1] * z.imag))
    return complex(((1j * X * K / mu) @ (c * ph)) @ w)


def gdivmod(a, b):
    q = a / b; q = complex(round(q.real), round(q.imag)); return q, a - q * b


def egcd(a, b):                     # returns g, s, t with s a + t b = g
    if b == 0: return a, 1, 0
    q, r = gdivmod(a, b); g, s1, t1 = egcd(b, r); return g, t1, s1 - q * t1


units = [1, 1j, -1, -1j]
def W(a, cc, y1f=1.0):
    g, s_, t_ = egcd(a, cc); u = g                               # s a + t c = u (a unit when coprime)
    x, y = -s_ / u, -t_ / u                                      # x a + y c = -1
    y1 = y1f / abs(cc); y2 = 1 / (abs(cc) ** 2 * y1)
    return I(a / cc, y1) - I(x / cc, y2)


def residues(cc):
    N = round(abs(cc) ** 2); out = set()
    for m in range(-N, N + 1):
        for n in range(-N, N + 1):
            a = complex(m, n); _, r = gdivmod(a, cc)
            out.add((round(r.real), round(r.imag)))
    return [complex(*r) for r in sorted(out)]


def same(a, b, cc): return abs(gdivmod(a - b, cc)[1]) < 1e-9
def cls(a, reps, cc): return next(i for i, b in enumerate(reps) if any(same(a, u * b, cc) for u in units))


print("  W(0) =", f"{W(0, 1):.2e}", "  (forced zero: the central value; the S-check)")
worst_split, tally = 0.0, {"forced": [], "free": []}
for cc in [1 + 1j, 2, 2 + 1j, 3, 3 + 2j, 3 - 2j, 4 + 1j, 5, 4 + 3j, 5 + 2j, 6 + 1j]:
    reps, Ws = [], []
    for a in residues(cc):
        if a == 0 or abs(egcd(a, cc)[0]) != 1: continue
        if any(same(a, u * b, cc) for b in reps for u in units): continue                  # one per unit class
        reps.append(a)
    for a in reps:
        forced = any(same(a * a, -u, cc) for u in units)                                   # a/c <-> oo swapped in PGL
        w1, w2, w3 = W(a, cc, 1.0), W(a, cc, 0.85), W(a, cc, 1.15); Ws.append(w1.imag)
        drift = max(abs(w1 - w2), abs(w1 - w3)); worst_split = max(worst_split, drift)
        tally["forced" if forced else "free"].append(abs(w1))
        print(f"  c={cc:.0f} a={a:.0f}:  W/i = {w1.imag:+.6f}  (Re {w1.real:+.0e}; split drift {drift:.0e})   forced zero: {'yes' if forced else 'no'}")
    # characters of the class group G = (O/c)^*/units (cyclic in every case here): chi_j(g^k) = e(jk/n)
    n = len(reps)
    if n > 1:
        g = next((r for r in reps if len({cls(r ** k, reps, cc) for k in range(n)}) == n), None)
        if g is None: print("    (class group not cyclic; characters skipped)"); continue
        log = {cls(g ** k, reps, cc): k for k in range(n)}
        sums = [sum(np.exp(-2j * np.pi * j * log[i] / n) * Ws[i] for i in range(n)) for j in range(n)]
        print("    sum_a chi(a)-bar W(a/c)/i, chi of order n/gcd(j,n):",
              ", ".join(f"j={j}: {abs(s):.4f}" for j, s in enumerate(sums)))
print(f"forced zeros: max |W| = {max(tally['forced']):.1e} over {len(tally['forced'])};  unforced: min |W| = {min(tally['free']):.3f} over {len(tally['free'])};  split-height drift {worst_split:.1e}")
print(f"time {time.time() - t0:.0f}s")
