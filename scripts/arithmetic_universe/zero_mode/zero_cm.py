# Massless photons (harmonic cusp 1-forms) on PSL(2, O_d)\H^3, d = 43, 67 (class number one, d = 3 mod 8), read as twisted
# base changes BC(g) (x) psi_K, psi_K the unitary CM character of conductor (sqrt-d) (finite part the Legendre symbol mod
# sqrt-d; th = (1 + sqrt-d)/2 = 1/2 there, and (2/d) = -1, so eps(x + y th) = -((2x + y) / d)). See zero43.py.
# The null space at mu = 0 may have dimension > 1: it is split into Hecke eigenforms by the action of T_pi (pi a split
# prime) on it, c_{T v}(alpha) = c_v(pi alpha) for alpha prime to pi (normalised coefficients), fitted by least squares.
# For each eigenform the predicted coefficients of g on Gamma_0(d^2):
#   split p = N(alpha):  a_g(p) = c(alpha) sqrt p eps(alpha);    inert p:  a_g(p)^2 = c(p) p eps(p) + 2p.
#   python3 zero_cm.py d R Y1 Y2
import sys, os, time; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "gap"))
import numpy as np
from bianchi import Setup, photon_V

d = int(sys.argv[1]); R, Y1, Y2 = map(float, sys.argv[2:5]); t0 = time.time()
th = complex(0.5, np.sqrt(d) / 2); sD = 1j * np.sqrt(d); nf = lambda x, y: x * x + x * y + (d + 1) // 4 * y * y
def leg(a, p): a %= p; return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)
def eps(x, y): return -leg(2 * x + y, d)
def isprime(n): return n > 1 and all(n % q for q in range(2, int(n ** 0.5) + 1))

S = Setup(str(d), R, [Y1, Y2]); V, sc = photon_V(S, 0.0); _, s, Vh = np.linalg.svd(V, full_matrices=False)
k = int((s < 1e-3).sum()); print(f"d={d} R={R} Ys={[Y1, Y2]}: {k} zero modes; s.v. {s[::-1][:k + 2]}  ({time.time() - t0:.0f}s)", flush=True)
B = (Vh[-k:].conj() / sc).T                                                   # columns: coefficient vectors of the null space
idx = {m: i for i, m in enumerate(S.ms)}
def row(alpha):
    kk = np.conj(2 * alpha / sD); m = tuple(int(round(v)) for v in S.L.E @ np.array([kk.real, kk.imag]))
    return B[idx[m]] if m in idx else np.full(B.shape[1], np.nan)
el = lambda x, y: x + y * th
small = [(x, y) for x in range(-6, 7) for y in range(-3, 4) if 0 < nf(x, y) <= 60 and (y > 0 or (y == 0 and x > 0))]


def split_generator(p): return next((x, y) for y in range(1, 6) for x in range(-30, 30) if nf(x, y) == p)


# Hecke operator T_pi on the null space (least squares over alpha prime to pi), then its eigenvectors
if k > 1:
    ps = [p for p in range(3, 200) if isprime(p) and leg(-d, p) == 1][:2]
    Ms = []
    for p in ps:
        x, y = split_generator(p); pi = el(x, y)
        A = np.array([row(el(a, b)) for a, b in small if nf(a, b) % p]); Bm = np.array([row(pi * el(a, b)) for a, b in small if nf(a, b) % p])
        M, res, *_ = np.linalg.lstsq(A, Bm, rcond=None); Ms.append(M)
        print(f"  T at the prime above {p}: residual {np.sqrt(res.sum()) if len(res) else 0:.1e}; eigenvalues (normalised) {np.round(np.linalg.eigvals(M), 6)}")
    w, U = np.linalg.eig(Ms[0] + 0.37 * Ms[1])                                 # generic combination: common eigenvectors
    forms = [B @ U[:, j] for j in range(k)]
else:
    forms = [B[:, 0]]

for j, f in enumerate(forms):
    c1 = f[idx[tuple(int(round(v)) for v in S.L.E @ np.array([(np.conj(2 / sD)).real, (np.conj(2 / sD)).imag]))]]
    C = lambda alpha: (row(alpha) @ (U[:, j] if k > 1 else np.ones(1))) / c1
    print(f"\n eigenform {j + 1}: max |Im c| (alpha small) {max(abs(C(el(a, b)).imag) for a, b in small):.1e};  "
          f"c(-1)/c(1) = {C(-1).real:+.4f} (odd: PGL-odd)")
    print("   p  type   c(alpha) sqrt N     c(p)^2 - c(p^2)   ->  a_g(p)   [from the conjugate]")
    for p in [q for q in range(2, 80) if isprime(q) and q != d]:
        if (leg(-d, p) if p != 2 else -1) == -1:
            if 2 * p / np.sqrt(d) > R / 2: continue
            v = C(p).real * p; h = (C(p) ** 2 - C(p * p)).real
            print(f"  {p:2d}  inert  {v:+12.6f}     {h:+.6f}            a_g(p)^2 = {v * eps(p, 0) + 2 * p:+.4f}")
        else:
            x, y = split_generator(p); a, ab = el(x, y), el(x + y, -y)
            v1, v2 = C(a).real * np.sqrt(p), C(ab).real * np.sqrt(p); h = (C(a) ** 2 - C(a * a)).real
            print(f"  {p:2d}  split  {v1:+12.6f}     {h:+.6f}            a_g(p) = {v1 * eps(x, y):+.4f}   [{v2 * eps(x + y, -y):+.4f}]")
print(f"time {time.time() - t0:.0f}s")
