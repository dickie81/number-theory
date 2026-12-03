import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from hejhal import *
mus, sm = np.load("photon_scan.npy")
loc = [(mus[i], sm[i]) for i in range(1, len(mus) - 1) if sm[i] < sm[i - 1] and sm[i] < sm[i + 1]]
print("all local minima of smin in [0.3, 9] (sorted by depth):", [(round(m, 2), f"{s:.2e}") for m, s in sorted(loc, key=lambda r: r[1])[:8]])
S = Setup(8, 10, [0.42, 0.56])
low = [(mu, np.linalg.svd(photon_V(S, mu), compute_uv=False)[-1]) for mu in np.arange(0.02, 0.31, 0.01)]
print("min smin on [0.02, 0.30]:", f"{min(s for _, s in low):.2e}")
S3 = Setup(10, 12, [0.45, 0.60]); mu = 8.64120
U, s, Vh = np.linalg.svd(photon_V(S3, mu)); print("two smallest singular values at mu1:", f"{s[-1]:.1e} {s[-2]:.1e}")
# undo column scaling to get c_k, normalise c_(1,0) = 1
tk = None; kap = 2 * np.pi * S3.kn; diag = []
for Y in S3.Ys:
    KY, dKY = Kq(mu, kap * Y); diag += [np.abs(KY), np.abs(kap * Y * KY / mu), np.abs(kap * Y * dKY / mu)]
sc = np.max(diag, axis=0); d = Vh[-1].conj(); c = d / sc; idx = {k: i for i, k in enumerate(S3.H)}
def C(k):
    k = tuple(k)
    return c[idx[k]] if k in idx else c[idx[(-k[0], -k[1])]]
c = c / C((1, 0))
print("c(0,1)/c(1,0) =", np.round(C((0, 1)), 6), "  (sign under the z -> iz rotation)")
def gm(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
pairs = [((1, 1), (2, 1)), ((1, 1), (1, 2)), ((2, 1), (1, 2)), ((1, 1), (3, 0)), ((2, 1), (3, 0)), ((1, 1), (3, 2)), ((2, 1), (2, -1))]
print("Hecke multiplicativity |c(ab)| vs |c(a)||c(b)| for coprime a, b:")
for a, b in pairs:
    ab = gm(a, b)
    if ab[0] ** 2 + ab[1] ** 2 <= 100: print(f"   a={a} b={b} ab={ab}:  |c(ab)|={abs(C(ab)):.6f}   |c(a)c(b)|={abs(C(a) * C(b)):.6f}")
print("units: |c(k)| for k, ik, -k, -ik with k=(2,1):", [round(abs(C(k)), 6) for k in [(2, 1), (-1, 2), (-2, -1), (1, -2)]])
print("conjugate ideal: |c(2,1)| vs |c(2,-1)|:", round(abs(C((2, 1))), 6), round(abs(C((2, -1))), 6))
