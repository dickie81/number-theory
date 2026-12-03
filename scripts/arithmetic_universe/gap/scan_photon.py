import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, time
from hejhal import *
S = Setup(8, 10, [0.42, 0.56]); t0 = time.time()
mus = np.arange(0.3, 9.0, 0.01); sm = []
for mu in mus: sm.append(np.linalg.svd(photon_V(S, mu), compute_uv=False)[-1])
sm = np.array(sm); np.save("photon_scan.npy", np.vstack([mus, sm])); print("coarse scan", round(time.time() - t0, 1), "s, median smin", np.median(sm), flush=True)
cands = [mus[i] for i in range(1, len(mus) - 1) if sm[i] < sm[i - 1] and sm[i] < sm[i + 1] and sm[i] < 0.3 * np.median(sm)]
print("candidates:", [round(c, 2) for c in cands], flush=True)
S2 = Setup(9, 11, [0.40, 0.53]); S3 = Setup(10, 12, [0.45, 0.60])
def refine(S, c):
    a, b = c - 0.012, c + 0.012; f = lambda m: np.linalg.svd(photon_V(S, m), compute_uv=False)[-1]
    gr = (np.sqrt(5) - 1) / 2
    x1, x2 = b - gr * (b - a), a + gr * (b - a); f1, f2 = f(x1), f(x2)
    for _ in range(22):
        if f1 < f2: b, x2, f2 = x2, x1, f1; x1 = b - gr * (b - a); f1 = f(x1)
        else: a, x1, f1 = x1, x2, f2; x2 = a + gr * (b - a); f2 = f(x2)
    m = (a + b) / 2; return m, f(m)
for c in cands:
    r2 = refine(S2, c); r3 = refine(S3, c)
    print(f"candidate {c:.2f}:  setup2 mu={r2[0]:.5f} smin={r2[1]:.1e}   setup3 mu={r3[0]:.5f} smin={r3[1]:.1e}", flush=True)
print("total", round(time.time() - t0, 1), "s")
