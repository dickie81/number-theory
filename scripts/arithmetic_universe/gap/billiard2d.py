# The quantum billiard of gravity in 3 + 1 dimensions: odd Maass cusp forms of SL(2, Z) on H^2 (Dirichlet on the walls of
# PGL(2, Z)'s triangle), by Hejhal's method.  f(x + iy) = sum_n c_n sqrt(y) K_ir(2 pi n y) sin(2 pi n x),
# -Laplacian = 1/4 + r^2. Sample points on a horocycle at height Y are pulled back into the modular domain.
#   python3 billiard2d.py [lo hi step]      scan of the smallest singular value, dips refined in two setups
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from billiard import Kode


def pullback(x, y):
    """Into |x| <= 1/2, |z| >= 1 by translations and z -> -1/z; returns (x, y, sign), sign = +1 (the group preserves f)."""
    for _ in range(200):
        x -= np.round(x)
        if x * x + y * y >= 1 - 1e-13: return x, y
        d = x * x + y * y; x, y = -x / d, y / d
    raise RuntimeError


class Setup:
    def __init__(self, M, Ys):
        self.M = M; self.n = np.arange(1, M + 1); Q = 2 * M + 4; self.xs = (np.arange(Q) + 0.5) / (2 * Q); self.Ys = Ys
        self.pts = [np.array([pullback(x, Y) for x in self.xs]) for Y in Ys]
        self.P = [np.sin(2 * np.pi * np.outer(self.n, self.xs)) * 2 / Q for _ in Ys]            # projection onto sin(2 pi n x)

    def V(self, r):
        rows, diag = [], []
        for Y, pts, P in zip(self.Ys, self.pts, self.P):
            X = 2 * np.pi * np.outer(pts[:, 1], self.n); K, _ = Kode(r, X.ravel())
            F = np.sqrt(pts[:, 1])[:, None] * K.reshape(X.shape) * np.sin(2 * np.pi * np.outer(pts[:, 0], self.n))
            KY, _ = Kode(r, 2 * np.pi * self.n * Y); D = np.sqrt(Y) * KY
            rows.append(np.diag(D) - P @ F); diag.append(np.abs(D))
        return np.vstack(rows) / np.max(diag, axis=0)                 # one scale per unknown, common to both heights

    def smin(self, r): return np.linalg.svd(self.V(r), compute_uv=False)[-1]


def refine(S, c, h, it=40):
    a, b = c - h, c + h; gr = (np.sqrt(5) - 1) / 2; x1, x2 = b - gr * (b - a), a + gr * (b - a); f1, f2 = S.smin(x1), S.smin(x2)
    for _ in range(it):
        if f1 < f2: b, x2, f2 = x2, x1, f1; x1 = b - gr * (b - a); f1 = S.smin(x1)
        else: a, x1, f1 = x1, x2, f2; x2 = a + gr * (b - a); f2 = S.smin(x2)
    return (a + b) / 2


if __name__ == "__main__":
    lo, hi, st = (float(v) for v in sys.argv[1:4]) if len(sys.argv) > 3 else (8.0, 21.0, 0.02)
    A = Setup(14, [0.50, 0.62]); B = Setup(16, [0.46, 0.58]); rs = np.arange(lo, hi + st / 2, st); s = np.array([A.smin(r) for r in rs])
    print(f"odd Maass forms of SL(2, Z), {lo} <= r <= {hi}: dips of the smallest singular value (median {np.median(s):.2f})")
    for j in range(1, len(rs) - 1):
        if s[j] < s[j - 1] and s[j] <= s[j + 1] and s[j] < 0.05:
            ra, rb = refine(A, rs[j], st), refine(B, rs[j], st)
            print(f"  r = {ra:.8f} (second setup {rb:.8f})   -Laplacian = {0.25 + ra * ra:.5f}   smin {A.smin(ra):.1e} / {B.smin(rb):.1e}")
