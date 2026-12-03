# Hejhal's method for curl eigen-1-forms (photon modes, *d w = mu w) on PSL(2, O_K)\H^3, O_K a Euclidean ring.
# Lattice-generic and symmetry-free: the expansion runs over the whole dual lattice, and sample points are pulled back by
# translations and the inversion S alone. These generate PSL(2, O_K) for Euclidean O_K (Cohn), so invariance under the
# units (the cusp rotations) is a consequence, not an input; on Z[i] this cross-checks hejhal.py, which imposes it.
# A suffix "p" on K (ip, wp, 2p, 7p, 11p) adds the extra cusp rotation z -> u z of PGL(2, O_K) (u = i, e^{i pi/3}, -1),
# applied at the end of each pullback, so the system is invariant under PGL(2, O_K) instead of PSL(2, O_K).
#   python3 bianchi.py scan  K lo hi step R Y1 Y2     (K = i, w, 2, 7, 11, +p)   coarse scan of the smallest singular value
#   python3 bianchi.py refine K mu R Y1 Y2            golden-section refinement around mu
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, time
from hejhal import act, jac, mat, Kq as _Kq

TAU = {"i": 1j, "w": complex(-0.5, np.sqrt(3) / 2), "2": 1j * np.sqrt(2), "7": complex(0.5, np.sqrt(7) / 2),
       "11": complex(0.5, np.sqrt(11) / 2)}
ROT = {"i": 1j, "w": np.exp(1j * np.pi / 3), "2": -1, "7": -1, "11": -1}   # PGL(2, O_K) / PSL(2, O_K) cusp rotation


def Kq(mu, X):
    return _Kq(mu, X, nt=250)          # 250 trapezoid nodes match 1400 to rounding (cancellation, not nodes, limits it)


class Lattice:
    def __init__(self, tau, rot=None):
        self.rot = rot; self.tau = complex(tau); self.E = np.array([[1.0, 0.0], [tau.real, tau.imag]])  # rows e1, e2
        self.F = np.linalg.inv(self.E).T                                                    # rows f1, f2: f_i . e_j = d_ij
        g = (np.arange(60) + 0.5) / 60; self.cover = max(abs(complex(*(a * self.E[0] + b * self.E[1])) - self.nearest(complex(*(a * self.E[0] + b * self.E[1]))))
                                                    for a in g for b in g)                   # covering radius; floor height sqrt(1 - cover^2)

    def nearest(self, z):
        b = z.imag / self.tau.imag; a = z.real - b * self.tau.real; a0, b0 = np.floor(a), np.floor(b)
        cands = [complex(a0 + da) + (b0 + db) * self.tau for da in (-1, 0, 1, 2) for db in (-1, 0, 1, 2)]
        return min(cands, key=lambda n: abs(z - n))

    def pullback(self, z, y):
        g = (1, 0, 0, 1)
        for _ in range(500):
            n = self.nearest(z)
            if n != 0: g = mat((1, -n, 0, 1), g); z = z - n
            if abs(z) ** 2 + y ** 2 < 1 - 1e-13:
                g = mat((0, -1, 1, 0), g); R = abs(z) ** 2 + y ** 2; z, y = -np.conj(z) / R, y / R
            else:
                if self.rot is not None:                                    # bring arg z into [0, 2 pi / n) by z -> u^-j z
                    n = round(2 * np.pi / abs(np.angle(self.rot))); j = int(np.floor((np.angle(z) % (2 * np.pi)) / (2 * np.pi / n)))
                    r = np.sqrt(complex(self.rot))
                    for _ in range(j): g = mat((np.conj(r), 0, 0, r), g); z = z * np.conj(self.rot)
                return g
        raise RuntimeError("pullback did not terminate")


class Setup:
    def __init__(self, K, R, Ys):
        L = self.L = Lattice(TAU[K.rstrip("p")], ROT[K.rstrip("p")] if K.endswith("p") else None); mmax = int(np.ceil(R * max(np.linalg.norm(L.E, axis=1)))) + 1
        ms = [(a, b) for a in range(-mmax, mmax + 1) for b in range(-mmax, mmax + 1) if (a, b) != (0, 0)]
        ms = [m for m in ms if np.linalg.norm(m[0] * L.F[0] + m[1] * L.F[1]) <= R + 1e-9]
        self.ms = ms; self.kv = np.array([m[0] * L.F[0] + m[1] * L.F[1] for m in ms]); self.kn = np.linalg.norm(self.kv, axis=1)
        self.tk = np.stack([-self.kv[:, 1], self.kv[:, 0]], 1) / self.kn[:, None]; self.kh = self.kv / self.kn[:, None]
        self.kap = 2 * np.pi * self.kn
        N = 2 * max(max(abs(m[0]), abs(m[1])) for m in ms) + 2; g1 = (np.arange(N) + 0.5) / N - 0.5
        A, B = np.meshgrid(g1, g1, indexing="ij"); self.xs = np.outer(A.ravel(), L.E[0]) + np.outer(B.ravel(), L.E[1])
        self.P = np.exp(-2j * np.pi * self.xs @ self.kv.T) / len(self.xs)                      # projection onto modes
        self.Ys = Ys; self.data = []
        for Y in Ys:
            zs, ys, Js, inv = [], [], [], 0
            for x in self.xs:
                z = complex(*x); g = L.pullback(z, Y); w = act(g, z, Y); zs.append(w[0]); ys.append(w[1]); Js.append(jac(g, z, Y))
                inv += g[2] != 0
            zs = np.array(zs); ys = np.array(ys); J = np.array(Js)
            Eph = np.exp(2j * np.pi * (np.outer(zs.real, self.kv[:, 0]) + np.outer(zs.imag, self.kv[:, 1])))
            self.data.append((np.outer(ys, self.kap), Eph, J, inv))
        self.ymin = min(d[0].min() / self.kap.min() for d in self.data)


def photon_V(S, mu):
    rows, diag = [], []
    for Y, (X, Eph, J, _) in zip(S.Ys, S.data):
        Kp, dKp = Kq(mu, X.ravel()); Kp = Kp.reshape(X.shape); dKp = dKp.reshape(X.shape)
        B = Eph * Kp; A = Eph * (-X * dKp / mu); C = Eph * (1j * X * Kp / mu)
        hor = B[:, :, None] * S.tk[None] + A[:, :, None] * S.kh[None]
        Phi = np.concatenate([hor, C[:, :, None]], 2)
        G = np.einsum("mji,mlj->mli", J, Phi)                                                    # pulled back to P
        Wt = (S.P * S.tk[:, 0]).T @ G[:, :, 0] + (S.P * S.tk[:, 1]).T @ G[:, :, 1]
        Wv = S.P.T @ G[:, :, 2]
        XY = S.kap * Y; KY, dKY = Kq(mu, XY)
        rows += [np.diag(KY) - Wt, np.diag(1j * XY * KY / mu) - Wv]; diag += [np.abs(KY), np.abs(XY * KY / mu), np.abs(XY * dKY / mu)]
    sc = np.max(diag, axis=0)
    return np.vstack(rows) / sc, sc


def scalar_V(S, r):
    """Scalar Maass cusp forms, sum c_k y K_ir(2 pi |k| y) e(<k, z>), invariant under PSL(2, O_K)."""
    rows, diag = [], []
    for Y, (X, Eph, J, _) in zip(S.Ys, S.data):
        Kp, _ = Kq(r, X.ravel()); F = Eph * (X / S.kap) * Kp.reshape(X.shape)
        KY, _ = Kq(r, S.kap * Y); rows.append(np.diag(Y * KY) - S.P.T @ F); diag.append(np.abs(Y * KY))
    sc = np.max(diag, axis=0)
    return np.vstack(rows) / sc, sc


FIELD = {"photon": photon_V, "scalar": scalar_V}


def smin(S, mu, k=1, field="photon"):
    return np.linalg.svd(FIELD[field](S, mu)[0], compute_uv=False)[-k:][::-1]


def refine(S, c, h=0.012, it=24, field="photon"):
    a, b = c - h, c + h; f = lambda m: smin(S, m, 1, field)[0]; gr = (np.sqrt(5) - 1) / 2
    x1, x2 = b - gr * (b - a), a + gr * (b - a); f1, f2 = f(x1), f(x2)
    for _ in range(it):
        if f1 < f2: b, x2, f2 = x2, x1, f1; x1 = b - gr * (b - a); f1 = f(x1)
        else: a, x1, f1 = x1, x2, f2; x2 = a + gr * (b - a); f2 = f(x2)
    m = (a + b) / 2; s = smin(S, m, 2, field); return m, s[0], s[1]


if __name__ == "__main__":
    cmd, K = sys.argv[1], sys.argv[2]; t0 = time.time(); field = "scalar" if cmd in ("sscan", "srefine") else "photon"
    if cmd in ("scan", "sscan"):
        lo, hi, st, R, Y1, Y2 = map(float, sys.argv[3:9]); S = Setup(K, R, [Y1, Y2])
        print(f"{field} K={K} R={R} Ys={S.Ys} modes={len(S.ms)} points/height={len(S.xs)} inverted={[int(d[3]) for d in S.data]} "
              f"min pulled-back height={S.ymin:.4f}", flush=True)
        mus = np.arange(lo, hi + st / 2, st); sm = []
        for i, mu in enumerate(mus):
            sm.append(smin(S, mu, 1, field)[0])
            if i % 50 == 0: print(f"  mu={mu:.3f} smin={sm[-1]:.3e}  ({time.time() - t0:.0f}s)", flush=True)
        sm = np.array(sm); np.save(f"{cmd}_{K}_{lo:g}_{hi:g}.npy", np.vstack([mus, sm])); med = np.median(sm)
        loc = [(mus[i], sm[i]) for i in range(1, len(mus) - 1) if sm[i] < sm[i - 1] and sm[i] < sm[i + 1]]
        print(f"median smin {med:.3f}; local minima (deepest 12):", flush=True)
        for m, s in sorted(loc, key=lambda r: r[1])[:12]: print(f"  mu={m:.3f}  smin={s:.3e}  ratio={s / med:.3f}")
    elif cmd in ("refine", "srefine"):
        mu, R, Y1, Y2 = map(float, sys.argv[3:7]); S = Setup(K, R, [Y1, Y2]); m, s1, s2 = refine(S, mu, field=field)
        print(f"{field} K={K} R={R} Ys={S.Ys} modes={len(S.ms)}: mu={m:.6f}  smin={s1:.2e}  next={s2:.2e}")
    print(f"time {time.time() - t0:.0f}s")
