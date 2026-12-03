# Hejhal's method on PSL(2,Z[i])\H^3 for (a) scalar Maass forms, (b) curl eigen-1-forms (photon modes, *d w = mu w).
import numpy as np, sys
def act(g, z, y):
    a, b, c, d = g; w = c * z + d; R = abs(w) ** 2 + abs(c) ** 2 * y ** 2
    return ((a * z + b) * np.conj(w) + a * np.conj(c) * y ** 2) / R, y / R
def jac(g, z, y):
    a, b, c, d = g; w = c * z + d; R = abs(w) ** 2 + abs(c) ** 2 * y ** 2
    zz, zb, zy = np.conj(w) ** 2 / R ** 2, -np.conj(c) ** 2 * y ** 2 / R ** 2, 2 * np.conj(c) * np.conj(w) * y / R ** 2
    yz, yb, yy = -y * c * np.conj(w) / R ** 2, -y * np.conj(c) * w / R ** 2, (abs(w) ** 2 - abs(c) ** 2 * y ** 2) / R ** 2
    d1z, d2z = zz + zb, 1j * (zz - zb); d1y, d2y = (yz + yb).real, (1j * (yz - yb)).real
    return np.array([[d1z.real, d2z.real, zy.real], [d1z.imag, d2z.imag, zy.imag], [d1y, d2y, yy]])  # J[j,i] = d x*_j / d x_i
def mat(M1, M2):
    a, b, c, d = M1; e, f, g, h = M2
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)
def pullback(z, y):
    g = (1, 0, 0, 1)
    for _ in range(200):
        n = complex(round(z.real), round(z.imag))
        if n != 0: g = mat((1, -n, 0, 1), g); z = z - n
        if z.imag < 0: g = mat((1j, 0, 0, -1j), g); z = -z
        if abs(z) ** 2 + y ** 2 < 1 - 1e-13:
            g = mat((0, -1, 1, 0), g); R = abs(z) ** 2 + y ** 2; z, y = -np.conj(z) / R, y / R
        else:
            return g
    raise RuntimeError
def Kq(mu, X, nt=1400):
    X = np.asarray(X, float); T = np.arccosh(70 / X.min()); t = np.linspace(0, T, nt); w = np.full(nt, t[1]); w[0] = w[-1] = t[1] / 2
    K = np.empty_like(X); dK = np.empty_like(X); sc = np.exp(np.pi * mu / 2)
    for s in range(0, len(X), 4000):
        E = np.exp(-np.outer(X[s:s + 4000], np.cosh(t))) * (np.cos(mu * t) * w * sc)
        K[s:s + 4000] = E.sum(1); dK[s:s + 4000] = -(E * np.cosh(t)).sum(1)
    return K, dK
class Setup:
    def __init__(self, M, Q, Ys):
        ks = [(i, j) for i in range(-M, M + 1) for j in range(-M, M + 1) if 0 < i * i + j * j <= M * M]
        self.H = [k for k in ks if k[0] > 0 or (k[0] == 0 and k[1] > 0)]
        self.kv = np.array(self.H, float); self.kn = np.linalg.norm(self.kv, axis=1)
        g1 = (np.arange(2 * Q) + 0.5) / (2 * Q) - 0.5
        X1, X2 = np.meshgrid(g1, g1, indexing="ij"); self.xs = np.stack([X1.ravel(), X2.ravel()], 1)
        self.Ys = Ys; self.pts = []
        for Y in Ys:
            P = []
            for x in self.xs:
                z = complex(x[0], x[1]); g = pullback(z, Y); zs, ys = act(g, z, Y); P.append((zs, ys, jac(g, z, Y)))
            self.pts.append(P)
def scalar_V(S, r):
    rows = []
    for Y, P in zip(S.Ys, S.pts):
        zs = np.array([p[0] for p in P]); ys = np.array([p[1] for p in P])
        th = 2 * np.pi * (np.outer(zs.real, S.kv[:, 0]) + np.outer(zs.imag, S.kv[:, 1]))
        Kp, _ = Kq(r, (2 * np.pi * np.outer(ys, S.kn)).ravel()); Kp = Kp.reshape(len(ys), -1)
        F = ys[:, None] * Kp * 2 * np.cos(th)
        C = np.cos(2 * np.pi * S.xs @ S.kv.T) / len(S.xs)
        KY, _ = Kq(r, 2 * np.pi * S.kn * Y)
        rows.append(np.diag(Y * KY) - C.T @ F)
    sc = np.max(np.abs([np.diag(R) for R in rows]), axis=0)
    return np.vstack(rows) / sc
def photon_V(S, mu):
    rows = []; tk = np.stack([-S.kv[:, 1], S.kv[:, 0]], 1) / S.kn[:, None]; kh = S.kv / S.kn[:, None]; kap = 2 * np.pi * S.kn
    diag = []
    for Y, P in zip(S.Ys, S.pts):
        zs = np.array([p[0] for p in P]); ys = np.array([p[1] for p in P]); J = np.array([p[2] for p in P])
        th = 2 * np.pi * (np.outer(zs.real, S.kv[:, 0]) + np.outer(zs.imag, S.kv[:, 1]))
        X = np.outer(ys, kap); Kp, dKp = Kq(mu, X.ravel()); Kp = Kp.reshape(X.shape); dKp = dKp.reshape(X.shape)
        B = Kp; A = -X * dKp / mu; Cv = 1j * X * Kp / mu
        hor = (2j * np.sin(th))[:, :, None] * (B[:, :, None] * tk[None] + A[:, :, None] * kh[None])   # (m, l, 2)
        ver = 2 * np.cos(th) * Cv                                                                    # (m, l)
        Phi = np.concatenate([hor, ver[:, :, None]], 2)                                              # components at P*
        G = np.einsum("mji,mlj->mli", J, Phi)                                                       # J^T Phi : components at P
        Sn = np.sin(2 * np.pi * S.xs @ S.kv.T) / len(S.xs); Cs = np.cos(2 * np.pi * S.xs @ S.kv.T) / len(S.xs)
        Wt = (Sn * tk[:, 0]).T @ G[:, :, 0] + (Sn * tk[:, 1]).T @ G[:, :, 1]
        Wv = Cs.T @ G[:, :, 2]
        XY = kap * Y; KY, dKY = Kq(mu, XY)
        BY, CY = KY, 1j * XY * KY / mu
        rows += [np.diag(1j * BY) - Wt, np.diag(CY) - Wv]; diag += [np.abs(BY), np.abs(CY), np.abs(XY * dKY / mu)]
    sc = np.max(diag, axis=0)
    return np.vstack(rows) / sc
if __name__ == "__main__":
    # unit test of the Jacobian against finite differences
    rng = np.random.default_rng(0); worst = 0
    for _ in range(50):
        z = complex(*rng.normal(size=2)) * 0.3; y = 0.2 + rng.random() * 0.5; g = pullback(z, y)
        J = jac(g, z, y); h = 1e-6; Jn = np.zeros((3, 3))
        for i, dv in enumerate([(h, 0, 0), (0, h, 0), (0, 0, h)]):
            p = act(g, z + complex(dv[0], dv[1]), y + dv[2]); m_ = act(g, z - complex(dv[0], dv[1]), y - dv[2])
            Jn[:, i] = [(p[0] - m_[0]).real / (2 * h), (p[0] - m_[0]).imag / (2 * h), (p[1] - m_[1]) / (2 * h)]
        worst = max(worst, np.abs(J - Jn).max())
    print("Jacobian vs finite differences:", worst)
    S = Setup(8, 10, [0.42, 0.56])
    print("modes:", len(S.H), " points per height:", len(S.xs))
    out = []
    for r in np.arange(6.0, 7.0, 0.01):
        sv = np.linalg.svd(scalar_V(S, r), compute_uv=False); out.append((r, sv[-1], sv[-2]))
    for r, s1, s2 in out:
        print(f"r={r:5.2f}  smin={s1:.2e}  next={s2:.2e}")
