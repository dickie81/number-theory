# Hecke eigenvalues of a computed Picard photon mode at large primes, by applying the Hecke operator to the mode itself:
#   (T_pi w)(P) = sum over the N(pi) + 1 cosets g of (g* w)(P) = |pi| c(pi) w(P).
# Each g P is pulled back into the fundamental domain, where the expansion needs only the low Fourier modes, so the cost
# per prime is N(pi) evaluations of a short sum. This is independent of reading c(pi) off the Fourier coefficients
# (sato_tate.py), which needs a cutoff R > |pi|.
#   python3 hecke_op.py Nmax [mu ...]       eigenvalues at every Gaussian prime of norm <= Nmax, -pi/4 < arg <= pi/4
#   python3 hecke_op.py stats FILE [FIRST]  the registered statistics of a saved run, and a comparison with sato_tate.npy
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, time
from scipy.interpolate import CubicSpline
from bianchi import Setup, photon_V, Kq
from hejhal import act, jac, mat

MODES = [8.64120, 9.20351, 9.85656, 11.42472, 11.77958, 12.21505]
BASE = [(complex(0.17, 0.31), 1.30), (complex(-0.29, 0.12), 1.15)]           # two generic base points


def gauss_primes(Nmax):
    isprime = lambda m: m > 1 and all(m % q for q in range(2, int(m ** 0.5) + 1)); out = []
    for a in range(1, int(Nmax ** 0.5) + 2):
        for b in range(-a + 1, a + 1):
            n = a * a + b * b
            if n <= Nmax and ((b != 0 and isprime(n)) or (b == 0 and a % 4 == 3 and isprime(a))): out.append(complex(a, b))
    return sorted(out, key=lambda p: (round(abs(p) ** 2), p.imag))


def orbit(L, primes, base):
    """For each prime and coset: the pulled-back point and the Jacobian of (pullback o coset) at the base point."""
    z0, y0 = base; zs, ys, Js, owner = [], [], [], []
    for i, p in enumerate(primes):
        rt = np.sqrt(complex(p)); cos = [(p / rt, 0, 0, 1 / rt)] + [(1 / rt, b / rt, 0, p / rt) for b in L.residues(p)]
        for g in cos:
            w = act(g, z0, y0); gam = L.pullback(w[0], w[1]); M = mat(gam, g); q = act(M, z0, y0)
            zs.append(q[0]); ys.append(q[1]); Js.append(jac(M, z0, y0)); owner.append(i)
    return np.array(zs), np.array(ys), np.array(Js), np.array(owner)


class Mode:
    def __init__(self, S, mu, kmax=8.6):
        V, sc = photon_V(S, mu); _, s, Vh = np.linalg.svd(V, full_matrices=False); c = Vh[-1].conj() / sc
        self.low = S.kn <= kmax; self.c = c[self.low]; self.kv = S.kv[self.low]; self.kap = S.kap[self.low]
        self.tk = S.tk[self.low]; self.kh = S.kh[self.low]; self.mu = mu; self.smin = (s[-1], s[-2])
        xg = np.arange(4.0, 80.0, 0.004); K, dK = Kq(mu, xg); self.K = CubicSpline(xg, K); self.dK = CubicSpline(xg, dK)

    def field(self, zs, ys):
        """The 1-form's three components (dx1, dx2, dy) at the points, as in bianchi.photon_V."""
        out = np.empty((len(zs), 3), complex)
        for a in range(0, len(zs), 20000):
            z = zs[a:a + 20000]; y = ys[a:a + 20000]; X = np.outer(y, self.kap); ok = X < 79.9; Xc = np.where(ok, X, 79.9)
            Kp = np.where(ok, self.K(Xc), 0.0); dKp = np.where(ok, self.dK(Xc), 0.0)
            E = np.exp(2j * np.pi * (np.outer(z.real, self.kv[:, 0]) + np.outer(z.imag, self.kv[:, 1]))) * self.c
            B = E * (self.mu * Kp); A = E * (-X * dKp); C = E * (1j * X * Kp)
            out[a:a + 20000, :2] = B @ self.tk + A @ self.kh; out[a:a + 20000, 2] = C.sum(1)
        return out


def eigenvalues(mode, primes, orbits):
    est = []
    for (zs, ys, Js, owner), base in zip(orbits, BASE):
        F = mode.field(zs, ys); G = np.einsum("mji,mj->mi", Js, F)                       # pulled back to the base point
        T = np.zeros((len(primes), 3), complex); np.add.at(T, owner, G)
        w0 = mode.field(np.array([base[0]]), np.array([base[1]]))[0]
        est.append(T / w0[None, :] / np.abs(np.array(primes))[:, None])
    est = np.concatenate(est, axis=1)                                                    # 6 estimates per prime
    c = np.median(est.real, axis=1); spread = np.max(np.abs(est - c[:, None]), axis=1)
    return c, spread


def stats(path, first=None, tol=1e-3):
    """The registered statistics of a saved run (rows: mu, Re pi, Im pi, c, spread)."""
    from scipy import stats as st
    d = np.load(path) if path.endswith(".npy") else np.loadtxt(path)[:, [0, 1, 2, 4, 5]]          # photon_hecke.txt: mu Re Im norm c spread
    ok = d[:, 4] < tol; mu, re, im, c = d[ok, 0], d[ok, 1], d[ok, 2], d[ok, 3]; n = len(c); nrm = np.round(re ** 2 + im ** 2)
    print(f"{n} of {len(d)} eigenvalues pass the filter (six estimates within {tol:g}); median spread {np.median(d[:, 4]):.1e}, largest kept {d[ok, 4].max():.1e}")
    print(f"1. Ramanujan: max |c| = {np.abs(c).max():.4f}  (bound 2);  the rejected ones have max |c| = {np.abs(d[~ok, 3]).max() if (~ok).any() else 0:.4f}")
    m2 = np.mean(c ** 2); se = np.std(c ** 2, ddof=1) / np.sqrt(n)
    print(f"2. <c^2> = {m2:.4f} +- {se:.4f}:  {(m2 - 1) / se:+.1f} sigma from 1 (semicircle, and CM type too),  {(m2 - 4 / 3) / se:+.1f} from 4/3 (uniform);"
          f"   <c^4> = {np.mean(c ** 4):.3f} +- {np.std(c ** 4, ddof=1) / np.sqrt(n):.3f} (semicircle 2, CM type 3),  <c> = {np.mean(c):+.4f} +- {np.std(c, ddof=1) / np.sqrt(n):.4f}")
    F = lambda x: np.clip(x * np.sqrt(np.clip(4 - x * x, 0, None)) / (2 * np.pi) + 2 / np.pi * np.arcsin(np.clip(x / 2, 0, 1)), 0, 1)
    ks = st.kstest(np.abs(c), F); ku = st.kstest(np.abs(c), lambda x: np.clip(x / 2, 0, 1)); ka = st.kstest(np.abs(c), lambda x: 2 / np.pi * np.arcsin(np.clip(x / 2, 0, 1)))
    print(f"3. Kolmogorov-Smirnov of |c|: semicircle D = {ks.statistic:.4f}, p = {ks.pvalue:.3f};   uniform D = {ku.statistic:.4f}, p = {ku.pvalue:.1e};   arcsine p = {ka.pvalue:.1e}")
    dd = {(m, a, b): v for m, a, b, v in zip(mu, re, im, c)}; pairs = np.array([(v, dd[(m, a, -b)]) for (m, a, b), v in dd.items() if b > 0 and (m, a, -b) in dd])
    r = np.corrcoef(pairs[:, 0], pairs[:, 1])[0, 1]
    print(f"4. split primes: {len(pairs)} pairs; correlation of c(pi) with c(conj pi) = {r:+.4f} +- {1 / np.sqrt(len(pairs)):.4f}  ({r * np.sqrt(len(pairs)):+.1f} sigma)")
    if first:
        f = np.load(first); fd = {(round(m, 5), a, b): v for m, a, b, v in f}
        df = [abs(v - fd[(round(m, 5), a, b)]) for m, a, b, v in zip(mu, re, im, c) if (round(m, 5), a, b) in fd]
        print(f"5. against the first run (norm <= 200): {len(df)} common values, largest difference {max(df):.1e}")
    # prime-race sums: (sum over N(pi) <= X of t log N) / sqrt X, averaged uniformly in log X over [30, max norm].
    # Expected: -1 - <X^(-1/6)> = about -1.4 for t = c^2 - 1 (Sym^2 is orthogonal); -1 for t = c(pi) c(conj pi) over
    # split p (the Asai L-function is orthogonal); 1 - 2r for t = c, r the order of vanishing at the centre.
    grid = np.exp(np.linspace(np.log(30), np.log(nrm.max()), 300)); lg = np.log(nrm)
    print("prime-race sums by mode:   mu        c^2 - 1      c        c(pi) c(conj pi)      rotation parity")
    for m in np.unique(mu):
        q = mu == m; N_, c_, lg_ = nrm[q], c[q], lg[q]
        s2 = np.mean([np.sum(((c_ ** 2 - 1) * lg_)[N_ <= X]) / np.sqrt(X) for X in grid])
        s1 = np.mean([np.sum((c_ * lg_)[N_ <= X]) / np.sqrt(X) for X in grid])
        pm = [(a_, b_, v, dd[(mm, a_, -b_)]) for (mm, a_, b_), v in dd.items() if mm == m and b_ > 0 and (mm, a_, -b_) in dd]
        sp_ = np.mean([sum(v * w * np.log(a_ * a_ + b_ * b_) for a_, b_, v, w in pm if a_ * a_ + b_ * b_ <= X) / np.sqrt(X) for X in grid])
        par = "even" if round(float(m), 5) in (9.20351, 11.42472, 12.21505) else "odd (c defined up to sign)"
        print(f"   {m:9.5f}   {s2:+.2f}       {s1:+.2f}        {sp_:+.2f}              {par}")
    print("by norm:   range        n    <c^2> +- se")
    for lo, hi in ((1, 200), (200, 1000), (1000, 2500), (2500, 5000)):
        q = (nrm > lo) & (nrm <= hi)
        if q.sum() > 5: print(f"   ({lo:5d},{hi:5d}]  {q.sum():5d}   {np.mean(c[q] ** 2):.4f} +- {np.std(c[q] ** 2, ddof=1) / np.sqrt(q.sum()):.4f}")
    print("by mode:   mu          n    <c^2> +- se      pair correlation")
    for m in np.unique(mu):
        q = mu == m; pm = np.array([(v, dd[(mm, a, -b)]) for (mm, a, b), v in dd.items() if mm == m and b > 0 and (mm, a, -b) in dd])
        print(f"   {m:9.5f}  {q.sum():5d}   {np.mean(c[q] ** 2):.4f} +- {np.std(c[q] ** 2, ddof=1) / np.sqrt(q.sum()):.4f}   {np.corrcoef(pm[:, 0], pm[:, 1])[0, 1]:+.3f}")


if __name__ == "__main__":
    if sys.argv[1] == "stats": stats(*sys.argv[2:4]); sys.exit()
    Nmax = int(sys.argv[1]); modes = [float(x) for x in sys.argv[2:]] or MODES; t0 = time.time()
    S = Setup("i", 12, [0.40, 0.54]); primes = gauss_primes(Nmax); orbits = [orbit(S.L, primes, b) for b in BASE]
    print(f"{len(primes)} primes of norm <= {Nmax}; {len(orbits[0][0])} coset points per base point; lowest pulled-back height {min(o[1].min() for o in orbits):.4f}  ({time.time() - t0:.0f}s)", flush=True)
    rows = []
    for mu in modes:
        m = Mode(S, mu); c, spread = eigenvalues(m, primes, orbits); good = spread < 1e-4
        print(f"mu = {mu}: smin {m.smin[0]:.1e} (next {m.smin[1]:.2f}); {good.sum()} of {len(primes)} primes with the six estimates within 1e-4 "
              f"(median spread {np.median(spread):.1e}); max |c| {np.abs(c[good]).max():.4f}  ({time.time() - t0:.0f}s)", flush=True)
        rows += [(mu, p.real, p.imag, ci, sp) for p, ci, sp in zip(primes, c, spread)]
    np.save(f"hecke_op_{Nmax}.npy", np.array(rows))
