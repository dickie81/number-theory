# Level statistics of light. Is the photon spectrum (curl eigenvalues mu > 0, one symmetry class) of an arithmetic universe
# Poisson, as arithmetic quantum chaos finds for scalar fields on arithmetic surfaces and 3-folds, or GOE, the generic class
# for a chaotic system with a real operator (*d on real 1-forms)?
#   python3 levels.py scan  K lo hi step R Y1 Y2 out.npy     three smallest s.v. on a mu grid (Bessel integrals batched)
#   python3 levels.py find  K scan.npy R Y1 Y2 out.txt       resolve every dip on a fine grid, polish each zero, list levels
#   python3 levels.py zoom  K lo hi step R Y1 Y2             every zero in a window (a pair the s2 column flags as merged)
#   python3 levels.py check K levels.txt R Y1 Y2             s.v. at the listed levels in a second setup
#   python3 levels.py stats levels.txt [vol]                 gap ratios, unfolded spacings, Poisson vs GOE
import sys, os, time; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from bianchi import Setup, photon_V


def KqB(mus, X, nt=250):
    """bianchi.Kq for many mu at once: the exponentials e^{-X cosh t} do not depend on mu, so each batch computes them once."""
    X = np.asarray(X, float); mus = np.atleast_1d(np.asarray(mus, float)); T = np.arccosh(70 / X.min()); t = np.linspace(0, T, nt)
    w = np.full(nt, t[1]); w[0] = w[-1] = t[1] / 2; ch = np.cosh(t)
    C = np.cos(np.outer(t, mus)) * (w[:, None] * np.exp(np.pi * mus / 2)[None])
    K = np.empty((len(X), len(mus))); dK = np.empty_like(K)
    for s in range(0, len(X), 4000):
        E = np.exp(-np.outer(X[s:s + 4000], ch)); K[s:s + 4000] = E @ C; dK[s:s + 4000] = -(E * ch) @ C
    return K, dK


def svals(S, mus, k=3, nb=8, log=None):
    """k smallest singular values of the photon system at each mu."""
    out = []; t0 = time.time()
    for b in range(0, len(mus), nb):
        mb = np.asarray(mus[b:b + nb], float)
        B = [(KqB(mb, X.ravel()), KqB(mb, S.kap * Y)) for Y, (X, *_) in zip(S.Ys, S.data)]
        for j, mu in enumerate(mb):
            bes = [(a[0][:, j], a[1][:, j], c[0][:, j], c[1][:, j]) for a, c in B]
            out.append(np.linalg.svd(photon_V(S, mu, bes)[0], compute_uv=False)[-k:][::-1])
        if log and (b // nb) % log == 0: print(f"  mu={mb[-1]:.3f} s={out[-1][0]:.2e}  ({time.time() - t0:.0f}s)", flush=True)
    return np.array(out)


def vzero(m, s):
    """Zero of s = a|mu - mu0| from the three grid points around the smallest value (both branches share the slope)."""
    j = min(max(int(np.argmin(s)), 1), len(s) - 2); h = m[1] - m[0]
    if s[j - 1] >= s[j + 1]: a = (s[j - 1] - s[j]) / h; return m[j] + (s[j] / a if a > 0 else 0)
    a = (s[j + 1] - s[j]) / h; return m[j] - (s[j] / a if a > 0 else 0)


def local_minima(s): return [i for i in range(1, len(s) - 1) if s[i] < s[i - 1] and s[i] <= s[i + 1]]


if __name__ == "__main__":
    cmd = sys.argv[1]; t0 = time.time()
    if cmd == "scan":
        K = sys.argv[2]; lo, hi, st, R, Y1, Y2 = map(float, sys.argv[3:9]); out = sys.argv[9]; S = Setup(K, R, [Y1, Y2])
        print(f"photon K={K} R={R} Ys={S.Ys} modes={len(S.ms)} points/height={len(S.xs)} min pulled-back height={S.ymin:.4f}", flush=True)
        mus = np.arange(lo, hi + st / 2, st); sv = svals(S, mus, log=10); np.save(out, np.column_stack([mus, sv]))
        print(f"saved {out}: {len(mus)} points, median s1 {np.median(sv[:, 0]):.3f}, {len(local_minima(sv[:, 0]))} dips  ({time.time() - t0:.0f}s)")
    elif cmd == "find":
        K, f = sys.argv[2], sys.argv[3]; R, Y1, Y2 = map(float, sys.argv[4:7]); out = sys.argv[7]; S = Setup(K, R, [Y1, Y2])
        a = np.concatenate([np.load(g) for g in f.split(",")]); a = a[np.argsort(a[:, 0])]; m, s1 = a[:, 0], a[:, 1]; st = m[1] - m[0]
        med = np.median(s1); dips = [i for i in local_minima(s1) if s1[i] < 0.5 * med]
        print(f"{len(dips)} dips below half the median {med:.3f}; resolving each on a grid of step {st / 4:g}", flush=True)
        fine = [m[i] + st / 4 * np.arange(-6, 7) for i in dips]; sv = svals(S, np.concatenate(fine)).reshape(len(dips), 13, 3)
        cand = []                                                             # V-fitted zeros, every local min of every window
        for fm, v in zip(fine, sv):
            for j in local_minima(v[:, 0]): cand.append(vzero(fm[j - 1:j + 2], v[j - 1:j + 2, 0]))
        cand = sorted(cand); d = st / 40                                     # polish: a three-point V-fit at spacing st/40
        sv = svals(S, np.concatenate([c + d * np.arange(-1, 2) for c in cand])).reshape(len(cand), 3, 3)
        mu1 = [vzero(c + d * np.arange(-1, 2), v[:, 0]) for c, v in zip(cand, sv)]; fin = svals(S, mu1)
        with open(out, "w") as fo:
            fo.write(f"# photon levels K={K} R={R} Ys={S.Ys} from {f}; columns mu, s1, s2 at mu\n")
            for mu, v in zip(mu1, fin):
                flag = "" if v[0] < 1e-3 else "   <- not a clean zero"
                flag += "   <- s2 small: a second level close by?" if v[1] < 0.02 else ""
                fo.write(f"{mu:.7f} {v[0]:.2e} {v[1]:.2e}{flag}\n")
        print(open(out).read(), f"time {time.time() - t0:.0f}s")
    elif cmd == "zoom":                                                       # a flagged cluster: every V-zero of s1 in a window
        K = sys.argv[2]; lo, hi, st, R, Y1, Y2 = map(float, sys.argv[3:9]); S = Setup(K, R, [Y1, Y2])
        m = np.arange(lo, hi + st / 2, st); sv = svals(S, m)
        for j in local_minima(sv[:, 0]):
            print(f"{vzero(m[j - 1:j + 2], sv[j - 1:j + 2, 0]):.7f} {sv[j, 0]:.2e} {sv[j, 1]:.2e}"
                  f"{'   <- not a clean zero' if sv[j, 0] > 0.75 * st else ''}")
        print(f"# min s3 in the window {sv[:, 2].min():.2e} (small: a further level)  time {time.time() - t0:.0f}s")
    elif cmd == "check":
        K, f = sys.argv[2], sys.argv[3]; R, Y1, Y2 = map(float, sys.argv[4:7]); S = Setup(K, R, [Y1, Y2])
        mu = np.array([float(l.split()[0]) for l in open(f) if l.strip() and not l.startswith("#")]); sv = svals(S, mu)
        for x, v in zip(mu, sv): print(f"{x:.7f} {v[0]:.2e} {v[1]:.2e}{'   <- not a clean zero' if v[0] > 1e-3 else ''}")
        print(f"time {time.time() - t0:.0f}s")
    elif cmd == "stats":
        from math import gamma, log
        mu = np.sort(np.concatenate([[float(l.split()[0]) for l in open(g) if l.strip() and not l.startswith("#") and "not a clean" not in l]
                                     for g in sys.argv[2].split(",")]))
        mu = mu[np.concatenate([[True], np.diff(mu) > 1e-4])]                  # overlapping scan segments list a level twice
        vol = float(sys.argv[3]) if len(sys.argv) > 3 else None; n = len(mu); rng = np.random.default_rng(1)
        # gap ratios: no unfolding needed. <r~> = 2 ln 2 - 1 = 0.3863 (Poisson), 0.5307 (GOE, Atas et al. 2013)
        sp = np.diff(mu); r = np.minimum(sp[1:], sp[:-1]) / np.maximum(sp[1:], sp[:-1])
        def r_poisson(N): x = rng.exponential(size=(N, n - 1)); return (np.minimum(x[:, 1:], x[:, :-1]) / np.maximum(x[:, 1:], x[:, :-1])).mean(1)
        def r_goe(N):                                                          # GOE spectra of size 3n, the middle n levels
            out = []
            for _ in range(N):
                A = rng.normal(size=(3 * n, 3 * n)); e = np.linalg.eigvalsh(A + A.T)[n:2 * n]; x = np.diff(e)
                out.append((np.minimum(x[1:], x[:-1]) / np.maximum(x[1:], x[:-1])).mean())
            return np.array(out)
        rp, rg = r_poisson(4000), r_goe(1000)
        print(f"{n} levels in [{mu[0]:.3f}, {mu[-1]:.3f}]")
        print(f"gap ratio <r~> = {r.mean():.4f};  Poisson {rp.mean():.4f} +- {rp.std():.4f},  GOE {rg.mean():.4f} +- {rg.std():.4f}")
        print(f"   distance from Poisson {(r.mean() - rp.mean()) / rp.std():+.1f} sigma,  from GOE {(r.mean() - rg.mean()) / rg.std():+.1f} sigma")
        # unfolding by a smooth fit N(mu) = A mu^3 + B mu + C; A against the Weyl coefficient vol / (6 pi^2) checks completeness
        Nst = np.arange(n) + 0.5; M = np.column_stack([mu ** 3, mu, np.ones(n)]); A, B, C = np.linalg.lstsq(M, Nst, rcond=None)[0]
        if vol: print(f"smooth count A mu^3 + B mu + C: A = {A:.5f} against Weyl vol/(6 pi^2) = {vol / (6 * np.pi ** 2):.5f}; B = {B:.3f}, C = {C:.2f}")
        s = np.diff(A * mu ** 3 + B * mu + C); s /= s.mean()
        print(f"unfolded spacings: fraction below 0.25: {np.mean(s < 0.25):.3f} (Poisson 0.221, GOE 0.048);  "
              f"below 0.5: {np.mean(s < 0.5):.3f} (Poisson 0.393, GOE 0.178)")
        def brody(q, x): b = gamma((q + 2) / (q + 1)) ** (q + 1); return (q + 1) * b * x ** q * np.exp(-b * x ** (q + 1))
        qs = np.linspace(0, 1.5, 301); ll = [np.log(brody(q, np.maximum(s, 1e-12))).sum() for q in qs]; q = qs[int(np.argmax(ll))]
        print(f"Brody parameter (0 Poisson, 1 GOE): q = {q:.2f};  log-likelihood ratio GOE:Poisson = {ll[200] - ll[0]:+.1f}")
        from scipy.stats import kstest
        print(f"KS p-values: Poisson {kstest(s, lambda x: 1 - np.exp(-x)).pvalue:.3g},  GOE {kstest(s, lambda x: 1 - np.exp(-np.pi * x * x / 4)).pvalue:.3g}")
