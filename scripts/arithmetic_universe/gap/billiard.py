# Quantum billiards of gravity (BKL limit) on the two rotating universes: scalar Maass forms of PSL(2, Z[i]) and
# PSL(2, Z[w]) sorted by two parities:
#   rho: under the extra rotation z -> u z (u = i, e^{i pi / 3}), which is c(u a) = rho c(a) on the coefficients;
#   t:   under the mirror z -> -conj z, which is c(conj a) = t c(a) on the coefficients (the index a = 1 is fixed, so a
#        form with t = - has c(1) = 0 and is not a Hecke eigenform: it is the odd member of a mirror pair).
# The mirror z -> conj z has parity t on Z[i] (z -> -z is in the group) and rho * t on Z[w].
# A reflection group's states vanish on every wall (De Clerck-Hartnoll-Yang, arXiv:2507.08788, eqs. 56, 58, 60):
#   A2++, pure gravity in 4 + 1:              PSL(2, Z[w]),  t = -            (walls arg z = +-pi/6, Re z = 1/2, the unit sphere)
#   G2++ = [3, 3, 6], Einstein-Maxwell 4 + 1:  PSL(2, Z[w]),  (rho, t) = (+, -)
#   C2++ = [3, 4, 4], Einstein-Maxwell-axion-dilaton 3 + 1:  PSL(2, Z[i]),  (rho, t) = (+, -)
# The scalar solver is bianchi.scalar_V with a Bessel routine that stays accurate at large r: e^{pi r / 2} K_ir(x) from
# its differential equation, integrated inwards from the decaying side (the trapezoid rule in hejhal.Kq cancels to
# e^{-pi r / 2}, which caps it near r = 13).
#   python3 billiard.py classes K r R Y1 Y2            null space at r and its parities       (K = i or w)
#   python3 billiard.py scan K lo hi step R Y1 Y2      s1, s2, s3 on a grid; dips refined and classified
#   python3 billiard.py refine K r R Y1 Y2             golden-section refinement, then classes
#   python3 billiard.py walls K r R Y1 Y2              the form's size on the fixed sets of the reflections, measured directly
#   python3 billiard.py cartan                         the Cartan matrices of the gravity billiards from their wall forms
#   python3 billiard.py threshold                      the first Fourier mode of each billiard against its ground state
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, time, mpmath as mp
from scipy.integrate import solve_ivp
import bianchi
from bianchi import Setup, scalar_V


def Kode(r, X, nt=None):
    """e^{pi r / 2} K_ir(x) at the points X (and None for the derivative, which scalars do not use)."""
    X = np.asarray(X, float); x1 = max(float(X.max()), r + 45.0); x0 = float(X.min()); nu = mp.mpc(0, r); sc = mp.exp(mp.pi * r / 2)
    k1 = mp.re(mp.besselk(nu, x1)) * sc; d1 = -mp.re(mp.besselk(nu - 1, x1) + mp.besselk(nu + 1, x1)) / 2 * sc
    f = lambda x, y: [y[1], -y[1] / x + (1 - (r / x) ** 2) * y[0]]
    xm = max(r + 1.0, x0)                                   # monotone for x > r: relative tolerance alone
    a = solve_ivp(f, (x1, xm), [float(k1), float(d1)], method="DOP853", rtol=1e-12, atol=1e-300, dense_output=True)
    out = np.empty_like(X); hi = X >= xm; out[hi] = a.sol(X[hi])[0]
    if x0 < xm:
        b = solve_ivp(f, (xm, x0), a.y[:, -1], method="DOP853", rtol=1e-12, atol=1e-13, dense_output=True); out[~hi] = b.sol(X[~hi])[0]
    return out, None


bianchi.Kq = Kode


def svals(S, r, k=3):
    return np.linalg.svd(scalar_V(S, r)[0], compute_uv=False)[-k:][::-1]


def classes(S, K, r, tol=3e-3):
    V, sc = scalar_V(S, r); _, s, Vh = np.linalg.svd(V, full_matrices=False); k = int((s < tol).sum())
    if k == 0: return s[::-1][:3], []
    N = (Vh[len(s) - k:].conj() / sc).T; sD = 1j * np.sqrt({"i": 4, "w": 3}[K]); u = {"i": 1j, "w": np.exp(1j * np.pi / 3)}[K]
    alpha = np.conj(S.kv[:, 0] + 1j * S.kv[:, 1]) * sD / 2; idx = {m: i for i, m in enumerate(S.ms)}
    def to_m(a): c = np.conj(2 * a / sD); return tuple(int(round(x)) for x in S.L.E @ np.array([c.real, c.imag]))
    rot = np.array([idx[to_m(u * a)] for a in alpha]); con = np.array([idx[to_m(np.conj(a))] for a in alpha])
    low = np.abs(alpha) <= 3.5                              # the well-resolved coefficients; near the cutoff they are noise
    Mr = np.linalg.lstsq(N[low], N[rot][low], rcond=None)[0]; Mc = np.linalg.lstsq(N[low], N[con][low], rcond=None)[0]
    w, P = np.linalg.eig(Mc); rho = np.real(np.diag(np.linalg.solve(P, Mr @ P)))        # the rotation commutes with the mirror
    return s[::-1][:3], [("+" if a > 0 else "-", "+" if b > 0 else "-", abs(abs(a) - 1) + abs(abs(b) - 1)) for a, b in zip(rho, np.real(w))]


def refine(S, c, h, it=30):
    a, b = c - h, c + h; f = lambda m: svals(S, m, 1)[0]; gr = (np.sqrt(5) - 1) / 2
    x1, x2 = b - gr * (b - a), a + gr * (b - a); f1, f2 = f(x1), f(x2)
    for _ in range(it):
        if f1 < f2: b, x2, f2 = x2, x1, f1; x1 = b - gr * (b - a); f1 = f(x1)
        else: a, x1, f1 = x1, x2, f2; x2 = a + gr * (b - a); f2 = f(x2)
    return (a + b) / 2


def show(S, K, r):
    s, cl = classes(S, K, r)
    tag = lambda a, b: (" A2++" if b == "-" else "") + (" G2++" if (a, b) == ("+", "-") else "") if K == "w" else (" C2++" if (a, b) == ("+", "-") else "")
    print(f"  r = {r:.5f}  -Laplacian = {1 + r * r:.4f}  s1..s3 = " + " ".join(f"{x:.1e}" for x in s) + "  (rho, t): " +
          ", ".join(f"({a},{b}){tag(a, b)}" + ("" if e < 1e-3 else f" [parity residual {e:.0e}]") for a, b, e in cl), flush=True)


def walls(S, K, r):
    """Mean |f| on the fixed sets of four reflections, relative to generic points, at height y = 1.1."""
    V, sc = scalar_V(S, r); _, s, Vh = np.linalg.svd(V, full_matrices=False); nd = int((s < 3e-3).sum()); low = S.kn <= 0.62 * S.kn.max()
    def f(c, z):
        Kv, _ = Kode(r, S.kap[low] * 1.1); return np.sum(c[low] * 1.1 * Kv * np.exp(2j * np.pi * (z.real * S.kv[low, 0] + z.imag * S.kv[low, 1])))
    rng = np.random.default_rng(1); ts = np.linspace(0.05, 0.45, 9); ang = np.pi / 6 if K == "w" else np.pi / 4
    for j in range(nd):
        c = Vh[len(s) - 1 - j].conj() / sc; gen = np.mean([abs(f(c, complex(a, b))) for a, b in rng.uniform(-0.5, 0.5, (40, 2))])
        line = lambda pts: np.mean([abs(f(c, z)) for z in pts]) / gen
        print(f"  r = {r:.5f} vector {j}: Im z = 0: {line(ts + 0j):.1e}   Re z = 0: {line(1j * ts):.1e}   Re z = 1/2: {line(0.5 + 1j * ts):.1e}   "
              f"arg z = pi/{6 if K == 'w' else 4}: {line(ts * np.exp(1j * ang)):.1e}")


def cartan():
    """The walls of the Kasner billiard (Damour-Henneaux-Nicolai) and their Cartan matrices, in exact arithmetic.
    Scale factors a_i = e^{-beta^i}; the metric on beta-space is sum (d beta^i)^2 - (sum d beta^i)^2, so a wall form w
    has (w, w') = sum w_i w'_i - (sum w_i)(sum w'_i) / (d - 1). Symmetry walls beta^{i+1} - beta^i; pure gravity adds the
    curvature wall 2 beta^1 + beta^2 + ... + beta^{d-2}; a Maxwell field adds the electric wall beta^1; the 3-form of
    11-dimensional supergravity adds beta^1 + beta^2 + beta^3."""
    from fractions import Fraction as Fr
    def gram(ws):
        d = len(ws[0]); ip = lambda u, v: sum(Fr(a * b) for a, b in zip(u, v)) - Fr(sum(u) * sum(v), d - 1)
        return [[2 * ip(u, v) / ip(u, u) for v in ws] for u in ws]
    sym = lambda d: [tuple(-1 if j == i else 1 if j == i + 1 else 0 for j in range(d)) for i in range(d - 1)]
    grav = lambda d: tuple(2 if j == 0 else 1 if j <= d - 3 else 0 for j in range(d))
    cases = [("gravity, 3 + 1 (A1++, Weyl group PGL(2, Z))", sym(3) + [grav(3)]),
             ("gravity, 4 + 1 (A2++: a triangle with a tail)", sym(4) + [grav(4)]),
             ("Einstein-Maxwell, 4 + 1 (G2++: a triple bond)", sym(4) + [(1, 0, 0, 0)]),
             ("supergravity, 10 + 1 (E10)", sym(10) + [(1, 1, 1) + (0,) * 7])]
    for name, ws in cases:
        A = gram(ws); n = len(ws); bonds = [(i, j, A[i][j] * A[j][i]) for i in range(n) for j in range(i + 1, n) if A[i][j] != 0]
        print(f"{name}: {n} walls; diagonal {sorted(set(str(A[i][i]) for i in range(n)))}; bonds (i, j, a_ij a_ji): "
              + ", ".join(f"({i + 1},{j + 1},{b})" for i, j, b in bonds))


def threshold():
    """Where a billiard's first Fourier mode stops being evanescent, against the measured ground state. A billiard state is
    antisymmetric under the finite Weyl group W_0 of the cusp, so its Fourier modes are regular vectors, and the shortest
    regular vector is the Weyl vector rho: |rho|^2 = h dim / 12 (Freudenthal-de Vries; h the dual Coxeter number, long roots of norm 2). With the
    wall of inversion the unit sphere, the modes are k with |k|^2 = 2 |rho|^2, and the lowest point of the chamber is at
    height y0 = sqrt(1 - d0^2), d0 the largest distance from the cusp's centre to a vertex of the alcove. The mode
    y^{(n-1)/2} K_ir(2 pi |k| y) oscillates only where 2 pi |k| y < r, so x0 = 2 pi |k| y0 is a rough floor for r."""
    rows = [("A1++  gravity 3 + 1", 2, 3, 0.25, 9.53370), ("C2++  EMAD 3 + 1", 3, 10, 0.5, 17.45132),
            ("A2++  gravity 4 + 1", 3, 8, 1 / 3, 16.13724), ("G2++  Einstein-Maxwell 4 + 1", 4, 14, 1 / 3, 22.65486),
            ("E10   supergravity 10 + 1", 30, 248, 0.5, None)]
    print("billiard                        |rho|^2    |k|      y0      x0 = 2 pi |k| y0   ground state   ratio")
    for name, h, dim, d0sq, r in rows:
        rho2 = h * dim / 12; k = np.sqrt(2 * rho2); y0 = np.sqrt(1 - d0sq); x0 = 2 * np.pi * k * y0
        print(f"{name:30s}  {rho2:7.3f}  {k:7.4f}  {y0:.4f}  {x0:10.3f}        " + (f"{r:10.5f}     {r / x0:.3f}" if r else "   not computed"))


if __name__ == "__main__":
    if sys.argv[1] == "cartan": cartan(); sys.exit()
    if sys.argv[1] == "threshold": threshold(); sys.exit()
    cmd, K = sys.argv[1], sys.argv[2]; t0 = time.time()
    if cmd == "classes":
        r, R, Y1, Y2 = map(float, sys.argv[3:7]); show(Setup(K, R, [Y1, Y2]), K, r)
    elif cmd == "walls":
        r, R, Y1, Y2 = map(float, sys.argv[3:7]); walls(Setup(K, R, [Y1, Y2]), K, r)
    elif cmd == "refine":
        r, R, Y1, Y2 = map(float, sys.argv[3:7]); S = Setup(K, R, [Y1, Y2]); show(S, K, refine(S, r, 0.01))
    elif cmd == "scan":
        lo, hi, st, R, Y1, Y2 = map(float, sys.argv[3:9]); S = Setup(K, R, [Y1, Y2])
        print(f"scalar K={K} R={R} Ys={S.Ys} modes={len(S.ms)} min pulled-back height={S.ymin:.4f}", flush=True)
        rs = np.arange(lo, hi + st / 2, st); sv = np.array([svals(S, r) for r in rs]); np.save(f"billiard_{K}_{lo:g}_{hi:g}_{R:g}.npy", np.column_stack([rs, sv]))
        print(f"median s1 {np.median(sv[:, 0]):.3f}; dips of s1 below 0.05 (and of s2: a second form nearby):", flush=True)
        for col in (0, 1):
            for j in range(1, len(rs) - 1):
                if sv[j, col] < sv[j - 1, col] and sv[j, col] <= sv[j + 1, col] and sv[j, col] < 0.05:
                    print(f" s{col + 1} dip at {rs[j]:.3f} ({sv[j, col]:.1e})", end=""); show(S, K, refine(S, rs[j], st)) if col == 0 else print()
    print(f"time {time.time() - t0:.0f}s")
