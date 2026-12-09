# The spin-1/2 cusp channel of the two rotating universes, at the smallest mirror-symmetric level: f = (3) over Z[w]
# and f = (1 + i)^3 over Z[i]. By the helicity rule (README) the channel's coefficients are
#   B(n) = sum over ideals I of norm n, prime to f, of c_I phi_K(I),   c_I the generator = 1 mod f,
# and sum B(n) n^{-w} = L(E, w - 1) / L(E, w) with E: x^3 + y^3 = z^3 (conductor 27) or y^2 = x^3 - x (conductor 32).
# The falling-front signal e^{-5 tau / 2} sum B(n) (1 - n e^{-tau})_+^4 should then ring at the zeros 1 + i t of L(E, s),
# with decay rate 3/2 if they lie on the line. The zeros are computed separately (hypercharge.py) and compared.
#   python3 fermion_ring.py w|i [N]
import sys, os, math, time; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, mpmath as mp
from hypercharge import coeffs, Lambda

field = sys.argv[1]; N = int(float(sys.argv[2])) if len(sys.argv) > 2 else 20_000_000; K = 4; t0 = time.time()
level, bad = (27, 3) if field == "w" else (32, 2)
isp = np.ones(N + 1, bool); isp[:2] = False
for p in range(2, math.isqrt(N) + 1):
    if isp[p]: isp[p * p::p] = False
split = (lambda p: p % 3 == 1) if field == "w" else (lambda p: p % 4 == 1)
if field == "w":            # elements x + y w, norm x^2 - x y + y^2, primary: x = 1, y = 0 mod 3
    mul = lambda u, v: (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0] - u[1] * v[1]); conj = lambda u: (u[0] - u[1], -u[1])
    r = math.isqrt(4 * N // 3) + 3; xs = np.arange(-r, r + 1); xs = xs[xs % 3 == 1]; ys = np.arange(-r, r + 1); ys = ys[ys % 3 == 0]
    X, Y = np.meshgrid(xs, ys, indexing="ij"); nn = X * X - X * Y + Y * Y
else:                       # elements x + y i, primary: x odd, y even, x + y = 1 mod 4
    mul = lambda u, v: (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0]); conj = lambda u: (u[0], -u[1])
    r = math.isqrt(N) + 2; xs = np.arange(-r, r + 1); xs = xs[xs % 2 == 1]; ys = np.arange(-r, r + 1); ys = ys[ys % 2 == 0]
    X, Y = np.meshgrid(xs, ys, indexing="ij"); nn = X * X + Y * Y; ok = (X + Y) % 4 == 1; X, Y, nn = X[ok], Y[ok], nn[ok]
m = (nn <= N) & (nn > 1); X, Y, nn = X[m], Y[m], nn[m]; m = isp[nn]
rep = {}
for p, x, y in zip(nn[m].tolist(), X[m].tolist(), Y[m].tolist()): rep.setdefault(p, (x, y))        # one of the two conjugate primary primes
def pw(u, e):
    o = (1, 0)
    for _ in range(e): o = mul(o, u)
    return o
def loc(p, k):
    if p == bad: return 0
    if not split(p): return 0 if k % 2 else (-p) ** (k // 2) * (p ** k - p ** (k - 2))             # the primary generator of (p) is -p
    u = rep[p]; phi = lambda i: 1 if i == 0 else p ** i - p ** (i - 1); tot = (0, 0)
    for i in range(k + 1):
        c = mul(pw(u, i), pw(conj(u), k - i)); f = phi(i) * phi(k - i); tot = (tot[0] + c[0] * f, tot[1] + c[1] * f)
    assert tot[1] == 0; return tot[0]
Bn = np.ones(N + 1, np.int64); Bn[0] = 0
for p in np.nonzero(isp)[0].tolist():
    if p * p <= N:
        k, pk = 1, p
        while pk <= N:
            idx = np.arange(pk, N + 1, pk); Bn[idx[(idx // pk) % p != 0]] *= loc(p, k); k += 1; pk *= p
    else:
        Bn[p::p] *= loc(p, 1)
a = coeffs(field, 3000)
print(f"field Z[{field}], level {level}: B(p) = (p - 1) a_p(E) at every split prime below 3000:",
      all(Bn[p] == (p - 1) * a[p] for p in range(5, 3000) if isp[p] and split(p)), f"  (sieve {time.time() - t0:.0f}s)", flush=True)
mp.mp.dps = 30; LE = lambda s: mp.fsum(a[n] * mp.mpf(n) ** -s for n in range(1, 3001))
print("Dirichlet series at w = 6:", mp.nstr(mp.fsum(int(Bn[n]) * mp.mpf(n) ** -6 for n in range(1, 300000)), 12), " L(E, 5) / L(E, 6) =", mp.nstr(LE(5) / LE(6), 12), flush=True)
taus = np.arange(2.0, math.log(N) - 0.01, 0.05); xcut = [int(math.exp(t)) for t in taus]; acc = [0] * (K + 1); P = []; lo = 1
for x in xcut:
    bl = Bn[lo:x + 1].tolist(); ns = range(lo, x + 1)
    for j in range(K + 1): acc[j] += sum(bi * n ** j for bi, n in zip(bl, ns)) if j else sum(bl)
    P.append(acc[:]); lo = x + 1
mp.mp.dps = 60
S = np.array([float(mp.exp(-mp.mpf(5) / 2 * mp.mpf(t)) * mp.fsum(mp.binomial(K, j) * (-mp.exp(-mp.mpf(t))) ** j * Pi[j] for j in range(K + 1))) for t, Pi in zip(taus, P)])
mp.mp.dps = 30; az = coeffs(field, 900); Z = lambda t: mp.re(Lambda(az, level, mp.mpc(1, t)))
grid = [mp.mpf(k) / 10 for k in range(1, 301)]; v = [Z(t) for t in grid]
zs = [float(mp.findroot(Z, (grid[i], grid[i + 1]), solver="anderson")) for i in range(len(grid) - 1) if v[i] * v[i + 1] < 0]
print("zeros of L(E, 1 + it), computed from the curve:", [round(z, 4) for z in zs], flush=True)
g = S * np.exp(1.5 * taus); n = len(g); L = n // 2; dt = 0.05
Yh = np.array([g[i:i + L + 1] for i in range(n - L)]); U, s, Vh = np.linalg.svd(Yh, full_matrices=False)
for Mo in (24, 32):
    V = Vh[:Mo].conj().T; z = np.linalg.eigvals(np.linalg.pinv(V[:-1]) @ V[1:]); ex = np.log(z.astype(complex)) / dt
    amps = np.linalg.lstsq(np.exp(np.outer(taus - taus[0], ex)), g, rcond=None)[0]
    rows = [(x, am) for x, am in sorted(zip(ex, amps), key=lambda q: q[0].imag) if x.imag > 0.5]
    print(f"matrix pencil, order {Mo}: {len(rows)} frequencies.   k   frequency   k-th zero   difference   decay rate   |amplitude|")
    for k, (x, am) in enumerate(rows):          # the k-th frequency against the k-th zero, so that a skipped zero shows
        zk = zs[k] if k < len(zs) else float("nan")
        print(f"   {k + 1:2d}   {x.imag:10.4f}   {zk:10.4f}   {x.imag - zk:+9.1e}   {1.5 - x.real:8.4f}   {abs(am):.1e}")
print(f"total {time.time() - t0:.0f}s")
