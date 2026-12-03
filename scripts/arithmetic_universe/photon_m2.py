# Photon (helicity-1) cusp channel on PSL(2,Z[sqrt-2])\H^3: units are +-1, so nothing cancels.
# B(n) = sum_{N(I)=n} Re(c_I^2) phi_K(I);  claim sum B(n) n^{-w} = L(g,w-1)/L(g,w), g = eta(z)^2 eta(2z) eta(4z) eta(8z)^2 (weight 3, level 8)
import numpy as np, mpmath as mp, math, time
t0 = time.time(); N = 20_000_000; K = 4
isp = np.ones(N + 1, bool); isp[:2] = False
for p in range(2, math.isqrt(N) + 1):
    if isp[p]: isp[p * p::p] = False
r = math.isqrt(N); A_, B_ = np.meshgrid(np.arange(1, r + 1), np.arange(1, r + 1), indexing="ij")
nn = A_ ** 2 + 2 * B_ ** 2; m = (nn <= N); m[m] = isp[nn[m]]
rep = {int(p): (int(a), int(b)) for p, a, b in zip(nn[m], A_[m], B_[m])}
mul = lambda u, v: (u[0] * v[0] - 2 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])
def pw(u, e):
    o = (1, 0)
    for _ in range(e): o = mul(o, u)
    return o
def loc(p, k):
    if p == 2: return (-2) ** k * (2 ** k - 2 ** (k - 1))
    if p % 8 in (5, 7): return 0 if k % 2 else p ** k * (p ** k - p ** (k - 2))
    a, b = rep[p]; phi = lambda i: 1 if i == 0 else p ** i - p ** (i - 1)
    return sum(pw(mul(pw((a, b), i), pw((a, -b), k - i)), 2)[0] * phi(i) * phi(k - i) for i in range(k + 1))
Bn = np.ones(N + 1, np.int64); Bn[0] = 0
for p in np.nonzero(isp)[0]:
    p = int(p)
    if p * p <= N:
        k, pk = 1, p
        while pk <= N:
            idx = np.arange(pk, N + 1, pk); Bn[idx[(idx // pk) % p != 0]] *= loc(p, k); k += 1; pk *= p
    else:
        Bn[p::p] *= loc(p, 1)
M = 1500; ser = [0] * (M + 1); ser[0] = 1
for mult, e in ((1, 2), (2, 1), (4, 1), (8, 2)):
    for n in range(1, M // mult + 1):
        for _ in range(e): ser = [ser[i] - (ser[i - mult * n] if i >= mult * n else 0) for i in range(M + 1)]
ag = [0] + [ser[n - 1] for n in range(1, M + 1)]
print("g =", ag[1:12])
print("split primes: B(p) = (p-1) a_p(g):", all(Bn[p] == (p - 1) * ag[p] for p in range(3, M) if isp[p] and p % 8 in (1, 3)),
      "; inert a_p = 0:", all(ag[p] == 0 for p in range(3, M) if isp[p] and p % 8 in (5, 7)))
mp.mp.dps = 30
Lg = lambda s: mp.fsum(ag[n] * mp.mpf(n) ** -s for n in range(1, M + 1))
print("Dirichlet check at w=6:", mp.nstr(mp.fsum(int(Bn[n]) * mp.mpf(n) ** -6 for n in range(1, 300000)), 12), "vs", mp.nstr(Lg(5) / Lg(6), 12))
taus = np.arange(2.0, math.log(N) - 0.01, 0.05); X = [int(math.exp(t)) for t in taus]
acc = [0] * (K + 1); P = []; lo = 1
for x in X:
    bl = Bn[lo:x + 1].tolist(); ns = range(lo, x + 1)
    for j in range(K + 1): acc[j] += sum(bi * n ** j for bi, n in zip(bl, ns)) if j else sum(bl)
    P.append(acc[:]); lo = x + 1
mp.mp.dps = 60
S = np.array([float(mp.exp(-3 * mp.mpf(t)) * mp.fsum(mp.binomial(K, j) * (-mp.exp(-mp.mpf(t))) ** j * Pi[j] for j in range(K + 1))) for t, Pi in zip(taus, P)])
mp.mp.dps = 20; q = mp.pi / mp.sqrt(2)
def Lam(s, e, t=1):
    return mp.fsum(ag[n] * ((1 / (q * n)) ** s * mp.gammainc(s, q * n * t) + e * (1 / (q * n)) ** (3 - s) * mp.gammainc(3 - s, q * n / t)) for n in range(1, 70))
s0 = mp.mpf("1.3") + 0.7j; res = {e: abs(Lam(s0, e) - Lam(s0, e, mp.mpf("1.3"))) for e in (1, -1)}
e = min(res, key=res.get); print("functional equation residual (sign %+d): %s" % (e, mp.nstr(res[e], 3)))
Z = (lambda t: mp.re(Lam(1.5 + 1j * t, e))) if e == 1 else (lambda t: mp.im(Lam(1.5 + 1j * t, e)))
grid = np.arange(0.05, 36, 0.05); v = [Z(t) for t in grid]
zs = [float(mp.findroot(Z, (grid[i], grid[i + 1]), solver="bisect")) for i in range(len(grid) - 1) if v[i] * v[i + 1] < 0]
print("zeros of L(g, 3/2+it):", [round(z, 3) for z in zs])
g = S * np.exp(1.5 * taus); n = len(g); L = n // 2; dt = 0.05
Y = np.array([g[i:i + L + 1] for i in range(n - L)]); U, s, Vh = np.linalg.svd(Y, full_matrices=False)
for Mo in (24, 32):
    V = Vh[:Mo].conj().T; z = np.linalg.eigvals(np.linalg.pinv(V[:-1]) @ V[1:]); ex = np.log(z.astype(complex)) / dt
    amps = np.linalg.lstsq(np.exp(np.outer(taus - taus[0], ex)), g, rcond=None)[0]
    print(f"order {Mo}:")
    for x, a in sorted(zip(ex, amps), key=lambda r: r[0].imag):
        if x.imag > 0.5: print(f"   {x.imag:8.3f}   nearest zero {min(zs, key=lambda q: abs(q - x.imag)):8.3f}   decay {1.5 - x.real:6.3f}   |amp| {abs(a):.1e}")
print("total", round(time.time() - t0, 1), "s")
