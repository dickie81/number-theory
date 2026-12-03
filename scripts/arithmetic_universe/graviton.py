# helicity-2 channel on the full Picard orbifold: B2(n) = sum_{N(I)=n} Re(c_I^4) phi_K(I); claim sum B2(n) n^{-w} = L(g,w-1)/L(g,w), g = eta(z)^4 eta(2z)^2 eta(4z)^4
import numpy as np, mpmath as mp, math, time
t0 = time.time(); N = 5_000_000; K = 4
isp = np.ones(N + 1, bool); isp[:2] = False
for p in range(2, math.isqrt(N) + 1):
    if isp[p]: isp[p * p::p] = False
r = math.isqrt(N); A, Bb = np.meshgrid(np.arange(1, r + 1, 2), np.arange(2, r + 1, 2), indexing="ij")
nn = A ** 2 + Bb ** 2; m = (nn <= N); m[m] = isp[nn[m]]
rep = {int(p): (int(a), int(b)) for p, a, b in zip(nn[m], A[m], Bb[m])}
def gmul(u, v): return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])
def gpow(x, e):
    out = (1, 0)
    for _ in range(e): out = gmul(out, x)
    return out
def loc(p, k):
    if p == 2: c4 = gpow((1, 1), 4 * k); return c4[0] * 2 ** (k - 1)
    if p % 4 == 3: return 0 if k % 2 else p ** (2 * k) * (p ** k - p ** (k - 2))
    a, b = rep[p]; phi = lambda i: 1 if i == 0 else p ** i - p ** (i - 1)
    return sum(gpow(gmul(gpow((a, b), i), gpow((a, -b), k - i)), 4)[0] * phi(i) * phi(k - i) for i in range(k + 1))
B2 = np.ones(N + 1, dtype=object); B2[0] = 0
for p in np.nonzero(isp)[0]:
    p = int(p)
    if p * p <= N:
        k, pk = 1, p
        while pk <= N:
            idx = np.arange(pk, N + 1, pk); sel = idx[(idx // pk) % p != 0]; B2[sel] = B2[sel] * loc(p, k); k += 1; pk *= p
    else:
        B2[p::p] = B2[p::p] * loc(p, 1)
print("sieve", round(time.time() - t0, 1), "s")
M = 1500; ser = [0] * (M + 1); ser[0] = 1
for (mult, e) in ((1, 4), (2, 2), (4, 4)):
    for n in range(1, M // mult + 1):
        for _ in range(e):
            ser = [ser[i] - (ser[i - mult * n] if i >= mult * n else 0) for i in range(M + 1)]
ag = [0] + [ser[n - 1] for n in range(1, M + 1)]
print("first coefficients of g:", ag[1:11])
bad = [p for p in range(2, 1500) if isp[p] and B2[p] != (p - 1 if p % 4 != 3 else p * p - 1) * ag[p] and p % 4 != 3]
print("a_p(g) vs B2(p)/(Np-1), split/ramified primes < 1500, mismatches:", bad, "; inert a_p all zero:", all(ag[p] == 0 for p in range(3, 1500) if isp[p] and p % 4 == 3))
mp.mp.dps = 30
Lg = lambda s: mp.fsum(ag[n] * mp.mpf(n) ** -s for n in range(1, M + 1))
print("Dirichlet check at w=8:", mp.nstr(mp.fsum(B2[n] * mp.mpf(n) ** -8 for n in range(1, 200000)), 12), "vs", mp.nstr(Lg(7) / Lg(8), 12))
taus = np.arange(2.0, math.log(N) - 0.01, 0.05); X = [int(math.exp(t)) for t in taus]
acc = [0] * (K + 1); P = []; lo = 1
for x in X:
    bl = B2[lo:x + 1].tolist(); ns = range(lo, x + 1)
    for j in range(K + 1): acc[j] += sum(bi * n ** j for bi, n in zip(bl, ns)) if j else sum(bl)
    P.append(acc[:]); lo = x + 1
mp.mp.dps = 80
S = np.array([float(mp.exp(-4 * mp.mpf(t)) * mp.fsum(mp.binomial(K, j) * (-mp.exp(-mp.mpf(t))) ** j * Pi[j] for j in range(K + 1))) for t, Pi in zip(taus, P)])
mp.mp.dps = 20; q = mp.pi
def Lam(s, e, t=1):
    return mp.fsum(ag[n] * ((1 / (q * n)) ** s * mp.gammainc(s, q * n * t) + e * (1 / (q * n)) ** (5 - s) * mp.gammainc(5 - s, q * n / t)) for n in range(1, 60))
s0 = mp.mpf("2.2") + 0.9j
e = min((1, -1), key=lambda e: abs(Lam(s0, e) - Lam(s0, e, mp.mpf("1.3"))))
print("functional-equation sign:", e)
Z = (lambda t: mp.re(Lam(2.5 + 1j * t, e))) if e == 1 else (lambda t: mp.im(Lam(2.5 + 1j * t, e)))
grid = np.arange(0.05, 40, 0.05); v = [Z(t) for t in grid]
zs = [float(mp.findroot(Z, (grid[i], grid[i + 1]), solver="bisect")) for i in range(len(grid) - 1) if v[i] * v[i + 1] < 0]
print("zeros of L(g, 5/2+it):", [round(z, 3) for z in zs])
g = S * np.exp(1.5 * taus); dt = 0.05; Nn = len(g); L = Nn // 2
Y = np.array([g[i:i + L + 1] for i in range(Nn - L)]); U, s, Vh = np.linalg.svd(Y, full_matrices=False)
for Mo in (20, 28):
    V = Vh[:Mo].conj().T; z = np.linalg.eigvals(np.linalg.pinv(V[:-1]) @ V[1:]); ex = np.log(z.astype(complex)) / dt
    amps = np.linalg.lstsq(np.exp(np.outer(taus - taus[0], ex)), g, rcond=None)[0]
    rows = sorted([(x.imag, 1.5 - x.real, abs(a)) for x, a in zip(ex, amps) if x.imag > -1e-9], key=lambda r: r[0])
    print(f"\norder {Mo}: freq   nearest zero   decay   |amp|")
    for f, th, a in rows:
        print(f"       {f:8.3f}   {min(zs, key=lambda x: abs(x - f)):8.3f}   {th:7.3f}  {a:.1e}")
