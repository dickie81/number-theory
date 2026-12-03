# Bianchi universe PSL(2,Z[w])\H^3: scalar channel (h=0) and helicity-3 channel (h=3)
import numpy as np, mpmath as mp, math, time
t0 = time.time(); N = 5_000_000; K = 4
isp = np.ones(N + 1, bool); isp[:2] = False
for p in range(2, math.isqrt(N) + 1):
    if isp[p]: isp[p * p::p] = False
r = math.isqrt(N); X_, Y_ = np.meshgrid(np.arange(1, r + 1), np.arange(1, r // 1 + 1), indexing="ij")
nn = X_ ** 2 + 3 * Y_ ** 2; m = (nn <= N); m[m] = isp[nn[m]]
rep = {int(p): (int(x), int(y)) for p, x, y in zip(nn[m], X_[m], Y_[m])}   # p = x^2 + 3y^2, pi = x + y sqrt(-3)
mul = lambda a, b: (a[0] * b[0] - 3 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def pw(a, e):
    out = (1, 0)
    for _ in range(e): out = mul(out, a)
    return out
def loc(p, k, h):
    if p == 3: return pw((0, 1), 2 * h * k)[0] * (3 ** k - 3 ** (k - 1))
    if p % 3 == 2: return 0 if k % 2 else p ** (h * k) * (p ** k - p ** (k - 2))
    x, y = rep[p]; phi = lambda i: 1 if i == 0 else p ** i - p ** (i - 1)
    return sum(pw(mul(pw((x, y), i), pw((x, -y), k - i)), 2 * h)[0] * phi(i) * phi(k - i) for i in range(k + 1))
def sieve(h):
    B = np.ones(N + 1, dtype=object); B[0] = 0
    for p in np.nonzero(isp)[0]:
        p = int(p)
        if p * p <= N:
            k, pk = 1, p
            while pk <= N:
                idx = np.arange(pk, N + 1, pk); sel = idx[(idx // pk) % p != 0]; B[sel] = B[sel] * loc(p, k, h); k += 1; pk *= p
        else:
            B[p::p] = B[p::p] * loc(p, 1, h)
    return B
taus = np.arange(2.0, math.log(N) - 0.01, 0.05); Xs = [int(math.exp(t)) for t in taus]
def signal(B, h, main):
    acc = [0] * (K + 1); out = []; lo = 1
    for x in Xs:
        bl = B[lo:x + 1].tolist(); ns = range(lo, x + 1)
        for j in range(K + 1): acc[j] += sum(bi * n ** j for bi, n in zip(bl, ns)) if j else sum(bl)
        lo = x + 1
        with mp.workdps(80):
            y = mp.exp(-mp.mpf(float(math.log(x) * 0 + 1)) * 0)  # placeholder
        out.append(acc[:])
    with mp.workdps(80):
        return np.array([float(mp.exp(-(2 + h) * mp.mpf(t)) * mp.fsum(mp.binomial(K, j) * (-mp.exp(-mp.mpf(t))) ** j * P[j] for j in range(K + 1)) - main) for t, P in zip(taus, out)])
mp.mp.dps = 30; chi3 = [0, 1, -1]
main0 = mp.beta(2, K + 1) * (mp.pi / (3 * mp.sqrt(3))) / (mp.zeta(2) * mp.dirichlet(2, chi3))
B0 = sieve(0); S0 = signal(B0, 0, main0)
B3 = sieve(3); S3 = signal(B3, 3, 0)
print("sieves + signals", round(time.time() - t0, 1), "s")
# theta series of weight 7: g = (1/6) sum_{c in Z[w]} c^6 q^{N(c)}
M = 1200; ag = [0] * (M + 1)
for a in range(-40, 41):
    for b in range(-40, 41):
        n = a * a - a * b + b * b
        if 0 < n <= M:
            c = complex(a - b / 2, b * math.sqrt(3) / 2); ag[n] += c ** 6
ag = [round(z.real / 6) for z in ag]
print("g coefficients:", ag[1:14])
print("B3(p) = 2(p-1)Re(pi^6) consistency, split p<1200:", all(B3[p] == (p - 1) * ag[p] for p in range(7, 1200) if isp[p] and p % 3 == 1))
Lg = lambda s: mp.fsum(ag[n] * mp.mpf(n) ** -s for n in range(1, M + 1))
print("Dirichlet check at w=10:", mp.nstr(mp.fsum(B3[n] * mp.mpf(n) ** -10 for n in range(1, 100000)), 12), "vs", mp.nstr(Lg(9) / Lg(10), 12))
mp.mp.dps = 20; q = 2 * mp.pi / mp.sqrt(3)
def Lam(s, e, t=1):
    return mp.fsum(ag[n] * ((1 / (q * n)) ** s * mp.gammainc(s, q * n * t) + e * (1 / (q * n)) ** (7 - s) * mp.gammainc(7 - s, q * n / t)) for n in range(1, 50))
s0 = mp.mpf("3.2") + 0.8j
res = {e: abs(Lam(s0, e) - Lam(s0, e, mp.mpf("1.3"))) for e in (1, -1)}
print("functional equation residual, eta=+1/-1:", mp.nstr(res[1], 3), mp.nstr(res[-1], 3))
e = min(res, key=res.get)
Z = (lambda t: mp.re(Lam(3.5 + 1j * t, e))) if e == 1 else (lambda t: mp.im(Lam(3.5 + 1j * t, e)))
grid = np.arange(0.05, 36, 0.05); v = [Z(t) for t in grid]
z3 = [float(mp.findroot(Z, (grid[i], grid[i + 1]), solver="bisect")) for i in range(len(grid) - 1) if v[i] * v[i + 1] < 0]
LamC = lambda t: mp.re((3 / mp.pi) ** ((1.5 + 1j * t) / 2) * mp.gamma((1.5 + 1j * t) / 2) * mp.dirichlet(0.5 + 1j * t, chi3))
v = [LamC(t) for t in grid]
zc = [float(mp.findroot(LamC, (grid[i], grid[i + 1]), solver="bisect")) for i in range(len(grid) - 1) if v[i] * v[i + 1] < 0]
zz = [float(mp.zetazero(k).imag) for k in range(1, 9)]
print("L(g,7/2+it) zeros:", [round(z, 3) for z in z3]); print("L(chi_-3) zeros:", [round(z, 3) for z in zc])
def pencil(S, Mo, zlist):
    g = S * np.exp(1.5 * taus); n = len(g); L = n // 2; dt = 0.05
    Y = np.array([g[i:i + L + 1] for i in range(n - L)]); U, s, Vh = np.linalg.svd(Y, full_matrices=False)
    V = Vh[:Mo].conj().T; z = np.linalg.eigvals(np.linalg.pinv(V[:-1]) @ V[1:]); ex = np.log(z.astype(complex)) / dt
    amps = np.linalg.lstsq(np.exp(np.outer(taus - taus[0], ex)), g, rcond=None)[0]
    for x, a in sorted(zip(ex, amps), key=lambda r: r[0].imag):
        if x.imag > 0.5:
            nz = min(zlist, key=lambda q: abs(q[0] - x.imag))
            print(f"   {x.imag:8.3f}   {nz[0]:8.3f} ({nz[1]})   decay {1.5 - x.real:6.3f}   |amp| {abs(a):.1e}")
for Mo in (20, 28):
    print(f"\nscalar channel, order {Mo}:"); pencil(S0, Mo, [(x, "L3") for x in zc] + [(x, "ζ") for x in zz])
    print(f"helicity-3 channel, order {Mo}:"); pencil(S3, Mo, [(x, "g7") for x in z3])
