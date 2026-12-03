# Gluon (1-form) cusp-to-cusp channel on the level-2 Picard cover: sum over c = 1 mod 2 of Re(cbar^2)/|c|^2 * phi_K(c).
# B(n) = sum_{ideals I, N(I)=n, (I,2)=1} Re(c_I^2) phi_K(I), c_I the generator = 1 mod 2;  sum B(n) n^{-w} = L(f,w-1)/L(f,w).
# Claim: f = eta(4z)^6, the weight-3 CM newform of level 16.
import numpy as np, mpmath as mp, math, time
t0 = time.time(); N = 20_000_000; K = 4
isp = np.ones(N + 1, bool); isp[:2] = False
for p in range(2, math.isqrt(N) + 1):
    if isp[p]: isp[p * p::p] = False
r = math.isqrt(N); A, Bb = np.meshgrid(np.arange(1, r + 1, 2), np.arange(2, r + 1, 2), indexing="ij")
nn = A ** 2 + Bb ** 2; m = (nn <= N); m[m] = isp[nn[m]]
rep = {int(p): (int(a), int(b)) for p, a, b in zip(nn[m], A[m], Bb[m])}
def loc(p, k):
    if p == 2: return 0
    if p % 4 == 3: return 0 if k % 2 else p ** k * (p ** k - p ** (k - 2))
    a, b = rep[p]; pi = complex(a, b)  # exact via Gaussian ints below
    def gpow(x, e):
        re, im = 1, 0
        for _ in range(e): re, im = re * x[0] - im * x[1], re * x[1] + im * x[0]
        return re, im
    phi = lambda i: 1 if i == 0 else p ** i - p ** (i - 1)
    tot = 0
    for i in range(k + 1):
        u = gpow((a, b), i); v = gpow((a, -b), k - i); c = (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])
        tot += (c[0] ** 2 - c[1] ** 2) * phi(i) * phi(k - i)
    return tot
Bn = np.ones(N + 1, np.int64); Bn[0] = 0
for p in np.nonzero(isp)[0]:
    p = int(p)
    if p * p <= N:
        k, pk = 1, p
        while pk <= N:
            idx = np.arange(pk, N + 1, pk); Bn[idx[(idx // pk) % p != 0]] *= loc(p, k); k += 1; pk *= p
    else:
        Bn[p::p] *= loc(p, 1)
print("sieve", round(time.time() - t0, 1), "s")
# independent: eta(4z)^6 = q prod (1-q^{4n})^6
M = 2000; ser = np.zeros(M + 1, dtype=object); ser[0] = 1
for n in range(1, M // 4 + 1):
    for _ in range(6):
        new = ser.copy(); new[4 * n:] = ser[4 * n:] - ser[:M + 1 - 4 * n]; ser = new
af = [0] + [int(ser[n - 1]) for n in range(1, M + 1)]   # a_n of f
bad = [p for p in range(3, 1500) if isp[p] and Bn[p] != (p - 1) * af[p]]
print("a_p(eta(4z)^6) vs B(p)/(p-1), primes < 1500, mismatches:", bad)
mp.mp.dps = 30
Lf = lambda s: mp.fsum(af[n] * mp.mpf(n) ** -s for n in range(1, M + 1))
print("Dirichlet check at w=6:", mp.nstr(mp.fsum(int(Bn[n]) * mp.mpf(n) ** -6 for n in range(1, 300000)), 12), "vs L(f,5)/L(f,6) =", mp.nstr(Lf(5) / Lf(6), 12))
# front signal, exact
taus = np.arange(2.0, math.log(N) - 0.01, 0.05); X = [int(math.exp(t)) for t in taus]
acc = [0] * (K + 1); P = []; lo = 1
for x in X:
    bl = Bn[lo:x + 1].tolist(); ns = range(lo, x + 1)
    for j in range(K + 1): acc[j] += sum(bi * n ** j for bi, n in zip(bl, ns)) if j else sum(bl)
    P.append(acc[:]); lo = x + 1
mp.mp.dps = 60
S = [float(mp.exp(-3 * mp.mpf(t)) * mp.fsum(mp.binomial(K, j) * (-mp.exp(-mp.mpf(t))) ** j * Pi[j] for j in range(K + 1))) for t, Pi in zip(taus, P)]
np.save("gluon.npy", np.vstack([taus, np.array(S)]))
# zeros of L(f,s) on Re s = 3/2 from Hecke's integral, Lambda(s) = (2/pi)^s Gamma(s) L(f,s) = eta Lambda(3-s)
mp.mp.dps = 25
def Lam(s, e, t=1):
    q = mp.pi / 2
    return mp.fsum(af[n] * ((1 / (q * n)) ** s * mp.gammainc(s, q * n * t) + e * (1 / (q * n)) ** (3 - s) * mp.gammainc(3 - s, q * n / t)) for n in range(1, 80))
s0 = mp.mpf("1.3") + mp.mpf("0.7") * 1j
for e in (1, -1):
    print(f"eta={e:+d}: Lambda(t=1) - Lambda(t=1.3) =", mp.nstr(abs(Lam(s0, e, 1) - Lam(s0, e, mp.mpf('1.3')) * 1), 5))
