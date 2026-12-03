# Falling front in 3+1: horosphere at height y = e^{-tau} on PSL(2,Z[i])\H^3.
# T(y) = y^2 sum_n a(n) (1 - n y)_+^4, sum a(n) n^{-w} = zeta_K(w-1)/zeta_K(w), K = Q(i).
# Explicit formula: T - main = sum_{rho: zeta_K(rho)=0} B(rho,5) zeta_K(rho-1)/zeta_K'(rho) y^{2-rho} + real modes y^3, y^4, ...
import numpy as np, mpmath as mp, math, time, json
t0 = time.time()
N = 20_000_000; K = 4
isp = np.ones(N + 1, bool); isp[:2] = False
for p in range(2, math.isqrt(N) + 1):
    if isp[p]: isp[p * p::p] = False
primes = np.nonzero(isp)[0]
def loc(p, k):
    if p == 2: return 2 ** (k - 1)
    if p % 4 == 3: return 0 if k % 2 else p ** k - p ** (k - 2)
    f = lambda i: 1 if i == 0 else p ** i - p ** (i - 1)
    return sum(f(i) * f(k - i) for i in range(k + 1))
a = np.ones(N + 1, np.int64); a[0] = 0
for p in primes:
    p = int(p)
    if p * p <= N:
        k, pk = 1, p
        while pk <= N:
            idx = np.arange(pk, N + 1, pk); a[idx[(idx // pk) % p != 0]] *= loc(p, k); k += 1; pk *= p
    else:
        a[p::p] *= loc(p, 1)
print("sieve", round(time.time() - t0, 1), "s")
mp.mp.dps = 30
chi = [0, 1, 0, -1]
zK = lambda s: mp.zeta(s) * mp.dirichlet(s, chi)
chk = mp.fsum(int(a[n]) * mp.mpf(n) ** -5 for n in range(1, 200000))
print("Dirichlet series check at w=5:", mp.nstr(chk, 12), "vs", mp.nstr(zK(4) / zK(5), 12))
taus = np.arange(2.0, math.log(N) - 0.01, 0.05)
X = [int(math.exp(t)) for t in taus]
P = [[0] * (K + 1) for _ in X]; acc = [0] * (K + 1); lo = 1
for i, x in enumerate(X):
    an = a[lo:x + 1].tolist(); ns = range(lo, x + 1)
    for j in range(K + 1):
        acc[j] += sum(ai * n ** j for ai, n in zip(an, ns)) if j else sum(an)
    P[i] = acc[:]; lo = x + 1
print("sums", round(time.time() - t0, 1), "s")
mp.mp.dps = 50
main = mp.beta(2, K + 1) * (mp.pi / 4) / (mp.zeta(2) * mp.catalan)
D = []
for t, Pi in zip(taus, P):
    y = mp.exp(-mp.mpf(t))
    s = mp.fsum(mp.binomial(K, j) * (-y) ** j * Pi[j] for j in range(K + 1))
    D.append(float(y ** 2 * s - main))
D = np.array(D)
np.save("picard.npy", np.vstack([taus, D]))
print("D(tau=2), D(tau=16.8):", D[0], D[-1], " total", round(time.time() - t0, 1), "s")
