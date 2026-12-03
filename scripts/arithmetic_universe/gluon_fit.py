import numpy as np, mpmath as mp
M = 400; ser = [0] * (M + 1); ser[0] = 1
for n in range(1, M // 4 + 1):
    for _ in range(6):
        ser = [ser[i] - (ser[i - 4 * n] if i >= 4 * n else 0) for i in range(M + 1)]
af = [0] + [ser[n - 1] for n in range(1, M + 1)]
mp.mp.dps = 20; q = mp.pi / 2
Lam = lambda t: mp.re(mp.fsum(af[n] * ((1 / (q * n)) ** (1.5 + 1j * t) * mp.gammainc(1.5 + 1j * t, q * n) + (1 / (q * n)) ** (1.5 - 1j * t) * mp.gammainc(1.5 - 1j * t, q * n)) for n in range(1, 70)))
grid = np.arange(0.05, 45, 0.05); v = [Lam(t) for t in grid]
zs = [float(mp.findroot(Lam, (grid[i], grid[i + 1]), solver="bisect")) for i in range(len(grid) - 1) if v[i] * v[i + 1] < 0]
print("zeros of L(eta(4z)^6, 3/2+it):", [round(z, 3) for z in zs])
taus, S = np.load("gluon.npy"); dt = 0.05
g = S * np.exp(1.5 * taus); N = len(g); L = N // 2
Y = np.array([g[i:i + L + 1] for i in range(N - L)])
U, s, Vh = np.linalg.svd(Y, full_matrices=False)
for Mo in (20, 26, 32):
    V = Vh[:Mo].conj().T
    z = np.linalg.eigvals(np.linalg.pinv(V[:-1]) @ V[1:]); ex = np.log(z.astype(complex)) / dt
    amps = np.linalg.lstsq(np.exp(np.outer(taus - taus[0], ex)), g, rcond=None)[0]
    rows = sorted([(e.imag, 1.5 - e.real, abs(a)) for e, a in zip(ex, amps) if e.imag > -1e-9], key=lambda r: r[0])
    print(f"\norder {Mo}: freq   nearest zero   decay   |amp|")
    for f, th, a in rows:
        nz = min(zs, key=lambda x: abs(x - f)) if zs else float('nan')
        print(f"       {f:8.3f}   {nz:8.3f}   {th:7.3f}  {a:.1e}")
