import numpy as np, mpmath as mp
taus, D = np.load("picard.npy"); dt = 0.05; K = 4
mp.mp.dps = 25; chi = [0, 1, 0, -1]
LamL = lambda t: mp.re((4 / mp.pi) ** ((mp.mpf(1) / 2 + 1j * t + 1) / 2) * mp.gamma((mp.mpf(1) / 2 + 1j * t + 1) / 2) * mp.dirichlet(mp.mpf(1) / 2 + 1j * t, chi))
grid = np.arange(0.5, 101, 0.05); vals = [LamL(t) for t in grid]
Lz = [float(mp.findroot(LamL, (grid[i], grid[i + 1]), solver="bisect")) for i in range(len(grid) - 1) if vals[i] * vals[i + 1] < 0]
Zz = []; k = 1
while True:
    g = float(mp.zetazero(k).imag)
    if g > 101: break
    Zz.append(g); k += 1
print("L(chi_-4) zeros:", [round(g, 3) for g in Lz[:8]], "...", len(Lz))
print("zeta zeros:     ", [round(g, 3) for g in Zz[:5]], "...", len(Zz))
# explicit formula overlay
pred = np.zeros_like(taus)
for g, kind in [(g, "z") for g in Zz] + [(g, "L") for g in Lz]:
    r = mp.mpf(1) / 2 + 1j * g
    dK = mp.zeta(r, derivative=1) * mp.dirichlet(r, chi) if kind == "z" else mp.zeta(r) * mp.dirichlet(r, chi, derivative=1)
    A = mp.beta(r, K + 1) * mp.zeta(r - 1) * mp.dirichlet(r - 1, chi) / dK
    pred += np.array([2 * float(mp.re(A * mp.exp(-(2 - r) * t))) for t in taus])
late = taus >= 7
env = np.exp(-1.5 * taus)
print("late-time |D - zeros-only formula| / envelope, max:", np.max(np.abs(D - pred)[late] / env[late]) / np.max(np.abs(D)[late] / env[late]))
# matrix pencil, prewhitened by e^{1.5 tau}: measured decay = 1.5 + residual
g = D * np.exp(1.5 * taus); N = len(g); L = N // 2
Y = np.array([g[i:i + L + 1] for i in range(N - L)])
U, s, Vh = np.linalg.svd(Y, full_matrices=False)
print("singular values:", np.array2string(s[:36] / s[0], precision=1, max_line_width=250))
allz = sorted([(x, "L") for x in Lz] + [(x, "ζ") for x in Zz])
for M in (24, 30, 36):
    V = Vh[:M].conj().T
    z = np.linalg.eigvals(np.linalg.pinv(V[:-1]) @ V[1:]); ex = np.log(z.astype(complex)) / dt
    amps = np.linalg.lstsq(np.exp(np.outer(taus - taus[0], ex)), g, rcond=None)[0]
    rows = sorted([(e.imag, 1.5 - e.real, abs(a)) for e, a in zip(ex, amps) if e.imag > -1e-9], key=lambda r: r[0])
    print(f"\norder {M}: freq    nearest zero      decay   |amp|")
    for f, th, a in rows:
        nz = min(allz, key=lambda q: abs(q[0] - f))
        print(f"        {f:8.3f}  {nz[0]:8.3f} ({nz[1]})   {th:7.3f}  {a:.1e}")
