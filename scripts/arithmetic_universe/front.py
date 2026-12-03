# Infalling front on the modular surface: horocycle at height y = e^{-tau}, tau = Rindler (boost) time.
# D(tau) = horocycle average of an incomplete Eisenstein series minus its equilibrium value.
# Explicit formula: D = sum_rho A_rho e^{-(1-rho/2) tau} + trivial-zero terms; RH <=> every ringing mode decays at 3/4.
import numpy as np, mpmath as mp, math
CMAX = 1_000_000
phi = np.arange(CMAX + 1, dtype=np.int64)
for p in range(2, CMAX + 1):
    if phi[p] == p:
        phi[p::p] -= phi[p::p] // p
c = np.arange(1, CMAX + 1, dtype=np.float64); w = phi[1:].astype(np.float64) / c
taus = np.arange(3.0, 27.5, 0.05)
main = (32 / 35) * 3 / math.pi**2
D = []
for t in taus:
    y = math.exp(-t); n = int(math.exp(t / 2))
    terms = w[:n] * (1 - c[:n]**2 * y)**3
    D.append(math.sqrt(math.pi) * (math.sqrt(y) * math.fsum(terms) - main))
D = np.array(D)
# prediction from the zeros
mp.mp.dps = 30
B = lambda s: 6 / (s * (s + 1) * (s + 2) * (s + 3))
pred = np.zeros_like(taus); zs = []
for k in range(1, 61):
    rho = mp.zetazero(k); zs.append(float(rho.imag))
    A = mp.sqrt(mp.pi) * B((rho - 1) / 2) * mp.zeta(rho - 1) / (2 * mp.zeta(rho, derivative=1))
    pred += np.array([2 * float(mp.re(A * mp.exp(-(1 - rho / 2) * t))) for t in taus])
for kk in range(1, 4):   # trivial zeros 2w+1 = -2kk
    wv = -kk - mp.mpf(1) / 2
    A = mp.sqrt(mp.pi) * B(wv) * mp.zeta(-2 * kk - 1) / (2 * mp.zeta(-2 * kk, derivative=1))
    pred += np.array([float(A * mp.exp(-(kk + 1) * t)) for t in taus])
err = np.abs(D - pred) / np.max(np.abs(D) * np.exp(0.75 * taus)) * np.exp(0.75 * taus)
print("max |D - explicit formula| relative to ring-down envelope:", err.max(), "(late half:", err[len(err)//2:].max(), ")")
# matrix pencil on the prewhitened signal g = D e^{0.75 tau}: measures each mode's frequency and its decay relative to 3/4
g = D * np.exp(0.75 * taus); dt = 0.05; N = len(g); L = N // 3
Y = np.array([g[i:i + L + 1] for i in range(N - L)])
U, s, Vh = np.linalg.svd(Y, full_matrices=False)
M = int(np.sum(s > s[0] * 1e-7)); V = Vh[:M].conj().T
z = np.linalg.eigvals(np.linalg.pinv(V[:-1]) @ V[1:])
ex = np.log(z) / dt   # = (0.75 - theta) + i omega
amps = np.linalg.lstsq(np.exp(np.outer(taus - taus[0], ex)), g, rcond=None)[0]
rows = sorted([(abs(e.imag), 0.75 - e.real, abs(a)) for e, a in zip(ex, amps) if e.imag > -1e-9], key=lambda r: r[0])
print("model order", M)
print(" freq    nearest gamma/2   decay rate   |amp|")
for f, th, a in rows:
    if a < 1e-6 * max(r[2] for r in rows): continue
    near = min(zs, key=lambda gm: abs(gm / 2 - f)) / 2
    print(f"{f:7.3f}   {near:7.3f}        {th:7.4f}     {a:.2e}")
np.save("front.npy", np.vstack([taus, D, pred]))
