import numpy as np, mpmath as mp
taus, D, pred = np.load("front.npy"); dt = 0.05
zs = [float(mp.zetazero(k).imag) for k in range(1, 16)]
# no prewhitening: the pencil measures each mode's decay rate directly
g = D; N = len(g); L = N // 2
Y = np.array([g[i:i + L + 1] for i in range(N - L)])
U, s, Vh = np.linalg.svd(Y, full_matrices=False)
print("singular values (rel):", np.array2string(s[:40] / s[0], precision=1, max_line_width=200))
for M in (21, 25, 29):
    V = Vh[:M].conj().T
    z = np.linalg.eigvals(np.linalg.pinv(V[:-1]) @ V[1:]); ex = np.log(z.astype(complex)) / dt
    amps = np.linalg.lstsq(np.exp(np.outer(taus - taus[0], ex)), g, rcond=None)[0]
    rows = sorted([(e.imag, -e.real, abs(a)) for e, a in zip(ex, amps) if e.imag > -1e-9], key=lambda r: r[0])
    print(f"\nmodel order {M}:  freq   gamma_n/2   decay   |amp|")
    for f, th, a in rows:
        near = min(zs, key=lambda gm: abs(gm / 2 - f)) / 2
        print(f"            {f:7.3f}  {near:7.3f}  {th:7.4f}  {a:.1e}")
