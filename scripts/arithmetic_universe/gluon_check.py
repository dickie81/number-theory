# (i) helicity-flip coefficient of the pulled-back 1-form dz under gamma in SL(2,Z[i]) on H^3, by finite differences
import numpy as np
rng = np.random.default_rng(1)
def act(g, z, y):
    a, b, c, d = g; R = abs(c * z + d) ** 2 + abs(c) ** 2 * y ** 2
    return ((a * z + b) * np.conj(c * z + d) + a * np.conj(c) * y ** 2) / R, y / R
worst = 0
for _ in range(200):
    while True:
        c = complex(*rng.integers(-4, 5, 2)); d = complex(*rng.integers(-4, 5, 2))
        # find a, b with a d - b c = 1 by search
        sol = [(complex(p, q), complex(r, s)) for p in range(-6, 7) for q in range(-6, 7) for r in range(-6, 7) for s in range(-6, 7)
               if abs(complex(p, q) * d - complex(r, s) * c - 1) < 1e-9] if c != 0 else []
        if sol: a, b = sol[0]; break
    z = complex(*rng.normal(size=2)); y = abs(rng.normal()) + 0.2; h = 1e-6
    dzbar = 0.5 * ((act((a, b, c, d), z + h, y)[0] - act((a, b, c, d), z - h, y)[0]) / (2 * h)
                   + 1j * (act((a, b, c, d), z + 1j * h, y)[0] - act((a, b, c, d), z - 1j * h, y)[0]) / (2 * h))
    R = abs(c * z + d) ** 2 + abs(c) ** 2 * y ** 2
    worst = max(worst, abs(dzbar - (-(np.conj(c) / c) * abs(c) ** 2 * y ** 2 / R ** 2)))
print("max |finite-difference d z'/d zbar - (-(cbar/c)|c|^2 y^2/R^2)| over 200 random gamma:", worst)
