# Does the finite-X bias explain the Sato-Tate misses? Exact check on elliptic curves over Q (y^2 = x^3 + a x + b, non-CM).
# Claim (prime-number-race bias, Frobenius-Schur indicator +1 for Sym^2 and for E x E'):
#   mean_{p <= X} (c_p^2 - 1) ~ -[pi(sqrt X)/2 + pi(X^(1/3))/3] / pi(X),      mean_{p <= X} c_p c'_p ~ -[pi(sqrt X)/2] / pi(X).
import numpy as np, itertools
def primes(n):
    s = np.ones(n + 1, bool); s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = False
    return np.nonzero(s)[0]
P = primes(3200); P = P[P > 3]
leg = {}
for p in P.tolist():
    t = -np.ones(p, np.int64); t[(np.arange(p, dtype=np.int64) ** 2) % p] = 1; t[0] = 0; leg[p] = t
curves = [(a, b) for a in range(-6, 7) for b in range(-6, 7) if a != 0 and b != 0 and 4 * a ** 3 + 27 * b ** 2 != 0]
rng = np.random.default_rng(0); curves = [curves[i] for i in rng.choice(len(curves), 60, replace=False)]
C = np.zeros((len(curves), len(P)))
for i, (a, b) in enumerate(curves):
    for j, p in enumerate(P.tolist()):
        x = np.arange(p, dtype=np.int64); C[i, j] = -leg[p][(x * x * x + a * x + b) % p].sum() / np.sqrt(p) if (4 * a ** 3 + 27 * b ** 2) % p else np.nan
pi = lambda y: int((primes(int(y)) > 0).sum())
print("X      mean over curves of <c^2> - 1   predicted bias      mean over pairs of <c c'>   predicted")
for X in (200, 800, 3200):
    m = P <= X; n = m.sum() + 2; c = C[:, m]
    m2 = np.nanmean(c ** 2, axis=1) - 1
    cc = [np.nanmean(c[i] * c[j]) for i, j in itertools.combinations(range(len(curves)), 2)]
    print(f"{X:5d}   {m2.mean():+.4f} +- {m2.std(ddof=1) / np.sqrt(len(m2)):.4f}            {-(pi(X ** 0.5) / 2 + pi(X ** (1 / 3)) / 3) / pi(X):+.4f}"
          f"            {np.mean(cc):+.4f} +- {np.std(cc, ddof=1) / np.sqrt(len(curves)):.4f}         {-(pi(X ** 0.5) / 2) / pi(X):+.4f}")
