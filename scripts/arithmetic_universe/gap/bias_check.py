# The prime-race (Chebyshev-type) bias in <c^2> and in pair products, on exact data.
# For an L-function with Euler factors det(1 - A_p p^-s)^-1 the explicit formula gives
#   sum_{p <= X} tr(A_p) log p = -(Frobenius-Schur indicator) sqrt X - (a sum over its zeros) + ...
# once X is past the conductor (Rubinstein-Sarnak; Sarnak's letter to Mazur). Sym^2 pi and pi x pi' are orthogonal,
# indicator +1, so for Hecke eigenvalues c_p = tr A_p of forms of small conductor
#   mean_{p <= X} (c_p^2 - 1) ~ -[pi(sqrt X)/2 + pi(X^(1/3))/3] / pi(X),      mean_{p <= X} c_p c'_p ~ -pi(sqrt X) / (2 pi(X)).
# Two controls:
#   1. the six rational level-one eigenforms (weights 12, 16, 18, 20, 22, 26): conductor 1, like the photon modes;
#   2. elliptic curves y^2 = x^3 + a x + b without complex multiplication, sorted by |4a^3 + 27b^2|: the bias shows only
#      where X exceeds the conductor. (My first version of this script used only large-discriminant curves and wrongly
#      concluded that the bias is absent at X = 200.)
#   python3 bias_check.py
import itertools, math
import numpy as np

XS = (200, 800, 3200); N = max(XS)
sv = np.ones(N + 1, bool); sv[:2] = False
for i in range(2, int(N ** 0.5) + 1):
    if sv[i]: sv[i * i::i] = False
P = np.nonzero(sv)[0]; pi = lambda y: int((P <= y).sum())
pred2 = lambda X: -(pi(X ** 0.5) / 2 + pi(X ** (1 / 3)) / 3) / pi(X); predp = lambda X: -(pi(X ** 0.5) / 2) / pi(X)


def mul(a, b):                                           # product of two q-expansions, exact integers, truncated at q^N
    out = [0] * (N + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(N + 1 - i): out[i + j] += x * b[j]
    return out


def sigma(k):
    s = [0] * (N + 1)
    for d in range(1, N + 1):
        for m in range(d, N + 1, d): s[m] += d ** k
    return s


E4 = [1] + [240 * v for v in sigma(3)[1:]]; E6 = [1] + [-504 * v for v in sigma(5)[1:]]
E4sq = mul(E4, E4); D = [(x - y) // 1728 for x, y in zip(mul(E4sq, E4), mul(E6, E6))]; assert D[:5] == [0, 1, -24, 252, -1472]
forms = {12: D, 16: mul(D, E4), 18: mul(D, E6), 20: mul(D, E4sq), 22: mul(D, mul(E4, E6)), 26: mul(D, mul(E4sq, E6))}
C1 = np.array([[f[p] / p ** ((k - 1) / 2) for p in P.tolist()] for k, f in forms.items()])
print("1. level-one eigenforms, weights", list(forms), " largest |c_p|:", round(float(np.abs(C1).max()), 4))
print("      X    mean over forms of <c^2> - 1     formula      mean over the 15 pairs of <c c'>     formula")
for X in XS:
    m = P <= X; c = C1[:, m]; m2 = (c ** 2).mean(1) - 1; cc = [np.mean(c[i] * c[j]) for i, j in itertools.combinations(range(6), 2)]
    print(f"   {X:5d}    {m2.mean():+.3f} +- {m2.std(ddof=1) / math.sqrt(6):.3f}               {pred2(X):+.3f}        {np.mean(cc):+.3f} +- {np.std(cc, ddof=1) / math.sqrt(6):.3f}                  {predp(X):+.3f}")

leg = {}
for p in P.tolist():
    t = -np.ones(p, np.int64); t[(np.arange(p, dtype=np.int64) ** 2) % p] = 1; t[0] = 0; leg[p] = t
curves = [(a, b) for a in range(-6, 7) for b in range(1, 7) if a != 0 and 4 * a ** 3 + 27 * b * b != 0]      # b > 0: one of each twist by -1
disc = np.array([abs(4 * a ** 3 + 27 * b * b) for a, b in curves]); C2 = np.full((len(curves), len(P)), np.nan)
for i, (a, b) in enumerate(curves):
    for j, p in enumerate(P.tolist()):
        if p > 3 and (4 * a ** 3 + 27 * b * b) % p:
            x = np.arange(p, dtype=np.int64); C2[i, j] = -leg[p][(x * x * x + a * x + b) % p].sum() / math.sqrt(p)
print(f"2. {len(curves)} elliptic curves y^2 = x^3 + a x + b, |a| <= 6, 1 <= b <= 6, by |4a^3 + 27b^2|: mean over curves of <c^2> - 1")
print("      |4a^3 + 27b^2|    curves    " + "    ".join(f"X = {X}" for X in XS) + "      (formula " + ", ".join(f"{pred2(X):+.3f}" for X in XS) + ")")
for lo, hi in ((0, 100), (100, 400), (400, 2000)):
    s = (disc >= lo) & (disc < hi); row = []
    for X in XS:
        m2 = np.nanmean(C2[s][:, P <= X] ** 2, axis=1) - 1; row.append(f"{m2.mean():+.3f} +- {m2.std(ddof=1) / math.sqrt(s.sum()):.3f}")
    print(f"      [{lo}, {hi})".ljust(24) + f"{int(s.sum()):3d}      " + "   ".join(row))
