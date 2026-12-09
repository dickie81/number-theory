# One generation of the Standard Model as the divisors of a squarefree number with five prime factors.
# The 32 states of one generation with antiparticles are the exterior algebra of C^5 = C^2 + C^3 (isospin + colour; the
# SU(5) picture, as in Baez-Huerta, "The algebra of grand unified theories"). A basis state is a subset of five labels, and
# so a divisor d of N = p_up p_down p_r p_g p_b. Then:
#   chirality          = mu(d), the Moebius function   (mu = +1: left-handed);
#   hypercharge Y(d)   = 3 [number of isospin primes in d] - 2 [number of colour primes in d]   (units: quark doublet = 1);
#   electric charge    = [p_up divides d] - (1/3) [number of colour primes in d];
#   antiparticle       = the complementary divisor N / d.
# Every charge is additive in d, so exp(i t Y) is a completely multiplicative function chi_t(d), and the generation's
# graded character is an Euler product over five primes:  sum_d mu(d) chi_t(d) = prod_p (1 - chi_t(p)).
# Each factor is O(t), so every moment of degree below 5 vanishes. Anomalies in 3 + 1 dimensions are the moments of degree
# 1 and 3.   python3 generation.py
from fractions import Fraction as Fr
from itertools import combinations, product
from collections import Counter

P = {"up": 2, "down": 3, "r": 5, "g": 7, "b": 11}; ISO, COL = ("up", "down"), ("r", "g", "b"); N = 2 * 3 * 5 * 7 * 11
y = {**{k: 3 for k in ISO}, **{k: -2 for k in COL}}                       # hypercharge weights, quark doublet = 1
q = {"up": Fr(1), "down": Fr(0), **{k: Fr(-1, 3) for k in COL}}           # electric charge weights
NAME = {(0, 0): "anti-nu (L)", (1, 0): "anti-lepton doublet (R)", (0, 1): "d quark (R)", (2, 0): "anti-e (L)", (1, 1): "quark doublet (L)",
        (0, 2): "anti-u (L)", (2, 1): "u quark (R)", (1, 2): "anti-quark doublet (R)", (0, 3): "e (R)", (2, 2): "anti-d (L)",
        (1, 3): "lepton doublet (L)", (2, 3): "nu (R)"}

states = [frozenset(c) for k in range(6) for c in combinations(P, k)]
div = lambda s: __import__("math").prod(P[k] for k in s)
mu = lambda s: (-1) ** len(s)
Y = lambda s: sum(y[k] for k in s)
Q = lambda s: sum(q[k] for k in s)

print(f"N = {N}: {len(states)} divisors.  multiplet: (isospin primes, colour primes) -> states, mu, Y, electric charges")
for (ni, nc), nm in sorted(NAME.items(), key=lambda t: (t[0][0] + t[0][1], -t[0][0])):
    ss = [s for s in states if sum(k in ISO for k in s) == ni and sum(k in COL for k in s) == nc]
    print(f"  {nm:26s} ({ni},{nc})  {len(ss):2d} states  mu = {mu(ss[0]):+d}  Y = {Y(ss[0]):+d}  Q = {sorted(set(str(Q(s)) for s in ss))}  d = {sorted(div(s) for s in ss)}")

left = [s for s in states if mu(s) == 1]
print("left-handed fields (mu = +1):", len(left), " hypercharge multiset:", dict(sorted(Counter(Y(s) for s in left).items())))
print("   Standard Model, quark doublet = 1: {1: 6, -4: 3, 2: 3, -3: 2, 6: 1, 0: 1}  ->", Counter(Y(s) for s in left) == Counter({1: 6, -4: 3, 2: 3, -3: 2, 6: 1, 0: 1}))
print("antiparticle = complementary divisor: Y(N/d) = -Y(d) and Q(N/d) = -Q(d):",
      all(Y(frozenset(P) - s) == -Y(s) and Q(frozenset(P) - s) == -Q(s) for s in states))
print("Moebius moments  sum_d mu(d) Y(d)^k,  k = 0..6:", [sum(mu(s) * Y(s) ** k for s in states) for k in range(7)])
print("   so on the 16 left-handed fields:  sum Y = %d (gravitational),  sum Y^3 = %d (cubic),  sum Y^5 = %d = (5!/2) 3^2 2^3"
      % tuple(sum(Y(s) ** k for s in left) for k in (1, 3, 5)))
# every mixed moment of degree <= 4 of additive charges: weights a 5-vector per charge; test on a basis of weight vectors
basis = [{k: int(k == j) for k in P} for j in P]; worst = 0
for deg in range(1, 5):
    for ws in product(basis, repeat=deg):
        tot = 0
        for s in states:
            t = mu(s)
            for w in ws: t *= sum(w[k] for k in s)
            tot += t
        worst = max(worst, abs(tot))
print("largest mixed Moebius moment of degree 1..4 over all products of the five basis charges:", worst, " (all anomalies of the Cartan torus cancel)")
print("first non-zero moment, degree 5: sum_d mu(d) n_up n_down n_r n_g n_b =", sum(mu(s) * all(k in s for k in P) for s in states))
print("weak doublets among the left-handed fields (Witten's SU(2) anomaly needs an even number):",
      sum(1 for s in left if sum(k in ISO for k in s) == 1) // 2)

# Why five primes. With r primes: the left-handed half is chiral (not equivalent to its antiparticles) exactly when r is
# odd, because d -> N / d flips mu only then; and every cubic anomaly cancels for all additive charges exactly when r > 3.
print("\nprimes r   states   chiral   lowest degree with a non-zero Moebius moment   free of cubic anomalies")
for r in range(1, 8):
    labels = range(r); subs = [frozenset(c) for k in range(r + 1) for c in combinations(labels, k)]
    first = next(deg for deg in range(0, r + 1)
                 if any(sum((-1) ** len(s) * __import__("math").prod(int(j in s) for j in js) for s in subs) for js in product(labels, repeat=deg)))
    print(f"   {r}       {2 ** r:4d}      {'yes' if r % 2 else 'no '}         {first}                                          {'yes' if first > 3 else 'no'}"
          + ("    <- the smallest chiral, anomaly-free case" if r == 5 else ""))

# One coupling. If the three gauge couplings are equal at some high scale, the weak mixing angle there is
#   sin^2 theta_W = sum T3^2 / sum Q^2 over the generation = |weights of T3|^2 / |weights of Q|^2 = (1/2) / (4/3) = 3/8.
# (For N colours it is N / (2 (N + 1)).) Running down to the Z mass at one loop, with no thresholds:
#   sin^2 theta_W(M_Z) = (3/5 + B alpha / alpha_s) / (8/5 + B),   B = (b1 - b2) / (b2 - b3),
# with (b1, b2, b3) = (41/10, -19/6, -7) for the Standard Model's particles and (33/5, 1, -3) with superpartners.
T3 = lambda s: Fr(int("up" in s) - int("down" in s), 2)
sT, sQ = sum(T3(s) ** 2 for s in left), sum(Q(s) ** 2 for s in left)
print(f"\nsum T3^2 = {sT}, sum Q^2 = {sQ} over the 16 left-handed fields:  sin^2 theta_W at unification = {sT / sQ}")
print("   Q = T3 + Y/6 on every state:", all(Q(s) == T3(s) + Fr(Y(s), 6) for s in states))
# Inputs at the Z mass, MS-bar scheme, Particle Data Group 2026: 1/alpha = 127.930(8), alpha_s = 0.1180(9),
# sin^2 theta_W = 0.23122(6). The beta coefficients are those of the PDG review "Grand Unified Theories".
# The one-loop supersymmetric value lands within 0.1% of the measurement; the PDG calls that "to some extent accidental":
# with two loops and thresholds the agreement is at the percent level.
alpha, alpha_s, measured = 1 / 127.930, 0.1180, 0.23122
for name, b in (("Standard Model particles", (Fr(41, 10), Fr(-19, 6), Fr(-7))), ("with superpartners", (Fr(33, 5), Fr(1), Fr(-3)))):
    Bc = float((b[0] - b[1]) / (b[1] - b[2])); s2 = (0.6 + Bc * alpha / alpha_s) / (1.6 + Bc)
    print(f"   run to the Z mass, {name}: {s2:.4f}   (measured {measured}; difference {100 * (s2 / measured - 1):+.1f}%)")
