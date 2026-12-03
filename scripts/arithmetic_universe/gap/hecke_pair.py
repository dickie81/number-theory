# Split a 2-dimensional Hejhal null space into Hecke eigenforms (generalised eigenproblem for T_p on coefficients at
# alpha = 1 and a second index coprime to p), then compare the two forms prime by prime.
#   python3 hecke_pair.py K field mu R Y1 Y2
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, scipy.linalg as sl
from bianchi import Setup, FIELD
K, field, mu = sys.argv[1], sys.argv[2], float(sys.argv[3]); R, Y1, Y2 = map(float, sys.argv[4:7])
w = complex(-0.5, np.sqrt(3) / 2); sD = 2j if K == "i" else 1j * np.sqrt(3)
S = Setup(K, R, [Y1, Y2]); V, sc = FIELD[field](S, mu); _, s, Vh = np.linalg.svd(V, full_matrices=False)
print(f"{field} K={K} mu={mu}: three smallest singular values {s[-1]:.1e} {s[-2]:.1e} {s[-3]:.2f}")
N = (Vh[-2:].conj() / sc).T; idx = {m: i for i, m in enumerate(S.ms)}
def m_(a): k = np.conj(2 * a / sD); return tuple(int(round(x)) for x in S.L.E @ np.array([k.real, k.imag]))
def row(a): return N[idx[m_(a)]]
p, q = (2 + 1j, 3 + 2j) if K == "i" else (3 + w, 4 + w)  # q split: a Galois pair shares lambda at inert primes
A = np.array([row(1), row(q)]); B = np.array([row(p), row(p * q)]); lam, X = sl.eig(B, A)
forms = []
for j in range(2):
    c = N @ X[:, j]; c = c / c[idx[m_(1)]]; forms.append(c)
primes = [1 + 1j, 2 + 1j, 2 - 1j, 3, 3 + 2j, 3 - 2j] if K == "i" else [1 - w, 2, 3 + w, 3 + w * w, 4 + w, 4 + w * w]
for j, c in enumerate(forms):
    C = lambda a: c[idx[m_(a)]]
    print(f" form {j}: " + "  ".join(f"c({a:.3g})={C(a).real:+.5f}{C(a).imag:+.0e}j" for a in primes))
    print("          Hecke c(p)^2-c(p^2): " + "  ".join(f"{(C(a) ** 2 - C(a * a)).real:+.4f}" for a in primes[:4]),
          "  multiplicative c(p)c(q)/c(pq):", f"{(C(primes[1]) * C(primes[3]) / C(primes[1] * primes[3])).real:.5f}")
