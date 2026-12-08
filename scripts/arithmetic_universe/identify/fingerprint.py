# Which arithmetic universe is this? The Bianchi universe of K = Q(sqrt D) is fixed by its discriminant D, and the scalar
# scattering series zeta_K(s-1)/zeta_K(s) = sum_a Phi(a) N(a)^-s switches on a term at boost time log N(a) for every ideal a: at
# boost time log p there are two ideals if p splits, one if it ramifies and none if p is inert. So the signal reads off
# the Kronecker symbols chi_D(p), prime by prime, and the question is how many primes it takes to tell universes apart.
#   GRH (Bach 1990): two discriminants D != D' differ at a prime p < 3 (log |D D'|)^2 that ramifies in neither.
#   python3 fingerprint.py [X ...]     every negative fundamental discriminant with |D| < X (default 1e3 1e4 1e5 1e6)
#   python3 fingerprint.py cusps H     class numbers: how many universes have exactly h cusps, for h <= H (|D| < 20000)
import sys, math
import numpy as np


def fundamental(X):
    """Negative fundamental discriminants with |D| < X, as positive numbers |D|."""
    sqf = np.ones(X + 1, bool); sqf[0] = False
    for q in range(2, int(X ** 0.5) + 1): sqf[q * q::q * q] = False
    m = np.arange(X + 1)
    odd = m[sqf & (m % 4 == 3) & (m < X)]                               # D = -m, m = 3 mod 4 squarefree
    ev = m[: X // 4 + 1][sqf[: X // 4 + 1] & (m[: X // 4 + 1] % 4 != 3)] * 4  # D = -4m, m = 1, 2 mod 4 squarefree
    return np.sort(np.concatenate([odd, ev[ev < X]]))


def primes(n):
    s = np.ones(n + 1, bool); s[:2] = False
    for q in range(2, int(n ** 0.5) + 1):
        if s[q]: s[q * q::q] = False
    return np.nonzero(s)[0]


def kronecker(absD, p):
    """chi_D(p) for D = -absD: +1 split, 0 ramified, -1 inert."""
    D = -absD.astype(np.int64)
    if p == 2: r = D % 8; return np.where(D % 2 == 0, 0, np.where(r == 1, 1, -1)).astype(np.int8)
    leg = -np.ones(p, np.int8); leg[(np.arange(p, dtype=np.int64) ** 2) % p] = 1; leg[0] = 0
    return leg[D % p]


def separate(absD, P=5000):
    """Refine the partition of the catalogue prime by prime; return (last prime needed, [(prime, classes)], last pair)."""
    gid = np.zeros(len(absD), np.int64); hist = []; last = None
    for p in primes(P):
        prev = gid
        gid = np.unique(gid * 3 + (kronecker(absD, p) + 1), return_inverse=True)[1]
        n = int(gid.max()) + 1; hist.append((int(p), n))
        if n == len(absD):
            c = np.bincount(prev); g = int(np.nonzero(c > 1)[0][0]); last = tuple(int(x) for x in absD[prev == g][:2])
            return int(p), hist, last
    return None, hist, last


def classnumber(absD):
    """h(D) for D = -absD by counting reduced forms (a, b, c), b^2 - 4ac = D."""
    h = 0; b = absD % 2
    while 3 * b * b <= absD:
        q = (b * b + absD) // 4; a = max(b, 1)
        while a * a <= q:
            if q % a == 0: h += 1 if (b == 0 or a == b or a * a == q) else 2
            a += 1
        b += 2
    return h


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "cusps":
        H = int(sys.argv[2]) if len(sys.argv) > 2 else 8; ds = fundamental(20000); hs = np.array([classnumber(int(d)) for d in ds])
        for h in range(1, H + 1):
            sel = ds[hs == h]; print(f"h = {h}: {len(sel)} universes with |D| < 20000, largest |D| = {sel.max()}")
        sys.exit()
    for X in [int(float(a)) for a in sys.argv[1:]] or [10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6]:
        ds = fundamental(X); p, hist, pair = separate(ds)
        bach = 3 * math.log(X * X) ** 2
        print(f"|D| < {X:>8}: {len(ds):>7} universes; all told apart by the primes up to {p} (boost time log p = {math.log(p):.2f}); "
              f"hardest pair D = -{pair[0]}, -{pair[1]}; GRH guarantee for the catalogue 3 log^2(X^2) = {bach:.0f}, "
              f"for that pair {3 * math.log(pair[0] * pair[1]) ** 2:.0f}")
