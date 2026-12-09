# The anomaly of a twisting group, restricted to each of its cyclic subgroups (used by twist_anomaly_s4.py and
# twist_anomaly_level8.py). Restricted to <g>, a twist gives each Weyl fermion a charge. With rho(-1) = (-1)^F the
# symmetry type is Spin x Z_n when -1 is not in <g>, and Spin x_Z2 Z_n when it is. The anomaly of the whole group
# restricts to every subgroup (Davighi and Lohitsiri, SciPost Phys. 10, 074 (2021), section 2), so each cyclic
# subgroup gives a necessary condition. Two methods for the pure anomaly:
#   (1) Hsieh's closed forms (arXiv:1808.02881, eqs. (1.2) and (1.3)). For Spin x Z_n:
#       (n^2 + 3n + 2) sum s^3 = 0 mod 6n and 2 sum s = 0 mod n.
#       For Spin x_Z2 Z_2m, with odd charges mod 2m:
#       (2m^2 + m + 1) sum s^3 - (m + 3) sum s = 0 mod 48m and m sum s^3 + sum s = 0 mod 2m.
#   (2) Eta invariants, xi = (eta + h)/2 mod 1, from the equivariant index theorem, on explicit spin 5-manifolds:
#       the lens spaces S^5/Z_N, the lens-space bundles S(H^k1 + H^k2)/Z_N over S^2, and S^1 x K3, with every
#       holonomy in <g, -1> whose lift is consistent.
# Mixed anomalies with SU(3) x SU(2) x U(1) (no quotient; the U(1) charge is 6Y) use eta invariants on:
#   S^1 x S^4 with a unit SU(3) or SU(2) instanton;
#   S^1 x S^2 x S^2 with hypercharge flux (1, 1);
#   S^3/Z_N x S^2 with unit flux.
from fractions import Fraction
from math import gcd, lcm
import itertools
import numpy as np

# Standard Model fields: (colour dimension, isospin dimension, 6Y); None is a gauge singlet
FIELDS = dict(Q=(3, 2, 1), uc=(3, 1, -4), dc=(3, 1, 2), L=(1, 2, -3), ec=(1, 1, 6), nc=(1, 1, 0))
PAIRS = [('pure', 'pure'), ('SU3', 'S1xS4'), ('SU2', 'S1xS4'), ('S1xS2xS2', 'S1xS2xS2'), ('L3xS2', 'L3xS2')]


def frac(x):
    y = x % 1.0
    return 0.0 if min(y, 1 - y) < 1e-8 else y


def fr(x):
    return str(Fraction(frac(x)).limit_denominator(1000))


class Twisting:
    """A finite quotient of SL(2, O) with its twists: E, mul, where (element -> class index), the twists' characters
    by name, the identity I and the element M1 = -1."""

    def __init__(self, E, mul, where, chars, dims, I, M1):
        self.E, self.mul, self.where, self.I, self.M1 = E, mul, where, I, M1
        self.names = list(chars)
        self.ch = {nm: np.asarray(c) for nm, c in chars.items()}
        self.dim = dict(dims)
        self.inv = {g: next(h for h in E if mul(g, h) == I) for g in E}
        self._charges = {}

    def powers(self, h, n):
        out = [self.I]
        for _ in range(n):
            out.append(self.mul(out[-1], h))
        return out

    def order(self, h):
        n, p = 1, h
        while p != self.I:
            n, p = n + 1, self.mul(p, h)
        return n

    def charges(self, nm, g):
        """The charges c in [0, n) of the eigenvalues exp(2 pi i c/n) of rho(g), with multiplicity."""
        if (nm, g) not in self._charges:
            n = self.order(g)
            P = self.powers(g, n)
            out = []
            for c in range(n):
                m = sum(self.ch[nm][self.where[P[j]]] * np.exp(-2j * np.pi * j * c / n) for j in range(n)) / n
                assert abs(m.imag) < 1e-9 and abs(m.real - round(m.real)) < 1e-9
                out += [c] * int(round(m.real))
            self._charges[(nm, g)] = out
        return self._charges[(nm, g)]

    def subgroup(self, g):
        return frozenset(self.powers(g, self.order(g))[:-1])

    def conj_class(self, H):
        return frozenset(frozenset(self.mul(self.mul(x, h), self.inv[x]) for h in H) for x in self.E)

    def cyclic_classes(self):
        """One generator for each conjugacy class of cyclic subgroups, with the size of the class."""
        seen, out = set(), []
        for g in sorted(self.E, key=lambda g: (self.order(g), g)):
            H = self.subgroup(g)
            if H in seen:
                continue
            cl = self.conj_class(H)
            seen |= cl
            out.append((g, len(cl)))
        return out

    def hsieh_sums(self, g):
        n = self.order(g)
        twisted = self.M1 in self.powers(g, n)
        return n, twisted, {nm: (sum(self.charges(nm, g)), sum(c ** 3 for c in self.charges(nm, g)))
                            for nm in self.names}

    @staticmethod
    def hsieh_pass(n, twisted, ds1, ds3):
        if twisted:
            m = n // 2
            return ((2 * m * m + m + 1) * ds3 - (m + 3) * ds1) % (48 * m) == 0 and (m * ds3 + ds1) % (2 * m) == 0
        return ((n * n + 3 * n + 2) * ds3) % (6 * n) == 0 and (2 * ds1) % n == 0

    def hsieh_content(self, g, counts):
        """Does a content (twist name -> number of Weyl fermions) pass Hsieh's conditions on <g>?"""
        n, twisted, d = self.hsieh_sums(g)
        ds1 = sum(c * d[nm][0] for nm, c in counts.items())
        ds3 = sum(c * d[nm][1] for nm, c in counts.items())
        return self.hsieh_pass(n, twisted, ds1, ds3)

    # ---- eta invariants: each background gives a vector of xi over the twists
    def _sum(self, P, N, nu):
        C = np.array([[self.ch[nm][self.where[P[j]]] for j in range(1, N)] for nm in self.names])
        v = C @ nu / N
        assert np.abs(v.imag).max() < 1e-8
        return v.real

    def xi_lens(self, N, a, h):
        """S^(2k-1)/Z_N, the generator rotating C^k by exp(2 pi i a_j/N), holonomy h (None if the lift fails)."""
        P = self.powers(h, N)
        if P[N] != (self.I if sum(a) % 2 == 0 else self.M1):
            return None
        nu = np.array([np.prod([-0.5j / np.sin(np.pi * j * aj / N) for aj in a]) for j in range(1, N)])
        return self._sum(P, N, nu)

    def xi_bundle(self, N, kk, a, h):
        """S(H^k1 + H^k2)/Z_N over S^2 (spin when k1 + k2 is even), holonomy h."""
        P = self.powers(h, N)
        if P[N] != (self.I if sum(a) % 2 == 0 else self.M1) or sum(kk) % 2:
            return None
        nu = []
        for j in range(1, N):
            t0, t1 = np.pi * j * a[0] / N, np.pi * j * a[1] / N
            nu.append((-0.5j / np.sin(t0)) * (-0.5j / np.sin(t1)) * 0.5j * (kk[0] / np.tan(t0) + kk[1] / np.tan(t1)))
        return self._sum(P, N, np.array(nu))

    def xi_circle(self, h):
        n = self.order(h)
        return np.array([sum(0.5 - c / n for c in self.charges(nm, h)) for nm in self.names])

    def backgrounds(self, g, Nmax=8, kmax=2):
        """Per kind, a matrix of per-twist xi over the backgrounds for <g> (holonomies in <g, -1>)."""
        n = self.order(g)
        H = sorted(set(self.powers(g, n)) | {self.mul(self.M1, x) for x in self.powers(g, n)})
        out = {k: [] for k in ('pure', 'S1xS4', 'S1xS2xS2', 'L3xS2')}
        for h in H:
            for N in range(2, Nmax + 1):
                units = [x for x in range(1, N) if gcd(x, N) == 1]
                for a in itertools.combinations_with_replacement(units, 3):
                    v = self.xi_lens(N, a, h)
                    if v is not None:
                        out['pure'].append(v)
                for a in itertools.combinations_with_replacement(units, 2):
                    for kk in itertools.product(range(-kmax, kmax + 1), repeat=2):
                        v = self.xi_bundle(N, kk, a, h)
                        if v is not None:
                            out['pure'].append(v)
                    v = self.xi_lens(N, a, h)
                    if v is not None:
                        out['L3xS2'].append(v)
            vc = self.xi_circle(h)
            out['pure'].append(2 * vc)     # S^1 x K3: the Dirac index of K3 is 2
            out['S1xS4'].append(vc)
            out['S1xS2xS2'].append(vc)
        return {k: np.array(v) for k, v in out.items()}

    def weights(self, content):
        """content: list of (twist, field or None). Per kind of background, the integer weight of each twist."""
        W = {k: np.zeros(len(self.names)) for k in ('pure', 'SU3', 'SU2', 'S1xS2xS2', 'L3xS2')}
        for nm, f in content:
            d3, d2, q = FIELDS[f] if f else (1, 1, 0)
            i = self.names.index(nm)
            W['pure'][i] += d3 * d2
            W['SU3'][i] += d2 if d3 == 3 else 0
            W['SU2'][i] += d3 if d2 == 2 else 0
            W['S1xS2xS2'][i] += q * q * d3 * d2
            W['L3xS2'][i] += q * d3 * d2
        return W

    def failures(self, content, BG):
        """Per class and kind of background where some xi is nonzero, the order of the values seen in Q/Z."""
        W = self.weights(content)
        out = {}
        for cl, bg in BG.items():
            for wk, bk in PAIRS:
                o = lcm(*[Fraction(frac(x)).limit_denominator(1000).denominator for x in bg[bk] @ W[wk]])
                if o > 1:
                    out[(cl, wk)] = o
        return out

    def pure_counts(self, content):
        counts = {nm: 0 for nm in self.names}
        for nm, f in content:
            d3, d2, _ = FIELDS[f] if f else (1, 1, 0)
            counts[nm] += d3 * d2
        return counts
