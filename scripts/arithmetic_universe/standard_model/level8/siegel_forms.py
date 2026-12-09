# The couplings of the spin reading at level 8: weight-0 harmonic multiplets of SL(2, Z/8), built from Siegel units.
# For a in (1/8)Z^2 not in Z^2 the Siegel function g_a (Kubert and Lang, Modular Units, ch. 2) is holomorphic on H
# without zeros, so F_a = log|g_a| is harmonic. It is invariant under Gamma(8), F_a(gamma tau) = F_{a gamma}(tau) for
# a row vector a (checked numerically below), and it grows linearly at the cusps. Up to normalisation it is the value
# at s = 1 of an Eisenstein series of level 8, by Kronecker's second limit formula. With
#   log|g_a(tau)| = -pi Im(tau) B_2(a_1) + log|1 - q_z| + sum_{n >= 1} (log|1 - q^n q_z| + log|1 - q^n / q_z|),
#   q_z = exp(2 pi i (a_1 tau + a_2)), 0 <= a_1 < 1, B_2(x) = x^2 - x + 1/6,
# and v a vector of an even irrep r fixed by T, the multiplet
#   Y(tau) = sum over the 24 points +-(c, d) primitive mod 8 of r(h)^(-1) v F_{(c, d)/8}(tau),
# with h any element of SL(2, Z/8) whose bottom row is (c, d), satisfies Y(gamma tau) = r(gamma) Y(tau).
# So the multiplets of type r number dim r^T (Frobenius reciprocity on the cusps of Gamma(8)): 24 functions in all,
# in the six even irreps 1, 2+:04, 3+:026, 6+:012467, 6+:013457 and 6+:023456.
# Coupling structures psi_a psi^c_b H Y then satisfy M(gamma tau) = chi_H(gamma)^(-1) rho_a^(-T) M(tau) rho_b^(-1),
# the law of level8_eis.mass_terms at weight 0.
#   python3 siegel_forms.py    (self-test, a few seconds)
import os
import sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mpmath as mp  # noqa: E402
import level8_eis as L8  # noqa: E402

N = 8
NT = np.arange(1, 30)[:, None]


def _points():
    pts, seen = [], set()
    for c in range(N):
        for d in range(N):
            if c % 2 == 0 and d % 2 == 0:
                continue
            key = min((c, d), ((-c) % N, (-d) % N))
            if key not in seen:
                seen.add(key)
                pts.append(((c, d), next(g for g in L8.ELEMS if g[2] == c and g[3] == d)))
    return pts


PTS = _points()
A1 = np.array([c for (c, d), _ in PTS], float) / N
A2 = np.array([d for (c, d), _ in PTS], float) / N
assert len(PTS) == 24


def siegel_logs(tau):
    """log|g_{(c,d)/8}(tau)| at the 24 points; the series is accurate to 1e-15 for Im tau >= 0.6."""
    q = np.exp(2j * np.pi * tau)
    qz = np.exp(2j * np.pi * (A1 * tau + A2))
    qn = q ** NT
    s = -np.pi * tau.imag * (A1 * A1 - A1 + 1 / 6) + np.log(np.abs(1 - qz))
    return s + np.log(np.abs(1 - qn * qz)).sum(0) + np.log(np.abs(1 - qn / qz)).sum(0)


def npmat(M):
    return np.array([[complex(M[i, j]) for j in range(M.cols)] for i in range(M.rows)])


class Harmonic:
    """The multiplet of type label built from the T-fixed basis vector e_j0: Y(tau) = siegel_logs(tau) @ W."""

    def __init__(self, label, j0):
        R = L8.irrep(label)
        self.label, self.j0, self.dim, self.texp = label, j0, R['dim'], R['texp']
        self.W = np.array([npmat(L8.rho(label, h)).conj().T[:, j0] for _, h in PTS])

    def __call__(self, tau):
        return siegel_logs(tau) @ self.W


def multiplets():
    out = []
    for lab in L8.labels():
        R = L8.irrep(lab)
        if R['parity'] == 1:
            out += [Harmonic(lab, j) for j, m in enumerate(R['texp']) if m == 0]
    return out


_H = None


class Structure:
    """One coupling structure: M_ab(tau) = sum_j t[a, b, j] Y_j(tau) = sum_p siegel_logs(tau)_p K[p, a, b]."""

    def __init__(self, h, t):
        self.h, self.t = h, t
        self.K = np.einsum('abj,pj->pab', t, h.W)

    def __call__(self, tau):
        return np.einsum('p,pab->ab', siegel_logs(tau), self.K)


def structures(ra, rb, rH='1+:0', symmetric=False):
    """Coupling structures psi_a (ra) psi^c_b (rb) H (rH) Y, Y a weight-0 harmonic multiplet; for a Majorana mass
    or the Weinberg operator (ra = rb) symmetric=True keeps an independent set of symmetrised structures."""
    global _H
    if _H is None:
        _H = multiplets()
    da, db = L8.irrep(ra)['dim'], L8.irrep(rb)['dim']
    out = []
    for h in _H:
        tens = []
        for flat in L8.invariant_tensors([ra, rb, rH, h.label]):
            t = np.array([complex(x) for x in flat]).reshape(da, db, h.dim)
            tens.append((t + t.transpose(1, 0, 2)) / 2 if symmetric else t)
        if symmetric:
            keep, rows = [], []
            for t in tens:
                if np.linalg.matrix_rank(np.array(rows + [t.ravel()]), tol=1e-9) > len(rows):
                    rows.append(t.ravel())
                    keep.append(t)
            tens = keep
        out += [Structure(h, t) for t in tens]
    return out


def stack(structs):
    """The structures' K tensors stacked, (n, 24, d_a, d_b), for fast evaluation of sum_k c_k M_k(tau)."""
    return np.array([s.K for s in structs])


def selftest():
    mp.mp.dps = 20
    rng = np.random.default_rng(0)
    # the convention log|g_a(gamma tau)| = log|g_{a gamma}(tau)| with a a row vector, against a direct sum to n = 80
    def direct(a1, a2, tau):
        a1, a2 = a1 % 1.0, a2 % 1.0
        q, qz = np.exp(2j * np.pi * tau), np.exp(2j * np.pi * (a1 * tau + a2))
        s = -np.pi * tau.imag * (a1 * a1 - a1 + 1 / 6) + np.log(abs(1 - qz))
        return s + sum(np.log(abs(1 - q ** n * qz)) + np.log(abs(1 - q ** n / qz)) for n in range(1, 80))
    T = np.array([[1, 1], [0, 1]])
    worst = 0
    for _ in range(20):
        tau = complex(rng.uniform(-.5, .5), rng.uniform(0.9, 2.0))
        a = rng.integers(0, 8, 2) / 8
        if not a.any():
            continue
        worst = max(worst, abs(direct(*a, tau + 1) - direct(*(a @ T), tau)))
        worst = max(worst, abs(direct(*a, -1 / tau) - direct(a[1], -a[0], tau)))
        worst = max(worst, np.abs(siegel_logs(tau) - [direct(c / 8, d / 8, tau) for (c, d), _ in PTS]).max())
    assert worst < 1e-12, worst
    H = multiplets()
    assert sorted((h.label, h.j0) for h in H) == sorted(
        [('1+:0', 0), ('2+:04', 0), ('3+:026', 0), ('6+:012467', 0), ('6+:013457', 0), ('6+:023456', 0)])
    assert sum(h.dim for h in H) == 24
    S8 = [[0, -1], [1, 0]]
    worst = 0
    for h in H:
        for _ in range(4):
            tau = complex(rng.uniform(-.5, .5), rng.uniform(1.0, 2.0))
            Y = h(tau)
            for G, gt in ((S8, -1 / tau), ([[1, 1], [0, 1]], tau + 1)):
                worst = max(worst, np.abs(h(gt) - npmat(L8.rho(h.label, G)) @ Y).max() / np.abs(Y).max())
    assert worst < 1e-12, worst
    # each multiplet is nonzero; their irreps are distinct, so the span has dimension 24
    assert all(np.abs(h(2j)).max() > 0.3 for h in H)
    assert len({h.label for h in H}) == len(H)
    print(f"siegel_forms: 24 harmonic functions in 6 multiplets ({', '.join(h.label for h in H)}); "
          f"S and T laws hold to {worst:.1e}")


if __name__ == '__main__':
    selftest()
