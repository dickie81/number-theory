# Does the deepest point minimise energy? Theta functions over the universe (numerical).
#
# A point P = (z, t) of H^3 is the binary Hermitian form S_P(u, v) = |u - z v|^2 / t + t |v|^2 of determinant 1 on
# O_d^2, and its theta function Theta_P(alpha) = sum over (u, v) in O_d^2 of exp(-pi alpha S_P(u, v)) is a function on
# the universe, invariant under GL(2, O_d) and under complex conjugation. Poisson summation over the quaternary lattice
# (covolume |d_K|/4) gives Theta_P(alpha) = 4/(|d_K| alpha^2) Theta_P(4/(|d_K| alpha)), since the dual form S_P^-1 is
# the mirror image of P up to GL(2, O_d); so alpha and 4/(|d_K| alpha) are the same problem, and alpha_0 = 2/sqrt|d_K|
# is self-dual. As alpha grows, Theta_P - 1 is led by exp(-pi alpha m), m the least value of S_P, so the limit is
# the extreme form, the deepest point E_d of desert_points.py (Perron, Oppenheim). For the plane Montgomery proved that
# the hexagonal lattice, the point omega of the modular curve, minimises theta at every alpha (Glasgow Math. J. 30
# (1988) 75-85), and so every completely monotone energy, Epstein's zeta included. In rank 4 Sarnak and Strombergsson
# proved D4 a strict local minimum of theta at every alpha among all lattices of the same covolume, and conjectured
# that it is the least (Invent. Math. 165 (2006), section 5, Proposition 2); that is open. Every point of the universe
# gives a lattice of covolume |d_K|/4, so for the eight d other than 7, where E_d is D4, E_d is provably a strict
# local minimum on the universe at every alpha, and its global minimality would follow from their conjecture; at
# d = 7, where K is A2 + A2, the question is outside it. The question here, for the nine: is E_d the least point of
# Theta_P(alpha) over the whole universe at every alpha?
#   Search. Every point has an image at height t >= t(E_d) (E_d is the deepest point) with z in the parallelogram
#   spanned by 1 and the generator w of O_d, its best chart; there its least value is m = 1/t. It has at least as many
#   minimal vectors as O_d has units, so Theta_P(a) >= 1 + units exp(-pi a / t), and it can beat E_d only if
#   t <= T = pi a / log(units / (Theta_E(a) - 1)), with a the larger of alpha and 4/(|d_K| alpha). For each d and alpha
#   the script evaluates Theta on a grid of the region t(E_d) <= t <= T (spacing h = min(1/8, t(E_d)/3) in z, five
#   heights), refines the best 24 grid points by Nelder-Mead, and asserts that nothing found lies below Theta(E_d)
#   and that the least point found has the value of E_d and is itself a deepest point: its least value m (at most
#   1/t(E_d), with equality exactly at the deepest points) agrees with 1/t(E_d) to 1e-4, the search's precision, so
#   to that precision it is E_d or its mirror image, by the uniqueness quoted in desert_points.py; Theta does not
#   tell those two apart. The search finds it without being told where it is. It also checks the inversion formula
#   at a generic point, as a test of the summation, and that the eight D4 points give the same values.
#   Truncation: for each v with pi alpha t|v|^2 <= CUT, u runs over every lattice point with pi alpha |u - zv|^2 / t
#   <= CUT, so each omitted term is below exp(-CUT) = 1e-20.
# Result: for all nine fields and alpha = alpha_0, alpha_0/sqrt 2, alpha_0/2 and alpha_0/4 (equivalently sqrt 2, 2 and
# 4 times alpha_0), the least value found is Theta(E_d), at E_d or its mirror image. Many deep points come within a
# fraction of a per cent (for d = 67 and 163 a grid twice as coarse stops at one of them), so the grid has to be fine.
# A reviewer's independent search (theta to machine precision on grids 6 to 17 times finer, quasi-Newton refinement
# and random starts) agrees at these alpha, and for d = 7 and 11 also at alpha_0/1.5 and alpha_0/3. The eight D4
# points give one and the same function of alpha/alpha_0, as they should. In Q(sqrt -7) the least points are K and its
# mirror image, and not the corner [2, -1, 2] of the modular plane, which has as large a stabiliser as K in
# PGL(2, O_7) (desert_points.py, section 5) and a larger theta. Far below alpha_0/4 a direct comparison in double
# precision decides nothing, since Theta is then 4/(|d_K| alpha^2) times 1 + O(1e-14): compare at the dual alpha, with
# Theta - 1 summed directly.
# What it is: a numerical global search over a three-dimensional region at finitely many alpha, not a proof. If E_d
# minimises Theta at every alpha, it minimises every energy sum of f(S_P(x)) over x != 0 with f completely monotone in
# the squared length; with the opposite sign such an energy would have its maximum there, and it runs off to the cusp.
# Requires numpy and scipy. Run: python3 desert_theta.py (about two minutes).
import numpy as np
from scipy.optimize import minimize

CUT = 46.0
# E_d = (a, c, b) with b complex, as in desert_points.py
E = {1: (2, 2, -1 - 1j), 2: (2, 2, -1 - np.sqrt(2) * 1j), 3: (3, 3, -1 - (1 + 1j * np.sqrt(3)) / 2),
     7: (7, 7, -5 + 3 * (1 + 1j * np.sqrt(7)) / 2), 11: (11, 11, -3 - 5 * (1 + 1j * np.sqrt(11)) / 2),
     19: (19, 38, -6 + 12 * (1 + 1j * np.sqrt(19)) / 2), 43: (43, 258, -16 + 32 * (1 + 1j * np.sqrt(43)) / 2),
     67: (67, 402, 20j * np.sqrt(67)), 163: (163, 326, 18j * np.sqrt(163))}
DISC = {1: 4, 2: 8, 3: 3, 7: 7, 11: 11, 19: 19, 43: 43, 67: 67, 163: 163}


def generator(d):
    return (1 + 1j * np.sqrt(d)) / 2 if d % 4 == 3 else 1j * np.sqrt(d)


def ball(r, w):
    """Every lattice point x + y w with |x + y w| <= r."""
    ny = int(np.ceil(r / w.imag)) + 1
    nx = int(np.ceil(r)) + ny + 2
    X, Y = np.meshgrid(np.arange(-nx, nx + 1), np.arange(-ny, ny + 1), indexing='ij')
    P = (X + Y * w).ravel()
    return P[np.abs(P) <= r]


def rounded(c, w):
    """A lattice point within |w| of each c (rounding in the basis 1, w)."""
    y = np.round(c.imag / w.imag)
    return np.round(c.real - y * w.real) + y * w


def theta(z, t, alpha, w):
    B = CUT / (np.pi * alpha)
    V = ball(np.sqrt(B / t), w)
    U = ball(np.sqrt(B * t) + abs(w), w)          # |u - zv| <= sqrt(B t) and |zv - rounded(zv)| <= |w|
    C = z * V
    S = np.abs(rounded(C, w)[:, None] + U[None, :] - C[:, None]) ** 2 / t + t * np.abs(V)[:, None] ** 2
    return float(np.exp(-np.pi * alpha * S[S <= B]).sum())


def least(z, t, w):
    """The least value of S_P over nonzero (u, v) in O_d^2. S_P(1, 0) = 1/t, while S_P(u, v) >= t |v|^2 and
    S_P(u, v) >= |u - zv|^2 / t, so only |v| <= 1/t and |u - zv| <= 1 can do better."""
    V = ball(1 / t, w)
    U = ball(1 + abs(w), w)
    C = z * V
    S = np.abs(rounded(C, w)[:, None] + U[None, :] - C[:, None]) ** 2 / t + t * np.abs(V)[:, None] ** 2
    S[(V == 0)[:, None] & (U == 0)[None, :]] = np.inf
    return float(S.min())


def point(form):
    a, c, b = form
    D = a * c - abs(b) ** 2
    return -b / a, np.sqrt(D) / a                   # S(u, v) / sqrt D = |u + b v/a|^2 a/sqrt D + (sqrt D / a)|v|^2


def search(d, alpha):
    """The least value of Theta(alpha) found over the universe. By inversion alpha and 4/(|d_K| alpha) have the same
    least points; take the larger, a. A point whose least value is m has at least as many minimal vectors as O_d has
    units, so Theta(a) >= 1 + units exp(-pi a m), and it can beat E_d only if its height 1/m in its best chart is at
    most T = pi a / log(units / (Theta_E(a) - 1)). So the search runs over t(E_d) <= t <= T."""
    w = generator(d)
    zE, tE = point(E[d])
    fE = theta(zE, tE, alpha, w)
    a = max(alpha, 4 / (DISC[d] * alpha))
    units = {1: 4, 3: 6}.get(d, 2)
    T = np.pi * a / np.log(units / (theta(zE, tE, a, w) - 1))
    assert tE <= T
    def f(p):
        return theta(p[0] + 1j * p[1], min(max(p[2], 0.98 * tE), 3.0), alpha, w)
    h = min(1 / 8, tE / 3)
    nx, ny = int(np.ceil(1 / h)), int(np.ceil(w.imag / h))
    grid = []
    for x in np.arange(nx) / nx:
        for y in np.arange(ny) / ny:
            for t in tE * (T / tE) ** (np.arange(5) / 4):
                z = x + y * w
                grid.append((f((z.real, z.imag, t)), z.real, z.imag, t))
    grid.sort()
    best = min(grid)
    for g in grid[:24]:
        r = minimize(f, g[1:], method='Nelder-Mead', options={'xatol': 1e-8, 'fatol': 1e-13, 'maxiter': 4000})
        best = min(best, (float(r.fun), *r.x))
    return fE, best, tE, T


def main():
    rng, d4 = np.random.default_rng(7), {}
    print("Theta_P(alpha) over each universe: the least value found against Theta at the deepest point E_d")
    for d in E:
        w = generator(d)
        z, t = complex(*rng.uniform(0, 1, 2)), rng.uniform(0.5, 1.2)
        a = rng.uniform(0.2, 1.0)
        lhs, rhs = theta(z, t, a, w), 4 / (DISC[d] * a * a) * theta(z, t, 4 / (DISC[d] * a), w)
        assert abs(lhs - rhs) < 1e-11 * lhs                     # Poisson summation: a test of the truncation
        a0 = 2 / np.sqrt(DISC[d])
        for alpha in (a0, a0 / np.sqrt(2), a0 / 2, a0 / 4):
            fE, best, tE, T = search(d, alpha)
            ok = best[0] >= fE * (1 - 1e-12)
            tb = min(max(best[3], 0.98 * tE), 3.0)
            deep = abs(least(best[1] + 1j * best[2], tb, w) * tE - 1) < 1e-4          # m = 1/t(E_d): a deepest point
            at_E = abs(best[0] - fE) < 1e-10 * fE and abs(tb - tE) < 1e-4 and deep
            assert ok and at_E
            if d != 7:
                d4.setdefault(round(a0 / alpha, 6), []).append(fE)
            print(f"  d = {d:2}, alpha = {alpha:.4f}: Theta(E_d) = {fE:.12f}, least found {best[0]:.12f} "
                  f"at z = {best[1]:+.4f}{best[2]:+.4f}i, t = {best[3]:.4f} (t(E_d) = {tE:.4f})")
    assert all(max(v) - min(v) < 1e-10 * min(v) and len(v) == 8 for v in d4.values())
    w = generator(7)
    zK, tK = point(E[7])
    zw, tw = point((2, 2, -1))
    gaps = [theta(zw, tw, a, w) - theta(zK, tK, a, w) for a in (0.2, 0.4, 0.756, 1.5)]
    assert all(g > 0 for g in gaps)
    print(f"  Q(sqrt -7): Theta([2, -1, 2]) - Theta(K) at alpha = 0.2, 0.4, 0.756, 1.5: "
          f"{', '.join(f'{g:.3e}' for g in gaps)}")
    print("so at every alpha tested the least value of Theta over each universe is at its deepest point E_d, or at"
          " its mirror image.")


if __name__ == '__main__':
    main()
