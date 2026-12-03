# The canonical arithmetic universe in dimension n = 8k + 1: PO(II_{n,1})\H^n, II_{n,1} the even unimodular Lorentzian
# lattice (it exists exactly when n = 1 mod 8). Exact volume, cusp count, light's geometric gap, and the cusp's scattering
# coefficient, whose resonances are the zeros of the Riemann zeta function itself (no Dirichlet L-function: discriminant 1).
#   python3 ii_n1.py [n]          (default 217)
import sys
from fractions import Fraction as Fr
from math import log10, lgamma, log
import mpmath as mp
mp.mp.dps = 40
from sympy import bernoulli, factorint

n = int(sys.argv[1]) if len(sys.argv) > 1 else 217; assert n % 8 == 1; m = (n + 1) // 2      # SO(n, 1) is of type D_m
B = lambda j: abs(Fr(int(bernoulli(j).p), int(bernoulli(j).q)))

# Volume (Prasad's formula, all local factors trivial since II_{n,1} is even unimodular; exponents 1, 3, ..., 2m - 3 and
# m - 1):  vol = zeta(m) / 2^(m - 1) * prod_{i < m} |B_2i| / (4i).   Check: n = 9 gives zeta(5)/22,295,347,200, the volume
# of the Coxeter simplex [3^{6,2,1}] (Johnson-Kellerhals-Ratcliffe-Tschantz, 1999).
def vol_rational(n):
    m = (n + 1) // 2; q = Fr(1, 2 ** (m - 1))
    for i in range(1, m): q *= B(2 * i) / (4 * i)
    return q                                                    # vol = zeta(m) * q
assert vol_rational(9) == Fr(1, 22295347200), vol_rational(9)
q17 = vol_rational(17); print(f"check n = 9: vol = zeta(5)/{1 / vol_rational(9)}  (matches the Coxeter simplex value)")
print(f"n = 17: vol = zeta(9) * {q17.numerator} / {q17.denominator};  denominator {factorint(q17.denominator)}")

# Cusps <-> classes of even unimodular positive definite lattices L of rank n - 1 (II_{n,1} = L + U). Mass formula:
# M_N = |B_{N/2}| / N * prod_{i < N/2} |B_2i| / (4i); each class weighs 1/|Aut L| <= 1/2, so #cusps >= 2 M.
def mass(N):
    q = B(N // 2) / N
    for i in range(1, N // 2): q *= B(2 * i) / (4 * i)
    return q
assert mass(24) == Fr(1027637932586061520960267, 129477933340026851560636148613120000000)      # Conway-Sloane, rank 24
lg = lambda f: (lambda a, b: log10(a >> max(a.bit_length() - 60, 0)) + max(a.bit_length() - 60, 0) * log10(2)
               - log10(b >> max(b.bit_length() - 60, 0)) - max(b.bit_length() - 60, 0) * log10(2))(f.numerator, f.denominator)
print(f"mass checks: rank 24 exact (Conway-Sloane); rank 32 = {10 ** lg(mass(32)):.4g}")

vq = vol_rational(n); zm = mp.zeta(m)
print(f"\nn = {n}, m = {m}:  vol PO(II_(n,1))\\H^n = zeta({m}) * (a rational, numerator of {int(vq.numerator.bit_length() * 0.30103) + 1} digits)")
print(f"   log10 vol = {lg(vq) + float(mp.log10(zm)):.2f}   (zeta({m}) - 1 = {float(zm - 1):.2e})")
print(f"   cusps = even unimodular lattices of rank {n - 1}: at least 2 x mass, log10 = {log10(2) + lg(mass(n - 1)):.2f}")
lam = lambda r: r * r
print(f"   continuous spectrum: scalars from ((n-1)/2)^2 = {lam((n - 1) / 2):.0f}, coclosed 1-forms (light) from ((n-3)/2)^2 = {lam((n - 3) / 2):.0f}")
print(f"   light's geometric mass gap (n - 3)/2 = {(n - 3) // 2}: Maxwell is conformal only for n = 3")
# Weyl count of photon modes below omega: N ~ (n - 1) * vol * omega^n * w_n / (2 pi)^n, w_n the unit-ball volume
lw = lambda om: log10(n - 1) + lg(vq) + n * log10(om) + (n / 2) * log10(mp.pi) - lgamma(n / 2 + 1) / log(10) - n * log10(2 * mp.pi)
print(f"   Weyl count of photon modes up to omega = 108 (one above the gap): log10 N ~ {float(lw(108)):.1f}")

# Scattering at a cusp (Langlands' constant term; Gindikin-Karpelevich over Q_p, where II_{n,1} is split, and the real
# rank-one c-function Gamma(s)/Gamma(s + rho) at infinity). Spectral parameter s, eigenvalue rho^2 - s^2, rho = m - 1:
#   C(s) = Gamma(s)/Gamma(s + m - 1) * zeta(s) zeta(s - m + 2) / (zeta(s + 1) zeta(s + m - 1)).
# Consistency test: the functional equation of the Eisenstein series forces C(s) C(-s) = constant.
C = lambda s: mp.gamma(s) / mp.gamma(s + m - 1) * mp.zeta(s) * mp.zeta(s - m + 2) / (mp.zeta(s + 1) * mp.zeta(s + m - 1))
vals = [C(s) * C(-s) for s in (mp.mpc(0.3, 0.7), mp.mpc(-1.7, 2.2), mp.mpc(2.5, -9.1), mp.mpc(0.05, 31.4))]
print(f"\nC(s) C(-s) at four points: {[mp.nstr(v, 12) for v in vals]}")
print(f"   spread {float(max(abs(v - vals[0]) for v in vals) / abs(vals[0])):.1e}  (constant: the formula passes)")
print(f"   |C(it)| / |C(it')| = {mp.nstr(abs(C(mp.mpc(0, 3.3))) / abs(C(mp.mpc(0, 17.9))), 15)}  (unitary up to the constant)")
# residual spectrum: poles of C on (0, rho]. zeta(s)'s pole at s = 1 meets the trivial zero zeta(3 - m) = zeta(-(m - 3)) = 0
print(f"   at s = 1: zeta(3 - m) = zeta({3 - m}) = {mp.zeta(3 - m)}  -> zeta's pole is cancelled: C(1) = {mp.nstr(C(1 + mp.mpf('1e-30')), 8)}")
print(f"   so the only residual mode is the constant (s = rho = {m - 1}); C vanishes at s = 3, 5, ..., {m - 4} (trivial zeros)")
# zeta-resonances: zeros of zeta(s + 1) -> s = rho_zeta - 1; zeros of zeta(s + m - 1) -> s = rho_zeta - (m - 1).
# Ring-down omega = -i(rho - s) (Rindler temperature 1/2pi, as in the 3 + 1 stitch): decay rates under RH
print(f"   zeta zeros ring the cusp twice: s = rho_zeta - 1 and s = rho_zeta - {m - 1};  RH <=> decay rates exactly "
      f"{m - 1} + 1/2 = {m - 0.5} and {m - 1} + {m - 1.5} = {2 * m - 2.5}")
for g in [mp.zetazero(k).imag for k in (1, 2, 3)]:
    r = lambda s0: float(abs(C(s0 + mp.mpf('1e-12'))) / abs(C(s0 + mp.mpf('1e-6'))))
    print(f"     gamma = {float(g):.6f}:  |C(s0 + 1e-12)| / |C(s0 + 1e-6)| = {r(mp.mpc(-0.5, g)):.3g} at s0 = -1/2 + i gamma, "
          f"{r(mp.mpc(-(m - 1.5), g)):.3g} at s0 = -{m - 1.5} + i gamma  (1e6: simple poles)")
