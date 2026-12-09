# Which observers hear the Riemann zeros?
#
# lorentz.py: an observer with 4-velocity p sees the lattice light rays with energies E = -p . l, and
#   D_p(s) = sum_l E^-s = 2^(s/2) Z_P(s) / (4 zeta(s) L(s, chi)),      chi the character mod 4,
# so a zero rho of zeta or of L(., chi) is heard with amplitude proportional to Z_P(rho). Here the observer moves with
# rational velocity: p = n / sqrt N for a primitive integer vector n = (t, x, y, z), t^2 - x^2 - y^2 - z^2 = N. Then
#   E = Q_n(v) / sqrt N,    Q_n(v) = A |v1|^2 + C |v2|^2 + b1 Re(v1 conj v2) + b2 Im(v1 conj v2),   v in Z[i]^2,
# an integral quaternary form of determinant N^2 / 4 (A = t - x, C = t + y, b1 = t - x + y - z, b2 = t - x + y + z), and
# sum_v Q_n(v)^-s is the L-series of its theta series theta_n, a modular form of weight 2 for Gamma_0(L) with trivial
# character, L the level of Q_n (2N, or N when t, x, y, z are all odd: asserted in the scan). The Eisenstein part with
# trivial character, a combination of E2(tau) - d E2(d tau), d | L, has L-series zeta(s) zeta(s - 1) times a Dirichlet
# polynomial and vanishes at the zeros of zeta. Whatever is left (cusp forms, and the Eisenstein series with the character
# chi) is what lets the observer hear the Riemann zeros. If the rest is one newform f, old copies f(d tau) included, then
# for every zero rho of zeta
#   residue of D_p at rho = N^(rho/2) P(rho) L(f, rho) / (4 zeta'(rho) L(rho, chi)),     P(s) = sum_d c_d d^-s,
# with L(f, s) the L-function of an elliptic curve, or more generally of a newform of weight 2 (an abelian variety when its
# coefficients are not rational). L(f, rho) is a value on Re s = 1/2, the edge of the critical strip 1/2 < Re s < 3/2 of
# L(f, s), whose centre is s = 1. By the functional equation it is a nonzero factor (from Gamma(s) and N_f^s) times
# L(f, 2 - rho), and L(f, s) has no zeros on Re s = 3/2 (Jacquet-Shalika), so L(f, rho) is never 0. If the rest is
# sum_d c_d E_chi(d tau), E_chi = sum chi(m) sigma(m) q^m the Eisenstein series with chi, then for every zero rho of zeta
#   residue of D_p at rho = N^(rho/2) c(rho) L(rho - 1, chi) / (4 zeta'(rho)),     c(s) = sum_d c_d d^-s.
#   python3 observers.py [Nmax] [M]   1. table of the observers of norm N <= Nmax (default 16; theta coefficients to >= M = 1500);
#                                     2. the formula checked for six observers against L(E, rho) computed from the curve;
#                                     3. a scan of all observers with N <= 80.
# Every primitive integer timelike vector is equivalent under the integer Lorentz group to exactly one in Vinberg's chamber
# x >= y >= z >= 0, t >= x + y + z, so the list is complete. mpmath works at 40 digits (the zeta zeros are re-polished at 40
# digits; the zeros of L(s, chi), used only in part 1's L columns, keep lorentz.zeros' 34 digits).
#
# What is proved. Sturm's bound: a modular form of weight 2 for Gamma_0(L) whose coefficients 0..B vanish is 0, where
# B = [SL(2, Z) : Gamma_0(L)] / 6 rounded down. Each identity below is solved and checked in exact rational arithmetic on the
# coefficients 0..K, K = B + 1 (0..1500 in part 2), so it is an identity of modular forms:
#   - deaf: theta_n lies in the span of E2(tau) - d E2(d tau), d | L (and when it does not, the observer is not deaf);
#   - one curve E: theta_n = sum_d alpha_d (E2(tau) - d E2(d tau)) + sum_(d | L/N_E) c_d f_E(d tau), f_E the newform of E, of
#     conductor N_E | L, its a_p counted from a Weierstrass model (fe_check confirms the model's conductor numerically);
#   - the chi term alone: the same with E_chi(d tau), d | L/16, in place of f_E;
#   - "several": at least three of the T_m theta_n, (m, L) = 1, are linearly independent, so theta_n has at least two
#     eigenforms of the Hecke operators beyond the Eisenstein series with trivial character.
# What is computed. The Hecke module of theta_n, spanned by all T_m theta_n with (m, L) = 1, is taken to be the span of those
# with m <= p m', where m' is the largest m that enlarged the span and p (at least 5) the largest of the primes used below.
# For the least primes p prime to L (two, or more until a combination of the T_p has distinct eigenvalues on it) the span is
# checked exactly to be T_p-stable, and the eigen-systems come from the exact characteristic polynomial: a rational root
# gives an eigenform, a rational combination of the T_m theta_n, which is matched exactly with sum_d c_d f_E(d tau) for a
# curve E of the table (or with sum_d c_d E_chi(d tau)); an irreducible factor of degree k >= 2 with real roots gives k
# conjugate newforms with non-rational coefficients. So the presence of a curve, of the chi term or of a non-rational newform
# is proved; their absence, and with it the split of the observers by the newforms they contain, rests on the span being the
# whole module.
# An earlier version decided deafness by (T_q - 1 - q) theta_n = 0. That is a proof only when psi(q) != 1 for every primitive
# character psi != 1 with cond(psi)^2 | L. For q prime to L the kernel of T_q - 1 - q on M_2(Gamma_0(L)) is spanned by the
# E2(tau) - d E2(d tau) and by the E_psi(d tau) with psi(q) = 1 and cond(psi)^2 d | L, where
# E_psi = sum_m sum_(k | m) psi(m / k) conj(psi(k)) k q^m (E_chi for psi = chi); a cusp form has |a_q| <= 2 sqrt q < 1 + q.
# With q = 5 and 16 | L it misses E_chi; no single q works when 64 | L or 144 | L. So the span is now tested directly.
import sys, math, time
from fractions import Fraction
from functools import lru_cache
import numpy as np, mpmath as mp, sympy as sp
from lorentz import zeros, CHI

mp.mp.dps = 40


def zeros40(which, tmax):
    """lorentz.zeros, with mpmath put back to 40 digits after it (zeros() sets the working precision itself); the zeros
    of zeta are polished at 40 digits."""
    zs = zeros(which, tmax); mp.mp.dps = 40
    return [mp.findroot(mp.siegelz, mp.mpf(z)) for z in zs] if which == "zeta" else [mp.mpf(z) for z in zs]


def chamber(N):
    out = []
    for x in range(0, N + 2):
        for y in range(0, x + 1):
            for z in range(0, y + 1):
                if 2 * (x * y + y * z + z * x) > N: continue
                t2 = N + x * x + y * y + z * z; t = math.isqrt(t2)
                if t * t == t2 and t >= x + y + z and math.gcd(math.gcd(t, x), math.gcd(y, z)) == 1: out.append((t, x, y, z))
    return out


def form(n):
    t, x, y, z = n; return t - x, t + y, t - x + y - z, t - x + y + z                    # A, C, b1, b2


def level_of(A, C, b1, b2):
    """The level of the quaternary form: the least L with L H^-1 integral with even diagonal, H = 2 Gram."""
    Hi = sp.Matrix([[2 * A, 0, b1, -b2], [0, 2 * A, b2, b1], [b1, b2, 2 * C, 0], [-b2, b1, 0, 2 * C]]).inv(); L = 1   # coordinates Re v1, Im v1, Re v2, Im v2
    for i in range(4):
        for j in range(4):
            q = sp.Rational(Hi[i, j]); need = int(q.q) * (2 if i == j and q.p % 2 else 1); L = L * need // math.gcd(L, need)
    return L


def level(n): return level_of(*form(n))


def genus_X0(L):
    """The genus of X_0(L), which is the dimension of the weight-2 cusp forms for Gamma_0(L)."""
    ps = sp.primefactors(L); mu = L
    for p in ps: mu = mu // p * (p + 1)
    k4 = lambda p: 0 if p == 2 else (1 if p % 4 == 1 else -1)                          # the Kronecker symbols (-4 / p) and (-3 / p)
    k3 = lambda p: 0 if p == 3 else (1 if p % 3 == 1 else -1)
    nu2 = 0 if L % 4 == 0 else math.prod(1 + k4(p) for p in ps); nu3 = 0 if L % 9 == 0 else math.prod(1 + k3(p) for p in ps)
    g = 1 + Fraction(mu, 12) - Fraction(nu2, 4) - Fraction(nu3, 3) - Fraction(cusps_X0(L), 2)
    assert g.denominator == 1; return int(g)


def cusps_X0(L):
    """The number of cusps of X_0(L), sum over d | L of phi(gcd(d, L / d)); M_2(Gamma_0(L)) has dimension genus + cusps - 1."""
    return sum(int(sp.totient(math.gcd(d, L // d))) for d in divisors(L))


def dim_new(L):
    """The dimension of the newforms of weight 2 and level L: sum over M | L of beta(L / M) genus(X_0(M)), beta multiplicative
    with beta(p) = -2, beta(p^2) = 1, beta(p^k) = 0 for k > 2."""
    beta = lambda m: math.prod({1: -2, 2: 1}.get(e, 0) for e in sp.factorint(m).values())
    return sum(beta(L // M) * genus_X0(M) for M in divisors(L))


def theta(n, M):
    """r(m) = #{v in Z[i]^2 : Q_n(v) = m} for 0 <= m <= M."""
    A, C, b1, b2 = form(n); det = A * C - (b1 * b1 + b2 * b2) / 4; r = np.zeros(M + 1, dtype=np.int64)
    R2 = int(math.sqrt(M * A / det)) + 1
    for m1 in range(-R2, R2 + 1):
        for m2 in range(-R2, R2 + 1):                                                   # v2 = m1 + i m2;  Q = A |v1 + v2 (b1 + i b2) / 2A|^2 + (det / A) |v2|^2
            rem = M - det / A * (m1 * m1 + m2 * m2)
            if rem < -1e-9: continue
            cr, ci = -(b1 * m1 - b2 * m2) / (2 * A), -(b2 * m1 + b1 * m2) / (2 * A); rad = math.sqrt(max(rem, 0) / A) + 1e-9
            u = np.arange(math.ceil(cr - rad), math.floor(cr + rad) + 1); w = np.arange(math.ceil(ci - rad), math.floor(ci + rad) + 1)
            if u.size == 0 or w.size == 0: continue
            U, W = np.meshgrid(u, w, indexing="ij")
            Q = A * (U * U + W * W) + C * (m1 * m1 + m2 * m2) + b1 * (U * m1 + W * m2) + b2 * (W * m1 - U * m2)      # v1 conj(v2) = (U + iW)(m1 - i m2)
            Q = Q[(Q >= 0) & (Q <= M)]; r += np.bincount(Q, minlength=M + 1)[:M + 1]
    return r


@lru_cache(maxsize=None)
def divisors(n): return tuple(sp.divisors(n))


def sturm(L):
    """Sturm's bound for weight 2 and Gamma_0(L): [SL(2, Z) : Gamma_0(L)] / 6, rounded down."""
    idx = L
    for p in sp.primefactors(L): idx = idx // p * (p + 1)
    return idx // 6


def hecke(c, m, K):
    """T_m, (m, L) = 1, on a weight-2 q-expansion with trivial character: coefficient n -> sum over d | (m, n) of d c(mn / d^2),
    for 0 <= n <= K (n = 0 gives sigma(m) c(0)). Needs c up to mK."""
    c = np.asarray(c, dtype=np.int64); out = np.zeros(K + 1, dtype=np.int64)
    for d in divisors(m):
        k = np.arange(0, K // d + 1); out[d * k] += d * c[(m // d) * k]
    return out


SIGMA = [0] * 4001
for _d in range(1, 4001):
    for _k in range(_d, 4001, _d): SIGMA[_k] += _d


def E2_shift(d, K):
    """E2(tau) - d E2(d tau), E2 = 1 - 24 sum sigma(m) q^m, coefficients 0..K."""
    return [1 - d] + [-24 * SIGMA[k] + (24 * d * SIGMA[k // d] if k % d == 0 else 0) for k in range(1, K + 1)]


def Echi_shift(d, K):
    """E_chi(d tau), E_chi = sum chi(m) sigma(m) q^m in M_2(Gamma_0(16)) (the Eisenstein series of chi, chi), coefficients 0..K."""
    return [0] + [(CHI[(k // d) % 4] * SIGMA[k // d] if k % d == 0 else 0) for k in range(1, K + 1)]


# ---- exact linear algebra. Pivots are found modulo the prime PR = 2^31 - 1 (fast); the solution is then computed in exact
# ---- rational arithmetic on the pivot rows and checked exactly on every row, so a returned solution is a proof. "No
# ---- solution" is exact as well: it is returned only when the columns are independent mod PR, hence over Q, and b is not
# ---- in their span mod PR (the rank over Q is at least the rank mod PR).
PR = 2 ** 31 - 1


def _pivots(cols, b=None):
    """Row reduction mod PR of the matrix with the given columns (and b). Returns (pivot rows, pivot columns)."""
    A = np.array([[int(c[i]) % PR for c in cols] + ([int(b[i]) % PR] if b is not None else []) for i in range(len(cols[0]))], dtype=np.int64)
    prow, pcol, r = [], [], 0; rows = list(range(A.shape[0]))
    for j in range(A.shape[1]):
        nz = [i for i in range(r, A.shape[0]) if A[i, j]]
        if not nz: continue
        i = nz[0]; A[[r, i]] = A[[i, r]]; rows[r], rows[i] = rows[i], rows[r]
        A[r] = A[r] * pow(int(A[r, j]), PR - 2, PR) % PR
        f = A[:, j].copy(); f[r] = 0; A = (A - (f[:, None] * A[r][None, :]) % PR) % PR
        prow.append(rows[r]); pcol.append(j); r += 1
    return prow, pcol


def exact_square_solve(M, b):
    """M x = b for a square invertible rational matrix (lists), by Gauss-Jordan in fractions."""
    n = len(M); R = [[Fraction(v) for v in row] + [Fraction(bb)] for row, bb in zip(M, b)]
    for j in range(n):
        i = next(i for i in range(j, n) if R[i][j]); R[j], R[i] = R[i], R[j]; inv = 1 / R[j][j]; R[j] = [v * inv for v in R[j]]
        for i in range(n):
            if i != j and R[i][j]: f = R[i][j]; R[i] = [a - f * c for a, c in zip(R[i], R[j])]
    return [R[i][n] for i in range(n)]


def solve(cols, b):
    """Exact x (fractions) with sum_j x_j cols[j] = b, or None if there is none; cols and b integer sequences of equal length."""
    prow, pcol = _pivots(cols, b)
    assert len([j for j in pcol if j < len(cols)]) == len(cols), "columns dependent mod PR"
    if len(cols) in pcol: return None
    x = exact_square_solve([[int(c[i]) for c in cols] for i in prow], [int(b[i]) for i in prow])
    D = math.lcm(*[v.denominator for v in x]); xi = [int(v * D) for v in x]
    assert all(sum(a * int(c[i]) for a, c in zip(xi, cols)) == D * int(b[i]) for i in range(len(b))), "pivot solution fails a row"
    return x


# ---- elliptic curves
def curve_ap(a, p):
    """a_p = p + 1 - #E(F_p) of y^2 + a1 xy + a3 y = x^3 + a2 x^2 + a4 x + a6, counting points (right also at the bad primes
    of a minimal model). For odd p, #{y : ...} = #{Y : Y^2 = 4x^3 + b2 x^2 + 2 b4 x + b6} (multiply the equation by 4;
    Y = 2y + a1 x + a3 is a bijection)."""
    a1, a2, a3, a4, a6 = a
    if p == 2: return 2 - sum(1 for x in range(2) for y in range(2) if (y * y + a1 * x * y + a3 * y - x ** 3 - a2 * x * x - a4 * x - a6) % 2 == 0)
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6; sq = [0] * p
    for y in range(p): sq[y * y % p] += 1
    return p - sum(sq[(4 * x ** 3 + b2 * x * x + 2 * b4 * x + b6) % p] for x in range(p))


@lru_cache(maxsize=None)
def curve_an(name, nmax):
    """a_n, n <= nmax, of the newform of the curve CURVES[name] = (conductor, model), from a_p by point counting."""
    cond, a = CURVES[name]; ap = {p: curve_ap(a, p) for p in sp.primerange(2, nmax + 1)}; an = [0, 1] + [0] * (nmax - 1)
    for n in range(2, nmax + 1):
        val = 1
        for p, e in sp.factorint(n).items():
            c = [1, ap[p]]
            for k in range(2, e + 1): c.append(ap[p] * c[-1] - (p * c[-2] if cond % p else 0))
            val *= c[e]
        an[n] = val
    return tuple(an)


def fe_check(name):
    """F(y) = sum a_n exp(-2 pi n y / sqrt(N_E)) satisfies F(1/y) = w y^2 F(y), w = +-1 the root number, if the a_n are those of
    a newform of level N_E. Returns w and the largest deviation at y = 1.1, 1.37."""
    cond = CURVES[name][0]; an = curve_an(name, 400)
    F = lambda y: mp.fsum(an[k] * mp.exp(-2 * mp.pi * k * y / mp.sqrt(cond)) for k in range(1, 401) if an[k])
    rs = [F(1 / y) / (y * y * F(y)) for y in (mp.mpf("1.1"), mp.mpf("1.37"))]; w = int(mp.nint(rs[0]))
    return w, max(float(abs(r - w)) for r in rs)


# Cremona label: (conductor, [a1, a2, a3, a4, a6]) of the first curve of the isogeny class (every curve of a class has the
# same a_p). fe_check confirms each model's conductor numerically; the script does not check the letters. The models of 11a,
# 14a, 43a to 46a, 49a, 52a to 57c, 64a, 100a and 104a to 114c were looked up in the LMFDB for this version; 50b, 58b,
# 90b and 90c are from a reviewer's table; 50b, 58b, 66a to 66c, 90b and 90c were checked against the LMFDB API
# (ec_curvedata, Cremona labels ending in 1) on 9 December 2026; 15a to 42a and 48a are those of the earlier version. For 72a and 78a the letter is forced: there is one newform of weight 2 and that level (dim_new,
# asserted in the scan).
CURVES = {"11a": (11, (0, -1, 1, -10, -20)), "14a": (14, (1, 0, 1, 4, -6)), "15a": (15, (1, 1, 1, -10, -10)), "17a": (17, (1, -1, 1, -1, -14)),
          "19a": (19, (0, 1, 1, -9, -15)), "20a": (20, (0, 1, 0, 4, 4)), "21a": (21, (1, 0, 0, -4, -1)), "24a": (24, (0, -1, 0, -4, 4)),
          "26a": (26, (1, 0, 1, -5, -8)), "26b": (26, (1, -1, 1, -3, 3)), "27a": (27, (0, 0, 1, 0, -7)), "30a": (30, (1, 0, 1, 1, 2)),
          "32a": (32, (0, 0, 0, 4, 0)), "33a": (33, (1, 1, 0, -11, 0)), "34a": (34, (1, 0, 0, -3, 1)), "35a": (35, (0, 1, 1, 9, 1)),
          "36a": (36, (0, 0, 0, 0, 1)), "37a": (37, (0, 0, 1, -1, 0)), "37b": (37, (0, 1, 1, -23, -50)), "38a": (38, (1, 0, 1, 9, 90)),
          "38b": (38, (1, 1, 1, 0, 1)), "39a": (39, (1, 1, 0, -4, -5)), "40a": (40, (0, 0, 0, -7, -6)), "42a": (42, (1, 1, 1, -4, 5)),
          "43a": (43, (0, 1, 1, 0, 0)), "44a": (44, (0, 1, 0, 3, -1)), "45a": (45, (1, -1, 0, 0, -5)), "46a": (46, (1, -1, 0, -10, -12)),
          "48a": (48, (0, 1, 0, -4, -4)), "49a": (49, (1, -1, 0, -2, -1)), "50b": (50, (1, 1, 1, -3, 1)),
          "52a": (52, (0, 0, 0, 1, -10)), "54a": (54, (1, -1, 0, 12, 8)), "54b": (54, (1, -1, 1, 1, -1)), "55a": (55, (1, -1, 0, -4, 3)),
          "56a": (56, (0, 0, 0, 1, 2)), "56b": (56, (0, -1, 0, 0, -4)), "57a": (57, (0, -1, 1, -2, 2)), "57b": (57, (1, 0, 1, -7, 5)),
          "57c": (57, (0, 1, 1, 20, -32)), "58b": (58, (1, 1, 1, 5, 9)), "64a": (64, (0, 0, 0, -4, 0)),
          "66a": (66, (1, 0, 1, -6, 4)), "66b": (66, (1, 1, 1, -2, -1)), "66c": (66, (1, 0, 0, -45, 81)), "72a": (72, (0, 0, 0, 6, -7)),
          "78a": (78, (1, 1, 0, -19, 685)), "90b": (90, (1, -1, 1, -8, 11)), "90c": (90, (1, -1, 1, 13, -61)),
          "100a": (100, (0, -1, 0, -33, 62)), "104a": (104, (0, 1, 0, -16, -32)), "106a": (106, (1, 0, 0, 1, 1)), "106b": (106, (1, 1, 0, -7, 5)),
          "106c": (106, (1, 0, 0, -283, -2351)), "106d": (106, (1, 1, 0, -27, -67)), "108a": (108, (0, 0, 0, 0, 4)),
          "110a": (110, (1, 1, 1, 10, -45)), "110b": (110, (1, 0, 0, -1, 1)), "110c": (110, (1, 0, 1, -89, 316)), "112a": (112, (0, 1, 0, 0, 4)),
          "112b": (112, (0, 0, 0, 1, -2)), "112c": (112, (0, -1, 0, -8, -16)), "114a": (114, (1, 0, 0, -8, 0)), "114b": (114, (1, 1, 0, -95, -399)),
          "114c": (114, (1, 1, 1, -352, -2431))}
AP = {nm: {p: curve_ap(a, p) for p in sp.primerange(2, 60)} for nm, (cond, a) in CURVES.items()}


# ---- the Hecke module of theta_n and its eigen-systems
def charpoly(A):
    """Characteristic polynomial det(x - A) of a square matrix of fractions (Faddeev-LeVerrier), coefficients highest first."""
    n = len(A); c = [Fraction(1)]; Mk = [[Fraction(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        Mk = [[sum(A[i][l] * Mk[l][j] for l in range(n)) + (c[-1] if i == j else 0) for j in range(n)] for i in range(n)]
        c.append(-sum(sum(A[i][l] * Mk[l][i] for l in range(n)) for i in range(n)) / k)
    return c


def nullvector(Mx):
    """A nonzero vector in the kernel of a square matrix of fractions whose kernel has dimension 1."""
    n = len(Mx); R = [row[:] for row in Mx]; piv = []; r = 0
    for j in range(n):
        i = next((i for i in range(r, n) if R[i][j]), None)
        if i is None: continue
        R[r], R[i] = R[i], R[r]; inv = 1 / R[r][j]; R[r] = [v * inv for v in R[r]]
        for i in range(n):
            if i != r and R[i][j]: f = R[i][j]; R[i] = [a - f * b for a, b in zip(R[i], R[r])]
        piv.append(j); r += 1
    free = [j for j in range(n) if j not in piv]; assert len(free) == 1
    v = [Fraction(0)] * n; v[free[0]] = Fraction(1)
    for i, j in enumerate(piv): v[j] = -R[i][free[0]]
    return v


def chi4(p): return CHI[p % 4]


def analyse(n, Mmin=1500):
    """theta_n beyond the Eisenstein series with trivial character. Returns a dict with the level L, Sturm bound B, the rows
    0..K used, deaf (exact), the m with T_m theta_n a basis of the Hecke module, the primes p whose T_p separate its
    eigen-systems, and the eigen-systems: ("E2",), ("chi",), ("curve", label or None, a_p), ("orbit", degree);
    kind is none, newform, chi or several."""
    N = n[0] ** 2 - n[1] ** 2 - n[2] ** 2 - n[3] ** 2; L = level(n); B = sturm(L); K = B + 1; good = [p for p in sp.primerange(2, 200) if L % p]
    out = dict(n=n, N=N, L=L, B=B, K=K)
    th = theta(n, max(Mmin, 8 * K))
    out["deaf"] = solve([E2_shift(d, K) for d in divisors(L) if d > 1], th[:K + 1]) is not None
    if out["deaf"]:
        out.update(kind="none", systems=[("E2",)], ms=[1], ps=[], th=th); return out
    npr, mlast = 2, 1
    while True:
        ps = good[:npr]
        while True:                                                                     # the span of T_m theta_n, (m, L) = 1, m <= max(ps) * mlast
            X = ps[-1] * mlast
            if X * K > len(th) - 1: th = theta(n, X * K)
            ech, ms = [], []
            for m in range(1, X + 1):
                if math.gcd(m, L) != 1: continue
                v = hecke(th, m, K) % PR
                for piv, row in ech:
                    if v[piv]: v = (v - v[piv] * row) % PR
                nz = np.nonzero(v)[0]
                if nz.size == 0: continue
                ech.append((nz[0], v * pow(int(v[nz[0]]), PR - 2, PR) % PR)); ms.append(m)
            if max(ms) <= mlast: break
            mlast = max(ms)
        r = len(ms); basis = [[int(v) for v in hecke(th, m, K)] for m in ms]; prow = _pivots(basis)[0]; Bp = [[b[i] for b in basis] for i in prow]
        A = {}
        for p in ps:                                                                    # the matrix of T_p on the span, checked exactly on rows 0..K
            cols = []
            for m in ms:
                w = [int(v) for v in hecke(hecke(th, m, p * K), p, K)]; x = exact_square_solve(Bp, [w[i] for i in prow])
                D = math.lcm(*[v.denominator for v in x]); xi = [int(v * D) for v in x]
                assert all(sum(a * b[i] for a, b in zip(xi, basis)) == D * w[i] for i in range(K + 1)), "the span is not T_p-stable"
                cols.append(x)
            A[p] = [[cols[j][i] for j in range(r)] for i in range(r)]
        base = 2 * ps[-1] + 3                                                           # T = sum_i base^i T_(p_i) separates any two rational systems that differ at some p_i
        T = [[sum(base ** i * A[p][a][b] for i, p in enumerate(ps)) for b in range(r)] for a in range(r)]; cp = charpoly(T)
        assert all(v.denominator == 1 for v in cp); x = sp.Symbol("x"); f = sp.Poly([int(v) for v in cp], x)
        if sp.degree(sp.gcd(f, f.diff(x)), x) == 0: break
        npr += 1
    out.update(th=th, ms=ms, ps=ps); systems = []
    for fac, mult in sp.factor_list(f)[1]:
        fac = sp.Poly(fac, x)
        if fac.degree() > 1:
            roots = np.roots([float(v) for v in fac.all_coeffs()]); assert np.abs(roots.imag).max() < 1e-6 * np.abs(roots).max(), "non-real eigenvalue"
            systems.append(("orbit", fac.degree())); continue
        lam = Fraction(-int(fac.all_coeffs()[1]), int(fac.all_coeffs()[0]))
        e = nullvector([[T[a][b] - (lam if a == b else 0) for b in range(r)] for a in range(r)]); k = next(i for i in range(r) if e[i]); mu = []
        for p in ps:
            Ae = [sum(A[p][a][b] * e[b] for b in range(r)) for a in range(r)]; mu.append(Ae[k] / e[k]); assert all(Ae[a] == mu[-1] * e[a] for a in range(r))
        assert all(v.denominator == 1 for v in mu); mu = [int(v) for v in mu]
        D = math.lcm(*[v.denominator for v in e]); ei = [int(v * D) for v in e]
        g = [sum(c * b[i] for c, b in zip(ei, basis)) for i in range(K + 1)]                # the eigenform, coefficients 0..K
        if mu == [1 + p for p in ps]: systems.append(("E2",)); continue
        if any(abs(v) == 1 + p for v, p in zip(mu, ps)):
            assert mu == [chi4(p) * (1 + p) for p in ps] and L % 16 == 0, ("Eisenstein series with another character", n, mu)
            assert solve([Echi_shift(d, K) for d in divisors(L // 16)], g) is not None; systems.append(("chi",)); continue
        k0 = next(i for i in range(1, K + 1) if g[i]); aps = {}
        for p in sp.primerange(2, 60):                                                   # a_p = (T_p g)(k0) / g(k0), from theta_n itself
            if L % p == 0 or p * mlast * k0 > len(th) - 1: continue
            Tg = sum(c * int(hecke(hecke(th, m, p * k0), p, k0)[k0]) for c, m in zip(ei, ms)); aps[p] = Fraction(Tg, g[k0])
        assert all(v.denominator == 1 and abs(v) <= 2 * math.sqrt(p) for p, v in aps.items()) and [aps[p] for p in ps] == mu
        aps = {p: int(v) for p, v in aps.items()}; label = None
        for nm, (cond, a) in CURVES.items():                                            # the curve: an exact identity on rows 0..K
            if L % cond or any(AP[nm][p] != v for p, v in aps.items()): continue
            an = curve_an(nm, K)
            if solve([[an[k // d] if k % d == 0 else 0 for k in range(K + 1)] for d in divisors(L // cond)], g) is not None: label = nm; break
        systems.append(("curve", label, aps))
    assert sum(1 for s in systems if s[0] == "E2") == 1 and sum(s[1] if s[0] == "orbit" else 1 for s in systems) == r
    rest = [s for s in systems if s[0] != "E2"]; assert rest, ("not deaf, yet the module has rank 1", n)
    out.update(systems=systems, kind="several" if r >= 3 else ("chi" if rest[0][0] == "chi" else "newform"))
    return out


def lam(s, r, scale):
    """pi^-s Gamma(s) sum r(m) (scale m)^-s for the unimodular form scale * Q_n, by Riemann's splitting. The value is of size
    e^(-pi |Im s| / 2) and the terms decay as e^(-pi q), so the sum is cut where e^(-pi q) is 27 digits below it."""
    qcut = abs(mp.im(s)) / 2 + 20; tot = mp.mpf(0)
    for m in range(1, len(r)):
        q = scale * m
        if q > qcut: break
        if r[m]: tot += int(r[m]) * (mp.gammainc(s, mp.pi * q) / (mp.pi * q) ** s + mp.gammainc(2 - s, mp.pi * q) / (mp.pi * q) ** (2 - s))
    assert m < len(r) - 1, "theta series too short for the cut"
    return tot - 1 / s - 1 / (2 - s)


def L_curve(an, cond, s, w, t=mp.mpf(1)):
    """L(E, s) from the functional equation Lambda(s) = (sqrt cond / 2 pi)^s Gamma(s) L(E, s) = w Lambda(2 - s), split at t."""
    c = mp.sqrt(cond) / (2 * mp.pi); tot = mp.mpf(0)
    for n in range(1, len(an)):
        if an[n]: tot += an[n] * ((c / n) ** s * mp.gammainc(s, n * t / c) + w * (c / n) ** (2 - s) * mp.gammainc(2 - s, n / (t * c)))
    return tot / (c ** s * mp.gamma(s))


def identity(n, label, M):
    """The exact identity theta_n = sum_{d | L, d > 1} alpha_d (E2(tau) - d E2(d tau)) + sum_{d | L/N_E} c_d f_E(d tau) on the
    coefficients 0..M (label a curve), or with E_chi(d tau), d | L/16, in place of f_E (label "chi"). Returns the d and c_d."""
    L = level(n); r = theta(n, M); eis = [E2_shift(d, M) for d in divisors(L) if d > 1]
    if label == "chi": ds = divisors(L // 16); cols = [Echi_shift(d, M) for d in ds]
    else: cond = CURVES[label][0]; an = curve_an(label, M); ds = divisors(L // cond); cols = [[an[k // d] if k % d == 0 else 0 for k in range(M + 1)] for d in ds]
    x = solve(eis + cols, r); assert x is not None, (n, label)
    return ds, x[len(eis):]


def verify(n, name, zz, M=1500):
    """The Riemann zeros as heard by the observer n, against L(E, rho) computed from the curve itself."""
    N = n[0] ** 2 - n[1] ** 2 - n[2] ** 2 - n[3] ** 2; L = level(n); cond = CURVES[name][0]; r = theta(n, M); w, dev = fe_check(name)
    ds, cs = identity(n, name, M); an = curve_an(name, 400)
    poly = " + ".join(f"({c}) {d}^-s" for c, d in zip(cs, ds) if c)
    print(f"   observer {n}, N = {N}, level {L}: theta = sum_d alpha_d (E2(tau) - d E2(d tau)) + sum_(d | L/N_E = {L // cond}) c_d f(d tau), f the newform of {name} "
          f"(conductor {cond}, root number {w:+d}, functional equation of f to {dev:.0e}):  P(s) = {poly};  exact on the coefficients 0..{M} (Sturm bound {sturm(L)})")
    scale = mp.sqrt(mp.mpf(2) / N)
    for z in zz:
        rho = mp.mpc(0.5, z); direct = scale ** rho * lam(rho, r, scale) * mp.pi ** rho / mp.gamma(rho)          # sum_v Q_n(v)^-rho, continued
        Lv = L_curve(an, cond, rho, w); Lv2 = L_curve(an, cond, rho, w, t=mp.mpf("1.15")); pred = sum(mp.mpf(c.numerator) / c.denominator * mp.mpf(d) ** (-rho) for c, d in zip(cs, ds)) * Lv
        print(f"      zero {float(z):9.6f}:  sum Q^-rho = {mp.nstr(direct, 12)};  P(rho) L(E, rho) = {mp.nstr(pred, 12)};  relative difference {float(abs(direct - pred) / abs(pred)):.1e}"
              f"   (L(E, rho) = {mp.nstr(Lv, 10)}, stable under the splitting point to {float(abs(Lv - Lv2) / abs(Lv)):.0e})")


def describe(a):
    if a["kind"] == "none": return "nothing: deaf to the Riemann zeros"
    parts = []
    for s in a["systems"]:
        if s[0] == "chi": parts.append("E_chi: L(s, chi) L(s - 1, chi)")
        if s[0] == "curve": parts.append((f"elliptic curve {s[1]}" if s[1] else "a rational newform not in the curve table")
                                         + ("   a_p = " + ", ".join(f"{p}: {v}" for p, v in s[2].items() if p <= 23) if a["kind"] == "newform" else ""))
        if s[0] == "orbit": parts.append(f"{s[1]} conjugate newforms (an abelian variety of dimension {s[1]})")
    return ("" if a["kind"] != "several" else f"{len(a['ms']) - 1} eigenforms: ") + "; ".join(parts)


def main(Nmax=16, M=1500):
    t0 = time.time(); zz = zeros40("zeta", 26.0); zl = zeros40("L", 14.0); assert mp.mp.dps == 40
    dz = {z: mp.zeta(mp.mpc(0.5, z), derivative=1) * mp.dirichlet(mp.mpc(0.5, z), CHI) for z in zz}
    dl = {z: mp.zeta(mp.mpc(0.5, z)) * mp.dirichlet(mp.mpc(0.5, z), CHI, derivative=1) for z in zl}
    print("1. observers n = (t, x, y, z) of norm N: speed, level of the form, |residue of D_p| at the first zeros of L(., chi) and of zeta, and what the theta series contains beyond zeta(s) zeta(s - 1)")
    print(f"{'N':>3} {'n':>14} {'speed':>6} {'level':>5}  {'r(1..6)/4':>22}   " + " ".join(f"L {float(z):6.3f}" for z in zl) + "   " + " ".join(f"z {float(z):6.3f}" for z in zz) + "   beyond")
    for N in range(1, Nmax + 1):
        for n in chamber(N):
            a = analyse(n, M); r = a["th"]; scale = mp.sqrt(mp.mpf(2) / N); A, C, b1, b2 = form(n); assert A * C * 4 - (b1 * b1 + b2 * b2) == 2 * N
            res = lambda z, d: abs(2 ** (mp.mpc(0.5, z) / 2) * lam(mp.mpc(0.5, z), r, scale) * mp.pi ** mp.mpc(0.5, z) / mp.gamma(mp.mpc(0.5, z)) / (4 * d))
            RL = [res(z, dl[z]) for z in zl]; RZ = [res(z, dz[z]) for z in zz]; sp_ = math.sqrt(n[1] ** 2 + n[2] ** 2 + n[3] ** 2) / n[0]
            print(f"{N:>3} {str(n):>14} {sp_:6.3f} {a['L']:>5}  {str([int(c) // 4 for c in r[1:7]]):>22}   " + " ".join(f"{float(v):8.1e}" for v in RL) + "   "
                  + " ".join(f"{float(v):8.1e}" for v in RZ) + "   " + describe(a), flush=True)
    print("2. the formula: for a zero rho of zeta, sum_v Q_n(v)^-rho = P(rho) L(E, rho), with L(E, s) computed from the curve (point counts and its functional equation)")
    for n, name in (((3, 1, 1, 0), "14a"), ((4, 3, 0, 0), "14a"), ((4, 2, 1, 1), "20a"), ((4, 2, 1, 0), "11a"), ((5, 3, 2, 0), "24a"), ((9, 5, 1, 1), "27a")):
        verify(n, name, zz)
    print(f"   {time.time() - t0:.0f}s", flush=True)
    Ns = 80; print(f"3. scan to N = {Ns}: every theta_n decomposed under the Hecke operators T_p, p prime to its level L")
    fe = {nm: fe_check(nm) for nm in CURVES}; assert all(abs(w) == 1 and dev < 1e-30 for w, dev in fe.values()) and dim_new(72) == dim_new(78) == 1
    print(f"   curve table: {len(CURVES)} curves; the coefficients counted from each model satisfy the functional equation of a newform of the model's conductor to {max(d for w, d in fe.values()):.0e}")
    deaf, first, first_any, counts, unmatched, rows, alone = [], {}, {}, {}, [], 0, 0
    nonrat = ratonly = chi_any = chi_only = Bmax = mmax = 0; dimension = True; primes = set(); extra = {}
    for N in range(1, Ns + 1):
        for n in chamber(N):
            a = analyse(n, M); L = a["L"]; rows += 1; assert L == (N if all(c % 2 for c in n) else 2 * N)
            counts[a["kind"]] = counts.get(a["kind"], 0) + 1; Bmax = max(Bmax, a["B"]); mmax = max(mmax, max(a["ms"])); primes.update(a["ps"])
            curves = [s for s in a["systems"] if s[0] == "curve"]; orbit = any(s[0] == "orbit" for s in a["systems"]); chi = any(s[0] == "chi" for s in a["systems"])
            if a["kind"] == "none": deaf.append((N, n))
            if a["kind"] == "chi": identity(n, "chi", a["K"])
            if a["kind"] == "newform" and curves[0][1]: identity(n, curves[0][1], a["K"]); first.setdefault(curves[0][1], (N, n)); alone += 1
            for s in curves:
                if s[1]: first_any.setdefault(s[1], (N, n))
                else: unmatched.append((N, n, L, a["kind"], s[2]))
            nonrat += orbit; ratonly += bool(curves) and not orbit; chi_any += chi; chi_only += a["kind"] == "chi"
            A, C, b1, b2 = form(n); g = math.gcd(math.gcd(A, C), math.gcd(b1, b2)); Le = level_of(A // g, C // g, b1 // g, b2 // g)
            dimension &= (a["kind"] == "none") == (genus_X0(Le) == 0 and Le % 16 != 0)
            if a["kind"] == "none": extra[Le] = genus_X0(Le) + cusps_X0(Le) - len(divisors(Le))
    print(f"   {rows} observers; the level of Q_n is 2N, or N when t, x, y, z are all odd, for every one; Sturm bounds up to {Bmax}; Hecke module spanned by T_m theta_n with m <= {mmax}, "
          f"eigen-systems from T_p, p in {sorted(primes)}")
    print("   deaf (theta_n in the span of E2(tau) - d E2(d tau), exact):", deaf)
    print("   deaf exactly when the level L' of Q_n / content has genus(X_0(L')) = 0 (no cusp form) and 16 does not divide L' (no E_chi):", dimension)
    print("   the levels L' of the deaf ones, with the dimension of M_2(Gamma_0(L')) beyond the span of the E2(tau) - d E2(d tau) (genus + cusps - number of divisors: "
          "the cusp forms and the E_psi(d tau), psi != 1, cond(psi)^2 d | L'):", dict(sorted(extra.items())))
    print("   observers by kind:", counts, f" (none and chi: exact identities on the coefficients 0..B + 1; newform: one rational newform, identified with a curve of the table by an exact identity "
          f"for {alone} of the {counts.get('newform', 0)}; several: Hecke module of rank >= 3)")
    print("   first appearance (alone) of a curve:", first)
    print("   first appearance of a curve in any observer (alone or among several):", first_any)
    groups = []
    for u in unmatched:                                                                  # one newform seen at several levels: a_p equal at the common primes
        for gr in groups:
            common = set(gr[-1]) & set(u[4])
            if len(common) >= 8 and all(gr[-1][p] == u[4][p] for p in common): break
        else: groups.append(u)
    print(f"   rational newforms not in the curve table: {len(groups)} (two count as one when their a_p agree at all their common primes p < 60, at least 8 of them; "
          f"in {len(set(u[1] for u in unmatched))} observers, all of kind {sorted(set(u[3] for u in unmatched))}); first observer, its level, a_p for p <= 23:")
    for N, n, L, kind, aps in groups: print(f"      N = {N:>2} {str(n):>15}  level {L:>3}:  " + ", ".join(f"{p}: {v}" for p, v in aps.items() if p <= 23))
    print(f"   newforms in theta_n: all with rational coefficients (elliptic curves) {ratonly}; at least one with non-rational coefficients (an abelian variety of dimension >= 2) {nonrat}; "
          f"none {counts.get('none', 0) + chi_only} (the deaf ones, and those with the chi term alone).  The chi term L(rho - 1, chi) occurs for {chi_any}, and is the only term beyond E2 for {chi_only}")
    print(f"total {time.time() - t0:.0f}s")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 16, int(sys.argv[2]) if len(sys.argv) > 2 else 1500)
