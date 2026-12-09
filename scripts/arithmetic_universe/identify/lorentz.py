# The Picard universe is special relativity over the integers.
#
# Minkowski space with x^2 + y^2 + z^2 - t^2 contains the cubic lattice Z^4. Its Lorentz group over the integers,
# O+(3,1; Z), acts on velocity space, the hyperboloid t^2 - x^2 - y^2 - z^2 = 1, which is hyperbolic 3-space. This script
# checks 1-4 and the counts in 5 with exact integer arithmetic, and the explicit formula in 5 numerically:
#   1. S = [[a, b], [conj b, c]] -> (t, x, y, z) = (a + c + b1 + b2, a + b1 + b2, -c - b1 - b2, b1 - b2) is an isometry of
#      (Herm_2(Z[i]), -2 det) onto the even vectors of Z^4 (t + x + y + z even);
#   2. the generators of PGL(2, Z[i]) and complex conjugation act on Z^4 by integer Lorentz matrices, and the reflections in
#      the walls x = y, y = z, z = 0 and t = x + y + z of the chamber x >= y >= z >= 0, t >= x + y + z (Vinberg's diagram
#      [3, 4, 4] for Z^{3,1}) are images of explicit elements. These reflections generate O+(3,1; Z) (Vinberg), so the two
#      groups are equal;
#   3. the observer at rest, (1, 0, 0, 0), is half the image of S = [[2, -1 - i], [-1 + i, 2]], the point z = -(1 + i)/2 at
#      height 1/sqrt 2. The translation z -> z + 1 + i in PSL(2, Z[i]) takes it to the corner (1 + i)/2 of the Picard domain,
#      which the map sends to the boosted observer (3, 2, -2, 0). The stabiliser of the observer at rest has order 48 in
#      O+(3,1; Z) (the signed permutations of x, y, z), 24 in PGL(2, Z[i]) and 12 in PSL(2, Z[i]);
#   4. the cusp is the set of light rays through lattice points: primitive Pythagorean quadruples x^2 + y^2 + z^2 = t^2.
#      Their number with hypotenuse t is a(t) = 6 t prod_{p | t} (1 - chi(p)/p) for odd t (chi the character mod 4), none
#      for even t;
#   5. so the number N(T) of lattice light rays of energy <= T seen by the observer at rest is 3 T^2 / (2 G) + R(T), G
#      Catalan's constant. Mobius inversion, N(T) = 6 sum_{d odd} mu(d) chi(d) #{odd m <= T/d}^2, gives R(T) = O(T log T).
#      R(T) is not O(T): N jumps by a(t) at odd t, so |R| >= a(t)/2 just before or just after t, and a(t)/t = 6 prod (1 + 1/p)
#      when t is a product of primes p = 3 mod 4, of size sqrt(log log t) for t = 3 * 7 * 11 * 19 * 23 * ...; so
#      R(T) = Omega(T sqrt(log log T)). (These two bounds are proved by the arguments given, not checked; the script prints
#      R(T)/T and the jumps for T <= 2e7.) The smoothed count sum (1 - E/T)^K rings at the zeros of L(s, chi) only; a moving
#      observer hears the zeros of zeta as well.
# The explicit formula behind 5. For an observer p (a point P of H^3) the Dirichlet series of the energies is
#   D_p(s) = sum over lattice light rays l of (-p . l)^-s = 2^(s/2) Z_P(s) / (4 zeta_K(s)),
# Z_P the Epstein zeta function of the unimodular quaternary form Q_P(v) = (|v1 - z v2|^2 + y^2 |v2|^2) / y. Its poles are
# s = 2 (residue 3/G for every observer) and the nontrivial zeros rho of zeta_K = zeta L(., chi) at which Z_P(rho) != 0, with
# residue 2^(rho/2) Z_P(rho) / (4 zeta_K'(rho)) if rho is a simple zero. At rest Z_P = 2^(-s/2) 24 (1 - 2^(1-s)) zeta(s) zeta(s-1),
# so the zeros of zeta cancel. So sum (1 - E/T)^K = 3 T^2 / (G (K+1)(K+2)) + 1 + sum_rho A_rho T^rho + (terms T^-1, ..., T^-K),
# with A_rho = residue K! / (rho (rho + 1) ... (rho + K)) and no fitted constant. In the signal e^(-tau/2) [sum - main term - 1],
# T = e^tau, a zero rho = 1/2 + i gamma and its conjugate together contribute 2 |A_rho| cos(gamma tau + arg A_rho).
#   python3 lorentz.py            checks 1-4 and the ring-down of the observer at rest (N = 2e7)
#   python3 lorentz.py moving [T] the ring-down seen by a moving observer (lattice enumeration, default T = 4000): the explicit
#                                 formula with and without the zeros of zeta, and a projection test (its matrix pencil is not evidence)
import sys, math, itertools, time
import numpy as np, mpmath as mp

ETA = np.diag([-1, 1, 1, 1])
PHI = np.array([[1, 1, 1, 1], [1, 0, 1, 1], [0, -1, -1, -1], [0, 0, 1, -1]])        # (a, c, b1, b2) -> (t, x, y, z)


def herm(v): a, c, b1, b2 = v; return np.array([[a, b1 + 1j * b2], [b1 - 1j * b2, c]])
def coords(S): return np.array([S[0, 0].real, S[1, 1].real, S[0, 1].real, S[0, 1].imag])


def lorentz(g, conj=False):
    """The 4 x 4 matrix of S -> g S g* (or g conj(S) g*) on (t, x, y, z)."""
    cols = []
    for e in np.eye(4):
        S = herm(e); S = S.conj() if conj else S; cols.append(coords(g @ S @ g.conj().T))
    M = np.array(cols).T; L = PHI @ M @ np.linalg.inv(PHI); Li = np.rint(L).astype(int)
    assert np.abs(L - Li).max() < 1e-9, "not an integer matrix"; return Li


def factor(n):
    """The prime factors of n, with multiplicity."""
    out, p = [], 2
    while p * p <= n:
        while n % p == 0: out.append(p); n //= p
        p += 1
    return out + [n] * (n > 1)


def checks():
    print("1. the isometry: det PHI =", round(np.linalg.det(PHI)), "(index 2: the image is the even vectors of Z^4)")
    rng = np.random.default_rng(1); ok = True
    for _ in range(1000):
        v = rng.integers(-9, 10, 4); a, c, b1, b2 = v; w = PHI @ v
        ok &= (w @ ETA @ w == -2 * (a * c - b1 * b1 - b2 * b2)) and (w.sum() % 2 == 0)
    print("   x^2 + y^2 + z^2 - t^2 = -2 det S and t + x + y + z even on 1000 random S:", ok)
    gens = {"T1": (np.array([[1, 1], [0, 1]]), False), "Ti": (np.array([[1, 1j], [0, 1]]), False), "S": (np.array([[0, -1], [1, 0]]), False),
            "R = diag(i, 1)": (np.array([[1j, 0], [0, 1]]), False), "C = conjugation": (np.eye(2), True)}
    print("2. generators of the extended Picard group as integer Lorentz matrices (rows t, x, y, z):")
    for name, (g, cj) in gens.items():
        L = lorentz(g.astype(complex), cj); assert (L.T @ ETA @ L == ETA).all() and L[0, 0] > 0
        print(f"   {name:16s} {L.tolist()}   det {round(np.linalg.det(L)):+d}")
    walls = {"x <-> y": ("x = y", (0, 1, -1, 0)), "y <-> z": ("y = z", (0, 0, 1, -1)), "z -> -z": ("z = 0", (0, 0, 0, 1)),
             "in (1; 1, 1, 1)": ("t = x + y + z", (-1, -1, -1, -1))}          # inner normals r: the chamber x >= y >= z >= 0, t >= x + y + z is r . v >= 0
    R4 = np.array([r for _, r in walls.values()]); gram = R4 @ ETA @ R4.T; lab = []
    for i, j in itertools.combinations(range(4), 2):                           # the angle between walls i and j is pi/m, cos^2 = gram_ij^2 / (gram_ii gram_jj)
        q, rem = divmod(4 * gram[i, j] ** 2, gram[i, i] * gram[j, j]); assert rem == 0 and gram[i, j] <= 0; lab.append({0: 2, 1: 3, 2: 4, 3: 6}[q])
    assert lab == [3, 2, 2, 4, 2, 4]                                           # m for the pairs 12, 13, 14, 23, 24, 34: the chain 3 - 4 - 4
    print(f"   the chamber x >= y >= z >= 0, t >= x + y + z: inner wall normals e1 - e2, e2 - e3, e3, (-1; -1, -1, -1), Gram matrix {gram.tolist()},"
          " so angles pi/3, pi/4, pi/4 along the chain, pi/2 otherwise: Coxeter diagram [3, 4, 4]")
    ent = [u + 1j * v for u in range(-2, 3) for v in range(-2, 3) if u * u + v * v <= 4]; table = {}
    for a, b, c, d in itertools.product(ent, repeat=4):
        if abs(abs(a * d - b * c) - 1) < 1e-9:
            g = np.array([[a, b], [c, d]], complex)
            for cj in (False, True): table.setdefault(lorentz(g, cj).tobytes(), (g, cj))
    print("   the reflections in its four walls (Vinberg's four reflections for Z^{3,1}) as elements S -> g S g* or g conj(S) g*:")
    for name, (wall, r) in walls.items():
        r = np.array(r); M = np.eye(4, dtype=int) - 2 * np.outer(r, ETA @ r) // (r @ ETA @ r)          # v -> v - 2 (v . r) r / (r . r)
        assert (M.T @ ETA @ M == ETA).all(); g, cj = table[M.astype(int).tobytes()]
        print(f"   {name:16s} {'(wall ' + wall + ')':22s} g = {[[complex(u) for u in row] for row in g.tolist()]}{', after conjugation' if cj else ''}")
    print("   by Vinberg (1972) these four reflections generate O+(3,1; Z), so it lies in the image, and the image consists of integer Lorentz matrices: they are equal.")
    w = PHI @ np.array([2, 2, -1, -1]); print("3. S = [[2, -1 - i], [-1 + i, 2]] (the point z = -(1 + i)/2, height 1/sqrt 2) maps to (t, x, y, z) =", w.tolist(), ": twice the observer at rest")
    print("   z -> z + 1 + i, in PSL(2, Z[i]), moves that point to the corner (1 + i)/2 of the Picard domain, which is the boosted observer",
          (lorentz(np.array([[1, 1 + 1j], [0, 1]])) @ w // 2).tolist())
    e0 = np.array([1, 0, 0, 0]); mat = lambda k: np.frombuffer(k, dtype=int).reshape(4, 4); stab = [k for k in table if (mat(k) @ e0 == e0).all()]
    pgl = [k for k in stab if not table[k][1]]; psl = [k for k in pgl if abs(np.linalg.det(table[k][0]).imag) < 0.5]        # in PSL: det g = +-1, not +-i
    assert len(stab) == 48 and all((mat(k)[0] == e0).all() and (np.abs(mat(k)[1:, 1:]).sum(0) == 1).all() and (np.abs(mat(k)[1:, 1:]).sum(1) == 1).all() for k in stab)
    assert all(round(np.linalg.det(mat(k))) == (-1 if table[k][1] else 1) for k in stab) and len(pgl) == 24 and len(psl) == 12
    print(f"   elements found that fix the observer at rest: {len(stab)}, the 48 signed permutations of x, y, z (all of O(3; Z), so none is missed);"
          f" {len(pgl)} of them in PGL(2, Z[i]) (those of det +1), {len(psl)} in PSL(2, Z[i])")
    chi = lambda p: 0 if p % 2 == 0 else (1 if p % 4 == 1 else -1)
    def formula(t):
        if t % 2 == 0: return 0
        out, m, p = 6 * t, t, 3
        while p * p <= m:
            if m % p == 0:
                out = out * (p - chi(p)) // p
                while m % p == 0: m //= p
            p += 2
        return out * (m - chi(m)) // m if m > 1 else out
    Tb = 120; cnt = [0] * (Tb + 1); R = range(-Tb, Tb + 1)
    sq = {n * n: n for n in range(Tb + 1)}
    for x in R:
        for y in R:
            for z in R:
                n = x * x + y * y + z * z
                if n in sq and n > 0 and math.gcd(math.gcd(x, y), math.gcd(z, sq[n])) == 1: cnt[sq[n]] += 1
    print(f"4. primitive Pythagorean quadruples with hypotenuse t, by enumeration, against 6 t prod (1 - chi(p)/p): equal for all t <= {Tb}:",
          all(cnt[t] == formula(t) for t in range(1, Tb + 1)), "  first values:", cnt[1:14])


def zeros(which, tmax=30.0):
    """Zeros of zeta(1/2 + it) or L(1/2 + it, chi) with 0.1 < t <= tmax: sign changes of Hardy's real function on a grid of
    step 1/20 at 20 digits, refined at 34 digits to |Z(t)| < 1e-30. The caller's precision is left as it was."""
    if which == "zeta": f = lambda t: mp.siegelz(t)
    else: f = lambda t: mp.re(mp.exp(1j * (mp.arg(mp.gamma((mp.mpf(3) / 2 + 1j * t) / 2)) + t / 2 * mp.log(4 / mp.pi))) * mp.dirichlet(mp.mpc(0.5, t), [0, 1, 0, -1]))
    with mp.workdps(20):
        grid = [mp.mpf(k) / 20 for k in range(2, int(tmax * 20) + 1)]; v = [f(t) for t in grid]
        rough = [mp.findroot(f, (grid[i], grid[i + 1]), solver="anderson") for i in range(len(grid) - 1) if v[i] * v[i + 1] < 0]
    with mp.workdps(34):
        return [mp.findroot(f, (r - mp.mpf(10) ** -9, r + mp.mpf(10) ** -9), solver="secant", tol=mp.mpf(10) ** -60) for r in rough]


CHI = [0, 1, 0, -1]


def epstein_values(z, y, qmax):
    """The values Q_P(v) <= qmax over nonzero v in Z[i]^2, at the working precision, with multiplicities."""
    zf, yf = complex(z), float(y); out = {}; r2 = int(math.sqrt(qmax / yf)) + 1
    for m1 in range(-r2, r2 + 1):
        for m2 in range(-r2, r2 + 1):
            w = complex(m1, m2); rem = qmax * yf - yf * yf * abs(w) ** 2 + 1e-9
            if rem < 0: continue
            c = zf * w; rad = math.sqrt(rem)
            for n1 in range(math.ceil(c.real - rad), math.floor(c.real + rad) + 1):
                for n2 in range(math.ceil(c.imag - rad), math.floor(c.imag + rad) + 1):
                    if (m1, m2, n1, n2) == (0, 0, 0, 0): continue
                    d = mp.mpc(n1, n2) - z * mp.mpc(m1, m2); q = (abs(d) ** 2 + y * y * (m1 * m1 + m2 * m2)) / y
                    if q <= qmax: k = mp.nstr(q, 25); out[k] = (q, out.get(k, (q, 0))[1] + 1)
    return sorted(out.values(), key=lambda t: t[0])


def lam_Z(s, Qs):
    """pi^-s Gamma(s) Z_P(s), by Riemann's splitting of the theta integral (the form is unimodular). The value is of
    size e^(-pi |Im s| / 2) and the terms decay as e^(-pi Q), so the sum is cut where e^(-pi Q) is 15 digits below it."""
    qcut = abs(mp.im(s)) / 2 + 11
    return mp.fsum(m * (mp.gammainc(s, mp.pi * q) / (mp.pi * q) ** s + mp.gammainc(2 - s, mp.pi * q) / (mp.pi * q) ** (2 - s)) for q, m in Qs if q <= qcut) - 1 / s - 1 / (2 - s)


def predict(point, K, zs, taus):
    """The signal e^{-tau/2} [F_K - main - 1] from the explicit formula: no fitted constant. Returns its parts, the amplitudes
    A_rho and a precision check. Gamma(rho) is of size e^(-pi gamma / 2), so lam_Z(rho), a sum of terms of size up to 1, loses
    about 0.68 gamma digits to cancellation: at the moving point below, a fixed 60 digits leave about 25 correct digits at
    gamma = 58 but 6 at gamma = 87. So the working precision is 0.7 gamma_max + 25 digits; point() and the values of Q_P are
    computed at it, and lam_Z at the largest zero of L is computed again at 15 more digits."""
    gmax = max(float(g) for lst in zs.values() for g in lst); dps = int(0.7 * gmax) + 25; amps, lams = {}, {}
    with mp.workdps(dps):
        z, y = point(); Qs = epstein_values(z, y, gmax / 2 + 11); fact = mp.factorial(K)
        for name, lst in zs.items():
            for gam in lst:
                rho = mp.mpc(0.5, gam); lams[(name, gam)] = lam_Z(rho, Qs)
                dK = mp.zeta(rho, derivative=1) * mp.dirichlet(rho, CHI) if name == "zeta" else mp.zeta(rho) * mp.dirichlet(rho, CHI, derivative=1)
                res = 2 ** (rho / 2) * lams[(name, gam)] * mp.pi ** rho / mp.gamma(rho) / (4 * dK)
                amps[(name, float(gam))] = complex(res * fact / mp.fprod(rho + j for j in range(K + 1)))
        low = [complex(2 ** (-mp.mpf(j) / 2) * lam_Z(mp.mpf(2 + j), Qs) / (4 * mp.pi ** (-(1 + j)) * mp.gamma(1 + j) * mp.zeta(1 + j) * mp.dirichlet(1 + j, CHI)) * (-1) ** j * mp.binomial(K, j))
               for j in range(1, K + 1)]                 # the poles of the kernel at s = -j: D_p(-j) = 2^(-j/2) Lam_Z(2 + j) / (4 Lam_K(1 + j))
    gtop = max(zs["L"])
    with mp.workdps(dps + 15):
        z, y = point(); err = float(abs(lam_Z(mp.mpc(0.5, gtop), epstein_values(z, y, float(gtop) / 2 + 11)) / lams[("L", gtop)] - 1))
    assert err < 1e-15, err
    part = {name: sum((2 * (a * np.exp(1j * g * taus)).real for (nm, g), a in amps.items() if nm == name), np.zeros(len(taus))) for name in zs}
    return part, sum(c.real * np.exp(-(j + 0.5) * taus) for j, c in enumerate(low, 1)), amps, (dps, float(gtop), err)


def compare(g, taus, point, K, zs, H, label):
    part, low, amps, (dps, gtop, err) = predict(point, K, zs, taus); keys = sorted(amps, key=lambda k: k[1]); rms = lambda v: float(np.sqrt(np.mean(v ** 2)))
    full, noz, noL = g - part["L"] - part["zeta"] - low, g - part["L"] - low, g - part["zeta"] - low
    print(f"   {label}: explicit formula against the count, nothing fitted ({len(keys)} zeros below {H:g}: {len(zs['L'])} of L, {len(zs['zeta'])} of zeta;"
          f" tau from {taus[0]:.2f} to {taus[-1]:.2f} in steps of {taus[1] - taus[0]:.2f}):")
    print(f"      {dps} digits; lam_Z at the largest zero of L, gamma = {gtop:.4f}, changes by {err:.0e} (relative) at {dps + 15} digits")
    print(f"      rms of the signal {rms(g):.2e};  of signal - formula {rms(full):.2e};  with the zeros of zeta left out {rms(noz):.2e}, {rms(noz) / rms(full):.1f} times as large;"
          f"  with the zeros of L left out {rms(noL):.2e}")
    print("      |A_rho| from the formula (rho = 1/2 + i gamma and its conjugate add 2 |A_rho| cos(gamma tau + arg A_rho) to the signal):  "
          + "  ".join(f"{k[0]} {k[1]:.4f}: {abs(amps[k]):.2e}" for k in keys if k[1] < 26.5))
    basis = lambda gam: np.column_stack([np.cos(gam * taus), -np.sin(gam * taus)])          # 2 Re(A e^{i gamma tau}) = 2 Re A cos - 2 Im A sin
    fit = lambda gam, v: complex(*np.linalg.lstsq(basis(gam), v, rcond=None)[0])
    allz = [float(x) for lst in zs.values() for x in lst]; null = [abs(fit(f, full)) for f in np.arange(5.0, 55.0, 0.1) if min(abs(f - x) for x in allz) >= 0.5]
    print("      projection test: c cos(gamma tau) - s sin(gamma tau) fitted to the signal minus all other terms of the formula; c + i s against the predicted 2 A_rho.")
    print(f"      The same fit to signal - formula at the {len(null)} frequencies 5.0, 5.1, ..., 54.9 that are 0.5 or more from every zero gives"
          f" |c + i s| <= {max(null):.1e}, median {np.median(null):.1e}:")
    for k in keys:
        if k[0] == "zeta" and k[1] < 26.5:
            pred = 2 * amps[k]; got = fit(k[1], full + (pred * np.exp(1j * k[1] * taus)).real)
            print(f"         zeta {k[1]:.4f}:  fitted {got:.3e},  predicted {pred:.3e},  |difference| {abs(got - pred):.1e}")


def pencil(g, taus, order, zs, label):
    n = len(g); L = n // 2; dt = taus[1] - taus[0]
    Y = np.array([g[i:i + L + 1] for i in range(n - L)]); U, s, Vh = np.linalg.svd(Y, full_matrices=False)
    V = Vh[:order].conj().T; ev = np.linalg.eigvals(np.linalg.pinv(V[:-1]) @ V[1:]); ex = np.log(ev.astype(complex)) / dt
    amps = np.linalg.lstsq(np.exp(np.outer(taus - taus[0], ex)), g, rcond=None)[0]
    rows = sorted(((x, a) for x, a in zip(ex, amps) if x.imag > 0.5), key=lambda q: q[0].imag)
    print(f"   {label}: matrix pencil of order {order}.   frequency   nearest zero (of)   difference   growth rate   |amplitude|")
    for x, a in rows:
        name, z = min(((nm, float(z)) for nm, lst in zs.items() for z in lst), key=lambda q: abs(q[1] - x.imag))
        print(f"      {x.imag:9.4f}   {z:9.4f} ({name:5s})   {x.imag - z:+9.1e}   {x.real:+7.3f}   {abs(a):.1e}")


def signal(cuts_tau, P, K, dps):
    """e^{-tau/2} [F_K(e^tau) - (3/G) e^{2 tau} / ((K+1)(K+2)) - 1] from the power sums P[i][j] = sum_{E <= e^tau_i} E^j, at dps digits."""
    out = []
    with mp.workdps(dps):
        for tau, Pi in zip(cuts_tau, P):
            T = mp.exp(mp.mpf(tau)); F = mp.fsum(mp.binomial(K, j) * (-1 / T) ** j * Pi[j] for j in range(K + 1))
            out.append(float(mp.exp(-mp.mpf(tau) / 2) * (F - 3 / mp.catalan * T ** 2 / ((K + 1) * (K + 2)) - 1)))
    return np.array(out)


def rest(N=20_000_000, K=4):
    t0 = time.time(); f = np.arange(N + 1, dtype=np.int64); isp = np.ones(N + 1, bool); isp[:2] = False       # f(t) = t prod (1 - chi(p)/p)
    for p in range(2, N + 1):
        if isp[p]:
            isp[2 * p::p] = False
            if p > 2: f[p::p] = f[p::p] // p * (p - (1 if p % 4 == 1 else -1))
    r = 6 * f; r[::2] = 0; del f, isp; cs = np.cumsum(r)                                                          # r[t] = a(t), cs[T] = N(T)
    with mp.workdps(30):                     # the sharp count has an error R(T) = O(T log T), not O(T) (see the header); the zeros show only after smoothing
        c = 1.5 / mp.catalan; cf = float(c)
        print(f"5. observer at rest: lattice light rays of energy <= T, N(T), against 3 T^2 / (2 G) = {cf:.6f} T^2   (sieve {time.time() - t0:.0f}s)")
        print("   R(T) = N(T) - 3 T^2 / (2 G) at T = 10^k: single values, not bounds. They run high: 10^k - 1 is divisible by 3 (indeed by 9), see below.")
        for T in [10 ** k for k in range(3, 9) if 10 ** k <= N]:
            R = mp.mpf(int(cs[T])) - c * T * T
            print(f"      T = {T:>9d}: N = {int(cs[T])},  R = {float(R):+.1f},  R/T = {float(R / T):+.4f};   the jump of N at t = T - 1 is a(t) = {r[T - 1] / (T - 1):.2f} t")
    print("   N jumps by a(t) at odd t and 3 T^2 / (2 G) is continuous, so |R| >= a(t)/2 just before or just after t. R(T)/T over all real T, by decade:")
    print(f"      {'T in':12s} {'min R/T':>8s} {'max R/T':>8s}   {'at even T: mean':>15s} {'rms':>6s} {'mean if 3 | T - 1':>18s}   largest a(t)/t, at t")
    num = lambda v: (f"{v:.0e}" if str(v).rstrip("0") == "1" else f"{v:.6g}").replace("e+0", "e")     # 10^k as 1ek, other N in full
    ext, jm = [0.0, 0.0], np.zeros(4)                                          # extremes of R/T; sums and counts of a(t)/t over odd t, and over odd t with 3 | t
    for k in range(len(str(N - 1))):
        lo, hi = 10 ** k, min(10 ** (k + 1), N); mn, mx, ev, e3, best = np.inf, -np.inf, np.zeros(3), np.zeros(2), (0.0, 0)
        for a in range(lo, hi, 1 << 21):                                       # in chunks, to keep the memory small
            b = min(a + (1 << 21), hi); ti = np.arange(a, b); t = ti.astype(float); C = cs[a:b].astype(float); jr = r[a:b] / t; j = int(jr.argmax())
            up, dn = C / t - cf * t, C / (t + 1) - cf * (t + 1)                 # R(T)/T at T = t and as T -> t + 1 from below: it decreases between jumps
            u, u3, od = up[ti % 2 == 0], up[ti % 6 == 4], ti % 2 == 1; o3 = od & (ti % 3 == 0); mn, mx = min(mn, dn.min()), max(mx, up.max())
            ev += [u.sum(), (u * u).sum(), u.size]; e3 += [u3.sum(), u3.size]; jm += [jr[od].sum(), od.sum(), jr[o3].sum(), o3.sum()]
            if jr[j] > best[0]: best = (jr[j], a + j)
        ext = [min(ext[0], mn), max(ext[1], mx)]
        print(f"      {f'[{num(lo)}, {num(hi)})':12s} {mn:+8.3f} {mx:+8.3f}   {ev[0] / ev[2]:+15.3f} {math.sqrt(ev[1] / ev[2]):6.3f} {e3[0] / e3[1]:+18.3f}"
              f"   {best[0]:7.3f}, t = {best[1]} = {' * '.join(map(str, factor(best[1])))}")
    print(f"   so |R(T)| <= {math.ceil(100 * max(-ext[0], ext[1])) / 100:.2f} T for 1 <= T <= {num(N)}." + f" The mean of a(t)/t over odd t < N is {jm[0] / jm[1]:.4f} (6/G = {4 * cf:.4f});"
          f" over odd t divisible by 3, as 10^k - 1 is, it is {jm[2] / jm[3]:.4f}. Hence R(T)/T runs high when 3 | T - 1, and at T = 10^k.")
    taus = np.arange(2.0, math.log(N) - 0.01, 0.05); cuts = [int(math.exp(t)) for t in taus]; acc = [0] * (K + 1); P = []; lo = 1
    for x in cuts:
        bl = r[lo:x + 1].tolist(); ns = range(lo, x + 1)
        for j in range(K + 1): acc[j] += sum(b * n ** j for b, n in zip(bl, ns)) if j else sum(bl)
        P.append(acc[:]); lo = x + 1
    gi = signal(taus, P, K, 60)                         # the sum over t <= e^tau needs the power sums up to floor(e^tau) only
    zs = {"L": zeros("L", 45.0), "zeta": zeros("zeta", 45.0)}
    print("   zeros of L(1/2 + it, chi):", [round(float(z), 4) for z in zs["L"]]); print("   zeros of zeta(1/2 + it):  ", [round(float(z), 4) for z in zs["zeta"]])
    for order in (24, 32): pencil(gi, taus, order, zs, "at rest")
    H = 60.0; zs = {"L": zeros("L", H), "zeta": zeros("zeta", H)}; m = taus >= 4.0
    compare(gi[m], taus[m], lambda: (-(1 + mp.mpc(0, 1)) / 2, 1 / mp.sqrt(2)), K, zs, H, "at rest")
    print(f"   total {time.time() - t0:.0f}s")


def moving(T=4000.0, K=3, z=0.31 + 0.17j, y=0.9):
    t0 = time.time(); X = math.sqrt(2) * y * T; taus = np.arange(2.0, math.log(T) - 0.01, 0.05); cuts = np.exp(taus); P = np.zeros((len(cuts), K + 1)); tot = 0; chk = 0.0
    Sp = np.array([[abs(z) ** 2 + y * y, z], [np.conj(z), 1]]) / (math.sqrt(2) * y); a, c, b1, b2 = coords(Sp); pv = PHI @ np.array([a, c, b1, b2])
    print(f"5'. moving observer: the point (z, y) = ({z}, {y}) of H^3, 4-velocity (t, x, y, z) = {np.round(pv, 5).tolist()}, norm {pv @ ETA @ pv:+.6f}")
    r2 = int(math.sqrt(X) / y) + 1
    for m2 in range(-r2, r2 + 1):                       # v = (v1, v2), v2 = m1 + i m2;  E = (|v1 - z v2|^2 + y^2 |v2|^2) / (sqrt 2 y)
        m1 = np.arange(-r2, r2 + 1); v2 = m1 + 1j * m2; rem = X - y * y * np.abs(v2) ** 2; v2 = v2[rem > 0]; rem = rem[rem > 0]
        for w, rr in zip(v2, rem):
            ctr = z * w; rad = math.sqrt(rr); n1 = np.arange(math.ceil(ctr.real - rad), math.floor(ctr.real + rad) + 1); n2 = np.arange(math.ceil(ctr.imag - rad), math.floor(ctr.imag + rad) + 1)
            A, Bm = np.meshgrid(n1, n2, indexing="ij"); d2 = (A - ctr.real) ** 2 + (Bm - ctr.imag) ** 2; keep = d2 <= rr; A, Bm, d2 = A[keep], Bm[keep], d2[keep]
            if A.size == 0: continue
            E = (d2 + y * y * abs(w) ** 2) / (math.sqrt(2) * y)
            aa = A * A + Bm * Bm; cc = int(round(abs(w) ** 2)); bb1 = A * int(w.real) + Bm * int(w.imag); bb2 = Bm * int(w.real) - A * int(w.imag)      # b = v1 conj(v2)
            t = aa + cc + bb1 + bb2; xx = aa + bb1 + bb2; yy = -cc - bb1 - bb2; zz = bb1 - bb2
            prim = np.gcd(np.gcd(t, xx), np.gcd(yy, zz)) == 1; prim &= t > 0
            if chk < 1e-9 and prim.any(): chk = float(np.abs(E[prim] - (pv[0] * t[prim] - pv[1] * xx[prim] - pv[2] * yy[prim] - pv[3] * zz[prim])).max()) + 1e-300
            E = E[prim]; tot += E.size; idx = np.searchsorted(cuts, E)
            for j in range(K + 1): P[:, j] += np.bincount(idx, weights=E ** j, minlength=len(cuts) + 1)[:len(cuts)]
    P = np.cumsum(P, axis=0) / 4                         # each light ray comes from four vectors v (the units)
    print(f"   {tot // 4} lattice light rays of energy <= {T:g} seen by this observer; 3 T^2 / (2 G) = {float(1.5 / mp.catalan * T * T):.0f};  E = -p . l checked to {chk:.1e}   ({time.time() - t0:.0f}s)")
    g = signal(taus, [[mp.mpf(float(v)) for v in row] for row in P], K, 40)
    zs = {"L": zeros("L", 45.0), "zeta": zeros("zeta", 45.0)}
    print(f"   the matrix pencil on tau from {taus[20]:.2f} to {taus[-1]:.2f} is shown for comparison only and is not evidence: on so short a range it does not"
          " resolve the zeros reliably (several of its growth rates are far from 0 and its frequencies move with the order). The evidence for the zeros of zeta is the explicit formula after it.")
    for order in (16, 22): pencil(g[20:], taus[20:], order, zs, "moving")
    H = 60.0; zs = {"L": zeros("L", H), "zeta": zeros("zeta", H)}; m = taus >= 4.0
    compare(g[m], taus[m], lambda: (mp.mpf(str(z.real)) + mp.mpc(0, 1) * mp.mpf(str(z.imag)), mp.mpf(str(y))), K, zs, H, "moving")
    print(f"   total {time.time() - t0:.0f}s")


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "moving": moving(float(sys.argv[2]) if len(sys.argv) > 2 else 4000.0)
    else: checks(); rest(int(float(sys.argv[1])) if len(sys.argv) > 1 else 20_000_000)
