# The L-function of an even (PGL-invariant) Picard eigenform, photon or scalar, from its Hejhal coefficients.
#   python3 photon_L.py field mu [Nmax]
# Along the axis z = 0 (the geodesic joining the cusps 0 and oo) the inversion S acts by y -> 1/y. For a photon the
# vertical component of the 1-form flips sign (dy -> -dy/y^2), for a scalar it does not, so with
#   Lam(s) = pi^{-2s} Gamma(s + a) Gamma(s + b) L(s),   L(s) = sum_n a(n) n^{-s} = sum over ideals of lambda(I) N(I)^{-s},
#   photon: a, b = 1/2 +- i mu/2,  eps = -1;      scalar: a, b = +- i r/2,  eps = +1,
# Lam(s) = eps Lam(1 - s). The test: phi(x) = sum a(n) W(n x) must satisfy phi(1/x) = eps x phi(x), W the inverse Mellin
# transform of the gamma factor. Zeros on the critical line from a rotated-contour Mellin integral.
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, mpmath as mp, time
from bianchi import Setup, FIELD

field, mu = sys.argv[1], float(sys.argv[2]); Nmax = int(sys.argv[3]) if len(sys.argv) > 3 else 200
t0 = time.time(); mp.mp.dps = 20


def solve(R, Ys):
    S = Setup("i", R, Ys); V, sc = FIELD[field](S, mu); _, s, Vh = np.linalg.svd(V, full_matrices=False)
    c = Vh[-1].conj() / sc; d = {m: c[i] for i, m in enumerate(S.ms)}
    to_m = lambda a: (int(round((1j * np.conj(a)).real)), int(round((1j * np.conj(a)).imag)))   # k = i conj(alpha) on Z[i]
    one = d[to_m(1)]; return (lambda a: (d[to_m(a)] / one).real), s[-1], s[-2]


cA, sa, sb = solve(20, [0.24, 0.31]); cB, _, _ = solve(18, [0.27, 0.35])
print(f"{field} mu={mu}: smin={sa:.1e} next={sb:.2f}; c(i)/c(1) = {cA(1j):+.6f} (even form needs +1)  ({time.time() - t0:.0f}s)", flush=True)

# Gaussian primes up to norm Nmax (one generator per ideal), Hecke eigenvalues, prime-power recursion (trivial central char)
primes = {}
for p in range(2, Nmax + 1):
    if all(p % q for q in range(2, int(p ** 0.5) + 1)):
        if p == 2: primes[2] = [("ram", 1 + 1j)]
        elif p % 4 == 3:
            if p * p <= Nmax: primes[p] = [("inert", p)]
        else:
            a = next(a for a in range(1, p) if round((p - a * a) ** 0.5) ** 2 == p - a * a); b = round((p - a * a) ** 0.5)
            primes[p] = [("split", complex(a, b)), ("split", complex(a, -b))]
worst = 0
def lam_pow(pi, e, N):
    l0, l1 = 1.0, cA(pi)
    global worst; worst = max(worst, abs(cA(pi) - cB(pi)) if N <= 100 else worst)
    out = [l0, l1]
    for _ in range(e - 1): out.append(l1 * out[-1] - out[-2])
    return out
a = np.zeros(Nmax + 1); a[1] = 1.0
local = {}
for p, fac in primes.items():
    e = 0; loc = {0: 1.0}
    if fac[0][0] == "ram":
        L_ = lam_pow(fac[0][1], int(np.log2(Nmax)) + 1, 2); loc = {k: L_[k] for k in range(len(L_)) if 2 ** k <= Nmax}
    elif fac[0][0] == "inert":
        kmax = int(np.log(Nmax) / np.log(p * p)); L_ = lam_pow(p, kmax + 1, p * p); loc = {2 * k: L_[k] for k in range(kmax + 1)}
    else:
        emax = int(np.log(Nmax) / np.log(p)); L1 = lam_pow(fac[0][1], emax + 1, p); L2 = lam_pow(fac[1][1], emax + 1, p)
        loc = {e: sum(L1[j] * L2[e - j] for j in range(e + 1)) for e in range(emax + 1)}
    local[p] = loc
for n in range(2, Nmax + 1):
    m, v = n, 1.0
    for p in local:
        if m % p == 0:
            e = 0
            while m % p == 0: m //= p; e += 1
            v *= local[p].get(e, 0.0)
        if m == 1: break
    a[n] = v if m == 1 else 0.0
print(f"a(n) built for n <= {Nmax} from {sum(len(f) for f in primes.values())} prime ideals; two-setup coefficient diff (N<=100) {worst:.1e}")
print("  a(2..13):", " ".join(f"{a[n]:+.4f}" for n in range(2, 14)))

eps = -1 if field == "photon" else 1
nu = mp.mpc(0, mu)                                          # K-Bessel order
pre = (lambda x: 2 * mp.pi * mp.sqrt(x)) if field == "photon" else (lambda x: 2)   # W(x) = pre(x) * K_nu(2 pi sqrt x)
def W(x): return pre(x) * mp.besselk(nu, 2 * mp.pi * mp.sqrt(x))
def phi(x): return mp.fsum(a[n] * W(n * x) for n in range(1, Nmax + 1) if a[n] != 0)
print("functional equation phi(1/x) = eps x phi(x), eps =", eps)
for x in [mp.mpf("1.25"), mp.mpf("1.6"), mp.mpf("1.3") * mp.expjpi(0.25)]:
    l, r = phi(1 / x), eps * x * phi(x); print(f"  x={mp.nstr(x, 4)}: phi(1/x)={mp.nstr(l, 8)}  eps*x*phi(x)={mp.nstr(r, 8)}  rel diff {mp.nstr(abs(l - r) / abs(l), 2)}", flush=True)
    l2 = -eps * x * phi(x); print(f"            (wrong sign would give rel diff {mp.nstr(abs(l - l2) / abs(l), 2)})")

# Lam(1/2 + i g) = e^{i th s} [ int_1^oo phi(r e^{i th}) r^s dr/r + eps e^{-i th} int_1^oo phi(r e^{-i th}) r^{1-s} dr/r ]
def Lam_grid(th, gs, U=np.log(60.0), nodes=120):
    xs, ws = np.polynomial.legendre.leggauss(nodes); us = (xs + 1) * U / 2; ws = ws * U / 2
    Pp = [phi(mp.e ** u * mp.expj(th)) for u in us]; Pm = [phi(mp.e ** u * mp.expj(-th)) for u in us]
    out = []
    for g in gs:
        s = mp.mpc(0.5, g)
        I1 = mp.fsum(w * Pp[j] * mp.e ** (us[j] * s) for j, w in enumerate(ws))
        I2 = mp.fsum(w * Pm[j] * mp.e ** (us[j] * (1 - s)) for j, w in enumerate(ws))
        lam = mp.expj(th * s) * (I1 + eps * mp.expj(-th) * I2)
        gam = mp.pi ** (-2 * s) * (mp.gamma(s + 0.5 + 0.5j * mu) * mp.gamma(s + 0.5 - 0.5j * mu) if field == "photon"
                                    else mp.gamma(s + 0.5j * mu) * mp.gamma(s - 0.5j * mu))
        out.append(lam / gam)                                                       # = L(1/2 + i g)
    return out
gs = np.arange(0.0, 12.01, 0.05)
for th in [0.55 * np.pi, 0.65 * np.pi]:
    Ls = Lam_grid(th, gs); print(f"theta = {th / np.pi:.2f} pi  ({time.time() - t0:.0f}s)", flush=True)
    Lr = np.array([complex(v) for v in Ls]); np.save(f"L_{field}_{mu}_{th / np.pi:.2f}.npy", np.vstack([gs, Lr]))
    # Z(g): L(1/2+ig) times the unit phase making it real (self-dual, real coefficients)
    ph = np.exp(1j * np.unwrap(np.angle(Lr))); print("  |L(1/2)| =", f"{abs(Lr[0]):.2e}", "  L(1/2 + 0.05i) =", f"{Lr[1]:.3e}")
    mag = np.abs(Lr); zs = [gs[i] for i in range(1, len(gs) - 1) if mag[i] < mag[i - 1] and mag[i] < mag[i + 1] and mag[i] < 0.2 * np.median(mag)]
    print("  zeros (local minima of |L| on the line, step 0.05):", [round(z, 2) for z in zs])
print(f"time {time.time() - t0:.0f}s")
