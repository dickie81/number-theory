# The generation channel rings: the falling-front signal of the triplets' cusp channel over Q(sqrt-7), measured.
# The channel's coefficients are
#   B(n) = sum over ideals I of norm n, prime to p = (w), of lambda(I) phi(I),   lambda((a)) = eps(a) a,
# with eps(a) = +-1 the class of a in (O/p^2)^x = (Z/4)^x (w -> 2), phi the Euler function of ideals, and
#   sum B(n) n^{-s} = L(lambda, s - 1) / L(lambda, s),
# where L(lambda, s) is the L-function of the CM newform 28.2.d.a (generation_channel.py). Unlike the rotating
# universes' channels (fermion_ring.py), B(n) is not real: L(lambda, s) is not self-dual. So the signal
#   e^{-5 tau / 2} sum B(n) (1 - n e^{-tau})_+^4
# is complex, and it should ring at +t for each zero 1 + i t of L(lambda, s) and at -t for each zero 1 - i t, with decay
# rate 3/2 if the zeros lie on the line: different frequencies on the two sides. The coefficients are exact in Z[w]
# (w^2 = w - 2); the zeros up to height 26 are recomputed from the theta series in the same run, and the fit, which never
# sees them, is compared with them: the k-th frequency of each sign beside the k-th zero of that sign, so that a skipped
# zero would show. (The pencil uses the plain transpose of the right singular vectors; see the note at the fit.)
#   python3 generation_ring.py [N]
import sys, os, math, time; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, mpmath as mp
import generation_channel as gc

N = int(float(sys.argv[1])) if len(sys.argv) > 1 else 20_000_000
K = 4
t0 = time.time()


def mul(u, v):              # (a, b) = a + b w in Z[w], w^2 = w - 2
    return (u[0] * v[0] - 2 * u[1] * v[1], u[0] * v[1] + u[1] * v[0] + u[1] * v[1])


def conj(u):                # w -> 1 - w
    return (u[0] + u[1], -u[1])


def norm(u):
    return u[0] * u[0] + u[0] * u[1] + 2 * u[1] * u[1]


def lam(u):                 # lambda((u)) = eps(u) u, for u prime to p (first coordinate odd)
    assert u[0] % 2 == 1
    e = 1 if (u[0] + 2 * u[1]) % 4 == 1 else -1
    return (e * u[0], e * u[1])


def pw(u, k):
    o = (1, 0)
    for _ in range(k):
        o = mul(o, u)
    return o


def sqrt_mod(a, p):         # Tonelli-Shanks
    a %= p
    if p % 4 == 3:
        r = pow(a, (p + 1) // 4, p)
    else:
        q, s = p - 1, 0
        while q % 2 == 0:
            q //= 2; s += 1
        z = 2
        while pow(z, (p - 1) // 2, p) != p - 1:
            z += 1
        m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
        while t != 1:
            i, t2 = 0, t
            while t2 != 1:
                t2 = t2 * t2 % p; i += 1
            b = pow(c, 1 << (m - i - 1), p)
            m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    assert r * r % p == a
    return r


def split_gen(p):           # a generator of a prime above the odd split prime p, by Lagrange reduction of (p, w - c)
    c = (1 + sqrt_mod(-7, p)) * pow(2, -1, p) % p
    assert (c * c - c + 2) % p == 0
    b2 = lambda u, v: 2 * u[0] * v[0] + u[0] * v[1] + u[1] * v[0] + 4 * u[1] * v[1]
    v1, v2 = (p, 0), (-c, 1)
    while True:
        if norm(v1) > norm(v2):
            v1, v2 = v2, v1
        q1 = norm(v1)
        m = (b2(v1, v2) + q1) // (2 * q1)
        if m == 0:
            break
        v2 = (v2[0] - m * v1[0], v2[1] - m * v1[1])
    assert norm(v1) == p
    return v1


def loc(p, k):              # B(p^k) in Z[w]
    phi = lambda i: 1 if i == 0 else p ** i - p ** (i - 1)
    if p == 2:              # only pbar = (1 - w) is prime to p
        return mul(pw(lam((1, -1)), k), (phi(k), 0))
    if p == 7:              # (sqrt-7) = (2w - 1)
        return mul(pw(lam((-1, 2)), k), (phi(k), 0))
    if p % 7 in (1, 2, 4):  # split
        a = split_gen(p)
        u, v = lam(a), lam(conj(a))
        tot = (0, 0)
        for i in range(k + 1):
            c = mul(pw(u, i), pw(v, k - i)); f = phi(i) * phi(k - i)
            tot = (tot[0] + c[0] * f, tot[1] + c[1] * f)
        return tot
    if k % 2:               # inert
        return (0, 0)
    e = 1 if p % 4 == 1 else -1
    return ((e * p) ** (k // 2) * (p ** k - p ** (k - 2)), 0)


isp = np.ones(N + 1, bool); isp[:2] = False
for p in range(2, math.isqrt(N) + 1):
    if isp[p]:
        isp[p * p::p] = False
Bx = np.ones(N + 1, np.int64); By = np.zeros(N + 1, np.int64); Bx[0] = 0


def apply(idx, c):
    ax, ay = Bx[idx], By[idx]
    Bx[idx], By[idx] = ax * c[0] - 2 * ay * c[1], ax * c[1] + ay * c[0] + ay * c[1]


for p in np.nonzero(isp)[0].tolist():
    if p * p <= N:
        k, pk = 1, p
        while pk <= N:
            idx = np.arange(pk, N + 1, pk); idx = idx[(idx // pk) % p != 0]
            apply(idx, loc(p, k)); k += 1; pk *= p
    else:
        c = loc(p, 1)
        if c == (0, 0):
            Bx[p::p] = 0; By[p::p] = 0
        else:
            apply(slice(p, None, p), c)
assert np.abs(Bx).max() < 2 ** 60 and np.abs(By).max() < 2 ** 60
W = complex(gc.W)
a = gc.coefficients(3000)
ok = all(abs((int(Bx[p]) + int(By[p]) * W) - (p - 1) * complex(a[p])) < 1e-6 for p in range(2, 3000) if isp[p])
print(f"N = {N}: B(p) = (p - 1) a_p of 28.2.d.a at every prime below 3000: {ok}   (sieve {time.time() - t0:.0f}s)",
      flush=True)
assert ok
mp.mp.dps = 30
Wm = gc.W
LL = lambda s: mp.fsum(a[n] * mp.mpf(n) ** -s for n in range(1, 3001))
ds = mp.fsum((int(Bx[n]) + int(By[n]) * Wm) * mp.mpf(n) ** -6 for n in range(1, min(N, 300000) + 1))
print("Dirichlet series at s = 6:", mp.nstr(ds, 12), "  L(5) / L(6) =", mp.nstr(LL(5) / LL(6), 12), flush=True)

# the falling-front signal, from exact partial sums P_j(x) = sum_{n <= x} B(n) n^j (both coordinates)
taus = np.arange(2.0, math.log(N) - 0.01, 0.05)
xcut = [int(math.exp(t)) for t in taus]
accx = [0] * (K + 1); accy = [0] * (K + 1); P = []; lo = 1
for x in xcut:
    bx = Bx[lo:x + 1].tolist(); by = By[lo:x + 1].tolist(); ns = range(lo, x + 1)
    for j in range(K + 1):
        if j:
            accx[j] += sum(b * n ** j for b, n in zip(bx, ns)); accy[j] += sum(b * n ** j for b, n in zip(by, ns))
        else:
            accx[j] += sum(bx); accy[j] += sum(by)
    P.append((accx[:], accy[:])); lo = x + 1
mp.mp.dps = 60
Wm = mp.mpc(mp.mpf(1) / 2, mp.sqrt(7) / 2)
S = []
for t, (px, py) in zip(taus, P):
    tt = mp.mpf(t)
    v = mp.exp(-mp.mpf(5) / 2 * tt) * mp.fsum(mp.binomial(K, j) * (-mp.exp(-tt)) ** j * (px[j] + py[j] * Wm)
                                              for j in range(K + 1))
    S.append(complex(v))
S = np.array(S)
print(f"signal built ({time.time() - t0:.0f}s)", flush=True)

# the zeros of L(lambda, s) on Re s = 1 up to height TZ, found from the theta series by a scan as in
# generation_channel.py (Lambda(1 + it) / sqrt(w) is real there), each confirmed by a second split of the Mellin integral
mp.mp.dps = 30
TZ = 26.0
az = gc.coefficients(400)
wf = mp.mpc(mp.sqrt(7) / 4, mp.mpf(3) / 4)
root = mp.sqrt(wf)
Z = lambda t: (gc.Lambda(az, mp.mpc(1, t), wf) / root).real
zeros, prev = [], None
for k in range(int(2 * TZ / 0.1) + 1):
    t = -TZ + k * 0.1
    v = Z(t)
    if prev is not None and prev[1] * v < 0:
        z = mp.findroot(Z, (prev[0], t), solver='anderson')
        assert abs(gc.Lambda(az, mp.mpc(1, z), wf, c=mp.mpf('1.37'), nterms=140)) < 1e-10, z
        zeros.append(float(z))
    prev = (t, v)
zpos = sorted(z for z in zeros if z > 0)
zneg = sorted(-z for z in zeros if z < 0)
print(f"zeros 1 + i t, 0 < t < {TZ}:", [round(z, 5) for z in zpos])
print(f"zeros 1 - i t, 0 < t < {TZ}:", [round(z, 5) for z in zneg], f"  ({time.time() - t0:.0f}s)", flush=True)

g = S * np.exp(1.5 * taus); n = len(g); L = n // 2; dt = 0.05
Yh = np.array([g[i:i + L + 1] for i in range(n - L)]); U, s, Vh = np.linalg.svd(Yh, full_matrices=False)
for Mo in (24, 32, 40):
    V = Vh[:Mo].T           # the plain transpose: the rows of Vh carry z^j, so Vh.conj().T would carry conj(z)^j and
    #                         return every frequency with its sign flipped (harmless for a real signal, not here)
    z = np.linalg.eigvals(np.linalg.pinv(V[:-1]) @ V[1:]); ex = np.log(z.astype(complex)) / dt
    amps = np.linalg.lstsq(np.exp(np.outer(taus - taus[0], ex)), g, rcond=None)[0]
    for sign, zs in ((+1, zpos), (-1, zneg)):
        rows = sorted([(x, am) for x, am in zip(ex, amps) if sign * x.imag > 0.5], key=lambda q: abs(q[0].imag))
        print(f"matrix pencil, order {Mo}, {'positive' if sign > 0 else 'negative'} frequencies: {len(rows)}, "
              f"{sum(abs(x.imag) <= TZ for x, _ in rows)} below {TZ:g}."
              "   k   |frequency|   k-th zero   difference   decay rate   |amplitude|")
        for k, (x, am) in enumerate(rows):
            if abs(x.imag) > TZ:
                break
            zk = zs[k] if k < len(zs) else float("nan")
            print(f"   {k + 1:2d}   {abs(x.imag):10.4f}   {zk:10.4f}   {abs(x.imag) - zk:+9.1e}   {1.5 - x.real:8.4f}"
                  f"   {abs(am):.1e}")
print(f"total {time.time() - t0:.0f}s")
