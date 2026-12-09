"""SL(2, Z/8): elements, conjugacy classes, exact characters and unitary irreps with rho(T) diagonal.

Built from scratch (independent of any other agent's files):
  * the 384 elements are enumerated directly;
  * the character table comes from the isotypic decomposition of the regular representation
    (eigenspaces of a random Hermitian central element), made exact by computing, for every
    class representative g of order o, the integer multiplicities of the eigenvalues
    exp(2 pi i j/o) of rho(g) from the power map;
  * each irrep is realised at high precision (mpmath) as the left ideal C[G] e_chi P_{m0} of the
    group algebra, e_chi the central idempotent (exact characters), P_{m0} the projector onto a
    T-eigenvalue of multiplicity one (all T-spectra are multiplicity free), in the orthonormal basis
    u_j proportional to P^L_{m_j} h_j e_chi P^R_{m0}, so rho(T) = diag(exp(2 pi i m_j/8)) exactly.

Conventions (README): S = [[0,-1],[1,0]], T = [[1,1],[0,1]], (ST)^3 = -1.  Elements are tuples
(a,b,c,d) = [[a,b],[c,d]] mod 8.  rho is a homomorphism: rho(g h) = rho(g) rho(h).
Phase convention: T-exponents sorted increasingly, m_1 < ... < m_d; the basis phases are fixed by a
breadth-first search from index 1 over the nonzero entries of rho(S), making rho(S)[parent, child]
real and positive (for every irrep here this makes the first row of rho(S) positive where nonzero).
Labels: '<dim><parity>:<T-exponents>', e.g. '3-:015' (rho(-1) = -1, T-exponents 0, 1, 5).
"""
import itertools
from collections import deque

import mpmath as mp
import numpy as np

N = 8
DPS = 60
mp.mp.dps = DPS


# ------------------------------------------------------------------ group
def mul(g, h):
    a, b, c, d = g
    e, f, x, y = h
    return ((a * e + b * x) % N, (a * f + b * y) % N, (c * e + d * x) % N, (c * f + d * y) % N)


def inv(g):
    a, b, c, d = g
    return (d % N, (-b) % N, (-c) % N, a % N)


def red(gamma):
    """Reduce an integer matrix ((a,b),(c,d)) or tuple (a,b,c,d) mod 8."""
    if len(gamma) == 2:
        (a, b), (c, d) = gamma
    else:
        a, b, c, d = gamma
    return (a % N, b % N, c % N, d % N)


ELEMS = [g for g in itertools.product(range(N), repeat=4) if (g[0] * g[3] - g[1] * g[2]) % N == 1]
IDX = {g: i for i, g in enumerate(ELEMS)}
G = len(ELEMS)
assert G == 384
S = (0, N - 1, 1, 0)
T = (1, 1, 0, 1)
E = (1, 0, 0, 1)
MINUS1 = (N - 1, 0, 0, N - 1)
MUL = np.array([[IDX[mul(g, h)] for h in ELEMS] for g in ELEMS])
INV = np.array([IDX[inv(g)] for g in ELEMS])
I_E, I_S, I_T, I_M1 = IDX[E], IDX[S], IDX[T], IDX[MINUS1]


def _words():
    W = {E: ''}
    parent = {E: None}
    dq = deque([E])
    while dq:
        g = dq.popleft()
        for nm, gen in (('S', S), ('T', T)):
            h = mul(g, gen)
            if h not in W:
                W[h] = W[g] + nm
                parent[h] = (g, nm)
                dq.append(h)
    return W, parent


WORDS, PARENT = _words()
BFS_ORDER = sorted(ELEMS, key=lambda g: (len(WORDS[g]), WORDS[g]))
assert len(WORDS) == G


def order(i):
    k, x = 1, i
    while x != I_E:
        x = MUL[x, i]
        k += 1
    return k


def power(i, k):
    x = I_E
    for _ in range(k % order(i)):
        x = MUL[x, i]
    return x


CLS = -np.ones(G, int)
CLASSES = []
for _i in range(G):
    if CLS[_i] >= 0:
        continue
    orb = sorted(set(int(MUL[MUL[j, _i], INV[j]]) for j in range(G)))
    for k in orb:
        CLS[k] = len(CLASSES)
    CLASSES.append(orb)
NC = len(CLASSES)
CLASS_REP = [c[0] for c in CLASSES]
CLASS_SIZE = [len(c) for c in CLASSES]
CLASS_ORDER = [order(c[0]) for c in CLASSES]

# left cosets g<T> : representatives (used by the form builders)
_seen = set()
COSET_REPS = []
for g in BFS_ORDER:
    i = IDX[g]
    if i in _seen:
        continue
    COSET_REPS.append(i)
    x = i
    for _ in range(8):
        _seen.add(int(x))
        x = MUL[x, I_T]
assert len(COSET_REPS) == G // 8


# ------------------------------------------------------------------ character table (numerical, then exact)
def _numerical_irreps():
    rng = np.random.default_rng(20261209)
    cv = {}
    for k in range(NC):
        ik = CLS[INV[CLASS_REP[k]]]
        if k in cv:
            continue
        z = rng.normal() + 1j * rng.normal()
        if ik == k:
            z = z.real
        cv[k] = z
        cv[ik] = np.conj(z)
    Z = np.zeros((G, G), complex)
    for i in range(G):
        Z[MUL[i], np.arange(G)] += cv[CLS[i]]
    ev, U = np.linalg.eigh(Z)
    groups, start = [], 0
    for k in range(1, G + 1):
        if k == G or abs(ev[k] - ev[k - 1]) > 1e-7:
            groups.append((start, k))
            start = k
    assert len(groups) == NC
    out = []
    for a, b in groups:
        Q = U[:, a:b]
        d = int(round(np.sqrt(b - a)))
        assert d * d == b - a
        # an irreducible left submodule: eigenspace of a random Hermitian right multiplication
        y = np.zeros(G, complex)
        for i in range(G):
            if y[i] != 0:
                continue
            z = rng.normal() + 1j * rng.normal()
            if INV[i] == i:
                z = z.real
            y[i] = z
            y[INV[i]] = np.conj(z)
        QY = np.zeros_like(Q)
        for g in range(G):          # (v.y)[x] = sum_g v[x g^-1] y_g
            QY += y[g] * Q[MUL[np.arange(G), INV[g]]]
        Mh = Q.conj().T @ QY
        assert np.allclose(Mh, Mh.conj().T, atol=1e-9)
        w, Wv = np.linalg.eigh(Mh)
        Uc = Q @ Wv[:, :d]
        assert abs(w[d - 1] - w[0]) < 1e-7 and (d == d * d or abs(w[d] - w[d - 1]) > 1e-7)

        def rho(i, Uc=Uc):
            return Uc.conj().T @ Uc[MUL[INV[i]]]
        # T-eigenbasis
        RT = rho(I_T)
        ew, V = np.linalg.eig(RT)
        ms = [int(round(np.angle(z) / (2 * np.pi / 8))) % 8 for z in ew]
        assert len(set(ms)) == d, 'T spectrum not multiplicity free'
        perm = np.argsort(ms)
        V = V[:, perm]
        V /= np.linalg.norm(V, axis=0)
        ms = sorted(ms)
        rhoT = {i: V.conj().T @ rho(i) @ V for i in range(G)}
        out.append((d, ms, rhoT))
    return out


_NUM = _numerical_irreps()


def _exact_char_data(rhoT):
    """For every class: (order o, multiplicities n_j of eigenvalue exp(2 pi i j/o))."""
    data = []
    for k in range(NC):
        i = CLASS_REP[k]
        o = CLASS_ORDER[k]
        ev = np.linalg.eigvals(rhoT[i])
        js = [int(round(np.angle(z) / (2 * np.pi / o))) % o for z in ev]
        assert np.allclose(ev, [np.exp(2j * np.pi * j / o) for j in js], atol=1e-8)
        n = [js.count(j) for j in range(o)]
        data.append((o, n))
    return data


def _label(d, par, ms):
    return '%d%s:%s' % (d, '+' if par > 0 else '-', ''.join(str(m) for m in ms))


IRREPS = []      # list of dicts
for d, ms, rhoT in _NUM:
    cd = _exact_char_data(rhoT)
    par = int(round(np.trace(rhoT[I_M1]).real / d))
    IRREPS.append(dict(dim=d, parity=par, texp=ms, chardata=cd, num=rhoT, label=_label(d, par, ms)))
IRREPS.sort(key=lambda r: (r['parity'] < 0, r['dim'], r['texp']))
LABELS = [r['label'] for r in IRREPS]
assert len(set(LABELS)) == NC
BY_LABEL = {r['label']: r for r in IRREPS}


def zeta(n, k=1):
    return mp.expjpi(mp.mpf(2 * k) / n)


def exact_char(r):
    """chi(class k) as mpc, from exact eigenvalue multiplicities."""
    vals = []
    for (o, n) in r['chardata']:
        vals.append(mp.fsum(n[j] * zeta(o, j) for j in range(o)) if True else None)
    return vals


def _check_char_table():
    X = [[complex(v) for v in exact_char(r)] for r in IRREPS]
    X = np.array(X)
    sz = np.array(CLASS_SIZE)
    orth = (X * sz) @ X.conj().T / G
    err = np.abs(orth - np.eye(NC)).max()
    # numeric chars vs exact
    err2 = 0
    for r in IRREPS:
        ex = exact_char(r)
        for k in range(NC):
            err2 = max(err2, abs(complex(ex[k]) - np.trace(r['num'][CLASS_REP[k]])))
    return err, err2


# ------------------------------------------------------------------ high precision irreps
def _galg_left(h, v):
    """h . v in C[G]: (h.v)[x] = v[h^-1 x]."""
    hi = INV[h]
    return [v[MUL[hi, x]] for x in range(G)]


def _PL(m, v):
    out = [mp.mpc(0)] * G
    for c in range(8):
        z = zeta(8, -c * m)
        Tc = power(I_T, c)
        w = _galg_left(Tc, v)
        for x in range(G):
            out[x] += z * w[x]
    return [o / 8 for o in out]


def _inner(u, v):
    return mp.fsum(mp.conj(a) * b for a, b in zip(u, v))


def build_hp_irrep(r):
    d, ms = r['dim'], r['texp']
    chi = exact_char(r)
    chiel = [chi[CLS[i]] for i in range(G)]
    m0 = ms[0]
    # base = e_chi P^R_{m0}: coefficient of x = d/(8G) sum_c conj chi(x T^-c) zeta^{-c m0}
    TinvPows = [power(INV[I_T], c) for c in range(8)]
    base = []
    for x in range(G):
        s = mp.mpc(0)
        for c in range(8):
            s += mp.conj(chiel[MUL[x, TinvPows[c]]]) * zeta(8, -c * m0)
        base.append(s * d / (8 * G))
    rnum = r['num']
    us = []
    for j in range(d):
        h = max(range(G), key=lambda i: abs(rnum[i][j, 0]) - 1e-9 * len(WORDS[ELEMS[i]]))
        v = _PL(ms[j], _galg_left(h, base))
        nv = mp.sqrt(_inner(v, v).real)
        us.append([x / nv for x in v])
    # rho(S) and phase fixing by BFS
    Sus = [_galg_left(I_S, u) for u in us]
    RS = mp.matrix(d, d)
    for j in range(d):
        for k in range(d):
            RS[j, k] = _inner(us[j], Sus[k])
    phase = [None] * d
    phase[0] = mp.mpc(1)
    dq = deque([0])
    while dq:
        j = dq.popleft()
        for k in range(d):
            if phase[k] is None and abs(RS[j, k]) > mp.mpf(10) ** (-30):
                # new u_k = u_k * p with  conj(phase_j) RS[j,k] p > 0
                z = mp.conj(phase[j]) * RS[j, k]
                phase[k] = abs(z) / z
                dq.append(k)
    assert all(p is not None for p in phase)
    us = [[x * phase[j] for x in us[j]] for j in range(d)]
    Sus = [_galg_left(I_S, u) for u in us]
    for j in range(d):
        for k in range(d):
            RS[j, k] = _inner(us[j], Sus[k])
    # invariance residual of span(u) under S and T
    res = mp.mpf(0)
    for k in range(d):
        w = list(Sus[k])
        for j in range(d):
            w = [a - RS[j, k] * b for a, b in zip(w, us[j])]
        res = max(res, max(abs(a) for a in w))
        Tu = _galg_left(I_T, us[k])
        res = max(res, max(abs(a - zeta(8, ms[k]) * b) for a, b in zip(Tu, us[k])))
    RT = mp.matrix(d, d)
    for j in range(d):
        RT[j, j] = zeta(8, ms[j])
    # every entry of rho(S) has real and imaginary parts of the form +-sqrt(k/8), k = 0..8:
    # replace by the exact value (closed form kept in SEX) and check the distance
    RSc = mp.matrix(d, d)
    SEX = [[None] * d for _ in range(d)]
    dist = mp.mpf(0)
    for j in range(d):
        for k in range(d):
            parts = []
            for x in (RS[j, k].real, RS[j, k].imag):
                kk = int(mp.nint(8 * x * x))
                assert abs(8 * x * x - kk) < mp.mpf(10) ** (-40), (r['label'], j, k, x)
                sg = 0 if kk == 0 else (1 if x > 0 else -1)
                parts.append((sg, kk))
            SEX[j][k] = parts
            RSc[j, k] = mp.mpc(parts[0][0] * mp.sqrt(mp.mpf(parts[0][1]) / 8),
                               parts[1][0] * mp.sqrt(mp.mpf(parts[1][1]) / 8))
            dist = max(dist, abs(RSc[j, k] - RS[j, k]))
    return RSc, RT, max(res, dist), SEX


def all_rho(RS, RT):
    """rho(g) for all 384 elements, via the BFS words (right multiplication by S, T)."""
    d = RS.rows
    out = {E: mp.eye(d)}
    for g in BFS_ORDER[1:]:
        p, nm = PARENT[g]
        out[g] = out[p] * (RS if nm == 'S' else RT)
    return out


if __name__ == '__main__':
    import json
    import sys
    import time
    t0 = time.time()
    err, err2 = _check_char_table()
    print('classes', NC, 'sizes', CLASS_SIZE)
    print('orders', CLASS_ORDER)
    print('character orthonormality error (exact chars) %.2e; numeric vs exact %.2e' % (err, err2))
    out = {'conventions': 'S=[[0,-1],[1,0]], T=[[1,1],[0,1]] (README); rho(gh)=rho(g)rho(h); '
                          'rho(T)=diag(exp(2 pi i m_j/8)), m_j = texp sorted; unitary',
           'dps': DPS, 'irreps': []}
    for r in IRREPS:
        RS, RT, res, SEX = build_hp_irrep(r)
        d = r['dim']
        # checks
        I = mp.eye(d)
        par = r['parity']
        e1 = mp.norm(RS * RS - par * I)
        e2 = mp.norm((RS * RT) ** 3 - par * I)
        e3 = mp.norm(RS * RS.H - I)
        e4 = mp.norm(RT ** 8 - I)
        rh = all_rho(RS, RT)
        # character check against exact characters, every element
        chi = exact_char(r)
        e5 = max(abs(sum(rh[g][j, j] for j in range(d)) - chi[CLS[IDX[g]]]) for g in ELEMS)
        print('%-10s d=%d par=%+d res=%.1e S^2=%.1e (ST)^3=%.1e unit=%.1e T^8=%.1e char=%.1e' % (
            r['label'], d, par, float(res), float(e1), float(e2), float(e3), float(e4), float(e5)))
        sys.stdout.flush()
        out['irreps'].append(dict(label=r['label'], dim=d, parity=par, texp=r['texp'],
                                  S=[[[mp.nstr(RS[j, k].real, DPS), mp.nstr(RS[j, k].imag, DPS)] for k in range(d)] for j in range(d)],
                                  S_exact=SEX, chardata=r['chardata']))
        # double precision: homomorphism on all 384^2 pairs
        Rn = {i: np.array([[complex(rh[ELEMS[i]][a, b]) for b in range(d)] for a in range(d)]) for i in range(G)}
        hom = max(np.abs(Rn[i] @ Rn[j] - Rn[MUL[i, j]]).max() for i in range(G) for j in range(G))
        print('           homomorphism on all pairs (double precision): %.1e' % hom)
    out['classes'] = dict(reps=[ELEMS[c] for c in CLASS_REP], sizes=CLASS_SIZE, orders=CLASS_ORDER)
    with open('irreps.json', 'w') as f:
        json.dump(out, f, indent=1)
    print('time %.1f s' % (time.time() - t0))
