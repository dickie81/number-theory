"""Build the multiplets of weights K = 1..10 from the weight-one Eisenstein series E^v of Gamma(8).

Weight 1.  M_1(Gamma(8)) = span{E^v} (modp.py: rank 12, and dim M_1 <= 12 directly).  For a form F and an
irrep rho (T diagonal, exponents m_j), the vector
    Y_F,j = (d/|G|) sum_{g in G} rho(g^-1)_{j1} (F|g)  =  (8d/|G|) sum_{g in G/<T>} rho(g^-1)_{j1} (F|g)^{(m_j)}
is a multiplet of type rho (Y|gamma = rho(gamma) Y), where ^{(m)} keeps the q8-powers = m mod 8; F|g for
F = E^w is the signed permutation E^{w g} (derived in eis.py).  As F runs over the E^w, the Y_F span
all multiplets of type rho in weight 1 (if Y is one, Y_{Y_1} = Y).

Weight K >= 2.  M_K = M_1 * M_{K-1} (modp.py: the products have rank 16K - 4 = dim M_K).  So every
multiplet of type rho in weight K is a combination of C (Y1 x Y2), with Y1 a weight-1 multiplet, Y2 a
weight-(K-1) multiplet and C an intertwiner rho1 x rho2 -> rho.  We collect all of them and row-reduce.

Checks: the rank found for every (K, rho) is compared with the dimension formula for vector-valued
modular forms (Borcherds/Skoruppa), and sum_rho dim(rho) * mult = dim M_K; the transformation law is
checked at random points for S, T and words.
"""
import json
import random
import sys
import time
from fractions import Fraction

import mpmath as mp
import numpy as np

sys.path.insert(0, '.')
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 10
DPS = int(sys.argv[2]) if len(sys.argv) > 2 else 60
OUTJSON = sys.argv[3] if len(sys.argv) > 3 else 'forms_eis.json'
OUTLOG = sys.argv[4] if len(sys.argv) > 4 else 'build_forms_log.txt'
import level8_eis as L8  # noqa: E402
from sl2z8 import ELEMS as GEL, COSET_REPS, G, inv as ginv  # noqa: E402
from eis import VCLASSES, canon, vact, coeffs8, z4_to_mpc  # noqa: E402

mp.mp.dps = DPS          # (sl2z8 sets its own precision on import)
NQ = L8.NQ
TOL = mp.mpf(10) ** (-(mp.mp.dps * 5) // 8)
LOG = []


def log(s=''):
    print(s)
    sys.stdout.flush()
    LOG.append(s)


# ------------------------------------------------------------------ dimension formula
def alpha(rs):
    return sum(rs)


def eig_exps(M, order):
    """exponents r in [0,1) of the eigenvalues of M (assumed of finite order dividing `order`)."""
    A = np.array([[complex(M[i, j]) for j in range(M.cols)] for i in range(M.rows)])
    ev = np.linalg.eigvals(A)
    out = []
    for z in ev:
        k = int(round(np.angle(z) / (2 * np.pi / order))) % order
        assert abs(z - np.exp(2j * np.pi * k / order)) < 1e-8
        out.append(Fraction(k, order))
    return out


def dim_formula(label, K):
    R = L8.irrep(label)
    d = R['dim']
    S, T = R['S'], R['T']
    sS = eig_exps(S, 4)
    sST = eig_exps(S * T, 6)
    sT = [Fraction(m, 8) for m in R['texp']]
    aS = sum((Fraction(K, 4) + r) % 1 for r in sS)              # e^{pi i K/2} rho(S)
    aST = sum((-(Fraction(K, 6) + r)) % 1 for r in sST)         # (e^{pi i K/3} rho(ST))^{-1}
    aT = sum(sT)
    val = d + Fraction(d * K, 12) - aS - aST - aT
    assert val.denominator == 1, (label, K, val)
    return int(val)


# ------------------------------------------------------------------ series helpers
def conv(a, b, shift=0):
    """coefficients of q^shift * a * b, truncated to NQ."""
    out = [mp.mpc(0)] * NQ
    for n in range(shift, NQ):
        nn = n - shift
        s = mp.mpc(0)
        for i in range(nn + 1):
            ai = a[i]
            if ai != 0:
                bi = b[nn - i]
                if bi != 0:
                    s += ai * bi
        out[n] = s
    return out


def rref(cands, d, label):
    """cands: list of multiplets (d lists of NQ mpc).  Returns basis (rref, pivot 1), min pivot, max residual."""
    rows = []
    for Y in cands:
        flat = [x for comp in Y for x in comp]
        mx = max(abs(x) for x in flat)
        if mx < TOL:
            continue
        rows.append([x / mx for x in flat])
    m = len(rows)
    ncol = d * NQ
    r = 0
    piv = []
    minpiv = mp.inf
    for c in range(ncol):
        best, bv = None, TOL
        for i in range(r, m):
            v = abs(rows[i][c])
            if v > bv:
                best, bv = i, v
        if best is None:
            continue
        rows[r], rows[best] = rows[best], rows[r]
        pv = rows[r][c]
        minpiv = min(minpiv, abs(pv))
        rows[r] = [x / pv for x in rows[r]]
        for i in range(m):
            if i != r:
                f = rows[i][c]
                if f != 0:
                    rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        # renormalise remaining rows to keep the relative threshold meaningful
        for i in range(r + 1, m):
            mx = max(abs(x) for x in rows[i])
            if mx > TOL:
                rows[i] = [x / mx for x in rows[i]]
        piv.append(c)
        r += 1
        if r == m:
            break
    resid = max([max(abs(x) for x in rows[i]) for i in range(r, m)] + [mp.mpf(0)])
    basis = []
    for i in range(r):
        rw = rows[i]
        for x in range(len(rw)):
            if abs(rw[x]) < mp.mpf(10) ** (-(mp.mp.dps * 5) // 6):
                rw[x] = mp.mpc(0)
        basis.append([rw[j * NQ:(j + 1) * NQ] for j in range(d)])
    return basis, piv, minpiv, resid


def lead_info(basis, texp):
    """leading exponent of each component of each multiplet, and per component the set over the space."""
    d = len(texp)
    leads = []
    for Y in basis:
        L = []
        for j in range(d):
            c = Y[j]
            mx = max(abs(x) for x in c)
            n0 = None
            for n in range(NQ):
                if abs(c[n]) > mx * TOL:
                    n0 = n
                    break
            L.append(None if n0 is None else Fraction(texp[j], 8) + n0)
        leads.append(L)
    sets = []
    for j in range(d):
        comp = [[Y[j]] for Y in basis]
        b, piv, _, _ = rref(comp, 1, None)
        sets.append(sorted(Fraction(texp[j], 8) + p for p in piv))
    return leads, sets


_CHI = {}


def _chi(lab):
    if lab not in _CHI:
        D = L8._irrep_data()[0]
        _CHI[lab] = np.array([sum(n[j] * np.exp(2j * np.pi * j / o) for j in range(o)) for (o, n) in D[lab]['chardata']])
    return _CHI[lab]


with open('irreps.json') as _f:
    _SIZES = np.array(json.load(_f)['classes']['sizes'])


def char_mult(l1, l2, l):
    """multiplicity of l in l1 x l2 from the exact characters."""
    v = np.sum(_SIZES * _chi(l1) * _chi(l2) * np.conj(_chi(l))) / G
    k = int(round(v.real))
    assert abs(v - k) < 1e-8
    return k


# ------------------------------------------------------------------ weight 1
def weight_one():
    Ecomp = {}
    for w in VCLASSES:
        co = coeffs8(w, 8 * NQ)
        Ecomp[w] = {m: [z4_to_mpc(co[m + 8 * k], 8) for k in range(NQ)] for m in range(8)}
    act = {}
    for gi in COSET_REPS:
        g = GEL[gi]
        act[gi] = {w: canon(vact(w, g)) for w in VCLASSES}
    out = {}
    for label in L8.twists():
        R = L8.irrep(label)
        d, texp = R['dim'], R['texp']
        rinv = {gi: L8.rho(label, ginv(GEL[gi])) for gi in COSET_REPS}
        cands = []
        for w in VCLASSES:
            Y = [[mp.mpc(0)] * NQ for _ in range(d)]
            for gi in COSET_REPS:
                u, s = act[gi][w]
                if s == 0:
                    continue
                for j in range(d):
                    cf = rinv[gi][j, 0] * s * 8 * d / G
                    if abs(cf) < mp.mpf(10) ** (-(mp.mp.dps * 5) // 6):
                        continue
                    src = Ecomp[u][texp[j]]
                    Y[j] = [a + cf * b for a, b in zip(Y[j], src)]
            cands.append(Y)
        basis, piv, minpiv, resid = rref(cands, d, label)
        out[label] = dict(basis=basis, ncand=len(cands), minpiv=minpiv, resid=resid)
    return out


# ------------------------------------------------------------------ weight K from weight 1 x weight K-1
def weight_up(K, W1, Wprev):
    par = (-1) ** K
    targets = L8.labels(parity=par)
    cands = {l: [] for l in targets}
    for l1, e1 in W1.items():
        if not e1['basis']:
            continue
        R1 = L8.irrep(l1)
        for l2, e2 in Wprev.items():
            if not e2['basis']:
                continue
            R2 = L8.irrep(l2)
            tl = [l for l in targets if char_mult(l1, l2, l) > 0]
            if not tl:
                continue
            Cs = {l: L8.intertwiners([l1, l2], l) for l in tl}
            for l in tl:
                assert len(Cs[l]) == char_mult(l1, l2, l), (l1, l2, l)
            for Y1 in e1['basis']:
                for Y2 in e2['basis']:
                    P = {}
                    for a in range(R1['dim']):
                        for b in range(R2['dim']):
                            tot = R1['texp'][a] + R2['texp'][b]
                            P[(a, b)] = (tot % 8, conv(Y1[a], Y2[b], tot // 8))
                    for l in tl:
                        R = L8.irrep(l)
                        d2 = R2['dim']
                        for C in Cs[l]:
                            Y = []
                            for j in range(R['dim']):
                                acc = [mp.mpc(0)] * NQ
                                for (a, b), (mm, ser) in P.items():
                                    if mm != R['texp'][j]:
                                        continue
                                    cf = C[j, a * d2 + b]
                                    if abs(cf) < mp.mpf(10) ** (-(mp.mp.dps * 5) // 6):
                                        continue
                                    acc = [x + cf * y for x, y in zip(acc, ser)]
                                Y.append(acc)
                            cands[l].append(Y)
    out = {}
    for l in targets:
        R = L8.irrep(l)
        basis, piv, minpiv, resid = rref(cands[l], R['dim'], l)
        out[l] = dict(basis=basis, ncand=len(cands[l]), minpiv=minpiv, resid=resid)
    return out


# ------------------------------------------------------------------ transformation checks
def eval_q(Y, texp, tau):
    q = mp.exp(2j * mp.pi * tau)
    out = []
    for j, c in enumerate(Y):
        s = mp.mpc(0)
        for n in range(NQ - 1, -1, -1):
            s = s * q + c[n]
        out.append(s * mp.exp(2j * mp.pi * tau * mp.mpf(texp[j]) / 8))
    return mp.matrix(out)


def intmat(word):
    M = [[1, 0], [0, 1]]
    for ch in word:
        A = [[0, -1], [1, 0]] if ch == 'S' else [[1, 1], [0, 1]]
        M = [[M[0][0] * A[0][0] + M[0][1] * A[1][0], M[0][0] * A[0][1] + M[0][1] * A[1][1]],
             [M[1][0] * A[0][0] + M[1][1] * A[1][0], M[1][0] * A[0][1] + M[1][1] * A[1][1]]]
    return M


CHECK_WORDS = ['S', 'T', 'ST', 'TS', 'STS', 'TST', 'TTS', 'STT', 'TSTT', 'STTS']


def check_transform(K, label, basis, rnd):
    R = L8.irrep(label)
    worst = mp.mpf(0)
    n = 0
    for w in CHECK_WORDS:
        (a, b), (c, d) = intmat(w)
        for _ in range(4000):
            tau = mp.mpc(rnd.uniform(-1, 1), rnd.uniform(0.75, 1.6))
            gt = (a * tau + b) / (c * tau + d)
            if gt.imag > 0.75:
                break
        else:
            continue
        rg = L8.rho(label, [[a, b], [c, d]])
        for Y in basis:
            lhs = eval_q(Y, R['texp'], gt)
            rhs = (c * tau + d) ** K * (rg * eval_q(Y, R['texp'], tau))
            sc = max(abs(x) for x in lhs)
            worst = max(worst, max(abs(x - y) for x, y in zip(lhs, rhs)) / sc)
            n += 1
    return worst, n


def ser(x):
    return [mp.nstr(x.real, mp.mp.dps - 5), mp.nstr(x.imag, mp.mp.dps - 5)]


def main():
    t0 = time.time()
    rnd = random.Random(20261209)
    log('build_forms.py: multiplets of Gamma(8) from weight-one Eisenstein series; mp.dps = %d, NQ = %d' % (mp.mp.dps, NQ))
    data = {'meta': dict(NQ=NQ, conventions='see level8_eis.py docstring', dps=mp.mp.dps), 'forms': {}, 'summary': {}}
    W = {1: weight_one()}
    for K in range(1, KMAX + 1):
        if K > 1:
            W[K] = weight_up(K, W[1], W[K - 1])
        tot = 0
        log('')
        log('=== weight %d (dim M_K(Gamma(8)) = %d) ===' % (K, L8.dim_M(K)))
        data['forms'][str(K)] = {}
        summ = {}
        for l in L8.labels(parity=(-1) ** K):
            e = W[K][l]
            R = L8.irrep(l)
            mu = len(e['basis'])
            fm = dim_formula(l, K)
            tot += mu * R['dim']
            leads, sets = lead_info(e['basis'], R['texp'])
            if mu:
                wt, nchk = check_transform(K, l, e['basis'], rnd)
            else:
                wt, nchk = mp.mpf(0), 0
            flag = '' if fm == mu else '   <-- MISMATCH with dimension formula'
            log('%-10s mult %2d (formula %2d) cands %4d  min pivot %.1e  max resid %.1e  transf err %.1e (%d)%s' % (
                l, mu, fm, e['ncand'], float(e['minpiv']) if mu else 0, float(e['resid']), float(wt), nchk, flag))
            if mu:
                log('           lead-exponent sets per component: ' + '; '.join(
                    'm=%d: {%s}' % (R['texp'][j], ', '.join(str(x) for x in sets[j])) for j in range(R['dim'])))
            data['forms'][str(K)][l] = dict(
                mult=mu,
                multiplets=[dict(coeffs=[[ser(x) for x in comp] for comp in Y],
                                 lead=[None if x is None else [x.numerator, x.denominator] for x in L])
                            for Y, L in zip(e['basis'], leads)],
                lead_sets=[[[x.numerator, x.denominator] for x in s] for s in sets])
            summ[l] = dict(mult=mu, formula=fm, min_lead=[str(min(s)) if s else None for s in sets])
        log('sum of dim * mult = %d  (dim M_K = %d)  [%s]' % (tot, L8.dim_M(K), 'OK' if tot == L8.dim_M(K) else 'MISMATCH'))
        data['summary'][str(K)] = dict(dim=L8.dim_M(K), total=tot, irreps=summ)
        log('time so far %.0f s' % (time.time() - t0))
        with open(OUTJSON, 'w') as f:
            json.dump(data, f)
        with open(OUTLOG, 'w') as f:
            f.write('\n'.join(LOG) + '\n')


if __name__ == '__main__':
    main()
