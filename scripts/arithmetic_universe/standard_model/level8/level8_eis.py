"""level8_eis -- holomorphic modular forms of Gamma(8), weights K = 1..10, split into vector-valued
modular forms (multiplets) for the 30 irreducible representations of SL(2, Z/8) = Gamma'_8.

Built by the agent 'build-eis' from WEIGHT-ONE EISENSTEIN SERIES (Hecke; Diamond-Shurman 4.8),
independently of the theta-constant builder.  Data files next to this module:
  irreps.json      -- the 30 irreps (exact rho(S), rho(T) diagonal), built in sl2z8.py
  forms_eis.json   -- q-expansions of the multiplets, built in build_forms.py

CONVENTIONS
  S = [[0,-1],[1,0]], T = [[1,1],[0,1]]  (README convention; (ST)^3 = -1).
  NPP's S_NPP = [[0,1],[-1,0]] = -S, so rho(S_NPP) = rho(-1) rho(S) = (-1)^K rho(S) on weight-K forms;
  use rho(label, [[0,1],[-1,0]]) to get it.
  rho is a homomorphism SL(2,Z) -> SL(2,Z/8) -> U(d): rho(g h) = rho(g) rho(h).
  rho(T) = diag(exp(2 pi i m_j / 8)), m_j = texp, sorted increasingly; rho unitary.
  Multiplet of weight K and type rho:  Y(g tau) = (c tau + d)^K rho(g) Y(tau)  for all g in SL(2,Z),
  with rho(-1) = (-1)^K.  Component j is  Y_j(tau) = q^(m_j/8) * sum_n coeff[j][n] q^n,
  q = exp(2 pi i tau), n = 0..NQ-1 (NQ = 24, i.e. through q^(23 + m_j/8)).  Multiplet.eval reduces tau
  to the standard fundamental domain F (|q| <= exp(-pi sqrt 3) = 0.0043 there) and applies the
  transformation law with the exact rho.
  ACCURACY: stored coefficients (80-digit build, 75 digits stored) agree with a 100-digit build to
  5e-65 relative to the largest coefficient of the component.  Truncation at q^23: the S-law holds to
  3e-50 near tau = i, the ST-law to 3.5e-41 near tau = omega (worst case: K = 10 multiplets with large
  leading exponent, which are small there), words through eval to 4e-48 (check_forms.txt).
  Matter fields (NPP): phi -> (c tau + d)^(-k) rho(g) phi.  An invariant needs the T-exponents to add
  up to 0 mod 8: a form component that pairs with fields of exponents m_a, m_b, m_H has exponent
  -(m_a + m_b + m_H) mod 8.

  Labels: '<dim><parity>:<T-exponents>', e.g. '3-:015' = triplet with rho(-1) = -1 and
  rho(T) = diag(1, e^{2 pi i/8}, e^{2 pi i 5/8}).  Twists = parity '-'; a twist RINGS iff 0 is a
  T-exponent.  The four ringing triplets: '3-:015', '3-:037', '3-:024', '3-:046'; the two ringing
  sextets: '6-:012346', '6-:024567'.  One-dimensional characters: '1+:0' (trivial), '1+:4' (= chi^2,
  chi^2(T) = -1, chi^2(S) = -1), '1-:2' (= chi, chi(T) = i, chi(S) = i), '1-:6' (= chi^3 = conj chi).

  The S4' = SL(2,Z/4) irreps pulled back are the ten with even T-exponents; in NPP's names (2006.03058,
  their bases differ by S_NPP = -S and phases): 1 = 1+:0, 1' = 1+:4, 1^ = 1-:6, 1^' = 1-:2, 2 = 2+:04,
  2^ = 2-:26, 3 = 3+:246, 3' = 3+:026, 3^ = 3-:024, 3^' = 3-:046.
  rho(S) entries are exactly +-sqrt(k/8) or +-i sqrt(k/8) (k = 0..8), stored in closed form; phases are
  fixed by making rho(S)[parent, child] > 0 along a breadth-first tree from component 1.
  Weight 1: M_1(Gamma(8)) = E_1 (12-dim; no cusp forms) = 3-:015 + 3-:024 + 6-:012346, once each.

  Multiplet basis: for each (K, label) the basis of the space of multiplets is the reduced row-echelon
  form of the coefficient vectors ordered (component 1, n = 0,1,...; component 2, ...): component 1 of
  the i-th multiplet starts with q^(m_1/8 + e_i) with coefficient exactly 1, e_1 < e_2 < ..., and has
  zero coefficient at the other e_k.  Any linear combination is again a multiplet.
  Leading exponents (leads_all.txt): for every (K, label) the leading exponents of component j attained on
  the space are m_j/8 + {0, ..., mu-1}, so a generic multiplet starts at q^(m_j/8) in every component; e_i = i.
  In the canonical basis the i-th multiplet has leads (m_1/8 + i, m_2/8, ..., m_d/8) for 208 of the 210
  multiplets; the exceptions are K=8 3+:026 #0 (component 2 starts at q^(5/4)) and K=8 6+:013457 #0
  (components 2 and 4 start at q^(9/8), q^(3/2)); those leading coefficients are < 1e-83 relative in a
  100-digit build, i.e. zero.  Use Multiplet.lead, or generic combinations, rather than assuming the rule.

API (all numbers are mpmath; set mpmath.mp.dps as you like, up to ~50 digits is meaningful)
  LABELS, labels(parity=None, dim=None), irrep(label) -> dict(dim, parity, texp, S, T)
  rho(label, gamma)                 gamma: integer 2x2 [[a,b],[c,d]] (any SL(2,Z)) or tuple mod 8
  ringing_twists(), twists(), characters()
  dim_M(K)                          dim M_K(Gamma(8)) (12 for K = 1, 16K - 4 for K >= 2)
  multiplicity(K, label)            number of independent multiplets of weight K and type label
  multiplets(K, label)              list of Multiplet (attributes K, label, dim, texp, coeffs, lead)
  Multiplet.eval(tau)               mp.matrix (dim x 1): Y(tau), any tau in the upper half plane
  Multiplet.qexp(j, n)              coefficient of q^(n + m_j/8) in component j
  Multiplet.lead                    leading exponents (Fractions) of the components
  leading_exponents(K, label)       for each component j the sorted set of leading exponents
                                    attained on the space of multiplets (its minimum = generic value)
  evaluate(K, label, tau)           [Y.eval(tau) for Y in multiplets(K, label)]
  intertwiners(labels_in, label_out)  basis of maps C: rho_1 x ... x rho_n -> rho_out (d_out x prod d_i)
  invariant_tensors(labels_in)      basis of invariant tensors of rho_1 x ... x rho_n (as flat lists)
  reduce_tau(tau)                   (gamma, tau0) with tau0 = gamma tau in the fundamental domain
  mass_terms(ra, rb, K, rH='1+:0', symmetric=False)   coupling structures psi_a psi^c_b H Y (see below)
  term_matrix(term, K, tau), mass_matrix(terms, coeffs, K, tau)
  summary()                         multiplicities and dimension-formula values per (K, label)
  selftest()
"""
import json
import os
from collections import deque
from fractions import Fraction
from functools import lru_cache
import itertools

import mpmath as mp

_HERE = os.path.dirname(os.path.abspath(__file__))
N = 8
NQ = 24


# ------------------------------------------------------------------ group SL(2, Z/8)
def _mul(g, h):
    a, b, c, d = g
    e, f, x, y = h
    return ((a * e + b * x) % N, (a * f + b * y) % N, (c * e + d * x) % N, (c * f + d * y) % N)


_S8 = (0, N - 1, 1, 0)
_T8 = (1, 1, 0, 1)
_E8 = (1, 0, 0, 1)


def _bfs():
    W = {_E8: ''}
    P = {_E8: None}
    dq = deque([_E8])
    while dq:
        g = dq.popleft()
        for nm, gen in (('S', _S8), ('T', _T8)):
            h = _mul(g, gen)
            if h not in W:
                W[h] = W[g] + nm
                P[h] = (g, nm)
                dq.append(h)
    return W, P


WORDS, _PARENT = _bfs()
ELEMS = sorted(WORDS, key=lambda g: (len(WORDS[g]), WORDS[g]))
assert len(ELEMS) == 384


def mod8(gamma):
    """Element of SL(2,Z/8) as a tuple (a,b,c,d) from [[a,b],[c,d]] (integers) or a 4-tuple."""
    if len(gamma) == 2:
        (a, b), (c, d) = gamma
    else:
        a, b, c, d = gamma
    g = (int(a) % N, int(b) % N, int(c) % N, int(d) % N)
    assert (g[0] * g[3] - g[1] * g[2]) % N == 1, 'not in SL(2,Z/8)'
    return g


# ------------------------------------------------------------------ irreps
@lru_cache(maxsize=None)
def _irrep_data():
    with open(os.path.join(_HERE, 'irreps.json')) as f:
        D = json.load(f)
    return {r['label']: r for r in D['irreps']}, [r['label'] for r in D['irreps']]


LABELS = _irrep_data()[1]


def labels(parity=None, dim=None):
    out = []
    for lab in LABELS:
        r = _irrep_data()[0][lab]
        if parity is not None and r['parity'] != parity:
            continue
        if dim is not None and r['dim'] != dim:
            continue
        out.append(lab)
    return out


def twists():
    return labels(parity=-1)


def ringing_twists():
    return [lab for lab in twists() if 0 in _irrep_data()[0][lab]['texp']]


def characters():
    return labels(dim=1)


_ICACHE = {}


def irrep(label):
    """dict(dim, parity, texp, S, T) with S, T mp.matrix at the current precision (exact closed forms)."""
    key = (label, mp.mp.prec)
    if key in _ICACHE:
        return _ICACHE[key]
    r = _irrep_data()[0][label]
    d = r['dim']
    S = mp.matrix(d, d)
    for j in range(d):
        for k in range(d):
            (s1, k1), (s2, k2) = r['S_exact'][j][k]
            S[j, k] = mp.mpc(s1 * mp.sqrt(mp.mpf(k1) / 8), s2 * mp.sqrt(mp.mpf(k2) / 8))
    T = mp.matrix(d, d)
    for j, m in enumerate(r['texp']):
        T[j, j] = mp.expjpi(mp.mpf(m) / 4)
    out = dict(label=label, dim=d, parity=r['parity'], texp=list(r['texp']), S=S, T=T,
               S_exact=r['S_exact'], chardata=r['chardata'])
    _ICACHE[key] = out
    return out


_RCACHE = {}


def rho(label, gamma):
    """rho_label(gamma) for gamma in SL(2,Z) (integer matrix) or in SL(2,Z/8) (tuple)."""
    g = mod8(gamma)
    key = (label, mp.mp.prec)
    if key not in _RCACHE:
        R = irrep(label)
        tab = {_E8: mp.eye(R['dim'])}
        for h in ELEMS[1:]:
            p, nm = _PARENT[h]
            tab[h] = tab[p] * (R['S'] if nm == 'S' else R['T'])
        _RCACHE[key] = tab
    return _RCACHE[key][g]


# ------------------------------------------------------------------ intertwiners / invariants
def _nullspace(rows, ncols, tol):
    A = [list(r) for r in rows]
    m = len(A)
    piv = []
    r = 0
    for c in range(ncols):
        best, bv = None, tol
        for i in range(r, m):
            v = abs(A[i][c])
            if v > bv:
                best, bv = i, v
        if best is None:
            continue
        A[r], A[best] = A[best], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[r])]
        piv.append(c)
        r += 1
        if r == m:
            break
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for f in free:
        x = [mp.mpc(0)] * ncols
        x[f] = mp.mpc(1)
        for i, pc in enumerate(piv):
            x[pc] = -A[i][f]
        basis.append(x)
    return basis


def _kron_list(mats):
    out = mp.matrix([[1]])
    for A in mats:
        C = mp.matrix(out.rows * A.rows, out.cols * A.cols)
        for i in range(out.rows):
            for j in range(out.cols):
                a = out[i, j]
                if a == 0:
                    continue
                for k in range(A.rows):
                    for l in range(A.cols):
                        C[i * A.rows + k, j * A.cols + l] = a * A[k, l]
        out = C
    return out


_CGCACHE = {}


def intertwiners(labels_in, label_out):
    """Basis (list of mp.matrix, d_out x prod d_i, orthonormalised so that C C^H = 1) of the maps C with
    C (rho_1(g) x ... x rho_n(g)) = rho_out(g) C.  Tensor index order: first factor slowest.
    If Y_i are multiplets of types labels_in, then C (Y_1 x ... x Y_n) is a multiplet of type label_out."""
    key = (tuple(labels_in), label_out, mp.mp.prec)
    if key in _CGCACHE:
        return _CGCACHE[key]
    Rs = [irrep(l) for l in labels_in]
    Ro = irrep(label_out)
    dims = [R['dim'] for R in Rs]
    texps = [R['texp'] for R in Rs]
    D = 1
    for x in dims:
        D *= x
    multi = list(itertools.product(*[range(x) for x in dims]))
    tot = [sum(texps[i][a[i]] for i in range(len(a))) % 8 for a in multi]
    d = Ro['dim']
    unk = [(j, A) for j in range(d) for A in range(D) if (tot[A] - Ro['texp'][j]) % 8 == 0]
    pos = {u: k for k, u in enumerate(unk)}
    SS = _kron_list([R['S'] for R in Rs])
    rows = []
    for j in range(d):
        for B in range(D):
            row = [mp.mpc(0)] * len(unk)
            for A in range(D):
                if (j, A) in pos and SS[A, B] != 0:
                    row[pos[(j, A)]] += SS[A, B]
            for k in range(d):
                if (k, B) in pos and Ro['S'][j, k] != 0:
                    row[pos[(k, B)]] -= Ro['S'][j, k]
            if any(x != 0 for x in row):
                rows.append(row)
    tol = mp.mpf(10) ** (-(mp.mp.dps * 2 // 3))
    sols = _nullspace(rows, len(unk), tol) if unk else []
    mats = []
    for x in sols:
        C = mp.matrix(d, D)
        for k, (j, A) in enumerate(unk):
            C[j, A] = x[k]
        mats.append(C)
    # orthonormalise in the Frobenius inner product, then scale: C C^H = 1 (Schur)
    ortho = []
    for C in mats:
        for B in ortho:
            ip = sum(mp.conj(B[i, j]) * C[i, j] for i in range(d) for j in range(D))
            C = C - ip * B
        nrm = mp.sqrt(sum(abs(C[i, j]) ** 2 for i in range(d) for j in range(D)))
        ortho.append(C / nrm)
    out = [C * mp.sqrt(mp.mpf(d)) for C in ortho]
    _CGCACHE[key] = out
    return out


def invariant_tensors(labels_in):
    """Basis of tensors t[i1..in] (flat lists, first index slowest) with
    sum_i t[i] prod rho_k(g)[i_k, j_k] = t[j] for all g: then sum t[i] psi1_i1 ... psin_in is invariant
    when psi_k -> rho_k(g) psi_k."""
    return [[C[0, A] for A in range(C.cols)] for C in intertwiners(labels_in, '1+:0')]


# ------------------------------------------------------------------ forms
@lru_cache(maxsize=None)
def _forms_data():
    with open(os.path.join(_HERE, 'forms_eis.json')) as f:
        return json.load(f)


def dim_M(K):
    return 12 if K == 1 else 16 * K - 4


def multiplicity(K, label):
    return len(_forms_data()['forms'][str(K)].get(label, {}).get('multiplets', []))


def reduce_tau(tau):
    """Return (gamma, tau0) with tau0 = gamma(tau) in the standard fundamental domain
    |Re tau0| <= 1/2, |tau0| >= 1; gamma an integer matrix [[a,b],[c,d]]."""
    tau = mp.mpc(tau)
    assert tau.imag > 0
    g = [[1, 0], [0, 1]]
    for _ in range(10000):
        n = int(mp.nint(tau.real))
        if n:
            tau = tau - n
            g = [[g[0][0] - n * g[1][0], g[0][1] - n * g[1][1]], [g[1][0], g[1][1]]]
        if abs(tau) < 1 - mp.mpf(10) ** (-mp.mp.dps + 5):
            tau = -1 / tau
            g = [[-g[1][0], -g[1][1]], [g[0][0], g[0][1]]]
        else:
            break
    return g, tau


class Multiplet:
    def __init__(self, K, label, coeffs_str, lead):
        self.K = K
        self.label = label
        R = irrep(label)
        self.dim = R['dim']
        self.texp = R['texp']
        self._cs = coeffs_str
        self.lead = [None if x is None else Fraction(x[0], x[1]) for x in lead]
        self._cache = {}

    @property
    def coeffs(self):
        key = mp.mp.prec
        if key not in self._cache:
            self._cache[key] = [[mp.mpc(mp.mpf(a), mp.mpf(b)) for a, b in comp] for comp in self._cs]
        return self._cache[key]

    def qexp(self, j, n):
        return self.coeffs[j][n]

    def eval_q(self, tau):
        """Direct q-series evaluation (accurate for Im tau >~ 0.8)."""
        tau = mp.mpc(tau)
        q = mp.exp(2j * mp.pi * tau)
        out = mp.matrix(self.dim, 1)
        for j in range(self.dim):
            c = self.coeffs[j]
            s = mp.mpc(0)
            for n in range(len(c) - 1, -1, -1):
                s = s * q + c[n]
            out[j] = s * mp.exp(2j * mp.pi * tau * mp.mpf(self.texp[j]) / 8)
        return out

    def eval(self, tau):
        """Y(tau) for any tau in H: Y(tau) = (c tau + d)^(-K) rho(gamma)^(-1) Y(gamma tau), gamma tau in F."""
        tau = mp.mpc(tau)
        g, t0 = reduce_tau(tau)
        Y0 = self.eval_q(t0)
        if g == [[1, 0], [0, 1]]:
            return Y0
        (a, b), (c, d) = g
        R = rho(self.label, g)
        return (c * tau + d) ** (-self.K) * (R.H * Y0)       # rho unitary: rho^-1 = rho^H


def multiplets(K, label):
    ent = _forms_data()['forms'][str(K)].get(label)
    if not ent:
        return []
    return [Multiplet(K, label, m['coeffs'], m['lead']) for m in ent['multiplets']]


def leading_exponents(K, label):
    """For each component j: sorted list of the leading exponents (Fractions) attained on the
    space of multiplets of weight K and type label (its length = multiplicity)."""
    ent = _forms_data()['forms'][str(K)].get(label)
    if not ent:
        return None
    return [[Fraction(a, b) for a, b in comp] for comp in ent['lead_sets']]


def evaluate(K, label, tau):
    return [Y.eval(tau) for Y in multiplets(K, label)]


def summary():
    return _forms_data()['summary']


# ------------------------------------------------------------------ mass matrices (helpers for the scan)
def mass_terms(ra, rb, K, rH='1+:0', symmetric=False):
    """Coupling structures for  psi_a (type ra) psi^c_b (type rb) H (type rH, one-dimensional) at form
    weight K = k_psi + k_c + k_H.  Returns a list of terms (r, i, t): r the form irrep, i the index of the
    multiplet in multiplets(K, r), t[a][b][j] (d_a x d_b x d_r, mp numbers) such that
        M_ab(tau) = sum_j t[a][b][j] Y^{(r,i)}_j(tau)
    gives an invariant psi_a psi^c_b H M_ab when psi -> (c tau+d)^-k rho(g) psi, etc.; equivalently
        M(g tau) = (c tau + d)^K chi_H(g)^{-1} rho_a(g)^{-T} M(tau) rho_b(g)^{-1},
    chi_H = rho(rH, g)[0, 0] the character of H (its single component set to 1).  For rH = '1+:4' the factor
    chi_H matters: chi_H(S) = chi_H(T) = -1 (check_mass_terms.txt; without it the law fails by 2.0).
    The general mass matrix is a sum over terms with generic complex coefficients.  For a Majorana mass
    or the Weinberg operator (ra = rb), symmetric=True symmetrises t in (a, b) and keeps an independent set."""
    Ra, Rb, RH = irrep(ra), irrep(rb), irrep(rH)
    assert RH['dim'] == 1
    da, db = Ra['dim'], Rb['dim']
    out = []
    for r in labels():
        mu = multiplicity(K, r)
        if not mu:
            continue
        dr = irrep(r)['dim']
        tens = []
        for flat in invariant_tensors([ra, rb, rH, r]):
            t = [[[flat[(a * db + b) * dr + j] for j in range(dr)] for b in range(db)] for a in range(da)]
            if symmetric:
                t = [[[(t[a][b][j] + t[b][a][j]) / 2 for j in range(dr)] for b in range(db)] for a in range(da)]
            tens.append(t)
        if symmetric and tens:
            # keep a linearly independent subset of the symmetrised tensors
            rows, keep = [], []
            tol = mp.mpf(10) ** (-(mp.mp.dps // 2))
            for t in tens:
                v = [t[a][b][j] for a in range(da) for b in range(db) for j in range(dr)]
                w = list(v)
                for (p, rw) in rows:
                    f = w[p]
                    if f != 0:
                        w = [x - f * y for x, y in zip(w, rw)]
                p = max(range(len(w)), key=lambda k: abs(w[k]))
                if abs(w[p]) > tol:
                    rows.append((p, [x / w[p] for x in w]))
                    keep.append(t)
            tens = keep
        for t in tens:
            for i in range(mu):
                out.append((r, i, t))
    return out


_MCACHE = {}


def term_matrix(term, K, tau):
    """M_ab(tau) of one term returned by mass_terms (mp.matrix d_a x d_b)."""
    r, i, t = term
    key = (K, r, i, mp.mp.prec)
    if key not in _MCACHE:
        _MCACHE[key] = multiplets(K, r)[i]
    Y = _MCACHE[key].eval(tau)
    da, db, dr = len(t), len(t[0]), len(t[0][0])
    M = mp.matrix(da, db)
    for a in range(da):
        for b in range(db):
            M[a, b] = mp.fsum(t[a][b][j] * Y[j] for j in range(dr))
    return M


def mass_matrix(terms, coeffs, K, tau):
    """sum_k coeffs[k] * term_matrix(terms[k], K, tau)."""
    M = None
    for c, term in zip(coeffs, terms):
        X = term_matrix(term, K, tau) * c
        M = X if M is None else M + X
    return M


def selftest(verbose=True):
    """Quick checks through this API: relations of the irreps, transformation law of a few multiplets."""
    import random
    rnd = random.Random(1)
    worst = mp.mpf(0)
    for lab in LABELS:
        R = irrep(lab)
        S, T = R['S'], R['T']
        I = mp.eye(R['dim'])
        worst = max(worst, mp.norm(S * S - R['parity'] * I), mp.norm((S * T) ** 3 - R['parity'] * I),
                    mp.norm(S * S.H - I))
    werr = mp.mpf(0)
    for K, lab in ((1, '3-:015'), (2, '6+:012467'), (5, '3-:046'), (10, '6+:023456')):
        for Y in multiplets(K, lab):
            tau = mp.mpc(rnd.uniform(-.1, .1), rnd.uniform(.95, 1.05))
            a = Y.eval_q(-1 / tau)
            b = tau ** K * (rho(lab, [[0, -1], [1, 0]]) * Y.eval_q(tau))
            werr = max(werr, mp.norm(a - b) / mp.norm(a))
    if verbose:
        print('irrep relations max err %s; S-law of sample multiplets max rel err %s' % (mp.nstr(worst, 3), mp.nstr(werr, 3)))
    return worst, werr


if __name__ == '__main__':
    mp.mp.dps = 40
    selftest()
    for K in range(1, 11):
        print('K=%2d dim M_K=%3d ' % (K, dim_M(K)) + ' '.join('%s:%d' % (l, multiplicity(K, l))
                                                          for l in labels(parity=(-1) ** K) if multiplicity(K, l)))
