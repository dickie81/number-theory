# Quarks and charged leptons together, with every family in a ringing triplet of SL(2, Z/8) and the families in the
# multiplets that the weak angle (su(5), so(10): ../hermitian_currents.py, section 9) and the anomaly (Pati and Salam's
# pattern, SO(10)'s: README, bullet "So the Standard Model's fifteen fermions ...") point to. Each multiplet sits in one
# triplet with one weight, since the twist commutes with the gauge group.
# Reading, forms and data as in ringing_fits.py: supersymmetric weights; Higgs of weight 0, character 1 or chi^2;
# GUT-scale data (MSSM, tan beta = 10). One tau for everything. The 10 observables are the four quark mass ratios,
# the three CKM angles, J, m_e/m_mu and m_mu/m_tau.
#   su(5):  10 = (Q, u^c, e^c) in a triplet T10 of weight k10; 5bar = (d^c, L) in a triplet T5 of weight k5.
#           M_u = Y(10 10 5_H) is symmetric. M_d = A + B and M_e^T = A - 3B, with A from 5bar_H and B from
#           45bar_H (Georgi-Jarlskog).
#   so(10): the 16 in a triplet T of weight k. H from 10_H and F from 126bar_H, both symmetric.
#           M_u = H + r F, M_d = H + F, M_e = H - 3F, up to each sector's scale.
#   Pati-Salam: F_L = (Q, L) in TL, F_R = (u^c, d^c, e^c, nu^c) in TR. P from a bidoublet, S from (15,2,2).
#           M_u = P + x S, M_d = P + S, M_e = P - 3S.
# Results:
#   (a) The obstruction. A triplet coupled to itself (10 10 in su(5), every coupling in so(10)) never gives three
#       distinct powers of eps = |q|^(1/8) at the cusp. Over the six triplet twists, both Higgs characters and weights
#       2, 4, 6, the exponents are (0,0,0), (0,0,2), (0,0,4), (0,0,5) and (0,2,2). In (0,0,0) and (0,0,5) the pair is
#       exactly degenerate at leading order. Pati and Salam's pattern pairs two different triplets, as the hierarchies
#       1 : eps : eps^3 and 1 : eps : eps^7 need.
#   (b) Without the 45 (or the (15,2,2), or the 126), M_e is M_d or its transpose. Then m_d/m_s = m_e/m_mu and
#       m_s/m_b = m_mu/m_tau whatever the forms, so chi^2 >= 123 from the data alone.
#   (c) The fits. The scan covers every assignment with at most 14 real parameters: 154 Pati-Salam, 214 su(5) with
#       the 45, 19 so(10). Each got 60 starts; the best six of each kind were refitted with 300.
#       - Pati and Salam: best chi^2 45 with 14 parameters, near the cusp (Im tau = 4.6). Every observable fits except
#         m_d/m_s, which comes out five times too small (pull -6.5).
#       - su(5): best chi^2 66 with 14 parameters, at tau = -0.479 + 0.888i, next to the corner omega. It misses
#         m_u/m_c (+5.8) and s13 (-4.3).
#       - so(10): best chi^2 253 with 14 parameters. m_s/m_b comes out five times too small.
#       - With at most 12 parameters the best are 367 (Pati-Salam), 475 (su(5)) and 1937 (so(10)), in the 60-start
#         scan.
#   (d) Pati and Salam's best coupling gives 1 : eps : eps^7 at the cusp.
#   (e) Every Pati-Salam content, with nu^c in the right-handed triplet, passes every cyclic anomaly test of
#       SL(2, Z/8) (../twist_anomaly_level8.py), so the fits are not excluded by the anomaly.
# The neutrinos are not fitted: their Majorana couplings leave the charged chi^2 unchanged, so they cannot rescue it.
# Run: python3 unified_fits.py            re-evaluates unified_fits_points.json (a few seconds)
#      python3 unified_fits.py --search   the scan and refit of (c), under an hour on eleven cores
import itertools
import json
import os
import sys
import warnings

import numpy as np
from scipy.optimize import least_squares

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
warnings.filterwarnings('ignore')
import level8_eis as L8  # noqa: E402
import ringing_fits as R  # noqa: E402

RING = R.RING
T3 = RING + ['3-:145', '3-:347']
HIGGS = ('1+:0', '1+:4')
DATA = dict(R.QRK, me_mmu=R.LEP['me_mmu'], mmu_mtau=R.LEP['mmu_mtau'])


def sym(a, K, h):
    return [R.Term(t, K) for t in L8.mass_terms(a, a, K, h, symmetric=True)]


def gen(a, b, K, h):
    return R.terms(a, b, K, h)


# ---- (a) the cusp exponents of a triplet coupled to itself
def self_exponents(rng, ys=(7.0, 8.0)):
    found = {}
    for a, h, K in itertools.product(T3, HIGGS, (2, 4, 6)):
        g = sym(a, K, h)
        if not g:
            continue
        c = np.concatenate([[1.0], rng.normal(size=len(g) - 1) + 1j * rng.normal(size=len(g) - 1)])
        sv = [np.linalg.svd(sum(x * t.matrix(0.123 + 1j * y) for x, t in zip(c, g)), compute_uv=False) for y in ys]
        s = -(np.log(sv[1]) - np.log(sv[0])) / ((ys[1] - ys[0]) * 2 * np.pi / 8)
        s = s - s[0]
        assert np.max(np.abs(s - np.round(s))) < 0.01
        e = tuple(int(x) for x in np.round(s))
        lo = sv[1]
        split = min(abs(lo[0] - lo[1]) / lo[0], abs(lo[1] - lo[2]) / lo[1])
        found.setdefault(e, []).append((a, h, K, split))
    return found


# ---- observables
def coeffs(p, k, n, free):
    """n complex coefficients from p[k:]; the first is 1 unless free."""
    if free:
        return [p[k + 2 * j] + 1j * p[k + 2 * j + 1] for j in range(n)], k + 2 * n
    return [1.0] + [p[k + 2 * j] + 1j * p[k + 2 * j + 1] for j in range(n - 1)], k + 2 * (n - 1)


def mat(c, g, tau):
    return sum(x * t.matrix(tau) for x, t in zip(c, g))


def ratios(M):
    s = np.sort(np.linalg.svd(M, compute_uv=False))
    return s[0] / s[1], s[1] / s[2], s[2]


def obs(Mu, Md, Me):
    wu, vu = np.linalg.eigh(Mu @ Mu.conj().T)
    wd, vd = np.linalg.eigh(Md @ Md.conj().T)
    mu, md = np.sqrt(np.maximum(wu, 0)), np.sqrt(np.maximum(wd, 0))
    V = vu.conj().T @ vd
    A = np.abs(V)
    c13 = np.sqrt(1 - A[0, 2] ** 2)
    e1, e2, e3 = ratios(Me)
    return dict(mu_mc=mu[0] / mu[1], mc_mt=mu[1] / mu[2], md_ms=md[0] / md[1], ms_mb=md[1] / md[2],
                s12=A[0, 1] / c13, s13=A[0, 2], s23=A[1, 2] / c13,
                J=abs(np.imag(V[0, 1] * V[1, 2] * np.conj(V[0, 2]) * np.conj(V[1, 1]))),
                me_mmu=e1, mmu_mtau=e2, mb_mtau=md[2] / e3)


def su5_groups(s):
    g = [sym(s['T10'], 2 * s['k10'], s['hu']), gen(s['T10'], s['T5'], s['k10'] + s['k5'], s['hd'])]
    if s['h45']:
        g.append(gen(s['T10'], s['T5'], s['k10'] + s['k5'], s['h45']))
    return g


def su5_obs(p, g):
    tau = p[0] + 1j * p[1]
    cu, k = coeffs(p, 2, len(g[0]), False)
    ca, k = coeffs(p, k, len(g[1]), False)
    Mu, A = mat(cu, g[0], tau), mat(ca, g[1], tau)
    if len(g) == 2:
        return obs(Mu, A, A.T)
    cb, k = coeffs(p, k, len(g[2]), True)
    B = mat(cb, g[2], tau)
    return obs(Mu, A + B, (A - 3 * B).T)


def su5_npar(g):
    return 2 + 2 * (len(g[0]) - 1) + 2 * (len(g[1]) - 1) + (2 * len(g[2]) if len(g) == 3 else 0)


def so10_groups(s):
    return [sym(s['T'], 2 * s['k'], s['h10']), sym(s['T'], 2 * s['k'], s['h126'])]


def so10_obs(p, g):
    tau = p[0] + 1j * p[1]
    ch, k = coeffs(p, 2, len(g[0]), False)
    cf, k = coeffs(p, k, len(g[1]), True)
    r = p[k] + 1j * p[k + 1]
    H, F = mat(ch, g[0], tau), mat(cf, g[1], tau)
    return obs(H + r * F, H + F, H - 3 * F)


def so10_npar(g):
    return 2 + 2 * (len(g[0]) - 1) + 2 * len(g[1]) + 2


def ps_groups(s):
    K = s['kL'] + s['kR']
    return [gen(s['TL'], s['TR'], K, s['hP']), gen(s['TL'], s['TR'], K, s['hS'])]


def ps_obs(p, g):
    """Pati-Salam: F_L = (Q, L) in TL, F_R = (u^c, d^c, e^c, nu^c) in TR; Y_P from the bidoublet (1,2,2), Y_S from
    (15,2,2), which gives the leptons -3 times the quarks."""
    tau = p[0] + 1j * p[1]
    cp, k = coeffs(p, 2, len(g[0]), False)
    cs, k = coeffs(p, k, len(g[1]), True)
    x = p[k] + 1j * p[k + 1]
    P, S = mat(cp, g[0], tau), mat(cs, g[1], tau)
    return obs(P + x * S, P + S, P - 3 * S)


def ps_npar(g):
    return 2 + 2 * (len(g[0]) - 1) + 2 * len(g[1]) + 2


def resid(o):
    return R.safe([(o[k] - v[0]) / v[1] for k, v in DATA.items()])


def chi2(o):
    return float(sum(((o[k] - v[0]) / v[1]) ** 2 for k, v in DATA.items()))


def floor_without_45():
    """min over x of the chi^2 of two observables forced equal, summed for the two pairs."""
    f = 0.0
    for a, b in (('md_ms', 'me_mmu'), ('ms_mb', 'mmu_mtau')):
        (x, sx), (y, sy) = DATA[a], DATA[b]
        f += (x - y) ** 2 / (sx ** 2 + sy ** 2)
    return f


# ---- searches
def su5_assignments(maxpar):
    for T10, T5, k10, k5, hu, hd, h45 in itertools.product(RING, RING, (1, 3), (1, 3), HIGGS, HIGGS, HIGGS):
        s = dict(T10=T10, T5=T5, k10=k10, k5=k5, hu=hu, hd=hd, h45=h45)
        if not L8.mass_terms(T10, T10, 2 * k10, hu, symmetric=True) or not L8.mass_terms(T10, T5, k10 + k5, hd) \
                or not L8.mass_terms(T10, T5, k10 + k5, h45):
            continue
        g = su5_groups(s)
        if su5_npar(g) <= maxpar:
            yield s, su5_npar(g)


def so10_assignments():
    for T, k, h10, h126 in itertools.product(RING, (1, 3), HIGGS, HIGGS):
        if L8.mass_terms(T, T, 2 * k, h10, symmetric=True) and L8.mass_terms(T, T, 2 * k, h126, symmetric=True):
            s = dict(T=T, k=k, h10=h10, h126=h126)
            yield s, so10_npar(so10_groups(s))


def ps_assignments():
    for TL, TR, kL, kR, hP, hS in itertools.product(RING, RING, (1, 3), (1, 3), HIGGS, HIGGS):
        if L8.mass_terms(TL, TR, kL + kR, hP) and L8.mass_terms(TL, TR, kL + kR, hS):
            s = dict(TL=TL, TR=TR, kL=kL, kR=kR, hP=hP, hS=hS)
            yield s, ps_npar(ps_groups(s))


KINDS = dict(su5=(su5_groups, su5_obs, su5_npar), so10=(so10_groups, so10_obs, so10_npar),
             ps=(ps_groups, ps_obs, ps_npar))


def _fit(args):
    kind, s, starts, seed = args
    groups, f, npar = KINDS[kind]
    g = groups(s)
    n = npar(g)
    rng = np.random.default_rng(seed)
    lo, hi = [-0.5, 0.8] + [-50.0] * (n - 2), [0.5, 6.0] + [50.0] * (n - 2)
    best = None
    for _ in range(starts):
        p0 = [rng.uniform(-0.5, 0.5), rng.uniform(0.85, 5.0)] + list(rng.normal(0, 5, n - 2))
        try:
            r = least_squares(lambda p: resid(f(p, g)), p0, bounds=(lo, hi), max_nfev=500)
        except (np.linalg.LinAlgError, ValueError):
            continue
        if best is None or 2 * r.cost < best[0]:
            best = (2 * r.cost, list(r.x))
    return kind, s, n, best


def scan(starts=60):
    """Every assignment with at most 14 real parameters, 60 starts each."""
    from multiprocessing import Pool
    tasks = [('so10', s, starts, 7 + i) for i, (s, n) in enumerate(so10_assignments()) if n <= 14]
    tasks += [('su5', s, starts, 1000 + i) for i, (s, n) in enumerate(su5_assignments(14))]
    tasks += [('ps', s, starts, 5000 + i) for i, (s, n) in enumerate(ps_assignments()) if n <= 14]
    with Pool(11) as pool:
        return [dict(kind=k, s=s, npar=n, chi2=b[0] if b else None, p=b[1] if b else None)
                for k, s, n, b in pool.imap_unordered(_fit, tasks)]


def refit(res, top=6, starts=300):
    """The best `top` assignments of each kind again, with 300 starts; the best point of each kind."""
    from multiprocessing import Pool
    tasks = []
    for kind in KINDS:
        rs = sorted((r for r in res if r['kind'] == kind and r['chi2'] is not None), key=lambda r: r['chi2'])
        tasks += [(kind, r['s'], starts, 20000 + 37 * i + len(tasks)) for i, r in enumerate(rs[:top])]
    with Pool(11) as pool:
        out = list(pool.imap_unordered(_fit, tasks))
    best = {}
    for k, s, n, b in out + [(r['kind'], r['s'], r['npar'], (r['chi2'], r['p'])) for r in res if r['chi2'] is not None]:
        if b and (k not in best or b[0] < best[k]['chi2']):
            best[k] = dict(s=s, npar=n, chi2=b[0], p=b[1])
    return best


if __name__ == '__main__':
    if '--search' in sys.argv:
        res = scan()
        print('best chi^2 per kind and number of parameters:',
              {(r['kind'], r['npar']): min(x['chi2'] for x in res if (x['kind'], x['npar']) == (r['kind'], r['npar'])
                                         and x['chi2'] is not None) for r in res})
        json.dump(refit(res), open(os.path.join(HERE, 'unified_fits_points.json'), 'w'), indent=1)
        sys.exit()
    if not os.path.exists(os.path.join(HERE, 'forms_eis.json')):
        sys.exit("build the forms first: python3 sl2z8.py && python3 build_forms.py 10 80")
    rng = np.random.default_rng(1)
    E = self_exponents(rng)
    print("(a) a triplet coupled to itself: exponents at the cusp (relative to the largest), and the largest relative "
          "gap of the closest pair at Im tau = 8:")
    for e in sorted(E):
        print(f"   {e}: {len(E[e])} structures, gap at most {max(x[3] for x in E[e]):.1e}")
    assert all(len(set(e)) < 3 for e in E) and set(E) == {(0, 0, 0), (0, 0, 2), (0, 0, 4), (0, 0, 5), (0, 2, 2)}
    assert max(x[3] for e in ((0, 0, 0), (0, 0, 5)) for x in E[e]) < 1e-6
    f = floor_without_45()
    print(f"(b) without the 45 (or the (15,2,2), or the 126): chi^2 >= {f:.1f} from the data alone")
    assert 123 < f < 124
    B = json.load(open(os.path.join(HERE, 'unified_fits_points.json')))
    names = dict(su5='su(5) with the 45', so10='so(10) with 10 and 126', ps="Pati and Salam's pattern")
    for kind in ('ps', 'su5', 'so10'):
        b = B[kind]
        groups, f_obs, npar = KINDS[kind]
        g = groups(b['s'])
        o = f_obs(np.array(b['p']), g)
        c = chi2(o)
        assert abs(c - b['chi2']) < 1e-6 * b['chi2'] and npar(g) == b['npar'] <= 14 and c > 40
        print(f"(c) {names[kind]}: best chi^2 {c:.1f} for 10 observables with {b['npar']} real parameters, "
              f"tau = {b['p'][0]:+.3f} {b['p'][1]:+.3f}i; {b['s']}")
        print("    " + ", ".join(f"{k} {o[k]:.3g} ({(o[k] - v[0]) / v[1]:+.1f})" for k, v in DATA.items())
              + f"; m_b/m_tau {o['mb_mtau']:.2f}")
    s = B['ps']['s']
    g = gen(s['TL'], s['TR'], s['kL'] + s['kR'], s['hP'])
    c = np.concatenate([[1.0], rng.normal(size=len(g) - 1) + 1j * rng.normal(size=len(g) - 1)])
    sv = [np.linalg.svd(mat(c, g, 0.123 + 1j * y), compute_uv=False) for y in (7.0, 8.0)]
    e = -(np.log(sv[1]) - np.log(sv[0])) / (2 * np.pi / 8)
    e = tuple(int(x) for x in np.round(e - e[0]))
    print(f"(d) the coupling of Pati and Salam's best fit gives {e} at the cusp: 1 : eps : eps^{e[2]}")
    assert e == (0, 1, 7)
    sys.path.insert(0, os.path.dirname(HERE))
    import twist_anomaly_level8 as TA
    BG = {h: TA.G.backgrounds(h) for h, _ in TA.G.cyclic_classes()}
    nm = {lab: f"3[{lab[3:]}]" for lab in RING}
    ok = all(not TA.G.failures([(nm[a], 'Q'), (nm[a], 'L')] + [(nm[b], k) for k in ('uc', 'dc', 'ec', 'nc')], BG)
             for a, b in itertools.product(RING, repeat=2))
    print(f"(e) every Pati-Salam content (nu^c in the right-handed triplet) passes every cyclic anomaly test of "
          f"SL(2, Z/8): {ok}")
    assert ok
