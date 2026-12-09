# Lepton and quark masses from modular forms of level 8, with every family in a ringing triplet of SL(2, Z/8).
# The forms: build them first, in this directory, with
#   python3 sl2z8.py && python3 build_forms.py 10 80
# (about a minute; level8_eis.py is the interface, and its docstring has the conventions).
# The reading is Novichkov, Penedo and Petcov's (arXiv:2102.07488), with supersymmetric weights:
#   - matter of odd weight k;
#   - a Higgs of weight 0 and character 1 or chi^2;
#   - Yukawa couplings that are modular forms of weight k_psi + k_c.
# Kahler terms are minimal, so they rescale each mass matrix as a whole and drop out of the ratios.
# Physical masses and |mixing|^2 do not change under tau -> gamma tau, so tau is searched in |Re tau| <= 1/2,
# 0.8 <= Im tau <= 6.
# The four ringing triplets are named by their eigenvalues of T, exp(2 pi i m/8):
#   3-:015, 3-:037 (new at level 8), 3-:024, 3-:046 (S4''s, pulled back).
# Data (approximate):
#   leptons: GUT-scale charged-lepton mass ratios and NuFIT 6.0 angles and r = dm21^2/|dm3l^2|, with
#            sin^2 th23 = 0.51 +- 0.04 to cover both octants;
#   quarks:  GUT-scale values used in modular flavour fits (MSSM, tan beta = 10), with the errors on the CKM
#            angles and J inflated to 3% and 10%.
# Default run: re-evaluate the best points that the searches found (ringing_fits_points.json) and check them.
#   (a) Minimal lepton models. L and e^c in ringing triplets; neutrino masses from the Weinberg operator of L at
#       weight 2; at most 6 real parameters (41 models). Best chi^2 683 for 6 observables.
#   (b) Model A. Higgs chi^2; L in 3-:046 (weight 1); e^c and nu^c in 3-:015 (weight 3); type-I seesaw.
#       - It fits the six lepton observables exactly (10 real parameters), in normal ordering only.
#       - Its level-8 assignment passes every cyclic anomaly test of SL(2, Z/8), with Q beside L and
#         u^c, d^c beside e^c (../twist_anomaly_level8.py).
#       - It predicts: sum of masses about 0.070 eV, lightest mass about 0.008 eV, m_bb about 0.008 eV.
#   (c) Quarks. Every assignment of ringing triplets to Q, u^c, d^c, with both Higgs characters each,
#       weights 1 or 3 and at most 10 real parameters: 1176 assignments. Best chi^2 55.5 for 8 observables.
#       In the best assignment the Higgs character is trivial, not model A's chi^2.
# python3 ringing_fits.py --search reruns the searches: about an hour on six cores.
import itertools
import json
import os
import sys
import numpy as np
from scipy.optimize import least_squares

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mpmath as mp  # noqa: E402
mp.mp.dps = 20
import level8_eis as L8  # noqa: E402

LEP = dict(me_mmu=(0.0048, 0.0002), mmu_mtau=(0.0565, 0.0045), s12=(0.307, 0.012), s13=(0.0220, 0.0006),
           s23=(0.51, 0.04), r=(0.0297, 0.0009))
QRK = dict(mu_mc=(1.93e-3, 0.60e-3), mc_mt=(2.82e-3, 0.12e-3), md_ms=(5.05e-2, 0.62e-2), ms_mb=(1.82e-2, 0.10e-2),
           s12=(0.2274, 0.0068), s13=(0.00349, 0.00013), s23=(0.0400, 0.0012), J=(2.89e-5, 0.29e-5))
RING = ['3-:015', '3-:037', '3-:024', '3-:046']
DM31 = 2.513e-3   # eV^2, normal ordering


class Term:
    """One coupling structure of level8_eis.mass_terms, evaluated in double precision from the q-series
    (accurate for Im tau >= 0.8, where |q| <= 0.0066 and 24 terms are far more than enough)."""

    def __init__(self, term, K):
        r, i, t = term
        Y = L8.multiplets(K, r)[i]
        self.t = np.array([[[complex(x) for x in row] for row in col] for col in t])
        self.c = np.array([[complex(x) for x in comp] for comp in Y.coeffs])
        self.m = np.array(Y.texp, float)

    def matrix(self, tau):
        q = np.exp(2j * np.pi * tau)
        Y = (self.c * q ** np.arange(self.c.shape[1])).sum(1) * np.exp(2j * np.pi * tau * self.m / 8)
        return np.einsum('abj,j->ab', self.t, Y)


def terms(ra, rb, K, rH, symmetric=False):
    return [Term(t, K) for t in L8.mass_terms(ra, rb, K, rH, symmetric=symmetric)]


def combine(p, groups, tau=None):
    """The mass matrices: the first coupling of each group is 1, the others complex ratios from p."""
    k = 0
    if tau is None:
        tau, k = p[0] + 1j * p[1], 2
    out = []
    for g in groups:
        a = [1.0] + [p[k + 2 * j] + 1j * p[k + 2 * j + 1] for j in range(len(g) - 1)]
        k += 2 * (len(g) - 1)
        out.append(sum(c * t.matrix(tau) for c, t in zip(a, g)))
    return out


def npar(groups):
    return 2 + sum(2 * (len(g) - 1) for g in groups)


# ---- leptons
def lepton_groups(s):
    te = terms(s['rl'], s['re'], s['kL'] + s['ke'], s['rH'])
    if s['nu'] == 'W':
        return [te, terms(s['rl'], s['rl'], 2 * s['kL'], '1+:0', symmetric=True)]
    return [te, terms(s['rl'], s['rN'], s['kL'] + s['kN'], s['rH']),
            terms(s['rN'], s['rN'], 2 * s['kN'], '1+:0', symmetric=True)]


def takagi(M):
    """M = U diag(s) U^T for symmetric M, s ascending."""
    W, s, _ = np.linalg.svd(M)
    U = W * np.exp(0.5j * np.angle(np.diag(W.conj().T @ M @ W.conj())))
    o = np.argsort(s)
    return U[:, o], s[o]


def lepton_obs(p, groups, ordering, full=False):
    Ms = combine(p, groups)
    Me = Ms[0]
    Mn = Ms[1] if len(Ms) == 2 else Ms[1] @ np.linalg.solve(Ms[2], Ms[1].T)
    we, ve = np.linalg.eigh(Me @ Me.conj().T)           # ascending: e, mu, tau
    U, s = takagi(Mn)
    me = np.sqrt(np.maximum(we, 0))
    cols = [0, 1, 2] if ordering == 'NO' else [1, 2, 0]
    m = s[cols]
    r = (m[1] ** 2 - m[0] ** 2) / abs(m[2] ** 2 - (m[0] ** 2 if ordering == 'NO' else m[1] ** 2))
    P = ve.conj().T @ U[:, cols]
    A = np.abs(P) ** 2
    s13 = A[0, 2]
    o = dict(me_mmu=me[0] / me[1], mmu_mtau=me[1] / me[2], s12=A[0, 1] / (1 - s13), s13=s13,
             s23=A[1, 2] / (1 - s13), r=r)
    if not full:
        return o
    scale = np.sqrt(DM31 / abs(m[2] ** 2 - (m[0] ** 2 if ordering == 'NO' else m[1] ** 2)))
    m = m * scale
    J = np.imag(P[0, 0] * P[1, 1] * np.conj(P[0, 1]) * np.conj(P[1, 0]))
    s12, s23 = o['s12'], o['s23']
    norm = np.sqrt(s12 * (1 - s12) * s23 * (1 - s23) * s13) * (1 - s13)
    cosd = (A[1, 0] - s12 * (1 - s23) - (1 - s12) * s23 * s13) / (2 * np.sqrt(s12 * (1 - s12) * s23 * (1 - s23) * s13))
    o.update(masses=m, summ=m.sum(), mbb=abs(np.sum(P[0, :] ** 2 * m)),
             delta=np.degrees(np.arctan2(J / norm, cosd)) % 360)
    return o


def chi2(o, data):
    return float(sum(((o[k] - data[k][0]) / data[k][1]) ** 2 for k in data))


# ---- quarks
def quark_groups(s):
    return [terms(s['rQ'], s['ru'], s['kQ'] + s['ku'], s['hu']), terms(s['rQ'], s['rd'], s['kQ'] + s['kd'], s['hd'])]


def quark_obs(p, groups):
    Mu, Md = combine(p, groups)
    wu, vu = np.linalg.eigh(Mu @ Mu.conj().T)
    wd, vd = np.linalg.eigh(Md @ Md.conj().T)
    mu, md = np.sqrt(np.maximum(wu, 0)), np.sqrt(np.maximum(wd, 0))
    V = vu.conj().T @ vd
    A = np.abs(V)
    c13 = np.sqrt(1 - A[0, 2] ** 2)
    return dict(mu_mc=mu[0] / mu[1], mc_mt=mu[1] / mu[2], md_ms=md[0] / md[1], ms_mb=md[1] / md[2],
                s12=A[0, 1] / c13, s13=A[0, 2], s23=A[1, 2] / c13,
                J=abs(np.imag(V[0, 1] * V[1, 2] * np.conj(V[0, 2]) * np.conj(V[1, 1]))))


def search(resid, n, starts, rng):
    lo, hi = [-0.5, 0.8] + [-50.0] * (n - 2), [0.5, 6.0] + [50.0] * (n - 2)
    best = None
    for _ in range(starts):
        p0 = [rng.uniform(-0.5, 0.5), rng.uniform(0.85, 5.0)] + list(rng.normal(0, 5, n - 2))
        try:
            r = least_squares(resid, p0, bounds=(lo, hi), max_nfev=400)
        except (np.linalg.LinAlgError, ValueError):
            continue
        if best is None or 2 * r.cost < best[0]:
            best = (2 * r.cost, list(r.x))
    return best


def safe(v):
    v = np.asarray(v, float)
    return np.where(np.isfinite(v), v, 1e6)


def run_search():
    rng = np.random.default_rng(1)
    print("(a) minimal lepton models, 60 starts per model and ordering:")
    best = None
    for rH, rl, re, ke in itertools.product(('1+:0', '1+:4'), RING, RING, (1, 3)):
        s = dict(rH=rH, rl=rl, re=re, kL=1, ke=ke, nu='W')
        if not L8.mass_terms(rl, re, 1 + ke, rH):
            continue
        g = lepton_groups(s)
        if npar(g) > 6:
            continue
        for ordering in ('NO', 'IO'):
            f = lambda p: safe([(lepton_obs(p, g, ordering)[k] - v[0]) / v[1] for k, v in LEP.items()])
            b = search(f, npar(g), 60, rng)
            if best is None or b[0] < best[0]:
                best = (b[0], s, ordering)
    print("   best chi^2", best)
    print("(b) model A, 600 starts per ordering:")
    s = dict(rH='1+:4', rl='3-:046', re='3-:015', kL=1, ke=3, nu='SS', rN='3-:015', kN=3)
    g = lepton_groups(s)
    for ordering in ('NO', 'IO'):
        f = lambda p: safe([(lepton_obs(p, g, ordering)[k] - v[0]) / v[1] for k, v in LEP.items()])
        print("  ", ordering, search(f, npar(g), 600, rng)[0])
    print("(c) quarks, 40 starts per assignment (the published best then refit with 500):")
    best = None
    for rQ, ru, rd, hu, hd, kQ, ku, kd in itertools.product(RING, RING, RING, ('1+:0', '1+:4'), ('1+:0', '1+:4'),
                                                            (1, 3), (1, 3), (1, 3)):
        s = dict(rQ=rQ, ru=ru, rd=rd, hu=hu, hd=hd, kQ=kQ, ku=ku, kd=kd)
        if not L8.mass_terms(rQ, ru, kQ + ku, hu) or not L8.mass_terms(rQ, rd, kQ + kd, hd):
            continue
        g = quark_groups(s)
        if npar(g) > 10:
            continue
        f = lambda p: safe([(quark_obs(p, g)[k] - v[0]) / v[1] for k, v in QRK.items()])
        b = search(f, npar(g), 40, rng)
        if best is None or b[0] < best[0]:
            best = (b[0], s)
    print("   best chi^2", best)


if __name__ == '__main__':
    if not os.path.exists(os.path.join(HERE, 'forms_eis.json')):
        sys.exit("build the forms first: python3 sl2z8.py && python3 build_forms.py 10 80")
    if '--search' in sys.argv:
        run_search()
        sys.exit()
    P = json.load(open(os.path.join(HERE, 'ringing_fits_points.json')))
    m = P['minimal']
    o = lepton_obs(np.array(m['p']), lepton_groups(m), m['ordering'])
    c = chi2(o, LEP)
    print(f"(a) best minimal model (Higgs {m['rH']}, L {m['rl']}, e^c {m['re']}, weights 1 and {m['ke']}, Weinberg, "
          f"{m['ordering']}): chi^2 {c:.1f} for 6 observables; " + ", ".join(f"{k} {v:.3g}" for k, v in o.items()))
    assert abs(c - m['chi2']) < 1e-6 * m['chi2'] and c > 600
    print("(b) model A: Higgs chi^2, L in 3-:046, e^c and nu^c in 3-:015, type-I seesaw:")
    for a in P['model_a']:
        o = lepton_obs(np.array(a['p']), lepton_groups(a), a['ordering'], full=True)
        c = chi2(o, LEP)
        assert c < 1e-8
        print(f"   tau = {a['p'][0]:+.4f} {a['p'][1]:+.4f}i, {a['ordering']}: chi^2 {c:.1e}; masses "
              f"{np.round(o['masses'], 5)} eV, sum {o['summ']:.4f} eV, m_bb {o['mbb']:.4f} eV, "
              f"delta {o['delta']:.0f} deg")
        assert 0.069 < o['summ'] < 0.075
    q = P['quarks']
    o = quark_obs(np.array(q['p']), quark_groups(q))
    c = chi2(o, QRK)
    print(f"(c) best quark assignment (Q {q['rQ']}, u^c {q['ru']} with Higgs {q['hu']}, d^c {q['rd']} with Higgs "
          f"{q['hd']}, weights {q['kQ']}, {q['ku']}, {q['kd']}): chi^2 {c:.1f} for 8 observables; "
          + ", ".join(f"{k} {v:.3g}" for k, v in o.items()))
    assert abs(c - q['chi2']) < 1e-6 * q['chi2'] and c > 50
