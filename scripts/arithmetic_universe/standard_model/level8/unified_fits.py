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
#   (c) The fits. Each Higgs has weight 0, or (second scan) a free weight, so that each coupling's form weight is 2, 4
#       or 6 on its own; the second scan takes only the cases that the first does not cover. Every assignment with at
#       most 14 real parameters got 60 starts: 154 Pati-Salam, 214 su(5) and 19 so(10) with Higgs of weight 0; 214,
#       1391 and 76 more with free weights. The best six of each kind and scan were refitted with 300.
#       - Pati and Salam: best chi^2 45 in both scans, with 14 parameters (51 with 12), near the cusp. Every
#         observable fits except m_d/m_s, five times too small (pull -6.5).
#       - su(5), weight 0: best chi^2 66, next to the corner omega, missing m_u/m_c and s13.
#       - su(5), free weights: one exact fit (chi^2 1e-17, also with the forms evaluated to 30 digits by
#         level8_eis). The 10 and the 5bar are both in {0,3,7}, all three couplings have weight 4, 5_H and 5bar_H are
#         trivial, 45bar_H is chi^2, and tau = 0.111 + 4.850i. It has 14 parameters for 10 observables and gives
#         m_b/m_tau = 0.92. Next best: 37 with 14 parameters, 74 with 12, 83 with 10.
#       - so(10): best chi^2 253, already reached with 10 parameters. m_s/m_b is five times too small.
#   (d) Pati and Salam's best coupling gives 1 : eps : eps^7 at the cusp.
#   (e) Every Pati-Salam content, with nu^c in the right-handed triplet, passes every cyclic anomaly test of
#       SL(2, Z/8) (../twist_anomaly_level8.py), so the anomaly does not exclude the fits.
#   (f) Why Pati and Salam fail. At the unification scale their best fits give m_d/m_e = 0.36 and m_s/m_mu = 0.17,
#       against the data's 3.4 and 0.32 times m_b/m_tau. The (15,2,2) dominates both light generations, so the down
#       quark comes out lighter than the electron. Georgi and Jarlskog's texture, with the 15 in the second
#       generation only, does not occur.
#   (g) The exact su(5) fit is tuned. Some observables move up to 160 times faster than the parameters
#       (log-derivatives; m_e/m_mu the most), as the cusp obstruction for 10 10 leads one to expect.
#   (h) Its neutrinos fail. The Weinberg operator 5bar 5bar H_u H_u couples {0,3,7} to itself: pattern (0,2,2) at the
#       cusp, so the two lighter neutrinos come out near eps^2 = 5e-4 of the heaviest at Im tau = 4.85, while
#       dm21^2/dm31^2 = 0.03 needs about 0.17. Refitted with the PMNS angles and that ratio, 14 observables, at weights
#       2, 4, 6 and both orderings: best chi^2 417 (16 parameters, normal ordering); inverted about 1e5.
#   (i) With a type-I seesaw the neutrinos fit, in inverted ordering only. nu^c goes in {0,3,7} too, the only triplet
#       for it that passes the anomaly tests, so the whole 16 sits in one triplet. The Dirac coupling 5bar 1 5_H has
#       weight 2 or 4 and the 5_H's character; the Majorana coupling 1 1 has weight 2, 4 or 6 and either character.
#       Eight options, both orderings, 40 starts each from the charged fit, and 200 more in normal ordering for the
#       four with a trivial Majorana character:
#       - Inverted, trivial Majorana character, all four options: chi^2 2.5 for the 14 observables, with 18 or 20
#         parameters. So they fit, with more parameters than observables. The largest pulls are s23 (-0.6) and
#         m_mu/m_tau (+1.4); tau moves along Im tau = 4.84. They give m_b/m_tau = 0.76, neutrino masses summing to
#         0.100-0.122 eV and m_bb = 0.041-0.047 eV. delta_CP differs from one option to the next, so it is not fixed.
#       - Majorana character chi^2: chi^2 3e3 or more in inverted ordering, 1.1e3 or more in normal.
#       - Normal ordering: best chi^2 238 (Dirac weight 4, Majorana weight 2).
#       Inverted ordering with that sum is disfavoured by DESI DR2 with the CMB in LCDM, sum < 0.064 eV (95%,
#       arXiv:2503.14744), as every inverted spectrum is (sum >= 0.099 eV), but allowed in w0waCDM, which DR2 prefers:
#       sum < 0.163 eV, 0.129 eV with DES Y5 supernovae (arXiv:2503.14738). KamLAND-Zen 800 gives m_bb < 28-122 meV
#       (90%, by nuclear matrix element; arXiv:2406.11438).
#   (j) What the inverted fits predict: profiles. From each fit, m_bb (or the mass sum) is held at a target by a stiff
#       extra residual and the 14 observables refitted, target after target (a local search, so each chi^2 is an upper
#       bound on the profile).
#       - The two options with 18 parameters (Dirac weight 2) keep the lightest mass near 1 meV: the sum stays at
#         0.100-0.101 eV, the least that inverted ordering allows, even when held at 0.2 eV. m_bb stays near the top
#         of its band: 45-47 meV at the fit, and holding it at 35 meV costs chi^2 +11 and +15.
#       - With Dirac weight 4 (20 parameters) the extra freedom moves them: with Majorana weight 2, m_bb runs over
#         20-44 meV at chi^2 2.4-2.6 (the sum up to 0.123 eV); with Majorana weight 4, the sum runs up to 0.2 eV.
#       So the reading predicts m_bb and the sum only in its most economical options: Sigma m = 0.100 eV and
#       m_bb = 45-47 meV, inside KamLAND-Zen's range of limits.
#   (k) Is tau fixed by the arithmetic? From each inverted fit, Im tau is held at each value of a grid, walking away
#       from the fit on both sides, and everything else (Re tau included) refitted, 6 starts per value (a local search,
#       so each chi^2 is an upper bound on the profile). Im tau is pinned: chi^2 stays within 4 of its minimum, 2.5,
#       only between 4.78 and 5.0, in all four options, while Re tau is not: inside that window it lies anywhere from
#       -0.38 to 0.29, by option and height. So the data fix one number, eps = |q|^(1/8) = exp(-pi Im tau / 4) = 0.022,
#       and not Re tau. Pre-registered test (prereg_cm_tau.md, written before the profile was read): the principal CM
#       points of Q(sqrt -7) of conductor 1, 2, 3 and 4, the forms [1, b, c], have Im tau = sqrt 7/2, sqrt 7,
#       3 sqrt 7/2 and 2 sqrt 7, and the hypothesis that the modulus is one of them passes if one comes within
#       chi^2 + 4. None does: Delta chi^2 is about 115 at 2 sqrt 7 = 5.29 and over 4000 at 3 sqrt 7/2 = 3.97 and
#       below. Post hoc (an addendum to prereg_cm_tau.md): the list left out the non-principal points of conductor 3
#       and 4, [2, +-1, 8] at tau = -+1/4 + 1.984i, [4, +-1, 4] at -+1/8 + 0.992i and [4, 0, 7] at 1.323i; with tau
#       fixed there and the coefficients refitted (--cm-np), chi^2 is above 1.5e6 at all five. The modulus is not a
#       CM point of the ninth field of conductor up to 4. (Every tau in Q(sqrt -7) is a CM point of some conductor,
#       so only small conductors make a test; the first inside the window has conductor 15.) Nor is it the bound on the
#       coefficients that pins Im tau: from the profile's points at 3 sqrt 7/2, 4.5, 4.84, 5.0 and 2 sqrt 7, refits with
#       the bound widened from 50 to 200, 1000 and 1e5, four starts each (--tau-box), lower chi^2 by at most 1.2 from
#       4.84 to 5.29, with coefficients up to 85, and by up to a tenth at 4.5 and 3.97, where it stays in the hundreds
#       and thousands. Every conclusion stands.
# Run: python3 unified_fits.py            re-evaluates unified_fits_points.json (a few seconds)
#      python3 unified_fits.py --profile  the profiles of (j), stored in the same file: about 40 minutes on eight cores
#      python3 unified_fits.py --profile-tau  the profile of (k), stored in the same file: about an hour on eight cores
#      python3 unified_fits.py --tau-box  the wider-bound refits of (k), stored in the same file: two hours, nine cores
#      python3 unified_fits.py --cm-np    the post-hoc refits of (k) at the non-principal CM points, stored in the same
#                                         file: about 40 minutes on ten cores
#      python3 unified_fits.py --search   the scans and refits of (c) and the fits of (h) and (i): several hours on
#                                         eleven cores (the su(5) scan with free weights is most of it)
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
    Ku, KA, KB = (s['Ku'], s['KA'], s['KB']) if 'Ku' in s else (2 * s['k10'],) + (s['k10'] + s['k5'],) * 2
    g = [sym(s['T10'], Ku, s['hu']), gen(s['T10'], s['T5'], KA, s['hd'])]
    if s['h45']:
        g.append(gen(s['T10'], s['T5'], KB, s['h45']))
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
    KH, KF = (s['KH'], s['KF']) if 'KH' in s else (2 * s['k'],) * 2
    return [sym(s['T'], KH, s['h10']), sym(s['T'], KF, s['h126'])]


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
    KP, KS = (s['KP'], s['KS']) if 'KP' in s else (s['kL'] + s['kR'],) * 2
    return [gen(s['TL'], s['TR'], KP, s['hP']), gen(s['TL'], s['TR'], KS, s['hS'])]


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


DATA_NU = dict(DATA, p12=R.LEP['s12'], p13=R.LEP['s13'], p23=R.LEP['s23'], r=R.LEP['r'])


def su5_nu_groups(s, KW):
    """su(5) with the Weinberg operator 5bar 5bar H_u H_u: T5 coupled to itself, character hu^2 = 1."""
    return su5_groups(s) + [sym(s['T5'], KW, '1+:0')]


def su5_nu_obs(p, g, ordering):
    tau = p[0] + 1j * p[1]
    cu, k = coeffs(p, 2, len(g[0]), False)
    ca, k = coeffs(p, k, len(g[1]), False)
    cb, k = coeffs(p, k, len(g[2]), True)
    cw, k = coeffs(p, k, len(g[3]), False)
    Mu, A, B, W = (mat(c, x, tau) for c, x in zip((cu, ca, cb, cw), g))
    o = obs(Mu, A + B, (A - 3 * B).T)
    Me = (A - 3 * B).T
    we, ve = np.linalg.eigh(Me @ Me.conj().T)
    Un, sv = R.takagi(W)
    cols = [0, 1, 2] if ordering == 'NO' else [1, 2, 0]
    m = sv[cols]
    a = np.abs(ve.conj().T @ Un[:, cols]) ** 2
    o.update(p12=a[0, 1] / (1 - a[0, 2]), p13=a[0, 2], p23=a[1, 2] / (1 - a[0, 2]),
             r=(m[1] ** 2 - m[0] ** 2) / abs(m[2] ** 2 - (m[0] ** 2 if ordering == 'NO' else m[1] ** 2)))
    return o


def su5_ss_groups(s, e):
    """su(5) with a type-I seesaw: nu^c in a triplet TN, Dirac coupling 5bar 1 5_H (T5 x TN, character hu) of form
    weight KD, Majorana coupling (TN x TN, character hR) of form weight KR."""
    return su5_groups(s) + [gen(s['T5'], e['TN'], e['KD'], s['hu']), sym(e['TN'], e['KR'], e['hR'])]


def su5_ss_obs(p, g, ordering):
    tau = p[0] + 1j * p[1]
    k = 2 + 2 * (len(g[0]) - 1) + 2 * (len(g[1]) - 1) + 2 * len(g[2])
    cd, k = coeffs(p, k, len(g[3]), False)
    cr, k = coeffs(p, k, len(g[4]), False)
    MD, MR = mat(cd, g[3], tau), mat(cr, g[4], tau)
    W = MD @ np.linalg.solve(MR, MD.T)
    return su5_nu_obs(np.concatenate([p[:2 + 2 * (len(g[0]) - 1) + 2 * (len(g[1]) - 1) + 2 * len(g[2])], [1.0, 0.0]]),
                      g[:3] + [[_Fixed(W)]], ordering)


def su5_ss_predict(s, e, p, ordering, dm2=None, g=None):
    """Neutrino masses (eV, scaled to |dm^2_3l|), their sum, m_bb and delta_CP at a seesaw fit."""
    g = g or su5_ss_groups(s, e)
    tau = p[0] + 1j * p[1]
    k = 2 + 2 * (len(g[0]) - 1)
    ca, k = coeffs(p, k, len(g[1]), False)
    cb, k = coeffs(p, k, len(g[2]), True)
    cd, k = coeffs(p, k, len(g[3]), False)
    cr, k = coeffs(p, k, len(g[4]), False)
    Me = (mat(ca, g[1], tau) - 3 * mat(cb, g[2], tau)).T
    MD, MR = mat(cd, g[3], tau), mat(cr, g[4], tau)
    we, ve = np.linalg.eigh(Me @ Me.conj().T)
    Un, sv = R.takagi(MD @ np.linalg.solve(MR, MD.T))
    cols = [0, 1, 2] if ordering == 'NO' else [1, 2, 0]
    m = sv[cols]
    d3 = abs(m[2] ** 2 - (m[0] ** 2 if ordering == 'NO' else m[1] ** 2))
    m = m * np.sqrt((dm2 or (R.DM31 if ordering == 'NO' else 2.49e-3)) / d3)
    P = ve.conj().T @ Un[:, cols]
    a = np.abs(P) ** 2
    s13 = a[0, 2]
    s12, s23 = a[0, 1] / (1 - s13), a[1, 2] / (1 - s13)
    J = np.imag(P[0, 0] * P[1, 1] * np.conj(P[0, 1]) * np.conj(P[1, 0]))
    nrm = np.sqrt(s12 * (1 - s12) * s23 * (1 - s23) * s13) * (1 - s13)
    cosd = (a[1, 0] - s12 * (1 - s23) - (1 - s12) * s23 * s13) / (2 * np.sqrt(s12 * (1 - s12) * s23 * (1 - s23) * s13))
    return m, float(m.sum()), float(abs(np.sum(P[0, :] ** 2 * m))), float(np.degrees(np.arctan2(J / nrm, cosd)) % 360)


class _Fixed:
    """A precomputed matrix that behaves like a Term."""

    def __init__(self, M):
        self.M = M

    def matrix(self, tau):
        return self.M


def chi2_nu(o):
    return float(sum(((o[k] - v[0]) / v[1]) ** 2 for k, v in DATA_NU.items()))


def _fit_nu(args):
    s, p0, KW, ordering, starts, seed = args
    g = su5_nu_groups(s, KW)
    n = len(p0) + 2 * (len(g[3]) - 1)
    rng = np.random.default_rng(seed)
    lo, hi = [-0.5, 0.8] + [-50.0] * (n - 2), [0.5, 6.0] + [50.0] * (n - 2)
    best = None
    for j in range(starts):
        if j % 2 == 0:      # from the exact charged fit, Weinberg coefficients random
            q = np.concatenate([p0, rng.normal(0, 5, n - len(p0))])
        else:
            q = np.concatenate([[rng.uniform(-0.5, 0.5), rng.uniform(0.85, 5.0)], rng.normal(0, 5, n - 2)])
        f = lambda q: R.safe([(su5_nu_obs(q, g, ordering)[k] - v[0]) / v[1] for k, v in DATA_NU.items()])  # noqa
        try:
            r = least_squares(f, np.clip(q, lo, hi), bounds=(lo, hi), max_nfev=800)
        except (np.linalg.LinAlgError, ValueError):
            continue
        if best is None or 2 * r.cost < best[0]:
            best = (2 * r.cost, list(r.x))
    return KW, ordering, n, best


def _fit_ss(args):
    s, p0, e, ordering, starts, seed = args
    g = su5_ss_groups(s, e)
    n = len(p0) + 2 * (len(g[3]) - 1) + 2 * (len(g[4]) - 1)
    rng = np.random.default_rng(seed)
    lo, hi = [-0.5, 0.8] + [-50.0] * (n - 2), [0.5, 6.0] + [50.0] * (n - 2)
    best = None
    for j in range(starts):
        if j % 2 == 0:
            q = np.concatenate([p0, rng.normal(0, 5, n - len(p0))])
        else:
            q = np.concatenate([[rng.uniform(-0.5, 0.5), rng.uniform(0.85, 5.0)], rng.normal(0, 5, n - 2)])
        f = lambda q: R.safe([(su5_ss_obs(q, g, ordering)[k] - v[0]) / v[1] for k, v in DATA_NU.items()])  # noqa
        try:
            r = least_squares(f, np.clip(q, lo, hi), bounds=(lo, hi), max_nfev=800)
        except (np.linalg.LinAlgError, ValueError):
            continue
        if best is None or 2 * r.cost < best[0]:
            best = (2 * r.cost, list(r.x))
    return e, ordering, n, best


SEESAWS = [dict(TN='3-:037', KD=2, KR=KR, hR=hR) for KR, hR in ((2, '1+:0'), (4, '1+:0'), (4, '1+:4'), (6, '1+:4'))] + \
          [dict(TN='3-:037', KD=4, KR=KR, hR=hR) for KR, hR in ((2, '1+:0'), (4, '1+:0'), (4, '1+:4'), (6, '1+:4'))]


MBB_TARGETS = (0.044, 0.040, 0.035, 0.030, 0.025, 0.020)
SUM_TARGETS = (0.100, 0.105, 0.120, 0.140, 0.160, 0.200)


def _profile_ss(args):
    """From an inverted seesaw fit, hold m_bb (or the mass sum) at each target in turn, by a stiff extra residual,
    and refit the 14 observables, continuing from the previous target; 4 starts per target."""
    s, e, p0, kind, seed = args
    g = su5_ss_groups(s, e)
    lo, hi = [-0.5, 0.8] + [-50.0] * (len(p0) - 2), [0.5, 6.0] + [50.0] * (len(p0) - 2)
    rng = np.random.default_rng(seed)
    res = lambda q: [(su5_ss_obs(q, g, 'IO')[k] - v[0]) / v[1] for k, v in DATA_NU.items()]  # noqa: E731
    p, out = np.array(p0), []
    for t in (MBB_TARGETS if kind == 'mbb' else SUM_TARGETS):
        def f(q):
            try:
                x = su5_ss_predict(s, e, q, 'IO', g=g)
                return R.safe(res(q) + [((x[2] if kind == 'mbb' else x[1]) - t) / (5e-4 if kind == 'mbb' else 1e-3)])
            except (np.linalg.LinAlgError, ValueError):
                return np.full(len(DATA_NU) + 1, 1e6)
        best = None
        for j in range(4):
            q0 = p.copy() if j == 0 else p + rng.normal(0, 0.05, len(p)) * (np.abs(p) + 0.1)
            q0[1] = p[1]
            try:
                r = least_squares(f, np.clip(q0, lo, hi), bounds=(lo, hi), max_nfev=3000)
            except (np.linalg.LinAlgError, ValueError):
                continue
            c = float(np.sum(np.array(res(r.x)) ** 2))
            x = su5_ss_predict(s, e, r.x, 'IO', g=g)
            if best is None or c < best[0]:
                best = (c, float(x[2]), float(x[1]), r.x)
        p = best[3]
        out.append(dict(target=t, chi2=best[0], mbb=best[1], sum=best[2]))
    return e, kind, out


CM_TAU = {-7: 7 ** 0.5 / 2, -28: 7 ** 0.5, -63: 3 * 7 ** 0.5 / 2, -112: 2 * 7 ** 0.5}  # Im tau of [1, b, c], D = -7f^2
TAU_GRID = tuple(sorted(set(CM_TAU.values()) | {2.0, 3.3, 4.2, 4.5, 4.7, 4.78, 4.84, 4.87, 4.9, 5.0, 5.15}))


def _profile_tau(args):
    """From an inverted seesaw fit, hold Im tau at each value of TAU_GRID on one side of the fit, walking away from it,
    and refit everything else (Re tau included), continuing from the previous value; 6 starts per value."""
    s, e, p0, side, seed = args
    g = su5_ss_groups(s, e)
    rng = np.random.default_rng(seed)
    res = lambda q: [(su5_ss_obs(q, g, 'IO')[k] - v[0]) / v[1] for k, v in DATA_NU.items()]  # noqa: E731
    p0 = np.array(p0)
    lo, hi = np.array([-0.5] + [-50.0] * (len(p0) - 2)), np.array([0.5] + [50.0] * (len(p0) - 2))
    ys = sorted((y for y in TAU_GRID if y >= p0[1]) if side == 'up' else (y for y in TAU_GRID if y < p0[1]),
                reverse=(side != 'up'))
    p, out = p0.copy(), []
    for y in ys:
        def f(q):
            try:
                return R.safe(res(np.concatenate([[q[0], y], q[1:]])))
            except (np.linalg.LinAlgError, ValueError):
                return np.full(len(DATA_NU), 1e6)
        best = None
        for j in range(6):
            q0 = np.delete(p, 1)
            if j:
                q0 = q0 + rng.normal(0, 0.1, len(q0)) * (np.abs(q0) + 0.1)
            if j == 5:
                q0[0] = rng.uniform(-0.5, 0.5)
            try:
                r = least_squares(f, np.clip(q0, lo, hi), bounds=(lo, hi), max_nfev=3000)
            except (np.linalg.LinAlgError, ValueError):
                continue
            if best is None or 2 * r.cost < best[0]:
                best = (2 * r.cost, np.concatenate([[r.x[0], y], r.x[1:]]))
        p = best[1]
        out.append(dict(y=y, chi2=float(best[0]), p=[float(x) for x in p]))
    return e, side, out

TAU_BOX_HEIGHTS = (CM_TAU[-63], 4.5, 4.84, 5.0, CM_TAU[-112])
TAU_BOXES = (200.0, 1000.0, 1e5)


def _tau_box(args):
    """From a point of the Im tau profile, refit with the bound on the coefficients widened from 50 to each of
    TAU_BOXES in turn: from the previous best, from the fit itself (Im tau moved) and from two perturbed points."""
    s, e, p0, y, q, seed = args
    g = su5_ss_groups(s, e)
    rng = np.random.default_rng(seed)
    res = lambda r: [(su5_ss_obs(r, g, 'IO')[k] - v[0]) / v[1] for k, v in DATA_NU.items()]  # noqa: E731

    def f(r):
        try:
            return R.safe(res(np.concatenate([[r[0], y], r[1:]])))
        except (np.linalg.LinAlgError, ValueError):
            return np.full(len(DATA_NU), 1e6)
    cur, out = np.delete(np.array(q), 1), []
    for B in TAU_BOXES:
        lo, hi = np.array([-0.5] + [-B] * (len(cur) - 1)), np.array([0.5] + [B] * (len(cur) - 1))
        starts = [cur.copy(), np.delete(np.array(p0), 1)]
        for _ in range(2):
            starts.append(cur + rng.normal(0, 0.3, len(cur)) * (np.abs(cur) + 1.0))
        best = None
        for q0 in starts:
            try:
                r = least_squares(f, np.clip(q0, lo, hi), bounds=(lo, hi), max_nfev=5000)
            except (np.linalg.LinAlgError, ValueError):
                continue
            if best is None or 2 * r.cost < best[0]:
                best = (2 * r.cost, r.x)
        if best[0] < float(np.sum(f(cur) ** 2)):
            cur = best[1]
        out.append(dict(B=B, chi2=float(np.sum(f(cur) ** 2)),
                        p=[float(x) for x in np.concatenate([[cur[0], y], cur[1:]])]))
    return e, y, out


# Post hoc: the non-principal CM points of Q(sqrt -7) of conductor 3 and 4 (tau = (-b + sqrt D)/2a), which the
# pre-registered list of principal forms [1, b, c] left out; [4, -1, 4] is [4, 1, 4] moved by tau -> -1/tau.
CM_NP = {'[4, 1, 4]': (-1 / 8, 63 ** 0.5 / 8), '[4, -1, 4]': (1 / 8, 63 ** 0.5 / 8),
         '[2, 1, 8]': (-1 / 4, 63 ** 0.5 / 4), '[2, -1, 8]': (1 / 4, 63 ** 0.5 / 4), '[4, 0, 7]': (0.0, 112 ** 0.5 / 8)}


def _cm_np(args):
    """Hold tau at a CM point and refit the coefficients (bound 50): from the fit, from the profile's point at the
    nearest height, from the fits near omega with the same weights, from four perturbed points and two random ones."""
    s, e, starts, name, tau, seed = args
    g = su5_ss_groups(s, e)
    rng = np.random.default_rng(seed)
    res = lambda q: [(su5_ss_obs(q, g, 'IO')[k] - v[0]) / v[1] for k, v in DATA_NU.items()]  # noqa: E731

    def f(c):
        try:
            return R.safe(res(np.concatenate([[tau[0], tau[1]], c])))
        except (np.linalg.LinAlgError, ValueError):
            return np.full(len(DATA_NU), 1e6)
    n = len(starts[0])
    lo, hi = np.full(n, -50.0), np.full(n, 50.0)
    allstarts = list(starts) + [starts[0] + rng.normal(0, 0.3, n) * (np.abs(starts[0]) + 1.0) for _ in range(4)] + \
        [rng.uniform(-5, 5, n) for _ in range(2)]
    best = None
    for c0 in allstarts:
        try:
            r = least_squares(f, np.clip(c0, lo, hi), bounds=(lo, hi), max_nfev=3000)
        except (np.linalg.LinAlgError, ValueError):
            continue
        if best is None or 2 * r.cost < best[0]:
            best = (2 * r.cost, [float(x) for x in r.x])
    return name, e, best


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


def weighted_assignments(kind, maxpar=14):
    """Higgs weights free: each coupling's form weight in {2, 4, 6} on its own; only the new cases (weights not all
    equal to those of a Higgs of weight 0)."""
    Ks = (2, 4, 6)
    if kind == 'ps':
        for TL, TR, KP, KS, hP, hS in itertools.product(RING, RING, Ks, Ks, HIGGS, HIGGS):
            s = dict(TL=TL, TR=TR, KP=KP, KS=KS, hP=hP, hS=hS)
            if KP != KS and L8.mass_terms(TL, TR, KP, hP) and L8.mass_terms(TL, TR, KS, hS):
                if ps_npar(ps_groups(s)) <= maxpar:
                    yield s
    elif kind == 'so10':
        for T, KH, KF, h10, h126 in itertools.product(RING, Ks, Ks, HIGGS, HIGGS):
            s = dict(T=T, KH=KH, KF=KF, h10=h10, h126=h126)
            if KH != KF and L8.mass_terms(T, T, KH, h10, symmetric=True) and \
                    L8.mass_terms(T, T, KF, h126, symmetric=True) and so10_npar(so10_groups(s)) <= maxpar:
                yield s
    else:
        for T10, T5, Ku, KA, KB, hu, hd, h45 in itertools.product(RING, RING, Ks, Ks, Ks, HIGGS, HIGGS, HIGGS):
            s = dict(T10=T10, T5=T5, Ku=Ku, KA=KA, KB=KB, hu=hu, hd=hd, h45=h45)
            if KA == KB and (Ku, KA) in ((2, 2), (2, 4), (6, 4), (6, 6)):
                continue                      # weight 0 Higgs: k10, k5 in {1, 3} give these, scanned before
            if L8.mass_terms(T10, T10, Ku, hu, symmetric=True) and L8.mass_terms(T10, T5, KA, hd) and \
                    L8.mass_terms(T10, T5, KB, h45) and su5_npar(su5_groups(s)) <= maxpar:
                yield s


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


def scan(weighted, starts=60):
    """Every assignment with at most 14 real parameters, 60 starts each: Higgs of weight 0, or (weighted) the
    new cases with each coupling's form weight free."""
    from multiprocessing import Pool
    if weighted:
        tasks = [(k, s, starts, 40000 + 1000 * j + i) for j, k in enumerate(('ps', 'so10', 'su5'))
                 for i, s in enumerate(weighted_assignments(k))]
    else:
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
    if '--profile' in sys.argv:
        path = os.path.join(HERE, 'unified_fits_points.json')
        points = json.load(open(path))
        b = points['su5_w']
        io = [x for x in points['su5_ss'] if x['ordering'] == 'IO' and x['e']['hR'] == '1+:0']
        tasks = [(b['s'], x['e'], np.array(x['p']), kind, 900 + 10 * i + j) for i, x in enumerate(io)
                 for j, kind in enumerate(('mbb', 'sum'))]
        from multiprocessing import Pool
        with Pool(8) as pool:
            points['su5_ss_profile'] = [dict(e=e, kind=k, points=o) for e, k, o in pool.imap_unordered(_profile_ss, tasks)]
        json.dump(points, open(path, 'w'), indent=1)
        sys.exit()
    if '--profile-tau' in sys.argv:
        path = os.path.join(HERE, 'unified_fits_points.json')
        points = json.load(open(path))
        b = points['su5_w']
        io = [x for x in points['su5_ss'] if x['ordering'] == 'IO' and x['e']['hR'] == '1+:0']
        tasks = [(b['s'], x['e'], np.array(x['p']), side, 1100 + 10 * i + j) for i, x in enumerate(io)
                 for j, side in enumerate(('up', 'down'))]
        from multiprocessing import Pool
        with Pool(8) as pool:
            walks = list(pool.imap_unordered(_profile_tau, tasks))
        prof = {}
        for e, side, o in walks:
            prof.setdefault(json.dumps(e, sort_keys=True), []).extend(o)
        points['su5_ss_tau_profile'] = [dict(e=json.loads(k), points=sorted(v, key=lambda q: q['y']))
                                        for k, v in prof.items()]
        json.dump(points, open(path, 'w'), indent=1)
        sys.exit()
    if '--tau-box' in sys.argv:
        path = os.path.join(HERE, 'unified_fits_points.json')
        points = json.load(open(path))
        b = points['su5_w']
        io = {json.dumps(x['e'], sort_keys=True): x for x in points['su5_ss']
              if x['ordering'] == 'IO' and x['e']['hR'] == '1+:0'}
        tasks = []
        for i, x in enumerate(points['su5_ss_tau_profile']):
            for j, h in enumerate(TAU_BOX_HEIGHTS):
                q = min(x['points'], key=lambda q: abs(q['y'] - h))
                assert abs(q['y'] - h) < 1e-3
                tasks.append((b['s'], x['e'], io[json.dumps(x['e'], sort_keys=True)]['p'], q['y'], q['p'],
                              500 + 10 * i + j))
        from multiprocessing import Pool
        with Pool(9) as pool:
            points['su5_ss_tau_box'] = [dict(e=e, y=y, boxes=o) for e, y, o in pool.imap_unordered(_tau_box, tasks)]
        json.dump(points, open(path, 'w'), indent=1)
        sys.exit()
    if '--cm-np' in sys.argv:
        path = os.path.join(HERE, 'unified_fits_points.json')
        points = json.load(open(path))
        b = points['su5_w']
        io = [x for x in points['su5_ss'] if x['ordering'] == 'IO' and x['e']['hR'] == '1+:0']
        prof = {json.dumps(x['e'], sort_keys=True): x['points'] for x in points['su5_ss_tau_profile']}
        omega = [x for x in points['su5_ss'] if x['p'][1] < 1.4]
        tasks = []
        for i, x in enumerate(io):
            pr = prof[json.dumps(x['e'], sort_keys=True)]
            for j, (name, tau) in enumerate(CM_NP.items()):
                near = min(pr, key=lambda q: abs(q['y'] - tau[1]))
                starts = [np.array(x['p'][2:]), np.array(near['p'][2:])]
                starts += [np.array(w['p'][2:]) for w in omega if len(w['p']) == len(x['p']) and w['e'] == x['e']]
                tasks.append((b['s'], x['e'], starts, name, tau, 7000 + 10 * i + j))
        from multiprocessing import Pool
        with Pool(10) as pool:
            out = list(pool.imap_unordered(_cm_np, tasks))
        points['su5_ss_cm_np'] = [dict(form=n, e=e, chi2=r[0], p=list(CM_NP[n]) + r[1]) for n, e, r in out]
        json.dump(points, open(path, 'w'), indent=1)
        sys.exit()
    if '--search' in sys.argv:
        points = {}
        for weighted in (False, True):
            res = scan(weighted)
            print('best chi^2 per kind and number of parameters:',
                  {(r['kind'], r['npar']): min(x['chi2'] for x in res if (x['kind'], x['npar']) ==
                                             (r['kind'], r['npar']) and x['chi2'] is not None) for r in res})
            points.update({k + ('_w' if weighted else ''): v for k, v in refit(res).items()})
        b = points['su5_w']
        if b['chi2'] < 1e-6:          # the exact su(5) fit: add the neutrinos
            from multiprocessing import Pool
            tasks = [(b['s'], np.array(b['p']), KW, o, 40, 7 + 10 * KW + (o == 'IO')) for KW in (2, 4, 6)
                     for o in ('NO', 'IO')]
            with Pool(6) as pool:
                points['su5_nu'] = [dict(KW=KW, ordering=o, npar=n, chi2=c[0], p=c[1])
                                    for KW, o, n, c in pool.imap_unordered(_fit_nu, tasks)]
                tasks = [(b['s'], np.array(b['p']), e, o, 40, 300 + 2 * i + (o == 'IO')) for i, e in enumerate(SEESAWS)
                         for o in ('NO', 'IO')]
                tasks += [(b['s'], np.array(b['p']), e, 'NO', 50, 700 + 10 * i + j)
                          for i, e in enumerate(x for x in SEESAWS if x['hR'] == '1+:0') for j in range(4)]
                best = {}
                for e, o, n, c in pool.imap_unordered(_fit_ss, tasks):
                    key = json.dumps([e, o], sort_keys=True)
                    if key not in best or c[0] < best[key]['chi2']:
                        best[key] = dict(e=e, ordering=o, npar=n, chi2=c[0], p=c[1])
                points['su5_ss'] = list(best.values())
        json.dump(points, open(os.path.join(HERE, 'unified_fits_points.json'), 'w'), indent=1)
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
    for key in ('ps', 'ps_w', 'su5', 'su5_w', 'so10', 'so10_w'):
        if key not in B:
            continue
        b, kind = B[key], key.split('_')[0]
        groups, f_obs, npar = KINDS[kind]
        g = groups(b['s'])
        o = f_obs(np.array(b['p']), g)
        c = chi2(o)
        assert abs(c - b['chi2']) < 1e-6 * b['chi2'] + 1e-12 and npar(g) == b['npar'] <= 14
        assert c < 1e-10 if key == 'su5_w' else c > 40
        print(f"(c) {names[kind]}{', Higgs weights free' if key.endswith('_w') else ''}: best chi^2 {c:.1f} for 10 "
              f"observables with {b['npar']} real parameters, "
              f"tau = {b['p'][0]:+.3f} {b['p'][1]:+.3f}i; {b['s']}")
        print("    " + ", ".join(f"{k} {o[k]:.3g} ({(o[k] - v[0]) / v[1]:+.1f})" for k, v in DATA.items())
              + f"; m_b/m_tau {o['mb_mtau']:.2f}")
    s = B['ps']['s']
    g = ps_groups(s)[0]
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
    print("(f) generation by generation at Pati and Salam's best fits (data at the unification scale: m_d/m_e = "
          f"{DATA['md_ms'][0] * DATA['ms_mb'][0] / (DATA['me_mmu'][0] * DATA['mmu_mtau'][0]):.2f} x m_b/m_tau, "
          f"m_s/m_mu = {DATA['ms_mb'][0] / DATA['mmu_mtau'][0]:.2f} x m_b/m_tau):")
    for key in ('ps', 'ps_w'):
        b = B[key]
        g, p = ps_groups(b['s']), np.array(b['p'])
        tau = p[0] + 1j * p[1]
        cp, k = coeffs(p, 2, len(g[0]), False)
        cs, k = coeffs(p, k, len(g[1]), True)
        P, S = mat(cp, g[0], tau), mat(cs, g[1], tau)
        r = np.sort(np.linalg.svd(P + S, compute_uv=False)) / np.sort(np.linalg.svd(P - 3 * S, compute_uv=False))
        print(f"   {key}: m_d/m_e {r[0]:.2f}, m_s/m_mu {r[1]:.2f}, m_b/m_tau {r[2]:.2f}")
        assert r[0] < 0.5 and 0.1 < r[1] < 0.3
    b = B['su5_w']
    g, p = su5_groups(b['s']), np.array(b['p'])
    fl = lambda q: np.log([su5_obs(q, g)[k] for k in DATA])  # noqa: E731
    J = np.array([(fl(p + h) - fl(p - h)) / 2e-7 for h in np.eye(len(p)) * 1e-7]).T * np.abs(p)
    worst = np.max(np.abs(J), axis=1)
    print("(g) the exact su(5) fit is tuned: largest |d log(observable) / d log|parameter|| "
          + ", ".join(f"{k} {w:.0f}" for k, w in zip(DATA, worst)))
    assert max(worst) > 100
    import mpmath as mp
    mp.mp.dps = 30
    tau, k, ms = mp.mpc(p[0], p[1]), 2, []
    for (K, ra, rb, h, sy), x in zip(((b['s']['Ku'], b['s']['T10'], b['s']['T10'], b['s']['hu'], True),
                                       (b['s']['KA'], b['s']['T10'], b['s']['T5'], b['s']['hd'], False),
                                       (b['s']['KB'], b['s']['T10'], b['s']['T5'], b['s']['h45'], False)), g):
        c, k = coeffs(p, k, len(x), len(ms) == 2)
        M = L8.mass_matrix(L8.mass_terms(ra, rb, K, h, symmetric=sy), [mp.mpc(z.real, z.imag) for z in map(complex, c)],
                           K, tau)
        ms.append(np.array(M.tolist(), complex))
    c30 = chi2(obs(ms[0], ms[1] + ms[2], (ms[1] - 3 * ms[2]).T))
    print(f"    with the forms evaluated to 30 digits (level8_eis), chi^2 {c30:.1e}")
    assert c30 < 1e-10
    print("(h) its neutrinos, from the Weinberg operator of the 5bar (T5 coupled to itself), fitted with "
          "14 observables (the 10 above, the three PMNS angles and dm21^2/|dm3l^2|):")
    for e in sorted(B['su5_nu'], key=lambda e: (e['KW'], e['ordering'])):
        g = su5_nu_groups(b['s'], e['KW'])
        o = su5_nu_obs(np.array(e['p']), g, e['ordering'])
        c = chi2_nu(o)
        assert abs(c - e['chi2']) < 1e-6 * e['chi2'] and c > 300
        print(f"   weight {e['KW']}, {e['ordering']}: chi^2 {c:.0f} with {e['npar']} real parameters; "
              + ", ".join(f"{k} {o[k]:.3g} ({(o[k] - v[0]) / v[1]:+.1f})" for k, v in DATA_NU.items()
                          if abs((o[k] - v[0]) / v[1]) > 3))
    print("(i) with a type-I seesaw instead, nu^c in {0,3,7} too (the only triplet for nu^c that passes the anomaly "
          "tests; the whole 16 in one triplet), Dirac coupling of the 5_H's character, Majorana coupling as listed:")
    ss = sorted(B['su5_ss'], key=lambda e: (e['ordering'], e['chi2']))
    for e in ss:
        g = su5_ss_groups(b['s'], e['e'])
        o = su5_ss_obs(np.array(e['p']), g, e['ordering'])
        c = chi2_nu(o)
        assert abs(c - e['chi2']) < 1e-6 * e['chi2']
        line = (f"   {e['ordering']}, Dirac weight {e['e']['KD']}, Majorana weight {e['e']['KR']} character "
                f"{e['e']['hR']}: chi^2 {c:.2f} with {e['npar']} real parameters, tau = {e['p'][0]:+.3f} {e['p'][1]:+.3f}i")
        if c < 10:
            m, S, mbb, d = su5_ss_predict(b['s'], e['e'], np.array(e['p']), e['ordering'])
            line += (f"; largest pulls " + ", ".join(f"{k} {(o[k] - v[0]) / v[1]:+.1f}" for k, v in DATA_NU.items()
                                                       if abs((o[k] - v[0]) / v[1]) > 0.5)
                     + f"; m_b/m_tau {o['mb_mtau']:.2f}; masses {np.round(m, 4)} eV, sum {S:.3f} eV, m_bb {mbb:.3f} eV, "
                       f"delta_CP {d:.0f} deg")
        print(line)
    io = [e for e in ss if e['ordering'] == 'IO' and e['e']['hR'] == '1+:0']
    no = [e for e in ss if e['ordering'] == 'NO']
    assert len(io) == 4 and max(e['chi2'] for e in io) < 3 and min(e['chi2'] for e in no) > 200
    sums = [su5_ss_predict(b['s'], e['e'], np.array(e['p']), 'IO')[1] for e in io]
    assert 0.099 < min(sums) and max(sums) < 0.13
    print("(j) Profiles of the four inverted fits: m_bb, or the mass sum, held at each target in turn (--profile):")
    prof = {(json.dumps(x['e'], sort_keys=True), x['kind']): x['points'] for x in B['su5_ss_profile']}
    for e in io:
        key = json.dumps(e['e'], sort_keys=True)
        pm, ps = prof[(key, 'mbb')], prof[(key, 'sum')]
        print(f"   Dirac weight {e['e']['KD']}, Majorana weight {e['e']['KR']} ({e['npar']} parameters, best chi^2 "
              f"{e['chi2']:.2f}):")
        print("      m_bb  " + ", ".join(f"{q['mbb'] * 1e3:.0f} meV: {q['chi2']:.1f}" for q in pm))
        print("      sum   " + ", ".join(f"{q['sum'] * 1e3:.0f} meV: {q['chi2']:.1f}" for q in ps))
        at35 = next(q for q in pm if q['target'] == 0.035)
        if e['npar'] == 18:        # the mass sum stays at the inverted minimum, and m_bb near the top of its band
            assert all(q['sum'] < 0.1015 for q in ps) and at35['chi2'] - e['chi2'] > 9
        elif e['e']['KR'] == 2:    # m_bb free across the band
            assert all(q['chi2'] < 3 and abs(q['mbb'] - q['target']) < 1e-3 for q in pm)
        else:                      # the mass sum free from 0.12 eV up to 0.2 eV
            assert all(q['chi2'] < 3 for q in ps) and all(abs(q['sum'] - q['target']) < 2e-3 for q in ps
                                                          if q['target'] >= 0.12)

    print("(k) Is tau fixed by the arithmetic? Im tau held at each value of a grid, everything else refitted "
          "(--profile-tau):")
    pre = {round(y, 3): D for D, y in CM_TAU.items()}
    for x in sorted(B['su5_ss_tau_profile'], key=lambda x: (x['e']['KD'], x['e']['KR'])):
        g = su5_ss_groups(b['s'], x['e'])
        qs = x['points']
        for q in qs:            # the stored points reproduce their chi^2
            c = chi2_nu(su5_ss_obs(np.array(q['p']), g, 'IO'))
            assert abs(c - q['chi2']) < 1e-6 * max(1.0, q['chi2']) and q['p'][1] == q['y']
        best = min(qs, key=lambda q: q['chi2'])
        print(f"   Dirac weight {x['e']['KD']}, Majorana weight {x['e']['KR']}: "
              + ", ".join(f"{q['y']:.3f}{'*' if round(q['y'], 3) in pre else ''}: {q['chi2']:.1f}" for q in qs)
              + f"; Re tau over the walk {min(q['p'][0] for q in qs):+.2f} to {max(q['p'][0] for q in qs):+.2f}")
        assert 4.8 < best['y'] < 4.95 and best['chi2'] < 3
        inside = [q['y'] for q in qs if q['chi2'] - best['chi2'] < 4]
        assert min(inside) > 4.78 and max(inside) < 5.0          # Im tau pinned to (4.78, 5.0)
        for q in qs:            # pre-registered (prereg_cm_tau.md): every CM height of Q(sqrt -7) fails
            if round(q['y'], 3) in pre:
                assert q['chi2'] - best['chi2'] > 100
    print("   (* = the principal CM points [1, b, c] of Q(sqrt -7) of conductor 1, 2, 3, 4: Im tau = sqrt7/2, sqrt7, "
          "3 sqrt7/2, 2 sqrt7.)")
    print("   On the grid, from sqrt7/2 up, Im tau is pinned within (4.78, 5.0) at Delta chi^2 < 4 in all four "
          "options, Re tau is not; every principal CM height of the ninth field costs Delta chi^2 > 100: the "
          "pre-registered test fails.")
    print("   Not the bound on the coefficients (--tau-box): from the profile's points at five heights, refitted with")
    print("   the bound widened from 50 to 200, 1000 and 1e5, four starts each; chi^2 over the four options:")
    prof = {json.dumps(x['e'], sort_keys=True): x['points'] for x in B['su5_ss_tau_profile']}
    rows = {}
    for x in B['su5_ss_tau_box']:
        g = su5_ss_groups(b['s'], x['e'])
        q50 = next(q for q in prof[json.dumps(x['e'], sort_keys=True)] if q['y'] == x['y'])
        for o in x['boxes']:            # the stored refits reproduce their chi^2 and respect their bound
            c = chi2_nu(su5_ss_obs(np.array(o['p']), g, 'IO'))
            assert abs(c - o['chi2']) < 1e-6 * max(1.0, o['chi2']) and o['p'][1] == x['y']
            assert max(abs(v) for v in o['p'][2:]) <= o['B']
        assert [o['B'] for o in x['boxes']] == list(TAU_BOXES) and x['boxes'][-1]['chi2'] <= q50['chi2']
        best = min(min(q['chi2'] for q in prof[json.dumps(x['e'], sort_keys=True)]),
                   min(o['chi2'] for y in B['su5_ss_tau_box'] if y['e'] == x['e'] for o in y['boxes']))
        rows.setdefault(round(x['y'], 3), []).append((q50['chi2'], x['boxes'][-1]['chi2'], best,
                                                      max(abs(v) for v in x['boxes'][-1]['p'][2:])))
    for y, r in sorted(rows.items()):
        c50, cB = [t[0] for t in r], [t[1] for t in r]
        print(f"      Im tau {y:.3f}{'*' if y in pre else ''}: {min(c50):.1f} to {max(c50):.1f} with the bound 50, "
              f"{min(cB):.1f} to {max(cB):.1f} with 1e5; coefficients up to {max(t[3] for t in r):.0f}")
        assert len(r) == 4
        if 4.8 < y < 5.3:               # near the window the bound changes chi^2 by less than 1.5
            assert all(t[0] - t[1] < 1.5 for t in r)
        if y in pre:                    # and every CM height still fails
            assert all(t[1] - t[2] > 100 for t in r)
        assert (y == 4.84) == all(t[1] - t[2] < 4 for t in r)
    print("   so the bound on the coefficients does not pin Im tau: the data do.")
    print("   Post hoc (--cm-np; addendum to prereg_cm_tau.md): the non-principal CM points of conductor 3 and 4, "
          "which the list left out, with tau fixed and the coefficients refitted; chi^2 over the four options:")
    rows = {}
    for o in B['su5_ss_cm_np']:         # the stored refits reproduce their chi^2, at the CM point itself
        g = su5_ss_groups(b['s'], o['e'])
        c = chi2_nu(su5_ss_obs(np.array(o['p']), g, 'IO'))
        assert abs(c - o['chi2']) < 1e-6 * max(1.0, o['chi2']) and tuple(o['p'][:2]) == CM_NP[o['form']]
        assert max(abs(v) for v in o['p'][2:]) <= 50
        rows.setdefault(o['form'], []).append(o['chi2'])
    for n, (x, y) in CM_NP.items():
        print(f"      {n} at tau = {x:+.3f} + {y:.3f}i: {min(rows[n]):.3g} to {max(rows[n]):.3g}")
        assert len(rows[n]) == 4 and min(rows[n]) > 1e6
    print("   so no CM point of the ninth field of conductor up to 4 is the modulus. Every tau in Q(sqrt -7) is a CM "
          "point of some conductor; the first inside the window is [4, +-3, 99], of conductor 15, at -+3/8 + 4.961i.")
