# Masses and mixing in the spin reading at level 8: couplings of weight 0, the harmonic multiplets of siegel_forms.py,
# with every family in a ringing triplet of SL(2, Z/8) and one Higgs doublet of character 1 or chi^2 (H~ has the
# same character, since both characters are real).
# Build the forms of level 8 first (ringing_fits.py says how); this script needs only irreps.json and the
# group-theory helpers of level8_eis.py.
# Default run (about 40 s): the structures and the rigid predictions, then a re-evaluation of the best points of the
# searches (spin_fits_points.json).
#   (a) A triplet new at level 8 facing one of S4''s has exactly one coupling structure, through 6+:013457, with
#       either Higgs. So its mass ratios depend on tau alone. Pattern A (015 x 024 and 037 x 046 with the trivial
#       Higgs, 015 x 046 and 037 x 024 with chi^2, either order) gives near the cusp
#         m2/m3 ~ 1.6 eps / Im tau and m1/m2 ~ 1.26 eps^2 |sin(pi Re tau)|,  eps = |q|^(1/8);
#       pattern B (the other pairings of new with old) has m1/m2 -> 1/sqrt 2.
#   (b) The charged leptons in pattern A fix tau = +-0.1206 + 2.9121i, with no free coupling. Two ratios and two
#       coordinates, so this is not a test; what follows is.
#   (c) With L in a new triplet the Weinberg operator has one structure, and gives sin^2 th23 = 0. With L in an old
#       triplet the anomaly at level 8 needs a triplet nu^c in the new partner, which is e^c's twist; the type-I
#       seesaw then has no free parameter, and misses the data by chi^2 ~ 1.5e4 (Weinberg instead: 2 real
#       parameters, best chi^2 ~ 2300).
#   (d) Searches with free coefficients (--search, about 10 minutes on 11 cores; a new search keeps, for each
#       assignment, the better of its point and the stored one): every lepton assignment, with the
#       Weinberg operator or a seesaw with nu^c in a ringing triplet; every quark assignment, with one Higgs or with
#       two Higgs doublets of different characters for the up and down quarks. Eleven lepton fits are exact; the best
#       quark chi^2 is about 2000 for 8 observables either way.
#   (e) Of the exact lepton fits, those that pass every cyclic anomaly test of SL(2, Z/8) with ringing quarks are
#       two assignments, in Pati and Salam's pattern (Q, L in 3-:015; u^c, d^c, e^c, nu^c in 3-:037; trivial
#       Higgs) and in SO(10)'s (everything in 3-:046, Higgs chi^2). The quarks of those assignments miss by
#       chi^2 > 1e4.
#   python3 spin_fits.py [--search]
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
import siegel_forms as SF  # noqa: E402

RING = ['3-:015', '3-:037', '3-:024', '3-:046']
EXACT = 1e-3
NEW, OLD = RING[:2], RING[2:]
# approximate data, Standard Model running to 2e16 GeV for the charged-lepton ratios (Xing, Zhang and Zhou,
# arXiv:1112.3112); the rest as in ringing_fits.py
LEP = dict(me_mmu=(0.004737, 0.0002), mmu_mtau=(0.05881, 0.0045), s12=(0.307, 0.012), s13=(0.0220, 0.0006),
           s23=(0.51, 0.04), r=(0.0297, 0.0009))
QRK = dict(mu_mc=(1.93e-3, 0.60e-3), mc_mt=(2.82e-3, 0.12e-3), md_ms=(5.05e-2, 0.62e-2), ms_mb=(1.82e-2, 0.10e-2),
           s12=(0.2274, 0.0068), s13=(0.00349, 0.00013), s23=(0.0400, 0.0012), J=(2.89e-5, 0.29e-5))


def takagi(M):
    W, s, _ = np.linalg.svd(M)
    U = W * np.exp(0.5j * np.angle(np.diag(W.conj().T @ M @ W.conj())))
    o = np.argsort(s)
    return U[:, o], s[o]


def coeffs(p, sizes):
    out, k = [], 2
    for n in sizes:
        out.append(np.array([1.0 + 0j] + [complex(p[k + 2 * i], p[k + 2 * i + 1]) for i in range(n - 1)]))
        k += 2 * (n - 1)
    return out


def matrices(p, Ks):
    f = SF.siegel_logs(complex(p[0], p[1]))
    return [np.einsum('n,p,npab->ab', c, f, K) for c, K in zip(coeffs(p, [len(K) for K in Ks]), Ks)]


def charged(Me):
    w, v = np.linalg.eigh(Me @ Me.conj().T)
    return np.sqrt(np.maximum(w, 0)), v


def lepton_obs(Me, Mn, order):
    me, ve = charged(Me)
    U, s = takagi(Mn)
    cols = [0, 1, 2] if order == 'NO' else [1, 2, 0]
    m = s[cols]
    r = (m[1] ** 2 - m[0] ** 2) / abs(m[2] ** 2 - (m[0] ** 2 if order == 'NO' else m[1] ** 2))
    A = np.abs(ve.conj().T @ U[:, cols]) ** 2
    s13 = A[0, 2]
    return dict(me_mmu=me[0] / me[1], mmu_mtau=me[1] / me[2], s12=A[0, 1] / (1 - s13), s13=s13,
                s23=A[1, 2] / (1 - s13), r=r)


def quark_obs(Mu, Md):
    mu, vu = charged(Mu)
    md, vd = charged(Md)
    V = vu.conj().T @ vd
    A = np.abs(V)
    c13 = np.sqrt(max(1 - A[0, 2] ** 2, 1e-30))
    return dict(mu_mc=mu[0] / mu[1], mc_mt=mu[1] / mu[2], md_ms=md[0] / md[1], ms_mb=md[1] / md[2],
                s12=A[0, 1] / c13, s13=A[0, 2], s23=A[1, 2] / c13,
                J=abs(np.imag(V[0, 1] * V[1, 2] * np.conj(V[0, 2]) * np.conj(V[1, 1]))))


def chi2(o, data):
    return float(sum(((o[k] - v[0]) / v[1]) ** 2 for k, v in data.items()))


def lepton_structs(s):
    Te = SF.structures(s['rL'], s['re'], s['rH'])
    if s['rN'] == 'W':
        return [Te, SF.structures(s['rL'], s['rL'], '1+:0', symmetric=True)]
    return [Te, SF.structures(s['rL'], s['rN'], s['rH']), SF.structures(s['rN'], s['rN'], '1+:0', symmetric=True)]


def lepton_point(p, Ks, order):
    Ms = matrices(p, Ks)
    Mn = Ms[1] if len(Ms) == 2 else Ms[1] @ np.linalg.solve(Ms[2], Ms[1].T)
    return lepton_obs(Ms[0], Mn, order)


def quark_point(p, Ks):
    return quark_obs(*matrices(p, Ks))


def safe_resid(f, data, n):
    def r(p):
        try:
            with np.errstate(all='ignore'):
                o = f(p)
                v = np.array([(o[k] - x[0]) / x[1] for k, x in data.items()])
        except (np.linalg.LinAlgError, ValueError, ZeroDivisionError):
            return np.full(n, 1e6)
        return np.where(np.isfinite(v), v, 1e6)
    return r


def fit(resid, n, starts, rng):
    lo, hi = [-0.5, 0.6] + [-60.0] * (n - 2), [0.5, 8.0] + [60.0] * (n - 2)
    best = None
    for _ in range(starts):
        p0 = [rng.uniform(-0.5, 0.5), rng.uniform(0.9, 6.0)] + list(rng.normal(0, 3, n - 2))
        r = least_squares(resid, p0, bounds=(lo, hi), max_nfev=600)
        if best is None or r.cost < best.cost:
            best = r
    return 2 * best.cost, list(best.x)


def _lepton_job(arg):
    i, s, starts = arg
    Ts = lepton_structs(s)
    if not all(Ts):
        return None
    Ks = [SF.stack(T) for T in Ts]
    n = 2 + sum(2 * (len(T) - 1) for T in Ts)
    rng = np.random.default_rng(700 + i)
    out = []
    for order in ('NO', 'IO'):
        c, p = fit(safe_resid(lambda p: lepton_point(p, Ks, order), LEP, 6), n, starts, rng)
        out.append(dict(s, order=order, npar=n, chi2=c, p=p))
    return out


def _quark_job(arg):
    i, s, starts = arg
    Ts = [SF.structures(s['rQ'], s['ru'], s['hu']), SF.structures(s['rQ'], s['rd'], s['hd'])]
    if not all(Ts):
        return None
    Ks = [SF.stack(T) for T in Ts]
    n = 2 + sum(2 * (len(T) - 1) for T in Ts)
    c, p = fit(safe_resid(lambda p: quark_point(p, Ks), QRK, 8), n, starts, np.random.default_rng(100 + i))
    return [dict(s, npar=n, chi2=c, p=p)]


def qkey(r):
    return (r['rQ'], r['ru'], r['rd'], r['hu'], r['hd'])


def lkey(r):
    return (r['rL'], r['re'], r['rH'], r['rN'], r['order'])


def run_search(starts_l=40, starts_q=60, procs=11):
    from multiprocessing import Pool
    L = [dict(rL=a, re=b, rH=h, rN=n) for a, b, h, n in itertools.product(RING, RING, ('1+:0', '1+:4'), ['W'] + RING)]
    Q = [dict(rQ=a, ru=b, rd=c, hu=h, hd=k)
         for a, b, c, h, k in itertools.product(RING, RING, RING, ('1+:0', '1+:4'), ('1+:0', '1+:4'))]
    with Pool(procs) as pool:
        lep = [x for r in pool.map(_lepton_job, [(i, s, starts_l) for i, s in enumerate(L)]) if r for x in r]
        qrk = [x for r in pool.map(_quark_job, [(i, s, starts_q) for i, s in enumerate(Q)]) if r for x in r]
    n_lep = len(lep)
    path = os.path.join(HERE, 'spin_fits_points.json')
    if os.path.exists(path):          # keep, for each assignment, the better of this search and the stored one
        P = json.load(open(path))
        best = {qkey(r): r for r in qrk}
        for r in P['quarks']:
            if qkey(r) not in best or r['chi2'] < best[qkey(r)]['chi2']:
                best[qkey(r)] = r
        qrk = list(best.values())
        have = {lkey(r) for r in lep if r['chi2'] < EXACT}
        lep += [r for r in P['leptons'] if lkey(r) not in have]
    lep.sort(key=lambda r: r['chi2'])
    qrk.sort(key=lambda r: r['chi2'])
    exact = [r for r in lep if r['chi2'] < EXACT]
    json.dump(dict(leptons=exact, quarks=qrk, n_lepton_fits=n_lep, n_quark_fits=len(qrk)), open(path, 'w'))
    print(f"leptons: {len(lep)} fits, {len(exact)} with chi^2 < {EXACT}; quarks: {len(qrk)} fits, best chi^2 "
          f"{qrk[0]['chi2']:.1f}; written to spin_fits_points.json")


def solve_tau(Te):
    """The points tau with the charged-lepton ratios of LEP, for one structure Te."""
    target = [LEP['me_mmu'][0], LEP['mmu_mtau'][0]]
    sols = []
    for x0, y0 in itertools.product(np.linspace(-0.45, 0.45, 10), (2.5, 3.5)):
        def f(p):
            m, _ = charged(Te(complex(*p)))
            return [np.log(m[0] / m[1] / target[0]), np.log(m[1] / m[2] / target[1])]
        try:
            r = least_squares(f, [x0, y0], bounds=([-0.5, 0.9], [0.5, 9]))
        except ValueError:
            continue
        if r.cost < 1e-16 and not any(np.allclose(r.x, s, atol=1e-5) for s in sols):
            sols.append(r.x)
    return sorted(sols, key=lambda s: s[0])


def main():
    print("(a) structures psi psi^c H Y between ringing triplets, with Y of weight 0:")
    for rH in ('1+:0', '1+:4'):
        for ra, rb in itertools.product(RING, RING):
            T = SF.structures(ra, rb, rH)
            if ra in NEW and rb in OLD or ra in OLD and rb in NEW:
                assert [t.h.label for t in T] == ['6+:013457']
        print(f"   Higgs {rH}: " + "; ".join(f"{a[3:]}x{b[3:]} {len(SF.structures(a, b, rH))}"
                                             for a, b in itertools.product(RING, RING)))
    Te = SF.structures('3-:015', '3-:024', '1+:0')[0]
    eps = lambda y: np.exp(-2 * np.pi * y / 8)
    for y in (4.0, 8.0):
        m = [np.linalg.svd(Te(complex(x, y)), compute_uv=False)[::-1] for x in (0.0, 0.25, 0.5)]
        a = m[2][1] / m[2][2] * y / eps(y)
        b = m[2][0] / m[2][1] / eps(y) ** 2
        print(f"   pattern A at Im tau = {y}: m2/m3 = {a:.3f} eps/Im tau; m1/m2 = {b:.4f} eps^2 at Re tau = 1/2, "
              f"{m[1][0] / m[1][1] / eps(y) ** 2 / b:.4f} of that at 1/4 (sin(pi/4) = 0.7071), "
              f"{m[0][0] / m[0][1]:.1e} at 0")
        assert 1.5 < a < 1.8 and 1.2 < b < 1.3 and m[0][0] / m[0][1] < 1e-12
    Tb = SF.structures('3-:015', '3-:046', '1+:0')[0]
    mb = charged(Tb(complex(0.2, 5.0)))[0]
    print(f"   pattern B at tau = 0.2 + 5i: m1/m2 = {mb[0] / mb[1]:.4f}")
    assert abs(mb[0] / mb[1] - 2 ** -0.5) < 1e-3

    print("(b) the charged leptons in pattern A fix tau:")
    sols = solve_tau(Te)
    print("   " + ", ".join(f"{x:+.4f}{y:+.4f}i" for x, y in sols))
    assert len(sols) == 2 and abs(sols[0][0] + sols[1][0]) < 1e-4 and abs(sols[0][1] - 2.9121) < 1e-3

    print("(c) the rigid neutrino sectors at that tau (normal ordering; the inverted is worse in each):")
    tau = complex(*sols[1])
    W = SF.structures('3-:015', '3-:015', '1+:0', symmetric=True)
    assert len(W) == 1
    o = lepton_obs(Te(tau), W[0](tau), 'NO')
    print("   L new (3-:015), Weinberg, one structure: " + ", ".join(f"{k} {v:.3g}" for k, v in o.items()))
    assert o['s23'] < 1e-3
    Te2 = SF.structures('3-:024', '3-:015', '1+:0')[0]
    sols2 = solve_tau(Te2)
    tau2 = complex(*sols2[1])
    R = SF.structures('3-:015', '3-:015', '1+:0', symmetric=True)[0]
    Me = Te2(tau2)
    o = lepton_obs(Me, Me @ np.linalg.solve(R(tau2), Me.T), 'NO')
    c = chi2(o, LEP)
    print(f"   L old (3-:024), e^c = nu^c = 3-:015, seesaw with no free parameter at {tau2.real:+.4f}"
          f"{tau2.imag:+.4f}i: " + ", ".join(f"{k} {v:.3g}" for k, v in o.items()) + f"; chi^2 {c:.0f}")
    assert c > 1e4

    P = json.load(open(os.path.join(HERE, 'spin_fits_points.json')))
    print(f"(d) searches with free coefficients: {P['n_lepton_fits']} lepton fits, {len(P['leptons'])} of them exact "
          f"(chi^2 < {EXACT}); {P['n_quark_fits']} quark fits.")
    for b in P['leptons']:
        o = lepton_point(np.array(b['p']), [SF.stack(T) for T in lepton_structs(b)], b['order'])
        assert abs(chi2(o, LEP) - b['chi2']) < 1e-6
    QF = {(b['rQ'], b['ru'], b['rd'], b['hu']): b for b in P['quarks'] if b['hu'] == b['hd']}
    for b in P['quarks']:
        Ks = [SF.stack(SF.structures(b['rQ'], b['ru'], b['hu'])), SF.stack(SF.structures(b['rQ'], b['rd'], b['hd']))]
        c = chi2(quark_point(np.array(b['p']), Ks), QRK)
        assert abs(c - b['chi2']) < 1e-6 * c
    one = [b for b in P['quarks'] if b['hu'] == b['hd']]
    two = [b for b in P['quarks'] if b['hu'] != b['hd']]
    for name, X in (('one Higgs', one), ('two Higgs doublets of different characters', two)):
        b = X[0]
        print(f"   best quark model with {name} ({len(X)} assignments): Q {b['rQ']}, u^c {b['ru']} (Higgs {b['hu']}), "
              f"d^c {b['rd']} (Higgs {b['hd']}), {b['npar']} real parameters: chi^2 {b['chi2']:.0f} for 8 observables")
        assert 1500 < b['chi2']

    print("(e) the exact lepton fits against every cyclic anomaly test of SL(2, Z/8) (../twist_anomaly_level8.py), "
          "with Q, u^c, d^c in ringing triplets:")
    sys.path.insert(0, os.path.dirname(HERE))
    import twist_anomaly_level8 as TA
    G = TA.G
    BG = {g: G.backgrounds(g) for g, _ in G.cyclic_classes()}
    nm = lambda r: f"3[{r[3:]}]"
    survivors = []
    for b in P['leptons']:
        ok = [(rQ, ru, rd) for rQ, ru, rd in itertools.product(RING, RING, RING)
              if not G.failures([(nm(rQ), 'Q'), (nm(ru), 'uc'), (nm(rd), 'dc'), (nm(b['rL']), 'L'),
                                 (nm(b['re']), 'ec'), (nm(b['rN']), 'nc')], BG)]
        if ok:
            survivors.append((b, ok))
    print(f"   {len(survivors)} of the {len(P['leptons'])} pass with some ringing quarks:")
    for b, ok in survivors:
        Ms = matrices(np.array(b['p']), [SF.stack(T) for T in lepton_structs(b)])
        U, s = takagi(Ms[1] if len(Ms) == 2 else Ms[1] @ np.linalg.solve(Ms[2], Ms[1].T))
        cols = [0, 1, 2] if b['order'] == 'NO' else [1, 2, 0]
        m = s[cols] * np.sqrt(2.513e-3 / abs(s[cols][2] ** 2 - (s[cols][0] if b['order'] == 'NO' else s[cols][1]) ** 2))
        qs = [f"Q {q[0]}, u^c {q[1]}, d^c {q[2]}: " + (f"quark chi^2 {QF[q + (b['rH'],)]['chi2']:.0f}"
              if q + (b['rH'],) in QF else "no quark Yukawa coupling, so massless quarks") for q in ok]
        print(f"   L {b['rL']}, e^c {b['re']}, nu^c {b['rN']}, Higgs {b['rH']}, {b['order']}, {b['npar']} real "
              f"parameters, tau {b['p'][0]:+.3f}{b['p'][1]:+.3f}i: sum of masses {m.sum():.3f} eV; quarks "
              + "; ".join(qs))
        assert all(QF[q + (b['rH'],)]['chi2'] > 1e4 for q in ok if q + (b['rH'],) in QF)
    assert {(b['rL'], b['re'], b['rN'], b['rH']) for b, _ in survivors} == {
        ('3-:015', '3-:037', '3-:037', '1+:0'), ('3-:046', '3-:046', '3-:046', '1+:4')}


if __name__ == '__main__':
    if '--search' in sys.argv:
        run_search()
    else:
        main()
