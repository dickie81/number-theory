# Why the leptons fit at level 8 and the quarks do not: the hierarchies that the cusp allows.
# Reading and forms as in ringing_fits.py (supersymmetric weights; Yukawa couplings are modular forms of level 8).
# At large Im tau a mass matrix built from forms of level 8 has singular values that fall as powers of
# eps = |q|^(1/8) = exp(-2 pi Im tau / 8), fixed by the eigenvalues of T; the coefficients come from the forms.
# The six triplet twists are used, the four ringing ones and 3-:145, 3-:347, which do not ring.
#   (a) The determinant. Every triplet twist of SL(2, Z/8) has det rho(T) = +-i (its T-exponents sum to 2 mod 4),
#       and a bosonic Higgs character sends T to +-1, so det M(tau + 1) = +-det M(tau) for every coupling built
#       from two triplets: m1 m2 m3 falls as a power of |q|^(1/2), i.e. of eps^4. Checked on every structure.
#   (b) The patterns. Over every pair of triplet twists, both Higgs characters and weights 2, 4, 6, the
#       exponents (largest mass first, relative to it) are (0,0,0), (0,0,2), (0,0,4), (0,0,5), (0,2,2), (0,1,3)
#       and (0,1,7): the only fully hierarchical ones are 1 : eps : eps^3 and 1 : eps : eps^7.
#   (c) The invariant. For 1 : eps : eps^3 the ratio kappa = m1 m3^2 / m2^3 does not depend on tau; it is set by
#       the coefficients. The data: charged leptons 1.5, up quarks 243, down quarks 152.
#   (d) Aligned. The 32 assignments in which Q pairs with u^c and with d^c through the same weight-4 structure
#       class with kappa near 300: refitted with 240 starts each, all end at chi^2 = 3114 near Im tau = 5.8,
#       masses right and CKM angles below 1e-5, which fall as eps^4 or eps^6 at the cusp.
#   (e) Split. Up and down couplings that differ in Higgs character or weight: a scan of 200 random couplings per
#       assignment (--scan) keeps those with s12 not suppressed and kappa >= 30 in both sectors in at least 30%
#       of draws; refitted with 240 starts each, the 32 with 10 real parameters all fail, best chi^2 1260, with
#       s23 near 0.001 or near 1 (data 0.040) and J at most 4e-7 (data 2.9e-5).
#   (f) More parameters than data. The other 33 kept assignments have 12 or 14 real parameters, against 8
#       observables; refitted with 240 starts each, the best chi^2 is 449: s23 = 0.044 there, but m_d/m_s is 37 times
#       too small and s13 a third of its value. The next is 650 (every observable within a factor 1.7, pulls up to 15);
#       only one of the 33 has s23 within 3 sigma, and the rest are above 1200.
# Run: python3 quark_patterns.py          about 20 s (re-evaluates quark_patterns_points.json)
#      python3 quark_patterns.py --scan   the selection of (e), about 3 CPU-minutes
#      python3 quark_patterns.py --search the refits of (d), (e) and (f), about 12 CPU-hours
import itertools
import json
import os
import sys
import warnings

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
warnings.filterwarnings('ignore')
import level8_eis as L8  # noqa: E402
import ringing_fits as R  # noqa: E402

T3 = ['3-:015', '3-:037', '3-:024', '3-:046', '3-:145', '3-:347']
HIGGS = ('1+:0', '1+:4')


def structures():
    for a, b, h, K in itertools.product(T3, T3, HIGGS, (2, 4, 6)):
        g = R.terms(a, b, K, h)
        if g:
            yield (a, b, h, K), g


def det_rule(rng):
    sums = {lab: sum(L8.irrep(lab)['texp']) % 4 for lab in T3}
    assert set(L8.twists()) >= set(T3) and all(s == 2 for s in sums.values())
    n, worst = 0, 0.0
    for key, g in structures():
        c = rng.normal(size=len(g)) + 1j * rng.normal(size=len(g))
        tau = 0.21 + 1.1j
        d0 = np.linalg.det(sum(x * t.matrix(tau) for x, t in zip(c, g)))
        d1 = np.linalg.det(sum(x * t.matrix(tau + 1) for x, t in zip(c, g)))
        if abs(d0) < 1e-12:
            continue
        r = d1 / d0
        worst = max(worst, abs(abs(r.real) - 1), abs(r.imag))
        n += 1
    assert worst < 1e-10
    return n, worst


def exponents(g, rng, ys=(7.0, 8.0)):
    c = np.concatenate([[1.0], rng.normal(size=len(g) - 1) + 1j * rng.normal(size=len(g) - 1)])
    sv = [np.linalg.svd(sum(x * t.matrix(0.123 + 1j * y) for x, t in zip(c, g)), compute_uv=False) for y in ys]
    s = -(np.log(sv[1]) - np.log(sv[0])) / ((ys[1] - ys[0]) * 2 * np.pi / 8)
    return s - s[0]


def patterns(rng):
    found = {}
    for key, g in structures():
        s = exponents(g, rng)
        if np.max(np.abs(s - np.round(s))) > 0.03:
            continue          # exactly singular at this order (a massless state); no power law
        found.setdefault(tuple(int(x) for x in np.round(s)), []).append(key)
    return found


KEYS = ('mc_mt', 'mu_mc', 'ms_mb', 'md_ms', 's12', 's23', 's13')


def cusp_exponents(g, a, y0=4.0):
    o = [R.quark_obs(np.concatenate([[0.13, y], a]), g) for y in (y0, y0 + 1)]
    return {k: (-(np.log(o[1][k]) - np.log(o[0][k])) / (2 * np.pi / 8) if min(o[0][k], o[1][k]) > 1e-250
                else np.inf) for k in KEYS}


def aligned_and_split(rng):
    P = json.load(open(os.path.join(HERE, 'quark_patterns_points.json')))
    out = {}
    for name in ('aligned', 'split', 'split_more'):
        rows = []
        for e in P[name]:
            g = R.quark_groups(e['s'])
            o = R.quark_obs(np.array(e['p']), g)
            c = R.chi2(o, R.QRK)
            assert abs(c - e['chi2']) < 1e-6 * e['chi2'], (c, e['chi2'])
            rows.append((c, o, e['s'], g))
        out[name] = rows
    al = out['aligned']
    cs = [r[0] for r in al]
    worst = max(max(r[1]['s12'], r[1]['s23'], r[1]['s13']) for r in al)
    ex = set()
    for c, o, s, g in al:
        for _ in range(3):
            ex.add(int(round(cusp_exponents(g, rng.normal(0, 1, R.npar(g) - 2))['s12'])))
    assert min(cs) > 3000 and worst < 1e-5 and ex <= {4, 6}
    print(f"(d) aligned: {len(al)} assignments, chi^2 {min(cs):.1f} to {max(cs):.1f}, largest CKM angle "
          f"{worst:.1e}; s12 falls as eps^{sorted(ex)} at the cusp")
    sp = out['split']
    cs = [r[0] for r in sp]
    s23 = [r[1]['s23'] for r in sp]
    assert min(cs) > 1000 and all(x < 0.002 or x > 0.99 for x in s23)
    b = min(sp, key=lambda r: r[0])
    print(f"(e) split: {len(sp)} assignments with 10 parameters, best chi^2 {b[0]:.1f} "
          f"(Q {b[2]['rQ']}, u^c {b[2]['ru']}, d^c {b[2]['rd']}): "
          + ", ".join(f"{k} {v:.3g}" for k, v in b[1].items()))
    print(f"   s23 over the {len(sp)}: {sum(x < 0.002 for x in s23)} below 0.002, {sum(x > 0.99 for x in s23)} "
          f"above 0.99 (data 0.040); largest J {max(r[1]['J'] for r in sp):.1e} (data 2.9e-5)")
    mo = sorted(out['split_more'], key=lambda r: r[0])
    near = [r for r in mo if abs(r[1]['s23'] - R.QRK['s23'][0]) < 3 * R.QRK['s23'][1]]
    assert len(mo) == 33 and mo[0][0] > 400 and mo[1][0] > 600 and mo[2][0] > 1200 and len(near) == 1
    assert {R.npar(r[3]) for r in mo} <= {12, 14}
    for c, o, s, g in mo[:2]:
        pulls = {k: (o[k] - v) / e for k, (v, e) in R.QRK.items()}
        print(f"(f) {R.npar(g)} parameters for 8 observables: chi^2 {c:.1f} (Q {s['rQ']}, u^c {s['ru']}, d^c {s['rd']}); "
              + ", ".join(f"{k} {o[k]:.3g} ({pulls[k]:+.0f})" for k in R.QRK))
    print(f"   the other {len(mo) - 2} have chi^2 from {mo[2][0]:.0f} to {mo[-1][0]:.0f}; s23 within 3 sigma in {len(near)} of {len(mo)}")


def _scan_job(Q):
    rng = np.random.default_rng(int(Q[3:]) + 17)
    cache, out = {}, []
    for u, d, hu, hd, kQ, ku, kd in itertools.product(T3, T3, HIGGS, HIGGS, (1, 3), (1, 3), (1, 3)):
        for key in ((Q, u, kQ + ku, hu), (Q, d, kQ + kd, hd)):
            if key not in cache:
                cache[key] = R.terms(*key)
        g = [cache[(Q, u, kQ + ku, hu)], cache[(Q, d, kQ + kd, hd)]]
        if not g[0] or not g[1]:
            continue
        tot = hits = 0
        for _ in range(200):
            a = rng.normal(0, 1, R.npar(g) - 2)
            e = cusp_exponents(g, a)
            if min(e['mc_mt'], e['mu_mc'], e['ms_mb'], e['md_ms']) < 0.8 or not np.isfinite(e['s12']):
                continue
            o = R.quark_obs(np.concatenate([[0.13, 4.0], a]), g)
            tot += 1
            hits += e['s12'] <= 1.2 and o['mu_mc'] / o['mc_mt'] ** 2 >= 30 and o['md_ms'] / o['ms_mb'] ** 2 >= 30
        out.append((dict(rQ=Q, ru=u, rd=d, hu=hu, hd=hd, kQ=kQ, ku=ku, kd=kd), tot, hits, R.npar(g)))
    return out


def scan():
    from multiprocessing import Pool
    with Pool(6) as pool:
        res = sum(pool.map(_scan_job, T3), [])
    keep = [r for r in res if r[1] >= 50 and r[2] >= 0.3 * r[1]]
    print(f"{len(res)} assignments; {len(keep)} kept, {sum(r[3] <= 10 for r in keep)} of them with at most 10 "
          f"real parameters")


def _fit_job(args):
    s, seed = args
    g = R.quark_groups(s)
    f = lambda p: R.safe([(R.quark_obs(p, g)[k] - v[0]) / v[1] for k, v in R.QRK.items()])  # noqa: E731
    return R.search(f, R.npar(g), 60, np.random.default_rng(seed)), s


def search():
    from multiprocessing import Pool
    P = json.load(open(os.path.join(HERE, 'quark_patterns_points.json')))
    for name in ('aligned', 'split', 'split_more'):
        tasks = [(e['s'], 1000 + 10 * i + j) for i, e in enumerate(P[name]) for j in range(4)]
        with Pool(11) as pool:
            out = pool.map(_fit_job, tasks)
        best = {}
        for (c, p), s in out:
            k = json.dumps(s, sort_keys=True)
            if k not in best or c < best[k][0]:
                best[k] = (c, p)
        print(name, 'best chi^2 per assignment:', sorted(round(v[0], 1) for v in best.values()))


def main():
    rng = np.random.default_rng(1)
    n, worst = det_rule(rng)
    print(f"(a) det M(tau + 1) = +-det M(tau) on all {n} structures (deviation {worst:.1e})")
    P = patterns(rng)
    print("(b) exponents of the singular values, relative to the largest, in eps = |q|^(1/8):")
    for k in sorted(P):
        print(f"   {k}: {len(P[k])} structures")
    hier = sorted(k for k in P if 0 < k[1] < k[2])
    assert hier == [(0, 1, 3), (0, 1, 7)], hier
    print("   fully hierarchical: only", hier)
    lep = R.LEP['me_mmu'][0] / R.LEP['mmu_mtau'][0] ** 2
    up = R.QRK['mu_mc'][0] / R.QRK['mc_mt'][0] ** 2
    dn = R.QRK['md_ms'][0] / R.QRK['ms_mb'][0] ** 2
    print(f"(c) kappa = m1 m3^2 / m2^3 from the data: charged leptons {lep:.2f}, up quarks {up:.0f}, "
          f"down quarks {dn:.0f}")
    aligned_and_split(rng)


if __name__ == '__main__':
    if '--scan' in sys.argv:
        scan()
    elif '--search' in sys.argv:
        search()
    else:
        main()
