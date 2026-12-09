# The anomaly of all of S4' = SL(2, Z/4), the twisting group of least level of Q(sqrt-7), and not only of <S>.
# Every cyclic subgroup, by Hsieh's closed forms and by eta invariants on explicit spin 5-manifolds; the methods and
# their sources are described in cyclic_anomaly.py. These are necessary conditions.
# Checks:
#   (a) the two methods agree on every cyclic subgroup, for every content of at most eight irreducible twists;
#   (b) only <S> (Z/16) and <T> (Z/4) constrain anything, and a content of these twists passes every cyclic test
#       exactly when p + q = 0 mod 16 and q is even, with p = #chi - #(chi sgn) and q = #T - #T*;
#   (c) Q, L in a triplet rho and u^c, d^c, e^c in its dual (the Yukawa pattern with a Higgs without twist) need
#       gauge-singlet fermions X:
#       - a single singlet cancels <S> but leaves an anomaly of order 2 on <T>;
#       - the smallest X that passes every test is rho*, a triplet of nu^c, and it is the only one of dimension 3;
#       - at dimension 5 three more pass, and nothing of dimension 1, 2, 4 or 6 does;
#   (d) of the 64 assignments of the two triplets to Q, u^c, d^c, L, e^c, nu^c, the four that pass every cyclic test,
#       pure and mixed, are the four that pass <S>, and Q and L share a triplet in each. With Q and L in different
#       triplets the SU(2) instanton background fails on both <S> and <T>.
#   python3 twist_anomaly_s4.py
import itertools
from fractions import Fraction
import numpy as np
from twist_anomaly import twists
from cyclic_anomaly import Twisting, frac, fr

E, mul, where, TW = twists(7)
I, M1, S, T = (1, 0, 0, 1), (3, 0, 0, 3), (0, 3, 1, 0), (1, 1, 0, 1)
assert len(E) == 48 and {I, M1, S, T} <= set(E)

# the five twists, named by (dimension, a = -i tr rho(S)); NPP's names (arXiv:2006.03058, Table 6, S_NPP = S^-1)
LABEL = {(1, 1): 'chi', (1, -1): 'chi.sgn', (2, 0): 'chi.2', (3, 1): 'T', (3, -1): 'T*'}
NPP = {'chi': "1^'", 'chi.sgn': '1^', 'chi.2': '2^', 'T': "3^'", 'T*': '3^'}
NAMES = ['chi', 'chi.sgn', 'chi.2', 'T', 'T*']
K = {LABEL[(t['dim'], t['a'])]: k for k, t in enumerate(TW)}
assert sorted(K) == sorted(NAMES)
G = Twisting(E, mul, where, {nm: TW[K[nm]]['ch'] for nm in NAMES}, {nm: TW[K[nm]]['dim'] for nm in NAMES}, I, M1)
DUAL = {'chi': 'chi.sgn', 'chi.sgn': 'chi', 'chi.2': 'chi.2', 'T': 'T*', 'T*': 'T'}
for nm in NAMES:
    assert np.allclose(np.conj(G.ch[nm]), G.ch[DUAL[nm]])

ST = mul(S, T)
GENS = {'1': I, '-1': M1, 'T^2': mul(T, T), '-T^2': mul(M1, mul(T, T)), '(ST)^2': mul(ST, ST), 'S': S, 'T': T,
        'ST': ST}
CLASSES = {G.conj_class(G.subgroup(g)) for g, _ in G.cyclic_classes()}
assert len(CLASSES) == 8 and {G.conj_class(G.subgroup(g)) for g in GENS.values()} == CLASSES


if __name__ == '__main__':
    print("S4' = SL(2, Z/4): 48 elements, 8 classes of cyclic subgroups. Charges of each twist, as c in "
          "exp(2 pi i c/n):")
    HD = {cl: G.hsieh_sums(g) for cl, g in GENS.items()}
    for cl, g in GENS.items():
        n, twisted, _ = HD[cl]
        kind = f"Spin x_Z2 Z{n}" if twisted else f"Spin x Z{n}"
        print(f"  <{cl}>: order {n}, {len(G.conj_class(G.subgroup(g)))} conjugate(s), {kind}; "
              + "; ".join(f"{nm} {G.charges(nm, g)}" for nm in NAMES))
    print("  NPP's names: " + ", ".join(f"{nm} = {NPP[nm]}" for nm in NAMES))
    a = {nm: sum(1 if c == 1 else -1 for c in G.charges(nm, S)) for nm in NAMES}
    dT = {nm: G.charges(nm, T).count(1) - G.charges(nm, T).count(3) for nm in NAMES}
    print("  counts a on <S> (eigenvalue i minus -i) and d_T on <T> (charge 1 minus charge 3): "
          + ", ".join(f"{nm} ({a[nm]:+d}, {dT[nm]:+d})" for nm in NAMES))
    assert a == {'chi': 1, 'chi.sgn': -1, 'chi.2': 0, 'T': 1, 'T*': -1}
    assert dT == {'chi': 1, 'chi.sgn': -1, 'chi.2': 0, 'T': -1, 'T*': 1}

    print("Two methods, pure anomaly: Hsieh's closed forms against eta invariants, every content of at most 8 twists:")
    BG = {cl: G.backgrounds(g) for cl, g in GENS.items()}
    multisets = [c for t in range(1, 9) for c in itertools.combinations_with_replacement(NAMES, t)]
    for cl, g in GENS.items():
        n, twisted, d = HD[cl]
        for combo in multisets:
            cnt = {nm: combo.count(nm) for nm in NAMES}
            hp = G.hsieh_content(g, cnt)
            # the closed form does not depend on the representatives of the charges: shift every charge by -n
            sh1 = sum(c * sum(x - n for x in G.charges(nm, g)) for nm, c in cnt.items())
            sh3 = sum(c * sum((x - n) ** 3 for x in G.charges(nm, g)) for nm, c in cnt.items())
            assert G.hsieh_pass(n, twisted, sh1, sh3) == hp
            ep = all(frac(x) == 0 for x in BG[cl]['pure'] @ np.array([cnt[nm] for nm in NAMES]))
            assert hp == ep, (cl, combo)
        seen = sorted({fr(x) for x in BG[cl]['pure'].flatten()}, key=lambda s: Fraction(s))
        print(f"  <{cl}>: {len(BG[cl]['pure'])} backgrounds, agree on all {len(multisets)}; values per twist: {seen}")
        if cl not in ('S', 'T'):
            assert seen == ['0'], cl
    print("  so only <S> and <T> constrain anything")

    # every count vector with entries 0..15: passes every class (closed forms) iff p + q = 0 mod 16 and q is even
    grid = np.array(list(itertools.product(range(16), repeat=5)))
    ok = np.ones(len(grid), bool)
    for cl, (n, twisted, d) in HD.items():
        ds1 = grid @ np.array([d[nm][0] for nm in NAMES])
        ds3 = grid @ np.array([d[nm][1] for nm in NAMES])
        if twisted:
            m = n // 2
            ok &= (((2 * m * m + m + 1) * ds3 - (m + 3) * ds1) % (48 * m) == 0) & ((m * ds3 + ds1) % (2 * m) == 0)
        else:
            ok &= (((n * n + 3 * n + 2) * ds3) % (6 * n) == 0) & ((2 * ds1) % n == 0)
    p = grid[:, 0] - grid[:, 1]
    q = grid[:, 3] - grid[:, 4]
    assert np.array_equal(ok, ((p + q) % 16 == 0) & (q % 2 == 0))
    print(f"  all {len(grid)} contents with up to 15 copies of each twist: every cyclic test passes exactly when "
          "p + q = 0 mod 16 and q is even (p = #chi - #chi.sgn, q = #T - #T*)")

    print("The Standard Model with Q, L in rho and u^c, d^c, e^c in rho*, plus gauge singlets X:")
    show = lambda f: ", ".join(f"<{cl}> {wk} of order {v}" for (cl, wk), v in sorted(f.items())) or 'none'
    for rho in ('T', 'T*'):
        rs = DUAL[rho]
        base = [(rho, 'Q'), (rho, 'L'), (rs, 'uc'), (rs, 'dc'), (rs, 'ec')]
        sigma = 'chi.sgn' if rho == 'T' else 'chi'       # the singlet with a = -a(rho)
        f0 = G.failures(base, BG)
        print(f"  rho = {rho}: without X, anomalies: {show(f0)}")
        assert f0 == {('S', 'pure'): 16, ('T', 'pure'): 4}
        f1 = G.failures(base + [(sigma, None)], BG)
        print(f"    X = {sigma} (one singlet, cancels <S>): {show(f1)}")
        assert f1 == {('T', 'pure'): 2}
        print(f"    its <T> charges {sorted(G.charges(rho, T) + G.charges(sigma, T))} on rho + sigma")
        f2 = G.failures(base + [(DUAL[sigma], None)], BG)
        print(f"    X = {DUAL[sigma]} (the other singlet): {show(f2)}")
        assert f2.get(('S', 'pure')) == 8
        passing, total = {}, 0
        for t in range(1, 7):
            for combo in itertools.combinations_with_replacement(NAMES, t):
                dim = sum(G.dim[nm] for nm in combo)
                if dim > 6:
                    continue
                total += 1
                if not G.failures(base + [(nm, None) for nm in combo], BG):
                    passing.setdefault(dim, []).append(combo)
        print(f"    of all {total} singlet sets X of dimension at most 6, the ones that pass every test: {passing}")
        assert passing[3] == [(rs,)] and min(passing) == 3
        assert sorted(passing[5]) == sorted([tuple(sorted((rs, 'chi.2'), key=NAMES.index)),
                                             tuple(sorted((rs, 'chi', 'chi.sgn'), key=NAMES.index)),
                                             tuple(sorted((sigma, sigma, rho), key=NAMES.index))])
        assert set(passing) == {3, 5}

    print("The 64 assignments of the two triplets to Q, u^c, d^c, L, e^c, nu^c (pure and mixed, every class):")
    kinds = ['Q', 'uc', 'dc', 'L', 'ec', 'nc']
    allpass, spass = [], []
    for choice in itertools.product(('T', 'T*'), repeat=6):
        f = G.failures(list(zip(choice, kinds)), BG)
        if not f:
            allpass.append(choice)
        if not any(cl == 'S' for cl, _ in f):
            spass.append(choice)
        C = dict(zip(kinds, choice))
        if C['Q'] != C['L'] and C['uc'] == C['dc'] == DUAL[C['Q']] and C['ec'] == C['nc'] == DUAL[C['L']]:
            assert f[('S', 'SU2')] == 2 and f[('T', 'SU2')] == 2
    print(f"  {len(allpass)} pass every class; {len(spass)} pass <S>; the same set: {sorted(allpass) == sorted(spass)}")
    for c in allpass:
        print("   ", dict(zip(kinds, c)))
    assert len(allpass) == 4 and sorted(allpass) == sorted(spass)
    assert all(dict(zip(kinds, c))['Q'] == dict(zip(kinds, c))['L'] for c in allpass)
    print("  with Q and L in different triplets (Yukawa pattern), S^1 x S^4 with a unit SU(2) instanton gives an "
          "anomaly of order 2 with holonomy in <S> and in <T>")
