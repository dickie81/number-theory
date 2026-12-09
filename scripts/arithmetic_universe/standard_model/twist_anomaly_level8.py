# The anomaly at level 8: SL(2, Z/8) = Gamma'_8, the twisting group of Q(sqrt-7) at p^3 (O/p^3 = Z/8, w -> 6).
# At the cusp i-infinity, Yukawa couplings that are modular forms of level 8 give masses 1 : eps : eps^3 when they join
# a triplet new at level 8, with T-eigenvalues exp(2 pi i m/8) for m in {0,1,5} or {0,3,7}, to one of S4''s two,
# {0,2,4} and {0,4,6}:
#   with a Higgs of trivial character, {0,1,5} x {0,2,4} and {0,3,7} x {0,4,6};
#   with chi^2, {0,1,5} x {0,4,6} and {0,2,4} x {0,3,7};
# each in either order (README, bullet "At level 8 the cusp gives a hierarchy").
# Here every cyclic subgroup of SL(2, Z/8), by the methods of cyclic_anomaly.py, for every such assignment of the four
# ringing triplets to Q, u^c, d^c, L, e^c. Checks:
#   (a) Hsieh's closed forms and the eta invariants agree on every content tested;
#   (b) S4''s anomaly-free completion pulled back, and the Standard Model plus one singlet nu^c pulled back, pass
#       every cyclic subgroup of SL(2, Z/8) (the second fails at level 4, on <T>);
#   (c) for the hierarchical assignments, a mixed anomaly survives in all 24 with Q and L in different triplets,
#       and no gauge singlet removes it; with Q and L in one triplet (8 assignments) the mixed anomalies vanish, and
#       the smallest sets of gauge singlets of dimension at most 3 that cancel every cyclic anomaly are:
#       - Q and L in a new triplet: one singlet nu^c;
#       - Q and L in one of S4''s triplets: a triplet of nu^c, the new triplet that carries u^c, d^c and e^c.
# These are necessary conditions; failures are explicit backgrounds, so they are rigorous, but passing every cyclic
# test does not prove that the anomaly of all of SL(2, Z/8) vanishes.
#   python3 twist_anomaly_level8.py
import itertools
import numpy as np
from ringing_twists import zmod
from twist_anomaly import twists
from cyclic_anomaly import Twisting

E, mul, where, TW = twists(7, ring=zmod(8), w=6, units=[(1, (1, 0)), (-1, (-1, 0))])
I, M1, S, T = (1, 0, 0, 1), (7, 0, 0, 7), (0, 7, 1, 0), (1, 1, 0, 1)
assert len(E) == 384 and {I, M1, S, T} <= set(E)


def tcharges(ch):
    P = [I]
    for _ in range(8):
        P.append(mul(P[-1], T))
    m = [(sum(ch[where[P[j]]] * np.exp(-2j * np.pi * j * c / 8) for j in range(8)) / 8).real for c in range(8)]
    return [c for c in range(8) for _ in range(int(round(m[c])))]


# name each twist by its dimension and its eigenvalues of T: e.g. 3[015]
NAME = {k: f"{t['dim']}[{''.join(map(str, tcharges(t['ch'])))}]" for k, t in enumerate(TW)}
assert len(set(NAME.values())) == len(TW) == 15
G = Twisting(E, mul, where, {NAME[k]: t['ch'] for k, t in enumerate(TW)},
             {NAME[k]: t['dim'] for k, t in enumerate(TW)}, I, M1)
A = {NAME[k]: t['a'] for k, t in enumerate(TW)}
RINGS = {NAME[k] for k, t in enumerate(TW) if t['rings']}
DUAL = {nm: next(m for m in G.names if np.allclose(np.conj(G.ch[nm]), G.ch[m])) for nm in G.names}
NEW, OLD = ('3[015]', '3[037]'), ('3[024]', '3[046]')
assert {'3[015]', '3[037]', '3[024]', '3[046]'} <= RINGS and DUAL['3[015]'] == '3[037]' and DUAL['3[024]'] == '3[046]'
PAIRING = {'trivial': [('3[015]', '3[024]'), ('3[037]', '3[046]')],
           'chi^2': [('3[015]', '3[046]'), ('3[024]', '3[037]')]}
PARTNER = {h: {x: y for p in ps for x, y in (p, p[::-1])} for h, ps in PAIRING.items()}


if __name__ == '__main__':
    classes = G.cyclic_classes()
    print(f"SL(2, Z/8): {len(E)} elements, {len(TW)} irreducible twists, {len(classes)} classes of cyclic subgroups")
    print("  twists (name = dimension[eigenvalues of T as m in exp(2 pi i m/8)], a = -i tr rho(S), rings?): "
          + ", ".join(f"{nm} a={A[nm]:+d}{' rings' if nm in RINGS else ''}" for nm in G.names))
    BG = {}
    for g, size in classes:
        n, twisted, _ = G.hsieh_sums(g)
        BG[g] = G.backgrounds(g)
    print("  cyclic subgroups by (order, contains -1): "
          + ", ".join(f"({G.order(g)}, {'yes' if G.hsieh_sums(g)[1] else 'no'}) x{size}" for g, size in classes))

    def verdict(content):
        """Failures by the eta method, checked against Hsieh's closed forms class by class (pure part)."""
        f = G.failures(content, BG)
        counts = G.pure_counts(content)
        for g, _ in classes:
            assert G.hsieh_content(g, counts) == ((g, 'pure') not in f), (g, content)
        return f

    def describe(f):
        return "passes every cyclic subgroup" if not f else "fails: " + ", ".join(
            f"<order {G.order(g)}{', -1' if G.hsieh_sums(g)[1] else ''}> {wk} (order {o})"
            for (g, wk), o in sorted(f.items(), key=lambda x: (G.order(x[0][0]), x[0][1])))

    print("Pulled back from S4' (Q, L in a triplet rho of S4', u^c, d^c, e^c in rho*):")
    for rho in OLD:
        rs = DUAL[rho]
        base = [(rho, 'Q'), (rho, 'L'), (rs, 'uc'), (rs, 'dc'), (rs, 'ec')]
        sigma = next(nm for nm in G.names if G.dim[nm] == 1 and A[nm] == -A[rho] and
                     np.allclose(G.ch[nm][[where[g] for g in E]] ** 4, 1))      # a singlet of S4' with a = -a(rho)
        f1, f2 = verdict(base + [(rs, 'nc')]), verdict(base + [(sigma, 'nc')])
        print(f"  rho = {rho}: with a triplet of nu^c in rho*, {describe(f1)}; "
              f"with one nu^c in {sigma}, {describe(f2)}")
        assert not f1 and not f2

    print("The hierarchical assignments: Q's Yukawa partners u^c, d^c and L's partner e^c are its level-8 partners:")
    singlet_sets = [c for t in range(1, 4) for c in itertools.combinations_with_replacement(G.names, t)
                    if sum(G.dim[nm] for nm in c) <= 3]
    results = []
    for h, partner in PARTNER.items():
        for q, l in itertools.product(sorted(partner), repeat=2):
            base = [(q, 'Q'), (partner[q], 'uc'), (partner[q], 'dc'), (l, 'L'), (partner[l], 'ec')]
            f0 = verdict(base)
            mixed = {k: o for k, o in f0.items() if k[1] != 'pure'}
            ok = [c for c in singlet_sets if not verdict(base + [(nm, 'nc') for nm in c])]
            dmin = min((sum(G.dim[nm] for nm in c) for c in ok), default=None)
            least = [c for c in ok if sum(G.dim[nm] for nm in c) == dmin]
            results.append((h, q, l, f0, mixed, least))
            print(f"  Higgs {h}, Q, L in {q}, {l}; u^c, d^c in {partner[q]}, e^c in {partner[l]}:")
            print(f"    without nu^c, {describe(f0)}")
            print(f"    least gauge-singlet completions (dimension <= 3): {least if least else 'none'}")
    same = [r for r in results if r[1] == r[2]]
    diff = [r for r in results if r[1] != r[2]]
    assert all(r[4] for r in diff), "Q and L in different triplets: a mixed anomaly survives"
    assert all(not r[4] for r in same)
    print(f"  Q and L in different triplets: a mixed anomaly in all {len(diff)}, which no gauge singlet removes; "
          f"Q and L in one triplet: no mixed anomaly in all {len(same)}")
    for h, q, l, f0, mixed, least in same:
        if q in NEW:      # a single singlet nu^c, the one that cancels the count of <S>, 8 a(Q) + 7 a(u^c)
            nu = least[0][0]
            assert len(least) == 1 and G.dim[nu] == 1 and (8 * A[q] + 7 * A[PARTNER[h][q]] + A[nu]) % 16 == 0
        else:             # a triplet of nu^c, in the new triplet that carries u^c, d^c and e^c
            assert least == [(PARTNER[h][q],)], (h, q, least)
    print("  so with Q and L in a triplet new at level 8 a single nu^c passes every cyclic test, and with Q and L in "
          "one of S4''s a triplet of nu^c is the least, the new triplet that carries u^c, d^c and e^c")
