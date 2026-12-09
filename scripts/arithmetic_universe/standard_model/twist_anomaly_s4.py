# The anomaly of all of S4' = SL(2, Z/4), the twisting group of least level of Q(sqrt-7), and not only of <S>.
# Restricted to a cyclic subgroup <g>, a twist gives each Weyl fermion a charge. With rho(-1) = (-1)^F the symmetry
# type is Spin x Z_n when -1 is not in <g>, and Spin x_Z2 Z_n when it is. The anomaly of the whole group restricts to
# every subgroup (Davighi and Lohitsiri, SciPost Phys. 10, 074 (2021), section 2), so every cyclic subgroup gives a
# necessary condition. Two methods for the pure anomaly of each:
#   (1) Hsieh's closed forms (arXiv:1808.02881, eqs. (1.2) and (1.3)). For Spin x Z_n:
#       (n^2 + 3n + 2) sum s^3 = 0 mod 6n and 2 sum s = 0 mod n.
#       For Spin x_Z2 Z_2m, with odd charges mod 2m:
#       (2m^2 + m + 1) sum s^3 - (m + 3) sum s = 0 mod 48m and m sum s^3 + sum s = 0 mod 2m.
#   (2) Eta invariants, xi = (eta + h)/2 mod 1, from the equivariant index theorem, on explicit spin 5-manifolds:
#       the lens spaces S^5/Z_N, the lens-space bundles S(H^k1 + H^k2)/Z_N over S^2, and S^1 x K3, with every
#       holonomy in <g, -1> whose lift is consistent.
# Mixed anomalies with the gauge group SU(3) x SU(2) x U(1) (no quotient, charge 6Y) use eta invariants too, on:
#   S^1 x S^4 with a unit SU(3) or SU(2) instanton;
#   S^1 x S^2 x S^2 with hypercharge flux (1, 1);
#   S^3/Z_N x S^2 with unit flux.
# These are necessary conditions.
# Checks:
#   (a) the two methods agree on every cyclic subgroup, for every content of at most eight irreducible twists;
#   (b) only <S> (Z/16) and <T> (Z/4) constrain anything, and a content of these twists passes every cyclic test
#       exactly when p + q = 0 mod 16 and q is even, with p = #chi - #(chi sgn) and q = #T - #T*;
#   (c) Q, L in a triplet rho and u^c, d^c, e^c in its dual (the Yukawa pattern with a Higgs without twist) need
#       gauge-singlet fermions X:
#       - a single singlet cancels <S> but leaves 1/2 on <T>;
#       - the smallest X that passes every test is rho*, a triplet of nu^c, and it is the only one of dimension 3;
#       - at dimension 5 three more pass, and nothing of dimension 1, 2, 4 or 6 does;
#   (d) of the 64 assignments of the two triplets to Q, u^c, d^c, L, e^c, nu^c, the four that pass every cyclic test,
#       pure and mixed, are the four that pass <S>, and Q and L share a triplet in each. With Q and L in different
#       triplets the SU(2) instanton background fails on both <S> and <T>.
#   python3 twist_anomaly_s4.py
import itertools
from fractions import Fraction
from math import gcd, lcm
import numpy as np
from twist_anomaly import twists

E, mul, where, TW = twists(7)
I, M1, S, T = (1, 0, 0, 1), (3, 0, 0, 3), (0, 3, 1, 0), (1, 1, 0, 1)
assert len(E) == 48 and {I, M1, S, T} <= set(E)
INV = {g: next(h for h in E if mul(g, h) == I) for g in E}


def powers(h, n):
    out = [I]
    for _ in range(n):
        out.append(mul(out[-1], h))
    return out


def order(h):
    n, p = 1, h
    while p != I:
        n, p = n + 1, mul(p, h)
    return n


# the five twists, named by (dimension, a = -i tr rho(S)); NPP's names (arXiv:2006.03058, Table 6, S_NPP = S^-1)
LABEL = {(1, 1): 'chi', (1, -1): 'chi.sgn', (2, 0): 'chi.2', (3, 1): 'T', (3, -1): 'T*'}
NPP = {'chi': "1^'", 'chi.sgn': '1^', 'chi.2': '2^', 'T': "3^'", 'T*': '3^'}
NAMES = ['chi', 'chi.sgn', 'chi.2', 'T', 'T*']
K = {LABEL[(t['dim'], t['a'])]: k for k, t in enumerate(TW)}
assert sorted(K) == sorted(NAMES)
DIM = {nm: TW[K[nm]]['dim'] for nm in NAMES}
DUAL = {'chi': 'chi.sgn', 'chi.sgn': 'chi', 'chi.2': 'chi.2', 'T': 'T*', 'T*': 'T'}
for nm in NAMES:
    assert np.allclose(np.conj(TW[K[nm]]['ch']), TW[K[DUAL[nm]]]['ch'])


def chv(nm, g):
    return TW[K[nm]]['ch'][where[g]]


def charges(nm, g):
    """The charges c in [0, n) of the eigenvalues exp(2 pi i c/n) of rho(g), with multiplicity."""
    n = order(g)
    P = powers(g, n)
    out = []
    for c in range(n):
        m = sum(chv(nm, P[j]) * np.exp(-2j * np.pi * j * c / n) for j in range(n)) / n
        assert abs(m.imag) < 1e-9 and abs(m.real - round(m.real)) < 1e-9
        out += [c] * int(round(m.real))
    return out


def frac(x):
    y = x % 1.0
    return 0.0 if min(y, 1 - y) < 1e-8 else y


def fr(x):
    return str(Fraction(frac(x)).limit_denominator(1000))


# ---- the cyclic subgroups, up to conjugacy
ST = mul(S, T)
GENS = {'1': I, '-1': M1, 'T^2': mul(T, T), '-T^2': mul(M1, mul(T, T)), '(ST)^2': mul(ST, ST), 'S': S, 'T': T,
        'ST': ST}


def conj_class(H):
    return frozenset(frozenset(mul(mul(x, h), INV[x]) for h in H) for x in E)


SUBS = {frozenset(powers(g, order(g))[:-1]) for g in E}
CLASSES = {conj_class(H) for H in SUBS}
assert len(CLASSES) == 8
assert {conj_class(frozenset(powers(g, order(g))[:-1])) for g in GENS.values()} == CLASSES


def hsieh_data(g):
    """Per twist, (sum s, sum s^3) over its charges, and the symmetry type of <g>."""
    n = order(g)
    twisted = M1 in powers(g, n)
    return n, twisted, {nm: (sum(charges(nm, g)), sum(c ** 3 for c in charges(nm, g))) for nm in NAMES}


def hsieh_pass(n, twisted, ds1, ds3):
    if twisted:
        m = n // 2
        return ((2 * m * m + m + 1) * ds3 - (m + 3) * ds1) % (48 * m) == 0 and (m * ds3 + ds1) % (2 * m) == 0
    return ((n * n + 3 * n + 2) * ds3) % (6 * n) == 0 and (2 * ds1) % n == 0


# ---- eta invariants
def xi_lens(N, a, h, nm):
    """S^(2k-1)/Z_N, the generator rotating C^k by exp(2 pi i a_j/N), with holonomy h (None if the lift fails)."""
    P = powers(h, N)
    if P[N] != (I if sum(a) % 2 == 0 else M1):
        return None
    tot = sum(chv(nm, P[j]) * np.prod([-0.5j / np.sin(np.pi * j * aj / N) for aj in a]) for j in range(1, N)) / N
    assert abs(tot.imag) < 1e-8
    return tot.real


def xi_bundle(N, kk, a, h, nm):
    """S(H^k1 + H^k2)/Z_N over S^2 (spin when k1 + k2 is even), with holonomy h."""
    P = powers(h, N)
    if P[N] != (I if sum(a) % 2 == 0 else M1) or sum(kk) % 2:
        return None
    tot = 0
    for j in range(1, N):
        th = [np.pi * j * aj / N for aj in a]
        nu = (-0.5j / np.sin(th[0])) * (-0.5j / np.sin(th[1])) * 0.5j * (kk[0] / np.tan(th[0]) + kk[1] / np.tan(th[1]))
        tot += chv(nm, P[j]) * nu
    tot /= N
    assert abs(tot.imag) < 1e-8
    return tot.real


def xi_circle(h, nm):
    n = order(h)
    return sum(0.5 - c / n for c in charges(nm, h))


def backgrounds(g, Nmax=8, kmax=2):
    """Per kind, a matrix of per-twist xi over all backgrounds for <g> (holonomies in <g, -1>)."""
    H = sorted(set(powers(g, order(g))) | set(mul(M1, x) for x in powers(g, order(g))))
    out = {k: [] for k in ('pure', 'S1xS4', 'S1xS2xS2', 'L3xS2')}
    for h in H:
        for N in range(2, Nmax + 1):
            units = [x for x in range(1, N) if gcd(x, N) == 1]
            for a in itertools.combinations_with_replacement(units, 3):
                v = [xi_lens(N, a, h, nm) for nm in NAMES]
                if v[0] is not None:
                    out['pure'].append(v)
            for a in itertools.combinations_with_replacement(units, 2):
                for kk in itertools.product(range(-kmax, kmax + 1), repeat=2):
                    v = [xi_bundle(N, kk, a, h, nm) for nm in NAMES]
                    if v[0] is not None:
                        out['pure'].append(v)
                v = [xi_lens(N, a, h, nm) for nm in NAMES]
                if v[0] is not None:
                    out['L3xS2'].append(v)
        vc = [xi_circle(h, nm) for nm in NAMES]
        out['pure'].append([2 * x for x in vc])     # S^1 x K3: the Dirac index of K3 is 2
        out['S1xS4'].append(vc)
        out['S1xS2xS2'].append(vc)
    return {k: np.array(v) for k, v in out.items()}


# Standard Model fields: (colour dimension, isospin dimension, 6Y); None is a gauge singlet
FIELDS = dict(Q=(3, 2, 1), uc=(3, 1, -4), dc=(3, 1, 2), L=(1, 2, -3), ec=(1, 1, 6), nc=(1, 1, 0))


def weights(content):
    """content: list of (twist, field or None). Per kind of background, the integer weight of each twist."""
    W = {k: np.zeros(5) for k in ('pure', 'SU3', 'SU2', 'S1xS2xS2', 'L3xS2')}
    for nm, f in content:
        d3, d2, q = FIELDS[f] if f else (1, 1, 0)
        i = NAMES.index(nm)
        W['pure'][i] += d3 * d2
        W['SU3'][i] += d2 if d3 == 3 else 0
        W['SU2'][i] += d3 if d2 == 2 else 0
        W['S1xS2xS2'][i] += q * q * d3 * d2
        W['L3xS2'][i] += q * d3 * d2
    return W


PAIRS = [('pure', 'pure'), ('SU3', 'S1xS4'), ('SU2', 'S1xS4'), ('S1xS2xS2', 'S1xS2xS2'), ('L3xS2', 'L3xS2')]


def failures(content, BG):
    """Per class and kind of background where some xi is nonzero, the order of the values seen in Q/Z."""
    W = weights(content)
    out = {}
    for cl, bg in BG.items():
        for wk, bk in PAIRS:
            o = lcm(*[Fraction(frac(x)).limit_denominator(1000).denominator for x in bg[bk] @ W[wk]])
            if o > 1:
                out[(cl, wk)] = o
    return out


if __name__ == '__main__':
    print("S4' = SL(2, Z/4): 48 elements, 8 classes of cyclic subgroups. Charges of each twist, as c in "
          "exp(2 pi i c/n):")
    HD = {}
    for cl, g in GENS.items():
        n, twisted, d = hsieh_data(g)
        HD[cl] = (n, twisted, d)
        size = len(conj_class(frozenset(powers(g, n)[:-1])))
        kind = f"Spin x_Z2 Z{n}" if twisted else f"Spin x Z{n}"
        print(f"  <{cl}>: order {n}, {size} conjugate(s), {kind}; "
              + "; ".join(f"{nm} {charges(nm, g)}" for nm in NAMES))
    print("  NPP's names: " + ", ".join(f"{nm} = {NPP[nm]}" for nm in NAMES))
    a = {nm: sum(1 if c == 1 else -1 for c in charges(nm, S)) for nm in NAMES}
    dT = {nm: charges(nm, T).count(1) - charges(nm, T).count(3) for nm in NAMES}
    print("  counts a on <S> (eigenvalue i minus -i) and d_T on <T> (charge 1 minus charge 3): "
          + ", ".join(f"{nm} ({a[nm]:+d}, {dT[nm]:+d})" for nm in NAMES))
    assert a == {'chi': 1, 'chi.sgn': -1, 'chi.2': 0, 'T': 1, 'T*': -1}
    assert dT == {'chi': 1, 'chi.sgn': -1, 'chi.2': 0, 'T': -1, 'T*': 1}

    print("Two methods, pure anomaly: Hsieh's closed forms against eta invariants, every content of at most 8 twists:")
    BG = {cl: backgrounds(g) for cl, g in GENS.items()}
    multisets = [c for t in range(1, 9) for c in itertools.combinations_with_replacement(NAMES, t)]
    for cl, g in GENS.items():
        n, twisted, d = HD[cl]
        agree = 0
        for combo in multisets:
            cnt = np.array([combo.count(nm) for nm in NAMES])
            ds1 = sum(cnt[i] * d[nm][0] for i, nm in enumerate(NAMES))
            ds3 = sum(cnt[i] * d[nm][1] for i, nm in enumerate(NAMES))
            hp = hsieh_pass(n, twisted, ds1, ds3)
            # the closed form does not depend on the representatives of the charges: shift every charge by -n
            sh1 = ds1 - n * cnt @ [len(charges(nm, g)) for nm in NAMES]
            sh3 = sum(cnt[i] * sum((c - n) ** 3 for c in charges(nm, g)) for i, nm in enumerate(NAMES))
            assert hsieh_pass(n, twisted, sh1, sh3) == hp
            ep = all(frac(x) == 0 for x in BG[cl]['pure'] @ cnt)
            assert hp == ep, (cl, combo)
            agree += 1
        seen = sorted({fr(x) for x in BG[cl]['pure'].flatten()}, key=lambda s: Fraction(s))
        print(f"  <{cl}>: {len(BG[cl]['pure'])} backgrounds, agree on all {agree}; values per twist: {seen}")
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
    for rho in ('T', 'T*'):
        rs = DUAL[rho]
        base = [(rho, 'Q'), (rho, 'L'), (rs, 'uc'), (rs, 'dc'), (rs, 'ec')]
        sigma = 'chi.sgn' if rho == 'T' else 'chi'       # the singlet with a = -a(rho)
        show = lambda f: ", ".join(f"<{cl}> {wk} of order {v}" for (cl, wk), v in sorted(f.items())) or 'none'
        f0 = failures(base, BG)
        print(f"  rho = {rho}: without X, anomalies: {show(f0)}")
        assert f0 == {('S', 'pure'): 16, ('T', 'pure'): 4}
        f1 = failures(base + [(sigma, None)], BG)
        print(f"    X = {sigma} (one singlet, cancels <S>): {show(f1)}")
        assert f1 == {('T', 'pure'): 2}
        print(f"    its <T> charges {sorted(charges(rho, T) + charges(sigma, T))} on rho + sigma")
        f2 = failures(base + [(DUAL[sigma], None)], BG)
        print(f"    X = {DUAL[sigma]} (the other singlet): {show(f2)}")
        assert f2.get(('S', 'pure')) == 8
        passing, total = {}, 0
        for t in range(1, 7):
            for combo in itertools.combinations_with_replacement(NAMES, t):
                dim = sum(DIM[nm] for nm in combo)
                if dim > 6:
                    continue
                total += 1
                if not failures(base + [(nm, None) for nm in combo], BG):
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
        content = list(zip(choice, kinds))
        f = failures(content, BG)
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
