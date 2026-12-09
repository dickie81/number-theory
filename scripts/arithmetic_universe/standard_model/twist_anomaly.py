# The twist's Z/4 and its count. S = [[0, -1], [1, 0]] has S^2 = -1, so on a twist rho (rho(-1) = -1) the matrix
# rho(S) has eigenvalues +-i, and restricted to <S> = Z/4 the twist is a structure (Spin x Z4)/Z2 on the fermions. The
# number of eigenvalues i minus the number of eigenvalues -i is
#   a(rho) = -i tr rho(S),
# the count that the anomaly of that structure takes modulo 16 (Garcia-Etxebarria and Montero, arXiv:1808.00009).
# For each of the nine fields, at the twisting group of least level, this prints every irreducible twist as
# (dimension, a, rings?), and checks: a = 0 for every twist in the eight fields where -1 is a sum of two squares
# (Lean: LevelOneTwist.tracelessTwists_eight); a = dim mod 2 always (Lean: I_mul_trace_eq), so a is odd on every odd
# twist (trace_ne_zero_of_odd_twist). Then the Standard Model: one generation is Q, u^c, d^c, L, e^c with
# multiplicities 6, 3, 3, 2, 1 (colour x isospin), and with N_g = 3 generations in triplets of S4' the total count is
# odd for every assignment (weighted_trace_odd), while adding nu^c makes zero possible; and for the triplets, the
# symmetric square (a Majorana mass, or the flavour part of L L H H) has no invariant.
# Last, the mixed anomalies of <S> with the gauge group, by the counting rules the literature gives for (Spin x Z4)/Z2
# (Garcia-Etxebarria and Montero eq. (4.19): eta(S^1) = +-1/4 times the instanton index; Wang, arXiv:2006.16996,
# eqs. (4.24)-(4.28); the hypercharge class with 6Y as the charge, as a reviewer evaluated Wan and Wang's Table 9):
#   SU(3): the counts over colour triplets and antitriplets, 2 a(Q) + a(u^c) + a(d^c) = 0 mod 4;
#   SU(2): the counts over doublets, 3 a(Q) + a(L) = 0 mod 4;
#   U(1):  sum of multiplicity x a x (6Y)^2 = 0 mod 4.
# They leave four of the 64 assignments with one nu^c per generation, all with Q and L in the same triplet. The Higgs,
# a boson, carries the trivial character or chi^2 (the sign of S4), and each of the four has Yukawa couplings of full
# rank to exactly one of them: with the trivial character, Q and L in one triplet and u^c, d^c, e^c, nu^c in its dual
# (Pati-Salam's pattern); with chi^2, all six kinds in one triplet (SO(10)'s).
#   python3 twist_anomaly.py
import itertools
import numpy as np
from ringing_twists import FIELDS, burnside, sl2, setup, zmod, f9, product_ring, intc


def twists(d, ring=None, w=None, units=None):
    """The irreducible twists of the least-level group (or of SL(2, ring) through w), as dicts."""
    if ring is None:
        F, R, rmul, radd, rneg, zero, one, red = setup(d)
        units = F['units']
    else:
        R, rmul, radd, rneg, zero, one = ring
        red = lambda e: radd(intc(e[0], radd, rneg, zero, one), rmul(intc(e[1], radd, rneg, zero, one), w))
    E, mul, inv = sl2(R, rmul, radd, rneg, zero, one)
    where, chars = burnside(E, mul, inv)
    I = (one, zero, zero, one)
    M1 = (rneg(one), zero, zero, rneg(one))
    S = (zero, rneg(one), one, zero)
    uinv = lambda u: next(v for v in R if rmul(u, v) == one)
    Fc = [(uc, (red(ue), x, zero, uinv(red(ue)))) for uc, ue in units for x in R]
    out = []
    for ch in chars:
        dim = int(round(ch[where[I]].real))
        if ch[where[M1]].real > -dim + 0.5:
            continue
        a = -1j * ch[where[S]]
        assert abs(a.imag) < 1e-6 and abs(a.real - round(a.real)) < 1e-6
        a = int(round(a.real))
        npl = sum(uc * ch[where[b]] for uc, b in Fc) / len(Fc)
        sym = sum((ch[where[g]] ** 2 + ch[where[mul(g, g)]]) / 2 for g in E) / len(E)
        alt = sum((ch[where[g]] ** 2 - ch[where[mul(g, g)]]) / 2 for g in E) / len(E)
        out.append(dict(dim=dim, a=a, rings=int(round(npl.real)) > 0, sym=int(round(sym.real)),
                        alt=int(round(alt.real)), ch=ch))
    return E, mul, where, out


def dual_index(tw, k, where, E):
    """Index of the twist whose character is the complex conjugate of twist k (the dual, for a finite group)."""
    target = np.conj(tw[k]['ch'])
    return next(j for j, t in enumerate(tw) if np.allclose(t['ch'], target, atol=1e-6))


if __name__ == '__main__':
    print("Least level: each irreducible twist as (dimension, a = -i tr rho(S), rings).")
    for d in (1, 2, 3, 7, 11, 19, 43, 67, 163):
        E, mul, where, tw = twists(d)
        row = [(t['dim'], t['a'], 'rings' if t['rings'] else '-') for t in tw]
        assert all((t['a'] - t['dim']) % 2 == 0 for t in tw)
        if d != 7:
            assert all(t['a'] == 0 for t in tw), d
        print(f"  Q(sqrt-{d}): {sorted(row)}")
    print("  so a = 0 for every twist in the eight fields, and a = dim mod 2 everywhere.")

    print("Q(sqrt-7) at other levels, twists of odd dimension that ring, as (dimension, a):")
    F9 = f9()
    R9, m9, a9, n9, z9, o9 = F9
    w9 = next(x for x in R9 if a9(a9(m9(x, x), n9(x)), intc(2, a9, n9, z9, o9)) == z9)
    for name, ring, w in [("p^3, Z/8", zmod(8), 6), ("(4), Z/4 x Z/4", product_ring(zmod(4), zmod(4)), (2, 3)),
                          ("(3), F_9", F9, w9)]:
        _, _, _, tw = twists(7, ring=ring, w=w, units=[(1, (1, 0)), (-1, (-1, 0))])
        assert all((t['a'] - t['dim']) % 2 == 0 for t in tw)
        odd = sorted((t['dim'], t['a']) for t in tw if t['dim'] % 2 and t['rings'])
        print(f"  {name}: {odd}")

    print("The Standard Model with three generations as triplets of S4' (Q(sqrt-7), least level):")
    E, mul, where, tw = twists(7)
    trip = [k for k, t in enumerate(tw) if t['dim'] == 3]
    assert len(trip) == 2
    T, Tp = trip
    assert dual_index(tw, T, where, E) == Tp, "the two triplets are each other's duals"
    print(f"  the two triplets have a = {tw[T]['a']} and {tw[Tp]['a']}, and each is the other's dual")
    print(f"  invariants in Sym^2 and Lambda^2 of each triplet: {[(tw[k]['sym'], tw[k]['alt']) for k in trip]}"
          " (Sym^2 = Majorana mass, or the flavour part of L L H H: none)")
    mult = dict(Q=6, uc=3, dc=3, L=2, ec=1)
    totals = set()
    for choice in itertools.product(trip, repeat=5):
        tot = sum(m * tw[k]['a'] for m, k in zip(mult.values(), choice))
        totals.add(tot)
    print(f"  all 32 assignments of the two triplets to Q, u^c, d^c, L, e^c: totals {sorted(totals)}, all odd: "
          f"{all(t % 2 for t in totals)}")
    zero_with_nu = []
    for choice in itertools.product(trip, repeat=6):
        tot = sum(m * tw[k]['a'] for m, k in zip(list(mult.values()) + [1], choice))
        if tot % 16 == 0:
            zero_with_nu.append(choice)
    print(f"  with nu^c added (multiplicity 1): {len(zero_with_nu)} of 64 assignments have total = 0 mod 16")
    # the assignment fixed by Yukawa couplings of full rank to a Higgs without twist: u^c, d^c dual to Q; e^c, nu^c dual to L
    for q, l in itertools.product(trip, repeat=2):
        qd, ld = dual_index(tw, q, where, E), dual_index(tw, l, where, E)
        a = {k: tw[k]['a'] for k in trip}
        without = 6 * a[q] + 3 * a[qd] + 3 * a[qd] + 2 * a[l] + a[ld]
        with_nu = without + a[ld]
        print(f"  Q, L in triplets with a = {a[q]}, {a[l]}; u^c, d^c, e^c, nu^c dual: total {without} without nu^c, "
              f"{with_nu} with")
    # mixed anomalies of <S> with SU(3), SU(2) and hypercharge, over all 64 assignments with one nu^c per generation
    kinds = ['Q', 'uc', 'dc', 'L', 'ec', 'nc']
    mult6 = dict(Q=6, uc=3, dc=3, L=2, ec=1, nc=1)
    colour = dict(Q=2, uc=1, dc=1, L=0, ec=0, nc=0)       # colour triplets or antitriplets per generation
    doublet = dict(Q=3, uc=0, dc=0, L=1, ec=0, nc=0)      # isospin doublets per generation
    y6 = dict(Q=1, uc=-4, dc=2, L=-3, ec=6, nc=0)         # 6Y
    a = {k: tw[k]['a'] for k in trip}
    # The Higgs is a boson, so its twisting character is trivial on -1: the trivial character or chi^2, the sign of S4
    # (-1 on S). A Yukawa coupling psi psi^c H, or psi psi^c H~ (H~ carries the conjugate character, the same one here,
    # since both are real), needs an invariant in rho_psi x rho_psic x h; its multiplicity is computed from characters.
    ones = [k for k, t in enumerate(tw) if t['dim'] == 1]
    sgn = np.asarray(tw[ones[0]]['ch']) ** 2
    assert len(ones) == 2 and np.allclose(sgn, np.asarray(tw[ones[1]]['ch']) ** 2) and np.allclose(sgn.imag, 0)
    assert min(sgn.real) < -0.5, "chi^2 is not trivial"
    higgs = dict(trivial=np.ones_like(sgn), sign=sgn)

    def invariants(k1, k2, h):
        tot = sum(np.asarray(tw[k1]['ch'])[where[g]] * np.asarray(tw[k2]['ch'])[where[g]] * h[where[g]] for g in E)
        return int(round((tot / len(E)).real))

    yukawas = (('Q', 'uc'), ('Q', 'dc'), ('L', 'ec'), ('L', 'nc'))
    passing = []
    for choice in itertools.product(trip, repeat=6):
        A = {k: a[c] for k, c in zip(kinds, choice)}
        C = dict(zip(kinds, choice))
        z16 = sum(mult6[k] * A[k] for k in kinds) % 16
        su3 = sum(colour[k] * A[k] for k in kinds) % 4
        su2 = sum(doublet[k] * A[k] for k in kinds) % 4
        hyp = sum(mult6[k] * A[k] * y6[k] ** 2 for k in kinds) % 4
        compat = [name for name, h in higgs.items() if all(invariants(C[x], C[y], h) > 0 for x, y in yukawas)]
        if compat:
            print(f"  Yukawa-compatible with a Higgs of character {compat}, a = "
                  + ", ".join(f"{k} {A[k]:+d}" for k in kinds)
                  + f": Z16 {z16}, SU(3) {su3}, SU(2) {su2}, U(1) {hyp} (mod 16, 4, 4, 4)")
        if z16 == su3 == su2 == hyp == 0:
            passing.append((A, C, compat))
    print(f"  assignments with every count zero: {len(passing)} of 64; Q and L in the same triplet in all: "
          f"{all(A['Q'] == A['L'] for A, _, _ in passing)}; Yukawa-compatible among them, by the Higgs's character: "
          + ", ".join(f"{name} {sum(1 for _, _, c in passing if name in c)}" for name in higgs))
    assert len(passing) == 4 and all(A['Q'] == A['L'] for A, _, _ in passing)
    assert all(len(c) == 1 for _, _, c in passing), "each passing assignment couples to exactly one Higgs character"
    for A, C, c in passing:
        if c == ['trivial']:      # Pati-Salam: Q and L in one triplet, u^c, d^c, e^c, nu^c in its dual
            assert C['Q'] == C['L'] and all(C[k] == dual_index(tw, C['Q'], where, E) for k in ('uc', 'dc', 'ec', 'nc'))
        else:                     # SO(10): all six kinds in one triplet
            assert c == ['sign'] and len(set(C.values())) == 1
    print("  trivial character: Q and L in one triplet, u^c, d^c, e^c and nu^c in its dual (Pati-Salam's (4,2,1) and "
          "(4b,1,2)); sign character: all six kinds in one triplet (one 16 of SO(10))")
    # with the sign character, u^c and d^c share Q's triplet and e^c L's: the charged fermions count 12 a(Q) + 3 a(L)
    for q, l in itertools.product(trip, repeat=2):
        assert invariants(q, q, higgs['sign']) > 0 and invariants(q, dual_index(tw, q, where, E), higgs['sign']) == 0
        without = 12 * tw[q]['a'] + 3 * tw[l]['a']
        print(f"  sign character, Q, L in triplets with a = {tw[q]['a']}, {tw[l]['a']}: total {without} without nu^c, "
              f"{without + tw[l]['a']} with nu^c in L's triplet")
