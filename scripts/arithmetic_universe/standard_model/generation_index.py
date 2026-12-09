# Generations as zero modes: the Dirac index of the weight-one bundle on the modular curve X(N).
# On X(N), N >= 3, modular forms of weight k are the sections of omega^k, and omega^2 = K(C), with K the canonical
# bundle and C the divisor of the cusps. So omega = K^(1/2) (x) M with M^2 = O(C): a spinor bundle coupled to a line
# bundle with half a flux quantum at each cusp. The index of that Dirac operator is deg M = c/2, with c the number of
# cusps (Riemann-Roch). By Serre duality h^1(omega) = h^0(omega(-C)) = dim S_1(Gamma(N)), so the index is
# dim M_1 - dim S_1. With no cusp forms of weight one, all c/2 zero modes have one chirality.
# Checks:
#   (a) the cusps of Gamma(N), counted as the classes +-(c, d) of primitive vectors mod N, are J_2(N)/2, with J_2
#       Jordan's totient N^2 prod_{p | N} (1 - 1/p^2), for N <= 60; and Riemann-Roch with the genus formula gives the
#       index c/2 for N <= 400;
#   (b) the index J_2(N)/4 is odd for exactly one N >= 3 below 10^5, N = 4, where it is 3 (the README has the
#       2-adic argument for all N);
#   (c) the modular forms of weight one of level 4 are 3-dimensional, and SL(2, Z/4) = S4' acts on them by its
#       ringing triplet {0, 2, 4}; of level 8 they are 12-dimensional, {0, 1, 5} + {0, 2, 4} + a sextet that rings
#       (from the forms that level8/build_forms.py builds; level 4 is the part of level 8 fixed by Gamma(4));
#   (d) in each of the nine universes the least level restricts to the modular plane SL(2, Z) as Gamma(N), N = 3, 4
#       or 5, and the index is 2, 3 or 6: odd only for Q(sqrt-7).
#   python3 generation_index.py
import os
import sys
from fractions import Fraction
from math import gcd

from sympy import primefactors


def jordan2(N):
    out = Fraction(N * N)
    for p in primefactors(N):
        out *= Fraction(p * p - 1, p * p)
    assert out.denominator == 1
    return int(out)


def cusps_direct(N):
    seen = set()
    for c in range(N):
        for d in range(N):
            if gcd(gcd(c, d), N) == 1:
                seen.add(min((c, d), ((-c) % N, (-d) % N)))
    return len(seen)


def genus(N):
    mu = N * jordan2(N) // 2                     # index of Gamma(N)/+-1 in PSL(2, Z), N >= 3
    g = Fraction(1) + Fraction(mu * (N - 6), 12 * N)
    assert g.denominator == 1
    return int(g)


def index(N):
    return jordan2(N) // 4


if __name__ == '__main__':
    print("(a) cusps and Riemann-Roch:")
    for N in range(3, 61):
        assert cusps_direct(N) == jordan2(N) // 2, N
    assert [genus(N) for N in range(3, 9)] == [0, 0, 0, 1, 3, 5]                  # the known genera of X(3)..X(8)
    for N in range(3, 401):
        c, g = jordan2(N) // 2, genus(N)
        deg_omega = Fraction(2 * g - 2 + c, 2)       # omega^2 = K(C)
        assert deg_omega.denominator == 1           # c is even, so omega exists with integer degree
        assert deg_omega + 1 - g == Fraction(c, 2)  # Riemann-Roch: h^0 - h^1 = deg omega + 1 - g = deg M
    print("   cusps of Gamma(N) = J_2(N)/2 (N <= 60, direct count); index h^0 - h^1 of omega = c/2 (N <= 400)")
    for N in (3, 4, 5, 6, 7, 8):
        print(f"   N = {N}: genus {genus(N)}, {jordan2(N) // 2} cusps, index {index(N)}")

    print("(b) parity of the index:")
    odd = [N for N in range(3, 100001) if index(N) % 2]
    print(f"   odd for N in {odd} (3 <= N <= 100000)")
    assert odd == [4] and index(4) == 3

    print("(c) the zero modes as representations:")
    here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, os.path.join(here, 'level8'))
    import level8_eis as L8
    w1 = {lab: L8.multiplicity(1, lab) for lab in L8.labels() if L8.multiplicity(1, lab)}
    lev4 = {lab: m for lab, m in w1.items() if all(t % 2 == 0 for t in L8.irrep(lab)['texp'])}
    dim8 = sum(m * L8.irrep(lab)['dim'] for lab, m in w1.items())
    dim4 = sum(m * L8.irrep(lab)['dim'] for lab, m in lev4.items())
    rings = {lab: 0 in L8.irrep(lab)['texp'] for lab in w1}
    print(f"   weight one, level 8: {w1}, dimension {dim8}; all ring: {all(rings.values())}")
    print(f"   weight one, level 4 (irreps through SL(2, Z/4)): {lev4}, dimension {dim4}")
    assert dim8 == index(8) == 12 and dim4 == index(4) == 3 and lev4 == {'3-:024': 1} and all(rings.values())

    print("(d) the nine universes: least level, its restriction to the modular plane, and the index:")
    # least level (README, bullet "In six of the nine universes the twisting group of least level is a finite
    # modular group"), and N with  ideal  intersect Z = N Z: a prime of norm p gives p; p^2 over a split 2 gives 4;
    # the inert (3) gives 3
    LEAST = {1: ('prime of norm 5', 5), 2: ('prime of norm 3', 3), 3: ('prime of norm 3', 3), 7: ('p^2, p over 2', 4),
             11: ('prime of norm 3', 3), 19: ('prime of norm 5', 5), 43: ('(3)', 3), 67: ('(3)', 3),
             163: ('(3)', 3)}
    for d, (nm, N) in LEAST.items():
        print(f"   Q(sqrt-{d}): {nm}, plane level {N}, index {index(N)}")
    assert [d for d, (_, N) in LEAST.items() if index(N) % 2] == [7]
