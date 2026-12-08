# Gell-Mann's count (1983), as stated by Meissner and Nicolai (Phys. Rev. D 91 (2015), arXiv:1412.1715, eqs. 4-10):
# the 56 spin-1/2 fermions of N = 8 supergravity, less 8 Goldstinos, against three generations of quarks and leptons.
# The eight gravitinos are (3, a) + (3bar, -a) + (1, b) + (1, -b) under SU(3) x U(1), a = 1/6, b = 1/2, and the fermions
# are their third exterior power. On the Standard Model side SU(3) is the diagonal of colour and family, the U(1) is
# electric charge, and each charge is shifted by -+1/6 (the "spurion"). This script checks the match weight by weight.
# It is a count of SU(3) x U(1) labels only: there is no weak SU(2) here and nothing is chiral.   python3 n8.py
from fractions import Fraction as Fr
from itertools import combinations
from collections import Counter

W = [(1, 0), (-1, 1), (0, -1)]                                  # weights of the 3 of SU(3), Dynkin labels
neg = lambda w: (-w[0], -w[1]); add = lambda *ws: (sum(w[0] for w in ws), sum(w[1] for w in ws))
a, b, q = Fr(1, 6), Fr(1, 2), Fr(1, 6)
grav = [(w, a) for w in W] + [(neg(w), -a) for w in W] + [((0, 0), b), ((0, 0), -b)]
ferm = Counter((add(*[x[0] for x in t]), sum(x[1] for x in t)) for t in combinations(grav, 3))
gold = Counter([(w, a) for w in W] + [(neg(w), -a) for w in W] + [((0, 0), 3 * a), ((0, 0), -3 * a)])
left = ferm - gold
print("N = 8: fermions", sum(ferm.values()), " Goldstinos", sum(gold.values()), " left", sum(left.values()))

sm = Counter()
for wc in W:
    for wf in W:
        sm[(add(wc, neg(wf)), Fr(2, 3) - q)] += 1               # (u, c, t)_L: colour 3 x family 3bar, charge 2/3
        sm[(add(wc, wf), Fr(-1, 3) + q)] += 1                   # (d, s, b)_L: colour 3 x family 3, charge -1/3
for wf in W:
    sm[(neg(wf), Fr(0) - q)] += 1                               # neutrinos: family 3bar, charge 0
    sm[(wf, Fr(-1) + q)] += 1                                   # (e, mu, tau)_L: family 3, charge -1
sm = sm + Counter({(neg(w), -c): n for (w, c), n in sm.items()})  # and the antiparticles
print("Standard Model, three generations with antiparticles:", sum(sm.values()), "states; charges shifted by -+1/6")
print("the two multisets of (SU(3) weight, U(1) charge) agree:", sm == left)
print("U(1) charges of the 48:", dict(sorted(Counter(c for (_, c), n in left.items() for _ in range(n)).items())))
