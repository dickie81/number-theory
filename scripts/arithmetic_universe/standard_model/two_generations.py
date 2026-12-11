# Two generations never ring in the ninth universe. One generation never rings in any universe (Lean:
# LevelOneTwist.twist_one_T_ne_one), and over Q(sqrt -7) no twist of dimension 2 with rho(T) of finite order does
# either, congruence or not (Lean: LevelOneTwist.twist_two_T_seven_int), while S4''s triplets do
# (LevelOneTwist.tripletSeven_translation; both on the branch hypercharge-fermat), so three is the least number of
# generations of a kind that can reach the cusp (LevelOneTwist.least_ringing_seven). The proof, and what is checked:
#   1. The relation. With w^2 = w - m and U = [[1, w], [0, 1]], W = S T U^-1 S U = [[-1, -w], [1 - w, m - 1]] has
#      determinant 1 and trace m - 2. For Q(sqrt -7), m = 2, so W^2 = -1 (seven_relation), and the determinant of a
#      twist rho of dimension 2 gives (det rho(T))^2 = 1 (det_twist_two_T_sq). For Q(sqrt -3) and Q(sqrt -11),
#      m = 1 and 3, W has order 3 and 6, and for m >= 5 infinite order: the relation is the ninth universe's own.
#      (For Q(sqrt -2), with U = [[1, sqrt -2], [0, 1]], the relation is (S U^-1 S U)^2 = -1, without T.)
#   2. The matrices (fixed_eq_zero_of_det_sq). If rho(S) and rho(T) commute, (ST)^3 = S^2 gives rho(S) rho(T)^3 = 1,
#      so a vector fixed by rho(T) is fixed by rho(S), against rho(S)^2 = -1. Otherwise neither rho(S) nor rho(ST) is
#      scalar, so rho(S) has eigenvalues i and -i and rho(ST) two different cube roots of -1, and det rho(T) =
#      det rho(ST) is a cube root of 1; by 1 it is 1, a vector fixed by rho(T) then makes rho(T) unipotent, and of
#      finite order rho(T) is 1, so rho(S) = rho(ST), whose eigenvalues differ.
#   3. Checks. (det rho(T))^2 = 1 on every irreducible twist of dimension 2 of SL(2, Z/2^k), k <= 4, which are twists
#      of SL(2, O) through a prime over 2. SL(2, Z/N) is a quotient of SL(2, Z), and of SL(2, O) through a ring map
#      O -> Z/N when there is one, never with 3 | N in Q(sqrt -7), where 3 is inert: among its doublets, one with a
#      T-fixed vector occurs exactly when 3 | N, always with det rho(T) a primitive cube root of 1, as step 2 without
#      the relation says. So without the relation such a congruence doublet has det rho of order divisible by 3, and
#      SL(2, O/p^e) has a character of order 3 only when O/p has 3 elements (for 2 elements the kernel of reduction
#      is a 2-group and SL(2, F_2) = S_3; for more than 3, SL(2, O/p^e) is perfect): its level needs a prime of
#      norm 3, which Q(sqrt -2) and Q(sqrt -11) have, split, and Q(sqrt -3), ramified, though there the cusp
#      group's unit diag(u, 1/u), u = e^(2 pi i/3), acts by u on spinors, so a T-fixed vector is not enough.
#   4. So in Q(sqrt -7) the least dimension of a ringing twist of finite image is 3, and in the other eight universes
#      every twist has even dimension (Lean: LevelOneTwist.even_twist_eight): Q(sqrt -7) is the one universe in which
#      the least number of generations that can ring is three.
#   python3 two_generations.py   (about 2 s; numpy, and ringing_twists.py beside it)
from fractions import Fraction as Fr
import numpy as np

from ringing_twists import burnside, sl2, zmod, ring_twists


def relation():
    """W = S T U^-1 S U in Z[w], w^2 = p + q w: its trace, determinant and order"""
    print("1. the relation W = S T U^-1 S U, U = [[1, w], [0, 1]], over the integers of Q(sqrt-d)")

    def run(d, p, q, with_t):
        mul = lambda x, y: (x[0] * y[0] + p * x[1] * y[1], x[0] * y[1] + x[1] * y[0] + q * x[1] * y[1])
        add = lambda x, y: (x[0] + y[0], x[1] + y[1])
        mm = lambda A, B: [[add(mul(A[i][0], B[0][j]), mul(A[i][1], B[1][j])) for j in range(2)] for i in range(2)]
        c = lambda n: (n, 0)
        S, T = [[c(0), c(-1)], [c(1), c(0)]], [[c(1), c(1)], [c(0), c(1)]]
        U, Ui = [[c(1), (0, 1)], [c(0), c(1)]], [[c(1), (0, -1)], [c(0), c(1)]]
        W = S
        for X in ([T] if with_t else []) + [Ui, S, U]:
            W = mm(W, X)
        tr = add(W[0][0], W[1][1])
        det = add(mul(W[0][0], W[1][1]), mul(c(-1), mul(W[0][1], W[1][0])))
        assert det == (1, 0) and tr[1] == 0
        order, P = None, W
        for k in range(1, 13):
            if P in ([[c(1), c(0)], [c(0), c(1)]], [[c(-1), c(0)], [c(0), c(-1)]]):
                order = 2 * k if P[0][0] == c(-1) else k
                break
            P = mm(P, W)
        word = "S T U^-1 S U" if with_t else "S U^-1 S U"
        print(f"   Q(sqrt-{d}): W = {word} has trace {tr[0]}, determinant 1, order {order or 'infinite'}")
        return tr[0], order

    for d in (3, 7, 11, 19, 43, 67, 163):
        m = (d + 1) // 4
        tr, order = run(d, -m, 1, True)
        assert tr == m - 2 and (order == 4) == (d == 7)    # W^2 = -1, of order 4, only for d = 7
    assert run(2, -2, 0, False) == (0, 4)                 # Q(sqrt -2): (S U^-1 S U)^2 = -1, without T


def doublets_of_sl2(N):
    """the irreducible twists of dimension 2 of SL(2, Z/N), with the eigenvalues of rho(T) as fractions of a turn"""
    E, mul, inv = sl2(*zmod(N))
    where, chars = burnside(E, mul, inv)
    I, M1, T = (1, 0, 0, 1), (N - 1, 0, 0, N - 1), (1, 1, 0, 1)
    Tk = [I]
    while mul(Tk[-1], T) != I:
        Tk.append(mul(Tk[-1], T))
    m = len(Tk)
    out = []
    for ch in chars:
        if round(ch[where[I]].real) != 2 or N == 2 or ch[where[M1]].real > -1.5:
            continue
        vals = np.array([ch[where[g]] for g in Tk])
        # multiplicity of the eigenvalue e^{2 pi i k / m} of rho(T), by a discrete Fourier transform
        mult = [round((np.sum(vals * np.exp(-2j * np.pi * k * np.arange(m) / m)) / m).real) for k in range(m)]
        out.append([Fr(k, m) for k in range(m) for _ in range(mult[k])])
    return out


def kind(d, p):
    D = -d if d % 4 == 3 else -4 * d
    if D % p == 0:
        return "ramified"
    return "split" if pow(D % p, (p - 1) // 2, p) == 1 else "inert"


def main():
    relation()
    print("2. (det rho(T))^2 = 1 on the doublets of SL(2, Z/2^k), twists of SL(2, O) through a prime over 2")
    for N in (4, 8, 16):
        dets = [sum(e) % 1 for e in doublets_of_sl2(N)]
        assert dets and all((2 * x) % 1 == 0 for x in dets), (N, dets)
        print(f"   N = {N:2d}: {len(dets)} doublets, det rho(T) = {sorted(set(map(str, dets)))} of a turn")
    print("3. doublets of SL(2, Z/N) with a T-fixed vector, and det rho(T) there")
    for N in range(2, 17):
        ds = doublets_of_sl2(N)
        fixed = [sum(e) % 1 for e in ds if Fr(0) in e]
        assert all(x.denominator == 3 for x in fixed), (N, fixed)
        assert bool(fixed) == (N % 3 == 0), (N, fixed)
        print(f"   N = {N:2d}: {len(ds)} doublets, {len(fixed)} with a T-fixed vector" +
              (f", det rho(T) = {sorted(set(map(str, fixed)))} of a turn" if fixed else ""))
    norm3 = [d for d in (1, 2, 3, 7, 11, 19, 43, 67, 163) if kind(d, 3) != "inert"]
    assert norm3 == [2, 3, 11]
    print("   a prime of norm 3: Q(sqrt-2) and Q(sqrt-11) (3 split), Q(sqrt-3) (3 ramified, but there the units")
    print("   act on spinors, so a T-fixed vector is not enough)")
    print("4. the twists of Q(sqrt-7) at the least level, as (dimension, n+, n-) (ringing_twists.py)")
    n, tw = ring_twists(7)
    ringing = sorted(dim for dim, a, b in tw if a + b > 0)
    assert min(ringing) == 3
    print(f"   {tw}: ringing dimensions {ringing}")
    print("   no twist of dimension 1, or of dimension 2 with rho(T) of finite order, rings at any level, and S4''s")
    print("   triplets do (Lean): the least is 3")


if __name__ == "__main__":
    main()
