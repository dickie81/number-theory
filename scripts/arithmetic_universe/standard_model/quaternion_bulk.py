# Which quaternion bulk can hold the ninth universe without showing a photon anything new?
#
# The reading. quaternion_currents.py reads the binary Hermitian forms over a maximal order O_B of the definite
# quaternion algebra B_p, with -2 det, as an even lattice L_p of signature (5, 1), and finds that B_p contains
# Q(sqrt -7) for p = 3, 5, 7 and 13, so that L_7, the ninth universe's lattice, sits in L_p and its H^3 in the H^5 of
# B_p. Here: how L_7 sits there, and what a photon at the Standard Model point K7 = (7, 7, -5 + 3 omega) would see.
# At a timelike point n a lattice vector v has hypercharge Y = v.n / |n.n| (at K7, 42Y = v.K7; a quark doublet has
# 42Y = 7), and in the lattice reading its dimension is Delta = v.v/2 + (v.n)^2/|n.n|, so currents have Delta = 1.
# Exact integer and rational arithmetic; every computed claim is an assert or a printed table.
#   1. The glue. L_7 + L_7^perp has index 7 in L_p for p = 3, 5 and 13, and index 1 for p = 7: B_7's lattice is the
#      orthogonal sum L_7 + L_7^perp, with L_7^perp isometric to (Z[omega], Tr), the plane of Q(sqrt -7) itself. The
#      reason is a determinant: det L_p = -p^2 and det L_7 = -7, and an index k needs 7 det(L_7^perp) = p^2 k^2, so
#      7 divides k unless 7 divides p. With glue Z/7 the class m of a bulk vector has 42Y = -6m (mod 7), so v.K7 runs
#      over Z; over B_7 it runs over 7Z.
#   2. B_5 at K7: the light bulk states carry charges that the Standard Model does not have. The lightest after the
#      eight currents are colour triplets that are weak singlets with Q = +-1/21, at Delta = 23/21, below the quark
#      doublet's 7/6; colour singlets come with Q = +-1/7, +-2/7 and +-5/7.
#   3. B_7 at K7: every state obeys the Standard Model's Z/6 rule, 6Y = 3 (2 T3) - 2 t (mod 6) for colour triality t
#      (with a fixed convention for t), so electric charges are those of the Standard Model; the roots are A2 + A1 + A1,
#      the eight of su(3) + su(2) and the two roots +-j of the normal plane, a second su(2) under which every
#      Standard-Model state is neutral; and a state with no part in L_7 has Y = 0 and no colour or isospin. That is
#      factorisation, not invisibility: products of the two factors, from W+- times the second su(2)'s current at
#      Delta = 2 on, carry both an electric charge and a charge of the second su(2).
#   4. B_7's E8 points (n.n = -14, n.L = 7Z) nearest the H^3 lie over Standard-Model points: sinh^2 d = N(x) >= 2 by
#      a congruence mod 7, and at 2 the brane part v has v.v = -42 and v.L_7 in 7Z, so it is K7 up to isometry (Lean,
#      Herm7.unique). Over K7 itself four of them, each with roots A4 containing su(3) + su(2). This is K7's own
#      extremum read from the bulk; the README says why it selects nothing new.
import itertools
import math
import os
import sys
from fractions import Fraction as F

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import quaternion_currents as qc  # noqa: E402


def setup(p):
    (al, be), B, T, one, _ = qc.order(p)
    G = qc.lattice(T)
    w = qc.omega(p, al, be, B)[0]
    emb = lambda a, c, x, y: np.concatenate([[a, c], x * one + y * w])  # noqa: E731
    L7 = [emb(1, 0, 0, 0), emb(0, 1, 0, 0), emb(0, 0, 1, 0), emb(0, 0, 0, 1)]
    return G, L7, emb(7, 7, -5, 3)


def det(M):
    return round(np.linalg.det(np.array(M, dtype=float)))


def perp(G, rows):
    """A Z-basis of the vectors of Z^6 orthogonal to rows (saturated: the integer kernel)."""
    A = np.array([np.array(r) @ G for r in rows], dtype=np.int64)
    # integer kernel by column operations (Hermite style), as in quaternion_currents.kernel1, one row at a time
    basis = [np.eye(6, dtype=np.int64)[i] for i in range(6)]
    for row in A:
        vals = [int(row @ b) for b in basis]
        while sum(1 for x in vals if x) > 1:
            idx = [i for i in range(len(vals)) if vals[i]]
            i = min(idx, key=lambda j: abs(vals[j]))
            for j in idx:
                if j != i:
                    q = vals[j] // vals[i]
                    vals[j] -= q * vals[i]
                    basis[j] = basis[j] - q * basis[i]
        basis = [basis[i] for i in range(len(vals)) if vals[i] == 0]
    return basis


def glue(p):
    G, L7, K7 = setup(p)
    P = perp(G, L7)
    GP = [[int(u @ G @ v) for v in P] for u in P]
    d7, dp, dP = det([[int(u @ G @ v) for v in L7] for u in L7]), det(G), det(GP)
    index = math.isqrt(abs(d7 * dP // dp))
    assert index * index * abs(dp) == abs(d7 * dP)
    g = abs(int(np.gcd.reduce([int(e @ G @ K7) for e in np.eye(6, dtype=np.int64)])))
    return d7, dp, GP, dP, index, g


def light(G, n, dmax):
    """Every v with Delta(v) <= dmax at the timelike point n: the majorant v.v + 2 (v.n)^2/|n.n| <= 2 dmax."""
    N = -int(n @ G @ n)
    Gn = G @ n
    NM = N * G + 2 * np.outer(Gn, Gn)                           # N times the majorant: integral, positive definite
    M = NM.astype(float) / N
    Bred = np.array(qc.lll([np.eye(6, dtype=np.int64)[i] for i in range(6)], NM), dtype=np.int64)
    Mr = Bred @ M @ Bred.T
    Mi = np.linalg.inv(Mr)
    bd = [int(math.floor(math.sqrt(2 * dmax * Mi[i, i]) + 1e-9)) for i in range(6)]
    out = []
    for c in itertools.product(*[range(-b, b + 1) for b in bd]):
        v = np.array(c, dtype=np.int64) @ Bred
        vv, k = int(v @ G @ v), int(v @ G @ n)
        D = F(vv, 2) + F(k * k, N)
        if 0 < D <= dmax or (D == 0 and any(v)):
            out.append((D, v, k))
    return out, N


def sm_roots(G, n):
    R = qc.roots_perp(G, n)
    comps = qc.components(G, R)
    a2 = next(c for c in comps if len(c) == 6)
    a1s = [c for c in comps if len(c) == 2]
    s1 = a2[0]
    s2 = next(r for r in a2 if int(r @ G @ s1) == -1)
    return R, comps, (s1, s2), a1s


def charges(G, v, s, r, k, N):
    """Colour triality t, the isospin 2T3 of the highest weight's parity, hypercharge Y, and the electric charges of
    the weights of the isospin multiplet (Q = T3 + Y)."""
    l1, l2 = int(v @ G @ s[0]), int(v @ G @ s[1])
    t = (l1 + 2 * l2) % 3
    j2 = abs(int(v @ G @ r))                                    # 2T3 of v, as a weight
    Y = F(k, N)
    Qs = sorted({F(m, 2) + Y for m in range(-j2, j2 + 1, 2)})
    return t, j2, Y, Qs


def main():
    print("1. The glue of L_7 + L_7^perp in L_p, and the charges of bulk vectors")
    expect = {3: (7, 1), 5: (7, 1), 7: (1, 7), 13: (7, 1)}
    for p in (3, 5, 7, 13):
        d7, dp, GP, dP, index, g = glue(p)
        assert (index, g) == expect[p] and d7 == -7 and dp == -p * p
        print(f"   p = {p:2d}: det L_p = {dp}, L_7^perp Gram {GP}, det {dP}; index {index}; v.K7 runs over {g}Z")
    G7, _, _ = setup(7)
    P = perp(G7, setup(7)[1])
    GP = np.array([[int(u @ G7 @ v) for v in P] for u in P])
    assert det(GP) == 7 and sorted(np.linalg.eigvalsh(GP.astype(float)) > 0) == [True, True]
    assert min(int(np.array(c) @ GP @ np.array(c)) for c in itertools.product(range(-3, 4), repeat=2) if any(c)) == 2
    print("   B_7: L_7^perp is positive definite of det 7 and minimum 2, the trace form of Z[omega]")

    print("\n2. B_5 at K7: the light bulk spectrum (Delta <= 2), grouped by (Delta, 42Y, triality, 2T3)")
    G, _, K7 = setup(5)
    states, N = light(G, K7, F(2))
    R, comps, s, a1s = sm_roots(G, K7)
    assert len(R) == 8 and len(a1s) == 1
    r = a1s[0][0]
    table = {}
    for D, v, k in states:
        t, j2, Y, Qs = charges(G, v, s, r, k, N)
        table.setdefault((D, k, t, j2), [0, Qs])[0] += 1
    for (D, k, t, j2), (cnt, Qs) in sorted(table.items(), key=lambda x: (x[0][0], x[0][1])):
        print(f"   Delta {str(D):6s} 42Y {k:4d}  triality {t}  2T3 {j2}  #{cnt:3d}  Q in {[str(q) for q in Qs]}")
    exotic = [(D, k) for (D, k, t, j2) in table if t != 0 and j2 == 0 and abs(k) == 2]
    assert exotic and min(D for D, _ in exotic) == F(23, 21) < F(7, 6)
    qd = [D for (D, k, t, j2) in table if abs(k) == 7 and t != 0 and j2 == 1]
    assert min(qd) == F(7, 6)
    singlet_q = sorted({q for (D, k, t, j2), (cnt, Qs) in table.items() if t == 0 for q in Qs if q.denominator != 1})
    assert F(1, 7) in singlet_q
    print("   so: Q = +-1/21 colour triplets at Delta 23/21, below the quark doublet's 7/6; colour singlets with",
          "fractional Q:", [str(q) for q in singlet_q if q > 0])

    print("\n3. B_7 at K7: the roots, the Z/6 rule for every state with Delta <= 3, and the normal plane")
    G, L7, K7 = setup(7)
    R, comps, s, a1s = sm_roots(G, K7)
    assert len(R) == 10 and sorted(len(c) for c in comps) == [2, 2, 6]
    Pn = perp(G, L7)
    normal = [all(int(x @ G @ y) == 0 for x in c for y in L7) for c in a1s]
    dark = [c for c, nm in zip(a1s, normal) if nm]
    vis = [c for c, nm in zip(a1s, normal) if not nm]
    assert len(dark) == 1 and len(vis) == 1
    r = vis[0][0]
    print("   roots: A2 + A1 (in L_7) + A1 (in the normal plane): su(3) + su(2) + a second su(2)")
    states, N = light(G, K7, F(3))
    rule = set()
    for D, v, k in states:
        assert k % 7 == 0
        t, j2, Y, Qs = charges(G, v, s, r, k, N)
        rule.add(((6 * Y - 3 * j2) % 6, t))
    eps = [e for e in (1, -1) if all(int(sixy) % 6 == (-2 * e * t) % 6 for sixy, t in rule)]
    assert eps, rule
    print(f"   {len(states)} states with Delta <= 3: every one has 42Y in 7Z and 6Y = 3(2T3) - 2({eps[0]:+d}t) mod 6")
    dj = dark[0][0]
    pure = [(D, v) for D, v, k in states if all(int(v @ G @ x) == 0 for x in L7)]
    assert all(int(v @ G @ K7) == 0 for _, v in pure)
    print(f"   states with no part in L_7: {len(pure)} up to Delta 3, all with Y = 0 and no colour or isospin;",
          "every L_7 state is neutral under the second su(2):", all(int(x @ G @ dj) == 0 for x in L7))
    # what "dark" means: the space of states factorises, but products of the two factors carry both charges
    both = sorted(D for D, v, k in states if int(v @ G @ dj) != 0 and F(int(v @ G @ r), 2) + F(k, N) != 0)
    assert both and both[0] == 2
    print(f"   the lightest weights with both an electric charge and a charge of the second su(2) have Delta = "
          f"{both[0]} (W+- times that su(2)'s current); dark means that the states factorise, not that no product",
          "is charged")
    shadow(G, L7, K7, R, s, dark[0][0])


def shadow(G, L7, K7, R, s, dj):
    """B_7's E8 points (n.n = -14, n.L = 7Z) nearest the H^3. n = v + u with v in 7 L_7^dual (a, c in 7Z, b = sqrt(-7)
    beta) and u in 7 N^dual = sqrt(-7) O_7 i, so u.u = 14 N(x) and sinh^2 d(n, H^3) = u.u/|n.n| = N(x); and n.n = -14
    reads 7 a'c' - N(beta) - N(x) = 1."""
    print("\n4. B_7's E8 points nearest the H^3 lie over Standard-Model points")
    sq = {(x * x + x * y + 2 * y * y) % 7 for x in range(7) for y in range(7)}
    assert sq == {0, 1, 2, 4}                                   # N(x + y omega) = (x + 4y)^2 mod 7
    allowed = sorted({t for b in sq for t in sq if (b + t) % 7 == 6})
    assert allowed == [2, 4]
    print("   norms from Z[omega] are squares mod 7, so N(beta) + N(x) = 6 (mod 7) forces N(x) = 2 or 4 (mod 7):",
          "sinh^2 d >= 2, and at 2 the brane part v has v.v = -42 and v.L_7 in 7Z, hence is K7 (Lean Herm7.unique)")
    P = perp(G, L7)
    GP = np.array([[int(a @ G @ b) for b in P] for a in P], dtype=np.int64)
    adj = np.array([[GP[1, 1], -GP[0, 1]], [-GP[1, 0], GP[0, 0]]], dtype=np.int64)    # 7 N^dual = adj Z^2 in P
    us = [(adj @ np.array(m)) @ np.array(P) for m in itertools.product(range(-6, 7), repeat=2)]
    assert all(int(u @ G @ p) % 7 == 0 for u in us for p in P)
    assert sorted({int(u @ G @ u) for u in us})[:3] == [0, 14, 28]
    four = [u for u in us if int(u @ G @ u) == 28]
    assert len(four) == 4
    sm = [r for r in R if all(int(r @ G @ x) == 0 for x in P)]   # the eight roots of su(3) + su(2)
    assert len(sm) == 8
    for u in four:
        n = K7 + u
        assert int(n @ G @ n) == -14 and all(int(e @ G @ n) % 7 == 0 for e in np.eye(6, dtype=np.int64))
        assert F(int(u @ G @ u), 14) == 2                         # sinh^2 d(n, H^3)
        Rn = qc.roots_perp(G, n)
        assert len(Rn) == 20 and len(qc.components(G, Rn)) == 1     # A4
        assert all(any((r == x).all() for x in Rn) for r in sm) and not any((dj == x).all() for x in Rn)
    print("   over K7: exactly four u in 7 N^dual with u.u = 28; each K7 + u has n.n = -14, n.L = 7Z, sinh^2 d = 2,",
          "roots A4 containing the eight roots of su(3) + su(2) and not the second su(2)'s")
    # more brane forms with det 21 and values in 7Z: each is K7's class (Herm7.unique); here, each has K7's roots
    (al, be), B, _, one, _ = qc.order(7)
    w = qc.omega(7, al, be, B)[0]
    count = 0
    for a1, c1 in itertools.product(range(1, 4), repeat=2):
        for p, q in itertools.product(range(-12, 13), repeat=2):
            if p * p + p * q + 2 * q * q != 7 * a1 * c1 - 3:
                continue
            v = np.concatenate([[7 * a1, 7 * c1], -(p + 4 * q) * one + (2 * p + q) * w])   # b = sqrt(-7)(p + q w)
            assert int(v @ G @ v) == -42
            Rv = qc.roots_perp(G, v)
            assert len(Rv) == 10 and sorted(len(c) for c in qc.components(G, Rv)) == [2, 2, 6]
            count += 1
    assert count > 0
    print(f"   {count} brane forms v = (7a', 7c', sqrt(-7) beta) of det 21 with a', c' <= 3: each has K7's roots,",
          "A2 + A1 + the second su(2)")


if __name__ == "__main__":
    main()
