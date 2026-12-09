# The quaternionic universes: binary Hermitian forms over a maximal order of a definite quaternion algebra.
# The rank-6 analogue of hermitian_currents.py, where ℚ(√−7)'s lattice selects su(3) + su(2) alone.
# For the algebra B_p ramified at {p, oo} and a maximal order O, the forms [[a, b], [conj b, c]] with a, c in Z and
# b in O, with -2 det, form L_p = U + (O, Tr(x conj y)): even, signature (5, 1), determinant -p^2. PSL(2, O) acts on H^5.
# The class-number-one algebras are p = 2, 3, 5, 7, 13 (Pizer's bases, checked below).
# The reading is the one of hermitian_currents.py. The gauge algebra at a primitive timelike n is the root system (norm 2)
# orthogonal to n. It is full when its rank is 5, so that with the u(1) along n it has the rank of the lattice.
#   1. The orders. For each p the basis is closed under multiplication and contains 1. The trace form has determinant
#      p^2, so the order is maximal. The units number 24, 12, 6, 4, 2, as the mass formula (p - 1)/24 requires.
#   2. The full algebras (a scan, not a proof). The scan covers small vectors and p times small dual vectors.
#        p = 2:  A1 + D4, D5, A2 + 3A1;   p = 3:  A1 + 2A2, A5, A2 + A3;
#        p = 5:  A4 + A1 only, all at |n.n| = 10;   p = 7, 13: none.
#      So B_5 has one full current algebra, su(5) + su(2). ℚ(√−7)'s lattice likewise has one, su(3) + su(2).
#   3. The join. B_p contains ℚ(√−7) exactly when p does not split in it: p = 3, 5, 7, 13, not 2. The order O_p then
#      contains an omega with omega^2 - omega + 2 = 0. Its span with 1 has trace form [[2, 1], [1, 4]], so
#      L_7 = U + (Z[omega], Tr) is a sublattice of L_p, and H^3 sits inside H^5.
#   4. In B_5 the Standard Model of ℚ(√−7) sits in su(5). K7 = (7, 7, -5 + 3 omega) is ℚ(√−7)'s Standard Model point.
#      Its roots in L_5 are still A2 + A1, the same eight as in L_7. Of the su(5) + su(2) points, six contain those
#      eight roots: in two, all eight lie in su(5); in four, su(3) lies in su(5) and the su(2) is the extra one.
#      At each of the first two,
#          K7 = 3 n + 6Y + 3 alpha,
#      with alpha a root of the extra su(2). 6Y lies in su(5), is orthogonal to su(3) + su(2) and has norm 30. Its
#      products with the 20 roots of su(5) are 0 on the 8 of su(3) + su(2) and +-5 on the other 12. So 6Y is
#      Georgi and Glashow's hypercharge, 6 (1/3, 1/3, 1/3, -1/2, -1/2) = (2, 2, 2, -3, -3). In lattice terms, the
#      Standard Model point of ℚ(√−7) is the su(5) point moved along su(5)'s hypercharge and the extra su(2)'s root:
#      Georgi and Glashow's breaking by an adjoint along Y.
#   5. The weak angle at the su(5) point. With T3 = beta/2 (beta an su(2) root) and Y = (6Y)/6, the levels are
#      |T3|^2 = 1/2 and |Y|^2 = 5/6. So k_Y = 5/3 and sin^2 theta_W = 3/8, the value that hermitian_currents.py
#      (section 9) runs to 0.2309 with the particles of the MSSM.
# What it is: an exact embedding and a scan. Not proved: that the scan's lists are complete. Not explained: what
# the extra su(2) and u(1) are.
#   python3 quaternion_currents.py      (about a minute)
import itertools
import math
from fractions import Fraction as F
from functools import reduce
from math import gcd

import numpy as np

# ---- quaternion algebras (-al, -be): i^2 = -al, j^2 = -be, k = ij


def qmul(x, y, al, be):
    a0, a1, a2, a3 = x
    b0, b1, b2, b3 = y
    return (a0 * b0 - al * a1 * b1 - be * a2 * b2 - al * be * a3 * b3,
            a0 * b1 + a1 * b0 + be * (a2 * b3 - a3 * b2),
            a0 * b2 + a2 * b0 - al * (a1 * b3 - a3 * b1),
            a0 * b3 + a3 * b0 + a1 * b2 - a2 * b1)


def conj(x):
    return (x[0], -x[1], -x[2], -x[3])


def trd(x):
    return 2 * x[0]


def nrd(x, al, be):
    return x[0] ** 2 + al * x[1] ** 2 + be * x[2] ** 2 + al * be * x[3] ** 2


H = F(1, 2)
PIZER = {   # (al, be), a Z-basis of a maximal order (Pizer, J. Algebra 64 (1980), Prop. 5.2)
    2: ((1, 1), [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (H, H, H, H)]),
    3: ((1, 3), [(1, 0, 0, 0), (0, 1, 0, 0), (H, 0, H, 0), (0, H, 0, H)]),
    5: ((2, 5), [(H, 0, H, H), (0, F(1, 4), H, F(1, 4)), (0, 0, 1, 0), (0, 0, 0, 1)]),
    7: ((1, 7), [(1, 0, 0, 0), (0, 1, 0, 0), (H, 0, H, 0), (0, H, 0, H)]),
    13: ((2, 13), [(H, 0, H, H), (0, F(1, 4), H, F(1, 4)), (0, 0, 1, 0), (0, 0, 0, 1)]),
}


def coords(x, B):
    """Coordinates of x in the basis B, exactly (Fractions), by Cramer's rule via sympy-free elimination."""
    M = [[F(b[k]) for b in B] + [F(x[k])] for k in range(4)]
    for c in range(4):
        r = next(i for i in range(c, 4) if M[i][c] != 0)
        M[c], M[r] = M[r], M[c]
        M[c] = [v / M[c][c] for v in M[c]]
        for i in range(4):
            if i != c and M[i][c] != 0:
                M[i] = [a - M[i][c] * b for a, b in zip(M[i], M[c])]
    return [M[k][4] for k in range(4)]


def order(p):
    (al, be), B = PIZER[p]
    assert all(v.denominator == 1 for v in coords((1, 0, 0, 0), B))
    assert all(v.denominator == 1 for x in B for y in B for v in coords(qmul(x, y, al, be), B))
    T = np.array([[int(trd(qmul(x, conj(y), al, be))) for y in B] for x in B], dtype=np.int64)
    assert round(np.linalg.det(T.astype(float))) == p * p
    units = sum(1 for c in itertools.product(range(-3, 4), repeat=4) if np.array(c) @ T @ np.array(c) == 2)
    assert units * (p - 1) == 24                  # Eichler's mass formula with class number one: |O^x| = 24/(p - 1)
    one = np.array([int(v) for v in coords((1, 0, 0, 0), B)])
    return (al, be), B, T, one, units


def lattice(T):
    G = np.zeros((6, 6), dtype=np.int64)
    G[0, 1] = G[1, 0] = -1
    G[2:, 2:] = T
    return G


# ---- roots orthogonal to n


def kernel1(row):
    vals = [int(x) for x in row]
    vecs = [np.eye(len(vals), dtype=np.int64)[i] for i in range(len(vals))]
    while sum(1 for x in vals if x) > 1:
        idx = [i for i in range(len(vals)) if vals[i]]
        i = min(idx, key=lambda j: abs(vals[j]))
        for j in idx:
            if j != i:
                q = vals[j] // vals[i]
                vals[j] -= q * vals[i]
                vecs[j] = vecs[j] - q * vecs[i]
    return [vecs[i] for i in range(len(vals)) if vals[i] == 0]


def lll(B, G, delta=0.75):
    B = [np.array(b, dtype=np.int64) for b in B]
    k = 1
    while k < len(B):
        for j in range(k - 1, -1, -1):
            Gm = np.array([[int(u @ G @ v) for v in B] for u in B], dtype=float)
            L = np.linalg.cholesky(Gm)
            q = round(L[k, j] / L[j, j])
            if q:
                B[k] = B[k] - q * B[j]
        Gm = np.array([[int(u @ G @ v) for v in B] for u in B], dtype=float)
        L = np.linalg.cholesky(Gm)
        if L[k, k] ** 2 >= (delta - (L[k, k - 1] / L[k - 1, k - 1]) ** 2) * L[k - 1, k - 1] ** 2:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            k = max(k - 1, 1)
    return B


def roots_perp(G, n):
    Kb = np.array(lll(kernel1(np.array(n) @ G), G), dtype=np.int64)
    Gk = Kb @ G @ Kb.T
    Gi = np.linalg.inv(Gk.astype(float))
    bd = [int(math.sqrt(2 * Gi[i, i]) + 1e-9) for i in range(len(Kb))]
    return [np.array(c) @ Kb for c in itertools.product(*[range(-b, b + 1) for b in bd])
            if np.array(c) @ Gk @ np.array(c) == 2]


NAMES = {(1, 2): 'A1', (2, 6): 'A2', (3, 12): 'A3', (4, 20): 'A4', (5, 30): 'A5', (4, 24): 'D4', (5, 40): 'D5'}


def components(G, R):
    m = len(R)
    adj = [[j for j in range(m) if j != i and int(R[i] @ G @ R[j]) != 0] for i in range(m)]
    seen, out = set(), []
    for i in range(m):
        if i in seen:
            continue
        st, c = [i], []
        seen.add(i)
        while st:
            x = st.pop()
            c.append(x)
            for y in adj[x]:
                if y not in seen:
                    seen.add(y)
                    st.append(y)
        out.append([R[k] for k in c])
    return out


def rtype(G, R):
    if not R:
        return '', 0
    names = sorted(NAMES[(np.linalg.matrix_rank(np.array(c, dtype=float)), len(c))] for c in components(G, R))
    return ' + '.join(names), np.linalg.matrix_rank(np.array(R, dtype=float))


def candidates(p, T, Z=2):
    """Small primitive timelike vectors, and p times small dual vectors."""
    pTi = np.rint(p * np.linalg.inv(T.astype(float))).astype(np.int64)
    assert np.array_equal(pTi @ T, p * np.eye(4, dtype=np.int64))
    out = [np.concatenate([[p * a, p * c], pTi @ np.array(z)]) for a, c in itertools.product(range(1, 4), repeat=2)
           for z in itertools.product(range(-Z, Z + 1), repeat=4)]
    out += [np.concatenate([[a, c], np.array(z)]) for a, c in itertools.product(range(1, 7), repeat=2)
            for z in itertools.product(range(-1, 2), repeat=4)]
    seen = set()
    for n in out:
        n = n // reduce(gcd, [int(x) for x in n])
        key = tuple(int(x) for x in n)
        if key not in seen and int(n @ lattice(T) @ n) < 0:
            seen.add(key)
            yield n


def census(p, T):
    G = lattice(T)
    found = {}
    for n in candidates(p, T):
        t, rk = rtype(G, roots_perp(G, n))
        if rk == 5:
            found.setdefault(t, set()).add(-int(n @ G @ n))
    return found


# ---- the join with ℚ(√−7)


def omega(p, al, be, B):
    elt = lambda z: tuple(sum(zi * b[k] for zi, b in zip(z, B)) for k in range(4))  # noqa: E731
    return [np.array(z) for z in itertools.product(range(-3, 4), repeat=4)
            if trd(elt(z)) == 1 and nrd(elt(z), al, be) == 2]


def join(p):
    (al, be), B, T, one, _ = order(p)
    G = lattice(T)
    w = omega(p, al, be, B)[0]
    assert [[int(u @ T @ v) for v in (one, w)] for u in (one, w)] == [[2, 1], [1, 4]]
    emb = lambda a, c, x, y: np.concatenate([[a, c], x * one + y * w])  # noqa: E731
    K7 = emb(7, 7, -5, 3)
    SM = [emb(*r) for r in itertools.product(range(-3, 4), repeat=4)
          if int(emb(*r) @ G @ emb(*r)) == 2 and int(emb(*r) @ G @ K7) == 0]
    return G, T, K7, SM


def main():
    print("1. maximal orders (closed, det of the trace form p^2, units):")
    orders = {p: order(p) for p in PIZER}
    for p, o in orders.items():
        print(f"   p = {p}: i^2 = -{o[0][0]}, j^2 = -{o[0][1]}, {o[4]} units")
    print("2. full current algebras of L_p (scan):")
    full = {}
    for p, o in orders.items():
        full[p] = census(p, o[2])
        print(f"   p = {p}: " + ("; ".join(f"{t} (|n.n| {sorted(N)})" for t, N in sorted(full[p].items(), key=lambda x: min(x[1])))
                                 or "none"))
    assert set(full[5]) == {'A1 + A4'} and full[5]['A1 + A4'] == {10} and not full[7] and not full[13]
    assert set(full[2]) == {'A1 + D4', 'D5', 'A1 + A1 + A1 + A2'} and set(full[3]) == {'A1 + A2 + A2', 'A5', 'A2 + A3'}
    print("3. ℚ(√−7) inside B_p, which holds exactly when p does not split in ℚ(√−7):")
    for p, o in orders.items():
        ws = omega(p, o[0][0], o[0][1], o[1])
        split = True if p == 2 else (p != 7 and pow(-7 % p, (p - 1) // 2, p) == 1)
        print(f"   p = {p}: p {'splits' if split else 'does not split'}; {len(ws)} elements omega of O_p with "
              f"omega^2 = omega - 2")
        assert bool(ws) == (not split)
    print("4. B_5: the su(5) + su(2) points that contain ℚ(√−7)'s Standard Model roots")
    G, T, K7, SM = join(5)
    t, rk = rtype(G, roots_perp(G, K7))
    assert (t, rk, len(SM)) == ('A1 + A2', 3, 8) and int(K7 @ G @ K7) == -42
    print(f"   K7 = (7, 7, -5 + 3 omega), norm -42; its roots in L_5: {t}, the eight of L_7")
    smset = {tuple(int(x) for x in r) for r in SM}
    inside, beside = [], []
    for n in candidates(5, T, Z=3):
        if int(n @ G @ n) != -10 or any(int(r @ G @ n) for r in SM):
            continue
        R = roots_perp(G, n)
        if rtype(G, R)[0] != 'A1 + A4':
            continue
        A4 = next(c for c in components(G, R) if len(c) == 20)
        A1 = next(c for c in components(G, R) if len(c) == 2)
        a4set = {tuple(int(x) for x in r) for r in A4}
        (inside if smset <= a4set else beside).append((n, A4, A1))
        if not smset <= a4set:     # then su(3) lies in su(5) and the Standard Model's su(2) is the extra one
            a1set = {tuple(int(x) for x in r) for r in A1}
            for c in components(G, SM):
                assert {tuple(int(x) for x in r) for r in c} <= (a4set if len(c) == 6 else a1set)
    print(f"   {len(inside)} points with all eight in su(5), {len(beside)} with su(3) in su(5) and su(2) the extra one")
    assert (len(inside), len(beside)) == (2, 4)
    for n, A4, A1 in inside:
        c = F(int(K7 @ G @ n), int(n @ G @ n))
        v = [F(int(x)) for x in K7 - 3 * n]
        assert c == 3
        alpha = A1[0]
        ca = F(int((K7 - 3 * n) @ G @ alpha), 2)
        y6 = np.array([int(x - ca * a) for x, a in zip(v, alpha)])
        assert abs(ca) == 3 and np.array_equal(K7, 3 * n + y6 + int(ca) * alpha)
        prods = sorted(int(y6 @ G @ r) for r in A4)
        assert int(y6 @ G @ y6) == 30 and prods.count(0) == 8 and sorted(set(prods)) == [-5, 0, 5]
        assert all(int(y6 @ G @ r) == 0 for r in SM)
        print(f"   n = {n.tolist()}: K7 = 3n + 6Y {'+' if ca > 0 else '-'} 3 alpha; |6Y|^2 = 30; "
              f"6Y . (roots of su(5)) = 0 on 8, +-5 on 12")
    su2 = next(c for c in components(G, SM) if len(c) == 2)
    kY = F(30, 36) / F(int(su2[0] @ G @ su2[0]), 4)          # |Y|^2 / |T3|^2, T3 = beta/2
    print(f"5. levels at the su(5) point: |T3|^2 = 1/2, |Y|^2 = 5/6, k_Y = {kY}, sin^2 theta_W = {1 / (1 + kY)}")
    assert kY == F(5, 3) and 1 / (1 + kY) == F(3, 8)


if __name__ == '__main__':
    main()
