# Masses and mixing at the corners tau = i and tau = omega of the weak wall, with the weights of couplings read as spin
# (README, bullet "A twist of odd dimension is complex"): every coupling is a Lorentz scalar of weight 0, so at a corner
# it is invariant under the corner's stabiliser, <S> at tau = i and <ST> at tau = omega (README, block "The weak wall is
# the modular surface"):
#   a Majorana mass, or the Weinberg operator L L H H, of a family with twist rho:   rho(g)^T B rho(g) = B;
#   a Yukawa matrix between families with twists rho1, rho2 and a Higgs of character h:  h(g) rho1(g)^T Y rho2(g) = Y.
# Only the conjugacy class of rho(g) enters, so rho(g) = U diag(eigenvalues) U^+ with U unitary and random, and the dual
# twist has the conjugate matrix. The triplets of S4' have a = -i tr rho(S) = +1 and -1 and are each other's duals
# (twist_anomaly.py), so rho(S) has eigenspaces of dimensions 2 and 1 (Lean: LevelOneTwist.I_mul_trace_eq); and
# tr rho(ST) = 0, so rho(ST) has the eigenvalues -1, e^{i pi/3} and e^{-i pi/3} once each, since (ST)^3 = -1. The
# assignments are the four that cancel the anomalies of <S> (twist_anomaly.py): Pati and Salam's pattern with the trivial
# Higgs, and SO(10)'s with chi^2, for either triplet. Since T x chi^2 = T* (checked here from the characters), twisting
# the doublets by chi^2, which is the centre of SU(2), turns each SO(10) assignment into a Pati-Salam one with T and T*
# exchanged; and chi^2(S) = -1, so a Higgs twisted by chi^2 vanishes at tau = i, where in those two assignments no
# fermion has a mass at all, and what follows describes the couplings' coefficients, or the limit tau -> i.
#
# tau = i (checked in all four assignments, with random couplings):
#   every Yukawa matrix is block-diagonal, 2 + 1, between the eigenspaces of the two families' rho(S);
#   the Weinberg operator gives the masses (m, m, 0) (rank at most 2: Lean, LevelOneTwist.rank_le_two_of_triplet);
#   every row of |U_PMNS|^2 has equal entries on the degenerate pair, so sin^2 theta_12 = 1/2 whichever charged lepton is
#   which; the charged lepton in the lone eigenspace has the row (1/2, 1/2, 0), the 0 at the massless neutrino, in every
#   Takagi basis of the pair (not in every unitary basis of it: at exact degeneracy theta_12 is a convention, the value a
#   small splitting of the pair selects). If it is the electron, U_e3 = 0: the pattern of the lepton charge
#   L_e - L_mu - L_tau. If it is mu or tau, |U_mu3| or |U_tau3| = 0, so sin^2 theta_23 = 0 or 1;
#   in a type-I seesaw with the right-handed neutrinos of the anomaly, their own Majorana mass has rank at most 2 too, so
#   one of them stays light. The symmetry left by the Higgs's vacuum, S itself with the trivial Higgs and S combined with
#   the centre of SU(2) with chi^2, acts on the six neutral fermions with three charges +1 and three -1, a charge that
#   every mass must cancel, like a lepton number, so the six masses come in three equal pairs: the heavy pair, a pair at
#   the Dirac scale that is half active (the light nu^c with one left-handed direction), and the seesaw pair, all active.
#   The lone charged lepton lies in the seesaw pair, (1/2, 1/2), and its 0 sits at the active state of the Dirac pair: so
#   then the light spectrum is (m_s, m_s, m_D), normal-like when the Dirac pair is the heavier, which needs a Yukawa
#   coupling of order 1e-12 for m_D near the atmospheric scale. The same zeros then meet the normal-ordering data;
#   one generation of quarks does not mix with the other two: the CKM matrix is 2 + 1.
# tau = omega (checked likewise): each Yukawa matrix pairs every eigenvector of ST with the conjugate one, the Weinberg
#   operator gives (x, y, y), the charged lepton along the eigenvalue -1 does not mix at all (its row of |U_PMNS|^2 is
#   (1, 0, 0)), the other two have (0, 1/2, 1/2), and the CKM matrix is a permutation.
# Then it compares the leptons with NuFIT 6.0 (arXiv:2410.05380, Table 1, with SK atmospheric data). These are leading
# orders at the corners; corrections away from them are not computed here.
#   python3 corner_mixing.py
import mpmath as mp
import numpy as np
from ringing_twists import setup
from twist_anomaly import twists, dual_index

rng = np.random.default_rng(20261209)
TOL = 1e-9


def haar(n=3):
    z = (rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n))) / np.sqrt(2)
    q, r = np.linalg.qr(z)
    return q * (np.diag(r) / abs(np.diag(r)))


def rho_S(a, U):
    """rho(S) for a twist of dimension 3 with count a = -i tr rho(S): n = (3 + a)/2 eigenvalues i, the rest -i."""
    n = (3 + a) // 2
    return U @ np.diag([1j] * n + [-1j] * (3 - n)) @ U.conj().T


def invariant(A, C, c, symmetric=False):
    """A random solution X of c A^T X C = X (vec(A^T X C) = kron(C^T, A^T) vec X, column-major)."""
    lin = c * np.kron(C.T, A.T) - np.eye(9)
    _, s, vh = np.linalg.svd(lin)
    basis = vh[s < 1e-9].conj()
    assert len(basis) > 0
    v = sum((rng.standard_normal() + 1j * rng.standard_normal()) * b for b in basis)
    X = v.reshape(3, 3, order='F')
    if symmetric:
        X = (X + X.T) / 2
    assert np.allclose(c * A.T @ X @ C, X, atol=TOL)
    return X


def eigvecs(R, lam):
    """Orthonormal basis of the eigenspace of R for the eigenvalue lam."""
    w, v = np.linalg.eig(R)
    q, _ = np.linalg.qr(v[:, abs(w - lam) < 1e-6])
    return q


def takagi(B):
    """Takagi vectors of a complex symmetric n x n matrix B, heaviest first: B conj(u_k) = s_k u_k, so B = U diag(s) U^T.
    They come from the real symmetric [[A, C], [C, -A]], B = A + iC, whose eigenvector (x; y) for s > 0 gives u = x + iy.
    In the mass term psi^T B psi the fields rotate by conj(U)."""
    n = B.shape[0]
    A, C = B.real, B.imag
    w, v = np.linalg.eigh(np.block([[A, C], [C, -A]]))
    order = np.argsort(-w)[:n]
    U = v[:n, order] + 1j * v[n:, order]
    s = w[order]
    zero = s < 1e-13 * max(1.0, s[0])   # eigh is accurate to about 1e-16; the seesaw pair can be as small as 1e-11
    if zero.any():                      # each zero comes as (x; y) and (-y; x); take the kernel directly
        kern = np.linalg.svd(B)[2][n - int(zero.sum()):].conj()   # B v = 0; then u = conj(v) has B conj(u) = 0
        U[:, zero] = kern.conj().T
        s[zero] = 0
    for k in range(n):
        assert np.allclose(B @ U[:, k].conj(), s[k] * U[:, k], atol=1e-8 * max(1.0, s[0]))
    assert np.allclose(U.conj().T @ U, np.eye(n), atol=1e-8)
    return U, s


def takagi_mp(B, dps=40):
    """Takagi vectors as in takagi, with the eigenvectors computed to dps digits: for the seesaw, whose masses span
    many orders, the vectors of a pair +-s of [[A, C], [C, -A]] mix in double precision by about 1e-16 / 2s."""
    n = B.shape[0]
    with mp.workdps(dps):
        H = mp.matrix(2 * n, 2 * n)
        for i in range(n):
            for j in range(n):
                a, c = mp.mpf(float(B[i, j].real)), mp.mpf(float(B[i, j].imag))
                H[i, j], H[i, j + n], H[i + n, j], H[i + n, j + n] = a, c, c, -a
        w, v = mp.eigsy(H)
        idx = sorted(range(2 * n), key=lambda k: -w[k])[:n]
        s = np.array([float(w[k]) for k in idx])
        U = np.array([[complex(float(v[i, k]), float(v[i + n, k])) for k in idx] for i in range(n)])
    assert s[-1] > 0
    for k in range(n):
        assert np.allclose(B @ U[:, k].conj(), s[k] * U[:, k], atol=1e-12 * s[0])
    assert np.allclose(U.conj().T @ U, np.eye(n), atol=1e-12)
    return U, s


def left(Y):
    """Left singular vectors W of Y, heaviest first. In the mass term psi^T Y chi the left fields rotate by conj(W)."""
    W, s, _ = np.linalg.svd(Y)
    return W, s


if __name__ == '__main__':
    E, mul, where, tw = twists(7)
    F, R, rmul, radd, rneg, zero, one, red = setup(7)
    S = (zero, rneg(one), one, zero)
    trip = [k for k, t in enumerate(tw) if t['dim'] == 3]
    T0, T1 = trip
    assert dual_index(tw, T0, where, E) == T1
    ones = [k for k, t in enumerate(tw) if t['dim'] == 1]
    chi2 = np.asarray(tw[ones[0]]['ch']) ** 2
    assert abs(chi2[where[S]] + 1) < 1e-9, "chi^2 is -1 on S"
    assert np.allclose(np.asarray(tw[T0]['ch']) * chi2, np.asarray(tw[T1]['ch'])), "T x chi^2 = T*"
    print(f"S4' triplets: a = {tw[T0]['a']:+d} and {tw[T1]['a']:+d}, each the other's dual, and T x chi^2 = T*;"
          f" chi^2(S) = {chi2[where[S]].real:+.0f}, so a Higgs twisted by chi^2 vanishes at tau = i")

    U = haar()
    rhoS = {T0: rho_S(tw[T0]['a'], U)}
    rhoS[T1] = rhoS[T0].conj()           # the dual twist, in the same basis
    assert np.allclose(np.trace(rhoS[T1]), 1j * tw[T1]['a'])
    for R_ in rhoS.values():
        assert np.allclose(R_ @ R_, -np.eye(3))

    print("tau = i:")
    seesaw = []
    for name, h in (('Pati-Salam, trivial Higgs', 1), ('SO(10), Higgs chi^2', -1)):
        for T in trip:
            Td = T1 if T == T0 else T0
            if h == 1:
                kinds = dict(Q=T, L=T, uc=Td, dc=Td, ec=Td, nc=Td)
            else:
                kinds = dict(Q=T, L=T, uc=T, dc=T, ec=T, nc=T)
            r = {k: rhoS[v] for k, v in kinds.items()}
            lone_eig = 1j if tw[T]['a'] == -1 else -1j     # the eigenvalue of rho_T(S) taken once
            for trial in range(20):
                Ye = invariant(r['L'], r['ec'], h)
                Yu = invariant(r['Q'], r['uc'], h)
                Yd = invariant(r['Q'], r['dc'], h)
                Yn = invariant(r['L'], r['nc'], h)
                kappa = invariant(r['L'], r['L'], h * h, symmetric=True)
                MR = invariant(r['nc'], r['nc'], 1, symmetric=True)
                # block structure: Y pairs the eigenspaces of the left family with those of the right one
                for Y, a_, b_ in ((Ye, 'L', 'ec'), (Yu, 'Q', 'uc'), (Yd, 'Q', 'dc'), (Yn, 'L', 'nc')):
                    for la in (1j, -1j):
                        for mu in (1j, -1j):
                            blk = eigvecs(r[a_], la).T @ Y @ eigvecs(r[b_], mu)
                            if abs(h * la * mu - 1) > 1e-9:
                                assert np.allclose(blk, 0, atol=1e-8), (name, a_, b_)
                # the Weinberg operator: masses (m, m, 0)
                Un, sn = takagi(kappa)
                assert sn[2] == 0 and abs(sn[0] - sn[1]) < 1e-9 * sn[0], sn
                # the rows of |U_PMNS|^2 = |W_e^+ U_nu|^2 (both W and U are conjugates of the field rotations). The lone
                # charged lepton's column of W is the conjugate of the eigenvector of rho_L(S) taken once.
                f = eigvecs(r['L'], lone_eig)[:, 0].conj()
                We, _ = left(Ye)
                k = int(np.argmax(abs(f.conj() @ We)))
                assert abs(abs(f.conj() @ We[:, k]) - 1) < 1e-9
                P = abs(We.conj().T @ Un) ** 2
                assert np.allclose(P[k], [0.5, 0.5, 0], atol=1e-9), P[k]
                assert np.allclose(P[:, 0], P[:, 1], atol=1e-9), "equal entries on the pair in every row"
                for trial2 in range(5):                 # any other Takagi basis of the pair: O(2) times signs
                    th = rng.uniform(0, 2 * np.pi)
                    Rot = np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]]) @ np.diag(
                        rng.choice([1, -1], 2))
                    Un2 = Un.copy()
                    Un2[:, :2] = Un[:, :2] @ Rot
                    assert np.allclose(kappa, Un2 @ np.diag(sn) @ Un2.T, atol=1e-8)
                    assert np.allclose(abs(We.conj().T @ Un2) ** 2, P, atol=1e-9)
                # the CKM matrix: the lone quark direction is a mass eigenstate of both up and down quarks
                Wu, _ = left(Yu)
                Wd, _ = left(Yd)
                V = abs(Wu.conj().T @ Wd) ** 2
                g = eigvecs(r['Q'], lone_eig)[:, 0].conj()
                iu = int(np.argmax(abs(g.conj() @ Wu)))
                idd = int(np.argmax(abs(g.conj() @ Wd)))
                assert abs(V[iu, idd] - 1) < 1e-9
                assert np.allclose(np.delete(V[iu], idd), 0, atol=1e-9)
                assert np.allclose(np.delete(V[:, idd], iu), 0, atol=1e-9)
                # type-I seesaw with the nu^c: M_R has rank 2
                _, sR = takagi(MR)
                assert sR[2] == 0 and abs(sR[0] - sR[1]) < 1e-9 * sR[0]
                eps = 1e-4
                N = np.block([[np.zeros((3, 3)), eps * Yn], [eps * Yn.T, MR]])
                # the symmetry left by the vacuum: S on L and nu^c, times the centre of SU(2) on L when h = -1
                G = np.block([[h * r['L'], np.zeros((3, 3))], [np.zeros((3, 3)), r['nc']]])
                assert np.allclose(G.T @ N @ G, N, atol=1e-12)
                assert abs(np.trace(G)) < 1e-9, "three charges +1 (eigenvalue i) and three -1"
                U6, s6 = takagi_mp(N)
                assert all(abs(s6[2 * j] - s6[2 * j + 1]) < 1e-12 * s6[0] for j in range(3)), s6
                active = [float(np.sum(abs(U6[:3, 2 * j:2 * j + 2]) ** 2)) for j in range(3)]
                assert active[0] < 1e-6 and abs(active[1] - 1) < 1e-6 and abs(active[2] - 2) < 1e-6, active
                lone6 = abs(f.conj() @ U6[:3]) ** 2    # the lone charged lepton over the six neutral states
                assert np.allclose(lone6[4:], [0.5, 0.5], atol=1e-6) and lone6[:4].sum() < 1e-6, lone6
                seesaw.append((s6[2] / eps, s6[4] * sR[0] / eps ** 2))
            print(f"  {name}, Q and L in the triplet with a = {tw[T]['a']:+d}: 20 draws; Yukawas 2 + 1; Weinberg masses"
                  f" (m, m, 0); every row of |U|^2 equal on the pair, the lone charged lepton's (1/2, 1/2, 0) in every"
                  f" Takagi basis; CKM 2 + 1; seesaw: three equal pairs (heavy, Dirac, seesaw), active weights 0, 1, 2,"
                  f" the lone charged lepton (1/2, 1/2) on the seesaw pair")
    s = np.array(seesaw)
    print(f"  type-I seesaw, Dirac scale eps, 80 draws: the Dirac pair at {s[:, 0].min():.3g}..{s[:, 0].max():.3g}"
          f" times eps, the seesaw pair at {s[:, 1].min():.3g}..{s[:, 1].max():.3g} times eps^2/M")

    # the corner omega: <ST>, with (ST)^3 = -1
    print("tau = omega:")
    ST = mul(S, (one, one, zero, one))
    for T in trip:
        assert abs(np.asarray(tw[T]['ch'])[where[ST]]) < 1e-9, "tr rho(ST) = 0 on a triplet"
    assert abs(chi2[where[ST]] - 1) < 1e-9, "chi^2(ST) = 1"
    z = np.exp(1j * np.pi / 3)
    U2 = haar()
    rhoST = {T0: U2 @ np.diag([-1, z, z.conjugate()]) @ U2.conj().T}
    rhoST[T1] = rhoST[T0].conj()
    for R_ in rhoST.values():
        assert np.allclose(R_ @ R_ @ R_, -np.eye(3))
    for name, h in (('Pati-Salam, trivial Higgs', 1), ('SO(10), Higgs chi^2', -1)):
        for T in trip:
            Td = T1 if T == T0 else T0
            kinds = dict(Q=T, L=T, uc=Td, dc=Td, ec=Td) if h == 1 else dict(Q=T, L=T, uc=T, dc=T, ec=T)
            r = {k: rhoST[v] for k, v in kinds.items()}
            for trial in range(20):
                Ye = invariant(r['L'], r['ec'], 1)
                Yu = invariant(r['Q'], r['uc'], 1)
                Yd = invariant(r['Q'], r['dc'], 1)
                kappa = invariant(r['L'], r['L'], 1, symmetric=True)
                Un, sn = takagi(kappa)
                # (x, y, y): exactly two equal masses
                eq = [abs(sn[0] - sn[1]) < 1e-9 * sn[0], abs(sn[1] - sn[2]) < 1e-9 * sn[0]]
                assert sum(eq) == 1 and sn[2] > 1e-9, sn
                single = 2 if eq[0] else 0            # the index of the mass that is not in the pair
                We, _ = left(Ye)
                P = abs(We.conj().T @ Un) ** 2
                f = eigvecs(r['L'], -1)[:, 0].conj()   # the column of W of the charged lepton along ST = -1
                k = int(np.argmax(abs(f.conj() @ We)))
                assert abs(abs(f.conj() @ We[:, k]) - 1) < 1e-9
                want = np.zeros(3)
                want[single] = 1
                assert np.allclose(P[k], want, atol=1e-9), P[k]
                for j in range(3):
                    if j != k:
                        w2 = np.full(3, 0.5)
                        w2[single] = 0
                        assert np.allclose(P[j], w2, atol=1e-9), P[j]
                Wu, _ = left(Yu)
                Wd, _ = left(Yd)
                V = abs(Wu.conj().T @ Wd) ** 2
                assert np.allclose(np.sort(V.ravel()), [0] * 6 + [1] * 3, atol=1e-9), "CKM is a permutation"
            print(f"  {name}, triplet a = {tw[T]['a']:+d}: 20 draws; Weinberg masses (x, y, y); rows of |U|^2"
                  f" (1, 0, 0) once and (0, 1/2, 1/2) twice; CKM a permutation")

    # NuFIT 6.0, Table 1, IC24 with SK atmospheric data: (sin^2 theta_12, sin^2 theta_13, sin^2 theta_23)
    nufit = dict(inverted=(0.308, 0.02231, 0.550), normal=(0.308, 0.02215, 0.470))
    print("Against the data (NuFIT 6.0, arXiv:2410.05380, Table 1, with SK atmospheric data), at leading order:")
    print("  at tau = i every row has |U_l1| = |U_l2|, so sin^2 theta_12 = 1/2, against 0.308 +0.012 -0.011;")
    for order, (s12, s13, s23) in nufit.items():
        which = 'the Weinberg operator dominates' if order == 'inverted' else 'type-I seesaw, the Dirac pair heavier'
        print(f"  {order} ordering ({which}): the lone charged lepton's U_l3 = 0, against |U_e3|^2 = {s13},"
              f" |U_mu3|^2 = {s23 * (1 - s13):.3f}, |U_tau3|^2 = {(1 - s23) * (1 - s13):.3f}")
    s12 = nufit['inverted'][0]
    print("  at tau = omega a row (1, 0, 0), against a largest element |U_e1|^2 = cos^2 theta_12 cos^2 theta_13 ="
          f" {(1 - s12) * (1 - nufit['inverted'][1]):.3f}.")
