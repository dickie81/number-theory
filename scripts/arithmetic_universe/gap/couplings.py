# Three-gluon couplings between photon standing waves on PSL(2, Z[i])\H^3.
# For curl eigenforms (*d w = mu w) the cubic Yang-Mills vertex between modes 1, 2, 3 (colour factor f^{abc} aside) is
# (mu1 + mu2 + mu3) T123 with T123 = int_F w1 ^ w2 ^ w3, a metric-free top form. Forms are L^2-normalised on F, made
# real, and integrated over the square |x1|, |x2| <= 1/2 above the unit sphere (a double cover of F). Mirror images
# sigma*w (sigma: x2 -> -x2, orientation reversing) carry curl -mu. Selection rules to check:
#   z -> iz parities: T = 0 unless the product of the three parities is +1;   mirror: T(s1, s2, s3) = -T(1, 2, 3).
#   python3 couplings.py
import sys, os, itertools, time; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from bianchi import Setup, photon_V, Kq

MUS = [8.64120, 9.20351, 9.85656, 11.42472, 11.77958, 12.21505]
t0 = time.time(); Nx, Ny, Ytop = 48, 40, 3.0
g1 = (np.arange(Nx) + 0.5) / Nx - 0.5; X1, X2 = np.meshgrid(g1, g1, indexing="ij"); x1, x2 = X1.ravel(), X2.ravel()
yf = np.sqrt(np.maximum(1 - x1 ** 2 - x2 ** 2, 0)); gl, gw = np.polynomial.legendre.leggauss(Ny)
Y = yf[:, None] + (Ytop - yf[:, None]) * (gl[None] + 1) / 2                                    # (points, nodes)
Wt = (Ytop - yf[:, None]) / 2 * gw[None] / Nx ** 2                                              # dx1 dx2 dy weights
print("volume check (should be 0.30532):", round(float((Wt / Y ** 3).sum() / 2), 5), flush=True)
refl = (np.arange(Nx)[:, None] * Nx + (Nx - 1 - np.arange(Nx))[None, :]).ravel()               # index of (x1, -x2)
rot = ((Nx - 1 - np.arange(Nx))[None, :] * Nx + np.arange(Nx)[:, None]).ravel()                 # index of (-x2, x1)


def evaluate(mu):
    S = Setup("i", 12, [0.40, 0.54]); V, sc = photon_V(S, mu); _, s, Vh = np.linalg.svd(V, full_matrices=False)
    c = Vh[-1].conj() / sc; E = np.exp(2j * np.pi * (np.outer(x1, S.kv[:, 0]) + np.outer(x2, S.kv[:, 1]))) * c[None]
    w = np.zeros((len(x1), Ny, 3), complex)
    for j in range(Ny):
        X = np.outer(Y[:, j], S.kap); K, dK = Kq(mu, X.ravel()); K = K.reshape(X.shape); dK = dK.reshape(X.shape)
        B, A, C = E * K, E * (-X * dK / mu), E * (1j * X * K / mu)
        w[:, j, :2] = B @ S.tk + A @ S.kh; w[:, j, 2] = C.sum(1)
    k = np.argmax(np.abs(w)); w = (w * np.conj(w.flat[k]) / abs(w.flat[k]))                  # rotate to (essentially) real
    imfrac = np.abs(w.imag).max() / np.abs(w.real).max(); w = w.real
    w /= np.sqrt(((w ** 2).sum(2) * Wt / Y).sum() / 2)                                          # int_F |w|^2 dvol = 1
    par = np.sign(np.vdot(w.reshape(len(x1), -1), (w[rot] @ np.array([[0, -1, 0], [1, 0, 0], [0, 0, 1]])).reshape(len(x1), -1)))
    return w, s[-1], imfrac, par


forms, labels = [], []
for mu in MUS:
    w, sm, imf, par = evaluate(mu)
    m = w[refl] * np.array([1, -1, 1])                                                          # mirror image, curl -mu
    forms += [w, m]; labels += [(mu, par), (-mu, par)]
    print(f"mu={mu}: smin={sm:.1e}, imaginary residue {imf:.1e}, z->iz parity {'+' if par > 0 else '-'}  ({time.time() - t0:.0f}s)", flush=True)

def T(a, b, c):
    M = np.stack([forms[a], forms[b], forms[c]], -2)                                            # (pts, nodes, 3, 3)
    return float((np.linalg.det(M) * Wt).sum() / 2)

rows = []
for a, b, c in itertools.combinations(range(len(forms)), 3):
    pr = labels[a][1] * labels[b][1] * labels[c][1]; rows.append((a, b, c, pr, T(a, b, c)))
allowed = [r for r in rows if r[3] > 0]; forbidden = [r for r in rows if r[3] < 0]
print(f"\n{len(rows)} triples: {len(allowed)} allowed by z->iz parity, {len(forbidden)} forbidden")
print("  max |T| over forbidden triples (should be ~0):", f"{max(abs(r[4]) for r in forbidden):.1e}")
idx = {i: i ^ 1 for i in range(len(forms))}
mir = max(abs(T(idx[a], idx[b], idx[c]) + t) for a, b, c, _, t in allowed[:40])
print("  mirror check max |T(s1,s2,s3) + T(1,2,3)| over 40 allowed triples:", f"{mir:.1e}")
print("  allowed |T| range:", f"{min(abs(r[4]) for r in allowed):.2e} .. {max(abs(r[4]) for r in allowed):.2e}")
print("\n  allowed triples among the +mu modes (helicity +,+,+) and vertex V = (mu1+mu2+mu3) T:")
for a, b, c, pr, t in allowed:
    if a % 2 == 0 and b % 2 == 0 and c % 2 == 0:
        mu3 = [labels[i][0] for i in (a, b, c)]; print(f"   {mu3}: T = {t:+.5f}   V = {sum(mu3) * t:+.4f}")
small = sorted(allowed, key=lambda r: abs(r[4]))[:6]
print("  six smallest allowed |T|:", [(tuple(labels[i][0] for i in r[:3]), f"{r[4]:.1e}") for r in small])
print(f"time {time.time() - t0:.0f}s")
