# Is one generation of the Standard Model the smallest chiral, anomaly-free representation of SU(3) x SU(2) x U(1)?
# An exhaustive search. A theory is a multiset of left-handed Weyl fields (R3, R2, Y): any irreducible representation of
# SU(3) (Dynkin labels p, q), any of SU(2) (dimension d), an integer hypercharge Y. Conditions:
#   SU(3)^3:        sum A(R3) d = 0                      SU(3)^2 U(1):  sum T(R3) d Y = 0
#   SU(2)^2 U(1):   sum T(R2) dim(R3) Y = 0              U(1)^3:        sum dim Y^3 = 0
#   gravity U(1):   sum dim Y = 0                        Witten:        an even number of SU(2) representations with 2T odd
#   chiral:         no gauge-invariant mass term: no field with its conjugate (R3bar, R2, -Y) also present, and no
#                   single field that is real (R3 real, R2 of odd dimension, Y = 0);
#   both SU(3) and SU(2) act on something.
# Charges are searched in a box |Y| <= B, up to an overall factor and sign. "N" is the number of Weyl fermions.
#   python3 minimal.py [Nmax] [B]            the box search
#   python3 minimal.py Nmax B exact          no box: the cubic factored over Q on the linear solutions, content by content
import sys, itertools, math
import numpy as np
from fractions import Fraction as Fr
from sympy import Matrix

Nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 16; B = int(sys.argv[2]) if len(sys.argv) > 2 else 12
dim3 = lambda p, q: (p + 1) * (q + 1) * (p + q + 2) // 2
A3 = lambda p, q: (p + 1) * (q + 1) * (p + q + 2) * (p - q) * (p + 2 * q + 3) * (q + 2 * p + 3) // 120          # A(3) = 1
I3 = lambda p, q: dim3(p, q) * (p * p + q * q + p * q + 3 * p + 3 * q)                                           # 24 T(R3)
I2 = lambda d: d * (d * d - 1)                                                                                   # 12 T(R2)
witten = lambda d: (d * (d * d - 1) // 6) % 2                                                                    # 2 T(R2) mod 2
NAME3 = {(0, 0): "1", (1, 0): "3", (0, 1): "3b", (2, 0): "6", (0, 2): "6b", (1, 1): "8", (3, 0): "10", (0, 3): "10b"}
colours = [(p, q) for p in range(6) for q in range(6) if dim3(p, q) <= Nmax]
types = sorted([(p, q, d) for (p, q) in colours for d in range(1, Nmax + 1) if dim3(p, q) * d <= Nmax], key=lambda t: (-dim3(t[0], t[1]) * t[2], t))
tdim = lambda t: dim3(t[0], t[1]) * t[2]


def contents():
    """Multisets of types with total dimension <= Nmax, SU(3)^3 and Witten satisfied, colour and weak isospin both present."""
    out = []
    def rec(i, left, cur):
        if cur:
            if (sum(A3(p, q) * d for p, q, d in cur) == 0 and sum(dim3(p, q) * witten(d) for p, q, d in cur) % 2 == 0
                    and any((p, q) != (0, 0) for p, q, d in cur) and any(d > 1 for p, q, d in cur)): out.append(tuple(cur))
        for j in range(i, len(types)):
            if tdim(types[j]) <= left: rec(j, left - tdim(types[j]), cur + [types[j]])
    rec(0, Nmax, []); return out


def massless(fields):
    """No gauge-invariant mass term among the fields (p, q, d, Y)."""
    for i, (p, q, d, y) in enumerate(fields):
        if p == q and d % 2 == 1 and y == 0: return False                               # a real field: Majorana mass
        for j, (p2, q2, d2, y2) in enumerate(fields):
            if j > i and (p2, q2, d2, y2) == (q, p, d, -y): return False                # a field and its conjugate
    return True


def canon(fields):
    """One representative under Y -> -Y and under conjugation of every field."""
    forms = []
    for conj in (False, True):
        for sgn in (1, -1):
            f = [((q, p, d, -sgn * y) if conj else (p, q, d, sgn * y)) for p, q, d, y in fields]; forms.append(tuple(sorted(f)))
    return min(forms)


def charges(content):
    """All primitive integer charge vectors in the box that satisfy the four U(1) conditions."""
    k = len(content); dims = np.array([tdim(t) for t in content], dtype=np.int64)
    rows = [[I3(p, q) * d for p, q, d in content], [I2(d) * dim3(p, q) for p, q, d in content], list(map(int, dims))]
    R, piv = Matrix(rows).rref(); R = [[Fr(int(x.p), int(x.q)) for x in R.row(i)] for i in range(len(piv))]
    free = [j for j in range(k) if j not in piv]; found = set()
    den = math.lcm(*[x.denominator for r in R for x in r]) if R else 1
    rng = np.arange(-B, B + 1, dtype=np.int64)
    for chunk in (itertools.product(rng, repeat=max(len(free) - 4, 0))):                 # outer loop keeps the arrays small
        grids = np.meshgrid(*[rng] * min(len(free), 4), indexing="ij"); Y = np.zeros((k,) + grids[0].shape if grids else (k, 1), dtype=np.int64)
        for a, j in enumerate(free[:4]): Y[j] = grids[a]
        for a, j in enumerate(free[4:]): Y[j] = chunk[a]
        ok = np.ones(Y.shape[1:], bool)
        for r, j in zip(R, piv):
            num = -sum(int(r[c] * den) * Y[c] for c in free); ok &= num % den == 0; Y[j] = num // den; ok &= np.abs(Y[j]) <= B
        ok &= (dims.reshape((k,) + (1,) * (Y.ndim - 1)) * Y ** 3).sum(0) == 0
        for v in Y.reshape(k, -1)[:, ok.ravel()].T.tolist():
            g = math.gcd(*v)
            if g == 0 or g != 1: continue                                                 # g == 0: no U(1) charge at all; g > 1: not primitive
            found.add(canon([t + (y,) for t, y in zip(content, v)]))
    return found


def show(f):
    return "  ".join(f"({NAME3.get((p, q), f'[{p},{q}]')},{d})_{y}" for p, q, d, y in sorted(f, key=lambda t: (-dim3(t[0], t[1]) * t[2], t)))


def mass_forms(content, ys):
    """The linear forms whose vanishing allows a mass term: y_i for a real field, y_i + y_j for a field and a field of
    the conjugate type (two copies of a self-conjugate type included). A charge vector is chiral iff none vanishes."""
    out = []
    for i, (p, q, d) in enumerate(content):
        if p == q and d % 2 == 1: out.append(ys[i])
        for j, (p2, q2, d2) in enumerate(content):
            if j > i and (p2, q2, d2) == (q, p, d): out.append(ys[i] + ys[j])
    return out


def exact(content):
    """Without a box. Solve the three linear conditions; if a mass form vanishes identically on their solution space,
    every solution has a mass term. Otherwise factor the cubic over Q: a linear factor is a component, chiral at its
    generic point iff no mass form vanishes identically on it (chirality is an open condition, so nothing chiral can
    hide in a non-chiral component). Returns (free charges, kind, chiral components as (equation, excluded loci))."""
    import sympy as sp
    k = len(content); ys = sp.symbols(f"y0:{k}"); dims = [tdim(t) for t in content]; forms = mass_forms(content, ys)
    rows = [[I3(p, q) * d for p, q, d in content], [I2(d) * dim3(p, q) for p, q, d in content], dims]
    R, piv = Matrix(rows).rref(); free = [ys[j] for j in range(k) if j not in piv]
    sub = {ys[j]: -sum(R[i, c] * ys[c] for c in range(k) if c not in piv) for i, j in enumerate(piv)}
    uncharged = massless([t + (0,) for t in content])                      # the theory with every charge zero
    if not free: return 0, "no free charge", [], uncharged
    on_space = [sp.expand(m.subs(sub)) for m in forms]
    if any(m == 0 for m in on_space): return len(free), "mass term forced by the linear conditions", [], uncharged
    cubic = sp.expand(sum(d * ys[i] ** 3 for i, d in enumerate(dims)).subs(sub))
    if cubic == 0: return len(free), "cubic vanishes identically", [("the whole linear space", [str(sp.factor(m)) for m in on_space])], uncharged
    fl = sp.factor_list(cubic, *free)[1]; degs = [sp.Poly(f, *free).total_degree() for f, _ in fl]
    if any(dg > 1 for dg in degs): return len(free), f"cubic does not split (degrees {degs})", [], uncharged
    comps = []
    for f, _ in fl:
        lead = next(v for v in free if f.coeff(v) != 0); val = sp.solve(f, lead)[0]
        on_comp = [sp.expand(m.subs(lead, val)) for m in on_space]
        if all(m != 0 for m in on_comp): comps.append((str(f) + " = 0", sorted({str(sp.factor(m)) for m in on_comp})))
    return len(free), "cubic splits into linear factors", comps, uncharged


if __name__ == "__main__":
    if len(sys.argv) > 3 and sys.argv[3] == "exact":
        cs = contents(); tally = {}; print(f"{len(cs)} contents with N <= {Nmax}: the cubic anomaly on the solutions of the three linear conditions")
        name = lambda c: "  ".join(f"({NAME3.get((p, q), (p, q))},{d})" for p, q, d in c)
        for c in sorted(cs, key=lambda c: sum(tdim(t) for t in c)):
            nf, kind, comps, uncharged = exact(c); N = sum(tdim(t) for t in c); tally[kind] = tally.get(kind, 0) + 1
            if uncharged: print(f"   N = {N}: chiral with every charge zero: {name(c)}")
            for eq, excl in comps: print(f"   N = {N}: chiral component {eq} of {name(c)}; a mass term appears only where one of {excl} vanishes")
            if kind.startswith("cubic does not split"): print(f"   N = {N}: {kind}: {name(c)}")
        print("   " + "; ".join(f"{v} contents: {kd}" for kd, v in tally.items())); sys.exit()
    cs = contents(); print(f"{len(cs)} non-abelian contents with N <= {Nmax} pass SU(3)^3 and Witten, with colour and isospin both present")
    sols = {}
    for c in cs:
        N = sum(tdim(t) for t in c)
        if all(y == 0 for y in [0]) and massless([t + (0,) for t in c]): sols.setdefault(N, set()).add(("no U(1) charge", canon([t + (0,) for t in c])))
        for f in charges(c):
            if massless(f): sols.setdefault(N, set()).add(("charged" if all(y != 0 for *_, y in f) else "some neutral", f))
    for N in sorted(sols):
        byk = {}
        for kind, f in sols[N]: byk.setdefault(kind, []).append(f)
        print(f"\nN = {N}: " + ", ".join(f"{len(v)} {kd}" for kd, v in sorted(byk.items())))
        for kd in ("charged", "some neutral", "no U(1) charge"):
            for f in sorted(byk.get(kd, []))[:12]: print(f"   [{kd}]  {show(f)}")
            if len(byk.get(kd, [])) > 12: print(f"   [{kd}]  ... and {len(byk[kd]) - 12} more")
