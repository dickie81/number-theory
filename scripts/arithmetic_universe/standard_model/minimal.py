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


def exact(content):
    """Without a box: solve the three linear conditions, factor the cubic on their solution space over Q, and test the
    generic point of every component for a mass term. Returns (number of free charges, factor degrees, chiral components)."""
    import sympy as sp
    k = len(content); ys = sp.symbols(f"y0:{k}"); dims = [tdim(t) for t in content]
    rows = [[I3(p, q) * d for p, q, d in content], [I2(d) * dim3(p, q) for p, q, d in content], dims]
    R, piv = Matrix(rows).rref(); free = [j for j in range(k) if j not in piv]
    sub = {ys[j]: -sum(R[i, c] * ys[c] for c in free) for i, j in enumerate(piv)}
    cubic = sp.expand(sum(d * ys[i] ** 3 for i, d in enumerate(dims)).subs(sub))
    def generic_chiral(extra):                                   # extra: one more linear equation, or None
        sol = dict(sub); fr = list(free)
        if extra is not None:
            lead = next(v for v in [ys[c] for c in fr] if extra.coeff(v) != 0); val = sp.solve(extra, lead)[0]
            sol = {key: sp.expand(e.subs(lead, val)) for key, e in sol.items()}; sol[lead] = val; fr = [c for c in fr if ys[c] != lead]
        if not fr: return None
        pt = {ys[c]: sp.Integer(7 + 13 * n * n + 5 * n) for n, c in enumerate(fr)}                 # a generic rational point
        vals = [sp.nsimplify((sol.get(ys[i], ys[i])).subs(pt)) for i in range(k)]
        vals = [sp.nsimplify(v.subs(pt)) if getattr(v, "free_symbols", None) else v for v in vals]
        f = [t + (v,) for t, v in zip(content, vals)]
        return f if massless(f) and any(v != 0 for v in vals) else None
    if not free: return 0, [], []
    if generic_chiral(None) is None: return len(free), ["forced"], []          # the linear conditions alone force a mass term
    if cubic == 0: return len(free), ["0"], [("all", generic_chiral(None))]
    fl = sp.factor_list(cubic, *[ys[c] for c in free])[1]; degs = [sp.Poly(f, *[ys[c] for c in free]).total_degree() for f, _ in fl]
    comps = [(str(f), generic_chiral(f)) for (f, _), dg in zip(fl, degs) if dg == 1]
    return len(free), degs, [c for c in comps if c[1]]


if __name__ == "__main__":
    if len(sys.argv) > 3 and sys.argv[3] == "exact":
        cs = contents(); bad = 0; print(f"{len(cs)} contents with N <= {Nmax}: the cubic anomaly on the solutions of the three linear conditions")
        tally = {"no free charge": 0, "mass term forced by the linear conditions": 0, "cubic vanishes identically": 0, "cubic splits into linear factors": 0}
        for c in cs:
            nf, degs, comps = exact(c); N = sum(tdim(t) for t in c)
            key = ("no free charge" if nf == 0 else "mass term forced by the linear conditions" if degs == ["forced"] else
                   "cubic vanishes identically" if degs == ["0"] else "cubic splits into linear factors" if all(dg == 1 for dg in degs) else None)
            if key: tally[key] += 1
            if key is None: bad += 1; print(f"   N = {N}: NOT a product of linear factors (degrees {degs}):", "  ".join(f"({NAME3.get((p, q), (p, q))},{d})" for p, q, d in c))
            for name, f in comps: print(f"   N = {N}: chiral component {name} = 0 of", "  ".join(f"({NAME3.get((p, q), (p, q))},{d})" for p, q, d in c), "| generic member:", [str(x[3]) for x in f])
        print("   " + "; ".join(f"{v} contents: {kd}" for kd, v in tally.items()))
        print(f"contents left with a cubic that does not split into linear factors: {bad}"); sys.exit()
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
