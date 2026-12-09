# The six massless photons of the Q(sqrt-163) universe are the six real embeddings of one sextic field.
# Input: the output of "zero_cm.py 163 17 0.105 0.125" (zero163.txt), or of the second set-up
# "zero_cm.py 163 18 0.10 0.12" (zero163_b.txt). For each split prime p the six numbers
# a_g(p) = c(pi) sqrt(p) eps(pi) should be the roots of one integer polynomial. This script
#   1. prints their traces, sums of squares, and every proper subset whose sum is near an integer;
#   2. rounds the characteristic polynomials and compares the squarefree parts of their discriminants;
#   3. at every prime where the rounded polynomial has the field's discriminant (41, 43, 47; also 71 in the second
#      set-up), writes the eigenvalue as an integer combination of powers of theta, a root of
#      x^6 - 2x^5 - 8x^4 + 13x^3 + 18x^2 - 15x - 14 (LMFDB number field 6.6.14613673.1, Galois group S6), and checks
#      that one labelling of the six real roots theta_j reproduces all six photons at those primes together.
#   python3 field163.py [zero163.txt]
import re, sys, os, math, itertools
import numpy as np, sympy as sp, mpmath as mp

txt = open(sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "zero163.txt")).read()
forms = txt.split(" eigenform ")[1:]; split, inert = {}, {}
for f in forms:
    for m in re.finditer(r"^\s+(\d+)\s+split\s+\S+\s+\S+\s+a_g\(p\) = ([+-][\d.]+)", f, re.M): split.setdefault(int(m.group(1)), []).append(float(m.group(2)))
    for m in re.finditer(r"^\s+(\d+)\s+inert\s+\S+\s+\S+\s+a_g\(p\)\^2 = ([+-][\d.]+)", f, re.M): inert.setdefault(int(m.group(1)), []).append(float(m.group(2)))
print(f"{len(forms)} eigenforms")
print("1. split primes: trace, sum of squares, proper subsets with sum within 0.002 of an integer")
for p, a in split.items():
    a = np.array(a); near = [tuple(i + 1 for i in s) for k in (1, 2, 3) for s in itertools.combinations(range(6), k) if abs(a[list(s)].sum() - round(a[list(s)].sum())) < 2e-3]
    print(f"   p = {p}: {a.sum():+.4f}   {np.sum(a * a):.3f}   {near}")
print("   inert primes, sum over the six forms of a_g(p)^2:", "  ".join(f"{p}: {sum(v):.3f}" for p, v in inert.items()))
print("2. rounded characteristic polynomials and the squarefree part of their discriminants")
x = sp.symbols("x"); polys = {}; good = []
for p, a in split.items():
    c = np.poly(a); r = [int(round(v)) for v in c]; polys[p] = r; D = int(sp.discriminant(sp.Poly(r, x).as_expr(), x))
    f = sp.factorint(abs(D)); sq = math.prod(q for q, e in f.items() if e % 2)
    if sq == 14613673: good.append(p)
    print(f"   p = {p}: {r}  largest distance of a coefficient from an integer {np.max(np.abs(c - np.round(c))):.2f};  squarefree part of the discriminant {sq}")
print("3. against the field 6.6.14613673.1")
mp.mp.dps = 90; fL = [1, -2, -8, 13, 18, -15, -14]; th = sorted(t.real for t in mp.polyroots(fL, maxsteps=200, extraprec=200)); expr = {}
for p in good:
    a = sorted(r.real for r in mp.polyroots(polys[p], maxsteps=300, extraprec=300))[0]
    for t in th:
        rel = mp.pslq([a] + [t ** k for k in range(6)], maxcoeff=10 ** 7, maxsteps=10 ** 5)
        if rel and abs(rel[0]) == 1: expr[p] = [int(-rel[0] * r) for r in rel[1:]]; break
    print(f"   a({p}) = sum c_k theta^k, c = {expr.get(p)}")
good = [p for p in good if p in expr]; data = list(zip(*[split[p] for p in good]))
for t in th:
    v = [float(sum(c * t ** k for k, c in enumerate(expr[p]))) for p in good]; d = [max(abs(a - b) for a, b in zip(v, ph)) for ph in data]
    print(f"   theta = {float(t):+.6f}:  a(p) at p = {good}: " + " ".join(f"{w:+.4f}" for w in v) + f"   photon {int(np.argmin(d)) + 1}, difference {min(d):.0e}")
