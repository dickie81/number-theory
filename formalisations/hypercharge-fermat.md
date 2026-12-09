# The Standard Model's hypercharges, from Fermat's Last Theorem for cubes

**Lean:** `HyperchargeFermat.classification`, `HyperchargeFermat.gravAnomaly_eq_zero`,
`HyperchargeFermat.standardModel`, `HyperchargeFermat.fermatLastTheoremWith_three_iff` and the others listed below
(`lib/core/HyperchargeFermat.lean`):

```lean
def colourAnomaly (q u d : K) : K := 2 * q + u + d

def weakAnomaly (N : ℕ) (q l : K) : K := N * q + l

def cubicAnomaly (N : ℕ) (q u d l e : K) : K := 2 * N * q ^ 3 + N * u ^ 3 + N * d ^ 3 + 2 * l ^ 3 + e ^ 3

def gravAnomaly (N : ℕ) (q u d l e : K) : K := 2 * N * q + N * u + N * d + 2 * l + e

def GaugeAnomalyFree (N : ℕ) (q u d l e : K) : Prop :=
  colourAnomaly q u d = 0 ∧ weakAnomaly N q l = 0 ∧ cubicAnomaly N q u d l e = 0

theorem classification {N : ℕ} (hN : N ≠ 0) {q u d l e : ℚ} (h : GaugeAnomalyFree N q u d l e) :
    (q = 0 ∧ l = 0 ∧ e = 0 ∧ d = -u) ∨
      (u = -(N + 1) * q ∧ d = (N - 1) * q ∧ l = -N * q ∧ e = 2 * N * q) ∨
      (u = (N - 1) * q ∧ d = -(N + 1) * q ∧ l = -N * q ∧ e = 2 * N * q)

theorem gravAnomaly_eq_zero {N : ℕ} (hN : N ≠ 0) {q u d l e : ℚ} (h : GaugeAnomalyFree N q u d l e) :
    gravAnomaly N q u d l e = 0

theorem standardModel {q u d l e : ℚ} (h : GaugeAnomalyFree 3 q u d l e) (hq : q ≠ 0) :
    (u = -4 * q ∧ d = 2 * q ∧ l = -3 * q ∧ e = 6 * q) ∨ (u = 2 * q ∧ d = -4 * q ∧ l = -3 * q ∧ e = 6 * q)

theorem fermatLastTheoremWith_three_iff {N : ℕ} (hN : N ≠ 0) :
    FermatLastTheoremWith K 3 ↔
      ∀ q u d l e : K, GaugeAnomalyFree N q u d l e → gravAnomaly N q u d l e = 0
```

The definitions are over any field `K`; the last theorem is over an ordered field (`[Field K] [LinearOrder K]
[IsStrictOrderedRing K]`), and `FermatLastTheoremWith K 3` is Mathlib's statement that `a³ + b³ = c³` has no solution
in nonzero elements of `K`.

In words. One generation of the Standard Model's fermions, with `N` colours, is five fields, here all written
left-handed: the quark doublet, the anti-up quark, the anti-down quark, the lepton doublet and the anti-electron, with
hypercharges `q`, `u`, `d`, `l`, `e`. The gauge theory `SU(N) × SU(2) × U(1)` is consistent only if three anomalies
cancel, `2q + u + d = 0`, `Nq + l = 0` and `2Nq³ + Nu³ + Nd³ + 2l³ + e³ = 0`; with gravity there is a fourth,
`2Nq + Nu + Nd + 2l + e = 0`. If the charges are rational, the first three conditions leave only the Standard
Model's hypercharges `(u, d, l, e) = (−(N + 1)q, (N − 1)q, −Nq, 2Nq)`, the same with `u` and `d` exchanged, and the
trivial solution in which only `u = −d` is nonzero. For three colours and `q = 1/6` the first is
`(−2/3, 1/3, −1/2, 1)`. The fourth condition then holds without being assumed. The reason is that on the two
linear conditions the cubic one is Fermat's equation `x³ + y³ = e³`, with `x = (N + 1)q + u` and
`y = (N − 1)q − u` (`HyperchargeFermat.cubicAnomaly_eq`), and the three families are `e = 0`, `x = 0` and `y = 0`:
the three rational points of that cubic. The theorems depend on `propext`, `Classical.choice` and `Quot.sound` only
(`lib/check/CheckAll.lean`).

The other printed theorems: `HyperchargeFermat.gaugeAnomalyFree_standard`, the Standard Model's charges cancel the
three gauge anomalies, for every `N` and `q` over every field; `HyperchargeFermat.classification_of_fermat`, the
classification over an ordered field `K` from Fermat's theorem over `K`;
`HyperchargeFermat.exists_real_gravAnomaly_ne_zero`, the real charges
`(q, u, d, l, e) = (6, −6 + 17√2, −6 − 17√2, −18, 42)` cancel the three gauge anomalies for `N = 3` and not the
gravitational one, from `(18 + 17√2)³ + (18 − 17√2)³ = 42³`; and `HyperchargeFermat.not_fermat_real`, Fermat's
theorem for cubes fails over `ℝ`, which is the same fact read through the equivalence.

Two more bracket the generation's field content. `HyperchargeFermat.neutral_of_no_singlet`: without the singlet
(`e = 0`) the three gauge conditions give `q = l = 0` and `d = −u`, so the doublets are neutral; this holds over every
ordered field and does not need Fermat's theorem, since with `e = 0` the cubic condition is `x³ = (−y)³`.
`HyperchargeFermat.anomalyFree_with_second_singlet`: with a second singlet, of charge `Nq − t`, the charges
`(q, u, d, l, e) = (q, −q − t, −q + t, −Nq, Nq + t)` cancel the three gauge anomalies and the gravitational one for
every `q` and `t`, so they are no longer fixed; at `t = Nq` they are the Standard Model's, and `t` mixes the
hypercharge with baryon minus lepton number. [minimal-generation.md](minimal-generation.md) makes this a statement
about every small theory.

And one on the number of colours. Witten's condition asks for an even number `N + 1` of doublets, so `N` is odd.
`HyperchargeFermat.conjugate_doublets_of_one_colour`: for `N = 1` the `SU(2)² U(1)` condition is `l = −q`, so the two
doublets are conjugate and the theory is not chiral. Three is the smallest number of colours for which a generation
is both consistent and chiral.

## The equivalence

`HyperchargeFermat.fermatLastTheoremWith_three_iff` says that the statement "charges that cancel the three gauge
anomalies cancel the gravitational one" is Fermat's theorem for cubes, over each ordered field separately.

1. **From Fermat.** On the linear conditions the gravitational anomaly is `e − x − y`
   (`HyperchargeFermat.gravAnomaly_eq`, as `e − 2Nq`). A solution of `x³ + y³ = e³` with `xye = 0` has `e = x + y`:
   if `x = 0` then `e³ = y³`, and a cube determines its root in an ordered field; if `e = 0` then `x = −y`.
2. **To Fermat.** A solution `a³ + b³ = c³` with `abc ≠ 0` gives charges with `x = a`, `y = b`, `e = c`, namely
   `q = (a + b)/(2N)` and `u = (a − b)/2 − q`. Their gravitational anomaly is `c − a − b`, and `c = a + b` would give
   `3ab(a + b) = 0`.

Neither direction uses Fermat's theorem for `ℚ`. So the equivalence has content: both sides hold for `ℚ`, where
Fermat's theorem is Euler's, and both fail for `ℝ` and for `ℚ(√2)`, where the charges above are a counterexample.
Rational charges are what a compact `U(1)` has; with real charges the gauge anomalies do not fix the hypercharges.

## A single `U(1)`

For the gauge group `U(1)` alone, with left-handed fermions of charges `a, b, …`, the anomalies are the sum of the
cubes and, with gravity, the sum. A theory is chiral when no charge is `0` and no two charges are opposite.

- `HyperchargeFermat.abelian_three`: rational `a, b, c` with `a³ + b³ + c³ = 0` have `abc = 0`. This is Fermat's
  theorem for cubes once more: no chiral theory has three fermions, even without the gravitational condition.
- `HyperchargeFermat.abelian_four`: `a + b + c + d = 0` and `a³ + b³ + c³ + d³ = 0` make the four charges cancel in
  two pairs, so no chiral theory has four fermions.
- `HyperchargeFermat.abelian_four_taxicab`: the charges `1, 12, −9, −10` cancel the cubic anomaly, by Ramanujan's
  `1³ + 12³ = 9³ + 10³`, none is `0` and no two are opposite, and their sum is `−6`. Without the gravitational
  condition four fermions can be chiral. (It is not the smallest such set: `3, 4, 5, −6` is.)
- `HyperchargeFermat.abelian_five`: the charges `1, 5, −7, −8, 9` cancel both, none is `0` and no two are opposite.
  So five is the smallest number of fermions in a chiral theory that satisfies both conditions.

## Source

- N. Lohitsiri and D. Tong, *Hypercharge quantisation and Fermat's Last Theorem*, SciPost Phys. 8 (2020), 009
  (arXiv:1907.00514): for three colours and integer charges, the three gauge anomaly conditions reduce to Fermat's
  cubic `v³ + w³ = 1`, so they have "precisely two integer solutions" up to scale, the trivial one and the Standard
  Model's, and each "automatically satisfies the mixed gauge-gravitational anomaly condition". They note that there
  are infinitely many solutions with real charges, and that a right-handed neutrino with a charge of its own turns
  the cubic into the Fermat surface `v³ + w³ + t³ = 1`, which has many rational points.
- Fermat's Last Theorem for the exponent `3` is Euler's. The library takes it from Mathlib:
  `fermatLastTheoremThree` (`Mathlib/NumberTheory/FLT/Three.lean`, by R. Brasca, S. Gupta, O. Haddad, D. Lowry-Duda,
  L. Luccioli, P. Monticone, A. Saurin and F. Schaffhauser), through `fermatLastTheoremFor_iff_rat`.

- **An earlier formalisation.** The three-colour statement that the gauge conditions imply the gravitational one is
  in physlib (`leanprover-community/physlib`, formerly HepLean and PhysLean; J. Tooby-Smith, *HepLean: Digitalising
  high energy physics*, Comput. Phys. Commun. 308 (2025), arXiv:2405.08863), as `SM.SMNoGrav.One.accGravSatisfied`;
  it took Fermat's theorem as a hypothesis until November 2024 and has used Mathlib's since (as read on
  8 December 2026). This module does not use physlib. It states the result for `N` colours with the solutions
  listed, and adds the converse.

No paper here uses these results; they are formalised for their own sake.

## How the Lean statement differs

- **The anomaly conditions are definitions.** The module defines the four polynomials and proves statements about
  their zeros. That a gauge theory's consistency is the vanishing of these polynomials is quantum field theory, which
  is not formalised.
- **Any number of colours.** The source treats `N = 3`. The identity and the classification hold for every `N ≥ 1`
  with the multiplicities `N` and `2N` in place of `3` and `6`. For `N = 1` there is no colour group, and the first
  condition is then only an assumption of the theorem.
- **Normalisation.** Each anomaly is taken up to a nonzero factor, and the charges are in arbitrary units: the
  conclusions are homogeneous in `q`.
- **Fields and signs.** The source writes the quarks' and the electron's right-handed fields, with charges `u`, `d`
  and `x`; here every field is left-handed, so `u`, `d`, `e` are minus the source's `u`, `d`, `x`.
- **Rational charges.** The source takes integer charges, the normalisation of a compact `U(1)`; the conditions are
  homogeneous, so rational charges are the same statement.
- **One generation, no right-handed neutrino.** A field with no gauge charge enters none of the four conditions.
- **Ordered fields.** `classification_of_fermat` and the equivalence are over an ordered field. What the forward
  direction uses is that a cube determines its root, and an order is a sufficient condition for that. Over a field
  with a primitive cube root of unity `ζ`, "gauge implies gravitational" is always false, because `e` enters the gauge
  conditions only through `e³`: replacing `e` by `ζe` keeps them and breaks the gravitational one. So there the
  equivalence fails wherever Fermat's theorem for cubes holds, for example over `ℚ(ζ)` (Gauss); over `ℂ` both sides
  are false.
- **Witten's anomaly.** The global `SU(2)` anomaly asks for an even number of doublets, here `N + 1`, so an odd
  `N`. It is not part of the statement.

## How it was done

- **The identity.** Substitute `d = −2q − u` and `l = −Nq`; then `cubicAnomaly_eq` and `gravAnomaly_eq` are `ring`
  identities. The substitution `x = (N + 1)q + u`, `y = (N − 1)q − u` needs no division, so the identity holds in
  every field.
- **The cases.** If `x = 0` the key equation is `e³ = y³`, and `Odd.pow_inj` gives `e = y`; likewise `y = 0`. If
  `e = 0` then `x³ = (−y)³`, so `x = −y` and `2Nq = 0`. Otherwise `x`, `y`, `e` are a solution of Fermat's equation
  in nonzero elements.
- **The converse** is the construction above, with `field_simp` for `N·q = (a + b)/2`.
- **The real example** is `linear_combination` with `(√2)² = 2`.

## What is not here

The anomalies themselves, as statements about a quantum field theory; several generations with different charges;
other gauge groups and representations; the global form of the gauge group; and the curve: the cubic
`x³ + y³ = e³` is an elliptic curve of conductor `27` with complex multiplication by `ℤ[ω]`, its three rational points
are its torsion, and the classification says its rank is `0`.
