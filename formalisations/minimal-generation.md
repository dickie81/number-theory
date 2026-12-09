# One generation is the smallest chiral representation of its gauge group

**Lean:** `MinimalGeneration.Theory.eq_standard_of_fermions_le`, `MinimalGeneration.Theory.fifteen_le_fermions`
and the others listed below (`lib/core/MinimalGeneration.lean`):

```lean
structure Theory where
  Q : Multiset ℚ    -- quark doublets, (3, 2)
  Qc : Multiset ℚ   -- conjugate quark doublets, (3̄, 2)
  T : Multiset ℚ    -- colour triplets, (3, 1)
  Tc : Multiset ℚ   -- colour antitriplets, (3̄, 1)
  D : Multiset ℚ    -- weak doublets, (1, 2)
  S : Multiset ℚ    -- singlets, (1, 1)

def fermions (X : Theory) : ℕ :=
  6 * card X.Q + 6 * card X.Qc + 3 * card X.T + 3 * card X.Tc + 2 * card X.D + card X.S

structure AnomalyFree (X : Theory) : Prop where
  colour3 : 2 * card X.Q + card X.T = 2 * card X.Qc + card X.Tc
  colour : 2 * X.Q.sum + 2 * X.Qc.sum + X.T.sum + X.Tc.sum = 0
  weak : 3 * X.Q.sum + 3 * X.Qc.sum + X.D.sum = 0
  cubic : 6 * cubes X.Q + 6 * cubes X.Qc + 3 * cubes X.T + 3 * cubes X.Tc + 2 * cubes X.D + cubes X.S = 0
  grav : 6 * X.Q.sum + 6 * X.Qc.sum + 3 * X.T.sum + 3 * X.Tc.sum + 2 * X.D.sum + X.S.sum = 0
  witten : (3 * card X.Q + 3 * card X.Qc + card X.D) % 2 = 0

def standard (q : ℚ) : Theory := ⟨{q}, 0, 0, {-4 * q, 2 * q}, {-3 * q}, {6 * q}⟩

theorem eq_standard_of_fermions_le (X : Theory) (h : X.AnomalyFree) (hq : ∀ y ∈ X.Q, -y ∉ X.Qc)
    (ht : ∀ y ∈ X.T, -y ∉ X.Tc) (hcol : card X.Q + card X.Qc + card X.T + card X.Tc ≠ 0)
    (hd : ∃ y, (y ∈ X.Q ∨ y ∈ X.Qc ∨ y ∈ X.D) ∧ y ≠ 0) (hN : X.fermions ≤ 15) :
    ∃ q : ℚ, q ≠ 0 ∧ (X = standard q ∨ X = standardConj q)

theorem fifteen_le_fermions (X : Theory) (h : X.AnomalyFree) (hq : ∀ y ∈ X.Q, -y ∉ X.Qc)
    (ht : ∀ y ∈ X.T, -y ∉ X.Tc) (hcol : card X.Q + card X.Qc + card X.T + card X.Tc ≠ 0)
    (hd : ∃ y, (y ∈ X.Q ∨ y ∈ X.Qc ∨ y ∈ X.D) ∧ y ≠ 0) : 15 ≤ X.fermions

def GlobalForm (X : Theory) : Prop :=
  (∀ y ∈ X.Q, ∃ k : ℤ, y = 6 * k + 1) ∧ (∀ y ∈ X.Qc, ∃ k : ℤ, y = 6 * k + 5) ∧
    (∀ y ∈ X.T, ∃ k : ℤ, y = 6 * k + 4) ∧ (∀ y ∈ X.Tc, ∃ k : ℤ, y = 6 * k + 2) ∧
    (∀ y ∈ X.D, ∃ k : ℤ, y = 6 * k + 3) ∧ ∀ y ∈ X.S, ∃ k : ℤ, y = 6 * k

theorem fifteen_le_fermions_of_globalForm (X : Theory) (h : X.AnomalyFree) (hq : ∀ y ∈ X.Q, -y ∉ X.Qc)
    (ht : ∀ y ∈ X.T, -y ∉ X.Tc) (hcol : card X.Q + card X.Qc + card X.T + card X.Tc ≠ 0)
    (hiso : card X.Q + card X.Qc + card X.D ≠ 0) (hG : X.GlobalForm) : 15 ≤ X.fermions

def OddDoublets (X : Theory) : Prop :=
  ∀ y, (y ∈ X.Q ∨ y ∈ X.Qc ∨ y ∈ X.D) → ∃ k : ℤ, y = 2 * k + 1

theorem fifteen_le_fermions_of_oddDoublets (X : Theory) (h : X.AnomalyFree) (hq : ∀ y ∈ X.Q, -y ∉ X.Qc)
    (ht : ∀ y ∈ X.T, -y ∉ X.Tc) (hcol : card X.Q + card X.Qc + card X.T + card X.Tc ≠ 0)
    (hiso : card X.Q + card X.Qc + card X.D ≠ 0) (hO : X.OddDoublets) : 15 ≤ X.fermions
```

A theory is six multisets of rational hypercharges, one for each representation of `SU(3) × SU(2)` built from the
trivial and the fundamental ones; `cubes` is the sum of the cubes, and `standardConj q` is `standard q` with triplets
and antitriplets exchanged.

In words. Fix the gauge group `SU(3) × SU(2) × U(1)` and take any collection of left-handed fermions, each a colour
triplet, antitriplet or singlet and a weak doublet or singlet. Suppose the six anomalies cancel (the five
perturbative ones and Witten's), no quark doublet and no colour triplet has its conjugate in the theory, colour acts
on something, and some doublet has a nonzero hypercharge. Then there are at least `15` fermions, and with `15` the
theory is one generation of the Standard Model, hypercharges included: `q` for the quark doublet, `−4q` and `2q`
for the antitriplets, `−3q` for the lepton doublet and `6q` for the singlet, or the conjugate of all of it. The
theorems depend on `propext`, `Classical.choice` and `Quot.sound` only (`lib/check/CheckAll.lean`).

The other printed theorems: `MinimalGeneration.Theory.standard_anomalyFree`, one generation cancels the six
anomalies and has `15` fermions; and `MinimalGeneration.Theory.neutral_anomalyFree`, the theory `neutral u`, a quark
doublet and a lepton doublet of charge `0` with antitriplets of charges `u` and `−u`, cancels them with `14`. So the
hypothesis that some doublet is charged cannot be dropped.

## The global form makes the hypothesis automatic

The gauge group of the Standard Model is `S(U(2) × U(3)) = (SU(3) × SU(2) × U(1)) / ℤ₆`. With the charge `y = 6Y`
normalised so that its quark doublet has `y = 1`, a representation of `SU(3) × SU(2) × U(1)` is a representation of
this group exactly when `y` is an integer congruent to the triality mod `3` and to the isospin parity mod `2`, which
for the six kinds of field is `y ≡ 1, 5, 4, 2, 3, 0 (mod 6)` (`Theory.GlobalForm`). A doublet then has odd charge, so
it is charged (`Theory.doublet_ne_zero`), and the hypothesis on the doublet becomes the hypothesis that isospin acts:

- `MinimalGeneration.Theory.fifteen_le_fermions_of_globalForm` and `MinimalGeneration.Theory.eq_standard_of_globalForm`:
  a chiral, anomaly-free theory of `S(U(2) × U(3))` on which colour and isospin both act has at least `15` fermions,
  and with at most `15` it is one generation or its conjugate;
- `MinimalGeneration.Theory.standard_globalForm`: the generation with `q = 1` is such a theory;
- `MinimalGeneration.Theory.neutral_not_globalForm`: the `14`-fermion theory is not, since its quark doublet is
  neutral.

Only the odd charge of the doublets is used (`Theory.OddDoublets`, `Theory.GlobalForm.oddDoublets`,
`Theory.OddDoublets.ne_zero`). The global forms of the Lie algebra are the quotients by the subgroups `1`, `ℤ₂`, `ℤ₃`,
`ℤ₆` of the centre `ℤ₆` generated by `(ω, −1, e^{2πi/6})`; the `ℤ₂` is generated by `(1, −1, −1)`, which acts on a
doublet of charge `y` as `−(−1)^y`, so in the quotients by `ℤ₂` and by `ℤ₆` every doublet has odd charge. For those
two forms the same conclusions hold (`MinimalGeneration.Theory.fifteen_le_fermions_of_oddDoublets`,
`MinimalGeneration.Theory.eq_standard_of_oddDoublets`), and the `14`-fermion theory is a theory of neither
(`MinimalGeneration.Theory.neutral_not_oddDoublets`). In the quotient by `ℤ₃` every colour triplet is charged, so the
`14`, whose quark doublet is neutral, is not a theory of that form either, but a lepton doublet may be neutral there
and the theorems here use the `ℤ₂` alone; the `14` is a theory of the form with `Γ = 1` only (not formalised).

So given the global form, no condition on the hypercharges is needed. The global form is the one whose weight
lattice with its invariant form is self-dual, the lattice `ℤ^{3,1}` ([charge-lattice.md](charge-lattice.md)). The
observation that the `ℤ₆` congruence can replace the condition on the doublet came from a literature sweep run in
another session; it was not found in print there.

## The count

With `a, b, c, d, e, f` the numbers of fields of the six kinds: the `SU(3)³` condition is `2a + c = 2b + d`, Witten's
is `3a + 3b + e` even, and the bound is `6a + 6b + 3c + 3d + 2e + f ≤ 15`. Colour acts, and a doublet exists. These
leave four shapes.

1. `a = b = 0`, `c = d = 1`: one triplet and one antitriplet. The `SU(3)² U(1)` condition makes their charges
   opposite, so they are conjugate.
2. `a = b = 1`, `c = d = 0`: a quark doublet and a conjugate one. The same condition makes them conjugate.
3. `a = 1`, `d = 2`, `e = 1`, `f = 0` (or its conjugate): a generation without its singlet. The gravitational
   condition gives `l = 0`, and then `q = 0`: the doublets are neutral.
4. `a = 1`, `d = 2`, `e = 1`, `f = 1` (or its conjugate): the shape of a generation. Here
   `HyperchargeFermat.standardModel` gives the charges, by Fermat's theorem for cubes; the gravitational condition
   is not needed in this case.

## Source

- C. Q. Geng and R. E. Marshak, *Uniqueness of quark and lepton representations in the standard model from the
  anomalies viewpoint*, Phys. Rev. D 39 (1989), 693: for arbitrary numbers of these six kinds of field with arbitrary
  charges, with the triangle, Witten and mixed gravitational anomalies, the minimal set is the fifteen states of one
  generation.
- J. A. Minahan, P. Ramond and R. C. Warner, *Comment on anomaly cancellation in the standard model*, Phys. Rev. D 41
  (1990), 715: the same fields admit a second hypercharge assignment, with the doublets and the singlet neutral and
  the two antitriplets opposite. Without its inert singlet that is the theory `neutral u` here, with `14` fermions;
  C. D. Froggatt, D. J. Smith and H. B. Nielsen, Phys. Rev. D 55 (1997), 1592, Appendix A.3, write it out as the
  smallest. The hypothesis that a doublet is charged is what excludes it.
- The charges in the fourth shape: [hypercharge-fermat.md](hypercharge-fermat.md).

No paper here uses these results; they are formalised for their own sake.

## How the Lean statement differs

- **Representations.** Only the trivial and the fundamental representations of `SU(3)` and of `SU(2)` appear. A
  computer search over all irreducible representations, with the same conditions, finds the same list up to `16`
  fermions (`scripts/arithmetic_universe/standard_model/minimal.py` on the branch `arithmetic-universe`); that
  search is not formalised.
- **Chirality is two conditions.** The theorem asks only that no quark doublet and no colour triplet have its
  conjugate present. It does not ask that the doublets and singlets admit no mass term; the conclusion gives that.
- **The convention matters.** A single neutral doublet has no mass term, so `neutral u` is chiral in that sense, and
  the theorem needs its hypothesis on the doublet. If instead every field must carry hypercharge, or a field
  equivalent to its own conjugate does not count as chiral, one generation is the unique smallest theory outright.
  Without Witten's condition the lepton doublet of `neutral u` can be dropped, leaving `12` fermions.
- **The conditions are definitions.** As in `HyperchargeFermat`, the anomaly conditions are polynomial identities on
  the charges and counts. That they are the consistency conditions of a gauge theory is not formalised. Global
  anomalies other than Witten's are not considered.
- **Rational charges**, as for a compact `U(1)`.

## How it was done

`omega` bounds the numbers of quark doublets by `1` and then fixes the other counts in each of the four cases.
Multisets of one or two elements are written out with Mathlib's `Multiset.card_eq_one` and `Multiset.card_eq_two`,
after which each case is linear arithmetic, or the classification of `HyperchargeFermat`.

## What is not here

Higher representations; several generations; why the gauge group is this one.
