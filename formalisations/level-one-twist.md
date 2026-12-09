# At level one, fermions come in even numbers

**Lean:** `LevelOneTwist.commutator_eq_neg_one`, `LevelOneTwist.even_of_commutator`, `LevelOneTwist.even_twist`,
`LevelOneTwist.even_twist_eight` and the others listed below (`lib/core/LevelOneTwist.lean`):

```lean
def S {R : Type*} [CommRing R] : SpecialLinearGroup (Fin 2) R  -- [[0, −1], [1, 0]]
def Y {R : Type*} [CommRing R] (a b : R) (h : a ^ 2 + b ^ 2 = -1) : SpecialLinearGroup (Fin 2) R  -- [[a, b], [b, −a]]

theorem commutator_eq_neg_one {R : Type*} [CommRing R] (a b : R) (h : a ^ 2 + b ^ 2 = -1) :
    ((⁅(S : SpecialLinearGroup (Fin 2) R), Y a b h⁆ : SpecialLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) = -1

theorem even_of_commutator {G : Type*} [Group G] {K : Type*} [Field K] (hK : (2 : K) ≠ 0) {d : ℕ}
    (ρ : G →* GL (Fin d) K) (g h : G) (hρ : (ρ ⁅g, h⁆ : Matrix (Fin d) (Fin d) K) = -1) : Even d

theorem even_twist {R : Type*} [CommRing R] (a b : R) (h : a ^ 2 + b ^ 2 = -1) {K : Type*} [Field K]
    (hK : (2 : K) ≠ 0) {d : ℕ} (ρ : SpecialLinearGroup (Fin 2) R →* GL (Fin d) K)
    (hρ : ∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
      (ρ g : Matrix (Fin d) (Fin d) K) = -1) : Even d

theorem neg_one_sq_add_sq :
    (ω : QuadraticAlgebra ℤ (-1) 0) ^ 2 + 0 ^ 2 = -1 ∧
      (1 : QuadraticAlgebra ℤ (-2) 0) ^ 2 + ω ^ 2 = -1 ∧
      (-1 + ω : QuadraticAlgebra ℤ (-1) 1) ^ 2 + ω ^ 2 = -1 ∧
      (-2 + ω : QuadraticAlgebra ℤ (-3) 1) ^ 2 + (1 + ω) ^ 2 = -1 ∧
      (-8 + 3 * ω : QuadraticAlgebra ℤ (-5) 1) ^ 2 + (5 + 3 * ω) ^ 2 = -1 ∧
      (-34 + 9 * ω : QuadraticAlgebra ℤ (-11) 1) ^ 2 + (25 + 9 * ω) ^ 2 = -1 ∧
      (-124 + 27 * ω : QuadraticAlgebra ℤ (-17) 1) ^ 2 + (97 + 27 * ω) ^ 2 = -1 ∧
      (-4316 + 627 * ω : QuadraticAlgebra ℤ (-41) 1) ^ 2 + (3689 + 627 * ω) ^ 2 = -1

def OnlyEvenTwists (R : Type*) [CommRing R] (K : Type*) [Field K] : Prop :=
  ∀ (d : ℕ) (ρ : SpecialLinearGroup (Fin 2) R →* GL (Fin d) K),
    (∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
      (ρ g : Matrix (Fin d) (Fin d) K) = -1) → Even d

theorem even_twist_eight {K : Type*} [Field K] (hK : (2 : K) ≠ 0) :
    OnlyEvenTwists (QuadraticAlgebra ℤ (-1) 0) K ∧ OnlyEvenTwists (QuadraticAlgebra ℤ (-2) 0) K ∧
      OnlyEvenTwists (QuadraticAlgebra ℤ (-1) 1) K ∧ OnlyEvenTwists (QuadraticAlgebra ℤ (-3) 1) K ∧
      OnlyEvenTwists (QuadraticAlgebra ℤ (-5) 1) K ∧ OnlyEvenTwists (QuadraticAlgebra ℤ (-11) 1) K ∧
      OnlyEvenTwists (QuadraticAlgebra ℤ (-17) 1) K ∧ OnlyEvenTwists (QuadraticAlgebra ℤ (-41) 1) K

theorem not_sq_add_sq_zmod_four : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 ≠ -1

theorem seven_onto_zmod_four : (2 : ZMod 4) ^ 2 = 2 - 2
```

In words. In `SL(2, R)`, for any commutative ring `R`, if `a² + b² = −1` then `−1` is the commutator of the half-turn
`S = [[0, −1], [1, 0]]` and `Y = [[a, b], [b, −a]]` (`commutator_eq_neg_one`). A representation of any group that
sends a commutator to `−1` has even dimension, because a commutator has determinant `1` and `−1` has determinant
`(−1)^d` (`even_of_commutator`). So if `−1` is a sum of two squares in `R`, every representation `ρ` of `SL(2, R)`
over a field of characteristic not `2` with `ρ(−1) = −1` has even dimension (`even_twist`).

`QuadraticAlgebra ℤ a b` is `ℤ[ω]` with `ω² = a + bω`. The eight rings of `even_twist_eight` are the rings of integers
of `ℚ(√−d)` for `d = 1, 2, 3, 11, 19, 43, 67, 163`: `ω² = −1`, `ω² = −2`, and `ω² = ω − (1 + d)/4` for the six
`d ≡ 3 (mod 4)`. In each, `−1` is an explicit sum of two squares (`neg_one_sq_add_sq`), so every twist of `SL(2, O)`
has even dimension (`even_twist_eight`). These are eight of the nine imaginary quadratic fields of class number one.
The ninth, `ℚ(√−7)`, is the one in which `2` splits: its ring `ℤ[ω]`, `ω² = ω − 2`, maps onto `ℤ/4` by `ω ↦ 2`
(`seven_onto_zmod_four`), and in `ℤ/4` the number `−1` is not a sum of two squares (`not_sq_add_sq_zmod_four`), so
the argument does not reach it.

The theorems depend on `propext`, `Classical.choice` and `Quot.sound` only (`lib/check/CheckAll.lean`).

## Why it is here

A Bianchi universe of level one has space `PSL(2, O)\ℍ³`. A spinor field on it is a spinor field on `ℍ³` that is
equivariant under `SL(2, O)`, acting on spinors through `SL(2, ℂ)` and on the internal space `V` of gauge and flavour
indices through a representation `ρ`, the twist. The element `−1` moves no point of `ℍ³` but acts on spinors as `−1`,
so equivariance forces `ρ(−1) = −1` wherever the field is not zero. The twist respects the gauge theory, so it
preserves each isotypic component of `V` under the gauge group, the fields of one kind; restricted to one it is again
a twist, and so each kind has even total dimension. For `e^c`, the only left-handed field that is a singlet of
`SU(3) × SU(2)` with `Y = 1`, the total dimension is the number of generations. So in these eight universes the
number of generations is even at level one; three generations need a level (a congruence subgroup without `−1`) or
the ninth field. The case `d = 1` says that no character of `SL(2, O)`, so neither a spin structure on the orbifold
nor a twist by one `U(1)` charge, sends `−1` to `−1`.

Over `ℚ(√−7)` the obstruction is absent for a single field: `SL(2, O)` maps onto `SL(2, ℤ/4)`, whose abelianisation is
`ℤ/4` with `−1` of order `2`, so there is a character with values in `{±1, ±i}` and `−1 ↦ −1`. That was computed
numerically and is not in Lean.

## Source

- That a twist by a character cannot remove `−1` over `ℤ[i]` and `ℤ[ω]`, `ω³ = 1`, is in
  `scripts/arithmetic_universe/README.md` on the branch `arithmetic-universe`.
- That `−1` is a single commutator, the even dimension, the list of eight fields and the reading for the number of
  generations were checked for this file. No source was found for the reading, and the search was not exhaustive.
- The sums of two squares for `d ≡ 3 (mod 4)` were found from `m² − d g² = −2`: `x = −(m + g)/2 + gω` and
  `y = (m − g)/2 + gω` satisfy `x² + y² = −1`, with `(m, g) = (1, 1), (3, 1), (13, 3), (59, 9), (221, 27), (8005, 627)`
  for `d = 3, 11, 19, 43, 67, 163`. The equation is solvable for every prime `d ≡ 3 (mod 8)`, a classical fact not
  used here: the Lean proof checks the eight identities directly.

No paper here uses these results; they are formalised for their own sake.

## How the Lean statement differs

- **The physics is not formalised.** Spinors, the orbifold and the isotypic components are the reading; the theorems
  are about representations of `SL(2, R)`.
- **The rings are written out.** `even_twist_eight` is stated for `QuadraticAlgebra ℤ a b`, not for Mathlib's ring of
  integers of `ℚ(√−d)`; that the two agree is standard and is not proved here.
- **The ninth field is only excluded from the argument.** `not_sq_add_sq_zmod_four` and `seven_onto_zmod_four` show
  that `−1` is not a sum of two squares in the ring of `ℚ(√−7)`; that a twist of odd dimension exists there is the
  numerical computation above.

## How it was done

`commutator_eq_neg_one` writes the commutator in `SL(2, R)` as `A B adj(A) adj(B)` (`coe_commutator`) and multiplies
out entry by entry. `even_of_commutator` takes determinants: `GeneralLinearGroup.det` is a homomorphism to the abelian
group `Kˣ`, so it sends a commutator to `1`, while `det(−1) = (−1)^d`. `neg_one_sq_add_sq` checks the eight identities
coordinate by coordinate with `ext` and `simp`; the two facts about `ZMod 4` are `decide`.

## What is not here

The reading for generations, and any representation at a level. The character of order `4` over `ℚ(√−7)`. Any
reason why our universe would be one of these.
