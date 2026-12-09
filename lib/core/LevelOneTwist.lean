/-
# At level one, fermions come in even numbers

Plain statement. In `SL(2, R)`, if `a² + b² = −1` then `−1` is the commutator `⁅S, Y⁆` of the half-turn
`S = [[0, −1], [1, 0]]` and `Y = [[a, b], [b, −a]]` (`commutator_eq_neg_one`). A representation of a group that sends
a commutator to `−1` has even dimension, since the determinant of a commutator is `1` and that of `−1` is `(−1)^d`
(`even_of_commutator`). So if `−1` is a sum of two squares in `R`, every representation `ρ` of `SL(2, R)` over a field
of characteristic not `2` with `ρ(−1) = −1` has even dimension (`even_twist`). In the rings of integers of eight of
the nine imaginary quadratic fields of class number one, `ℚ(√−d)` with `d = 1, 2, 3, 11, 19, 43, 67, 163`, `−1` is a
sum of two squares (`neg_one_sq_add_sq`), so the conclusion holds for `SL(2, O)` (`even_twist_eight`). The ninth field,
`ℚ(√−7)`, is the one in which `2` splits; there `−1` is not a sum of two squares even modulo `4`
(`not_sq_add_sq_zmod_four`), because `O` maps onto `ℤ/4`.

Why it is here. A Bianchi universe of level one is `PSL(2, O)\ℍ³`, and a spinor field on it is a field on `ℍ³` that
transforms under the preimage `SL(2, O)` of the group. The element `−1` of `SL(2, O)` moves no point but acts as `−1`
on spinors, so a fermion needs a twist: a representation `ρ` of `SL(2, O)` on its internal space, by gauge and flavour
symmetries, with `ρ(−1) = −1`. The twist preserves each isotypic component of the gauge group's action, the fields of
one kind, so each kind occurs with even total dimension. For the gauge singlet `e^c` that dimension is the number of
generations. In these eight universes three generations cannot be fermion fields at level one; they need a level,
or the ninth field. That reading is not formalised here.

Sources. That a twist by a character cannot remove `−1` over `ℤ[i]` and `ℤ[ω]` is in
`scripts/arithmetic_universe/README.md` on the branch `arithmetic-universe`; that `−1` is a single commutator, the
even dimension and the reading for generations were checked for this file, as was the list of eight fields: for
`d ≡ 3 (mod 4)` the solutions come from `m² − d g² = −2` (`m = 1, 3, 13, 59, 221, 8005` and `g = 1, 1, 3, 9, 27, 627`
for `d = 3, 11, 19, 43, 67, 163`), which is solvable for primes `d ≡ 3 (mod 8)`.
-/
import Mathlib

namespace LevelOneTwist

open Matrix QuadraticAlgebra
open scoped commutatorElement

/-- The half-turn `S = [[0, −1], [1, 0]]`. -/
def S {R : Type*} [CommRing R] : SpecialLinearGroup (Fin 2) R :=
  ⟨!![0, -1; 1, 0], by simp [det_fin_two_of]⟩

/-- `Y = [[a, b], [b, −a]]`, of determinant `−(a² + b²) = 1`. -/
def Y {R : Type*} [CommRing R] (a b : R) (h : a ^ 2 + b ^ 2 = -1) : SpecialLinearGroup (Fin 2) R :=
  ⟨!![a, b; b, -a], by rw [det_fin_two_of]; linear_combination -h⟩

/-- The matrix of a commutator in `SL(2, R)`. -/
lemma coe_commutator {R : Type*} [CommRing R] (A B : SpecialLinearGroup (Fin 2) R) :
    ((⁅A, B⁆ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      (A : Matrix (Fin 2) (Fin 2) R) * (B : Matrix (Fin 2) (Fin 2) R) * adjugate (A : Matrix (Fin 2) (Fin 2) R) *
        adjugate (B : Matrix (Fin 2) (Fin 2) R) := by
  rw [commutatorElement_def]
  simp

/-- If `a² + b² = −1`, then `−1 = ⁅S, Y⁆` in `SL(2, R)`. -/
theorem commutator_eq_neg_one {R : Type*} [CommRing R] (a b : R) (h : a ^ 2 + b ^ 2 = -1) :
    ((⁅(S : SpecialLinearGroup (Fin 2) R), Y a b h⁆ : SpecialLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) = -1 := by
  have hS : ((S : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![0, -1; 1, 0] := rfl
  have hY : ((Y a b h : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![a, b; b, -a] := rfl
  rw [coe_commutator, hS, hY, adjugate_fin_two_of, adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination h | ring

/-- **Even dimension.** A representation over a field of characteristic not `2` that sends a commutator to `−1` has
even dimension. -/
theorem even_of_commutator {G : Type*} [Group G] {K : Type*} [Field K] (hK : (2 : K) ≠ 0) {d : ℕ}
    (ρ : G →* GL (Fin d) K) (g h : G) (hρ : (ρ ⁅g, h⁆ : Matrix (Fin d) (Fin d) K) = -1) : Even d := by
  have h₁ : GeneralLinearGroup.det (ρ ⁅g, h⁆) = 1 := by
    rw [map_commutatorElement, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  have h₂ : ((GeneralLinearGroup.det (ρ ⁅g, h⁆) : Kˣ) : K) = (-1) ^ d := by
    rw [GeneralLinearGroup.val_det_apply, hρ, det_neg, det_one, mul_one, Fintype.card_fin]
  rw [h₁, Units.val_one] at h₂
  have hne : (-1 : K) ≠ 1 := by
    intro e
    apply hK
    linear_combination -e
  exact (neg_one_pow_eq_one_iff_even hne).mp h₂.symm

/-- **The twist of a fermion.** If `−1` is a sum of two squares in `R`, every representation of `SL(2, R)` over a field
of characteristic not `2` that sends `−1` to `−1` has even dimension. -/
theorem even_twist {R : Type*} [CommRing R] (a b : R) (h : a ^ 2 + b ^ 2 = -1) {K : Type*} [Field K]
    (hK : (2 : K) ≠ 0) {d : ℕ} (ρ : SpecialLinearGroup (Fin 2) R →* GL (Fin d) K)
    (hρ : ∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
      (ρ g : Matrix (Fin d) (Fin d) K) = -1) : Even d :=
  even_of_commutator hK ρ (S : SpecialLinearGroup (Fin 2) R) (Y a b h) (hρ _ (commutator_eq_neg_one a b h))

/-- In the rings of integers of `ℚ(√−d)` for `d = 1, 2, 3, 11, 19, 43, 67, 163`, written `ℤ[ω]` with `ω² = −1`, `−2`
or `ω − (1 + d)/4`, the number `−1` is a sum of two squares. -/
theorem neg_one_sq_add_sq :
    (ω : QuadraticAlgebra ℤ (-1) 0) ^ 2 + 0 ^ 2 = -1 ∧
      (1 : QuadraticAlgebra ℤ (-2) 0) ^ 2 + ω ^ 2 = -1 ∧
      (-1 + ω : QuadraticAlgebra ℤ (-1) 1) ^ 2 + ω ^ 2 = -1 ∧
      (-2 + ω : QuadraticAlgebra ℤ (-3) 1) ^ 2 + (1 + ω) ^ 2 = -1 ∧
      (-8 + 3 * ω : QuadraticAlgebra ℤ (-5) 1) ^ 2 + (5 + 3 * ω) ^ 2 = -1 ∧
      (-34 + 9 * ω : QuadraticAlgebra ℤ (-11) 1) ^ 2 + (25 + 9 * ω) ^ 2 = -1 ∧
      (-124 + 27 * ω : QuadraticAlgebra ℤ (-17) 1) ^ 2 + (97 + 27 * ω) ^ 2 = -1 ∧
      (-4316 + 627 * ω : QuadraticAlgebra ℤ (-41) 1) ^ 2 + (3689 + 627 * ω) ^ 2 = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp [sq]

/-- Every representation of `SL(2, R)` over `K` that sends `−1` to `−1` has even dimension. -/
def OnlyEvenTwists (R : Type*) [CommRing R] (K : Type*) [Field K] : Prop :=
  ∀ (d : ℕ) (ρ : SpecialLinearGroup (Fin 2) R →* GL (Fin d) K),
    (∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
      (ρ g : Matrix (Fin d) (Fin d) K) = -1) → Even d

/-- **Eight Bianchi universes.** For `O` the ring of integers of `ℚ(√−d)`, `d = 1, 2, 3, 11, 19, 43, 67, 163`, every
representation of `SL(2, O)` over a field of characteristic not `2` that sends `−1` to `−1` has even dimension. -/
theorem even_twist_eight {K : Type*} [Field K] (hK : (2 : K) ≠ 0) :
    OnlyEvenTwists (QuadraticAlgebra ℤ (-1) 0) K ∧ OnlyEvenTwists (QuadraticAlgebra ℤ (-2) 0) K ∧
      OnlyEvenTwists (QuadraticAlgebra ℤ (-1) 1) K ∧ OnlyEvenTwists (QuadraticAlgebra ℤ (-3) 1) K ∧
      OnlyEvenTwists (QuadraticAlgebra ℤ (-5) 1) K ∧ OnlyEvenTwists (QuadraticAlgebra ℤ (-11) 1) K ∧
      OnlyEvenTwists (QuadraticAlgebra ℤ (-17) 1) K ∧ OnlyEvenTwists (QuadraticAlgebra ℤ (-41) 1) K := by
  obtain ⟨h₁, h₂, h₃, h₁₁, h₁₉, h₄₃, h₆₇, h₁₆₃⟩ := neg_one_sq_add_sq
  exact ⟨fun _ ρ hρ => even_twist _ _ h₁ hK ρ hρ, fun _ ρ hρ => even_twist _ _ h₂ hK ρ hρ,
    fun _ ρ hρ => even_twist _ _ h₃ hK ρ hρ, fun _ ρ hρ => even_twist _ _ h₁₁ hK ρ hρ,
    fun _ ρ hρ => even_twist _ _ h₁₉ hK ρ hρ, fun _ ρ hρ => even_twist _ _ h₄₃ hK ρ hρ,
    fun _ ρ hρ => even_twist _ _ h₆₇ hK ρ hρ, fun _ ρ hρ => even_twist _ _ h₁₆₃ hK ρ hρ⟩

/-- **The ninth field.** In `ℤ/4`, `−1` is not a sum of two squares. The ring of integers of `ℚ(√−7)` maps onto `ℤ/4`
(`ω ↦ 2`, a root of `x² − x + 2`), so there `−1` is not a sum of two squares either. -/
theorem not_sq_add_sq_zmod_four : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 ≠ -1 := by
  decide

/-- The map of the ninth field onto `ℤ/4`: `2` is a root of `x² − x + 2` in `ℤ/4`. -/
theorem seven_onto_zmod_four : (2 : ZMod 4) ^ 2 = 2 - 2 := by
  decide

end LevelOneTwist
