/-
# At level one, fermions come in even numbers, except over `ℚ(√−7)`

Plain statement. In `SL(2, R)`, if `a² + b² = −1` then `−1` is the commutator `⁅S, Y⁆` of the half-turn
`S = [[0, −1], [1, 0]]` and `Y = [[a, b], [b, −a]]` (`commutator_eq_neg_one`). A representation of a group that sends
a commutator to `−1` has even dimension, since the determinant of a commutator is `1` and that of `−1` is `(−1)^d`
(`even_of_commutator`). So if `−1` is a sum of two squares in `R`, every representation `ρ` of `SL(2, R)` over a field
of characteristic not `2` with `ρ(−1) = −1` has even dimension (`even_twist`). In the rings of integers of eight of
the nine imaginary quadratic fields of class number one, `ℚ(√−d)` with `d = 1, 2, 3, 11, 19, 43, 67, 163`, `−1` is a
sum of two squares (`neg_one_sq_add_sq`), so the conclusion holds for `SL(2, O)` (`even_twist_eight`). The ninth field,
`ℚ(√−7)`, is the one in which `2` splits; there `−1` is not a sum of two squares even modulo `4`
(`not_sq_add_sq_zmod_four`), because `O` maps onto `ℤ/4`, and the conclusion fails. `SL(2, ℤ/4)` has a character of
order four that sends `−1` to the element of order two (`chi_mul`, `character`), so `SL(2, O)` has a representation of
dimension one sending `−1` to `−1` over any field with a square root of `−1` (`odd_twist_seven`,
`not_onlyEvenTwists_seven`). Over `ℂ`, of the nine fields exactly `ℚ(√−7)` admits a twist of odd dimension
(`twists_complex`).

Why it is here. A Bianchi universe of level one is `PSL(2, O)\ℍ³`, and a spinor field on it is a field on `ℍ³` that
transforms under the preimage `SL(2, O)` of the group. The element `−1` of `SL(2, O)` moves no point but acts as `−1`
on spinors, so a fermion needs a twist: a representation `ρ` of `SL(2, O)` on its internal space, by gauge and flavour
symmetries, with `ρ(−1) = −1`. The twist preserves each isotypic component of the gauge group's action, the fields of
one kind, so each kind occurs with even total dimension. For the gauge singlet `e^c` that dimension is the number of
generations. In these eight universes three generations cannot be fermion fields at level one; they need a level,
or the ninth field, where a single field can be twisted. That reading is not formalised here.

Sources. That a twist by a character cannot remove `−1` over `ℤ[i]` and `ℤ[ω]` is in
`scripts/arithmetic_universe/README.md` on the branch `arithmetic-universe`; that `−1` is a single commutator, the
even dimension and the reading for generations were checked for this file, as was the list of eight fields: for
`d ≡ 3 (mod 4)` the solutions come from `m² − d g² = −2` (`m = 1, 3, 13, 59, 221, 8005` and `g = 1, 1, 3, 9, 27, 627`
for `d = 3, 11, 19, 43, 67, 163`), which is solvable for primes `d ≡ 3 (mod 8)`. The character of `SL(2, ℤ/4)` was
found by computing its abelianisation, `ℤ/4`, and written down from the Bruhat decomposition for this file.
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

/-! ### The ninth field has a twist of dimension one

Over `ℚ(√−7)` the obstruction disappears. The ring of integers maps onto `ℤ/4`, and `SL(2, ℤ/4)` has a character of
order four that sends `−1` to the element of order two. -/

/-- The character of order four of `SL(2, ℤ/4)`, on the entries of `[[a, b], [c, d]]`. For a unit `c` (so `c⁻¹ = c`)
it comes from the Bruhat decomposition `[[a, b], [c, d]] = Tᵃᶜ [[0, −c], [c, 0]] Tᵈᶜ`, with `T = [[1, 1], [0, 1]]`
sent to `1` and `[[0, −c], [c, 0]]` to `c`; for a unit `b` likewise with the lower unipotents. The remaining
matrices are `1` modulo `2`. -/
def chi (a b c d : ZMod 4) : ZMod 4 :=
  if c * c = 1 then c * (a + d + 1) else if b * b = 1 then -b * (a + d + 1) else a - 1 + b + c

/-- `chi` is multiplicative, checked on all pairs of matrices of determinant `1` over `ℤ/4`. -/
theorem chi_mul : ∀ a b c d : ZMod 4, a * d - b * c = 1 → ∀ e f g h : ZMod 4, e * h - f * g = 1 →
    chi (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) = chi a b c d + chi e f g h := by
  decide +kernel

/-- The entries of a matrix in `SL(2, R)` satisfy `ad − bc = 1`. -/
lemma det_entries {R : Type*} [CommRing R] (g : SpecialLinearGroup (Fin 2) R) :
    (g : Matrix (Fin 2) (Fin 2) R) 0 0 * (g : Matrix (Fin 2) (Fin 2) R) 1 1 -
      (g : Matrix (Fin 2) (Fin 2) R) 0 1 * (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 1 := by
  rw [← det_fin_two]
  exact g.2

/-- The character of order four of `SL(2, ℤ/4)`. -/
def character : SpecialLinearGroup (Fin 2) (ZMod 4) →* Multiplicative (ZMod 4) where
  toFun g := Multiplicative.ofAdd (chi ((g : Matrix (Fin 2) (Fin 2) (ZMod 4)) 0 0)
    ((g : Matrix (Fin 2) (Fin 2) (ZMod 4)) 0 1) ((g : Matrix (Fin 2) (Fin 2) (ZMod 4)) 1 0)
    ((g : Matrix (Fin 2) (Fin 2) (ZMod 4)) 1 1))
  map_one' := by decide
  map_mul' g h := by
    rw [← ofAdd_add, ← chi_mul _ _ _ _ (det_entries g) _ _ _ _ (det_entries h)]
    simp [mul_apply, Fin.sum_univ_two]

/-- The ring of integers `ℤ[ω]` of `ℚ(√−7)`, `ω² = ω − 2`, maps onto `ℤ/4` by `ω ↦ 2`. -/
def toZModFour : QuadraticAlgebra ℤ (-2) 1 →ₐ[ℤ] ZMod 4 :=
  QuadraticAlgebra.lift ⟨2, by decide⟩

/-- The character of `SL(2, O)`, `O` the ring of integers of `ℚ(√−7)`: reduce by `ω ↦ 2` and apply `character`. -/
def characterSeven : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1) →* Multiplicative (ZMod 4) :=
  character.comp (SpecialLinearGroup.map toZModFour.toRingHom)

/-- `characterSeven` sends `−1` to the element of order two. -/
theorem characterSeven_neg_one (g : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1))
    (hg : (g : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ (-2) 1)) = -1) :
    characterSeven g = Multiplicative.ofAdd 2 := by
  have hm : ((SpecialLinearGroup.map toZModFour.toRingHom g : SpecialLinearGroup (Fin 2) (ZMod 4)) :
      Matrix (Fin 2) (Fin 2) (ZMod 4)) = -1 := by
    rw [SpecialLinearGroup.map_apply_coe, hg, map_neg, map_one]
  simp only [characterSeven, character, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, hm]
  decide

/-- **The ninth field has a twist of dimension one.** Let `O = ℤ[ω]`, `ω² = ω − 2`, be the ring of integers of
`ℚ(√−7)`, and `K` a field with a square root `i` of `−1`. Then `g ↦ i^χ(g)`, with `χ` the character of order four
through `ℤ/4`, is a representation of `SL(2, O)` of dimension one that sends `−1` to `−1`. -/
theorem odd_twist_seven {K : Type*} [Field K] (i : K) (hi : i ^ 2 = -1) :
    ∃ ρ : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1) →* GL (Fin 1) K,
      ∀ g : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1),
        (g : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ (-2) 1)) = -1 → (ρ g : Matrix (Fin 1) (Fin 1) K) = -1 := by
  have hi0 : i ≠ 0 := by
    rintro rfl
    have h1 : (1 : K) = 0 := by linear_combination hi
    exact one_ne_zero h1
  let u : Kˣ := Units.mk0 i hi0
  have hu4 : u ^ 4 = 1 := by
    ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hi]
    norm_num
  let ψ : Multiplicative (ZMod 4) →* Kˣ :=
    { toFun := fun k => u ^ (Multiplicative.toAdd k).val
      map_one' := by simp
      map_mul' := fun x y => by
        rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ hu4, pow_add] }
  refine ⟨(Units.map (Matrix.scalar (Fin 1) : K →+* Matrix (Fin 1) (Fin 1) K).toMonoidHom).comp
    (ψ.comp characterSeven), fun g hg => ?_⟩
  have h2 : (ψ (Multiplicative.ofAdd 2) : K) = -1 := by
    show ((u ^ (2 : ZMod 4).val : Kˣ) : K) = -1
    rw [show (2 : ZMod 4).val = 2 from rfl, Units.val_pow_eq_pow_val, Units.val_mk0, hi]
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, characterSeven_neg_one g hg, Units.coe_map]
  show Matrix.scalar (Fin 1) ((ψ (Multiplicative.ofAdd 2) : Kˣ) : K) = -1
  rw [h2, map_neg, map_one]

/-- **Odd twists over the ninth field.** Over `ℚ(√−7)` there is a twist of odd dimension, over any field with a square
root of `−1`. -/
theorem not_onlyEvenTwists_seven {K : Type*} [Field K] (i : K) (hi : i ^ 2 = -1) :
    ¬ OnlyEvenTwists (QuadraticAlgebra ℤ (-2) 1) K := fun h => by
  obtain ⟨ρ, hρ⟩ := odd_twist_seven i hi
  exact Nat.not_even_one (h 1 ρ hρ)

/-- **Exactly one of the nine.** Over `ℂ`, every twist of `SL(2, O)` has even dimension for the rings of integers of
`ℚ(√−d)`, `d = 1, 2, 3, 11, 19, 43, 67, 163`, and not for that of `ℚ(√−7)`. -/
theorem twists_complex :
    (OnlyEvenTwists (QuadraticAlgebra ℤ (-1) 0) ℂ ∧ OnlyEvenTwists (QuadraticAlgebra ℤ (-2) 0) ℂ ∧
      OnlyEvenTwists (QuadraticAlgebra ℤ (-1) 1) ℂ ∧ OnlyEvenTwists (QuadraticAlgebra ℤ (-3) 1) ℂ ∧
      OnlyEvenTwists (QuadraticAlgebra ℤ (-5) 1) ℂ ∧ OnlyEvenTwists (QuadraticAlgebra ℤ (-11) 1) ℂ ∧
      OnlyEvenTwists (QuadraticAlgebra ℤ (-17) 1) ℂ ∧ OnlyEvenTwists (QuadraticAlgebra ℤ (-41) 1) ℂ) ∧
      ¬ OnlyEvenTwists (QuadraticAlgebra ℤ (-2) 1) ℂ :=
  ⟨even_twist_eight two_ne_zero, not_onlyEvenTwists_seven Complex.I Complex.I_sq⟩

end LevelOneTwist
