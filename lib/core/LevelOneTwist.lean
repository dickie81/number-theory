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
`not_onlyEvenTwists_seven`); the same holds for any ring that maps to `ℤ/4` (`odd_twist_of_ringHom`). Over `ℂ`, of
the nine fields exactly `ℚ(√−7)` admits a twist of odd dimension (`twists_complex`). Without a square root of `−1` in
the field of coefficients every twist has even dimension, over any ring, because `−1 = S²` and so `det ρ(S)² = (−1)^d`
(`even_twist_of_not_square`); over `ℚ(√−7)` a twist of odd dimension over `K` exists exactly when `−1` is a square in
`K` (`odd_twist_seven_iff`). For the finite groups `SL(2, ℤ/N)`, twists over a field of characteristic not `2` have
even dimension when `N` is prime (`even_twist_zmod_prime`, since `−1` is a sum of two squares modulo a prime), while
for `4 ∣ N`, over a field with a square root of `−1`, the character through `ℤ/N → ℤ/4` is a twist of dimension one
(`odd_twist_of_ringHom`), so not every twist is even (`not_onlyEvenTwists_zmod`). Since `(det ρ(S))² = −1` for a
twist of odd dimension, every bilinear form invariant under `ρ(S)` is singular (`det_eq_zero_of_odd_twist`).
On the subgroup `SL(2, ℤ)` of `SL(2, O)` for `ℚ(√−7)`, the map `ω ↦ 2` is reduction modulo `4`
(`comp_map_toZModFour_intCast`), which maps `SL(2, ℤ)` onto `SL(2, ℤ/4)` (`map_intCast_zmod_four_surjective`, from
integer lifts of the 48 elements, `liftsFour_spec`); so a representation of `SL(2, O)` through `SL(2, ℤ/4)` has the
same image on `SL(2, ℤ)` (`range_restrict_intCast`), and the character of order four is `1` on `S` and on
`T = [[1, 1], [0, 1]]` (`characterSeven_S_T`). Since `(ST)³ = S²` (`ST_cube`), a homomorphism to a commutative group
that kills `T` kills `−1` (`map_neg_one_of_map_T`), so a twist of dimension one never fixes `T`
(`twist_one_T_ne_one`). Over `ℚ(√−7)` neither does a twist of dimension two in which `ρ(T)` has finite order,
congruence or not (`twist_two_T_seven_int`): with `ω² = ω − 2` and `U = [[1, ω], [0, 1]]`, `W = S T U⁻¹ S U`
has trace `0`, so `W² = −1` (`seven_relation`) and `(det ρ(T))² = 1` (`det_twist_two_T_sq`), and over a field
of characteristic zero, if `A² = −1`, `(AB)³ = −1`, `B` has finite order and `(det B)² = 1`, then `B` fixes no
nonzero vector (`fixed_eq_zero_of_det_sq`). A triplet of `S₄′`, induced from a character of the matrices
with `c` even, is a twist of `SL(2, O)` in which every translation fixes `(0, 1, i)`
(`tripletSeven_translation`), so in the ninth universe three is the least dimension of a twist with a
vector fixed by every translation (`least_ringing_seven`), and of the nine universes it is the only one with such a
twist of dimension three (`rings_three_only_seven`).
If a representation sends `⁅g, h⁆` to `−1`, then `ρ(g)` is conjugate to `−ρ(g)` and has trace
zero (`trace_eq_zero_of_commutator`); so where `−1` is a sum of two squares every twist sends `S` to a matrix of trace
zero (`trace_twist_S_eq_zero`, `tracelessTwists_eight`). If `M² = −1` and `i² = −1`, then `i · tr M = d − 2n`, with
`n` the rank of the idempotent `(1 − iM)/2` (`I_mul_trace_eq`); so over a field of characteristic zero a twist of odd
dimension sends `S` to a matrix of nonzero trace (`trace_ne_zero_of_odd_twist`, `not_tracelessTwists_seven`), and for
five twists of one odd dimension, `i` times the sum of the traces of `S` weighted `6, 3, 3, 2, 1` is an odd integer
(`weighted_trace_odd`). A bilinear form `B` with `Mᵀ B M = B` vanishes on the eigenspace of `i`, of dimension `n`, and
on that of `−i`, of dimension `d − n`, so it pairs the two and has rank at most `2 min(n, d − n)`
(`rank_le_of_invariant_form`, and `rank_le_of_twist` for `M = ρ(S)`), at most `2` for a twist of dimension three
(`rank_le_two_of_triplet`). Jordan's totient `J₂(N) = N² ∏_{p ∣ N} (1 − 1/p²)` (`jordanTwo`) is a
multiple of `8` when an odd prime divides `N` (`eight_dvd_jordanTwo`), and `J₂(2^e) = 3 · 4^(e − 1)`
(`jordanTwo_prime_pow`); so for `N ≥ 3`, `J₂(N)/4` is odd exactly when `N = 4` (`odd_jordanTwo_div_four_iff`), and it is
`2`, `3` and `6` for `N = 3, 4, 5` (`jordanTwo_div_four_three_four_five`).
The half-turn `S` and `Y` of `commutator_eq_neg_one` are also a quaternion pair, `S² = Y² = −1` and `SY = −YS`
(`quaternion_pair_of_sq_add_sq`); modulo `4` there is no quaternion pair (`no_quaternion_pair_zmod_four`), so there is
none over `ℚ(√−7)` (`no_quaternion_pair_seven`), and of the nine rings exactly that one has none (`quaternion_pairs`):
there `PSL(2, O)` has no Klein four-group and no tetrahedral group.

Why it is here. A Bianchi universe of level one is `PSL(2, O)\ℍ³`, and a spinor field on it is a field on `ℍ³` that
transforms under the preimage `SL(2, O)` of the group. The element `−1` of `SL(2, O)` moves no point but acts as `−1`
on spinors, so a fermion needs a twist: a representation `ρ` of `SL(2, O)` on its internal space, by gauge and flavour
symmetries, with `ρ(−1) = −1`. The twist preserves each isotypic component of the gauge group's action, the fields of
one kind, so each kind occurs with even total dimension. For the gauge singlet `e^c` that dimension is the number of
generations. In these eight universes three generations cannot be fermion fields at level one; they need a smaller
group than `SL(2, O)`, a level, or the ninth field, where a single field can be twisted. In modular flavour symmetry
the modular forms of odd weight `k` for `Γ(N)` carry a representation of `SL(2, ℤ/N)` sending `−1` to
`(−1)^k = −1`, a twist in this sense, so for odd prime `N` they come in multiplets of even dimension. A multiplet of
odd dimension, such as the weight-one triplet of `S₄′ = SL(2, ℤ/4)` in that literature, needs `4 ∣ N`, since `−1` is a
sum of two squares modulo every `N` with `4 ∤ N`. A Majorana mass that respects a twist of odd dimension is singular,
so a family of odd size has no such mass of full rank; it pairs the fermions on which `S` acts by `i` with those on
which it acts by `−i`, so at least `|i · tr ρ(S)|` of them stay massless, one at least in a triplet. The modular group `SL(2, ℤ)` sits in `SL(2, O)` for
`ℚ(√−7)`, and on it the twists through `SL(2, ℤ/4)` are those of `Γ′₄ = SL(2, ℤ)/Γ(4)`, with the same images; the
twist of dimension one sends `S` and `T` to `i`, as does the multiplier of `η⁶` in weight `3`. The translation `T`
fixes the cusp and rotates nothing, so a twist has a channel of continuous spectrum there only if `ρ(T)` fixes a
vector; a twist of dimension one never does, so a single generation never rings. Restricted to the group `⟨S⟩` of
order four, in which `S² = −1`, a twist gives each fermion a charge in `ℤ/4` whose square is fermion parity, the
symmetry type `(Spin × ℤ₄)/ℤ₂`; its anomaly in four dimensions lies in `ℤ/16` and is the number of Weyl fermions on
which `S` acts by `i` minus the number on which it acts by `−i`, which on a twist is `−i · tr ρ(S)`. In eight
universes that count vanishes for each kind separately. In the ninth, each kind with an odd number of generations adds
an odd number, so the fifteen Weyl fermions of a generation of the Standard Model, in an odd number of generations,
give an odd total, never a multiple of `16`; if the twist is gauged and nothing else cancels the anomaly, a further
sector with an odd count is needed, which a gapped sector that keeps the symmetry cannot supply: more fermions,
right-handed neutrinos for instance. The anomaly belongs to the field theory with this symmetry, not to the orbifold.
On the modular curve `X(N)`, `N ≥ 3`, forms of weight one are the sections of a bundle `ω` with `ω² = K(C)`, `C` the
cusps: a spinor bundle coupled to half a flux quantum at each cusp, whose Dirac operator has index `c/2`, half the
number of cusps, which is `J₂(N)/4`. Read as generations, these zero modes number `3` only at `N = 4`, the level to which
the least level of `ℚ(√−7)` restricts on the modular plane; there they are the triplet of `S₄′` of weight one. These readings, the count of cusps, the bundle `ω` and its index, the multiplier of `η⁶`, the criterion for continuous spectrum, the anomaly and its count, and the step
from prime `N` to every `N` with `4 ∤ N` are not formalised here.

Sources. That a twist by a character cannot remove `−1` over `ℤ[i]` and `ℤ[ω]` is in
`scripts/arithmetic_universe/README.md` on the branch `arithmetic-universe`; that `−1` is a single commutator, the
even dimension and the reading for generations were checked for this file, as was the list of eight fields: for
`d ≡ 3 (mod 4)` the solutions come from `m² − d g² = −2` (`m = 1, 3, 13, 59, 221, 8005` and `g = 1, 1, 3, 9, 27, 627`
for `d = 3, 11, 19, 43, 67, 163`), which is solvable for primes `d ≡ 3 (mod 8)`. The character of `SL(2, ℤ/4)` was
found by computing its abelianisation, `ℤ/4`, and written down from the Bruhat decomposition for this file. That an
invariant mass pairs the charges `1` and `−1` into Dirac pairs and leaves `|n₊ − n₋|` massless is the counting rule of
Leung and Petcov (Phys. Lett. B 125 (1983) 461, as cited by Granelli et al., arXiv:2505.21405); the rank bound here is
its form for any invariant matrix.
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

/-- Through a ring map `f : R → ℤ/4`, `character` sends `−1` to the element of order two. -/
theorem character_map_neg_one {R : Type*} [CommRing R] (f : R →+* ZMod 4) (g : SpecialLinearGroup (Fin 2) R)
    (hg : (g : Matrix (Fin 2) (Fin 2) R) = -1) :
    character (SpecialLinearGroup.map f g) = Multiplicative.ofAdd 2 := by
  have hm : ((SpecialLinearGroup.map f g : SpecialLinearGroup (Fin 2) (ZMod 4)) :
      Matrix (Fin 2) (Fin 2) (ZMod 4)) = -1 := by
    rw [SpecialLinearGroup.map_apply_coe, hg, map_neg, map_one]
  simp only [character, MonoidHom.coe_mk, OneHom.coe_mk, hm]
  decide

/-- **A twist of dimension one through `ℤ/4`.** If `R` maps to `ℤ/4` and `K` is a field with a square root `i` of
`−1`, then `g ↦ i^χ(g)`, with `χ` the character of order four, is a representation of `SL(2, R)` of dimension one
that sends `−1` to `−1`. -/
theorem odd_twist_of_ringHom {R : Type*} [CommRing R] (f : R →+* ZMod 4) {K : Type*} [Field K] (i : K)
    (hi : i ^ 2 = -1) :
    ∃ ρ : SpecialLinearGroup (Fin 2) R →* GL (Fin 1) K,
      ∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
        (ρ g : Matrix (Fin 1) (Fin 1) K) = -1 := by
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
    (ψ.comp (character.comp (SpecialLinearGroup.map f))), fun g hg => ?_⟩
  have h2 : (ψ (Multiplicative.ofAdd 2) : K) = -1 := by
    show ((u ^ (2 : ZMod 4).val : Kˣ) : K) = -1
    rw [show (2 : ZMod 4).val = 2 from rfl, Units.val_pow_eq_pow_val, Units.val_mk0, hi]
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, character_map_neg_one f g hg,
    Units.coe_map]
  show Matrix.scalar (Fin 1) ((ψ (Multiplicative.ofAdd 2) : Kˣ) : K) = -1
  rw [h2, map_neg, map_one]

/-- If `R` maps to `ℤ/4` and `K` has a square root of `−1`, then `SL(2, R)` has a twist of odd dimension over `K`. -/
theorem not_onlyEvenTwists_of_ringHom {R : Type*} [CommRing R] (f : R →+* ZMod 4) {K : Type*} [Field K] (i : K)
    (hi : i ^ 2 = -1) : ¬ OnlyEvenTwists R K := fun h => by
  obtain ⟨ρ, hρ⟩ := odd_twist_of_ringHom f i hi
  exact Nat.not_even_one (h 1 ρ hρ)

/-- The ring of integers `ℤ[ω]` of `ℚ(√−7)`, `ω² = ω − 2`, maps onto `ℤ/4` by `ω ↦ 2`. -/
def toZModFour : QuadraticAlgebra ℤ (-2) 1 →ₐ[ℤ] ZMod 4 :=
  QuadraticAlgebra.lift ⟨2, by decide⟩

/-- The character of `SL(2, O)`, `O` the ring of integers of `ℚ(√−7)`: reduce by `ω ↦ 2` and apply `character`. -/
def characterSeven : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1) →* Multiplicative (ZMod 4) :=
  character.comp (SpecialLinearGroup.map toZModFour.toRingHom)

/-- `characterSeven` sends `−1` to the element of order two. -/
theorem characterSeven_neg_one (g : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1))
    (hg : (g : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ (-2) 1)) = -1) :
    characterSeven g = Multiplicative.ofAdd 2 :=
  character_map_neg_one toZModFour.toRingHom g hg

/-- **The ninth field has a twist of dimension one.** Let `O = ℤ[ω]`, `ω² = ω − 2`, be the ring of integers of
`ℚ(√−7)`, and `K` a field with a square root `i` of `−1`. Then `g ↦ i^χ(g)`, with `χ` the character of order four
through `ℤ/4`, is a representation of `SL(2, O)` of dimension one that sends `−1` to `−1`. -/
theorem odd_twist_seven {K : Type*} [Field K] (i : K) (hi : i ^ 2 = -1) :
    ∃ ρ : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1) →* GL (Fin 1) K,
      ∀ g : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1),
        (g : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ (-2) 1)) = -1 → (ρ g : Matrix (Fin 1) (Fin 1) K) = -1 :=
  odd_twist_of_ringHom toZModFour.toRingHom i hi

/-- **Odd twists over the ninth field.** Over `ℚ(√−7)` there is a twist of odd dimension, over any field with a square
root of `−1`. -/
theorem not_onlyEvenTwists_seven {K : Type*} [Field K] (i : K) (hi : i ^ 2 = -1) :
    ¬ OnlyEvenTwists (QuadraticAlgebra ℤ (-2) 1) K :=
  not_onlyEvenTwists_of_ringHom toZModFour.toRingHom i hi

/-- **Exactly one of the nine.** Over `ℂ`, every twist of `SL(2, O)` has even dimension for the rings of integers of
`ℚ(√−d)`, `d = 1, 2, 3, 11, 19, 43, 67, 163`, and not for that of `ℚ(√−7)`. -/
theorem twists_complex :
    (OnlyEvenTwists (QuadraticAlgebra ℤ (-1) 0) ℂ ∧ OnlyEvenTwists (QuadraticAlgebra ℤ (-2) 0) ℂ ∧
      OnlyEvenTwists (QuadraticAlgebra ℤ (-1) 1) ℂ ∧ OnlyEvenTwists (QuadraticAlgebra ℤ (-3) 1) ℂ ∧
      OnlyEvenTwists (QuadraticAlgebra ℤ (-5) 1) ℂ ∧ OnlyEvenTwists (QuadraticAlgebra ℤ (-11) 1) ℂ ∧
      OnlyEvenTwists (QuadraticAlgebra ℤ (-17) 1) ℂ ∧ OnlyEvenTwists (QuadraticAlgebra ℤ (-41) 1) ℂ) ∧
      ¬ OnlyEvenTwists (QuadraticAlgebra ℤ (-2) 1) ℂ :=
  ⟨even_twist_eight two_ne_zero, not_onlyEvenTwists_seven Complex.I Complex.I_sq⟩

/-! ### Twists without a square root of `−1`, and the finite modular groups -/

/-- `S² = −1` in `SL(2, R)`. -/
lemma coe_S_sq {R : Type*} [CommRing R] :
    (((S : SpecialLinearGroup (Fin 2) R) ^ 2 : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = -1 := by
  change (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) R) ^ 2 = -1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Twists without `√−1` have even dimension.** If `−1` is not a square in `K`, for instance `K = ℝ`, then for every
`R` each representation of `SL(2, R)` over `K` that sends `−1` to `−1` has even dimension: `−1 = S²`, so
`(−1)^d = det ρ(−1) = (det ρ(S))²`. -/
theorem even_twist_of_not_square {R : Type*} [CommRing R] {K : Type*} [Field K] (hK : ∀ x : K, x ^ 2 ≠ -1) :
    OnlyEvenTwists R K := by
  intro d ρ hρ
  have h1 : (ρ (S ^ 2) : Matrix (Fin d) (Fin d) K) = -1 := hρ _ coe_S_sq
  have h2 : ((GeneralLinearGroup.det (ρ (S ^ 2)) : Kˣ) : K) = (-1) ^ d := by
    rw [GeneralLinearGroup.val_det_apply, h1, det_neg, det_one, mul_one, Fintype.card_fin]
  rw [map_pow, map_pow, Units.val_pow_eq_pow_val] at h2
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at h2
  exact hK _ h2

/-- **The ninth field, exactly.** Over `ℚ(√−7)` there is a twist of odd dimension over `K` if and only if `−1` is a
square in `K`. -/
theorem odd_twist_seven_iff {K : Type*} [Field K] :
    ¬ OnlyEvenTwists (QuadraticAlgebra ℤ (-2) 1) K ↔ ∃ i : K, i ^ 2 = -1 := by
  refine ⟨fun h => ?_, fun ⟨i, hi⟩ => not_onlyEvenTwists_seven i hi⟩
  by_contra hne
  exact h (even_twist_of_not_square fun x hx => hne ⟨x, hx⟩)

/-- **The finite modular groups `SL(2, ℤ/p)`.** For a prime `p`, every representation of `SL(2, ℤ/p)` over a field
of characteristic not `2` that sends `−1` to `−1` has even dimension, since `−1` is a sum of two squares in `ℤ/p`. -/
theorem even_twist_zmod_prime (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] (hK : (2 : K) ≠ 0) :
    OnlyEvenTwists (ZMod p) K := by
  obtain ⟨a, b, h⟩ := ZMod.sq_add_sq p (-1)
  exact fun _ ρ hρ => even_twist a b h hK ρ hρ

/-- **The finite modular groups `SL(2, ℤ/N)` with `4 ∣ N`** have a twist of odd dimension over any field with a
square root of `−1`; the proof gives one of dimension one, through `ℤ/4`. -/
theorem not_onlyEvenTwists_zmod {N : ℕ} (hN : 4 ∣ N) {K : Type*} [Field K] (i : K) (hi : i ^ 2 = -1) :
    ¬ OnlyEvenTwists (ZMod N) K :=
  not_onlyEvenTwists_of_ringHom (ZMod.castHom hN (ZMod 4)) i hi

/-! ### An odd twist has no nondegenerate invariant bilinear form -/

/-- **No Majorana mass of full rank for an odd family.** If `ρ` is a twist of odd dimension over a field of
characteristic not `2`, every matrix `B` with `ρ(S)ᵀ B ρ(S) = B` is singular, because `(det ρ(S))² = det ρ(−1) = −1`.
On a family of left-handed Weyl fermions with twist `ρ`, such a `B` is a Majorana mass that respects the twist. -/
theorem det_eq_zero_of_odd_twist {R : Type*} [CommRing R] {K : Type*} [Field K] (hK : (2 : K) ≠ 0) {d : ℕ}
    (hd : Odd d) (ρ : SpecialLinearGroup (Fin 2) R →* GL (Fin d) K)
    (hρ : ∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
      (ρ g : Matrix (Fin d) (Fin d) K) = -1)
    (B : Matrix (Fin d) (Fin d) K)
    (hB : (ρ S : Matrix (Fin d) (Fin d) K)ᵀ * B * (ρ S : Matrix (Fin d) (Fin d) K) = B) : B.det = 0 := by
  have h2 : (ρ S : Matrix (Fin d) (Fin d) K).det ^ 2 = -1 := by
    have h := congrArg Matrix.det (hρ _ (coe_S_sq (R := R)))
    rw [det_neg, det_one, mul_one, Fintype.card_fin, hd.neg_one_pow, map_pow, Units.val_pow_eq_pow_val,
      det_pow] at h
    exact h
  have h3 := congrArg Matrix.det hB
  rw [det_mul, det_mul, det_transpose] at h3
  have h4 : (2 : K) * B.det = 0 := by linear_combination (-1 : K) * h3 + B.det * h2
  exact (mul_eq_zero.mp h4).resolve_left hK

/-! ### The modular group inside

`SL(2, ℤ)` sits in `SL(2, O)` for `O = ℤ[ω]`, and the composite `ℤ → O → ℤ/4` is reduction modulo `4`. So every
representation of `SL(2, O)` that factors through `ω ↦ 2` restricts to `SL(2, ℤ)` through reduction modulo `4`
(`comp_map_toZModFour_intCast`), and since reduction modulo `4` maps `SL(2, ℤ)` onto `SL(2, ℤ/4)`
(`map_intCast_zmod_four_surjective`, from the integer lifts in `liftsFour`), the restriction has the same image
(`range_restrict_intCast`). On `S` and `T` the character of order four takes the value `1` (`characterSeven_S_T`). -/

/-- Integer matrices `(a, b, c, d)` of determinant `1`, one over each of the 48 elements of `SL(2, ℤ/4)`. -/
def liftsFour : List (ℤ × ℤ × ℤ × ℤ) :=
  [(0, 1, -1, 0), (0, 1, -1, 1), (0, 1, -1, -2), (0, 1, -1, -1), (0, -1, 1, 0), (0, -1, 1, 1), (0, -1, 1, -2),
   (0, -1, 1, -1), (1, 0, 0, 1), (1, 0, 1, 1), (1, 0, -2, 1), (1, 0, -1, 1), (1, 1, 0, 1), (1, 1, 1, 2),
   (1, 1, -2, -1), (1, 1, -1, 0), (1, -2, 0, 1), (1, -2, 1, -1), (-3, -2, 2, 1), (1, 2, -1, -1), (1, -1, 0, 1),
   (1, -1, 1, 0), (1, -1, 2, -1), (1, -1, -1, 2), (2, 1, 1, 1), (-2, 1, 1, -1), (-2, 1, -1, 0), (-2, -3, -1, -2),
   (-2, -1, 1, 0), (-2, -1, -3, -2), (2, -1, -1, 1), (-2, -1, -1, -1), (-1, 0, 0, -1), (-1, 0, 1, -1),
   (-1, 0, -2, -1), (-1, 0, -1, -1), (-1, 1, 0, -1), (-1, 1, 1, -2), (-1, 1, -2, 1), (-1, 1, -1, 0), (-1, -2, 0, -1),
   (-1, -2, 1, 1), (-1, -2, 2, 3), (-1, 2, -1, 1), (-1, -1, 0, -1), (-1, -1, 1, 0), (-1, -1, 2, 1), (-1, -1, -1, -2)]

/-- **Integer lifts for `SL(2, ℤ/4)`.** Every matrix of determinant `1` over `ℤ/4` is the reduction of one in
`liftsFour`. -/
theorem liftsFour_spec : ∀ a b c d : ZMod 4, a * d - b * c = 1 →
    ∃ t ∈ liftsFour, t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 1 ∧ ((t.1 : ℤ) : ZMod 4) = a ∧
      ((t.2.1 : ℤ) : ZMod 4) = b ∧ ((t.2.2.1 : ℤ) : ZMod 4) = c ∧ ((t.2.2.2 : ℤ) : ZMod 4) = d := by
  decide +kernel

/-- **Reduction modulo `4` maps `SL(2, ℤ)` onto `SL(2, ℤ/4)`.** -/
theorem map_intCast_zmod_four_surjective :
    Function.Surjective (SpecialLinearGroup.map (Int.castRingHom (ZMod 4)) :
      SpecialLinearGroup (Fin 2) ℤ →* SpecialLinearGroup (Fin 2) (ZMod 4)) := by
  intro g
  obtain ⟨⟨A, B, C, D⟩, -, hdet, ha, hb, hc, hd⟩ := liftsFour_spec _ _ _ _ (det_entries g)
  dsimp only at hdet ha hb hc hd
  refine ⟨⟨!![A, B; C, D], by rw [det_fin_two_of]; exact hdet⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd

/-- **The twists of the ninth field restrict to `SL(2, ℤ)` through reduction modulo `4`.** For a homomorphism `ρ`
out of `SL(2, ℤ/4)`, the representation `ρ ∘ (ω ↦ 2)` of `SL(2, O)` restricted to `SL(2, ℤ)` is `ρ` composed with
reduction modulo `4`. -/
theorem comp_map_toZModFour_intCast {M : Type*} [Monoid M] (ρ : SpecialLinearGroup (Fin 2) (ZMod 4) →* M) :
    (ρ.comp (SpecialLinearGroup.map toZModFour.toRingHom)).comp
        (SpecialLinearGroup.map (Int.castRingHom (QuadraticAlgebra ℤ (-2) 1))) =
      ρ.comp (SpecialLinearGroup.map (Int.castRingHom (ZMod 4))) := by
  ext g : 1
  simp only [MonoidHom.comp_apply]
  congr 1
  ext i j
  simp [SpecialLinearGroup.map_apply_coe]

/-- **The restriction to `SL(2, ℤ)` has the same image.** For a homomorphism `ρ` out of `SL(2, ℤ/4)`, the
representation `ρ ∘ (ω ↦ 2)` of `SL(2, O)` and its restriction to `SL(2, ℤ)` have the same image as `ρ`. -/
theorem range_restrict_intCast {G : Type*} [Group G] (ρ : SpecialLinearGroup (Fin 2) (ZMod 4) →* G) :
    ((ρ.comp (SpecialLinearGroup.map toZModFour.toRingHom)).comp
        (SpecialLinearGroup.map (Int.castRingHom (QuadraticAlgebra ℤ (-2) 1)))).range = ρ.range := by
  rw [comp_map_toZModFour_intCast, MonoidHom.range_comp,
    MonoidHom.range_eq_top.mpr map_intCast_zmod_four_surjective, ← MonoidHom.range_eq_map]

/-- **The character on the modular group's generators.** On `S = [[0, −1], [1, 0]]` and `T = [[1, 1], [0, 1]]` in
`SL(2, ℤ)`, `characterSeven` takes the value `1`, a generator of `ℤ/4`. -/
theorem characterSeven_S_T :
    characterSeven (SpecialLinearGroup.map (Int.castRingHom (QuadraticAlgebra ℤ (-2) 1)) ModularGroup.S) =
        Multiplicative.ofAdd 1 ∧
      characterSeven (SpecialLinearGroup.map (Int.castRingHom (QuadraticAlgebra ℤ (-2) 1)) ModularGroup.T) =
        Multiplicative.ofAdd 1 := by
  have h := comp_map_toZModFour_intCast character
  have hS : SpecialLinearGroup.map (Int.castRingHom (ZMod 4)) ModularGroup.S =
      ⟨!![0, -1; 1, 0], by decide⟩ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_S]
  have hT : SpecialLinearGroup.map (Int.castRingHom (ZMod 4)) ModularGroup.T =
      ⟨!![1, 1; 0, 1], by decide⟩ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T]
  refine ⟨?_, ?_⟩
  · have := congrArg (fun φ => φ ModularGroup.S) h
    simp only [MonoidHom.comp_apply] at this
    rw [characterSeven, MonoidHom.comp_apply, this, hS]
    decide
  · have := congrArg (fun φ => φ ModularGroup.T) h
    simp only [MonoidHom.comp_apply] at this
    rw [characterSeven, MonoidHom.comp_apply, this, hT]
    decide

/-! ### One generation never rings

The translation `T = [[1, 1], [0, 1]]` fixes the cusp at `∞` and rotates nothing, so a twist has a channel of
continuous spectrum there only if `ρ(T)` fixes a vector. In `SL(2, R)`, `(ST)³ = S²` (`ST_cube`), so a homomorphism to
a commutative group that kills `T` kills `S` and hence `−1 = S²` (`map_neg_one_of_map_T`). A twist of dimension one
therefore never fixes `T` (`twist_one_T_ne_one`). -/

/-- The translation `T = [[1, 1], [0, 1]]`. -/
def T {R : Type*} [CommRing R] : SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, 1; 0, 1], by simp [det_fin_two_of]⟩

/-- `(ST)³ = S²` in `SL(2, R)`. -/
lemma ST_cube {R : Type*} [CommRing R] :
    ((S : SpecialLinearGroup (Fin 2) R) * T) ^ 3 = S ^ 2 := by
  apply Subtype.ext
  change ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) R) * !![1, 1; 0, 1]) ^ 3 = (!![0, -1; 1, 0]) ^ 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

/-- **A character that kills `T` kills `−1`.** For a homomorphism `ψ` from `SL(2, R)` to a commutative group with
`ψ(T) = 1`, `(ST)³ = S²` gives `ψ(S)³ = ψ(S)²`, so `ψ(S) = 1` and `ψ(−1) = ψ(S)² = 1`. -/
theorem map_neg_one_of_map_T {R : Type*} [CommRing R] {M : Type*} [CommGroup M]
    (ψ : SpecialLinearGroup (Fin 2) R →* M) (hT : ψ T = 1) (g : SpecialLinearGroup (Fin 2) R)
    (hg : (g : Matrix (Fin 2) (Fin 2) R) = -1) : ψ g = 1 := by
  have hgS : g = S ^ 2 := Subtype.ext (hg.trans coe_S_sq.symm)
  have h := congrArg ψ (ST_cube (R := R))
  rw [map_pow, map_pow, map_mul, hT, mul_one] at h
  have hS : ψ S = 1 := by
    calc ψ S = (ψ S ^ 2)⁻¹ * ψ S ^ 3 := by group
      _ = 1 := by rw [h]; group
  rw [hgS, map_pow, hS, one_pow]

/-- **One generation never rings.** Over a field of characteristic not `2`, a twist `ρ` of dimension one has
`ρ(T) ≠ 1`, so the translation `T` of the cusp fixes no vector of the twist. -/
theorem twist_one_T_ne_one {R : Type*} [CommRing R] {K : Type*} [Field K] (hK : (2 : K) ≠ 0)
    (ρ : SpecialLinearGroup (Fin 2) R →* GL (Fin 1) K)
    (hρ : ∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
      (ρ g : Matrix (Fin 1) (Fin 1) K) = -1) : ρ T ≠ 1 := by
  intro hT
  have h1 := map_neg_one_of_map_T (GeneralLinearGroup.det.comp ρ)
    (by rw [MonoidHom.comp_apply, hT, map_one]) (S ^ 2) coe_S_sq
  have h2 : ((GeneralLinearGroup.det (ρ (S ^ 2)) : Kˣ) : K) = -1 := by
    rw [GeneralLinearGroup.val_det_apply, hρ _ coe_S_sq, det_neg, det_one, mul_one, Fintype.card_fin, pow_one]
  rw [MonoidHom.comp_apply] at h1
  rw [h1, Units.val_one] at h2
  apply hK
  linear_combination h2

/-! ### Nor do two, over `ℚ(√−7)`

With `ω² = ω − 2` and `U = [[1, ω], [0, 1]]`, the element `W = S T U⁻¹ S U = [[−1, −ω], [1 − ω, 1]]` has trace `0`
and determinant `1`, so `W² = −1` (`seven_relation`); for `ω² = ω − m` its trace is `m − 2`, so the relation is the
ninth universe's own. The determinant of a twist `ρ` of dimension two, applied to it, gives `(det ρ(T))² = 1`
(`det_twist_two_T_sq`). Over a field of characteristic zero that leaves no vector fixed by `ρ(T)` when `ρ(T)` has
finite order (`fixed_eq_zero_of_det_sq`), so over `ℚ(√−7)` no twist of dimension two rings, congruence or not
(`twist_two_T_seven`, `twist_two_T_seven_int`). -/

/-- **Cayley–Hamilton in dimension two.** `M² = (tr M) M − (det M) 1`. -/
lemma cayley_hamilton_two {K : Type*} [CommRing K] (M : Matrix (Fin 2) (Fin 2) K) :
    M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

/-- A scalar matrix commutes with every matrix. -/
lemma scalar_mul_comm {K : Type*} [CommRing K] (c : K) (B : Matrix (Fin 2) (Fin 2) K) :
    (c • (1 : Matrix (Fin 2) (Fin 2) K)) * B = B * (c • 1) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]

/-- If `c • M = d • 1` with `c ≠ 0`, then `M` is scalar. -/
lemma scalar_of_smul_eq {K : Type*} [Field K] {M : Matrix (Fin 2) (Fin 2) K} {c d : K} (hc : c ≠ 0)
    (h : c • M = d • (1 : Matrix (Fin 2) (Fin 2) K)) : M = (c⁻¹ * d) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **A doublet with `(det ρ(T))² = 1` fixes nothing.** Over a field of characteristic zero, let `A` and `B` be
`2 × 2` matrices with `A² = −1` and `(AB)³ = −1`, as the images of `S` and `T` under a twist are, with `B` of finite
order and `(det B)² = 1`. Then `B` fixes no nonzero vector. If `A` and `B` commute, `AB³ = 1`, so a vector fixed by
`B` is fixed by `A`, against `A² = −1`. Otherwise neither `A` nor `C = AB` is scalar, so by Cayley–Hamilton
`tr A = 0`, `det A = 1`, `det C = (tr C)²` and `tr C · det C = 1`; then `(det B)² = (tr C)⁴ = 1` and `(tr C)³ = 1`
give `tr C = 1` and `det B = 1`, a fixed vector gives `tr B = 2`, so `B − 1` squares to `0`, and `B` of finite order
is `1`, which makes `tr C = tr A = 0`. -/
theorem fixed_eq_zero_of_det_sq {K : Type*} [Field K] [CharZero K] (A B : Matrix (Fin 2) (Fin 2) K)
    (hA : A * A = -1) (hAB : (A * B) ^ 3 = -1) (hdet : B.det ^ 2 = 1) {n : ℕ} (hn : 0 < n)
    (hBn : B ^ n = 1) (v : Fin 2 → K) (hv : B *ᵥ v = v) : v = 0 := by
  by_contra hv0
  by_cases hc : A * B = B * A
  · have hA3 : A ^ 3 = -A := by rw [pow_succ, pow_two, hA, neg_one_mul]
    have h3 : A * B ^ 3 = 1 := by
      have h := hAB
      rw [Commute.mul_pow hc 3, hA3, neg_mul] at h
      exact neg_inj.mp h
    have hB3v : B ^ 3 *ᵥ v = v := by
      rw [pow_succ, pow_succ, pow_one, ← mulVec_mulVec, ← mulVec_mulVec, hv, hv, hv]
    have hAv : A *ᵥ v = v := by
      calc A *ᵥ v = A *ᵥ (B ^ 3 *ᵥ v) := by rw [hB3v]
        _ = (A * B ^ 3) *ᵥ v := by rw [mulVec_mulVec]
        _ = v := by rw [h3, one_mulVec]
    have hAAv : (A * A) *ᵥ v = v := by rw [← mulVec_mulVec, hAv, hAv]
    rw [hA, neg_mulVec, one_mulVec] at hAAv
    apply hv0
    have h2 : (2 : K) • v = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← hAAv]
      exact neg_add_cancel v
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  · -- `A` is not scalar: `tr A = 0` and `det A = 1`
    have hA2 := cayley_hamilton_two A
    rw [hA] at hA2
    have htrA : A.trace = 0 := by
      by_contra htr
      apply hc
      have h1 : A.trace • A = (A.det - 1) • (1 : Matrix (Fin 2) (Fin 2) K) := by
        linear_combination (norm := module) -hA2
      rw [scalar_of_smul_eq htr h1, scalar_mul_comm]
    have hdetA : A.det = 1 := by
      have h00 := congrFun (congrFun hA2 0) 0
      simp only [Matrix.neg_apply, Matrix.one_apply_eq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, htrA,
        zero_mul, zero_sub, mul_one] at h00
      linear_combination h00
    -- `C = AB` is not scalar: `det C = (tr C)²` and `tr C · det C = 1`
    obtain ⟨C, hC⟩ : ∃ C, C = A * B := ⟨_, rfl⟩
    rw [← hC] at hAB
    have hC2 := cayley_hamilton_two C
    have hC3 : (C.trace ^ 2 - C.det) • C = (C.trace * C.det - 1) • (1 : Matrix (Fin 2) (Fin 2) K) := by
      have h := hAB
      rw [pow_succ, pow_two, hC2, sub_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, hC2] at h
      linear_combination (norm := module) h
    have hδ : C.trace ^ 2 - C.det = 0 := by
      by_contra hne
      apply hc
      obtain ⟨s, hs⟩ : ∃ s : K, C = s • (1 : Matrix (Fin 2) (Fin 2) K) := ⟨_, scalar_of_smul_eq hne hC3⟩
      have hB : B = -A * C := by rw [hC, ← mul_assoc, neg_mul, hA, neg_neg, one_mul]
      rw [← hC, hs, hB, hs, Matrix.mul_smul, mul_one, Matrix.smul_mul, neg_mul, hA, neg_neg]
    have htδ : C.trace * C.det = 1 := by
      rw [hδ, zero_smul] at hC3
      have h00 := congrFun (congrFun hC3 0) 0
      simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
      linear_combination -h00
    have hdetC : C.det = B.det := by rw [hC, Matrix.det_mul, hdetA, one_mul]
    have ht3 : C.trace ^ 3 = 1 := by linear_combination htδ + C.trace * hδ
    have ht1 : C.trace = 1 := by
      have h4 : C.trace ^ 4 = 1 := by
        have hB : B.det = C.trace ^ 2 := by rw [← hdetC]; linear_combination -hδ
        rw [hB] at hdet
        linear_combination hdet
      linear_combination h4 - C.trace * ht3
    have hdetB : B.det = 1 := by rw [← hdetC]; linear_combination -hδ + (C.trace + 1) * ht1
    -- a fixed vector gives `tr B = 2`
    have hB2 := cayley_hamilton_two B
    have htrB : B.trace = 2 := by
      have h := congrArg (fun M => M *ᵥ v) hB2
      simp only [← mulVec_mulVec, hv, sub_mulVec, smul_mulVec, one_mulVec, hdetB, one_smul] at h
      have h2 : (B.trace - 2) • v = 0 := by linear_combination (norm := module) (-1 : K) • h
      exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv0)
    rw [htrB, hdetB, one_smul] at hB2
    -- `B − 1` squares to `0`, so `B ^ k = 1 + k (B − 1)`
    have hNB : (B - 1) * B = B - 1 := by
      rw [sub_mul, one_mul, hB2]
      module
    have hpow : ∀ k : ℕ, B ^ k = 1 + (k : K) • (B - 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, add_mul, one_mul, Matrix.smul_mul, hNB]
        push_cast
        module
    have hB1 : B = 1 := by
      have h := hpow n
      rw [hBn] at h
      have h2 : (n : K) • (B - 1) = 0 := by linear_combination (norm := module) (-1 : K) • h
      exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left (Nat.cast_ne_zero.mpr hn.ne'))
    have h0 : C.trace = 0 := by rw [hC, hB1, mul_one, htrA]
    rw [h0] at ht1
    exact zero_ne_one ht1

/-- The translation `[[1, x], [0, 1]]`. -/
def translation {R : Type*} [CommRing R] (x : R) : SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, x; 0, 1], by simp [det_fin_two_of]⟩

/-- Translations add. -/
lemma translation_mul {R : Type*} [CommRing R] (x y : R) :
    translation x * translation y = translation (x + y) := by
  apply Subtype.ext
  change (!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) R) * !![1, y; 0, 1] = !![1, x + y; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- The translation by `0` is the identity. -/
lemma translation_zero {R : Type*} [CommRing R] : translation (0 : R) = 1 := by
  apply Subtype.ext
  change (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **The relation of `ℚ(√−7)`.** If `w² = w − 2`, then `W = S T U⁻¹ S U`, with `U = [[1, w], [0, 1]]`, is
`[[−1, −w], [1 − w, 1]]`, of trace `0` and determinant `1`, so `W² = −1`. -/
lemma seven_relation {R : Type*} [CommRing R] (w : R) (hw : w ^ 2 = w - 2) :
    ((((S * T * translation (-w) * S * translation w) ^ 2 : SpecialLinearGroup (Fin 2) R)) :
      Matrix (Fin 2) (Fin 2) R) = -1 := by
  change ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) R) * !![1, 1; 0, 1] * !![1, -w; 0, 1] * !![0, -1; 1, 0] *
    !![1, w; 0, 1]) ^ 2 = -1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hw
  · linear_combination w * hw
  · linear_combination (w - 1) * hw
  · linear_combination (w ^ 2 - w + 1) * hw

/-- **Over `ℚ(√−7)` a twist of dimension two has `(det ρ(T))² = 1`.** The determinant of `ρ(W)`, `W` of
`seven_relation`, is `(det ρ(S))² det ρ(T)`, and `W² = S² = −1`. -/
theorem det_twist_two_T_sq {R : Type*} [CommRing R] (w : R) (hw : w ^ 2 = w - 2) {K : Type*} [Field K]
    (ρ : SpecialLinearGroup (Fin 2) R →* GL (Fin 2) K)
    (hρ : ∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
      (ρ g : Matrix (Fin 2) (Fin 2) K) = -1) :
    (ρ T : Matrix (Fin 2) (Fin 2) K).det ^ 2 = 1 := by
  have hd : ∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
      (ρ g : Matrix (Fin 2) (Fin 2) K).det = 1 := by
    intro g hg
    rw [hρ g hg, det_neg, det_one]
    simp
  have hS := hd _ (coe_S_sq (R := R))
  have hW := hd _ (seven_relation w hw)
  have hU : (ρ (translation (-w)) : Matrix (Fin 2) (Fin 2) K).det *
      (ρ (translation w) : Matrix (Fin 2) (Fin 2) K).det = 1 := by
    rw [← det_mul, ← Units.val_mul, ← map_mul, translation_mul, neg_add_cancel, translation_zero, map_one,
      Units.val_one, det_one]
  simp only [map_pow, map_mul, Units.val_pow_eq_pow_val, Units.val_mul, det_pow, det_mul] at hS hW
  linear_combination hW - (ρ T : Matrix (Fin 2) (Fin 2) K).det ^ 2 *
    ((ρ S : Matrix (Fin 2) (Fin 2) K).det ^ 2 * (ρ (translation (-w)) : Matrix (Fin 2) (Fin 2) K).det *
      (ρ (translation w) : Matrix (Fin 2) (Fin 2) K).det + 1) *
    ((ρ S : Matrix (Fin 2) (Fin 2) K).det ^ 2 * hU + hS)

/-- **Nor do two generations ring, over `ℚ(√−7)`.** Let `R` be a commutative ring with a `w` such that `w² = w − 2`,
such as the integers `ℤ[ω]` of `ℚ(√−7)`, and `ρ` a twist of dimension two of `SL(2, R)` over a field of
characteristic zero, with `ρ(T)` of finite order. Then `ρ(T)` fixes no nonzero vector. No congruence condition is
needed. -/
theorem twist_two_T_seven {R : Type*} [CommRing R] (w : R) (hw : w ^ 2 = w - 2) {K : Type*} [Field K]
    [CharZero K] (ρ : SpecialLinearGroup (Fin 2) R →* GL (Fin 2) K)
    (hρ : ∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
      (ρ g : Matrix (Fin 2) (Fin 2) K) = -1)
    (hfin : IsOfFinOrder (ρ T)) (v : Fin 2 → K) (hv : (ρ T : Matrix (Fin 2) (Fin 2) K) *ᵥ v = v) : v = 0 := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hA : (ρ S : Matrix (Fin 2) (Fin 2) K) * (ρ S : Matrix (Fin 2) (Fin 2) K) = -1 := by
    have h := hρ _ (coe_S_sq (R := R))
    rwa [map_pow, Units.val_pow_eq_pow_val, sq] at h
  have hAB : ((ρ S : Matrix (Fin 2) (Fin 2) K) * (ρ T : Matrix (Fin 2) (Fin 2) K)) ^ 3 = -1 := by
    have h := congrArg (fun g => ((ρ g : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) (ST_cube (R := R))
    simp only [map_pow, map_mul, Units.val_pow_eq_pow_val, Units.val_mul] at h
    rw [h, sq, hA]
  have hBn : (ρ T : Matrix (Fin 2) (Fin 2) K) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
  exact fixed_eq_zero_of_det_sq _ _ hA hAB (det_twist_two_T_sq w hw ρ hρ) hn hBn v hv

/-- `ω² = ω − 2` in the integers `ℤ[ω]` of `ℚ(√−7)`. -/
lemma omega_sq_seven :
    (QuadraticAlgebra.omega : QuadraticAlgebra ℤ (-2) 1) ^ 2 = QuadraticAlgebra.omega - 2 := by
  rw [QuadraticAlgebra.omega_pow_two_eq_add]
  ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]

/-- **In the ninth universe no twist of dimension two rings.** For a twist `ρ` of dimension two of `SL(2, O)`, `O` the
integers of `ℚ(√−7)`, over a field of characteristic zero, with `ρ(T)` of finite order, `ρ(T)` fixes no nonzero
vector. -/
theorem twist_two_T_seven_int {K : Type*} [Field K] [CharZero K]
    (ρ : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1) →* GL (Fin 2) K)
    (hρ : ∀ g : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1),
      (g : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ (-2) 1)) = -1 → (ρ g : Matrix (Fin 2) (Fin 2) K) = -1)
    (hfin : IsOfFinOrder (ρ T)) (v : Fin 2 → K) (hv : (ρ T : Matrix (Fin 2) (Fin 2) K) *ᵥ v = v) : v = 0 :=
  twist_two_T_seven _ omega_sq_seven ρ hρ hfin v hv

/-! ### Three can: a triplet of `S₄′` rings

`SL(2, ℤ/4)` permutes the three cosets of its matrices with `c` even, which are the points of `P¹(𝔽₂)`. Inducing the
character `d − 1 + bd` of that subgroup, to the base `i`, gives a monomial triplet (`triplet4`, multiplicative by
`triplet_mul`, a finite check). Through `ω ↦ 2` it is a twist of `SL(2, O)` for `ℚ(√−7)` (`tripletSeven`,
`tripletSeven_neg_one`), and every translation fixes `(0, 1, i)` (`tripletSeven_translation`). With
`twist_one_T_ne_one` and `twist_two_T_seven_int`: in the ninth universe three is the least dimension of a twist with a
vector fixed by every translation (`least_ringing_seven`). -/

/-- A `2 × 2` matrix over `ℤ/4` by its entries `(a, b, c, d)`. -/
abbrev Quad4 := ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4

/-- The product of `[[a, b], [c, d]]` and `[[e, f], [g, h]]`, by entries. -/
def quadMul : Quad4 → Quad4 → Quad4
  | (a, b, c, d), (e, f, g, h) => (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)

/-- Representatives `1`, `[[0, 1], [−1, 0]]` and `[[1, 0], [1, 1]]` of the cosets of the matrices with `c` even. -/
def quadRep : Fin 3 → Quad4 := ![(1, 0, 0, 1), (0, 1, 3, 0), (1, 0, 1, 1)]

/-- Their inverses. -/
def quadRepInv : Fin 3 → Quad4 := ![(1, 0, 0, 1), (0, 3, 1, 0), (1, 0, 3, 1)]

/-- The coset of a matrix with first column `(x, y)`: the point `(x : y)` of `P¹(𝔽₂)`, numbered `(1 : 0) ↦ 0`,
`(0 : 1) ↦ 1` and `(1 : 1) ↦ 2`. -/
def quadCoset : Quad4 → Fin 3
  | (x, _, y, _) => if x.val % 2 = 1 then (if y.val % 2 = 0 then 0 else 2) else 1

/-- The character `d − 1 + bd` of the matrices with `c` even, as an exponent of `i`. -/
def quadChar : Quad4 → ZMod 4
  | (_, b, _, d) => d - 1 + b * d

/-- The permutation of the cosets by a matrix. -/
def tripletPerm (g : Quad4) (j : Fin 3) : Fin 3 := quadCoset (quadMul g (quadRep j))

/-- The phases of the induced representation, as exponents of `i`. -/
def tripletPhase (g : Quad4) (j : Fin 3) : ZMod 4 :=
  quadChar (quadMul (quadMul (quadRepInv (tripletPerm g j)) g) (quadRep j))

/-- **The induced triplet is multiplicative**, checked on all pairs of matrices of determinant `1` over `ℤ/4`. -/
theorem triplet_mul : ∀ a b c d : ZMod 4, a * d - b * c = 1 → ∀ e f g h : ZMod 4, e * h - f * g = 1 →
    ∀ k : Fin 3,
      tripletPerm (quadMul (a, b, c, d) (e, f, g, h)) k = tripletPerm (a, b, c, d) (tripletPerm (e, f, g, h) k) ∧
      tripletPhase (quadMul (a, b, c, d) (e, f, g, h)) k =
        tripletPhase (e, f, g, h) k + tripletPhase (a, b, c, d) (tripletPerm (e, f, g, h) k) := by
  decide +kernel

/-- The monomial matrix sending `e_j` to `i^(φ j) e_(p j)`. -/
def monomial3 {K : Type*} [Field K] (i : K) (p : Fin 3 → Fin 3) (φ : Fin 3 → ZMod 4) :
    Matrix (Fin 3) (Fin 3) K :=
  fun r j => if p j = r then i ^ (φ j).val else 0

lemma pow_val_add {K : Type*} [Field K] {i : K} (hi : i ^ 2 = -1) (m n : ZMod 4) :
    i ^ (m + n).val = i ^ m.val * i ^ n.val := by
  have h4 : i ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hi]
    norm_num
  rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ h4]

lemma monomial3_mul {K : Type*} [Field K] {i : K} (hi : i ^ 2 = -1) (p q : Fin 3 → Fin 3)
    (φ ψ : Fin 3 → ZMod 4) :
    monomial3 i p φ * monomial3 i q ψ = monomial3 i (fun k => p (q k)) (fun k => ψ k + φ (q k)) := by
  ext r k
  simp only [monomial3, Matrix.mul_apply]
  rw [Finset.sum_eq_single (q k)]
  · simp only [↓reduceIte]
    split_ifs <;> simp [pow_val_add hi, mul_comm]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

lemma monomial3_one {K : Type*} [Field K] (i : K) : monomial3 i id 0 = 1 := by
  ext r j
  simp [monomial3, Matrix.one_apply, eq_comm]

/-- The entries of a matrix over `ℤ/4`. -/
def toQuad (g : SpecialLinearGroup (Fin 2) (ZMod 4)) : Quad4 :=
  ((g : Matrix (Fin 2) (Fin 2) (ZMod 4)) 0 0, (g : Matrix (Fin 2) (Fin 2) (ZMod 4)) 0 1,
    (g : Matrix (Fin 2) (Fin 2) (ZMod 4)) 1 0, (g : Matrix (Fin 2) (Fin 2) (ZMod 4)) 1 1)

lemma toQuad_mul (g h : SpecialLinearGroup (Fin 2) (ZMod 4)) : toQuad (g * h) = quadMul (toQuad g) (toQuad h) := by
  simp [toQuad, quadMul, Matrix.mul_apply, Fin.sum_univ_two]

/-- **A triplet of `SL(2, ℤ/4)`**: the representation induced from the character `d − 1 + bd`, to the base `i`, of
the matrices with `c` even. -/
def triplet4 {K : Type*} [Field K] (i : K) (hi : i ^ 2 = -1) :
    SpecialLinearGroup (Fin 2) (ZMod 4) →* Matrix (Fin 3) (Fin 3) K where
  toFun g := monomial3 i (tripletPerm (toQuad g)) (tripletPhase (toQuad g))
  map_one' := by
    have hp : tripletPerm (toQuad 1) = id := by
      funext k
      fin_cases k <;> decide
    have hφ : tripletPhase (toQuad 1) = 0 := by
      funext k
      fin_cases k <;> decide
    rw [hp, hφ, monomial3_one]
  map_mul' g h := by
    rw [toQuad_mul, monomial3_mul hi]
    have H := triplet_mul _ _ _ _ (det_entries g) _ _ _ _ (det_entries h)
    congr 1
    · funext k
      exact (H k).1
    · funext k
      exact (H k).2

/-- **The triplet as a twist of the ninth universe**, through `ω ↦ 2`, `SL(2, O) → SL(2, ℤ/4)`, `O` the integers of
`ℚ(√−7)`. -/
def tripletSeven {K : Type*} [Field K] (i : K) (hi : i ^ 2 = -1) :
    SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1) →* GL (Fin 3) K :=
  (triplet4 i hi).toHomUnits.comp (SpecialLinearGroup.map toZModFour.toRingHom)

lemma tripletSeven_apply {K : Type*} [Field K] (i : K) (hi : i ^ 2 = -1)
    (g : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1)) :
    (tripletSeven i hi g : Matrix (Fin 3) (Fin 3) K) =
      monomial3 i (tripletPerm (toQuad (SpecialLinearGroup.map toZModFour.toRingHom g)))
        (tripletPhase (toQuad (SpecialLinearGroup.map toZModFour.toRingHom g))) := rfl

lemma toQuad_map (g : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1)) :
    toQuad (SpecialLinearGroup.map toZModFour.toRingHom g) =
      (toZModFour ((g : Matrix (Fin 2) (Fin 2) _) 0 0), toZModFour ((g : Matrix (Fin 2) (Fin 2) _) 0 1),
        toZModFour ((g : Matrix (Fin 2) (Fin 2) _) 1 0), toZModFour ((g : Matrix (Fin 2) (Fin 2) _) 1 1)) := rfl

/-- **It is a twist**: it sends `−1` to `−1`. -/
theorem tripletSeven_neg_one {K : Type*} [Field K] (i : K) (hi : i ^ 2 = -1)
    (g : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1))
    (hg : (g : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ (-2) 1)) = -1) :
    (tripletSeven i hi g : Matrix (Fin 3) (Fin 3) K) = -1 := by
  have hq : toQuad (SpecialLinearGroup.map toZModFour.toRingHom g) = (-1, 0, 0, -1) := by
    rw [toQuad_map, hg]
    simp
  have hp : tripletPerm (-1, 0, 0, -1) = id := by
    funext k
    fin_cases k <;> decide
  have hφ : tripletPhase (-1, 0, 0, -1) = fun _ => 2 := by
    funext k
    fin_cases k <;> decide
  rw [tripletSeven_apply, hq, hp, hφ]
  ext r j
  by_cases h : j = r
  · subst h
    simp [monomial3, show (2 : ZMod 4).val = 2 from rfl, hi]
  · simp [monomial3, h, Ne.symm h]

/-- On a translation of `SL(2, ℤ/4)` the triplet's data: `T^t` fixes the coset `0` and, for `t` odd, swaps the
other two with phases `i` and `−i`. -/
lemma triplet_translation_data : ∀ t : ZMod 4, tripletPerm (1, t, 0, 1) 0 = 0 ∧
    ((tripletPerm (1, t, 0, 1) 1 = 1 ∧ tripletPerm (1, t, 0, 1) 2 = 2 ∧ tripletPhase (1, t, 0, 1) 1 = 0 ∧
        tripletPhase (1, t, 0, 1) 2 = 0) ∨
      (tripletPerm (1, t, 0, 1) 1 = 2 ∧ tripletPerm (1, t, 0, 1) 2 = 1 ∧ tripletPhase (1, t, 0, 1) 1 = 1 ∧
        tripletPhase (1, t, 0, 1) 2 = 3)) := by
  decide

lemma monomial3_fix {K : Type*} [Field K] {i : K} (hi : i ^ 2 = -1) (p : Fin 3 → Fin 3) (φ : Fin 3 → ZMod 4)
    (h0 : p 0 = 0)
    (h : (p 1 = 1 ∧ p 2 = 2 ∧ φ 1 = 0 ∧ φ 2 = 0) ∨ (p 1 = 2 ∧ p 2 = 1 ∧ φ 1 = 1 ∧ φ 2 = 3)) :
    monomial3 i p φ *ᵥ ![0, 1, i] = ![0, 1, i] := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · ext r
    fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, monomial3, h0, h1, h2, h3, h4]
  · ext r
    fin_cases r <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, monomial3, h0, h1, h2, h3, h4,
        show (1 : ZMod 4).val = 1 from rfl, show (3 : ZMod 4).val = 3 from rfl]
    linear_combination (i ^ 2 - 1) * hi

/-- **The triplet rings**: every translation `[[1, x], [0, 1]]` of `SL(2, O)` fixes `(0, 1, i)`. -/
theorem tripletSeven_translation {K : Type*} [Field K] (i : K) (hi : i ^ 2 = -1) (x : QuadraticAlgebra ℤ (-2) 1) :
    (tripletSeven i hi (translation x) : Matrix (Fin 3) (Fin 3) K) *ᵥ ![0, 1, i] = ![0, 1, i] := by
  have hq : toQuad (SpecialLinearGroup.map toZModFour.toRingHom (translation x)) = (1, toZModFour x, 0, 1) := by
    rw [toQuad_map]
    simp [translation]
  rw [tripletSeven_apply, hq]
  obtain ⟨h0, h⟩ := triplet_translation_data (toZModFour x)
  exact monomial3_fix hi _ _ h0 h

/-- **In the ninth universe three is the least number of generations that can ring.** Over `ℂ`, for `SL(2, O)`, `O`
the integers of `ℚ(√−7)`: a twist of dimension one never has `ρ(T) = 1`; a twist of dimension two with `ρ(T)` of
finite order has no nonzero vector fixed by `ρ(T)`; and a twist of dimension three has a nonzero vector fixed by every
translation. -/
theorem least_ringing_seven :
    (∀ ρ : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1) →* GL (Fin 1) ℂ,
      (∀ g : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1),
        (g : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ (-2) 1)) = -1 → (ρ g : Matrix (Fin 1) (Fin 1) ℂ) = -1) →
      ρ T ≠ 1) ∧
    (∀ ρ : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1) →* GL (Fin 2) ℂ,
      (∀ g : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1),
        (g : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ (-2) 1)) = -1 → (ρ g : Matrix (Fin 2) (Fin 2) ℂ) = -1) →
      IsOfFinOrder (ρ T) → ∀ v : Fin 2 → ℂ, (ρ T : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = v → v = 0) ∧
    (∃ ρ : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1) →* GL (Fin 3) ℂ,
      (∀ g : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1),
        (g : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ (-2) 1)) = -1 → (ρ g : Matrix (Fin 3) (Fin 3) ℂ) = -1) ∧
      ∃ v : Fin 3 → ℂ, v ≠ 0 ∧
        ∀ x, (ρ (translation x) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ v = v) := by
  refine ⟨fun ρ hρ => twist_one_T_ne_one two_ne_zero ρ hρ, fun ρ hρ hfin v hv => twist_two_T_seven_int ρ hρ hfin v hv,
    tripletSeven Complex.I Complex.I_sq, tripletSeven_neg_one _ _, ![0, 1, Complex.I], ?_,
    tripletSeven_translation _ _⟩
  intro h
  have := congrFun h 1
  simp at this

/-- A twist of `SL(2, R)` of dimension `d` over `ℂ` **rings** if `ρ(T)` has finite order and some nonzero vector is
fixed by every translation. -/
def Rings (R : Type*) [CommRing R] (d : ℕ) : Prop :=
  ∃ ρ : SpecialLinearGroup (Fin 2) R →* GL (Fin d) ℂ,
    (∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
      (ρ g : Matrix (Fin d) (Fin d) ℂ) = -1) ∧
    IsOfFinOrder (ρ T) ∧ ∃ v : Fin d → ℂ, v ≠ 0 ∧ ∀ x : R, (ρ (translation x) : Matrix (Fin d) (Fin d) ℂ) *ᵥ v = v

lemma translation_one {R : Type*} [CommRing R] : translation (1 : R) = T := rfl

lemma not_rings_three {R : Type*} [CommRing R] (h : OnlyEvenTwists R ℂ) : ¬ Rings R 3 :=
  fun ⟨ρ, hρ, _⟩ => absurd (h 3 ρ hρ) (by decide)

/-- **Of the nine universes, a kind of three generations rings only in `ℚ(√−7)`, and there no fewer ring.** In the
other eight every twist has even dimension (`even_twist_eight`); in `ℚ(√−7)` neither one generation nor two rings,
and a triplet of `S₄′` does (`least_ringing_seven`). -/
theorem rings_three_only_seven :
    (¬ Rings (QuadraticAlgebra ℤ (-1) 0) 3 ∧ ¬ Rings (QuadraticAlgebra ℤ (-2) 0) 3 ∧
      ¬ Rings (QuadraticAlgebra ℤ (-1) 1) 3 ∧ ¬ Rings (QuadraticAlgebra ℤ (-3) 1) 3 ∧
      ¬ Rings (QuadraticAlgebra ℤ (-5) 1) 3 ∧ ¬ Rings (QuadraticAlgebra ℤ (-11) 1) 3 ∧
      ¬ Rings (QuadraticAlgebra ℤ (-17) 1) 3 ∧ ¬ Rings (QuadraticAlgebra ℤ (-41) 1) 3) ∧
    ¬ Rings (QuadraticAlgebra ℤ (-2) 1) 1 ∧ ¬ Rings (QuadraticAlgebra ℤ (-2) 1) 2 ∧
      Rings (QuadraticAlgebra ℤ (-2) 1) 3 := by
  obtain ⟨h₁, h₂, h₃, h₁₁, h₁₉, h₄₃, h₆₇, h₁₆₃⟩ := even_twist_eight (K := ℂ) two_ne_zero
  obtain ⟨one, two, ρ, hρ, v, hv, hfix⟩ := least_ringing_seven
  refine ⟨⟨not_rings_three h₁, not_rings_three h₂, not_rings_three h₃, not_rings_three h₁₁, not_rings_three h₁₉,
    not_rings_three h₄₃, not_rings_three h₆₇, not_rings_three h₁₆₃⟩, ?_, ?_, ?_⟩
  · rintro ⟨σ, hσ, -, w, hw, hwfix⟩
    refine one σ hσ (Units.ext ?_)
    have h := congrFun (hwfix 1) 0
    rw [translation_one] at h
    have hw0 : w 0 ≠ 0 := fun h0 => hw (funext fun j => by rw [Subsingleton.elim j 0, h0]; rfl)
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [mulVec, dotProduct] at h
    simpa using mul_right_cancel₀ hw0 (h.trans (one_mul _).symm)
  · rintro ⟨σ, hσ, hfin, w, hw, hwfix⟩
    exact hw (two σ hσ hfin w (by rw [← translation_one]; exact hwfix 1))
  · refine ⟨tripletSeven Complex.I Complex.I_sq, tripletSeven_neg_one _ _, ?_, ![0, 1, Complex.I], ?_,
      tripletSeven_translation _ _⟩
    · exact (triplet4 Complex.I Complex.I_sq).toHomUnits.isOfFinOrder (isOfFinOrder_of_finite
        (SpecialLinearGroup.map toZModFour.toRingHom (T : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1))))
    · intro h
      have := congrFun h 1
      simp at this

/-! ### The twist's `ℤ/4`: the trace of `S`

`S² = −1`, so a twist restricts to the cyclic group `⟨S⟩` of order four as a representation whose element of order two
acts as `−1`. The eigenvalues of `ρ(S)` are `±i`, and the number of eigenvalues `i` minus the number of eigenvalues
`−i` is `−i · tr ρ(S)`. Where `−1` is the commutator `⁅S, Y⁆`, `Y⁻¹ S Y = −S`, so the trace vanishes for every twist
(`trace_twist_S_eq_zero`): in eight of the nine universes the two eigenvalues come in equal numbers
(`tracelessTwists_eight`). Over a field of characteristic zero, `i · tr ρ(S) = d − 2n` with `n` the dimension of the
eigenspace of `−i` (`I_mul_trace_eq`), an odd integer for a twist of odd dimension (`trace_ne_zero_of_odd_twist`), so
in the ninth universe the trace need not vanish (`not_tracelessTwists_seven`). For five twists of one odd dimension
weighted `6, 3, 3, 2, 1`, the sum of these integers is odd (`weighted_trace_odd`). -/

/-- **Anticommuting matrices are traceless.** If `ρ(⁅g, h⁆) = −1`, then `ρ(g) ρ(h) = −ρ(h) ρ(g)`, so `ρ(g)` is
conjugate to `−ρ(g)` and `tr ρ(g) = 0` over a field of characteristic not `2`. -/
theorem trace_eq_zero_of_commutator {G : Type*} [Group G] {K : Type*} [Field K] (hK : (2 : K) ≠ 0) {d : ℕ}
    (ρ : G →* GL (Fin d) K) (g h : G) (hρ : (ρ ⁅g, h⁆ : Matrix (Fin d) (Fin d) K) = -1) :
    (ρ g : Matrix (Fin d) (Fin d) K).trace = 0 := by
  have hAB : (ρ g : Matrix (Fin d) (Fin d) K) * (ρ h : Matrix (Fin d) (Fin d) K) =
      -((ρ h : Matrix (Fin d) (Fin d) K) * (ρ g : Matrix (Fin d) (Fin d) K)) := by
    have h1 : ⁅g, h⁆ * (h * g) = g * h := by rw [commutatorElement_def]; group
    have h2 := congrArg (fun x : G => ((ρ x : GL (Fin d) K) : Matrix (Fin d) (Fin d) K)) h1
    simp only [map_mul, Units.val_mul, hρ, neg_one_mul] at h2
    exact h2.symm
  have key : (ρ g : Matrix (Fin d) (Fin d) K).trace = -(ρ g : Matrix (Fin d) (Fin d) K).trace := by
    calc (ρ g : Matrix (Fin d) (Fin d) K).trace
        = ((ρ g : Matrix (Fin d) (Fin d) K) * (ρ h : Matrix (Fin d) (Fin d) K) *
            (((ρ h)⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K)).trace := by
          rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = -((ρ h : Matrix (Fin d) (Fin d) K) * ((ρ g : Matrix (Fin d) (Fin d) K) *
            (((ρ h)⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K))).trace := by
          rw [hAB, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
      _ = -(((ρ g : Matrix (Fin d) (Fin d) K) * (((ρ h)⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K)) *
            (ρ h : Matrix (Fin d) (Fin d) K)).trace := by
          rw [Matrix.trace_mul_comm (ρ h : Matrix (Fin d) (Fin d) K)]
      _ = -(ρ g : Matrix (Fin d) (Fin d) K).trace := by
          rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have h2 : (2 : K) * (ρ g : Matrix (Fin d) (Fin d) K).trace = 0 := by linear_combination key
  exact (mul_eq_zero.mp h2).resolve_left hK

/-- **Where `−1` is a sum of two squares, every twist sends `S` to a matrix of trace zero.** -/
theorem trace_twist_S_eq_zero {R : Type*} [CommRing R] (a b : R) (h : a ^ 2 + b ^ 2 = -1) {K : Type*} [Field K]
    (hK : (2 : K) ≠ 0) {d : ℕ} (ρ : SpecialLinearGroup (Fin 2) R →* GL (Fin d) K)
    (hρ : ∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
      (ρ g : Matrix (Fin d) (Fin d) K) = -1) : (ρ S : Matrix (Fin d) (Fin d) K).trace = 0 :=
  trace_eq_zero_of_commutator hK ρ S (Y a b h) (hρ _ (commutator_eq_neg_one a b h))

/-- Every representation of `SL(2, R)` over `K` that sends `−1` to `−1` sends `S` to a matrix of trace zero. -/
def TracelessTwists (R : Type*) [CommRing R] (K : Type*) [Field K] : Prop :=
  ∀ (d : ℕ) (ρ : SpecialLinearGroup (Fin 2) R →* GL (Fin d) K),
    (∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
      (ρ g : Matrix (Fin d) (Fin d) K) = -1) → (ρ S : Matrix (Fin d) (Fin d) K).trace = 0

/-- **Eight Bianchi universes.** For `O` the ring of integers of `ℚ(√−d)`, `d = 1, 2, 3, 11, 19, 43, 67, 163`, every
twist of `SL(2, O)` over a field of characteristic not `2` sends `S` to a matrix of trace zero. -/
theorem tracelessTwists_eight {K : Type*} [Field K] (hK : (2 : K) ≠ 0) :
    TracelessTwists (QuadraticAlgebra ℤ (-1) 0) K ∧ TracelessTwists (QuadraticAlgebra ℤ (-2) 0) K ∧
      TracelessTwists (QuadraticAlgebra ℤ (-1) 1) K ∧ TracelessTwists (QuadraticAlgebra ℤ (-3) 1) K ∧
      TracelessTwists (QuadraticAlgebra ℤ (-5) 1) K ∧ TracelessTwists (QuadraticAlgebra ℤ (-11) 1) K ∧
      TracelessTwists (QuadraticAlgebra ℤ (-17) 1) K ∧ TracelessTwists (QuadraticAlgebra ℤ (-41) 1) K := by
  obtain ⟨h₁, h₂, h₃, h₁₁, h₁₉, h₄₃, h₆₇, h₁₆₃⟩ := neg_one_sq_add_sq
  exact ⟨fun _ ρ hρ => trace_twist_S_eq_zero _ _ h₁ hK ρ hρ, fun _ ρ hρ => trace_twist_S_eq_zero _ _ h₂ hK ρ hρ,
    fun _ ρ hρ => trace_twist_S_eq_zero _ _ h₃ hK ρ hρ, fun _ ρ hρ => trace_twist_S_eq_zero _ _ h₁₁ hK ρ hρ,
    fun _ ρ hρ => trace_twist_S_eq_zero _ _ h₁₉ hK ρ hρ, fun _ ρ hρ => trace_twist_S_eq_zero _ _ h₄₃ hK ρ hρ,
    fun _ ρ hρ => trace_twist_S_eq_zero _ _ h₆₇ hK ρ hρ, fun _ ρ hρ => trace_twist_S_eq_zero _ _ h₁₆₃ hK ρ hρ⟩

/-- **`i · tr M` counts eigenvalues.** If `M² = −1` and `i² = −1` over a field of characteristic not `2`, then
`P = (1 − iM)/2` is idempotent, its trace `(d − i tr M)/2` is its rank `n`, and so `i · tr M = d − 2n`. -/
theorem I_mul_trace_eq {K : Type*} [Field K] (hK : (2 : K) ≠ 0) {d : ℕ} (i : K) (hi : i ^ 2 = -1)
    (M : Matrix (Fin d) (Fin d) K) (hM : M * M = -1) :
    ∃ n : ℕ, i * M.trace = d - 2 * n := by
  have hX : (1 - i • M) * (1 - i • M) = (2 : K) • (1 - i • M) := by
    have hii : i * i = -1 := by rw [← sq, hi]
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_smul_comm, hM, hii]
    module
  have hP : IsIdempotentElem ((2⁻¹ : K) • (1 - i • M)) := by
    unfold IsIdempotentElem
    rw [smul_mul_smul_comm, hX, smul_smul]
    congr 1
    field_simp
  have hL : IsIdempotentElem (Matrix.toLin' ((2⁻¹ : K) • (1 - i • M))) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hP]
  have htr := (LinearMap.IsIdempotentElem.isProj_range _ hL).trace
  rw [Matrix.trace_toLin'_eq] at htr
  refine ⟨Module.finrank K (LinearMap.range (Matrix.toLin' ((2⁻¹ : K) • (1 - i • M)))), ?_⟩
  rw [← htr, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul, Fintype.card_fin,
    smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-- **An odd twist moves the trace of `S`.** Over a field of characteristic zero, a twist of odd dimension `d` has
`tr ρ(S) ≠ 0`: `det ρ(S)` squares to `−1`, and with `i = det ρ(S)`, `i · tr ρ(S) = d − 2n` is odd. -/
theorem trace_ne_zero_of_odd_twist {R : Type*} [CommRing R] {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (hd : Odd d) (ρ : SpecialLinearGroup (Fin 2) R →* GL (Fin d) K)
    (hρ : ∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
      (ρ g : Matrix (Fin d) (Fin d) K) = -1) : (ρ S : Matrix (Fin d) (Fin d) K).trace ≠ 0 := by
  have hM : (ρ S : Matrix (Fin d) (Fin d) K) * (ρ S : Matrix (Fin d) (Fin d) K) = -1 := by
    have h := hρ _ (coe_S_sq (R := R))
    rwa [map_pow, sq, Units.val_mul] at h
  have hi : (ρ S : Matrix (Fin d) (Fin d) K).det ^ 2 = -1 := by
    have h := congrArg Matrix.det hM
    rwa [det_mul, det_neg, det_one, mul_one, Fintype.card_fin, hd.neg_one_pow, ← sq] at h
  obtain ⟨n, hn⟩ := I_mul_trace_eq two_ne_zero _ hi _ hM
  intro h0
  rw [h0, mul_zero] at hn
  have hdn : ((d : ℕ) : K) = ((2 * n : ℕ) : K) := by push_cast; linear_combination -hn
  have h2n : d = 2 * n := Nat.cast_injective hdn
  exact (Nat.not_even_iff_odd.mpr hd) ⟨n, by omega⟩

/-- **The ninth universe.** Over a field of characteristic zero with a square root of `−1`, `SL(2, O)`, for `O` the
ring of integers of `ℚ(√−7)`, has a twist that sends `S` to a matrix of nonzero trace. -/
theorem not_tracelessTwists_seven {K : Type*} [Field K] [CharZero K] (i : K) (hi : i ^ 2 = -1) :
    ¬ TracelessTwists (QuadraticAlgebra ℤ (-2) 1) K := fun h => by
  obtain ⟨ρ, hρ⟩ := odd_twist_seven i hi
  exact trace_ne_zero_of_odd_twist odd_one ρ hρ (h 1 ρ hρ)

/-- **Fifteen odd numbers.** If twists `ρ₀, …, ρ₄` of `SL(2, R)` have one odd dimension `d` over a field of
characteristic zero and `i² = −1`, then `i · (6 tr ρ₀(S) + 3 tr ρ₁(S) + 3 tr ρ₂(S) + 2 tr ρ₃(S) + tr ρ₄(S))` is an odd
integer. With the multiplicities `6, 3, 3, 2, 1` of the kinds `Q, u^c, d^c, L, e^c` of one generation, it counts the
fermion components on which `S` acts by `i` minus those on which it acts by `−i` (up to the sign of `i`). -/
theorem weighted_trace_odd {R : Type*} [CommRing R] {K : Type*} [Field K] [CharZero K] {d : ℕ} (hd : Odd d)
    (i : K) (hi : i ^ 2 = -1) (ρ : Fin 5 → (SpecialLinearGroup (Fin 2) R →* GL (Fin d) K))
    (hρ : ∀ k, ∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
      (ρ k g : Matrix (Fin d) (Fin d) K) = -1) :
    ∃ a : ℤ, Odd a ∧ i * (6 * (ρ 0 S : Matrix (Fin d) (Fin d) K).trace +
      3 * (ρ 1 S : Matrix (Fin d) (Fin d) K).trace + 3 * (ρ 2 S : Matrix (Fin d) (Fin d) K).trace +
      2 * (ρ 3 S : Matrix (Fin d) (Fin d) K).trace + (ρ 4 S : Matrix (Fin d) (Fin d) K).trace) = a := by
  have key : ∀ k, ∃ n : ℕ, i * (ρ k S : Matrix (Fin d) (Fin d) K).trace = d - 2 * n := fun k => by
    have h := hρ k _ (coe_S_sq (R := R))
    rw [map_pow, sq, Units.val_mul] at h
    exact I_mul_trace_eq two_ne_zero i hi _ h
  obtain ⟨n₀, h₀⟩ := key 0
  obtain ⟨n₁, h₁⟩ := key 1
  obtain ⟨n₂, h₂⟩ := key 2
  obtain ⟨n₃, h₃⟩ := key 3
  obtain ⟨n₄, h₄⟩ := key 4
  refine ⟨(15 * d : ℤ) - 2 * (6 * n₀ + 3 * n₁ + 3 * n₂ + 2 * n₃ + n₄ : ℤ), ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := hd
    exact ⟨15 * k + 7 - (6 * n₀ + 3 * n₁ + 3 * n₂ + 2 * n₃ + n₄ : ℤ), by push_cast; ring⟩
  · push_cast
    linear_combination 6 * h₀ + 3 * h₁ + 3 * h₂ + 2 * h₃ + h₄

/-! ### A Majorana mass pairs the two eigenspaces of `S` -/

/-- The rank of a sum of square matrices is at most the sum of their ranks. -/
lemma rank_add_le_add {K : Type*} [Field K] {d : ℕ} (A C : Matrix (Fin d) (Fin d) K) :
    (A + C).rank ≤ A.rank + C.rank := by
  have h : (A + C).mulVecLin = A.mulVecLin + C.mulVecLin :=
    LinearMap.ext fun v => Matrix.add_mulVec A C v
  unfold Matrix.rank
  rw [h]
  calc Module.finrank K (LinearMap.range (A.mulVecLin + C.mulVecLin))
      ≤ Module.finrank K ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range C.mulVecLin) :=
        Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ Module.finrank K (LinearMap.range A.mulVecLin) + Module.finrank K (LinearMap.range C.mulVecLin) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _

/-- **An invariant form pairs the two eigenspaces.** If `M² = −1` and `i² = −1` over a field of characteristic zero
and `Mᵀ B M = B`, then `B` vanishes on the eigenspace of `i` and on that of `−i`, of dimensions `n` and `d − n` with
`i · tr M = d − 2n`; so `B = Pᵀ B Q + Qᵀ B P` for the two idempotents `P = (1 − iM)/2` and `Q = (1 + iM)/2`, and its rank
is at most `2 min(n, d − n) = d − |d − 2n|`. -/
theorem rank_le_of_invariant_form {K : Type*} [Field K] [CharZero K] {d : ℕ} (i : K) (hi : i ^ 2 = -1)
    (M : Matrix (Fin d) (Fin d) K) (hM : M * M = -1) (B : Matrix (Fin d) (Fin d) K)
    (hB : Mᵀ * B * M = B) :
    ∃ n : ℕ, n ≤ d ∧ i * M.trace = d - 2 * n ∧ B.rank ≤ 2 * n ∧ B.rank ≤ 2 * (d - n) := by
  have hii : i * i = -1 := by rw [← sq, hi]
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin d) (Fin d) K, P = (2⁻¹ : K) • (1 - i • M) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Fin d) (Fin d) K, Q = (2⁻¹ : K) • (1 + i • M) := ⟨_, rfl⟩
  have hPQ : P + Q = 1 := by
    rw [hP, hQ, ← smul_add]
    have h : (1 - i • M) + (1 + i • M) = (2 : K) • (1 : Matrix (Fin d) (Fin d) K) := by
      rw [two_smul]; abel
    rw [h, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hMP : M * P = i • P := by
    have hX : M * (1 - i • M) = i • (1 - i • M) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hM, smul_sub, smul_smul, hii]
      module
    rw [hP, Matrix.mul_smul, hX, smul_comm]
  have hMQ : M * Q = (-i) • Q := by
    have hY : M * (1 + i • M) = (-i) • (1 + i • M) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hM, smul_add, smul_smul, neg_mul, hii]
      module
    rw [hQ, Matrix.mul_smul, hY, smul_comm]
  -- an invariant form vanishes on each eigenspace of `M`
  have hvanish : ∀ (X : Matrix (Fin d) (Fin d) K) (c : K), c * c = -1 → M * X = c • X → Xᵀ * B * X = 0 := by
    intro X c hc hMX
    have h1 : Xᵀ * B * X = (M * X)ᵀ * B * (M * X) := by
      conv_lhs => rw [← hB]
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [hMX, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc,
      neg_one_smul] at h1
    have h2 : (2 : K) • (Xᵀ * B * X) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h1]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hPBP := hvanish P i hii hMP
  have hQBQ := hvanish Q (-i) (by rw [neg_mul_neg, hii]) hMQ
  have hsplit : B = Pᵀ * B * Q + Qᵀ * B * P := by
    have h1 : B = (P + Q)ᵀ * B * (P + Q) := by
      rw [hPQ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    conv_lhs => rw [h1]
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, hPBP, hQBQ, zero_add, add_zero]
    exact add_comm _ _
  have hrk : B.rank ≤ (Pᵀ * B * Q).rank + (Qᵀ * B * P).rank := by
    conv_lhs => rw [hsplit]
    exact rank_add_le_add _ _
  have h1P : (Pᵀ * B * Q).rank ≤ P.rank :=
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)).trans_eq (Matrix.rank_transpose P)
  have h1Q : (Pᵀ * B * Q).rank ≤ Q.rank := Matrix.rank_mul_le_right _ _
  have h2Q : (Qᵀ * B * P).rank ≤ Q.rank :=
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)).trans_eq (Matrix.rank_transpose Q)
  have h2P : (Qᵀ * B * P).rank ≤ P.rank := Matrix.rank_mul_le_right _ _
  -- the rank of an idempotent is its trace
  have hidem : ∀ X : Matrix (Fin d) (Fin d) K, X * X = X → (X.rank : K) = X.trace := by
    intro X hX
    have hL : IsIdempotentElem (Matrix.toLin' X) := by
      unfold IsIdempotentElem
      rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hX]
    have htr := (LinearMap.IsIdempotentElem.isProj_range _ hL).trace
    rw [Matrix.trace_toLin'_eq] at htr
    rw [htr, Matrix.rank, ← Matrix.toLin'_apply']
  have hPP : P * P = P := by
    nth_rewrite 1 [hP]
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hMP, smul_smul, hii, neg_one_smul,
      sub_neg_eq_add, ← two_smul K P, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hQQ : Q * Q = Q := by
    nth_rewrite 1 [hQ]
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hMQ, smul_smul, mul_neg, hii, neg_neg,
      one_smul, ← two_smul K Q, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hrP := hidem P hPP
  have hrQ := hidem Q hQQ
  have htrPQ : P.trace + Q.trace = d := by
    rw [← Matrix.trace_add, hPQ, Matrix.trace_one, Fintype.card_fin]
  have htrP : P.trace = 2⁻¹ * (d - i * M.trace) := by
    rw [hP, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul, Fintype.card_fin,
      smul_eq_mul, smul_eq_mul]
  have hQr : Q.rank = d - P.rank := by
    have h : ((P.rank + Q.rank : ℕ) : K) = ((d : ℕ) : K) := by
      push_cast
      rw [hrP, hrQ, htrPQ]
    have := Nat.cast_injective h
    omega
  refine ⟨P.rank, Matrix.rank_le_width P, ?_, by omega, by omega⟩
  rw [hrP, htrP]
  field_simp
  ring

/-- **A Majorana mass that respects a twist leaves the count massless.** For a twist `ρ` of dimension `d` and `i² = −1`
over a field of characteristic zero, a matrix `B` with `ρ(S)ᵀ B ρ(S) = B` has rank at most `2 min(n, d − n)`, where
`i · tr ρ(S) = d − 2n`: at most `d` minus the absolute value of the count `−i · tr ρ(S)`. -/
theorem rank_le_of_twist {R : Type*} [CommRing R] {K : Type*} [Field K] [CharZero K] {d : ℕ} (i : K)
    (hi : i ^ 2 = -1) (ρ : SpecialLinearGroup (Fin 2) R →* GL (Fin d) K)
    (hρ : ∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
      (ρ g : Matrix (Fin d) (Fin d) K) = -1)
    (B : Matrix (Fin d) (Fin d) K)
    (hB : (ρ S : Matrix (Fin d) (Fin d) K)ᵀ * B * (ρ S : Matrix (Fin d) (Fin d) K) = B) :
    ∃ n : ℕ, n ≤ d ∧ i * (ρ S : Matrix (Fin d) (Fin d) K).trace = d - 2 * n ∧ B.rank ≤ 2 * min n (d - n) := by
  have hM : (ρ S : Matrix (Fin d) (Fin d) K) * (ρ S : Matrix (Fin d) (Fin d) K) = -1 := by
    have h := hρ _ (coe_S_sq (R := R))
    rwa [map_pow, sq, Units.val_mul] at h
  obtain ⟨n, hn, htr, h1, h2⟩ := rank_le_of_invariant_form i hi _ hM B hB
  exact ⟨n, hn, htr, by omega⟩

/-- **A twisted triplet's Majorana mass has rank at most two.** Over a field of characteristic zero, a matrix `B` with
`ρ(S)ᵀ B ρ(S) = B` for a twist `ρ` of dimension three has rank at most `2`: on a family of three left-handed Weyl
fermions, a Majorana mass that respects the twist leaves at least one of them massless. -/
theorem rank_le_two_of_triplet {R : Type*} [CommRing R] {K : Type*} [Field K] [CharZero K]
    (ρ : SpecialLinearGroup (Fin 2) R →* GL (Fin 3) K)
    (hρ : ∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
      (ρ g : Matrix (Fin 3) (Fin 3) K) = -1)
    (B : Matrix (Fin 3) (Fin 3) K)
    (hB : (ρ S : Matrix (Fin 3) (Fin 3) K)ᵀ * B * (ρ S : Matrix (Fin 3) (Fin 3) K) = B) : B.rank ≤ 2 := by
  have hM : (ρ S : Matrix (Fin 3) (Fin 3) K) * (ρ S : Matrix (Fin 3) (Fin 3) K) = -1 := by
    have h := hρ _ (coe_S_sq (R := R))
    rwa [map_pow, sq, Units.val_mul] at h
  have hi : (ρ S : Matrix (Fin 3) (Fin 3) K).det ^ 2 = -1 := by
    have h := congrArg Matrix.det hM
    rw [det_mul, det_neg, det_one, mul_one, Fintype.card_fin] at h
    rw [sq, h]
    norm_num
  obtain ⟨n, hn, -, h⟩ := rank_le_of_twist _ hi ρ hρ B hB
  omega

/-! ### Half the cusps of `Γ(N)` -/

/-- Jordan's totient `J₂(N) = N² ∏_{p ∣ N} (1 − 1/p²)`, written as `∏ p^(2(e − 1)) (p² − 1)` over the prime powers
`p^e` that exactly divide `N`. For `N ≥ 3`, `Γ(N)` has `J₂(N)/2` cusps. -/
def jordanTwo (N : ℕ) : ℕ := N.factorization.prod fun p e => p ^ (2 * (e - 1)) * (p ^ 2 - 1)

/-- **`8 ∣ p² − 1` for odd `p`.** -/
theorem eight_dvd_sq_sub_one {p : ℕ} (hp : Odd p) : 8 ∣ p ^ 2 - 1 := by
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Odd.pos hp)
  apply (Nat.modEq_iff_dvd' h1).1
  have h2 : p % 2 = 1 := Nat.odd_iff.1 hp
  have h3 : p % 8 % 2 = 1 := by rw [Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 8)]; exact h2
  unfold Nat.ModEq
  rw [Nat.pow_mod]
  have h4 : p % 8 < 8 := Nat.mod_lt _ (by norm_num)
  interval_cases (p % 8) <;> simp_all

/-- **`J₂` of a prime power.** `J₂(p^e) = p^(2(e − 1)) (p² − 1)` for `e ≥ 1`. -/
theorem jordanTwo_prime_pow {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    jordanTwo (p ^ e) = p ^ (2 * (e - 1)) * (p ^ 2 - 1) := by
  unfold jordanTwo
  rw [hp.factorization_pow, Finsupp.prod, Finsupp.support_single _ he, Finset.prod_singleton,
    Finsupp.single_eq_same]

/-- **An odd prime factor makes `J₂` a multiple of `8`.** -/
theorem eight_dvd_jordanTwo {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime) (hodd : Odd p) (hpN : p ∣ N) :
    8 ∣ jordanTwo N := by
  unfold jordanTwo Finsupp.prod
  have hmem : p ∈ N.factorization.support := by
    rw [Nat.support_factorization]
    exact Nat.mem_primeFactors.2 ⟨hp, hpN, hN⟩
  exact (eight_dvd_sq_sub_one hodd).trans
    ((Dvd.intro_left _ rfl).trans (Finset.dvd_prod_of_mem _ hmem))

/-- **Half the cusps of `Γ(N)` is odd only for `N = 4`.** For `N ≥ 3`, `J₂(N)/4` is odd exactly when `N = 4`. -/
theorem odd_jordanTwo_div_four_iff {N : ℕ} (hN : 3 ≤ N) : Odd (jordanTwo N / 4) ↔ N = 4 := by
  have hN0 : N ≠ 0 := by omega
  by_cases h : ∃ p, p.Prime ∧ Odd p ∧ p ∣ N
  · obtain ⟨p, hp, hodd, hpN⟩ := h
    obtain ⟨m, hm⟩ := eight_dvd_jordanTwo hN0 hp hodd hpN
    have hne : N ≠ 4 := by
      rintro rfl
      have : p ∣ 2 ^ 2 := by simpa using hpN
      have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow this)
      subst h2
      exact (Nat.not_even_iff_odd.2 hodd) even_two
    have hev : Even (jordanTwo N / 4) := by
      rw [hm, show 8 * m = 4 * (2 * m) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
      exact even_two_mul m
    exact ⟨fun ho => absurd hev (Nat.not_even_iff_odd.2 ho), fun h4 => absurd h4 hne⟩
  · push Not at h
    have h2 : ∀ {d : ℕ}, d.Prime → d ∣ N → d = 2 := by
      intro d hd hdN
      rcases hd.eq_two_or_odd' with h' | h'
      · exact h'
      · exact absurd hdN (h d hd h')
    obtain ⟨e, rfl⟩ : ∃ e, N = 2 ^ e := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hN0 h2⟩
    have he2 : 2 ≤ e := by
      by_contra hlt
      have : 2 ^ e ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [jordanTwo_prime_pow Nat.prime_two (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
    have hval : 2 ^ (2 * (k + 2 - 1)) * (2 ^ 2 - 1) / 4 = 3 * 4 ^ k := by
      rw [show 2 * (k + 2 - 1) = 2 * k + 2 by omega, pow_add, pow_mul]
      norm_num
      rw [show 4 ^ k * 4 * 3 = 4 * (3 * 4 ^ k) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hval]
    constructor
    · intro ho
      have h4k : Odd (4 ^ k) := (Nat.odd_mul.1 ho).2
      have hk0 : k = 0 := by
        by_contra hk
        exact (Nat.not_even_iff_odd.2 h4k) (Nat.even_pow.2 ⟨by decide, hk⟩)
      subst hk0
      norm_num
    · intro h4
      have hk : k + 2 = 2 := Nat.pow_right_injective le_rfl (h4.trans (by norm_num))
      have hk0 : k = 0 := by omega
      subst hk0
      decide

/-- **Half the cusps of `Γ(3)`, `Γ(4)` and `Γ(5)`.** `J₂(N)/4` is `2`, `3` and `6` for `N = 3, 4, 5`. -/
theorem jordanTwo_div_four_three_four_five :
    jordanTwo 3 / 4 = 2 ∧ jordanTwo 4 / 4 = 3 ∧ jordanTwo 5 / 4 = 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show jordanTwo 3 = jordanTwo (3 ^ 1) by norm_num, jordanTwo_prime_pow Nat.prime_three one_ne_zero]
    norm_num
  · rw [show jordanTwo 4 = jordanTwo (2 ^ 2) by norm_num, jordanTwo_prime_pow Nat.prime_two two_ne_zero]
    norm_num
  · rw [show jordanTwo 5 = jordanTwo (5 ^ 1) by norm_num, jordanTwo_prime_pow Nat.prime_five one_ne_zero]
    norm_num

/-! ### Quaternion pairs: a Klein four-group in eight universes, none in the ninth

A Klein four-group of `PSL(2, O)` lifts to two matrices `A` and `B` of `SL(2, O)` with `A² = B² = −1` and
`AB = −BA`, a quaternion pair: an involution of `PSL(2, ℂ)` lifts to a square root of `−1`, and two such lifts that
commuted would make `(AB)² = 1`, so `AB = ±1`. Every tetrahedral group `A₄` contains a Klein four-group. Where `−1`
is a sum of two squares, the matrices `S` and `Y` of `commutator_eq_neg_one` are a quaternion pair; modulo `4` there
is none, so over `ℚ(√−7)` `PSL(2, O)` has no Klein four-group and no tetrahedral group. -/

/-- **Modulo `4`, the corner entries already fail.** For `A = [[a, b], [c, ·]]` and `B = [[e, f], [g, ·]]` over
`ℤ/4`, the corner entries of `A² = −1`, `B² = −1` and `AB + BA = 0` cannot hold together. -/
theorem no_quaternion_pair_zmod_four_entries : ∀ a b c e f g : ZMod 4,
    a * a + b * c = -1 → e * e + f * g = -1 → a * e + b * g + (e * a + f * c) = 0 → False := by
  decide

/-- **No quaternion pair modulo `4`.** There are no `2 × 2` matrices `A` and `B` over `ℤ/4` with `A² = B² = −1` and
`AB = −BA`. -/
theorem no_quaternion_pair_zmod_four (A B : Matrix (Fin 2) (Fin 2) (ZMod 4)) (hA : A * A = -1)
    (hB : B * B = -1) : A * B ≠ -(B * A) := by
  intro hAB
  have hA0 := congrFun (congrFun hA 0) 0
  have hB0 := congrFun (congrFun hB 0) 0
  have hAB0 := congrFun (congrFun hAB 0) 0
  simp [mul_apply, Fin.sum_univ_two] at hA0 hB0 hAB0
  exact no_quaternion_pair_zmod_four_entries (A 0 0) (A 0 1) (A 1 0) (B 0 0) (B 0 1) (B 1 0)
    (by linear_combination hA0) (by linear_combination hB0) (by linear_combination hAB0)

/-- **No quaternion pair through `ℤ/4`.** If a commutative ring `R` maps to `ℤ/4`, there are no `2 × 2` matrices `A`
and `B` over `R` with `A² = B² = −1` and `AB = −BA`. -/
theorem no_quaternion_pair_of_ringHom {R : Type*} [CommRing R] (φ : R →+* ZMod 4)
    (A B : Matrix (Fin 2) (Fin 2) R) (hA : A * A = -1) (hB : B * B = -1) : A * B ≠ -(B * A) := by
  intro hAB
  refine no_quaternion_pair_zmod_four (φ.mapMatrix A) (φ.mapMatrix B) ?_ ?_ ?_
  · rw [← map_mul, hA, map_neg, map_one]
  · rw [← map_mul, hB, map_neg, map_one]
  · rw [← map_mul, ← map_mul, ← map_neg, hAB]

/-- **The ninth field has no quaternion pair.** Over the ring of integers `ℤ[ω]`, `ω² = ω − 2`, of `ℚ(√−7)`, there
are no `2 × 2` matrices `A` and `B` with `A² = B² = −1` and `AB = −BA`: reduce by `ω ↦ 2`. -/
theorem no_quaternion_pair_seven (A B : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ (-2) 1)) (hA : A * A = -1)
    (hB : B * B = -1) : A * B ≠ -(B * A) :=
  no_quaternion_pair_of_ringHom toZModFour.toRingHom A B hA hB

/-- **A quaternion pair from two squares.** If `a² + b² = −1` in `R`, then `S = [[0, −1], [1, 0]]` and
`Y = [[a, b], [b, −a]]` satisfy `S² = Y² = −1` and `SY = −YS`. -/
theorem quaternion_pair_of_sq_add_sq {R : Type*} [CommRing R] (a b : R) (h : a ^ 2 + b ^ 2 = -1) :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, A * A = -1 ∧ B * B = -1 ∧ A * B = -(B * A) := by
  refine ⟨!![0, -1; 1, 0], !![a, b; b, -a], ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination h
  · rw [mul_fin_two, mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- A quaternion pair over `R`: `2 × 2` matrices `A` and `B` with `A² = B² = −1` and `AB = −BA`. -/
def HasQuaternionPair (R : Type*) [CommRing R] : Prop :=
  ∃ A B : Matrix (Fin 2) (Fin 2) R, A * A = -1 ∧ B * B = -1 ∧ A * B = -(B * A)

/-- **Exactly one of the nine has no quaternion pair.** Over the rings of integers of `ℚ(√−d)`,
`d = 1, 2, 3, 11, 19, 43, 67, 163`, there is a quaternion pair, and over that of `ℚ(√−7)` there is none. -/
theorem quaternion_pairs :
    (HasQuaternionPair (QuadraticAlgebra ℤ (-1) 0) ∧ HasQuaternionPair (QuadraticAlgebra ℤ (-2) 0) ∧
      HasQuaternionPair (QuadraticAlgebra ℤ (-1) 1) ∧ HasQuaternionPair (QuadraticAlgebra ℤ (-3) 1) ∧
      HasQuaternionPair (QuadraticAlgebra ℤ (-5) 1) ∧ HasQuaternionPair (QuadraticAlgebra ℤ (-11) 1) ∧
      HasQuaternionPair (QuadraticAlgebra ℤ (-17) 1) ∧ HasQuaternionPair (QuadraticAlgebra ℤ (-41) 1)) ∧
    ¬ HasQuaternionPair (QuadraticAlgebra ℤ (-2) 1) := by
  obtain ⟨h₁, h₂, h₃, h₁₁, h₁₉, h₄₃, h₆₇, h₁₆₃⟩ := neg_one_sq_add_sq
  refine ⟨⟨quaternion_pair_of_sq_add_sq _ _ h₁, quaternion_pair_of_sq_add_sq _ _ h₂,
    quaternion_pair_of_sq_add_sq _ _ h₃, quaternion_pair_of_sq_add_sq _ _ h₁₁,
    quaternion_pair_of_sq_add_sq _ _ h₁₉, quaternion_pair_of_sq_add_sq _ _ h₄₃,
    quaternion_pair_of_sq_add_sq _ _ h₆₇, quaternion_pair_of_sq_add_sq _ _ h₁₆₃⟩, ?_⟩
  rintro ⟨A, B, hA, hB, hAB⟩
  exact no_quaternion_pair_seven A B hA hB hAB

end LevelOneTwist
