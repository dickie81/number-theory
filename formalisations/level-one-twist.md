# At level one, fermions come in even numbers, except over `ℚ(√−7)`

**Lean:** `LevelOneTwist.commutator_eq_neg_one`, `LevelOneTwist.even_of_commutator`, `LevelOneTwist.even_twist`,
`LevelOneTwist.even_twist_eight`, `LevelOneTwist.odd_twist_seven`, `LevelOneTwist.twists_complex`,
`LevelOneTwist.odd_twist_seven_iff`, `LevelOneTwist.even_twist_zmod_prime` and the others listed below (`lib/core/LevelOneTwist.lean`):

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

def chi (a b c d : ZMod 4) : ZMod 4 :=
  if c * c = 1 then c * (a + d + 1) else if b * b = 1 then -b * (a + d + 1) else a - 1 + b + c

theorem chi_mul : ∀ a b c d : ZMod 4, a * d - b * c = 1 → ∀ e f g h : ZMod 4, e * h - f * g = 1 →
    chi (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) = chi a b c d + chi e f g h

def character : SpecialLinearGroup (Fin 2) (ZMod 4) →* Multiplicative (ZMod 4)
def toZModFour : QuadraticAlgebra ℤ (-2) 1 →ₐ[ℤ] ZMod 4  -- ω ↦ 2
def characterSeven : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1) →* Multiplicative (ZMod 4)

theorem characterSeven_neg_one (g : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1))
    (hg : (g : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ (-2) 1)) = -1) :
    characterSeven g = Multiplicative.ofAdd 2

theorem odd_twist_seven {K : Type*} [Field K] (i : K) (hi : i ^ 2 = -1) :
    ∃ ρ : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1) →* GL (Fin 1) K,
      ∀ g : SpecialLinearGroup (Fin 2) (QuadraticAlgebra ℤ (-2) 1),
        (g : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ (-2) 1)) = -1 → (ρ g : Matrix (Fin 1) (Fin 1) K) = -1

theorem not_onlyEvenTwists_seven {K : Type*} [Field K] (i : K) (hi : i ^ 2 = -1) :
    ¬ OnlyEvenTwists (QuadraticAlgebra ℤ (-2) 1) K

theorem character_map_neg_one {R : Type*} [CommRing R] (f : R →+* ZMod 4) (g : SpecialLinearGroup (Fin 2) R)
    (hg : (g : Matrix (Fin 2) (Fin 2) R) = -1) :
    character (SpecialLinearGroup.map f g) = Multiplicative.ofAdd 2

theorem odd_twist_of_ringHom {R : Type*} [CommRing R] (f : R →+* ZMod 4) {K : Type*} [Field K] (i : K)
    (hi : i ^ 2 = -1) :
    ∃ ρ : SpecialLinearGroup (Fin 2) R →* GL (Fin 1) K,
      ∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
        (ρ g : Matrix (Fin 1) (Fin 1) K) = -1

theorem not_onlyEvenTwists_of_ringHom {R : Type*} [CommRing R] (f : R →+* ZMod 4) {K : Type*} [Field K] (i : K)
    (hi : i ^ 2 = -1) : ¬ OnlyEvenTwists R K

theorem even_twist_of_not_square {R : Type*} [CommRing R] {K : Type*} [Field K] (hK : ∀ x : K, x ^ 2 ≠ -1) :
    OnlyEvenTwists R K

theorem odd_twist_seven_iff {K : Type*} [Field K] :
    ¬ OnlyEvenTwists (QuadraticAlgebra ℤ (-2) 1) K ↔ ∃ i : K, i ^ 2 = -1

theorem even_twist_zmod_prime (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] (hK : (2 : K) ≠ 0) :
    OnlyEvenTwists (ZMod p) K

theorem not_onlyEvenTwists_zmod {N : ℕ} (hN : 4 ∣ N) {K : Type*} [Field K] (i : K) (hi : i ^ 2 = -1) :
    ¬ OnlyEvenTwists (ZMod N) K

theorem det_eq_zero_of_odd_twist {R : Type*} [CommRing R] {K : Type*} [Field K] (hK : (2 : K) ≠ 0) {d : ℕ}
    (hd : Odd d) (ρ : SpecialLinearGroup (Fin 2) R →* GL (Fin d) K)
    (hρ : ∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
      (ρ g : Matrix (Fin d) (Fin d) K) = -1)
    (B : Matrix (Fin d) (Fin d) K)
    (hB : (ρ S : Matrix (Fin d) (Fin d) K)ᵀ * B * (ρ S : Matrix (Fin d) (Fin d) K) = B) : B.det = 0

def liftsFour : List (ℤ × ℤ × ℤ × ℤ)  -- 48 integer matrices (a, b, c, d) of determinant 1

theorem liftsFour_spec : ∀ a b c d : ZMod 4, a * d - b * c = 1 →
    ∃ t ∈ liftsFour, t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 1 ∧ ((t.1 : ℤ) : ZMod 4) = a ∧
      ((t.2.1 : ℤ) : ZMod 4) = b ∧ ((t.2.2.1 : ℤ) : ZMod 4) = c ∧ ((t.2.2.2 : ℤ) : ZMod 4) = d

theorem map_intCast_zmod_four_surjective :
    Function.Surjective (SpecialLinearGroup.map (Int.castRingHom (ZMod 4)) :
      SpecialLinearGroup (Fin 2) ℤ →* SpecialLinearGroup (Fin 2) (ZMod 4))

theorem comp_map_toZModFour_intCast {M : Type*} [Monoid M] (ρ : SpecialLinearGroup (Fin 2) (ZMod 4) →* M) :
    (ρ.comp (SpecialLinearGroup.map toZModFour.toRingHom)).comp
        (SpecialLinearGroup.map (Int.castRingHom (QuadraticAlgebra ℤ (-2) 1))) =
      ρ.comp (SpecialLinearGroup.map (Int.castRingHom (ZMod 4)))

theorem range_restrict_intCast {G : Type*} [Group G] (ρ : SpecialLinearGroup (Fin 2) (ZMod 4) →* G) :
    ((ρ.comp (SpecialLinearGroup.map toZModFour.toRingHom)).comp
        (SpecialLinearGroup.map (Int.castRingHom (QuadraticAlgebra ℤ (-2) 1)))).range = ρ.range

theorem characterSeven_S_T :
    characterSeven (SpecialLinearGroup.map (Int.castRingHom (QuadraticAlgebra ℤ (-2) 1)) ModularGroup.S) =
        Multiplicative.ofAdd 1 ∧
      characterSeven (SpecialLinearGroup.map (Int.castRingHom (QuadraticAlgebra ℤ (-2) 1)) ModularGroup.T) =
        Multiplicative.ofAdd 1

def T {R : Type*} [CommRing R] : SpecialLinearGroup (Fin 2) R  -- [[1, 1], [0, 1]]

lemma ST_cube {R : Type*} [CommRing R] : ((S : SpecialLinearGroup (Fin 2) R) * T) ^ 3 = S ^ 2

theorem map_neg_one_of_map_T {R : Type*} [CommRing R] {M : Type*} [CommGroup M]
    (ψ : SpecialLinearGroup (Fin 2) R →* M) (hT : ψ T = 1) (g : SpecialLinearGroup (Fin 2) R)
    (hg : (g : Matrix (Fin 2) (Fin 2) R) = -1) : ψ g = 1

theorem twist_one_T_ne_one {R : Type*} [CommRing R] {K : Type*} [Field K] (hK : (2 : K) ≠ 0)
    (ρ : SpecialLinearGroup (Fin 2) R →* GL (Fin 1) K)
    (hρ : ∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
      (ρ g : Matrix (Fin 1) (Fin 1) K) = -1) : ρ T ≠ 1

theorem trace_eq_zero_of_commutator {G : Type*} [Group G] {K : Type*} [Field K] (hK : (2 : K) ≠ 0) {d : ℕ}
    (ρ : G →* GL (Fin d) K) (g h : G) (hρ : (ρ ⁅g, h⁆ : Matrix (Fin d) (Fin d) K) = -1) :
    (ρ g : Matrix (Fin d) (Fin d) K).trace = 0

theorem trace_twist_S_eq_zero {R : Type*} [CommRing R] (a b : R) (h : a ^ 2 + b ^ 2 = -1) {K : Type*} [Field K]
    (hK : (2 : K) ≠ 0) {d : ℕ} (ρ : SpecialLinearGroup (Fin 2) R →* GL (Fin d) K)
    (hρ : ∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
      (ρ g : Matrix (Fin d) (Fin d) K) = -1) : (ρ S : Matrix (Fin d) (Fin d) K).trace = 0

def TracelessTwists (R : Type*) [CommRing R] (K : Type*) [Field K] : Prop :=
  ∀ (d : ℕ) (ρ : SpecialLinearGroup (Fin 2) R →* GL (Fin d) K),
    (∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
      (ρ g : Matrix (Fin d) (Fin d) K) = -1) → (ρ S : Matrix (Fin d) (Fin d) K).trace = 0

theorem tracelessTwists_eight {K : Type*} [Field K] (hK : (2 : K) ≠ 0) :
    TracelessTwists (QuadraticAlgebra ℤ (-1) 0) K ∧ TracelessTwists (QuadraticAlgebra ℤ (-2) 0) K ∧
      TracelessTwists (QuadraticAlgebra ℤ (-1) 1) K ∧ TracelessTwists (QuadraticAlgebra ℤ (-3) 1) K ∧
      TracelessTwists (QuadraticAlgebra ℤ (-5) 1) K ∧ TracelessTwists (QuadraticAlgebra ℤ (-11) 1) K ∧
      TracelessTwists (QuadraticAlgebra ℤ (-17) 1) K ∧ TracelessTwists (QuadraticAlgebra ℤ (-41) 1) K

theorem I_mul_trace_eq {K : Type*} [Field K] (hK : (2 : K) ≠ 0) {d : ℕ} (i : K) (hi : i ^ 2 = -1)
    (M : Matrix (Fin d) (Fin d) K) (hM : M * M = -1) :
    ∃ n : ℕ, i * M.trace = d - 2 * n

theorem trace_ne_zero_of_odd_twist {R : Type*} [CommRing R] {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (hd : Odd d) (ρ : SpecialLinearGroup (Fin 2) R →* GL (Fin d) K)
    (hρ : ∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
      (ρ g : Matrix (Fin d) (Fin d) K) = -1) : (ρ S : Matrix (Fin d) (Fin d) K).trace ≠ 0

theorem not_tracelessTwists_seven {K : Type*} [Field K] [CharZero K] (i : K) (hi : i ^ 2 = -1) :
    ¬ TracelessTwists (QuadraticAlgebra ℤ (-2) 1) K

theorem weighted_trace_odd {R : Type*} [CommRing R] {K : Type*} [Field K] [CharZero K] {d : ℕ} (hd : Odd d)
    (i : K) (hi : i ^ 2 = -1) (ρ : Fin 5 → (SpecialLinearGroup (Fin 2) R →* GL (Fin d) K))
    (hρ : ∀ k, ∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
      (ρ k g : Matrix (Fin d) (Fin d) K) = -1) :
    ∃ a : ℤ, Odd a ∧ i * (6 * (ρ 0 S : Matrix (Fin d) (Fin d) K).trace +
      3 * (ρ 1 S : Matrix (Fin d) (Fin d) K).trace + 3 * (ρ 2 S : Matrix (Fin d) (Fin d) K).trace +
      2 * (ρ 3 S : Matrix (Fin d) (Fin d) K).trace + (ρ 4 S : Matrix (Fin d) (Fin d) K).trace) = a

theorem rank_le_of_invariant_form {K : Type*} [Field K] [CharZero K] {d : ℕ} (i : K) (hi : i ^ 2 = -1)
    (M : Matrix (Fin d) (Fin d) K) (hM : M * M = -1) (B : Matrix (Fin d) (Fin d) K)
    (hB : Mᵀ * B * M = B) :
    ∃ n : ℕ, n ≤ d ∧ i * M.trace = d - 2 * n ∧ B.rank ≤ 2 * n ∧ B.rank ≤ 2 * (d - n)

theorem rank_le_of_twist {R : Type*} [CommRing R] {K : Type*} [Field K] [CharZero K] {d : ℕ} (i : K)
    (hi : i ^ 2 = -1) (ρ : SpecialLinearGroup (Fin 2) R →* GL (Fin d) K)
    (hρ : ∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
      (ρ g : Matrix (Fin d) (Fin d) K) = -1)
    (B : Matrix (Fin d) (Fin d) K)
    (hB : (ρ S : Matrix (Fin d) (Fin d) K)ᵀ * B * (ρ S : Matrix (Fin d) (Fin d) K) = B) :
    ∃ n : ℕ, n ≤ d ∧ i * (ρ S : Matrix (Fin d) (Fin d) K).trace = d - 2 * n ∧ B.rank ≤ 2 * min n (d - n)

theorem rank_le_two_of_triplet {R : Type*} [CommRing R] {K : Type*} [Field K] [CharZero K]
    (ρ : SpecialLinearGroup (Fin 2) R →* GL (Fin 3) K)
    (hρ : ∀ g : SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R) = -1 →
      (ρ g : Matrix (Fin 3) (Fin 3) K) = -1)
    (B : Matrix (Fin 3) (Fin 3) K)
    (hB : (ρ S : Matrix (Fin 3) (Fin 3) K)ᵀ * B * (ρ S : Matrix (Fin 3) (Fin 3) K) = B) : B.rank ≤ 2

theorem twists_complex :
    (OnlyEvenTwists (QuadraticAlgebra ℤ (-1) 0) ℂ ∧ OnlyEvenTwists (QuadraticAlgebra ℤ (-2) 0) ℂ ∧
      OnlyEvenTwists (QuadraticAlgebra ℤ (-1) 1) ℂ ∧ OnlyEvenTwists (QuadraticAlgebra ℤ (-3) 1) ℂ ∧
      OnlyEvenTwists (QuadraticAlgebra ℤ (-5) 1) ℂ ∧ OnlyEvenTwists (QuadraticAlgebra ℤ (-11) 1) ℂ ∧
      OnlyEvenTwists (QuadraticAlgebra ℤ (-17) 1) ℂ ∧ OnlyEvenTwists (QuadraticAlgebra ℤ (-41) 1) ℂ) ∧
      ¬ OnlyEvenTwists (QuadraticAlgebra ℤ (-2) 1) ℂ

def jordanTwo (N : ℕ) : ℕ := N.factorization.prod fun p e => p ^ (2 * (e - 1)) * (p ^ 2 - 1)

theorem jordanTwo_prime_pow {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    jordanTwo (p ^ e) = p ^ (2 * (e - 1)) * (p ^ 2 - 1)

theorem eight_dvd_jordanTwo {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime) (hodd : Odd p) (hpN : p ∣ N) :
    8 ∣ jordanTwo N

theorem odd_jordanTwo_div_four_iff {N : ℕ} (hN : 3 ≤ N) : Odd (jordanTwo N / 4) ↔ N = 4

theorem jordanTwo_div_four_three_four_five :
    jordanTwo 3 / 4 = 2 ∧ jordanTwo 4 / 4 = 3 ∧ jordanTwo 5 / 4 = 6

theorem no_quaternion_pair_zmod_four_entries : ∀ a b c e f g : ZMod 4,
    a * a + b * c = -1 → e * e + f * g = -1 → a * e + b * g + (e * a + f * c) = 0 → False

theorem no_quaternion_pair_zmod_four (A B : Matrix (Fin 2) (Fin 2) (ZMod 4)) (hA : A * A = -1)
    (hB : B * B = -1) : A * B ≠ -(B * A)

theorem no_quaternion_pair_of_ringHom {R : Type*} [CommRing R] (φ : R →+* ZMod 4)
    (A B : Matrix (Fin 2) (Fin 2) R) (hA : A * A = -1) (hB : B * B = -1) : A * B ≠ -(B * A)

theorem no_quaternion_pair_seven (A B : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ (-2) 1)) (hA : A * A = -1)
    (hB : B * B = -1) : A * B ≠ -(B * A)

theorem quaternion_pair_of_sq_add_sq {R : Type*} [CommRing R] (a b : R) (h : a ^ 2 + b ^ 2 = -1) :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, A * A = -1 ∧ B * B = -1 ∧ A * B = -(B * A)

def HasQuaternionPair (R : Type*) [CommRing R] : Prop :=
  ∃ A B : Matrix (Fin 2) (Fin 2) R, A * A = -1 ∧ B * B = -1 ∧ A * B = -(B * A)

theorem quaternion_pairs :
    (HasQuaternionPair (QuadraticAlgebra ℤ (-1) 0) ∧ HasQuaternionPair (QuadraticAlgebra ℤ (-2) 0) ∧
      HasQuaternionPair (QuadraticAlgebra ℤ (-1) 1) ∧ HasQuaternionPair (QuadraticAlgebra ℤ (-3) 1) ∧
      HasQuaternionPair (QuadraticAlgebra ℤ (-5) 1) ∧ HasQuaternionPair (QuadraticAlgebra ℤ (-11) 1) ∧
      HasQuaternionPair (QuadraticAlgebra ℤ (-17) 1) ∧ HasQuaternionPair (QuadraticAlgebra ℤ (-41) 1)) ∧
    ¬ HasQuaternionPair (QuadraticAlgebra ℤ (-2) 1)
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
the argument does not reach it, and the conclusion is false there. `chi` is a character of order four of
`SL(2, ℤ/4)` (`chi_mul`), with `chi(−1) = 2`. For a unit `c` it is the Bruhat decomposition
`[[a, b], [c, d]] = Tᵃᶜ [[0, −c], [c, 0]] Tᵈᶜ` (`c⁻¹ = c` in `ℤ/4`) with `T = [[1, 1], [0, 1]] ↦ 1` and
`[[0, −c], [c, 0]] ↦ c`; for a unit `b` the same with the lower unipotents; the other matrices are `1` modulo `2`.
Composed with `ω ↦ 2` (`toZModFour`) it gives `characterSeven`, which sends `−1` to `2`
(`characterSeven_neg_one`), and `g ↦ i^χ(g)` is a representation of dimension one sending `−1` to `−1`
(`odd_twist_seven`). So over `ℂ`, of the nine rings exactly the ninth has a twist of odd dimension
(`twists_complex`). The construction works for any ring with a map to `ℤ/4` (`character_map_neg_one`,
`odd_twist_of_ringHom`, `not_onlyEvenTwists_of_ringHom`).

The square root of `−1` is necessary. In `SL(2, R)`, for any `R`, `−1 = S²`, so a twist of dimension `d` has
`(det ρ(S))² = det ρ(−1) = (−1)^d`; if `−1` is not a square in `K`, then `d` is even (`even_twist_of_not_square`).
For the ring of integers of `ℚ(√−7)` that is the only condition: there is a twist of odd dimension over `K` exactly
when `−1` is a square in `K` (`odd_twist_seven_iff`). The same determinant shows that a twist of odd dimension has no
nondegenerate invariant bilinear form: if `ρ(S)ᵀ B ρ(S) = B` then `det B = (det ρ(S))² det B = −det B`, so `B` is
singular (`det_eq_zero_of_odd_twist`). Not formalised: over `ℂ` a twist of odd dimension is isomorphic neither to its
dual nor to its complex conjugate, since `det ρ(S) = ±i` while both of those have `∓i` at `S`; and a symmetric
invariant form has even rank, because `ρ(S)² = −1` makes `B ρ(S)` antisymmetric. A bound on the rank of every
invariant form, symmetric or not, is proved below (`rank_le_of_twist`).

The finite groups `SL(2, ℤ/N)`: for `N` prime, `−1` is a sum of two squares in `ℤ/N` (Mathlib's `ZMod.sq_add_sq`), so
every twist over a field of characteristic not `2` has even dimension (`even_twist_zmod_prime`). For `4 ∣ N` and `K`
containing a square root of `−1`, the character through `ℤ/N → ℤ/4` is a twist of dimension one
(`odd_twist_of_ringHom`), so not every twist over `K` is even (`not_onlyEvenTwists_zmod`).

The modular group inside. `SL(2, ℤ)` is a subgroup of `SL(2, O)` for the ring of `ℚ(√−7)`, and the composite
`ℤ → O → ℤ/4` is reduction modulo `4`, so a representation `ρ ∘ (ω ↦ 2)` of `SL(2, O)` restricts to `SL(2, ℤ)` as
`ρ` composed with reduction modulo `4` (`comp_map_toZModFour_intCast`). Reduction modulo `4` maps `SL(2, ℤ)` onto
`SL(2, ℤ/4)` (`map_intCast_zmod_four_surjective`): `liftsFour` lists an integer matrix of determinant `1` over each
of the 48 elements, and `liftsFour_spec` checks the list by evaluation. So the restriction has the same image as `ρ`
(`range_restrict_intCast`), and a subspace invariant under `SL(2, ℤ)` is invariant under `SL(2, O)`: an irreducible
representation of `SL(2, ℤ/4)` stays irreducible on `SL(2, ℤ)` (this consequence is not stated in Lean). The
character of order four takes the value `1` on Mathlib's `ModularGroup.S = [[0, −1], [1, 0]]` and
`ModularGroup.T = [[1, 1], [0, 1]]` (`characterSeven_S_T`), so `g ↦ i^χ(g)` sends both to `i`.

A twist of dimension one never fixes `T`. In `SL(2, R)`, for any `R`, `(ST)³ = S²` (`ST_cube`); so a homomorphism `ψ`
to a commutative group with `ψ(T) = 1` has `ψ(S)³ = ψ(S)²`, hence `ψ(S) = 1` and `ψ(−1) = ψ(S)² = 1`
(`map_neg_one_of_map_T`). Applied to the determinant of a twist of dimension one, which sends `−1` to `−1`, this gives
`ρ(T) ≠ 1` over a field of characteristic not `2` (`twist_one_T_ne_one`).

The trace of `S`. If a representation sends a commutator `⁅g, h⁆` to `−1`, then `ρ(g) ρ(h) = −ρ(h) ρ(g)`, so
`ρ(h)⁻¹ ρ(g) ρ(h) = −ρ(g)` and `tr ρ(g) = −tr ρ(g)`, which is `0` over a field of characteristic not `2`
(`trace_eq_zero_of_commutator`). With `g = S` and `h = Y`: where `−1` is a sum of two squares, every twist sends `S`
to a matrix of trace zero (`trace_twist_S_eq_zero`), in particular in the eight rings (`tracelessTwists_eight`). If
`M² = −1` and `i² = −1`, then `P = (1 − iM)/2` is idempotent, so its trace `(d − i tr M)/2` is its rank `n`
(Mathlib's `LinearMap.IsProj.trace`), and `i · tr M = d − 2n` (`I_mul_trace_eq`); `n` is the dimension of the
eigenspace of `i`, since `MP = iP`. Over a field of characteristic zero, a twist of odd dimension `d` therefore has
`tr ρ(S) ≠ 0`, taking `i = det ρ(S)` (`trace_ne_zero_of_odd_twist`); the character of dimension one of the ninth ring
is one (`not_tracelessTwists_seven`). For five twists of one odd dimension, `i` times the sum of their traces at `S`
weighted `6, 3, 3, 2, 1` is `15d` minus an even number, an odd integer (`weighted_trace_odd`).

An invariant form pairs the two eigenspaces. If `M² = −1`, `i² = −1` and `Mᵀ B M = B`, and `MX = cX` with `c² = −1`,
then `Xᵀ B X = (MX)ᵀ B (MX) = c² Xᵀ B X = −Xᵀ B X`, so `Xᵀ B X = 0`: the form `B` vanishes on the eigenspace of `i`,
the range of `P = (1 − iM)/2`, and on that of `−i`, the range of `Q = (1 + iM)/2`. Since `P + Q = 1`,
`B = Pᵀ B Q + Qᵀ B P`, and each term has rank at most the smaller of `rank P = n` and `rank Q = d − n`; so over a field
of characteristic zero `rank B ≤ 2 min(n, d − n)`, with `i · tr M = d − 2n` as before (`rank_le_of_invariant_form`).
The form need not be symmetric. For a twist take `M = ρ(S)` (`rank_le_of_twist`); for a twist of dimension three,
with `i = det ρ(S)`, the rank is at most `2` (`rank_le_two_of_triplet`). The bound is `d − |d − 2n|`, so at least
`|i · tr ρ(S)|` dimensions are left in the kernel of `B`.

Half the cusps of `Γ(N)`. Jordan's totient `J₂(N) = N² ∏_{p ∣ N} (1 − 1/p²)` is defined as the product of
`p^(2(e − 1)) (p² − 1)` over the prime powers `p^e` that exactly divide `N` (`jordanTwo`, `jordanTwo_prime_pow`). An
odd prime `p` has `8 ∣ p² − 1`, so if one divides `N` then `8 ∣ J₂(N)` (`eight_dvd_jordanTwo`); otherwise `N = 2^e`
and `J₂(N)/4 = 3 · 4^(e − 2)` for `e ≥ 2`. So for `N ≥ 3`, `J₂(N)/4` is odd exactly when `N = 4`
(`odd_jordanTwo_div_four_iff`), and it is `2`, `3` and `6` for `N = 3, 4, 5` (`jordanTwo_div_four_three_four_five`).

Quaternion pairs. Two `2 × 2` matrices `A` and `B` with `A² = B² = −1` and `AB = −BA` are a quaternion pair. Where
`a² + b² = −1`, the half-turn `S` and `Y = [[a, b], [b, −a]]` of `commutator_eq_neg_one` are one
(`quaternion_pair_of_sq_add_sq`). Modulo `4` there is none: the corner entries of `A² = −1`, `B² = −1` and
`AB + BA = 0` already have no common solution, checked on all `4⁶` cases (`no_quaternion_pair_zmod_four_entries`,
`no_quaternion_pair_zmod_four`). So there is none over a ring that maps to `ℤ/4` (`no_quaternion_pair_of_ringHom`), in
particular over the ring of integers of `ℚ(√−7)` (`no_quaternion_pair_seven`), and of the nine rings exactly that one
has none (`quaternion_pairs`). A Klein four-group of `PSL(2, O)` lifts to a quaternion pair in `SL(2, O)`, since an
involution of `PSL(2, ℂ)` lifts to a square root of `−1` and two commuting lifts would give `(AB)² = 1`; and every
tetrahedral group `A₄` contains a Klein four-group. So over `ℚ(√−7)` the group `PSL(2, O)` has neither, while in the
other eight the images of `S` and `Y` generate a Klein four-group.

The theorems depend on `propext`, `Classical.choice` and `Quot.sound` only (`lib/check/CheckAll.lean`).

## Why it is here

A Bianchi universe of level one has space `PSL(2, O)\ℍ³`. A spinor field on it is a spinor field on `ℍ³` that is
equivariant under `SL(2, O)`, acting on spinors through `SL(2, ℂ)` and on the internal space `V` of gauge and flavour
indices through a representation `ρ`, the twist. The element `−1` moves no point of `ℍ³` but acts on spinors as `−1`,
so equivariance forces `ρ(−1) = −1` wherever the field is not zero. The twist respects the gauge theory, so it
preserves each isotypic component of `V` under the gauge group, the fields of one kind; restricted to one it is again
a twist, and so each kind has even total dimension. For `e^c`, the only left-handed field that is a singlet of
`SU(3) × SU(2)` with `Y = 1`, the total dimension is the number of generations. So in these eight universes the
number of generations is even at level one; three generations need a smaller group than `SL(2, O)`, a level, or the
ninth field. (A level need not drop `−1`: over `ℤ[i]`, `Γ₀(3)` keeps it, and `[[a, b], [c, d]] ↦ λ(d mod 3)`, with `λ`
a character of order `8` of `𝔽₉^×`, sends it to `−1`.) The case `d = 1` says that no character of `SL(2, O)`, so neither a spin structure on the orbifold
nor a twist by one `U(1)` charge, sends `−1` to `−1`.

Over `ℚ(√−7)` the obstruction is absent for a single field: `SL(2, O)` maps onto `SL(2, ℤ/4)`, whose abelianisation is
`ℤ/4` with `−1` of order `2`, so there is a character with values in `{±1, ±i}` and `−1 ↦ −1` (`odd_twist_seven`).
An odd number of generations, three in particular, is then possible at level one, for instance three copies of that
character on `e^c`; nothing here selects three. A Majorana mass that respects such a twist is singular
(`det_eq_zero_of_odd_twist`), so a family of odd size has none of full rank; with the even rank of a symmetric
invariant form, it leaves an odd number of its fermions massless. More precisely, a Majorana mass `ψᵀ B ψ` that
respects the twist pairs the fermions on which `S` acts by `i` with those on which it acts by `−i`
(`rank_le_of_twist`), so at least `|i · tr ρ(S)|` of the family stay massless, and in a triplet at least one
(`rank_le_two_of_triplet`). This is anomaly matching for the count below: a mass pairs a fermion of charge `1` with
one of charge `−1`, which together count `0`, so what the count does not cancel stays massless.

The modular group `SL(2, ℤ)`, which preserves the vertical half-plane of `ℍ³` over the real axis, sits inside
`SL(2, O)`, and there the twists of the ninth universe through `SL(2, ℤ/4)` become representations of
`Γ′₄ = SL(2, ℤ)/Γ(4)` with the same images (`range_restrict_intCast`): the finite group of modular flavour symmetry at
level `4`, with its hatted representations. The twist of dimension one sends `S` and `T` to `i`
(`characterSeven_S_T`), as does the multiplier of `η⁶` in weight `3`: `η⁶(τ + 1) = i η⁶(τ)` and
`τ⁻³ η⁶(−1/τ) = i η⁶(τ)`, checked numerically for this note and not formalised.

A twisted spinor field has continuous spectrum at a cusp, and so rings, only if the cusp group fixes a vector of
`spinor ⊗ twist` (Bär, J. Differential Geom. 54 (2000), for the untwisted case). The translation `T` lies in the cusp
group at `∞` of every `SL(2, O)` and acts trivially on spinors, so a twist that rings has a vector fixed by `ρ(T)`;
by `twist_one_T_ne_one` no twist of dimension one does. A single generation never rings, in any of the nine
universes, and the same holds for any group containing `SL(2, ℤ)` (apply the theorem with `R = ℤ`). The criterion
and the reading are not formalised.

The trace of `S` is an anomaly. `S` has order four and `S² = −1`, so restricted to `⟨S⟩` a twist gives each Weyl
fermion a charge in `ℤ/4`, `1` where `ρ(S)` acts by `i` and `−1` where it acts by `−i`, whose square is fermion parity:
the symmetry type `(Spin × ℤ₄)/ℤ₂`, named by Tachikawa and Yonekura (arXiv:1805.02772, §3.4), a case of Hsieh's
`(Spin × G)/ℤ₂` (arXiv:1808.02881). Its anomaly in four dimensions lies in `ℤ/16` (García-Etxebarria and Montero,
JHEP 08 (2019) 003, arXiv:1808.00009, eq. (4.14)), and it is the number of Weyl fermions of charge `1` minus the
number of charge `−1`, each component counted with its gauge multiplicity (Hsieh, eqs. (2.49)–(2.50) at `m = 2`, and
footnote 11); on a family with twist `ρ` that number is `−i · tr ρ(S)`, up to an overall sign. In the eight universes
it vanishes for every twist, kind by kind (`tracelessTwists_eight`); other cyclic subgroups can still carry anomalies
there (`⟨ST⟩`, with `(ST)³ = −1`, has one in `ℤ/9`, which a reviewer found nonzero on a doublet of `T′`). In the ninth,
a kind with an odd number of generations has an odd count (`trace_ne_zero_of_odd_twist`), and the fifteen Weyl
fermions of one generation of the Standard Model, `Q, u^c, d^c, L, e^c` with multiplicities `6, 3, 3, 2, 1` from
colour and isospin, give an odd total in an odd number of generations (`weighted_trace_odd`), which is not a multiple
of `16`, whatever twists the kinds carry. So if the twist is gauged, and no Green–Schwarz term or inflow cancels the
anomaly, an odd number of generations in the ninth universe needs a further sector with an odd count. A gapped sector
that keeps the symmetry carries only even counts (Córdova and Ohmori, arXiv:1912.13069), so the sector is gapless: more
fermions with an odd count, possibly a single one, for instance right-handed neutrinos. With Yukawa couplings of full
rank to a Higgs without twist, `u^c, d^c` carry the dual of the twist of `Q` and `e^c` that of `L`, the total is the
count of `L`'s twist alone, and `ν^c` with the dual of `L`'s twist cancels it exactly. García-Etxebarria and Montero
made the argument for a `ℤ₄` built from `B − L` and hypercharge, chosen by hand; here the geometry imposes one. No
element of the Standard Model's gauge group acts as `−1` on every fermion, so a twist acts through flavour, `B − L` or
another new symmetry. The anomaly belongs to the field theory with this symmetry, on every background that carries the
structure, not to the orbifold, whose part is to impose the symmetry. The anomaly, its value, and the reading are not
formalised; the theorems are about traces, and a nonzero count on `⟨S⟩` is an obstruction for the whole twisting
group, while a zero count is not a cancellation.

For `N ≥ 3` the groups `SL(2, ℤ/N)` are the double covers `Γ′_N` of the finite modular groups `Γ_N` of modular
flavour symmetry (for `N = 2`, `−1 = 1` and `Γ′₂ = Γ₂`). The modular forms of weight `k` for `Γ(N)` carry a
representation of `Γ′_N` in which `−1` acts as `(−1)^k`, because `f|ₖ(−1) = (−1)^k f`; for odd `k` these
representations send `−1` to `−1`, so they are twists in the sense here (for `S₄′` they are the hatted
representations of Novichkov, Penedo and Petcov). So for odd prime `N`, including `Γ′₃ = T′`, `Γ′₅ = A₅′` and `Γ′₇`, every multiplet of modular forms of odd
weight has even dimension, while `Γ′₄ = S₄′ = SL(2, ℤ/4)` has a triplet of weight one (Novichkov, Penedo and Petcov,
Nucl. Phys. B 963 (2021) 115301, arXiv:2006.03058). For every `N` not divisible by `4`, `−1` is a sum of two squares
modulo `N` (modulo each odd prime power by Hensel's lemma, and modulo `2`), so the even dimension holds for those `N`
too; that step is not formalised. Matter fields in those models need not send `−1` to `−1`; the constraint is on the
forms.

The generations as zero modes. The usual count of chiral generations is the index of a Dirac operator on an internal
space. Take the internal space to be the modular plane, the copy of `ℍ²` in `ℍ³` on which `SL(2, ℤ)` acts, on the
cover that sees the twisting group of least level: the modular curve `X(N)` of `Γ(N)`, with `N` the generator of the
level's intersection with `ℤ`, `N = 5` for `d = 1, 19`, `N = 4` for `d = 7` and `N = 3` for the other six. For `N ≥ 3`
the forms of weight `k` on `Γ(N)` are the sections of `ω^k`, with `ω² = K(C)`, `K` the canonical bundle and `C` the
divisor of the `c = J₂(N)/2` cusps. So `ω` is a spinor bundle `K^{1/2}` coupled to a line bundle `M` with `M² = O(C)`,
half a flux quantum at each cusp, and by Riemann–Roch the index of its Dirac operator is `deg M = c/2 = J₂(N)/4`; by
Serre duality it is `dim M₁ − dim S₁`, the forms of weight one minus the cusp forms. The count is `2`, `3` and `6` for
`N = 3, 4, 5`, so `3` in the ninth universe and even in the other eight, and `3` is the only odd value at any `N ≥ 3`
(`odd_jordanTwo_div_four_iff`). The three zero modes of `X(4)` are the triplet of weight one of `S₄′`, Novichkov,
Penedo and Petcov's `3̂`, a twist that rings. This count is on the compactified curve: a form of weight one with a
nonzero constant term at a cusp is not square-integrable on the open curve, so only cusp forms of weight one would be
`L²` harmonic spinors there. The construction is that of magnetized compactifications, in which the number of zero
modes is the flux and they carry representations of the modular group (Ohki, Uemura and Watanabe, arXiv:2003.04174);
for closed hyperbolic surfaces, the bottom of the Dirac spectrum is `0` exactly when a form of weight one exists
(arXiv:2311.13330). The bundle, the index and the reading are not formalised.

## Source

- That a twist by a character cannot remove `−1` over `ℤ[i]` and `ℤ[ω]`, `ω³ = 1`, is in
  `scripts/arithmetic_universe/README.md` on the branch `arithmetic-universe`.
- That `−1` is a single commutator, the even dimension, the list of eight fields and the reading for the number of
  generations were checked for this file. No source was found for the reading, and the search was not exhaustive.
- The abelianisation of `SL(2, ℤ/4)` was computed for this file (it is `ℤ/4`, with `−1` of order `2`), and `chi` was
  read off the Bruhat decomposition; `chi_mul` checks it on all pairs.
- The symmetry type `(Spin × ℤ₄)/ℤ₂` and its name are Tachikawa and Yonekura's (arXiv:1805.02772, §3.4); its anomaly
  group `ℤ/16` is García-Etxebarria and Montero's (arXiv:1808.00009, eq. (4.14) and Appendix C.4); the count with
  charge `−1` weighted `−1` follows from Hsieh's anomaly formula (arXiv:1808.02881, eqs. (2.49)–(2.50), footnote 11);
  that a symmetric gapped topological sector carries only even counts is Córdova and Ohmori's (arXiv:1912.13069). That
  anomalies pull back to subgroups is in Davighi and Lohitsiri (SciPost Phys. 10, 074 (2021), §2). That a twist's `S`
  is traceless where `−1` is a commutator, and odd-traced on a twist of odd dimension, was found for this file.
- That a mass term invariant under a symmetry with charges `±1` pairs the fermions of charge `1` with those of charge
  `−1` into `min(n₊, n₋)` Dirac neutrinos and leaves `|n₊ − n₋|` massless is the counting rule of Leung and Petcov
  (Phys. Lett. B 125 (1983) 461, as cited by Granelli, Meloni, Parriciatu, Penedo and Petcov, arXiv:2505.21405, who
  apply it at the fixed points of modular flavour symmetry); `rank_le_of_invariant_form` is its bound on the rank, for
  any invariant matrix, symmetric or not. The reading as anomaly matching is ours.
- That reduction modulo `N` maps `SL(2, ℤ)` onto `SL(2, ℤ/N)` for every `N` is classical; only `N = 4` is proved
  here, by listing lifts, which were found by a search over small integers for this file.
- The sums of two squares for `d ≡ 3 (mod 4)` were found from `m² − d g² = −2`: `x = −(m + g)/2 + gω` and
  `y = (m − g)/2 + gω` satisfy `x² + y² = −1`, with `(m, g) = (1, 1), (3, 1), (13, 3), (59, 9), (221, 27), (8005, 627)`
  for `d = 3, 11, 19, 43, 67, 163`. The equation is solvable for every prime `d ≡ 3 (mod 8)`, a classical fact not
  used here: the Lean proof checks the eight identities directly.
- That `Γ(N)` has `J₂(N)/2` cusps for `N ≥ 3`, and that `ω² = K(C)` on `X(N)`, are classical (F. Diamond and
  J. Shurman, *A First Course in Modular Forms*, Springer (2005), §3.8 and §3.9; G. Shimura, *Introduction to the
  Arithmetic Theory of Automorphic Functions* (1971), §1.6 and §2.6). The magnetized compactifications are Ohki, Uemura
  and Watanabe's (arXiv:2003.04174) and the papers they cite. That `J₂(N)/4` is odd only for `N = 4`, and the reading
  of it as a count of generations, were found for this file; no source was found for either.

No paper here uses these results; they are formalised for their own sake.

## How the Lean statement differs

- **The physics is not formalised.** Spinors, the orbifold and the isotypic components are the reading; the theorems
  are about representations of `SL(2, R)`.
- **The rings are written out.** `even_twist_eight` is stated for `QuadraticAlgebra ℤ a b`, not for Mathlib's ring of
  integers of `ℚ(√−d)`; that the two agree is standard and is not proved here.
- **The ninth field's twist is a character through `ℤ/4`.** `odd_twist_seven` needs a square root of `−1` in the field
  of coefficients, as in `ℂ`, and `odd_twist_seven_iff` shows that it must.
- **Ranks, not masses.** `det_eq_zero_of_odd_twist` and `rank_le_of_twist` need invariance under `ρ(S)` alone, and
  no symmetry of `B`; `rank_le_of_invariant_form` bounds the rank by `2n` and by `2(d − n)` separately, and
  `rank_le_of_twist` joins them with `min`. The even rank of a symmetric invariant form, and the readings for masses,
  are not formalised.
- **Only prime `N` for the finite modular groups.** `even_twist_zmod_prime` is stated for `ℤ/p`; the extension to every
  `N` with `4 ∤ N` is the remark above, not a theorem here.
- **Traces, not anomalies.** `tracelessTwists_eight`, `trace_ne_zero_of_odd_twist` and `weighted_trace_odd` are
  about `tr ρ(S)`; that `−i · tr ρ(S)` counts an anomaly, the multiplicities `6, 3, 3, 2, 1`, and the need for it to
  vanish modulo `16` are the reading. `I_mul_trace_eq` asks for `M² = −1` and a square root of `−1` in `K`;
  `trace_ne_zero_of_odd_twist` finds one as `det ρ(S)`.
- **Only the necessary condition for ringing.** `twist_one_T_ne_one` says that `ρ(T)` is not `1`; the spectral
  criterion that turns this into the absence of continuous spectrum is not formalised.
- **Only `N = 4` for reduction onto `SL(2, ℤ/N)`, and images, not irreducibility.** `map_intCast_zmod_four_surjective`
  is proved for `N = 4` alone, and `range_restrict_intCast` compares images; that an irreducible representation stays
  irreducible on `SL(2, ℤ)`, and the identification with the representations of modular flavour symmetry, are
  readings.
- **Arithmetic, not geometry, for the zero modes.** `odd_jordanTwo_div_four_iff` is a statement about the integer
  `J₂(N)/4`; that it is half the number of cusps of `Γ(N)`, the degree of `M` and the index of a Dirac operator on
  `X(N)` is the reading, and none of it is proved here. `jordanTwo` uses `Nat.factorization`; that it agrees with
  `N² ∏ (1 − 1/p²)` is not stated.

## How it was done

`commutator_eq_neg_one` writes the commutator in `SL(2, R)` as `A B adj(A) adj(B)` (`coe_commutator`) and multiplies
out entry by entry. `even_of_commutator` takes determinants: `GeneralLinearGroup.det` is a homomorphism to the abelian
group `Kˣ`, so it sends a commutator to `1`, while `det(−1) = (−1)^d`. `neg_one_sq_add_sq` checks the eight identities
coordinate by coordinate with `ext` and `simp`; the two facts about `ZMod 4` are `decide`. `chi_mul` is `decide +kernel`
over the `4⁸` entries, of which `48 × 48` pairs have determinant `1`; it takes a few seconds. `character` turns it into
a homomorphism by expanding the product of two matrices entry by entry, `toZModFour` is `QuadraticAlgebra.lift` at
`2`, and `odd_twist_seven` composes `i^k`, which is well defined because `i⁴ = 1` (`pow_eq_pow_mod`), with the scalar
matrices of size one. `det_eq_zero_of_odd_twist` takes determinants in `ρ(S)ᵀ B ρ(S) = B`, with `(det ρ(S))² = −1`
from `S² = −1` (`coe_S_sq`), and finishes with `linear_combination`. `liftsFour_spec` is `decide +kernel` over the
`4⁴` matrices over `ℤ/4` and the 48 lifts; `map_intCast_zmod_four_surjective` takes the lift and closes each entry
by unfolding. `comp_map_toZModFour_intCast` compares the two maps entry by entry (`simp` with `map_intCast`), and
`range_restrict_intCast` rewrites with it, `MonoidHom.range_comp` and `MonoidHom.range_eq_top`. `ST_cube`
multiplies out; `map_neg_one_of_map_T` applies `ψ` to it and cancels with `group`, and `twist_one_T_ne_one` applies it
to `GeneralLinearGroup.det ∘ ρ`. `trace_eq_zero_of_commutator` derives `ρ(g) ρ(h) = −ρ(h) ρ(g)` from
`⁅g, h⁆ (h g) = g h` (`group`), then moves `ρ(h)` around the trace with `Matrix.trace_mul_comm`. `I_mul_trace_eq`
squares `1 − iM` with `module`, passes the idempotent to `Matrix.toLin'`, and reads its trace off
`LinearMap.IsIdempotentElem.isProj_range` and `LinearMap.IsProj.trace`; `trace_ne_zero_of_odd_twist` concludes with
`Nat.cast_injective`, and `weighted_trace_odd` with `linear_combination`. `rank_le_of_invariant_form` gets
`Xᵀ B X = 0` for `X = P` and `X = Q` from `MX = ±iX`, expands `B = (P + Q)ᵀ B (P + Q)`, bounds the two cross terms
with `Matrix.rank_mul_le_left`, `Matrix.rank_mul_le_right` and `Matrix.rank_transpose`, adds them with
`rank_add_le_add` (from `LinearMap.range_add_le` and `Submodule.finrank_add_le_finrank_add_finrank`; Mathlib's
`LinearMap.rank_add_le` is the cardinal version), and gets `rank P + rank Q = d` from the traces as in
`I_mul_trace_eq`. `rank_le_two_of_triplet` takes `i = det ρ(S)`, whose square is `(−1)³`, and closes with `omega`.
`jordanTwo_prime_pow` rewrites with `Nat.Prime.factorization_pow` and `Finsupp.support_single`.
`eight_dvd_sq_sub_one` checks `p² ≡ 1 (mod 8)` by `interval_cases` on `p mod 8`, and `eight_dvd_jordanTwo` picks
out the factor at `p` with `Finset.dvd_prod_of_mem`. `odd_jordanTwo_div_four_iff` splits on whether an odd prime
divides `N`; if none does, `N` is a power of `2` (`Nat.eq_prime_pow_of_unique_prime_dvd`), and `J₂(2^e)/4 = 3 · 4^(e − 2)`
is odd only for `e = 2`, by `Nat.even_pow`.

## What is not here

The reading for generations, the count of zero modes as an index, and any representation at a level. Twists over `ℚ(√−7)` other than this character and
those through `SL(2, ℤ/4)`. Any
reason why our universe would be one of these.
