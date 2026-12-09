/-
# Threes that need an extra structure

Plain statement. Several published arguments produce the number three, or a multiple of it, for the Standard Model.
Each needs a structure that the Standard Model itself does not supply. This file proves the arithmetic of five of
them. It does not prove that any of the structures is present in nature.

1. **Branes at a singularity** (`markov_three_dvd`, `anomalyFree_iff`, `conformal_iff`, `orbifold_three`). A quiver
   gauge theory `U(n₁) × U(n₂) × U(n₃)` with `a`, `b`, `c` chiral bifundamentals on the arrows `1 → 2`, `2 → 3`,
   `3 → 1`, a cubic superpotential and one R-charge per kind of arrow, is free of gauge anomalies exactly when
   `(n₁, n₂, n₃)` is proportional to `(b, c, a)`. It is then conformal (all three NSVZ numerators vanish, with
   `r_a + r_b + r_c = 2` from the superpotential) exactly when `a² + b² + c² = abc`, and every integer solution of that
   equation has `3 ∣ a, b, c`. Separately, a `ℤ_N` twist `(j, j, j)/N` of `ℂ³` with `gcd(j, N) = 1` preserves the
   holomorphic volume form only if `N ∣ 3`. With all three entries `3` this is D3-branes at `ℂ³/ℤ₃`, three generations.
2. **A `ℤ₄` acting as `i` on every left-handed fermion** (`sixteen`, `sixteen_attained`, `sixteen_unique`). If integers
   `q₁, …, q_n`, all `≡ 1 (mod 4)`, have `∑ q = ∑ q³ = 0`, then `16 ∣ n`. The bound is attained by ten `1`s, five `−3`s
   and one `5`, the charges `X = 5(B − L) − 4Y` of one generation with a right-handed neutrino, and with values in
   `{−3, 1, 5}` that is the only solution up to multiples. The count is per generation, so it is blind to the number of
   generations.
3. **The mod-3 analogue** (`twentySeven`). If all `qᵢ ≡ 1 (mod 3)` and `∑ q = ∑ q³ = 0`, then `27 ∣ n`.
4. **Colours as a spinor** (`spinor_colours`). One generation with `N` colours and a right-handed neutrino has
   `4(N + 1)` Weyl fermions; the chiral spinor of `Spin(2N + 4)` has `2^{N + 1}` components. They are equal only for
   `N = 3`.
5. **Chirality as an exact `ℤ₄`** (`mod_four_colours`). In the same template, with charges `N(B − L)` and `y` (six times
   the hypercharge for `N = 3`) on the six fields `Q, u^c, d^c, L, e^c, ν^c`, some `a · N(B − L) + b · y` is `≡ 1 (mod 4)`
   on all six fields exactly when `N ≡ 3 (mod 4)`.

Sources. (1) G. Aldazabal, L. E. Ibáñez, F. Quevedo and A. M. Uranga, JHEP 08 (2000) 002, for the uniqueness of
`ℤ₃` among abelian twists with three generations; B. Feng, A. Hanany, Y.-H. He and A. Iqbal, JHEP 02 (2003) 056, for the
equation `a² + b² + c² = abc` from the monodromy of `ℂ³/ℤ₃`; the divisibility by `3` is Markov's (1880) and Hurwitz's
(1907). The derivation from the NSVZ numerators was made for this file. (2) I. García-Etxebarria and M. Montero,
JHEP 08 (2019) 003, Sec. 4.3, eqs. (4.15)–(4.16): the lemma behind their `ℤ₁₆`, which needs only the `ℤ₄`; the lemma
here assumes a whole anomaly-free `U(1)` with all charges `≡ 1 (mod 4)`, which is exact `B − L`. (3)–(5) were checked
for this file; the general-`N` form of (5) was not found in the literature.

Each statement is conditional, and none selects three generations: (1) needs branes at a singularity and a
three-node conformal quiver; (2) and (3) count fermions in one generation; (4) needs the generation to be a spinor;
(5) needs the `ℤ₄` to be demanded and does not distinguish `3` from `7`.
-/
import Mathlib

namespace ConditionalThrees

/-! ### 1. Branes at a singularity -/

/-- Over `ℤ/3`, the Markov–Hurwitz equation has only the zero solution. -/
lemma markov_zmod_three : ∀ x y z : ZMod 3, x ^ 2 + y ^ 2 + z ^ 2 = x * y * z → x = 0 ∧ y = 0 ∧ z = 0 := by
  decide

/-- **Markov–Hurwitz.** Every integer solution of `a² + b² + c² = abc` has all three entries divisible by `3`. -/
theorem markov_three_dvd (a b c : ℤ) (h : a ^ 2 + b ^ 2 + c ^ 2 = a * b * c) : 3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c := by
  have h3 : ((a : ZMod 3)) ^ 2 + (b : ZMod 3) ^ 2 + (c : ZMod 3) ^ 2 = (a : ZMod 3) * b * c := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) h
  obtain ⟨ha, hb, hc⟩ := markov_zmod_three _ _ _ h3
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp ha, (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp hb,
    (ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mp hc⟩

/-- The solution of `ℂ³/ℤ₃`, three arrows between each pair of nodes, and the next two Markov triples times three. -/
theorem markov_examples :
    (3 : ℤ) ^ 2 + 3 ^ 2 + 3 ^ 2 = 3 * 3 * 3 ∧ (3 : ℤ) ^ 2 + 3 ^ 2 + 6 ^ 2 = 3 * 3 * 6 ∧
      (3 : ℤ) ^ 2 + 6 ^ 2 + 15 ^ 2 = 3 * 6 * 15 := by
  norm_num

/-- **Anomaly freedom of the triangle quiver.** With `a`, `b`, `c` arrows `1 → 2`, `2 → 3`, `3 → 1`, the `SU(nᵢ)³`
anomalies are `a n₂ − c n₃`, `b n₃ − a n₁` and `c n₁ − b n₂`; they vanish exactly when the ranks are proportional to
`(b, c, a)`. -/
theorem anomalyFree_iff {a b c : ℚ} (hb : b ≠ 0) (n₁ n₂ n₃ : ℚ) :
    (a * n₂ - c * n₃ = 0 ∧ b * n₃ - a * n₁ = 0 ∧ c * n₁ - b * n₂ = 0) ↔
      ∃ t : ℚ, n₁ = b * t ∧ n₂ = c * t ∧ n₃ = a * t := by
  constructor
  · rintro ⟨-, h₂, h₃⟩
    refine ⟨n₁ / b, by field_simp, ?_, ?_⟩
    · field_simp
      linear_combination -h₃
    · field_simp
      linear_combination h₂
  · rintro ⟨t, rfl, rfl, rfl⟩
    refine ⟨by ring, by ring, by ring⟩

/-- The numerator of the NSVZ beta function of the node `U(n₁)`: twice the rank, plus, for each arrow at the node, the
rank at its other end times `r − 1`. The other two nodes are `nsvz₂` and `nsvz₃`. -/
def nsvz₁ (a c n₁ n₂ n₃ r_a r_c : ℚ) : ℚ := 2 * n₁ + a * n₂ * (r_a - 1) + c * n₃ * (r_c - 1)

/-- The NSVZ numerator of the node `U(n₂)`. -/
def nsvz₂ (a b n₁ n₂ n₃ r_a r_b : ℚ) : ℚ := 2 * n₂ + a * n₁ * (r_a - 1) + b * n₃ * (r_b - 1)

/-- The NSVZ numerator of the node `U(n₃)`. -/
def nsvz₃ (b c n₁ n₂ n₃ r_b r_c : ℚ) : ℚ := 2 * n₃ + b * n₂ * (r_b - 1) + c * n₁ * (r_c - 1)

/-- **The conformal triangle quivers.** With the anomaly-free ranks `(b t, c t, a t)` and R-charges of sum `2`, the
three NSVZ numerators can all vanish exactly when `a² + b² + c² = abc`. -/
theorem conformal_iff {a b c t : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ht : t ≠ 0) :
    (∃ r_a r_b r_c : ℚ, r_a + r_b + r_c = 2 ∧ nsvz₁ a c (b * t) (c * t) (a * t) r_a r_c = 0 ∧
        nsvz₂ a b (b * t) (c * t) (a * t) r_a r_b = 0 ∧ nsvz₃ b c (b * t) (c * t) (a * t) r_b r_c = 0) ↔
      a ^ 2 + b ^ 2 + c ^ 2 = a * b * c := by
  unfold nsvz₁ nsvz₂ nsvz₃
  constructor
  · rintro ⟨r_a, r_b, r_c, hs, h₁, h₂, h₃⟩
    have e₁ : t * (2 * b - a * c * r_b) = 0 := by linear_combination h₁ - a * c * t * hs
    have e₂ : t * (2 * c - a * b * r_c) = 0 := by linear_combination h₂ - a * b * t * hs
    have e₃ : t * (2 * a - b * c * r_a) = 0 := by linear_combination h₃ - b * c * t * hs
    have f₁ := (mul_eq_zero.mp e₁).resolve_left ht
    have f₂ := (mul_eq_zero.mp e₂).resolve_left ht
    have f₃ := (mul_eq_zero.mp e₃).resolve_left ht
    linear_combination (a * f₃ + b * f₁ + c * f₂) / 2 + a * b * c / 2 * hs
  · intro h
    refine ⟨2 * a / (b * c), 2 * b / (a * c), 2 * c / (a * b), ?_, ?_, ?_, ?_⟩
    · field_simp
      linear_combination h
    · field_simp
      linear_combination 2 * t * h
    · field_simp
      linear_combination 2 * t * h
    · field_simp
      linear_combination 2 * t * h

/-- **Abelian orbifolds.** A twist `(j, j, j)/N` of `ℂ³` with `gcd(j, N) = 1` lies in `SU(3)` only if `N ∣ 3j`, and
then `N ∣ 3`. Equal twists on the three coordinates are what three copies of a chiral field need. -/
theorem orbifold_three {N j : ℕ} (h : N ∣ 3 * j) (hc : Nat.Coprime j N) : N ∣ 3 :=
  hc.symm.dvd_of_dvd_mul_right h

/-! ### 2. and 3. Sixteen and twenty-seven -/

/-- For integers `q ≡ 1 (mod 4)`, write `q = 4k + 1`: the sum, the cube sum and the parity of `∑ k² − ∑ k`. -/
private lemma four_sums (l : List ℤ) (h : ∀ q ∈ l, q % 4 = 1) :
    ∃ K S₂ S₃ m : ℤ, l.sum = 4 * K + l.length ∧
      (l.map (· ^ 3)).sum = 64 * S₃ + 48 * S₂ + 12 * K + l.length ∧ S₂ = K + 2 * m := by
  induction l with
  | nil => exact ⟨0, 0, 0, 0, by simp, by simp, by simp⟩
  | cons q l ih =>
    obtain ⟨K, S₂, S₃, m, h₁, h₂, h₃⟩ := ih fun r hr => h r (List.mem_cons_of_mem q hr)
    have hq : q = 4 * (q / 4) + 1 := by have := h q List.mem_cons_self; omega
    set k := q / 4
    obtain ⟨j, hj⟩ := Int.even_mul_pred_self k
    refine ⟨K + k, S₂ + k ^ 2, S₃ + k ^ 3, m + j, ?_, ?_, ?_⟩
    · simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, h₁]
      rw [hq]; ring
    · simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, h₂]
      rw [hq]; ring
    · rw [h₃]; linear_combination hj

/-- **Sixteen.** If integers `q₁, …, q_n`, all `≡ 1 (mod 4)`, have `∑ q = 0` and `∑ q³ = 0`, then `16 ∣ n`. -/
theorem sixteen (l : List ℤ) (h : ∀ q ∈ l, q % 4 = 1) (h₁ : l.sum = 0) (h₃ : (l.map (· ^ 3)).sum = 0) :
    16 ∣ l.length := by
  obtain ⟨K, S₂, S₃, m, e₁, e₃, e₂⟩ := four_sums l h
  omega

/-- The bound is attained: ten `1`s, five `−3`s and one `5`, the charges `X = 5(B − L) − 4Y` of one generation with a
right-handed neutrino. -/
theorem sixteen_attained :
    let l : List ℤ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -3, -3, -3, -3, -3, 5]
    (∀ q ∈ l, q % 4 = 1) ∧ l.sum = 0 ∧ (l.map (· ^ 3)).sum = 0 ∧ l.length = 16 := by
  decide

/-- With values in `{1, −3, 5}`, taken `x`, `y`, `z` times, the two conditions force `(x, y, z) = (10, 5, 1) z`. -/
theorem sixteen_unique (x y z : ℤ) :
    (x - 3 * y + 5 * z = 0 ∧ x - 27 * y + 125 * z = 0) ↔ x = 10 * z ∧ y = 5 * z := by
  omega

/-- For integers `q ≡ 1 (mod 3)`, write `q = 3k + 1`: the sum and the cube sum. -/
private lemma three_sums (l : List ℤ) (h : ∀ q ∈ l, q % 3 = 1) :
    ∃ K S₂ S₃ : ℤ, l.sum = 3 * K + l.length ∧
      (l.map (· ^ 3)).sum = 27 * S₃ + 27 * S₂ + 9 * K + l.length := by
  induction l with
  | nil => exact ⟨0, 0, 0, by simp, by simp⟩
  | cons q l ih =>
    obtain ⟨K, S₂, S₃, h₁, h₂⟩ := ih fun r hr => h r (List.mem_cons_of_mem q hr)
    have hq : q = 3 * (q / 3) + 1 := by have := h q List.mem_cons_self; omega
    set k := q / 3
    refine ⟨K + k, S₂ + k ^ 2, S₃ + k ^ 3, ?_, ?_⟩
    · simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, h₁]
      rw [hq]; ring
    · simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, h₂]
      rw [hq]; ring

/-- **Twenty-seven.** If integers `q₁, …, q_n`, all `≡ 1 (mod 3)`, have `∑ q = 0` and `∑ q³ = 0`, then `27 ∣ n`. -/
theorem twentySeven (l : List ℤ) (h : ∀ q ∈ l, q % 3 = 1) (h₁ : l.sum = 0) (h₃ : (l.map (· ^ 3)).sum = 0) :
    27 ∣ l.length := by
  obtain ⟨K, S₂, S₃, e₁, e₃⟩ := three_sums l h
  omega

/-! ### 4. and 5. Colours -/

private lemma four_mul_lt_two_pow {n : ℕ} (hn : 4 ≤ n) : 4 * (n + 1) < 2 ^ (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : 4 ≤ 2 ^ (n + 1) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ n + 1))
    rw [pow_succ]; omega

/-- **Colours as a spinor.** `4(N + 1)`, the Weyl fermions of one generation with `N` colours and a right-handed
neutrino, equals `2^{N + 1}`, the dimension of a chiral spinor of `Spin(2N + 4)`, only for `N = 3`. -/
theorem spinor_colours (N : ℕ) : 2 ^ (N + 1) = 4 * (N + 1) ↔ N = 3 := by
  constructor
  · intro h
    by_contra hN
    rcases Nat.lt_or_ge N 4 with h4 | h4
    · interval_cases N <;> simp_all
    · exact absurd h (Nat.ne_of_gt (four_mul_lt_two_pow h4))
  · rintro rfl; norm_num

/-- **Chirality as an exact `ℤ₄`.** On `Q, u^c, d^c, L, e^c, ν^c` with `N` colours, `N(B − L)` is
`1, −1, −1, −N, N, N` and `y` is `1, −(N + 1), N − 1, −N, 2N, 0`. Some `a · N(B − L) + b · y` is `≡ 1 (mod 4)` on all
six exactly when `N ≡ 3 (mod 4)`; for `N = 3` it is `X = 3 · N(B − L) + 2y ≡ 5(B − L) − 4Y`. -/
theorem mod_four_colours (N : ZMod 4) :
    (∃ a b : ZMod 4, a + b = 1 ∧ -a - b * (N + 1) = 1 ∧ -a + b * (N - 1) = 1 ∧ -a * N - b * N = 1 ∧
        a * N + 2 * b * N = 1 ∧ a * N = 1) ↔ N = 3 := by
  revert N
  decide

end ConditionalThrees
