/-
# The Paley graph is Ramanujan: its Ihara zeta function satisfies the Riemann hypothesis

Plain statement. For a prime `p ≡ 1 mod 4` (so `p ≥ 5`: `five_le`), the Paley graph `PaleyGap.paley p` is
`(q + 1)`-regular with `q = (p − 3)/2 ≥ 1` (`isRegular`, `one_le_q`), and connected (`PaleyGap.connected`).
* **It is Ramanujan** (`paley_isRamanujan`): its eigenvalues are `(p − 1)/2 = q + 1` and `(−1 ± √p)/2`
  (`PaleyGap.spectrum_adjMatrix`), and `(√p + 1)/2 ≤ 2√((p − 3)/2)` (`sqrt_add_one_le`): squared, this is
  `25 + 2√p ≤ 7p`, true for `p ≥ 5`.
* **Its Ihara zeta function satisfies the Riemann hypothesis** (`paley_satisfiesRH`, `paley_zeros`): every zero `u` of
  `det(1 − uT)`, `T` its Hashimoto matrix, with `1/q < |u| < 1`, and indeed every zero other than `±1` and `±1/q`,
  has `|u| = q^(−1/2)` (`IharaZeta.satisfiesRH_of_isRamanujan`, `IharaZeta.norm_eq_of_isRamanujan`).
The chain: the Riemann hypothesis for the curve `y^p − y = x²` is `|g| = √p` for the Gauss sum `g`, `g² = p`
(`PaleyGap.gauss_sq`); that is the Paley graph's spectral gap, its nontrivial eigenvalues `(−1 ± √p)/2`; and by the
Ihara–Bass formula (`IharaZeta.ihara_bass_regular`) the gap is the Riemann hypothesis for the graph's zeta function.
-/
import IharaZeta
import PaleyGap

noncomputable section

namespace PaleyRH

variable {p : ℕ} [Fact p.Prime]

/-- **`p ≥ 5`** for a prime `p ≡ 1 mod 4`. -/
theorem five_le (hp : p % 4 = 1) : 5 ≤ p := by
  have := (Fact.out : p.Prime).two_le
  omega

/-- **`q = (p − 3)/2 ≥ 1`.** -/
theorem one_le_q (hp : p % 4 = 1) : 1 ≤ (p - 3) / 2 := by have := five_le hp; omega

/-- **The Paley graph is `(q + 1)`-regular**, `q = (p − 3)/2`: its degree is `(p − 1)/2` (`PaleyGap.isRegular`). -/
theorem isRegular (hp : p % 4 = 1) : (PaleyGap.paley p).IsRegularOfDegree ((p - 3) / 2 + 1) := by
  rw [show (p - 3) / 2 + 1 = (p - 1) / 2 by have := five_le hp; omega]
  exact PaleyGap.isRegular hp

/-- `q = (p − 3)/2` in `ℝ`. -/
theorem cast_q (hp : p % 4 = 1) : (((p - 3) / 2 : ℕ) : ℝ) = ((p : ℝ) - 3) / 2 := by
  have h : 2 * ((p - 3) / 2) + 3 = p := by have := five_le hp; omega
  have := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at this
  linarith

/-- **The Ramanujan inequality for the Paley graph**: `(√p + 1)/2 ≤ 2√((p − 3)/2)`. Squared, it is
`(√p + 1)² ≤ 8(p − 3)`, that is `25 + 2√p ≤ 7p`, and `2√p ≤ p + 1`. -/
theorem sqrt_add_one_le (hp : p % 4 = 1) : (√p + 1) / 2 ≤ 2 * √(((p - 3) / 2 : ℕ) : ℝ) := by
  have h5 : (5 : ℝ) ≤ p := by exact_mod_cast five_le hp
  have hs : √(p : ℝ) ^ 2 = p := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ √(p : ℝ) := Real.sqrt_nonneg _
  have h := (IharaZeta.abs_le_two_sqrt_iff (r := (√p + 1) / 2) (Nat.cast_nonneg ((p - 3) / 2))).2
    (by rw [cast_q hp]; nlinarith [sq_nonneg (√(p : ℝ) - 1)])
  exact (le_abs_self _).trans h

/-- **The Paley graph is Ramanujan**, with `q = (p − 3)/2`: its nontrivial eigenvalues `(−1 ± √p)/2` have absolute
value at most `(√p + 1)/2 ≤ 2√q`. -/
theorem paley_isRamanujan (hp : p % 4 = 1) : IharaZeta.IsRamanujan (PaleyGap.paley p) ((p - 3) / 2) := by
  intro μ hμ hne
  rw [PaleyGap.spectrum_adjMatrix hp] at hμ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ
  have h5 : (5 : ℝ) ≤ p := by exact_mod_cast five_le hp
  have hs0 : 0 ≤ √(p : ℝ) := Real.sqrt_nonneg _
  have hle := sqrt_add_one_le hp
  rcases hμ with rfl | rfl | rfl
  · exfalso
    apply hne
    have e : ((p : ℂ) - 1) / 2 = (((p : ℝ) - 1) / 2 : ℝ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith), cast_q hp]
    ring
  · have e : (-1 + ((√p : ℝ) : ℂ)) / 2 = (((-1 + √p) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.2 ⟨by linarith, by linarith⟩).trans hle
  · have e : (-1 - ((√p : ℝ) : ℂ)) / 2 = (((-1 - √p) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.2 ⟨by linarith, by linarith⟩).trans hle

/-- **The Ihara zeta function of the Paley graph satisfies the Riemann hypothesis**: every zero `u` of
`det(1 − uT)` with `1/q < |u| < 1`, `q = (p − 3)/2`, has `|u| = q^(−1/2)`. It comes from the Gauss sum `g² = p`, the
Riemann hypothesis for the curve `y^p − y = x²`. -/
theorem paley_satisfiesRH (hp : p % 4 = 1) : IharaZeta.SatisfiesRH (PaleyGap.paley p) ((p - 3) / 2) :=
  IharaZeta.satisfiesRH_of_isRamanujan _ (one_le_q hp) (isRegular hp) (paley_isRamanujan hp)

/-- **The zeros of the Paley graph's zeta function**: every zero `u` of `det(1 − uT)` other than the trivial
`±1` and `±1/q`, `q = (p − 3)/2`, has `|u| = q^(−1/2)`. -/
theorem paley_zeros (hp : p % 4 = 1) {u : ℂ} (hz : IharaZeta.zetaInv (PaleyGap.paley p) u = 0) (h1 : u ≠ 1)
    (h2 : u ≠ -1) (h3 : u ≠ (((p - 3) / 2 : ℕ) : ℂ)⁻¹) (h4 : u ≠ -(((p - 3) / 2 : ℕ) : ℂ)⁻¹) :
    ‖u‖ = (√(((p - 3) / 2 : ℕ) : ℝ))⁻¹ :=
  IharaZeta.norm_eq_of_isRamanujan _ (one_le_q hp) (isRegular hp) (paley_isRamanujan hp) hz h1 h2 h3 h4

end PaleyRH
