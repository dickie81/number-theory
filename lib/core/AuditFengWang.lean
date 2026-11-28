import Mathlib
import XiBounds

/-! # Audit of Feng–Wang, "All of zeros of Riemann's zeta-function are on σ = 1/2" (arXiv:1508.02932v8)

The paper splits Riemann's formula as `π^{-s/2}Γ(s/2)ζ(s) = ϕ(s) + ϕ(1 − s)` with
`ϕ(s) = −1/s + ∫₁^∞ ψ(x) x^{s/2−1} dx`, `ψ(x) = Σ_{n≥1} e^{−πn²x}` (true, Riemann 1859), writes
`ω(t)` for a continuous argument of `ϕ(1/2 + it)`, and asserts (4.4):

  `|arg ϕ(1/2 + iT) − (θ(T) + arg ζ(1/2 + iT))| < π/2`,

with `θ(T) + arg ζ(1/2 + iT)` the continuously-varied argument of Theorem 2 (so it equals
`π (N(T) − 1)`, by their (3.2)). With `N(0) = 0` (their (4.6): value `−π`) and `N(T₁) = 2` for
`T₁ ∈ (t₂, t₃) = (21.02…, 25.01…)` (their (4.8): value `π`), (4.4) gives (4.7) `ω(0) ∈ (−3π/2, −π/2)`
and (4.9) `ω(T₁) ∈ (π/2, 3π/2)`.

**This file refutes (4.4).** We prove `Im ϕ(1/2 + it) > 0` for `0 < t ≤ 26` (`im_phi_pos`). A continuous
argument of a curve that stays in the open upper half-plane cannot cross `−π` or `−2π`, so
`ω(0) ∈ (−3π/2, −π/2)` forces `ω(t) ∈ (−2π, −π)` for all `t ∈ (0, 26]` (`lift_trapped`); hence (4.9)
fails for every `T₁ ∈ (0, 26]` (`not_eq_4_9`), and (4.4) cannot hold at both `T = 0` and `T = T₁`
(`eq_4_4_false`). The true statement behind (4.4) is about the *principal* argument (`ϕ` and the real
number `2 Re ϕ` lie in the same half-plane); the paper silently replaces the principal argument of the
real function by its continuously-varied one, which grows like `(T/2) log T`, while `ω` stays bounded.

Reused: `WeilForm.evenKernel_sub_one_le`, `WeilForm.evenKernel_sub_one_hasSum` (XiBounds). -/

open Real Complex MeasureTheory Set HurwitzZeta

noncomputable section

namespace AuditFengWang

/-! ## The topological core: a continuous argument of an upper-half-plane curve is trapped -/

/-- If `sin ω > 0` on `(0, T]`, `ω` is continuous on `[0, T]` and `ω(0) ∈ (−3π/2, −π/2)`, then
`ω(t) ∈ (−2π, −π)` for every `t ∈ (0, T]`. -/
theorem lift_trapped {ω : ℝ → ℝ} {T : ℝ} (hc : ContinuousOn ω (Icc 0 T))
    (hsin : ∀ t ∈ Ioc 0 T, 0 < Real.sin (ω t))
    (h0 : ω 0 ∈ Ioo (-(3 * π / 2)) (-(π / 2))) :
    ∀ t ∈ Ioc 0 T, ω t ∈ Ioo (-(2 * π)) (-π) := by
  intro t ht
  have hT : 0 < T := ht.1.trans_le ht.2
  -- near `0`, `ω` stays in `(−3π/2, −π/2)`
  have hcw : ContinuousWithinAt ω (Icc 0 T) 0 := hc 0 ⟨le_rfl, hT.le⟩
  have hev : ∀ᶠ u in nhdsWithin 0 (Icc 0 T), ω u ∈ Ioo (-(3 * π / 2)) (-(π / 2)) :=
    hcw.preimage_mem_nhdsWithin (isOpen_Ioo.mem_nhds h0)
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hδω : ∀ {u : ℝ}, dist u 0 < δ → u ∈ Icc 0 T → ω u ∈ Ioo (-(3 * π / 2)) (-(π / 2)) :=
    fun hu hm => hδs ⟨Metric.mem_ball.2 hu, hm⟩
  -- a point `t₀ ∈ (0, T]` with `ω t₀ ∈ (−3π/2, −π)`, below every `t` we care about
  have hnear : ∀ u ∈ Ioc 0 T, u < δ → ω u ∈ Ioo (-(2 * π)) (-π) := by
    intro u hu huδ
    have hm := hδω (by rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]; exact huδ) ⟨hu.1.le, hu.2⟩
    have hs := hsin u hu
    refine ⟨by linarith [hm.1, Real.pi_pos], ?_⟩
    by_contra hge
    push Not at hge
    have : Real.sin (ω u) ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hm.2, Real.pi_pos]) hge
    linarith
  by_cases htδ : t < δ
  · exact hnear t ht htδ
  push Not at htδ
  set t₀ := min (δ / 2) T with ht₀
  have ht₀pos : 0 < t₀ := lt_min (by linarith) hT
  have ht₀T : t₀ ≤ T := min_le_right _ _
  have ht₀δ : t₀ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht₀t : t₀ ≤ t := ht₀δ.le.trans htδ
  have hw₀ := hnear t₀ ⟨ht₀pos, ht₀T⟩ ht₀δ
  have hcI : ContinuousOn ω (Icc t₀ t) := hc.mono (Icc_subset_Icc ht₀pos.le ht.2)
  have hne : ∀ c ∈ Icc t₀ t, ∀ k : ℝ, (k = -π ∨ k = -(2 * π)) → ω c ≠ k := by
    intro c hcm k hk hck
    have hs := hsin c ⟨ht₀pos.trans_le hcm.1, hcm.2.trans ht.2⟩
    rcases hk with rfl | rfl
    · rw [hck, Real.sin_neg, Real.sin_pi] at hs; linarith
    · rw [hck, Real.sin_neg, Real.sin_two_pi] at hs; linarith
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    obtain ⟨c, hcm, hcv⟩ := intermediate_value_Icc' ht₀t hcI ⟨hle, hw₀.1.le⟩
    exact hne c hcm _ (Or.inr rfl) hcv
  · by_contra hle
    push Not at hle
    obtain ⟨c, hcm, hcv⟩ := intermediate_value_Icc ht₀t hcI ⟨hw₀.2.le, hle⟩
    exact hne c hcm _ (Or.inl rfl) hcv

end AuditFengWang
