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


/-! ## Riemann's `ψ` and the paper's `ϕ` -/

/-- Riemann's `ψ(x) = Σ_{n≥1} e^{−πn²x}`, i.e. `(θ(x) − 1)/2` with Mathlib's `evenKernel 0 = θ`. -/
def psi (x : ℝ) : ℝ := (evenKernel 0 x - 1) / 2

/-- `ψ(x) = Σ_{n≥1} e^{−πn²x}` for `x > 0`. -/
theorem hasSum_psi {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => Real.exp (-π * ((n : ℝ) + 1) ^ 2 * x)) (psi x) := by
  have h := WeilForm.evenKernel_sub_one_hasSum hx
  have h1 := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.range_one, Finset.sum_singleton, ite_true, sub_zero, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, ite_false, Nat.cast_add, Nat.cast_one] at h1
  have h2 := h1.div_const 2
  simp only [psi]
  convert h2 using 1
  funext n; ring

theorem psi_bounds {x : ℝ} (hx : 1 ≤ x) : 0 ≤ psi x ∧ psi x ≤ 3 / 2 * Real.exp (-π * x) := by
  obtain ⟨h0, h1⟩ := WeilForm.evenKernel_sub_one_le hx
  exact ⟨by unfold psi; linarith, by unfold psi; linarith⟩

/-- `∫₁^∞ ψ(x) x^{s/2−1} dx`. -/
def J (s : ℂ) : ℂ := ∫ x in Ioi (1 : ℝ), (psi x : ℂ) * (x : ℂ) ^ (s / 2 - 1)

/-- The paper's `ϕ(s) = −1/s + ∫₁^∞ ψ(x) x^{s/2−1} dx` (Theorem 3, proof of (4.2)). -/
def phi (s : ℂ) : ℂ := -1 / s + J s

/-! ## `Im ϕ(1/2 + it) > 0` for `0 < t ≤ 26` -/

lemma im_neg_one_div_line (t : ℝ) : (-1 / ((1 / 2 : ℂ) + t * I)).im = t / (1 / 4 + t ^ 2) := by
  have hden : (1 / 4 + t ^ 2 : ℝ) ≠ 0 := by positivity
  simp [Complex.div_im, Complex.normSq_apply]
  field_simp
  ring

lemma integrand_eq {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (psi x : ℂ) * (x : ℂ) ^ (s / 2 - 1) = (psi x : ℂ) * Complex.exp ((Real.log x : ℂ) * (s / 2 - 1)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le]

lemma im_integrand {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ((psi x : ℂ) * (x : ℂ) ^ (((1 / 2 : ℂ) + t * I) / 2 - 1)).im
      = psi x * (Real.exp (Real.log x * (-3 / 4)) * Real.sin (Real.log x * (t / 2))) := by
  rw [integrand_eq hx, Complex.im_ofReal_mul, Complex.exp_im]
  congr 3 <;> simp; ring_nf; simp

lemma norm_integrand_le {x : ℝ} (hx : 1 ≤ x) (s : ℂ) (hs : s.re = 1 / 2) :
    ‖(psi x : ℂ) * (x : ℂ) ^ (s / 2 - 1)‖ ≤ 3 / 2 * Real.exp (-π * x) := by
  have hx0 : 0 < x := by linarith
  rw [integrand_eq hx0, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨h0, h1⟩ := psi_bounds hx
  have hre : ((Real.log x : ℂ) * (s / 2 - 1)).re = Real.log x * (-3 / 4) := by
    simp [hs]; ring_nf; simp
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have he : Real.exp (Real.log x * (-3 / 4)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  rw [hre, abs_of_nonneg h0]
  calc psi x * Real.exp (Real.log x * (-3 / 4)) ≤ psi x * 1 :=
        mul_le_mul_of_nonneg_left he h0
    _ ≤ _ := by linarith

lemma continuousOn_integrand (s : ℂ) :
    ContinuousOn (fun x : ℝ => (psi x : ℂ) * (x : ℂ) ^ (s / 2 - 1)) (Ioi 1) := by
  have hp : ContinuousOn psi (Ioi 1) := by
    have := (continuousOn_evenKernel 0).mono (Ioi_subset_Ioi zero_le_one)
    exact (this.sub continuousOn_const).div_const 2
  refine (Complex.continuous_ofReal.comp_continuousOn hp).mul ?_
  refine (Complex.continuous_ofReal.continuousOn).cpow_const fun x hx => ?_
  exact Complex.ofReal_mem_slitPlane.2 (by linarith [mem_Ioi.1 hx])

lemma integrableOn_integrand (s : ℂ) (hs : s.re = 1 / 2) :
    IntegrableOn (fun x : ℝ => (psi x : ℂ) * (x : ℂ) ^ (s / 2 - 1)) (Ioi 1) := by
  have hb : IntegrableOn (fun x : ℝ => 3 / 2 * Real.exp (-π * x)) (Ioi 1) :=
    (exp_neg_integrableOn_Ioi 1 Real.pi_pos).const_mul _
  refine hb.mono' ((continuousOn_integrand s).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
  exact norm_integrand_le (le_of_lt hx) s hs

theorem exp_neg_pi_le_twentieth : Real.exp (-π) ≤ 1 / 20 := by
  have h3 : (20 : ℝ) ≤ Real.exp 3 := by
    have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 11
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
    norm_num at this; linarith
  have : Real.exp 3 ≤ Real.exp π := Real.exp_le_exp.2 (by linarith [Real.pi_gt_three])
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma integral_exp_Ioi_one {a : ℝ} (ha : a < 0) :
    ∫ x in Ioi (1 : ℝ), Real.exp (a * x) = Real.exp a / (-a) := by
  rw [integral_exp_mul_Ioi ha, mul_one, neg_div, div_neg]

/-- `Im ϕ(1/2 + it) = t/(1/4 + t²) + ∫₁^∞ ψ(x) x^{−3/4} sin((t/2) log x) dx`. -/
theorem im_phi_line (t : ℝ) :
    (phi ((1 / 2 : ℂ) + t * I)).im = t / (1 / 4 + t ^ 2)
      + ∫ x in Ioi (1 : ℝ), psi x * (Real.exp (Real.log x * (-3 / 4)) * Real.sin (Real.log x * (t / 2))) := by
  have hs : ((1 / 2 : ℂ) + t * I).re = 1 / 2 := by simp
  rw [phi, Complex.add_im, im_neg_one_div_line, J]
  congr 1
  rw [← show ∀ z : ℂ, RCLike.im z = z.im from fun _ => rfl,
    ← integral_im (integrableOn_integrand _ hs)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  exact im_integrand (by linarith [mem_Ioi.1 hx]) t

lemma integrableOn_imf (t : ℝ) :
    IntegrableOn (fun x : ℝ => psi x * (Real.exp (Real.log x * (-3 / 4)) * Real.sin (Real.log x * (t / 2))))
      (Ioi 1) := by
  have hs : ((1 / 2 : ℂ) + t * I).re = 1 / 2 := by simp
  refine IntegrableOn.congr_fun (integrableOn_integrand _ hs).im (fun x hx => ?_) measurableSet_Ioi
  exact im_integrand (by linarith [mem_Ioi.1 hx]) t

/-- Crude bound: `|Im J(1/2 + it)| ≤ (3/2) e^{−π}/π`. -/
lemma abs_im_J_le (t : ℝ) :
    |∫ x in Ioi (1 : ℝ), psi x * (Real.exp (Real.log x * (-3 / 4)) * Real.sin (Real.log x * (t / 2)))|
      ≤ 3 / 2 * (Real.exp (-π) / π) := by
  set f := fun x : ℝ => psi x * (Real.exp (Real.log x * (-3 / 4)) * Real.sin (Real.log x * (t / 2)))
  have hpt : ∀ x ∈ Ioi (1 : ℝ), |f x| ≤ 3 / 2 * Real.exp (-π * x) := by
    intro x hx
    have hx1 : 1 ≤ x := le_of_lt hx
    obtain ⟨h0, h1⟩ := psi_bounds hx1
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
    have he : Real.exp (Real.log x * (-3 / 4)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hs := Real.abs_sin_le_one (Real.log x * (t / 2))
    simp only [f, abs_mul, abs_of_nonneg h0, abs_of_pos (Real.exp_pos _)]
    calc psi x * (Real.exp (Real.log x * (-3 / 4)) * |Real.sin (Real.log x * (t / 2))|)
        ≤ psi x * (1 * 1) := by
          gcongr
      _ ≤ _ := by linarith
  have hb : IntegrableOn (fun x : ℝ => 3 / 2 * Real.exp (-π * x)) (Ioi 1) :=
    (exp_neg_integrableOn_Ioi 1 Real.pi_pos).const_mul _
  calc |∫ x in Ioi (1 : ℝ), f x| ≤ ∫ x in Ioi (1 : ℝ), |f x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in Ioi (1 : ℝ), 3 / 2 * Real.exp (-π * x) := by
        exact setIntegral_mono_on (integrableOn_imf t).abs hb measurableSet_Ioi hpt
    _ = _ := by
        rw [integral_const_mul, integral_exp_Ioi_one (by linarith [Real.pi_pos]), neg_neg]


/-- Small-`t` bound: `|Im J(1/2 + it)| ≤ (3/4)|t| e^{−π}/(π − 1)` (from `|sin y| ≤ |y|`, `log x ≤ e^{x−1}`). -/
lemma abs_im_J_le_small (t : ℝ) :
    |∫ x in Ioi (1 : ℝ), psi x * (Real.exp (Real.log x * (-3 / 4)) * Real.sin (Real.log x * (t / 2)))|
      ≤ 3 / 4 * |t| * (Real.exp (-π) / (π - 1)) := by
  set f := fun x : ℝ => psi x * (Real.exp (Real.log x * (-3 / 4)) * Real.sin (Real.log x * (t / 2)))
  have hpt : ∀ x ∈ Ioi (1 : ℝ), |f x| ≤ 3 / 4 * |t| * (Real.exp (-1) * Real.exp ((1 - π) * x)) := by
    intro x hx
    have hx1 : 1 ≤ x := le_of_lt hx
    obtain ⟨h0, h1⟩ := psi_bounds hx1
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
    have he : Real.exp (Real.log x * (-3 / 4)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hs : |Real.sin (Real.log x * (t / 2))| ≤ Real.log x * (|t| / 2) := by
      refine (Real.abs_sin_le_abs).trans_eq ?_
      rw [abs_mul, abs_of_nonneg hlog, abs_div, abs_two]
    have hl : Real.log x ≤ Real.exp (x - 1) := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < x)
      have := Real.add_one_le_exp (x - 1)
      linarith
    have hexp : Real.exp (-π * x) * Real.exp (x - 1) = Real.exp (-1) * Real.exp ((1 - π) * x) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    simp only [f, abs_mul, abs_of_nonneg h0, abs_of_pos (Real.exp_pos _)]
    have hst : 0 ≤ |t| := abs_nonneg t
    calc psi x * (Real.exp (Real.log x * (-3 / 4)) * |Real.sin (Real.log x * (t / 2))|)
        ≤ (3 / 2 * Real.exp (-π * x)) * (1 * (Real.exp (x - 1) * (|t| / 2))) := by
          gcongr
          exact hs.trans (mul_le_mul_of_nonneg_right hl (by positivity))
      _ = 3 / 4 * |t| * (Real.exp (-π * x) * Real.exp (x - 1)) := by ring
      _ = _ := by rw [hexp]
  have hb : IntegrableOn (fun x : ℝ => 3 / 4 * |t| * (Real.exp (-1) * Real.exp ((1 - π) * x))) (Ioi 1) :=
    ((integrableOn_exp_mul_Ioi (by linarith [Real.pi_gt_three]) 1).const_mul _).const_mul _
  calc |∫ x in Ioi (1 : ℝ), f x| ≤ ∫ x in Ioi (1 : ℝ), |f x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in Ioi (1 : ℝ), 3 / 4 * |t| * (Real.exp (-1) * Real.exp ((1 - π) * x)) :=
        setIntegral_mono_on (integrableOn_imf t).abs hb measurableSet_Ioi hpt
    _ = _ := by
        rw [integral_const_mul, integral_const_mul,
          integral_exp_Ioi_one (by linarith [Real.pi_gt_three] : (1 - π) < 0)]
        have : Real.exp (-1) * Real.exp (1 - π) = Real.exp (-π) := by
          rw [← Real.exp_add]; ring_nf
        rw [show -(1 - π) = π - 1 by ring, ← mul_div_assoc, this]

/-- **`Im ϕ(1/2 + it) > 0` for `0 < t ≤ 26`.** So `ϕ(1/2 + it)` stays in the open upper half-plane. -/
theorem im_phi_pos {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 26) : 0 < (phi ((1 / 2 : ℂ) + t * I)).im := by
  rw [im_phi_line]
  set K := ∫ x in Ioi (1 : ℝ), psi x * (Real.exp (Real.log x * (-3 / 4)) * Real.sin (Real.log x * (t / 2)))
  have he := exp_neg_pi_le_twentieth
  have hpi := Real.pi_gt_three
  have hden : 0 < 1 / 4 + t ^ 2 := by positivity
  rcases le_total t 1 with h1 | h1
  · have hK : |K| ≤ 3 / 4 * |t| * (Real.exp (-π) / (π - 1)) := abs_im_J_le_small t
    rw [abs_of_pos ht0] at hK
    have hq : Real.exp (-π) / (π - 1) ≤ 1 / 40 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hmain : 4 / 5 * t ≤ t / (1 / 4 + t ^ 2) := by
      rw [le_div_iff₀ hden]; nlinarith
    have hq' : 3 / 4 * t * (Real.exp (-π) / (π - 1)) ≤ 3 / 4 * t * (1 / 40) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    have := neg_abs_le K
    linarith
  · have hK : |K| ≤ 3 / 2 * (Real.exp (-π) / π) := abs_im_J_le t
    have hq : Real.exp (-π) / π ≤ 1 / 60 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hmain : 1 / 27 ≤ t / (1 / 4 + t ^ 2) := by
      rw [le_div_iff₀ hden]; nlinarith
    have := neg_abs_le K
    linarith

/-! ## The break: (4.4) is false -/

/-- `ω` is a continuous argument of `t ↦ ϕ(1/2 + it)` on `[0, T]` (the paper's `ω(t) = arg ϕ(1/2 + it)`). -/
def IsArgLift (ω : ℝ → ℝ) (T : ℝ) : Prop :=
  ContinuousOn ω (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, phi ((1 / 2 : ℂ) + t * I) = ‖phi ((1 / 2 : ℂ) + t * I)‖ * Complex.exp (ω t * I)

lemma sin_pos_of_lift {ω : ℝ → ℝ} {T : ℝ} (hω : IsArgLift ω T) (hT : T ≤ 26) :
    ∀ t ∈ Ioc 0 T, 0 < Real.sin (ω t) := by
  intro t ht
  have hpos := im_phi_pos ht.1 (ht.2.trans hT)
  have he := congrArg Complex.im (hω.2 t ⟨ht.1.le, ht.2⟩)
  rw [Complex.im_ofReal_mul, Complex.exp_im] at he
  have hre : ((ω t : ℂ) * I).re = 0 := by simp
  have him : ((ω t : ℂ) * I).im = ω t := by simp
  rw [hre, him, Real.exp_zero, one_mul] at he
  rw [he] at hpos
  exact pos_of_mul_pos_right hpos (norm_nonneg _)

/-- **The continuous argument `ω` is trapped in `(−2π, −π)`** on `(0, T]`, `T ≤ 26`, once
`ω(0) ∈ (−3π/2, −π/2)` (the paper's (4.7)). -/
theorem omega_trapped {ω : ℝ → ℝ} {T : ℝ} (hT : T ≤ 26) (hω : IsArgLift ω T)
    (h47 : ω 0 ∈ Ioo (-(3 * π / 2)) (-(π / 2))) : ∀ t ∈ Ioc 0 T, ω t ∈ Ioo (-(2 * π)) (-π) :=
  lift_trapped hω.1 (sin_pos_of_lift hω hT) h47

/-- **The paper's (4.9) is false**: for every `T₁ ∈ (0, 26]` (in particular every `T₁ ∈ (t₂, t₃)`,
`t₃ = 25.01…`), a continuous argument with `ω(0) ∈ (−3π/2, −π/2)` (their (4.7)) has
`ω(T₁) ∉ (π/2, 3π/2)`. -/
theorem not_eq_4_9 {ω : ℝ → ℝ} {T₁ : ℝ} (hT₁ : T₁ ∈ Ioc 0 26) (hω : IsArgLift ω T₁)
    (h47 : ω 0 ∈ Ioo (-(3 * π / 2)) (-(π / 2))) : ¬ (π / 2 < ω T₁ ∧ ω T₁ < 3 * π / 2) := by
  rintro ⟨h, -⟩
  have := (omega_trapped hT₁.2 hω h47 T₁ ⟨hT₁.1, le_rfl⟩).2
  linarith [Real.pi_pos]

/-- **(4.4) is false.** The paper's inequality (4.4), `|ω(T) − (θ(T) + arg ζ(1/2 + iT))| < π/2`, evaluated
with its own values `θ(0) + arg ζ(1/2) = −π` (4.6) and `θ(T₁) + arg ζ(1/2 + iT₁) = π` (4.8), cannot hold at
both `T = 0` and `T = T₁`, for any continuous argument `ω` of `ϕ(1/2 + it)` and any `T₁ ∈ (0, 26]`. -/
theorem eq_4_4_false {ω : ℝ → ℝ} {T₁ : ℝ} (hT₁ : T₁ ∈ Ioc 0 26) (hω : IsArgLift ω T₁) :
    ¬ (|ω 0 - (-π)| < π / 2 ∧ |ω T₁ - π| < π / 2) := by
  rintro ⟨h0, h1⟩
  rw [abs_lt] at h0 h1
  exact not_eq_4_9 hT₁ hω ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩

/-! ## The paper's `ω` exists (so the refutation is not vacuous) -/

/-- `t ↦ ϕ(1/2 + it)` is continuous. -/
theorem continuous_phi_line : Continuous fun t : ℝ => phi ((1 / 2 : ℂ) + t * I) := by
  have hline : Continuous fun t : ℝ => (1 / 2 : ℂ) + t * I :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hne : ∀ t : ℝ, (1 / 2 : ℂ) + t * I ≠ 0 := fun t h => by
    have := congrArg Complex.re h; simp at this
  refine (continuous_const.div hline hne).add ?_
  unfold J
  refine continuous_of_dominated (bound := fun x => 3 / 2 * Real.exp (-π * x)) (fun t => ?_)
    (fun t => ?_) ((exp_neg_integrableOn_Ioi 1 Real.pi_pos).const_mul _) ?_
  · exact (continuousOn_integrand _).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
    exact norm_integrand_le (le_of_lt hx) _ (by simp)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (by linarith [mem_Ioi.1 hx] : x ≠ 0)
    exact continuous_const.mul ((hline.div_const 2).sub continuous_const |>.const_cpow (Or.inl hx0))

/-- `ϕ(1/2) < 0`: it is real and `ϕ(1/2) = −2 + J(1/2)` with `|J(1/2)| ≤ (3/2)e^{−π}/π`. -/
theorem phi_half_neg :
    (phi ((1 / 2 : ℂ) + (0 : ℝ) * I)).im = 0 ∧ (phi ((1 / 2 : ℂ) + (0 : ℝ) * I)).re < 0 := by
  constructor
  · rw [im_phi_line]; simp
  · have hs : ((1 / 2 : ℂ) + (0 : ℝ) * I).re = 1 / 2 := by simp
    have hJ : ‖J ((1 / 2 : ℂ) + (0 : ℝ) * I)‖ ≤ 3 / 2 * (Real.exp (-π) / π) := by
      unfold J
      refine (norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi 1 Real.pi_pos).const_mul (3 / 2))
        ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx =>
          norm_integrand_le (le_of_lt hx) _ hs))).trans_eq ?_
      rw [integral_const_mul, integral_exp_Ioi_one (by linarith [Real.pi_pos]), neg_neg]
    have hre := (Complex.abs_re_le_norm (J ((1 / 2 : ℂ) + (0 : ℝ) * I))).trans hJ
    have he := exp_neg_pi_le_twentieth
    have hq : Real.exp (-π) / π ≤ 1 / 60 := by
      rw [div_le_iff₀ (by linarith [Real.pi_gt_three])]; nlinarith [Real.pi_gt_three]
    have h1 : (-1 / ((1 / 2 : ℂ) + (0 : ℝ) * I)).re = -2 := by norm_num
    rw [phi, Complex.add_re, h1]
    have := le_abs_self (J ((1 / 2 : ℂ) + (0 : ℝ) * I)).re
    linarith

/-- The paper's `ω`: `ω(t) = arg ϕ(1/2 + it) − 2π`. -/
def omega (t : ℝ) : ℝ := Complex.arg (phi ((1 / 2 : ℂ) + t * I)) - 2 * π

/-- **`omega` is a continuous argument of `ϕ(1/2 + it)` on `[0, 26]`, with `ω(0) = −π`**, so it satisfies
the paper's (4.7) and the hypotheses of `eq_4_4_false`. -/
theorem isArgLift_omega : IsArgLift omega 26 ∧ omega 0 = -π := by
  obtain ⟨him0, hre0⟩ := phi_half_neg
  have harg0 : Complex.arg (phi ((1 / 2 : ℂ) + (0 : ℝ) * I)) = π := Complex.arg_eq_pi_iff.2 ⟨hre0, him0⟩
  refine ⟨⟨?_, fun t _ => ?_⟩, by rw [omega, harg0]; ring⟩
  · intro t ht
    refine ContinuousWithinAt.sub ?_ continuousWithinAt_const
    rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · subst h0
      have hmaps : MapsTo (fun t : ℝ => phi ((1 / 2 : ℂ) + t * I)) (Icc 0 26) {z : ℂ | 0 ≤ z.im} := by
        intro u hu
        rcases eq_or_lt_of_le hu.1 with h | h
        · subst h; exact le_of_eq him0.symm
        · exact (im_phi_pos h hu.2).le
      exact ContinuousWithinAt.comp (g := Complex.arg) (f := fun u : ℝ => phi ((1 / 2 : ℂ) + u * I))
        (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero hre0 him0)
        continuous_phi_line.continuousWithinAt hmaps
    · have hslit : phi ((1 / 2 : ℂ) + t * I) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.2 (Or.inr (im_phi_pos hpos ht.2).ne')
      exact (ContinuousAt.comp (g := Complex.arg) (f := fun u : ℝ => phi ((1 / 2 : ℂ) + u * I))
        (Complex.continuousAt_arg hslit) continuous_phi_line.continuousAt).continuousWithinAt
  · conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (phi ((1 / 2 : ℂ) + t * I))]
    congr 1
    rw [omega, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
    have : Complex.exp ((((2 * π : ℝ)) : ℂ) * I) = 1 := by
      rw [show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring]; exact Complex.exp_two_pi_mul_I
    rw [this, div_one]

/-- **Unconditional, non-vacuous refutation of (4.4):** the paper's own `ω` (continuous argument of `ϕ`
on the critical line with `ω(0) = −π`, consistent with (4.4) at `T = 0`) violates (4.4) at every
`T₁ ∈ (0, 26]` where the paper's value is `π` — in particular on `(t₂, t₃)`, where (4.8) gives `π`. -/
theorem omega_violates_4_4 {T₁ : ℝ} (hT₁ : T₁ ∈ Ioc 0 26) : ¬ (|omega T₁ - π| < π / 2) := by
  obtain ⟨hω, h0⟩ := isArgLift_omega
  have hω' : IsArgLift omega T₁ := ⟨hω.1.mono (Icc_subset_Icc le_rfl hT₁.2), fun t ht =>
    hω.2 t ⟨ht.1, ht.2.trans hT₁.2⟩⟩
  intro h
  refine eq_4_4_false hT₁ hω' ⟨?_, h⟩
  rw [h0]; simp [Real.pi_pos]

/-! ## The true steps: Riemann's split `Λ(s) = ϕ(s) + ϕ(1 − s)` and `Λ = 2 Re ϕ` on the line -/

/-- `θ − 1` on `(1, ∞)`, zero elsewhere. -/
def tail (t : ℝ) : ℂ := (Ioi (1 : ℝ)).indicator (fun t => ((evenKernel 0 t - 1 : ℝ) : ℂ)) t

lemma f_modif_eq {t : ℝ} (ht : 0 < t) :
    (hurwitzEvenFEPair 0).f_modif t = tail t + (t : ℂ) ^ (-(1 / 2 : ℂ)) • tail t⁻¹ := by
  rcases lt_trichotomy 1 t with h | rfl | h
  · have h' : t⁻¹ ∉ Ioi (1 : ℝ) := notMem_Ioi.2 (inv_le_one_of_one_le₀ h.le)
    simp only [WeakFEPair.f_modif, Pi.add_apply, tail, indicator_of_mem (mem_Ioi.2 h),
      indicator_of_notMem (notMem_Ioo_of_ge h.le), indicator_of_notMem h', hurwitzEvenFEPair,
      Function.comp_apply, ite_true]
    simp
  · simp [WeakFEPair.f_modif, tail]
  · have h1 : t ∉ Ioi (1 : ℝ) := notMem_Ioi.2 h.le
    have h2 : t⁻¹ ∈ Ioi (1 : ℝ) := mem_Ioi.2 ((one_lt_inv₀ ht).2 h)
    simp only [WeakFEPair.f_modif, Pi.add_apply, tail, indicator_of_notMem h1,
      indicator_of_mem (mem_Ioo.2 ⟨ht, h⟩), indicator_of_mem h2, hurwitzEvenFEPair,
      Function.comp_apply, ite_true, zero_add]
    have hfe := evenKernel_functional_equation 0 t
    rw [← evenKernel_eq_cosKernel_of_zero, one_div t] at hfe
    have hc : (t : ℂ) ^ (-(1 / 2 : ℂ)) = ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ht.le]; push_cast; ring_nf
    have hr : t ^ (-(1 / 2 : ℝ)) = 1 / t ^ (1 / 2 : ℝ) := by rw [Real.rpow_neg ht.le, inv_eq_one_div]
    rw [hc, hfe, ← hr]
    simp only [smul_eq_mul, mul_one]
    push_cast
    ring

/-- `mellin tail (s/2) = 2 J(s)`. -/
lemma mellin_tail (s : ℂ) : mellin tail (s / 2) = 2 * J s := by
  unfold mellin J
  rw [← integral_const_mul]
  have e : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ (s / 2 - 1) • tail t
      = (Ioi (1 : ℝ)).indicator (fun x => 2 * ((psi x : ℂ) * (x : ℂ) ^ (s / 2 - 1))) t := by
    intro t _
    by_cases h : t ∈ Ioi (1 : ℝ)
    · simp only [tail, indicator_of_mem h, smul_eq_mul, psi]
      push_cast; ring
    · simp [tail, indicator_of_notMem h]
  rw [setIntegral_congr_fun measurableSet_Ioi e, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.2 (Ioi_subset_Ioi zero_le_one)]

lemma mellinConvergent_tail (s : ℂ) : MellinConvergent tail s := by
  have hF : MellinConvergent (hurwitzEvenFEPair 0).f_modif s :=
    ((hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin s).1
  unfold MellinConvergent at hF ⊢
  have h2 : IntegrableOn ((Ioi (1 : ℝ)).indicator fun t => (t : ℂ) ^ (s - 1) • (hurwitzEvenFEPair 0).f_modif t)
      (Ioi 0) := hF.indicator measurableSet_Ioi
  refine h2.congr_fun (fun t ht => ?_) measurableSet_Ioi
  by_cases h : t ∈ Ioi (1 : ℝ)
  · have h' : t⁻¹ ∉ Ioi (1 : ℝ) := notMem_Ioi.2 (inv_le_one_of_one_le₀ (le_of_lt h))
    rw [indicator_of_mem h, f_modif_eq (mem_Ioi.1 ht)]
    simp [tail, h']
  · rw [indicator_of_notMem h]; simp [tail, indicator_of_notMem h]

/-- **Riemann's split (the paper's (4.2)/(3.5)), true:** `Λ(s) = ϕ(s) + ϕ(1 − s)` for Mathlib's completed
zeta `Λ(s) = π^{−s/2}Γ(s/2)ζ(s)`. -/
theorem completedRiemannZeta_eq_phi (s : ℂ) : completedRiemannZeta s = phi s + phi (1 - s) := by
  have hG := mellinConvergent_tail (s / 2)
  have hF : MellinConvergent (hurwitzEvenFEPair 0).f_modif (s / 2) :=
    ((hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin (s / 2)).1
  set H : ℝ → ℂ := fun t => (t : ℂ) ^ (-(1 / 2 : ℂ)) • tail t⁻¹ with hH
  have hHc : MellinConvergent H (s / 2) := by
    refine (hF.sub hG).congr_fun (fun t (ht : 0 < t) => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply, hH, f_modif_eq ht, smul_add, add_sub_cancel_left]
  have e : mellin (hurwitzEvenFEPair 0).f_modif (s / 2) = mellin (fun t => tail t + H t) (s / 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by rw [f_modif_eq ht]
  have hadd : mellin (fun t => tail t + H t) (s / 2) = mellin tail (s / 2) + mellin H (s / 2) := by
    unfold mellin
    simp_rw [smul_add]
    exact integral_add hG hHc
  have hH2 : mellin H (s / 2) = 2 * J (1 - s) := by
    rw [hH, mellin_cpow_smul, mellin_comp_inv, ← mellin_tail]
    congr 1; ring
  have h0 : completedRiemannZeta₀ s = J s + J (1 - s) := by
    show (hurwitzEvenFEPair 0).Λ₀ (s / 2) / 2 = _
    unfold WeakFEPair.Λ₀
    rw [e, hadd, mellin_tail, hH2]
    ring
  rw [completedRiemannZeta_eq, h0, phi, phi]
  ring

/-- `J(s̄) = conj J(s)`. -/
lemma J_conj (s : ℂ) : J (starRingEnd ℂ s) = starRingEnd ℂ (J s) := by
  unfold J
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : 0 < x := by linarith [mem_Ioi.1 hx]
  rw [integrand_eq hx0, integrand_eq hx0, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, map_sub, map_div₀, map_one, map_ofNat]

/-- `ϕ(s̄) = conj ϕ(s)`. -/
lemma phi_conj (s : ℂ) : phi (starRingEnd ℂ s) = starRingEnd ℂ (phi s) := by
  rw [phi, phi, J_conj, map_add, map_div₀, map_neg, map_one]

/-- **On the critical line `Λ(1/2 + it) = 2 Re ϕ(1/2 + it)`** (the paper's (4.3)/(3.6), true). So the
principal-argument content of (4.4) — `ϕ` lies on the same side of the imaginary axis as the real number
`Λ` — holds trivially and says nothing about zeros. -/
theorem completedRiemannZeta_line (t : ℝ) :
    completedRiemannZeta ((1 / 2 : ℂ) + t * I) = 2 * ((phi ((1 / 2 : ℂ) + t * I)).re : ℂ) := by
  set s : ℂ := (1 / 2 : ℂ) + t * I
  have hs : 1 - s = starRingEnd ℂ s := by
    apply Complex.ext <;> norm_num [s]
  have hphi : phi (1 - s) = starRingEnd ℂ (phi s) := by
    rw [hs, phi_conj]
  rw [completedRiemannZeta_eq_phi, hphi, Complex.add_conj]
  push_cast; ring

end AuditFengWang
