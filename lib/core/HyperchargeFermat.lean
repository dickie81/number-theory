/-
# The Standard Model's hypercharges, from Fermat's Last Theorem for cubes

Plain statement. Take one generation of the Standard Model's fermions with `N` colours, every field written
left-handed: the quark doublet, of hypercharge `q`; the anti-up and anti-down quarks, `u` and `d`; the lepton doublet,
`l`; the anti-electron, `e`. A gauge theory is consistent only if its anomalies cancel. For the gauge group
`SU(N) × SU(2) × U(1)` these are three conditions on the charges, and a fourth if gravity is included:

* `SU(N)² U(1)`: `2q + u + d = 0` (`colourAnomaly`);
* `SU(2)² U(1)`: `Nq + l = 0` (`weakAnomaly`);
* `U(1)³`: `2Nq³ + Nu³ + Nd³ + 2l³ + e³ = 0` (`cubicAnomaly`);
* gravity² `U(1)`: `2Nq + Nu + Nd + 2l + e = 0` (`gravAnomaly`).

The first two are linear, and on them the cubic one is Fermat's equation (`cubicAnomaly_eq`):

  `cubicAnomaly = e³ − x³ − y³`, with `x = (N + 1)q + u` and `y = (N − 1)q − u`.

* **The hypercharges** (`classification`, `standardModel`). Rational charges that cancel the three gauge anomalies
  are the Standard Model's, `(u, d, l, e) = (−(N + 1)q, (N − 1)q, −Nq, 2Nq)`, or these with `u` and `d` exchanged, or
  the trivial `q = l = e = 0`, `d = −u`. For `N = 3` and `q = 1/6` the first is `(−2/3, 1/3, −1/2, 1)`. The three
  cases are `x = 0`, `y = 0` and `e = 0`, the three rational points of the cubic `x³ + y³ = e³`; that there is no
  other is Fermat's Last Theorem for the exponent `3` (Mathlib's `fermatLastTheoremThree`).
* **Gravity is free** (`gravAnomaly_eq_zero`). The gravitational anomaly then cancels too; it was not assumed.
* **It is Fermat's theorem, and no less** (`fermatLastTheoremWith_three_iff`). Over an ordered field `K`, "charges in
  `K` that cancel the three gauge anomalies cancel the gravitational one" holds if and only if `x³ + y³ = z³` has no
  solution in nonzero elements of `K`. Each direction is elementary algebra; neither uses Fermat's theorem for `ℚ`.
* **Rationality is needed** (`exists_real_gravAnomaly_ne_zero`). Over `ℝ` the charges
  `(q, u, d, l, e) = (6, −6 + 17√2, −6 − 17√2, −18, 42)` cancel the three gauge anomalies for `N = 3` and not the
  gravitational one: `(18 + 17√2)³ + (18 − 17√2)³ = 42³`.

Source: N. Lohitsiri and D. Tong, *Hypercharge quantisation and Fermat's Last Theorem*, SciPost Phys. 8 (2020), for
`N = 3`. Fermat's Last Theorem for the exponent `3` is Mathlib's. The statement for `N = 3` that the gauge conditions
imply the gravitational one was formalised before, in physlib (`SM.SMNoGrav.One.accGravSatisfied`); see
`formalisations/hypercharge-fermat.md`.
-/
import Mathlib

namespace HyperchargeFermat

section Field

variable {K : Type*} [Field K]

/-- **The `SU(N)² U(1)` anomaly**, up to a factor: `2q + u + d`. -/
def colourAnomaly (q u d : K) : K := 2 * q + u + d

/-- **The `SU(2)² U(1)` anomaly**, up to a factor: `Nq + l`. -/
def weakAnomaly (N : ℕ) (q l : K) : K := N * q + l

/-- **The `U(1)³` anomaly**: the sum of the cubes of the charges, `2Nq³ + Nu³ + Nd³ + 2l³ + e³`. -/
def cubicAnomaly (N : ℕ) (q u d l e : K) : K := 2 * N * q ^ 3 + N * u ^ 3 + N * d ^ 3 + 2 * l ^ 3 + e ^ 3

/-- **The mixed gravitational anomaly**: the sum of the charges, `2Nq + Nu + Nd + 2l + e`. -/
def gravAnomaly (N : ℕ) (q u d l e : K) : K := 2 * N * q + N * u + N * d + 2 * l + e

/-- **The three gauge anomalies cancel.** -/
def GaugeAnomalyFree (N : ℕ) (q u d l e : K) : Prop :=
  colourAnomaly q u d = 0 ∧ weakAnomaly N q l = 0 ∧ cubicAnomaly N q u d l e = 0

/-- **The cubic anomaly is Fermat's cubic.** On the two linear conditions,
`cubicAnomaly = e³ − x³ − y³` with `x = (N + 1)q + u` and `y = (N − 1)q − u`. -/
theorem cubicAnomaly_eq (N : ℕ) {q u d l : K} (e : K) (hc : colourAnomaly q u d = 0)
    (hw : weakAnomaly N q l = 0) :
    cubicAnomaly N q u d l e = e ^ 3 - ((N + 1) * q + u) ^ 3 - ((N - 1) * q - u) ^ 3 := by
  have hc' : 2 * q + u + d = 0 := hc
  have hw' : (N : K) * q + l = 0 := hw
  obtain rfl : d = -2 * q - u := by linear_combination hc'
  obtain rfl : l = -N * q := by linear_combination hw'
  simp only [cubicAnomaly]
  ring

/-- **On the two linear conditions the gravitational anomaly is `e − x − y`**, `x + y = 2Nq`. -/
theorem gravAnomaly_eq (N : ℕ) {q u d l : K} (e : K) (hc : colourAnomaly q u d = 0)
    (hw : weakAnomaly N q l = 0) : gravAnomaly N q u d l e = e - 2 * N * q := by
  have hc' : 2 * q + u + d = 0 := hc
  have hw' : (N : K) * q + l = 0 := hw
  obtain rfl : d = -2 * q - u := by linear_combination hc'
  obtain rfl : l = -N * q := by linear_combination hw'
  simp only [gravAnomaly]
  ring

/-- **The Standard Model's charges cancel the three gauge anomalies**, for every `N` and every `q`. -/
theorem gaugeAnomalyFree_standard (N : ℕ) (q : K) :
    GaugeAnomalyFree N q (-(N + 1) * q) ((N - 1) * q) (-N * q) (2 * N * q) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [colourAnomaly]; ring
  · simp only [weakAnomaly]; ring
  · simp only [cubicAnomaly]; ring

end Field

section Ordered

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **The classification, from Fermat's theorem over `K`.** If `x³ + y³ = z³` has no solution in nonzero elements
of the ordered field `K`, then charges in `K` that cancel the three gauge anomalies are the trivial ones, the
Standard Model's, or the Standard Model's with `u` and `d` exchanged. -/
theorem classification_of_fermat (hF : FermatLastTheoremWith K 3) {N : ℕ} (hN : N ≠ 0) {q u d l e : K}
    (h : GaugeAnomalyFree N q u d l e) :
    (q = 0 ∧ l = 0 ∧ e = 0 ∧ d = -u) ∨
      (u = -(N + 1) * q ∧ d = (N - 1) * q ∧ l = -N * q ∧ e = 2 * N * q) ∨
      (u = (N - 1) * q ∧ d = -(N + 1) * q ∧ l = -N * q ∧ e = 2 * N * q) := by
  obtain ⟨hc, hw, h3⟩ := h
  have hN' : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hN
  have key := cubicAnomaly_eq N e hc hw
  rw [h3] at key
  have hc' : 2 * q + u + d = 0 := hc
  have hw' : (N : K) * q + l = 0 := hw
  have hd : d = -2 * q - u := by linear_combination hc'
  have hl : l = -N * q := by linear_combination hw'
  have h3o : Odd 3 := by decide
  by_cases hx : (N + 1) * q + u = 0
  · -- `x = 0`: the Standard Model
    have hu : u = -(N + 1) * q := by linear_combination hx
    have he : e = (N - 1) * q - u := h3o.pow_inj.1 (by linear_combination -key + ((N + 1) * q + u) ^ 2 * hx)
    exact Or.inr (Or.inl ⟨hu, by rw [hd, hu]; ring, hl, by rw [he, hu]; ring⟩)
  by_cases hy : (N - 1) * q - u = 0
  · -- `y = 0`: the Standard Model with `u` and `d` exchanged
    have hu : u = (N - 1) * q := by linear_combination -hy
    have he : e = (N + 1) * q + u := h3o.pow_inj.1 (by linear_combination -key + ((N - 1) * q - u) ^ 2 * hy)
    exact Or.inr (Or.inr ⟨hu, by rw [hd, hu]; ring, hl, by rw [he, hu]; ring⟩)
  by_cases he : e = 0
  · -- `e = 0`: the trivial solution
    have hxy : (N + 1) * q + u = -((N - 1) * q - u) :=
      h3o.pow_inj.1 (by linear_combination key + e ^ 2 * he)
    have hq : q = 0 := by
      have h2 : (2 : K) * N * q = 0 := by linear_combination hxy
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h (mul_ne_zero two_ne_zero hN')
      · exact h
    exact Or.inl ⟨hq, by rw [hl, hq]; ring, he, by rw [hd, hq]; ring⟩
  · exact absurd (by linear_combination key) (hF _ _ _ hx hy he)

/-- **Gravity is free, from Fermat's theorem over `K`.** -/
theorem gravAnomaly_eq_zero_of_fermat (hF : FermatLastTheoremWith K 3) {N : ℕ} (hN : N ≠ 0) {q u d l e : K}
    (h : GaugeAnomalyFree N q u d l e) : gravAnomaly N q u d l e = 0 := by
  rw [gravAnomaly_eq N e h.1 h.2.1]
  rcases classification_of_fermat hF hN h with ⟨hq, -, he, -⟩ | ⟨-, -, -, he⟩ | ⟨-, -, -, he⟩
  · rw [hq, he]; ring
  · rw [he]; ring
  · rw [he]; ring

/-- **Fermat's theorem over `K`, from "gravity is free".** A solution `a³ + b³ = c³` gives the charges with
`x = a`, `y = b`, `e = c`, whose gravitational anomaly is `c − a − b`; and `c = a + b` gives `3ab(a + b) = 0`. -/
theorem fermat_of_gravAnomaly_eq_zero {N : ℕ} (hN : N ≠ 0)
    (h : ∀ q u d l e : K, GaugeAnomalyFree N q u d l e → gravAnomaly N q u d l e = 0) :
    FermatLastTheoremWith K 3 := by
  intro a b c ha hb hc habc
  have hN' : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hN
  set q : K := (a + b) / (2 * N) with hq
  have hNq : (N : K) * q = (a + b) / 2 := by rw [hq]; field_simp
  set u : K := (a - b) / 2 - q with hu
  have hcol : colourAnomaly q u (-2 * q - u) = 0 := by simp only [colourAnomaly]; ring
  have hweak : weakAnomaly N q (-N * q) = 0 := by simp only [weakAnomaly]; ring
  have hx : ((N : K) + 1) * q + u = a := by rw [hu]; linear_combination hNq
  have hy : ((N : K) - 1) * q - u = b := by rw [hu]; linear_combination hNq
  have hcub : cubicAnomaly N q u (-2 * q - u) (-N * q) c = 0 := by
    rw [cubicAnomaly_eq N c hcol hweak, hx, hy]
    linear_combination -habc
  have hg := h q u (-2 * q - u) (-N * q) c ⟨hcol, hweak, hcub⟩
  rw [gravAnomaly_eq N c hcol hweak] at hg
  have hcab : c = a + b := by linear_combination hg + 2 * hNq
  have h3 : (3 : K) * (a * b * (a + b)) = 0 := by rw [hcab] at habc; linear_combination -habc
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd h three_ne_zero
  · rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact ha h
      · exact hb h
    · exact hc (hcab.trans h)

/-- **Hypercharge and Fermat's cubic.** Over an ordered field `K`, and for `N ≥ 1` colours: charges in `K` that
cancel the three gauge anomalies always cancel the gravitational one, if and only if `x³ + y³ = z³` has no solution in
nonzero elements of `K`. -/
theorem fermatLastTheoremWith_three_iff {N : ℕ} (hN : N ≠ 0) :
    FermatLastTheoremWith K 3 ↔
      ∀ q u d l e : K, GaugeAnomalyFree N q u d l e → gravAnomaly N q u d l e = 0 :=
  ⟨fun hF _ _ _ _ _ h => gravAnomaly_eq_zero_of_fermat hF hN h, fermat_of_gravAnomaly_eq_zero hN⟩

end Ordered

/-- Fermat's Last Theorem for the exponent `3`, over `ℚ` (Mathlib's `fermatLastTheoremThree`). -/
theorem fermat_rat : FermatLastTheoremWith ℚ 3 := fermatLastTheoremFor_iff_rat.1 fermatLastTheoremThree

/-- **The hypercharges are the Standard Model's.** Rational charges that cancel the three gauge anomalies of one
generation with `N ≥ 1` colours are trivial (`q = l = e = 0`, `d = −u`), or the Standard Model's,
`(u, d, l, e) = (−(N + 1)q, (N − 1)q, −Nq, 2Nq)`, or these with `u` and `d` exchanged. -/
theorem classification {N : ℕ} (hN : N ≠ 0) {q u d l e : ℚ} (h : GaugeAnomalyFree N q u d l e) :
    (q = 0 ∧ l = 0 ∧ e = 0 ∧ d = -u) ∨
      (u = -(N + 1) * q ∧ d = (N - 1) * q ∧ l = -N * q ∧ e = 2 * N * q) ∨
      (u = (N - 1) * q ∧ d = -(N + 1) * q ∧ l = -N * q ∧ e = 2 * N * q) :=
  classification_of_fermat fermat_rat hN h

/-- **Gravity is free.** Rational charges that cancel the three gauge anomalies cancel the mixed gravitational
anomaly. -/
theorem gravAnomaly_eq_zero {N : ℕ} (hN : N ≠ 0) {q u d l e : ℚ} (h : GaugeAnomalyFree N q u d l e) :
    gravAnomaly N q u d l e = 0 :=
  gravAnomaly_eq_zero_of_fermat fermat_rat hN h

/-- **Three colours.** With `q ≠ 0`, rational charges that cancel the three gauge anomalies are
`(u, d, l, e) = (−4q, 2q, −3q, 6q)`, the Standard Model's (`(−2/3, 1/3, −1/2, 1)` at `q = 1/6`), or these with `u`
and `d` exchanged. -/
theorem standardModel {q u d l e : ℚ} (h : GaugeAnomalyFree 3 q u d l e) (hq : q ≠ 0) :
    (u = -4 * q ∧ d = 2 * q ∧ l = -3 * q ∧ e = 6 * q) ∨ (u = 2 * q ∧ d = -4 * q ∧ l = -3 * q ∧ e = 6 * q) := by
  rcases classification (by norm_num) h with ⟨h0, -⟩ | ⟨hu, hd, hl, he⟩ | ⟨hu, hd, hl, he⟩
  · exact absurd h0 hq
  · refine Or.inl ⟨?_, ?_, ?_, ?_⟩ <;> [rw [hu]; rw [hd]; rw [hl]; rw [he]] <;> push_cast <;> ring
  · refine Or.inr ⟨?_, ?_, ?_, ?_⟩ <;> [rw [hu]; rw [hd]; rw [hl]; rw [he]] <;> push_cast <;> ring

/-- **Rationality is needed.** Real charges can cancel the three gauge anomalies and not the gravitational one:
`(q, u, d, l, e) = (6, −6 + 17√2, −6 − 17√2, −18, 42)` for three colours, from
`(18 + 17√2)³ + (18 − 17√2)³ = 42³`. -/
theorem exists_real_gravAnomaly_ne_zero :
    ∃ q u d l e : ℝ, GaugeAnomalyFree 3 q u d l e ∧ gravAnomaly 3 q u d l e ≠ 0 := by
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨6, -6 + 17 * √2, -6 - 17 * √2, -18, 42, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [colourAnomaly]; ring
  · simp only [weakAnomaly]; norm_num
  · simp only [cubicAnomaly]; push_cast; linear_combination (-31212 : ℝ) * h2
  · simp only [gravAnomaly]; push_cast; ring_nf; norm_num

/-- **Fermat's theorem fails over `ℝ`**, which is the previous statement read through
`fermatLastTheoremWith_three_iff`. -/
theorem not_fermat_real : ¬FermatLastTheoremWith ℝ 3 := fun hF => by
  obtain ⟨q, u, d, l, e, h, hg⟩ := exists_real_gravAnomaly_ne_zero
  exact hg (gravAnomaly_eq_zero_of_fermat hF (by norm_num) h)

end HyperchargeFermat
