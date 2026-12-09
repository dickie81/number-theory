/-
# A generation of fermions as the divisors of a squarefree number: anomalies are Möbius moments

Plain statement. Let `n` be squarefree, and call a function additive when it is `d ↦ Σ_{p ∣ d} y(p)` for weights `y`
on the primes. Then

  `Σ_{d ∣ n} μ(d) f₁(d) ⋯ f_k(d) = 0`

for additive `f₁, …, f_k`, as soon as `n` has more than `k` prime factors (`sum_divisors_moebius_mul_prod`). It is
inclusion–exclusion: `Σ_{d ∣ n} μ(d) χ(d) = ∏_{p ∣ n} (1 − χ(p))` for a completely multiplicative `χ`, and each factor
vanishes to first order at `χ = 1`. On subsets in place of divisors it is `sum_powerset_neg_one_pow_card_mul_prod_sum`.

Why it is here. One generation of the Standard Model's fermions, with their antiparticles and a right-handed
neutrino, is the exterior algebra of `ℂ⁵ = ℂ² ⊕ ℂ³` (isospin and colour): `32` states, one for each set of the five
labels, so one for each divisor of a squarefree number with five prime factors. The sign `μ(d)` is the chirality, a
gauge charge of the Cartan torus is additive, and a perturbative anomaly in `3 + 1` dimensions is a signed moment of
degree `1` or `3`. So every such anomaly cancels because `3 < 5`.
* **The hypercharges** (`generation_hypercharges`). With weight `3` on the two isospin labels and `−2` on the three
  colour labels, the sixteen states with `μ = +1` have the hypercharges `1` (six times), `−4`, `2` (three times
  each), `−3` (twice), `6` and `0`: the quark doublet, the anti-up and anti-down quarks, the lepton doublet, the
  anti-electron and the anti-neutrino, in units of the quark doublet's. These are the charges of
  `HyperchargeFermat.standardModel` at `q = 1` (`gaugeAnomalyFree_generation`).
* **Their anomalies** (`generation_moment_eq_zero`, `generation_anomalies`). The signed moments of degree `0` to `4`
  vanish. On the sixteen left-handed fields the sum of the hypercharges and the sum of their cubes are `0`, and the
  sum of their fifth powers is `4320`: half the signed fifth moment `8640 = −5!·3²·(−2)³`, the first signed moment
  that does not vanish (`generation_fifth_moment`).
* **Electric charge and the weak mixing angle** (`charge_eq`, `generation_charges`, `weak_mixing`). With `T₃`
  additive too (`±1/2` on the two isospin labels), the electric charge is `Q = T₃ + Y/6`, the sixteen fields have the
  Standard Model's electric charges, and `Σ T₃² / Σ Q² = 3/8` over them: the value of `sin²θ_W` when the three gauge
  couplings are equal.
* **Three labels are too few** (`three_labels_cubic_moment`): with three labels the cubic moment of the counting
  function is `−6`.

Source: the exterior algebra is the `SU(5)` picture of H. Georgi and S. L. Glashow, in the form of J. Baez and
J. Huerta, *The algebra of grand unified theories*, Bull. Amer. Math. Soc. 47 (2010); the Möbius function as `(−1)^F`
is D. Spector's, Commun. Math. Phys. 127 (1990). The vanishing itself is elementary.
-/
import HyperchargeFermat

open Finset

namespace GenerationMoments

section Moments

variable {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [CommRing R]

/-- **Signed moments of additive functions vanish in low degree.** For functions `y i : ι → R`, `i ∈ I`, and a
finite set `s` with more elements than `I`: `Σ_{t ⊆ s} (−1)^{|t|} ∏_{i ∈ I} Σ_{j ∈ t} y i j = 0`. -/
theorem sum_powerset_neg_one_pow_card_mul_prod_sum (y : κ → ι → R) (s : Finset ι) :
    ∀ I : Finset κ, #I < #s → ∑ t ∈ s.powerset, (-1 : R) ^ #t * ∏ i ∈ I, ∑ j ∈ t, y i j = 0 := by
  induction s using Finset.induction_on with
  | empty => intro I h; simp at h
  | insert a s ha ih =>
    intro I hI
    rw [Finset.card_insert_of_notMem ha] at hI
    rw [Finset.sum_powerset_insert ha]
    have step : ∀ t ∈ s.powerset, (-1 : R) ^ #(insert a t) * ∏ i ∈ I, ∑ j ∈ insert a t, y i j =
        -∑ J ∈ I.powerset, (∏ i ∈ J, y i a) * ((-1 : R) ^ #t * ∏ i ∈ I \ J, ∑ j ∈ t, y i j) := by
      intro t ht
      have hat : a ∉ t := fun h => ha (Finset.mem_powerset.1 ht h)
      have hins : ∀ i ∈ I, ∑ j ∈ insert a t, y i j = y i a + ∑ j ∈ t, y i j := fun i _ => Finset.sum_insert hat
      rw [Finset.card_insert_of_notMem hat, pow_succ, Finset.prod_congr rfl hins, Finset.prod_add, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun J _ => ?_
      ring
    have inner : ∀ J ∈ I.powerset,
        ∑ t ∈ s.powerset, (∏ i ∈ J, y i a) * ((-1 : R) ^ #t * ∏ i ∈ I \ J, ∑ j ∈ t, y i j) =
          if J = ∅ then ∑ t ∈ s.powerset, (-1 : R) ^ #t * ∏ i ∈ I, ∑ j ∈ t, y i j else 0 := by
      intro J hJ
      rw [← Finset.mul_sum]
      split_ifs with h
      · subst h; simp
      · have hlt : #(I \ J) < #s := by
          have h1 : #(I \ J) < #I :=
            Finset.card_lt_card (Finset.sdiff_ssubset (Finset.mem_powerset.1 hJ) (Finset.nonempty_iff_ne_empty.2 h))
          omega
        rw [ih (I \ J) hlt, mul_zero]
    rw [Finset.sum_congr rfl step, Finset.sum_neg_distrib, Finset.sum_comm, Finset.sum_congr rfl inner,
      Finset.sum_ite_eq']
    simp

end Moments

section Divisors

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {κ R : Type*} [DecidableEq κ] [CommRing R]

/-- For a squarefree `d`, `μ(d) = (−1)^{ω(d)}` with `ω(d)` the number of prime factors. -/
theorem moebius_eq_neg_one_pow_card_primeFactors {d : ℕ} (hd : Squarefree d) :
    μ d = (-1) ^ #d.primeFactors := by
  rw [moebius_apply_of_squarefree hd, ← (cardDistinctFactors_eq_cardFactors_iff_squarefree hd.ne_zero).2 hd,
    cardDistinctFactors_apply, ← List.card_toFinset]
  rfl

/-- **Möbius moments of additive functions vanish in low degree.** For a squarefree `n` with more than `#I` prime
factors: `Σ_{d ∣ n} μ(d) ∏_{i ∈ I} Σ_{p ∣ d} y i p = 0`. -/
theorem sum_divisors_moebius_mul_prod {n : ℕ} (hn : Squarefree n) (y : κ → ℕ → R) (I : Finset κ)
    (h : #I < #n.primeFactors) :
    ∑ d ∈ n.divisors, (μ d : R) * ∏ i ∈ I, ∑ p ∈ d.primeFactors, y i p = 0 := by
  rw [← sum_powerset_neg_one_pow_card_mul_prod_sum y n.primeFactors I h]
  refine Finset.sum_nbij' (fun d => d.primeFactors) (fun t => ∏ p ∈ t, p) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    exact Finset.mem_powerset.2 (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hn.ne_zero)
  · intro t ht
    refine Nat.mem_divisors.2 ⟨?_, hn.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hn]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.1 ht)
  · intro d hd
    exact Nat.prod_primeFactors_of_squarefree (hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
  · intro t ht
    exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.1 ht hp)
  · intro d hd
    rw [moebius_eq_neg_one_pow_card_primeFactors (hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))]
    push_cast
    rfl

end Divisors

section Generation

/-- **The hypercharge of a state of one generation**: a set of the five labels `0, 1` (isospin) and `2, 3, 4`
(colour), with weight `3` on an isospin label and `−2` on a colour label. The unit is the quark doublet's charge. -/
def hypercharge (t : Finset (Fin 5)) : ℤ := ∑ j ∈ t, if j.val < 2 then 3 else -2

/-- **The left-handed fields**: the sets with an even number of labels, `μ = +1`. -/
def leftHanded : Finset (Finset (Fin 5)) := (Finset.univ : Finset (Fin 5)).powerset.filter fun t => Even #t

/-- **The signed moments of the hypercharge vanish below degree `5`.** -/
theorem generation_moment_eq_zero {k : ℕ} (hk : k < 5) :
    ∑ t ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℤ) ^ #t * hypercharge t ^ k = 0 := by
  have h := sum_powerset_neg_one_pow_card_mul_prod_sum
    (fun (_ : Fin k) (j : Fin 5) => if j.val < 2 then (3 : ℤ) else -2) Finset.univ Finset.univ (by simpa using hk)
  simpa [hypercharge, Finset.prod_const] using h

/-- **The first moment that does not vanish is the fifth**: `−5!·3²·(−2)³ = 8640`. -/
theorem generation_fifth_moment :
    ∑ t ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℤ) ^ #t * hypercharge t ^ 5 = 8640 := by
  decide

/-- **The sixteen left-handed fields have the Standard Model's hypercharges**, in units of the quark doublet's:
`1` six times, `−4` and `2` three times each, `−3` twice, `6` and `0`. -/
theorem generation_hypercharges :
    leftHanded.val.map hypercharge = {0, 6, 1, 1, 1, 1, 1, 1, -4, -4, -4, 2, 2, 2, -3, -3} := by
  decide

/-- **The anomalies of one generation.** Over the sixteen left-handed fields the hypercharges sum to `0`
(the gravitational anomaly), their cubes sum to `0` (the cubic anomaly), and their fifth powers to `4320`. -/
theorem generation_anomalies :
    ∑ t ∈ leftHanded, hypercharge t = 0 ∧ ∑ t ∈ leftHanded, hypercharge t ^ 3 = 0 ∧
      ∑ t ∈ leftHanded, hypercharge t ^ 5 = 4320 := by
  decide

/-- **The same charges cancel the three gauge anomalies** of `HyperchargeFermat`, at three colours and `q = 1`. -/
theorem gaugeAnomalyFree_generation : HyperchargeFermat.GaugeAnomalyFree 3 (1 : ℚ) (-4) 2 (-3) 6 := by
  have h := HyperchargeFermat.gaugeAnomalyFree_standard 3 (1 : ℚ)
  norm_num at h
  exact h

/-- **Three labels are too few**: the cubic signed moment of the number of labels is `−6`. -/
theorem three_labels_cubic_moment :
    ∑ t ∈ (Finset.univ : Finset (Fin 3)).powerset, (-1 : ℤ) ^ #t * (#t : ℤ) ^ 3 = -6 := by
  decide

/-- **Twice the weak isospin `T₃`** of a state: `+1` for the label `0` (isospin up), `−1` for the label `1`. -/
def isospin2 (t : Finset (Fin 5)) : ℤ := ∑ j ∈ t, if j.val = 0 then 1 else if j.val = 1 then -1 else 0

/-- **Three times the electric charge** of a state: `3` for the label `0`, `0` for the label `1`, `−1` for a colour. -/
def charge3 (t : Finset (Fin 5)) : ℤ := ∑ j ∈ t, if j.val = 0 then 3 else if j.val = 1 then 0 else -1

/-- **The electric charge is `Q = T₃ + Y/6`**, with `Y` in units of the quark doublet's hypercharge. -/
theorem charge_eq : ∀ t : Finset (Fin 5), 2 * charge3 t = 3 * isospin2 t + hypercharge t := by
  decide

/-- **The sixteen left-handed fields have the Standard Model's electric charges**, here times `3`: the neutrino and
anti-neutrino `0`, the electron `−3` and anti-electron `3`, and three colours each of the up quark `2`, the down quark
`−1`, the anti-up `−2` and the anti-down `1`. -/
theorem generation_charges :
    leftHanded.val.map charge3 = {0, 3, 2, 2, 2, -1, -1, -1, -2, -2, -2, 1, 1, 1, 0, -3} := by
  decide

/-- Over the sixteen left-handed fields `Σ (2T₃)² = 8` and `Σ (3Q)² = 48`. -/
theorem weak_mixing_sums :
    ∑ t ∈ leftHanded, isospin2 t ^ 2 = 8 ∧ ∑ t ∈ leftHanded, charge3 t ^ 2 = 48 := by
  decide

/-- **`Σ T₃² / Σ Q² = 3/8` over one generation.** This ratio is the value of `sin²θ_W` when the three gauge couplings
are equal; that reading is physics and is not part of the statement. -/
theorem weak_mixing :
    (∑ t ∈ leftHanded, ((isospin2 t : ℚ) / 2) ^ 2) / (∑ t ∈ leftHanded, ((charge3 t : ℚ) / 3) ^ 2) = 3 / 8 := by
  have e1 : ∑ t ∈ leftHanded, ((isospin2 t : ℚ) / 2) ^ 2 = ((∑ t ∈ leftHanded, isospin2 t ^ 2 : ℤ) : ℚ) / 4 := by
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => by ring
  have e2 : ∑ t ∈ leftHanded, ((charge3 t : ℚ) / 3) ^ 2 = ((∑ t ∈ leftHanded, charge3 t ^ 2 : ℤ) : ℚ) / 9 := by
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [e1, e2, weak_mixing_sums.1, weak_mixing_sums.2]
  norm_num

end Generation

end GenerationMoments
