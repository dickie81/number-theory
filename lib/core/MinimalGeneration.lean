/-
# One generation is the smallest chiral representation of its gauge group

Plain statement. Fix the gauge group `SU(3) × SU(2) × U(1)` and take any collection of left-handed fermion fields,
each a colour triplet, antitriplet or singlet and a weak doublet or singlet, with rational hypercharges. Suppose that

* the anomalies cancel (`Theory.AnomalyFree`): `SU(3)³`, `SU(3)² U(1)`, `SU(2)² U(1)`, `U(1)³`, the mixed
  gravitational one, and Witten's global `SU(2)` anomaly (an even number of doublets);
* no quark doublet has its conjugate present, and no colour triplet has its conjugate present (otherwise the two
  can pair into a mass term);
* colour acts on some field, and some weak doublet has a nonzero hypercharge.

Then the theory has at least `15` fermions (`fifteen_le_fermions`), and if it has exactly `15`, or at most `15`, it is
one generation of the Standard Model: a quark doublet of charge `q ≠ 0`, antitriplets of charges `−4q` and `2q`, a
lepton doublet of charge `−3q` and a singlet of charge `6q`, or the conjugate of this (`eq_standard_of_fermions_le`).
The generation itself satisfies the hypotheses (`standard_anomalyFree`).

The hypothesis on the doublet is needed (`neutral_anomalyFree`): a quark doublet and a lepton doublet of charge `0`
with two antitriplets of charges `u` and `−u` cancel every anomaly with `14` fermions. A single neutral doublet has no
mass term, so this theory is chiral in that sense. If every field must carry hypercharge, or a field equivalent to its
own conjugate does not count as chiral, one generation is the smallest theory outright.

The global form of the gauge group does this by itself. For `S(U(2) × U(3)) = (SU(3) × SU(2) × U(1)) / ℤ₆`, the
charge `6Y` of a field is an integer fixed modulo `6` by its representation of `SU(3) × SU(2)` (`Theory.GlobalForm`),
and on a doublet it is odd, so never zero (`Theory.doublet_ne_zero`). So for theories of `S(U(2) × U(3))` on which
colour and isospin both act, no condition on the hypercharges is needed (`Theory.fifteen_le_fermions_of_globalForm`,
`Theory.eq_standard_of_globalForm`): the `14`-fermion theory is not one of them (`Theory.neutral_not_globalForm`), and
the generation is (`Theory.standard_globalForm`). This is the global form whose weight lattice, with its invariant
form, is self-dual (`ChargeLattice`).

The proof is a count. The `SU(3)³` condition, Witten's condition and the bound `15` leave four shapes. In two of them
the `SU(3)² U(1)` condition forces a conjugate pair. In the third, the shape of a generation without its singlet, the
gravitational condition makes the doublets neutral. The fourth is the shape of a generation, where
`HyperchargeFermat.standardModel` gives the charges.

Source: C. Q. Geng and R. E. Marshak, Phys. Rev. D 39 (1989), for the minimality of the fifteen states among these
representations; J. A. Minahan, P. Ramond and R. C. Warner, Phys. Rev. D 41 (1990), for the second hypercharge
assignment, which without its inert singlet is the `14`-fermion theory (written out by C. D. Froggatt, D. J. Smith
and H. B. Nielsen, Phys. Rev. D 55 (1997)). A computer search over all irreducible representations
(`scripts/arithmetic_universe/standard_model/minimal.py` on the branch `arithmetic-universe`) finds the same list.
-/
import HyperchargeFermat

open Multiset

namespace MinimalGeneration

/-- **A theory**: the hypercharges of its left-handed fields, sorted by their representation of `SU(3) × SU(2)`. -/
structure Theory where
  /-- quark doublets, `(3, 2)` -/
  Q : Multiset ℚ
  /-- conjugate quark doublets, `(3̄, 2)` -/
  Qc : Multiset ℚ
  /-- colour triplets, `(3, 1)` -/
  T : Multiset ℚ
  /-- colour antitriplets, `(3̄, 1)` -/
  Tc : Multiset ℚ
  /-- weak doublets, `(1, 2)` -/
  D : Multiset ℚ
  /-- singlets, `(1, 1)` -/
  S : Multiset ℚ

namespace Theory

/-- Two theories with the same six multisets are equal. -/
theorem ext_fields {X Y : Theory} (hQ : X.Q = Y.Q) (hQc : X.Qc = Y.Qc) (hT : X.T = Y.T) (hTc : X.Tc = Y.Tc)
    (hD : X.D = Y.D) (hS : X.S = Y.S) : X = Y := by
  cases X; cases Y; simp_all

/-- The sum of the cubes of the charges. -/
def cubes (m : Multiset ℚ) : ℚ := (m.map fun y => y ^ 3).sum

/-- **The number of fermions.** -/
def fermions (X : Theory) : ℕ :=
  6 * card X.Q + 6 * card X.Qc + 3 * card X.T + 3 * card X.Tc + 2 * card X.D + card X.S

/-- **The anomalies cancel.** -/
structure AnomalyFree (X : Theory) : Prop where
  /-- `SU(3)³`: as many triplets as antitriplets. -/
  colour3 : 2 * card X.Q + card X.T = 2 * card X.Qc + card X.Tc
  /-- `SU(3)² U(1)`. -/
  colour : 2 * X.Q.sum + 2 * X.Qc.sum + X.T.sum + X.Tc.sum = 0
  /-- `SU(2)² U(1)`. -/
  weak : 3 * X.Q.sum + 3 * X.Qc.sum + X.D.sum = 0
  /-- `U(1)³`. -/
  cubic : 6 * cubes X.Q + 6 * cubes X.Qc + 3 * cubes X.T + 3 * cubes X.Tc + 2 * cubes X.D + cubes X.S = 0
  /-- The mixed gravitational anomaly. -/
  grav : 6 * X.Q.sum + 6 * X.Qc.sum + 3 * X.T.sum + 3 * X.Tc.sum + 2 * X.D.sum + X.S.sum = 0
  /-- Witten's anomaly: an even number of doublets. -/
  witten : (3 * card X.Q + 3 * card X.Qc + card X.D) % 2 = 0

/-- **One generation of the Standard Model**, with quark doublet of charge `q`. -/
def standard (q : ℚ) : Theory := ⟨{q}, 0, 0, {-4 * q, 2 * q}, {-3 * q}, {6 * q}⟩

/-- **The conjugate generation.** -/
def standardConj (q : ℚ) : Theory := ⟨0, {q}, {-4 * q, 2 * q}, 0, {-3 * q}, {6 * q}⟩

/-- **Quarks with neutral doublets**: `14` fermions. -/
def neutral (u : ℚ) : Theory := ⟨{0}, 0, 0, {u, -u}, {0}, 0⟩

/-- **One generation cancels every anomaly** and has `15` fermions. -/
theorem standard_anomalyFree (q : ℚ) : (standard q).AnomalyFree ∧ (standard q).fermions = 15 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> (simp [standard, cubes, fermions]; try ring)

/-- **The theory with neutral doublets cancels every anomaly** and has `14` fermions. -/
theorem neutral_anomalyFree (u : ℚ) : (neutral u).AnomalyFree ∧ (neutral u).fermions = 14 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> (simp [neutral, cubes, fermions]; try ring)

/-- **A chiral theory with a charged doublet and at most `15` fermions is one generation.** -/
theorem eq_standard_of_fermions_le (X : Theory) (h : X.AnomalyFree) (hq : ∀ y ∈ X.Q, -y ∉ X.Qc)
    (ht : ∀ y ∈ X.T, -y ∉ X.Tc) (hcol : card X.Q + card X.Qc + card X.T + card X.Tc ≠ 0)
    (hd : ∃ y, (y ∈ X.Q ∨ y ∈ X.Qc ∨ y ∈ X.D) ∧ y ≠ 0) (hN : X.fermions ≤ 15) :
    ∃ q : ℚ, q ≠ 0 ∧ (X = standard q ∨ X = standardConj q) := by
  obtain ⟨h3, hc, hw, hcub, hg, hwit⟩ := h
  have hN' : 6 * card X.Q + 6 * card X.Qc + 3 * card X.T + 3 * card X.Tc + 2 * card X.D + card X.S ≤ 15 := hN
  have hpos : card X.Q + card X.Qc + card X.D ≠ 0 := by
    obtain ⟨y, hy | hy | hy, -⟩ := hd
    · have := card_pos_iff_exists_mem.2 ⟨y, hy⟩; omega
    · have := card_pos_iff_exists_mem.2 ⟨y, hy⟩; omega
    · have := card_pos_iff_exists_mem.2 ⟨y, hy⟩; omega
  have hQ1 : card X.Q ≤ 1 := by omega
  have hQc1 : card X.Qc ≤ 1 := by omega
  have shapes : (card X.Q = 0 ∧ card X.Qc = 0 ∧ card X.T = 1 ∧ card X.Tc = 1) ∨
      (card X.Q = 1 ∧ card X.Qc = 0 ∧ card X.T = 0 ∧ card X.Tc = 2 ∧ card X.D = 1 ∧ card X.S ≤ 1) ∨
      (card X.Q = 0 ∧ card X.Qc = 1 ∧ card X.T = 2 ∧ card X.Tc = 0 ∧ card X.D = 1 ∧ card X.S ≤ 1) ∨
      (card X.Q = 1 ∧ card X.Qc = 1 ∧ card X.T = 0 ∧ card X.Tc = 0) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hQ1 with hQ | hQ <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hQc1 with hQc | hQc
    · exact Or.inl ⟨hQ, hQc, by omega, by omega⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hQ, hQc, by omega, by omega, by omega, by omega⟩))
    · exact Or.inr (Or.inl ⟨hQ, hQc, by omega, by omega, by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hQ, hQc, by omega, by omega⟩))
  rcases shapes with ⟨hQ, hQc, hT, hTc⟩ | ⟨hQ, hQc, hT, hTc, hD, hS⟩ | ⟨hQ, hQc, hT, hTc, hD, hS⟩ | ⟨hQ, hQc, hT, hTc⟩
  · -- one triplet and one antitriplet: they are conjugate
    have eQ := card_eq_zero.1 hQ
    have eQc := card_eq_zero.1 hQc
    obtain ⟨t, eT⟩ := card_eq_one.1 hT
    obtain ⟨s, eTc⟩ := card_eq_one.1 hTc
    simp only [eQ, eQc, eT, eTc, sum_zero, mul_zero, zero_add, sum_singleton] at hc
    refine absurd ?_ (ht t (by rw [eT]; exact mem_singleton_self t))
    rw [eTc]
    exact mem_singleton.2 (by linarith)
  · -- the shape of a generation
    obtain ⟨q, eQ⟩ := card_eq_one.1 hQ
    have eQc := card_eq_zero.1 hQc
    have eT := card_eq_zero.1 hT
    obtain ⟨u, d, eTc⟩ := card_eq_two.1 hTc
    obtain ⟨l, eD⟩ := card_eq_one.1 hD
    simp only [eQ, eQc, eT, eTc, eD, sum_zero, mul_zero, add_zero, sum_singleton, insert_eq_cons, sum_cons, cubes,
      map_cons, map_singleton, map_zero] at hc hw hcub hg
    have hq0 : q ≠ 0 := by
      intro h0
      obtain ⟨y, hy, hy0⟩ := hd
      have hl : l = 0 := by rw [h0] at hw; linarith
      rw [eQ, eQc, eD] at hy
      rcases hy with hy | hy | hy
      · exact hy0 ((mem_singleton.1 hy).trans h0)
      · simp at hy
      · exact hy0 ((mem_singleton.1 hy).trans hl)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hS with hS | hS
    · -- no singlet: the doublets are neutral
      have eS := card_eq_zero.1 hS
      simp only [eS, sum_zero, add_zero] at hg
      exact absurd (by linarith : q = 0) hq0
    · obtain ⟨e, eS⟩ := card_eq_one.1 hS
      simp only [eS, sum_singleton, map_singleton] at hcub hg
      have hG : HyperchargeFermat.GaugeAnomalyFree 3 q u d l e := by
        refine ⟨?_, ?_, ?_⟩
        · simp only [HyperchargeFermat.colourAnomaly]; linarith
        · simp only [HyperchargeFermat.weakAnomaly]; push_cast; linarith
        · simp only [HyperchargeFermat.cubicAnomaly]; push_cast; linarith
      refine ⟨q, hq0, Or.inl ?_⟩
      rcases HyperchargeFermat.standardModel hG hq0 with ⟨hu, hd', hl, he⟩ | ⟨hu, hd', hl, he⟩
      · exact ext_fields eQ eQc eT (by rw [eTc, hu, hd']; rfl) (by rw [eD, hl]; rfl) (by rw [eS, he]; rfl)
      · exact ext_fields eQ eQc eT (by rw [eTc, hu, hd']; exact pair_comm _ _) (by rw [eD, hl]; rfl)
          (by rw [eS, he]; rfl)
  · -- the conjugate shape
    have eQ := card_eq_zero.1 hQ
    obtain ⟨q, eQc⟩ := card_eq_one.1 hQc
    obtain ⟨u, d, eT⟩ := card_eq_two.1 hT
    have eTc := card_eq_zero.1 hTc
    obtain ⟨l, eD⟩ := card_eq_one.1 hD
    simp only [eQ, eQc, eT, eTc, eD, sum_zero, mul_zero, add_zero, zero_add, sum_singleton, insert_eq_cons, sum_cons,
      cubes, map_cons, map_singleton, map_zero] at hc hw hcub hg
    have hq0 : q ≠ 0 := by
      intro h0
      obtain ⟨y, hy, hy0⟩ := hd
      have hl : l = 0 := by rw [h0] at hw; linarith
      rw [eQ, eQc, eD] at hy
      rcases hy with hy | hy | hy
      · simp at hy
      · exact hy0 ((mem_singleton.1 hy).trans h0)
      · exact hy0 ((mem_singleton.1 hy).trans hl)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hS with hS | hS
    · have eS := card_eq_zero.1 hS
      simp only [eS, sum_zero, add_zero] at hg
      exact absurd (by linarith : q = 0) hq0
    · obtain ⟨e, eS⟩ := card_eq_one.1 hS
      simp only [eS, sum_singleton, map_singleton] at hcub hg
      have hG : HyperchargeFermat.GaugeAnomalyFree 3 q u d l e := by
        refine ⟨?_, ?_, ?_⟩
        · simp only [HyperchargeFermat.colourAnomaly]; linarith
        · simp only [HyperchargeFermat.weakAnomaly]; push_cast; linarith
        · simp only [HyperchargeFermat.cubicAnomaly]; push_cast; linarith
      refine ⟨q, hq0, Or.inr ?_⟩
      rcases HyperchargeFermat.standardModel hG hq0 with ⟨hu, hd', hl, he⟩ | ⟨hu, hd', hl, he⟩
      · exact ext_fields eQ eQc (by rw [eT, hu, hd']; rfl) eTc (by rw [eD, hl]; rfl) (by rw [eS, he]; rfl)
      · exact ext_fields eQ eQc (by rw [eT, hu, hd']; exact pair_comm _ _) eTc (by rw [eD, hl]; rfl)
          (by rw [eS, he]; rfl)
  · -- a quark doublet and a conjugate quark doublet: they are conjugate
    obtain ⟨q, eQ⟩ := card_eq_one.1 hQ
    obtain ⟨q', eQc⟩ := card_eq_one.1 hQc
    have eT := card_eq_zero.1 hT
    have eTc := card_eq_zero.1 hTc
    simp only [eQ, eQc, eT, eTc, sum_zero, add_zero, sum_singleton] at hc
    refine absurd ?_ (hq q (by rw [eQ]; exact mem_singleton_self q))
    rw [eQc]
    exact mem_singleton.2 (by linarith)

/-- **A chiral theory with a charged doublet has at least `15` fermions.** -/
theorem fifteen_le_fermions (X : Theory) (h : X.AnomalyFree) (hq : ∀ y ∈ X.Q, -y ∉ X.Qc)
    (ht : ∀ y ∈ X.T, -y ∉ X.Tc) (hcol : card X.Q + card X.Qc + card X.T + card X.Tc ≠ 0)
    (hd : ∃ y, (y ∈ X.Q ∨ y ∈ X.Qc ∨ y ∈ X.D) ∧ y ≠ 0) : 15 ≤ X.fermions := by
  by_contra hlt
  obtain ⟨q, -, hX | hX⟩ := eq_standard_of_fermions_le X h hq ht hcol hd (by omega)
  · rw [hX] at hlt; exact hlt (by simp [standard, fermions])
  · rw [hX] at hlt; exact hlt (by simp [standardConj, fermions])

/-! ### The global form `S(U(2) × U(3))` -/

/-- **The global form.** Normalise the charge `y = 6Y` so that the quark doublet of the Standard Model has `y = 1`. A
representation of `SU(3) × SU(2) × U(1)` is one of `S(U(2) × U(3)) = (SU(3) × SU(2) × U(1)) / ℤ₆` exactly when `y` is
an integer congruent to the triality mod `3` and to the isospin parity mod `2`: `y ≡ 1, 5, 4, 2, 3, 0 (mod 6)` on
`(3, 2)`, `(3̄, 2)`, `(3, 1)`, `(3̄, 1)`, `(1, 2)`, `(1, 1)`. -/
def GlobalForm (X : Theory) : Prop :=
  (∀ y ∈ X.Q, ∃ k : ℤ, y = 6 * k + 1) ∧ (∀ y ∈ X.Qc, ∃ k : ℤ, y = 6 * k + 5) ∧
    (∀ y ∈ X.T, ∃ k : ℤ, y = 6 * k + 4) ∧ (∀ y ∈ X.Tc, ∃ k : ℤ, y = 6 * k + 2) ∧
    (∀ y ∈ X.D, ∃ k : ℤ, y = 6 * k + 3) ∧ ∀ y ∈ X.S, ∃ k : ℤ, y = 6 * k

/-- Under the global form every doublet is charged: its charge is an odd integer. -/
theorem doublet_ne_zero {X : Theory} (hG : X.GlobalForm) {y : ℚ} (hy : y ∈ X.Q ∨ y ∈ X.Qc ∨ y ∈ X.D) :
    y ≠ 0 := by
  obtain ⟨hQ, hQc, -, -, hD, -⟩ := hG
  rcases hy with hy | hy | hy
  · obtain ⟨k, rfl⟩ := hQ y hy
    intro h
    have : (6 * k + 1 : ℤ) = 0 := by exact_mod_cast h
    omega
  · obtain ⟨k, rfl⟩ := hQc y hy
    intro h
    have : (6 * k + 5 : ℤ) = 0 := by exact_mod_cast h
    omega
  · obtain ⟨k, rfl⟩ := hD y hy
    intro h
    have : (6 * k + 3 : ℤ) = 0 := by exact_mod_cast h
    omega

/-- One generation with `y = 1` on the quark doublet has the global form. -/
theorem standard_globalForm : (standard 1).GlobalForm := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro y hy <;> simp [standard] at hy
  · exact ⟨0, by rw [hy]; norm_num⟩
  · rcases hy with rfl | rfl
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  · exact ⟨-1, by rw [hy]; norm_num⟩
  · exact ⟨1, by rw [hy]; norm_num⟩

/-- The theory with neutral doublets is not a theory of the global form. -/
theorem neutral_not_globalForm (u : ℚ) : ¬ (neutral u).GlobalForm := by
  rintro ⟨hQ, -⟩
  obtain ⟨k, hk⟩ := hQ 0 (by simp [neutral])
  have : (6 * k + 1 : ℤ) = 0 := by exact_mod_cast hk.symm
  omega

private lemma exists_charged_doublet {X : Theory} (hG : X.GlobalForm)
    (hiso : card X.Q + card X.Qc + card X.D ≠ 0) : ∃ y, (y ∈ X.Q ∨ y ∈ X.Qc ∨ y ∈ X.D) ∧ y ≠ 0 := by
  have hne : X.Q ≠ 0 ∨ X.Qc ≠ 0 ∨ X.D ≠ 0 := by
    by_contra hc
    simp only [not_or, not_not] at hc
    obtain ⟨h₁, h₂, h₃⟩ := hc
    simp [h₁, h₂, h₃] at hiso
  rcases hne with hne | hne | hne <;> obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne
  · exact ⟨y, Or.inl hy, doublet_ne_zero hG (Or.inl hy)⟩
  · exact ⟨y, Or.inr (Or.inl hy), doublet_ne_zero hG (Or.inr (Or.inl hy))⟩
  · exact ⟨y, Or.inr (Or.inr hy), doublet_ne_zero hG (Or.inr (Or.inr hy))⟩

/-- **With the global form no condition on the hypercharges is needed.** A chiral theory of `S(U(2) × U(3))` on which
colour and isospin both act, with at most `15` fermions, is one generation or its conjugate. -/
theorem eq_standard_of_globalForm (X : Theory) (h : X.AnomalyFree) (hq : ∀ y ∈ X.Q, -y ∉ X.Qc)
    (ht : ∀ y ∈ X.T, -y ∉ X.Tc) (hcol : card X.Q + card X.Qc + card X.T + card X.Tc ≠ 0)
    (hiso : card X.Q + card X.Qc + card X.D ≠ 0) (hG : X.GlobalForm) (hN : X.fermions ≤ 15) :
    ∃ q : ℚ, q ≠ 0 ∧ (X = standard q ∨ X = standardConj q) :=
  eq_standard_of_fermions_le X h hq ht hcol (exists_charged_doublet hG hiso) hN

/-- **A chiral theory of `S(U(2) × U(3))` on which colour and isospin both act has at least `15` fermions.** -/
theorem fifteen_le_fermions_of_globalForm (X : Theory) (h : X.AnomalyFree) (hq : ∀ y ∈ X.Q, -y ∉ X.Qc)
    (ht : ∀ y ∈ X.T, -y ∉ X.Tc) (hcol : card X.Q + card X.Qc + card X.T + card X.Tc ≠ 0)
    (hiso : card X.Q + card X.Qc + card X.D ≠ 0) (hG : X.GlobalForm) : 15 ≤ X.fermions :=
  fifteen_le_fermions X h hq ht hcol (exists_charged_doublet hG hiso)

end Theory

end MinimalGeneration
