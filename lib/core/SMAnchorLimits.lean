/-
# The Standard Model's gauge group: can it be proved that no rule fits?

Plain statement. This is a further part of the module `SMAnchor`, whose head lists the results. Suppose that nobody
finds a short rule that gives the measured numbers of the world. Can one prove that there is none? A rule is here a text
in a two-letter alphabet, in a language that can say every program. Equations in whole numbers can serve as such a
language, if the result of an equation is the value of its first unknown in the first solution that a fixed search
finds; this follows from a theorem of Davis, Putnam, Robinson and Matiyasevich that is not proved here. The measured
numbers with their errors are a test which says of every result whether it fits. The mathematics is known, from
Kolmogorov, Rice and Chaitin; here it is written out for data with errors. The second part of the module asks a narrower
question: which kinds of rule cannot fix the masses and mixings?

Results that the head of `SMAnchor` does not list:

* **For all data there is a rule** (`every_data_has_a_rule`, `few_data_have_short_rules`): a text can write down a
  result that fits. So "no rule fits" is false for every world, and one can only ask for a rule shorter than such a
  text. If every result fits at most `m` of the possible data, fewer than `m * 2 ^ (L + 1)` of these data have a rule of
  at most `L` letters.
* **What a proof can say** (`one_text_is_never_ruled_out`, `no_rule_cannot_be_proved`, `true_but_never_proved`,
  `each_length_has_a_method`): a method of proof that never errs proves "no rule of at most `L` letters fits" only up to
  a certain length, although beyond it this is true for all but finitely many data if every result fits only finitely
  many. The length belongs to the method: a stronger method can go further, and for each single length some method gets
  there. For data that have a rule no longer than this length the theorem says nothing. Whether the measured numbers of
  our world are of this kind is not known for a method such as Lean.
* **What a search can do** (`search_finds_a_rule`, `search_has_no_deadline`, `time_limit_settles_it`): if there is a
  rule of at most `L` letters, a patient search finds one, but no computable recipe tells for all data and all lengths
  how long that takes. With a limit on the running time of the rules the question can be settled in principle, by trying
  all texts.
* **What nothing mechanical can do** (`no_test_for_rules`, `no_method_finds_shortest_rules`): tell for every text
  whether it is a rule that fits, or find for every number a shortest text that gives it.
* **Lengths and errors** (`one_language_is_shortest`, `measured_values_meet_demands`): there is a language in which
  every text of another language gets longer by at most a fixed number of letters, and in which a whole number takes at
  most as many letters as it has binary digits and a fixed number more. Measured values with a fixed error meet the
  demands made here on the data.
* **Whole-number counts** (`counts_miss_the_masses`, `counts_that_fix_a_mass_jump`, `endless_counts_fix_without_jump`):
  for a fixed group and fixed kinds of matter, a count that is defined for all strengths and masses and does not jump
  under small changes is the same for all of them. If finitely many whole numbers fix a mass, one of them jumps right
  there. Endlessly many can fix it without a jump, as its digits do.
* **Leftover symmetry** (`leftover_symmetry_misses_masses`, `quarks_leave_one_phase`): different non-zero masses leave
  the same symmetry, whatever the masses are, and quarks leave one common phase, if one row of their mixing table has no
  zero.
* **The simplest energies** (`energy_treats_families_alike`, `lowest_point_rests`, `fourth_powers_no_mixing`,
  `energy_blind_to_mixing`, `fourth_powers_two_masses`, `fourth_powers_leave_three_open`,
  `determinants_let_any_masses_rest`, `few_masses_from_low_powers`, `any_masses_from_some_energy`): where an energy with
  at most fourth powers that treats three families alike rests, the quarks do not mix, unless the energy does not notice
  the mixing. Without the determinants of the tables it never fixes three different non-zero masses of one kind; with
  them it can rest at any such masses, but without mixing. For one table alone, low powers allow few different masses.
  An energy with twelfth powers can be lowest at any three masses, which are then put in by hand.
-/
import SMAnchor

namespace SMAnchor

/-! ### What a proof can say about rules

A language `read` says which whole number a text gives, if it gives one. A whole number can stand for a finite table of
fractions, so a single result can give all the numbers of a world at once. The data are numbered by `w`, and the test
`fits w d` says whether the result `d` fits the data number `w`, for example whether every entry of the table lies
within the error of the measured value. Where they are needed, two demands are made: that for every `w` some result
fits, and that every result fits only finitely many of the data. Measured whole numbers with a fixed error meet both
(`measured_values_meet_demands`).

A method of proof is a computable list. That `proved k = some (w, L)` means that the text number `k` of the method is a
proof of the sentence "no rule of at most `L` letters fits the data `w`", and `none` means that it is no such proof. For
instance `k` can run through all texts, while a checker such as Lean tells which of them are proofs of such a sentence.
The method never errs if all sentences on the list are true. It may be made for one world alone.

The length of a rule depends on the language, and so does the length that a method of proof reaches. In the language of
`one_language_is_shortest` both have a meaning up to a fixed number of letters. -/

section LimitsOfProof

open Nat.Partrec (Code)

/-- The language `read` can say every program: there is a mechanical translation of programs into texts, and the text
gives what the program gives when it is started on `0`, or nothing if the program never stops. -/
def SaysAllPrograms (read : List Bool →. ℕ) : Prop :=
  ∃ write : Code → List Bool, Computable write ∧ ∀ c, read (write c) = c.eval 0

/-- The text `t` gives a result that fits the data `w`. -/
def FitsData (read : List Bool →. ℕ) (fits : ℕ → ℕ → Bool) (w : ℕ) (t : List Bool) : Prop :=
  ∃ d ∈ read t, fits w d = true

/-- No text of at most `L` letters fits the data `w`. -/
def NoRuleUpTo (read : List Bool →. ℕ) (fits : ℕ → ℕ → Bool) (w L : ℕ) : Prop :=
  ∀ t : List Bool, t.length ≤ L → ¬ FitsData read fits w t

/-- **For all data there is a rule: a text that writes down a result that fits.** So "no rule fits" is false for every
world, and from the length of that text on "no rule of at most `L` letters fits" is false too. What can be asked is
whether there is a rule shorter than such a text. -/
theorem every_data_has_a_rule {read : List Bool →. ℕ} (hread : SaysAllPrograms read) {fits : ℕ → ℕ → Bool}
    {w d : ℕ} (hd : fits w d = true) :
    ∃ t, FitsData read fits w t ∧ ∀ L, t.length ≤ L → ¬ NoRuleUpTo read fits w L := by
  obtain ⟨write, -, hr⟩ := hread
  have h : FitsData read fits w (write (Code.const d)) := by
    refine ⟨d, ?_, hd⟩
    rw [hr, Code.eval_const]
    exact Part.mem_some d
  exact ⟨_, h, fun L hL hno => hno _ hL h⟩

/-- the data that some text of at most `L` letters fits lie in finitely many sets, one for every text -/
private theorem short_rule_data (read : List Bool →. ℕ) (fits : ℕ → ℕ → Bool) (L : ℕ) :
    ∃ T : Finset (List Bool), T.card < 2 ^ (L + 1) ∧
      {w | ¬ NoRuleUpTo read fits w L} ⊆ ⋃ t ∈ T, {w | FitsData read fits w t} := by
  obtain ⟨T, hT, hmem⟩ := exists_short_texts L
  refine ⟨T, hT, fun w hw => ?_⟩
  simp only [Set.mem_ofPred_eq, NoRuleUpTo] at hw
  push Not at hw
  obtain ⟨t, ht, hf⟩ := hw
  exact Set.mem_biUnion (hmem t ht) hf

private theorem fitsData_none {read : List Bool →. ℕ} {fits : ℕ → ℕ → Bool} {t : List Bool} (h : read t = Part.none) :
    {w | FitsData read fits w t} = ∅ := by
  ext w
  simp [FitsData, h]

private theorem fitsData_some {read : List Bool →. ℕ} {fits : ℕ → ℕ → Bool} {t : List Bool} {d : ℕ}
    (h : read t = Part.some d) : {w | FitsData read fits w t} = {w | fits w d = true} := by
  ext w
  simp [FitsData, h]

private theorem finitely_many_short {read : List Bool →. ℕ} {fits : ℕ → ℕ → Bool}
    (hfew : ∀ d, {w | fits w d = true}.Finite) (L : ℕ) : {w | ¬ NoRuleUpTo read fits w L}.Finite := by
  obtain ⟨T, -, hsub⟩ := short_rule_data read fits L
  refine (T.finite_toSet.biUnion fun t _ => ?_).subset hsub
  rcases Part.eq_none_or_eq_some (read t) with h | ⟨d, h⟩
  · rw [fitsData_none h]
    exact Set.finite_empty
  · rw [fitsData_some h]
    exact hfew d

/-- **If every result fits at most `m` of the possible data, fewer than `m * 2 ^ (L + 1)` of these data have a rule of
at most `L` letters.** The data are numbered by all whole numbers, so "no rule of at most `L` letters fits" is true for
all but finitely many of them. -/
theorem few_data_have_short_rules (read : List Bool →. ℕ) {fits : ℕ → ℕ → Bool} {m : ℕ} (hm : 0 < m)
    (hfew : ∀ d, {w | fits w d = true}.Finite ∧ {w | fits w d = true}.ncard ≤ m) (L : ℕ) :
    {w | ¬ NoRuleUpTo read fits w L}.Finite ∧ {w | ¬ NoRuleUpTo read fits w L}.ncard < m * 2 ^ (L + 1) := by
  refine ⟨finitely_many_short (fun d => (hfew d).1) L, ?_⟩
  obtain ⟨T, hT, hsub⟩ := short_rule_data read fits L
  have hone : ∀ t, {w | FitsData read fits w t}.Finite ∧ {w | FitsData read fits w t}.ncard ≤ m := by
    intro t
    rcases Part.eq_none_or_eq_some (read t) with h | ⟨d, h⟩
    · rw [fitsData_none h]
      simp
    · rw [fitsData_some h]
      exact hfew d
  calc {w | ¬ NoRuleUpTo read fits w L}.ncard
      ≤ (⋃ t ∈ T, {w | FitsData read fits w t}).ncard :=
        Set.ncard_le_ncard hsub (T.finite_toSet.biUnion fun t _ => (hone t).1)
    _ ≤ ∑ t ∈ T, {w | FitsData read fits w t}.ncard := T.set_ncard_biUnion_le _
    _ ≤ ∑ _t ∈ T, m := Finset.sum_le_sum fun t _ => (hone t).2
    _ = T.card * m := by simp
    _ < m * 2 ^ (L + 1) := by
        rw [Nat.mul_comm]
        exact Nat.mul_lt_mul_of_pos_left hT hm

/-- the search of the text `write c` for a sentence about itself: `n.unpair.1` is the number of the sentence and
`n.unpair.2` a result that fits its data -/
private def selfSearch (write : Code → List Bool) (fits : ℕ → ℕ → Bool) (refuted : ℕ → Option (ℕ × List Bool))
    (c : Code) (n : ℕ) : Option ℕ :=
  (refuted n.unpair.1).bind fun x =>
    cond (decide (x.2 = write c) && fits x.1 n.unpair.2) (some n.unpair.2) none

private theorem selfSearch_computable {write : Code → List Bool} (hw : Computable write) {fits : ℕ → ℕ → Bool}
    (hfits : Computable₂ fits) {refuted : ℕ → Option (ℕ × List Bool)} (hrefuted : Computable refuted) :
    Computable₂ (selfSearch write fits refuted) := by
  unfold selfSearch
  have h0 : Computable fun a : (Code × ℕ) × (ℕ × List Bool) => a.1.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.fst))
  refine Computable.option_bind (hrefuted.comp (Computable.fst.comp (Computable.unpair.comp Computable.snd))) ?_
  refine Computable.cond ?_ (Computable.option_some.comp h0) (Computable.const none)
  refine Primrec.and.to_comp.comp ?_ (hfits.comp (Computable.fst.comp Computable.snd) h0)
  exact Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.snd)
    (hw.comp (Computable.fst.comp Computable.fst))

private theorem selfSearch_spec {write : Code → List Bool} {fits : ℕ → ℕ → Bool}
    {refuted : ℕ → Option (ℕ × List Bool)} {c : Code} {n d : ℕ} : d ∈ selfSearch write fits refuted c n ↔
      ∃ w, refuted n.unpair.1 = some (w, write c) ∧ fits w d = true ∧ n.unpair.2 = d := by
  unfold selfSearch
  rcases refuted n.unpair.1 with _ | ⟨w, t⟩
  · simp
  · by_cases h1 : t = write c <;> cases h2 : fits w n.unpair.2 <;> simp [h1, h2]
    · rintro h rfl
      simp [h2] at h
    · rintro rfl
      exact h2

/-- **For every method of proof that never errs there is a text that gives no result at all, while the method does not
rule it out for any data.** Here the method is a computable list of sentences "the text `t` does not fit the data `w`",
and it is supposed that for every `w` some result fits. The text goes through this list in search of a sentence about
itself. If it found one, it would give a result that fits `w`, and the sentence would be false. So it searches for ever
and fits nothing, but the method cannot show that for a single `w`. This is a simple case of Woodin's universal
algorithm. -/
theorem one_text_is_never_ruled_out {read : List Bool →. ℕ} (hread : SaysAllPrograms read) {fits : ℕ → ℕ → Bool}
    (hfits : Computable₂ fits) (hopen : ∀ w, ∃ d, fits w d = true) {refuted : ℕ → Option (ℕ × List Bool)}
    (hrefuted : Computable refuted) (sound : ∀ k w t, refuted k = some (w, t) → ¬ FitsData read fits w t) :
    ∃ t, read t = Part.none ∧ ∀ k w, refuted k ≠ some (w, t) := by
  obtain ⟨write, hw, hr⟩ := hread
  have hF : Partrec₂ fun (c : Code) (_ : ℕ) => Nat.rfindOpt (selfSearch write fits refuted c) :=
    ((Partrec.rfindOpt (selfSearch_computable hw hfits hrefuted)).comp Computable.fst).to₂
  obtain ⟨c, hc⟩ := Code.fixed_point₂ hF
  have hempty : read (write c) = Part.none := by
    refine Part.eq_none_iff.2 fun d hd => ?_
    have hd' : d ∈ Nat.rfindOpt (selfSearch write fits refuted c) := by
      rwa [hr, hc] at hd
    obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hd'
    obtain ⟨w, hp, hf, -⟩ := selfSearch_spec.1 hn
    exact sound _ _ _ hp ⟨d, hd, hf⟩
  refine ⟨write c, hempty, fun k w hk => ?_⟩
  obtain ⟨d, hd⟩ := hopen w
  have hdom : (Nat.rfindOpt (selfSearch write fits refuted c)).Dom :=
    Nat.rfindOpt_dom.2 ⟨Nat.pair k d, d, selfSearch_spec.2 ⟨w, by simpa using hk, hd, by simp⟩⟩
  have h : read (write c) = Nat.rfindOpt (selfSearch write fits refuted c) := by
    rw [hr, hc]
  rw [← h, hempty] at hdom
  exact hdom

/-- what a proved sentence "no rule of at most `L` letters fits `w`" says about the single texts -/
private def singleTexts (proved : ℕ → Option (ℕ × ℕ)) (n : ℕ) : Option (ℕ × List Bool) :=
  (proved n.unpair.1).bind fun x => (Encodable.decode (α := List Bool) n.unpair.2).bind fun t =>
    cond (decide (t.length ≤ x.2)) (some (x.1, t)) none

private theorem singleTexts_computable {proved : ℕ → Option (ℕ × ℕ)} (hproved : Computable proved) :
    Computable (singleTexts proved) := by
  unfold singleTexts
  refine Computable.option_bind (hproved.comp (Computable.fst.comp Computable.unpair)) ?_
  refine Computable.option_bind (Computable.decode.comp (Computable.snd.comp (Computable.unpair.comp
    Computable.fst))) ?_
  exact Computable.cond (Primrec.nat_le.decide.to_comp.comp (Computable.list_length.comp Computable.snd)
    (Computable.snd.comp (Computable.snd.comp Computable.fst))) (Computable.option_some.comp
      ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair Computable.snd)) (Computable.const none)

private theorem singleTexts_spec {proved : ℕ → Option (ℕ × ℕ)} {n w : ℕ} {t : List Bool} :
    singleTexts proved n = some (w, t) ↔ ∃ L, proved n.unpair.1 = some (w, L) ∧
      Encodable.decode (α := List Bool) n.unpair.2 = some t ∧ t.length ≤ L := by
  simp only [singleTexts, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨w', L⟩, hp, t', ht', h⟩
    by_cases h1 : t'.length ≤ L
    · simp only [h1, decide_true, Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨L, hp, ht', h1⟩
    · simp [h1] at h
  · rintro ⟨L, hp, ht, h1⟩
    exact ⟨(w, L), hp, t, ht, by simp [h1]⟩

/-- **A method of proof that never errs proves "no rule of at most `L` letters fits the data" only up to a certain
length `B`, the same for all data.** It is supposed that for every `w` some result fits. This is Chaitin's theorem, for
data with errors; the text of `one_text_is_never_ruled_out` has `B` letters. The length belongs to the method. A
stronger method can go further, and for each single length some method gets there (`each_length_has_a_method`).
The theorem says something about given data only if every rule for them has more than `B` letters. Otherwise the
sentence is false for all `L` above `B`, and no proof of it is missing. -/
theorem no_rule_cannot_be_proved {read : List Bool →. ℕ} (hread : SaysAllPrograms read) {fits : ℕ → ℕ → Bool}
    (hfits : Computable₂ fits) (hopen : ∀ w, ∃ d, fits w d = true) {proved : ℕ → Option (ℕ × ℕ)}
    (hproved : Computable proved) (sound : ∀ k w L, proved k = some (w, L) → NoRuleUpTo read fits w L) :
    ∃ B, ∀ k w L, proved k = some (w, L) → L ≤ B := by
  obtain ⟨t, -, ht⟩ := one_text_is_never_ruled_out hread hfits hopen (singleTexts_computable hproved) (by
    intro k w t h
    obtain ⟨L, hp, -, hl⟩ := singleTexts_spec.1 h
    exact sound _ w L hp t hl)
  refine ⟨t.length, fun k w L hk => ?_⟩
  by_contra! hlt
  exact ht (Nat.pair k (Encodable.encode t)) w (singleTexts_spec.2 ⟨L, by simpa using hk, by simp, hlt.le⟩)

/-- **If every result fits only finitely many of the data, there is for every method of proof that never errs a length
beyond which "no rule of at most `L` letters fits the data" is true for all but finitely many data, while the method
proves it for none.** It is supposed that for every `w` some result fits. -/
theorem true_but_never_proved {read : List Bool →. ℕ} (hread : SaysAllPrograms read) {fits : ℕ → ℕ → Bool}
    (hfits : Computable₂ fits) (hopen : ∀ w, ∃ d, fits w d = true)
    (hfew : ∀ d, {w | fits w d = true}.Finite) {proved : ℕ → Option (ℕ × ℕ)}
    (hproved : Computable proved) (sound : ∀ k w L, proved k = some (w, L) → NoRuleUpTo read fits w L) :
    ∃ B, ∀ L, B < L → {w | ¬ NoRuleUpTo read fits w L}.Finite ∧ ∀ k w, proved k ≠ some (w, L) := by
  obtain ⟨B, hB⟩ := no_rule_cannot_be_proved hread hfits hopen hproved sound
  exact ⟨B, fun L hL => ⟨finitely_many_short hfew L, fun k w h => absurd (hB k w L h) (by omega)⟩⟩

/-- **If every result fits only finitely many of the data, there is for each single length `L` a method that never errs
and proves every true sentence "no rule of at most `L` letters fits the data".** Only finitely many data have so short a
rule, and the method carries a list of them. The proof does not tell which list is the right one. -/
theorem each_length_has_a_method (read : List Bool →. ℕ) {fits : ℕ → ℕ → Bool}
    (hfew : ∀ d, {w | fits w d = true}.Finite) (L : ℕ) :
    ∃ proved : ℕ → Option (ℕ × ℕ), Computable proved ∧
      (∀ k w L', proved k = some (w, L') → NoRuleUpTo read fits w L') ∧
        ∀ w, NoRuleUpTo read fits w L → ∃ k, proved k = some (w, L) := by
  have hfin := finitely_many_short (read := read) hfew L
  let l : List ℕ := hfin.toFinset.toList
  have hl : ∀ w, l.idxOf w < l.length ↔ ¬ NoRuleUpTo read fits w L := by
    intro w
    rw [List.idxOf_lt_length_iff]
    simp [l]
  refine ⟨fun k => cond (decide (l.idxOf k < l.length)) none (some (k, L)), ?_, fun k w L' h => ?_, fun w hw => ⟨w, ?_⟩⟩
  · refine Computable.cond ?_ (Computable.const none) (Computable.option_some.comp
      (Computable.id.pair (Computable.const L)))
    exact (Primrec.nat_lt.decide.comp (Primrec.list_idxOf.comp Primrec.id (Primrec.const l))
      (Primrec.const l.length)).to_comp
  · by_cases h1 : l.idxOf k < l.length
    · simp [h1] at h
    · simp only [h1, decide_false, Bool.cond_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact not_not.1 fun h2 => h1 ((hl k).2 h2)
  · have h1 : ¬ l.idxOf w < l.length := fun h1 => (hl w).1 h1 hw
    simp [h1]

/-- **No mechanical test tells for every text whether it is a rule that fits the data.** This is Rice's theorem. -/
theorem no_test_for_rules {read : List Bool →. ℕ} (hread : SaysAllPrograms read) {fits : ℕ → ℕ → Bool} {w d : ℕ}
    (hd : fits w d = true) : ¬ ComputablePred fun t : List Bool => FitsData read fits w t := by
  intro h
  obtain ⟨write, hw, hr⟩ := hread
  have h1 : ComputablePred fun c : Code => c ∈ {c : Code | FitsData read fits w (write c)} := by
    obtain ⟨hdec, hcomp⟩ := h
    exact ⟨fun c => hdec (write c), hcomp.comp hw⟩
  have h2 := (ComputablePred.rice₂ {c : Code | FitsData read fits w (write c)} (by
    intro cf cg he
    simp only [Set.mem_ofPred_eq, FitsData, hr, he])).1 h1
  rcases h2 with h2 | h2
  · have : Code.const d ∈ {c : Code | FitsData read fits w (write c)} := by
      refine ⟨d, ?_, hd⟩
      rw [hr, Code.eval_const]
      exact Part.mem_some d
    rw [h2] at this
    exact this
  · obtain ⟨c, hc⟩ := Code.exists_code.1 Nat.Partrec.none
    have : c ∈ {c : Code | FitsData read fits w (write c)} := h2 ▸ Set.mem_univ c
    obtain ⟨x, hx, -⟩ := this
    rw [hr, hc] at hx
    exact Part.notMem_none x hx

/-- **No mechanical method finds for every number a shortest text that gives it.** -/
theorem no_method_finds_shortest_rules {read : List Bool →. ℕ} (hread : SaysAllPrograms read) :
    ¬ ∃ find : ℕ → List Bool, Computable find ∧
      ∀ d, d ∈ read (find d) ∧ ∀ t, d ∈ read t → (find d).length ≤ t.length := by
  rintro ⟨find, hfind, h⟩
  have hfits : Computable₂ fun w d : ℕ => decide (w = d) := Primrec.eq.decide.to_comp
  have hproved : Computable fun k : ℕ =>
      (Nat.casesOn (find k).length none fun L => some (k, L) : Option (ℕ × ℕ)) :=
    Computable.nat_casesOn (Computable.list_length.comp hfind) (Computable.const none)
      (Computable.option_some.comp (Computable.fst.pair Computable.snd)).to₂
  obtain ⟨B, hB⟩ := no_rule_cannot_be_proved hread hfits (fun w => ⟨w, by simp⟩) hproved (by
    intro k w L hk t ht ⟨d, hd, he⟩
    rcases hl : (find k).length with _ | n
    · simp [hl] at hk
    · simp only [hl, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      obtain rfl : k = d := by simpa using he
      have := (h k).2 t hd
      omega)
  obtain ⟨T, -, hT⟩ := exists_short_texts (B + 1)
  have hinj : Function.Injective find := by
    intro d d' he
    exact Part.mem_unique (h d).1 (he ▸ (h d').1)
  refine Set.infinite_of_injective_forall_mem hinj (s := (T : Set (List Bool))) (fun d => hT _ ?_) T.finite_toSet
  rcases hl : (find d).length with _ | n
  · omega
  · have := hB d d n (by simp [hl])
    omega

/-- the steps of a computable language -/
private theorem exists_steps {read : List Bool →. ℕ} (hread : Partrec read) :
    ∃ steps : ℕ → List Bool → Option ℕ, Computable₂ steps ∧ (∀ t d, d ∈ read t ↔ ∃ k, steps k t = some d) ∧
      ∀ j k t d, j ≤ k → steps j t = some d → steps k t = some d := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 hread
  refine ⟨fun k t => Code.evaln k c (Encodable.encode t), ?_, fun t d => ?_, fun j k t d hjk h => ?_⟩
  · exact Code.primrec_evaln.to_comp.comp ((Computable.fst.pair (Computable.const c)).pair
      (Computable.encode.comp Computable.snd))
  · have h1 : d ∈ c.eval (Encodable.encode t) ↔ d ∈ read t := by
      rw [hc]
      simp
    rw [← h1, Code.evaln_complete]
    rfl
  · exact Code.evaln_mono hjk h

/-- try the text number `n` for `k` steps -/
private def tryText (steps : ℕ → List Bool → Option ℕ) (fits : ℕ → ℕ → Bool) (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    Option (List Bool) :=
  (Encodable.decode (α := List Bool) x.2.2).bind fun t =>
    (steps x.2.1 t).bind fun d => cond (decide (t.length ≤ x.1.2) && fits x.1.1 d) (some t) none

private theorem tryText_computable {steps : ℕ → List Bool → Option ℕ} (hsteps : Computable₂ steps)
    {fits : ℕ → ℕ → Bool} (hfits : Computable₂ fits) : Computable (tryText steps fits) := by
  unfold tryText
  refine Computable.option_bind (Computable.decode.comp (Computable.snd.comp Computable.snd)) ?_
  refine Computable.option_bind (hsteps.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
    Computable.snd) ?_
  refine Computable.cond ?_ (Computable.option_some.comp (Computable.snd.comp Computable.fst)) (Computable.const none)
  have h1 : Computable fun a : (((ℕ × ℕ) × (ℕ × ℕ)) × List Bool) × ℕ => a.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  exact Primrec.and.to_comp.comp (Primrec.nat_le.decide.to_comp.comp (Computable.list_length.comp
    (Computable.snd.comp Computable.fst)) (Computable.snd.comp h1)) (hfits.comp (Computable.fst.comp h1) Computable.snd)

private theorem tryText_spec {steps : ℕ → List Bool → Option ℕ} {fits : ℕ → ℕ → Bool} {w L k n : ℕ} {t : List Bool} :
    t ∈ tryText steps fits ((w, L), (k, n)) ↔ Encodable.decode (α := List Bool) n = some t ∧ t.length ≤ L ∧
      ∃ d, steps k t = some d ∧ fits w d = true := by
  simp only [tryText, Option.mem_def, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨t', ht', d, hd, h⟩
    cases h1 : decide (t'.length ≤ L) && fits w d
    · simp [h1] at h
    · simp only [h1, Bool.cond_true, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact ⟨ht', h1.1, d, hd, h1.2⟩
  · rintro ⟨ht', h1, d, hd, h2⟩
    exact ⟨t, ht', d, hd, by simp [h1, h2]⟩

/-- **If a rule of at most `L` letters fits the data, a patient search finds one; if none fits, the search never ends.**
The search runs all texts side by side, each of them for more and more steps. -/
theorem search_finds_a_rule {read : List Bool →. ℕ} (hread : Partrec read) {fits : ℕ → ℕ → Bool}
    (hfits : Computable₂ fits) : ∃ search : ℕ × ℕ →. List Bool, Partrec search ∧ ∀ w L,
      ((search (w, L)).Dom ↔ ¬ NoRuleUpTo read fits w L) ∧
        ∀ t ∈ search (w, L), t.length ≤ L ∧ FitsData read fits w t := by
  obtain ⟨steps, hsteps, hread', -⟩ := exists_steps hread
  have hf : Computable₂ fun (x : ℕ × ℕ) (n : ℕ) => tryText steps fits (x, n.unpair) :=
    (tryText_computable hsteps hfits).comp (Computable.fst.pair (Computable.unpair.comp Computable.snd))
  refine ⟨fun x => Nat.rfindOpt fun n => tryText steps fits (x, n.unpair), Partrec.rfindOpt hf,
    fun w L => ⟨?_, fun t ht => ?_⟩⟩
  · rw [Nat.rfindOpt_dom]
    unfold NoRuleUpTo FitsData
    push Not
    constructor
    · rintro ⟨n, t, h⟩
      obtain ⟨-, h1, d, hd, h2⟩ := tryText_spec.1 h
      exact ⟨t, h1, d, (hread' t d).2 ⟨_, hd⟩, h2⟩
    · rintro ⟨t, h1, d, hd, h2⟩
      obtain ⟨k, hk⟩ := (hread' t d).1 hd
      refine ⟨Nat.pair k (Encodable.encode t), t, ?_⟩
      rw [Nat.unpair_pair]
      exact tryText_spec.2 ⟨Encodable.encodek t, h1, d, hk, h2⟩
  · obtain ⟨n, hn⟩ := Nat.rfindOpt_spec ht
    obtain ⟨-, h1, d, hd, h2⟩ := tryText_spec.1 hn
    exact ⟨h1, d, (hread' t d).2 ⟨_, hd⟩, h2⟩

/-- a number above the numbers of all texts of at most `L` letters -/
private def textBound (L : ℕ) : ℕ := Nat.rec 1 (fun _ b => Nat.pair 1 b + 2) L

private theorem textBound_computable : Computable textBound := by
  have h : Computable₂ fun (_ : ℕ) (p : ℕ × ℕ) => Nat.pair 1 p.2 + 2 :=
    (Primrec.succ.comp (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 1)
      (Primrec.snd.comp Primrec.snd)))).to_comp
  exact Computable.nat_rec (f := fun L : ℕ => L) Computable.id (Computable.const 1) h

private theorem encode_lt_textBound (t : List Bool) : ∀ L, t.length ≤ L → Encodable.encode t < textBound L := by
  induction t with
  | nil =>
    intro L _
    rw [Encodable.encode_list_nil]
    cases L <;> simp [textBound]
  | cons a l ih =>
    intro L hL
    rcases L with _ | L
    · simp at hL
    · have h1 := ih L (by simpa using hL)
      rw [Encodable.encode_list_cons]
      change _ < Nat.pair 1 (textBound L) + 2
      have h2 : Nat.pair (Encodable.encode a) (Encodable.encode l) ≤ Nat.pair 1 (textBound L) := by
        refine (Nat.pair_lt_pair_right _ h1).le.trans ?_
        cases a
        · exact (Nat.pair_lt_pair_left _ (by decide)).le
        · exact le_of_eq (by simp)
      omega

private theorem search_below (q : ℕ → Bool) (N : ℕ) :
    (Nat.rec false (fun n b => b || q n) N : Bool) = true ↔ ∃ n < N, q n = true := by
  induction N with
  | zero => simp
  | succ N ih =>
    change ((Nat.rec false (fun n b => b || q n) N : Bool) || q N) = true ↔ _
    rw [Bool.or_eq_true, ih]
    constructor
    · rintro (⟨n, hn, h⟩ | h)
      · exact ⟨n, by omega, h⟩
      · exact ⟨N, by omega, h⟩
    · rintro ⟨n, hn, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
      · exact Or.inl ⟨n, hn, h⟩
      · exact Or.inr h

/-- a yes/no test for "some text of at most `L` letters gives within `k` steps a world that fits" -/
private theorem exists_timed_test {steps : ℕ → List Bool → Option ℕ} (hsteps : Computable₂ steps)
    {fits : ℕ → ℕ → Bool} (hfits : Computable₂ fits) : ∃ r : (ℕ × ℕ) × ℕ → Bool, Computable r ∧ ∀ w L k,
      r ((w, L), k) = true ↔ ∃ t : List Bool, t.length ≤ L ∧ ∃ d, steps k t = some d ∧ fits w d = true := by
  refine ⟨fun x => Nat.rec false (fun n b => b || (tryText steps fits (x.1, (x.2, n))).isSome) (textBound x.1.2),
    ?_, fun w L k => ?_⟩
  · have h1 : Computable fun a : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) => tryText steps fits (a.1.1, (a.1.2, a.2.1)) :=
      (tryText_computable hsteps hfits).comp ((Computable.fst.comp Computable.fst).pair
        ((Computable.snd.comp Computable.fst).pair (Computable.fst.comp Computable.snd)))
    have h2 : Computable₂ fun (x : (ℕ × ℕ) × ℕ) (p : ℕ × Bool) =>
        (p.2 || (tryText steps fits (x.1, (x.2, p.1))).isSome) :=
      Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd) (Primrec.option_isSome.to_comp.comp h1)
    exact Computable.nat_rec (textBound_computable.comp (Computable.snd.comp Computable.fst))
      (Computable.const false) h2
  · rw [search_below]
    constructor
    · rintro ⟨n, -, h⟩
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨-, h1, h2⟩ := tryText_spec.1 ht
      exact ⟨t, h1, h2⟩
    · rintro ⟨t, h1, h2⟩
      exact ⟨Encodable.encode t, encode_lt_textBound t L h1,
        Option.isSome_iff_exists.2 ⟨t, tryText_spec.2 ⟨Encodable.encodek t, h1, h2⟩⟩⟩

/-- **With a limit on the running time it can be settled in principle whether a rule of at most `L` letters fits.** One
tries all texts. For every language that a machine can read one can count steps, so that every result is reached after
some number of them, and it is decidable whether a text of at most `L` letters gives within `k` steps a result that fits
the data. -/
theorem time_limit_settles_it {read : List Bool →. ℕ} (hread : Partrec read) {fits : ℕ → ℕ → Bool}
    (hfits : Computable₂ fits) : ∃ steps : ℕ → List Bool → Option ℕ, Computable₂ steps ∧
      (∀ t d, d ∈ read t ↔ ∃ k, steps k t = some d) ∧ (∀ j k t d, j ≤ k → steps j t = some d → steps k t = some d) ∧
        ComputablePred fun x : (ℕ × ℕ) × ℕ =>
          ∃ t : List Bool, t.length ≤ x.1.2 ∧ ∃ d, steps x.2 t = some d ∧ fits x.1.1 d = true := by
  obtain ⟨steps, hsteps, h1, h2⟩ := exists_steps hread
  obtain ⟨r, hr, h3⟩ := exists_timed_test hsteps hfits
  refine ⟨steps, hsteps, h1, h2, ComputablePred.computable_iff.2 ⟨r, hr, ?_⟩⟩
  funext ⟨⟨w, L⟩, k⟩
  exact propext (h3 w L k).symm

/-- **If every result fits only finitely many of the data, no computable recipe tells for all data and all lengths how
long a search for a rule has to go on.** There is no computable function of the data and of the length `L` that gives a
number of steps within which a rule of at most `L` letters shows up whenever there is one. Otherwise a search up to this
number of steps would be a method of proof without a bound. It is supposed that for every `w` some result fits. For
given data and a given length there is such a number, but nothing here tells how to find it. -/
theorem search_has_no_deadline {read : List Bool →. ℕ} (hread : SaysAllPrograms read) {fits : ℕ → ℕ → Bool}
    (hfits : Computable₂ fits) (hopen : ∀ w, ∃ d, fits w d = true)
    (hfew : ∀ d, {w | fits w d = true}.Finite) {steps : ℕ → List Bool → Option ℕ}
    (hsteps : Computable₂ steps) (hread' : ∀ t d, d ∈ read t ↔ ∃ k, steps k t = some d) :
    ¬ ∃ deadline : ℕ × ℕ → ℕ, Computable deadline ∧ ∀ w L, ¬ NoRuleUpTo read fits w L →
      ∃ t : List Bool, t.length ≤ L ∧ ∃ d, steps (deadline (w, L)) t = some d ∧ fits w d = true := by
  rintro ⟨deadline, hd, h⟩
  obtain ⟨r, hr, h3⟩ := exists_timed_test hsteps hfits
  have hproved : Computable fun k : ℕ =>
      cond (r (k.unpair, deadline k.unpair)) (none : Option (ℕ × ℕ)) (some k.unpair) :=
    Computable.cond (hr.comp (Computable.unpair.pair (hd.comp Computable.unpair))) (Computable.const none)
      (Computable.option_some.comp Computable.unpair)
  obtain ⟨B, hB⟩ := no_rule_cannot_be_proved hread hfits hopen hproved (by
    intro k w L hk
    by_contra hno
    have h1 := (h3 w L (deadline (w, L))).2 (h w L hno)
    cases h2 : r (k.unpair, deadline k.unpair)
    · simp only [h2, Bool.cond_false, Option.some.injEq] at hk
      rw [hk] at h2
      simp [h1] at h2
    · simp [h2] at hk)
  obtain ⟨w, hw⟩ := (finitely_many_short (read := read) hfew (B + 1)).infinite_compl.nonempty
  have hw' : NoRuleUpTo read fits w (B + 1) := by simpa using hw
  have h4 : r ((w, B + 1), deadline (w, B + 1)) = false := by
    rw [Bool.eq_false_iff, Ne, h3]
    rintro ⟨t, h1, d, h2, h5⟩
    exact hw' t h1 ⟨d, (hread' t d).2 ⟨_, h2⟩, h5⟩
  have := hB (Nat.pair w (B + 1)) w (B + 1) (by simp [h4])
  omega

/-- the text with `k` ones, a zero and then `u` -/
private def ones (k : ℕ) (u : List Bool) : List Bool := Nat.rec (false :: u) (fun _ l => true :: l) k

private theorem ones_length (k : ℕ) (u : List Bool) : (ones k u).length = u.length + (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (ones k u).length + 1 = _
    rw [ih]
    omega

private theorem ones_takeWhile (k : ℕ) (u : List Bool) : ((ones k u).takeWhile id).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((true :: ones k u).takeWhile id).length = k + 1
    simpa using ih

private theorem ones_drop (k : ℕ) (u : List Bool) : (ones k u).drop (k + 1) = u := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- the economical language: `k` ones, a zero and `u` say what the program number `k` gives for the text `u` -/
private def shortRead (t : List Bool) : Part ℕ :=
  (Denumerable.ofNat Code (t.takeWhile id).length).eval (Encodable.encode (t.drop ((t.takeWhile id).length + 1)))

private theorem shortRead_ones (k : ℕ) (u : List Bool) :
    shortRead (ones k u) = (Denumerable.ofNat Code k).eval (Encodable.encode u) := by
  unfold shortRead
  rw [ones_takeWhile, ones_drop]

private theorem shortRead_partrec : Partrec shortRead := by
  have h : Primrec fun t : List Bool => (t.takeWhile id).length :=
    Primrec.list_length.comp (Primrec.list_takeWhile Primrec.id)
  exact Code.eval_part.comp ((Computable.ofNat Code).comp h.to_comp)
    (Computable.encode.comp (Primrec.list_drop.comp (Primrec.succ.comp h) Primrec.id).to_comp)

private theorem shortRead_says_all : SaysAllPrograms shortRead := by
  refine ⟨fun c => ones (Encodable.encode c) [], ?_, fun c => ?_⟩
  · exact Computable.nat_rec Computable.encode (Computable.const [false])
      (Computable.list_cons.comp (Computable.const true) (Computable.snd.comp Computable.snd)).to₂
  · rw [shortRead_ones, Denumerable.ofNat_encode]
    rfl

private theorem shortRead_shortest {other : List Bool →. ℕ} (hother : Partrec other) :
    ∃ c, ∀ t, ∃ t', t'.length ≤ t.length + c ∧ shortRead t' = other t := by
  obtain ⟨p, hp⟩ := Code.exists_code.1 hother
  refine ⟨Encodable.encode p + 1, fun t => ⟨ones (Encodable.encode p) t, (ones_length _ _).le, ?_⟩⟩
  rw [shortRead_ones, Denumerable.ofNat_encode, hp]
  ext d
  simp

private theorem bits_value (d : ℕ) : d.bits.foldr Nat.bit 0 = d := by
  induction d using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih => rw [Nat.bits_append_bit n b h, List.foldr_cons, ih]

private theorem value_computable : Computable fun u : List Bool => u.foldr Nat.bit 0 := by
  have h : Primrec₂ fun (_ : List Bool) (p : Bool × ℕ) => Nat.bit p.1 p.2 := by
    have h1 : Primrec fun a : List Bool × (Bool × ℕ) => cond a.2.1 (2 * a.2.2 + 1) (2 * a.2.2) :=
      Primrec.cond (Primrec.fst.comp Primrec.snd) (Primrec.nat_double_succ.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.nat_double.comp (Primrec.snd.comp Primrec.snd))
    refine h1.of_eq fun a => ?_
    obtain ⟨-, b, n⟩ := a
    cases b <;> rfl
  exact (Primrec.list_foldr Primrec.id (Primrec.const 0) h).to_comp

/-- **There is a language in which every text of another language gets longer by at most a fixed number of letters.**
The number depends on the other language and not on the text. All languages that a machine can read are compared. This
is the invariance theorem of Kolmogorov complexity. In this language a whole number takes at most as many letters as it
has binary digits and a fixed number more. -/
theorem one_language_is_shortest : ∃ read : List Bool →. ℕ, Partrec read ∧ SaysAllPrograms read ∧
    (∀ other : List Bool →. ℕ, Partrec other → ∃ c, ∀ t, ∃ t', t'.length ≤ t.length + c ∧ read t' = other t) ∧
      ∃ c, ∀ d, ∃ t, t.length ≤ Nat.size d + c ∧ read t = Part.some d := by
  refine ⟨shortRead, shortRead_partrec, shortRead_says_all, fun _ h => shortRead_shortest h, ?_⟩
  obtain ⟨c, hc⟩ := shortRead_shortest value_computable.partrec
  refine ⟨c, fun d => ?_⟩
  obtain ⟨t, hl, he⟩ := hc d.bits
  refine ⟨t, ?_, ?_⟩
  · rwa [Nat.size_eq_bits_len] at hl
  · rw [he]
    change Part.some (d.bits.foldr Nat.bit 0) = Part.some d
    rw [bits_value]

/-- The value `d` lies at most `e` away from the measured value `w`. -/
def WithinError (e w d : ℕ) : Bool := decide (d ≤ w + e) && decide (w ≤ d + e)

/-- **Measured whole numbers with a fixed error meet the demands made here on the data.** Every measured value has a
value that fits it, and every value fits at most `2 * e + 1` measured values. -/
theorem measured_values_meet_demands (e : ℕ) : Computable₂ (WithinError e) ∧ (∀ w, ∃ d, WithinError e w d = true) ∧
    ∀ d, {w | WithinError e w d = true}.Finite ∧ {w | WithinError e w d = true}.ncard ≤ 2 * e + 1 := by
  refine ⟨?_, fun w => ⟨w, by simp [WithinError]⟩, fun d => ?_⟩
  · have h1 : Primrec fun a : ℕ × ℕ => a.1 + e := Primrec.nat_add.comp Primrec.fst (Primrec.const e)
    have h2 : Primrec fun a : ℕ × ℕ => a.2 + e := Primrec.nat_add.comp Primrec.snd (Primrec.const e)
    exact (Primrec.and.comp (Primrec.nat_le.decide.comp Primrec.snd h1)
      (Primrec.nat_le.decide.comp Primrec.fst h2)).to_comp
  · have hsub : {w | WithinError e w d = true} ⊆ (Finset.Icc (d - e) (d + e) : Set ℕ) := by
      intro w hw
      simp only [Set.mem_ofPred_eq, WithinError, Bool.and_eq_true, decide_eq_true_eq] at hw
      simp only [Finset.coe_Icc, Set.mem_Icc]
      omega
    refine ⟨(Finset.finite_toSet _).subset hsub, (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
    rw [Set.ncard_coe_finset, Nat.card_Icc]
    omega

end LimitsOfProof

/-! ### Which kinds of rule cannot fix the masses and mixings

The group of the forces and the kinds of matter are fixed here. The strengths of the forces and the tables of the masses
and mixings are open. Three kinds of rule are looked at: whole-number counts, the symmetry that the masses leave, and
energies of the quarks' tables with few powers that treat all families alike. The first kind cannot fix a mass, the
second cannot tell different masses from others, and the third cannot give the masses together with the mixing. Other
kinds of rule, such as an equation between the masses or a rule that treats the families differently, are not touched.
-/

section MassRules

open Matrix Filter Topology

/-- The strengths of the three forces, which are positive, and the four tables of masses and mixings of `N` families:
for the up-type quarks, the down-type quarks, the electrons and the neutrinos. The tables can be any complex tables. -/
def MassWorlds (N : ℕ) : Set ((Fin 3 → ℝ) × (Fin 4 → Matrix (Fin N) (Fin N) ℂ)) :=
  {x | ∀ i, 0 < x.1 i}

private theorem massWorlds_convex (N : ℕ) : Convex ℝ (MassWorlds N) := by
  intro x hx y hy s t hs ht hst i
  change 0 < s * x.1 i + t * y.1 i
  rcases hs.eq_or_lt with h | h
  · have ht1 : t = 1 := by linarith
    rw [← h, ht1]
    simpa using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hx i)) (mul_nonneg ht (hy i).le)

/-- **A whole-number count that is defined for all strengths and masses and does not jump under small changes is the
same for all of them.** The group of the forces and the kinds of matter are fixed here. So a rule made of such counts
allows all of these worlds or none. The values need not be whole numbers; any set of separate things will do. A count
that is not defined for all tables is not meant here. An example is the sign of the difference between matter and
antimatter in the quarks' mixing: it is not defined where this difference vanishes, and it is not the same for all other
tables. -/
theorem counts_miss_the_masses {N : ℕ} {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
    {count : (Fin 3 → ℝ) × (Fin 4 → Matrix (Fin N) (Fin N) ℂ) → D} (hcount : ContinuousOn count (MassWorlds N))
    {x y : (Fin 3 → ℝ) × (Fin 4 → Matrix (Fin N) (Fin N) ℂ)} (hx : x ∈ MassWorlds N) (hy : y ∈ MassWorlds N) :
    count x = count y :=
  (massWorlds_convex N).isPreconnected.constant hcount hx hy

/-- **If finitely many whole numbers fix a mass, one of them jumps right there.** Let all worlds with the same counts as
the world `x` have the same mass as `x`, and let there be other masses as near to `x` as one likes. Then one of the
counts takes other values as near to `x` as one likes. The mass stands for any property of a world. So a rule of this
kind puts our world on an edge, where a count jumps. -/
theorem counts_that_fix_a_mass_jump {X D Y : Type*} [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D]
    {n : ℕ} {count : Fin n → X → D} {mass : X → Y} {x : X}
    (hfix : ∀ y, (∀ i, count i y = count i x) → mass y = mass x) (hchange : ∃ᶠ y in 𝓝 x, mass y ≠ mass x) :
    ∃ i, ¬ ContinuousAt (count i) x := by
  by_contra h
  push Not at h
  have h1 : ∀ᶠ y in 𝓝 x, ∀ i, count i y = count i x :=
    eventually_all.2 fun i => (h i).eventually ((isOpen_discrete {count i x}).mem_nhds rfl)
  exact hchange (h1.mono fun y hy => not_not.2 (hfix y hy))

/-- **Endlessly many whole numbers can fix a number without jumping there.** The whole parts of `0 * x, 1 * x, 2 * x, …`
belong to one number only, and at an irrational number none of them jumps. They are one more way to write the number
down. -/
theorem endless_counts_fix_without_jump {x : ℝ} (hx : Irrational x) :
    (∀ y : ℝ, (∀ k : ℕ, ⌊(k : ℝ) * y⌋ = ⌊(k : ℝ) * x⌋) → y = x) ∧
      ∀ k : ℕ, ContinuousAt (fun y : ℝ => ⌊(k : ℝ) * y⌋) x := by
  constructor
  · intro y hy
    by_contra hne
    have hpos : 0 < |y - x| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / |y - x|)
    have hk1 : 1 < (k : ℝ) * |y - x| := by
      rw [div_lt_iff₀ hpos] at hk
      exact hk
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (hy k)
    rw [← mul_sub, abs_mul, Nat.abs_cast] at h1
    linarith
  · intro k
    rcases Nat.eq_zero_or_pos k with h0 | hk
    · subst h0
      simpa using continuousAt_const
    · have hirr : Irrational ((k : ℝ) * x) := hx.natCast_mul hk.ne'
      have h1 : (⌊(k : ℝ) * x⌋ : ℝ) < (k : ℝ) * x :=
        lt_of_le_of_ne (Int.floor_le _) fun h => hirr ⟨(⌊(k : ℝ) * x⌋ : ℚ), by push_cast; exact h⟩
      have h2 : (k : ℝ) * x < ⌊(k : ℝ) * x⌋ + 1 := Int.lt_floor_add_one _
      have hc : ContinuousAt (fun y : ℝ => (k : ℝ) * y) x := (continuous_const.mul continuous_id).continuousAt
      refine ContinuousAt.congr (f := fun _ => ⌊(k : ℝ) * x⌋) continuousAt_const ?_
      filter_upwards [hc.eventually (lt_mem_nhds h1), hc.eventually (gt_mem_nhds h2)] with y hy1 hy2
      exact (Int.floor_eq_iff.2 ⟨hy1.le, hy2⟩).symm

private theorem leftover_iff {N : ℕ} {a : Fin N → ℝ} (ha : ∀ i, 0 < a i) (ha' : Function.Injective a)
    {U V : Matrix (Fin N) (Fin N) ℂ} (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1) :
    U * diagonal (fun i => (a i : ℂ)) = diagonal (fun i => (a i : ℂ)) * V ↔ U = V ∧ ∀ i j, i ≠ j → U i j = 0 := by
  constructor
  · intro h
    have hA : (diagonal (fun i => (a i : ℂ)))ᴴ = diagonal (fun i => (a i : ℂ)) := by
      rw [diagonal_conjTranspose]
      congr 1
      ext i
      simp
    have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
    have h2 : U * (diagonal (fun i => (a i : ℂ)) * diagonal (fun i => (a i : ℂ))) =
        diagonal (fun i => (a i : ℂ)) * diagonal (fun i => (a i : ℂ)) * U := by
      have h3 : U * diagonal (fun i => (a i : ℂ)) * (U * diagonal (fun i => (a i : ℂ)))ᴴ =
          diagonal (fun i => (a i : ℂ)) * diagonal (fun i => (a i : ℂ)) := by
        rw [h, conjTranspose_mul, hA, Matrix.mul_assoc, ← Matrix.mul_assoc V, hV, Matrix.one_mul]
      rw [conjTranspose_mul, hA] at h3
      calc U * (diagonal (fun i => (a i : ℂ)) * diagonal (fun i => (a i : ℂ)))
          = U * diagonal (fun i => (a i : ℂ)) * (diagonal (fun i => (a i : ℂ)) * Uᴴ) * U := by
            simp only [Matrix.mul_assoc, hU', Matrix.mul_one]
        _ = _ := by rw [h3]
    have hoff : ∀ i j, i ≠ j → U i j = 0 := by
      intro i j hij
      have h4 := congrFun (congrFun h2 i) j
      rw [diagonal_mul_diagonal, mul_diagonal, diagonal_mul] at h4
      have h5 : ((a j : ℂ) * a j - a i * a i) * U i j = 0 := by linear_combination h4
      rcases mul_eq_zero.1 h5 with h6 | h6
      · exfalso
        have h7 : a j * a j - a i * a i = 0 := by exact_mod_cast h6
        have h8 : (a j - a i) * (a j + a i) = 0 := by linear_combination h7
        rcases mul_eq_zero.1 h8 with h9 | h9
        · exact hij (ha' (by linarith))
        · linarith [ha i, ha j]
      · exact h6
    refine ⟨?_, hoff⟩
    ext i j
    have h4 := congrFun (congrFun h i) j
    rw [mul_diagonal, diagonal_mul] at h4
    have hai : (a i : ℂ) ≠ 0 := by exact_mod_cast (ha i).ne'
    by_cases hij : i = j
    · subst hij
      exact mul_left_cancel₀ hai (by linear_combination h4)
    · rw [hoff i j hij, zero_mul] at h4
      rw [hoff i j hij]
      rcases mul_eq_zero.1 h4.symm with h5 | h5
      · exact absurd h5 hai
      · exact h5.symm
  · rintro ⟨rfl, h⟩
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases hij : i = j
    · subst hij
      ring
    · rw [h i j hij]
      ring

/-- **The symmetry that different non-zero masses leave does not depend on the masses.** The unitary tables `U` and `V`
mix the left-handed and the right-handed particles of one kind. They leave the table with the masses `a` as it is
exactly if they leave the table with the masses `b` as it is. So the leftover symmetry cannot tell three different
masses from three others. A mass of zero leaves a larger symmetry. By mixing the families every table of masses can be
made diagonal (textbook, not formalised). -/
theorem leftover_symmetry_misses_masses {N : ℕ} {a b : Fin N → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (ha' : Function.Injective a) (hb' : Function.Injective b) {U V : Matrix (Fin N) (Fin N) ℂ} (hU : U * Uᴴ = 1)
    (hV : V * Vᴴ = 1) : U * diagonal (fun i => (a i : ℂ)) = diagonal (fun i => (a i : ℂ)) * V ↔
      U * diagonal (fun i => (b i : ℂ)) = diagonal (fun i => (b i : ℂ)) * V :=
  (leftover_iff ha ha' hU hV).trans (leftover_iff hb hb' hU hV).symm

/-- **Quarks with different non-zero masses leave one common phase as their symmetry, whatever the masses and the mixing
are, if one row of the mixing table has no zero.** `U` mixes the left-handed pairs, `V` and `W` mix the right-handed
quarks of the two kinds, and `K` is the mixing table. In nature none of its entries is zero. -/
theorem quarks_leave_one_phase {N : ℕ} {a b : Fin N → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (ha' : Function.Injective a) (hb' : Function.Injective b) {K : Matrix (Fin N) (Fin N) ℂ} (hK : K * Kᴴ = 1)
    {i₀ : Fin N} (hrow : ∀ j, K i₀ j ≠ 0) {U V W : Matrix (Fin N) (Fin N) ℂ} (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1)
    (hW : W * Wᴴ = 1) :
    (U * diagonal (fun i => (a i : ℂ)) = diagonal (fun i => (a i : ℂ)) * V ∧
      U * (K * diagonal (fun i => (b i : ℂ))) = K * diagonal (fun i => (b i : ℂ)) * W) ↔
      ∃ u : ℂ, U = u • (1 : Matrix (Fin N) (Fin N) ℂ) ∧ V = u • (1 : Matrix (Fin N) (Fin N) ℂ) ∧
        W = u • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hK' : Kᴴ * K = 1 := mul_eq_one_comm.1 hK
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨hUV, hoff⟩ := (leftover_iff ha ha' hU hV).1 h1
    have hT : (Kᴴ * U * K) * (Kᴴ * U * K)ᴴ = 1 := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose]
      calc Kᴴ * U * K * (Kᴴ * (Uᴴ * K)) = Kᴴ * U * (K * Kᴴ) * Uᴴ * K := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hK, Matrix.mul_one, Matrix.mul_assoc Kᴴ, hU, Matrix.mul_one, hK']
    have h3 : (Kᴴ * U * K) * diagonal (fun i => (b i : ℂ)) = diagonal (fun i => (b i : ℂ)) * W := by
      calc (Kᴴ * U * K) * diagonal (fun i => (b i : ℂ)) = Kᴴ * (U * (K * diagonal (fun i => (b i : ℂ)))) := by
            simp only [Matrix.mul_assoc]
        _ = Kᴴ * K * (diagonal (fun i => (b i : ℂ)) * W) := by rw [h2]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hK', Matrix.one_mul]
    obtain ⟨hTW, hTo⟩ := (leftover_iff hb hb' hT hW).1 h3
    have hUK : U * K = K * W := by
      rw [← hTW]
      calc U * K = K * Kᴴ * (U * K) := by rw [hK, Matrix.one_mul]
        _ = _ := by simp only [Matrix.mul_assoc]
    have hUd : ∀ j, (U * K) i₀ j = U i₀ i₀ * K i₀ j := by
      intro j
      rw [mul_apply]
      exact Finset.sum_eq_single i₀ (fun k _ hk => by rw [hoff i₀ k hk.symm, zero_mul]) (by simp)
    have hWo : ∀ i j, i ≠ j → W i j = 0 := fun i j hij => by rw [← hTW]; exact hTo i j hij
    have hWd : ∀ j, (K * W) i₀ j = K i₀ j * W j j := by
      intro j
      rw [mul_apply]
      exact Finset.sum_eq_single j (fun k _ hk => by rw [hWo k j hk, mul_zero]) (by simp)
    have hWj : ∀ j, W j j = U i₀ i₀ := by
      intro j
      have h5 := congrFun (congrFun hUK i₀) j
      rw [hUd, hWd] at h5
      exact mul_left_cancel₀ (hrow j) (by linear_combination -h5)
    have hW1 : W = U i₀ i₀ • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [hWj]
      · simp [hWo i j hij, one_apply_ne hij]
    have hU1 : U = U i₀ i₀ • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      calc U = U * K * Kᴴ := by rw [Matrix.mul_assoc, hK, Matrix.mul_one]
        _ = K * W * Kᴴ := by rw [hUK]
        _ = K * (U i₀ i₀ • (1 : Matrix (Fin N) (Fin N) ℂ)) * Kᴴ := by rw [← hW1]
        _ = _ := by rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hK]
    exact ⟨U i₀ i₀, hU1, hUV ▸ hU1, hW1⟩
  · rintro ⟨u, rfl, rfl, rfl⟩
    simp

/-- The energy with at most fourth powers of the table `A` of the up-type quarks and the table `B` of the down-type
quarks, made of traces that stay the same when the families are mixed. The numbers `c`, `d`, `d'` and `e` are free. That
for three families only the determinants of `familyEnergyDet` are missing is textbook and not formalised. -/
noncomputable def familyEnergy {N : ℕ} (c d : Fin 2 → ℝ) (d' : ℝ) (e : Fin 3 → ℝ)
    (A B : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  c 0 * (A * Aᴴ).trace.re + c 1 * (B * Bᴴ).trace.re + d 0 * (A * Aᴴ).trace.re ^ 2 + d 1 * (B * Bᴴ).trace.re ^ 2 +
    d' * ((A * Aᴴ).trace.re * (B * Bᴴ).trace.re) + e 0 * (A * Aᴴ * (A * Aᴴ)).trace.re +
    e 1 * (B * Bᴴ * (B * Bᴴ)).trace.re + e 2 * (A * Aᴴ * (B * Bᴴ)).trace.re

/-- The energy `E` rests at the tables `A` and `B`: to first order it does not change, however the tables are changed.
That is so at its lowest places, its highest ones and its saddle points. -/
def RestsAt {N : ℕ} (E : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ → ℝ)
    (A B : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ X Y : Matrix (Fin N) (Fin N) ℂ, HasDerivAt (fun t : ℝ => E (A + (t : ℂ) • X) (B + (t : ℂ) • Y)) 0 0

private theorem quartic_deriv (k₀ k₁ k₂ k₃ k₄ : ℝ) :
    HasDerivAt (fun t : ℝ => k₀ + t * k₁ + t ^ 2 * k₂ + t ^ 3 * k₃ + t ^ 4 * k₄) k₁ 0 := by
  have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const k₁).const_add k₀
  have h2 := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const k₂)
  have h3 := ((hasDerivAt_pow 3 (0 : ℝ)).mul_const k₃)
  have h4 := ((hasDerivAt_pow 4 (0 : ℝ)).mul_const k₄)
  refine HasDerivAt.congr_deriv (show HasDerivAt (fun t : ℝ => k₀ + t * k₁ + t ^ 2 * k₂ + t ^ 3 * k₃ + t ^ 4 * k₄) _ 0
    from ((h1.add h2).add h3).add h4) ?_
  norm_num

/-- the square of a table moved by `t X` -/
private theorem moved_square {N : ℕ} (A X : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    (A + (t : ℂ) • X) * (A + (t : ℂ) • X)ᴴ =
      A * Aᴴ + (t : ℂ) • (X * Aᴴ + A * Xᴴ) + ((t : ℂ) ^ 2) • (X * Xᴴ) := by
  rw [conjTranspose_add, conjTranspose_smul]
  have h : star (t : ℂ) = (t : ℂ) := by simp
  rw [h, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, smul_add, smul_smul, pow_two]
  abel

private theorem re_trace_conjTranspose {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : (Mᴴ).trace.re = M.trace.re := by
  rw [trace_conjTranspose]
  simp

private theorem square_trace {N : ℕ} (A X : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    ((A + (t : ℂ) • X) * (A + (t : ℂ) • X)ᴴ).trace.re =
      (A * Aᴴ).trace.re + t * (2 * (X * Aᴴ).trace.re) + t ^ 2 * (X * Xᴴ).trace.re + t ^ 3 * 0 + t ^ 4 * 0 := by
  have h : (A * Xᴴ).trace.re = (X * Aᴴ).trace.re := by
    rw [← re_trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have h2 : ((t : ℂ) ^ 2) = ((t ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [moved_square, trace_add, trace_add, trace_smul, trace_smul, trace_add, h2]
  simp only [smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, h]
  ring

private theorem fourth_trace {N : ℕ} (A X : Matrix (Fin N) (Fin N) ℂ) : ∃ k₂ k₃ k₄ : ℝ, ∀ t : ℝ,
    ((A + (t : ℂ) • X) * (A + (t : ℂ) • X)ᴴ * ((A + (t : ℂ) • X) * (A + (t : ℂ) • X)ᴴ)).trace.re =
      (A * Aᴴ * (A * Aᴴ)).trace.re + t * (4 * (X * (Aᴴ * (A * Aᴴ))).trace.re) + t ^ 2 * k₂ + t ^ 3 * k₃ +
        t ^ 4 * k₄ := by
  have hPh : (A * Aᴴ)ᴴ = A * Aᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have h1 : (A * Aᴴ * (X * Aᴴ + A * Xᴴ)).trace.re = 2 * (X * (Aᴴ * (A * Aᴴ))).trace.re := by
    have h2 : (A * Aᴴ * (A * Xᴴ)).trace.re = (X * (Aᴴ * (A * Aᴴ))).trace.re := by
      rw [← re_trace_conjTranspose, conjTranspose_mul, hPh, conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.mul_assoc X]
    have h3 : (A * Aᴴ * (X * Aᴴ)).trace = (X * (Aᴴ * (A * Aᴴ))).trace := by
      rw [trace_mul_comm, Matrix.mul_assoc X]
    rw [Matrix.mul_add, trace_add, Complex.add_re, h2, h3]
    ring
  generalize hk : (X * (Aᴴ * (A * Aᴴ))).trace.re = k at h1 ⊢
  simp only [moved_square]
  generalize A * Aᴴ = P at h1 ⊢
  generalize X * Aᴴ + A * Xᴴ = S at h1 ⊢
  generalize X * Xᴴ = R
  refine ⟨(P * R).trace.re + (R * P).trace.re + (S * S).trace.re, (S * R).trace.re + (R * S).trace.re,
    (R * R).trace.re, fun t => ?_⟩
  have h2 : ((t : ℂ) ^ 2) = ((t ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have h5 : (S * P).trace.re = (P * S).trace.re := by rw [trace_mul_comm]
  rw [h2]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul, h5]
  linear_combination (2 * t) * h1

private theorem zero_of_trace {N : ℕ} {G : Matrix (Fin N) (Fin N) ℂ} (h : (G * Gᴴ).trace.re = 0) : G = 0 := by
  have h1 : (G * Gᴴ).trace.re = ∑ i, ∑ j, Complex.normSq (G i j) := by
    simp only [trace, diag_apply, mul_apply, conjTranspose_apply, Complex.re_sum, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re]
  rw [h1] at h
  ext i j
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (G i j)).1 h i (Finset.mem_univ i)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg (G i j)).1 h2 j (Finset.mem_univ j)
  simpa using Complex.normSq_eq_zero.1 h3

/-- the pull of the energy on the first table -/
private noncomputable def pull {N : ℕ} (c d : Fin 2 → ℝ) (d' : ℝ) (e : Fin 3 → ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((c 0 + 2 * d 0 * (A * Aᴴ).trace.re + d' * (B * Bᴴ).trace.re : ℝ) : ℂ) • Aᴴ +
    ((2 * e 0 : ℝ) : ℂ) • (Aᴴ * (A * Aᴴ)) + ((e 2 : ℝ) : ℂ) • (Aᴴ * (B * Bᴴ))

private theorem self_adjoint_square {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : (A * Aᴴ)ᴴ = A * Aᴴ := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]

/-- the energy along a line of tables, with its derivative -/
private theorem line_deriv {N : ℕ} (c d : Fin 2 → ℝ) (d' : ℝ) (e : Fin 3 → ℝ)
    (A B X Y : Matrix (Fin N) (Fin N) ℂ) :
    HasDerivAt (fun t : ℝ => familyEnergy c d d' e (A + (t : ℂ) • X) (B + (t : ℂ) • Y))
      (2 * (X * pull c d d' e A B).trace.re +
        2 * (Y * pull ![c 1, c 0] ![d 1, d 0] d' ![e 1, e 0, e 2] B A).trace.re) 0 := by
  obtain ⟨a₂, a₃, a₄, h1⟩ := fourth_trace A X
  obtain ⟨b₂, b₃, b₄, h2⟩ := fourth_trace B Y
  have h3 : ∃ k₂ k₃ k₄ : ℝ, ∀ t : ℝ,
      ((A + (t : ℂ) • X) * (A + (t : ℂ) • X)ᴴ * ((B + (t : ℂ) • Y) * (B + (t : ℂ) • Y)ᴴ)).trace.re =
        (A * Aᴴ * (B * Bᴴ)).trace.re + t * (2 * (X * (Aᴴ * (B * Bᴴ))).trace.re +
          2 * (Y * (Bᴴ * (A * Aᴴ))).trace.re) + t ^ 2 * k₂ + t ^ 3 * k₃ + t ^ 4 * k₄ := by
    have h4 : ((X * Aᴴ + A * Xᴴ) * (B * Bᴴ)).trace.re = 2 * (X * (Aᴴ * (B * Bᴴ))).trace.re := by
      have h5 := re_trace_conjTranspose (X * Aᴴ * (B * Bᴴ))
      rw [conjTranspose_mul, self_adjoint_square, conjTranspose_mul, conjTranspose_conjTranspose, trace_mul_comm] at h5
      rw [Matrix.add_mul, trace_add, Complex.add_re, h5, Matrix.mul_assoc X]
      ring
    have h5 : (A * Aᴴ * (Y * Bᴴ + B * Yᴴ)).trace.re = 2 * (Y * (Bᴴ * (A * Aᴴ))).trace.re := by
      have h6 := re_trace_conjTranspose (Y * Bᴴ * (A * Aᴴ))
      rw [conjTranspose_mul, self_adjoint_square, conjTranspose_mul, conjTranspose_conjTranspose] at h6
      rw [Matrix.mul_add, trace_add, Complex.add_re, h6, trace_mul_comm (A * Aᴴ), Matrix.mul_assoc Y]
      ring
    simp only [moved_square]
    rw [← h4, ← h5]
    generalize A * Aᴴ = P
    generalize X * Aᴴ + A * Xᴴ = S
    generalize X * Xᴴ = R
    generalize B * Bᴴ = P'
    generalize Y * Bᴴ + B * Yᴴ = S'
    generalize Y * Yᴴ = R'
    refine ⟨(P * R').trace.re + (S * S').trace.re + (R * P').trace.re, (S * R').trace.re + (R * S').trace.re,
      (R * R').trace.re, fun t => ?_⟩
    have h2 : ((t : ℂ) ^ 2) = ((t ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h2]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul]
    ring
  obtain ⟨m₂, m₃, m₄, h3⟩ := h3
  have ha := quartic_deriv (A * Aᴴ).trace.re (2 * (X * Aᴴ).trace.re) (X * Xᴴ).trace.re 0 0
  have hb := quartic_deriv (B * Bᴴ).trace.re (2 * (Y * Bᴴ).trace.re) (Y * Yᴴ).trace.re 0 0
  have hf := quartic_deriv (A * Aᴴ * (A * Aᴴ)).trace.re (4 * (X * (Aᴴ * (A * Aᴴ))).trace.re) a₂ a₃ a₄
  have hg := quartic_deriv (B * Bᴴ * (B * Bᴴ)).trace.re (4 * (Y * (Bᴴ * (B * Bᴴ))).trace.re) b₂ b₃ b₄
  have hm := quartic_deriv (A * Aᴴ * (B * Bᴴ)).trace.re (2 * (X * (Aᴴ * (B * Bᴴ))).trace.re +
    2 * (Y * (Bᴴ * (A * Aᴴ))).trace.re) m₂ m₃ m₄
  have hE := (((((((ha.const_mul (c 0)).add (hb.const_mul (c 1))).add ((ha.pow 2).const_mul (d 0))).add
    ((hb.pow 2).const_mul (d 1))).add ((ha.mul hb).const_mul d')).add (hf.const_mul (e 0))).add
    (hg.const_mul (e 1))).add (hm.const_mul (e 2))
  have hE' := hE.congr_of_eventuallyEq
    (f₁ := fun t : ℝ => familyEnergy c d d' e (A + (t : ℂ) • X) (B + (t : ℂ) • Y))
    (Eventually.of_forall fun t => by
      simp only [familyEnergy, square_trace, h1, h2, h3]
      rfl)
  refine hE'.congr_deriv ?_
  simp only [pull, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul, Complex.add_re,
    Complex.re_ofReal_mul, cons_val_zero, cons_val]
  norm_num
  ring

private theorem pull_deriv {N : ℕ} (c d : Fin 2 → ℝ) (d' : ℝ) (e : Fin 3 → ℝ) (A B X : Matrix (Fin N) (Fin N) ℂ) :
    HasDerivAt (fun t : ℝ => familyEnergy c d d' e (A + (t : ℂ) • X) B) (2 * (X * pull c d d' e A B).trace.re) 0 := by
  simpa using line_deriv c d d' e A B X 0

private theorem no_pull {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (h : ∀ X, (X * H).trace.re = 0) : H = 0 := by
  have h1 : Hᴴ = 0 := zero_of_trace (by rw [conjTranspose_conjTranspose]; exact h Hᴴ)
  rw [← conjTranspose_conjTranspose H, h1, conjTranspose_zero]

private theorem mul_pull {N : ℕ} (c d : Fin 2 → ℝ) (d' : ℝ) (e : Fin 3 → ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    A * pull c d d' e A B = ((c 0 + 2 * d 0 * (A * Aᴴ).trace.re + d' * (B * Bᴴ).trace.re : ℝ) : ℂ) • (A * Aᴴ) +
      ((2 * e 0 : ℝ) : ℂ) • (A * Aᴴ * (A * Aᴴ)) + ((e 2 : ℝ) : ℂ) • (A * Aᴴ * (B * Bᴴ)) := by
  simp only [pull, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]

private theorem mul_pull_adjoint {N : ℕ} (c d : Fin 2 → ℝ) (d' : ℝ) (e : Fin 3 → ℝ)
    (A B : Matrix (Fin N) (Fin N) ℂ) : (A * pull c d d' e A B)ᴴ =
      ((c 0 + 2 * d 0 * (A * Aᴴ).trace.re + d' * (B * Bᴴ).trace.re : ℝ) : ℂ) • (A * Aᴴ) +
      ((2 * e 0 : ℝ) : ℂ) • (A * Aᴴ * (A * Aᴴ)) + ((e 2 : ℝ) : ℂ) • (B * Bᴴ * (A * Aᴴ)) := by
  have hs : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by simp
  rw [mul_pull, conjTranspose_add, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_smul, hs,
    hs, hs, conjTranspose_mul (A * Aᴴ) (A * Aᴴ), conjTranspose_mul (A * Aᴴ) (B * Bᴴ), self_adjoint_square,
    self_adjoint_square]

private theorem rest_pull {N : ℕ} {c d : Fin 2 → ℝ} {d' : ℝ} {e : Fin 3 → ℝ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (h : RestsAt (familyEnergy c d d' e) A B) : pull c d d' e A B = 0 := by
  refine no_pull fun X => ?_
  have h0 := h X 0
  simp only [smul_zero, add_zero] at h0
  have h1 := h0.unique (pull_deriv c d d' e A B X)
  linarith

/-- exchanging the two tables -/
private theorem familyEnergy_swap {N : ℕ} (c d : Fin 2 → ℝ) (d' : ℝ) (e : Fin 3 → ℝ)
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    familyEnergy ![c 1, c 0] ![d 1, d 0] d' ![e 1, e 0, e 2] B A = familyEnergy c d d' e A B := by
  have h : (B * Bᴴ * (A * Aᴴ)).trace = (A * Aᴴ * (B * Bᴴ)).trace := trace_mul_comm _ _
  simp only [familyEnergy, h, cons_val_zero, cons_val_one, cons_val]
  ring

private theorem restsAt_swap {N : ℕ} {c d : Fin 2 → ℝ} {d' : ℝ} {e : Fin 3 → ℝ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (h : RestsAt (familyEnergy c d d' e) A B) :
    RestsAt (familyEnergy ![c 1, c 0] ![d 1, d 0] d' ![e 1, e 0, e 2]) B A := by
  intro X Y
  simpa only [familyEnergy_swap] using h Y X

/-- the values that a square of a mass can take -/
private theorem two_values {N : ℕ} {c d : Fin 2 → ℝ} {d' : ℝ} {e : Fin 3 → ℝ} (he0 : e 0 ≠ 0)
    (he : e 2 = 0 ∨ e 2 ^ 2 ≠ 4 * (e 0 * e 1)) {A B : Matrix (Fin N) (Fin N) ℂ}
    (h : RestsAt (familyEnergy c d d' e) A B) :
    ∃ p q : ℝ, ∀ (x : ℝ) (v : Fin N → ℂ), v ≠ 0 → (A * Aᴴ) *ᵥ v = (x : ℂ) • v → x = 0 ∨ x = p ∨ x = q := by
  have h1 := mul_pull_adjoint c d d' e A B
  rw [rest_pull h, Matrix.mul_zero, conjTranspose_zero] at h1
  have h1 := h1.symm
  have h2 := mul_pull ![c 1, c 0] ![d 1, d 0] d' ![e 1, e 0, e 2] B A
  rw [rest_pull (restsAt_swap h), Matrix.mul_zero] at h2
  have h2 := h2.symm
  simp only [cons_val_zero, cons_val] at h2
  generalize c 0 + 2 * d 0 * (A * Aᴴ).trace.re + d' * (B * Bᴴ).trace.re = α at h1
  generalize c 1 + 2 * d 1 * (B * Bᴴ).trace.re + d' * (A * Aᴴ).trace.re = β at h2
  generalize A * Aᴴ = P at h1 h2 ⊢
  generalize B * Bᴴ = Q at h1 h2
  refine ⟨-α / (2 * e 0), (2 * e 1 * α - β * e 2) / (e 2 ^ 2 - 4 * (e 0 * e 1)), fun x v hv hx => ?_⟩
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  refine Or.inr ?_
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have hi' : v i ≠ 0 := hi
  have h3 : ((α + 2 * e 0 * x : ℝ) : ℂ) • v + ((e 2 : ℝ) : ℂ) • Q *ᵥ v = 0 := by
    have h4 := congrArg (fun M => M *ᵥ v) h1
    simp only [add_mulVec, smul_mulVec, ← mulVec_mulVec, hx, mulVec_smul, zero_mulVec] at h4
    have h5 : (x : ℂ) • (((α + 2 * e 0 * x : ℝ) : ℂ) • v + ((e 2 : ℝ) : ℂ) • Q *ᵥ v) = 0 := by
      rw [← h4]
      push_cast
      module
    exact (smul_eq_zero.1 h5).resolve_left hxc
  have h6 : ((β : ℝ) : ℂ) • Q *ᵥ v + ((2 * e 1 : ℝ) : ℂ) • Q *ᵥ (Q *ᵥ v) + ((e 2 * x : ℝ) : ℂ) • Q *ᵥ v = 0 := by
    have h4 := congrArg (fun M => M *ᵥ v) h2
    simp only [add_mulVec, smul_mulVec, ← mulVec_mulVec, hx, mulVec_smul, zero_mulVec] at h4
    rw [← h4]
    push_cast
    module
  by_cases hz : e 2 = 0
  · left
    have h7 := congrFun h3 i
    rw [hz] at h7
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_zero, zero_mul, add_zero, Pi.zero_apply] at h7
    have h8 : α + 2 * e 0 * x = 0 := by exact_mod_cast (mul_eq_zero.1 h7).resolve_right hi'
    field_simp
    linarith
  · have hd : e 2 ^ 2 - 4 * (e 0 * e 1) ≠ 0 := sub_ne_zero.2 (he.resolve_left hz)
    have hzc : ((e 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz
    have h7 : Q *ᵥ v = ((-(α + 2 * e 0 * x) / e 2 : ℝ) : ℂ) • v := by
      have h8 : ((e 2 : ℝ) : ℂ) • (Q *ᵥ v - ((-(α + 2 * e 0 * x) / e 2 : ℝ) : ℂ) • v) = 0 := by
        rw [smul_sub, smul_smul, ← h3]
        have h9 : ((e 2 : ℝ) : ℂ) * ((-(α + 2 * e 0 * x) / e 2 : ℝ) : ℂ) = -((α + 2 * e 0 * x : ℝ) : ℂ) := by
          push_cast
          field_simp
        rw [h9]
        module
      exact sub_eq_zero.1 ((smul_eq_zero.1 h8).resolve_left hzc)
    generalize hy : -(α + 2 * e 0 * x) / e 2 = y at h7
    have hy' : e 2 * y = -(α + 2 * e 0 * x) := by
      rw [← hy]
      field_simp
    rw [h7, mulVec_smul, h7] at h6
    have h8 := congrFun h6 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h8
    have h9 : y * (β + 2 * e 1 * y + e 2 * x) * 1 = 0 := by
      have h10 : ((y * (β + 2 * e 1 * y + e 2 * x) : ℝ) : ℂ) * v i = 0 := by
        rw [← h8]
        push_cast
        ring
      have h11 : y * (β + 2 * e 1 * y + e 2 * x) = 0 := by exact_mod_cast (mul_eq_zero.1 h10).resolve_right hi'
      rw [h11, zero_mul]
    rw [mul_one] at h9
    rcases mul_eq_zero.1 h9 with h10 | h10
    · left
      rw [h10, mul_zero] at hy'
      field_simp
      linarith
    · right
      rw [eq_div_iff hd]
      linear_combination e 2 * h10 - 2 * e 1 * hy'

/-- **An energy with at most fourth powers that treats all families alike rests, without the determinants and apart from
special values of its numbers, only at tables with at most two different non-zero masses of each kind.** This holds for
any number of families. The squares of the masses are the numbers `x` with `(A * Aᴴ) v = x v` for some `v ≠ 0`. In
nature there are three different ones of each kind. For the special values see `fourth_powers_leave_three_open`, and for
the determinants `determinants_let_any_masses_rest`. -/
theorem fourth_powers_two_masses {N : ℕ} {c d : Fin 2 → ℝ} {d' : ℝ} {e : Fin 3 → ℝ} (he0 : e 0 ≠ 0) (he1 : e 1 ≠ 0)
    (he : e 2 = 0 ∨ e 2 ^ 2 ≠ 4 * (e 0 * e 1)) {A B : Matrix (Fin N) (Fin N) ℂ}
    (h : RestsAt (familyEnergy c d d' e) A B) :
    (∃ p q : ℝ, ∀ (x : ℝ) (v : Fin N → ℂ), v ≠ 0 → (A * Aᴴ) *ᵥ v = (x : ℂ) • v → x = 0 ∨ x = p ∨ x = q) ∧
      ∃ p q : ℝ, ∀ (x : ℝ) (v : Fin N → ℂ), v ≠ 0 → (B * Bᴴ) *ᵥ v = (x : ℂ) • v → x = 0 ∨ x = p ∨ x = q := by
  refine ⟨two_values he0 he h, two_values (e := ![e 1, e 0, e 2]) ?_ ?_ (restsAt_swap h)⟩
  · simpa using he1
  · simpa [mul_comm (e 1) (e 0)] using he

/-- the mixed term when both tables move -/
private theorem rests_of_lowest {N : ℕ} {E : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ → ℝ}
    {A B : Matrix (Fin N) (Fin N) ℂ}
    (hline : ∀ X Y, ∃ D, HasDerivAt (fun t : ℝ => E (A + (t : ℂ) • X) (B + (t : ℂ) • Y)) D 0)
    (h : IsLocalMin (fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ => E p.1 p.2) (A, B)) :
    RestsAt E A B := by
  intro X Y
  obtain ⟨D, hD⟩ := hline X Y
  have h4 : Tendsto (fun t : ℝ => (A + (t : ℂ) • X, B + (t : ℂ) • Y)) (𝓝 0) (𝓝 (A, B)) := by
    have hc : Continuous fun t : ℝ => (A + (t : ℂ) • X, B + (t : ℂ) • Y) := by fun_prop
    simpa using hc.tendsto 0
  have hmin : IsLocalMin (fun t : ℝ => E (A + (t : ℂ) • X) (B + (t : ℂ) • Y)) 0 := by
    filter_upwards [h4.eventually h] with t ht
    simpa using ht
  rw [hmin.hasDerivAt_eq_zero hD] at hD
  exact hD

/-- The same energy for three families, with the determinants of the two tables added. They stay the same when the
families are mixed by unitary tables with determinant one. -/
noncomputable def familyEnergyDet (c d : Fin 2 → ℝ) (d' : ℝ) (e : Fin 3 → ℝ) (f g : ℂ)
    (A B : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  familyEnergy c d d' e A B + 2 * (f * A.det).re + 2 * (g * B.det).re

private theorem moved_det (A X : Matrix (Fin 3) (Fin 3) ℂ) (t : ℂ) : (A + t • X).det =
    A.det + t * (X * A.adjugate).trace + t ^ 2 * (A * X.adjugate).trace + t ^ 3 * X.det := by
  rw [det_fin_three, det_fin_three, det_fin_three, adjugate_fin_three, adjugate_fin_three]
  simp only [trace_fin_three, mul_apply, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    of_apply, cons_val', cons_val_zero, cons_val_one, cons_val]
  ring

private theorem det_part (f : ℂ) (A X : Matrix (Fin 3) (Fin 3) ℂ) (t : ℝ) : (f * (A + (t : ℂ) • X).det).re =
    (f * A.det).re + t * (X * (f • A.adjugate)).trace.re + t ^ 2 * (f * (A * X.adjugate).trace).re +
      t ^ 3 * (f * X.det).re + t ^ 4 * 0 := by
  rw [moved_det, Matrix.mul_smul, trace_smul, smul_eq_mul]
  have h : f * (A.det + (t : ℂ) * (X * A.adjugate).trace + (t : ℂ) ^ 2 * (A * X.adjugate).trace +
      (t : ℂ) ^ 3 * X.det) = f * A.det + (t : ℂ) * (f * (X * A.adjugate).trace) +
      ((t ^ 2 : ℝ) : ℂ) * (f * (A * X.adjugate).trace) + ((t ^ 3 : ℝ) : ℂ) * (f * X.det) := by
    push_cast
    ring
  rw [h]
  simp only [Complex.add_re, Complex.re_ofReal_mul]
  ring

/-- **Where an energy of this module with at most fourth powers is lowest, even if only compared with nearby tables, it
rests.** -/
theorem lowest_point_rests (c d : Fin 2 → ℝ) (d' : ℝ) (e : Fin 3 → ℝ) :
    (∀ (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ), IsLocalMin (fun p : Matrix (Fin N) (Fin N) ℂ ×
      Matrix (Fin N) (Fin N) ℂ => familyEnergy c d d' e p.1 p.2) (A, B) → RestsAt (familyEnergy c d d' e) A B) ∧
    ∀ (f g : ℂ) (A B : Matrix (Fin 3) (Fin 3) ℂ), IsLocalMin (fun p : Matrix (Fin 3) (Fin 3) ℂ ×
      Matrix (Fin 3) (Fin 3) ℂ => familyEnergyDet c d d' e f g p.1 p.2) (A, B) →
        RestsAt (familyEnergyDet c d d' e f g) A B := by
  refine ⟨fun N A B h => rests_of_lowest (fun X Y => ⟨_, line_deriv c d d' e A B X Y⟩) h,
    fun f g A B h => rests_of_lowest (fun X Y => ?_) h⟩
  have hD := line_deriv c d d' e A B X Y
  have hf := (quartic_deriv (f * A.det).re (X * (f • A.adjugate)).trace.re (f * (A * X.adjugate).trace).re
    (f * X.det).re 0).const_mul 2
  have hg := (quartic_deriv (g * B.det).re (Y * (g • B.adjugate)).trace.re (g * (B * Y.adjugate).trace).re
    (g * Y.det).re 0).const_mul 2
  refine ⟨_, ((hD.add hf).add hg).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)⟩
  simp only [familyEnergyDet, det_part]
  rfl

/-- **Where an energy with at most fourth powers that treats the three families alike rests, the quarks do not mix, if
the energy notices the mixing at all.** It notices it only through its last number `e 2`; for `e 2 = 0` every mixing has
the same energy (`energy_blind_to_mixing`). That the quarks do not mix means here that `A * Aᴴ` and `B * Bᴴ` commute.
Then there is a choice of the families in which both are diagonal (textbook). In nature they do not commute. So such an
energy cannot give the masses together with the mixing. For the lowest places this is in print: only vanishing or
undetermined mixing angles occur (Alonso, Gavela, Merlo and Rigolin 2011). -/
theorem fourth_powers_no_mixing {c d : Fin 2 → ℝ} {d' : ℝ} {e : Fin 3 → ℝ} (he : e 2 ≠ 0) {f g : ℂ}
    {A B : Matrix (Fin 3) (Fin 3) ℂ} (h : RestsAt (familyEnergyDet c d d' e f g) A B) :
    A * Aᴴ * (B * Bᴴ) = B * Bᴴ * (A * Aᴴ) := by
  have h1 : pull c d d' e A B + f • A.adjugate = 0 := by
    refine no_pull fun X => ?_
    have h0 := h X 0
    simp only [smul_zero, add_zero] at h0
    have hf := (quartic_deriv (f * A.det).re (X * (f • A.adjugate)).trace.re (f * (A * X.adjugate).trace).re
      (f * X.det).re 0).const_mul 2
    have h2 := ((pull_deriv c d d' e A B X).add hf).add_const (2 * (g * B.det).re)
    have h3 := h0.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp only [familyEnergyDet, det_part]
      rfl))
    rw [Matrix.mul_add, trace_add, Complex.add_re]
    linarith
  have h2 : A * pull c d d' e A B + (f * A.det) • (1 : Matrix (Fin 3) (Fin 3) ℂ) = 0 := by
    have h3 := congrArg (fun M => A * M) h1
    simp only [Matrix.mul_add, Matrix.mul_smul, mul_adjugate, Matrix.mul_zero, smul_smul] at h3
    exact h3
  have h3 := congrArg conjTranspose h2
  rw [conjTranspose_add, mul_pull_adjoint, conjTranspose_smul, conjTranspose_one, conjTranspose_zero] at h3
  rw [mul_pull] at h2
  have h4 : ((e 2 : ℝ) : ℂ) • (A * Aᴴ * (B * Bᴴ)) + (f * A.det) • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
      ((e 2 : ℝ) : ℂ) • (B * Bᴴ * (A * Aᴴ)) + star (f * A.det) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    have h5 := h2.trans h3.symm
    simp only [add_assoc] at h5
    exact add_left_cancel (add_left_cancel h5)
  have h5 := congrArg trace h4
  rw [trace_add, trace_add, trace_smul, trace_smul, trace_smul, trace_smul, trace_mul_comm (B * Bᴴ), trace_one] at h5
  have h6 : f * A.det = star (f * A.det) := by
    have h7 := add_left_cancel h5
    simpa using h7
  rw [← h6] at h4
  exact smul_right_injective _ (by exact_mod_cast he : ((e 2 : ℝ) : ℂ) ≠ 0) (add_right_cancel h4)

/-- **An energy with at most fourth powers that treats the three families alike does not depend on the mixing if its
number `e 2` is zero.** If the left-handed up-type quarks are mixed and the down-type quarks are not, the energy stays
the same. -/
theorem energy_blind_to_mixing {c d : Fin 2 → ℝ} {d' : ℝ} {e : Fin 3 → ℝ} (he : e 2 = 0) (f g : ℂ)
    (A B : Matrix (Fin 3) (Fin 3) ℂ) {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U * Uᴴ = 1) (hdet : U.det = 1) :
    familyEnergyDet c d d' e f g (U * A) B = familyEnergyDet c d d' e f g A B := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  have h1 : U * A * (U * A)ᴴ = U * (A * Aᴴ) * Uᴴ := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have h2 : ∀ M : Matrix (Fin 3) (Fin 3) ℂ, (U * M * Uᴴ).trace = M.trace := fun M => by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  have h3 : U * (A * Aᴴ) * Uᴴ * (U * (A * Aᴴ) * Uᴴ) = U * (A * Aᴴ * (A * Aᴴ)) * Uᴴ := by
    calc U * (A * Aᴴ) * Uᴴ * (U * (A * Aᴴ) * Uᴴ) = U * (A * Aᴴ) * (Uᴴ * U) * (A * Aᴴ) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  unfold familyEnergyDet familyEnergy
  rw [h1, h3, h2, h2, he, det_mul, hdet, one_mul]
  ring

private theorem diag_square {N : ℕ} (m : Fin N → ℝ) : (diagonal fun l => (m l : ℂ)) * (diagonal fun l => (m l : ℂ))ᴴ =
    diagonal fun l => ((m l ^ 2 : ℝ) : ℂ) := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]
  congr 1
  ext l
  simp [pow_two]

private theorem diag_trace {N : ℕ} (a : Fin N → ℝ) : (diagonal fun l => (a l : ℂ)).trace.re = ∑ l, a l := by
  rw [trace_diagonal, Complex.re_sum]
  simp

private theorem diag_mul {N : ℕ} (a b : Fin N → ℝ) : (diagonal fun l => (a l : ℂ)) * (diagonal fun l => (b l : ℂ)) =
    diagonal fun l => ((a l * b l : ℝ) : ℂ) := by
  rw [diagonal_mul_diagonal]
  congr 1
  ext l
  simp

private theorem diag_energy {N : ℕ} (c d : Fin 2 → ℝ) (d' : ℝ) (e : Fin 3 → ℝ) (m n : Fin N → ℝ) :
    familyEnergy c d d' e (diagonal fun l => (m l : ℂ)) (diagonal fun l => (n l : ℂ)) =
      c 0 * ∑ l, m l ^ 2 + c 1 * ∑ l, n l ^ 2 + d 0 * (∑ l, m l ^ 2) ^ 2 + d 1 * (∑ l, n l ^ 2) ^ 2 +
        d' * ((∑ l, m l ^ 2) * ∑ l, n l ^ 2) + e 0 * ∑ l, m l ^ 2 * m l ^ 2 + e 1 * ∑ l, n l ^ 2 * n l ^ 2 +
        e 2 * ∑ l, m l ^ 2 * n l ^ 2 := by
  simp only [familyEnergy, diag_square, diag_mul, diag_trace]

private theorem diag_rest {N : ℕ} {c d : Fin 2 → ℝ} {d' : ℝ} {e : Fin 3 → ℝ} {m n : Fin N → ℝ}
    (h : RestsAt (familyEnergy c d d' e) (diagonal fun l => (m l : ℂ)) (diagonal fun l => (n l : ℂ))) :
    ∃ α : ℝ, ∀ l, m l ≠ 0 → α + 2 * e 0 * m l ^ 2 + e 2 * n l ^ 2 = 0 := by
  have h1 := mul_pull c d d' e (diagonal fun l => (m l : ℂ)) (diagonal fun l => (n l : ℂ))
  rw [rest_pull h, Matrix.mul_zero] at h1
  simp only [diag_square, diag_mul, diag_trace] at h1
  refine ⟨c 0 + 2 * d 0 * ∑ l, m l ^ 2 + d' * ∑ l, n l ^ 2, fun l hl => ?_⟩
  have h2 := congrFun (congrFun h1 l) l
  simp only [Matrix.zero_apply, Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul] at h2
  have h3 : m l ^ 2 * ((c 0 + 2 * d 0 * ∑ l, m l ^ 2 + d' * ∑ l, n l ^ 2) + 2 * e 0 * m l ^ 2 + e 2 * n l ^ 2) = 0 := by
    have h4 : ((m l ^ 2 * ((c 0 + 2 * d 0 * ∑ l, m l ^ 2 + d' * ∑ l, n l ^ 2) + 2 * e 0 * m l ^ 2 +
        e 2 * n l ^ 2) : ℝ) : ℂ) = 0 := by
      rw [h2]
      push_cast
      ring
    exact_mod_cast h4
  exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero 2 hl)

private theorem two_changed {N : ℕ} {i j : Fin N} (hij : i ≠ j) {a b : Fin N → ℝ}
    (h : ∀ l, l ≠ i → l ≠ j → a l = b l) : ∑ l, a l = ∑ l, b l + (a i - b i) + (a j - b j) := by
  have h1 : ∑ l, (a l - b l) = (a i - b i) + (a j - b j) :=
    Finset.sum_eq_add i j hij (fun l _ hl => by rw [h l hl.1 hl.2, sub_self]) (by simp) (by simp)
  rw [Finset.sum_sub_distrib] at h1
  linarith

/-- two families of the same type can exchange mass at no cost -/
private theorem pair_open {N : ℕ} {c d : Fin 2 → ℝ} {d' : ℝ} {e : Fin 3 → ℝ} {m n : Fin N → ℝ} (hm : ∀ l, 0 ≤ m l)
    (hn : ∀ l, 0 ≤ n l)
    (h : RestsAt (familyEnergy c d d' e) (diagonal fun l => (m l : ℂ)) (diagonal fun l => (n l : ℂ))) {i j : Fin N}
    (hi : m i ≠ 0) (hj : m j ≠ 0) (hij : m i ≠ m j) (hn' : n i = 0 ↔ n j = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ m' n' : Fin N → ℝ, (∀ l, 0 ≤ m' l ∧ |m' l - m l| < ε) ∧ (∀ l, 0 ≤ n' l ∧ |n' l - n l| < ε) ∧ m' ≠ m ∧
      familyEnergy c d d' e (diagonal fun l => (m' l : ℂ)) (diagonal fun l => (n' l : ℂ)) =
        familyEnergy c d d' e (diagonal fun l => (m l : ℂ)) (diagonal fun l => (n l : ℂ)) := by
  have hne : i ≠ j := fun h => hij (by rw [h])
  obtain ⟨α, hα⟩ := diag_rest h
  obtain ⟨β, hβ⟩ := diag_rest (restsAt_swap h)
  simp only [cons_val_zero, cons_val] at hβ
  have hx : m i ^ 2 - m j ^ 2 ≠ 0 := by
    have h1 : (m i - m j) * (m i + m j) ≠ 0 := by
      refine mul_ne_zero (sub_ne_zero.2 hij) ?_
      have h2 := (hm i).lt_of_ne' hi
      linarith [hm j]
    intro h2
    exact h1 (by linear_combination h2)
  have k1 : 2 * e 0 * (m i ^ 2 - m j ^ 2) + e 2 * (n i ^ 2 - n j ^ 2) = 0 := by
    linear_combination hα i hi - hα j hj
  have k2 : (n i ^ 2 - n j ^ 2) * (2 * e 1 * (n i ^ 2 - n j ^ 2) + e 2 * (m i ^ 2 - m j ^ 2)) = 0 := by
    by_cases h0 : n i = 0
    · rw [h0, hn'.1 h0]
      ring
    · have h1 : n j ≠ 0 := fun h => h0 (hn'.2 h)
      have h2 : 2 * e 1 * (n i ^ 2 - n j ^ 2) + e 2 * (m i ^ 2 - m j ^ 2) = 0 := by
        linear_combination hβ i h0 - hβ j h1
      rw [h2, mul_zero]
  -- the four changed masses, as functions of a small shift
  have lim : ∀ (a r : ℝ), 0 ≤ a → ∀ᶠ s in 𝓝 (0 : ℝ), |√(a ^ 2 + s * r) - a| < ε := by
    intro a r ha
    have hc : Continuous fun s : ℝ => |√(a ^ 2 + s * r) - a| := by fun_prop
    have h1 := hc.tendsto 0
    simp only [zero_mul, add_zero, Real.sqrt_sq ha, sub_self, abs_zero] at h1
    exact h1.eventually (gt_mem_nhds hε)
  have pos : ∀ (a r : ℝ), (a = 0 → r = 0) → ∀ᶠ s in 𝓝 (0 : ℝ), 0 ≤ a ^ 2 + s * r := by
    intro a r har
    by_cases ha : a = 0
    · rw [har ha, ha]
      exact Eventually.of_forall fun s => by norm_num
    · have hc : Continuous fun s : ℝ => a ^ 2 + s * r := by fun_prop
      have h1 := hc.tendsto 0
      simp only [zero_mul, add_zero] at h1
      exact (h1.eventually (lt_mem_nhds (by positivity))).mono fun s hs => hs.le
  have hy0 : n i = 0 → n i ^ 2 - n j ^ 2 = 0 := fun h0 => by rw [h0, hn'.1 h0]; ring
  have hy1 : n j = 0 → -(n i ^ 2 - n j ^ 2) = 0 := fun h0 => by rw [h0, hn'.2 h0]; ring
  have hev := (((lim (m i) (m i ^ 2 - m j ^ 2) (hm i)).and (lim (m j) (-(m i ^ 2 - m j ^ 2)) (hm j))).and
    ((lim (n i) (n i ^ 2 - n j ^ 2) (hn i)).and (lim (n j) (-(n i ^ 2 - n j ^ 2)) (hn j)))).and
    (((pos (m i) (m i ^ 2 - m j ^ 2) fun h => absurd h hi).and (pos (m j) (-(m i ^ 2 - m j ^ 2)) fun h =>
      absurd h hj)).and ((pos (n i) (n i ^ 2 - n j ^ 2) hy0).and (pos (n j) (-(n i ^ 2 - n j ^ 2)) hy1)))
  obtain ⟨s, ⟨⟨⟨l1, l2⟩, l3, l4⟩, ⟨p1, p2⟩, p3, p4⟩, hs⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
  have hs0 : s ≠ 0 := hs
  set m' : Fin N → ℝ := fun l => if l = i then √(m i ^ 2 + s * (m i ^ 2 - m j ^ 2)) else
    if l = j then √(m j ^ 2 + s * -(m i ^ 2 - m j ^ 2)) else m l with hm'
  set n' : Fin N → ℝ := fun l => if l = i then √(n i ^ 2 + s * (n i ^ 2 - n j ^ 2)) else
    if l = j then √(n j ^ 2 + s * -(n i ^ 2 - n j ^ 2)) else n l with hn''
  have mi : m' i ^ 2 = m i ^ 2 + s * (m i ^ 2 - m j ^ 2) := by simp only [hm', ite_true]; exact Real.sq_sqrt p1
  have mj : m' j ^ 2 = m j ^ 2 + s * -(m i ^ 2 - m j ^ 2) := by
    simp only [hm', hne.symm, ite_false, ite_true]; exact Real.sq_sqrt p2
  have ni : n' i ^ 2 = n i ^ 2 + s * (n i ^ 2 - n j ^ 2) := by simp only [hn'', ite_true]; exact Real.sq_sqrt p3
  have nj : n' j ^ 2 = n j ^ 2 + s * -(n i ^ 2 - n j ^ 2) := by
    simp only [hn'', hne.symm, ite_false, ite_true]; exact Real.sq_sqrt p4
  have ml : ∀ l, l ≠ i → l ≠ j → m' l = m l := fun l h1 h2 => by simp only [hm', h1, h2, ite_false]
  have nl : ∀ l, l ≠ i → l ≠ j → n' l = n l := fun l h1 h2 => by simp only [hn'', h1, h2, ite_false]
  refine ⟨m', n', fun l => ?_, fun l => ?_, fun h0 => ?_, ?_⟩
  · simp only [hm']
    split_ifs with h1 h2
    · exact ⟨Real.sqrt_nonneg _, h1 ▸ l1⟩
    · exact ⟨Real.sqrt_nonneg _, h2 ▸ l2⟩
    · exact ⟨hm l, by simpa using hε⟩
  · simp only [hn'']
    split_ifs with h1 h2
    · exact ⟨Real.sqrt_nonneg _, h1 ▸ l3⟩
    · exact ⟨Real.sqrt_nonneg _, h2 ▸ l4⟩
    · exact ⟨hn l, by simpa using hε⟩
  · rw [h0] at mi
    have h1 : s * (m i ^ 2 - m j ^ 2) = 0 := by linarith
    exact (mul_ne_zero hs0 hx) h1
  · rw [diag_energy, diag_energy,
      two_changed hne (a := fun l => m' l ^ 2) (b := fun l => m l ^ 2) fun l h1 h2 => by simp only [ml l h1 h2],
      two_changed hne (a := fun l => n' l ^ 2) (b := fun l => n l ^ 2) fun l h1 h2 => by simp only [nl l h1 h2],
      two_changed hne (a := fun l => m' l ^ 2 * m' l ^ 2) (b := fun l => m l ^ 2 * m l ^ 2)
        fun l h1 h2 => by simp only [ml l h1 h2],
      two_changed hne (a := fun l => n' l ^ 2 * n' l ^ 2) (b := fun l => n l ^ 2 * n l ^ 2)
        fun l h1 h2 => by simp only [nl l h1 h2],
      two_changed hne (a := fun l => m' l ^ 2 * n' l ^ 2) (b := fun l => m l ^ 2 * n l ^ 2)
        fun l h1 h2 => by simp only [ml l h1 h2, nl l h1 h2]]
    simp only [mi, mj, ni, nj]
    linear_combination (s + s ^ 2) * ((m i ^ 2 - m j ^ 2) * k1 + k2)

/-- **An energy with at most fourth powers that treats all families alike and has no determinants never fixes three
different non-zero masses of one kind.** If it rests at such masses, other masses with exactly the same energy lie as
near as one likes. Both tables are diagonal here. Other tables can be brought to this form without a change of the
energy: if it notices the mixing, `A * Aᴴ` and `B * Bᴴ` commute where it rests, and if not, each table can be made
diagonal by itself (by hand). -/
theorem fourth_powers_leave_three_open {N : ℕ} {c d : Fin 2 → ℝ} {d' : ℝ} {e : Fin 3 → ℝ} {m n : Fin N → ℝ}
    (hm : ∀ l, 0 ≤ m l) (hn : ∀ l, 0 ≤ n l)
    (h : RestsAt (familyEnergy c d d' e) (diagonal fun l => (m l : ℂ)) (diagonal fun l => (n l : ℂ)))
    {i j k : Fin N} (hi : m i ≠ 0) (hj : m j ≠ 0) (hk : m k ≠ 0) (hij : m i ≠ m j) (hik : m i ≠ m k)
    (hjk : m j ≠ m k) {ε : ℝ} (hε : 0 < ε) :
    ∃ m' n' : Fin N → ℝ, (∀ l, 0 ≤ m' l ∧ |m' l - m l| < ε) ∧ (∀ l, 0 ≤ n' l ∧ |n' l - n l| < ε) ∧ m' ≠ m ∧
      familyEnergy c d d' e (diagonal fun l => (m' l : ℂ)) (diagonal fun l => (n' l : ℂ)) =
        familyEnergy c d d' e (diagonal fun l => (m l : ℂ)) (diagonal fun l => (n l : ℂ)) := by
  by_cases h1 : (n i = 0 ↔ n j = 0)
  · exact pair_open hm hn h hi hj hij h1 hε
  by_cases h2 : (n i = 0 ↔ n k = 0)
  · exact pair_open hm hn h hi hk hik h2 hε
  have h3 : (n j = 0 ↔ n k = 0) := by tauto
  exact pair_open hm hn h hj hk hjk h3 hε

/-- **An energy of one table that is built from the first `k` sums of even powers of the masses, and that changes to
first order with these sums, rests only where there are fewer than `k` different non-zero masses.** The sums are the
traces of `A * Aᴴ` and its powers. For three different masses `k` has to be at least four, so such an energy has at
least eighth powers. The proof counts the zeros of a polynomial. -/
theorem few_masses_from_low_powers {N k : ℕ} {F : (Fin k → ℝ) → ℝ} {F' : (Fin k → ℝ) →L[ℝ] ℝ} {m : Fin N → ℝ}
    (hF : HasFDerivAt F F' fun j => ∑ i, m i ^ (2 * (j.1 + 1))) (hF' : F' ≠ 0)
    (hrest : ∀ u : Fin N → ℝ, HasDerivAt (fun t : ℝ => F fun j => ∑ i, (m i + t * u i) ^ (2 * (j.1 + 1))) 0 0) :
    ((Finset.univ.image fun i => m i ^ 2).erase 0).card < k := by
  classical
  have hlin : ∀ w : Fin k → ℝ, F' w = ∑ j, w j * F' (Pi.single j 1) := by
    intro w
    conv_lhs => rw [← Finset.univ_sum_single w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    ext l
    by_cases hl : l = j
    · subst hl
      simp
    · simp [Pi.single_eq_of_ne hl]
  set p : Polynomial ℝ := ∑ j : Fin k, Polynomial.C (F' (Pi.single j 1) * (j.1 + 1)) * Polynomial.X ^ (j : ℕ) with hp
  have hp0 : p ≠ 0 := by
    intro h0
    have h2 : ∀ j : Fin k, F' (Pi.single j 1) = 0 := by
      intro j
      have h1 := congrArg (fun q => Polynomial.coeff q (j : ℕ)) h0
      simp only [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero] at h1
      rw [Finset.sum_eq_single j (fun l _ hl => by rw [ite_eq_right fun h => hl (Fin.ext h.symm), mul_zero])
        (fun h => absurd (Finset.mem_univ j) h)] at h1
      have h3 : ((j : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      simpa [h3] using h1
    refine hF' (ContinuousLinearMap.ext fun w => ?_)
    rw [hlin]
    simp [h2]
  have hroot : ∀ i, m i ≠ 0 → p.eval (m i ^ 2) = 0 := by
    intro i hi
    have h1 : ∀ j : Fin k, HasDerivAt
        (fun t : ℝ => ∑ l, (m l + t * (Pi.single i (1 : ℝ) : Fin N → ℝ) l) ^ (2 * (j.1 + 1)))
        (2 * (j.1 + 1) * m i ^ (2 * j.1 + 1)) 0 := by
      intro j
      have h2 : ∀ l, HasDerivAt (fun t : ℝ => (m l + t * (Pi.single i (1 : ℝ) : Fin N → ℝ) l) ^ (2 * (j.1 + 1)))
          (((2 * (j.1 + 1) : ℕ) : ℝ) * m l ^ (2 * j.1 + 1) * (Pi.single i (1 : ℝ) : Fin N → ℝ) l) 0 := by
        intro l
        have h3 := (((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single i (1 : ℝ) : Fin N → ℝ) l)).const_add (m l)).pow
          (2 * (j.1 + 1))
        refine h3.congr_deriv ?_
        have h4 : 2 * (j.1 + 1) - 1 = 2 * j.1 + 1 := by omega
        simp [h4]
      refine (HasDerivAt.fun_sum fun l _ => h2 l).congr_deriv ?_
      rw [Finset.sum_eq_single i (fun l _ hl => by rw [Pi.single_eq_of_ne hl, mul_zero]) (by simp)]
      rw [Pi.single_eq_same]
      push_cast
      ring
    have h5 : HasDerivAt
        (fun t : ℝ => fun j : Fin k => ∑ l, (m l + t * (Pi.single i (1 : ℝ) : Fin N → ℝ) l) ^ (2 * (j.1 + 1)))
        (fun j : Fin k => 2 * (j.1 + 1) * m i ^ (2 * j.1 + 1)) 0 := hasDerivAt_pi.2 h1
    have h6 : HasFDerivAt F F' ((fun t : ℝ => fun j : Fin k =>
        ∑ l, (m l + t * (Pi.single i (1 : ℝ) : Fin N → ℝ) l) ^ (2 * (j.1 + 1))) 0) := by simpa using hF
    have h7 := (hrest (Pi.single i 1)).unique (h6.comp_hasDerivAt (0 : ℝ) h5)
    rw [hlin] at h7
    have h8 : (0 : ℝ) = 2 * m i * p.eval (m i ^ 2) := by
      rw [h7, hp, Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    exact (mul_eq_zero.1 h8.symm).resolve_left (mul_ne_zero two_ne_zero hi)
  have hsub : (Finset.univ.image fun i => m i ^ 2).erase 0 ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0]
    exact hroot i fun h => h1 (by rw [h]; ring)
  have hdeg : p.degree < k := Polynomial.degree_sum_fin_lt _
  calc ((Finset.univ.image fun i => m i ^ 2).erase 0).card ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ < k := (Polynomial.natDegree_lt_iff_degree_lt hp0).2 hdeg

private theorem mixed_square {N : ℕ} {V : Matrix (Fin N) (Fin N) ℂ} (hV : V * Vᴴ = 1)
    (U A : Matrix (Fin N) (Fin N) ℂ) : U * A * V * (U * A * V)ᴴ = U * (A * Aᴴ) * Uᴴ := by
  rw [conjTranspose_mul, conjTranspose_mul]
  calc U * A * V * (Vᴴ * (Aᴴ * Uᴴ)) = U * A * (V * Vᴴ) * (Aᴴ * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- **The energies of this module with at most fourth powers stay the same when the three families are mixed.** `U`
mixes the left-handed pairs, `V` and `W` mix the right-handed quarks of the two kinds. With the determinants this holds
for mixing tables with determinant one. -/
theorem energy_treats_families_alike (c d : Fin 2 → ℝ) (d' : ℝ) (e : Fin 3 → ℝ) (f g : ℂ)
    (A B : Matrix (Fin 3) (Fin 3) ℂ) {U V W : Matrix (Fin 3) (Fin 3) ℂ} (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1)
    (hW : W * Wᴴ = 1) :
    familyEnergy c d d' e (U * A * V) (U * B * W) = familyEnergy c d d' e A B ∧
      (U.det = 1 → V.det = 1 → W.det = 1 →
        familyEnergyDet c d d' e f g (U * A * V) (U * B * W) = familyEnergyDet c d d' e f g A B) := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  have h2 : ∀ M : Matrix (Fin 3) (Fin 3) ℂ, (U * M * Uᴴ).trace = M.trace := fun M => by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  have h3 : ∀ M M' : Matrix (Fin 3) (Fin 3) ℂ, U * M * Uᴴ * (U * M' * Uᴴ) = U * (M * M') * Uᴴ := fun M M' => by
    calc U * M * Uᴴ * (U * M' * Uᴴ) = U * M * (Uᴴ * U) * M' * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h4 : familyEnergy c d d' e (U * A * V) (U * B * W) = familyEnergy c d d' e A B := by
    unfold familyEnergy
    simp only [mixed_square hV, mixed_square hW, h3, h2]
  refine ⟨h4, fun dU dV dW => ?_⟩
  unfold familyEnergyDet
  rw [h4, det_mul, det_mul, det_mul, det_mul, dU, dV, dW]
  simp only [one_mul, mul_one]

private theorem same_cubic {a b : Fin 3 → ℝ} (h1 : ∑ i, a i = ∑ i, b i) (h2 : ∑ i, a i ^ 2 = ∑ i, b i ^ 2)
    (h3 : ∑ i, a i ^ 3 = ∑ i, b i ^ 3) : Finset.univ.val.map a = Finset.univ.val.map b := by
  have key : ∀ r : Fin 3 → ℝ, ((Finset.univ.val.map r).map fun x => Polynomial.X - Polynomial.C x).prod =
      Polynomial.X ^ 3 - Polynomial.C (∑ i, r i) * Polynomial.X ^ 2 +
        Polynomial.C (((∑ i, r i) ^ 2 - ∑ i, r i ^ 2) / 2) * Polynomial.X -
        Polynomial.C (((∑ i, r i) ^ 3 - 3 * (∑ i, r i) * (∑ i, r i ^ 2) + 2 * ∑ i, r i ^ 3) / 6) := by
    intro r
    have e2 : ((∑ i, r i) ^ 2 - ∑ i, r i ^ 2) / 2 = r 0 * r 1 + r 0 * r 2 + r 1 * r 2 := by
      simp only [Fin.sum_univ_three]
      ring
    have e3 : ((∑ i, r i) ^ 3 - 3 * (∑ i, r i) * (∑ i, r i ^ 2) + 2 * ∑ i, r i ^ 3) / 6 = r 0 * r 1 * r 2 := by
      simp only [Fin.sum_univ_three]
      ring
    have e4 : ((Finset.univ.val.map r).map fun x => Polynomial.X - Polynomial.C x).prod =
        ∏ i, (Polynomial.X - Polynomial.C (r i)) := by
      rw [Multiset.map_map]
      rfl
    rw [e2, e3, e4, Fin.prod_univ_three, Fin.sum_univ_three]
    simp only [Polynomial.C_add, Polynomial.C_mul]
    ring
  have h4 := key a
  rw [h1, h2, h3, ← key b] at h4
  have h5 := congrArg Polynomial.roots h4
  rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at h5

/-- **For any three masses there is an energy that treats the families alike and is lowest at these masses and nowhere
else; the masses are then put in by hand.** It is a sum of squares, built from the first three sums of even powers of
the masses, so it has at most twelfth powers. It is zero exactly for the given masses, in any order and with any signs.
-/
theorem any_masses_from_some_energy (x m : Fin 3 → ℝ) :
    ∑ k : Fin 3, (∑ i, m i ^ (2 * (k.1 + 1)) - ∑ i, x i ^ (2 * (k.1 + 1))) ^ 2 = 0 ↔
      Finset.univ.val.map (fun i => m i ^ 2) = Finset.univ.val.map fun i => x i ^ 2 := by
  constructor
  · intro h
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).1 h
    have h2 : ∀ k : Fin 3, ∑ i, (m i ^ 2) ^ (k.1 + 1) = ∑ i, (x i ^ 2) ^ (k.1 + 1) := fun k => by
      have h3 := pow_eq_zero_iff (two_ne_zero) |>.1 (h1 k (Finset.mem_univ k))
      simpa only [← pow_mul] using sub_eq_zero.1 h3
    exact same_cubic (by simpa using h2 0) (by simpa using h2 1) (by simpa using h2 2)
  · intro h
    refine Finset.sum_eq_zero fun k _ => ?_
    have h1 := congrArg (fun s : Multiset ℝ => (s.map fun y => y ^ (k.1 + 1)).sum) h
    simp only [Multiset.map_map, Function.comp_def, ← pow_mul] at h1
    have h2 : ∑ i, m i ^ (2 * (k.1 + 1)) = ∑ i, x i ^ (2 * (k.1 + 1)) := h1
    rw [h2, sub_self]
    ring

/-- where both pulls vanish the energy rests -/
private theorem rests_of_no_pull {c d : Fin 2 → ℝ} {d' : ℝ} {e : Fin 3 → ℝ} {f g : ℂ}
    {A B : Matrix (Fin 3) (Fin 3) ℂ} (hA : pull c d d' e A B + f • A.adjugate = 0)
    (hB : pull ![c 1, c 0] ![d 1, d 0] d' ![e 1, e 0, e 2] B A + g • B.adjugate = 0) :
    RestsAt (familyEnergyDet c d d' e f g) A B := by
  intro X Y
  have hf := (quartic_deriv (f * A.det).re (X * (f • A.adjugate)).trace.re (f * (A * X.adjugate).trace).re
    (f * X.det).re 0).const_mul 2
  have hg := (quartic_deriv (g * B.det).re (Y * (g • B.adjugate)).trace.re (g * (B * Y.adjugate).trace).re
    (g * Y.det).re 0).const_mul 2
  have h := (((line_deriv c d d' e A B X Y).add hf).add hg).congr_of_eventuallyEq
    (f₁ := fun t : ℝ => familyEnergyDet c d d' e f g (A + (t : ℂ) • X) (B + (t : ℂ) • Y))
    (Eventually.of_forall fun t => by
      simp only [familyEnergyDet, det_part]
      rfl)
  refine h.congr_deriv ?_
  have h1 := congrArg (fun M => (X * M).trace.re) hA
  have h2 := congrArg (fun M => (Y * M).trace.re) hB
  simp only [Matrix.mul_add, trace_add, Complex.add_re, Matrix.mul_zero, trace_zero, Complex.zero_re] at h1 h2
  linarith

/-- a polynomial of degree two through three points -/
private theorem through_three {x w : Fin 3 → ℝ} (hx : Function.Injective x) :
    ∃ p q r : ℝ, ∀ i, p * x i + q * x i ^ 2 + r = w i := by
  have h1 : x 1 - x 0 ≠ 0 := sub_ne_zero.2 (hx.ne (by decide))
  have h2 : x 2 - x 0 ≠ 0 := sub_ne_zero.2 (hx.ne (by decide))
  have h3 : x 2 - x 1 ≠ 0 := sub_ne_zero.2 (hx.ne (by decide))
  obtain ⟨u, hu⟩ : ∃ u, u * (x 1 - x 0) = w 1 - w 0 := ⟨(w 1 - w 0) / (x 1 - x 0), div_mul_cancel₀ _ h1⟩
  obtain ⟨v, hv⟩ : ∃ v, v * (x 2 - x 0) = w 2 - w 0 := ⟨(w 2 - w 0) / (x 2 - x 0), div_mul_cancel₀ _ h2⟩
  obtain ⟨q, hq⟩ : ∃ q, q * (x 2 - x 1) = v - u := ⟨(v - u) / (x 2 - x 1), div_mul_cancel₀ _ h3⟩
  refine ⟨u - q * (x 0 + x 1), q, w 0 - (u - q * (x 0 + x 1)) * x 0 - q * x 0 ^ 2, fun i => ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    ring
  · simp only [Fin.mk_one, Fin.isValue]
    linear_combination hu
  · simp only [Fin.reduceFinMk, Fin.isValue]
    linear_combination hv + (x 2 - x 0) * hq

/-- the numbers that let one table rest -/
private theorem one_table_rests {a b : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) (ha' : Function.Injective a) :
    ∃ p q r : ℝ, ∀ c d : Fin 2 → ℝ, ∀ e : Fin 3 → ℝ, c 0 = p → d 0 = 0 → 2 * e 0 = q → e 2 = 1 →
      pull c d 0 e (diagonal fun i => (a i : ℂ)) (diagonal fun i => (b i : ℂ)) +
        (r : ℂ) • (diagonal fun i => (a i : ℂ)).adjugate = 0 := by
  have hx : Function.Injective fun i => a i ^ 2 := fun i j h =>
    ha' ((pow_left_inj₀ (ha i).le (ha j).le two_ne_zero).1 h)
  obtain ⟨p, q, r, h⟩ := through_three (w := fun i => -(a i ^ 2 * b i ^ 2)) hx
  have hprod : a 0 * a 1 * a 2 ≠ 0 := (mul_pos (mul_pos (ha 0) (ha 1)) (ha 2)).ne'
  refine ⟨p, q, r / (a 0 * a 1 * a 2), fun c d e hc hd he he2 => ?_⟩
  have hr : ∀ i, r / (a 0 * a 1 * a 2) * ∏ j ∈ Finset.univ.erase i, a j = r / a i := fun i => by
    have h1 : a i * ∏ j ∈ Finset.univ.erase i, a j = a 0 * a 1 * a 2 := by
      rw [Finset.mul_prod_erase _ _ (Finset.mem_univ i), Fin.prod_univ_three]
    have h2 := (ha i).ne'
    rw [div_mul_eq_mul_div, div_eq_div_iff hprod h2, ← h1]
    ring
  have hstar : ∀ m : Fin 3 → ℝ, (diagonal fun i => (m i : ℂ))ᴴ = diagonal fun i => (m i : ℂ) := fun m => by
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    simp
  rw [pull, hc, hd, he, he2, adjugate_diagonal, hstar, hstar]
  simp only [diagonal_mul_diagonal, ← diagonal_smul, diagonal_add]
  rw [← diagonal_zero]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  have h1 : p * a i + q * a i ^ 3 + a i * b i ^ 2 + r / (a 0 * a 1 * a 2) * ∏ j ∈ Finset.univ.erase i, a j = 0 := by
    rw [hr i]
    have h2 := (ha i).ne'
    have h3 := h i
    field_simp
    linear_combination h3
  have h2 := congrArg (fun y : ℝ => (y : ℂ)) h1
  push_cast at h2
  push_cast
  linear_combination h2

/-- **An energy with at most fourth powers and the determinants that treats the three families alike can rest at any
three different non-zero masses of each kind, without mixing, if its numbers are chosen for these masses.** Both tables
are diagonal. Ten free numbers then stand against six masses: the phases of `f` and `g` can be removed by a choice of
the phases of the families. Whether such a place is a lowest one is another question. For some masses it is (found by a
program, not formalised). -/
theorem determinants_let_any_masses_rest {a b : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (ha' : Function.Injective a) (hb' : Function.Injective b) :
    ∃ (c d : Fin 2 → ℝ) (d' : ℝ) (e : Fin 3 → ℝ) (f g : ℂ), e 2 ≠ 0 ∧
      RestsAt (familyEnergyDet c d d' e f g) (diagonal fun i => (a i : ℂ)) (diagonal fun i => (b i : ℂ)) := by
  obtain ⟨p, q, r, h⟩ := one_table_rests (b := b) ha ha'
  obtain ⟨p', q', r', h'⟩ := one_table_rests (b := a) hb hb'
  refine ⟨![p, p'], 0, 0, ![q / 2, q' / 2, 1], r, r', by simp, rests_of_no_pull ?_ ?_⟩
  · exact h _ _ _ rfl rfl (mul_div_cancel₀ q two_ne_zero) rfl
  · exact h' _ _ _ rfl rfl (mul_div_cancel₀ q' two_ne_zero) rfl

end MassRules

end SMAnchor
