/-
# The Standard Model's gauge group: can it be proved that no rule fits?

Plain statement. This is a further part of the module `SMAnchor`, whose head lists the results. Suppose that nobody
finds a short rule that gives the measured numbers of the world. Can one prove that there is none? A rule is here a text
in a two-letter alphabet, in a language that can say every program. Equations in whole numbers can serve as such a
language, if the result of an equation is the value of its first unknown in the first solution that a fixed search
finds; this follows from a theorem of Davis, Putnam, Robinson and Matiyasevich that is not proved here. The measured
numbers with their errors are a test which says of every result whether it fits. The mathematics is known, from
Kolmogorov, Rice and Chaitin; here it is written out for data with errors.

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

end SMAnchor
