/-
# The Standard Model's gauge group: can it be proved that no rule fits?

Plain statement. This is a further part of the module `SMAnchor`, whose head lists the results. Suppose that nobody
finds a short rule that gives the measured numbers of the world. Can one prove that there is none? A rule is here a text
in a two-letter alphabet, in a language that can say every program. Equations in whole numbers can serve as such a
language, if the result of an equation is the value of its first unknown in the first solution that a fixed search
finds; this follows from a theorem of Davis, Putnam, Robinson and Matiyasevich that is not proved here. The measured
numbers with their errors are a test which says of every result whether it fits. The mathematics is known, from
Kolmogorov, Rice and Chaitin; here it is written out for data with errors. The second part of the module asks a narrower
question: which kinds of rule cannot fix the masses and mixings? The third part asks which numbers made of the masses
and mixings of the quarks, and of the electrons and neutrinos, can be the same at every high energy.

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
* **Numbers that hold at every energy** (`three_numbers_cannot_all_rest`, `steady_ratios_forbid_mixing`,
  `rest_needs_equal_gaps`, `equal_gaps_can_rest`, `one_loop_rests_only_when_empty`): measured masses and mixings change
  with the energy of the measurement. Above the masses of all particles, to first order and as long as the quarks mix,
  the ratios of their masses and the numbers of their mixing cannot all stay the same, in the Standard Model, with one
  Higgs field for each kind of quark and with supersymmetry. To first order, and if the neutrinos get their masses in
  the same way as the quarks, the strengths of the forces, the tables of masses and the self-coupling of the Higgs field
  all stand still at the same energy only if all of them are zero.
* **The two ratios that do** (`product_table_only_scales`, `product_keeps_its_ratios`, `product_ratios_are_steady`,
  `steady_numbers_follow_two_ratios`, `steady_numbers_are_made_of_two_ratios`, `mixing_ratio_is_steady`,
  `four_families_allow_more`): in the Standard Model, to first order, the product of the quarks' two tables only gets a
  common factor when the energy changes, so the ratios of its values stay the same. These are combinations of masses and
  mixings; no single mass or angle stays the same. With three families every other smooth number that is made of the
  quarks' masses and mixings alone and is the same at every energy, whatever the strengths of the forces are, follows
  these two ratios, as long as no quark is massless. With four families there would be more such numbers.
* **Two Higgs fields, supersymmetry** (`other_theories_leave_nothing_steady`): with two Higgs fields, one for each kind
  of quark, or with supersymmetry, a smooth number that is made of the masses and mixings of three families of quarks
  alone and is the same at every energy, whatever the strengths of the forces are, says nothing about them, except in
  which of several separate regions they lie, for example by the sign of the difference between matter and antimatter.
* **Electrons and neutrinos** (`lepton_gaps_keep_their_ratio`, `lepton_gap_ratio_is_steady`,
  `lepton_mass_numbers_follow_one_ratio`, `koide_number_grows`, `neutrino_table_only_stretches`,
  `massless_neutrino_stays_massless`, `weighted_neutrino_table_only_scales`, `supersymmetric_neutrinos_keep_ratios`): if
  the neutrinos have no mass or are their own antiparticles, one combination of the masses of the electron, the muon and
  the tau alone stays the same, to first order in the Standard Model and with supersymmetry, and every other smooth
  number made of these three masses alone that does so, whatever the strengths of the forces are, follows it. Koide's
  number is not of this kind: it grows with the energy. If the neutrinos are their own antiparticles, their table keeps
  its zeros, its phases and, in the Standard Model, the ratios of its entries, if each entry is multiplied by the masses
  of its two charged particles. A neutrino without mass stays without mass.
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

/-! ### Which numbers can be the same at every energy

The masses of the quarks and the numbers of their mixing change with the energy at which they are measured. So a rule
that gives a pure number for them has to say for which energy it holds, unless the number is the same at every energy.
Which numbers are? "Energy" means here the energy of the measurement, not an energy that is lowest somewhere, as in the
section before.

`A` is the table of the up-type quarks and `B` the table of the down-type quarks. The squares `A * Aᴴ` and `B * Bᴴ` hold
the squares of the masses, in units of the strength of the Higgs field, and the mixing. To first order (one loop) the
change of the tables with the energy is known from the literature, and the equations are put in here:
`dA/dt = (r A Aᴴ + s B Bᴴ + a) A` and `dB/dt = (r' B Bᴴ + s' A Aᴴ + b) B`, where `t` is the logarithm of the energy,
divided by `16 π²`. In the Standard Model `r = r' = 3/2` and `s = s' = -3/2`. With one Higgs field for each kind of
quark `r = r' = 3/2` and `s = s' = 1/2`, and with supersymmetry `r = r' = 3` and `s = s' = 1`.

These equations hold where all particles of the theory take part, so "every energy" means every energy above the masses
of all particles. In the Standard Model this is above about the mass of the top quark. Below it other equations hold,
and there the ratios of the masses within each kind and the mixing hardly change (textbook, not formalised).
-/

section PureNumbersAndEnergy

open Matrix Filter Topology

/-- How the table `A` changes with the energy, seen from the side of the left-handed pairs: `r A Aᴴ + s B Bᴴ + a`. The
first part comes from the quarks of the same kind, the second from those of the other kind, and the number `a` from
everything that treats the families alike, such as the forces. -/
def energyDrift {N : ℕ} (r s a : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (r : ℂ) • (A * Aᴴ) + (s : ℂ) • (B * Bᴴ) + (a : ℂ) • 1

/-- At `t` the tables `A` and `B` change with the energy by equations of first order with the numbers
`r, s, r', s', a, b`: every entry has there the derivative that `energyDrift` gives. -/
def RunsAt {N : ℕ} (r s r' s' a b : ℝ) (A B : ℝ → Matrix (Fin N) (Fin N) ℂ) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun u => A u i j) ((energyDrift r s a (A t) (B t) * A t) i j) t ∧
    HasDerivAt (fun u => B u i j) ((energyDrift r' s' b (B t) (A t) * B t) i j) t

/-- The sum of the fourth powers of the masses of one kind, divided by the square of the sum of their squares. Only the
ratios of these masses count. -/
noncomputable def massSpread {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (A * Aᴴ * (A * Aᴴ)).trace.re / (A * Aᴴ).trace.re ^ 2

/-- The trace of `A * Aᴴ * (B * Bᴴ)`, divided by the product of the traces of its two factors. Only the ratios of the
masses within each kind and the sizes of the entries of the mixing table count. -/
noncomputable def massOverlap {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (A * Aᴴ * (B * Bᴴ)).trace.re / ((A * Aᴴ).trace.re * (B * Bᴴ).trace.re)

/-- The tables `A'` and `B'` have the same ratios of masses within each kind and the same mixing as `A` and `B`: the
squares of the tables are the old ones up to one common turning `U` of the left-handed pairs and one factor for each
kind. -/
def SameRatiosAndMixing {N : ℕ} (A B A' B' : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∃ (U : Matrix (Fin N) (Fin N) ℂ) (x y : ℝ), U * Uᴴ = 1 ∧ x ≠ 0 ∧ y ≠ 0 ∧
    A' * A'ᴴ = (x : ℂ) • (U * (A * Aᴴ) * Uᴴ) ∧ B' * B'ᴴ = (y : ℂ) • (U * (B * Bᴴ) * Uᴴ)

private theorem square_weight_nonneg {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ (G * Gᴴ).trace.re := by
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply, Complex.re_sum, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (G i j)

private theorem drift_adjoint {N : ℕ} (r s a : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    (energyDrift r s a A B)ᴴ = energyDrift r s a A B := by
  have h : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x => by simp
  rw [energyDrift, conjTranspose_add, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_smul,
    self_adjoint_square, self_adjoint_square, conjTranspose_one, h, h, h]

/-- a part of the drift that is one number can be split off -/
private theorem drift_shift {N : ℕ} (r s a k : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    energyDrift r s (a - k) A B = energyDrift r s a A B - (k : ℂ) • 1 := by
  rw [energyDrift, energyDrift, Complex.ofReal_sub, sub_smul]
  abel

/-- the size of a change, read off from the drift -/
private theorem change_size {N : ℕ} (r s a : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ)
    (h1 : (energyDrift r s a A B * (A * Aᴴ)).trace.re = 0)
    (h2 : (energyDrift r s a A B * (A * Aᴴ * (A * Aᴴ))).trace.re = 0) :
    (energyDrift r s a A B * A * (energyDrift r s a A B * A)ᴴ).trace.re =
      s * (energyDrift r s a A B * (A * Aᴴ * (B * Bᴴ))).trace.re := by
  have e : energyDrift r s a A B * A * (energyDrift r s a A B * A)ᴴ =
      (r : ℂ) • (energyDrift r s a A B * (A * Aᴴ * (A * Aᴴ))) +
        (s : ℂ) • (energyDrift r s a A B * (A * Aᴴ * (B * Bᴴ))) + (a : ℂ) • (energyDrift r s a A B * (A * Aᴴ)) := by
    rw [conjTranspose_mul, drift_adjoint, Matrix.mul_assoc, ← Matrix.mul_assoc A Aᴴ]
    nth_rw 2 [energyDrift]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
  rw [e]
  simp only [trace_add, trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, h1, h2]
  ring

/-- five numbers that vanish leave no change at all -/
private theorem no_drift {N : ℕ} {r s r' s' a b : ℝ} (hs : 0 < s * s') {A B : Matrix (Fin N) (Fin N) ℂ}
    (h1 : (energyDrift r s a A B * (A * Aᴴ)).trace.re = 0)
    (h2 : (energyDrift r s a A B * (A * Aᴴ * (A * Aᴴ))).trace.re = 0)
    (h3 : (energyDrift r' s' b B A * (B * Bᴴ)).trace.re = 0)
    (h4 : (energyDrift r' s' b B A * (B * Bᴴ * (B * Bᴴ))).trace.re = 0)
    (h5 : (energyDrift r s a A B * (A * Aᴴ * (B * Bᴴ))).trace.re +
      (energyDrift r' s' b B A * (B * Bᴴ * (A * Aᴴ))).trace.re = 0) :
    energyDrift r s a A B * A = 0 ∧ energyDrift r' s' b B A * B = 0 := by
  have k1 := change_size r s a A B h1 h2
  have k2 := change_size r' s' b B A h3 h4
  have p1 := square_weight_nonneg (energyDrift r s a A B * A)
  have p2 := square_weight_nonneg (energyDrift r' s' b B A * B)
  have hsum : s' * (energyDrift r s a A B * A * (energyDrift r s a A B * A)ᴴ).trace.re +
      s * (energyDrift r' s' b B A * B * (energyDrift r' s' b B A * B)ᴴ).trace.re = 0 := by
    rw [k1, k2]
    linear_combination s * s' * h5
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hs with ⟨h6, h7⟩ | ⟨h6, h7⟩
  · exact ⟨zero_of_trace (by nlinarith [mul_nonneg h7.le p1, mul_nonneg h6.le p2]),
      zero_of_trace (by nlinarith [mul_nonneg h7.le p1, mul_nonneg h6.le p2])⟩
  · exact ⟨zero_of_trace (by nlinarith [mul_nonneg (neg_nonneg.2 h7.le) p1, mul_nonneg (neg_nonneg.2 h6.le) p2]),
      zero_of_trace (by nlinarith [mul_nonneg (neg_nonneg.2 h7.le) p1, mul_nonneg (neg_nonneg.2 h6.le) p2])⟩

private theorem entries_mul {N : ℕ} {F G : ℝ → Matrix (Fin N) (Fin N) ℂ} {F' G' : Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (hF : ∀ i j, HasDerivAt (fun u => F u i j) (F' i j) t) (hG : ∀ i j, HasDerivAt (fun u => G u i j) (G' i j) t)
    (i j : Fin N) : HasDerivAt (fun u => (F u * G u) i j) ((F' * G t + F t * G') i j) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) => (hF i k).mul (hG k j)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun u => mul_apply)).congr_deriv ?_
  rw [Matrix.add_apply, mul_apply, mul_apply, ← Finset.sum_add_distrib]

private theorem entries_adjoint {N : ℕ} {F : ℝ → Matrix (Fin N) (Fin N) ℂ} {F' : Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (hF : ∀ i j, HasDerivAt (fun u => F u i j) (F' i j) t) (i j : Fin N) :
    HasDerivAt (fun u => (F u)ᴴ i j) (F'ᴴ i j) t := by
  simpa only [conjTranspose_apply] using (hF j i).star

private theorem entries_trace {N : ℕ} {F : ℝ → Matrix (Fin N) (Fin N) ℂ} {F' : Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (hF : ∀ i j, HasDerivAt (fun u => F u i j) (F' i j) t) : HasDerivAt (fun u => (F u).trace.re) F'.trace.re t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) => hF i i
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

/-- how the square of a table runs -/
private theorem square_runs {N : ℕ} {F : ℝ → Matrix (Fin N) (Fin N) ℂ} {M : Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (hM : Mᴴ = M) (hF : ∀ i j, HasDerivAt (fun u => F u i j) ((M * F t) i j) t) (i j : Fin N) :
    HasDerivAt (fun u => (F u * (F u)ᴴ) i j) ((M * (F t * (F t)ᴴ) + F t * (F t)ᴴ * M) i j) t := by
  refine (entries_mul hF (entries_adjoint hF) i j).congr_deriv ?_
  rw [conjTranspose_mul, hM, Matrix.mul_assoc M, Matrix.mul_assoc (F t)]

private theorem drift_trace {N : ℕ} (k : ℝ) (D X : Matrix (Fin N) (Fin N) ℂ) :
    ((D - (k : ℂ) • 1) * X).trace.re = (D * X).trace.re - k * X.trace.re := by
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, smul_eq_mul, Complex.sub_re,
    Complex.re_ofReal_mul]

/-- a ratio that rests -/
private theorem resting_ratio {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t)
    (h0 : g t ≠ 0) (h : HasDerivAt (fun u => f u / g u) 0 t) : f' * g t = f t * g' := by
  have h1 := (hf.div hg h0).unique h
  rw [div_eq_zero_iff] at h1
  rcases h1 with h1 | h1
  · linarith
  · exact absurd h1 (pow_ne_zero 2 h0)

/-- how the square of the squares and the overlap run -/
private theorem product_trace {N : ℕ} {F G : ℝ → Matrix (Fin N) (Fin N) ℂ} {M M' : Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (hM : Mᴴ = M) (hM' : M'ᴴ = M') (hF : ∀ i j, HasDerivAt (fun u => F u i j) ((M * F t) i j) t)
    (hG : ∀ i j, HasDerivAt (fun u => G u i j) ((M' * G t) i j) t) :
    HasDerivAt (fun u => (F u * (F u)ᴴ * (G u * (G u)ᴴ)).trace.re)
      (2 * (M * (F t * (F t)ᴴ * (G t * (G t)ᴴ))).trace.re + 2 * (M' * (G t * (G t)ᴴ * (F t * (F t)ᴴ))).trace.re) t := by
  refine (entries_trace (entries_mul (square_runs hM hF) (square_runs hM' hG))).congr_deriv ?_
  have hP := self_adjoint_square (F t)
  have hQ := self_adjoint_square (G t)
  generalize F t * (F t)ᴴ = P at *
  generalize G t * (G t)ᴴ = Q at *
  have e1 : (P * M * Q).trace.re = (M * (P * Q)).trace.re := by
    rw [← re_trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, hP, hQ, hM, trace_mul_comm, Matrix.mul_assoc]
  have e2 : (P * (M' * Q)).trace.re = (M' * (Q * P)).trace.re := by rw [trace_mul_comm, Matrix.mul_assoc]
  have e3 : (P * (Q * M')).trace.re = (M' * (Q * P)).trace.re := by
    rw [← re_trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, hP, hQ, hM', Matrix.mul_assoc]
  rw [Matrix.add_mul, Matrix.mul_add, trace_add, trace_add, trace_add, Complex.add_re, Complex.add_re, Complex.add_re,
    Matrix.mul_assoc M, e1, e2, e3]
  ring

private theorem square_trace_runs {N : ℕ} {F : ℝ → Matrix (Fin N) (Fin N) ℂ} {M : Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (hM : Mᴴ = M) (hF : ∀ i j, HasDerivAt (fun u => F u i j) ((M * F t) i j) t) :
    HasDerivAt (fun u => (F u * (F u)ᴴ).trace.re) (2 * (M * (F t * (F t)ᴴ)).trace.re) t := by
  refine (entries_trace (square_runs hM hF)).congr_deriv ?_
  rw [trace_add, trace_mul_comm (F t * (F t)ᴴ) M, Complex.add_re]
  ring

/-- the number that takes the common change of one kind out of the drift -/
private theorem spread_rests {N : ℕ} {F : ℝ → Matrix (Fin N) (Fin N) ℂ} {M : Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (hM : Mᴴ = M) (hF : ∀ i j, HasDerivAt (fun u => F u i j) ((M * F t) i j) t)
    (h : HasDerivAt (fun u => massSpread (F u)) 0 t) : ∃ k : ℝ,
    ((M - (k : ℂ) • 1) * (F t * (F t)ᴴ)).trace.re = 0 ∧
      ((M - (k : ℂ) • 1) * (F t * (F t)ᴴ * (F t * (F t)ᴴ))).trace.re = 0 := by
  by_cases h0 : (F t * (F t)ᴴ).trace.re = 0
  · exact ⟨0, by rw [zero_of_trace h0]; simp⟩
  have h1 := square_trace_runs hM hF
  have h2 := product_trace hM hM hF hF
  have h3 := resting_ratio h2 (h1.pow 2) (by simpa using pow_ne_zero 2 h0) h
  refine ⟨(M * (F t * (F t)ᴴ)).trace.re / (F t * (F t)ᴴ).trace.re, ?_, ?_⟩
  · rw [drift_trace, div_mul_cancel₀ _ h0, sub_self]
  · rw [drift_trace, div_mul_eq_mul_div, sub_eq_zero, eq_div_iff h0]
    have h4 : (F t * (F t)ᴴ).trace.re * ((M * (F t * (F t)ᴴ * (F t * (F t)ᴴ))).trace.re * (F t * (F t)ᴴ).trace.re -
        (M * (F t * (F t)ᴴ)).trace.re * (F t * (F t)ᴴ * (F t * (F t)ᴴ)).trace.re) = 0 := by
      simp only [Pi.pow_apply] at h3
      push_cast at h3
      linear_combination h3 / 4
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left h0)

/-- where the three numbers rest, the drift of each table is one number -/
private theorem resting_drift {N : ℕ} {r s r' s' a b t : ℝ} (hs : 0 < s * s') {A B : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (h : RunsAt r s r' s' a b A B t) (h1 : HasDerivAt (fun u => massSpread (A u)) 0 t)
    (h2 : HasDerivAt (fun u => massSpread (B u)) 0 t) (h3 : HasDerivAt (fun u => massOverlap (A u) (B u)) 0 t) :
    ∃ a' b' : ℝ, energyDrift r s a' (A t) (B t) * A t = 0 ∧ energyDrift r' s' b' (B t) (A t) * B t = 0 := by
  have hM := drift_adjoint r s a (A t) (B t)
  have hM' := drift_adjoint r' s' b (B t) (A t)
  have hA := fun i j => (h i j).1
  have hB := fun i j => (h i j).2
  obtain ⟨k, k1, k2⟩ := spread_rests hM hA h1
  obtain ⟨l, l1, l2⟩ := spread_rests hM' hB h2
  refine ⟨a - k, b - l, no_drift hs ?_ ?_ ?_ ?_ ?_⟩
  · rwa [drift_shift]
  · rwa [drift_shift]
  · rwa [drift_shift]
  · rwa [drift_shift]
  rw [drift_shift, drift_shift]
  by_cases p0 : (A t * (A t)ᴴ).trace.re = 0
  · rw [zero_of_trace p0]; simp
  by_cases q0 : (B t * (B t)ᴴ).trace.re = 0
  · rw [zero_of_trace q0]; simp
  have h4 := resting_ratio (product_trace hM hM' hA hB) ((square_trace_runs hM hA).mul (square_trace_runs hM' hB))
    (mul_ne_zero p0 q0) h3
  rw [drift_trace] at k1 l1
  rw [drift_trace, drift_trace, ← re_trace_conjTranspose (B t * (B t)ᴴ * (A t * (A t)ᴴ)),
    conjTranspose_mul (B t * (B t)ᴴ), self_adjoint_square, self_adjoint_square]
  refine mul_left_cancel₀ (mul_ne_zero p0 q0) ?_
  simp only [Pi.mul_apply] at h4
  linear_combination h4 / 2 + (A t * (A t)ᴴ * (B t * (B t)ᴴ)).trace.re * ((B t * (B t)ᴴ).trace.re * k1 +
    (A t * (A t)ᴴ).trace.re * l1)

/-- **At an energy above the masses of all particles three certain numbers made of the quarks' mass ratios and their
mixing cannot all stand still if the quarks mix, to first order in the Standard Model, with one Higgs field for each
kind of quark or with supersymmetry.** The three are `massSpread` of both kinds and `massOverlap`, and to stand still
means that the derivative is zero. What these theories have in common is the demand `s * s' > 0`: the two kinds of
quarks act on each other with the same sign. The quarks do not mix exactly if `A * Aᴴ` and `B * Bᴴ` commute (textbook,
not formalised). The statement is about the three numbers together, not about each alone. -/
theorem three_numbers_cannot_all_rest {N : ℕ} {r s r' s' a b t : ℝ} (hs : 0 < s * s')
    {A B : ℝ → Matrix (Fin N) (Fin N) ℂ} (h : RunsAt r s r' s' a b A B t)
    (h1 : HasDerivAt (fun u => massSpread (A u)) 0 t) (h2 : HasDerivAt (fun u => massSpread (B u)) 0 t)
    (h3 : HasDerivAt (fun u => massOverlap (A u) (B u)) 0 t) :
    A t * (A t)ᴴ * (B t * (B t)ᴴ) = B t * (B t)ᴴ * (A t * (A t)ᴴ) := by
  obtain ⟨a', b', h4, -⟩ := resting_drift hs h h1 h2 h3
  have h5 : energyDrift r s a' (A t) (B t) * (A t * (A t)ᴴ) = 0 := by rw [← Matrix.mul_assoc, h4, Matrix.zero_mul]
  have h6 := congrArg conjTranspose h5
  rw [conjTranspose_mul, drift_adjoint, self_adjoint_square, conjTranspose_zero, ← h5] at h6
  simp only [energyDrift, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul] at h6
  exact smul_right_injective _ (by exact_mod_cast (left_ne_zero_of_mul hs.ne') : (s : ℂ) ≠ 0)
    (add_left_cancel (add_right_cancel h6))

private theorem spread_same {N : ℕ} {A A' U : Matrix (Fin N) (Fin N) ℂ} {x : ℝ} (hx : x ≠ 0) (hU : U * Uᴴ = 1)
    (h : A' * A'ᴴ = (x : ℂ) • (U * (A * Aᴴ) * Uᴴ)) : massSpread A' = massSpread A := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  have e1 : (A' * A'ᴴ).trace.re = x * (A * Aᴴ).trace.re := by
    rw [h, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  have e2 : (A' * A'ᴴ * (A' * A'ᴴ)).trace.re = x ^ 2 * (A * Aᴴ * (A * Aᴴ)).trace.re := by
    have e3 : U * (A * Aᴴ) * Uᴴ * (U * (A * Aᴴ) * Uᴴ) = U * (A * Aᴴ * (A * Aᴴ)) * Uᴴ := by
      rw [Matrix.mul_assoc (U * (A * Aᴴ)), Matrix.mul_assoc U (A * Aᴴ) Uᴴ, ← Matrix.mul_assoc Uᴴ, hU', Matrix.one_mul]
      simp only [Matrix.mul_assoc]
    rw [h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, e3, trace_smul, smul_eq_mul, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul, trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul, pow_two]
  rw [massSpread, massSpread, e1, e2, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hx)]

private theorem overlap_same {N : ℕ} {A A' B B' U : Matrix (Fin N) (Fin N) ℂ} {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hU : U * Uᴴ = 1) (h : A' * A'ᴴ = (x : ℂ) • (U * (A * Aᴴ) * Uᴴ))
    (h' : B' * B'ᴴ = (y : ℂ) • (U * (B * Bᴴ) * Uᴴ)) : massOverlap A' B' = massOverlap A B := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  have e0 : ∀ (z : ℝ) (X : Matrix (Fin N) (Fin N) ℂ), ((z : ℂ) • (U * X * Uᴴ)).trace.re = z * X.trace.re := by
    intro z X
    rw [trace_smul, smul_eq_mul, Complex.re_ofReal_mul, trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  have e1 : (A' * A'ᴴ * (B' * B'ᴴ)).trace.re = x * y * (A * Aᴴ * (B * Bᴴ)).trace.re := by
    have e3 : U * (A * Aᴴ) * Uᴴ * (U * (B * Bᴴ) * Uᴴ) = U * (A * Aᴴ * (B * Bᴴ)) * Uᴴ := by
      rw [Matrix.mul_assoc (U * (A * Aᴴ)), Matrix.mul_assoc U (B * Bᴴ) Uᴴ, ← Matrix.mul_assoc Uᴴ, hU', Matrix.one_mul]
      simp only [Matrix.mul_assoc]
    rw [h, h', Matrix.smul_mul, Matrix.mul_smul, smul_smul, e3, ← Complex.ofReal_mul, e0]
  rw [massOverlap, massOverlap, e1, h, h', e0, e0, mul_mul_mul_comm, mul_div_mul_left _ _ (mul_ne_zero hx hy)]

/-- **As long as the quarks mix, the ratios of their masses and the numbers of their mixing cannot all stay the same
when the energy changes above the masses of all particles, to first order in the Standard Model, with one Higgs field
for each kind of quark or with supersymmetry.** The ratios are those within each kind of quark. So a rule that gives all
of them as pure numbers has to say for which energy it holds. The demand on the equations is again `s * s' > 0`. -/
theorem steady_ratios_forbid_mixing {N : ℕ} {r s r' s' a b t : ℝ} (hs : 0 < s * s')
    {A B : ℝ → Matrix (Fin N) (Fin N) ℂ} (h : RunsAt r s r' s' a b A B t)
    (hk : ∀ᶠ u in 𝓝 t, SameRatiosAndMixing (A t) (B t) (A u) (B u)) :
    A t * (A t)ᴴ * (B t * (B t)ᴴ) = B t * (B t)ᴴ * (A t * (A t)ᴴ) := by
  refine three_numbers_cannot_all_rest hs h ?_ ?_ ?_
  · exact (hasDerivAt_const t (massSpread (A t))).congr_of_eventuallyEq
      (hk.mono fun u ⟨U, x, y, hU, hx, _, h1, _⟩ => spread_same hx hU h1)
  · exact (hasDerivAt_const t (massSpread (B t))).congr_of_eventuallyEq
      (hk.mono fun u ⟨U, x, y, hU, _, hy, _, h2⟩ => spread_same hy hU h2)
  · exact (hasDerivAt_const t (massOverlap (A t) (B t))).congr_of_eventuallyEq
      (hk.mono fun u ⟨U, x, y, hU, hx, hy, h1, h2⟩ => overlap_same hx hy hU h1 h2)

/-- **In the Standard Model, to first order and above the masses of all particles, the ratios of the quarks' masses and
their mixing can all stand still at an energy only if the squares of the two masses of a family differ by the same
amount in all families without a massless quark.** Here `s = s' = -r`. A family is a vector `v` on which the squares of
both tables are numbers, `p` for the up-type and `q` for the down-type quark. In nature these differences are far from
equal. -/
theorem rest_needs_equal_gaps {N : ℕ} {r a b t : ℝ} (hr : r ≠ 0) {A B : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (h : RunsAt r (-r) r (-r) a b A B t) (h1 : HasDerivAt (fun u => massSpread (A u)) 0 t)
    (h2 : HasDerivAt (fun u => massSpread (B u)) 0 t) (h3 : HasDerivAt (fun u => massOverlap (A u) (B u)) 0 t) :
    ∃ x y : ℝ, ∀ (p q : ℝ) (v : Fin N → ℂ), v ≠ 0 → (A t * (A t)ᴴ) *ᵥ v = (p : ℂ) • v →
      (B t * (B t)ᴴ) *ᵥ v = (q : ℂ) • v → (p ≠ 0 → p - q = x) ∧ (q ≠ 0 → q - p = y) := by
  have hs : 0 < -r * -r := by rw [neg_mul_neg]; exact mul_self_pos.2 hr
  obtain ⟨a', b', h4, h5⟩ := resting_drift hs h h1 h2 h3
  have one : ∀ (F G : Matrix (Fin N) (Fin N) ℂ) (z p q : ℝ) (v : Fin N → ℂ), v ≠ 0 →
      energyDrift r (-r) z F G * F = 0 → (F * Fᴴ) *ᵥ v = (p : ℂ) • v → (G * Gᴴ) *ᵥ v = (q : ℂ) • v → p ≠ 0 →
      p - q = -z / r := by
    intro F G z p q v hv hF hp hq hp0
    have h6 : (energyDrift r (-r) z F G * (F * Fᴴ)) *ᵥ v = 0 := by
      rw [← Matrix.mul_assoc, hF, Matrix.zero_mul, Matrix.zero_mulVec]
    rw [← Matrix.mulVec_mulVec, hp, Matrix.mulVec_smul, energyDrift, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hp, hq, Matrix.one_mulVec, smul_smul, smul_smul,
      ← add_smul, ← add_smul, smul_smul] at h6
    have h7 : p * (r * p + -r * q + z) = 0 := by exact_mod_cast (smul_eq_zero.1 h6).resolve_right hv
    rw [eq_div_iff hr]
    linarith [(mul_eq_zero.1 h7).resolve_left hp0]
  exact ⟨-a' / r, -b' / r, fun p q v hv hp hq => ⟨one _ _ a' p q v hv h4 hp hq, one _ _ b' q p v hv h5 hq hp⟩⟩

/-- **If the squares of the two masses of a family differ by the same amount in all families and the quarks do not mix,
their mass ratios and their mixing can all stand still at one energy, to first order in the Standard Model.** The curves
`A` and `B` pass at `t = 0` through the diagonal tables with the entries `m i` and `n i`, they have there the
derivatives that the equations demand, and on them all ratios and the mixing stay the same. Nothing is said about other
energies. -/
theorem equal_gaps_can_rest {N : ℕ} (r a b x : ℝ) {m n : Fin N → ℝ} (h : ∀ i, m i ^ 2 - n i ^ 2 = x) :
    ∃ A B : ℝ → Matrix (Fin N) (Fin N) ℂ, A 0 = diagonal (fun i => (m i : ℂ)) ∧ B 0 = diagonal (fun i => (n i : ℂ)) ∧
      RunsAt r (-r) r (-r) a b A B 0 ∧ ∀ u, SameRatiosAndMixing (A 0) (B 0) (A u) (B u) := by
  have hd : ∀ (c : ℝ) (k : Fin N → ℝ) (i j : Fin N), HasDerivAt
      (fun u : ℝ => (((Real.exp (c * u) : ℝ) : ℂ) • diagonal (fun i => (k i : ℂ))) i j)
      (((c : ℂ) • diagonal (fun i => (k i : ℂ))) i j) 0 := by
    intro c k i j
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (c * u)) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).exp
    simpa only [Matrix.smul_apply, smul_eq_mul] using
      h1.ofReal_comp.mul_const (diagonal (fun i => (k i : ℂ)) i j)
  have hsq : ∀ (c : ℝ) (k : Fin N → ℝ), ((c : ℂ) • diagonal (fun i => (k i : ℂ))) *
      ((c : ℂ) • diagonal (fun i => (k i : ℂ)))ᴴ =
      ((c ^ 2 : ℝ) : ℂ) • (1 * (diagonal (fun i => (k i : ℂ)) * (diagonal (fun i => (k i : ℂ)))ᴴ) *
        (1 : Matrix (Fin N) (Fin N) ℂ)ᴴ) := by
    intro c k
    have h1 : star (c : ℂ) = (c : ℂ) := by simp
    rw [conjTranspose_smul, h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one, pow_two, Complex.ofReal_mul]
  have drift : ∀ (z w : ℝ) (k l : Fin N → ℝ), (∀ i, k i ^ 2 - l i ^ 2 = w) →
      energyDrift r (-r) z (diagonal (fun i => (k i : ℂ))) (diagonal (fun i => (l i : ℂ))) =
        ((r * w + z : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    intro z w k l hkl
    have h1 : ∀ k : Fin N → ℝ, diagonal (fun i => (k i : ℂ)) * (diagonal (fun i => (k i : ℂ)))ᴴ =
        diagonal (fun i => ((k i ^ 2 : ℝ) : ℂ)) := by
      intro k
      rw [diagonal_conjTranspose, diagonal_mul_diagonal]
      congr 1
      funext i
      simp [pow_two]
    rw [energyDrift, h1, h1]
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq, one_apply_eq, smul_eq_mul, mul_one]
      rw [← hkl i]
      push_cast
      ring
    · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
  refine ⟨fun u => ((Real.exp ((r * x + a) * u) : ℝ) : ℂ) • diagonal (fun i => (m i : ℂ)),
    fun u => ((Real.exp ((r * -x + b) * u) : ℝ) : ℂ) • diagonal (fun i => (n i : ℂ)), by simp, by simp, ?_, ?_⟩
  · intro i j
    refine ⟨(hd _ m i j).congr_deriv ?_, (hd _ n i j).congr_deriv ?_⟩
    · simp only [mul_zero, Real.exp_zero, Complex.ofReal_one, one_smul]
      rw [drift a x m n h, Matrix.smul_mul, Matrix.one_mul]
    · simp only [mul_zero, Real.exp_zero, Complex.ofReal_one, one_smul]
      rw [drift b (-x) n m (fun i => by linarith [h i]), Matrix.smul_mul, Matrix.one_mul]
  · intro u
    refine ⟨1, Real.exp ((r * x + a) * u) ^ 2, Real.exp ((r * -x + b) * u) ^ 2, by simp, by positivity, by positivity,
      ?_, ?_⟩
    · simp only [mul_zero, Real.exp_zero, Complex.ofReal_one, one_smul]
      exact hsq _ _
    · simp only [mul_zero, Real.exp_zero, Complex.ofReal_one, one_smul]
      exact hsq _ _

/-- All strengths stand still at the same energy in the equations of first order of the Standard Model: the right-hand
sides for the three forces `g`, for the four tables `F` (up-type quarks, down-type quarks, neutrinos, electrons) and for
the self-coupling `l` of the Higgs field are zero. The neutrinos get their masses here in the same way as the quarks. A
quark counts three times in the sums because of its three colours. The other numbers are the coefficients of the
equations and can be anything here. -/
def OneLoopAtRest {N : ℕ} (r : ℝ) (h : Fin 3 → ℝ) (c : Fin 4 → Fin 3 → ℝ) (w k : ℝ) (e : Fin 3 → ℝ)
    (f : Fin 3 → Fin 3 → ℝ) (y : Fin 4 → ℝ) (g : Fin 3 → ℝ) (F : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (l : ℝ) : Prop :=
  (∀ i, h i * g i ^ 3 = 0) ∧
    (∀ i, energyDrift r (-r) ((∑ j, ![3, 3, 1, 1] j * (F j * (F j)ᴴ).trace.re) - ∑ j, c i j * g j ^ 2) (F i)
      (F (![1, 0, 3, 2] i)) * F i = 0) ∧
    w * l ^ 2 + l * (k * (∑ j, ![3, 3, 1, 1] j * (F j * (F j)ᴴ).trace.re) + ∑ i, e i * g i ^ 2) +
      (∑ i, ∑ j, f i j * (g i ^ 2 * g j ^ 2)) + ∑ i, y i * (F i * (F i)ᴴ * (F i * (F i)ᴴ)).trace.re = 0

/-- **In the equations of first order of the Standard Model the strengths of the forces, the tables of masses and the
self-coupling of the Higgs field all stand still at the same energy only if all of them are zero.** The neutrinos get
their masses here in the same way as the quarks. The demands on the coefficients are that `r` is positive and that the
numbers `h i` of the forces and `w` of the self-coupling are not zero. In the Standard Model `r` is `3/2`, and the `h i`
are `41/10`, `-19/6` and `-7`. -/
theorem one_loop_rests_only_when_empty {N : ℕ} {r : ℝ} (hr : 0 < r) {h : Fin 3 → ℝ} (hh : ∀ i, h i ≠ 0)
    {c : Fin 4 → Fin 3 → ℝ} {w k : ℝ} (hw : w ≠ 0) {e : Fin 3 → ℝ} {f : Fin 3 → Fin 3 → ℝ} {y : Fin 4 → ℝ}
    {g : Fin 3 → ℝ} {F : Fin 4 → Matrix (Fin N) (Fin N) ℂ} {l : ℝ} (h0 : OneLoopAtRest r h c w k e f y g F l) :
    g = 0 ∧ F = 0 ∧ l = 0 := by
  obtain ⟨h1, h2, h3⟩ := h0
  have hg : ∀ i, g i = 0 := fun i => pow_eq_zero_iff three_ne_zero |>.1 ((mul_eq_zero.1 (h1 i)).resolve_left (hh i))
  simp only [hg, zero_pow two_ne_zero, mul_zero, Finset.sum_const_zero, sub_zero, add_zero] at h2 h3
  set T := ∑ j, ![3, 3, 1, 1] j * (F j * (F j)ᴴ).trace.re with hT
  have hp : ∀ i, 0 ≤ (F i * (F i)ᴴ).trace.re := fun i => square_weight_nonneg (F i)
  -- the two tables of a pair together
  have pair : ∀ X Y : Matrix (Fin N) (Fin N) ℂ, energyDrift r (-r) T X Y * X = 0 → energyDrift r (-r) T Y X * Y = 0 →
      T * ((X * Xᴴ).trace.re + (Y * Yᴴ).trace.re) ≤ 0 := by
    intro X Y hX hY
    have tr : ∀ X Y : Matrix (Fin N) (Fin N) ℂ, energyDrift r (-r) T X Y * X = 0 →
        r * (X * Xᴴ * (X * Xᴴ)).trace.re - r * (Y * Yᴴ * (X * Xᴴ)).trace.re + T * (X * Xᴴ).trace.re = 0 := by
      intro X Y hX
      have h4 : (energyDrift r (-r) T X Y * (X * Xᴴ)).trace.re = 0 := by
        rw [← Matrix.mul_assoc, hX, Matrix.zero_mul, trace_zero, Complex.zero_re]
      rw [energyDrift] at h4
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, trace_add, trace_smul, smul_eq_mul, Complex.add_re,
        Complex.re_ofReal_mul] at h4
      linarith
    have h4 := tr X Y hX
    have h5 := tr Y X hY
    have h6 := square_weight_nonneg (X * Xᴴ - Y * Yᴴ)
    rw [conjTranspose_sub, self_adjoint_square, self_adjoint_square] at h6
    simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub, Complex.sub_re] at h6
    have h7 := mul_nonneg hr.le h6
    linarith
  have h4 := pair (F 0) (F 1) (h2 0) (h2 1)
  have h5 := pair (F 2) (F 3) (h2 2) (h2 3)
  have hsum : T = 3 * (F 0 * (F 0)ᴴ).trace.re + 3 * (F 1 * (F 1)ᴴ).trace.re + (F 2 * (F 2)ᴴ).trace.re +
      (F 3 * (F 3)ᴴ).trace.re := by
    rw [hT, Fin.sum_univ_four]
    simp
  have hT0 : T = 0 := by
    have h6 : T * T ≤ 0 := by
      nth_rw 2 [hsum]
      nlinarith
    exact mul_self_eq_zero.1 (le_antisymm h6 (mul_self_nonneg T))
  have hF : ∀ i, F i = 0 := by
    have := hp 0
    have := hp 1
    have := hp 2
    have := hp 3
    intro i
    refine zero_of_trace ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  refine ⟨funext hg, funext hF, ?_⟩
  simp only [hT0, hF, mul_zero, add_zero, Matrix.zero_mul, trace_zero, Complex.zero_re, Finset.sum_const_zero] at h3
  exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h3).resolve_left hw)

/-- **In the Standard Model the product `Aᴴ * B` of the two tables of the quarks only gets a common positive factor when
the energy changes, to first order.** Here `s = s' = -r`, and the numbers `a` and `b` may change with the energy in any
continuous way. The equations have to hold at all energies between the two. -/
theorem product_table_only_scales {N : ℕ} {r t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {a b : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc t₀ t₁)) (hb : ContinuousOn b (Set.Icc t₀ t₁)) {A B : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ t ∈ Set.Icc t₀ t₁, RunsAt r (-r) r (-r) (a t) (b t) A B t) :
    ∃ f : ℝ, 0 < f ∧ (A t₁)ᴴ * B t₁ = (f : ℂ) • ((A t₀)ᴴ * B t₀) := by
  have hc : Continuous (Set.IccExtend ht ((Set.Icc t₀ t₁).domRestrict fun u => a u + b u)) :=
    ((ha.add hb).domRestrict).Icc_extend'
  set H := Set.IccExtend ht ((Set.Icc t₀ t₁).domRestrict fun u => a u + b u)
  have hH : ∀ u ∈ Set.Icc t₀ t₁, H u = a u + b u := fun u hu => Set.IccExtend_of_mem ht _ hu
  have hI : ∀ u, HasDerivAt (fun u => ∫ x in t₀..u, H x) (H u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _)
      hc.continuousAt
  have hC : ∀ u ∈ Set.Icc t₀ t₁, ∀ i j, HasDerivAt (fun u => ((A u)ᴴ * B u) i j)
      (((a u + b u : ℝ) : ℂ) * ((A u)ᴴ * B u) i j) u := fun u hu i j => by
    refine (entries_mul (entries_adjoint fun i j => (h u hu i j).1) (fun i j => (h u hu i j).2) i j).congr_deriv ?_
    have e : energyDrift r (-r) (a u) (A u) (B u) + energyDrift r (-r) (b u) (B u) (A u) =
        ((a u + b u : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      rw [energyDrift, energyDrift]
      push_cast
      rw [add_smul, neg_smul, neg_smul]
      abel
    rw [conjTranspose_mul, drift_adjoint, Matrix.mul_assoc, ← Matrix.mul_add, ← Matrix.add_mul, e, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  refine ⟨Real.exp (∫ x in t₀..t₁, H x), Real.exp_pos _, ?_⟩
  ext i j
  have hd : ∀ u ∈ Set.Icc t₀ t₁, HasDerivWithinAt
      (fun u => ((Real.exp (-∫ x in t₀..u, H x) : ℝ) : ℂ) * ((A u)ᴴ * B u) i j) 0 (Set.Icc t₀ t₁) u := fun u hu => by
    have h1 := (hI u).neg.exp.ofReal_comp.mul (hC u hu i j)
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    rw [← hH u hu]
    push_cast
    ring
  have h2 := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_hasDerivWithin_le hd (C := 0) (fun u _ => by simp)
    (Set.left_mem_Icc.2 ht) (Set.right_mem_Icc.2 ht)
  rw [zero_mul] at h2
  have h3 := sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul] at h3
  rw [Matrix.smul_apply, smul_eq_mul, ← h3, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, Complex.ofReal_one, one_mul]

/-- **In the Standard Model the values of the product of the squares of the quarks' two tables keep their ratios when
the energy changes, to first order.** The values are the zeros of the characteristic polynomial of `A * Aᴴ * (B * Bᴴ)`.
At another energy this polynomial is the one of the old product times one positive number `f`. In print since 2010
(Harrison, Krishnan and Scott). -/
theorem product_keeps_its_ratios {N : ℕ} {r t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {a b : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc t₀ t₁)) (hb : ContinuousOn b (Set.Icc t₀ t₁)) {A B : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ t ∈ Set.Icc t₀ t₁, RunsAt r (-r) r (-r) (a t) (b t) A B t) :
    ∃ f : ℝ, 0 < f ∧ (A t₁ * (A t₁)ᴴ * (B t₁ * (B t₁)ᴴ)).charpoly =
      ((f : ℂ) • (A t₀ * (A t₀)ᴴ * (B t₀ * (B t₀)ᴴ))).charpoly := by
  obtain ⟨f, hf, h1⟩ := product_table_only_scales ht ha hb h
  have turn : ∀ X Y : Matrix (Fin N) (Fin N) ℂ, X * Xᴴ * (Y * Yᴴ) = X * (Xᴴ * Y * Yᴴ) := fun X Y => by
    simp only [Matrix.mul_assoc]
  have turn' : ∀ X Y : Matrix (Fin N) (Fin N) ℂ, Xᴴ * Y * Yᴴ * X = Xᴴ * Y * (Xᴴ * Y)ᴴ := fun X Y => by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  refine ⟨f ^ 2, by positivity, ?_⟩
  have hstar : star (f : ℂ) = (f : ℂ) := by simp
  have e : ∀ C : Matrix (Fin N) (Fin N) ℂ, ((f : ℂ) • C) * ((f : ℂ) • C)ᴴ = ((f ^ 2 : ℝ) : ℂ) • (C * Cᴴ) := fun C => by
    rw [conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two, Complex.ofReal_mul]
  rw [turn, Matrix.charpoly_mul_comm, turn', h1, e, ← turn', ← Matrix.smul_mul, Matrix.charpoly_mul_comm,
    Matrix.mul_smul, ← turn]

/-- The tables of the up-type and of the down-type quarks for `N` families, as two lists of `N * N` numbers. -/
abbrev QuarkTables (N : ℕ) : Type := (Fin N → Fin N → ℂ) × (Fin N → Fin N → ℂ)

/-- The world with the tables `A` and `B`. -/
def tablePoint {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) : QuarkTables N := (A, B)

/-- A law for the change of the two tables with the energy. It may contain the strengths of the three forces and the
contribution of the electrons and the neutrinos. -/
abbrev EnergyLaw (N : ℕ) : Type :=
  (Fin 3 → ℝ) → ℝ → (ℝ → Matrix (Fin N) (Fin N) ℂ) → (ℝ → Matrix (Fin N) (Fin N) ℂ) → ℝ → Prop

/-- At `t` the tables of the quarks change with the energy by the equations of first order of the Standard Model. The
strengths of the three forces are `g 0`, `g 1` and `g 2`, the first one normalised so that its square is `5/3` times the
usual one. The number `e` is the contribution of the electrons and the neutrinos. The coefficients are those of Luo and
Xiao (2002), eqs. (3) to (9). -/
def StandardModelRuns {N : ℕ} (g : Fin 3 → ℝ) (e : ℝ) (A B : ℝ → Matrix (Fin N) (Fin N) ℂ) (t : ℝ) : Prop :=
  RunsAt (3 / 2) (-(3 / 2)) (3 / 2) (-(3 / 2))
    (3 * (A t * (A t)ᴴ).trace.re + 3 * (B t * (B t)ᴴ).trace.re + e -
      (17 / 20 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2))
    (3 * (A t * (A t)ᴴ).trace.re + 3 * (B t * (B t)ᴴ).trace.re + e -
      (1 / 4 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2)) A B t

/-- The number `f`, made of the two tables of the quarks, is the same at every energy on the set `W` of worlds, if the
tables change with the energy by the law `R`. The set is open, and `f` has there continuous second derivatives. A
turning of the left-handed pairs and of the right-handed quarks of both kinds does not change `f`, so it is made of
masses and mixings. And wherever the tables change by the law, `f` has the derivative zero, for all positive strengths
of the three forces and for every contribution `e` of the electrons and neutrinos that is not negative. -/
structure SteadyNumber {N : ℕ} (R : EnergyLaw N) (W : Set (QuarkTables N)) (f : QuarkTables N → ℝ) : Prop where
  worlds_open : IsOpen W
  smooth : ContDiffOn ℝ 2 f W
  turned : ∀ A B U V V' : Matrix (Fin N) (Fin N) ℂ, tablePoint A B ∈ W → U * Uᴴ = 1 → V * Vᴴ = 1 → V' * V'ᴴ = 1 →
    f (tablePoint (U * A * V) (U * B * V')) = f (tablePoint A B)
  steady : ∀ (A B : ℝ → Matrix (Fin N) (Fin N) ℂ) (g : Fin 3 → ℝ) (e t : ℝ), (∀ i, 0 < g i) → 0 ≤ e →
    tablePoint (A t) (B t) ∈ W → R g e A B t → HasDerivAt (fun u => f (tablePoint (A u) (B u))) 0 t

/-- where a number rests along one field, its second derivative is known -/
private theorem field_rests {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {W : Set E}
    (hW : IsOpen W) {x v x' : E} (hx : x ∈ W) (hd : DifferentiableAt ℝ (fderiv ℝ f) x) {X : E → E}
    (hX : ∀ y ∈ W, fderiv ℝ f y (X y) = 0) (h : HasDerivAt (fun t : ℝ => X (x + t • v)) x' 0) :
    fderiv ℝ (fderiv ℝ f) x v (X x) + fderiv ℝ f x x' = 0 := by
  have line : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul, id] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h0 : x + (0 : ℝ) • v = x := by rw [zero_smul, add_zero]
  have h4 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • v) := by
    rw [h0]
    exact hd.hasFDerivAt
  have h5 : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v)) (fderiv ℝ (fderiv ℝ f) x v) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) h4 line
  have h6 := h5.clm_apply h
  have h7 : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ W := by
    refine line.continuousAt.eventually_mem ?_
    rw [h0]
    exact hW.mem_nhds hx
  have h8 : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v) (X (x + t • v))) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (h7.mono fun t ht => hX _ ht)
  have h9 := h6.unique h8
  rwa [h0] at h9

/-- two fields along which a smooth number rests: it also rests along their bracket -/
private theorem bracket_rests {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {W : Set E}
    (hW : IsOpen W) (hf : ContDiffOn ℝ 2 f W) {X Y : E → E} (hX : ∀ x ∈ W, fderiv ℝ f x (X x) = 0)
    (hY : ∀ x ∈ W, fderiv ℝ f x (Y x) = 0) {x : E} (hx : x ∈ W) {x' y' : E}
    (h1 : HasDerivAt (fun t : ℝ => X (x + t • Y x)) x' 0) (h2 : HasDerivAt (fun t : ℝ => Y (x + t • X x)) y' 0) :
    fderiv ℝ f x (x' - y') = 0 := by
  have hfx : ContDiffAt ℝ 2 f x := (hf x hx).contDiffAt (hW.mem_nhds hx)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hfx.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have k1 := field_rests hW hx hd hX h1
  have k2 := field_rests hW hx hd hY h2
  have k3 : fderiv ℝ (fderiv ℝ f) x (Y x) (X x) = fderiv ℝ (fderiv ℝ f) x (X x) (Y x) :=
    hfx.isSymmSndFDerivAt (by simp) _ _
  rw [map_sub]
  linarith

/-- how a smooth number changes along a path of worlds -/
private theorem number_changes {N : ℕ} {R : EnergyLaw N} {W : Set (QuarkTables N)} {f : QuarkTables N → ℝ}
    (hf : SteadyNumber R W f)
    {F G : ℝ → Matrix (Fin N) (Fin N) ℂ} {F' G' : Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (hF : ∀ i j, HasDerivAt (fun u => F u i j) (F' i j) t) (hG : ∀ i j, HasDerivAt (fun u => G u i j) (G' i j) t)
    (h : tablePoint (F t) (G t) ∈ W) : HasDerivAt (fun u => f (tablePoint (F u) (G u)))
      (fderiv ℝ f (tablePoint (F t) (G t)) (tablePoint F' G')) t := by
  have hd : HasFDerivAt f (fderiv ℝ f (tablePoint (F t) (G t))) (tablePoint (F t) (G t)) :=
    (((hf.smooth _ h).contDiffAt (hf.worlds_open.mem_nhds h)).differentiableAt (by norm_num)).hasFDerivAt
  have hc : HasDerivAt (fun u => tablePoint (F u) (G u)) (tablePoint F' G') t :=
    (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hF i j).prodMk
      (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hG i j)
  exact HasFDerivAt.comp_hasDerivAt t hd hc

private theorem point_add {N : ℕ} (A B A' B' : Matrix (Fin N) (Fin N) ℂ) :
    tablePoint (A + A') (B + B') = tablePoint A B + tablePoint A' B' := rfl

private theorem point_smul {N : ℕ} (c : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    tablePoint (c • A) (c • B) = c • tablePoint A B := rfl

/-- the moves `A ↦ X A`, `B ↦ - Xᴴ B` along which a number rests: they leave the product table `Aᴴ B` alone -/
private def quietMoves {N : ℕ} (f : QuarkTables N → ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    Submodule ℝ (Matrix (Fin N) (Fin N) ℂ) where
  carrier := {X | fderiv ℝ f (tablePoint A B) (tablePoint (X * A) (-(Xᴴ * B))) = 0}
  add_mem' := by
    intro X Y hX hY
    rw [Set.mem_ofPred_eq] at *
    rw [Matrix.add_mul, conjTranspose_add, Matrix.add_mul, neg_add, point_add, map_add, hX, hY, add_zero]
  zero_mem' := by
    rw [Set.mem_ofPred_eq, Matrix.zero_mul, conjTranspose_zero, Matrix.zero_mul, neg_zero]
    exact map_zero _
  smul_mem' := by
    intro c X hX
    rw [Set.mem_ofPred_eq] at *
    rw [Matrix.smul_mul, conjTranspose_smul, star_trivial, Matrix.smul_mul, ← smul_neg, point_smul, map_smul, hX,
      smul_zero]

private theorem straight_line {N : ℕ} (A V : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    HasDerivAt (fun u : ℝ => (A + u • V) i j) (V i j) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const (V i j)).const_add (A i j)
  simpa only [one_smul, id, Matrix.add_apply, Matrix.smul_apply] using h

/-- what "the same for all strengths" says to first order -/
private theorem steady_parts {N : ℕ} {W : Set (QuarkTables N)} {f : QuarkTables N → ℝ}
    (hf : SteadyNumber StandardModelRuns W f)
    {A B : Matrix (Fin N) (Fin N) ℂ} (h : tablePoint A B ∈ W) :
    fderiv ℝ f (tablePoint A B) (tablePoint A 0) = 0 ∧ fderiv ℝ f (tablePoint A B) (tablePoint 0 B) = 0 ∧
      A * Aᴴ - B * Bᴴ ∈ quietMoves f A B := by
  have split : ∀ a b : ℝ, tablePoint (energyDrift (3 / 2) (-(3 / 2)) a A B * A)
      (energyDrift (3 / 2) (-(3 / 2)) b B A * B) = (3 / 2 : ℝ) • tablePoint ((A * Aᴴ - B * Bᴴ) * A)
        (-((A * Aᴴ - B * Bᴴ)ᴴ * B)) + a • tablePoint A 0 + b • tablePoint 0 B := by
    intro a b
    rw [← point_smul, ← point_smul, ← point_smul, ← point_add, ← point_add, conjTranspose_sub, self_adjoint_square,
      self_adjoint_square]
    congr 1
    · ext i j
      simp only [energyDrift, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul, smul_zero, Matrix.zero_apply]
      push_cast
      ring
    · ext i j
      simp only [energyDrift, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, Complex.real_smul, smul_zero,
        Matrix.zero_apply]
      push_cast
      ring
  have run : ∀ g : Fin 3 → ℝ, (∀ i, 0 < g i) →
      3 / 2 * fderiv ℝ f (tablePoint A B) (tablePoint ((A * Aᴴ - B * Bᴴ) * A) (-((A * Aᴴ - B * Bᴴ)ᴴ * B))) +
      (3 * (A * Aᴴ).trace.re + 3 * (B * Bᴴ).trace.re + 0 - (17 / 20 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2)) *
        fderiv ℝ f (tablePoint A B) (tablePoint A 0) +
      (3 * (A * Aᴴ).trace.re + 3 * (B * Bᴴ).trace.re + 0 - (1 / 4 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2)) *
        fderiv ℝ f (tablePoint A B) (tablePoint 0 B) = 0 := by
    intro g hg
    obtain ⟨F, hF0, hF⟩ : ∃ F : ℝ → Matrix (Fin N) (Fin N) ℂ, F 0 = A ∧ ∀ i j, HasDerivAt (fun u => F u i j)
        ((energyDrift (3 / 2) (-(3 / 2)) (3 * (A * Aᴴ).trace.re + 3 * (B * Bᴴ).trace.re + 0 -
          (17 / 20 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2)) A B * A) i j) 0 :=
      ⟨fun u => A + u • _, by simp, straight_line A _⟩
    obtain ⟨G, hG0, hG⟩ : ∃ G : ℝ → Matrix (Fin N) (Fin N) ℂ, G 0 = B ∧ ∀ i j, HasDerivAt (fun u => G u i j)
        ((energyDrift (3 / 2) (-(3 / 2)) (3 * (A * Aᴴ).trace.re + 3 * (B * Bᴴ).trace.re + 0 -
          (1 / 4 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2)) B A * B) i j) 0 :=
      ⟨fun u => B + u • _, by simp, straight_line B _⟩
    have h1 := hf.steady F G g 0 0 hg le_rfl (by rw [hF0, hG0]; exact h) (by
      intro i j
      rw [hF0, hG0]
      exact ⟨hF i j, hG i j⟩)
    have h2 := number_changes hf hF hG (by rw [hF0, hG0]; exact h)
    have h3 := h2.unique h1
    rw [hF0, hG0, split, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h3
    exact h3
  have h1 := run ![1, 1, 1] (by intro i; fin_cases i <;> simp)
  have h2 := run ![2, 1, 1] (by intro i; fin_cases i <;> simp)
  have h3 := run ![1, 2, 1] (by intro i; fin_cases i <;> simp)
  simp only [cons_val_zero, cons_val_one, cons_val] at h1 h2 h3
  have h4 : fderiv ℝ f (tablePoint A B) (tablePoint A 0) = 0 := by linarith
  have h5 : fderiv ℝ f (tablePoint A B) (tablePoint 0 B) = 0 := by linarith
  refine ⟨h4, h5, ?_⟩
  rw [h4, h5] at h1
  change fderiv ℝ f (tablePoint A B) _ = 0
  linarith

/-- every small turning is the start of a path of turnings -/
private theorem turning_path {N : ℕ} {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : Zᴴ = -Z) :
    ∃ U : ℝ → Matrix (Fin N) (Fin N) ℂ, U 0 = 1 ∧ (∀ u, U u * (U u)ᴴ = 1) ∧
      ∀ i j, HasDerivAt (fun u => U u i j) (Z i j) 0 := by
  have hH : ((-Complex.I) • Z).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, hZ]
    simp
  obtain ⟨V, l, hV, h, -⟩ := exists_unitary_diagonal hH
  have hV' : Vᴴ * V = 1 := mul_eq_one_comm.1 hV
  have hZ' : Z = V * diagonal (fun i => Complex.I * (l i : ℂ)) * Vᴴ := by
    have h1 : Z = Complex.I • ((-Complex.I) • Z) := by
      rw [smul_smul]
      simp
    have h2 : diagonal (fun i => Complex.I * (l i : ℂ)) = Complex.I • diagonal (fun i => (l i : ℂ)) := by
      rw [← diagonal_smul]
      rfl
    rw [h1, h, h2, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨fun u => V * diagonal (fun i => Complex.exp ((u : ℂ) * (Complex.I * (l i : ℂ)))) * Vᴴ, by simp [hV],
    fun u => ?_, ?_⟩
  · have h3 : diagonal (fun i => Complex.exp ((u : ℂ) * (Complex.I * (l i : ℂ)))) *
        (diagonal (fun i => Complex.exp ((u : ℂ) * (Complex.I * (l i : ℂ)))))ᴴ = (1 : Matrix (Fin N) (Fin N) ℂ) := by
      rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, map_mul,
        Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      ring_nf
      exact Complex.exp_zero
    have h4 : ∀ D : Matrix (Fin N) (Fin N) ℂ, D * Dᴴ = 1 → V * D * Vᴴ * (V * D * Vᴴ)ᴴ = 1 := fun D hD => by
      calc V * D * Vᴴ * (V * D * Vᴴ)ᴴ = V * (D * (Vᴴ * V) * Dᴴ) * Vᴴ := by
            rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hV', Matrix.mul_one, hD, Matrix.mul_one, hV]
    exact h4 _ h3
  · have cst : ∀ (X : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N),
        HasDerivAt (fun _ : ℝ => X i j) ((0 : Matrix (Fin N) (Fin N) ℂ) i j) 0 := fun X i j => hasDerivAt_const _ _
    have dd : ∀ i j, HasDerivAt (fun u : ℝ => diagonal (fun i => Complex.exp ((u : ℂ) * (Complex.I * (l i : ℂ)))) i j)
        (diagonal (fun i => Complex.I * (l i : ℂ)) i j) 0 := by
      intro i j
      rcases eq_or_ne i j with rfl | hij
      · simp only [diagonal_apply_eq]
        have h4 : HasDerivAt (fun u : ℝ => (u : ℂ) * (Complex.I * (l i : ℂ))) (Complex.I * (l i : ℂ)) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (Complex.I * (l i : ℂ))
        simpa using h4.cexp
      · simpa only [diagonal_apply_ne _ hij] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
    intro i j
    refine (entries_mul (entries_mul (cst V) dd) (cst Vᴴ) i j).congr_deriv ?_
    rw [hZ', Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero]

/-- a number made of masses and mixing rests along every turning -/
private theorem turning_rests {N : ℕ} {R : EnergyLaw N} {W : Set (QuarkTables N)} {f : QuarkTables N → ℝ}
    (hf : SteadyNumber R W f)
    {A B : Matrix (Fin N) (Fin N) ℂ} (h : tablePoint A B ∈ W) {Z Z' Z'' : Matrix (Fin N) (Fin N) ℂ} (hZ : Zᴴ = -Z)
    (hZ' : Z'ᴴ = -Z') (hZ'' : Z''ᴴ = -Z'') :
    fderiv ℝ f (tablePoint A B) (tablePoint (Z * A + A * Z') (Z * B + B * Z'')) = 0 := by
  obtain ⟨U, U0, hU, dU⟩ := turning_path hZ
  obtain ⟨V, V0, hV, dV⟩ := turning_path hZ'
  obtain ⟨V', V0', hV', dV'⟩ := turning_path hZ''
  have cst : ∀ (X : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N),
      HasDerivAt (fun _ : ℝ => X i j) ((0 : Matrix (Fin N) (Fin N) ℂ) i j) 0 := fun X i j => hasDerivAt_const _ _
  have dA := entries_mul (entries_mul dU (cst A)) dV
  have dB := entries_mul (entries_mul dU (cst B)) dV'
  have hp : tablePoint (U 0 * A * V 0) (U 0 * B * V' 0) ∈ W := by
    rw [U0, V0, V0', Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    exact h
  have h1 := number_changes hf dA dB hp
  have h2 : HasDerivAt (fun u => f (tablePoint (U u * A * V u) (U u * B * V' u))) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (f (tablePoint A B))).congr_of_eventuallyEq
      (Eventually.of_forall fun u => hf.turned A B _ _ _ h (hU u) (hV u) (hV' u))
  have h3 := h1.unique h2
  rw [U0, V0, V0'] at h3
  simpa only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero] using h3

private theorem turning_quiet {N : ℕ} {R : EnergyLaw N} {W : Set (QuarkTables N)} {f : QuarkTables N → ℝ}
    (hf : SteadyNumber R W f)
    {A B : Matrix (Fin N) (Fin N) ℂ} (h : tablePoint A B ∈ W) {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : Zᴴ = -Z) :
    Z ∈ quietMoves f A B := by
  have h1 := turning_rests hf h hZ (Z' := 0) (Z'' := 0) (by simp) (by simp)
  rw [Matrix.mul_zero, Matrix.mul_zero, add_zero, add_zero] at h1
  change fderiv ℝ f (tablePoint A B) _ = 0
  rw [hZ, Matrix.neg_mul, neg_neg]
  exact h1

/-- the bracket of two quiet fields is quiet -/
private theorem bracket_quiet {N : ℕ} {R : EnergyLaw N} {W : Set (QuarkTables N)} {f : QuarkTables N → ℝ}
    (hf : SteadyNumber R W f)
    {X Y : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hX : ∀ A B, tablePoint A B ∈ W → X A B ∈ quietMoves f A B)
    (hY : ∀ A B, tablePoint A B ∈ W → Y A B ∈ quietMoves f A B)
    {A B X' Y' : Matrix (Fin N) (Fin N) ℂ} (h : tablePoint A B ∈ W)
    (h1 : ∀ F G : ℝ → Matrix (Fin N) (Fin N) ℂ, F 0 = A → G 0 = B →
      (∀ i j, HasDerivAt (fun u => F u i j) ((Y A B * A) i j) 0) →
      (∀ i j, HasDerivAt (fun u => G u i j) ((-((Y A B)ᴴ * B)) i j) 0) →
      ∀ i j, HasDerivAt (fun u => X (F u) (G u) i j) (X' i j) 0)
    (h2 : ∀ F G : ℝ → Matrix (Fin N) (Fin N) ℂ, F 0 = A → G 0 = B →
      (∀ i j, HasDerivAt (fun u => F u i j) ((X A B * A) i j) 0) →
      (∀ i j, HasDerivAt (fun u => G u i j) ((-((X A B)ᴴ * B)) i j) 0) →
      ∀ i j, HasDerivAt (fun u => Y (F u) (G u) i j) (Y' i j) 0) :
    X' - Y' + X A B * Y A B - Y A B * X A B ∈ quietMoves f A B := by
  have one : ∀ (X Y : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
      (X' : Matrix (Fin N) (Fin N) ℂ), (∀ F G : ℝ → Matrix (Fin N) (Fin N) ℂ, F 0 = A → G 0 = B →
      (∀ i j, HasDerivAt (fun u => F u i j) ((Y A B * A) i j) 0) →
      (∀ i j, HasDerivAt (fun u => G u i j) ((-((Y A B)ᴴ * B)) i j) 0) →
      ∀ i j, HasDerivAt (fun u => X (F u) (G u) i j) (X' i j) 0) →
      HasDerivAt (fun t : ℝ => (fun p : QuarkTables N => tablePoint (X p.1 p.2 * of p.1) (-((X p.1 p.2)ᴴ * of p.2)))
        (tablePoint A B + t • tablePoint (Y A B * A) (-((Y A B)ᴴ * B))))
        (tablePoint (X' * A + X A B * (Y A B * A)) (-(X'ᴴ * B + (X A B)ᴴ * -((Y A B)ᴴ * B)))) 0 := by
    intro X Y X' h1
    have hF := straight_line A (Y A B * A)
    have hG := straight_line B (-((Y A B)ᴴ * B))
    have hd := h1 _ _ (by simp) (by simp) hF hG
    have e1 := entries_mul hd hF
    have e2 := entries_mul (entries_adjoint hd) hG
    simp only [zero_smul, add_zero] at e1 e2
    exact (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => e1 i j).prodMk
      (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => (e2 i j).neg)
  have h3 := bracket_rests hf.worlds_open hf.smooth
    (X := fun p : QuarkTables N => tablePoint (X p.1 p.2 * of p.1) (-((X p.1 p.2)ᴴ * of p.2)))
    (Y := fun p : QuarkTables N => tablePoint (Y p.1 p.2 * of p.1) (-((Y p.1 p.2)ᴴ * of p.2)))
    (fun p hp => hX p.1 p.2 hp) (fun p hp => hY p.1 p.2 hp) h (one X Y X' h1) (one Y X Y' h2)
  change fderiv ℝ f (tablePoint A B) _ = 0
  refine Eq.trans (congrArg _ ?_) h3
  have sub : ∀ A B A' B' : Matrix (Fin N) (Fin N) ℂ, tablePoint A B - tablePoint A' B' = tablePoint (A - A') (B - B') :=
    fun _ _ _ _ => rfl
  rw [sub]
  congr 1
  · noncomm_ring
  · simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_mul]
    noncomm_ring

/-- how the squares of the tables change along a move -/
private theorem squares_move {N : ℕ} {F G : ℝ → Matrix (Fin N) (Fin N) ℂ} {A B M : Matrix (Fin N) (Fin N) ℂ}
    (hF0 : F 0 = A) (hG0 : G 0 = B) (hF : ∀ i j, HasDerivAt (fun u => F u i j) ((M * A) i j) 0)
    (hG : ∀ i j, HasDerivAt (fun u => G u i j) ((-(Mᴴ * B)) i j) 0) :
    (∀ i j, HasDerivAt (fun u => (F u * (F u)ᴴ) i j) ((M * (A * Aᴴ) + A * Aᴴ * Mᴴ) i j) 0) ∧
      ∀ i j, HasDerivAt (fun u => (G u * (G u)ᴴ) i j) ((-(Mᴴ * (B * Bᴴ)) - B * Bᴴ * M) i j) 0 := by
  have h1 := entries_mul hF (entries_adjoint hF)
  have h2 := entries_mul hG (entries_adjoint hG)
  rw [hF0] at h1
  rw [hG0] at h2
  refine ⟨fun i j => (h1 i j).congr_deriv ?_, fun i j => (h2 i j).congr_deriv ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc M, Matrix.mul_assoc A]
  · rw [conjTranspose_neg, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc Mᴴ, Matrix.mul_assoc B, sub_eq_add_neg]

private theorem product_adjoint {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    (A * Aᴴ * (B * Bᴴ))ᴴ = B * Bᴴ * (A * Aᴴ) := by
  rw [conjTranspose_mul (A * Aᴴ), self_adjoint_square, self_adjoint_square]

/-- how the word `Q P Q` changes along a move -/
private theorem long_move {N : ℕ} {F G : ℝ → Matrix (Fin N) (Fin N) ℂ} {A B M : Matrix (Fin N) (Fin N) ℂ}
    (hF0 : F 0 = A) (hG0 : G 0 = B) (hF : ∀ i j, HasDerivAt (fun u => F u i j) ((M * A) i j) 0)
    (hG : ∀ i j, HasDerivAt (fun u => G u i j) ((-(Mᴴ * B)) i j) 0) (i j : Fin N) :
    HasDerivAt (fun u => (G u * (G u)ᴴ * (F u * (F u)ᴴ * (G u * (G u)ᴴ))) i j)
      (((-(Mᴴ * (B * Bᴴ)) - B * Bᴴ * M) * (A * Aᴴ * (B * Bᴴ)) + B * Bᴴ * ((M * (A * Aᴴ) + A * Aᴴ * Mᴴ) * (B * Bᴴ) +
        A * Aᴴ * (-(Mᴴ * (B * Bᴴ)) - B * Bᴴ * M))) i j) 0 := by
  obtain ⟨h1, h2⟩ := squares_move hF0 hG0 hF hG
  have h3 := entries_mul h2 (entries_mul h1 h2)
  rw [hF0, hG0] at h3
  exact h3 i j

private theorem quiet_of_four {N : ℕ} {S : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ)} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (h : Y ∈ S) (e : Y = X + X + X + X) : X ∈ S := by
  have h1 := S.smul_mem (1 / 4 : ℝ) h
  have h2 : (1 / 4 : ℝ) • Y = X := by
    rw [e]
    module
  rwa [h2] at h1

section words

variable {N : ℕ} {W : Set (QuarkTables N)} {f : QuarkTables N → ℝ} (hf : SteadyNumber StandardModelRuns W f)
include hf

private theorem one_quiet (A B : Matrix (Fin N) (Fin N) ℂ) (h : tablePoint A B ∈ W) :
    (1 : Matrix (Fin N) (Fin N) ℂ) ∈ quietMoves f A B := by
  obtain ⟨h1, h2, -⟩ := steady_parts hf h
  have e : tablePoint (1 * A) (-((1 : Matrix (Fin N) (Fin N) ℂ)ᴴ * B)) = tablePoint A 0 +
      (-1 : ℝ) • tablePoint 0 B := by
    rw [← point_smul, ← point_add, conjTranspose_one, Matrix.one_mul, Matrix.one_mul, smul_zero, add_zero, zero_add,
      neg_one_smul]
  change fderiv ℝ f (tablePoint A B) _ = 0
  rw [e, map_add, map_smul, h1, h2, smul_zero, add_zero]

private theorem squares_quiet (A B : Matrix (Fin N) (Fin N) ℂ) (h : tablePoint A B ∈ W) :
    A * Aᴴ ∈ quietMoves f A B ∧ B * Bᴴ ∈ quietMoves f A B := by
  have hD : ∀ A B : Matrix (Fin N) (Fin N) ℂ, tablePoint A B ∈ W → A * Aᴴ - B * Bᴴ ∈ quietMoves f A B :=
    fun A B h => (steady_parts hf h).2.2
  have h1 := bracket_quiet hf (X := fun A B => A * Aᴴ - B * Bᴴ) (Y := fun _ _ => 1) hD (one_quiet hf) h
    (X' := 1 * (A * Aᴴ) + A * Aᴴ * 1ᴴ - (-(1ᴴ * (B * Bᴴ)) - B * Bᴴ * 1)) (Y' := 0)
    (fun F G hF0 hG0 hF hG i j => by
      obtain ⟨h1, h2⟩ := squares_move hF0 hG0 hF hG
      exact (h1 i j).sub (h2 i j))
    (fun F G hF0 hG0 hF hG i j => hasDerivAt_const _ _)
  have h2 := hD A B h
  constructor
  · refine quiet_of_four (Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h2) ?_
    rw [conjTranspose_one]
    noncomm_ring
  · refine quiet_of_four (Submodule.sub_mem _ (Submodule.sub_mem _ h1 h2) h2) ?_
    rw [conjTranspose_one]
    noncomm_ring

private theorem product_quiet (A B : Matrix (Fin N) (Fin N) ℂ) (h : tablePoint A B ∈ W) :
    A * Aᴴ * (B * Bᴴ) ∈ quietMoves f A B := by
  have h1 := bracket_quiet hf (X := fun A _ => A * Aᴴ) (Y := fun _ B => B * Bᴴ)
    (fun A B h => (squares_quiet hf A B h).1)
    (fun A B h => (squares_quiet hf A B h).2) h
    (fun F G hF0 hG0 hF hG i j => (squares_move hF0 hG0 hF hG).1 i j)
    (fun F G hF0 hG0 hF hG i j => (squares_move hF0 hG0 hF hG).2 i j)
  have h2 : A * Aᴴ * (B * Bᴴ) - B * Bᴴ * (A * Aᴴ) ∈ quietMoves f A B := turning_quiet hf h (by
    rw [conjTranspose_sub, conjTranspose_mul (A * Aᴴ), conjTranspose_mul (B * Bᴴ), self_adjoint_square,
      self_adjoint_square, neg_sub])
  refine quiet_of_four (Submodule.add_mem _ h1 h2) ?_
  rw [self_adjoint_square, self_adjoint_square]
  generalize A * Aᴴ = P
  generalize B * Bᴴ = Q
  noncomm_ring

private theorem long_quiet (A B : Matrix (Fin N) (Fin N) ℂ) (h : tablePoint A B ∈ W) :
    B * Bᴴ * (A * Aᴴ * (B * Bᴴ)) ∈ quietMoves f A B := by
  have h1 := bracket_quiet hf (X := fun A B => A * Aᴴ * (B * Bᴴ)) (Y := fun _ B => B * Bᴴ) (product_quiet hf)
    (fun A B h => (squares_quiet hf A B h).2) h
    (fun F G hF0 hG0 hF hG => by
      obtain ⟨h1, h2⟩ := squares_move hF0 hG0 hF hG
      have h3 := entries_mul h1 h2
      rw [hF0, hG0] at h3
      exact h3)
    (fun F G hF0 hG0 hF hG i j => (squares_move hF0 hG0 hF hG).2 i j)
  refine quiet_of_four (Submodule.add_mem _ h1 h1) ?_
  rw [product_adjoint, self_adjoint_square]
  generalize A * Aᴴ = P
  generalize B * Bᴴ = Q
  noncomm_ring

private theorem longer_quiet (A B : Matrix (Fin N) (Fin N) ℂ) (h : tablePoint A B ∈ W) :
    B * Bᴴ * (A * Aᴴ * (B * Bᴴ) * (A * Aᴴ * (B * Bᴴ))) ∈ quietMoves f A B := by
  have h1 := bracket_quiet hf (X := fun A B => A * Aᴴ * (B * Bᴴ)) (Y := fun A B => B * Bᴴ * (A * Aᴴ * (B * Bᴴ)))
    (product_quiet hf) (long_quiet hf) h
    (fun F G hF0 hG0 hF hG => by
      obtain ⟨h1, h2⟩ := squares_move hF0 hG0 hF hG
      have h3 := entries_mul h1 h2
      rw [hF0, hG0] at h3
      exact h3)
    (fun F G hF0 hG0 hF hG i j => long_move hF0 hG0 hF hG i j)
  refine quiet_of_four (Submodule.add_mem _ h1 h1) ?_
  rw [conjTranspose_mul (B * Bᴴ), product_adjoint, self_adjoint_square]
  generalize A * Aᴴ = P
  generalize B * Bᴴ = Q
  noncomm_ring

private theorem double_quiet (A B : Matrix (Fin N) (Fin N) ℂ) (h : tablePoint A B ∈ W) :
    A * Aᴴ * (B * Bᴴ) * (A * Aᴴ * (B * Bᴴ)) ∈ quietMoves f A B := by
  have h1 := bracket_quiet hf (X := fun A B => B * Bᴴ * (A * Aᴴ * (B * Bᴴ))) (Y := fun A _ => A * Aᴴ)
    (long_quiet hf) (fun A B h => (squares_quiet hf A B h).1) h
    (fun F G hF0 hG0 hF hG i j => long_move hF0 hG0 hF hG i j)
    (fun F G hF0 hG0 hF hG i j => (squares_move hF0 hG0 hF hG).1 i j)
  have h2 : A * Aᴴ * (B * Bᴴ) * (A * Aᴴ * (B * Bᴴ)) - B * Bᴴ * (A * Aᴴ) * (B * Bᴴ * (A * Aᴴ)) ∈ quietMoves f A B :=
    turning_quiet hf h (by
      rw [conjTranspose_sub, conjTranspose_mul (A * Aᴴ * (B * Bᴴ)), conjTranspose_mul (B * Bᴴ * (A * Aᴴ)),
        product_adjoint, product_adjoint, neg_sub])
  refine quiet_of_four (Submodule.sub_mem _ h2 h1) ?_
  rw [conjTranspose_mul (B * Bᴴ), product_adjoint, self_adjoint_square, self_adjoint_square]
  generalize A * Aᴴ = P
  generalize B * Bᴴ = Q
  noncomm_ring

end words

private theorem hermitian_ext {X Y : Matrix (Fin 3) (Fin 3) ℂ} (hX : Xᴴ = X) (hY : Yᴴ = Y) (h0 : X 0 0 = Y 0 0)
    (h1 : X 1 1 = Y 1 1) (h2 : X 2 2 = Y 2 2) (h3 : X 0 1 = Y 0 1) (h4 : X 0 2 = Y 0 2)
    (h5 : X 1 2 = Y 1 2) : X = Y := by
  have hX' : ∀ i j, X i j = star (X j i) := fun i j => by rw [← conjTranspose_apply, hX]
  have hY' : ∀ i j, Y i j = star (Y j i) := fun i j => by rw [← conjTranspose_apply, hY]
  ext i j
  fin_cases i <;> fin_cases j
  · exact h0
  · exact h3
  · exact h4
  · exact (hX' 1 0).trans ((congrArg star h3).trans (hY' 1 0).symm)
  · exact h1
  · exact h5
  · exact (hX' 2 0).trans ((congrArg star h4).trans (hY' 2 0).symm)
  · exact (hX' 2 1).trans ((congrArg star h5).trans (hY' 2 1).symm)
  · exact h2

/-- three families: where matter and antimatter differ, every change of a Hermitian table is made of a few moves -/
private theorem change_from_moves {S E : Matrix (Fin 3) (Fin 3) ℂ} {k : Fin 3 → ℝ} (hS : Sᴴ = S) (hE : Eᴴ = E)
    (h : (S * diagonal (fun i => (k i : ℂ)) - diagonal (fun i => (k i : ℂ)) * S).det ≠ 0) :
    ∃ (e d c : Fin 3 → ℝ) (τ : ℝ), E =
      (diagonal (fun i => (e i : ℂ)) + S * diagonal (fun i => (d i : ℂ)) +
        S * diagonal (fun i => (c i : ℂ) * Complex.I) +
        τ • (S * S)) +
      (diagonal (fun i => (e i : ℂ)) + S * diagonal (fun i => (d i : ℂ)) +
        S * diagonal (fun i => (c i : ℂ) * Complex.I) +
        τ • (S * S))ᴴ := by
  have hS' : ∀ i j, star (S j i) = S i j := fun i j => by rw [← conjTranspose_apply, hS]
  have hQ : (S * S)ᴴ = S * S := by rw [conjTranspose_mul, hS]
  have hQ' : ∀ i j, star ((S * S) j i) = (S * S) i j := fun i j => by rw [← conjTranspose_apply, hQ]
  have hE' : ∀ i j, star (E j i) = E i j := fun i j => by rw [← conjTranspose_apply, hE]
  -- matter and antimatter differ
  have hz : (S 0 1 * S 1 2 * S 2 0).im ≠ 0 := by
    intro h0
    apply h
    have h1 : S 0 2 * S 1 0 * S 2 1 = S 0 1 * S 1 2 * S 2 0 := by
      have h2 : star (S 0 1 * S 1 2 * S 2 0) = S 0 1 * S 1 2 * S 2 0 := Complex.conj_eq_iff_im.2 h0
      rw [star_mul', star_mul', hS', hS', hS'] at h2
      rw [← h2]
      ring
    rw [det_fin_three]
    simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul]
    linear_combination (-((k 0 : ℂ) - k 2) * (k 1 - k 0) * (k 2 - k 1)) * h1
  have n01 : S 0 1 ≠ 0 := fun h0 => hz (by simp [h0])
  have n12 : S 1 2 ≠ 0 := fun h0 => hz (by simp [h0])
  have n20 : S 2 0 ≠ 0 := fun h0 => hz (by simp [h0])
  have n02 : S 0 2 ≠ 0 := fun h0 => n20 (by rw [← hS', h0, star_zero])
  obtain ⟨α, hα⟩ : ∃ α, α * S 0 1 = E 0 1 := ⟨E 0 1 / S 0 1, div_mul_cancel₀ _ n01⟩
  obtain ⟨β, hβ⟩ : ∃ β, β * S 0 2 = E 0 2 := ⟨E 0 2 / S 0 2, div_mul_cancel₀ _ n02⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ * S 1 2 = E 1 2 := ⟨E 1 2 / S 1 2, div_mul_cancel₀ _ n12⟩
  obtain ⟨u, hu⟩ : ∃ u, u * S 0 1 = (S * S) 0 1 := ⟨(S * S) 0 1 / S 0 1, div_mul_cancel₀ _ n01⟩
  obtain ⟨v, hv⟩ : ∃ v, v * S 0 2 = (S * S) 0 2 := ⟨(S * S) 0 2 / S 0 2, div_mul_cancel₀ _ n02⟩
  obtain ⟨w, hw⟩ : ∃ w, w * S 1 2 = (S * S) 1 2 := ⟨(S * S) 1 2 / S 1 2, div_mul_cancel₀ _ n12⟩
  have re : ∀ i, (S i i).im = 0 := fun i => Complex.conj_eq_iff_im.1 (hS' i i)
  have pos : ∀ x : ℂ, x ≠ 0 → 0 < Complex.normSq x := fun x hx => Complex.normSq_pos.2 hx
  -- the sides of the triangle turn the square by the same sense
  have iu : u.im * Complex.normSq (S 0 1) = -(S 0 1 * S 1 2 * S 2 0).im := by
    have h1 : u * Complex.normSq (S 0 1) = (S 0 0 + S 1 1) * Complex.normSq (S 0 1) + star (S 0 1 * S 1 2 * S 2 0) := by
      rw [← Complex.mul_conj, ← Complex.star_def, hS', star_mul', star_mul', hS', hS', hS', ← mul_assoc, hu, mul_apply,
        Fin.sum_univ_three]
      ring
    have h2 := congrArg Complex.im h1
    rw [Complex.im_mul_ofReal, Complex.add_im, Complex.im_mul_ofReal, Complex.add_im, re, re, Complex.star_def,
      Complex.conj_im] at h2
    linarith
  have iv : v.im * Complex.normSq (S 0 2) = (S 0 1 * S 1 2 * S 2 0).im := by
    have h1 : v * Complex.normSq (S 0 2) = (S 0 0 + S 2 2) * Complex.normSq (S 0 2) + S 0 1 * S 1 2 * S 2 0 := by
      rw [← Complex.mul_conj, ← Complex.star_def, hS', ← mul_assoc, hv, mul_apply, Fin.sum_univ_three]
      ring
    have h2 := congrArg Complex.im h1
    rw [Complex.im_mul_ofReal, Complex.add_im, Complex.im_mul_ofReal, Complex.add_im, re, re] at h2
    linarith
  have iw : w.im * Complex.normSq (S 1 2) = -(S 0 1 * S 1 2 * S 2 0).im := by
    have h1 : w * Complex.normSq (S 1 2) = (S 1 1 + S 2 2) * Complex.normSq (S 1 2) + star (S 0 1 * S 1 2 * S 2 0) := by
      rw [← Complex.mul_conj, ← Complex.star_def, hS', star_mul', star_mul', hS', hS', hS', ← mul_assoc, hw, mul_apply,
        Fin.sum_univ_three]
      ring
    have h2 := congrArg Complex.im h1
    rw [Complex.im_mul_ofReal, Complex.add_im, Complex.im_mul_ofReal, Complex.add_im, re, re, Complex.star_def,
      Complex.conj_im] at h2
    linarith
  generalize (S 0 1 * S 1 2 * S 2 0).im = z at hz iu iv iw
  have hL : u.im + w.im - v.im ≠ 0 := by
    intro h0
    have p1 := pos _ n01
    have p2 := pos _ n02
    have p3 := pos _ n12
    have q : 0 < z * z := mul_self_pos.2 hz
    have h1 : u.im * z < 0 := by
      have : u.im * z * Complex.normSq (S 0 1) = -(z * z) := by linear_combination z * iu
      exact neg_of_mul_neg_left (by rw [this]; linarith) p1.le
    have h2 : w.im * z < 0 := by
      have : w.im * z * Complex.normSq (S 1 2) = -(z * z) := by linear_combination z * iw
      exact neg_of_mul_neg_left (by rw [this]; linarith) p3.le
    have h3 : 0 < v.im * z := by
      have : v.im * z * Complex.normSq (S 0 2) = z * z := by linear_combination z * iv
      exact pos_of_mul_pos_left (by rw [this]; exact q) p2.le
    have h4 : (u.im + w.im - v.im) * z = 0 := by rw [h0, zero_mul]
    linarith
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ * (2 * (u.im + w.im - v.im)) = α.im + γ.im - β.im :=
    ⟨(α.im + γ.im - β.im) / (2 * (u.im + w.im - v.im)), div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hL)⟩
  refine ⟨![(E 0 0).re / 2 - (S 0 0).re * ((α.re - 2 * τ * u.re + (β.re - 2 * τ * v.re) - (γ.re - 2 * τ * w.re)) / 2) -
      τ * ((S * S) 0 0).re,
    (E 1 1).re / 2 - (S 1 1).re * ((α.re - 2 * τ * u.re + (γ.re - 2 * τ * w.re) - (β.re - 2 * τ * v.re)) / 2) -
      τ * ((S * S) 1 1).re,
    (E 2 2).re / 2 - (S 2 2).re * ((β.re - 2 * τ * v.re + (γ.re - 2 * τ * w.re) - (α.re - 2 * τ * u.re)) / 2) -
      τ * ((S * S) 2 2).re],
    ![(α.re - 2 * τ * u.re + (β.re - 2 * τ * v.re) - (γ.re - 2 * τ * w.re)) / 2,
      (α.re - 2 * τ * u.re + (γ.re - 2 * τ * w.re) - (β.re - 2 * τ * v.re)) / 2,
      (β.re - 2 * τ * v.re + (γ.re - 2 * τ * w.re) - (α.re - 2 * τ * u.re)) / 2],
    ![0, α.im - 2 * τ * u.im, β.im - 2 * τ * v.im], τ, ?_⟩
  have reS : ∀ i, S i i = ((S i i).re : ℂ) := fun i => (Complex.conj_eq_iff_re.1 (hS' i i)).symm
  have reQ : ∀ i, (S * S) i i = (((S * S) i i).re : ℂ) := fun i => (Complex.conj_eq_iff_re.1 (hQ' i i)).symm
  have reE : ∀ i, E i i = ((E i i).re : ℂ) := fun i => (Complex.conj_eq_iff_re.1 (hE' i i)).symm
  refine hermitian_ext hE (by rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [Matrix.add_apply, conjTranspose_apply, star_add, star_mul', mul_diagonal, Matrix.smul_apply, hS', hQ',
      star_smul, star_trivial]
  · rw [reS 0, reQ 0, reE 0]
    apply Complex.ext
    · simp
      ring
    · simp
  · rw [reS 1, reQ 1, reE 1]
    apply Complex.ext
    · simp
      ring
    · simp
  · rw [reS 2, reQ 2, reE 2]
    apply Complex.ext
    · simp
      ring
    · simp
  · have h1 : α = ((α.re - 2 * τ * u.re : ℝ) : ℂ) + ((α.im - 2 * τ * u.im : ℝ) : ℂ) * Complex.I + 2 * τ * u := by
      apply Complex.ext <;> simp
    rw [← hα, ← hu]
    nth_rw 1 [h1]
    simp
    ring
  · have h1 : β = ((β.re - 2 * τ * v.re : ℝ) : ℂ) + ((β.im - 2 * τ * v.im : ℝ) : ℂ) * Complex.I + 2 * τ * v := by
      apply Complex.ext <;> simp
    rw [← hβ, ← hv]
    nth_rw 1 [h1]
    simp
    ring
  · have h1 : γ = ((γ.re - 2 * τ * w.re : ℝ) : ℂ) +
        ((β.im - 2 * τ * v.im - (α.im - 2 * τ * u.im) : ℝ) : ℂ) * Complex.I +
        2 * τ * w := by
      apply Complex.ext
      · simp
      · simp
        linarith
    rw [← hγ, ← hw]
    nth_rw 1 [h1]
    simp
    ring

/-- a diagonal table made of three powers -/
private theorem diagonal_powers (k : Fin 3 → ℝ) (p q r : ℝ) :
    diagonal (fun i => ((p * k i + q * k i ^ 2 + r : ℝ) : ℂ)) = p • diagonal (fun i => (k i : ℂ)) +
      q • (diagonal (fun i => (k i : ℂ)) * diagonal (fun i => (k i : ℂ))) + r • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [diagonal_mul_diagonal]
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [pow_two]
  · simp [hij]

/-- where the two tables do not commute, the three values of the product are different -/
private theorem values_differ {S : Matrix (Fin 3) (Fin 3) ℂ} {k : Fin 3 → ℝ}
    (h : (S * diagonal (fun i => (k i : ℂ)) - diagonal (fun i => (k i : ℂ)) * S).det ≠ 0) : Function.Injective k := by
  have e : (S * diagonal (fun i => (k i : ℂ)) - diagonal (fun i => (k i : ℂ)) * S).det =
      (k 1 - k 0) * (k 2 - k 1) * (k 0 - k 2) * (S 0 1 * S 1 2 * S 2 0 - S 0 2 * S 1 0 * S 2 1) := by
    rw [det_fin_three]
    simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul]
    ring
  rw [e] at h
  have h1 := left_ne_zero_of_mul h
  have n1 : k 1 ≠ k 0 := fun h0 => left_ne_zero_of_mul (left_ne_zero_of_mul h1) (by rw [h0, sub_self])
  have n2 : k 2 ≠ k 1 := fun h0 => right_ne_zero_of_mul (left_ne_zero_of_mul h1) (by rw [h0, sub_self])
  have n3 : k 0 ≠ k 2 := fun h0 => right_ne_zero_of_mul h1 (by rw [h0, sub_self])
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij.symm n1
  · exact absurd hij n3
  · exact absurd hij n1
  · rfl
  · exact absurd hij.symm n2
  · exact absurd hij.symm n3
  · exact absurd hij n2
  · rfl

/-- three families: the product table in its own directions -/
private theorem product_frame {A B : Matrix (Fin 3) (Fin 3) ℂ} (dA : A.det ≠ 0) (dB : B.det ≠ 0)
    (hJ : (A * Aᴴ * (B * Bᴴ) - B * Bᴴ * (A * Aᴴ)).det ≠ 0) :
    ∃ (V : Matrix (Fin 3) (Fin 3) ℂ) (k : Fin 3 → ℝ), V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧
      Aᴴ * (B * Bᴴ) * A = V * diagonal (fun i => (k i : ℂ)) * Vᴴ ∧ (A * V).det ≠ 0 ∧ A * Aᴴ = A * V * (A * V)ᴴ ∧
      (A * V)ᴴ * (B * Bᴴ) * (A * V) = diagonal (fun i => (k i : ℂ)) ∧ Function.Injective k ∧ (∀ i, k i ≠ 0) ∧
      ((A * V)ᴴ * (A * V) * diagonal (fun i => (k i : ℂ)) -
        diagonal (fun i => (k i : ℂ)) * ((A * V)ᴴ * (A * V))).det ≠ 0 := by
  have hK : (Aᴴ * (B * Bᴴ) * A).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, self_adjoint_square]
    simp only [Matrix.mul_assoc]
  obtain ⟨V, k, hV, hKd, -⟩ := exists_unitary_diagonal hK
  have hV' : Vᴴ * V = 1 := mul_eq_one_comm.1 hV
  have dV : V.det ≠ 0 := fun h0 => by
    have h1 := congrArg det hV
    rw [det_mul, h0, zero_mul, det_one] at h1
    exact zero_ne_one h1
  refine ⟨V, k, hV, hV', hKd, ?_⟩
  obtain ⟨G, hG⟩ : ∃ G, G = A * V := ⟨_, rfl⟩
  have dG : G.det ≠ 0 := by
    rw [hG, det_mul]
    exact mul_ne_zero dA dV
  have hP : A * Aᴴ = G * Gᴴ := by
    rw [hG, conjTranspose_mul, Matrix.mul_assoc A V, ← Matrix.mul_assoc V, hV, Matrix.one_mul]
  have hQ : Gᴴ * (B * Bᴴ) * G = diagonal (fun i => (k i : ℂ)) := by
    calc Gᴴ * (B * Bᴴ) * G = Vᴴ * (Aᴴ * (B * Bᴴ) * A) * V := by
          rw [hG, conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = Vᴴ * V * diagonal (fun i => (k i : ℂ)) * (Vᴴ * V) := by
          rw [hKd]
          simp only [Matrix.mul_assoc]
      _ = diagonal (fun i => (k i : ℂ)) := by rw [hV', Matrix.one_mul, Matrix.mul_one]
  have hT : A * Aᴴ * (B * Bᴴ) * G = G * diagonal (fun i => (k i : ℂ)) := by
    rw [hP, ← hQ]
    simp only [Matrix.mul_assoc]
  have hS' : (Gᴴ * G)ᴴ = Gᴴ * G := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hD' : (diagonal (fun i => (k i : ℂ)))ᴴ = diagonal (fun i => (k i : ℂ)) := by
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have hSJ : (Gᴴ * G * diagonal (fun i => (k i : ℂ)) - diagonal (fun i => (k i : ℂ)) * (Gᴴ * G)).det ≠ 0 := by
    have e1 : Gᴴ * (A * Aᴴ * (B * Bᴴ)) * G = Gᴴ * G * diagonal (fun i => (k i : ℂ)) := by
      rw [Matrix.mul_assoc Gᴴ, hT, Matrix.mul_assoc]
    have e2 : Gᴴ * (B * Bᴴ * (A * Aᴴ)) * G = diagonal (fun i => (k i : ℂ)) * (Gᴴ * G) := by
      have e3 := congrArg conjTranspose e1
      rw [conjTranspose_mul, conjTranspose_mul, product_adjoint, conjTranspose_conjTranspose, conjTranspose_mul, hS',
        hD', ← Matrix.mul_assoc] at e3
      exact e3
    rw [← e1, ← e2, ← Matrix.sub_mul, ← Matrix.mul_sub, det_mul, det_mul, det_conjTranspose]
    exact mul_ne_zero (mul_ne_zero (star_ne_zero.2 dG) hJ) dG
  have hk : ∀ i, k i ≠ 0 := by
    have h1 := congrArg det hQ
    rw [det_mul, det_mul, det_mul, det_conjTranspose, det_conjTranspose, det_diagonal] at h1
    have h2 : ∏ i, (k i : ℂ) ≠ 0 := by
      rw [← h1]
      exact mul_ne_zero (mul_ne_zero (star_ne_zero.2 dG) (mul_ne_zero dB (star_ne_zero.2 dB))) dG
    intro i
    exact_mod_cast Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i)
  rw [← hG]
  exact ⟨dG, hP, hQ, values_differ hSJ, hk, hSJ⟩

/-- three families: where matter and antimatter differ, every change that leaves the product table alone is quiet -/
private theorem all_quiet {W : Set (QuarkTables 3)} {f : QuarkTables 3 → ℝ}
    (hf : SteadyNumber StandardModelRuns W f)
    {A B : Matrix (Fin 3) (Fin 3) ℂ} (h : tablePoint A B ∈ W) (dA : A.det ≠ 0) (dB : B.det ≠ 0)
    (hJ : (A * Aᴴ * (B * Bᴴ) - B * Bᴴ * (A * Aᴴ)).det ≠ 0) (X : Matrix (Fin 3) (Fin 3) ℂ) : X ∈ quietMoves f A B := by
  obtain ⟨V, k, -, hV', -, dG, hP, hQ, inj, hk, hSJ⟩ := product_frame dA dB hJ
  obtain ⟨G, hG⟩ : ∃ G, G = A * V := ⟨_, rfl⟩
  rw [← hG] at dG hP hQ hSJ
  have uG : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).2 (isUnit_iff_ne_zero.2 dG)
  have uG' : IsUnit Gᴴ := (Matrix.isUnit_iff_isUnit_det Gᴴ).2
    (isUnit_iff_ne_zero.2 (by rw [det_conjTranspose]; exact star_ne_zero.2 dG))
  have cancel : ∀ X Y : Matrix (Fin 3) (Fin 3) ℂ, Gᴴ * X * G = Gᴴ * Y * G → X = Y := fun X Y h =>
    uG'.mul_left_cancel (uG.mul_right_cancel h)
  have hT : A * Aᴴ * (B * Bᴴ) * G = G * diagonal (fun i => (k i : ℂ)) := by
    rw [hP, ← hQ]
    simp only [Matrix.mul_assoc]
  have hS' : (Gᴴ * G)ᴴ = Gᴴ * G := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  obtain ⟨e, d, c, τ, hE⟩ := change_from_moves (S := Gᴴ * G) (E := Gᴴ * (X + Xᴴ) * G) hS' (by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_add,
      conjTranspose_conjTranspose, conjTranspose_conjTranspose,
      add_comm Xᴴ, Matrix.mul_assoc]) hSJ
  have hTT : A * Aᴴ * (B * Bᴴ) * (A * Aᴴ * (B * Bᴴ)) * G =
      G * (diagonal (fun i => (k i : ℂ)) * diagonal (fun i => (k i : ℂ))) := by
    rw [Matrix.mul_assoc _ _ G, hT, ← Matrix.mul_assoc _ G, hT, Matrix.mul_assoc]
  have move : ∀ M Y D : Matrix (Fin 3) (Fin 3) ℂ, Y * G = G * D → Gᴴ * (M * Y) * G = Gᴴ * M * G * D := fun M Y D h => by
    rw [← Matrix.mul_assoc Gᴴ, Matrix.mul_assoc _ Y, h, ← Matrix.mul_assoc]
  have move' : ∀ Y D : Matrix (Fin 3) (Fin 3) ℂ, Y * G = G * D → Gᴴ * Y * G = Gᴴ * G * D := fun Y D h => by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc]
  -- the four kinds of quiet moves
  obtain ⟨Y₁, hY₁, e₁⟩ : ∃ Y ∈ quietMoves f A B, Gᴴ * Y * G = diagonal (fun i => (e i : ℂ)) := by
    obtain ⟨p, q, r, hw⟩ := through_three (w := fun i => e i / k i) inj
    refine ⟨p • (B * Bᴴ * (A * Aᴴ * (B * Bᴴ))) + q • (B * Bᴴ * (A * Aᴴ * (B * Bᴴ) * (A * Aᴴ * (B * Bᴴ)))) +
      r • (B * Bᴴ),
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (long_quiet hf A B h))
        (Submodule.smul_mem _ _ (longer_quiet hf A B h))) (Submodule.smul_mem _ _ (squares_quiet hf A B h).2), ?_⟩
    have h1 : diagonal (fun i => (e i : ℂ)) = diagonal (fun i => (k i : ℂ)) *
        diagonal (fun i => ((p * k i + q * k i ^ 2 + r : ℝ) : ℂ)) := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      rw [hw i, ← Complex.ofReal_mul, mul_div_cancel₀ _ (hk i)]
    rw [h1, diagonal_powers]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [move _ _ _ hT, move _ _ _ hTT, hQ]
  obtain ⟨Y₂, hY₂, e₂⟩ : ∃ Y ∈ quietMoves f A B, Gᴴ * Y * G = Gᴴ * G * diagonal (fun i => (d i : ℂ)) := by
    obtain ⟨p, q, r, hw⟩ := through_three (w := d) inj
    refine ⟨p • (A * Aᴴ * (B * Bᴴ)) + q • (A * Aᴴ * (B * Bᴴ) * (A * Aᴴ * (B * Bᴴ))) +
      r • (1 : Matrix (Fin 3) (Fin 3) ℂ),
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (product_quiet hf A B h))
        (Submodule.smul_mem _ _ (double_quiet hf A B h))) (Submodule.smul_mem _ _ (one_quiet hf A B h)), ?_⟩
    have h1 : diagonal (fun i => (d i : ℂ)) = diagonal (fun i => ((p * k i + q * k i ^ 2 + r : ℝ) : ℂ)) := by
      congr 1
      funext i
      rw [hw i]
    rw [h1, diagonal_powers]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [move' _ _ hT, move' _ _ hTT]
  have uA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 dA)
  have uB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.2 dB)
  have uB' : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.2 dB)
  have hI : (diagonal (fun i => (c i : ℂ) * Complex.I))ᴴ = -diagonal (fun i => (c i : ℂ) * Complex.I) := by
    rw [diagonal_conjTranspose, diagonal_neg]
    congr 1
    funext i
    simp
  obtain ⟨Y₃, hY₃, e₃⟩ : ∃ Y ∈ quietMoves f A B, Gᴴ * Y * G = Gᴴ * G * diagonal (fun i => (c i : ℂ) * Complex.I) := by
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = V * diagonal (fun i => (c i : ℂ) * Complex.I) * Vᴴ := ⟨_, rfl⟩
    have hZ' : Zᴴ = -Z := by
      rw [hZ, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hI, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.mul_assoc]
    have e : A * Z * A⁻¹ * G = G * diagonal (fun i => (c i : ℂ) * Complex.I) := by
      rw [hG, Matrix.mul_assoc _ A⁻¹, ← Matrix.mul_assoc A⁻¹, uA, Matrix.one_mul, hZ, Matrix.mul_assoc A,
        Matrix.mul_assoc _ Vᴴ,
        hV', Matrix.mul_one, Matrix.mul_assoc]
    obtain ⟨Y, hY⟩ : ∃ Y, Y = A * Z * A⁻¹ := ⟨_, rfl⟩
    rw [← hY] at e
    have hsum : B * Bᴴ * Y + Yᴴ * (B * Bᴴ) = 0 := by
      apply cancel
      have e' := congrArg conjTranspose e
      rw [conjTranspose_mul, conjTranspose_mul, hI] at e'
      have h1 : Gᴴ * (Yᴴ * (B * Bᴴ)) * G =
          -diagonal (fun i => (c i : ℂ) * Complex.I) * diagonal (fun i => (k i : ℂ)) := by
        rw [← Matrix.mul_assoc Gᴴ Yᴴ, e', Matrix.mul_assoc _ Gᴴ, Matrix.mul_assoc _ _ G, hQ]
      rw [Matrix.mul_add, Matrix.add_mul, move _ _ _ e, hQ, h1, Matrix.neg_mul, diagonal_mul_diagonal,
        diagonal_mul_diagonal, Matrix.mul_zero, Matrix.zero_mul, ← sub_eq_add_neg, sub_eq_zero]
      congr 1
      funext i
      ring
    refine ⟨Y, ?_, move' _ _ e⟩
    have h1 := turning_rests hf h (Z := 0) (Z' := Z) (Z'' := -(B⁻¹ * Yᴴ * B)) (by simp) hZ' (by
      have h2 : B⁻¹ * Yᴴ * B = B⁻¹ * (Yᴴ * (B * Bᴴ)) * (B⁻¹)ᴴ := by
        have h3 : Bᴴ * (B⁻¹)ᴴ = 1 := by rw [← conjTranspose_mul, uB, conjTranspose_one]
        calc B⁻¹ * Yᴴ * B = B⁻¹ * Yᴴ * B * (Bᴴ * (B⁻¹)ᴴ) := by rw [h3, Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [neg_neg, conjTranspose_neg, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      rw [h2, eq_neg_of_add_eq_zero_right hsum, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc B⁻¹,
        ← Matrix.mul_assoc B⁻¹, uB, Matrix.one_mul, Matrix.mul_assoc])
    change fderiv ℝ f (tablePoint A B) _ = 0
    have h4 : Y * A = 0 * A + A * Z := by
      rw [hY, Matrix.mul_assoc _ A⁻¹, uA, Matrix.mul_one, Matrix.zero_mul, zero_add]
    have h5 : -(Yᴴ * B) = 0 * B + B * -(B⁻¹ * Yᴴ * B) := by
      rw [Matrix.zero_mul, zero_add, Matrix.mul_neg, Matrix.mul_assoc B⁻¹, ← Matrix.mul_assoc B, uB', Matrix.one_mul]
    rw [h4, h5]
    exact h1
  have hY₄ := Submodule.smul_mem _ τ (squares_quiet hf A B h).1
  have e₄ : Gᴴ * (τ • (A * Aᴴ)) * G = τ • (Gᴴ * G * (Gᴴ * G)) := by
    rw [hP, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  have hY := Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hY₁ hY₂) hY₃) hY₄
  generalize hYdef : Y₁ + Y₂ + Y₃ + τ • (A * Aᴴ) = Y at hY
  have hM : Gᴴ * Y * G = diagonal (fun i => (e i : ℂ)) + Gᴴ * G * diagonal (fun i => (d i : ℂ)) +
      Gᴴ * G * diagonal (fun i => (c i : ℂ) * Complex.I) + τ • (Gᴴ * G * (Gᴴ * G)) := by
    rw [← hYdef, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
      e₁, e₂, e₃,
      e₄]
  have hXY : X + Xᴴ = Y + Yᴴ := by
    apply cancel
    rw [hE, ← hM, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_add Gᴴ Y,
      Matrix.add_mul,
      Matrix.mul_assoc Gᴴ Yᴴ]
  have hZ : (X - Y)ᴴ = -(X - Y) := by
    rw [conjTranspose_sub, neg_sub, sub_eq_sub_iff_add_eq_add, add_comm, hXY, add_comm]
  have h6 := Submodule.add_mem _ (turning_quiet hf h hZ) hY
  rwa [sub_add_cancel] at h6

/-- The difference `P Q - Q P` for the squares `P = A Aᴴ` and `Q = B Bᴴ` of the two tables. It is zero exactly if the
quarks do not mix. For three families its determinant is not zero exactly if matter and antimatter differ in their
mixing, and then no two quarks of one kind have the same mass (textbook, not formalised). -/
def mixingTable {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  A * Aᴴ * (B * Bᴴ) - B * Bᴴ * (A * Aᴴ)

/-- The sum of the `m`-th powers of the values of `C * Cᴴ`, divided by the `m`-th power of their sum. For three families
the numbers with `m = 2` and `m = 3` fix the ratios of the three values (textbook, not formalised). -/
noncomputable def powerRatio {N : ℕ} (m : ℕ) (C : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ((C * Cᴴ) ^ m).trace.re / (C * Cᴴ).trace.re ^ m

private theorem trace_turned {N : ℕ} {V : Matrix (Fin N) (Fin N) ℂ} (hV : Vᴴ * V = 1) (M : Matrix (Fin N) (Fin N) ℂ) :
    (V * M * Vᴴ).trace = M.trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]

private theorem mul_turned {N : ℕ} {V : Matrix (Fin N) (Fin N) ℂ} (hV : Vᴴ * V = 1) (M M' : Matrix (Fin N) (Fin N) ℂ) :
    V * M * Vᴴ * (V * M' * Vᴴ) = V * (M * M') * Vᴴ := by
  calc V * M * Vᴴ * (V * M' * Vᴴ) = V * M * (Vᴴ * V) * M' * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = V * (M * M') * Vᴴ := by rw [hV, Matrix.mul_one, Matrix.mul_assoc V]

/-- three numbers whose sums with the weights `1`, `k` and `k²` are zero are zero -/
private theorem three_sums {k x : Fin 3 → ℝ} (inj : Function.Injective k) (h0 : x 0 + x 1 + x 2 = 0)
    (h1 : k 0 * x 0 + k 1 * x 1 + k 2 * x 2 = 0) (h2 : k 0 ^ 2 * x 0 + k 1 ^ 2 * x 1 + k 2 ^ 2 * x 2 = 0) (i : Fin 3) :
    x i = 0 := by
  have n1 : k 0 - k 1 ≠ 0 := sub_ne_zero.2 (inj.ne (by decide))
  have n2 : k 0 - k 2 ≠ 0 := sub_ne_zero.2 (inj.ne (by decide))
  have n3 : k 1 - k 2 ≠ 0 := sub_ne_zero.2 (inj.ne (by decide))
  have e0 : x 0 = 0 := by
    have h : (k 0 - k 1) * (k 0 - k 2) * x 0 = 0 := by linear_combination h2 - (k 1 + k 2) * h1 + k 1 * k 2 * h0
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero n1 n2)
  have e1 : x 1 = 0 := by
    have h : (k 0 - k 1) * (k 1 - k 2) * x 1 = 0 := by linear_combination -h2 + (k 0 + k 2) * h1 - k 0 * k 2 * h0
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero n1 n3)
  have e2 : x 2 = 0 := by linarith
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

section smooth_tables

variable {N : ℕ} {F G : QuarkTables N → Matrix (Fin N) (Fin N) ℂ}

private theorem smooth_mul (hF : ∀ i j, ContDiff ℝ 2 fun p => F p i j) (hG : ∀ i j, ContDiff ℝ 2 fun p => G p i j)
    (i j : Fin N) : ContDiff ℝ 2 fun p => (F p * G p) i j := by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (hF i k).mul (hG k j)

private theorem smooth_adjoint (hF : ∀ i j, ContDiff ℝ 2 fun p => F p i j) (i j : Fin N) :
    ContDiff ℝ 2 fun p => (F p)ᴴ i j := Complex.conjCLE.contDiff.comp (hF j i)

private theorem smooth_pow (hF : ∀ i j, ContDiff ℝ 2 fun p => F p i j) (m : ℕ) :
    ∀ i j, ContDiff ℝ 2 fun p => (F p ^ m) i j := by
  induction m with
  | zero => exact fun i j => by simpa only [pow_zero] using contDiff_const
  | succ m ih => exact fun i j => by simpa only [pow_succ] using smooth_mul ih hF i j

private theorem smooth_trace (hF : ∀ i j, ContDiff ℝ 2 fun p => F p i j) : ContDiff ℝ 2 fun p => (F p).trace.re :=
  Complex.reCLM.contDiff.comp (ContDiff.sum fun i _ => hF i i)

private theorem smooth_tables (i j : Fin N) : (ContDiff ℝ 2 fun p : QuarkTables N => of p.1 i j) ∧
    ContDiff ℝ 2 fun p : QuarkTables N => of p.2 i j :=
  ⟨contDiff_pi.1 (contDiff_pi.1 contDiff_fst i) j, contDiff_pi.1 (contDiff_pi.1 contDiff_snd i) j⟩

end smooth_tables

/-- a table that only gets a common factor: its powers do as well -/
private theorem power_scales {N : ℕ} {K : ℝ → Matrix (Fin N) (Fin N) ℂ} {c t : ℝ}
    (hK : ∀ i j, HasDerivAt (fun u => K u i j) ((c • K t) i j) t) (m : ℕ) :
    ∀ i j, HasDerivAt (fun u => (K u ^ m) i j) (((m * c) • K t ^ m) i j) t := by
  induction m with
  | zero =>
    intro i j
    simpa only [pow_zero, Nat.cast_zero, zero_mul, zero_smul, Matrix.zero_apply] using
      hasDerivAt_const t ((1 : Matrix (Fin N) (Fin N) ℂ) i j)
  | succ m ih =>
    intro i j
    have h := entries_mul ih hK i j
    simp only [← pow_succ] at h
    refine h.congr_deriv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← pow_succ, ← add_smul]
    push_cast
    ring_nf

/-- **The ratios of the values of the product of the quarks' two tables are the same at every energy, to first order in
the Standard Model and for any number of families.** The product table is `Aᴴ * B`, and the numbers `powerRatio m` are
made of these ratios. The worlds are those on which the product table is not zero. So numbers as in `SteadyNumber`
exist. -/
theorem product_ratios_are_steady (N m : ℕ) :
    SteadyNumber StandardModelRuns {p : QuarkTables N | ((of p.1)ᴴ * of p.2 * ((of p.1)ᴴ * of p.2)ᴴ).trace.re ≠ 0}
      (fun p => powerRatio m ((of p.1)ᴴ * of p.2)) := by
  have sC := smooth_mul (smooth_adjoint fun i j => (smooth_tables (N := N) i j).1) fun i j => (smooth_tables i j).2
  have sK := smooth_mul sC (smooth_adjoint sC)
  refine ⟨isOpen_ne_fun (smooth_trace sK).continuous continuous_const, ?_, ?_, ?_⟩
  · exact (smooth_trace (smooth_pow sK m)).contDiffOn.div ((smooth_trace sK).pow m).contDiffOn
      fun p hp => pow_ne_zero m hp
  · intro A B U V V' _ hU hV hV'
    have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
    have e : (U * A * V)ᴴ * (U * B * V') * ((U * A * V)ᴴ * (U * B * V'))ᴴ = Vᴴ * (Aᴴ * B * (Aᴴ * B)ᴴ) * Vᴴᴴ := by
      have e1 : (U * A * V)ᴴ * (U * B * V') = Vᴴ * (Aᴴ * B) * V' := by
        calc (U * A * V)ᴴ * (U * B * V') = Vᴴ * (Aᴴ * (Uᴴ * U) * B) * V' := by
              rw [conjTranspose_mul, conjTranspose_mul]
              simp only [Matrix.mul_assoc]
          _ = Vᴴ * (Aᴴ * B) * V' := by rw [hU', Matrix.mul_one]
      calc (U * A * V)ᴴ * (U * B * V') * ((U * A * V)ᴴ * (U * B * V'))ᴴ
          = Vᴴ * (Aᴴ * B * (V' * V'ᴴ) * (Aᴴ * B)ᴴ) * Vᴴᴴ := by
            rw [e1, conjTranspose_mul (Vᴴ * (Aᴴ * B)), conjTranspose_mul Vᴴ]
            simp only [Matrix.mul_assoc]
        _ = Vᴴ * (Aᴴ * B * (Aᴴ * B)ᴴ) * Vᴴᴴ := by rw [hV', Matrix.mul_one]
    have hp : ∀ M : Matrix (Fin N) (Fin N) ℂ, ∀ m : ℕ, (Vᴴ * M * Vᴴᴴ) ^ m = Vᴴ * M ^ m * Vᴴᴴ := by
      intro M m
      induction m with
      | zero => rw [pow_zero, pow_zero, Matrix.mul_one, conjTranspose_conjTranspose, mul_eq_one_comm.1 hV]
      | succ m ih => rw [pow_succ, ih, mul_turned (by rw [conjTranspose_conjTranspose]; exact hV), ← pow_succ]
    change powerRatio m ((U * A * V)ᴴ * (U * B * V')) = powerRatio m (Aᴴ * B)
    have hV'' : Vᴴᴴ * Vᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hV
    rw [powerRatio, powerRatio, e, hp, trace_turned hV'', trace_turned hV'']
  · intro A B g e t hg he h hr
    obtain ⟨a, b, hr'⟩ : ∃ a b : ℝ, RunsAt (3 / 2) (-(3 / 2)) (3 / 2) (-(3 / 2)) a b A B t := ⟨_, _, hr⟩
    have hC : ∀ i j, HasDerivAt (fun u => ((A u)ᴴ * B u) i j) (((a + b) • ((A t)ᴴ * B t)) i j) t := by
      intro i j
      refine (entries_mul (entries_adjoint fun i j => (hr' i j).1) (fun i j => (hr' i j).2) i j).congr_deriv ?_
      have e : energyDrift (3 / 2) (-(3 / 2)) a (A t) (B t) + energyDrift (3 / 2) (-(3 / 2)) b (B t) (A t) =
          (a + b) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
        ext i j
        simp only [energyDrift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
        push_cast
        ring
      rw [conjTranspose_mul, drift_adjoint, Matrix.mul_assoc, ← Matrix.mul_add, ← Matrix.add_mul, e, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_smul]
    have hK : ∀ i j, HasDerivAt (fun u => ((A u)ᴴ * B u * ((A u)ᴴ * B u)ᴴ) i j)
        (((2 * (a + b)) • ((A t)ᴴ * B t * ((A t)ᴴ * B t)ᴴ)) i j) t := by
      intro i j
      refine (entries_mul hC (entries_adjoint hC) i j).congr_deriv ?_
      rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, ← two_smul ℝ, smul_smul]
    have hp := entries_trace (power_scales hK m)
    have h1 := (entries_trace hK).fun_pow m
    change HasDerivAt (fun u => powerRatio m ((A u)ᴴ * B u)) 0 t
    refine (hp.div h1 (pow_ne_zero m h)).congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    rw [trace_smul, trace_smul, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
    rcases m with _ | m
    · simp
    · rw [Nat.add_sub_cancel]
      push_cast
      ring

/-- the determinant along a path -/
private theorem det_runs {N : ℕ} {M : ℝ → Matrix (Fin N) (Fin N) ℂ} {Y : Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun u => M u i j) ((Y * M t) i j) t) :
    HasDerivAt (fun u => (M u).det) (Y.trace * (M t).det) t := by
  let F : ContinuousMultilinearMap ℂ (fun _ : Fin N => Fin N → ℂ) ℂ :=
    ⟨(detRowAlternating : (Fin N → ℂ) [⋀^Fin N]→ₗ[ℂ] ℂ).toMultilinearMap, Continuous.matrix_det continuous_id⟩
  have h1 : HasDerivAt (fun u => (fun i => M u i : Fin N → Fin N → ℂ)) (fun i => (Y * M t) i) t :=
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hM i j
  have h2 := ((F.hasFDerivAt (x := fun i => M t i)).restrictScalars ℝ).comp_hasDerivAt t h1
  refine h2.congr_deriv ?_
  change F.linearDeriv (fun i => M t i) (fun i => (Y * M t) i) = _
  rw [ContinuousMultilinearMap.linearDeriv_apply, trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 : (Y * M t) i = ∑ k, Y i k • M t k := by
    funext j
    simp [mul_apply, Finset.sum_apply]
  change ((M t).updateRow i ((Y * M t) i)).det = _
  rw [h3, det_updateRow_sum, diag_apply, smul_eq_mul]

private theorem size_runs {z : ℝ → ℂ} {c : ℂ} {t : ℝ} (h : HasDerivAt z (c * z t) t) :
    HasDerivAt (fun u => Complex.normSq (z u)) (2 * c.re * Complex.normSq (z t)) t := by
  have h1 : HasDerivAt (fun u => (z u).re) (c * z t).re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have h2 : HasDerivAt (fun u => (z u).im) (c * z t).im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  simp only [Complex.normSq_apply]
  refine ((h1.fun_mul h1).fun_add (h2.fun_mul h2)).congr_deriv ?_
  rw [Complex.mul_re, Complex.mul_im]
  ring

private theorem turned_det_runs {N : ℕ} {M : ℝ → Matrix (Fin N) (Fin N) ℂ} {Y : Matrix (Fin N) (Fin N) ℂ} {c t : ℝ}
    (hd : (M t).det ≠ 0) (hM : ∀ i j, HasDerivAt (fun u => M u i j) ((Y * M t + M t * Y + c • M t) i j) t) :
    HasDerivAt (fun u => Complex.normSq (M u).det) (2 * (2 * Y.trace.re + N * c) * Complex.normSq (M t).det) t := by
  have u1 : (M t)⁻¹ * M t = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd)
  have h1 := det_runs (M := M) (Y := Y + M t * Y * (M t)⁻¹ + c • 1) (t := t) fun i j => (hM i j).congr_deriv (by
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc _ (M t)⁻¹, u1, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul])
  refine (size_runs h1).congr_deriv ?_
  have h2 : (Y + M t * Y * (M t)⁻¹ + c • (1 : Matrix (Fin N) (Fin N) ℂ)).trace.re = 2 * Y.trace.re + N * c := by
    rw [trace_add, trace_add, trace_mul_comm, ← Matrix.mul_assoc, u1, Matrix.one_mul, trace_smul, trace_one,
      Fintype.card_fin, Complex.add_re, Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.natCast_re]
    ring
  rw [h2]

/-- The same difference for the products taken twice: `P Q P Q - Q P Q P`. -/
def longMixingTable {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  A * Aᴴ * (B * Bᴴ) * (A * Aᴴ * (B * Bᴴ)) - B * Bᴴ * (A * Aᴴ) * (B * Bᴴ * (A * Aᴴ))

/-- The determinants of `mixingTable` and `longMixingTable`, compared in such a way that a common factor of `P Q` and
`Q P` drops out. -/
noncomputable def mixingRatio {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  Complex.normSq (longMixingTable A B).det /
    (Complex.normSq (mixingTable A B).det * (A * Aᴴ * (B * Bᴴ)).trace.re ^ (2 * N))

private theorem smooth_sub {N : ℕ} {F G : QuarkTables N → Matrix (Fin N) (Fin N) ℂ}
    (hF : ∀ i j, ContDiff ℝ 2 fun p => F p i j) (hG : ∀ i j, ContDiff ℝ 2 fun p => G p i j) (i j : Fin N) :
    ContDiff ℝ 2 fun p => (F p - G p) i j := (hF i j).sub (hG i j)

private theorem smooth_det {N : ℕ} {F : QuarkTables N → Matrix (Fin N) (Fin N) ℂ}
    (hF : ∀ i j, ContDiff ℝ 2 fun p => F p i j) : ContDiff ℝ 2 fun p => Complex.normSq (F p).det := by
  have h1 : ContDiff ℝ 2 fun p => (F p).det := by
    simp only [det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hF (σ i) i)
  have h2 : ContDiff ℝ 2 fun p => (F p).det.re := Complex.reCLM.contDiff.comp h1
  have h3 : ContDiff ℝ 2 fun p => (F p).det.im := Complex.imCLM.contDiff.comp h1
  simp only [Complex.normSq_apply]
  exact (h2.mul h2).add (h3.mul h3)

private theorem drift_real {N : ℕ} (r s a : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    energyDrift r s a A B = r • (A * Aᴴ) + s • (B * Bᴴ) + a • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i j
  simp only [energyDrift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]

/-- how the two products of the squares run in the Standard Model -/
private theorem mixing_runs {N : ℕ} {A B : ℝ → Matrix (Fin N) (Fin N) ℂ} {a b t : ℝ}
    (h : RunsAt (3 / 2) (-(3 / 2)) (3 / 2) (-(3 / 2)) a b A B t) :
    (∀ i j, HasDerivAt (fun u => mixingTable (A u) (B u) i j)
      ((((3 / 2 : ℝ) • (A t * (A t)ᴴ + B t * (B t)ᴴ)) * mixingTable (A t) (B t) + mixingTable (A t) (B t) *
        ((3 / 2 : ℝ) • (A t * (A t)ᴴ + B t * (B t)ᴴ)) + (2 * (a + b)) • mixingTable (A t) (B t)) i j) t) ∧
    (∀ i j, HasDerivAt (fun u => longMixingTable (A u) (B u) i j)
      ((((3 / 2 : ℝ) • (A t * (A t)ᴴ + B t * (B t)ᴴ)) * longMixingTable (A t) (B t) + longMixingTable (A t) (B t) *
        ((3 / 2 : ℝ) • (A t * (A t)ᴴ + B t * (B t)ᴴ)) + (4 * (a + b)) • longMixingTable (A t) (B t)) i j) t) ∧
    HasDerivAt (fun u => (A u * (A u)ᴴ * (B u * (B u)ᴴ)).trace.re)
      (2 * (a + b) * (A t * (A t)ᴴ * (B t * (B t)ᴴ)).trace.re) t := by
  have run : ∀ (A B : ℝ → Matrix (Fin N) (Fin N) ℂ) (a : ℝ), (∀ i j, HasDerivAt (fun u => A u i j)
      ((energyDrift (3 / 2) (-(3 / 2)) a (A t) (B t) * A t) i j) t) → ∀ i j, HasDerivAt (fun u => (A u * (A u)ᴴ) i j)
      (((3 : ℝ) • (A t * (A t)ᴴ * (A t * (A t)ᴴ)) - (3 / 2 : ℝ) • (B t * (B t)ᴴ * (A t * (A t)ᴴ)) -
        (3 / 2 : ℝ) • (A t * (A t)ᴴ * (B t * (B t)ᴴ)) + (2 * a) • (A t * (A t)ᴴ)) i j) t := by
    intro A B a hA i j
    refine (entries_mul hA (entries_adjoint hA) i j).congr_deriv ?_
    rw [conjTranspose_mul, drift_adjoint, Matrix.mul_assoc, ← Matrix.mul_assoc (A t) (A t)ᴴ]
    rw [drift_real]
    generalize A t * (A t)ᴴ = P
    generalize B t * (B t)ᴴ = Q
    refine congrFun (congrFun (?_ : (_ + _ : Matrix (Fin N) (Fin N) ℂ) = _) i) j
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    module
  have hP := run A B a fun i j => (h i j).1
  have hQ := run B A b fun i j => (h i j).2
  have hT := entries_mul hP hQ
  have hS := entries_mul hQ hP
  refine ⟨fun i j => ((hT i j).sub (hS i j)).congr_deriv ?_,
    fun i j => ((entries_mul hT hT i j).sub (entries_mul hS hS i j)).congr_deriv ?_, (entries_trace hT).congr_deriv ?_⟩
  · rw [mixingTable]
    generalize A t * (A t)ᴴ = P
    generalize B t * (B t)ᴴ = Q
    refine congrFun (congrFun (?_ : (_ - _ : Matrix (Fin N) (Fin N) ℂ) = _) i) j
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
    module
  · rw [longMixingTable]
    generalize A t * (A t)ᴴ = P
    generalize B t * (B t)ᴴ = Q
    refine congrFun (congrFun (?_ : (_ - _ : Matrix (Fin N) (Fin N) ℂ) = _) i) j
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
    module
  · generalize A t * (A t)ᴴ = P
    generalize B t * (B t)ᴴ = Q
    have e : ((3 : ℝ) • (P * P) - (3 / 2 : ℝ) • (Q * P) - (3 / 2 : ℝ) • (P * Q) + (2 * a) • P) * Q +
        P * ((3 : ℝ) • (Q * Q) - (3 / 2 : ℝ) • (P * Q) - (3 / 2 : ℝ) • (Q * P) + (2 * b) • Q) =
        (3 / 2 : ℝ) • (P * (P * Q) - P * Q * P) + (3 / 2 : ℝ) • (P * Q * Q - Q * (P * Q)) +
          (2 * (a + b)) • (P * Q) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc]
      module
    rw [e, trace_add, trace_add, trace_smul, trace_smul, trace_smul, trace_sub, trace_sub, trace_mul_comm P (P * Q),
      trace_mul_comm Q (P * Q), sub_self, sub_self, smul_zero, zero_add, zero_add, Complex.smul_re, smul_eq_mul]

/-- **A comparison of two determinants made of the quarks' two tables is the same at every energy, to first order in the
Standard Model and for any number of families.** The number is `mixingRatio`, on the worlds where the three numbers in
it are not zero. For three families it follows the two ratios of the product table, as long as no quark is massless, by
`steady_numbers_follow_two_ratios`. For four families it does not (`four_families_allow_more`). -/
theorem mixing_ratio_is_steady (N : ℕ) :
    SteadyNumber StandardModelRuns {p : QuarkTables N | (mixingTable (of p.1) (of p.2)).det ≠ 0 ∧
        (longMixingTable (of p.1) (of p.2)).det ≠ 0 ∧
      (of p.1 * (of p.1)ᴴ * (of p.2 * (of p.2)ᴴ)).trace.re ≠ 0} (fun p => mixingRatio (of p.1) (of p.2)) := by
  have sA := fun i j => (smooth_tables (N := N) i j).1
  have sB := fun i j => (smooth_tables (N := N) i j).2
  have sP := smooth_mul sA (smooth_adjoint sA)
  have sQ := smooth_mul sB (smooth_adjoint sB)
  have sM : ∀ i j, ContDiff ℝ 2 fun p : QuarkTables N => mixingTable (of p.1) (of p.2) i j :=
    smooth_sub (smooth_mul sP sQ) (smooth_mul sQ sP)
  have sL : ∀ i j, ContDiff ℝ 2 fun p : QuarkTables N => longMixingTable (of p.1) (of p.2) i j :=
    smooth_sub (smooth_mul (smooth_mul sP sQ) (smooth_mul sP sQ)) (smooth_mul (smooth_mul sQ sP) (smooth_mul sQ sP))
  have sT := smooth_trace (smooth_mul sP sQ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have o1 := isOpen_ne_fun (smooth_det sM).continuous (continuous_const (y := (0 : ℝ)))
    have o2 := isOpen_ne_fun (smooth_det sL).continuous (continuous_const (y := (0 : ℝ)))
    have o3 := isOpen_ne_fun sT.continuous (continuous_const (y := (0 : ℝ)))
    have e := o1.inter (o2.inter o3)
    simp only [ne_eq, Complex.normSq_eq_zero] at e
    exact e
  · refine (smooth_det sL).contDiffOn.div ((smooth_det sM).mul (sT.pow (2 * N))).contDiffOn fun p hp => ?_
    exact mul_ne_zero (fun h0 => hp.1 (Complex.normSq_eq_zero.1 h0)) (pow_ne_zero _ hp.2.2)
  · intro A B U V V' _ hU hV hV'
    have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
    have sq : ∀ A V : Matrix (Fin N) (Fin N) ℂ, V * Vᴴ = 1 → U * A * V * (U * A * V)ᴴ = U * (A * Aᴴ) * Uᴴ := by
      intro A V hV
      calc U * A * V * (U * A * V)ᴴ = U * (A * (V * Vᴴ) * Aᴴ) * Uᴴ := by
            rw [conjTranspose_mul, conjTranspose_mul]
            simp only [Matrix.mul_assoc]
        _ = U * (A * Aᴴ) * Uᴴ := by rw [hV, Matrix.mul_one]
    have dt : ∀ M : Matrix (Fin N) (Fin N) ℂ, (U * M * Uᴴ).det = M.det := by
      intro M
      rw [det_mul, det_mul, mul_right_comm, ← det_mul, hU, det_one, one_mul]
    change mixingRatio (U * A * V) (U * B * V') = mixingRatio A B
    have e1 : mixingTable (U * A * V) (U * B * V') = U * mixingTable A B * Uᴴ := by
      rw [mixingTable, mixingTable, sq A V hV, sq B V' hV', mul_turned hU', mul_turned hU',
        Matrix.mul_sub, Matrix.sub_mul]
    have e2 : longMixingTable (U * A * V) (U * B * V') = U * longMixingTable A B * Uᴴ := by
      rw [longMixingTable, longMixingTable, sq A V hV, sq B V' hV', mul_turned hU', mul_turned hU', mul_turned hU',
        mul_turned hU', Matrix.mul_sub, Matrix.sub_mul]
    rw [mixingRatio, mixingRatio, e1, e2, dt, dt, sq A V hV, sq B V' hV', mul_turned hU', trace_turned hU']
  · intro A B g e t hg he h hr
    obtain ⟨a, b, hr'⟩ : ∃ a b : ℝ, RunsAt (3 / 2) (-(3 / 2)) (3 / 2) (-(3 / 2)) a b A B t := ⟨_, _, hr⟩
    obtain ⟨h1, h2, h3⟩ := mixing_runs hr'
    have d1 := turned_det_runs (M := fun u => mixingTable (A u) (B u)) h.1 h1
    have d2 := turned_det_runs (M := fun u => longMixingTable (A u) (B u)) h.2.1 h2
    have d3 := h3.fun_pow (2 * N)
    change HasDerivAt (fun u => mixingRatio (A u) (B u)) 0 t
    refine (d2.fun_div (d1.fun_mul d3) ?_).congr_deriv ?_
    · exact mul_ne_zero (fun h0 => h.1 (Complex.normSq_eq_zero.1 h0)) (pow_ne_zero _ h.2.2)
    · rw [div_eq_zero_iff]
      left
      rcases N with _ | N
      · simp
      · have e3 : 2 * (N + 1) - 1 = 2 * N + 1 := by omega
        rw [e3]
        push_cast
        ring

/-- four families tied in pairs: 1 with 3 and 2 with 4, and with the strength `y` also 1 with 4 and 2 with 3 -/
private noncomputable def tied (y : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 1, 0; 0, 1, 0, 1; 0, 0, 1, 0; 0, 0, 0, 1] + y • !![0, 0, 0, 1; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- the same with the opposite ties -/
private noncomputable def untied (y : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, -1, 0; 0, 1, 0, -1; 0, 0, 1, 0; 0, 0, 0, 1] + y • !![0, 0, 0, -1; 0, 0, -1, 0; 0, 0, 0, 0; 0, 0, 0, 0]

private theorem untied_tied (y : ℝ) : untied y * tied y = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tied, untied, Matrix.mul_apply, Fin.sum_univ_four]

private theorem tied_det (y : ℝ) : (tied y).det = 1 ∧ (untied y).det = 1 := by
  constructor <;> simp [tied, untied, det_succ_row_zero, Fin.sum_univ_succ]

/-- the two squares seen from the directions of the product table -/
private theorem framed {N : ℕ} {A A' D : Matrix (Fin N) (Fin N) ℂ} (h : A' * A = 1) :
    mixingTable A (A'ᴴ * D) = A'ᴴ * (Aᴴ * A * (D * Dᴴ) - D * Dᴴ * (Aᴴ * A)) * A' ∧
    longMixingTable A (A'ᴴ * D) = A'ᴴ * (Aᴴ * A * (D * Dᴴ * (D * Dᴴ)) - D * Dᴴ * (D * Dᴴ) * (Aᴴ * A)) * A' ∧
    (A * Aᴴ * (A'ᴴ * D * (A'ᴴ * D)ᴴ)).trace = (D * Dᴴ).trace := by
  have h1 : Aᴴ * A'ᴴ = 1 := by rw [← conjTranspose_mul, h, conjTranspose_one]
  have h2 : A'ᴴ * Aᴴ = 1 := by rw [← conjTranspose_mul, mul_eq_one_comm.1 h, conjTranspose_one]
  have hQ : A'ᴴ * D * (A'ᴴ * D)ᴴ = A'ᴴ * (D * Dᴴ) * A' := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hPQ : A * Aᴴ * (A'ᴴ * (D * Dᴴ) * A') = A * (D * Dᴴ) * A' := by
    calc A * Aᴴ * (A'ᴴ * (D * Dᴴ) * A') = A * (Aᴴ * A'ᴴ) * (D * Dᴴ) * A' := by simp only [Matrix.mul_assoc]
      _ = A * (D * Dᴴ) * A' := by rw [h1, Matrix.mul_one]
  have hQP : A'ᴴ * (D * Dᴴ) * A' * (A * Aᴴ) = A'ᴴ * (D * Dᴴ) * Aᴴ := by
    calc A'ᴴ * (D * Dᴴ) * A' * (A * Aᴴ) = A'ᴴ * (D * Dᴴ) * (A' * A) * Aᴴ := by simp only [Matrix.mul_assoc]
      _ = A'ᴴ * (D * Dᴴ) * Aᴴ := by rw [h, Matrix.mul_one]
  have both : ∀ K : Matrix (Fin N) (Fin N) ℂ, A * K * A' - A'ᴴ * K * Aᴴ = A'ᴴ * (Aᴴ * A * K - K * (Aᴴ * A)) * A' := by
    intro K
    have h3 : A'ᴴ * (Aᴴ * A * K - K * (Aᴴ * A)) * A' = A'ᴴ * Aᴴ * (A * K * A') - A'ᴴ * K * Aᴴ * (A * A') := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
    rw [h3, h2, mul_eq_one_comm.1 h, Matrix.one_mul, Matrix.mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [mixingTable, hQ, hPQ, hQP, both]
  · have h4 : A * (D * Dᴴ) * A' * (A * (D * Dᴴ) * A') = A * (D * Dᴴ * (D * Dᴴ)) * A' := by
      calc A * (D * Dᴴ) * A' * (A * (D * Dᴴ) * A') = A * (D * Dᴴ) * (A' * A) * (D * Dᴴ) * A' := by
            simp only [Matrix.mul_assoc]
        _ = A * (D * Dᴴ * (D * Dᴴ)) * A' := by
            rw [h, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    have h5 : A'ᴴ * (D * Dᴴ) * Aᴴ * (A'ᴴ * (D * Dᴴ) * Aᴴ) = A'ᴴ * (D * Dᴴ * (D * Dᴴ)) * Aᴴ := by
      calc A'ᴴ * (D * Dᴴ) * Aᴴ * (A'ᴴ * (D * Dᴴ) * Aᴴ) = A'ᴴ * (D * Dᴴ) * (Aᴴ * A'ᴴ) * (D * Dᴴ) * Aᴴ := by
            simp only [Matrix.mul_assoc]
        _ = A'ᴴ * (D * Dᴴ * (D * Dᴴ)) * Aᴴ := by
            rw [h1, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    rw [longMixingTable, hQ, hPQ, hQP, h4, h5, both]
  · rw [hQ, hPQ, trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

private theorem tied_mixing (y : ℝ) (k : Fin 4 → ℂ) :
    ((tied y)ᴴ * tied y * diagonal k - diagonal k * ((tied y)ᴴ * tied y)).det =
      ((k 2 - k 0) * (k 3 - k 1) - (y : ℂ) ^ 2 * (k 3 - k 0) * (k 2 - k 1)) ^ 2 := by
  have e : (tied y)ᴴ * tied y * diagonal k - diagonal k * ((tied y)ᴴ * tied y) =
      !![0, 0, k 2 - k 0, y * (k 3 - k 0); 0, 0, y * (k 2 - k 1), k 3 - k 1;
        k 0 - k 2, y * (k 1 - k 2), 0, 2 * y * (k 3 - k 2); y * (k 0 - k 3), k 1 - k 3, 2 * y * (k 2 - k 3), 0] := by
    ext i j
    rw [Matrix.sub_apply, mul_diagonal, diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp [tied, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have h1 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := rfl
  have h2 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := rfl
  rw [e]
  simp [det_succ_row_zero, Fin.sum_univ_succ, h1, h2]
  ring

/-- **With four families there would be more numbers that are the same at every energy, to first order in the Standard
Model: one of them changes along a path of worlds on which the product of the quarks' two tables stays the same.** On
this path no quark is massless, so the demands of `steady_numbers_follow_two_ratios` are met, and its statement fails
for four families. This does not explain why there are three families. -/
theorem four_families_allow_more : ∃ (W : Set (QuarkTables 4)) (f : QuarkTables 4 → ℝ),
    SteadyNumber StandardModelRuns W f ∧
    ∃ A B A' B' : ℝ → Matrix (Fin 4) (Fin 4) ℂ, (∀ t i j, HasDerivAt (fun u => A u i j) (A' t i j) t) ∧
      (∀ t i j, HasDerivAt (fun u => B u i j) (B' t i j) t) ∧ (∀ t, tablePoint (A t) (B t) ∈ W ∧ (A t).det ≠ 0 ∧
        (B t).det ≠ 0 ∧ (mixingTable (A t) (B t)).det ≠ 0 ∧ (A t)ᴴ * B t = (A 0)ᴴ * B 0) ∧
      ∃ t, f (tablePoint (A t) (B t)) ≠ f (tablePoint (A 0) (B 0)) := by
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin 4) (Fin 4) ℂ, D = diagonal ![1, 2, 3, 4] := ⟨_, rfl⟩
  have hK : D * Dᴴ = diagonal ![1, 4, 9, 16] := by
    rw [hD, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp <;> norm_num
  have hK2 : D * Dᴴ * (D * Dᴴ) = diagonal ![1, 16, 81, 256] := by
    rw [hK, diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp <;> norm_num
  have path : ∀ (X Y : Matrix (Fin 4) (Fin 4) ℂ) (t : ℝ) (i j : Fin 4),
      HasDerivAt (fun u => (X + Real.sin u • Y) i j) ((Real.cos t • Y) i j) t := fun X Y t i j =>
    ((Real.hasDerivAt_sin t).smul_const (Y i j)).const_add (X i j)
  have numbers : ∀ y : ℝ, (mixingTable (tied y) ((untied y)ᴴ * D)).det = (((96 - 75 * y ^ 2) ^ 2 : ℝ) : ℂ) ∧
      (longMixingTable (tied y) ((untied y)ᴴ * D)).det = (((19200 - 16575 * y ^ 2) ^ 2 : ℝ) : ℂ) ∧
      (tied y * (tied y)ᴴ * ((untied y)ᴴ * D * ((untied y)ᴴ * D)ᴴ)).trace.re = 30 := by
    intro y
    obtain ⟨h1, h2, h3⟩ := framed (D := D) (untied_tied y)
    have d : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, ((untied y)ᴴ * M * untied y).det = M.det := fun M => by
      rw [det_mul, det_mul, det_conjTranspose, (tied_det y).2, star_one, one_mul, mul_one]
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, d, hK, tied_mixing]
      simp
      ring
    · rw [h2, d, hK2, tied_mixing]
      simp
      ring
    · rw [h3, hK, trace_diagonal]
      simp [Fin.sum_univ_four]
      norm_num
  have small : ∀ t : ℝ, Real.sin t ^ 2 ≤ 1 := Real.sin_sq_le_one
  refine ⟨_, _, mixing_ratio_is_steady 4, fun t => tied (Real.sin t), fun t => (untied (Real.sin t))ᴴ * D,
    fun t => Real.cos t • !![0, 0, 0, 1; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    fun t => (Real.cos t • !![0, 0, 0, -1; 0, 0, -1, 0; 0, 0, 0, 0; 0, 0, 0, 0])ᴴ * D, fun t => path _ _ t, ?_, ?_, ?_⟩
  · intro t i j
    have h1 := entries_mul (entries_adjoint (path !![1, 0, -1, 0; 0, 1, 0, -1; 0, 0, 1, 0; 0, 0, 0, 1]
      !![0, 0, 0, -1; 0, 0, -1, 0; 0, 0, 0, 0; 0, 0, 0, 0] t)) (G := fun _ => D) (G' := 0) (t := t)
      (fun i j => hasDerivAt_const t (D i j)) i j
    rw [Matrix.mul_zero, add_zero] at h1
    exact h1
  · intro t
    obtain ⟨h1, h2, h3⟩ := numbers (Real.sin t)
    have hs := small t
    have n1 : (mixingTable (tied (Real.sin t)) ((untied (Real.sin t))ᴴ * D)).det ≠ 0 := by
      rw [h1]
      exact_mod_cast pow_ne_zero 2 (by nlinarith : 96 - 75 * Real.sin t ^ 2 ≠ 0)
    have n2 : (longMixingTable (tied (Real.sin t)) ((untied (Real.sin t))ᴴ * D)).det ≠ 0 := by
      rw [h2]
      exact_mod_cast pow_ne_zero 2 (by nlinarith : 19200 - 16575 * Real.sin t ^ 2 ≠ 0)
    have pr : ∀ y, (tied y)ᴴ * ((untied y)ᴴ * D) = D := fun y => by
      rw [← Matrix.mul_assoc, ← conjTranspose_mul, untied_tied, conjTranspose_one, Matrix.one_mul]
    refine ⟨⟨n1, n2, ?_⟩, ?_, ?_, n1, ?_⟩
    · change (tied (Real.sin t) * (tied (Real.sin t))ᴴ * ((untied (Real.sin t))ᴴ * D *
        ((untied (Real.sin t))ᴴ * D)ᴴ)).trace.re ≠ 0
      rw [h3]
      norm_num
    · rw [(tied_det _).1]
      exact one_ne_zero
    · rw [det_mul, det_conjTranspose, (tied_det _).2, star_one, one_mul, hD, det_diagonal]
      simp [Fin.prod_univ_four]
    · rw [pr, pr]
  · refine ⟨Real.pi / 2, ?_⟩
    change mixingRatio (tied (Real.sin (Real.pi / 2))) ((untied (Real.sin (Real.pi / 2)))ᴴ * D) ≠
      mixingRatio (tied (Real.sin 0)) ((untied (Real.sin 0))ᴴ * D)
    obtain ⟨h1, h2, h3⟩ := numbers (Real.sin (Real.pi / 2))
    obtain ⟨k1, k2, k3⟩ := numbers (Real.sin 0)
    rw [mixingRatio, mixingRatio, h1, h2, h3, k1, k2, k3, Real.sin_pi_div_two, Real.sin_zero]
    simp only [Complex.normSq_ofReal]
    norm_num

end PureNumbersAndEnergy

/-! ### Every world without a massless quark, and other theories

`all_quiet` needs that matter and antimatter differ in the mixing of the quarks. This demand can be dropped: the
determinant of `mixingTable` is made of the entries of the tables by sums and products, and it is not zero at one world
with small whole numbers. So it is not zero at worlds as close as one likes to any given world, and what a smooth number
does there, it also does at the given world.

With two Higgs fields, or with supersymmetry, a quark of the same kind counts three times as much in the equations as
one of the other kind, and with the same sign. The equations and their brackets then give ten moves along which a steady
number rests. A move is written here as a pair of words in the squares of the two tables. Together with the turnings
these moves fill every direction at the world with small whole numbers: this is a statement about a table of 18 times 18
whole numbers, and it is enough to know their remainders after division by five.
-/

section EveryWorldAndOtherTheories

open Matrix Filter Topology

/-- what holds wherever an analytic number is not zero holds everywhere -/
private theorem zero_everywhere {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    {W : Set E} (hW : IsOpen W) {D : E → ℝ} (hD : AnalyticOnNhd ℝ D Set.univ) {x₀ : E} (h0 : D x₀ ≠ 0) {g : E → F}
    (hg : ContinuousOn g W) (h : ∀ x ∈ W, D x ≠ 0 → g x = 0) {x : E} (hx : x ∈ W) : g x = 0 := by
  by_contra hne
  have h1 : ∀ᶠ y in 𝓝 x, g y ≠ 0 := ((hg x hx).continuousAt (hW.mem_nhds hx)).eventually_ne hne
  have h2 : D =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h1, hW.mem_nhds hx] with y hy hyW
    by_contra hDy
    exact hy (h y hyW hDy)
  have h3 := hD.eq_of_eventuallyEq analyticOnNhd_const h2
  exact h0 (congrFun h3 x₀)

/-- Moves that fill every direction at one point fill every direction near every point, up to a set without interior.
So a smooth number that rests along all of them rests along every direction. -/
private theorem rests_everywhere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {W : Set E} (hW : IsOpen W) {f : E → ℝ} (hf : ContinuousOn (fderiv ℝ f) W) {S : Set (E → E)}
    (hS : ∀ V ∈ S, AnalyticOnNhd ℝ V Set.univ) (hr : ∀ V ∈ S, ∀ x ∈ W, fderiv ℝ f x (V x) = 0) {x₀ : E}
    (h0 : Submodule.span ℝ ((fun V : E → E => V x₀) '' S) = ⊤) {x : E} (hx : x ∈ W) : fderiv ℝ f x = 0 := by
  obtain ⟨b, hb, hsp, hli⟩ := exists_linearIndependent ℝ ((fun V : E → E => V x₀) '' S)
  have hV' : ∀ e : b, ∃ V ∈ S, V x₀ = e := fun e => hb e.2
  choose V hVS hV using hV'
  obtain ⟨B, hB⟩ : ∃ B : Module.Basis b ℝ E, ∀ e, B e = e :=
    ⟨Module.Basis.mk hli (by rw [Subtype.range_coe, hsp, h0]), fun e => by simp⟩
  have : Finite b := hli.finite
  have := Fintype.ofFinite b
  classical
  refine zero_everywhere hW (D := fun y => B.det fun e => V e y) ?_ (x₀ := x₀) ?_ hf ?_ hx
  · intro y _
    have h1 : (fun y => B.det fun e => V e y) = fun y => ∑ σ : Equiv.Perm b, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ e : b, (B.coord (σ e)).toContinuousLinearMap (V e y) := by
      funext y
      rw [Module.Basis.det_apply, Matrix.det_apply']
      rfl
    rw [h1]
    refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun e _ => ?_)
    exact ((B.coord (σ e)).toContinuousLinearMap.analyticAt _).comp (hS _ (hVS e) y trivial)
  · have h1 : (fun e => V e x₀) = B := by
      funext e
      rw [hV, hB]
    rw [h1, B.det_self]
    exact one_ne_zero
  · intro y hy hD
    have h1 := (B.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 hD)).2
    ext v
    have h2 : v ∈ Submodule.span ℝ (Set.range fun e => V e y) := by
      rw [h1]
      trivial
    induction h2 using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨e, rfl⟩ := hv
      exact hr _ (hVS e) y hy
    | zero => simp
    | add v w _ _ hv hw => rw [map_add, hv, hw]; simp
    | smul c v _ hv => rw [map_smul, hv]; simp

/-- words in the squares `p` and `q` of two tables, with whole-number coefficients -/
private inductive Word
  | int (n : ℤ)
  | p
  | q
  | add (u v : Word)
  | mul (u v : Word)

private def Word.eval {S : Type*} [Ring S] (P Q : S) : Word → S
  | .int n => n
  | .p => P
  | .q => Q
  | .add u v => u.eval P Q + v.eval P Q
  | .mul u v => u.eval P Q * v.eval P Q

/-- the word read backwards -/
private def Word.flip : Word → Word
  | .int n => .int n
  | .p => .p
  | .q => .q
  | .add u v => .add u.flip v.flip
  | .mul u v => .mul v.flip u.flip

/-- how a word changes along the move `A ↦ X A`, `B ↦ Y B` -/
private def Word.change : Word → Word → Word → Word
  | .int _, _, _ => .int 0
  | .p, X, _ => .add (.mul X .p) (.mul .p X.flip)
  | .q, _, Y => .add (.mul Y .q) (.mul .q Y.flip)
  | .add u v, X, Y => .add (u.change X Y) (v.change X Y)
  | .mul u v, X, Y => .add (.mul (u.change X Y) v) (.mul u (v.change X Y))

/-- the bracket of two moves -/
private def Word.bracket (V V' : Word × Word) : Word × Word :=
  (.add (.add (V'.1.change V.1 V.2) (.mul (.int (-1)) (V.1.change V'.1 V'.2)))
      (.add (.mul V'.1 V.1) (.mul (.int (-1)) (.mul V.1 V'.1))),
    .add (.add (V'.2.change V.1 V.2) (.mul (.int (-1)) (V.2.change V'.1 V'.2)))
      (.add (.mul V'.2 V.2) (.mul (.int (-1)) (.mul V.2 V'.2))))

private theorem Word.eval_flip {N : ℕ} {P Q : Matrix (Fin N) (Fin N) ℂ} (hP : Pᴴ = P) (hQ : Qᴴ = Q) (w : Word) :
    (w.eval P Q)ᴴ = w.flip.eval P Q := by
  induction w with
  | int n => simp only [Word.eval, Word.flip, conjTranspose_intCast]
  | p => exact hP
  | q => exact hQ
  | add u v hu hv => simp only [Word.eval, Word.flip, conjTranspose_add, hu, hv]
  | mul u v hu hv => simp only [Word.eval, Word.flip, conjTranspose_mul, hu, hv]

/-- a smooth number rests along the move with the words `V.1` and `V.2` -/
private def WordRests {N : ℕ} (W : Set (QuarkTables N)) (f : QuarkTables N → ℝ) (V : Word × Word) : Prop :=
  ∀ A B : Matrix (Fin N) (Fin N) ℂ, tablePoint A B ∈ W → fderiv ℝ f (tablePoint A B)
    (tablePoint (V.1.eval (A * Aᴴ) (B * Bᴴ) * A) (V.2.eval (A * Aᴴ) (B * Bᴴ) * B)) = 0

private theorem word_moves {N : ℕ} {F G : ℝ → Matrix (Fin N) (Fin N) ℂ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (V : Word × Word) (hF0 : F 0 = A) (hG0 : G 0 = B)
    (hF : ∀ i j, HasDerivAt (fun u => F u i j) ((V.1.eval (A * Aᴴ) (B * Bᴴ) * A) i j) 0)
    (hG : ∀ i j, HasDerivAt (fun u => G u i j) ((V.2.eval (A * Aᴴ) (B * Bᴴ) * B) i j) 0) (w : Word) :
    ∀ i j, HasDerivAt (fun u => w.eval (F u * (F u)ᴴ) (G u * (G u)ᴴ) i j)
      ((w.change V.1 V.2).eval (A * Aᴴ) (B * Bᴴ) i j) 0 := by
  have sq : ∀ {H : ℝ → Matrix (Fin N) (Fin N) ℂ} {C : Matrix (Fin N) (Fin N) ℂ} (X : Word), H 0 = C →
      (∀ i j, HasDerivAt (fun u => H u i j) ((X.eval (A * Aᴴ) (B * Bᴴ) * C) i j) 0) →
      ∀ i j, HasDerivAt (fun u => (H u * (H u)ᴴ) i j)
        ((X.eval (A * Aᴴ) (B * Bᴴ) * (C * Cᴴ) + C * Cᴴ * X.flip.eval (A * Aᴴ) (B * Bᴴ)) i j) 0 := by
    intro H C X h0 h i j
    have h1 := entries_mul h (entries_adjoint h) i j
    rw [h0, conjTranspose_mul, Word.eval_flip (self_adjoint_square A) (self_adjoint_square B)] at h1
    refine h1.congr_deriv ?_
    simp only [Matrix.mul_assoc]
  induction w with
  | int n => exact fun i j => (hasDerivAt_const _ _).congr_deriv (by simp [Word.eval, Word.change])
  | p => exact sq V.1 hF0 hF
  | q => exact sq V.2 hG0 hG
  | add u v hu hv => exact fun i j => (hu i j).add (hv i j)
  | mul u v hu hv =>
    intro i j
    have h1 := entries_mul hu hv i j
    rw [hF0, hG0] at h1
    exact h1

private theorem word_bracket {N : ℕ} {R : EnergyLaw N} {W : Set (QuarkTables N)} {f : QuarkTables N → ℝ}
    (hf : SteadyNumber R W f) {V V' : Word × Word} (hV : WordRests W f V) (hV' : WordRests W f V') :
    WordRests W f (Word.bracket V V') := by
  intro A B h
  have one : ∀ V V' : Word × Word, HasDerivAt (fun t : ℝ => (fun p : QuarkTables N =>
      tablePoint (V'.1.eval (of p.1 * (of p.1)ᴴ) (of p.2 * (of p.2)ᴴ) * of p.1)
        (V'.2.eval (of p.1 * (of p.1)ᴴ) (of p.2 * (of p.2)ᴴ) * of p.2))
      (tablePoint A B + t • tablePoint (V.1.eval (A * Aᴴ) (B * Bᴴ) * A) (V.2.eval (A * Aᴴ) (B * Bᴴ) * B)))
      (tablePoint ((V'.1.change V.1 V.2).eval (A * Aᴴ) (B * Bᴴ) * A +
          V'.1.eval (A * Aᴴ) (B * Bᴴ) * (V.1.eval (A * Aᴴ) (B * Bᴴ) * A))
        ((V'.2.change V.1 V.2).eval (A * Aᴴ) (B * Bᴴ) * B +
          V'.2.eval (A * Aᴴ) (B * Bᴴ) * (V.2.eval (A * Aᴴ) (B * Bᴴ) * B))) 0 := by
    intro V V'
    have hF := straight_line A (V.1.eval (A * Aᴴ) (B * Bᴴ) * A)
    have hG := straight_line B (V.2.eval (A * Aᴴ) (B * Bᴴ) * B)
    have e1 := entries_mul (word_moves V (by simp) (by simp) hF hG V'.1) hF
    have e2 := entries_mul (word_moves V (by simp) (by simp) hF hG V'.2) hG
    simp only [zero_smul, add_zero] at e1 e2
    exact (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => e1 i j).prodMk
      (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => e2 i j)
  have h3 := bracket_rests hf.worlds_open hf.smooth (fun p hp => hV' p.1 p.2 hp) (fun p hp => hV p.1 p.2 hp) h
    (one V V') (one V' V)
  refine Eq.trans (congrArg _ ?_) h3
  have sub : ∀ A B A' B' : Matrix (Fin N) (Fin N) ℂ, tablePoint A B - tablePoint A' B' = tablePoint (A - A') (B - B') :=
    fun _ _ _ _ => rfl
  rw [sub]
  congr 1 <;>
  · simp only [Word.bracket, Word.eval, Int.cast_neg, Int.cast_one]
    noncomm_ring

/-- a move may be changed by turnings and divided by a whole number -/
private theorem word_simpler {N : ℕ} {R : EnergyLaw N} {W : Set (QuarkTables N)} {f : QuarkTables N → ℝ}
    (hf : SteadyNumber R W f) {V U : Word × Word} (n : ℤ) (hn : n ≠ 0) (z k k' : Word) (hV : WordRests W f V)
    (h1 : ∀ P Q : Matrix (Fin N) (Fin N) ℂ, V.1.eval P Q + (z.eval P Q - z.flip.eval P Q) +
      P * (k.eval P Q - k.flip.eval P Q) = n • U.1.eval P Q)
    (h2 : ∀ P Q : Matrix (Fin N) (Fin N) ℂ, V.2.eval P Q + (z.eval P Q - z.flip.eval P Q) +
      Q * (k'.eval P Q - k'.flip.eval P Q) = n • U.2.eval P Q) : WordRests W f U := by
  intro A B h
  have anti : ∀ w : Word, (w.eval (A * Aᴴ) (B * Bᴴ) - w.flip.eval (A * Aᴴ) (B * Bᴴ))ᴴ =
      -(w.eval (A * Aᴴ) (B * Bᴴ) - w.flip.eval (A * Aᴴ) (B * Bᴴ)) := fun w => by
    rw [← Word.eval_flip (self_adjoint_square A) (self_adjoint_square B), conjTranspose_sub,
      conjTranspose_conjTranspose, neg_sub]
  have pull : ∀ {C M : Matrix (Fin N) (Fin N) ℂ}, Mᴴ = -M → (Cᴴ * M * C)ᴴ = -(Cᴴ * M * C) := fun {C M} hM => by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hM, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
  have h3 := turning_rests hf h (anti z) (pull (C := A) (anti k)) (pull (C := B) (anti k'))
  have h4 : tablePoint (V.1.eval (A * Aᴴ) (B * Bᴴ) * A) (V.2.eval (A * Aᴴ) (B * Bᴴ) * B) +
      tablePoint ((z.eval (A * Aᴴ) (B * Bᴴ) - z.flip.eval (A * Aᴴ) (B * Bᴴ)) * A +
          A * (Aᴴ * (k.eval (A * Aᴴ) (B * Bᴴ) - k.flip.eval (A * Aᴴ) (B * Bᴴ)) * A))
        ((z.eval (A * Aᴴ) (B * Bᴴ) - z.flip.eval (A * Aᴴ) (B * Bᴴ)) * B +
          B * (Bᴴ * (k'.eval (A * Aᴴ) (B * Bᴴ) - k'.flip.eval (A * Aᴴ) (B * Bᴴ)) * B)) =
      (n : ℝ) • tablePoint (U.1.eval (A * Aᴴ) (B * Bᴴ) * A) (U.2.eval (A * Aᴴ) (B * Bᴴ) * B) := by
    rw [← point_add, ← point_smul]
    congr 1
    · rw [Int.cast_smul_eq_zsmul, ← Matrix.smul_mul, ← h1]
      noncomm_ring
    · rw [Int.cast_smul_eq_zsmul, ← Matrix.smul_mul, ← h2]
      noncomm_ring
  have h5 := congrArg (fderiv ℝ f (tablePoint A B)) h4
  rw [map_add, map_smul, hV A B h, h3, add_zero, smul_eq_mul, zero_eq_mul] at h5
  exact h5.resolve_left (Int.cast_ne_zero.2 hn)

/-- a whole number times a product of letters, `true` for `p` and `false` for `q` -/
private def term (n : ℤ) (l : List Bool) : Word := l.foldl (fun w b => .mul w (if b then .p else .q)) (.int n)

/-- the ten moves that are left of the equations and their brackets -/
private def moves : Fin 10 → Word × Word := ![
  (term 1 [], term 0 []),
  (term 0 [], term 1 []),
  (term 3 [true], term 1 [true]),
  (term 1 [false], term 3 [false]),
  (term 1 [true, false], term (-1) [false, true]),
  (term 1 [true, false, true], .add (term (-1) [true, false, true]) (term (-4) [false, true, true])),
  (.add (term 1 [false, true, false]) (term 4 [true, false, false]), term (-1) [false, true, false]),
  (term 1 [true, true, false, true],
    .add (term (-2) [true, false, true, true]) (term (-7) [false, true, true, true])),
  (.add (.add (term 1 [true, false, true, false]) (term 2 [true, false, false, true]))
      (term 2 [false, true, true, false]),
    .add (.add (term (-1) [false, true, false, true]) (term (-2) [true, false, false, true]))
      (term (-2) [false, true, true, false])),
  (.add (term 7 [true, false, false, false]) (term 2 [false, true, false, false]),
    term (-1) [false, false, true, false])]

/-- works out both parts of a move in words -/
local macro "spell" : tactic => `(tactic| (
  simp only [moves, term, Word.bracket, Word.change, Word.flip, Word.eval, List.foldl, cons_val_zero, cons_val_one,
    cons_val, ite_true, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, Bool.false_eq_true, ite_false]
  noncomm_ring))

/-- all ten moves rest as soon as three do -/
private theorem moves_rest {N : ℕ} {R : EnergyLaw N} {W : Set (QuarkTables N)} {f : QuarkTables N → ℝ}
    (hf : SteadyNumber R W f) (h0 : WordRests W f (moves 0)) (h1 : WordRests W f (moves 1))
    (hG : WordRests W f (.add (term 3 [true]) (term 1 [false]), .add (term 1 [true]) (term 3 [false]))) (k : Fin 10) :
    WordRests W f (moves k) := by
  have h2 : WordRests W f (moves 2) := word_simpler hf 2 (by norm_num) (.int 0) (.int 0) (.int 0)
    (word_bracket hf h0 hG)
    (fun P Q => by spell) (fun P Q => by spell)
  have h3 : WordRests W f (moves 3) := word_simpler hf 2 (by norm_num) (.int 0) (.int 0) (.int 0)
    (word_bracket hf h1 hG)
    (fun P Q => by spell) (fun P Q => by spell)
  have h4 : WordRests W f (moves 4) := word_simpler hf (-4) (by norm_num) (term 1 [true, false]) (.int 0) (.int 0)
    (word_bracket hf h2 h3)
    (fun P Q => by spell) (fun P Q => by spell)
  have h5 : WordRests W f (moves 5) := word_simpler hf 2 (by norm_num) (.int 0) (term (-4) [true, false]) (.int 0)
    (word_bracket hf h2 h4)
    (fun P Q => by spell) (fun P Q => by spell)
  have h6 : WordRests W f (moves 6) := word_simpler hf 2 (by norm_num) (.int 0) (.int 0) (term 4 [false, true])
    (word_bracket hf h3 h4)
    (fun P Q => by spell) (fun P Q => by spell)
  have h7 : WordRests W f (moves 7) :=
    word_simpler hf 8 (by norm_num) (term 7 [true, true, false, true]) (.int 0) (.int 0)
    (word_bracket hf h2 h5)
    (fun P Q => by spell) (fun P Q => by spell)
  have h8 : WordRests W f (moves 8) :=
    word_simpler hf 4 (by norm_num) (term 1 [true, false, true, false]) (term (-16) [true, false, false]) (.int 0)
    (word_bracket hf h2 h6)
    (fun P Q => by spell) (fun P Q => by spell)
  have h9 : WordRests W f (moves 9) :=
    word_simpler hf 8 (by norm_num) (term 7 [false, true, false, false]) (.int 0) (.int 0)
    (word_bracket hf h3 h6)
    (fun P Q => by spell) (fun P Q => by spell)
  fin_cases k
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- the square of the first table of the special world -/
private def specialP : Matrix (Fin 3) (Fin 3) GaussianInt := !![1, 0, 0; 0, 2, 0; 0, 0, 4]

/-- the square of the second table of the special world -/
private def specialQ : Matrix (Fin 3) (Fin 3) GaussianInt := !![1, 1, 1; 1, 2, ⟨1, -1⟩; 1, ⟨1, 1⟩, 3]

/-- the eight turnings that count -/
private def turnings : Fin 8 → Matrix (Fin 3) (Fin 3) GaussianInt := ![
  !![0, 1, 0; -1, 0, 0; 0, 0, 0], !![0, 0, 1; 0, 0, 0; -1, 0, 0], !![0, 0, 0; 0, 0, 1; 0, -1, 0],
  !![0, ⟨0, 1⟩, 0; ⟨0, 1⟩, 0, 0; 0, 0, 0], !![0, 0, ⟨0, 1⟩; 0, 0, 0; ⟨0, 1⟩, 0, 0],
  !![0, 0, 0; 0, 0, ⟨0, 1⟩; 0, ⟨0, 1⟩, 0], !![⟨0, 1⟩, 0, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, ⟨0, 1⟩, 0; 0, 0, 0]]

/-- the eighteen moves at the special world, seen from the left -/
private def sides (k : Fin 18) : Matrix (Fin 3) (Fin 3) GaussianInt × Matrix (Fin 3) (Fin 3) GaussianInt :=
  if h : (k : ℕ) < 8 then (turnings ⟨k, h⟩, turnings ⟨k, h⟩)
  else ((moves ⟨k - 8, by omega⟩).1.eval specialP specialQ, (moves ⟨k - 8, by omega⟩).2.eval specialP specialQ)

/-- the changes of the two squares along the move `k` -/
private def squareChange (k : Fin 18) : Fin 2 → Matrix (Fin 3) (Fin 3) GaussianInt := ![
  (sides k).1 * specialP + specialP * (sides k).1ᴴ, (sides k).2 * specialQ + specialQ * (sides k).2ᴴ]

/-- the real numbers in a Hermitian table: real parts on and above the diagonal, imaginary parts below -/
private def slot {S T : Type*} (re im : S → T) (H : Fin 2 → Matrix (Fin 3) (Fin 3) S) (l : Fin 18) : T :=
  (if (l : ℕ) % 9 / 3 ≤ (l : ℕ) % 3 then re else im)
    (H ⟨l / 9, by omega⟩ ⟨l % 9 / 3, by omega⟩ ⟨l % 3, by omega⟩)

/-- the table of the changes of the two squares along the eighteen moves -/
private def changeTable : Matrix (Fin 18) (Fin 18) ℤ :=
  of fun k => slot Zsqrtd.re Zsqrtd.im (squareChange k)

/-- digits of a number of eighteen digits -/
private def digit (n : ℕ) (l : Fin 18) : ZMod 5 := ((n / 10 ^ (17 - (l : ℕ)) % 10 : ℕ) : ZMod 5)

/-- the remainders of the table of changes after division by five -/
private def remainders : Fin 18 → ℕ := ![
    10000000211034100, 3000000212404003, 2000014021003, 400000001400440, 200040400310, 30000130142, 400400, 101040,
    200040003000000000, 222042021, 100040001230031014, 230031014340421102, 243011011120311133, 210023034331002313,
    310221214302133113, 232043031411240310, 40122132010100143, 204324034144123222]

/-- its inverse modulo five -/
private def inverseDigits : Fin 18 → ℕ := ![
    234013442111030034, 200203001214220404, 322421330214012321, 444222311414230314, 311030222121310042,
    131110312321103221, 214222341302010120, 120443300441023414, 301023333303100013, 131320340143300314,
    240122001013211140, 43444030421212334, 223121400402214430, 223141144431133213, 431001434110323140,
    332434000103341120, 104122324012032020, 140343101303142132]

private theorem changeTable_mod : ∀ k l, ((changeTable k l : ℤ) : ZMod 5) = digit (remainders k) l := by
  decide +kernel

private theorem digits_inverse : ∀ k l, ∑ m, digit (inverseDigits k) m * digit (remainders m) l =
    if k = l then 1 else 0 := by
  decide +kernel

private theorem changeTable_det : (changeTable.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
  have h1 : (of fun k => digit (inverseDigits k)) * (Int.castRingHom (ZMod 5)).mapMatrix changeTable = 1 := by
    ext k l
    rw [mul_apply, one_apply, ← digits_inverse k l]
    exact Finset.sum_congr rfl fun m _ => by
      rw [← changeTable_mod]
      rfl
  intro h0
  have h2 : changeTable.det = 0 := by
    have h3 : (Int.castRingHom ℝ) changeTable.det = 0 := by
      rw [RingHom.map_det]
      exact h0
    rw [eq_intCast] at h3
    exact Int.cast_eq_zero.1 h3
  have h4 := congrArg det h1
  rw [det_mul, det_one, ← RingHom.map_det, h2, map_zero, mul_zero] at h4
  exact absurd h4 (by decide)

private def specialA : Matrix (Fin 3) (Fin 3) GaussianInt := !![1, 0, 0; 0, ⟨1, 1⟩, 0; 0, 0, 2]

private def specialB : Matrix (Fin 3) (Fin 3) GaussianInt := !![1, 0, 0; 1, 1, 0; 1, ⟨0, 1⟩, 1]

private theorem special_squares : specialA * specialAᴴ = specialP ∧ specialB * specialBᴴ = specialQ ∧
    specialA.det ≠ 0 ∧ specialB.det ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · rw [det_fin_three]
    decide +kernel
  · rw [det_fin_three]
    decide +kernel

/-- a table of complex whole numbers as a table of complex numbers -/
private noncomputable def asComplex : Matrix (Fin 3) (Fin 3) GaussianInt →+* Matrix (Fin 3) (Fin 3) ℂ :=
  GaussianInt.toComplex.mapMatrix

private theorem asComplex_apply (M : Matrix (Fin 3) (Fin 3) GaussianInt) (i j : Fin 3) :
    asComplex M i j = GaussianInt.toComplex (M i j) := rfl

private theorem asComplex_adjoint (M : Matrix (Fin 3) (Fin 3) GaussianInt) : asComplex Mᴴ = (asComplex M)ᴴ := by
  ext i j
  rw [conjTranspose_apply, asComplex_apply, asComplex_apply, conjTranspose_apply, GaussianInt.toComplex_star]
  rfl

private theorem asComplex_det {M : Matrix (Fin 3) (Fin 3) GaussianInt} (h : M.det ≠ 0) : (asComplex M).det ≠ 0 := by
  rw [asComplex, ← RingHom.map_det]
  exact fun h0 => h (GaussianInt.toComplex_eq_zero.1 h0)

/-- the real numbers of a change of the two tables -/
private noncomputable def slotMap (A B : Matrix (Fin 3) (Fin 3) ℂ) : QuarkTables 3 →ₗ[ℝ] (Fin 18 → ℝ) where
  toFun V := slot Complex.re Complex.im ![of V.1 * Aᴴ + A * (of V.1)ᴴ, of V.2 * Bᴴ + B * (of V.2)ᴴ]
  map_add' V V' := by
    have one : ∀ X X' C : Matrix (Fin 3) (Fin 3) ℂ, (X + X') * Cᴴ + C * (X + X')ᴴ =
        X * Cᴴ + C * Xᴴ + (X' * Cᴴ + C * X'ᴴ) := fun X X' C => by
      rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
      abel
    have e : ![of (V + V').1 * Aᴴ + A * (of (V + V').1)ᴴ, of (V + V').2 * Bᴴ + B * (of (V + V').2)ᴴ] =
        ![of V.1 * Aᴴ + A * (of V.1)ᴴ, of V.2 * Bᴴ + B * (of V.2)ᴴ] +
          ![of V'.1 * Aᴴ + A * (of V'.1)ᴴ, of V'.2 * Bᴴ + B * (of V'.2)ᴴ] := by
      funext b
      fin_cases b
      · exact one (of V.1) (of V'.1) A
      · exact one (of V.2) (of V'.2) B
    rw [e]
    funext l
    simp only [slot, Pi.add_apply, Matrix.add_apply]
    split_ifs
    · exact Complex.add_re _ _
    · exact Complex.add_im _ _
  map_smul' c V := by
    have one : ∀ X C : Matrix (Fin 3) (Fin 3) ℂ, (c • X) * Cᴴ + C * (c • X)ᴴ = c • (X * Cᴴ + C * Xᴴ) := fun X C => by
      rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_add]
    have e : ![of (c • V).1 * Aᴴ + A * (of (c • V).1)ᴴ, of (c • V).2 * Bᴴ + B * (of (c • V).2)ᴴ] =
        c • ![of V.1 * Aᴴ + A * (of V.1)ᴴ, of V.2 * Bᴴ + B * (of V.2)ᴴ] := by
      funext b
      fin_cases b
      · exact one (of V.1) A
      · exact one (of V.2) B
    rw [e]
    funext l
    simp only [slot, Pi.smul_apply, Matrix.smul_apply]
    split_ifs
    · exact Complex.smul_re _ _
    · exact Complex.smul_im _ _

private theorem slots_zero {H : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ} (hH : ∀ b, (H b)ᴴ = H b)
    (h : slot Complex.re Complex.im H = 0) (b : Fin 2) : H b = 0 := by
  have key : ∀ i j : Fin 3, (if (i : ℕ) ≤ j then Complex.re else Complex.im) (H b i j) = 0 := by
    intro i j
    have h1 := congrFun h ⟨9 * b + 3 * i + j, by omega⟩
    have e1 : (9 * (b : ℕ) + 3 * i + j) / 9 = b := by omega
    have e2 : (9 * (b : ℕ) + 3 * i + j) % 9 / 3 = i := by omega
    have e3 : (9 * (b : ℕ) + 3 * i + j) % 3 = j := by omega
    simpa only [slot, e1, e2, e3, Fin.eta, Pi.zero_apply] using h1
  ext i j
  have h2 : star (H b j i) = H b i j := by rw [← conjTranspose_apply, hH]
  have h3 := key i j
  have h4 := key j i
  rw [Matrix.zero_apply]
  rw [← h2] at h3 ⊢
  rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
  · rw [ite_eq_left hij.le] at h3
    rw [ite_eq_right (not_le.2 hij)] at h4
    exact Complex.ext h3 (by simpa using h4)
  · have h5 : i = j := Fin.ext hij
    subst h5
    rw [ite_eq_left le_rfl] at h3
    have h6 := congrArg Complex.im h2
    exact Complex.ext h3 (by
      simp only [Complex.star_def, Complex.conj_im, Complex.zero_im] at h6 ⊢
      linarith)
  · rw [ite_eq_right (not_le.2 hij)] at h3
    rw [ite_eq_left hij.le] at h4
    exact Complex.ext (by simpa using h4) h3

/-- the eighteen moves at the special world -/
private noncomputable def specialMove (k : Fin 18) : QuarkTables 3 :=
  tablePoint (asComplex (sides k).1 * asComplex specialA) (asComplex (sides k).2 * asComplex specialB)

private theorem slotMap_move (k : Fin 18) : slotMap (asComplex specialA) (asComplex specialB) (specialMove k) =
    fun l => ((changeTable k l : ℤ) : ℝ) := by
  have one : ∀ X C D : Matrix (Fin 3) (Fin 3) GaussianInt, C * Cᴴ = D → asComplex X * asComplex C * (asComplex C)ᴴ +
      asComplex C * (asComplex X * asComplex C)ᴴ = asComplex (X * D + D * Xᴴ) := by
    rintro X C D rfl
    simp only [map_add, map_mul, asComplex_adjoint, conjTranspose_mul, Matrix.mul_assoc]
  funext l
  have e : slotMap (asComplex specialA) (asComplex specialB) (specialMove k) l =
      slot Complex.re Complex.im (fun b => asComplex (squareChange k b)) l := by
    refine congrFun (congrArg (slot Complex.re Complex.im) ?_) l
    funext b
    fin_cases b
    · exact one _ _ _ special_squares.1
    · exact one _ _ _ special_squares.2.1
  rw [e]
  simp only [slot, changeTable, of_apply, asComplex_apply]
  split_ifs
  · exact (GaussianInt.intCast_re _).symm
  · exact (GaussianInt.intCast_im _).symm

/-- at the special world the eighteen moves and the turnings from the right fill every direction -/
private theorem special_world_spans {S : Submodule ℝ (QuarkTables 3)} (h1 : ∀ k, specialMove k ∈ S)
    (h2 : ∀ K K' : Matrix (Fin 3) (Fin 3) ℂ, Kᴴ = -K → K'ᴴ = -K' →
      tablePoint (asComplex specialA * K) (asComplex specialB * K') ∈ S) : S = ⊤ := by
  rw [eq_top_iff]
  rintro V -
  obtain ⟨h, hh⟩ : ∃ h, h = slotMap (asComplex specialA) (asComplex specialB) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 18) (Fin 18) ℝ, M = changeTable.map (Int.cast : ℤ → ℝ) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = h V ᵥ* M⁻¹ := ⟨_, rfl⟩
  have ha' : a ᵥ* M = h V := by
    rw [ha, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (by rw [hM]; exact changeTable_det)), vecMul_one]
  obtain ⟨U, hU⟩ : ∃ U, U = V - ∑ k, a k • specialMove k := ⟨_, rfl⟩
  have h0 : h U = 0 := by
    rw [hU, map_sub, map_sum, ← ha', sub_eq_zero]
    funext l
    rw [vecMul, dotProduct, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hh, slotMap_move, hM]
    rfl
  have hU' : U ∈ S := by
    have back : ∀ C X : Matrix (Fin 3) (Fin 3) ℂ, C.det ≠ 0 → X * Cᴴ + C * Xᴴ = 0 → C * (C⁻¹ * X) = X ∧
        (C⁻¹ * X)ᴴ = -(C⁻¹ * X) := by
      intro C X hC hX
      have u1 : C * C⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hC)
      have u2 : C⁻¹ * C = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hC)
      have u3 : Cᴴ * (C⁻¹)ᴴ = 1 := by rw [← conjTranspose_mul, u2, conjTranspose_one]
      refine ⟨by rw [← Matrix.mul_assoc, u1, Matrix.one_mul], ?_⟩
      rw [conjTranspose_mul]
      refine eq_neg_of_add_eq_zero_left ?_
      calc Xᴴ * (C⁻¹)ᴴ + C⁻¹ * X = C⁻¹ * (X * Cᴴ + C * Xᴴ) * (C⁻¹)ᴴ := by
            rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc C⁻¹ C, u2, Matrix.one_mul, ← Matrix.mul_assoc C⁻¹ X,
              Matrix.mul_assoc _ Cᴴ, u3, Matrix.mul_one, add_comm]
        _ = 0 := by rw [hX, Matrix.mul_zero, Matrix.zero_mul]
    have h3 := slots_zero (H := ![of U.1 * (asComplex specialA)ᴴ + asComplex specialA * (of U.1)ᴴ,
      of U.2 * (asComplex specialB)ᴴ + asComplex specialB * (of U.2)ᴴ]) (by
        intro b
        fin_cases b <;>
        · simp only [cons_val_zero, cons_val_one, Fin.zero_eta, Fin.mk_one, conjTranspose_add, conjTranspose_mul,
            conjTranspose_conjTranspose]
          exact add_comm _ _) (by rw [hh] at h0; exact h0)
    obtain ⟨b1, b2⟩ := back _ (of U.1) (asComplex_det special_squares.2.2.1) (h3 0)
    obtain ⟨b3, b4⟩ := back _ (of U.2) (asComplex_det special_squares.2.2.2) (h3 1)
    have h4 := h2 _ _ b2 b4
    rw [b1, b3] at h4
    exact h4
  have h5 : V = U + ∑ k, a k • specialMove k := by rw [hU, sub_add_cancel]
  rw [h5]
  exact S.add_mem hU' (S.sum_mem fun k _ => S.smul_mem _ (h1 k))

section analytic_tables
variable {N : ℕ} {F G : QuarkTables N → Matrix (Fin N) (Fin N) ℂ}

private theorem analytic_mul (hF : ∀ i j, AnalyticOnNhd ℝ (fun p => F p i j) Set.univ)
    (hG : ∀ i j, AnalyticOnNhd ℝ (fun p => G p i j) Set.univ) (i j : Fin N) :
    AnalyticOnNhd ℝ (fun p => (F p * G p) i j) Set.univ := by
  intro p _
  simp only [mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hF i k p trivial).mul (hG k j p trivial)

private theorem analytic_adjoint (hF : ∀ i j, AnalyticOnNhd ℝ (fun p => F p i j) Set.univ) (i j : Fin N) :
    AnalyticOnNhd ℝ (fun p => (F p)ᴴ i j) Set.univ := fun p _ =>
  (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (hF j i p trivial)

private theorem analytic_tables : (∀ i j, AnalyticOnNhd ℝ (fun p : QuarkTables N => of p.1 i j) Set.univ) ∧
    ∀ i j, AnalyticOnNhd ℝ (fun p : QuarkTables N => of p.2 i j) Set.univ :=
  ⟨fun i j p _ => (((ContinuousLinearMap.proj j : (Fin N → ℂ) →L[ℝ] ℂ).comp
      (ContinuousLinearMap.proj i : (Fin N → Fin N → ℂ) →L[ℝ] (Fin N → ℂ))).comp
        (ContinuousLinearMap.fst ℝ _ _)).analyticAt p,
    fun i j p _ => (((ContinuousLinearMap.proj j : (Fin N → ℂ) →L[ℝ] ℂ).comp
      (ContinuousLinearMap.proj i : (Fin N → Fin N → ℂ) →L[ℝ] (Fin N → ℂ))).comp
        (ContinuousLinearMap.snd ℝ _ _)).analyticAt p⟩

private theorem analytic_word (w : Word) (i j : Fin N) : AnalyticOnNhd ℝ
    (fun p : QuarkTables N => w.eval (of p.1 * (of p.1)ᴴ) (of p.2 * (of p.2)ᴴ) i j) Set.univ := by
  induction w generalizing i j with
  | int n => exact analyticOnNhd_const
  | p => exact analytic_mul analytic_tables.1 (analytic_adjoint analytic_tables.1) i j
  | q => exact analytic_mul analytic_tables.2 (analytic_adjoint analytic_tables.2) i j
  | add u v hu hv => exact (hu i j).add (hv i j)
  | mul u v hu hv => exact analytic_mul hu hv i j

private theorem analytic_pair (hF : ∀ i j, AnalyticOnNhd ℝ (fun p => F p i j) Set.univ)
    (hG : ∀ i j, AnalyticOnNhd ℝ (fun p => G p i j) Set.univ) :
    AnalyticOnNhd ℝ (fun p => tablePoint (F p) (G p)) Set.univ := fun p _ =>
  (AnalyticAt.pi fun i => AnalyticAt.pi fun j => hF i j p trivial).prod
    (AnalyticAt.pi fun i => AnalyticAt.pi fun j => hG i j p trivial)

end analytic_tables

private theorem Word.eval_map {S T : Type*} [Ring S] [Ring T] (φ : S →+* T) (P Q : S) (w : Word) :
    φ (w.eval P Q) = w.eval (φ P) (φ Q) := by
  induction w with
  | int n => exact map_intCast φ n
  | p => rfl
  | q => rfl
  | add u v hu hv => simp only [Word.eval, map_add, hu, hv]
  | mul u v hu hv => simp only [Word.eval, map_mul, hu, hv]

/-- three families: if a steady number rests along the three basic moves, it rests along every direction -/
private theorem rests_of_three {R : EnergyLaw 3} {W : Set (QuarkTables 3)} {f : QuarkTables 3 → ℝ}
    (hf : SteadyNumber R W f) (h0 : WordRests W f (moves 0)) (h1 : WordRests W f (moves 1))
    (hG : WordRests W f (.add (term 3 [true]) (term 1 [false]), .add (term 1 [true]) (term 3 [false])))
    {x : QuarkTables 3} (hx : x ∈ W) : fderiv ℝ f x = 0 := by
  have sA : asComplex specialA * (asComplex specialA)ᴴ = asComplex specialP := by
    rw [← asComplex_adjoint, ← map_mul, special_squares.1]
  have sB : asComplex specialB * (asComplex specialB)ᴴ = asComplex specialQ := by
    rw [← asComplex_adjoint, ← map_mul, special_squares.2.1]
  refine rests_everywhere hf.worlds_open
    ((hf.smooth.fderiv_of_isOpen (m := 1) hf.worlds_open (by norm_num)).continuousOn)
    (S := {V | (∃ k, V = fun p => tablePoint ((moves k).1.eval (of p.1 * (of p.1)ᴴ) (of p.2 * (of p.2)ᴴ) * of p.1)
        ((moves k).2.eval (of p.1 * (of p.1)ᴴ) (of p.2 * (of p.2)ᴴ) * of p.2)) ∨
      ∃ Z Z' Z'' : Matrix (Fin 3) (Fin 3) ℂ, Zᴴ = -Z ∧ Z'ᴴ = -Z' ∧ Z''ᴴ = -Z'' ∧
        V = fun p => tablePoint (Z * of p.1 + of p.1 * Z') (Z * of p.2 + of p.2 * Z'')})
    ?_ ?_ (x₀ := tablePoint (asComplex specialA) (asComplex specialB)) ?_ hx
  · rintro V (⟨k, rfl⟩ | ⟨Z, Z', Z'', -, -, -, rfl⟩)
    · exact analytic_pair (analytic_mul (analytic_word _) analytic_tables.1)
        (analytic_mul (analytic_word _) analytic_tables.2)
    · have c : ∀ (M : Matrix (Fin 3) (Fin 3) ℂ) i j, AnalyticOnNhd ℝ (fun _ : QuarkTables 3 => M i j) Set.univ :=
        fun _ _ _ => analyticOnNhd_const
      exact analytic_pair (fun i j => (analytic_mul (c Z) analytic_tables.1 i j).add
          (analytic_mul analytic_tables.1 (c Z') i j))
        (fun i j => (analytic_mul (c Z) analytic_tables.2 i j).add (analytic_mul analytic_tables.2 (c Z'') i j))
  · rintro V (⟨k, rfl⟩ | ⟨Z, Z', Z'', hZ, hZ', hZ'', rfl⟩) x hx
    · exact moves_rest hf h0 h1 hG k (of x.1) (of x.2) hx
    · exact turning_rests hf (A := of x.1) (B := of x.2) hx hZ hZ' hZ''
  · refine special_world_spans (fun k => Submodule.subset_span ?_) fun K K' hK hK' => Submodule.subset_span ?_
    · by_cases hk : (k : ℕ) < 8
      · refine ⟨_, Or.inr ⟨asComplex (turnings ⟨k, hk⟩), 0, 0, ?_, by simp, by simp, rfl⟩, ?_⟩
        · have h3 : ∀ m, (turnings m)ᴴ = -turnings m := by decide +kernel
          rw [← asComplex_adjoint, h3, map_neg]
        · have h4 : sides k = (turnings ⟨k, hk⟩, turnings ⟨k, hk⟩) := dite_eq_left hk
          rw [specialMove, h4]
          simp only [tablePoint, Matrix.mul_zero, add_zero]
          rfl
      · refine ⟨_, Or.inl ⟨⟨k - 8, by omega⟩, rfl⟩, ?_⟩
        have h4 : sides k = ((moves ⟨k - 8, by omega⟩).1.eval specialP specialQ,
            (moves ⟨k - 8, by omega⟩).2.eval specialP specialQ) := dite_eq_right hk
        rw [specialMove, h4, Word.eval_map, Word.eval_map, ← sA, ← sB]
        rfl
    · refine ⟨_, Or.inr ⟨0, K, K', by simp, hK, hK', rfl⟩, ?_⟩
      simp only [tablePoint, Matrix.zero_mul, zero_add]
      rfl

/-- At `t` the tables of the quarks change with the energy by the equations of first order of the theory with two Higgs
fields, one for the up-type quarks and one for the down-type quarks and the electrons. Each table counts the masses in
units of the strength of its own Higgs field. The strengths of the forces and the number `e` are as in
`StandardModelRuns`; here only the down-type quarks feel `e`. The coefficients are those printed by Das and Parida
(2000). -/
def TwoHiggsRuns {N : ℕ} (g : Fin 3 → ℝ) (e : ℝ) (A B : ℝ → Matrix (Fin N) (Fin N) ℂ) (t : ℝ) : Prop :=
  RunsAt (3 / 2) (1 / 2) (3 / 2) (1 / 2)
    (3 * (A t * (A t)ᴴ).trace.re - (17 / 20 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2))
    (3 * (B t * (B t)ᴴ).trace.re + e - (1 / 4 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2)) A B t

/-- At `t` the tables of the quarks change with the energy by the equations of first order of the Standard Model with
supersymmetry: every particle has a partner of the other kind of spin, and there are two Higgs fields as in
`TwoHiggsRuns`. The strengths and the number `e` are as there. The coefficients are those of Martin's primer (1997),
eqs. (6.5.22) and (6.5.23). -/
def SupersymmetryRuns {N : ℕ} (g : Fin 3 → ℝ) (e : ℝ) (A B : ℝ → Matrix (Fin N) (Fin N) ℂ) (t : ℝ) : Prop :=
  RunsAt 3 1 3 1
    (3 * (A t * (A t)ᴴ).trace.re - (13 / 15 * g 0 ^ 2 + 3 * g 1 ^ 2 + 16 / 3 * g 2 ^ 2))
    (3 * (B t * (B t)ᴴ).trace.re + e - (7 / 15 * g 0 ^ 2 + 3 * g 1 ^ 2 + 16 / 3 * g 2 ^ 2)) A B t

/-- where the quarks of the same kind count three times as much as those of the other kind, a number that is steady for
all strengths rests along three moves -/
private theorem three_parts_rest {N : ℕ} {R : EnergyLaw N} {W : Set (QuarkTables N)} {f : QuarkTables N → ℝ}
    (hf : SteadyNumber R W f) {c k k' l m : ℝ} (hc : c ≠ 0) (hk : k ≠ k') (hl : l ≠ 0)
    (hR : ∀ (g : Fin 3 → ℝ) (A B : ℝ → Matrix (Fin N) (Fin N) ℂ) (t : ℝ), RunsAt (3 * c) c (3 * c) c
      (3 * (A t * (A t)ᴴ).trace.re - (k * g 0 ^ 2 + l * g 1 ^ 2 + m * g 2 ^ 2))
      (3 * (B t * (B t)ᴴ).trace.re + 0 - (k' * g 0 ^ 2 + l * g 1 ^ 2 + m * g 2 ^ 2)) A B t → R g 0 A B t) :
    WordRests W f (moves 0) ∧ WordRests W f (moves 1) ∧
      WordRests W f (.add (term 3 [true]) (term 1 [false]), .add (term 1 [true]) (term 3 [false])) := by
  have all : ∀ A B : Matrix (Fin N) (Fin N) ℂ, tablePoint A B ∈ W →
      fderiv ℝ f (tablePoint A B) (tablePoint A 0) = 0 ∧ fderiv ℝ f (tablePoint A B) (tablePoint 0 B) = 0 ∧
      fderiv ℝ f (tablePoint A B) (tablePoint (((3 : ℝ) • (A * Aᴴ) + B * Bᴴ) * A)
        ((A * Aᴴ + (3 : ℝ) • (B * Bᴴ)) * B)) = 0 := by
    intro A B h
    have split : ∀ a b : ℝ, tablePoint (energyDrift (3 * c) c a A B * A) (energyDrift (3 * c) c b B A * B) =
        c • tablePoint (((3 : ℝ) • (A * Aᴴ) + B * Bᴴ) * A) ((A * Aᴴ + (3 : ℝ) • (B * Bᴴ)) * B) +
          a • tablePoint A 0 + b • tablePoint 0 B := by
      intro a b
      rw [← point_smul, ← point_smul, ← point_smul, ← point_add, ← point_add]
      congr 1
      · ext i j
        simp only [energyDrift, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Complex.real_smul, smul_zero, Matrix.zero_apply]
        push_cast
        ring
      · ext i j
        simp only [energyDrift, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Complex.real_smul, smul_zero, Matrix.zero_apply]
        push_cast
        ring
    have run : ∀ g : Fin 3 → ℝ, (∀ i, 0 < g i) → c * fderiv ℝ f (tablePoint A B)
        (tablePoint (((3 : ℝ) • (A * Aᴴ) + B * Bᴴ) * A) ((A * Aᴴ + (3 : ℝ) • (B * Bᴴ)) * B)) +
        (3 * (A * Aᴴ).trace.re - (k * g 0 ^ 2 + l * g 1 ^ 2 + m * g 2 ^ 2)) *
          fderiv ℝ f (tablePoint A B) (tablePoint A 0) +
        (3 * (B * Bᴴ).trace.re + 0 - (k' * g 0 ^ 2 + l * g 1 ^ 2 + m * g 2 ^ 2)) *
          fderiv ℝ f (tablePoint A B) (tablePoint 0 B) = 0 := by
      intro g hg
      obtain ⟨F, hF0, hF⟩ : ∃ F : ℝ → Matrix (Fin N) (Fin N) ℂ, F 0 = A ∧ ∀ i j, HasDerivAt (fun u => F u i j)
          ((energyDrift (3 * c) c (3 * (A * Aᴴ).trace.re - (k * g 0 ^ 2 + l * g 1 ^ 2 + m * g 2 ^ 2)) A B * A) i j) 0 :=
        ⟨fun u => A + u • _, by simp, straight_line A _⟩
      obtain ⟨G, hG0, hG⟩ : ∃ G : ℝ → Matrix (Fin N) (Fin N) ℂ, G 0 = B ∧ ∀ i j, HasDerivAt (fun u => G u i j)
          ((energyDrift (3 * c) c (3 * (B * Bᴴ).trace.re + 0 - (k' * g 0 ^ 2 + l * g 1 ^ 2 + m * g 2 ^ 2)) B A * B)
            i j) 0 :=
        ⟨fun u => B + u • _, by simp, straight_line B _⟩
      have h1 := hf.steady F G g 0 0 hg le_rfl (by rw [hF0, hG0]; exact h) (hR g F G 0 (by
        intro i j
        rw [hF0, hG0]
        exact ⟨hF i j, hG i j⟩))
      have h2 := number_changes hf hF hG (by rw [hF0, hG0]; exact h)
      have h3 := h2.unique h1
      rw [hF0, hG0, split, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h3
      exact h3
    have h1 := run ![1, 1, 1] (by intro i; fin_cases i <;> simp)
    have h2 := run ![2, 1, 1] (by intro i; fin_cases i <;> simp)
    have h3 := run ![1, 2, 1] (by intro i; fin_cases i <;> simp)
    simp only [cons_val_zero, cons_val_one, cons_val] at h1 h2 h3
    have e1 : k * fderiv ℝ f (tablePoint A B) (tablePoint A 0) +
        k' * fderiv ℝ f (tablePoint A B) (tablePoint 0 B) = 0 := by linarith
    have e2 : l * (fderiv ℝ f (tablePoint A B) (tablePoint A 0) +
        fderiv ℝ f (tablePoint A B) (tablePoint 0 B)) = 0 := by linarith
    have e3 := (mul_eq_zero.1 e2).resolve_left hl
    have h4 : fderiv ℝ f (tablePoint A B) (tablePoint A 0) = 0 :=
      (mul_eq_zero.1 (show (k - k') * _ = 0 by linear_combination e1 - k' * e3)).resolve_left (sub_ne_zero.2 hk)
    have h5 : fderiv ℝ f (tablePoint A B) (tablePoint 0 B) = 0 := by linarith
    refine ⟨h4, h5, ?_⟩
    rw [h4, h5, mul_zero, mul_zero, add_zero, add_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left hc
  refine ⟨fun A B h => ?_, fun A B h => ?_, fun A B h => ?_⟩
  · simpa only [moves, term, Word.eval, List.foldl, cons_val_zero, Int.cast_one, Int.cast_zero, Matrix.one_mul,
      Matrix.zero_mul] using (all A B h).1
  · simpa only [moves, term, Word.eval, List.foldl, cons_val_one, cons_val_zero, Int.cast_one, Int.cast_zero,
      Matrix.one_mul, Matrix.zero_mul] using (all A B h).2.1
  · have three : ∀ M : Matrix (Fin N) (Fin N) ℂ, ((3 : ℤ) : Matrix (Fin N) (Fin N) ℂ) * M = (3 : ℝ) • M := fun M => by
      rw [← zsmul_eq_mul, ← Int.cast_smul_eq_zsmul ℝ]
      norm_num
    simpa only [term, Word.eval, List.foldl, ite_true, Bool.false_eq_true, ite_false, Int.cast_one, Matrix.one_mul,
      three] using (all A B h).2.2

/-- **With two Higgs fields, one for each kind of quark, or with supersymmetry, a smooth number that is made of the
masses and mixings of three families of quarks alone and is the same at every energy above the masses of all particles,
to first order and whatever the strengths of the forces are, has one single value on every connected piece of the worlds
on which it is defined.** So it says nothing about the masses and mixings, except in which of several separate pieces
the world lies, for example by the sign of the difference between matter and antimatter. Harrison, Krishnan and Scott
wrote in 2010 that they had not succeeded in finding similar numbers there. Not covered are numbers that also contain
the strengths of the forces, and relations that stay true although no number in them is steady, such as a massless
quark. -/
theorem other_theories_leave_nothing_steady {W : Set (QuarkTables 3)} {f : QuarkTables 3 → ℝ} (hW : IsPreconnected W)
    (hf : SteadyNumber TwoHiggsRuns W f ∨ SteadyNumber SupersymmetryRuns W f) {x y : QuarkTables 3} (hx : x ∈ W)
    (hy : y ∈ W) : f x = f y := by
  rcases hf with hf | hf
  · obtain ⟨h0, h1, hG⟩ := three_parts_rest hf (c := 1 / 2) (k := 17 / 20) (k' := 1 / 4) (l := 9 / 4) (m := 8)
      (by norm_num) (by norm_num) (by norm_num) fun g A B t h => by
        rw [show (3 : ℝ) * (1 / 2) = 3 / 2 by norm_num] at h
        exact h
    exact hf.worlds_open.is_const_of_fderiv_eq_zero hW (hf.smooth.differentiableOn (by norm_num))
      (fun z hz => rests_of_three hf h0 h1 hG hz) hx hy
  · obtain ⟨h0, h1, hG⟩ := three_parts_rest hf (c := 1) (k := 13 / 15) (k' := 7 / 15) (l := 3) (m := 16 / 3)
      (by norm_num) (by norm_num) (by norm_num) fun g A B t h => by
        rw [show (3 : ℝ) * 1 = 3 by norm_num] at h
        exact h
    exact hf.worlds_open.is_const_of_fderiv_eq_zero hW (hf.smooth.differentiableOn (by norm_num))
      (fun z hz => rests_of_three hf h0 h1 hG hz) hx hy

private theorem analytic_det {N : ℕ} {F : QuarkTables N → Matrix (Fin N) (Fin N) ℂ}
    (hF : ∀ i j, AnalyticOnNhd ℝ (fun p => F p i j) Set.univ) :
    AnalyticOnNhd ℝ (fun p => Complex.normSq (F p).det) Set.univ := by
  have h1 : AnalyticOnNhd ℝ (fun p => (F p).det) Set.univ := by
    intro p _
    simp only [det_apply']
    exact Finset.analyticAt_fun_sum _ fun σ _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hF (σ i) i p trivial)
  intro p _
  simp only [Complex.normSq_apply]
  have h2 : AnalyticAt ℝ (fun p => (F p).det.re) p := (Complex.reCLM.analyticAt _).comp (h1 p trivial)
  have h3 : AnalyticAt ℝ (fun p => (F p).det.im) p := (Complex.imCLM.analyticAt _).comp (h1 p trivial)
  exact (h2.mul h2).add (h3.mul h3)

/-- three families: a steady number rests at every world along every change that leaves the product table alone -/
private theorem quiet_everywhere {W : Set (QuarkTables 3)} {f : QuarkTables 3 → ℝ}
    (hf : SteadyNumber StandardModelRuns W f) {A B : Matrix (Fin 3) (Fin 3) ℂ} (h : tablePoint A B ∈ W)
    (X : Matrix (Fin 3) (Fin 3) ℂ) :
    fderiv ℝ f (tablePoint A B) (tablePoint (X * A) (-(Xᴴ * B))) = 0 := by
  have tA := analytic_tables (N := 3)
  have sq := fun i j => analytic_mul tA.1 (analytic_adjoint tA.1) i j
  have sq' := fun i j => analytic_mul tA.2 (analytic_adjoint tA.2) i j
  have hD := analytic_det (analytic_mul (analytic_mul tA.1 tA.2)
    (fun i j => (analytic_mul sq sq' i j).sub (analytic_mul sq' sq i j)))
  refine zero_everywhere hf.worlds_open hD (x₀ := tablePoint (asComplex specialA) (asComplex specialB)) ?_
    (g := fun p => fderiv ℝ f p (tablePoint (X * of p.1) (-(Xᴴ * of p.2)))) ?_ ?_ h
  · have e : asComplex specialA * asComplex specialB * (asComplex specialA * (asComplex specialA)ᴴ *
        (asComplex specialB * (asComplex specialB)ᴴ) - asComplex specialB * (asComplex specialB)ᴴ *
        (asComplex specialA * (asComplex specialA)ᴴ)) =
        asComplex (specialA * specialB * (specialP * specialQ - specialQ * specialP)) := by
      rw [← special_squares.1, ← special_squares.2.1]
      simp only [map_mul, map_sub, asComplex_adjoint]
    have hd : (specialA * specialB * (specialP * specialQ - specialQ * specialP)).det ≠ 0 := by
      rw [det_fin_three]
      decide +kernel
    intro h0
    refine asComplex_det hd ?_
    rw [← e]
    exact Complex.normSq_eq_zero.1 h0
  · refine ((hf.smooth.fderiv_of_isOpen (m := 1) hf.worlds_open (by norm_num)).continuousOn).clm_apply ?_
    refine Continuous.continuousOn ?_
    have c1 : Continuous fun p : QuarkTables 3 => X * of p.1 := continuous_const.matrix_mul continuous_fst
    have c2 : Continuous fun p : QuarkTables 3 => -(Xᴴ * of p.2) := (continuous_const.matrix_mul continuous_snd).neg
    exact c1.prodMk c2
  · intro p hp hDp
    have h1 : (of p.1 * of p.2 * (of p.1 * (of p.1)ᴴ * (of p.2 * (of p.2)ᴴ) -
        of p.2 * (of p.2)ᴴ * (of p.1 * (of p.1)ᴴ))).det ≠ 0 := fun h0 => hDp (Complex.normSq_eq_zero.2 h0)
    rw [det_mul, det_mul] at h1
    exact all_quiet hf (A := of p.1) (B := of p.2) hp (fun h0 => h1 (by rw [h0, zero_mul, zero_mul]))
      (fun h0 => h1 (by rw [h0, mul_zero, zero_mul])) (fun h0 => h1 (by rw [h0, mul_zero])) X

open scoped ComplexOrder in
/-- two turnings make a table without a massless quark diagonal and positive -/
private theorem turned_diagonal {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (h : A.det ≠ 0) :
    ∃ (U V : Matrix (Fin N) (Fin N) ℂ) (s : Fin N → ℝ), U * Uᴴ = 1 ∧ V * Vᴴ = 1 ∧ (∀ i, 0 < s i) ∧
      U * A * V = diagonal (fun i => (s i : ℂ)) := by
  have hP : (Aᴴ * A).PosDef := by
    refine PosDef.conjTranspose_mul_self A fun x y hxy => ?_
    have h1 := congrArg (A⁻¹ *ᵥ ·) hxy
    simpa only [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h), one_mulVec] using h1
  obtain ⟨V, l, hV, hl, pos⟩ := exists_unitary_diagonal hP.isHermitian
  have hl0 := pos hP
  have hV' : Vᴴ * V = 1 := mul_eq_one_comm.1 hV
  have hs : ∀ i, ((√(l i) : ℝ) : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hl0 i)).ne'
  have hq : ∀ i, ((√(l i) : ℝ) : ℂ) * (√(l i) : ℝ) = l i := fun i => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hl0 i).le]
  have e : Vᴴ * (Aᴴ * A) * V = diagonal (fun i => (l i : ℂ)) := by
    calc Vᴴ * (Aᴴ * A) * V = Vᴴ * V * diagonal (fun i => (l i : ℂ)) * (Vᴴ * V) := by
          rw [hl]
          simp only [Matrix.mul_assoc]
      _ = diagonal (fun i => (l i : ℂ)) := by rw [hV', Matrix.one_mul, Matrix.mul_one]
  have hD : (diagonal fun i => ((√(l i) : ℝ) : ℂ)⁻¹)ᴴ = diagonal fun i => ((√(l i) : ℝ) : ℂ)⁻¹ := by
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    simp
  refine ⟨diagonal (fun i => ((√(l i) : ℝ) : ℂ)⁻¹) * Vᴴ * Aᴴ, V, fun i => √(l i), ?_, hV,
    fun i => Real.sqrt_pos.2 (hl0 i), ?_⟩
  · calc diagonal (fun i => ((√(l i) : ℝ) : ℂ)⁻¹) * Vᴴ * Aᴴ * (diagonal (fun i => ((√(l i) : ℝ) : ℂ)⁻¹) * Vᴴ * Aᴴ)ᴴ =
          diagonal (fun i => ((√(l i) : ℝ) : ℂ)⁻¹) * (Vᴴ * (Aᴴ * A) * V) *
            diagonal (fun i => ((√(l i) : ℝ) : ℂ)⁻¹) := by
          rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose, hD]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [e, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
          congr 1
          funext i
          rw [← hq i]
          have := hs i
          field_simp
  · calc diagonal (fun i => ((√(l i) : ℝ) : ℂ)⁻¹) * Vᴴ * Aᴴ * A * V =
          diagonal (fun i => ((√(l i) : ℝ) : ℂ)⁻¹) * (Vᴴ * (Aᴴ * A) * V) := by simp only [Matrix.mul_assoc]
      _ = diagonal (fun i => ((√(l i) : ℝ) : ℂ)) := by
          rw [e, diagonal_mul_diagonal]
          congr 1
          funext i
          rw [← hq i]
          have := hs i
          field_simp

/-- a table of three is only turned and gets a common factor if its change does not mix equal values -/
private theorem turning_left {F : Matrix (Fin 3) (Fin 3) ℂ} {F' V E : Matrix (Fin 3) (Fin 3) ℂ} {k : Fin 3 → ℝ}
    (dC : F.det ≠ 0) (hV : V * Vᴴ = 1) (hV' : Vᴴ * V = 1) (hK : F * Fᴴ = V * diagonal (fun i => (k i : ℂ)) * Vᴴ)
    (hE : E = Vᴴ * (F' * Fᴴ + F * F'ᴴ) * V) {s : ℝ}
    (same : ∀ i j, k i = k j → E i j = if i = j then ((2 * s * k i : ℝ) : ℂ) else 0) :
    ∃ Z Z' : Matrix (Fin 3) (Fin 3) ℂ, Zᴴ = -Z ∧ Z'ᴴ = -Z' ∧ F' = -(Z * F) + F * Z' + s • F := by
  obtain ⟨D, hD⟩ : ∃ D, D = F' * Fᴴ + F * F'ᴴ := ⟨_, rfl⟩
  rw [← hD] at hE
  have hD' : Dᴴ = D := by
    rw [hD, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, add_comm]
  have hDE : D = V * E * Vᴴ := by
    calc D = V * Vᴴ * D * (V * Vᴴ) := by rw [hV, Matrix.one_mul, Matrix.mul_one]
      _ = V * E * Vᴴ := by
        rw [hE]
        simp only [Matrix.mul_assoc]
  have hE' : ∀ i j, star (E j i) = E i j := fun i j => by
    have h : Eᴴ = E := by
      rw [hE, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hD', Matrix.mul_assoc]
    rw [← conjTranspose_apply, h]
  -- the turning that is left
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Matrix (Fin 3) (Fin 3) ℂ, ∀ i j, ζ i j = E i j / ((k i : ℂ) - k j) :=
    ⟨of fun i j => E i j / ((k i : ℂ) - k j), fun _ _ => rfl⟩
  have hζ' : ζᴴ = -ζ := by
    ext i j
    rw [conjTranspose_apply, Matrix.neg_apply, hζ, hζ, star_div₀, hE', star_sub, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal, ← neg_sub (k i : ℂ) (k j), div_neg]
  have key : E = -(ζ * diagonal (fun i => (k i : ℂ))) + diagonal (fun i => (k i : ℂ)) * ζ +
      (2 * s) • diagonal (fun i => (k i : ℂ)) := by
    ext i j
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.neg_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply, hζ]
    rcases eq_or_ne (k i) (k j) with h | h
    · rw [same i j h, h, sub_self, div_zero, zero_mul, mul_zero, neg_zero, add_zero, zero_add, diagonal_apply]
      split_ifs
      · rw [h]
        simp
      · rw [smul_zero]
    · have hn : (k i : ℂ) - k j ≠ 0 := sub_ne_zero.2 fun h0 => h (Complex.ofReal_injective h0)
      rw [diagonal_apply_ne _ fun h0 => h (congrArg k h0), smul_zero, add_zero]
      field_simp
      ring
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = V * ζ * Vᴴ := ⟨_, rfl⟩
  have hZ' : Zᴴ = -Z := by
    rw [hZ, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hζ', Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
  have hD2 : D = -(Z * (F * Fᴴ)) + F * Fᴴ * Z + (2 * s) • (F * Fᴴ) := by
    rw [hDE, hK, hZ, mul_turned hV', mul_turned hV', key]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
  have uC : F⁻¹ * F = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.2 dC)
  have uC' : F * F⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.2 dC)
  have uC'' : Fᴴ * (F⁻¹)ᴴ = 1 := by rw [← conjTranspose_mul, uC, conjTranspose_one]
  obtain ⟨Z₂, hZ₂⟩ : ∃ Z₂, Z₂ = F⁻¹ * (F' + Z * F - s • F) := ⟨_, rfl⟩
  have hC2 : F * Z₂ = F' + Z * F - s • F := by rw [hZ₂, ← Matrix.mul_assoc, uC', Matrix.one_mul]
  refine ⟨Z, Z₂, hZ', ?_, ?_⟩
  · have h4 : F * Z₂ * Fᴴ = F' * Fᴴ + Z * (F * Fᴴ) - s • (F * Fᴴ) := by
      rw [hC2, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc Z]
    have h5 : F * Z₂ᴴ * Fᴴ = F * F'ᴴ - F * Fᴴ * Z - s • (F * Fᴴ) := by
      have h := congrArg conjTranspose h4
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_sub, conjTranspose_add,
        conjTranspose_mul F', conjTranspose_conjTranspose, conjTranspose_mul Z, self_adjoint_square, hZ',
        conjTranspose_smul, self_adjoint_square, star_trivial, Matrix.mul_neg, ← sub_eq_add_neg,
        ← Matrix.mul_assoc] at h
      exact h
    have h6 : F * (Z₂ᴴ + Z₂) * Fᴴ = 0 := by
      have h7 : F * F'ᴴ - F * Fᴴ * Z - s • (F * Fᴴ) +
          (F' * Fᴴ + Z * (F * Fᴴ) - s • (F * Fᴴ)) = F' * Fᴴ + F * F'ᴴ -
            (-(Z * (F * Fᴴ)) + F * Fᴴ * Z + (2 * s) • (F * Fᴴ)) := by module
      rw [Matrix.mul_add, Matrix.add_mul, h4, h5, h7, ← hD, ← hD2, sub_self]
    have h8 : Z₂ᴴ + Z₂ = 0 := by
      calc Z₂ᴴ + Z₂ = F⁻¹ * (F * (Z₂ᴴ + Z₂) * Fᴴ) * (F⁻¹)ᴴ := by
            rw [Matrix.mul_assoc _ _ (F⁻¹)ᴴ, Matrix.mul_assoc _ _ (F⁻¹)ᴴ, uC'', Matrix.mul_one,
              ← Matrix.mul_assoc, uC, Matrix.one_mul]
        _ = 0 := by rw [h6, Matrix.mul_zero, Matrix.zero_mul]
    exact eq_neg_of_add_eq_zero_left h8
  · rw [hC2]
    abel

/-- three families: Hermitian tables whose first three powers have the same traces differ by a turning -/
private theorem same_values {H H' : Matrix (Fin 3) (Fin 3) ℂ} (h : H.IsHermitian) (h' : H'.IsHermitian)
    (t1 : H.trace.re = H'.trace.re) (t2 : (H ^ 2).trace.re = (H' ^ 2).trace.re)
    (t3 : (H ^ 3).trace.re = (H' ^ 3).trace.re) : ∃ U : Matrix (Fin 3) (Fin 3) ℂ, U * Uᴴ = 1 ∧ H' = U * H * Uᴴ := by
  have frame : ∀ {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.IsHermitian), ∃ V : Matrix (Fin 3) (Fin 3) ℂ, V * Vᴴ = 1 ∧
      Vᴴ * V = 1 ∧ M = V * diagonal (fun i => (hM.eigenvalues i : ℂ)) * Vᴴ := by
    intro M hM
    have h1 : (hM.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) *
        star (hM.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) = 1 :=
      Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2
    refine ⟨(hM.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ), h1, mul_eq_one_comm.1 h1, ?_⟩
    have h2 := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h2
    exact h2
  have powers : ∀ {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.IsHermitian) (n : ℕ),
      (M ^ n).trace.re = hM.eigenvalues 0 ^ n + hM.eigenvalues 1 ^ n + hM.eigenvalues 2 ^ n := by
    intro M hM n
    obtain ⟨V, hV, hV', e⟩ := frame hM
    have h1 : M ^ n = V * diagonal (fun i => ((hM.eigenvalues i ^ n : ℝ) : ℂ)) * Vᴴ := by
      induction n with
      | zero => simp only [pow_zero, Complex.ofReal_one, diagonal_one, Matrix.mul_one, hV]
      | succ n ih =>
        rw [pow_succ, ih]
        refine (congrArg (V * diagonal (fun i => ((hM.eigenvalues i ^ n : ℝ) : ℂ)) * Vᴴ * ·) e).trans ?_
        rw [mul_turned hV', diagonal_mul_diagonal]
        simp only [pow_succ, Complex.ofReal_mul]
    rw [h1, trace_turned hV', trace_diagonal, Fin.sum_univ_three, Complex.add_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_re, Complex.ofReal_re]
  have p1 := powers h 1
  have p1' := powers h' 1
  rw [pow_one] at p1 p1'
  rw [p1, p1', pow_one, pow_one, pow_one, pow_one, pow_one, pow_one] at t1
  rw [powers h 2, powers h' 2] at t2
  rw [powers h 3, powers h' 3] at t3
  have hc : h.eigenvalues = h'.eigenvalues := by
    rw [IsHermitian.eigenvalues_eq_eigenvalues_iff, h.charpoly_eq, h'.charpoly_eq, Fin.prod_univ_three,
      Fin.prod_univ_three]
    have e2 : h.eigenvalues 0 * h.eigenvalues 1 + h.eigenvalues 0 * h.eigenvalues 2 +
        h.eigenvalues 1 * h.eigenvalues 2 = h'.eigenvalues 0 * h'.eigenvalues 1 +
        h'.eigenvalues 0 * h'.eigenvalues 2 + h'.eigenvalues 1 * h'.eigenvalues 2 := by
      linear_combination (h.eigenvalues 0 + h.eigenvalues 1 + h.eigenvalues 2 + h'.eigenvalues 0 + h'.eigenvalues 1 +
        h'.eigenvalues 2) / 2 * t1 - t2 / 2
    have e3 : h.eigenvalues 0 * h.eigenvalues 1 * h.eigenvalues 2 =
        h'.eigenvalues 0 * h'.eigenvalues 1 * h'.eigenvalues 2 := by
      linear_combination ((h.eigenvalues 0 + h.eigenvalues 1 + h.eigenvalues 2) ^ 2 +
        (h.eigenvalues 0 + h.eigenvalues 1 + h.eigenvalues 2) *
          (h'.eigenvalues 0 + h'.eigenvalues 1 + h'.eigenvalues 2) +
        (h'.eigenvalues 0 + h'.eigenvalues 1 + h'.eigenvalues 2) ^ 2) / 6 * t1 -
        (h.eigenvalues 0 ^ 2 + h.eigenvalues 1 ^ 2 + h.eigenvalues 2 ^ 2) / 2 * t1 -
        (h'.eigenvalues 0 + h'.eigenvalues 1 + h'.eigenvalues 2) / 2 * t2 + t3 / 3
    have expand : ∀ a b c : ℝ, (Polynomial.X - Polynomial.C (a : ℂ)) * (Polynomial.X - Polynomial.C (b : ℂ)) *
        (Polynomial.X - Polynomial.C (c : ℂ)) = Polynomial.X ^ 3 -
          Polynomial.C ((a + b + c : ℝ) : ℂ) * Polynomial.X ^ 2 +
          Polynomial.C ((a * b + a * c + b * c : ℝ) : ℂ) * Polynomial.X - Polynomial.C ((a * b * c : ℝ) : ℂ) := by
      intro a b c
      simp only [Complex.ofReal_add, Complex.ofReal_mul, map_add, map_mul]
      ring
    have s1 := expand (h.eigenvalues 0) (h.eigenvalues 1) (h.eigenvalues 2)
    rw [t1, e2, e3, ← expand] at s1
    exact s1
  obtain ⟨V, hV, hV', e⟩ := frame h
  obtain ⟨V', hV₂, hV₂', e'⟩ := frame h'
  refine ⟨V' * Vᴴ, ?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV', Matrix.one_mul,
      hV₂]
  · rw [← hc] at e'
    calc H' = V' * (Vᴴ * V) * diagonal (fun i => (h.eigenvalues i : ℂ)) * (Vᴴ * V) * V'ᴴ := by
          rw [hV', Matrix.mul_one, Matrix.mul_one]
          exact e'
      _ = V' * Vᴴ * (V * diagonal (fun i => (h.eigenvalues i : ℂ)) * Vᴴ) * (V' * Vᴴ)ᴴ := by
          rw [conjTranspose_mul, conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = V' * Vᴴ * H * (V' * Vᴴ)ᴴ := by rw [← e]

/-- three families: product tables with the same two ratios differ by two turnings and a factor -/
private theorem same_ratios {C C' : Matrix (Fin 3) (Fin 3) ℂ} (hC : C.det ≠ 0) (hC' : C'.det ≠ 0)
    (h2 : powerRatio 2 C = powerRatio 2 C') (h3 : powerRatio 3 C = powerRatio 3 C') :
    ∃ (U V : Matrix (Fin 3) (Fin 3) ℂ) (c : ℝ), U * Uᴴ = 1 ∧ V * Vᴴ = 1 ∧ 0 < c ∧ C' = c • (U * C * V) := by
  have pos : ∀ {D : Matrix (Fin 3) (Fin 3) ℂ}, D.det ≠ 0 → 0 < (D * Dᴴ).trace.re := fun {D} hD =>
    (square_weight_nonneg D).lt_of_ne fun h0 => hD (by rw [zero_of_trace h0.symm, det_zero])
  have p := pos hC
  have p' := pos hC'
  obtain ⟨r, hr⟩ : ∃ r, r = (C' * C'ᴴ).trace.re / (C * Cᴴ).trace.re := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact div_pos p' p
  have scaled : ∀ n : ℕ, ((r • (C * Cᴴ)) ^ n).trace.re = r ^ n * ((C * Cᴴ) ^ n).trace.re := fun n => by
    rw [smul_pow, trace_smul, Complex.smul_re, smul_eq_mul]
  have moved : ∀ n : ℕ, powerRatio n C = powerRatio n C' →
      ((r • (C * Cᴴ)) ^ n).trace.re = ((C' * C'ᴴ) ^ n).trace.re := fun n h => by
    rw [powerRatio, powerRatio, div_eq_div_iff (pow_ne_zero n p.ne') (pow_ne_zero n p'.ne')] at h
    rw [scaled, hr, div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero n p.ne'), ← h, mul_comm]
  have t1 : (r • (C * Cᴴ)).trace.re = (C' * C'ᴴ).trace.re := by
    have h1 := scaled 1
    rw [pow_one, pow_one, pow_one] at h1
    rw [h1, hr, div_mul_cancel₀ _ p.ne']
  obtain ⟨U, hU, e⟩ := same_values (H := r • (C * Cᴴ)) (H' := C' * C'ᴴ)
    (by rw [IsHermitian, conjTranspose_smul, self_adjoint_square, star_trivial]) (self_adjoint_square C') t1
    (moved 2 h2) (moved 3 h3)
  have dU : U.det ≠ 0 := fun h0 => by
    have h1 := congrArg det hU
    rw [det_mul, h0, zero_mul, det_one] at h1
    exact zero_ne_one h1
  obtain ⟨D, hD⟩ : ∃ D, D = √r • (U * C) := ⟨_, rfl⟩
  have hDD : D * Dᴴ = C' * C'ᴴ := by
    rw [e, hD, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt hr0.le, conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  have dD : D.det ≠ 0 := by
    rw [hD, det_smul_of_tower, det_mul]
    exact smul_ne_zero (pow_ne_zero _ (Real.sqrt_pos.2 hr0).ne') (mul_ne_zero dU hC)
  have u1 : D * D⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.2 dD)
  have u2 : D⁻¹ * D = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.2 dD)
  have u3 : Dᴴ * (D⁻¹)ᴴ = 1 := by rw [← conjTranspose_mul, u2, conjTranspose_one]
  refine ⟨U, D⁻¹ * C', √r, hU, ?_, Real.sqrt_pos.2 hr0, ?_⟩
  · calc D⁻¹ * C' * (D⁻¹ * C')ᴴ = D⁻¹ * (C' * C'ᴴ) * (D⁻¹)ᴴ := by
          rw [conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = D⁻¹ * D * (Dᴴ * (D⁻¹)ᴴ) := by
          rw [← hDD]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [u2, u3, Matrix.one_mul]
  · rw [← Matrix.smul_mul, ← hD, ← Matrix.mul_assoc, u1, Matrix.one_mul]

/-- three different values: at a moment at which the two ratios rest, all three values grow by the same factor -/
private theorem different_values_grow {F : ℝ → Matrix (Fin 3) (Fin 3) ℂ} {F' V E : Matrix (Fin 3) (Fin 3) ℂ}
    {k : Fin 3 → ℝ} {t : ℝ} (hF : ∀ i j, HasDerivAt (fun u => F u i j) (F' i j) t) (dC : (F t).det ≠ 0)
    (hV : V * Vᴴ = 1) (hV' : Vᴴ * V = 1) (hK : F t * (F t)ᴴ = V * diagonal (fun i => (k i : ℂ)) * Vᴴ)
    (hE : E = Vᴴ * (F' * (F t)ᴴ + F t * F'ᴴ) * V) (inj : Function.Injective k)
    (h2 : HasDerivAt (fun u => powerRatio 2 (F u)) 0 t) (h3 : HasDerivAt (fun u => powerRatio 3 (F u)) 0 t) :
    ∃ s : ℝ, ∀ i j, k i = k j → E i j = if i = j then ((2 * s * k i : ℝ) : ℂ) else 0 := by
  have hd := entries_mul hF (entries_adjoint hF)
  obtain ⟨D, hD⟩ : ∃ D, D = F' * (F t)ᴴ + F t * F'ᴴ := ⟨_, rfl⟩
  rw [← hD] at hd hE
  have hD' : Dᴴ = D := by
    rw [hD, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, add_comm]
  have hDE : D = V * E * Vᴴ := by
    calc D = V * Vᴴ * D * (V * Vᴴ) := by rw [hV, Matrix.one_mul, Matrix.mul_one]
      _ = V * E * Vᴴ := by
        rw [hE]
        simp only [Matrix.mul_assoc]
  have hE' : ∀ i j, star (E j i) = E i j := fun i j => by
    have h : Eᴴ = E := by
      rw [hE, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hD', Matrix.mul_assoc]
    rw [← conjTranspose_apply, h]
  have rE : ∀ i, E i i = ((E i i).re : ℂ) := fun i => (Complex.conj_eq_iff_re.1 (hE' i i)).symm
  -- the sums of powers
  have p1 : (F t * (F t)ᴴ).trace = ((k 0 + k 1 + k 2 : ℝ) : ℂ) := by
    rw [hK, trace_turned hV', trace_diagonal, Fin.sum_univ_three]
    push_cast
    ring
  have n1 : k 0 + k 1 + k 2 ≠ 0 := fun h0 => dC (by
    rw [zero_of_trace (G := F t) (by rw [p1, h0]; rfl), det_zero])
  have p2 : ((F t * (F t)ᴴ) ^ 2).trace.re = k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 := by
    rw [pow_two, hK, mul_turned hV', trace_turned hV', diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_three]
    simp
    ring
  have p3 : ((F t * (F t)ᴴ) ^ 3).trace.re = k 0 ^ 3 + k 1 ^ 3 + k 2 ^ 3 := by
    rw [pow_three', hK, mul_turned hV', mul_turned hV', trace_turned hV', diagonal_mul_diagonal, diagonal_mul_diagonal,
      trace_diagonal, Fin.sum_univ_three]
    simp
    ring
  have d1 : HasDerivAt (fun u => (F u * (F u)ᴴ).trace.re) ((E 0 0).re + (E 1 1).re + (E 2 2).re) t := by
    refine (entries_trace hd).congr_deriv ?_
    rw [hDE, trace_turned hV', trace_fin_three]
    simp
  have d2 : HasDerivAt (fun u => ((F u * (F u)ᴴ) ^ 2).trace.re)
      (2 * (k 0 * (E 0 0).re + k 1 * (E 1 1).re + k 2 * (E 2 2).re)) t := by
    have h := entries_trace (entries_mul hd hd)
    simp only [← pow_two] at h
    refine h.congr_deriv ?_
    rw [hDE, hK, mul_turned hV', mul_turned hV', trace_add, trace_turned hV', trace_turned hV', trace_fin_three,
      trace_fin_three]
    simp only [mul_diagonal, diagonal_mul, Complex.add_re, Complex.re_mul_ofReal, Complex.re_ofReal_mul]
    ring
  have d3 : HasDerivAt (fun u => ((F u * (F u)ᴴ) ^ 3).trace.re)
      (3 * (k 0 ^ 2 * (E 0 0).re + k 1 ^ 2 * (E 1 1).re + k 2 ^ 2 * (E 2 2).re)) t := by
    have h := entries_trace (entries_mul (entries_mul hd hd) hd)
    simp only [← pow_three'] at h
    refine h.congr_deriv ?_
    rw [hDE, hK, mul_turned hV', mul_turned hV', mul_turned hV', Matrix.add_mul, mul_turned hV', mul_turned hV',
      mul_turned hV', trace_add, trace_add, trace_turned hV', trace_turned hV', trace_turned hV', trace_fin_three,
      trace_fin_three, trace_fin_three]
    simp only [mul_diagonal, diagonal_mul, diagonal_mul_diagonal, Complex.add_re, Complex.re_mul_ofReal,
      Complex.re_ofReal_mul, ← Complex.ofReal_mul]
    ring
  have r2 := resting_ratio d2 (d1.fun_pow 2) (pow_ne_zero 2 (by rw [p1, Complex.ofReal_re]; exact n1)) h2
  have r3 := resting_ratio d3 (d1.fun_pow 3) (pow_ne_zero 3 (by rw [p1, Complex.ofReal_re]; exact n1)) h3
  rw [p1, p2, Complex.ofReal_re] at r2
  rw [p1, p3, Complex.ofReal_re] at r3
  simp only [Nat.reduceSub, Nat.cast_ofNat] at r2 r3
  have e1 : (k 0 * (E 0 0).re + k 1 * (E 1 1).re + k 2 * (E 2 2).re) * (k 0 + k 1 + k 2) =
      (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) * ((E 0 0).re + (E 1 1).re + (E 2 2).re) :=
    mul_right_cancel₀ n1 (by linear_combination r2 / 2)
  have e2 : (k 0 ^ 2 * (E 0 0).re + k 1 ^ 2 * (E 1 1).re + k 2 ^ 2 * (E 2 2).re) * (k 0 + k 1 + k 2) =
      (k 0 ^ 3 + k 1 ^ 3 + k 2 ^ 3) * ((E 0 0).re + (E 1 1).re + (E 2 2).re) :=
    mul_right_cancel₀ (pow_ne_zero 2 n1) (by linear_combination r3 / 3)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, 2 * s * (k 0 + k 1 + k 2) = (E 0 0).re + (E 1 1).re + (E 2 2).re :=
    ⟨((E 0 0).re + (E 1 1).re + (E 2 2).re) / (2 * (k 0 + k 1 + k 2)), by field_simp⟩
  have hδ := three_sums (x := fun i => (E i i).re - 2 * s * k i) inj (by linarith)
    (mul_right_cancel₀ n1 (by linear_combination e1 - (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) * hs))
    (mul_right_cancel₀ n1 (by linear_combination e2 - (k 0 ^ 3 + k 1 ^ 3 + k 2 ^ 3) * hs))
  refine ⟨s, fun i j h => ?_⟩
  obtain rfl := inj h
  rw [ite_eq_left rfl, rE i, sub_eq_zero.1 (hδ i)]

/-- two or three equal values: along a path on which the two ratios never change they stay equal -/
private theorem equal_values_grow {F : ℝ → Matrix (Fin 3) (Fin 3) ℂ} {F' V E : Matrix (Fin 3) (Fin 3) ℂ}
    {k : Fin 3 → ℝ} {t : ℝ} (hF : ∀ i j, HasDerivAt (fun u => F u i j) (F' i j) t) (dC : ∀ u, (F u).det ≠ 0)
    (hV : V * Vᴴ = 1) (hV' : Vᴴ * V = 1) (hK : F t * (F t)ᴴ = V * diagonal (fun i => (k i : ℂ)) * Vᴴ)
    (hE : E = Vᴴ * (F' * (F t)ᴴ + F t * F'ᴴ) * V) {α β : ℝ} (two : ∀ i, k i = α ∨ k i = β)
    (h2 : ∀ u, powerRatio 2 (F t) = powerRatio 2 (F u)) (h3 : ∀ u, powerRatio 3 (F t) = powerRatio 3 (F u)) :
    ∃ s : ℝ, ∀ i j, k i = k j → E i j = if i = j then ((2 * s * k i : ℝ) : ℂ) else 0 := by
  have hd := entries_mul hF (entries_adjoint hF)
  obtain ⟨D, hD⟩ : ∃ D, D = F' * (F t)ᴴ + F t * F'ᴴ := ⟨_, rfl⟩
  rw [← hD] at hd hE
  have hτ : (F t * (F t)ᴴ).trace.re ≠ 0 := fun h0 => dC t (by rw [zero_of_trace h0, det_zero])
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ u, g u = (F u * (F u)ᴴ).trace.re / (F t * (F t)ᴴ).trace.re := ⟨_, fun _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, 2 * s = D.trace.re / (F t * (F t)ᴴ).trace.re :=
    ⟨D.trace.re / (F t * (F t)ᴴ).trace.re / 2, by ring⟩
  have dg : HasDerivAt g (2 * s) t := by
    rw [hs, show g = fun u => (F u * (F u)ᴴ).trace.re / (F t * (F t)ᴴ).trace.re from funext hg]
    exact (entries_trace hd).div_const _
  have gt : g t = 1 := by rw [hg, div_self hτ]
  have moved : ∀ u, ∃ U : Matrix (Fin 3) (Fin 3) ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      F u * (F u)ᴴ = g u • (U * (F t * (F t)ᴴ) * Uᴴ) := by
    intro u
    obtain ⟨U, V', c, hU, hV₂, -, e⟩ := same_ratios (dC t) (dC u) (h2 u) (h3 u)
    have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
    have e1 : F u * (F u)ᴴ = (c * c) • (U * (F t * (F t)ᴴ) * Uᴴ) := by
      calc F u * (F u)ᴴ = (c * c) • (U * F t * (V' * V'ᴴ) * (F t)ᴴ * Uᴴ) := by
            rw [e, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul, conjTranspose_mul,
              conjTranspose_mul]
            simp only [Matrix.mul_assoc]
        _ = (c * c) • (U * (F t * (F t)ᴴ) * Uᴴ) := by
            rw [hV₂, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    refine ⟨U, hU, hU', ?_⟩
    rw [hg, e1, trace_smul, trace_turned hU', Complex.smul_re, smul_eq_mul, mul_div_cancel_right₀ _ hτ]
  have part : ∀ u, ∃ U : Matrix (Fin 3) (Fin 3) ℂ, Uᴴ * U = 1 ∧ ∀ γ : ℝ,
      F u * (F u)ᴴ - (g u * γ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
        g u • (U * (V * diagonal (fun i => ((k i - γ : ℝ) : ℂ)) * Vᴴ) * Uᴴ) := by
    intro u
    obtain ⟨U, hU, hU', e⟩ := moved u
    refine ⟨U, hU', fun γ => ?_⟩
    have e2 : V * diagonal (fun i => ((k i - γ : ℝ) : ℂ)) * Vᴴ =
        F t * (F t)ᴴ - γ • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      have e3 : diagonal (fun i => ((k i - γ : ℝ) : ℂ)) = diagonal (fun i => (k i : ℂ)) -
          γ • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        ext i j
        rw [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, diagonal_apply, one_apply]
        split_ifs
        · simp
        · simp
      rw [e3, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV, hK]
    rw [e2, e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU, smul_sub,
      smul_smul]
  have step : ∀ γ : ℝ, ∀ i j, HasDerivAt (fun u => (F u * (F u)ᴴ - (g u * γ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) i j)
      ((D - (2 * s * γ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) i j) t := fun γ i j => by
    simp only [Matrix.sub_apply, Matrix.smul_apply]
    exact (hd i j).sub ((dg.mul_const γ).smul_const _)
  have shift : ∀ γ : ℝ, Vᴴ * (D - (2 * s * γ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * V =
      E - (2 * s * γ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := fun γ => by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV', hE]
  have entry : ∀ (γ : ℝ) (i j : Fin 3), (E - (2 * s * γ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) i j = 0 →
      E i j = if i = j then ((2 * s * γ : ℝ) : ℂ) else 0 := fun γ i j h => by
    rw [Matrix.sub_apply, Matrix.smul_apply, one_apply, sub_eq_zero] at h
    rw [h]
    split_ifs
    · simp
    · simp
  refine ⟨s, fun i j hij => ?_⟩
  rcases eq_or_ne α β with h | h
  · -- three equal values
    have root : ∀ u, F u * (F u)ᴴ - (g u * α) • (1 : Matrix (Fin 3) (Fin 3) ℂ) = 0 := fun u => by
      obtain ⟨U, -, e⟩ := part u
      have z : (fun i => ((k i - α : ℝ) : ℂ)) = 0 := by
        funext i
        rw [((two i).imp id fun h0 => h0.trans h.symm).elim id id, sub_self, Complex.ofReal_zero, Pi.zero_apply]
      rw [e, z, show diagonal (0 : Fin 3 → ℂ) = 0 from diagonal_zero]
      simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero]
    have all := step α
    simp only [root] at all
    have flat : D - (2 * s * α) • (1 : Matrix (Fin 3) (Fin 3) ℂ) = 0 := by
      ext i j
      exact (all i j).unique (hasDerivAt_const t ((0 : Matrix (Fin 3) (Fin 3) ℂ) i j))
    rw [((two i).imp id fun h0 => h0.trans h.symm).elim id id]
    refine entry α i j ?_
    rw [← shift, flat, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
  · -- two equal values
    have root : ∀ u, (F u * (F u)ᴴ - (g u * α) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
        (F u * (F u)ᴴ - (g u * β) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 0 := fun u => by
      obtain ⟨U, hU', e⟩ := part u
      have z : (fun i => ((k i - α : ℝ) : ℂ) * ((k i - β : ℝ) : ℂ)) = 0 := by
        funext i
        rcases two i with h | h
        · rw [h, sub_self, Complex.ofReal_zero, zero_mul, Pi.zero_apply]
        · rw [h, sub_self, Complex.ofReal_zero, mul_zero, Pi.zero_apply]
      rw [e, e, Matrix.smul_mul, Matrix.mul_smul, mul_turned hU', mul_turned hV', diagonal_mul_diagonal, z,
        show diagonal (0 : Fin 3 → ℂ) = 0 from diagonal_zero]
      simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero]
    have all := entries_mul (step α) (step β)
    simp only [root] at all
    have flat : (D - (2 * s * α) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
          (F t * (F t)ᴴ - (g t * β) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) +
        (F t * (F t)ᴴ - (g t * α) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
          (D - (2 * s * β) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 0 := by
      ext i j
      exact (all i j).unique (hasDerivAt_const t ((0 : Matrix (Fin 3) (Fin 3) ℂ) i j))
    have frame : ∀ γ : ℝ, Vᴴ * (F t * (F t)ᴴ - (g t * γ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * V =
        diagonal (fun i => ((k i - γ : ℝ) : ℂ)) := fun γ => by
      have e1 : Vᴴ * (V * diagonal (fun i => (k i : ℂ)) * Vᴴ) * V = diagonal (fun i => (k i : ℂ)) := by
        calc Vᴴ * (V * diagonal (fun i => (k i : ℂ)) * Vᴴ) * V =
              Vᴴ * V * diagonal (fun i => (k i : ℂ)) * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
          _ = diagonal (fun i => (k i : ℂ)) := by rw [hV', Matrix.one_mul, Matrix.mul_one]
      rw [gt, one_mul, hK, Matrix.mul_sub, Matrix.sub_mul, e1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV']
      ext i j
      rw [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, diagonal_apply, one_apply]
      split_ifs
      · simp
      · simp
    have inner : (E - (2 * s * α) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * diagonal (fun i => ((k i - β : ℝ) : ℂ)) +
        diagonal (fun i => ((k i - α : ℝ) : ℂ)) * (E - (2 * s * β) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 0 := by
      rw [← shift, ← shift, ← frame, ← frame]
      have e1 : ∀ X Y : Matrix (Fin 3) (Fin 3) ℂ, Vᴴ * X * V * (Vᴴ * Y * V) = Vᴴ * (X * Y) * V := fun X Y => by
        calc Vᴴ * X * V * (Vᴴ * Y * V) = Vᴴ * X * (V * Vᴴ) * Y * V := by simp only [Matrix.mul_assoc]
          _ = Vᴴ * (X * Y) * V := by rw [hV, Matrix.mul_one, Matrix.mul_assoc Vᴴ]
      rw [e1, e1, ← Matrix.add_mul, ← Matrix.mul_add, flat, Matrix.mul_zero, Matrix.zero_mul]
    have h1 := congrFun (congrFun inner i) j
    rw [Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.zero_apply] at h1
    rcases two i with hi | hi
    · rw [hi, sub_self, Complex.ofReal_zero, zero_mul, add_zero, ← hij, hi] at h1
      rw [hi]
      exact entry α i j ((mul_eq_zero.1 h1).resolve_right (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 h)))
    · rw [← hij, hi, sub_self, Complex.ofReal_zero, mul_zero, zero_add] at h1
      rw [hi]
      exact entry β i j ((mul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 h.symm)))

/-- three families, at one moment of a path on which the two ratios never change -/
private theorem rests_on_the_path {W : Set (QuarkTables 3)} {f : QuarkTables 3 → ℝ}
    (hf : SteadyNumber StandardModelRuns W f) {A B : ℝ → Matrix (Fin 3) (Fin 3) ℂ} {A' B' : Matrix (Fin 3) (Fin 3) ℂ}
    {t : ℝ} (hA : ∀ i j, HasDerivAt (fun u => A u i j) (A' i j) t)
    (hB : ∀ i j, HasDerivAt (fun u => B u i j) (B' i j) t) (h : tablePoint (A t) (B t) ∈ W)
    (dA : ∀ u, (A u).det ≠ 0) (dB : ∀ u, (B u).det ≠ 0)
    (h2 : ∀ u, powerRatio 2 ((A t)ᴴ * B t) = powerRatio 2 ((A u)ᴴ * B u))
    (h3 : ∀ u, powerRatio 3 ((A t)ᴴ * B t) = powerRatio 3 ((A u)ᴴ * B u)) :
    HasDerivAt (fun u => f (tablePoint (A u) (B u))) 0 t := by
  have hC := entries_mul (entries_adjoint hA) hB
  have dC : ∀ u, ((A u)ᴴ * B u).det ≠ 0 := fun u => by
    rw [det_mul, det_conjTranspose]
    exact mul_ne_zero (star_ne_zero.2 (dA u)) (dB u)
  obtain ⟨V, k, hV, hK, -⟩ := exists_unitary_diagonal (A := (A t)ᴴ * B t * ((A t)ᴴ * B t)ᴴ) (self_adjoint_square _)
  have hV' : Vᴴ * V = 1 := mul_eq_one_comm.1 hV
  obtain ⟨s, hs⟩ : ∃ s : ℝ, ∀ i j, k i = k j →
      (Vᴴ * ((A'ᴴ * B t + (A t)ᴴ * B') * ((A t)ᴴ * B t)ᴴ + (A t)ᴴ * B t * (A'ᴴ * B t + (A t)ᴴ * B')ᴴ) * V) i j =
        if i = j then ((2 * s * k i : ℝ) : ℂ) else 0 := by
    have grow : ∀ α β : ℝ, (∀ i, k i = α ∨ k i = β) → _ := fun α β two =>
      equal_values_grow hC dC hV hV' hK rfl two h2 h3
    by_cases h01 : k 0 = k 1
    · refine grow (k 0) (k 2) fun i => ?_
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inl h01.symm
      · exact Or.inr rfl
    by_cases h02 : k 0 = k 2
    · refine grow (k 0) (k 1) fun i => ?_
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl h02.symm
    by_cases h12 : k 1 = k 2
    · refine grow (k 0) (k 1) fun i => ?_
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr h12.symm
    refine different_values_grow hC (dC t) hV hV' hK rfl ?_
      ((hasDerivAt_const t _).congr_of_eventuallyEq (Eventually.of_forall fun u => (h2 u).symm))
      ((hasDerivAt_const t _).congr_of_eventuallyEq (Eventually.of_forall fun u => (h3 u).symm))
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij h01
    · exact absurd hij h02
    · exact absurd hij.symm h01
    · rfl
    · exact absurd hij h12
    · exact absurd hij.symm h02
    · exact absurd hij.symm h12
    · rfl
  obtain ⟨Z, Z', hZ, hZ', e⟩ := turning_left (dC t) hV hV' hK rfl hs
  have uA : (A t)⁻¹ * A t = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (dA t))
  have uA' : ((A t)⁻¹)ᴴ * (A t)ᴴ = 1 := by
    rw [← conjTranspose_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (dA t)), conjTranspose_one]
  have q : fderiv ℝ f (tablePoint (A t) (B t)) (tablePoint ((A' - A t * Z) * (A t)⁻¹ * A t)
      (-(((A' - A t * Z) * (A t)⁻¹)ᴴ * B t))) = 0 := quiet_everywhere hf h _
  have e1 : (A' - A t * Z) * (A t)⁻¹ * A t = A' - A t * Z := by rw [Matrix.mul_assoc, uA, Matrix.mul_one]
  have e2 : -(((A' - A t * Z) * (A t)⁻¹)ᴴ * B t) = B' - B t * Z' - s • B t := by
    have h4 : (A' - A t * Z)ᴴ * B t = -((A t)ᴴ * (B' - B t * Z' - s • B t)) := by
      rw [conjTranspose_sub, conjTranspose_mul, hZ, Matrix.sub_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.mul_smul, eq_sub_of_add_eq e, Matrix.mul_assoc Z, ← Matrix.mul_assoc (A t)ᴴ (B t) Z']
      abel
    rw [conjTranspose_mul, Matrix.mul_assoc, h4, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, uA', Matrix.one_mul]
  refine (number_changes hf hA hB h).congr_deriv ?_
  have e3 : tablePoint A' B' = tablePoint ((A' - A t * Z) * (A t)⁻¹ * A t) (-(((A' - A t * Z) * (A t)⁻¹)ᴴ * B t)) +
      tablePoint (0 * A t + A t * Z) (0 * B t + B t * Z') + s • tablePoint 0 (B t) := by
    rw [e1, e2, ← point_smul, ← point_add, ← point_add, Matrix.zero_mul, Matrix.zero_mul, zero_add, zero_add, smul_zero,
      add_zero, sub_add_cancel]
    congr 1
    abel
  rw [e3, map_add, map_add, map_smul, q, turning_rests hf h (by simp) hZ hZ', (steady_parts hf h).2.1, smul_zero,
    add_zero, add_zero]

/-- **With three families every smooth number that is made of the quarks' masses and mixings alone and is the same at
every energy above the masses of all particles, to first order in the Standard Model and whatever the strengths of the
forces are, follows two ratios, as long as no quark is massless.** The two are the ratios of the three values of the
product table `Aᴴ * B`, and they are the same at every energy themselves (`product_ratios_are_steady`). That `f` follows
them means: along every path of such worlds on which the two ratios stay the same, `f` stays the same too. So a rule
that speaks only about such numbers fixes at most two combinations of the ten numbers of the quarks, and no single mass
or mixing angle. A number that is defined on a part of these worlds only can, beside the two ratios, choose between
separate regions, for example by the sign of the difference between matter and antimatter; for numbers that are defined
on all these worlds see `steady_numbers_are_made_of_two_ratios`. Harrison, Krishnan and Scott wrote in 2010 that their
two constants, which are made of the same two ratios, "appear to be the only" ones. Not covered are numbers that also
contain the strengths of the forces, and relations that stay true although no number in them is steady, such as a
massless quark. -/
theorem steady_numbers_follow_two_ratios {W : Set (QuarkTables 3)} {f : QuarkTables 3 → ℝ}
    (hf : SteadyNumber StandardModelRuns W f) {A B A' B' : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    (hA : ∀ t i j, HasDerivAt (fun u => A u i j) (A' t i j) t)
    (hB : ∀ t i j, HasDerivAt (fun u => B u i j) (B' t i j) t) (h : ∀ t, tablePoint (A t) (B t) ∈ W)
    (dA : ∀ t, (A t).det ≠ 0) (dB : ∀ t, (B t).det ≠ 0)
    (h2 : ∀ t, powerRatio 2 ((A t)ᴴ * B t) = powerRatio 2 ((A 0)ᴴ * B 0))
    (h3 : ∀ t, powerRatio 3 ((A t)ᴴ * B t) = powerRatio 3 ((A 0)ᴴ * B 0)) (t : ℝ) :
    f (tablePoint (A t) (B t)) = f (tablePoint (A 0) (B 0)) := by
  have hd : ∀ t, HasDerivAt (fun u => f (tablePoint (A u) (B u))) 0 t := fun t =>
    rests_on_the_path hf (hA t) (hB t) (h t) dA dB (fun u => (h2 t).trans (h2 u).symm)
      fun u => (h3 t).trans (h3 u).symm
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0

section one_table
variable {W : Set (QuarkTables 3)} {f : QuarkTables 3 → ℝ} (hf : SteadyNumber StandardModelRuns W f)
  (hW : ∀ A B : Matrix (Fin 3) (Fin 3) ℂ, A.det ≠ 0 → B.det ≠ 0 → tablePoint A B ∈ W)
include hf hW

/-- a diagonal first table can be moved into the second one -/
private theorem slide {s : Fin 3 → ℝ} (hs : ∀ i, 0 < s i) {B : Matrix (Fin 3) (Fin 3) ℂ} (hB : B.det ≠ 0) :
    f (tablePoint (diagonal fun i => (s i : ℂ)) B) = f (tablePoint 1 (diagonal (fun i => (s i : ℂ)) * B)) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin 3 → ℝ → ℝ, ∀ i t, σ i t = s i + (1 - s i) * Real.sin t ^ 2 := ⟨_, fun _ _ => rfl⟩
  have pos : ∀ i t, 0 < σ i t := fun i t => by
    rw [hσ]
    nlinarith [hs i, Real.sin_sq_le_one t, sq_nonneg (Real.sin t), mul_nonneg (hs i).le (sq_nonneg (Real.sin t)),
      Real.sin_sq_add_cos_sq t, mul_nonneg (hs i).le (sq_nonneg (Real.cos t)),
      (show 0 < s i * Real.cos t ^ 2 + Real.sin t ^ 2 from by
        rcases eq_or_ne (Real.sin t) 0 with h0 | h0
        · have h1 := Real.sin_sq_add_cos_sq t
          rw [h0, zero_pow two_ne_zero, zero_add] at h1
          rw [h1, h0, zero_pow two_ne_zero, add_zero, mul_one]
          exact hs i
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (hs i).le (sq_nonneg _)) (pow_pos (abs_pos.2 h0) 2 |>.trans_eq
            (sq_abs _)))]
  obtain ⟨σ', hσ'⟩ : ∃ σ' : Fin 3 → ℝ → ℝ, ∀ i t, HasDerivAt (σ i) (σ' i t) t := by
    refine ⟨fun i t => (1 - s i) * (2 * Real.sin t * Real.cos t), fun i t => ?_⟩
    have h1 := (((Real.hasDerivAt_sin t).fun_pow 2).const_mul (1 - s i)).const_add (s i)
    rw [show σ i = fun t => s i + (1 - s i) * Real.sin t ^ 2 from funext (hσ i)]
    exact h1.congr_deriv (by norm_num)
  have ne : ∀ i t, (σ i t : ℂ) ≠ 0 := fun i t => Complex.ofReal_ne_zero.2 (pos i t).ne'
  have hA : ∀ t i j, HasDerivAt (fun u => diagonal (fun i => (σ i u : ℂ)) i j)
      ((diagonal (fun i => ((σ' i t / σ i t : ℝ) : ℂ)) * diagonal (fun i => (σ i t : ℂ))) i j) t := by
    intro t i j
    rw [diagonal_mul_diagonal]
    rcases eq_or_ne i j with rfl | hij
    · simp only [diagonal_apply_eq]
      refine (hσ' i t).ofReal_comp.congr_deriv ?_
      have := ne i t
      push_cast
      field_simp
    · simp only [diagonal_apply_ne _ hij]
      exact hasDerivAt_const _ _
  have hB' : ∀ t i j, HasDerivAt (fun u => (diagonal (fun i => ((s i / σ i u : ℝ) : ℂ)) * B) i j)
      ((-((diagonal (fun i => ((σ' i t / σ i t : ℝ) : ℂ)))ᴴ * (diagonal (fun i => ((s i / σ i t : ℝ) : ℂ)) * B))) i j)
        t := by
    intro t i j
    simp only [diagonal_conjTranspose, Matrix.neg_apply, diagonal_mul, Pi.star_apply, Complex.star_def,
      Complex.conj_ofReal]
    have h1 := ((((hasDerivAt_const t (s i)).fun_div (hσ' i t) (pos i t).ne')).ofReal_comp).mul_const (B i j)
    refine h1.congr_deriv ?_
    have := ne i t
    push_cast
    field_simp
    ring
  have hd : ∀ t, HasDerivAt (fun u => f (tablePoint (diagonal fun i => (σ i u : ℂ))
      (diagonal (fun i => ((s i / σ i u : ℝ) : ℂ)) * B))) 0 t := by
    intro t
    have hin := hW (diagonal fun i => (σ i t : ℂ)) (diagonal (fun i => ((s i / σ i t : ℝ) : ℂ)) * B)
      (by rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => ne i t)
      (by
        rw [det_mul, det_diagonal]
        exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ =>
          Complex.ofReal_ne_zero.2 (div_pos (hs i) (pos i t)).ne') hB)
    exact (number_changes hf (hA t) (hB' t) hin).congr_deriv (quiet_everywhere hf hin _)
  have h1 := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 0 (Real.pi / 2)
  have z0 : ∀ i, σ i 0 = s i := fun i => by rw [hσ, Real.sin_zero]; ring
  have z1 : ∀ i, σ i (Real.pi / 2) = 1 := fun i => by rw [hσ, Real.sin_pi_div_two]; ring
  simp only [z0, z1, div_self (hs _).ne', div_one, Complex.ofReal_one, diagonal_one, Matrix.one_mul] at h1
  exact h1

/-- only the product table counts -/
private theorem carry {A B : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    f (tablePoint A B) = f (tablePoint 1 (Aᴴ * B)) := by
  obtain ⟨U, V, s, hU, hV, hs, e⟩ := turned_diagonal hA
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  have hV' : Vᴴ * V = 1 := mul_eq_one_comm.1 hV
  have dU : U.det ≠ 0 := fun h0 => by
    have h1 := congrArg det hU
    rw [det_mul, h0, zero_mul, det_one] at h1
    exact zero_ne_one h1
  have h1 := hf.turned A B U V 1 (hW _ _ hA hB) hU hV (by rw [conjTranspose_one, Matrix.one_mul])
  rw [e, Matrix.mul_one, slide hf hW hs (by rw [det_mul]; exact mul_ne_zero dU hB)] at h1
  have e2 : diagonal (fun i => (s i : ℂ)) * (U * B) = Vᴴ * (Aᴴ * B) := by
    have h2 : diagonal (fun i => (s i : ℂ)) = Vᴴ * Aᴴ * Uᴴ := by
      have h3 := congrArg conjTranspose e
      rw [conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose] at h3
      rw [Matrix.mul_assoc, h3]
      congr 1
      funext i
      simp
    calc diagonal (fun i => (s i : ℂ)) * (U * B) = Vᴴ * Aᴴ * (Uᴴ * U) * B := by
          rw [h2]
          simp only [Matrix.mul_assoc]
      _ = Vᴴ * (Aᴴ * B) := by rw [hU', Matrix.mul_one, Matrix.mul_assoc]
  have dV : Vᴴ.det ≠ 0 := fun h0 => by
    have h1 := congrArg det hV'
    rw [det_mul, h0, zero_mul, det_one] at h1
    exact zero_ne_one h1
  have h3 := hf.turned 1 (Vᴴ * (Aᴴ * B)) V Vᴴ 1
    (hW _ _ (by rw [det_one]; exact one_ne_zero)
      (by
        rw [det_mul, det_mul, det_conjTranspose A]
        exact mul_ne_zero dV (mul_ne_zero (star_ne_zero.2 hA) hB)))
    hV (by rw [conjTranspose_conjTranspose, hV']) (by rw [conjTranspose_one, Matrix.one_mul])
  rw [Matrix.mul_one, hV, Matrix.mul_one, ← Matrix.mul_assoc V, hV, Matrix.one_mul] at h3
  rw [← h1, e2, h3]

end one_table

/-- **With three families a smooth number that is defined for all masses and mixings without a massless quark, is made
of them alone and is the same at every energy above the masses of all particles, to first order in the Standard Model
and whatever the strengths of the forces are, can be calculated from two ratios.** They are the ratios of the three
values of the product table `Aᴴ * B`: if they agree in two worlds without a massless quark, the number has the same
value in both. So a rule that speaks only about such numbers cannot tell two such worlds apart. -/
theorem steady_numbers_are_made_of_two_ratios {W : Set (QuarkTables 3)} {f : QuarkTables 3 → ℝ}
    (hf : SteadyNumber StandardModelRuns W f)
    (hW : ∀ A B : Matrix (Fin 3) (Fin 3) ℂ, A.det ≠ 0 → B.det ≠ 0 → tablePoint A B ∈ W)
    {A B A' B' : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.det ≠ 0) (hB : B.det ≠ 0) (hA' : A'.det ≠ 0) (hB' : B'.det ≠ 0)
    (h2 : powerRatio 2 (Aᴴ * B) = powerRatio 2 (A'ᴴ * B')) (h3 : powerRatio 3 (Aᴴ * B) = powerRatio 3 (A'ᴴ * B')) :
    f (tablePoint A B) = f (tablePoint A' B') := by
  have prod : ∀ {X Y : Matrix (Fin 3) (Fin 3) ℂ}, X.det ≠ 0 → Y.det ≠ 0 → (Xᴴ * Y).det ≠ 0 := fun hX hY => by
    rw [det_mul, det_conjTranspose]
    exact mul_ne_zero (star_ne_zero.2 hX) hY
  have one : (1 : Matrix (Fin 3) (Fin 3) ℂ).det ≠ 0 := by
    rw [det_one]
    exact one_ne_zero
  rw [carry hf hW hA hB, carry hf hW hA' hB']
  obtain ⟨U, V, c, hU, hV, hc, e⟩ := same_ratios (prod hA hB) (prod hA' hB') h2 h3
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  have hC := prod hA hB
  obtain ⟨C, hCdef⟩ : ∃ C, C = Aᴴ * B := ⟨_, rfl⟩
  rw [← hCdef] at e hC ⊢
  have dd : ∀ {X : Matrix (Fin 3) (Fin 3) ℂ}, X * Xᴴ = 1 → X.det ≠ 0 := fun {X} hX h0 => by
    have h1 := congrArg det hX
    rw [det_mul, h0, zero_mul, det_one] at h1
    exact zero_ne_one h1
  have dC' : (U * C * V).det ≠ 0 := by
    rw [det_mul, det_mul]
    exact mul_ne_zero (mul_ne_zero (dd hU) hC) (dd hV)
  have turn : f (tablePoint 1 (U * C * V)) = f (tablePoint 1 C) := by
    have h1 := hf.turned 1 C U Uᴴ V (hW _ _ one hC) hU (by rw [conjTranspose_conjTranspose, hU']) hV
    rw [Matrix.mul_one, hU] at h1
    exact h1
  -- the factor
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → ℝ, ∀ t, σ t = Real.cos t ^ 2 + c * Real.sin t ^ 2 := ⟨_, fun _ => rfl⟩
  have pos : ∀ t, 0 < σ t := fun t => by
    rw [hσ]
    rcases eq_or_ne (Real.sin t) 0 with h0 | h0
    · have h1 := Real.sin_sq_add_cos_sq t
      rw [h0, zero_pow two_ne_zero, zero_add] at h1
      rw [h1, h0, zero_pow two_ne_zero, mul_zero, add_zero]
      exact one_pos
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hc (by positivity))
  obtain ⟨σ', hσ'⟩ : ∃ σ' : ℝ → ℝ, ∀ t, HasDerivAt σ (σ' t) t := by
    refine ⟨fun t => 2 * Real.cos t * -Real.sin t + c * (2 * Real.sin t * Real.cos t), fun t => ?_⟩
    have h1 := ((Real.hasDerivAt_cos t).fun_pow 2).fun_add (((Real.hasDerivAt_sin t).fun_pow 2).const_mul c)
    rw [show σ = fun t => Real.cos t ^ 2 + c * Real.sin t ^ 2 from funext hσ]
    exact h1.congr_deriv (by norm_num)
  have hd : ∀ t, HasDerivAt (fun u => f (tablePoint 1 (σ u • (U * C * V)))) 0 t := by
    intro t
    have hin := hW 1 (σ t • (U * C * V)) one (by
      rw [det_smul_of_tower]
      exact smul_ne_zero (pow_ne_zero _ (pos t).ne') dC')
    have h1 : ∀ i j, HasDerivAt (fun u => (σ u • (U * C * V)) i j)
        (((σ' t / σ t) • (σ t • (U * C * V))) i j) t := fun i j => by
      rw [smul_smul, div_mul_cancel₀ _ (pos t).ne']
      exact (hσ' t).smul_const ((U * C * V) i j)
    have h0 : ∀ i j, HasDerivAt (fun _ : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℂ) i j)
        ((0 : Matrix (Fin 3) (Fin 3) ℂ) i j) t := fun i j => hasDerivAt_const _ _
    refine (number_changes hf h0 h1 hin).congr_deriv ?_
    have e1 : tablePoint (0 : Matrix (Fin 3) (Fin 3) ℂ) ((σ' t / σ t) • (σ t • (U * C * V))) =
        (σ' t / σ t) • tablePoint 0 (σ t • (U * C * V)) := by rw [← point_smul, smul_zero]
    rw [e1, map_smul, (steady_parts hf hin).2.1, smul_zero]
  have h4 := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 0 (Real.pi / 2)
  have z0 : σ 0 = 1 := by rw [hσ, Real.sin_zero, Real.cos_zero]; ring
  have z1 : σ (Real.pi / 2) = c := by rw [hσ, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  simp only [z0, z1, one_smul] at h4
  rw [e, ← h4, turn]

end EveryWorldAndOtherTheories

/-! ### Electrons and neutrinos

If the neutrinos get their masses in the same way as the quarks, the same results hold for the electrons and neutrinos
by the same argument (by hand, not formalised): the parts of the equations that tell the families apart are the same,
and only the parts that treat all families alike have other coefficients. Here is the other case: the neutrinos have no
mass at all, or they are their own antiparticles, and their masses come from one further term in which the Higgs field
appears twice. The equations of first order for this case are known from the literature and are put in here. In the
frame in which the table of the charged particles is diagonal they read `dm/dt = (r m² + a) m` for the masses `m` of the
electron, the muon and the tau, in units of the strength of the Higgs field, and
`dK i j/dt = (s (m i² + m j²) + c) K i j` for the table `K` of the neutrinos, where `t` is the logarithm of the energy,
divided by `16 π²`. In the Standard Model `r = 3/2` and `s = -3/2`, and with supersymmetry `r = 3` and `s = 1` (for `r`
see Luo and Xiao 2002 and Martin's primer, for `s` Antusch, Kersten, Lindner and Ratz 2003). The numbers `a` and `c`
collect everything that treats the families alike, such as the forces, and may change with the energy.

These equations hold in a range of energies: above the masses of the particles of the theory, in the Standard Model
above about the mass of the top quark, and, if the further term comes from heavy partners of the neutrinos, below the
masses of these partners. "Every energy" means every energy in this range.
-/

section LeptonsAndEnergy

/-- At `t` the masses `m i` of the electron and its relatives and the table `K` of the neutrinos change with the energy
by the equations of first order for neutrinos that are their own antiparticles. Row and column `i` of `K` belong to the
charged particle `i`. The numbers `r` and `s` depend on the theory, and `a` and `c` collect everything that treats the
families alike, such as the forces. -/
structure LeptonsRun {N : ℕ} (r s a c : ℝ) (m : Fin N → ℝ → ℝ) (K : Fin N → Fin N → ℝ → ℂ) (t : ℝ) : Prop where
  charged : ∀ i, HasDerivAt (m i) ((r * m i t ^ 2 + a) * m i t) t
  neutral : ∀ i j, HasDerivAt (K i j) ((s * (m i t ^ 2 + m j t ^ 2) + c) • K i j t) t

/-- a curve that only grows by the rate `l` gets a factor that depends on `l` alone -/
private theorem grows_between {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {l : ℝ → ℝ} (hl : ContinuousOn l (Set.Icc t₀ t₁)) {F : ℝ → E}
    (hF : ∀ u ∈ Set.Icc t₀ t₁, HasDerivAt F (l u • F u) u) : F t₁ = Real.exp (∫ u in t₀..t₁, l u) • F t₀ := by
  have hc : Continuous (Set.IccExtend ht ((Set.Icc t₀ t₁).domRestrict l)) := hl.domRestrict.Icc_extend'
  obtain ⟨H, hH⟩ : ∃ H, H = Set.IccExtend ht ((Set.Icc t₀ t₁).domRestrict l) := ⟨_, rfl⟩
  rw [← hH] at hc
  have hH' : ∀ u ∈ Set.Icc t₀ t₁, H u = l u := fun u hu => by
    rw [hH]
    exact Set.IccExtend_of_mem ht _ hu
  have hI : ∀ u, HasDerivAt (fun u => ∫ x in t₀..u, H x) (H u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _)
      hc.continuousAt
  have hd : ∀ u ∈ Set.Icc t₀ t₁,
      HasDerivWithinAt (fun u => Real.exp (-∫ x in t₀..u, H x) • F u) 0 (Set.Icc t₀ t₁) u := fun u hu => by
    refine (((hI u).fun_neg.exp.fun_smul (hF u hu)).congr_deriv ?_).hasDerivWithinAt
    rw [← hH' u hu]
    module
  have h2 := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_hasDerivWithin_le hd (C := 0) (fun u _ => by simp)
    (Set.left_mem_Icc.2 ht) (Set.right_mem_Icc.2 ht)
  rw [zero_mul] at h2
  have h3 := sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_smul] at h3
  have h4 : ∫ u in t₀..t₁, H u = ∫ u in t₀..t₁, l u := intervalIntegral.integral_congr fun u hu => by
    rw [Set.uIcc_of_le ht] at hu
    exact hH' u hu
  rw [← h3, smul_smul, h4, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

variable {N : ℕ} {r s t₀ t₁ : ℝ} {a c : ℝ → ℝ} {m : Fin N → ℝ → ℝ} {K : Fin N → Fin N → ℝ → ℂ}

private theorem masses_continuous (h : ∀ t ∈ Set.Icc t₀ t₁, ∀ i, HasDerivAt (m i) ((r * m i t ^ 2 + a t) * m i t) t)
    (i : Fin N) : ContinuousOn (m i) (Set.Icc t₀ t₁) := fun t ht => (h t ht i).continuousAt.continuousWithinAt

private theorem stays_positive (ha : ContinuousOn a (Set.Icc t₀ t₁))
    (h : ∀ t ∈ Set.Icc t₀ t₁, ∀ i, HasDerivAt (m i) ((r * m i t ^ 2 + a t) * m i t) t) (pos : ∀ i, 0 < m i t₀) {t : ℝ}
    (ht : t ∈ Set.Icc t₀ t₁) (i : Fin N) : 0 < m i t := by
  have sub : Set.Icc t₀ t ⊆ Set.Icc t₀ t₁ := Set.Icc_subset_Icc_right ht.2
  have h1 := grows_between (F := m i) (l := fun u => r * m i u ^ 2 + a u) ht.1
    (((continuousOn_const.mul ((masses_continuous h i).pow 2)).add ha).mono sub) fun u hu => h u (sub hu) i
  rw [h1, smul_eq_mul]
  exact mul_pos (Real.exp_pos _) (pos i)

/-- **If the neutrinos have no mass or are their own antiparticles, the differences between the numbers `1 / m²` of the
electron, the muon and the tau all change by the same positive factor when the energy changes, to first order in the
Standard Model and with supersymmetry.** So the ratio of two such differences stays the same. The equation has to hold
at all energies between the two, and the number `a` may change with the energy in any continuous way. -/
theorem lepton_gaps_keep_their_ratio (ht : t₀ ≤ t₁) (ha : ContinuousOn a (Set.Icc t₀ t₁))
    (h : ∀ t ∈ Set.Icc t₀ t₁, ∀ i, HasDerivAt (m i) ((r * m i t ^ 2 + a t) * m i t) t) (pos : ∀ i, 0 < m i t₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ i j, 1 / m i t₁ ^ 2 - 1 / m j t₁ ^ 2 = η * (1 / m i t₀ ^ 2 - 1 / m j t₀ ^ 2) := by
  refine ⟨_, Real.exp_pos _, fun i j => grows_between (l := fun t => -2 * a t)
    (F := fun t => 1 / m i t ^ 2 - 1 / m j t ^ 2) ht (continuousOn_const.mul ha) fun t hu => ?_⟩
  have d : ∀ i, HasDerivAt (fun t => 1 / m i t ^ 2) (-2 * r - 2 * a t * (1 / m i t ^ 2)) t := fun i => by
    have p := (stays_positive ha h pos hu i).ne'
    refine ((hasDerivAt_const t (1 : ℝ)).fun_div ((h t hu i).fun_pow 2) (pow_ne_zero 2 p)).congr_deriv ?_
    field_simp
    ring
  exact ((d i).sub (d j)).congr_deriv (by rw [smul_eq_mul]; ring)

/-- **If the neutrinos are their own antiparticles, a change of the energy multiplies the rows and the columns of their
table only by positive factors, to first order in the Standard Model and with supersymmetry.** The same factor belongs
to row `i` and to column `i`. So a zero in the table stays a zero, the phase of every entry stays the same, and so do
the numbers `K i j * K k l / (K i l * K k j)`. Numbers of this kind are in print since 2002 (Chang and Kuo). -/
theorem neutrino_table_only_stretches (ht : t₀ ≤ t₁) (hc : ContinuousOn c (Set.Icc t₀ t₁))
    (h : ∀ t ∈ Set.Icc t₀ t₁, LeptonsRun r s (a t) (c t) m K t) :
    ∃ κ : Fin N → ℝ, (∀ i, 0 < κ i) ∧ ∀ i j, K i j t₁ = (κ i * κ j) • K i j t₀ := by
  have cont : ∀ i, ContinuousOn (fun t => s * m i t ^ 2 + c t / 2) (Set.Icc t₀ t₁) := fun i =>
    (continuousOn_const.mul ((masses_continuous (fun t hu => (h t hu).charged) i).pow 2)).add (hc.div_const 2)
  refine ⟨fun i => Real.exp (∫ t in t₀..t₁, (s * m i t ^ 2 + c t / 2)), fun i => Real.exp_pos _, fun i j => ?_⟩
  rw [← Real.exp_add, ← intervalIntegral.integral_add ((cont i).intervalIntegrable_of_Icc ht)
    ((cont j).intervalIntegrable_of_Icc ht)]
  exact grows_between (l := fun t => s * m i t ^ 2 + c t / 2 + (s * m j t ^ 2 + c t / 2)) ht
    ((cont i).add (cont j)) fun t hu => ((h t hu).neutral i j).congr_deriv (by
      congr 1
      ring)

/-- **If the neutrinos are their own antiparticles and one of them has no mass at one energy, one of them has no mass at
any other energy, to first order in the Standard Model and with supersymmetry.** The determinant of the table of the
neutrinos is zero exactly if one of them has no mass. -/
theorem massless_neutrino_stays_massless (ht : t₀ ≤ t₁) (hc : ContinuousOn c (Set.Icc t₀ t₁))
    (h : ∀ t ∈ Set.Icc t₀ t₁, LeptonsRun r s (a t) (c t) m K t) :
    (Matrix.of fun i j => K i j t₁).det = 0 ↔ (Matrix.of fun i j => K i j t₀).det = 0 := by
  obtain ⟨κ, hκ, e⟩ := neutrino_table_only_stretches ht hc h
  have h1 : (Matrix.of fun i j => K i j t₁) = Matrix.diagonal (fun i => (κ i : ℂ)) * (Matrix.of fun i j => K i j t₀) *
      Matrix.diagonal (fun i => (κ i : ℂ)) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply, e, Complex.real_smul]
    push_cast
    ring
  have h2 : ∏ i, (κ i : ℂ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Complex.ofReal_ne_zero.2 (hκ i).ne'
  rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_eq_zero, mul_eq_zero]
  exact ⟨fun h3 => (h3.resolve_right h2).resolve_left h2, fun h3 => Or.inl (Or.inr h3)⟩

/-- **If the neutrinos are their own antiparticles, the numbers `m i * m j * K i j` all get the same positive factor
when the energy changes, to first order in the Standard Model.** Here `s = -r`. So the ratios of these numbers stay the
same. Counting (not formalised): the electrons and neutrinos have twelve numbers, three masses of each kind, three
angles and three phases. Nine combinations stay the same: five ratios of sizes and three phases of this table, and the
ratio of `lepton_gap_ratio_is_steady`. -/
theorem weighted_neutrino_table_only_scales (ht : t₀ ≤ t₁) (ha : ContinuousOn a (Set.Icc t₀ t₁))
    (hc : ContinuousOn c (Set.Icc t₀ t₁)) (h : ∀ t ∈ Set.Icc t₀ t₁, LeptonsRun r (-r) (a t) (c t) m K t) :
    ∃ η : ℝ, 0 < η ∧ ∀ i j, (m i t₁ * m j t₁) • K i j t₁ = η • (m i t₀ * m j t₀) • K i j t₀ := by
  refine ⟨_, Real.exp_pos _, fun i j => grows_between (l := fun t => 2 * a t + c t)
    (F := fun t => (m i t * m j t) • K i j t) ht ((continuousOn_const.mul ha).add hc) fun t hu => ?_⟩
  refine ((((h t hu).charged i).fun_mul ((h t hu).charged j)).fun_smul ((h t hu).neutral i j)).congr_deriv ?_
  module

/-- **If the neutrinos are their own antiparticles, the numbers `|K i j|³ / (m i * m j)` all get the same positive
factor when the energy changes, to first order with supersymmetry.** Here `r = 3` and `s = 1`. So the ratios of these
numbers stay the same. -/
theorem supersymmetric_neutrinos_keep_ratios (ht : t₀ ≤ t₁) (ha : ContinuousOn a (Set.Icc t₀ t₁))
    (hc : ContinuousOn c (Set.Icc t₀ t₁)) (h : ∀ t ∈ Set.Icc t₀ t₁, LeptonsRun 3 1 (a t) (c t) m K t) :
    ∃ η : ℝ, 0 < η ∧ ∀ i j, ‖K i j t₁‖ ^ 3 / (m i t₁ * m j t₁) = η * (‖K i j t₀‖ ^ 3 / (m i t₀ * m j t₀)) := by
  have cm := fun i => (masses_continuous (fun t hu => (h t hu).charged) i).pow 2
  have e1 : ∀ i, m i t₁ = Real.exp (∫ t in t₀..t₁, (3 * m i t ^ 2 + a t)) * m i t₀ := fun i =>
    grows_between ht ((continuousOn_const.mul (cm i)).add ha) fun t hu => (h t hu).charged i
  have e2 : ∀ i j, K i j t₁ = Real.exp (∫ t in t₀..t₁, (1 * (m i t ^ 2 + m j t ^ 2) + c t)) • K i j t₀ := fun i j =>
    grows_between ht ((continuousOn_const.mul ((cm i).add (cm j))).add hc) fun t hu => (h t hu).neutral i j
  have I1 : ∀ i, IntervalIntegrable (fun t => 3 * m i t ^ 2 + a t) MeasureTheory.volume t₀ t₁ := fun i =>
    ((continuousOn_const.mul (cm i)).add ha).intervalIntegrable_of_Icc ht
  have I2 : IntervalIntegrable (fun t => 3 * c t - 2 * a t) MeasureTheory.volume t₀ t₁ :=
    ((continuousOn_const.mul hc).sub (continuousOn_const.mul ha)).intervalIntegrable_of_Icc ht
  refine ⟨Real.exp (∫ t in t₀..t₁, (3 * c t - 2 * a t)), Real.exp_pos _, fun i j => ?_⟩
  have e3 : 3 * (∫ t in t₀..t₁, (1 * (m i t ^ 2 + m j t ^ 2) + c t)) = (∫ t in t₀..t₁, (3 * c t - 2 * a t)) +
      ((∫ t in t₀..t₁, (3 * m i t ^ 2 + a t)) + ∫ t in t₀..t₁, (3 * m j t ^ 2 + a t)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (I1 i) (I1 j),
      ← intervalIntegral.integral_add I2 ((I1 i).add (I1 j))]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have e4 : m i t₁ * m j t₁ = Real.exp ((∫ t in t₀..t₁, (3 * m i t ^ 2 + a t)) +
      ∫ t in t₀..t₁, (3 * m j t ^ 2 + a t)) * (m i t₀ * m j t₀) := by
    rw [e1 i, e1 j, Real.exp_add]
    ring
  rw [e2, e4, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, e3,
    Real.exp_add, mul_assoc, mul_div_assoc, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Koide's number of three masses: their sum, divided by the square of the sum of their square roots. Koide's relation
says that it is `2/3` for the electron, the muon and the tau at rest. -/
noncomputable def koideNumber (m : Fin 3 → ℝ) : ℝ := (m 0 + m 1 + m 2) / (√(m 0) + √(m 1) + √(m 2)) ^ 2

private theorem koide_grows_at {m : Fin 3 → ℝ → ℝ} (hr : 0 < r) (ha : ContinuousOn a (Set.Icc t₀ t₁))
    (h : ∀ t ∈ Set.Icc t₀ t₁, ∀ i, HasDerivAt (m i) ((r * m i t ^ 2 + a t) * m i t) t) (pos : ∀ i, 0 < m i t₀)
    {i j : Fin 3} (hij : m i t₀ ≠ m j t₀) {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t => koideNumber fun i => m i t) d t := by
  have pos' : ∀ t ∈ Set.Icc t₀ t₁, ∀ i, 0 < m i t := fun t ht => stays_positive ha h pos ht
  have hij' : m i t ≠ m j t := fun h0 => by
    have sub : Set.Icc t₀ t ⊆ Set.Icc t₀ t₁ := Set.Icc_subset_Icc_right ht.2
    obtain ⟨η, hη, e⟩ := lepton_gaps_keep_their_ratio ht.1 (ha.mono sub) (fun u hu => h u (sub hu)) pos
    have h1 := e i j
    rw [h0, sub_self, zero_eq_mul, one_div, one_div] at h1
    have h2 := inv_injective (sub_eq_zero.1 (h1.resolve_left hη.ne'))
    exact hij ((pow_left_inj₀ (pos i).le (pos j).le two_ne_zero).1 h2)
  have u : ∀ k, 0 < √(m k t) := fun k => Real.sqrt_pos.2 (pos' t ht k)
  have q : ∀ k, m k t = √(m k t) ^ 2 := fun k => (Real.sq_sqrt (pos' t ht k).le).symm
  have d : ∀ k, HasDerivAt (fun t => √(m k t)) ((r * √(m k t) ^ 4 + a t) * √(m k t) / 2) t := fun k => by
    refine ((h t ht k).sqrt (pos' t ht k).ne').congr_deriv ?_
    have := (u k).ne'
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero this) two_ne_zero]
    have h1 := q k
    generalize √(m k t) = x at *
    rw [h1]
    ring
  have hR : 0 < √(m 0 t) + √(m 1 t) + √(m 2 t) := add_pos (add_pos (u 0) (u 1)) (u 2)
  have hd := (((h t ht 0).fun_add (h t ht 1)).fun_add (h t ht 2)).fun_div
    ((((d 0).fun_add (d 1)).fun_add (d 2)).fun_pow 2) (pow_pos hR 2).ne'
  refine ⟨_, ?_, hd⟩
  have ne : √(m i t) ≠ √(m j t) := fun h0 => hij' (by rw [q i, q j, h0])
  have part : ∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ x * y * ((x - y) ^ 2 * (x + y) * (x ^ 2 + y ^ 2)) := fun x y hx hy =>
    mul_nonneg (mul_pos hx hy).le (mul_nonneg (mul_nonneg (sq_nonneg _) (add_pos hx hy).le)
      (add_nonneg (sq_nonneg x) (sq_nonneg y)))
  have part' : ∀ x y : ℝ, 0 < x → 0 < y → x ≠ y → 0 < x * y * ((x - y) ^ 2 * (x + y) * (x ^ 2 + y ^ 2)) :=
    fun x y hx hy h0 => mul_pos (mul_pos hx hy) (mul_pos (mul_pos (by
      have := sub_ne_zero.2 h0
      positivity) (add_pos hx hy)) (add_pos (pow_pos hx 2) (pow_pos hy 2)))
  have total : 0 < √(m 0 t) * √(m 1 t) * ((√(m 0 t) - √(m 1 t)) ^ 2 * (√(m 0 t) + √(m 1 t)) *
        (√(m 0 t) ^ 2 + √(m 1 t) ^ 2)) +
      √(m 0 t) * √(m 2 t) * ((√(m 0 t) - √(m 2 t)) ^ 2 * (√(m 0 t) + √(m 2 t)) * (√(m 0 t) ^ 2 + √(m 2 t) ^ 2)) +
      √(m 1 t) * √(m 2 t) * ((√(m 1 t) - √(m 2 t)) ^ 2 * (√(m 1 t) + √(m 2 t)) * (√(m 1 t) ^ 2 + √(m 2 t) ^ 2)) := by
    have p01 := part _ _ (u 0) (u 1)
    have p02 := part _ _ (u 0) (u 2)
    have p12 := part _ _ (u 1) (u 2)
    by_cases h01 : √(m 0 t) = √(m 1 t)
    · by_cases h02 : √(m 0 t) = √(m 2 t)
      · exfalso
        have all : ∀ k, √(m k t) = √(m 0 t) := by
          intro k
          fin_cases k
          · rfl
          · exact h01.symm
          · exact h02.symm
        exact ne ((all i).trans (all j).symm)
      · have := part' _ _ (u 0) (u 2) h02
        linarith
    · have := part' _ _ (u 0) (u 1) h01
      linarith
  have q0 := q 0
  have q1 := q 1
  have q2 := q 2
  generalize √(m 0 t) = x at *
  generalize √(m 1 t) = y at *
  generalize √(m 2 t) = z at *
  rw [q0, q1, q2]
  have e1 : ((((r * (x ^ 2) ^ 2 + a t) * x ^ 2 + (r * (y ^ 2) ^ 2 + a t) * y ^ 2 + (r * (z ^ 2) ^ 2 + a t) * z ^ 2) *
      (x + y + z) ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2) * (2 * (x + y + z) ^ (2 - 1) *
        ((r * x ^ 4 + a t) * x / 2 + (r * y ^ 4 + a t) * y / 2 + (r * z ^ 4 + a t) * z / 2))) / ((x + y + z) ^ 2) ^ 2) =
      r * (x * y * ((x - y) ^ 2 * (x + y) * (x ^ 2 + y ^ 2)) + x * z * ((x - z) ^ 2 * (x + z) * (x ^ 2 + z ^ 2)) +
        y * z * ((y - z) ^ 2 * (y + z) * (y ^ 2 + z ^ 2))) / (x + y + z) ^ 3 := by
    have := hR.ne'
    field_simp
    ring
  rw [Nat.cast_ofNat, e1]
  exact div_pos (mul_pos hr total) (pow_pos hR 3)

/-- **If the neutrinos have no mass or are their own antiparticles, Koide's number of the electron, the muon and the tau
grows with the energy, to first order in the Standard Model and with supersymmetry.** The demands are that the three
masses are positive and not all equal, and that `r` is positive; it is `3/2` in the Standard Model and `3` with
supersymmetry. So Koide's relation can be exact at one energy at most in this range. It is meant for the particles at
rest, each at its own energy, and this is not touched here. -/
theorem koide_number_grows {m : Fin 3 → ℝ → ℝ} (hr : 0 < r) (ha : ContinuousOn a (Set.Icc t₀ t₁))
    (h : ∀ t ∈ Set.Icc t₀ t₁, ∀ i, HasDerivAt (m i) ((r * m i t ^ 2 + a t) * m i t) t) (pos : ∀ i, 0 < m i t₀)
    {i j : Fin 3} (hij : m i t₀ ≠ m j t₀) :
    StrictMonoOn (fun t => koideNumber fun i => m i t) (Set.Icc t₀ t₁) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc t₀ t₁) (fun t ht => ?_) fun t ht => ?_
  · obtain ⟨d, -, hd⟩ := koide_grows_at hr ha h pos hij ht
    exact hd.continuousAt.continuousWithinAt
  · obtain ⟨d, hd0, hd⟩ := koide_grows_at hr ha h pos hij (interior_subset ht)
    rw [hd.deriv]
    exact hd0

/-- The number `f`, made of three masses alone, is the same at every energy on the set `W` of triples of masses. The set
is open, and `f` has a derivative there. Wherever the masses change by the equation of first order for the electron, the
muon and the tau, with any number `a`, so whatever the strengths of the forces are, `f` has the derivative zero. -/
structure SteadyMassNumber (r : ℝ) (W : Set (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → ℝ) : Prop where
  worlds_open : IsOpen W
  smooth : DifferentiableOn ℝ f W
  steady : ∀ (m : ℝ → Fin 3 → ℝ) (a t : ℝ), m t ∈ W →
    (∀ i, HasDerivAt (fun u => m u i) ((r * m t i ^ 2 + a) * m t i) t) → HasDerivAt (fun u => f (m u)) 0 t

/-- **If the neutrinos have no mass or are their own antiparticles, every smooth number that is made of the masses of
the electron, the muon and the tau alone and is the same at every energy, to first order in the Standard Model and with
supersymmetry and whatever the strengths of the forces are, follows one single ratio.** It is the ratio of the two
differences between neighbours of the three numbers `1 / m²`. The demands are that the masses are positive and not all
equal. Along every path on which this ratio stays the same, `f` stays the same too. So a rule that speaks only about
such numbers fixes at most one combination of the three masses. -/
theorem lepton_mass_numbers_follow_one_ratio {r : ℝ} (hr : r ≠ 0) {W : Set (Fin 3 → ℝ)} {f : (Fin 3 → ℝ) → ℝ}
    (hf : SteadyMassNumber r W f) {m m' : ℝ → Fin 3 → ℝ} (hm : ∀ t i, HasDerivAt (fun u => m u i) (m' t i) t)
    (h : ∀ t, m t ∈ W) (pos : ∀ t i, 0 < m t i) (dif : ∀ t, ¬(m t 0 = m t 1 ∧ m t 1 = m t 2))
    (same : ∀ t, (1 / m t 0 ^ 2 - 1 / m t 1 ^ 2) * (1 / m 0 1 ^ 2 - 1 / m 0 2 ^ 2) =
      (1 / m t 1 ^ 2 - 1 / m t 2 ^ 2) * (1 / m 0 0 ^ 2 - 1 / m 0 1 ^ 2)) (t : ℝ) : f (m t) = f (m 0) := by
  have hd : ∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x := fun x hx =>
    ((hf.smooth x hx).differentiableAt (hf.worlds_open.mem_nhds hx)).hasFDerivAt
  -- along the two moves the number rests
  have move : ∀ x ∈ W, ∀ a : ℝ, fderiv ℝ f x (fun i => (r * x i ^ 2 + a) * x i) = 0 := by
    intro x hx a
    have line : ∀ i, HasDerivAt (fun u : ℝ => (x + u • fun i => (r * x i ^ 2 + a) * x i) i)
        ((r * x i ^ 2 + a) * x i) 0 := fun i => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((r * x i ^ 2 + a) * x i)).const_add (x i)
    have e : x + (0 : ℝ) • (fun i => (r * x i ^ 2 + a) * x i) = x := by rw [zero_smul, add_zero]
    have h1 := hf.steady (fun u => x + u • fun i => (r * x i ^ 2 + a) * x i) a 0 (by rw [e]; exact hx)
      (by rw [e]; exact line)
    have h2 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • fun i => (r * x i ^ 2 + a) * x i) := by
      rw [e]
      exact hd x hx
    exact (HasFDerivAt.comp_hasDerivAt (0 : ℝ) h2 (hasDerivAt_pi.2 line)).unique h1
  have scale : ∀ x ∈ W, fderiv ℝ f x x = 0 := fun x hx => by
    have h1 := congrArg₂ (· - ·) (move x hx 1) (move x hx 0)
    simp only [← map_sub, sub_self] at h1
    refine Eq.trans (congrArg _ ?_) h1
    funext i
    simp only [Pi.sub_apply]
    ring
  have cube : ∀ x ∈ W, fderiv ℝ f x (fun i => x i ^ 3) = 0 := fun x hx => by
    have h1 := move x hx 0
    have e : (fun i => (r * x i ^ 2 + 0) * x i) = r • fun i => x i ^ 3 := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, map_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left hr
  have rest : ∀ t, HasDerivAt (fun u => f (m u)) 0 t := by
    intro t
    have h1 := HasFDerivAt.comp_hasDerivAt t (hd _ (h t)) (hasDerivAt_pi.2 (hm t))
    have dx : ∀ i, HasDerivAt (fun u => 1 / m u i ^ 2) (-2 * m' t i / m t i ^ 3) t := fun i => by
      have p := (pos t i).ne'
      refine ((hasDerivAt_const t (1 : ℝ)).fun_div ((hm t i).fun_pow 2) (pow_ne_zero 2 p)).congr_deriv ?_
      field_simp
      ring
    obtain ⟨p, hp⟩ : ∃ p, p = 1 / m 0 1 ^ 2 - 1 / m 0 2 ^ 2 := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = 1 / m 0 0 ^ 2 - 1 / m 0 1 ^ 2 := ⟨_, rfl⟩
    rw [← hp, ← hq] at same
    have h2 : (-2 * m' t 0 / m t 0 ^ 3 - -2 * m' t 1 / m t 1 ^ 3) * p =
        (-2 * m' t 1 / m t 1 ^ 3 - -2 * m' t 2 / m t 2 ^ 3) * q :=
      (((dx 0).fun_sub (dx 1)).mul_const p).unique
        ((((dx 1).fun_sub (dx 2)).mul_const q).congr_of_eventuallyEq (Filter.Eventually.of_forall same))
    have inj : ∀ s i j, 1 / m s i ^ 2 - 1 / m s j ^ 2 = 0 → m s i = m s j := fun s i j h0 => by
      rw [one_div, one_div] at h0
      exact (pow_left_inj₀ (pos s i).le (pos s j).le two_ne_zero).1 (inv_injective (sub_eq_zero.1 h0))
    have pq : p ≠ 0 ∨ q ≠ 0 := by
      by_contra h0
      push Not at h0
      exact dif 0 ⟨inj 0 0 1 (hq ▸ h0.2), inj 0 1 2 (hp ▸ h0.1)⟩
    have split : ∀ x y : ℝ, x * p = y * q → ∃ l, x = l * q ∧ y = l * p := fun x y h0 => by
      by_cases hq0 : q = 0
      · have hp0 := pq.resolve_right (not_not.2 hq0)
        rw [hq0, mul_zero] at h0
        exact ⟨y / p, by rw [hq0, mul_zero]; exact (mul_eq_zero.1 h0).resolve_right hp0, by field_simp⟩
      · exact ⟨x / q, by field_simp, by field_simp; linarith⟩
    obtain ⟨l, l1, l2⟩ := split _ _ (same t)
    obtain ⟨k, k1, k2⟩ := split _ _ h2
    have hl : l ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at l1 l2
      exact dif t ⟨inj t 0 1 l1, inj t 1 2 l2⟩
    obtain ⟨β, hβ⟩ : ∃ β, k = β * l := ⟨k / l, by field_simp⟩
    obtain ⟨α, hα⟩ : ∃ α, -2 * m' t 2 / m t 2 ^ 3 = α + β * (1 / m t 2 ^ 2) := ⟨_, (sub_add_cancel _ _).symm⟩
    have all : ∀ i, -2 * m' t i / m t i ^ 3 = α + β * (1 / m t i ^ 2) := by
      have a1 : -2 * m' t 1 / m t 1 ^ 3 = α + β * (1 / m t 1 ^ 2) := by
        linear_combination k2 + hα - β * l2 + p * hβ
      have a0 : -2 * m' t 0 / m t 0 ^ 3 = α + β * (1 / m t 0 ^ 2) := by
        linear_combination k1 + a1 - β * l1 + q * hβ
      intro i
      fin_cases i
      · exact a0
      · exact a1
      · exact hα
    have e : m' t = (-α / 2) • (fun i => m t i ^ 3) + (-β / 2) • m t := by
      funext i
      have h3 := all i
      have p := (pos t i).ne'
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp at h3
      linear_combination -h3 / 2
    refine h1.congr_deriv ?_
    rw [e, map_add, map_smul, map_smul, cube _ (h t), scale _ (h t), smul_zero,
      smul_zero, add_zero]
  exact is_const_of_deriv_eq_zero (fun t => (rest t).differentiableAt) (fun t => (rest t).deriv) t 0

/-- **If the neutrinos have no mass or are their own antiparticles, the ratio of the two differences between neighbours
of the three numbers `1 / m²` of the electron, the muon and the tau is the same at every energy, to first order in the
Standard Model and with supersymmetry.** The worlds are those with positive masses in which the second and the third
differ. So numbers as in `SteadyMassNumber` exist. -/
theorem lepton_gap_ratio_is_steady (r : ℝ) : SteadyMassNumber r {m | (∀ i, 0 < m i) ∧ m 1 ≠ m 2}
    fun m => (1 / m 0 ^ 2 - 1 / m 1 ^ 2) / (1 / m 1 ^ 2 - 1 / m 2 ^ 2) := by
  have gap : ∀ m : Fin 3 → ℝ, (∀ i, 0 < m i) ∧ m 1 ≠ m 2 → 1 / m 1 ^ 2 - 1 / m 2 ^ 2 ≠ 0 := fun m hm h0 => by
    rw [one_div, one_div] at h0
    exact hm.2 ((pow_left_inj₀ (hm.1 1).le (hm.1 2).le two_ne_zero).1 (inv_injective (sub_eq_zero.1 h0)))
  refine ⟨?_, fun m hm => ?_, fun m a t hm h => ?_⟩
  · have h1 : IsOpen {m : Fin 3 → ℝ | ∀ i, 0 < m i} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    exact h1.inter (isOpen_ne_fun (continuous_apply 1) (continuous_apply 2))
  · have n : ∀ i, m i ^ 2 ≠ 0 := fun i => pow_ne_zero 2 (hm.1 i).ne'
    have n0 := n 0
    have n1 := n 1
    have n2 := n 2
    have g := gap m hm
    exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := assumption))
  · have d : ∀ i, HasDerivAt (fun u => 1 / m u i ^ 2) (-2 * r - 2 * a * (1 / m t i ^ 2)) t := fun i => by
      have p := (hm.1 i).ne'
      refine ((hasDerivAt_const t (1 : ℝ)).fun_div ((h i).fun_pow 2) (pow_ne_zero 2 p)).congr_deriv ?_
      field_simp
      ring
    refine (((d 0).fun_sub (d 1)).fun_div ((d 1).fun_sub (d 2)) (gap _ hm)).congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    ring

end LeptonsAndEnergy

end SMAnchor
