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
and mixings of the quarks, and of the electrons and neutrinos, can be the same at every high energy, and which equations
between them, also together with the strengths of the forces, can stay right there, and what such rules can fix. In a
world with roughly our numbers they fix no ratio of two masses. Further parts collect small facts about masses as the
zeros of a function and about the unit ball of all states. The last part says what the law of change leaves open.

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
* **Equations that stay right** (`standard_model_allows_at_most_two_equations`, `two_equations_are_possible`,
  `equations_follow_two_ratios`, `other_theories_allow_no_equation`, `lepton_masses_allow_at_most_one_equation`,
  `one_lepton_equation_is_possible`, `lepton_equations_follow_one_ratio`): an equation can stay right when the energy
  changes although no number in it stays the same. In the Standard Model, to first order, at most two independent smooth
  equations between the masses and mixings of three families of quarks alone are right at every energy as soon as they
  are right at one. Two are possible, and they speak about the two ratios only. With two Higgs fields, one for each kind
  of quark, or with supersymmetry there are no independent ones at all. This is so in worlds without a massless quark
  and with a difference between matter and antimatter. Between the masses of the electron, the muon and the tau alone
  there is at most one independent equation, and one is possible, if the neutrinos have no mass or are their own
  antiparticles. For masses such as ours it is about one ratio.
* **Equations that tie the groups together** (`five_numbers_are_steady`, `rules_without_one_group_are_few`,
  `separate_rules_are_at_most_five`, `as_many_rules_are_possible`, `rules_without_one_group_follow_five_numbers`,
  `rules_for_every_list_of_particles`, `a_sixth_number_names_all_groups`): an equation may also name the quarks, the
  electron with the muon and the tau, the strengths of the forces and the Higgs field's own number together. In the
  Standard Model, to first order and in worlds like ours, smooth equations between these numbers that leave out one of
  the first three groups and are right at every energy as soon as they are right at one are about five numbers: the two
  ratios of the quarks, one ratio of the electron, the muon and the tau, and two numbers made of the strengths. At most
  three independent ones leave out the quarks, three the strengths, and four the electron, the muon and the tau, and at
  most five are possible if each leaves out at least one of these groups, not necessarily the same one, and is right at
  every energy by itself. If the equations are to be right whatever further particles feel nothing but the forces, three
  of the five numbers are left, and no strength is in them. An equation that names all three groups at once can be right
  at every energy too, and one is given. All this holds if the neutrinos have no mass or are their own antiparticles.
* **Rules that only multiply** (`no_product_is_right_at_every_energy`, `no_product_keeps_its_value`,
  `two_products_can_be_right`, `worlds_like_ours_have_masses`): a rule that gives a certain value to a product of powers
  of the masses of the quarks, the sizes of the entries of their mixing, the masses of the electron, the muon and the
  tau, the strengths of the forces and the Higgs field's own number is never right at every energy, unless all its
  exponents are zero. This holds to first order in the Standard Model and in worlds like ours, if the neutrinos have no
  mass or are their own antiparticles. The electron, the muon and the tau must have three different masses, and the weak
  and the strong force must not change in step. If one of these two demands fails, there are exceptions, and they are
  given. Each world like ours has one list of masses and one of sizes of mixings only.
* **What a rule can fix, and basic numbers** (`steady_rules_fix_no_product`, `no_products_hold_together`,
  `every_number_needs_a_basic_one`, `every_size_needs_a_basic_one`, `strengths_keep_no_product`,
  `strengths_need_basic_numbers`, `lepton_ratios_keep_no_product`): a rule of any kind that is right at every energy,
  and that either does not name the mixing of the quarks or names nothing else, fixes no product of powers of these
  numbers, for example no ratio of two masses. So whoever writes masses and strengths as fixed powers of basic numbers
  at every energy needs at least as many basic numbers as there are masses and strengths to write. The same holds for
  the sizes of the mixing. All this is again to first order in the Standard Model and under the same demands on the
  world and on the neutrinos. One single world is enough in two cases: along its history no product of powers of the
  three strengths keeps its value, and none of the mass ratios of the electron, the muon and the tau.
* **In a world with roughly our numbers every mass ratio drifts** (`every_mass_ratio_is_changing`,
  `no_rule_sets_a_mass_ratio`, `no_rule_sets_a_mass`, `ratio_rests_only_at_equal_paces`,
  `small_additions_leave_ratios_moving`): to first order in the Standard Model, and if the neutrinos have no mass or are
  their own antiparticles, no two of the masses of the six quarks, the electron, the muon, the tau, the W, the Z and the
  Higgs particle change at the same pace in a world whose numbers lie in certain ranges around ours. So no rule that is
  right at every energy and holds in such a world sets one of these masses, or the ratio of two of them, to one value,
  whatever the rule names. It may still tie the ratios to each other. If nature tells some particles apart only by their
  masses, the ratio of two of these rests exactly where both change at the same pace. Additions to the law leave a ratio
  moving as long as they are small enough.
* **Electrons and neutrinos** (`lepton_gaps_keep_their_ratio`, `lepton_gap_ratio_is_steady`,
  `lepton_mass_numbers_follow_one_ratio`, `koide_number_grows`, `neutrino_table_only_stretches`,
  `massless_neutrino_stays_massless`, `weighted_neutrino_table_only_scales`, `supersymmetric_neutrinos_keep_ratios`): if
  the neutrinos have no mass or are their own antiparticles, one combination of the masses of the electron, the muon and
  the tau alone stays the same, to first order in the Standard Model and with supersymmetry, and every other smooth
  number made of these three masses alone that does so, whatever the strengths of the forces are, follows it. Koide's
  number is not of this kind: it grows with the energy. If the neutrinos are their own antiparticles, their table keeps
  its zeros, its phases and, in the Standard Model, the ratios of its entries, if each entry is multiplied by the masses
  of its two charged particles. A neutrino without mass stays without mass.
* **Masses as zeros** (`loop_tones_are_whole_numbers`, `flat_tones_come_in_steps`,
  `electron_muon_tau_are_no_flat_tones`, `swaps_allow_two_signs`, `koide_is_about_zeros`): the tones of a closed loop
  are the whole numbers. On a flat closed space with more directions the tones of one wave never lie far apart, and with
  the electron and the muon among them at least fifteen more would lie between the muon and the tau. If rearranging
  things that are alike multiplies by a number, each swap gives plus one or each swap gives minus one. Koide's relation
  says that the roots of three masses, scaled to the sum 6, are the zeros of a polynomial `x³ - 6 x² + 6 x - c`.
* **The infinite unit ball** (`slope_vanishes_exactly_at_definite_mass`, `every_list_of_masses_fits_on_one_ball`,
  `different_masses_need_special_directions`, `special_directions_suffice`, `energy_of_a_wave`, `zeros_cost_energy`,
  `energy_counts_the_zero_planes`, `ball_volume_vanishes_at_negative_even`): in quantum theory every state is a point on
  the surface of a ball, and the masses are the heights at which the slope of the expected mass is zero. One and the
  same infinite ball carries every list of masses. If the expected mass treats all directions alike except `k` special
  ones, there are at most `k + 1` different masses, and so many are possible. What the ball brings with it counts
  `1, 2, 3, …`: with more and more directions this is how the energies of the waves on its surface come to rise, a wave
  with many zeros along a great circle needs a high energy, and the volume of the ball, as a function of the number of
  directions, is zero at `-2, -4, -6, …`.
* **How simple the two heights of the quarks can be** (`antimatter_differs_needs_three_directions`,
  `three_directions_tell_antimatter_apart`, `both_heights_kept_iff_like_antimatter`): the quarks have two heights on one
  ball, the expected squares of the masses of the two kinds. If no exchange of matter and antimatter leaves both heights
  unchanged, each of them has at least two special directions, and both together have at least three, however many
  directions the ball has. With so many it is possible. This is the argument of Kobayashi and Maskawa that two families
  are not enough, with special directions in the place of families.
* **A ball that gains a direction** (`new_masses_sit_between_the_old`, `zeros_move_to_the_equator`): if a ball with
  finitely many directions gains one more and the expected mass of every old state stays as it was, the new masses sit
  in the gaps between the old ones, with one more at each end. The zeros of a simple wave on the surface move to the
  equator when the ball gets more directions.
* **What the law of change leaves open** (`any_values_at_one_energy`, `one_energy_fixes_the_others`,
  `the_law_names_no_energy`, `lepton_ratio_is_nearly_steady`, `quark_ratio_is_nearly_steady`): at one energy every list
  of masses, mixings and strengths is possible, and it fixes the numbers at the others, but the law does not say which
  energy a rule should name. The ratio of two masses hardly changes if both are light and, for quarks, if both mix in
  nearly the same way with the heavy quarks of the other kind.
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

/-- in the Standard Model the product table grows as a whole -/
private theorem product_runs {N : ℕ} {r a b t : ℝ} {A B : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (h : RunsAt r (-r) r (-r) a b A B t)
    (i j : Fin N) :
    HasDerivAt (fun u => ((A u)ᴴ * B u) i j) (((a + b : ℝ) : ℂ) * ((A t)ᴴ * B t) i j) t := by
  refine (entries_mul (entries_adjoint fun i j => (h i j).1) (fun i j => (h i j).2) i j).congr_deriv ?_
  have e : energyDrift r (-r) a (A t) (B t) + energyDrift r (-r) b (B t) (A t) =
      ((a + b : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [energyDrift, energyDrift]
    push_cast
    rw [add_smul, neg_smul, neg_smul]
    abel
  rw [conjTranspose_mul, drift_adjoint, Matrix.mul_assoc, ← Matrix.mul_add, ← Matrix.add_mul, e, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]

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
      (((a u + b u : ℝ) : ℂ) * ((A u)ᴴ * B u) i j) u := fun u hu i j => product_runs (h u hu) i j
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

/-- `F = 0` stands for `m` equations between the masses and mixings of the quarks, on the open set `W` of worlds. `F`
has there continuous second derivatives. The equations are independent: at a world that obeys them, small changes of the
two tables can change the `m` numbers `F` in every direction. And a turning of the left-handed pairs and of the
right-handed quarks of both kinds does not matter: a world that obeys the equations still does after the turning, if it
still lies in `W`. So the equations speak about masses and mixings only. -/
structure QuarkEquations {N m : ℕ} (W : Set (QuarkTables N)) (F : QuarkTables N → Fin m → ℝ) : Prop where
  worlds_open : IsOpen W
  smooth : ContDiffOn ℝ 2 F W
  independent : ∀ x ∈ W, F x = 0 → Function.Surjective (fderiv ℝ F x)
  turned : ∀ A B U V V' : Matrix (Fin N) (Fin N) ℂ, U * Uᴴ = 1 → V * Vᴴ = 1 → V' * V'ᴴ = 1 → tablePoint A B ∈ W →
    tablePoint (U * A * V) (U * B * V') ∈ W → F (tablePoint A B) = 0 → F (tablePoint (U * A * V) (U * B * V')) = 0

/-- the equations `F = 0` stay right when the energy changes -/
private def StayRight {N m : ℕ} (R : EnergyLaw N) (G : Set (Fin 3 → ℝ)) (W : Set (QuarkTables N))
    (F : QuarkTables N → Fin m → ℝ) : Prop :=
  ∀ (A B : ℝ → Matrix (Fin N) (Fin N) ℂ) (g : Fin 3 → ℝ) (e t : ℝ), g ∈ G → 0 ≤ e → tablePoint (A t) (B t) ∈ W →
    F (tablePoint (A t) (B t)) = 0 → R g e A B t → HasDerivAt (fun u => F (tablePoint (A u) (B u))) 0 t

/-- a number that is zero wherever the equations `F = 0` hold does not change along a change that keeps them -/
private theorem follows_equations {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ}
    {F : E → Fin m → ℝ} {F' : E →L[ℝ] Fin m → ℝ} {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {x : E} (hF : HasStrictFDerivAt F F' x)
    (onto : Function.Surjective F') (h0 : F x = 0) (hφ : HasStrictFDerivAt φ φ' x)
    (h : ∀ᶠ y in 𝓝 x, F y = 0 → φ y = 0) {v : E} (hv : F' v = 0) : φ' v = 0 := by
  have hext : IsLocalExtrOn φ {y | F y = F x} x := by
    refine Or.inl (eventually_nhdsWithin_iff.2 (h.mono fun y hy hyF => ?_))
    rw [h.self_of_nhds h0, hy (Eq.trans hyF h0)]
  obtain ⟨l, c, hne, hl⟩ := hext.exists_linear_map_of_hasStrictFDerivAt hF hφ
  have h2 : c ≠ 0 := by
    rintro rfl
    refine hne (Prod.ext (LinearMap.ext fun w => ?_) rfl)
    obtain ⟨u, rfl⟩ := onto w
    simpa using hl u
  have h3 := hl v
  rw [hv, map_zero, zero_add, smul_eq_mul] at h3
  exact (mul_eq_zero.1 h3).resolve_left h2

/-- a smooth field along which the equations stay right: its change along another such field -/
private theorem field_rests {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ}
    {F : E → Fin m → ℝ} {W : Set E} (hW : IsOpen W) (hF : ContDiffOn ℝ 2 F W)
    (onto : ∀ x ∈ W, F x = 0 → Function.Surjective (fderiv ℝ F x)) {X : E → E} (sX : ContDiff ℝ 1 X)
    (hX : ∀ x ∈ W, F x = 0 → fderiv ℝ F x (X x) = 0) {x v x' : E} (hx : x ∈ W) (h0 : F x = 0)
    (hv : fderiv ℝ F x v = 0) (h : HasDerivAt (fun t : ℝ => X (x + t • v)) x' 0) :
    fderiv ℝ (fderiv ℝ F) x v (X x) + fderiv ℝ F x x' = 0 := by
  have hFx : ContDiffAt ℝ 2 F x := (hF x hx).contDiffAt (hW.mem_nhds hx)
  have h1 : HasStrictFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) x :=
    (hFx.fderiv_right (m := 1) (by norm_num)).hasStrictFDerivAt (by norm_num)
  have h2 : HasStrictFDerivAt X (fderiv ℝ X x) x := sX.contDiffAt.hasStrictFDerivAt (by norm_num)
  have e : fderiv ℝ X x v = x' := by
    have line : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa only [one_smul, id] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h3 : HasFDerivAt X (fderiv ℝ X x) (x + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact h2.hasFDerivAt
    exact (HasFDerivAt.comp_hasDerivAt (0 : ℝ) h3 line).unique h
  funext i
  have h3 := ((ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).hasStrictFDerivAt).comp x (h1.clm_apply h2)
  have h4 := follows_equations (hFx.hasStrictFDerivAt (by norm_num)) (onto x hx h0) h0 h3 (by
    filter_upwards [hW.mem_nhds hx] with y hy hyF
    exact congrFun (hX y hy hyF) i) hv
  rw [← e, add_comm]
  exact h4

/-- two smooth fields along which the equations stay right: they also stay right along the bracket of the two -/
private theorem bracket_rests {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ}
    {F : E → Fin m → ℝ} {W : Set E} (hW : IsOpen W) (hF : ContDiffOn ℝ 2 F W)
    (onto : ∀ x ∈ W, F x = 0 → Function.Surjective (fderiv ℝ F x)) {X Y : E → E} (sX : ContDiff ℝ 1 X)
    (sY : ContDiff ℝ 1 Y) (hX : ∀ x ∈ W, F x = 0 → fderiv ℝ F x (X x) = 0)
    (hY : ∀ x ∈ W, F x = 0 → fderiv ℝ F x (Y x) = 0) {x : E} (hx : x ∈ W) (h0 : F x = 0) {x' y' : E}
    (h1 : HasDerivAt (fun t : ℝ => X (x + t • Y x)) x' 0) (h2 : HasDerivAt (fun t : ℝ => Y (x + t • X x)) y' 0) :
    fderiv ℝ F x (x' - y') = 0 := by
  have k1 := field_rests hW hF onto sX hX hx h0 (hY x hx h0) h1
  have k2 := field_rests hW hF onto sY hY hx h0 (hX x hx h0) h2
  have k3 : fderiv ℝ (fderiv ℝ F) x (Y x) (X x) = fderiv ℝ (fderiv ℝ F) x (X x) (Y x) :=
    ((hF x hx).contDiffAt (hW.mem_nhds hx)).isSymmSndFDerivAt (by simp) _ _
  rw [map_sub, sub_eq_zero]
  rw [k3] at k1
  exact add_left_cancel (k1.trans k2.symm)

/-- how numbers made of the tables change along a path of worlds -/
private theorem number_changes {N : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {f : QuarkTables N → H}
    {F G : ℝ → Matrix (Fin N) (Fin N) ℂ} {F' G' : Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (hF : ∀ i j, HasDerivAt (fun u => F u i j) (F' i j) t) (hG : ∀ i j, HasDerivAt (fun u => G u i j) (G' i j) t)
    (h : DifferentiableAt ℝ f (tablePoint (F t) (G t))) : HasDerivAt (fun u => f (tablePoint (F u) (G u)))
      (fderiv ℝ f (tablePoint (F t) (G t)) (tablePoint F' G')) t :=
  HasFDerivAt.comp_hasDerivAt t h.hasFDerivAt ((hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hF i j).prodMk
    (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hG i j))

private theorem point_add {N : ℕ} (A B A' B' : Matrix (Fin N) (Fin N) ℂ) :
    tablePoint (A + A') (B + B') = tablePoint A B + tablePoint A' B' := rfl

private theorem point_smul {N : ℕ} (c : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    tablePoint (c • A) (c • B) = c • tablePoint A B := rfl

private theorem straight_line {N : ℕ} (A V : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    HasDerivAt (fun u : ℝ => (A + u • V) i j) (V i j) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const (V i j)).const_add (A i j)
  simpa only [one_smul, id, Matrix.add_apply, Matrix.smul_apply] using h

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

private theorem QuarkEquations.differentiableAt {N m : ℕ} {W : Set (QuarkTables N)} {F : QuarkTables N → Fin m → ℝ}
    (hF : QuarkEquations W F) {x : QuarkTables N} (hx : x ∈ W) : DifferentiableAt ℝ F x :=
  ((hF.smooth x hx).contDiffAt (hF.worlds_open.mem_nhds hx)).differentiableAt (by norm_num)

/-- equations between masses and mixings stay right along every turning -/
private theorem turning_rests {N m : ℕ} {W : Set (QuarkTables N)} {F : QuarkTables N → Fin m → ℝ}
    (hF : QuarkEquations W F)
    {A B : Matrix (Fin N) (Fin N) ℂ} (h : tablePoint A B ∈ W) (h0 : F (tablePoint A B) = 0)
    {Z Z' Z'' : Matrix (Fin N) (Fin N) ℂ} (hZ : Zᴴ = -Z) (hZ' : Z'ᴴ = -Z') (hZ'' : Z''ᴴ = -Z'') :
    fderiv ℝ F (tablePoint A B) (tablePoint (Z * A + A * Z') (Z * B + B * Z'')) = 0 := by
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
  have h1 := number_changes dA dB (hF.differentiableAt hp)
  have h2 : ContinuousAt (fun u => tablePoint (U u * A * V u) (U u * B * V' u)) 0 :=
    ((hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => dA i j).prodMk
      (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => dB i j)).continuousAt
  have h3 : HasDerivAt (fun u => F (tablePoint (U u * A * V u) (U u * B * V' u))) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : Fin m → ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [h2.eventually_mem (hF.worlds_open.mem_nhds hp)] with u hu
    exact hF.turned A B _ _ _ (hU u) (hV u) (hV' u) h hu h0
  have h4 := h1.unique h3
  rw [U0, V0, V0'] at h4
  simpa only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero] using h4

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

section analytic_tables
variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : E → Matrix (Fin N) (Fin N) ℂ}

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

/-- the equations stay right along the move with the words `V.1` and `V.2` -/
private def WordRests {N m : ℕ} (W : Set (QuarkTables N)) (F : QuarkTables N → Fin m → ℝ) (V : Word × Word) : Prop :=
  ∀ A B : Matrix (Fin N) (Fin N) ℂ, tablePoint A B ∈ W → F (tablePoint A B) = 0 → fderiv ℝ F (tablePoint A B)
    (tablePoint (V.1.eval (A * Aᴴ) (B * Bᴴ) * A) (V.2.eval (A * Aᴴ) (B * Bᴴ) * B)) = 0

private theorem smooth_word {N : ℕ} (V : Word × Word) : ContDiff ℝ 1 (fun p : QuarkTables N =>
    tablePoint (V.1.eval (of p.1 * (of p.1)ᴴ) (of p.2 * (of p.2)ᴴ) * of p.1)
      (V.2.eval (of p.1 * (of p.1)ᴴ) (of p.2 * (of p.2)ᴴ) * of p.2)) :=
  (analytic_pair (analytic_mul (analytic_word V.1) analytic_tables.1)
    (analytic_mul (analytic_word V.2) analytic_tables.2)).contDiff

/-- the difference of two worlds is taken table by table -/
private theorem point_sub {N : ℕ} (A B A' B' : Matrix (Fin N) (Fin N) ℂ) :
    tablePoint A B - tablePoint A' B' = tablePoint (A - A') (B - B') := rfl

/-- the move with the words `V.1` and `V.2` at the tables `p` -/
private def wordMove {N : ℕ} (V : Word × Word) (p : QuarkTables N) : QuarkTables N :=
  tablePoint (V.1.eval (of p.1 * (of p.1)ᴴ) (of p.2 * (of p.2)ᴴ) * of p.1)
    (V.2.eval (of p.1 * (of p.1)ᴴ) (of p.2 * (of p.2)ᴴ) * of p.2)

private theorem wordMove_smooth {N : ℕ} (V : Word × Word) : ContDiff ℝ 1 (wordMove V : QuarkTables N → QuarkTables N) :=
  smooth_word V

/-- how a move with words changes along a straight line of worlds -/
private theorem word_along {N : ℕ} (V : Word × Word) (p v : QuarkTables N) :
    HasDerivAt (fun t : ℝ => wordMove V (p + t • v)) (fderiv ℝ (wordMove V) p v) 0 := by
  have line : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa only [one_smul, id] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h3 : HasFDerivAt (wordMove V) (fderiv ℝ (wordMove V) p) (p + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact ((wordMove_smooth V).differentiable (by norm_num) p).hasFDerivAt
  exact h3.comp_hasDerivAt (0 : ℝ) line

/-- the bracket of two moves with words is again one -/
private theorem words_bracket {N : ℕ} (V V' : Word × Word) (p : QuarkTables N) :
    fderiv ℝ (wordMove V') p (wordMove V p) - fderiv ℝ (wordMove V) p (wordMove V' p) =
      wordMove (Word.bracket V V') p := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin N) (Fin N) ℂ, A = of p.1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin N) (Fin N) ℂ, B = of p.2 := ⟨_, rfl⟩
  have hp : p = tablePoint A B := by rw [hA, hB]; rfl
  have one : ∀ V V' : Word × Word, fderiv ℝ (wordMove V') p (wordMove V p) =
      tablePoint ((V'.1.change V.1 V.2).eval (A * Aᴴ) (B * Bᴴ) * A +
          V'.1.eval (A * Aᴴ) (B * Bᴴ) * (V.1.eval (A * Aᴴ) (B * Bᴴ) * A))
        ((V'.2.change V.1 V.2).eval (A * Aᴴ) (B * Bᴴ) * B +
          V'.2.eval (A * Aᴴ) (B * Bᴴ) * (V.2.eval (A * Aᴴ) (B * Bᴴ) * B)) := by
    intro V V'
    have hF := straight_line A (V.1.eval (A * Aᴴ) (B * Bᴴ) * A)
    have hG := straight_line B (V.2.eval (A * Aᴴ) (B * Bᴴ) * B)
    have e1 := entries_mul (word_moves V (by simp) (by simp) hF hG V'.1) hF
    have e2 := entries_mul (word_moves V (by simp) (by simp) hF hG V'.2) hG
    simp only [zero_smul, add_zero] at e1 e2
    have h1 := (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => e1 i j).prodMk
      (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => e2 i j)
    have h2 := number_changes hF hG (f := wordMove V') ((wordMove_smooth V').differentiable (by norm_num) _)
    rw [zero_smul, zero_smul, add_zero, add_zero] at h2
    rw [hp]
    exact h2.unique h1
  rw [one, one, point_sub, wordMove, ← hA, ← hB]
  congr 1 <;>
  · simp only [Word.bracket, Word.eval, Int.cast_neg, Int.cast_one]
    noncomm_ring

private theorem word_bracket {N m : ℕ} {W : Set (QuarkTables N)} {F : QuarkTables N → Fin m → ℝ}
    (hF : QuarkEquations W F) {V V' : Word × Word} (hV : WordRests W F V) (hV' : WordRests W F V') :
    WordRests W F (Word.bracket V V') := by
  intro A B h h0
  have h3 := bracket_rests hF.worlds_open hF.smooth hF.independent (wordMove_smooth V') (wordMove_smooth V)
    (fun p hp => hV' p.1 p.2 hp) (fun p hp => hV p.1 p.2 hp) h h0 (word_along V' _ _) (word_along V _ _)
  rw [words_bracket] at h3
  exact h3

/-- moves with words that contain their brackets, and that may be changed by turnings and divided by whole numbers -/
private structure ClosedMoves (N : ℕ) (R : Word × Word → Prop) : Prop where
  bracket : ∀ {V V' : Word × Word}, R V → R V' → R (Word.bracket V V')
  simpler : ∀ {V U : Word × Word} (n : ℤ), n ≠ 0 → ∀ z k k' : Word, R V →
    (∀ P Q : Matrix (Fin N) (Fin N) ℂ, V.1.eval P Q + (z.eval P Q - z.flip.eval P Q) +
      P * (k.eval P Q - k.flip.eval P Q) = n • U.1.eval P Q) →
    (∀ P Q : Matrix (Fin N) (Fin N) ℂ, V.2.eval P Q + (z.eval P Q - z.flip.eval P Q) +
      Q * (k'.eval P Q - k'.flip.eval P Q) = n • U.2.eval P Q) → R U

/-- a linear map `L` that does not see turnings: a move that it does not see may be changed by turnings and divided by a
whole number -/
private theorem simpler_move {N : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M] {L : QuarkTables N →ₗ[ℝ] M}
    {A B : Matrix (Fin N) (Fin N) ℂ} (turn : ∀ Z Z' Z'' : Matrix (Fin N) (Fin N) ℂ, Zᴴ = -Z → Z'ᴴ = -Z' → Z''ᴴ = -Z'' →
      L (tablePoint (Z * A + A * Z') (Z * B + B * Z'')) = 0) {V U : Word × Word} {n : ℤ} (hn : n ≠ 0) (z k k' : Word)
    (hV : L (wordMove V (tablePoint A B)) = 0)
    (h1 : ∀ P Q : Matrix (Fin N) (Fin N) ℂ, V.1.eval P Q + (z.eval P Q - z.flip.eval P Q) +
      P * (k.eval P Q - k.flip.eval P Q) = n • U.1.eval P Q)
    (h2 : ∀ P Q : Matrix (Fin N) (Fin N) ℂ, V.2.eval P Q + (z.eval P Q - z.flip.eval P Q) +
      Q * (k'.eval P Q - k'.flip.eval P Q) = n • U.2.eval P Q) : L (wordMove U (tablePoint A B)) = 0 := by
  have anti : ∀ w : Word, (w.eval (A * Aᴴ) (B * Bᴴ) - w.flip.eval (A * Aᴴ) (B * Bᴴ))ᴴ =
      -(w.eval (A * Aᴴ) (B * Bᴴ) - w.flip.eval (A * Aᴴ) (B * Bᴴ)) := fun w => by
    rw [← Word.eval_flip (self_adjoint_square A) (self_adjoint_square B), conjTranspose_sub,
      conjTranspose_conjTranspose, neg_sub]
  have pull : ∀ {C M : Matrix (Fin N) (Fin N) ℂ}, Mᴴ = -M → (Cᴴ * M * C)ᴴ = -(Cᴴ * M * C) := fun {C M} hM => by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hM, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
  have h3 := turn _ _ _ (anti z) (pull (C := A) (anti k)) (pull (C := B) (anti k'))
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
  have h5 := congrArg L h4
  rw [map_add, map_smul, h3, add_zero] at h5
  have h6 : (n : ℝ) • L (wordMove U (tablePoint A B)) = 0 := h5.symm.trans hV
  exact (smul_eq_zero.1 h6).resolve_left (Int.cast_ne_zero.2 hn)

/-- a move may be changed by turnings and divided by a whole number -/
private theorem word_simpler {N m : ℕ} {W : Set (QuarkTables N)} {F : QuarkTables N → Fin m → ℝ}
    (hF : QuarkEquations W F) {V U : Word × Word} (n : ℤ) (hn : n ≠ 0) (z k k' : Word) (hV : WordRests W F V)
    (h1 : ∀ P Q : Matrix (Fin N) (Fin N) ℂ, V.1.eval P Q + (z.eval P Q - z.flip.eval P Q) +
      P * (k.eval P Q - k.flip.eval P Q) = n • U.1.eval P Q)
    (h2 : ∀ P Q : Matrix (Fin N) (Fin N) ℂ, V.2.eval P Q + (z.eval P Q - z.flip.eval P Q) +
      Q * (k'.eval P Q - k'.flip.eval P Q) = n • U.2.eval P Q) : WordRests W F U := fun A B h h0 =>
  simpler_move (L := (fderiv ℝ F (tablePoint A B)).toLinearMap)
    (fun _ _ _ hZ hZ' hZ'' => turning_rests hF h h0 hZ hZ' hZ'') hn z k k' (hV A B h h0) h1 h2

/-- a whole number times a product of letters, `true` for `p` and `false` for `q` -/
private def term (n : ℤ) (l : List Bool) : Word := l.foldl (fun w b => .mul w (if b then .p else .q)) (.int n)

/-- works out both parts of a move in words -/
local macro "spell" : tactic => `(tactic| (
  simp only [term, Word.bracket, Word.change, Word.flip, Word.eval, List.foldl, ite_true, Int.cast_ofNat,
    Int.cast_neg, Int.cast_one, Int.cast_zero, Bool.false_eq_true, ite_false]
  noncomm_ring))

/-- the move `A ↦ X A`, `B ↦ - Xᴴ B`, which leaves the product table `Aᴴ B` alone, for a word `X` -/
private def Word.both (w : Word) : Word × Word := (w, .mul (.int (-1)) w.flip)

/-- in the Standard Model: the two words from which the others come by brackets -/
private theorem standard_words {N m : ℕ} {W : Set (QuarkTables N)} {F : QuarkTables N → Fin m → ℝ}
    (hF : QuarkEquations W F) (h0 : WordRests W F (term 1 [], term 0 [])) (h1 : WordRests W F (term 0 [], term 1 []))
    (hS : WordRests W F (Word.both (.add (term 1 [true]) (term (-1) [false])))) :
    WordRests W F (Word.both (term 1 [true])) ∧ WordRests W F (Word.both (term 1 [false])) :=
  ⟨word_simpler hF 2 (by norm_num) (.int 0) (.int 0) (.int 0) (word_bracket hF h0 hS)
      (fun P Q => by simp only [Word.both]; spell) (fun P Q => by simp only [Word.both]; spell),
    word_simpler hF (-2) (by norm_num) (.int 0) (.int 0) (.int 0) (word_bracket hF h1 hS)
      (fun P Q => by simp only [Word.both]; spell) (fun P Q => by simp only [Word.both]; spell)⟩

/-- moves with words that contain those of the two squares contain five more -/
private theorem ClosedMoves.longer {N : ℕ} {R : Word × Word → Prop} (hR : ClosedMoves N R)
    (hP : R (Word.both (term 1 [true]))) (hQ : R (Word.both (term 1 [false]))) :
    R (Word.both (term 1 [true, false])) ∧ R (Word.both (term 1 [false, true, false])) ∧
      R (Word.both (term 1 [false, true, false, true, false])) ∧
      R (Word.both (term 1 [true, false, true, false])) ∧
      R (Word.both (term 1 [true, false, true, false, true, false])) := by
  have hPQ : R (Word.both (term 1 [true, false])) :=
    hR.simpler (-4) (by norm_num) (term (-1) [true, false]) (.int 0) (.int 0) (hR.bracket hP hQ)
      (fun P Q => by simp only [Word.both]; spell) (fun P Q => by simp only [Word.both]; spell)
  have hQPQ : R (Word.both (term 1 [false, true, false])) :=
    hR.simpler (-2) (by norm_num) (.int 0) (.int 0) (.int 0) (hR.bracket hPQ hQ)
      (fun P Q => by simp only [Word.both]; spell) (fun P Q => by simp only [Word.both]; spell)
  have hL : R (Word.both (term 1 [false, true, false, true, false])) :=
    hR.simpler (-2) (by norm_num) (.int 0) (.int 0) (.int 0) (hR.bracket hPQ hQPQ)
      (fun P Q => by simp only [Word.both]; spell) (fun P Q => by simp only [Word.both]; spell)
  have hD : R (Word.both (term 1 [true, false, true, false])) :=
    hR.simpler 4 (by norm_num) (term 1 [true, false, true, false]) (.int 0) (.int 0) (hR.bracket hQPQ hP)
      (fun P Q => by simp only [Word.both]; spell) (fun P Q => by simp only [Word.both]; spell)
  have hT : R (Word.both (term 1 [true, false, true, false, true, false])) :=
    hR.simpler 4 (by norm_num) (term 1 [true, false, true, false, true, false]) (.int 0) (.int 0) (hR.bracket hL hP)
      (fun P Q => by simp only [Word.both]; spell) (fun P Q => by simp only [Word.both]; spell)
  exact ⟨hPQ, hQPQ, hL, hD, hT⟩

/-- the six moves with one letter `q` and a growing number of letters `p` -/
private def steps : Fin 6 → Word × Word := ![
  (term 1 [false], term 3 [false]),
  (term 1 [true, false], term (-1) [false, true]),
  (term 1 [true, false, true], .add (term (-1) [true, false, true]) (term (-4) [false, true, true])),
  (term 1 [true, true, false, true],
    .add (term (-2) [true, false, true, true]) (term (-7) [false, true, true, true])),
  (term 1 [true, true, true, false, true], .add (.add (term (-1) [true, true, false, true, true])
    (term (-2) [true, false, true, true, true])) (term (-10) [false, true, true, true, true])),
  (term 1 [true, true, true, true, false, true], .add (.add (.add (term (-1) [true, true, true, false, true, true])
    (term (-1) [true, true, false, true, true, true])) (term (-2) [true, false, true, true, true, true]))
    (term (-13) [false, true, true, true, true, true]))]

/-- where the quarks of the same kind count three times as much: the steps -/
private theorem steps_rest {N m : ℕ} {W : Set (QuarkTables N)} {F : QuarkTables N → Fin m → ℝ}
    (hF : QuarkEquations W F) (h0 : WordRests W F (term 1 [], term 0 [])) (h1 : WordRests W F (term 0 [], term 1 []))
    (hG : WordRests W F (.add (term 3 [true]) (term 1 [false]), .add (term 1 [true]) (term 3 [false]))) :
    WordRests W F (term 3 [true], term 1 [true]) ∧ ∀ k : Fin 6, WordRests W F (steps k) := by
  have hX : WordRests W F (term 3 [true], term 1 [true]) :=
    word_simpler hF 2 (by norm_num) (.int 0) (.int 0) (.int 0) (word_bracket hF h0 hG) (fun P Q => by spell)
      (fun P Q => by spell)
  have s0 : WordRests W F (term 1 [false], term 3 [false]) :=
    word_simpler hF 2 (by norm_num) (.int 0) (.int 0) (.int 0) (word_bracket hF h1 hG) (fun P Q => by spell)
      (fun P Q => by spell)
  have s1 : WordRests W F (term 1 [true, false], term (-1) [false, true]) :=
    word_simpler hF (-4) (by norm_num) (term 1 [true, false]) (.int 0) (.int 0) (word_bracket hF hX s0)
      (fun P Q => by spell) (fun P Q => by spell)
  have s2 : WordRests W F (term 1 [true, false, true],
      .add (term (-1) [true, false, true]) (term (-4) [false, true, true])) :=
    word_simpler hF 2 (by norm_num) (.int 0) (term (-4) [true, false]) (.int 0) (word_bracket hF hX s1)
      (fun P Q => by spell) (fun P Q => by spell)
  have s3 : WordRests W F (term 1 [true, true, false, true],
      .add (term (-2) [true, false, true, true]) (term (-7) [false, true, true, true])) :=
    word_simpler hF 8 (by norm_num) (term 7 [true, true, false, true]) (.int 0) (.int 0) (word_bracket hF hX s2)
      (fun P Q => by spell) (fun P Q => by spell)
  have s4 : WordRests W F (term 1 [true, true, true, false, true],
      .add (.add (term (-1) [true, true, false, true, true]) (term (-2) [true, false, true, true, true]))
        (term (-10) [false, true, true, true, true])) :=
    word_simpler hF 14 (by norm_num) (.int 0) (term 4 [true, true, false, true]) (.int 0) (word_bracket hF hX s3)
      (fun P Q => by spell) (fun P Q => by spell)
  have s5 : WordRests W F (term 1 [true, true, true, true, false, true],
      .add (.add (.add (term (-1) [true, true, true, false, true, true])
        (term (-1) [true, true, false, true, true, true])) (term (-2) [true, false, true, true, true, true]))
        (term (-13) [false, true, true, true, true, true])) :=
    word_simpler hF 20 (by norm_num) (term (-7) [true, true, true, false, true, true])
      (term 4 [true, true, true, false, true]) (.int 0) (word_bracket hF hX s4)
      (fun P Q => by spell) (fun P Q => by spell)
  refine ⟨hX, fun k => ?_⟩
  fin_cases k
  exacts [s0, s1, s2, s3, s4, s5]

/-- the moves `A ↦ X A`, `B ↦ - Xᴴ B` that the linear map `L` does not see: they leave the product table `Aᴴ B` alone -/
private def movesUnseen {N : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M] (L : QuarkTables N →ₗ[ℝ] M)
    (A B : Matrix (Fin N) (Fin N) ℂ) : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ) where
  carrier := {X | L (tablePoint (X * A) (-(Xᴴ * B))) = 0}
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

private theorem turning_unseen {N : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M] {L : QuarkTables N →ₗ[ℝ] M}
    {A B : Matrix (Fin N) (Fin N) ℂ} (turn : ∀ Z Z' Z'' : Matrix (Fin N) (Fin N) ℂ, Zᴴ = -Z → Z'ᴴ = -Z' → Z''ᴴ = -Z'' →
      L (tablePoint (Z * A + A * Z') (Z * B + B * Z'')) = 0) {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : Zᴴ = -Z) :
    Z ∈ movesUnseen L A B := by
  have h1 := turn Z 0 0 hZ (by simp) (by simp)
  rw [Matrix.mul_zero, Matrix.mul_zero, add_zero, add_zero] at h1
  change L _ = 0
  rw [hZ, Matrix.neg_mul, neg_neg]
  exact h1

private theorem word_unseen {N : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M] {L : QuarkTables N →ₗ[ℝ] M}
    {A B X : Matrix (Fin N) (Fin N) ℂ} {w : Word} (hw : L (wordMove w.both (tablePoint A B)) = 0)
    (hX : X = w.eval (A * Aᴴ) (B * Bᴴ)) : X ∈ movesUnseen L A B := by
  change L _ = 0
  rw [hX, Word.eval_flip (self_adjoint_square A) (self_adjoint_square B)]
  have e : wordMove w.both (tablePoint A B) =
      tablePoint (w.eval (A * Aᴴ) (B * Bᴴ) * A) (-(w.flip.eval (A * Aᴴ) (B * Bᴴ) * B)) := by
    change tablePoint (w.eval (A * Aᴴ) (B * Bᴴ) * A) ((Word.mul (.int (-1)) w.flip).eval (A * Aᴴ) (B * Bᴴ) * B) = _
    simp only [Word.eval, Int.cast_neg, Int.cast_one, Matrix.neg_mul, Matrix.one_mul]
  rw [← e]
  exact hw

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
private theorem product_frame {A B V : Matrix (Fin 3) (Fin 3) ℂ} {k : Fin 3 → ℝ} (dA : A.det ≠ 0) (dB : B.det ≠ 0)
    (hJ : (A * Aᴴ * (B * Bᴴ) - B * Bᴴ * (A * Aᴴ)).det ≠ 0) (hV : V * Vᴴ = 1)
    (hKd : Aᴴ * (B * Bᴴ) * A = V * diagonal (fun i => (k i : ℂ)) * Vᴴ) :
    (A * V).det ≠ 0 ∧ A * Aᴴ = A * V * (A * V)ᴴ ∧
      (A * V)ᴴ * (B * Bᴴ) * (A * V) = diagonal (fun i => (k i : ℂ)) ∧ Function.Injective k ∧ (∀ i, k i ≠ 0) ∧
      ((A * V)ᴴ * (A * V) * diagonal (fun i => (k i : ℂ)) -
        diagonal (fun i => (k i : ℂ)) * ((A * V)ᴴ * (A * V))).det ≠ 0 := by
  have hV' : Vᴴ * V = 1 := mul_eq_one_comm.1 hV
  have dV : V.det ≠ 0 := fun h0 => by
    have h1 := congrArg det hV
    rw [det_mul, h0, zero_mul, det_one] at h1
    exact zero_ne_one h1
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
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul (A * Aᴴ), self_adjoint_square, self_adjoint_square,
        conjTranspose_conjTranspose, conjTranspose_mul, hS', hD', ← Matrix.mul_assoc] at e3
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

/-- three families, in a world without a massless quark and with a difference between matter and antimatter: a linear
map that does not see turnings, nor seven moves with words, sees no change that leaves the product table alone -/
private theorem all_unseen {M : Type*} [AddCommGroup M] [Module ℝ M] {L : QuarkTables 3 →ₗ[ℝ] M}
    {A B : Matrix (Fin 3) (Fin 3) ℂ} (turn : ∀ Z Z' Z'' : Matrix (Fin 3) (Fin 3) ℂ, Zᴴ = -Z → Z'ᴴ = -Z' → Z''ᴴ = -Z'' →
      L (tablePoint (Z * A + A * Z') (Z * B + B * Z'')) = 0) {R : Word × Word → Prop} (hR : ClosedMoves 3 R)
    (unseen : ∀ V, R V → L (wordMove V (tablePoint A B)) = 0) (hP : R (Word.both (term 1 [true])))
    (hQ : R (Word.both (term 1 [false]))) (dA : A.det ≠ 0) (dB : B.det ≠ 0)
    (hJ : (A * Aᴴ * (B * Bᴴ) - B * Bᴴ * (A * Aᴴ)).det ≠ 0) (X : Matrix (Fin 3) (Fin 3) ℂ) : X ∈ movesUnseen L A B := by
  obtain ⟨sPQ, sQPQ, sL, sD, sT⟩ := hR.longer hP hQ
  have q2 : B * Bᴴ ∈ movesUnseen L A B := word_unseen (unseen _ hQ) (by spell)
  have q3 : A * Aᴴ * (B * Bᴴ) ∈ movesUnseen L A B := word_unseen (unseen _ sPQ) (by spell)
  have q4 : B * Bᴴ * (A * Aᴴ * (B * Bᴴ)) ∈ movesUnseen L A B := word_unseen (unseen _ sQPQ) (by spell)
  have q5 : B * Bᴴ * (A * Aᴴ * (B * Bᴴ) * (A * Aᴴ * (B * Bᴴ))) ∈ movesUnseen L A B :=
    word_unseen (unseen _ sL) (by spell)
  have q6 : A * Aᴴ * (B * Bᴴ) * (A * Aᴴ * (B * Bᴴ)) ∈ movesUnseen L A B := word_unseen (unseen _ sD) (by spell)
  have q7 : A * Aᴴ ∈ movesUnseen L A B := word_unseen (unseen _ hP) (by spell)
  have q8 : A * Aᴴ * (B * Bᴴ) * (A * Aᴴ * (B * Bᴴ) * (A * Aᴴ * (B * Bᴴ))) ∈ movesUnseen L A B :=
    word_unseen (unseen _ sT) (by spell)
  have hK : (Aᴴ * (B * Bᴴ) * A).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, self_adjoint_square]
    simp only [Matrix.mul_assoc]
  obtain ⟨V, k, hV, hKd, -⟩ := exists_unitary_diagonal hK
  have hV' : Vᴴ * V = 1 := mul_eq_one_comm.1 hV
  obtain ⟨dG, hP, hQ, inj, hk, hSJ⟩ := product_frame dA dB hJ hV hKd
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
  obtain ⟨Y₁, hY₁, e₁⟩ : ∃ Y ∈ movesUnseen L A B, Gᴴ * Y * G = diagonal (fun i => (e i : ℂ)) := by
    obtain ⟨p, q, r, hw⟩ := through_three (w := fun i => e i / k i) inj
    refine ⟨p • (B * Bᴴ * (A * Aᴴ * (B * Bᴴ))) + q • (B * Bᴴ * (A * Aᴴ * (B * Bᴴ) * (A * Aᴴ * (B * Bᴴ)))) +
      r • (B * Bᴴ),
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ q4)
        (Submodule.smul_mem _ _ q5)) (Submodule.smul_mem _ _ q2), ?_⟩
    have h1 : diagonal (fun i => (e i : ℂ)) = diagonal (fun i => (k i : ℂ)) *
        diagonal (fun i => ((p * k i + q * k i ^ 2 + r : ℝ) : ℂ)) := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      rw [hw i, ← Complex.ofReal_mul, mul_div_cancel₀ _ (hk i)]
    rw [h1, diagonal_powers]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [move _ _ _ hT, move _ _ _ hTT, hQ]
  obtain ⟨Y₂, hY₂, e₂⟩ : ∃ Y ∈ movesUnseen L A B, Gᴴ * Y * G = Gᴴ * G * diagonal (fun i => (d i : ℂ)) := by
    obtain ⟨p, q, r, hw⟩ := through_three (w := fun i => d i / k i) inj
    refine ⟨p • (A * Aᴴ * (B * Bᴴ) * (A * Aᴴ * (B * Bᴴ))) +
      q • (A * Aᴴ * (B * Bᴴ) * (A * Aᴴ * (B * Bᴴ) * (A * Aᴴ * (B * Bᴴ)))) + r • (A * Aᴴ * (B * Bᴴ)),
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ q6)
        (Submodule.smul_mem _ _ q8)) (Submodule.smul_mem _ _ q3), ?_⟩
    have h1 : diagonal (fun i => (d i : ℂ)) = diagonal (fun i => (k i : ℂ)) *
        diagonal (fun i => ((p * k i + q * k i ^ 2 + r : ℝ) : ℂ)) := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      rw [hw i, ← Complex.ofReal_mul, mul_div_cancel₀ _ (hk i)]
    rw [h1, diagonal_powers]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [move _ _ _ hT, move _ _ _ hTT, move' _ _ hT]
    simp only [Matrix.mul_assoc]
  have uA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 dA)
  have uB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.2 dB)
  have uB' : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.2 dB)
  have hI : (diagonal (fun i => (c i : ℂ) * Complex.I))ᴴ = -diagonal (fun i => (c i : ℂ) * Complex.I) := by
    rw [diagonal_conjTranspose, diagonal_neg]
    congr 1
    funext i
    simp
  obtain ⟨Y₃, hY₃, e₃⟩ : ∃ Y ∈ movesUnseen L A B, Gᴴ * Y * G = Gᴴ * G * diagonal (fun i => (c i : ℂ) * Complex.I) := by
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
    have h1 := turn 0 Z (-(B⁻¹ * Yᴴ * B)) (by simp) hZ' (by
      have h2 : B⁻¹ * Yᴴ * B = B⁻¹ * (Yᴴ * (B * Bᴴ)) * (B⁻¹)ᴴ := by
        have h3 : Bᴴ * (B⁻¹)ᴴ = 1 := by rw [← conjTranspose_mul, uB, conjTranspose_one]
        calc B⁻¹ * Yᴴ * B = B⁻¹ * Yᴴ * B * (Bᴴ * (B⁻¹)ᴴ) := by rw [h3, Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [neg_neg, conjTranspose_neg, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      rw [h2, eq_neg_of_add_eq_zero_right hsum, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc B⁻¹,
        ← Matrix.mul_assoc B⁻¹, uB, Matrix.one_mul, Matrix.mul_assoc])
    change L _ = 0
    have h4 : Y * A = 0 * A + A * Z := by
      rw [hY, Matrix.mul_assoc _ A⁻¹, uA, Matrix.mul_one, Matrix.zero_mul, zero_add]
    have h5 : -(Yᴴ * B) = 0 * B + B * -(B⁻¹ * Yᴴ * B) := by
      rw [Matrix.zero_mul, zero_add, Matrix.mul_neg, Matrix.mul_assoc B⁻¹, ← Matrix.mul_assoc B, uB', Matrix.one_mul]
    rw [h4, h5]
    exact h1
  have hY₄ := Submodule.smul_mem _ τ q7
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
  have h6 := Submodule.add_mem _ (turning_unseen turn hZ) hY
  rwa [sub_add_cancel] at h6

/-- three families: where matter and antimatter differ, every change that leaves the product table alone is quiet -/
private theorem all_quiet {m : ℕ} {W : Set (QuarkTables 3)} {F : QuarkTables 3 → Fin m → ℝ} (hF : QuarkEquations W F)
    (r0 : WordRests W F (term 1 [], term 0 [])) (r1 : WordRests W F (term 0 [], term 1 []))
    (rS : WordRests W F (Word.both (.add (term 1 [true]) (term (-1) [false])))) {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (h : tablePoint A B ∈ W) (h0 : F (tablePoint A B) = 0) (dA : A.det ≠ 0) (dB : B.det ≠ 0)
    (hJ : (A * Aᴴ * (B * Bᴴ) - B * Bᴴ * (A * Aᴴ)).det ≠ 0) (X : Matrix (Fin 3) (Fin 3) ℂ) :
    fderiv ℝ F (tablePoint A B) (tablePoint (X * A) (-(Xᴴ * B))) = 0 := by
  obtain ⟨sP, sQ⟩ := standard_words hF r0 r1 rS
  exact all_unseen (L := (fderiv ℝ F (tablePoint A B)).toLinearMap)
    (fun _ _ _ hZ hZ' hZ'' => turning_rests hF h h0 hZ hZ' hZ'') (R := WordRests W F)
    ⟨word_bracket hF, word_simpler hF⟩ (fun V hV => hV A B h h0) sP sQ dA dB hJ X

/-- one moment of a law: the equations stay right along the change that it gives -/
private theorem law_rests {N m : ℕ} {R : EnergyLaw N} {W : Set (QuarkTables N)} {F : QuarkTables N → Fin m → ℝ}
    {G : Set (Fin 3 → ℝ)} (hF : QuarkEquations W F) (hR : StayRight R G W F) {g : Fin 3 → ℝ} (hg : g ∈ G) {e : ℝ}
    (he : 0 ≤ e) {A B : Matrix (Fin N) (Fin N) ℂ} (h : tablePoint A B ∈ W) (h0 : F (tablePoint A B) = 0)
    {r s r' s' a b : ℝ}
    (law : ∀ A' B' : ℝ → Matrix (Fin N) (Fin N) ℂ, A' 0 = A → B' 0 = B → RunsAt r s r' s' a b A' B' 0 → R g e A' B' 0) :
    fderiv ℝ F (tablePoint A B) (tablePoint (((r : ℂ) • (A * Aᴴ) + (s : ℂ) • (B * Bᴴ)) * A)
      (((r' : ℂ) • (B * Bᴴ) + (s' : ℂ) • (A * Aᴴ)) * B)) + a • fderiv ℝ F (tablePoint A B) (tablePoint A 0) +
        b • fderiv ℝ F (tablePoint A B) (tablePoint 0 B) = 0 := by
  obtain ⟨A', hA0, hA⟩ : ∃ A' : ℝ → Matrix (Fin N) (Fin N) ℂ, A' 0 = A ∧
      ∀ i j, HasDerivAt (fun u => A' u i j) ((energyDrift r s a A B * A) i j) 0 :=
    ⟨fun u => A + u • _, by simp, straight_line A _⟩
  obtain ⟨B', hB0, hB⟩ : ∃ B' : ℝ → Matrix (Fin N) (Fin N) ℂ, B' 0 = B ∧
      ∀ i j, HasDerivAt (fun u => B' u i j) ((energyDrift r' s' b B A * B) i j) 0 :=
    ⟨fun u => B + u • _, by simp, straight_line B _⟩
  have h1 := hR A' B' g e 0 hg he (by rw [hA0, hB0]; exact h) (by rw [hA0, hB0]; exact h0)
    (law A' B' hA0 hB0 fun i j => by rw [hA0, hB0]; exact ⟨hA i j, hB i j⟩)
  have h2 := (number_changes hA hB (hF.differentiableAt (by rw [hA0, hB0]; exact h))).unique h1
  rw [hA0, hB0] at h2
  rw [← map_smul, ← map_smul, ← map_add, ← map_add, ← h2, ← point_smul, ← point_smul, ← point_add, ← point_add]
  congr 2
  · rw [energyDrift, Matrix.add_mul _ ((a : ℂ) • 1), Matrix.smul_mul (a : ℂ), Matrix.one_mul, smul_zero, add_zero,
      Complex.coe_smul a A]
  · rw [energyDrift, Matrix.add_mul _ ((b : ℂ) • 1), Matrix.smul_mul (b : ℂ), Matrix.one_mul, smul_zero, add_zero,
      Complex.coe_smul b B]

/-- the Standard Model: the three moves that are left if the equations stay right for two different strengths of the
first force -/
private theorem standard_moves {N m : ℕ} {W : Set (QuarkTables N)} {F : QuarkTables N → Fin m → ℝ}
    {G : Set (Fin 3 → ℝ)} (hF : QuarkEquations W F) (hR : StayRight StandardModelRuns G W F)
    (hG : ∃ g ∈ G, ∃ g' ∈ G, g 0 ^ 2 ≠ g' 0 ^ 2) :
    WordRests W F (term 1 [], term 0 []) ∧ WordRests W F (term 0 [], term 1 []) ∧
      WordRests W F (Word.both (.add (term 1 [true]) (term (-1) [false]))) := by
  have all : ∀ A B : Matrix (Fin N) (Fin N) ℂ, tablePoint A B ∈ W → F (tablePoint A B) = 0 →
      fderiv ℝ F (tablePoint A B) (tablePoint A 0) = 0 ∧ fderiv ℝ F (tablePoint A B) (tablePoint 0 B) = 0 ∧
      fderiv ℝ F (tablePoint A B) (tablePoint
        ((((3 / 2 : ℝ) : ℂ) • (A * Aᴴ) + ((-(3 / 2) : ℝ) : ℂ) • (B * Bᴴ)) * A)
        ((((3 / 2 : ℝ) : ℂ) • (B * Bᴴ) + ((-(3 / 2) : ℝ) : ℂ) • (A * Aᴴ)) * B)) = 0 := by
    intro A B h h0
    have run : ∀ g ∈ G, ∀ e : ℝ, 0 ≤ e → _ := fun g hg e he => law_rests hF hR hg he h h0
      (r := 3 / 2) (s := -(3 / 2)) (r' := 3 / 2) (s' := -(3 / 2))
      (a := 3 * (A * Aᴴ).trace.re + 3 * (B * Bᴴ).trace.re + e - (17 / 20 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2))
      (b := 3 * (A * Aᴴ).trace.re + 3 * (B * Bᴴ).trace.re + e - (1 / 4 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2))
      fun A' B' hA hB hr => by rw [StandardModelRuns, hA, hB]; exact hr
    obtain ⟨g, hg, g', hg', hne⟩ := hG
    have h1 := run g hg 0 le_rfl
    have h2 := run g hg 1 zero_le_one
    have h3 := run g' hg' 0 le_rfl
    obtain ⟨v, hv⟩ : ∃ v, v = fderiv ℝ F (tablePoint A B) (tablePoint A 0) := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = fderiv ℝ F (tablePoint A B) (tablePoint 0 B) := ⟨_, rfl⟩
    rw [← hv, ← hw] at h1 h2 h3
    have hvw : w = -v := by linear_combination (norm := module) h2 - h1
    rw [hvw] at h1 h3
    have hv0 : v = 0 := by
      have h4 : (3 / 5 * (g 0 ^ 2 - g' 0 ^ 2)) • v = 0 := by linear_combination (norm := module) h3 - h1
      exact (smul_eq_zero.1 h4).resolve_left (mul_ne_zero (by norm_num) (sub_ne_zero.2 hne))
    rw [hv0, neg_zero, smul_zero, smul_zero, add_zero, add_zero] at h1
    exact ⟨by rw [← hv, hv0], by rw [← hw, hvw, hv0, neg_zero], h1⟩
  refine ⟨fun A B h h0 => ?_, fun A B h h0 => ?_, fun A B h h0 => ?_⟩
  · simpa only [term, Word.eval, List.foldl, Int.cast_one, Int.cast_zero, Matrix.one_mul, Matrix.zero_mul] using
      (all A B h h0).1
  · simpa only [term, Word.eval, List.foldl, Int.cast_one, Int.cast_zero, Matrix.one_mul, Matrix.zero_mul] using
      (all A B h h0).2.1
  · have h1 := (all A B h h0).2.2
    have e : tablePoint ((((3 / 2 : ℝ) : ℂ) • (A * Aᴴ) + ((-(3 / 2) : ℝ) : ℂ) • (B * Bᴴ)) * A)
        ((((3 / 2 : ℝ) : ℂ) • (B * Bᴴ) + ((-(3 / 2) : ℝ) : ℂ) • (A * Aᴴ)) * B) = (3 / 2 : ℝ) • tablePoint
          ((Word.both (.add (term 1 [true]) (term (-1) [false]))).1.eval (A * Aᴴ) (B * Bᴴ) * A)
          ((Word.both (.add (term 1 [true]) (term (-1) [false]))).2.eval (A * Aᴴ) (B * Bᴴ) * B) := by
      have e1 : (Word.both (.add (term 1 [true]) (term (-1) [false]))).1.eval (A * Aᴴ) (B * Bᴴ) =
          A * Aᴴ - B * Bᴴ := by
        simp only [Word.both]
        spell
      have e2 : (Word.both (.add (term 1 [true]) (term (-1) [false]))).2.eval (A * Aᴴ) (B * Bᴴ) =
          B * Bᴴ - A * Aᴴ := by
        simp only [Word.both]
        spell
      rw [e1, e2, ← point_smul]
      congr 1
      · rw [← Matrix.smul_mul (3 / 2 : ℝ) (A * Aᴴ - B * Bᴴ), smul_sub, Complex.coe_smul, Complex.coe_smul, neg_smul,
          ← sub_eq_add_neg]
      · rw [← Matrix.smul_mul (3 / 2 : ℝ) (B * Bᴴ - A * Aᴴ), smul_sub, Complex.coe_smul, Complex.coe_smul, neg_smul,
          ← sub_eq_add_neg]
    rw [e, map_smul] at h1
    exact (smul_eq_zero.1 h1).resolve_left (by norm_num)

/-- a steady number has a derivative -/
private theorem SteadyNumber.differentiableAt {N : ℕ} {R : EnergyLaw N} {W : Set (QuarkTables N)}
    {f : QuarkTables N → ℝ}
    (hf : SteadyNumber R W f) {x : QuarkTables N} (hx : x ∈ W) : DifferentiableAt ℝ f x :=
  (hf.smooth.contDiffAt (hf.worlds_open.mem_nhds hx)).differentiableAt (by norm_num)

/-- take a steady number and ask that it has the value of the world `x`: this is an equation that stays right -/
private theorem SteadyNumber.as_equation {N : ℕ} {R : EnergyLaw N} {W : Set (QuarkTables N)} {f : QuarkTables N → ℝ}
    (hf : SteadyNumber R W f) (x : QuarkTables N) :
    QuarkEquations {y | y ∈ W ∧ fderiv ℝ f y ≠ 0} (fun y (_ : Fin 1) => f y - f x) ∧
      StayRight R {g | ∀ i, 0 < g i} {y | y ∈ W ∧ fderiv ℝ f y ≠ 0} (fun y (_ : Fin 1) => f y - f x) ∧
      ∀ y ∈ W, ∀ v, fderiv ℝ (fun y (_ : Fin 1) => f y - f x) y v = fun _ => fderiv ℝ f y v := by
  have hd : ∀ y ∈ W, ∀ v, fderiv ℝ (fun y (_ : Fin 1) => f y - f x) y v = fun _ => fderiv ℝ f y v := by
    intro y hy v
    have h1 : HasFDerivAt f (fderiv ℝ f y) y := (hf.differentiableAt hy).hasFDerivAt
    rw [(hasFDerivAt_pi.2 fun _ : Fin 1 => h1.sub_const (f x)).fderiv]
    rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, hd⟩
  · exact (hf.smooth.fderiv_of_isOpen (m := 1) hf.worlds_open (by norm_num)).continuousOn.isOpen_inter_preimage
      hf.worlds_open isOpen_ne
  · exact contDiffOn_pi.2 fun _ => (hf.smooth.mono fun y hy => hy.1).sub contDiffOn_const
  · intro y hy _ z
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ f y v ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hy.2 (ContinuousLinearMap.ext h0)
    refine ⟨(z 0 / fderiv ℝ f y v) • v, ?_⟩
    rw [hd y hy.1]
    funext i
    rw [Subsingleton.elim i 0, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  · intro A B U V V' hU hV hV' h _ h0
    funext i
    have h1 := congrFun h0 i
    change f _ - f x = 0 at h1
    change f _ - f x = 0
    rw [hf.turned A B U V V' h.1 hU hV hV', h1]
  · intro A B g e t hg he h _ hr
    exact hasDerivAt_pi.2 fun _ => (hf.steady A B g e t hg he h.1 hr).sub_const _

/-- what rests for all equations that stay right, rests for a steady number -/
private theorem rests_like_equations {N : ℕ} {R : EnergyLaw N} {W : Set (QuarkTables N)} {f : QuarkTables N → ℝ}
    (hf : SteadyNumber R W f) {x v : QuarkTables N} (hx : x ∈ W)
    (h : ∀ F : QuarkTables N → Fin 1 → ℝ, QuarkEquations {y | y ∈ W ∧ fderiv ℝ f y ≠ 0} F →
      StayRight R {g | ∀ i, 0 < g i} {y | y ∈ W ∧ fderiv ℝ f y ≠ 0} F → x ∈ {y | y ∈ W ∧ fderiv ℝ f y ≠ 0} →
      F x = 0 → fderiv ℝ F x v = 0) : fderiv ℝ f x v = 0 := by
  by_cases h0 : fderiv ℝ f x = 0
  · rw [h0]
    rfl
  · obtain ⟨h1, h2, h3⟩ := hf.as_equation x
    have h4 := h _ h1 h2 ⟨hx, h0⟩ (by funext; exact sub_self _)
    rw [h3 x hx] at h4
    exact congrFun h4 0

private theorem steady_turning_rests {N : ℕ} {R : EnergyLaw N} {W : Set (QuarkTables N)} {f : QuarkTables N → ℝ}
    (hf : SteadyNumber R W f) {A B Z Z' Z'' : Matrix (Fin N) (Fin N) ℂ} (h : tablePoint A B ∈ W) (hZ : Zᴴ = -Z)
    (hZ' : Z'ᴴ = -Z') (hZ'' : Z''ᴴ = -Z'') :
    fderiv ℝ f (tablePoint A B) (tablePoint (Z * A + A * Z') (Z * B + B * Z'')) = 0 :=
  rests_like_equations hf h fun _ hF _ h' h0 => turning_rests hF h' h0 hZ hZ' hZ''

/-- two strengths of the first force -/
private theorem two_strengths : ∃ g ∈ {g : Fin 3 → ℝ | ∀ i, 0 < g i}, ∃ g' ∈ {g : Fin 3 → ℝ | ∀ i, 0 < g i},
    g 0 ^ 2 ≠ g' 0 ^ 2 :=
  ⟨fun _ => 1, fun _ => one_pos, fun _ => 2, fun _ => two_pos, by norm_num⟩

private theorem second_scale_rests {N : ℕ} {W : Set (QuarkTables N)} {f : QuarkTables N → ℝ}
    (hf : SteadyNumber StandardModelRuns W f) {A B : Matrix (Fin N) (Fin N) ℂ} (h : tablePoint A B ∈ W) :
    fderiv ℝ f (tablePoint A B) (tablePoint 0 B) = 0 :=
  rests_like_equations hf h fun _ hF hR h' h0 => by
    simpa only [term, Word.eval, List.foldl, Int.cast_one, Int.cast_zero, Matrix.one_mul, Matrix.zero_mul] using
      (standard_moves hF hR two_strengths).2.1 A B h' h0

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

Two further steps. First, a demand can be dropped. `all_quiet` needs a world without a massless quark and with a
difference between matter and antimatter. The determinants that say so are made of the entries of the tables by sums and
products, and they are not zero at one world with small whole numbers. So they are not zero at worlds as close as one
likes to any given world, and what a smooth number does there, it also does at the given world.

Second, with two Higgs fields, or with supersymmetry, a quark of the same kind counts three times as much in the
equations as one of the other kind, and with the same sign. Then the brackets give more. Turn the tables so that the
first one is diagonal. The brackets with growing powers of its square can be added with such weights that only one
column of the second square is left, and the bracket of two such columns stretches the second table in the directions of
the first. From there every direction follows, so nothing is steady.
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

/-- the square of the first table of the special world -/
private def specialP : Matrix (Fin 3) (Fin 3) GaussianInt := !![1, 0, 0; 0, 2, 0; 0, 0, 4]

/-- the square of the second table of the special world -/
private def specialQ : Matrix (Fin 3) (Fin 3) GaussianInt := !![1, 1, 1; 1, 2, ⟨1, -1⟩; 1, ⟨1, 1⟩, 3]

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

/-- the six steps, taken with the right weights, leave a single column -/
private theorem column_left {p : Fin 3 → ℝ} (hp : ∀ i, p i ≠ 0) (inj : Function.Injective p)
    {x y : Fin 3 → Fin 3 → ℝ} (hL : ∀ i j, x i j - x j i + (y i j - y j i) = 0)
    (hR : ∀ i j, p i * x i j - p j * x j i = 0) (h0 : ∑ i, ∑ j, 1 * x i j + ∑ i, ∑ j, 3 * y i j = 0)
    (h1 : ∑ i, ∑ j, p i * x i j + ∑ i, ∑ j, -p j * y i j = 0)
    (h2 : ∑ i, ∑ j, p i * p j * x i j + ∑ i, ∑ j, (-(p i * p j) - 4 * p j ^ 2) * y i j = 0)
    (h3 : ∑ i, ∑ j, p i ^ 2 * p j * x i j + ∑ i, ∑ j, (-(2 * p i * p j ^ 2) - 7 * p j ^ 3) * y i j = 0)
    (h4 : ∑ i, ∑ j, p i ^ 3 * p j * x i j +
      ∑ i, ∑ j, (-(p i ^ 2 * p j ^ 2) - 2 * p i * p j ^ 3 - 10 * p j ^ 4) * y i j = 0)
    (h5 : ∑ i, ∑ j, p i ^ 4 * p j * x i j +
      ∑ i, ∑ j, (-(p i ^ 3 * p j ^ 2) - p i ^ 2 * p j ^ 3 - 2 * p i * p j ^ 4 - 13 * p j ^ 5) * y i j = 0)
    (k : Fin 3) : 3 * (y 0 k + y 1 k + y 2 k) + y k k = 0 := by
  have n01 : p 0 - p 1 ≠ 0 := sub_ne_zero.2 (inj.ne (by decide))
  have n02 : p 0 - p 2 ≠ 0 := sub_ne_zero.2 (inj.ne (by decide))
  have n12 : p 1 - p 2 ≠ 0 := sub_ne_zero.2 (inj.ne (by decide))
  simp only [Fin.sum_univ_three] at h0 h1 h2 h3 h4 h5
  fin_cases k
  · refine (mul_eq_zero.1 (?_ : p 0 * (p 0 - p 1) ^ 2 * (p 0 - p 2) ^ 2 * _ = 0)).resolve_left
      (mul_ne_zero (mul_ne_zero (hp 0) (pow_ne_zero 2 n01)) (pow_ne_zero 2 n02))
    simp only [Fin.zero_eta]
    linear_combination (p 0 * p 1 ^ 2 * p 2 ^ 2) * h0 +
      (-p 1 * p 2 * (2 * p 0 * p 1 + 2 * p 0 * p 2 + p 1 * p 2)) * h1 +
      (p 0 * p 1 ^ 2 + 4 * p 0 * p 1 * p 2 + p 0 * p 2 ^ 2 + 2 * p 1 ^ 2 * p 2 + 2 * p 1 * p 2 ^ 2) * h2 +
      (-2 * p 0 * p 1 - 2 * p 0 * p 2 - p 1 ^ 2 - 4 * p 1 * p 2 - p 2 ^ 2) * h3 + (p 0 + 2 * p 1 + 2 * p 2) * h4 - h5 +
      (p 0 * p 1 * p 2 * (p 0 - p 1) * (2 * p 1 + p 2)) * hL 0 1 + (p 1 * p 2 ^ 2 * (p 0 - p 1)) * hR 0 1 +
      (p 0 * p 1 * p 2 * (p 0 - p 2) * (p 1 + 2 * p 2)) * hL 0 2 + (p 1 ^ 2 * p 2 * (p 0 - p 2)) * hR 0 2 +
      (p 1 * p 2 * (p 1 - p 2) * (p 0 * p 1 + p 0 * p 2 + p 1 * p 2)) * hL 1 2 +
      (p 0 * p 1 * p 2 * (p 1 - p 2)) * hR 1 2
  · refine (mul_eq_zero.1 (?_ : p 1 * (p 0 - p 1) ^ 2 * (p 1 - p 2) ^ 2 * _ = 0)).resolve_left
      (mul_ne_zero (mul_ne_zero (hp 1) (pow_ne_zero 2 n01)) (pow_ne_zero 2 n12))
    simp only [Fin.mk_one]
    linear_combination (p 0 ^ 2 * p 1 * p 2 ^ 2) * h0 +
      (-p 0 * p 2 * (2 * p 0 * p 1 + p 0 * p 2 + 2 * p 1 * p 2)) * h1 +
      (p 0 ^ 2 * p 1 + 2 * p 0 ^ 2 * p 2 + 4 * p 0 * p 1 * p 2 + 2 * p 0 * p 2 ^ 2 + p 1 * p 2 ^ 2) * h2 +
      (-p 0 ^ 2 - 2 * p 0 * p 1 - 4 * p 0 * p 2 - 2 * p 1 * p 2 - p 2 ^ 2) * h3 + (2 * p 0 + p 1 + 2 * p 2) * h4 - h5 +
      (p 0 * p 1 * p 2 * (p 0 - p 1) * (2 * p 0 + p 2)) * hL 0 1 + (p 0 * p 2 ^ 2 * (p 0 - p 1)) * hR 0 1 +
      (p 0 * p 2 * (p 0 - p 2) * (p 0 * p 1 + p 0 * p 2 + p 1 * p 2)) * hL 0 2 +
      (p 0 * p 1 * p 2 * (p 0 - p 2)) * hR 0 2 + (p 0 * p 1 * p 2 * (p 0 + 2 * p 2) * (p 1 - p 2)) * hL 1 2 +
      (p 0 ^ 2 * p 2 * (p 1 - p 2)) * hR 1 2
  · refine (mul_eq_zero.1 (?_ : p 2 * (p 0 - p 2) ^ 2 * (p 1 - p 2) ^ 2 * _ = 0)).resolve_left
      (mul_ne_zero (mul_ne_zero (hp 2) (pow_ne_zero 2 n02)) (pow_ne_zero 2 n12))
    simp only [Fin.reduceFinMk]
    linear_combination (p 0 ^ 2 * p 1 ^ 2 * p 2) * h0 +
      (-p 0 * p 1 * (p 0 * p 1 + 2 * p 0 * p 2 + 2 * p 1 * p 2)) * h1 +
      (2 * p 0 ^ 2 * p 1 + p 0 ^ 2 * p 2 + 2 * p 0 * p 1 ^ 2 + 4 * p 0 * p 1 * p 2 + p 1 ^ 2 * p 2) * h2 +
      (-p 0 ^ 2 - 4 * p 0 * p 1 - 2 * p 0 * p 2 - p 1 ^ 2 - 2 * p 1 * p 2) * h3 + (2 * p 0 + 2 * p 1 + p 2) * h4 - h5 +
      (p 0 * p 1 * (p 0 - p 1) * (p 0 * p 1 + p 0 * p 2 + p 1 * p 2)) * hL 0 1 +
      (p 0 * p 1 * p 2 * (p 0 - p 1)) * hR 0 1 + (p 0 * p 1 * p 2 * (p 0 - p 2) * (2 * p 0 + p 1)) * hL 0 2 +
      (p 0 * p 1 ^ 2 * (p 0 - p 2)) * hR 0 2 + (p 0 * p 1 * p 2 * (p 0 + 2 * p 1) * (p 1 - p 2)) * hL 1 2 +
      (p 0 ^ 2 * p 1 * (p 1 - p 2)) * hR 1 2

/-- a real-linear number of a table, split into the entries -/
private theorem by_entries (L : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] ℝ) {M Q : Matrix (Fin 3) (Fin 3) ℂ}
    {f : Fin 3 → Fin 3 → ℝ} (h : ∀ i j, M i j = (f i j : ℂ) * Q i j) :
    L M = ∑ i, ∑ j, f i j * L (single i j (Q i j)) := by
  conv_lhs => rw [matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : single i j (M i j) = f i j • single i j (Q i j) := by rw [smul_single, Complex.real_smul, h]
  rw [e, map_smul, smul_eq_mul]

/-- the entries of the six steps where the first table is diagonal -/
private theorem step_entries {p : Fin 3 → ℝ} (Q : Matrix (Fin 3) (Fin 3) ℂ) (k : Fin 6) (i j : Fin 3) :
    (steps k).1.eval (diagonal fun i => (p i : ℂ)) Q i j =
      ((![1, p i, p i * p j, p i ^ 2 * p j, p i ^ 3 * p j, p i ^ 4 * p j] k : ℝ) : ℂ) * Q i j ∧
    (steps k).2.eval (diagonal fun i => (p i : ℂ)) Q i j =
      ((![3, -p j, -(p i * p j) - 4 * p j ^ 2, -(2 * p i * p j ^ 2) - 7 * p j ^ 3,
        -(p i ^ 2 * p j ^ 2) - 2 * p i * p j ^ 3 - 10 * p j ^ 4,
        -(p i ^ 3 * p j ^ 2) - p i ^ 2 * p j ^ 3 - 2 * p i * p j ^ 4 - 13 * p j ^ 5] k : ℝ) : ℂ) * Q i j := by
  have int : ∀ n : ℤ, ((n : ℤ) : Matrix (Fin 3) (Fin 3) ℂ) = diagonal fun _ => (n : ℂ) := fun n =>
    (diagonal_intCast' n).symm
  fin_cases k <;>
  · simp only [steps, term, Word.eval, List.foldl, ite_true, Bool.false_eq_true, ite_false, int, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, cons_val_zero, cons_val_one, cons_val, diagonal_mul_diagonal, mul_diagonal,
      diagonal_mul, Matrix.add_apply]
    push_cast
    constructor <;> ring

private theorem real_diagonal_square {N : ℕ} (a : Fin N → ℝ) : diagonal (fun i => (a i : ℂ)) *
    (diagonal fun i => (a i : ℂ))ᴴ =
    diagonal fun i => ((a i ^ 2 : ℝ) : ℂ) := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]
  congr 1
  funext i
  simp [pow_two]

/-- where the first table is diagonal, the equations stay right along a move for each column of the second square -/
private theorem column_rests {m : ℕ} {W : Set (QuarkTables 3)} {F : QuarkTables 3 → Fin m → ℝ} (hF : QuarkEquations W F)
    (r0 : WordRests W F (term 1 [], term 0 [])) (r1 : WordRests W F (term 0 [], term 1 []))
    (rG : WordRests W F (.add (term 3 [true]) (term 1 [false]), .add (term 1 [true]) (term 3 [false])))
    {a : Fin 3 → ℝ} (ha : ∀ i, a i ≠ 0) (inj : Function.Injective fun i => a i ^ 2) {B : Matrix (Fin 3) (Fin 3) ℂ}
    (h : tablePoint (diagonal fun i => (a i : ℂ)) B ∈ W) (h0 : F (tablePoint (diagonal fun i => (a i : ℂ)) B) = 0)
    (k : Fin 3) : fderiv ℝ F (tablePoint (diagonal fun i => (a i : ℂ)) B)
      (tablePoint 0 ((3 + single k k 1) * (B * Bᴴ) * single k k 1 * B)) = 0 := by
  obtain ⟨A, hA⟩ : ∃ A, A = diagonal fun i => (a i : ℂ) := ⟨_, rfl⟩
  have hP : A * Aᴴ = diagonal fun i => ((a i ^ 2 : ℝ) : ℂ) := by rw [hA, real_diagonal_square]
  rw [← hA] at h h0 ⊢
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = B * Bᴴ := ⟨_, rfl⟩
  have hQ' : Qᴴ = Q := by rw [hQ, self_adjoint_square]
  rw [← hQ]
  obtain ⟨D, hD⟩ : ∃ D, D = fderiv ℝ F (tablePoint A B) := ⟨_, rfl⟩
  rw [← hD]
  funext i₀
  obtain ⟨L₁, hL₁⟩ : ∃ L : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] ℝ, ∀ M, L M = D (tablePoint (M * A) 0) i₀ :=
    ⟨{ toFun := fun M => D (tablePoint (M * A) 0) i₀
       map_add' := fun M M' => by
        rw [Matrix.add_mul, ← add_zero (0 : Matrix (Fin 3) (Fin 3) ℂ), point_add, add_zero, map_add, Pi.add_apply]
       map_smul' := fun c M => by
        rw [Matrix.smul_mul, ← smul_zero c, point_smul, smul_zero, map_smul, Pi.smul_apply, RingHom.id_apply] },
      fun _ => rfl⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] ℝ, ∀ M, L M = D (tablePoint 0 (M * B)) i₀ :=
    ⟨{ toFun := fun M => D (tablePoint 0 (M * B)) i₀
       map_add' := fun M M' => by
        rw [Matrix.add_mul, ← add_zero (0 : Matrix (Fin 3) (Fin 3) ℂ), point_add, add_zero, map_add, Pi.add_apply]
       map_smul' := fun c M => by
        rw [Matrix.smul_mul, ← smul_zero c, point_smul, smul_zero, map_smul, Pi.smul_apply, RingHom.id_apply] },
      fun _ => rfl⟩
  have both : ∀ M M' : Matrix (Fin 3) (Fin 3) ℂ, D (tablePoint (M * A) (M' * B)) = 0 → L₁ M + L₂ M' = 0 := by
    intro M M' h1
    rw [hL₁, hL₂, ← Pi.add_apply, ← map_add, ← point_add, add_zero, zero_add, h1, Pi.zero_apply]
  -- the turnings
  have anti : ∀ i j, (single i j (Q i j) - single j i (Q j i))ᴴ = -(single i j (Q i j) - single j i (Q j i)) := by
    intro i j
    have h1 : ∀ i j, star (Q i j) = Q j i := fun i j => by rw [← conjTranspose_apply, hQ']
    rw [conjTranspose_sub, conjTranspose_single, conjTranspose_single, h1, h1, neg_sub]
  have tL : ∀ i j, L₁ (single i j (Q i j)) - L₁ (single j i (Q j i)) +
      (L₂ (single i j (Q i j)) - L₂ (single j i (Q j i))) = 0 := by
    intro i j
    rw [← map_sub, ← map_sub]
    refine both _ _ ?_
    have h1 := turning_rests hF h h0 (anti i j) (Z' := 0) (Z'' := 0) (by simp) (by simp)
    rw [Matrix.mul_zero, Matrix.mul_zero, add_zero, add_zero, ← hD] at h1
    exact h1
  have tR : ∀ i j, a i ^ 2 * L₁ (single i j (Q i j)) - a j ^ 2 * L₁ (single j i (Q j i)) = 0 := by
    intro i j
    have h1 := turning_rests hF h h0 (Z := 0) (Z' := Aᴴ * (single i j (Q i j) - single j i (Q j i)) * A) (Z'' := 0)
      (by simp) (by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, anti, Matrix.neg_mul, Matrix.mul_neg,
          Matrix.mul_assoc]) (by simp)
    rw [Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, zero_add, zero_add, ← hD, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hP] at h1
    have e : diagonal (fun i => ((a i ^ 2 : ℝ) : ℂ)) * (single i j (Q i j) - single j i (Q j i)) =
        (a i ^ 2) • single i j (Q i j) - (a j ^ 2) • single j i (Q j i) := by
      have one : ∀ i j c, diagonal (fun i => ((a i ^ 2 : ℝ) : ℂ)) * single i j c = (a i ^ 2) • single i j c := by
        intro i j c
        ext r s
        rw [diagonal_mul, Matrix.smul_apply, Complex.real_smul, single_apply]
        split_ifs with h2
        · rw [h2.1]
        · rw [mul_zero, mul_zero]
      rw [Matrix.mul_sub, one, one]
    rw [e] at h1
    have h2 : L₁ ((a i ^ 2) • single i j (Q i j) - (a j ^ 2) • single j i (Q j i)) = 0 := by
      rw [hL₁, h1, Pi.zero_apply]
    rwa [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
  -- the steps
  have st : ∀ k : Fin 6, _ := fun k => both _ _ (by
    have h1 := (steps_rest hF r0 r1 rG).2 k A B h h0
    rw [hP, ← hQ, ← hD] at h1
    exact h1)
  have sums : ∀ k : Fin 6, _ := fun k => by
    have h1 := st k
    rw [by_entries L₁ fun i j => (step_entries Q k i j).1, by_entries L₂ fun i j => (step_entries Q k i j).2] at h1
    exact h1
  have h1 := column_left (p := fun i => a i ^ 2) (fun i => pow_ne_zero 2 (ha i)) inj tL tR (sums 0) (sums 1) (sums 2)
    (sums 3) (sums 4) (sums 5) k
  have h2 : L₂ ((3 + single k k 1) * Q * single k k 1) = 0 := by
    rw [by_entries L₂ (Q := Q) (f := fun i j => if j = k then (if i = k then 4 else 3) else 0)]
    · refine Eq.trans ?_ h1
      fin_cases k <;> simp [Fin.sum_univ_three] <;> ring
    · intro i j
      have h3 : (3 : Matrix (Fin 3) (Fin 3) ℂ) = diagonal fun _ => 3 := by
        rw [← Matrix.diagonal_ofNat']
        rfl
      rw [← diagonal_single, h3, diagonal_add, mul_diagonal, diagonal_mul]
      by_cases hj : j = k
      · by_cases hi : i = k
        · subst hi hj
          norm_num
        · subst hj
          simp [hi]
      · simp [hj]
  rw [hL₂] at h2
  exact h2

/-- the change of the equations if the tables `A` and `B` change by `X A` and `Y B` -/
private def leftChange {N m : ℕ} (D : QuarkTables N →L[ℝ] Fin m → ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Fin m → ℝ where
  toFun p := D (tablePoint (p.1 * A) (p.2 * B))
  map_add' p q := by rw [Prod.fst_add, Prod.snd_add, Matrix.add_mul, Matrix.add_mul, point_add, map_add]
  map_smul' c p := by
    rw [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Matrix.smul_mul, point_smul, map_smul, RingHom.id_apply]

/-- next to a diagonal table with different sizes every change is made of two turnings and a change of the sizes -/
private theorem split_change {N : ℕ} {a : Fin N → ℝ} (ha : ∀ i, a i ≠ 0) (inj : Function.Injective fun i => a i ^ 2)
    (M : Matrix (Fin N) (Fin N) ℂ) : ∃ (Z Z' : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℝ), Zᴴ = -Z ∧ Z'ᴴ = -Z' ∧
      M = Z * diagonal (fun i => (a i : ℂ)) + diagonal (fun i => (a i : ℂ)) * Z' + diagonal fun i => (d i : ℂ) := by
  have ha' : ∀ i, (a i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (ha i)
  have hn : ∀ i j, i ≠ j → (a i : ℂ) ^ 2 - (a j : ℂ) ^ 2 ≠ 0 := fun i j hij h0 =>
    hij (inj (Complex.ofReal_injective (by push_cast; exact sub_eq_zero.1 h0)))
  refine ⟨of fun i j => (-(a j * M i j) - a i * star (M j i)) / ((a i : ℂ) ^ 2 - (a j : ℂ) ^ 2),
    (of fun i j => (a j * star (M j i) + a i * M i j) / ((a i : ℂ) ^ 2 - (a j : ℂ) ^ 2)) +
      diagonal fun i => ((M i i).im : ℂ) * Complex.I / a i, fun i => (M i i).re, ?_, ?_, ?_⟩
  · ext i j
    simp only [conjTranspose_apply, of_apply, Matrix.neg_apply, star_div₀, star_sub, star_neg, star_mul', star_pow,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    rw [← neg_sub ((a i : ℂ) ^ 2), div_neg, neg_inj]
    congr 1
    ring
  · ext i j
    rw [conjTranspose_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.add_apply, star_add, neg_add]
    congr 1
    · simp only [of_apply, star_div₀, star_sub, star_add, star_mul', star_pow, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_conj]
      rw [← neg_sub ((a i : ℂ) ^ 2), div_neg, neg_inj]
      congr 1
      ring
    · rcases eq_or_ne i j with rfl | hij
      · simp [neg_div]
      · rw [diagonal_apply_ne _ hij, diagonal_apply_ne _ hij.symm, star_zero, neg_zero]
  · ext i j
    rw [Matrix.add_apply, Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.add_apply, of_apply, of_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp only [sub_self, div_zero, zero_mul, zero_add, diagonal_apply_eq]
      rw [mul_div_cancel₀ _ (ha' i), add_comm]
      exact (Complex.re_add_im _).symm
    · rw [diagonal_apply_ne _ hij, diagonal_apply_ne _ hij, add_zero, add_zero]
      have := hn i j hij
      field_simp
      ring

/-- the sizes of a diagonal first table and the second table -/
private def slicePoint (a : Fin 3 → ℝ) (B : Matrix (Fin 3) (Fin 3) ℂ) : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℂ) := (a, B)

/-- the worlds in which the first table is diagonal and real -/
private noncomputable def slice : ((Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℂ)) →L[ℝ] QuarkTables 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => tablePoint (diagonal fun i => (p.1 i : ℂ)) (of p.2)
      map_add' := fun p q => by
        rw [← point_add, diagonal_add]
        congr 2
        funext i
        rw [Prod.fst_add, Pi.add_apply, Complex.ofReal_add]
      map_smul' := fun c p => by
        rw [RingHom.id_apply, ← point_smul, ← diagonal_smul]
        congr 2
        funext i
        rw [Prod.smul_fst, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul] }

/-- the move for one column of the second square -/
private def columnField (k : Fin 3) (p : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℂ)) : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℂ) :=
  slicePoint 0 ((3 + single k k 1) * (of p.2 * (of p.2)ᴴ) * single k k 1 * of p.2)

private theorem smooth_column (k : Fin 3) : ContDiff ℝ 1 (columnField k) := by
  have b : ∀ i j, AnalyticOnNhd ℝ (fun p : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℂ) => of p.2 i j) Set.univ := fun i j p _ =>
    (((ContinuousLinearMap.proj j : (Fin 3 → ℂ) →L[ℝ] ℂ).comp
      (ContinuousLinearMap.proj i : (Fin 3 → Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ))).comp
        (ContinuousLinearMap.snd ℝ _ _)).analyticAt p
  have c : ∀ (M : Matrix (Fin 3) (Fin 3) ℂ) i j,
      AnalyticOnNhd ℝ (fun _ : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℂ) => M i j) Set.univ := fun _ _ _ => analyticOnNhd_const
  have h := analytic_mul (analytic_mul (analytic_mul (c (3 + single k k 1)) (analytic_mul b (analytic_adjoint b)))
    (c (single k k 1))) b
  exact AnalyticOnNhd.contDiff fun p _ =>
    analyticAt_const.prod (AnalyticAt.pi fun i => AnalyticAt.pi fun j => h i j p trivial)

/-- how one column's move changes along another column's move -/
private theorem column_changes (k l : Fin 3) (a : Fin 3 → ℝ) (B : Matrix (Fin 3) (Fin 3) ℂ) :
    HasDerivAt (fun t : ℝ => columnField k (slicePoint a B + t • columnField l (slicePoint a B)))
      (slicePoint 0 ((3 + single k k 1) * ((3 + single l l 1) * (B * Bᴴ) * single l l 1 * (B * Bᴴ) +
        B * Bᴴ * single l l 1 * (B * Bᴴ) * (3 + single l l 1)) * single k k 1 * B +
          (3 + single k k 1) * (B * Bᴴ) * single k k 1 * ((3 + single l l 1) * (B * Bᴴ) * single l l 1 * B))) 0 := by
  have cst : ∀ (X : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3),
      HasDerivAt (fun _ : ℝ => X i j) ((0 : Matrix (Fin 3) (Fin 3) ℂ) i j) 0 := fun X i j => hasDerivAt_const _ _
  have hG := straight_line B ((3 + single l l 1) * (B * Bᴴ) * single l l 1 * B)
  have e1 := entries_mul (entries_mul (entries_mul (cst (3 + single k k 1)) (entries_mul hG (entries_adjoint hG)))
    (cst (single k k 1))) hG
  have h3 : (3 + single l l 1 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ = 3 + single l l 1 := by
    rw [conjTranspose_add, conjTranspose_single, star_one, conjTranspose_ofNat]
  refine HasDerivAt.congr_deriv ((hasDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ)).prodMk
    (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => e1 i j)) ?_
  refine congrArg (slicePoint 0) ?_
  simp only [zero_smul, add_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add, conjTranspose_mul, h3,
    conjTranspose_single, star_one, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- two column moves, one after the other and in the reverse order: what is left -/
private theorem column_bracket {S : Type*} [Ring S] (e f B C : S) (hef : e * f = 0) (hfe : f * e = 0) :
    ((3 + f) * ((3 + e) * (B * C) * e * (B * C) + B * C * e * (B * C) * (3 + e)) * f * B +
        (3 + f) * (B * C) * f * ((3 + e) * (B * C) * e * B)) -
      ((3 + e) * ((3 + f) * (B * C) * f * (B * C) + B * C * f * (B * C) * (3 + f)) * e * B +
        (3 + e) * (B * C) * e * ((3 + f) * (B * C) * f * B)) =
      (B * C * (9 * (e * (B * C) * f - f * (B * C) * e)) +
        6 * (f * (B * C) * e * (B * C) * f - e * (B * C) * f * (B * C) * e)) * B := by
  linear_combination (norm := noncomm_ring) (hfe * (B * C * e * (B * C) * f) + (3 + f) * (B * C * e * (B * C)) * hef +
    (3 + f) * (B * C) * hfe * (B * C * e)) * B - (hef * (B * C * f * (B * C) * e) +
      (3 + e) * (B * C * f * (B * C)) * hfe + (3 + e) * (B * C) * hef * (B * C * f)) * B

/-- where the first table is diagonal and every quark of one kind meets every other in the second square, the equations
stay right along every stretching of the second table in the directions of the first -/
private theorem stretch_rests {m : ℕ} {W : Set (QuarkTables 3)} {F : QuarkTables 3 → Fin m → ℝ}
    (hF : QuarkEquations W F)
    (r0 : WordRests W F (term 1 [], term 0 [])) (r1 : WordRests W F (term 0 [], term 1 []))
    (rG : WordRests W F (.add (term 3 [true]) (term 1 [false]), .add (term 1 [true]) (term 3 [false])))
    {a : Fin 3 → ℝ} (ha : ∀ i, a i ≠ 0) (inj : Function.Injective fun i => a i ^ 2) {B : Matrix (Fin 3) (Fin 3) ℂ}
    (h : tablePoint (diagonal fun i => (a i : ℂ)) B ∈ W) (h0 : F (tablePoint (diagonal fun i => (a i : ℂ)) B) = 0)
    (hQ : ∀ i j, i ≠ j → (B * Bᴴ) i j ≠ 0) (d : Fin 3 → ℝ) :
    fderiv ℝ F (tablePoint (diagonal fun i => (a i : ℂ)) B) (tablePoint 0 (diagonal (fun i => (d i : ℂ)) * B)) = 0 := by
  -- the equations on the slice
  obtain ⟨O, hO⟩ : ∃ O : Set ((Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℂ)),
      O = {p | slice p ∈ W ∧ (∀ i, p.1 i ≠ 0) ∧ ∀ i j, i ≠ j → p.1 i ^ 2 ≠ p.1 j ^ 2} := ⟨_, rfl⟩
  have openO : IsOpen O := by
    have o1 : IsOpen {p : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℂ) | ∀ i, p.1 i ≠ 0} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (by fun_prop) continuous_const
    have o2 : IsOpen {p : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℂ) | ∀ i j, i ≠ j → p.1 i ^ 2 ≠ p.1 j ^ 2} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
        isOpen_ne_fun (by fun_prop) (by fun_prop)
    rw [hO]
    exact (hF.worlds_open.preimage slice.continuous).inter (o1.inter o2)
  have mem : ∀ {a B}, slicePoint a B ∈ O → tablePoint (diagonal fun i => (a i : ℂ)) B ∈ W ∧ (∀ i, a i ≠ 0) ∧
      Function.Injective fun i => a i ^ 2 := by
    intro a B hp
    rw [hO] at hp
    refine ⟨hp.1, hp.2.1, fun i j hij => ?_⟩
    by_contra hne
    exact hp.2.2 i j hne hij
  have smooth : ContDiffOn ℝ 2 (F ∘ slice) O :=
    hF.smooth.comp slice.contDiff.contDiffOn fun p hp => (mem (a := p.1) (B := of p.2) hp).1
  have chain : ∀ {a B}, slicePoint a B ∈ O → ∀ e N, fderiv ℝ (F ∘ slice) (slicePoint a B) (slicePoint e N) =
      fderiv ℝ F (tablePoint (diagonal fun i => (a i : ℂ)) B) (tablePoint (diagonal fun i => (e i : ℂ)) N) := by
    intro a B hp e N
    have h1 := ((hF.differentiableAt (mem hp).1).hasFDerivAt.comp (slicePoint a B) slice.hasFDerivAt).fderiv
    rw [h1]
    rfl
  have onto : ∀ {a B}, slicePoint a B ∈ O → F (tablePoint (diagonal fun i => (a i : ℂ)) B) = 0 →
      Function.Surjective (fderiv ℝ (F ∘ slice) (slicePoint a B)) := by
    intro a B hp hp0 w
    obtain ⟨v, hv⟩ := hF.independent _ (mem hp).1 hp0 w
    obtain ⟨M, N, rfl⟩ : ∃ M N, v = tablePoint M N := ⟨v.1, v.2, rfl⟩
    obtain ⟨Z, Z', e, hZ, hZ', hv1⟩ := split_change (mem hp).2.1 (mem hp).2.2 M
    have h1 := turning_rests hF (mem hp).1 hp0 hZ hZ' (Z'' := 0) (by simp)
    have h2 : tablePoint M N = tablePoint (Z * diagonal (fun i => (a i : ℂ)) + diagonal (fun i => (a i : ℂ)) * Z')
        (Z * B + B * 0) + tablePoint (diagonal fun i => (e i : ℂ)) (N - Z * B) := by
      rw [← point_add, ← hv1, Matrix.mul_zero, add_zero, add_sub_cancel]
    refine ⟨slicePoint e (N - Z * B), ?_⟩
    rw [chain hp, ← hv, h2, map_add, h1, zero_add]
  have zero : (diagonal fun i => (((0 : Fin 3 → ℝ) i : ℝ) : ℂ)) = 0 := by simp
  have quiet : ∀ k, ∀ {a B}, slicePoint a B ∈ O → F (tablePoint (diagonal fun i => (a i : ℂ)) B) = 0 →
      fderiv ℝ (F ∘ slice) (slicePoint a B) (columnField k (slicePoint a B)) = 0 := by
    intro k a B hp hp0
    rw [columnField, chain hp, zero]
    exact column_rests hF r0 r1 rG (mem hp).2.1 (mem hp).2.2 (mem hp).1 hp0 k
  have hmem : slicePoint a B ∈ O := by
    rw [hO]
    exact ⟨h, ha, fun i j hij h1 => hij (inj h1)⟩
  -- two columns
  obtain ⟨L, hL⟩ : ∃ L : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] Fin m → ℝ, ∀ M, L M =
      fderiv ℝ F (tablePoint (diagonal fun i => (a i : ℂ)) B) (tablePoint 0 (M * B)) :=
    ⟨(leftChange (fderiv ℝ F (tablePoint (diagonal fun i => (a i : ℂ)) B)) 0 B).comp (LinearMap.inr ℝ _ _), fun M => by
      change fderiv ℝ F (tablePoint (diagonal fun i => (a i : ℂ)) B) (tablePoint (0 * 0) (M * B)) = _
      rw [Matrix.zero_mul]⟩
  have right : ∀ K : Matrix (Fin 3) (Fin 3) ℂ, Kᴴ = -K → L (B * Bᴴ * K) = 0 := by
    intro K hK
    have h1 := turning_rests hF h h0 (Z := 0) (Z' := 0) (Z'' := Bᴴ * K * B) (by simp) (by simp) (by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hK, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.mul_assoc])
    rw [Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, zero_add, zero_add] at h1
    rw [hL, ← h1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have two : ∀ k l, L (single l l 1) = L (single k k 1) := by
    intro k l
    rcases eq_or_ne k l with rfl | hkl
    · rfl
    have h1 := bracket_rests openO smooth (fun p hp hp0 => onto (a := p.1) (B := of p.2) hp hp0) (smooth_column l)
      (smooth_column k) (fun p hp hp0 => quiet l (a := p.1) (B := of p.2) hp hp0)
      (fun p hp hp0 => quiet k (a := p.1) (B := of p.2) hp hp0) hmem h0 (column_changes l k a B)
      (column_changes k l a B)
    have h2 : ∀ M M' : Matrix (Fin 3) (Fin 3) ℂ, slicePoint 0 M - slicePoint 0 M' = slicePoint 0 (M - M') := fun M M' =>
      Prod.ext (sub_zero _) rfl
    rw [h2, column_bracket _ _ _ _ (single_mul_single_of_ne _ _ _ _ hkl _) (single_mul_single_of_ne _ _ _ _ hkl.symm _),
      chain hmem, zero, ← hL, map_add] at h1
    obtain ⟨Q, hQ'⟩ : ∃ Q, Q = B * Bᴴ := ⟨_, rfl⟩
    have hQs : Qᴴ = Q := by rw [hQ', self_adjoint_square]
    have six : ∀ M : Matrix (Fin 3) (Fin 3) ℂ, 6 * M = (6 : ℝ) • M := fun M => by
      have h3 : ((6 : ℕ) : Matrix (Fin 3) (Fin 3) ℂ) * M = ((6 : ℕ) : ℝ) • M := by
        rw [← nsmul_eq_mul, Nat.cast_smul_eq_nsmul]
      simpa only [Nat.cast_ofNat] using h3
    have h4 : Q l k * Q k l = ((Complex.normSq (Q k l) : ℝ) : ℂ) := by
      rw [← hQs, conjTranspose_apply, hQs, Complex.star_def, Complex.normSq_eq_conj_mul_self]
    have h5 : single l l 1 * Q * single k k 1 * Q * single l l 1 - single k k 1 * Q * single l l 1 * Q * single k k 1 =
        Complex.normSq (Q k l) • (single l l (1 : ℂ) - single k k 1) := by
      rw [single_mul_mul_single, single_mul_mul_single, single_mul_mul_single, single_mul_mul_single, one_mul, one_mul,
        mul_one, mul_one, mul_one, mul_one, mul_comm (Q k l), h4, smul_sub, smul_single, smul_single, Complex.real_smul,
        mul_one]
    rw [← hQ'] at h1
    have anti : (9 * (single k k 1 * Q * single l l 1 - single l l 1 * Q * single k k 1) : Matrix (Fin 3) (Fin 3) ℂ)ᴴ =
        -(9 * (single k k 1 * Q * single l l 1 - single l l 1 * Q * single k k 1)) := by
      have h6 : (9 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ = 9 := conjTranspose_ofNat 9
      simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_single, star_one, hQs, h6]
      noncomm_ring
    have h6 := right _ anti
    rw [← hQ'] at h6
    rw [h6, zero_add, six, h5, map_smul, map_smul, map_sub] at h1
    have h7 := (smul_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left (by norm_num))).resolve_left
      (mt Complex.normSq_eq_zero.1 (by rw [hQ']; exact hQ k l hkl))
    exact sub_eq_zero.1 h7
  have one : L 1 = 0 := by
    have h1 := r1 _ B h h0
    simp only [term, Word.eval, List.foldl, Int.cast_zero, Int.cast_one, Matrix.zero_mul] at h1
    rw [hL, h1]
  have all : ∀ k, L (single k k 1) = 0 := by
    intro k
    rw [← Matrix.sum_single_one, map_sum, Finset.sum_congr rfl fun i _ => two k i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin] at one
    exact (smul_eq_zero.1 one).resolve_left (by norm_num)
  have h1 : diagonal (fun i => (d i : ℂ)) = ∑ i, d i • single i i (1 : ℂ) := by
    rw [← Matrix.sum_single_eq_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_single, Complex.real_smul, mul_one]
  rw [← hL, h1, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, all, smul_zero]

/-- equations between masses and mixings, read in other names for the worlds -/
private theorem renamed_equations {N m : ℕ} {W : Set (QuarkTables N)} {F : QuarkTables N → Fin m → ℝ}
    (hF : QuarkEquations W F)
    (g g' : QuarkTables N →L[ℝ] QuarkTables N) (hg : ∀ x, g (g' x) = x)
    (ht : ∀ A B U V V' : Matrix (Fin N) (Fin N) ℂ, U * Uᴴ = 1 → V * Vᴴ = 1 → V' * V'ᴴ = 1 →
      ∃ U₁ V₁ V₁' : Matrix (Fin N) (Fin N) ℂ, U₁ * U₁ᴴ = 1 ∧ V₁ * V₁ᴴ = 1 ∧ V₁' * V₁'ᴴ = 1 ∧
        g (tablePoint (U * A * V) (U * B * V')) =
          tablePoint (U₁ * of (g (tablePoint A B)).1 * V₁) (U₁ * of (g (tablePoint A B)).2 * V₁')) :
    QuarkEquations (g ⁻¹' W) (F ∘ g) ∧
      ∀ x ∈ g ⁻¹' W, ∀ v, fderiv ℝ (F ∘ g) x v = fderiv ℝ F (g x) (g v) := by
  have chain : ∀ x ∈ g ⁻¹' W, ∀ v, fderiv ℝ (F ∘ g) x v = fderiv ℝ F (g x) (g v) := fun x hx v => by
    rw [((hF.differentiableAt hx).hasFDerivAt.comp x g.hasFDerivAt).fderiv]
    rfl
  refine ⟨⟨hF.worlds_open.preimage g.continuous, hF.smooth.comp g.contDiff.contDiffOn fun _ h => h, fun x hx h0 w => ?_,
    fun A B U V V' hU hV hV' h h' h0 => ?_⟩, chain⟩
  · obtain ⟨v, hv⟩ := hF.independent _ hx h0 w
    exact ⟨g' v, by rw [chain x hx, hg, hv]⟩
  · obtain ⟨U₁, V₁, V₁', hU₁, hV₁, hV₁', e⟩ := ht A B U V V' hU hV hV'
    change F (g _) = 0
    rw [e]
    exact hF.turned _ _ U₁ V₁ V₁' hU₁ hV₁ hV₁' h (by rw [← e]; exact h') h0

/-- other directions for the left-handed pairs and for the right-handed quarks of the first kind -/
private noncomputable def turnMap {N : ℕ} (U V : Matrix (Fin N) (Fin N) ℂ) : QuarkTables N →L[ℝ] QuarkTables N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => tablePoint (U * of p.1 * V) (U * of p.2)
      map_add' := fun p q => by
        rw [← point_add, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.mul_add]
        rfl
      map_smul' := fun c p => by
        rw [RingHom.id_apply, ← point_smul, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_smul]
        rfl }

private theorem turnMap_point {N : ℕ} (U V A B : Matrix (Fin N) (Fin N) ℂ) :
    turnMap U V (tablePoint A B) = tablePoint (U * A * V) (U * B) := rfl

/-- the two kinds of quarks change places -/
private noncomputable def swapMap {N : ℕ} : QuarkTables N →L[ℝ] QuarkTables N :=
  (ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _)

private theorem swapMap_point {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) : swapMap (tablePoint A B) = tablePoint B A :=
    rfl

private theorem turned_equations {N m : ℕ} {W : Set (QuarkTables N)} {F : QuarkTables N → Fin m → ℝ}
    (hF : QuarkEquations W F)
    {U V : Matrix (Fin N) (Fin N) ℂ} (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1) :
    QuarkEquations (turnMap U V ⁻¹' W) (F ∘ turnMap U V) ∧
      ∀ x ∈ turnMap U V ⁻¹' W, ∀ v, fderiv ℝ (F ∘ turnMap U V) x v = fderiv ℝ F (turnMap U V x) (turnMap U V v) := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  have hV' : Vᴴ * V = 1 := mul_eq_one_comm.1 hV
  have unit : ∀ {S T : Matrix (Fin N) (Fin N) ℂ}, S * Sᴴ = 1 → Sᴴ * S = 1 → T * Tᴴ = 1 →
      S * T * Sᴴ * (S * T * Sᴴ)ᴴ = 1 := by
    intro S T hS hS' hT
    calc S * T * Sᴴ * (S * T * Sᴴ)ᴴ = S * (T * (Sᴴ * S) * Tᴴ) * Sᴴ := by
          rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS', Matrix.mul_one, hT, Matrix.mul_one, hS]
  refine renamed_equations hF _ (turnMap Uᴴ Vᴴ) (fun x => ?_) fun A B U₁ V₁ V₁' hU₁ hV₁ hV₁' =>
    ⟨U * U₁ * Uᴴ, Vᴴ * V₁ * V, V₁', unit hU hU' hU₁, ?_, hV₁', ?_⟩
  · obtain ⟨A, B, rfl⟩ : ∃ A B, x = tablePoint A B := ⟨x.1, x.2, rfl⟩
    rw [turnMap_point, turnMap_point, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_assoc, hV', Matrix.mul_one]
  · have h1 := unit (S := Vᴴ) (T := V₁) (by rw [conjTranspose_conjTranspose, hV'])
      (by rw [conjTranspose_conjTranspose, hV]) hV₁
    rwa [conjTranspose_conjTranspose] at h1
  · rw [turnMap_point, turnMap_point]
    congr 1
    · calc U * (U₁ * A * V₁) * V = U * U₁ * (Uᴴ * U * A * (V * Vᴴ)) * V₁ * V := by
            rw [hU', hV, Matrix.one_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = U * U₁ * Uᴴ * (U * A * V) * (Vᴴ * V₁ * V) := by simp only [Matrix.mul_assoc]
    · calc U * (U₁ * B * V₁') = U * U₁ * (Uᴴ * U * B) * V₁' := by
            rw [hU', Matrix.one_mul]
            simp only [Matrix.mul_assoc]
        _ = U * U₁ * Uᴴ * (U * B) * V₁' := by simp only [Matrix.mul_assoc]

private theorem swapped_equations {N m : ℕ} {W : Set (QuarkTables N)} {F : QuarkTables N → Fin m → ℝ}
    (hF : QuarkEquations W F) :
    QuarkEquations (swapMap ⁻¹' W) (F ∘ swapMap) ∧
      ∀ x ∈ swapMap ⁻¹' W, ∀ v, fderiv ℝ (F ∘ swapMap) x v = fderiv ℝ F (swapMap x) (swapMap v) :=
  renamed_equations hF _ swapMap (fun _ => rfl) fun _ _ U V V' hU hV hV' => ⟨U, V', V, hU, hV', hV, rfl⟩

/-- the words of a move in other directions -/
private theorem turned_words {N m : ℕ} {W : Set (QuarkTables N)} {F : QuarkTables N → Fin m → ℝ}
    (hF : QuarkEquations W F)
    {U V : Matrix (Fin N) (Fin N) ℂ} (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1) {w : Word × Word} (hw : WordRests W F w) :
    WordRests (turnMap U V ⁻¹' W) (F ∘ turnMap U V) w := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  intro A B h h0
  rw [(turned_equations hF hU hV).2 _ h, turnMap_point, turnMap_point]
  refine Eq.trans ?_ (hw _ _ h h0)
  let φ : Matrix (Fin N) (Fin N) ℂ →+* Matrix (Fin N) (Fin N) ℂ :=
    { toFun := fun M => U * M * Uᴴ
      map_one' := by rw [Matrix.mul_one, hU]
      map_mul' := fun M M' => by
        calc U * (M * M') * Uᴴ = U * M * 1 * M' * Uᴴ := by
              rw [Matrix.mul_one]
              simp only [Matrix.mul_assoc]
          _ = U * M * Uᴴ * (U * M' * Uᴴ) := by
              rw [← hU']
              simp only [Matrix.mul_assoc]
      map_zero' := by rw [Matrix.mul_zero, Matrix.zero_mul]
      map_add' := fun M M' => by rw [Matrix.mul_add, Matrix.add_mul] }
  have hφ : ∀ M, φ M = U * M * Uᴴ := fun _ => rfl
  have e1 : U * A * V * (U * A * V)ᴴ = φ (A * Aᴴ) := by
    calc U * A * V * (U * A * V)ᴴ = U * A * (V * Vᴴ) * Aᴴ * Uᴴ := by
          rw [conjTranspose_mul, conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = φ (A * Aᴴ) := by
          rw [hV, Matrix.mul_one, hφ]
          simp only [Matrix.mul_assoc]
  have e2 : U * B * (U * B)ᴴ = φ (B * Bᴴ) := by
    rw [conjTranspose_mul, hφ]
    simp only [Matrix.mul_assoc]
  have e3 : ∀ M M' : Matrix (Fin N) (Fin N) ℂ, φ M * (U * M') = U * (M * M') := by
    intro M M'
    calc φ M * (U * M') = U * M * (Uᴴ * U) * M' := by
          rw [hφ]
          simp only [Matrix.mul_assoc]
      _ = U * (M * M') := by
          rw [hU', Matrix.mul_one, Matrix.mul_assoc]
  change _ = fderiv ℝ F (tablePoint (U * A * V) (U * B)) (tablePoint
    (w.1.eval (U * A * V * (U * A * V)ᴴ) (U * B * (U * B)ᴴ) * (U * A * V))
    (w.2.eval (U * A * V * (U * A * V)ᴴ) (U * B * (U * B)ᴴ) * (U * B)))
  rw [e1, e2, ← Word.eval_map, ← Word.eval_map, e3, ← Matrix.mul_assoc (φ _), e3]

/-- the words of a move if the two kinds of quarks change places -/
private theorem swapped_words {N m : ℕ} {W : Set (QuarkTables N)} {F : QuarkTables N → Fin m → ℝ}
    (hF : QuarkEquations W F)
    {w w' : Word × Word} (hw : WordRests W F w)
    (h1 : ∀ P Q : Matrix (Fin N) (Fin N) ℂ, w'.1.eval P Q = w.2.eval Q P)
    (h2 : ∀ P Q : Matrix (Fin N) (Fin N) ℂ, w'.2.eval P Q = w.1.eval Q P) :
    WordRests (swapMap ⁻¹' W) (F ∘ swapMap) w' := by
  intro A B h h0
  rw [(swapped_equations hF).2 _ h, swapMap_point, swapMap_point, h1, h2]
  exact hw B A h h0

/-- where the two squares do not commute, the second one has no zero beside the diagonal -/
private theorem no_zeros {S : Matrix (Fin 3) (Fin 3) ℂ} {k : Fin 3 → ℝ} (hS : Sᴴ = S)
    (h : (S * diagonal (fun i => (k i : ℂ)) - diagonal (fun i => (k i : ℂ)) * S).det ≠ 0) (i j : Fin 3) (hij : i ≠ j) :
    S i j ≠ 0 := by
  have e : (S * diagonal (fun i => (k i : ℂ)) - diagonal (fun i => (k i : ℂ)) * S).det =
      (k 1 - k 0) * (k 2 - k 1) * (k 0 - k 2) * (S 0 1 * S 1 2 * S 2 0 - S 0 2 * S 1 0 * S 2 1) := by
    rw [det_fin_three]
    simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul]
    ring
  rw [e] at h
  have h1 := right_ne_zero_of_mul h
  have h2 : ∀ i j, S i j = 0 → S j i = 0 := fun i j h0 => by rw [← hS, conjTranspose_apply, h0, star_zero]
  intro h0
  have h3 := h2 i j h0
  refine h1 ?_
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp_all

/-- the equations stay right if only the second table changes, by the first square -/
private theorem second_kind_rests {m : ℕ} {W : Set (QuarkTables 3)} {F : QuarkTables 3 → Fin m → ℝ}
    (hF : QuarkEquations W F)
    (r0 : WordRests W F (term 1 [], term 0 [])) (r1 : WordRests W F (term 0 [], term 1 []))
    (rG : WordRests W F (.add (term 3 [true]) (term 1 [false]), .add (term 1 [true]) (term 3 [false])))
    {A B : Matrix (Fin 3) (Fin 3) ℂ} (h : tablePoint A B ∈ W) (h0 : F (tablePoint A B) = 0) (dA : A.det ≠ 0)
    (hJ : (A * Aᴴ * (B * Bᴴ) - B * Bᴴ * (A * Aᴴ)).det ≠ 0) :
    fderiv ℝ F (tablePoint A B) (tablePoint 0 (A * Aᴴ * B)) = 0 := by
  obtain ⟨U, V, s, hU, hV, hs, hd⟩ := turned_diagonal dA
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  have hV' : Vᴴ * V = 1 := mul_eq_one_comm.1 hV
  have hUU : Uᴴ * Uᴴᴴ = 1 := by rw [conjTranspose_conjTranspose, hU']
  have hVV : Vᴴ * Vᴴᴴ = 1 := by rw [conjTranspose_conjTranspose, hV']
  obtain ⟨hG, chain⟩ := turned_equations hF hUU hVV
  have back : turnMap Uᴴ Vᴴ (tablePoint (diagonal fun i => (s i : ℂ)) (U * B)) = tablePoint A B := by
    rw [turnMap_point, ← hd]
    congr 1
    · calc Uᴴ * (U * A * V) * Vᴴ = Uᴴ * U * A * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
        _ = A := by rw [hU', hV, Matrix.one_mul, Matrix.mul_one]
    · rw [← Matrix.mul_assoc, hU', Matrix.one_mul]
  have hmem : tablePoint (diagonal fun i => (s i : ℂ)) (U * B) ∈ turnMap Uᴴ Vᴴ ⁻¹' W := by
    rw [Set.mem_preimage, back]
    exact h
  have h0' : (F ∘ turnMap Uᴴ Vᴴ) (tablePoint (diagonal fun i => (s i : ℂ)) (U * B)) = 0 := by
    rw [Function.comp_apply, back, h0]
  have e1 : U * (A * Aᴴ) * Uᴴ = diagonal fun i => ((s i ^ 2 : ℝ) : ℂ) := by
    rw [← real_diagonal_square, ← hd]
    calc U * (A * Aᴴ) * Uᴴ = U * A * 1 * (Aᴴ * Uᴴ) := by
          rw [Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = U * A * V * (U * A * V)ᴴ := by
          rw [← hV, conjTranspose_mul, conjTranspose_mul]
          simp only [Matrix.mul_assoc]
  have e2 : U * B * (U * B)ᴴ * (diagonal fun i => ((s i ^ 2 : ℝ) : ℂ)) -
      (diagonal fun i => ((s i ^ 2 : ℝ) : ℂ)) * (U * B * (U * B)ᴴ) =
      U * -(A * Aᴴ * (B * Bᴴ) - B * Bᴴ * (A * Aᴴ)) * Uᴴ := by
    rw [← e1, conjTranspose_mul]
    linear_combination (norm := noncomm_ring) U * B * Bᴴ * hU' * (A * Aᴴ * Uᴴ) - U * A * Aᴴ * hU' * (B * Bᴴ * Uᴴ)
  have e3 : (U * B * (U * B)ᴴ * (diagonal fun i => ((s i ^ 2 : ℝ) : ℂ)) -
      (diagonal fun i => ((s i ^ 2 : ℝ) : ℂ)) * (U * B * (U * B)ᴴ)).det ≠ 0 := by
    have dU : U.det * Uᴴ.det = 1 := by rw [← det_mul, hU, det_one]
    rw [e2, det_mul, det_mul, det_neg]
    exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul (dU ▸ one_ne_zero)) (mul_ne_zero (by simp) hJ))
      (right_ne_zero_of_mul (dU ▸ one_ne_zero))
  have h1 := stretch_rests hG (turned_words hF hUU hVV r0) (turned_words hF hUU hVV r1) (turned_words hF hUU hVV rG)
    (fun i => (hs i).ne') (values_differ e3) hmem h0' (no_zeros (self_adjoint_square _) e3) fun i => s i ^ 2
  rw [chain _ hmem, back, turnMap_point, Matrix.mul_zero, Matrix.zero_mul, ← e1] at h1
  refine Eq.trans (congrArg _ (congrArg _ ?_)) h1
  calc A * Aᴴ * B = 1 * (A * Aᴴ) * 1 * B := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = Uᴴ * (U * (A * Aᴴ) * Uᴴ * (U * B)) := by
        rw [← hU']
        simp only [Matrix.mul_assoc]

private theorem QuarkEquations.restrict {N m : ℕ} {W W₁ : Set (QuarkTables N)} {F : QuarkTables N → Fin m → ℝ}
    (hF : QuarkEquations W F) (h1 : W₁ ⊆ W) (h2 : IsOpen W₁) : QuarkEquations W₁ F :=
  ⟨h2, hF.smooth.mono h1, fun x hx => hF.independent x (h1 hx), fun A B U V V' hU hV hV' h h' =>
    hF.turned A B U V V' hU hV hV' (h1 h) (h1 h')⟩

/-- the worlds of `W` without a massless quark and with a difference between matter and antimatter -/
private def ordinaryWorlds (W : Set (QuarkTables 3)) : Set (QuarkTables 3) :=
  {x | x ∈ W ∧ (of x.1).det ≠ 0 ∧ (of x.2).det ≠ 0 ∧ (mixingTable (of x.1) (of x.2)).det ≠ 0}

private theorem ordinaryWorlds_open {W : Set (QuarkTables 3)} (hW : IsOpen W) : IsOpen (ordinaryWorlds W) := by
  have c1 : Continuous fun x : QuarkTables 3 => of x.1 := continuous_fst
  have c2 : Continuous fun x : QuarkTables 3 => of x.2 := continuous_snd
  have o1 : IsOpen {x : QuarkTables 3 | (of x.1).det ≠ 0} := isOpen_ne_fun c1.matrix_det continuous_const
  have o2 : IsOpen {x : QuarkTables 3 | (of x.2).det ≠ 0} := isOpen_ne_fun c2.matrix_det continuous_const
  have o3 : IsOpen {x : QuarkTables 3 | (mixingTable (of x.1) (of x.2)).det ≠ 0} := by
    refine isOpen_ne_fun (Continuous.matrix_det ?_) continuous_const
    have p1 := c1.matrix_mul c1.matrix_conjTranspose
    have p2 := c2.matrix_mul c2.matrix_conjTranspose
    exact (p1.matrix_mul p2).sub (p2.matrix_mul p1)
  exact hW.inter (o1.inter (o2.inter o3))

/-- works out both parts of a move in words -/
local macro "spell" : tactic => `(tactic| (
  simp only [term, Word.bracket, Word.change, Word.flip, Word.eval, List.foldl, ite_true, Int.cast_ofNat,
    Int.cast_neg, Int.cast_one, Int.cast_zero, Bool.false_eq_true, ite_false]
  noncomm_ring))

private theorem WordRests.restrict {N m : ℕ} {W W₁ : Set (QuarkTables N)} {F : QuarkTables N → Fin m → ℝ}
    {w : Word × Word}
    (hw : WordRests W F w) (h1 : W₁ ⊆ W) : WordRests W₁ F w := fun A B h => hw A B (h1 h)

/-- two moves with whole-number weights -/
private theorem WordRests.combine {N m : ℕ} {W : Set (QuarkTables N)} {F : QuarkTables N → Fin m → ℝ}
    {v w u : Word × Word}
    (hv : WordRests W F v) (hw : WordRests W F w) (k n : ℤ) (hn : n ≠ 0)
    (h1 : ∀ P Q : Matrix (Fin N) (Fin N) ℂ, v.1.eval P Q + k • w.1.eval P Q = n • u.1.eval P Q)
    (h2 : ∀ P Q : Matrix (Fin N) (Fin N) ℂ, v.2.eval P Q + k • w.2.eval P Q = n • u.2.eval P Q) :
    WordRests W F u := by
  intro A B h h0
  have h3 : tablePoint (v.1.eval (A * Aᴴ) (B * Bᴴ) * A) (v.2.eval (A * Aᴴ) (B * Bᴴ) * B) +
      (k : ℝ) • tablePoint (w.1.eval (A * Aᴴ) (B * Bᴴ) * A) (w.2.eval (A * Aᴴ) (B * Bᴴ) * B) =
      (n : ℝ) • tablePoint (u.1.eval (A * Aᴴ) (B * Bᴴ) * A) (u.2.eval (A * Aᴴ) (B * Bᴴ) * B) := by
    rw [← point_smul, ← point_smul, ← point_add, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul,
      Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ← Matrix.smul_mul, ← Matrix.smul_mul, ← Matrix.smul_mul,
      ← Matrix.smul_mul, ← Matrix.add_mul, ← Matrix.add_mul, h1, h2]
  have h4 := congrArg (fderiv ℝ F (tablePoint A B)) h3
  rw [map_add, map_smul, map_smul, hv A B h h0, hw A B h h0, smul_zero, add_zero] at h4
  exact (smul_eq_zero.1 h4.symm).resolve_left (Int.cast_ne_zero.2 hn)

/-- where quarks of the same kind count three times as much: in a world without a massless quark and with a difference
between matter and antimatter the equations stay right if one table alone changes, by the first or the second square -/
private theorem single_moves {m : ℕ} {W : Set (QuarkTables 3)} {F : QuarkTables 3 → Fin m → ℝ} (hF : QuarkEquations W F)
    (r0 : WordRests W F (term 1 [], term 0 [])) (r1 : WordRests W F (term 0 [], term 1 []))
    (rG : WordRests W F (.add (term 3 [true]) (term 1 [false]), .add (term 1 [true]) (term 3 [false]))) :
    WordRests (ordinaryWorlds W) F (term 1 [true], term 0 []) ∧
      WordRests (ordinaryWorlds W) F (term 0 [], term 1 [false]) ∧
      WordRests (ordinaryWorlds W) F (Word.both (.add (term 1 [true]) (term (-1) [false]))) := by
  have sub : ordinaryWorlds W ⊆ W := fun x hx => hx.1
  have p2 : WordRests (ordinaryWorlds W) F (term 0 [], term 1 [true]) := by
    intro A B h h0
    have h1 := second_kind_rests hF r0 r1 rG h.1 h0 h.2.1 h.2.2.2
    simpa only [term, Word.eval, List.foldl, ite_true, Int.cast_zero, Int.cast_one, Matrix.zero_mul,
      Matrix.one_mul] using h1
  have q1 : WordRests (ordinaryWorlds W) F (term 1 [false], term 0 []) := by
    intro A B h h0
    have rG' := swapped_words hF rG
      (w' := (.add (term 3 [true]) (term 1 [false]), .add (term 1 [true]) (term 3 [false])))
      (fun P Q => by spell) (fun P Q => by spell)
    have h1 := second_kind_rests (swapped_equations hF).1 (swapped_words hF r1 (fun _ _ => rfl) fun _ _ => rfl)
      (swapped_words hF r0 (fun _ _ => rfl) fun _ _ => rfl) rG' (A := B) (B := A) h.1 h0 h.2.2.1 (by
        rw [← neg_sub, det_neg]
        exact mul_ne_zero (by simp) h.2.2.2)
    rw [(swapped_equations hF).2 _ h.1, swapMap_point, swapMap_point] at h1
    simpa only [term, Word.eval, List.foldl, Bool.false_eq_true, ite_false, Int.cast_zero, Int.cast_one,
      Matrix.zero_mul, Matrix.one_mul] using h1
  obtain ⟨hX, st⟩ := steps_rest hF r0 r1 rG
  have s0 : WordRests W F (term 1 [false], term 3 [false]) := st 0
  have p1 : WordRests (ordinaryWorlds W) F (term 1 [true], term 0 []) :=
    (hX.restrict sub).combine p2 (-1) 3 (by norm_num) (fun P Q => by spell) (fun P Q => by spell)
  have q2 : WordRests (ordinaryWorlds W) F (term 0 [], term 1 [false]) :=
    (s0.restrict sub).combine q1 (-1) 3 (by norm_num) (fun P Q => by spell) (fun P Q => by spell)
  have d1 : WordRests (ordinaryWorlds W) F (term 1 [true], term (-1) [true]) :=
    p1.combine p2 (-1) 1 (by norm_num) (fun P Q => by spell) (fun P Q => by spell)
  have d2 : WordRests (ordinaryWorlds W) F (term 1 [false], term (-1) [false]) :=
    q1.combine q2 (-1) 1 (by norm_num) (fun P Q => by spell) (fun P Q => by spell)
  exact ⟨p1, q2, d1.combine d2 (-1) 1 (by norm_num) (fun P Q => by simp only [Word.both]; spell)
    (fun P Q => by simp only [Word.both]; spell)⟩

/-- if the equations stay right along every change that leaves the product table alone, and along one that changes the
first table alone, then they stay right along every change of the first table -/
private theorem first_table_free {N m : ℕ} {W : Set (QuarkTables N)} {F : QuarkTables N → Fin m → ℝ}
    (hF : QuarkEquations W F)
    (hY : ∀ A B, tablePoint A B ∈ W → F (tablePoint A B) = 0 → ∀ Y : Matrix (Fin N) (Fin N) ℂ,
      fderiv ℝ F (tablePoint A B) (tablePoint (Y * A) (-(Yᴴ * B))) = 0)
    (hP : ∀ A B, tablePoint A B ∈ W → F (tablePoint A B) = 0 →
      fderiv ℝ F (tablePoint A B) (tablePoint (A * Aᴴ * A) 0) = 0)
    {A B : Matrix (Fin N) (Fin N) ℂ} (h : tablePoint A B ∈ W) (h0 : F (tablePoint A B) = 0) (dA : A.det ≠ 0)
    (M : Matrix (Fin N) (Fin N) ℂ) : fderiv ℝ F (tablePoint A B) (tablePoint M 0) = 0 := by
  have tA := analytic_tables (N := N)
  have c : ∀ (X : Matrix (Fin N) (Fin N) ℂ) i j, AnalyticOnNhd ℝ (fun _ : QuarkTables N => X i j) Set.univ :=
    fun _ _ _ => analyticOnNhd_const
  have s1 : ContDiff ℝ 1 fun p : QuarkTables N => tablePoint (of p.1 * (of p.1)ᴴ * of p.1) 0 :=
    (analytic_pair (analytic_mul (analytic_mul tA.1 (analytic_adjoint tA.1)) tA.1) (c 0)).contDiff
  have s2 : ∀ Y : Matrix (Fin N) (Fin N) ℂ,
      ContDiff ℝ 1 fun p : QuarkTables N => tablePoint (Y * of p.1) (-(Yᴴ * of p.2)) := fun Y =>
    (analytic_pair (analytic_mul (c Y) tA.1) fun i j => (analytic_mul (c Yᴴ) tA.2 i j).neg).contDiff
  have key : ∀ Y : Matrix (Fin N) (Fin N) ℂ,
      fderiv ℝ F (tablePoint A B) (tablePoint (A * Aᴴ * (Y + Yᴴ) * A) 0) = 0 := by
    intro Y
    have e1 := entries_mul (entries_mul (straight_line A (Y * A)) (entries_adjoint (straight_line A (Y * A))))
      (straight_line A (Y * A))
    have cst : ∀ (X : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N),
        HasDerivAt (fun _ : ℝ => X i j) ((0 : Matrix (Fin N) (Fin N) ℂ) i j) 0 := fun X i j => hasDerivAt_const _ _
    have e2 := entries_mul (cst Y) (straight_line A (A * Aᴴ * A))
    have e3 := entries_mul (cst Yᴴ) (straight_line B 0)
    simp only [zero_smul, add_zero] at e1 e2 e3
    have h1 := bracket_rests hF.worlds_open hF.smooth hF.independent s1 (s2 Y)
      (fun p hp hp0 => hP (of p.1) (of p.2) hp hp0) (fun p hp hp0 => hY (of p.1) (of p.2) hp hp0 Y) h h0
      ((hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => e1 i j).prodMk
        (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => cst 0 i j))
      ((hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => e2 i j).prodMk
        (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => (e3 i j).neg))
    refine Eq.trans (congrArg _ ?_) h1
    change _ = tablePoint _ _ - tablePoint _ (-(0 * B + Yᴴ * 0))
    rw [point_sub]
    congr 1
    · rw [conjTranspose_mul]
      noncomm_ring
    · rw [Matrix.zero_mul, Matrix.mul_zero, add_zero, neg_zero, sub_zero]
  have right : ∀ K : Matrix (Fin N) (Fin N) ℂ, Kᴴ = -K →
      fderiv ℝ F (tablePoint A B) (tablePoint (A * Aᴴ * K * A) 0) = 0 := by
    intro K hK
    have h1 := turning_rests hF h h0 (Z := 0) (Z' := Aᴴ * K * A) (Z'' := 0) (by simp) (by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hK, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.mul_assoc]) (by simp)
    rw [Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, zero_add, zero_add] at h1
    rw [← h1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have uA := isUnit_iff_ne_zero.2 dA
  have uP : IsUnit (A * Aᴴ).det := by
    rw [det_mul, det_conjTranspose]
    exact isUnit_iff_ne_zero.2 (mul_ne_zero dA (star_ne_zero.2 dA))
  obtain ⟨X, hX⟩ : ∃ X, X = (A * Aᴴ)⁻¹ * M * A⁻¹ := ⟨_, rfl⟩
  have e : tablePoint M 0 = (1 / 2 : ℝ) •
    (tablePoint (A * Aᴴ * (X + Xᴴ) * A) 0 + tablePoint (A * Aᴴ * (X - Xᴴ) * A) 0) := by
    have h1 : A * Aᴴ * (X + Xᴴ) * A + A * Aᴴ * (X - Xᴴ) * A = (2 : ℝ) • (A * Aᴴ * X * A) := by
      rw [two_smul]
      noncomm_ring
    have h2 : A * Aᴴ * X * A = M := by
      rw [hX]
      calc A * Aᴴ * ((A * Aᴴ)⁻¹ * M * A⁻¹) * A = A * Aᴴ * (A * Aᴴ)⁻¹ * M * (A⁻¹ * A) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [mul_nonsing_inv _ uP, nonsing_inv_mul _ uA, Matrix.one_mul, Matrix.mul_one]
    rw [← point_add, ← point_smul, h1, h2, smul_smul, add_zero, smul_zero]
    norm_num
  rw [e, map_smul, map_add, key, right _ (by rw [conjTranspose_sub, conjTranspose_conjTranspose, neg_sub]), add_zero,
    smul_zero]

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

/-- where quarks of the same kind count three times as much as those of the other kind: the three moves that are left if
the equations stay right for two different pulls of the forces on the first kind -/
private theorem three_moves {N m : ℕ} {R : EnergyLaw N} {W : Set (QuarkTables N)} {F : QuarkTables N → Fin m → ℝ}
    {G : Set (Fin 3 → ℝ)} (hF : QuarkEquations W F) (hR : StayRight R G W F) {c : ℝ} (hc : c ≠ 0)
    {p q : (Fin 3 → ℝ) → ℝ} (hG : ∃ g ∈ G, ∃ g' ∈ G, p g ≠ p g')
    (law : ∀ (g : Fin 3 → ℝ) (e : ℝ) (A B : ℝ → Matrix (Fin N) (Fin N) ℂ) (t : ℝ), RunsAt (3 * c) c (3 * c) c
      (3 * (A t * (A t)ᴴ).trace.re - p g) (3 * (B t * (B t)ᴴ).trace.re + e - q g) A B t → R g e A B t) :
    WordRests W F (term 1 [], term 0 []) ∧ WordRests W F (term 0 [], term 1 []) ∧
      WordRests W F (.add (term 3 [true]) (term 1 [false]), .add (term 1 [true]) (term 3 [false])) := by
  have all : ∀ A B : Matrix (Fin N) (Fin N) ℂ, tablePoint A B ∈ W → F (tablePoint A B) = 0 →
      fderiv ℝ F (tablePoint A B) (tablePoint A 0) = 0 ∧ fderiv ℝ F (tablePoint A B) (tablePoint 0 B) = 0 ∧
      fderiv ℝ F (tablePoint A B) (tablePoint (((3 * c : ℝ) : ℂ) • (A * Aᴴ) * A + (c : ℂ) • (B * Bᴴ) * A)
        (((3 * c : ℝ) : ℂ) • (B * Bᴴ) * B + (c : ℂ) • (A * Aᴴ) * B)) = 0 := by
    intro A B h h0
    have run : ∀ g ∈ G, ∀ e : ℝ, 0 ≤ e → _ := fun g hg e he => law_rests hF hR hg he h h0
      (r := 3 * c) (s := c) (r' := 3 * c) (s' := c) (a := 3 * (A * Aᴴ).trace.re - p g)
      (b := 3 * (B * Bᴴ).trace.re + e - q g) fun A' B' hA hB hr => law g e A' B' 0 (by rw [hA, hB]; exact hr)
    obtain ⟨g, hg, g', hg', hne⟩ := hG
    have h1 := run g hg 0 le_rfl
    have h2 := run g hg 1 zero_le_one
    have h3 := run g' hg' 0 le_rfl
    obtain ⟨v, hv⟩ : ∃ v, v = fderiv ℝ F (tablePoint A B) (tablePoint A 0) := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = fderiv ℝ F (tablePoint A B) (tablePoint 0 B) := ⟨_, rfl⟩
    rw [← hv, ← hw] at h1 h2 h3
    have hw0 : w = 0 := by linear_combination (norm := module) h2 - h1
    rw [hw0, smul_zero, add_zero] at h1 h3
    have hv0 : v = 0 := by
      have h4 : (p g - p g') • v = 0 := by linear_combination (norm := module) h3 - h1
      exact (smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hne)
    rw [hv0, smul_zero, add_zero, Matrix.add_mul, Matrix.add_mul] at h1
    exact ⟨by rw [← hv, hv0], by rw [← hw, hw0], h1⟩
  refine ⟨fun A B h h0 => ?_, fun A B h h0 => ?_, fun A B h h0 => ?_⟩
  · simpa only [term, Word.eval, List.foldl, Int.cast_one, Int.cast_zero, Matrix.one_mul, Matrix.zero_mul] using
      (all A B h h0).1
  · simpa only [term, Word.eval, List.foldl, Int.cast_one, Int.cast_zero, Matrix.one_mul, Matrix.zero_mul] using
      (all A B h h0).2.1
  · have h1 := (all A B h h0).2.2
    have e : tablePoint (((3 * c : ℝ) : ℂ) • (A * Aᴴ) * A + (c : ℂ) • (B * Bᴴ) * A)
        (((3 * c : ℝ) : ℂ) • (B * Bᴴ) * B + (c : ℂ) • (A * Aᴴ) * B) = c • tablePoint
          ((Word.add (term 3 [true]) (term 1 [false])).eval (A * Aᴴ) (B * Bᴴ) * A)
          ((Word.add (term 1 [true]) (term 3 [false])).eval (A * Aᴴ) (B * Bᴴ) * B) := by
      have three : ∀ M : Matrix (Fin N) (Fin N) ℂ, ((3 * c : ℝ) : ℂ) • M = (c : ℂ) • (3 * M) := fun M => by
        have h3 : ((3 : ℕ) : Matrix (Fin N) (Fin N) ℂ) * M = (3 : ℂ) • M := by
          rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat]
        rw [Nat.cast_ofNat] at h3
        rw [h3, smul_smul, mul_comm (c : ℂ)]
        push_cast
        rfl
      rw [← point_smul]
      congr 1
      · simp only [term, Word.eval, List.foldl, ite_true, Bool.false_eq_true, ite_false, Int.cast_one,
          Int.cast_ofNat, Matrix.one_mul, three, ← Complex.coe_smul, Matrix.smul_mul, Matrix.add_mul, smul_add]
      · simp only [term, Word.eval, List.foldl, ite_true, Bool.false_eq_true, ite_false, Int.cast_one,
          Int.cast_ofNat, Matrix.one_mul, three, ← Complex.coe_smul, Matrix.smul_mul, Matrix.add_mul, smul_add]
        rw [add_comm]
    rw [e, map_smul] at h1
    exact (smul_eq_zero.1 h1).resolve_left hc

/-- three families, where quarks of the same kind count three times as much: in a world without a massless quark and
with a difference between matter and antimatter no equation stays right -/
private theorem nothing_stays_right {m : ℕ} {W : Set (QuarkTables 3)} {F : QuarkTables 3 → Fin m → ℝ}
    (hF : QuarkEquations W F)
    (r0 : WordRests W F (term 1 [], term 0 [])) (r1 : WordRests W F (term 0 [], term 1 []))
    (rG : WordRests W F (.add (term 3 [true]) (term 1 [false]), .add (term 1 [true]) (term 3 [false])))
    {x : QuarkTables 3} (hx : x ∈ ordinaryWorlds W) (h0 : F x = 0) : m = 0 := by
  have sub : ordinaryWorlds W ⊆ W := fun x hx => hx.1
  have hF₁ := hF.restrict sub (ordinaryWorlds_open hF.worlds_open)
  obtain ⟨hP, hQ, hS⟩ := single_moves hF r0 r1 rG
  have hY : ∀ A B, tablePoint A B ∈ ordinaryWorlds W → F (tablePoint A B) = 0 → ∀ Y : Matrix (Fin 3) (Fin 3) ℂ,
      fderiv ℝ F (tablePoint A B) (tablePoint (Y * A) (-(Yᴴ * B))) = 0 := fun A B h h0 Y =>
    all_quiet hF₁ (r0.restrict sub) (r1.restrict sub) hS h h0 h.2.1 h.2.2.1 h.2.2.2 Y
  have hP' : ∀ A B, tablePoint A B ∈ ordinaryWorlds W → F (tablePoint A B) = 0 →
      fderiv ℝ F (tablePoint A B) (tablePoint (A * Aᴴ * A) 0) = 0 := fun A B h h0 => by
    simpa only [term, Word.eval, List.foldl, ite_true, Int.cast_one, Int.cast_zero, Matrix.one_mul,
      Matrix.zero_mul] using hP A B h h0
  have hQ' : ∀ A B, tablePoint A B ∈ ordinaryWorlds W → F (tablePoint A B) = 0 →
      fderiv ℝ F (tablePoint A B) (tablePoint 0 (B * Bᴴ * B)) = 0 := fun A B h h0 => by
    simpa only [term, Word.eval, List.foldl, Bool.false_eq_true, ite_false, Int.cast_one, Int.cast_zero, Matrix.one_mul,
      Matrix.zero_mul] using hQ A B h h0
  obtain ⟨hF₂, chain⟩ := swapped_equations hF₁
  have zero : ∀ v, fderiv ℝ F x v = 0 := by
    intro v
    have h1 := first_table_free hF₁ hY hP' (A := of x.1) (B := of x.2) hx h0 hx.2.1 (of v.1)
    have h2 := first_table_free hF₂ (fun A B h h0 Y => by
      rw [chain _ h, swapMap_point, swapMap_point]
      have h3 := hY B A h h0 (-Yᴴ)
      rw [conjTranspose_neg, conjTranspose_conjTranspose, Matrix.neg_mul, Matrix.neg_mul, neg_neg] at h3
      exact h3) (fun A B h h0 => by
      rw [chain _ h, swapMap_point, swapMap_point]
      exact hQ' B A h h0) (A := of x.2) (B := of x.1) hx h0 hx.2.2.1 (of v.2)
    rw [chain _ (show tablePoint (of x.2) (of x.1) ∈ swapMap ⁻¹' ordinaryWorlds W from hx), swapMap_point,
      swapMap_point] at h2
    have e : v = tablePoint (of v.1) 0 + tablePoint 0 (of v.2) := by
      rw [← point_add, add_zero, zero_add]
      rfl
    rw [e, map_add]
    exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)
  by_contra hm
  obtain ⟨v, hv⟩ := hF.independent x hx.1 h0 fun _ => 1
  rw [zero v] at hv
  exact zero_ne_one (congrFun hv ⟨0, Nat.pos_of_ne_zero hm⟩)

/-- three families: what is zero at every world without a massless quark and with a difference between matter and
antimatter is zero at every world -/
private theorem zero_on_all_worlds {H : Type*} [NormedAddCommGroup H] {W : Set (QuarkTables 3)} (hW : IsOpen W)
    {g : QuarkTables 3 → H} (hg : ContinuousOn g W) (h : ∀ x ∈ ordinaryWorlds W, g x = 0) {x : QuarkTables 3}
    (hx : x ∈ W) : g x = 0 := by
  have tA := analytic_tables (N := 3)
  have sq := fun i j => analytic_mul tA.1 (analytic_adjoint tA.1) i j
  have sq' := fun i j => analytic_mul tA.2 (analytic_adjoint tA.2) i j
  have hD := analytic_det (analytic_mul (analytic_mul tA.1 tA.2)
    (fun i j => (analytic_mul sq sq' i j).sub (analytic_mul sq' sq i j)))
  refine zero_everywhere hW hD (x₀ := tablePoint (asComplex specialA) (asComplex specialB)) ?_ hg ?_ hx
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
  · intro p hp hDp
    have h1 : (of p.1 * of p.2 * (of p.1 * (of p.1)ᴴ * (of p.2 * (of p.2)ᴴ) -
        of p.2 * (of p.2)ᴴ * (of p.1 * (of p.1)ᴴ))).det ≠ 0 := fun h0 => hDp (Complex.normSq_eq_zero.2 h0)
    rw [det_mul, det_mul] at h1
    exact h p ⟨hp, left_ne_zero_of_mul (left_ne_zero_of_mul h1), right_ne_zero_of_mul (left_ne_zero_of_mul h1),
      right_ne_zero_of_mul h1⟩

/-- **With two Higgs fields, one for each kind of quark, or with supersymmetry, a smooth number that is made of the
masses and mixings of three families of quarks alone and is the same at every energy above the masses of all particles,
to first order and whatever the strengths of the forces are, has one single value on every connected piece of the worlds
on which it is defined.** So it says nothing about the masses and mixings, except in which of several separate pieces
the world lies, for example by the sign of the difference between matter and antimatter. Harrison, Krishnan and Scott
wrote in 2010 that they had not succeeded in finding similar numbers there. Not covered are numbers that also contain
the strengths of the forces. For equations that stay right although no number in them is steady, such as a massless
quark, see `other_theories_allow_no_equation`. -/
theorem other_theories_leave_nothing_steady {W : Set (QuarkTables 3)} {f : QuarkTables 3 → ℝ} (hW : IsPreconnected W)
    (hf : SteadyNumber TwoHiggsRuns W f ∨ SteadyNumber SupersymmetryRuns W f) {x y : QuarkTables 3} (hx : x ∈ W)
    (hy : y ∈ W) : f x = f y := by
  have rest : ∀ (R : EnergyLaw 3) (c : ℝ) (p q : (Fin 3 → ℝ) → ℝ), c ≠ 0 → p (fun _ => 1) ≠ p (fun _ => 2) →
      (∀ (g : Fin 3 → ℝ) (e : ℝ) (A B : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (t : ℝ), RunsAt (3 * c) c (3 * c) c
        (3 * (A t * (A t)ᴴ).trace.re - p g) (3 * (B t * (B t)ᴴ).trace.re + e - q g) A B t → R g e A B t) →
      SteadyNumber R W f → f x = f y := by
    intro R c p q hc hp law hf
    refine hf.worlds_open.is_const_of_fderiv_eq_zero hW (hf.smooth.differentiableOn (by norm_num)) (fun z hz => ?_)
      hx hy
    refine zero_on_all_worlds hf.worlds_open
      (hf.smooth.fderiv_of_isOpen (m := 1) hf.worlds_open (by norm_num)).continuousOn (fun z hz => ?_) hz
    refine ContinuousLinearMap.ext fun v => rests_like_equations hf hz.1 fun F hF hR h' h0 => ?_
    obtain ⟨r0, r1, rG⟩ := three_moves hF hR hc ⟨fun _ => 1, fun _ => one_pos, fun _ => 2, fun _ => two_pos, hp⟩ law
    exact absurd (nothing_stays_right hF r0 r1 rG ⟨h', hz.2⟩ h0) one_ne_zero
  rcases hf with hf | hf
  · exact rest TwoHiggsRuns (1 / 2) (fun g => 17 / 20 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2)
      (fun g => 1 / 4 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2) (by norm_num) (by norm_num) (fun g e A B t h => by
        rwa [show (3 : ℝ) * (1 / 2) = 3 / 2 by norm_num] at h) hf
  · exact rest SupersymmetryRuns 1 (fun g => 13 / 15 * g 0 ^ 2 + 3 * g 1 ^ 2 + 16 / 3 * g 2 ^ 2)
      (fun g => 7 / 15 * g 0 ^ 2 + 3 * g 1 ^ 2 + 16 / 3 * g 2 ^ 2) one_ne_zero (by norm_num) (fun g e A B t h => by
        rwa [mul_one] at h) hf

/-- three families: a steady number rests at every world along every change that leaves the product table alone -/
private theorem quiet_everywhere {W : Set (QuarkTables 3)} {f : QuarkTables 3 → ℝ}
    (hf : SteadyNumber StandardModelRuns W f) {A B : Matrix (Fin 3) (Fin 3) ℂ} (h : tablePoint A B ∈ W)
    (X : Matrix (Fin 3) (Fin 3) ℂ) :
    fderiv ℝ f (tablePoint A B) (tablePoint (X * A) (-(Xᴴ * B))) = 0 := by
  refine zero_on_all_worlds hf.worlds_open (g := fun p => fderiv ℝ f p (tablePoint (X * of p.1) (-(Xᴴ * of p.2)))) ?_
    (fun p hp => ?_) h
  · refine ((hf.smooth.fderiv_of_isOpen (m := 1) hf.worlds_open (by norm_num)).continuousOn).clm_apply ?_
    refine Continuous.continuousOn ?_
    have c1 : Continuous fun p : QuarkTables 3 => X * of p.1 := continuous_const.matrix_mul continuous_fst
    have c2 : Continuous fun p : QuarkTables 3 => -(Xᴴ * of p.2) := (continuous_const.matrix_mul continuous_snd).neg
    exact c1.prodMk c2
  · refine rests_like_equations hf hp.1 fun F hF hR h' h0 => ?_
    obtain ⟨r0, r1, rS⟩ := standard_moves hF hR two_strengths
    exact all_quiet hF r0 r1 rS (A := of p.1) (B := of p.2) h' h0 hp.2.1 hp.2.2.1 hp.2.2.2 X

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
  refine (number_changes hA hB (hf.differentiableAt h)).congr_deriv ?_
  have e3 : tablePoint A' B' = tablePoint ((A' - A t * Z) * (A t)⁻¹ * A t) (-(((A' - A t * Z) * (A t)⁻¹)ᴴ * B t)) +
      tablePoint (0 * A t + A t * Z) (0 * B t + B t * Z') + s • tablePoint 0 (B t) := by
    rw [e1, e2, ← point_smul, ← point_add, ← point_add, Matrix.zero_mul, Matrix.zero_mul, zero_add, zero_add, smul_zero,
      add_zero, sub_add_cancel]
    congr 1
    abel
  rw [e3, map_add, map_add, map_smul, q, steady_turning_rests hf h (by simp) hZ hZ', second_scale_rests hf h, smul_zero,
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
contain the strengths of the forces. For equations that stay right although no number in them is steady, such as a
massless quark, see `standard_model_allows_at_most_two_equations`. -/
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
    exact (number_changes (hA t) (hB' t) (hf.differentiableAt hin)).congr_deriv (quiet_everywhere hf hin _)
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
    refine (number_changes h0 h1 (hf.differentiableAt hin)).congr_deriv ?_
    have e1 : tablePoint (0 : Matrix (Fin 3) (Fin 3) ℂ) ((σ' t / σ t) • (σ t • (U * C * V))) =
        (σ' t / σ t) • tablePoint 0 (σ t • (U * C * V)) := by rw [← point_smul, smul_zero]
    rw [e1, map_smul, second_scale_rests hf hin, smul_zero]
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

/-! ### Equations that stay right at every energy

So far the question was which numbers stay the same when the energy changes. An equation can stay right although no
number in it stays the same: a massless quark stays massless. So here is the same question for equations. How many
independent equations between the masses and mixings of the quarks alone can there be that are right at every energy as
soon as they are right at one?

The demand is made for every world that obeys the equations. For the one history of our own world it would say little:
there the ten numbers of the quarks run along a curve, and a curve in ten dimensions obeys nine equations, whatever it
looks like. As before, everything is to first order and for energies above the masses of all particles.

Equations that also name the strengths of the forces, or that tie the quarks to the electron and its relatives, come in
the next part.
-/

section EquationsAtEveryEnergy

open Matrix Filter Topology

/-- three families, in a world without a massless quark and with a difference between matter and antimatter: every
change of the two tables is made of one that leaves the product table alone, of turnings of the right-handed quarks and
of a change `D d` of the three values of the product table; and one of these last changes is a growth of the second
table as a whole -/
private theorem values_left {A B : Matrix (Fin 3) (Fin 3) ℂ} (dA : A.det ≠ 0) (dB : B.det ≠ 0)
    (hJ : (A * Aᴴ * (B * Bᴴ) - B * Bᴴ * (A * Aᴴ)).det ≠ 0) :
    ∃ (D : (Fin 3 → ℝ) →ₗ[ℝ] QuarkTables 3) (s : Fin 3 → ℝ), s 0 ≠ 0 ∧ D s = tablePoint 0 B ∧
      ∀ v, ∃ d, ∀ {m : ℕ} (L : QuarkTables 3 →L[ℝ] Fin m → ℝ),
        (∀ X : Matrix (Fin 3) (Fin 3) ℂ, L (tablePoint (X * A) (-(Xᴴ * B))) = 0) →
        (∀ Z' Z'' : Matrix (Fin 3) (Fin 3) ℂ, Z'ᴴ = -Z' → Z''ᴴ = -Z'' → L (tablePoint (A * Z') (B * Z'')) = 0) →
          L v = L (D d) := by
  have uA : A⁻¹ * A = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.2 dA)
  have uA' : (A⁻¹)ᴴ * Aᴴ = 1 := by
    rw [← conjTranspose_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 dA), conjTranspose_one]
  have dC : (Aᴴ * B).det ≠ 0 := by
    rw [det_mul, det_conjTranspose]
    exact mul_ne_zero (star_ne_zero.2 dA) dB
  obtain ⟨U, V, s, hU, hV, hs, hd⟩ := turned_diagonal dC
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  have hV' : Vᴴ * V = 1 := mul_eq_one_comm.1 hV
  have hUU : Uᴴ * Uᴴᴴ = 1 := by rw [conjTranspose_conjTranspose, hU']
  have hC : Aᴴ * B = Uᴴ * diagonal (fun i => (s i : ℂ)) * Vᴴ := by
    rw [← hd]
    calc Aᴴ * B = Uᴴ * U * (Aᴴ * B) * (V * Vᴴ) := by rw [hU', hV, Matrix.one_mul, Matrix.mul_one]
      _ = Uᴴ * (U * (Aᴴ * B) * V) * Vᴴ := by simp only [Matrix.mul_assoc]
  have hK : Aᴴ * (B * Bᴴ) * A = Uᴴ * diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)) * Uᴴᴴ := by
    rw [← real_diagonal_square]
    calc Aᴴ * (B * Bᴴ) * A = Aᴴ * B * (Aᴴ * B)ᴴ := by
          rw [conjTranspose_mul, conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = Uᴴ * diagonal (fun i => (s i : ℂ)) * (Vᴴ * V) * (diagonal fun i => (s i : ℂ))ᴴ * Uᴴᴴ := by
          rw [hC, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose V]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hV', Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  obtain ⟨-, -, -, inj, -, -⟩ := product_frame dA dB hJ hUU hK
  obtain ⟨D, hD⟩ : ∃ D : (Fin 3 → ℝ) →ₗ[ℝ] QuarkTables 3, ∀ d : Fin 3 → ℝ, D d =
      tablePoint 0 ((A⁻¹)ᴴ * (Uᴴ * diagonal (fun i => (d i : ℂ)) * Vᴴ)) := by
    refine ⟨{ toFun := fun d => tablePoint 0 ((A⁻¹)ᴴ * (Uᴴ * diagonal (fun i => (d i : ℂ)) * Vᴴ))
              map_add' := fun d d' => ?_
              map_smul' := fun c d => ?_ }, fun d => rfl⟩
    · rw [← point_add, add_zero, ← Matrix.mul_add, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
      simp only [Pi.add_apply, Complex.ofReal_add]
    · rw [RingHom.id_apply, ← point_smul, smul_zero, ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
        ← diagonal_smul]
      congr 5
      ext i
      simp
  refine ⟨D, s, (hs 0).ne', by rw [hD, ← hC, ← Matrix.mul_assoc, uA', Matrix.one_mul], fun v => ?_⟩
  obtain ⟨X, hX⟩ : ∃ X, X = of v.1 * A⁻¹ := ⟨_, rfl⟩
  have hXA : X * A = of v.1 := by rw [hX, Matrix.mul_assoc, uA, Matrix.mul_one]
  obtain ⟨Z, Z', d, hZ, hZ', hM⟩ := split_change (fun i => (hs i).ne') inj (U * (Aᴴ * (of v.2 + Xᴴ * B)) * V)
  refine ⟨d, fun L q turn => ?_⟩
  -- the two turnings are quiet
  have t1 : L (tablePoint 0 (B * (V * Z' * Vᴴ))) = 0 := by
    have h1 := turn 0 (V * Z' * Vᴴ) (by simp) (by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hZ', Matrix.neg_mul, Matrix.mul_neg,
        Matrix.mul_assoc])
    rwa [Matrix.mul_zero] at h1
  obtain ⟨K, hKd⟩ : ∃ K, K = Uᴴ * Z * U := ⟨_, rfl⟩
  have hK' : Kᴴ = -K := by
    rw [hKd, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hZ, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
  have t2 : L (tablePoint 0 ((A⁻¹)ᴴ * (K * (Aᴴ * B)))) = 0 := by
    have h1 := turn K 0 hK' (by simp)
    have h2 := q (A * K * A⁻¹)
    rw [Matrix.mul_zero] at h1
    rw [Matrix.mul_assoc (A * K), uA, Matrix.mul_one, conjTranspose_mul, conjTranspose_mul, hK', Matrix.neg_mul,
      Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, Matrix.mul_assoc] at h2
    have e : tablePoint 0 ((A⁻¹)ᴴ * (K * (Aᴴ * B))) =
        tablePoint (A * K) ((A⁻¹)ᴴ * (K * (Aᴴ * B))) - tablePoint (A * K) 0 := by rw [point_sub, sub_self, sub_zero]
    rw [e, map_sub, h1, h2, sub_zero]
  have e1 : Aᴴ * (of v.2 + Xᴴ * B) = K * (Aᴴ * B) + Aᴴ * B * (V * Z' * Vᴴ) +
      Uᴴ * diagonal (fun i => (d i : ℂ)) * Vᴴ := by
    calc Aᴴ * (of v.2 + Xᴴ * B) = Uᴴ * U * (Aᴴ * (of v.2 + Xᴴ * B)) * (V * Vᴴ) := by
          rw [hU', hV, Matrix.one_mul, Matrix.mul_one]
      _ = Uᴴ * (U * (Aᴴ * (of v.2 + Xᴴ * B)) * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * Z * (U * Uᴴ) * diagonal (fun i => (s i : ℂ)) * Vᴴ +
          Uᴴ * diagonal (fun i => (s i : ℂ)) * (Vᴴ * V) * Z' * Vᴴ +
          Uᴴ * diagonal (fun i => (d i : ℂ)) * Vᴴ := by
        rw [hM, hU, hV', Matrix.mul_one, Matrix.mul_one]
        noncomm_ring
      _ = _ := by
        rw [hKd, hC]
        noncomm_ring
  have e2 : v = tablePoint (X * A) (-(Xᴴ * B)) + (tablePoint 0 ((A⁻¹)ᴴ * (K * (Aᴴ * B))) +
      tablePoint 0 (B * (V * Z' * Vᴴ)) + D d) := by
    have e3 : of v.2 + Xᴴ * B = (A⁻¹)ᴴ * (K * (Aᴴ * B)) + B * (V * Z' * Vᴴ) +
        (A⁻¹)ᴴ * (Uᴴ * diagonal (fun i => (d i : ℂ)) * Vᴴ) := by
      have h1 := congrArg ((A⁻¹)ᴴ * ·) e1
      simp only [Matrix.mul_add, ← Matrix.mul_assoc, uA', Matrix.one_mul] at h1
      simp only [← Matrix.mul_assoc]
      exact h1
    rw [hD, ← point_add, ← point_add, ← point_add, ← e3, hXA, add_zero, add_zero, add_zero, neg_add_cancel_comm_assoc]
    rfl
  conv_lhs => rw [e2]
  rw [map_add, map_add, map_add, q, t1, t2, add_zero, zero_add, zero_add]

/-- The equations `F = 0` are right at every energy of the range `E` as soon as they are right at one. The number `t`
stands for the energy: it is its logarithm, divided by `16 π²`. At `t` the three forces have the strengths `g t`, and
the electrons and neutrinos contribute a number `e t` that is not negative. Between `a` and `b` the two tables of the
quarks change with the energy by the law `R`, and the world stays in `W`. The demand is made for every such history, so
for every world that obeys the equations and not only for ours. -/
def RightAtEveryEnergy {N m : ℕ} (R : EnergyLaw N) (E : Set ℝ) (g : ℝ → Fin 3 → ℝ) (W : Set (QuarkTables N))
    (F : QuarkTables N → Fin m → ℝ) : Prop :=
  ∀ (A B : ℝ → Matrix (Fin N) (Fin N) ℂ) (e : ℝ → ℝ) (a b : ℝ), Set.Ioo a b ⊆ E →
    (∀ t ∈ Set.Ioo a b, 0 ≤ e t ∧ tablePoint (A t) (B t) ∈ W ∧ R (g t) (e t) A B t) →
    ∀ t₀ ∈ Set.Ioo a b, F (tablePoint (A t₀) (B t₀)) = 0 → ∀ t ∈ Set.Ioo a b, F (tablePoint (A t) (B t)) = 0

/-- through every world there is a history -/
private theorem history_exists {N : ℕ} {r s r' s' t₀ : ℝ} {α β : ℝ → QuarkTables N → ℝ}
    {A₀ B₀ : Matrix (Fin N) (Fin N) ℂ}
    (hα : ContDiffAt ℝ 1 (fun x : ℝ × QuarkTables N => α x.1 x.2) (t₀, tablePoint A₀ B₀))
    (hβ : ContDiffAt ℝ 1 (fun x : ℝ × QuarkTables N => β x.1 x.2) (t₀, tablePoint A₀ B₀))
    {O : Set (ℝ × QuarkTables N)} (hO : IsOpen O) (h : (t₀, tablePoint A₀ B₀) ∈ O) :
    ∃ A B : ℝ → Matrix (Fin N) (Fin N) ℂ, A t₀ = A₀ ∧ B t₀ = B₀ ∧ ∃ ε > (0 : ℝ), ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
      (t, tablePoint (A t) (B t)) ∈ O ∧
        RunsAt r s r' s' (α t (tablePoint (A t) (B t))) (β t (tablePoint (A t) (B t))) A B t := by
  have a1 : ∀ i j, ContDiffAt ℝ 1 (fun x : ℝ × QuarkTables N => of x.2.1 i j) (t₀, tablePoint A₀ B₀) := fun i j =>
    (((analytic_tables (N := N)).1 i j).contDiff.comp contDiff_snd).contDiffAt
  have a2 : ∀ i j, ContDiffAt ℝ 1 (fun x : ℝ × QuarkTables N => of x.2.2 i j) (t₀, tablePoint A₀ B₀) := fun i j =>
    (((analytic_tables (N := N)).2 i j).contDiff.comp contDiff_snd).contDiffAt
  have mul : ∀ {f f' : ℝ × QuarkTables N → Matrix (Fin N) (Fin N) ℂ},
      (∀ i j, ContDiffAt ℝ 1 (fun x => f x i j) (t₀, tablePoint A₀ B₀)) →
      (∀ i j, ContDiffAt ℝ 1 (fun x => f' x i j) (t₀, tablePoint A₀ B₀)) →
      ∀ i j, ContDiffAt ℝ 1 (fun x => (f x * f' x) i j) (t₀, tablePoint A₀ B₀) := fun hf hf' i j => by
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun k _ => (hf i k).mul (hf' k j)
  have adj : ∀ {f : ℝ × QuarkTables N → Matrix (Fin N) (Fin N) ℂ},
      (∀ i j, ContDiffAt ℝ 1 (fun x => f x i j) (t₀, tablePoint A₀ B₀)) →
      ∀ i j, ContDiffAt ℝ 1 (fun x => (f x)ᴴ i j) (t₀, tablePoint A₀ B₀) := fun hf i j =>
    Complex.conjCLE.contDiff.contDiffAt.comp _ (hf j i)
  have drift : ∀ {f f' : ℝ × QuarkTables N → Matrix (Fin N) (Fin N) ℂ} {γ : ℝ × QuarkTables N → ℝ} (r s : ℝ),
      (∀ i j, ContDiffAt ℝ 1 (fun x => f x i j) (t₀, tablePoint A₀ B₀)) →
      (∀ i j, ContDiffAt ℝ 1 (fun x => f' x i j) (t₀, tablePoint A₀ B₀)) →
      ContDiffAt ℝ 1 γ (t₀, tablePoint A₀ B₀) →
      ∀ i j, ContDiffAt ℝ 1 (fun x => (energyDrift r s (γ x) (f x) (f' x) * f x) i j) (t₀, tablePoint A₀ B₀) := by
    intro f f' γ r s hf hf' hγ
    refine mul (fun i j => ?_) hf
    simp only [energyDrift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((contDiffAt_const.mul (mul hf (adj hf) i j)).add (contDiffAt_const.mul (mul hf' (adj hf') i j))).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ hγ).mul contDiffAt_const)
  have hf : ContDiffAt ℝ 1 (fun x : ℝ × QuarkTables N => ((1 : ℝ), tablePoint
      (energyDrift r s (α x.1 x.2) (of x.2.1) (of x.2.2) * of x.2.1)
      (energyDrift r' s' (β x.1 x.2) (of x.2.2) (of x.2.1) * of x.2.2))) (t₀, tablePoint A₀ B₀) :=
    contDiffAt_const.prodMk ((contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => drift r s a1 a2 hα i j).prodMk
      (contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => drift r' s' a2 a1 hβ i j))
  obtain ⟨x, hx0, ε, hε, hx⟩ :=
    hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  have mem : t₀ ∈ Set.Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  have time : ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε), (x t).1 = t := by
    intro t ht
    have h1 : ∀ u ∈ Set.Ioo (t₀ - ε) (t₀ + ε), HasDerivAt (fun u => (x u).1 - u) 0 u := fun u hu => by
      have h2 : HasDerivAt (fun u => (x u).1) 1 u :=
        (ContinuousLinearMap.fst ℝ ℝ (QuarkTables N)).hasFDerivAt.comp_hasDerivAt u (hx u hu)
      exact (h2.sub (hasDerivAt_id u)).congr_deriv (sub_self 1)
    have h3 := (convex_Ioo (t₀ - ε) (t₀ + ε)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun u => (x u).1 - u) (fun u hu => (h1 u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(h1 u hu).hasFDerivAt.hasFDerivWithinAt.fderivWithin (isOpen_Ioo.uniqueDiffWithinAt hu)]
        ext
        simp) ht mem
    simp only [hx0, sub_self] at h3
    exact sub_eq_zero.1 h3
  have near : ∀ᶠ t in 𝓝 t₀, x t ∈ O :=
    (hx t₀ mem).continuousAt.eventually_mem (hO.mem_nhds (by rw [hx0]; exact h))
  obtain ⟨δ, hδ, near'⟩ := Metric.eventually_nhds_iff.1 near
  refine ⟨fun t => of (x t).2.1, fun t => of (x t).2.2,
    congrArg (fun y : ℝ × QuarkTables N => of y.2.1) hx0, congrArg (fun y : ℝ × QuarkTables N => of y.2.2) hx0,
    min ε δ, lt_min hε hδ, fun t ht => ?_⟩
  have hm : t ∈ Set.Ioo (t₀ - ε) (t₀ + ε) :=
    ⟨by linarith [ht.1, min_le_left ε δ], by linarith [ht.2, min_le_left ε δ]⟩
  have e1 : (t, tablePoint (of (x t).2.1) (of (x t).2.2)) = x t := Prod.ext (time t hm).symm rfl
  constructor
  · rw [e1]
    refine near' ?_
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1, min_le_right ε δ], by linarith [ht.2, min_le_right ε δ]⟩
  · intro i j
    have h1 := hx t hm
    rw [time t hm] at h1
    have h2 : HasDerivAt (fun u => (x u).2.1) _ t := ((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ ℝ (QuarkTables N))).hasFDerivAt.comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun u => (x u).2.2) _ t := ((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ ℝ (QuarkTables N))).hasFDerivAt.comp_hasDerivAt t h1
    exact ⟨hasDerivAt_pi.1 (hasDerivAt_pi.1 h2 i) j, hasDerivAt_pi.1 (hasDerivAt_pi.1 h3 i) j⟩

/-- equations that are right at every energy stay right at each moment, for the strengths that the forces have -/
private theorem right_at_each_moment {N m : ℕ} {R : EnergyLaw N} {W : Set (QuarkTables N)}
    {F : QuarkTables N → Fin m → ℝ}
    {E : Set ℝ} {g : ℝ → Fin 3 → ℝ} (hF : QuarkEquations W F) (hE : IsOpen E) (hg : ContDiffOn ℝ 1 g E)
    {r s r' s' : ℝ} (α β : (Fin 3 → ℝ) → ℝ → QuarkTables N → ℝ)
    (sα : ∀ e, ContDiff ℝ 1 fun x : (Fin 3 → ℝ) × QuarkTables N => α x.1 e x.2)
    (sβ : ∀ e, ContDiff ℝ 1 fun x : (Fin 3 → ℝ) × QuarkTables N => β x.1 e x.2)
    (law : ∀ (g : Fin 3 → ℝ) (e : ℝ) (A B : ℝ → Matrix (Fin N) (Fin N) ℂ) (t : ℝ), R g e A B t ↔
      RunsAt r s r' s' (α g e (tablePoint (A t) (B t))) (β g e (tablePoint (A t) (B t))) A B t)
    (hR : RightAtEveryEnergy R E g W F) : StayRight R (g '' E) W F := by
  rintro A B _ e t ⟨t₀, ht₀, rfl⟩ he h h0 hr
  have both : ContDiffAt ℝ 1 (fun x : ℝ × QuarkTables N => (g x.1, x.2)) (t₀, tablePoint (A t) (B t)) :=
    (ContDiffAt.comp (t₀, tablePoint (A t) (B t)) (hg.contDiffAt (hE.mem_nhds ht₀)) contDiffAt_fst).prodMk
      contDiffAt_snd
  obtain ⟨A₁, B₁, hA, hB, ε, hε, hist⟩ := history_exists (r := r) (s := s) (r' := r') (s' := s') (t₀ := t₀)
    (α := fun t => α (g t) e) (β := fun t => β (g t) e) (A₀ := A t) (B₀ := B t)
    ((sα e).contDiffAt.comp (t₀, tablePoint (A t) (B t)) both)
    ((sβ e).contDiffAt.comp (t₀, tablePoint (A t) (B t)) both) (hE.prod hF.worlds_open) ⟨ht₀, h⟩
  have mem : t₀ ∈ Set.Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  have zero := hR A₁ B₁ (fun _ => e) (t₀ - ε) (t₀ + ε) (fun u hu => (hist u hu).1.1)
    (fun u hu => ⟨he, (hist u hu).1.2, (law _ _ _ _ _).2 (hist u hu).2⟩) t₀ mem (by rw [hA, hB]; exact h0)
  have h1 : HasDerivAt (fun u => F (tablePoint (A₁ u) (B₁ u))) 0 t₀ :=
    (hasDerivAt_const t₀ (0 : Fin m → ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds mem.1 mem.2] with u hu using zero u hu)
  have run := (hist t₀ mem).2
  have run' := (law _ _ _ _ _).1 hr
  have h2 := (number_changes (fun i j => (run i j).1) (fun i j => (run i j).2)
    (hF.differentiableAt (by rw [hA, hB]; exact h))).unique h1
  rw [hA, hB] at h2
  exact (number_changes (fun i j => (run' i j).1) (fun i j => (run' i j).2) (hF.differentiableAt h)).congr_deriv h2

/-- the sums of the squared masses are smooth -/
private theorem smooth_sums (N : ℕ) :
    (ContDiff ℝ 1 fun x : (Fin 3 → ℝ) × QuarkTables N => (of x.2.1 * (of x.2.1)ᴴ).trace.re) ∧
    ContDiff ℝ 1 fun x : (Fin 3 → ℝ) × QuarkTables N => (of x.2.2 * (of x.2.2)ᴴ).trace.re := by
  have s1 : ∀ i j, ContDiff ℝ 2 fun p : QuarkTables N => of p.1 i j := fun i j => (smooth_tables i j).1
  have s2 : ∀ i j, ContDiff ℝ 2 fun p : QuarkTables N => of p.2 i j := fun i j => (smooth_tables i j).2
  exact ⟨((smooth_trace (smooth_mul s1 (smooth_adjoint s1))).of_le (by norm_num)).comp contDiff_snd,
    ((smooth_trace (smooth_mul s2 (smooth_adjoint s2))).of_le (by norm_num)).comp contDiff_snd⟩

private theorem smooth_strength {N : ℕ} (i : Fin 3) : ContDiff ℝ 1 fun x : (Fin 3 → ℝ) × QuarkTables N => x.1 i :=
  (contDiff_apply ℝ ℝ i).comp contDiff_fst

/-- **With two Higgs fields, one for each kind of quark, or with supersymmetry, there are no independent smooth
equations between the masses and mixings of three families of quarks alone that stay right when the energy changes, to
first order, in a world without a massless quark and with a difference between matter and antimatter.** Independent
means that small changes of the tables can change the numbers in the equations in every direction. An equation that only
says in which of several separate regions the world lies, for example which sign the difference between matter and
antimatter has, is not meant. In more detail: suppose that one or more independent equations are right at every energy
of a range as soon as they are right at one, as `RightAtEveryEnergy` says, in a range above the masses of all particles.
The strengths `g t` are those that the forces have at each energy, and the only demand on them is that one sum of their
squares is not the same at all energies of the range. Then a world that obeys the equations has a massless quark, or
`mixingTable` has there the determinant zero: two quarks of one kind have the same mass, or the mixing does not tell
matter from antimatter. Equations of this kind do exist: a massless quark stays massless, and a world whose mixing does
not tell matter from antimatter keeps that (textbook, not formalised). Not covered are equations that name an energy,
such as those between the masses of particles at rest, equations that also contain the strengths of the forces, and
equations that tie the quarks to other particles, for example to the masses of the electron, the muon and the tau. -/
theorem other_theories_allow_no_equation {m : ℕ} (hm : 0 < m) {W : Set (QuarkTables 3)}
    {F : QuarkTables 3 → Fin m → ℝ} (hF : QuarkEquations W F) {E : Set ℝ} (hE : IsOpen E) {g : ℝ → Fin 3 → ℝ}
    (hg : ContDiffOn ℝ 1 g E)
    (hR : (RightAtEveryEnergy TwoHiggsRuns E g W F ∧ ∃ t ∈ E, ∃ t' ∈ E,
        17 / 20 * g t 0 ^ 2 + 9 / 4 * g t 1 ^ 2 + 8 * g t 2 ^ 2 ≠
          17 / 20 * g t' 0 ^ 2 + 9 / 4 * g t' 1 ^ 2 + 8 * g t' 2 ^ 2) ∨
      (RightAtEveryEnergy SupersymmetryRuns E g W F ∧ ∃ t ∈ E, ∃ t' ∈ E,
        13 / 15 * g t 0 ^ 2 + 3 * g t 1 ^ 2 + 16 / 3 * g t 2 ^ 2 ≠
          13 / 15 * g t' 0 ^ 2 + 3 * g t' 1 ^ 2 + 16 / 3 * g t' 2 ^ 2))
    {A B : Matrix (Fin 3) (Fin 3) ℂ} (h : tablePoint A B ∈ W) (h0 : F (tablePoint A B) = 0) :
    A.det = 0 ∨ B.det = 0 ∨ (mixingTable A B).det = 0 := by
  by_contra hn
  push Not at hn
  refine hm.ne' ?_
  have s1 := (smooth_sums 3).1
  have s2 := (smooth_sums 3).2
  have g0 := smooth_strength (N := 3) 0
  have g1 := smooth_strength (N := 3) 1
  have g2 := smooth_strength (N := 3) 2
  rcases hR with ⟨hR, t, ht, t', ht', hne⟩ | ⟨hR, t, ht, t', ht', hne⟩
  · have hS : StayRight TwoHiggsRuns (g '' E) W F := right_at_each_moment hF hE hg
      (fun g _ p => 3 * (of p.1 * (of p.1)ᴴ).trace.re - (17 / 20 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2))
      (fun g e p => 3 * (of p.2 * (of p.2)ᴴ).trace.re + e - (1 / 4 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2))
      (fun e => by fun_prop) (fun e => by fun_prop) (fun _ _ _ _ _ => Iff.rfl) hR
    obtain ⟨r0, r1, rG⟩ := three_moves hF hS (c := 1 / 2) (by norm_num)
      (p := fun g => 17 / 20 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2)
      (q := fun g => 1 / 4 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2)
      ⟨g t, ⟨t, ht, rfl⟩, g t', ⟨t', ht', rfl⟩, hne⟩
      (fun g e A B t hr => by rwa [show (3 * (1 / 2) : ℝ) = 3 / 2 by norm_num] at hr)
    exact nothing_stays_right hF r0 r1 rG ⟨h, hn⟩ h0
  · have hS : StayRight SupersymmetryRuns (g '' E) W F := right_at_each_moment hF hE hg
      (fun g _ p => 3 * (of p.1 * (of p.1)ᴴ).trace.re - (13 / 15 * g 0 ^ 2 + 3 * g 1 ^ 2 + 16 / 3 * g 2 ^ 2))
      (fun g e p => 3 * (of p.2 * (of p.2)ᴴ).trace.re + e - (7 / 15 * g 0 ^ 2 + 3 * g 1 ^ 2 + 16 / 3 * g 2 ^ 2))
      (fun e => by fun_prop) (fun e => by fun_prop) (fun _ _ _ _ _ => Iff.rfl) hR
    obtain ⟨r0, r1, rG⟩ := three_moves hF hS (c := 1) one_ne_zero
      (p := fun g => 13 / 15 * g 0 ^ 2 + 3 * g 1 ^ 2 + 16 / 3 * g 2 ^ 2)
      (q := fun g => 7 / 15 * g 0 ^ 2 + 3 * g 1 ^ 2 + 16 / 3 * g 2 ^ 2)
      ⟨g t, ⟨t, ht, rfl⟩, g t', ⟨t', ht', rfl⟩, hne⟩ (fun g e A B t hr => by rwa [mul_one] at hr)
    exact nothing_stays_right hF r0 r1 rG ⟨h, hn⟩ h0

/-- three families in the Standard Model: along these changes equations that are right at every energy stay right, in a
world without a massless quark and with a difference between matter and antimatter -/
private theorem standard_quiet {m : ℕ} {W : Set (QuarkTables 3)} {F : QuarkTables 3 → Fin m → ℝ}
    (hF : QuarkEquations W F)
    {E : Set ℝ} (hE : IsOpen E) {g : ℝ → Fin 3 → ℝ} (hg : ContDiffOn ℝ 1 g E)
    (hR : RightAtEveryEnergy StandardModelRuns E g W F) (run : ∃ t ∈ E, ∃ t' ∈ E, g t 0 ^ 2 ≠ g t' 0 ^ 2)
    {A B : Matrix (Fin 3) (Fin 3) ℂ} (h : tablePoint A B ∈ W) (h0 : F (tablePoint A B) = 0) (dA : A.det ≠ 0)
    (dB : B.det ≠ 0) (dJ : (mixingTable A B).det ≠ 0) :
    (∀ X : Matrix (Fin 3) (Fin 3) ℂ, fderiv ℝ F (tablePoint A B) (tablePoint (X * A) (-(Xᴴ * B))) = 0) ∧
      (∀ Z' Z'' : Matrix (Fin 3) (Fin 3) ℂ, Z'ᴴ = -Z' → Z''ᴴ = -Z'' →
        fderiv ℝ F (tablePoint A B) (tablePoint (A * Z') (B * Z'')) = 0) ∧
      fderiv ℝ F (tablePoint A B) (tablePoint 0 B) = 0 := by
  have s1 := (smooth_sums 3).1
  have s2 := (smooth_sums 3).2
  have g0 := smooth_strength (N := 3) 0
  have g1 := smooth_strength (N := 3) 1
  have g2 := smooth_strength (N := 3) 2
  have hS : StayRight StandardModelRuns (g '' E) W F := right_at_each_moment hF hE hg
    (fun g e p => 3 * (of p.1 * (of p.1)ᴴ).trace.re + 3 * (of p.2 * (of p.2)ᴴ).trace.re + e -
      (17 / 20 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2))
    (fun g e p => 3 * (of p.1 * (of p.1)ᴴ).trace.re + 3 * (of p.2 * (of p.2)ᴴ).trace.re + e -
      (1 / 4 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2))
    (fun e => by fun_prop) (fun e => by fun_prop) (fun _ _ _ _ _ => Iff.rfl) hR
  obtain ⟨t, ht, t', ht', hne⟩ := run
  obtain ⟨r0, r1, rS⟩ := standard_moves hF hS ⟨g t, ⟨t, ht, rfl⟩, g t', ⟨t', ht', rfl⟩, hne⟩
  refine ⟨fun X => all_quiet hF r0 r1 rS h h0 dA dB dJ X, fun Z' Z'' hZ' hZ'' => ?_, ?_⟩
  · have h1 := turning_rests hF h h0 (Z := 0) (by simp) hZ' hZ''
    rwa [Matrix.zero_mul, Matrix.zero_mul, zero_add, zero_add] at h1
  · simpa only [term, Word.eval, List.foldl, Int.cast_one, Int.cast_zero, Matrix.one_mul, Matrix.zero_mul] using
      r1 A B h h0

/-- **In the Standard Model at most two independent smooth equations between the masses and mixings of three families of
quarks alone stay right when the energy changes, to first order, in a world without a massless quark and with a
difference between matter and antimatter.** They stay right if they are right at every energy of a range as soon as they
are right at one, as `RightAtEveryEnergy` says. The range lies above the masses of all particles, so above about the
mass of the top quark. The strengths `g t` are those that the forces have at each energy, and the only demand on them is
that the first one is not equally strong at all energies of the range. Two equations are possible
(`two_equations_are_possible`), and every such equation is one about two ratios (`equations_follow_two_ratios`). So a
rule that is right at every energy and speaks only about the masses and mixings of the quarks leaves at least eight
independent combinations of their ten numbers open. Not covered are equations that name an energy, such as those between
the masses of particles at rest. For equations that also name the strengths of the forces or the masses of the electron,
the muon and the tau see `rules_without_one_group_are_few`. -/
theorem standard_model_allows_at_most_two_equations {m : ℕ} {W : Set (QuarkTables 3)} {F : QuarkTables 3 → Fin m → ℝ}
    (hF : QuarkEquations W F) {E : Set ℝ} (hE : IsOpen E) {g : ℝ → Fin 3 → ℝ} (hg : ContDiffOn ℝ 1 g E)
    (hR : RightAtEveryEnergy StandardModelRuns E g W F) (run : ∃ t ∈ E, ∃ t' ∈ E, g t 0 ^ 2 ≠ g t' 0 ^ 2)
    {A B : Matrix (Fin 3) (Fin 3) ℂ} (h : tablePoint A B ∈ W) (h0 : F (tablePoint A B) = 0) (dA : A.det ≠ 0)
    (dB : B.det ≠ 0) (dJ : (mixingTable A B).det ≠ 0) : m ≤ 2 := by
  obtain ⟨q, turn, grow⟩ := standard_quiet hF hE hg hR run h h0 dA dB dJ
  obtain ⟨D, s, hs, hDs, split⟩ := values_left dA dB dJ
  obtain ⟨L, hL⟩ : ∃ L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin m → ℝ), ∀ d, L d = fderiv ℝ F (tablePoint A B) (D d) :=
    ⟨(fderiv ℝ F (tablePoint A B)).toLinearMap ∘ₗ D, fun _ => rfl⟩
  have onto : LinearMap.range L = ⊤ := LinearMap.range_eq_top.2 fun y => by
    obtain ⟨v, hv⟩ := hF.independent _ h h0 y
    obtain ⟨d, hd⟩ := split v
    exact ⟨d, by rw [hL, ← hd _ q turn, hv]⟩
  have h1 := L.finrank_range_add_finrank_ker
  rw [onto, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
  have h2 : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨s, LinearMap.mem_ker.2 (by rw [hL, hDs, grow])⟩, fun h3 => hs (congrFun (congrArg Subtype.val h3) 0)⟩
  omega

/-- a number with the derivative zero along a stretch of a history is the same on the whole stretch -/
private theorem same_on_stretch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ}
    (h : ∀ t ∈ Set.Ioo a b, HasDerivAt f 0 t) {t t' : ℝ} (ht : t ∈ Set.Ioo a b) (ht' : t' ∈ Set.Ioo a b) :
    f t = f t' :=
  (convex_Ioo a b).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun u hu => (h u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [(h u hu).hasFDerivAt.hasFDerivWithinAt.fderivWithin (isOpen_Ioo.uniqueDiffWithinAt hu)]
      ext
      simp) ht ht'

/-- the two ratios of the product table, minus their values in the world `x₀` -/
private noncomputable def twoRatios (x₀ x : QuarkTables 3) (n : Fin 2) : ℝ :=
  powerRatio (n + 2) ((of x.1)ᴴ * of x.2) - powerRatio (n + 2) ((of x₀.1)ᴴ * of x₀.2)

/-- three families in the Standard Model: that the two ratios have the values of a given world are two independent
equations, and they are right at every energy -/
private theorem two_ratios (x₀ : QuarkTables 3) : QuarkEquations (ordinaryWorlds Set.univ) (twoRatios x₀) ∧
    ∀ (E : Set ℝ) (g : ℝ → Fin 3 → ℝ), (∀ t ∈ E, ∀ i, 0 < g t i) →
      RightAtEveryEnergy StandardModelRuns E g (ordinaryWorlds Set.univ) (twoRatios x₀) := by
  obtain ⟨p, hp⟩ : ∃ p : Fin 2 → QuarkTables 3 → ℝ, ∀ n x, p n x = powerRatio (n + 2) ((of x.1)ᴴ * of x.2) :=
    ⟨_, fun _ _ => rfl⟩
  have hp' : ∀ n, p n = fun x => powerRatio (n + 2) ((of x.1)ᴴ * of x.2) := fun n => funext (hp n)
  have st : ∀ n, SteadyNumber StandardModelRuns
      {x : QuarkTables 3 | ((of x.1)ᴴ * of x.2 * ((of x.1)ᴴ * of x.2)ᴴ).trace.re ≠ 0} (p n) := fun n => by
    rw [hp']
    exact product_ratios_are_steady 3 _
  have sub : ∀ x ∈ ordinaryWorlds Set.univ, x ∈
      {x : QuarkTables 3 | ((of x.1)ᴴ * of x.2 * ((of x.1)ᴴ * of x.2)ᴴ).trace.re ≠ 0} := fun x hx h0 => by
    have h1 : ((of x.1)ᴴ * of x.2).det = 0 := by rw [zero_of_trace h0, det_zero]
    rw [det_mul, det_conjTranspose] at h1
    exact mul_ne_zero (star_ne_zero.2 hx.2.1) hx.2.2.1 h1
  have hT : twoRatios x₀ = fun x n => p n x - p n x₀ := by
    funext x n
    rw [hp, hp]
    rfl
  rw [hT]
  refine ⟨⟨ordinaryWorlds_open isOpen_univ, ?_, ?_, ?_⟩, ?_⟩
  · exact contDiffOn_pi.2 fun n => ((st n).smooth.mono sub).sub contDiffOn_const
  · intro x hx _
    obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin 3) (Fin 3) ℂ, A = of x.1 := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin 3) (Fin 3) ℂ, B = of x.2 := ⟨_, rfl⟩
    have hxp : x = tablePoint A B := by rw [hA, hB]; rfl
    have dA' : A.det ≠ 0 := hA ▸ hx.2.1
    have dB' : B.det ≠ 0 := hB ▸ hx.2.2.1
    have dJ' : (A * Aᴴ * (B * Bᴴ) - B * Bᴴ * (A * Aᴴ)).det ≠ 0 := by rw [hA, hB]; exact hx.2.2.2
    have uA' : Aᴴ * (A⁻¹)ᴴ = 1 := by
      rw [← conjTranspose_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 dA'), conjTranspose_one]
    have dC : (Aᴴ * B).det ≠ 0 := by
      rw [det_mul, det_conjTranspose]
      exact mul_ne_zero (star_ne_zero.2 dA') dB'
    obtain ⟨U, V, s, hU, hV, hs, hd⟩ := turned_diagonal dC
    have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
    have hV' : Vᴴ * V = 1 := mul_eq_one_comm.1 hV
    have hUU : Uᴴ * Uᴴᴴ = 1 := by rw [conjTranspose_conjTranspose, hU']
    have hUU' : Uᴴᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose, hU]
    have hC : Aᴴ * B = Uᴴ * diagonal (fun i => (s i : ℂ)) * Vᴴ := by
      rw [← hd]
      calc Aᴴ * B = Uᴴ * U * (Aᴴ * B) * (V * Vᴴ) := by rw [hU', hV, Matrix.one_mul, Matrix.mul_one]
        _ = Uᴴ * (U * (Aᴴ * B) * V) * Vᴴ := by simp only [Matrix.mul_assoc]
    have prod : ∀ d d' : Fin 3 → ℝ, Uᴴ * diagonal (fun i => (d i : ℂ)) * Vᴴ *
        (Uᴴ * diagonal (fun i => (d' i : ℂ)) * Vᴴ)ᴴ = Uᴴ * diagonal (fun i => ((d i * d' i : ℝ) : ℂ)) * Uᴴᴴ := by
      intro d d'
      have e1 : (diagonal fun i => (d' i : ℂ))ᴴ = diagonal fun i => (d' i : ℂ) := by
        rw [diagonal_conjTranspose]
        congr 1
        funext i
        exact Complex.conj_ofReal _
      calc Uᴴ * diagonal (fun i => (d i : ℂ)) * Vᴴ * (Uᴴ * diagonal (fun i => (d' i : ℂ)) * Vᴴ)ᴴ
          = Uᴴ * (diagonal (fun i => (d i : ℂ)) * (Vᴴ * V) * diagonal (fun i => (d' i : ℂ))) * Uᴴᴴ := by
            rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose V, e1]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hV', Matrix.mul_one, diagonal_mul_diagonal]
            simp only [Complex.ofReal_mul]
    have hK : Aᴴ * B * (Aᴴ * B)ᴴ = Uᴴ * diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)) * Uᴴᴴ := by
      rw [hC, prod]
      simp only [pow_two]
    obtain ⟨-, -, -, inj, -, -⟩ := product_frame dA' dB' dJ' hUU (k := fun i => s i ^ 2) (by
      rw [← hK, conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc])
    obtain ⟨D, hD⟩ : ∃ D, D = fderiv ℝ (fun x n => p n x - p n x₀) x := ⟨_, rfl⟩
    have hD' : ∀ n, HasFDerivAt (p n) ((ContinuousLinearMap.proj n).comp D) (tablePoint A B) := fun n => by
      have h1 : DifferentiableAt ℝ (fun x n => p n x - p n x₀) x :=
        ((contDiffOn_pi.2 fun n => ((st n).smooth.mono sub).sub contDiffOn_const).differentiableOn
          (by simp)).differentiableAt ((ordinaryWorlds_open isOpen_univ).mem_nhds hx)
      have h2 := (hasFDerivAt_pi'.1 h1.hasFDerivAt n).add_const (p n x₀)
      simp only [sub_add_cancel] at h2
      rw [hD, ← hxp]
      exact h2
    obtain ⟨L, hL⟩ : ∃ L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), ∀ d : Fin 3 → ℝ, L d =
        D (tablePoint 0 ((A⁻¹)ᴴ * (Uᴴ * diagonal (fun i => (d i : ℂ)) * Vᴴ))) := by
      refine ⟨{ toFun := fun d => D (tablePoint 0 ((A⁻¹)ᴴ * (Uᴴ * diagonal (fun i => (d i : ℂ)) * Vᴴ)))
                map_add' := fun d d' => ?_
                map_smul' := fun c d => ?_ }, fun d => rfl⟩
      · rw [← map_add, ← point_add, add_zero, ← Matrix.mul_add, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
        simp only [Pi.add_apply, Complex.ofReal_add]
      · rw [RingHom.id_apply, ← map_smul, ← point_smul, smul_zero, ← Matrix.mul_smul, ← Matrix.smul_mul,
          ← Matrix.mul_smul, ← diagonal_smul]
        congr 6
        ext i
        simp
    -- where both ratios rest, the three values grow by the same factor
    have ker : ∀ d, L d = 0 → ∃ c : ℝ, c • s = d := by
      intro d h0
      obtain ⟨N, hN⟩ : ∃ N, N = (A⁻¹)ᴴ * (Uᴴ * diagonal (fun i => (d i : ℂ)) * Vᴴ) := ⟨_, rfl⟩
      have hAN : Aᴴ * N = Uᴴ * diagonal (fun i => (d i : ℂ)) * Vᴴ := by
        rw [hN, ← Matrix.mul_assoc Aᴴ, uA', Matrix.one_mul]
      have line : ∀ i j, HasDerivAt (fun u : ℝ => (Aᴴ * (B + u • N)) i j)
          ((Uᴴ * diagonal (fun i => (d i : ℂ)) * Vᴴ) i j) 0 := fun i j => by
        have h1 := straight_line (Aᴴ * B) (Aᴴ * N) i j
        rw [hAN] at h1
        simpa only [Matrix.mul_add, Matrix.mul_smul, hAN] using h1
      have rest : ∀ n : Fin 2, HasDerivAt (fun u : ℝ => powerRatio (n + 2) (Aᴴ * (B + u • N))) 0 0 := by
        intro n
        have h1 := number_changes (f := p n) (F := fun _ => A) (F' := 0) (fun i j => hasDerivAt_const (0 : ℝ) (A i j))
          (straight_line B N) (by
            rw [zero_smul, add_zero]
            exact (hD' n).differentiableAt)
        rw [zero_smul, add_zero, (hD' n).fderiv, ContinuousLinearMap.comp_apply, hN, ← hL, h0, map_zero] at h1
        simp only [hp, ← hN] at h1
        exact h1
      obtain ⟨c, hc⟩ := different_values_grow (V := Uᴴ) (k := fun i => s i ^ 2) line (by
          rw [zero_smul, add_zero]
          exact dC) hUU hUU' (by rw [zero_smul, add_zero]; exact hK) rfl inj (rest 0) (rest 1)
      refine ⟨c, funext fun i => ?_⟩
      have h1 := hc i i rfl
      rw [ite_eq_left rfl, zero_smul, add_zero, hC, prod, prod, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add] at h1
      have h2 : Uᴴᴴ * (Uᴴ * (diagonal fun i => ((d i * s i : ℝ) : ℂ) + ((s i * d i : ℝ) : ℂ)) * Uᴴᴴ) * Uᴴ =
          diagonal fun i => ((d i * s i : ℝ) : ℂ) + ((s i * d i : ℝ) : ℂ) := by
        calc Uᴴᴴ * (Uᴴ * (diagonal fun i => ((d i * s i : ℝ) : ℂ) + ((s i * d i : ℝ) : ℂ)) * Uᴴᴴ) * Uᴴ
            = Uᴴᴴ * Uᴴ * (diagonal fun i => ((d i * s i : ℝ) : ℂ) + ((s i * d i : ℝ) : ℂ)) * (Uᴴᴴ * Uᴴ) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
      rw [h2, diagonal_apply_eq, ← Complex.ofReal_add] at h1
      have h3 := Complex.ofReal_injective h1
      rw [Pi.smul_apply, smul_eq_mul]
      exact mul_right_cancel₀ (hs i).ne' (by linear_combination -h3 / 2)
    have h1 := L.finrank_range_add_finrank_ker
    have h2 : Module.finrank ℝ (LinearMap.ker L) ≤ 1 := by
      by_cases hs0 : s ∈ LinearMap.ker L
      · refine finrank_le_one ⟨s, hs0⟩ fun w => ?_
        obtain ⟨c, hc⟩ := ker w.1 (LinearMap.mem_ker.1 w.2)
        exact ⟨c, Subtype.ext hc⟩
      · refine finrank_le_one 0 fun w => ⟨0, ?_⟩
        obtain ⟨c, hc⟩ := ker w.1 (LinearMap.mem_ker.1 w.2)
        by_cases c0 : c = 0
        · rw [zero_smul]
          refine Subtype.ext ?_
          rw [← hc, c0, zero_smul]
          rfl
        · refine absurd ?_ hs0
          have h3 : s = c⁻¹ • w.1 := by rw [← hc, smul_smul, inv_mul_cancel₀ c0, one_smul]
          rw [h3]
          exact Submodule.smul_mem _ _ w.2
    have onto : LinearMap.range L = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
      rw [Module.finrank_fin_fun] at h1 ⊢
      omega
    intro y
    obtain ⟨d, hd'⟩ := LinearMap.range_eq_top.1 onto y
    exact ⟨_, by rw [← hD, ← hd', hL]⟩
  · intro A B U V V' hU hV hV' h h' h0
    funext n
    have h1 := congrFun h0 n
    change p n _ - p n _ = 0 at h1
    change p n _ - p n _ = 0
    rw [(st n).turned A B U V V' (sub _ h) hU hV hV', h1]
  · intro E g pos A B e a b hE hist t₀ ht₀ h0 t ht
    funext n
    have h1 := congrFun h0 n
    change p n _ - p n _ = 0 at h1
    change p n _ - p n _ = 0
    rw [same_on_stretch (f := fun u => p n (tablePoint (A u) (B u))) (fun u hu => (st n).steady A B (g u) (e u) u
      (pos u (hE hu)) (hist u hu).1 (sub _ (hist u hu).2.1) (hist u hu).2.2) ht ht₀, h1]

/-- **In the Standard Model two independent smooth equations between the quarks' masses and mixings alone stay right
when the energy changes, to first order, and such a pair holds in every world of three families without a massless quark
and with a difference between matter and antimatter.** The pair belongs to the world: it says that the two ratios of
`product_ratios_are_steady` have the values that they have in this world. Harrison, Krishnan and Scott wrote two such
numbers down in 2010. With `standard_model_allows_at_most_two_equations` this makes two the largest number. Nothing here
says which values the two ratios should have. -/
theorem two_equations_are_possible {A₀ B₀ : Matrix (Fin 3) (Fin 3) ℂ} (dA : A₀.det ≠ 0) (dB : B₀.det ≠ 0)
    (dJ : (mixingTable A₀ B₀).det ≠ 0) : ∃ (W : Set (QuarkTables 3)) (F : QuarkTables 3 → Fin 2 → ℝ),
      QuarkEquations W F ∧ tablePoint A₀ B₀ ∈ W ∧ F (tablePoint A₀ B₀) = 0 ∧
        ∀ (E : Set ℝ) (g : ℝ → Fin 3 → ℝ), (∀ t ∈ E, ∀ i, 0 < g t i) →
          RightAtEveryEnergy StandardModelRuns E g W F :=
  ⟨ordinaryWorlds Set.univ, twoRatios (tablePoint A₀ B₀), (two_ratios _).1, ⟨trivial, dA, dB, dJ⟩,
    funext fun _ => sub_self _, (two_ratios _).2⟩

/-- near a zero of independent equations every point has a zero as close as the values of the equations are small -/
private theorem zero_nearby {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ}
    {F : E → Fin m → ℝ} {F' : E →L[ℝ] Fin m → ℝ} {p : E} (hF : HasStrictFDerivAt F F' p)
    (onto : Function.Surjective F') (h0 : F p = 0) {s : Set E} (hs : s ∈ 𝓝 p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 p, ∃ z ∈ s, F z = 0 ∧ ‖z - y‖ ≤ C * ‖F y‖ := by
  have hr : F'.range = ⊤ := LinearMap.range_eq_top.2 onto
  obtain ⟨N, hN⟩ : ∃ N, N = F'.nonlinearRightInverseOfSurjective hr := ⟨_, rfl⟩
  have pos : 0 < N.nnnorm := hN ▸ F'.nonlinearRightInverseOfSurjective_nnnorm_pos hr
  obtain ⟨s₁, hs₁, lin⟩ := hF.approximates_deriv_on_nhds (c := N.nnnorm⁻¹ / 2) (Or.inr (half_pos (inv_pos.2 pos)))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hs hs₁)
  have pos' : (0 : ℝ) < N.nnnorm := by exact_mod_cast pos
  refine ⟨2 * N.nnnorm, by positivity, ?_⟩
  have small : ∀ᶠ y in 𝓝 p, 2 * N.nnnorm * ‖F y‖ < δ / 2 := by
    have h1 : Tendsto (fun y => 2 * (N.nnnorm : ℝ) * ‖F y‖) (𝓝 p) (𝓝 (2 * N.nnnorm * ‖F p‖)) :=
      hF.continuousAt.norm.const_mul _
    rw [h0, norm_zero, mul_zero] at h1
    exact h1.eventually_lt_const (half_pos hδ)
  filter_upwards [small, Metric.ball_mem_nhds p (half_pos hδ)] with y hy hyp
  have sub : Metric.closedBall y (2 * N.nnnorm * ‖F y‖) ⊆ s ∩ s₁ := by
    refine fun z hz => hball ?_
    have h1 := Metric.mem_closedBall.1 hz
    have h2 := Metric.mem_ball.1 hyp
    exact Metric.mem_ball.2 (by linarith [dist_triangle z y p])
  have h1 := lin.surjOn_closedBall_of_nonlinearRightInverse N (ε := 2 * N.nnnorm * ‖F y‖) (by positivity)
    (sub.trans Set.inter_subset_right)
  obtain ⟨z, hz, hz0⟩ := h1 (show (0 : Fin m → ℝ) ∈ _ by
    rw [Metric.mem_closedBall, dist_zero_left]
    refine le_of_eq ?_
    push_cast
    field_simp
    norm_num)
  refine ⟨z, (sub hz).1, hz0, ?_⟩
  rw [← dist_eq_norm]
  exact Metric.mem_closedBall.1 hz

/-- near a zero: along the directions in which `G` rests the equations change only as much as they are wrong -/
private theorem small_change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {m k : ℕ}
    {O : Set E}
    {F : E → Fin m → ℝ} {G : E → Fin k → ℝ} (hO : IsOpen O) (sF : ContDiffOn ℝ 2 F O) (sG : ContDiffOn ℝ 2 G O)
    (ontoF : ∀ x ∈ O, F x = 0 → Function.Surjective (fderiv ℝ F x))
    (ontoG : ∀ x ∈ O, Function.Surjective (fderiv ℝ G x))
    (keep : ∀ x ∈ O, F x = 0 → ∀ v, fderiv ℝ G x v = 0 → fderiv ℝ F x v = 0) {p : E} (hp : p ∈ O) (h0 : F p = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ y in 𝓝 p, ∀ v, fderiv ℝ G y v = 0 → ‖fderiv ℝ F y v‖ ≤ K * ‖F y‖ * ‖v‖ := by
  have cF := sF.contDiffAt (hO.mem_nhds hp)
  have cG := sG.contDiffAt (hO.mem_nhds hp)
  have dF : ContDiffAt ℝ 1 (fderiv ℝ F) p := cF.fderiv_right (m := 1) (by norm_num)
  have dG : ContDiffAt ℝ 1 (fderiv ℝ G) p := cG.fderiv_right (m := 1) (by norm_num)
  obtain ⟨L₁, s₁, hs₁, lipF⟩ := dF.exists_lipschitzOnWith
  obtain ⟨L₂, s₂, hs₂, lipG⟩ := dG.exists_lipschitzOnWith
  obtain ⟨R₀, hR₀⟩ := (fderiv ℝ G p).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (ontoG p hp))
  obtain ⟨R, hR⟩ : ∃ R : (Fin k → ℝ) →L[ℝ] E, ∀ w, fderiv ℝ G p (R w) = w :=
    ⟨LinearMap.toContinuousLinearMap R₀, fun w => LinearMap.congr_fun hR₀ w⟩
  have hs₃ : ∀ᶠ z in 𝓝 p, ‖fderiv ℝ G z - fderiv ℝ G p‖ * ‖R‖ < 1 / 2 := by
    have h1 : Tendsto (fun z => ‖fderiv ℝ G z - fderiv ℝ G p‖ * ‖R‖) (𝓝 p)
        (𝓝 (‖fderiv ℝ G p - fderiv ℝ G p‖ * ‖R‖)) :=
      ((dG.continuousAt.tendsto.sub_const _).norm).mul_const _
    rw [sub_self, norm_zero, zero_mul] at h1
    exact h1.eventually_lt_const (by norm_num)
  have hs₄ : ∀ᶠ z in 𝓝 p, ‖fderiv ℝ F z‖ < ‖fderiv ℝ F p‖ + 1 :=
    dF.continuousAt.norm.tendsto.eventually_lt_const (lt_add_one _)
  obtain ⟨C, hC, near⟩ := zero_nearby (cF.hasStrictFDerivAt (by norm_num)) (ontoF p hp h0) h0
    (inter_mem (inter_mem (hO.mem_nhds hp) (inter_mem hs₁ hs₂)) (inter_mem hs₃ hs₄))
  refine ⟨(L₁ + (‖fderiv ℝ F p‖ + 1) * (‖R‖ * (2 * L₂))) * C, by positivity, ?_⟩
  filter_upwards [near, hs₁, hs₂] with y hy hy₁ hy₂ v hv
  obtain ⟨z, ⟨⟨hzO, hz₁, hz₂⟩, hz₃, hz₄⟩, hz0, hzy⟩ := hy
  change ‖fderiv ℝ G z - fderiv ℝ G p‖ * ‖R‖ < 1 / 2 at hz₃
  change ‖fderiv ℝ F z‖ < ‖fderiv ℝ F p‖ + 1 at hz₄
  have hu : ‖fderiv ℝ G z v‖ ≤ L₂ * ‖z - y‖ * ‖v‖ := by
    have h1 : fderiv ℝ G z v = (fderiv ℝ G z - fderiv ℝ G y) v := by
      rw [_root_.sub_apply, hv, sub_zero]
    rw [h1]
    refine ((fderiv ℝ G z - fderiv ℝ G y).le_opNorm v).trans ?_
    have h2 := lipG.dist_le_mul z hz₂ y hy₂
    rw [dist_eq_norm, dist_eq_norm] at h2
    gcongr
  have two : ∀ w, ‖w‖ ≤ 2 * ‖fderiv ℝ G z (R w)‖ := by
    intro w
    have h1 : w = fderiv ℝ G z (R w) - (fderiv ℝ G z - fderiv ℝ G p) (R w) := by
      rw [_root_.sub_apply, hR, sub_sub_cancel]
    have h2 : ‖(fderiv ℝ G z - fderiv ℝ G p) (R w)‖ ≤ 1 / 2 * ‖w‖ := by
      calc ‖(fderiv ℝ G z - fderiv ℝ G p) (R w)‖ ≤ ‖fderiv ℝ G z - fderiv ℝ G p‖ * (‖R‖ * ‖w‖) :=
            ((fderiv ℝ G z - fderiv ℝ G p).le_opNorm _).trans (by gcongr; exact R.le_opNorm w)
        _ = ‖fderiv ℝ G z - fderiv ℝ G p‖ * ‖R‖ * ‖w‖ := by ring
        _ ≤ 1 / 2 * ‖w‖ := by gcongr
    have h3 := norm_sub_le (fderiv ℝ G z (R w)) ((fderiv ℝ G z - fderiv ℝ G p) (R w))
    rw [← h1] at h3
    linarith
  obtain ⟨T, hT⟩ : ∃ T : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ), ∀ w, T w = fderiv ℝ G z (R w) :=
    ⟨((fderiv ℝ G z).comp R).toLinearMap, fun _ => rfl⟩
  have inj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun w hw => norm_le_zero_iff.1 ?_
    have h1 := two w
    rwa [← hT, hw, norm_zero, mul_zero] at h1
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 inj (fderiv ℝ G z v)
  have hw' : fderiv ℝ F z v = fderiv ℝ F z (R w) := by
    have h1 := keep z hzO hz0 (v - R w) (by rw [map_sub, ← hT, hw, sub_self])
    rwa [map_sub, sub_eq_zero] at h1
  have hzv : ‖fderiv ℝ F z v‖ ≤ (‖fderiv ℝ F p‖ + 1) * (‖R‖ * (2 * (L₂ * ‖z - y‖ * ‖v‖))) := by
    rw [hw']
    refine ((fderiv ℝ F z).le_opNorm _).trans ?_
    have h1 : ‖w‖ ≤ 2 * (L₂ * ‖z - y‖ * ‖v‖) := by
      have h2 := two w
      rw [← hT, hw] at h2
      linarith
    exact mul_le_mul hz₄.le ((R.le_opNorm w).trans (by gcongr)) (norm_nonneg _) (by positivity)
  have hyz : ‖(fderiv ℝ F y - fderiv ℝ F z) v‖ ≤ L₁ * ‖z - y‖ * ‖v‖ := by
    refine ((fderiv ℝ F y - fderiv ℝ F z).le_opNorm v).trans ?_
    have h2 := lipF.dist_le_mul y hy₁ z hz₁
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev y z] at h2
    gcongr
  calc ‖fderiv ℝ F y v‖ = ‖(fderiv ℝ F y - fderiv ℝ F z) v + fderiv ℝ F z v‖ := by
        rw [_root_.sub_apply, sub_add_cancel]
    _ ≤ L₁ * ‖z - y‖ * ‖v‖ + (‖fderiv ℝ F p‖ + 1) * (‖R‖ * (2 * (L₂ * ‖z - y‖ * ‖v‖))) :=
        (norm_add_le _ _).trans (add_le_add hyz hzv)
    _ = (L₁ + (‖fderiv ℝ F p‖ + 1) * (‖R‖ * (2 * L₂))) * ‖z - y‖ * ‖v‖ := by ring
    _ ≤ (L₁ + (‖fderiv ℝ F p‖ + 1) * (‖R‖ * (2 * L₂))) * (C * ‖F y‖) * ‖v‖ := by gcongr
    _ = (L₁ + (‖fderiv ℝ F p‖ + 1) * (‖R‖ * (2 * L₂))) * C * ‖F y‖ * ‖v‖ := by ring

/-- along a path on which `G` rests, equations that are right at one point are right everywhere -/
private theorem right_along_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {m k : ℕ}
    {O : Set E}
    {F : E → Fin m → ℝ} {G : E → Fin k → ℝ} (hO : IsOpen O) (sF : ContDiffOn ℝ 2 F O) (sG : ContDiffOn ℝ 2 G O)
    (ontoF : ∀ x ∈ O, F x = 0 → Function.Surjective (fderiv ℝ F x))
    (ontoG : ∀ x ∈ O, Function.Surjective (fderiv ℝ G x))
    (keep : ∀ x ∈ O, F x = 0 → ∀ v, fderiv ℝ G x v = 0 → fderiv ℝ F x v = 0) {c : ℝ → E} (hc : ContDiff ℝ 1 c)
    (inside : ∀ t, c t ∈ O) (rest : ∀ t, G (c t) = G (c 0)) (h0 : F (c 0) = 0) (t : ℝ) : F (c t) = 0 := by
  have hc' : ∀ t, HasDerivAt c (deriv c t) t := fun t => (hc.differentiable (by norm_num) t).hasDerivAt
  have dF : ∀ t, HasDerivAt (fun u => F (c u)) (fderiv ℝ F (c t) (deriv c t)) t := fun t =>
    ((sF.contDiffAt (hO.mem_nhds (inside t))).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hc' t)
  have dG : ∀ t, fderiv ℝ G (c t) (deriv c t) = 0 := fun t => by
    have h1 : HasDerivAt (fun u => G (c u)) (fderiv ℝ G (c t) (deriv c t)) t :=
      ((sG.contDiffAt (hO.mem_nhds (inside t))).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hc' t)
    have h2 : (fun u => G (c u)) = fun _ => G (c 0) := funext rest
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const _ _)
  have cont : Continuous fun u => F (c u) := continuous_iff_continuousAt.2 fun t => (dF t).continuousAt
  have isOpen : IsOpen {t | F (c t) = 0} := by
    refine isOpen_iff_mem_nhds.2 fun t₀ ht₀ => ?_
    obtain ⟨K, hK, near⟩ := small_change hO sF sG ontoF ontoG keep (inside t₀) ht₀
    have cd : Continuous (deriv c) := hc.continuous_deriv le_rfl
    have h1 := hc.continuous.continuousAt.eventually near
    have h2 : ∀ᶠ t in 𝓝 t₀, ‖deriv c t‖ < ‖deriv c t₀‖ + 1 :=
      cd.norm.continuousAt.tendsto.eventually_lt_const (lt_add_one _)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
    refine Metric.mem_nhds_iff.2 ⟨ε / 2, half_pos hε, fun t ht => ?_⟩
    have side : ∀ σ : ℝ, |σ| = 1 → ∀ x ∈ Set.Icc 0 (ε / 2), F (c (t₀ + σ * x)) = 0 := by
      intro σ hσ
      have hd : ∀ x, HasDerivAt (fun x => F (c (t₀ + σ * x))) (σ • fderiv ℝ F (c (t₀ + σ * x)) (deriv c (t₀ + σ * x)))
          x := fun x => by
        have h3 : HasDerivAt (fun x => t₀ + σ * x) σ x := by
          exact (((hasDerivAt_id x).const_mul σ).const_add t₀).congr_deriv (mul_one σ)
        exact (dF (t₀ + σ * x)).scomp x h3
      refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K * (‖deriv c t₀‖ + 1))
        (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt)
        (by rw [mul_zero, add_zero]; exact ht₀) fun x hx => ?_
      obtain ⟨h3, h4⟩ := hball (y := t₀ + σ * x) (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_mul, hσ, one_mul, abs_of_nonneg hx.1]
        linarith [hx.2])
      rw [norm_smul, Real.norm_eq_abs, hσ, one_mul]
      calc _ ≤ K * ‖F (c (t₀ + σ * x))‖ * ‖deriv c (t₀ + σ * x)‖ := h3 _ (dG _)
        _ ≤ K * ‖F (c (t₀ + σ * x))‖ * (‖deriv c t₀‖ + 1) := by gcongr
        _ = _ := by ring
    have h3 := Metric.mem_ball.1 ht
    rw [Real.dist_eq] at h3
    rcases le_total t₀ t with h | h
    · have h4 := side 1 abs_one (t - t₀) ⟨by linarith, by linarith [le_abs_self (t - t₀)]⟩
      rwa [one_mul, add_sub_cancel] at h4
    · have h4 := side (-1) (by rw [abs_neg, abs_one]) (t₀ - t) ⟨by linarith, by linarith [neg_le_abs (t - t₀)]⟩
      rwa [neg_one_mul, neg_sub, add_sub_cancel] at h4
  have all := IsClopen.eq_univ ⟨isClosed_eq cont continuous_const, isOpen⟩ ⟨0, h0⟩
  exact (Set.ext_iff.1 all t).2 trivial

/-- three families, in a world without a massless quark and with a difference between matter and antimatter: a linear
map on the tables that sees neither the moves that leave the product table alone, nor turnings of the right-handed
quarks, nor a growth of the down-type table, does not see any change along which the two ratios rest -/
private theorem ratios_fix {m : ℕ} {x : QuarkTables 3} (hx : x ∈ ordinaryWorlds Set.univ)
    {T : QuarkTables 3 →L[ℝ] Fin m → ℝ}
    (q : ∀ X : Matrix (Fin 3) (Fin 3) ℂ, T (tablePoint (X * of x.1) (-(Xᴴ * of x.2))) = 0)
    (turn : ∀ Z' Z'' : Matrix (Fin 3) (Fin 3) ℂ, Z'ᴴ = -Z' → Z''ᴴ = -Z'' →
      T (tablePoint (of x.1 * Z') (of x.2 * Z'')) = 0) (grow : T (tablePoint 0 (of x.2)) = 0) {v : QuarkTables 3}
    (hv : fderiv ℝ (twoRatios x) x v = 0) : T v = 0 := by
  obtain ⟨-, dA, dB, dJ⟩ := id hx
  obtain ⟨qG, tG, gG⟩ := standard_quiet (two_ratios x).1 isOpen_univ (g := fun t _ => Real.exp t)
    (contDiff_pi.2 fun _ => Real.contDiff_exp).contDiffOn
    ((two_ratios x).2 _ _ fun t _ _ => Real.exp_pos t)
    ⟨0, trivial, 1, trivial, fun h => by
      have h1 := Real.exp_injective ((pow_left_inj₀ (Real.exp_pos 0).le (Real.exp_pos 1).le two_ne_zero).1 h)
      exact zero_ne_one h1⟩ (A := of x.1) (B := of x.2) hx (funext fun _ => sub_self _) dA dB dJ
  obtain ⟨D, s, hs, hDs, split⟩ := values_left dA dB dJ
  obtain ⟨L, hL⟩ : ∃ L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), ∀ d, L d = fderiv ℝ (twoRatios x) x (D d) :=
    ⟨(fderiv ℝ (twoRatios x) x).toLinearMap ∘ₗ D, fun _ => rfl⟩
  have onto : LinearMap.range L = ⊤ := LinearMap.range_eq_top.2 fun y => by
    obtain ⟨u, hu⟩ := (two_ratios x).1.independent x hx (funext fun _ => sub_self _) y
    obtain ⟨d, hd⟩ := split u
    exact ⟨d, by rw [hL, ← hu]; exact (hd _ qG tG).symm⟩
  have h1 := L.finrank_range_add_finrank_ker
  rw [onto, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
  obtain ⟨d, hd⟩ := split v
  have hs' : s ∈ LinearMap.ker L := LinearMap.mem_ker.2 (by rw [hL, hDs]; exact gG)
  have hd' : d ∈ LinearMap.ker L := LinearMap.mem_ker.2 (by rw [hL, ← hv]; exact (hd _ qG tG).symm)
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (show Module.finrank ℝ (LinearMap.ker L) = 1 by omega)
    (x := ⟨s, hs'⟩) (fun h3 => hs (congrFun (congrArg Subtype.val h3) 0)) ⟨d, hd'⟩
  have hc' : c • s = d := congrArg Subtype.val hc
  refine (hd T q turn).trans ?_
  rw [← hc', map_smul, map_smul, hDs]
  exact (congrArg (c • ·) grow).trans (smul_zero c)

/-- three families in the Standard Model: a change along which the two ratios rest does not disturb any equation that is
right at every energy, in a world without a massless quark and with a difference between matter and antimatter -/
private theorem ratios_rest {m : ℕ} {W : Set (QuarkTables 3)} {F : QuarkTables 3 → Fin m → ℝ} (hF : QuarkEquations W F)
    {E : Set ℝ} (hE : IsOpen E) {g : ℝ → Fin 3 → ℝ} (hg : ContDiffOn ℝ 1 g E)
    (hR : RightAtEveryEnergy StandardModelRuns E g W F) (run : ∃ t ∈ E, ∃ t' ∈ E, g t 0 ^ 2 ≠ g t' 0 ^ 2)
    {x : QuarkTables 3} (hx : x ∈ ordinaryWorlds W) (h0 : F x = 0) {v : QuarkTables 3}
    (hv : fderiv ℝ (twoRatios x) x v = 0) : fderiv ℝ F x v = 0 := by
  obtain ⟨hW, dA, dB, dJ⟩ := hx
  obtain ⟨q, turn, grow⟩ := standard_quiet hF hE hg hR run (A := of x.1) (B := of x.2) hW h0 dA dB dJ
  exact ratios_fix ⟨trivial, dA, dB, dJ⟩ q turn grow hv

/-- the changes of the two ratios do not depend on the world they are compared with -/
private theorem ratios_slope_same (x₀ x : QuarkTables 3) : fderiv ℝ (twoRatios x₀) = fderiv ℝ (twoRatios x) := by
  have e : twoRatios x₀ = fun y => twoRatios x y + twoRatios x₀ x := by
    funext y n
    simp only [twoRatios, Pi.add_apply]
    ring
  rw [e]
  funext y
  exact fderiv_add_const _

/-- **In the Standard Model all independent smooth equations between the masses and mixings of three families of quarks
alone that stay right when the energy changes, to first order, follow two ratios, in worlds without a massless quark and
with a difference between matter and antimatter.** The two are the ratios of the three values of the product table
`Aᴴ * B`. That an equation follows them means: if one world obeys it, so does every other world that can be reached from
there on a path of such worlds on which the two ratios keep their values. So an equation of this kind can speak about
these two ratios only, and, if the worlds on which it is written down fall into separate regions, about the region in
which the world lies. The demands on the range of energies and on the strengths `g t` are those of
`standard_model_allows_at_most_two_equations`. -/
theorem equations_follow_two_ratios {m : ℕ} {W : Set (QuarkTables 3)} {F : QuarkTables 3 → Fin m → ℝ}
    (hF : QuarkEquations W F) {E : Set ℝ} (hE : IsOpen E) {g : ℝ → Fin 3 → ℝ} (hg : ContDiffOn ℝ 1 g E)
    (hR : RightAtEveryEnergy StandardModelRuns E g W F) (run : ∃ t ∈ E, ∃ t' ∈ E, g t 0 ^ 2 ≠ g t' 0 ^ 2)
    {A B : ℝ → Matrix (Fin 3) (Fin 3) ℂ} (smooth : ContDiff ℝ 1 fun t => tablePoint (A t) (B t))
    (h : ∀ t, tablePoint (A t) (B t) ∈ W) (dA : ∀ t, (A t).det ≠ 0) (dB : ∀ t, (B t).det ≠ 0)
    (dJ : ∀ t, (mixingTable (A t) (B t)).det ≠ 0)
    (h2 : ∀ t, powerRatio 2 ((A t)ᴴ * B t) = powerRatio 2 ((A 0)ᴴ * B 0))
    (h3 : ∀ t, powerRatio 3 ((A t)ᴴ * B t) = powerRatio 3 ((A 0)ᴴ * B 0))
    (h0 : F (tablePoint (A 0) (B 0)) = 0) (t : ℝ) : F (tablePoint (A t) (B t)) = 0 := by
  have sub : ordinaryWorlds W ⊆ W := fun x hx => hx.1
  have sub' : ordinaryWorlds W ⊆ ordinaryWorlds Set.univ := fun x hx => ⟨trivial, hx.2⟩
  refine right_along_path (G := twoRatios (tablePoint (A 0) (B 0))) (ordinaryWorlds_open hF.worlds_open)
    (hF.smooth.mono sub) ((two_ratios _).1.smooth.mono sub') (fun x hx => hF.independent x hx.1)
    (fun x hx => ?_) (fun x hx hx0 v hv => ?_) smooth (fun t => ⟨h t, dA t, dB t, dJ t⟩) (fun t => funext fun n => ?_)
    h0 t
  · rw [ratios_slope_same _ x]
    exact (two_ratios x).1.independent x (sub' hx) (funext fun _ => sub_self _)
  · rw [ratios_slope_same _ x] at hv
    exact ratios_rest hF hE hg hR run hx hx0 hv
  · fin_cases n
    · exact congrArg (· - _) (h2 t)
    · exact congrArg (· - _) (h3 t)

/-- `F = 0` stands for `m` equations between `N` masses alone that are right at every energy as soon as they are right
at one. They are written down for the worlds in the open set `W`, where `F` has continuous second derivatives, and they
are independent: at a world that obeys them, small changes of the masses can change the `m` numbers `F` in every
direction. Between `t₁` and `t₂` the masses change by the equation of first order for the electron, the muon and the
tau, if the neutrinos have no mass or are their own antiparticles. The number `a t` collects everything that treats the
families alike, such as the forces and the quarks, and the demand is made for every such number. -/
structure LeptonEquations {N m : ℕ} (r : ℝ) (W : Set (Fin N → ℝ)) (F : (Fin N → ℝ) → Fin m → ℝ) : Prop where
  worlds_open : IsOpen W
  smooth : ContDiffOn ℝ 2 F W
  independent : ∀ x ∈ W, F x = 0 → Function.Surjective (fderiv ℝ F x)
  right : ∀ (x : ℝ → Fin N → ℝ) (a : ℝ → ℝ) (t₁ t₂ : ℝ),
    (∀ t ∈ Set.Ioo t₁ t₂, x t ∈ W ∧ ∀ i, HasDerivAt (fun u => x u i) ((r * x t i ^ 2 + a t) * x t i) t) →
      ∀ t₀ ∈ Set.Ioo t₁ t₂, F (x t₀) = 0 → ∀ t ∈ Set.Ioo t₁ t₂, F (x t) = 0

/-- equations that are right along every history of a law stay right at each moment along the change that it gives -/
private theorem right_at_once {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ}
    {F : E → Fin m → ℝ} {W : Set E} (hW : IsOpen W) {X : E → E} (sX : ContDiff ℝ 1 X)
    (right : ∀ (x : ℝ → E) (t₁ t₂ : ℝ), (∀ t ∈ Set.Ioo t₁ t₂, x t ∈ W ∧ HasDerivAt x (X (x t)) t) →
      ∀ t₀ ∈ Set.Ioo t₁ t₂, F (x t₀) = 0 → ∀ t ∈ Set.Ioo t₁ t₂, F (x t) = 0)
    {x : E} (hx : x ∈ W) (h0 : F x = 0) (hd : DifferentiableAt ℝ F x) : fderiv ℝ F x (X x) = 0 := by
  obtain ⟨y, hy0, ε, hε, hy⟩ :=
    (sX.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have mem : (0 : ℝ) ∈ Set.Ioo (0 - ε) (0 + ε) := ⟨by linarith, by linarith⟩
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), y t ∈ W :=
    (hy 0 mem).continuousAt.eventually_mem (hW.mem_nhds (by rw [hy0]; exact hx))
  obtain ⟨δ, hδ, near'⟩ := Metric.eventually_nhds_iff.1 near
  have small : ∀ t ∈ Set.Ioo (-min ε δ) (min ε δ), t ∈ Set.Ioo (0 - ε) (0 + ε) ∧ y t ∈ W := fun t ht =>
    ⟨⟨by linarith [ht.1, min_le_left ε δ], by linarith [ht.2, min_le_left ε δ]⟩, near' (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, min_le_right ε δ], by linarith [ht.2, min_le_right ε δ]⟩)⟩
  have mem' : (0 : ℝ) ∈ Set.Ioo (-min ε δ) (min ε δ) :=
    ⟨neg_lt_zero.2 (lt_min hε hδ), lt_min hε hδ⟩
  have zero := right y _ _ (fun t ht => ⟨(small t ht).2, hy t (small t ht).1⟩) 0 mem' (by rw [hy0]; exact h0)
  have h1 : HasDerivAt (fun u => F (y u)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : Fin m → ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds mem'.1 mem'.2] with u hu using zero u hu)
  have h2 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [hy0]; exact hd.hasFDerivAt) (hy 0 mem)
  rw [hy0] at h2
  exact h2.unique h1

/-- the two changes of the masses along which the equations stay right -/
private theorem lepton_moves {N m : ℕ} {r : ℝ} (hr : r ≠ 0) {W : Set (Fin N → ℝ)} {F : (Fin N → ℝ) → Fin m → ℝ}
    (hF : LeptonEquations r W F) {x : Fin N → ℝ} (hx : x ∈ W) (h0 : F x = 0) :
    fderiv ℝ F x x = 0 ∧ fderiv ℝ F x (fun i => x i ^ 3) = 0 := by
  -- along every move of this kind the equations stay right
  have move : ∀ a : ℝ, fderiv ℝ F x (fun i => (r * x i ^ 2 + a) * x i) = 0 := fun a =>
    right_at_once hF.worlds_open (X := fun y i => (r * y i ^ 2 + a) * y i) (by fun_prop)
      (fun x t₁ t₂ h => hF.right x (fun _ => a) t₁ t₂ fun t ht => ⟨(h t ht).1, hasDerivAt_pi.1 (h t ht).2⟩) hx h0
      ((hF.smooth.contDiffAt (hF.worlds_open.mem_nhds hx)).differentiableAt (by norm_num))
  have scale : fderiv ℝ F x x = 0 := by
    have h1 := congrArg₂ (· - ·) (move 1) (move 0)
    simp only [← map_sub, sub_self] at h1
    refine Eq.trans (congrArg _ ?_) h1
    funext i
    simp only [Pi.sub_apply]
    ring
  have cube : fderiv ℝ F x (fun i => x i ^ 3) = 0 := by
    have h1 := move 0
    have e : (fun i => (r * x i ^ 2 + 0) * x i) = r • fun i => x i ^ 3 := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, map_smul] at h1
    exact (smul_eq_zero.1 h1).resolve_left hr
  exact ⟨scale, cube⟩

/-- **If the neutrinos have no mass or are their own antiparticles, at most one independent smooth equation between the
masses of the electron, the muon and the tau alone stays right when the energy changes, to first order in the Standard
Model and with supersymmetry, as long as two of the masses are different and not zero.** For `N` families there are at
most `N - 2` independent ones. One is possible (`one_lepton_equation_is_possible`). If all three masses are positive and
those of the muon and the tau differ, as in nature, every such equation is one about a single ratio
(`lepton_equations_follow_one_ratio`). Without this condition there are others: an electron without mass stays without
mass. Koide's relation is none of them, because his number grows with the energy (`koide_number_grows`). It is meant for
the particles at rest, each at its own energy, and equations of that kind are not covered. -/
theorem lepton_masses_allow_at_most_one_equation {N m : ℕ} {r : ℝ} (hr : r ≠ 0) {W : Set (Fin N → ℝ)}
    {F : (Fin N → ℝ) → Fin m → ℝ} (hF : LeptonEquations r W F) {x : Fin N → ℝ} (hx : x ∈ W) (h0 : F x = 0)
    {i j : Fin N} (hi : 0 < x i) (hj : 0 < x j) (hij : x i ≠ x j) : m + 2 ≤ N := by
  obtain ⟨L, hL⟩ : ∃ L : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ), L = (fderiv ℝ F x).toLinearMap := ⟨_, rfl⟩
  have onto : LinearMap.range L = ⊤ := by
    rw [hL]
    exact LinearMap.range_eq_top.2 (hF.independent x hx h0)
  obtain ⟨scale, cube⟩ := lepton_moves hr hF hx h0
  have h1 := L.finrank_range_add_finrank_ker
  rw [onto, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
  have two : LinearIndependent ℝ ![(⟨x, by rw [hL]; exact scale⟩ : LinearMap.ker L),
      ⟨fun i => x i ^ 3, by rw [hL]; exact cube⟩] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h2 : ∀ i, s * x i + t * x i ^ 3 = 0 := fun i => congrFun (congrArg Subtype.val hst) i
    have h3 : ∀ i, 0 < x i → s + t * x i ^ 2 = 0 := fun i hp =>
      mul_right_cancel₀ hp.ne' (by linear_combination h2 i)
    have h4 : t * (x i ^ 2 - x j ^ 2) = 0 := by linear_combination h3 i hi - h3 j hj
    have ht : t = 0 := (mul_eq_zero.1 h4).resolve_right fun h5 =>
      hij ((pow_left_inj₀ hi.le hj.le two_ne_zero).1 (sub_eq_zero.1 h5))
    have h5 := h3 i hi
    rw [ht, zero_mul, add_zero] at h5
    exact ⟨h5, ht⟩
  have h2 := two.fintype_card_le_finrank
  rw [Fintype.card_fin] at h2
  omega

/-- three positive masses, of which the second and the third differ -/
private def gapWorlds : Set (Fin 3 → ℝ) := {x | (∀ i, 0 < x i) ∧ x 1 ≠ x 2}

/-- the ratio of the two gaps between neighbours of the three numbers `1 / m²`, minus its value for the masses `x₀` -/
private noncomputable def gapRatio (x₀ x : Fin 3 → ℝ) (_ : Fin 1) : ℝ :=
  (1 / x 0 ^ 2 - 1 / x 1 ^ 2) / (1 / x 1 ^ 2 - 1 / x 2 ^ 2) -
    (1 / x₀ 0 ^ 2 - 1 / x₀ 1 ^ 2) / (1 / x₀ 1 ^ 2 - 1 / x₀ 2 ^ 2)

/-- where the second and the third mass differ, the second gap is not zero -/
private theorem gap_not_zero {x : Fin 3 → ℝ} (hx : x ∈ gapWorlds) : 1 / x 1 ^ 2 - 1 / x 2 ^ 2 ≠ 0 := fun h0 => by
  rw [one_div, one_div] at h0
  exact hx.2 ((pow_left_inj₀ (hx.1 1).le (hx.1 2).le two_ne_zero).1 (inv_injective (sub_eq_zero.1 h0)))

/-- these worlds form an open set, and the ratio is smooth there -/
private theorem gapRatio_smooth (x₀ : Fin 3 → ℝ) : IsOpen gapWorlds ∧ ContDiffOn ℝ 2 (gapRatio x₀) gapWorlds := by
  constructor
  · have h1 : IsOpen {y : Fin 3 → ℝ | ∀ i, 0 < y i} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    exact h1.inter (isOpen_ne_fun (continuous_apply 1) (continuous_apply 2))
  · intro y hy
    have n : ∀ i, y i ^ 2 ≠ 0 := fun i => pow_ne_zero 2 (hy.1 i).ne'
    have n0 := n 0
    have n1 := n 1
    have n2 := n 2
    have g := gap_not_zero hy
    have h1 : ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ => (1 / y 0 ^ 2 - 1 / y 1 ^ 2) / (1 / y 1 ^ 2 - 1 / y 2 ^ 2)) y := by
      fun_prop (disch := assumption)
    exact (contDiffAt_pi.2 fun _ => h1.sub contDiffAt_const).contDiffWithinAt

/-- how the ratio changes when the masses change -/
private theorem gapRatio_slope (x₀ : Fin 3 → ℝ) {y : Fin 3 → ℝ} (hy : y ∈ gapWorlds) (v : Fin 3 → ℝ) :
    fderiv ℝ (gapRatio x₀) y v = fun _ =>
      ((-2 * v 0 / y 0 ^ 3 - -2 * v 1 / y 1 ^ 3) * (1 / y 1 ^ 2 - 1 / y 2 ^ 2) -
        (1 / y 0 ^ 2 - 1 / y 1 ^ 2) * (-2 * v 1 / y 1 ^ 3 - -2 * v 2 / y 2 ^ 3)) /
          (1 / y 1 ^ 2 - 1 / y 2 ^ 2) ^ 2 := by
  have line : ∀ i, HasDerivAt (fun u : ℝ => (y + u • v) i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (y i)
  have e : y + (0 : ℝ) • v = y := by rw [zero_smul, add_zero]
  have d : ∀ i, HasDerivAt (fun u : ℝ => 1 / (y + u • v) i ^ 2) (-2 * v i / y i ^ 3) 0 := fun i => by
    have p := (hy.1 i).ne'
    refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div ((line i).fun_pow 2)
      (pow_ne_zero 2 (by rw [e]; exact p))).congr_deriv ?_
    rw [e]
    field_simp
    ring
  have h1 : HasFDerivAt (gapRatio x₀) (fderiv ℝ (gapRatio x₀) y) (y + (0 : ℝ) • v) := by
    rw [e]
    exact (((gapRatio_smooth x₀).2.contDiffAt ((gapRatio_smooth x₀).1.mem_nhds hy)).differentiableAt
      (by norm_num)).hasFDerivAt
  refine (HasFDerivAt.comp_hasDerivAt (0 : ℝ) h1 (hasDerivAt_pi.2 line)).unique (hasDerivAt_pi.2 fun _ => ?_)
  refine ((((d 0).fun_sub (d 1)).fun_div ((d 1).fun_sub (d 2))
    (by rw [e]; exact gap_not_zero hy)).sub_const _).congr_deriv ?_
  rw [e]

/-- the first mass alone changes the ratio -/
private theorem gapRatio_onto (x₀ : Fin 3 → ℝ) {y : Fin 3 → ℝ} (hy : y ∈ gapWorlds) :
    Function.Surjective (fderiv ℝ (gapRatio x₀) y) := fun z => by
  have p := (hy.1 0).ne'
  have g := gap_not_zero hy
  refine ⟨![-(z 0 * (1 / y 1 ^ 2 - 1 / y 2 ^ 2) * y 0 ^ 3 / 2), 0, 0], ?_⟩
  rw [gapRatio_slope x₀ hy]
  funext i
  rw [Subsingleton.elim i 0]
  simp only [cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons, mul_zero, zero_div, sub_zero]
  rw [div_eq_iff (pow_ne_zero 2 g)]
  field_simp

/-- that the ratio of the two gaps has the value of a given world is an equation that is right at every energy -/
private theorem gap_equation (r : ℝ) (x₀ : Fin 3 → ℝ) : LeptonEquations r gapWorlds (gapRatio x₀) := by
  refine ⟨(gapRatio_smooth x₀).1, (gapRatio_smooth x₀).2, fun y hy _ => gapRatio_onto x₀ hy,
    fun x a t₁ t₂ hist t₀ ht₀ h0 t ht => funext fun n => ?_⟩
  have h1 := congrFun h0 n
  have h2 := same_on_stretch (f := fun u => gapRatio x₀ (x u) n) (fun u hu => ?_) ht ht₀
  · exact h2.trans h1
  · have g := gap_not_zero (hist u hu).1
    have d : ∀ i, HasDerivAt (fun u => 1 / x u i ^ 2) (-2 * r - 2 * a u * (1 / x u i ^ 2)) u := fun i => by
      have p := ((hist u hu).1.1 i).ne'
      refine ((hasDerivAt_const u (1 : ℝ)).fun_div (((hist u hu).2 i).fun_pow 2) (pow_ne_zero 2 p)).congr_deriv ?_
      field_simp
      ring
    refine ((((d 0).fun_sub (d 1)).fun_div ((d 1).fun_sub (d 2)) g).sub_const _).congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    ring

/-- **If the neutrinos have no mass or are their own antiparticles, one smooth equation between the masses of the
electron, the muon and the tau alone stays right when the energy changes, to first order in the Standard Model and with
supersymmetry, and such an equation holds for all positive masses of which the second and the third differ.** The
equation belongs to the masses: it says that the ratio of `lepton_gap_ratio_is_steady` has the value that it has for
them. Nothing here says which value this ratio should have. -/
theorem one_lepton_equation_is_possible (r : ℝ) {x₀ : Fin 3 → ℝ} (pos : ∀ i, 0 < x₀ i) (dif : x₀ 1 ≠ x₀ 2) :
    ∃ (W : Set (Fin 3 → ℝ)) (F : (Fin 3 → ℝ) → Fin 1 → ℝ), LeptonEquations r W F ∧ x₀ ∈ W ∧ F x₀ = 0 :=
  ⟨gapWorlds, gapRatio x₀, gap_equation r x₀, ⟨pos, dif⟩, funext fun _ => sub_self _⟩

/-- where the ratio of the two gaps rests, the change of the masses is made of a common growth and of the cubes -/
private theorem gapRatio_rest (x₀ : Fin 3 → ℝ) {y v : Fin 3 → ℝ} (hy : y ∈ gapWorlds)
    (hv : fderiv ℝ (gapRatio x₀) y v = 0) :
    ∃ α β : ℝ, v = α • (fun i => y i ^ 3) + β • y := by
  have g := gap_not_zero hy
  rw [gapRatio_slope _ hy] at hv
  have h1 := (div_eq_zero_iff.1 (congrFun hv 0)).resolve_right (pow_ne_zero 2 g)
  obtain ⟨β, hβ⟩ : ∃ β, -2 * v 1 / y 1 ^ 3 - -2 * v 2 / y 2 ^ 3 = β * (1 / y 1 ^ 2 - 1 / y 2 ^ 2) :=
    ⟨_, (div_mul_cancel₀ _ g).symm⟩
  obtain ⟨α, hα⟩ : ∃ α, -2 * v 2 / y 2 ^ 3 = α + β * (1 / y 2 ^ 2) := ⟨_, (sub_add_cancel _ _).symm⟩
  have all : ∀ i, -2 * v i / y i ^ 3 = α + β * (1 / y i ^ 2) := by
    have a1 : -2 * v 1 / y 1 ^ 3 = α + β * (1 / y 1 ^ 2) := by linear_combination hβ + hα
    have a0 : -2 * v 0 / y 0 ^ 3 = α + β * (1 / y 0 ^ 2) := by
      refine mul_right_cancel₀ g ?_
      linear_combination h1 + (1 / y 0 ^ 2 - 1 / y 1 ^ 2) * hβ + (1 / y 1 ^ 2 - 1 / y 2 ^ 2) * a1
    intro i
    fin_cases i
    · exact a0
    · exact a1
    · exact hα
  refine ⟨-α / 2, -β / 2, ?_⟩
  funext i
  have h3 := all i
  have p := (hy.1 i).ne'
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp at h3
  linear_combination -h3 / 2

/-- **If the neutrinos have no mass or are their own antiparticles, every independent smooth equation between the masses
of the electron, the muon and the tau alone that stays right when the energy changes, to first order in the Standard
Model and with supersymmetry, follows one single ratio, as long as the masses are positive and the second and the third
differ.** It is the ratio of `lepton_gap_ratio_is_steady`. That an equation follows it means: if it holds for three
masses, it holds for all those as well that can be reached from there on a path of such masses on which this ratio keeps
its value. -/
theorem lepton_equations_follow_one_ratio {m : ℕ} {r : ℝ} (hr : r ≠ 0) {W : Set (Fin 3 → ℝ)}
    {F : (Fin 3 → ℝ) → Fin m → ℝ} (hF : LeptonEquations r W F) {x : ℝ → Fin 3 → ℝ} (smooth : ContDiff ℝ 1 x)
    (h : ∀ t, x t ∈ W) (pos : ∀ t i, 0 < x t i) (dif : ∀ t, x t 1 ≠ x t 2)
    (same : ∀ t, (1 / x t 0 ^ 2 - 1 / x t 1 ^ 2) / (1 / x t 1 ^ 2 - 1 / x t 2 ^ 2) =
      (1 / x 0 0 ^ 2 - 1 / x 0 1 ^ 2) / (1 / x 0 1 ^ 2 - 1 / x 0 2 ^ 2)) (h0 : F (x 0) = 0) (t : ℝ) : F (x t) = 0 := by
  refine right_along_path (O := W ∩ gapWorlds) (G := gapRatio (x 0)) (hF.worlds_open.inter (gapRatio_smooth (x 0)).1)
    (hF.smooth.mono Set.inter_subset_left) ((gapRatio_smooth (x 0)).2.mono Set.inter_subset_right)
    (fun y hy => hF.independent y hy.1) (fun y hy => gapRatio_onto _ hy.2) (fun y hy hy0 v hv => ?_) smooth
    (fun t => ⟨h t, pos t, dif t⟩) (fun t => funext fun _ => congrArg (· - _) (same t)) h0 t
  obtain ⟨scale, cube⟩ := lepton_moves hr hF hy.1 hy0
  obtain ⟨α, β, e⟩ := gapRatio_rest _ hy.2 hv
  rw [e, map_add, map_smul, map_smul, cube, scale, smul_zero, smul_zero, add_zero]

end EquationsAtEveryEnergy

/-! ### Equations that tie the groups together

So far an equation named the quarks alone, or the electron and its two relatives alone. What changes if it may name all
pure numbers of the Standard Model that change with the energy? There are seventeen: ten for the masses and mixings of
the quarks, three for the masses of the electron, the muon and the tau, three for the strengths of the forces, and the
Higgs field's own number, which says how strongly the field acts on itself. Masses stand here for pure numbers, the
couplings of the particles to the Higgs field. The masses of the neutrinos are left out. If the neutrinos have no mass
or are their own antiparticles, they do not matter, to first order, for the change of the other numbers. Left out as
well is the angle that says whether the strong force tells matter from antimatter, because to first order it does not
change (textbook, not formalised).

The answer depends on three groups of numbers: those of the quarks, those of the electron and its relatives, and the
strengths of the forces. Equations that leave out one whole group can speak about five numbers only, which stay the same
at every energy. Equations that name all three groups are not excluded, and one is given below. If everything may be
named, this kind of argument excludes nothing: near a given world up to sixteen independent equations are possible
between the seventeen numbers, one fewer than there are numbers, as Heinemeyer, Mondragón, Tracas and Zoupanos recall in
general (2019, section 2.1; not formalised).

The step behind this is short. Equations that leave out a group do not notice a change of its numbers, but the law of
change contains these numbers. So the equations stay right along the change that the law gives for every other world
that differs in this group only (`law_elsewhere`). The differences between these changes, and their brackets, are so
many that only the five numbers are left.

As before, everything is to first order and for energies above the masses of all particles. Further particles that feel
nothing but the forces change only the three numbers `b`, which say how the strengths change.
-/

section EquationsBetweenAllNumbers

open Matrix Filter Topology

/-- works out both parts of a move in words -/
local macro "spell" : tactic => `(tactic| (
  simp only [term, Word.bracket, Word.change, Word.flip, Word.eval, List.foldl, ite_true, Int.cast_ofNat,
    Int.cast_neg, Int.cast_one, Int.cast_zero, Bool.false_eq_true, ite_false]
  noncomm_ring))

/-- the derivatives of a field of changes in one fixed direction -/
private noncomputable def alongIt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (X : E → E) (v : E) : ℕ → E → E
  | 0 => X
  | k + 1 => fun x => fderiv ℝ (alongIt X v k) x v

/-- If the equations `F = 0` do not care about a change `v` and stay right along a law `X`, then they also stay right
along the change that the law gives for the world moved by `v`. -/
private theorem law_elsewhere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ}
    {F : E → Fin m → ℝ} {W : Set E} (hW : IsOpen W) (hF : ContDiffOn ℝ 2 F W)
    (onto : ∀ x ∈ W, F x = 0 → Function.Surjective (fderiv ℝ F x)) {X : E → E} (aX : AnalyticOnNhd ℝ X Set.univ)
    (hX : ∀ x ∈ W, F x = 0 → fderiv ℝ F x (X x) = 0) {v : E} (hv : ∀ x ∈ W, F x = 0 → fderiv ℝ F x v = 0) {x : E}
    (hx : x ∈ W) (h0 : F x = 0) : fderiv ℝ F x (X (x + v)) = 0 := by
  have sm : ∀ k, AnalyticOnNhd ℝ (alongIt X v k) Set.univ := by
    intro k
    induction k with
    | zero => exact aX
    | succ k ih => exact fun y _ => ((ContinuousLinearMap.apply ℝ E v).analyticAt _).comp (ih.fderiv y trivial)
  have line : ∀ (y : E) (u : ℝ), HasDerivAt (fun u : ℝ => y + u • v) v u := fun y u => by
    simpa only [one_smul, id] using ((hasDerivAt_id u).smul_const v).const_add y
  have along : ∀ k (y : E) (u : ℝ), HasDerivAt (fun u : ℝ => alongIt X v k (y + u • v))
      (alongIt X v (k + 1) (y + u • v)) u := fun k y u =>
    HasFDerivAt.comp_hasDerivAt u ((sm k _ trivial).differentiableAt.hasFDerivAt) (line y u)
  have rests : ∀ k, ∀ y ∈ W, F y = 0 → fderiv ℝ F y (alongIt X v k y) = 0 := by
    intro k
    induction k with
    | zero => exact hX
    | succ k ih =>
      intro y hy hy0
      have h1 := along k y 0
      rw [zero_smul, add_zero] at h1
      have h2 := bracket_rests hW hF onto (X := alongIt X v k) (Y := fun _ => v) (sm k).contDiff contDiff_const ih hv
        hy hy0 h1 (hasDerivAt_const (0 : ℝ) v)
      rwa [sub_zero] at h2
  have der : ∀ k, iteratedDeriv k (fun u : ℝ => fderiv ℝ F x (X (x + u • v))) =
      fun u => fderiv ℝ F x (alongIt X v k (x + u • v)) := by
    intro k
    induction k with
    | zero => exact iteratedDeriv_zero
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext u
      exact ((fderiv ℝ F x).hasFDerivAt.comp_hasDerivAt u (along k x u)).deriv
  have an : AnalyticOnNhd ℝ (fun u : ℝ => fderiv ℝ F x (X (x + u • v))) Set.univ := fun u _ =>
    ((fderiv ℝ F x).analyticAt _).comp ((aX _ trivial).comp (by fun_prop))
  have top : analyticOrderAt (fun u : ℝ => fderiv ℝ F x (X (x + u • v))) 0 = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.2 fun n => ?_
    refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (an 0 trivial)).2 fun k _ => ?_
    rw [der k]
    simp only [zero_smul, add_zero]
    exact rests k x hx h0
  have h1 := an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial
    (analyticOrderAt_eq_top.1 top) (Set.mem_univ (1 : ℝ))
  simpa only [one_smul, Pi.zero_def] using h1

/-- Some of the numbers of a world are the two tables `x.1`, the others are `x.2`. If equations stay right along a move
with words and along a law whose coefficients are made of the other numbers, then they stay right along the brackets. -/
private theorem bystander_bracket {N m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {W : Set (QuarkTables N × Y)} {F : QuarkTables N × Y → Fin m → ℝ} (hW : IsOpen W) (hF : ContDiffOn ℝ 2 F W)
    (onto : ∀ x ∈ W, F x = 0 → Function.Surjective (fderiv ℝ F x)) {V V₁ V₂ : Word × Word} (k : ℝ) {c : Y → ℝ}
    {G : Y → Y} (sc : ContDiff ℝ 1 c) (sG : ContDiff ℝ 1 G)
    (h1 : ∀ x ∈ W, F x = 0 → fderiv ℝ F x (wordMove V x.1, 0) = 0)
    (h2 : ∀ x ∈ W, F x = 0 → fderiv ℝ F x (k • wordMove V₁ x.1 + c x.2 • wordMove V₂ x.1, G x.2) = 0) :
    ∀ x ∈ W, F x = 0 → fderiv ℝ F x
      (k • wordMove (Word.bracket V V₁) x.1 + c x.2 • wordMove (Word.bracket V V₂) x.1, 0) = 0 := by
  intro x hx h0
  have along := fun (U : Word × Word) (v : QuarkTables N) => word_along U x.1 v
  have s1 : ContDiff ℝ 1 fun x : QuarkTables N × Y => (wordMove V x.1, (0 : Y)) :=
    ((wordMove_smooth V).comp contDiff_fst).prodMk contDiff_const
  have a1 : ContDiff ℝ 1 fun x : QuarkTables N × Y => k • wordMove V₁ x.1 :=
    ((wordMove_smooth V₁).comp contDiff_fst).const_smul k
  have a2 : ContDiff ℝ 1 fun x : QuarkTables N × Y => c x.2 • wordMove V₂ x.1 :=
    (sc.comp contDiff_snd).smul ((wordMove_smooth V₂).comp contDiff_fst)
  have s2 : ContDiff ℝ 1 fun x : QuarkTables N × Y => (k • wordMove V₁ x.1 + c x.2 • wordMove V₂ x.1, G x.2) :=
    (a1.add a2).prodMk (sG.comp contDiff_snd)
  have d1 : HasDerivAt (fun t : ℝ => (fun x : QuarkTables N × Y =>
      (k • wordMove V₁ x.1 + c x.2 • wordMove V₂ x.1, G x.2)) (x + t • (wordMove V x.1, (0 : Y))))
      (k • fderiv ℝ (wordMove V₁) x.1 (wordMove V x.1) + c x.2 • fderiv ℝ (wordMove V₂) x.1 (wordMove V x.1), 0) 0 := by
    have h3 := (((along V₁ (wordMove V x.1)).const_smul k).add ((along V₂ (wordMove V x.1)).const_smul (c x.2))).prodMk
      (hasDerivAt_const (0 : ℝ) (G x.2))
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero]
    rfl
  have d2 : HasDerivAt (fun t : ℝ => (fun x : QuarkTables N × Y => (wordMove V x.1, (0 : Y)))
      (x + t • (k • wordMove V₁ x.1 + c x.2 • wordMove V₂ x.1, G x.2)))
      (k • fderiv ℝ (wordMove V) x.1 (wordMove V₁ x.1) + c x.2 • fderiv ℝ (wordMove V) x.1 (wordMove V₂ x.1), 0) 0 := by
    have h3 := (along V (k • wordMove V₁ x.1 + c x.2 • wordMove V₂ x.1)).prodMk (hasDerivAt_const (0 : ℝ) (0 : Y))
    rw [map_add, map_smul, map_smul] at h3
    exact h3
  have h3 := bracket_rests hW hF onto s2 s1 h2 h1 hx h0 d1 d2
  refine Eq.trans (congrArg _ ?_) h3
  rw [Prod.mk_sub_mk, sub_zero, ← words_bracket, ← words_bracket]
  congr 1
  rw [smul_sub, smul_sub]
  abel

/-- The pure numbers of the Standard Model with three families that change with the energy: `x.1` are the two tables of
the quarks, `x.2.1` the masses of the electron, the muon and the tau, `x.2.2.1` the strengths of the three forces, the
first one normalised as in `StandardModelRuns`, and `x.2.2.2` is the Higgs field's own number, which says how strongly
the field acts on itself. A mass stands here for the coupling of the particle to the Higgs field, which is a pure
number. Multiplied by about 174 GeV it gives the mass. Left out are the masses of the neutrinos, and the angle that says
whether the strong force tells matter from antimatter. To first order this angle does not change (textbook, not
formalised). -/
abbrev AllNumbers : Type := QuarkTables 3 × (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ

/-- The sum of the squares of the masses of all quarks and of the electron, the muon and the tau. Every quark counts
three times, once for each colour. -/
def massSum (x : AllNumbers) : ℝ :=
  3 * (of x.1.1 * (of x.1.1)ᴴ).trace.re + 3 * (of x.1.2 * (of x.1.2)ᴴ).trace.re + ∑ i, x.2.1 i ^ 2

/-- The sum of the fourth powers of the masses of all quarks and of the electron, the muon and the tau. Every quark
counts three times, once for each colour. -/
def massFourthSum (x : AllNumbers) : ℝ :=
  3 * (of x.1.1 * (of x.1.1)ᴴ * (of x.1.1 * (of x.1.1)ᴴ)).trace.re +
    3 * (of x.1.2 * (of x.1.2)ᴴ * (of x.1.2 * (of x.1.2)ᴴ)).trace.re + ∑ i, x.2.1 i ^ 4

/-- At `t` the numbers of the world change with the energy by the equations of first order of the Standard Model, for
neutrinos that have no mass or are their own antiparticles. The number `t` stands for the energy: it is its logarithm,
divided by `16 π²`. The three numbers `b` say how the strengths of the forces change. In the Standard Model they are
`41 / 10`, `-19 / 6` and `-7`. Further particles that feel nothing but the forces change only these three numbers. The
coefficients are those of Luo and Xiao (2002), eqs. (3) to (9), and for the strengths those of Harrison, Krishnan and
Scott (2010), eq. (15), where the first strength is normalised differently. -/
structure AllNumbersRun (b : Fin 3 → ℝ) (x : ℝ → AllNumbers) (t : ℝ) : Prop where
  quarks : StandardModelRuns (x t).2.2.1 (∑ i, (x t).2.1 i ^ 2) (fun u => of (x u).1.1) (fun u => of (x u).1.2) t
  leptons : ∀ i, HasDerivAt (fun u => (x u).2.1 i) ((3 / 2 * (x t).2.1 i ^ 2 +
    (massSum (x t) - 9 / 4 * (x t).2.2.1 0 ^ 2 - 9 / 4 * (x t).2.2.1 1 ^ 2)) * (x t).2.1 i) t
  strengths : ∀ i, HasDerivAt (fun u => (x u).2.2.1 i) (b i * (x t).2.2.1 i ^ 3) t
  higgs : HasDerivAt (fun u => (x u).2.2.2) (12 * (x t).2.2.2 ^ 2 -
    (9 / 5 * (x t).2.2.1 0 ^ 2 + 9 * (x t).2.2.1 1 ^ 2) * (x t).2.2.2 + 27 / 100 * (x t).2.2.1 0 ^ 4 +
    9 / 10 * (x t).2.2.1 0 ^ 2 * (x t).2.2.1 1 ^ 2 + 9 / 4 * (x t).2.2.1 1 ^ 4 + 4 * massSum (x t) * (x t).2.2.2 -
    4 * massFourthSum (x t)) t

/-- the change of the Higgs field's own number -/
private noncomputable def higgsChange (x : AllNumbers) : ℝ :=
  12 * x.2.2.2 ^ 2 - (9 / 5 * x.2.2.1 0 ^ 2 + 9 * x.2.2.1 1 ^ 2) * x.2.2.2 + 27 / 100 * x.2.2.1 0 ^ 4 +
    9 / 10 * x.2.2.1 0 ^ 2 * x.2.2.1 1 ^ 2 + 9 / 4 * x.2.2.1 1 ^ 4 + 4 * massSum x * x.2.2.2 - 4 * massFourthSum x

/-- the move in which the square of each table pushes its own table up and the other one down -/
private def pushApart : Word × Word := Word.both (.add (term 1 [true]) (term (-1) [false]))

/-- the change that the law gives for each world -/
private noncomputable def allChange (b : Fin 3 → ℝ) (x : AllNumbers) : AllNumbers :=
  ((3 / 2 : ℝ) • wordMove pushApart x.1 +
      (massSum x - (17 / 20 * x.2.2.1 0 ^ 2 + 9 / 4 * x.2.2.1 1 ^ 2 + 8 * x.2.2.1 2 ^ 2)) •
        wordMove (term 1 [], term 0 []) x.1 +
      (massSum x - (1 / 4 * x.2.2.1 0 ^ 2 + 9 / 4 * x.2.2.1 1 ^ 2 + 8 * x.2.2.1 2 ^ 2)) •
        wordMove (term 0 [], term 1 []) x.1,
    (3 / 2 : ℝ) • (fun i => x.2.1 i ^ 3) + (massSum x - 9 / 4 * x.2.2.1 0 ^ 2 - 9 / 4 * x.2.2.1 1 ^ 2) • x.2.1,
    (fun i => b i * x.2.2.1 i ^ 3), higgsChange x)

private theorem pushApart_eval {N : ℕ} (p : QuarkTables N) : wordMove pushApart p =
    tablePoint ((of p.1 * (of p.1)ᴴ - of p.2 * (of p.2)ᴴ) * of p.1)
      ((of p.2 * (of p.2)ᴴ - of p.1 * (of p.1)ᴴ) * of p.2) := by
  have e1 : ∀ P Q : Matrix (Fin N) (Fin N) ℂ, pushApart.1.eval P Q = P - Q := fun P Q => by
    simp only [pushApart, Word.both]
    spell
  have e2 : ∀ P Q : Matrix (Fin N) (Fin N) ℂ, pushApart.2.eval P Q = Q - P := fun P Q => by
    simp only [pushApart, Word.both]
    spell
  rw [wordMove, e1, e2]

private theorem firstGrows_eval {N : ℕ} (p : QuarkTables N) : wordMove (term 1 [], term 0 []) p = tablePoint
    (of p.1) 0 := by
  rw [wordMove]
  simp only [term, Word.eval, List.foldl, Int.cast_one, Int.cast_zero, Matrix.one_mul, Matrix.zero_mul]

private theorem secondGrows_eval {N : ℕ} (p : QuarkTables N) : wordMove (term 0 [], term 1 []) p = tablePoint 0
    (of p.2) := by
  rw [wordMove]
  simp only [term, Word.eval, List.foldl, Int.cast_one, Int.cast_zero, Matrix.one_mul, Matrix.zero_mul]

/-- how a table changes by the law -/
private theorem table_drifts {N : ℕ} (a : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    (3 / 2 : ℝ) • ((A * Aᴴ - B * Bᴴ) * A) + a • A = energyDrift (3 / 2) (-(3 / 2)) a A B * A := by
  rw [energyDrift, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.sub_mul, Complex.ofReal_neg, neg_smul, Complex.coe_smul, Complex.coe_smul, Complex.coe_smul, smul_sub]
  abel

/-- a part of a history that is read off by a continuous linear map -/
private theorem part_changes
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (l : E →L[ℝ] E') {x : ℝ → E} {x' : E} {t : ℝ} (h : HasDerivAt x x' t) : HasDerivAt (fun u => l (x u)) (l x') t :=
  l.hasFDerivAt.comp_hasDerivAt t h

/-- a history with the change that the law gives obeys the law -/
private theorem runs_of_change {b : Fin 3 → ℝ} {x : ℝ → AllNumbers} {t : ℝ} (h : HasDerivAt x (allChange b (x t)) t) :
    AllNumbersRun b x t := by
  have h1 : HasDerivAt (fun u => (x u).1) (allChange b (x t)).1 t := part_changes (ContinuousLinearMap.fst ℝ _ _) h
  have h2 : HasDerivAt (fun u => (x u).2) (allChange b (x t)).2 t := part_changes (ContinuousLinearMap.snd ℝ _ _) h
  have h3 : HasDerivAt (fun u => (x u).2.1) (allChange b (x t)).2.1 t :=
    part_changes (ContinuousLinearMap.fst ℝ _ _) h2
  have h4 : HasDerivAt (fun u => (x u).2.2) (allChange b (x t)).2.2 t :=
    part_changes (ContinuousLinearMap.snd ℝ _ _) h2
  have h5 : HasDerivAt (fun u => (x u).2.2.1) (allChange b (x t)).2.2.1 t :=
    part_changes (ContinuousLinearMap.fst ℝ _ _) h4
  have h6 : HasDerivAt (fun u => (x u).2.2.2) (allChange b (x t)).2.2.2 t :=
    part_changes (ContinuousLinearMap.snd ℝ _ _) h4
  have h7 : HasDerivAt (fun u => (x u).1.1) (allChange b (x t)).1.1 t :=
    part_changes (ContinuousLinearMap.fst ℝ _ _) h1
  have h8 : HasDerivAt (fun u => (x u).1.2) (allChange b (x t)).1.2 t :=
    part_changes (ContinuousLinearMap.snd ℝ _ _) h1
  refine ⟨fun i j => ⟨?_, ?_⟩, fun i => ?_, fun i => hasDerivAt_pi.1 h5 i, h6⟩
  · refine (hasDerivAt_pi.1 (hasDerivAt_pi.1 h7 i) j).congr_deriv ?_
    rw [← table_drifts]
    simp only [allChange, pushApart_eval, firstGrows_eval, secondGrows_eval]
    change ((3 / 2 : ℝ) • ((of (x t).1.1 * (of (x t).1.1)ᴴ - of (x t).1.2 * (of (x t).1.2)ᴴ) * of (x t).1.1) +
      (_ : ℝ) • of (x t).1.1 + (_ : ℝ) • (0 : Matrix (Fin 3) (Fin 3) ℂ)) i j = _
    rw [smul_zero, add_zero]
    rfl
  · refine (hasDerivAt_pi.1 (hasDerivAt_pi.1 h8 i) j).congr_deriv ?_
    rw [← table_drifts]
    simp only [allChange, pushApart_eval, firstGrows_eval, secondGrows_eval]
    change ((3 / 2 : ℝ) • ((of (x t).1.2 * (of (x t).1.2)ᴴ - of (x t).1.1 * (of (x t).1.1)ᴴ) * of (x t).1.2) +
      (_ : ℝ) • (0 : Matrix (Fin 3) (Fin 3) ℂ) + (_ : ℝ) • of (x t).1.2) i j = _
    rw [smul_zero, add_zero]
    rfl
  · refine (hasDerivAt_pi.1 h3 i).congr_deriv ?_
    change (3 / 2 : ℝ) * (x t).2.1 i ^ 3 + _ * (x t).2.1 i = _
    ring

private theorem analytic_trace {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Matrix (Fin N) (Fin N) ℂ} (hF : ∀ i j, AnalyticOnNhd ℝ (fun p => F p i j) Set.univ) :
    AnalyticOnNhd ℝ (fun p => (F p).trace.re) Set.univ := fun p _ =>
  (Complex.reCLM.analyticAt _).comp (Finset.analyticAt_fun_sum _ fun i _ => hF i i p trivial)

/-- the change that the law gives is analytic in the numbers of the world -/
private theorem allChange_analytic (b : Fin 3 → ℝ) : AnalyticOnNhd ℝ (allChange b) Set.univ := by
  intro x _
  have t : AnalyticAt ℝ (fun x : AllNumbers => x.1) x := analyticAt_fst
  have y : ∀ i, AnalyticAt ℝ (fun x : AllNumbers => x.2.1 i) x := fun i =>
    (((ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ _ _)).comp
      (ContinuousLinearMap.snd ℝ _ _)).analyticAt x
  have g : ∀ i, AnalyticAt ℝ (fun x : AllNumbers => x.2.2.1 i) x := fun i =>
    (((ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ _ _)).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).analyticAt x
  have h : AnalyticAt ℝ (fun x : AllNumbers => x.2.2.2) x :=
    (((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
      (ContinuousLinearMap.snd ℝ _ _)).analyticAt x
  have P := analytic_mul (analytic_tables (N := 3)).1 (analytic_adjoint analytic_tables.1)
  have Q := analytic_mul (analytic_tables (N := 3)).2 (analytic_adjoint analytic_tables.2)
  have tP : AnalyticAt ℝ (fun x : AllNumbers => (of x.1.1 * (of x.1.1)ᴴ).trace.re) x :=
    (analytic_trace P x.1 trivial).comp t
  have tQ : AnalyticAt ℝ (fun x : AllNumbers => (of x.1.2 * (of x.1.2)ᴴ).trace.re) x :=
    (analytic_trace Q x.1 trivial).comp t
  have tPP : AnalyticAt ℝ (fun x : AllNumbers => (of x.1.1 * (of x.1.1)ᴴ * (of x.1.1 * (of x.1.1)ᴴ)).trace.re) x :=
    (analytic_trace (analytic_mul P P) x.1 trivial).comp t
  have tQQ : AnalyticAt ℝ (fun x : AllNumbers => (of x.1.2 * (of x.1.2)ᴴ * (of x.1.2 * (of x.1.2)ᴴ)).trace.re) x :=
    (analytic_trace (analytic_mul Q Q) x.1 trivial).comp t
  have g0 := g 0
  have g1 := g 1
  have g2 := g 2
  have w : ∀ V : Word × Word, AnalyticAt ℝ (fun x : AllNumbers => wordMove V x.1) x := fun V =>
    (analytic_pair (analytic_mul (analytic_word V.1) analytic_tables.1)
      (analytic_mul (analytic_word V.2) analytic_tables.2) x.1 trivial).comp t
  have mS : AnalyticAt ℝ massSum x :=
    ((analyticAt_const.mul tP).add (analyticAt_const.mul tQ)).add
      (Finset.analyticAt_fun_sum _ fun i _ => (y i).pow 2)
  have mF : AnalyticAt ℝ massFourthSum x :=
    ((analyticAt_const.mul tPP).add (analyticAt_const.mul tQQ)).add
      (Finset.analyticAt_fun_sum _ fun i _ => (y i).pow 4)
  have a1 : AnalyticAt ℝ (fun x : AllNumbers =>
      massSum x - (17 / 20 * x.2.2.1 0 ^ 2 + 9 / 4 * x.2.2.1 1 ^ 2 + 8 * x.2.2.1 2 ^ 2)) x := by fun_prop
  have a2 : AnalyticAt ℝ (fun x : AllNumbers =>
      massSum x - (1 / 4 * x.2.2.1 0 ^ 2 + 9 / 4 * x.2.2.1 1 ^ 2 + 8 * x.2.2.1 2 ^ 2)) x := by fun_prop
  have a3 : AnalyticAt ℝ (fun x : AllNumbers => massSum x - 9 / 4 * x.2.2.1 0 ^ 2 - 9 / 4 * x.2.2.1 1 ^ 2) x := by
    fun_prop
  have a4 : AnalyticAt ℝ higgsChange x := by
    unfold higgsChange
    fun_prop
  have p1 : AnalyticAt ℝ (fun x : AllNumbers => (3 / 2 : ℝ) • (fun i => x.2.1 i ^ 3) +
      (massSum x - 9 / 4 * x.2.2.1 0 ^ 2 - 9 / 4 * x.2.2.1 1 ^ 2) • x.2.1) x :=
    AnalyticAt.pi fun i => (analyticAt_const.mul ((y i).pow 3)).add (a3.mul (y i))
  have p2 : AnalyticAt ℝ (fun x : AllNumbers => fun i => b i * x.2.2.1 i ^ 3) x :=
    AnalyticAt.pi fun i => analyticAt_const.mul ((g i).pow 3)
  have p0 : AnalyticAt ℝ (fun x : AllNumbers => (3 / 2 : ℝ) • wordMove pushApart x.1) x :=
    (analyticAt_const (v := (3 / 2 : ℝ))).smul (w pushApart)
  exact ((p0.add (a1.smul (w _))).add (a2.smul (w _))).prod (p1.prod (p2.prod a4))

/-- a direction along which equations stay right exactly is quiet -/
private theorem free_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} {F : E → Fin m → ℝ}
    {W : Set E}
    (hW : IsOpen W) {x v : E} (hx : x ∈ W) (hd : DifferentiableAt ℝ F x)
    (free : ∀ t : ℝ, x + t • v ∈ W → F (x + t • v) = 0) : fderiv ℝ F x v = 0 := by
  have line : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul, id] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h1 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact hd.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => F (x + t • v)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : Fin m → ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [line.continuousAt.eventually_mem (hW.mem_nhds (by rwa [zero_smul, add_zero]))] with t ht
    exact free t ht
  exact (h1.comp_hasDerivAt (0 : ℝ) line).unique h2

/-- `F = 0` stands for `m` equations between the numbers of a world, on the open set `W` of worlds. `F` has there
continuous second derivatives. The equations are independent: at a world that obeys them, small changes of its numbers
can change the `m` numbers `F` in every direction. And a turning of the left-handed pairs and of the right-handed quarks
of both kinds does not matter: a world that obeys the equations still does after the turning, if it still lies in `W`.
So all that the equations see of the quarks is their masses and mixings. -/
structure WorldEquations {m : ℕ} (W : Set AllNumbers) (F : AllNumbers → Fin m → ℝ) : Prop where
  worlds_open : IsOpen W
  smooth : ContDiffOn ℝ 2 F W
  independent : ∀ x ∈ W, F x = 0 → Function.Surjective (fderiv ℝ F x)
  turned : ∀ (A B U V V' : Matrix (Fin 3) (Fin 3) ℂ) (y : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ), U * Uᴴ = 1 → V * Vᴴ = 1 →
    V' * V'ᴴ = 1 → (tablePoint A B, y) ∈ W → (tablePoint (U * A * V) (U * B * V'), y) ∈ W → F (tablePoint A B, y) = 0 →
      F (tablePoint (U * A * V) (U * B * V'), y) = 0

/-- The equations `F = 0` are right at every energy as soon as they are right at one. Between `t₁` and `t₂` the numbers
of a world change with the energy by the law `AllNumbersRun b`, and the world stays in `W`. If it obeys the equations at
one of these energies, it obeys them at all of them. The demand is made for every such history, so for every world that
obeys the equations and not only for ours. -/
def AlwaysRight {m : ℕ} (b : Fin 3 → ℝ) (W : Set AllNumbers) (F : AllNumbers → Fin m → ℝ) : Prop :=
  ∀ (x : ℝ → AllNumbers) (t₁ t₂ : ℝ), (∀ t ∈ Set.Ioo t₁ t₂, x t ∈ W ∧ AllNumbersRun b x t) →
    ∀ t₀ ∈ Set.Ioo t₁ t₂, F (x t₀) = 0 → ∀ t ∈ Set.Ioo t₁ t₂, F (x t) = 0

section quiet
variable {m : ℕ} {W : Set AllNumbers} {F : AllNumbers → Fin m → ℝ}

private theorem WorldEquations.differentiableAt (hF : WorldEquations W F) {x : AllNumbers} (hx : x ∈ W) :
    DifferentiableAt ℝ F x :=
  ((hF.smooth x hx).contDiffAt (hF.worlds_open.mem_nhds hx)).differentiableAt (by norm_num)

private theorem WorldEquations.restrict (hF : WorldEquations W F) {W₁ : Set AllNumbers} (h1 : W₁ ⊆ W) (h2 : IsOpen W₁) :
    WorldEquations W₁ F :=
  ⟨h2, hF.smooth.mono h1, fun x hx => hF.independent x (h1 hx), fun A B U V V' y hU hV hV' h h' =>
    hF.turned A B U V V' y hU hV hV' (h1 h) (h1 h')⟩

/-- equations that are right at every energy do not change along the change that the law gives -/
private theorem law_quiet (hF : WorldEquations W F) {b : Fin 3 → ℝ} (hR : AlwaysRight b W F) :
    ∀ x ∈ W, F x = 0 → fderiv ℝ F x (allChange b x) = 0 := fun _ hx h0 =>
  right_at_once hF.worlds_open (allChange_analytic b).contDiff (fun x t₁ t₂ h => hR x t₁ t₂ fun t ht =>
    ⟨(h t ht).1, runs_of_change (h t ht).2⟩) hx h0 (hF.differentiableAt hx)

/-- turnings of the quarks' tables are quiet -/
private theorem turning_quiet_all (hF : WorldEquations W F) {x : AllNumbers} (hx : x ∈ W) (h0 : F x = 0)
    {Z Z' Z'' : Matrix (Fin 3) (Fin 3) ℂ} (hZ : Zᴴ = -Z) (hZ' : Z'ᴴ = -Z') (hZ'' : Z''ᴴ = -Z'') :
    fderiv ℝ F x (tablePoint (Z * of x.1.1 + of x.1.1 * Z') (Z * of x.1.2 + of x.1.2 * Z''), 0) = 0 := by
  obtain ⟨U, U0, hU, dU⟩ := turning_path hZ
  obtain ⟨V, V0, hV, dV⟩ := turning_path hZ'
  obtain ⟨V', V0', hV', dV'⟩ := turning_path hZ''
  have cst : ∀ (X : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3),
      HasDerivAt (fun _ : ℝ => X i j) ((0 : Matrix (Fin 3) (Fin 3) ℂ) i j) 0 := fun X i j => hasDerivAt_const _ _
  have dA := entries_mul (entries_mul dU (cst (of x.1.1))) dV
  have dB := entries_mul (entries_mul dU (cst (of x.1.2))) dV'
  have path := ((hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => dA i j).prodMk
      (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => dB i j)).prodMk (hasDerivAt_const (0 : ℝ) x.2)
  have hp : (tablePoint (U 0 * of x.1.1 * V 0) (U 0 * of x.1.2 * V' 0), x.2) = x := by
    rw [U0, V0, V0', Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    rfl
  have h1 : HasFDerivAt F (fderiv ℝ F x) (tablePoint (U 0 * of x.1.1 * V 0) (U 0 * of x.1.2 * V' 0), x.2) := by
    rw [hp]
    exact (hF.differentiableAt hx).hasFDerivAt
  have h2 := h1.comp_hasDerivAt (0 : ℝ) path
  have h3 : HasDerivAt (fun u => F (tablePoint (U u * of x.1.1 * V u) (U u * of x.1.2 * V' u), x.2)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : Fin m → ℝ)).congr_of_eventuallyEq ?_
    have near : ∀ᶠ u in 𝓝 (0 : ℝ), (tablePoint (U u * of x.1.1 * V u) (U u * of x.1.2 * V' u), x.2) ∈ W :=
      path.continuousAt.eventually_mem (hF.worlds_open.mem_nhds (by rw [← hp] at hx; exact hx))
    filter_upwards [near] with u hu
    exact hF.turned _ _ _ _ _ _ (hU u) (hV u) (hV' u) hx hu h0
  have h4 := h2.unique h3
  rw [U0, V0, V0'] at h4
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero] at h4
  exact h4

end quiet

section parts
variable {M : Type*} [AddCommGroup M] [Module ℝ M] (L : AllNumbers →ₗ[ℝ] M)

/-- a linear map on all numbers is the sum of its four parts -/
private theorem four_parts (q : QuarkTables 3) (y g : Fin 3 → ℝ) (h : ℝ) :
    L (q, y, g, h) = L (q, 0) + L (0, y, 0) + L (0, 0, g, 0) + h • L (0, 0, 0, 1) := by
  rw [← map_smul, ← map_add, ← map_add, ← map_add]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp

/-- what a linear map sees of the change that the law gives for a world -/
private theorem law_in_parts (b : Fin 3 → ℝ) (q : QuarkTables 3) (y g : Fin 3 → ℝ) (h : ℝ) :
    L (allChange b (q, y, g, h)) = (3 / 2 : ℝ) • L (wordMove pushApart q, 0) +
      (massSum (q, y, g, h) - (17 / 20 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2)) • L (tablePoint (of q.1) 0, 0) +
      (massSum (q, y, g, h) - (1 / 4 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2)) • L (tablePoint 0 (of q.2), 0) +
      (3 / 2 : ℝ) • L (0, fun i => y i ^ 3, 0) +
      (massSum (q, y, g, h) - 9 / 4 * g 0 ^ 2 - 9 / 4 * g 1 ^ 2) • L (0, y, 0) +
      L (0, 0, fun i => b i * g i ^ 3, 0) + higgsChange (q, y, g, h) • L (0, 0, 0, 1) := by
  rw [allChange, four_parts, firstGrows_eval, secondGrows_eval]
  have e1 : ∀ (c d e : ℝ) (u v w : QuarkTables 3), L (c • u + d • v + e • w, 0) =
      c • L (u, 0) + d • L (v, 0) + e • L (w, 0) := fun c d e u v w => by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    simp
  have e2 : ∀ (c d : ℝ) (u v : Fin 3 → ℝ), L (0, c • u + d • v, 0) = c • L (0, u, 0) + d • L (0, v, 0) :=
    fun c d u v => by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      simp
  rw [e1, e2]
  simp only [← add_assoc]

/-- the tables of the quarks are the sum of the up-type and of the down-type table -/
private theorem two_tables (q : QuarkTables 3) : L (tablePoint (of q.1) 0, 0) + L (tablePoint 0 (of q.2), 0) = L
    (q, 0) := by
  rw [← map_add]
  congr 1
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · exact add_zero _
  · exact zero_add _
  · exact add_zero _

end parts

private theorem massSum_changes (q : QuarkTables 3) (y g g' : Fin 3 → ℝ) (h : ℝ) :
    massSum (q, y, g, h) = massSum (q, 0, g', h) + ∑ i, y i ^ 2 ∧
      massFourthSum (q, y, g, h) = massFourthSum (q, 0, g', h) + ∑ i, y i ^ 4 := by
  constructor
  · simp [massSum]
  · simp [massFourthSum]

section quiet
variable {m : ℕ} {W : Set AllNumbers} {F : AllNumbers → Fin m → ℝ}

/-- the law at a world that differs from `x` only by a quiet change `v` -/
private theorem law_quiet_elsewhere (hF : WorldEquations W F) {b : Fin 3 → ℝ} (hR : AlwaysRight b W F) {v : AllNumbers}
    (hv : ∀ x ∈ W, F x = 0 → fderiv ℝ F x v = 0) {x : AllNumbers} (hx : x ∈ W) (h0 : F x = 0) :
    fderiv ℝ F x (allChange b (x + v)) = 0 :=
  law_elsewhere hF.worlds_open hF.smooth hF.independent (allChange_analytic b) (law_quiet hF hR) hv hx h0

/-- equations that leave out the electron and its relatives: the growth of both tables is quiet, and so is the Higgs
field's own number -/
private theorem quiet_without_leptons (hF : WorldEquations W F) {b : Fin 3 → ℝ} (hR : AlwaysRight b W F)
    (free : ∀ x ∈ W, F x = 0 → ∀ v : Fin 3 → ℝ, fderiv ℝ F x (0, v, 0) = 0) {x : AllNumbers} (hx : x ∈ W)
    (h0 : F x = 0) : fderiv ℝ F x (0, 0, 0, 1) = 0 ∧ fderiv ℝ F x (x.1, 0) = 0 ∧
      fderiv ℝ F x ((3 / 2 : ℝ) • wordMove pushApart x.1 +
        (-(3 / 5) * x.2.2.1 0 ^ 2) • wordMove (term 1 [], term 0 []) x.1, 0, fun i => b i * x.2.2.1 i ^ 3, 0) = 0 := by
  obtain ⟨q, y, g, h⟩ := x
  obtain ⟨L, hL⟩ : ∃ L : AllNumbers →ₗ[ℝ] (Fin m → ℝ), L = (fderiv ℝ F (q, y, g, h)).toLinearMap := ⟨_, rfl⟩
  have val : ∀ v, fderiv ℝ F (q, y, g, h) v = L v := fun v => by rw [hL]; rfl
  have lep : ∀ v : Fin 3 → ℝ, L (0, v, 0) = 0 := fun v => by rw [← val]; exact free _ hx h0 v
  have law : ∀ y' : Fin 3 → ℝ, L (allChange b (q, y', g, h)) = 0 := fun y' => by
    have h1 := law_quiet_elsewhere hF hR (v := (0, y' - y, 0)) (fun x hx h0 => free x hx h0 _) hx h0
    have e : ((q, y, g, h) : AllNumbers) + (0, y' - y, 0) = (q, y', g, h) := by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp
    rwa [e, val] at h1
  simp only [val]
  have l0 := law 0
  have l1 := law ![1, 0, 0]
  have l2 := law ![2, 0, 0]
  have s1 := massSum_changes q ![1, 0, 0] g g h
  have s2 := massSum_changes q ![2, 0, 0] g g h
  simp only [Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons] at s1 s2
  rw [law_in_parts, lep, lep] at l0 l1 l2
  have t := two_tables L q
  have w : L (0, 0, 0, 1) = 0 := by
    have h2 : (48 : ℝ) • L (0, 0, 0, 1) = 0 := by
      simp only [higgsChange, s1, s2] at l0 l1 l2
      linear_combination (norm := module) (4 : ℝ) • l1 - l2 - (3 : ℝ) • l0
    exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
  have u : L (q, 0) = 0 := by
    rw [w] at l0 l1
    rw [s1.1] at l1
    rw [← t]
    linear_combination (norm := module) l1 - l0
  refine ⟨w, u, ?_⟩
  rw [four_parts, lep, firstGrows_eval]
  have e1 : ∀ (c d : ℝ) (u v : QuarkTables 3), L (c • u + d • v, 0) = c • L (u, 0) + d • L (v, 0) :=
    fun c d u v => by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      simp
  rw [e1]
  rw [w] at l0 ⊢
  rw [← t] at u
  linear_combination (norm := module) l0 -
    (massSum (q, 0, g, h) - (1 / 4 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2)) • u

end quiet

section quiet
variable {m : ℕ} {W : Set AllNumbers} {F : AllNumbers → Fin m → ℝ}

/-- equations that leave out the strengths of the forces: the growth of each table and of the masses of the electron and
its relatives is quiet, and so is the Higgs field's own number -/
private theorem quiet_without_strengths (hF : WorldEquations W F) {b : Fin 3 → ℝ} (hR : AlwaysRight b W F)
    (free : ∀ x ∈ W, F x = 0 → ∀ v : Fin 3 → ℝ, fderiv ℝ F x (0, 0, v, 0) = 0) {x : AllNumbers} (hx : x ∈ W)
    (h0 : F x = 0) : fderiv ℝ F x (0, 0, 0, 1) = 0 ∧ fderiv ℝ F x (tablePoint (of x.1.1) 0, 0) = 0 ∧
      fderiv ℝ F x (tablePoint 0 (of x.1.2), 0) = 0 ∧ fderiv ℝ F x (0, x.2.1, 0) = 0 ∧
      fderiv ℝ F x (wordMove pushApart x.1, fun i => x.2.1 i ^ 3, 0) = 0 := by
  obtain ⟨q, y, g, h⟩ := x
  obtain ⟨L, hL⟩ : ∃ L : AllNumbers →ₗ[ℝ] (Fin m → ℝ), L = (fderiv ℝ F (q, y, g, h)).toLinearMap := ⟨_, rfl⟩
  have val : ∀ v, fderiv ℝ F (q, y, g, h) v = L v := fun v => by rw [hL]; rfl
  have str : ∀ v : Fin 3 → ℝ, L (0, 0, v, 0) = 0 := fun v => by rw [← val]; exact free _ hx h0 v
  have law : ∀ g' : Fin 3 → ℝ, L (allChange b (q, y, g', h)) = 0 := fun g' => by
    have h1 := law_quiet_elsewhere hF hR (v := (0, 0, g' - g, 0)) (fun x hx h0 => free x hx h0 _) hx h0
    have e : ((q, y, g, h) : AllNumbers) + (0, 0, g' - g, 0) = (q, y, g', h) := by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp
    rwa [e, val] at h1
  simp only [val]
  have mS : ∀ g' : Fin 3 → ℝ, massSum (q, y, g', h) = massSum (q, y, 0, h) := fun _ => rfl
  have mF : ∀ g' : Fin 3 → ℝ, massFourthSum (q, y, g', h) = massFourthSum (q, y, 0, h) := fun _ => rfl
  have l0 := law 0
  have l1 := law ![1, 0, 0]
  have l2 := law ![2, 0, 0]
  have l3 := law ![0, 1, 0]
  have l4 := law ![0, 0, 1]
  rw [law_in_parts, str] at l0 l1 l2 l3 l4
  simp only [higgsChange, mS ![1, 0, 0], mF ![1, 0, 0], mS ![2, 0, 0], mF ![2, 0, 0], mS ![0, 1, 0], mF ![0, 1, 0],
    mS ![0, 0, 1], mF ![0, 0, 1], cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons, Pi.zero_apply]
    at l0 l1 l2 l3 l4
  -- the strong force alone
  have u : L (tablePoint (of q.1) 0, 0) + L (tablePoint 0 (of q.2), 0) = 0 := by
    have h2 : (8 : ℝ) • (L (tablePoint (of q.1) 0, 0) + L (tablePoint 0 (of q.2), 0)) = 0 := by
      linear_combination (norm := module) l0 - l4
    exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
  -- two strengths of the first force
  have w : L (0, 0, 0, 1) = 0 := by
    have h2 : (81 / 25 : ℝ) • L (0, 0, 0, 1) = 0 := by
      linear_combination (norm := module) l2 - (4 : ℝ) • l1 + (3 : ℝ) • l0
    exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
  have v : L (0, y, 0) = 0 := by
    have h2 : (9 / 4 : ℝ) • L (0, y, 0) = 0 := by
      rw [w] at l0 l3
      linear_combination (norm := module) l0 - l3 - (9 / 4 : ℝ) • u
    exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
  rw [w, v] at l0 l1
  have a : L (tablePoint (of q.1) 0, 0) = 0 := by
    have h2 : (3 / 5 : ℝ) • L (tablePoint (of q.1) 0, 0) = 0 := by
      linear_combination (norm := module) l0 - l1 - (1 / 4 : ℝ) • u
    exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
  rw [a, zero_add] at u
  refine ⟨w, a, u, v, ?_⟩
  have h2 : (3 / 2 : ℝ) • (L (wordMove pushApart q, 0) + L (0, fun i => y i ^ 3, 0)) = 0 := by
    rw [a, u] at l0
    linear_combination (norm := module) l0
  have h3 := (smul_eq_zero.1 h2).resolve_left (by norm_num)
  rw [← map_add] at h3
  refine Eq.trans (congrArg L ?_) h3
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp

/-- equations that leave out the quarks: the growth of the masses of the electron and its relatives is quiet, and so is
the Higgs field's own number -/
private theorem quiet_without_quarks (hF : WorldEquations W F) {b : Fin 3 → ℝ} (hR : AlwaysRight b W F)
    (free : ∀ x ∈ W, F x = 0 → ∀ v : QuarkTables 3, fderiv ℝ F x (v, 0) = 0) {x : AllNumbers} (hx : x ∈ W)
    (h0 : F x = 0) : fderiv ℝ F x (0, 0, 0, 1) = 0 ∧ fderiv ℝ F x (0, x.2.1, 0) = 0 ∧
      fderiv ℝ F x (0, (3 / 2 : ℝ) • fun i => x.2.1 i ^ 3, fun i => b i * x.2.2.1 i ^ 3, 0) = 0 := by
  obtain ⟨q, y, g, h⟩ := x
  obtain ⟨L, hL⟩ : ∃ L : AllNumbers →ₗ[ℝ] (Fin m → ℝ), L = (fderiv ℝ F (q, y, g, h)).toLinearMap := ⟨_, rfl⟩
  have val : ∀ v, fderiv ℝ F (q, y, g, h) v = L v := fun v => by rw [hL]; rfl
  have qua : ∀ v : QuarkTables 3, L (v, 0) = 0 := fun v => by rw [← val]; exact free _ hx h0 v
  have law : ∀ q' : QuarkTables 3, L (allChange b (q', y, g, h)) = 0 := fun q' => by
    have h1 := law_quiet_elsewhere hF hR (v := (q' - q, 0)) (fun x hx h0 => free x hx h0 _) hx h0
    have e : ((q, y, g, h) : AllNumbers) + (q' - q, 0) = (q', y, g, h) := by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp
    rwa [e, val] at h1
  simp only [val]
  -- `t` times the table that treats all families alike
  have mS : ∀ t : ℝ, massSum (tablePoint ((t : ℂ) • 1) 0, y, g, h) = 9 * t ^ 2 + ∑ i, y i ^ 2 ∧
      massFourthSum (tablePoint ((t : ℂ) • 1) 0, y, g, h) = 9 * t ^ 4 + ∑ i, y i ^ 4 := fun t => by
    have e1 : ((t : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * ((t : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ =
        ((t ^ 2 : ℝ) : ℂ) • 1 := by
      rw [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        Complex.star_def, Complex.conj_ofReal]
      push_cast
      rw [pow_two]
    have e2 : ∀ s : ℝ, ((s : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).trace.re = 3 * s := fun s => by
      rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, Complex.re_ofReal_mul]
      norm_num
      ring
    have e3 : (((t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * (((t ^ 2 : ℝ) : ℂ) • 1) =
        ((t ^ 4 : ℝ) : ℂ) • 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
      push_cast
      ring_nf
    constructor
    · change 3 * (((t : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * ((t : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ).trace.re +
        3 * ((0 : Matrix (Fin 3) (Fin 3) ℂ) * (0 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ).trace.re + ∑ i, y i ^ 2 = _
      rw [e1, e2, Matrix.zero_mul, trace_zero, Complex.zero_re]
      ring
    · change 3 * (((t : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * ((t : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ *
        (((t : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * ((t : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ)).trace.re +
        3 * ((0 : Matrix (Fin 3) (Fin 3) ℂ) * (0 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ *
          ((0 : Matrix (Fin 3) (Fin 3) ℂ) * (0 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ)).trace.re + ∑ i, y i ^ 4 = _
      rw [e1, e3, e2, Matrix.zero_mul, Matrix.zero_mul, trace_zero, Complex.zero_re]
      ring
  have l0 := law (tablePoint (((0 : ℝ) : ℂ) • 1) 0)
  have l1 := law (tablePoint (((1 : ℝ) : ℂ) • 1) 0)
  have l2 := law (tablePoint (((2 : ℝ) : ℂ) • 1) 0)
  rw [law_in_parts, qua, qua, qua] at l0 l1 l2
  simp only [higgsChange, (mS 0).1, (mS 0).2, (mS 1).1, (mS 1).2, (mS 2).1, (mS 2).2] at l0 l1 l2
  have w : L (0, 0, 0, 1) = 0 := by
    have h2 : (432 : ℝ) • L (0, 0, 0, 1) = 0 := by
      linear_combination (norm := module) (4 : ℝ) • l1 - l2 - (3 : ℝ) • l0
    exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
  have v : L (0, y, 0) = 0 := by
    have h2 : (9 : ℝ) • L (0, y, 0) = 0 := by
      rw [w] at l0 l1
      linear_combination (norm := module) l1 - l0
    exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
  refine ⟨w, v, ?_⟩
  rw [w, v] at l0
  have h3 : (3 / 2 : ℝ) • L (0, fun i => y i ^ 3, 0) + L (0, 0, fun i => b i * g i ^ 3, 0) = 0 := by
    linear_combination (norm := module) l0
  rw [← map_smul, ← map_add] at h3
  refine Eq.trans (congrArg L ?_) h3
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp

end quiet

section quiet
variable {m : ℕ} {W : Set AllNumbers} {F : AllNumbers → Fin m → ℝ}

private theorem AlwaysRight.restrict {b : Fin 3 → ℝ} (hR : AlwaysRight b W F) {W₁ : Set AllNumbers} (h1 : W₁ ⊆ W) :
    AlwaysRight b W₁ F := fun x t₁ t₂ h => hR x t₁ t₂ fun t ht => ⟨h1 (h t ht).1, (h t ht).2⟩

/-- the equations stay right along the move with the words `V.1` and `V.2` -/
private def MoveQuiet (W : Set AllNumbers) (F : AllNumbers → Fin m → ℝ) (V : Word × Word) : Prop :=
  ∀ x ∈ W, F x = 0 → fderiv ℝ F x (wordMove V x.1, 0) = 0

private theorem moves_closed (hF : WorldEquations W F) : ClosedMoves 3 (MoveQuiet W F) where
  bracket := by
    intro V V' hV hV' x hx h0
    have h1 := bystander_bracket hF.worlds_open hF.smooth hF.independent (V := V) (V₁ := V') (V₂ := V') 1
      (c := fun _ => 0) (G := fun _ => 0) contDiff_const contDiff_const hV (fun x hx h0 => by
        rw [one_smul, zero_smul, add_zero]
        exact hV' x hx h0) x hx h0
    rwa [one_smul, zero_smul, add_zero] at h1
  simpler := by
    intro V U n hn z k k' hV h1 h2 x hx h0
    exact simpler_move (L := (fderiv ℝ F x).toLinearMap ∘ₗ LinearMap.inl ℝ _ _) (A := of x.1.1) (B := of x.1.2)
      (fun Z Z' Z'' hZ hZ' hZ'' => turning_quiet_all hF hx h0 hZ hZ' hZ'') hn z k k' (hV x hx h0) h1 h2

/-- equal words give equal moves -/
private theorem wordMove_eq {N : ℕ} {V U : Word × Word} (n : ℝ)
    (h1 : ∀ P Q : Matrix (Fin N) (Fin N) ℂ, V.1.eval P Q = n • U.1.eval P Q)
    (h2 : ∀ P Q : Matrix (Fin N) (Fin N) ℂ, V.2.eval P Q = n • U.2.eval P Q) (p : QuarkTables N) :
    wordMove V p = n • wordMove U p := by
  rw [wordMove, wordMove, ← point_smul, h1, h2, Matrix.smul_mul, Matrix.smul_mul]

/-- the growth of both tables -/
private def growBoth : Word × Word := (term 1 [], term 1 [])
/-- the growth of the up-type table -/
private def growFirst : Word × Word := (term 1 [], term 0 [])

private theorem growBoth_eval {N : ℕ} (p : QuarkTables N) : wordMove growBoth p = p := by
  rw [wordMove]
  simp only [growBoth, term, Word.eval, List.foldl, Int.cast_one, Matrix.one_mul]
  rfl

private theorem bracket_growth {N : ℕ} (p : QuarkTables N) :
    wordMove (Word.bracket growBoth pushApart) p = (2 : ℝ) • wordMove pushApart p ∧
      wordMove (Word.bracket growBoth growFirst) p = 0 ∧
      wordMove (Word.bracket pushApart growFirst) p = (-2 : ℝ) • wordMove (Word.both (term 1 [true])) p := by
  refine ⟨wordMove_eq 2 (fun P Q => ?_) (fun P Q => ?_) p, ?_, wordMove_eq (-2) (fun P Q => ?_) (fun P Q => ?_) p⟩
  · rw [two_smul]
    simp only [growBoth, pushApart, Word.both]
    spell
  · rw [two_smul]
    simp only [growBoth, pushApart, Word.both]
    spell
  · have e : wordMove (Word.bracket growBoth growFirst) p = (0 : ℝ) • wordMove growBoth p :=
      wordMove_eq 0 (fun P Q => by
        rw [zero_smul]
        simp only [growBoth, growFirst]
        spell) (fun P Q => by
        rw [zero_smul]
        simp only [growBoth, growFirst]
        spell) p
    rw [e, zero_smul]
  · rw [neg_smul, two_smul]
    simp only [growFirst, pushApart, Word.both]
    spell
  · rw [neg_smul, two_smul]
    simp only [growFirst, pushApart, Word.both]
    spell

/-- if the two tables may push each other apart, and the up-type table may grow, then the equations see only the product
table -/
private theorem product_table_only (hF : WorldEquations W F) (hS : MoveQuiet W F pushApart)
    (hP : MoveQuiet W F (Word.both (term 1 [true]))) {x : AllNumbers} (hx : x ∈ W) (h0 : F x = 0)
    (dA : (of x.1.1).det ≠ 0) (dB : (of x.1.2).det ≠ 0) (dJ : (mixingTable (of x.1.1) (of x.1.2)).det ≠ 0)
    (X : Matrix (Fin 3) (Fin 3) ℂ) : fderiv ℝ F x (tablePoint (X * of x.1.1) (-(Xᴴ * of x.1.2)), 0) = 0 := by
  have hQ : MoveQuiet W F (Word.both (term 1 [false])) := by
    intro x hx h0
    have e : (wordMove (Word.both (term 1 [false])) x.1, (0 : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ)) =
        (wordMove (Word.both (term 1 [true])) x.1, 0) - (wordMove pushApart x.1, 0) := by
      rw [Prod.mk_sub_mk, sub_zero, pushApart_eval]
      congr 1
      rw [wordMove, wordMove, point_sub]
      congr 1 <;>
      · simp only [Word.both]
        spell
    rw [e, map_sub, hP x hx h0, hS x hx h0, sub_zero]
  exact all_unseen (L := (fderiv ℝ F x).toLinearMap ∘ₗ LinearMap.inl ℝ _ _) (A := of x.1.1) (B := of x.1.2)
    (fun Z Z' Z'' hZ hZ' hZ'' => turning_quiet_all hF hx h0 hZ hZ' hZ'') (moves_closed hF)
    (fun V hV => hV x hx h0) hP hQ dA dB dJ X

end quiet

/-- three numbers of which two differ in size and are not zero: what has no volume together with them and their cubes is
made of the two -/
private theorem made_of_growth {y v : Fin 3 → ℝ} {i j : Fin 3} (hi : y i ≠ 0) (hj : y j ≠ 0) (hij : y i ^ 2 ≠ y j ^ 2)
    (h : v 0 * (y 1 * y 2 ^ 3 - y 2 * y 1 ^ 3) + v 1 * (y 2 * y 0 ^ 3 - y 0 * y 2 ^ 3) +
      v 2 * (y 0 * y 1 ^ 3 - y 1 * y 0 ^ 3) = 0) : ∃ α β : ℝ, v = α • (fun n => y n ^ 3) + β • y := by
  have sub : y j ^ 2 - y i ^ 2 ≠ 0 := sub_ne_zero.2 hij.symm
  have key : ∀ k, v k * (y i * y j * (y j ^ 2 - y i ^ 2)) =
      (y i * v j - y j * v i) * y k ^ 3 + (v i * y j ^ 3 - v j * y i ^ 3) * y k := by
    intro k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;> first
        | exact absurd rfl hij
        | ring1
        | linear_combination h
        | linear_combination -h
  refine ⟨(y i * v j - y j * v i) / (y i * y j * (y j ^ 2 - y i ^ 2)),
    (v i * y j ^ 3 - v j * y i ^ 3) / (y i * y j * (y j ^ 2 - y i ^ 2)), funext fun k => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [eq_div_of_mul_eq (mul_ne_zero (mul_ne_zero hi hj) sub) (key k)]
  ring

/-- what does not change relative to the strengths along their own law is made of that law -/
private theorem made_of_law {u v : Fin 3 → ℝ} (h0 : u 0 ≠ 0) (h1 : u 0 * v 1 - u 1 * v 0 = 0)
    (h2 : u 0 * v 2 - u 2 * v 0 = 0) :
    v = (v 0 / u 0) • u := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> field_simp
  · linear_combination h1
  · linear_combination h2

/-- a change of the tables alone, multiplied by a number -/
private theorem tables_smul (c : ℝ) (u : QuarkTables 3) : ((c • u, 0) : AllNumbers) = c • ((u, 0) : AllNumbers) :=
  Prod.ext rfl (smul_zero c).symm

section rests
variable {m : ℕ} {W : Set AllNumbers} {F : AllNumbers → Fin m → ℝ} {b : Fin 3 → ℝ} {x : AllNumbers}

/-- equations that leave out the electron and its relatives: what they do not see -/
private theorem rests_without_leptons (hF : WorldEquations W F) (hR : AlwaysRight b W F)
    (free : ∀ x ∈ W, F x = 0 → ∀ v : Fin 3 → ℝ, fderiv ℝ F x (0, v, 0) = 0) (hx : x ∈ W) (h0 : F x = 0)
    (ord : x.1 ∈ ordinaryWorlds Set.univ) (g0 : x.2.2.1 0 ≠ 0) {v : AllNumbers}
    (hv : fderiv ℝ (twoRatios x.1) x.1 v.1 = 0) {c : ℝ} (hc : v.2.2.1 = c • fun i => b i * x.2.2.1 i ^ 3) :
    fderiv ℝ F x v = 0 := by
  have q0 := fun {x : AllNumbers} (hx : x ∈ W) (h0 : F x = 0) => quiet_without_leptons hF hR free hx h0
  -- the two tables may push each other apart
  have hE : MoveQuiet W F growBoth := fun x hx h0 => by
    rw [growBoth_eval]
    exact (q0 hx h0).2.1
  have sc : ContDiff ℝ 1 fun r : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ => -(3 / 5) * r.2.1 0 ^ 2 := by fun_prop
  have sG : ContDiff ℝ 1 fun r : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ =>
      ((0, fun i => b i * r.2.1 i ^ 3, 0) : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ) := by fun_prop
  have hS : MoveQuiet W F pushApart := fun x hx h0 => by
    have h1 := bystander_bracket hF.worlds_open hF.smooth hF.independent (V := growBoth) (V₁ := pushApart)
      (V₂ := growFirst) (3 / 2) sc sG hE (fun x hx h0 => (q0 hx h0).2.2) x hx h0
    rw [(bracket_growth x.1).1, (bracket_growth x.1).2.1, smul_zero, add_zero, smul_smul] at h1
    rw [tables_smul, map_smul] at h1
    exact (smul_eq_zero.1 h1).resolve_left (by norm_num)
  have rest : ∀ x ∈ W, F x = 0 → fderiv ℝ F x ((0 : ℝ) • wordMove growFirst x.1 +
      (-(3 / 5) * x.2.2.1 0 ^ 2) • wordMove growFirst x.1, 0, fun i => b i * x.2.2.1 i ^ 3, 0) = 0 := by
    intro x hx h0
    have h1 := (q0 hx h0).2.2
    have e : (((0 : ℝ) • wordMove growFirst x.1 + (-(3 / 5) * x.2.2.1 0 ^ 2) • wordMove growFirst x.1,
        0, fun i => b i * x.2.2.1 i ^ 3, 0) : AllNumbers) = ((3 / 2 : ℝ) • wordMove pushApart x.1 +
        (-(3 / 5) * x.2.2.1 0 ^ 2) • wordMove (term 1 [], term 0 []) x.1, 0, fun i => b i * x.2.2.1 i ^ 3, 0) -
          (3 / 2 : ℝ) • (wordMove pushApart x.1, 0) := by
      refine Prod.ext ?_ (by simp)
      rw [Prod.fst_sub, Prod.smul_fst, zero_smul, zero_add, add_sub_cancel_left]
      rfl
    rw [e, map_sub, map_smul, h1, hS x hx h0, smul_zero, sub_zero]
  -- where the first strength is not zero
  have hO : IsOpen {x : AllNumbers | x.2.2.1 0 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  have hF' := hF.restrict (W₁ := W ∩ {x | x.2.2.1 0 ≠ 0}) Set.inter_subset_left (hF.worlds_open.inter hO)
  have hP : MoveQuiet (W ∩ {x | x.2.2.1 0 ≠ 0}) F (Word.both (term 1 [true])) := fun x hx h0 => by
    have h1 := bystander_bracket hF.worlds_open hF.smooth hF.independent (V := pushApart) (V₁ := growFirst)
      (V₂ := growFirst) 0 sc sG hS rest x hx.1 h0
    rw [(bracket_growth x.1).2.2, zero_smul, zero_add, smul_smul] at h1
    rw [tables_smul, map_smul] at h1
    refine (smul_eq_zero.1 h1).resolve_left ?_
    have h2 : x.2.2.1 0 ^ 2 ≠ 0 := pow_ne_zero 2 hx.2
    intro h3
    exact h2 (by linear_combination h3 * (5 / 6))
  have X := product_table_only hF' (fun x hx h0 => hS x hx.1 h0) hP (x := x) ⟨hx, g0⟩ h0 ord.2.1 ord.2.2.1 ord.2.2.2
  obtain ⟨w, E, -⟩ := q0 hx h0
  obtain ⟨L, hL⟩ : ∃ L : AllNumbers →ₗ[ℝ] (Fin m → ℝ), L = (fderiv ℝ F x).toLinearMap := ⟨_, rfl⟩
  have val : ∀ v, fderiv ℝ F x v = L v := fun v => by rw [hL]; rfl
  have t := two_tables L x.1
  have a1 : L (tablePoint (of x.1.1) 0, 0) - L (tablePoint 0 (of x.1.2), 0) = 0 := by
    have h1 := X 1
    rw [Matrix.one_mul, conjTranspose_one, Matrix.one_mul, val] at h1
    rw [← h1, ← map_sub, Prod.mk_sub_mk, point_sub, sub_zero, zero_sub, sub_zero]
  rw [← val (x.1, 0), E] at t
  have a2 : L (tablePoint 0 (of x.1.2), 0) = 0 := by
    have h2 : (2 : ℝ) • L (tablePoint 0 (of x.1.2), 0) = 0 := by linear_combination (norm := module) t - a1
    exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
  have a3 : L (tablePoint (of x.1.1) 0, 0) = 0 := by rw [a2, sub_zero] at a1; exact a1
  have hT : fderiv ℝ F x (v.1, 0) = 0 := by
    refine ratios_fix ord (T := (fderiv ℝ F x).comp (ContinuousLinearMap.inl ℝ _ _)) X (fun Z' Z'' hZ' hZ'' => ?_)
      ((val _).trans a2) hv
    have h1 := turning_quiet_all hF hx h0 (Z := 0) (by simp) hZ' hZ''
    rwa [Matrix.zero_mul, Matrix.zero_mul, zero_add, zero_add] at h1
  have a4 : L (0, 0, fun i => b i * x.2.2.1 i ^ 3, 0) = 0 := by
    have h1 := rest x hx h0
    rw [zero_smul, zero_add, val, four_parts, growFirst, firstGrows_eval] at h1
    rw [tables_smul, map_smul, a3, smul_zero, zero_add, zero_smul, add_zero, ← val (0, 0, 0)] at h1
    have h2 : fderiv ℝ F x ((0, 0, 0) : AllNumbers) = 0 := map_zero _
    rwa [h2, zero_add] at h1
  obtain ⟨vq, vy, vg, vh⟩ := v
  rw [val, four_parts, ← val (vq, 0), hT, ← val (0, vy, 0), free x hx h0, ← val (0, 0, 0, 1), w, smul_zero, add_zero,
    add_zero, zero_add]
  have hc' : vg = c • fun i => b i * x.2.2.1 i ^ 3 := hc
  have e : ((0, 0, c • fun i => b i * x.2.2.1 i ^ 3, 0) : AllNumbers) =
      c • ((0, 0, fun i => b i * x.2.2.1 i ^ 3, 0) : AllNumbers) := by simp
  rw [hc', e, map_smul, a4, smul_zero]

end rests

section rests
variable {m : ℕ} {W : Set AllNumbers} {F : AllNumbers → Fin m → ℝ} {b : Fin 3 → ℝ} {x : AllNumbers}

/-- equations that leave out the strengths of the forces: what they do not see -/
private theorem rests_without_strengths (hF : WorldEquations W F) (hR : AlwaysRight b W F)
    (free : ∀ x ∈ W, F x = 0 → ∀ v : Fin 3 → ℝ, fderiv ℝ F x (0, 0, v, 0) = 0) (hx : x ∈ W) (h0 : F x = 0)
    (ord : x.1 ∈ ordinaryWorlds Set.univ) {v : AllNumbers}
    (hv : fderiv ℝ (twoRatios x.1) x.1 v.1 = 0) {α β : ℝ} (hl : v.2.1 = α • (fun n => x.2.1 n ^ 3) + β • x.2.1) :
    fderiv ℝ F x v = 0 := by
  have q0 := fun {x : AllNumbers} (hx : x ∈ W) (h0 : F x = 0) => quiet_without_strengths hF hR free hx h0
  have hE : MoveQuiet W F growBoth := fun x hx h0 => by
    have h1 := two_tables (fderiv ℝ F x).toLinearMap x.1
    rw [growBoth_eval]
    refine h1.symm.trans ?_
    exact (congrArg₂ (· + ·) (q0 hx h0).2.1 (q0 hx h0).2.2.1).trans (add_zero 0)
  have hA : MoveQuiet W F growFirst := fun x hx h0 => by
    rw [growFirst, firstGrows_eval]
    exact (q0 hx h0).2.1
  have sG : ContDiff ℝ 1 fun r : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ =>
      ((fun i => r.1 i ^ 3, 0) : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ) := by fun_prop
  have hS : MoveQuiet W F pushApart := fun x hx h0 => by
    have h1 := bystander_bracket hF.worlds_open hF.smooth hF.independent (V := growBoth) (V₁ := pushApart)
      (V₂ := pushApart) 1 (c := fun _ => 0) contDiff_const sG hE (fun x hx h0 => by
        rw [one_smul, zero_smul, add_zero]
        exact (q0 hx h0).2.2.2.2) x hx h0
    rw [(bracket_growth x.1).1, one_smul, zero_smul, add_zero, tables_smul, map_smul] at h1
    exact (smul_eq_zero.1 h1).resolve_left (by norm_num)
  have hP : MoveQuiet W F (Word.both (term 1 [true])) := fun x hx h0 => by
    have h1 := (moves_closed hF).bracket hS hA x hx h0
    rw [(bracket_growth x.1).2.2, tables_smul, map_smul] at h1
    exact (smul_eq_zero.1 h1).resolve_left (by norm_num)
  have X := product_table_only hF hS hP hx h0 ord.2.1 ord.2.2.1 ord.2.2.2
  obtain ⟨w, -, a2, a3, a4⟩ := q0 hx h0
  have hT : fderiv ℝ F x (v.1, 0) = 0 := by
    refine ratios_fix ord (T := (fderiv ℝ F x).comp (ContinuousLinearMap.inl ℝ _ _)) X (fun Z' Z'' hZ' hZ'' => ?_)
      a2 hv
    have h1 := turning_quiet_all hF hx h0 (Z := 0) (by simp) hZ' hZ''
    rwa [Matrix.zero_mul, Matrix.zero_mul, zero_add, zero_add] at h1
  have a5 : fderiv ℝ F x (0, fun i => x.2.1 i ^ 3, 0) = 0 := by
    have e : ((0, fun i => x.2.1 i ^ 3, 0) : AllNumbers) =
        (wordMove pushApart x.1, fun i => x.2.1 i ^ 3, 0) - (wordMove pushApart x.1, 0) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    rw [e, map_sub, a4, hS x hx h0, sub_zero]
  obtain ⟨L, hL⟩ : ∃ L : AllNumbers →ₗ[ℝ] (Fin m → ℝ), L = (fderiv ℝ F x).toLinearMap := ⟨_, rfl⟩
  have val : ∀ v, fderiv ℝ F x v = L v := fun v => by rw [hL]; rfl
  obtain ⟨vq, vy, vg, vh⟩ := v
  have hl' : vy = α • (fun n => x.2.1 n ^ 3) + β • x.2.1 := hl
  have e : ((0, α • (fun n => x.2.1 n ^ 3) + β • x.2.1, 0) : AllNumbers) =
      α • ((0, fun n => x.2.1 n ^ 3, 0) : AllNumbers) + β • ((0, x.2.1, 0) : AllNumbers) := by simp
  rw [val, four_parts, ← val (vq, 0), hT, ← val (0, 0, vg, 0), free x hx h0, ← val (0, 0, 0, 1), w, smul_zero,
    add_zero, add_zero, zero_add, hl', e, map_add, map_smul, map_smul, ← val, ← val, a5, a3, smul_zero, smul_zero,
    add_zero]

/-- equations that leave out the quarks: what they do not see -/
private theorem rests_without_quarks (hF : WorldEquations W F) (hR : AlwaysRight b W F)
    (free : ∀ x ∈ W, F x = 0 → ∀ v : QuarkTables 3, fderiv ℝ F x (v, 0) = 0) (hx : x ∈ W) (h0 : F x = 0)
    {v : AllNumbers} {α β : ℝ} (hl : v.2.1 = α • (fun n => x.2.1 n ^ 3) + β • x.2.1) {c : ℝ}
    (hc : v.2.2.1 = c • fun i => b i * x.2.2.1 i ^ 3) : fderiv ℝ F x v = 0 := by
  have q0 := fun {x : AllNumbers} (hx : x ∈ W) (h0 : F x = 0) => quiet_without_quarks hF hR free hx h0
  obtain ⟨w, a3, a4⟩ := q0 hx h0
  have s1 : ContDiff ℝ 1 fun x : AllNumbers => ((0, x.2.1, 0) : AllNumbers) := by fun_prop
  have s2 : ContDiff ℝ 1 fun x : AllNumbers =>
      ((0, (3 / 2 : ℝ) • fun i => x.2.1 i ^ 3, fun i => b i * x.2.2.1 i ^ 3, 0) : AllNumbers) := by fun_prop
  have a5 : fderiv ℝ F x (0, fun i => x.2.1 i ^ 3, 0) = 0 := by
    have d1 : HasDerivAt (fun t : ℝ => (fun x : AllNumbers =>
        ((0, (3 / 2 : ℝ) • fun i => x.2.1 i ^ 3, fun i => b i * x.2.2.1 i ^ 3, 0) : AllNumbers))
          (x + t • ((0, x.2.1, 0) : AllNumbers))) (0, (9 / 2 : ℝ) • fun i => x.2.1 i ^ 3, 0) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (3 / 2 : ℝ) • fun i => (x.2.1 i + t * x.2.1 i) ^ 3)
          ((9 / 2 : ℝ) • fun i => x.2.1 i ^ 3) 0 := hasDerivAt_pi.2 fun i => by
        have h2 := ((((hasDerivAt_id (0 : ℝ)).mul_const (x.2.1 i)).const_add (x.2.1 i)).fun_pow 3).const_mul
          (3 / 2 : ℝ)
        refine h2.congr_deriv ?_
        simp only [id, zero_mul, add_zero, one_mul, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      have h2 := (hasDerivAt_const (0 : ℝ) (0 : QuarkTables 3)).prodMk (h1.prodMk
        (hasDerivAt_const (0 : ℝ) ((fun i => b i * x.2.2.1 i ^ 3, 0) : (Fin 3 → ℝ) × ℝ)))
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
      funext i
      simp
    have d2 : HasDerivAt (fun t : ℝ => (fun x : AllNumbers => ((0, x.2.1, 0) : AllNumbers))
        (x + t • ((0, (3 / 2 : ℝ) • fun i => x.2.1 i ^ 3, fun i => b i * x.2.2.1 i ^ 3, 0) : AllNumbers)))
          (0, (3 / 2 : ℝ) • fun i => x.2.1 i ^ 3, 0) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x.2.1 + t • ((3 / 2 : ℝ) • fun i => x.2.1 i ^ 3))
          ((3 / 2 : ℝ) • fun i => x.2.1 i ^ 3) 0 := by
        simpa only [one_smul, id] using
          ((hasDerivAt_id (0 : ℝ)).smul_const ((3 / 2 : ℝ) • fun i => x.2.1 i ^ 3)).const_add x.2.1
      exact (hasDerivAt_const (0 : ℝ) (0 : QuarkTables 3)).prodMk (h1.prodMk
        (hasDerivAt_const (0 : ℝ) (0 : (Fin 3 → ℝ) × ℝ)))
    have h1 := bracket_rests hF.worlds_open hF.smooth hF.independent s2 s1 (fun x hx h0 => (q0 hx h0).2.2)
      (fun x hx h0 => (q0 hx h0).2.1) hx h0 d1 d2
    have e : ((0, (9 / 2 : ℝ) • fun i => x.2.1 i ^ 3, 0) : AllNumbers) - (0, (3 / 2 : ℝ) • fun i => x.2.1 i ^ 3, 0) =
        (3 : ℝ) • ((0, fun i => x.2.1 i ^ 3, 0) : AllNumbers) := by
      refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
      funext i
      simp only [Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, map_smul] at h1
    exact (smul_eq_zero.1 h1).resolve_left (by norm_num)
  have a6 : fderiv ℝ F x (0, 0, fun i => b i * x.2.2.1 i ^ 3, 0) = 0 := by
    have e : ((0, 0, fun i => b i * x.2.2.1 i ^ 3, 0) : AllNumbers) =
        (0, (3 / 2 : ℝ) • fun i => x.2.1 i ^ 3, fun i => b i * x.2.2.1 i ^ 3, 0) -
          (3 / 2 : ℝ) • ((0, fun i => x.2.1 i ^ 3, 0) : AllNumbers) := by simp
    rw [e, map_sub, map_smul, a4, a5, smul_zero, sub_zero]
  obtain ⟨L, hL⟩ : ∃ L : AllNumbers →ₗ[ℝ] (Fin m → ℝ), L = (fderiv ℝ F x).toLinearMap := ⟨_, rfl⟩
  have val : ∀ v, fderiv ℝ F x v = L v := fun v => by rw [hL]; rfl
  obtain ⟨vq, vy, vg, vh⟩ := v
  have hl' : vy = α • (fun n => x.2.1 n ^ 3) + β • x.2.1 := hl
  have hc' : vg = c • fun i => b i * x.2.2.1 i ^ 3 := hc
  have e1 : ((0, α • (fun n => x.2.1 n ^ 3) + β • x.2.1, 0) : AllNumbers) =
      α • ((0, fun n => x.2.1 n ^ 3, 0) : AllNumbers) + β • ((0, x.2.1, 0) : AllNumbers) := by simp
  have e2 : ((0, 0, c • fun i => b i * x.2.2.1 i ^ 3, 0) : AllNumbers) =
      c • ((0, 0, fun i => b i * x.2.2.1 i ^ 3, 0) : AllNumbers) := by simp
  rw [val, four_parts, ← val (vq, 0), free x hx h0, ← val (0, 0, 0, 1), w, smul_zero, add_zero, zero_add, hl', hc', e1,
    e2, map_add, map_smul, map_smul, map_smul, ← val, ← val, ← val, a5, a3, a6, smul_zero, smul_zero, smul_zero,
    add_zero, add_zero]

/-- equations that are right at every energy for lists of particles that differ in the force `i` alone do not see the
strength of this force, where it is not zero -/
private theorem strength_unseen (hF : WorldEquations W F) {b' : Fin 3 → ℝ} (hR : AlwaysRight b W F)
    (hR' : AlwaysRight b' W F)
    {i : Fin 3} (other : ∀ j, j ≠ i → b j = b' j) (differ : b i ≠ b' i) (hx : x ∈ W) (h0 : F x = 0)
    (gi : x.2.2.1 i ≠ 0) (c : ℝ) : fderiv ℝ F x (0, 0, Pi.single i c, 0) = 0 := by
  have h1 := law_quiet hF hR x hx h0
  have h2 := law_quiet hF hR' x hx h0
  have e : allChange b x - allChange b' x =
      ((b i - b' i) * x.2.2.1 i ^ 3) • ((0, 0, Pi.single i 1, 0) : AllNumbers) := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [allChange]
    · simp [allChange]
    · funext j
      rcases eq_or_ne j i with rfl | h
      · simp [allChange, sub_mul]
      · simp [allChange, other j h, h]
    · simp [allChange]
  have h3 : fderiv ℝ F x (allChange b x - allChange b' x) = 0 := by rw [map_sub, h1, h2, sub_zero]
  rw [e, map_smul] at h3
  have h4 := (smul_eq_zero.1 h3).resolve_left (mul_ne_zero (sub_ne_zero.2 differ) (pow_ne_zero 3 gi))
  have e2 : ((0, 0, Pi.single i c, 0) : AllNumbers) = c • ((0, 0, Pi.single i 1, 0) : AllNumbers) := by
    refine Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext ?_ (by simp)))
    funext j
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h]
  rw [e2, map_smul, h4, smul_zero]

end rests

/-- independent equations whose changes follow the numbers `K` are at most as many as these numbers -/
private theorem as_many_as {E H : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup H] [Module ℝ H] [Module.Finite ℝ H]
    {m : ℕ} {L : E →ₗ[ℝ] (Fin m → ℝ)} (onto : Function.Surjective L) (K : E →ₗ[ℝ] H)
    (keep : ∀ v, K v = 0 → L v = 0) : m ≤ Module.finrank ℝ H := by
  choose v hv using fun i : Fin m => onto (Pi.single i 1)
  have h1 : LinearIndependent ℝ fun i => K (v i) := by
    refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
    have h2 := keep (∑ i, c i • v i) (by simpa only [map_sum, map_smul] using hc)
    simp only [map_sum, map_smul, hv] at h2
    simpa [Finset.sum_apply, Pi.single_apply] using congrFun h2 i
  simpa using h1.fintype_card_le_finrank

/-- the strengths relative to a given change `u` of them -/
private theorem strengths_relative (u : Fin 3 → ℝ) : ∃ K : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), ∀ v, K v = 0 →
    u 0 * v 1 - u 1 * v 0 = 0 ∧ u 0 * v 2 - u 2 * v 0 = 0 :=
  ⟨{ toFun := fun v => ![u 0 * v 1 - u 1 * v 0, u 0 * v 2 - u 2 * v 0]
     map_add' := fun v w => by
       funext i
       fin_cases i <;> simp <;> ring
     map_smul' := fun c v => by
       funext i
       fin_cases i <;> simp <;> ring }, fun _ h => ⟨congrFun h 0, congrFun h 1⟩⟩

/-- the volume of a change of three numbers together with the numbers and their cubes -/
private theorem growth_volume (y : Fin 3 → ℝ) : ∃ K : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, ∀ v, K v =
    v 0 * (y 1 * y 2 ^ 3 - y 2 * y 1 ^ 3) + v 1 * (y 2 * y 0 ^ 3 - y 0 * y 2 ^ 3) +
      v 2 * (y 0 * y 1 ^ 3 - y 1 * y 0 ^ 3) :=
  ⟨{ toFun := fun v => v 0 * (y 1 * y 2 ^ 3 - y 2 * y 1 ^ 3) + v 1 * (y 2 * y 0 ^ 3 - y 0 * y 2 ^ 3) +
       v 2 * (y 0 * y 1 ^ 3 - y 1 * y 0 ^ 3)
     map_add' := fun v w => by
       simp only [Pi.add_apply]
       ring
     map_smul' := fun c v => by
       simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
       ring }, fun _ => rfl⟩

section bounds
variable {m : ℕ} {W : Set AllNumbers} {F : AllNumbers → Fin m → ℝ} {b : Fin 3 → ℝ} {x : AllNumbers}

private theorem free_leptons (hF : WorldEquations W F)
    (out : ∀ x ∈ W, ∀ y ∈ W, x.1 = y.1 → x.2.2 = y.2.2 → F x = 0 → F y = 0) :
    ∀ x ∈ W, F x = 0 → ∀ v : Fin 3 → ℝ, fderiv ℝ F x (0, v, 0) = 0 := fun x hx h0 v =>
  free_direction hF.worlds_open hx (hF.differentiableAt hx) fun t ht => out x hx _ ht (by simp) (by simp) h0

private theorem free_strengths (hF : WorldEquations W F)
    (out : ∀ x ∈ W, ∀ y ∈ W, x.1 = y.1 → x.2.1 = y.2.1 → x.2.2.2 = y.2.2.2 → F x = 0 → F y = 0) :
    ∀ x ∈ W, F x = 0 → ∀ v : Fin 3 → ℝ, fderiv ℝ F x (0, 0, v, 0) = 0 := fun x hx h0 v =>
  free_direction hF.worlds_open hx (hF.differentiableAt hx) fun t ht =>
    out x hx _ ht (by simp) (by simp) (by simp) h0

private theorem free_quarks (hF : WorldEquations W F) (out : ∀ x ∈ W, ∀ y ∈ W, x.2 = y.2 → F x = 0 → F y = 0) :
    ∀ x ∈ W, F x = 0 → ∀ v : QuarkTables 3, fderiv ℝ F x (v, 0) = 0 := fun x hx h0 v =>
  free_direction hF.worlds_open hx (hF.differentiableAt hx) fun t ht => out x hx _ ht (by simp) h0

private theorem rules_without_leptons (hF : WorldEquations W F) (hR : AlwaysRight b W F)
    (out : ∀ x ∈ W, ∀ y ∈ W, x.1 = y.1 → x.2.2 = y.2.2 → F x = 0 → F y = 0) (hx : x ∈ W) (h0 : F x = 0)
    (dA : (of x.1.1).det ≠ 0) (dB : (of x.1.2).det ≠ 0) (dJ : (mixingTable (of x.1.1) (of x.1.2)).det ≠ 0)
    (b0 : b 0 ≠ 0) (g0 : x.2.2.1 0 ≠ 0) : m ≤ 4 := by
  obtain ⟨K, hK⟩ := strengths_relative fun i => b i * x.2.2.1 i ^ 3
  have h1 := as_many_as (L := (fderiv ℝ F x).toLinearMap) (hF.independent x hx h0)
    (((fderiv ℝ (twoRatios x.1) x.1).toLinearMap ∘ₗ LinearMap.fst ℝ _ _).prod
      (K ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _)) fun v hv => by
    have h2 := congrArg Prod.fst hv
    have h3 := hK v.2.2.1 (congrArg Prod.snd hv)
    exact rests_without_leptons hF hR (free_leptons hF out) hx h0 ⟨trivial, dA, dB, dJ⟩ g0 h2
      (made_of_law (mul_ne_zero b0 (pow_ne_zero 3 g0)) h3.1 h3.2)
  simpa using h1

private theorem rules_without_strengths (hF : WorldEquations W F) (hR : AlwaysRight b W F)
    (out : ∀ x ∈ W, ∀ y ∈ W, x.1 = y.1 → x.2.1 = y.2.1 → x.2.2.2 = y.2.2.2 → F x = 0 → F y = 0) (hx : x ∈ W)
    (h0 : F x = 0) (dA : (of x.1.1).det ≠ 0) (dB : (of x.1.2).det ≠ 0)
    (dJ : (mixingTable (of x.1.1) (of x.1.2)).det ≠ 0) {i j : Fin 3} (hi : x.2.1 i ≠ 0) (hj : x.2.1 j ≠ 0)
    (hij : x.2.1 i ^ 2 ≠ x.2.1 j ^ 2) : m ≤ 3 := by
  obtain ⟨K, hK⟩ := growth_volume x.2.1
  have h1 := as_many_as (L := (fderiv ℝ F x).toLinearMap) (hF.independent x hx h0)
    (((fderiv ℝ (twoRatios x.1) x.1).toLinearMap ∘ₗ LinearMap.fst ℝ _ _).prod
      (K ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _)) fun v hv => by
    have h2 := congrArg Prod.fst hv
    obtain ⟨α, β, h3⟩ := made_of_growth hi hj hij ((hK v.2.1).symm.trans (congrArg Prod.snd hv))
    exact rests_without_strengths hF hR (free_strengths hF out) hx h0 ⟨trivial, dA, dB, dJ⟩ h2 h3
  simpa using h1

private theorem rules_without_quarks (hF : WorldEquations W F) (hR : AlwaysRight b W F)
    (out : ∀ x ∈ W, ∀ y ∈ W, x.2 = y.2 → F x = 0 → F y = 0) (hx : x ∈ W) (h0 : F x = 0) {i j : Fin 3}
    (hi : x.2.1 i ≠ 0) (hj : x.2.1 j ≠ 0) (hij : x.2.1 i ^ 2 ≠ x.2.1 j ^ 2) (b0 : b 0 ≠ 0) (g0 : x.2.2.1 0 ≠ 0) :
    m ≤ 3 := by
  obtain ⟨K, hK⟩ := growth_volume x.2.1
  obtain ⟨K', hK'⟩ := strengths_relative fun i => b i * x.2.2.1 i ^ 3
  have h1 := as_many_as (L := (fderiv ℝ F x).toLinearMap) (hF.independent x hx h0)
    ((K ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _).prod
      (K' ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _)) fun v hv => by
    obtain ⟨α, β, h2⟩ := made_of_growth hi hj hij ((hK v.2.1).symm.trans (congrArg Prod.fst hv))
    have h3 := hK' v.2.2.1 (congrArg Prod.snd hv)
    exact rests_without_quarks hF hR (free_quarks hF out) hx h0 h2
      (made_of_law (mul_ne_zero b0 (pow_ne_zero 3 g0)) h3.1 h3.2)
  simpa using h1

/-- equations that are right for many lists of particles do not see the strengths -/
private theorem strengths_unseen (hF : WorldEquations W F) {C : Set (Fin 3 → ℝ)} (hR : ∀ b ∈ C, AlwaysRight b W F)
    (many : ∀ i, ∃ b ∈ C, ∃ b' ∈ C, b i ≠ b' i ∧ ∀ j, j ≠ i → b j = b' j) :
    ∀ x ∈ W ∩ {x : AllNumbers | ∀ i, x.2.2.1 i ≠ 0}, F x = 0 → ∀ v : Fin 3 → ℝ, fderiv ℝ F x (0, 0, v, 0) = 0 := by
  intro x hx h0 v
  have e : ((0, 0, v, 0) : AllNumbers) = (0, 0, Pi.single 0 (v 0), 0) + (0, 0, Pi.single 1 (v 1), 0) +
      (0, 0, Pi.single 2 (v 2), 0) := by
    refine Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext ?_ (by simp)))
    funext j
    fin_cases j <;> simp
  have one : ∀ i, fderiv ℝ F x (0, 0, Pi.single i (v i), 0) = 0 := fun i => by
    obtain ⟨b, hb, b', hb', ne, other⟩ := many i
    exact strength_unseen hF (hR b hb) (hR b' hb') other ne hx.1 h0 (hx.2 i) _
  rw [e, map_add, map_add, one, one, one, add_zero, add_zero]

private theorem strengths_open : IsOpen {x : AllNumbers | ∀ i, x.2.2.1 i ≠ 0} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (by fun_prop) continuous_const

private theorem rules_for_unknown_particles (hF : WorldEquations W F) {C : Set (Fin 3 → ℝ)}
    (hR : ∀ b ∈ C, AlwaysRight b W F) (many : ∀ i, ∃ b ∈ C, ∃ b' ∈ C, b i ≠ b' i ∧ ∀ j, j ≠ i → b j = b' j)
    (hx : x ∈ W) (h0 : F x = 0) (dA : (of x.1.1).det ≠ 0) (dB : (of x.1.2).det ≠ 0)
    (dJ : (mixingTable (of x.1.1) (of x.1.2)).det ≠ 0) {i j : Fin 3} (hi : x.2.1 i ≠ 0) (hj : x.2.1 j ≠ 0)
    (hij : x.2.1 i ^ 2 ≠ x.2.1 j ^ 2) (g0 : ∀ i, x.2.2.1 i ≠ 0) : m ≤ 3 := by
  obtain ⟨b, hb, -⟩ := many 0
  have hF' := hF.restrict (W₁ := W ∩ {x | ∀ i, x.2.2.1 i ≠ 0}) Set.inter_subset_left
    (hF.worlds_open.inter strengths_open)
  obtain ⟨K, hK⟩ := growth_volume x.2.1
  have h1 := as_many_as (L := (fderiv ℝ F x).toLinearMap) (hF.independent x hx h0)
    (((fderiv ℝ (twoRatios x.1) x.1).toLinearMap ∘ₗ LinearMap.fst ℝ _ _).prod
      (K ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _)) fun v hv => by
    have h2 := congrArg Prod.fst hv
    obtain ⟨α, β, h3⟩ := made_of_growth hi hj hij ((hK v.2.1).symm.trans (congrArg Prod.snd hv))
    exact rests_without_strengths hF' ((hR b hb).restrict Set.inter_subset_left) (strengths_unseen hF hR many)
      ⟨hx, g0⟩ h0 ⟨trivial, dA, dB, dJ⟩ h2 h3
  simpa using h1

end bounds

/-- the strengths are positive -/
private def positiveStrengths : Set (Fin 3 → ℝ) := {g | ∀ i, 0 < g i}

/-- two numbers made of the three strengths, minus their values for the strengths `g₀` -/
private noncomputable def strengthGaps (b g₀ g : Fin 3 → ℝ) (n : Fin 2) : ℝ :=
  b 0 / g n.succ ^ 2 - b n.succ / g 0 ^ 2 - (b 0 / g₀ n.succ ^ 2 - b n.succ / g₀ 0 ^ 2)

private theorem strengthGaps_smooth (b g₀ : Fin 3 → ℝ) : IsOpen positiveStrengths ∧
    ContDiffOn ℝ 2 (strengthGaps b g₀) positiveStrengths := by
  constructor
  · simp only [positiveStrengths, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  · intro g hg
    have n0 : g 0 ^ 2 ≠ 0 := pow_ne_zero 2 (hg 0).ne'
    refine (contDiffAt_pi.2 fun n => ?_).contDiffWithinAt
    have n1 : g n.succ ^ 2 ≠ 0 := pow_ne_zero 2 (hg n.succ).ne'
    unfold strengthGaps
    fun_prop (disch := assumption)

/-- how the two numbers change along a path of strengths -/
private theorem strengthGaps_change (b g₀ : Fin 3 → ℝ) {g : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {t : ℝ}
    (hg : ∀ i, HasDerivAt (fun u => g u i) (v i) t) (pos : g t ∈ positiveStrengths) (n : Fin 2) :
    HasDerivAt (fun u => strengthGaps b g₀ (g u) n)
      (-2 * b 0 * v n.succ / g t n.succ ^ 3 + 2 * b n.succ * v 0 / g t 0 ^ 3) t := by
  have d : ∀ (c : ℝ) (i : Fin 3), HasDerivAt (fun u => c / g u i ^ 2) (-2 * c * v i / g t i ^ 3) t := fun c i => by
    have p := (pos i).ne'
    refine ((hasDerivAt_const t c).fun_div ((hg i).fun_pow 2) (pow_ne_zero 2 p)).congr_deriv ?_
    field_simp
    ring
  refine (((d (b 0) n.succ).fun_sub (d (b n.succ) 0)).sub_const _).congr_deriv ?_
  ring

private theorem strengthGaps_slope (b g₀ : Fin 3 → ℝ) {g : Fin 3 → ℝ} (hg : g ∈ positiveStrengths) (v : Fin 3 → ℝ) :
    fderiv ℝ (strengthGaps b g₀) g v = fun n => -2 * b 0 * v n.succ / g n.succ ^ 3 + 2 * b n.succ * v 0 / g 0 ^ 3 := by
  have line : ∀ i, HasDerivAt (fun u : ℝ => (g + u • v) i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (g i)
  have e : g + (0 : ℝ) • v = g := by rw [zero_smul, add_zero]
  have h1 : HasFDerivAt (strengthGaps b g₀) (fderiv ℝ (strengthGaps b g₀) g) (g + (0 : ℝ) • v) := by
    rw [e]
    exact (((strengthGaps_smooth b g₀).2.contDiffAt ((strengthGaps_smooth b g₀).1.mem_nhds hg)).differentiableAt
      (by norm_num)).hasFDerivAt
  refine (HasFDerivAt.comp_hasDerivAt (0 : ℝ) h1 (hasDerivAt_pi.2 line)).unique (hasDerivAt_pi.2 fun n => ?_)
  have h2 := strengthGaps_change b g₀ line (by rw [e]; exact hg) n
  rwa [e] at h2

private theorem strengthGaps_onto {b : Fin 3 → ℝ} (b0 : b 0 ≠ 0) (g₀ : Fin 3 → ℝ) {g : Fin 3 → ℝ}
    (hg : g ∈ positiveStrengths) : Function.Surjective (fderiv ℝ (strengthGaps b g₀) g) := fun z => by
  refine ⟨Fin.cons 0 fun n => -(z n * g n.succ ^ 3 / (2 * b 0)), ?_⟩
  rw [strengthGaps_slope b g₀ hg]
  funext n
  have p := (hg n.succ).ne'
  simp only [Fin.cons_succ, Fin.cons_zero, mul_zero, zero_div, add_zero]
  field_simp

/-- where the two numbers rest, the strengths change as by their own law -/
private theorem strengthGaps_rest {b : Fin 3 → ℝ} (b0 : b 0 ≠ 0) (g₀ : Fin 3 → ℝ) {g v : Fin 3 → ℝ}
    (hg : g ∈ positiveStrengths) (hv : fderiv ℝ (strengthGaps b g₀) g v = 0) :
    v = (v 0 / (b 0 * g 0 ^ 3)) • fun i => b i * g i ^ 3 := by
  rw [strengthGaps_slope b g₀ hg] at hv
  have p0 := (hg 0).ne'
  have key : ∀ n : Fin 2, b 0 * g 0 ^ 3 * v n.succ - b n.succ * g n.succ ^ 3 * v 0 = 0 := fun n => by
    have h1 := congrFun hv n
    have p := (hg n.succ).ne'
    simp only [Pi.zero_apply] at h1
    field_simp at h1
    linear_combination -h1 / 2
  exact made_of_law (u := fun i => b i * g i ^ 3) (mul_ne_zero b0 (pow_ne_zero 3 p0)) (key 0) (key 1)

/-- along the law of the strengths both numbers rest -/
private theorem strengthGaps_same (b g₀ : Fin 3 → ℝ) {g : ℝ → Fin 3 → ℝ} {t₁ t₂ : ℝ}
    (h : ∀ t ∈ Set.Ioo t₁ t₂, g t ∈ positiveStrengths ∧ ∀ i, HasDerivAt (fun u => g u i) (b i * g t i ^ 3) t) {t t' : ℝ}
    (ht : t ∈ Set.Ioo t₁ t₂) (ht' : t' ∈ Set.Ioo t₁ t₂) : strengthGaps b g₀ (g t) = strengthGaps b g₀ (g t') := by
  funext n
  refine same_on_stretch (f := fun u => strengthGaps b g₀ (g u) n) (fun u hu => ?_) ht ht'
  refine (strengthGaps_change b g₀ (h u hu).2 (h u hu).1 n).congr_deriv ?_
  have p0 := ((h u hu).1 0).ne'
  have p := ((h u hu).1 n.succ).ne'
  field_simp
  ring

/-- the values of independent equations between two separate parts of the numbers, side by side -/
private theorem side_by_side {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] {k₁ k₂ : ℕ} {G₁ : E₁ → Fin k₁ → ℝ} {G₂ : E₂ → Fin k₂ → ℝ} {O₁ : Set E₁} {O₂ : Set E₂}
    (h₁ : IsOpen O₁) (h₂ : IsOpen O₂) (s₁ : ContDiffOn ℝ 2 G₁ O₁) (s₂ : ContDiffOn ℝ 2 G₂ O₂)
    (onto₁ : ∀ x ∈ O₁, Function.Surjective (fderiv ℝ G₁ x)) (onto₂ : ∀ x ∈ O₂, Function.Surjective (fderiv ℝ G₂ x)) :
    ContDiffOn ℝ 2 (fun x : E₁ × E₂ => Fin.append (G₁ x.1) (G₂ x.2)) (O₁ ×ˢ O₂) ∧ ∀ x ∈ O₁ ×ˢ O₂,
      Function.Surjective (fderiv ℝ (fun x : E₁ × E₂ => Fin.append (G₁ x.1) (G₂ x.2)) x) ∧
        ∀ v, fderiv ℝ (fun x : E₁ × E₂ => Fin.append (G₁ x.1) (G₂ x.2)) x v = 0 →
          fderiv ℝ G₁ x.1 v.1 = 0 ∧ fderiv ℝ G₂ x.2 v.2 = 0 := by
  have t₁ : ContDiffOn ℝ 2 (fun x : E₁ × E₂ => G₁ x.1) (O₁ ×ˢ O₂) := s₁.comp contDiffOn_fst fun x hx => hx.1
  have t₂ : ContDiffOn ℝ 2 (fun x : E₁ × E₂ => G₂ x.2) (O₁ ×ˢ O₂) := s₂.comp contDiffOn_snd fun x hx => hx.2
  have smooth : ContDiffOn ℝ 2 (fun x : E₁ × E₂ => Fin.append (G₁ x.1) (G₂ x.2)) (O₁ ×ˢ O₂) := by
    refine contDiffOn_pi.2 fun n => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) n
    · simpa only [Fin.append_left] using contDiffOn_pi.1 t₁ i
    · simpa only [Fin.append_right] using contDiffOn_pi.1 t₂ i
  refine ⟨smooth, fun x hx => ?_⟩
  have d₁ : HasFDerivAt (fun x : E₁ × E₂ => G₁ x.1) ((fderiv ℝ G₁ x.1).comp (ContinuousLinearMap.fst ℝ _ _)) x :=
    (((s₁.contDiffAt (h₁.mem_nhds hx.1)).differentiableAt (by norm_num)).hasFDerivAt).comp x hasFDerivAt_fst
  have d₂ : HasFDerivAt (fun x : E₁ × E₂ => G₂ x.2) ((fderiv ℝ G₂ x.2).comp (ContinuousLinearMap.snd ℝ _ _)) x :=
    (((s₂.contDiffAt (h₂.mem_nhds hx.2)).differentiableAt (by norm_num)).hasFDerivAt).comp x hasFDerivAt_snd
  have d := ((smooth.contDiffAt ((h₁.prod h₂).mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have val : ∀ v, fderiv ℝ (fun x : E₁ × E₂ => Fin.append (G₁ x.1) (G₂ x.2)) x v =
      Fin.append (fderiv ℝ G₁ x.1 v.1) (fderiv ℝ G₂ x.2 v.2) := by
    intro v
    funext n
    have e := hasFDerivAt_pi'.1 d
    refine Fin.addCases (fun i => ?_) (fun i => ?_) n
    · have h3 := e (Fin.castAdd k₂ i)
      simp only [Fin.append_left] at h3
      rw [Fin.append_left]
      exact congrArg (· v) (h3.unique (hasFDerivAt_pi'.1 d₁ i))
    · have h3 := e (Fin.natAdd k₁ i)
      simp only [Fin.append_right] at h3
      rw [Fin.append_right]
      exact congrArg (· v) (h3.unique (hasFDerivAt_pi'.1 d₂ i))
  constructor
  · intro z
    obtain ⟨v₁, hv₁⟩ := onto₁ _ hx.1 fun i => z (Fin.castAdd k₂ i)
    obtain ⟨v₂, hv₂⟩ := onto₂ _ hx.2 fun i => z (Fin.natAdd k₁ i)
    refine ⟨(v₁, v₂), ?_⟩
    rw [val, hv₁, hv₂]
    funext n
    refine Fin.addCases (fun i => ?_) (fun i => ?_) n
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  · intro v hv
    rw [val] at hv
    constructor
    · funext i
      have h3 := congrFun hv (Fin.castAdd k₂ i)
      rwa [Fin.append_left] at h3
    · funext i
      have h3 := congrFun hv (Fin.natAdd k₁ i)
      rwa [Fin.append_right] at h3

/-- A world like ours: no quark is massless, the mixing of the quarks tells matter from antimatter, the electron, the
muon and the tau have positive masses, those of the muon and the tau differ, and the strengths of the three forces are
positive. The demand on the mixing also says that no two quarks of one kind have the same mass. -/
structure LikeOurs (x : AllNumbers) : Prop where
  up : (of x.1.1).det ≠ 0
  down : (of x.1.2).det ≠ 0
  mixing : (mixingTable (of x.1.1) (of x.1.2)).det ≠ 0
  leptons : ∀ i, 0 < x.2.1 i
  different : x.2.1 1 ≠ x.2.1 2
  forces : ∀ i, 0 < x.2.2.1 i

/-- Five numbers of a world. The first two are the ratios of the quarks of `product_ratios_are_steady`. The third is the
ratio of the electron, the muon and the tau of `lepton_gap_ratio_is_steady`. The last two are made of the strengths of
the three forces and of the numbers `b` that say how these change. None of the five changes with the energy
(`five_numbers_are_steady`). The first two and the last two are in print since 2010, up to factors (Harrison, Krishnan
and Scott; the last two are in their eqs. (19) and (20)). -/
noncomputable def fiveNumbers (b : Fin 3 → ℝ) (x : AllNumbers) : Fin 5 → ℝ :=
  ![powerRatio 2 ((of x.1.1)ᴴ * of x.1.2), powerRatio 3 ((of x.1.1)ᴴ * of x.1.2),
    (1 / x.2.1 0 ^ 2 - 1 / x.2.1 1 ^ 2) / (1 / x.2.1 1 ^ 2 - 1 / x.2.1 2 ^ 2),
    b 0 / x.2.2.1 1 ^ 2 - b 1 / x.2.2.1 0 ^ 2, b 0 / x.2.2.1 2 ^ 2 - b 2 / x.2.2.1 0 ^ 2]

/-- The equations `F = 0` leave out the quarks: whether a world of `W` obeys them does not depend on the two tables of
the quarks. -/
def LeavesOutQuarks {m : ℕ} (W : Set AllNumbers) (F : AllNumbers → Fin m → ℝ) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, x.2 = y.2 → F x = 0 → F y = 0

/-- The equations `F = 0` leave out the electron, the muon and the tau: whether a world of `W` obeys them does not
depend on the masses of these three. -/
def LeavesOutLeptons {m : ℕ} (W : Set AllNumbers) (F : AllNumbers → Fin m → ℝ) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, x.1 = y.1 → x.2.2 = y.2.2 → F x = 0 → F y = 0

/-- The equations `F = 0` leave out the strengths of the forces: whether a world of `W` obeys them does not depend on
the three strengths. -/
def LeavesOutStrengths {m : ℕ} (W : Set AllNumbers) (F : AllNumbers → Fin m → ℝ) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, x.1 = y.1 → x.2.1 = y.2.1 → x.2.2.2 = y.2.2.2 → F x = 0 → F y = 0

/-- where the ratio of the two gaps has the value of a given world once, it has it at every energy -/
private theorem gapRatio_same (x₀ : Fin 3 → ℝ) {x : ℝ → Fin 3 → ℝ} {a : ℝ → ℝ} {t₁ t₂ : ℝ}
    (h : ∀ t ∈ Set.Ioo t₁ t₂, x t ∈ gapWorlds ∧ ∀ i, HasDerivAt (fun u => x u i) ((3 / 2 * x t i ^ 2 + a t) * x t i) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Ioo t₁ t₂) (ht : t ∈ Set.Ioo t₁ t₂) : gapRatio x₀ (x t) = gapRatio x₀ (x t₀) := by
  have h1 := (gap_equation (3 / 2) (x t₀)).right x a t₁ t₂ h t₀ ht₀ (funext fun _ => sub_self _) t ht
  funext n
  have h2 := congrFun h1 n
  simp only [gapRatio, Pi.zero_apply] at h2 ⊢
  linear_combination h2

/-- two worlds whose two ratios agree -/
private theorem ratios_agree (x₀ : QuarkTables 3) {x y : QuarkTables 3} (h : twoRatios x y = 0) :
    twoRatios x₀ y = twoRatios x₀ x := by
  funext n
  have h1 := congrFun h n
  simp only [twoRatios, Pi.zero_apply] at h1 ⊢
  linear_combination h1

/-- a part `p` of the numbers of a world, and independent numbers `G` made of it that are the same at every energy -/
private structure KnownPart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} (b : Fin 3 → ℝ)
    (p : AllNumbers →L[ℝ] E) (O : Set E) (G : E → Fin k → ℝ) : Prop where
  domain_open : IsOpen O
  smooth : ContDiffOn ℝ 2 G O
  onto : ∀ y ∈ O, Function.Surjective (fderiv ℝ G y)
  every : Function.Surjective p
  ours : ∀ x, LikeOurs x → p x ∈ O
  turned : ∀ (A B U V V' : Matrix (Fin 3) (Fin 3) ℂ) (y : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ), U * Uᴴ = 1 → V * Vᴴ = 1 →
    V' * V'ᴴ = 1 → LikeOurs (tablePoint A B, y) → LikeOurs (tablePoint (U * A * V) (U * B * V'), y) →
      G (p (tablePoint (U * A * V) (U * B * V'), y)) = G (p (tablePoint A B, y))
  steady : ∀ (x : ℝ → AllNumbers) (t₁ t₂ : ℝ), (∀ t ∈ Set.Ioo t₁ t₂, LikeOurs (x t) ∧ AllNumbersRun b x t) →
    ∀ t₀ ∈ Set.Ioo t₁ t₂, ∀ t ∈ Set.Ioo t₁ t₂, G (p (x t)) = G (p (x t₀))

/-- the tables of the quarks, the masses of the electron and its relatives, and the strengths, as parts of a world -/
private noncomputable def quarkPart : AllNumbers →L[ℝ] QuarkTables 3 := ContinuousLinearMap.fst ℝ _ _
private noncomputable def leptonPart : AllNumbers →L[ℝ] (Fin 3 → ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
private noncomputable def strengthPart : AllNumbers →L[ℝ] (Fin 3 → ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

private theorem quarks_known (b : Fin 3 → ℝ) (x₀ : QuarkTables 3) :
    KnownPart b quarkPart (ordinaryWorlds Set.univ) (twoRatios x₀) where
  domain_open := ordinaryWorlds_open isOpen_univ
  smooth := (two_ratios x₀).1.smooth
  onto x hx := by
    rw [ratios_slope_same x₀ x]
    exact (two_ratios x).1.independent x hx (funext fun _ => sub_self _)
  every q := ⟨(q, 0), rfl⟩
  ours _ h := ⟨trivial, h.up, h.down, h.mixing⟩
  turned A B U V V' y hU hV hV' h h' := ratios_agree x₀ ((two_ratios (tablePoint A B)).1.turned A B U V V' hU hV hV'
    ⟨trivial, h.up, h.down, h.mixing⟩ ⟨trivial, h'.up, h'.down, h'.mixing⟩ (funext fun _ => sub_self _))
  steady x t₁ t₂ h t₀ ht₀ t ht := ratios_agree x₀ ((two_ratios (x t₀).1).2 (Set.Ioo t₁ t₂) (fun t => (x t).2.2.1)
    (fun t ht => (h t ht).1.forces) (fun t => of (x t).1.1) (fun t => of (x t).1.2) (fun t => ∑ i, (x t).2.1 i ^ 2)
    t₁ t₂ subset_rfl (fun t ht => ⟨Finset.sum_nonneg fun i _ => sq_nonneg _,
      ⟨trivial, (h t ht).1.up, (h t ht).1.down, (h t ht).1.mixing⟩, (h t ht).2.quarks⟩) t₀ ht₀
        (funext fun _ => sub_self _) t ht)

private theorem leptons_known (b : Fin 3 → ℝ) (y₀ : Fin 3 → ℝ) : KnownPart b leptonPart gapWorlds (gapRatio y₀) where
  domain_open := (gapRatio_smooth y₀).1
  smooth := (gapRatio_smooth y₀).2
  onto _ hx := gapRatio_onto y₀ hx
  every y := ⟨(0, y, 0), rfl⟩
  ours _ h := ⟨h.leptons, h.different⟩
  turned _ _ _ _ _ _ _ _ _ _ _ := rfl
  steady x _ _ h _ ht₀ _ ht := gapRatio_same y₀ (x := fun t => (x t).2.1)
    (a := fun t => massSum (x t) - 9 / 4 * (x t).2.2.1 0 ^ 2 - 9 / 4 * (x t).2.2.1 1 ^ 2)
    (fun t ht => ⟨⟨(h t ht).1.leptons, (h t ht).1.different⟩, (h t ht).2.leptons⟩) ht₀ ht

private theorem strengths_known {b : Fin 3 → ℝ} (b0 : b 0 ≠ 0) (g₀ : Fin 3 → ℝ) :
    KnownPart b strengthPart positiveStrengths (strengthGaps b g₀) where
  domain_open := (strengthGaps_smooth b g₀).1
  smooth := (strengthGaps_smooth b g₀).2
  onto _ hx := strengthGaps_onto b0 g₀ hx
  every g := ⟨(0, 0, g, 0), rfl⟩
  ours _ h := h.forces
  turned _ _ _ _ _ _ _ _ _ _ _ := rfl
  steady x _ _ h _ ht₀ _ ht := strengthGaps_same b g₀ (g := fun t => (x t).2.2.1)
    (fun t ht => ⟨(h t ht).1.forces, (h t ht).2.strengths⟩) ht ht₀

private theorem likeOurs_open : IsOpen {x : AllNumbers | LikeOurs x} := by
  have e : {x : AllNumbers | LikeOurs x} = quarkPart ⁻¹' ordinaryWorlds Set.univ ∩
      (leptonPart ⁻¹' gapWorlds ∩ strengthPart ⁻¹' positiveStrengths) := by
    ext x
    exact ⟨fun h => ⟨⟨trivial, h.up, h.down, h.mixing⟩, ⟨h.leptons, h.different⟩, h.forces⟩,
      fun h => ⟨h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2.1.1, h.2.1.2, h.2.2⟩⟩
  rw [e]
  exact ((ordinaryWorlds_open isOpen_univ).preimage quarkPart.continuous).inter
    (((gapRatio_smooth 0).1.preimage leptonPart.continuous).inter
      ((strengthGaps_smooth 0 0).1.preimage strengthPart.continuous))

section known
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {p₁ : AllNumbers →L[ℝ] E₁} {p₂ : AllNumbers →L[ℝ] E₂} {k₁ k₂ : ℕ} {G₁ : E₁ → Fin k₁ → ℝ} {G₂ : E₂ → Fin k₂ → ℝ}
  {O₁ : Set E₁} {O₂ : Set E₂} {b : Fin 3 → ℝ}

/-- two known parts, taken together -/
private theorem KnownPart.both (h₁ : KnownPart b p₁ O₁ G₁) (h₂ : KnownPart b p₂ O₂ G₂)
    (every : Function.Surjective (p₁.prod p₂)) :
    KnownPart b (p₁.prod p₂) (O₁ ×ˢ O₂) (fun y => Fin.append (G₁ y.1) (G₂ y.2)) where
  domain_open := h₁.domain_open.prod h₂.domain_open
  smooth := (side_by_side h₁.domain_open h₂.domain_open h₁.smooth h₂.smooth h₁.onto h₂.onto).1
  onto y hy := ((side_by_side h₁.domain_open h₂.domain_open h₁.smooth h₂.smooth h₁.onto h₂.onto).2 y hy).1
  every := every
  ours x hx := ⟨h₁.ours x hx, h₂.ours x hx⟩
  turned A B U V V' y hU hV hV' h h' :=
    congrArg₂ Fin.append (h₁.turned A B U V V' y hU hV hV' h h') (h₂.turned A B U V V' y hU hV hV' h h')
  steady x t₁ t₂ h t₀ ht₀ t ht := congrArg₂ Fin.append (h₁.steady x t₁ t₂ h t₀ ht₀ t ht)
    (h₂.steady x t₁ t₂ h t₀ ht₀ t ht)

/-- where the numbers of two known parts rest, those of each part do -/
private theorem KnownPart.rest (h₁ : KnownPart b p₁ O₁ G₁) (h₂ : KnownPart b p₂ O₂ G₂) {y v : E₁ × E₂}
    (hy : y ∈ O₁ ×ˢ O₂)
    (hv : fderiv ℝ (fun y : E₁ × E₂ => Fin.append (G₁ y.1) (G₂ y.2)) y v = 0) :
    fderiv ℝ G₁ y.1 v.1 = 0 ∧ fderiv ℝ G₂ y.2 v.2 = 0 :=
  ((side_by_side h₁.domain_open h₂.domain_open h₁.smooth h₂.smooth h₁.onto h₂.onto).2 y hy).2 v hv

/-- a single one of the numbers -/
private theorem KnownPart.single (h : KnownPart b p₁ O₁ G₁) (i : Fin k₁) :
    KnownPart b p₁ O₁ (fun y (_ : Fin 1) => G₁ y i) where
  domain_open := h.domain_open
  smooth := contDiffOn_pi.2 fun _ => contDiffOn_pi.1 h.smooth i
  onto y hy z := by
    obtain ⟨v, hv⟩ := h.onto y hy (Pi.single i (z 0))
    refine ⟨v, funext fun n => ?_⟩
    have d := ((h.smooth.contDiffAt (h.domain_open.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    have h1 : HasFDerivAt (fun y (_ : Fin 1) => G₁ y i)
        (ContinuousLinearMap.pi fun _ : Fin 1 => (ContinuousLinearMap.proj i).comp (fderiv ℝ G₁ y)) y :=
      hasFDerivAt_pi.2 fun _ => hasFDerivAt_pi'.1 d i
    rw [h1.fderiv, Subsingleton.elim n 0]
    change fderiv ℝ G₁ y v i = z 0
    rw [hv, Pi.single_eq_same]
  every := h.every
  ours := h.ours
  turned A B U V V' y hU hV hV' h1 h2 := funext fun _ => congrFun (h.turned A B U V V' y hU hV hV' h1 h2) i
  steady x t₁ t₂ h1 t₀ ht₀ t ht := funext fun _ => congrFun (h.steady x t₁ t₂ h1 t₀ ht₀ t ht) i

/-- the slopes of the numbers of a known part -/
private theorem KnownPart.slope (h : KnownPart b p₁ O₁ G₁) {x : AllNumbers} (ours : LikeOurs x) (v : AllNumbers) :
    fderiv ℝ (fun x => G₁ (p₁ x)) x v = fderiv ℝ G₁ (p₁ x) (p₁ v) := by
  have d := (((h.smooth.contDiffAt (h.domain_open.mem_nhds (h.ours x ours))).differentiableAt
    (by norm_num)).hasFDerivAt).comp x p₁.hasFDerivAt
  exact congrArg (· v) d.fderiv

/-- small changes of a world can change the numbers of a known part in every direction -/
private theorem KnownPart.independent (h : KnownPart b p₁ O₁ G₁) {x : AllNumbers} (ours : LikeOurs x) :
    Function.Surjective (fderiv ℝ (fun x => G₁ (p₁ x)) x) := fun z => by
  obtain ⟨w, hw⟩ := h.onto _ (h.ours x ours) z
  obtain ⟨v, rfl⟩ := h.every w
  exact ⟨v, (h.slope ours v).trans hw⟩

/-- that the numbers of a known part are zero are independent equations that are right at every energy -/
private theorem KnownPart.equations (h : KnownPart b p₁ O₁ G₁) : WorldEquations {x | LikeOurs x} (fun x => G₁ (p₁ x)) ∧
    AlwaysRight b {x | LikeOurs x} (fun x => G₁ (p₁ x)) :=
  ⟨⟨likeOurs_open, h.smooth.comp p₁.contDiff.contDiffOn h.ours, fun _ hx _ => h.independent hx,
    fun A B U V V' y hU hV hV' h1 h2 h0 => (h.turned A B U V V' y hU hV hV' h1 h2).trans h0⟩,
    fun x t₁ t₂ h1 t₀ ht₀ h0 t ht => (h.steady x t₁ t₂ h1 t₀ ht₀ t ht).trans h0⟩

/-- equations that see only changes of a known part follow its numbers along every path of worlds like ours -/
private theorem KnownPart.follow (h : KnownPart b p₁ O₁ G₁) {m : ℕ} {W : Set AllNumbers} {F : AllNumbers → Fin m → ℝ}
    (hF : WorldEquations W F)
    (keep : ∀ x ∈ W, LikeOurs x → F x = 0 → ∀ v, fderiv ℝ G₁ (p₁ x) (p₁ v) = 0 → fderiv ℝ F x v = 0)
    {x : ℝ → AllNumbers} (smooth : ContDiff ℝ 1 x) (hW : ∀ t, x t ∈ W) (ours : ∀ t, LikeOurs (x t))
    (same : ∀ t, G₁ (p₁ (x t)) = G₁ (p₁ (x 0))) (h0 : F (x 0) = 0) (t : ℝ) : F (x t) = 0 :=
  right_along_path (O := W ∩ {x | LikeOurs x}) (G := fun x => G₁ (p₁ x)) (hF.worlds_open.inter likeOurs_open)
    (hF.smooth.mono Set.inter_subset_left) (h.equations.1.smooth.mono Set.inter_subset_right)
    (fun y hy => hF.independent y hy.1) (fun _ hy => h.independent hy.2)
    (fun y hy hy0 v hv => keep y hy.1 hy.2 hy0 v ((h.slope hy.2 v).symm.trans hv)) smooth (fun t => ⟨hW t, ours t⟩)
    same h0 t

end known

section results
variable {m : ℕ} {W : Set AllNumbers} {F : AllNumbers → Fin m → ℝ} {b : Fin 3 → ℝ}

private theorem LikeOurs.squares_differ {x : AllNumbers} (h : LikeOurs x) : x.2.1 1 ^ 2 ≠ x.2.1 2 ^ 2 := fun e =>
  h.different ((pow_left_inj₀ (h.leptons 1).le (h.leptons 2).le two_ne_zero).1 e)

/-- **To first order in the Standard Model at most three independent smooth equations between the pure numbers that
change with the energy can hold in a world like ours and stay right at every energy if they leave out the quarks, at
most three if they leave out the strengths of the forces, and at most four if they leave out the electron, the muon and
the tau, as long as the neutrinos have no mass or are their own antiparticles and no equation names their masses.** The
numbers are those of `AllNumbers`. Equations leave out a group of numbers if it does not matter for them, taken
together, which values these numbers have. They stay right if they are right at every energy as soon as they are right
at one, as `AlwaysRight` says, above the masses of all particles and so above about the mass of the top quark. For a
world like ours see `LikeOurs`. As many equations are possible (`as_many_rules_are_possible`), and all of them are about
five numbers (`rules_without_one_group_follow_five_numbers`). The three numbers `b` say how the strengths change, and
all that is asked of them is that the first is not zero. So the same holds if there are further particles that feel
nothing but the forces. Not covered are equations that name all three groups, in one equation
(`a_sixth_number_names_all_groups` gives one) or taken together, equations that name an energy, such as those between
the masses of particles at rest, and equations that name the masses of the neutrinos. -/
theorem rules_without_one_group_are_few (b0 : b 0 ≠ 0) (hF : WorldEquations W F) (hR : AlwaysRight b W F)
    {x : AllNumbers} (hx : x ∈ W) (h0 : F x = 0) (ours : LikeOurs x) :
    (LeavesOutQuarks W F → m ≤ 3) ∧ (LeavesOutStrengths W F → m ≤ 3) ∧ (LeavesOutLeptons W F → m ≤ 4) :=
  ⟨fun out => rules_without_quarks hF hR out hx h0 (ours.leptons 1).ne' (ours.leptons 2).ne' ours.squares_differ b0
      (ours.forces 0).ne',
    fun out => rules_without_strengths hF hR out hx h0 ours.up ours.down ours.mixing (ours.leptons 1).ne'
      (ours.leptons 2).ne' ours.squares_differ,
    fun out => rules_without_leptons hF hR out hx h0 ours.up ours.down ours.mixing b0 (ours.forces 0).ne'⟩

/-- equations that leave out one of the three groups do not see a change along which the two ratios rest, the masses of
the electron and its relatives change by their cubes and a common growth, and the strengths by their own law -/
private theorem rests_without_one_group (hF : WorldEquations W F) (hR : AlwaysRight b W F)
    (out : LeavesOutQuarks W F ∨ LeavesOutStrengths W F ∨ LeavesOutLeptons W F) {x : AllNumbers} (hx : x ∈ W)
    (h0 : F x = 0) (ours : LikeOurs x) {v : AllNumbers} (hv : fderiv ℝ (twoRatios x.1) x.1 v.1 = 0) {α β c : ℝ}
    (hl : v.2.1 = α • (fun n => x.2.1 n ^ 3) + β • x.2.1) (hc : v.2.2.1 = c • fun i => b i * x.2.2.1 i ^ 3) :
    fderiv ℝ F x v = 0 := by
  have ord : x.1 ∈ ordinaryWorlds Set.univ := ⟨trivial, ours.up, ours.down, ours.mixing⟩
  rcases out with out | out | out
  · exact rests_without_quarks hF hR (free_quarks hF out) hx h0 hl hc
  · exact rests_without_strengths hF hR (free_strengths hF out) hx h0 ord hv hl
  · exact rests_without_leptons hF hR (free_leptons hF out) hx h0 ord (ours.forces 0).ne' hv hc

/-- **To first order in the Standard Model at most five independent smooth equations between the pure numbers that
change with the energy can hold together in a world like ours if each of them leaves out the quarks, or the strengths of
the forces, or the electron, the muon and the tau, and if each of them stays right by itself at every energy, as long as
the neutrinos have no mass or are their own antiparticles and no equation names their masses.** So different equations
may leave out different groups. Five are possible (`as_many_rules_are_possible`), and each single one follows the five
numbers of `rules_without_one_group_follow_five_numbers`. Not covered are equations that are right at every energy only
together, and there more are possible: up to sixteen, each without a group, describe the one history of a world (by
hand, not formalised). -/
theorem separate_rules_are_at_most_five (b0 : b 0 ≠ 0)
    (each : ∀ i, WorldEquations W (fun x (_ : Fin 1) => F x i) ∧ AlwaysRight b W (fun x (_ : Fin 1) => F x i) ∧
      (LeavesOutQuarks W (fun x (_ : Fin 1) => F x i) ∨ LeavesOutStrengths W (fun x (_ : Fin 1) => F x i) ∨
        LeavesOutLeptons W (fun x (_ : Fin 1) => F x i)))
    {x : AllNumbers} (hx : x ∈ W) (h0 : F x = 0) (ours : LikeOurs x)
    (independent : Function.Surjective (fderiv ℝ F x)) : m ≤ 5 := by
  obtain ⟨K, hK⟩ := growth_volume x.2.1
  obtain ⟨K', hK'⟩ := strengths_relative fun i => b i * x.2.2.1 i ^ 3
  have d : DifferentiableAt ℝ F x :=
    differentiableAt_pi.2 fun i => differentiableAt_pi.1 ((each i).1.differentiableAt hx) 0
  have h1 := as_many_as (L := (fderiv ℝ F x).toLinearMap) independent
    ((((fderiv ℝ (twoRatios x.1) x.1).toLinearMap ∘ₗ LinearMap.fst ℝ _ _).prod
      (K ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _)).prod
        (K' ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _)) fun v hv => by
    have e := congrArg Prod.fst hv
    have e₃ := hK' v.2.2.1 (congrArg Prod.snd hv)
    obtain ⟨α, β, hl⟩ := made_of_growth (ours.leptons 1).ne' (ours.leptons 2).ne' ours.squares_differ
      ((hK v.2.1).symm.trans (congrArg Prod.snd e))
    funext i
    obtain ⟨hF, hR, out⟩ := each i
    have h2 := rests_without_one_group hF hR out hx (funext fun _ => congrFun h0 i) ours (congrArg Prod.fst e) hl
      (made_of_law (mul_ne_zero b0 (pow_ne_zero 3 (ours.forces 0).ne')) e₃.1 e₃.2)
    have h3 := (hasFDerivAt_pi'.1 d.hasFDerivAt i).unique
      (hasFDerivAt_pi'.1 (hF.differentiableAt hx).hasFDerivAt (0 : Fin 1))
    exact (congrArg (· v) h3).trans (congrFun h2 0)
  simpa using h1

/-- **If the neutrinos have no mass or are their own antiparticles, five numbers of every world like ours are the same
at every energy, to first order in the Standard Model: two ratios of the quarks, one ratio of the electron, the muon and
the tau, and two numbers made of the strengths of the three forces.** They are those of `fiveNumbers`. The world changes
with the energy between `t₁` and `t₂` and stays one like ours. Energies are here those above the masses of all
particles. That these numbers stay the same is known or an easy check. The results below say that nothing else is left
for equations that leave out one of the three groups. -/
theorem five_numbers_are_steady (b : Fin 3 → ℝ) {x : ℝ → AllNumbers} {t₁ t₂ : ℝ}
    (h : ∀ t ∈ Set.Ioo t₁ t₂, LikeOurs (x t) ∧ AllNumbersRun b x t) {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Ioo t₁ t₂)
    (ht : t ∈ Set.Ioo t₁ t₂) : fiveNumbers b (x t) = fiveNumbers b (x t₀) := by
  have q := (quarks_known b (x t₀).1).steady x t₁ t₂ h t₀ ht₀ t ht
  have l := (leptons_known b (x t₀).2.1).steady x t₁ t₂ h t₀ ht₀ t ht
  have g := strengthGaps_same b (x t₀).2.2.1 (g := fun t => (x t).2.2.1)
    (fun t ht => ⟨(h t ht).1.forces, (h t ht).2.strengths⟩) ht ht₀
  funext n
  fin_cases n
  · exact sub_left_injective (congrFun q 0)
  · exact sub_left_injective (congrFun q 1)
  · exact sub_left_injective (congrFun l 0)
  · exact sub_left_injective (congrFun g 0)
  · exact sub_left_injective (congrFun g 1)

/-- nothing beside nothing is nothing -/
private theorem append_zeros {k₁ k₂ : ℕ} {f : Fin k₁ → ℝ} {g : Fin k₂ → ℝ} (hf : f = 0) (hg : g = 0) :
    Fin.append f g = 0 := by
  rw [hf, hg]
  funext n
  refine Fin.addCases (fun i => ?_) (fun i => ?_) n
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    rfl

/-- the five numbers, minus their values in the world `x₀` -/
private noncomputable def fiveGaps (b : Fin 3 → ℝ) (x₀ x : AllNumbers) : Fin (2 + 1 + 2) → ℝ :=
  Fin.append (Fin.append (twoRatios x₀.1 x.1) (gapRatio x₀.2.1 x.2.1)) (strengthGaps b x₀.2.2.1 x.2.2.1)

/-- the quarks' tables, the masses of the electron and its relatives, and the strengths -/
private theorem five_known (b0 : b 0 ≠ 0) (x₀ : AllNumbers) :
    KnownPart b ((quarkPart.prod leptonPart).prod strengthPart)
      ((ordinaryWorlds Set.univ ×ˢ gapWorlds) ×ˢ positiveStrengths)
      (fun y => Fin.append (Fin.append (twoRatios x₀.1 y.1.1) (gapRatio x₀.2.1 y.1.2))
        (strengthGaps b x₀.2.2.1 y.2)) :=
  ((quarks_known b x₀.1).both (leptons_known b x₀.2.1) fun v => ⟨(v.1, v.2, 0), rfl⟩).both
    (strengths_known b0 x₀.2.2.1) fun v => ⟨(v.1.1, v.1.2, v.2, 0), rfl⟩

/-- each of the five numbers names one group only -/
private theorem each_names_one_group (x₀ : AllNumbers) (W : Set AllNumbers) (i : Fin (2 + 1 + 2)) :
    LeavesOutQuarks W (fun x (_ : Fin 1) => fiveGaps b x₀ x i) ∨
      LeavesOutStrengths W (fun x (_ : Fin 1) => fiveGaps b x₀ x i) ∨
      LeavesOutLeptons W (fun x (_ : Fin 1) => fiveGaps b x₀ x i) := by
  unfold fiveGaps
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Or.inr (Or.inr fun x _ y _ e _ h0 => ?_)
      simp only [Fin.append_left] at h0 ⊢
      rw [← e]
      exact h0
    · refine Or.inl fun x _ y _ e h0 => ?_
      simp only [Fin.append_left, Fin.append_right] at h0 ⊢
      rw [← e]
      exact h0
  · refine Or.inl fun x _ y _ e h0 => ?_
    simp only [Fin.append_right] at h0 ⊢
    rw [← e]
    exact h0

/-- **To first order in the Standard Model there are, for every given world like ours, three independent smooth
equations that leave out the quarks, three that leave out the strengths of the forces, four that leave out the electron,
the muon and the tau, and five of which each leaves out one of these groups, that hold in this world and stay right at
every energy, if the neutrinos have no mass or are their own antiparticles.** They belong to the world: they say that
some of the numbers of `fiveNumbers`, or all of them, have the values that they have in the world `x₀`. Nothing here
says which values these numbers should have. The three equations that leave out the strengths stay right for every list
`b`, so whatever further particles feel nothing but the forces. With `rules_without_one_group_are_few` and
`separate_rules_are_at_most_five` this makes three, three, four and five the largest numbers. -/
theorem as_many_rules_are_possible (b0 : b 0 ≠ 0) (x₀ : AllNumbers) :
    (∃ F : AllNumbers → Fin 3 → ℝ, WorldEquations {x | LikeOurs x} F ∧ AlwaysRight b {x | LikeOurs x} F ∧
      LeavesOutQuarks {x | LikeOurs x} F ∧ F x₀ = 0) ∧
    (∃ F : AllNumbers → Fin 3 → ℝ, WorldEquations {x | LikeOurs x} F ∧ (∀ b', AlwaysRight b' {x | LikeOurs x} F) ∧
      LeavesOutStrengths {x | LikeOurs x} F ∧ F x₀ = 0) ∧
    (∃ F : AllNumbers → Fin 4 → ℝ, WorldEquations {x | LikeOurs x} F ∧ AlwaysRight b {x | LikeOurs x} F ∧
      LeavesOutLeptons {x | LikeOurs x} F ∧ F x₀ = 0) ∧
    ∃ F : AllNumbers → Fin 5 → ℝ, (∀ x, LikeOurs x → Function.Surjective (fderiv ℝ F x)) ∧ F x₀ = 0 ∧
      ∀ i, WorldEquations {x | LikeOurs x} (fun x (_ : Fin 1) => F x i) ∧
        AlwaysRight b {x | LikeOurs x} (fun x (_ : Fin 1) => F x i) ∧
        (LeavesOutQuarks {x | LikeOurs x} (fun x (_ : Fin 1) => F x i) ∨
          LeavesOutStrengths {x | LikeOurs x} (fun x (_ : Fin 1) => F x i) ∨
          LeavesOutLeptons {x | LikeOurs x} (fun x (_ : Fin 1) => F x i)) := by
  have z₁ : twoRatios x₀.1 x₀.1 = 0 := funext fun _ => sub_self _
  have z₂ : gapRatio x₀.2.1 x₀.2.1 = 0 := funext fun _ => sub_self _
  have z₃ : strengthGaps b x₀.2.2.1 x₀.2.2.1 = 0 := funext fun _ => sub_self _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (leptons_known b x₀.2.1).both (strengths_known b0 x₀.2.2.1) fun v => ⟨(0, v.1, v.2, 0), rfl⟩
    refine ⟨fun x => Fin.append (gapRatio x₀.2.1 x.2.1) (strengthGaps b x₀.2.2.1 x.2.2.1), h.equations.1,
      h.equations.2, fun x _ y _ e h0 => ?_, append_zeros z₂ z₃⟩
    beta_reduce
    rw [← e]
    exact h0
  · have h := fun b' => (quarks_known b' x₀.1).both (leptons_known b' x₀.2.1) fun v => ⟨(v.1, v.2, 0), rfl⟩
    refine ⟨fun x => Fin.append (twoRatios x₀.1 x.1) (gapRatio x₀.2.1 x.2.1), (h b).equations.1,
      fun b' => (h b').equations.2, fun x _ y _ e₁ e₂ _ h0 => ?_, append_zeros z₁ z₂⟩
    beta_reduce
    rw [← e₁, ← e₂]
    exact h0
  · have h := (quarks_known b x₀.1).both (strengths_known b0 x₀.2.2.1) fun v => ⟨(v.1, 0, v.2, 0), rfl⟩
    refine ⟨fun x => Fin.append (twoRatios x₀.1 x.1) (strengthGaps b x₀.2.2.1 x.2.2.1), h.equations.1,
      h.equations.2, fun x _ y _ e₁ e₂ h0 => ?_, append_zeros z₁ z₃⟩
    beta_reduce
    rw [← e₁, ← e₂]
    exact h0
  · have h := five_known b0 x₀
    exact ⟨fiveGaps b x₀, fun x hx => h.independent hx, append_zeros (append_zeros z₁ z₂) z₃, fun i =>
      ⟨(h.single i).equations.1, (h.single i).equations.2, each_names_one_group x₀ _ i⟩⟩

/-- where the five numbers agree, so do the known numbers of the parts -/
private theorem same_parts {x y : AllNumbers} (h : ∀ n < 3, fiveNumbers b x n = fiveNumbers b y n) :
    twoRatios y.1 x.1 = twoRatios y.1 y.1 ∧ gapRatio y.2.1 x.2.1 = gapRatio y.2.1 y.2.1 := by
  constructor
  · funext n
    fin_cases n
    · exact congrArg (· - _) (h 0 (by decide))
    · exact congrArg (· - _) (h 1 (by decide))
  · funext _
    exact congrArg (· - _) (h 2 (by decide))

private theorem same_strengths {x y : AllNumbers} (h : fiveNumbers b x = fiveNumbers b y) :
    strengthGaps b y.2.2.1 x.2.2.1 = strengthGaps b y.2.2.1 y.2.2.1 := by
  funext n
  fin_cases n
  · exact congrArg (· - _) (congrFun h 3)
  · exact congrArg (· - _) (congrFun h 4)

/-- **If independent smooth equations between the pure numbers of the Standard Model that change with the energy leave
out the quarks, or the strengths of the forces, or the electron, the muon and the tau, and stay right at every energy,
then they follow five numbers in worlds like ours, to first order and as long as the neutrinos have no mass or are their
own antiparticles and no equation names their masses.** The five are those of `fiveNumbers`: the two ratios of the
quarks, the ratio of the electron, the muon and the tau, and two numbers made of the strengths. That equations follow
them means: if one world obeys the equations, so does every other world that can be reached from there on a path in `W`
through worlds like ours on which the five numbers keep their values. So equations of this kind can speak about these
five numbers only, and, if the worlds on which they are written down fall into separate regions, about the region in
which the world lies. The Higgs field's own number is not among the five. -/
theorem rules_without_one_group_follow_five_numbers (b0 : b 0 ≠ 0) (hF : WorldEquations W F) (hR : AlwaysRight b W F)
    (out : LeavesOutQuarks W F ∨ LeavesOutStrengths W F ∨ LeavesOutLeptons W F) {x : ℝ → AllNumbers}
    (smooth : ContDiff ℝ 1 x) (h : ∀ t, x t ∈ W) (ours : ∀ t, LikeOurs (x t))
    (same : ∀ t, fiveNumbers b (x t) = fiveNumbers b (x 0)) (h0 : F (x 0) = 0) (t : ℝ) : F (x t) = 0 := by
  have k := five_known b0 (x 0)
  refine k.follow hF (fun y hy oy hy0 v hv => ?_) smooth h ours (fun t => ?_) h0 t
  · obtain ⟨e₁, e₃⟩ := (((quarks_known b (x 0).1).both (leptons_known b (x 0).2.1) fun v => ⟨(v.1, v.2, 0), rfl⟩).rest
      (strengths_known b0 (x 0).2.2.1)) (k.ours y oy) hv
    obtain ⟨e₁, e₂⟩ := (quarks_known b (x 0).1).rest (leptons_known b (x 0).2.1) (k.ours y oy).1 e₁
    obtain ⟨α, β, hl⟩ := gapRatio_rest _ ⟨oy.leptons, oy.different⟩ e₂
    exact rests_without_one_group hF hR out hy hy0 oy ((congrArg (· v.1) (congrFun (ratios_slope_same y.1 (x 0).1)
      y.1)).trans e₁) hl (strengthGaps_rest b0 _ oy.forces e₃)
  · have s := same_parts fun n _ => congrFun (same t) n
    exact congrArg₂ Fin.append (congrArg₂ Fin.append s.1 s.2) (same_strengths (same t))

/-- **At most three independent smooth equations between the pure numbers of the Standard Model that change with the
energy can hold in a world like ours and stay right at every energy whatever further particles feel nothing but the
forces, and they follow three numbers, to first order and as long as the neutrinos have no mass or are their own
antiparticles and no equation names their masses.** The equations may name all numbers of `AllNumbers`. The three
numbers are the first three of `fiveNumbers`, the two ratios of the quarks and the ratio of the electron, the muon and
the tau, and none of them contains a strength. That equations follow them means the same as in
`rules_without_one_group_follow_five_numbers`. Further particles of this kind change only the three numbers `b` that say
how the strengths change. It is enough that the equations stay right for some lists `b`, two for each force that differ
in this force alone, for example with the particles of the Standard Model and with these and one further particle that
feels this force and nothing else. Three equations are possible (`as_many_rules_are_possible`). -/
theorem rules_for_every_list_of_particles (hF : WorldEquations W F) {C : Set (Fin 3 → ℝ)}
    (hR : ∀ b ∈ C, AlwaysRight b W F) (many : ∀ i, ∃ b ∈ C, ∃ b' ∈ C, b i ≠ b' i ∧ ∀ j, j ≠ i → b j = b' j) :
    (∀ x ∈ W, F x = 0 → LikeOurs x → m ≤ 3) ∧
      ∀ x : ℝ → AllNumbers, ContDiff ℝ 1 x → (∀ t, x t ∈ W) → (∀ t, LikeOurs (x t)) →
        (∀ t, ∀ n < 3, fiveNumbers 0 (x t) n = fiveNumbers 0 (x 0) n) → F (x 0) = 0 → ∀ t, F (x t) = 0 := by
  refine ⟨fun x hx h0 ours => rules_for_unknown_particles hF hR many hx h0 ours.up ours.down ours.mixing
    (ours.leptons 1).ne' (ours.leptons 2).ne' ours.squares_differ fun i => (ours.forces i).ne',
    fun x smooth h ours same h0 => ?_⟩
  obtain ⟨b, hb, -⟩ := many 0
  have hF' := hF.restrict (W₁ := W ∩ {x | ∀ i, x.2.2.1 i ≠ 0}) Set.inter_subset_left
    (hF.worlds_open.inter strengths_open)
  have k := (quarks_known b (x 0).1).both (leptons_known b (x 0).2.1) fun v => ⟨(v.1, v.2, 0), rfl⟩
  refine k.follow hF (fun y hy oy hy0 v hv => ?_) smooth h ours (fun t => ?_) h0
  · obtain ⟨e₁, e₂⟩ := (quarks_known b (x 0).1).rest (leptons_known b (x 0).2.1) (k.ours y oy) hv
    obtain ⟨α, β, hl⟩ := gapRatio_rest _ ⟨oy.leptons, oy.different⟩ e₂
    exact rests_without_strengths hF' ((hR b hb).restrict Set.inter_subset_left) (strengths_unseen hF hR many)
      ⟨hy, fun i => (oy.forces i).ne'⟩ hy0 ⟨trivial, oy.up, oy.down, oy.mixing⟩
      ((congrArg (· v.1) (congrFun (ratios_slope_same y.1 (x 0).1) y.1)).trans e₁) hl
  · have s := same_parts (same t)
    exact congrArg₂ Fin.append s.1 s.2

end results

/-- A number that names all three groups. It is the logarithm of a product of four factors: the product of the six
masses of the quarks, the third power of the gap `|1 / m₀² - 1 / m₁²|` between the masses of the electron and the muon,
a power of the first strength and one of the third. In the Standard Model the exponents of the two strengths are
`-102 / 41` and `-48 / 7`. Harrison, Krishnan and Scott gave a number of this kind in 2010, for neutrinos that get their
masses in the same way as the quarks (eq. (16)). -/
noncomputable def sixthNumber (b : Fin 3 → ℝ) (x : AllNumbers) : ℝ :=
  Real.log ‖((of x.1.1)ᴴ * of x.1.2).det‖ + 3 * Real.log |1 / x.2.1 0 ^ 2 - 1 / x.2.1 1 ^ 2| -
    51 / (5 * b 0) * Real.log (x.2.2.1 0) + 48 / b 2 * Real.log (x.2.2.1 2)

/-- the determinant of a table of three rows that grows as a whole -/
private theorem det_grows {C : ℝ → Matrix (Fin 3) (Fin 3) ℂ} {c : ℂ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun u => C u i j) (c * C t i j) t) :
    HasDerivAt (fun u => (C u).det) (3 * c * (C t).det) t := by
  simp only [det_fin_three]
  refine ((((((((h 0 0).fun_mul (h 1 1)).fun_mul (h 2 2)).fun_sub (((h 0 0).fun_mul (h 1 2)).fun_mul (h 2 1))).fun_sub
    (((h 0 1).fun_mul (h 1 0)).fun_mul (h 2 2))).fun_add (((h 0 1).fun_mul (h 1 2)).fun_mul (h 2 0))).fun_add
      (((h 0 2).fun_mul (h 1 0)).fun_mul (h 2 1))).fun_sub (((h 0 2).fun_mul (h 1 1)).fun_mul (h 2 0))).congr_deriv ?_
  ring

/-- the logarithm of the size of a complex number that moves -/
private theorem log_size_moves {z : ℝ → ℂ} {z' : ℂ} {t : ℝ} (h : HasDerivAt z z' t) (h0 : z t ≠ 0) :
    HasDerivAt (fun u => Real.log ‖z u‖) ((star (z t) * z').re / ‖z t‖ ^ 2) t := by
  have e : ∀ u, (z u).re ^ 2 + (z u).im ^ 2 = ‖z u‖ ^ 2 := fun u => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have e' : (fun u => Real.log ‖z u‖) = fun u => Real.log ((z u).re ^ 2 + (z u).im ^ 2) / 2 := by
    funext u
    rw [e, Real.log_pow]
    push_cast
    ring
  have d1 : HasDerivAt (fun u => (z u).re) z'.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have d2 : HasDerivAt (fun u => (z u).im) z'.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  have n0 : (z t).re ^ 2 + (z t).im ^ 2 ≠ 0 := by
    rw [e]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  rw [e']
  refine (((d1.fun_pow 2).fun_add (d2.fun_pow 2)).log n0 |>.div_const 2).congr_deriv ?_
  rw [← e, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  field_simp
  ring

/-- the logarithm of the size of a complex number that grows by a real rate -/
private theorem log_size_grows {z : ℝ → ℂ} {c t : ℝ} (h : HasDerivAt z (c * z t) t) (h0 : z t ≠ 0) :
    HasDerivAt (fun u => Real.log ‖z u‖) c t := by
  refine (log_size_moves h h0).congr_deriv ?_
  have e : star (z t) * ((c : ℂ) * z t) = ((c * ‖z t‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, Complex.star_def, mul_comm _ (z t), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rw [e, Complex.ofReal_re, mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))]

/-- the sixth number is the same at every energy -/
private theorem sixthNumber_rests {b : Fin 3 → ℝ} (b0 : b 0 ≠ 0) (b2 : b 2 ≠ 0) {x : ℝ → AllNumbers} {t : ℝ}
    (h : AllNumbersRun b x t) (ours : LikeOurs (x t)) (differ : (x t).2.1 0 ≠ (x t).2.1 1) :
    HasDerivAt (fun u => sixthNumber b (x u)) 0 t := by
  obtain ⟨T, hT⟩ : ∃ T, T = massSum (x t) := ⟨_, rfl⟩
  have d1 : HasDerivAt (fun u => Real.log ‖((of (x u).1.1)ᴴ * of (x u).1.2).det‖)
      (6 * T - 33 / 10 * (x t).2.2.1 0 ^ 2 - 27 / 2 * (x t).2.2.1 1 ^ 2 - 48 * (x t).2.2.1 2 ^ 2) t := by
    refine log_size_grows ?_ (by
      rw [det_mul, det_conjTranspose]
      exact mul_ne_zero (star_ne_zero.2 ours.up) ours.down)
    refine (det_grows (product_runs h.quarks)).congr_deriv ?_
    rw [hT, massSum]
    push_cast
    ring
  have d2 : HasDerivAt (fun u => Real.log |1 / (x u).2.1 0 ^ 2 - 1 / (x u).2.1 1 ^ 2|)
      (-2 * (T - 9 / 4 * (x t).2.2.1 0 ^ 2 - 9 / 4 * (x t).2.2.1 1 ^ 2)) t := by
    simp only [Real.log_abs]
    have p : ∀ i, (x t).2.1 i ≠ 0 := fun i => (ours.leptons i).ne'
    have g : 1 / (x t).2.1 0 ^ 2 - 1 / (x t).2.1 1 ^ 2 ≠ 0 := fun h0 => by
      rw [one_div, one_div] at h0
      exact differ ((pow_left_inj₀ (ours.leptons 0).le (ours.leptons 1).le two_ne_zero).1
        (inv_injective (sub_eq_zero.1 h0)))
    obtain ⟨a, ha⟩ : ∃ a, a = T - 9 / 4 * (x t).2.2.1 0 ^ 2 - 9 / 4 * (x t).2.2.1 1 ^ 2 := ⟨_, rfl⟩
    have l : ∀ i, HasDerivAt (fun u => 1 / (x u).2.1 i ^ 2) (-3 - 2 * a * (1 / (x t).2.1 i ^ 2)) t := fun i => by
      refine ((hasDerivAt_const t (1 : ℝ)).fun_div ((h.leptons i).fun_pow 2) (pow_ne_zero 2 (p i))).congr_deriv ?_
      rw [← hT, ← ha]
      have := p i
      field_simp
      ring
    rw [← ha]
    refine (((l 0).fun_sub (l 1)).log g).congr_deriv ?_
    rw [div_eq_iff g]
    ring
  have d3 : ∀ i, HasDerivAt (fun u => Real.log ((x u).2.2.1 i)) (b i * (x t).2.2.1 i ^ 2) t := fun i => by
    have p := (ours.forces i).ne'
    refine ((h.strengths i).log p).congr_deriv ?_
    field_simp
  refine (((d1.fun_add (d2.const_mul 3)).fun_sub ((d3 0).const_mul (51 / (5 * b 0)))).fun_add
    ((d3 2).const_mul (48 / b 2))).congr_deriv ?_
  field_simp
  ring

/-- the size of the determinant of a unitary table is one -/
private theorem unitary_size {N : ℕ} {V : Matrix (Fin N) (Fin N) ℂ} (hV : V * Vᴴ = 1) : ‖V.det‖ = 1 := by
  have h1 := congrArg (‖·.det‖) hV
  simp only [det_mul, det_conjTranspose, norm_mul, norm_star, det_one, norm_one] at h1
  nlinarith [norm_nonneg V.det]

/-- a product table that is multiplied by a real number keeps its ratios -/
private theorem ratio_scaled {N : ℕ} (m : ℕ) {c : ℝ} (hc : c ≠ 0) (C : Matrix (Fin N) (Fin N) ℂ) :
    powerRatio m ((c : ℂ) • C) = powerRatio m C := by
  have e : ((c : ℂ) • C) * ((c : ℂ) • C)ᴴ = (c ^ 2 : ℝ) • (C * Cᴴ) := by
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Complex.ofReal_mul, ← pow_two, Complex.coe_smul]
  rw [powerRatio, powerRatio, e, smul_pow, trace_smul, trace_smul, Complex.smul_re, Complex.smul_re, smul_eq_mul,
    smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero m (pow_ne_zero 2 hc))]

private theorem sixthNumber_smooth (b : Fin 3 → ℝ) {x : AllNumbers} (ours : LikeOurs x) (differ : x.2.1 0 ≠ x.2.1 1) :
    ContDiffAt ℝ 2 (sixthNumber b) x := by
  have sC := smooth_mul (smooth_adjoint fun i j => (smooth_tables (N := 3) i j).1) fun i j => (smooth_tables i j).2
  have sD := smooth_det sC
  have n0 : ((of x.1.1)ᴴ * of x.1.2).det ≠ 0 := by
    rw [det_mul, det_conjTranspose]
    exact mul_ne_zero (star_ne_zero.2 ours.up) ours.down
  have s1 : ContDiffAt ℝ 2 (fun x : AllNumbers => Real.log ‖((of x.1.1)ᴴ * of x.1.2).det‖) x := by
    have e : (fun x : AllNumbers => Real.log ‖((of x.1.1)ᴴ * of x.1.2).det‖) =
        fun x => Real.log (Complex.normSq ((of x.1.1)ᴴ * of x.1.2).det) / 2 := by
      funext x
      rw [Complex.normSq_eq_norm_sq, Real.log_pow]
      push_cast
      ring
    rw [e]
    exact ((sD.comp contDiff_fst).contDiffAt.log (Complex.normSq_eq_zero.not.2 n0)).div_const 2
  have p0 : x.2.1 0 ^ 2 ≠ 0 := pow_ne_zero 2 (ours.leptons 0).ne'
  have p1 : x.2.1 1 ^ 2 ≠ 0 := pow_ne_zero 2 (ours.leptons 1).ne'
  have g : 1 / x.2.1 0 ^ 2 - 1 / x.2.1 1 ^ 2 ≠ 0 := fun h0 => by
    rw [one_div, one_div] at h0
    exact differ ((pow_left_inj₀ (ours.leptons 0).le (ours.leptons 1).le two_ne_zero).1
      (inv_injective (sub_eq_zero.1 h0)))
  have g0 := (ours.forces 0).ne'
  have g2 := (ours.forces 2).ne'
  have s2 : ContDiffAt ℝ 2 (fun x : AllNumbers => Real.log |1 / x.2.1 0 ^ 2 - 1 / x.2.1 1 ^ 2|) x := by
    simp only [Real.log_abs]
    fun_prop (disch := assumption)
  have s3 : ContDiffAt ℝ 2 (fun x : AllNumbers => Real.log (x.2.2.1 0)) x := by fun_prop (disch := assumption)
  have s4 : ContDiffAt ℝ 2 (fun x : AllNumbers => Real.log (x.2.2.1 2)) x := by fun_prop (disch := assumption)
  exact ((s1.add (contDiffAt_const.mul s2)).sub (contDiffAt_const.mul s3)).add (contDiffAt_const.mul s4)

/-- a world like ours in which all up-type masses are twice as large is still like ours -/
private theorem LikeOurs.up_doubled {A B : Matrix (Fin 3) (Fin 3) ℂ} {y : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ}
    (h : LikeOurs (tablePoint A B, y)) : LikeOurs (tablePoint (((2 : ℝ) : ℂ) • A) B, y) := by
  have two : ((2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 two_ne_zero
  have e : mixingTable (((2 : ℝ) : ℂ) • A) B = (((2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ)) • mixingTable A B := by
    rw [mixingTable, mixingTable, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  refine ⟨?_, h.down, ?_, h.leptons, h.different, h.forces⟩
  · change (((2 : ℝ) : ℂ) • A).det ≠ 0
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ two) h.up
  · change (mixingTable (((2 : ℝ) : ℂ) • A) B).det ≠ 0
    rw [e, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero two two)) h.mixing

/-- twice as large up-type masses raise the sixth number -/
private theorem sixth_quarks_doubled (b : Fin 3 → ℝ) {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (y : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ)
    (dA : A.det ≠ 0) (dB : B.det ≠ 0) : sixthNumber b (tablePoint (((2 : ℝ) : ℂ) • A) B, y) =
      sixthNumber b (tablePoint A B, y) + 3 * Real.log 2 := by
  have n0 : ‖(Aᴴ * B).det‖ ≠ 0 := by
    rw [det_mul, det_conjTranspose]
    exact norm_ne_zero_iff.2 (mul_ne_zero (star_ne_zero.2 dA) dB)
  have e : Real.log ‖((((2 : ℝ) : ℂ) • A)ᴴ * B).det‖ = Real.log ‖(Aᴴ * B).det‖ + 3 * Real.log 2 := by
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, det_smul, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos two_pos, Fintype.card_fin,
      Real.log_mul (pow_ne_zero 3 two_ne_zero) n0, Real.log_pow]
    push_cast
    ring
  change Real.log ‖((((2 : ℝ) : ℂ) • A)ᴴ * B).det‖ + _ - _ + _ = Real.log ‖(Aᴴ * B).det‖ + _ - _ + _ + _
  rw [e]
  ring

/-- twice as large masses of the electron and its relatives lower the sixth number -/
private theorem sixth_leptons_doubled (b : Fin 3 → ℝ) {x : AllNumbers} (ours : LikeOurs x)
    (differ : x.2.1 0 ≠ x.2.1 1) :
    sixthNumber b (x.1, (2 : ℝ) • x.2.1, x.2.2) = sixthNumber b x - 6 * Real.log 2 := by
  have g : 1 / x.2.1 0 ^ 2 - 1 / x.2.1 1 ^ 2 ≠ 0 := fun h0 => by
    rw [one_div, one_div] at h0
    exact differ ((pow_left_inj₀ (ours.leptons 0).le (ours.leptons 1).le two_ne_zero).1
      (inv_injective (sub_eq_zero.1 h0)))
  have e : 1 / (2 * x.2.1 0) ^ 2 - 1 / (2 * x.2.1 1) ^ 2 = (2 ^ 2)⁻¹ * (1 / x.2.1 0 ^ 2 - 1 / x.2.1 1 ^ 2) := by
    have p0 := (ours.leptons 0).ne'
    have p1 := (ours.leptons 1).ne'
    field_simp
  simp only [sixthNumber, Pi.smul_apply, smul_eq_mul, Real.log_abs]
  rw [e, Real.log_mul (by norm_num) g, Real.log_inv, Real.log_pow]
  push_cast
  ring

/-- twice as much strength of the first force changes the sixth number -/
private theorem sixth_strength_doubled (b : Fin 3 → ℝ) {x : AllNumbers} (ours : LikeOurs x) :
    sixthNumber b (x.1, x.2.1, ![2 * x.2.2.1 0, x.2.2.1 1, x.2.2.1 2], x.2.2.2) =
      sixthNumber b x - 51 / (5 * b 0) * Real.log 2 := by
  simp only [sixthNumber, cons_val_zero, cons_val_two, tail_cons, head_cons]
  rw [Real.log_mul two_ne_zero (ours.forces 0).ne']
  ring

/-- **To first order in the Standard Model there is a smooth equation that names the quarks, the electron and the muon,
and the strengths of two forces at once, stays right at every energy and does not follow the five numbers of
`fiveNumbers`, in worlds like ours in which the electron and the muon have different masses, if the neutrinos have no
mass or are their own antiparticles.** It says that the number of `sixthNumber` has the value that it has in the world
`x₀`, which is any such world. None of the three groups can be left out of it, and there are worlds with the same five
numbers and different values of the sixth. So a rule that names all three groups at once can be right at every energy.
Nothing here says which value the number should have, and nothing says that it is the only further one. -/
theorem a_sixth_number_names_all_groups {b : Fin 3 → ℝ} (b0 : b 0 ≠ 0) (b2 : b 2 ≠ 0) {x₀ : AllNumbers}
    (ours : LikeOurs x₀) (differ : x₀.2.1 0 ≠ x₀.2.1 1) {W : Set AllNumbers} {F : AllNumbers → Fin 1 → ℝ}
    (hW : W = {x | LikeOurs x ∧ x.2.1 0 ≠ x.2.1 1}) (hF : F = fun x _ => sixthNumber b x - sixthNumber b x₀) :
    (WorldEquations W F ∧ AlwaysRight b W F ∧ x₀ ∈ W ∧ F x₀ = 0) ∧
      (¬ LeavesOutQuarks W F ∧ ¬ LeavesOutStrengths W F ∧ ¬ LeavesOutLeptons W F) ∧
        ∃ x ∈ W, fiveNumbers b x = fiveNumbers b x₀ ∧ sixthNumber b x ≠ sixthNumber b x₀ := by
  subst hW hF
  have l2 := Real.log_pos one_lt_two
  have opn : IsOpen {x : AllNumbers | LikeOurs x ∧ x.2.1 0 ≠ x.2.1 1} :=
    likeOurs_open.inter (isOpen_ne_fun (by fun_prop) (by fun_prop))
  have self : sixthNumber b x₀ - sixthNumber b x₀ = 0 := sub_self _
  -- the three changed worlds
  have q : LikeOurs (tablePoint (((2 : ℝ) : ℂ) • of x₀.1.1) (of x₀.1.2), x₀.2) :=
    LikeOurs.up_doubled (A := of x₀.1.1) (B := of x₀.1.2) ours
  have q' : sixthNumber b (tablePoint (((2 : ℝ) : ℂ) • of x₀.1.1) (of x₀.1.2), x₀.2) =
      sixthNumber b x₀ + 3 * Real.log 2 := sixth_quarks_doubled b x₀.2 ours.up ours.down
  refine ⟨⟨⟨opn, fun x hx => (contDiffAt_pi.2 fun _ =>
    (sixthNumber_smooth b hx.1 hx.2).sub contDiffAt_const).contDiffWithinAt, fun x hx _ z => ?_, ?_⟩, ?_,
    ⟨ours, differ⟩, funext fun _ => self⟩, ⟨fun out => ?_, fun out => ?_, fun out => ?_⟩, ?_⟩
  · -- the first strength alone changes the number
    have p := (hx.1.forces 0).ne'
    obtain ⟨D, hD⟩ : ∃ D, D = fderiv ℝ (fun x (_ : Fin 1) => sixthNumber b x - sixthNumber b x₀) x := ⟨_, rfl⟩
    have line : HasDerivAt (fun t : ℝ => x + t • ((0, 0, Pi.single 0 1, 0) : AllNumbers)) (0, 0, Pi.single 0 1, 0) 0 :=
      by
      simpa only [one_smul, id] using
        ((hasDerivAt_id (0 : ℝ)).smul_const ((0, 0, Pi.single 0 1, 0) : AllNumbers)).const_add x
    have h1 : HasFDerivAt (fun x (_ : Fin 1) => sixthNumber b x - sixthNumber b x₀) D
        (x + (0 : ℝ) • ((0, 0, Pi.single 0 1, 0) : AllNumbers)) := by
      rw [zero_smul, add_zero, hD]
      exact ((contDiffAt_pi.2 fun _ => (sixthNumber_smooth b hx.1 hx.2).sub contDiffAt_const).differentiableAt
        (by norm_num)).hasFDerivAt
    have h2 : D (0, 0, Pi.single 0 1, 0) = fun _ => -(51 / (5 * b 0) * (1 / x.2.2.1 0)) := by
      refine (h1.comp_hasDerivAt (0 : ℝ) line).unique (hasDerivAt_pi.2 fun _ => ?_)
      have h3 : HasDerivAt (fun t : ℝ => x.2.2.1 0 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
      have h4 := (h3.log (by rw [add_zero]; exact p)).const_mul (51 / (5 * b 0))
      rw [add_zero] at h4
      have h5 := ((h4.const_sub (Real.log ‖((of x.1.1)ᴴ * of x.1.2).det‖ +
        3 * Real.log |1 / x.2.1 0 ^ 2 - 1 / x.2.1 1 ^ 2|)).add_const (48 / b 2 * Real.log (x.2.2.1 2))).sub_const
          (sixthNumber b x₀)
      refine h5.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp [sixthNumber]
    have c : -(51 / (5 * b 0) * (1 / x.2.2.1 0)) ≠ 0 :=
      neg_ne_zero.2 (mul_ne_zero (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) b0)) (one_div_ne_zero p))
    refine ⟨(z 0 / -(51 / (5 * b 0) * (1 / x.2.2.1 0))) • (0, 0, Pi.single 0 1, 0), ?_⟩
    rw [← hD, map_smul, h2]
    funext i
    rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ c]
  · intro A B U V V' y hU hV hV' _ _ h0
    have e : ‖((U * A * V)ᴴ * (U * B * V')).det‖ = ‖(Aᴴ * B).det‖ := by
      simp only [det_mul, det_conjTranspose, norm_mul, norm_star, unitary_size hU, unitary_size hV, unitary_size hV',
        one_mul, mul_one]
    refine Eq.trans ?_ h0
    funext _
    change Real.log ‖((U * A * V)ᴴ * (U * B * V')).det‖ + _ - _ + _ - _ = Real.log ‖(Aᴴ * B).det‖ + _ - _ + _ - _
    rw [e]
  · intro x t₁ t₂ h t₀ ht₀ h0 t ht
    funext i
    have h1 := congrFun h0 i
    refine Eq.trans ?_ h1
    exact congrArg (· - sixthNumber b x₀) (same_on_stretch (f := fun u => sixthNumber b (x u))
      (fun u hu => sixthNumber_rests b0 b2 (h u hu).2 (h u hu).1.1 (h u hu).1.2) ht ht₀)
  · have h1 := congrFun (out x₀ ⟨ours, differ⟩ _ ⟨q, differ⟩ rfl (funext fun _ => self)) 0
    simp only [q', Pi.zero_apply] at h1
    linarith
  · have h1 := congrFun (out x₀ ⟨ours, differ⟩ (x₀.1, x₀.2.1, ![2 * x₀.2.2.1 0, x₀.2.2.1 1, x₀.2.2.1 2], x₀.2.2.2)
      ⟨⟨ours.up, ours.down, ours.mixing, ours.leptons, ours.different, fun i => by
        fin_cases i
        · exact mul_pos two_pos (ours.forces 0)
        · exact ours.forces 1
        · exact ours.forces 2⟩, differ⟩ rfl rfl rfl (funext fun _ => self)) 0
    simp only [sixth_strength_doubled b ours, Pi.zero_apply] at h1
    have c : 51 / (5 * b 0) * Real.log 2 ≠ 0 :=
      mul_ne_zero (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) b0)) l2.ne'
    exact c (by linarith)
  · have h1 := congrFun (out x₀ ⟨ours, differ⟩ (x₀.1, (2 : ℝ) • x₀.2.1, x₀.2.2)
      ⟨⟨ours.up, ours.down, ours.mixing, fun i => mul_pos two_pos (ours.leptons i),
        fun h => ours.different (mul_left_cancel₀ two_ne_zero h), ours.forces⟩,
        fun h => differ (mul_left_cancel₀ two_ne_zero h)⟩ rfl rfl (funext fun _ => self)) 0
    simp only [sixth_leptons_doubled b ours differ, Pi.zero_apply] at h1
    linarith
  · refine ⟨_, ⟨q, differ⟩, ?_, fun h => ?_⟩
    · have r : ∀ m, powerRatio m ((((2 : ℝ) : ℂ) • of x₀.1.1)ᴴ * of x₀.1.2) =
          powerRatio m ((of x₀.1.1)ᴴ * of x₀.1.2) := fun m => by
        rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, ratio_scaled m two_ne_zero]
      change ![powerRatio 2 ((((2 : ℝ) : ℂ) • of x₀.1.1)ᴴ * of x₀.1.2),
        powerRatio 3 ((((2 : ℝ) : ℂ) • of x₀.1.1)ᴴ * of x₀.1.2), _, _, _] = _
      rw [r, r]
      rfl
    · rw [q'] at h
      linarith

end EquationsBetweenAllNumbers

/-! ### Rules that only multiply

Many rules that have been tried for the masses only multiply: they say that a product of powers of masses, mixings and
strengths has a certain value. "The bottom quark and the tau are equally heavy" is of this kind, since it says that the
quotient of two masses is one. Can such a rule be right at every energy? To first order in the Standard Model and in
worlds like ours it cannot (`no_product_is_right_at_every_energy`). The factors are powers of the masses of the quarks,
of the sizes of the nine entries of their mixing, of the masses of the electron, the muon and the tau, of the strengths
of the three forces and of the Higgs field's own number. If such a product has a given value at every energy as soon as
it has it at one, all its exponents are zero. So a number that stays the same in all worlds near ours when the energy
changes is never a product of powers of these factors alone: the five numbers of `fiveNumbers` and the number of
`sixthNumber` contain sums or differences.

Beside the demands of `LikeOurs` two more are needed, and each of them is there because of an exception
(`two_products_can_be_right`). If two of the electron, the muon and the tau are equally heavy, they stay so. And if the
strength of the weak force is `√(42 / 19)` times that of the strong one, about 1.49 times, it stays so, because then the
two change in step. In our world neither is the case.

Three things are not covered. A product that happens to keep its value along the history of one single world is not
excluded: right at every energy means right for all worlds of an open set that obey the rule at one energy. A rule that
is meant for one energy only, for example that the bottom quark and the tau are equally heavy at one very high energy,
is not touched. And the number that says how strongly the mixing of the quarks tells matter from antimatter is not among
the factors. Several products that keep their values only together are treated in the last section of this module. As
before the neutrinos have no mass or are their own antiparticles, and their masses do not occur.

The proof follows the history of a world with both tables in diagonal form. The turnings that bring them there, the
masses, the strengths and the Higgs field's own number obey equations of their own (`lift_runs`), and every world with
different masses has such a history (`lift_history`). So the rate at which the logarithm of the product changes can be
written down (`value_moves`), and it is zero in every world that obeys the rule (`rate_vanishes`). Now the masses and
strengths can be changed along the rule. As functions of one mass the parts of the rate have their poles at different
places, and this leaves no exponent for the Higgs field's own number (`no_higgs`), then none for the masses and the
strengths (`no_masses`). If only the mixing has exponents, the vanishing of the rate says that the exponents, divided by
the squares of the sizes, differ from row to row by the same amount in every column. The change of this statement along
the history leaves no exponent for the mixing either (`no_mixing`).
-/

section RulesThatOnlyMultiply

open Matrix Filter Topology

/-- a sum of exponentials that vanishes near zero: the coefficients of each speed add up to zero -/
private theorem speeds_separate {ι : Type*} [Fintype ι] {A x : ι → ℝ}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), ∑ k, A k * Real.exp (x k * t) = 0) (r : ℝ) : ∑ k, (if x k = r then A k else 0) = 0 := by
  have moment : ∀ n : ℕ, ∀ᶠ t in 𝓝 (0 : ℝ), ∑ k, A k * x k ^ n * Real.exp (x k * t) = 0 := by
    intro n
    induction n with
    | zero => simpa only [pow_zero, mul_one] using h
    | succ n hn =>
      filter_upwards [eventually_eventually_nhds.2 hn] with t ht
      have h1 : HasDerivAt (fun t => ∑ k, A k * x k ^ n * Real.exp (x k * t))
          (∑ k, A k * x k ^ n * (Real.exp (x k * t) * (x k * 1))) t :=
        HasDerivAt.fun_sum fun k _ => (((hasDerivAt_id t).const_mul (x k)).exp).const_mul _
      have h2 : HasDerivAt (fun t => ∑ k, A k * x k ^ n * Real.exp (x k * t)) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ht
      rw [← h1.unique h2]
      exact Finset.sum_congr rfl fun k _ => by ring
  have all : ∀ P : Polynomial ℝ, ∑ k, A k * P.eval (x k) = 0 := by
    intro P
    have h1 : ∀ n : ℕ, ∑ k, A k * x k ^ n = 0 := fun n => by
      simpa only [mul_zero, Real.exp_zero, mul_one] using (moment n).self_of_nhds
    simp only [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun n _ => ?_
    calc ∑ k, A k * (P.coeff n * x k ^ n) = P.coeff n * ∑ k, A k * x k ^ n := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [h1, mul_zero]
  classical
  set P : Polynomial ℝ := ∏ z ∈ (Finset.univ.image x).erase r, (Polynomial.X - Polynomial.C z) with hP
  have h1 : P.eval r ≠ 0 := by
    rw [hP, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun z hz => ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.2 (Finset.ne_of_mem_erase hz).symm
  have h2 : ∀ k, A k * P.eval (x k) = P.eval r * (if x k = r then A k else 0) := by
    intro k
    by_cases hk : x k = r
    · rw [ite_eq_left hk, hk, mul_comm]
    · rw [ite_eq_right hk, mul_zero, hP, Polynomial.eval_prod, Finset.prod_eq_zero
        (Finset.mem_erase.2 ⟨hk, Finset.mem_image_of_mem x (Finset.mem_univ k)⟩), mul_zero]
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
  have h3 := all P
  rw [Finset.sum_congr rfl fun k _ => h2 k, ← Finset.mul_sum] at h3
  exact (mul_eq_zero.1 h3).resolve_left h1

/-- If a sum of exponentials vanishes for every move that keeps one weighted sum, each of its terms vanishes, except
when the weights tell just two places apart, with opposite weights. -/
private theorem terms_balance {ι : Type*} [Fintype ι] [DecidableEq ι] {δ η : ι → ℝ}
    (h : ∀ ξ : ι → ℝ, ∑ n, δ n * ξ n = 0 → ∀ᶠ t in 𝓝 (0 : ℝ), ∑ n, η n * Real.exp (ξ n * t) = 0) :
    (∀ n, δ n = 0 → η n = 0) ∧ ((∀ n, η n = 0) ∨
      ∃ m n, m ≠ n ∧ δ m ≠ 0 ∧ δ m + δ n = 0 ∧ (∀ k, k ≠ m → k ≠ n → δ k = 0) ∧ η m + η n = 0) := by
  have key : ∀ ξ : ι → ℝ, ∑ n, δ n * ξ n = 0 → ∀ r, ∑ n, (if ξ n = r then η n else 0) = 0 := fun ξ hξ r =>
    speeds_separate (h ξ hξ) r
  have one : ∀ n, δ n = 0 → η n = 0 := by
    intro n hn
    have h1 := key (Pi.single n 1) (by
      rw [Finset.sum_eq_single n (fun m _ hm => by rw [Pi.single_eq_of_ne hm, mul_zero])
        (fun h => absurd (Finset.mem_univ n) h), hn, zero_mul]) 1
    rwa [Finset.sum_eq_single n (fun m _ hm => by rw [Pi.single_eq_of_ne hm]; simp)
      (fun h => absurd (Finset.mem_univ n) h), Pi.single_eq_same, ite_eq_left rfl] at h1
  have two : ∀ m n, m ≠ n → ∀ α β : ℝ, δ m * α + δ n * β = 0 → ∀ r, r ≠ 0 →
      (if α = r then η m else 0) + (if β = r then η n else 0) = 0 := by
    intro m n hmn α β hab r hr
    have h1 := key (Pi.single m α + Pi.single n β) (by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single m (fun k _ hk => by rw [Pi.single_eq_of_ne hk, mul_zero])
          (fun h => absurd (Finset.mem_univ m) h),
        Finset.sum_eq_single n (fun k _ hk => by rw [Pi.single_eq_of_ne hk, mul_zero])
          (fun h => absurd (Finset.mem_univ n) h), Pi.single_eq_same, Pi.single_eq_same]
      exact hab) r
    rw [← Finset.sum_subset (Finset.subset_univ {m, n}) (fun k _ hk => by
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [Pi.add_apply, Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2, add_zero]
      exact ite_eq_right hr.symm), Finset.sum_pair hmn] at h1
    simpa only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hmn, Pi.single_eq_of_ne hmn.symm, add_zero,
      zero_add] using h1
  have apart : ∀ m n, m ≠ n → δ m ≠ 0 → δ n ≠ 0 → δ m + δ n ≠ 0 → η m = 0 := by
    intro m n hmn hm hn hs
    have h1 := two m n hmn (δ n) (-δ m) (by ring) (δ n) hn
    rwa [ite_eq_left rfl, ite_eq_right fun h => hs (by linarith),
      add_zero] at h1
  refine ⟨one, or_iff_not_imp_left.2 fun hne => ?_⟩
  obtain ⟨n, hn⟩ := not_forall.1 hne
  have dn : δ n ≠ 0 := fun h => hn (one n h)
  have opp : ∀ m, m ≠ n → δ m ≠ 0 → δ m + δ n = 0 := fun m hm h1 => by
    by_contra h2
    exact hn (apart n m hm.symm dn h1 (by rwa [add_comm]))
  have some : ∃ m, m ≠ n ∧ δ m ≠ 0 := by
    by_contra h1
    push Not at h1
    have h2 : ∑ k, η k = 0 := by simpa using key 0 (by simp) 0
    rw [Finset.sum_eq_single n (fun m _ hm => one m (h1 m hm)) (fun h => absurd (Finset.mem_univ n) h)] at h2
    exact hn h2
  obtain ⟨m, hm, dm⟩ := some
  have sum : η m + η n = 0 := by
    have h1 := two m n hm 1 1 (by linarith [opp m hm dm]) 1 one_ne_zero
    rwa [ite_eq_left rfl, ite_eq_left rfl] at h1
  refine ⟨m, n, hm, dm, opp m hm dm, fun k hkm hkn => ?_, sum⟩
  by_contra dk
  have h1 := apart m k hkm.symm dm dk (fun h2 => dn (by linarith [opp m hm dm, opp k hkn dk]))
  exact hn (by linarith)

/-- a polynomial of second degree that vanishes near a point is zero -/
private theorem quadratic_zero {a b c x₀ : ℝ} (h : ∀ᶠ x in 𝓝 x₀, a * x ^ 2 + b * x + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨ε, hε, hx⟩ := Metric.eventually_nhds_iff.1 h
  have h0 := hx (y := x₀) (by rw [dist_self]; exact hε)
  have h1 := hx (y := x₀ + ε / 2) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
  have h2 := hx (y := x₀ - ε / 2) (by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]; linarith)
  have ha : a = 0 := by
    have h3 : a * (ε ^ 2 / 2) = 0 := by linear_combination h1 + h2 - 2 * h0
    exact (mul_eq_zero.1 h3).resolve_right (by positivity)
  subst ha
  have hb : b = 0 := by
    have h3 : b * ε = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.1 h3).resolve_right hε.ne'
  subst hb
  exact ⟨rfl, rfl, by linarith⟩

/-- how strongly two masses push each other apart -/
private noncomputable def swing (u : Fin 3 → ℝ) (i k : Fin 3) : ℝ := (u i ^ 2 + u k ^ 2) / (u i ^ 2 - u k ^ 2)

private theorem swing_self (u : Fin 3 → ℝ) (i : Fin 3) : swing u i i = 0 := by rw [swing, sub_self, div_zero]

private theorem swing_swap (u : Fin 3 → ℝ) (i k : Fin 3) : swing u k i = -swing u i k := by
  rw [swing, swing, ← neg_sub (u i ^ 2), div_neg, add_comm]

/-- two poles at different places do not cancel -/
private theorem two_poles {P P' α β κ x₀ : ℝ} (hP : P ≠ 0) (hP' : P' ≠ 0) (h1 : x₀ ≠ P) (h2 : x₀ ≠ P') (h3 : P ≠ P')
    (h : ∀ᶠ x in 𝓝 x₀, α * ((x + P) / (x - P)) + β * ((x + P') / (x - P')) + κ = 0) : α = 0 ∧ β = 0 ∧ κ = 0 := by
  have h4 : ∀ᶠ x in 𝓝 x₀, (α + β + κ) * x ^ 2 + ((α - β) * (P - P') - κ * (P + P')) * x +
      (κ - α - β) * (P * P') = 0 := by
    filter_upwards [h, isOpen_ne.mem_nhds h1, isOpen_ne.mem_nhds h2] with x hx h5 h6
    have h5' : x - P ≠ 0 := sub_ne_zero.2 h5
    have h6' : x - P' ≠ 0 := sub_ne_zero.2 h6
    field_simp at hx
    linear_combination hx
  obtain ⟨e1, e2, e3⟩ := quadratic_zero h4
  have e4 : κ - α - β = 0 := (mul_eq_zero.1 e3).resolve_right (mul_ne_zero hP hP')
  have e5 : κ = 0 := by linarith
  have e6 : (2 * α) * (P - P') = 0 := by
    rw [e5] at e1 e2
    linear_combination e2 + (P - P') * e1
  have e7 : α = 0 := by
    have := (mul_eq_zero.1 e6).resolve_right (sub_ne_zero.2 h3)
    linarith
  exact ⟨e7, by linarith, e5⟩

/-- masses that are positive and in rising order -/
private def Rising (u : Fin 3 → ℝ) : Prop := 0 < u 0 ∧ u 0 < u 1 ∧ u 1 < u 2

private theorem Rising.pos {u : Fin 3 → ℝ} (h : Rising u) (i : Fin 3) : 0 < u i := by
  obtain ⟨h0, h1, h2⟩ := h
  fin_cases i <;> [exact h0; exact h0.trans h1; exact (h0.trans h1).trans h2]

private theorem Rising.squares {u : Fin 3 → ℝ} (h : Rising u) {i k : Fin 3} (hik : i ≠ k) : u i ^ 2 ≠ u k ^ 2 := by
  intro h1
  have h2 : u i = u k := (pow_left_inj₀ (h.pos i).le (h.pos k).le two_ne_zero).1 h1
  obtain ⟨h0, h3, h4⟩ := h
  fin_cases i <;> fin_cases k <;>
    first | exact hik rfl | (simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at h2; linarith)

private theorem rising_open : IsOpen {u : Fin 3 → ℝ | Rising u} :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt (continuous_apply 0) (continuous_apply 1)).inter (isOpen_lt (continuous_apply 1) (continuous_apply 2)))

private theorem swing_scaled {u : Fin 3 → ℝ} {r : ℝ} (hr : r ≠ 0) (i k : Fin 3) :
    swing (fun i => u i * r) i k = swing u i k := by
  rw [swing, swing, mul_pow, mul_pow, ← add_mul, ← sub_mul, mul_div_mul_right _ _ (pow_ne_zero 2 hr)]

/-- three swings with any weights -/
private theorem swings_in_three (C : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) : ∑ i, ∑ k, swing v i k * C i k =
    swing v 0 1 * (C 0 1 - C 1 0) + swing v 0 2 * (C 0 2 - C 2 0) + swing v 1 2 * (C 1 2 - C 2 1) := by
  simp only [Fin.sum_univ_three, swing_self]
  rw [swing_swap v 0 1, swing_swap v 0 2, swing_swap v 1 2]
  ring

/-- one of the masses moves, its square is the variable -/
private theorem one_moves {u : Fin 3 → ℝ} (m : Fin 3) (hm : 0 < u m) {p : (Fin 3 → ℝ) → Prop} (h : ∀ᶠ v in 𝓝 u, p v) :
    ∀ᶠ x in 𝓝 (u m ^ 2), 0 < x ∧ p (Function.update u m √x) := by
  have h1 : Tendsto (fun x => Function.update u m √x) (𝓝 (u m ^ 2)) (𝓝 u) := by
    have h2 : ContinuousAt (fun x => Function.update u m √x) (u m ^ 2) :=
      (continuous_const.update m Real.continuous_sqrt).continuousAt
    have h3 := h2.tendsto
    rwa [Real.sqrt_sq hm.le, Function.update_eq_self] at h3
  exact (lt_mem_nhds (by positivity)).and (h1.eventually h)

/-- if swings with fixed weights add up to a fixed number for all masses near by, the weights cancel -/
private theorem swings_apart {C : Fin 3 → Fin 3 → ℝ} {c : ℝ} {u : Fin 3 → ℝ} (hu : Rising u)
    (h : ∀ᶠ v in 𝓝 u, c + ∑ i, ∑ k, swing v i k * C i k = 0) : c = 0 ∧ ∀ i k, C i k = C k i := by
  simp only [swings_in_three] at h
  have n01 := hu.squares (i := 0) (k := 1) (by decide)
  have n02 := hu.squares (i := 0) (k := 2) (by decide)
  have n12 := hu.squares (i := 1) (k := 2) (by decide)
  have p : ∀ i, u i ^ 2 ≠ 0 := fun i => pow_ne_zero 2 (hu.pos i).ne'
  obtain ⟨e1, e2, -⟩ := two_poles (α := C 0 1 - C 1 0) (β := C 0 2 - C 2 0)
    (κ := c + swing u 1 2 * (C 1 2 - C 2 1)) (p 1) (p 2) n01 n02 n12 (by
      filter_upwards [one_moves 0 (hu.pos 0) h] with x hx
      obtain ⟨hx0, hx⟩ := hx
      have s1 : swing (Function.update u 0 √x) 0 1 = (x + u 1 ^ 2) / (x - u 1 ^ 2) := by
        rw [swing, Function.update_self, Function.update_of_ne (by decide), Real.sq_sqrt hx0.le]
      have s2 : swing (Function.update u 0 √x) 0 2 = (x + u 2 ^ 2) / (x - u 2 ^ 2) := by
        rw [swing, Function.update_self, Function.update_of_ne (by decide), Real.sq_sqrt hx0.le]
      have s3 : swing (Function.update u 0 √x) 1 2 = swing u 1 2 := by
        rw [swing, Function.update_of_ne (by decide), Function.update_of_ne (by decide), swing]
      rw [s1, s2, s3] at hx
      linear_combination hx)
  obtain ⟨e3, -, e4⟩ := two_poles (α := C 1 2 - C 2 1) (β := 0) (κ := c) (p 2) (p 0) n12 n01.symm n02.symm (by
      filter_upwards [one_moves 1 (hu.pos 1) h] with x hx
      obtain ⟨hx0, hx⟩ := hx
      have s1 : swing (Function.update u 1 √x) 1 2 = (x + u 2 ^ 2) / (x - u 2 ^ 2) := by
        rw [swing, Function.update_self, Function.update_of_ne (by decide), Real.sq_sqrt hx0.le]
      rw [s1, e1, e2] at hx
      linear_combination hx)
  refine ⟨e4, fun i k => ?_⟩
  fin_cases i <;> fin_cases k <;> first
    | rfl
    | exact sub_eq_zero.1 e1
    | exact (sub_eq_zero.1 e1).symm
    | exact sub_eq_zero.1 e2
    | exact (sub_eq_zero.1 e2).symm
    | exact sub_eq_zero.1 e3
    | exact (sub_eq_zero.1 e3).symm

/-- a weighted sum of squares that vanishes for all masses near by has no weights -/
private theorem squares_apart {X u : Fin 3 → ℝ} (h : ∀ᶠ v in 𝓝 u, ∑ k, v k ^ 2 * X k = 0) (m : Fin 3) : X m = 0 := by
  have h1 : Tendsto (fun x => Function.update u m x) (𝓝 (u m)) (𝓝 u) := by
    have h2 : ContinuousAt (fun x => Function.update u m x) (u m) :=
      (continuous_const.update m continuous_id).continuousAt
    have h3 := h2.tendsto
    rwa [Function.update_eq_self] at h3
  have h4 : ∀ᶠ x in 𝓝 (u m), X m * x ^ 2 + 0 * x + ∑ k ∈ Finset.univ.erase m, u k ^ 2 * X k = 0 := by
    filter_upwards [h1.eventually h] with x hx
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), Function.update_self] at hx
    rw [Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]] at hx
    linear_combination hx
  exact (quadratic_zero h4).1

/-- the pull on one mass of one kind, from the masses of the other kind -/
private noncomputable def tug (α : Fin 3 → ℝ) (C : Fin 3 → Fin 3 → Fin 3 → ℝ) (d : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  α k + ∑ j, ∑ l, swing d j l * C k j l

private theorem tug_scaled {α : Fin 3 → ℝ} {C : Fin 3 → Fin 3 → Fin 3 → ℝ} {d : Fin 3 → ℝ} {r : ℝ} (hr : r ≠ 0)
    (k : Fin 3) : tug α C (fun i => d i * r) k = tug α C d k := by
  simp only [tug, swing_scaled hr]

/-- the part of the change that belongs to the quarks -/
private noncomputable def quarkRate (α β : Fin 3 → ℝ) (C D : Fin 3 → Fin 3 → Fin 3 → ℝ) (u d : Fin 3 → ℝ) : ℝ :=
  ∑ k, u k ^ 2 * tug α C d k + ∑ l, d l ^ 2 * tug β D u l

private theorem quarkRate_scaled {α β : Fin 3 → ℝ} {C D : Fin 3 → Fin 3 → Fin 3 → ℝ} {u d : Fin 3 → ℝ} {r s : ℝ}
    (hr : r ≠ 0) (hs : s ≠ 0) : quarkRate α β C D (fun i => u i * r) (fun i => d i * s) =
      r ^ 2 * ∑ k, u k ^ 2 * tug α C d k + s ^ 2 * ∑ l, d l ^ 2 * tug β D u l := by
  simp only [quarkRate, tug_scaled hr, tug_scaled hs, Finset.mul_sum]
  exact congrArg₂ _ (Finset.sum_congr rfl fun k _ => by ring) (Finset.sum_congr rfl fun k _ => by ring)

/-- both parts vanish if the common size of one kind can be changed -/
private theorem parts_vanish {X Y : ℝ} (h : ∀ᶠ r in 𝓝 (1 : ℝ), r ^ 2 * X + Y = 0) : X = 0 ∧ Y = 0 := by
  have h1 := quadratic_zero (a := X) (b := 0) (c := Y) (x₀ := 1) (by
    filter_upwards [h] with r hr
    linear_combination hr)
  exact ⟨h1.1, h1.2.2⟩

private theorem near_scaled {u : Fin 3 → ℝ} : Tendsto (fun r : ℝ => fun i => u i * r) (𝓝 1) (𝓝 u) := by
  have h : ContinuousAt (fun r : ℝ => fun i => u i * r) 1 := by fun_prop
  simpa only [ContinuousAt, mul_one] using h

/-- all masses can be moved freely: nothing is left -/
private theorem both_free {α β : Fin 3 → ℝ} {C D : Fin 3 → Fin 3 → Fin 3 → ℝ} {u d : Fin 3 → ℝ} (hu : Rising u)
    (hd : Rising d) (h : ∀ᶠ z in 𝓝 (u, d), quarkRate α β C D z.1 z.2 = 0) :
    (∀ k, α k = 0) ∧ (∀ l, β l = 0) ∧ (∀ k j l, C k j l = C k l j) ∧ ∀ l i k, D l i k = D l k i := by
  have h1 : ∀ᶠ z in 𝓝 (u, d), ∑ k, z.1 k ^ 2 * tug α C z.2 k = 0 ∧ ∑ l, z.2 l ^ 2 * tug β D z.1 l = 0 := by
    filter_upwards [eventually_eventually_nhds.2 h] with z hz
    refine parts_vanish ?_
    have h2 : Tendsto (fun r : ℝ => ((fun i => z.1 i * r, z.2) : (Fin 3 → ℝ) × (Fin 3 → ℝ))) (𝓝 1) (𝓝 z) := by
      have := near_scaled (u := z.1).prodMk_nhds (tendsto_const_nhds (x := z.2))
      exact this
    filter_upwards [h2.eventually hz, isOpen_ne.mem_nhds one_ne_zero] with r hr hr0
    have h3 := quarkRate_scaled (α := α) (β := β) (C := C) (D := D) (u := z.1) (d := z.2) hr0 one_ne_zero
    simp only [mul_one, one_pow, one_mul] at h3
    rw [← h3]
    exact hr
  have a1 : ∀ᶠ v in 𝓝 d, ∀ k, tug α C v k = 0 := by
    have h2 : ∀ᶠ z in 𝓝 (d, u), ∑ k, z.2 k ^ 2 * tug α C z.1 k = 0 :=
      ((continuous_swap.tendsto (d, u)).eventually h1).mono fun z hz => hz.1
    filter_upwards [h2.curry_nhds] with v hv k using squares_apart hv k
  have a2 : ∀ᶠ v in 𝓝 u, ∀ l, tug β D v l = 0 := by
    have h2 : ∀ᶠ z in 𝓝 (u, d), ∑ l, z.2 l ^ 2 * tug β D z.1 l = 0 := h1.mono fun z hz => hz.2
    filter_upwards [h2.curry_nhds] with v hv k using squares_apart hv k
  have b1 := fun k => swings_apart hd (a1.mono fun v hv => hv k)
  have b2 := fun l => swings_apart hu (a2.mono fun v hv => hv l)
  exact ⟨fun k => (b1 k).1, fun l => (b2 l).1, fun k => (b1 k).2, fun l => (b2 l).2⟩

/-- the weighted sum of the logarithms -/
private noncomputable def logSum (a u : Fin 3 → ℝ) : ℝ := ∑ i, a i * Real.log (u i)

private theorem logSum_moved {a u ξ : Fin 3 → ℝ} (hu : ∀ i, 0 < u i) :
    logSum a (fun i => u i * Real.exp (ξ i)) = logSum a u + ∑ i, a i * ξ i := by
  simp only [logSum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.log_mul (hu i).ne' (Real.exp_ne_zero _), Real.log_exp]; ring

private theorem logSum_continuous {a u : Fin 3 → ℝ} (hu : ∀ i, 0 < u i) : ContinuousAt (logSum a) u := by
  unfold logSum
  exact tendsto_finsetSum _ fun i _ =>
    (((continuous_apply i).continuousAt (x := u)).log (hu i).ne').const_mul (a i)

/-- one mass is moved so that the weighted sum of the logarithms takes a given value -/
private theorem one_pays {a u : Fin 3 → ℝ} (hu : ∀ i, 0 < u i) {m : Fin 3} (hm : a m ≠ 0) (x : ℝ) :
    logSum a (Function.update u m (u m * Real.exp (x / a m))) = logSum a u + x := by
  simp only [logSum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), ← Finset.add_sum_erase _ (fun i => a i * Real.log (u i))
    (Finset.mem_univ m), Function.update_self, Finset.sum_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)], Real.log_mul (hu m).ne' (Real.exp_ne_zero _),
    Real.log_exp]
  field_simp
  ring

private theorem pays_near {X : Type*} [TopologicalSpace X] {x₀ : X} {f : X → ℝ} (hf : ContinuousAt f x₀) (h0 : f x₀ = 0)
    (u : Fin 3 → ℝ) (m : Fin 3) (r : ℝ) :
    Tendsto (fun x => Function.update u m (u m * Real.exp (f x / r))) (𝓝 x₀) (𝓝 u) := by
  have h : ContinuousAt (fun x => Function.update u m (u m * Real.exp (f x / r))) x₀ :=
    continuousAt_const.update m (continuousAt_const.mul (Real.continuous_exp.continuousAt.comp (hf.div_const r)))
  have h1 := h.tendsto
  rwa [h0, zero_div, Real.exp_zero, mul_one, Function.update_eq_self] at h1

/-- the masses of one kind can be moved freely: no fixed pull is left on the masses of the other kind -/
private theorem one_side {a b α β : Fin 3 → ℝ} {C D : Fin 3 → Fin 3 → Fin 3 → ℝ} {u d : Fin 3 → ℝ} (hu : Rising u)
    (hd : Rising d) (sa : ∑ i, a i = 0) (sα : ∑ i, α i = 0) (hC : ∀ j l, j ≠ l → ∑ k, C k j l = 0)
    (h : ∀ᶠ z in 𝓝 (u, d), logSum a z.1 + logSum b z.2 = logSum a u + logSum b d → quarkRate α β C D z.1 z.2 = 0)
    (free : (∃ m, a m ≠ 0) ∨ b = 0) (k : Fin 3) : α k = 0 := by
  have pos : ∀ᶠ z in 𝓝 (u, d), Rising z.1 ∧ Rising z.2 :=
    ((continuous_fst.tendsto (u, d)).eventually (rising_open.mem_nhds hu)).and
      ((continuous_snd.tendsto (u, d)).eventually (rising_open.mem_nhds hd))
  have sums : ∀ v, Rising v → ∀ r : ℝ, 0 < r → logSum a (fun i => v i * r) = logSum a v := fun v hv r hr => by
    have h1 := logSum_moved (a := a) (ξ := fun _ => Real.log r) hv.pos
    rw [← Finset.sum_mul, sa, zero_mul, add_zero, Real.exp_log hr] at h1
    exact h1
  have h1 : ∀ᶠ z in 𝓝 (u, d), logSum a z.1 + logSum b z.2 = logSum a u + logSum b d →
      ∑ k, z.1 k ^ 2 * tug α C z.2 k = 0 := by
    filter_upwards [eventually_eventually_nhds.2 h, pos] with z hz hp on
    refine (parts_vanish (Y := ∑ l, z.2 l ^ 2 * tug β D z.1 l) ?_).1
    have h2 : Tendsto (fun r : ℝ => ((fun i => z.1 i * r, z.2) : (Fin 3 → ℝ) × (Fin 3 → ℝ))) (𝓝 1) (𝓝 z) :=
      (near_scaled (u := z.1)).prodMk_nhds (tendsto_const_nhds (x := z.2))
    filter_upwards [h2.eventually hz, lt_mem_nhds one_pos] with r hr hr0
    have h3 := quarkRate_scaled (α := α) (β := β) (C := C) (D := D) (u := z.1) (d := z.2) hr0.ne' one_ne_zero
    simp only [mul_one, one_pow, one_mul] at h3
    rw [← h3]
    exact hr (by rw [sums z.1 hp.1 r hr0]; exact on)
  have h2 : ∀ᶠ z in 𝓝 (u, d), logSum a z.1 + logSum b z.2 = logSum a u + logSum b d → ∀ k, tug α C z.2 k = 0 := by
    filter_upwards [eventually_eventually_nhds.2 h1, pos] with z hz hp on
    have h3 := terms_balance (δ := a) (η := fun k => z.1 k ^ 2 * tug α C z.2 k) (fun ξ hξ => by
      have h4 : Tendsto (fun t : ℝ => ((fun i => z.1 i * Real.exp (ξ i * t / 2), z.2) : (Fin 3 → ℝ) × (Fin 3 → ℝ)))
          (𝓝 0) (𝓝 z) := by
        have h5 : ContinuousAt (fun t : ℝ =>
          ((fun i => z.1 i * Real.exp (ξ i * t / 2), z.2) : (Fin 3 → ℝ) × (Fin 3 → ℝ))) 0 := by fun_prop
        simpa only [ContinuousAt, mul_zero, zero_div, Real.exp_zero, mul_one] using h5
      filter_upwards [h4.eventually hz] with t ht
      have h6 := ht (by
        rw [logSum_moved hp.1.pos, ← on]
        have : ∑ i, a i * (ξ i * t / 2) = (∑ i, a i * ξ i) * (t / 2) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this, hξ, zero_mul, add_zero])
      rw [← h6]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : Real.exp (ξ i * t) = Real.exp (ξ i * t / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [this]
      ring)
    have sq : ∀ i, z.1 i ^ 2 ≠ 0 := fun i => pow_ne_zero 2 (hp.1.pos i).ne'
    have total : ∑ k, tug α C z.2 k = 0 := by
      simp only [tug, Finset.sum_add_distrib, sα, zero_add]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [← Finset.mul_sum]
      by_cases hjl : j = l
      · rw [hjl, swing_self, zero_mul]
      · rw [hC j l hjl, mul_zero]
    rcases h3.2 with h4 | ⟨m, n, hmn, -, -, hz0, hs⟩
    · exact fun k => (mul_eq_zero.1 (h4 k)).resolve_left (sq k)
    · have rest : ∀ k, k ≠ m → k ≠ n → tug α C z.2 k = 0 := fun k hkm hkn =>
        (mul_eq_zero.1 (h3.1 k (hz0 k hkm hkn))).resolve_left (sq k)
      rw [← Finset.sum_subset (Finset.subset_univ {m, n}) (fun k _ hk => by
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact rest k hk.1 hk.2), Finset.sum_pair hmn] at total
      have h5 : (z.1 m ^ 2 - z.1 n ^ 2) * tug α C z.2 m = 0 := by linear_combination hs - z.1 n ^ 2 * total
      have h6 := (mul_eq_zero.1 h5).resolve_left (sub_ne_zero.2 (hp.1.squares hmn))
      intro k
      by_cases hkm : k = m
      · rw [hkm, h6]
      · by_cases hkn : k = n
        · rw [hkn]; linarith
        · exact rest k hkm hkn
  have h3 : ∀ᶠ v in 𝓝 d, ∀ k, tug α C v k = 0 := by
    rcases free with ⟨m, hm⟩ | hb
    · have h4 := (logSum_continuous (a := b) hd.pos)
      have h5 : Tendsto (fun v => (Function.update u m (u m * Real.exp ((logSum b d - logSum b v) / a m)), v)) (𝓝 d)
          (𝓝 (u, d)) := (pays_near (continuousAt_const.sub h4) (sub_self _) u m (a m)).prodMk_nhds tendsto_id
      filter_upwards [h5.eventually h2] with v hv
      exact hv (by rw [one_pays hu.pos hm]; ring)
    · have h5 : Tendsto (fun v => (u, v)) (𝓝 d) (𝓝 (u, d)) := tendsto_const_nhds.prodMk_nhds tendsto_id
      filter_upwards [h5.eventually h2] with v hv
      exact hv (by rw [hb]; simp only [logSum, Pi.zero_apply, zero_mul])
  exact (swings_apart hd (h3.mono fun v hv => hv k)).1

/-- the part of the change that belongs to the leptons and to the strengths -/
private noncomputable def restRate (γ ε y g : Fin 3 → ℝ) : ℝ := ∑ k, y k ^ 2 * γ k + ∑ l, g l ^ 2 * ε l

/-- the exponents of a product and the numbers that they give in its change -/
private structure Weights (a b c e α β γ ε : Fin 3 → ℝ) (S : Fin 3 → Fin 3 → ℝ) : Prop where
  up : ∀ k, α k = 3 / 2 * (a k - ∑ j, S k j * b j) + 3 * (∑ i, a i + ∑ i, b i + ∑ i, c i)
  down : ∀ l, β l = 3 / 2 * (b l - ∑ i, S i l * a i) + 3 * (∑ i, a i + ∑ i, b i + ∑ i, c i)
  leptons : ∀ k, γ k = 3 / 2 * c k + (∑ i, a i + ∑ i, b i + ∑ i, c i)
  light : ε 0 = 41 / 10 * e 0 - (17 / 20 * ∑ i, a i + 1 / 4 * ∑ i, b i + 9 / 4 * ∑ i, c i)
  weak : ε 1 = -(19 / 6) * e 1 - 9 / 4 * (∑ i, a i + ∑ i, b i + ∑ i, c i)
  strong : ε 2 = -7 * e 2 - 8 * (∑ i, a i + ∑ i, b i)

/-- The common sizes, the leptons and the strengths: what is left of the change of each lepton and of each strength
vanishes. -/
private theorem rest_vanishes {a b c e α β γ ε u d y g : Fin 3 → ℝ} {S : Fin 3 → Fin 3 → ℝ}
    {C D : Fin 3 → Fin 3 → Fin 3 → ℝ} (W : Weights a b c e α β γ ε S) (hu : Rising u) (hd : Rising d)
    (hy : ∀ i, 0 < y i) (hg : ∀ i, 0 < g i) (different : Function.Injective y)
    (apart : 19 / 6 * g 1 ^ 2 ≠ 7 * g 2 ^ 2)
    (h : ∀ᶠ z : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) in 𝓝 (u, d, y, g),
      logSum a z.1 + logSum b z.2.1 + logSum c z.2.2.1 + logSum e z.2.2.2 =
        logSum a u + logSum b d + logSum c y + logSum e g →
      quarkRate α β C D z.1 z.2.1 + restRate γ ε z.2.2.1 z.2.2.2 = 0) : (∀ k, γ k = 0) ∧ ∀ l, ε l = 0 := by
  set A := ∑ i, a i with hA
  set B := ∑ i, b i with hB
  have ye : ∀ k, y k ^ 2 ≠ 0 := fun k => pow_ne_zero 2 (hy k).ne'
  have ge : ∀ k, g k ^ 2 ≠ 0 := fun k => pow_ne_zero 2 (hg k).ne'
  have key := terms_balance (ι := Fin 2 ⊕ (Fin 3 ⊕ Fin 3)) (δ := Sum.elim ![A, B] (Sum.elim c e))
    (η := Sum.elim ![∑ k, u k ^ 2 * tug α C d k, ∑ l, d l ^ 2 * tug β D u l]
      (Sum.elim (fun k => y k ^ 2 * γ k) fun l => g l ^ 2 * ε l)) (fun ξ hξ => by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hξ ⊢
    have h4 : Tendsto (fun t : ℝ => ((fun i => u i * Real.exp (ξ (.inl 0) * t / 2),
        fun i => d i * Real.exp (ξ (.inl 1) * t / 2), fun i => y i * Real.exp (ξ (.inr (.inl i)) * t / 2),
        fun i => g i * Real.exp (ξ (.inr (.inr i)) * t / 2)) :
          (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ))) (𝓝 0) (𝓝 (u, d, y, g)) := by
      have h5 : ContinuousAt (fun t : ℝ => ((fun i => u i * Real.exp (ξ (.inl 0) * t / 2),
        fun i => d i * Real.exp (ξ (.inl 1) * t / 2), fun i => y i * Real.exp (ξ (.inr (.inl i)) * t / 2),
        fun i => g i * Real.exp (ξ (.inr (.inr i)) * t / 2)) :
          (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ))) 0 := by fun_prop
      simpa only [ContinuousAt, mul_zero, zero_div, Real.exp_zero, mul_one] using h5
    filter_upwards [h4.eventually h] with t ht
    have sq : ∀ x : ℝ, Real.exp (x * t / 2) ^ 2 = Real.exp (x * t) := fun x => by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h6 := ht (by
      rw [logSum_moved hu.pos, logSum_moved hd.pos, logSum_moved hy, logSum_moved hg, ← Finset.sum_mul,
        ← Finset.sum_mul, ← hA, ← hB]
      have e1 : ∀ v ζ : Fin 3 → ℝ, ∑ i, v i * (ζ i * t / 2) = (∑ i, v i * ζ i) * (t / 2) := fun v ζ => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [e1 c fun i => ξ (.inr (.inl i)), e1 e fun i => ξ (.inr (.inr i))]
      linear_combination (t / 2) * hξ)
    rw [quarkRate_scaled (Real.exp_ne_zero _) (Real.exp_ne_zero _), restRate] at h6
    simp only [mul_pow, sq] at h6
    rw [← h6]
    have e2 : ∀ v w ζ : Fin 3 → ℝ, ∑ k, v k ^ 2 * Real.exp (ζ k * t) * w k = ∑ k, v k ^ 2 * w k * Real.exp (ζ k * t) :=
      fun v w ζ => Finset.sum_congr rfl fun i _ => by ring
    rw [e2 y γ fun k => ξ (.inr (.inl k)), e2 g ε fun k => ξ (.inr (.inr k))]
    ring)
  obtain ⟨one, two⟩ := key
  have lep : ∀ k, c k = 0 → γ k = 0 := fun k hk => (mul_eq_zero.1 (one (.inr (.inl k)) hk)).resolve_left (ye k)
  have str : ∀ k, e k = 0 → ε k = 0 := fun k hk => (mul_eq_zero.1 (one (.inr (.inr k)) hk)).resolve_left (ge k)
  have ql : ∀ q : Fin 2, (∀ q', q' ≠ q → ![A, B] q' = 0) → (∀ l, e l = 0) → ![A, B] q = 0 := by
    intro q hq he
    have h1 := str 2 (he 2)
    rw [W.strong, he 2] at h1
    fin_cases q
    · have h2 : B = 0 := hq 1 (by decide)
      change A = 0
      linarith
    · have h2 : A = 0 := hq 0 (by decide)
      change B = 0
      linarith
  have qs : ∀ q : Fin 2, (∀ q', q' ≠ q → ![A, B] q' = 0) → (∀ l, c l = 0) → ![A, B] q = 0 := by
    intro q hq hc
    have h1 := lep 0 (hc 0)
    rw [W.leptons, hc 0, Finset.sum_eq_zero fun i _ => hc i] at h1
    fin_cases q
    · have h2 : B = 0 := hq 1 (by decide)
      change A = 0
      linarith
    · have h2 : A = 0 := hq 0 (by decide)
      change B = 0
      linarith
  have ls : ∀ k : Fin 3, A = 0 → B = 0 → (∀ k', k' ≠ k → c k' = 0) → c k = 0 := by
    intro k h1 h2 hc
    obtain ⟨k', hk'⟩ : ∃ k' : Fin 3, k' ≠ k := exists_ne k
    have h3 := lep k' (hc k' hk')
    rw [W.leptons, hc k' hk', ← hA, ← hB, h1, h2, Finset.sum_eq_single k (fun i _ hi => hc i hi)
      (fun h => absurd (Finset.mem_univ k) h)] at h3
    linarith
  rcases two with all | ⟨m, n, hmn, dm, hs, hz, ht⟩
  · exact ⟨fun k => (mul_eq_zero.1 (all (.inr (.inl k)))).resolve_left (ye k),
      fun k => (mul_eq_zero.1 (all (.inr (.inr k)))).resolve_left (ge k)⟩
  exfalso
  rcases m with m | m | m <;> rcases n with n | n | n
  · have hq : m ≠ n := fun h => hmn (by rw [h])
    have h1 := str 0 (hz (.inr (.inr 0)) (by simp) (by simp))
    have h2 : e 0 = 0 := hz (.inr (.inr 0)) (by simp) (by simp)
    have h3 : ∀ k, c k = 0 := fun k => hz (.inr (.inl k)) (by simp) (by simp)
    rw [W.light, h2, Finset.sum_eq_zero fun i _ => h3 i] at h1
    fin_cases m <;> fin_cases n
    · exact hq rfl
    · have h4 : A + B = 0 := hs
      exact dm (by change A = 0; linarith)
    · have h4 : B + A = 0 := hs
      exact dm (by change B = 0; linarith)
    · exact hq rfl
  · exact dm (ql m (fun q hq => hz (.inl q) (by simpa using hq) (by simp))
      fun l => hz (.inr (.inr l)) (by simp) (by simp))
  · exact dm (qs m (fun q hq => hz (.inl q) (by simpa using hq) (by simp))
      fun l => hz (.inr (.inl l)) (by simp) (by simp))
  · have h1 := ql n (fun q hq => hz (.inl q) (by simp) (by simpa using hq))
      fun l => hz (.inr (.inr l)) (by simp) (by simp)
    exact dm (by simp only [Sum.elim_inl, h1, add_zero] at hs; exact hs)
  · have hq : m ≠ n := fun h => hmn (by rw [h])
    have h1 : A = 0 := hz (.inl 0) (by simp) (by simp)
    have h2 : B = 0 := hz (.inl 1) (by simp) (by simp)
    have h3 : c m + c n = 0 := hs
    have h4 : ∑ i, c i = 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ {m, n}) (fun k _ hk => by
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact hz (.inr (.inl k)) (by simpa using hk.1) (by simpa using hk.2)), Finset.sum_pair hq, h3]
    have h5 : y m ^ 2 * γ m + y n ^ 2 * γ n = 0 := ht
    rw [W.leptons, W.leptons, ← hA, ← hB, h1, h2, h4] at h5
    have h6 : (y m ^ 2 - y n ^ 2) * c m = 0 := by linear_combination (2 / 3) * h5 - y n ^ 2 * h3
    have h7 := (mul_eq_zero.1 h6).resolve_right dm
    exact hq (different ((pow_left_inj₀ (hy m).le (hy n).le two_ne_zero).1 (sub_eq_zero.1 h7)))
  · exact dm (ls m (hz (.inl 0) (by simp) (by simp)) (hz (.inl 1) (by simp) (by simp)) fun k hk =>
      hz (.inr (.inl k)) (by simpa using hk) (by simp))
  · have h1 := qs n (fun q hq => hz (.inl q) (by simp) (by simpa using hq))
      fun l => hz (.inr (.inl l)) (by simp) (by simp)
    exact dm (by simp only [Sum.elim_inl, h1, add_zero] at hs; exact hs)
  · have h1 := ls n (hz (.inl 0) (by simp) (by simp)) (hz (.inl 1) (by simp) (by simp)) fun k hk =>
      hz (.inr (.inl k)) (by simp) (by simpa using hk)
    exact dm (by simp only [Sum.elim_inl, Sum.elim_inr, h1, add_zero] at hs; exact hs)
  · have hq : m ≠ n := fun h => hmn (by rw [h])
    have h1 : A = 0 := hz (.inl 0) (by simp) (by simp)
    have h2 : B = 0 := hz (.inl 1) (by simp) (by simp)
    have h3 : ∀ k, c k = 0 := fun k => hz (.inr (.inl k)) (by simp) (by simp)
    have h4 : ∑ i, c i = 0 := Finset.sum_eq_zero fun i _ => h3 i
    have h5 : g m ^ 2 * ε m + g n ^ 2 * ε n = 0 := ht
    have h6 : e m + e n = 0 := hs
    have e0 : ε 0 = 41 / 10 * e 0 := by rw [W.light, ← hA, ← hB, h1, h2, h4]; ring
    have e1 : ε 1 = -(19 / 6) * e 1 := by rw [W.weak, ← hA, ← hB, h1, h2, h4]; ring
    have e2 : ε 2 = -7 * e 2 := by rw [W.strong, ← hA, ← hB, h1, h2]; ring
    have g0 := pow_pos (hg 0) 2
    have g1 := pow_pos (hg 1) 2
    have g2 := pow_pos (hg 2) 2
    have dm' : e m ≠ 0 := dm
    clear dm hz ht hs one hmn
    fin_cases m <;> fin_cases n <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at h5 h6 dm' hq
    · exact hq rfl
    · rw [e0, e1] at h5
      have h7 : e 0 * (41 / 10 * g 0 ^ 2 + 19 / 6 * g 1 ^ 2) = 0 := by linear_combination h5 + 19 / 6 * g 1 ^ 2 * h6
      exact (mul_ne_zero dm' (by positivity)) h7
    · rw [e0, e2] at h5
      have h7 : e 0 * (41 / 10 * g 0 ^ 2 + 7 * g 2 ^ 2) = 0 := by linear_combination h5 + 7 * g 2 ^ 2 * h6
      exact (mul_ne_zero dm' (by positivity)) h7
    · rw [e0, e1] at h5
      have h7 : e 1 * (41 / 10 * g 0 ^ 2 + 19 / 6 * g 1 ^ 2) = 0 := by linear_combination -h5 + 41 / 10 * g 0 ^ 2 * h6
      exact (mul_ne_zero dm' (by positivity)) h7
    · exact hq rfl
    · rw [e1, e2] at h5
      have h7 : e 1 * (19 / 6 * g 1 ^ 2 - 7 * g 2 ^ 2) = 0 := by linear_combination -h5 - 7 * g 2 ^ 2 * h6
      exact (mul_ne_zero dm' (sub_ne_zero.2 apart)) h7
    · rw [e0, e2] at h5
      have h7 : e 2 * (41 / 10 * g 0 ^ 2 + 7 * g 2 ^ 2) = 0 := by linear_combination -h5 + 41 / 10 * g 0 ^ 2 * h6
      exact (mul_ne_zero dm' (by positivity)) h7
    · rw [e1, e2] at h5
      have h7 : e 2 * (19 / 6 * g 1 ^ 2 - 7 * g 2 ^ 2) = 0 := by linear_combination h5 + 19 / 6 * g 1 ^ 2 * h6
      exact (mul_ne_zero dm' (sub_ne_zero.2 apart)) h7
    · exact hq rfl

/-- averages over a table whose rows and columns add up to one: if each list is the average of the other, both are
constant -/
private theorem averages_agree {a b : Fin 3 → ℝ} {S : Fin 3 → Fin 3 → ℝ} (pos : ∀ i j, 0 < S i j)
    (rows : ∀ i, ∑ j, S i j = 1) (cols : ∀ j, ∑ i, S i j = 1) (ha : ∀ i, a i = ∑ j, S i j * b j)
    (hb : ∀ j, b j = ∑ i, S i j * a i) (i j : Fin 3) : a i = b j := by
  have h1 : ∑ i, ∑ j, S i j * (a i - b j) ^ 2 = 0 := by
    have e1 : ∑ i, ∑ j, S i j * (a i - b j) ^ 2 =
        ∑ i, a i ^ 2 * ∑ j, S i j + ∑ j, b j ^ 2 * ∑ i, S i j - ∑ i, a i * ∑ j, S i j * b j -
          ∑ j, b j * ∑ i, S i j * a i := by
      simp only [Fin.sum_univ_three]
      ring
    rw [e1]
    simp only [rows, cols, ← ha, ← hb, mul_one, ← sq]
    ring
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (pos i j).le (sq_nonneg _)).1 h1 i (Finset.mem_univ i)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (pos i j).le (sq_nonneg _)).1 h2 j
    (Finset.mem_univ j)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h3).resolve_left (pos i j).ne'))

/-- **The calculation behind the no-go.** If the change of a product vanishes for all numbers near by for which the
product has the same value, all exponents of masses and strengths are zero. -/
private theorem exponents_vanish {a b c e α β γ ε u d y g : Fin 3 → ℝ} {S : Fin 3 → Fin 3 → ℝ}
    {C D : Fin 3 → Fin 3 → Fin 3 → ℝ} (W : Weights a b c e α β γ ε S) (pos : ∀ i j, 0 < S i j)
    (rows : ∀ i, ∑ j, S i j = 1) (cols : ∀ j, ∑ i, S i j = 1)
    (hC : ∀ j l, j ≠ l → ∑ k, C k j l = 0) (hD : ∀ i k, i ≠ k → ∑ l, D l i k = 0) (hu : Rising u) (hd : Rising d)
    (hy : ∀ i, 0 < y i) (hg : ∀ i, 0 < g i) (different : Function.Injective y)
    (apart : 19 / 6 * g 1 ^ 2 ≠ 7 * g 2 ^ 2)
    (h : ∀ᶠ z : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) in 𝓝 (u, d, y, g),
      logSum a z.1 + logSum b z.2.1 + logSum c z.2.2.1 + logSum e z.2.2.2 =
        logSum a u + logSum b d + logSum c y + logSum e g →
      quarkRate α β C D z.1 z.2.1 + restRate γ ε z.2.2.1 z.2.2.2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0 := by
  obtain ⟨gz, ez⟩ := rest_vanishes W hu hd hy hg different apart h
  have rest : ∀ y' g', restRate γ ε y' g' = 0 := fun y' g' => by
    simp only [restRate, gz, ez, mul_zero, Finset.sum_const_zero, add_zero]
  simp only [rest, add_zero] at h
  have sα : ∑ k, α k = 3 / 2 * (∑ i, a i - ∑ i, b i) + 9 * (∑ i, a i + ∑ i, b i + ∑ i, c i) := by
    have e1 : ∑ k, ∑ j, S k j * b j = ∑ j, b j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, cols, one_mul]
    simp only [W.up, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, e1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have sβ : ∑ k, β k = 3 / 2 * (∑ i, b i - ∑ i, a i) + 9 * (∑ i, a i + ∑ i, b i + ∑ i, c i) := by
    have e1 : ∑ l, ∑ i, S i l * a i = ∑ j, a j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, rows, one_mul]
    simp only [W.down, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, e1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have sγ : 3 / 2 * ∑ i, c i + 3 * (∑ i, a i + ∑ i, b i + ∑ i, c i) = 0 := by
    have h1 := Finset.sum_eq_zero fun k (_ : k ∈ Finset.univ) => gz k
    simp only [W.leptons, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1
    linarith
  have g0 := W.leptons 0
  rw [gz 0] at g0
  have e0 := W.light
  rw [ez 0] at e0
  -- if the electron or light can pay, all quark masses can be moved freely
  have paid : ∀ f : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ), Tendsto f (𝓝 (u, d)) (𝓝 (y, g)) →
      (∀ᶠ z in 𝓝 (u, d), logSum a z.1 + logSum b z.2 + logSum c (f z).1 + logSum e (f z).2 =
        logSum a u + logSum b d + logSum c y + logSum e g) → (∀ k, α k = 0) ∧ ∀ l, β l = 0 := by
    intro f hf hp
    have h1 : Tendsto (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => (z.1, z.2, (f z).1, (f z).2)) (𝓝 (u, d))
        (𝓝 (u, d, y, g)) := (continuous_fst.tendsto _).prodMk_nhds ((continuous_snd.tendsto _).prodMk_nhds
          (((continuous_fst.tendsto _).comp hf).prodMk_nhds ((continuous_snd.tendsto _).comp hf)))
    have h2 := both_free (α := α) (β := β) (C := C) (D := D) hu hd (by
      filter_upwards [h1.eventually h, hp] with z hz hz'
      exact hz hz')
    exact ⟨h2.1, h2.2.1⟩
  have owed : ContinuousAt (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      (logSum a u - logSum a z.1) + (logSum b d - logSum b z.2)) (u, d) := by
    have h1 : ContinuousAt (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => logSum a z.1) (u, d) :=
      ContinuousAt.comp (f := Prod.fst) (logSum_continuous (a := a) hu.pos) continuousAt_fst
    have h2 : ContinuousAt (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => logSum b z.2) (u, d) :=
      ContinuousAt.comp (f := Prod.snd) (logSum_continuous (a := b) hd.pos) continuousAt_snd
    exact (continuousAt_const.sub h1).add (continuousAt_const.sub h2)
  have done : (∀ k, α k = 0) ∧ (∀ l, β l = 0) → ∑ i, a i + ∑ i, b i + ∑ i, c i = 0 ∧ ∑ i, a i = ∑ i, b i := by
    rintro ⟨h1, h2⟩
    rw [Finset.sum_eq_zero fun i _ => h1 i] at sα
    rw [Finset.sum_eq_zero fun i _ => h2 i] at sβ
    constructor <;> linarith
  have c0 : c 0 = 0 := by
    by_contra hc
    have h1 := done (paid (fun z => (Function.update y 0 (y 0 * Real.exp (((logSum a u - logSum a z.1) +
      (logSum b d - logSum b z.2)) / c 0)), g)) ((pays_near owed (by simp only [sub_self, add_zero])
        y 0 (c 0)).prodMk_nhds tendsto_const_nhds) (Eventually.of_forall fun z => by
          simp only [one_pays hy hc]
          ring))
    rw [h1.1] at g0
    exact hc (by linarith)
  have total : ∑ i, a i + ∑ i, b i + ∑ i, c i = 0 := by
    rw [c0] at g0
    linarith
  have sc : ∑ i, c i = 0 := by linarith
  have light : e 0 = 0 := by
    by_contra he
    have h1 := done (paid (fun z => (y, Function.update g 0 (g 0 * Real.exp (((logSum a u - logSum a z.1) +
      (logSum b d - logSum b z.2)) / e 0)))) (tendsto_const_nhds.prodMk_nhds
        (pays_near owed (by simp only [sub_self, add_zero]) g 0 (e 0))) (Eventually.of_forall fun z => by
          simp only [one_pays hg he]
          ring))
    exact he (by linarith [h1.2])
  have sa : ∑ i, a i = 0 := by rw [light] at e0; linarith
  have sb : ∑ i, b i = 0 := by linarith
  have cz : c = 0 := by
    funext k
    have h1 := W.leptons k
    rw [gz k, total] at h1
    change c k = 0
    linarith
  have ez' : e = 0 := by
    have h1 := W.weak
    have h2 := W.strong
    rw [ez 1, total] at h1
    rw [ez 2, sa, sb] at h2
    funext k
    change e k = 0
    fin_cases k <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  subst cz ez'
  have on : ∀ᶠ z in 𝓝 (u, d), logSum a z.1 + logSum b z.2 = logSum a u + logSum b d →
      quarkRate α β C D z.1 z.2 = 0 := by
    have h1 : Tendsto (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => (z.1, z.2, y, g)) (𝓝 (u, d)) (𝓝 (u, d, y, g)) :=
      (continuous_fst.tendsto _).prodMk_nhds ((continuous_snd.tendsto _).prodMk_nhds tendsto_const_nhds)
    filter_upwards [h1.eventually h] with z hz hz'
    exact hz (by rw [hz'])
  have on' : ∀ᶠ z in 𝓝 (d, u), logSum b z.1 + logSum a z.2 = logSum b d + logSum a u →
      quarkRate β α D C z.1 z.2 = 0 := by
    filter_upwards [(continuous_swap.tendsto (d, u)).eventually on] with z hz hz'
    have h1 := hz (by simp only [Prod.fst_swap, Prod.snd_swap]; linarith)
    rw [quarkRate, Prod.fst_swap, Prod.snd_swap, add_comm] at h1
    exact h1
  have up : (∃ m, a m ≠ 0) ∨ b = 0 → ∀ k, a k = ∑ j, S k j * b j := fun free k => by
    have h1 := one_side hu hd sa (by rw [sα, sa, sb, sc]; ring) hC on free k
    rw [W.up, total] at h1
    linarith
  have down : (∃ m, b m ≠ 0) ∨ a = 0 → ∀ l, b l = ∑ i, S i l * a i := fun free l => by
    have h1 := one_side hd hu sb (by rw [sβ, sa, sb, sc]; ring) hD on' free l
    rw [W.down, total] at h1
    linarith
  have az : a = 0 := by
    by_contra ha
    have h1 := up (.inl (Function.ne_iff.1 ha))
    have h2 := down (.inl (by
      by_contra hb
      push Not at hb
      exact ha (funext fun k => by rw [h1 k, Finset.sum_eq_zero fun j _ => by rw [hb j, mul_zero]]; rfl)))
    have h3 := averages_agree pos rows cols h1 h2
    refine ha (funext fun k => ?_)
    have h4 : ∑ i, a i = ∑ _i : Fin 3, a k := Finset.sum_congr rfl fun i _ => (h3 i 0).trans (h3 k 0).symm
    rw [sa, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    change a k = 0
    push_cast at h4
    linarith
  refine ⟨az, ?_, rfl, rfl⟩
  have h1 := down (.inr az)
  funext l
  rw [h1 l, az]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]

/-- The table that has the numbers `u` on its diagonal and zeros everywhere else. -/
def diagonalMasses (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ := diagonal fun i => (u i : ℂ)

private theorem diagonalMasses_adjoint (u : Fin 3 → ℝ) : (diagonalMasses u)ᴴ = diagonalMasses u := by
  rw [diagonalMasses, diagonal_conjTranspose]
  exact congrArg diagonal (funext fun i => Complex.conj_ofReal _)

/-- how fast the left-handed states of one kind turn, if they see the table `H` of the other kind -/
private noncomputable def turn (u : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  of fun i k => ((3 / 2 * swing u i k : ℝ) : ℂ) * H i k

/-- how fast the right-handed states of one kind turn -/
private noncomputable def turnRight (u : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  of fun i k => ((3 * (u i * u k / (u i ^ 2 - u k ^ 2)) : ℝ) : ℂ) * H i k

private theorem turn_skew (u : Fin 3 → ℝ) {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : Hᴴ = H) : (turn u H)ᴴ = -turn u H := by
  ext i k
  have h1 : star (H k i) = H i k := congrFun (congrFun hH i) k
  rw [conjTranspose_apply, Matrix.neg_apply, turn, of_apply, of_apply, star_mul', h1, swing_swap u i k,
    Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

private theorem turnRight_skew (u : Fin 3 → ℝ) {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : Hᴴ = H) :
    (turnRight u H)ᴴ = -turnRight u H := by
  ext i k
  have h1 : star (H k i) = H i k := congrFun (congrFun hH i) k
  have h2 : u k * u i / (u k ^ 2 - u i ^ 2) = -(u i * u k / (u i ^ 2 - u k ^ 2)) := by
    rw [← neg_sub (u i ^ 2), div_neg, mul_comm]
  rw [conjTranspose_apply, Matrix.neg_apply, turnRight, of_apply, of_apply, star_mul', h1, h2,
    Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

/-- the change of the masses of one kind: `H` is what these quarks see of the other kind, `a` is common to all -/
private noncomputable def massMove (u : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℂ) (a : ℝ) (i : Fin 3) : ℝ :=
  (3 / 2 * (u i ^ 2 - (H i i).re) + a) * u i

/-- turning and changing the masses together give the change that the law asks for -/
private theorem parts_fit {u : Fin 3 → ℝ} (hu : Rising u) {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : Hᴴ = H) (a : ℝ) :
    turn u H * diagonalMasses u + diagonalMasses (massMove u H a) - diagonalMasses u * turnRight u H =
      (3 / 2 : ℂ) • (diagonalMasses u * diagonalMasses u * diagonalMasses u) -
        (3 / 2 : ℂ) • (H * diagonalMasses u) + (a : ℂ) • diagonalMasses u := by
  ext i k
  simp only [diagonalMasses, diagonal_mul_diagonal, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, mul_diagonal,
    diagonal_mul, turn, turnRight, of_apply, smul_eq_mul]
  by_cases hik : i = k
  · subst hik
    have h1 : ((H i i).re : ℂ) = H i i := by
      have h2 : star (H i i) = H i i := congrFun (congrFun hH i) i
      exact Complex.conj_eq_iff_re.1 h2
    simp only [diagonal_apply_eq, swing_self, sub_self, div_zero, mul_zero, Complex.ofReal_zero, zero_mul, zero_add,
      sub_zero, massMove]
    push_cast
    rw [h1]
    ring
  · have h1 : ((u i ^ 2 - u k ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (hu.squares hik))
    simp only [diagonal_apply_ne _ hik, swing]
    push_cast at h1 ⊢
    field_simp
    ring

/-- a table that is made of two turnings and masses, and the change of the three -/
private theorem table_moves {U R : ℝ → Matrix (Fin 3) (Fin 3) ℂ} {u : ℝ → Fin 3 → ℝ} {B H : Matrix (Fin 3) (Fin 3) ℂ}
    {a t : ℝ} (hU : U t * (U t)ᴴ = 1) (hR : R t * (R t)ᴴ = 1) (hu : Rising (u t))
    (hH : H = (U t)ᴴ * (B * Bᴴ) * U t)
    (dU : ∀ i j, HasDerivAt (fun x => U x i j) ((U t * turn (u t) H) i j) t)
    (dR : ∀ i j, HasDerivAt (fun x => R x i j) ((R t * turnRight (u t) H) i j) t)
    (du : ∀ i, HasDerivAt (fun x => u x i) (massMove (u t) H a i) t) (i j : Fin 3) :
    HasDerivAt (fun x => (U x * diagonalMasses (u x) * (R x)ᴴ) i j)
      ((energyDrift (3 / 2) (-(3 / 2)) a (U t * diagonalMasses (u t) * (R t)ᴴ) B *
        (U t * diagonalMasses (u t) * (R t)ᴴ)) i j) t := by
  have hU' : (U t)ᴴ * U t = 1 := mul_eq_one_comm.1 hU
  have hR' : (R t)ᴴ * R t = 1 := mul_eq_one_comm.1 hR
  have hHH : Hᴴ = H := by
    rw [hH]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have dM : ∀ i j, HasDerivAt (fun x => diagonalMasses (u x) i j) (diagonalMasses (massMove (u t) H a) i j) t := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [diagonalMasses, diagonal_apply_eq]
      exact (du i).ofReal_comp
    · simp only [diagonalMasses, diagonal_apply_ne _ hij]
      exact hasDerivAt_const t 0
  refine (entries_mul (entries_mul dU dM) (entries_adjoint dR) i j).congr_deriv (congrFun (congrFun ?_ i) j)
  have e1 := parts_fit hu hHH a
  obtain ⟨M, hM⟩ : ∃ M, M = diagonalMasses (u t) := ⟨_, rfl⟩
  have hMM : Mᴴ = M := by rw [hM, diagonalMasses_adjoint]
  rw [conjTranspose_mul, turnRight_skew _ hHH]
  rw [← hM] at e1 ⊢
  have e2 : (U t * turn (u t) H * M + U t * diagonalMasses (massMove (u t) H a)) * (R t)ᴴ +
      U t * M * (-turnRight (u t) H * (R t)ᴴ) =
      U t * (turn (u t) H * M + diagonalMasses (massMove (u t) H a) - M * turnRight (u t) H) * (R t)ᴴ := by noncomm_ring
  rw [e2, e1, energyDrift]
  have e3 : U t * M * (R t)ᴴ * (U t * M * (R t)ᴴ)ᴴ * (U t * M * (R t)ᴴ) = U t * (M * M * M) * (R t)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hMM]
    calc U t * M * (R t)ᴴ * (R t * (M * (U t)ᴴ)) * (U t * M * (R t)ᴴ)
        = U t * M * ((R t)ᴴ * R t) * M * ((U t)ᴴ * U t) * M * (R t)ᴴ := by noncomm_ring
      _ = _ := by rw [hR', hU']; noncomm_ring
  have e4 : B * Bᴴ * (U t * M * (R t)ᴴ) = U t * (H * M) * (R t)ᴴ := by
    rw [hH]
    calc B * Bᴴ * (U t * M * (R t)ᴴ) = 1 * (B * Bᴴ) * (U t * M * (R t)ᴴ) := by rw [Matrix.one_mul]
      _ = _ := by rw [← hU]; noncomm_ring
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, e3, e4, Matrix.one_mul]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  push_cast
  rw [neg_smul, sub_eq_add_neg]

/-- a table that turns stays unitary -/
private theorem stays_unitary {U X : ℝ → Matrix (Fin 3) (Fin 3) ℂ} {a b : ℝ}
    (dU : ∀ t ∈ Set.Ioo a b, ∀ i j, HasDerivAt (fun x => U x i j) ((U t * X t) i j) t)
    (hX : ∀ t ∈ Set.Ioo a b, (X t)ᴴ = -X t) {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b)
    (h0 : U t₀ * (U t₀)ᴴ = 1) : U t * (U t)ᴴ = 1 := by
  rw [← h0]
  ext i j
  refine same_on_stretch (f := fun x => (U x * (U x)ᴴ) i j) (fun x hx => ?_) ht ht₀
  refine (entries_mul (dU x hx) (entries_adjoint (dU x hx)) i j).congr_deriv ?_
  have h1 : U x * X x * (U x)ᴴ + U x * (U x * X x)ᴴ = 0 := by
    rw [conjTranspose_mul, hX x hx]
    noncomm_ring
  rw [h1, Matrix.zero_apply]

/-- A world together with the turnings that bring its two tables into diagonal form: the turnings of the left-handed
and of the right-handed states of both kinds of quarks, then the masses of both kinds, the masses of the leptons and the
strengths, and the Higgs field's own number. -/
private abbrev Lift : Type := (Fin 4 → Fin 3 → Fin 3 → ℂ) × (Fin 4 → Fin 3 → ℝ) × ℝ

/-- one of the four turnings -/
private def Lift.turning (s : Lift) (n : Fin 4) : Matrix (Fin 3) (Fin 3) ℂ := of (s.1 n)

private noncomputable def Lift.upTable (s : Lift) : Matrix (Fin 3) (Fin 3) ℂ :=
  s.turning 0 * diagonalMasses (s.2.1 0) * (s.turning 2)ᴴ

private noncomputable def Lift.downTable (s : Lift) : Matrix (Fin 3) (Fin 3) ℂ :=
  s.turning 1 * diagonalMasses (s.2.1 1) * (s.turning 3)ᴴ

/-- the world that belongs to it -/
private noncomputable def Lift.world (s : Lift) : AllNumbers :=
  (tablePoint s.upTable s.downTable, s.2.1 2, s.2.1 3, s.2.2)

/-- what the up-type quarks see of the other kind -/
private noncomputable def Lift.seenByUp (s : Lift) : Matrix (Fin 3) (Fin 3) ℂ :=
  (s.turning 0)ᴴ * (s.turning 1 * diagonalMasses (fun i => s.2.1 1 i ^ 2) * (s.turning 1)ᴴ) * s.turning 0

/-- what the down-type quarks see of the other kind -/
private noncomputable def Lift.seenByDown (s : Lift) : Matrix (Fin 3) (Fin 3) ℂ :=
  (s.turning 1)ᴴ * (s.turning 0 * diagonalMasses (fun i => s.2.1 0 i ^ 2) * (s.turning 0)ᴴ) * s.turning 1

/-- the sum of the squares of all masses -/
private def Lift.total (s : Lift) : ℝ := 3 * ∑ i, s.2.1 0 i ^ 2 + 3 * ∑ i, s.2.1 1 i ^ 2 + ∑ i, s.2.1 2 i ^ 2

/-- the sum of the fourth powers of all masses -/
private def Lift.fourth (s : Lift) : ℝ := 3 * ∑ i, s.2.1 0 i ^ 4 + 3 * ∑ i, s.2.1 1 i ^ 4 + ∑ i, s.2.1 2 i ^ 4

private noncomputable def Lift.upCommon (s : Lift) : ℝ :=
  s.total - (17 / 20 * s.2.1 3 0 ^ 2 + 9 / 4 * s.2.1 3 1 ^ 2 + 8 * s.2.1 3 2 ^ 2)

private noncomputable def Lift.downCommon (s : Lift) : ℝ :=
  s.total - (1 / 4 * s.2.1 3 0 ^ 2 + 9 / 4 * s.2.1 3 1 ^ 2 + 8 * s.2.1 3 2 ^ 2)

/-- the change of the Higgs field's own number -/
private noncomputable def Lift.higgsMove (s : Lift) : ℝ :=
  12 * s.2.2 ^ 2 - (9 / 5 * s.2.1 3 0 ^ 2 + 9 * s.2.1 3 1 ^ 2) * s.2.2 + 27 / 100 * s.2.1 3 0 ^ 4 +
    9 / 10 * s.2.1 3 0 ^ 2 * s.2.1 3 1 ^ 2 + 9 / 4 * s.2.1 3 1 ^ 4 + 4 * s.total * s.2.2 - 4 * s.fourth

/-- the change of all these numbers with the energy -/
private noncomputable def Lift.change (s : Lift) : Lift :=
  (![fun i j => (s.turning 0 * turn (s.2.1 0) s.seenByUp) i j,
    fun i j => (s.turning 1 * turn (s.2.1 1) s.seenByDown) i j,
      fun i j => (s.turning 2 * turnRight (s.2.1 0) s.seenByUp) i j,
      fun i j => (s.turning 3 * turnRight (s.2.1 1) s.seenByDown) i j],
    ![massMove (s.2.1 0) s.seenByUp s.upCommon, massMove (s.2.1 1) s.seenByDown s.downCommon,
      fun i => (3 / 2 * s.2.1 2 i ^ 2 + (s.total - 9 / 4 * s.2.1 3 0 ^ 2 - 9 / 4 * s.2.1 3 1 ^ 2)) * s.2.1 2 i,
      fun i => ![41 / 10, -19 / 6, -7] i * s.2.1 3 i ^ 3],
    s.higgsMove)

/-- near every world with different masses the change depends smoothly on the numbers -/
private theorem change_smooth {s₀ : Lift} (hu : Rising (s₀.2.1 0)) (hd : Rising (s₀.2.1 1)) :
    ContDiffAt ℝ 1 Lift.change s₀ := by
  have cX : ∀ n i j, ContDiffAt ℝ 1 (fun s : Lift => s.turning n i j) s₀ := fun n i j => by
    change ContDiffAt ℝ 1 (fun s : Lift => s.1 n i j) s₀
    fun_prop
  have cR : ∀ n i, ContDiffAt ℝ 1 (fun s : Lift => s.2.1 n i) s₀ := fun n i => by fun_prop
  have cH : ContDiffAt ℝ 1 (fun s : Lift => s.2.2) s₀ := by fun_prop
  have mul : ∀ {f f' : Lift → Matrix (Fin 3) (Fin 3) ℂ}, (∀ i j, ContDiffAt ℝ 1 (fun x => f x i j) s₀) →
      (∀ i j, ContDiffAt ℝ 1 (fun x => f' x i j) s₀) → ∀ i j, ContDiffAt ℝ 1 (fun x => (f x * f' x) i j) s₀ :=
    fun hf hf' i j => by
      simp only [Matrix.mul_apply]
      exact ContDiffAt.sum fun k _ => (hf i k).mul (hf' k j)
  have adj : ∀ {f : Lift → Matrix (Fin 3) (Fin 3) ℂ}, (∀ i j, ContDiffAt ℝ 1 (fun x => f x i j) s₀) →
      ∀ i j, ContDiffAt ℝ 1 (fun x => (f x)ᴴ i j) s₀ := fun hf i j =>
    Complex.conjCLE.contDiff.contDiffAt.comp _ (hf j i)
  have real : ∀ {f : Lift → ℝ}, ContDiffAt ℝ 1 f s₀ → ContDiffAt ℝ 1 (fun x => ((f x : ℝ) : ℂ)) s₀ := fun hf =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ hf
  have diag : ∀ n i j, ContDiffAt ℝ 1 (fun s : Lift => diagonalMasses (fun i => s.2.1 n i ^ 2) i j) s₀ :=
      fun n i j => by
    by_cases hij : i = j
    · subst hij
      simp only [diagonalMasses, diagonal_apply_eq]
      exact real ((cR n i).pow 2)
    · simp only [diagonalMasses, diagonal_apply_ne _ hij]
      exact contDiffAt_const
  have su : ∀ i j, ContDiffAt ℝ 1 (fun s : Lift => s.seenByUp i j) s₀ :=
    mul (mul (adj (cX 0)) (mul (mul (cX 1) (diag 1)) (adj (cX 1)))) (cX 0)
  have sd : ∀ i j, ContDiffAt ℝ 1 (fun s : Lift => s.seenByDown i j) s₀ :=
    mul (mul (adj (cX 1)) (mul (mul (cX 0) (diag 0)) (adj (cX 0)))) (cX 1)
  have tt : ContDiffAt ℝ 1 Lift.total s₀ := by
    unfold Lift.total
    fun_prop
  have tf : ContDiffAt ℝ 1 Lift.fourth s₀ := by
    unfold Lift.fourth
    fun_prop
  have cu : ContDiffAt ℝ 1 Lift.upCommon s₀ := by
    unfold Lift.upCommon
    fun_prop
  have cd : ContDiffAt ℝ 1 Lift.downCommon s₀ := by
    unfold Lift.downCommon
    fun_prop
  have ch : ContDiffAt ℝ 1 Lift.higgsMove s₀ := by
    unfold Lift.higgsMove
    fun_prop
  have left : ∀ (n : Fin 4) {H : Lift → Matrix (Fin 3) (Fin 3) ℂ}, Rising (s₀.2.1 n) →
      (∀ i j, ContDiffAt ℝ 1 (fun s => H s i j) s₀) → ∀ i j, ContDiffAt ℝ 1 (fun s => turn (s.2.1 n) (H s) i j) s₀ := by
    intro n H hn hH i j
    refine ContDiffAt.mul (real ?_) (hH i j)
    by_cases hij : i = j
    · subst hij
      simp only [swing_self, mul_zero]
      exact contDiffAt_const
    · exact contDiffAt_const.mul ((((cR n i).pow 2).add ((cR n j).pow 2)).div (((cR n i).pow 2).sub ((cR n j).pow 2))
        (sub_ne_zero.2 (hn.squares hij)))
  have right : ∀ (n : Fin 4) {H : Lift → Matrix (Fin 3) (Fin 3) ℂ}, Rising (s₀.2.1 n) →
      (∀ i j, ContDiffAt ℝ 1 (fun s => H s i j) s₀) →
        ∀ i j, ContDiffAt ℝ 1 (fun s => turnRight (s.2.1 n) (H s) i j) s₀ := by
    intro n H hn hH i j
    refine ContDiffAt.mul (real ?_) (hH i j)
    by_cases hij : i = j
    · subst hij
      simp only [sub_self, div_zero, mul_zero]
      exact contDiffAt_const
    · exact contDiffAt_const.mul (((cR n i).mul (cR n j)).div (((cR n i).pow 2).sub ((cR n j).pow 2))
        (sub_ne_zero.2 (hn.squares hij)))
  have mass : ∀ (n : Fin 4) {H : Lift → Matrix (Fin 3) (Fin 3) ℂ} {a : Lift → ℝ},
      (∀ i j, ContDiffAt ℝ 1 (fun s => H s i j) s₀) → ContDiffAt ℝ 1 a s₀ →
        ∀ i, ContDiffAt ℝ 1 (fun s => massMove (s.2.1 n) (H s) (a s) i) s₀ := by
    intro n H a hH ha i
    have h1 : ContDiffAt ℝ 1 (fun s => (H s i i).re) s₀ := Complex.reCLM.contDiff.contDiffAt.comp _ (hH i i)
    exact ((contDiffAt_const.mul (((cR n i).pow 2).sub h1)).add ha).mul (cR n i)
  refine ContDiffAt.prodMk (contDiffAt_pi.2 fun n => contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_)
    (ContDiffAt.prodMk (contDiffAt_pi.2 fun n => contDiffAt_pi.2 fun i => ?_) ch)
  · fin_cases n
    · exact mul (cX 0) (left 0 hu su) i j
    · exact mul (cX 1) (left 1 hd sd) i j
    · exact mul (cX 2) (right 0 hu su) i j
    · exact mul (cX 3) (right 1 hd sd) i j
  · fin_cases n
    · exact mass 0 su cu i
    · exact mass 1 sd cd i
    · exact ((contDiffAt_const.mul ((cR 2 i).pow 2)).add ((tt.sub (contDiffAt_const.mul ((cR 3 0).pow 2))).sub
        (contDiffAt_const.mul ((cR 3 1).pow 2)))).mul (cR 2 i)
    · exact contDiffAt_const.mul ((cR 3 i).pow 3)

/-- all four turnings are unitary -/
private def Lift.Turns (s : Lift) : Prop := ∀ n, s.turning n * (s.turning n)ᴴ = 1

private theorem Lift.Turns.back {s : Lift} (h : s.Turns) (n : Fin 4) : (s.turning n)ᴴ * s.turning n = 1 :=
  mul_eq_one_comm.1 (h n)

private theorem seenByUp_adjoint (s : Lift) : s.seenByUpᴴ = s.seenByUp := by
  simp only [Lift.seenByUp, conjTranspose_mul, conjTranspose_conjTranspose, diagonalMasses_adjoint, Matrix.mul_assoc]

private theorem seenByDown_adjoint (s : Lift) : s.seenByDownᴴ = s.seenByDown := by
  simp only [Lift.seenByDown, conjTranspose_mul, conjTranspose_conjTranspose, diagonalMasses_adjoint,
    Matrix.mul_assoc]

private theorem turning_moves {s : ℝ → Lift} {t : ℝ} (h : HasDerivAt s (s t).change t) (n : Fin 4) (i j : Fin 3) :
    HasDerivAt (fun x => (s x).turning n i j) ((s t).change.1 n i j) t :=
  hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1 (part_changes (ContinuousLinearMap.fst ℝ _ _) h) n) i) j

private theorem number_moves {s : ℝ → Lift} {t : ℝ} (h : HasDerivAt s (s t).change t) (n : Fin 4) (i : Fin 3) :
    HasDerivAt (fun x => (s x).2.1 n i) ((s t).change.2.1 n i) t :=
  hasDerivAt_pi.1 (hasDerivAt_pi.1 (part_changes (ContinuousLinearMap.fst ℝ _ _)
    (part_changes (ContinuousLinearMap.snd ℝ _ _) h)) n) i

/-- through every world with different masses there is a history in which masses and turnings move -/
private theorem lift_history {s₀ : Lift} (hu : Rising (s₀.2.1 0)) (hd : Rising (s₀.2.1 1)) (ht : s₀.Turns) :
    ∃ s : ℝ → Lift, s 0 = s₀ ∧ ∃ ε > (0 : ℝ), ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt s (s t).change t ∧ (s t).Turns := by
  obtain ⟨s, h0, ε, hε, hs⟩ :=
    (change_smooth hu hd).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  rw [zero_sub, zero_add] at hs
  refine ⟨s, h0, ε, hε, fun t h => ⟨hs t h, fun n => ?_⟩⟩
  have zero : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε⟩
  have start : (s 0).turning n * ((s 0).turning n)ᴴ = 1 := by rw [h0]; exact ht n
  fin_cases n
  · exact stays_unitary (fun t ht i j => turning_moves (hs t ht) 0 i j)
      (fun t _ => turn_skew _ (seenByUp_adjoint (s t))) zero h start
  · exact stays_unitary (fun t ht i j => turning_moves (hs t ht) 1 i j)
      (fun t _ => turn_skew _ (seenByDown_adjoint (s t))) zero h start
  · exact stays_unitary (fun t ht i j => turning_moves (hs t ht) 2 i j)
      (fun t _ => turnRight_skew _ (seenByUp_adjoint (s t))) zero h start
  · exact stays_unitary (fun t ht i j => turning_moves (hs t ht) 3 i j)
      (fun t _ => turnRight_skew _ (seenByDown_adjoint (s t))) zero h start

/-- the square of a table that is made of turnings and masses -/
private theorem table_square {U R : Matrix (Fin 3) (Fin 3) ℂ} (hR : R * Rᴴ = 1) (u : Fin 3 → ℝ) :
    U * diagonalMasses u * Rᴴ * (U * diagonalMasses u * Rᴴ)ᴴ = U * diagonalMasses (fun i => u i ^ 2) * Uᴴ := by
  have h1 : Rᴴ * R = 1 := mul_eq_one_comm.1 hR
  have h2 : diagonalMasses u * diagonalMasses u = diagonalMasses fun i => u i ^ 2 := by
    rw [diagonalMasses, diagonal_mul_diagonal, diagonalMasses]
    exact congrArg diagonal (funext fun i => by push_cast; ring)
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonalMasses_adjoint]
  calc U * diagonalMasses u * Rᴴ * (R * (diagonalMasses u * Uᴴ))
      = U * diagonalMasses u * (Rᴴ * R) * diagonalMasses u * Uᴴ := by noncomm_ring
    _ = _ := by rw [h1, ← h2]; noncomm_ring

private theorem trace_of_square {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U * Uᴴ = 1) (u : Fin 3 → ℝ) :
    (U * diagonalMasses u * Uᴴ).trace.re = ∑ i, u i := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.1 hU, Matrix.one_mul, diagonalMasses, trace_diagonal,
    Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

private theorem trace_of_fourth {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U * Uᴴ = 1) (u : Fin 3 → ℝ) :
    (U * diagonalMasses (fun i => u i ^ 2) * Uᴴ * (U * diagonalMasses (fun i => u i ^ 2) * Uᴴ)).trace.re =
      ∑ i, u i ^ 4 := by
  have h1 : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  have h2 : U * diagonalMasses (fun i => u i ^ 2) * Uᴴ * (U * diagonalMasses (fun i => u i ^ 2) * Uᴴ) =
      U * diagonalMasses (fun i => u i ^ 4) * Uᴴ := by
    have h3 : diagonalMasses (fun i => u i ^ 2) * diagonalMasses (fun i => u i ^ 2) =
        diagonalMasses fun i => u i ^ 4 := by
      rw [diagonalMasses, diagonal_mul_diagonal, diagonalMasses]
      exact congrArg diagonal (funext fun i => by push_cast; ring)
    calc _ = U * diagonalMasses (fun i => u i ^ 2) * (Uᴴ * U) * diagonalMasses (fun i => u i ^ 2) * Uᴴ := by
          noncomm_ring
      _ = _ := by rw [h1, ← h3]; noncomm_ring
  rw [h2, trace_of_square hU]

private theorem massSum_world {s : Lift} (h : s.Turns) : massSum s.world = s.total := by
  have h1 : (s.upTable * s.upTableᴴ).trace.re = ∑ i, s.2.1 0 i ^ 2 := by
    rw [Lift.upTable, table_square (h 2), trace_of_square (h 0)]
  have h2 : (s.downTable * s.downTableᴴ).trace.re = ∑ i, s.2.1 1 i ^ 2 := by
    rw [Lift.downTable, table_square (h 3), trace_of_square (h 1)]
  change 3 * (s.upTable * s.upTableᴴ).trace.re + 3 * (s.downTable * s.downTableᴴ).trace.re + ∑ i, s.2.1 2 i ^ 2 = _
  rw [h1, h2, Lift.total]

private theorem massFourthSum_world {s : Lift} (h : s.Turns) : massFourthSum s.world = s.fourth := by
  have h1 : (s.upTable * s.upTableᴴ * (s.upTable * s.upTableᴴ)).trace.re = ∑ i, s.2.1 0 i ^ 4 := by
    rw [Lift.upTable, table_square (h 2), trace_of_fourth (h 0)]
  have h2 : (s.downTable * s.downTableᴴ * (s.downTable * s.downTableᴴ)).trace.re = ∑ i, s.2.1 1 i ^ 4 := by
    rw [Lift.downTable, table_square (h 3), trace_of_fourth (h 1)]
  change 3 * (s.upTable * s.upTableᴴ * (s.upTable * s.upTableᴴ)).trace.re +
    3 * (s.downTable * s.downTableᴴ * (s.downTable * s.downTableᴴ)).trace.re + ∑ i, s.2.1 2 i ^ 4 = _
  rw [h1, h2, Lift.fourth]

/-- the worlds of such a history change by the law of the Standard Model -/
private theorem lift_runs {s : ℝ → Lift} {t : ℝ} (h : HasDerivAt s (s t).change t) (ht : (s t).Turns)
    (hu : Rising ((s t).2.1 0)) (hd : Rising ((s t).2.1 1)) :
    AllNumbersRun ![41 / 10, -19 / 6, -7] (fun x => (s x).world) t := by
  have mt := massSum_world ht
  have mf := massFourthSum_world ht
  have sum : 3 * ((s t).upTable * (s t).upTableᴴ).trace.re + 3 * ((s t).downTable * (s t).downTableᴴ).trace.re +
      ∑ i, (s t).2.1 2 i ^ 2 = (s t).total := mt
  refine ⟨fun i j => ⟨?_, ?_⟩, fun i => ?_, fun i => number_moves h 3 i, ?_⟩
  · have h1 := table_moves (U := fun x => (s x).turning 0) (R := fun x => (s x).turning 2) (u := fun x => (s x).2.1 0)
      (B := (s t).downTable) (H := (s t).seenByUp) (a := (s t).upCommon) (ht 0) (ht 2) hu
      (by rw [Lift.seenByUp, Lift.downTable, table_square (ht 3)]) (turning_moves h 0) (turning_moves h 2)
      (number_moves h 0) i j
    refine h1.congr_deriv ?_
    rw [Lift.upCommon, ← sum]
    rfl
  · have h1 := table_moves (U := fun x => (s x).turning 1) (R := fun x => (s x).turning 3) (u := fun x => (s x).2.1 1)
      (B := (s t).upTable) (H := (s t).seenByDown) (a := (s t).downCommon) (ht 1) (ht 3) hd
      (by rw [Lift.seenByDown, Lift.upTable, table_square (ht 2)]) (turning_moves h 1) (turning_moves h 3)
      (number_moves h 1) i j
    refine h1.congr_deriv ?_
    rw [Lift.downCommon, ← sum]
    rfl
  · rw [mt]
    exact number_moves h 2 i
  · rw [mt, mf]
    exact part_changes (ContinuousLinearMap.snd ℝ _ _) (part_changes (ContinuousLinearMap.snd ℝ _ _) h)

/-- the mixing of the quarks -/
private def Lift.mixing (s : Lift) : Matrix (Fin 3) (Fin 3) ℂ := (s.turning 0)ᴴ * s.turning 1

/-- the product of the four entries of the mixing in two rows and two columns -/
private noncomputable def loopOf (V : Matrix (Fin 3) (Fin 3) ℂ) (i j k l : Fin 3) : ℝ :=
  (star (V i j) * V i l * (star (V k l) * V k j)).re

/-- how fast the logarithm of the size of an entry of the mixing changes -/
private noncomputable def sizeMove (V : Matrix (Fin 3) (Fin 3) ℂ) (u d : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  -(3 / 2) * (∑ k, ∑ l, loopOf V i j k l * (swing u i k * d l ^ 2 + swing d j l * u k ^ 2)) / ‖V i j‖ ^ 2

private theorem mixing_unitary {s : Lift} (h : s.Turns) : s.mixing * s.mixingᴴ = 1 ∧ s.mixingᴴ * s.mixing = 1 := by
  have h1 : s.mixing * s.mixingᴴ = 1 := by
    rw [Lift.mixing, conjTranspose_mul, conjTranspose_conjTranspose]
    calc (s.turning 0)ᴴ * s.turning 1 * ((s.turning 1)ᴴ * s.turning 0)
        = (s.turning 0)ᴴ * (s.turning 1 * (s.turning 1)ᴴ) * s.turning 0 := by noncomm_ring
      _ = 1 := by rw [h 1, Matrix.mul_one, h.back 0]
  exact ⟨h1, mul_eq_one_comm.1 h1⟩

private theorem seenByUp_entries (s : Lift) (i k : Fin 3) :
    s.seenByUp i k = ∑ l, s.mixing i l * ((s.2.1 1 l ^ 2 : ℝ) : ℂ) * star (s.mixing k l) := by
  have h1 : s.seenByUp = s.mixing * diagonalMasses (fun i => s.2.1 1 i ^ 2) * s.mixingᴴ := by
    rw [Lift.seenByUp, Lift.mixing, conjTranspose_mul, conjTranspose_conjTranspose]
    noncomm_ring
  rw [h1, mul_apply]
  exact Finset.sum_congr rfl fun l _ => by rw [diagonalMasses, mul_diagonal, conjTranspose_apply]

private theorem seenByDown_entries (s : Lift) (j l : Fin 3) :
    s.seenByDown j l = ∑ k, star (s.mixing k j) * ((s.2.1 0 k ^ 2 : ℝ) : ℂ) * s.mixing k l := by
  have h1 : s.seenByDown = s.mixingᴴ * diagonalMasses (fun i => s.2.1 0 i ^ 2) * s.mixing := by
    rw [Lift.seenByDown, Lift.mixing, conjTranspose_mul, conjTranspose_conjTranspose]
    noncomm_ring
  rw [h1, mul_apply]
  exact Finset.sum_congr rfl fun l _ => by rw [diagonalMasses, mul_diagonal, conjTranspose_apply]

/-- the change of the mixing -/
private theorem mixing_moves {s : ℝ → Lift} {t : ℝ} (h : HasDerivAt s (s t).change t) (i j : Fin 3) :
    HasDerivAt (fun x => (s x).mixing i j) ((-turn ((s t).2.1 0) (s t).seenByUp * (s t).mixing +
      (s t).mixing * turn ((s t).2.1 1) (s t).seenByDown) i j) t := by
  refine (entries_mul (entries_adjoint (turning_moves h 0)) (turning_moves h 1) i j).congr_deriv ?_
  refine congrFun (congrFun ?_ i) j
  change ((s t).turning 0 * turn ((s t).2.1 0) (s t).seenByUp)ᴴ * (s t).turning 1 +
    ((s t).turning 0)ᴴ * ((s t).turning 1 * turn ((s t).2.1 1) (s t).seenByDown) = _
  rw [conjTranspose_mul, turn_skew _ (seenByUp_adjoint (s t)), Lift.mixing]
  noncomm_ring

/-- the change of the size of an entry of the mixing -/
private theorem size_moves {s : ℝ → Lift} {t : ℝ} (h : HasDerivAt s (s t).change t) {i j : Fin 3}
    (h0 : (s t).mixing i j ≠ 0) : HasDerivAt (fun x => Real.log ‖(s x).mixing i j‖)
      (sizeMove (s t).mixing ((s t).2.1 0) ((s t).2.1 1) i j) t := by
  refine (log_size_moves (mixing_moves h i j) h0).congr_deriv ?_
  rw [sizeMove]
  congr 1
  obtain ⟨V, hV⟩ : ∃ V, V = (s t).mixing := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (s t).2.1 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (s t).2.1 1 := ⟨_, rfl⟩
  have e1 : (-turn ((s t).2.1 0) (s t).seenByUp * (s t).mixing +
      (s t).mixing * turn ((s t).2.1 1) (s t).seenByDown) i j =
        -(3 / 2) * ∑ k, ∑ l, V i l * star (V k l) * V k j *
          ((swing u i k * d l ^ 2 + swing d j l * u k ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.neg_mul, Matrix.add_apply, Matrix.neg_apply, mul_apply, mul_apply]
    have e2 : ∑ k, turn ((s t).2.1 0) (s t).seenByUp i k * (s t).mixing k j =
        3 / 2 * ∑ k, ∑ l, V i l * star (V k l) * V k j * ((swing u i k * d l ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [turn, of_apply, seenByUp_entries, ← hV, ← hu, ← hd, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      push_cast
      ring
    have e3 : ∑ l, (s t).mixing i l * turn ((s t).2.1 1) (s t).seenByDown l j =
        -(3 / 2) * ∑ k, ∑ l, V i l * star (V k l) * V k j * ((swing d j l * u k ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [turn, of_apply, seenByDown_entries, ← hV, ← hu, ← hd, swing_swap d j l, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [e2, e3]
    simp only [Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
    ring
  rw [e1, ← hV, ← hu, ← hd]
  have e4 : star (V i j) * (-(3 / 2) * ∑ k, ∑ l, V i l * star (V k l) * V k j *
      ((swing u i k * d l ^ 2 + swing d j l * u k ^ 2 : ℝ) : ℂ)) = ((-(3 / 2) : ℝ) : ℂ) * ∑ k, ∑ l,
        star (V i j) * V i l * (star (V k l) * V k j) * ((swing u i k * d l ^ 2 + swing d j l * u k ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [e4, Complex.re_ofReal_mul, Complex.re_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [Complex.re_mul_ofReal, loopOf]

/-- the weights that the exponents of the mixing give to the swings of the down-type quarks -/
private noncomputable def downWeights (w : Fin 3 → Fin 3 → ℝ) (V : Matrix (Fin 3) (Fin 3) ℂ) (k j l : Fin 3) : ℝ :=
  -(3 / 2) * ∑ i, w i j / ‖V i j‖ ^ 2 * loopOf V i j k l

/-- the weights that the exponents of the mixing give to the swings of the up-type quarks -/
private noncomputable def upWeights (w : Fin 3 → Fin 3 → ℝ) (V : Matrix (Fin 3) (Fin 3) ℂ) (l i k : Fin 3) : ℝ :=
  -(3 / 2) * ∑ j, w i j / ‖V i j‖ ^ 2 * loopOf V i j k l

/-- the change that comes from the mixing, sorted by the masses -/
private theorem sizes_sorted (w : Fin 3 → Fin 3 → ℝ) (V : Matrix (Fin 3) (Fin 3) ℂ) (u d : Fin 3 → ℝ) :
    ∑ i, ∑ j, w i j * sizeMove V u d i j = quarkRate 0 0 (downWeights w V) (upWeights w V) u d := by
  obtain ⟨f, hf⟩ : ∃ f : Fin 3 → Fin 3 → ℝ, ∀ i j, f i j = w i j / ‖V i j‖ ^ 2 := ⟨_, fun _ _ => rfl⟩
  have e1 : ∀ i j, w i j * sizeMove V u d i j =
      ∑ k, ∑ l, (-(3 / 2) * (f i j * loopOf V i j k l) * swing u i k * d l ^ 2 +
        -(3 / 2) * (f i j * loopOf V i j k l) * swing d j l * u k ^ 2) := by
    intro i j
    rw [sizeMove, hf, ← mul_div_assoc, mul_left_comm, mul_div_assoc, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp only [e1, quarkRate, tug, downWeights, upWeights, ← hf, Pi.zero_apply, zero_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  rw [add_comm]
  congr 1
  · calc _ = ∑ i, ∑ k, ∑ j, ∑ l, -(3 / 2) * (f i j * loopOf V i j k l) * swing d j l * u k ^ 2 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, ∑ l, -(3 / 2) * (f i j * loopOf V i j k l) * swing d j l * u k ^ 2 := Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ i, ∑ l, -(3 / 2) * (f i j * loopOf V i j k l) * swing d j l * u k ^ 2 :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ l, ∑ i, -(3 / 2) * (f i j * loopOf V i j k l) * swing d j l * u k ^ 2 :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun i _ => by ring
  · calc _ = ∑ i, ∑ j, ∑ l, ∑ k, -(3 / 2) * (f i j * loopOf V i j k l) * swing u i k * d l ^ 2 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ i, ∑ l, ∑ j, ∑ k, -(3 / 2) * (f i j * loopOf V i j k l) * swing u i k * d l ^ 2 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ l, ∑ i, ∑ j, ∑ k, -(3 / 2) * (f i j * loopOf V i j k l) * swing u i k * d l ^ 2 := Finset.sum_comm
      _ = ∑ l, ∑ i, ∑ k, ∑ j, -(3 / 2) * (f i j * loopOf V i j k l) * swing u i k * d l ^ 2 :=
          Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun j _ => by ring

/-- the loops over all rows add up to zero -/
private theorem loops_cancel {V : Matrix (Fin 3) (Fin 3) ℂ} (h1 : V * Vᴴ = 1) (w : Fin 3 → Fin 3 → ℝ) :
    (∀ j l, j ≠ l → ∑ k, downWeights w V k j l = 0) ∧ ∀ i k, i ≠ k → ∑ l, upWeights w V l i k = 0 := by
  have h2 : Vᴴ * V = 1 := mul_eq_one_comm.1 h1
  constructor
  · intro j l hjl
    have e1 : ∀ i, ∑ k, loopOf V i j k l = 0 := fun i => by
      have e2 : ∑ k, star (V k l) * V k j = 0 := by
        have h3 := congrFun (congrFun h2 l) j
        rw [mul_apply, one_apply_ne hjl.symm] at h3
        simpa only [conjTranspose_apply] using h3
      simp only [loopOf]
      rw [← Complex.re_sum, ← Finset.mul_sum, e2, mul_zero, Complex.zero_re]
    simp only [downWeights, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, e1, mul_zero, Finset.sum_const_zero]
  · intro i k hik
    have e1 : ∀ j, ∑ l, loopOf V i j k l = 0 := fun j => by
      have e2 : ∑ l, V i l * star (V k l) = 0 := by
        have h3 := congrFun (congrFun h1 i) k
        rw [mul_apply, one_apply_ne hik] at h3
        simpa only [conjTranspose_apply] using h3
      have e3 : ∀ l, loopOf V i j k l = (star (V i j) * V k j * (V i l * star (V k l))).re := fun l => by
        rw [loopOf]
        congr 1
        ring
      simp only [e3]
      rw [← Complex.re_sum, ← Finset.mul_sum, e2, mul_zero, Complex.zero_re]
    simp only [upWeights, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, e1, mul_zero, Finset.sum_const_zero]

/-- The masses and the mixing of the quarks of a world `x`. The numbers `u` are the masses of the three up-type quarks
and `d` those of the three down-type quarks, all positive and in rising order, and `V` is the mixing. The unitary tables
`U`, `U'` turn the left-handed and `R`, `R'` the right-handed states of each kind, so that both tables of the quarks
have only the masses on their diagonal, and `V` is the turning between the two kinds of left-handed states. Every world
like ours has such numbers, and only one list of them (`worlds_like_ours_have_masses`). -/
structure HasMasses (x : AllNumbers) (u d : Fin 3 → ℝ) (V : Matrix (Fin 3) (Fin 3) ℂ) : Prop where
  up : 0 < u 0 ∧ u 0 < u 1 ∧ u 1 < u 2
  down : 0 < d 0 ∧ d 0 < d 1 ∧ d 1 < d 2
  tables : ∃ U U' R R' : Matrix (Fin 3) (Fin 3) ℂ, U * Uᴴ = 1 ∧ U' * U'ᴴ = 1 ∧ R * Rᴴ = 1 ∧ R' * R'ᴴ = 1 ∧
    V = Uᴴ * U' ∧ of x.1.1 = U * diagonalMasses u * Rᴴ ∧ of x.1.2 = U' * diagonalMasses d * R'ᴴ

/-- The exponents of a product of powers: one for the mass of each up-type and each down-type quark, one for the size of
each of the nine entries of the mixing, one for the masses of the electron, the muon and the tau each, one for each
strength, and one for the Higgs field's own number. -/
structure PowerRule where
  up : Fin 3 → ℝ
  down : Fin 3 → ℝ
  mixing : Fin 3 → Fin 3 → ℝ
  leptons : Fin 3 → ℝ
  strengths : Fin 3 → ℝ
  higgs : ℝ

/-- The product of powers with the exponents `r`, for a world `x` whose quarks have the masses `u` and `d` and the
mixing `V`. The Higgs field's own number may be negative, so its absolute value is taken. -/
noncomputable def PowerRule.product (r : PowerRule) (u d : Fin 3 → ℝ) (V : Matrix (Fin 3) (Fin 3) ℂ) (x : AllNumbers) :
    ℝ :=
  (∏ i, u i ^ r.up i) * (∏ i, d i ^ r.down i) * (∏ i, ∏ j, ‖V i j‖ ^ r.mixing i j) * (∏ i, x.2.1 i ^ r.leptons i) *
    (∏ i, x.2.2.1 i ^ r.strengths i) * |x.2.2.2| ^ r.higgs

/-- A rule `P` may say anything about the masses `u` and `d` of the quarks, their mixing `V` and the world `x`. It is
right at every energy for the worlds in `W` if each world that obeys it at one energy obeys it at every energy, as long
as it stays in `W`. The world changes with the energy by the equations of first order of the Standard Model, for
neutrinos that have no mass or are their own antiparticles (`AllNumbersRun`). Only histories are meant in which no quark
is massless and no two quarks of one kind are equally heavy (`HasMasses`). -/
def StaysRight (W : Set AllNumbers) (P : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℂ → AllNumbers → Prop) :
    Prop :=
  ∀ (x : ℝ → AllNumbers) (u d : ℝ → Fin 3 → ℝ) (V : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (t₁ t₂ : ℝ),
    (∀ t ∈ Set.Ioo t₁ t₂, x t ∈ W ∧ AllNumbersRun ![41 / 10, -19 / 6, -7] x t ∧ HasMasses (x t) (u t) (d t) (V t)) →
      ∀ t₀ ∈ Set.Ioo t₁ t₂, P (u t₀) (d t₀) (V t₀) (x t₀) → ∀ t ∈ Set.Ioo t₁ t₂, P (u t) (d t) (V t) (x t)

/-- The rule "the product of powers with the exponents `r` is equal to `K`" is right at every energy for the worlds in
`W`. -/
def PowerRule.RightAtEveryEnergy (r : PowerRule) (W : Set AllNumbers) (K : ℝ) : Prop :=
  StaysRight W fun u d V x => r.product u d V x = K

/-- C. Jarlskog's number of a mixing `V`, the imaginary part of `V₀₀ V₁₁ V₀₁* V₁₀*`. For masses that are all different
it is zero exactly if the mixing does not tell matter from antimatter (textbook). -/
private def oddMixing (V : Matrix (Fin 3) (Fin 3) ℂ) : ℝ := (V 0 0 * V 1 1 * star (V 0 1) * star (V 1 0)).im

/-- the value of the product -/
private noncomputable def Lift.value (r : PowerRule) (s : Lift) : ℝ := r.product (s.2.1 0) (s.2.1 1) s.mixing s.world

/-- its logarithm -/
private noncomputable def Lift.logValue (r : PowerRule) (s : Lift) : ℝ :=
  logSum r.up (s.2.1 0) + logSum r.down (s.2.1 1) + ∑ i, ∑ j, r.mixing i j * Real.log ‖s.mixing i j‖ +
    logSum r.leptons (s.2.1 2) + logSum r.strengths (s.2.1 3) + r.higgs * Real.log |s.2.2|

/-- a world in `W` with different masses, a mixing that tells matter from antimatter and positive strengths -/
private structure Lift.Regular (W : Set AllNumbers) (s : Lift) : Prop where
  world : s.world ∈ W
  up : Rising (s.2.1 0)
  down : Rising (s.2.1 1)
  mixing : ∀ i j, s.mixing i j ≠ 0
  odd : oddMixing s.mixing ≠ 0
  leptons : ∀ i, 0 < s.2.1 2 i
  strengths : ∀ i, 0 < s.2.1 3 i

private theorem mixing_continuous (i j : Fin 3) : Continuous fun s : Lift => s.mixing i j := by
  have h1 : ∀ n, Continuous fun s : Lift => s.turning n := fun n => by
    change Continuous fun s : Lift => s.1 n
    fun_prop
  exact ((h1 0).matrix_conjTranspose.matrix_mul (h1 1)).matrix_elem i j

private theorem odd_continuous : Continuous fun s : Lift => oddMixing s.mixing := by
  have h := mixing_continuous
  exact Complex.continuous_im.comp ((((h 0 0).mul (h 1 1)).mul (h 0 1).star).mul (h 1 0).star)

private theorem world_continuous : Continuous Lift.world := by
  have h1 : ∀ n, Continuous fun s : Lift => s.turning n := fun n => by
    change Continuous fun s : Lift => s.1 n
    fun_prop
  have h2 : ∀ n, Continuous fun s : Lift => diagonalMasses (s.2.1 n) := fun n => by
    unfold diagonalMasses
    exact Continuous.matrix_diagonal (by fun_prop)
  have h3 : ∀ n m k, Continuous fun s : Lift => s.turning n * diagonalMasses (s.2.1 m) * (s.turning k)ᴴ := fun n m k =>
    ((h1 n).matrix_mul (h2 m)).matrix_mul (h1 k).matrix_conjTranspose
  have h4 : Continuous fun s : Lift => tablePoint s.upTable s.downTable := (h3 0 0 2).prodMk (h3 1 1 3)
  have h5 : Continuous fun s : Lift => (s.2.1 2, s.2.1 3, s.2.2) := by fun_prop
  exact h4.prodMk h5

private theorem regular_near {W : Set AllNumbers} (hW : IsOpen W) {s₀ : Lift} (h : s₀.Regular W) :
    ∀ᶠ s in 𝓝 s₀, s.Regular W := by
  have h1 : ∀ n, Continuous fun s : Lift => s.2.1 n := fun n => by fun_prop
  have h2 : ∀ n i, Continuous fun s : Lift => s.2.1 n i := fun n i => by fun_prop
  filter_upwards [world_continuous.continuousAt.eventually_mem (hW.mem_nhds h.world),
    (h1 0).continuousAt.eventually_mem (rising_open.mem_nhds h.up),
    (h1 1).continuousAt.eventually_mem (rising_open.mem_nhds h.down),
    eventually_all.2 fun i => eventually_all.2 fun j =>
      (mixing_continuous i j).continuousAt.eventually_ne (h.mixing i j),
    odd_continuous.continuousAt.eventually_ne h.odd,
    eventually_all.2 fun i => (h2 2 i).continuousAt.eventually_const_lt (h.leptons i),
    eventually_all.2 fun i => (h2 3 i).continuousAt.eventually_const_lt (h.strengths i)] with s a1 a2 a3 a4 a5 a6 a7
    using ⟨a1, a2, a3, a4, a5, a6, a7⟩

/-- the logarithm of a product of powers of positive numbers -/
private theorem log_powers {n : Type*} [Fintype n] {v a : n → ℝ} (hv : ∀ i, 0 < v i) :
    0 < ∏ i, v i ^ a i ∧ Real.log (∏ i, v i ^ a i) = ∑ i, a i * Real.log (v i) := by
  refine ⟨Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hv i) _, ?_⟩
  rw [Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hv i) _).ne']
  exact Finset.sum_congr rfl fun i _ => Real.log_rpow (hv i) _

private theorem value_positive {W : Set AllNumbers} {s : Lift} (h : s.Regular W) (hl : s.2.2 ≠ 0) (r : PowerRule) :
    0 < s.value r := by
  have h1 := h.up.pos
  have h2 := h.down.pos
  have h3 : ∀ i j, 0 < ‖s.mixing i j‖ := fun i j => norm_pos_iff.2 (h.mixing i j)
  have h4 := h.leptons
  have h5 := h.strengths
  have h6 := abs_pos.2 hl
  refine mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ?_ ?_) ?_) ?_) ?_) (Real.rpow_pos_of_pos h6 _)
  · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (h1 i) _
  · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (h2 i) _
  · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (h3 i j) _
  · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (h4 i) _
  · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (h5 i) _

private theorem log_of_value {W : Set AllNumbers} {s : Lift} (h : s.Regular W) (hl : s.2.2 ≠ 0) (r : PowerRule) :
    Real.log (s.value r) = s.logValue r := by
  have h3 : ∀ i j, 0 < ‖s.mixing i j‖ := fun i j => norm_pos_iff.2 (h.mixing i j)
  have h6 := abs_pos.2 hl
  have single : ∀ {v a : Fin 3 → ℝ}, (∀ i, 0 < v i) → 0 < ∏ i, v i ^ a i ∧ Real.log (∏ i, v i ^ a i) = logSum a v :=
    fun hv => log_powers hv
  have double : 0 < ∏ i, ∏ j, ‖s.mixing i j‖ ^ r.mixing i j ∧ Real.log (∏ i, ∏ j, ‖s.mixing i j‖ ^ r.mixing i j) =
      ∑ i, ∑ j, r.mixing i j * Real.log ‖s.mixing i j‖ := by
    refine ⟨Finset.prod_pos fun i _ => (single (h3 i)).1, ?_⟩
    rw [Real.log_prod fun i _ => (single (h3 i)).1.ne']
    exact Finset.sum_congr rfl fun i _ => (single (h3 i)).2
  have a1 := single (a := r.up) h.up.pos
  have a2 := single (a := r.down) h.down.pos
  have a4 := single (a := r.leptons) h.leptons
  have a5 := single (a := r.strengths) h.strengths
  have a6 := Real.rpow_pos_of_pos h6 r.higgs
  change Real.log ((∏ i, s.2.1 0 i ^ r.up i) * (∏ i, s.2.1 1 i ^ r.down i) * (∏ i, ∏ j, ‖s.mixing i j‖ ^ r.mixing i j) *
    (∏ i, s.2.1 2 i ^ r.leptons i) * (∏ i, s.2.1 3 i ^ r.strengths i) * |s.2.2| ^ r.higgs) = _
  rw [Real.log_mul (mul_pos (mul_pos (mul_pos (mul_pos a1.1 a2.1) double.1) a4.1) a5.1).ne' a6.ne',
    Real.log_mul (mul_pos (mul_pos (mul_pos a1.1 a2.1) double.1) a4.1).ne' a5.1.ne',
    Real.log_mul (mul_pos (mul_pos a1.1 a2.1) double.1).ne' a4.1.ne', Real.log_mul (mul_pos a1.1 a2.1).ne' double.1.ne',
    Real.log_mul a1.1.ne' a2.1.ne', a1.2, a2.2, double.2, a4.2, a5.2, Real.log_rpow h6, Lift.logValue]

/-- the sum of the exponents of all masses -/
private def PowerRule.total (r : PowerRule) : ℝ := ∑ i, r.up i + ∑ i, r.down i + ∑ i, r.leptons i

private noncomputable def PowerRule.upPull (r : PowerRule) (V : Matrix (Fin 3) (Fin 3) ℂ) (k : Fin 3) : ℝ :=
  3 / 2 * (r.up k - ∑ j, ‖V k j‖ ^ 2 * r.down j) + 3 * r.total

private noncomputable def PowerRule.downPull (r : PowerRule) (V : Matrix (Fin 3) (Fin 3) ℂ) (l : Fin 3) : ℝ :=
  3 / 2 * (r.down l - ∑ i, ‖V i l‖ ^ 2 * r.up i) + 3 * r.total

private noncomputable def PowerRule.leptonPull (r : PowerRule) (k : Fin 3) : ℝ := 3 / 2 * r.leptons k + r.total

private noncomputable def PowerRule.strengthPull (r : PowerRule) : Fin 3 → ℝ :=
  ![41 / 10 * r.strengths 0 - (17 / 20 * ∑ i, r.up i + 1 / 4 * ∑ i, r.down i + 9 / 4 * ∑ i, r.leptons i),
    -(19 / 6) * r.strengths 1 - 9 / 4 * r.total, -7 * r.strengths 2 - 8 * (∑ i, r.up i + ∑ i, r.down i)]

private theorem pulls (r : PowerRule) (V : Matrix (Fin 3) (Fin 3) ℂ) : Weights r.up r.down r.leptons r.strengths
    (r.upPull V) (r.downPull V) r.leptonPull r.strengthPull fun i j => ‖V i j‖ ^ 2 :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩

/-- the change of the logarithm of the product -/
private noncomputable def Lift.rate (r : PowerRule) (s : Lift) : ℝ :=
  quarkRate (r.upPull s.mixing) (r.downPull s.mixing) (downWeights r.mixing s.mixing) (upWeights r.mixing s.mixing)
    (s.2.1 0) (s.2.1 1) + restRate r.leptonPull r.strengthPull (s.2.1 2) (s.2.1 3) + r.higgs * (s.higgsMove / s.2.2)

private theorem seen_diagonal (s : Lift) (i : Fin 3) :
    (s.seenByUp i i).re = ∑ l, ‖s.mixing i l‖ ^ 2 * s.2.1 1 l ^ 2 ∧
      (s.seenByDown i i).re = ∑ k, ‖s.mixing k i‖ ^ 2 * s.2.1 0 k ^ 2 := by
  have e : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  constructor
  · rw [seenByUp_entries, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_right_comm, e, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [seenByDown_entries, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_right_comm, mul_comm (star _), e, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem higgs_moves {s : ℝ → Lift} {t : ℝ} (h : HasDerivAt s (s t).change t) :
    HasDerivAt (fun x => (s x).2.2) (s t).higgsMove t :=
  part_changes (ContinuousLinearMap.snd ℝ _ _) (part_changes (ContinuousLinearMap.snd ℝ _ _) h)

/-- along a history the logarithm of the product changes by this rate -/
private theorem value_moves {W : Set AllNumbers} {s : ℝ → Lift} {t : ℝ} (h : HasDerivAt s (s t).change t)
    (reg : (s t).Regular W) (hl : (s t).2.2 ≠ 0) (r : PowerRule) :
    HasDerivAt (fun x => (s x).logValue r) ((s t).rate r) t := by
  have logs : ∀ {n : Fin 4} {a c : Fin 3 → ℝ}, (∀ i, 0 < (s t).2.1 n i) →
      (∀ i, (s t).change.2.1 n i = c i * (s t).2.1 n i) →
        HasDerivAt (fun x => logSum a ((s x).2.1 n)) (∑ i, a i * c i) t := by
    intro n a c pos hc
    refine HasDerivAt.fun_sum fun i _ => (((number_moves h n i).log (pos i).ne').const_mul (a i)).congr_deriv ?_
    rw [hc, mul_div_assoc, div_self (pos i).ne', mul_one]
  have d1 := logs (n := 0) (a := r.up) (c := fun i => 3 / 2 * ((s t).2.1 0 i ^ 2 -
    ∑ l, ‖(s t).mixing i l‖ ^ 2 * (s t).2.1 1 l ^ 2) + (s t).upCommon) reg.up.pos (fun i => by
      rw [← (seen_diagonal (s t) i).1]; rfl)
  have d2 := logs (n := 1) (a := r.down) (c := fun i => 3 / 2 * ((s t).2.1 1 i ^ 2 -
    ∑ k, ‖(s t).mixing k i‖ ^ 2 * (s t).2.1 0 k ^ 2) + (s t).downCommon) reg.down.pos (fun i => by
      rw [← (seen_diagonal (s t) i).2]; rfl)
  have d3 : HasDerivAt (fun x => ∑ i, ∑ j, r.mixing i j * Real.log ‖(s x).mixing i j‖)
      (∑ i, ∑ j, r.mixing i j * sizeMove (s t).mixing ((s t).2.1 0) ((s t).2.1 1) i j) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (size_moves h (reg.mixing i j)).const_mul _
  have d4 := logs (n := 2) (a := r.leptons) (c := fun i => 3 / 2 * (s t).2.1 2 i ^ 2 + ((s t).total -
    9 / 4 * (s t).2.1 3 0 ^ 2 - 9 / 4 * (s t).2.1 3 1 ^ 2)) reg.leptons (fun i => rfl)
  have d5 := logs (n := 3) (a := r.strengths) (c := fun i => ![41 / 10, -19 / 6, -7] i * (s t).2.1 3 i ^ 2)
    reg.strengths (fun i => by
      change ![41 / 10, -19 / 6, -7] i * (s t).2.1 3 i ^ 3 = _
      ring)
  have d6 : HasDerivAt (fun x => r.higgs * Real.log |(s x).2.2|) (r.higgs * ((s t).higgsMove / (s t).2.2)) t := by
    simp only [Real.log_abs]
    exact ((higgs_moves h).log hl).const_mul _
  refine (((((d1.fun_add d2).fun_add d3).fun_add d4).fun_add d5).fun_add d6).congr_deriv ?_
  rw [sizes_sorted, Lift.rate]
  have split : ∀ (α β : Fin 3 → ℝ) (C D : Fin 3 → Fin 3 → Fin 3 → ℝ) (u d : Fin 3 → ℝ), quarkRate α β C D u d =
      ∑ k, u k ^ 2 * α k + ∑ l, d l ^ 2 * β l + quarkRate 0 0 C D u d := fun α β C D u d => by
    simp only [quarkRate, tug, mul_add, Finset.sum_add_distrib, Pi.zero_apply, zero_add]
    ring
  rw [split (r.upPull _)]
  obtain ⟨X, hX⟩ : ∃ X, X = quarkRate 0 0 (downWeights r.mixing (s t).mixing) (upWeights r.mixing (s t).mixing)
    ((s t).2.1 0) ((s t).2.1 1) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = r.higgs * ((s t).higgsMove / (s t).2.2) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin 3 → Fin 3 → ℝ, ∀ i j, S i j = ‖(s t).mixing i j‖ ^ 2 := ⟨_, fun _ _ => rfl⟩
  rw [← hX, ← hY]
  simp only [restRate, PowerRule.upPull, PowerRule.downPull, PowerRule.leptonPull, PowerRule.strengthPull,
    PowerRule.total, Lift.upCommon, Lift.downCommon, Lift.total, ← hS, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- a regular world with unitary turnings that obeys a rule, whatever the rule looks like -/
private structure Lift.Obeys (P : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℂ → AllNumbers → Prop)
    (W : Set AllNumbers) (s : Lift) : Prop where
  regular : s.Regular W
  turns : s.Turns
  holds : P (s.2.1 0) (s.2.1 1) s.mixing s.world

/-- A history through such a world: if the rule is right at every energy, the worlds obey it for a while. -/
private theorem obeying_history {W : Set AllNumbers} (hW : IsOpen W)
    {P : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℂ → AllNumbers → Prop} (right : StaysRight W P) {s₀ : Lift}
    (h : s₀.Obeys P W) :
    ∃ s : ℝ → Lift, s 0 = s₀ ∧ HasDerivAt s (s 0).change 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), (s t).Obeys P W := by
  obtain ⟨s, h0, ε, hε, hs⟩ := lift_history h.regular.up h.regular.down h.turns
  have zero : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε⟩
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), (s t).Regular W :=
    (hs 0 zero).1.continuousAt.eventually (by rw [h0]; exact regular_near hW h.regular)
  obtain ⟨δ, hδ, near⟩ := Metric.eventually_nhds_iff.1 h1
  have small : ∀ t ∈ Set.Ioo (-min ε δ) (min ε δ), t ∈ Set.Ioo (-ε) ε ∧ (s t).Regular W := fun t ht =>
    ⟨⟨by linarith [ht.1, min_le_left ε δ], by linarith [ht.2, min_le_left ε δ]⟩, near (by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [ht.1, min_le_right ε δ], by linarith [ht.2, min_le_right ε δ]⟩)⟩
  have zero' : (0 : ℝ) ∈ Set.Ioo (-min ε δ) (min ε δ) := ⟨neg_lt_zero.2 (lt_min hε hδ), lt_min hε hδ⟩
  have h2 := right (fun t => (s t).world) (fun t => (s t).2.1 0) (fun t => (s t).2.1 1) (fun t => (s t).mixing) _ _
    (fun t ht => by
      obtain ⟨a1, a2⟩ := small t ht
      obtain ⟨b1, b2⟩ := hs t a1
      exact ⟨a2.world, lift_runs b1 b2 a2.up a2.down, a2.up, a2.down, _, _, _, _, b2 0, b2 1, b2 2, b2 3, rfl, rfl,
        rfl⟩)
    0 zero' (by rw [h0]; exact h.holds)
  refine ⟨s, h0, (hs 0 zero).1, ?_⟩
  filter_upwards [Ioo_mem_nhds zero'.1 zero'.2] with t ht
  exact ⟨(small t ht).2, (hs t (small t ht).1).2, h2 t ht⟩

/-- **The equation at one moment.** If a rule that is right at every energy fixes a product of powers, then the rate of
this product vanishes in every regular world that obeys the rule. -/
private theorem rate_vanishes {W : Set AllNumbers} (hW : IsOpen W)
    {P : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℂ → AllNumbers → Prop} (right : StaysRight W P)
    {r : PowerRule} {K : ℝ} (fixes : ∀ s : Lift, s.Obeys P W → s.value r = K) {s₀ : Lift} (h : s₀.Obeys P W)
    (hl : s₀.2.2 ≠ 0) : s₀.rate r = 0 := by
  obtain ⟨s, h0, hs, near⟩ := obeying_history hW right h
  have h1 := value_moves hs (by rw [h0]; exact h.regular) (by rw [h0]; exact hl) r
  have h2 : HasDerivAt (fun x => (s x).logValue r) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (Real.log K)).congr_of_eventuallyEq (by
      filter_upwards [near, (higgs_moves hs).continuousAt.eventually_ne (by rw [h0]; exact hl)] with t ht ht'
      rw [← log_of_value ht.regular ht', fixes _ ht])
  have h3 := h1.unique h2
  rwa [h0] at h3

/-- the same turnings with other masses and strengths -/
private def Lift.put (s : Lift) (z : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) : Lift :=
  (s.1, ![z.1, z.2.1, z.2.2.1, z.2.2.2], s.2.2)

/-- the masses and strengths -/
private def Lift.numbers (s : Lift) : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (s.2.1 0, s.2.1 1, s.2.1 2, s.2.1 3)

private theorem put_numbers (s : Lift) : s.put s.numbers = s :=
  Prod.ext rfl (Prod.ext (funext fun n => by fin_cases n <;> rfl) rfl)

private theorem put_continuous (s : Lift) : Continuous s.put := by
  have h : Continuous fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      (![z.1, z.2.1, z.2.2.1, z.2.2.2] : Fin 4 → Fin 3 → ℝ) := by
    refine continuous_pi fun n => ?_
    fin_cases n
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_fst.comp (continuous_snd.comp continuous_snd)
    · exact continuous_snd.comp (continuous_snd.comp continuous_snd)
  exact continuous_const.prodMk (h.prodMk continuous_const)

/-- the weighted sum of the logarithms of masses and strengths -/
private noncomputable def PowerRule.sizes (r : PowerRule) (z : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ℝ := logSum r.up z.1 + logSum r.down z.2.1 + logSum r.leptons z.2.2.1 + logSum r.strengths z.2.2.2

/-- other masses and strengths near by with the same weighted sum of logarithms obey the rule as well -/
private theorem rule_near {W : Set AllNumbers} (hW : IsOpen W) {r : PowerRule} {K : ℝ} {s : Lift} (reg : s.Regular W)
    (hl : s.2.2 ≠ 0) (rule : s.value r = K) :
    ∀ᶠ z in 𝓝 s.numbers, (s.put z).Regular W ∧ (r.sizes z = r.sizes s.numbers → (s.put z).value r = K) := by
  have h1 : ∀ᶠ z in 𝓝 s.numbers, (s.put z).Regular W :=
    (put_continuous s).continuousAt.eventually (by rw [put_numbers]; exact regular_near hW reg)
  filter_upwards [h1] with z hz
  refine ⟨hz, fun h2 => ?_⟩
  have h3 : (s.put z).logValue r = s.logValue r := by
    have e1 : (s.put z).logValue r = r.sizes z + ∑ i, ∑ j, r.mixing i j * Real.log ‖s.mixing i j‖ +
        r.higgs * Real.log |s.2.2| := by
      change logSum r.up z.1 + logSum r.down z.2.1 + ∑ i, ∑ j, r.mixing i j * Real.log ‖s.mixing i j‖ +
        logSum r.leptons z.2.2.1 + logSum r.strengths z.2.2.2 + r.higgs * Real.log |s.2.2| = _
      rw [PowerRule.sizes]
      ring
    rw [e1, h2, Lift.logValue, PowerRule.sizes, Lift.numbers]
    ring
  have hl' : (s.put z).2.2 ≠ 0 := hl
  rw [← log_of_value hz hl', ← log_of_value reg hl] at h3
  rw [← rule]
  exact Real.log_injOn_pos (value_positive hz hl' r) (value_positive reg hl r) h3

private theorem rate_near {W : Set AllNumbers} (hW : IsOpen W) {r : PowerRule} {K : ℝ}
    (right : r.RightAtEveryEnergy W K) {s : Lift} (reg : s.Regular W) (hl : s.2.2 ≠ 0) (turns : s.Turns)
    (rule : s.value r = K) : ∀ᶠ z in 𝓝 s.numbers, r.sizes z = r.sizes s.numbers → (s.put z).rate r = 0 := by
  filter_upwards [rule_near hW reg hl rule] with z hz h1
  exact rate_vanishes hW right (fun _ h => h.holds) ⟨hz.1, fun n => turns n, hz.2 h1⟩ hl

/-- the Higgs field's own number has no exponent -/
private theorem no_higgs {W : Set AllNumbers} (hW : IsOpen W) {r : PowerRule} {K : ℝ}
    (right : r.RightAtEveryEnergy W K) {s : Lift} (reg : s.Regular W) (hl : s.2.2 ≠ 0) (turns : s.Turns)
    (rule : s.value r = K) : r.higgs = 0 := by
  by_contra hh
  obtain ⟨v, hv, hc⟩ : ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ ∑ i, r.leptons i * v i = 0 := by
    by_cases h0 : r.leptons 0 = 0
    · exact ⟨Pi.single 0 1, by simp, by simp [Fin.sum_univ_three, h0]⟩
    · refine ⟨![r.leptons 1, -r.leptons 0, 0], fun h1 => h0 ?_, ?_⟩
      · have h2 := congrFun h1 1
        simpa using h2
      · rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
  obtain ⟨k₀, hk₀⟩ := Finite.exists_max fun k => |v k|
  have v0 : v k₀ ≠ 0 := fun h0 => hv (funext fun k => by
    have h1 := hk₀ k
    simp only [h0, abs_zero] at h1
    exact abs_nonpos_iff.1 h1)
  obtain ⟨y, hy⟩ : ∃ y, y = s.2.1 2 := ⟨_, rfl⟩
  have yp : ∀ i, 0 < y i := fun i => by rw [hy]; exact reg.leptons i
  have moved : Tendsto (fun t : ℝ => ((s.2.1 0, s.2.1 1, fun i => y i * Real.exp (v i * t / 2), s.2.1 3) :
      (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ))) (𝓝 0) (𝓝 s.numbers) := by
    have h5 : ContinuousAt (fun t : ℝ => ((s.2.1 0, s.2.1 1, fun i => y i * Real.exp (v i * t / 2), s.2.1 3) :
      (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ))) 0 := by fun_prop
    simp only [ContinuousAt, mul_zero, zero_div, Real.exp_zero, mul_one] at h5
    rw [hy] at h5 ⊢
    exact h5
  have base := rate_vanishes hW right (fun _ h => h.holds) ⟨reg, turns, rule⟩ hl
  have h1 := speeds_separate (ι := Fin 3 ⊕ (Fin 3 ⊕ Unit))
    (A := Sum.elim (fun k => y k ^ 2 * (r.leptonPull k + 4 * r.higgs)) (Sum.elim
      (fun k => -(4 * r.higgs / s.2.2) * y k ^ 4) fun _ =>
        (4 * r.higgs / s.2.2) * ∑ k, y k ^ 4 - ∑ k, y k ^ 2 * (r.leptonPull k + 4 * r.higgs)))
    (x := Sum.elim v (Sum.elim (fun k => 2 * v k) fun _ => 0)) (by
      filter_upwards [moved.eventually (rate_near hW right reg hl turns rule)] with t ht
      have h2 := ht (by
        simp only [PowerRule.sizes, Lift.numbers]
        rw [logSum_moved yp, hy]
        have : ∑ i, r.leptons i * (v i * t / 2) = (∑ i, r.leptons i * v i) * (t / 2) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this, hc, zero_mul, add_zero])
      have sq : ∀ i, Real.exp (v i * t / 2) ^ 2 = Real.exp (v i * t) := fun i => by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have fo : ∀ i, Real.exp (v i * t / 2) ^ 4 = Real.exp (2 * v i * t) := fun i => by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have h3 : (s.put (s.2.1 0, s.2.1 1, fun i => y i * Real.exp (v i * t / 2), s.2.1 3)).rate r - s.rate r =
          ∑ k, y k ^ 2 * (r.leptonPull k + 4 * r.higgs) * Real.exp (v k * t) +
            (∑ k, -(4 * r.higgs / s.2.2) * y k ^ 4 * Real.exp (2 * v k * t) +
              ((4 * r.higgs / s.2.2) * ∑ k, y k ^ 4 - ∑ k, y k ^ 2 * (r.leptonPull k + 4 * r.higgs))) := by
        have e1 : (s.put (s.2.1 0, s.2.1 1, fun i => y i * Real.exp (v i * t / 2), s.2.1 3)).rate r =
            quarkRate (r.upPull s.mixing) (r.downPull s.mixing) (downWeights r.mixing s.mixing)
              (upWeights r.mixing s.mixing) (s.2.1 0) (s.2.1 1) +
            (∑ k, (y k * Real.exp (v k * t / 2)) ^ 2 * r.leptonPull k + ∑ l, s.2.1 3 l ^ 2 * r.strengthPull l) +
            r.higgs * ((12 * s.2.2 ^ 2 - (9 / 5 * s.2.1 3 0 ^ 2 + 9 * s.2.1 3 1 ^ 2) * s.2.2 +
              27 / 100 * s.2.1 3 0 ^ 4 + 9 / 10 * s.2.1 3 0 ^ 2 * s.2.1 3 1 ^ 2 + 9 / 4 * s.2.1 3 1 ^ 4 +
              4 * (3 * ∑ i, s.2.1 0 i ^ 2 + 3 * ∑ i, s.2.1 1 i ^ 2 + ∑ i, (y i * Real.exp (v i * t / 2)) ^ 2) * s.2.2 -
              4 * (3 * ∑ i, s.2.1 0 i ^ 4 + 3 * ∑ i, s.2.1 1 i ^ 4 + ∑ i, (y i * Real.exp (v i * t / 2)) ^ 4)) /
                s.2.2) := rfl
        rw [e1, Lift.rate, restRate, Lift.higgsMove, Lift.total, Lift.fourth, ← hy]
        simp only [mul_pow, sq, fo, Fin.sum_univ_three]
        field_simp
        ring
      rw [h2, base, sub_zero] at h3
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, zero_mul,
        Real.exp_zero, mul_one]
      exact h3.symm) (2 * v k₀)
  have pos : 0 < |v k₀| := abs_pos.2 v0
  have none : ∀ k, v k ≠ 2 * v k₀ := fun k h2 => by
    have h3 := hk₀ k
    rw [h2, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h3
    linarith
  have h2 : -(4 * r.higgs / s.2.2) * ∑ k, (if 2 * v k = 2 * v k₀ then y k ^ 4 else 0) = 0 := by
    have h3 : ∑ k, (if v k = 2 * v k₀ then y k ^ 2 * (r.leptonPull k + 4 * r.higgs) else 0) +
        (∑ k, (if 2 * v k = 2 * v k₀ then -(4 * r.higgs / s.2.2) * y k ^ 4 else 0) + (if (0 : ℝ) = 2 * v k₀ then
          (4 * r.higgs / s.2.2) * ∑ k, y k ^ 4 - ∑ k, y k ^ 2 * (r.leptonPull k + 4 * r.higgs) else 0)) = 0 := by
      refine Eq.trans ?_ h1
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.univ_unique (α := Unit), Finset.sum_singleton]
      rfl
    rw [Finset.sum_eq_zero fun k _ => ite_eq_right (none k), ite_eq_right (mul_ne_zero two_ne_zero v0).symm, zero_add,
      add_zero] at h3
    refine Eq.trans ?_ h3
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_ite, mul_zero]
  have h3 : 0 < ∑ k, (if 2 * v k = 2 * v k₀ then y k ^ 4 else 0) :=
    Finset.sum_pos' (fun k _ => by split_ifs <;> [exact (pow_pos (yp k) 4).le; exact le_rfl])
      ⟨k₀, Finset.mem_univ k₀, by rw [ite_eq_left rfl]; exact pow_pos (yp k₀) 4⟩
  refine mul_ne_zero (neg_ne_zero.2 (div_ne_zero (mul_ne_zero four_ne_zero hh) hl)) h3.ne' h2

/-- also where this number is zero, it has no exponent -/
private theorem no_higgs_at_zero {W : Set AllNumbers} (hW : IsOpen W) {r : PowerRule} {K : ℝ}
    (right : r.RightAtEveryEnergy W K) {s : Lift} (reg : s.Regular W) (hl : s.2.2 = 0) (turns : s.Turns)
    (rule : s.value r = K) : r.higgs = 0 := by
  by_contra hh
  have flat : ∀ s' : Lift, s'.2.2 = 0 → s'.value r = 0 := fun s' h0 => by
    change _ * |s'.2.2| ^ r.higgs = 0
    rw [h0, abs_zero, Real.zero_rpow hh, mul_zero]
  have K0 : K = 0 := rule.symm.trans (flat s hl)
  have rest : ∀ s' : Lift, s'.Regular W → s'.Turns → s'.2.2 = 0 → s'.higgsMove = 0 := by
    intro s' reg' turns' h0
    obtain ⟨p, p0, hp, near⟩ := obeying_history hW right ⟨reg', turns', (flat s' h0).trans K0.symm⟩
    have h1 := higgs_moves hp
    have h2 : HasDerivAt (fun x => (p x).2.2) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [near] with t ht
        by_contra h3
        have h4 := value_positive ht.regular h3 r
        rw [show (p t).value r = K from ht.holds, K0] at h4
        exact lt_irrefl _ h4)
    have h3 := h1.unique h2
    rwa [p0] at h3
  have moved : Tendsto (fun c : ℝ => ((s.2.1 0, s.2.1 1, fun i => s.2.1 2 i * c, s.2.1 3) :
      (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ))) (𝓝 1) (𝓝 s.numbers) := by
    have h5 : ContinuousAt (fun c : ℝ => ((s.2.1 0, s.2.1 1, fun i => s.2.1 2 i * c, s.2.1 3) :
      (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ))) 1 := by fun_prop
    simp only [ContinuousAt, mul_one] at h5
    exact h5
  have near : ∀ᶠ z in 𝓝 s.numbers, (s.put z).Regular W :=
    (put_continuous s).continuousAt.eventually (by rw [put_numbers]; exact regular_near hW reg)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ c : ℝ, (s.put (s.2.1 0, s.2.1 1, fun i => s.2.1 2 i * c, s.2.1 3)).higgsMove =
      A + -4 * (∑ i, s.2.1 2 i ^ 4) * c ^ 4 := by
    refine ⟨27 / 100 * s.2.1 3 0 ^ 4 + 9 / 10 * s.2.1 3 0 ^ 2 * s.2.1 3 1 ^ 2 + 9 / 4 * s.2.1 3 1 ^ 4 -
      4 * (3 * ∑ i, s.2.1 0 i ^ 4 + 3 * ∑ i, s.2.1 1 i ^ 4), fun c => ?_⟩
    change 12 * s.2.2 ^ 2 - (9 / 5 * s.2.1 3 0 ^ 2 + 9 * s.2.1 3 1 ^ 2) * s.2.2 + 27 / 100 * s.2.1 3 0 ^ 4 +
      9 / 10 * s.2.1 3 0 ^ 2 * s.2.1 3 1 ^ 2 + 9 / 4 * s.2.1 3 1 ^ 4 + 4 * _ * s.2.2 -
      4 * (3 * ∑ i, s.2.1 0 i ^ 4 + 3 * ∑ i, s.2.1 1 i ^ 4 + ∑ i, (s.2.1 2 i * c) ^ 4) = _
    rw [hl]
    simp only [mul_pow, ← Finset.sum_mul]
    ring
  have h1 : HasDerivAt (fun c : ℝ => A + -4 * (∑ i, s.2.1 2 i ^ 4) * c ^ 4) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [moved.eventually near] with c hc
      rw [← hA]
      exact rest _ hc (fun n => turns n) hl)
  have h2 := h1.unique (((hasDerivAt_pow 4 (1 : ℝ)).const_mul _).const_add A)
  have h3 : 0 < ∑ i, s.2.1 2 i ^ 4 := Finset.sum_pos (fun i _ => pow_pos (reg.leptons i) 4) Finset.univ_nonempty
  norm_num at h2
  exact h3.ne' h2

/-- rows and columns of the sizes of a mixing add up to one -/
private theorem sizes_add_up {V : Matrix (Fin 3) (Fin 3) ℂ} (h1 : V * Vᴴ = 1) :
    (∀ i, ∑ j, ‖V i j‖ ^ 2 = 1) ∧ ∀ j, ∑ i, ‖V i j‖ ^ 2 = 1 := by
  have h2 : Vᴴ * V = 1 := mul_eq_one_comm.1 h1
  have e : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  constructor
  · intro i
    have h3 := congrArg Complex.re (congrFun (congrFun h1 i) i)
    rw [mul_apply, one_apply_eq, Complex.re_sum, Complex.one_re] at h3
    rw [← h3]
    exact Finset.sum_congr rfl fun j _ => by rw [e, conjTranspose_apply]
  · intro j
    have h3 := congrArg Complex.re (congrFun (congrFun h2 j) j)
    rw [mul_apply, one_apply_eq, Complex.re_sum, Complex.one_re] at h3
    rw [← h3]
    exact Finset.sum_congr rfl fun i _ => by rw [e, conjTranspose_apply, mul_comm]

/-- masses and strengths have no exponents -/
private theorem no_masses {W : Set AllNumbers} (hW : IsOpen W) {r : PowerRule} {K : ℝ}
    (right : r.RightAtEveryEnergy W K) {s : Lift} (reg : s.Regular W) (hl : s.2.2 ≠ 0) (turns : s.Turns)
    (rule : s.value r = K) (different : Function.Injective (s.2.1 2))
    (apart : 19 / 6 * s.2.1 3 1 ^ 2 ≠ 7 * s.2.1 3 2 ^ 2) :
    r.up = 0 ∧ r.down = 0 ∧ r.leptons = 0 ∧ r.strengths = 0 := by
  have h0 := no_higgs hW right reg hl turns rule
  have hV := (mixing_unitary turns).1
  refine exponents_vanish (pulls r s.mixing) (fun i j => pow_pos (norm_pos_iff.2 (reg.mixing i j)) 2)
    (sizes_add_up hV).1 (sizes_add_up hV).2 (loops_cancel hV r.mixing).1 (loops_cancel hV r.mixing).2 reg.up reg.down
    reg.leptons reg.strengths different apart ?_
  filter_upwards [rate_near hW right reg hl turns rule] with z hz h1
  have h2 := hz h1
  rw [Lift.rate, h0, zero_mul, add_zero] at h2
  exact h2

private theorem no_balance {A B D x y : ℝ} (h : A * D - B ^ 2 ≠ 0) (h1 : x * A + y * B = 0) (h2 : x * B + y * D = 0) :
    x = 0 ∧ y = 0 :=
  ⟨(mul_eq_zero.1 (show x * (A * D - B ^ 2) = 0 by linear_combination D * h1 - B * h2)).resolve_right h,
    (mul_eq_zero.1 (show y * (A * D - B ^ 2) = 0 by linear_combination A * h2 - B * h1)).resolve_right h⟩

/-- if the mixing tells matter from antimatter, the triangle of every two rows has an area -/
private theorem triangles_open {V : Matrix (Fin 3) (Fin 3) ℂ} (h1 : V * Vᴴ = 1) (odd : oddMixing V ≠ 0) {i k : Fin 3}
    (hik : i ≠ k) : (star (V i 0) * V k 0 * star (star (V i 1) * V k 1)).im ≠ 0 := by
  obtain ⟨E, hE⟩ : ∃ E : Fin 3 → Fin 3 → ℝ, ∀ i k, E i k = (star (V i 0) * V k 0 * star (star (V i 1) * V k 1)).im :=
    ⟨_, fun _ _ => rfl⟩
  have anti : ∀ i k, E k i = -E i k := fun i k => by
    rw [hE, hE]
    simp only [Complex.mul_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, map_mul,
      Complex.conj_conj]
    ring
  have sum : ∀ i, E i 0 + E i 1 + E i 2 = 0 := fun i => by
    have h2 := congrFun (congrFun (mul_eq_one_comm.1 h1 : Vᴴ * V = 1) 1) 0
    rw [mul_apply, one_apply_ne (by decide)] at h2
    have h3 : ∑ k, E i k = 0 := by
      have h4 : ∀ k, E i k = (star (V i 0) * V i 1 * (Vᴴ 1 k * V k 0)).im := fun k => by
        rw [hE, conjTranspose_apply, star_mul', star_star]
        congr 1
        ring
      simp only [h4]
      rw [← Complex.im_sum, ← Finset.mul_sum, h2, mul_zero, Complex.zero_im]
    rwa [Fin.sum_univ_three] at h3
  have first : E 0 1 = -oddMixing V := by
    rw [hE, oddMixing]
    simp only [Complex.mul_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, map_mul,
      Complex.conj_conj]
    ring
  have n01 : E 0 1 ≠ 0 := by rw [first]; exact neg_ne_zero.2 odd
  have s0 := sum 0
  have s1 := sum 1
  have a00 := anti 0 0
  have a11 := anti 1 1
  have a01 := anti 0 1
  have a02 := anti 0 2
  have a12 := anti 1 2
  rw [← hE]
  fin_cases i <;> fin_cases k <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hik ⊢
  · exact absurd rfl hik
  · exact n01
  · exact fun h => n01 (by linarith)
  · exact fun h => n01 (by linarith)
  · exact absurd rfl hik
  · exact fun h => n01 (by linarith)
  · exact fun h => n01 (by linarith)
  · exact fun h => n01 (by linarith)
  · exact absurd rfl hik

private theorem triangle_closes {V : Matrix (Fin 3) (Fin 3) ℂ} (h1 : V * Vᴴ = 1) {i k : Fin 3} (hik : i ≠ k) :
    star (V i 0) * V k 0 + star (V i 1) * V k 1 + star (V i 2) * V k 2 = 0 := by
  have h2 := congrFun (congrFun h1 k) i
  rw [mul_apply, one_apply_ne hik.symm, Fin.sum_univ_three] at h2
  simp only [conjTranspose_apply] at h2
  linear_combination h2

/-- if the mixing tells matter from antimatter, none of its entries is zero -/
private theorem entries_nonzero {V : Matrix (Fin 3) (Fin 3) ℂ} (h1 : V * Vᴴ = 1) (odd : oddMixing V ≠ 0) (i j : Fin 3) :
    V i j ≠ 0 := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, k ≠ i := exists_ne i
  have h2 := triangles_open h1 odd hk.symm
  have h3 := triangle_closes h1 hk.symm
  intro h0
  fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at h0
  · exact h2 (by rw [h0, star_zero, zero_mul, zero_mul, Complex.zero_im])
  · exact h2 (by rw [h0, star_zero, zero_mul, star_zero, mul_zero, Complex.zero_im])
  · rw [h0, star_zero, zero_mul, add_zero] at h3
    refine h2 ?_
    rw [eq_neg_of_add_eq_zero_left h3, neg_mul, Complex.star_def, Complex.mul_conj, Complex.neg_im, Complex.ofReal_im,
      neg_zero]

/-- If the sizes of the mixing, weighted with fixed numbers, do not change for any masses near by, the weights are such
that two rows differ by the same amount in each column. -/
private theorem rows_differ_evenly {V : Matrix (Fin 3) (Fin 3) ℂ} (h1 : V * Vᴴ = 1) (odd : oddMixing V ≠ 0)
    {u d : Fin 3 → ℝ} (hu : Rising u) (hd : Rising d) {w : Fin 3 → Fin 3 → ℝ}
    (h : ∀ᶠ z in 𝓝 (u, d), ∑ i, ∑ j, w i j * sizeMove V z.1 z.2 i j = 0) {i k : Fin 3} (hik : i ≠ k) (j j' : Fin 3) :
    w i j / ‖V i j‖ ^ 2 - w k j / ‖V k j‖ ^ 2 = w i j' / ‖V i j'‖ ^ 2 - w k j' / ‖V k j'‖ ^ 2 := by
  simp only [sizes_sorted] at h
  have h2 := (both_free hu hd h).2.2.2
  obtain ⟨f, hf⟩ : ∃ f : Fin 3 → ℝ, ∀ j, f j = w i j / ‖V i j‖ ^ 2 - w k j / ‖V k j‖ ^ 2 := ⟨_, fun _ => rfl⟩
  have swap : ∀ j l, loopOf V k j i l = loopOf V i j k l := fun j l => by
    simp only [loopOf, Complex.mul_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have h3 : ∀ l, ∑ j, f j * loopOf V i j k l = 0 := fun l => by
    have h4 := h2 l i k
    simp only [upWeights, swap] at h4
    have h5 := mul_left_cancel₀ (by norm_num : (-(3 / 2) : ℝ) ≠ 0) h4
    simp only [hf, sub_mul, Finset.sum_sub_distrib]
    linarith
  obtain ⟨a, ha⟩ : ∃ a : Fin 3 → ℝ, ∀ j, a j = (star (V i j) * V k j).re := ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin 3 → ℝ, ∀ j, b j = (star (V i j) * V k j).im := ⟨_, fun _ => rfl⟩
  have loops : ∀ j l, loopOf V i j k l = a j * a l + b j * b l := fun j l => by
    rw [ha, ha, hb, hb]
    simp only [loopOf, Complex.mul_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have closed := triangle_closes h1 hik
  have sa : a 0 + a 1 + a 2 = 0 := by
    rw [ha, ha, ha, ← Complex.add_re, ← Complex.add_re, closed, Complex.zero_re]
  have sb : b 0 + b 1 + b 2 = 0 := by
    rw [hb, hb, hb, ← Complex.add_im, ← Complex.add_im, closed, Complex.zero_im]
  have area : b 0 * a 1 - a 0 * b 1 ≠ 0 := by
    have h4 : (star (V i 0) * V k 0 * star (star (V i 1) * V k 1)).im = b 0 * a 1 - a 0 * b 1 := by
      have h5 : ∀ p q : ℂ, (p * star q).im = p.im * q.re - p.re * q.im := fun p q => by
        rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      rw [h5, ← ha, ← ha, ← hb, ← hb]
    rw [← h4]
    exact triangles_open h1 odd hik
  have l0 := h3 0
  have l1 := h3 1
  simp only [loops, Fin.sum_univ_three] at l0 l1
  have a2 : a 2 = -(a 0 + a 1) := by linarith
  have b2 : b 2 = -(b 0 + b 1) := by linarith
  rw [a2, b2] at l0 l1
  obtain ⟨e0, e1⟩ := no_balance (A := a 0 * a 0 + b 0 * b 0) (B := a 1 * a 0 + b 1 * b 0) (D := a 1 * a 1 + b 1 * b 1)
    (x := f 0 - f 2) (y := f 1 - f 2) (by
      have h4 := pow_ne_zero 2 area
      intro h5
      exact h4 (by linear_combination h5)) (by linear_combination l0) (by linear_combination l1)
  have all : ∀ j, f j = f 2 := fun j => by
    fin_cases j
    · exact sub_eq_zero.1 e0
    · exact sub_eq_zero.1 e1
    · rfl
  rw [← hf, ← hf, all j, all j']

/-- The product names only the sizes of the entries of the mixing: all other exponents are zero. -/
def PowerRule.OnlyMixing (r : PowerRule) : Prop :=
  r.up = 0 ∧ r.down = 0 ∧ r.leptons = 0 ∧ r.strengths = 0 ∧ r.higgs = 0

private theorem only_mixing_product {r : PowerRule} (h : r.OnlyMixing) (u d : Fin 3 → ℝ)
    (V : Matrix (Fin 3) (Fin 3) ℂ) (x : AllNumbers) : r.product u d V x = ∏ i, ∏ j, ‖V i j‖ ^ r.mixing i j := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [PowerRule.product, h1, h2, h3, h4, h5, Pi.zero_apply, Real.rpow_zero, Finset.prod_const_one, one_mul,
    mul_one]

private theorem only_mixing_rate {r : PowerRule} (h : r.OnlyMixing) (s : Lift) :
    s.rate r = ∑ i, ∑ j, r.mixing i j * sizeMove s.mixing (s.2.1 0) (s.2.1 1) i j := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have t : r.total = 0 := by
    simp only [PowerRule.total, h1, h2, h3, Pi.zero_apply, Finset.sum_const_zero, add_zero]
  have e1 : r.upPull s.mixing = 0 := by
    funext k
    simp only [PowerRule.upPull, h1, h2, t, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_self, add_zero]
  have e2 : r.downPull s.mixing = 0 := by
    funext k
    simp only [PowerRule.downPull, h1, h2, t, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_self, add_zero]
  have e3 : ∀ k, r.leptonPull k = 0 := fun k => by
    simp only [PowerRule.leptonPull, h3, t, Pi.zero_apply, mul_zero, add_zero]
  have e4 : ∀ k, r.strengthPull k = 0 := fun k => by
    fin_cases k <;> simp [PowerRule.strengthPull, h1, h2, h3, h4, t]
  rw [Lift.rate, e1, e2, h5, zero_mul, add_zero, sizes_sorted, restRate]
  simp only [e3, e4, mul_zero, Finset.sum_const_zero, add_zero]

/-- a rule about the mixing alone holds for all masses and strengths near by -/
private theorem put_obeys {W : Set AllNumbers} (hW : IsOpen W) {Q : Matrix (Fin 3) (Fin 3) ℂ → Prop} {s : Lift}
    (h : s.Obeys (fun _ _ V _ => Q V) W) : ∀ᶠ z in 𝓝 s.numbers, (s.put z).Obeys (fun _ _ V _ => Q V) W := by
  have h1 : ∀ᶠ z in 𝓝 s.numbers, (s.put z).Regular W :=
    (put_continuous s).continuousAt.eventually (by rw [put_numbers]; exact regular_near hW h.regular)
  exact h1.mono fun z hz => ⟨hz, fun n => h.turns n, h.holds⟩

/-- If such a rule fixes a product, two rows of the weights differ by the same amount in each column. -/
private theorem rows_even_in_worlds {W : Set AllNumbers} (hW : IsOpen W) {Q : Matrix (Fin 3) (Fin 3) ℂ → Prop}
    (right : StaysRight W fun _ _ V _ => Q V) {r : PowerRule} {K : ℝ} (only : r.OnlyMixing)
    (fixes : ∀ s : Lift, s.Obeys (fun _ _ V _ => Q V) W → s.value r = K) {s : Lift}
    (h : s.Obeys (fun _ _ V _ => Q V) W) (hl : s.2.2 ≠ 0) {i k : Fin 3} (hik : i ≠ k) (j j' : Fin 3) :
    r.mixing i j / ‖s.mixing i j‖ ^ 2 - r.mixing k j / ‖s.mixing k j‖ ^ 2 =
      r.mixing i j' / ‖s.mixing i j'‖ ^ 2 - r.mixing k j' / ‖s.mixing k j'‖ ^ 2 := by
  refine rows_differ_evenly (mixing_unitary h.turns).1 h.regular.odd h.regular.up h.regular.down ?_ hik j j'
  have h1 : Tendsto (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => (z.1, z.2, s.2.1 2, s.2.1 3)) (𝓝 (s.2.1 0, s.2.1 1))
      (𝓝 s.numbers) :=
    (continuous_fst.tendsto _).prodMk_nhds ((continuous_snd.tendsto _).prodMk_nhds tendsto_const_nhds)
  filter_upwards [h1.eventually (put_obeys hW h)] with z hz
  have h2 := rate_vanishes hW right fixes hz hl
  rw [only_mixing_rate only] at h2
  exact h2

/-- the four corners of a table, two with a plus sign and two with a minus sign -/
private def corners (i k j j' a b : Fin 3) : ℝ :=
  ((if a = i then 1 else 0) - (if a = k then 1 else 0)) * ((if b = j then 1 else 0) - (if b = j' then 1 else 0))

private theorem corners_sum (F : Fin 3 → Fin 3 → ℝ) (i k j j' : Fin 3) :
    ∑ a, ∑ b, corners i k j j' a b * F a b = F i j - F i j' - (F k j - F k j') := by
  simp only [corners, sub_mul, mul_sub, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- **A rule about the mixing alone fixes no product of powers of the sizes of the mixing.** -/
private theorem no_mixing {W : Set AllNumbers} (hW : IsOpen W) {Q : Matrix (Fin 3) (Fin 3) ℂ → Prop}
    (right : StaysRight W fun _ _ V _ => Q V) {r : PowerRule} {K : ℝ} (only : r.OnlyMixing)
    (fixes : ∀ s : Lift, s.Obeys (fun _ _ V _ => Q V) W → s.value r = K) {s₀ : Lift}
    (h₀ : s₀.Obeys (fun _ _ V _ => Q V) W) (hl : s₀.2.2 ≠ 0) : r.mixing = 0 := by
  obtain ⟨V, hV⟩ : ∃ V, V = s₀.mixing := ⟨_, rfl⟩
  have size : ∀ i j, ‖V i j‖ ^ 2 ≠ 0 := fun i j =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 (by rw [hV]; exact h₀.regular.mixing i j))
  have pair : ∀ i k, i ≠ k → ∀ j, r.mixing i j / ‖V i j‖ ^ 2 / ‖V i j‖ ^ 2 +
      r.mixing k j / ‖V k j‖ ^ 2 / ‖V k j‖ ^ 2 = 0 := by
    intro i k hik j
    obtain ⟨j', hj'⟩ : ∃ j' : Fin 3, j' ≠ j := exists_ne j
    obtain ⟨j'', h1, h2⟩ : ∃ j'' : Fin 3, j'' ≠ j ∧ j'' ≠ j' := by
      revert j j'
      decide
    have h3 := rows_differ_evenly (V := V) (w := fun a b => corners i k j j' a b * (r.mixing a b / ‖V a b‖ ^ 2))
      (by rw [hV]; exact (mixing_unitary h₀.turns).1) (by rw [hV]; exact h₀.regular.odd) h₀.regular.up
      h₀.regular.down (by
        have h4 : Tendsto (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => (z.1, z.2, s₀.2.1 2, s₀.2.1 3))
            (𝓝 (s₀.2.1 0, s₀.2.1 1)) (𝓝 s₀.numbers) :=
          (continuous_fst.tendsto _).prodMk_nhds ((continuous_snd.tendsto _).prodMk_nhds tendsto_const_nhds)
        filter_upwards [h4.eventually (put_obeys hW h₀)] with z hz
        obtain ⟨s, h0, hs, near⟩ := obeying_history hW right hz
        have m0 : (s 0).mixing = V := by rw [h0, hV]; rfl
        have d1 : ∀ a b, HasDerivAt (fun t => Real.exp (-2 * Real.log ‖(s t).mixing a b‖))
            (1 / ‖V a b‖ ^ 2 * (-2 * sizeMove V z.1 z.2 a b)) 0 := by
          intro a b
          have h5 : (s 0).mixing a b ≠ 0 := by rw [h0]; exact hz.regular.mixing a b
          have h6 := (size_moves hs h5).const_mul (-2)
          refine h6.exp.congr_deriv ?_
          have h7 : Real.exp (-2 * Real.log ‖(s 0).mixing a b‖) = 1 / ‖V a b‖ ^ 2 := by
            have h8 : -2 * Real.log ‖(s 0).mixing a b‖ = Real.log (1 / ‖V a b‖ ^ 2) := by
              rw [one_div, Real.log_inv, Real.log_pow, m0]
              push_cast
              ring
            rw [h8, Real.exp_log (one_div_pos.2 (lt_of_le_of_ne (sq_nonneg _) (size a b).symm))]
          rw [h7, m0]
          have h9 : (s 0).2.1 0 = z.1 ∧ (s 0).2.1 1 = z.2 := by rw [h0]; exact ⟨rfl, rfl⟩
          rw [h9.1, h9.2]
        have d2 : HasDerivAt (fun t => ∑ a, ∑ b, corners i k j j' a b *
            (r.mixing a b * Real.exp (-2 * Real.log ‖(s t).mixing a b‖)))
            (∑ a, ∑ b, corners i k j j' a b * (r.mixing a b * (1 / ‖V a b‖ ^ 2 * (-2 * sizeMove V z.1 z.2 a b)))) 0 :=
          HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ((d1 a b).const_mul _).const_mul _
        have d3 : HasDerivAt (fun t => ∑ a, ∑ b, corners i k j j' a b *
            (r.mixing a b * Real.exp (-2 * Real.log ‖(s t).mixing a b‖))) 0 0 :=
          (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (by
            filter_upwards [near, (higgs_moves hs).continuousAt.eventually_ne (by rw [h0]; exact hl)] with t ht ht'
            have e : ∀ a b, r.mixing a b * Real.exp (-2 * Real.log ‖(s t).mixing a b‖) =
                r.mixing a b / ‖(s t).mixing a b‖ ^ 2 := fun a b => by
              have h5 : 0 < ‖(s t).mixing a b‖ := norm_pos_iff.2 (ht.regular.mixing a b)
              have h6 : -2 * Real.log ‖(s t).mixing a b‖ = Real.log (1 / ‖(s t).mixing a b‖ ^ 2) := by
                rw [one_div, Real.log_inv, Real.log_pow]
                push_cast
                ring
              rw [h6, Real.exp_log (by positivity), mul_one_div]
            simp only [e]
            rw [corners_sum fun a b => r.mixing a b / ‖(s t).mixing a b‖ ^ 2]
            have h7 := rows_even_in_worlds hW right only fixes ht ht' hik j j'
            linarith)
        have h5 := d2.unique d3
        have h6 : (-2 : ℝ) * ∑ a, ∑ b, corners i k j j' a b * (r.mixing a b / ‖V a b‖ ^ 2) *
            sizeMove V z.1 z.2 a b = 0 := by
          rw [← h5, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
        exact (mul_eq_zero.1 h6).resolve_left (by norm_num)) hik j j''
    have c1 : corners i k j j' i j = 1 := by simp [corners, hik, hj'.symm]
    have c2 : corners i k j j' k j = -1 := by simp [corners, hik.symm, hj'.symm]
    have c3 : ∀ a, corners i k j j' a j'' = 0 := fun a => by simp [corners, h1, h2]
    simp only [c1, c2, c3, zero_mul, zero_div, sub_self] at h3
    linear_combination h3
  funext i j
  obtain ⟨k, l, hik, hil, hkl⟩ : ∃ k l : Fin 3, i ≠ k ∧ i ≠ l ∧ k ≠ l := by
    revert i
    decide
  have h1 := pair i k hik j
  have h2 := pair i l hil j
  have h3 := pair k l hkl j
  have h4 : r.mixing i j / ‖V i j‖ ^ 2 / ‖V i j‖ ^ 2 = 0 := by linarith
  rw [div_eq_zero_iff, div_eq_zero_iff] at h4
  change r.mixing i j = 0
  tauto

private theorem rising_same {u u' : Fin 3 → ℝ} (hu : Rising u) (hu' : Rising u') (h : ∀ i, ∃ j, u i = u' j) :
    u = u' := by
  have mono : StrictMono u' := by
    intro i j hij
    obtain ⟨-, h1, h2⟩ := hu'
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hij ⊢ <;>
      first | exact absurd hij (by decide) | linarith
  choose f hf using h
  have f1 : f 0 < f 1 := mono.lt_iff_lt.1 (by rw [← hf, ← hf]; exact hu.2.1)
  have f2 : f 1 < f 2 := mono.lt_iff_lt.1 (by rw [← hf, ← hf]; exact hu.2.2)
  have e : ∀ i, f i = i := fun i => by
    fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;> omega
  exact funext fun i => by rw [hf, e]

/-- the masses of a table in rising order are unique, and the turning of the left-handed states is so up to phases -/
private theorem masses_unique {U R U' R' : Matrix (Fin 3) (Fin 3) ℂ} {u u' : Fin 3 → ℝ} (hu : Rising u)
    (hu' : Rising u') (hU : U * Uᴴ = 1) (hU' : U' * U'ᴴ = 1) (hR : R * Rᴴ = 1) (hR' : R' * R'ᴴ = 1)
    (e : U * diagonalMasses u * Rᴴ = U' * diagonalMasses u' * R'ᴴ) :
    u = u' ∧ ∃ φ : Fin 3 → ℂ, (∀ i, ‖φ i‖ = 1) ∧ U' = U * diagonal φ := by
  have b : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  have b' : U'ᴴ * U' = 1 := mul_eq_one_comm.1 hU'
  have sq : U * diagonalMasses (fun i => u i ^ 2) * Uᴴ = U' * diagonalMasses (fun i => u' i ^ 2) * U'ᴴ := by
    rw [← table_square hR, ← table_square hR', e]
  obtain ⟨X, hX⟩ : ∃ X, X = Uᴴ * U' := ⟨_, rfl⟩
  have h1 : diagonalMasses (fun i => u i ^ 2) * X = X * diagonalMasses fun i => u' i ^ 2 := by
    calc diagonalMasses (fun i => u i ^ 2) * X
        = Uᴴ * (U * diagonalMasses (fun i => u i ^ 2) * Uᴴ) * U' := by
          rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, b, Matrix.one_mul]
      _ = X * diagonalMasses (fun i => u' i ^ 2) * (U'ᴴ * U') := by
          rw [sq, hX]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [b', Matrix.mul_one]
  have h2 : ∀ i j, ((u i ^ 2 : ℝ) : ℂ) * X i j = X i j * ((u' j ^ 2 : ℝ) : ℂ) := fun i j => by
    have h3 := congrFun (congrFun h1 i) j
    rwa [diagonalMasses, diagonalMasses, diagonal_mul, mul_diagonal] at h3
  have hX1 : X * Xᴴ = 1 := by
    rw [hX, conjTranspose_mul, conjTranspose_conjTranspose]
    calc Uᴴ * U' * (U'ᴴ * U) = Uᴴ * (U' * U'ᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU', Matrix.mul_one, b]
  have same : u = u' := by
    refine rising_same hu hu' fun i => ?_
    obtain ⟨j, hj⟩ : ∃ j, X i j ≠ 0 := by
      by_contra h3
      push Not at h3
      have h4 := congrFun (congrFun hX1 i) i
      rw [mul_apply, one_apply_eq] at h4
      simp only [h3, zero_mul, Finset.sum_const_zero] at h4
      exact zero_ne_one h4
    refine ⟨j, (pow_left_inj₀ (hu.pos i).le (hu'.pos j).le two_ne_zero).1 ?_⟩
    have h3 := h2 i j
    rw [mul_comm] at h3
    exact_mod_cast mul_left_cancel₀ hj h3
  subst same
  have off : ∀ i j, i ≠ j → X i j = 0 := fun i j hij => by
    have h3 := h2 i j
    have h4 : (((u i ^ 2 : ℝ) : ℂ) - ((u j ^ 2 : ℝ) : ℂ)) * X i j = 0 := by linear_combination h3
    refine (mul_eq_zero.1 h4).resolve_left ?_
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (hu.squares hij))
  have dia : X = diagonal fun i => X i i := by
    ext i j
    rw [diagonal_apply]
    split_ifs with h3
    · rw [h3]
    · exact off i j h3
  refine ⟨rfl, fun i => X i i, fun i => ?_, ?_⟩
  · have h3 := (sizes_add_up hX1).1 i
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [off i j hj.symm, norm_zero, zero_pow two_ne_zero])
      fun h4 => absurd (Finset.mem_univ i) h4] at h3
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
  · rw [← dia, hX, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- an invertible table has positive masses -/
private theorem masses_exist {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.det ≠ 0) :
    ∃ (U R : Matrix (Fin 3) (Fin 3) ℂ) (u : Fin 3 → ℝ), U * Uᴴ = 1 ∧ R * Rᴴ = 1 ∧ (∀ i, 0 < u i) ∧ Monotone u ∧
      A = U * diagonalMasses u * Rᴴ := by
  obtain ⟨W, l, hW, e, -⟩ := exists_unitary_diagonal (isHermitian_mul_conjTranspose_self A)
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 3), Monotone (l ∘ σ) := ⟨_, Tuple.monotone_sort l⟩
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin 3) (Fin 3) ℂ, ∀ i j, U i j = W i (σ j) := ⟨fun i j => W i (σ j), fun _ _ => rfl⟩
  have U1 : U * Uᴴ = 1 := by
    rw [← hW]
    ext i k
    rw [mul_apply, mul_apply]
    simp only [conjTranspose_apply, hU]
    exact Equiv.sum_comp σ fun j => W i j * star (W k j)
  have U2 : Uᴴ * U = 1 := mul_eq_one_comm.1 U1
  have sq : A * Aᴴ = U * diagonal (fun i => (l (σ i) : ℂ)) * Uᴴ := by
    rw [e]
    ext i k
    rw [mul_apply, mul_apply]
    simp only [mul_diagonal, conjTranspose_apply, hU]
    exact (Equiv.sum_comp σ fun j => W i j * (l j : ℂ) * star (W k j)).symm
  obtain ⟨B, hB⟩ : ∃ B, B = Uᴴ * A := ⟨_, rfl⟩
  have B1 : B * Bᴴ = diagonal fun i => (l (σ i) : ℂ) := by
    rw [hB, conjTranspose_mul, conjTranspose_conjTranspose]
    calc Uᴴ * A * (Aᴴ * U) = Uᴴ * (A * Aᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = (Uᴴ * U) * diagonal (fun i => (l (σ i) : ℂ)) * (Uᴴ * U) := by
        rw [sq]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [U2, Matrix.one_mul, Matrix.mul_one]
  have pos : ∀ i, 0 < l (σ i) := by
    have size : ∀ i, l (σ i) = ∑ j, ‖B i j‖ ^ 2 := fun i => by
      have h1 := congrArg Complex.re (congrFun (congrFun B1 i) i)
      rw [mul_apply, diagonal_apply_eq, Complex.ofReal_re, Complex.re_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    intro i
    refine lt_of_le_of_ne ?_ fun h0 => ?_
    · rw [size]
      exact Finset.sum_nonneg fun j _ => sq_nonneg _
    · have h1 : (B * Bᴴ).det = 0 := by
        rw [B1, det_diagonal]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [← h0, Complex.ofReal_zero])
      rw [det_mul, det_conjTranspose, mul_eq_zero, star_eq_zero, or_self, hB, det_mul, mul_eq_zero] at h1
      refine h1.elim (fun h2 => ?_) hA
      have h3 := congrArg det U2
      rw [det_mul, h2, zero_mul, det_one] at h3
      exact zero_ne_one h3
  obtain ⟨u, hu⟩ : ∃ u : Fin 3 → ℝ, ∀ i, u i = √(l (σ i)) := ⟨_, fun _ => rfl⟩
  have up : ∀ i, 0 < u i := fun i => by rw [hu]; exact Real.sqrt_pos.2 (pos i)
  have inv : diagonalMasses u * diagonalMasses (fun i => (u i)⁻¹) = 1 := by
    rw [diagonalMasses, diagonalMasses, diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun i => ?_)
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (up i).ne', Complex.ofReal_one]
  have R1 : (Bᴴ * diagonalMasses fun i => (u i)⁻¹)ᴴ * (Bᴴ * diagonalMasses fun i => (u i)⁻¹) = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, diagonalMasses_adjoint]
    calc diagonalMasses (fun i => (u i)⁻¹) * B * (Bᴴ * diagonalMasses fun i => (u i)⁻¹)
        = diagonalMasses (fun i => (u i)⁻¹) * (B * Bᴴ) * diagonalMasses fun i => (u i)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [B1, diagonalMasses, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
          refine congrArg diagonal (funext fun i => ?_)
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.sq_sqrt (pos i).le, ← hu, pow_two,
            ← mul_assoc, inv_mul_cancel₀ (up i).ne', one_mul, mul_inv_cancel₀ (up i).ne', Complex.ofReal_one]
  refine ⟨U, Bᴴ * diagonalMasses fun i => (u i)⁻¹, u, U1, mul_eq_one_comm.1 R1, up, fun i j hij => ?_, ?_⟩
  · rw [hu, hu]
    exact Real.sqrt_le_sqrt (hσ hij)
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, diagonalMasses_adjoint]
    calc A = U * Uᴴ * A := by rw [U1, Matrix.one_mul]
      _ = U * (diagonalMasses u * diagonalMasses fun i => (u i)⁻¹) * (Uᴴ * A) := by
        rw [inv, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by
        rw [hB]
        simp only [Matrix.mul_assoc]

/-- **Jarlskog's formula.** The determinant of the difference `P Q - Q P` of the squares of two tables, by the masses
and the mixing. -/
private theorem mixing_determinant {U U' R R' : Matrix (Fin 3) (Fin 3) ℂ} (u d : Fin 3 → ℝ) (hU : U * Uᴴ = 1)
    (hU' : U' * U'ᴴ = 1) (hR : R * Rᴴ = 1) (hR' : R' * R'ᴴ = 1) :
    (mixingTable (U * diagonalMasses u * Rᴴ) (U' * diagonalMasses d * R'ᴴ)).det =
      ((2 * ((u 0 ^ 2 - u 1 ^ 2) * (u 1 ^ 2 - u 2 ^ 2) * (u 2 ^ 2 - u 0 ^ 2)) *
        ((d 0 ^ 2 - d 1 ^ 2) * (d 1 ^ 2 - d 2 ^ 2) * (d 2 ^ 2 - d 0 ^ 2)) *
          oddMixing (Uᴴ * U') : ℝ) : ℂ) * Complex.I := by
  obtain ⟨V, hV⟩ : ∃ V, V = Uᴴ * U' := ⟨_, rfl⟩
  have b : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  have hV1 : V * Vᴴ = 1 := by
    rw [hV, conjTranspose_mul, conjTranspose_conjTranspose]
    calc Uᴴ * U' * (U'ᴴ * U) = Uᴴ * (U' * U'ᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU', Matrix.mul_one, b]
  have hV2 : Vᴴ * V = 1 := mul_eq_one_comm.1 hV1
  obtain ⟨H, hH⟩ : ∃ H, H = V * diagonalMasses (fun i => d i ^ 2) * Vᴴ := ⟨_, rfl⟩
  have h1 : mixingTable (U * diagonalMasses u * Rᴴ) (U' * diagonalMasses d * R'ᴴ) =
      U * (diagonalMasses (fun i => u i ^ 2) * H - H * diagonalMasses fun i => u i ^ 2) * Uᴴ := by
    have hW : U' = U * V := by rw [hV, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    have h2 : U' * diagonalMasses (fun i => d i ^ 2) * U'ᴴ = U * H * Uᴴ := by
      rw [hH, hW, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [mixingTable, table_square hR, table_square hR', h2, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · calc U * diagonalMasses (fun i => u i ^ 2) * Uᴴ * (U * H * Uᴴ)
          = U * diagonalMasses (fun i => u i ^ 2) * (Uᴴ * U) * H * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [b, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    · calc U * H * Uᴴ * (U * diagonalMasses (fun i => u i ^ 2) * Uᴴ)
          = U * H * (Uᴴ * U) * diagonalMasses (fun i => u i ^ 2) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [b, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  have h2 : (mixingTable (U * diagonalMasses u * Rᴴ) (U' * diagonalMasses d * R'ᴴ)).det =
      (diagonalMasses (fun i => u i ^ 2) * H - H * diagonalMasses fun i => u i ^ 2).det := by
    rw [h1, det_mul, det_mul, mul_right_comm, ← det_mul, hU, det_one, one_mul]
  have entries : ∀ (e : Fin 3 → ℝ) i k, (V * diagonalMasses e * Vᴴ) i k = ∑ l, V i l * (e l : ℂ) * star (V k l) := by
    intro e i k
    rw [mul_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [diagonalMasses, mul_diagonal, conjTranspose_apply]
  have hh : ∀ i k, star (H i k) = H k i := fun i k => by
    rw [hH, entries, entries, star_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h3 : star ((d l ^ 2 : ℝ) : ℂ) = ((d l ^ 2 : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [star_mul', star_mul', star_star, h3]
    ring
  have h3 : (diagonalMasses (fun i => u i ^ 2) * H - H * diagonalMasses fun i => u i ^ 2).det =
      (((u 0 ^ 2 - u 1 ^ 2) * (u 1 ^ 2 - u 2 ^ 2) * (u 2 ^ 2 - u 0 ^ 2) : ℝ) : ℂ) *
        (H 0 1 * H 1 2 * H 2 0 - star (H 0 1 * H 1 2 * H 2 0)) := by
    rw [star_mul', star_mul', hh, hh, hh, det_fin_three]
    simp only [Matrix.sub_apply, diagonalMasses, diagonal_mul, mul_diagonal]
    push_cast
    ring
  have square : H * H = V * diagonalMasses (fun i => d i ^ 2 * d i ^ 2) * Vᴴ := by
    rw [hH]
    calc V * diagonalMasses (fun i => d i ^ 2) * Vᴴ * (V * diagonalMasses (fun i => d i ^ 2) * Vᴴ)
        = V * diagonalMasses (fun i => d i ^ 2) * (Vᴴ * V) * diagonalMasses (fun i => d i ^ 2) * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V * (diagonalMasses (fun i => d i ^ 2) * diagonalMasses fun i => d i ^ 2) * Vᴴ := by
          rw [hV2, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [diagonalMasses, diagonal_mul_diagonal, diagonalMasses]
          simp only [Complex.ofReal_mul]
  have h4 : H 1 2 * H 2 0 = (H * H) 1 0 - H 1 0 * H 0 0 - H 1 1 * H 1 0 := by
    rw [mul_apply, Fin.sum_univ_three]
    ring
  have real : ∀ i, (H i i).im = 0 := fun i => Complex.conj_eq_iff_im.1 (hh i i)
  have h5 : (H 0 1 * H 1 2 * H 2 0).im = (H 0 1 * (H * H) 1 0).im := by
    have h6 : H 0 1 * H 1 2 * H 2 0 = H 0 1 * (H * H) 1 0 - H 0 1 * star (H 0 1) * (H 0 0 + H 1 1) := by
      rw [hh]
      linear_combination H 0 1 * h4
    have h7 : (H 0 1 * star (H 0 1) * (H 0 0 + H 1 1)).im = 0 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.im_ofReal_mul, Complex.add_im, real, real, add_zero, mul_zero]
    rw [h6, Complex.sub_im, h7, sub_zero]
  obtain ⟨z, hz⟩ : ∃ z : Fin 3 → ℂ, ∀ k, z k = V 0 k * star (V 1 k) := ⟨_, fun _ => rfl⟩
  have closed : z 0 + z 1 + z 2 = 0 := by
    have h6 := congrFun (congrFun hV1 0) 1
    rw [mul_apply, one_apply_ne (by decide), Fin.sum_univ_three] at h6
    simpa only [hz, conjTranspose_apply] using h6
  have h6 : (H 0 1 * (H * H) 1 0).im = ∑ k, ∑ l, d k ^ 2 * (d l ^ 2 * d l ^ 2) * (z k * star (z l)).im := by
    rw [square, hH, entries, entries, Finset.sum_mul, Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Complex.im_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h7 : V 0 k * ((d k ^ 2 : ℝ) : ℂ) * star (V 1 k) * (V 1 l * ((d l ^ 2 * d l ^ 2 : ℝ) : ℂ) * star (V 0 l)) =
        ((d k ^ 2 * (d l ^ 2 * d l ^ 2) : ℝ) : ℂ) * (z k * star (z l)) := by
      rw [hz, hz, star_mul', star_star]
      push_cast
      ring
    rw [h7, Complex.im_ofReal_mul]
  have h7 : (H 0 1 * H 1 2 * H 2 0).im =
      (d 0 ^ 2 - d 1 ^ 2) * (d 1 ^ 2 - d 2 ^ 2) * (d 2 ^ 2 - d 0 ^ 2) * oddMixing V := by
    have j : oddMixing V = (z 0 * star (z 1)).im := by
      rw [oddMixing, hz, hz, star_mul', star_star]
      congr 1
      ring
    have z2 : z 2 = -(z 0 + z 1) := by linear_combination closed
    rw [h5, h6, j]
    simp only [Fin.sum_univ_three, z2, Complex.mul_im, Complex.star_def, Complex.neg_re, Complex.neg_im,
      Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [h2, h3, ← hV, Complex.star_def, Complex.sub_conj, h7]
  push_cast
  ring

/-- a mixing that tells matter from antimatter -/
private theorem LikeOurs.odd {x : AllNumbers} (ours : LikeOurs x) {U U' R R' : Matrix (Fin 3) (Fin 3) ℂ}
    {u d : Fin 3 → ℝ} (hU : U * Uᴴ = 1) (hU' : U' * U'ᴴ = 1) (hR : R * Rᴴ = 1) (hR' : R' * R'ᴴ = 1)
    (h₁ : of x.1.1 = U * diagonalMasses u * Rᴴ) (h₂ : of x.1.2 = U' * diagonalMasses d * R'ᴴ) :
    (∀ i k, i ≠ k → u i ≠ u k) ∧ (∀ i k, i ≠ k → d i ≠ d k) ∧ oddMixing (Uᴴ * U') ≠ 0 := by
  have h3 := ours.mixing
  rw [h₁, h₂, mixing_determinant u d hU hU' hR hR', mul_ne_zero_iff, Complex.ofReal_ne_zero, mul_ne_zero_iff,
    mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff] at h3
  obtain ⟨⟨⟨⟨-, ⟨a1, a2⟩, a3⟩, ⟨b1, b2⟩, b3⟩, c⟩, -⟩ := h3
  have key : ∀ v : Fin 3 → ℝ, v 0 ^ 2 - v 1 ^ 2 ≠ 0 → v 1 ^ 2 - v 2 ^ 2 ≠ 0 → v 2 ^ 2 - v 0 ^ 2 ≠ 0 →
      ∀ i k, i ≠ k → v i ≠ v k := fun v e1 e2 e3 i k hik e => by
    fin_cases i <;> fin_cases k <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hik e
    · exact hik rfl
    · exact e1 (by rw [e, sub_self])
    · exact e3 (by rw [e, sub_self])
    · exact e1 (by rw [e, sub_self])
    · exact hik rfl
    · exact e2 (by rw [e, sub_self])
    · exact e3 (by rw [e, sub_self])
    · exact e2 (by rw [e, sub_self])
    · exact hik rfl
  exact ⟨key u a1 a2 a3, key d b1 b2 b3, c⟩

/-- **Every world like ours has exactly one list of masses for its six quarks and exactly one list of sizes for the nine
entries of their mixing.** The numbers are those of `HasMasses`. That they exist is the singular value decomposition of
the two tables (textbook). The masses of each kind are different, because the mixing tells matter from antimatter: this
is C. Jarlskog's formula for the determinant of `mixingTable`. Only the phases of the entries of `V` are left open. So
each product of `PowerRule.product` is a number that belongs to the world. -/
theorem worlds_like_ours_have_masses {x : AllNumbers} (ours : LikeOurs x) :
    ∃ (u d : Fin 3 → ℝ) (V : Matrix (Fin 3) (Fin 3) ℂ), HasMasses x u d V ∧
      ∀ u' d' V', HasMasses x u' d' V' → u' = u ∧ d' = d ∧ ∀ i j, ‖V' i j‖ = ‖V i j‖ := by
  obtain ⟨U, R, u, hU, hR, pu, mu, h₁⟩ := masses_exist ours.up
  obtain ⟨U', R', d, hU', hR', pd, md, h₂⟩ := masses_exist ours.down
  obtain ⟨su, sd, -⟩ := ours.odd hU hU' hR hR' h₁ h₂
  have rise : ∀ v : Fin 3 → ℝ, (∀ i, 0 < v i) → Monotone v → (∀ i k, i ≠ k → v i ≠ v k) → Rising v :=
    fun v h1 h2 h3 => ⟨h1 0, lt_of_le_of_ne (h2 (by decide)) (h3 _ _ (by decide)),
      lt_of_le_of_ne (h2 (by decide)) (h3 _ _ (by decide))⟩
  have ru := rise u pu mu su
  have rd := rise d pd md sd
  refine ⟨u, d, Uᴴ * U', ⟨ru, rd, U, U', R, R', hU, hU', hR, hR', rfl, h₁, h₂⟩, fun u' d' V' h => ?_⟩
  obtain ⟨ru', rd', T, T', S, S', hT, hT', hS, hS', rfl, h₁', h₂'⟩ := h
  obtain ⟨e1, φ, hφ, t1⟩ := masses_unique ru ru' hU hT hR hS (h₁.symm.trans h₁')
  obtain ⟨e2, ψ, hψ, t2⟩ := masses_unique rd rd' hU' hT' hR' hS' (h₂.symm.trans h₂')
  refine ⟨e1.symm, e2.symm, fun i j => ?_⟩
  have h3 : Tᴴ * T' = diagonal (star φ) * (Uᴴ * U') * diagonal ψ := by
    rw [t1, t2, conjTranspose_mul, diagonal_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [h3, mul_diagonal, diagonal_mul, norm_mul, norm_mul, hψ, Pi.star_apply, norm_star, hφ, one_mul, mul_one]

/-- A world whose quarks have different masses, written with the turnings that bring its tables into diagonal form. -/
private theorem lift_of_masses {x : AllNumbers} {u d : Fin 3 → ℝ} {V : Matrix (Fin 3) (Fin 3) ℂ}
    (masses : HasMasses x u d V) :
    ∃ s : Lift, s.Turns ∧ s.2 = (![u, d, x.2.1, x.2.2.1], x.2.2.2) ∧ s.mixing = V ∧ s.world = x := by
  obtain ⟨-, -, U, U', R, R', h1, h2, h3, h4, rfl, h5, h6⟩ := masses
  refine ⟨(![fun i j => U i j, fun i j => U' i j, fun i j => R i j, fun i j => R' i j], ![u, d, x.2.1, x.2.2.1],
    x.2.2.2), fun n => ?_, rfl, rfl, Prod.ext (Prod.ext h5.symm h6.symm) rfl⟩
  fin_cases n
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- A world like ours, written with the turnings that bring its tables into diagonal form. -/
private theorem lift_of_world {x : AllNumbers} (ours : LikeOurs x) {u d : Fin 3 → ℝ} {V : Matrix (Fin 3) (Fin 3) ℂ}
    (masses : HasMasses x u d V) : ∃ s : Lift, s.Turns ∧ (∀ W : Set AllNumbers, x ∈ W → s.Regular W) ∧
      s.2 = (![u, d, x.2.1, x.2.2.1], x.2.2.2) ∧ s.mixing = V ∧ s.world = x := by
  obtain ⟨s, turns, e, mix, world⟩ := lift_of_masses masses
  have odd := (ours.odd (u := s.2.1 0) (d := s.2.1 1) (turns 0) (turns 1) (turns 2) (turns 3) (by rw [← world]; rfl)
    (by rw [← world]; rfl)).2.2
  refine ⟨s, turns, fun W hx => ⟨by rw [world]; exact hx, ?_, ?_, entries_nonzero (mixing_unitary turns).1 odd, odd,
    ?_, ?_⟩, e, mix, world⟩ <;> rw [e]
  · exact masses.up
  · exact masses.down
  · exact ours.leptons
  · exact ours.forces

/-- in an open set of worlds the Higgs field's own number of a world can be changed to one that is not zero -/
private theorem number_can_be_moved {W : Set AllNumbers} (hW : IsOpen W) {x : AllNumbers} (hx : x ∈ W) :
    ∃ l : ℝ, l ≠ 0 ∧ ((x.1, x.2.1, x.2.2.1, l) : AllNumbers) ∈ W := by
  have h1 : ∀ᶠ l in 𝓝 x.2.2.2, ((x.1, x.2.1, x.2.2.1, l) : AllNumbers) ∈ W :=
    (show ContinuousAt (fun l : ℝ => ((x.1, x.2.1, x.2.2.1, l) : AllNumbers)) x.2.2.2 by fun_prop).eventually_mem
      (hW.mem_nhds hx)
  by_cases l0 : x.2.2.2 = 0
  · obtain ⟨l, hl, hl'⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : {x.2.2.2}ᶜ ∈ 𝓝[≠] x.2.2.2)).exists
    exact ⟨l, fun h => hl' (h.trans l0.symm), hl⟩
  · exact ⟨_, l0, hx⟩

private theorem three_different {y : Fin 3 → ℝ} (h01 : y 0 ≠ y 1) (h02 : y 0 ≠ y 2) (h12 : y 1 ≠ y 2) :
    Function.Injective y := by
  intro i k hik
  by_contra h8
  fin_cases i <;> fin_cases k <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hik h8 <;>
    first | exact h8 trivial | exact h01 hik | exact h01 hik.symm | exact h02 hik | exact h02 hik.symm |
      exact h12 hik | exact h12 hik.symm

/-- **Rules that only multiply are never right at every energy, to first order in the Standard Model and in worlds like
ours in which the electron, the muon and the tau have three different masses and the weak and the strong force do not
change in step, if the neutrinos have no mass or are their own antiparticles: a product of powers of masses, sizes of
mixings and strengths that has a fixed value at every energy as soon as it has it at one has no exponent other than
zero.** Here `W` is any open set of worlds, for example all those close to ours, and `r` are the exponents of the masses
of the quarks, of the sizes of the nine entries of their mixing, of the masses of the electron, the muon and the tau, of
the three strengths and of the Higgs field's own number. If the rule "this product is `K`" is right at every energy for
the worlds in `W`, and if one world `x` in `W` obeys it that is like ours, then `r` is zero, and the rule says nothing.
Like ours means `LikeOurs`, which already asks for different masses of the muon and the tau. Without the two further
demands, that the electron has another mass than both and that the weak and the strong force do not change in step,
there are exceptions (`two_products_can_be_right`). A product that happens to keep its value in one single world is not
excluded. Several products that keep their values only together are treated in `no_products_hold_together`, as far as
possible. -/
theorem no_product_is_right_at_every_energy {W : Set AllNumbers} (hW : IsOpen W) {r : PowerRule} {K : ℝ}
    (right : r.RightAtEveryEnergy W K) {x : AllNumbers} (hx : x ∈ W) (ours : LikeOurs x)
    (electron : x.2.1 0 ≠ x.2.1 1 ∧ x.2.1 0 ≠ x.2.1 2) (apart : 19 / 6 * x.2.2.1 1 ^ 2 ≠ 7 * x.2.2.1 2 ^ 2)
    {u d : Fin 3 → ℝ} {V : Matrix (Fin 3) (Fin 3) ℂ} (masses : HasMasses x u d V) (rule : r.product u d V x = K) :
    r.up = 0 ∧ r.down = 0 ∧ r.mixing = 0 ∧ r.leptons = 0 ∧ r.strengths = 0 ∧ r.higgs = 0 := by
  have different := three_different electron.1 electron.2 ours.different
  have finish : ∀ l : ℝ, l ≠ 0 → ((x.1, x.2.1, x.2.2.1, l) : AllNumbers) ∈ W →
      r.product u d V (x.1, x.2.1, x.2.2.1, l) = K →
      r.up = 0 ∧ r.down = 0 ∧ r.mixing = 0 ∧ r.leptons = 0 ∧ r.strengths = 0 ∧ r.higgs = 0 := by
    intro l l0 hl h
    obtain ⟨s, turns, reg, e, mix, world⟩ := lift_of_world (x := (x.1, x.2.1, x.2.2.1, l))
      ⟨ours.up, ours.down, ours.mixing, ours.leptons, ours.different, ours.forces⟩
      ⟨masses.up, masses.down, masses.tables⟩
    have hl' : s.2.2 ≠ 0 := by rw [e]; exact l0
    have value : s.value r = K := by rw [Lift.value, world, mix, e]; exact h
    have a1 := no_higgs hW right (reg W hl) hl' turns value
    obtain ⟨a2, a3, a4, a5⟩ := no_masses hW right (reg W hl) hl' turns value (by rw [e]; exact different)
      (by rw [e]; exact apart)
    have only : r.OnlyMixing := ⟨a2, a3, a4, a5, a1⟩
    refine ⟨a2, a3, no_mixing (Q := fun V => ∏ i, ∏ j, ‖V i j‖ ^ r.mixing i j = K) hW ?_ only (K := K) (fun s' h' => ?_)
      ⟨reg W hl, turns, ?_⟩ hl', a4, a5, a1⟩
    · simpa only [PowerRule.RightAtEveryEnergy, only_mixing_product only] using right
    · exact (only_mixing_product only _ _ _ _).trans h'.holds
    · exact (only_mixing_product only _ _ _ _).symm.trans value
  by_cases l0 : x.2.2.2 = 0
  · obtain ⟨s, turns, reg, e, mix, world⟩ := lift_of_world ours masses
    have a1 := no_higgs_at_zero hW right (reg W hx) (by rw [e]; exact l0) turns
      (by rw [Lift.value, world, mix, e]; exact rule)
    obtain ⟨l, hl', hl⟩ := number_can_be_moved hW hx
    refine finish l hl' hl ?_
    rw [← rule]
    simp only [PowerRule.product, a1, Real.rpow_zero]
  · exact finish _ l0 hx rule

/-- **To first order in the Standard Model no product of powers of masses, sizes of mixings and strengths keeps its
value in all worlds close to a world like ours when the energy changes, if the neutrinos have no mass or are their own
antiparticles, unless all its exponents are zero.** The words mean the same as in `no_product_is_right_at_every_energy`.
There one value is given, here the product keeps in each world the value that it has there. So a number that stays the
same in all these worlds is never a product of powers of these factors alone. Those of `fiveNumbers` and `sixthNumber`
contain sums or differences. -/
theorem no_product_keeps_its_value {W : Set AllNumbers} (hW : IsOpen W) {r : PowerRule}
    (steady : ∀ K, r.RightAtEveryEnergy W K) {x : AllNumbers} (hx : x ∈ W) (ours : LikeOurs x)
    (electron : x.2.1 0 ≠ x.2.1 1 ∧ x.2.1 0 ≠ x.2.1 2) (apart : 19 / 6 * x.2.2.1 1 ^ 2 ≠ 7 * x.2.2.1 2 ^ 2) :
    r.up = 0 ∧ r.down = 0 ∧ r.mixing = 0 ∧ r.leptons = 0 ∧ r.strengths = 0 ∧ r.higgs = 0 := by
  obtain ⟨u, d, V, h, -⟩ := worlds_like_ours_have_masses ours
  exact no_product_is_right_at_every_energy hW (steady _) hx ours electron apart h rfl

/-- the product in which only the masses of two of the three stand, each once -/
private theorem two_leptons {y : Fin 3 → ℝ} (hy : ∀ n, 0 < y n) (i k : Fin 3) :
    ∏ n, y n ^ ((Pi.single i 1 - Pi.single k 1 : Fin 3 → ℝ) n) = y i / y k := by
  have h1 : ∀ m : Fin 3, ∏ n, y n ^ ((Pi.single m 1 : Fin 3 → ℝ) n) = y m := fun m => by
    rw [Finset.prod_eq_single m (fun n _ hn => by rw [Pi.single_eq_of_ne hn, Real.rpow_zero])
      (fun h => absurd (Finset.mem_univ m) h), Pi.single_eq_same, Real.rpow_one]
  rw [← h1 i, ← h1 k, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun n _ => by rw [Pi.sub_apply, Real.rpow_sub (hy n)]

/-- **To first order in the Standard Model two of the electron, the muon and the tau that are equally heavy at one
energy are so at every energy, and the strength of the weak force stays `√(42 / 19)` times that of the strong one if it
is so at one energy, if the neutrinos have no mass or are their own antiparticles.** These are two kinds of product that
are right at every energy, for all worlds with positive masses of the three and for all worlds with positive strengths.
They show why `no_product_is_right_at_every_energy` asks for three different masses and for a weak and a strong force
that do not change in step. In our world neither rule holds. -/
theorem two_products_can_be_right :
    (∀ i k : Fin 3, PowerRule.RightAtEveryEnergy
      { up := 0, down := 0, mixing := 0, leptons := Pi.single i 1 - Pi.single k 1, strengths := 0, higgs := 0 }
      {x | ∀ n, 0 < x.2.1 n} 1) ∧
    PowerRule.RightAtEveryEnergy
      { up := 0, down := 0, mixing := 0, leptons := 0, strengths := ![0, 1, -1], higgs := 0 }
      {x | ∀ n, 0 < x.2.2.1 n} √(42 / 19) := by
  refine ⟨fun i k x u d V t₁ t₂ h t₀ ht₀ h0 t ht => ?_, fun x u d V t₁ t₂ h t₀ ht₀ h0 t ht => ?_⟩
  · beta_reduce at h0 ⊢
    have e : ∀ s ∈ Set.Ioo t₁ t₂, PowerRule.product
        { up := 0, down := 0, mixing := 0, leptons := Pi.single i 1 - Pi.single k 1, strengths := 0, higgs := 0 }
        (u s) (d s) (V s) (x s) = (x s).2.1 i / (x s).2.1 k := by
      intro s hs
      simp only [PowerRule.product, Pi.zero_apply, Real.rpow_zero, Finset.prod_const_one, one_mul, mul_one]
      exact two_leptons (h s hs).1 i k
    rw [e t₀ ht₀] at h0
    rw [e t ht]
    have pos : ∀ s ∈ Set.Ioo t₁ t₂, ∀ n, 0 < (x s).2.1 n := fun s hs => (h s hs).1
    -- how far the two are from being equal grows by a rate of its own
    have der : ∀ s ∈ Set.Ioo t₁ t₂, HasDerivAt (fun s => (x s).2.1 i ^ 2 / (x s).2.1 k ^ 2 - 1)
        (3 * (x s).2.1 i ^ 2 * ((x s).2.1 i ^ 2 / (x s).2.1 k ^ 2 - 1)) s := by
      intro s hs
      have p := (pos s hs k).ne'
      have h1 := (h s hs).2.1.leptons i
      have h2 := (h s hs).2.1.leptons k
      refine (((h1.fun_pow 2).fun_div (h2.fun_pow 2) (pow_ne_zero 2 p)).sub_const 1).congr_deriv ?_
      field_simp
      ring
    have keeps : ∀ a b, a ≤ b → a ∈ Set.Ioo t₁ t₂ → b ∈ Set.Ioo t₁ t₂ →
        ((x a).2.1 i ^ 2 / (x a).2.1 k ^ 2 - 1 = 0 ↔ (x b).2.1 i ^ 2 / (x b).2.1 k ^ 2 - 1 = 0) := by
      intro a b hab ha hb
      have inside : ∀ s ∈ Set.Icc a b, s ∈ Set.Ioo t₁ t₂ := fun s hs => ⟨ha.1.trans_le hs.1, hs.2.trans_lt hb.2⟩
      have h1 := grows_between hab (l := fun s => 3 * (x s).2.1 i ^ 2) (fun s hs =>
        (((h s (inside s hs)).2.1.leptons i).continuousAt.pow 2 |>.const_mul 3).continuousWithinAt)
          (fun s hs => der s (inside s hs))
      rw [h1, smul_eq_mul, mul_eq_zero]
      simp only [Real.exp_ne_zero, false_or]
    have equal : ∀ s ∈ Set.Ioo t₁ t₂, ((x s).2.1 i / (x s).2.1 k = 1 ↔
        (x s).2.1 i ^ 2 / (x s).2.1 k ^ 2 - 1 = 0) := by
      intro s hs
      rw [← div_pow, sub_eq_zero, pow_eq_one_iff_of_nonneg (div_pos (pos s hs i) (pos s hs k)).le two_ne_zero]
    rw [equal t ht]
    rw [equal t₀ ht₀] at h0
    rcases le_total t₀ t with h3 | h3
    · exact (keeps t₀ t h3 ht₀ ht).1 h0
    · exact (keeps t t₀ h3 ht ht₀).2 h0
  · beta_reduce at h0 ⊢
    have e : ∀ s, PowerRule.product
        { up := 0, down := 0, mixing := 0, leptons := 0, strengths := ![0, 1, -1], higgs := 0 }
        (u s) (d s) (V s) (x s) = (x s).2.2.1 1 / (x s).2.2.1 2 := by
      intro s
      simp only [PowerRule.product, Pi.zero_apply, Real.rpow_zero, Finset.prod_const_one, one_mul, mul_one,
        Fin.prod_univ_three, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, Real.rpow_one,
        Real.rpow_neg_one, div_eq_mul_inv]
    rw [e] at h0
    rw [e]
    have pos : ∀ s ∈ Set.Ioo t₁ t₂, ∀ n, 0 < (x s).2.2.1 n := fun s hs => (h s hs).1
    have rests := same_on_stretch (f := fun s => 42 / (x s).2.2.1 1 ^ 2 - 19 / (x s).2.2.1 2 ^ 2) (a := t₁) (b := t₂)
      (fun s hs => by
        have p := (pos s hs 1).ne'
        have q := (pos s hs 2).ne'
        have h1 := (h s hs).2.1.strengths 1
        have h2 := (h s hs).2.1.strengths 2
        refine (((hasDerivAt_const s (42 : ℝ)).fun_div (h1.fun_pow 2) (pow_ne_zero 2 p)).fun_sub
          ((hasDerivAt_const s (19 : ℝ)).fun_div (h2.fun_pow 2) (pow_ne_zero 2 q))).congr_deriv ?_
        simp only [cons_val_one, cons_val_two, head_cons, tail_cons, cons_val_zero]
        field_simp
        ring) ht ht₀
    have equal : ∀ s ∈ Set.Ioo t₁ t₂, ((x s).2.2.1 1 / (x s).2.2.1 2 = √(42 / 19) ↔
        42 / (x s).2.2.1 1 ^ 2 - 19 / (x s).2.2.1 2 ^ 2 = 0) := by
      intro s hs
      have p := pos s hs 1
      have q := pos s hs 2
      rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (div_pos p q).le]
      constructor
      · intro h1
        field_simp at h1 ⊢
        linarith
      · intro h1
        field_simp at h1 ⊢
        linarith
    rw [equal t ht]
    rw [equal t₀ ht₀] at h0
    exact rests.trans h0

end RulesThatOnlyMultiply

/-! ### Masses as the zeros of a function

In physics the mass of a particle is a zero of a function, the one whose zeros are the masses at which the equation for
its waves has a solution. Could the masses of the electron, the muon and the tau be the zeros of a function that is as
simple as possible? This section collects five small facts around this question, all of them elementary or textbook. The
tones of a closed loop are exactly the whole numbers (`loop_tones_are_whole_numbers`). The tones of a flat closed space
with more directions never lie far apart (`flat_tones_come_in_steps`), so the electron and the muon are not two tones of
one wave there, unless at least fifteen further particles lie between the muon and the tau
(`electron_muon_tau_are_no_flat_tones`). If swapping things that are alike multiplies by a number, this number is plus
one for all swaps or minus one for all swaps (`swaps_allow_two_signs`). And Koide's relation says that the roots of the
three masses, scaled to the sum 6, are the zeros of `x³ - 6 x² + 6 x - c` (`koide_is_about_zeros`). None of this gives a
mass.
-/

section MassesAsZeros

/-- **The tones of a closed loop are exactly the whole numbers: the wave `exp(i k x)` fits on a loop of length `2 π` if
and only if `k` is a whole number.** That a wave fits means that it has the same value again after going round once.
Textbook. -/
theorem loop_tones_are_whole_numbers (k : ℝ) :
    (∀ x : ℝ, Complex.exp (Complex.I * k * (x + 2 * Real.pi)) = Complex.exp (Complex.I * k * x)) ↔
      ∃ n : ℤ, k = n := by
  constructor
  · intro h
    have h1 := h 0
    rw [Complex.ofReal_zero, zero_add, mul_zero, Complex.exp_zero, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    refine ⟨n, ?_⟩
    have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
    have h3 : (k : ℂ) = (n : ℂ) := mul_right_cancel₀ h2 (by rw [← hn]; ring)
    exact_mod_cast h3
  · rintro ⟨n, rfl⟩ x
    rw [mul_add, Complex.exp_add]
    have h1 : Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (2 * Real.pi)) = 1 :=
      Complex.exp_eq_one_iff.2 ⟨n, by push_cast; ring⟩
    rw [h1, mul_one]

/-- The mass that a particle seems to have if its own mass is `M` and it runs round in a hidden flat space with the
momentum `k`: the root of `M² + |k|²`. -/
noncomputable def toneMass {E : Type*} [NormedAddCommGroup E] (M : ℝ) (k : E) : ℝ := √(M ^ 2 + ‖k‖ ^ 2)

private theorem tone_triangle {E : Type*} [NormedAddCommGroup E] (M : ℝ) (v u : E) :
    toneMass M (v + u) ≤ toneMass M v + ‖u‖ := by
  have h0 : ‖v‖ ≤ toneMass M v := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg M])
  have h1 : 0 ≤ toneMass M v := Real.sqrt_nonneg _
  have h2 : toneMass M v ^ 2 = M ^ 2 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h3 := norm_add_le v u
  have h4 : ‖v + u‖ ^ 2 ≤ (‖v‖ + ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  nlinarith [mul_le_mul_of_nonneg_right h0 (norm_nonneg u)]

section flat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The tones of one wave on a flat closed space never lie far apart: if there are two different ones, there is an
endless list of them that rises, starts with these two and has as its member number `n` one that is at most `n` times
the sum of the two above the first.** Here `E` is the space of the momenta, with any number of directions, `Λ` is the
grid of the momenta that fit into the closed space, and the shift `a` stands for a twist that the wave gets on its way
round. The tone of a momentum is the mass of `toneMass`. Meant are the tones of one and the same wave. Waves with
another twist or another mass of their own have lists of their own. -/
theorem flat_tones_come_in_steps {Λ : AddSubgroup E} {a v w : E} (M : ℝ) (hv : v - a ∈ Λ) (hw : w - a ∈ Λ)
    (h : toneMass M v < toneMass M w) : ∃ k : ℕ → E, k 0 = v ∧ k 1 = w ∧ (∀ n, k n - a ∈ Λ) ∧
      StrictMono (fun n => toneMass M (k n)) ∧
        ∀ n, toneMass M (k n) ≤ toneMass M v + n * (toneMass M v + toneMass M w) := by
  have h1 : ‖v‖ ^ 2 < ‖w‖ ^ 2 := by
    have := (Real.sqrt_lt_sqrt_iff (by positivity)).1 h
    linarith
  have h2 : ∀ n : ℕ, ‖v + (n : ℝ) • (w - v)‖ ^ 2 = ‖v‖ ^ 2 + 2 * n * inner ℝ v (w - v) + n ^ 2 * ‖w - v‖ ^ 2 :=
    fun n => by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_natCast]
      ring
  have h3 : 0 < 2 * inner ℝ v (w - v) + ‖w - v‖ ^ 2 := by
    have h4 := h2 1
    rw [Nat.cast_one, one_smul, add_sub_cancel] at h4
    linarith
  refine ⟨fun n => v + (n : ℝ) • (w - v), by simp, by simp, fun n => ?_, strictMono_nat_of_lt_succ fun n => ?_,
    fun n => ?_⟩
  · have e : v + (n : ℝ) • (w - v) - a = (v - a) + n • ((w - a) - (v - a)) := by
      rw [Nat.cast_smul_eq_nsmul, sub_sub_sub_cancel_right]
      abel
    rw [e]
    exact Λ.add_mem hv (Λ.nsmul_mem (Λ.sub_mem hw hv) n)
  · refine Real.sqrt_lt_sqrt (by positivity) ?_
    rw [h2, h2]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg ‖w - v‖)]
  · refine (tone_triangle M v _).trans ?_
    have h5 : ‖v‖ ≤ toneMass M v := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg M])
    have h6 : ‖w‖ ≤ toneMass M w := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg M])
    rw [norm_smul, Real.norm_natCast]
    have h7 := mul_le_mul_of_nonneg_left ((norm_sub_le w v).trans (add_le_add h6 h5)) (Nat.cast_nonneg (α := ℝ) n)
    linarith

/-- **If the electron and the muon were two tones of one wave on a flat closed space, then at least fifteen further
tones of this wave would lie between the muon and the tau.** The masses are in MeV: at most 0.511 for the electron,
between 105.6 and 105.66 for the muon, and 1776 is below the mass of the tau. No such particles have been seen. For one
and the same wave, as in `flat_tones_come_in_steps`. -/
theorem electron_muon_tau_are_no_flat_tones {Λ : AddSubgroup E} {a v w : E} (M : ℝ) (hv : v - a ∈ Λ)
    (hw : w - a ∈ Λ) (electron : toneMass M v ≤ 0.511) (muon : 105.6 ≤ toneMass M w ∧ toneMass M w ≤ 105.66) :
    15 ≤ {m : ℝ | (∃ k : E, k - a ∈ Λ ∧ toneMass M k = m) ∧ toneMass M w < m ∧ m < 1776}.encard := by
  obtain ⟨k, k0, k1, hk, up, le⟩ := flat_tones_come_in_steps M hv hw (by linarith [muon.1])
  have inj : Function.Injective fun n : ℕ => toneMass M (k (n + 2)) := fun m n e =>
    Nat.add_right_cancel (up.injective e)
  have sub : (((Finset.range 15).image fun n : ℕ => toneMass M (k (n + 2)) : Finset ℝ) : Set ℝ) ⊆
      {m : ℝ | (∃ k : E, k - a ∈ Λ ∧ toneMass M k = m) ∧ toneMass M w < m ∧ m < 1776} := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hm)
    refine ⟨⟨_, hk _, rfl⟩, ?_, ?_⟩
    · have h1 := up (show 1 < n + 2 by omega)
      simpa only [k1] using h1
    · have h1 := le (n + 2)
      have h2 : ((n + 2 : ℕ) : ℝ) ≤ 16 := by exact_mod_cast (by have := Finset.mem_range.1 hn; omega : n + 2 ≤ 16)
      have h3 : 0 ≤ toneMass M v := Real.sqrt_nonneg _
      have h4 := mul_le_mul h2 (add_le_add electron muon.2) (by linarith [muon.1]) (by norm_num)
      have h5 : (16 : ℝ) * (0.511 + 105.66) = 1698.736 := by norm_num
      exact (h1.trans (add_le_add electron (h4.trans h5.le))).trans_lt (by norm_num)
  refine le_trans ?_ (Set.encard_le_encard sub)
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ inj, Finset.card_range]
  rfl

end flat

/-- **If every rearrangement of `n` things that are alike multiplies by a number, and one after the other by the
product, then there are two ways only: no rearrangement changes anything, or each swap of two things gives a minus
sign.** The first is the way of light, the second that of electrons. Textbook. It holds for plain numbers only. If a
rearrangement may act by a table, or if it matters how the things pass each other, there are more ways. -/
theorem swaps_allow_two_signs {n : ℕ} (χ : Equiv.Perm (Fin n) →* ℂˣ) :
    (∀ σ, (χ σ : ℂ) = 1) ∨ ∀ σ, (χ σ : ℂ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
  have same : ∀ i j i' j' : Fin n, i ≠ j → i' ≠ j' → χ (Equiv.swap i j) = χ (Equiv.swap i' j') :=
    fun i j i' j' h h' => by
      obtain ⟨c, hc⟩ := isConj_iff.1 (Equiv.Perm.isConj_swap h h')
      rw [← hc, map_mul, map_mul, map_inv, mul_comm (χ c), mul_inv_cancel_right]
  have two : ∀ i j : Fin n, (χ (Equiv.swap i j) : ℂ) = 1 ∨ (χ (Equiv.swap i j) : ℂ) = -1 := fun i j => by
    have h1 : χ (Equiv.swap i j) * χ (Equiv.swap i j) = 1 := by rw [← map_mul, Equiv.swap_mul_self, map_one]
    exact mul_self_eq_one_iff.1 (by rw [← Units.val_mul, h1, Units.val_one])
  by_cases h : ∃ i j : Fin n, i ≠ j ∧ (χ (Equiv.swap i j) : ℂ) = -1
  · obtain ⟨i, j, hij, h1⟩ := h
    refine Or.inr fun σ => ?_
    induction σ using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul f x y hxy ih =>
      rw [map_mul, Units.val_mul, ih, same x y i j hxy hij, h1, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy]
      simp
  · refine Or.inl fun σ => ?_
    induction σ using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul f x y hxy ih =>
      have h1 := (two x y).resolve_right fun h2 => h ⟨x, y, hxy, h2⟩
      rw [map_mul, Units.val_mul, ih, h1, one_mul]

/-- **For three numbers with the sum 6, Koide's relation says exactly that they are the zeros of a polynomial
`x³ - 6 x² + 6 x - c`.** Here `r` are the roots of the masses of the electron, the muon and the tau, scaled so that
their sum is 6, and `c` is their product. Koide's relation says that the sum of the three masses is two thirds of the
square of the sum of their roots. The second 6 is all that it says. The number `c` is left open, and nothing here says
why the relation should hold. -/
theorem koide_is_about_zeros (r : Fin 3 → ℝ) (six : r 0 + r 1 + r 2 = 6) :
    (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2) / (r 0 + r 1 + r 2) ^ 2 = 2 / 3 ↔
      ∀ x : ℝ, (x - r 0) * (x - r 1) * (x - r 2) = x ^ 3 - 6 * x ^ 2 + 6 * x - r 0 * r 1 * r 2 := by
  have e : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 = 36 - 2 * (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) := by
    have h1 : (r 0 + r 1 + r 2) ^ 2 = 36 := by rw [six]; norm_num
    linarith
  rw [six, e, div_eq_iff (by norm_num)]
  constructor
  · intro h x
    have h2 : r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = 6 := by linarith
    linear_combination (-x ^ 2) * six + x * h2
  · intro h
    have h1 := h 1
    have h2 : r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = 6 := by linear_combination h1 + six
    linarith

end MassesAsZeros

/-! ### What a rule can fix, and basic numbers

The section on rules that only multiply treats one product at a time. Here a rule may say anything about the numbers of
a world: several products at once, sums and differences, or whatever else. Only one thing is asked of it: a world that
obeys it at one energy obeys it at every energy (`StaysRight`). Does such a rule fix a product of powers of masses and
strengths, so that the product has the same value in all worlds near ours that obey the rule? To first order in the
Standard Model and in worlds like ours it does not, if the rule either does not name the mixing of the quarks or names
nothing else (`steady_rules_fix_no_product`). So no rule of this kind says how many times heavier the muon is than the
electron. Several products cannot keep their values together either, if all of them are about masses and strengths or
all of them about the sizes of the mixing (`no_products_hold_together`).

This answers a question about basic numbers. Could all masses and strengths be fixed powers of one number, or of a few,
at every energy (`ArePowers`)? The basic numbers may change with the energy in any way, and only the exponents and the
factors in front are fixed. If there are fewer basic numbers than masses and strengths, some product of powers of the
masses and strengths no longer contains any basic number, and the rule fixes it. So there are never fewer: each mass and
each strength needs a basic number of its own (`every_number_needs_a_basic_one`). The same holds for the sizes of the
nine entries of the quarks' mixing, although they depend on four numbers only (`every_size_needs_a_basic_one`).

For the strengths of the three forces, and for the mass ratios of the electron, the muon and the tau, one single world
is enough. Along its history no product of powers of the three strengths keeps its value if the weak and the strong
force do not change in step (`strengths_keep_no_product`), and no product of powers of these mass ratios if the three
masses are different (`lepton_ratios_keep_no_product`). So the three strengths of such a world need three basic numbers
(`strengths_need_basic_numbers`). In particular not even a rule that names the mixing of the quarks fixes the ratio of
two strengths, or of two of these three masses.

Three things are not covered. Rules that tie the mixing of the quarks to masses or strengths may fix a product, as far
as this section knows. The next section shows that in a world with roughly our numbers they do not fix the ratio of two
masses. Rules for one energy are not touched; the old idea that all masses are roughly powers of one small number is
meant for one energy. And only powers are treated: with other functions one basic number is always enough in one world,
the energy itself.

The proof looks at all worlds that obey the rule. Each of them has a history that stays among them, and if the rule does
not name the mixing, the mixing can be turned a little. So what vanishes in all these worlds has a rate that vanishes as
well (`stays_zero`, `stays_zero_turned`). And if a sum over the squares of the sizes of the mixing keeps its value under
all small turnings, two rows of its weights differ by the same amount in every column (`rectangle`). Step by step this
leaves no exponent for the mixing (`no_mixing_beside`), equal exponents for the quarks of one kind (`quarks_alike`),
none for the Higgs field's own number (`no_higgs_no_total`), and none for the masses and the strengths (`nothing_left`).
If the rule names only the mixing, all masses and strengths can be changed at will, which leaves no exponent for them
(`only_mixing_left`), and `no_mixing` does the rest.
-/

section WhatRulesFix

open Matrix Filter Topology

/-- what is zero in all regular worlds that obey a rule does not change along their histories, if the rule is right at
every energy -/
private theorem stays_zero {W : Set AllNumbers} (hW : IsOpen W)
    {P : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℂ → AllNumbers → Prop} (right : StaysRight W P)
    {f : Lift → ℝ} (hf : ∀ s : Lift, s.Obeys P W → f s = 0) {s₀ : Lift} (h : s₀.Obeys P W) {f' : ℝ}
    (hd : ∀ s : ℝ → Lift, s 0 = s₀ → HasDerivAt s (s 0).change 0 → HasDerivAt (fun t => f (s t)) f' 0) : f' = 0 := by
  obtain ⟨s, h0, hs, near⟩ := obeying_history hW right h
  exact (hd s h0 hs).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (near.mono fun t ht => hf _ ht))

/-- a rule that does not name the mixing of the quarks: it may name their masses and all the other numbers -/
private abbrev Plain (Q : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ → Prop) :
    (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℂ → AllNumbers → Prop := fun u d _ x => Q u d x.2

/-- the turning of two neighbouring rows into each other, with the phase `x + i y` -/
private noncomputable def tilt (first : Bool) (x y c e : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  if first then !![(c : ℂ), e * (x + y * Complex.I), 0; -(e * (x - y * Complex.I)), c, 0; 0, 0, 1]
  else !![1, 0, 0; 0, (c : ℂ), e * (x + y * Complex.I); 0, -(e * (x - y * Complex.I)), c]

private theorem tilt_unitary (first : Bool) {x y c e : ℝ} (h1 : x ^ 2 + y ^ 2 = 1) (h2 : c ^ 2 + e ^ 2 = 1) :
    tilt first x y c e * (tilt first x y c e)ᴴ = 1 := by
  have i2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h1' : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = 1 := by exact_mod_cast h1
  have h2' : (c : ℂ) ^ 2 + (e : ℂ) ^ 2 = 1 := by exact_mod_cast h2
  ext a b
  cases first <;> fin_cases a <;> fin_cases b <;>
    simp [tilt, mul_apply, Fin.sum_univ_three, conjTranspose_apply]
  all_goals
    first
    | ring1
    | linear_combination h2' + (e : ℂ) ^ 2 * h1' - (e : ℂ) ^ 2 * (y : ℂ) ^ 2 * i2

/-- the upper one of the two rows -/
private def upper (first : Bool) : Fin 3 := if first then 0 else 1

/-- the lower one of the two rows -/
private def lower (first : Bool) : Fin 3 := if first then 1 else 2

private theorem tilted_sizes (V : Matrix (Fin 3) (Fin 3) ℂ) (first : Bool) {x y c e : ℝ} (h1 : x ^ 2 + y ^ 2 = 1)
    (h2 : c ^ 2 + e ^ 2 = 1) (M : Fin 3 → Fin 3 → ℝ) :
    ∑ i, ∑ j, ‖((tilt first x y c e)ᴴ * V) i j‖ ^ 2 * M i j = ∑ i, ∑ j, ‖V i j‖ ^ 2 * M i j +
      e ^ 2 * ∑ j, (‖V (lower first) j‖ ^ 2 - ‖V (upper first) j‖ ^ 2) * (M (upper first) j - M (lower first) j) +
      2 * (c * e) * ∑ j, (M (lower first) j - M (upper first) j) *
        (x * (star (V (upper first) j) * V (lower first) j).re -
          y * (star (V (upper first) j) * V (lower first) j).im) := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ‖V i j‖ ^ 2 * M i j), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases first
  · simp only [upper, lower, Bool.false_eq_true, ite_false, Fin.sum_univ_three, mul_apply, conjTranspose_apply, tilt,
      Complex.sq_norm, Complex.normSq_apply]
    simp
    linear_combination (M 1 j * ((V 1 j).re ^ 2 + (V 1 j).im ^ 2) + M 2 j * ((V 2 j).re ^ 2 + (V 2 j).im ^ 2)) * h2 +
      e ^ 2 * (M 1 j * ((V 2 j).re ^ 2 + (V 2 j).im ^ 2) + M 2 j * ((V 1 j).re ^ 2 + (V 1 j).im ^ 2)) * h1
  · simp only [upper, lower, ite_true, Fin.sum_univ_three, mul_apply, conjTranspose_apply, tilt,
      Complex.sq_norm, Complex.normSq_apply]
    simp
    linear_combination (M 0 j * ((V 0 j).re ^ 2 + (V 0 j).im ^ 2) + M 1 j * ((V 1 j).re ^ 2 + (V 1 j).im ^ 2)) * h2 +
      e ^ 2 * (M 0 j * ((V 1 j).re ^ 2 + (V 1 j).im ^ 2) + M 1 j * ((V 0 j).re ^ 2 + (V 0 j).im ^ 2)) * h1

/-- the world whose first turning is changed like this, by the angle `θ` -/
private noncomputable def Lift.tilted (s : Lift) (first : Bool) (x y θ : ℝ) : Lift :=
  (Function.update s.1 0 fun a b => (s.turning 0 * tilt first x y (Real.cos θ) (Real.sin θ)) a b, s.2)

private theorem tilted_mixing (s : Lift) (first : Bool) (x y θ : ℝ) :
    (s.tilted first x y θ).mixing = (tilt first x y (Real.cos θ) (Real.sin θ))ᴴ * s.mixing := by
  change (s.turning 0 * tilt first x y (Real.cos θ) (Real.sin θ))ᴴ * s.turning 1 = _
  rw [conjTranspose_mul, Matrix.mul_assoc]
  rfl

private theorem tilted_zero (s : Lift) (first : Bool) (x y : ℝ) : s.tilted first x y 0 = s := by
  have h1 : tilt first x y (Real.cos 0) (Real.sin 0) = 1 := by
    rw [Real.cos_zero, Real.sin_zero]
    ext a b
    cases first <;> fin_cases a <;> fin_cases b <;> simp [tilt]
  refine Prod.ext ?_ rfl
  rw [Lift.tilted, h1, Matrix.mul_one]
  exact Function.update_eq_self 0 s.1

private theorem tilted_continuous (s : Lift) (first : Bool) (x y : ℝ) : Continuous (s.tilted first x y) := by
  have h1 : ∀ a b, Continuous fun θ : ℝ => tilt first x y (Real.cos θ) (Real.sin θ) a b := fun a b => by
    cases first <;> fin_cases a <;> fin_cases b <;> simp [tilt] <;> fun_prop
  refine Continuous.prodMk (Continuous.update continuous_const 0 ?_) continuous_const
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [mul_apply]
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (h1 k b)

/-- a small turning of the mixing keeps every rule that does not name the mixing -/
private theorem tilted_obeys {W : Set AllNumbers} (hW : IsOpen W)
    {Q : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ → Prop}
    {s : Lift} (h : s.Obeys (Plain Q) W) (first : Bool) {x y : ℝ} (h1 : x ^ 2 + y ^ 2 = 1) :
    ∀ᶠ θ in 𝓝 (0 : ℝ), (s.tilted first x y θ).Obeys (Plain Q) W := by
  have h2 : ∀ᶠ θ in 𝓝 (0 : ℝ), (s.tilted first x y θ).Regular W :=
    (tilted_continuous s first x y).continuousAt.eventually (by rw [tilted_zero]; exact regular_near hW h.regular)
  filter_upwards [h2] with θ hθ
  refine ⟨hθ, fun n => ?_, h.holds⟩
  by_cases hn : n = 0
  · subst hn
    have h3 := tilt_unitary first h1 (Real.cos_sq_add_sin_sq θ)
    change s.turning 0 * tilt first x y (Real.cos θ) (Real.sin θ) *
      (s.turning 0 * tilt first x y (Real.cos θ) (Real.sin θ))ᴴ = 1
    rw [conjTranspose_mul]
    calc _ = s.turning 0 * (tilt first x y (Real.cos θ) (Real.sin θ) *
          (tilt first x y (Real.cos θ) (Real.sin θ))ᴴ) * (s.turning 0)ᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h3, Matrix.mul_one, h.turns 0]
  · have h3 : (s.tilted first x y θ).turning n = s.turning n := congrArg of (Function.update_of_ne hn _ s.1)
    rw [h3]
    exact h.turns n

/-- three real weights for the sides of an open triangle, each of them turned by the same angle: if the weighted sum
vanishes for every angle, the weights are equal -/
private theorem even_weights {V : Matrix (Fin 3) (Fin 3) ℂ} (hV : V * Vᴴ = 1) (odd : oddMixing V ≠ 0) {i k : Fin 3}
    (hik : i ≠ k) {f : Fin 3 → ℝ} (key : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      ∑ j, f j * (x * (star (V i j) * V k j).re - y * (star (V i j) * V k j).im) = 0) (j : Fin 3) : f j = f 2 := by
  obtain ⟨z, hz⟩ : ∃ z : Fin 3 → ℂ, ∀ j, z j = star (V i j) * V k j := ⟨_, fun _ => rfl⟩
  have closed := triangle_closes hV hik
  have opened := triangles_open hV odd hik
  simp only [← hz] at closed opened key
  have e1 := key 1 0 (by norm_num)
  have e2 := key 0 1 (by norm_num)
  have c1 := congrArg Complex.re closed
  have c2 := congrArg Complex.im closed
  simp only [Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im] at c1 c2
  simp only [Fin.sum_univ_three, one_mul, zero_mul, sub_zero, zero_sub] at e1 e2
  have area : (z 0).im * (z 1).re - (z 0).re * (z 1).im ≠ 0 := by
    intro h1
    refine opened ?_
    rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    linarith
  have r2 : (z 2).re = -((z 0).re + (z 1).re) := by linarith
  have i2 : (z 2).im = -((z 0).im + (z 1).im) := by linarith
  rw [r2] at e1
  rw [i2] at e2
  have f0 : f 0 = f 2 := by
    have h1 : (f 0 - f 2) * ((z 0).im * (z 1).re - (z 0).re * (z 1).im) = 0 := by
      linear_combination -(z 1).re * e2 - (z 1).im * e1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right area)
  have f1 : f 1 = f 2 := by
    have h1 : (f 1 - f 2) * ((z 0).im * (z 1).re - (z 0).re * (z 1).im) = 0 := by
      linear_combination (z 0).re * e2 + (z 0).im * e1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right area)
  fin_cases j
  · exact f0
  · exact f1
  · rfl

/-- **The rectangle rule.** If a sum over the squares of the sizes of the mixing, with fixed weights, is the same in all
worlds that obey a rule without the mixing and have the same masses and strengths, then two rows of the weights differ
by the same amount in every column. -/
private theorem rectangle {W : Set AllNumbers} (hW : IsOpen W)
    {Q : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ → Prop}
    {s : Lift} (h : s.Obeys (Plain Q) W) {c : ℝ} {M : Fin 3 → Fin 3 → ℝ}
    (hM : ∀ s' : Lift, s'.Obeys (Plain Q) W → s'.2 = s.2 → c + ∑ i, ∑ j, ‖s'.mixing i j‖ ^ 2 * M i j = 0)
    (i k j l : Fin 3) :
    M i j - M k j = M i l - M k l := by
  have step : ∀ first j, M (lower first) j - M (upper first) j = M (lower first) 2 - M (upper first) 2 := by
    intro first
    obtain ⟨f, hf⟩ : ∃ f : Fin 3 → ℝ, ∀ j, f j = M (lower first) j - M (upper first) j := ⟨_, fun _ => rfl⟩
    have hne : upper first ≠ lower first := by cases first <;> decide
    intro j
    rw [← hf, ← hf]
    refine even_weights (mixing_unitary h.turns).1 h.regular.odd hne (fun x y h1 => ?_) j
    obtain ⟨ε, hε, near⟩ := Metric.eventually_nhds_iff.1 (tilted_obeys hW h first h1)
    obtain ⟨θ, h2, h3, h4⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < ε ∧ θ < Real.pi / 2 :=
      ⟨min ε (Real.pi / 2) / 2, by have := lt_min hε (half_pos Real.pi_pos); linarith, by
        have := lt_min hε (half_pos Real.pi_pos); linarith [min_le_left ε (Real.pi / 2)], by
        have := lt_min hε (half_pos Real.pi_pos); linarith [min_le_right ε (Real.pi / 2)]⟩
    have a1 := hM _ (near (y := θ) (by rwa [Real.dist_eq, sub_zero, abs_of_pos h2])) rfl
    have a2 := hM _ (near (y := -θ) (by rwa [Real.dist_eq, sub_zero, abs_neg, abs_of_pos h2])) rfl
    rw [tilted_mixing, tilted_sizes _ _ h1 (Real.cos_sq_add_sin_sq _)] at a1 a2
    rw [Real.cos_neg, Real.sin_neg] at a2
    simp only [← hf] at a1 a2
    have h5 : (4 * (Real.cos θ * Real.sin θ)) * ∑ j, f j * (x * (star (s.mixing (upper first) j) *
        s.mixing (lower first) j).re - y * (star (s.mixing (upper first) j) * s.mixing (lower first) j).im) = 0 := by
      linear_combination a1 - a2
    have h6 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h4⟩
    have h7 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h2 (by linarith [Real.pi_pos])
    exact (mul_eq_zero.1 h5).resolve_left (by positivity)
  have s0 := step true
  have s1 := step false
  simp only [upper, lower, ite_true, Bool.false_eq_true, ite_false] at s0 s1
  have a0 := s0 j
  have a1 := s1 j
  have b0 := s0 l
  have b1 := s1 l
  fin_cases i <;> fin_cases k <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- the numbers by which the three strengths change, to first order in the Standard Model -/
private noncomputable def pace : Fin 3 → ℝ := ![41 / 10, -19 / 6, -7]

/-- the weighted sum of the powers of three masses or strengths -/
private def powerSum (z : (Fin 4 → Fin 3 → ℝ) × ℝ) (n : Fin 4) (a : Fin 3 → ℝ) (m : ℕ) : ℝ := ∑ i, a i * z.1 n i ^ m

/-- the sum of the squares of all masses -/
private def squareTotal (z : (Fin 4 → Fin 3 → ℝ) × ℝ) : ℝ :=
  3 * powerSum z 0 1 2 + 3 * powerSum z 1 1 2 + powerSum z 2 1 2

/-- the sum of the fourth powers of all masses -/
private def fourthTotal (z : (Fin 4 → Fin 3 → ℝ) × ℝ) : ℝ :=
  3 * powerSum z 0 1 4 + 3 * powerSum z 1 1 4 + powerSum z 2 1 4

private noncomputable def upPart (z : (Fin 4 → Fin 3 → ℝ) × ℝ) : ℝ :=
  squareTotal z - (17 / 20 * z.1 3 0 ^ 2 + 9 / 4 * z.1 3 1 ^ 2 + 8 * z.1 3 2 ^ 2)

private noncomputable def downPart (z : (Fin 4 → Fin 3 → ℝ) × ℝ) : ℝ :=
  squareTotal z - (1 / 4 * z.1 3 0 ^ 2 + 9 / 4 * z.1 3 1 ^ 2 + 8 * z.1 3 2 ^ 2)

private noncomputable def leptonCommon (z : (Fin 4 → Fin 3 → ℝ) × ℝ) : ℝ :=
  squareTotal z - 9 / 4 * z.1 3 0 ^ 2 - 9 / 4 * z.1 3 1 ^ 2

private noncomputable def higgsPart (z : (Fin 4 → Fin 3 → ℝ) × ℝ) : ℝ :=
  12 * z.2 ^ 2 - (9 / 5 * z.1 3 0 ^ 2 + 9 * z.1 3 1 ^ 2) * z.2 + 27 / 100 * z.1 3 0 ^ 4 +
    9 / 10 * z.1 3 0 ^ 2 * z.1 3 1 ^ 2 + 9 / 4 * z.1 3 1 ^ 4 + 4 * squareTotal z * z.2 - 4 * fourthTotal z

/-- powers of the masses of both kinds of quarks, summed with the squares of the sizes of the mixing -/
private noncomputable def Lift.meet (s : Lift) (m n : ℕ) : ℝ :=
  ∑ i, ∑ j, ‖s.mixing i j‖ ^ 2 * (s.2.1 0 i ^ m * s.2.1 1 j ^ n)

private theorem parts_of_lift (s : Lift) : s.upCommon = upPart s.2 ∧ s.downCommon = downPart s.2 ∧
    s.total = squareTotal s.2 ∧ s.higgsMove = higgsPart s.2 := by
  have h1 : s.total = squareTotal s.2 := by
    simp only [Lift.total, squareTotal, powerSum, Pi.one_apply, one_mul]
  have h2 : s.fourth = fourthTotal s.2 := by
    simp only [Lift.fourth, fourthTotal, powerSum, Pi.one_apply, one_mul]
  exact ⟨by rw [Lift.upCommon, upPart, h1], by rw [Lift.downCommon, downPart, h1], h1,
    by rw [Lift.higgsMove, higgsPart, h1, h2]⟩

private theorem up_sums_move {s : ℝ → Lift} {t : ℝ} (h : HasDerivAt s (s t).change t) (a : Fin 3 → ℝ) (m : ℕ) :
    HasDerivAt (fun x => powerSum (s x).2 0 a m) (m * (3 / 2 * powerSum (s t).2 0 a (m + 2) -
      3 / 2 * ∑ i, ∑ j, ‖(s t).mixing i j‖ ^ 2 * (a i * (s t).2.1 0 i ^ m * (s t).2.1 1 j ^ 2) +
        upPart (s t).2 * powerSum (s t).2 0 a m)) t := by
  refine (HasDerivAt.fun_sum fun i _ => ((number_moves h 0 i).fun_pow m).const_mul (a i)).congr_deriv ?_
  have h1 : ∀ i, (s t).change.2.1 0 i = (3 / 2 * ((s t).2.1 0 i ^ 2 -
      ∑ l, ‖(s t).mixing i l‖ ^ 2 * (s t).2.1 1 l ^ 2) + upPart (s t).2) * (s t).2.1 0 i := fun i => by
    rw [← (seen_diagonal (s t) i).1, ← (parts_of_lift (s t)).1]; rfl
  simp only [h1, powerSum, Fin.sum_univ_three]
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel]
    push_cast
    ring

private theorem down_sums_move {s : ℝ → Lift} {t : ℝ} (h : HasDerivAt s (s t).change t) (a : Fin 3 → ℝ) (m : ℕ) :
    HasDerivAt (fun x => powerSum (s x).2 1 a m) (m * (3 / 2 * powerSum (s t).2 1 a (m + 2) -
      3 / 2 * ∑ i, ∑ j, ‖(s t).mixing i j‖ ^ 2 * ((s t).2.1 0 i ^ 2 * (a j * (s t).2.1 1 j ^ m)) +
        downPart (s t).2 * powerSum (s t).2 1 a m)) t := by
  refine (HasDerivAt.fun_sum fun i _ => ((number_moves h 1 i).fun_pow m).const_mul (a i)).congr_deriv ?_
  have h1 : ∀ i, (s t).change.2.1 1 i = (3 / 2 * ((s t).2.1 1 i ^ 2 -
      ∑ l, ‖(s t).mixing l i‖ ^ 2 * (s t).2.1 0 l ^ 2) + downPart (s t).2) * (s t).2.1 1 i := fun i => by
    rw [← (seen_diagonal (s t) i).2, ← (parts_of_lift (s t)).2.1]; rfl
  simp only [h1, powerSum, Fin.sum_univ_three]
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel]
    push_cast
    ring

private theorem lepton_sums_move {s : ℝ → Lift} {t : ℝ} (h : HasDerivAt s (s t).change t) (a : Fin 3 → ℝ) (m : ℕ) :
    HasDerivAt (fun x => powerSum (s x).2 2 a m) (m * (3 / 2 * powerSum (s t).2 2 a (m + 2) +
      leptonCommon (s t).2 * powerSum (s t).2 2 a m)) t := by
  refine (HasDerivAt.fun_sum fun i _ => ((number_moves h 2 i).fun_pow m).const_mul (a i)).congr_deriv ?_
  have h1 : ∀ i, (s t).change.2.1 2 i =
      (3 / 2 * (s t).2.1 2 i ^ 2 + leptonCommon (s t).2) * (s t).2.1 2 i := fun i => by
    rw [leptonCommon, ← (parts_of_lift (s t)).2.2.1]; rfl
  simp only [h1, powerSum, Fin.sum_univ_three]
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel]
    push_cast
    ring

private theorem strength_moves {s : ℝ → Lift} {t : ℝ} (h : HasDerivAt s (s t).change t) (i : Fin 3) (m : ℕ) :
    HasDerivAt (fun x => (s x).2.1 3 i ^ m) (m * pace i * (s t).2.1 3 i ^ (m + 2)) t := by
  refine ((number_moves h 3 i).fun_pow m).congr_deriv ?_
  change m * (s t).2.1 3 i ^ (m - 1) * (pace i * (s t).2.1 3 i ^ 3) = _
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel]
    ring

private theorem strength_sums_move {s : ℝ → Lift} {t : ℝ} (h : HasDerivAt s (s t).change t) (a : Fin 3 → ℝ) (m : ℕ) :
    HasDerivAt (fun x => powerSum (s x).2 3 a m) (m * powerSum (s t).2 3 (pace * a) (m + 2)) t := by
  refine (HasDerivAt.fun_sum fun i _ => (strength_moves h i m).const_mul (a i)).congr_deriv ?_
  rw [powerSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.mul_apply]; ring

private theorem number_of_higgs_moves {s : ℝ → Lift} {t : ℝ} (h : HasDerivAt s (s t).change t) :
    HasDerivAt (fun x => (s x).2.2) (higgsPart (s t).2) t := by
  rw [← (parts_of_lift (s t)).2.2.2]
  exact higgs_moves h

/-- the sums over the masses of one kind, without weights -/
private theorem plain_sums_move {s : ℝ → Lift} {t : ℝ} (h : HasDerivAt s (s t).change t) (m : ℕ) :
    HasDerivAt (fun x => powerSum (s x).2 0 1 m) (m * (3 / 2 * powerSum (s t).2 0 1 (m + 2) -
      3 / 2 * (s t).meet m 2 + upPart (s t).2 * powerSum (s t).2 0 1 m)) t ∧
    HasDerivAt (fun x => powerSum (s x).2 1 1 m) (m * (3 / 2 * powerSum (s t).2 1 1 (m + 2) -
      3 / 2 * (s t).meet 2 m + downPart (s t).2 * powerSum (s t).2 1 1 m)) t := by
  constructor
  · refine (up_sums_move h 1 m).congr_deriv ?_
    simp only [Lift.meet, Pi.one_apply, one_mul]
  · refine (down_sums_move h 1 m).congr_deriv ?_
    simp only [Lift.meet, Pi.one_apply, one_mul]

private theorem square_total_moves {s : ℝ → Lift} {t : ℝ} (h : HasDerivAt s (s t).change t) :
    HasDerivAt (fun x => squareTotal (s x).2) (9 * powerSum (s t).2 0 1 4 + 9 * powerSum (s t).2 1 1 4 +
      3 * powerSum (s t).2 2 1 4 + 6 * upPart (s t).2 * powerSum (s t).2 0 1 2 +
      6 * downPart (s t).2 * powerSum (s t).2 1 1 2 + 2 * leptonCommon (s t).2 * powerSum (s t).2 2 1 2 -
      18 * (s t).meet 2 2) t := by
  refine ((((plain_sums_move h 2).1.const_mul 3).fun_add ((plain_sums_move h 2).2.const_mul 3)).fun_add
    (lepton_sums_move h 1 2)).congr_deriv ?_
  norm_num
  ring

private theorem fourth_total_moves {s : ℝ → Lift} {t : ℝ} (h : HasDerivAt s (s t).change t) :
    HasDerivAt (fun x => fourthTotal (s x).2) (18 * powerSum (s t).2 0 1 6 + 18 * powerSum (s t).2 1 1 6 +
      6 * powerSum (s t).2 2 1 6 + 12 * upPart (s t).2 * powerSum (s t).2 0 1 4 +
      12 * downPart (s t).2 * powerSum (s t).2 1 1 4 + 4 * leptonCommon (s t).2 * powerSum (s t).2 2 1 4 -
      18 * (s t).meet 4 2 - 18 * (s t).meet 2 4) t := by
  refine ((((plain_sums_move h 4).1.const_mul 3).fun_add ((plain_sums_move h 4).2.const_mul 3)).fun_add
    (lepton_sums_move h 1 4)).congr_deriv ?_
  norm_num
  ring

/-- the change of `squareTotal` without the part that belongs to the mixing -/
private noncomputable def squareTurn (z : (Fin 4 → Fin 3 → ℝ) × ℝ) : ℝ :=
  9 * powerSum z 0 1 4 + 9 * powerSum z 1 1 4 + 3 * powerSum z 2 1 4 + 6 * upPart z * powerSum z 0 1 2 +
    6 * downPart z * powerSum z 1 1 2 + 2 * leptonCommon z * powerSum z 2 1 2

/-- the change of `higgsPart` without the part that belongs to the mixing -/
private noncomputable def higgsTurn (z : (Fin 4 → Fin 3 → ℝ) × ℝ) : ℝ :=
  24 * z.2 * higgsPart z - (18 / 5 * (pace 0 * z.1 3 0 ^ 4) + 18 * (pace 1 * z.1 3 1 ^ 4)) * z.2 -
    (9 / 5 * z.1 3 0 ^ 2 + 9 * z.1 3 1 ^ 2) * higgsPart z + 27 / 25 * (pace 0 * z.1 3 0 ^ 6) +
    9 / 5 * (pace 0 * z.1 3 0 ^ 4 * z.1 3 1 ^ 2 + z.1 3 0 ^ 2 * (pace 1 * z.1 3 1 ^ 4)) +
    9 * (pace 1 * z.1 3 1 ^ 6) + 4 * squareTurn z * z.2 + 4 * squareTotal z * higgsPart z -
    4 * (18 * powerSum z 0 1 6 + 18 * powerSum z 1 1 6 + 6 * powerSum z 2 1 6 + 12 * upPart z * powerSum z 0 1 4 +
      12 * downPart z * powerSum z 1 1 4 + 4 * leptonCommon z * powerSum z 2 1 4)

private theorem higgs_part_moves {s : ℝ → Lift} {t : ℝ} (h : HasDerivAt s (s t).change t) :
    HasDerivAt (fun x => higgsPart (s x).2) (higgsTurn (s t).2 - 72 * (s t).2.2 * (s t).meet 2 2 +
      72 * (s t).meet 4 2 + 72 * (s t).meet 2 4) t := by
  have l := number_of_higgs_moves h
  have g := strength_moves h
  refine (((((((l.fun_pow 2).const_mul 12).fun_sub ((((g 0 2).const_mul (9 / 5)).fun_add
    ((g 1 2).const_mul 9)).fun_mul l)).fun_add ((g 0 4).const_mul (27 / 100))).fun_add
      (((g 0 2).const_mul (9 / 10)).fun_mul (g 1 2))).fun_add ((g 1 4).const_mul (9 / 4))).fun_add
        (((square_total_moves h).const_mul 4).fun_mul l)).fun_sub ((fourth_total_moves h).const_mul 4)
    |>.congr_deriv ?_
  rw [higgsTurn, squareTurn]
  push_cast
  ring

/-- **Three sums that keep the balance of the mixing have no weight.** -/
private theorem meets_vanish {W : Set AllNumbers} (hW : IsOpen W)
    {Q : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ → Prop}
    {s : Lift} (h : s.Obeys (Plain Q) W) {c α β γ : ℝ}
    (hm : ∀ s' : Lift, s'.Obeys (Plain Q) W → s'.2 = s.2 →
      c + α * s'.meet 2 2 + β * s'.meet 4 2 + γ * s'.meet 2 4 = 0) : α = 0 ∧ β = 0 ∧ γ = 0 := by
  have h1 := rectangle hW h (c := c) (M := fun i j => α * (s.2.1 0 i ^ 2 * s.2.1 1 j ^ 2) +
    β * (s.2.1 0 i ^ 4 * s.2.1 1 j ^ 2) + γ * (s.2.1 0 i ^ 2 * s.2.1 1 j ^ 4)) (fun s' h' e => by
      refine Eq.trans ?_ (hm s' h' e)
      simp only [Lift.meet, e, Fin.sum_univ_three]
      ring)
  have h2 : ∀ i k j l, i ≠ k → j ≠ l →
      α + β * (s.2.1 0 i ^ 2 + s.2.1 0 k ^ 2) + γ * (s.2.1 1 j ^ 2 + s.2.1 1 l ^ 2) = 0 := by
    intro i k j l hik hjl
    have h3 : (s.2.1 0 i ^ 2 - s.2.1 0 k ^ 2) * ((s.2.1 1 j ^ 2 - s.2.1 1 l ^ 2) *
        (α + β * (s.2.1 0 i ^ 2 + s.2.1 0 k ^ 2) + γ * (s.2.1 1 j ^ 2 + s.2.1 1 l ^ 2))) = 0 := by
      linear_combination h1 i k j l
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (h.regular.up.squares hik)))).resolve_left
      (sub_ne_zero.2 (h.regular.down.squares hjl))
  have a := h2 0 1 0 1 (by decide) (by decide)
  have b := h2 1 2 0 1 (by decide) (by decide)
  have c := h2 0 1 1 2 (by decide) (by decide)
  have hβ : β = 0 := by
    have h3 : β * (s.2.1 0 0 ^ 2 - s.2.1 0 2 ^ 2) = 0 := by linear_combination a - b
    exact (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 (h.regular.up.squares (by decide)))
  have hγ : γ = 0 := by
    have h3 : γ * (s.2.1 1 0 ^ 2 - s.2.1 1 2 ^ 2) = 0 := by linear_combination a - c
    exact (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 (h.regular.down.squares (by decide)))
  rw [hβ, hγ] at a
  exact ⟨by linarith, hβ, hγ⟩

/-- If a rule without the mixing is right at every energy and some regular world obeys it, then a regular world in which
the Higgs field's own number is not zero obeys it. -/
private theorem number_not_always_zero {W : Set AllNumbers} (hW : IsOpen W)
    {Q : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ → Prop}
    (right : StaysRight W (Plain Q)) {s : Lift} (h : s.Obeys (Plain Q) W) :
    ∃ s' : Lift, s'.Obeys (Plain Q) W ∧ s'.2.2 ≠ 0 := by
  by_contra hne
  have flat : ∀ s' : Lift, s'.Obeys (Plain Q) W → s'.2.2 = 0 := fun s' h' => by
    by_contra h1
    exact hne ⟨s', h', h1⟩
  have rest : ∀ s' : Lift, s'.Obeys (Plain Q) W → higgsPart s'.2 = 0 := fun s' h' =>
    stays_zero hW right (f := fun s => s.2.2) flat h' fun p p0 hp => by
      rw [← p0]
      exact number_of_higgs_moves hp
  have h1 := meets_vanish hW h (c := higgsTurn s.2) (α := 0) (β := 72) (γ := 72) fun s' h' e => by
    have h2 := stays_zero hW right (f := fun s => higgsPart s.2) rest h' fun p p0 hp => by
      have h3 := higgs_part_moves hp
      rw [p0] at h3
      exact h3
    rw [flat s' h', mul_zero, zero_mul, sub_zero, e] at h2
    rw [zero_mul, add_zero]
    exact h2
  exact absurd h1.2.1 (by norm_num)

/-- the rate of a rule that does not name the mixing -/
private theorem plain_rate {r : PowerRule} (h0 : r.mixing = 0) (s : Lift) : s.rate r =
    ∑ k, s.2.1 0 k ^ 2 * r.upPull s.mixing k + ∑ l, s.2.1 1 l ^ 2 * r.downPull s.mixing l +
      (∑ k, s.2.1 2 k ^ 2 * r.leptonPull k + ∑ l, s.2.1 3 l ^ 2 * r.strengthPull l) +
        r.higgs * (higgsPart s.2 / s.2.2) := by
  rw [Lift.rate, quarkRate, restRate, (parts_of_lift s).2.2.2]
  simp only [tug, downWeights, upWeights, h0, Pi.zero_apply, zero_div, zero_mul, Finset.sum_const_zero, mul_zero,
    add_zero]

/-- three different numbers, none of them zero: weights whose first three sums of powers vanish are zero -/
private theorem three_powers {s B : Fin 3 → ℝ} (h0 : ∀ i, B i ≠ 0) (hB : Function.Injective B)
    (h1 : ∑ i, s i * B i = 0) (h2 : ∑ i, s i * B i ^ 2 = 0) (h3 : ∑ i, s i * B i ^ 3 = 0) : s = 0 := by
  have h := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := fun i => s i * B i) hB (fun n => by
    fin_cases n
    · simpa using h1
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h2
      simp only [pow_one]
      ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h3
      simp only
      ring)
  exact funext fun i => (mul_eq_zero.1 (congrFun h i)).resolve_right (h0 i)

/-- a function that is zero on a stretch has the derivative zero there -/
private theorem zero_on_stretch {f : ℝ → ℝ} {f' t₁ t₂ t : ℝ} (h : ∀ s ∈ Set.Ioo t₁ t₂, f s = 0)
    (ht : t ∈ Set.Ioo t₁ t₂) (hf : HasDerivAt f f' t) : f' = 0 :=
  hf.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => h s hs))

private theorem pace_nonzero (i : Fin 3) : pace i ≠ 0 := by
  fin_cases i <;> norm_num [pace]

/-- the three numbers by which the strengths change are different, if the weak and the strong force are not in step -/
private theorem paces_apart {g : Fin 3 → ℝ} (pos : ∀ i, 0 < g i) (apart : 19 / 6 * g 1 ^ 2 ≠ 7 * g 2 ^ 2) :
    (∀ i, pace i * g i ^ 2 ≠ 0) ∧ Function.Injective fun i => pace i * g i ^ 2 := by
  have p := fun i => pow_pos (pos i) 2
  have p0 := p 0
  have p1 := p 1
  have p2 := p 2
  refine ⟨fun i => mul_ne_zero (pace_nonzero i) (p i).ne', fun i k hik => ?_⟩
  by_contra hne
  fin_cases i <;> fin_cases k <;>
    simp only [pace, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, cons_val_zero, cons_val_one, cons_val] at hik hne <;>
    first | exact hne trivial | nlinarith | exact apart (by linarith)

/-- how the square of the size of one entry changes when two neighbouring rows are turned into each other -/
private theorem tilted_size_moves (s : Lift) (first : Bool) {x y : ℝ} (h1 : x ^ 2 + y ^ 2 = 1) (i j : Fin 3) :
    HasDerivAt (fun θ => ‖(s.tilted first x y θ).mixing i j‖ ^ 2)
      (2 * (((if lower first = i then 1 else 0) - if upper first = i then 1 else 0) *
        (x * (star (s.mixing (upper first) j) * s.mixing (lower first) j).re -
          y * (star (s.mixing (upper first) j) * s.mixing (lower first) j).im))) 0 := by
  have h2 : ∀ N : Fin 3 → Fin 3 → ℝ, ∑ a, ∑ b, N a b * (if a = i ∧ b = j then (1 : ℝ) else 0) = N i j := fun N => by
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by simp [ha]
    · simp
  have h3 := fun θ => tilted_sizes s.mixing first h1 (Real.cos_sq_add_sin_sq θ)
    fun a b => if a = i ∧ b = j then 1 else 0
  simp only [h2 fun a b => ‖s.mixing a b‖ ^ 2] at h3
  have h4 := fun θ => (congrArg (fun N : Matrix (Fin 3) (Fin 3) ℂ => ‖N i j‖ ^ 2) (tilted_mixing s first x y θ)).trans
    ((h2 fun a b => ‖((tilt first x y (Real.cos θ) (Real.sin θ))ᴴ * s.mixing) a b‖ ^ 2).symm.trans (h3 θ))
  have h5 := (((Real.hasDerivAt_sin 0).fun_pow 2).mul_const (∑ b, (‖s.mixing (lower first) b‖ ^ 2 -
    ‖s.mixing (upper first) b‖ ^ 2) * ((if upper first = i ∧ b = j then (1 : ℝ) else 0) -
      if lower first = i ∧ b = j then 1 else 0))).const_add (‖s.mixing i j‖ ^ 2)
  have h6 := (((Real.hasDerivAt_cos 0).fun_mul (Real.hasDerivAt_sin 0)).const_mul 2).mul_const
    (∑ b, ((if lower first = i ∧ b = j then (1 : ℝ) else 0) - if upper first = i ∧ b = j then 1 else 0) *
      (x * (star (s.mixing (upper first) b) * s.mixing (lower first) b).re -
        y * (star (s.mixing (upper first) b) * s.mixing (lower first) b).im))
  refine ((h5.fun_add h6).congr_of_eventuallyEq (Eventually.of_forall h4)).congr_deriv ?_
  have h7 : ∑ b, ((if lower first = i ∧ b = j then (1 : ℝ) else 0) - if upper first = i ∧ b = j then 1 else 0) *
      (x * (star (s.mixing (upper first) b) * s.mixing (lower first) b).re -
        y * (star (s.mixing (upper first) b) * s.mixing (lower first) b).im) =
      ((if lower first = i then 1 else 0) - if upper first = i then 1 else 0) *
        (x * (star (s.mixing (upper first) j) * s.mixing (lower first) j).re -
          y * (star (s.mixing (upper first) j) * s.mixing (lower first) j).im) := by
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
    simp only [and_true]
  rw [h7, Real.sin_zero, Real.cos_zero, show 2 - 1 = 1 from rfl, pow_one]
  ring

/-- turning two neighbouring rows into each other leaves the third row as it is -/
private theorem tilted_other_row (s : Lift) (x y θ : ℝ) (j : Fin 3) :
    (s.tilted false x y θ).mixing 0 j = s.mixing 0 j := by
  rw [tilted_mixing, mul_apply, Fin.sum_univ_three]
  simp [tilt]

section turned

variable {W : Set AllNumbers} {Q : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ → Prop}

/-- what is zero in all regular worlds that obey a rule without the mixing does not change when the mixing is turned -/
private theorem stays_zero_turned (hW : IsOpen W) {f : Lift → ℝ}
    (hf : ∀ s : Lift, s.Obeys (Plain Q) W → f s = 0) {s : Lift} (h : s.Obeys (Plain Q) W) (first : Bool) {x y : ℝ}
    (h1 : x ^ 2 + y ^ 2 = 1) {f' : ℝ}
    (hd : HasDerivAt (fun θ => f (s.tilted first x y θ)) f' 0) : f' = 0 :=
  hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    ((tilted_obeys hW h first h1).mono fun _ hθ => hf _ hθ))

/-- If such a rule fixes a product, two neighbouring rows of the weights of the mixing differ by the same amount in each
column. -/
private theorem weights_even (hW : IsOpen W) {r : PowerRule} {K : ℝ}
    (fixes : ∀ s : Lift, s.Obeys (Plain Q) W → s.value r = K) (number : ∀ x ∈ W, x.2.2.2 ≠ 0) {s : Lift}
    (h : s.Obeys (Plain Q) W) (first : Bool) (j : Fin 3) :
    r.mixing (lower first) j / ‖s.mixing (lower first) j‖ ^ 2 -
        r.mixing (upper first) j / ‖s.mixing (upper first) j‖ ^ 2 =
      r.mixing (lower first) 2 / ‖s.mixing (lower first) 2‖ ^ 2 -
        r.mixing (upper first) 2 / ‖s.mixing (upper first) 2‖ ^ 2 := by
  refine even_weights (f := fun j => r.mixing (lower first) j / ‖s.mixing (lower first) j‖ ^ 2 -
    r.mixing (upper first) j / ‖s.mixing (upper first) j‖ ^ 2) (mixing_unitary h.turns).1 h.regular.odd
    (i := upper first) (k := lower first) (by cases first <;> decide) (fun x y h1 => ?_) j
  have size : ∀ a b, ‖s.mixing a b‖ ^ 2 ≠ 0 := fun a b => pow_ne_zero 2 (norm_ne_zero_iff.2 (h.regular.mixing a b))
  have h2 := fun a b => (((tilted_size_moves s first h1 a b).log (by rw [tilted_zero]; exact size a b)).div_const
    2).const_mul (r.mixing a b)
  have h3 := stays_zero_turned hW (f := fun s => s.logValue r - Real.log K) (fun s' h' => by
    rw [← log_of_value h'.regular (number _ h'.regular.world), fixes s' h', sub_self]) h first h1
    (((HasDerivAt.fun_sum (u := Finset.univ) fun a _ => HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      h2 a b).const_add (s.logValue r - Real.log K - ∑ a, ∑ b, r.mixing a b * Real.log ‖s.mixing a b‖)
      ).congr_of_eventuallyEq (Eventually.of_forall fun θ => by
        simp only [Real.log_pow, Lift.logValue, show (s.tilted first x y θ).2 = s.2 from rfl]
        push_cast
        simp only [mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))]
        ring))
  rw [Finset.sum_comm] at h3
  refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) h3
  rw [tilted_zero]
  cases first
  · simp [upper, lower, Fin.sum_univ_three]
    ring
  · simp [upper, lower, Fin.sum_univ_three]
    ring

/-- A row of weights is zero if the differences between its columns do not feel the turning of this row into its
neighbour. -/
private theorem row_vanishes (hW : IsOpen W) {w : Fin 3 → ℝ} {c : Lift → Fin 3 → ℝ} {first : Bool} {i : Fin 3}
    (hi : i = lower first ∨ i = upper first)
    (even : ∀ s : Lift, s.Obeys (Plain Q) W → ∀ j, w j / ‖s.mixing i j‖ ^ 2 - w 2 / ‖s.mixing i 2‖ ^ 2 = c s j)
    (same : ∀ (s : Lift) (x y θ : ℝ) (j : Fin 3), c (s.tilted first x y θ) j = c s j) {s : Lift}
    (h : s.Obeys (Plain Q) W) : w = 0 := by
  obtain ⟨z, hz⟩ : ∃ z : Fin 3 → ℂ, ∀ j, z j = star (s.mixing (upper first) j) * s.mixing (lower first) j :=
    ⟨_, fun _ => rfl⟩
  have size : ∀ a b, ‖s.mixing a b‖ ^ 2 ≠ 0 := fun a b => pow_ne_zero 2 (norm_ne_zero_iff.2 (h.regular.mixing a b))
  obtain ⟨q, hq⟩ : ∃ q : Fin 3 → ℝ, ∀ j, q j = w j / (‖s.mixing i j‖ ^ 2) ^ 2 := ⟨_, fun _ => rfl⟩
  have key : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → ∀ j, q j * (x * (z j).re - y * (z j).im) =
      q 2 * (x * (z 2).re - y * (z 2).im) := by
    intro x y h1 j
    have h2 := fun j =>
      ((tilted_size_moves s first h1 i j).fun_inv (by rw [tilted_zero]; exact size i j)).const_mul (w j)
    have h3 := stays_zero_turned hW (f := fun s => w j / ‖s.mixing i j‖ ^ 2 - w 2 / ‖s.mixing i 2‖ ^ 2 - c s j)
      (fun s' h' => sub_eq_zero.2 (even s' h' j)) h first h1
      ((((h2 j).fun_sub (h2 2)).sub_const (c s j)).congr_of_eventuallyEq (Eventually.of_forall fun θ => by
        simp only [same, div_eq_mul_inv]))
    rw [tilted_zero] at h3
    simp only [← hz] at h3
    rw [hq, hq]
    have h4 : lower first ≠ upper first := by cases first <;> decide
    rcases hi with rfl | rfl
    · rw [ite_eq_left rfl, ite_eq_right h4.symm] at h3
      linear_combination -(1 / 2) * h3
    · rw [ite_eq_left rfl, ite_eq_right h4] at h3
      linear_combination (1 / 2) * h3
  have opened := triangles_open (mixing_unitary h.turns).1 h.regular.odd
    (show upper first ≠ lower first by cases first <;> decide)
  simp only [← hz] at opened
  have a0 := key 1 0 (by norm_num) 0
  have a1 := key 1 0 (by norm_num) 1
  have b0 := key 0 1 (by norm_num) 0
  have b1 := key 0 1 (by norm_num) 1
  have area : (z 0).im * (z 1).re - (z 0).re * (z 1).im ≠ 0 := by
    intro h1
    refine opened ?_
    rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    linarith
  have q0 : q 0 = 0 := (mul_eq_zero.1 (show q 0 * ((z 0).im * (z 1).re - (z 0).re * (z 1).im) = 0 by
    linear_combination -(z 1).re * (b0 - b1) - (z 1).im * (a0 - a1))).resolve_right area
  have q1 : q 1 = 0 := (mul_eq_zero.1 (show q 1 * ((z 0).im * (z 1).re - (z 0).re * (z 1).im) = 0 by
    linear_combination -(z 0).im * (a0 - a1) - (z 0).re * (b0 - b1))).resolve_right area
  have q2 : q 2 = 0 := by
    by_contra h1
    rw [q0] at a0 b0
    have h2 : z 2 = 0 := Complex.ext
      ((mul_eq_zero.1 (show q 2 * (z 2).re = 0 by linear_combination -a0)).resolve_left h1)
      ((mul_eq_zero.1 (show q 2 * (z 2).im = 0 by linear_combination b0)).resolve_left h1)
    rw [hz] at h2
    exact mul_ne_zero (star_ne_zero.2 (h.regular.mixing _ _)) (h.regular.mixing _ _) h2
  have all : ∀ j, q j = 0 → w j = 0 := fun j h1 => by
    rw [hq] at h1
    exact (div_eq_zero_iff.1 h1).resolve_right (pow_ne_zero 2 (size i j))
  funext j
  fin_cases j
  · exact all 0 q0
  · exact all 1 q1
  · exact all 2 q2

/-- A rule without the mixing, right at every energy, fixes no product in which the mixing has an exponent. -/
private theorem no_mixing_beside (hW : IsOpen W) {r : PowerRule} {K : ℝ}
    (fixes : ∀ s : Lift, s.Obeys (Plain Q) W → s.value r = K) (number : ∀ x ∈ W, x.2.2.2 ≠ 0) {s : Lift}
    (h : s.Obeys (Plain Q) W) : r.mixing = 0 := by
  have even := fun (s' : Lift) (h' : s'.Obeys (Plain Q) W) => weights_even hW fixes number h'
  have m1 : r.mixing 1 = 0 := row_vanishes hW (first := false) (i := 1) (Or.inr rfl)
    (c := fun s j => r.mixing 0 j / ‖s.mixing 0 j‖ ^ 2 - r.mixing 0 2 / ‖s.mixing 0 2‖ ^ 2) (fun s' h' j => by
      have h1 := even s' h' true j
      simp only [upper, lower, ite_true] at h1
      linarith) (fun s' x y θ j => by simp only [tilted_other_row]) h
  have m0 : r.mixing 0 = 0 := row_vanishes hW (first := true) (i := 0) (Or.inr rfl) (c := fun _ _ => 0)
    (fun s' h' j => by
      have h1 := even s' h' true j
      simp only [upper, lower, ite_true, m1, Pi.zero_apply, zero_div] at h1
      linarith) (fun _ _ _ _ _ => rfl) h
  have m2 : r.mixing 2 = 0 := row_vanishes hW (first := false) (i := 2) (Or.inl rfl) (c := fun _ _ => 0)
    (fun s' h' j => by
      have h1 := even s' h' false j
      simp only [upper, lower, Bool.false_eq_true, ite_false, m1, Pi.zero_apply, zero_div] at h1
      linarith) (fun _ _ _ _ _ => rfl) h
  funext i
  fin_cases i
  · exact m0
  · exact m1
  · exact m2

end turned

section steps

variable {W : Set AllNumbers} {Q : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ → Prop}
  {r : PowerRule} {K : ℝ}

/-- the first relation between the exponents of the quarks -/
private theorem quark_rectangle (hW : IsOpen W) (right : StaysRight W (Plain Q)) (free : r.mixing = 0)
    (fixes : ∀ s : Lift, s.Obeys (Plain Q) W → s.value r = K) {s : Lift}
    (h : s.Obeys (Plain Q) W) (hl : s.2.2 ≠ 0) (i k j l : Fin 3) :
    (r.up i - r.up k) * (s.2.1 1 j ^ 2 - s.2.1 1 l ^ 2) +
      (r.down j - r.down l) * (s.2.1 0 i ^ 2 - s.2.1 0 k ^ 2) = 0 := by
  have h1 := rectangle hW h
    (c := ∑ k, s.2.1 0 k ^ 2 * (3 / 2 * r.up k + 3 * r.total) +
      ∑ l, s.2.1 1 l ^ 2 * (3 / 2 * r.down l + 3 * r.total) +
      (∑ k, s.2.1 2 k ^ 2 * r.leptonPull k + ∑ l, s.2.1 3 l ^ 2 * r.strengthPull l) +
        r.higgs * (higgsPart s.2 / s.2.2))
    (M := fun i j => -(3 / 2) * (r.up i * s.2.1 1 j ^ 2 + r.down j * s.2.1 0 i ^ 2)) (fun s' h' e => by
      have h2 := rate_vanishes hW right fixes h' (by rw [e]; exact hl)
      rw [plain_rate free, e] at h2
      refine Eq.trans ?_ h2
      simp only [PowerRule.upPull, PowerRule.downPull, Fin.sum_univ_three]
      ring) i k j l
  linear_combination -(2 / 3) * h1

/-- the quarks of one kind have equal exponents -/
private theorem quarks_alike (hW : IsOpen W) (right : StaysRight W (Plain Q)) (free : r.mixing = 0)
    (fixes : ∀ s : Lift, s.Obeys (Plain Q) W → s.value r = K)
    (number : ∀ x ∈ W, x.2.2.2 ≠ 0) {s : Lift} (h : s.Obeys (Plain Q) W) :
    (∀ i, r.up i = r.up 0) ∧ ∀ j, r.down j = r.down 0 := by
  have nonzero : ∀ s' : Lift, s'.Obeys (Plain Q) W → s'.2.2 ≠ 0 := fun s' h' => number _ h'.regular.world
  have rect := fun (s' : Lift) (h' : s'.Obeys (Plain Q) W) => quark_rectangle hW right free fixes h' (nonzero s' h')
  obtain ⟨a, ha⟩ : ∃ a : Fin 3 → ℝ, a = ![r.up 1 - r.up 2, r.up 2 - r.up 0, r.up 0 - r.up 1] :=
    ⟨_, rfl⟩
  have a0 : a 0 = r.up 1 - r.up 2 := by rw [ha]; rfl
  have a1 : a 1 = r.up 2 - r.up 0 := by rw [ha]; rfl
  have a2 : a 2 = r.up 0 - r.up 1 := by rw [ha]; rfl
  have flat : ∀ s' : Lift, s'.Obeys (Plain Q) W → powerSum s'.2 0 a 2 = 0 := fun s' h' => by
    have e1 := rect s' h' 0 1 0 1
    have e2 := rect s' h' 1 2 0 1
    have h1 : powerSum s'.2 0 a 2 * (s'.2.1 1 0 ^ 2 - s'.2.1 1 1 ^ 2) = 0 := by
      rw [powerSum, Fin.sum_univ_three, a0, a1, a2]
      linear_combination (s'.2.1 0 0 ^ 2 - s'.2.1 0 1 ^ 2) * e2 - (s'.2.1 0 1 ^ 2 - s'.2.1 0 2 ^ 2) * e1
    exact (mul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 (h'.regular.down.squares (by decide)))
  have h1 := rectangle hW h (c := 2 * (3 / 2 * powerSum s.2 0 a 4 + upPart s.2 * powerSum s.2 0 a 2))
    (M := fun i j => -3 * (a i * s.2.1 0 i ^ 2 * s.2.1 1 j ^ 2)) (fun s' h' e => by
      have h2 := stays_zero hW right (f := fun s => powerSum s.2 0 a 2) flat h' fun p p0 hp => by
        have h3 := up_sums_move hp a 2
        rw [p0] at h3
        exact h3
      rw [e] at h2
      refine Eq.trans ?_ h2
      simp only [Fin.sum_univ_three]
      push_cast
      ring)
  have h2 : ∀ i k, a i * s.2.1 0 i ^ 2 = a k * s.2.1 0 k ^ 2 := fun i k => by
    have h3 : (a i * s.2.1 0 i ^ 2 - a k * s.2.1 0 k ^ 2) * (s.2.1 1 0 ^ 2 - s.2.1 1 1 ^ 2) = 0 := by
      linear_combination -(1 / 3) * h1 i k 0 1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 (h.regular.down.squares (by decide))))
  have p := fun i => pow_pos (h.regular.up.pos i) 2
  have p0 := p 0
  have p1 := p 1
  have p2 := p 2
  have h3 : a 0 * s.2.1 0 0 ^ 2 = 0 := by
    have h4 : a 0 * s.2.1 0 0 ^ 2 * (s.2.1 0 1 ^ 2 * s.2.1 0 2 ^ 2 + s.2.1 0 0 ^ 2 * s.2.1 0 2 ^ 2 +
        s.2.1 0 0 ^ 2 * s.2.1 0 1 ^ 2) = 0 := by
      have h5 : a 0 + a 1 + a 2 = 0 := by rw [a0, a1, a2]; ring
      linear_combination s.2.1 0 0 ^ 2 * s.2.1 0 1 ^ 2 * s.2.1 0 2 ^ 2 * h5 +
        s.2.1 0 0 ^ 2 * s.2.1 0 2 ^ 2 * h2 0 1 + s.2.1 0 0 ^ 2 * s.2.1 0 1 ^ 2 * h2 0 2
    exact (mul_eq_zero.1 h4).resolve_right (by positivity)
  have h4 : ∀ i, a i = 0 := fun i => (mul_eq_zero.1 ((h2 i 0).trans h3)).resolve_right (p i).ne'
  have b0 := h4 0
  have b1 := h4 1
  have b2 := h4 2
  rw [a0] at b0
  rw [a1] at b1
  rw [a2] at b2
  refine ⟨fun i => ?_, fun j => ?_⟩
  · fin_cases i
    · rfl
    · exact (sub_eq_zero.1 b2).symm
    · exact sub_eq_zero.1 b1
  · have h5 := rect s h 0 1 j 0
    rw [b2, zero_mul, zero_add] at h5
    exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right (sub_ne_zero.2 (h.regular.up.squares (by decide))))

/-- the part of the rate in which neither the mixing nor the Higgs field's own number occur -/
private noncomputable def PowerRule.evenRate (r : PowerRule) (z : (Fin 4 → Fin 3 → ℝ) × ℝ) : ℝ :=
  3 / 2 * (r.up 0 - r.down 0) * (powerSum z 0 1 2 - powerSum z 1 1 2) + r.total * squareTotal z +
    3 / 2 * powerSum z 2 r.leptons 2 + powerSum z 3 r.strengthPull 2

/-- if the quarks of one kind have equal exponents, the mixing drops out of the rate -/
private theorem even_rate {r : PowerRule} (h0 : r.mixing = 0) (hu : ∀ i, r.up i = r.up 0)
    (hd : ∀ j, r.down j = r.down 0)
    {s : Lift} (turns : s.Turns) : s.rate r = r.evenRate s.2 + r.higgs * (higgsPart s.2 / s.2.2) := by
  obtain ⟨rows, columns⟩ := sizes_add_up (mixing_unitary turns).1
  have e1 : ∀ k, r.upPull s.mixing k = 3 / 2 * (r.up 0 - r.down 0) + 3 * r.total := fun k => by
    rw [PowerRule.upPull, hu k]
    simp only [hd _]
    rw [← Finset.sum_mul, rows k, one_mul]
  have e2 : ∀ k, r.downPull s.mixing k = 3 / 2 * (r.down 0 - r.up 0) + 3 * r.total := fun k => by
    rw [PowerRule.downPull, hd k]
    simp only [hu _]
    rw [← Finset.sum_mul, columns k, one_mul]
  rw [plain_rate h0]
  simp only [e1, e2, PowerRule.evenRate, squareTotal, powerSum, PowerRule.leptonPull, Pi.one_apply, one_mul,
    Fin.sum_univ_three]
  ring

/-- the Higgs field's own number has no exponent, and the exponents of all masses add up to zero -/
private theorem no_higgs_no_total (hW : IsOpen W) (right : StaysRight W (Plain Q)) (free : r.mixing = 0)
    (fixes : ∀ s : Lift, s.Obeys (Plain Q) W → s.value r = K)
    (number : ∀ x ∈ W, x.2.2.2 ≠ 0) {s : Lift} (h : s.Obeys (Plain Q) W) :
    r.higgs = 0 ∧ r.total = 0 := by
  have nonzero : ∀ s' : Lift, s'.Obeys (Plain Q) W → s'.2.2 ≠ 0 := fun s' h' => number _ h'.regular.world
  obtain ⟨hu, hd⟩ := quarks_alike hW right free fixes number h
  have flat : ∀ s' : Lift, s'.Obeys (Plain Q) W →
      s'.2.2 * r.evenRate s'.2 + r.higgs * higgsPart s'.2 = 0 := fun s' h' => by
    have h1 := rate_vanishes hW right fixes h' (nonzero s' h')
    rw [even_rate free hu hd h'.turns] at h1
    have h2 := nonzero s' h'
    field_simp at h1
    linear_combination h1
  have moves : ∀ {p : ℝ → Lift} {t : ℝ}, HasDerivAt p (p t).change t → HasDerivAt (fun x => r.evenRate (p x).2)
      (3 / 2 * (r.up 0 - r.down 0) * (3 * powerSum (p t).2 0 1 4 + 2 * upPart (p t).2 * powerSum (p t).2 0 1 2 -
        3 * powerSum (p t).2 1 1 4 - 2 * downPart (p t).2 * powerSum (p t).2 1 1 2) +
        r.total * (squareTurn (p t).2 - 18 * (p t).meet 2 2) +
        3 * (3 / 2 * powerSum (p t).2 2 r.leptons 4 + leptonCommon (p t).2 * powerSum (p t).2 2 r.leptons 2) +
        2 * powerSum (p t).2 3 (pace * r.strengthPull) 4) t := by
    intro p t hp
    refine (((((plain_sums_move hp 2).1.fun_sub (plain_sums_move hp 2).2).const_mul
      (3 / 2 * (r.up 0 - r.down 0))).fun_add ((square_total_moves hp).const_mul r.total)).fun_add
        ((lepton_sums_move hp r.leptons 2).const_mul (3 / 2))).fun_add (strength_sums_move hp r.strengthPull 2)
      |>.congr_deriv ?_
    rw [squareTurn]
    push_cast
    ring
  have h1 := meets_vanish hW h
    (c := higgsPart s.2 * r.evenRate s.2 + s.2.2 * (3 / 2 * (r.up 0 - r.down 0) * (3 * powerSum s.2 0 1 4 +
      2 * upPart s.2 * powerSum s.2 0 1 2 - 3 * powerSum s.2 1 1 4 - 2 * downPart s.2 * powerSum s.2 1 1 2) +
        r.total * squareTurn s.2 +
        3 * (3 / 2 * powerSum s.2 2 r.leptons 4 + leptonCommon s.2 * powerSum s.2 2 r.leptons 2) +
        2 * powerSum s.2 3 (pace * r.strengthPull) 4) + r.higgs * higgsTurn s.2)
    (α := -18 * s.2.2 * r.total - 72 * r.higgs * s.2.2) (β := 72 * r.higgs) (γ := 72 * r.higgs)
    fun s' h' e => by
      have h2 := stays_zero hW right (f := fun s => s.2.2 * r.evenRate s.2 + r.higgs * higgsPart s.2) flat h'
        fun p p0 hp => by
          have h3 := ((number_of_higgs_moves hp).fun_mul (moves hp)).fun_add
            ((higgs_part_moves hp).const_mul r.higgs)
          rw [p0] at h3
          exact h3
      rw [e] at h2
      refine Eq.trans ?_ h2
      ring
  have h2 : r.higgs = 0 := by linarith [h1.2.1]
  refine ⟨h2, ?_⟩
  have h3 := h1.1
  rw [h2, mul_zero, zero_mul, sub_zero] at h3
  exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero (by norm_num) (nonzero s h))

/-- the two kinds of quarks have the same exponents, and the leptons leave nothing at this step -/
private theorem quarks_even (hW : IsOpen W) (right : StaysRight W (Plain Q)) (free : r.mixing = 0)
    (fixes : ∀ s : Lift, s.Obeys (Plain Q) W → s.value r = K)
    (number : ∀ x ∈ W, x.2.2.2 ≠ 0) {s : Lift} (h : s.Obeys (Plain Q) W) :
    r.up 0 = r.down 0 ∧ powerSum s.2 2 r.leptons 2 = 0 := by
  have nonzero : ∀ s' : Lift, s'.Obeys (Plain Q) W → s'.2.2 ≠ 0 := fun s' h' => number _ h'.regular.world
  obtain ⟨hu, hd⟩ := quarks_alike hW right free fixes number h
  obtain ⟨hh, ht⟩ := no_higgs_no_total hW right free fixes number h
  have flat : ∀ s' : Lift, s'.Obeys (Plain Q) W → r.evenRate s'.2 = 0 := fun s' h' => by
    have h1 := rate_vanishes hW right fixes h' (nonzero s' h')
    rwa [even_rate free hu hd h'.turns, hh, zero_mul, add_zero] at h1
  -- the change of this rate does not contain the mixing either
  have flat₂ : ∀ s' : Lift, s'.Obeys (Plain Q) W → 3 / 2 * (r.up 0 - r.down 0) * (3 * (powerSum s'.2 0 1 4 -
      powerSum s'.2 1 1 4) + 2 * upPart s'.2 * powerSum s'.2 0 1 2 - 2 * downPart s'.2 * powerSum s'.2 1 1 2) +
        3 * (3 / 2 * powerSum s'.2 2 r.leptons 4 + leptonCommon s'.2 * powerSum s'.2 2 r.leptons 2) +
          2 * powerSum s'.2 3 (pace * r.strengthPull) 4 = 0 := fun s' h' => by
    have h2 := stays_zero hW right (f := fun s => r.evenRate s.2) flat h' fun p p0 hp => by
      have h3 := (((((plain_sums_move hp 2).1.fun_sub (plain_sums_move hp 2).2).const_mul
        (3 / 2 * (r.up 0 - r.down 0))).fun_add ((square_total_moves hp).const_mul r.total)).fun_add
          ((lepton_sums_move hp r.leptons 2).const_mul (3 / 2))).fun_add
            (strength_sums_move hp r.strengthPull 2)
      rw [p0] at h3
      exact h3
    refine Eq.trans ?_ h2
    rw [ht]
    push_cast
    ring
  have h1 := meets_vanish hW h
    (c := 3 / 2 * (r.up 0 - r.down 0) * (3 * (6 * powerSum s.2 0 1 6 + 4 * upPart s.2 * powerSum s.2 0 1 4 -
        6 * powerSum s.2 1 1 6 - 4 * downPart s.2 * powerSum s.2 1 1 4) +
      2 * (squareTurn s.2 - (17 / 10 * (pace 0 * s.2.1 3 0 ^ 4) + 9 / 2 * (pace 1 * s.2.1 3 1 ^ 4) +
        16 * (pace 2 * s.2.1 3 2 ^ 4))) * powerSum s.2 0 1 2 +
      2 * upPart s.2 * (3 * powerSum s.2 0 1 4 + 2 * upPart s.2 * powerSum s.2 0 1 2) -
      2 * (squareTurn s.2 - (1 / 2 * (pace 0 * s.2.1 3 0 ^ 4) + 9 / 2 * (pace 1 * s.2.1 3 1 ^ 4) +
        16 * (pace 2 * s.2.1 3 2 ^ 4))) * powerSum s.2 1 1 2 -
      2 * downPart s.2 * (3 * powerSum s.2 1 1 4 + 2 * downPart s.2 * powerSum s.2 1 1 2)) +
      3 * (3 / 2 * (6 * powerSum s.2 2 r.leptons 6 + 4 * leptonCommon s.2 * powerSum s.2 2 r.leptons 4) +
        (squareTurn s.2 - 9 / 2 * (pace 0 * s.2.1 3 0 ^ 4) - 9 / 2 * (pace 1 * s.2.1 3 1 ^ 4)) *
          powerSum s.2 2 r.leptons 2 + leptonCommon s.2 * (3 * powerSum s.2 2 r.leptons 4 +
            2 * leptonCommon s.2 * powerSum s.2 2 r.leptons 2)) +
      8 * powerSum s.2 3 (pace * (pace * r.strengthPull)) 6)
    (α := 3 / 2 * (r.up 0 - r.down 0) * (-36 * (powerSum s.2 0 1 2 - powerSum s.2 1 1 2) +
      18 / 5 * s.2.1 3 0 ^ 2) - 54 * powerSum s.2 2 r.leptons 2)
    (β := -27 * (r.up 0 - r.down 0)) (γ := 27 * (r.up 0 - r.down 0)) fun s' h' e => by
      have h2 := stays_zero hW right (f := fun s => 3 / 2 * (r.up 0 - r.down 0) * (3 * (powerSum s.2 0 1 4 -
        powerSum s.2 1 1 4) + 2 * upPart s.2 * powerSum s.2 0 1 2 - 2 * downPart s.2 * powerSum s.2 1 1 2) +
          3 * (3 / 2 * powerSum s.2 2 r.leptons 4 + leptonCommon s.2 * powerSum s.2 2 r.leptons 2) +
            2 * powerSum s.2 3 (pace * r.strengthPull) 4) flat₂ h' fun p p0 hp => by
          have g := strength_moves hp
          have up := (square_total_moves hp).fun_sub ((((g 0 2).const_mul (17 / 20)).fun_add
            ((g 1 2).const_mul (9 / 4))).fun_add ((g 2 2).const_mul 8))
          have down := (square_total_moves hp).fun_sub ((((g 0 2).const_mul (1 / 4)).fun_add
            ((g 1 2).const_mul (9 / 4))).fun_add ((g 2 2).const_mul 8))
          have lep := ((square_total_moves hp).fun_sub ((g 0 2).const_mul (9 / 4))).fun_sub ((g 1 2).const_mul (9 / 4))
          have q2 := plain_sums_move hp 2
          have q4 := plain_sums_move hp 4
          have h3 := (((((((q4.1.fun_sub q4.2).const_mul 3).fun_add ((up.const_mul 2).fun_mul q2.1)).fun_sub
            ((down.const_mul 2).fun_mul q2.2)).const_mul (3 / 2 * (r.up 0 - r.down 0))).fun_add
              (((lepton_sums_move hp r.leptons 4).const_mul (3 / 2)).fun_add
                (lep.fun_mul (lepton_sums_move hp r.leptons 2)) |>.const_mul 3)).fun_add
                  ((strength_sums_move hp (pace * r.strengthPull) 4).const_mul 2))
          rw [p0] at h3
          exact h3
      rw [e] at h2
      refine Eq.trans ?_ h2
      simp only [squareTurn, upPart, downPart, leptonCommon]
      push_cast
      ring
  have h2 : r.up 0 - r.down 0 = 0 := by linarith [h1.2.1]
  refine ⟨sub_eq_zero.1 h2, ?_⟩
  have h3 := h1.1
  rw [h2] at h3
  linarith

/-- neither the masses nor the strengths have exponents -/
private theorem nothing_left (hW : IsOpen W) (right : StaysRight W (Plain Q)) (free : r.mixing = 0)
    (fixes : ∀ s : Lift, s.Obeys (Plain Q) W → s.value r = K)
    (number : ∀ x ∈ W, x.2.2.2 ≠ 0) {s : Lift} (h : s.Obeys (Plain Q) W) (different : Function.Injective (s.2.1 2))
    (apart : 19 / 6 * s.2.1 3 1 ^ 2 ≠ 7 * s.2.1 3 2 ^ 2) :
    r.up = 0 ∧ r.down = 0 ∧ r.leptons = 0 ∧ r.strengths = 0 ∧ r.higgs = 0 := by
  have nonzero : ∀ s' : Lift, s'.Obeys (Plain Q) W → s'.2.2 ≠ 0 := fun s' h' => number _ h'.regular.world
  obtain ⟨hu, hd⟩ := quarks_alike hW right free fixes number h
  obtain ⟨hh, ht⟩ := no_higgs_no_total hW right free fixes number h
  have ud := (quarks_even hW right free fixes number h).1
  have l2 : ∀ s' : Lift, s'.Obeys (Plain Q) W → powerSum s'.2 2 r.leptons 2 = 0 := fun s' h' =>
    (quarks_even hW right free fixes number h').2
  have l4 : ∀ s' : Lift, s'.Obeys (Plain Q) W → powerSum s'.2 2 r.leptons 4 = 0 := fun s' h' => by
    have h1 := stays_zero hW right (f := fun s => powerSum s.2 2 r.leptons 2) l2 h' fun p p0 hp => by
      have h3 := lepton_sums_move hp r.leptons 2
      rw [p0] at h3
      exact h3
    rw [l2 s' h'] at h1
    push_cast at h1
    linarith
  have l6 : powerSum s.2 2 r.leptons 6 = 0 := by
    have h1 := stays_zero hW right (f := fun s => powerSum s.2 2 r.leptons 4) l4 h fun p p0 hp => by
      have h3 := lepton_sums_move hp r.leptons 4
      rw [p0] at h3
      exact h3
    rw [l4 s h] at h1
    push_cast at h1
    linarith
  have hy : r.leptons = 0 := by
    refine three_powers (B := fun k => s.2.1 2 k ^ 2) (fun k => pow_ne_zero 2 (h.regular.leptons k).ne')
      (fun i k hik => different ((pow_left_inj₀ (h.regular.leptons i).le (h.regular.leptons k).le two_ne_zero).1 hik))
      (l2 s h) ?_ ?_
    · refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (l4 s h)
      rw [← pow_mul]
    · refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) l6
      rw [← pow_mul]
  have u0 : r.up 0 = 0 := by
    have h1 := ht
    rw [PowerRule.total, hy] at h1
    simp only [Fin.sum_univ_three, hu 1, hu 2, hd 1, hd 2, Pi.zero_apply, ← ud] at h1
    linarith
  have hup : r.up = 0 := funext fun i => (hu i).trans u0
  have hdown : r.down = 0 := funext fun i => (hd i).trans (ud.symm.trans u0)
  have pull : r.strengthPull = pace * r.strengths := by
    funext i
    rw [PowerRule.strengthPull, ht, hup, hdown, hy]
    fin_cases i
    · simp [pace]
    · simp [pace]
      ring
    · simp [pace]
  have g2 : ∀ s' : Lift, s'.Obeys (Plain Q) W → powerSum s'.2 3 (pace * r.strengths) 2 = 0 := fun s' h' => by
    have h1 := rate_vanishes hW right fixes h' (nonzero s' h')
    rw [even_rate free hu hd h'.turns, hh, zero_mul, add_zero, PowerRule.evenRate, ud, sub_self, mul_zero, zero_mul,
      zero_add, ht, zero_mul, zero_add, l2 s' h', mul_zero, zero_add, pull] at h1
    exact h1
  have g4 : ∀ s' : Lift, s'.Obeys (Plain Q) W → powerSum s'.2 3 (pace * (pace * r.strengths)) 4 = 0 := fun s' h' => by
    have h1 := stays_zero hW right (f := fun s => powerSum s.2 3 (pace * r.strengths) 2) g2 h' fun p p0 hp => by
      have h3 := strength_sums_move hp (pace * r.strengths) 2
      rw [p0] at h3
      exact h3
    push_cast at h1
    linarith
  have g6 : powerSum s.2 3 (pace * (pace * (pace * r.strengths))) 6 = 0 := by
    have h1 := stays_zero hW right (f := fun s => powerSum s.2 3 (pace * (pace * r.strengths)) 4) g4 h
      fun p p0 hp => by
        have h3 := strength_sums_move hp (pace * (pace * r.strengths)) 4
        rw [p0] at h3
        exact h3
    push_cast at h1
    linarith
  obtain ⟨a1, a2⟩ := paces_apart h.regular.strengths apart
  refine ⟨hup, hdown, hy, three_powers a1 a2 ?_ ?_ ?_, hh⟩
  · refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (g2 s h)
    simp only [Pi.mul_apply]
    ring
  · refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (g4 s h)
    simp only [Pi.mul_apply]
    ring
  · refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) g6
    simp only [Pi.mul_apply]
    ring

end steps

/-- a rule that is right at every energy is so in every smaller set of worlds -/
private theorem stays_right_smaller {W W' : Set AllNumbers}
    {P : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℂ → AllNumbers → Prop} (right : StaysRight W P)
    (h : W' ⊆ W) : StaysRight W' P :=
  fun x u d V t₁ t₂ hx => right x u d V t₁ t₂ fun t ht => ⟨h (hx t ht).1, (hx t ht).2⟩

/-- the numbers of a regular world are the masses and the mixing of its tables -/
private theorem lift_has_masses {W : Set AllNumbers} {s : Lift} (reg : s.Regular W) (turns : s.Turns) :
    HasMasses s.world (s.2.1 0) (s.2.1 1) s.mixing :=
  ⟨reg.up, reg.down, _, _, _, _, turns 0, turns 1, turns 2, turns 3, rfl, rfl, rfl⟩

/-- the statement for rules that do not name the mixing -/
private theorem rules_without_mixing_fix_no_product {W : Set AllNumbers} (hW : IsOpen W)
    {Q : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ → Prop}
    (right : StaysRight W fun u d _ x => Q u d x.2) {r : PowerRule} {K : ℝ}
    (fixes : ∀ y ∈ W, LikeOurs y → y.2.2.2 ≠ 0 → ∀ u d V, HasMasses y u d V → Q u d y.2 → r.product u d V y = K)
    {x : AllNumbers} (hx : x ∈ W) (ours : LikeOurs x)
    (electron : x.2.1 0 ≠ x.2.1 1 ∧ x.2.1 0 ≠ x.2.1 2) (apart : 19 / 6 * x.2.2.1 1 ^ 2 ≠ 7 * x.2.2.1 2 ^ 2)
    {u d : Fin 3 → ℝ} {V : Matrix (Fin 3) (Fin 3) ℂ} (masses : HasMasses x u d V) (rule : Q u d x.2) :
    r.up = 0 ∧ r.down = 0 ∧ r.mixing = 0 ∧ r.leptons = 0 ∧ r.strengths = 0 ∧ r.higgs = 0 := by
  -- the worlds of `W` that meet all demands
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : Set AllNumbers, W₀ = {y | y ∈ W ∧ LikeOurs y ∧ (y.2.1 0 ≠ y.2.1 1 ∧ y.2.1 0 ≠ y.2.1 2) ∧
      19 / 6 * y.2.2.1 1 ^ 2 ≠ 7 * y.2.2.1 2 ^ 2} := ⟨_, rfl⟩
  have open₀ : IsOpen W₀ := by
    rw [hW₀]
    exact hW.inter (likeOurs_open.inter (((isOpen_ne_fun (by fun_prop) (by fun_prop)).inter
      (isOpen_ne_fun (by fun_prop) (by fun_prop))).inter (isOpen_ne_fun (by fun_prop) (by fun_prop))))
  have inside : ∀ y ∈ W₀, y ∈ W ∧ LikeOurs y ∧ (y.2.1 0 ≠ y.2.1 1 ∧ y.2.1 0 ≠ y.2.1 2) ∧
      19 / 6 * y.2.2.1 1 ^ 2 ≠ 7 * y.2.2.1 2 ^ 2 := fun y hy => by rwa [hW₀] at hy
  have right₀ : StaysRight W₀ (Plain Q) := stays_right_smaller right fun y hy => (inside y hy).1
  obtain ⟨s, turns, reg, e, mix, world⟩ := lift_of_world ours masses
  obtain ⟨s', h', l'⟩ := number_not_always_zero open₀ right₀ (s := s)
    ⟨reg W₀ (by rw [hW₀]; exact ⟨hx, ours, electron, apart⟩), turns, by
      change Q (s.2.1 0) (s.2.1 1) (s.2.1 2, s.2.1 3, s.2.2)
      rw [e]
      exact rule⟩
  have open₁ : IsOpen (W₀ ∩ {y | y.2.2.2 ≠ 0}) := open₀.inter (isOpen_ne_fun (by fun_prop) continuous_const)
  obtain ⟨-, ours', electron', apart'⟩ := inside _ h'.regular.world
  have fixes₁ : ∀ s : Lift, s.Obeys (Plain Q) (W₀ ∩ {y | y.2.2.2 ≠ 0}) → s.value r = K := fun s hs =>
    fixes _ (inside _ hs.regular.world.1).1 (inside _ hs.regular.world.1).2.1 hs.regular.world.2 _ _ _
      (lift_has_masses hs.regular hs.turns) hs.holds
  have h₁ : s'.Obeys (Plain Q) (W₀ ∩ {y | y.2.2.2 ≠ 0}) :=
    ⟨⟨⟨h'.regular.world, l'⟩, h'.regular.up, h'.regular.down, h'.regular.mixing, h'.regular.odd, h'.regular.leptons,
      h'.regular.strengths⟩, h'.turns, h'.holds⟩
  have free := no_mixing_beside open₁ fixes₁ (fun y hy => hy.2) h₁
  obtain ⟨h1, h2, h3, h4, h5⟩ := nothing_left open₁ (stays_right_smaller right₀ Set.inter_subset_left) free fixes₁
    (fun y hy => hy.2) h₁ (three_different electron'.1 electron'.2 ours'.different) apart'
  exact ⟨h1, h2, free, h3, h4, h5⟩

/-- A rule about the mixing alone fixes no product in which a mass, a strength or the Higgs field's own number has an
exponent. -/
private theorem only_mixing_left {W : Set AllNumbers} (hW : IsOpen W) {Q : Matrix (Fin 3) (Fin 3) ℂ → Prop}
    {r : PowerRule} {K : ℝ}
    (fixes : ∀ s : Lift, s.Obeys (fun _ _ V _ => Q V) W → s.value r = K) (number : ∀ x ∈ W, x.2.2.2 ≠ 0)
    {s : Lift} (h : s.Obeys (fun _ _ V _ => Q V) W) : r.OnlyMixing := by
  -- each number grows at the speed of its own exponent
  obtain ⟨a, ha⟩ : ∃ a : Fin 4 → Fin 3 → ℝ, a = ![r.up, r.down, r.leptons, r.strengths] := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ → Lift, p = fun t => (s.1, fun n i => s.2.1 n i * Real.exp (a n i * t),
    s.2.2 * Real.exp (r.higgs * t)) := ⟨_, rfl⟩
  have p0 : p 0 = s := by
    rw [hp]
    simp only [mul_zero, Real.exp_zero, mul_one]
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), (p t).Regular W :=
    (show Continuous p by rw [hp]; fun_prop).continuousAt.eventually (by rw [p0]; exact regular_near hW h.regular)
  have same : ∀ t, (p t).Regular W → (p t).logValue r = Real.log K := fun t ht => by
    rw [← log_of_value ht (number _ ht.world), fixes _ ⟨ht, by rw [hp]; exact h.turns, by rw [hp]; exact h.holds⟩]
  have grows : ∀ (b : Fin 3 → ℝ) (v : Fin 3 → ℝ) (t : ℝ), (∀ i, 0 < v i) →
      logSum b (fun i => v i * Real.exp (b i * t)) = logSum b v + t * ∑ i, b i ^ 2 := fun b v t hv => by
    rw [logSum, logSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_mul (hv i).ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  have step : ∀ t, (p t).logValue r = s.logValue r + t * (∑ i, r.up i ^ 2 + ∑ i, r.down i ^ 2 +
      ∑ i, r.leptons i ^ 2 + ∑ i, r.strengths i ^ 2 + r.higgs ^ 2) := fun t => by
    have e1 := grows r.up (s.2.1 0) t h.regular.up.pos
    have e2 := grows r.down (s.2.1 1) t h.regular.down.pos
    have e3 := grows r.leptons (s.2.1 2) t h.regular.leptons
    have e4 := grows r.strengths (s.2.1 3) t h.regular.strengths
    have l0 : s.2.2 ≠ 0 := number _ h.regular.world
    rw [hp, ha]
    change logSum r.up (fun i => s.2.1 0 i * Real.exp (r.up i * t)) +
      logSum r.down (fun i => s.2.1 1 i * Real.exp (r.down i * t)) +
      ∑ i, ∑ j, r.mixing i j * Real.log ‖s.mixing i j‖ +
      logSum r.leptons (fun i => s.2.1 2 i * Real.exp (r.leptons i * t)) +
      logSum r.strengths (fun i => s.2.1 3 i * Real.exp (r.strengths i * t)) +
      r.higgs * Real.log |s.2.2 * Real.exp (r.higgs * t)| = _
    rw [e1, e2, e3, e4, abs_mul, abs_of_pos (Real.exp_pos _), Real.log_mul (abs_ne_zero.2 l0) (Real.exp_ne_zero _),
      Real.log_exp, Lift.logValue]
    ring
  obtain ⟨t, ht, t0⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {(0 : ℝ)}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
  have h1 : t * (∑ i, r.up i ^ 2 + ∑ i, r.down i ^ 2 + ∑ i, r.leptons i ^ 2 + ∑ i, r.strengths i ^ 2 +
      r.higgs ^ 2) = 0 := by
    have h2 := same t ht
    have h3 := same 0 (by rw [p0]; exact h.regular)
    rw [step] at h2 h3
    linarith
  have h2 := (mul_eq_zero.1 h1).resolve_left t0
  have pos : ∀ b : Fin 3 → ℝ, 0 ≤ ∑ i, b i ^ 2 := fun b => Finset.sum_nonneg fun i _ => sq_nonneg _
  have zero : ∀ b : Fin 3 → ℝ, ∑ i, b i ^ 2 = 0 → b = 0 := fun b hb => funext fun i =>
    pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (b i)).1 hb i
      (Finset.mem_univ i))
  have q1 := pos r.up
  have q2 := pos r.down
  have q3 := pos r.leptons
  have q4 := pos r.strengths
  have q5 := sq_nonneg r.higgs
  exact ⟨zero _ (by linarith), zero _ (by linarith), zero _ (by linarith), zero _ (by linarith),
    pow_eq_zero_iff two_ne_zero |>.1 (by linarith)⟩

/-- the statement for rules that name nothing but the mixing -/
private theorem rules_about_mixing_fix_no_product {W : Set AllNumbers} (hW : IsOpen W)
    {Q : Matrix (Fin 3) (Fin 3) ℂ → Prop} (right : StaysRight W fun _ _ V _ => Q V) {r : PowerRule} {K : ℝ}
    (fixes : ∀ y ∈ W, LikeOurs y → y.2.2.2 ≠ 0 → ∀ u d V, HasMasses y u d V → Q V → r.product u d V y = K)
    {x : AllNumbers} (hx : x ∈ W) (ours : LikeOurs x) {u d : Fin 3 → ℝ} {V : Matrix (Fin 3) (Fin 3) ℂ}
    (masses : HasMasses x u d V) (rule : Q V) :
    r.up = 0 ∧ r.down = 0 ∧ r.mixing = 0 ∧ r.leptons = 0 ∧ r.strengths = 0 ∧ r.higgs = 0 := by
  have open₁ : IsOpen ((W ∩ {y | LikeOurs y}) ∩ {y | y.2.2.2 ≠ 0}) :=
    (hW.inter likeOurs_open).inter (isOpen_ne_fun (by fun_prop) continuous_const)
  obtain ⟨l, l0, hl⟩ := number_can_be_moved (hW.inter likeOurs_open) ⟨hx, ours⟩
  obtain ⟨s, turns, reg, -, mix, -⟩ := lift_of_world hl.2 (u := u) (d := d) (V := V)
    ⟨masses.up, masses.down, masses.tables⟩
  have h : s.Obeys (fun _ _ V _ => Q V) ((W ∩ {y | LikeOurs y}) ∩ {y | y.2.2.2 ≠ 0}) :=
    ⟨reg _ ⟨hl, l0⟩, turns, by rw [mix]; exact rule⟩
  have fixes₁ : ∀ s : Lift, s.Obeys (fun _ _ V _ => Q V) ((W ∩ {y | LikeOurs y}) ∩ {y | y.2.2.2 ≠ 0}) →
      s.value r = K := fun s hs => fixes _ hs.regular.world.1.1 hs.regular.world.1.2 hs.regular.world.2 _ _ _
        (lift_has_masses hs.regular hs.turns) hs.holds
  have only := only_mixing_left open₁ fixes₁ (fun y hy => hy.2) h
  obtain ⟨h1, h2, h3, h4, h5⟩ := id only
  exact ⟨h1, h2, no_mixing open₁ (stays_right_smaller right fun y hy => hy.1.1) only fixes₁ h h.regular.world.2, h3, h4,
    h5⟩

/-- **To first order in the Standard Model a rule of any kind that is right at every energy fixes no product of powers
of masses, sizes of mixings and strengths, if it either does not name the mixing of the quarks or names nothing else, in
worlds like ours in which the electron, the muon and the tau have three different masses and the weak and the strong
force do not change in step, and if the neutrinos have no mass or are their own antiparticles: a product that has the
same value in all worlds near by that obey the rule has no exponent other than zero.** Here `W` is an open set of
worlds, for example all those close to ours, `P` is the rule and `r` are the exponents. The rule may consist of several
equations, with sums and differences, or of any other statements. It only has to be right at every energy as soon as it
is right at one (`StaysRight`), and one world like ours in `W` must obey it. It is enough to know the value of the
product in those worlds of `W` that are like ours and in which the Higgs field's own number is not zero. So a rule of
this kind never says how many times heavier the muon is than the electron, or how many times stronger one force is than
another. Rules of this kind exist: that one of the last three of the `fiveNumbers` has a certain value is one. The first
two of them tie the mixing of the quarks to their masses, and rules that tie the mixing to other numbers are not
covered. -/
theorem steady_rules_fix_no_product {W : Set AllNumbers} (hW : IsOpen W)
    {P : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℂ → AllNumbers → Prop}
    (kind : (∃ Q : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ → Prop, P = fun u d _ x => Q u d x.2) ∨
      ∃ Q : Matrix (Fin 3) (Fin 3) ℂ → Prop, P = fun _ _ V _ => Q V)
    (right : StaysRight W P) {r : PowerRule} {K : ℝ}
    (fixes : ∀ y ∈ W, LikeOurs y → y.2.2.2 ≠ 0 → ∀ u d V, HasMasses y u d V → P u d V y → r.product u d V y = K)
    {x : AllNumbers} (hx : x ∈ W) (ours : LikeOurs x) (electron : x.2.1 0 ≠ x.2.1 1 ∧ x.2.1 0 ≠ x.2.1 2)
    (apart : 19 / 6 * x.2.2.1 1 ^ 2 ≠ 7 * x.2.2.1 2 ^ 2) {u d : Fin 3 → ℝ} {V : Matrix (Fin 3) (Fin 3) ℂ}
    (masses : HasMasses x u d V) (rule : P u d V x) :
    r.up = 0 ∧ r.down = 0 ∧ r.mixing = 0 ∧ r.leptons = 0 ∧ r.strengths = 0 ∧ r.higgs = 0 := by
  rcases kind with ⟨Q, rfl⟩ | ⟨Q, rfl⟩
  · exact rules_without_mixing_fix_no_product hW right fixes hx ours electron apart masses rule
  · exact rules_about_mixing_fix_no_product hW right fixes hx ours masses rule

/-- **Several rules that only multiply are not right at every energy together either, to first order in the Standard
Model and in worlds like ours in which the electron, the muon and the tau have three different masses and the weak and
the strong force do not change in step, if the neutrinos have no mass or are their own antiparticles and if either none
of the rules names the mixing of the quarks or all of them name only the sizes of its entries: unless all exponents in
all of them are zero.** Any number of rules is allowed. Together means that a world which obeys all of them at one
energy obeys all of them at every energy. One rule alone may also tie masses to the mixing
(`no_product_is_right_at_every_energy`). Several rules that tie them together, or of which some are about masses and
others about the mixing, are not covered. -/
theorem no_products_hold_together {W : Set AllNumbers} (hW : IsOpen W) {ι : Type*} {r : ι → PowerRule} {K : ι → ℝ}
    (kind : (∀ n, (r n).mixing = 0) ∨ ∀ n, (r n).OnlyMixing)
    (right : StaysRight W fun u d V x => ∀ n, (r n).product u d V x = K n) {x : AllNumbers} (hx : x ∈ W)
    (ours : LikeOurs x) (electron : x.2.1 0 ≠ x.2.1 1 ∧ x.2.1 0 ≠ x.2.1 2)
    (apart : 19 / 6 * x.2.2.1 1 ^ 2 ≠ 7 * x.2.2.1 2 ^ 2) {u d : Fin 3 → ℝ} {V : Matrix (Fin 3) (Fin 3) ℂ}
    (masses : HasMasses x u d V) (rule : ∀ n, (r n).product u d V x = K n) (n : ι) :
    (r n).up = 0 ∧ (r n).down = 0 ∧ (r n).mixing = 0 ∧ (r n).leptons = 0 ∧ (r n).strengths = 0 ∧ (r n).higgs = 0 := by
  refine steady_rules_fix_no_product hW (kind.imp (fun free => ?_) fun only => ?_) right (fun _ _ _ _ _ _ _ _ h => h n)
    hx ours electron apart masses rule
  · refine ⟨fun u d y => ∀ n, (r n).product u d 0 (0, y) = K n, ?_⟩
    funext u d V x
    simp only [PowerRule.product, free, Pi.zero_apply, Real.rpow_zero]
  · refine ⟨fun V => ∀ n, ∏ i, ∏ j, ‖V i j‖ ^ (r n).mixing i j = K n, ?_⟩
    funext u d V x
    simp only [only_mixing_product (only _)]

/-- Each of the numbers `v` is a fixed number times a product of fixed powers of `m` basic numbers. The factors `c` and
the exponents `e` are fixed. The basic numbers `z` may be any positive numbers. -/
def ArePowers {n : Type*} {m : ℕ} (c : n → ℝ) (e : n → Fin m → ℝ) (v : n → ℝ) : Prop :=
  ∃ z : Fin m → ℝ, (∀ k, 0 < z k) ∧ ∀ i, v i = c i * ∏ k, z k ^ e i k

/-- with fewer basic numbers than numbers some product of powers of the numbers does not depend on the basic ones -/
private theorem fewer_basic_numbers {n : Type*} [Fintype n] {m : ℕ} (e : n → Fin m → ℝ) (h : m < Fintype.card n) :
    ∃ s : n → ℝ, s ≠ 0 ∧ ∀ k, ∑ i, s i * e i k = 0 := by
  have h1 := LinearMap.ker_ne_bot_of_finrank_lt (f := Matrix.vecMulLinear (of e)) (by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin]
    exact h)
  obtain ⟨s, hs, h0⟩ := (Submodule.ne_bot_iff _).1 h1
  exact ⟨s, h0, fun k => congrFun (LinearMap.mem_ker.1 hs) k⟩

/-- the value of such a product -/
private theorem powers_give_product {n : Type*} [Fintype n] {m : ℕ} {c : n → ℝ} {e : n → Fin m → ℝ} {v : n → ℝ}
    (hv : ∀ i, 0 < v i) (h : ArePowers c e v) {s : n → ℝ} (hs : ∀ k, ∑ i, s i * e i k = 0) :
    ∏ i, v i ^ s i = ∏ i, c i ^ s i := by
  obtain ⟨z, hz, h1⟩ := h
  have h2 : ∀ i, 0 < ∏ k, z k ^ e i k := fun i => Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (hz k) _
  have hc : ∀ i, 0 < c i := fun i => by
    have h3 := hv i
    rw [h1 i] at h3
    exact pos_of_mul_pos_left h3 (h2 i).le
  have a := log_powers (v := v) (a := s) hv
  have b := log_powers (v := c) (a := s) hc
  refine Real.log_injOn_pos a.1 b.1 ?_
  rw [a.2, b.2]
  have h3 : ∀ i, s i * Real.log (v i) = s i * Real.log (c i) + ∑ k, s i * e i k * Real.log (z k) := fun i => by
    rw [h1 i, Real.log_mul (hc i).ne' (h2 i).ne', (log_powers (v := z) (a := e i) hz).2, mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  simp only [h3, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hs, zero_mul, Finset.sum_const_zero, add_zero]

/-- Thirteen numbers of a world: the masses `u` and `d` of the six quarks, the masses of the electron, the muon and the
tau, the strengths of the three forces and the absolute value of the Higgs field's own number. -/
def thirteenNumbers (u d : Fin 3 → ℝ) (y : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ) : Fin 4 × Fin 3 ⊕ Unit → ℝ :=
  Sum.elim (fun i => ![u, d, y.1, y.2.1] i.1 i.2) fun _ => |y.2.2|

/-- the product in which each of these numbers has the exponent `w` -/
private def thirteenPowers (w : Fin 4 × Fin 3 ⊕ Unit → ℝ) : PowerRule where
  up i := w (.inl (0, i))
  down i := w (.inl (1, i))
  mixing := 0
  leptons i := w (.inl (2, i))
  strengths i := w (.inl (3, i))
  higgs := w (.inr ())

private theorem thirteenPowers_product (w : Fin 4 × Fin 3 ⊕ Unit → ℝ) (u d : Fin 3 → ℝ) (V : Matrix (Fin 3) (Fin 3) ℂ)
    (x : AllNumbers) : (thirteenPowers w).product u d V x = ∏ i, thirteenNumbers u d x.2 i ^ w i := by
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fin.prod_univ_four, Finset.univ_unique (α := Unit),
    Finset.prod_singleton]
  simp only [PowerRule.product, thirteenPowers, Pi.zero_apply, Real.rpow_zero, Finset.prod_const_one, mul_one]
  rfl

/-- **To first order in the Standard Model, whoever writes masses and strengths as fixed powers of basic numbers at
every energy needs at least as many basic numbers as there are masses and strengths to write, in worlds like ours in
which the electron, the muon and the tau have three different masses and the weak and the strong force do not change in
step, if the neutrinos have no mass or are their own antiparticles.** The list `pick` says which of the thirteen numbers
are written in this way: masses, strengths, the Higgs field's own number, or some of each kind. The factors in front and
the exponents are fixed, and the basic numbers may change with the energy in any way. The rule says that there are such
basic numbers, `m` of them. If it is right at every energy for the worlds of an open set `W`, and if one world like ours
in `W` obeys it, then there are at most `m` numbers on the list. With as many basic numbers as there are numbers on the
list it works, because one can take the numbers themselves, as long as the Higgs field's own number, if it is on the
list, is not zero. That all masses are powers of one small number at one energy is not touched, and neither are other
functions than powers. -/
theorem every_number_needs_a_basic_one {W : Set AllNumbers} (hW : IsOpen W) {n : Type*} [Fintype n]
    {pick : n → Fin 4 × Fin 3 ⊕ Unit} (once : Function.Injective pick) {m : ℕ} {c : n → ℝ} {e : n → Fin m → ℝ}
    (right : StaysRight W fun u d _ x => ArePowers c e fun i => thirteenNumbers u d x.2 (pick i)) {x : AllNumbers}
    (hx : x ∈ W) (ours : LikeOurs x) (electron : x.2.1 0 ≠ x.2.1 1 ∧ x.2.1 0 ≠ x.2.1 2)
    (apart : 19 / 6 * x.2.2.1 1 ^ 2 ≠ 7 * x.2.2.1 2 ^ 2) {u d : Fin 3 → ℝ} {V : Matrix (Fin 3) (Fin 3) ℂ}
    (masses : HasMasses x u d V) (rule : ArePowers c e fun i => thirteenNumbers u d x.2 (pick i)) :
    Fintype.card n ≤ m := by
  by_contra hm
  obtain ⟨s, s0, hs⟩ := fewer_basic_numbers e (not_le.1 hm)
  have positive : ∀ y : AllNumbers, LikeOurs y → y.2.2.2 ≠ 0 → ∀ u d V, HasMasses y u d V →
      ∀ i, 0 < thirteenNumbers u d y.2 i := by
    rintro y ours number u d V masses (⟨n, k⟩ | -)
    · have pu : ∀ k, 0 < u k := Rising.pos masses.up
      have pd : ∀ k, 0 < d k := Rising.pos masses.down
      fin_cases n
      · exact pu k
      · exact pd k
      · exact ours.leptons k
      · exact ours.forces k
    · exact abs_pos.2 number
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := rules_without_mixing_fix_no_product hW
    (Q := fun u d y => ArePowers c e fun i => thirteenNumbers u d y (pick i)) right
    (r := thirteenPowers (Function.extend pick s 0)) (K := ∏ i, c i ^ s i) (fun y _ ours number u d V masses h => by
      rw [thirteenPowers_product, ← powers_give_product (fun i => positive y ours number u d V masses (pick i)) h hs]
      refine (Fintype.prod_of_injective pick once _ _ (fun i hi => ?_) fun i => ?_).symm
      · rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, Real.rpow_zero]
      · rw [once.extend_apply]) hx ours electron apart masses rule
  have all : ∀ j, Function.extend pick s 0 j = 0 := by
    rintro (⟨k, i⟩ | -)
    · fin_cases k
      · exact congrFun h1 i
      · exact congrFun h2 i
      · exact congrFun h4 i
      · exact congrFun h5 i
    · exact h6
  exact s0 (funext fun i => by rw [← once.extend_apply s 0 i]; exact all _)

/-- **To first order in the Standard Model, whoever writes sizes of entries of the quarks' mixing as fixed powers of
basic numbers at every energy needs at least as many basic numbers as there are sizes to write, in worlds like ours and
if the neutrinos have no mass or are their own antiparticles.** The list `pick` says which of the nine sizes are meant.
The nine sizes depend on four numbers only, but not by powers: for all nine one needs nine basic numbers. The rest is as
in `every_number_needs_a_basic_one`. -/
theorem every_size_needs_a_basic_one {W : Set AllNumbers} (hW : IsOpen W) {n : Type*} [Fintype n]
    {pick : n → Fin 3 × Fin 3} (once : Function.Injective pick) {m : ℕ} {c : n → ℝ} {e : n → Fin m → ℝ}
    (right : StaysRight W fun _ _ V _ => ArePowers c e fun i => ‖V (pick i).1 (pick i).2‖) {x : AllNumbers}
    (hx : x ∈ W) (ours : LikeOurs x) {u d : Fin 3 → ℝ} {V : Matrix (Fin 3) (Fin 3) ℂ} (masses : HasMasses x u d V)
    (rule : ArePowers c e fun i => ‖V (pick i).1 (pick i).2‖) : Fintype.card n ≤ m := by
  by_contra hm
  obtain ⟨s, s0, hs⟩ := fewer_basic_numbers e (not_le.1 hm)
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 × Fin 3 → ℝ, w = Function.extend pick s 0 := ⟨_, rfl⟩
  have only : PowerRule.OnlyMixing ⟨0, 0, fun i j => w (i, j), 0, 0, 0⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h1 := rules_about_mixing_fix_no_product hW (Q := fun V => ArePowers c e fun i => ‖V (pick i).1 (pick i).2‖) right
    (r := ⟨0, 0, fun i j => w (i, j), 0, 0, 0⟩) (K := ∏ i, c i ^ s i) (fun y hy ours _ u d V masses h => by
      obtain ⟨s', -, reg, -, mix, -⟩ := lift_of_world ours masses
      have positive : ∀ i, 0 < ‖V (pick i).1 (pick i).2‖ := fun i => by
        rw [← mix]
        exact norm_pos_iff.2 ((reg W hy).mixing _ _)
      rw [only_mixing_product only, ← powers_give_product positive h hs,
        ← Fintype.prod_prod_type' fun i j => ‖V i j‖ ^ w (i, j)]
      refine (Fintype.prod_of_injective pick once _ _ (fun i hi => ?_) fun i => ?_).symm
      · rw [hw, Function.extend_apply' _ _ _ hi, Pi.zero_apply, Real.rpow_zero]
      · rw [hw, once.extend_apply]) hx ours masses rule
  refine s0 (funext fun i => ?_)
  rw [← once.extend_apply s 0 i, ← hw]
  exact congrFun (congrFun h1.2.2.1 (pick i).1) (pick i).2

/-- three sums of powers that belong to a product of powers of the strengths that keeps its value -/
private theorem strength_sums_vanish {g : ℝ → Fin 3 → ℝ} {t₁ t₂ : ℝ} (h : ∀ t ∈ Set.Ioo t₁ t₂, ∀ i, 0 < g t i ∧
      HasDerivAt (fun s => g s i) (![41 / 10, -19 / 6, -7] i * g t i ^ 3) t) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo t₁ t₂)
    {s : Fin 3 → ℝ} {K : ℝ} (keeps : ∀ t ∈ Set.Ioo t₁ t₂, ∏ i, g t i ^ s i = K) :
    ∑ i, s i * (pace i * g t₀ i ^ 2) = 0 ∧ ∑ i, s i * (pace i * g t₀ i ^ 2) ^ 2 = 0 ∧
      ∑ i, s i * (pace i * g t₀ i ^ 2) ^ 3 = 0 := by
  have moves : ∀ t ∈ Set.Ioo t₁ t₂, ∀ i, HasDerivAt (fun x => pace i * g x i ^ 2) (2 * (pace i * g t i ^ 2) ^ 2) t := by
    intro t ht i
    refine (((h t ht i).2.fun_pow 2).const_mul (pace i)).congr_deriv ?_
    change pace i * (((2 : ℕ) : ℝ) * g t i ^ (2 - 1) * (pace i * g t i ^ 3)) = _
    push_cast
    ring
  have s1 : ∀ t ∈ Set.Ioo t₁ t₂, ∑ i, s i * (pace i * g t i ^ 2) = 0 := by
    intro t ht
    refine zero_on_stretch (f := fun x => ∑ i, s i * Real.log (g x i) - Real.log K) (fun x hx => ?_) ht ?_
    · rw [← keeps x hx, (log_powers fun i => (h x hx i).1).2, sub_self]
    · refine (HasDerivAt.fun_sum fun i _ => (((h t ht i).2.log (h t ht i).1.ne').const_mul (s i))).sub_const _
        |>.congr_deriv (Finset.sum_congr rfl fun i _ => ?_)
      have p := (h t ht i).1.ne'
      change s i * (pace i * g t i ^ 3 / g t i) = _
      field_simp
  have s2 : ∀ t ∈ Set.Ioo t₁ t₂, ∑ i, s i * (pace i * g t i ^ 2) ^ 2 = 0 := by
    intro t ht
    have h1 := zero_on_stretch s1 ht (HasDerivAt.fun_sum fun i _ => (moves t ht i).const_mul (s i))
    have h2 : (2 : ℝ) * ∑ i, s i * (pace i * g t i ^ 2) ^ 2 = 0 := by
      rw [← h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  refine ⟨s1 t₀ ht₀, s2 t₀ ht₀, ?_⟩
  have h1 := zero_on_stretch s2 ht₀ (HasDerivAt.fun_sum fun i _ => ((moves t₀ ht₀ i).fun_pow 2).const_mul (s i))
  have h2 : (4 : ℝ) * ∑ i, s i * (pace i * g t₀ i ^ 2) ^ 3 = 0 := by
    rw [← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  exact (mul_eq_zero.1 h2).resolve_left four_ne_zero

/-- **To first order in the Standard Model no product of powers of the strengths of the three forces keeps its value
along the history of any single world in which the weak and the strong force do not change in step, unless all its
exponents are zero.** The strengths are `g t 0` for hypercharge, `g t 1` for the weak force and `g t 2` for the strong
one, each with its own law of first order, on a stretch of energies above the masses of all particles. Here one world is
enough, also ours: in our world the two forces do not change in step. If they do, their quotient keeps its value
(`two_products_can_be_right`). -/
theorem strengths_keep_no_product {g : ℝ → Fin 3 → ℝ} {t₁ t₂ : ℝ} (h : ∀ t ∈ Set.Ioo t₁ t₂, ∀ i, 0 < g t i ∧
      HasDerivAt (fun s => g s i) (![41 / 10, -19 / 6, -7] i * g t i ^ 3) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo t₁ t₂) (apart : 19 / 6 * g t₀ 1 ^ 2 ≠ 7 * g t₀ 2 ^ 2) {s : Fin 3 → ℝ} {K : ℝ}
    (keeps : ∀ t ∈ Set.Ioo t₁ t₂, ∏ i, g t i ^ s i = K) : s = 0 := by
  obtain ⟨a1, a2⟩ := paces_apart (fun i => (h t₀ ht₀ i).1) apart
  obtain ⟨s1, s2, s3⟩ := strength_sums_vanish h ht₀ keeps
  exact three_powers a1 a2 s1 s2 s3

/-- **To first order in the Standard Model the strengths of the three forces of one single world are never fixed powers
of one basic number at all energies, and not of two either if the weak and the strong force do not change in step.** The
basic numbers may change with the energy in any way, and the factors in front and the exponents are fixed (`ArePowers`).
This holds in our world too, where the weak and the strong force do not change in step. So its three strengths need
three basic numbers. -/
theorem strengths_need_basic_numbers {g : ℝ → Fin 3 → ℝ} {t₁ t₂ : ℝ} (h : ∀ t ∈ Set.Ioo t₁ t₂, ∀ i, 0 < g t i ∧
      HasDerivAt (fun s => g s i) (![41 / 10, -19 / 6, -7] i * g t i ^ 3) t) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo t₁ t₂)
    {m : ℕ} {c : Fin 3 → ℝ} {e : Fin 3 → Fin m → ℝ} (powers : ∀ t ∈ Set.Ioo t₁ t₂, ArePowers c e (g t)) :
    2 ≤ m ∧ (19 / 6 * g t₀ 1 ^ 2 ≠ 7 * g t₀ 2 ^ 2 → 3 ≤ m) := by
  have keeps : ∀ s : Fin 3 → ℝ, (∀ k, ∑ i, s i * e i k = 0) → ∀ t ∈ Set.Ioo t₁ t₂, ∏ i, g t i ^ s i = ∏ i, c i ^ s i :=
    fun s hs t ht => powers_give_product (fun i => (h t ht i).1) (powers t ht) hs
  refine ⟨?_, fun apart => ?_⟩
  · by_contra hm
    obtain ⟨s, s0, hs⟩ := fewer_basic_numbers (fun i : Fin 2 => e i.castSucc)
      (by rw [Fintype.card_fin]; exact not_le.1 hm)
    obtain ⟨s1, s2, -⟩ := strength_sums_vanish h ht₀ (keeps ![s 0, s 1, 0] fun k => by
      have h1 := hs k
      rw [Fin.sum_univ_two] at h1
      rw [Fin.sum_univ_three]
      simpa using h1)
    rw [Fin.sum_univ_three] at s1 s2
    have p0 : 0 < pace 0 * g t₀ 0 ^ 2 := mul_pos (by norm_num [pace]) (pow_pos (h t₀ ht₀ 0).1 2)
    have p1 : pace 1 * g t₀ 1 ^ 2 < 0 := mul_neg_of_neg_of_pos (by norm_num [pace]) (pow_pos (h t₀ ht₀ 1).1 2)
    have e1 : s 0 * (pace 0 * g t₀ 0 ^ 2) + s 1 * (pace 1 * g t₀ 1 ^ 2) = 0 := by simpa using s1
    have e2 : s 0 * (pace 0 * g t₀ 0 ^ 2) ^ 2 + s 1 * (pace 1 * g t₀ 1 ^ 2) ^ 2 = 0 := by simpa using s2
    have h0 : s 0 = 0 := by
      have h1 : s 0 * (pace 0 * g t₀ 0 ^ 2 * (pace 0 * g t₀ 0 ^ 2 - pace 1 * g t₀ 1 ^ 2)) = 0 := by
        linear_combination e2 - pace 1 * g t₀ 1 ^ 2 * e1
      exact (mul_eq_zero.1 h1).resolve_right (mul_pos p0 (by linarith)).ne'
    have h1 : s 1 = 0 := by
      rw [h0, zero_mul, zero_add] at e1
      exact (mul_eq_zero.1 e1).resolve_right p1.ne
    exact s0 (funext fun i => by fin_cases i; exacts [h0, h1])
  · by_contra hm
    obtain ⟨s, s0, hs⟩ := fewer_basic_numbers e (by rw [Fintype.card_fin]; exact not_le.1 hm)
    exact s0 (strengths_keep_no_product h ht₀ apart (keeps s hs))

/-- **To first order in the Standard Model no product of powers of the mass ratios of the electron, the muon and the tau
keeps its value along the history of any single world in which these three masses are different, if the neutrinos have
no mass or are their own antiparticles, unless all its exponents are zero.** A product of powers of ratios is a product
of powers of the three masses whose exponents add up to zero. In the law of change the part `c` that is common to the
three masses may be any function of the energy. So the statement does not depend on the strengths, the quarks or the
Higgs field's own number. -/
theorem lepton_ratios_keep_no_product {y : ℝ → Fin 3 → ℝ} {c : ℝ → ℝ} {t₁ t₂ : ℝ}
    (h : ∀ t ∈ Set.Ioo t₁ t₂, ∀ i, 0 < y t i ∧ HasDerivAt (fun s => y s i) ((3 / 2 * y t i ^ 2 + c t) * y t i) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo t₁ t₂) (different : Function.Injective (y t₀)) {p : Fin 3 → ℝ} (ratio : ∑ i, p i = 0)
    {K : ℝ} (keeps : ∀ t ∈ Set.Ioo t₁ t₂, ∏ i, y t i ^ p i = K) : p = 0 := by
  have moves : ∀ t ∈ Set.Ioo t₁ t₂, ∀ i,
      HasDerivAt (fun x => y x i ^ 2) (3 * (y t i ^ 2) ^ 2 + 2 * c t * y t i ^ 2) t := by
    intro t ht i
    refine ((h t ht i).2.fun_pow 2).congr_deriv ?_
    push_cast
    ring
  have s1 : ∀ t ∈ Set.Ioo t₁ t₂, ∑ i, p i * y t i ^ 2 = 0 := by
    intro t ht
    have h1 := zero_on_stretch (f := fun x => ∑ i, p i * Real.log (y x i) - Real.log K) (fun x hx => by
      rw [← keeps x hx, (log_powers fun i => (h x hx i).1).2, sub_self]) ht
      ((HasDerivAt.fun_sum fun i _ => (((h t ht i).2.log (h t ht i).1.ne').const_mul (p i))).sub_const _)
    have h2 : (3 / 2 : ℝ) * ∑ i, p i * y t i ^ 2 + c t * ∑ i, p i = 0 := by
      rw [← h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have q := (h t ht i).1.ne'
      field_simp
    rw [ratio, mul_zero, add_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
  have s2 : ∀ t ∈ Set.Ioo t₁ t₂, ∑ i, p i * (y t i ^ 2) ^ 2 = 0 := by
    intro t ht
    have h1 := zero_on_stretch s1 ht (HasDerivAt.fun_sum fun i _ => (moves t ht i).const_mul (p i))
    have h2 : (3 : ℝ) * ∑ i, p i * (y t i ^ 2) ^ 2 + 2 * c t * ∑ i, p i * y t i ^ 2 = 0 := by
      rw [← h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [s1 t ht, mul_zero, add_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left three_ne_zero
  have s3 : ∑ i, p i * (y t₀ i ^ 2) ^ 3 = 0 := by
    have h1 := zero_on_stretch s2 ht₀ (HasDerivAt.fun_sum fun i _ => ((moves t₀ ht₀ i).fun_pow 2).const_mul (p i))
    have h2 : (6 : ℝ) * ∑ i, p i * (y t₀ i ^ 2) ^ 3 + 4 * c t₀ * ∑ i, p i * (y t₀ i ^ 2) ^ 2 = 0 := by
      rw [← h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [s2 t₀ ht₀, mul_zero, add_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
  refine three_powers (fun i => pow_ne_zero 2 (h t₀ ht₀ i).1.ne') (fun i k hik => different ?_) (s1 t₀ ht₀)
    (s2 t₀ ht₀) s3
  exact (pow_left_inj₀ (h t₀ ht₀ i).1.le (h t₀ ht₀ k).1.le two_ne_zero).1 hik

end WhatRulesFix

/-! ### In a world with roughly our numbers every mass ratio drifts

The section before leaves a gap. A rule that ties the mixing of the quarks to masses or strengths might still set the
ratio of two masses. For a world with roughly our numbers this gap is closed here by a simple observation. A rule that
is right at every energy and holds in a world holds along the whole history of this world. If it sets the ratio of two
masses to one value, the ratio stands still along that history. So one only has to ask whether the ratio moves.

It does. Twelve elementary particles are known that have a mass and are not neutrinos: six quarks, the electron, the
muon, the tau, the W, the Z and the Higgs particle. Here their masses are numbers that go with an energy, of about the
mass of the top quark or above (`twelveMasses`). In a world whose numbers lie in the ranges of `RoughlyOurs` no two of
the twelve change at the same pace and none stands still, to first order in the Standard Model (`paces_differ`). So at
that energy each of these masses and each ratio of two of them is changing (`every_mass_ratio_is_changing`), and no rule
that is right at every energy and holds in such a world sets one of them to one value, whatever the rule names
(`no_rule_sets_a_mass_ratio`, `no_rule_sets_a_mass`).

This leaves room for three things. Some ratios change very little: that of the muon and the electron by about one part
in ten million up to the energy at which gravity becomes strong (by a program, not formalised). So a rule can be nearly
right at every energy. A rule may also tie the ratios to each other or to other numbers. And a rule for one energy is
not touched, nor one for particles at rest, each at its own energy.

That masses drift is textbook. For particles with the same charges it is the Higgs field that makes the ratio drift. It
acts on heavy particles more strongly than on light ones, and through the mixing a quark also feels the heavy quarks of
the other kind. For the strange and the down quark this second effect decides. If nature tells some particles apart only
by their masses, as it does with the electron, the muon and the tau if the neutrinos have no mass, the ratio of two of
these masses rests exactly where the law gives both the same pace, to whatever order one calculates
(`ratio_rests_only_at_equal_paces`). And what is added to the law of first order does not stop a ratio as long as the
additions to the two paces differ by less than the two paces do (`small_additions_leave_ratios_moving`). Second order
passes this test for all twelve masses of our world (by a program, not formalised).

The proof follows one history. Its numbers at one energy determine it near this energy (`same_history`). So it is the
history in which masses and turnings move (`lifted_history`), and there each mass changes at its own pace
(`sizes_move`). The ranges put the twelve paces in one order.
-/

section DriftingRatios

open Matrix Filter Topology

/-- Twelve masses of a world, divided by about 174 GeV. The first row holds the masses of the three up-type quarks, the
second those of the three down-type quarks, the third those of the electron, the muon and the tau, and the last those of
the W, the Z and the Higgs particle. Here `u` and `d` are the masses of the quarks, and `y` holds the other masses, the
strengths and the Higgs field's own number, as in `AllNumbers`. The 174 GeV are the size of the Higgs field in the
vacuum. That the last three masses depend in this way on the strengths and on the Higgs field's own number is textbook,
to lowest order. All twelve go with an energy. The mass of a particle at rest is another number. -/
noncomputable def twelveMasses (u d : Fin 3 → ℝ) (y : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ) (i : Fin 4 × Fin 3) : ℝ :=
  ![u, d, y.1, ![y.2.1 1 / √2, √((y.2.1 1 ^ 2 + 3 / 5 * y.2.1 0 ^ 2) / 2), √(2 * y.2.2)]] i.1 i.2

/-- Ranges for the numbers of a world, with the masses divided by about 174 GeV. Our world lies in them at an energy of
about the mass of the top quark (not formalised). The measured values are in Xing, Zhang and Zhou (2012), tables I and
II, for the masses, in Buttazzo and others (2013), eqs. (55) and (57) to (60), for the top quark, the strengths and the
Higgs field's own number, which is twice theirs, and in the Review of Particle Physics for the mixing. -/
structure RoughlyOurs (x : AllNumbers) (u d : Fin 3 → ℝ) (V : Matrix (Fin 3) (Fin 3) ℂ) : Prop where
  up : u 0 < 1 / 50000
  charm : 1 / 400 < u 1 ∧ u 1 < 1 / 250
  top : 37 / 40 < u 2 ∧ u 2 < 19 / 20
  strange : d 1 < 1 / 2000
  bottom : d 2 < 1 / 50
  topStrange : 1 / 40 < ‖V 2 1‖ ∧ ‖V 2 1‖ < 1 / 20
  topDown : ‖V 2 0‖ < 1 / 80
  charmBottom : ‖V 1 2‖ < 1 / 20
  leptons : 0 < x.2.1 0 ∧ x.2.1 0 < x.2.1 1 ∧ x.2.1 1 < x.2.1 2 ∧ x.2.1 2 < 1 / 50
  hypercharge : 1 / 5 < x.2.2.1 0 ^ 2 ∧ x.2.2.1 0 ^ 2 < 9 / 40
  weak : 2 / 5 < x.2.2.1 1 ^ 2 ∧ x.2.2.1 1 ^ 2 < 11 / 25
  weakPositive : 0 < x.2.2.1 1
  strong : 13 / 10 < x.2.2.1 2 ^ 2 ∧ x.2.2.1 2 ^ 2 < 7 / 5
  higgs : 6 / 25 < x.2.2.2 ∧ x.2.2.2 < 13 / 50

/-- The paces of the twelve masses. The pace is the change of the logarithm. Here `w` holds the squares of the sizes of
the mixing, `g` the strengths, `h` the Higgs field's own number, `H` its change, and `T` the sum of the squares of all
masses of matter. For `none`, which stands for the number 1, the pace is zero. -/
private noncomputable def massPace (u d : Fin 3 → ℝ) (w : Fin 3 → Fin 3 → ℝ) (y g : Fin 3 → ℝ) (h T H : ℝ) :
    Option (Fin 4 × Fin 3) → ℝ := fun i => i.elim 0 fun i =>
  ![fun n => 3 / 2 * (u n ^ 2 - ∑ l, w n l * d l ^ 2) + (T - (17 / 20 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2)),
    fun n => 3 / 2 * (d n ^ 2 - ∑ k, w k n * u k ^ 2) + (T - (1 / 4 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2)),
    fun n => 3 / 2 * y n ^ 2 + (T - 9 / 4 * g 0 ^ 2 - 9 / 4 * g 1 ^ 2),
    ![-19 / 6 * g 1 ^ 2, (-19 / 6 * g 1 ^ 4 + 123 / 50 * g 0 ^ 4) / (g 1 ^ 2 + 3 / 5 * g 0 ^ 2), H / (2 * h)]] i.1 i.2

/-- the place of each of the twelve masses if they are put in the order of their paces; the pace zero has place 9 -/
private def paceRank : Option (Fin 4 × Fin 3) → Fin 13 := fun i => i.elim 9 fun i =>
  ![![2, 3, 6], ![5, 4, 1], ![10, 11, 12], ![7, 8, 0]] i.1 i.2

/-- if thirteen numbers increase in this order, no two of them are equal -/
private theorem thirteen_differ {f : Option (Fin 4 × Fin 3) → ℝ} (h1 : f (some (3, 2)) < f (some (1, 2)))
    (h2 : f (some (1, 2)) < f (some (0, 0))) (h3 : f (some (0, 0)) < f (some (0, 1)))
    (h4 : f (some (0, 1)) < f (some (1, 1))) (h5 : f (some (1, 1)) < f (some (1, 0)))
    (h6 : f (some (1, 0)) < f (some (0, 2))) (h7 : f (some (0, 2)) < f (some (3, 0)))
    (h8 : f (some (3, 0)) < f (some (3, 1))) (h9 : f (some (3, 1)) < f none) (h10 : f none < f (some (2, 0)))
    (h11 : f (some (2, 0)) < f (some (2, 1))) (h12 : f (some (2, 1)) < f (some (2, 2))) : Function.Injective f := by
  have order : StrictMono (![f (some (3, 2)), f (some (1, 2)), f (some (0, 0)), f (some (0, 1)), f (some (1, 1)),
      f (some (1, 0)), f (some (0, 2)), f (some (3, 0)), f (some (3, 1)), f none, f (some (2, 0)), f (some (2, 1)),
      f (some (2, 2))] : Fin 13 → ℝ) := by
    simp only [strictMono_vecCons, Matrix.cons_val_zero]
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, Subsingleton.strictMono (α := Fin 1) _⟩
  have rank : Function.Injective paceRank := by decide
  convert order.injective.comp rank using 1
  funext z
  rcases z with _ | ⟨n, i⟩
  · rfl
  · fin_cases n <;> fin_cases i <;> rfl

/-- the mass of the Higgs particle changes at a lower pace than that of the bottom quark -/
private theorem higgs_below_bottom {h G₀ G₁ G₂ S T F U : ℝ} (higgs : 6 / 25 < h ∧ h < 13 / 50)
    (g0 : 1 / 5 < G₀ ∧ G₀ < 9 / 40)
    (g1 : 2 / 5 < G₁ ∧ G₁ < 11 / 25) (g2 : 13 / 10 < G₂ ∧ G₂ < 7 / 5) (hU : (37 / 40) ^ 2 < U) (hS : S < U + 1 / 50000)
    (hT : T < 3 * U + 1 / 400) (hF : 3 * U ^ 2 ≤ F) :
    12 * h ^ 2 - (9 / 5 * G₀ + 9 * G₁) * h + 27 / 100 * G₀ ^ 2 + 9 / 10 * G₀ * G₁ + 9 / 4 * G₁ ^ 2 + 4 * T * h -
      4 * F < (T - 3 / 2 * S - (1 / 4 * G₀ + 9 / 4 * G₁ + 8 * G₂)) * (2 * h) := by
  obtain ⟨⟨h1, h2⟩, ⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := And.intro higgs (And.intro g0 (And.intro g1 g2))
  have h0 : 0 < h := by linarith
  have e1 : h * h ≤ 13 / 50 * (13 / 50) := mul_le_mul h2.le h2.le h0.le (by norm_num)
  have e2 : 1 / 5 * (6 / 25) ≤ G₀ * h := mul_le_mul a1.le h1.le (by norm_num) (by linarith)
  have e3 : 2 / 5 * (6 / 25) ≤ G₁ * h := mul_le_mul b1.le h1.le (by norm_num) (by linarith)
  have e4 : G₀ * G₀ ≤ 9 / 40 * (9 / 40) := mul_le_mul a2.le a2.le (by linarith) (by norm_num)
  have e5 : G₀ * G₁ ≤ 9 / 40 * (11 / 25) := mul_le_mul a2.le b2.le (by linarith) (by norm_num)
  have e6 : G₁ * G₁ ≤ 11 / 25 * (11 / 25) := mul_le_mul b2.le b2.le (by linarith) (by norm_num)
  have e7 : T * h ≤ (3 * U + 1 / 400) * (13 / 50) :=
    (mul_le_mul_of_nonneg_right hT.le h0.le).trans (mul_le_mul_of_nonneg_left h2.le (by nlinarith))
  have e8 : S * h ≤ (U + 1 / 50000) * (13 / 50) :=
    (mul_le_mul_of_nonneg_right hS.le h0.le).trans (mul_le_mul_of_nonneg_left h2.le (by nlinarith))
  have e9 : G₂ * h ≤ 7 / 5 * (13 / 50) := mul_le_mul c2.le h2.le h0.le (by norm_num)
  have e10 : (37 / 40) ^ 2 * U ≤ U * U := mul_le_mul_of_nonneg_right hU.le (by nlinarith)
  linarith

/-- the pace of the mass of the Z particle lies between that of the W particle and zero -/
private theorem z_between {a b : ℝ} (ha : 2 / 5 < a) (hb : 0 < b) (hb' : b < 9 / 40) :
    -19 / 6 * a < (-19 / 6 * a ^ 2 + 123 / 50 * b ^ 2) / (a + 3 / 5 * b) ∧
      (-19 / 6 * a ^ 2 + 123 / 50 * b ^ 2) / (a + 3 / 5 * b) < 0 := by
  have h1 : 0 < a + 3 / 5 * b := by linarith
  have h2 : 0 < a * b := mul_pos (by linarith) hb
  have h3 : b * b < 2 / 5 * (2 / 5) := mul_lt_mul'' (by linarith) (by linarith) hb.le hb.le
  have h4 : 2 / 5 * (2 / 5) < a * a := mul_lt_mul'' ha ha (by norm_num) (by norm_num)
  have h5 : 0 < b * b := mul_pos hb hb
  exact ⟨(lt_div_iff₀ h1).2 (by linarith), div_neg_of_neg_of_pos (by linarith) h1⟩

/-- In a world with roughly our numbers no two of the twelve masses change at the same pace, and none stands still. -/
private theorem paces_differ {u d : Fin 3 → ℝ} {w : Fin 3 → Fin 3 → ℝ} {y g : Fin 3 → ℝ} {h T H : ℝ}
    (pos : ∀ i j, 0 ≤ w i j) (row : ∀ i, ∑ j, w i j = 1) (hu : Rising u) (hd : Rising d)
    (up : u 0 < 1 / 50000) (charm : 1 / 400 < u 1 ∧ u 1 < 1 / 250) (top : 37 / 40 < u 2 ∧ u 2 < 19 / 20)
    (strange : d 1 < 1 / 2000) (bottom : d 2 < 1 / 50) (w21 : 1 / 1600 < w 2 1 ∧ w 2 1 < 1 / 400)
    (w20 : w 2 0 < 1 / 6400) (w12 : w 1 2 < 1 / 400) (electron : 0 < y 0) (muon : y 0 < y 1)
    (tau : y 1 < y 2 ∧ y 2 < 1 / 50) (g0 : 1 / 5 < g 0 ^ 2 ∧ g 0 ^ 2 < 9 / 40)
    (g1 : 2 / 5 < g 1 ^ 2 ∧ g 1 ^ 2 < 11 / 25) (g2 : 13 / 10 < g 2 ^ 2 ∧ g 2 ^ 2 < 7 / 5)
    (higgs : 6 / 25 < h ∧ h < 13 / 50) (hT : T = 3 * ∑ i, u i ^ 2 + 3 * ∑ i, d i ^ 2 + ∑ i, y i ^ 2)
    (hH : H = 12 * h ^ 2 - (9 / 5 * g 0 ^ 2 + 9 * g 1 ^ 2) * h + 27 / 100 * g 0 ^ 4 + 9 / 10 * g 0 ^ 2 * g 1 ^ 2 +
      9 / 4 * g 1 ^ 4 + 4 * T * h - 4 * (3 * ∑ i, u i ^ 4 + 3 * ∑ i, d i ^ 4 + ∑ i, y i ^ 4)) :
    Function.Injective (massPace u d w y g h T H) := by
  obtain ⟨u0, u1, u2⟩ := hu
  obtain ⟨d0, d1, d2⟩ := hd
  have square : ∀ {a b : ℝ}, 0 ≤ a → a < b → a ^ 2 < b ^ 2 := fun ha hab => pow_lt_pow_left₀ hab ha two_ne_zero
  have a0 : 0 < u 0 ^ 2 ∧ u 0 ^ 2 < (1 / 50000) ^ 2 := ⟨pow_pos u0 2, square u0.le up⟩
  have a1 : (1 / 400) ^ 2 < u 1 ^ 2 ∧ u 1 ^ 2 < (1 / 250) ^ 2 :=
    ⟨square (by norm_num) charm.1, square (u0.trans u1).le charm.2⟩
  have a2 : (37 / 40) ^ 2 < u 2 ^ 2 ∧ u 2 ^ 2 < (19 / 20) ^ 2 :=
    ⟨square (by norm_num) top.1, square ((u0.trans u1).trans u2).le top.2⟩
  have b0 : 0 < d 0 ^ 2 ∧ d 0 ^ 2 < (1 / 2000) ^ 2 := ⟨pow_pos d0 2, square d0.le (d1.trans strange)⟩
  have b1 : 0 < d 1 ^ 2 ∧ d 1 ^ 2 < (1 / 2000) ^ 2 :=
    ⟨pow_pos (d0.trans d1) 2, square (d0.trans d1).le strange⟩
  have b2 : 0 < d 2 ^ 2 ∧ d 2 ^ 2 < (1 / 50) ^ 2 :=
    ⟨pow_pos ((d0.trans d1).trans d2) 2, square ((d0.trans d1).trans d2).le bottom⟩
  have c0 : 0 < y 0 ^ 2 := pow_pos electron 2
  have c1 : y 0 ^ 2 < y 1 ^ 2 := square electron.le muon
  have c2 : y 1 ^ 2 < y 2 ^ 2 ∧ y 2 ^ 2 < (1 / 50) ^ 2 :=
    ⟨square (electron.trans muon).le tau.1, square ((electron.trans muon).trans tau.1).le tau.2⟩
  have small : ∀ i j, w i j ≤ 1 := fun i j => by
    rw [← row i]
    exact Finset.single_le_sum (f := fun j => w i j) (fun l _ => pos i l) (Finset.mem_univ j)
  have pu : ∀ i j, 0 ≤ w i j * u i ^ 2 ∧ w i j * u i ^ 2 ≤ u i ^ 2 := fun i j =>
    ⟨mul_nonneg (pos i j) (sq_nonneg _), mul_le_of_le_one_left (sq_nonneg _) (small i j)⟩
  have pd : ∀ i j, 0 ≤ w i j * d j ^ 2 ∧ w i j * d j ^ 2 ≤ d j ^ 2 := fun i j =>
    ⟨mul_nonneg (pos i j) (sq_nonneg _), mul_le_of_le_one_left (sq_nonneg _) (small i j)⟩
  have e1 : w 1 2 * d 2 ^ 2 ≤ 1 / 400 * (1 / 50) ^ 2 := mul_le_mul w12.le b2.2.le b2.1.le (by norm_num)
  have e2 : 1 / 1600 * (37 / 40) ^ 2 ≤ w 2 1 * u 2 ^ 2 := mul_le_mul w21.1.le a2.1.le (by norm_num) (pos 2 1)
  have e3 : w 2 1 * u 2 ^ 2 ≤ 1 / 400 * (19 / 20) ^ 2 := mul_le_mul w21.2.le a2.2.le (sq_nonneg _) (by norm_num)
  have e4 : w 2 0 * u 2 ^ 2 ≤ 1 / 6400 * (19 / 20) ^ 2 := mul_le_mul w20.le a2.2.le (sq_nonneg _) (by norm_num)
  have e5 : (1 - 1 / 400 - 1 / 6400) * (37 / 40) ^ 2 ≤ w 2 2 * u 2 ^ 2 := by
    have h2 := row 2
    rw [Fin.sum_univ_three] at h2
    exact mul_le_mul (by linarith) a2.1.le (by norm_num) (pos 2 2)
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three] at hT hH
  norm_num at a0 a1 a2 b0 b1 b2 c2 e1 e2 e3 e4 e5
  obtain ⟨⟨a01, a02⟩, ⟨a11, a12⟩, ⟨a21, a22⟩⟩ := And.intro a0 (And.intro a1 a2)
  obtain ⟨⟨b01, b02⟩, ⟨b11, b12⟩, ⟨b21, b22⟩⟩ := And.intro b0 (And.intro b1 b2)
  obtain ⟨⟨c21, c22⟩, ⟨g01, g02⟩, ⟨g11, g12⟩, ⟨g21, g22⟩⟩ := And.intro c2 (And.intro g0 (And.intro g1 g2))
  have up_pace : ∀ n, massPace u d w y g h T H (some (0, n)) = 3 / 2 * (u n ^ 2 - (w n 0 * d 0 ^ 2 + w n 1 * d 1 ^ 2 +
      w n 2 * d 2 ^ 2)) + (T - (17 / 20 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2)) := fun n => by
    rw [← Fin.sum_univ_three fun l => w n l * d l ^ 2]
    rfl
  have down_pace : ∀ n, massPace u d w y g h T H (some (1, n)) = 3 / 2 * (d n ^ 2 - (w 0 n * u 0 ^ 2 +
      w 1 n * u 1 ^ 2 + w 2 n * u 2 ^ 2)) + (T - (1 / 4 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2)) := fun n => by
    rw [← Fin.sum_univ_three fun k => w k n * u k ^ 2]
    rfl
  have lepton_pace : ∀ n, massPace u d w y g h T H (some (2, n)) = 3 / 2 * y n ^ 2 + (T - 9 / 4 * g 0 ^ 2 -
      9 / 4 * g 1 ^ 2) := fun _ => rfl
  have w_pace : massPace u d w y g h T H (some (3, 0)) = -19 / 6 * g 1 ^ 2 := rfl
  have z_pace : massPace u d w y g h T H (some (3, 1)) =
      (-19 / 6 * g 1 ^ 4 + 123 / 50 * g 0 ^ 4) / (g 1 ^ 2 + 3 / 5 * g 0 ^ 2) := rfl
  have higgs_pace : massPace u d w y g h T H (some (3, 2)) = H / (2 * h) := rfl
  have none_pace : massPace u d w y g h T H none = 0 := rfl
  have g04 : g 0 ^ 4 = (g 0 ^ 2) ^ 2 := by ring
  have g14 : g 1 ^ 4 = (g 1 ^ 2) ^ 2 := by ring
  have bottom_pace : massPace u d w y g h T H (some (1, 2)) ≥ T - 3 / 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) -
      (1 / 4 * g 0 ^ 2 + 9 / 4 * g 1 ^ 2 + 8 * g 2 ^ 2) := by
    rw [down_pace]
    linarith [(pu 0 2).2, (pu 1 2).2, (pu 2 2).2]
  refine thirteen_differ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine lt_of_lt_of_le ?_ bottom_pace
    rw [higgs_pace, div_lt_iff₀ (by linarith [higgs.1]), hH, g04, g14]
    refine higgs_below_bottom (U := u 2 ^ 2) higgs g0 g1 g2 (by norm_num; exact a21) (by linarith) (by linarith) ?_
    have f : ∀ r : ℝ, 0 ≤ r ^ 4 := fun r => by positivity
    have e : u 2 ^ 4 = (u 2 ^ 2) ^ 2 := by ring
    linarith [f (u 0), f (u 1), f (d 0), f (d 1), f (d 2), f (y 0), f (y 1), f (y 2)]
  · rw [down_pace, up_pace]
    linarith [(pu 0 2).1, (pu 1 2).1, (pd 0 0).2, (pd 0 1).2, (pd 0 2).2]
  · rw [up_pace, up_pace]
    linarith [(pd 0 0).1, (pd 0 1).1, (pd 0 2).1, (pd 1 0).2, (pd 1 1).2]
  · rw [up_pace, down_pace]
    linarith [(pd 1 0).1, (pd 1 1).1, (pd 1 2).1, (pu 0 1).2, (pu 1 1).2]
  · rw [down_pace, down_pace]
    linarith [(pu 0 1).1, (pu 1 1).1, (pu 0 0).2, (pu 1 0).2]
  · rw [down_pace, up_pace]
    linarith [(pu 0 0).1, (pu 1 0).1, (pu 2 0).1, (pd 2 0).2, (pd 2 1).2, (pd 2 2).2]
  · rw [up_pace, w_pace]
    linarith [(pd 2 0).1, (pd 2 1).1, (pd 2 2).1]
  · rw [w_pace, z_pace, g04, g14]
    exact (z_between g11 (by linarith) g02).1
  · rw [z_pace, none_pace, g04, g14]
    exact (z_between g11 (by linarith) g02).2
  · rw [none_pace, lepton_pace]
    linarith
  · rw [lepton_pace, lepton_pace]
    linarith
  · rw [lepton_pace, lepton_pace]
    linarith

/-- a history that obeys the law has the change that the law gives -/
private theorem change_of_runs {b : Fin 3 → ℝ} {x : ℝ → AllNumbers} {t : ℝ} (h : AllNumbersRun b x t) :
    HasDerivAt x (allChange b (x t)) t := by
  have h1 : HasDerivAt (fun u => (x u).1.1) (allChange b (x t)).1.1 t :=
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
      refine (h.quarks i j).1.congr_deriv ?_
      rw [← table_drifts]
      simp only [allChange, pushApart_eval, firstGrows_eval, secondGrows_eval]
      change _ = ((3 / 2 : ℝ) • ((of (x t).1.1 * (of (x t).1.1)ᴴ - of (x t).1.2 * (of (x t).1.2)ᴴ) * of (x t).1.1) +
        (_ : ℝ) • of (x t).1.1 + (_ : ℝ) • (0 : Matrix (Fin 3) (Fin 3) ℂ)) i j
      rw [smul_zero, add_zero]
      rfl
  have h2 : HasDerivAt (fun u => (x u).1.2) (allChange b (x t)).1.2 t :=
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
      refine (h.quarks i j).2.congr_deriv ?_
      rw [← table_drifts]
      simp only [allChange, pushApart_eval, firstGrows_eval, secondGrows_eval]
      change _ = ((3 / 2 : ℝ) • ((of (x t).1.2 * (of (x t).1.2)ᴴ - of (x t).1.1 * (of (x t).1.1)ᴴ) * of (x t).1.2) +
        (_ : ℝ) • (0 : Matrix (Fin 3) (Fin 3) ℂ) + (_ : ℝ) • of (x t).1.2) i j
      rw [smul_zero, add_zero]
      rfl
  have h3 : HasDerivAt (fun u => (x u).2.1) (allChange b (x t)).2.1 t := hasDerivAt_pi.2 fun i => by
    refine (h.leptons i).congr_deriv ?_
    change _ = (3 / 2 : ℝ) * (x t).2.1 i ^ 3 + _ * (x t).2.1 i
    ring
  have h4 : HasDerivAt (fun u => (x u).2.2.1) (allChange b (x t)).2.2.1 t := hasDerivAt_pi.2 h.strengths
  exact (h1.prodMk h2).prodMk (h3.prodMk (h4.prodMk h.higgs))

/-- Two histories that agree at one energy agree near it: the numbers of a world at one energy determine its history. -/
private theorem same_history {b : Fin 3 → ℝ} {x y : ℝ → AllNumbers} {t₀ : ℝ} (hx : ∀ᶠ t in 𝓝 t₀, AllNumbersRun b x t)
    (hy : ∀ᶠ t in 𝓝 t₀, AllNumbersRun b y t) (h : x t₀ = y t₀) : x =ᶠ[𝓝 t₀] y := by
  obtain ⟨K, S, hS, lip⟩ := ((allChange_analytic b).contDiff.contDiffAt (x := x t₀)).exists_lipschitzOnWith
  have inside : ∀ z : ℝ → AllNumbers, (∀ᶠ t in 𝓝 t₀, AllNumbersRun b z t) → x t₀ = z t₀ →
      ∀ᶠ t in 𝓝 t₀, HasDerivAt z (allChange b (z t)) t ∧ z t ∈ S := fun z hz e => by
    filter_upwards [hz, (change_of_runs hz.self_of_nhds).continuousAt.eventually_mem (by rwa [← e])] with t h1 h2
    exact ⟨change_of_runs h1, h2⟩
  exact ODE_solution_unique_of_eventually (v := fun _ => allChange b) (s := fun _ => S)
    (Eventually.of_forall fun _ => lip) (inside x hx rfl) (inside y hy h) h

/-- masses that are different stay so for a while -/
private theorem stays_rising {s : ℝ → Lift} {t₀ : ℝ} (cont : ContinuousAt s t₀) (n : Fin 4)
    (h : Rising ((s t₀).2.1 n)) : ∀ᶠ t in 𝓝 t₀, Rising ((s t).2.1 n) :=
  (ContinuousAt.comp (g := fun s : Lift => s.2.1 n) (by fun_prop) cont).eventually_mem (rising_open.mem_nhds h)

/-- Near each energy a history can be written with turnings that follow it. -/
private theorem lifted_history {x : ℝ → AllNumbers} {u d : ℝ → Fin 3 → ℝ} {V : ℝ → Matrix (Fin 3) (Fin 3) ℂ} {t₀ : ℝ}
    (h : ∀ᶠ t in 𝓝 t₀, AllNumbersRun ![41 / 10, -19 / 6, -7] x t ∧ HasMasses (x t) (u t) (d t) (V t)) :
    ∃ s : ℝ → Lift, HasDerivAt s (s t₀).change t₀ ∧ (s t₀).Turns ∧
      (s t₀).2 = (![u t₀, d t₀, (x t₀).2.1, (x t₀).2.2.1], (x t₀).2.2.2) ∧ (s t₀).mixing = V t₀ ∧
      ∀ᶠ t in 𝓝 t₀, u t = (s t).2.1 0 ∧ d t = (s t).2.1 1 ∧ (x t).2 = (s t).world.2 := by
  have now := h.self_of_nhds
  obtain ⟨s₀, turns, e, mix, world⟩ := lift_of_masses now.2
  have up : Rising (s₀.2.1 0) := by rw [e]; exact now.2.up
  have down : Rising (s₀.2.1 1) := by rw [e]; exact now.2.down
  obtain ⟨r, r0, ε, hε, hr⟩ := lift_history up down turns
  -- the same history, with `t₀` as its start
  obtain ⟨s, hs⟩ : ∃ s : ℝ → Lift, s = fun t => r (t - t₀) := ⟨_, rfl⟩
  have s0 : s t₀ = s₀ := by
    rw [hs]
    change r (t₀ - t₀) = s₀
    rw [sub_self, r0]
  have near : ∀ᶠ t in 𝓝 t₀, HasDerivAt s (s t).change t ∧ (s t).Turns := by
    filter_upwards [Ioo_mem_nhds (by linarith : t₀ - ε < t₀) (by linarith : t₀ < t₀ + ε)] with t ht
    have h1 := hr (t - t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hs]
    exact ⟨h1.1.comp_sub_const t t₀, h1.2⟩
  have cont : ContinuousAt s t₀ := near.self_of_nhds.1.continuousAt
  have ru := stays_rising cont 0 (by rw [s0]; exact up)
  have rd := stays_rising cont 1 (by rw [s0]; exact down)
  have same : x =ᶠ[𝓝 t₀] fun t => (s t).world := same_history (h.mono fun _ h1 => h1.1) (by
    filter_upwards [near, ru, rd] with t h1 h2 h3
    exact lift_runs h1.1 h1.2 h2 h3) (by rw [s0, world])
  refine ⟨s, near.self_of_nhds.1, by rw [s0]; exact turns, by rw [s0, e], by rw [s0, mix], ?_⟩
  filter_upwards [h, near, ru, rd, same] with t h1 h2 h3 h4 h5
  obtain ⟨ru', rd', T, T', S, S', hT, hT', hS, hS', -, h₁, h₂⟩ := h1.2
  rw [h5] at h₁ h₂
  exact ⟨(masses_unique h3 ru' (h2.2 0) hT (h2.2 2) hS h₁).1.symm,
    (masses_unique h4 rd' (h2.2 1) hT' (h2.2 3) hS' h₂).1.symm, by rw [h5]⟩

/-- a root changes at half the pace of the number below it -/
private theorem root_moves {F : ℝ → ℝ} {F' t : ℝ} (h : HasDerivAt F F' t) (pos : 0 < F t) :
    HasDerivAt (fun x => √(F x)) (F' / (2 * F t) * √(F t)) t := by
  refine (h.sqrt pos.ne').congr_deriv ?_
  have h1 := Real.sqrt_pos.2 pos
  have h2 := Real.sq_sqrt pos.le
  rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-2 * F') * h2

/-- the ratio of two numbers changes at the difference of their paces -/
private theorem ratio_moves {f g : ℝ → ℝ} {p q t : ℝ} (hf : HasDerivAt f (p * f t) t) (hg : HasDerivAt g (q * g t) t)
    (h0 : g t ≠ 0) : HasDerivAt (fun x => f x / g x) ((p - q) * (f t / g t)) t :=
  (hf.fun_div hg h0).congr_deriv (by field_simp)

/-- the twelve masses, and for `none` the number 1 -/
private noncomputable def Lift.sizes (s : Lift) (i : Option (Fin 4 × Fin 3)) : ℝ :=
  i.elim 1 (twelveMasses (s.2.1 0) (s.2.1 1) s.world.2)

/-- their paces -/
private noncomputable def Lift.pace (s : Lift) : Option (Fin 4 × Fin 3) → ℝ :=
  massPace (s.2.1 0) (s.2.1 1) (fun i j => ‖s.mixing i j‖ ^ 2) (s.2.1 2) (s.2.1 3) s.2.2 s.total s.higgsMove

/-- along a history each of the twelve masses changes at its pace -/
private theorem sizes_move {s : ℝ → Lift} {t : ℝ} (h : HasDerivAt s (s t).change t) (weak : (s t).2.1 3 1 ≠ 0)
    (higgs : 0 < (s t).2.2) (i : Option (Fin 4 × Fin 3)) :
    HasDerivAt (fun x => (s x).sizes i) ((s t).pace i * (s t).sizes i) t := by
  rcases i with _ | ⟨n, i⟩
  · exact (hasDerivAt_const t (1 : ℝ)).congr_deriv (zero_mul _).symm
  have g0 := number_moves h 3 0
  have g1 := number_moves h 3 1
  fin_cases n
  · refine (number_moves h 0 i).congr_deriv ?_
    change massMove ((s t).2.1 0) (s t).seenByUp (s t).upCommon i = _
    rw [massMove, (seen_diagonal (s t) i).1]
    rfl
  · refine (number_moves h 1 i).congr_deriv ?_
    change massMove ((s t).2.1 1) (s t).seenByDown (s t).downCommon i = _
    rw [massMove, (seen_diagonal (s t) i).2]
    rfl
  · exact number_moves h 2 i
  · fin_cases i
    · refine (g1.div_const √2).congr_deriv ?_
      change -19 / 6 * (s t).2.1 3 1 ^ 3 / √2 = -19 / 6 * (s t).2.1 3 1 ^ 2 * ((s t).2.1 3 1 / √2)
      ring
    · have h1 : 0 < ((s t).2.1 3 1 ^ 2 + 3 / 5 * (s t).2.1 3 0 ^ 2) / 2 := by positivity
      refine (root_moves (F := fun x => ((s x).2.1 3 1 ^ 2 + 3 / 5 * (s x).2.1 3 0 ^ 2) / 2)
        (((g1.fun_pow 2).add ((g0.fun_pow 2).const_mul (3 / 5))).div_const 2) h1).congr_deriv ?_
      refine congrArg₂ _ ?_ rfl
      change _ = (-19 / 6 * (s t).2.1 3 1 ^ 4 + 123 / 50 * (s t).2.1 3 0 ^ 4) / ((s t).2.1 3 1 ^ 2 +
        3 / 5 * (s t).2.1 3 0 ^ 2)
      rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
      refine congrArg₂ _ ?_ rfl
      change ((2 : ℕ) * (s t).2.1 3 1 ^ (2 - 1) * (-19 / 6 * (s t).2.1 3 1 ^ 3) + 3 / 5 * ((2 : ℕ) *
        (s t).2.1 3 0 ^ (2 - 1) * (41 / 10 * (s t).2.1 3 0 ^ 3))) / 2 = _
      norm_num
      ring
    · refine (root_moves (F := fun x => 2 * (s x).2.2) ((higgs_moves h).const_mul 2)
        (mul_pos two_pos higgs)).congr_deriv ?_
      refine congrArg₂ _ ?_ rfl
      change 2 * (s t).higgsMove / (2 * (2 * (s t).2.2)) = (s t).higgsMove / (2 * (s t).2.2)
      rw [mul_div_mul_left _ _ two_ne_zero]

/-- the same for a world that is written with turnings -/
private theorem lifted_paces_differ {s : Lift} (turns : s.Turns) (up : Rising (s.2.1 0)) (down : Rising (s.2.1 1))
    (ours : RoughlyOurs s.world (s.2.1 0) (s.2.1 1) s.mixing) : Function.Injective s.pace := by
  have square : ∀ {a b : ℝ}, 0 ≤ a → a < b → a ^ 2 < b ^ 2 := fun ha hab => pow_lt_pow_left₀ hab ha two_ne_zero
  have w21 := ours.topStrange
  have e1 := square (by norm_num) w21.1
  have e2 := square (norm_nonneg _) w21.2
  have e3 := square (norm_nonneg _) ours.topDown
  have e4 := square (norm_nonneg _) ours.charmBottom
  norm_num at e1 e2 e3 e4
  refine paces_differ (fun _ _ => sq_nonneg _) (fun i => ?_) up down ours.up ours.charm ours.top ours.strange
    ours.bottom ⟨e1, e2⟩ e3 e4 ours.leptons.1 ours.leptons.2.1 ours.leptons.2.2 ours.hypercharge ours.weak ours.strong
    ours.higgs rfl rfl
  have h1 := congrFun (congrFun (mixing_unitary turns).1 i) i
  rw [mul_apply, one_apply_eq] at h1
  have h2 : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [conjTranspose_apply, h2] at h1
  exact_mod_cast h1

/-- none of the masses is zero -/
private theorem sizes_positive {s : Lift} (up : Rising (s.2.1 0)) (down : Rising (s.2.1 1))
    (ours : RoughlyOurs s.world (s.2.1 0) (s.2.1 1) s.mixing) (i : Option (Fin 4 × Fin 3)) : 0 < s.sizes i := by
  have weak : 0 < s.2.1 3 1 := ours.weakPositive
  have higgs : 0 < s.2.2 := lt_trans (by norm_num) ours.higgs.1
  obtain ⟨y0, y1, y2, -⟩ := ours.leptons
  rcases i with _ | ⟨n, i⟩
  · exact one_pos
  fin_cases n
  · exact up.pos i
  · exact down.pos i
  · exact Rising.pos ⟨y0, y1, y2⟩ i
  · fin_cases i
    · exact div_pos weak (Real.sqrt_pos.2 two_pos)
    · exact Real.sqrt_pos.2 (by positivity)
    · exact Real.sqrt_pos.2 (by positivity)

/-- the ratio of any two of the thirteen numbers is changing -/
private theorem size_ratios_move {x : ℝ → AllNumbers} {u d : ℝ → Fin 3 → ℝ} {V : ℝ → Matrix (Fin 3) (Fin 3) ℂ} {t₀ : ℝ}
    (h : ∀ᶠ t in 𝓝 t₀, AllNumbersRun ![41 / 10, -19 / 6, -7] x t ∧ HasMasses (x t) (u t) (d t) (V t))
    (ours : RoughlyOurs (x t₀) (u t₀) (d t₀) (V t₀)) {i k : Option (Fin 4 × Fin 3)} (other : i ≠ k) :
    ∃ r ≠ 0, HasDerivAt (fun t => i.elim 1 (twelveMasses (u t) (d t) (x t).2) /
      k.elim 1 (twelveMasses (u t) (d t) (x t).2)) r t₀ := by
  have now := h.self_of_nhds.2
  obtain ⟨s, hs, turns, e, mix, near⟩ := lifted_history h
  have up : Rising ((s t₀).2.1 0) := by rw [e]; exact now.up
  have down : Rising ((s t₀).2.1 1) := by rw [e]; exact now.down
  have ours' : RoughlyOurs (s t₀).world ((s t₀).2.1 0) ((s t₀).2.1 1) (s t₀).mixing := by
    obtain ⟨e1, e2, e3⟩ := near.self_of_nhds
    rw [← e1, ← e2, mix]
    exact ⟨ours.up, ours.charm, ours.top, ours.strange, ours.bottom, ours.topStrange, ours.topDown, ours.charmBottom,
      by rw [← e3]; exact ours.leptons, by rw [← e3]; exact ours.hypercharge, by rw [← e3]; exact ours.weak,
      by rw [← e3]; exact ours.weakPositive, by rw [← e3]; exact ours.strong, by rw [← e3]; exact ours.higgs⟩
  have pos := sizes_positive up down ours'
  have move := sizes_move hs (ne_of_gt ours'.weakPositive) (lt_trans (by norm_num) ours'.higgs.1)
  refine ⟨_, mul_ne_zero (sub_ne_zero.2 ((lifted_paces_differ turns up down ours').ne other))
    (div_pos (pos i) (pos k)).ne', (ratio_moves (move i) (move k) (pos k).ne').congr_of_eventuallyEq ?_⟩
  filter_upwards [near] with t ht
  rw [ht.1, ht.2.1, ht.2.2]
  rfl

/-- **In a world with roughly our numbers the masses of the quarks, the electron, the muon, the tau, the W, the Z and
the Higgs particle, and the ratios of any two of these masses, are changing with the energy, to first order in the
Standard Model and at the energy at which the world has these numbers, if the neutrinos have no mass or are their own
antiparticles.** These are the masses of `twelveMasses`. One single world is enough: `x` is its history, and at `t₀` its
numbers lie in the ranges of `RoughlyOurs`. The number `r` is the rate. It may be small. For the ratio of the muon and
the electron it is very small. -/
theorem every_mass_ratio_is_changing {x : ℝ → AllNumbers} {u d : ℝ → Fin 3 → ℝ} {V : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {t₁ t₂ : ℝ} (h : ∀ t ∈ Set.Ioo t₁ t₂, AllNumbersRun ![41 / 10, -19 / 6, -7] x t ∧ HasMasses (x t) (u t) (d t) (V t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo t₁ t₂) (ours : RoughlyOurs (x t₀) (u t₀) (d t₀) (V t₀)) :
    (∀ i, ∃ r ≠ 0, HasDerivAt (fun t => twelveMasses (u t) (d t) (x t).2 i) r t₀) ∧
      ∀ i k, i ≠ k → ∃ r ≠ 0, HasDerivAt (fun t => twelveMasses (u t) (d t) (x t).2 i /
        twelveMasses (u t) (d t) (x t).2 k) r t₀ := by
  have near := Filter.mem_of_superset (Ioo_mem_nhds ht₀.1 ht₀.2) h
  refine ⟨fun i => ?_, fun i k hik => size_ratios_move near ours ((Option.some_injective _).ne hik)⟩
  obtain ⟨r, hr, h1⟩ := size_ratios_move near ours (Option.some_ne_none i)
  exact ⟨r, hr, by simpa only [Option.elim, div_one] using h1⟩

/-- through each world in an open set whose quarks have different masses there is a history that stays in the set for a
while -/
private theorem history_with_masses {W : Set AllNumbers} (hW : IsOpen W) {x : AllNumbers} (hx : x ∈ W) {u d : Fin 3 → ℝ}
    {V : Matrix (Fin 3) (Fin 3) ℂ} (masses : HasMasses x u d V) :
    ∃ s : ℝ → Lift, ((s 0).world = x ∧ (s 0).2.1 0 = u ∧ (s 0).2.1 1 = d ∧ (s 0).mixing = V) ∧
      ∀ᶠ t in 𝓝 0, (s t).world ∈ W ∧ AllNumbersRun ![41 / 10, -19 / 6, -7] (fun t => (s t).world) t ∧
        HasMasses (s t).world ((s t).2.1 0) ((s t).2.1 1) (s t).mixing := by
  obtain ⟨s₀, turns, e, mix, world⟩ := lift_of_masses masses
  have up : s₀.2.1 0 = u := by rw [e]; rfl
  have down : s₀.2.1 1 = d := by rw [e]; rfl
  obtain ⟨s, s0, ε, hε, hs⟩ := lift_history (by rw [up]; exact masses.up) (by rw [down]; exact masses.down) turns
  have cont : ContinuousAt s 0 := (hs 0 ⟨by linarith, hε⟩).1.continuousAt
  refine ⟨s, by rw [s0]; exact ⟨world, up, down, mix⟩, ?_⟩
  filter_upwards [Ioo_mem_nhds (by linarith : -ε < 0) hε, stays_rising cont 0 (by rw [s0, up]; exact masses.up),
    stays_rising cont 1 (by rw [s0, down]; exact masses.down),
    (ContinuousAt.comp world_continuous.continuousAt cont).eventually_mem
      (hW.mem_nhds (by rw [Function.comp_apply, s0, world]; exact hx))] with t h1 h2 h3 h4
  have turns := (hs t h1).2
  exact ⟨h4, lift_runs (hs t h1).1 turns h2 h3,
    ⟨h2, h3, _, _, _, _, turns 0, turns 1, turns 2, turns 3, rfl, rfl, rfl⟩⟩

/-- a rule that is right at every energy and holds in such a world does not set the ratio of two of the thirteen numbers
-/
private theorem no_rule_sets_a_size {W : Set AllNumbers} (hW : IsOpen W)
    {P : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℂ → AllNumbers → Prop} (right : StaysRight W P)
    {i k : Option (Fin 4 × Fin 3)} (other : i ≠ k) {K : ℝ}
    (sets : ∀ y ∈ W, ∀ u d V, HasMasses y u d V → P u d V y →
      i.elim 1 (twelveMasses u d y.2) / k.elim 1 (twelveMasses u d y.2) = K)
    {x : AllNumbers} (hx : x ∈ W) {u d : Fin 3 → ℝ} {V : Matrix (Fin 3) (Fin 3) ℂ} (masses : HasMasses x u d V)
    (ours : RoughlyOurs x u d V) : ¬ P u d V x := fun rule => by
  obtain ⟨s, ⟨e1, e2, e3, e4⟩, good⟩ := history_with_masses hW hx masses
  obtain ⟨t₁, t₂, h0, sub⟩ := mem_nhds_iff_exists_Ioo_subset.1 good
  have rules := right (fun t => (s t).world) (fun t => (s t).2.1 0) (fun t => (s t).2.1 1) (fun t => (s t).mixing)
    t₁ t₂ (fun t ht => sub ht) 0 h0 (by rw [e1, e2, e3, e4]; exact rule)
  obtain ⟨r, hr, move⟩ := size_ratios_move (x := fun t => (s t).world) (u := fun t => (s t).2.1 0)
    (d := fun t => (s t).2.1 1) (V := fun t => (s t).mixing) (good.mono fun _ h1 => h1.2)
    (by rw [e1, e2, e3, e4]; exact ours) other
  refine hr (move.unique ((hasDerivAt_const 0 K).congr_of_eventuallyEq ?_))
  filter_upwards [Ioo_mem_nhds h0.1 h0.2] with t ht
  exact sets _ (sub ht).1 _ _ _ (sub ht).2.2 (rules t ht)

/-- **No rule that is right at every energy and holds in a world with roughly our numbers sets the ratio of two masses
to one value, whatever the rule names, to first order in the Standard Model, if the neutrinos have no mass or are their
own antiparticles and if their masses are left aside.** Meant are the masses of `twelveMasses`, those of the quarks, the
electron, the muon, the tau, the W, the Z and the Higgs particle. The rule `P` may say anything about masses, mixings,
strengths and the Higgs field's own number. It is right at every energy for the worlds in the open set `W`
(`StaysRight`), and the ratio has the same value `K` in all worlds of `W` that obey it. Then no world of `W` in the
ranges of `RoughlyOurs` obeys it. A rule may still tie the ratios to each other or to other numbers. Not meant are rules
that name an energy, and rules for particles at rest, each at its own energy. -/
theorem no_rule_sets_a_mass_ratio {W : Set AllNumbers} (hW : IsOpen W)
    {P : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℂ → AllNumbers → Prop} (right : StaysRight W P)
    {i k : Fin 4 × Fin 3} (other : i ≠ k) {K : ℝ}
    (sets : ∀ y ∈ W, ∀ u d V, HasMasses y u d V → P u d V y → twelveMasses u d y.2 i / twelveMasses u d y.2 k = K)
    {x : AllNumbers} (hx : x ∈ W) {u d : Fin 3 → ℝ} {V : Matrix (Fin 3) (Fin 3) ℂ} (masses : HasMasses x u d V)
    (ours : RoughlyOurs x u d V) : ¬ P u d V x :=
  no_rule_sets_a_size hW right ((Option.some_injective _).ne other) sets hx masses ours

/-- **No rule that is right at every energy and holds in a world with roughly our numbers sets the mass of a quark, the
electron, the muon, the tau, the W, the Z or the Higgs particle to one value, if the mass is measured by the size of the
Higgs field in the vacuum, whatever the rule names, to first order in the Standard Model and if the neutrinos have no
mass or are their own antiparticles.** This size is about 174 GeV. The words have the same meaning as in
`no_rule_sets_a_mass_ratio`. -/
theorem no_rule_sets_a_mass {W : Set AllNumbers} (hW : IsOpen W)
    {P : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℂ → AllNumbers → Prop} (right : StaysRight W P)
    {i : Fin 4 × Fin 3} {K : ℝ}
    (sets : ∀ y ∈ W, ∀ u d V, HasMasses y u d V → P u d V y → twelveMasses u d y.2 i = K)
    {x : AllNumbers} (hx : x ∈ W) {u d : Fin 3 → ℝ} {V : Matrix (Fin 3) (Fin 3) ℂ} (masses : HasMasses x u d V)
    (ours : RoughlyOurs x u d V) : ¬ P u d V x :=
  no_rule_sets_a_size hW right (Option.some_ne_none i) (fun y hy u d V h1 h2 => by
    simpa only [Option.elim, div_one] using sets y hy u d V h1 h2) hx masses ours

/-- **If nature tells some particles apart only by their masses, the ratio of two of these masses rests at an energy
exactly if the law gives both masses the same pace there.** The pace is the change of the logarithm. At the energy `t₀`
it is a function `f` of the mass, the same one for all these particles. The function may depend on everything else: on
the energy, on the strengths, and on other particles, also unknown ones, if they treat these particles alike. In the
Standard Model with neutrinos without mass the electron, the muon and the tau have such a law to every order (textbook,
not formalised). To first order `f` is three halves of the square of the mass plus a part that all three share, so
different masses have different paces. Under light and the strong force alone the pace does not depend on the mass
(textbook, not formalised), and the ratios of particles with the same charges rest. -/
theorem ratio_rests_only_at_equal_paces {ι : Type*} {y : ℝ → ι → ℝ} {f : ℝ → ℝ} {t₀ : ℝ} (positive : ∀ i, 0 < y t₀ i)
    (law : ∀ i, HasDerivAt (fun t => y t i) (f (y t₀ i) * y t₀ i) t₀) (i k : ι) :
    HasDerivAt (fun t => y t i / y t k) 0 t₀ ↔ f (y t₀ i) = f (y t₀ k) := by
  have move := ratio_moves (law i) (law k) (positive k).ne'
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact sub_eq_zero.1 ((mul_eq_zero.1 (move.unique h)).resolve_right (div_pos (positive i) (positive k)).ne')
  · rwa [h, sub_self, zero_mul] at move

/-- **If something is added to the law, such as higher orders or the effect of unknown particles, the ratio of two
masses still moves as long as the additions to the two paces differ by less than the two paces do.** At the energy `t₀`
the mass `i` has the pace `p i` by the law, and `r i` is added to it. The additions may be different for each particle.
For second order in our world they are small enough for every two of the twelve masses of `twelveMasses` (by a program,
not formalised). The paces of the electron and the muon differ very little. So unknown particles that treat these two
differently might stop their ratio, even if their effect is small. -/
theorem small_additions_leave_ratios_moving {ι : Type*} {m : ℝ → ι → ℝ} {p r : ι → ℝ} {t₀ : ℝ}
    (positive : ∀ i, 0 < m t₀ i) (law : ∀ i, HasDerivAt (fun t => m t i) ((p i + r i) * m t₀ i) t₀) {i k : ι}
    (small : |r i - r k| < |p i - p k|) : ∃ q ≠ 0, HasDerivAt (fun t => m t i / m t k) q t₀ := by
  refine ⟨_, mul_ne_zero (fun h => small.ne ?_) (div_pos (positive i) (positive k)).ne',
    ratio_moves (law i) (law k) (positive k).ne'⟩
  rw [← abs_neg (p i - p k)]
  exact congrArg abs (by linear_combination h)

end DriftingRatios

/-! ### The infinite unit ball: heights, slopes and special directions

The idea that masses are the zeros of a function has a place in ordinary quantum theory, on a ball with infinitely many
directions. The ball is not a place in space. Each possible state of the world is a point on its surface. For each state
there is the mass that one expects to find, the average over many measurements (`expectedMass`). This is a height above
the surface. Where its slope is zero in every direction, the state has one definite mass, and the height is this mass
(`slope_vanishes_exactly_at_definite_mass`). So the masses are the heights at the zeros of the slope. This is textbook,
and it holds for every quantity that can be measured. A particle that decays has no state with exactly one mass. So for
the muon, the tau, the W, the Z, the Higgs particle and the top quark it holds only nearly.

The ball does not say which masses there are, because one and the same ball carries every list of masses
(`every_list_of_masses_fits_on_one_ball`). What says it is the height, and this has to be put in. One can ask how simple
it can be. If it treats all directions alike, there is one mass only. Each further mass needs a further special
direction (`different_masses_need_special_directions`), and so many are enough (`special_directions_suffice`). With one
special direction one state can be heavy, and all states at right angles to it have no mass. All this is about the
expected values of an operator, as quantum theory uses them, and not about every function on the ball. That is roughly
the pattern of the quarks: of each kind one is much heavier than the two others. The pattern does not say how heavy
these are.

Two functions come with a ball itself. One is the energy of the waves on its surface (`energy_of_a_wave`). On balls with
more and more directions the energies come to be as `1 : 2 : 3 : …`. Zeros cost energy: a wave with the number `l` in
this list is zero at no more than `l` pairs of opposite points of a great circle, unless it is zero all along it
(`zeros_cost_energy`). And for each `l` there is a wave that is zero on exactly `l` planes through the centre
(`energy_counts_the_zero_planes`); others with the same energy can be zero elsewhere. The second function is the volume
as a function of the number of directions. It is zero at `-2, -4, -6, …` (`ball_volume_vanishes_at_negative_even`). The
masses of the electron, the muon and the tau are as `1 : 207 : 3477`. Neither the first three energies nor the first
three zeros are in these ratios. Further up there are whole numbers near any ratios, so a match there would explain
nothing.

How the proofs go. Along a great circle the height is a sum of squares and products of a sine and a cosine, and its
slope at the start can be read off (`slope_along`). For the special directions one turns the ball by mirrors: a mirror
that leaves the special directions in place changes no expected mass, so it commutes with the operator of the mass
(`alike_commutes`), and a state with a definite mass falls into two parts with this mass, one along the special
directions and one at right angles to them (`split_definite`). Outside the special directions every state has a definite
mass (`outside_definite`), and it is the same for all of them.
-/

section InfiniteBall

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The mass that one expects to find in the state `x`, the average over many measurements. `M` is the operator of the
mass. It need not be defined for every state; `M.domain` holds the states for which it is. The state is a vector of
length one. The number is the inner product of `x` and `M x`, which is real for a symmetric `M`, and only such operators
are used below. -/
noncomputable def expectedMass (M : E →ₗ.[ℂ] E) (x : M.domain) : ℝ := (⟪(x : E), M x⟫_ℂ).re

/-- The slope of the expected mass is zero at the state `x` in every direction. A direction is given by a state `y` at
right angles to `x` for which the mass is defined, and the way leads along the great circle from `x` to `y`. At right
angles is meant as for real directions, so `y` may also be `x` times the number `i`. -/
def SlopeVanishes (M : E →ₗ.[ℂ] E) (x : M.domain) : Prop :=
  ∀ y : M.domain, ‖(y : E)‖ = 1 → (⟪(x : E), (y : E)⟫_ℂ).re = 0 →
    HasDerivAt (fun t : ℝ => expectedMass M ((Real.cos t : ℂ) • x + (Real.sin t : ℂ) • y)) 0 0

/-- the expected mass of a mixture of two states -/
private theorem expectedMass_mix {M : E →ₗ.[ℂ] E} (real : M.IsFormalAdjoint M) (x y : M.domain)
    (c s : ℝ) : expectedMass M ((c : ℂ) • x + (s : ℂ) • y) =
      c ^ 2 * expectedMass M x + 2 * c * s * (⟪(y : E), M x⟫_ℂ).re + s ^ 2 * expectedMass M y := by
  have h : (⟪(x : E), M y⟫_ℂ).re = (⟪(y : E), M x⟫_ℂ).re := by
    rw [← real x y, ← inner_conj_symm, Complex.conj_re]
  simp only [expectedMass, M.map_add, M.map_smul, Submodule.coe_add, Submodule.coe_smul, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.add_re,
    Complex.re_ofReal_mul, h]
  ring

/-- the slope at the start of the great circle from `x` to `y` -/
private theorem slope_along {M : E →ₗ.[ℂ] E} (real : M.IsFormalAdjoint M) (x y : M.domain) :
    HasDerivAt (fun t : ℝ => expectedMass M ((Real.cos t : ℂ) • x + (Real.sin t : ℂ) • y))
      (2 * (⟪(y : E), M x⟫_ℂ).re) 0 := by
  simp only [expectedMass_mix real]
  have c := Real.hasDerivAt_cos 0
  have s := Real.hasDerivAt_sin 0
  have h := (((c.pow 2).mul_const (expectedMass M x)).add
    (((c.const_mul 2).mul s).mul_const (⟪(y : E), M x⟫_ℂ).re)).add
    ((s.pow 2).mul_const (expectedMass M y))
  refine h.congr_deriv ?_
  simp

/-- **On the ball of all states the slope of the expected mass is zero in every direction exactly at the states that
have one definite mass, and the expected mass there is this mass.** A state has the definite mass `m` if `M x = m x`.
The space `E` of states may have any number of directions, also infinitely many. `M` only has to be symmetric and to be
defined for states as near as one likes to any given one. Textbook, and true for every quantity that can be measured; A.
Ashtekar and T. A. Schilling (1997) write it in this form. For a particle that decays it holds only nearly, because such
a particle has no state with exactly one mass. -/
theorem slope_vanishes_exactly_at_definite_mass {M : E →ₗ.[ℂ] E} (dense : Dense (M.domain : Set E))
    (real : M.IsFormalAdjoint M) (x : M.domain) (unit : ‖(x : E)‖ = 1) :
    SlopeVanishes M x ↔ M x = (expectedMass M x : ℂ) • (x : E) := by
  constructor
  · intro flat
    have key : ∀ z : M.domain, (⟪(z : E), M x - (expectedMass M x : ℂ) • (x : E)⟫_ℂ).re = 0 := by
      intro z
      set a : ℝ := (⟪(x : E), (z : E)⟫_ℂ).re with ha
      have hz : (⟪(z : E), (x : E)⟫_ℂ).re = a := by rw [ha, ← inner_conj_symm, Complex.conj_re]
      set w : M.domain := z - (a : ℂ) • x with hw
      have side : (⟪(x : E), (w : E)⟫_ℂ).re = 0 := by
        simp [hw, unit, ← ha]
      have level : (⟪(w : E), M x⟫_ℂ).re = 0 := by
        rcases eq_or_ne (w : E) 0 with h0 | h0
        · simp [h0]
        · have n0 : ‖(w : E)‖ ≠ 0 := norm_ne_zero_iff.2 h0
          have f := flat (((‖(w : E)‖⁻¹ : ℝ) : ℂ) • w) (by simp [norm_smul, n0]) (by simp [side])
          have g := (slope_along real x (((‖(w : E)‖⁻¹ : ℝ) : ℂ) • w)).unique f
          simpa [inner_smul_left, n0] using g
      have e : (⟪(w : E), M x⟫_ℂ).re = (⟪(z : E), M x⟫_ℂ).re - a * expectedMass M x := by
        simp [hw, expectedMass]
      simp only [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul, hz]
      linarith [e, level]
    have zero : M x - (expectedMass M x : ℂ) • (x : E) = 0 := by
      refine dense.eq_zero_of_inner_right ℂ fun v hv => ?_
      refine Complex.ext (key ⟨v, hv⟩) ?_
      have h := key (Complex.I • ⟨v, hv⟩)
      rwa [Submodule.coe_smul, inner_smul_left, Complex.conj_I, neg_mul, Complex.neg_re, Complex.I_mul_re,
        neg_neg] at h
    exact sub_eq_zero.1 zero
  · intro h y _ side
    refine (slope_along real x y).congr_deriv ?_
    rw [h, inner_smul_right, Complex.re_ofReal_mul, ← inner_conj_symm, Complex.conj_re, side]
    simp

/-- The heights at which the slope is zero: the expected masses of all states of length one at which the slope is zero
in every direction. By the result before these are the definite masses. -/
def restingMasses (M : E →ₗ.[ℂ] E) : Set ℝ :=
  {m | ∃ x : M.domain, ‖(x : E)‖ = 1 ∧ SlopeVanishes M x ∧ expectedMass M x = m}

/-- a state with a definite mass has this expected mass -/
private theorem expectedMass_of_definite {M : E →ₗ.[ℂ] E} {x : M.domain} {m : ℝ} (unit : ‖(x : E)‖ = 1)
    (h : M x = (m : ℂ) • (x : E)) : expectedMass M x = m := by
  simp [expectedMass, h, unit]

/-- the heights at which the slope is zero are the definite masses -/
private theorem mem_restingMasses {M : E →ₗ.[ℂ] E} (dense : Dense (M.domain : Set E))
    (real : M.IsFormalAdjoint M) (m : ℝ) :
    m ∈ restingMasses M ↔ ∃ x : M.domain, (x : E) ≠ 0 ∧ M x = (m : ℂ) • (x : E) := by
  constructor
  · rintro ⟨x, unit, flat, rfl⟩
    refine ⟨x, fun h => by simp [h] at unit, ?_⟩
    exact (slope_vanishes_exactly_at_definite_mass dense real x unit).1 flat
  · rintro ⟨x, h0, h⟩
    have n0 : ‖(x : E)‖ ≠ 0 := norm_ne_zero_iff.2 h0
    set y : M.domain := ((‖(x : E)‖⁻¹ : ℝ) : ℂ) • x with hy
    have unit : ‖(y : E)‖ = 1 := by simp [hy, norm_smul, n0]
    have definite : M y = (m : ℂ) • (y : E) := by
      rw [hy, M.map_smul, h, Submodule.coe_smul, smul_comm]
    have e := expectedMass_of_definite unit definite
    exact ⟨y, unit, (slope_vanishes_exactly_at_definite_mass dense real y unit).2 (by rw [e, definite]), e⟩

/-- The space with one direction, counted with complex numbers, for each of the whole numbers `0, 1, 2, …`. Its points
are the lists of complex numbers whose squares have a finite sum. The points of length one are the surface of the
infinite unit ball. -/
abbrev InfiniteSpace : Type := lp (fun _ : ℕ => ℂ) 2

/-- the operator that multiplies the number at place `k` by `m k` -/
private noncomputable def listedMasses (m : ℕ → ℝ) : InfiniteSpace →ₗ.[ℂ] InfiniteSpace where
  domain :=
    { carrier := {x | Memℓp (fun k => (m k : ℂ) * x k) 2}
      add_mem' := fun {x y} hx hy => by
        have h := hx.add hy
        simpa [Set.mem_ofPred_eq, mul_add, Pi.add_def] using h
      zero_mem' := by
        have h : Memℓp (0 : ℕ → ℂ) 2 := zero_memℓp
        simpa [Set.mem_ofPred_eq, Pi.zero_def] using h
      smul_mem' := fun c x hx => by
        have h := Memℓp.const_smul hx c
        simpa [Set.mem_ofPred_eq, Pi.smul_def, mul_left_comm] using h }
  toFun :=
    { toFun := fun x => ⟨fun k => (m k : ℂ) * (x : InfiniteSpace) k, x.2⟩
      map_add' := fun x y => by
        ext k
        exact mul_add _ _ _
      map_smul' := fun c x => by
        ext k
        simp [mul_left_comm] }

/-- what it does at one place -/
private theorem listedMasses_apply (m : ℕ → ℝ) (x : (listedMasses m).domain) (k : ℕ) :
    (listedMasses m x) k = (m k : ℂ) * (x : InfiniteSpace) k := rfl

/-- it is defined for lists with one number that is not zero -/
private theorem single_mem (m : ℕ → ℝ) (k : ℕ) (a : ℂ) :
    lp.single 2 k a ∈ (listedMasses m).domain := by
  have h : Memℓp (fun j => (m j : ℂ) * (lp.single 2 k a : InfiniteSpace) j) 2 := by
    have e : (fun j => (m j : ℂ) * (lp.single 2 k a : InfiniteSpace) j) =
        (lp.single 2 k ((m k : ℂ) * a) : InfiniteSpace) := by
      ext j
      rcases eq_or_ne j k with rfl | h
      · simp
      · simp [h]
    rw [e]
    exact lp.memℓp _
  exact h

/-- it is defined near every state -/
private theorem listedMasses_dense (m : ℕ → ℝ) :
    Dense ((listedMasses m).domain : Set InfiniteSpace) := by
  intro x
  refine mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top x) (Filter.Eventually.of_forall fun s => ?_)
  exact Submodule.sum_mem _ fun k _ => single_mem m k (x k)

/-- its expected values are real -/
private theorem listedMasses_real (m : ℕ → ℝ) : (listedMasses m).IsFormalAdjoint (listedMasses m) := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  rw [listedMasses_apply, listedMasses_apply]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- it is self-adjoint -/
private theorem listedMasses_selfAdjoint (m : ℕ → ℝ) : IsSelfAdjoint (listedMasses m) := by
  have dense := listedMasses_dense m
  refine LinearPMap.isSelfAdjoint_def.2 (LinearPMap.eq_of_le_of_domain_eq
    ((listedMasses_real m).le_adjoint dense) (le_antisymm ?_ ?_)).symm
  · exact ((listedMasses_real m).le_adjoint dense).1
  · intro y hy
    have h := LinearPMap.adjoint_isFormalAdjoint dense ⟨y, hy⟩
    have e : (fun k => (m k : ℂ) * y k) = ((listedMasses m).adjoint ⟨y, hy⟩ : InfiniteSpace) := by
      ext k
      have hk := h ⟨lp.single 2 k 1, single_mem m k 1⟩
      rw [lp.inner_single_right] at hk
      have hk' : (listedMasses m) ⟨lp.single 2 k 1, single_mem m k 1⟩ = lp.single 2 k (m k : ℂ) := by
        ext j
        rw [listedMasses_apply]
        rcases eq_or_ne j k with rfl | h
        · simp
        · simp [h]
      rw [hk', lp.inner_single_right] at hk
      have := congrArg (starRingEnd ℂ) hk
      simpa [mul_comm] using this.symm
    have mem : Memℓp (fun k => (m k : ℂ) * y k) 2 := by
      rw [e]
      exact lp.memℓp _
    exact mem

/-- its definite masses are the numbers `m k` -/
private theorem listedMasses_masses (m : ℕ → ℝ) : restingMasses (listedMasses m) = Set.range m := by
  ext a
  rw [mem_restingMasses (listedMasses_dense m) (listedMasses_real m)]
  constructor
  · rintro ⟨x, h0, h⟩
    obtain ⟨k, hk⟩ : ∃ k, (x : InfiniteSpace) k ≠ 0 := by
      by_contra! none
      exact h0 (lp.ext (funext none))
    have e : (m k : ℂ) * (x : InfiniteSpace) k = (a : ℂ) * (x : InfiniteSpace) k :=
      congrArg (fun z : InfiniteSpace => z k) h
    exact ⟨k, Complex.ofReal_injective (mul_right_cancel₀ hk e)⟩
  · rintro ⟨k, rfl⟩
    refine ⟨⟨lp.single 2 k 1, single_mem m k 1⟩, ?_, ?_⟩
    · intro h
      have := congrArg (fun z : InfiniteSpace => z k) h
      simp at this
    · ext j
      change (m j : ℂ) * (lp.single 2 k 1 : InfiniteSpace) j = (m k : ℂ) * (lp.single 2 k 1 : InfiniteSpace) j
      rcases eq_or_ne j k with rfl | h
      · rfl
      · simp [h]

/-- **Every list of masses, finite or endless, fits on one and the same infinite ball: for each list of real numbers
there is an operator for which the slope of the expected value is zero exactly at these heights.** So the ball does not
say which masses there are. The operator says it, and it has to be put in. It is self-adjoint, as quantum theory asks of
every quantity that can be measured. Textbook. -/
theorem every_list_of_masses_fits_on_one_ball {S : Set ℝ} (list : S.Countable) (some : S.Nonempty) :
    ∃ M : InfiniteSpace →ₗ.[ℂ] InfiniteSpace, IsSelfAdjoint M ∧ restingMasses M = S := by
  obtain ⟨m, rfl⟩ := list.exists_eq_range some
  exact ⟨listedMasses m, listedMasses_selfAdjoint m, listedMasses_masses m⟩

/-- The expected mass treats all directions alike except those in `W`: if the ball is turned so that every state in `W`
stays where it is, no expected mass changes. The directions in `W` are the special ones. Turning stands for every map of
the whole space onto itself that keeps lengths and respects complex numbers, so mirrors are included. -/
def AlikeOutside (W : Submodule ℂ E) (M : E →ₗ.[ℂ] E) : Prop :=
  ∀ U : E ≃ₗᵢ[ℂ] E, (∀ w ∈ W, U w = w) → ∀ x : M.domain, ∃ stays : U x ∈ M.domain,
    expectedMass M ⟨U x, stays⟩ = expectedMass M x

/-- such a turn can be made before or after the operator of the mass -/
private theorem alike_commutes {W : Submodule ℂ E} {M : E →ₗ.[ℂ] E} (dense : Dense (M.domain : Set E))
    (real : M.IsFormalAdjoint M) (alike : AlikeOutside W M) (U : E ≃ₗᵢ[ℂ] E) (fixed : ∀ w ∈ W, U w = w)
    (x : M.domain) (stays : U x ∈ M.domain) : M ⟨U x, stays⟩ = U (M x) := by
  have back : ∀ y : M.domain, U.symm y ∈ M.domain := fun y =>
    (alike U.symm (fun w hw => by rw [LinearIsometryEquiv.symm_apply_eq, fixed w hw]) y).1
  have mixed : ∀ y z : M.domain, (⟪(z : E), M y⟫_ℂ).re =
      (expectedMass M (y + z) - expectedMass M y - expectedMass M z) / 2 := by
    intro y z
    have h := expectedMass_mix real y z 1 1
    simp only [Complex.ofReal_one, one_smul] at h
    rw [h]
    ring
  have same : ∀ y z : M.domain, ∀ hy : U y ∈ M.domain, ∀ hz : U z ∈ M.domain,
      (⟪U z, M ⟨U y, hy⟩⟫_ℂ).re = (⟪(z : E), M y⟫_ℂ).re := by
    intro y z hy hz
    obtain ⟨h1, e1⟩ := alike U fixed y
    obtain ⟨h2, e2⟩ := alike U fixed z
    obtain ⟨h3, e3⟩ := alike U fixed (y + z)
    have split : (⟨U (y + z : M.domain), h3⟩ : M.domain) = ⟨U y, hy⟩ + ⟨U z, hz⟩ := by
      ext
      simp
    have a := mixed ⟨U y, hy⟩ ⟨U z, hz⟩
    rw [← split, e3, e1, e2, ← mixed] at a
    exact a
  have level : ∀ v ∈ (M.domain : Set E), (⟪v, M ⟨U x, stays⟩ - U (M x)⟫_ℂ).re = 0 := by
    intro v hv
    have h := same x ⟨U.symm v, back ⟨v, hv⟩⟩ stays (by simpa using hv)
    have e : ⟪v, U (M x)⟫_ℂ = ⟪U.symm v, M x⟫_ℂ := by
      rw [← U.inner_map_map (U.symm v) (M x), U.apply_symm_apply]
    simp only [LinearIsometryEquiv.apply_symm_apply] at h
    rw [inner_sub_right, Complex.sub_re, e, h, sub_self]
  refine sub_eq_zero.1 (dense.eq_zero_of_inner_right ℂ fun v hv => Complex.ext (level v hv) ?_)
  have h := level (Complex.I • v) (M.domain.smul_mem _ hv)
  rwa [inner_smul_left, Complex.conj_I, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] at h

/-- states with different definite masses are at right angles -/
private theorem masses_apart {M : E →ₗ.[ℂ] E} (real : M.IsFormalAdjoint M) {x y : M.domain} {m k : ℝ}
    (hx : M x = (m : ℂ) • (x : E)) (hy : M y = (k : ℂ) • (y : E)) (h : m ≠ k) : ⟪(x : E), (y : E)⟫_ℂ = 0 := by
  have e := real x y
  rw [hx, hy, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at e
  have e' : ((m : ℂ) - k) * ⟪(x : E), (y : E)⟫_ℂ = 0 := by linear_combination e
  exact (mul_eq_zero.1 e').resolve_left (sub_ne_zero.2 fun c => h (Complex.ofReal_injective c))

section special

variable {W : Submodule ℂ E} [FiniteDimensional ℂ W] {M : E →ₗ.[ℂ] E}

/-- the mirror that leaves the special directions in place keeps the mass defined -/
private theorem mirror_stays (alike : AlikeOutside W M) (x : M.domain) : W.reflection x ∈ M.domain :=
  (alike W.reflection (fun _ hw => W.reflection_mem_subspace_eq_self hw) x).1

/-- this mirror can be used before or after the operator of the mass -/
private theorem mirror_then_mass (dense : Dense (M.domain : Set E)) (real : M.IsFormalAdjoint M)
    (alike : AlikeOutside W M) (x : M.domain) :
    M ⟨W.reflection x, mirror_stays alike x⟩ = W.reflection (M x) :=
  alike_commutes dense real alike W.reflection (fun _ hw => W.reflection_mem_subspace_eq_self hw) x _

/-- at right angles to the special directions every state has a definite value -/
private theorem outside_definite (dense : Dense (M.domain : Set E)) (real : M.IsFormalAdjoint M)
    (alike : AlikeOutside W M) (x : M.domain) (outside : (x : E) ∈ Wᗮ) : ∃ c : ℂ, M x = c • (x : E) := by
  have hx : (x : E) ∈ W ⊔ ℂ ∙ (x : E) := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have fixed : ∀ w ∈ W, (W ⊔ ℂ ∙ (x : E)).reflection w = w := fun w hw =>
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_sup_left hw)
  have hU : (W ⊔ ℂ ∙ (x : E)).reflection (x : E) = x := Submodule.reflection_mem_subspace_eq_self hx
  have stays : (W ⊔ ℂ ∙ (x : E)).reflection (x : E) ∈ M.domain := by rw [hU]; exact x.2
  have h := alike_commutes dense real alike _ fixed x stays
  have same : (⟨(W ⊔ ℂ ∙ (x : E)).reflection (x : E), stays⟩ : M.domain) = x := Subtype.ext hU
  rw [same] at h
  have inside : M x ∈ W ⊔ ℂ ∙ (x : E) := (Submodule.reflection_eq_self_iff _).1 h.symm
  have g := mirror_then_mass dense real alike x
  have neg : (⟨W.reflection x, mirror_stays alike x⟩ : M.domain) = -x :=
    Subtype.ext (show W.reflection (x : E) = -(x : E) from
      Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg outside)
  rw [neg, M.map_neg] at g
  have across : M x ∈ Wᗮ := by
    have h2 := g.symm
    rw [Submodule.reflection_apply, sub_eq_neg_self, two_smul, ← two_smul ℂ] at h2
    have zero := (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have := W.sub_starProjection_mem_orthogonal (M x)
    rwa [zero, sub_zero] at this
  obtain ⟨w, hw, v, hv, sum⟩ := Submodule.mem_sup.1 inside
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  have hw' : w ∈ Wᗮ := by
    have : w = M x - c • (x : E) := by rw [← sum]; abel
    rw [this]
    exact Wᗮ.sub_mem across (Wᗮ.smul_mem c outside)
  have : w = 0 := by
    have := Submodule.inner_right_of_mem_orthogonal hw hw'
    exact inner_self_eq_zero.1 this
  exact ⟨c, by rw [← sum, this, zero_add]⟩

/-- a state with a definite mass falls into a part along the special directions and a part at right angles to them, both
with this mass -/
private theorem split_definite (dense : Dense (M.domain : Set E)) (real : M.IsFormalAdjoint M)
    (alike : AlikeOutside W M) (x : M.domain) {m : ℝ} (hx : M x = (m : ℂ) • (x : E)) :
    ∃ w z : M.domain, (w : E) ∈ W ∧ (z : E) ∈ Wᗮ ∧ (x : E) = w + z ∧
      M w = (m : ℂ) • (w : E) ∧ M z = (m : ℂ) • (z : E) := by
  have g := mirror_then_mass dense real alike x
  rw [hx, map_smul] at g
  set r : M.domain := ⟨W.reflection x, mirror_stays alike x⟩ with hr
  have er : (r : E) = W.starProjection x + W.starProjection x - x := by
    rw [hr, ← two_smul ℕ]
    exact W.reflection_apply x
  have ew : ((2⁻¹ : ℂ) • (x + r) : M.domain) = W.starProjection (x : E) := by
    rw [Submodule.coe_smul, Submodule.coe_add, er, add_sub_cancel, ← two_smul ℂ, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have ez : ((2⁻¹ : ℂ) • (x - r) : M.domain) = (x : E) - W.starProjection (x : E) := by
    have h : (x : E) - r = (2 : ℂ) • ((x : E) - W.starProjection (x : E)) := by
      rw [er, two_smul]
      abel
    rw [Submodule.coe_smul, Submodule.coe_sub, h, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  refine ⟨(2⁻¹ : ℂ) • (x + r), (2⁻¹ : ℂ) • (x - r), ?_, ?_, ?_, ?_, ?_⟩
  · rw [ew]
    exact Submodule.starProjection_apply_mem _ _
  · rw [ez]
    exact Submodule.sub_starProjection_mem_orthogonal _
  · rw [ew, ez, add_sub_cancel]
  · rw [M.map_smul, M.map_add, hx, g, Submodule.coe_smul, Submodule.coe_add, ← smul_add, smul_comm]
  · rw [M.map_smul, M.map_sub, hx, g, Submodule.coe_smul, Submodule.coe_sub, ← smul_sub, smul_comm]

/-- **If the expected mass treats all directions of the ball alike except `k` special ones, there are at most `k + 1`
different masses.** `W` is the space that the special directions span, and `k` is their number, counted with complex
numbers. Without a special direction there is one mass only. So each further mass needs a further special direction. The
next result shows that so many are enough. This is about the expected values of an operator and not about every function
on the ball. -/
theorem different_masses_need_special_directions (dense : Dense (M.domain : Set E))
    (real : M.IsFormalAdjoint M) (alike : AlikeOutside W M) :
    (restingMasses M).encard ≤ Module.finrank ℂ W + 1 := by
  set A : Set ℝ := {m | ∃ w : M.domain, (w : E) ∈ W ∧ (w : E) ≠ 0 ∧ M w = (m : ℂ) • (w : E)} with hA
  set B : Set ℝ := {m | ∃ z : M.domain, (z : E) ∈ Wᗮ ∧ (z : E) ≠ 0 ∧ M z = (m : ℂ) • (z : E)} with hB
  have cover : restingMasses M ⊆ A ∪ B := by
    intro m hm
    obtain ⟨x, h0, hx⟩ := (mem_restingMasses dense real m).1 hm
    obtain ⟨w, z, hw, hz, sum, ew, ez⟩ := split_definite dense real alike x hx
    rcases eq_or_ne (w : E) 0 with h | h
    · exact Or.inr ⟨z, hz, fun c => h0 (by rw [sum, h, c, add_zero]), ez⟩
    · exact Or.inl ⟨w, hw, h, ew⟩
  have one : B.encard ≤ 1 := by
    refine Set.encard_le_one_iff.2 ?_
    rintro m k ⟨y, hy, y0, ey⟩ ⟨z, hz, z0, ez⟩
    by_contra differ
    have perp := masses_apart real ey ez differ
    obtain ⟨c, hc⟩ := outside_definite dense real alike (y + z) (Wᗮ.add_mem hy hz)
    rw [M.map_add, ey, ez, Submodule.coe_add] at hc
    have h1 := congrArg (fun v => ⟪(y : E), v⟫_ℂ) hc
    have h2 := congrArg (fun v => ⟪(z : E), v⟫_ℂ) hc
    have perp' : ⟪(z : E), (y : E)⟫_ℂ = 0 := by rw [← inner_conj_symm, perp, map_zero]
    simp only [inner_add_right, inner_smul_right, perp, perp', mul_zero, add_zero, zero_add] at h1 h2
    have a := mul_right_cancel₀ (inner_self_ne_zero.2 y0) h1
    have b := mul_right_cancel₀ (inner_self_ne_zero.2 z0) h2
    exact differ (Complex.ofReal_injective (a.trans b.symm))
  have few : A.encard ≤ Module.finrank ℂ W := by
    choose f inside nonzero definite using fun m : A => m.2
    have free : LinearIndependent ℂ fun m : A => (⟨(f m : E), inside m⟩ : W) :=
      linearIndependent_of_ne_zero_of_inner_eq_zero (fun m h => nonzero m (congrArg Subtype.val h))
        fun m k h => masses_apart real (definite m) (definite k) fun c => h (Subtype.ext c)
    have : Finite A := free.finite
    have := Fintype.ofFinite A
    rw [Set.encard, ENat.card_eq_coe_fintype_card]
    exact_mod_cast free.fintype_card_le_finrank
  calc (restingMasses M).encard ≤ (A ∪ B).encard := Set.encard_le_encard cover
    _ ≤ A.encard + B.encard := Set.encard_union_le _ _
    _ ≤ Module.finrank ℂ W + 1 := add_le_add few one

end special

/-- the list that begins with the numbers `m` and then always has the number `b` -/
private noncomputable def shortList {k : ℕ} (m : Fin k → ℝ) (b : ℝ) (j : ℕ) : ℝ :=
  if h : j < k then m ⟨j, h⟩ else b

/-- the numbers in this list -/
private theorem shortList_range {k : ℕ} (m : Fin k → ℝ) (b : ℝ) :
    Set.range (shortList m b) = insert b (Set.range m) := by
  ext a
  constructor
  · rintro ⟨j, rfl⟩
    by_cases h : j < k
    · exact Or.inr ⟨⟨j, h⟩, by simp [shortList, h]⟩
    · exact Or.inl (by simp [shortList, h])
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨k, by simp [shortList]⟩
    · exact ⟨i, by simp [shortList]⟩

/-- its operator is `b` times the state and a correction at the first places -/
private theorem shortList_apply {k : ℕ} (m : Fin k → ℝ) (b : ℝ) (y : InfiniteSpace) :
    (fun j => (shortList m b j : ℂ) * y j) =
      ((b : ℂ) • y + ∑ i : Fin k, lp.single 2 (i : ℕ) (((m i : ℂ) - b) * y i) : InfiniteSpace) := by
  ext j
  have e : ((b : ℂ) • y + ∑ i : Fin k, lp.single 2 (i : ℕ) (((m i : ℂ) - b) * y i) : InfiniteSpace) j =
      (b : ℂ) * y j + ∑ i : Fin k, (lp.single 2 (i : ℕ) (((m i : ℂ) - b) * y i) : InfiniteSpace) j := by
    rw [lp.coeFn_add, lp.coeFn_sum, Pi.add_apply, Finset.sum_apply]
    rfl
  rw [e]
  by_cases h : j < k
  · rw [Finset.sum_eq_single (⟨j, h⟩ : Fin k)]
    · simp only [shortList, h, dite_true, lp.single_apply_self]
      ring
    · intro i _ hi
      exact lp.single_apply_ne _ _ _ fun c => hi (Fin.ext c.symm)
    · intro c
      exact absurd (Finset.mem_univ _) c
  · rw [Finset.sum_eq_zero, add_zero]
    · simp [shortList, h]
    · intro i _
      exact lp.single_apply_ne _ _ _ fun c => h (c ▸ i.2)

/-- **`k` special directions are enough for any `k` masses and one more, which belongs to all other directions.** For
`k = 1` and `b = 0` one state is heavy, and all states at right angles to it have no mass. H. Harari, H. Haut and J.
Weyers took this as the starting point for the quarks in 1978 (as quoted by Fritzsch, Xing and Zhang 2017), because of
each kind one quark is much heavier than the two others. How heavy these are it does not say. -/
theorem special_directions_suffice {k : ℕ} (m : Fin k → ℝ) (b : ℝ) :
    ∃ (W : Submodule ℂ InfiniteSpace) (M : InfiniteSpace →ₗ.[ℂ] InfiniteSpace),
      Module.finrank ℂ W = k ∧ IsSelfAdjoint M ∧ AlikeOutside W M ∧
        restingMasses M = insert b (Set.range m) := by
  set e : Fin k → InfiniteSpace := fun i => lp.single 2 (i : ℕ) 1 with he
  have free : LinearIndependent ℂ e := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i h => ?_) fun i j h => ?_
    · have := congrArg (fun z : InfiniteSpace => z i) h
      simp [he] at this
    · change ⟪(lp.single 2 (i : ℕ) 1 : InfiniteSpace), lp.single 2 (j : ℕ) 1⟫_ℂ = 0
      rw [lp.inner_single_left, lp.single_apply_ne _ _ _ fun c => h (Fin.ext c), inner_zero_right]
  refine ⟨Submodule.span ℂ (Set.range e), listedMasses (shortList m b), ?_, listedMasses_selfAdjoint _,
    ?_, by rw [listedMasses_masses, shortList_range]⟩
  · rw [finrank_span_eq_card free, Fintype.card_fin]
  · intro U fixed x
    have all : ∀ y : InfiniteSpace, y ∈ (listedMasses (shortList m b)).domain := by
      intro y
      have h : Memℓp (fun j => (shortList m b j : ℂ) * y j) 2 := by
        rw [shortList_apply]
        exact lp.memℓp _
      exact h
    have value : ∀ y : (listedMasses (shortList m b)).domain, expectedMass (listedMasses (shortList m b)) y =
        b * ‖(y : InfiniteSpace)‖ ^ 2 + ∑ i : Fin k, (m i - b) * ‖(y : InfiniteSpace) i‖ ^ 2 := by
      intro y
      have h : listedMasses (shortList m b) y = (b : ℂ) • (y : InfiniteSpace) +
          ∑ i : Fin k, lp.single 2 (i : ℕ) (((m i : ℂ) - b) * (y : InfiniteSpace) i) :=
        lp.ext (shortList_apply m b y)
      rw [expectedMass, h, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_sum,
        Complex.add_re, Complex.re_sum]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
      · rw [Complex.re_ofReal_mul]
        norm_cast
      · rw [lp.inner_single_right, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast
    have place : ∀ i : Fin k, U (x : InfiniteSpace) i = (x : InfiniteSpace) i := by
      intro i
      have read : ∀ y : InfiniteSpace, ⟪e i, y⟫_ℂ = y i := by
        intro y
        rw [he, lp.inner_single_left]
        simp
      rw [← read, ← read, ← fixed (e i) (Submodule.subset_span ⟨i, rfl⟩), U.inner_map_map,
        fixed (e i) (Submodule.subset_span ⟨i, rfl⟩)]
    refine ⟨all _, ?_⟩
    rw [value, value]
    simp only [U.norm_map, place]

open MvPolynomial in
/-- How fast a function on the space changes if the space turns in the plane of the directions `i` and `j`. The function
is a polynomial. -/
noncomputable def swirl {n : ℕ} (i j : Fin n) (P : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  X i * pderiv j P - X j * pderiv i P

open MvPolynomial in
/-- The energy of a wave on the surface of the ball: one turns in the plane of two directions, takes the change of the
change, adds this up over all pairs of directions, and multiplies by minus one half. On the surface this is minus the
Laplace operator (textbook, not formalised). The wave has a definite energy if all this only multiplies it by a number.
-/
noncomputable def surfaceEnergy {n : ℕ} (P : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  -C (1 / 2) * ∑ i, ∑ j, swirl i j (swirl i j P)

open MvPolynomial in
/-- the order of two derivatives does not matter -/
private theorem slopes_swap {n : ℕ} (i j : Fin n) (P : MvPolynomial (Fin n) ℂ) :
    pderiv j (pderiv i P) = pderiv i (pderiv j P) := by
  have h : ⁅pderiv (R := ℂ) j, pderiv (R := ℂ) i⁆ P = 0 :=
    derivation_eq_zero_of_forall_mem_vars fun k _ => by
      rw [Derivation.commutator_apply, pderiv_X, pderiv_X, Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
  rwa [Derivation.commutator_apply, sub_eq_zero] at h

open MvPolynomial in
/-- the change of the change, written out -/
private theorem swirl_twice {n : ℕ} (i j : Fin n) (P : MvPolynomial (Fin n) ℂ) :
    swirl i j (swirl i j P) = X i ^ 2 * pderiv j (pderiv j P) + X j ^ 2 * pderiv i (pderiv i P)
      - X i * pderiv i P - X j * pderiv j P - 2 * (X j * (X i * pderiv i (pderiv j P)))
      + if i = j then 2 * (X i * pderiv i P) else 0 := by
  simp only [swirl, map_sub, Derivation.leibniz, smul_eq_mul, pderiv_X, slopes_swap i j P]
  rcases eq_or_ne i j with rfl | h
  · simp
    ring
  · simp [h, h.symm]
    ring

open MvPolynomial in
/-- **A wave on the surface of the ball with `n` directions has the energy `l (l + n - 2)` if it is given by a
polynomial without sources whose terms all have the degree `l`.** Without sources means that its second derivatives in
the `n` directions add up to zero. Textbook. -/
theorem energy_of_a_wave {n l : ℕ} {P : MvPolynomial (Fin n) ℂ} (degree : P.IsHomogeneous l)
    (round : ∑ i, pderiv i (pderiv i P) = 0) :
    surfaceEnergy P = C ((l : ℂ) * (l + n - 2)) * P := by
  have e1 : ∑ i, X i * pderiv i P = (l : MvPolynomial (Fin n) ℂ) * P := by
    rw [degree.sum_X_mul_pderiv, nsmul_eq_mul]
  have e2 : ∑ i, ∑ j, X j * (X i * pderiv i (pderiv j P)) =
      ((l : MvPolynomial (Fin n) ℂ) * (l - 1)) * P := by
    rw [Finset.sum_comm]
    have h : ∀ j, ∑ i, X j * (X i * pderiv i (pderiv j P)) =
        ((l - 1 : ℕ) : MvPolynomial (Fin n) ℂ) * (X j * pderiv j P) := by
      intro j
      rw [← Finset.mul_sum, degree.pderiv.sum_X_mul_pderiv, nsmul_eq_mul]
      ring
    simp only [h]
    rw [← Finset.mul_sum, e1]
    rcases l with _ | l
    · simp
    · push_cast
      ring
  have e3 : ∑ i : Fin n, ∑ j : Fin n, X i ^ 2 * pderiv j (pderiv j P) = 0 := by
    simp only [← Finset.mul_sum, round, mul_zero, Finset.sum_const_zero]
  have e4 : ∑ i : Fin n, ∑ j : Fin n, X j ^ 2 * pderiv i (pderiv i P) = 0 := by
    rw [Finset.sum_comm]
    exact e3
  have e5 : ∑ i : Fin n, ∑ _j : Fin n, X i * pderiv i P = (n * l : MvPolynomial (Fin n) ℂ) * P := by
    rw [Finset.sum_comm]
    simp only [e1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have e6 : ∑ _i : Fin n, ∑ j : Fin n, X j * pderiv j P = (n * l : MvPolynomial (Fin n) ℂ) * P := by
    simp only [e1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have e7 : ∑ i : Fin n, ∑ j : Fin n, (if i = j then 2 * (X i * pderiv i P) else 0) =
      2 * ((l : MvPolynomial (Fin n) ℂ) * P) := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, e1]
  have total : ∑ i, ∑ j, swirl i j (swirl i j P) =
      -(2 * ((l : MvPolynomial (Fin n) ℂ) * (l + n - 2))) * P := by
    have e8 : ∑ i, ∑ j, 2 * (X j * (X i * pderiv i (pderiv j P))) =
        2 * (((l : MvPolynomial (Fin n) ℂ) * (l - 1)) * P) := by
      rw [← e2]
      simp only [Finset.mul_sum]
    simp only [swirl_twice, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [e3, e4, e5, e6, e7, e8]
    ring
  have half : (C (1 / 2) : MvPolynomial (Fin n) ℂ) * 2 = 1 := by
    have two : (2 : MvPolynomial (Fin n) ℂ) = C 2 := (map_ofNat C 2).symm
    rw [two, ← C_mul]
    norm_num
  have cast : (C ((l : ℂ) * (l + n - 2)) : MvPolynomial (Fin n) ℂ) = l * (l + n - 2) := by
    simp only [C_mul, C_sub, C_add, map_natCast, map_ofNat]
  rw [surfaceEnergy, total, cast]
  linear_combination ((l : MvPolynomial (Fin n) ℂ) * (l + n - 2)) * P * half

/-- at a point `c` times as far from the centre the wave is `c ^ l` times as high -/
private theorem wave_scales {n l : ℕ} {P : MvPolynomial (Fin n) ℂ} (degree : P.IsHomogeneous l) (c : ℂ)
    (z : Fin n → ℂ) : MvPolynomial.eval (fun i => c * z i) P = c ^ l * MvPolynomial.eval z P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : ∑ i ∈ d.support, d i = l := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using degree (MvPolynomial.mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h]
  ring

/-- along a straight line the wave is a polynomial of degree at most `l` -/
private theorem wave_on_line {n l : ℕ} {P : MvPolynomial (Fin n) ℂ} (degree : P.IsHomogeneous l) (a b : Fin n → ℂ) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ l ∧ ∀ x : ℂ, Q.eval x = MvPolynomial.eval (fun i => a i + x * b i) P := by
  refine ⟨MvPolynomial.aeval (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) P, ?_, fun x => ?_⟩
  · have h := MvPolynomial.aeval_natDegree_le P degree.totalDegree_le
      (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) (n := 1) fun i => by
        compute_degree
    simpa using h
  · rw [← Polynomial.coe_evalRingHom, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
    have e : (Polynomial.evalRingHom x).comp (algebraMap ℂ (Polynomial ℂ)) = RingHom.id ℂ := by
      ext c
      simp
    rw [e, MvPolynomial.eval₂_id]
    refine congrArg (fun z => MvPolynomial.eval z P) (funext fun i => ?_)
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_C]

/-- **Zeros cost energy: along a great circle on which it is not zero everywhere, a wave given by a polynomial whose
terms all have the degree `l` is zero at no more than `l` pairs of opposite points.** The great circle runs through `u`
and `v`, and for `0 ≤ t < π` each pair of opposite points is met once. So a wave with one definite energy and with `l`
such pairs on one great circle has at least the energy `l (l + n - 2)`. Textbook. -/
theorem zeros_cost_energy {n l : ℕ} {P : MvPolynomial (Fin n) ℂ} (degree : P.IsHomogeneous l) (u v : Fin n → ℝ)
    (somewhere : ∃ t : ℝ, MvPolynomial.eval (fun i => ((Real.cos t * u i + Real.sin t * v i : ℝ) : ℂ)) P ≠ 0) :
    {t : ℝ | t ∈ Set.Ico 0 Real.pi ∧
      MvPolynomial.eval (fun i => ((Real.cos t * u i + Real.sin t * v i : ℝ) : ℂ)) P = 0}.encard ≤ l := by
  obtain ⟨t₀, h0⟩ := somewhere
  set b : Fin n → ℂ := fun i => ((Real.cos t₀ * u i + Real.sin t₀ * v i : ℝ) : ℂ) with hb
  set a : Fin n → ℂ := fun i => ((-Real.sin t₀ * u i + Real.cos t₀ * v i : ℝ) : ℂ) with ha
  have turned : ∀ t : ℝ, (fun i => ((Real.cos t * u i + Real.sin t * v i : ℝ) : ℂ)) =
      fun i => ((Real.cos (t - t₀) : ℝ) : ℂ) * b i + ((Real.sin (t - t₀) : ℝ) : ℂ) * a i := by
    intro t
    ext i
    have e1 : Real.cos t = Real.cos (t - t₀) * Real.cos t₀ - Real.sin (t - t₀) * Real.sin t₀ := by
      rw [← Real.cos_add, sub_add_cancel]
    have e2 : Real.sin t = Real.sin (t - t₀) * Real.cos t₀ + Real.cos (t - t₀) * Real.sin t₀ := by
      rw [← Real.sin_add, sub_add_cancel]
    simp only [hb, ha]
    rw [e1, e2]
    push_cast
    ring
  obtain ⟨Q, small, value⟩ := wave_on_line degree a b
  obtain ⟨R, _, value'⟩ := wave_on_line degree b a
  have nonzero : Q ≠ 0 := by
    rintro rfl
    have R0 : R ≠ 0 := by
      rintro rfl
      have h := value' 0
      simp only [Polynomial.eval_zero, zero_mul, add_zero] at h
      exact h0 h.symm
    refine R0 (Polynomial.eq_zero_of_infinite_isRoot R (Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => ((k : ℂ) + 1)⁻¹) ?_ ?_))
    · intro j k h
      have := inv_injective h
      simpa using this
    · intro k
      have k0 : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
      change R.eval _ = 0
      rw [value']
      have h := value ((k : ℂ) + 1)
      rw [Polynomial.eval_zero] at h
      have e : (fun i => b i + ((k : ℂ) + 1)⁻¹ * a i) = fun i => ((k : ℂ) + 1)⁻¹ * (a i + ((k : ℂ) + 1) * b i) := by
        ext i
        field_simp
        ring
      rw [e, wave_scales degree, ← h, mul_zero]
  set Z := {t : ℝ | t ∈ Set.Ico 0 Real.pi ∧
      MvPolynomial.eval (fun i => ((Real.cos t * u i + Real.sin t * v i : ℝ) : ℂ)) P = 0} with hZ
  have away : ∀ t ∈ Z, Real.sin (t - t₀) ≠ 0 := by
    intro t ht c
    have h := ht.2
    rw [turned t, c] at h
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
    rw [wave_scales degree] at h
    have d : Real.cos (t - t₀) ≠ 0 := by
      intro d
      have := Real.sin_sq_add_cos_sq (t - t₀)
      rw [c, d] at this
      norm_num at this
    exact (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2 d)) h0) h
  have root : Set.MapsTo (fun t : ℝ => ((Real.cos (t - t₀) / Real.sin (t - t₀) : ℝ) : ℂ)) Z
      (Q.roots.toFinset : Set ℂ) := by
    intro t ht
    have s0 := Complex.ofReal_ne_zero.2 (away t ht)
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots nonzero, Polynomial.IsRoot, value]
    have h := ht.2
    rw [turned t] at h
    have e : (fun i => ((Real.cos (t - t₀) : ℝ) : ℂ) * b i + ((Real.sin (t - t₀) : ℝ) : ℂ) * a i) = fun i =>
        ((Real.sin (t - t₀) : ℝ) : ℂ) * (a i + ((Real.cos (t - t₀) / Real.sin (t - t₀) : ℝ) : ℂ) * b i) := by
      ext i
      rw [Complex.ofReal_div]
      field_simp
      ring
    rw [e, wave_scales degree] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ s0)
  have apart : Set.InjOn (fun t : ℝ => ((Real.cos (t - t₀) / Real.sin (t - t₀) : ℝ) : ℂ)) Z := by
    intro t ht s hs h
    have h1 : Real.cos (t - t₀) / Real.sin (t - t₀) = Real.cos (s - t₀) / Real.sin (s - t₀) :=
      Complex.ofReal_injective h
    rw [div_eq_div_iff (away t ht) (away s hs)] at h1
    have h2 : Real.sin (s - t) = 0 := by
      have e : s - t = (s - t₀) - (t - t₀) := by ring
      rw [e, Real.sin_sub]
      linarith
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h2
    have b1 : (m : ℝ) * Real.pi < 1 * Real.pi := by linarith [hs.1.2, ht.1.1]
    have b2 : (-1 : ℝ) * Real.pi < m * Real.pi := by linarith [ht.1.2, hs.1.1]
    have c1 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right b1 Real.pi_pos.le
    have c2 : (-1 : ℝ) < m := lt_of_mul_lt_mul_right b2 Real.pi_pos.le
    have m0 : m = 0 := by
      have d1 : m < 1 := by exact_mod_cast c1
      have d2 : -1 < m := by exact_mod_cast c2
      omega
    rw [m0, Int.cast_zero, zero_mul] at hm
    linarith
  calc Z.encard ≤ (Q.roots.toFinset : Set ℂ).encard := Set.encard_le_encard_of_injOn root apart
    _ = Q.roots.toFinset.card := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ l := by exact_mod_cast (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans small)

open MvPolynomial in
/-- the powers of `a₀ x₀ + a₁ x₁ + …` have no sources if the squares of the numbers `a` add up to zero -/
private theorem plane_wave {n : ℕ} {a : Fin n → ℂ} (level : ∑ i, a i ^ 2 = 0) (l : ℕ) :
    ((∑ i, C (a i) * X i : MvPolynomial (Fin n) ℂ) ^ l).IsHomogeneous l ∧
      ∑ i, pderiv i (pderiv i ((∑ i, C (a i) * X i : MvPolynomial (Fin n) ℂ) ^ l)) = 0 := by
  set q : MvPolynomial (Fin n) ℂ := ∑ i, C (a i) * X i with hq
  have slope : ∀ i, pderiv i q = C (a i) := by
    intro i
    rw [hq, map_sum, Finset.sum_eq_single i]
    · simp
    · intro j _ h
      simp [pderiv_X, h]
    · intro h
      exact absurd (Finset.mem_univ i) h
  constructor
  · have h : q.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ => by
      simpa using (isHomogeneous_C (Fin n) (a i)).mul (isHomogeneous_X ℂ i)
    simpa using h.pow l
  · have twice : ∀ i, pderiv i (pderiv i (q ^ l)) =
        C (a i ^ 2) * ((l : MvPolynomial (Fin n) ℂ) * ((l - 1 : ℕ) : MvPolynomial (Fin n) ℂ) * q ^ (l - 1 - 1)) := by
      intro i
      simp only [pderiv_pow, slope, Derivation.leibniz, pderiv_C, Derivation.map_natCast, smul_eq_mul, C_pow]
      ring
    simp only [twice]
    rw [← Finset.sum_mul, ← map_sum, level, C_0, zero_mul]

/-- the angle at which the zero plane with the number `k` lies -/
private noncomputable def zeroAngle (l k : ℕ) : ℝ := (2 * k + 1) * Real.pi / (2 * l)

/-- the real part of `z ^ l` is zero exactly on `l` lines -/
private theorem wave_zero_iff {l : ℕ} (pos : 0 < l) (z : ℂ) :
    (z ^ l).re = 0 ↔ ∃ k : Fin l, z.im * Real.cos (zeroAngle l k) - z.re * Real.sin (zeroAngle l k) = 0 := by
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 pos.ne'
  have polar : (z ^ l).re = ‖z‖ ^ l * Real.cos (l * z.arg) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_pow, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have across : ∀ φ : ℝ, z.im * Real.cos φ - z.re * Real.sin φ = ‖z‖ * Real.sin (z.arg - φ) := by
    intro φ
    rw [Real.sin_sub, mul_sub, ← mul_assoc, ← mul_assoc, Complex.norm_mul_sin_arg, Complex.norm_mul_cos_arg]
  rcases eq_or_ne z 0 with rfl | h0
  · simp only [ne_eq, pos.ne', not_false_eq_true, zero_pow, Complex.zero_re, Complex.zero_im, zero_mul, sub_self,
      true_iff]
    exact ⟨⟨0, pos⟩, trivial⟩
  have n0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h0
  simp only [polar, across, mul_eq_zero, pow_eq_zero_iff pos.ne', n0, false_or]
  rw [Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    have nonneg := Int.emod_nonneg m (Int.natCast_ne_zero.2 pos.ne')
    have small := Int.emod_lt_of_pos m (Int.natCast_pos.2 pos)
    have whole := Int.emod_add_mul_ediv m l
    refine ⟨⟨(m % l).toNat, by omega⟩, Real.sin_eq_zero_iff.2 ⟨m / l, ?_⟩⟩
    have e : (((m % l).toNat : ℕ) : ℝ) = m - l * ((m / l : ℤ) : ℝ) := by
      have h1 : (((m % l).toNat : ℕ) : ℤ) = m - l * (m / l) := by
        rw [Int.toNat_of_nonneg nonneg]
        linarith
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h1
    have arg : z.arg = (2 * m + 1) * Real.pi / (2 * l) := by
      field_simp
      linear_combination 2 * hm
    rw [arg]
    simp only [zeroAngle, e]
    field_simp
    ring
  · rintro ⟨k, hk⟩
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hk
    refine ⟨k + l * m, ?_⟩
    have arg : z.arg = m * Real.pi + zeroAngle l k := by linarith
    rw [arg, zeroAngle]
    push_cast
    field_simp
    ring

/-- these lines are different -/
private theorem zeroAngle_injective {l : ℕ} (pos : 0 < l) (j k : Fin l)
    (h : Real.sin (zeroAngle l j - zeroAngle l k) = 0) : j = k := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 pos
  have e : zeroAngle l j - zeroAngle l k = ((j : ℝ) - k) / l * Real.pi := by
    rw [zeroAngle, zeroAngle]
    field_simp
    ring
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h
  rw [e] at hm
  have h1 : (m : ℝ) * l = (j : ℝ) - k := by
    have := mul_right_cancel₀ Real.pi_ne_zero hm
    rw [this]
    field_simp
  have h2 : m * (l : ℤ) = (j : ℤ) - k := by exact_mod_cast h1
  have hj := j.2
  have hk := k.2
  have m0 : m = 0 := by
    by_contra c
    rcases lt_or_gt_of_ne c with c | c
    · nlinarith
    · nlinarith
  rw [m0, zero_mul] at h2
  exact Fin.ext (by omega)

/-- the list `1, c, 0, 0, …` -/
private noncomputable def pairOf (n : ℕ) (c : ℂ) (i : Fin (n + 2)) : ℂ := if i = 0 then 1 else if i = 1 then c else 0

/-- a sum over this list has two terms -/
private theorem pairOf_sum {n : ℕ} (c : ℂ) (f : Fin (n + 2) → ℂ → ℂ) (h : ∀ i, f i 0 = 0) :
    ∑ i, f i (pairOf n c i) = f 0 1 + f 1 c := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero]
  · simp [pairOf]
  · intro i _
    have h0 : i.succ.succ ≠ 0 := Fin.succ_ne_zero _
    have h1 : i.succ.succ ≠ 1 := fun c => Fin.succ_ne_zero i (Fin.succ_injective _ c)
    simp [pairOf, h0, h1, h]

/-- the condition for a point to lie on the zero plane with the number `k` -/
private noncomputable def zeroPlane (n l : ℕ) (k : Fin l) : (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ :=
  Real.cos (zeroAngle l k) • LinearMap.proj 1 - Real.sin (zeroAngle l k) • LinearMap.proj 0

/-- this condition, written out -/
private theorem zeroPlane_apply {n l : ℕ} (k : Fin l) (x : Fin (n + 2) → ℝ) :
    zeroPlane n l k x = x 1 * Real.cos (zeroAngle l k) - x 0 * Real.sin (zeroAngle l k) := by
  simp [zeroPlane, mul_comm]

/-- the point at the angle `φ` in the plane of the first two directions -/
private noncomputable def atAngle (n : ℕ) (φ : ℝ) (i : Fin (n + 2)) : ℝ :=
  if i = 0 then Real.cos φ else if i = 1 then Real.sin φ else 0

/-- the condition at this point -/
private theorem zeroPlane_atAngle {n l : ℕ} (k : Fin l) (φ : ℝ) :
    zeroPlane n l k (atAngle n φ) = Real.sin (φ - zeroAngle l k) := by
  rw [zeroPlane_apply, Real.sin_sub]
  simp [atAngle]

open MvPolynomial in
/-- **On balls with more and more directions the energy of certain waves comes to count their zero planes: for each `l`
there is, in every number of directions from two on, a wave without sources that is zero exactly on `l` different planes
through the centre, and its energy, divided by that of the wave for `l = 1`, tends to `l`.** A plane is here a space
with one direction fewer than the whole. The ball has `n + 2` directions, and the wave is the real part of
`(x₀ + i x₁) ^ l`. That all energies of waves on the surface come to be as `1 : 2 : 3 : …` is known (A. Takatsu 2021,
not formalised). -/
theorem energy_counts_the_zero_planes {l : ℕ} (pos : 0 < l) :
    (∀ n : ℕ, ∃ P : MvPolynomial (Fin (n + 2)) ℂ, P.IsHomogeneous l ∧ ∑ i, pderiv i (pderiv i P) = 0 ∧
      surfaceEnergy P = C ((l : ℂ) * (l + n)) * P ∧
      ∃ plane : Fin l → Submodule ℝ (Fin (n + 2) → ℝ), Function.Injective plane ∧
        (∀ k, Module.finrank ℝ (plane k) = n + 1) ∧
        ∀ x : Fin (n + 2) → ℝ, eval (fun i => (x i : ℂ)) P = 0 ↔ ∃ k, x ∈ plane k) ∧
      Filter.Tendsto (fun n : ℕ => ((l : ℝ) * (l + n)) / (1 * (1 + n))) Filter.atTop (nhds (l : ℝ)) := by
  refine ⟨fun n => ?_, ?_⟩
  · have level : ∀ c : ℂ, c ^ 2 = -1 → ∑ i, pairOf n c i ^ 2 = 0 := by
      intro c hc
      rw [pairOf_sum c (fun _ a => a ^ 2) fun _ => by simp, hc]
      norm_num
    obtain ⟨d1, r1⟩ := plane_wave (level Complex.I Complex.I_sq) l
    obtain ⟨d2, r2⟩ := plane_wave (level (-Complex.I) (by rw [neg_sq, Complex.I_sq])) l
    set q1 : MvPolynomial (Fin (n + 2)) ℂ := ∑ i, C (pairOf n Complex.I i) * X i with h1
    set q2 : MvPolynomial (Fin (n + 2)) ℂ := ∑ i, C (pairOf n (-Complex.I) i) * X i with h2
    have degree : (C (1 / 2) * (q1 ^ l + q2 ^ l)).IsHomogeneous l := by
      simpa using (isHomogeneous_C (Fin (n + 2)) (1 / 2 : ℂ)).mul (d1.add d2)
    have round : ∑ i, pderiv i (pderiv i (C (1 / 2) * (q1 ^ l + q2 ^ l))) = 0 := by
      simp only [pderiv_C_mul, map_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [r1, r2, add_zero, mul_zero]
    refine ⟨C (1 / 2) * (q1 ^ l + q2 ^ l), degree, round, ?_, fun k => LinearMap.ker (zeroPlane n l k), ?_, ?_, ?_⟩
    · rw [energy_of_a_wave degree round]
      congr 2
      push_cast
      ring
    · intro j k h
      refine zeroAngle_injective pos j k ?_
      have mem : atAngle n (zeroAngle l j) ∈ LinearMap.ker (zeroPlane n l j) := by
        rw [LinearMap.mem_ker, zeroPlane_atAngle, sub_self, Real.sin_zero]
      have same : LinearMap.ker (zeroPlane n l j) = LinearMap.ker (zeroPlane n l k) := h
      rwa [same, LinearMap.mem_ker, zeroPlane_atAngle] at mem
    · intro k
      have some : zeroPlane n l k (atAngle n (zeroAngle l k + Real.pi / 2)) = 1 := by
        rw [zeroPlane_atAngle, add_sub_cancel_left, Real.sin_pi_div_two]
      have onto : Function.Surjective (zeroPlane n l k) := LinearMap.surjective fun h => by
        rw [h] at some
        simp at some
      have count := LinearMap.finrank_range_add_finrank_ker (zeroPlane n l k)
      rw [LinearMap.range_eq_top.2 onto, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at count
      change Module.finrank ℝ (LinearMap.ker (zeroPlane n l k)) = n + 1
      omega
    · intro x
      set z : ℂ := ⟨x 0, x 1⟩ with hz
      have v1 : eval (fun i => (x i : ℂ)) q1 = z := by
        rw [h1, map_sum]
        simp only [map_mul, eval_C, eval_X]
        rw [pairOf_sum Complex.I (fun i a => a * x i) fun _ => by simp]
        apply Complex.ext <;> simp [hz]
      have v2 : eval (fun i => (x i : ℂ)) q2 = (starRingEnd ℂ) z := by
        rw [h2, map_sum]
        simp only [map_mul, eval_C, eval_X]
        rw [pairOf_sum (-Complex.I) (fun i a => a * x i) fun _ => by simp]
        apply Complex.ext <;> simp [hz]
      have value : eval (fun i => (x i : ℂ)) (C (1 / 2) * (q1 ^ l + q2 ^ l)) = ((z ^ l).re : ℂ) := by
        rw [map_mul, map_add, map_pow, map_pow, eval_C, v1, v2, ← map_pow, Complex.add_conj]
        push_cast
        ring
      rw [value, Complex.ofReal_eq_zero, wave_zero_iff pos]
      simp only [LinearMap.mem_ker, zeroPlane_apply, hz]
  · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((l : ℝ) * (l - 1))
    have g := h.const_add (l : ℝ)
    rw [mul_zero, add_zero] at g
    refine g.congr fun n => ?_
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    have : 1 + (n : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- The usual formula for the volume of the unit ball with `s` directions, `π ^ (s / 2) / Γ(s / 2 + 1)`, for every
complex number `s`. -/
noncomputable def ballVolume (s : ℂ) : ℂ := (Real.pi : ℂ) ^ (s / 2) * (Complex.Gamma (s / 2 + 1))⁻¹

open MeasureTheory in
/-- **The usual formula for the volume of the unit ball makes sense for every complex number of directions, and it is
zero exactly at `-2`, `-4`, `-6` and so on.** It has a derivative everywhere, and for each whole number `n` of
directions it gives the volume of the unit ball. At the same negative numbers Riemann's zeta function has the zeros that
are called trivial (textbook). Textbook. -/
theorem ball_volume_vanishes_at_negative_even :
    Differentiable ℂ ballVolume ∧
      (∀ n : ℕ, ballVolume n = ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal : ℂ)) ∧
      ∀ s : ℂ, ballVolume s = 0 ↔ ∃ k : ℕ, s = -2 * (k + 1) := by
  refine ⟨?_, fun n => ?_, fun s => ?_⟩
  · have g : Differentiable ℂ fun s : ℂ => (Complex.Gamma (s / 2 + 1))⁻¹ :=
      Complex.differentiable_one_div_Gamma.comp (by fun_prop)
    refine Differentiable.mul ?_ g
    intro s
    exact (differentiableAt_id.div_const 2).const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  · rcases Nat.eq_zero_or_pos n with rfl | pos
    · rw [volume_euclideanSpace_eq_dirac, Measure.dirac_apply_of_mem (Metric.mem_ball_self one_pos)]
      simp [ballVolume]
    · have : Nonempty (Fin n) := ⟨⟨0, pos⟩⟩
      have size : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal =
          Real.pi ^ ((n : ℝ) / 2) * (Real.Gamma ((n : ℝ) / 2 + 1))⁻¹ := by
        have h : √Real.pi ^ n = Real.pi ^ ((n : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
          congr 1
          ring
        rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
          ENNReal.toReal_ofReal (by positivity), h, div_eq_mul_inv]
      rw [size, ballVolume, Complex.ofReal_mul, Complex.ofReal_cpow Real.pi_pos.le, Complex.ofReal_inv,
        ← Complex.Gamma_ofReal]
      push_cast
      rfl
  · have p : (Real.pi : ℂ) ^ (s / 2) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero)]
      exact Complex.exp_ne_zero _
    rw [ballVolume, mul_eq_zero, or_iff_right p, inv_eq_zero, Complex.Gamma_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by linear_combination 2 * hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [hk]; ring⟩

end InfiniteBall

/-! ### Two heights on one ball: how simple can they be if matter and antimatter differ?

The quarks have two heights on one and the same ball. One is the expected square of the mass for the up, the charm and
the top quark, the other is the same for the down, the strange and the bottom quark. It is one ball, because the weak
force ties every state of the first kind to a state of the second. How simple can these two heights be? Experiments with
mesons that contain a strange or a bottom quark show that matter and antimatter behave slightly differently, and the
masses and the mixing of the quarks can account for this (Particle Data Group, review 12 of 2026). For that the two
heights have to tell matter from antimatter.

Antimatter has the complex conjugate tables. So an exchange of matter and antimatter is a map of the ball onto itself
that keeps lengths and turns the number `i` into `-i`. Any such map will do, because the forces treat all families alike
(G. C. Branco, R. González Felipe and F. R. Joaquim, arXiv 1111.5332, section II C). If one of them leaves both heights
unchanged (`KeepsHeight`), the two heights treat matter and antimatter alike. For finitely many directions this is the
condition on tables that is used in `matter_is_like_antimatter_iff` (`both_heights_kept_iff_like_antimatter`).

If no such map leaves both heights unchanged, each of them has at least two special directions, and both together have
at least three (`antimatter_differs_needs_three_directions`). How many directions the ball has does not matter. With so
many special directions it is possible, but not certain: there are two such heights that no exchange leaves unchanged
(`three_directions_tell_antimatter_apart`), and there are others that are kept by the plain complex conjugation, because
all entries of their tables are real. M. Kobayashi and T. Maskawa found in 1973 that two families are not enough for a
difference between matter and antimatter in the mixing of the quarks. This is their argument with special directions in
the place of families. It is also known that with three families the up and the down quark could be without mass and a
difference would still be possible, and that it is lost if two quarks of the same charge have the same mass (F. del
Aguila, J. A. Aguilar-Saavedra and G. C. Branco, arXiv hep-ph/9703410, introduction). Nothing here says how heavy a
quark is or why there are three families.

How the proofs go. For every list of states at right angles to each other there is an exchange that leaves all of them
in place (`exchange_exists`): one continues the list to a full one and replaces all coordinates by their complex
conjugates. If the table of a height in a list that spans its special directions has real entries, this exchange leaves
the height unchanged (`exchange_of_real_table`). Now take a list of states with definite masses for the second height.
Each of them may still be multiplied by a number of size one. If the first height has only one special direction, these
factors make all its parts along the list real. If both heights together have only two special directions, the table of
the first height has one entry beside the diagonal and its complex conjugate, and one factor makes it real. In the
example every exchange that leaves the first height unchanged multiplies each of its two special states by a number of
size one. There is a product of two entries, made with the operator of the second height, that does not feel these
factors. So it would have to be real, and it is not.
-/

section TwoHeights

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The map `C` leaves the height of `M` unchanged: it changes no expected mass. `C` is a map of the whole space onto
itself that keeps lengths and turns the number `i` into `-i`, so that `C (i x) = -i C x`. Such a map exchanges matter
and antimatter. -/
def KeepsHeight (C : E ≃ₗᵢ⋆[ℂ] E) (M : E →ₗ.[ℂ] E) : Prop :=
  ∀ x : M.domain, ∃ stays : C x ∈ M.domain, expectedMass M ⟨C x, stays⟩ = expectedMass M x

/-- such a map exchanges the two places of an inner product -/
private theorem turned_inner (C : E ≃ₗᵢ⋆[ℂ] E) (x y : E) : ⟪C x, C y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have re : ∀ u v : E, (⟪C u, C v⟫_ℂ).re = (⟪u, v⟫_ℂ).re := by
    intro u v
    have h1 := norm_add_sq (𝕜 := ℂ) (C u) (C v)
    have h2 := norm_add_sq (𝕜 := ℂ) u v
    rw [← map_add, C.norm_map, C.norm_map, C.norm_map, h2] at h1
    simpa using h1.symm
  refine Complex.ext (by rw [re, ← inner_conj_symm, Complex.conj_re]) ?_
  have h := re (Complex.I • x) y
  rw [map_smulₛₗ, inner_smul_left, inner_smul_left] at h
  have e : (⟪y, x⟫_ℂ).im = -(⟪x, y⟫_ℂ).im := by rw [← inner_conj_symm, Complex.conj_im]
  rw [e]
  simp at h
  linarith

/-- for every list of states at right angles to each other there is such a map that leaves them in place; used twice it
changes nothing -/
private theorem exchange_exists [CompleteSpace E] {ι : Type*} {e : ι → E} (he : Orthonormal ℂ e) :
    ∃ C : E ≃ₗᵢ⋆[ℂ] E, (∀ x, C (C x) = x) ∧ ∀ i, C (e i) = e i := by
  classical
  obtain ⟨w, b, inside, hb⟩ := he.toSubtypeRange.exists_hilbertBasis_extension
  refine ⟨(b.repr.trans (starₗᵢ ℂ)).trans b.repr.symm, fun x => ?_, fun i => ?_⟩
  · simp
  · have hi : e i ∈ w := inside ⟨i, rfl⟩
    have h : b ⟨e i, hi⟩ = e i := by rw [hb]
    have s : star (lp.single 2 (⟨e i, hi⟩ : w) (1 : ℂ) : lp (fun _ : w => ℂ) 2) = lp.single 2 ⟨e i, hi⟩ 1 := by
      ext j
      rw [lp.star_apply]
      rcases eq_or_ne j ⟨e i, hi⟩ with rfl | c
      · simp
      · simp [c]
    change b.repr.symm (star (b.repr (e i))) = e i
    rw [← h, b.repr_self, s, b.repr_symm_single]

/-- the same with one more vector of any length at right angles to the list -/
private theorem exchange_exists_more [CompleteSpace E] {k : ℕ} {e : Fin k → E} (he : Orthonormal ℂ e) {p : E}
    (right : ∀ i, ⟪e i, p⟫_ℂ = 0) :
    ∃ C : E ≃ₗᵢ⋆[ℂ] E, (∀ x, C (C x) = x) ∧ (∀ i, C (e i) = e i) ∧ C p = p := by
  rcases eq_or_ne p 0 with rfl | h0
  · obtain ⟨C, twice, keeps⟩ := exchange_exists he
    exact ⟨C, twice, keeps, map_zero C⟩
  · have n0 : (‖p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
    have more : Orthonormal ℂ fun o : Option (Fin k) => o.elim ((‖p‖ : ℂ)⁻¹ • p) e := by
      refine ⟨fun o => ?_, fun o o' differ => ?_⟩
      · cases o with
        | none => simp [norm_smul, norm_ne_zero_iff.2 h0]
        | some i => exact he.1 i
      · cases o with
        | none =>
          cases o' with
          | none => exact absurd rfl differ
          | some j =>
            change ⟪(‖p‖ : ℂ)⁻¹ • p, e j⟫_ℂ = 0
            rw [inner_smul_left, ← inner_conj_symm, right j, map_zero, mul_zero]
        | some i =>
          cases o' with
          | none =>
            change ⟪e i, (‖p‖ : ℂ)⁻¹ • p⟫_ℂ = 0
            rw [inner_smul_right, right i, mul_zero]
          | some j => exact he.2 fun c => differ (congrArg some c)
    obtain ⟨C, twice, keeps⟩ := exchange_exists more
    refine ⟨C, twice, fun i => keeps (some i), ?_⟩
    have h : C ((‖p‖ : ℂ)⁻¹ • p) = (‖p‖ : ℂ)⁻¹ • p := keeps none
    rw [map_smulₛₗ, map_inv₀, Complex.conj_ofReal] at h
    exact smul_right_injective E (inv_ne_zero n0) h

/-- every number can be made real by a factor of size one -/
private theorem turned_real (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ (u * z).im = 0 := by
  rcases eq_or_ne z 0 with rfl | h
  · exact ⟨1, norm_one, by simp⟩
  · refine ⟨(starRingEnd ℂ) z / ‖z‖, ?_, ?_⟩
    · rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]
    · rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, ← Complex.ofReal_div, Complex.ofReal_im]

/-- more special directions do no harm -/
private theorem alike_more {W S : Submodule ℂ E} (le : W ≤ S) {M : E →ₗ.[ℂ] E} (alike : AlikeOutside W M) :
    AlikeOutside S M := fun U fixed x => alike U (fun w hw => fixed w (le hw)) x

section special_states

variable {W : Submodule ℂ E} [FiniteDimensional ℂ W] {M : E →ₗ.[ℂ] E}

/-- if the mass is defined for a state, it is defined for its part along the special directions -/
private theorem part_stays (alike : AlikeOutside W M) (x : M.domain) : W.starProjection (x : E) ∈ M.domain := by
  have h := M.domain.add_mem (mirror_stays alike x) x.2
  rw [Submodule.reflection_apply, sub_add_cancel, two_smul, ← two_smul ℂ] at h
  exact (M.domain.smul_mem_iff two_ne_zero).1 h

/-- the mass is defined for all states along the special directions -/
private theorem special_defined (dense : Dense (M.domain : Set E)) (alike : AlikeOutside W M) : W ≤ M.domain := by
  intro w hw
  have : FiniteDimensional ℂ (W ⊓ M.domain : Submodule ℂ E) :=
    Submodule.finiteDimensional_of_le inf_le_left
  set T := W ⊓ M.domain with hT
  have rest : w - T.starProjection w = 0 := by
    refine dense.eq_zero_of_inner_right ℂ fun x hx => ?_
    have inW : w - T.starProjection w ∈ W := W.sub_mem hw (T.starProjection_apply_mem w).1
    have a : ⟪W.starProjection x, w - T.starProjection w⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (K := T)
        ⟨W.starProjection_apply_mem x, part_stays alike ⟨x, hx⟩⟩ (T.sub_starProjection_mem_orthogonal w)
    have b : ⟪x - W.starProjection x, w - T.starProjection w⟫_ℂ = 0 :=
      Submodule.inner_left_of_mem_orthogonal inW (W.sub_starProjection_mem_orthogonal x)
    rw [← sub_add_cancel x (W.starProjection x), inner_add_left, a, b, add_zero]
  rw [sub_eq_zero.1 rest]
  exact (T.starProjection_apply_mem w).2

/-- the operator of the mass does not lead out of the special directions -/
private theorem special_kept (dense : Dense (M.domain : Set E)) (real : M.IsFormalAdjoint M)
    (alike : AlikeOutside W M) (w : M.domain) (hw : (w : E) ∈ W) : M w ∈ W := by
  have g := mirror_then_mass dense real alike w
  have same : (⟨W.reflection w, mirror_stays alike w⟩ : M.domain) = w :=
    Subtype.ext (W.reflection_mem_subspace_eq_self hw)
  rw [same] at g
  exact (Submodule.reflection_eq_self_iff _).1 g.symm

/-- the expected masses of a part along the special directions and of a part at right angles to them add up -/
private theorem parts_add (dense : Dense (M.domain : Set E)) (real : M.IsFormalAdjoint M)
    (alike : AlikeOutside W M) (w z : M.domain) (hw : (w : E) ∈ W) (hz : (z : E) ∈ Wᗮ) :
    expectedMass M (w + z) = expectedMass M w + expectedMass M z := by
  have h := expectedMass_mix real w z 1 1
  have cross : ⟪(z : E), M w⟫_ℂ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (special_kept dense real alike w hw) hz
  simpa [cross] using h

omit [FiniteDimensional ℂ W] in
/-- at right angles to the special directions the expected mass depends on the length only -/
private theorem outside_same (alike : AlikeOutside W M) (z : M.domain) (hz : (z : E) ∈ Wᗮ)
    {v : E} (hv : v ∈ Wᗮ) (long : ‖v‖ = ‖(z : E)‖) :
    ∃ stays : v ∈ M.domain, expectedMass M ⟨v, stays⟩ = expectedMass M z := by
  obtain ⟨a, unit, level⟩ := turned_real ⟪(z : E), v⟫_ℂ
  have a0 : a ≠ 0 := norm_ne_zero_iff.1 (by rw [unit]; exact one_ne_zero)
  set u : E := a • v with hu
  have hu' : u ∈ Wᗮ := Wᗮ.smul_mem a hv
  have long' : ‖u‖ = ‖(z : E)‖ := by rw [hu, norm_smul, unit, one_mul, long]
  have sym : ⟪(z : E), u⟫_ℂ = ⟪u, (z : E)⟫_ℂ := by
    rw [← inner_conj_symm u, eq_comm, Complex.conj_eq_iff_im, hu, inner_smul_right]
    exact level
  have fixed : ∀ w ∈ W, (ℂ ∙ ((z : E) - u))ᗮ.reflection w = w := by
    intro w hw
    refine Submodule.reflection_mem_subspace_eq_self (Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_)
    exact Submodule.inner_left_of_mem_orthogonal hw (Wᗮ.sub_mem hz hu')
  have moved : (ℂ ∙ ((z : E) - u))ᗮ.reflection (z : E) = u := by
    have plus : (ℂ ∙ ((z : E) - u))ᗮ.reflection ((z : E) + u) = z + u := by
      refine Submodule.reflection_mem_subspace_eq_self (Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_)
      rw [inner_sub_left, inner_add_right, inner_add_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        long', sym]
      ring
    have minus : (ℂ ∙ ((z : E) - u))ᗮ.reflection ((z : E) - u) = -(z - u) :=
      Submodule.reflection_orthogonalComplement_singleton_eq_neg _
    have two : (2 : ℂ) • (z : E) = (z + u) + (z - u) := by rw [two_smul]; abel
    have h := congrArg (ℂ ∙ ((z : E) - u))ᗮ.reflection two
    rw [map_smul, map_add, plus, minus] at h
    have e : (z : E) + u + -(z - u) = (2 : ℂ) • u := by rw [two_smul]; abel
    rw [e] at h
    exact smul_right_injective E (two_ne_zero : (2 : ℂ) ≠ 0) h
  obtain ⟨stays, same⟩ := alike _ fixed z
  have hv' : v = a⁻¹ • u := by rw [hu, smul_smul, inv_mul_cancel₀ a0, one_smul]
  have inside : u ∈ M.domain := by rw [← moved]; exact stays
  have back : v ∈ M.domain := by rw [hv']; exact M.domain.smul_mem _ inside
  refine ⟨back, ?_⟩
  rw [← same]
  have e1 : (⟨(ℂ ∙ ((z : E) - u))ᗮ.reflection (z : E), stays⟩ : M.domain) = a • ⟨v, back⟩ :=
    Subtype.ext (show (ℂ ∙ ((z : E) - u))ᗮ.reflection (z : E) = a • v from moved)
  rw [e1]
  simp only [expectedMass, M.map_smul, Submodule.coe_smul, inner_smul_left, inner_smul_right]
  rw [← mul_assoc, Complex.mul_conj', unit]
  simp

/-- an exchange that leaves in place a list that spans the special directions leaves the height unchanged if the table
of the height in this list has real entries -/
private theorem exchange_of_real_table (dense : Dense (M.domain : Set E)) (real : M.IsFormalAdjoint M)
    (alike : AlikeOutside W M) {k : ℕ} {e : Fin k → E} (spans : Submodule.span ℂ (Set.range e) = W)
    (table : ∀ i j, ∀ h : e j ∈ M.domain, (⟪e i, M ⟨e j, h⟩⟫_ℂ).im = 0)
    {C : E ≃ₗᵢ⋆[ℂ] E} (keeps : ∀ i, C (e i) = e i) : KeepsHeight C M := by
  have le := special_defined dense alike
  have mem : ∀ i, e i ∈ W := fun i => by rw [← spans]; exact Submodule.subset_span ⟨i, rfl⟩
  have stay : ∀ w ∈ W, C w ∈ W := by
    intro w hw
    rw [← spans] at hw ⊢
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; rw [keeps]; exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hx
  have none : ∀ v ∈ W, (∀ i, ⟪e i, v⟫_ℂ = 0) → v = 0 := by
    intro v hv h
    have : v ∈ Wᗮ := by
      rw [Submodule.mem_orthogonal, ← spans]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
    exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hv this)
  have outside : ∀ z ∈ Wᗮ, C z ∈ Wᗮ := by
    intro z hz
    rw [Submodule.mem_orthogonal, ← spans]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [← keeps i, turned_inner]
      exact Submodule.inner_left_of_mem_orthogonal (mem i) hz
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  have swaps : ∀ w ∈ Submodule.span ℂ (Set.range e), ∀ h : w ∈ M.domain, ∀ h' : C w ∈ M.domain,
      M ⟨C w, h'⟩ = C (M ⟨w, h⟩) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro h h'
      have e1 : (⟨C (e i), h'⟩ : M.domain) = ⟨e i, h⟩ := Subtype.ext (keeps i)
      rw [e1]
      have inW := special_kept dense real alike ⟨e i, h⟩ (mem i)
      refine (sub_eq_zero.1 (none _ (W.sub_mem (stay _ inW) inW) fun j => ?_)).symm
      have a : ⟪e j, C (M ⟨e i, h⟩)⟫_ℂ = ⟪e j, M ⟨e i, h⟩⟫_ℂ := by
        conv_lhs => rw [← keeps j, turned_inner, ← inner_conj_symm]
        exact Complex.conj_eq_iff_im.2 (table j i h)
      rw [inner_sub_right, a, sub_self]
    | zero =>
      intro h h'
      have e1 : (⟨C 0, h'⟩ : M.domain) = 0 := Subtype.ext (map_zero C)
      have e2 : (⟨0, h⟩ : M.domain) = 0 := rfl
      rw [e1, e2, M.map_zero, map_zero]
    | add x y hx' hy' hx hy =>
      intro h h'
      have dx : x ∈ M.domain := le (spans ▸ hx')
      have dy : y ∈ M.domain := le (spans ▸ hy')
      have cx : C x ∈ M.domain := le (stay x (spans ▸ hx'))
      have cy : C y ∈ M.domain := le (stay y (spans ▸ hy'))
      have e1 : (⟨C (x + y), h'⟩ : M.domain) = ⟨C x, cx⟩ + ⟨C y, cy⟩ := Subtype.ext (map_add C x y)
      have e2 : (⟨x + y, h⟩ : M.domain) = ⟨x, dx⟩ + ⟨y, dy⟩ := rfl
      rw [e1, e2, M.map_add, M.map_add, hx dx cx, hy dy cy, map_add]
    | smul c x hx' hx =>
      intro h h'
      have dx : x ∈ M.domain := le (spans ▸ hx')
      have cx : C x ∈ M.domain := le (stay x (spans ▸ hx'))
      have e1 : (⟨C (c • x), h'⟩ : M.domain) = (starRingEnd ℂ c) • ⟨C x, cx⟩ := Subtype.ext (map_smulₛₗ C c x)
      have e2 : (⟨c • x, h⟩ : M.domain) = c • ⟨x, dx⟩ := rfl
      rw [e1, e2, M.map_smul, M.map_smul, hx dx cx, map_smulₛₗ]
  intro x
  set w : M.domain := ⟨W.starProjection (x : E), part_stays alike x⟩ with hw
  set z : M.domain := x - w with hz
  have inW : (w : E) ∈ W := W.starProjection_apply_mem _
  have outW : (z : E) ∈ Wᗮ := W.sub_starProjection_mem_orthogonal _
  have sum : x = w + z := by rw [hz]; abel
  have cw : C w ∈ M.domain := le (stay _ inW)
  obtain ⟨cz, ez⟩ := outside_same alike z outW (outside _ outW) (C.norm_map z)
  have total : C x = C w + C z := by rw [← map_add, ← Submodule.coe_add, ← sum]
  have stays : C x ∈ M.domain := by rw [total]; exact M.domain.add_mem cw cz
  refine ⟨stays, ?_⟩
  have e1 : (⟨C x, stays⟩ : M.domain) = ⟨C w, cw⟩ + ⟨C z, cz⟩ := Subtype.ext total
  have ew : expectedMass M ⟨C w, cw⟩ = expectedMass M w := by
    have := swaps w (spans ▸ inW) w.2 cw
    unfold expectedMass
    rw [this, turned_inner, ← inner_conj_symm, Complex.conj_re]
  rw [e1, parts_add dense real alike _ _ (stay _ inW) (outside _ outW), ew, ez,
    ← parts_add dense real alike w z inW outW, ← sum]

end special_states

/-- the entries on the diagonal are real -/
private theorem diagonal_real {M : E →ₗ.[ℂ] E} (real : M.IsFormalAdjoint M) (x : M.domain) :
    (⟪(x : E), M x⟫_ℂ).im = 0 := by
  have h := real x x
  rw [← inner_conj_symm] at h
  exact Complex.conj_eq_iff_im.1 h

/-- along the special directions there is a full list of states with definite masses, and each of them may be multiplied
by a number of size one -/
private theorem definite_list {W : Submodule ℂ E} [FiniteDimensional ℂ W] {M : E →ₗ.[ℂ] E}
    (dense : Dense (M.domain : Set E)) (real : M.IsFormalAdjoint M) (alike : AlikeOutside W M) {k : ℕ}
    (hk : Module.finrank ℂ W = k) :
    ∃ e : Fin k → E, ∀ u : Fin k → ℂ, (∀ i, ‖u i‖ = 1) → Orthonormal ℂ (fun i => u i • e i) ∧
      Submodule.span ℂ (Set.range fun i => u i • e i) = W ∧
      ∀ i j, ∀ h : u j • e j ∈ M.domain, (⟪u i • e i, M ⟨u j • e j, h⟩⟫_ℂ).im = 0 := by
  have le := special_defined dense alike
  let T : W →ₗ[ℂ] W := LinearMap.codRestrict W (M.toFun ∘ₗ Submodule.inclusion le) fun w =>
    special_kept dense real alike ⟨w, le w.2⟩ w.2
  have sym : T.IsSymmetric := fun v w => real ⟨v, le v.2⟩ ⟨w, le w.2⟩
  let b := sym.eigenvectorBasis hk
  have hb : Orthonormal ℂ fun i => (b i : E) := b.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  have sp : Submodule.span ℂ (Set.range fun i => (b i : E)) = W := by
    have : Set.range (fun i => (b i : E)) = W.subtype '' Set.range b := by rw [← Set.range_comp]; rfl
    rw [this, ← Submodule.map_span, ← b.coe_toBasis, b.toBasis.span_eq, Submodule.map_subtype_top]
  refine ⟨fun i => (b i : E), fun u unit => ?_⟩
  have hf : Orthonormal ℂ fun i => u i • (b i : E) := by
    refine ⟨fun i => by rw [norm_smul, unit, hb.1, one_mul], fun i j h => ?_⟩
    change ⟪u i • (b i : E), u j • (b j : E)⟫_ℂ = 0
    rw [inner_smul_left, inner_smul_right, hb.2 h, mul_zero, mul_zero]
  refine ⟨hf, le_antisymm ?_ ?_, fun i j h => ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact W.smul_mem _ (b i).2
  · conv_lhs => rw [← sp]
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have u0 : u i ≠ 0 := norm_ne_zero_iff.1 (by rw [unit]; exact one_ne_zero)
    exact (Submodule.smul_mem_iff _ u0).1 (Submodule.subset_span ⟨i, rfl⟩)
  · have d : M ⟨(b j : E), le (b j).2⟩ = (sym.eigenvalues hk j : ℂ) • (b j : E) :=
      congrArg Subtype.val (sym.apply_eigenvectorBasis hk j)
    have s : (⟨u j • (b j : E), h⟩ : M.domain) = u j • ⟨(b j : E), le (b j).2⟩ := rfl
    rw [s, M.map_smul, d, smul_comm, inner_smul_right]
    rcases eq_or_ne i j with rfl | c
    · rw [inner_self_eq_norm_sq_to_K, hf.1]
      simp
    · have z : ⟪u i • (b i : E), u j • (b j : E)⟫_ℂ = 0 := hf.2 c
      rw [z, mul_zero, Complex.zero_im]

section two_heights

variable [CompleteSpace E] {W₁ W₂ : Submodule ℂ E} [FiniteDimensional ℂ W₁] [FiniteDimensional ℂ W₂]
  {M₁ M₂ : E →ₗ.[ℂ] E}

/-- if the first of two heights has at most one special direction, an exchange leaves both unchanged -/
private theorem exchange_if_one (dense₁ : Dense (M₁.domain : Set E)) (real₁ : M₁.IsFormalAdjoint M₁)
    (alike₁ : AlikeOutside W₁ M₁) (dense₂ : Dense (M₂.domain : Set E)) (real₂ : M₂.IsFormalAdjoint M₂)
    (alike₂ : AlikeOutside W₂ M₂) (one : Module.finrank ℂ W₁ ≤ 1) :
    ∃ C : E ≃ₗᵢ⋆[ℂ] E, (∀ x, C (C x) = x) ∧ KeepsHeight C M₁ ∧ KeepsHeight C M₂ := by
  obtain ⟨a, ha⟩ : ∃ a : E, Submodule.span ℂ {a} = W₁ := by
    obtain ⟨v, hv⟩ := finrank_le_one_iff.1 one
    refine ⟨v, le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2 v.2) fun w hw => ?_⟩
    obtain ⟨c, hc⟩ := hv ⟨w, hw⟩
    exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩
  obtain ⟨e, list⟩ := definite_list dense₂ real₂ alike₂ rfl
  choose u unit level using fun i => turned_real ⟪a, e i⟫_ℂ
  obtain ⟨hf, spans, table⟩ := list u unit
  set f := fun i => u i • e i with hf'
  have coeff : ∀ i, (starRingEnd ℂ) ⟪f i, a⟫_ℂ = ⟪f i, a⟫_ℂ := by
    intro i
    have h : ⟪a, f i⟫_ℂ = u i * ⟪a, e i⟫_ℂ := inner_smul_right _ _ _
    have l := level i
    rw [← h] at l
    rw [← inner_conj_symm (f i) a, Complex.conj_conj, eq_comm]
    exact Complex.conj_eq_iff_im.2 l
  set p := a - ∑ i, ⟪f i, a⟫_ℂ • f i with hp
  have right : ∀ i, ⟪f i, p⟫_ℂ = 0 := by
    intro i
    rw [hp, inner_sub_right, hf.inner_right_fintype, sub_self]
  obtain ⟨C, twice, keeps, kp⟩ := exchange_exists_more hf right
  have ka : C a = a := by
    have sum : a = p + ∑ i, ⟪f i, a⟫_ℂ • f i := by rw [hp, sub_add_cancel]
    conv_lhs => rw [sum]
    rw [map_add, kp, map_sum]
    conv_rhs => rw [sum]
    refine congrArg (p + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smulₛₗ, keeps, coeff]
  refine ⟨C, twice, ?_, exchange_of_real_table dense₂ real₂ alike₂ spans table keeps⟩
  refine exchange_of_real_table dense₁ real₁ alike₁ (k := 1) (e := fun _ => a) ?_ (fun _ _ h => ?_) fun _ => ka
  · rw [Set.range_const, ha]
  · exact diagonal_real real₁ ⟨a, h⟩

/-- if two heights have at most two special directions together, an exchange leaves both unchanged -/
private theorem exchange_if_two {S : Submodule ℂ E} [FiniteDimensional ℂ S]
    (dense₁ : Dense (M₁.domain : Set E)) (real₁ : M₁.IsFormalAdjoint M₁)
    (alike₁ : AlikeOutside S M₁) (dense₂ : Dense (M₂.domain : Set E)) (real₂ : M₂.IsFormalAdjoint M₂)
    (alike₂ : AlikeOutside S M₂) (two : Module.finrank ℂ S ≤ 2) :
    ∃ C : E ≃ₗᵢ⋆[ℂ] E, (∀ x, C (C x) = x) ∧ KeepsHeight C M₁ ∧ KeepsHeight C M₂ := by
  rcases Nat.lt_or_ge (Module.finrank ℂ S) 2 with h | h
  · exact exchange_if_one dense₁ real₁ alike₁ dense₂ real₂ alike₂ (by omega)
  obtain ⟨e, list⟩ := definite_list dense₂ real₂ alike₂ (le_antisymm two h)
  have le := special_defined dense₁ alike₁
  have mem : ∀ i, e i ∈ M₁.domain := by
    intro i
    obtain ⟨-, spans, -⟩ := list (fun _ => 1) fun _ => norm_one
    exact le (spans ▸ Submodule.subset_span ⟨i, one_smul _ _⟩)
  obtain ⟨u, unit, level⟩ := turned_real ⟪e 0, M₁ ⟨e 1, mem 1⟩⟫_ℂ
  obtain ⟨hf, spans, table⟩ := list ![1, u] (Fin.forall_fin_two.2 ⟨norm_one, unit⟩)
  obtain ⟨C, twice, keeps⟩ := exchange_exists hf
  refine ⟨C, twice, exchange_of_real_table dense₁ real₁ alike₁ spans ?_ keeps,
    exchange_of_real_table dense₂ real₂ alike₂ spans table keeps⟩
  have one : ∀ h : u • e 1 ∈ M₁.domain, (⟪e 0, M₁ ⟨u • e 1, h⟩⟫_ℂ).im = 0 := by
    intro h
    have s : (⟨u • e 1, h⟩ : M₁.domain) = u • ⟨e 1, mem 1⟩ := rfl
    rw [s, M₁.map_smul, inner_smul_right]
    exact level
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => diagonal_real real₁ ⟨_, h⟩, fun h => ?_⟩,
    Fin.forall_fin_two.2 ⟨fun h => ?_, fun h => diagonal_real real₁ ⟨_, h⟩⟩⟩
  · have s : (![1, u] : Fin 2 → ℂ) 0 • e 0 = e 0 := one_smul _ _
    rw [s]
    exact one h
  · have h' : u • e 1 ∈ M₁.domain := M₁.domain.smul_mem _ (mem 1)
    have sym := real₁ ⟨u • e 1, h'⟩ ⟨e 0, mem 0⟩
    have g := one h'
    rw [← inner_conj_symm, sym, Complex.conj_im, neg_eq_zero] at g
    have s : (⟨(![1, u] : Fin 2 → ℂ) 0 • e 0, h⟩ : M₁.domain) = ⟨e 0, mem 0⟩ := Subtype.ext (one_smul _ _)
    rw [s]
    exact g

/-- **If two heights on one ball tell matter from antimatter, each of them has at least two special directions, and both
together have at least three.** To tell matter from antimatter means here that no map that keeps lengths and turns `i`
into `-i` leaves both heights unchanged. It is enough to know this for the maps that change nothing when used twice. The
ball may have any number of directions, also infinitely many. `W₁` and `W₂` are the spaces of the special directions of
the two heights, and `W₁ ⊔ W₂` is the space that they span together. For the quarks the two heights are the expected
squares of the masses of the two kinds. This is the argument of M. Kobayashi and T. Maskawa (1973) that two families are
not enough, with special directions in the place of families. It does not say how heavy anything is. -/
theorem antimatter_differs_needs_three_directions (dense₁ : Dense (M₁.domain : Set E))
    (real₁ : M₁.IsFormalAdjoint M₁) (alike₁ : AlikeOutside W₁ M₁) (dense₂ : Dense (M₂.domain : Set E))
    (real₂ : M₂.IsFormalAdjoint M₂) (alike₂ : AlikeOutside W₂ M₂)
    (none : ¬ ∃ C : E ≃ₗᵢ⋆[ℂ] E, (∀ x, C (C x) = x) ∧ KeepsHeight C M₁ ∧ KeepsHeight C M₂) :
    2 ≤ Module.finrank ℂ W₁ ∧ 2 ≤ Module.finrank ℂ W₂ ∧ 3 ≤ Module.finrank ℂ (W₁ ⊔ W₂ : Submodule ℂ E) := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    exact none (exchange_if_one dense₁ real₁ alike₁ dense₂ real₂ alike₂ (by omega))
  · by_contra h
    obtain ⟨C, twice, c2, c1⟩ := exchange_if_one dense₂ real₂ alike₂ dense₁ real₁ alike₁ (by omega)
    exact none ⟨C, twice, c1, c2⟩
  · by_contra h
    exact none (exchange_if_two dense₁ real₁ (alike_more le_sup_left alike₁) dense₂ real₂
      (alike_more le_sup_right alike₂) (by omega))

end two_heights

/-- for a height that is defined everywhere, an exchange that leaves it unchanged can be used before or after the
operator of the mass -/
private theorem exchange_commutes {M : E →ₗ.[ℂ] E} (real : M.IsFormalAdjoint M) (all : ∀ v, v ∈ M.domain)
    {C : E ≃ₗᵢ⋆[ℂ] E} (mirror : KeepsHeight C M) (x : E) : M ⟨C x, all _⟩ = C (M ⟨x, all x⟩) := by
  have mixed : ∀ y z : M.domain, (⟪(z : E), M y⟫_ℂ).re =
      (expectedMass M (y + z) - expectedMass M y - expectedMass M z) / 2 := by
    intro y z
    have h := expectedMass_mix real y z 1 1
    simp only [Complex.ofReal_one, one_smul] at h
    rw [h]
    ring
  have same : ∀ z : E, (⟪C z, M ⟨C x, all _⟩⟫_ℂ).re = (⟪z, M ⟨x, all x⟩⟫_ℂ).re := by
    intro z
    obtain ⟨_, e1⟩ := mirror ⟨x, all x⟩
    obtain ⟨_, e2⟩ := mirror ⟨z, all z⟩
    obtain ⟨h3, e3⟩ := mirror (⟨x, all x⟩ + ⟨z, all z⟩)
    have split : (⟨C ((⟨x, all x⟩ + ⟨z, all z⟩ : M.domain) : E), h3⟩ : M.domain) = ⟨C x, all _⟩ + ⟨C z, all _⟩ :=
      Subtype.ext (map_add C x z)
    have a := mixed ⟨C x, all _⟩ ⟨C z, all _⟩
    rw [← split, e3, e1, e2, ← mixed] at a
    exact a
  have level : ∀ v : E, (⟪v, M ⟨C x, all _⟩ - C (M ⟨x, all x⟩)⟫_ℂ).re = 0 := by
    intro v
    have h := same (C.symm v)
    rw [C.apply_symm_apply] at h
    have e : (⟪v, C (M ⟨x, all x⟩)⟫_ℂ).re = (⟪C.symm v, M ⟨x, all x⟩⟫_ℂ).re := by
      conv_lhs => rw [← C.apply_symm_apply v, turned_inner, ← inner_conj_symm, Complex.conj_re]
    rw [inner_sub_right, Complex.sub_re, e, h, sub_self]
  have h := level (M ⟨C x, all _⟩ - C (M ⟨x, all x⟩))
  rw [inner_self_eq_norm_sq_to_K] at h
  have h' : ‖M ⟨C x, all _⟩ - C (M ⟨x, all x⟩)‖ ^ 2 = 0 := by exact_mod_cast h
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h'))

/-- the height with the special directions `p` and `q`; if these are at right angles, they have the masses `‖p‖ ^ 2` and
`‖q‖ ^ 2` -/
private noncomputable def twoHeavy (p q : InfiniteSpace) : InfiniteSpace →ₗ.[ℂ] InfiniteSpace :=
  ((innerSL ℂ p).smulRight p + (innerSL ℂ q).smulRight q : InfiniteSpace →L[ℂ] InfiniteSpace).toLinearMap.toPMap ⊤

/-- what its operator does -/
private theorem twoHeavy_apply (p q : InfiniteSpace) (x : (twoHeavy p q).domain) :
    twoHeavy p q x = ⟪p, (x : InfiniteSpace)⟫_ℂ • p + ⟪q, (x : InfiniteSpace)⟫_ℂ • q := rfl

/-- it is defined everywhere -/
private theorem twoHeavy_all (p q v : InfiniteSpace) : v ∈ (twoHeavy p q).domain := Submodule.mem_top

/-- its expected values are real -/
private theorem twoHeavy_real (p q : InfiniteSpace) : (twoHeavy p q).IsFormalAdjoint (twoHeavy p q) := by
  intro x y
  rw [twoHeavy_apply, twoHeavy_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, inner_conj_symm, inner_conj_symm]
  ring

/-- it is self-adjoint -/
private theorem twoHeavy_selfAdjoint (p q : InfiniteSpace) : IsSelfAdjoint (twoHeavy p q) := by
  rw [LinearPMap.isSelfAdjoint_def, twoHeavy,
    ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense _ dense_univ]
  refine congrArg (fun A : InfiniteSpace →L[ℂ] InfiniteSpace => A.toLinearMap.toPMap ⊤) ?_
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  exact twoHeavy_real p q ⟨x, Submodule.mem_top⟩ ⟨y, Submodule.mem_top⟩

/-- its expected mass -/
private theorem twoHeavy_value (p q : InfiniteSpace) (x : (twoHeavy p q).domain) :
    expectedMass (twoHeavy p q) x = ‖⟪p, (x : InfiniteSpace)⟫_ℂ‖ ^ 2 + ‖⟪q, (x : InfiniteSpace)⟫_ℂ‖ ^ 2 := by
  have one : ∀ r : InfiniteSpace, (⟪(x : InfiniteSpace), ⟪r, (x : InfiniteSpace)⟫_ℂ • r⟫_ℂ).re =
      ‖⟪r, (x : InfiniteSpace)⟫_ℂ‖ ^ 2 := by
    intro r
    rw [inner_smul_right, ← inner_conj_symm (x : InfiniteSpace) r, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  rw [expectedMass, twoHeavy_apply, inner_add_right, Complex.add_re, one, one]

/-- it treats all other directions alike -/
private theorem twoHeavy_alike (p q : InfiniteSpace) :
    AlikeOutside (Submodule.span ℂ (Set.range ![p, q])) (twoHeavy p q) := by
  intro U fixed x
  have e : ∀ i, ⟪(![p, q] : Fin 2 → InfiniteSpace) i, U (x : InfiniteSpace)⟫_ℂ =
      ⟪![p, q] i, (x : InfiniteSpace)⟫_ℂ := by
    intro i
    conv_lhs => rw [← fixed _ (Submodule.subset_span ⟨i, rfl⟩), U.inner_map_map]
  have e0 : ⟪p, U (x : InfiniteSpace)⟫_ℂ = ⟪p, (x : InfiniteSpace)⟫_ℂ := e 0
  have e1 : ⟪q, U (x : InfiniteSpace)⟫_ℂ = ⟪q, (x : InfiniteSpace)⟫_ℂ := e 1
  refine ⟨twoHeavy_all p q _, ?_⟩
  rw [twoHeavy_value, twoHeavy_value, e0, e1]

/-- its definite masses -/
private theorem twoHeavy_masses {p q r : InfiniteSpace} (p0 : p ≠ 0) (q0 : q ≠ 0) (r0 : r ≠ 0)
    (pq : ⟪p, q⟫_ℂ = 0) (pr : ⟪p, r⟫_ℂ = 0) (qr : ⟪q, r⟫_ℂ = 0) :
    restingMasses (twoHeavy p q) = {0, ‖p‖ ^ 2, ‖q‖ ^ 2} := by
  have dense : Dense ((twoHeavy p q).domain : Set InfiniteSpace) := dense_univ
  have qp : ⟪q, p⟫_ℂ = 0 := by rw [← inner_conj_symm, pq, map_zero]
  ext m
  rw [mem_restingMasses dense (twoHeavy_real p q)]
  constructor
  · rintro ⟨x, h0, h⟩
    rw [twoHeavy_apply] at h
    have hp := congrArg (fun v => ⟪p, v⟫_ℂ) h
    have hq := congrArg (fun v => ⟪q, v⟫_ℂ) h
    simp only [inner_add_right, inner_smul_right, pq, qp, mul_zero, add_zero, zero_add,
      inner_self_eq_norm_sq_to_K] at hp hq
    by_cases a : ⟪p, (x : InfiniteSpace)⟫_ℂ = 0
    · by_cases b : ⟪q, (x : InfiniteSpace)⟫_ℂ = 0
      · rw [a, b, zero_smul, zero_smul, add_zero, eq_comm, smul_eq_zero] at h
        exact Or.inl (Complex.ofReal_eq_zero.1 (h.resolve_right h0))
      · rw [mul_comm] at hq
        refine Or.inr (Or.inr (Complex.ofReal_injective ?_))
        rw [Complex.ofReal_pow]
        exact (mul_right_cancel₀ b hq).symm
    · rw [mul_comm] at hp
      refine Or.inr (Or.inl (Complex.ofReal_injective ?_))
      rw [Complex.ofReal_pow]
      exact (mul_right_cancel₀ a hp).symm
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨r, twoHeavy_all p q r⟩, r0, by rw [twoHeavy_apply, pr, qr]; simp⟩
    · refine ⟨⟨p, twoHeavy_all p q p⟩, p0, ?_⟩
      rw [twoHeavy_apply, qp, inner_self_eq_norm_sq_to_K]
      simp
    · refine ⟨⟨q, twoHeavy_all p q q⟩, q0, ?_⟩
      rw [twoHeavy_apply, pq, inner_self_eq_norm_sq_to_K]
      simp

/-- the direction with the number `k` -/
private noncomputable def axis (k : ℕ) : InfiniteSpace := lp.single 2 k 1

/-- it reads off the number at place `k` -/
private theorem axis_inner (k : ℕ) (y : InfiniteSpace) : ⟪axis k, y⟫_ℂ = y k := by
  rw [axis, lp.inner_single_left]
  simp

/-- its entries -/
private theorem axis_apply (k j : ℕ) : axis k j = if j = k then 1 else 0 := by
  rcases eq_or_ne j k with rfl | h
  · simp [axis]
  · simp [axis, h]

/-- **With two special directions each, and three together, two heights can tell matter from antimatter: on the infinite
ball there are two such heights, and no map that keeps lengths and turns `i` into `-i` leaves both of them unchanged.**
Not every pair of such heights does this: if all entries of both tables are real, the plain complex conjugation leaves
both unchanged. The first height has the definite values `0`, `1` and `4`, the second `0`, `3` and `4`, and all states
at right angles to the special directions have the value zero. So the lightest quark of each kind could be without mass.
For three families this is known (F. del Aguila, J. A. Aguilar-Saavedra and G. C. Branco, arXiv hep-ph/9703410,
introduction). In nature all quarks have a mass. -/
theorem three_directions_tell_antimatter_apart :
    ∃ (W₁ W₂ : Submodule ℂ InfiniteSpace) (M₁ M₂ : InfiniteSpace →ₗ.[ℂ] InfiniteSpace),
      (Module.finrank ℂ W₁ = 2 ∧ Module.finrank ℂ W₂ = 2 ∧
        Module.finrank ℂ (W₁ ⊔ W₂ : Submodule ℂ InfiniteSpace) = 3) ∧
      (IsSelfAdjoint M₁ ∧ AlikeOutside W₁ M₁ ∧ restingMasses M₁ = {0, 1, 4}) ∧
      (IsSelfAdjoint M₂ ∧ AlikeOutside W₂ M₂ ∧ restingMasses M₂ = {0, 3, 4}) ∧
      ¬ ∃ C : InfiniteSpace ≃ₗᵢ⋆[ℂ] InfiniteSpace, KeepsHeight C M₁ ∧ KeepsHeight C M₂ := by
  set f : InfiniteSpace := axis 0 + axis 1 + axis 2 with hf
  set g : InfiniteSpace := axis 0 + Complex.I • axis 1 + (-(1 + Complex.I)) • axis 2 with hg
  have inf : ∀ y : InfiniteSpace, ⟪f, y⟫_ℂ = y 0 + y 1 + y 2 := by
    intro y
    rw [hf, inner_add_left, inner_add_left, axis_inner, axis_inner, axis_inner]
  have ing : ∀ y : InfiniteSpace, ⟪g, y⟫_ℂ = y 0 - Complex.I * y 1 + (Complex.I - 1) * y 2 := by
    intro y
    rw [hg, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, axis_inner, axis_inner, axis_inner]
    simp only [map_neg, map_add, map_one, Complex.conj_I]
    ring
  have atf : ∀ j, f j = axis 0 j + axis 1 j + axis 2 j := fun j => rfl
  have atg : ∀ j, g j = axis 0 j + Complex.I * axis 1 j + (-(1 + Complex.I)) * axis 2 j := fun j => rfl
  have ii := Complex.I_mul_I
  have ff : ⟪f, f⟫_ℂ = 3 := by rw [inf, atf, atf, atf]; simp [axis_apply]; norm_num
  have fg : ⟪f, g⟫_ℂ = 0 := by rw [inf, atg, atg, atg]; simp [axis_apply]
  have gf : ⟪g, f⟫_ℂ = 0 := by rw [← inner_conj_symm, fg, map_zero]
  have gg : ⟪g, g⟫_ℂ = 4 := by rw [ing, atg, atg, atg]; simp [axis_apply]; linear_combination (-1 : ℂ) * ii
  have ax : ∀ k, axis k ≠ 0 := fun k h => by
    have e := axis_apply k k
    rw [h] at e
    simp at e
  have f0 : f ≠ 0 := fun h => by
    rw [h, inner_zero_left] at ff
    norm_num at ff
  have g0 : g ≠ 0 := fun h => by
    rw [h, inner_zero_left] at gg
    norm_num at gg
  have size : ∀ (v : InfiniteSpace) (c : ℝ), ⟪v, v⟫_ℂ = c → ‖v‖ ^ 2 = c := by
    intro v c h
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_pow, ← h]
    exact (inner_self_eq_norm_sq_to_K v).symm
  set q : InfiniteSpace := (2 : ℂ) • axis 1 with hq
  have inq : ∀ y : InfiniteSpace, ⟪q, y⟫_ℂ = 2 * y 1 := by
    intro y
    rw [hq, inner_smul_left, axis_inner, map_ofNat]
  have atq : ∀ j, q j = 2 * axis 1 j := fun j => rfl
  have masses₁ : restingMasses (twoHeavy (axis 0) q) = {0, 1, 4} := by
    have h := twoHeavy_masses (ax 0) (smul_ne_zero two_ne_zero (ax 1) : q ≠ 0) (ax 3)
      (by rw [axis_inner, atq, axis_apply]; simp) (by rw [axis_inner, axis_apply]; simp)
      (by rw [inq, axis_apply]; simp)
    rw [h, size (axis 0) 1 (by rw [axis_inner, axis_apply]; simp),
      size q 4 (by rw [inq, atq, axis_apply]; norm_num)]
  have masses₂ : restingMasses (twoHeavy f g) = {0, 3, 4} := by
    have h := twoHeavy_masses f0 g0 (ax 3) fg (by rw [inf]; simp [axis_apply]) (by rw [ing]; simp [axis_apply])
    rw [h, size f 3 (by rw [ff]; norm_num), size g 4 (by rw [gg]; norm_num)]
  have none : ¬ ∃ C : InfiniteSpace ≃ₗᵢ⋆[ℂ] InfiniteSpace,
      KeepsHeight C (twoHeavy (axis 0) q) ∧ KeepsHeight C (twoHeavy f g) := by
    rintro ⟨C, c1, c2⟩
    clear_value f g q
    have k1 : ∀ x, (C x) 0 • axis 0 + (2 * (C x) 1) • q = C (x 0 • axis 0 + (2 * x 1) • q) := by
      intro x
      have h := exchange_commutes (twoHeavy_real _ _) (twoHeavy_all _ _) c1 x
      rw [twoHeavy_apply, twoHeavy_apply] at h
      simpa only [axis_inner, inq] using h
    have k2 : ∀ x, ⟪f, C x⟫_ℂ • f + ⟪g, C x⟫_ℂ • g = C (⟪f, x⟫_ℂ • f + ⟪g, x⟫_ℂ • g) := by
      intro x
      have h := exchange_commutes (twoHeavy_real _ _) (twoHeavy_all _ _) c2 x
      rwa [twoHeavy_apply, twoHeavy_apply] at h
    obtain ⟨a, ha⟩ : ∃ a : ℂ, C (axis 0) = a • axis 0 := by
      have h := k1 (axis 0)
      have e : (axis 0) 0 • axis 0 + (2 * (axis 0) 1) • q = axis 0 := by simp [axis_apply]
      rw [e] at h
      have h1 := congrArg (fun v : InfiniteSpace => v 1) h
      change (C (axis 0)) 0 * axis 0 1 + 2 * (C (axis 0)) 1 * q 1 = (C (axis 0)) 1 at h1
      rw [atq] at h1
      have z : (C (axis 0)) 1 = 0 := by
        simp only [axis_apply] at h1
        norm_num at h1
        linear_combination (1 / 3 : ℂ) * h1
      refine ⟨(C (axis 0)) 0, ?_⟩
      rw [z, mul_zero, zero_smul, add_zero] at h
      exact h.symm
    obtain ⟨b, hb⟩ : ∃ b : ℂ, C (axis 1) = b • axis 1 := by
      have h := k1 (axis 1)
      have e : (axis 1) 0 • axis 0 + (2 * (axis 1) 1) • q = (4 : ℂ) • axis 1 := by
        rw [hq, smul_smul]
        simp [axis_apply]
        norm_num
      rw [e, map_smulₛₗ, map_ofNat] at h
      have h1 := congrArg (fun v : InfiniteSpace => v 0) h
      change (C (axis 1)) 0 * axis 0 0 + 2 * (C (axis 1)) 1 * q 0 = 4 * (C (axis 1)) 0 at h1
      rw [atq] at h1
      have z : (C (axis 1)) 0 = 0 := by
        simp only [axis_apply] at h1
        norm_num at h1
        linear_combination (-1 / 3 : ℂ) * h1
      refine ⟨(C (axis 1)) 1, ?_⟩
      rw [z, zero_smul, zero_add, hq, smul_smul] at h
      refine smul_right_injective InfiniteSpace (by norm_num : (4 : ℂ) ≠ 0) ?_
      change (4 : ℂ) • C (axis 1) = (4 : ℂ) • _
      rw [← h, smul_smul]
      congr 1
      ring
    have move : ∀ (c : ℂ) (x : InfiniteSpace), ⟪f, c • x⟫_ℂ • f + ⟪g, c • x⟫_ℂ • g =
        c • (⟪f, x⟫_ℂ • f + ⟪g, x⟫_ℂ • g) := by
      intro c x
      rw [inner_smul_right, inner_smul_right, smul_add, smul_smul, smul_smul]
    have n0 : ⟪f, axis 0⟫_ℂ • f + ⟪g, axis 0⟫_ℂ • g = f + g := by
      rw [inf, ing]
      simp [axis_apply]
    have n1 : ⟪f, axis 1⟫_ℂ • f + ⟪g, axis 1⟫_ℂ • g = f + (-Complex.I) • g := by
      rw [inf, ing]
      simp [axis_apply]
    have n2 : ⟪f, f + g⟫_ℂ • f + ⟪g, f + g⟫_ℂ • g = (3 : ℂ) • f + (4 : ℂ) • g := by
      rw [inner_add_right, inner_add_right, ff, fg, gf, gg, add_zero, zero_add]
    have m1 : C (f + (-Complex.I) • g) = b • (f + (-Complex.I) • g) := by
      rw [← n1, ← k2, hb, move]
    have m0 : C (f + g) = a • (f + g) := by
      rw [← n0, ← k2, ha, move]
    have m2 : C ((3 : ℂ) • f + (4 : ℂ) • g) = a • ((3 : ℂ) • f + (4 : ℂ) • g) := by
      rw [← n2, ← k2, m0, move]
    have u0 := turned_inner C (axis 0) (axis 0)
    have u1 := turned_inner C (axis 1) (axis 1)
    have h1 := turned_inner C (axis 0) (f + (-Complex.I) • g)
    have h2 := turned_inner C (axis 1) ((3 : ℂ) • f + (4 : ℂ) • g)
    rw [ha, inner_smul_left, inner_smul_right, axis_inner, axis_apply] at u0
    rw [hb, inner_smul_left, inner_smul_right, axis_inner, axis_apply] at u1
    rw [ha, m1, inner_smul_left, inner_smul_right, axis_inner, ← inner_conj_symm, axis_inner] at h1
    rw [hb, m2, inner_smul_left, inner_smul_right, axis_inner, ← inner_conj_symm, axis_inner] at h2
    have v1 : (f + (-Complex.I) • g : InfiniteSpace) 0 = 1 - Complex.I := by
      change f 0 + -Complex.I * g 0 = _
      rw [atf, atg]
      simp [axis_apply]
      ring
    have v2 : ((3 : ℂ) • f + (4 : ℂ) • g : InfiniteSpace) 1 = 3 + 4 * Complex.I := by
      change 3 * f 1 + 4 * g 1 = _
      rw [atf, atg]
      simp [axis_apply]
    rw [v1] at h1
    rw [v2] at h2
    simp only [map_sub, map_add, map_mul, map_one, map_ofNat, Complex.conj_I, ite_true, mul_one] at h1 h2 u0 u1
    have bad : (2 : ℂ) * Complex.I = 0 := by
      linear_combination ((starRingEnd ℂ) b * (a * (3 + 4 * Complex.I))) * h1 + (1 + Complex.I) * h2 -
        (1 - Complex.I) * (3 + 4 * Complex.I) * u0 -
        (1 - Complex.I) * (3 + 4 * Complex.I) * ((starRingEnd ℂ) a * a) * u1
    exact (mul_ne_zero two_ne_zero Complex.I_ne_zero) bad
  have fin₁ : FiniteDimensional ℂ (Submodule.span ℂ (Set.range ![axis 0, q])) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have fin₂ : FiniteDimensional ℂ (Submodule.span ℂ (Set.range ![f, g])) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have fin₃ : FiniteDimensional ℂ (Submodule.span ℂ (Set.range ![axis 0, axis 1, axis 2])) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  obtain ⟨l1, l2, l3⟩ := antimatter_differs_needs_three_directions dense_univ (twoHeavy_real _ _)
    (twoHeavy_alike (axis 0) q) dense_univ (twoHeavy_real _ _) (twoHeavy_alike f g)
    fun ⟨C, _, c1, c2⟩ => none ⟨C, c1, c2⟩
  have s1 : Module.finrank ℂ (Submodule.span ℂ (Set.range ![axis 0, q])) ≤ 2 := by
    simpa [Set.finrank] using finrank_range_le_card (R := ℂ) ![axis 0, q]
  have s2 : Module.finrank ℂ (Submodule.span ℂ (Set.range ![f, g])) ≤ 2 := by
    simpa [Set.finrank] using finrank_range_le_card (R := ℂ) ![f, g]
  have s3 : Module.finrank ℂ (Submodule.span ℂ (Set.range ![axis 0, axis 1, axis 2])) ≤ 3 := by
    simpa [Set.finrank] using finrank_range_le_card (R := ℂ) ![axis 0, axis 1, axis 2]
  have inside : Submodule.span ℂ (Set.range ![axis 0, q]) ⊔ Submodule.span ℂ (Set.range ![f, g]) ≤
      Submodule.span ℂ (Set.range ![axis 0, axis 1, axis 2]) := by
    have i0 : axis 0 ∈ Submodule.span ℂ (Set.range ![axis 0, axis 1, axis 2]) := Submodule.subset_span ⟨0, rfl⟩
    have i1 : axis 1 ∈ Submodule.span ℂ (Set.range ![axis 0, axis 1, axis 2]) := Submodule.subset_span ⟨1, rfl⟩
    have i2 : axis 2 ∈ Submodule.span ℂ (Set.range ![axis 0, axis 1, axis 2]) := Submodule.subset_span ⟨2, rfl⟩
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact i0
      · exact Submodule.smul_mem _ _ i1
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.add_mem _ (Submodule.add_mem _ i0 i1) i2
      · exact Submodule.add_mem _ (Submodule.add_mem _ i0 (Submodule.smul_mem _ _ i1)) (Submodule.smul_mem _ _ i2)
  exact ⟨_, _, _, _, ⟨le_antisymm s1 l1, le_antisymm s2 l2, le_antisymm ((Submodule.finrank_mono inside).trans s3) l3⟩,
    ⟨twoHeavy_selfAdjoint _ _, twoHeavy_alike _ _, masses₁⟩,
    ⟨twoHeavy_selfAdjoint _ _, twoHeavy_alike _ _, masses₂⟩, none⟩

/-- The height that belongs to a table `A`, on the ball with as many directions as the table has rows: the expected
value of `A`. -/
noncomputable def tableHeight {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) →ₗ.[ℂ] EuclideanSpace ℂ (Fin n) := (Matrix.toEuclideanLin A).toPMap ⊤

/-- what its operator does -/
private theorem tableHeight_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : (tableHeight A).domain) :
    tableHeight A x = WithLp.toLp 2 (A.mulVec (WithLp.ofLp (x : EuclideanSpace ℂ (Fin n)))) := rfl

/-- its expected values are real if the table is equal to its conjugate transpose -/
private theorem tableHeight_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    (tableHeight A).IsFormalAdjoint (tableHeight A) := by
  intro x y
  exact (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) x y

/-- the map that replaces all coordinates by their complex conjugates -/
private theorem coordinate_exchange (n : ℕ) : ∃ K : EuclideanSpace ℂ (Fin n) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin n),
    ∀ x, K x = WithLp.toLp 2 (star (WithLp.ofLp x)) := by
  obtain ⟨K, -, keeps⟩ := exchange_exists (EuclideanSpace.basisFun (Fin n) ℂ).orthonormal
  refine ⟨K, fun x => ?_⟩
  ext i
  have read : ∀ y : EuclideanSpace ℂ (Fin n), ⟪EuclideanSpace.basisFun (Fin n) ℂ i, y⟫_ℂ = y i := by
    intro y
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [← read (K x), ← keeps i, turned_inner, ← inner_conj_symm, read]
  rfl

/-- complex conjugates before and after a table -/
private theorem conj_table {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    star (X.mulVec (star v)) = (X.map (starRingEnd ℂ)).mulVec v := by
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- **For two Hermitian tables of the same size there is a map that keeps lengths, turns `i` into `-i` and leaves the
heights of both tables unchanged, exactly if one change of the basis turns both tables into their complex conjugates.**
Antimatter has the complex conjugate tables. So what is said here about heights on a ball and what
`matter_is_like_antimatter_iff` and `alike_iff_mixing_can_be_made_real` say about tables of squared masses is about the
same thing. -/
theorem both_heights_kept_iff_like_antimatter {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    (∃ C : EuclideanSpace ℂ (Fin n) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin n),
      KeepsHeight C (tableHeight A) ∧ KeepsHeight C (tableHeight B)) ↔
      SameUpToBasis A B (A.map (starRingEnd ℂ)) (B.map (starRingEnd ℂ)) := by
  obtain ⟨K, hK⟩ := coordinate_exchange n
  constructor
  · rintro ⟨C, hCA, hCB⟩
    let L : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) := C.trans K
    let b := EuclideanSpace.basisFun (Fin n) ℂ
    set U := L.toMatrix b.toBasis b.toBasis with hU
    have unitary : U ∈ Matrix.unitaryGroup (Fin n) ℂ := L.toMatrix_mem_unitaryGroup b b
    have same : Matrix.toEuclideanLin U = L.toLinearEquiv.toLinearMap := by
      rw [hU, Matrix.toEuclideanLin_eq_toLin_orthonormal]
      exact Matrix.toLin_toMatrix b.toBasis b.toBasis L.toLinearEquiv.toLinearMap
    have act : ∀ x, L x = WithLp.toLp 2 (U.mulVec (WithLp.ofLp x)) := fun x => (LinearMap.congr_fun same x).symm
    have turn : ∀ {X : Matrix (Fin n) (Fin n) ℂ}, X.IsHermitian → KeepsHeight C (tableHeight X) →
        X.map (starRingEnd ℂ) = U * X * U.conjTranspose := by
      intro X hX hC
      have h1 : X.map (starRingEnd ℂ) * U = U * X := by
        refine Matrix.ext_of_mulVec_single fun j => ?_
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        set x : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (Pi.single j 1) with hx
        have h := congrArg K (exchange_commutes (tableHeight_real hX) (fun _ => Submodule.mem_top) hC x)
        have back : C x = K (L x) := by
          change C x = K (K (C x))
          rw [hK, hK, star_star]
        have right : K (C (tableHeight X ⟨x, Submodule.mem_top⟩)) =
            WithLp.toLp 2 (U.mulVec (X.mulVec (Pi.single j 1))) := act _
        rw [right, tableHeight_apply, hK] at h
        have h' := congrArg WithLp.ofLp h
        change star (X.mulVec (WithLp.ofLp (C x))) = U.mulVec (X.mulVec (Pi.single j 1)) at h'
        rw [back, hK, act] at h'
        rw [← h', ← conj_table]
      rw [← h1, Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.1 unitary, Matrix.mul_one]
    exact ⟨U, unitary, turn hA hCA, turn hB hCB⟩
  · rintro ⟨U, hU, eA, eB⟩
    have hu : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) U ∈
        unitary (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := Unitary.map_mem _ hU
    let L := Unitary.linearIsometryEquiv ⟨_, hu⟩
    have act : ∀ x, L x = WithLp.toLp 2 (U.mulVec (WithLp.ofLp x)) := fun x => rfl
    have turn : ∀ {X : Matrix (Fin n) (Fin n) ℂ}, X.map (starRingEnd ℂ) = U * X * U.conjTranspose →
        KeepsHeight (L.trans K) (tableHeight X) := by
      intro X eX x
      refine ⟨Submodule.mem_top, ?_⟩
      have h1 : X.map (starRingEnd ℂ) * U = U * X := by
        rw [eX, Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.1 hU, Matrix.mul_one]
      have swap : tableHeight X ⟨(L.trans K) x, Submodule.mem_top⟩ = (L.trans K) (tableHeight X x) := by
        change WithLp.toLp 2 (X.mulVec (WithLp.ofLp (K (L x)))) = K (L (tableHeight X x))
        rw [hK, hK, act, act, tableHeight_apply]
        refine congrArg (WithLp.toLp 2) ?_
        change X.mulVec (star (U.mulVec _)) = star (U.mulVec (X.mulVec _))
        rw [Matrix.mulVec_mulVec, ← h1, ← Matrix.mulVec_mulVec, ← conj_table, star_star]
      unfold expectedMass
      rw [swap]
      change (⟪(L.trans K) (x : EuclideanSpace ℂ (Fin n)), (L.trans K) (tableHeight X x)⟫_ℂ).re = _
      rw [turned_inner, ← inner_conj_symm, Complex.conj_re]
    exact ⟨L.trans K, turn eA, turn eB⟩

end TwoHeights

/-! ### A ball that gains directions

What happens to the masses and to the zeros of waves if the ball itself grows? Some things can be said without a rule
for how it grows. In this section every ball has finitely many directions.

If the expected mass of every old state stays as it was, the new masses are not free. Sort the masses from the heaviest
to the lightest, and count each as often as there are independent states with it. If one direction is added, the new
masses sit in the gaps between the old ones, with one more at each end (`new_masses_sit_between_the_old`). This is A.-L.
Cauchy's theorem on tables with a border (S. Fisk, *A very short proof of Cauchy's interlace theorem for eigenvalues of
Hermitian matrices*, arXiv math/0502408). It does not say which masses these are. That depends on how the new direction
is tied to the old ones.

On the surface of a ball with `n ≥ 2` directions there is a wave with two zero lines that is zero exactly at the
distance `1 / √n` from the equator (`zeros_move_to_the_equator`). So when directions are added, its zeros move to the
equator. Not all waves do this: the product of two coordinates is zero on circles through the poles on every ball.
Nothing here says that anything in nature gains directions.

How the first proof goes. Take the heaviest of the new states with definite masses, as many as reach down to the new
mass in question, and the old states with definite masses from the old mass in question on. Together they span more
directions than the ball has, so there is a state that belongs to both. Its expected mass is at least the one mass and
at most the other.
-/

section GrowingBall

open scoped InnerProductSpace

/-- the expected mass, written with a full list of states that have definite masses -/
private theorem height_in_list {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {N : ℕ}
    (b : OrthonormalBasis (Fin N) ℂ F) {T : F →ₗ[ℂ] F} (hT : T.IsSymmetric) {m : Fin N → ℝ}
    (hb : ∀ j, T (b j) = (m j : ℂ) • b j) (x : F) : (⟪x, T x⟫_ℂ).re = ∑ j, m j * ‖⟪b j, x⟫_ℂ‖ ^ 2 := by
  rw [← b.sum_inner_mul_inner x (T x), Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ⟪b j, T x⟫_ℂ = m j * ⟪b j, x⟫_ℂ := by rw [← hT (b j) x, hb, inner_smul_left, Complex.conj_ofReal]
  have h2 : ⟪x, b j⟫_ℂ * ⟪b j, T x⟫_ℂ = ((m j * ‖⟪b j, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [h1, ← inner_conj_symm x (b j)]
    push_cast
    rw [← Complex.conj_mul']
    ring
  rw [h2, Complex.ofReal_re]

/-- a part of such a list spans a space with as many directions as it has states, and nothing in this space has a part
along the other states -/
private theorem part_of_list {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {N : ℕ}
    (b : OrthonormalBasis (Fin N) ℂ F) (s : Finset (Fin N)) :
    ∃ U : Submodule ℂ F, Module.finrank ℂ U = s.card ∧ ∀ x ∈ U, ∀ j ∉ s, ⟪b j, x⟫_ℂ = 0 := by
  refine ⟨Submodule.span ℂ (Set.range (b ∘ (Subtype.val : s → Fin N))), ?_, fun x hx j hj => ?_⟩
  · rw [finrank_span_eq_card (b.orthonormal.linearIndependent.comp (Subtype.val : s → Fin N) Subtype.val_injective),
      Fintype.card_coe]
  · induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      exact b.orthonormal.2 fun h => hj (h ▸ k.2)
    | zero => exact inner_zero_right _
    | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
    | smul c y _ hy => rw [inner_smul_right, hy, mul_zero]

/-- two parts of a space that together have more directions than the space have a state in common -/
private theorem two_parts_meet {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {U V : Submodule ℂ F} (h : Module.finrank ℂ F < Module.finrank ℂ U + Module.finrank ℂ V) :
    ∃ x ∈ U, x ∈ V ∧ 0 < ‖x‖ ^ 2 := by
  by_contra! none
  refine absurd (Submodule.finrank_add_finrank_le_of_disjoint (Submodule.disjoint_def.2 fun x hU hV => ?_)) h.not_ge
  by_contra hx
  exact absurd (none x hU hV) (not_le.2 (pow_pos (norm_pos_iff.2 hx) 2))

/-- bounds for the expected mass in the space that a part of the list spans -/
private theorem height_between {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {N : ℕ}
    (b : OrthonormalBasis (Fin N) ℂ F) {T : F →ₗ[ℂ] F} (hT : T.IsSymmetric) {m : Fin N → ℝ}
    (hb : ∀ j, T (b j) = (m j : ℂ) • b j) {s : Finset (Fin N)} {x : F} (out : ∀ j ∉ s, ⟪b j, x⟫_ℂ = 0) (r : ℝ) :
    ((∀ j ∈ s, r ≤ m j) → r * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re) ∧
      ((∀ j ∈ s, m j ≤ r) → (⟪x, T x⟫_ℂ).re ≤ r * ‖x‖ ^ 2) := by
  have zero : ∀ j ∉ s, ‖⟪b j, x⟫_ℂ‖ ^ 2 = 0 := fun j hj => by rw [out j hj, norm_zero, zero_pow two_ne_zero]
  rw [height_in_list b hT hb, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
  constructor <;> intro h <;> refine Finset.sum_le_sum fun j _ => ?_ <;> by_cases hj : j ∈ s
  · exact mul_le_mul_of_nonneg_right (h j hj) (sq_nonneg _)
  · rw [zero j hj, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (h j hj) (sq_nonneg _)
  · rw [zero j hj, mul_zero, mul_zero]

/-- **If a ball with finitely many directions gains one more and the expected mass of every old state stays as it was,
the new masses sit in the gaps between the old ones, with one more at each end.** The masses are sorted from the
heaviest to the lightest, and each is counted as often as there are independent states with it. A new mass can also be
equal to an old one. What is proved is more general: `W` is the old part with `n` directions, and `m` directions are
added. Then the old mass with the number `k` is at most as large as the new one with the number `k`, and at least as
large as the new one with the number `k + m`. For `m = 1` this is the first sentence. The masses are those of a
symmetric operator, as quantum theory uses them. Which masses these are is not said here. A.-L. Cauchy proved this (S.
Fisk, arXiv math/0502408). -/
theorem new_masses_sit_between_the_old {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {W : Submodule ℂ E} {n m : ℕ} (hE : Module.finrank ℂ E = n + m)
    (hW : Module.finrank ℂ W = n) {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) {S : W →ₗ[ℂ] W} (hS : S.IsSymmetric)
    (old : ∀ x : W, (⟪(x : E), T x⟫_ℂ).re = (⟪x, S x⟫_ℂ).re) (k : Fin n) :
    hT.eigenvalues hE (k.addNat m) ≤ hS.eigenvalues hW k ∧
      hS.eigenvalues hW k ≤ hT.eigenvalues hE (k.castAdd m) := by
  have hb := hT.apply_eigenvectorBasis hE
  have hc := hS.apply_eigenvectorBasis hW
  have hk := k.isLt
  constructor
  · obtain ⟨U, dU, oU⟩ := part_of_list (hT.eigenvectorBasis hE) (Finset.Iic (k.addNat m))
    obtain ⟨V, dV, oV⟩ := part_of_list (hS.eigenvectorBasis hW) (Finset.Ici k)
    obtain ⟨x, xU, xV, pos⟩ := two_parts_meet (U := U) (V := V.map W.subtype) (by
      rw [Submodule.finrank_map_subtype_eq, dU, dV, hE, Fin.card_Iic, Fin.card_Ici, Fin.val_addNat]
      omega)
    obtain ⟨y, yV, rfl⟩ := Submodule.mem_map.1 xV
    have h1 := (height_between _ hT hb (oU _ xU) _).1 fun j hj => hT.eigenvalues_antitone hE (Finset.mem_Iic.1 hj)
    have h2 := (height_between _ hS hc (oV _ yV) _).2 fun j hj => hS.eigenvalues_antitone hW (Finset.mem_Ici.1 hj)
    rw [← old y] at h2
    exact le_of_mul_le_mul_right (h1.trans h2) pos
  · obtain ⟨U, dU, oU⟩ := part_of_list (hT.eigenvectorBasis hE) (Finset.Ici (k.castAdd m))
    obtain ⟨V, dV, oV⟩ := part_of_list (hS.eigenvectorBasis hW) (Finset.Iic k)
    obtain ⟨x, xU, xV, pos⟩ := two_parts_meet (U := U) (V := V.map W.subtype) (by
      rw [Submodule.finrank_map_subtype_eq, dU, dV, hE, Fin.card_Iic, Fin.card_Ici, Fin.val_castAdd]
      omega)
    obtain ⟨y, yV, rfl⟩ := Submodule.mem_map.1 xV
    have h1 := (height_between _ hT hb (oU _ xU) _).2 fun j hj => hT.eigenvalues_antitone hE (Finset.mem_Ici.1 hj)
    have h2 := (height_between _ hS hc (oV _ yV) _).1 fun j hj => hS.eigenvalues_antitone hW (Finset.mem_Iic.1 hj)
    rw [← old y] at h2
    exact le_of_mul_le_mul_right (h2.trans h1) pos

open MvPolynomial in
/-- **On the surface of the unit ball with `n ≥ 2` directions there is a wave with two zero lines that is zero exactly
at the distance `1 / √n` from the equator.** So when the ball gets more directions, these zeros move to the equator. The
wave is `n x₀ ^ 2 - (x₀ ^ 2 + … )` with the squares of all `n` coordinates in the brackets, and the distance from the
equator is the size of `x₀`. For `n = 2` the surface is a circle, and each of the two lines cuts it in two points. For
`n = 1` the formula gives zero everywhere, so there is no real wave. The statement still holds, because the surface is
then only the two points at the distance `1`. Other waves with the same energy can be zero far away from the equator. -/
theorem zeros_move_to_the_equator (n : ℕ) [NeZero n] : ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous 2 ∧
    ∑ i, pderiv i (pderiv i P) = 0 ∧
      ∀ x : Fin n → ℝ, ∑ i, x i ^ 2 = 1 → (eval (fun i => (x i : ℂ)) P = 0 ↔ |x 0| = 1 / √n) := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  refine ⟨C (n : ℂ) * X 0 ^ 2 - ∑ i, X i ^ 2, ?_, ?_, fun x hx => ?_⟩
  · refine IsHomogeneous.sub ?_ (IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i 2)
    simpa using (isHomogeneous_C (Fin n) (n : ℂ)).mul (isHomogeneous_X_pow (R := ℂ) (0 : Fin n) 2)
  · have twice : ∀ i j : Fin n,
        pderiv i (pderiv i (X j ^ 2 : MvPolynomial (Fin n) ℂ)) = if i = j then C 2 else 0 := by
      intro i j
      rcases eq_or_ne i j with rfl | h
      · rw [pow_two, pderiv_mul, pderiv_X_self, one_mul, mul_one, map_add, pderiv_X_self, ite_eq_left rfl,
          one_add_one_eq_two]
        exact (map_ofNat C 2).symm
      · rw [pow_two, pderiv_mul, pderiv_X_of_ne h.symm, ite_eq_right h, zero_mul, mul_zero, add_zero, map_zero]
    simp only [map_sub, map_sum, pderiv_C_mul, twice, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_ite, mul_zero, Finset.sum_ite_eq']
    rw [← C_mul, nsmul_eq_mul, ← map_natCast C, ← C_mul, sub_self]
  · have value : eval (fun i => (x i : ℂ)) (C (n : ℂ) * X 0 ^ 2 - ∑ i, X i ^ 2) = ((n * x 0 ^ 2 - 1 : ℝ) : ℂ) := by
      rw [← hx]
      simp
    have height : |x 0| = 1 / √n ↔ n * x 0 ^ 2 = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg (x 0)) (by positivity), sq_abs, div_pow, Real.sq_sqrt pos.le, one_pow,
        eq_div_iff pos.ne', mul_comm]
    rw [value, Complex.ofReal_eq_zero, sub_eq_zero, height]

end GrowingBall

/-! ### What the law of change leaves open

Several results above rule out a kind of rule for the masses because it cannot stay right while the numbers of the world
change with the energy. This section shows the other side: what the law of this change does not rule out. All of it is
to first order in the Standard Model, above the masses of all particles, and for neutrinos that have no mass or are
their own antiparticles (`AllNumbersRun`).

A rule can name one energy. There the law allows every list of masses, mixings and strengths
(`any_values_at_one_energy`), and these numbers fix those at the other energies (`one_energy_fixes_the_others`). So the
law can neither support nor exclude such a rule. But it does not say which energy is meant, because it has the same form
at all of them (`the_law_names_no_energy`). The rule has to take this energy from somewhere else.

A rule can also be nearly right at every energy. The ratio of two masses hardly changes if both are light
(`lepton_ratio_is_nearly_steady`). For two quarks of the same charge it is also necessary that the heavy quarks of the
other charge mix with both by nearly the same amount, or hardly at all (`quark_ratio_is_nearly_steady`). With the
numbers of our world, and from the mass of the top quark up to the Planck energy, these two results allow a change of at
most 1.4 parts in ten million for the electron and the muon, 4.3 parts in a million for the up and the charm quark, and
0.06 % for the down and the strange quark. The changes themselves are about 1.3 parts in ten million, 1.5 parts in a
million and 0.02 % (numbers put in by a program, not formalised).

How the proofs go. Equations of this kind have a solution through every starting point, and only one; that is textbook.
The energy does not appear in them. In the ratio of two masses everything that both share drops out. What is left of its
pace is the difference of the squares of the two masses and, for quarks, the difference of their mixings with the quarks
of the other charge, weighted with the squares of the masses of these quarks. The logarithm of the ratio changes at most
by the largest size of this pace times the length of the way.
-/

section WhatTheLawLeavesOpen

open Matrix Filter Topology

/-- **At any one energy the law of change allows every list of numbers, to first order in the Standard Model and if the
neutrinos have no mass or are their own antiparticles: any three different masses for each kind of quark, any mixing,
any masses of the electron, the muon and the tau, any strengths, and any value of the Higgs field's own number.** For
each such list there is a world that has these numbers at the energy `t₀`, and near this energy its numbers change by
the law. So the law by itself can neither support nor exclude a rule for one energy. How far this history goes on is not
said here, because a number may grow beyond all limits at some energy. The numbers `b` say how the strengths change
(`AllNumbersRun`). Textbook. -/
theorem any_values_at_one_energy (b : Fin 3 → ℝ) {u d : Fin 3 → ℝ} (hu : 0 < u 0 ∧ u 0 < u 1 ∧ u 1 < u 2)
    (hd : 0 < d 0 ∧ d 0 < d 1 ∧ d 1 < d 2) {V : Matrix (Fin 3) (Fin 3) ℂ} (hV : V * Vᴴ = 1)
    (y : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ) (t₀ : ℝ) :
    ∃ x : ℝ → AllNumbers, (HasMasses (x t₀) u d V ∧ (x t₀).2 = y) ∧ ∀ᶠ t in 𝓝 t₀, AllNumbersRun b x t := by
  obtain ⟨x₀, e⟩ : ∃ x₀ : AllNumbers, x₀ = (tablePoint (diagonalMasses u) (V * diagonalMasses d), y) := ⟨_, rfl⟩
  obtain ⟨x, h0, ε, hε, hx⟩ :=
    ((allChange_analytic b).contDiff.contDiffAt
      (x := x₀)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  refine ⟨x, ?_, ?_⟩
  · rw [h0, e]
    refine ⟨⟨hu, hd, 1, V, 1, 1, ?_, hV, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
    · rw [conjTranspose_one, one_mul]
    · rw [conjTranspose_one, one_mul]
    · rw [conjTranspose_one, one_mul]
    · rw [conjTranspose_one, one_mul]
    · rw [conjTranspose_one, one_mul, mul_one]
      rfl
    · rw [conjTranspose_one, mul_one]
      rfl
  · filter_upwards [Ioo_mem_nhds (by linarith : t₀ - ε < t₀) (by linarith : t₀ < t₀ + ε)] with t ht
    exact runs_of_change (hx t ht)

/-- **The numbers of a world at one energy fix them at all energies that its history reaches, to first order in the
Standard Model and if the neutrinos have no mass or are their own antiparticles.** Two histories between `t₁` and `t₂`
that agree at one energy agree at all of them. So whoever knows all the numbers at one energy knows them at the others
too. Textbook. -/
theorem one_energy_fixes_the_others {b : Fin 3 → ℝ} {x y : ℝ → AllNumbers} {t₁ t₂ : ℝ}
    (hx : ∀ t ∈ Set.Ioo t₁ t₂, AllNumbersRun b x t) (hy : ∀ t ∈ Set.Ioo t₁ t₂, AllNumbersRun b y t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo t₁ t₂) (h : x t₀ = y t₀) : ∀ t ∈ Set.Ioo t₁ t₂, x t = y t := by
  have near : ∀ t ∈ Set.Ioo t₁ t₂, Set.Ioo t₁ t₂ ∈ 𝓝 t := fun t ht => Ioo_mem_nhds ht.1 ht.2
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {t | t ∈ Set.Ioo t₁ t₂ ∧ x t = y t} := ⟨_, rfl⟩
  have opened : IsOpen S := isOpen_iff_mem_nhds.2 fun t ht => by
    rw [hS] at ht ⊢
    filter_upwards [near t ht.1, same_history (Filter.mem_of_superset (near t ht.1) hx)
      (Filter.mem_of_superset (near t ht.1) hy) ht.2] with s h1 h2
    exact ⟨h1, h2⟩
  have closed : closure S ∩ Set.Ioo t₁ t₂ ⊆ S := fun t ht => by
    rw [hS]
    refine ⟨ht.2, by_contra fun ne => ?_⟩
    have h1 := (change_of_runs (hx t ht.2)).continuousAt.prodMk (change_of_runs (hy t ht.2)).continuousAt
    have h2 := h1.eventually_mem (isClosed_diagonal.isOpen_compl.mem_nhds ne)
    obtain ⟨s, h3, h4⟩ := mem_closure_iff_nhds.1 ht.1 _ h2
    rw [hS] at h4
    exact h3 h4.2
  intro t ht
  have h3 := isPreconnected_Ioo.subset_of_closure_inter_subset opened ⟨t₀, ht₀, by rw [hS]; exact ⟨ht₀, h⟩⟩ closed ht
  rw [hS] at h3
  exact h3.2

/-- **The law of change singles out no energy: if the numbers of a world change by the law, they still do so after all
of them are moved to other energies, each one higher by the same factor, to first order in the Standard Model and if the
neutrinos have no mass or are their own antiparticles.** On the scale of `t`, which is a logarithm, this is a shift by
`c`. So a rule for one named energy has to take this energy from somewhere else. The numbers of the world can give one,
for example the energy at which two of the strengths are equal, and so can something that is not in these equations,
such as gravity. Textbook. -/
theorem the_law_names_no_energy {b : Fin 3 → ℝ} {x : ℝ → AllNumbers} {t c : ℝ} :
    AllNumbersRun b (fun s => x (s + c)) t ↔ AllNumbersRun b x (t + c) := by
  refine ⟨fun h => runs_of_change ?_, fun h => runs_of_change ((change_of_runs h).comp_add_const t c)⟩
  have h1 := change_of_runs h
  have h2 : HasDerivAt (fun s => x (s + c)) (allChange b (x (t + c))) (t + c + -c) := by rwa [add_neg_cancel_right]
  have h3 := h2.comp_add_const (t + c) (-c)
  simpa only [neg_add_cancel_right] using h3

/-- a positive number whose pace stays between `-C` and `C` changes only by a factor that is close to one -/
private theorem factor_near_one {F l : ℝ → ℝ} {C a c : ℝ} (move : ∀ t ∈ Set.uIcc a c, HasDerivAt F (l t * F t) t)
    (pos : ∀ t ∈ Set.uIcc a c, 0 < F t) (slow : ∀ t ∈ Set.uIcc a c, |l t| ≤ C) :
    ∃ r : ℝ, |r| ≤ C * |c - a| ∧ F c = Real.exp r * F a := by
  refine ⟨Real.log (F c) - Real.log (F a), ?_, ?_⟩
  · have h1 := (convex_uIcc a c).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => Real.log (F t)) (f' := l)
      (fun t ht => (((move t ht).log (pos t ht).ne').congr_deriv
        (mul_div_cancel_right₀ _ (pos t ht).ne')).hasDerivWithinAt) (fun t ht => slow t ht) Set.left_mem_uIcc
      Set.right_mem_uIcc
    exact h1
  · rw [Real.exp_sub, Real.exp_log (pos c Set.right_mem_uIcc), Real.exp_log (pos a Set.left_mem_uIcc),
      div_mul_cancel₀ _ (pos a Set.left_mem_uIcc).ne']

/-- **If two of the electron, the muon and the tau are light, the ratio of their masses hardly changes with the energy,
to first order in the Standard Model and if the neutrinos have no mass or are their own antiparticles.** On the way from
`a` to `c` on the scale of `t` it gets the factor `exp r`, and `|r|` is at most `3 / 2 * M ^ 2` times the length of the
way. Here `M` is at least as large as the two masses on the whole way, and the masses are divided by about 174 GeV. For
the electron and the muon this allows a change of at most 1.4 parts in ten million from the mass of the top quark up to
the Planck energy (numbers put in by a program, not formalised). So a rule that sets this ratio to one value can be
nearly right at every energy, although none is exactly right at every energy in a world with roughly our numbers
(`no_rule_sets_a_mass_ratio`). -/
theorem lepton_ratio_is_nearly_steady {b : Fin 3 → ℝ} {x : ℝ → AllNumbers} {a c : ℝ}
    (h : ∀ t ∈ Set.uIcc a c, AllNumbersRun b x t) {i k : Fin 3} {M : ℝ}
    (light : ∀ t ∈ Set.uIcc a c, (0 < (x t).2.1 i ∧ (x t).2.1 i ≤ M) ∧ 0 < (x t).2.1 k ∧ (x t).2.1 k ≤ M) :
    ∃ r : ℝ, |r| ≤ 3 / 2 * M ^ 2 * |c - a| ∧
      (x c).2.1 i / (x c).2.1 k = Real.exp r * ((x a).2.1 i / (x a).2.1 k) := by
  refine factor_near_one (F := fun t => (x t).2.1 i / (x t).2.1 k)
    (l := fun t => 3 / 2 * ((x t).2.1 i ^ 2 - (x t).2.1 k ^ 2))
    (fun t ht => (ratio_moves ((h t ht).leptons i) ((h t ht).leptons k) (light t ht).2.1.ne').congr_deriv ?_)
    (fun t ht => div_pos (light t ht).1.1 (light t ht).2.1) fun t ht => ?_
  · ring
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := light t ht
    have e1 := pow_le_pow_left₀ h1.le h2 2
    have e2 := pow_le_pow_left₀ h3.le h4 2
    have e3 := sq_nonneg ((x t).2.1 i)
    have e4 := sq_nonneg ((x t).2.1 k)
    rw [abs_le]
    constructor <;> nlinarith

/-- the pace of the ratio of the masses of two quarks of one kind: what both share drops out -/
private theorem quark_ratios_move {x : ℝ → AllNumbers} {u d : ℝ → Fin 3 → ℝ} {V : ℝ → Matrix (Fin 3) (Fin 3) ℂ} {t : ℝ}
    (h : ∀ᶠ t in 𝓝 t, AllNumbersRun ![41 / 10, -19 / 6, -7] x t ∧ HasMasses (x t) (u t) (d t) (V t)) (i k : Fin 3) :
    HasDerivAt (fun t => u t i / u t k) (3 / 2 * (u t i ^ 2 - u t k ^ 2 -
        ∑ j, (‖V t i j‖ ^ 2 - ‖V t k j‖ ^ 2) * d t j ^ 2) * (u t i / u t k)) t ∧
      HasDerivAt (fun t => d t i / d t k) (3 / 2 * (d t i ^ 2 - d t k ^ 2 -
        ∑ j, (‖V t j i‖ ^ 2 - ‖V t j k‖ ^ 2) * u t j ^ 2) * (d t i / d t k)) t := by
  obtain ⟨s, h1, turns, e, mix, same⟩ := lifted_history h
  have now := same.self_of_nhds
  have split : ∀ p q m : Fin 3 → ℝ, ∑ j, (p j - q j) * m j = ∑ j, p j * m j - ∑ j, q j * m j := fun p q m => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => sub_mul _ _ _
  have up : ∀ j, HasDerivAt (fun t => u t j) ((3 / 2 * (u t j ^ 2 - ∑ n, ‖V t j n‖ ^ 2 * d t n ^ 2) +
      (s t).upCommon) * u t j) t := fun j => by
    refine ((number_moves h1 0 j).congr_of_eventuallyEq (same.mono fun z hz => by rw [hz.1])).congr_deriv ?_
    change massMove ((s t).2.1 0) (s t).seenByUp (s t).upCommon j = _
    rw [massMove, (seen_diagonal (s t) j).1, mix, ← now.1, ← now.2.1]
  have down : ∀ j, HasDerivAt (fun t => d t j) ((3 / 2 * (d t j ^ 2 - ∑ n, ‖V t n j‖ ^ 2 * u t n ^ 2) +
      (s t).downCommon) * d t j) t := fun j => by
    refine ((number_moves h1 1 j).congr_of_eventuallyEq (same.mono fun z hz => by rw [hz.2.1])).congr_deriv ?_
    change massMove ((s t).2.1 1) (s t).seenByDown (s t).downCommon j = _
    rw [massMove, (seen_diagonal (s t) j).2, mix, ← now.1, ← now.2.1]
  refine ⟨(ratio_moves (up i) (up k) (Rising.pos h.self_of_nhds.2.up k).ne').congr_deriv ?_,
    (ratio_moves (down i) (down k) (Rising.pos h.self_of_nhds.2.down k).ne').congr_deriv ?_⟩
  · rw [split (fun j => ‖V t i j‖ ^ 2) (fun j => ‖V t k j‖ ^ 2) fun j => d t j ^ 2]
    ring
  · rw [split (fun j => ‖V t j i‖ ^ 2) (fun j => ‖V t j k‖ ^ 2) fun j => u t j ^ 2]
    ring

/-- **If two quarks of the same charge are light, and if the heavy quarks of the other charge mix with both by nearly
the same amount or hardly at all, the ratio of their masses hardly changes with the energy, to first order in the
Standard Model and if the neutrinos have no mass or are their own antiparticles.** The first half is about two up-type
quarks, the second about two down-type quarks. Let `C` bound the difference of the squares of the two masses, minus the
squares of the masses of the other kind, each multiplied by the difference of its two mixings. Then the ratio gets a
factor `exp r` on the way from `a` to `c`, and `|r|` is at most `3 / 2 * C` times the length of the way. For the down
and the strange quark this allows a change of at most 0.06 % from the mass of the top quark up to the Planck energy, and
for the up and the charm quark of 4.3 parts in a million (numbers put in by a program, not formalised). For the bottom
and the top quark it says little. -/
theorem quark_ratio_is_nearly_steady {x : ℝ → AllNumbers} {u d : ℝ → Fin 3 → ℝ} {V : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {t₁ t₂ : ℝ}
    (h : ∀ t ∈ Set.Ioo t₁ t₂, AllNumbersRun ![41 / 10, -19 / 6, -7] x t ∧ HasMasses (x t) (u t) (d t) (V t))
    {a c : ℝ} (ha : a ∈ Set.Ioo t₁ t₂) (hc : c ∈ Set.Ioo t₁ t₂) (i k : Fin 3) (C : ℝ) :
    ((∀ t ∈ Set.Ioo t₁ t₂, |u t i ^ 2 - u t k ^ 2 - ∑ j, (‖V t i j‖ ^ 2 - ‖V t k j‖ ^ 2) * d t j ^ 2| ≤ C) →
      ∃ r : ℝ, |r| ≤ 3 / 2 * C * |c - a| ∧ u c i / u c k = Real.exp r * (u a i / u a k)) ∧
    ((∀ t ∈ Set.Ioo t₁ t₂, |d t i ^ 2 - d t k ^ 2 - ∑ j, (‖V t j i‖ ^ 2 - ‖V t j k‖ ^ 2) * u t j ^ 2| ≤ C) →
      ∃ r : ℝ, |r| ≤ 3 / 2 * C * |c - a| ∧ d c i / d c k = Real.exp r * (d a i / d a k)) := by
  have sub : Set.uIcc a c ⊆ Set.Ioo t₁ t₂ := Set.ordConnected_Ioo.uIcc_subset ha hc
  have near := fun t (ht : t ∈ Set.uIcc a c) =>
    quark_ratios_move (Filter.mem_of_superset (Ioo_mem_nhds (sub ht).1 (sub ht).2) h) i k
  have size : ∀ {y : ℝ}, |y| ≤ C → |3 / 2 * y| ≤ 3 / 2 * C := fun hy => by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    exact mul_le_mul_of_nonneg_left hy (by norm_num)
  refine ⟨fun close => factor_near_one (F := fun t => u t i / u t k) (fun t ht => (near t ht).1) (fun t ht => ?_)
    fun t ht => size (close t (sub ht)), fun close => factor_near_one (F := fun t => d t i / d t k)
    (fun t ht => (near t ht).2) (fun t ht => ?_) fun t ht => size (close t (sub ht))⟩
  · exact div_pos (Rising.pos (h t (sub ht)).2.up i) (Rising.pos (h t (sub ht)).2.up k)
  · exact div_pos (Rising.pos (h t (sub ht)).2.down i) (Rising.pos (h t (sub ht)).2.down k)

end WhatTheLawLeavesOpen

end SMAnchor
