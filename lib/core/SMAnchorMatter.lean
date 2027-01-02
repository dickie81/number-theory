/-
# The Standard Model's gauge group: the smallest matter on stacks of branes

Plain statement. This is the second part of the module `SMAnchor`, whose head lists the results. Here the only matter
are strings between stacks of branes. A few plain demands are put on it, such as that light acts on all matter, or that
one Higgs field gives matter its masses, and the question is which sets of stacks meet them with the fewest matter
fields. The demands are taken from our world and were chosen knowing the answer, and no reason is known why nature
should take as few fields as possible. The last part leaves the branes aside and asks in how many dimensions the charges
of quarks and leptons can cancel.

Results that the head of `SMAnchor` does not list:

* **The smallest world** (`smallest_world_iff`, `least_numbers_of_a_world`, `hot_universe_count_iff`): now there may be
  any number of lights, and any number of Higgs fields that all end on one and the same stack. Everything is counted:
  matter fields, force carriers and Higgs components, each kind with a weight above zero of one's own choice, as long as
  a matter field counts no more than a force carrier. With the facts of the section before, which were chosen knowing
  the answer, the smallest world is the Standard Model with three families, one Higgs field and one light, or its mirror
  image. So these two numbers need not be put in. With the weights of a hot gas the least size is `106.75`.
* **In how many dimensions the charges of quarks and leptons cancel** (`from_six_dimensions_only_mirror_matter`,
  `dimensions_where_charges_cancel`, `families_fit_only_four_dimensions`, `hypercharge_alone_wants_four_dimensions`,
  `sizes_of_charge_in_many_dimensions`): in a world with an even number of dimensions let there be any numbers of
  left-handed and right-handed copies of the five kinds of particles of one family, with the charges of our world. If no
  further fields help, the charges cancel in four dimensions exactly if the number of left-handed copies minus the
  number of right-handed ones is the same for all five kinds, which means whole families or their mirror images, and
  from six dimensions on only if all matter that feels one of the forces is its own mirror image. In two dimensions
  there are other mixtures, but no whole families. So of all even numbers only four has room for whole families. That
  our world has four dimensions was known beforehand, and the charges are put in. Besides, for one force of the kind of
  hypercharge together with gravity, charged matter in `4 k` dimensions that is not its own mirror image needs charges
  of at least `k + 2` different sizes.
-/
import SMAnchor

namespace SMAnchor

/-! ### The smallest set of stacks with lasting matter and light

In this section no number of our world is put in, and the setting is simpler than in the last ones. There is no point,
no mirror and no closing rule, only stacks of branes and strings between them. Only the second example in
`light_alone_keeps_matter_massless` also closes up exactly. There may be any finite number of places. On the place `i`
lie `n i` branes, or none, and `m i j` strings run from `i` to `j`, where a negative number stands for strings from `j`
to `i`. Only net numbers are given, because strings that run both ways could form pairs and get a mass. A string between
two stacks has one end on a brane of each, so it stands for `n i * n j` matter fields. This is all the matter there is.

How small can such a set be if some matter still has to stay massless (`StaysMassless`)? First ask this for the forces
`SU(n i)` of the stacks, and let these have no anomaly. Then some matter has to stay massless exactly if strings run
between a stack of at least three branes and another stack of at least two (`matter_lasts_iff`). Three is the smallest
number of branes whose charges under `SU(n)` are not the same after a change of sign, and two is the smallest number for
which this force exists. So at least six branes are needed, and with six they are stacks of three, two and one
(`six_branes_with_lasting_matter_iff`).

Now let there also be light: a force that gives every stack a charge, acts on some of the strings and has no anomaly,
neither by itself nor together with the other forces (`LastsWithLight`). Then at least seven branes are needed, and with
seven they are stacks of three, two, one and one (`seven_branes_with_light`). If the forces of our world came from
stacks of branes, a stack of three would fit the strong force and a stack of two the weak force, and hypercharge would
be one mixture of the charges of all stacks. Nothing says that nature is like this. Of the sets with seven branes, those
with the fewest matter fields carry exactly one family of the Standard Model or its mirror image, with all hypercharges
(`one_family_is_the_smallest_iff`, `strings_of_families_with_light`). The same sets come first if the force carriers,
`n²` for a stack of `n` branes, are counted in place of the branes (`one_family_has_the_fewest_carriers_iff`). And
whatever is built from these strings and feels neither the strong nor the weak force has a whole multiple of the
positron's charge (`families_with_light_are_locked`).

The branes need not be counted if light has to act on all matter (`LightActsOnAll`), as hypercharge does in a family
without a right-handed neutrino. Then at least fifteen matter fields are needed, and the sets with fifteen are exactly
those whose matter is one family or its mirror image (`one_family_is_the_smallest_matter_iff`). Nothing is counted there
but the matter fields. The charges come from number theory. The anomaly of light by itself becomes an equation between
three cubes, and by Fermat's last theorem for cubes one of them is zero. N. Lohitsiri and D. Tong found this for one
family that is put in (SciPost Phys. 8 (2020), 009), see also `hypercharge_unique_rat`. This step needs number theory
only because it is not asked that light has no anomaly together with gravity. If that is asked as well, as is usual,
simple algebra gives the same charges (by hand). Without light at least fourteen fields are needed
(`lasting_matter_needs_fourteen_fields`).

This does not explain our world. The rules have choices, and they were put together after the answer was known. In the
first rule the branes are counted before the matter fields. The other way round a set with eight branes and fourteen
fields comes before one family (`fourteen_fields_on_eight_branes`). The second rule shuts this set out because light
does not act on all of its matter. But this demand is a choice too, and the light that we see does not act on neutrinos.
In both rules light does not count among the forces that keep matter massless. If it did, three single branes would be
enough (`light_alone_keeps_matter_massless`). And in both rules strings between different stacks are the only matter.
With a mirror there can also be strings from a stack to its own image and to those of other stacks. Then the first rule
needs only four branes, three on one stack and one alone (by hand, not formalised). The second rule stands. If light
acts on all matter, one family or its mirror image is the smallest, whatever the other forces and the kinds of matter
are, as long as no second force of the kind of light counts among those that keep matter massless (by hand, not
formalised). But our world has three families and a Higgs field, and the smallest sets have one family and no Higgs
field. Any number of families meets the same demands (`families_with_light_pass`), and more than one is just not the
smallest.

If the forces of the Standard Model are put in, much of this is known. The smallest matter on which all of them act,
with no anomaly and no mass term, then has fourteen fields, and hypercharge does not act on its left-handed quarks (C.
D. Froggatt, D. J. Smith and H. B. Nielsen, arXiv hep-ph/9605251, appendix A.3; see `weyl_ge_fourteen`). If Witten's
`SU(2)` anomaly is left aside, twelve are enough (J. Herms and M. Ruhdorfer, arXiv 2408.11089, p. 3). P. H. Frampton and
R. N. Mohapatra put in the strong force and hypercharge, ask among other things that no field has the hypercharge zero,
and find fifteen as the smallest number (arXiv hep-ph/9312230). Here the forces are not put in, but it is put in that
matter consists of strings between stacks. The arrangement of three, two and one branes is in print as well, for branes
at a singular point (K. Intriligator and N. Seiberg, arXiv hep-th/0512347, pp. 3 and 4). -/

section LastingMatter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The charges of a string from the brane `x.1` of the stack `i` to the brane `x.2` of the stack `j` under the forces
`SU(n k)` of all stacks `k`, each written as in `stackCharge`. The string has the number `-1` at its start and `1` at
its end. -/
def stringOn (n : ι → ℕ) (i j : ι) (x : Fin (n i) × Fin (n j)) : ∀ k, Fin (n k) → ℤ := fun k =>
  stackCharge (n k) ((Pi.single j (Pi.single x.2 1) - Pi.single i (Pi.single x.1 1) : ∀ k, Fin (n k) → ℤ) k)

/-- The charges of all strings between the stacks under the forces `SU(n k)`, with one entry for each matter field. If
`a i j` is positive, so many strings run from every brane of `i` to every brane of `j`. If it is negative, they run from
`j` to `i` and are counted there. -/
def stringsOnStacks (a : ι → ι → ℤ) (n : ι → ℕ) : Multiset (∀ k, Fin (n k) → ℤ) :=
  ∑ i, ∑ j, (a i j).toNat • (Finset.univ : Finset (Fin (n i) × Fin (n j))).val.map (stringOn n i j)

/-- A list over all elements of a finite type can be written over another type of the same size. -/
private theorem map_univ_equiv {α β γ : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → γ) :
    (Finset.univ : Finset α).val.map (fun x => f (e x)) = (Finset.univ : Finset β).val.map f := by
  rw [← Finset.map_univ_equiv e, Finset.map_val, Multiset.map_map]
  rfl

omit [Fintype ι] in
/-- A string that runs the other way has the opposite charges. -/
private theorem stringOn_neg (n : ι → ℕ) (i j : ι) (x : Fin (n i) × Fin (n j)) :
    -stringOn n i j x = stringOn n j i x.swap := by
  funext k y
  simp only [stringOn, stackCharge, Pi.neg_apply, Pi.sub_apply, Prod.fst_swap, Prod.snd_swap, Finset.sum_sub_distrib]
  ring

omit [Fintype ι] in
/-- The charges of a string on the stack where it ends, on the stack where it starts, and on all others. -/
private theorem stringOn_at {n : ι → ℕ} {i j : ι} (hij : i ≠ j) (x : Fin (n i) × Fin (n j)) :
    stringOn n i j x j = stackCharge (n j) (Pi.single x.2 1) ∧
      stringOn n i j x i = -stackCharge (n i) (Pi.single x.1 1) ∧
        ∀ k, k ≠ i → k ≠ j → stringOn n i j x k = 0 := by
  refine ⟨?_, ?_, fun k hi hj => ?_⟩
  · funext y
    simp [stringOn, stackCharge, Pi.single_eq_of_ne hij.symm]
  · funext y
    simp only [stringOn, stackCharge, Pi.neg_apply, Pi.sub_apply, Pi.single_eq_of_ne hij, Pi.single_eq_same,
      Pi.zero_apply, zero_sub, Finset.sum_neg_distrib]
    ring
  · funext y
    simp [stringOn, stackCharge, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj]

/-- The sums of the cubes and of the squares of the charges of one brane. -/
private theorem charge_sums {n : ℕ} (x : Fin n) :
    ∑ y, stackCharge n (Pi.single x 1) y ^ 3 = (n : ℤ) * (n - 1) * (n - 2) ∧
      ∑ y, stackCharge n (Pi.single x 1) y ^ 2 = (n : ℤ) * (n - 1) := by
  have h1 : ∀ y, stackCharge n (Pi.single x 1) y = n * (Pi.single x 1 : Fin n → ℤ) y - 1 := fun y => by
    simp [stackCharge]
  have h2 : ∀ y, stackCharge n (Pi.single x 1) y ^ 3 = (((n : ℤ) - 1) ^ 3 + 1) * (Pi.single x 1 : Fin n → ℤ) y - 1 :=
    fun y => by
      rw [h1]
      rcases eq_or_ne y x with rfl | h
      · rw [Pi.single_eq_same]
        ring
      · rw [Pi.single_eq_of_ne h]
        ring
  have h3 : ∀ y, stackCharge n (Pi.single x 1) y ^ 2 = (((n : ℤ) - 1) ^ 2 - 1) * (Pi.single x 1 : Fin n → ℤ) y + 1 :=
    fun y => by
      rw [h1]
      rcases eq_or_ne y x with rfl | h
      · rw [Pi.single_eq_same]
        ring
      · rw [Pi.single_eq_of_ne h]
        ring
  constructor
  · simp_rw [h2]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_pi_single' x (1 : ℤ) Finset.univ]
    simp
    ring
  · simp_rw [h3]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_pi_single' x (1 : ℤ) Finset.univ]
    simp
    ring

/-- On a stack of at most two branes the opposite of a brane has the charges of the other brane. -/
private theorem flip_two {n : ℕ} (hn : n ≤ 2) (x : Fin n) :
    stackCharge n (Pi.single x.rev 1) = -stackCharge n (Pi.single x 1) := by
  interval_cases n
  · exact x.elim0
  · revert x
    decide
  · revert x
    decide

/-- The list of the opposite charges is that of the strings run the other way. -/
private theorem strings_neg (a : ι → ι → ℤ) (n : ι → ℕ) :
    (stringsOnStacks a n).map (fun w => -w) =
      ∑ i, ∑ j, (a j i).toNat • (Finset.univ : Finset (Fin (n i) × Fin (n j))).val.map (stringOn n i j) := by
  have h : ∀ (s : Finset ι) (f : ι → Multiset (∀ k, Fin (n k) → ℤ)), (∑ i ∈ s, f i).map (fun w => -w) =
      ∑ i ∈ s, (f i).map (fun w => -w) := fun s f =>
    map_sum (Multiset.mapAddMonoidHom fun w : (∀ k, Fin (n k) → ℤ) => -w) f s
  rw [stringsOnStacks, h]
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Multiset.map_nsmul, Multiset.map_map]
  congr 1
  rw [← map_univ_equiv (Equiv.prodComm (Fin (n i)) (Fin (n j)))]
  exact Multiset.map_congr rfl fun x _ => stringOn_neg n i j x

/-- If the list of charges is the same after a change of sign, no strings run between a stack of at least three branes
and another of at least two. The test adds up the cubes of the charges on `i` times the squares of those on `j`. -/
private theorem no_arrow_of_symmetric {a : ι → ι → ℤ} {n : ι → ℕ} (ha : ∀ i j, a j i = -a i j)
    (h : (stringsOnStacks a n).map (fun w => -w) = stringsOnStacks a n) {i j : ι} (hi : 3 ≤ n i) (hj : 2 ≤ n j) :
    a i j = 0 := by
  rcases eq_or_ne i j with rfl | hij
  · have := ha i i
    omega
  obtain ⟨F, hF⟩ : ∃ F : (∀ k, Fin (n k) → ℤ) → ℤ, F = fun w => (∑ y, w i y ^ 3) * ∑ y, w j y ^ 2 := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Multiset (∀ k, Fin (n k) → ℤ) →+ ℤ, ∀ W, Φ W = (W.map F).sum :=
    ⟨Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom F), fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (n i * n j : ℕ) * ((n i : ℤ) * (n i - 1) * (n i - 2) * (n j * (n j - 1))) := ⟨_, rfl⟩
  have odd : ∀ w, F (-w) = -F w := fun w => by
    have h3 : ∀ y : ℤ, (-y) ^ 3 = -(y ^ 3) := fun y => by ring
    simp only [hF, Pi.neg_apply, h3, neg_sq, Finset.sum_neg_distrib, neg_mul]
  have zero : Φ (stringsOnStacks a n) = 0 := by
    have h1 : Φ ((stringsOnStacks a n).map fun w => -w) = -Φ (stringsOnStacks a n) := by
      rw [hΦ, hΦ, Multiset.map_map, ← Multiset.sum_map_neg]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun w _ => odd w)
    rw [h] at h1
    omega
  have value : ∀ k l, Φ ((a k l).toNat • (Finset.univ : Finset (Fin (n k) × Fin (n l))).val.map (stringOn n k l)) =
      (if k = i then if l = j then -(((a i j).toNat : ℤ) * c) else 0 else 0) +
        if k = j then if l = i then ((a j i).toNat : ℤ) * c else 0 else 0 := fun k l => by
    rw [map_nsmul, hΦ, Multiset.map_map]
    change _ • ∑ x, F (stringOn n k l x) = _
    rcases eq_or_ne k l with rfl | hkl
    · have h0 : a k k = 0 := by
        have := ha k k
        omega
      rw [h0]
      rcases eq_or_ne k i with rfl | hki
      · simp [hij]
      · simp [hki]
    · by_cases h1 : k = i ∧ l = j
      · obtain ⟨rfl, rfl⟩ := h1
        have h2 : ∀ x, F (stringOn n k l x) = -((n k : ℤ) * (n k - 1) * (n k - 2) * (n l * (n l - 1))) := fun x => by
          obtain ⟨e1, e2, -⟩ := stringOn_at hkl x
          simp only [hF, e1, e2, Pi.neg_apply]
          rw [← (charge_sums x.1).1, ← (charge_sums x.2).2, ← neg_mul, ← Finset.sum_neg_distrib]
          congr 1
          exact Finset.sum_congr rfl fun y _ => by ring
        simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ite_true, hkl,
          ite_false,
          add_zero, nsmul_eq_mul]
        rw [hc]
        ring
      · by_cases h3 : k = j ∧ l = i
        · obtain ⟨rfl, rfl⟩ := h3
          have h2 : ∀ x, F (stringOn n k l x) = (n l : ℤ) * (n l - 1) * (n l - 2) * (n k * (n k - 1)) := fun x => by
            obtain ⟨e1, e2, -⟩ := stringOn_at hkl x
            simp only [hF, e1, e2, Pi.neg_apply, neg_sq]
            rw [(charge_sums x.2).1, (charge_sums x.1).2]
          simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ite_true, hkl,
            ite_false, zero_add, nsmul_eq_mul]
          rw [hc]
          push_cast
          ring
        · have h2 : ∀ x, F (stringOn n k l x) = 0 := fun x => by
            obtain ⟨-, -, e3⟩ := stringOn_at hkl x
            simp only [hF]
            by_cases h4 : i = k ∨ i = l
            · have h5 : j ≠ k ∧ j ≠ l := by
                rcases h4 with rfl | rfl
                · exact ⟨hij.symm, fun h6 => h1 ⟨rfl, h6.symm⟩⟩
                · exact ⟨fun h6 => h3 ⟨h6.symm, rfl⟩, hij.symm⟩
              rw [e3 j h5.1 h5.2]
              simp
            · push Not at h4
              rw [e3 i h4.1 h4.2]
              simp
          have h4 : ¬(k = i ∧ l = j) := h1
          rw [Finset.sum_eq_zero fun x _ => h2 x, smul_zero, ← ite_and, ← ite_and, ite_eq_right h1, ite_eq_right h3,
            add_zero]
  have total : Φ (stringsOnStacks a n) = -(a i j * c) := by
    rw [stringsOnStacks, map_sum]
    simp_rw [map_sum, value, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h5 : ((a i j).toNat : ℤ) - (a j i).toNat = a i j := by
      rw [ha i j]
      omega
    linear_combination -c * h5
  have hc0 : 0 < c := by
    rw [hc]
    have h6 : (3 : ℤ) ≤ n i := by exact_mod_cast hi
    have h7 : (2 : ℤ) ≤ n j := by exact_mod_cast hj
    have h8 : (0 : ℤ) < (n i * n j : ℕ) := by
      push_cast
      nlinarith
    have h9 : 0 < (n i : ℤ) * (n i - 1) * (n i - 2) := by
      apply mul_pos (mul_pos _ _) <;> linarith
    have h10 : 0 < (n j : ℤ) * (n j - 1) := by apply mul_pos <;> linarith
    exact mul_pos h8 (mul_pos h9 h10)
  have h11 : a i j * c = 0 := by linarith
  exact (mul_eq_zero.1 h11).resolve_right hc0.ne'

omit [Fintype ι] in
/-- One arrow between two stacks of at most two branes has the same weights in both directions. -/
private theorem small_arrow {n : ι → ℕ} {i j : ι} (hij : i ≠ j) (hi : n i ≤ 2) (hj : n j ≤ 2) :
    (Finset.univ : Finset (Fin (n i) × Fin (n j))).val.map (stringOn n i j) =
      (Finset.univ : Finset (Fin (n j) × Fin (n i))).val.map (stringOn n j i) := by
  rw [← map_univ_equiv ((Equiv.prodComm (Fin (n i)) (Fin (n j))).trans (Equiv.prodCongr Fin.revPerm Fin.revPerm))]
  refine Multiset.map_congr rfl fun x _ => ?_
  obtain ⟨e1, e2, e3⟩ := stringOn_at hij x
  obtain ⟨f1, f2, f3⟩ := stringOn_at hij.symm (x.2.rev, x.1.rev)
  change stringOn n i j x = stringOn n j i (x.2.rev, x.1.rev)
  funext k
  by_cases h1 : k = i
  · subst h1
    rw [e2, f1, flip_two hi]
  · by_cases h2 : k = j
    · subst h2
      rw [e1, f2, flip_two hj, neg_neg]
    · rw [e3 k h1 h2, f3 k h2 h1]

/-- The weights of one string that ends on the stack `i` (`s = 1`) or starts there (`s = -1`), without its other end. -/
private def oneEnd (n : ι → ℕ) (s : ℤ) (i : ι) (x : Fin (n i)) : ∀ k, Fin (n k) → ℤ :=
  Pi.single i (s • stackCharge (n i) (Pi.single x 1))

omit [Fintype ι] in
/-- One arrow between a stack and a stack of at most one brane. -/
private theorem arrow_to_single {n : ι → ℕ} {i j : ι} (hij : i ≠ j) (hj : n j ≤ 1) :
    (Finset.univ : Finset (Fin (n i) × Fin (n j))).val.map (stringOn n i j) =
        n j • (Finset.univ : Finset (Fin (n i))).val.map (oneEnd n (-1) i) ∧
      (Finset.univ : Finset (Fin (n j) × Fin (n i))).val.map (stringOn n j i) =
        n j • (Finset.univ : Finset (Fin (n i))).val.map (oneEnd n 1 i) := by
  have zero : ∀ y : Fin (n j), stackCharge (n j) (Pi.single y 1) = 0 := by
    clear * - hj
    revert hj
    generalize n j = m
    intro hj
    interval_cases m
    · exact fun y => y.elim0
    · decide
  suffices goal : ∀ m : ℕ, m = n j → (Finset.univ : Finset (Fin (n i) × Fin (n j))).val.map (stringOn n i j) =
        m • (Finset.univ : Finset (Fin (n i))).val.map (oneEnd n (-1) i) ∧
      (Finset.univ : Finset (Fin (n j) × Fin (n i))).val.map (stringOn n j i) =
        m • (Finset.univ : Finset (Fin (n i))).val.map (oneEnd n 1 i) from goal _ rfl
  intro m hm
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · have : IsEmpty (Fin (n j)) := by
      rw [← hm]
      infer_instance
    rw [zero_smul, zero_smul]
    constructor <;> simp [Finset.univ_eq_empty]
  · have hu : Unique (Fin (n j)) := by
      rw [← hm]
      infer_instance
    rw [one_smul, one_smul]
    constructor
    · rw [← map_univ_equiv (Equiv.prodUnique (Fin (n i)) (Fin (n j)))]
      refine Multiset.map_congr rfl fun x _ => ?_
      obtain ⟨e1, e2, e3⟩ := stringOn_at hij x
      funext k
      by_cases h2 : k = i
      · subst h2
        simp [oneEnd, e2]
      · by_cases h3 : k = j
        · subst h3
          rw [e1, zero, oneEnd, Pi.single_eq_of_ne h2]
        · rw [e3 k h2 h3, oneEnd, Pi.single_eq_of_ne h2]
    · rw [← map_univ_equiv (Equiv.uniqueProd (Fin (n i)) (Fin (n j)))]
      refine Multiset.map_congr rfl fun x _ => ?_
      obtain ⟨e1, e2, e3⟩ := stringOn_at hij.symm x
      funext k
      by_cases h2 : k = i
      · subst h2
        simp [oneEnd, e1]
      · by_cases h3 : k = j
        · subst h3
          rw [e2, zero, oneEnd, Pi.single_eq_of_ne h2, neg_zero]
        · rw [e3 k h3 h2, oneEnd, Pi.single_eq_of_ne h2]

/-- If no strings run between a stack of at least three branes and another of at least two, the list of charges is the
same after a change of sign. -/
private theorem symmetric_of_no_arrow {a : ι → ι → ℤ} {n : ι → ℕ} (ha : ∀ i j, a j i = -a i j)
    (hb : ∀ i, 3 ≤ n i → ∑ j, a i j * n j = 0) (h : ∀ i j, 3 ≤ n i → 2 ≤ n j → a i j = 0) :
    (stringsOnStacks a n).map (fun w => -w) = stringsOnStacks a n := by
  classical
  rw [strings_neg, stringsOnStacks]
  ext w
  obtain ⟨c, hc⟩ : ∃ c : ι → ι → ℤ, ∀ i j, c i j =
      (Multiset.count w ((Finset.univ : Finset (Fin (n i) × Fin (n j))).val.map (stringOn n i j)) : ℤ) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ι → ℤ, ∀ i, g i = if 3 ≤ n i then
      (Multiset.count w ((Finset.univ : Finset (Fin (n i))).val.map (oneEnd n (-1) i)) : ℤ) -
        Multiset.count w ((Finset.univ : Finset (Fin (n i))).val.map (oneEnd n 1 i)) else 0 := ⟨_, fun _ => rfl⟩
  have step : ∀ i j, a i j * (c i j - c j i) = g i * (a i j * n j) - g j * (a i j * n i) := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · ring
    by_cases hi : 3 ≤ n i
    · by_cases hj : 2 ≤ n j
      · rw [h i j hi hj]
        ring
      · obtain ⟨e1, e2⟩ := arrow_to_single hij (by omega : n j ≤ 1)
        have h3 : g j = 0 := by rw [hg, ite_eq_right (by omega)]
        rw [hc, hc, e1, e2, h3, hg, ite_eq_left hi, Multiset.count_nsmul, Multiset.count_nsmul]
        push_cast
        ring
    · have h3 : g i = 0 := by rw [hg, ite_eq_right hi]
      by_cases hj : 3 ≤ n j
      · by_cases hi2 : 2 ≤ n i
        · have := h j i hj hi2
          have h4 : a i j = 0 := by rw [ha j i, this, neg_zero]
          rw [h4]
          ring
        · obtain ⟨e1, e2⟩ := arrow_to_single hij.symm (by omega : n i ≤ 1)
          rw [hc, hc, e1, e2, h3, hg, ite_eq_left hj, Multiset.count_nsmul, Multiset.count_nsmul]
          push_cast
          ring
      · have h4 : g j = 0 := by rw [hg, ite_eq_right hj]
        rw [hc, hc, small_arrow hij (by omega) (by omega), h3, h4]
        ring
  have swap : ∑ i, ∑ j, a i j * c j i = -∑ i, ∑ j, a i j * c i j := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ha i j]
    ring
  have left : ∑ i, ∑ j, g i * (a i j * n j) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.mul_sum]
    by_cases hi : 3 ≤ n i
    · rw [hb i hi, mul_zero]
    · rw [hg, ite_eq_right hi, zero_mul]
  have right : ∑ i, ∑ j, g j * (a i j * n i) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.mul_sum]
    by_cases hi : 3 ≤ n i
    · have : ∑ j, a j i * n j = -∑ j, a i j * n j := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ha i j]
        ring
      rw [this, hb i hi, neg_zero, mul_zero]
    · rw [hg, ite_eq_right hi, zero_mul]
  have total : ∑ i, ∑ j, a i j * c i j = 0 := by
    have h1 : ∑ i, ∑ j, a i j * (c i j - c j i) = 0 := by
      simp_rw [step, Finset.sum_sub_distrib]
      rw [left, right, sub_zero]
    simp_rw [mul_sub, Finset.sum_sub_distrib] at h1
    rw [swap] at h1
    omega
  have hcount : ∀ b : ι → ι → ℤ, (Multiset.count w (∑ i, ∑ j,
      (b i j).toNat • (Finset.univ : Finset (Fin (n i) × Fin (n j))).val.map (stringOn n i j)) : ℤ) =
        ∑ i, ∑ j, ((b i j).toNat : ℤ) * c i j := fun b => by
    simp_rw [Multiset.count_sum', Multiset.count_nsmul]
    push_cast
    simp_rw [hc]
  have key : (Multiset.count w (∑ i, ∑ j,
      (a j i).toNat • (Finset.univ : Finset (Fin (n i) × Fin (n j))).val.map (stringOn n i j)) : ℤ) =
        Multiset.count w (∑ i, ∑ j,
          (a i j).toNat • (Finset.univ : Finset (Fin (n i) × Fin (n j))).val.map (stringOn n i j)) := by
    rw [hcount a, hcount fun i j => a j i, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← total]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h5 : ((a i j).toNat : ℤ) - (a j i).toNat = a i j := by
      rw [ha i j]
      omega
    linear_combination c i j * h5
  exact_mod_cast key

/-- **Let strings between stacks of branes be all the matter, and let as many of them end as start on every stack of
three or more branes. Then the forces `SU(n)` of the stacks keep some matter massless exactly if strings run between a
stack of at least three branes and another stack of at least two.** The numbers of strings are net numbers. That as many
end as start on a stack of three or more branes says that its force has no anomaly. Such a string feels two forces at
once, and one of them tells a brane from its opposite. Strings from a large stack to single branes alone balance, so
they can form pairs, and for two branes the charges are the same after a change of sign. Forces like light are not
considered here. That all matter can get a mass if there are no such strings is not claimed, only that the charges do
not forbid it (`StaysMassless`). -/
theorem matter_lasts_iff {a : ι → ι → ℤ} {n : ι → ℕ} (ha : ∀ i j, a j i = -a i j)
    (hb : ∀ i, 3 ≤ n i → ∑ j, a i j * n j = 0) :
    StaysMassless (stringsOnStacks a n) ↔ ∃ i j, 3 ≤ n i ∧ 2 ≤ n j ∧ a i j ≠ 0 := by
  constructor
  · intro h
    by_contra h1
    push Not at h1
    exact h (symmetric_of_no_arrow ha hb h1)
  · rintro ⟨i, j, hi, hj, hij⟩ h
    exact hij (no_arrow_of_symmetric ha h hi hj)

/-- A sum over all places, split into three of them and the rest. -/
private theorem sum_on_three {M : Type*} [AddCommMonoid M] {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : ι → M) : ∑ l, f l = f i + f j + f k + ∑ l ∈ Finset.univ \ {i, j, k}, f l := by
  rw [← Finset.sum_sdiff (Finset.subset_univ {i, j, k}), add_comm, Finset.sum_insert (by simp [hij, hik]),
    Finset.sum_pair hjk]
  simp only [add_assoc]

/-- A stack of at least three branes with strings to another stack has strings to a third one as well. -/
private theorem third_stack {a : ι → ι → ℤ} {n : ι → ℕ} (ha : ∀ i j, a j i = -a i j)
    (hb : ∀ i, 3 ≤ n i → ∑ j, a i j * n j = 0) {i j : ι} (hi : 3 ≤ n i) (hj : 2 ≤ n j) (hij : a i j ≠ 0) :
    ∃ k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ 1 ≤ n k := by
  have self : ∀ l, a l l = 0 := fun l => by
    have := ha l l
    omega
  have hne : i ≠ j := fun h => hij (h ▸ self i)
  obtain ⟨k, hkj, hk⟩ : ∃ k, k ≠ j ∧ a i k * n k ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := hb i hi
    rw [Finset.sum_eq_single j (fun k _ hkj => h k hkj) (fun h2 => absurd (Finset.mem_univ j) h2)] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact hij h2
    · have : n j = 0 := by exact_mod_cast h2
      omega
  refine ⟨k, hne, fun h => hk (by rw [← h, self, zero_mul]), hkj.symm, Nat.one_le_iff_ne_zero.2 fun h => hk ?_⟩
  rw [h, Nat.cast_zero, mul_zero]

/-- **Let strings between stacks of branes be all the matter, and let as many of them end as start on every stack of
three or more branes. If the forces `SU(n)` of the stacks keep some matter massless, there are at least six branes, and
with six they are stacks of three, two and one. If `K` strings then run from the stack of three to that of two, `2 K`
run from the single brane to the stack of three.** Every set of this form with `K` other than zero is one. How many
strings run between the stack of two and the single brane is left open. The arrangement is in print, with these numbers
for `K = 1` (K. Intriligator and N. Seiberg, arXiv hep-th/0512347, pp. 3 and 4). There is no light yet. -/
theorem six_branes_with_lasting_matter_iff {a : ι → ι → ℤ} {n : ι → ℕ} (ha : ∀ i j, a j i = -a i j)
    (hb : ∀ i, 3 ≤ n i → ∑ j, a i j * n j = 0) :
    (StaysMassless (stringsOnStacks a n) → 6 ≤ ∑ i, n i) ∧
      (StaysMassless (stringsOnStacks a n) ∧ ∑ i, n i = 6 ↔
        ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (n i = 3 ∧ n j = 2 ∧ n k = 1 ∧ ∀ l, l ≠ i → l ≠ j → l ≠ k → n l = 0) ∧
          a i j ≠ 0 ∧ a k i = 2 * a i j) := by
  have self : ∀ l, a l l = 0 := fun l => by
    have := ha l l
    omega
  rw [matter_lasts_iff ha hb]
  constructor
  · rintro ⟨i, j, hi, hj, hij⟩
    obtain ⟨k, h1, h2, h3, h4⟩ := third_stack ha hb hi hj hij
    rw [sum_on_three h1 h2 h3]
    omega
  · constructor
    · rintro ⟨⟨i, j, hi, hj, hij⟩, h6⟩
      obtain ⟨k, h1, h2, h3, h4⟩ := third_stack ha hb hi hj hij
      rw [sum_on_three h1 h2 h3] at h6
      have rest : ∑ l ∈ Finset.univ \ {i, j, k}, n l = 0 := by omega
      have h0 : ∀ l, l ≠ i → l ≠ j → l ≠ k → n l = 0 := fun l e1 e2 e3 =>
        Finset.sum_eq_zero_iff.1 rest l (by simp [e1, e2, e3])
      have ei : n i = 3 := by omega
      have ej : n j = 2 := by omega
      have ek : n k = 1 := by omega
      refine ⟨i, j, k, h1, h2, h3, ⟨ei, ej, ek, h0⟩, hij, ?_⟩
      have h5 := hb i hi
      rw [sum_on_three h1 h2 h3, Finset.sum_eq_zero, self, ej, ek] at h5
      · have := ha i k
        push_cast at h5
        linarith
      · intro l hl
        have hl' : l ≠ i ∧ l ≠ j ∧ l ≠ k := by simpa using hl
        rw [h0 l hl'.1 hl'.2.1 hl'.2.2, Nat.cast_zero, mul_zero]
    · rintro ⟨i, j, k, h1, h2, h3, ⟨ei, ej, ek, h0⟩, hij, -⟩
      refine ⟨⟨i, j, ei.ge, ej.ge, hij⟩, ?_⟩
      have h5 : ∑ l ∈ Finset.univ \ {i, j, k}, n l = 0 := Finset.sum_eq_zero fun l hl => by
        have hl' : l ≠ i ∧ l ≠ j ∧ l ≠ k := by simpa using hl
        exact h0 l hl'.1 hl'.2.1 hl'.2.2
      rw [sum_on_three h1 h2 h3, ei, ej, ek, h5]

/-- Stacks with lasting matter and light. The stack `i` has `n i` branes, or none, and `m i j` strings run from `i` to
`j`. Light gives the branes of the stack `i` the charge `l i`, and a string from `i` to `j` has the charge `l j - l i`.
The forces here are the `SU(n i)` and this one light. None of them has an anomaly, light acts on some matter, and the
forces `SU(n i)` alone keep some matter massless. Every stack has one more force of the kind of light. Nothing is asked
of these. They may have an anomaly, and then they are heavy (textbook). Light can be any force of this kind. In the
smallest sets it turns out to be hypercharge, up to its unit. It is not the light that we see, which is left over after
the Higgs field has broken the weak force. That light has no anomaly together with gravity is not asked. In the smallest
sets this holds by itself, because the hypercharges of a family add up to zero. -/
structure LastsWithLight (m : ι → ι → ℤ) (n : ι → ℕ) (l : ι → ℤ) : Prop where
  /-- Strings from `j` to `i` are counted as strings from `i` to `j` with a minus sign. -/
  turned : ∀ i j, m j i = -m i j
  /-- On every stack of three or more branes as many strings end as start, so its force `SU(n i)` has no anomaly. -/
  no_anomaly : ∀ i, 3 ≤ n i → ∑ j, m i j * n j = 0
  /-- On every stack of two branes the number of doublets is even (Witten's `SU(2)` anomaly). -/
  even_doublets : ∀ i, n i = 2 → (2 : ℤ) ∣ ∑ j, m i j * n j
  /-- Light has no anomaly together with the force `SU(n i)` of a stack. -/
  mixed : ∀ i, 2 ≤ n i → ∑ j, m i j * n j * (l j - l i) = 0
  /-- Light has no anomaly by itself. In this sum every string is counted twice. -/
  cubed : ∑ i, ∑ j, m i j * (n i * n j) * (l j - l i) ^ 3 = 0
  /-- Light acts on some string. -/
  acts : ∃ i j, m i j ≠ 0 ∧ 1 ≤ n i ∧ 1 ≤ n j ∧ l i ≠ l j
  /-- The forces `SU(n i)` alone keep some matter massless. -/
  lasts : StaysMassless (stringsOnStacks m n)

/-- **Let strings between stacks of branes be all the matter, let there be light, let neither light nor the forces
`SU(n)` have an anomaly, and let the forces `SU(n)` alone keep some matter massless. Then there are at least seven
branes and at least fifteen force carriers. If there are seven branes or fifteen force carriers, the stacks hold three,
two, one and one, and strings run between the first two.** The demands are those of `LastsWithLight`. A stack of `n`
branes has `n²` force carriers. On fewer than four stacks the demands on light would give all of them the same charge,
and light would act on nothing. So it is light that needs the second single brane. Nothing is said here about the
matter. -/
theorem seven_branes_with_light {a : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} (h : LastsWithLight a n l) :
    7 ≤ ∑ i, n i ∧ 15 ≤ ∑ i, n i ^ 2 ∧ (∑ i, n i = 7 ∨ ∑ i, n i ^ 2 = 15 →
      ∃ i j k m, (i ≠ j ∧ i ≠ k ∧ i ≠ m ∧ j ≠ k ∧ j ≠ m ∧ k ≠ m) ∧ (n i = 3 ∧ n j = 2 ∧ n k = 1 ∧ n m = 1) ∧
        (∀ x, x ≠ i → x ≠ j → x ≠ k → x ≠ m → n x = 0) ∧ a i j ≠ 0) := by
  have ha := h.turned
  have hb := h.no_anomaly
  have self : ∀ l, a l l = 0 := fun l => by
    have := ha l l
    omega
  obtain ⟨i, j, hi, hj, hij⟩ := (matter_lasts_iff ha hb).1 h.lasts
  obtain ⟨k, h1, h2, h3, h4⟩ := third_stack ha hb hi hj hij
  obtain ⟨m, hm, hmi, hmj, hmk⟩ : ∃ m, 1 ≤ n m ∧ m ≠ i ∧ m ≠ j ∧ m ≠ k := by
    by_contra hno
    push Not at hno
    have h0 : ∀ x ∈ Finset.univ \ {i, j, k}, n x = 0 := fun x hx => by
      have hx' : x ≠ i ∧ x ≠ j ∧ x ≠ k := by simpa using hx
      by_contra h5
      exact hx'.2.2 (hno x (by omega) hx'.1 hx'.2.1)
    have e1 := hb i hi
    have e2 := h.mixed i (by omega)
    have e3 := h.mixed j hj
    rw [sum_on_three h1 h2 h3, Finset.sum_eq_zero fun x hx => by rw [h0 x hx, Nat.cast_zero, mul_zero], self] at e1
    rw [sum_on_three h1 h2 h3, Finset.sum_eq_zero fun x hx => by rw [h0 x hx, Nat.cast_zero, mul_zero, zero_mul],
      self] at e2
    rw [sum_on_three h1 h2 h3, Finset.sum_eq_zero fun x hx => by rw [h0 x hx, Nat.cast_zero, mul_zero, zero_mul],
      self, ha i j] at e3
    have hn : ∀ {x : ι}, 1 ≤ n x → (n x : ℤ) ≠ 0 := fun {x} hx h5 => by
      have : n x = 0 := by exact_mod_cast h5
      omega
    have l1 : l j = l k := by
      have h5 : a i j * n j * (l j - l k) = 0 := by linear_combination e2 - (l k - l i) * e1
      have h6 := (mul_eq_zero.1 h5).resolve_left (mul_ne_zero hij (hn (by omega)))
      linarith
    have l2 : l i = l j := by
      have h5 : a i j * n i * (l i - l j) = 0 := by linear_combination -e3 - a j k * n k * l1
      have h6 := (mul_eq_zero.1 h5).resolve_left (mul_ne_zero hij (hn (by omega)))
      linarith
    obtain ⟨x, y, -, hx, hy, hxy⟩ := h.acts
    have all : ∀ x, 1 ≤ n x → l x = l i := fun x hx => by
      by_cases x1 : x = i
      · rw [x1]
      · by_cases x2 : x = j
        · rw [x2, l2]
        · rw [hno x hx x1 x2, ← l1, l2]
    exact hxy ((all x hx).trans (all y hy).symm)
  have split : ∀ f : ι → ℕ, ∑ x, f x = f i + f j + f k + (f m + ∑ x ∈ (Finset.univ \ {i, j, k}).erase m, f x) := by
    intro f
    rw [sum_on_three h1 h2 h3, Finset.add_sum_erase _ _ (by simp [hmi, hmj, hmk])]
  have s1 : 9 ≤ n i ^ 2 := by nlinarith
  have s2 : 4 ≤ n j ^ 2 := by nlinarith
  have s3 : 1 ≤ n k ^ 2 := Nat.one_le_pow _ _ h4
  have s4 : 1 ≤ n m ^ 2 := Nat.one_le_pow _ _ hm
  rw [split n, split fun x => n x ^ 2]
  refine ⟨by omega, by omega, fun h7 => ⟨i, j, k, m, ⟨h1, h2, hmi.symm, h3, hmj.symm, hmk.symm⟩, ?_⟩⟩
  rcases h7 with h7 | h7
  · refine ⟨⟨by omega, by omega, by omega, by omega⟩, fun x x1 x2 x3 x4 => ?_, hij⟩
    have rest : ∑ x ∈ (Finset.univ \ {i, j, k}).erase m, n x = 0 := by omega
    exact Finset.sum_eq_zero_iff.1 rest x (by simp [x1, x2, x3, x4])
  · have t1 : n i ^ 2 = 9 := by omega
    have t2 : n j ^ 2 = 4 := by omega
    have t3 : n k ^ 2 = 1 := by omega
    have t4 : n m ^ 2 = 1 := by omega
    refine ⟨⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩, fun x x1 x2 x3 x4 => ?_, hij⟩
    have rest : ∑ x ∈ (Finset.univ \ {i, j, k}).erase m, n x ^ 2 = 0 := by omega
    exact pow_eq_zero_iff two_ne_zero |>.1 (Finset.sum_eq_zero_iff.1 rest x (by simp [x1, x2, x3, x4]))

/-- The number of matter fields. -/
private theorem card_strings (m : ι → ι → ℤ) (n : ι → ℕ) :
    (stringsOnStacks m n).card = ∑ i, ∑ j, (m i j).toNat * (n i * n j) := by
  unfold stringsOnStacks
  simp [Multiset.card_sum]

/-- Twice the number of matter fields, as a sum over all pairs of stacks. -/
private theorem two_card_strings {m : ι → ι → ℤ} (n : ι → ℕ) (hm : ∀ i j, m j i = -m i j) :
    2 * ((stringsOnStacks m n).card : ℤ) = ∑ i, ∑ j, |m i j| * ((n i : ℤ) * n j) := by
  rw [card_strings]
  push_cast
  have h1 : ∑ i, ∑ j, ((m i j).toNat : ℤ) * ((n i : ℤ) * n j) = ∑ i, ∑ j, ((m j i).toNat : ℤ) * ((n i : ℤ) * n j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [two_mul]
  nth_rewrite 2 [h1]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hm i j, ← add_mul]
  congr 1
  rcases le_total 0 (m i j) with h2 | h2
  · rw [abs_of_nonneg h2]
    omega
  · rw [abs_of_nonpos h2]
    omega

/-- A sum over all places if only four of them count. -/
private theorem sum_on_four {M : Type*} [AddCommMonoid M] {a b c d : ι}
    (hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) {f : ι → M}
    (h0 : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → f x = 0) : ∑ x, f x = f a + f b + f c + f d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hne
  rw [← Finset.sum_subset (Finset.subset_univ {a, b, c, d}) fun x _ hx => by
    have hx' : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by simpa using hx
    exact h0 x hx'.1 hx'.2.1 hx'.2.2.1 hx'.2.2.2, Finset.sum_insert (by simp [h1, h2, h3]),
    Finset.sum_insert (by simp [h4, h5]), Finset.sum_pair h6]
  simp only [add_assoc]

/-- The stacks `a`, `b`, `c` and `d` hold `3`, `2`, `1` and `1` branes, all other places are empty, and the strings are
those of `u` families of the Standard Model, without right-handed neutrinos and perhaps with further weak doublets.
There are `u` strings from `a` to `b` (the left-handed quarks), `u` from `c` to `a` and `u` from `d` to `a` (the
antiquarks of both kinds), and `u` from `d` to `c` (the positron). Weak doublets run from `b` to `c`, `v` of them, and
from `b` to `d`, `u + v` of them. For `v = 0` the electrons and neutrinos are the strings from `b` to `d`, and for
`v = -u` they are the strings from `c` to `b`. Light gives the left-handed quarks the charge `y`, and the charges of all
strings are `6Y` times `y`. If `u` is negative, there are `-u` mirror images of a family. What the strings are for each
`u` and `v` is shown in `strings_of_families_with_light`. -/
def CarriesFamiliesWithLight (u v y : ℤ) (m : ι → ι → ℤ) (n : ι → ℕ) (l : ι → ℤ) (a b c d : ι) : Prop :=
  ((n a = 3 ∧ n b = 2 ∧ n c = 1 ∧ n d = 1) ∧ ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → n x = 0) ∧
    (m a b = u ∧ m c a = u ∧ m d a = u ∧ m d c = u ∧ m b c = v ∧ m b d = u + v) ∧
      l b - l a = y ∧ l c - l b = 3 * y ∧ l b - l d = 3 * y

omit [Fintype ι] [DecidableEq ι] in
/-- The four stacks are different places. -/
private theorem families_apart {u v y : ℤ} {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} {a b c d : ι} (hy : y ≠ 0)
    (h : CarriesFamiliesWithLight u v y m n l a b c d) : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨⟨⟨na, nb, nc, nd⟩, -⟩, -, l1, l2, l3⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> omega

/-- The numbers of matter fields and of branes of `CarriesFamiliesWithLight`. -/
private theorem families_count {u v y : ℤ} {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} {a b c d : ι} (hy : y ≠ 0)
    (hm : ∀ i j, m j i = -m i j) (h : CarriesFamiliesWithLight u v y m n l a b c d) :
    ((stringsOnStacks m n).card : ℤ) = 13 * |u| + 2 * |v| + 2 * |u + v| ∧ ∑ j, n j = 7 := by
  have hne := families_apart hy h
  obtain ⟨⟨⟨na, nb, nc, nd⟩, n0⟩, ⟨h1, h2, h3, h4, h5, h6⟩, -⟩ := h
  have self : ∀ i, |m i i| = 0 := fun i => by
    have := hm i i
    rw [abs_eq_zero]
    omega
  have flip : ∀ i j, |m j i| = |m i j| := fun i j => by rw [hm i j, abs_neg]
  constructor
  · have key := two_card_strings n hm
    have inner : ∀ i, ∑ j, |m i j| * ((n i : ℤ) * n j) = |m i a| * ((n i : ℤ) * n a) + |m i b| * ((n i : ℤ) * n b) +
        |m i c| * ((n i : ℤ) * n c) + |m i d| * ((n i : ℤ) * n d) := fun i => sum_on_four hne fun x x1 x2 x3 x4 => by
      rw [n0 x x1 x2 x3 x4, Nat.cast_zero, mul_zero, mul_zero]
    simp_rw [inner] at key
    rw [sum_on_four hne fun x x1 x2 x3 x4 => by
      rw [n0 x x1 x2 x3 x4, Nat.cast_zero, zero_mul, zero_mul, zero_mul, zero_mul, mul_zero, mul_zero, mul_zero,
        mul_zero, add_zero, add_zero, add_zero]] at key
    rw [na, nb, nc, nd, self, self, self, self, flip a b, flip c a, flip d a, flip d c, flip b c, flip b d, h1, h2, h3,
      h4, h5, h6] at key
    push_cast at key
    linarith
  · rw [sum_on_four hne n0, na, nb, nc, nd]

/-- The finite step: with stacks of three, two, one and one and at most fifteen matter fields, light and its anomalies
leave only one family. -/
private theorem light_on_seven {K α β γ δ ε A C D : ℤ} (hK : K ≠ 0) (h0 : 2 * K + α + β = 0)
    (ev : (2 : ℤ) ∣ 3 * K + γ + δ) (hc : 6 * |K| + 3 * |α| + 3 * |β| + 2 * |γ| + 2 * |δ| + |ε| ≤ 15)
    (c1 : α * C + β * D = 0) (c2 : 3 * K * A = γ * C + δ * D)
    (c3 : 6 * K * (-A) ^ 3 + 3 * α * (C - A) ^ 3 + 3 * β * (D - A) ^ 3 + 2 * γ * C ^ 3 + 2 * δ * D ^ 3 +
      ε * (D - C) ^ 3 = 0)
    (act : A ≠ 0 ∨ α ≠ 0 ∧ C ≠ A ∨ β ≠ 0 ∧ D ≠ A ∨ γ ≠ 0 ∧ C ≠ 0 ∨ δ ≠ 0 ∧ D ≠ 0 ∨ ε ≠ 0 ∧ C ≠ D) :
    (K = 1 ∨ K = -1) ∧ A ≠ 0 ∧ α = -K ∧ β = -K ∧
      (ε = -K ∧ δ = K + γ ∧ (γ = 0 ∨ γ = -K) ∧ C = -(3 * A) ∧ D = 3 * A ∨
        ε = K ∧ γ = K + δ ∧ (δ = 0 ∨ δ = -K) ∧ D = -(3 * A) ∧ C = 3 * A) := by
  have b1 := Int.one_le_abs hK
  have b2 : 2 * |K| ≤ |α| + |β| := by
    have h1 : 2 * K = -(α + β) := by linarith
    rw [← abs_two, ← abs_mul, h1, abs_neg]
    exact abs_add_le α β
  have p1 := le_abs_self K
  have p2 := neg_abs_le K
  have p3 := le_abs_self α
  have p4 := neg_abs_le α
  have p5 := le_abs_self β
  have p6 := neg_abs_le β
  have p7 := le_abs_self γ
  have p8 := neg_abs_le γ
  have p9 := le_abs_self δ
  have p10 := neg_abs_le δ
  have p11 := le_abs_self ε
  have p12 := neg_abs_le ε
  have q3 := abs_nonneg γ
  have q4 := abs_nonneg δ
  have q5 := abs_nonneg ε
  have b3 : |K| = 1 := by omega
  have k1 : K = 1 ∨ K = -1 := eq_or_eq_neg_of_abs_eq b3
  have b4 : 1 ≤ |γ| + |δ| := by
    by_contra h1
    have h2 : γ = 0 := by omega
    have h3 : δ = 0 := by omega
    rw [h2, h3] at ev
    rcases k1 with rfl | rfl <;> norm_num at ev
  have b5 : |α| + |β| = 2 := by omega
  have b6 : |γ| + |δ| = 1 := by omega
  have b7 : |ε| ≤ 1 := by omega
  have g1 : γ = 0 ∧ (δ = 1 ∨ δ = -1) ∨ δ = 0 ∧ (γ = 1 ∨ γ = -1) := by
    have h1 : |γ| = 0 ∧ |δ| = 1 ∨ |δ| = 0 ∧ |γ| = 1 := by omega
    exact h1.imp (fun h2 => ⟨abs_eq_zero.1 h2.1, eq_or_eq_neg_of_abs_eq h2.2⟩)
      fun h2 => ⟨abs_eq_zero.1 h2.1, eq_or_eq_neg_of_abs_eq h2.2⟩
  have e1 : ε = 0 ∨ ε = 1 ∨ ε = -1 := by omega
  have a1 : α = -K ∧ β = -K ∨ α = -(2 * K) ∧ β = 0 ∨ α = 0 ∧ β = -(2 * K) := by
    clear p1 p2 p7 p8 p9 p10 p11 p12 q3 q4 q5 b1 b2 b3 b4 b6 b7 hc ev e1 g1 act c1 c2 c3
    rcases k1 with rfl | rfl <;> omega
  clear p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 q3 q4 q5 b1 b2 b3 b4 b5 b6 b7 hc h0 ev
  rcases a1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hD : D = -C := by
      rcases k1 with rfl | rfl <;> linarith
    subst hD
    have hC : C ≠ 0 := by
      rintro rfl
      have hA : A = 0 := by rcases k1 with rfl | rfl <;> linarith
      subst hA
      simp at act
    have h2 : 8 * (γ - δ - ε) * C ^ 3 = 0 := by
      linear_combination c3 - 6 * C ^ 2 * c2
    have h3 : ε = γ - δ := by
      have := (mul_eq_zero.1 h2).resolve_right (pow_ne_zero 3 hC)
      omega
    subst h3
    have hA : A ≠ 0 := by
      rintro rfl
      refine hC ?_
      rcases g1 with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> linarith
    refine ⟨k1, hA, rfl, rfl, ?_⟩
    rcases k1 with rfl | rfl <;> rcases g1 with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> omega
  · exfalso
    have hC : C = 0 := by rcases k1 with rfl | rfl <;> linarith
    subst hC
    have h2 : (2 * δ + ε) * D ^ 3 = 0 := by linear_combination c3
    rcases mul_eq_zero.1 h2 with h3 | h3
    · have h4 : δ = 0 := by omega
      have h5 : ε = 0 := by omega
      subst h4 h5
      have hA : A = 0 := by rcases k1 with rfl | rfl <;> linarith
      subst hA
      simp at act
    · have hD : D = 0 := pow_eq_zero_iff three_ne_zero |>.1 h3
      subst hD
      have hA : A = 0 := by rcases k1 with rfl | rfl <;> linarith
      subst hA
      simp at act
  · exfalso
    have hD : D = 0 := by rcases k1 with rfl | rfl <;> linarith
    subst hD
    have h2 : (2 * γ - ε) * C ^ 3 = 0 := by linear_combination c3
    rcases mul_eq_zero.1 h2 with h3 | h3
    · have h4 : γ = 0 := by omega
      have h5 : ε = 0 := by omega
      subst h4 h5
      have hA : A = 0 := by rcases k1 with rfl | rfl <;> linarith
      subst hA
      simp at act
    · have hC : C = 0 := pow_eq_zero_iff three_ne_zero |>.1 h3
      subst hC
      have hA : A = 0 := by rcases k1 with rfl | rfl <;> linarith
      subst hA
      simp at act

/-- Seven branes with at most fifteen matter fields carry one family. -/
private theorem one_family_of_seven {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} (h : LastsWithLight m n l)
    (h7 : ∑ j, n j = 7) (h15 : (stringsOnStacks m n).card ≤ 15) :
    ∃ u v y a b c d, (u = 1 ∨ u = -1) ∧ (v = 0 ∨ v = -u) ∧ y ≠ 0 ∧ CarriesFamiliesWithLight u v y m n l a b c d := by
  obtain ⟨i, j, k, x, hne, ⟨ni, nj, nk, nx⟩, n0, hK⟩ := (seven_branes_with_light h).2.2 (Or.inl h7)
  have hm := h.turned
  have self : ∀ i, m i i = 0 := fun i => by
    have := hm i i
    omega
  have flip : ∀ i j, |m j i| = |m i j| := fun i j => by rw [hm i j, abs_neg]
  have z0 : ∀ z, z ≠ i → z ≠ j → z ≠ k → z ≠ x → (n z : ℤ) = 0 := fun z z1 z2 z3 z4 => by
    rw [n0 z z1 z2 z3 z4, Nat.cast_zero]
  have e0 := h.no_anomaly i (by omega)
  have ev := h.even_doublets j nj
  have ma := h.mixed i (by omega)
  have mb := h.mixed j (by omega)
  have cu := h.cubed
  have cd := two_card_strings n hm
  rw [sum_on_four hne fun z z1 z2 z3 z4 => by rw [z0 z z1 z2 z3 z4, mul_zero]] at e0 ev
  rw [sum_on_four hne fun z z1 z2 z3 z4 => by rw [z0 z z1 z2 z3 z4, mul_zero, zero_mul]] at ma mb
  have in3 : ∀ r, ∑ w, m r w * ((n r : ℤ) * n w) * (l w - l r) ^ 3 = m r i * ((n r : ℤ) * n i) * (l i - l r) ^ 3 +
      m r j * ((n r : ℤ) * n j) * (l j - l r) ^ 3 + m r k * ((n r : ℤ) * n k) * (l k - l r) ^ 3 +
        m r x * ((n r : ℤ) * n x) * (l x - l r) ^ 3 := fun r => sum_on_four hne fun z z1 z2 z3 z4 => by
    rw [z0 z z1 z2 z3 z4, mul_zero, mul_zero, zero_mul]
  have in1 : ∀ r, ∑ w, |m r w| * ((n r : ℤ) * n w) = |m r i| * ((n r : ℤ) * n i) + |m r j| * ((n r : ℤ) * n j) +
      |m r k| * ((n r : ℤ) * n k) + |m r x| * ((n r : ℤ) * n x) := fun r => sum_on_four hne fun z z1 z2 z3 z4 => by
    rw [z0 z z1 z2 z3 z4, mul_zero, mul_zero]
  simp_rw [in3] at cu
  simp_rw [in1] at cd
  rw [sum_on_four hne fun z z1 z2 z3 z4 => by
    rw [z0 z z1 z2 z3 z4]
    ring] at cu cd
  rw [ni, nj, nk, nx] at e0 ev ma mb cu cd
  rw [flip i j, flip i k, flip i x, flip j k, flip j x, flip k x, self, self, self, self, abs_zero] at cd
  rw [hm i j, hm i k, hm i x, hm j k, hm j x, hm k x, self, self, self, self] at cu
  rw [self] at e0 ma
  rw [hm i j, self] at ev mb
  push_cast at e0 ev ma mb cu cd
  have h15' : ((stringsOnStacks m n).card : ℤ) ≤ 15 := by exact_mod_cast h15
  have act : l i - l j ≠ 0 ∨ m i k ≠ 0 ∧ l k - l j ≠ l i - l j ∨ m i x ≠ 0 ∧ l x - l j ≠ l i - l j ∨
      m j k ≠ 0 ∧ l k - l j ≠ 0 ∨ m j x ≠ 0 ∧ l x - l j ≠ 0 ∨ m k x ≠ 0 ∧ l k - l j ≠ l x - l j := by
    obtain ⟨r, s, hrs, hr, hs, hl⟩ := h.acts
    have occ : ∀ z, 1 ≤ n z → z = i ∨ z = j ∨ z = k ∨ z = x := fun z hz => by
      by_contra hno
      push Not at hno
      have := n0 z hno.1 hno.2.1 hno.2.2.1 hno.2.2.2
      omega
    have turn : ∀ {r s : ι}, m r s ≠ 0 → m s r ≠ 0 := fun {r s} h1 h2 => h1 (by rw [hm s r, h2, neg_zero])
    by_contra hno
    push Not at hno
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hno
    rcases occ r hr with rfl | rfl | rfl | rfl <;> rcases occ s hs with rfl | rfl | rfl | rfl <;>
      first
      | exact hrs (self _)
      | exact hl (by have := t2 hrs; omega)
      | exact hl (by have := t2 (turn hrs); omega)
      | exact hl (by have := t3 hrs; omega)
      | exact hl (by have := t3 (turn hrs); omega)
      | exact hl (by have := t4 hrs; omega)
      | exact hl (by have := t4 (turn hrs); omega)
      | exact hl (by have := t5 hrs; omega)
      | exact hl (by have := t5 (turn hrs); omega)
      | exact hl (by have := t6 hrs; omega)
      | exact hl (by have := t6 (turn hrs); omega)
      | exact hl (by omega)
  obtain ⟨hu, hA, hα, hβ, h5⟩ := light_on_seven (K := m i j) (α := m i k) (β := m i x) (γ := m j k) (δ := m j x)
    (ε := m k x) (A := l i - l j) (C := l k - l j) (D := l x - l j) hK (by linarith)
    (by
      obtain ⟨t, ht⟩ := ev
      exact ⟨t + 3 * m i j, by linarith⟩) (by linarith) (by linear_combination ma - (l j - l i) * e0)
    (by linear_combination -mb) (by
      have h2 : 2 * (6 * m i j * (-(l i - l j)) ^ 3 + 3 * m i k * ((l k - l j) - (l i - l j)) ^ 3 +
        3 * m i x * ((l x - l j) - (l i - l j)) ^ 3 + 2 * m j k * (l k - l j) ^ 3 + 2 * m j x * (l x - l j) ^ 3 +
          m k x * ((l x - l j) - (l k - l j)) ^ 3) = 0 := by linear_combination cu
      omega) act
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hne
  rcases h5 with ⟨h6, h7, h8, h9, h10⟩ | ⟨h6, h7, h8, h9, h10⟩
  · refine ⟨m i j, m j k, l j - l i, i, j, k, x, hu, h8, fun h0 => hA (by omega), ⟨⟨ni, nj, nk, nx⟩, n0⟩,
      ⟨rfl, by rw [hm i k, hα, neg_neg], by rw [hm i x, hβ, neg_neg], by rw [hm k x, h6, neg_neg], rfl, h7⟩,
      rfl, ?_, ?_⟩
    · omega
    · omega
  · refine ⟨m i j, m j x, l j - l i, i, j, x, k, hu, h8, fun h0 => hA (by omega), ⟨⟨ni, nj, nx, nk⟩,
      fun z z1 z2 z3 z4 => n0 z z1 z2 z4 z3⟩, ⟨rfl, by rw [hm i x, hβ, neg_neg], by rw [hm i k, hα, neg_neg], h6,
        rfl, h7⟩, rfl, ?_, ?_⟩
    · omega
    · omega

/-- One family has fifteen matter fields and seven branes. -/
private theorem one_family_count {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} {u v y : ℤ} {a b c d : ι}
    (h : LastsWithLight m n l) (hu : u = 1 ∨ u = -1) (hv : v = 0 ∨ v = -u) (hy : y ≠ 0)
    (hC : CarriesFamiliesWithLight u v y m n l a b c d) : (stringsOnStacks m n).card = 15 ∧ ∑ j, n j = 7 := by
  obtain ⟨h1, h2⟩ := families_count hy h.turned hC
  refine ⟨?_, h2⟩
  have h3 : ((stringsOnStacks m n).card : ℤ) = 15 := by
    rw [h1]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num
  exact_mod_cast h3

/-- **Stacks of three, two, one and one brane that carry any number of families of the Standard Model, as in
`CarriesFamiliesWithLight`, have no anomaly, light acts on their strings, and the forces `SU(n)` alone keep some matter
massless.** So the demands of `LastsWithLight` do not single out a number of families, not one and not three. Only the
demand for few matter fields does that in `one_family_is_the_smallest_iff`. -/
theorem families_with_light_pass {u v y : ℤ} {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} {a b c d : ι} (hu : u ≠ 0)
    (hy : y ≠ 0) (hm : ∀ i j, m j i = -m i j) (h : CarriesFamiliesWithLight u v y m n l a b c d) :
    LastsWithLight m n l := by
  have hne := families_apart hy h
  obtain ⟨⟨⟨na, nb, nc, nd⟩, n0⟩, ⟨h1, h2, h3, h4, h5, h6⟩, l1, l2, l3⟩ := h
  have self : ∀ i, m i i = 0 := fun i => by
    have := hm i i
    omega
  have z0 : ∀ z, z ≠ a → z ≠ b → z ≠ c → z ≠ d → (n z : ℤ) = 0 := fun z z1 z2 z3 z4 => by
    rw [n0 z z1 z2 z3 z4, Nat.cast_zero]
  have ea : l a = l b - y := by linarith
  have ec : l c = l b + 3 * y := by linarith
  have ed : l d = l b - 3 * y := by linarith
  have three : ∀ i, 3 ≤ n i → i = a := fun i hi => by
    by_contra i1
    by_cases i2 : i = b
    · rw [i2] at hi; omega
    by_cases i3 : i = c
    · rw [i3] at hi; omega
    by_cases i4 : i = d
    · rw [i4] at hi; omega
    have := n0 i i1 i2 i3 i4
    omega
  have two : ∀ i, 2 ≤ n i → i = a ∨ i = b := fun i hi => by
    by_contra i0
    push Not at i0
    by_cases i3 : i = c
    · rw [i3] at hi; omega
    by_cases i4 : i = d
    · rw [i4] at hi; omega
    have := n0 i i0.1 i0.2 i3 i4
    omega
  have anom : ∀ i, 3 ≤ n i → ∑ j, m i j * n j = 0 := fun i hi => by
    rw [three i hi, sum_on_four hne fun z z1 z2 z3 z4 => by rw [z0 z z1 z2 z3 z4, mul_zero], self, h1, hm c a, h2,
      hm d a, h3, nb, nc, nd]
    push_cast
    ring
  refine ⟨hm, anom, fun i hi => ?_, fun i hi => ?_, ?_, ⟨a, b, ?_, by omega, by omega, by omega⟩,
    (matter_lasts_iff hm anom).2 ⟨a, b, na.ge, nb.ge, by rw [h1]; exact hu⟩⟩
  · have hib : i = b := (two i hi.ge).resolve_left fun h0 => by rw [h0] at hi; omega
    rw [hib, sum_on_four hne fun z z1 z2 z3 z4 => by rw [z0 z z1 z2 z3 z4, mul_zero], self, hm a b, h1, h5, h6, na,
      nc, nd]
    exact ⟨v - u, by push_cast; ring⟩
  · rcases two i hi with rfl | rfl
    · rw [sum_on_four hne fun z z1 z2 z3 z4 => by rw [z0 z z1 z2 z3 z4, mul_zero, zero_mul], self, h1, hm c i, h2,
        hm d i, h3, nb, nc, nd, ea, ec, ed]
      push_cast
      ring
    · rw [sum_on_four hne fun z z1 z2 z3 z4 => by rw [z0 z z1 z2 z3 z4, mul_zero, zero_mul], self, hm a i, h1, h5, h6,
        na, nc, nd, ea, ec, ed]
      push_cast
      ring
  · have inner : ∀ r, ∑ w, m r w * ((n r : ℤ) * n w) * (l w - l r) ^ 3 =
        m r a * ((n r : ℤ) * n a) * (l a - l r) ^ 3 + m r b * ((n r : ℤ) * n b) * (l b - l r) ^ 3 +
        m r c * ((n r : ℤ) * n c) * (l c - l r) ^ 3 + m r d * ((n r : ℤ) * n d) * (l d - l r) ^ 3 := fun r =>
      sum_on_four hne fun z z1 z2 z3 z4 => by rw [z0 z z1 z2 z3 z4, mul_zero, mul_zero, zero_mul]
    simp_rw [inner]
    rw [sum_on_four hne fun z z1 z2 z3 z4 => by
      rw [z0 z z1 z2 z3 z4]
      ring, self, self, self, self, hm a b, hm c a, hm d a, hm b c, hm b d, hm d c, h1, h2, h3, h4, h5, h6, na, nb, nc,
      nd, ea, ec, ed]
    push_cast
    ring
  · rw [h1]
    exact hu

/-- Under the demands of `LastsWithLight` it is the same to have seven branes or fifteen force carriers. -/
private theorem seven_iff_fifteen {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} (h : LastsWithLight m n l) :
    ∑ j, n j = 7 ↔ ∑ j, n j ^ 2 = 15 := by
  have key : ∑ j, n j = 7 ∨ ∑ j, n j ^ 2 = 15 → ∑ j, n j = 7 ∧ ∑ j, n j ^ 2 = 15 := fun h0 => by
    obtain ⟨i, j, k, x, hne, ⟨ni, nj, nk, nx⟩, n0, -⟩ := (seven_branes_with_light h).2.2 h0
    rw [sum_on_four hne n0, sum_on_four hne fun z z1 z2 z3 z4 => by
      rw [n0 z z1 z2 z3 z4, zero_pow two_ne_zero], ni, nj, nk, nx]
    exact ⟨rfl, rfl⟩
  exact ⟨fun h0 => (key (Or.inl h0)).2, fun h0 => (key (Or.inr h0)).1⟩

/-- One family on four places meets the demands. -/
private theorem one_family_exists : ∃ (m : Fin 4 → Fin 4 → ℤ) (n : Fin 4 → ℕ) (l : Fin 4 → ℤ), LastsWithLight m n l ∧
    (stringsOnStacks m n).card = 15 ∧ ∑ j, n j = 7 := by
  have h3 : CarriesFamiliesWithLight 1 0 1 ![![0, 1, -1, -1], ![-1, 0, 0, 1], ![1, 0, 0, -1], ![1, -1, 1, 0]]
      (![3, 2, 1, 1] : Fin 4 → ℕ) (![-1, 0, 3, -3] : Fin 4 → ℤ) 0 1 2 3 := by
    unfold CarriesFamiliesWithLight
    decide +kernel
  have h2 := families_with_light_pass one_ne_zero one_ne_zero (by decide +kernel) h3
  exact ⟨_, _, _, h2, one_family_count h2 (Or.inl rfl) (Or.inl rfl) one_ne_zero h3⟩

/-- **Take all sets of stacks with light in which strings between the stacks are the only matter, neither light nor the
forces `SU(n)` have an anomaly, and the forces `SU(n)` alone keep some matter massless. Look for as few branes as
possible, and then for as few matter fields as possible. The sets found in this way are exactly those that carry one
family of the Standard Model or its mirror image and nothing else.** They have seven branes and fifteen matter fields.
No number of our world is among the hypotheses, neither three colours nor the hypercharges, which are fixed up to their
unit `y`. The electron and the neutrino can be strings from `b` to `d` (`v = 0`) or from `c` to `b` (`v = -u`). But the
rule was put together after the answer was known, and it contains choices. If the matter fields are counted first, other
sets win (`fourteen_fields_on_eight_branes`), unless light has to act on all matter
(`one_family_is_the_smallest_matter_iff`). If light counts among the forces that keep matter massless, three single
branes are enough (`light_alone_keeps_matter_massless`). If there are strings to mirror images, four branes are enough
(by hand, not formalised). And our world has three families and a Higgs field, which this set does not have. -/
theorem one_family_is_the_smallest_iff {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} (h : LastsWithLight m n l) :
    (∃ u v y a b c d, (u = 1 ∨ u = -1) ∧ (v = 0 ∨ v = -u) ∧ y ≠ 0 ∧ CarriesFamiliesWithLight u v y m n l a b c d) ↔
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {m' : κ → κ → ℤ} {n' : κ → ℕ} {l' : κ → ℤ}, LastsWithLight m' n' l' →
        ∑ j, n j ≤ ∑ j, n' j ∧
          (∑ j, n j = ∑ j, n' j → (stringsOnStacks m n).card ≤ (stringsOnStacks m' n').card) := by
  constructor
  · rintro ⟨u, v, y, a, b, c, d, hu, hv, hy, hC⟩ κ _ _ m' n' l' h'
    obtain ⟨h1, h2⟩ := one_family_count h hu hv hy hC
    refine ⟨h2.trans_le (seven_branes_with_light h').1, fun h3 => ?_⟩
    rw [h1]
    by_contra h4
    obtain ⟨u', v', y', a', b', c', d', hu', hv', hy', hC'⟩ := one_family_of_seven h' (h3.symm.trans h2) (by omega)
    have := (one_family_count h' hu' hv' hy' hC').1
    omega
  · intro h1
    obtain ⟨m', n', l', h2, h4, h5⟩ := one_family_exists
    obtain ⟨h6, h7⟩ := h1 h2
    have h8 : ∑ j, n j = 7 := le_antisymm (h6.trans_eq h5) (seven_branes_with_light h).1
    exact one_family_of_seven h h8 ((h7 (h8.trans h5.symm)).trans_eq h4)

/-- **Take all sets of stacks with light in which strings between the stacks are the only matter, neither light nor the
forces `SU(n)` have an anomaly, and the forces `SU(n)` alone keep some matter massless. Look for as few force carriers
as possible, and then for as few matter fields as possible. The sets found in this way are exactly those that carry one
family of the Standard Model or its mirror image and nothing else.** A stack of `n` branes has `n²` force carriers, so
there are fifteen: eight of the strong force, three of the weak force and four that are of the kind of light, one for
each stack. Of these four, one is hypercharge, one touches no string, and two have an anomaly together with the strong
or the weak force (by hand). If those three are not counted, further single branes cost nothing, and the set of
`fourteen_fields_on_eight_branes` has as many force carriers and fewer matter fields. -/
theorem one_family_has_the_fewest_carriers_iff {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} (h : LastsWithLight m n l) :
    (∃ u v y a b c d, (u = 1 ∨ u = -1) ∧ (v = 0 ∨ v = -u) ∧ y ≠ 0 ∧ CarriesFamiliesWithLight u v y m n l a b c d) ↔
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {m' : κ → κ → ℤ} {n' : κ → ℕ} {l' : κ → ℤ}, LastsWithLight m' n' l' →
        ∑ j, n j ^ 2 ≤ ∑ j, n' j ^ 2 ∧
          (∑ j, n j ^ 2 = ∑ j, n' j ^ 2 → (stringsOnStacks m n).card ≤ (stringsOnStacks m' n').card) := by
  constructor
  · rintro ⟨u, v, y, a, b, c, d, hu, hv, hy, hC⟩ κ _ _ m' n' l' h'
    have h7 := (one_family_count h hu hv hy hC).2
    have h15 := (seven_iff_fifteen h).1 h7
    refine ⟨h15.trans_le (seven_branes_with_light h').2.1, fun h1 =>
      ((one_family_is_the_smallest_iff h).1 ⟨u, v, y, a, b, c, d, hu, hv, hy, hC⟩ h').2 ?_⟩
    rw [h7, (seven_iff_fifteen h').2 (h1.symm.trans h15)]
  · intro h1
    obtain ⟨m', n', l', h2, h4, h5⟩ := one_family_exists
    obtain ⟨h6, h7⟩ := h1 h2
    have h15 := (seven_iff_fifteen h2).1 h5
    have h8 : ∑ j, n j ^ 2 = 15 := le_antisymm (h6.trans_eq h15) (seven_branes_with_light h).2.1
    exact one_family_of_seven h ((seven_iff_fifteen h).2 h8) ((h7 (h8.trans h15.symm)).trans_eq h4)

/-- The charges of all strings if the branes of the stack `i` have the charges listed in `B i`. A string has the charges
of the brane at its end minus those of the brane at its start, and `m i j` strings run from each brane of `i` to each
brane of `j` if this number is positive. -/
def stringWeights {ι M : Type*} [Fintype ι] [AddGroup M] (m : ι → ι → ℤ) (B : ι → Multiset M) : Multiset M :=
  ∑ i, ∑ j, (m i j).toNat • (B i ×ˢ B j).map fun x => x.2 - x.1

/-- Charges for the branes of `CarriesFamiliesWithLight`, written as in `Content.weights`: two numbers for the strong
force, one for the weak force and `6Y`. For `s = 1` the three branes of `a` have the charges of an antitriplet with
`6Y = -1`, the two of `b` those of a doublet, and the single branes have only hypercharge, `6Y = 3` and `6Y = -3`. For
`s = -1` colour and hypercharge are turned over, for the mirror image of a family. -/
def braneWeights (s : ℤ) (a b c d : ι) : ι → Multiset (ℤ × ℤ × ℤ × ℤ) := fun j =>
  if j = a then {(-s, 0, 0, -s), (s, -s, 0, -s), (0, s, 0, -s)} else if j = b then {(0, 0, 1, 0), (0, 0, -1, 0)}
  else if j = c then {(0, 0, 0, 3 * s)} else if j = d then {(0, 0, 0, -(3 * s))} else 0

/-- The charges of one string between any two branes of two stacks. -/
private def between {M : Type*} [AddGroup M] (A B : Multiset M) : Multiset M := (A ×ˢ B).map fun x => x.2 - x.1

/-- The strings of the four stacks, sorted into families and pairs of doublets. -/
private theorem sort_strings {M : Type*} [AddCommMonoid M] (Q U D E H L : M) {u v : ℤ} (hu : 0 ≤ u) :
    u.toNat • Q + (v.toNat • H + (u + v).toNat • L) + (u.toNat • U + (-v).toNat • L) +
      (u.toNat • D + (-(u + v)).toNat • H + u.toNat • E) =
    u.toNat • (Q + U + D + E + L) + (v.toNat + (-(u + v)).toNat) • (H + L) := by
  have key : (u + v).toNat + (-v).toNat = u.toNat + v.toNat + (-(u + v)).toNat := by omega
  calc _ = u.toNat • (Q + U + D + E) + (v.toNat + (-(u + v)).toNat) • H + ((u + v).toNat + (-v).toNat) • L := by
        simp only [add_smul, smul_add]
        abel
    _ = _ := by
        rw [key]
        simp only [add_smul, smul_add]
        abel

/-- The charges of all strings between four stacks with the charges of `braneWeights`. -/
private theorem weights_add_up {s u : ℤ} (hs : s = 1 ∨ s = -1) (hu : 0 ≤ s * u) (v : ℤ)
    {A B C D : Multiset (ℤ × ℤ × ℤ × ℤ)} (hA : A = {(-s, 0, 0, -s), (s, -s, 0, -s), (0, s, 0, -s)})
    (hB : B = {(0, 0, 1, 0), (0, 0, -1, 0)}) (hC : C = {(0, 0, 0, 3 * s)}) (hD : D = {(0, 0, 0, -(3 * s))}) :
    (0 : ℤ).toNat • between A A + u.toNat • between A B + (-u).toNat • between A C + (-u).toNat • between A D +
      ((-u).toNat • between B A + (0 : ℤ).toNat • between B B + v.toNat • between B C + (u + v).toNat • between B D) +
      (u.toNat • between C A + (-v).toNat • between C B + (0 : ℤ).toNat • between C C + (-u).toNat • between C D) +
      (u.toNat • between D A + (-(u + v)).toNat • between D B + u.toNat • between D C + (0 : ℤ).toNat • between D D) =
    (s * u).toNat • (smFamily.weights : Multiset (ℤ × ℤ × ℤ × ℤ)) + ((s * v).toNat + (-(s * (u + v))).toNat) •
      (Content.weights ⟨[], [3, -3], [], [], [], []⟩ : Multiset (ℤ × ℤ × ℤ × ℤ)) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (Content.weights ⟨[], [], [], [], [1], []⟩ : Multiset (ℤ × ℤ × ℤ × ℤ)) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ Q, Q = (Content.weights ⟨[], [], [], [-4], [], []⟩ : Multiset (ℤ × ℤ × ℤ × ℤ)) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ Q, Q = (Content.weights ⟨[], [], [], [2], [], []⟩ : Multiset (ℤ × ℤ × ℤ × ℤ)) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ Q, Q = (Content.weights ⟨[6], [], [], [], [], []⟩ : Multiset (ℤ × ℤ × ℤ × ℤ)) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ Q, Q = (Content.weights ⟨[], [3], [], [], [], []⟩ : Multiset (ℤ × ℤ × ℤ × ℤ)) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ Q, Q = (Content.weights ⟨[], [-3], [], [], [], []⟩ : Multiset (ℤ × ℤ × ℤ × ℤ)) := ⟨_, rfl⟩
  have hF : (smFamily.weights : Multiset (ℤ × ℤ × ℤ × ℤ)) = Q + U + V + E + L := by
    rw [hQ, hU, hV, hE, hL]
    decide +kernel
  have hP : (Content.weights ⟨[], [3, -3], [], [], [], []⟩ : Multiset (ℤ × ℤ × ℤ × ℤ)) = H + L := by
    rw [hH, hL]
    decide +kernel
  rw [hF, hP]
  rcases hs with rfl | rfl
  · rw [one_mul] at hu
    rw [show between A B = Q by rw [hA, hB, hQ]; decide +kernel,
      show between C A = U by rw [hA, hC, hU]; decide +kernel,
      show between D A = V by rw [hA, hD, hV]; decide +kernel, show between D C = E by rw [hC, hD, hE]; decide +kernel,
      show between B C = H by rw [hB, hC, hH]; decide +kernel, show between B D = L by rw [hB, hD, hL]; decide +kernel,
      show between C B = L by rw [hB, hC, hL]; decide +kernel, show between D B = H by rw [hB, hD, hH]; decide +kernel,
      show (-u).toNat = 0 by omega, Int.toNat_zero]
    simp only [zero_smul, zero_add, add_zero, one_mul]
    exact sort_strings Q U V E H L hu
  · rw [show between B A = Q by rw [hA, hB, hQ]; decide +kernel,
      show between A C = U by rw [hA, hC, hU]; decide +kernel,
      show between A D = V by rw [hA, hD, hV]; decide +kernel, show between C D = E by rw [hC, hD, hE]; decide +kernel,
      show between C B = H by rw [hB, hC, hH]; decide +kernel, show between D B = L by rw [hB, hD, hL]; decide +kernel,
      show between B C = L by rw [hB, hC, hL]; decide +kernel, show between B D = H by rw [hB, hD, hH]; decide +kernel,
      show u.toNat = 0 by omega, Int.toNat_zero]
    have key := sort_strings Q U V E H L (u := -u) (v := -v) (by omega)
    rw [show -u + -v = -(u + v) by ring, neg_neg, neg_neg] at key
    rw [show -1 * u = -u by ring, show -1 * v = -v by ring, show -(-1 * (u + v)) = u + v by ring, ← key]
    simp only [zero_smul, zero_add, add_zero]
    abel

/-- **Let stacks of three, two, one and one brane carry strings as in `CarriesFamiliesWithLight`, with `u` strings from
the stack of three to that of two and `v` from the stack of two to the first single brane. Then all strings together
are, charge by charge, `|u|` families of the Standard Model or of its mirror image and pairs of weak doublets with
opposite hypercharge, like the Higgs fields in theories with supersymmetry. There are no such pairs if `v` lies between
`0` and `-u`.** Let `s` be the sign of `u`. Then the charges of `braneWeights` have one entry for each brane, light
gives every string its `6Y` times `s * y`, and the list of the charges of all strings under the strong force, the weak
force and hypercharge is `|u|` times that of `smFamily` and as many times that of a doublet with `6Y = 3` and one with
`6Y = -3` as the statement says. For one family with `v = 0` or `v = -u` nothing else is left. For three families with
`v = u` or `v = -2 * u` there are three pairs. -/
theorem strings_of_families_with_light {s u v y : ℤ} {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} {a b c d : ι}
    (hs : s = 1 ∨ s = -1) (hu : 0 ≤ s * u) (hy : y ≠ 0) (hm : ∀ i j, m j i = -m i j)
    (h : CarriesFamiliesWithLight u v y m n l a b c d) :
    (∀ j, (braneWeights s a b c d j).card = n j) ∧
      (∀ i j, ∀ w ∈ braneWeights s a b c d i, ∀ x ∈ braneWeights s a b c d j,
        l j - l i = s * y * (x.2.2.2 - w.2.2.2)) ∧
      stringWeights m (braneWeights s a b c d) = (s * u).toNat • (smFamily.weights : Multiset (ℤ × ℤ × ℤ × ℤ)) +
        ((s * v).toNat + (-(s * (u + v))).toNat) •
          (Content.weights ⟨[], [3, -3], [], [], [], []⟩ : Multiset (ℤ × ℤ × ℤ × ℤ)) := by
  have hne := families_apart hy h
  obtain ⟨⟨⟨na, nb, nc, nd⟩, n0⟩, ⟨h1, h2, h3, h4, h5, h6⟩, l1, l2, l3⟩ := h
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hne
  have ea : braneWeights s a b c d a = {(-s, 0, 0, -s), (s, -s, 0, -s), (0, s, 0, -s)} := by simp [braneWeights]
  have eb : braneWeights s a b c d b = {(0, 0, 1, 0), (0, 0, -1, 0)} := by simp [braneWeights, n1.symm]
  have ec : braneWeights s a b c d c = {(0, 0, 0, 3 * s)} := by simp [braneWeights, n2.symm, n4.symm]
  have ed : braneWeights s a b c d d = {(0, 0, 0, -(3 * s))} := by simp [braneWeights, n3.symm, n5.symm, n6.symm]
  have e0 : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → braneWeights s a b c d x = 0 := fun x x1 x2 x3 x4 => by
    simp [braneWeights, x1, x2, x3, x4]
  have self : ∀ i, m i i = 0 := fun i => by
    have := hm i i
    omega
  have cases4 : ∀ j, j = a ∨ j = b ∨ j = c ∨ j = d ∨ j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ≠ d := fun j => by
    by_cases x1 : j = a
    · exact Or.inl x1
    · by_cases x2 : j = b
      · exact Or.inr (Or.inl x2)
      · by_cases x3 : j = c
        · exact Or.inr (Or.inr (Or.inl x3))
        · by_cases x4 : j = d
          · exact Or.inr (Or.inr (Or.inr (Or.inl x4)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x1, x2, x3, x4⟩)))
  have hyp : ∀ j, ∀ w ∈ braneWeights s a b c d j, l j - l b = s * y * w.2.2.2 := fun j w hw => by
    have ss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    rcases cases4 j with rfl | rfl | rfl | rfl | ⟨x1, x2, x3, x4⟩
    · have hw' : w.2.2.2 = -s := by
        rw [ea] at hw
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> rfl
      rw [hw']
      linear_combination -l1 + y * ss
    · have hw' : w.2.2.2 = 0 := by
        rw [eb] at hw
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> rfl
      rw [hw']
      ring
    · rw [ec, Multiset.mem_singleton] at hw
      rw [hw]
      linear_combination l2 - 3 * y * ss
    · rw [ed, Multiset.mem_singleton] at hw
      rw [hw]
      linear_combination -l3 + 3 * y * ss
    · rw [e0 j x1 x2 x3 x4] at hw
      simp at hw
  refine ⟨fun j => ?_, fun i j w hw x hx => ?_, ?_⟩
  · rcases cases4 j with rfl | rfl | rfl | rfl | ⟨x1, x2, x3, x4⟩
    · rw [ea, na]
      rfl
    · rw [eb, nb]
      rfl
    · rw [ec, nc]
      rfl
    · rw [ed, nd]
      rfl
    · rw [e0 j x1 x2 x3 x4, n0 j x1 x2 x3 x4]
      rfl
  · linear_combination hyp j x hx - hyp i w hw
  · unfold stringWeights
    have inner : ∀ i, ∑ j, (m i j).toNat •
        (braneWeights s a b c d i ×ˢ braneWeights s a b c d j).map (fun x => x.2 - x.1) =
        (m i a).toNat • (braneWeights s a b c d i ×ˢ braneWeights s a b c d a).map (fun x => x.2 - x.1) +
        (m i b).toNat • (braneWeights s a b c d i ×ˢ braneWeights s a b c d b).map (fun x => x.2 - x.1) +
        (m i c).toNat • (braneWeights s a b c d i ×ˢ braneWeights s a b c d c).map (fun x => x.2 - x.1) +
        (m i d).toNat • (braneWeights s a b c d i ×ˢ braneWeights s a b c d d).map (fun x => x.2 - x.1) := fun i =>
      sum_on_four ⟨n1, n2, n3, n4, n5, n6⟩ fun x x1 x2 x3 x4 => by
        rw [e0 x x1 x2 x3 x4, Multiset.product_zero, Multiset.map_zero, smul_zero]
    simp_rw [inner]
    rw [sum_on_four ⟨n1, n2, n3, n4, n5, n6⟩ fun x x1 x2 x3 x4 => by
      simp only [e0 x x1 x2 x3 x4, Multiset.zero_product, Multiset.map_zero, smul_zero, add_zero]]
    rw [self, self, self, self, hm a b, hm c a, hm d a, hm b c, hm b d, hm d c, h1, h2, h3, h4, h5, h6, ea, eb, ec, ed]
    exact weights_add_up hs hu v rfl rfl rfl rfl

/-- **There is a set of stacks with light, with eight branes and fourteen matter fields, in which neither light nor
the forces `SU(n)` have an anomaly and the forces `SU(n)` alone keep some matter massless.** One family has fifteen.
So the rule of `one_family_is_the_smallest_iff` gives something else if the matter fields are counted before the
branes. In the example of the proof the stacks hold three, two, one, one and one brane. Light does not act on the
left-handed quarks and on the weak doublet, and it gives the two antiquarks opposite charges. This is the content
`exotic` of `exotic_fourteen`. No set of this kind has fewer than fourteen matter fields
(`lasting_matter_needs_fourteen_fields`). -/
theorem fourteen_fields_on_eight_branes : ∃ (m : Fin 5 → Fin 5 → ℤ) (n : Fin 5 → ℕ) (l : Fin 5 → ℤ),
    LastsWithLight m n l ∧ ∑ j, n j = 8 ∧ (stringsOnStacks m n).card = 14 :=
  ⟨![![0, 1, -1, -1, 0], ![-1, 0, 0, 0, 1], ![1, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, -1, 0, 0, 0]], ![3, 2, 1, 1, 1],
    ![0, 0, -1, 1, 0],
    { turned := by decide +kernel
      no_anomaly := by decide +kernel
      even_doublets := by decide +kernel
      mixed := by decide +kernel
      cubed := by decide +kernel
      acts := ⟨0, 2, by decide, by decide, by decide, by decide⟩
      lasts := (matter_lasts_iff (by decide +kernel) (by decide +kernel)).2 ⟨0, 1, by decide, by decide, by decide⟩ },
    by decide, by
      rw [card_strings]
      decide +kernel⟩

/-- **Light alone can keep matter massless on three single branes without any anomaly, and also on four single branes
that close up exactly.** So the rule of `one_family_is_the_smallest_iff` needs the words "the forces `SU(n)` alone". If
light counted as well, the smallest sets would have neither a strong nor a weak force. In the first example of the proof
there are five strings with the charge `1`, one with `3` and four with `-2`. Their charges and the cubes of their
charges add up to zero, so light has no anomaly with gravity either. -/
theorem light_alone_keeps_matter_massless :
    (∃ (m : Fin 3 → Fin 3 → ℤ) (l : Fin 3 → ℤ), (∀ i j, m j i = -m i j) ∧ ∑ i, ∑ j, m i j * (l j - l i) = 0 ∧
        ∑ i, ∑ j, m i j * (l j - l i) ^ 3 = 0 ∧ StaysMassless (stringWeights m fun j => {l j})) ∧
      ∃ p q l : Fin 4 → ℤ, roundTrip p q [0, 1, 2, 3] = 1 ∧ ∑ i, ∑ j, (p i * q j - q i * p j) * (l j - l i) = 0 ∧
        ∑ i, ∑ j, (p i * q j - q i * p j) * (l j - l i) ^ 3 = 0 ∧
          StaysMassless (stringWeights (fun i j => p i * q j - q i * p j) fun j => {l j}) := by
  refine ⟨⟨![![0, 5, 1], ![-5, 0, -4], ![-1, 4, 0]], ![0, 1, 3], by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩, ⟨![1, -1, 0, 1], ![0, 3, 3, 3], ![0, -2, 8, 0], by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩⟩ <;>
  · unfold StaysMassless
    decide +kernel

/-- **On stacks that carry families as in `CarriesFamiliesWithLight`, whatever is built from the strings and feels
neither the strong nor the weak force has a whole multiple of the positron's charge, and all these multiples occur.**
Take something built from strings, with `N j` more ends than starts on the stack `j`. Then `∑ N j = 0`, and its charge
is `∑ N j * l j`. It can be free, that is, feel none of the forces `SU(n j)`, only if each `n j` divides `N j`. The
charge of the positron, the string from `d` to `c`, is `6 * y`. This is the lock of six. It is the same for every number
of families, as in `family_light_charges`, so it says nothing about that number. Strings to further branes are not
covered. -/
theorem families_with_light_are_locked {u v y : ℤ} {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} {a b c d : ι} (hy : y ≠ 0)
    (h : CarriesFamiliesWithLight u v y m n l a b c d) (x : ℤ) :
    (∃ N : ι → ℤ, (∀ j, (n j : ℤ) ∣ N j) ∧ ∑ j, N j = 0 ∧ ∑ j, N j * l j = x) ↔ 6 * y ∣ x := by
  have hne := families_apart hy h
  obtain ⟨⟨⟨na, nb, nc, nd⟩, n0⟩, -, l1, l2, l3⟩ := h
  constructor
  · rintro ⟨N, hN, h0, rfl⟩
    have hN0 : ∀ z, z ≠ a → z ≠ b → z ≠ c → z ≠ d → N z = 0 := fun z z1 z2 z3 z4 => by
      have := hN z
      rwa [n0 z z1 z2 z3 z4, Nat.cast_zero, zero_dvd_iff] at this
    rw [sum_on_four hne hN0] at h0
    rw [sum_on_four hne fun z z1 z2 z3 z4 => by rw [hN0 z z1 z2 z3 z4, zero_mul]]
    obtain ⟨g, hg⟩ := hN a
    obtain ⟨r, hr⟩ := hN b
    rw [na] at hg
    rw [nb] at hr
    push_cast at hg hr
    have hd : N d = -(3 * g) - 2 * r - N c := by linarith
    have ea : l a = l b - y := by linarith
    have ec : l c = l b + 3 * y := by linarith
    have ed : l d = l b - 3 * y := by linarith
    rw [hd, hg, hr, ea, ec, ed]
    exact ⟨g + r + N c, by ring⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hne
    refine ⟨fun j => if j = c then t else if j = d then -t else 0, fun j => ?_, ?_, ?_⟩
    · by_cases x3 : j = c
      · rw [x3, nc, Nat.cast_one]
        exact one_dvd _
      · by_cases x4 : j = d
        · rw [x4, nd, Nat.cast_one]
          exact one_dvd _
        · simp [x3, x4]
    · rw [sum_on_four ⟨h1, h2, h3, h4, h5, h6⟩ fun z _ _ z3 z4 => by simp [z3, z4]]
      simp [h2, h3, h4, h5, h6.symm]
    · rw [sum_on_four ⟨h1, h2, h3, h4, h5, h6⟩ fun z _ _ z3 z4 => by simp [z3, z4]]
      simp only [h2, h3, h4, h5, h6.symm, ite_true, ite_false, zero_mul, zero_add]
      linear_combination t * l2 + t * l3

/-- Light acts on all matter: no string between two stacks with branes has the charge zero. Hypercharge does so in a
family without a right-handed neutrino. The light that we see does not, because neutrinos do not feel it. -/
def LightActsOnAll (m : ι → ι → ℤ) (n : ι → ℕ) (l : ι → ℤ) : Prop :=
  ∀ i j, m i j ≠ 0 → 1 ≤ n i → 1 ≤ n j → l i ≠ l j

/-- Charges for the branes if the stack `a` holds three branes and `b` two: two numbers for the strong force, one for
the weak force and the charge under light. For `s = 1` the branes of `a` have the charges of an antitriplet of the
strong force, and for `s = -1` those of a triplet. The two of `b` have those of a weak doublet, and the branes of all
other stacks have only the charge under light, `l j` for the stack `j`. -/
def lightWeights (s : ℤ) (a b : ι) (n : ι → ℕ) (l : ι → ℤ) : ι → Multiset (ℤ × ℤ × ℤ × ℤ) := fun j =>
  (if j = a then {(-s, 0, 0), (s, -s, 0), (0, s, 0)} else if j = b then {(0, 0, 1), (0, 0, -1)}
    else Multiset.replicate (n j) (0, 0, 0) : Multiset (ℤ × ℤ × ℤ)).map fun x => (x.1, x.2.1, x.2.2, l j)

/-- A double sum over all places, split into the rows and columns of two of them and the rest. -/
private theorem split_two {M : Type*} [AddCommMonoid M] {a b : ι} (hab : a ≠ b) {F : ι → ι → M} (h0 : ∀ i, F i i = 0) :
    ∑ i, ∑ j, F i j = ∑ j, F a j + ∑ i, F i a +
      (∑ j, (if j = a then 0 else F b j) + ∑ i, (if i = a then 0 else F i b)) +
        ∑ i, ∑ j, (if i = a ∨ i = b ∨ j = a ∨ j = b then 0 else F i j) := by
  have key : ∀ i j, F i j = (if i = a then F a j else 0) + (if j = a then F i a else 0) +
      ((if i = b then (if j = a then 0 else F b j) else 0) + (if j = b then (if i = a then 0 else F i b) else 0)) +
      (if i = a ∨ i = b ∨ j = a ∨ j = b then 0 else F i j) := fun i j => by
    by_cases i1 : i = a
    · subst i1
      by_cases j1 : j = i
      · subst j1
        simp [h0, hab]
      · by_cases j2 : j = b
        · subst j2
          simp [hab, hab.symm]
        · simp [hab, j1, j2]
    · by_cases i2 : i = b
      · subst i2
        by_cases j1 : j = a
        · subst j1
          simp [i1, Ne.symm i1]
        · by_cases j2 : j = i
          · subst j2
            simp [h0, j1]
          · simp [i1, j1, j2]
      · by_cases j1 : j = a
        · subst j1
          simp [i1, i2, hab]
        · by_cases j2 : j = b
          · subst j2
            simp [i1, i2, j1]
          · simp [i1, i2, j1, j2]
  have row : ∀ (c : ι) (f : ι → M), ∑ i, ∑ j, (if i = c then f j else 0) = ∑ j, f j := fun c f => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_ite_eq' Finset.univ c fun _ => f j]; simp
  have col : ∀ (c : ι) (f : ι → M), ∑ i, ∑ j, (if j = c then f i else 0) = ∑ i, f i := fun c f =>
    Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq' Finset.univ c fun _ => f i]; simp
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j]
  simp only [Finset.sum_add_distrib]
  rw [row a, col a, row b fun j => if j = a then 0 else F b j, col b fun i => if i = a then 0 else F i b]

/-- If the sizes of some whole numbers add up to more than zero, one unit can be taken from one of them so that this sum
gets smaller by one. -/
private theorem take_one {κ : Type*} [Fintype κ] [DecidableEq κ] {g : κ → ℤ} {N : ℤ} (hN : 0 ≤ N)
    (h : ∑ j, |g j| = N + 1) : ∃ c t, (t = 1 ∨ t = -1) ∧ ∑ j, |g j - if j = c then t else 0| = N := by
  obtain ⟨c, hc⟩ : ∃ c, g c ≠ 0 := by
    by_contra h0
    push Not at h0
    rw [Finset.sum_eq_zero fun j _ => by rw [h0 j, abs_zero]] at h
    omega
  have key : ∀ t : ℤ, (t = 1 ∨ t = -1) → 0 < t * g c → ∑ j, |g j - if j = c then t else 0| = N := fun t ht h1 => by
    have h2 : ∀ j, |g j - if j = c then t else 0| = |g j| - if j = c then 1 else 0 := fun j => by
      split_ifs with hj
      · subst hj
        rcases ht with rfl | rfl
        · rw [abs_of_nonneg (by omega), abs_of_pos (by omega)]
        · rw [abs_of_nonpos (by omega), abs_of_neg (by omega)]
          ring
      · rw [sub_zero, sub_zero]
    simp_rw [h2]
    rw [Finset.sum_sub_distrib, h, Finset.sum_ite_eq' Finset.univ c fun _ => (1 : ℤ)]
    simp
  rcases lt_or_gt_of_ne hc with h1 | h1
  · exact ⟨c, -1, Or.inr rfl, key (-1) (Or.inr rfl) (by omega)⟩
  · exact ⟨c, 1, Or.inl rfl, key 1 (Or.inl rfl) (by omega)⟩

/-- If the sizes add up to zero, all numbers are zero. -/
private theorem none_left {κ : Type*} [Fintype κ] {g : κ → ℤ} (h : ∑ j, |g j| = 0) : ∀ j, g j = 0 := fun j =>
  abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => abs_nonneg (g j)).1 h j (Finset.mem_univ j))

/-- If the sizes add up to one, one number is `1` or `-1` and the others are zero. -/
private theorem one_left {κ : Type*} [Fintype κ] [DecidableEq κ] {g : κ → ℤ} (h : ∑ j, |g j| = 1) :
    ∃ c t, (t = 1 ∨ t = -1) ∧ ∀ j, g j = if j = c then t else 0 := by
  obtain ⟨c, t, ht, h1⟩ := take_one le_rfl (h.trans (zero_add 1).symm)
  exact ⟨c, t, ht, fun j => sub_eq_zero.1 (none_left h1 j)⟩

/-- If the sizes add up to two, the numbers are made of two units, at one place or at two. -/
private theorem two_left {κ : Type*} [Fintype κ] [DecidableEq κ] {g : κ → ℤ} (h : ∑ j, |g j| = 2) :
    ∃ c d t r, (t = 1 ∨ t = -1) ∧ (r = 1 ∨ r = -1) ∧
      ∀ j, g j = (if j = c then t else 0) + if j = d then r else 0 := by
  obtain ⟨c, t, ht, h1⟩ := take_one zero_le_one (h.trans one_add_one_eq_two.symm)
  obtain ⟨d, r, hr, h2⟩ := one_left h1
  exact ⟨c, d, t, r, ht, hr, fun j => by rw [← h2 j]; ring⟩

/-- The sum of the sizes is even or odd together with the sum of the numbers. -/
private theorem parity_of_sizes {κ : Type*} [Fintype κ] (g : κ → ℤ) : (2 : ℤ) ∣ ∑ j, |g j| - ∑ j, g j := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ => ?_
  rcases abs_cases (g j) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · rw [sub_self]
    exact dvd_zero 2
  · exact ⟨-g j, by ring⟩

/-- With at most fifteen matter fields the two stacks that strings join hold three and two branes, one string joins
them, and the sizes of the other numbers on these two stacks are given. -/
private theorem rows_of_fifteen {m : ι → ι → ℤ} {n : ι → ℕ} (hm : ∀ i j, m j i = -m i j)
    (hb : ∀ i, 3 ≤ n i → ∑ j, m i j * n j = 0) (he : ∀ i, n i = 2 → (2 : ℤ) ∣ ∑ j, m i j * n j) {a b : ι}
    (ha : 3 ≤ n a) (hb2 : 2 ≤ n b) (hab : m a b ≠ 0) (hT : (stringsOnStacks m n).card ≤ 15) :
    n a = 3 ∧ n b = 2 ∧ |m a b| = 1 ∧ ∑ j, |m a j * n j| = 4 ∧ ∑ j, |if j = a then 0 else m b j * n j| = 1 ∧
      ∑ i, ∑ j, |if i = a ∨ i = b ∨ j = a ∨ j = b then 0 else m i j * ((n i : ℤ) * n j)| =
        2 * ((stringsOnStacks m n).card : ℤ) - 28 := by
  have self : ∀ i, m i i = 0 := fun i => by
    have := hm i i
    omega
  have ne : a ≠ b := by
    rintro rfl
    exact hab (self a)
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ j, |m a j * n j| := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ j, |if j = a then 0 else m b j * n j| := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ i, ∑ j, |if i = a ∨ i = b ∨ j = a ∨ j = b then 0 else m i j * ((n i : ℤ) * n j)| :=
    ⟨_, rfl⟩
  obtain ⟨T, hT'⟩ : ∃ T : ℤ, T = (stringsOnStacks m n).card := ⟨_, rfl⟩
  have total : 2 * T = 2 * n a * X + 2 * n b * Y + Z := by
    have pull : ∀ c x, |m c x| * ((n c : ℤ) * n x) = n c * |m c x * n x| := fun c x => by
      rw [abs_mul, Nat.abs_cast]
      ring
    have flip : ∀ c x, |m x c| * ((n x : ℤ) * n c) = n c * |m c x * n x| := fun c x => by
      rw [hm c x, abs_neg, abs_mul, Nat.abs_cast]
      ring
    rw [hT', two_card_strings n hm, split_two ne fun i => by rw [self, abs_zero, zero_mul], hX, hY, hZ]
    have r1 : ∑ j, |m a j| * ((n a : ℤ) * n j) = n a * ∑ j, |m a j * n j| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => pull a x
    have r2 : ∑ i, |m i a| * ((n i : ℤ) * n a) = n a * ∑ j, |m a j * n j| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => flip a x
    have r3 : ∑ j, (if j = a then 0 else |m b j| * ((n b : ℤ) * n j)) =
        n b * ∑ j, |if j = a then 0 else m b j * n j| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · simp
      · exact pull b x
    have r4 : ∑ i, (if i = a then 0 else |m i b| * ((n i : ℤ) * n b)) =
        n b * ∑ j, |if j = a then 0 else m b j * n j| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · simp
      · exact flip b x
    have r5 : ∑ i, ∑ j, (if i = a ∨ i = b ∨ j = a ∨ j = b then 0 else |m i j| * ((n i : ℤ) * n j)) =
        ∑ i, ∑ j, |if i = a ∨ i = b ∨ j = a ∨ j = b then 0 else m i j * ((n i : ℤ) * n j)| := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
      split_ifs
      · simp
      · rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    rw [r1, r2, r3, r4, r5]
    ring
  have Y0 : 0 ≤ Y := hY ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  have Z0 : 0 ≤ Z := hZ ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have X1 : 2 * (|m a b| * n b) ≤ X := by
    have h1 := Finset.add_sum_erase Finset.univ (fun j => m a j * (n j : ℤ)) (Finset.mem_univ b)
    have h2 := Finset.add_sum_erase Finset.univ (fun j => |m a j * (n j : ℤ)|) (Finset.mem_univ b)
    have h3 := Finset.abs_sum_le_sum_abs (fun j => m a j * (n j : ℤ)) (Finset.univ.erase b)
    rw [hb a ha] at h1
    rw [eq_neg_of_add_eq_zero_right h1, abs_neg] at h3
    rw [← hX] at h2
    rw [abs_mul, Nat.abs_cast] at h2 h3
    linarith
  have K1 : 1 ≤ |m a b| := Int.one_le_abs hab
  have T15 : T ≤ 15 := by
    rw [hT']
    exact_mod_cast hT
  have na : (3 : ℤ) ≤ n a := by exact_mod_cast ha
  have nb : (2 : ℤ) ≤ n b := by exact_mod_cast hb2
  have q1 : (n b : ℤ) ≤ |m a b| * n b := by nlinarith
  have q2 : n a * X ≤ 15 := by nlinarith
  have na3 : (n a : ℤ) = 3 := by nlinarith
  rw [na3] at q2 total
  have nb2 : (n b : ℤ) = 2 := by omega
  rw [nb2] at X1 total
  have K2 : |m a b| = 1 := by omega
  have na3' : n a = 3 := by exact_mod_cast na3
  have nb2' : n b = 2 := by exact_mod_cast nb2
  have X2 : (2 : ℤ) ∣ X := by
    have h1 := parity_of_sizes fun j => m a j * (n j : ℤ)
    rwa [hb a ha, sub_zero, ← hX] at h1
  have X4 : X = 4 := by omega
  have Y1 : ¬(2 : ℤ) ∣ Y := by
    have h1 := parity_of_sizes fun j => if j = a then 0 else m b j * (n j : ℤ)
    rw [← hY] at h1
    have h2 := he b nb2'
    have h3 : ∑ j, m b j * (n j : ℤ) = m b a * n a + ∑ j, (if j = a then 0 else m b j * (n j : ℤ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ite_eq_left rfl, zero_add]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
    rw [h3, na3, hm a b] at h2
    rcases abs_eq (zero_le_one) |>.1 K2 with h4 | h4 <;> rw [h4] at h2 <;> omega
  rw [← hX, ← hY, ← hZ, ← hT']
  refine ⟨na3', nb2', K2, X4, ?_, ?_⟩ <;> omega

/-- How the strings run in the smallest sets. The stacks `a` and `b` hold three and two branes, and one string joins
them. Two strings join `a` with the single branes `c` and `d`, one joins `b` with the single brane `e`, and for `r = 1`
one more joins the single branes `f` and `g`. The numbers `s` and `t` are signs. The single branes need not be
different. -/
private def SmallShape (m : ι → ι → ℤ) (n : ι → ℕ) (s t r : ℤ) (a b c d e f g : ι) : Prop :=
  (n a = 3 ∧ n b = 2 ∧ n c = 1 ∧ n d = 1 ∧ n e = 1) ∧ (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
    (a ≠ b ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ e ≠ a ∧ e ≠ b ∧ f ≠ a ∧ f ≠ b ∧ g ≠ a ∧ g ≠ b) ∧
      (∀ j, m a j * n j = (if j = b then 2 * s else 0) - (if j = c then s else 0) - if j = d then s else 0) ∧
      (∀ j, j ≠ a → m b j * n j = if j = e then t else 0) ∧
      (∀ i j, i ≠ a → i ≠ b → j ≠ a → j ≠ b → m i j * ((n i : ℤ) * n j) =
        (if i = f then if j = g then r else 0 else 0) - if i = g then if j = f then r else 0 else 0) ∧
      ((stringsOnStacks m n).card = 14 ∧ r = 0 ∨ (stringsOnStacks m n).card = 15 ∧ r = 1 ∧ f ≠ g ∧ n f = 1 ∧ n g = 1)

/-- Every set with at most fifteen matter fields and with lasting matter has this shape. -/
private theorem shape_of_fifteen {m : ι → ι → ℤ} {n : ι → ℕ} (hm : ∀ i j, m j i = -m i j)
    (hb : ∀ i, 3 ≤ n i → ∑ j, m i j * n j = 0) (he : ∀ i, n i = 2 → (2 : ℤ) ∣ ∑ j, m i j * n j) {a b : ι}
    (ha : 3 ≤ n a) (hb2 : 2 ≤ n b) (hab : m a b ≠ 0) (hT : (stringsOnStacks m n).card ≤ 15) :
    ∃ s t r c d e f g, SmallShape m n s t r a b c d e f g := by
  have self : ∀ i, m i i = 0 := fun i => by
    have := hm i i
    omega
  have ne : a ≠ b := by
    rintro rfl
    exact hab (self a)
  obtain ⟨na, nb, K1, X4, Y1, Z1⟩ := rows_of_fifteen hm hb he ha hb2 hab hT
  obtain ⟨s, hs⟩ : ∃ s, s = m a b := ⟨_, rfl⟩
  rw [← hs] at K1
  have hs1 : s = 1 ∨ s = -1 := (abs_eq zero_le_one).1 K1
  have unit : ∀ {x : ℤ} {k : ℕ} {z : ℤ}, (z = 1 ∨ z = -1) → x * k = z → k = 1 := fun {x k z} hz h => by
    have h1 : (k : ℤ) ∣ z := ⟨x, by rw [← h]; ring⟩
    have h2 : (k : ℤ) ∣ 1 := by
      rcases hz with rfl | rfl
      · exact h1
      · exact (dvd_neg.1 h1)
    exact Nat.dvd_one.1 (by exact_mod_cast h2)
  -- the row of `a`
  have rowa : ∃ c d, ∀ j,
      m a j * n j = (if j = b then 2 * s else 0) - (if j = c then s else 0) - if j = d then s else 0 := by
    have h1 : ∑ j, |m a j * (n j : ℤ) - if j = b then 2 * s else 0| = 2 := by
      have h2 : ∀ j, |m a j * (n j : ℤ) - if j = b then 2 * s else 0| = |m a j * n j| - if j = b then 2 else 0 :=
        fun j => by
          split_ifs with hj
          · rw [hj, nb, ← hs]
            rcases hs1 with h | h <;> rw [h] <;> norm_num
          · rw [sub_zero, sub_zero]
      simp_rw [h2]
      rw [Finset.sum_sub_distrib, X4, Finset.sum_ite_eq' Finset.univ b fun _ => (2 : ℤ)]
      simp
    obtain ⟨c, d, t, r, ht, hr, h2⟩ := two_left h1
    have h3 : ∑ j, (m a j * (n j : ℤ) - if j = b then 2 * s else 0) = t + r := by
      rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ c fun _ => t,
        Finset.sum_ite_eq' Finset.univ d fun _ => r]
      simp
    rw [Finset.sum_sub_distrib, hb a ha, Finset.sum_ite_eq' Finset.univ b fun _ => 2 * s,
      ite_eq_left (Finset.mem_univ b)] at h3
    have ht' : t = -s := by omega
    have hr' : r = -s := by omega
    refine ⟨c, d, fun j => ?_⟩
    have h4 := h2 j
    rw [ht', hr'] at h4
    split_ifs at h4 ⊢ <;> linarith
  obtain ⟨c, d, ra⟩ := rowa
  -- the row of `b`
  obtain ⟨e, t, ht, rb'⟩ := one_left Y1
  have rb : ∀ j, j ≠ a → m b j * n j = if j = e then t else 0 := fun j hj => by
    have := rb' j
    rwa [ite_eq_right hj] at this
  have s0 : s ≠ 0 := by omega
  have t0 : t ≠ 0 := by omega
  have ca : c ≠ a := by
    rintro rfl
    have := ra c
    rw [self, zero_mul, ite_eq_right ne, ite_eq_left rfl] at this
    split_ifs at this <;> omega
  have da : d ≠ a := by
    rintro rfl
    have := ra d
    rw [self, zero_mul, ite_eq_right ne, ite_eq_left rfl] at this
    split_ifs at this <;> omega
  have bb := ra b
  rw [← hs, nb, ite_eq_left rfl] at bb
  have cb : c ≠ b := by
    rintro rfl
    rw [ite_eq_left rfl] at bb
    split_ifs at bb <;> push_cast at bb <;> omega
  have db : d ≠ b := by
    rintro rfl
    rw [ite_eq_left rfl, ite_eq_right cb.symm] at bb
    push_cast at bb
    omega
  have ea : e ≠ a := by
    rintro rfl
    have := rb' e
    rw [ite_eq_left rfl, ite_eq_left rfl] at this
    exact t0 this.symm
  have eb : e ≠ b := by
    rintro rfl
    have := rb e ne.symm
    rw [self, zero_mul, ite_eq_left rfl] at this
    exact t0 this.symm
  -- the rest
  obtain ⟨R, hR⟩ : ∃ R : ι × ι → ℤ, R = fun x => if x.1 = a ∨ x.1 = b ∨ x.2 = a ∨ x.2 = b then 0 else
    m x.1 x.2 * ((n x.1 : ℤ) * n x.2) := ⟨_, rfl⟩
  have Rsum : ∑ x, |R x| = 2 * ((stringsOnStacks m n).card : ℤ) - 28 := by
    rw [← Z1, Fintype.sum_prod_type, hR]
  have Rswap : ∀ x, R x.swap = -R x := fun x => by
    rw [hR]
    simp only [Prod.fst_swap, Prod.snd_swap]
    by_cases h1 : x.1 = a ∨ x.1 = b ∨ x.2 = a ∨ x.2 = b
    · rw [ite_eq_left h1, ite_eq_left (by tauto), neg_zero]
    · rw [ite_eq_right h1, ite_eq_right (by tauto), hm x.1 x.2]
      ring
  have Rat : ∀ i j, i ≠ a → i ≠ b → j ≠ a → j ≠ b → m i j * ((n i : ℤ) * n j) = R (i, j) := fun i j i1 i2 j1 j2 => by
    rw [hR]
    simp only
    rw [ite_eq_right (by tauto)]
  have Rin : ∀ x, R x ≠ 0 → x.1 ≠ a ∧ x.1 ≠ b ∧ x.2 ≠ a ∧ x.2 ≠ b := fun x hx => by
    by_contra h1
    refine hx ?_
    rw [hR]
    simp only
    rw [ite_eq_left (by tauto)]
  have Rnn : 0 ≤ ∑ x, |R x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have rest : ∃ r f g, (f ≠ a ∧ f ≠ b ∧ g ≠ a ∧ g ≠ b) ∧
      (∀ i j, R (i, j) = (if i = f then if j = g then r else 0 else 0) - if i = g then if j = f then r else 0 else 0) ∧
      ((stringsOnStacks m n).card = 14 ∧ r = 0 ∨
        (stringsOnStacks m n).card = 15 ∧ r = 1 ∧ f ≠ g ∧ n f = 1 ∧ n g = 1) := by
    have h1 : (stringsOnStacks m n).card = 14 ∨ (stringsOnStacks m n).card = 15 := by omega
    rcases h1 with h1 | h1
    · rw [h1] at Rsum
      have h2 := none_left (Rsum.trans (by norm_num))
      exact ⟨0, c, c, ⟨ca, cb, ca, cb⟩, fun i j => by rw [h2]; simp, Or.inl ⟨h1, rfl⟩⟩
    · rw [h1] at Rsum
      obtain ⟨x, y, z, w, hz, hw, h2⟩ := two_left (Rsum.trans (by norm_num))
      have key : ∀ f g : ι, R (f, g) = 1 → (∀ i j, R (i, j) =
          (if i = f then if j = g then 1 else 0 else 0) - if i = g then if j = f then 1 else 0 else 0) →
          ∃ r f g, (f ≠ a ∧ f ≠ b ∧ g ≠ a ∧ g ≠ b) ∧ (∀ i j, R (i, j) =
            (if i = f then if j = g then r else 0 else 0) - if i = g then if j = f then r else 0 else 0) ∧
            ((stringsOnStacks m n).card = 14 ∧ r = 0 ∨
              (stringsOnStacks m n).card = 15 ∧ r = 1 ∧ f ≠ g ∧ n f = 1 ∧ n g = 1) := fun f g h3 h4 => by
        have h5 := Rin (f, g) (by rw [h3]; exact one_ne_zero)
        have h6 := Rat f g h5.1 h5.2.1 h5.2.2.1 h5.2.2.2
        rw [h3] at h6
        refine ⟨1, f, g, h5, h4, Or.inr ⟨h1, rfl, ?_, ?_, ?_⟩⟩
        · rintro rfl
          rw [self, zero_mul] at h6
          exact zero_ne_one h6
        · exact unit (Or.inl rfl) (x := m f g * n g) (by rw [← h6]; ring)
        · exact unit (Or.inl rfl) (x := m f g * n f) (by rw [← h6]; ring)
      have hy : y = x.swap ∧ w = -z := by
        have h3 := Rswap x
        rw [h2, h2, ite_eq_left rfl] at h3
        by_cases hxy : y = x
        · exfalso
          have h4 : z + w = 0 := by
            rw [hxy, ite_eq_left rfl] at h3
            split_ifs at h3 <;> omega
          have h5 : ∑ p, |R p| = 0 := Finset.sum_eq_zero fun p _ => by
            rw [h2, hxy]
            split_ifs
            · rw [h4, abs_zero]
            · rw [add_zero, abs_zero]
          omega
        · rw [ite_eq_right (Ne.symm hxy)] at h3
          by_cases h4 : x.swap = y
          · refine ⟨h4.symm, ?_⟩
            rw [ite_eq_left h4] at h3
            split_ifs at h3 with h5
            · exact absurd (h4.symm.trans h5) hxy
            · omega
          · rw [ite_eq_right h4] at h3
            split_ifs at h3 <;> omega
      obtain ⟨x1, x2⟩ := x
      obtain ⟨rfl, rfl⟩ := hy
      have h12 : x1 ≠ x2 := by
        rintro rfl
        have h3 := h2 (x1, x1)
        have h4 := Rswap (x1, x1)
        rw [Prod.swap_prod_mk] at h4
        have h5 : ∑ p, |R p| = 0 := Finset.sum_eq_zero fun p _ => by
          rw [h2, Prod.swap_prod_mk]
          split_ifs
          · rw [add_neg_cancel, abs_zero]
          · rw [add_zero, abs_zero]
        omega
      rcases hz with rfl | rfl
      · refine key x1 x2 ?_ fun i j => ?_
        · rw [h2, Prod.swap_prod_mk, ite_eq_left rfl, ite_eq_right fun h3 => h12 (Prod.mk.inj h3).1, add_zero]
        · rw [h2, Prod.swap_prod_mk]
          simp only [Prod.mk.injEq, ite_and]
          split_ifs <;> norm_num
      · refine key x2 x1 ?_ fun i j => ?_
        · rw [h2, Prod.swap_prod_mk, ite_eq_right fun h3 => h12 (Prod.mk.inj h3).2, ite_eq_left rfl, neg_neg, zero_add]
        · rw [h2, Prod.swap_prod_mk]
          simp only [Prod.mk.injEq, ite_and]
          split_ifs <;> norm_num
  obtain ⟨r, f, g, ⟨fa, fb, ga, gb⟩, hRfg, hlast⟩ := rest
  have r01 : r = 0 ∨ r = 1 := by
    rcases hlast with ⟨-, h1⟩ | ⟨-, h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have single : ∀ x, x ≠ a → x ≠ b → (m a x * n x = -s ∨ m a x * n x = -(2 * s)) → n x = 1 := fun x xa xb hx => by
    rcases hx with hx | hx
    · exact unit (z := -s) (by omega) hx
    · by_contra h1
      have h2 : (n x : ℤ) ∣ 2 := by
        have h3 : (n x : ℤ) ∣ -(2 * s) := ⟨m a x, by rw [← hx]; ring⟩
        rcases hs1 with h4 | h4 <;> rw [h4] at h3
        · exact (dvd_neg.1 h3)
        · exact h3
      have h3 : n x ∣ 2 := by exact_mod_cast h2
      have h4 : n x = 2 := ((Nat.dvd_prime Nat.prime_two).1 h3).resolve_left h1
      have h5 : m a x = -s := by
        rw [h4] at hx
        push_cast at hx
        omega
      have h6 := he x h4
      have h7 : ∑ j, m x j * (n j : ℤ) = 3 * s := by
        rw [Finset.sum_eq_single a]
        · rw [hm a x, h5, na]
          push_cast
          ring
        · intro j _ ja
          by_cases jb : j = b
          · have h8 := rb x xa
            rw [h4] at h8
            rw [jb, hm b x]
            have h9 : m b x = 0 := by
              push_cast at h8
              split_ifs at h8 <;> omega
            rw [h9, neg_zero, zero_mul]
          · have h8 := (Rat x j xa xb ja jb).trans (hRfg x j)
            rw [h4, show m x j * (((2 : ℕ) : ℤ) * n j) = 2 * (m x j * n j) by push_cast; ring] at h8
            obtain ⟨z, hz⟩ : ∃ z, z = m x j * (n j : ℤ) := ⟨_, rfl⟩
            rw [← hz] at h8 ⊢
            split_ifs at h8 <;> omega
        · simp
      rw [h7] at h6
      omega
  refine ⟨s, t, r, c, d, e, f, g, ⟨na, nb, ?_, ?_, ?_⟩, hs1, ht, ⟨ne, ca, cb, da, db, ea, eb, fa, fb, ga, gb⟩, ra, rb,
    fun i j i1 i2 j1 j2 => (Rat i j i1 i2 j1 j2).trans (hRfg i j), hlast⟩
  · refine single c ca cb ?_
    rw [ra c, ite_eq_right cb, ite_eq_left rfl]
    split_ifs
    · exact Or.inr (by ring)
    · exact Or.inl (by ring)
  · refine single d da db ?_
    rw [ra d, ite_eq_right db, ite_eq_left rfl]
    split_ifs
    · exact Or.inr (by ring)
    · exact Or.inl (by ring)
  · have h1 := rb e ea
    rw [ite_eq_left rfl] at h1
    exact unit ht h1

/-- A sum over the strings on the stack `a`. -/
private theorem sum_first {s : ℤ} {r : ι → ℤ} {b c d : ι}
    (hr : ∀ j, r j = (if j = b then 2 * s else 0) - (if j = c then s else 0) - if j = d then s else 0) (F : ι → ℤ) :
    ∑ j, r j * F j = 2 * s * F b - s * F c - s * F d := by
  simp_rw [hr, sub_mul, ite_mul, zero_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ b fun j => 2 * s * F j,
    Finset.sum_ite_eq' Finset.univ c fun j => s * F j, Finset.sum_ite_eq' Finset.univ d fun j => s * F j]
  simp

/-- What the demands on light say about a set of this shape. -/
private theorem light_of_shape {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} (h : LastsWithLight m n l) {s t r : ℤ}
    {a b c d e f g : ι} (hS : SmallShape m n s t r a b c d e f g) :
    2 * (l b - l a) = (l c - l a) + (l d - l a) ∧ 3 * s * (l b - l a) + t * (l e - l b) = 0 ∧
      3 * (2 * s * (l b - l a) ^ 3 - s * (l c - l a) ^ 3 - s * (l d - l a) ^ 3) + 2 * t * (l e - l b) ^ 3 +
        r * (l g - l f) ^ 3 = 0 := by
  obtain ⟨⟨na, nb, nc, nd, ne'⟩, hs, ht, ⟨ne, ca, cb, da, db, ea, eb, fa, fb, ga, gb⟩, ra, rb, rest, -⟩ := hS
  have hm := h.turned
  have self : ∀ i, m i i = 0 := fun i => by
    have := hm i i
    omega
  have s0 : s ≠ 0 := by omega
  have mab : m a b = s := by
    have h1 := ra b
    rw [nb, ite_eq_left rfl, ite_eq_right cb.symm, ite_eq_right db.symm] at h1
    push_cast at h1
    omega
  have e1 := h.mixed a (by omega)
  rw [sum_first ra fun j => l j - l a] at e1
  have second : ∀ F : ι → ℤ, ∑ j, (if j = a then 0 else m b j * n j * F j) = t * F e := fun F => by
    rw [Finset.sum_congr rfl fun j _ => show (if j = a then 0 else m b j * (n j : ℤ) * F j) =
      if j = e then t * F j else 0 by
      by_cases ja : j = a
      · rw [ite_eq_left ja, ite_eq_right (ja ▸ ea.symm)]
      · rw [ite_eq_right ja, rb j ja, ite_mul, zero_mul], Finset.sum_ite_eq' Finset.univ e fun j => t * F j]
    simp
  have e2 := h.mixed b (by omega)
  have e2' : ∑ j, m b j * (n j : ℤ) * (l j - l b) = m b a * n a * (l a - l b) +
      ∑ j, (if j = a then 0 else m b j * n j * (l j - l b)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ite_eq_left rfl, zero_add]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  rw [e2', second fun j => l j - l b, hm a b, mab, na] at e2
  have e3 := h.cubed
  rw [split_two ne fun i => by rw [self, zero_mul, zero_mul]] at e3
  have r1 : ∑ j, m a j * ((n a : ℤ) * n j) * (l j - l a) ^ 3 =
      3 * (2 * s * (l b - l a) ^ 3 - s * (l c - l a) ^ 3 - s * (l d - l a) ^ 3) := by
    rw [← sum_first ra fun j => (l j - l a) ^ 3, Finset.mul_sum, na]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  have r2 : ∑ i, m i a * ((n i : ℤ) * n a) * (l a - l i) ^ 3 =
      3 * (2 * s * (l b - l a) ^ 3 - s * (l c - l a) ^ 3 - s * (l d - l a) ^ 3) := by
    rw [← sum_first ra fun j => (l j - l a) ^ 3, Finset.mul_sum, na]
    exact Finset.sum_congr rfl fun j _ => by rw [hm a j]; push_cast; ring
  have r3 : ∑ j, (if j = a then 0 else m b j * ((n b : ℤ) * n j) * (l j - l b) ^ 3) = 2 * (t * (l e - l b) ^ 3) := by
    rw [← second fun j => (l j - l b) ^ 3, Finset.mul_sum, nb]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [mul_zero]
    · push_cast
      ring
  have r4 : ∑ i, (if i = a then 0 else m i b * ((n i : ℤ) * n b) * (l b - l i) ^ 3) = 2 * (t * (l e - l b) ^ 3) := by
    rw [← second fun j => (l j - l b) ^ 3, Finset.mul_sum, nb]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [mul_zero]
    · rw [hm b j]
      push_cast
      ring
  have r5 : ∑ i, ∑ j, (if i = a ∨ i = b ∨ j = a ∨ j = b then 0 else m i j * ((n i : ℤ) * n j) * (l j - l i) ^ 3) =
      2 * (r * (l g - l f) ^ 3) := by
    have h1 : ∀ i j, (if i = a ∨ i = b ∨ j = a ∨ j = b then 0 else m i j * ((n i : ℤ) * n j) * (l j - l i) ^ 3) =
        (if i = f then if j = g then r * (l g - l f) ^ 3 else 0 else 0) -
          if i = g then if j = f then r * (l f - l g) ^ 3 else 0 else 0 := fun i j => by
      by_cases h2 : i = a ∨ i = b ∨ j = a ∨ j = b
      · rw [ite_eq_left h2]
        have h3 : ¬(i = f ∧ j = g) := by
          rintro ⟨rfl, rfl⟩
          tauto
        have h4 : ¬(i = g ∧ j = f) := by
          rintro ⟨rfl, rfl⟩
          tauto
        rw [← ite_and, ← ite_and, ite_eq_right h3, ite_eq_right h4, sub_zero]
      · rw [ite_eq_right h2]
        push Not at h2
        rw [rest i j h2.1 h2.2.1 h2.2.2.1 h2.2.2.2]
        rw [sub_mul]
        congr 1
        · split_ifs with x1 x2
          · rw [x1, x2]
          · rw [zero_mul]
          · rw [zero_mul]
        · split_ifs with x1 x2
          · rw [x1, x2]
          · rw [zero_mul]
          · rw [zero_mul]
    simp_rw [h1]
    simp only [Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun i _ => show (∑ j, if i = f then if j = g then r * (l g - l f) ^ 3 else 0 else 0) =
      if i = f then r * (l g - l f) ^ 3 else 0 by split_ifs <;> simp,
      Finset.sum_congr rfl fun i _ => show (∑ j, if i = g then if j = f then r * (l f - l g) ^ 3 else 0 else 0) =
        if i = g then r * (l f - l g) ^ 3 else 0 by split_ifs <;> simp]
    simp
    ring
  rw [r1, r2, r3, r4, r5] at e3
  refine ⟨?_, ?_, by linarith⟩
  · have h1 : s * (2 * (l b - l a) - (l c - l a) - (l d - l a)) = 0 := by linear_combination e1
    have h2 := (mul_eq_zero.1 h1).resolve_left s0
    linarith
  · push_cast at e2
    linear_combination e2

/-- The step from number theory: by Fermat's last theorem for cubes the strings of the two antiquarks have the
charges `4 * q` and `-(2 * q)`, in one order or the other, if light gives the left-handed quarks a charge `q` other
than zero. -/
private theorem charges_by_fermat {s t q C D E W : ℤ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (hq : q ≠ 0)
    (h1 : 2 * q = C + D) (h2 : 3 * s * q + t * E = 0)
    (h3 : 3 * (2 * s * q ^ 3 - s * C ^ 3 - s * D ^ 3) + 2 * t * E ^ 3 + W ^ 3 = 0) :
    (C = 4 * q ∧ D = -(2 * q) ∨ C = -(2 * q) ∧ D = 4 * q) ∧ W = 6 * s * q := by
  have ss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hE : E = -(3 * s * t * q) := by
    rcases ht with rfl | rfl
    · linarith
    · linarith
  have hD : D = 2 * q - C := by linarith
  have key : (2 * C + D) ^ 3 + (C + 2 * D) ^ 3 = (s * W) ^ 3 := by
    have h4 : (s * W) ^ 3 = s * W ^ 3 := by
      rcases hs with rfl | rfl <;> ring
    have h5 : W ^ 3 = -(3 * (2 * s * q ^ 3 - s * C ^ 3 - s * D ^ 3) + 2 * t * E ^ 3) := by linarith
    rw [h4, h5, hE, hD]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> ring
  have flt := fermatLastTheoremFor_iff_int.1 fermatLastTheoremThree
  have cube : ∀ {x z : ℤ}, x ^ 3 = z ^ 3 → x = z := fun {x z} h => (Odd.pow_inj (by decide : Odd 3)).1 h
  have hW : ∀ {z : ℤ}, s * W = z → W = s * z := fun {z} h => by rw [← h, ← mul_assoc, ss, one_mul]
  by_cases w1 : 2 * C + D = 0
  · rw [w1] at key
    have h6 : W = s * (C + 2 * D) := hW (cube (by rw [← key]; ring))
    have h7 : C = -(2 * q) := by linarith
    have h8 : D = 4 * q := by linarith
    refine ⟨Or.inr ⟨h7, h8⟩, ?_⟩
    rw [h6, h7, h8]
    ring
  · by_cases w2 : C + 2 * D = 0
    · rw [w2] at key
      have h6 : W = s * (2 * C + D) := hW (cube (by rw [← key]; ring))
      have h7 : C = 4 * q := by linarith
      have h8 : D = -(2 * q) := by linarith
      refine ⟨Or.inl ⟨h7, h8⟩, ?_⟩
      rw [h6, h7, h8]
      ring
    · by_cases w3 : s * W = 0
      · rw [w3] at key
        have h6 : 2 * C + D = -(C + 2 * D) := cube (by linear_combination key)
        exact absurd (by linarith : q = 0) hq
      · exact absurd key (flt _ _ _ w1 w2 w3)

/-- The strings on the stack `a`, sorted by their direction. -/
private theorem toNat_first {M : Type*} [AddCommMonoid M] {n : ι → ℕ} {r : ι → ℤ} {b c d : ι} (nb : n b = 2)
    (nc : n c = 1) (nd : n d = 1) (cb : c ≠ b) (db : d ≠ b)
    (hr : ∀ j, r j * n j = (if j = b then 2 else 0) - (if j = c then 1 else 0) - if j = d then 1 else 0) {H : ι → M}
    (h0 : ∀ j, n j = 0 → H j = 0) :
    ∑ j, (r j).toNat • H j = H b ∧ ∑ j, (-r j).toNat • H j = H c + H d := by
  have rb : r b = 1 := by
    have h1 := hr b
    rw [nb, ite_eq_left rfl, ite_eq_right cb.symm, ite_eq_right db.symm] at h1
    push_cast at h1
    omega
  constructor
  · rw [Finset.sum_eq_single b, rb]
    · exact one_smul ℕ (H b)
    · intro j _ jb
      by_cases hj : n j = 0
      · rw [h0 j hj, smul_zero]
      · have h1 := hr j
        rw [ite_eq_right jb] at h1
        have h2 : (0 : ℤ) < n j := by exact_mod_cast Nat.pos_of_ne_zero hj
        have h3 : r j ≤ 0 := by
          by_contra h3
          have h4 := mul_pos (not_le.1 h3) h2
          split_ifs at h1 <;> omega
        rw [Int.toNat_of_nonpos h3, zero_smul]
    · simp
  · have key : ∀ j, (-r j).toNat • H j = (if j = c then H j else 0) + if j = d then H j else 0 := fun j => by
      by_cases hj : n j = 0
      · rw [h0 j hj, smul_zero]
        simp
      · by_cases jb : j = b
        · rw [jb, rb, ite_eq_right cb.symm, ite_eq_right db.symm, add_zero]
          exact zero_smul ℕ (H b)
        · have h1 := hr j
          rw [ite_eq_right jb] at h1
          by_cases jc : j = c
          · have h2 : n j = 1 := jc ▸ nc
            rw [h2, ite_eq_left jc] at h1
            rw [ite_eq_left jc]
            by_cases jd : j = d
            · rw [ite_eq_left jd] at h1 ⊢
              rw [show (-r j).toNat = 2 by push_cast at h1; omega, two_smul]
            · rw [ite_eq_right jd] at h1 ⊢
              rw [show (-r j).toNat = 1 by push_cast at h1; omega, one_smul, add_zero]
          · rw [ite_eq_right jc] at h1 ⊢
            by_cases jd : j = d
            · have h2 : n j = 1 := jd ▸ nd
              rw [h2, ite_eq_left jd] at h1
              rw [ite_eq_left jd, show (-r j).toNat = 1 by push_cast at h1; omega, one_smul, zero_add]
            · rw [ite_eq_right jd] at h1 ⊢
              have h2 : r j = 0 := (mul_eq_zero.1 (h1.trans (by norm_num))).resolve_right (by exact_mod_cast hj)
              rw [h2, add_zero]
              exact zero_smul ℕ (H j)
    simp_rw [key]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ c H, Finset.sum_ite_eq' Finset.univ d H]
    simp

/-- The strings on the stack `b`, sorted by their direction. -/
private theorem toNat_second {M : Type*} [AddCommMonoid M] {n : ι → ℕ} {r : ι → ℤ} {a e : ι} (ne : n e = 1) (ea : e ≠ a)
    (hr : ∀ j, j ≠ a → r j * n j = if j = e then 1 else 0) {H : ι → M} (h0 : ∀ j, n j = 0 → H j = 0) :
    ∑ j, (if j = a then 0 else (r j).toNat • H j) = H e ∧ ∑ j, (if j = a then 0 else (-r j).toNat • H j) = 0 := by
  have re : r e = 1 := by
    have h1 := hr e ea
    rw [ne, ite_eq_left rfl] at h1
    push_cast at h1
    omega
  have r0 : ∀ j, j ≠ a → j ≠ e → n j ≠ 0 → r j = 0 := fun j ja je hj => by
    have h1 := hr j ja
    rw [ite_eq_right je] at h1
    exact (mul_eq_zero.1 h1).resolve_right (by exact_mod_cast hj)
  constructor
  · rw [Finset.sum_eq_single e, ite_eq_right ea, re]
    · exact one_smul ℕ (H e)
    · intro j _ je
      split_ifs with ja
      · rfl
      · by_cases hj : n j = 0
        · rw [h0 j hj, smul_zero]
        · rw [r0 j ja je hj]
          exact zero_smul ℕ (H j)
    · simp
  · refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with ja
    · rfl
    · by_cases hj : n j = 0
      · rw [h0 j hj, smul_zero]
      · by_cases je : j = e
        · rw [je, re]
          exact zero_smul ℕ (H e)
        · rw [r0 j ja je hj]
          exact zero_smul ℕ (H j)

/-- The last string, sorted by its direction. -/
private theorem toNat_last {M : Type*} [AddCommMonoid M] {m : ι → ι → ℤ} {n : ι → ℕ} {a b f g : ι}
    (hfg : f ≠ a ∧ f ≠ b ∧ g ≠ a ∧ g ≠ b) (nf : n f = 1) (ng : n g = 1) (ne : f ≠ g)
    (hr : ∀ i j, i ≠ a → i ≠ b → j ≠ a → j ≠ b → m i j * ((n i : ℤ) * n j) =
      (if i = f then if j = g then 1 else 0 else 0) - if i = g then if j = f then 1 else 0 else 0) {G : ι → ι → M}
    (h0 : ∀ i j, n i = 0 ∨ n j = 0 → G i j = 0) :
    ∑ i, ∑ j, (if i = a ∨ i = b ∨ j = a ∨ j = b then 0 else (m i j).toNat • G i j) = G f g := by
  have key : ∀ i j, (if i = a ∨ i = b ∨ j = a ∨ j = b then 0 else (m i j).toNat • G i j) =
      if i = f then if j = g then G i j else 0 else 0 := fun i j => by
    by_cases h1 : i = f ∧ j = g
    · obtain ⟨rfl, rfl⟩ := h1
      rw [ite_eq_right (by tauto), ite_eq_left rfl, ite_eq_left rfl]
      have h2 := hr i j hfg.1 hfg.2.1 hfg.2.2.1 hfg.2.2.2
      rw [nf, ng, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right ne] at h2
      rw [show m i j = 1 by push_cast at h2; omega]
      exact one_smul ℕ (G i j)
    · rw [← ite_and, ite_eq_right h1]
      split_ifs with h2
      · rfl
      · push Not at h2
        by_cases h3 : n i = 0 ∨ n j = 0
        · rw [h0 i j h3, smul_zero]
        · push Not at h3
          have h4 := hr i j h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
          rw [← ite_and, ite_eq_right h1] at h4
          have h5 : (0 : ℤ) < (n i : ℤ) * n j := by
            exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero h3.1) (Nat.pos_of_ne_zero h3.2)
          have h6 : m i j ≤ 0 := by
            by_contra h6
            have h7 := mul_pos (not_le.1 h6) h5
            split_ifs at h4 <;> omega
          rw [Int.toNat_of_nonpos h6, zero_smul]
  simp_rw [key]
  rw [Finset.sum_congr rfl fun i _ => show (∑ j, if i = f then if j = g then G i j else 0 else 0) =
    if i = f then G i g else 0 by split_ifs <;> simp]
  simp

/-- Puts the charge `k` under light next to the other charges. -/
private def tag (α : ℤ) (x : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ := (x.1, x.2.1, x.2.2, α)

/-- The charges of a string if all branes of a stack have the same charge under light. -/
private theorem tagged (A B : Multiset (ℤ × ℤ × ℤ)) (α β : ℤ) :
    (A.map (tag α) ×ˢ B.map (tag β)).map (fun x => x.2 - x.1) =
      ((A ×ˢ B).map fun x => x.2 - x.1).map (tag (β - α)) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons x A ih =>
    rw [Multiset.map_cons, Multiset.cons_product, Multiset.cons_product, Multiset.map_add, ih, Multiset.map_add,
      Multiset.map_add]
    simp only [Multiset.map_map]
    rfl

/-- The strings of a set of this shape with fifteen fields have, charge by charge, the charges of one family. -/
private theorem weights_of_shape {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} (hm : ∀ i j, m j i = -m i j) {s t y : ℤ}
    {a b c d e f g : ι} (hS : SmallShape m n s t 1 a b c d e f g) (h1 : l b - l a = s * y)
    (h2 : l c - l a = 4 * (s * y) ∧ l d - l a = -(2 * (s * y)) ∨ l c - l a = -(2 * (s * y)) ∧ l d - l a = 4 * (s * y))
    (h3 : t * (l e - l b) = -(3 * y)) (h4 : l g - l f = 6 * y) :
    stringWeights m (lightWeights s a b n l) =
      (smFamily.weights : Multiset (ℤ × ℤ × ℤ × ℤ)).map fun w => (w.1, w.2.1, w.2.2.1, y * w.2.2.2) := by
  obtain ⟨⟨na, nb, nc, nd, n5⟩, hs, ht, ⟨ne, ca, cb, da, db, ea, eb, fa, fb, ga, gb⟩, ra, rb, rest, hlast⟩ := hS
  obtain ⟨-, -, fg, nf, ng⟩ := hlast.resolve_left fun h => one_ne_zero h.2
  have self : ∀ i, m i i = 0 := fun i => by
    have := hm i i
    omega
  obtain ⟨A, hA⟩ : ∃ A : Multiset (ℤ × ℤ × ℤ), A = {(-s, 0, 0), (s, -s, 0), (0, s, 0)} := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Multiset (ℤ × ℤ × ℤ), L = {(0, 0, 1), (0, 0, -1)} := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Multiset (ℤ × ℤ × ℤ), E = {(0, 0, 0)} := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Multiset (ℤ × ℤ × ℤ), Q = {(1, 0, 1), (1, 0, -1), (-1, 1, 1), (-1, 1, -1), (0, -1, 1),
    (0, -1, -1)} := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Multiset (ℤ × ℤ × ℤ), U = {(-1, 0, 0), (1, -1, 0), (0, 1, 0)} := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = lightWeights s a b n l := ⟨_, rfl⟩
  have Ba : B a = A.map (tag (l a)) := by
    rw [hB, lightWeights, ite_eq_left rfl, hA]
    rfl
  have Bb : B b = L.map (tag (l b)) := by
    rw [hB, lightWeights, ite_eq_right ne.symm, ite_eq_left rfl, hL]
    rfl
  have B1 : ∀ x, x ≠ a → x ≠ b → n x = 1 → B x = E.map (tag (l x)) := fun x xa xb nx => by
    rw [hB, lightWeights, ite_eq_right xa, ite_eq_right xb, nx, hE]
    rfl
  have B0 : ∀ x, n x = 0 → B x = 0 := fun x nx => by
    rw [hB, lightWeights, ite_eq_right (by rintro rfl; omega), ite_eq_right (by rintro rfl; omega), nx]
    rfl
  obtain ⟨G, hG⟩ : ∃ G : ι → ι → Multiset (ℤ × ℤ × ℤ × ℤ), G = fun i j => (B i ×ˢ B j).map fun x => x.2 - x.1 :=
    ⟨_, rfl⟩
  have G0 : ∀ i j, n i = 0 ∨ n j = 0 → G i j = 0 := fun i j h => by
    rw [hG]
    rcases h with h | h
    · simp only [B0 i h, Multiset.zero_product, Multiset.map_zero]
    · simp only [B0 j h, Multiset.product_zero, Multiset.map_zero]
  have Gab : G a b = ((A ×ˢ L).map fun x => x.2 - x.1).map (tag (l b - l a)) := by
    rw [hG]
    simp only
    rw [Ba, Bb, tagged]
  have Gba : G b a = ((L ×ˢ A).map fun x => x.2 - x.1).map (tag (l a - l b)) := by
    rw [hG]
    simp only
    rw [Ba, Bb, tagged]
  have Gax : ∀ x, x ≠ a → x ≠ b → n x = 1 → G a x = ((A ×ˢ E).map fun x => x.2 - x.1).map (tag (l x - l a)) :=
    fun x xa xb nx => by
      rw [hG]
      simp only
      rw [Ba, B1 x xa xb nx, tagged]
  have Gxa : ∀ x, x ≠ a → x ≠ b → n x = 1 → G x a = ((E ×ˢ A).map fun x => x.2 - x.1).map (tag (l a - l x)) :=
    fun x xa xb nx => by
      rw [hG]
      simp only
      rw [Ba, B1 x xa xb nx, tagged]
  have Gbe : G b e = L.map (tag (l e - l b)) := by
    rw [hG]
    simp only
    rw [Bb, B1 e ea eb n5, tagged, hL, hE]
    congr 1
    decide +kernel
  have Geb : G e b = L.map (tag (l b - l e)) := by
    rw [hG]
    simp only
    rw [Bb, B1 e ea eb n5, tagged, hL, hE]
    congr 1
  have Gfg : G f g = E.map (tag (l g - l f)) := by
    rw [hG]
    simp only
    rw [B1 f fa fb nf, B1 g ga gb ng, tagged, hE]
    congr 1
  have scale : ∀ (k : ℤ) (W : Multiset (ℤ × ℤ × ℤ)), (W.map (tag k)).map (fun w => (w.1, w.2.1, w.2.2.1, y * w.2.2.2)) =
      W.map (tag (y * k)) := fun k W => by
    rw [Multiset.map_map]
    rfl
  have fam : (smFamily.weights : Multiset (ℤ × ℤ × ℤ × ℤ)) = Q.map (tag 1) + (U.map (tag (-4)) + U.map (tag 2)) +
      L.map (tag (-3)) + E.map (tag 6) := by
    rw [hQ, hU, hL, hE]
    decide +kernel
  have goal : ∀ {X Y V : Multiset (ℤ × ℤ × ℤ × ℤ)}, X = Q.map (tag y) →
      Y = U.map (tag (-(4 * y))) + U.map (tag (2 * y)) → V = L.map (tag (-(3 * y))) →
      X + Y + V + G f g =
        (smFamily.weights : Multiset (ℤ × ℤ × ℤ × ℤ)).map fun w => (w.1, w.2.1, w.2.2.1, y * w.2.2.2) :=
    fun {X Y V} h5 h6 h7 => by
      rw [h5, h6, h7, Gfg, h4, fam]
      simp only [Multiset.map_add, scale]
      rw [mul_one, show y * -4 = -(4 * y) by ring, show y * 2 = 2 * y by ring, show y * -3 = -(3 * y) by ring,
        show y * 6 = 6 * y by ring]
  have start : stringWeights m B = ∑ i, ∑ j, (m i j).toNat • G i j := by
    rw [stringWeights, hG]
  have last := toNat_last ⟨fa, fb, ga, gb⟩ nf ng fg rest G0
  have weak : ∑ j, (if j = a then 0 else (m b j).toNat • G b j) + ∑ i, (if i = a then 0 else (m i b).toNat • G i b) =
      L.map (tag (-(3 * y))) := by
    have flip : ∀ i, (if i = a then 0 else (m i b).toNat • G i b) = if i = a then 0 else (-m b i).toNat • G i b :=
      fun i => by rw [hm b i]
    simp_rw [flip]
    rcases ht with rfl | rfl
    · rw [(toNat_second n5 ea rb fun j hj => G0 b j (Or.inr hj)).1,
        (toNat_second n5 ea rb fun j hj => G0 j b (Or.inl hj)).2, add_zero, Gbe,
        show l e - l b = -(3 * y) by linarith]
    · have rb' : ∀ j, j ≠ a → -m b j * (n j : ℤ) = if j = e then 1 else 0 := fun j hj => by
        rw [neg_mul, rb j hj]
        split_ifs <;> norm_num
      have h5 := (toNat_second n5 ea rb' (H := fun j => G b j) fun j hj => G0 b j (Or.inr hj)).2
      have h6 := (toNat_second n5 ea rb' (H := fun j => G j b) fun j hj => G0 j b (Or.inl hj)).1
      simp only [neg_neg] at h5
      rw [h5, h6, zero_add, Geb, show l b - l e = -(3 * y) by linarith]
  have flip : ∀ i, (m i a).toNat • G i a = (-m a i).toNat • G i a := fun i => by rw [hm a i]
  rw [← hB, start, split_two ne fun i => by rw [self]; exact zero_smul ℕ (G i i), last, weak]
  simp_rw [flip]
  rcases hs with rfl | rfl
  · have ra' : ∀ j, m a j * n j = (if j = b then 2 else 0) - (if j = c then 1 else 0) - if j = d then 1 else 0 := ra
    rw [(toNat_first nb nc nd cb db ra' fun j hj => G0 a j (Or.inr hj)).1,
      (toNat_first nb nc nd cb db ra' fun j hj => G0 j a (Or.inl hj)).2]
    refine goal ?_ ?_ rfl
    · rw [Gab, h1, one_mul, hA, hL, hQ]
      congr 1
    · have hEA : (E ×ˢ A).map (fun x => x.2 - x.1) = U := by
        rw [hE, hA, hU]
        decide +kernel
      rw [Gxa c ca cb nc, Gxa d da db nd, hEA]
      rcases h2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · rw [show l a - l c = -(4 * y) by linarith, show l a - l d = 2 * y by linarith]
      · rw [show l a - l c = 2 * y by linarith, show l a - l d = -(4 * y) by linarith, add_comm]
  · have ra' : ∀ j, -m a j * n j = (if j = b then 2 else 0) - (if j = c then 1 else 0) - if j = d then 1 else 0 :=
      fun j => by
        rw [neg_mul, ra j]
        split_ifs <;> norm_num
    have h5 := (toNat_first nb nc nd cb db ra' (H := fun j => G a j) fun j hj => G0 a j (Or.inr hj)).2
    have h6 := (toNat_first nb nc nd cb db ra' (H := fun j => G j a) fun j hj => G0 j a (Or.inl hj)).1
    simp only [neg_neg] at h5
    rw [h5, h6, add_comm (G a c + G a d)]
    refine goal ?_ ?_ rfl
    · rw [Gba, show l a - l b = y by linarith, hA, hL, hQ]
      congr 1
      decide +kernel
    · have hAE : (A ×ˢ E).map (fun x => x.2 - x.1) = U := by
        rw [hE, hA, hU]
        decide +kernel
      rw [Gax c ca cb nc, Gax d da db nd, hAE]
      rcases h2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · rw [show l c - l a = -(4 * y) by linarith, show l d - l a = 2 * y by linarith]
      · rw [show l c - l a = 2 * y by linarith, show l d - l a = -(4 * y) by linarith, add_comm]

/-- **Let strings between stacks of branes be all the matter, let the forces `SU(n)` of the stacks have no anomaly, and
let them keep some matter massless. Then there are at least fourteen matter fields.** Fourteen are enough
(`fourteen_fields_on_eight_branes`). As far as the forces `SU(n)` go, they are then those of one family without the
positron, or their mirror image (this is in the proof and not in the statement). No anomaly means here that as many
strings end as start on every stack of three or more branes, and that the number of doublets on every stack of two is
even (Witten's `SU(2)` anomaly). If that number could be odd, twelve fields would be enough (by hand). Light is not
asked for. If it has to act on all matter, fifteen are needed (`one_family_is_the_smallest_matter_iff`). -/
theorem lasting_matter_needs_fourteen_fields {m : ι → ι → ℤ} {n : ι → ℕ} (hm : ∀ i j, m j i = -m i j)
    (hb : ∀ i, 3 ≤ n i → ∑ j, m i j * n j = 0) (he : ∀ i, n i = 2 → (2 : ℤ) ∣ ∑ j, m i j * n j)
    (h : StaysMassless (stringsOnStacks m n)) : 14 ≤ (stringsOnStacks m n).card := by
  obtain ⟨a, b, ha, hb2, hab⟩ := (matter_lasts_iff hm hb).1 h
  by_contra h1
  have h2 := (rows_of_fifteen hm hb he ha hb2 hab (by omega)).2.2.2.2.2
  have h3 : 0 ≤ ∑ i, ∑ j, |if i = a ∨ i = b ∨ j = a ∨ j = b then 0 else m i j * ((n i : ℤ) * n j)| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  omega

/-- If light acts on all matter, there are at least fifteen fields, and with fifteen the matter is one family. -/
private theorem light_on_all_counts {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} (h : LastsWithLight m n l)
    (hl : LightActsOnAll m n l) :
    15 ≤ (stringsOnStacks m n).card ∧ ((stringsOnStacks m n).card = 15 → ∃ s y a b, (s = 1 ∨ s = -1) ∧ y ≠ 0 ∧
      n a = 3 ∧ n b = 2 ∧ stringWeights m (lightWeights s a b n l) =
        (smFamily.weights : Multiset (ℤ × ℤ × ℤ × ℤ)).map fun w => (w.1, w.2.1, w.2.2.1, y * w.2.2.2)) := by
  obtain ⟨a, b, ha, hb2, hab⟩ := (matter_lasts_iff h.turned h.no_anomaly).1 h.lasts
  have key : (stringsOnStacks m n).card ≤ 15 → (stringsOnStacks m n).card = 15 ∧ ∃ s y a b, (s = 1 ∨ s = -1) ∧ y ≠ 0 ∧
      n a = 3 ∧ n b = 2 ∧ stringWeights m (lightWeights s a b n l) =
        (smFamily.weights : Multiset (ℤ × ℤ × ℤ × ℤ)).map fun w => (w.1, w.2.1, w.2.2.1, y * w.2.2.2) := fun hT => by
    obtain ⟨s, t, r, c, d, e, f, g, hS⟩ := shape_of_fifteen h.turned h.no_anomaly h.even_doublets ha hb2 hab hT
    obtain ⟨e1, e2, e3⟩ := light_of_shape h hS
    have hq : l b - l a ≠ 0 := sub_ne_zero.2 (hl a b hab (by omega) (by omega)).symm
    obtain ⟨hn, hs, ht, -, -, -, -, hlast⟩ := id hS
    have ss : s * s = 1 := by rcases hs with h4 | h4 <;> rw [h4] <;> norm_num
    have tt : t * t = 1 := by rcases ht with h4 | h4 <;> rw [h4] <;> norm_num
    have r3 : (r * (l g - l f)) ^ 3 = r * (l g - l f) ^ 3 := by
      rcases hlast with ⟨-, h4⟩ | ⟨-, h4, -⟩ <;> rw [h4] <;> ring
    obtain ⟨h5, h6⟩ := charges_by_fermat hs ht hq e1 e2 (r3.symm ▸ e3)
    have s0 : s ≠ 0 := by rintro rfl; norm_num at ss
    rcases hlast with ⟨-, h7⟩ | ⟨h15, h7, -⟩
    · rw [h7, zero_mul] at h6
      exact absurd h6.symm (mul_ne_zero (mul_ne_zero (by norm_num) s0) hq)
    · subst h7
      rw [one_mul] at h6
      have hy : s * (s * (l b - l a)) = l b - l a := by rw [← mul_assoc, ss, one_mul]
      refine ⟨h15, s, s * (l b - l a), a, b, hs, mul_ne_zero s0 hq, hn.1, hn.2.1,
        weights_of_shape h.turned hS hy.symm ?_ ?_ ?_⟩
      · rw [hy]
        exact h5
      · linear_combination e2
      · rw [h6]
        ring
  refine ⟨?_, fun h1 => (key h1.le).2⟩
  by_contra h1
  have := (key (by omega)).1
  omega

/-- One family meets the demands, and light acts on all of it. -/
private theorem one_family_all_charged : ∃ (m : Fin 4 → Fin 4 → ℤ) (n : Fin 4 → ℕ) (l : Fin 4 → ℤ),
    LastsWithLight m n l ∧ LightActsOnAll m n l ∧ (stringsOnStacks m n).card = 15 := by
  have h3 : CarriesFamiliesWithLight 1 0 1 ![![0, 1, -1, -1], ![-1, 0, 0, 1], ![1, 0, 0, -1], ![1, -1, 1, 0]]
      (![3, 2, 1, 1] : Fin 4 → ℕ) (![-1, 0, 3, -3] : Fin 4 → ℤ) 0 1 2 3 := by
    unfold CarriesFamiliesWithLight
    decide +kernel
  have h2 := families_with_light_pass one_ne_zero one_ne_zero (by decide +kernel) h3
  refine ⟨_, _, _, h2, ?_, (one_family_count h2 (Or.inl rfl) (Or.inl rfl) one_ne_zero h3).1⟩
  unfold LightActsOnAll
  decide +kernel

/-- **Take all sets of stacks with light in which strings between the stacks are the only matter, neither light nor the
forces `SU(n)` have an anomaly, the forces `SU(n)` alone keep some matter massless, and light acts on all matter. The
sets with the fewest matter fields are exactly those whose matter is one family of the Standard Model or its mirror
image, with all hypercharges.** They have fifteen matter fields. Nothing else is counted, neither the branes nor the
forces, and no number of our world is among the hypotheses. The statement compares the charges of all strings under the
strong force, the weak force and light with those of `smFamily`, where light is `6Y` times a unit `y`. For `s = -1`
colour is turned over in `lightWeights`, so the matter is the mirror image of a family. The strings of the antiquarks,
of the leptons' doublet and of the positron may end on up to five different single branes. The charges come from
Fermat's last theorem for cubes (`fermatLastTheoremThree` in Mathlib), as N. Lohitsiri and D. Tong found for one family
that is put in (SciPost Phys. 8 (2020), 009). If light also had to have no anomaly together with gravity, simple algebra
would do in its place (by hand). One family also closes up exactly if empty places are added
(`families_close_with_empty_places`), so the closing would change nothing here. But the rule was put together after the
answer was known. That light acts on all matter is a choice. Without it fourteen fields are enough
(`fourteen_fields_on_eight_branes`). And our world has three families and a Higgs field. Any number of families meets
the demands (`families_with_light_pass`), and more than one is just not the smallest. -/
theorem one_family_is_the_smallest_matter_iff {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} (h : LastsWithLight m n l)
    (hl : LightActsOnAll m n l) :
    (∃ s y a b, (s = 1 ∨ s = -1) ∧ y ≠ 0 ∧ n a = 3 ∧ n b = 2 ∧ stringWeights m (lightWeights s a b n l) =
        (smFamily.weights : Multiset (ℤ × ℤ × ℤ × ℤ)).map fun w => (w.1, w.2.1, w.2.2.1, y * w.2.2.2)) ↔
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {m' : κ → κ → ℤ} {n' : κ → ℕ} {l' : κ → ℤ}, LastsWithLight m' n' l' →
        LightActsOnAll m' n' l' → (stringsOnStacks m n).card ≤ (stringsOnStacks m' n').card := by
  constructor
  · rintro ⟨s, y, a, b, -, -, na, nb, hW⟩ κ _ _ m' n' l' h' hl'
    have cards : ∀ j, (lightWeights s a b n l j).card = n j := fun j => by
      rw [lightWeights, Multiset.card_map]
      split_ifs with h1 h2
      · rw [h1, na]
        rfl
      · rw [h2, nb]
        rfl
      · exact Multiset.card_replicate _ _
    have h1 : (stringWeights m (lightWeights s a b n l)).card = (stringsOnStacks m n).card := by
      rw [card_strings, stringWeights]
      simp [Multiset.card_sum, cards]
    rw [← h1, hW, Multiset.card_map]
    exact (light_on_all_counts h' hl').1
  · intro h1
    obtain ⟨m', n', l', h2, h3, h4⟩ := one_family_all_charged
    obtain ⟨h5, h6⟩ := light_on_all_counts h hl
    exact h6 (le_antisymm ((h1 h2 h3).trans_eq h4) h5)

end LastingMatter

/-! ### The smallest closing sets with lasting matter and light

Now let the numbers of strings come from charges, as in the sections on pieces that close up exactly. The place `i` has
the charge `(p i, q i)`, a pair of whole numbers, and `p i * q j - q i * p j` strings run from `i` to `j`. A round trip
past all places changes nothing (`roundTrip`). Places may be empty, but they count in the round trip. Earlier sections
also asked that the charges of all branes add up to zero. Here only the weaker demand is made that the forces `SU(n i)`,
and later light too, have no anomaly.

Again let the forces `SU(n i)` keep some matter massless. Then at least four places and at least six branes are needed
(`smallest_closing_set`). Look for as few places and as few branes as possible, which can be had at the same time, and
then for as few matter fields as possible. The sets found in this way carry three copies of the quark fields of one
family, or of their mirror image, and three further weak doublets (`smallest_closing_set_iff`). The three comes from an
equation. Let `K` strings run between the stack of three branes and that of two, and `T` between the stack of two and
the single brane. The strong force has no anomaly, so `2 K` strings run between the stack of three and the single brane.
Closing up then says `5 K² + T² = 2 K² T`. In positive whole numbers this has only the solutions `K = 3` with `T = 3` or
`T = 15`.

With light as well at least seven branes are needed (`smallest_closing_set_with_light`). The sets found in the same way
carry three families of the Standard Model, or of its mirror image, with all hypercharges, and three pairs of fields
like those of the Higgs field (`smallest_closing_set_with_light_iff`).

The three rests on the count of the places. It also comes out if the places are not counted but each of them has to hold
a brane (`smallest_closing_set_with_every_place_filled_iff`). Each of these two demands is enough by itself, but with
neither of them the three does not come out. Empty places bring no matter and no force, and any set closes up if enough
of them are added. So any number of families closes up on seven branes (`families_close_with_empty_places`). If only the
branes and then the matter fields are counted, one family is the smallest set that closes up
(`smallest_closing_set_with_free_places_iff`), just as it is without the closing (`one_family_is_the_smallest_iff`). And
with more branes, eight places that all hold some can carry any number of families too
(`any_number_of_families_on_eight_pieces`).

This does not explain our world either. That places close up exactly, and that they are as few as possible or all
filled, are choices. It was known from earlier sections that four pieces that close up carry families only in threes, so
the three is no surprise here. The demand that all charges add up to zero was replaced by the weaker one after it had
been tried. Sets with four places, seven branes and `165` matter fields are left out only because they have more fields.
In the set with six branes, and in one of the two kinds with seven, the charges of all branes do not add up to zero (by
hand). In a closed hidden space something else would have to carry the rest. How the three pairs and the quarks and
leptons get their masses is not asked, and no strength of a force follows. Nobody has seen hidden directions. -/

section ClosingWithLastingMatter

/-- Places that close up exactly and carry lasting matter. The place `i` has the charge `(p i, q i)` and `n i` branes,
or none, and `p i * q j - q i * p j` strings run from `i` to `j`. -/
structure ClosesWithLastingMatter {k : ℕ} (p q : Fin k → ℤ) (n : Fin k → ℕ) : Prop where
  /-- A round trip past all places, in their order, changes nothing. -/
  closes : roundTrip p q (List.finRange k) = 1
  /-- On every stack of three or more branes as many strings end as start, so its force has no anomaly. -/
  no_anomaly : ∀ i, 3 ≤ n i → ∑ j, (p i * q j - q i * p j) * n j = 0
  /-- The forces `SU(n i)` keep some matter massless. -/
  lasts : StaysMassless (stringsOnStacks (fun i j => p i * q j - q i * p j) n)

/-- The stacks `a`, `b` and `c` hold `3`, `2` and `1` branes, and all other places are empty. The strings are the quark
fields of `u` families and `t` weak doublets: `u` strings from `a` to `b` (the left-handed quarks), `2 * u` from `c` to
`a` (the antiquarks, whose two kinds look alike without light) and `t` from `b` to `c`. If `u` is negative, the quark
fields are those of `-u` mirror images, and if `t` is negative, the doublets run the other way. -/
def CarriesQuarks {ι : Type*} (u t : ℤ) (p q : ι → ℤ) (n : ι → ℕ) (a b c : ι) : Prop :=
  (n a = 3 ∧ n b = 2 ∧ n c = 1 ∧ ∀ j, j ≠ a → j ≠ b → j ≠ c → n j = 0) ∧
    p a * q b - q a * p b = u ∧ p c * q a - q c * p a = 2 * u ∧ p b * q c - q b * p c = t

/-- The equation behind the three families of quark fields. -/
private theorem five_and_square {X T : ℤ} (hX : 0 < X) (hT : 0 ≤ T)
    (h : X ^ 2 + T ^ 2 + (2 * X) ^ 2 = X * T * (2 * X)) : X = 3 ∧ (T = 3 ∨ T = 15) := by
  obtain ⟨r, rfl⟩ : X ∣ T := by
    refine (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨2 * T - 5, ?_⟩
    linear_combination h
  have h1 : r * (2 * X - r) = 5 := by
    have h2 : X ^ 2 * (r * (2 * X - r) - 5) = 0 := by linear_combination -h
    have h3 := (mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 hX.ne')
    linarith
  have hr : 0 ≤ r := by
    by_contra h2
    push Not at h2
    nlinarith
  have h5 : r ≤ 5 := Int.le_of_dvd (by norm_num) ⟨_, h1.symm⟩
  interval_cases r
  · omega
  · constructor <;> omega
  · omega
  · omega
  · omega
  · constructor <;> omega

/-- **Let places close up exactly, let strings between them be all the matter, let no force `SU(n)` with `n ≥ 3` have an
anomaly, and let the forces `SU(n)` keep some matter massless. Then there are at least four places and at least six
branes. With four places and six branes the stacks hold three, two, one and no brane, and the strings are the quark
fields of three families, or of three mirror images, and three or fifteen further weak doublets.** The numbers of
strings come from the charges of the places, as in `ClosesWithLastingMatter`. The three is the only solution of the
equation `5 K² + T² = 2 K² T` for the numbers of strings, with `T = 3` or `T = 15`. There is no light here, so the two
kinds of antiquarks look alike. -/
theorem smallest_closing_set {k : ℕ} {p q : Fin k → ℤ} {n : Fin k → ℕ} (h : ClosesWithLastingMatter p q n) :
    4 ≤ k ∧ 6 ≤ ∑ j, n j ∧ (k = 4 → ∑ j, n j = 6 → ∃ a b c u t, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      CarriesQuarks u t p q n a b c ∧ |u| = 3 ∧ (|t| = 3 ∨ |t| = 15)) := by
  have ha : ∀ i j, p j * q i - q j * p i = -(p i * q j - q i * p j) := fun i j => by ring
  have key := six_branes_with_lasting_matter_iff ha h.no_anomaly
  obtain ⟨i, j, -, -, hij⟩ := (matter_lasts_iff ha h.no_anomaly).1 h.lasts
  have h4 := (fewest_pieces_close h.closes (List.mem_finRange i) (List.mem_finRange j) hij).1
  rw [List.length_finRange] at h4
  refine ⟨h4, key.1 h.lasts, fun hk h6 => ?_⟩
  subst hk
  obtain ⟨a, b, c, hab, hac, hbc, hn, hu, hca⟩ := key.2.1 ⟨h.lasts, h6⟩
  have h7 := triple_sizes h.closes hab hbc hac
  have h8 : |p a * q c - q a * p c| = 2 * |p a * q b - q a * p b| := by
    rw [← abs_neg, ← ha a c, hca, abs_mul, abs_two]
  rw [← sq_abs (p a * q b - q a * p b), ← sq_abs (p b * q c - q b * p c), ← sq_abs (p a * q c - q a * p c), h8] at h7
  obtain ⟨h9, h10⟩ := five_and_square (abs_pos.2 hu) (abs_nonneg _) h7
  exact ⟨a, b, c, _, _, hab, hac, hbc, ⟨hn, rfl, hca, rfl⟩, h9, h10⟩

/-- The number of matter fields of `CarriesQuarks`. -/
private theorem quark_fields {p q : Fin 4 → ℤ} {n : Fin 4 → ℕ} {a b c : Fin 4} {u t : ℤ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (h : CarriesQuarks u t p q n a b c) : matterFields p q n = 12 * |u| + 2 * |t| := by
  obtain ⟨⟨na, nb, nc, n0⟩, h1, h2, h3⟩ := h
  have ha : ∀ i j, |p j * q i - q j * p i| = |p i * q j - q i * p j| := fun i j => by
    rw [← abs_neg]
    congr 1
    ring
  have self : ∀ i, |p i * q i - q i * p i| = 0 := fun i => by rw [mul_comm, sub_self, abs_zero]
  have zero : ∀ x ∈ Finset.univ \ {a, b, c}, n x = 0 := fun x hx => by
    have hx' : x ≠ a ∧ x ≠ b ∧ x ≠ c := by simpa using hx
    exact n0 x hx'.1 hx'.2.1 hx'.2.2
  have h4 := two_matterFields p q n
  have inner : ∀ j, ∑ k, |p j * q k - q j * p k| * ((n j : ℤ) * n k) = |p j * q a - q j * p a| * ((n j : ℤ) * 3) +
      |p j * q b - q j * p b| * ((n j : ℤ) * 2) + |p j * q c - q j * p c| * ((n j : ℤ) * 1) := fun j => by
    rw [sum_on_three hab hac hbc, Finset.sum_eq_zero fun x hx => by rw [zero x hx, Nat.cast_zero, mul_zero, mul_zero],
      na, nb, nc, add_zero]
    norm_num
  simp_rw [inner] at h4
  rw [sum_on_three hab hac hbc, Finset.sum_eq_zero fun x hx => by
    rw [zero x hx, Nat.cast_zero, zero_mul, zero_mul, zero_mul, mul_zero, mul_zero, mul_zero, add_zero, add_zero],
    na, nb, nc, self, self, self, ha a b, ha b c, h1, h2, h3, ha c a, h2, abs_mul, abs_two] at h4
  push_cast at h4
  linarith

/-- **Four places with stacks of three, two, one and no brane can close up exactly and carry the quark fields of three
families with three further weak doublets, and also with fifteen.** So both cases of `smallest_closing_set` occur. -/
theorem both_doublet_numbers_close :
    (∃ (p q : Fin 4 → ℤ) (n : Fin 4 → ℕ), ClosesWithLastingMatter p q n ∧ ∃ a b c, CarriesQuarks 3 3 p q n a b c) ∧
      ∃ (p q : Fin 4 → ℤ) (n : Fin 4 → ℕ), ClosesWithLastingMatter p q n ∧ ∃ a b c, CarriesQuarks 3 15 p q n a b c := by
  constructor
  · refine ⟨![0, -1, -2, 1], ![3, -2, -1, -1], ![1, 0, 3, 2], ⟨by decide +kernel, by decide +kernel, ?_⟩, 2, 3, 0, ?_⟩
    · exact (matter_lasts_iff (fun i j => by ring) (by decide +kernel)).2 ⟨2, 3, by decide, by decide, by decide⟩
    · unfold CarriesQuarks
      decide +kernel
  · refine ⟨![-1, -3, 1, -1], ![-1, 0, -2, 5], ![0, 1, 3, 2], ⟨by decide +kernel, by decide +kernel, ?_⟩, 2, 3, 1, ?_⟩
    · exact (matter_lasts_iff (fun i j => by ring) (by decide +kernel)).2 ⟨2, 3, by decide, by decide, by decide⟩
    · unfold CarriesQuarks
      decide +kernel

/-- The three stacks of `CarriesQuarks` are different places. -/
private theorem quarks_apart {ι : Type*} {u t : ℤ} {p q : ι → ℤ} {n : ι → ℕ} {a b c : ι}
    (h : CarriesQuarks u t p q n a b c) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨⟨na, nb, nc, -⟩, -⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> omega

/-- The stacks of `CarriesQuarks` hold six branes. -/
private theorem quarks_six {k : ℕ} {u t : ℤ} {p q : Fin k → ℤ} {n : Fin k → ℕ} {a b c : Fin k}
    (h : CarriesQuarks u t p q n a b c) : ∑ j, n j = 6 := by
  obtain ⟨hab, hac, hbc⟩ := quarks_apart h
  obtain ⟨⟨na, nb, nc, n0⟩, -⟩ := h
  have h5 : ∑ l ∈ Finset.univ \ {a, b, c}, n l = 0 := Finset.sum_eq_zero fun l hl => by
    have hl' : l ≠ a ∧ l ≠ b ∧ l ≠ c := by simpa using hl
    exact n0 l hl'.1 hl'.2.1 hl'.2.2
  rw [sum_on_three hab hac hbc, na, nb, nc, h5]

/-- **Take all sets of places that close up exactly, in which strings between the places are the only matter, no force
`SU(n)` with `n ≥ 3` has an anomaly and the forces `SU(n)` keep some matter massless. The smallest of them have as few
places and as few branes as possible, and then as few matter fields as possible. They are exactly the sets on four
places that carry the quark fields of three families, or of three mirror images, and three further weak doublets.** No
set of this kind has fewer places, and none has fewer branes, so these two counts do not compete. There are `42` matter
fields, and they are what the strong or the weak force acts on in three families. One of the four places is empty. The
closing rule and the count of the places are choices that were made knowing the answer. With more places, which may be
empty, one copy closes up as well (`further_pieces_close_any_set`). -/
theorem smallest_closing_set_iff {k : ℕ} {p q : Fin k → ℤ} {n : Fin k → ℕ} (h : ClosesWithLastingMatter p q n) :
    (k = 4 ∧ ∃ a b c u t, CarriesQuarks u t p q n a b c ∧ |u| = 3 ∧ |t| = 3) ↔
      ∀ {k' : ℕ} {p' q' : Fin k' → ℤ} {n' : Fin k' → ℕ}, ClosesWithLastingMatter p' q' n' →
        k ≤ k' ∧ ∑ j, n j ≤ ∑ j, n' j ∧
          (k = k' → ∑ j, n j = ∑ j, n' j → matterFields p q n ≤ matterFields p' q' n') := by
  constructor
  · rintro ⟨rfl, a, b, c, u, t, hq, hu, ht⟩ k' p' q' n' h'
    obtain ⟨h4, h6, h7⟩ := smallest_closing_set h'
    obtain ⟨hab, hac, hbc⟩ := quarks_apart hq
    refine ⟨h4, (quarks_six hq).trans_le h6, ?_⟩
    rintro rfl h8
    obtain ⟨a', b', c', u', t', hab', hac', hbc', hq', hu', ht'⟩ := h7 rfl (h8.symm.trans (quarks_six hq))
    rw [quark_fields hab hac hbc hq, quark_fields hab' hac' hbc' hq', hu, ht, hu']
    rcases ht' with h9 | h9
    · rw [h9]
    · rw [h9]
      norm_num
  · intro h1
    obtain ⟨⟨p', q', n', h', a', b', c', hq'⟩, -⟩ := both_doublet_numbers_close
    obtain ⟨h4, h6, h7⟩ := h1 h'
    obtain ⟨g4, g6, g7⟩ := smallest_closing_set h
    obtain rfl : k = 4 := by omega
    rw [quarks_six hq'] at h6 h7
    obtain ⟨a, b, c, u, t, hab, hac, hbc, hq, hu, ht⟩ := g7 rfl (by omega)
    refine ⟨rfl, a, b, c, u, t, hq, hu, ht.resolve_right fun h9 => ?_⟩
    have h8 := h7 rfl (quarks_six hq)
    obtain ⟨hab', hac', hbc'⟩ := quarks_apart hq'
    rw [quark_fields hab hac hbc hq, quark_fields hab' hac' hbc' hq', hu, h9] at h8
    norm_num at h8

/-- Places that close up exactly and carry lasting matter and light: the demands of `LastsWithLight` with
`p i * q j - q i * p j` strings from `i` to `j`, and the closing rule. -/
structure ClosesWithLight {k : ℕ} (p q : Fin k → ℤ) (n : Fin k → ℕ) (l : Fin k → ℤ) : Prop
    extends LastsWithLight (fun i j => p i * q j - q i * p j) n l where
  /-- A round trip past all places, in their order, changes nothing. -/
  closes : roundTrip p q (List.finRange k) = 1

/-- The strings and the charges of light as they come out of the closing rule, with a sign `τ` for the two kinds. -/
private def Twisted {ι : Type*} (u τ y : ℤ) (p q : ι → ℤ) (n : ι → ℕ) (l : ι → ℤ) (a b c d : ι) : Prop :=
  (∀ j, j = a ∨ j = b ∨ j = c ∨ j = d) ∧ (n a = 3 ∧ n b = 2 ∧ n c = 1 ∧ n d = 1) ∧
    (p a * q b - q a * p b = u ∧ p c * q a - q c * p a = u ∧ p d * q a - q d * p a = u ∧
      p b * q c - q b * p c = τ * u ∧ p b * q d - q b * p d = 2 * (τ * u) ∧ p d * q c - q d * p c = τ * u) ∧
    l b - l a = y ∧ l c - l b = 3 * τ * y ∧ l b - l d = 3 * τ * y

/-- If the numbers of strings come from charges, the anomaly of light by itself splits into simple factors. -/
private theorem cubic_splits {K α β γ δ ε A C D : ℤ} (h1 : 2 * K + α + β = 0) (h2 : K * ε - α * δ + β * γ = 0)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hK : K ≠ 0) (hD : D ≠ 0) (e1 : α * C + β * D = 0) (e2 : 3 * K * A = γ * C + δ * D)
    (e3 : 6 * K * (-A) ^ 3 + 3 * α * (C - A) ^ 3 + 3 * β * (D - A) ^ 3 + 2 * γ * C ^ 3 + 2 * δ * D ^ 3 +
      ε * (D - C) ^ 3 = 0) : α = β ∨ γ + δ = 3 * K := by
  have hα' : (α : ℚ) ≠ 0 := by exact_mod_cast hα
  have hβ' : (β : ℚ) ≠ 0 := by exact_mod_cast hβ
  have hK' : (K : ℚ) ≠ 0 := by exact_mod_cast hK
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have h1' : 2 * (K : ℚ) + α + β = 0 := by exact_mod_cast h1
  have h2' : (K : ℚ) * ε - α * δ + β * γ = 0 := by exact_mod_cast h2
  have e1' : (α : ℚ) * C + β * D = 0 := by exact_mod_cast e1
  have e2' : 3 * (K : ℚ) * A = γ * C + δ * D := by exact_mod_cast e2
  have e3' : 6 * (K : ℚ) * (-A) ^ 3 + 3 * α * (C - A) ^ 3 + 3 * β * (D - A) ^ 3 + 2 * γ * C ^ 3 + 2 * δ * D ^ 3 +
      ε * (D - C) ^ 3 = 0 := by exact_mod_cast e3
  obtain ⟨s, hs⟩ : ∃ s : ℚ, (D : ℚ) = -α * s := ⟨-D / α, by field_simp⟩
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hD' (by rw [hs, mul_zero])
  have hC : (C : ℚ) = β * s := by
    have h3 : (α : ℚ) * (C - β * s) = 0 := by rw [hs] at e1'; linear_combination e1'
    linarith [(mul_eq_zero.1 h3).resolve_left hα']
  have hA : (A : ℚ) = -ε * s / 3 := by
    have h3 : (K : ℚ) * (3 * A + ε * s) = 0 := by rw [hs, hC] at e2'; linear_combination e2' + s * h2'
    linarith [(mul_eq_zero.1 h3).resolve_left hK']
  rw [hs, hC, hA] at e3'
  have h4 : (2 * s ^ 3 * α * β) * ((β - α) * (γ + δ - 3 * K)) = 0 := by
    linear_combination e3' + s ^ 3 * (3 * α - ε) * (3 * β + ε) * (3 * α - 3 * β + ε) / 9 * h1' -
      2 * s ^ 3 * (α ^ 2 - α * β + β ^ 2) * h2'
  have h5 : (2 * s ^ 3 * α * β) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 hs0)) hα') hβ'
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left h5) with h6 | h6
  · left
    have : (α : ℚ) = β := by linarith
    exact_mod_cast this
  · right
    have : (γ : ℚ) + δ = 3 * K := by linarith
    exact_mod_cast this

/-- The equation for the stack of two and one of the single branes. -/
private theorem two_and_square {X T : ℤ} (hX : 0 < X) (hT : 0 ≤ T) (h : X ^ 2 + T ^ 2 + X ^ 2 = X * T * X) :
    X = 3 ∧ (T = 3 ∨ T = 6) := by
  obtain ⟨r, rfl⟩ : X ∣ T := by
    refine (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨T - 2, ?_⟩
    linear_combination h
  have h1 : r * (X - r) = 2 := by
    have h2 : X ^ 2 * (r * (X - r) - 2) = 0 := by linear_combination -h
    have h3 := (mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 hX.ne')
    linarith
  have hr : 0 ≤ r := by
    by_contra h2
    push Not at h2
    nlinarith
  have h5 : r ≤ 2 := Int.le_of_dvd (by norm_num) ⟨_, h1.symm⟩
  interval_cases r
  · omega
  · constructor <;> omega
  · constructor <;> omega

/-- The numbers of strings fix the charges of light up to their unit. -/
private theorem light_of_families {p q : Fin 4 → ℤ} {n : Fin 4 → ℕ} {l : Fin 4 → ℤ} {a b c d : Fin 4} {u τ : ℤ}
    (h : ClosesWithLight p q n l) (hu : u ≠ 0) (hτ : τ = 1 ∨ τ = -1)
    (hall : ∀ j, j = a ∨ j = b ∨ j = c ∨ j = d) (hn : n a = 3 ∧ n b = 2 ∧ n c = 1 ∧ n d = 1)
    (har : p a * q b - q a * p b = u ∧ p c * q a - q c * p a = u ∧ p d * q a - q d * p a = u ∧
      p b * q c - q b * p c = τ * u ∧ p b * q d - q b * p d = 2 * (τ * u) ∧ p d * q c - q d * p c = τ * u) :
    ∃ y, y ≠ 0 ∧ Twisted u τ y p q n l a b c d := by
  obtain ⟨na, nb, nc, nd⟩ := hn
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := har
  have hab : a ≠ b := by rintro rfl; omega
  have hac : a ≠ c := by rintro rfl; omega
  have had : a ≠ d := by rintro rfl; omega
  have hbc : b ≠ c := by rintro rfl; omega
  have hbd : b ≠ d := by rintro rfl; omega
  have hcd : c ≠ d := by
    rintro rfl
    have : τ * u = 0 := by rw [← h6]; ring
    rcases hτ with rfl | rfl <;> omega
  have ma : ∑ j, (p a * q j - q a * p j) * (n j : ℤ) * (l j - l a) = 0 := h.mixed a (by omega)
  have mb : ∑ j, (p b * q j - q b * p j) * (n j : ℤ) * (l j - l b) = 0 := h.mixed b (by omega)
  rw [sum_over_four hall hab hac had hbc hbd hcd, na, nb, nc, nd] at ma mb
  have h2' : p a * q c - q a * p c = -u := by rw [← h2]; ring
  have h3' : p a * q d - q a * p d = -u := by rw [← h3]; ring
  have h1' : p b * q a - q b * p a = -u := by rw [← h1]; ring
  rw [h1, h2', h3'] at ma
  rw [h1', h4, h5] at mb
  push_cast at ma mb
  have e1 : (l c - l b) + (l d - l b) = 0 := by
    have : u * ((l c - l b) + (l d - l b)) = 0 := by linear_combination -ma
    exact (mul_eq_zero.1 this).resolve_left hu
  have e2 : 3 * (l a - l b) = τ * (l d - l b) := by
    have : u * (3 * (l a - l b) - τ * (l d - l b)) = 0 := by linear_combination -mb + τ * u * e1
    linarith [(mul_eq_zero.1 this).resolve_left hu]
  refine ⟨l b - l a, fun h0 => ?_, hall, ⟨na, nb, nc, nd⟩, ⟨h1, h2, h3, h4, h5, h6⟩, rfl, ?_, ?_⟩
  · have e3 : l a = l b := by linarith
    have e4 : l d = l b := by
      rw [e3] at e2
      rcases hτ with rfl | rfl <;> linarith
    have e5 : l c = l b := by linarith
    have all : ∀ j, l j = l b := fun j => by
      rcases hall j with rfl | rfl | rfl | rfl
      exacts [e3, rfl, e5, e4]
    obtain ⟨i, j, -, -, -, hij⟩ := h.acts
    exact hij ((all i).trans (all j).symm)
  · rcases hτ with rfl | rfl <;> linarith
  · rcases hτ with rfl | rfl <;> linarith

/-- Four different places out of four are all places. -/
private theorem four_of_four : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ j, j = a ∨ j = b ∨ j = c ∨ j = d := by
  decide +kernel

/-- The finite step from the sizes of the numbers of strings to their signs. -/
private theorem signs_of_sizes {K γ δ ε : ℤ} (hK3 : |K| = 3) (hγ : |γ| = 3 ∨ |γ| = 6) (hδ : |δ| = 3 ∨ |δ| = 6)
    (hε' : |ε| = 3 ∨ |ε| = 6) (hε : ε = γ - δ) (ev : (2 : ℤ) ∣ 3 * K + γ + δ) :
    ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧
      (γ = τ * K ∧ δ = 2 * (τ * K) ∧ -ε = τ * K ∨ δ = τ * K ∧ γ = 2 * (τ * K) ∧ ε = τ * K) := by
  have k3 : K = 3 ∨ K = -3 := eq_or_eq_neg_of_abs_eq hK3
  have g3 : γ = 3 ∨ γ = -3 ∨ γ = 6 ∨ γ = -6 := by
    rcases hγ with h | h <;> rcases eq_or_eq_neg_of_abs_eq h with h | h <;> simp [h]
  have d3 : δ = 3 ∨ δ = -3 ∨ δ = 6 ∨ δ = -6 := by
    rcases hδ with h | h <;> rcases eq_or_eq_neg_of_abs_eq h with h | h <;> simp [h]
  have s3 : ε = 3 ∨ ε = -3 ∨ ε = 6 ∨ ε = -6 := by
    rcases hε' with h | h <;> rcases eq_or_eq_neg_of_abs_eq h with h | h <;> simp [h]
  clear hK3 hγ hδ hε'
  rcases k3 with rfl | rfl <;> rcases g3 with rfl | rfl | rfl | rfl <;> rcases d3 with rfl | rfl | rfl | rfl <;>
    first
    | (exfalso; omega)
    | exact ⟨1, by norm_num, by omega⟩
    | exact ⟨-1, by norm_num, by omega⟩

/-- Seven branes whose charges add up to zero. -/
private theorem seven_if_balanced {p q : Fin 4 → ℤ} {n : Fin 4 → ℕ} {l : Fin 4 → ℤ} (h : ClosesWithLight p q n l)
    (h7 : ∑ j, n j = 7) (hn : ∀ j, 1 ≤ n j) (hne : ∃ j k, p j * q k - q j * p k ≠ 0)
    (hP : ∑ j, (n j : ℤ) * p j = 0) (hQ : ∑ j, (n j : ℤ) * q j = 0) :
    (∃ a b c d u τ y, |u| = 3 ∧ (τ = 1 ∨ τ = -1) ∧ y ≠ 0 ∧ Twisted u τ y p q n l a b c d) ∨
      matterFields p q n = 165 := by
  rcases lists_below_ten_branes h.closes hne hP hQ hn with ⟨⟨u, a', b', c', d', hu, hall', hn', har'⟩, -⟩ |
    ⟨⟨e, he⟩, -⟩ | ⟨-, h165⟩ | ⟨h10, -⟩
  · left
    have hu0 : u ≠ 0 := by
      rintro rfl
      norm_num at hu
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := har'
    obtain ⟨y, hy, hC⟩ := light_of_families h hu0 (Or.inl rfl) hall' hn'
      ⟨r1, r2, r3, by rw [one_mul, r4], by rw [one_mul, r5], by rw [one_mul, r6]⟩
    exact ⟨a', b', c', d', u, 1, y, hu, Or.inl rfl, hy, hC⟩
  · exfalso
    have h6 : ∑ j, n j = 6 := by
      rw [← Equiv.sum_comp e]
      simp_rw [he]
      decide
    omega
  · exact Or.inr h165
  · omega

/-- What is left with four places and seven branes. -/
private theorem seven_closing {p q : Fin 4 → ℤ} {n : Fin 4 → ℕ} {l : Fin 4 → ℤ} (h : ClosesWithLight p q n l)
    (h7 : ∑ j, n j = 7) :
    (∃ a b c d u τ y, |u| = 3 ∧ (τ = 1 ∨ τ = -1) ∧ y ≠ 0 ∧ Twisted u τ y p q n l a b c d) ∨
      matterFields p q n = 165 := by
  have ha : ∀ i j, p j * q i - q j * p i = -(p i * q j - q i * p j) := fun i j => by ring
  obtain ⟨a, b, c, d, ⟨hab, hac, had, hbc, hbd, hcd⟩, ⟨na, nb, nc, nd⟩, -, hK⟩ :=
    (seven_branes_with_light h.toLastsWithLight).2.2 (Or.inl h7)
  replace hK : p a * q b - q a * p b ≠ 0 := hK
  have hall := four_of_four a b c d hab hac had hbc hbd hcd
  have hsum : ∀ f : Fin 4 → ℤ, ∑ j, f j = f a + f b + f c + f d := sum_over_four hall hab hac had hbc hbd hcd
  have hne : ∃ j k, p j * q k - q j * p k ≠ 0 := ⟨a, b, hK⟩
  have join : ∀ j k, j ≠ k → p j * q k - q j * p k ≠ 0 := fun j k hjk h0 =>
    (four_pieces_all_joined h.closes hne hjk).2 (h0 ▸ dvd_zero _)
  have self : ∀ i, p i * q i - q i * p i = 0 := fun i => by ring
  have e0 : ∑ j, (p a * q j - q a * p j) * (n j : ℤ) = 0 := h.no_anomaly a (by omega)
  have ma : ∑ j, (p a * q j - q a * p j) * (n j : ℤ) * (l j - l a) = 0 := h.mixed a (by omega)
  have mb : ∑ j, (p b * q j - q b * p j) * (n j : ℤ) * (l j - l b) = 0 := h.mixed b (by omega)
  have ev : (2 : ℤ) ∣ ∑ j, (p b * q j - q b * p j) * (n j : ℤ) := h.even_doublets b nb
  have cu : ∑ i, ∑ j, (p i * q j - q i * p j) * ((n i : ℤ) * n j) * (l j - l i) ^ 3 = 0 := h.cubed
  simp_rw [hsum] at e0 ma mb ev cu
  rw [na, nb, nc, nd] at e0 ma mb ev cu
  rw [ha a b, ha a c, ha a d, ha b c, ha b d, ha c d, self, self, self, self] at cu
  rw [self] at e0 ma
  rw [ha a b, self] at mb ev
  have pl : (p a * q b - q a * p b) * (p c * q d - q c * p d) - (p a * q c - q a * p c) * (p b * q d - q b * p d) +
      (p a * q d - q a * p d) * (p b * q c - q b * p c) = 0 := by ring
  have tb := triple_sizes h.closes hab hbc hac
  have td := triple_sizes h.closes hab hbd had
  have jac := join a c hac
  have jad := join a d had
  have jbc := join b c hbc
  have jbd := join b d hbd
  have jcd := join c d hcd
  have hdc : p d * q c - q d * p c = -(p c * q d - q c * p d) := ha c d
  have hca : p c * q a - q c * p a = -(p a * q c - q a * p c) := ha a c
  have hda : p d * q a - q d * p a = -(p a * q d - q a * p d) := ha a d
  have hP : (p b * q c - q b * p c) + (p b * q d - q b * p d) = 3 * (p a * q b - q a * p b) →
      ∑ j, (n j : ℤ) * p j = 0 ∧ ∑ j, (n j : ℤ) * q j = 0 := fun h0 => by
    simp_rw [hsum]
    rw [na, nb, nc, nd]
    push_cast at e0 ⊢
    have e1 : p a * (3 * q a + 2 * q b + q c + q d) - q a * (3 * p a + 2 * p b + p c + p d) = 0 := by
      linear_combination e0
    have e2 : p b * (3 * q a + 2 * q b + q c + q d) - q b * (3 * p a + 2 * p b + p c + p d) = 0 := by
      linear_combination h0
    constructor
    · refine (mul_eq_zero.1 (?_ : (p a * q b - q a * p b) * _ = 0)).resolve_left hK
      linear_combination p b * e1 - p a * e2
    · refine (mul_eq_zero.1 (?_ : (p a * q b - q a * p b) * _ = 0)).resolve_left hK
      linear_combination q b * e1 - q a * e2
  have balanced : (p b * q c - q b * p c) + (p b * q d - q b * p d) = 3 * (p a * q b - q a * p b) →
      (∃ a b c d u τ y, |u| = 3 ∧ (τ = 1 ∨ τ = -1) ∧ y ≠ 0 ∧ Twisted u τ y p q n l a b c d) ∨
        matterFields p q n = 165 := fun h0 =>
    seven_if_balanced h h7 (fun j => by rcases hall j with rfl | rfl | rfl | rfl <;> omega) hne (hP h0).1 (hP h0).2
  have tc := triple_sizes h.closes hac hcd had
  obtain ⟨K, eK⟩ : ∃ K, K = p a * q b - q a * p b := ⟨_, rfl⟩
  obtain ⟨α, eα⟩ : ∃ α, α = p a * q c - q a * p c := ⟨_, rfl⟩
  obtain ⟨β, eβ⟩ : ∃ β, β = p a * q d - q a * p d := ⟨_, rfl⟩
  obtain ⟨γ, eγ⟩ : ∃ γ, γ = p b * q c - q b * p c := ⟨_, rfl⟩
  obtain ⟨δ, eδ⟩ : ∃ δ, δ = p b * q d - q b * p d := ⟨_, rfl⟩
  obtain ⟨ε, eε⟩ : ∃ ε, ε = p c * q d - q c * p d := ⟨_, rfl⟩
  rw [← eK, ← eα, ← eβ] at e0
  rw [← eK, ← eα, ← eβ] at ma
  rw [← eK, ← eγ, ← eδ] at mb ev
  rw [← eK, ← eα, ← eβ, ← eγ, ← eδ, ← eε] at cu pl
  rw [← eK, ← eα, ← eγ] at tb
  rw [← eK, ← eβ, ← eδ] at td
  rw [← eα, ← eβ, ← eε] at tc
  rw [← eK] at hK
  rw [← eα] at jac
  rw [← eβ] at jad
  rw [← eε] at jcd
  rw [← eK, ← eγ, ← eδ] at balanced
  push_cast at e0 ma mb cu ev
  have c0 : 2 * K + α + β = 0 := by linear_combination e0
  have c1 : α * (l c - l b) + β * (l d - l b) = 0 := by linear_combination ma - (l b - l a) * e0
  have c2 : 3 * K * (l a - l b) = γ * (l c - l b) + δ * (l d - l b) := by linear_combination -mb
  have c3 : 6 * K * (-(l a - l b)) ^ 3 + 3 * α * ((l c - l b) - (l a - l b)) ^ 3 +
      3 * β * ((l d - l b) - (l a - l b)) ^ 3 + 2 * γ * (l c - l b) ^ 3 + 2 * δ * (l d - l b) ^ 3 +
        ε * ((l d - l b) - (l c - l b)) ^ 3 = 0 := by
    have h2 : 2 * (6 * K * (-(l a - l b)) ^ 3 + 3 * α * ((l c - l b) - (l a - l b)) ^ 3 +
      3 * β * ((l d - l b) - (l a - l b)) ^ 3 + 2 * γ * (l c - l b) ^ 3 + 2 * δ * (l d - l b) ^ 3 +
        ε * ((l d - l b) - (l c - l b)) ^ 3) = 0 := by linear_combination cu
    omega
  have hD : l d - l b ≠ 0 := fun h0 => by
    rw [h0, mul_zero, add_zero] at c1
    have h1 := (mul_eq_zero.1 c1).resolve_left jac
    rw [h0, h1, mul_zero, mul_zero, add_zero] at c2
    have h2 := (mul_eq_zero.1 c2).resolve_left (mul_ne_zero three_ne_zero hK)
    have all : ∀ j, l j = l b := fun j => by rcases hall j with rfl | rfl | rfl | rfl <;> linarith
    obtain ⟨i, j, -, -, -, hij⟩ := h.acts
    exact hij ((all i).trans (all j).symm)
  rcases cubic_splits c0 pl jac jad hK hD c1 c2 c3 with h8 | h8
  · left
    have hα : α = -K := by omega
    have hβ : β = -K := by omega
    have hε : ε = γ - δ := by
      have h9 : K * (ε + δ - γ) = 0 := by rw [hα, hβ] at pl; linear_combination pl
      have h10 := (mul_eq_zero.1 h9).resolve_left hK
      omega
    rw [hα, abs_neg] at tb
    rw [hβ, abs_neg] at td
    rw [hα, hβ, abs_neg] at tc
    obtain ⟨hK3, hγ⟩ := two_and_square (X := |K|) (T := |γ|) (abs_pos.2 hK) (abs_nonneg _) (by
      rw [sq_abs, sq_abs]
      linear_combination tb)
    obtain ⟨-, hδ⟩ := two_and_square (X := |K|) (T := |δ|) (abs_pos.2 hK) (abs_nonneg _) (by
      rw [sq_abs, sq_abs]
      linear_combination td)
    obtain ⟨-, hε'⟩ := two_and_square (X := |K|) (T := |ε|) (abs_pos.2 hK) (abs_nonneg _) (by
      rw [sq_abs, sq_abs]
      linear_combination tc)
    have hτ := signs_of_sizes hK3 hγ hδ hε' hε (by omega)
    obtain ⟨τ, hτ1, ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩⟩ := hτ
    · obtain ⟨y, hy, hC⟩ := light_of_families h hK hτ1 hall ⟨na, nb, nc, nd⟩
        ⟨eK.symm, by rw [hca, ← eα, hα, neg_neg], by rw [hda, ← eβ, hβ, neg_neg], by rw [← eγ, g1], by rw [← eδ, g2],
          by rw [hdc, ← eε, g3]⟩
      exact ⟨a, b, c, d, K, τ, y, hK3, hτ1, hy, hC⟩
    · obtain ⟨y, hy, hC⟩ := light_of_families h hK hτ1 (fun j => (hall j).imp_right fun h1 => h1.imp_right Or.symm)
        ⟨na, nb, nd, nc⟩ ⟨eK.symm, by rw [hda, ← eβ, hβ, neg_neg], by rw [hca, ← eα, hα, neg_neg], by rw [← eδ, g1],
          by rw [← eγ, g2], by rw [← eε, g3]⟩
      exact ⟨a, b, d, c, K, τ, y, hK3, hτ1, hy, hC⟩
  · exact balanced h8

/-- Both kinds are families as in `CarriesFamiliesWithLight`. -/
private theorem families_of_twisted {u τ y : ℤ} {p q : Fin 4 → ℤ} {n : Fin 4 → ℕ} {l : Fin 4 → ℤ} {a b c d : Fin 4}
    (hτ : τ = 1 ∨ τ = -1) (h : Twisted u τ y p q n l a b c d) :
    ∃ v c' d', (v = u ∨ v = -(2 * u)) ∧
      CarriesFamiliesWithLight u v y (fun i j => p i * q j - q i * p j) n l a b c' d' := by
  obtain ⟨hall, ⟨na, nb, nc, nd⟩, ⟨h1, h2, h3, h4, h5, h6⟩, l1, l2, l3⟩ := h
  rcases hτ with rfl | rfl
  · refine ⟨u, c, d, Or.inl rfl, ⟨⟨na, nb, nc, nd⟩, fun x x1 x2 x3 x4 => ?_⟩, ⟨h1, h2, h3, ?_, ?_, ?_⟩, l1, ?_, ?_⟩
    · rcases hall x with h0 | h0 | h0 | h0 <;> contradiction
    · exact h6.trans (one_mul u)
    · exact h4.trans (one_mul u)
    · exact h5.trans (by ring)
    · linarith
    · linarith
  · refine ⟨-(2 * u), d, c, Or.inr rfl, ⟨⟨na, nb, nd, nc⟩, fun x x1 x2 x3 x4 => ?_⟩,
      ⟨h1, h3, h2, ?_, ?_, ?_⟩, l1, ?_, ?_⟩
    · rcases hall x with h0 | h0 | h0 | h0 <;> contradiction
    · change p c * q d - q c * p d = u
      linear_combination -h6
    · exact h5.trans (by ring)
    · exact h4.trans (by ring)
    · linarith
    · linarith

/-- **If the numbers of strings between stacks come from charges, the list `stringsOnStacks` has as many entries as
`matterFields` counts.** So the counts in this section and in the sections on pieces that close up exactly are the
same. -/
theorem strings_are_matter_fields {k : ℕ} (p q : Fin k → ℤ) (n : Fin k → ℕ) :
    ((stringsOnStacks (fun i j => p i * q j - q i * p j) n).card : ℤ) = matterFields p q n := by
  have h1 := two_card_strings (m := fun i j => p i * q j - q i * p j) n fun i j => by
    ring
  have h2 := Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag (α := Fin k) fun i j =>
    |p i * q j - q i * p j| * ((n i : ℤ) * n j)
  have h3 : ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, (|p j * q i - q j * p i| * ((n j : ℤ) * n i) +
      |p i * q j - q i * p j| * ((n i : ℤ) * n j)) = 2 * matterFields p q n := by
    unfold matterFields
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← abs_neg, show -(p j * q i - q j * p i) = p i * q j - q i * p j by ring]
    ring
  have h4 : ∑ i : Fin k, ∑ j ∈ {i}ᶜ, |p j * q i - q j * p i| * ((n j : ℤ) * n i) =
      ∑ i, ∑ j, |p i * q j - q i * p j| * ((n i : ℤ) * n j) := by
    rw [Finset.sum_comm (f := fun i j => |p i * q j - q i * p j| * ((n i : ℤ) * n j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_sum_compl {i} fun j => |p j * q i - q j * p i| * ((n j : ℤ) * n i), Finset.sum_singleton,
      mul_comm (p i) (q i), sub_self, abs_zero, zero_mul, zero_add]
  linarith

/-- Both kinds have `57` matter fields and seven branes. -/
private theorem closing_family_fields {u v y : ℤ} {p q : Fin 4 → ℤ} {n : Fin 4 → ℕ} {l : Fin 4 → ℤ} {a b c d : Fin 4}
    (hu : |u| = 3) (hv : v = u ∨ v = -(2 * u)) (hy : y ≠ 0)
    (h : CarriesFamiliesWithLight u v y (fun i j => p i * q j - q i * p j) n l a b c d) :
    matterFields p q n = 57 ∧ ∑ j, n j = 7 := by
  obtain ⟨h1, h2⟩ := families_count hy (fun i j => by ring) h
  refine ⟨?_, h2⟩
  rw [← strings_are_matter_fields, h1]
  rcases hv with rfl | rfl
  · rw [← two_mul, abs_mul, abs_two, hu]
    norm_num
  · rw [show u + -(2 * u) = -u by ring, abs_neg, abs_neg, abs_mul, abs_two, hu]
    norm_num

/-- **Let places with light close up exactly, let strings between them be all the matter, let neither light nor the
forces `SU(n)` have an anomaly, and let the forces `SU(n)` alone keep some matter massless. Then there are at least four
places and at least seven branes. With four places and seven branes the stacks carry three families of the Standard
Model, or of its mirror image, and three pairs of fields like those of the Higgs field, `57` matter fields in all, or
there are `165` matter fields.** The three families come in two kinds, `v = u` and `v = -2 * u`. They have the same
charges under the strong force, the weak force and hypercharge, and differ in how the weak doublets are spread over the
two single branes. In the first kind, that of `CarriesFamilies`, the charges of all branes add up to zero. In the second
they do not (by hand). That is not asked here, only that neither light nor the forces `SU(n)` have an anomaly. -/
theorem smallest_closing_set_with_light {k : ℕ} {p q : Fin k → ℤ} {n : Fin k → ℕ} {l : Fin k → ℤ}
    (h : ClosesWithLight p q n l) :
    4 ≤ k ∧ 7 ≤ ∑ j, n j ∧ (k = 4 → ∑ j, n j = 7 →
      (∃ u v y a b c d, |u| = 3 ∧ (v = u ∨ v = -(2 * u)) ∧ y ≠ 0 ∧
          CarriesFamiliesWithLight u v y (fun i j => p i * q j - q i * p j) n l a b c d) ∧ matterFields p q n = 57 ∨
        matterFields p q n = 165) := by
  refine ⟨(smallest_closing_set ⟨h.closes, h.no_anomaly, h.lasts⟩).1, (seven_branes_with_light h.toLastsWithLight).1,
    fun hk h7 => ?_⟩
  subst hk
  refine (seven_closing h h7).imp_left fun ⟨a, b, c, d, u, τ, y, hu, hτ, hy, hC⟩ => ?_
  obtain ⟨v, c', d', hv, hC'⟩ := families_of_twisted hτ hC
  exact ⟨⟨u, v, y, a, b, c', d', hu, hv, hy, hC'⟩, (closing_family_fields hu hv hy hC').1⟩

/-- **Four places with seven branes and light can close up exactly without an anomaly and carry three families of the
Standard Model, in both kinds that `smallest_closing_set_with_light` leaves open. They can also have `165` matter
fields.** So all cases of that statement occur. -/
theorem families_with_light_close :
    (∀ v : ℤ, v = 3 ∨ v = -6 → ∃ (p q : Fin 4 → ℤ) (n : Fin 4 → ℕ) (l : Fin 4 → ℤ), ClosesWithLight p q n l ∧
        ∃ a b c d, CarriesFamiliesWithLight 3 v 1 (fun i j => p i * q j - q i * p j) n l a b c d) ∧
      ∃ (p q : Fin 4 → ℤ) (n : Fin 4 → ℕ) (l : Fin 4 → ℤ), ClosesWithLight p q n l ∧ ∑ j, n j = 7 ∧
        matterFields p q n = 165 := by
  have mk : ∀ {p q : Fin 4 → ℤ} {n : Fin 4 → ℕ} {l : Fin 4 → ℤ}, roundTrip p q (List.finRange 4) = 1 →
      (∀ i, 3 ≤ n i → ∑ j, (p i * q j - q i * p j) * n j = 0) →
      (∀ i, n i = 2 → (2 : ℤ) ∣ ∑ j, (p i * q j - q i * p j) * n j) →
      (∀ i, 2 ≤ n i → ∑ j, (p i * q j - q i * p j) * n j * (l j - l i) = 0) →
      ∑ i, ∑ j, (p i * q j - q i * p j) * (n i * n j) * (l j - l i) ^ 3 = 0 →
      (∃ i j, 3 ≤ n i ∧ 2 ≤ n j ∧ p i * q j - q i * p j ≠ 0 ∧ l i ≠ l j) → ClosesWithLight p q n l :=
    fun h1 h2 h3 h4 h5 ⟨i, j, hi, hj, hij, hl⟩ =>
      { turned := fun i j => by ring
        no_anomaly := h2
        even_doublets := h3
        mixed := h4
        cubed := h5
        acts := ⟨i, j, hij, by omega, by omega, hl⟩
        lasts := (matter_lasts_iff (fun i j => by ring) h2).2 ⟨i, j, hi, hj, hij⟩
        closes := h1 }
  constructor
  · rintro v (rfl | rfl)
    · refine ⟨![0, -1, -2, 1], ![3, -2, -1, -1], ![2, 1, 1, 3], ![0, 3, -3, -1], mk (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        ⟨3, 0, by decide, by decide, by decide, by decide⟩, 3, 0, 1, 2, ?_⟩
      unfold CarriesFamiliesWithLight
      decide +kernel
    · refine ⟨![0, 1, -2, -1], ![3, 2, -1, 1], ![1, 1, 2, 3], ![3, -3, 0, -1], mk (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        ⟨3, 2, by decide, by decide, by decide, by decide⟩, 3, 2, 0, 1, ?_⟩
      unfold CarriesFamiliesWithLight
      decide +kernel
  · exact ⟨![-5, 0, -1, 2], ![-1, 3, -8, 1], ![1, 2, 1, 3], ![15, 0, 3, 13], mk (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ⟨3, 1, by decide, by decide, by decide, by decide⟩, by decide, by decide +kernel⟩

/-- **Take all sets of places with light that close up exactly, in which strings between the places are the only matter,
neither light nor the forces `SU(n)` have an anomaly and the forces `SU(n)` alone keep some matter massless. The
smallest of them have as few places and as few branes as possible, and then as few matter fields as possible. They are
exactly the sets on four places that carry three families of the Standard Model, or of its mirror image, and three pairs
of fields like those of the Higgs field.** No set of this kind has fewer places, and none has fewer branes, so these two
counts do not compete. But the count of the places decides about the number of families. If it is left out, and places
may be empty, one family is the smallest (`smallest_closing_set_with_free_places_iff`). The closing rule is a choice
too, and it was made knowing the answer. Nobody has seen the three pairs of doublets, and what gives them a mass is not
asked here. -/
theorem smallest_closing_set_with_light_iff {k : ℕ} {p q : Fin k → ℤ} {n : Fin k → ℕ} {l : Fin k → ℤ}
    (h : ClosesWithLight p q n l) :
    (k = 4 ∧ ∃ u v y a b c d, |u| = 3 ∧ (v = u ∨ v = -(2 * u)) ∧ y ≠ 0 ∧
        CarriesFamiliesWithLight u v y (fun i j => p i * q j - q i * p j) n l a b c d) ↔
      ∀ {k' : ℕ} {p' q' : Fin k' → ℤ} {n' : Fin k' → ℕ} {l' : Fin k' → ℤ}, ClosesWithLight p' q' n' l' →
        k ≤ k' ∧ ∑ j, n j ≤ ∑ j, n' j ∧
          (k = k' → ∑ j, n j = ∑ j, n' j → matterFields p q n ≤ matterFields p' q' n') := by
  constructor
  · rintro ⟨rfl, u, v, y, a, b, c, d, hu, hv, hy, hC⟩ k' p' q' n' l' h'
    obtain ⟨h4, h6, h7⟩ := smallest_closing_set_with_light h'
    obtain ⟨f1, f2⟩ := closing_family_fields hu hv hy hC
    refine ⟨h4, f2.trans_le h6, ?_⟩
    rintro rfl h8
    rw [f1]
    rcases h7 rfl (h8.symm.trans f2) with ⟨-, h9⟩ | h9 <;> rw [h9]
    norm_num
  · intro h1
    obtain ⟨p', q', n', l', h', a', b', c', d', hC'⟩ := families_with_light_close.1 3 (Or.inl rfl)
    obtain ⟨h4, h6, h7⟩ := h1 h'
    obtain ⟨g4, g6, g7⟩ := smallest_closing_set_with_light h
    obtain ⟨f1, f2⟩ := closing_family_fields (by norm_num) (Or.inl rfl) one_ne_zero hC'
    obtain rfl : k = 4 := by omega
    rw [f2] at h6
    have h8 : ∑ j, n j = 7 := by omega
    refine ⟨rfl, ((g7 rfl h8).resolve_right fun h9 => ?_).1⟩
    have h10 := h7 rfl (h8.trans f2.symm)
    rw [h9, f1] at h10
    norm_num at h10

/-- If the stacks hold three, two, one and one brane and no place is empty, there are four places. -/
private theorem four_places_of_filled {k : ℕ} {n : Fin k → ℕ} (hn : ∀ j, 1 ≤ n j) {a b c d : Fin k}
    (hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (h0 : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → n x = 0) : k = 4 := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hne
  have h1 : (Finset.univ : Finset (Fin k)) = {a, b, c, d} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_contra h2
    push Not at h2
    have h3 := h0 x h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
    have h4 := hn x
    omega
  have h2 := congrArg Finset.card h1
  rwa [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd] at h2

/-- **Take all sets of places with light that close up exactly, in which every place holds at least one brane, strings
between the places are the only matter, neither light nor the forces `SU(n)` have an anomaly and the forces `SU(n)`
alone keep some matter massless. Look for as few branes as possible, and then for as few matter fields as possible. The
sets found in this way are exactly those that carry three families of the Standard Model, or of its mirror image, and
three pairs of fields like those of the Higgs field.** The places are not counted here. That none of them is empty takes
the part of that count, since seven branes on stacks of three, two, one and one fill just four places. There are `57`
matter fields. With more branes other numbers of families fit as well, and with eleven branes on eight places every
number does (`any_number_of_families_on_eight_pieces`). So this demand is a choice, like the closing rule itself. -/
theorem smallest_closing_set_with_every_place_filled_iff {k : ℕ} {p q : Fin k → ℤ} {n : Fin k → ℕ} {l : Fin k → ℤ}
    (h : ClosesWithLight p q n l) (hn : ∀ j, 1 ≤ n j) :
    (∃ u v y a b c d, |u| = 3 ∧ (v = u ∨ v = -(2 * u)) ∧ y ≠ 0 ∧
        CarriesFamiliesWithLight u v y (fun i j => p i * q j - q i * p j) n l a b c d) ↔
      ∀ {k' : ℕ} {p' q' : Fin k' → ℤ} {n' : Fin k' → ℕ} {l' : Fin k' → ℤ}, ClosesWithLight p' q' n' l' →
        (∀ j, 1 ≤ n' j) → ∑ j, n j ≤ ∑ j, n' j ∧
          (∑ j, n j = ∑ j, n' j → matterFields p q n ≤ matterFields p' q' n') := by
  have four : ∀ {k' : ℕ} {p' q' : Fin k' → ℤ} {n' : Fin k' → ℕ} {l' : Fin k' → ℤ}, ClosesWithLight p' q' n' l' →
      (∀ j, 1 ≤ n' j) → ∑ j, n' j = 7 → k' = 4 := fun h' hn' h7 => by
    obtain ⟨a, b, c, d, hne, -, h0, -⟩ := (seven_branes_with_light h'.toLastsWithLight).2.2 (Or.inl h7)
    exact four_places_of_filled hn' hne h0
  constructor
  · rintro ⟨u, v, y, a, b, c, d, hu, hv, hy, hC⟩ k' p' q' n' l' h' hn'
    obtain rfl := four_places_of_filled hn (families_apart hy hC) hC.1.2
    obtain ⟨f1, f2⟩ := closing_family_fields hu hv hy hC
    refine ⟨f2.trans_le (smallest_closing_set_with_light h').2.1, fun h8 => ?_⟩
    have h9 := h8.symm.trans f2
    obtain rfl := four h' hn' h9
    rw [f1]
    rcases (smallest_closing_set_with_light h').2.2 rfl h9 with ⟨-, h10⟩ | h10 <;> rw [h10]
    norm_num
  · intro h1
    obtain ⟨p', q', n', l', h', a', b', c', d', hC'⟩ := families_with_light_close.1 3 (Or.inl rfl)
    obtain ⟨f1, f2⟩ := closing_family_fields (by norm_num) (Or.inl rfl) one_ne_zero hC'
    have hn' : ∀ j, 1 ≤ n' j := fun j => by
      obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := families_apart one_ne_zero hC'
      obtain ⟨⟨na, nb, nc, nd⟩, -⟩ := hC'.1
      rcases four_of_four a' b' c' d' hab hac had hbc hbd hcd j with rfl | rfl | rfl | rfl <;> omega
    obtain ⟨h6, h7⟩ := h1 h' hn'
    have h8 : ∑ j, n j = 7 := le_antisymm (h6.trans_eq f2) (smallest_closing_set_with_light h).2.1
    obtain rfl := four h hn h8
    refine (((smallest_closing_set_with_light h).2.2 rfl h8).resolve_right fun h9 => ?_).1
    have h10 := h7 (h8.trans f2.symm)
    rw [h9, f1] at h10
    norm_num at h10

/-- **Any number of families of the Standard Model closes up exactly on seven branes, with light and without an anomaly,
if further places are added that hold no branes.** The strings are those of `CarriesFamiliesWithLight` for any `u` other
than zero and any `v`, so for one family with `u = 1` and `v = 0` there are fifteen matter fields and nothing else. Four
places with fitting charges always exist, and any set closes up if enough places are added
(`further_pieces_close_any_set`). So the closing by itself says nothing about the number of families. -/
theorem families_close_with_empty_places {u : ℤ} (hu : u ≠ 0) (v : ℤ) :
    ∃ (k : ℕ) (p q : Fin k → ℤ) (n : Fin k → ℕ) (l : Fin k → ℤ), ClosesWithLight p q n l ∧
      ∃ a b c d, CarriesFamiliesWithLight u v 1 (fun i j => p i * q j - q i * p j) n l a b c d := by
  obtain ⟨k, r, s, -, hc⟩ := further_pieces_close_any_set ![u, 0, -v, -u - v] ![0, 1, -1, -1] (List.finRange 4)
  let e := (finSumFinEquiv (m := 4) (n := k)).symm
  have he : ∀ i : Fin 4, e (Fin.castAdd k i) = Sum.inl i := fun i => finSumFinEquiv_symm_apply_castAdd i
  have he' : ∀ i : Fin k, e (Fin.natAdd 4 i) = Sum.inr i := fun i => finSumFinEquiv_symm_apply_natAdd i
  have hl : (List.finRange (4 + k)).map e = (List.finRange 4).map .inl ++ (List.finRange k).map .inr := by
    rw [← List.ofFn_eq_map, List.ofFn_add, ← List.ofFn_eq_map, ← List.ofFn_eq_map]
    exact congrArg₂ _ (congrArg _ (funext he)) (congrArg _ (funext he'))
  have hC : CarriesFamiliesWithLight u v 1
      (fun i j => (Sum.elim ![u, 0, -v, -u - v] r) (e i) * (Sum.elim ![0, 1, -1, -1] s) (e j) -
        (Sum.elim ![0, 1, -1, -1] s) (e i) * (Sum.elim ![u, 0, -v, -u - v] r) (e j))
      (fun i => (Sum.elim ![3, 2, 1, 1] fun _ => 0 : Fin 4 ⊕ Fin k → ℕ) (e i))
      (fun i => (Sum.elim ![-1, 0, 3, -3] fun _ => 0 : Fin 4 ⊕ Fin k → ℤ) (e i))
      (Fin.castAdd k 0) (Fin.castAdd k 1) (Fin.castAdd k 2) (Fin.castAdd k 3) := by
    refine ⟨⟨?_, fun x => ?_⟩, ?_, ?_⟩
    · simp only [he]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) x
      · fin_cases i
        · exact fun h0 => absurd rfl h0
        · exact fun _ h0 => absurd rfl h0
        · exact fun _ _ h0 => absurd rfl h0
        · exact fun _ _ _ h0 => absurd rfl h0
      · intro _ _ _ _
        change (Sum.elim ![3, 2, 1, 1] fun _ => 0 : Fin 4 ⊕ Fin k → ℕ) (e (Fin.natAdd 4 i)) = 0
        rw [he']
        rfl
    · simp only [he, Sum.elim_inl]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [add_comm]
    · simp only [he, Sum.elim_inl]
      exact ⟨rfl, rfl, rfl⟩
  refine ⟨4 + k, _, _, _, _, ⟨families_with_light_pass hu one_ne_zero (fun i j => by ring) hC, ?_⟩, _, _, _, _, hC⟩
  rw [roundTrip_map, hl]
  exact hc

/-- **Take all sets of places with light that close up exactly, in which strings between the places are the only matter,
neither light nor the forces `SU(n)` have an anomaly and the forces `SU(n)` alone keep some matter massless. If only the
branes and then the matter fields are counted, and not the places, the smallest sets are exactly those that carry one
family of the Standard Model or its mirror image and nothing else.** This is the answer without the closing as well
(`one_family_is_the_smallest_iff`). Three families come first if as few places as possible are asked for
(`smallest_closing_set_with_light_iff`), or if no place may be empty
(`smallest_closing_set_with_every_place_filled_iff`). In the earlier sections they came first by branes when no place
was empty and all charges added up to zero (`other_numbers_need_nine_branes`). -/
theorem smallest_closing_set_with_free_places_iff {k : ℕ} {p q : Fin k → ℤ} {n : Fin k → ℕ} {l : Fin k → ℤ}
    (h : ClosesWithLight p q n l) :
    (∃ u v y a b c d, (u = 1 ∨ u = -1) ∧ (v = 0 ∨ v = -u) ∧ y ≠ 0 ∧
        CarriesFamiliesWithLight u v y (fun i j => p i * q j - q i * p j) n l a b c d) ↔
      ∀ {k' : ℕ} {p' q' : Fin k' → ℤ} {n' : Fin k' → ℕ} {l' : Fin k' → ℤ}, ClosesWithLight p' q' n' l' →
        ∑ j, n j ≤ ∑ j, n' j ∧ (∑ j, n j = ∑ j, n' j → matterFields p q n ≤ matterFields p' q' n') := by
  constructor
  · intro h1 k' p' q' n' l' h'
    obtain ⟨h2, h3⟩ := (one_family_is_the_smallest_iff h.toLastsWithLight).1 h1 h'.toLastsWithLight
    refine ⟨h2, fun h4 => ?_⟩
    rw [← strings_are_matter_fields, ← strings_are_matter_fields]
    exact_mod_cast h3 h4
  · intro h1
    obtain ⟨k', p', q', n', l', h2, a, b, c, d, h3⟩ := families_close_with_empty_places one_ne_zero 0
    obtain ⟨h4, h5⟩ := one_family_count h2.toLastsWithLight (Or.inl rfl) (Or.inl rfl) one_ne_zero h3
    obtain ⟨h6, h7⟩ := h1 h2
    have h8 : ∑ j, n j = 7 := le_antisymm (h6.trans_eq h5) (seven_branes_with_light h.toLastsWithLight).1
    have h9 := h7 (h8.trans h5.symm)
    rw [← strings_are_matter_fields, ← strings_are_matter_fields] at h9
    exact one_family_of_seven h.toLastsWithLight h8 ((Int.ofNat_le.1 h9).trans_eq h4)

end ClosingWithLastingMatter

/-! ### The smallest matter with a Higgs field, a neutrino and whole charges

In the last section but one the smallest matter came out as one family (`one_family_is_the_smallest_matter_iff`). Here
plain facts about our world are put in, but no number of it, except that there is one Higgs field and one light. Then
three families come out.

The setting is the same. There are stacks of branes, and `n i` branes lie on the place `i`. Between them run strings,
`m i j` from `i` to `j`, and they are the only matter. Light gives the branes of `i` the charge `l i`. New is a Higgs
field. It ends on one stack `b`, as a string does, and it has the charge `x` under light. When it takes its value, it
breaks a part of the forces. What is left over are the forces of the other stacks, a smaller force on `b`, and one
mixture of light and the force of `b`. In our world this mixture is the light that we see, and before the breaking light
is hypercharge. `chargesLeft` gives the charges of the branes under all that is left, and `matterLeft` those of the
strings.

These are the demands. The first four and the last one are facts about our world, and the fifth is a condition of the
theory.

* A single Higgs field, on which light acts, gives a mass to all matter that feels one of the forces left over
  (`MassesFromOneHiggs`). A mass joins a string on `b` with a string off `b` that has the opposite charges.
* There is a neutrino: some string on `b` feels none of the forces left over (`HasNeutrino`).
* Charges are whole: some matter field feels only the light that is left over, as the electron does in our world, and
  whatever can be put together from matter and antimatter and feels at most this light has a whole multiple of its
  charge (`WholeCharges`).
* Quarks are strings between `b` and a stack `a` whose force can tell a colour from its opposite (`colours`).
* The force of `b` has no anomaly, neither by itself if it is an `SU(2)` nor together with light (`NoWeakAnomaly`).
* The mixing of the families of quarks can tell matter from antimatter (`MixingTellsAntimatter`).

The numbers then come out. The Higgs field sits on two branes (`higgs_stack_has_two_branes`): with one brane no light
would be left over, and with three or more some strings would get no mass. A stack that tells a colour from its opposite
has at least three (`colours_differ_iff`). Of all sets that meet the demands, those with the fewest matter fields are
exactly those whose matter is three families of the Standard Model or of its mirror image, and nothing else
(`three_families_are_the_smallest_matter_iff`). They have `45` matter fields, and nothing but the matter fields is
counted.

The three itself is not new. By the theorem of M. Kobayashi and T. Maskawa of 1973 mixing can tell matter from
antimatter only from three families of quarks on (`matter_differs_iff`), and "as few as possible" then leaves three. G.
C. Branco calls the Standard Model with three families the minimal model of the kind in which the laws themselves tell
matter from antimatter (arXiv hep-ph/0205075, p. 4). What comes out here besides is the rest of the matter: how many
leptons there are and which charges all fields have, and that the weak force has two branes and the strong one three.
The demands do not say that leptons come in families, that there are as many families of leptons as of quarks, or which
charges they have. For one, two or three families of quarks this is so in the smallest sets
(`families_are_the_smallest_matter_iff`), and for no larger number (`whole_families_are_the_smallest_iff`). From four
families of quarks on, three doublets of leptons with their partners, nine matter fields, can make room for one doublet
with the charges `-1` and `-2` and its two partners, four matter fields. With three families of quarks this would take
away the last neutrino.

Neutrinos have small masses. If the Higgs field is to give a mass to at least two of them in the same way, by couplings
that each join one string on `b` with one string off it, there have to be two partners for them, strings off `b` that
feel nothing. The smallest matter then has `47` matter fields, three families and two such partners
(`matter_with_neutrino_masses_iff`), and one of the three neutrinos gets no mass from these couplings, whatever their
strengths are (`one_neutrino_has_no_mass`). Models with two partners and one neutrino without a mass are in print since
2002 (P. H. Frampton, S. L. Glashow and T. Yanagida). Here a number is put in: two neutrinos at least have a mass,
because two different gaps between their masses are measured. A mass measured for the lightest neutrino could contradict
the outcome. Then our world would not take as few matter fields as possible in this sense, or its neutrinos would get
their masses in another way, for example from couplings that contain the Higgs field twice and need no partner. No
reason is known why it should take as few as possible.

Dark matter can be put in as one more fact. Let it be a matter field that feels none of the forces, not even the weak
force, so that it is not one of the neutrinos, and that has no coupling with the Higgs field. Let there be at least two
neutrinos that get a mass from such couplings beside it (`DarkMatterBesideNeutrinos`). Then the smallest matter has `48`
matter fields, three families and three strings that feel nothing (`smallest_matter_with_dark_matter_iff`), and one of
the three neutrinos still gets no mass from the couplings (`one_neutrino_has_no_mass_beside_dark_matter`). That dark
matter is of this kind is a choice, and the forces left over do not show whether it is. Models with three such strings,
of which one is the dark matter, are in print since 2005 with a very small coupling (T. Asaka, S. Blanchet and M.
Shaposhnikov) and since 2018 with none (L. Boyle, K. Finn and N. Turok).

This does not explain our world. The facts were chosen after the answer was known, and each is a choice. Without one of
them fewer matter fields are enough (`each_feature_is_needed`). If in place of the last one only at least one family of
quarks is asked for, a single family is the smallest. The Higgs field is put in, and it is not counted. Masses that come
about in other ways do not count either. If two strings with opposite charges may have a mass of their own, without the
Higgs field, 41 matter fields are enough (by program, not formalised). It is not asked that the ends of the strings on
each stack are conserved. If they were, the two kinds of quarks would need two Higgs fields (by hand, not formalised).
And no strength of a force follows, and no mass but the zero for one neutrino. -/

section SmallestMatterWithHiggs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The charges of the branes of the stack `i` under the forces that are left over when a Higgs field on the stack `b`
takes its value. The Higgs field ends on `b` as a string does, it has the charge `x` under light, and its value points
along the first brane of `b`. The branes of the other stacks keep their charges under the forces `SU(n k)`. On `b` the
force `SU(n b - 1)` of the branes other than the first is left. The last number is the charge under the light that is
left, the one mixture of light and the force of `b` that does not act on the value of the Higgs field. It is multiplied
by `n b - 1`, so that it is a whole number. If `b` has two branes, their charges are `l b - x` and `l b + x`, and no
other force of `b` is left. -/
def chargesLeft (n : ι → ℕ) (l : ι → ℤ) (b : ι) (x : ℤ) (i : ι) : Multiset ((∀ k, Fin (n k) → ℤ) × ℤ) :=
  (Finset.univ : Finset (Fin (n i))).val.map fun r =>
    if i ≠ b then (Pi.single i (stackCharge (n i) (Pi.single r 1)), ((n b : ℤ) - 1) * l i)
    else if (r : ℕ) = 0 then (0, ((n b : ℤ) - 1) * (l b - x))
    else (Pi.single i fun y => if (y : ℕ) = 0 then 0 else if y = r then (n b : ℤ) - 2 else -1,
      ((n b : ℤ) - 1) * l b + x)

/-- Only the strings that start or end on the stack `b`. -/
def onStack (b : ι) (m : ι → ι → ℤ) (i j : ι) : ℤ := if i = b ∨ j = b then m i j else 0

/-- Only the strings that neither start nor end on the stack `b`. -/
def offStack (b : ι) (m : ι → ι → ℤ) (i j : ι) : ℤ := if i = b ∨ j = b then 0 else m i j

/-- The charges of all strings under the forces that are left over when the Higgs field takes its value, with one entry
for each matter field. -/
def matterLeft (m : ι → ι → ℤ) (n : ι → ℕ) (l : ι → ℤ) (b : ι) (x : ℤ) : Multiset ((∀ k, Fin (n k) → ℤ) × ℤ) :=
  stringWeights m (chargesLeft n l b x)

/-- One Higgs field on the stack `b`, with the charge `x` under light, gives a mass to all matter that feels one of the
forces left over. A mass of this kind comes from a coupling of the Higgs field with one string on `b` and one string off
`b`, and it joins them if their charges under the forces left over are opposite. So the two lists of charges, without
those that are zero, must be opposite to each other. -/
structure MassesFromOneHiggs (m : ι → ι → ℤ) (n : ι → ℕ) (l : ι → ℤ) (b : ι) (x : ℤ) : Prop where
  /-- Strings from `i` to `j` count with the opposite sign from `j` to `i`. -/
  turned : ∀ i j, m j i = -m i j
  /-- The stack `b` on which the Higgs field ends is not empty. -/
  ends : n b ≠ 0
  /-- Light acts on the Higgs field. -/
  higgs : x ≠ 0
  /-- The strings on `b` that feel one of the forces left over have exactly the opposite charges of the strings off `b`
  that do so. -/
  masses : ((matterLeft (onStack b m) n l b x).filter (· ≠ 0)).map (fun w => -w) =
    (matterLeft (offStack b m) n l b x).filter (· ≠ 0)

/-- The force of the stack `b` has no anomaly. If it is an `SU(2)`, this asks for an even number of doublets (Witten),
and in any case it must have none together with light. For three or more branes there would be one more condition. It is
not needed, because `higgs_stack_has_two_branes` leaves only two. -/
structure NoWeakAnomaly (m : ι → ι → ℤ) (n : ι → ℕ) (l : ι → ℤ) (b : ι) : Prop where
  /-- On a stack of two branes the number of doublets is even. -/
  even_doublets : n b = 2 → (2 : ℤ) ∣ ∑ j, m b j * n j
  /-- The charges of the doublets under light add up to zero. -/
  mixed : ∑ j, m b j * n j * (l j - l b) = 0

/-- The charges of the `k` branes of a stack under its force `SU(k)`, for a stack of three the three colours. The force
can tell a colour from its opposite if this list is not the same after a change of sign (`StaysMassless`). -/
def colours (k : ℕ) : Multiset (Fin k → ℤ) :=
  (Finset.univ : Finset (Fin k)).val.map fun r => stackCharge k (Pi.single r 1)

/-- There is a neutrino: some string on the stack `b` feels none of the forces that are left over. Before the
breaking it feels the force of `b`, as the known neutrinos feel the weak force. This matters. If a string off `b`
that feels nothing at all counted too, 41 matter fields would be enough for three families of quarks (by program, not
formalised). -/
def HasNeutrino (m : ι → ι → ℤ) (n : ι → ℕ) (l : ι → ℤ) (b : ι) (x : ℤ) : Prop :=
  0 ∈ matterLeft (onStack b m) n l b x

/-- Everything free has a whole charge. There is a matter field that feels only the light that is left, with a charge
`e` that is not zero, as the electron does in our world. And whatever can be put together from matter and antimatter and
feels at most this light has a whole multiple of `e` as its charge. Protons and atoms are put together in this way. -/
def WholeCharges (m : ι → ι → ℤ) (n : ι → ℕ) (l : ι → ℤ) (b : ι) (x : ℤ) : Prop :=
  ∃ e ≠ 0, (0, e) ∈ matterLeft m n l b x ∧
    ∀ q, (0, q) ∈ AddSubgroup.closure {w | w ∈ matterLeft m n l b x} → e ∣ q

omit [DecidableEq ι] in
/-- The list of the charges of all strings, sorted by the stacks where they start and end. -/
private theorem weights_eq {M : Type*} [AddGroup M] (m : ι → ι → ℤ) (B : ι → Multiset M) :
    stringWeights m B = ∑ i, ∑ j, (m i j).toNat • between (B i) (B j) := rfl

/-- Every string is either on the stack `b` or off it. -/
private theorem on_and_off {M : Type*} [AddGroup M] (b : ι) (m : ι → ι → ℤ) (B : ι → Multiset M) :
    stringWeights m B = stringWeights (onStack b m) B + stringWeights (offStack b m) B := by
  simp only [weights_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = b ∨ j = b <;> simp [onStack, offStack, h]

/-- The strings on one stack, sorted by their other end. -/
private theorem on_stack {M : Type*} [AddGroup M] {b : ι} {m : ι → ι → ℤ} (h0 : m b b = 0) (B : ι → Multiset M) :
    stringWeights (onStack b m) B =
      ∑ j, ((m b j).toNat • between (B b) (B j) + (m j b).toNat • between (B j) (B b)) := by
  have h1 : ∀ i, ∑ j, (onStack b m i j).toNat • between (B i) (B j) =
      (if i = b then ∑ j, (m b j).toNat • between (B b) (B j) else 0) + (m i b).toNat • between (B i) (B b) :=
    fun i => by
      by_cases hi : i = b
      · subst hi
        rw [ite_eq_left rfl, h0, Int.toNat_zero, zero_smul, add_zero]
        exact Finset.sum_congr rfl fun j _ => by simp [onStack]
      · rw [ite_eq_right hi, zero_add, Finset.sum_eq_single b]
        · simp [onStack]
        · intro j _ hj
          simp [onStack, hi, hj]
        · intro h
          exact absurd (Finset.mem_univ b) h
  rw [weights_eq, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ b,
    ite_eq_left (Finset.mem_univ b), Finset.sum_add_distrib]

omit [Fintype ι] in
/-- Every stack keeps its number of branes when the forces break. -/
private theorem left_card (n : ι → ℕ) (l : ι → ℤ) (b : ι) (x : ℤ) (i : ι) : (chargesLeft n l b x i).card = n i := by
  simp [chargesLeft]

omit [Fintype ι] in
/-- If the Higgs field sits on two branes, nothing of their force is left but light, and all other stacks keep their
charges. -/
private theorem left_two {n : ι → ℕ} {b : ι} (hb : n b = 2) (l : ι → ℤ) (x : ℤ) :
    chargesLeft n l b x b = {(0, l b + x), (0, l b - x)} ∧ ∀ i, i ≠ b → chargesLeft n l b x i =
      (Finset.univ : Finset (Fin (n i))).val.map fun r => (Pi.single i (stackCharge (n i) (Pi.single r 1)), l i) := by
  constructor
  · have two : ∀ {k : ℕ} (hk : k = 2) {M : Type _} (g : Fin k → M),
        (Finset.univ : Finset (Fin k)).val.map g = {g (Fin.cast hk.symm 1), g (Fin.cast hk.symm 0)} := by
      rintro k rfl M g
      exact Multiset.pair_comm (g 0) (g 1)
    unfold chargesLeft
    rw [two hb]
    have h1 : (fun y : Fin (n b) =>
        if (y : ℕ) = 0 then 0 else if y = Fin.cast hb.symm 1 then (n b : ℤ) - 2 else -1) = 0 := by
      funext y
      have hy := y.isLt
      have h4 : (n b : ℤ) - 2 = 0 := by omega
      split_ifs with h2 h3
      · rfl
      · exact h4
      · exact absurd (Fin.ext (by simp only [Fin.val_cast, Fin.val_one]; omega)) h3
    simp only [ne_eq, not_true_eq_false, ite_false, Fin.val_cast, Fin.val_one, one_ne_zero, Fin.val_zero, ite_true, h1,
      Pi.single_zero]
    norm_num [hb]
  · intro i ib
    unfold chargesLeft
    refine Multiset.map_congr rfl fun r _ => ?_
    rw [ite_eq_left ib, hb]
    norm_num

/-- Strings that run the other way have the opposite charges. -/
private theorem between_neg {M : Type*} [AddGroup M] (A B : Multiset M) :
    (between A B).map (fun w => -w) = between B A := by
  unfold between
  rw [← Multiset.map_swap_product A B, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun w _ => by simp

/-- A map that respects the differences between branes can be applied to the branes instead of the strings. -/
private theorem between_map {M N : Type*} [AddGroup M] [AddGroup N] (f : M → N) {A B : Multiset M}
    (h : ∀ u ∈ A, ∀ v ∈ B, f (v - u) = f v - f u) : (between A B).map f = between (A.map f) (B.map f) := by
  induction A using Multiset.induction_on with
  | empty => simp [between]
  | cons u A ih =>
    have h1 := ih fun w hw => h w (Multiset.mem_cons_of_mem hw)
    simp only [between, Multiset.map_cons, Multiset.cons_product, Multiset.map_add, Multiset.map_map] at h1 ⊢
    rw [h1]
    congr 1
    exact Multiset.map_congr rfl fun v hv => h u (Multiset.mem_cons_self u A) v hv

/-- A brane feels no force of its own stack only if it is alone there. -/
private theorem brane_charge {k : ℕ} (r : Fin k) : stackCharge k (Pi.single r 1) = 0 ↔ k = 1 := by
  constructor
  · intro h
    have h1 := congrFun h r
    simp only [stackCharge, Pi.single_eq_same, mul_one, Finset.sum_pi_single', Finset.mem_univ, ite_true,
      Pi.zero_apply] at h1
    omega
  · rintro rfl
    funext y
    have h1 : r = 0 := Subsingleton.elim _ _
    have h2 : y = 0 := Subsingleton.elim _ _
    subst h1 h2
    simp [stackCharge]

omit [Fintype ι] in
/-- The charge of a single brane under the forces left over. -/
private theorem left_single {n : ι → ℕ} {b j : ι} (hb : n b = 2) (l : ι → ℤ) (x : ℤ) (hj : j ≠ b) (nj : n j = 1) :
    chargesLeft n l b x j = {(0, l j)} := by
  have h1 : (chargesLeft n l b x j).card = 1 := (left_card n l b x j).trans nj
  obtain ⟨w, hw⟩ := Multiset.card_eq_one.1 h1
  have h2 : w ∈ chargesLeft n l b x j := by simp [hw]
  rw [(left_two hb l x).2 j hj, Multiset.mem_map] at h2
  obtain ⟨r, -, h3⟩ := h2
  rw [hw, ← h3, (brane_charge r).2 nj, Pi.single_zero]

omit [Fintype ι] in
/-- A string between the weak stack and another one that feels at most the light that is left ends on a single brane. -/
private theorem free_string {n : ι → ℕ} {l : ι → ℤ} {b j : ι} {x e : ℤ} (hb : n b = 2) (hj : j ≠ b)
    (h : (0, e) ∈ between (chargesLeft n l b x b) (chargesLeft n l b x j)) :
    n j = 1 ∧ (e = l j - l b - x ∨ e = l j - l b + x) := by
  obtain ⟨⟨u, v⟩, huv, h1⟩ := Multiset.mem_map.1 h
  obtain ⟨hu, hv⟩ := Multiset.mem_product.1 huv
  rw [(left_two hb l x).1] at hu
  rw [(left_two hb l x).2 j hj, Multiset.mem_map] at hv
  obtain ⟨r, -, rfl⟩ := hv
  have hu1 : u = (0, l b + x) ∨ u = (0, l b - x) := by simpa using hu
  have h2 : stackCharge (n j) (Pi.single r 1) = 0 := by
    have h3 := congrArg Prod.fst h1
    rcases hu1 with rfl | rfl <;> simpa using h3
  refine ⟨(brane_charge r).1 h2, ?_⟩
  have h3 := congrArg Prod.snd h1
  rcases hu1 with rfl | rfl
  · simp only [Prod.snd_sub] at h3
    left
    linarith
  · simp only [Prod.snd_sub] at h3
    right
    linarith

omit [Fintype ι] in
/-- The two parts of a string between the weak stack and a single brane. -/
private theorem to_single {n : ι → ℕ} {b j : ι} (hb : n b = 2) (l : ι → ℤ) (x : ℤ) (hj : j ≠ b) (nj : n j = 1) :
    between (chargesLeft n l b x b) (chargesLeft n l b x j) = {(0, l j - l b - x), (0, l j - l b + x)} := by
  rw [left_single hb l x hj nj, (left_two hb l x).1]
  unfold between
  simp only [Multiset.insert_eq_cons, Multiset.cons_product, Multiset.map_add, Multiset.map_singleton,
    Multiset.product_singleton, Prod.mk_sub_mk, sub_zero]
  rw [show l j - (l b + x) = l j - l b - x by ring, show l j - (l b - x) = l j - l b + x by ring]
  rfl

/-- A doublet has at most one part that feels nothing, and only if it ends on a single brane with the right charge. -/
private theorem neutral_strings {n : ι → ℕ} {b j : ι} (hb : n b = 2) (l : ι → ℤ) {x : ℤ} (hx : x ≠ 0) (hj : j ≠ b) :
    (between (chargesLeft n l b x b) (chargesLeft n l b x j)).count 0 =
      if n j = 1 ∧ (l j - l b = x ∨ l j - l b = -x) then 1 else 0 := by
  by_cases nj : n j = 1
  · rw [to_single hb l x hj nj, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    have e1 : (0 : (∀ k, Fin (n k) → ℤ) × ℤ) = (0, l j - l b + x) ↔ l j - l b = -x := by
      rw [Prod.ext_iff]
      constructor
      · intro h
        have := h.2
        simp only [Prod.snd_zero] at this
        linarith
      · intro h
        exact ⟨rfl, by simp only [Prod.snd_zero]; linarith⟩
    have e2 : (0 : (∀ k, Fin (n k) → ℤ) × ℤ) = (0, l j - l b - x) ↔ l j - l b = x := by
      rw [Prod.ext_iff]
      constructor
      · intro h
        have := h.2
        simp only [Prod.snd_zero] at this
        linarith
      · intro h
        exact ⟨rfl, by simp only [Prod.snd_zero]; linarith⟩
    simp only [e1, e2, nj, true_and]
    by_cases h1 : l j - l b = x
    · have h2 : ¬ l j - l b = -x := fun h => hx (by linarith)
      simp [h1]
      exact fun h => hx (by linarith)
    · by_cases h2 : l j - l b = -x
      · simp [h2]
        exact fun h => hx (by linarith)
      · simp [h1, h2]
  · rw [ite_eq_right fun h => nj h.1]
    refine Multiset.count_eq_zero_of_notMem fun h => nj (free_string hb hj (e := 0) h).1

/-- The number of matter fields does not change when the forces break. -/
private theorem card_left (m : ι → ι → ℤ) (n : ι → ℕ) (l : ι → ℤ) (b : ι) (x : ℤ) :
    (matterLeft m n l b x).card = (stringsOnStacks m n).card := by
  rw [card_strings, matterLeft, stringWeights]
  simp [Multiset.card_sum, left_card n l b x]

/-- A list has as many entries as there are zeros and others together. -/
private theorem card_split {M : Type*} [Zero M] [DecidableEq M] (S : Multiset M) :
    S.card = (S.filter (· ≠ 0)).card + S.count 0 := by
  have h1 := congrArg Multiset.card (Multiset.filter_add_not (fun w : M => w ≠ 0) S)
  rw [Multiset.card_add] at h1
  have h2 : S.count 0 = (S.filter fun w => ¬ w ≠ 0).card := by
    rw [Multiset.count_eq_card_filter_eq]
    congr 1
    refine Multiset.filter_congr fun w _ => ?_
    rw [not_not]
    exact eq_comm
  rw [h2]
  exact h1.symm

/-- The number of matter fields on the weak stack, and of those among them that feel nothing. `|m b j|` strings,
whatever their direction, run between a brane of the weak stack and one of the stack `j`. -/
private theorem weak_counts {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} {b : ι} {x : ℤ}
    (h : MassesFromOneHiggs m n l b x) (hb : n b = 2) :
    (matterLeft (onStack b m) n l b x).card = 2 * ∑ j, (m b j).natAbs * n j ∧
      (matterLeft (onStack b m) n l b x).count 0 =
        ∑ j, (m b j).natAbs * if n j = 1 ∧ (l j - l b = x ∨ l j - l b = -x) then 1 else 0 := by
  have h0 : m b b = 0 := by
    have := h.turned b b
    omega
  have hk : ∀ j, (m b j).toNat + (m j b).toNat = (m b j).natAbs := fun j => by
    rw [h.turned b j]
    omega
  unfold matterLeft
  rw [on_stack h0]
  constructor
  · rw [Multiset.card_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Multiset.card_add, Multiset.card_nsmul, between, Multiset.card_map, Multiset.card_product,
      left_card n l b x, hb]
    rw [← hk j]
    ring
  · rw [Multiset.count_sum']
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = b
    · subst hj
      simp [h0]
    · rw [Multiset.count_add, Multiset.count_nsmul, Multiset.count_nsmul, ← hk j, add_mul,
        neutral_strings hb l h.higgs hj]
      congr 2
      rw [← between_neg, Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map,
        ← neutral_strings hb l h.higgs hj, Multiset.count_eq_card_filter_eq]
      congr 1
      refine Multiset.filter_congr fun w _ => ?_
      simp only [Function.comp]
      constructor
      · intro h1
        rw [← neg_neg w, ← h1, neg_zero]
      · rintro rfl
        simp

/-- The number of all matter fields: four for every doublet, less the neutrinos, and those off the weak stack that feel
nothing. -/
private theorem field_count {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} {b : ι} {x : ℤ}
    (h : MassesFromOneHiggs m n l b x) (hb : n b = 2) :
    (stringsOnStacks m n).card + ∑ j, (m b j).natAbs *
        (if n j = 1 ∧ (l j - l b = x ∨ l j - l b = -x) then 1 else 0) =
      4 * ∑ j, (m b j).natAbs * n j + (matterLeft (offStack b m) n l b x).count 0 := by
  obtain ⟨h1, h2⟩ := weak_counts h hb
  have h3 : (stringsOnStacks m n).card =
      (matterLeft (onStack b m) n l b x).card + (matterLeft (offStack b m) n l b x).card := by
    rw [← card_left m n l b x, ← Multiset.card_add]
    congr 1
    exact on_and_off b m _
  have h4 := card_split (matterLeft (onStack b m) n l b x)
  have h5 := card_split (matterLeft (offStack b m) n l b x)
  have h6 := congrArg Multiset.card h.masses
  rw [Multiset.card_map] at h6
  rw [← h2, h3]
  omega

/-- With at most three families of quarks and few matter fields besides the strings off the weak stack that feel
nothing, the stack `a` has three branes, and every doublet that is no quark has a part that feels nothing. There are at
most as many of these doublets as families of quarks. -/
private theorem few_fields {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} {a b : ι} {x : ℤ}
    (h : MassesFromOneHiggs m n l b x) (ho : NoWeakAnomaly m n l b) (hb : n b = 2) (hs : 3 ≤ n a)
    (hn : HasNeutrino m n l b x) (h1 : m a b ≠ 0)
    (h3 : (m a b).natAbs ≤ 3)
    (ht : (stringsOnStacks m n).card ≤ 15 * (m a b).natAbs + (matterLeft (offStack b m) n l b x).count 0) :
    n a = 3 ∧ (∀ j, j ≠ a → m b j ≠ 0 → n j ≠ 0 → n j = 1 ∧ (l j - l b = x ∨ l j - l b = -x)) ∧
      ∑ j ∈ Finset.univ.erase a, (m b j).natAbs * n j ≤ (m a b).natAbs ∧
        (stringsOnStacks m n).card = 12 * (m a b).natAbs + 3 * ∑ j ∈ Finset.univ.erase a, (m b j).natAbs * n j +
          (matterLeft (offStack b m) n l b x).count 0 := by
  have e1 := field_count h hb
  have e2 : 1 ≤ ∑ j, (m b j).natAbs * if n j = 1 ∧ (l j - l b = x ∨ l j - l b = -x) then 1 else 0 := by
    rw [← (weak_counts h hb).2]
    exact Multiset.one_le_count_iff_mem.2 hn
  have e3 : 2 ∣ ∑ j, (m b j).natAbs * n j := by
    have h4 := parity_of_sizes fun j => m b j * n j
    have h5 : ((∑ j, (m b j).natAbs * n j : ℕ) : ℤ) = ∑ j, |m b j * n j| := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.cast_mul, Int.natCast_natAbs, abs_mul, Nat.abs_cast]
    have h6 := ho.even_doublets hb
    omega
  have kab : (m b a).natAbs = (m a b).natAbs := by rw [h.turned a b, Int.natAbs_neg]
  have ga : (if n a = 1 ∧ (l a - l b = x ∨ l a - l b = -x) then 1 else 0) = 0 := ite_eq_right fun h4 => by omega
  rw [← Finset.add_sum_erase Finset.univ (fun j => (m b j).natAbs * n j) (Finset.mem_univ a), kab] at e1 e3
  rw [← Finset.add_sum_erase Finset.univ (fun j => (m b j).natAbs *
    if n j = 1 ∧ (l j - l b = x ∨ l j - l b = -x) then 1 else 0) (Finset.mem_univ a), ga, mul_zero, zero_add] at e1 e2
  have le : ∀ j ∈ Finset.univ.erase a, ((m b j).natAbs * if n j = 1 ∧ (l j - l b = x ∨ l j - l b = -x) then 1 else 0) ≤
      (m b j).natAbs * n j := fun j _ => by
    refine Nat.mul_le_mul_left _ ?_
    split_ifs with h4
    · exact h4.1.ge
    · exact Nat.zero_le _
  have e4 := Finset.sum_le_sum le
  have e5 := Finset.sum_eq_sum_iff_of_le le
  have hK : 1 ≤ (m a b).natAbs := Int.natAbs_pos.2 h1
  generalize ∑ j ∈ Finset.univ.erase a, ((m b j).natAbs * if n j = 1 ∧ (l j - l b = x ∨ l j - l b = -x) then 1 else 0) =
    z at e1 e2 e4 e5
  generalize ∑ j ∈ Finset.univ.erase a, (m b j).natAbs * n j = D at e1 e3 e4 e5 ⊢
  generalize (matterLeft (offStack b m) n l b x).count 0 = z' at e1 ht ⊢
  have key : n a = 3 ∧ z = D ∧ D ≤ (m a b).natAbs := by
    generalize (m a b).natAbs = K at *
    generalize (stringsOnStacks m n).card = N at *
    clear h hn h1 kab ga le e5
    interval_cases K <;> omega
  obtain ⟨na, hz, hD⟩ := key
  refine ⟨na, fun j ja hj nj => ?_, hD, ?_⟩
  · have h4 := e5.1 hz j (Finset.mem_erase.2 ⟨ja, Finset.mem_univ j⟩)
    by_contra h5
    rw [ite_eq_right h5, mul_zero] at h4
    exact (Nat.mul_ne_zero (Int.natAbs_ne_zero.2 hj) nj) h4.symm
  · rw [na] at e1
    omega

/-- If every doublet that is no quark has a part that feels nothing, all matter that feels only light has twice the
charge of the Higgs field, up to the sign. -/
private theorem free_matter {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} {a b : ι} {x : ℤ}
    (h : MassesFromOneHiggs m n l b x) (hb : n b = 2) (na : n a = 3)
    (good : ∀ j, j ≠ a → m b j ≠ 0 → n j ≠ 0 → n j = 1 ∧ (l j - l b = x ∨ l j - l b = -x)) {e : ℤ} (he : e ≠ 0)
    (hm : (0, e) ∈ matterLeft m n l b x) : e = 2 * x ∨ e = -(2 * x) := by
  have h0 : m b b = 0 := by
    have := h.turned b b
    omega
  have key : ∀ e ≠ 0, (0, e) ∈ matterLeft (onStack b m) n l b x → e = 2 * x ∨ e = -(2 * x) := fun e he hm => by
    unfold matterLeft at hm
    rw [on_stack h0, Multiset.mem_sum] at hm
    obtain ⟨j, -, hj⟩ := hm
    have h1 : m b j ≠ 0 ∧ ((0, e) ∈ between (chargesLeft n l b x b) (chargesLeft n l b x j) ∨
        (0, -e) ∈ between (chargesLeft n l b x b) (chargesLeft n l b x j)) := by
      rcases Multiset.mem_add.1 hj with h2 | h2
      · obtain ⟨h3, h4⟩ := Multiset.mem_nsmul.1 h2
        exact ⟨by omega, Or.inl h4⟩
      · obtain ⟨h3, h4⟩ := Multiset.mem_nsmul.1 h2
        have h5 := h.turned b j
        refine ⟨by omega, Or.inr ?_⟩
        rw [← between_neg, Multiset.mem_map] at h4
        obtain ⟨w, hw, h6⟩ := h4
        have h7 : w = (0, -e) := by
          rw [← neg_neg w, h6, Prod.neg_mk, neg_zero]
        rwa [← h7]
    obtain ⟨h2, h3⟩ := h1
    have jb : j ≠ b := by
      rintro rfl
      exact h2 h0
    have h4 : n j = 1 := by
      rcases h3 with h3 | h3
      · exact (free_string hb jb h3).1
      · exact (free_string hb jb h3).1
    have h5 := good j (by rintro rfl; omega) h2 (by omega)
    rcases h3 with h3 | h3
    · have h6 := (free_string hb jb h3).2
      omega
    · have h6 := (free_string hb jb h3).2
      omega
  unfold matterLeft at hm
  rw [on_and_off b, Multiset.mem_add] at hm
  rcases hm with hm | hm
  · exact key e he hm
  · have h1 : ((0, e) : (∀ k, Fin (n k) → ℤ) × ℤ) ∈ (matterLeft (offStack b m) n l b x).filter (· ≠ 0) :=
      Multiset.mem_filter.2 ⟨hm, fun h2 => he (congrArg Prod.snd h2)⟩
    rw [← h.masses, Multiset.mem_map] at h1
    obtain ⟨w, hw, h2⟩ := h1
    have h3 : w = (0, -e) := by rw [← neg_neg w, h2, Prod.neg_mk, neg_zero]
    rw [h3] at hw
    have h4 := key (-e) (neg_ne_zero.2 he) (Multiset.mem_filter.1 hw).1
    omega

/-- The charges of all branes of a stack under its own force add up to zero. -/
private theorem brane_charges_cancel (k : ℕ) : ∑ r : Fin k, stackCharge k (Pi.single r 1) = 0 := by
  funext y
  rw [Finset.sum_apply]
  simp [stackCharge, Pi.single_apply, Finset.sum_sub_distrib]

/-- Three quarks of the same kind, one of each colour, feel only light together. -/
private theorem three_quarks {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} {a b : ι} {x : ℤ}
    (h : MassesFromOneHiggs m n l b x) (hb : n b = 2) (na : n a = 3) (h1 : m a b ≠ 0) :
    ((0, 3 * (l a - l b - x)) : (∀ k, Fin (n k) → ℤ) × ℤ) ∈
      AddSubgroup.closure {w | w ∈ matterLeft m n l b x} := by
  have hab : a ≠ b := by
    rintro rfl
    have := h.turned a a
    omega
  have h0 : m b b = 0 := by
    have := h.turned b b
    omega
  have hba : m b a ≠ 0 := by
    rw [h.turned a b]
    exact neg_ne_zero.2 h1
  have mem : ∀ w, w ∈ matterLeft (onStack b m) n l b x → w ∈ matterLeft m n l b x := fun w hw => by
    unfold matterLeft at hw ⊢
    rw [on_and_off b]
    exact Multiset.mem_add.2 (Or.inl hw)
  have one : ∀ r : Fin (n a), ((Pi.single a (stackCharge (n a) (Pi.single r 1)), l a) - (0, l b + x) :
      (∀ k, Fin (n k) → ℤ) × ℤ) ∈ AddSubgroup.closure {w | w ∈ matterLeft m n l b x} := fun r => by
    have hu : ((0, l b + x) : (∀ k, Fin (n k) → ℤ) × ℤ) ∈ chargesLeft n l b x b := by
      rw [(left_two hb l x).1]
      exact Multiset.mem_cons_self _ _
    have hv : ((Pi.single a (stackCharge (n a) (Pi.single r 1)), l a) : (∀ k, Fin (n k) → ℤ) × ℤ) ∈
        chargesLeft n l b x a := by
      rw [(left_two hb l x).2 a hab]
      exact Multiset.mem_map.2 ⟨r, Finset.mem_univ r, rfl⟩
    have h2 : ((Pi.single a (stackCharge (n a) (Pi.single r 1)), l a) - (0, l b + x) : (∀ k, Fin (n k) → ℤ) × ℤ) ∈
        between (chargesLeft n l b x b) (chargesLeft n l b x a) :=
      Multiset.mem_map.2 ⟨(_, _), Multiset.mem_product.2 ⟨hu, hv⟩, rfl⟩
    rcases lt_or_gt_of_ne hba with h3 | h3
    · have h4 : -((Pi.single a (stackCharge (n a) (Pi.single r 1)), l a) - (0, l b + x) : (∀ k, Fin (n k) → ℤ) × ℤ) ∈
          matterLeft m n l b x := by
        refine mem _ ?_
        unfold matterLeft
        rw [on_stack h0, Multiset.mem_sum]
        refine ⟨a, Finset.mem_univ a, Multiset.mem_add.2 (Or.inr (Multiset.mem_nsmul.2 ⟨?_, ?_⟩))⟩
        · have := h.turned b a
          omega
        · rw [← between_neg]
          exact Multiset.mem_map_of_mem _ h2
      exact neg_mem_iff.1 (AddSubgroup.subset_closure h4)
    · refine AddSubgroup.subset_closure (mem _ ?_)
      unfold matterLeft
      rw [on_stack h0, Multiset.mem_sum]
      exact ⟨a, Finset.mem_univ a, Multiset.mem_add.2 (Or.inl (Multiset.mem_nsmul.2 ⟨by omega, h2⟩))⟩
  have h2 := sum_mem fun r (_ : r ∈ Finset.univ) => one r
  have h3 : ∑ r : Fin (n a), ((Pi.single a (stackCharge (n a) (Pi.single r 1)), l a) - (0, l b + x) :
      (∀ k, Fin (n k) → ℤ) × ℤ) = (0, 3 * (l a - l b - x)) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      simp only [Prod.fst_sub, sub_zero]
      have h4 := map_sum (AddMonoidHom.single (fun k => Fin (n k) → ℤ) a)
        (fun r : Fin (n a) => stackCharge (n a) (Pi.single r 1)) Finset.univ
      rw [brane_charges_cancel, map_zero] at h4
      exact h4.symm
    · rw [Prod.snd_sum]
      simp only [Prod.snd_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, na]
      rw [nsmul_eq_mul]
      push_cast
      ring
  rwa [h3] at h2

/-- With few matter fields whole charges and the anomaly of the weak force with light fix all charges on the weak
stack. There are as many doublets of leptons as families of quarks, each with `-3` times the charge of the doublet of
quarks. -/
private theorem charges_of_few {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} {a b : ι} {x : ℤ}
    (h : MassesFromOneHiggs m n l b x) (ho : NoWeakAnomaly m n l b) (hb : n b = 2) (hw : WholeCharges m n l b x)
    (na : n a = 3) (h1 : m a b ≠ 0)
    (good : ∀ j, j ≠ a → m b j ≠ 0 → n j ≠ 0 → n j = 1 ∧ (l j - l b = x ∨ l j - l b = -x))
    (hD : ∑ j ∈ Finset.univ.erase a, (m b j).natAbs * n j ≤ (m a b).natAbs) :
    ∑ j ∈ Finset.univ.erase a, (m b j).natAbs * n j = (m a b).natAbs ∧
      ∃ s y, (s = 1 ∨ s = -1) ∧ m a b = s * (m a b).natAbs ∧ l b - l a = s * y ∧ y ≠ 0 ∧ (x = 3 * y ∨ x = -(3 * y)) ∧
        ∀ j, j ≠ a → m b j ≠ 0 → n j ≠ 0 →
          n j = 1 ∧ (0 < m b j ∧ l j - l b = -(3 * y) ∨ m b j < 0 ∧ l j - l b = 3 * y) := by
  obtain ⟨e, he, hmem, hall⟩ := hw
  have h2 := hall _ (three_quarks h hb na h1)
  have h3 : 2 * x ∣ 3 * (l a - l b - x) := by
    rcases free_matter h hb na good he hmem with h4 | h4
    · rwa [← h4]
    · rw [← dvd_neg, ← neg_dvd] at h2
      rw [h4, neg_neg, dvd_neg] at h2
      exact h2
  obtain ⟨t, ht⟩ := h3
  obtain ⟨s, hs, hsK⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ m a b = s * (m a b).natAbs := by
    rcases lt_or_gt_of_ne h1 with h4 | h4
    · exact ⟨-1, Or.inr rfl, by omega⟩
    · exact ⟨1, Or.inl rfl, by omega⟩
  have ss : s * s = 1 := by rcases hs with rfl | rfl <;> rfl
  have hx := h.higgs
  have mix := ho.mixed
  rw [← Finset.add_sum_erase Finset.univ (fun j => m b j * n j * (l j - l b)) (Finset.mem_univ a), na,
    h.turned a b] at mix
  have size : ∀ j ∈ Finset.univ.erase a, |m b j * n j * (l j - l b)| = ((m b j).natAbs * n j : ℕ) * |x| := by
    intro j hj
    rw [Nat.cast_mul, Int.natCast_natAbs, abs_mul, abs_mul, Nat.abs_cast]
    by_cases hj1 : m b j = 0
    · rw [hj1, abs_zero, zero_mul, zero_mul, zero_mul]
    · by_cases hj2 : n j = 0
      · rw [hj2, Nat.cast_zero, mul_zero, zero_mul, zero_mul]
      · rcases (good j (Finset.ne_of_mem_erase hj) hj1 hj2).2 with h4 | h4
        · rw [h4]
        · rw [h4, abs_neg]
  have h4 : |∑ j ∈ Finset.univ.erase a, m b j * n j * (l j - l b)| ≤
      ((∑ j ∈ Finset.univ.erase a, (m b j).natAbs * n j : ℕ) : ℤ) * |x| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_congr rfl size, ← Finset.sum_mul, ← Nat.cast_sum]
  have h5 : ∑ j ∈ Finset.univ.erase a, m b j * n j * (l j - l b) = m a b * ((2 * t + 3) * x) := by
    push_cast at mix
    linear_combination mix + m a b * ht
  rw [h5, abs_mul, abs_mul, ← mul_assoc] at h4
  have h6 := le_of_mul_le_mul_right h4 (abs_pos.2 hx)
  have hK : (0 : ℤ) < |m a b| := abs_pos.2 h1
  have hK' : ((m a b).natAbs : ℤ) = |m a b| := Int.natCast_natAbs _
  have hD' : ((∑ j ∈ Finset.univ.erase a, (m b j).natAbs * n j : ℕ) : ℤ) ≤ |m a b| := by
    rw [← hK']
    exact_mod_cast hD
  have h7 : |2 * t + 3| ≤ 1 := by
    have h8 : |m a b| * |2 * t + 3| ≤ |m a b| * 1 := by linarith
    exact le_of_mul_le_mul_left h8 hK
  have h8 : 2 * t + 3 = 1 ∨ 2 * t + 3 = -1 := by
    have := abs_le.1 h7
    omega
  have h9 : |2 * t + 3| = 1 := by rcases h8 with h8 | h8 <;> rw [h8] <;> rfl
  rw [h9, mul_one] at h6
  have hDK : ((∑ j ∈ Finset.univ.erase a, (m b j).natAbs * n j : ℕ) : ℤ) = |m a b| := le_antisymm hD' h6
  obtain ⟨y, hY⟩ : ∃ y, y = s * (l b - l a) := ⟨_, rfl⟩
  have hsy : l b - l a = s * y := by rw [hY, ← mul_assoc, ss, one_mul]
  have hx3 : x = 3 * y ∨ x = -(3 * y) := by
    rw [hY]
    rcases h8 with h8 | h8 <;> rcases hs with rfl | rfl
    · right
      linear_combination -ht - x * h8
    · left
      linear_combination -ht - x * h8
    · left
      linear_combination ht + x * h8
    · right
      linear_combination ht + x * h8
  have hy : y ≠ 0 := fun h10 => hx (by rcases hx3 with h11 | h11 <;> rw [h11, h10] <;> rfl)
  refine ⟨by exact_mod_cast hDK.trans hK'.symm, s, y, hs, hsK, hsy, hy, hx3, ?_⟩
  have total : ∑ j ∈ Finset.univ.erase a,
      y * (3 * y * ((m b j).natAbs * n j : ℕ) + m b j * n j * (l j - l b)) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, hDK, h5, ← hK']
    have h10 : (2 * t + 3) * x = -(3 * (s * y)) := by linear_combination -ht - 3 * hsy
    rw [h10]
    nth_rw 2 [hsK]
    linear_combination -(3 * y ^ 2 * ((m a b).natAbs : ℤ)) * ss
  have term : ∀ j, j ≠ a → m b j ≠ 0 → n j ≠ 0 → n j = 1 ∧ (l j - l b = 3 * y ∨ l j - l b = -(3 * y)) :=
    fun j ja hj nj => by
      obtain ⟨h10, h11⟩ := good j ja hj nj
      refine ⟨h10, ?_⟩
      rcases h11 with h11 | h11 <;> rcases hx3 with h12 | h12 <;> rw [h11, h12]
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg _)
  have nonneg : ∀ j ∈ Finset.univ.erase a,
      0 ≤ y * (3 * y * ((m b j).natAbs * n j : ℕ) + m b j * n j * (l j - l b)) := fun j hj => by
    by_cases hj1 : m b j = 0
    · simp [hj1]
    · by_cases hj2 : n j = 0
      · simp [hj2]
      · obtain ⟨h10, h11⟩ := term j (Finset.ne_of_mem_erase hj) hj1 hj2
        rw [h10, Nat.mul_one, Nat.cast_one, mul_one, Int.natCast_natAbs]
        rcases h11 with h11 | h11 <;> rw [h11]
        · have h12 : 0 ≤ |m b j| + m b j := by linarith [neg_abs_le (m b j)]
          have h13 := mul_nonneg (sq_nonneg y) h12
          linarith
        · have h12 : 0 ≤ |m b j| - m b j := by linarith [le_abs_self (m b j)]
          have h13 := mul_nonneg (sq_nonneg y) h12
          linarith
  intro j ja hj nj
  have h10 := (Finset.sum_eq_zero_iff_of_nonneg nonneg).1 total j (Finset.mem_erase.2 ⟨ja, Finset.mem_univ j⟩)
  obtain ⟨h11, h12⟩ := term j ja hj nj
  have h13 := (mul_eq_zero.1 h10).resolve_left hy
  rw [h11, Nat.mul_one, Nat.cast_one, mul_one, Int.natCast_natAbs] at h13
  refine ⟨h11, ?_⟩
  rcases lt_or_gt_of_ne hj with h14 | h14
  · refine Or.inr ⟨h14, h12.resolve_right fun h15 => ?_⟩
    rw [h15, abs_of_neg h14] at h13
    exact mul_ne_zero hy h14.ne (by linarith)
  · refine Or.inl ⟨h14, h12.resolve_left fun h15 => ?_⟩
    rw [h15, abs_of_pos h14] at h13
    exact mul_ne_zero hy h14.ne' (by linarith)

/-- The strings on the weak stack, sorted into quarks and leptons, if all doublets of leptons have the same charges. -/
private theorem on_stack_sorted {M : Type*} [AddGroup M] {m : ι → ι → ℤ} {n : ι → ℕ} {a b : ι} (h0 : m b b = 0)
    (hm : ∀ i j, m j i = -m i j) {B : ι → Multiset M} (B0 : ∀ j, n j = 0 → B j = 0) {L : Multiset M}
    (h1 : ∀ j, j ≠ a → n j ≠ 0 → 0 < m b j → n j = 1 ∧ between (B b) (B j) = L)
    (h2 : ∀ j, j ≠ a → n j ≠ 0 → m b j < 0 → n j = 1 ∧ between (B j) (B b) = L) {s : ℤ}
    (hs : s = 1 ∨ s = -1) (hK : m a b = s * (m a b).natAbs) :
    stringWeights (onStack b m) B = (m a b).natAbs • (if s = 1 then between (B a) (B b) else between (B b) (B a)) +
      (∑ j ∈ Finset.univ.erase a, (m b j).natAbs * n j) • L := by
  rw [on_stack h0, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), Finset.sum_smul]
  congr 1
  · have h3 := hm a b
    rcases hs with rfl | rfl
    · rw [ite_eq_left rfl, show (m b a).toNat = 0 by omega, zero_smul, zero_add,
        show (m a b).toNat = (m a b).natAbs by omega]
    · rw [ite_eq_right (by decide), show (m a b).toNat = 0 by omega, zero_smul, add_zero,
        show (m b a).toNat = (m a b).natAbs by omega]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have h3 := hm b j
    by_cases nj : n j = 0
    · rw [B0 j nj, nj, mul_zero, zero_smul]
      simp [between]
    · rcases lt_trichotomy (m b j) 0 with h | h | h
      · obtain ⟨e1, e2⟩ := h2 j (Finset.ne_of_mem_erase hj) nj h
        rw [show (m b j).toNat = 0 by omega, zero_smul, zero_add, e2, e1, mul_one,
          show (m j b).toNat = (m b j).natAbs by omega]
      · rw [h, show (m j b).toNat = 0 by omega]
        simp
      · obtain ⟨e1, e2⟩ := h1 j (Finset.ne_of_mem_erase hj) nj h
        rw [show (m j b).toNat = 0 by omega, zero_smul, add_zero, e2, e1, mul_one,
          show (m b j).toNat = (m b j).natAbs by omega]

/-- Reads the charges in the form of `lightWeights` off from those under the forces left over, for strings that do not
end on the weak stack. -/
private def readOff (s : ℤ) (a : ι) (n : ι → ℕ) (e : Fin 3 → Fin (n a)) (w : (∀ k, Fin (n k) → ℤ) × ℤ) :
    ℤ × ℤ × ℤ × ℤ :=
  (-s * ((w.1 a (e 0) - w.1 a (e 1)) / 3), -s * ((w.1 a (e 1) - w.1 a (e 2)) / 3), 0, w.2)

/-- What `readOff` makes of the three branes of the strong stack. -/
private theorem three_branes (s q : ℤ) {k : ℕ} (hk : k = 3) :
    ((Finset.univ : Finset (Fin k)).val.map fun r =>
      ((-s * ((stackCharge k (Pi.single r 1) (Fin.cast hk.symm 0) -
          stackCharge k (Pi.single r 1) (Fin.cast hk.symm 1)) / 3),
        -s * ((stackCharge k (Pi.single r 1) (Fin.cast hk.symm 1) -
          stackCharge k (Pi.single r 1) (Fin.cast hk.symm 2)) / 3), 0, q) : ℤ × ℤ × ℤ × ℤ)) =
      {(-s, 0, 0, q), (s, -s, 0, q), (0, s, 0, q)} := by
  subst hk
  have h1 : ∀ r y : Fin 3, stackCharge 3 (Pi.single r 1) (Fin.cast rfl y) = if r = y then 2 else -1 := by decide
  simp only [h1]
  have h2 : ∀ g : Fin 3 → ℤ × ℤ × ℤ × ℤ, (Finset.univ : Finset (Fin 3)).val.map g = {g 0, g 1, g 2} := fun g => rfl
  rw [h2]
  norm_num

omit [Fintype ι] in
/-- What `readOff` makes of all branes. -/
private theorem read_branes {n : ι → ℕ} {a b : ι} (hb : n b = 2) (hab : a ≠ b) (na : n a = 3) (l : ι → ℤ) (x s : ℤ) :
    (∀ i, i ≠ b → (chargesLeft n l b x i).map (readOff s a n (Fin.cast na.symm)) = lightWeights s a b n l i) ∧
      (chargesLeft n l b x b).map (readOff s a n (Fin.cast na.symm)) = {(0, 0, 0, l b + x), (0, 0, 0, l b - x)} ∧
        ∀ i, ∀ w ∈ chargesLeft n l b x i, 3 ∣ w.1 a (Fin.cast na.symm 0) - w.1 a (Fin.cast na.symm 1) ∧
          3 ∣ w.1 a (Fin.cast na.symm 1) - w.1 a (Fin.cast na.symm 2) := by
  refine ⟨fun i ib => ?_, ?_, fun i w hw => ?_⟩
  · rw [(left_two hb l x).2 i ib, Multiset.map_map]
    unfold lightWeights
    by_cases ia : i = a
    · subst ia
      rw [ite_eq_left rfl]
      have h1 := three_branes s (l i) na
      refine Eq.trans ?_ (h1.trans ?_)
      · refine Multiset.map_congr rfl fun r _ => ?_
        simp only [Function.comp, readOff, Pi.single_eq_same]
      · rfl
    · rw [ite_eq_right ia, ite_eq_right ib, Multiset.map_replicate]
      refine Eq.trans (Multiset.map_congr rfl fun r _ => ?_) (Multiset.map_const' _ (0, 0, 0, l i)) |>.trans ?_
      · simp only [Function.comp, readOff, Pi.single_eq_of_ne (Ne.symm ia)]
        simp
      · simp
  · rw [(left_two hb l x).1]
    simp [readOff]
  · by_cases ib : i = b
    · rw [ib, (left_two hb l x).1] at hw
      have h1 : w = (0, l b + x) ∨ w = (0, l b - x) := by simpa using hw
      rcases h1 with rfl | rfl <;> simp
    · rw [(left_two hb l x).2 i ib] at hw
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hw
      by_cases ia : i = a
      · subst ia
        simp only [Pi.single_eq_same, stackCharge, na]
        constructor
        · exact ⟨(Pi.single r 1 : Fin (n i) → ℤ) (Fin.cast na.symm 0) -
            (Pi.single r 1 : Fin (n i) → ℤ) (Fin.cast na.symm 1), by push_cast; ring⟩
        · exact ⟨(Pi.single r 1 : Fin (n i) → ℤ) (Fin.cast na.symm 1) -
            (Pi.single r 1 : Fin (n i) → ℤ) (Fin.cast na.symm 2), by push_cast; ring⟩
      · simp [Pi.single_eq_of_ne (Ne.symm ia)]

omit [Fintype ι] in
/-- `readOff` respects the differences between branes. -/
private theorem read_strings {n : ι → ℕ} {a b : ι} (hb : n b = 2) (hab : a ≠ b) (na : n a = 3) (l : ι → ℤ) (x s : ℤ)
    (i j : ι) :
    (between (chargesLeft n l b x i) (chargesLeft n l b x j)).map (readOff s a n (Fin.cast na.symm)) =
      between ((chargesLeft n l b x i).map (readOff s a n (Fin.cast na.symm)))
        ((chargesLeft n l b x j).map (readOff s a n (Fin.cast na.symm))) := by
  refine between_map _ fun u hu v hv => ?_
  obtain ⟨h1, h2⟩ := (read_branes hb hab na l x s).2.2 i u hu
  obtain ⟨h3, h4⟩ := (read_branes hb hab na l x s).2.2 j v hv
  simp only [readOff, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Prod.mk_sub_mk, sub_zero]
  rw [show v.1 a (Fin.cast na.symm 0) - u.1 a (Fin.cast na.symm 0) - (v.1 a (Fin.cast na.symm 1) -
      u.1 a (Fin.cast na.symm 1)) = v.1 a (Fin.cast na.symm 0) - v.1 a (Fin.cast na.symm 1) -
      (u.1 a (Fin.cast na.symm 0) - u.1 a (Fin.cast na.symm 1)) by ring,
    show v.1 a (Fin.cast na.symm 1) - u.1 a (Fin.cast na.symm 1) - (v.1 a (Fin.cast na.symm 2) -
      u.1 a (Fin.cast na.symm 2)) = v.1 a (Fin.cast na.symm 1) - v.1 a (Fin.cast na.symm 2) -
      (u.1 a (Fin.cast na.symm 1) - u.1 a (Fin.cast na.symm 2)) by ring,
    Int.sub_ediv_of_dvd _ h1, Int.sub_ediv_of_dvd _ h2, mul_sub, mul_sub]

/-- The list of one family, sorted by the charges under light: quarks, leptons, the two kinds of antiquarks and the
positron. -/
private theorem family_list (y : ℤ) :
    ({(1, 0, 1), (1, 0, -1), (-1, 1, 1), (-1, 1, -1), (0, -1, 1), (0, -1, -1)} : Multiset (ℤ × ℤ × ℤ)).map (tag y) +
        ({(0, 0, 1), (0, 0, -1)} : Multiset (ℤ × ℤ × ℤ)).map (tag (-(3 * y))) +
      (({(-1, 0, 0), (1, -1, 0), (0, 1, 0)} : Multiset (ℤ × ℤ × ℤ)).map (tag (-(4 * y))) +
        ({(-1, 0, 0), (1, -1, 0), (0, 1, 0)} : Multiset (ℤ × ℤ × ℤ)).map (tag (2 * y)) + {(0, 0, 0, 6 * y)}) =
      (smFamily.weights : Multiset (ℤ × ℤ × ℤ × ℤ)).map fun w => (w.1, w.2.1, w.2.2.1, y * w.2.2.2) := by
  obtain ⟨L, hL⟩ : ∃ L : Multiset (ℤ × ℤ × ℤ), L = {(0, 0, 1), (0, 0, -1)} := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Multiset (ℤ × ℤ × ℤ), E = {(0, 0, 0)} := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Multiset (ℤ × ℤ × ℤ), Q = {(1, 0, 1), (1, 0, -1), (-1, 1, 1), (-1, 1, -1), (0, -1, 1),
    (0, -1, -1)} := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Multiset (ℤ × ℤ × ℤ), U = {(-1, 0, 0), (1, -1, 0), (0, 1, 0)} := ⟨_, rfl⟩
  have scale : ∀ (k : ℤ) (W : Multiset (ℤ × ℤ × ℤ)), (W.map (tag k)).map (fun w => (w.1, w.2.1, w.2.2.1, y * w.2.2.2)) =
      W.map (tag (y * k)) := fun k W => by
    rw [Multiset.map_map]
    rfl
  have fam : (smFamily.weights : Multiset (ℤ × ℤ × ℤ × ℤ)) = Q.map (tag 1) + L.map (tag (-3)) +
      (U.map (tag (-4)) + U.map (tag 2) + E.map (tag 6)) := by
    rw [hQ, hU, hL, hE]
    decide +kernel
  have last : ({(0, 0, 0, 6 * y)} : Multiset (ℤ × ℤ × ℤ × ℤ)) = E.map (tag (6 * y)) := by
    rw [hE]
    rfl
  rw [← hQ, ← hU, ← hL, last, fam]
  simp only [Multiset.map_add, scale]
  rw [mul_one, show y * -4 = -(4 * y) by ring, show y * 2 = 2 * y by ring, show y * -3 = -(3 * y) by ring,
    show y * 6 = 6 * y by ring]

/-- The quarks of one family and their partners, for both directions of the strings. -/
private theorem quark_list {s y α β x : ℤ} (hs : s = 1 ∨ s = -1) (h : β - α = s * y)
    (hx : x = 3 * y ∨ x = -(3 * y)) {A L : Multiset (ℤ × ℤ × ℤ × ℤ)}
    (hA : A = ({(-s, 0, 0), (s, -s, 0), (0, s, 0)} : Multiset (ℤ × ℤ × ℤ)).map (tag α))
    (hL : L = ({(0, 0, 1), (0, 0, -1)} : Multiset (ℤ × ℤ × ℤ)).map (tag β)) :
    (if s = 1 then between A L else between L A) = ({(1, 0, 1), (1, 0, -1), (-1, 1, 1), (-1, 1, -1), (0, -1, 1),
        (0, -1, -1)} : Multiset (ℤ × ℤ × ℤ)).map (tag y) ∧
      (if s = 1 then between {(0, 0, 0, β + x), (0, 0, 0, β - x)} A
        else between A {(0, 0, 0, β + x), (0, 0, 0, β - x)}) =
        ({(-1, 0, 0), (1, -1, 0), (0, 1, 0)} : Multiset (ℤ × ℤ × ℤ)).map (tag (-(4 * y))) +
          ({(-1, 0, 0), (1, -1, 0), (0, 1, 0)} : Multiset (ℤ × ℤ × ℤ)).map (tag (2 * y)) := by
  have pair : ({(0, 0, 0, β + x), (0, 0, 0, β - x)} : Multiset (ℤ × ℤ × ℤ × ℤ)) =
      ({(0, 0, 0)} : Multiset (ℤ × ℤ × ℤ)).map (tag (β + x)) + ({(0, 0, 0)} : Multiset (ℤ × ℤ × ℤ)).map (tag (β - x)) :=
    rfl
  rw [pair, hA, hL]
  unfold between
  rcases hs with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl, Multiset.add_product, Multiset.map_add, tagged, tagged, tagged]
    rw [show β - α = y by linarith]
    constructor
    · congr 1
    · have e1 : (({(0, 0, 0)} : Multiset (ℤ × ℤ × ℤ)) ×ˢ ({(-1, 0, 0), (1, -1, 0), (0, 1, 0)} :
          Multiset (ℤ × ℤ × ℤ))).map (fun x => x.2 - x.1) = {(-1, 0, 0), (1, -1, 0), (0, 1, 0)} := by decide +kernel
      rw [e1]
      rcases hx with rfl | rfl
      · rw [show α - (β + 3 * y) = -(4 * y) by linarith, show α - (β - 3 * y) = 2 * y by linarith]
      · rw [show α - (β + -(3 * y)) = 2 * y by linarith, show α - (β - -(3 * y)) = -(4 * y) by linarith, add_comm]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), Multiset.product_add, Multiset.map_add, tagged, tagged,
      tagged]
    rw [show α - β = y by linarith]
    constructor
    · congr 1
      decide +kernel
    · have e1 : (({(- -1, 0, 0), (-1, - -1, 0), (0, -1, 0)} : Multiset (ℤ × ℤ × ℤ)) ×ˢ ({(0, 0, 0)} :
          Multiset (ℤ × ℤ × ℤ))).map (fun x => x.2 - x.1) = {(-1, 0, 0), (1, -1, 0), (0, 1, 0)} := by decide +kernel
      rw [e1]
      rcases hx with rfl | rfl
      · rw [show β + 3 * y - α = 2 * y by linarith, show β - 3 * y - α = -(4 * y) by linarith, add_comm]
      · rw [show β + -(3 * y) - α = -(4 * y) by linarith, show β - -(3 * y) - α = 2 * y by linarith]

/-- With few matter fields the list of the charges of all strings is that of whole families, apart from strings off the
weak stack that feel nothing. -/
private theorem weights_of_few {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} {a b : ι} {x : ℤ}
    (h : MassesFromOneHiggs m n l b x) (hb : n b = 2) (na : n a = 3) (h1 : m a b ≠ 0) {s y : ℤ}
    (hs : s = 1 ∨ s = -1) (hsK : m a b = s * (m a b).natAbs) (hsy : l b - l a = s * y) (hy : y ≠ 0)
    (hx3 : x = 3 * y ∨ x = -(3 * y))
    (hD : ∑ j ∈ Finset.univ.erase a, (m b j).natAbs * n j = (m a b).natAbs)
    (hg : ∀ j, j ≠ a → m b j ≠ 0 → n j ≠ 0 →
      n j = 1 ∧ (0 < m b j ∧ l j - l b = -(3 * y) ∨ m b j < 0 ∧ l j - l b = 3 * y)) :
    stringWeights m (lightWeights s a b n l) = ((m a b).natAbs •
      (smFamily.weights : Multiset (ℤ × ℤ × ℤ × ℤ)).map fun w => (w.1, w.2.1, w.2.2.1, y * w.2.2.2)) +
        Multiset.replicate ((matterLeft (offStack b m) n l b x).count 0) 0 := by
  have hab : a ≠ b := by
    rintro rfl
    have := h.turned a a
    omega
  have h0 : m b b = 0 := by
    have := h.turned b b
    omega
  have jb : ∀ {j}, m b j ≠ 0 → j ≠ b := fun {j} hj => by
    rintro rfl
    exact hj h0
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : Multiset ((∀ k, Fin (n k) → ℤ) × ℤ), L₀ = {0, (0, -(6 * y))} := ⟨_, rfl⟩
  have pair : ({(0, -(3 * y) - x), (0, -(3 * y) + x)} : Multiset ((∀ k, Fin (n k) → ℤ) × ℤ)) = L₀ := by
    rw [hL₀]
    rcases hx3 with rfl | rfl
    · rw [show -(3 * y) - 3 * y = -(6 * y) by ring, show -(3 * y) + 3 * y = 0 by ring]
      exact Multiset.pair_comm _ _
    · rw [show -(3 * y) - -(3 * y) = 0 by ring, show -(3 * y) + -(3 * y) = -(6 * y) by ring]
      rfl
  have onL := on_stack_sorted (n := n) h0 h.turned (B := chargesLeft n l b x) (L := L₀)
    (fun j nj => Multiset.card_eq_zero.1 ((left_card n l b x j).trans nj))
    (fun j ja nj pos => by
      obtain ⟨n1, h2⟩ := hg j ja pos.ne' nj
      refine ⟨n1, ?_⟩
      rw [to_single hb l x (jb pos.ne') n1, (h2.resolve_right fun h3 => absurd h3.1 (by omega)).2, pair])
    (fun j ja nj neg => by
      obtain ⟨n1, h2⟩ := hg j ja neg.ne nj
      refine ⟨n1, ?_⟩
      rw [← between_neg, to_single hb l x (jb neg.ne) n1, (h2.resolve_left fun h3 => absurd h3.1 (by omega)).2, ← pair]
      rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Prod.neg_mk, Prod.neg_mk, neg_zero,
        show -(3 * y - x) = -(3 * y) + x by ring, show -(3 * y + x) = -(3 * y) - x by ring]
      exact Multiset.pair_comm _ _) hs hsK
  obtain ⟨L₁, hL₁⟩ : ∃ L₁ : Multiset (ℤ × ℤ × ℤ), L₁ = {(0, 0, 1), (0, 0, -1)} := ⟨_, rfl⟩
  have Wa : lightWeights s a b n l a =
      ({(-s, 0, 0), (s, -s, 0), (0, s, 0)} : Multiset (ℤ × ℤ × ℤ)).map (tag (l a)) := by
    rw [lightWeights, ite_eq_left rfl]
    rfl
  have Wb : lightWeights s a b n l b = L₁.map (tag (l b)) := by
    rw [lightWeights, ite_eq_right hab.symm, ite_eq_left rfl, hL₁]
    rfl
  have W1 : ∀ j, j ≠ a → j ≠ b → n j = 1 →
      lightWeights s a b n l j = ({(0, 0, 0)} : Multiset (ℤ × ℤ × ℤ)).map (tag (l j)) := fun j ja jb nj => by
    rw [lightWeights, ite_eq_right ja, ite_eq_right jb, nj]
    rfl
  have onR := on_stack_sorted (n := n) h0 h.turned (B := lightWeights s a b n l) (L := L₁.map (tag (-(3 * y))))
    (fun j nj => by
      have ja : j ≠ a := by rintro rfl; omega
      have jb : j ≠ b := by rintro rfl; omega
      rw [lightWeights, ite_eq_right ja, ite_eq_right jb, nj]
      rfl)
    (fun j ja nj pos => by
      obtain ⟨n1, h2⟩ := hg j ja pos.ne' nj
      refine ⟨n1, ?_⟩
      rw [Wb, W1 j ja (jb pos.ne') n1, between, tagged, (h2.resolve_right fun h3 => absurd h3.1 (by omega)).2, hL₁]
      congr 1
      decide +kernel)
    (fun j ja nj neg => by
      obtain ⟨n1, h2⟩ := hg j ja neg.ne nj
      refine ⟨n1, ?_⟩
      rw [Wb, W1 j ja (jb neg.ne) n1, between, tagged,
        show l b - l j = -(3 * y) by linarith [(h2.resolve_left fun h3 => absurd h3.1 (by omega)).2], hL₁]
      congr 1) hs hsK
  have offR : stringWeights (offStack b m) (lightWeights s a b n l) =
      (matterLeft (offStack b m) n l b x).map (readOff s a n (Fin.cast na.symm)) := by
    have hmap : ∀ (S : Finset ι) (g : ι → Multiset ((∀ k, Fin (n k) → ℤ) × ℤ)),
        (∑ i ∈ S, g i).map (readOff s a n (Fin.cast na.symm)) = ∑ i ∈ S, (g i).map (readOff s a n (Fin.cast na.symm)) :=
      fun S g => map_sum (Multiset.mapAddMonoidHom (readOff s a n (Fin.cast na.symm))) g S
    unfold matterLeft
    rw [weights_eq, weights_eq, hmap]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmap]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Multiset.map_nsmul]
    by_cases hij : i = b ∨ j = b
    · simp [offStack, hij]
    · push Not at hij
      rw [read_strings hb hab na, (read_branes hb hab na l x s).1 i hij.1, (read_branes hb hab na l x s).1 j hij.2]
  have offL : matterLeft (offStack b m) n l b x =
      ((matterLeft (onStack b m) n l b x).filter (· ≠ 0)).map (fun w => -w) +
        Multiset.replicate ((matterLeft (offStack b m) n l b x).count 0) 0 := by
    rw [h.masses, ← Multiset.filter_eq' (matterLeft (offStack b m) n l b x) 0]
    have h2 := (Multiset.filter_add_not (fun w => w ≠ 0) (matterLeft (offStack b m) n l b x)).symm
    simpa only [ne_eq, not_not] using h2
  have Q0 : (0 : (∀ k, Fin (n k) → ℤ) × ℤ) ∉
      if s = 1 then between (chargesLeft n l b x a) (chargesLeft n l b x b)
        else between (chargesLeft n l b x b) (chargesLeft n l b x a) := by
    have h2 : (0 : (∀ k, Fin (n k) → ℤ) × ℤ) ∉ between (chargesLeft n l b x b) (chargesLeft n l b x a) := fun h3 => by
      have := (free_string hb hab (e := 0) h3).1
      omega
    split_ifs
    · rw [← between_neg]
      intro h3
      obtain ⟨w, hw, h4⟩ := Multiset.mem_map.1 h3
      rw [neg_eq_zero.1 h4] at hw
      exact h2 hw
    · exact h2
  have L0 : L₀.filter (· ≠ 0) = {(0, -(6 * y))} := by
    have h2 : ((0, -(6 * y)) : (∀ k, Fin (n k) → ℤ) × ℤ) ≠ 0 := fun h3 => hy (by
      have := congrArg Prod.snd h3
      simp only [Prod.snd_zero] at this
      omega)
    rw [hL₀, Multiset.insert_eq_cons, Multiset.filter_cons_of_neg (p := (· ≠ 0)) _ (not_not.2 rfl),
      Multiset.filter_singleton, ite_eq_left h2]
  have Q1 : (if s = 1 then between (chargesLeft n l b x a) (chargesLeft n l b x b)
      else between (chargesLeft n l b x b) (chargesLeft n l b x a)).filter (· ≠ 0) =
        if s = 1 then between (chargesLeft n l b x a) (chargesLeft n l b x b)
          else between (chargesLeft n l b x b) (chargesLeft n l b x a) :=
    Multiset.filter_eq_self.2 fun w hw hw0 => Q0 (hw0 ▸ hw)
  have off : stringWeights (offStack b m) (lightWeights s a b n l) = (m a b).natAbs •
      ((if s = 1 then between {(0, 0, 0, l b + x), (0, 0, 0, l b - x)} (lightWeights s a b n l a)
        else between (lightWeights s a b n l a) {(0, 0, 0, l b + x), (0, 0, 0, l b - x)}) + {(0, 0, 0, 6 * y)}) +
          Multiset.replicate ((matterLeft (offStack b m) n l b x).count 0) 0 := by
    have z0 : readOff s a n (Fin.cast na.symm) 0 = 0 := by simp [readOff]
    rw [offR, offL, Multiset.map_add, Multiset.map_replicate, z0, ← offL]
    congr 1
    rw [matterLeft, onL, hD, ← smul_add, Multiset.filter_nsmul, Multiset.filter_add,
      Q1, L0, Multiset.map_nsmul, Multiset.map_nsmul, Multiset.map_add, Multiset.map_add]
    congr 2
    · split_ifs
      · rw [between_neg, read_strings hb hab na, (read_branes hb hab na l x s).1 a hab,
          (read_branes hb hab na l x s).2.1]
      · rw [between_neg, read_strings hb hab na, (read_branes hb hab na l x s).1 a hab,
          (read_branes hb hab na l x s).2.1]
    · simp [readOff]
  obtain ⟨q1, q2⟩ := quark_list hs hsy hx3 Wa (Wb.trans (by rw [hL₁]))
  rw [on_and_off b m, onR, off, hD, ← add_assoc, ← smul_add, ← smul_add, q1, q2, hL₁, family_list]

/-- With few matter fields no string ends on a further stack of two or more branes. -/
private theorem no_other_force {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} {a b : ι} {x : ℤ}
    (h : MassesFromOneHiggs m n l b x) (hb : n b = 2)
    (hg : ∀ j, j ≠ a → m b j ≠ 0 → n j ≠ 0 → n j = 1) (i j : ι) (hij : m i j ≠ 0) (hi : 1 ≤ n i) (hj : 2 ≤ n j) :
    j = a ∨ j = b := by
  by_contra hno
  push Not at hno
  obtain ⟨ja, jb⟩ := hno
  have h0 : m b b = 0 := by
    have := h.turned b b
    omega
  have ne : i ≠ j := by
    rintro rfl
    have := h.turned i i
    omega
  have ib : i ≠ b := by
    rintro rfl
    have := hg j ja hij (by omega)
    omega
  have brane : ∀ k, k ≠ b → ∀ w ∈ chargesLeft n l b x k, ∃ r : Fin (n k),
      w = (Pi.single k (stackCharge (n k) (Pi.single r 1)), l k) :=
    fun k kb w hw => by
      rw [(left_two hb l x).2 k kb] at hw
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hw
      exact ⟨r, rfl⟩
  have none : ∀ w ∈ matterLeft (onStack b m) n l b x, w.1 j = 0 := fun w hw => by
    unfold matterLeft at hw
    rw [on_stack h0, Multiset.mem_sum] at hw
    obtain ⟨k, -, hk⟩ := hw
    have key : m b k ≠ 0 ∧ ∃ u ∈ chargesLeft n l b x b, ∃ v ∈ chargesLeft n l b x k, w = v - u ∨ w = u - v := by
      have h3 := h.turned b k
      rcases Multiset.mem_add.1 hk with h2 | h2
      · obtain ⟨h4, h5⟩ := Multiset.mem_nsmul.1 h2
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := Multiset.mem_map.1 h5
        obtain ⟨hu, hv⟩ := Multiset.mem_product.1 huv
        exact ⟨by omega, u, hu, v, hv, Or.inl rfl⟩
      · obtain ⟨h4, h5⟩ := Multiset.mem_nsmul.1 h2
        obtain ⟨⟨v, u⟩, huv, rfl⟩ := Multiset.mem_map.1 h5
        obtain ⟨hv, hu⟩ := Multiset.mem_product.1 huv
        exact ⟨by omega, u, hu, v, hv, Or.inr rfl⟩
    obtain ⟨hk0, u, hu, v, hv, huv⟩ := key
    have kb : k ≠ b := by
      rintro rfl
      exact hk0 h0
    have u0 : u.1 = 0 := by
      rw [(left_two hb l x).1] at hu
      have h1 : u = (0, l b + x) ∨ u = (0, l b - x) := by simpa using hu
      rcases h1 with rfl | rfl <;> rfl
    have v0 : v.1 j = 0 := by
      obtain ⟨r, rfl⟩ := brane k kb v hv
      by_cases kj : k = j
      · subst kj
        have := hg k ja hk0 (by omega)
        omega
      · exact Pi.single_eq_of_ne (Ne.symm kj) _
    rcases huv with rfl | rfl
    · rw [Prod.fst_sub, Pi.sub_apply, v0, u0, Pi.zero_apply, sub_zero]
    · rw [Prod.fst_sub, Pi.sub_apply, v0, u0, Pi.zero_apply, sub_zero]
  have none' : ∀ w ∈ matterLeft (offStack b m) n l b x, w.1 j = 0 := fun w hw => by
    rcases eq_or_ne w 0 with rfl | w0
    · rfl
    have h1 : w ∈ (matterLeft (offStack b m) n l b x).filter (· ≠ 0) := Multiset.mem_filter.2 ⟨hw, w0⟩
    rw [← h.masses] at h1
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 h1
    rw [Prod.fst_neg, Pi.neg_apply, none u (Multiset.mem_filter.1 hu).1, neg_zero]
  have r : Fin (n i) := ⟨0, by omega⟩
  have r' : Fin (n j) := ⟨0, by omega⟩
  have hu : ((Pi.single i (stackCharge (n i) (Pi.single r 1)), l i) : (∀ k, Fin (n k) → ℤ) × ℤ) ∈
      chargesLeft n l b x i := by
    rw [(left_two hb l x).2 i ib]
    exact Multiset.mem_map.2 ⟨r, Finset.mem_univ r, rfl⟩
  have hv : ((Pi.single j (stackCharge (n j) (Pi.single r' 1)), l j) : (∀ k, Fin (n k) → ℤ) × ℤ) ∈
      chargesLeft n l b x j := by
    rw [(left_two hb l x).2 j jb]
    exact Multiset.mem_map.2 ⟨r', Finset.mem_univ r', rfl⟩
  have off : ∀ i j, i ≠ b → j ≠ b → offStack b m i j = m i j := fun i j h1 h2 => by simp [offStack, h1, h2]
  have h3 := h.turned i j
  have h4 : stackCharge (n j) (Pi.single r' 1) = 0 := by
    rcases lt_or_gt_of_ne hij with h5 | h5
    · have h6 := none' ((Pi.single i (stackCharge (n i) (Pi.single r 1)), l i) -
          (Pi.single j (stackCharge (n j) (Pi.single r' 1)), l j)) (by
        unfold matterLeft
        rw [weights_eq]
        refine Multiset.mem_sum.2 ⟨j, Finset.mem_univ j, Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, ?_⟩⟩
        rw [off j i jb ib]
        exact Multiset.mem_nsmul.2 ⟨by omega, Multiset.mem_map.2 ⟨(_, _), Multiset.mem_product.2 ⟨hv, hu⟩, rfl⟩⟩)
      simpa [Pi.single_eq_of_ne ne.symm] using h6
    · have h6 := none' ((Pi.single j (stackCharge (n j) (Pi.single r' 1)), l j) -
          (Pi.single i (stackCharge (n i) (Pi.single r 1)), l i)) (by
        unfold matterLeft
        rw [weights_eq]
        refine Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, Multiset.mem_sum.2 ⟨j, Finset.mem_univ j, ?_⟩⟩
        rw [off i j ib jb]
        exact Multiset.mem_nsmul.2 ⟨by omega, Multiset.mem_map.2 ⟨(_, _), Multiset.mem_product.2 ⟨hu, hv⟩, rfl⟩⟩)
      simpa [Pi.single_eq_of_ne ne.symm] using h6
  have := (brane_charge r').1 h4
  omega

/-- Four plain facts about our world and one condition of the theory: one Higgs field gives all charged matter its mass,
the force of the stack `a` can tell a colour from its opposite, there is a neutrino, everything free has a whole charge,
and the force of the stack `b` has no anomaly. The strings between `a` and `b` are the quarks, in `|m a b|` families. No
number of our world is put in, except that there is one Higgs field and one light. -/
structure FeaturesOfOurWorld (m : ι → ι → ℤ) (n : ι → ℕ) (l : ι → ℤ) (a b : ι) (x : ℤ) : Prop
    extends MassesFromOneHiggs m n l b x, NoWeakAnomaly m n l b where
  /-- The force of the stack `a` can tell a colour from its opposite. -/
  colour : StaysMassless (colours (n a))
  /-- There is a neutrino. -/
  neutrino : HasNeutrino m n l b x
  /-- Some matter feels only the light that is left over, and everything free has a whole charge. -/
  whole : WholeCharges m n l b x

/-- The mixing of the `|m a b|` families of quarks can tell matter from antimatter: there is a mixing table for them
that cannot be made real by a choice of phases, see `matter_differs_iff`. -/
def MixingTellsAntimatter (m : ι → ι → ℤ) (a b : ι) : Prop :=
  ∃ V ∈ Matrix.unitaryGroup (Fin (m a b).natAbs) ℂ, ¬ CanBeMadeReal V

/-- The number of neutrinos: of the strings on the stack `b` that feel none of the forces left over. -/
def neutrinos (m : ι → ι → ℤ) (n : ι → ℕ) (l : ι → ℤ) (b : ι) (x : ℤ) : ℕ :=
  (matterLeft (onStack b m) n l b x).count 0

/-- The number of strings off the stack `b` that feel none of the forces left over. A coupling with the Higgs field can
give a neutrino a mass only together with one of them. They are often called right-handed neutrinos. -/
def partners (m : ι → ι → ℤ) (n : ι → ℕ) (l : ι → ℤ) (b : ι) (x : ℤ) : ℕ :=
  (matterLeft (offStack b m) n l b x).count 0

/-- Couplings that contain the Higgs field once can give a mass to at least `r` neutrinos. Each of them joins a neutrino
with a partner. Their strengths are the numbers in the table `M`, with one row for each neutrino and one column for each
partner. A combination of neutrinos that couples with no partner gets no mass, and the rank of `M` counts how many
independent ones do couple. -/
def NeutrinosCanHaveMass (r : ℕ) (m : ι → ι → ℤ) (n : ι → ℕ) (l : ι → ℤ) (b : ι) (x : ℤ) : Prop :=
  ∃ M : Matrix (Fin (neutrinos m n l b x)) (Fin (partners m n l b x)) ℂ, r ≤ M.rank

/-- The matter is `K` families of the Standard Model or of its mirror image and `r` strings that feel none of the
forces, and nothing else. There are a stack `a` of three and a stack `b` of two branes, and no string ends on another
stack of two or more. The list of the charges of all strings under the strong force, the weak force and light is `K`
times that of `smFamily`, where light is `6Y` times a unit `y`, together with `r` entries whose charges are all zero.
For `s = -1` colour is turned over in `lightWeights`. -/
def IsFamilies (K r : ℕ) (m : ι → ι → ℤ) (n : ι → ℕ) (l : ι → ℤ) : Prop :=
  ∃ s y a b, (s = 1 ∨ s = -1) ∧ y ≠ 0 ∧ n a = 3 ∧ n b = 2 ∧
    (∀ i j, m i j ≠ 0 → 1 ≤ n i → 2 ≤ n j → j = a ∨ j = b) ∧
      stringWeights m (lightWeights s a b n l) =
        (K • (smFamily.weights : Multiset (ℤ × ℤ × ℤ × ℤ)).map fun w => (w.1, w.2.1, w.2.2.1, y * w.2.2.2)) +
          Multiset.replicate r 0

/-- `K` families and `r` strings that feel nothing have `15 K + r` matter fields. -/
private theorem families_card {K r : ℕ} {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} (h : IsFamilies K r m n l) :
    (stringsOnStacks m n).card = 15 * K + r := by
  obtain ⟨s, y, a, b, -, -, na, nb, -, hW⟩ := h
  have cards : ∀ j, (lightWeights s a b n l j).card = n j := fun j => by
    rw [lightWeights, Multiset.card_map]
    split_ifs with h1 h2
    · rw [h1, na]
      rfl
    · rw [h2, nb]
      rfl
    · exact Multiset.card_replicate _ _
  have h1 : (stringWeights m (lightWeights s a b n l)).card = (stringsOnStacks m n).card := by
    rw [card_strings, stringWeights]
    simp [Multiset.card_sum, cards]
  have h2 : (smFamily.weights : Multiset (ℤ × ℤ × ℤ × ℤ)).card = 15 := by decide +kernel
  rw [← h1, hW, Multiset.card_add, Multiset.card_nsmul, Multiset.card_map, h2, Multiset.card_replicate, mul_comm]

/-- If the Higgs field ends on a single brane, no light is left over. -/
private theorem no_light_left {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} {b : ι} {x : ℤ} (hb : n b = 1) :
    ∀ w ∈ matterLeft m n l b x, w.2 = 0 := by
  have brane : ∀ i, ∀ u ∈ chargesLeft n l b x i, u.2 = 0 := fun i u hu => by
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hu
    by_cases ib : i = b
    · subst ib
      have h1 : (r : ℕ) = 0 := by
        have := r.isLt
        omega
      simp [h1, hb]
    · simp [ib, hb]
  intro w hw
  unfold matterLeft at hw
  rw [weights_eq] at hw
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hw
  obtain ⟨j, -, hj⟩ := Multiset.mem_sum.1 hi
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_nsmul.1 hj).2
  obtain ⟨hu, hv⟩ := Multiset.mem_product.1 huv
  rw [Prod.snd_sub, brane i u hu, brane j v hv, sub_zero]

/-- **If one Higgs field on which light acts gives a mass to all charged strings on its stack, if there are strings on
this stack, and if some matter feels the light that is left over, then the stack has exactly two branes.** With a single
brane no light is left over, because the Higgs field feels light and breaks all of it. With three or more branes a part
of the force of this stack is left over. Every string on it has parts that feel this force, and strings off the stack do
not feel it. So these parts find no partner with the opposite charges. With two branes nothing of their force is left
except for its part in the light that is left. "All charged strings" means those that feel one of the forces left over,
and the masses are those of `MassesFromOneHiggs`. That one Higgs field breaks the whole force of an `SU(n)` only for
`n = 2` is textbook. So the number two of the weak force need not be put in. -/
theorem higgs_stack_has_two_branes {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} {b j : ι} {x : ℤ}
    (h : MassesFromOneHiggs m n l b x) (hj : m b j ≠ 0) (nj : n j ≠ 0) (hl : ∃ w ∈ matterLeft m n l b x, w.2 ≠ 0) :
    n b = 2 := by
  by_contra hne
  have hw : 2 ≤ n b := by
    have h1 := h.ends
    have h2 : n b ≠ 1 := fun h3 => by
      obtain ⟨w, hw, h4⟩ := hl
      exact h4 (no_light_left h3 w hw)
    omega
  have h0 : m b b = 0 := by
    have := h.turned b b
    omega
  have jb : j ≠ b := by
    rintro rfl
    exact hj h0
  obtain ⟨r, hr⟩ : ∃ r : Fin (n b), (r : ℕ) = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨t⟩ : Nonempty (Fin (n j)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨u, hu, hur⟩ : ∃ u ∈ chargesLeft n l b x b, u.1 b r = (n b : ℤ) - 2 := by
    refine ⟨_, Multiset.mem_map.2 ⟨r, Finset.mem_univ r, rfl⟩, ?_⟩
    rw [ite_eq_right (not_not.2 rfl), ite_eq_right (by omega)]
    simp [hr]
  obtain ⟨v, hv, hvr⟩ : ∃ v ∈ chargesLeft n l b x j, v.1 b r = 0 := by
    refine ⟨_, Multiset.mem_map.2 ⟨t, Finset.mem_univ t, rfl⟩, ?_⟩
    rw [ite_eq_left jb]
    simp [Pi.single_eq_of_ne jb.symm]
  have off : ∀ w ∈ matterLeft (offStack b m) n l b x, w.1 b r = 0 := fun w hw => by
    unfold matterLeft at hw
    rw [weights_eq] at hw
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hw
    obtain ⟨k, -, hk⟩ := Multiset.mem_sum.1 hi
    obtain ⟨h1, h2⟩ := Multiset.mem_nsmul.1 hk
    have h3 : i ≠ b ∧ k ≠ b := by
      by_contra h4
      exact h1 (by simp [offStack, show i = b ∨ k = b by tauto])
    have h4 : ∀ i ≠ b, ∀ z ∈ chargesLeft n l b x i, z.1 b r = 0 := fun i ib z hz => by
      obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hz
      rw [ite_eq_left ib]
      simp [Pi.single_eq_of_ne ib.symm]
    obtain ⟨⟨z, z'⟩, hz, rfl⟩ := Multiset.mem_map.1 h2
    obtain ⟨h5, h6⟩ := Multiset.mem_product.1 hz
    simp only [Prod.fst_sub, Pi.sub_apply]
    rw [h4 i h3.1 z h5, h4 k h3.2 z' h6, sub_zero]
  obtain ⟨w, hw, hwr⟩ : ∃ w ∈ matterLeft (onStack b m) n l b x, w.1 b r ≠ 0 := by
    unfold matterLeft
    rw [on_stack h0]
    have ht := h.turned b j
    rcases lt_or_gt_of_ne hj with h1 | h1
    · refine ⟨u - v, Multiset.mem_sum.2 ⟨j, Finset.mem_univ j, Multiset.mem_add.2 (Or.inr (Multiset.mem_nsmul.2
        ⟨by omega, Multiset.mem_map.2 ⟨(v, u), Multiset.mem_product.2 ⟨hv, hu⟩, rfl⟩⟩))⟩, ?_⟩
      rw [Prod.fst_sub, Pi.sub_apply, Pi.sub_apply, hur, hvr]
      omega
    · refine ⟨v - u, Multiset.mem_sum.2 ⟨j, Finset.mem_univ j, Multiset.mem_add.2 (Or.inl (Multiset.mem_nsmul.2
        ⟨by omega, Multiset.mem_map.2 ⟨(u, v), Multiset.mem_product.2 ⟨hu, hv⟩, rfl⟩⟩))⟩, ?_⟩
      rw [Prod.fst_sub, Pi.sub_apply, Pi.sub_apply, hur, hvr]
      omega
  have h1 : w ∈ (matterLeft (onStack b m) n l b x).filter (· ≠ 0) :=
    Multiset.mem_filter.2 ⟨hw, by rintro rfl; exact hwr rfl⟩
  have h2 := Multiset.mem_map_of_mem (fun w => -w) h1
  rw [h.masses] at h2
  have h3 := off _ (Multiset.mem_filter.1 h2).1
  rw [Prod.fst_neg, Pi.neg_apply, Pi.neg_apply, neg_eq_zero] at h3
  exact hwr h3

/-- Every family of quarks brings at least twelve matter fields, six quarks and their partners. The strings off the weak
stack that feel nothing come on top. -/
private theorem many_fields {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} {a b : ι} {x : ℤ}
    (h : MassesFromOneHiggs m n l b x) (hb : n b = 2) (hs : 3 ≤ n a) :
    12 * (m a b).natAbs + partners m n l b x ≤ (stringsOnStacks m n).card := by
  unfold partners
  have e1 := field_count h hb
  have kab : (m b a).natAbs = (m a b).natAbs := by rw [h.turned a b, Int.natAbs_neg]
  have ga : (if n a = 1 ∧ (l a - l b = x ∨ l a - l b = -x) then 1 else 0) = 0 := ite_eq_right fun h4 => by omega
  rw [← Finset.add_sum_erase Finset.univ (fun j => (m b j).natAbs * n j) (Finset.mem_univ a), kab] at e1
  rw [← Finset.add_sum_erase Finset.univ (fun j => (m b j).natAbs *
    if n j = 1 ∧ (l j - l b = x ∨ l j - l b = -x) then 1 else 0) (Finset.mem_univ a), ga, mul_zero, zero_add] at e1
  have e4 : ∑ j ∈ Finset.univ.erase a, ((m b j).natAbs * if n j = 1 ∧ (l j - l b = x ∨ l j - l b = -x) then 1 else 0) ≤
      ∑ j ∈ Finset.univ.erase a, (m b j).natAbs * n j := Finset.sum_le_sum fun j _ => by
    refine Nat.mul_le_mul_left _ ?_
    split_ifs with h4
    · exact h4.1.ge
    · exact Nat.zero_le _
  have e5 : (m a b).natAbs * 3 ≤ (m a b).natAbs * n a := Nat.mul_le_mul_left _ hs
  omega

/-- **The force `SU(k)` of a stack can tell a colour from its opposite exactly if the stack has at least three branes.**
For two branes the opposite of one colour is the other colour (textbook). So "at least three" need not be put in as a
number. -/
theorem colours_differ_iff (k : ℕ) : StaysMassless (colours k) ↔ 3 ≤ k := by
  constructor
  · intro h
    by_contra hk
    refine h ?_
    unfold colours
    interval_cases k <;> decide +kernel
  · intro hk h
    have h1 := congrArg (fun W : Multiset (Fin k → ℤ) => (W.map fun w => ∑ y, w y ^ 3).sum) h
    simp only [colours, Multiset.map_map, Function.comp_def, Pi.neg_apply, Odd.neg_pow (by decide : Odd 3),
      Finset.sum_neg_distrib, (charge_sums _).1, Multiset.map_const', Multiset.sum_replicate, Finset.card_val,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : (0 : ℤ) < k * (k * (k - 1) * (k - 2)) := by
      have h3 : (3 : ℤ) ≤ k := by exact_mod_cast hk
      have h4 : (0 : ℤ) < k - 1 := by linarith
      have h5 : (0 : ℤ) < k - 2 := by linarith
      positivity
    linarith

/-- With at least `K` families of quarks, where `K` is one, two or three, there are at least `15 K` matter fields
besides the strings off the weak stack that feel nothing. With `15 K` of them the matter is `K` whole families and these
strings, and there are `K` neutrinos. -/
private theorem at_least_families {K : ℕ} (h1 : 1 ≤ K) (h3 : K ≤ 3) {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} {a b : ι}
    {x : ℤ} (h : FeaturesOfOurWorld m n l a b x) (hK : K ≤ (m a b).natAbs) :
    15 * K + partners m n l b x ≤ (stringsOnStacks m n).card ∧
      ((stringsOnStacks m n).card = 15 * K + partners m n l b x →
        neutrinos m n l b x = K ∧ IsFamilies K (partners m n l b x) m n l) := by
  have hs := (colours_differ_iff _).1 h.colour
  have hab : m a b ≠ 0 := fun h6 => by
    rw [h6, Int.natAbs_zero] at hK
    omega
  have hb : n b = 2 := by
    obtain ⟨e, he, hm, -⟩ := h.whole
    exact higgs_stack_has_two_branes h.toMassesFromOneHiggs (j := a)
      (by rw [h.turned a b]; exact neg_ne_zero.2 hab) (by omega) ⟨_, hm, he⟩
  have h4 := many_fields (a := a) h.toMassesFromOneHiggs hb hs
  by_cases h5 : (m a b).natAbs ≤ 3
  · have key : (stringsOnStacks m n).card ≤ 15 * (m a b).natAbs + partners m n l b x →
        (stringsOnStacks m n).card = 15 * (m a b).natAbs + partners m n l b x ∧
          neutrinos m n l b x = (m a b).natAbs ∧ IsFamilies (m a b).natAbs (partners m n l b x) m n l := fun ht => by
      obtain ⟨na, good, hD, hc⟩ := few_fields h.toMassesFromOneHiggs h.toNoWeakAnomaly hb hs h.neutrino hab h5 ht
      obtain ⟨hDK, s, y, hs, hsK, hsy, hy, hx3, hg⟩ :=
        charges_of_few h.toMassesFromOneHiggs h.toNoWeakAnomaly hb h.whole na hab good hD
      have e1 := field_count h.toMassesFromOneHiggs hb
      have e2 := (weak_counts h.toMassesFromOneHiggs hb).2
      have kab : (m b a).natAbs = (m a b).natAbs := by rw [h.turned a b, Int.natAbs_neg]
      rw [← e2, ← Finset.add_sum_erase Finset.univ (fun j => (m b j).natAbs * n j) (Finset.mem_univ a), kab, na,
        hDK] at e1
      unfold neutrinos partners
      exact ⟨by omega, by omega, s, y, a, b, hs, hy, na, hb,
        no_other_force h.toMassesFromOneHiggs hb fun j ja hj nj => (hg j ja hj nj).1,
        weights_of_few h.toMassesFromOneHiggs hb na hab hs hsK hsy hy hx3 hDK hg⟩
    constructor
    · by_contra h6
      have := (key (by omega)).1
      omega
    · intro h6
      obtain ⟨h7, h8⟩ := key (by omega)
      rwa [show K = (m a b).natAbs by omega]
  · constructor
    · omega
    · intro h6
      omega

/-- If strings of two sets on the same stacks run the same way, the list of all charges is the sum of the two lists. -/
private theorem matter_add {A B : ι → ι → ℤ} (hs : ∀ i j, 0 ≤ A i j * B i j) (K : ℕ) (n : ι → ℕ) (l : ι → ℤ) (b : ι)
    (x : ℤ) : matterLeft (fun i j => K * A i j + B i j) n l b x = K • matterLeft A n l b x + matterLeft B n l b x := by
  unfold matterLeft
  rw [weights_eq, weights_eq, weights_eq, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, ← add_smul]
  congr 1
  have hK := Int.natCast_nonneg K
  rcases mul_nonneg_iff.1 (hs i j) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Int.toNat_add (mul_nonneg hK h1) h2, Int.toNat_mul hK h1, Int.toNat_natCast]
  · rw [Int.toNat_of_nonpos h1, Int.toNat_of_nonpos h2,
      Int.toNat_of_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hK h1) h2), mul_zero]

/-- The masses and the anomalies of two sets on the same stacks, if their strings run the same way. -/
private theorem sets_add {A B : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} {b : ι} {x : ℤ} (hs : ∀ i j, 0 ≤ A i j * B i j)
    (hA : MassesFromOneHiggs A n l b x ∧ NoWeakAnomaly A n l b)
    (hB : MassesFromOneHiggs B n l b x ∧ NoWeakAnomaly B n l b) (K : ℕ) :
    MassesFromOneHiggs (fun i j => K * A i j + B i j) n l b x ∧ NoWeakAnomaly (fun i j => K * A i j + B i j) n l b ∧
      matterLeft (onStack b fun i j => K * A i j + B i j) n l b x =
        K • matterLeft (onStack b A) n l b x + matterLeft (onStack b B) n l b x := by
  have on : onStack b (fun i j => K * A i j + B i j) = fun i j => K * onStack b A i j + onStack b B i j := by
    funext i j
    unfold onStack
    split_ifs <;> simp
  have off : offStack b (fun i j => K * A i j + B i j) = fun i j => K * offStack b A i j + offStack b B i j := by
    funext i j
    unfold offStack
    split_ifs <;> simp
  have s1 : ∀ i j, 0 ≤ onStack b A i j * onStack b B i j := fun i j => by
    unfold onStack
    split_ifs
    · exact hs i j
    · simp
  have s2 : ∀ i j, 0 ≤ offStack b A i j * offStack b B i j := fun i j => by
    unfold offStack
    split_ifs
    · simp
    · exact hs i j
  refine ⟨⟨fun i j => ?_, hA.1.ends, hA.1.higgs, ?_⟩, ⟨fun hb => ?_, ?_⟩, ?_⟩
  · rw [hA.1.turned i j, hB.1.turned i j]
    ring
  · rw [on, off, matter_add s1, matter_add s2, Multiset.filter_add, Multiset.filter_add, Multiset.filter_nsmul,
      Multiset.filter_nsmul, Multiset.map_add, Multiset.map_nsmul, hA.1.masses, hB.1.masses]
  · simp_rw [add_mul, mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact dvd_add ((hA.2.even_doublets hb).mul_left _) (hB.2.even_doublets hb)
  · simp_rw [add_mul, mul_assoc (K : ℤ)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hA.2.mixed, hB.2.mixed, mul_zero, add_zero]
  · rw [on, matter_add s1]

/-- **If a set of strings has the features of `FeaturesOfOurWorld`, then one or more copies of it on the same stacks
have them too.** So these features alone do not fix the number of families. Only "as few as possible" does, together
with a demand on the number of families of quarks. -/
theorem copies_have_the_features {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} {a b : ι} {x : ℤ}
    (h : FeaturesOfOurWorld m n l a b x) {K : ℕ} (hK : K ≠ 0) :
    FeaturesOfOurWorld (fun i j => K * m i j) n l a b x ∧
      (stringsOnStacks (fun i j => K * m i j) n).card = K * (stringsOnStacks m n).card := by
  have none : ∀ i j, 0 ≤ m i j * (0 : ι → ι → ℤ) i j := fun i j => by simp
  have zero : ∀ M : ι → ι → ℤ, M = 0 → matterLeft M n l b x = 0 := fun M hM => by
    rw [hM, matterLeft, weights_eq]
    simp
  have z1 : onStack b (0 : ι → ι → ℤ) = 0 := by
    funext i j
    simp [onStack]
  have z2 : offStack b (0 : ι → ι → ℤ) = 0 := by
    funext i j
    simp [offStack]
  have empty : MassesFromOneHiggs (0 : ι → ι → ℤ) n l b x ∧ NoWeakAnomaly (0 : ι → ι → ℤ) n l b :=
    ⟨⟨by simp, h.ends, h.higgs, by rw [zero _ z1, zero _ z2]; rfl⟩, by simp, by simp⟩
  have e1 : (fun i j => (K : ℤ) * m i j + (0 : ι → ι → ℤ) i j) = fun i j => K * m i j := by
    funext i j
    simp
  have copies := matter_add none K n l b x
  obtain ⟨h1, h2, h3⟩ := sets_add none ⟨h.toMassesFromOneHiggs, h.toNoWeakAnomaly⟩ empty K
  rw [e1] at h1 h2 h3 copies
  rw [zero _ z1, add_zero] at h3
  rw [zero _ rfl, add_zero] at copies
  obtain ⟨e, he, hm, hall⟩ := h.whole
  refine ⟨⟨h1, h2, h.colour, ?_, e, he, ?_, fun q hq => hall q ?_⟩, ?_⟩
  · unfold HasNeutrino
    rw [h3]
    exact Multiset.mem_nsmul.2 ⟨hK, h.neutrino⟩
  · rw [copies]
    exact Multiset.mem_nsmul.2 ⟨hK, hm⟩
  · rw [copies] at hq
    simpa only [Multiset.mem_nsmul, ne_eq, hK, not_false_eq_true, true_and] using hq
  · rw [← card_left _ n l b x, copies, Multiset.card_nsmul, card_left m n l b x]

omit [Fintype ι] [DecidableEq ι] in
/-- A test for whole charges: it is enough that `e` divides the charge under light plus `c` times one of the charges
under a further force, for every matter field. -/
private theorem whole_by_test {n : ι → ℕ} {S : Multiset ((∀ k, Fin (n k) → ℤ) × ℤ)} {e c : ℤ} (k : ι) (z : Fin (n k))
    (hS : ∀ w ∈ S, e ∣ w.2 + c * w.1 k z) {q : ℤ} (hq : (0, q) ∈ AddSubgroup.closure {w | w ∈ S}) : e ∣ q := by
  have key : ∀ w ∈ AddSubgroup.closure {w | w ∈ S}, e ∣ w.2 + c * w.1 k z := fun w hw => by
    induction hw using AddSubgroup.closure_induction with
    | mem w hw => exact hS w hw
    | zero => simp
    | add u v _ _ hu hv =>
      have h1 := dvd_add hu hv
      rwa [show u.2 + c * u.1 k z + (v.2 + c * v.1 k z) = (u + v).2 + c * (u + v).1 k z by
        rw [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.add_apply]; ring] at h1
    | neg u _ hu =>
      have h1 := (dvd_neg (a := e)).2 hu
      rwa [show -(u.2 + c * u.1 k z) = (-u).2 + c * (-u).1 k z by
        rw [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, Pi.neg_apply]; ring] at h1
  simpa using key _ hq

/-- The strings of one family on stacks of three, two, one, one and one branes. None of them ends on the last stack. -/
private def oneFamily : Fin 5 → Fin 5 → ℤ :=
  ![![0, 1, -1, -1, 0], ![-1, 0, 0, 1, 0], ![1, 0, 0, -1, 0], ![1, -1, 1, 0, 0], ![0, 0, 0, 0, 0]]

/-- The strings of three families of quarks with one doublet of the charges `-1` and `-2` and its partners, on the same
stacks. -/
private def oneWideDoublet : Fin 5 → Fin 5 → ℤ :=
  ![![0, 3, -3, -3, 0], ![-3, 0, 0, 0, -1], ![3, 0, 0, -1, 0], ![3, 0, 1, 0, 1], ![0, 1, 0, -1, 0]]

/-- The kernel checks the demands for the two sets on the same stacks. The second one has no neutrino. -/
private theorem two_sets :
    (∀ M ∈ [oneFamily, oneWideDoublet], MassesFromOneHiggs M (![3, 2, 1, 1, 1] : Fin 5 → ℕ) ![0, 1, 4, -2, 10] 1 3 ∧
      NoWeakAnomaly M (![3, 2, 1, 1, 1] : Fin 5 → ℕ) ![0, 1, 4, -2, 10] 1 ∧
        ∀ w ∈ matterLeft M (![3, 2, 1, 1, 1] : Fin 5 → ℕ) ![0, 1, 4, -2, 10] 1 3, 6 ∣ w.2 + 2 * w.1 0 ⟨0, by decide⟩) ∧
      HasNeutrino oneFamily (![3, 2, 1, 1, 1] : Fin 5 → ℕ) ![0, 1, 4, -2, 10] 1 3 ∧
        ¬ HasNeutrino oneWideDoublet (![3, 2, 1, 1, 1] : Fin 5 → ℕ) ![0, 1, 4, -2, 10] 1 3 ∧
          (∀ M ∈ [oneFamily, oneWideDoublet],
            (0, 6) ∈ matterLeft M (![3, 2, 1, 1, 1] : Fin 5 → ℕ) ![0, 1, 4, -2, 10] 1 3) ∧
            (matterLeft oneFamily (![3, 2, 1, 1, 1] : Fin 5 → ℕ) ![0, 1, 4, -2, 10] 1 3).card = 15 ∧
              (matterLeft oneWideDoublet (![3, 2, 1, 1, 1] : Fin 5 → ℕ) ![0, 1, 4, -2, 10] 1 3).card = 40 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M hM
    have hM' : M = oneFamily ∨ M = oneWideDoublet := by simpa using hM
    rcases hM' with rfl | rfl
    · refine ⟨⟨by decide +kernel, by decide, by decide, ?_⟩, ⟨fun _ => by decide +kernel, by decide +kernel⟩, ?_⟩
      · unfold matterLeft
        decide +kernel
      · unfold matterLeft
        decide +kernel
    · refine ⟨⟨by decide +kernel, by decide, by decide, ?_⟩, ⟨fun _ => by decide +kernel, by decide +kernel⟩, ?_⟩
      · unfold matterLeft
        decide +kernel
      · unfold matterLeft
        decide +kernel
  · unfold HasNeutrino matterLeft
    decide +kernel
  · unfold HasNeutrino matterLeft
    decide +kernel
  · unfold matterLeft
    decide +kernel
  · rw [card_left, card_strings]
    decide +kernel
  · rw [card_left, card_strings]
    decide +kernel

/-- One family has the features. -/
private theorem one_family_features :
    FeaturesOfOurWorld oneFamily (![3, 2, 1, 1, 1] : Fin 5 → ℕ) ![0, 1, 4, -2, 10] 0 1 3 := by
  obtain ⟨h1, h2, -, h3, -⟩ := two_sets
  obtain ⟨h4, h5, h6⟩ := h1 oneFamily (by simp)
  exact ⟨h4, h5, (colours_differ_iff 3).2 le_rfl, h2, 6, by decide, h3 _ (by simp), fun q hq =>
    whole_by_test (0 : Fin 5) _ h6 hq⟩

/-- Any number of families has the features. -/
private theorem families_exist {K : ℕ} (hK : K ≠ 0) :
    ∃ (m : Fin 5 → Fin 5 → ℤ) (n : Fin 5 → ℕ) (l : Fin 5 → ℤ) (a b : Fin 5) (x : ℤ),
      FeaturesOfOurWorld m n l a b x ∧ (m a b).natAbs = K ∧ (stringsOnStacks m n).card = 15 * K := by
  obtain ⟨h1, h2⟩ := copies_have_the_features one_family_features hK
  refine ⟨_, _, _, _, _, _, h1, ?_, ?_⟩
  · simp [oneFamily]
  · have h3 := two_sets.2.2.2.2.1
    rw [card_left] at h3
    rw [h2, h3, mul_comm]

/-- For four or more families of quarks a set with five matter fields fewer than whole families has the features. It
consists of `K - 3` whole families and the set `oneWideDoublet`. -/
private theorem fewer_than_families {K : ℕ} (hK : 4 ≤ K) :
    ∃ (m : Fin 5 → Fin 5 → ℤ) (n : Fin 5 → ℕ) (l : Fin 5 → ℤ) (a b : Fin 5) (x : ℤ),
      FeaturesOfOurWorld m n l a b x ∧ (m a b).natAbs = K ∧ (stringsOnStacks m n).card + 5 = 15 * K := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ K by omega)
  have hk : k ≠ 0 := by omega
  obtain ⟨h1, h2, -, h3, h4, h5⟩ := two_sets
  obtain ⟨a1, a2, a3⟩ := h1 oneFamily (by simp)
  obtain ⟨b1, b2, b3⟩ := h1 oneWideDoublet (by simp)
  have same : ∀ i j, 0 ≤ oneFamily i j * oneWideDoublet i j := by decide +kernel
  obtain ⟨c1, c2, c3⟩ := sets_add same ⟨a1, a2⟩ ⟨b1, b2⟩ k
  have c4 := matter_add same k (![3, 2, 1, 1, 1] : Fin 5 → ℕ) ![0, 1, 4, -2, 10] 1 3
  refine ⟨_, _, _, 0, 1, 3, ⟨c1, c2, (colours_differ_iff 3).2 le_rfl, ?_, 6, by decide, ?_, fun q hq =>
    whole_by_test (c := 2) (0 : Fin 5) (⟨0, by decide⟩) ?_ hq⟩, ?_, ?_⟩
  · unfold HasNeutrino
    rw [c3]
    exact Multiset.mem_add.2 (Or.inl (Multiset.mem_nsmul.2 ⟨hk, h2⟩))
  · rw [c4]
    exact Multiset.mem_add.2 (Or.inr (h3 _ (by simp)))
  · rw [c4]
    intro w hw
    rcases Multiset.mem_add.1 hw with hw | hw
    · exact a3 w (Multiset.mem_nsmul.1 hw).2
    · exact b3 w hw
  · have e1 : oneFamily 0 1 = 1 := rfl
    have e2 : oneWideDoublet 0 1 = 3 := rfl
    rw [e1, e2]
    omega
  · have h6 := congrArg Multiset.card c4
    rw [card_left, Multiset.card_add, Multiset.card_nsmul, h4, h5] at h6
    omega

/-- **Of all sets of stacks with the features of `FeaturesOfOurWorld` and with at least `K` families of quarks, where
`K` is one, two or three, those with the fewest matter fields are exactly those whose matter is `K` families of the
Standard Model or of its mirror image, with all charges.** Strings between the stacks are the only matter, and the
smallest number of matter fields is `15 K`. The demands do not say that leptons come in families, how many of these
there are, or which charges they have. For four or more families of quarks this fails
(`whole_families_are_the_smallest_iff`). -/
theorem families_are_the_smallest_matter_iff {K : ℕ} (h1 : 1 ≤ K) (h3 : K ≤ 3) {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ}
    (h : ∃ a b x, FeaturesOfOurWorld m n l a b x ∧ K ≤ (m a b).natAbs) :
    IsFamilies K 0 m n l ↔
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {m' : κ → κ → ℤ} {n' : κ → ℕ} {l' : κ → ℤ},
        (∃ a b x, FeaturesOfOurWorld m' n' l' a b x ∧ K ≤ (m' a b).natAbs) →
          (stringsOnStacks m n).card ≤ (stringsOnStacks m' n').card := by
  constructor
  · rintro hF κ _ _ m' n' l' ⟨a, b, x, h', hK⟩
    rw [families_card hF]
    have := (at_least_families h1 h3 h' hK).1
    omega
  · intro hs
    obtain ⟨m', n', l', a', b', x', h4, h5, h6⟩ := families_exist (show K ≠ 0 by omega)
    obtain ⟨a, b, x, h7, h8⟩ := h
    obtain ⟨h9, h10⟩ := at_least_families h1 h3 h7 h8
    have h11 := hs ⟨a', b', x', h4, h5.ge⟩
    have h12 := (h10 (by omega)).2
    rwa [show partners m n l b x = 0 by omega] at h12

/-- **Take all sets of stacks in which strings between the stacks are the only matter, one Higgs field that feels light
gives all charged matter its mass, there is a neutrino, everything free has a whole charge, the quarks feel a force that
tells a colour from its opposite, their mixing can tell matter from antimatter, and the weak force has no anomaly. The
sets with the fewest matter fields are exactly those whose matter is three families of the Standard Model or of its
mirror image, with all charges, and nothing else.** They have `45` matter fields, and nothing else is counted. The
demands contain no number of our world, except that there is one Higgs field and one light: not the two of the weak
force, not the three colours, not the charges and not the number of families. But this is no explanation of three
families. That mixing can tell matter from antimatter only from three families on is the theorem of M. Kobayashi and T.
Maskawa (1973), see `matter_differs_iff`, and "as few as possible" then leaves three. The facts are taken from our world
and were chosen after the answer was known. The Higgs field is put in and is not counted. No strength of a force and no
mass follows. -/
theorem three_families_are_the_smallest_matter_iff {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ}
    (h : ∃ a b x, FeaturesOfOurWorld m n l a b x ∧ MixingTellsAntimatter m a b) :
    IsFamilies 3 0 m n l ↔
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {m' : κ → κ → ℤ} {n' : κ → ℕ} {l' : κ → ℤ},
        (∃ a b x, FeaturesOfOurWorld m' n' l' a b x ∧ MixingTellsAntimatter m' a b) →
          (stringsOnStacks m n).card ≤ (stringsOnStacks m' n').card := by
  simp only [MixingTellsAntimatter, matter_differs_iff] at h ⊢
  exact families_are_the_smallest_matter_iff (by norm_num) le_rfl h

/-- **For a whole number `K ≥ 1`, `K` whole families are the smallest matter with the features of `FeaturesOfOurWorld`
and at least `K` families of quarks exactly if `K` is at most three.** From four families of quarks on there is a set
with five fields fewer. In it three doublets of leptons and their partners, nine matter fields, have made room for one
doublet with the charges `-1` and `-2`, in units in which the electron has `-1`, and its two partners, four matter
fields. This one doublet does as much for the anomaly of the weak force with light as three doublets of leptons do. With
exactly three families of quarks it would take the place of all doublets of leptons, and no neutrino would be left. So
three is the largest number of families that are the smallest matter in this sense, and it is the smallest number for
which mixing can tell matter from antimatter (`matter_differs_iff`). That both numbers are three was noticed when the
proof was written, and it is no further test, because the same facts about our world are put in. -/
theorem whole_families_are_the_smallest_iff {K : ℕ} (hK : K ≠ 0) {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ}
    (h : IsFamilies K 0 m n l) :
    (∀ {κ : Type} [Fintype κ] [DecidableEq κ] {m' : κ → κ → ℤ} {n' : κ → ℕ} {l' : κ → ℤ},
      (∃ a b x, FeaturesOfOurWorld m' n' l' a b x ∧ K ≤ (m' a b).natAbs) →
        (stringsOnStacks m n).card ≤ (stringsOnStacks m' n').card) ↔ K ≤ 3 := by
  constructor
  · intro hs
    by_contra h4
    obtain ⟨m', n', l', a, b, x, h5, h6, h7⟩ := fewer_than_families (show 4 ≤ K by omega)
    have h8 := hs ⟨a, b, x, h5, h6.ge⟩
    rw [families_card h] at h8
    omega
  · rintro h3 κ _ _ m' n' l' ⟨a, b, x, h', h4⟩
    rw [families_card h]
    have := (at_least_families (by omega) h3 h' h4).1
    omega

/-- There is a table of rank `r` with any numbers of rows and columns that are at least `r`. -/
private theorem rank_exists {r z w : ℕ} (h1 : r ≤ z) (h2 : r ≤ w) : ∃ M : Matrix (Fin z) (Fin w) ℂ, r ≤ M.rank := by
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin r) (Fin z) ℂ, P * P.transpose = 1 :=
    ⟨(1 : Matrix (Fin z) (Fin z) ℂ).submatrix (Fin.castLE h1) id, by
      rw [Matrix.transpose_submatrix, Matrix.transpose_one, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
        Matrix.one_mul, Matrix.submatrix_one _ (Fin.castLE_injective h1)]⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Fin r) (Fin w) ℂ, Q * Q.transpose = 1 :=
    ⟨(1 : Matrix (Fin w) (Fin w) ℂ).submatrix (Fin.castLE h2) id, by
      rw [Matrix.transpose_submatrix, Matrix.transpose_one, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
        Matrix.one_mul, Matrix.submatrix_one _ (Fin.castLE_injective h2)]⟩
  refine ⟨P.transpose * Q, ?_⟩
  have h3 : P * (P.transpose * Q) * Q.transpose = 1 := by
    rw [← Matrix.mul_assoc, hP, Matrix.one_mul, hQ]
  calc r = (1 : Matrix (Fin r) (Fin r) ℂ).rank := by rw [Matrix.rank_one, Fintype.card_fin]
    _ = (P * (P.transpose * Q) * Q.transpose).rank := by rw [h3]
    _ ≤ (P * (P.transpose * Q)).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (P.transpose * Q).rank := Matrix.rank_mul_le_right _ _

/-- The strings of three families on stacks of three, two, one, one and one branes, and `r` strings between two single
branes with the same charge. -/
private def withPartners (r : ℤ) : Fin 5 → Fin 5 → ℤ :=
  ![![0, 3, -3, -3, 0], ![-3, 0, 0, 3, 0], ![3, 0, 0, -3, 0], ![3, -3, 3, 0, r], ![0, 0, 0, -r, 0]]

/-- Three families with up to three strings that feel nothing have the features, and that many neutrinos can have a
mass. -/
private theorem partners_exist {r : ℕ} (hr : r ≤ 3) :
    FeaturesOfOurWorld (withPartners r) (![3, 2, 1, 1, 1] : Fin 5 → ℕ) ![0, 1, 4, -2, -2] 0 1 3 ∧
      NeutrinosCanHaveMass r (withPartners r) (![3, 2, 1, 1, 1] : Fin 5 → ℕ) ![0, 1, 4, -2, -2] 1 3 ∧
        (stringsOnStacks (withPartners r) (![3, 2, 1, 1, 1] : Fin 5 → ℕ)).card = 45 + r := by
  have key : MassesFromOneHiggs (withPartners r) (![3, 2, 1, 1, 1] : Fin 5 → ℕ) ![0, 1, 4, -2, -2] 1 3 ∧
      NoWeakAnomaly (withPartners r) (![3, 2, 1, 1, 1] : Fin 5 → ℕ) ![0, 1, 4, -2, -2] 1 ∧
        (∀ w ∈ matterLeft (withPartners r) (![3, 2, 1, 1, 1] : Fin 5 → ℕ) ![0, 1, 4, -2, -2] 1 3,
          6 ∣ w.2 + 2 * w.1 0 ⟨0, by decide⟩) ∧
          (0, 6) ∈ matterLeft (withPartners r) (![3, 2, 1, 1, 1] : Fin 5 → ℕ) ![0, 1, 4, -2, -2] 1 3 ∧
            neutrinos (withPartners r) (![3, 2, 1, 1, 1] : Fin 5 → ℕ) ![0, 1, 4, -2, -2] 1 3 = 3 ∧
              partners (withPartners r) (![3, 2, 1, 1, 1] : Fin 5 → ℕ) ![0, 1, 4, -2, -2] 1 3 = r ∧
                (stringsOnStacks (withPartners r) (![3, 2, 1, 1, 1] : Fin 5 → ℕ)).card = 45 + r := by
    rw [card_strings]
    unfold neutrinos partners
    interval_cases r <;>
      exact ⟨⟨by decide +kernel, by decide, by decide, by unfold matterLeft; decide +kernel⟩,
        ⟨fun _ => by decide +kernel, by decide +kernel⟩, by unfold matterLeft; decide +kernel,
        by unfold matterLeft; decide +kernel, by unfold matterLeft; decide +kernel,
        by unfold matterLeft; decide +kernel, by decide +kernel⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := key
  refine ⟨⟨h1, h2, (colours_differ_iff 3).2 le_rfl, ?_, 6, by decide, h4, fun q hq =>
    whole_by_test (0 : Fin 5) _ h3 hq⟩, rank_exists (by omega) h6.ge, h7⟩
  exact Multiset.one_le_count_iff_mem.1 (by unfold neutrinos at h5; omega)

/-- **Of all sets of stacks with the features of `FeaturesOfOurWorld` in which the mixing of the quarks can tell matter
from antimatter and couplings of the Higgs field with neutrinos and their partners can give a mass to at least `r`
neutrinos, where `r` is at most three, those with the fewest matter fields are exactly those whose matter is three
families of the Standard Model or of its mirror image and `r` strings that feel none of the forces.** Strings between
the stacks are the only matter, and the smallest number of matter fields is `45 + r`. Two different gaps between the
masses of neutrinos are measured, so at least two neutrinos have a mass. For `r = 2` there are `47` matter fields. This
number two is put in. If neutrinos get their masses in another way, for example from couplings that contain the Higgs
field twice, the further strings are not needed. -/
theorem matter_with_neutrino_masses_iff {r : ℕ} (hr : r ≤ 3) {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ}
    (h : ∃ a b x, FeaturesOfOurWorld m n l a b x ∧ MixingTellsAntimatter m a b ∧ NeutrinosCanHaveMass r m n l b x) :
    IsFamilies 3 r m n l ↔
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {m' : κ → κ → ℤ} {n' : κ → ℕ} {l' : κ → ℤ},
        (∃ a b x, FeaturesOfOurWorld m' n' l' a b x ∧ MixingTellsAntimatter m' a b ∧
          NeutrinosCanHaveMass r m' n' l' b x) → (stringsOnStacks m n).card ≤ (stringsOnStacks m' n').card := by
  simp only [MixingTellsAntimatter, matter_differs_iff] at h ⊢
  constructor
  · rintro hF κ _ _ m' n' l' ⟨a, b, x, h', hK, M, hM⟩
    rw [families_card hF]
    have h1 := (at_least_families (by norm_num) le_rfl h' hK).1
    have h2 := hM.trans M.rank_le_width
    omega
  · intro hs
    obtain ⟨h1, h2, h3⟩ := partners_exist hr
    have h4 := hs ⟨0, 1, 3, h1, by simp [withPartners], h2⟩
    obtain ⟨a, b, x, h5, h6, M, hM⟩ := h
    obtain ⟨h7, h8⟩ := at_least_families (by norm_num) le_rfl h5 h6
    have h9 := hM.trans M.rank_le_width
    have h10 := (h8 (by omega)).2
    rwa [show partners m n l b x = r by omega] at h10

/-- **In the smallest matter with the features of `FeaturesOfOurWorld`, with a mixing of the quarks that can tell matter
from antimatter and with a mass for at least two neutrinos from couplings of the Higgs field with neutrinos and their
partners, there are three neutrinos, and a combination of them gets no mass from these couplings, whatever their
strengths are.** The table of all masses of the three neutrinos and their two partners has four blocks. The neutrinos
have no masses of their own, because the weak force acts on them, and couplings of two neutrinos with the Higgs field
taken twice are left out. The couplings `M` with the Higgs field join neutrinos and partners. The partners may have any
masses of their own, the table `R`. Since there are fewer partners than neutrinos, some combination `v` of the neutrinos
couples with no partner, and the table takes it to zero. This is known for every model with three neutrinos and two
partners (P. H. Frampton, S. L. Glashow and T. Yanagida, 2002). It is a statement about the table of masses, and quantum
corrections can still give this neutrino a tiny mass. It says nothing about our world unless this world takes as few
matter fields as possible in this sense and its neutrinos get their masses in this way. If both were so, a mass measured
for the lightest neutrino could contradict it. -/
theorem one_neutrino_has_no_mass {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} {a b : ι} {x : ℤ}
    (h : FeaturesOfOurWorld m n l a b x) (hm : MixingTellsAntimatter m a b) (h2 : NeutrinosCanHaveMass 2 m n l b x)
    (hF : IsFamilies 3 2 m n l) :
    neutrinos m n l b x = 3 ∧
      ∀ (M : Matrix (Fin (neutrinos m n l b x)) (Fin (partners m n l b x)) ℂ)
        (R : Matrix (Fin (partners m n l b x)) (Fin (partners m n l b x)) ℂ),
        ∃ v ≠ 0, (Matrix.fromBlocks 0 M M.transpose R).mulVec (Sum.elim v 0) = 0 := by
  simp only [MixingTellsAntimatter, matter_differs_iff] at hm
  obtain ⟨h3, h4⟩ := at_least_families (by norm_num) le_rfl h hm
  obtain ⟨M₀, hM₀⟩ := h2
  have h5 := hM₀.trans M₀.rank_le_width
  have h6 := families_card hF
  obtain ⟨h7, -⟩ := h4 (by omega)
  refine ⟨h7, fun M R => ?_⟩
  have h8 : partners m n l b x < neutrinos m n l b x := by omega
  obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := M.transpose.mulVecLin)
    (by simpa using h8))
  refine ⟨v, v0, ?_⟩
  have h9 : M.transpose.mulVec v = 0 := LinearMap.mem_ker.1 hv
  rw [Matrix.fromBlocks_mulVec]
  funext i
  rcases i with i | i <;> simp [h9]

/-- **If one of these six demands of `FeaturesOfOurWorld` is left out, fewer than 45 matter fields are enough for three
families of quarks: 24 without the masses from the Higgs field, 39 without whole charges, 40 without a neutrino, 30 with
two colours, 39 if the weak force may have an anomaly together with light, and 43 if the number of doublets may be
odd.** In each case all the others hold. That no set of its kind has fewer matter fields is not claimed. If in place of
the demand on the mixing only at least one family of quarks is asked for, one family is enough
(`families_are_the_smallest_matter_iff`). In the first example there are the doublets of three families and nothing
else. In the second one there is only one family of leptons, with three times the usual charges if the doublets of
quarks have the usual one. In the third one all leptons of the weak force are in one doublet with the charges `-1` and
`-2`. In the fifth one there is one family of leptons with the usual charges. -/
theorem each_feature_is_needed :
    (∃ (m : Fin 3 → Fin 3 → ℤ) (n : Fin 3 → ℕ) (l : Fin 3 → ℤ) (a b : Fin 3) (x : ℤ),
      m a b = 3 ∧ (stringsOnStacks m n).card = 24 ∧ ((∀ i j, m j i = -m i j) ∧ n b ≠ 0 ∧ x ≠ 0) ∧
        ¬ MassesFromOneHiggs m n l b x ∧ NoWeakAnomaly m n l b ∧ StaysMassless (colours (n a)) ∧
          HasNeutrino m n l b x ∧ WholeCharges m n l b x) ∧
    (∃ (m : Fin 4 → Fin 4 → ℤ) (n : Fin 4 → ℕ) (l : Fin 4 → ℤ) (a b : Fin 4) (x : ℤ),
      m a b = 3 ∧ (stringsOnStacks m n).card = 39 ∧ MassesFromOneHiggs m n l b x ∧ NoWeakAnomaly m n l b ∧
        StaysMassless (colours (n a)) ∧ HasNeutrino m n l b x ∧ ¬ WholeCharges m n l b x) ∧
    (∃ (m : Fin 5 → Fin 5 → ℤ) (n : Fin 5 → ℕ) (l : Fin 5 → ℤ) (a b : Fin 5) (x : ℤ),
      m a b = 3 ∧ (stringsOnStacks m n).card = 40 ∧ MassesFromOneHiggs m n l b x ∧ NoWeakAnomaly m n l b ∧
        StaysMassless (colours (n a)) ∧ ¬ HasNeutrino m n l b x ∧ WholeCharges m n l b x) ∧
    (∃ (m : Fin 5 → Fin 5 → ℤ) (n : Fin 5 → ℕ) (l : Fin 5 → ℤ) (a b : Fin 5) (x : ℤ),
      m a b = 3 ∧ (stringsOnStacks m n).card = 30 ∧ MassesFromOneHiggs m n l b x ∧ NoWeakAnomaly m n l b ∧
        ¬ StaysMassless (colours (n a)) ∧ HasNeutrino m n l b x ∧ WholeCharges m n l b x) ∧
    (∃ (m : Fin 4 → Fin 4 → ℤ) (n : Fin 4 → ℕ) (l : Fin 4 → ℤ) (a b : Fin 4) (x : ℤ),
      m a b = 3 ∧ (stringsOnStacks m n).card = 39 ∧ MassesFromOneHiggs m n l b x ∧
        ((2 : ℤ) ∣ ∑ j, m b j * n j) ∧ ∑ j, m b j * n j * (l j - l b) ≠ 0 ∧
          StaysMassless (colours (n a)) ∧ HasNeutrino m n l b x ∧ WholeCharges m n l b x) ∧
    ∃ (m : Fin 5 → Fin 5 → ℤ) (n : Fin 5 → ℕ) (l : Fin 5 → ℤ) (a b : Fin 5) (x : ℤ),
      m a b = 3 ∧ (stringsOnStacks m n).card = 43 ∧ MassesFromOneHiggs m n l b x ∧
        (¬ (2 : ℤ) ∣ ∑ j, m b j * n j) ∧ ∑ j, m b j * n j * (l j - l b) = 0 ∧
          StaysMassless (colours (n a)) ∧ HasNeutrino m n l b x ∧ WholeCharges m n l b x := by
  have three := (colours_differ_iff 3).2 le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨![![0, 3, 0], ![-3, 0, -3], ![0, 3, 0]], ![3, 2, 1], ![0, 1, 4], 0, 1, 3, rfl,
      by rw [card_strings]; decide +kernel, ⟨by decide +kernel, by decide, by decide⟩, fun h => ?_,
      ⟨fun _ => by decide +kernel, by decide +kernel⟩, three, by unfold HasNeutrino matterLeft; decide +kernel, -6,
      by decide, by unfold matterLeft; decide +kernel,
      fun q hq => whole_by_test (c := 2) (0 : Fin 3) (⟨0, by decide⟩) (by unfold matterLeft; decide +kernel) hq⟩
    have h1 := h.masses
    unfold matterLeft at h1
    revert h1
    decide +kernel
  · have h1 : MassesFromOneHiggs ![![0, 3, -3, -3], ![-3, 0, 0, -1], ![3, 0, 0, 1], ![3, 1, -1, 0]]
        (![3, 2, 1, 1] : Fin 4 → ℕ) (![1, 0, 9, -9] : Fin 4 → ℤ) 1 9 :=
      ⟨by decide +kernel, by decide, by decide, by unfold matterLeft; decide +kernel⟩
    have h2 : NoWeakAnomaly ![![0, 3, -3, -3], ![-3, 0, 0, -1], ![3, 0, 0, 1], ![3, 1, -1, 0]]
        (![3, 2, 1, 1] : Fin 4 → ℕ) (![1, 0, 9, -9] : Fin 4 → ℤ) 1 :=
      ⟨fun _ => by decide +kernel, by decide +kernel⟩
    refine ⟨_, _, _, 0, _, _, rfl, by rw [card_strings]; decide +kernel, h1, h2, three, ?_, fun h3 => ?_⟩
    · unfold HasNeutrino matterLeft
      decide +kernel
    · have h4 := (charges_of_few h1 h2 rfl h3 (a := 0) rfl (by decide) (by decide +kernel) (by decide +kernel)).1
      revert h4
      decide +kernel
  · obtain ⟨h1, -, h2, h3, -, h4⟩ := two_sets
    obtain ⟨h5, h6, h7⟩ := h1 oneWideDoublet (by simp)
    rw [card_left] at h4
    exact ⟨_, _, _, 0, _, _, rfl, h4, h5, h6, three, h2, 6, by decide, h3 _ (by simp), fun q hq =>
      whole_by_test (0 : Fin 5) _ h7 hq⟩
  · refine ⟨![![0, 3, -3, -3, 0], ![-3, 0, 1, 1, 0], ![3, -1, 0, -1, 1], ![3, -1, 1, 0, 0], ![0, 0, -1, 0, 0]],
      ![2, 2, 1, 1, 1], ![0, 0, 1, -1, -1], 0, 1, 1, rfl, by rw [card_strings]; decide +kernel,
      ⟨by decide +kernel, by decide, by decide, by unfold matterLeft; decide +kernel⟩,
      ⟨fun _ => by decide +kernel, by decide +kernel⟩, fun h => absurd ((colours_differ_iff 2).1 h) (by decide),
      by unfold HasNeutrino matterLeft; decide +kernel, 2, by decide, by unfold matterLeft; decide +kernel,
      fun q hq => whole_by_test (c := 1) (0 : Fin 5) (⟨0, by decide⟩) (by unfold matterLeft; decide +kernel) hq⟩
  · exact ⟨![![0, 3, -3, -3], ![-3, 0, 0, 1], ![3, 0, 0, -1], ![3, -1, 1, 0]], ![3, 2, 1, 1], ![0, 1, 4, -2], 0, 1, 3,
      rfl, by rw [card_strings]; decide +kernel,
      ⟨by decide +kernel, by decide, by decide, by unfold matterLeft; decide +kernel⟩, by decide +kernel,
      by decide +kernel, three, by unfold HasNeutrino matterLeft; decide +kernel, 6, by decide,
      by unfold matterLeft; decide +kernel,
      fun q hq => whole_by_test (c := 2) (0 : Fin 4) (⟨0, by decide⟩) (by unfold matterLeft; decide +kernel) hq⟩
  · exact ⟨![![0, 3, -3, -3, 0], ![-3, 0, 0, 1, 1], ![3, 0, 0, -1, -1], ![3, -1, 1, 0, -1], ![0, -1, 1, 1, 0]],
      ![3, 2, 1, 1, 1], ![0, 1, 4, -2, -5], 0, 1, 3, rfl, by rw [card_strings]; decide +kernel,
      ⟨by decide +kernel, by decide, by decide, by unfold matterLeft; decide +kernel⟩, by decide +kernel,
      by decide +kernel, three, by unfold HasNeutrino matterLeft; decide +kernel, 3, by decide,
      by unfold matterLeft; decide +kernel,
      fun q hq => whole_by_test (c := 2) (0 : Fin 5) (⟨0, by decide⟩) (by unfold matterLeft; decide +kernel) hq⟩

/-- There is dark matter beside neutrinos with a mass. The table `M` holds the strengths of the couplings with the Higgs
field, with one row for each neutrino and one column for each partner. Its rank is at least two, so at least two
neutrinos get a mass from it. One of the partners, `d`, has no coupling at all. It is a string off the stack `b`, so it
feels neither the weak force nor any of the forces left over, and nothing of the Higgs field. It stands for the dark
matter. That dark matter is a field of this kind is a choice. -/
def DarkMatterBesideNeutrinos (m : ι → ι → ℤ) (n : ι → ℕ) (l : ι → ℤ) (b : ι) (x : ℤ) : Prop :=
  ∃ (M : Matrix (Fin (neutrinos m n l b x)) (Fin (partners m n l b x)) ℂ) (d : Fin (partners m n l b x)),
    (∀ i, M i d = 0) ∧ 2 ≤ M.rank

/-- The rank of a table is at most the number of its columns less the number of those that are zero. -/
private theorem rank_with_idle {z w : ℕ} (M : Matrix (Fin z) (Fin w) ℂ) (D : Finset (Fin w))
    (hD : ∀ j ∈ D, ∀ i, M i j = 0) : M.rank + D.card ≤ w := by
  classical
  have h1 : M = (M.submatrix id (Subtype.val : {j // j ∉ D} → Fin w)) *
      (Matrix.of fun (k : {j // j ∉ D}) (j : Fin w) => if (k : Fin w) = j then (1 : ℂ) else 0) := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hj : j ∈ D
    · rw [hD j hj i, Finset.sum_eq_zero]
      rintro ⟨k, hk⟩ -
      have : k ≠ j := fun h => hk (h ▸ hj)
      simp [this]
    · rw [Finset.sum_eq_single (⟨j, hj⟩ : {j // j ∉ D})]
      · simp
      · rintro ⟨k, hk⟩ - hne
        have : k ≠ j := fun h => hne (Subtype.ext h)
        simp [this]
      · simp
  have h2 : M.rank ≤ Fintype.card {j // j ∉ D} := by
    rw [h1]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  have h3 : Fintype.card {j // j ∉ D} = w - D.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have h4 := D.card_le_univ
  rw [Fintype.card_fin] at h4
  omega

/-- With at least two rows and at least three columns there is a table of the rank two or more with a column of
zeros. -/
private theorem idle_exists {z w : ℕ} (h1 : 2 ≤ z) (h2 : 3 ≤ w) :
    ∃ (M : Matrix (Fin z) (Fin w) ℂ) (d : Fin w), (∀ i, M i d = 0) ∧ 2 ≤ M.rank := by
  obtain ⟨A, hA⟩ := rank_exists h1 (le_refl 2)
  have h3 : (1 : Matrix (Fin w) (Fin w) ℂ).submatrix (Fin.castLE (by omega : 2 ≤ w)) id *
      ((1 : Matrix (Fin w) (Fin w) ℂ).submatrix (Fin.castLE (by omega : 2 ≤ w)) id).transpose = 1 := by
    rw [Matrix.transpose_submatrix, Matrix.transpose_one, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
      Matrix.one_mul, Matrix.submatrix_one _ (Fin.castLE_injective _)]
  refine ⟨A * (1 : Matrix (Fin w) (Fin w) ℂ).submatrix (Fin.castLE (by omega : 2 ≤ w)) id, ⟨2, by omega⟩,
    fun i => ?_, ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_zero]
    intro k _
    have : Fin.castLE (by omega : 2 ≤ w) k ≠ ⟨2, by omega⟩ := fun h => by
      have := congrArg Fin.val h
      simp only [Fin.val_castLE] at this
      omega
    rw [Matrix.submatrix_apply, id, Matrix.one_apply_ne this, mul_zero]
  · calc 2 ≤ A.rank := hA
      _ = (A * (1 : Matrix (Fin w) (Fin w) ℂ).submatrix (Fin.castLE (by omega : 2 ≤ w)) id *
          ((1 : Matrix (Fin w) (Fin w) ℂ).submatrix (Fin.castLE (by omega : 2 ≤ w)) id).transpose).rank := by
        rw [Matrix.mul_assoc, h3, Matrix.mul_one]
      _ ≤ _ := Matrix.rank_mul_le_left _ _

/-- Three families with three strings that feel nothing meet all demands, also the one of dark matter. -/
private theorem dark_matter_exists :
    FeaturesOfOurWorld (withPartners 3) (![3, 2, 1, 1, 1] : Fin 5 → ℕ) ![0, 1, 4, -2, -2] 0 1 3 ∧
      DarkMatterBesideNeutrinos (withPartners 3) (![3, 2, 1, 1, 1] : Fin 5 → ℕ) ![0, 1, 4, -2, -2] 1 3 ∧
        (stringsOnStacks (withPartners 3) (![3, 2, 1, 1, 1] : Fin 5 → ℕ)).card = 48 := by
  obtain ⟨h1, ⟨M, hM⟩, h3⟩ := partners_exist (r := 3) le_rfl
  obtain ⟨M', d, hd, hM'⟩ := idle_exists
    (z := neutrinos (withPartners 3) (![3, 2, 1, 1, 1] : Fin 5 → ℕ) ![0, 1, 4, -2, -2] 1 3)
    (w := partners (withPartners 3) (![3, 2, 1, 1, 1] : Fin 5 → ℕ) ![0, 1, 4, -2, -2] 1 3)
    ((by norm_num : 2 ≤ 3).trans (hM.trans M.rank_le_height)) (hM.trans M.rank_le_width)
  exact ⟨h1, ⟨M', d, hd, hM'⟩, h3⟩

/-- **Of all sets of stacks with the features of `FeaturesOfOurWorld` in which the mixing of the quarks can tell matter
from antimatter and in which there is dark matter beside at least two neutrinos with a mass, in the sense of
`DarkMatterBesideNeutrinos`, those with the fewest matter fields are exactly those whose matter is three families of the
Standard Model or of its mirror image and three strings that feel none of the forces.** Strings between the stacks are
the only matter, and the smallest number of matter fields is `48`. Two of the three further strings are the partners of
the neutrinos with a mass, and the third is the dark matter. Here dark matter is a string off the stack `b`, so it does
not feel the weak force. It feels none of the forces left over either and has no coupling with the Higgs field. All this
is a choice. Both numbers, two neutrinos with a mass and one field for the dark matter, are put in. Models with this
matter are in print since 2005, there with a very small coupling of the dark matter, and since 2018 with none. -/
theorem smallest_matter_with_dark_matter_iff {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ}
    (h : ∃ a b x, FeaturesOfOurWorld m n l a b x ∧ MixingTellsAntimatter m a b ∧ DarkMatterBesideNeutrinos m n l b x) :
    IsFamilies 3 3 m n l ↔
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {m' : κ → κ → ℤ} {n' : κ → ℕ} {l' : κ → ℤ},
        (∃ a b x, FeaturesOfOurWorld m' n' l' a b x ∧ MixingTellsAntimatter m' a b ∧
          DarkMatterBesideNeutrinos m' n' l' b x) → (stringsOnStacks m n).card ≤ (stringsOnStacks m' n').card := by
  simp only [MixingTellsAntimatter, matter_differs_iff] at h ⊢
  constructor
  · rintro hF κ _ _ m' n' l' ⟨a, b, x, h', hK, M, d, hd, hM⟩
    rw [families_card hF]
    have h1 := (at_least_families (by norm_num) le_rfl h' hK).1
    have h2 := rank_with_idle M {d} (by simpa using hd)
    rw [Finset.card_singleton] at h2
    omega
  · intro hs
    obtain ⟨h1, h2, h3⟩ := dark_matter_exists
    have h4 := hs ⟨0, 1, 3, h1, by simp [withPartners], h2⟩
    obtain ⟨a, b, x, h5, h6, M, d, hd, hM⟩ := h
    obtain ⟨h7, h8⟩ := at_least_families (by norm_num) le_rfl h5 h6
    have h9 := rank_with_idle M {d} (by simpa using hd)
    rw [Finset.card_singleton] at h9
    have h10 := (h8 (by omega)).2
    rwa [show partners m n l b x = 3 by omega] at h10

/-- **In the smallest matter of `smallest_matter_with_dark_matter_iff` there are three neutrinos and three strings that
feel nothing, and as long as one of these three has no coupling with the Higgs field, a combination of the neutrinos
gets no mass from these couplings, whatever the strengths of the others are.** So dark matter of this kind does not take
away the neutrino without a mass of `one_neutrino_has_no_mass`. The table of all masses has four blocks, as there: the
couplings `M`, any masses `R` of the three partners of their own, and zero for the neutrinos. Of the three columns of
`M` one is zero, so `M` has at most the rank two, and some combination `v` of the three neutrinos couples with no
partner. L. Boyle, K. Finn and N. Turok name the same outcome in 2018, and with a coupling that is very small instead of
zero T. Asaka, S. Blanchet and M. Shaposhnikov give a very small limit for this mass in 2005. All that was said at
`one_neutrino_has_no_mass` about its meaning holds here too. -/
theorem one_neutrino_has_no_mass_beside_dark_matter {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} {a b : ι} {x : ℤ}
    (h : FeaturesOfOurWorld m n l a b x) (hm : MixingTellsAntimatter m a b) (h2 : DarkMatterBesideNeutrinos m n l b x)
    (hF : IsFamilies 3 3 m n l) :
    (neutrinos m n l b x = 3 ∧ partners m n l b x = 3) ∧
      ∀ (M : Matrix (Fin (neutrinos m n l b x)) (Fin (partners m n l b x)) ℂ)
        (R : Matrix (Fin (partners m n l b x)) (Fin (partners m n l b x)) ℂ), (∃ d, ∀ i, M i d = 0) →
        ∃ v ≠ 0, (Matrix.fromBlocks 0 M M.transpose R).mulVec (Sum.elim v 0) = 0 := by
  simp only [MixingTellsAntimatter, matter_differs_iff] at hm
  obtain ⟨h3, h4⟩ := at_least_families (by norm_num) le_rfl h hm
  obtain ⟨M₀, d₀, hd₀, hM₀⟩ := h2
  have h5 := rank_with_idle M₀ {d₀} (by simpa using hd₀)
  rw [Finset.card_singleton] at h5
  have h6 := families_card hF
  obtain ⟨h7, -⟩ := h4 (by omega)
  refine ⟨⟨h7, by omega⟩, fun M R ⟨d, hd⟩ => ?_⟩
  have h8 := rank_with_idle M {d} (by simpa using hd)
  rw [Finset.card_singleton] at h8
  have h9 : M.transpose.mulVecLin.ker ≠ ⊥ := fun h10 => by
    have h11 := LinearMap.finrank_range_add_finrank_ker M.transpose.mulVecLin
    rw [h10, finrank_bot, add_zero, Module.finrank_fin_fun] at h11
    have h12 : M.transpose.rank = neutrinos m n l b x := h11
    rw [Matrix.rank_transpose] at h12
    omega
  obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff _).1 h9
  refine ⟨v, v0, ?_⟩
  have h9 : M.transpose.mulVec v = 0 := LinearMap.mem_ker.1 hv
  rw [Matrix.fromBlocks_mulVec]
  funext i
  rcases i with i | i <;> simp [h9]

end SmallestMatterWithHiggs

/-! ### The smallest world

The section before counts only the matter fields, and it puts in that there is one Higgs field and one light. Here any
number of Higgs fields and of lights is allowed, and every kind of particle is counted: the matter fields, the force
carriers and the components of the Higgs fields. How much a particle of each kind counts can be chosen freely, as long
as it is more than zero and a matter field counts no more than a force carrier.

All Higgs fields end on one and the same stack `b`. They feel its force and the lights. After they have taken their
values a light is left over, a mixture of the lights with a share of the force of `b` (`LightIsLeft`). So some carriers
of this force feel light, as the `W` particles do. The other facts are those of `FeaturesOfOurWorld`. Where `b` has
three branes or more, less is asked (`PlainFacts`, `MixingCanTell`).

The smallest world is the Standard Model with three families, one Higgs field and one light, or its mirror image
(`smallest_world_iff`). No world has fewer force carriers or fewer Higgs components. Fewer matter fields are possible
only if the Higgs fields end on a stack of four or more branes, where a single family of quarks can be enough. Such a
world has at least twice as many force carriers (`least_numbers_of_a_world`). One way to weigh the kinds against each
other is that of a hot gas (`hot_universe_count_iff`).

The facts are taken from our world and were chosen knowing the answer. They leave out some worlds with fewer particles
(by hand, not formalised). Matter and antimatter have to differ through the mixing of the quarks by the force of `b`. If
any difference were enough, two families and two Higgs fields would do. So would two families, two Higgs fields and a
second light that acts differently on the two families. Higgs fields that end on another stack or on two stacks are not
covered. With them the matter off `b` can have a weak force of its own, as in left-right models. Its mixing brings
further phases, and two families can be enough there too. -/

section SmallestWorld

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The charge of a string's end on the place `i` under a mixture of lights. The light number `k` gives this end the
charge `q k i`, and `c k` says how much of this light is in the mixture. -/
def mixtureOfLights {L : ℕ} (c : Fin L → ℤ) (q : Fin L → ι → ℤ) (i : ι) : ℤ := ∑ k, c k * q k i

/-- What the ends of strings on the place `i` feel of the forces of the other stacks and of one light that is left over
after all Higgs fields have taken their values on the stack `b`. An end on the brane number `r` of `b` has the charge `l
b + d r` under this light, and `d r` is the share that the force of `b` has in it. On any other stack an end feels the
force of its stack as before, and light with the charge `l i`. If more than one light is left over, only this one is
listed, so less is asked. If `b` has two branes, this is `chargesLeft`. If it has more, a part of its force may be left
over too. It is not listed here, and `PlainFacts` asks for nothing then that would need it. -/
def chargesLeftOver (n : ι → ℕ) (l : ι → ℤ) (b : ι) (d : Fin (n b) → ℤ) (i : ι) :
    Multiset ((∀ k, Fin (n k) → ℤ) × ℤ) :=
  if i = b then (Finset.univ : Finset (Fin (n b))).val.map fun r => (0, l b + d r)
  else (Finset.univ : Finset (Fin (n i))).val.map fun r => (Pi.single i (stackCharge (n i) (Pi.single r 1)), l i)

/-- The charges of all strings under what `chargesLeftOver` lists of the forces. -/
def matterLeftOver (m : ι → ι → ℤ) (n : ι → ℕ) (l : ι → ℤ) (b : ι) (d : Fin (n b) → ℤ) :
    Multiset ((∀ k, Fin (n k) → ℤ) × ℤ) :=
  stringWeights m (chargesLeftOver n l b d)

/-- A light is left over after the Higgs fields have taken their values. There are `L` lights and `h` Higgs fields, and
all Higgs fields end on the stack `b`. The field number `j` has the charge `H j k` under the light number `k`. Its value
`v j` has one entry for each brane of `b`. The light that is left over is the mixture `c` of the lights together with
the share `d` of the force of `b`. -/
structure LightIsLeft {L h : ℕ} (n : ι → ℕ) (b : ι) (H : Fin h → Fin L → ℤ) (v : Fin h → Fin (n b) → ℂ)
    (c : Fin L → ℤ) (d : Fin (n b) → ℤ) : Prop where
  /-- An entry of a value that is not zero does not feel the light that is left over. So the values leave this light
  alone. -/
  neutral : ∀ j r, v j r ≠ 0 → ∑ k, c k * H j k + d r = 0
  /-- The shares add up to zero, as the entries of a diagonal table in the force `SU(n)` of the stack `b` do. -/
  inside : ∑ r, d r = 0
  /-- The mixture of the lights acts on at least one Higgs field that has a value. So the force of `b` has a share in
  the light that is left over, and some of its carriers feel this light, as the `W` particles do. A stack `b` with a
  single brane has no such force and is left out. -/
  acts : ∃ j, v j ≠ 0 ∧ ∑ k, c k * H j k ≠ 0

/-- The facts about our world that are asked for, with any number of lights and of Higgs fields. If the stack `b` has
two branes, they are those of `FeaturesOfOurWorld`. If it has more, it is only asked that a light is left over, that the
forces of `a` and `b` have no anomaly and that colour differs from its opposite. The less is asked, the stronger are the
statements below. -/
structure PlainFacts {L h : ℕ} (m : ι → ι → ℤ) (n : ι → ℕ) (q : Fin L → ι → ℤ) (a b : ι) (H : Fin h → Fin L → ℤ)
    (v : Fin h → Fin (n b) → ℂ) (c : Fin L → ℤ) (d : Fin (n b) → ℤ) : Prop extends LightIsLeft n b H v c d where
  /-- The strings between two stacks have a direction. -/
  turned : ∀ i j, m j i = -m i j
  /-- If `b` has two branes: to every string on `b` that feels something of what is left over there is one off `b` with
  exactly the opposite charges, and the other way round. A mass from a Higgs field needs this. -/
  masses : n b = 2 → ((matterLeftOver (onStack b m) n (mixtureOfLights c q) b d).filter (· ≠ 0)).map (fun w => -w) =
    (matterLeftOver (offStack b m) n (mixtureOfLights c q) b d).filter (· ≠ 0)
  /-- The force of the stack `a` has no anomaly. -/
  strong : ∑ j, m a j * n j = 0
  /-- If `b` has two branes, there is an even number of doublets. -/
  even_doublets : n b = 2 → (2 : ℤ) ∣ ∑ j, m b j * n j
  /-- If `b` has three or more branes, its force has no anomaly. -/
  weak : 3 ≤ n b → ∑ j, m b j * n j = 0
  /-- The force of `b` has no anomaly together with any of the lights. -/
  mixed : ∀ k, ∑ j, m b j * n j * (q k j - q k b) = 0
  /-- The force of the stack `a` can tell a colour from its opposite. -/
  colour : StaysMassless (colours (n a))
  /-- If `b` has two branes, there is a neutrino: a string on `b` that feels nothing of what is left over. -/
  neutrino : n b = 2 → 0 ∈ matterLeftOver (onStack b m) n (mixtureOfLights c q) b d
  /-- If `b` has two branes, some matter feels only the light that is left over, and everything free has a whole charge.
  -/
  whole : n b = 2 → ∃ e ≠ 0, (0, e) ∈ matterLeftOver m n (mixtureOfLights c q) b d ∧
    ∀ z, (0, z) ∈ AddSubgroup.closure {w | w ∈ matterLeftOver m n (mixtureOfLights c q) b d} → e ∣ z

/-- What is asked about neutrinos and dark matter. At least `r` neutrinos get a mass from couplings with the Higgs
fields, and at least `s` strings off `b` that feel nothing have no such coupling. The strengths of the couplings are the
numbers in the table `M`, with one row for each neutrino and one column for each string off `b` that feels nothing. The
strings in `S` have no coupling. With `r = 0` and `s = 0` nothing is asked. -/
def NeutrinosAndDarkMatter (r s : ℕ) (m : ι → ι → ℤ) (n : ι → ℕ) (l : ι → ℤ) (b : ι) (d : Fin (n b) → ℤ) : Prop :=
  ∃ (M : Matrix (Fin ((matterLeftOver (onStack b m) n l b d).count 0))
      (Fin ((matterLeftOver (offStack b m) n l b d).count 0)) ℂ) (S : Finset (Fin _)),
    r ≤ M.rank ∧ s ≤ S.card ∧ ∀ y ∈ S, ∀ i, M i y = 0

/-- The mixing of the quarks by the force of `b` can tell matter from antimatter. If the stack `b` has two branes, each
of the `|m a b|` families has two quarks with different charges, and this is `MixingTellsAntimatter`. If it has more,
each family has one quark for every brane of `b`, and those whose branes have the same share `d` have the same charge
and can mix. Then it is asked that there are at least two families, or that the quarks with some charge are so many that
a table for their mixing cannot be made real. -/
def MixingCanTell (m : ι → ι → ℤ) (n : ι → ℕ) (a b : ι) (d : Fin (n b) → ℤ) : Prop :=
  (n b = 2 → MixingTellsAntimatter m a b) ∧ (3 ≤ n b → 2 ≤ (m a b).natAbs ∨
    ∃ r, ∃ V ∈ Matrix.unitaryGroup (Fin ((m a b).natAbs * (Finset.univ.filter fun t => d t = d r).card)) ℂ,
      ¬ CanBeMadeReal V)

/-- A world with a few plain facts of ours: stacks of `n i` branes with `m i j` strings between the places `i` and `j`
as the only matter, `L` lights with the charges `q`, and `h` Higgs fields with the charges `H` that all end on the stack
`b`. The facts are those of `PlainFacts`, `MixingCanTell` and, if `b` has two branes, `NeutrinosAndDarkMatter`. -/
def IsWorld (r s : ℕ) {L h : ℕ} (m : ι → ι → ℤ) (n : ι → ℕ) (q : Fin L → ι → ℤ) (b : ι) (H : Fin h → Fin L → ℤ) :
    Prop :=
  ∃ a v c d, PlainFacts m n q a b H v c d ∧ MixingCanTell m n a b d ∧
    (n b = 2 → NeutrinosAndDarkMatter r s m n (mixtureOfLights c q) b d)

/-- The number of force carriers: one for each of the `L` lights, and `n ^ 2 - 1` for the force `SU(n)` of a stack with
`n` branes. -/
def forceCarriers (L : ℕ) (n : ι → ℕ) : ℕ := L + ∑ i, (n i ^ 2 - 1)

omit [Fintype ι] [DecidableEq ι] in
/-- If a light is left over, there are a light, a Higgs field and at least two branes on `b`. -/
private theorem two_or_more {L h : ℕ} {n : ι → ℕ} {b : ι} {H : Fin h → Fin L → ℤ} {v : Fin h → Fin (n b) → ℂ}
    {c : Fin L → ℤ} {d : Fin (n b) → ℤ} (w : LightIsLeft n b H v c d) : 1 ≤ L ∧ 1 ≤ h ∧ 2 ≤ n b := by
  obtain ⟨j, hv, hj⟩ := w.acts
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hv
  have h1 := w.neutral j r hr
  refine ⟨?_, by have := j.isLt; omega, ?_⟩
  · rcases Nat.eq_zero_or_pos L with rfl | h0
    · exact absurd (by simp) hj
    · exact h0
  · by_contra h2
    have h3 := r.isLt
    have h4 : ∑ r, d r = d r := by
      refine Finset.sum_eq_single r (fun y _ hy => absurd (Fin.ext (by have := y.isLt; omega)) hy) (by simp)
    have h5 := w.inside
    rw [h4] at h5
    omega

omit [Fintype ι] [DecidableEq ι] in
/-- The branes of `b` do not all have the same share in the light that is left over. -/
private theorem shares_differ {L h : ℕ} {n : ι → ℕ} {b : ι} {H : Fin h → Fin L → ℤ} {v : Fin h → Fin (n b) → ℂ}
    {c : Fin L → ℤ} {d : Fin (n b) → ℤ} (w : LightIsLeft n b H v c d) (r : Fin (n b)) :
    (Finset.univ.filter fun t => d t = d r).card < n b := by
  obtain ⟨j, hv, hj⟩ := w.acts
  obtain ⟨u, hu⟩ := Function.ne_iff.1 hv
  have h1 := w.neutral j u hu
  by_contra h2
  have h3 : ∀ t, d t = d r := by
    have h4 : (Finset.univ.filter fun t => d t = d r) = Finset.univ :=
      (Finset.card_eq_iff_eq_univ _).1 (le_antisymm (Finset.card_le_univ _) (by simpa using h2))
    intro t
    have h5 := Finset.mem_univ t
    rw [← h4] at h5
    exact (Finset.mem_filter.1 h5).2
  have h4 := w.inside
  rw [Finset.sum_congr rfl fun t _ => h3 t, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_eq_zero] at h4
  have h5 := h3 u
  have h6 := r.isLt
  rcases h4 with h4 | h4 <;> omega

/-- The two entries of a list of length two. -/
private theorem two_entries {k : ℕ} (hk : k = 2) {M : Type*} (g : Fin k → M) :
    (Finset.univ : Finset (Fin k)).val.map g = {g (Fin.cast hk.symm 1), g (Fin.cast hk.symm 0)} := by
  subst hk
  exact Multiset.pair_comm (g 0) (g 1)

omit [Fintype ι] in
/-- If `b` has two branes, what is left over is the same as with one Higgs field and one light. -/
private theorem same_lists {n : ι → ℕ} {b : ι} (hb : n b = 2) (l : ι → ℤ) {d : Fin (n b) → ℤ} (hd : ∑ r, d r = 0) :
    chargesLeftOver n l b d = chargesLeft n l b (d (Fin.cast hb.symm 1)) := by
  have h0 : d (Fin.cast hb.symm 0) = -d (Fin.cast hb.symm 1) := by
    have h1 : ∀ {k : ℕ} (hk : k = 2) (g : Fin k → ℤ), ∑ r, g r = g (Fin.cast hk.symm 0) + g (Fin.cast hk.symm 1) := by
      rintro k rfl g
      exact Fin.sum_univ_two g
    rw [h1 hb] at hd
    omega
  funext i
  obtain ⟨h1, h2⟩ := left_two hb l (d (Fin.cast hb.symm 1))
  by_cases ib : i = b
  · subst ib
    rw [h1, chargesLeftOver, ite_eq_left rfl, two_entries hb, h0]
    rfl
  · rw [h2 i ib, chargesLeftOver, ite_eq_right ib]

/-- If `b` has two branes, a world with any number of lights and Higgs fields has the facts of a world with one of each.
Its light is the mixture that is left over. -/
private theorem as_one_higgs {L h : ℕ} {m : ι → ι → ℤ} {n : ι → ℕ} {q : Fin L → ι → ℤ} {a b : ι}
    {H : Fin h → Fin L → ℤ} {v : Fin h → Fin (n b) → ℂ} {c : Fin L → ℤ} {d : Fin (n b) → ℤ}
    (w : PlainFacts m n q a b H v c d) (hb : n b = 2) :
    FeaturesOfOurWorld m n (mixtureOfLights c q) a b (d (Fin.cast hb.symm 1)) := by
  have hl := same_lists hb (mixtureOfLights c q) w.inside
  have hx : d (Fin.cast hb.symm 1) ≠ 0 := by
    obtain ⟨j, hv, hj⟩ := w.acts
    obtain ⟨r, hr⟩ := Function.ne_iff.1 hv
    have h1 := w.neutral j r hr
    intro h2
    have h3 : ∀ {k : ℕ} (hk : k = 2) (g : Fin k → ℤ), ∑ r, g r = 0 → g (Fin.cast hk.symm 1) = 0 → ∀ r, g r = 0 := by
      rintro k rfl g h4 h5 r
      rw [Fin.sum_univ_two] at h4
      have h6 : g 1 = 0 := h5
      fin_cases r
      · change g 0 = 0
        omega
      · exact h6
    have h4 := h3 hb d w.inside h2 r
    omega
  have hm := w.masses hb
  have hn := w.neutrino hb
  have he := w.whole hb
  unfold matterLeftOver at hm hn he
  rw [hl] at hm hn he
  refine ⟨⟨w.turned, by omega, hx, hm⟩, ⟨w.even_doublets, ?_⟩, w.colour, hn, he⟩
  have h1 : ∑ j, m b j * n j * (mixtureOfLights c q j - mixtureOfLights c q b) =
      ∑ k, c k * ∑ j, m b j * n j * (q k j - q k b) := by
    simp only [mixtureOfLights, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, Finset.sum_eq_zero fun k _ => by rw [w.mixed k, mul_zero]]

/-- If numbers add up to zero, the sizes of the others together are at least the size of any one of them. -/
private theorem others_at_least (g : ι → ℤ) (hg : ∑ j, g j = 0) (a : ι) :
    ∑ j, |g j| = |g a| + ∑ j, (if j = a then 0 else |g j|) ∧ |g a| ≤ ∑ j, (if j = a then 0 else |g j|) := by
  have e : ∀ f : ι → ℤ, ∑ j, f j = f a + ∑ j, (if j = a then 0 else f j) := by
    intro f
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ a),
      ← Finset.add_sum_erase _ (fun j => if j = a then 0 else f j) (Finset.mem_univ a), ite_eq_left rfl, zero_add]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  refine ⟨e fun j => |g j|, ?_⟩
  have h1 := e g
  rw [hg] at h1
  have h2 : |g a| = |∑ j, (if j = a then 0 else g j)| := by
    rw [show g a = -∑ j, (if j = a then 0 else g j) by omega, abs_neg]
  rw [h2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  split_ifs <;> simp

/-- If the forces of `a` and `b` have no anomaly, there are at least three times as many matter fields as there are
fields between `a` and `b`. -/
private theorem three_times {m : ι → ι → ℤ} {n : ι → ℕ} {a b : ι} (hm : ∀ i j, m j i = -m i j) (hab : a ≠ b)
    (ha : ∑ j, m a j * n j = 0) (hb : ∑ j, m b j * n j = 0) :
    3 * ((m a b).natAbs * (n a * n b)) ≤ (stringsOnStacks m n).card := by
  have self : ∀ i, m i i = 0 := fun i => by
    have := hm i i
    omega
  have h1 := two_card_strings n hm
  rw [split_two hab (F := fun i j => |m i j| * ((n i : ℤ) * n j)) fun i => by rw [self i]; simp] at h1
  obtain ⟨p1, p2⟩ := others_at_least (fun j => m a j * n j) ha b
  obtain ⟨-, p3⟩ := others_at_least (fun j => m b j * n j) hb a
  simp only [abs_mul, Nat.abs_cast] at p1 p2 p3
  have turn : ∀ i j, |m i j| = |m j i| := fun i j => by rw [hm j i, abs_neg]
  have r1 : ∑ j, |m a j| * ((n a : ℤ) * n j) = n a * ∑ j, |m a j| * n j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have r2 : ∑ i, |m i a| * ((n i : ℤ) * n a) = n a * ∑ j, |m a j| * n j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [turn j a]; ring
  have r3 : ∑ j, (if j = a then 0 else |m b j| * ((n b : ℤ) * n j)) =
      n b * ∑ j, (if j = a then 0 else |m b j| * (n j : ℤ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have r4 : ∑ i, (if i = a then 0 else |m i b| * ((n i : ℤ) * n b)) =
      n b * ∑ j, (if j = a then 0 else |m b j| * (n j : ℤ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [turn j b]; split_ifs <;> ring
  have r5 : 0 ≤ ∑ i, ∑ j, (if i = a ∨ i = b ∨ j = a ∨ j = b then 0 else |m i j| * ((n i : ℤ) * n j)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  rw [r1, r2, r3, r4] at h1
  have q1 : (n a : ℤ) * (2 * (|m a b| * n b)) ≤ n a * ∑ j, |m a j| * n j :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have q2 : (n b : ℤ) * (|m b a| * n a) ≤ n b * ∑ j, (if j = a then 0 else |m b j| * (n j : ℤ)) :=
    mul_le_mul_of_nonneg_left p3 (by positivity)
  rw [turn b a] at q2
  have h2 : (3 * ((m a b).natAbs * (n a * n b)) : ℕ) = (3 * (|m a b| * (n a * n b)) : ℤ) := by
    push_cast
    ring
  have h3 : (3 * ((m a b).natAbs * (n a * n b)) : ℕ) ≤ ((stringsOnStacks m n).card : ℤ) := by
    rw [h2]
    linarith
  exact_mod_cast h3

/-- Every world has a light, a Higgs field and at least two branes on `b`, and beside light it has at least the carriers
of the forces `SU(3)` and `SU(n b)`. It has at least `45 + r + s` matter fields, or `b` has at least four branes and
there are at least `36`. If `b` has two branes and there are only `45 + r + s` matter fields, they are three families
and `r + s` strings that feel nothing. -/
private theorem world_bounds {r s L h : ℕ} {m : ι → ι → ℤ} {n : ι → ℕ} {q : Fin L → ι → ℤ} {b : ι}
    {H : Fin h → Fin L → ℤ} (hrs : r + s ≤ 3) (w : IsWorld r s m n q b H) :
    (45 + (r + s) ≤ (stringsOnStacks m n).card ∨ 4 ≤ n b ∧ 36 ≤ (stringsOnStacks m n).card) ∧ 1 ≤ L ∧ 1 ≤ h ∧
      2 ≤ n b ∧ 8 + (n b ^ 2 - 1) ≤ ∑ i, (n i ^ 2 - 1) ∧
      (n b = 2 → (stringsOnStacks m n).card = 45 + (r + s) →
        ∃ c : Fin L → ℤ, (∃ j, ∑ k, c k * H j k ≠ 0) ∧ IsFamilies 3 (r + s) m n (mixtureOfLights c q)) := by
  obtain ⟨a, v, c, d, hw, ⟨hK2, hK3⟩, hN⟩ := w
  simp only [MixingTellsAntimatter, matter_differs_iff] at hK2 hK3
  obtain ⟨hL, hh, hb⟩ := two_or_more hw.toLightIsLeft
  have ha := (colours_differ_iff _).1 hw.colour
  have h0 : m b b = 0 := by
    have := hw.turned b b
    omega
  have hab : a ≠ b := by
    rintro rfl
    rw [h0] at hK2 hK3
    simp at hK2 hK3
    omega
  have hc : 8 + (n b ^ 2 - 1) ≤ ∑ i, (n i ^ 2 - 1) := by
    have h1 : ∑ i ∈ ({a, b} : Finset ι), (n i ^ 2 - 1) ≤ ∑ i, (n i ^ 2 - 1) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_pair hab] at h1
    have h2 : 3 ^ 2 ≤ n a ^ 2 := Nat.pow_le_pow_left ha 2
    omega
  by_cases h2 : n b = 2
  · obtain ⟨M, S, hr, hs, hS⟩ := hN h2
    have hp : r + s ≤ (matterLeftOver (offStack b m) n (mixtureOfLights c q) b d).count 0 := by
      have := rank_with_idle M S hS
      omega
    have hf := as_one_higgs hw h2
    have hl := same_lists h2 (mixtureOfLights c q) hw.inside
    obtain ⟨h3, h4⟩ := at_least_families (by norm_num) le_rfl hf (hK2 h2)
    have e1 : partners m n (mixtureOfLights c q) b (d (Fin.cast h2.symm 1)) =
        (matterLeftOver (offStack b m) n (mixtureOfLights c q) b d).count 0 := by
      unfold partners matterLeft matterLeftOver
      rw [hl]
    rw [e1] at h3 h4
    refine ⟨Or.inl (by omega), hL, hh, hb, hc, fun _ h5 => ⟨c, hw.acts.imp fun _ h => h.2, ?_⟩⟩
    have h6 := (h4 (by omega)).2
    rwa [show (matterLeftOver (offStack b m) n (mixtureOfLights c q) b d).count 0 = r + s by omega] at h6
  · have h3 := three_times hw.turned hab hw.strong (hw.weak (by omega))
    refine ⟨?_, hL, hh, hb, hc, fun h5 => absurd h5 h2⟩
    rcases hK3 (by omega) with h4 | ⟨t, h4⟩
    · have h5 : 2 * (3 * 3) ≤ (m a b).natAbs * (n a * n b) := Nat.mul_le_mul h4 (Nat.mul_le_mul ha (by omega))
      exact Or.inl (by omega)
    · have h5 := shares_differ hw.toLightIsLeft t
      rcases Nat.lt_or_ge 1 (m a b).natAbs with h6 | h6
      · have h7 : 2 * (3 * 3) ≤ (m a b).natAbs * (n a * n b) := Nat.mul_le_mul h6 (Nat.mul_le_mul ha (by omega))
        exact Or.inl (by omega)
      · have h7 : (m a b).natAbs = 1 := by
          rcases Nat.eq_zero_or_pos (m a b).natAbs with h8 | h8
          · rw [h8, zero_mul] at h4
            omega
          · omega
        rw [h7, one_mul] at h4
        have h8 : 1 * (3 * 4) ≤ (m a b).natAbs * (n a * n b) :=
          Nat.mul_le_mul h7.ge (Nat.mul_le_mul ha (by omega))
        exact Or.inr ⟨by omega, by omega⟩

/-- If the matter is families under a multiple of a light, it is families under this light itself. -/
private theorem families_of_one_light {K r : ℕ} (hK : K ≠ 0) {m : ι → ι → ℤ} {n : ι → ℕ} {l : ι → ℤ} {c : ℤ}
    (hc : c ≠ 0) (h : IsFamilies K r m n fun i => c * l i) : IsFamilies K r m n l := by
  obtain ⟨s, y, a, b, hs, hy, na, nb, hj, hW⟩ := h
  let f : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ := fun w => (w.1, w.2.1, w.2.2.1, c * w.2.2.2)
  have fi : Function.Injective f := by
    rintro ⟨u1, u2, u3, u4⟩ ⟨w1, w2, w3, w4⟩ h
    simp only [f, Prod.mk.injEq, mul_eq_mul_left_iff, hc, or_false] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  have h1 : stringWeights m (lightWeights s a b n fun i => c * l i) =
      (stringWeights m (lightWeights s a b n l)).map f := by
    have h2 : (lightWeights s a b n fun i => c * l i) = fun i => (lightWeights s a b n l i).map f := by
      funext i
      simp only [lightWeights, Multiset.map_map]
      rfl
    rw [h2, weights_eq, weights_eq]
    change _ = Multiset.mapAddMonoidHom f _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_nsmul]
    congr 1
    symm
    refine between_map f fun u _ v _ => ?_
    simp [f, mul_sub]
  have h3 : c ∣ y := by
    obtain ⟨w, hw, w4⟩ : ∃ w ∈ smFamily.weights, w.2.2.2 = 1 := by decide +kernel
    have h5 : ((w.1, w.2.1, w.2.2.1, y * w.2.2.2) : ℤ × ℤ × ℤ × ℤ) ∈
        (stringWeights m (lightWeights s a b n l)).map f := by
      rw [← h1, hW]
      exact Multiset.mem_add.2 (Or.inl (Multiset.mem_nsmul.2 ⟨hK, Multiset.mem_map.2 ⟨w, hw, rfl⟩⟩))
    obtain ⟨z, -, hz⟩ := Multiset.mem_map.1 h5
    have h6 := congrArg (fun p : ℤ × ℤ × ℤ × ℤ => p.2.2.2) hz
    simp only [f, w4, mul_one] at h6
    exact ⟨_, h6.symm⟩
  obtain ⟨y', rfl⟩ := h3
  refine ⟨s, y', a, b, hs, fun h => hy (by rw [h, mul_zero]), na, nb, hj, Multiset.map_injective fi ?_⟩
  rw [← h1, hW, Multiset.map_add, Multiset.map_nsmul, Multiset.map_map, Multiset.map_replicate]
  congr 1
  · congr 1
    refine Multiset.map_congr rfl fun w _ => ?_
    simp [f, mul_assoc]
  · congr 1
    simp [f, Prod.ext_iff]

/-- There is a table of rank `r` or more with `s` columns of zeros, if there is room for it. -/
private theorem idle_table {r s z w : ℕ} (h1 : r ≤ z) (h2 : r + s ≤ w) :
    ∃ (M : Matrix (Fin z) (Fin w) ℂ) (S : Finset (Fin w)), r ≤ M.rank ∧ s ≤ S.card ∧ ∀ y ∈ S, ∀ i, M i y = 0 := by
  obtain ⟨N, hN⟩ := rank_exists h1 (le_refl r)
  refine ⟨Matrix.of fun i j => if hj : (j : ℕ) < r then N i ⟨j, hj⟩ else 0,
    Finset.univ.map ((Fin.natAddEmb r).trans (Fin.castLEEmb h2)), hN.trans ?_, by simp, ?_⟩
  · have h3 : N = (Matrix.of fun i (j : Fin w) => if hj : (j : ℕ) < r then N i ⟨j, hj⟩ else 0) *
        (1 : Matrix (Fin w) (Fin w) ℂ).submatrix id (Fin.castLE (by omega)) := by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE (by omega) j)]
      · have h4 : (1 : Matrix (Fin w) (Fin w) ℂ).submatrix id (Fin.castLE (by omega)) (Fin.castLE (by omega) j) j =
            1 := Matrix.one_apply_eq _
        rw [h4]
        simp
      · intro k _ hk
        simp [hk]
      · simp
    nth_rewrite 1 [h3]
    exact Matrix.rank_mul_le_left _ _
  · intro y hy i
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hy
    simp

/-- The Standard Model with three families, `r + s` strings that feel nothing, one light and one Higgs field is such a
world. -/
private theorem world_exists {r s : ℕ} (hr : r + s ≤ 3) :
    IsWorld r s (withPartners ((r + s : ℕ) : ℤ)) (![3, 2, 1, 1, 1] : Fin 5 → ℕ)
        (fun _ : Fin 1 => (![0, 1, 4, -2, -2] : Fin 5 → ℤ)) 1 (fun (_ : Fin 1) (_ : Fin 1) => (3 : ℤ)) ∧
      (stringsOnStacks (withPartners ((r + s : ℕ) : ℤ)) (![3, 2, 1, 1, 1] : Fin 5 → ℕ)).card = 45 + (r + s) ∧
        ∑ i, ((![3, 2, 1, 1, 1] : Fin 5 → ℕ) i ^ 2 - 1) = 11 := by
  obtain ⟨h1, ⟨M₀, h2⟩, h3⟩ := partners_exist hr
  have hl : mixtureOfLights (fun _ : Fin 1 => 1) (fun _ : Fin 1 => (![0, 1, 4, -2, -2] : Fin 5 → ℤ)) =
      ![0, 1, 4, -2, -2] := by
    funext i
    simp [mixtureOfLights]
  have h4 : chargesLeftOver (![3, 2, 1, 1, 1] : Fin 5 → ℕ) ![0, 1, 4, -2, -2] 1 (![-3, 3] : Fin 2 → ℤ) =
      chargesLeft (![3, 2, 1, 1, 1] : Fin 5 → ℕ) ![0, 1, 4, -2, -2] 1 3 :=
    same_lists (n := (![3, 2, 1, 1, 1] : Fin 5 → ℕ)) (b := 1) rfl _ (d := (![-3, 3] : Fin 2 → ℤ)) (by decide)
  have h5 : MixingCanTell (withPartners ((r + s : ℕ) : ℤ)) (![3, 2, 1, 1, 1] : Fin 5 → ℕ) 0 1
      (![-3, 3] : Fin 2 → ℤ) := by
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    simp only [MixingTellsAntimatter, matter_differs_iff]
    simp [withPartners]
  have h10 : ∑ j, withPartners ((r + s : ℕ) : ℤ) 0 j * ((![3, 2, 1, 1, 1] : Fin 5 → ℕ) j : ℤ) = 0 := by
    simp [withPartners, Fin.sum_univ_succ]
  obtain ⟨h6, h7⟩ := at_least_families (K := 3) (by norm_num) le_rfl h1 (by simp [withPartners])
  have h8 := h2.trans M₀.rank_le_width
  obtain ⟨h9, -⟩ := h7 (by omega)
  refine ⟨⟨0, fun _ => (![1, 0] : Fin 2 → ℂ), fun _ => 1, (![-3, 3] : Fin 2 → ℤ),
    ⟨⟨?_, by decide, ⟨0, fun h => ?_, by simp⟩⟩, h1.turned, fun _ => ?_, h10, h1.even_doublets,
      fun h => absurd h (by decide), fun _ => h1.mixed, h1.colour, fun _ => ?_, fun _ => ?_⟩, h5, fun _ => ?_⟩, h3,
      by decide⟩
  · intro j y hy
    have : y = (0 : Fin 2) := by
      by_contra h
      have h' : y = (1 : Fin 2) := by
        rcases Fin.exists_fin_two.1 ⟨y, rfl⟩ with h' | h'
        · exact absurd h' h
        · exact h'
      rw [h'] at hy
      simp at hy
    subst this
    simp
  · have h' : (1 : ℂ) = 0 := congrFun h (0 : Fin 2)
    exact one_ne_zero h'
  · unfold matterLeftOver
    rw [hl, h4]
    exact h1.masses
  · unfold matterLeftOver
    rw [hl, h4]
    exact h1.neutrino
  · unfold matterLeftOver
    rw [hl, h4]
    exact h1.whole
  · unfold NeutrinosAndDarkMatter matterLeftOver
    rw [hl, h4]
    exact idle_table (by unfold neutrinos matterLeft at h9; omega) (by unfold partners matterLeft at h8; omega)

/-- The size of a world, if a matter field counts `u`, a force carrier `v` and a component of a Higgs field `w`. -/
noncomputable def worldSize (u v w : ℝ) (L h : ℕ) (m : ι → ι → ℤ) (n : ι → ℕ) (b : ι) : ℝ :=
  u * (stringsOnStacks m n).card + v * forceCarriers L n + w * (h * n b : ℕ)

/-- **Let strings between stacks of branes be the only matter, and let all Higgs fields end on one and the same stack.
Then a world with a few plain facts of ours has at least twelve force carriers and two Higgs components, and at least
`45` matter fields unless that stack holds four or more branes.** The facts are those of `IsWorld`. If the stack does
hold four or more branes, there are at least `36` matter fields, but also at least `24` force carriers. One world has
exactly `45`, twelve and two. By `smallest_world_iff` this is the Standard Model with three families, one Higgs field
and one light, up to its mirror image. If `r` neutrinos have to get a mass from couplings with Higgs fields and there
are `s` dark matter fields, strings that feel nothing and have no such coupling, then `45 + r + s` takes the place of
`45`. Here `r + s` is at most three. For `r = 0` and `s = 0` nothing is asked about them. -/
theorem least_numbers_of_a_world {r s : ℕ} (hr : r + s ≤ 3) :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] {L h : ℕ} {m : ι → ι → ℤ} {n : ι → ℕ} {q : Fin L → ι → ℤ} {b : ι}
        {H : Fin h → Fin L → ℤ}, IsWorld r s m n q b H →
        (45 + (r + s) ≤ (stringsOnStacks m n).card ∨
          4 ≤ n b ∧ 36 ≤ (stringsOnStacks m n).card ∧ 24 ≤ forceCarriers L n) ∧
        12 ≤ forceCarriers L n ∧ 2 ≤ h * n b) ∧
      ∃ (m : Fin 5 → Fin 5 → ℤ) (n : Fin 5 → ℕ) (q : Fin 1 → Fin 5 → ℤ) (b : Fin 5) (H : Fin 1 → Fin 1 → ℤ),
        IsWorld r s m n q b H ∧ (stringsOnStacks m n).card = 45 + (r + s) ∧ forceCarriers 1 n = 12 ∧ 1 * n b = 2 := by
  constructor
  · intro ι _ _ L h m n q b H w
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := world_bounds hr w
    have h6 : 2 ^ 2 ≤ n b ^ 2 := Nat.pow_le_pow_left h4 2
    refine ⟨h1.imp_right fun ⟨h7, h8⟩ => ⟨h7, h8, ?_⟩, by unfold forceCarriers; omega, Nat.mul_le_mul h3 h4⟩
    have h9 : 4 ^ 2 ≤ n b ^ 2 := Nat.pow_le_pow_left h7 2
    unfold forceCarriers
    omega
  · obtain ⟨h1, h2, h3⟩ := world_exists hr
    exact ⟨_, _, _, _, _, h1, h2, by rw [forceCarriers, h3], rfl⟩

/-- If a matter field counts no more than a force carrier, the least size of a world is that of the Standard Model with
three families and `r + s` strings that feel nothing, and it is reached only with one light, one Higgs field, eleven
further force carriers and this matter. -/
private theorem size_least {r s : ℕ} (hr : r + s ≤ 3) {u v w : ℝ} (hu : 0 < u) (huv : u ≤ v) (hw : 0 < w) {L h : ℕ}
    {m : ι → ι → ℤ} {n : ι → ℕ} {q : Fin L → ι → ℤ} {b : ι} {H : Fin h → Fin L → ℤ} (W : IsWorld r s m n q b H) :
    u * (45 + (r + s) : ℕ) + v * (12 : ℕ) + w * (2 : ℕ) ≤ worldSize u v w L h m n b ∧
      (worldSize u v w L h m n b = u * (45 + (r + s) : ℕ) + v * (12 : ℕ) + w * (2 : ℕ) ↔
        L = 1 ∧ h = 1 ∧ ∑ i, (n i ^ 2 - 1) = 11 ∧ ∀ k, IsFamilies 3 (r + s) m n (q k)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := world_bounds hr W
  have hv : 0 < v := hu.trans_le huv
  have h7 : 2 ^ 2 ≤ n b ^ 2 := Nat.pow_le_pow_left h4 2
  have h8 : 2 ≤ h * n b := Nat.mul_le_mul h3 h4
  have k3 : ((2 : ℕ) : ℝ) ≤ (h * n b : ℕ) := Nat.cast_le.2 h8
  have p3 := mul_le_mul_of_nonneg_left k3 hw.le
  rcases h1 with h1 | ⟨h1, h9⟩
  · have h9 : 12 ≤ forceCarriers L n := by
      unfold forceCarriers
      omega
    have k1 : ((45 + (r + s) : ℕ) : ℝ) ≤ (stringsOnStacks m n).card := Nat.cast_le.2 h1
    have k2 : ((12 : ℕ) : ℝ) ≤ forceCarriers L n := Nat.cast_le.2 h9
    have p1 := mul_le_mul_of_nonneg_left k1 hu.le
    have p2 := mul_le_mul_of_nonneg_left k2 hv.le
    unfold worldSize
    refine ⟨by linarith, fun h10 => ?_, ?_⟩
    · have c1 : (stringsOnStacks m n).card = 45 + (r + s) :=
        Nat.cast_injective (R := ℝ) (mul_left_cancel₀ hu.ne' (by linarith))
      have c2 : forceCarriers L n = 12 := Nat.cast_injective (R := ℝ) (mul_left_cancel₀ hv.ne' (by linarith))
      have c3 : h * n b = 2 := Nat.cast_injective (R := ℝ) (mul_left_cancel₀ hw.ne' (by linarith))
      have hh : h = 1 := by
        by_contra h11
        have h12 : 2 * 2 ≤ h * n b := Nat.mul_le_mul (by omega : 2 ≤ h) h4
        omega
      have hb : n b = 2 := by
        rw [hh] at c3
        omega
      obtain ⟨c, ⟨j, hj⟩, h11⟩ := h6 hb c1
      clear h6
      unfold forceCarriers at c2
      have hL : L = 1 := by omega
      subst hL
      refine ⟨rfl, hh, by omega, fun k => ?_⟩
      have k0 : k = 0 := Subsingleton.elim _ _
      subst k0
      refine families_of_one_light (c := c 0) (by norm_num) (fun h => hj ?_) ?_
      · simp [h]
      · have h12 : mixtureOfLights c q = fun i => c 0 * q 0 i := by
          funext i
          simp [mixtureOfLights]
        rwa [h12] at h11
    · rintro ⟨rfl, rfl, h10, h11⟩
      have c1 : (stringsOnStacks m n).card = 45 + (r + s) := families_card (h11 0)
      have c2 : forceCarriers 1 n = 12 := by rw [forceCarriers, h10]
      have hb : n b = 2 := by
        by_contra h12
        have h13 : 3 ^ 2 ≤ n b ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      rw [c1, c2, hb]
  · have h10 : 4 ^ 2 ≤ n b ^ 2 := Nat.pow_le_pow_left h1 2
    have h11 : 24 ≤ forceCarriers L n := by
      unfold forceCarriers
      omega
    have k1 : ((36 : ℕ) : ℝ) ≤ (stringsOnStacks m n).card := Nat.cast_le.2 h9
    have k2 : ((24 : ℕ) : ℝ) ≤ forceCarriers L n := Nat.cast_le.2 h11
    have k4 : ((4 : ℕ) : ℝ) ≤ (h * n b : ℕ) := Nat.cast_le.2 (le_trans h1 (Nat.le_mul_of_pos_left _ h3))
    have k5 : ((r + s : ℕ) : ℝ) ≤ (3 : ℕ) := Nat.cast_le.2 hr
    have p1 := mul_le_mul_of_nonneg_left k1 hu.le
    have p2 := mul_le_mul_of_nonneg_left k2 hv.le
    have p4 := mul_le_mul_of_nonneg_left k4 hw.le
    have p5 := mul_le_mul_of_nonneg_left k5 hu.le
    have h12 : u * (45 + (r + s) : ℕ) + v * (12 : ℕ) + w * (2 : ℕ) < worldSize u v w L h m n b := by
      unfold worldSize
      push_cast at p1 p2 p4 p5 ⊢
      linarith
    refine ⟨h12.le, fun h13 => absurd h13 h12.ne', ?_⟩
    rintro ⟨-, -, h13, -⟩
    omega

/-- **Let strings between stacks of branes be the only matter, let all Higgs fields end on one and the same stack, and
let a matter field count no more than a force carrier. Then the smallest world with a few plain facts of ours is the
Standard Model with three families, one Higgs field and one light, or its mirror image.** A matter field counts `u`, a
force carrier `v` and a component of a Higgs field `w`. These are any numbers above zero with `u ≤ v`. A world is one of
the smallest exactly if it has one light, one Higgs field, forces with eleven carriers beside light, and as its matter
three families and `r + s` strings that feel nothing. The eleven are eight for the strong and three for the weak force,
so no other stack holds more than one brane. In `three_families_are_the_smallest_matter_iff` it was put in that there is
one Higgs field and one light, and only matter was counted. Here both come out. For `r` and `s` see
`least_numbers_of_a_world`. The facts themselves were chosen knowing the answer, and no reason is known why nature
should take the smallest world. -/
theorem smallest_world_iff {r s : ℕ} (hr : r + s ≤ 3) {u v w : ℝ} (hu : 0 < u) (huv : u ≤ v) (hw : 0 < w) {L h : ℕ}
    {m : ι → ι → ℤ} {n : ι → ℕ} {q : Fin L → ι → ℤ} {b : ι} {H : Fin h → Fin L → ℤ} (W : IsWorld r s m n q b H) :
    (L = 1 ∧ h = 1 ∧ ∑ i, (n i ^ 2 - 1) = 11 ∧ ∀ k, IsFamilies 3 (r + s) m n (q k)) ↔
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {L' h' : ℕ} {m' : κ → κ → ℤ} {n' : κ → ℕ} {q' : Fin L' → κ → ℤ}
        {b' : κ} {H' : Fin h' → Fin L' → ℤ}, IsWorld r s m' n' q' b' H' →
          worldSize u v w L h m n b ≤ worldSize u v w L' h' m' n' b' := by
  obtain ⟨h1, h2⟩ := size_least hr hu huv hw W
  constructor
  · intro h3 κ _ _ L' h' m' n' q' b' H' W'
    rw [h2.2 h3]
    exact (size_least hr hu huv hw W').1
  · intro h3
    obtain ⟨g1, g2, g3⟩ := world_exists hr
    have h4 := h3 g1
    have e1 : worldSize u v w 1 1 (withPartners ((r + s : ℕ) : ℤ)) (![3, 2, 1, 1, 1] : Fin 5 → ℕ) 1 =
        u * (45 + (r + s) : ℕ) + v * (12 : ℕ) + w * (2 : ℕ) := by
      unfold worldSize forceCarriers
      rw [g2, g3]
      rfl
    exact h2.1 (le_antisymm (e1 ▸ h4) h1)

/-- **Let strings between stacks of branes be the only matter, and let all Higgs fields end on one and the same stack.
Then a world with a few plain facts of ours has at least `106.75` particle states in the count that cosmology uses for
the hot early universe, and only the Standard Model with three families, one Higgs field and one light, or its mirror
image, has so few.** A matter field, a force carrier and a component of a Higgs field have two states each. In a gas
that is hotter than all masses a state of a matter particle counts `7/8` and any other state `1`, so the three kinds
count `7/4`, `2` and `2`. The energy of the gas goes with the sum, and for the Standard Model it is `106.75 = 427/4`
(textbook). The facts are those of `IsWorld` with `r = 0` and `s = 0`, so nothing is asked about the masses of neutrinos
and about dark matter. This is `smallest_world_iff` with these weights. -/
theorem hot_universe_count_iff {L h : ℕ} {m : ι → ι → ℤ} {n : ι → ℕ} {q : Fin L → ι → ℤ} {b : ι}
    {H : Fin h → Fin L → ℤ} (W : IsWorld 0 0 m n q b H) :
    427 / 4 ≤ worldSize (7 / 4) 2 2 L h m n b ∧
      (worldSize (7 / 4) 2 2 L h m n b = 427 / 4 ↔
        L = 1 ∧ h = 1 ∧ ∑ i, (n i ^ 2 - 1) = 11 ∧ ∀ k, IsFamilies 3 0 m n (q k)) := by
  have h1 := size_least (by norm_num) (by norm_num : (0 : ℝ) < 7 / 4) (by norm_num : (7 / 4 : ℝ) ≤ 2) two_pos W
  norm_num at h1 ⊢
  exact h1

end SmallestWorld

/-! ### In how many dimensions the charges of quarks and leptons cancel

Left-handed and right-handed quarks and leptons do not feel the forces in the same way. Quantum theory allows this only
if the charges of all particles cancel in a certain sum (in textbooks: if there is no gauge anomaly). Which sum has to
vanish depends on the number of dimensions of space-time. This section asks for which numbers of dimensions the charges
of quarks and leptons cancel.

The setting is this. Space-time has `2 * m` dimensions, and one of them is time. With an odd number of dimensions there
is no difference between left-handed and right-handed matter, and the question does not come up. All matter has spin
1/2. The forces are the three of our world. The matter consists of the five kinds of particles of one family: the pairs
of quarks, two kinds of antiquarks, the pairs of leptons and the positrons, all written as left-handed particles. Of
each kind there may be any number of left-handed and any number of right-handed copies, and `n k` is the first number
minus the second. A neutrino without any charge may be added and changes nothing. In each mix of the three forces every
particle has a charge. The sum over all particles of the power `m + 1` of this charge has to vanish in every mix, where
right-handed copies count with a minus sign (`ChargesCancel`). That this is the condition is textbook knowledge and not
formalised here. One more thing is assumed: no further fields help to cancel. Such fields are known (M. B. Green and J.
H. Schwarz), and with their help the literature also has quarks and leptons in six, eight and ten dimensions.

From six dimensions on the charges cancel only if all matter that feels one of the forces is its own mirror image,
whatever the hypercharges are (`from_six_dimensions_only_mirror_matter`). The reason is simple. In six or more
dimensions the sum has room for two carriers of the strong force together with two carriers of the weak force. Only the
pairs of quarks feel both forces, so nothing can cancel their share. In four dimensions the sum has room for three
carriers only. With the charges of our world it vanishes there exactly if the number of left-handed copies minus the
number of right-handed copies is the same for all five kinds, which means whole families, their mirror images, and
matter that is its own mirror image (see also `sm_complete_families`). In two dimensions other mixtures are possible,
but no whole families (`dimensions_where_charges_cancel`). So whole families, whichever handedness each of their five
kinds has, fit in no even number of dimensions other than four, and in four only if all five kinds have the same
handedness (`families_fit_only_four_dimensions`).

The starting point was a remark of W. Yin of December 2026. The hypercharges of one family cancel in four dimensions
only, if all its particles have the same handedness (`hypercharge_alone_wants_four_dimensions`). That the charges of
quarks and leptons do not cancel in six dimensions without further fields was known before (B. A. Dobrescu and E.
Poppitz, arXiv hep-ph/0102010).

For a single force such as hypercharge together with gravity there is a general count. In `4 * k` dimensions charged
matter that is not its own mirror image needs charges of at least `k + 2` different sizes. For any `k + 2` sizes that
are whole numbers there is exactly one mixture that cancels, up to multiples (`sizes_of_charge_in_many_dimensions`). In
four dimensions three sizes are enough. One family has five, which are 1, 2, 3, 4 and 6 if they are measured in sixths.

None of this explains why our world has four dimensions. That was known beforehand, and the forces and the charges are
put in. If there are hidden dimensions, the results are about matter that lives in all of them.

How the proofs go. For six and more dimensions take a mix without hypercharge. If `m + 1` is even, three such mixes
leave the number of pairs of quarks times `2 * 2 ^ (m + 1) - 8`. If it is odd, two mixes leave this number times
`4 * 2 ^ (m + 1) - 5 - 3 ^ (m + 1)`. These factors are zero for two and for three carriers of forces, and they are not
zero from four carriers on. The rest follows by comparing the coefficients of powers of one variable. The count of the
sizes uses Vandermonde's determinant.
-/

section HowManyDimensions

open Polynomial

/-- The sum over the particles of one family of the `r`-th power of the charge that each of them has in a mix of the
three forces, where the kind `k` counts `n k` times. A mix is given by three numbers `t i` for the strong force, one for
each colour, by a number `s` for the weak force and by a number `y` for hypercharge. In `ChargesCancel` the three
numbers `t i` have the sum zero. The five kinds are, in this order, the pair of quarks (three colours, with `s` or
`-s`), two kinds of antiquarks (three colours each), the pair of leptons, and the positron. The kind `k` has the
hypercharge `Y k`. -/
def mixedPowers (r : ℕ) (Y : Fin 5 → ℝ) (n : Fin 5 → ℤ) (t : Fin 3 → ℝ) (s y : ℝ) : ℝ :=
  n 0 * ∑ i, ((t i + s + Y 0 * y) ^ r + (t i - s + Y 0 * y) ^ r) + n 1 * ∑ i, (-t i + Y 1 * y) ^ r +
    n 2 * ∑ i, (-t i + Y 2 * y) ^ r + n 3 * ((s + Y 3 * y) ^ r + (-s + Y 3 * y) ^ r) + n 4 * (Y 4 * y) ^ r

/-- In a world with `2 * m` dimensions the charges under the three forces cancel: in every mix of the forces the sum
over all particles of the power `m + 1` of their charge is zero. Here `n k` is the number of left-handed copies of the
kind `k` minus the number of its right-handed copies. In textbooks this says that there is no gauge anomaly. They also
say why it is enough to look at mixes of this form. -/
def ChargesCancel (m : ℕ) (Y : Fin 5 → ℝ) (n : Fin 5 → ℤ) : Prop :=
  ∀ (t : Fin 3 → ℝ) (s y : ℝ), ∑ i, t i = 0 → mixedPowers (m + 1) Y n t s y = 0

/-- The hypercharges of the five kinds of particles of one family, in sixths and all written as left-handed particles:
the pair of quarks, the antiquark of the up type, the antiquark of the down type, the pair of leptons, and the positron
-/
def familyHypercharges : Fin 5 → ℝ := ![1, -4, 2, -3, 6]

/-- From four factors on a power of three is more than four times the same power of two -/
private theorem three_beats_two {r : ℕ} (hr : 4 ≤ r) : (2 : ℝ) ^ (r + 2) < 3 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    have h2 : (0 : ℝ) < 2 ^ (k + 2) := by positivity
    calc (2 : ℝ) ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by ring
      _ < 3 * 3 ^ k := by linarith
      _ = 3 ^ (k + 1) := by ring

/-- From four factors on a power of two is at least sixteen -/
private theorem eight_below {r : ℕ} (hr : 4 ≤ r) : (16 : ℝ) ≤ 2 ^ r := by
  calc (16 : ℝ) = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hr

/-- From six dimensions on there are as many right-handed as left-handed pairs of quarks, whatever the hypercharges are,
because no other kind feels both the strong and the weak force. Then the two kinds of antiquarks make up for each other.
-/
private theorem no_quark_pair {m : ℕ} (hm : 3 ≤ m) {Y : Fin 5 → ℝ} {n : Fin 5 → ℤ} (h : ChargesCancel m Y n) :
    n 0 = 0 ∧ n 1 + n 2 = 0 := by
  have hr : 4 ≤ m + 1 := by omega
  have h2 := eight_below hr
  have h3 := three_beats_two hr
  have p2 : (2 : ℝ) ^ (m + 1 + 2) = 4 * 2 ^ (m + 1) := by ring
  have z : (0 : ℝ) ^ (m + 1) = 0 := zero_pow (by omega)
  rcases Nat.even_or_odd (m + 1) with e | o
  · have a := h ![1, -1, 0] 1 0 (by simp [Fin.sum_univ_three])
    have b := h ![1, -1, 0] 0 0 (by simp [Fin.sum_univ_three])
    have c := h ![0, 0, 0] 1 0 (by simp [Fin.sum_univ_three])
    simp only [mixedPowers, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
      add_zero, zero_add, sub_zero, zero_sub, neg_zero, one_pow, z, e.neg_one_pow, sub_self, neg_add_cancel,
      (by norm_num : (1 : ℝ) + 1 = 2), (by norm_num : (-1 : ℝ) - 1 = -2), e.neg_pow] at a b c
    have q : (n 0 : ℝ) * (2 * 2 ^ (m + 1) - 8) = 0 := by linear_combination a - b - c
    have q0 : (n 0 : ℝ) = 0 := (mul_eq_zero.1 q).resolve_right (by linarith)
    have q1 : (n 1 : ℝ) + n 2 = 0 := by rw [q0] at b; linarith
    exact ⟨by exact_mod_cast q0, by exact_mod_cast q1⟩
  · have a := h ![1, 1, -2] 1 0 (by simp [Fin.sum_univ_three]; norm_num)
    have b := h ![1, 1, -2] 0 0 (by simp [Fin.sum_univ_three]; norm_num)
    simp only [mixedPowers, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
      add_zero, sub_zero, neg_zero, neg_neg, one_pow, z, o.neg_one_pow, sub_self, (by norm_num : (1 : ℝ) + 1 = 2),
      (by norm_num : (-2 : ℝ) + 1 = -1), (by norm_num : (-2 : ℝ) - 1 = -3), o.neg_pow] at a b
    have q : (n 0 : ℝ) * (4 * 2 ^ (m + 1) - 5 - 3 ^ (m + 1)) = 0 := by linear_combination a - b
    have q0 : (n 0 : ℝ) = 0 := (mul_eq_zero.1 q).resolve_right (by rw [← p2]; linarith)
    have q1 : ((n 1 : ℝ) + n 2) * (2 ^ (m + 1) - 2) = 0 := by rw [q0] at b; linear_combination b
    have q2 : (n 1 : ℝ) + n 2 = 0 := (mul_eq_zero.1 q1).resolve_right (by linarith)
    exact ⟨by exact_mod_cast q0, by exact_mod_cast q2⟩

/-- The coefficients of a power of a linear polynomial -/
private theorem coeff_shifted (a c : ℝ) (r k : ℕ) :
    ((C c * X + C a) ^ r : ℝ[X]).coeff k = c ^ k * a ^ (r - k) * (r.choose k : ℝ) := by
  have h : (C c * X + C a) ^ r = ((X + C a) ^ r : ℝ[X]).comp (C c * X) := by simp
  rw [h, comp_C_mul_X_coeff, coeff_X_add_C_pow]
  ring

/-- A polynomial that is zero at every real number has no coefficient other than zero -/
private theorem no_coefficient {p : ℝ[X]} (h : ∀ x : ℝ, p.eval x = 0) (k : ℕ) : p.coeff k = 0 := by
  have : p = 0 := Polynomial.funext fun x => by rw [h x, eval_zero]
  rw [this, coeff_zero]

/-- **From six dimensions on the charges of quarks and leptons cancel, if no further fields help, only if all matter
that feels one of the forces is its own mirror image, whatever the hypercharges are.** Space-time has `2 * m`
dimensions. The matter consists of the five kinds of particles of one family, with any hypercharges `Y` and with any
numbers of left-handed and right-handed copies. The charges cancel exactly under the following conditions. There are as
many right-handed as left-handed pairs of quarks. The same holds for each of the two kinds of antiquarks, or both kinds
have the same hypercharge and what one of them has too many, the other has too few. The same holds for the pairs of
leptons, or they have no hypercharge and the number of dimensions is a multiple of four. The same holds for the
positrons, or they have no charge at all. The exceptions fit the first sentence. Two kinds of antiquarks with the same
hypercharge feel the forces in the same way, so one can be the mirror image of the other. In a multiple of four
dimensions the antiparticles of left-handed pairs of leptons without hypercharge are right-handed pairs with the same
charges, so such pairs are their own mirror image. Positrons without charge feel none of the forces. The first condition
is the important one: only the pairs of quarks feel both the strong and the weak force, so nothing else can cancel their
share. For six dimensions it was known before that the charges of quarks and leptons do not cancel without further
fields (B. A. Dobrescu and E. Poppitz, arXiv hep-ph/0102010). -/
theorem from_six_dimensions_only_mirror_matter {m : ℕ} (hm : 3 ≤ m) (Y : Fin 5 → ℝ) (n : Fin 5 → ℤ) :
    ChargesCancel m Y n ↔
      n 0 = 0 ∧ n 1 + n 2 = 0 ∧ (n 1 = 0 ∨ Y 1 = Y 2) ∧ (n 3 = 0 ∨ (Y 3 = 0 ∧ Even m)) ∧ (n 4 = 0 ∨ Y 4 = 0) := by
  constructor
  swap
  · rintro ⟨q0, q1, t1, t3, t4⟩ t s y -
    have r1 : (n 2 : ℝ) = -n 1 := by
      have : (n 1 : ℝ) + n 2 = 0 := by exact_mod_cast q1
      linarith
    have d1 : (n 1 : ℝ) * ∑ i, (-t i + Y 1 * y) ^ (m + 1) + n 2 * ∑ i, (-t i + Y 2 * y) ^ (m + 1) = 0 := by
      rcases t1 with a | a
      · rw [r1, a]
        simp
      · rw [r1, a]
        ring
    have d3 : (n 3 : ℝ) * ((s + Y 3 * y) ^ (m + 1) + (-s + Y 3 * y) ^ (m + 1)) = 0 := by
      rcases t3 with a | ⟨a, e⟩
      · rw [a, Int.cast_zero, zero_mul]
      · rw [a, zero_mul, add_zero, add_zero, e.add_one.neg_pow, add_neg_cancel, mul_zero]
    have d4 : (n 4 : ℝ) * (Y 4 * y) ^ (m + 1) = 0 := by
      rcases t4 with a | a
      · rw [a, Int.cast_zero, zero_mul]
      · rw [a, zero_mul, zero_pow (by omega), mul_zero]
    rw [mixedPowers, q0, Int.cast_zero, zero_mul, zero_add, d1, d3, d4, add_zero, add_zero]
  intro h
  obtain ⟨q0, q1⟩ := no_quark_pair hm h
  have r0 : (n 0 : ℝ) = 0 := by exact_mod_cast q0
  have r1 : (n 2 : ℝ) = -n 1 := by
    have : (n 1 : ℝ) + n 2 = 0 := by exact_mod_cast q1
    linarith
  have c2 : ((m + 1).choose 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have c3 : ((m + 1).choose 3 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have k0 : ∀ x : ℝ, (C x : ℝ[X]).coeff 2 = 0 := fun x => by rw [coeff_C, ite_eq_right (by norm_num)]
  have k1 : ∀ x : ℝ, (C x : ℝ[X]).coeff 3 = 0 := fun x => by rw [coeff_C, ite_eq_right (by norm_num)]
  have e2 : (n 1 : ℝ) * (Y 1 ^ (m + 1 - 2) - Y 2 ^ (m + 1 - 2)) = 0 := by
    have v := no_coefficient (p := C (n 1 : ℝ) * ((C (-1) * X + C (Y 1)) ^ (m + 1) + (C 1 * X + C (Y 1)) ^ (m + 1) +
      C (Y 1 ^ (m + 1))) - C (n 1 : ℝ) * ((C (-1) * X + C (Y 2)) ^ (m + 1) + (C 1 * X + C (Y 2)) ^ (m + 1) +
      C (Y 2 ^ (m + 1))) + C (n 3 * (Y 3 ^ (m + 1) + Y 3 ^ (m + 1)) + n 4 * Y 4 ^ (m + 1))) (fun x => by
        have w := h ![x, -x, 0] 0 1 (by simp [Fin.sum_univ_three])
        simp only [mixedPowers, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, r0, r1,
          mul_one, neg_zero, zero_add, neg_neg, zero_mul] at w
        simp only [eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
        linear_combination w) 2
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_shifted, k0] at v
    refine (mul_eq_zero.1 (?_ : (n 1 : ℝ) * (Y 1 ^ (m + 1 - 2) - Y 2 ^ (m + 1 - 2)) * ((m + 1).choose 2 : ℝ) = 0)
      ).resolve_right c2
    linear_combination v / 2
  have e3 : (n 1 : ℝ) * (Y 1 ^ (m + 1 - 3) - Y 2 ^ (m + 1 - 3)) = 0 := by
    have v := no_coefficient (p := C (n 1 : ℝ) * ((C (-1) * X + C (Y 1)) ^ (m + 1) + (C (-1) * X + C (Y 1)) ^ (m + 1) +
      (C 2 * X + C (Y 1)) ^ (m + 1)) - C (n 1 : ℝ) * ((C (-1) * X + C (Y 2)) ^ (m + 1) +
      (C (-1) * X + C (Y 2)) ^ (m + 1) + (C 2 * X + C (Y 2)) ^ (m + 1)) +
      C (n 3 * (Y 3 ^ (m + 1) + Y 3 ^ (m + 1)) + n 4 * Y 4 ^ (m + 1))) (fun x => by
        have w := h ![x, x, -(2 * x)] 0 1 (by simp [Fin.sum_univ_three]; ring)
        simp only [mixedPowers, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, r0, r1,
          mul_one, neg_zero, zero_add, neg_neg, zero_mul] at w
        simp only [eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
        linear_combination w) 3
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_shifted, k1] at v
    refine (mul_eq_zero.1 (?_ : (n 1 : ℝ) * (Y 1 ^ (m + 1 - 3) - Y 2 ^ (m + 1 - 3)) * ((m + 1).choose 3 : ℝ) = 0)
      ).resolve_right c3
    linear_combination v / 6
  have e4 : (n 3 : ℝ) * Y 3 ^ (m + 1 - 2) = 0 := by
    have v := no_coefficient (p := C (n 3 : ℝ) * ((C 1 * X + C (Y 3)) ^ (m + 1) + (C (-1) * X + C (Y 3)) ^ (m + 1)) +
      C (3 * n 1 * (Y 1 ^ (m + 1) - Y 2 ^ (m + 1)) + n 4 * Y 4 ^ (m + 1))) (fun x => by
        have w := h ![0, 0, 0] x 1 (by simp [Fin.sum_univ_three])
        simp only [mixedPowers, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, r0, r1,
          mul_one, neg_zero, zero_add, zero_mul] at w
        simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
        linear_combination w) 2
    simp only [coeff_add, coeff_C_mul, coeff_shifted, k0] at v
    refine (mul_eq_zero.1 (?_ : (n 3 : ℝ) * Y 3 ^ (m + 1 - 2) * ((m + 1).choose 2 : ℝ) = 0)).resolve_right c2
    linear_combination v / 2
  have t1 : n 1 = 0 ∨ Y 1 = Y 2 := by
    by_cases z : n 1 = 0
    · exact Or.inl z
    have z' : (n 1 : ℝ) ≠ 0 := by exact_mod_cast z
    have a := sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left z')
    have b := sub_eq_zero.1 ((mul_eq_zero.1 e3).resolve_left z')
    rcases Nat.even_or_odd (m + 1 - 2) with e | o
    · have o : Odd (m + 1 - 3) := by
        rcases e with ⟨j, hj⟩
        exact ⟨j - 1, by omega⟩
      exact Or.inr (o.strictMono_pow.injective b)
    · exact Or.inr (o.strictMono_pow.injective a)
  have t3 : n 3 = 0 ∨ Y 3 = 0 := by
    rcases mul_eq_zero.1 e4 with a | a
    · exact Or.inl (by exact_mod_cast a)
    · exact Or.inr (pow_eq_zero_iff (by omega) |>.1 a)
  have t5 : n 3 = 0 ∨ (Y 3 = 0 ∧ Even m) := by
    rcases t3 with a | a
    · exact Or.inl a
    rcases Nat.even_or_odd m with e | o
    · exact Or.inr ⟨a, e⟩
    have w := h ![0, 0, 0] 1 0 (by simp [Fin.sum_univ_three])
    simp only [mixedPowers, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, r0,
      mul_zero, neg_zero, add_zero, zero_mul, zero_add, one_pow, o.add_one.neg_one_pow,
      zero_pow (Nat.succ_ne_zero m)] at w
    have z : (n 3 : ℝ) = 0 := by linarith
    exact Or.inl (by exact_mod_cast z)
  refine ⟨q0, q1, t1, t5, ?_⟩
  have w := h ![0, 0, 0] 0 1 (by simp [Fin.sum_univ_three])
  have d1 : (n 1 : ℝ) * (Y 1 ^ (m + 1) - Y 2 ^ (m + 1)) = 0 := by
    rcases t1 with a | a
    · rw [a, Int.cast_zero, zero_mul]
    · rw [a, sub_self, mul_zero]
  have d3 : (n 3 : ℝ) * Y 3 ^ (m + 1) = 0 := by
    rcases t3 with a | a
    · rw [a, Int.cast_zero, zero_mul]
    · rw [a, zero_pow (by omega), mul_zero]
  simp only [mixedPowers, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, r0, r1,
    mul_one, neg_zero, zero_add, zero_mul] at w
  have d4 : (n 4 : ℝ) * Y 4 ^ (m + 1) = 0 := by linear_combination w - 3 * d1 - 2 * d3
  rcases mul_eq_zero.1 d4 with a | a
  · exact Or.inl (by exact_mod_cast a)
  · exact Or.inr (pow_eq_zero_iff (by omega) |>.1 a)

/-- **In which even numbers of dimensions the charges of quarks and leptons cancel if no further fields help, and for
which numbers of copies.** The five kinds have the charges of our world, and `n k` is the number of left-handed copies
of the kind `k` minus the number of its right-handed copies. In four dimensions the charges cancel exactly if the five
numbers are equal, that is for whole families or for mirror images of whole families. In six or more dimensions they
cancel only if all five numbers are zero. In two dimensions there are three conditions, which the mixture
`1, -1, -1, -3, 3` of W. Yin (arXiv 2612.39697) meets, for example. -/
theorem dimensions_where_charges_cancel {m : ℕ} (hm : 1 ≤ m) (n : Fin 5 → ℤ) :
    ChargesCancel m familyHypercharges n ↔
      (m = 1 ∧ 2 * n 0 + n 1 + n 2 = 0 ∧ 3 * n 0 + n 3 = 0 ∧
          n 0 + 8 * n 1 + 2 * n 2 + 3 * n 3 + 6 * n 4 = 0) ∨
        (m = 2 ∧ ∀ k, n k = n 0) ∨ (3 ≤ m ∧ n = 0) := by
  constructor
  · intro h
    rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | h3
    · have a := h ![1, -1, 0] 0 0 (by simp [Fin.sum_univ_three])
      have b := h ![0, 0, 0] 1 0 (by simp [Fin.sum_univ_three])
      have c := h ![0, 0, 0] 0 1 (by simp [Fin.sum_univ_three])
      simp only [mixedPowers, familyHypercharges, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at a b c
      norm_num at a b c
      refine Or.inl ⟨rfl, ?_, ?_, ?_⟩
      · have : (2 * n 0 + n 1 + n 2 : ℝ) = 0 := by linear_combination a / 2
        exact_mod_cast this
      · have : (3 * n 0 + n 3 : ℝ) = 0 := by linear_combination b / 2
        exact_mod_cast this
      · have : (n 0 + 8 * n 1 + 2 * n 2 + 3 * n 3 + 6 * n 4 : ℝ) = 0 := by linear_combination c / 6
        exact_mod_cast this
    · have a := h ![1, 1, -2] 0 0 (by simp [Fin.sum_univ_three]; norm_num)
      have b := h ![1, -1, 0] 0 1 (by simp [Fin.sum_univ_three])
      have c := h ![0, 0, 0] 1 1 (by simp [Fin.sum_univ_three])
      have d := h ![0, 0, 0] 0 1 (by simp [Fin.sum_univ_three])
      simp only [mixedPowers, familyHypercharges, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at a b c d
      norm_num at a b c d
      have e1 : (n 1 : ℝ) = n 0 := by linarith
      have e2 : (n 2 : ℝ) = n 0 := by linarith
      have e3 : (n 3 : ℝ) = n 0 := by linarith
      have e4 : (n 4 : ℝ) = n 0 := by linarith
      refine Or.inr (Or.inl ⟨rfl, fun k => ?_⟩)
      fin_cases k
      · rfl
      · exact_mod_cast e1
      · exact_mod_cast e2
      · exact_mod_cast e3
      · exact_mod_cast e4
    · obtain ⟨a, b, c, d, e⟩ := (from_six_dimensions_only_mirror_matter h3 _ n).1 h
      have c := c.resolve_right (by norm_num [familyHypercharges])
      have d := d.resolve_right fun z => by norm_num [familyHypercharges] at z
      have e := e.resolve_right (by norm_num [familyHypercharges])
      refine Or.inr (Or.inr ⟨h3, funext fun k => ?_⟩)
      fin_cases k
      · exact a
      · exact c
      · change n 2 = 0
        omega
      · exact d
      · exact e
  · rintro (⟨rfl, a, b, c⟩ | ⟨rfl, a⟩ | ⟨h3, rfl⟩) t s y ht
    · have a : (2 * n 0 + n 1 + n 2 : ℝ) = 0 := by exact_mod_cast a
      have b : (3 * n 0 + n 3 : ℝ) = 0 := by exact_mod_cast b
      have c : (n 0 + 8 * n 1 + 2 * n 2 + 3 * n 3 + 6 * n 4 : ℝ) = 0 := by exact_mod_cast c
      rw [Fin.sum_univ_three] at ht
      simp only [mixedPowers, familyHypercharges, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linear_combination (t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2) * a + 2 * s ^ 2 * b + 6 * y ^ 2 * c +
        y * (4 * n 0 + 8 * n 1 - 4 * n 2) * ht
    · simp only [mixedPowers, familyHypercharges, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, a 1, a 2, a 3, a 4]
      rw [Fin.sum_univ_three] at ht
      linear_combination (n 0 : ℝ) * (6 * s ^ 2 - 54 * y ^ 2) * ht
    · simp [mixedPowers]

/-- **If no further fields help, the charges of whole families of quarks and leptons cancel in no even number of
dimensions other than four, whichever handedness each of the five kinds has, and in four dimensions exactly if all five
kinds have the same handedness.** There are equally many copies of all five kinds, and at least one. All copies of one
kind have the same handedness, which is left if `n k` is positive. In four dimensions the charges cancel exactly if all
five kinds have the same handedness, with antiquarks and positrons counted in place of quarks and electrons. That means
families of our world or their mirror images. In two, six, ten and so on dimensions an antiparticle has the same
handedness as its particle. So there one may also think of the numbers `1, -1, -1, 1, -1`, and this case is covered as
well. In four dimensions gravity adds the condition that the charges themselves have the sum zero in every mix of the
forces, and this holds as well. This does not explain why our world has four dimensions. That was known beforehand, and
the forces and the charges are put in. -/
theorem families_fit_only_four_dimensions {m : ℕ} (hm : 1 ≤ m) {n : Fin 5 → ℤ} (h0 : n 0 ≠ 0)
    (h : ∀ k, |n k| = |n 0|) :
    (ChargesCancel m familyHypercharges n ↔ m = 2 ∧ ∀ k, n k = n 0) ∧
      ((∀ k, n k = n 0) → ∀ (t : Fin 3 → ℝ) (s y : ℝ), ∑ i, t i = 0 →
        mixedPowers 1 familyHypercharges n t s y = 0) := by
  constructor
  · rw [dimensions_where_charges_cancel hm]
    constructor
    · rintro (⟨-, -, a, -⟩ | a | ⟨-, a⟩)
      · have e := h 3
        rw [show n 3 = 3 * -n 0 by linarith, abs_mul, abs_neg, show |(3 : ℤ)| = 3 from rfl] at e
        exact absurd (abs_eq_zero.1 (by linarith : |n 0| = 0)) h0
      · exact a
      · exact absurd (congrFun a 0) h0
    · exact fun a => Or.inr (Or.inl a)
  · intro e t s y ht
    rw [Fin.sum_univ_three] at ht
    simp only [mixedPowers, familyHypercharges, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, pow_one, e 1, e 2, e 3, e 4]
    ring

/-- From four factors on the positron outweighs all other particles of one family -/
private theorem six_beats_the_rest {r : ℕ} (hr : 4 ≤ r) :
    (6 + 3 * 4 ^ r + 3 * 2 ^ r + 2 * 3 ^ r : ℤ) < 6 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    have h2 : (0 : ℤ) < 2 ^ k := by positivity
    have h3 : (0 : ℤ) < 3 ^ k := by positivity
    have h4 : (0 : ℤ) < 4 ^ k := by positivity
    rw [pow_succ, pow_succ, pow_succ, pow_succ]
    linarith

/-- **With hypercharge alone one family of quarks and leptons cancels in four dimensions only, if all its particles have
the same handedness and no further fields help.** In sixths the hypercharges are `1` for six particles, `-4` and `2` for
three each, `-3` for two and `6` for one, all written as left-handed particles. In `2 * m` dimensions their powers
`m + 1` must have the sum zero. This was found by W. Yin (arXiv 2612.39697, December 2026). One family also does not
cancel in six or more dimensions if each of the five kinds may be left-handed or right-handed as one likes, because the
positron alone outweighs all other particles. -/
theorem hypercharge_alone_wants_four_dimensions {m : ℕ} (hm : 1 ≤ m) :
    (6 + 3 * (-4) ^ (m + 1) + 3 * 2 ^ (m + 1) + 2 * (-3) ^ (m + 1) + 6 ^ (m + 1) = (0 : ℤ) ↔ m = 2) ∧
      (3 ≤ m → ∀ e : Fin 5 → ℤ, (∀ k, |e k| = 1) →
        6 * e 0 + 3 * e 1 * (-4) ^ (m + 1) + 3 * e 2 * 2 ^ (m + 1) + 2 * e 3 * (-3) ^ (m + 1) +
          e 4 * 6 ^ (m + 1) ≠ 0) := by
  have second : 3 ≤ m → ∀ e : Fin 5 → ℤ, (∀ k, |e k| = 1) →
      6 * e 0 + 3 * e 1 * (-4) ^ (m + 1) + 3 * e 2 * 2 ^ (m + 1) + 2 * e 3 * (-3) ^ (m + 1) +
        e 4 * 6 ^ (m + 1) ≠ 0 := by
    intro h3 e he h
    have big := six_beats_the_rest (r := m + 1) (by omega)
    have b0 : |6 * e 0| = 6 := by rw [abs_mul, he]; norm_num
    have b1 : |3 * e 1 * (-4) ^ (m + 1)| = 3 * 4 ^ (m + 1) := by rw [abs_mul, abs_mul, he, abs_pow]; norm_num
    have b2 : |3 * e 2 * 2 ^ (m + 1)| = 3 * 2 ^ (m + 1) := by rw [abs_mul, abs_mul, he, abs_pow]; norm_num
    have b3 : |2 * e 3 * (-3) ^ (m + 1)| = 2 * 3 ^ (m + 1) := by rw [abs_mul, abs_mul, he, abs_pow]; norm_num
    have b4 : |e 4 * 6 ^ (m + 1)| = 6 ^ (m + 1) := by rw [abs_mul, he, abs_pow]; norm_num
    have c : e 4 * 6 ^ (m + 1) = -(6 * e 0 + 3 * e 1 * (-4) ^ (m + 1) + 3 * e 2 * 2 ^ (m + 1) +
      2 * e 3 * (-3) ^ (m + 1)) := by linarith
    have d : (6 : ℤ) ^ (m + 1) ≤ 6 + 3 * 4 ^ (m + 1) + 3 * 2 ^ (m + 1) + 2 * 3 ^ (m + 1) := by
      have t1 := abs_add_le (6 * e 0 + 3 * e 1 * (-4) ^ (m + 1) + 3 * e 2 * 2 ^ (m + 1)) (2 * e 3 * (-3) ^ (m + 1))
      have t2 := abs_add_le (6 * e 0 + 3 * e 1 * (-4) ^ (m + 1)) (3 * e 2 * 2 ^ (m + 1))
      have t3 := abs_add_le (6 * e 0) (3 * e 1 * (-4) ^ (m + 1))
      rw [c, abs_neg] at b4
      linarith
    linarith
  refine ⟨⟨fun h => ?_, by rintro rfl; norm_num⟩, second⟩
  rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | h3
  · norm_num at h
  · rfl
  · exact absurd (by simpa using h) (second h3 (fun _ => 1) (by simp))

/-- **The more dimensions there are, the more different sizes of charge are needed: for one force of the kind of
hypercharge and gravity in `4 * k` dimensions at least `k + 2`, unless the charged matter is its own mirror image or
further fields help.** Let the sizes `a i` of the charges be positive and different, and let `c i` be the number of
left-handed particles with the charge `a i` minus the number of those with the charge `-a i`. A right-handed particle
counts as a left-handed one with the opposite charge. In `4 * k` dimensions the sums of the first, third and all further
odd powers of the charges up to the power `2 * k + 1` have to be zero, which is textbook knowledge and not formalised.
With `k + 1` sizes all numbers `c i` are then zero. For any `k + 2` sizes that are whole numbers there is a mixture that
cancels. It contains every size, and all such mixtures are in the same proportion. In four dimensions, for example, five
particles of charge `1`, four of charge `-2` and one of charge `3` cancel. -/
theorem sizes_of_charge_in_many_dimensions (k : ℕ) :
    (∀ a : Fin (k + 1) → ℝ, (∀ i, 0 < a i) → Function.Injective a → ∀ c : Fin (k + 1) → ℝ,
        (∀ j ≤ k, ∑ i, c i * a i ^ (2 * j + 1) = 0) → c = 0) ∧
      ∀ a : Fin (k + 2) → ℕ, (∀ i, 0 < a i) → Function.Injective a →
        ∃ c : Fin (k + 2) → ℤ, (∀ i, c i ≠ 0) ∧ (∀ j ≤ k, ∑ i, c i * (a i : ℤ) ^ (2 * j + 1) = 0) ∧
          ∀ d : Fin (k + 2) → ℤ, (∀ j ≤ k, ∑ i, d i * (a i : ℤ) ^ (2 * j + 1) = 0) → c 0 • d = d 0 • c := by
  have first : ∀ a : Fin (k + 1) → ℝ, (∀ i, 0 < a i) → Function.Injective a → ∀ c : Fin (k + 1) → ℝ,
      (∀ j ≤ k, ∑ i, c i * a i ^ (2 * j + 1) = 0) → c = 0 := by
    intro a pos inj c h
    have v := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f := fun i => a i ^ 2) (v := fun i => c i * a i)
      (fun i j hij => inj ((pow_left_inj₀ (pos i).le (pos j).le two_ne_zero).1 hij)) (fun j => by
        rw [← h j (by omega)]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring)
    funext i
    exact (mul_eq_zero.1 (congrFun v i)).resolve_right (pos i).ne'
  refine ⟨first, fun a pos inj => ?_⟩
  -- dropping one size leaves `k + 1`
  have drop : ∀ c : Fin (k + 2) → ℝ, (∀ j ≤ k, ∑ i, c i * (a i : ℝ) ^ (2 * j + 1) = 0) → ∀ l, c l = 0 → c = 0 := by
    intro c h l hl
    have v := first (fun i => a (l.succAbove i)) (fun i => by exact_mod_cast pos _)
      (fun i j hij => l.succAbove_right_injective (inj (Nat.cast_injective (R := ℝ) hij))) (fun i => c (l.succAbove i))
      (fun j hj => by
        have := h j hj
        rw [Fin.sum_univ_succAbove _ l, hl, zero_mul, zero_add] at this
        exact this)
    funext i
    rcases Fin.eq_self_or_eq_succAbove l i with rfl | ⟨j, rfl⟩
    · exact hl
    · exact congrFun v j
  -- a mixture exists: there are more sizes than conditions
  obtain ⟨v, hv, v0⟩ : ∃ v : Fin (k + 2) → ℚ, (∀ j ≤ k, ∑ i, v i * (a i : ℚ) ^ (2 * j + 1) = 0) ∧ v ≠ 0 := by
    have big : LinearMap.ker (Matrix.mulVecLin (Matrix.of fun (j : Fin (k + 1)) (i : Fin (k + 2)) =>
        (a i : ℚ) ^ (2 * (j : ℕ) + 1))) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
    obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff _).1 big
    refine ⟨v, fun j hj => ?_, v0⟩
    have := congrFun (LinearMap.mem_ker.1 hv) ⟨j, by omega⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  -- and one with whole numbers
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) v
  choose c hc using hb
  have b0 : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero b.2
  have hc' : ∀ i, (c i : ℚ) = (b : ℤ) * v i := by
    intro i
    have := hc i
    simpa [Algebra.smul_def] using this
  have sol : ∀ j ≤ k, ∑ i, c i * (a i : ℤ) ^ (2 * j + 1) = 0 := by
    intro j hj
    have : ∑ i, (c i : ℚ) * (a i : ℚ) ^ (2 * j + 1) = 0 := by
      simp only [hc', mul_assoc, ← Finset.mul_sum, hv j hj, mul_zero]
    exact_mod_cast this
  have real : ∀ d : Fin (k + 2) → ℤ, (∀ j ≤ k, ∑ i, d i * (a i : ℤ) ^ (2 * j + 1) = 0) →
      ∀ j ≤ k, ∑ i, (d i : ℝ) * (a i : ℝ) ^ (2 * j + 1) = 0 := fun d hd j hj => by exact_mod_cast hd j hj
  refine ⟨c, fun l hl => v0 (funext fun i => ?_), sol, fun d hd => ?_⟩
  · have := congrFun (drop (fun i => (c i : ℝ)) (real c sol) l (by simp [hl])) i
    have z : c i = 0 := by simpa using this
    have := hc' i
    rw [z, Int.cast_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left b0
  · have := drop (fun i => (c 0 : ℝ) * d i - d 0 * c i) (fun j hj => by
      have e1 := real c sol j hj
      have e2 := real d hd j hj
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, e1, e2, mul_zero, sub_zero]) 0 (by ring)
    funext i
    have e := congrFun this i
    simp only [Pi.zero_apply] at e
    have : (c 0 * d i : ℤ) = d 0 * c i := by
      have : (c 0 : ℝ) * d i = d 0 * c i := by linarith
      exact_mod_cast this
    simpa using this

end HowManyDimensions

end SMAnchor
