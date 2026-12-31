/-
# The Standard Model's gauge group: braids, hidden directions, grids and strengths

Plain statement. This is the third part of the module `SMAnchor`, whose head lists the results of all its parts. It
holds the sections on the round trip as a braid of three strands, on the number of colours, on hidden directions, on
whole-number grids of three and more variables with their mirrors and steps, on the strengths of the forces and on what
the group leaves open. It uses only the first part, not the one on the smallest matter.

Results that the head of `SMAnchor` does not list:

* **The smallest light on the grid `E₈`** (`smallest_light_iff`, `lock_of_the_smallest_light`,
  `each_field_has_its_multiple`, `longest_light_iff`, `only_light_lengths`): apart from loops round all of them, the
  strings between twelve branes that go round exactly once form the grid `E₈` (known, not formalised). Let some of them
  belong to forces, and ask how small the part of a light can be that is left over beside these forces. The smallest
  size is `1/30`, which is known. It is reached only beside stacks of three, two and five branes. There the other
  strings have the hypercharges of quarks and leptons, of one further kind of field and of their mirror images, and the
  lock of six comes with them. This is not the Standard Model: the stack of five has a force of its own, and quarks and
  leptons come in five and ten copies, with all their mirror images.
* **The tightest lock on the grid `E₈`, and smaller grids** (`tightest_lock_iff`, `largest_lock_for_each_number`,
  `sixth_multiple_iff`, `charges_end_at_six`, `smallest_light_on_smaller_grids`): the lock consists of those elements of
  the groups of the forces and of the lights, taken together, that no string of the grid feels. In the Standard Model it
  has six elements. On the grid `E₈` it has at most `36`, for any number of lights, and it has `36` exactly if the
  forces are those of the Standard Model twice, each copy with its own hypercharge. This is not the Standard Model:
  nobody has seen a second copy, and every quark and every lepton feels both. With one light the lock has at most `30`
  elements, which is the case of the smallest light. The multiples of the smallest light that belong to strings end at
  six, and on four smaller grids stacks of three and two branes come out as well, but kinds of fields are missing.
-/
import SMAnchor
import GramVolume
-- heavy: this file needs about 5 GiB of private memory; scripts/build.sh runs at most two heavy modules at once

namespace SMAnchor

/-! ### The round trip as a braid of three strands

Lay three strands side by side and lead them from left to right, so that now and then two neighbours cross. Every piece
can be drawn like this: two of the strands are brought next to each other, cross once for every unit of the piece's
strength, and the way there is undone (`piece_is_one_braid`). The round trip of a list of pieces is then the braid that
puts these braids one after the other. It closes up exactly just when the three strands make an even number of full
twists (`closing_is_full_twists`). One full twist of the strands turns the plane of the charges by half a turn, so there
are two full twists for every full turn of the plane (`strengths_count_turns`). Join the end of every strand with its
beginning: if the pieces close up exactly, this gives three loops, and every two of them are wound round each other
equally often (`closing_loops_wind_evenly`).

The three loops are not three families. There are three strands because every whole-number table with determinant one
comes from a braid of three strands. The table fixes the braid up to an even number of full twists
(`trivial_table_iff`), and together with the number of crossings, a reversed one counted as minus one, it fixes the
braid altogether (`same_braid_iff`). Four stacks that carry an odd number of families, taken in the order of
`CarriesFamilies`, always give three loops (`odd_families_give_three_loops`), and with the simplest charges so does
every number of families. Of one, two and three families with these charges only three wind the loops evenly
(`loops_of_few_families`).

In Lean a braid is a word in two crossings, up to one rule. That these words are the braids that can be drawn is known
and not formalised, and "three loops" stands for "every strand ends at the place where it started". Nothing here is a
reason why nature should close anything up. -/

section Strands

/-- The one rule for crossings of three strands (Artin's rule): to cross the first two strands, then the last two, then
the first two again is the same as to cross the last two, then the first two, then the last two again. -/
def strandRule : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹}

/-- Braids of three strands: words in two crossings and their reverses. Two words are the same braid if one can be
turned into the other by the rule `strandRule` and by cancelling a crossing against its reverse. -/
abbrev Braid3 : Type := PresentedGroup strandRule

/-- The first two strands cross. -/
def crossA : Braid3 := PresentedGroup.of 0

/-- The last two strands cross. -/
def crossB : Braid3 := PresentedGroup.of 1

/-- The rule for crossings holds for the two crossings. -/
private theorem cross_rel : crossA * crossB * crossA = crossB * crossA * crossB :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := strandRule)
    (x := FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0) (y := FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)
    (Set.mem_singleton _)

/-- Two elements of a group that obey the rule for crossings give a map from the braids to the group. -/
def braidLift {G : Type*} [Group G] (s t : G) (h : s * t * s = t * s * t) : Braid3 →* G :=
  PresentedGroup.toGroup (f := ![s, t]) (by
    intro r hr
    rw [Set.mem_singleton_iff.1 hr]
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    exact mul_inv_eq_one.2 h)

private theorem braidLift_A {G : Type*} [Group G] {s t : G} (h : s * t * s = t * s * t) :
    braidLift s t h crossA = s := PresentedGroup.toGroup.of _

private theorem braidLift_B {G : Type*} [Group G] {s t : G} (h : s * t * s = t * s * t) :
    braidLift s t h crossB = t := PresentedGroup.toGroup.of _

/-- What holds for the plain braid and is kept by one more crossing, forwards or backwards, holds for every braid. -/
private theorem braid_induction {C : Braid3 → Prop} (h1 : C 1) (hA : ∀ w, C w → C (w * crossA))
    (hB : ∀ w, C w → C (w * crossB)) (hA' : ∀ w, C w → C (w * crossA⁻¹)) (hB' : ∀ w, C w → C (w * crossB⁻¹))
    (w : Braid3) : C w := by
  have hw : w ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := strandRule))) := by
    rw [PresentedGroup.closure_range_of]
    trivial
  induction hw using Subgroup.closure_induction_right with
  | one => exact h1
  | mul_right x _ y hy hx =>
    obtain ⟨i, rfl⟩ := hy
    fin_cases i
    · exact hA x hx
    · exact hB x hx
  | mul_inv_cancel x _ y hy hx =>
    obtain ⟨i, rfl⟩ := hy
    fin_cases i
    · exact hA' x hx
    · exact hB' x hx

/-- The table of the crossing of the first two strands, with its inverse. -/
private def unitA : (Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
  ⟨planeShear 1 1 0, planeShear (-1) 1 0, by decide +kernel, by decide +kernel⟩

/-- The table of the crossing of the last two strands, with its inverse. -/
private def unitB : (Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
  ⟨planeShear 1 0 1, planeShear (-1) 0 1, by decide +kernel, by decide +kernel⟩

/-- What a braid does to the charges, as a table: a crossing of the first two strands acts as a piece with the charge
`(1, 0)` does, and a crossing of the last two as a piece with the charge `(0, 1)`. -/
def braidTable : Braid3 →* Matrix (Fin 2) (Fin 2) ℤ :=
  (Units.coeHom _).comp (braidLift unitA unitB (Units.ext (by
    change planeShear 1 1 0 * planeShear 1 0 1 * planeShear 1 1 0 =
      planeShear 1 0 1 * planeShear 1 1 0 * planeShear 1 0 1
    decide +kernel)))

/-- The number of crossings, counted with sign, as a map from the braids to the whole numbers, written as a product. -/
def braidCrossings : Braid3 →* Multiplicative ℤ :=
  braidLift (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) rfl

/-- One full twist: the ribbon of the three strands is turned once, so that every strand goes once round each of the two
others. -/
def fullTwist : Braid3 := (crossA * crossB) ^ 3

private theorem half_sq : crossA * crossB * crossA * (crossA * crossB * crossA) = fullTwist := by
  have h := cross_rel
  calc crossA * crossB * crossA * (crossA * crossB * crossA)
      = crossA * crossB * crossA * (crossB * crossA * crossB) := by rw [h]
    _ = fullTwist := by simp only [fullTwist, pow_succ, pow_zero, one_mul, mul_assoc]

private theorem half_A : crossA * crossB * crossA * crossA = crossB * (crossA * crossB * crossA) := by
  calc crossA * crossB * crossA * crossA = crossB * crossA * crossB * crossA := by rw [cross_rel]
    _ = crossB * (crossA * crossB * crossA) := by simp only [mul_assoc]

private theorem half_B : crossA * crossB * crossA * crossB = crossA * (crossA * crossB * crossA) := by
  calc crossA * crossB * crossA * crossB = crossA * (crossB * crossA * crossB) := by simp only [mul_assoc]
    _ = crossA * (crossA * crossB * crossA) := by rw [cross_rel]

/-- A full twist can be moved past every braid. -/
private theorem fullTwist_comm (w : Braid3) : fullTwist * w = w * fullTwist := by
  have hA : fullTwist * crossA = crossA * fullTwist := by
    rw [← half_sq, mul_assoc _ _ crossA, half_A, ← mul_assoc _ crossB, half_B, mul_assoc]
  have hB : fullTwist * crossB = crossB * fullTwist := by
    rw [← half_sq, mul_assoc _ _ crossB, half_B, ← mul_assoc _ crossA, half_A, mul_assoc]
  have cA : Commute fullTwist crossA := hA
  have cB : Commute fullTwist crossB := hB
  have key : ∀ w, Commute fullTwist w := fun w =>
    braid_induction (C := fun w => Commute fullTwist w) (Commute.one_right _) (fun w h => h.mul_right cA)
      (fun w h => h.mul_right cB) (fun w h => h.mul_right cA.inv_right) (fun w h => h.mul_right cB.inv_right) w
  exact key w

private theorem table_A : braidTable crossA = !![1, 1; 0, 1] := by
  simp only [braidTable, MonoidHom.comp_apply, braidLift_A, Units.coeHom_apply]
  change planeShear 1 1 0 = _
  decide +kernel

private theorem table_B : braidTable crossB = !![1, 0; -1, 1] := by
  simp only [braidTable, MonoidHom.comp_apply, braidLift_B, Units.coeHom_apply]
  change planeShear 1 0 1 = _
  decide +kernel

private theorem table_B' : braidTable crossB⁻¹ = !![1, 0; 1, 1] := by
  simp only [braidTable, MonoidHom.comp_apply, map_inv, braidLift_B, Units.coeHom_apply]
  change planeShear (-1) 0 1 = _
  decide +kernel

private theorem table_twist : braidTable fullTwist = -1 := by
  rw [fullTwist, map_pow, map_mul, table_A, table_B]
  decide +kernel

/-- A braid made of crossings of the first two strands and reversed crossings of the last two has a table without
entries below zero, and only the plain braid has the table `1`. -/
private theorem positive_table {v : Braid3} (hv : v ∈ Submonoid.closure {crossA, crossB⁻¹}) :
    (∀ i j, 0 ≤ braidTable v i j) ∧ (braidTable v = 1 → v = 1) := by
  induction hv using Submonoid.closure_induction_left with
  | one =>
    refine ⟨fun i j => ?_, fun _ => rfl⟩
    rw [map_one]
    fin_cases i <;> fin_cases j <;> decide +kernel
  | mul_left x hx y _ ih =>
    obtain ⟨h1, -⟩ := ih
    have h00 := h1 0 0
    have h01 := h1 0 1
    have h10 := h1 1 0
    have h11 := h1 1 1
    rcases hx with rfl | hx
    · have e : braidTable (crossA * y) = !![braidTable y 0 0 + braidTable y 1 0, braidTable y 0 1 + braidTable y 1 1;
          braidTable y 1 0, braidTable y 1 1] := by
        rw [map_mul, table_A]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      refine ⟨fun i j => ?_, fun h => ?_⟩
      · rw [e]
        fin_cases i <;> fin_cases j <;> simp <;> omega
      · rw [h] at e
        have e1 := congrFun (congrFun e 0) 1
        have e2 := congrFun (congrFun e 1) 1
        simp at e1 e2
        omega
    · rw [Set.mem_singleton_iff.1 hx]
      have e : braidTable (crossB⁻¹ * y) = !![braidTable y 0 0, braidTable y 0 1;
          braidTable y 0 0 + braidTable y 1 0, braidTable y 0 1 + braidTable y 1 1] := by
        rw [map_mul, table_B']
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      refine ⟨fun i j => ?_, fun h => ?_⟩
      · rw [e]
        fin_cases i <;> fin_cases j <;> simp <;> omega
      · rw [h] at e
        have e1 := congrFun (congrFun e 0) 0
        have e2 := congrFun (congrFun e 1) 0
        simp at e1 e2
        omega

/-- The last crossing of a braid made of crossings of the first two strands and reversed crossings of the last two. -/
private theorem last_crossing {v : Braid3} (hv : v ∈ Submonoid.closure {crossA, crossB⁻¹}) :
    v = 1 ∨ ∃ u ∈ Submonoid.closure {crossA, crossB⁻¹}, v = u * crossA ∨ v = u * crossB⁻¹ := by
  induction hv using Submonoid.closure_induction_right with
  | one => exact Or.inl rfl
  | mul_right x hx y hy _ =>
    rcases hy with rfl | hy
    · exact Or.inr ⟨x, hx, Or.inl rfl⟩
    · exact Or.inr ⟨x, hx, Or.inr (by rw [Set.mem_singleton_iff.1 hy])⟩

/-- Every braid is a number of full twists, then perhaps a half twist, then crossings of the first two strands and
reversed crossings of the last two, then perhaps a third of a full twist, forwards or backwards. -/
private theorem braid_normal (w : Braid3) : ∃ (k : ℤ) (s v t : Braid3), (s = 1 ∨ s = crossA * crossB * crossA) ∧
    v ∈ Submonoid.closure {crossA, crossB⁻¹} ∧ (t = 1 ∨ t = crossA * crossB ∨ t = (crossA * crossB)⁻¹) ∧
      w = fullTwist ^ k * s * v * t := by
  obtain ⟨x, hx⟩ : ∃ x, x = crossA * crossB * crossA := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = crossA * crossB := ⟨_, rfl⟩
  have xx : x * x = fullTwist := by rw [hx, half_sq]
  have yyy : y * y * y = fullTwist := by rw [hy, fullTwist, pow_succ, pow_two]
  have ay : crossA = y⁻¹ * x := by rw [eq_inv_mul_iff_mul_eq, hx, hy]
  have by' : crossB⁻¹ = y⁻¹ * y⁻¹ * x := by
    rw [mul_assoc, ← ay, hy]
    group
  have comm := fullTwist_comm
  have next : ∀ (k : ℤ) (w : Braid3), fullTwist ^ (k + 1) * w = fullTwist ^ k * w * fullTwist := fun k w => by
    rw [zpow_add_one, mul_assoc, comm, mul_assoc]
  have pw : ∀ (k : ℤ) (w : Braid3), fullTwist ^ k * w = w * fullTwist ^ k := fun k w =>
    (Commute.zpow_left (comm w) k : Commute (fullTwist ^ k) w)
  rw [← hx, ← hy]
  -- the set of such braids is closed under the two moves `x` and `y` and under full twists
  obtain ⟨N, hN⟩ : ∃ N : Braid3 → Prop, N = fun w => ∃ (k : ℤ) (s v t : Braid3), (s = 1 ∨ s = x) ∧
      v ∈ Submonoid.closure {crossA, crossB⁻¹} ∧ (t = 1 ∨ t = y ∨ t = y⁻¹) ∧ w = fullTwist ^ k * s * v * t := ⟨_, rfl⟩
  have Nz : ∀ (j : ℤ) w, N w → N (w * fullTwist ^ j) := by
    intro j w hw
    rw [hN] at hw ⊢
    obtain ⟨k, s, v, t, hs, hv, ht, rfl⟩ := hw
    refine ⟨k + j, s, v, t, hs, hv, ht, ?_⟩
    rw [← pw, add_comm k j, zpow_add]
    simp only [mul_assoc]
  have Ny : ∀ w, N w → N (w * y) := by
    intro w hw
    rw [hN] at hw ⊢
    obtain ⟨k, s, v, t, hs, hv, ht, rfl⟩ := hw
    rcases ht with ht | ht | ht
    · exact ⟨k, s, v, y, hs, hv, Or.inr (Or.inl rfl), by rw [ht, mul_one]⟩
    · refine ⟨k + 1, s, v, y⁻¹, hs, hv, Or.inr (Or.inr rfl), ?_⟩
      rw [mul_assoc (fullTwist ^ (k + 1)), mul_assoc (fullTwist ^ (k + 1)), next, ← yyy, ht]
      group
    · exact ⟨k, s, v, 1, hs, hv, Or.inl rfl, by rw [ht, inv_mul_cancel_right, mul_one]⟩
  have Nx : ∀ w, N w → N (w * x) := by
    intro w hw
    rw [hN] at hw ⊢
    obtain ⟨k, s, v, t, hs, hv, ht, rfl⟩ := hw
    rcases ht with ht | ht | ht
    · rcases last_crossing hv with rfl | ⟨u, hu, rfl | rfl⟩
      · rcases hs with rfl | rfl
        · exact ⟨k, x, 1, 1, Or.inr rfl, one_mem _, Or.inl rfl, by rw [ht]; group⟩
        · refine ⟨k + 1, 1, 1, 1, Or.inl rfl, one_mem _, Or.inl rfl, ?_⟩
          rw [ht, mul_one, mul_one, mul_one, mul_one, mul_one, mul_assoc, xx, zpow_add_one]
      · refine ⟨k + 1, s, u, y⁻¹, hs, hu, Or.inr (Or.inr rfl), ?_⟩
        rw [mul_assoc (fullTwist ^ (k + 1)), mul_assoc (fullTwist ^ (k + 1)), next, ← xx, ht, ay]
        group
      · refine ⟨k, s, u, y, hs, hu, Or.inr (Or.inl rfl), ?_⟩
        have e : crossB⁻¹ * x = y := by
          rw [by', mul_assoc, xx, ← yyy]
          group
        rw [ht, mul_one, ← mul_assoc _ u, mul_assoc _ _ x, e]
    · refine ⟨k + 1, s, v * crossB⁻¹, 1, hs, mul_mem hv (Submonoid.subset_closure (Or.inr rfl)), Or.inl rfl, ?_⟩
      have e : crossB⁻¹ * fullTwist = y * x := by
        rw [← comm, by', ← yyy]
        group
      rw [mul_one, mul_assoc (fullTwist ^ (k + 1)), next, ht]
      simp only [mul_assoc]
      rw [e]
    · refine ⟨k, s, v * crossA, 1, hs, mul_mem hv (Submonoid.subset_closure (Or.inl rfl)), Or.inl rfl, ?_⟩
      rw [ht, ay]
      group
  -- the two crossings and their inverses in terms of `x`, `y` and a full twist back
  have a1 : crossA = y * y * x * fullTwist ^ (-1 : ℤ) := by
    rw [zpow_neg_one, eq_mul_inv_iff_mul_eq, ← comm, ← yyy, ay]
    group
  have b2 : crossB⁻¹ = y * x * fullTwist ^ (-1 : ℤ) := by
    rw [zpow_neg_one, eq_mul_inv_iff_mul_eq, ← comm, ← yyy, by']
    group
  have a2 : crossA⁻¹ = x * y * fullTwist ^ (-1 : ℤ) := by
    rw [zpow_neg_one, eq_mul_inv_iff_mul_eq, ← comm, ay, ← xx]
    group
  have b1 : crossB = x * y * y * fullTwist ^ (-1 : ℤ) := by
    rw [zpow_neg_one, eq_mul_inv_iff_mul_eq, ← comm, ← inv_inv crossB, by', ← xx]
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  have key : N w := by
    refine braid_induction (C := N) ?_ (fun w h => ?_) (fun w h => ?_) (fun w h => ?_) (fun w h => ?_) w
    · rw [hN]
      exact ⟨0, 1, 1, 1, Or.inl rfl, one_mem _, Or.inl rfl, by group⟩
    · rw [a1, ← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact Nz _ _ (Nx _ (Ny _ (Ny _ h)))
    · rw [b1, ← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact Nz _ _ (Ny _ (Ny _ (Nx _ h)))
    · rw [a2, ← mul_assoc, ← mul_assoc]
      exact Nz _ _ (Ny _ (Nx _ h))
    · rw [b2, ← mul_assoc, ← mul_assoc]
      exact Nz _ _ (Nx _ (Ny _ h))
  rw [hN] at key
  exact key

private theorem table_inv_of_one {w : Braid3} (h : braidTable w = 1) : braidTable w⁻¹ = 1 := by
  have h1 := map_mul braidTable w⁻¹ w
  rw [inv_mul_cancel, map_one, h, mul_one] at h1
  exact h1.symm

private theorem table_twist_even (m : ℤ) : braidTable (fullTwist ^ (2 * m)) = 1 := by
  have h2 : braidTable (fullTwist ^ (2 : ℤ)) = 1 := by
    rw [zpow_ofNat, map_pow, table_twist]
    decide +kernel
  rw [zpow_mul]
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [zpow_natCast, map_pow, h2, one_pow]
  · rw [zpow_neg, zpow_natCast]
    exact table_inv_of_one (by rw [map_pow, h2, one_pow])

private theorem table_x : braidTable (crossA * crossB * crossA) = !![0, 1; -1, 0] := by
  rw [map_mul, map_mul, table_A, table_B]
  decide +kernel

private theorem table_y : braidTable (crossA * crossB) = !![0, 1; -1, 1] := by
  rw [map_mul, table_A, table_B]
  decide +kernel

private theorem table_y' : braidTable (crossA * crossB)⁻¹ = !![1, -1; 1, 0] := by
  have h1 := map_mul braidTable (crossA * crossB)⁻¹ (crossA * crossB)
  rw [inv_mul_cancel, map_one, table_y] at h1
  have h2 : (!![0, 1; -1, 1] : Matrix (Fin 2) (Fin 2) ℤ) * !![1, -1; 1, 0] = 1 := by decide +kernel
  calc braidTable (crossA * crossB)⁻¹
      = braidTable (crossA * crossB)⁻¹ * (!![0, 1; -1, 1] * !![1, -1; 1, 0]) := by rw [h2, mul_one]
    _ = !![1, -1; 1, 0] := by rw [← mul_assoc, ← h1, one_mul]

/-- **A braid of three strands leaves every charge unchanged exactly when it is an even number of full twists.** One
full twist turns every charge into its opposite, and a second one turns it back. A negative `t` stands for twists the
other way round. This is known mathematics. -/
theorem trivial_table_iff (w : Braid3) : braidTable w = 1 ↔ ∃ t : ℤ, w = fullTwist ^ (2 * t) := by
  constructor
  · intro h
    obtain ⟨k, s, v, t, hs, hv, ht, rfl⟩ := braid_normal w
    obtain ⟨hpos, hone⟩ := positive_table hv
    have h00 := hpos 0 0
    have h01 := hpos 0 1
    have h10 := hpos 1 0
    have h11 := hpos 1 1
    obtain ⟨V, hV⟩ : ∃ V, V = braidTable v := ⟨_, rfl⟩
    rw [← hV] at h00 h01 h10 h11 hone
    -- the sign of the full twists
    obtain ⟨e, he, hk⟩ : ∃ e : ℤ, (e = 1 ∧ Even k ∨ e = -1) ∧ braidTable (fullTwist ^ k) = !![e, 0; 0, e] := by
      obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
      · exact ⟨1, Or.inl ⟨rfl, even_two_mul m⟩, by rw [table_twist_even]; decide +kernel⟩
      · refine ⟨-1, Or.inr rfl, ?_⟩
        rw [zpow_add_one, map_mul, table_twist_even, table_twist]
        decide +kernel
    have h3 : (!![e, 0; 0, e] : Matrix (Fin 2) (Fin 2) ℤ) * braidTable s * V * braidTable t = 1 := by
      rw [← hk, hV, ← map_mul, ← map_mul, ← map_mul, h]
    have hVe : V = !![V 0 0, V 0 1; V 1 0, V 1 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    -- a table without entries below zero can undo none of the other parts
    have entries : ∀ a b c d : ℤ, (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ) = 1 → a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1 := by
      intro a b c d h
      rw [Matrix.one_fin_two] at h
      exact ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1, congrFun (congrFun h 1) 0,
        congrFun (congrFun h 1) 1⟩
    rw [hVe] at h3
    have hs' : braidTable s = !![1, 0; 0, 1] ∧ s = 1 ∨ braidTable s = !![0, 1; -1, 0] := by
      rcases hs with rfl | rfl
      · exact Or.inl ⟨by rw [map_one, Matrix.one_fin_two], rfl⟩
      · exact Or.inr table_x
    have ht' : braidTable t = !![1, 0; 0, 1] ∧ t = 1 ∨ braidTable t = !![0, 1; -1, 1] ∨
        braidTable t = !![1, -1; 1, 0] := by
      rcases ht with rfl | rfl | rfl
      · exact Or.inl ⟨by rw [map_one, Matrix.one_fin_two], rfl⟩
      · exact Or.inr (Or.inl table_y)
      · exact Or.inr (Or.inr table_y')
    have plain : V = 1 → e = 1 ∧ Even k ∨ e = -1 → e = 1 → s = 1 → t = 1 →
        ∃ m : ℤ, fullTwist ^ k * s * v * t = fullTwist ^ (2 * m) := by
      rintro h1 (⟨-, m, hm⟩ | h2) h3 rfl rfl
      · exact ⟨m, by rw [hone h1, hm, two_mul]; simp only [mul_one]⟩
      · omega
    rcases hs' with ⟨es, s1⟩ | es <;> rcases ht' with ⟨et, t1⟩ | et | et <;>
      rw [es, et, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two] at h3 <;>
      obtain ⟨e1, e2, e3, e4⟩ := entries _ _ _ _ h3 <;> rcases he with ⟨rfl, hk'⟩ | rfl <;>
      ring_nf at e1 e2 e3 e4 <;> first
        | omega
        | (refine plain ?_ (Or.inl ⟨rfl, hk'⟩) rfl s1 t1
           rw [hVe, Matrix.one_fin_two]
           rw [e1, e2, e3, e4])
  · rintro ⟨t, rfl⟩
    exact table_twist_even t

/-- The number of crossings of a braid. A reversed crossing counts as minus one. -/
def crossings (w : Braid3) : ℤ := Multiplicative.toAdd (braidCrossings w)

private theorem crossings_one : crossings 1 = 0 := by simp [crossings]

private theorem crossings_mul (v w : Braid3) : crossings (v * w) = crossings v + crossings w := by simp [crossings]

private theorem crossings_inv (w : Braid3) : crossings w⁻¹ = -crossings w := by simp [crossings]

private theorem crossings_zpow (w : Braid3) (k : ℤ) : crossings (w ^ k) = k * crossings w := by
  simp [crossings, map_zpow]

private theorem crossings_pow (w : Braid3) (k : ℕ) : crossings (w ^ k) = k * crossings w := by
  simp [crossings, map_pow]

private theorem crossings_A : crossings crossA = 1 := by
  rw [crossings, braidCrossings, braidLift_A]
  rfl

private theorem crossings_B : crossings crossB = 1 := by
  rw [crossings, braidCrossings, braidLift_B]
  rfl

/-- A full twist has six crossings: each of the three pairs of strands crosses twice. -/
private theorem crossings_fullTwist : crossings fullTwist = 6 := by
  rw [fullTwist, crossings_pow, crossings_mul, crossings_A, crossings_B]
  norm_num

/-- **A braid of three strands is fixed by what it does to the charges and by its number of crossings, a reversed
crossing counted as minus one.** The table alone leaves the number of double full twists open, and each of them adds
twelve crossings. This is known mathematics. -/
theorem same_braid_iff (v w : Braid3) : v = w ↔ braidTable v = braidTable w ∧ crossings v = crossings w := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    have h3 : braidTable (v * w⁻¹) = 1 := by
      rw [map_mul, h1, ← map_mul, mul_inv_cancel, map_one]
    obtain ⟨t, ht⟩ := (trivial_table_iff _).1 h3
    have h4 := congrArg crossings ht
    rw [crossings_mul, crossings_inv, h2, crossings_zpow, crossings_fullTwist] at h4
    have h5 : t = 0 := by omega
    rw [h5, mul_zero, zpow_zero] at ht
    exact mul_inv_eq_one.1 ht

/-- Every table of whole numbers with determinant one is the table of a braid. -/
private theorem table_onto (M : Matrix (Fin 2) (Fin 2) ℤ) (h : M.det = 1) : ∃ w, braidTable w = M := by
  obtain ⟨g, hg⟩ : ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, (g : Matrix (Fin 2) (Fin 2) ℤ) = M := ⟨⟨M, h⟩, rfl⟩
  have key : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∃ w, braidTable w = (g : Matrix (Fin 2) (Fin 2) ℤ) := by
    intro g
    have hmem : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
      rw [SpecialLinearGroup.SL2Z_generators]
      trivial
    induction hmem using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · refine ⟨crossA * crossB * crossA * fullTwist, ?_⟩
        rw [map_mul, table_x, table_twist, mul_neg, mul_one]
        decide +kernel
      · rw [Set.mem_singleton_iff.1 hx]
        exact ⟨crossA, by rw [table_A]; rfl⟩
    | one => exact ⟨1, by rw [map_one]; rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨v, hv⟩ := hx
      obtain ⟨w, hw⟩ := hy
      exact ⟨v * w, by rw [map_mul, hv, hw]; rfl⟩
    | inv x _ hx =>
      obtain ⟨v, hv⟩ := hx
      have h1 : braidTable v⁻¹ * braidTable v = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      have h2 : (x : Matrix (Fin 2) (Fin 2) ℤ) *
          ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
        congrArg (fun y : Matrix.SpecialLinearGroup (Fin 2) ℤ => (y : Matrix (Fin 2) (Fin 2) ℤ)) (mul_inv_cancel x)
      exact ⟨v⁻¹, by rw [← mul_one (braidTable v⁻¹), ← h2, ← mul_assoc, ← hv, h1, one_mul]⟩
  obtain ⟨w, hw⟩ := key g
  exact ⟨w, hw.trans hg⟩

private theorem table_A_pow (n : ℕ) : braidTable (crossA ^ n) = !![1, (n : ℤ); 0, 1] := by
  induction n with
  | zero =>
    rw [pow_zero, map_one, Matrix.one_fin_two]
    rfl
  | succ n ih =>
    rw [pow_succ, map_mul, ih, table_A, Matrix.mul_fin_two]
    push_cast
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- **To every charge belongs exactly one braid of three strands that acts as the piece does and has as many crossings,
counted with sign, as the piece has strength.** The strength of a piece with the charge `(p, q)` is the square of the
greatest common divisor of `p` and `q`. The second half says how the braid looks: it brings two strands next to each
other, lets them cross that often, and undoes the way there. A reversed crossing counts as minus one, so the crossings
on the way there and back cancel in the count. -/
theorem piece_is_one_braid (p q : ℤ) :
    (∃! w : Braid3, braidTable w = planeShear 1 p q ∧ crossings w = (Int.gcd p q : ℤ) ^ 2) ∧
      ∃ v : Braid3, braidTable (v * crossA ^ Int.gcd p q ^ 2 * v⁻¹) = planeShear 1 p q ∧
        crossings (v * crossA ^ Int.gcd p q ^ 2 * v⁻¹) = (Int.gcd p q : ℤ) ^ 2 := by
  have h2 : ∃ v : Braid3, braidTable (v * crossA ^ Int.gcd p q ^ 2 * v⁻¹) = planeShear 1 p q ∧
        crossings (v * crossA ^ Int.gcd p q ^ 2 * v⁻¹) = (Int.gcd p q : ℤ) ^ 2 := by
    obtain ⟨p', q', hc, hp, hq⟩ : ∃ p' q' : ℤ, IsCoprime p' q' ∧ p = p' * (Int.gcd p q : ℤ) ∧
        q = q' * (Int.gcd p q : ℤ) := by
      rcases Nat.eq_zero_or_pos (Int.gcd p q) with h0 | h0
      · obtain ⟨h1, h2⟩ := Int.gcd_eq_zero_iff.1 h0
        exact ⟨1, 0, isCoprime_one_left, by rw [h0, h1]; simp, by rw [h0, h2]; simp⟩
      · obtain ⟨p', q', h1, h2, h3⟩ := Int.exists_gcd_one h0
        exact ⟨p', q', Int.isCoprime_iff_gcd_eq_one.2 h1, h2, h3⟩
    generalize Int.gcd p q = g at hp hq ⊢
    obtain ⟨a, b, hab⟩ := hc
    obtain ⟨v, hv⟩ := table_onto !![p', -b; q', a] (by rw [Matrix.det_fin_two_of]; linarith)
    refine ⟨v, ?_, ?_⟩
    · have h1 : braidTable v * braidTable v⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      have h3 : planeShear 1 p q * braidTable v = braidTable (v * crossA ^ g ^ 2) := by
        rw [map_mul, table_A_pow, hv, hp, hq]
        unfold planeShear
        rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
        push_cast
        ext i j
        fin_cases i <;> fin_cases j <;> simp
        · ring
        · linear_combination ((g : ℤ) ^ 2 * p') * hab
        · ring
        · linear_combination ((g : ℤ) ^ 2 * q') * hab
      rw [map_mul, ← h3, mul_assoc, h1, mul_one]
    · rw [crossings_mul, crossings_mul, crossings_inv, crossings_pow, crossings_A]
      push_cast
      ring
  refine ⟨?_, h2⟩
  obtain ⟨v, h3, h4⟩ := h2
  exact ⟨_, ⟨h3, h4⟩, fun w hw => (same_braid_iff _ _).2 ⟨hw.1.trans h3.symm, hw.2.trans h4.symm⟩⟩

/-- The braid of a piece with the charge `(p, q)`: two strands are brought next to each other, cross once for every unit
of the strength, and the way there is undone (`piece_is_one_braid`). -/
noncomputable def pieceBraid (p q : ℤ) : Braid3 := Classical.choose (piece_is_one_braid p q).1.exists

private theorem pieceBraid_spec (p q : ℤ) :
    braidTable (pieceBraid p q) = planeShear 1 p q ∧ crossings (pieceBraid p q) = (Int.gcd p q : ℤ) ^ 2 :=
  Classical.choose_spec (piece_is_one_braid p q).1.exists

/-- The braid of a round trip: the braids of the pieces, one after the other, in the order of the list. -/
noncomputable def tripBraid {ι : Type*} (p q : ι → ℤ) (l : List ι) : Braid3 :=
  (l.map fun i => pieceBraid (p i) (q i)).prod

private theorem tripBraid_spec {ι : Type*} (p q : ι → ℤ) (l : List ι) : braidTable (tripBraid p q l) = roundTrip p q l ∧
    crossings (tripBraid p q l) = ((l.map fun i => Int.gcd (p i) (q i) ^ 2).sum : ℕ) := by
  induction l with
  | nil => exact ⟨map_one _, crossings_one⟩
  | cons i l ih =>
    have e : tripBraid p q (i :: l) = pieceBraid (p i) (q i) * tripBraid p q l := by
      rw [tripBraid, List.map_cons, List.prod_cons, tripBraid]
    obtain ⟨h1, h2⟩ := pieceBraid_spec (p i) (q i)
    constructor
    · rw [e, map_mul, h1, ih.1, roundTrip]
    · rw [e, crossings_mul, h2, ih.2, List.map_cons, List.sum_cons]
      push_cast
      ring

/-- **A round trip closes up exactly just when its three strands make an even number of full twists.** Draw every piece
of the list as its braid (`pieceBraid`) and put the braids one after the other, in the order of the list. This holds for
any number of pieces with any charges. -/
theorem closing_is_full_twists {ι : Type*} (p q : ι → ℤ) (l : List ι) :
    roundTrip p q l = 1 ↔ ∃ t : ℤ, tripBraid p q l = fullTwist ^ (2 * t) := by
  rw [← (tripBraid_spec p q l).1, trivial_table_iff]

/-- What becomes of the three strands of a braid. The part `right` gives for each place at the end the place where its
strand started. The part `left` gives for each starting place how often the two other strands cross each other, counted
with sign. -/
def strandRecord : Braid3 →* (Fin 3 → Multiplicative ℤ) ⋊[mulAutArrow] Equiv.Perm (Fin 3) :=
  braidLift ⟨Pi.mulSingle 2 (Multiplicative.ofAdd 1), Equiv.swap 0 1⟩
    ⟨Pi.mulSingle 0 (Multiplicative.ofAdd 1), Equiv.swap 1 2⟩
    (SemidirectProduct.ext (by decide +kernel) (by decide +kernel))

/-- The place from which the strand comes that ends at the place `i`. -/
def startOf (w : Braid3) (i : Fin 3) : Fin 3 := (strandRecord w).right i

/-- How often the two strands that do not start at the place `i` cross each other, counted with sign. -/
def pairCrossings (w : Braid3) (i : Fin 3) : ℤ := Multiplicative.toAdd ((strandRecord w).left i)

private theorem record_twist : strandRecord fullTwist = ⟨fun _ => Multiplicative.ofAdd 2, 1⟩ := by
  rw [fullTwist, map_pow, map_mul, strandRecord, braidLift_A, braidLift_B]
  exact SemidirectProduct.ext (by decide +kernel) (by decide +kernel)

private theorem record_twists (n : ℕ) :
    strandRecord (fullTwist ^ n) = ⟨fun _ => Multiplicative.ofAdd (2 * (n : ℤ)), 1⟩ := by
  induction n with
  | zero =>
    rw [pow_zero, map_one]
    rfl
  | succ n ih =>
    rw [pow_succ, map_mul, ih, record_twist]
    refine SemidirectProduct.ext ?_ ?_
    · rw [SemidirectProduct.mul_left, map_one, MulAut.one_apply]
      funext i
      rw [Pi.mul_apply, ← ofAdd_add]
      push_cast
      ring_nf
    · rw [SemidirectProduct.mul_right, mul_one]

/-- **If the pieces close up exactly, joining the ends of the three strands gives three loops, and every two of them are
wound round each other equally often.** There is a number `t` of full turns so that the strengths of the pieces add up
to `12 * t` and the braid of the round trip is `2 * t` full twists. Every strand then ends at the place where it
started, so each closes to a loop of its own, and every two strands cross `4 * t` times, a reversed crossing counted as
minus one. Two crossings in the same sense wind one loop once round the other, so every two loops are wound round each
other `2 * t` times. -/
theorem closing_loops_wind_evenly {ι : Type*} {p q : ι → ℤ} {l : List ι} (h : roundTrip p q l = 1) :
    ∃ t : ℕ, (l.map fun i => Int.gcd (p i) (q i) ^ 2).sum = 12 * t ∧ tripBraid p q l = fullTwist ^ (2 * t) ∧
      (∀ i, startOf (tripBraid p q l) i = i) ∧ ∀ i, pairCrossings (tripBraid p q l) i = 4 * t := by
  obtain ⟨t, ht⟩ := (closing_is_full_twists p q l).1 h
  have h1 := (tripBraid_spec p q l).2
  rw [ht, crossings_zpow, crossings_fullTwist] at h1
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
  have e : fullTwist ^ (2 * (n : ℤ)) = fullTwist ^ (2 * n) := by
    rw [← zpow_natCast]
    push_cast
    rfl
  rw [e] at ht
  refine ⟨n, by omega, ht, fun i => ?_, fun i => ?_⟩
  · rw [ht, startOf, record_twists]
    rfl
  · rw [ht, pairCrossings, record_twists]
    simp only [toAdd_ofAdd]
    push_cast
    ring

private theorem table_A' : braidTable crossA⁻¹ = !![1, -1; 0, 1] := by
  simp only [braidTable, MonoidHom.comp_apply, map_inv, braidLift_A, Units.coeHom_apply]
  change planeShear (-1) 1 0 = _
  decide +kernel

/-- The six ways to permute three strands as tables with entries modulo two. -/
private def placeTable (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  !![if σ 2 = 0 then 0 else 1, if σ 0 = 0 then 0 else 1; if σ 2 = 2 then 0 else 1, if σ 0 = 2 then 0 else 1]

private theorem record_A : strandRecord crossA = ⟨Pi.mulSingle 2 (Multiplicative.ofAdd 1), Equiv.swap 0 1⟩ :=
  braidLift_A _

private theorem record_B : strandRecord crossB = ⟨Pi.mulSingle 0 (Multiplicative.ofAdd 1), Equiv.swap 1 2⟩ :=
  braidLift_B _

/-- Where the strands end depends only on what the braid does to the charges modulo two. -/
private theorem places_mod_two (w : Braid3) :
    (braidTable w).map (Int.castRingHom (ZMod 2)) = placeTable (strandRecord w).right := by
  have hmul : ∀ σ τ : Equiv.Perm (Fin 3), placeTable (σ * τ) = placeTable σ * placeTable τ := by decide +kernel
  have step : ∀ v w : Braid3, (braidTable v).map (Int.castRingHom (ZMod 2)) = placeTable (strandRecord v).right →
      (braidTable w).map (Int.castRingHom (ZMod 2)) = placeTable (strandRecord w).right →
        (braidTable (v * w)).map (Int.castRingHom (ZMod 2)) = placeTable (strandRecord (v * w)).right := by
    intro v w hv hw
    rw [map_mul, map_mul, Matrix.map_mul, hv, hw, SemidirectProduct.mul_right, hmul]
  refine braid_induction ?_ (fun w h => step w _ h ?_) (fun w h => step w _ h ?_) (fun w h => step w _ h ?_)
    (fun w h => step w _ h ?_) w
  · rw [map_one, map_one, SemidirectProduct.one_right]
    decide +kernel
  · rw [table_A, record_A]
    decide +kernel
  · rw [table_B, record_B]
    decide +kernel
  · rw [table_A', map_inv, record_A, SemidirectProduct.inv_right]
    decide +kernel
  · rw [table_B', map_inv, record_B, SemidirectProduct.inv_right]
    decide +kernel

/-- The shear of strength one along a charge, modulo two. -/
private def shearModTwo (a b : ZMod 2) : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1 - a * b, a ^ 2; -(b ^ 2), 1 + a * b]

private theorem planeShear_mod_two (p q : ℤ) :
    (planeShear 1 p q).map (Int.castRingHom (ZMod 2)) = shearModTwo (p : ZMod 2) (q : ZMod 2) := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [planeShear, shearModTwo]
  · simp [planeShear, shearModTwo]
  · simp [planeShear, shearModTwo]
    exact (ZMod.neg_eq_self_mod_two _).symm
  · simp [planeShear, shearModTwo]

/-- If a round trip leaves every charge unchanged modulo two, every strand ends at the place where it started. -/
private theorem places_back {ι : Type*} {p q : ι → ℤ} {l : List ι}
    (h : (roundTrip p q l).map (Int.castRingHom (ZMod 2)) = 1) (i : Fin 3) : startOf (tripBraid p q l) i = i := by
  have h1 := places_mod_two (tripBraid p q l)
  rw [(tripBraid_spec _ _ _).1, h] at h1
  have h4 : ∀ σ : Equiv.Perm (Fin 3), 1 = placeTable σ → ∀ i, σ i = i := by decide +kernel
  exact h4 _ h1 i

private theorem pieceBraid_eq {p q : ℤ} {w : Braid3} (h1 : braidTable w = planeShear 1 p q)
    (h2 : crossings w = (Int.gcd p q : ℤ) ^ 2) : pieceBraid p q = w :=
  (same_braid_iff _ _).2 ⟨(pieceBraid_spec p q).1.trans h1.symm, (pieceBraid_spec p q).2.trans h2.symm⟩

/-- With an odd number of families every strand of the round trip of the four stacks ends at the place where it
started. -/
private theorem odd_places {u : ℤ} (hu : Odd u) {p q : Fin 4 → ℤ}
    (h : CarriesFamilies u p q ![3, 2, 1, 1] 0 1 2 3) (i : Fin 3) : startOf (tripBraid p q [0, 1, 2, 3]) i = i := by
  obtain ⟨-, -, h1, h2, h3, h4, h5, -⟩ := h
  have hu2 : (u : ZMod 2) = 1 := by
    obtain ⟨k, rfl⟩ := hu
    have h7 : ((2 : ℤ) : ZMod 2) = 0 := by decide +kernel
    rw [Int.cast_add, Int.cast_mul, h7, zero_mul, zero_add, Int.cast_one]
  have key : ∀ a a' b b' : ZMod 2, a * b' - a' * b = 1 → ∀ c c' : ZMod 2, c * a' - c' * a = 1 → b * c' - b' * c = 1 →
      ∀ d d' : ZMod 2, d * a' - d' * a = 1 → b * d' - b' * d = 0 →
        shearModTwo a a' * (shearModTwo b b' * (shearModTwo c c' * (shearModTwo d d' * 1))) = 1 := by decide +kernel
  have h8 : (roundTrip p q [0, 1, 2, 3]).map (Int.castRingHom (ZMod 2)) = 1 := by
    rw [roundTrip, roundTrip, roundTrip, roundTrip, roundTrip, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
      Matrix.map_mul, planeShear_mod_two, planeShear_mod_two, planeShear_mod_two, planeShear_mod_two,
      Matrix.map_one _ (map_zero _) (map_one _)]
    have two : ((2 : ℤ) : ZMod 2) = 0 := by decide +kernel
    refine key _ _ _ _ ?_ _ _ ?_ ?_ _ _ ?_ ?_
    · rw [← hu2, ← h1]
      push_cast
      ring
    · rw [← hu2, ← h2]
      push_cast
      ring
    · rw [← hu2, ← h4]
      push_cast
      ring
    · rw [← hu2, ← h3]
      push_cast
      ring
    · have h9 := congrArg (Int.cast : ℤ → ZMod 2) h5
      rw [Int.cast_mul 2 u, two, zero_mul] at h9
      rw [← h9]
      push_cast
      ring
  exact places_back h8 i

/-- **Four stacks that carry an odd number of families, taken in the order of `CarriesFamilies`, always give three
loops, while an even number need not.** For an odd number of families every strand of the round trip ends at the
place where it started, whatever the charges are. So the number of loops does not tell one family from three. For two
families there are charges, `(2, 0)`, `(0, 1)`, `(-2, -1)` and `(-4, -1)`, with which not every strand comes back to
its place. -/
theorem odd_families_give_three_loops :
    (∀ (u : ℤ) (p q : Fin 4 → ℤ), Odd u → CarriesFamilies u p q ![3, 2, 1, 1] 0 1 2 3 →
      ∀ i, startOf (tripBraid p q [0, 1, 2, 3]) i = i) ∧
    CarriesFamilies 2 ![2, 0, -2, -4] ![0, 1, -1, -1] ![3, 2, 1, 1] (0 : Fin 4) 1 2 3 ∧
      ∃ i, startOf (tripBraid ![2, 0, -2, -4] ![0, 1, -1, -1] [(0 : Fin 4), 1, 2, 3]) i ≠ i := by
  refine ⟨fun u p q hu h i => odd_places hu h i, ⟨by decide, ⟨rfl, rfl, rfl, rfl⟩, by decide +kernel⟩, ?_⟩
  by_contra h1
  push Not at h1
  have h2 := places_mod_two (tripBraid ![2, 0, -2, -4] ![0, 1, -1, -1] [(0 : Fin 4), 1, 2, 3])
  have h3 : (strandRecord (tripBraid ![2, 0, -2, -4] ![0, 1, -1, -1] [(0 : Fin 4), 1, 2, 3])).right = 1 :=
    Equiv.ext h1
  rw [(tripBraid_spec _ _ _).1, h3] at h2
  have h4 := congrFun (congrFun h2 1) 0
  revert h4
  decide +kernel

/-- **On four stacks with the charges `(1, 0)`, `(0, u)`, `(-1, -u)` and `(-2, -u)`, which carry `u` families, every `u`
gives three loops, but of one, two and three families only three winds them evenly.** The stacks are taken in this
order. Whatever `u` is, every strand ends where it started, so joining the ends gives three loops. Counted with sign,
the three pairs of strands cross 2, 2 and 0 times for one family, 2, 6 and 2 times for two families, and 4, 4 and 4
times for three, so the loops are wound round each other 1, 1 and 0 times, 1, 3 and 1 times, and 2, 2 and 2 times. -/
theorem loops_of_few_families :
    (∀ u : ℤ, CarriesFamilies u ![1, 0, -1, -2] ![0, u, -u, -u] ![3, 2, 1, 1] 0 1 2 3 ∧
      ∀ i, startOf (tripBraid ![1, 0, -1, -2] ![0, u, -u, -u] [0, 1, 2, 3]) i = i) ∧
    (∀ i, pairCrossings (tripBraid ![1, 0, -1, -2] ![0, 1, -1, -1] [0, 1, 2, 3]) i = ![2, 2, 0] i) ∧
    (∀ i, pairCrossings (tripBraid ![1, 0, -1, -2] ![0, 2, -2, -2] [0, 1, 2, 3]) i = ![2, 6, 2] i) ∧
    ∀ i, pairCrossings (tripBraid ![1, 0, -1, -2] ![0, 3, -3, -3] [0, 1, 2, 3]) i = ![4, 4, 4] i := by
  have a0 : pieceBraid 1 0 = crossA := pieceBraid_eq (by rw [table_A]; decide +kernel)
    (by rw [crossings_A]; decide +kernel)
  have b1 : pieceBraid 0 1 = crossB := pieceBraid_eq (by rw [table_B]; decide +kernel)
    (by rw [crossings_B]; decide +kernel)
  have b2 : pieceBraid 0 2 = crossB ^ 4 := pieceBraid_eq (by rw [map_pow, table_B]; decide +kernel)
    (by rw [crossings_pow, crossings_B]; decide +kernel)
  have b3 : pieceBraid 0 3 = crossB ^ 9 := pieceBraid_eq (by rw [map_pow, table_B]; decide +kernel)
    (by rw [crossings_pow, crossings_B]; decide +kernel)
  have c1 : pieceBraid (-1) (-1) = crossB⁻¹ * crossA * crossB := pieceBraid_eq
    (by rw [map_mul, map_mul, table_B', table_A, table_B]; decide +kernel)
    (by rw [crossings_mul, crossings_mul, crossings_inv, crossings_A, crossings_B]; decide +kernel)
  have c2 : pieceBraid (-1) (-2) = crossB⁻¹ ^ 2 * crossA * crossB ^ 2 := pieceBraid_eq
    (by rw [map_mul, map_mul, map_pow, map_pow, table_B', table_A, table_B]; decide +kernel)
    (by rw [crossings_mul, crossings_mul, crossings_pow, crossings_pow, crossings_inv, crossings_A, crossings_B]
        decide +kernel)
  have c3 : pieceBraid (-1) (-3) = crossB⁻¹ ^ 3 * crossA * crossB ^ 3 := pieceBraid_eq
    (by rw [map_mul, map_mul, map_pow, map_pow, table_B', table_A, table_B]; decide +kernel)
    (by rw [crossings_mul, crossings_mul, crossings_pow, crossings_pow, crossings_inv, crossings_A, crossings_B]
        decide +kernel)
  have d1 : pieceBraid (-2) (-1) = crossA * crossB⁻¹ * crossA * crossB * crossA⁻¹ := pieceBraid_eq
    (by rw [map_mul, map_mul, map_mul, map_mul, table_B', table_A, table_B, table_A']; decide +kernel)
    (by simp only [crossings_mul, crossings_inv, crossings_A, crossings_B]; decide +kernel)
  have d2 : pieceBraid (-2) (-2) = crossB⁻¹ * crossA ^ 4 * crossB := pieceBraid_eq
    (by rw [map_mul, map_mul, map_pow, table_B', table_A, table_B]; decide +kernel)
    (by simp only [crossings_mul, crossings_inv, crossings_pow, crossings_A, crossings_B]; decide +kernel)
  have d3 : pieceBraid (-2) (-3) = crossB⁻¹ * crossA * crossB⁻¹ * crossA * crossB * crossA⁻¹ * crossB := pieceBraid_eq
    (by rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, table_B', table_A, table_B, table_A']; decide +kernel)
    (by simp only [crossings_mul, crossings_inv, crossings_A, crossings_B]; decide +kernel)
  have e1 : tripBraid ![1, 0, -1, -2] ![0, 1, -1, -1] [0, 1, 2, 3] = pieceBraid 1 0 * (pieceBraid 0 1 *
      (pieceBraid (-1) (-1) * (pieceBraid (-2) (-1) * 1))) := rfl
  have e2 : tripBraid ![1, 0, -1, -2] ![0, 2, -2, -2] [0, 1, 2, 3] = pieceBraid 1 0 * (pieceBraid 0 2 *
      (pieceBraid (-1) (-2) * (pieceBraid (-2) (-2) * 1))) := rfl
  have e3 : tripBraid ![1, 0, -1, -2] ![0, 3, -3, -3] [0, 1, 2, 3] = pieceBraid 1 0 * (pieceBraid 0 3 *
      (pieceBraid (-1) (-3) * (pieceBraid (-2) (-3) * 1))) := rfl
  refine ⟨fun u => ⟨⟨by decide, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · simp
    refine ⟨?_, ?_⟩ <;> ring
  · -- modulo two the round trip leaves every charge unchanged, for even and for odd `u`
    have h2 : (roundTrip ![1, 0, -1, -2] ![0, u, -u, -u] [0, 1, 2, 3]).map (Int.castRingHom (ZMod 2)) = 1 := by
      have h3 : ∀ x : ZMod 2, shearModTwo 1 0 * (shearModTwo 0 x * (shearModTwo (-1) (-x) *
          (shearModTwo (-2) (-x) * 1))) = 1 := by decide +kernel
      calc (roundTrip ![1, 0, -1, -2] ![0, u, -u, -u] [0, 1, 2, 3]).map (Int.castRingHom (ZMod 2))
          = shearModTwo ((1 : ℤ) : ZMod 2) ((0 : ℤ) : ZMod 2) * (shearModTwo ((0 : ℤ) : ZMod 2) (u : ZMod 2) *
              (shearModTwo ((-1 : ℤ) : ZMod 2) ((-u : ℤ) : ZMod 2) *
                (shearModTwo ((-2 : ℤ) : ZMod 2) ((-u : ℤ) : ZMod 2) * 1))) := by
            rw [roundTrip, roundTrip, roundTrip, roundTrip, roundTrip, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
              Matrix.map_mul, planeShear_mod_two, planeShear_mod_two, planeShear_mod_two, planeShear_mod_two,
              Matrix.map_one _ (map_zero _) (map_one _)]
            rfl
        _ = 1 := by
            push_cast
            exact h3 u
    exact places_back h2
  · rw [e1, a0, b1, c1, d1]
    simp only [pairCrossings, map_mul, map_inv, map_one, record_A, record_B]
    decide +kernel
  · rw [e2, a0, b2, c2, d2]
    simp only [pairCrossings, map_mul, map_inv, map_pow, map_one, record_A, record_B]
    decide +kernel
  · rw [e3, a0, b3, c3, d3]
    simp only [pairCrossings, map_mul, map_inv, map_pow, map_one, record_A, record_B]
    decide +kernel

end Strands

/-! ### Three colours, if there is light and charged matter can be heavy -/

section ThreeColours

/-- **What the visible places see.** The matter on a number of places is given by whole numbers `c k`: how many kinds
of matter live on the sets of `k` places, one state for each set (the antisymmetric power `Λᵏ`), left-handed ones minus
right-handed ones. Leave `r` of the places out of sight. Then a set of `e` visible places is met `c (e + |S|)` times for
every set `S` of hidden places, together `netSets c r e` times. -/
def netSets (c : ℕ → ℤ) (r e : ℕ) : ℤ := ∑ S : Finset (Fin r), c (e + S.card)

/-- **The net number of families.** Of `5 + r` places look at five. There the sets of two are the `10` of `SU(5)` and
the sets of three its mirror image, so pairs minus triples counts the families minus the mirror families. When the cubic
anomaly cancels, the other half of a family, the `5̄`, comes in the same number (`families_complete`). -/
def netFamilies (c : ℕ → ℤ) (r : ℕ) : ℤ := netSets c r 2 - netSets c r 3

/-- **What light and a strong force see.** The strong force acts on the first `p` places, and each of these has the
charge `a` of light. The other `q` places do not feel the strong force and have the charges `b i`. A set of places with
`j` coloured ones, and with the set `S` of the others, belongs to a multiplet `Λʲ` of `SU(p)` with the charge
`j a + ∑_{i ∈ S} b i`. This is the net number of such multiplets with the charge `m`. -/
def netContent {q : ℕ} (c : ℕ → ℤ) (a : ℤ) (b : Fin q → ℤ) (j : ℕ) (m : ℤ) : ℤ :=
  ∑ S : Finset (Fin q), if (j : ℤ) * a + ∑ i ∈ S, b i = m then c (j + S.card) else 0

/-- **The condition that everything coloured or charged can be heavy.** A particle can get a mass without breaking a
force only together with a partner of the opposite charges. The partner of `Λʲ` of `SU(p)` with the charge `m` is
`Λᵖ⁻ʲ` with the charge `−m`; `Λ⁰` and `Λᵖ` both have no colour and are counted together. The condition says that the net
numbers of the two agree for every colour type and every charge, so that nothing coloured or charged is left without a
partner. -/
def MirrorPairs {q : ℕ} (c : ℕ → ℤ) (p : ℕ) (a : ℤ) (b : Fin q → ℤ) : Prop :=
  (∀ j, 0 < j → j < p → ∀ m, netContent c a b j m = netContent c a b (p - j) (-m)) ∧
    ∀ m, netContent c a b 0 m + netContent c a b p m = netContent c a b 0 (-m) + netContent c a b p (-m)

/-- Repeated sums of neighbours: `stepSum c r e` is the sum of the numbers `(r choose k) * c (e + k)`. -/
private def stepSum (c : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, e => c e
  | r + 1, e => stepSum c r e + stepSum c r (e + 1)

private theorem stepSum_zero (c : ℕ → ℤ) (e : ℕ) : stepSum c 0 e = c e := rfl

private theorem stepSum_succ (c : ℕ → ℤ) (r e : ℕ) :
    stepSum c (r + 1) e = stepSum c r e + stepSum c r (e + 1) := rfl

private theorem stepSum_add_two (c : ℕ → ℤ) (r e : ℕ) :
    stepSum c (r + 2) e =
      stepSum c r e + stepSum c r (e + 1) + (stepSum c r (e + 1) + stepSum c r (e + 2)) := rfl

private theorem stepSum_stepSum (c : ℕ → ℤ) (m n : ℕ) :
    ∀ e, stepSum (stepSum c m) n e = stepSum c (n + m) e := by
  rw [Nat.add_comm n m]
  induction n with
  | zero =>
    intro e
    rw [Nat.add_zero, stepSum_zero]
  | succ n ih =>
    intro e
    rw [← Nat.add_assoc m n 1, stepSum_succ, stepSum_succ, ih, ih]

/-- A sequence whose sums of neighbours are `c`. -/
private def unStep (c : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => c k - unStep c k

private theorem stepSum_unStep (c : ℕ → ℤ) : stepSum (unStep c) 1 = c := by
  funext k
  change unStep c k + (c k - unStep c k) = c k
  ring

/-- Every sequence is a sequence of threefold sums of neighbours. -/
private theorem exists_stepSum_three (c : ℕ → ℤ) : ∃ c₀, c = stepSum c₀ 3 := by
  have h : ∀ (d : ℕ → ℤ) (n e : ℕ), stepSum (unStep d) (n + 1) e = stepSum d n e := fun d n e => by
    rw [← stepSum_stepSum (unStep d) 1 n e, stepSum_unStep]
  refine ⟨unStep (unStep (unStep c)), funext fun e => ?_⟩
  exact ((h (unStep (unStep c)) 2 e).trans ((h (unStep c) 1 e).trans (h c 0 e))).symm

/-- If `F x = F y` for all `x ≥ e` and `y ≥ e'` with `x + y = e + e' + n`, the repeated sums from `e` and from `e'`
agree. -/
private theorem stepSum_reflect (F : ℕ → ℤ) (n : ℕ) : ∀ e e' : ℕ,
    (∀ x y, x + y = e + e' + n → e ≤ x → e' ≤ y → F x = F y) → stepSum F n e = stepSum F n e' := by
  induction n with
  | zero => exact fun e e' h => h e e' rfl le_rfl le_rfl
  | succ n ih =>
    intro e e' h
    have h1 : stepSum F n e = stepSum F n (e' + 1) :=
      ih e (e' + 1) fun x y hxy hx hy => h x y (by omega) hx (by omega)
    have h2 : stepSum F n (e + 1) = stepSum F n e' :=
      ih (e + 1) e' fun x y hxy hx hy => h x y (by omega) (by omega) hy
    rw [stepSum_succ, stepSum_succ, h1, h2]
    exact add_comm _ _

/-- A weighted total over the subsets of `U`: the set `S` counts `c (e + |S|)` times, with the value of `P` at the
charge `s + ∑_{i ∈ S} b i`. -/
private def setTotal {ι : Type*} (c : ℕ → ℤ) (b : ι → ℤ) (P : ℤ → ℤ) (U : Finset ι) (e : ℕ) (s : ℤ) : ℤ :=
  ∑ S ∈ U.powerset, c (e + S.card) * P (s + ∑ i ∈ S, b i)

private theorem setTotal_empty {ι : Type*} (c : ℕ → ℤ) (b : ι → ℤ) (P : ℤ → ℤ) (e : ℕ) (s : ℤ) :
    setTotal c b P ∅ e s = c e * P s := by
  rw [setTotal, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, Finset.sum_empty, add_zero, add_zero]

/-- A new place `u`: the sets without it, and the sets with it. -/
private theorem setTotal_insert {ι : Type*} [DecidableEq ι] (c : ℕ → ℤ) (b : ι → ℤ) (P : ℤ → ℤ) {U : Finset ι} {u : ι}
    (hu : u ∉ U) (e : ℕ) (s : ℤ) :
    setTotal c b P (insert u U) e s = setTotal c b P U e s + setTotal c b P U (e + 1) (s + b u) := by
  have h1 : ∑ S ∈ U.powerset, c (e + (insert u S).card) * P (s + ∑ i ∈ insert u S, b i) =
      ∑ S ∈ U.powerset, c (e + 1 + S.card) * P (s + b u + ∑ i ∈ S, b i) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    have hS' : u ∉ S := fun h => hu (Finset.mem_powerset.1 hS h)
    have h2 : e + (S.card + 1) = e + 1 + S.card := by omega
    rw [Finset.card_insert_of_notMem hS', Finset.sum_insert hS', h2, add_assoc s (b u)]
  rw [setTotal, Finset.sum_powerset_insert hu, h1, setTotal, setTotal]

/-- The number of sets. -/
private theorem setTotal_const {ι : Type*} [DecidableEq ι] (c : ℕ → ℤ) (b : ι → ℤ) (U : Finset ι) :
    ∀ e s, setTotal c b (fun _ => 1) U e s = stepSum c U.card e := by
  induction U using Finset.induction_on with
  | empty =>
    intro e s
    rw [setTotal_empty, mul_one, Finset.card_empty, stepSum_zero]
  | insert u U hu ih =>
    intro e s
    rw [setTotal_insert _ _ _ hu, ih, ih, Finset.card_insert_of_notMem hu, stepSum_succ]

/-- The sum of the charges. -/
private theorem setTotal_id {ι : Type*} [DecidableEq ι] (c₀ : ℕ → ℤ) (b : ι → ℤ) (U : Finset ι) :
    ∀ e s, setTotal (stepSum c₀ 3) b (fun x => x) U e s =
      s * stepSum c₀ (U.card + 3) e + (∑ i ∈ U, b i) * stepSum c₀ (U.card + 2) (e + 1) := by
  induction U using Finset.induction_on with
  | empty =>
    intro e s
    rw [setTotal_empty, Finset.sum_empty, Finset.card_empty, Nat.zero_add]
    ring
  | insert u U hu ih =>
    intro e s
    have h1 : stepSum c₀ (U.card + 1 + 3) e = stepSum c₀ (U.card + 3) e + stepSum c₀ (U.card + 3) (e + 1) :=
      stepSum_succ c₀ (U.card + 3) e
    have h2 : stepSum c₀ (U.card + 1 + 2) (e + 1) = stepSum c₀ (U.card + 3) (e + 1) := rfl
    have h3 : stepSum c₀ (U.card + 3) (e + 1) =
        stepSum c₀ (U.card + 2) (e + 1) + stepSum c₀ (U.card + 2) (e + 1 + 1) :=
      stepSum_succ c₀ (U.card + 2) (e + 1)
    rw [setTotal_insert _ _ _ hu, ih, ih, Finset.card_insert_of_notMem hu, Finset.sum_insert hu]
    linear_combination (-s) * h1 - (b u + ∑ i ∈ U, b i) * h2 - (∑ i ∈ U, b i) * h3

/-- The sum of the squares of the charges. -/
private theorem setTotal_sq {ι : Type*} [DecidableEq ι] (c₀ : ℕ → ℤ) (b : ι → ℤ) (U : Finset ι) :
    ∀ e s, setTotal (stepSum c₀ 3) b (fun x => x ^ 2) U e s =
      s ^ 2 * stepSum c₀ (U.card + 3) e +
        (2 * s * ∑ i ∈ U, b i + ∑ i ∈ U, b i ^ 2) * stepSum c₀ (U.card + 2) (e + 1) +
        ((∑ i ∈ U, b i) ^ 2 - ∑ i ∈ U, b i ^ 2) * stepSum c₀ (U.card + 1) (e + 1 + 1) := by
  induction U using Finset.induction_on with
  | empty =>
    intro e s
    rw [setTotal_empty, Finset.sum_empty, Finset.sum_empty, Finset.card_empty, Nat.zero_add]
    ring
  | insert u U hu ih =>
    intro e s
    have h1 : stepSum c₀ (U.card + 1 + 3) e = stepSum c₀ (U.card + 3) e + stepSum c₀ (U.card + 3) (e + 1) :=
      stepSum_succ c₀ (U.card + 3) e
    have h2 : stepSum c₀ (U.card + 1 + 2) (e + 1) = stepSum c₀ (U.card + 3) (e + 1) := rfl
    have h3 : stepSum c₀ (U.card + 3) (e + 1) =
        stepSum c₀ (U.card + 2) (e + 1) + stepSum c₀ (U.card + 2) (e + 1 + 1) :=
      stepSum_succ c₀ (U.card + 2) (e + 1)
    have h4 : stepSum c₀ (U.card + 1 + 1) (e + 1 + 1) = stepSum c₀ (U.card + 2) (e + 1 + 1) := rfl
    have h5 : stepSum c₀ (U.card + 2) (e + 1 + 1) =
        stepSum c₀ (U.card + 1) (e + 1 + 1) + stepSum c₀ (U.card + 1) (e + 1 + 1 + 1) :=
      stepSum_succ c₀ (U.card + 1) (e + 1 + 1)
    rw [setTotal_insert _ _ _ hu, ih, ih, Finset.card_insert_of_notMem hu, Finset.sum_insert hu, Finset.sum_insert hu]
    linear_combination (-s ^ 2) * h1 - (2 * s * (b u + ∑ i ∈ U, b i) + (b u ^ 2 + ∑ i ∈ U, b i ^ 2)) * h2 -
      ((b u + ∑ i ∈ U, b i) ^ 2 - (b u ^ 2 + ∑ i ∈ U, b i ^ 2)) * h4 -
      (2 * s * ∑ i ∈ U, b i + ∑ i ∈ U, b i ^ 2) * h3 - ((∑ i ∈ U, b i) ^ 2 - ∑ i ∈ U, b i ^ 2) * h5

/-- The sum of the cubes of the charges. -/
private theorem setTotal_cube {ι : Type*} [DecidableEq ι] (c₀ : ℕ → ℤ) (b : ι → ℤ) (U : Finset ι) :
    ∀ e s, setTotal (stepSum c₀ 3) b (fun x => x ^ 3) U e s =
      s ^ 3 * stepSum c₀ (U.card + 3) e +
        (3 * s ^ 2 * ∑ i ∈ U, b i + 3 * s * ∑ i ∈ U, b i ^ 2 + ∑ i ∈ U, b i ^ 3) *
          stepSum c₀ (U.card + 2) (e + 1) +
        (3 * s * ((∑ i ∈ U, b i) ^ 2 - ∑ i ∈ U, b i ^ 2) +
          3 * ((∑ i ∈ U, b i) * ∑ i ∈ U, b i ^ 2 - ∑ i ∈ U, b i ^ 3)) * stepSum c₀ (U.card + 1) (e + 1 + 1) +
        ((∑ i ∈ U, b i) ^ 3 - 3 * (∑ i ∈ U, b i) * ∑ i ∈ U, b i ^ 2 + 2 * ∑ i ∈ U, b i ^ 3) *
          stepSum c₀ U.card (e + 1 + 1 + 1) := by
  induction U using Finset.induction_on with
  | empty =>
    intro e s
    rw [setTotal_empty, Finset.sum_empty, Finset.sum_empty, Finset.sum_empty, Finset.card_empty, Nat.zero_add]
    ring
  | insert u U hu ih =>
    intro e s
    have h1 : stepSum c₀ (U.card + 1 + 3) e = stepSum c₀ (U.card + 3) e + stepSum c₀ (U.card + 3) (e + 1) :=
      stepSum_succ c₀ (U.card + 3) e
    have h2 : stepSum c₀ (U.card + 1 + 2) (e + 1) = stepSum c₀ (U.card + 3) (e + 1) := rfl
    have h3 : stepSum c₀ (U.card + 3) (e + 1) =
        stepSum c₀ (U.card + 2) (e + 1) + stepSum c₀ (U.card + 2) (e + 1 + 1) :=
      stepSum_succ c₀ (U.card + 2) (e + 1)
    have h4 : stepSum c₀ (U.card + 1 + 1) (e + 1 + 1) = stepSum c₀ (U.card + 2) (e + 1 + 1) := rfl
    have h5 : stepSum c₀ (U.card + 2) (e + 1 + 1) =
        stepSum c₀ (U.card + 1) (e + 1 + 1) + stepSum c₀ (U.card + 1) (e + 1 + 1 + 1) :=
      stepSum_succ c₀ (U.card + 1) (e + 1 + 1)
    have h7 : stepSum c₀ (U.card + 1) (e + 1 + 1 + 1) =
        stepSum c₀ U.card (e + 1 + 1 + 1) + stepSum c₀ U.card (e + 1 + 1 + 1 + 1) :=
      stepSum_succ c₀ U.card (e + 1 + 1 + 1)
    rw [setTotal_insert _ _ _ hu, ih, ih, Finset.card_insert_of_notMem hu, Finset.sum_insert hu, Finset.sum_insert hu,
      Finset.sum_insert hu]
    linear_combination (-s ^ 3) * h1 -
      (3 * s ^ 2 * (b u + ∑ i ∈ U, b i) + 3 * s * (b u ^ 2 + ∑ i ∈ U, b i ^ 2) + (b u ^ 3 + ∑ i ∈ U, b i ^ 3)) * h2 -
      (3 * s * ((b u + ∑ i ∈ U, b i) ^ 2 - (b u ^ 2 + ∑ i ∈ U, b i ^ 2)) +
        3 * ((b u + ∑ i ∈ U, b i) * (b u ^ 2 + ∑ i ∈ U, b i ^ 2) - (b u ^ 3 + ∑ i ∈ U, b i ^ 3))) * h4 -
      (3 * s ^ 2 * ∑ i ∈ U, b i + 3 * s * ∑ i ∈ U, b i ^ 2 + ∑ i ∈ U, b i ^ 3) * h3 -
      (3 * s * ((∑ i ∈ U, b i) ^ 2 - ∑ i ∈ U, b i ^ 2) +
        3 * ((∑ i ∈ U, b i) * ∑ i ∈ U, b i ^ 2 - ∑ i ∈ U, b i ^ 3)) * h5 -
      ((∑ i ∈ U, b i) ^ 3 - 3 * (∑ i ∈ U, b i) * ∑ i ∈ U, b i ^ 2 + 2 * ∑ i ∈ U, b i ^ 3) * h7

/-- Places without charge only change the number of sets. -/
private theorem setTotal_neutral {ι : Type*} [DecidableEq ι] (c : ℕ → ℤ) (b : ι → ℤ) (P : ℤ → ℤ) (s : ℤ)
    (U : Finset ι) : (∀ i ∈ U, b i = 0) → ∀ e, setTotal c b P U e s = stepSum c U.card e * P s := by
  induction U using Finset.induction_on with
  | empty =>
    intro _ e
    rw [setTotal_empty, Finset.card_empty, stepSum_zero]
  | insert u U hu ih =>
    intro hb e
    have hU : ∀ i ∈ U, b i = 0 := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    rw [setTotal_insert _ _ _ hu, hb u (Finset.mem_insert_self u U), add_zero, ih hU, ih hU,
      Finset.card_insert_of_notMem hu, stepSum_succ, add_mul]

private theorem netSets_eq (c : ℕ → ℤ) (r e : ℕ) : netSets c r e = stepSum c r e := by
  have h := setTotal_const c (fun _ : Fin r => (0 : ℤ)) Finset.univ e 0
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [← h, netSets, setTotal, Finset.powerset_univ]
  exact Finset.sum_congr rfl fun S _ => (mul_one _).symm

private theorem netFamilies_eq (c₀ : ℕ → ℤ) (r : ℕ) :
    netFamilies (stepSum c₀ 3) r = stepSum c₀ (r + 3) 2 - stepSum c₀ (r + 3) 3 := by
  rw [netFamilies, netSets_eq, netSets_eq, stepSum_stepSum, stepSum_stepSum]

/-- **The cubic anomaly of the matter.** Give the `n + 3` places charges `y i` that add up to zero. Then the sum of the
cubes of the charges of all the matter is `∑ y i ^ 3` times a whole number, and this number is what three visible places
see: single places minus pairs, that is colour triplets minus antitriplets. So there is no cubic anomaly exactly when
any three places see as many triplets as antitriplets (textbook). -/
theorem cubic_total (c : ℕ → ℤ) {n : ℕ} {y : Fin (n + 3) → ℤ} (hy : ∑ i, y i = 0) :
    ∑ S : Finset (Fin (n + 3)), c S.card * (∑ i ∈ S, y i) ^ 3 =
      (netSets c n 1 - netSets c n 2) * ∑ i, y i ^ 3 := by
  obtain ⟨c₀, rfl⟩ := exists_stepSum_three c
  have h := setTotal_cube c₀ y Finset.univ 0 0
  rw [Finset.card_univ, Fintype.card_fin, hy, setTotal, Finset.powerset_univ] at h
  have hl : ∑ S : Finset (Fin (n + 3)), stepSum c₀ 3 S.card * (∑ i ∈ S, y i) ^ 3 =
      ∑ S : Finset (Fin (n + 3)), stepSum c₀ 3 (0 + S.card) * (0 + ∑ i ∈ S, y i) ^ 3 :=
    Finset.sum_congr rfl fun S _ => by rw [Nat.zero_add, zero_add]
  have k1 : stepSum c₀ (n + 3 + 2) (0 + 1) =
      stepSum c₀ (n + 3) 1 + stepSum c₀ (n + 3) 2 + (stepSum c₀ (n + 3) 2 + stepSum c₀ (n + 3) 3) :=
    stepSum_add_two c₀ (n + 3) 1
  have k2 : stepSum c₀ (n + 3 + 1) (0 + 1 + 1) = stepSum c₀ (n + 3) 2 + stepSum c₀ (n + 3) 3 :=
    stepSum_succ c₀ (n + 3) 2
  have k3 : stepSum c₀ (n + 3) (0 + 1 + 1 + 1) = stepSum c₀ (n + 3) 3 := rfl
  rw [hl, h, netSets_eq, netSets_eq, stepSum_stepSum, stepSum_stepSum, k1, k2, k3]
  ring

/-- **No cubic anomaly means complete families.** If the cubic anomaly cancels, the `5̄`s (sets of four of the five
visible places) minus the `5`s (single places) are as many as the `10`s minus the `10̄`s, and conversely: the net matter
that five places see consists of complete families `10 + 5̄`. -/
theorem families_complete (c : ℕ → ℤ) (r : ℕ) :
    netSets c (r + 2) 1 = netSets c (r + 2) 2 ↔ netSets c r 4 - netSets c r 1 = netFamilies c r := by
  have k1 : stepSum c (r + 2) 1 = stepSum c r 1 + stepSum c r 2 + (stepSum c r 2 + stepSum c r 3) :=
    stepSum_add_two c r 1
  have k2 : stepSum c (r + 2) 2 = stepSum c r 2 + stepSum c r 3 + (stepSum c r 3 + stepSum c r 4) :=
    stepSum_add_two c r 2
  rw [netFamilies, netSets_eq, netSets_eq, netSets_eq, netSets_eq, netSets_eq, netSets_eq, k1, k2]
  constructor <;> intro h <;> linarith

/-- **With pairs and opposite singles only, the pairs count the families.** If matter lives only on sets of at most two
places and on sets that leave out at most one, the net number of families is the number `c 2` of kinds of pairs. The
simplest family on `n` places is of this type: one kind of pairs and `n − 4` kinds of opposite singles. -/
theorem netFamilies_pairs {c : ℕ → ℤ} {r : ℕ} (h : ∀ k, 3 ≤ k → k ≤ r + 3 → c k = 0) : netFamilies c r = c 2 := by
  have hS : ∀ S : Finset (Fin r), S.card ≤ r := fun S => by
    have h1 := Finset.card_le_univ S
    rwa [Fintype.card_fin] at h1
  have h2 : ∑ S : Finset (Fin r), c (2 + S.card) = c (2 + (∅ : Finset (Fin r)).card) :=
    Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _) fun S _ hne => by
      have h4 := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have h5 := hS S
      exact h _ (by omega) (by omega)
  have h3 : ∑ S : Finset (Fin r), c (3 + S.card) = 0 := Finset.sum_eq_zero fun S _ => by
    have h5 := hS S
    exact h _ (by omega) (by omega)
  rw [netFamilies, netSets, netSets, h2, h3, Finset.card_empty, Nat.add_zero, sub_zero]

/-- A finite set that holds all values of two finite lists. -/
private theorem exists_common_values {ι : Type*} [Fintype ι] (x y : ι → ℤ) :
    ∃ t : Finset ℤ, (∀ i, x i ∈ t) ∧ ∀ i, y i ∈ t :=
  ⟨Finset.univ.image x ∪ Finset.univ.image y,
    fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ i)),
    fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ i))⟩

/-- A sum sorted by the values `x i`. -/
private theorem sum_by_value {ι : Type*} [Fintype ι] (x w : ι → ℤ) (P : ℤ → ℤ) {t : Finset ℤ} (ht : ∀ i, x i ∈ t) :
    ∑ i, w i * P (x i) = ∑ m ∈ t, (∑ i, if x i = m then w i else 0) * P m := by
  have h1 : ∀ i, w i * P (x i) = ∑ m ∈ t, (if x i = m then w i else 0) * P m := fun i => by
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left (ht i)]
  calc ∑ i, w i * P (x i) = ∑ i, ∑ m ∈ t, (if x i = m then w i else 0) * P m := Finset.sum_congr rfl fun i _ => h1 i
    _ = ∑ m ∈ t, ∑ i, (if x i = m then w i else 0) * P m := Finset.sum_comm
    _ = ∑ m ∈ t, (∑ i, if x i = m then w i else 0) * P m :=
      Finset.sum_congr rfl fun m _ => (Finset.sum_mul _ _ _).symm

/-- Two weighted lists that hold every value equally often have equal totals `∑ w P(x)`. -/
private theorem sum_eq_of_values {ι : Type*} [Fintype ι] {x y w v : ι → ℤ}
    (h : ∀ m, (∑ i, if x i = m then w i else 0) = ∑ i, if y i = m then v i else 0) (P : ℤ → ℤ) :
    ∑ i, w i * P (x i) = ∑ i, v i * P (y i) := by
  obtain ⟨t, hx, hy⟩ := exists_common_values x y
  rw [sum_by_value x w P hx, sum_by_value y v P hy]
  exact Finset.sum_congr rfl fun m _ => by rw [h m]

/-- Mirror pairs compare the totals of any even or odd power of the charges. -/
private theorem mirror_test {q : ℕ} {c : ℕ → ℤ} {a : ℤ} {b : Fin q → ℤ} {j j' : ℕ}
    (h : ∀ m, netContent c a b j m = netContent c a b j' (-m)) (P : ℤ → ℤ) {ε : ℤ} (hP : ∀ x, P (-x) = ε * P x) :
    setTotal c b P Finset.univ j ((j : ℤ) * a) = ε * setTotal c b P Finset.univ j' ((j' : ℤ) * a) := by
  have h0 : ∀ m, (∑ S : Finset (Fin q), if (j : ℤ) * a + ∑ i ∈ S, b i = m then c (j + S.card) else 0) =
      ∑ S : Finset (Fin q), if -((j' : ℤ) * a + ∑ i ∈ S, b i) = m then c (j' + S.card) else 0 := fun m => by
    refine (h m).trans ?_
    rw [netContent]
    exact Finset.sum_congr rfl fun S _ => if_congr neg_eq_iff_eq_neg.symm rfl rfl
  have h1 : ∑ S : Finset (Fin q), c (j + S.card) * P ((j : ℤ) * a + ∑ i ∈ S, b i) =
      ∑ S : Finset (Fin q), c (j' + S.card) * P (-((j' : ℤ) * a + ∑ i ∈ S, b i)) := sum_eq_of_values h0 P
  have h2 : ∑ S : Finset (Fin q), c (j' + S.card) * P (-((j' : ℤ) * a + ∑ i ∈ S, b i)) =
      ε * ∑ S : Finset (Fin q), c (j' + S.card) * P ((j' : ℤ) * a + ∑ i ∈ S, b i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by rw [hP, mul_left_comm]
  rw [setTotal, setTotal, Finset.powerset_univ]
  exact h1.trans h2

/-- What mirror pairs say about the number of sets and the first three powers of the charges. -/
private theorem mirror_powers {q : ℕ} {c : ℕ → ℤ} {a : ℤ} {b : Fin q → ℤ} {j j' : ℕ}
    (h : ∀ m, netContent c a b j m = netContent c a b j' (-m)) :
    setTotal c b (fun _ => 1) Finset.univ j ((j : ℤ) * a) =
        setTotal c b (fun _ => 1) Finset.univ j' ((j' : ℤ) * a) ∧
      setTotal c b (fun x => x) Finset.univ j ((j : ℤ) * a) =
        -setTotal c b (fun x => x) Finset.univ j' ((j' : ℤ) * a) ∧
      setTotal c b (fun x => x ^ 2) Finset.univ j ((j : ℤ) * a) =
        setTotal c b (fun x => x ^ 2) Finset.univ j' ((j' : ℤ) * a) ∧
      setTotal c b (fun x => x ^ 3) Finset.univ j ((j : ℤ) * a) =
        -setTotal c b (fun x => x ^ 3) Finset.univ j' ((j' : ℤ) * a) := by
  have h2 : ∀ x : ℤ, (-x) ^ 2 = 1 * x ^ 2 := fun x => by ring
  have h3 : ∀ x : ℤ, (-x) ^ 3 = -1 * x ^ 3 := fun x => by ring
  exact ⟨(mirror_test h (fun _ => 1) (ε := 1) fun _ => (one_mul (1 : ℤ)).symm).trans (one_mul _),
    (mirror_test h (fun x => x) (ε := -1) fun x => (neg_one_mul x).symm).trans (neg_one_mul _),
    (mirror_test h (fun x => x ^ 2) h2).trans (one_mul _),
    (mirror_test h (fun x => x ^ 3) h3).trans (neg_one_mul _)⟩

/-- Three colours: singles against pairs. -/
private theorem mirror_three {r : ℕ} {c₀ : ℕ → ℤ} {a : ℤ} {b : Fin (r + 2) → ℤ} (h0 : 3 * a + ∑ i, b i = 0)
    (h : ∀ m, netContent (stepSum c₀ 3) a b 1 m = netContent (stepSum c₀ 3) a b 2 (-m)) :
    (stepSum c₀ (r + 3) 2 - stepSum c₀ (r + 3) 3) * (∑ i, b i ^ 2 - 9 * a ^ 2) = 0 ∧
      (stepSum c₀ (r + 3) 2 - stepSum c₀ (r + 3) 3) * (∑ i, b i ^ 3 + 3 * a * ∑ i, b i ^ 2) = 0 := by
  obtain ⟨e0, -, e2, e3⟩ := mirror_powers h
  have hs : ∑ i, b i = -(3 * a) := by linarith
  rw [setTotal_const, setTotal_const, stepSum_stepSum, stepSum_stepSum, Finset.card_univ, Fintype.card_fin] at e0
  rw [setTotal_sq, setTotal_sq, Finset.card_univ, Fintype.card_fin, hs] at e2
  rw [setTotal_cube, setTotal_cube, Finset.card_univ, Fintype.card_fin, hs] at e3
  push_cast at e2 e3
  have k2 : stepSum c₀ (r + 2 + 3) 2 =
      stepSum c₀ (r + 3) 2 + stepSum c₀ (r + 3) 3 + (stepSum c₀ (r + 3) 3 + stepSum c₀ (r + 3) 4) :=
    stepSum_add_two c₀ (r + 3) 2
  have k3 : stepSum c₀ (r + 2 + 2) (1 + 1) = stepSum c₀ (r + 3) 2 + stepSum c₀ (r + 3) 3 :=
    stepSum_succ c₀ (r + 3) 2
  have k4 : stepSum c₀ (r + 2 + 2) (2 + 1) = stepSum c₀ (r + 3) 3 + stepSum c₀ (r + 3) 4 :=
    stepSum_succ c₀ (r + 3) 3
  have k5 : stepSum c₀ (r + 2 + 1) (1 + 1 + 1) = stepSum c₀ (r + 3) 3 := rfl
  have k6 : stepSum c₀ (r + 2 + 1) (2 + 1 + 1) = stepSum c₀ (r + 3) 4 := rfl
  have k7 : stepSum c₀ (r + 3) 4 =
      stepSum c₀ (r + 2) (1 + 1 + 1 + 1) + stepSum c₀ (r + 2) (2 + 1 + 1 + 1) := stepSum_succ c₀ (r + 2) 4
  constructor
  · linear_combination e2 - a ^ 2 * e0 + 3 * a ^ 2 * k2 + (6 * a ^ 2 - ∑ i, b i ^ 2) * k3 +
      (∑ i, b i ^ 2 - 12 * a ^ 2) * k4 + (∑ i, b i ^ 2 - 9 * a ^ 2) * k5 + (9 * a ^ 2 - ∑ i, b i ^ 2) * k6
  · linear_combination e3 - a ^ 3 * e0 - 9 * a ^ 3 * k2 +
      (9 * a ^ 3 - 3 * a * ∑ i, b i ^ 2 - ∑ i, b i ^ 3) * k3 +
      (36 * a ^ 3 - 6 * a * ∑ i, b i ^ 2 - ∑ i, b i ^ 3) * k4 +
      (12 * a * ∑ i, b i ^ 2 + 3 * ∑ i, b i ^ 3 - 27 * a ^ 3) * k5 +
      (15 * a * ∑ i, b i ^ 2 + 3 * ∑ i, b i ^ 3 - 54 * a ^ 3) * k6 +
      (9 * a * ∑ i, b i ^ 2 + 2 * ∑ i, b i ^ 3 - 27 * a ^ 3) * k7

/-- Four colours: singles against triples. -/
private theorem mirror_four {r : ℕ} {c₀ : ℕ → ℤ} {a : ℤ} {b : Fin (r + 1) → ℤ} (h0 : 4 * a + ∑ i, b i = 0)
    (h : ∀ m, netContent (stepSum c₀ 3) a b 1 m = netContent (stepSum c₀ 3) a b 3 (-m)) :
    (stepSum c₀ (r + 3) 2 - stepSum c₀ (r + 3) 3) * (4 * a) = 0 ∧
      (stepSum c₀ (r + 3) 2 - stepSum c₀ (r + 3) 3) * (∑ i, b i ^ 2 - 8 * a ^ 2) = 0 := by
  obtain ⟨e0, e1, e2, -⟩ := mirror_powers h
  have hs : ∑ i, b i = -(4 * a) := by linarith
  rw [setTotal_const, setTotal_const, stepSum_stepSum, stepSum_stepSum, Finset.card_univ, Fintype.card_fin] at e0
  rw [setTotal_id, setTotal_id, Finset.card_univ, Fintype.card_fin, hs] at e1
  rw [setTotal_sq, setTotal_sq, Finset.card_univ, Fintype.card_fin, hs] at e2
  push_cast at e1 e2
  have k2 : stepSum c₀ (r + 1 + 3) 3 = stepSum c₀ (r + 3) 3 + stepSum c₀ (r + 3) 4 := stepSum_succ c₀ (r + 3) 3
  have k3 : stepSum c₀ (r + 1 + 2) (1 + 1) = stepSum c₀ (r + 3) 2 := rfl
  have k4 : stepSum c₀ (r + 1 + 2) (3 + 1) = stepSum c₀ (r + 3) 4 := rfl
  have n3 : stepSum c₀ (r + 3) 3 = stepSum c₀ (r + 1 + 1) (1 + 1 + 1) + stepSum c₀ (r + 2) 4 :=
    stepSum_succ c₀ (r + 2) 3
  have n4 : stepSum c₀ (r + 3) 4 = stepSum c₀ (r + 2) 4 + stepSum c₀ (r + 1 + 1) (3 + 1 + 1) :=
    stepSum_succ c₀ (r + 2) 4
  constructor
  · linear_combination a * e0 - e1 + 4 * a * k2 - 4 * a * k3 - 4 * a * k4
  · linear_combination e2 - a ^ 2 * e0 + 8 * a ^ 2 * k2 + (8 * a ^ 2 - ∑ i, b i ^ 2) * k3 +
      (∑ i, b i ^ 2 - 24 * a ^ 2) * k4 + (16 * a ^ 2 - ∑ i, b i ^ 2) * n3 + (∑ i, b i ^ 2 - 16 * a ^ 2) * n4

/-- Five or more colours: the strong force alone sees the net number of families. -/
private theorem mirror_five {n q : ℕ} {c : ℕ → ℤ} {a : ℤ} {b : Fin q → ℤ}
    (h : ∀ j, 0 < j → j < 5 + n → ∀ m, netContent c a b j m = netContent c a b (5 + n - j) (-m)) :
    netFamilies c (n + q) = 0 := by
  have hF : stepSum (stepSum c q) n 2 = stepSum (stepSum c q) n 3 := by
    refine stepSum_reflect _ n 2 3 fun x y hxy hx hy => ?_
    have hy' : 5 + n - x = y := by omega
    have h1 := (mirror_powers (h x (by omega) (by omega))).1
    rw [setTotal_const, setTotal_const, Finset.card_univ, Fintype.card_fin, hy'] at h1
    exact h1
  rw [netFamilies, netSets_eq, netSets_eq, ← stepSum_stepSum c q n 2, ← stepSum_stepSum c q n 3, hF, sub_self]

/-- If the second and third power sums are those of the single number `t`, one entry is `t` and the others vanish. -/
private theorem one_charged {n : ℕ} {b : Fin n → ℤ} {t : ℤ} (h2 : ∑ i, b i ^ 2 = t ^ 2) (h3 : ∑ i, b i ^ 3 = t ^ 3)
    (hb : ∃ i, b i ≠ 0) : ∃ j, b j = t ∧ ∀ i, i ≠ j → b i = 0 := by
  obtain ⟨j, hj⟩ := hb
  have hle : ∀ i, b i ^ 2 ≤ t ^ 2 := fun i =>
    (Finset.single_le_sum (f := fun i => b i ^ 2) (fun i _ => sq_nonneg (b i)) (Finset.mem_univ i)).trans_eq h2
  have h0 : ∀ i, 0 ≤ b i ^ 2 * (t ^ 2 - t * b i) := fun i => by
    have h4 : 0 ≤ t ^ 2 - t * b i := by nlinarith [hle i, sq_nonneg (t - b i)]
    exact mul_nonneg (sq_nonneg (b i)) h4
  have hs : ∑ i, b i ^ 2 * (t ^ 2 - t * b i) = 0 := by
    have h5 : ∑ i, b i ^ 2 * (t ^ 2 - t * b i) = t ^ 2 * ∑ i, b i ^ 2 - t * ∑ i, b i ^ 3 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h5, h2, h3]
    ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h0 i).mp hs j (Finset.mem_univ j)
  have h6 : t ^ 2 - t * b j = 0 := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hj)
  have ht : t ≠ 0 := fun ht => by
    have h7 := hle j
    rw [ht, zero_pow two_ne_zero] at h7
    exact pow_ne_zero 2 hj (le_antisymm h7 (sq_nonneg (b j)))
  have h8 : t * (t - b j) = 0 := by linear_combination h6
  have h9 : b j = t := (sub_eq_zero.mp ((mul_eq_zero.mp h8).resolve_left ht)).symm
  refine ⟨j, h9, fun i hi => ?_⟩
  have h10 : ∑ i ∈ Finset.univ.erase j, b i ^ 2 = 0 := by
    have h11 : b j ^ 2 + ∑ i ∈ Finset.univ.erase j, b i ^ 2 = ∑ i, b i ^ 2 :=
      Finset.add_sum_erase Finset.univ (fun i => b i ^ 2) (Finset.mem_univ j)
    rw [h2, h9] at h11
    linarith
  have h12 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (b i)).mp h10 i
    (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  exact (pow_eq_zero_iff two_ne_zero).mp h12

/-- What light and the strong force see when only one of the other places is charged. -/
private theorem content_one {n : ℕ} {c : ℕ → ℤ} {a : ℤ} {b : Fin (n + 1) → ℤ} {j : Fin (n + 1)}
    (hz : ∀ i, i ≠ j → b i = 0) (k : ℕ) (m : ℤ) :
    netContent c a b k m = stepSum c n k * (if (k : ℤ) * a = m then 1 else 0) +
      stepSum c n (k + 1) * (if (k : ℤ) * a + b j = m then 1 else 0) := by
  have hP : netContent c a b k m =
      setTotal c b (fun x => if x = m then 1 else 0) Finset.univ k ((k : ℤ) * a) := by
    rw [netContent, setTotal, Finset.powerset_univ]
    exact Finset.sum_congr rfl fun S _ => by rw [mul_ite, mul_one, mul_zero]
  have hU : (Finset.univ : Finset (Fin (n + 1))) = insert j (Finset.univ.erase j) :=
    (Finset.insert_erase (Finset.mem_univ j)).symm
  have hcard : (Finset.univ.erase j).card = n := by
    have h1 := Finset.card_erase_of_mem (Finset.mem_univ j)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hz' : ∀ i ∈ Finset.univ.erase j, b i = 0 := fun i hi => hz i (Finset.ne_of_mem_erase hi)
  rw [hP, hU, setTotal_insert _ _ _ (Finset.notMem_erase j _), setTotal_neutral _ _ _ _ _ hz',
    setTotal_neutral _ _ _ _ _ hz', hcard]

/-- **For matter with a net number of families, light and heavy charged matter beside a strong force with `p ≥ 3`
colours need `p = 3`.** Take any matter `c` on the sets of `p + q = 5 + r` places with `netFamilies c r ≠ 0`. The strong
force acts on the first `p` places, light on all of them, with charges that add up to zero and are not all zero. Then
everything coloured or charged can be heavy (`MirrorPairs`) exactly when the cubic anomaly cancels (`cubic_total`), the
strong force has three colours, and light has the charge `a` on the three coloured places, `−3a` on one other place and
`0` on the rest. This is the electric charge: with `a = −1/3`, in units of the elementary charge, the quarks have `±1/3`
and `±2/3` and the charged leptons `±1`. With five or more colours the strong force alone sees the net families, so
coloured matter is left without a partner; with four the charges have to vanish. That there is light, and that charged
matter can be heavy, are facts about our world, put in as demands; that the charges of light add up to zero is put in
too. The number of families stays open, and `p ≥ 3` is needed (`two_colours_too`). For pairs and single places, demands
of this kind lead Gato-Rivera and Schellekens to three colours (arXiv:1401.1782, section 4.2.6), and Tosa and Okubo
reach three colours from grand unification with other demands (Phys. Rev. D 23 (1981) 2486); no claim of novelty is
made. -/
theorem mirrorPairs_iff {p q r : ℕ} (hp : 3 ≤ p) (hr : p + q = 5 + r) {c : ℕ → ℤ}
    (hN : netFamilies c r ≠ 0) {a : ℤ} {b : Fin q → ℤ} (h0 : (p : ℤ) * a + ∑ j, b j = 0)
    (hne : a ≠ 0 ∨ ∃ j, b j ≠ 0) :
    MirrorPairs c p a b ↔ netSets c (r + 2) 1 = netSets c (r + 2) 2 ∧ p = 3 ∧
      ∃ j, b j = -(3 * a) ∧ ∀ i, i ≠ j → b i = 0 := by
  constructor
  · rintro ⟨h, -⟩
    obtain rfl | rfl | h5 : p = 3 ∨ p = 4 ∨ 5 ≤ p := by omega
    · obtain rfl : q = r + 2 := by omega
      have h12 : ∀ m, netContent c a b 1 m = netContent c a b 2 (-m) := h 1 (by norm_num) (by norm_num)
      refine ⟨?_, rfl, ?_⟩
      · have e0 := (mirror_powers h12).1
        rw [setTotal_const, setTotal_const, Finset.card_univ, Fintype.card_fin] at e0
        rw [netSets_eq, netSets_eq]
        exact e0
      · obtain ⟨c₀, rfl⟩ := exists_stepSum_three c
        have h0' : 3 * a + ∑ j, b j = 0 := by exact_mod_cast h0
        obtain ⟨t2, t3⟩ := mirror_three h0' h12
        rw [netFamilies_eq] at hN
        have s2 := (mul_eq_zero.mp t2).resolve_left hN
        have s3 := (mul_eq_zero.mp t3).resolve_left hN
        have hb : ∃ i, b i ≠ 0 := by
          by_contra hall
          push Not at hall
          have h1 : ∑ j, b j = 0 := Finset.sum_eq_zero fun j _ => hall j
          have ha : a = 0 := by linarith
          rcases hne with h2 | ⟨j, hj⟩
          · exact h2 ha
          · exact hj (hall j)
        refine one_charged ?_ ?_ hb
        · linear_combination s2
        · linear_combination s3 - 3 * a * s2
    · exfalso
      obtain rfl : q = r + 1 := by omega
      have h13 : ∀ m, netContent c a b 1 m = netContent c a b 3 (-m) := h 1 (by norm_num) (by norm_num)
      obtain ⟨c₀, rfl⟩ := exists_stepSum_three c
      have h0' : 4 * a + ∑ j, b j = 0 := by exact_mod_cast h0
      obtain ⟨t1, t2⟩ := mirror_four h0' h13
      rw [netFamilies_eq] at hN
      have s1 := (mul_eq_zero.mp t1).resolve_left hN
      have s2 := (mul_eq_zero.mp t2).resolve_left hN
      have ha : a = 0 := by linarith
      have s3 : ∑ i, b i ^ 2 = 0 := by linear_combination s2 + 8 * a * ha
      have hb : ∀ i, b i = 0 := fun i => (pow_eq_zero_iff two_ne_zero).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (b i)).mp s3 i (Finset.mem_univ i))
      rcases hne with h2 | ⟨j, hj⟩
      · exact h2 ha
      · exact hj (hb j)
    · exfalso
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h5
      obtain rfl : r = n + q := by omega
      exact hN (mirror_five h)
  · rintro ⟨hbal, rfl, j, hj, hz⟩
    obtain rfl : q = r + 2 := by omega
    rw [netSets_eq, netSets_eq] at hbal
    have w1 : stepSum c (r + 2) 1 = stepSum c (r + 1) 1 + stepSum c (r + 1) 2 := stepSum_succ c (r + 1) 1
    have w2 : stepSum c (r + 2) 2 = stepSum c (r + 1) 2 + stepSum c (r + 1) 3 := stepSum_succ c (r + 1) 2
    have w3 : stepSum c (r + 1) 1 = stepSum c (r + 1) 3 := by linarith
    have key : ∀ (k : ℕ) (m : ℤ), netContent c a b k m =
        stepSum c (r + 1) k * (if (k : ℤ) * a = m then 1 else 0) +
          stepSum c (r + 1) (k + 1) * (if (k : ℤ) * a + -(3 * a) = m then 1 else 0) := fun k m => by
      rw [content_one hz k m, hj]
    refine ⟨fun k hk0 hk3 m => ?_, fun m => ?_⟩
    · obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
      · change netContent c a b 1 m = netContent c a b 2 (-m)
        rw [key 1 m, key 2 (-m), show 1 + 1 = 2 from rfl, show 2 + 1 = 3 from rfl, ← w3]
        push_cast
        split_ifs <;> omega
      · change netContent c a b 2 m = netContent c a b 1 (-m)
        rw [key 2 m, key 1 (-m), show 1 + 1 = 2 from rfl, show 2 + 1 = 3 from rfl, ← w3]
        push_cast
        split_ifs <;> omega
    · rw [key 0 m, key 3 m, key 0 (-m), key 3 (-m), show 0 + 1 = 1 from rfl, ← w3]
      simp only [Nat.cast_zero, Nat.cast_ofNat, zero_mul, zero_add, add_neg_cancel]
      split_ifs <;> omega

/-- **For matter with a net number of families, light with heavy charged matter beside `p ≥ 3` colours exists only for
`p = 3`.** There are charges of light, adding up to zero and not all zero, under which everything coloured or charged
can be heavy exactly when the cubic anomaly cancels and `p = 3`. -/
theorem light_with_heavy_matter_iff {p q r : ℕ} (hp : 3 ≤ p) (hr : p + q = 5 + r) {c : ℕ → ℤ}
    (hN : netFamilies c r ≠ 0) :
    (∃ (a : ℤ) (b : Fin q → ℤ), (a ≠ 0 ∨ ∃ j, b j ≠ 0) ∧ (p : ℤ) * a + ∑ j, b j = 0 ∧ MirrorPairs c p a b) ↔
      netSets c (r + 2) 1 = netSets c (r + 2) 2 ∧ p = 3 := by
  constructor
  · rintro ⟨a, b, hne, h0, h⟩
    obtain ⟨hbal, h3, -⟩ := (mirrorPairs_iff hp hr hN h0 hne).mp h
    exact ⟨hbal, h3⟩
  · rintro ⟨hbal, rfl⟩
    obtain rfl : q = r + 2 := by omega
    obtain ⟨b, hb⟩ : ∃ b : Fin (r + 2) → ℤ, ∀ j, b j = if j = 0 then -((3 : ℕ) : ℤ) else 0 :=
      ⟨fun j => if j = 0 then -((3 : ℕ) : ℤ) else 0, fun _ => rfl⟩
    have h0 : ((3 : ℕ) : ℤ) * 1 + ∑ j, b j = 0 := by
      have h1 : ∑ j, b j = ∑ j : Fin (r + 2), if j = 0 then -((3 : ℕ) : ℤ) else 0 :=
        Finset.sum_congr rfl fun j _ => hb j
      rw [h1, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ (0 : Fin (r + 2))), mul_one, add_neg_cancel]
    have hb0 : b 0 = -(3 * 1) := by
      rw [hb, ite_eq_left rfl]
      norm_num
    exact ⟨1, b, Or.inl one_ne_zero, h0, (mirrorPairs_iff hp hr hN h0 (Or.inl one_ne_zero)).mpr
      ⟨hbal, rfl, 0, hb0, fun i hi => (hb i).trans (ite_eq_right hi)⟩⟩

/-- **One Higgs field that leaves only light beside the strong force.** The second force acts on the `q` other places,
and the Higgs field is a vector there, with its value on the place `h`. Light does not see it, `b h = 0`, and every
other choice of charges that adds up to zero and does not see it either is a multiple of light. So beside the strong
force light is the only force that the Higgs field leaves unbroken. -/
def LightAlone {q : ℕ} (p : ℕ) (a : ℤ) (b : Fin q → ℤ) (h : Fin q) : Prop :=
  b h = 0 ∧ ∀ (a' : ℤ) (b' : Fin q → ℤ), (p : ℤ) * a' + ∑ j, b' j = 0 → b' h = 0 →
    ∀ j, a' * b j = a * b' j ∧ ∀ i, b' i * b j = b' j * b i

/-- With two other places: light with the charge `−p` on the first of them, and a Higgs field on the second. -/
private theorem lightAlone_two {p : ℕ} {b : Fin 2 → ℤ} (hb0 : b 0 = -(p : ℤ)) (hb1 : b 1 = 0) :
    LightAlone p 1 b 1 := by
  refine ⟨hb1, fun a' b' hs hh => ?_⟩
  have h2 : b' 0 = -((p : ℤ) * a') := by
    rw [Fin.sum_univ_two, hh] at hs
    linarith
  refine Fin.forall_fin_two.2 ⟨⟨?_, Fin.forall_fin_two.2 ⟨rfl, ?_⟩⟩, ?_, Fin.forall_fin_two.2 ⟨?_, rfl⟩⟩
  · linear_combination a' * hb0 - h2
  · linear_combination b 0 * hh - b' 0 * hb1
  · linear_combination a' * hb1 - hh
  · linear_combination b' 0 * hb1 - b 0 * hh

/-- With three or more other places two test charges that do not see the Higgs field leave nothing for light. -/
private theorem lightAlone_three {p q : ℕ} {a : ℤ} {b : Fin q → ℤ} {h : Fin q} (hL : LightAlone p a b h)
    (hq : 2 < q) : a = 0 ∧ ∀ i, b i = 0 := by
  obtain ⟨-, hL⟩ := hL
  obtain ⟨j, hjh, -⟩ := Fin.exists_ne_and_ne_of_two_lt h h hq
  obtain ⟨k, hkh, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt h j hq
  have ha : a = 0 := by
    obtain ⟨b', hb'⟩ : ∃ b' : Fin q → ℤ, ∀ i, b' i = (if i = j then (1 : ℤ) else 0) - if i = k then (1 : ℤ) else 0 :=
      ⟨fun i => (if i = j then (1 : ℤ) else 0) - if i = k then (1 : ℤ) else 0, fun _ => rfl⟩
    have hs : (p : ℤ) * 0 + ∑ i, b' i = 0 := by
      have h1 : ∑ i, b' i = ∑ i, ((if i = j then (1 : ℤ) else 0) - if i = k then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl fun i _ => hb' i
      rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j),
        ite_eq_left (Finset.mem_univ k), mul_zero, sub_self, add_zero]
    have hh : b' h = 0 := by rw [hb', ite_eq_right hjh.symm, ite_eq_right hkh.symm, sub_zero]
    have h5 := (hL 0 b' hs hh j).1
    rw [hb', ite_eq_left rfl, ite_eq_right hkj.symm, sub_zero, mul_one, zero_mul] at h5
    exact h5.symm
  obtain ⟨b', hb'⟩ : ∃ b' : Fin q → ℤ, ∀ i, b' i = if i = j then -(p : ℤ) else 0 :=
    ⟨fun i => if i = j then -(p : ℤ) else 0, fun _ => rfl⟩
  have hs : (p : ℤ) * 1 + ∑ i, b' i = 0 := by
    have h1 : ∑ i, b' i = ∑ i, if i = j then -(p : ℤ) else 0 := Finset.sum_congr rfl fun i _ => hb' i
    rw [h1, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j), mul_one, add_neg_cancel]
  have hh : b' h = 0 := by rw [hb', ite_eq_right hjh.symm]
  refine ⟨ha, fun i => ?_⟩
  have h5 := (hL 1 b' hs hh i).1
  rwa [one_mul, ha, zero_mul] at h5

/-- **One Higgs field leaves only light beside the strong force exactly when two other places are left.** On two or more
places in all, there are charges of light, adding up to zero and not all zero, and a Higgs field as in `LightAlone`
exactly when `q = 2`, whatever the number `p` of places of the strong force and whatever the matter. The charges that
add up to zero and do not see the Higgs field have `q − 1` free entries (textbook). -/
theorem lightAlone_iff {p q : ℕ} (hpq : 1 < p + q) :
    (∃ (a : ℤ) (b : Fin q → ℤ) (h : Fin q), (a ≠ 0 ∨ ∃ j, b j ≠ 0) ∧ (p : ℤ) * a + ∑ j, b j = 0 ∧
      LightAlone p a b h) ↔ q = 2 := by
  constructor
  · rintro ⟨a, b, h, hne, h0, hL⟩
    by_contra hq
    obtain hq1 | hq3 : q ≤ 1 ∨ 2 < q := by omega
    · have hsub : Subsingleton (Fin q) := Fin.subsingleton_iff_le_one.mpr hq1
      have hz : ∀ i, b i = 0 := fun i => by rw [Subsingleton.elim i h, hL.1]
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
      have hb0 : ∑ i, b i = 0 := Finset.sum_eq_zero fun i _ => hz i
      rw [hb0, add_zero] at h0
      rcases hne with h1 | ⟨i, hi⟩
      · exact h1 ((mul_eq_zero.mp h0).resolve_left hp0)
      · exact hi (hz i)
    · obtain ⟨ha, hz⟩ := lightAlone_three hL hq3
      rcases hne with h1 | ⟨i, hi⟩
      · exact h1 ha
      · exact hi (hz i)
  · rintro rfl
    obtain ⟨b, hb0, hb1⟩ : ∃ b : Fin 2 → ℤ, b 0 = -(p : ℤ) ∧ b 1 = 0 := ⟨![-(p : ℤ), 0], rfl, rfl⟩
    refine ⟨1, b, 1, Or.inl one_ne_zero, ?_, lightAlone_two hb0 hb1⟩
    rw [Fin.sum_univ_two, hb0, hb1]
    ring

/-- **For matter with a net number of families, light with heavy charged matter and one Higgs field that leaves only
light need the split `3 + 2`.** Two forces act on `p` and on `q` places, `p + q = 5 + r`, and the matter `c` on the sets
of places has a net number of families. There are charges of light, adding up to zero and not all zero, under which
everything coloured or charged can be heavy, together with one Higgs field that leaves only light beside the strong
force, exactly when the cubic anomaly cancels, `p = 3` and `q = 2`: five places in all. The demand on the Higgs field
alone gives `q = 2` (`lightAlone_iff`), so that three or more places are left for the strong force, and light with heavy
matter then gives `p = 3` (`mirrorPairs_iff`). So the split that is put in by hand elsewhere in this file follows from
demands about our world. The number of colours is not asked for, but at least five places are, because families are
counted on five; with `q = 2` this leaves at least three colours, and what the demands exclude is more than three. The
demands are inputs: matter in complete antisymmetric tensors of all places, with a net number of families, light whose
charges add up to zero, heavy charged matter, and one Higgs field, a vector of the second force, that leaves no further
force. This was found after the answer was known. For pairs and single places, with at least three colours put in,
Gato-Rivera and Schellekens reach the same split from another demand on their one Higgs field, that it gives a mass to
every charged lepton (arXiv:1401.1782, sections 4.2.4 to 4.2.6). -/
theorem three_plus_two_iff {p q r : ℕ} (hr : p + q = 5 + r) {c : ℕ → ℤ} (hN : netFamilies c r ≠ 0) :
    (∃ (a : ℤ) (b : Fin q → ℤ) (h : Fin q), (a ≠ 0 ∨ ∃ j, b j ≠ 0) ∧ (p : ℤ) * a + ∑ j, b j = 0 ∧
        MirrorPairs c p a b ∧ LightAlone p a b h) ↔
      netSets c (r + 2) 1 = netSets c (r + 2) 2 ∧ p = 3 ∧ q = 2 := by
  constructor
  · rintro ⟨a, b, h, hne, h0, hM, hL⟩
    have hpq : 1 < p + q := by omega
    have hq : q = 2 := (lightAlone_iff hpq).mp ⟨a, b, h, hne, h0, hL⟩
    have hp : 3 ≤ p := by omega
    obtain ⟨hbal, h3, -⟩ := (mirrorPairs_iff hp hr hN h0 hne).mp hM
    exact ⟨hbal, h3, hq⟩
  · rintro ⟨hbal, rfl, rfl⟩
    obtain ⟨b, hb0, hb1⟩ : ∃ b : Fin 2 → ℤ, b 0 = -3 ∧ b 1 = 0 := ⟨![-3, 0], rfl, rfl⟩
    have h0 : ((3 : ℕ) : ℤ) * 1 + ∑ j, b j = 0 := by
      have h1 : ∑ j, b j = b 0 + b 1 := Fin.sum_univ_two b
      push_cast
      linarith
    have hM : MirrorPairs c 3 1 b := (mirrorPairs_iff le_rfl hr hN h0 (Or.inl one_ne_zero)).mpr
      ⟨hbal, rfl, 0, hb0.trans (by norm_num), Fin.forall_fin_two.2 ⟨fun h1 => absurd rfl h1, fun _ => hb1⟩⟩
    exact ⟨1, b, 1, Or.inl one_ne_zero, h0, hM, lightAlone_two (hb0.trans (by norm_num)) hb1⟩

/-- **Light with heavy charged matter alone does not exclude two colours.** For a strong force with two colours and
matter without a cubic anomaly, the charges `a` on the two coloured places, `−2a` on one other place and `0` on the rest
also leave nothing coloured or charged without a partner. So `mirrorPairs_iff` needs `p ≥ 3`. In `three_plus_two_iff`
the demand on the Higgs field takes care of this. -/
theorem two_colours_too {c : ℕ → ℤ} {r : ℕ} (hbal : netSets c (r + 2) 1 = netSets c (r + 2) 2) {a : ℤ}
    {b : Fin (r + 3) → ℤ} {j : Fin (r + 3)} (hj : b j = -(2 * a)) (hz : ∀ i, i ≠ j → b i = 0) :
    MirrorPairs c 2 a b := by
  rw [netSets_eq, netSets_eq] at hbal
  have key : ∀ (k : ℕ) (m : ℤ), netContent c a b k m =
      stepSum c (r + 2) k * (if (k : ℤ) * a = m then 1 else 0) +
        stepSum c (r + 2) (k + 1) * (if (k : ℤ) * a + -(2 * a) = m then 1 else 0) := fun k m => by
    rw [content_one hz k m, hj]
  refine ⟨fun k hk0 hk2 m => ?_, fun m => ?_⟩
  · obtain rfl : k = 1 := by omega
    change netContent c a b 1 m = netContent c a b 1 (-m)
    rw [key 1 m, key 1 (-m), show 1 + 1 = 2 from rfl, ← hbal]
    push_cast
    split_ifs <;> omega
  · rw [key 0 m, key 2 m, key 0 (-m), key 2 (-m), show 0 + 1 = 1 from rfl, ← hbal]
    simp only [Nat.cast_zero, Nat.cast_ofNat, zero_mul, zero_add, add_neg_cancel]
    split_ifs <;> omega

end ThreeColours

/-! ### Each kind of matter at most once -/

section OnceEach

private theorem once_step {c : ℕ → ℤ} (hc : ∀ k, c k = 0 ∨ c k = 1) (i j : ℕ) :
    c i - c j ∈ Finset.Icc (-1 : ℤ) 1 := by
  rw [Finset.mem_Icc]
  rcases hc i with h | h <;> rcases hc j with h' | h' <;> rw [h, h'] <;> norm_num

private theorem once_seven : ∀ a ∈ Finset.Icc (-1 : ℤ) 1, ∀ b ∈ Finset.Icc (-1 : ℤ) 1,
    ∀ d ∈ Finset.Icc (-1 : ℤ) 1, a + 3 * b + 2 * d = 0 → |b + d| ≤ 1 := by
  decide +kernel

private theorem once_eight : ∀ a ∈ Finset.Icc (-1 : ℤ) 1, ∀ b ∈ Finset.Icc (-1 : ℤ) 1,
    ∀ d ∈ Finset.Icc (-1 : ℤ) 1, a + 4 * b + 5 * d = 0 → |b + 2 * d| ≤ 1 := by
  decide +kernel

private theorem once_nine : ∀ a ∈ Finset.Icc (-1 : ℤ) 1, ∀ b ∈ Finset.Icc (-1 : ℤ) 1,
    ∀ d ∈ Finset.Icc (-1 : ℤ) 1, ∀ f ∈ Finset.Icc (-1 : ℤ) 1,
    a + 5 * b + 9 * d + 5 * f = 0 → |b + 3 * d + 2 * f| ≤ 1 := by
  decide +kernel

private theorem once_ten : ∀ a ∈ Finset.Icc (-1 : ℤ) 1, ∀ b ∈ Finset.Icc (-1 : ℤ) 1,
    ∀ d ∈ Finset.Icc (-1 : ℤ) 1, ∀ f ∈ Finset.Icc (-1 : ℤ) 1,
    a + 6 * b + 14 * d + 14 * f = 0 → |b + 4 * d + 5 * f| ≤ 1 := by
  decide +kernel

private theorem once_eleven : ∀ a ∈ Finset.Icc (-1 : ℤ) 1, ∀ b ∈ Finset.Icc (-1 : ℤ) 1,
    ∀ d ∈ Finset.Icc (-1 : ℤ) 1, ∀ f ∈ Finset.Icc (-1 : ℤ) 1, ∀ g ∈ Finset.Icc (-1 : ℤ) 1,
    a + 7 * b + 20 * d + 28 * f + 14 * g = 0 →
      |b + 5 * d + 9 * f + 5 * g| ≤ 1 ∨ |b + 5 * d + 9 * f + 5 * g| = 3 := by
  decide +kernel

/-- **If each kind of matter may occur at most once and the cubic anomaly cancels, the first world with more than one
family has eleven places and exactly three families.** Matter lives on sets of places and is all written as
left-handed, and every size of set is used at most once (`c k` is `0` or `1`). Then, without a cubic anomaly, five to
ten places carry at most one net family, and on eleven places a net number above one is three. The rule is Georgi's
third law for unified theories of flavour (Nucl. Phys. B 156 (1979) 126; quoted in arXiv:2307.07921, section 3.1), and
his world on eleven places is the example of `once_each_eleven`. Frampton notes, after Georgi, that the rule gives a
unique model with two to eight families, and that it has three (Phys. Lett. B 89 (1980) 352). The rule is a matter of
taste and not a law of nature, and "more than one family" is asked for. No claim of novelty is made. -/
theorem once_each_gives_three {r : ℕ} (hr : r ≤ 6) {c : ℕ → ℤ} (hc : ∀ k, c k = 0 ∨ c k = 1)
    (hbal : netSets c (r + 2) 1 = netSets c (r + 2) 2) (hN : 1 < |netFamilies c r|) :
    r = 6 ∧ |netFamilies c r| = 3 := by
  have he := once_step hc
  have hb := (families_complete c r).mp hbal
  rw [netFamilies, netSets_eq, netSets_eq, netSets_eq, netSets_eq] at hb
  rw [netFamilies, netSets_eq, netSets_eq] at hN ⊢
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h1 : stepSum c 0 2 - stepSum c 0 3 = c 2 - c 3 := rfl
    rw [h1] at hN
    exact absurd hN (not_lt.mpr (abs_le.mpr (Finset.mem_Icc.mp (he 2 3))))
  · have h1 : stepSum c 1 2 - stepSum c 1 3 = c 2 - c 4 := by
      simp only [stepSum_succ, stepSum_zero, Nat.reduceAdd]
      ring
    rw [h1] at hN
    exact absurd hN (not_lt.mpr (abs_le.mpr (Finset.mem_Icc.mp (he 2 4))))
  · have h1 : stepSum c 2 2 - stepSum c 2 3 = (c 2 - c 5) + (c 3 - c 4) := by
      simp only [stepSum_succ, stepSum_zero, Nat.reduceAdd]
      ring
    have h2 : (c 1 - c 6) + 3 * (c 2 - c 5) + 2 * (c 3 - c 4) = 0 := by
      simp only [stepSum_succ, stepSum_zero, Nat.reduceAdd] at hb
      linear_combination (-1) * hb
    rw [h1] at hN
    exact absurd hN (not_lt.mpr (once_seven _ (he 1 6) _ (he 2 5) _ (he 3 4) h2))
  · have h1 : stepSum c 3 2 - stepSum c 3 3 = (c 2 - c 6) + 2 * (c 3 - c 5) := by
      simp only [stepSum_succ, stepSum_zero, Nat.reduceAdd]
      ring
    have h2 : (c 1 - c 7) + 4 * (c 2 - c 6) + 5 * (c 3 - c 5) = 0 := by
      simp only [stepSum_succ, stepSum_zero, Nat.reduceAdd] at hb
      linear_combination (-1) * hb
    rw [h1] at hN
    exact absurd hN (not_lt.mpr (once_eight _ (he 1 7) _ (he 2 6) _ (he 3 5) h2))
  · have h1 : stepSum c 4 2 - stepSum c 4 3 = (c 2 - c 7) + 3 * (c 3 - c 6) + 2 * (c 4 - c 5) := by
      simp only [stepSum_succ, stepSum_zero, Nat.reduceAdd]
      ring
    have h2 : (c 1 - c 8) + 5 * (c 2 - c 7) + 9 * (c 3 - c 6) + 5 * (c 4 - c 5) = 0 := by
      simp only [stepSum_succ, stepSum_zero, Nat.reduceAdd] at hb
      linear_combination (-1) * hb
    rw [h1] at hN
    exact absurd hN (not_lt.mpr (once_nine _ (he 1 8) _ (he 2 7) _ (he 3 6) _ (he 4 5) h2))
  · have h1 : stepSum c 5 2 - stepSum c 5 3 = (c 2 - c 8) + 4 * (c 3 - c 7) + 5 * (c 4 - c 6) := by
      simp only [stepSum_succ, stepSum_zero, Nat.reduceAdd]
      ring
    have h2 : (c 1 - c 9) + 6 * (c 2 - c 8) + 14 * (c 3 - c 7) + 14 * (c 4 - c 6) = 0 := by
      simp only [stepSum_succ, stepSum_zero, Nat.reduceAdd] at hb
      linear_combination (-1) * hb
    rw [h1] at hN
    exact absurd hN (not_lt.mpr (once_ten _ (he 1 9) _ (he 2 8) _ (he 3 7) _ (he 4 6) h2))
  · have h1 : stepSum c 6 2 - stepSum c 6 3 =
        (c 2 - c 9) + 5 * (c 3 - c 8) + 9 * (c 4 - c 7) + 5 * (c 5 - c 6) := by
      simp only [stepSum_succ, stepSum_zero, Nat.reduceAdd]
      ring
    have h2 : (c 1 - c 10) + 7 * (c 2 - c 9) + 20 * (c 3 - c 8) + 28 * (c 4 - c 7) + 14 * (c 5 - c 6) = 0 := by
      simp only [stepSum_succ, stepSum_zero, Nat.reduceAdd] at hb
      linear_combination (-1) * hb
    rw [h1] at hN ⊢
    refine ⟨rfl, ?_⟩
    rcases once_eleven _ (he 1 10) _ (he 2 9) _ (he 3 8) _ (he 4 7) _ (he 5 6) h2 with h3 | h3
    · exact absurd hN (not_lt.mpr h3)
    · exact h3

/-- **Georgi's world with three families.** On eleven places the sets of four, eight, nine and ten places, each used
once (`330 + 165 + 55 + 11 = 561` states), cancel the cubic anomaly and carry three net families: the `10` of `SU(5)`
occurs sixteen times and its mirror image thirteen times. -/
theorem once_each_eleven : ∃ c : ℕ → ℤ, (∀ k, c k = 0 ∨ c k = 1) ∧
    netSets c (6 + 2) 1 = netSets c (6 + 2) 2 ∧ netFamilies c 6 = 3 ∧ netSets c 6 2 = 16 ∧ netSets c 6 3 = 13 := by
  refine ⟨fun k => if k = 4 ∨ k = 8 ∨ k = 9 ∨ k = 10 then 1 else 0, fun k => ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : k = 4 ∨ k = 8 ∨ k = 9 ∨ k = 10
    · exact Or.inr (ite_eq_left h)
    · exact Or.inl (ite_eq_right h)
  · rw [netSets_eq, netSets_eq]
    decide +kernel
  · rw [netFamilies, netSets_eq, netSets_eq]
    decide +kernel
  · rw [netSets_eq]
    decide +kernel
  · rw [netSets_eq]
    decide +kernel

end OnceEach

/-! ### Two hidden directions: which split, and families in threes -/

section HiddenDirections

/-- **The fourth-power total of the charges.** The places are cut into a block of `p` places with the charges `x i` and
a block of `q` places with the charges `y j`. In six dimensions a particle is right- or left-handed, and its
antiparticle is alike. The whole numbers `u`, `m`, `w`, `d`, `l` count right-handed minus left-handed kinds of matter:
pairs inside the first block, mixed pairs, pairs inside the second block, and opposite single places of the first and of
the second block; for `3 + 2` these are `u^c`, `Q`, `e^c`, `d^c` and `L`. When the forces extend into two hidden
directions, this total is the anomaly of the forces (textbook). -/
def fourthTotal {p q : ℕ} (u m w d l : ℤ) (x : Fin p → ℤ) (y : Fin q → ℤ) : ℤ :=
  u * (∑ i : Fin p, ∑ j : Fin p, if i < j then (x i + x j) ^ 4 else 0) + m * (∑ i, ∑ j, (x i + y j) ^ 4) +
    w * (∑ i : Fin q, ∑ j : Fin q, if i < j then (y i + y j) ^ 4 else 0) + d * (∑ i, x i ^ 4) + l * ∑ j, y j ^ 4

/-- **What string-like fields can cancel.** These are antisymmetric tensor fields, the kind that strings couple to.
They can cancel an anomaly that is made of products of two quadratic totals (the mechanism of Green and Schwarz). For
charges that add up to zero over all places the quadratic totals of the forces are `∑ x²`, `∑ y²` and `(∑ x)²`. The
condition says that a multiple `k ≠ 0` of the fourth-power total is a combination of such products with whole-number
factors. Both sides are polynomials, so whole-number charges are enough to test it. -/
def FourthSplits (p q : ℕ) (u m w d l : ℤ) : Prop :=
  ∃ k : ℤ, k ≠ 0 ∧ ∃ A B C D E F : ℤ, ∀ (x : Fin p → ℤ) (y : Fin q → ℤ), ∑ i, x i + ∑ j, y j = 0 →
    k * fourthTotal u m w d l x y =
      A * (∑ i, x i ^ 2) ^ 2 + B * (∑ i, x i ^ 2) * (∑ j, y j ^ 2) + C * (∑ j, y j ^ 2) ^ 2 +
        (∑ i, x i) ^ 2 * (D * (∑ i, x i ^ 2) + E * ∑ j, y j ^ 2) + F * (∑ i, x i) ^ 4

/-- **The printed conditions for two hidden directions.** String-like fields can cancel the anomaly (`FourthSplits`),
and for a block of two or of three places the net number of doublets or of triplets is a multiple of six: in six
dimensions `SU(2)` and `SU(3)` have gauge transformations that cannot be reached step by step, and they must not change
the theory (arXiv:hep-ph/0102010, eq. (3); arXiv:hep-ph/0108094, eqs. (3.2a) and (3.2b)). A pair inside a block of three
is an antitriplet and counts like a triplet. Two conditions with gravity are left out. Gravity asks for as many
right-handed as left-handed particles, and partners that feel no force can always supply that. The mixed anomaly of
gravity and the forces can be cancelled by the string-like fields too (arXiv:hep-ph/0108094, section III A); the first
paper lets it cancel within a family, which asks for more: opposite handedness of `L` and `e^c`. -/
def HiddenBalance (p q : ℕ) (u m w d l : ℤ) : Prop :=
  FourthSplits p q u m w d l ∧ (p = 2 → (6 : ℤ) ∣ q * m + d) ∧ (q = 2 → (6 : ℤ) ∣ p * m + l) ∧
    (p = 3 → (6 : ℤ) ∣ q * m + u + d) ∧ (q = 3 → (6 : ℤ) ∣ p * m + w + l)

/-- A sum of five kinds of terms, taken apart. -/
private theorem fourth_parts {p : ℕ} (x : Fin p → ℤ) (a b c d e : ℤ) :
    ∑ i, (x i ^ 4 * a + 4 * x i ^ 3 * b + 6 * x i ^ 2 * c + 4 * x i * d + e) =
      (∑ i, x i ^ 4) * a + 4 * (∑ i, x i ^ 3) * b + 6 * (∑ i, x i ^ 2) * c + 4 * (∑ i, x i) * d + p * e := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

/-- The fourth powers of all sums of one charge from each list. -/
private theorem mixed_fourth {p q : ℕ} (x : Fin p → ℤ) (y : Fin q → ℤ) :
    ∑ i, ∑ j, (x i + y j) ^ 4 =
      q * (∑ i, x i ^ 4) + 4 * (∑ i, x i ^ 3) * (∑ j, y j) + 6 * (∑ i, x i ^ 2) * (∑ j, y j ^ 2) +
        4 * (∑ i, x i) * (∑ j, y j ^ 3) + p * ∑ j, y j ^ 4 := by
  have h0 : ∑ _j : Fin q, (1 : ℤ) = q := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h1 : ∀ i, ∑ j, (x i + y j) ^ 4 = x i ^ 4 * ∑ _j : Fin q, (1 : ℤ) + 4 * x i ^ 3 * ∑ j, y j +
      6 * x i ^ 2 * ∑ j, y j ^ 2 + 4 * x i * ∑ j, y j ^ 3 + ∑ j, y j ^ 4 := by
    intro i
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun i _ => h1 i, fourth_parts x, h0]
  ring

/-- The fourth powers of all sums of two charges from one list. -/
private theorem pair_fourth {n : ℕ} (x : Fin n → ℤ) :
    ∑ i : Fin n, ∑ j : Fin n, (if i < j then (x i + x j) ^ 4 else 0) =
      ((n : ℤ) - 8) * (∑ i, x i ^ 4) + 4 * (∑ i, x i) * (∑ i, x i ^ 3) + 3 * (∑ i, x i ^ 2) ^ 2 := by
  have h1 : ∀ i j : Fin n, (x i + x j) ^ 4 = (if i < j then (x i + x j) ^ 4 else 0) +
      (if j < i then (x j + x i) ^ 4 else 0) + if i = j then 16 * x i ^ 4 else 0 := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · rw [ite_eq_left h, ite_eq_right (lt_asymm h), ite_eq_right h.ne, add_zero, add_zero]
    · rw [ite_eq_right h.not_lt, ite_eq_right h.not_gt, ite_eq_left h, h]
      ring
    · rw [ite_eq_right (lt_asymm h), ite_eq_left h, ite_eq_right h.ne']
      ring
  have h2 : ∑ i, ∑ j, (x i + x j) ^ 4 =
      2 * (∑ i : Fin n, ∑ j : Fin n, if i < j then (x i + x j) ^ 4 else 0) + 16 * ∑ i, x i ^ 4 := by
    have h3 : ∑ i : Fin n, ∑ j : Fin n, (if j < i then (x j + x i) ^ 4 else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then (x i + x j) ^ 4 else 0 := Finset.sum_comm
    have h4 : ∑ i : Fin n, ∑ j : Fin n, (if i = j then 16 * x i ^ 4 else 0) = 16 * ∑ i, x i ^ 4 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
    have h5 : ∀ i : Fin n, ∑ j, (x i + x j) ^ 4 = ∑ j : Fin n, (if i < j then (x i + x j) ^ 4 else 0) +
        ∑ j : Fin n, (if j < i then (x j + x i) ^ 4 else 0) +
          ∑ j : Fin n, if i = j then 16 * x i ^ 4 else 0 := by
      intro i
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => h1 i j
    rw [Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_add_distrib, Finset.sum_add_distrib, h3, h4]
    ring
  have h6 := mixed_fourth x x
  have h7 : 2 * ∑ i : Fin n, ∑ j : Fin n, (if i < j then (x i + x j) ^ 4 else 0) =
      2 * (((n : ℤ) - 8) * (∑ i, x i ^ 4) + 4 * (∑ i, x i) * (∑ i, x i ^ 3) + 3 * (∑ i, x i ^ 2) ^ 2) := by
    linear_combination h6 - h2
  exact mul_left_cancel₀ two_ne_zero h7

/-- The fourth-power total in terms of the power sums of the two blocks. -/
private theorem fourthTotal_eq {p q : ℕ} (u m w d l : ℤ) (x : Fin p → ℤ) (y : Fin q → ℤ) :
    fourthTotal u m w d l x y =
      (u * ((p : ℤ) - 8) + m * q + d) * (∑ i, x i ^ 4) + 4 * (u * (∑ i, x i) + m * ∑ j, y j) * (∑ i, x i ^ 3) +
        3 * u * (∑ i, x i ^ 2) ^ 2 + 6 * m * (∑ i, x i ^ 2) * (∑ j, y j ^ 2) +
        4 * (m * (∑ i, x i) + w * ∑ j, y j) * (∑ j, y j ^ 3) + 3 * w * (∑ j, y j ^ 2) ^ 2 +
        (m * p + w * ((q : ℤ) - 8) + l) * ∑ j, y j ^ 4 := by
  rw [fourthTotal, pair_fourth x, pair_fourth y, mixed_fourth x y]
  ring

/-- Two lists of charges of the first block with the square totals `2` and `4`, but the fourth-power totals `2` and `4`
instead of `2` and `8`: no product of quadratic totals can follow this, so the number in front of the fourth-power total
of the first block has to vanish. -/
private theorem no_fourth {p q : ℕ} {u m w d l : ℤ} (h : FourthSplits p q u m w d l) (x x' : Fin p → ℤ)
    (h1 : ∑ i, x i = 0) (h2 : ∑ i, x i ^ 2 = 2) (h4 : ∑ i, x i ^ 4 = 2) (k1 : ∑ i, x' i = 0)
    (k2 : ∑ i, x' i ^ 2 = 4) (k4 : ∑ i, x' i ^ 4 = 4) : u * ((p : ℤ) - 8) + m * q + d = 0 := by
  obtain ⟨k, hk, A, B, C, D, E, F, hT⟩ := h
  obtain ⟨y, hy⟩ : ∃ y : Fin q → ℤ, ∀ j, y j = 0 := ⟨fun _ => 0, fun _ => rfl⟩
  have y1 : ∑ j, y j = 0 := Finset.sum_eq_zero fun j _ => hy j
  have y2 : ∑ j, y j ^ 2 = 0 := Finset.sum_eq_zero fun j _ => by rw [hy, zero_pow two_ne_zero]
  have y3 : ∑ j, y j ^ 3 = 0 := Finset.sum_eq_zero fun j _ => by rw [hy, zero_pow three_ne_zero]
  have y4 : ∑ j, y j ^ 4 = 0 := Finset.sum_eq_zero fun j _ => by rw [hy, zero_pow four_ne_zero]
  have e1 := hT x y (by rw [h1, y1, add_zero])
  have e2 := hT x' y (by rw [k1, y1, add_zero])
  rw [fourthTotal_eq, h1, h2, h4, y1, y2, y3, y4] at e1
  rw [fourthTotal_eq, k1, k2, k4, y1, y2, y3, y4] at e2
  have h5 : 4 * (k * (u * ((p : ℤ) - 8) + m * q + d)) = 0 := by linear_combination 4 * e1 - e2
  have h6 := (mul_eq_zero.mp h5).resolve_left (by norm_num)
  exact (mul_eq_zero.mp h6).resolve_left hk

/-- Two lists of charges for `3 + 2` with equal quadratic totals: they fix the relation between `u`, `m` and `d`. -/
private theorem three_two_relation {u m w d l : ℤ} (h : FourthSplits 3 2 u m w d l) (x x' : Fin 3 → ℤ)
    (y y' : Fin 2 → ℤ)
    (hx : ∑ i, x i = 3 ∧ ∑ i, x i ^ 2 = 9 ∧ ∑ i, x i ^ 3 = 15 ∧ ∑ i, x i ^ 4 = 33)
    (hy : ∑ j, y j = -3 ∧ ∑ j, y j ^ 2 = 9 ∧ ∑ j, y j ^ 3 = -27 ∧ ∑ j, y j ^ 4 = 81)
    (hx' : ∑ i, x' i = -3 ∧ ∑ i, x' i ^ 2 = 9 ∧ ∑ i, x' i ^ 3 = -27 ∧ ∑ i, x' i ^ 4 = 81)
    (hy' : ∑ j, y' j = 3 ∧ ∑ j, y' j ^ 2 = 9 ∧ ∑ j, y' j ^ 3 = 27 ∧ ∑ j, y' j ^ 4 = 81) : d = 2 * u + m := by
  obtain ⟨k, hk, A, B, C, D, E, F, hT⟩ := h
  obtain ⟨a1, a2, a3, a4⟩ := hx
  obtain ⟨b1, b2, b3, b4⟩ := hy
  obtain ⟨a1', a2', a3', a4'⟩ := hx'
  obtain ⟨b1', b2', b3', b4'⟩ := hy'
  have e1 := hT x y (by linarith)
  have e2 := hT x' y' (by linarith)
  rw [fourthTotal_eq, a1, a2, a3, a4, b1, b2, b3, b4] at e1
  rw [fourthTotal_eq, a1', a2', a3', a4', b1', b2', b3', b4'] at e2
  push_cast at e1 e2
  have h5 : 48 * (k * (2 * u + m - d)) = 0 := by linear_combination e1 - e2
  have h6 := (mul_eq_zero.mp h5).resolve_left (by norm_num)
  have h7 := (mul_eq_zero.mp h6).resolve_left hk
  linarith

/-- Three numbers: the fourth power sum follows from the first three (Newton). -/
private theorem newton_three (x : Fin 3 → ℤ) : 6 * ∑ i, x i ^ 4 =
    (∑ i, x i) ^ 4 - 6 * (∑ i, x i) ^ 2 * (∑ i, x i ^ 2) + 3 * (∑ i, x i ^ 2) ^ 2 +
      8 * (∑ i, x i) * ∑ i, x i ^ 3 := by
  simp only [Fin.sum_univ_three]
  ring

/-- Two numbers: the third and the fourth power sum follow from the first two (Newton). -/
private theorem newton_two (y : Fin 2 → ℤ) :
    2 * ∑ j, y j ^ 3 = 3 * (∑ j, y j) * (∑ j, y j ^ 2) - (∑ j, y j) ^ 3 ∧
      2 * ∑ j, y j ^ 4 = (∑ j, y j ^ 2) ^ 2 + 2 * (∑ j, y j) ^ 2 * (∑ j, y j ^ 2) - (∑ j, y j) ^ 4 := by
  simp only [Fin.sum_univ_two]
  constructor <;> ring

/-- **For `3 + 2` the printed conditions are three relations between whole numbers.** The part of the anomaly that
string-like fields cannot cancel is absent exactly when `d = 2 u + m`: with all quarks written as colour triplets, the
right-handed and the left-handed ones then carry the same total hypercharge (arXiv:hep-ph/0108094, section III A). The
net number of weak doublets, `3 m + l`, and the net number of colour triplets, `2 m + u + d`, are multiples of six. -/
theorem hidden_three_two_iff {u m w d l : ℤ} :
    HiddenBalance 3 2 u m w d l ↔ d = 2 * u + m ∧ (6 : ℤ) ∣ 3 * m + l ∧ (6 : ℤ) ∣ 2 * m + u + d := by
  constructor
  · rintro ⟨h, -, h2, h3, -⟩
    refine ⟨three_two_relation h ![2, 2, -1] ![0, 0, -3] ![-3, 0] ![3, 0] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel), ?_, ?_⟩
    · exact_mod_cast h2 rfl
    · exact_mod_cast h3 rfl
  · rintro ⟨hd, h2, h3⟩
    refine ⟨⟨6, by norm_num, 9 * u + 9 * m, 36 * m, 9 * m + 3 * l, 18 * u - 18 * m, 6 * l - 18 * m,
      6 * m + 6 * w - 3 * u - 3 * l, fun x y hxy => ?_⟩, fun h => absurd h (by norm_num),
      fun _ => by exact_mod_cast h2, fun _ => by exact_mod_cast h3, fun h => absurd h (by norm_num)⟩
    have ht : ∑ j, y j = -∑ i, x i := by linarith
    have n4 := newton_three x
    obtain ⟨m3, m4⟩ := newton_two y
    rw [ht] at m3 m4
    rw [fourthTotal_eq, hd, ht]
    push_cast
    linear_combination (3 * m - 3 * u) * n4 + 12 * ((m - w) * ∑ i, x i) * m3 + 3 * (3 * m - 6 * w + l) * m4

/-- **With two hidden directions, alike families on five places in two blocks need the split `3 + 2` and come in
threes.** Take `N > 0` families that are exactly alike, each made of pairs and opposite single places, with one
handedness (`1` or `−1`) for each of the five kinds of matter. For five places in two blocks of `p ≥ q`, the printed
conditions can be met exactly for `3 + 2` and a multiple of three. For `5 + 0` and `4 + 1` the fourth-power total of the
larger block is always left over. Dobrescu and Poppitz found the multiple of three and proposed it as the reason for
three families (arXiv:hep-ph/0102010); Borghini, Gouverneur and Tytgat found that such `SU(5)` families do not pass,
while three unlike ones do (arXiv:hep-ph/0108094, eqs. (3.6) and (3.7)). No claim of novelty is made. Much is put in:
two hidden directions, which nobody has seen, forces and matter that extend into them, a cut into two blocks, no other
matter that feels the forces, and families that are exactly alike (`hidden_two_unlike`). Six families pass as well, so
this does not derive the number three. -/
theorem hidden_directions_iff {p q N : ℕ} (h : p + q = 5) (hpq : q ≤ p) (hN : 0 < N) :
    (∃ u m w d l : ℤ, (u = 1 ∨ u = -1) ∧ (m = 1 ∨ m = -1) ∧ (w = 1 ∨ w = -1) ∧ (d = 1 ∨ d = -1) ∧
        (l = 1 ∨ l = -1) ∧ HiddenBalance p q (N * u) (N * m) (N * w) (N * d) (N * l)) ↔
      p = 3 ∧ q = 2 ∧ 3 ∣ N := by
  constructor
  · rintro ⟨u, m, w, d, l, hu, hm, -, hd, hl, hb⟩
    have hc : p = 5 ∧ q = 0 ∨ p = 4 ∧ q = 1 ∨ p = 3 ∧ q = 2 := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso
      have e := no_fourth hb.1 ![1, -1, 0, 0, 0] ![1, 1, -1, -1, 0] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      push_cast at e
      rcases hu with rfl | rfl <;> rcases hd with rfl | rfl <;> omega
    · exfalso
      have e := no_fourth hb.1 ![1, -1, 0, 0] ![1, 1, -1, -1] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      push_cast at e
      rcases hu with rfl | rfl <;> rcases hm with rfl | rfl <;> rcases hd with rfl | rfl <;> omega
    · refine ⟨rfl, rfl, ?_⟩
      obtain ⟨-, h1, -⟩ := hidden_three_two_iff.mp hb
      rcases hm with rfl | rfl <;> rcases hl with rfl | rfl <;> omega
  · rintro ⟨rfl, rfl, k, rfl⟩
    refine ⟨-1, 1, 1, -1, -1, Or.inr rfl, Or.inl rfl, Or.inl rfl, Or.inr rfl, Or.inr rfl,
      hidden_three_two_iff.mpr ⟨?_, ⟨(k : ℤ), ?_⟩, ⟨0, ?_⟩⟩⟩ <;> push_cast <;> ring

/-- **Unlike families need not come in threes.** Two families that agree in the handedness of every quark field and
differ in that of every lepton field pass the printed conditions: `u = d = −2`, `m = 2`, and the leptons drop out. The
example is in arXiv:hep-ph/0102010, page 5. -/
theorem hidden_two_unlike : HiddenBalance 3 2 (-2) 2 0 (-2) 0 :=
  hidden_three_two_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩

end HiddenDirections

/-! ### Twisted colour: copies in threes, and why nothing measurable needs them -/

section TwistedColour

/-- **A division algebra acts only on spaces of the right size.** If a division algebra `D` over a field `E` acts on a
vector space `M` over `E`, the dimension of `D` divides that of `M` (where Mathlib counts an infinite dimension as `0`).
So a division algebra of dimension nine does not act on a space of dimension five. -/
theorem twisted_dim_dvd (E D M : Type*) [Field E] [DivisionRing D] [Algebra E D] [AddCommGroup M] [Module E M]
    [Module D M] [IsScalarTower E D M] : Module.finrank E D ∣ Module.finrank E M :=
  ⟨Module.finrank D M, (Module.finrank_mul_finrank E D M).symm⟩

/-- **Under twisted colour a quark field with components in the number field comes in multiples of three copies.** Over
an imaginary quadratic field `E` the group `SU(3)` has forms other than the matrices with entries in `E`: take a
division algebra `D` of dimension nine over `E` with a suitable involution, and in it the elements that the involution
inverts and whose reduced norm is one. Over the real numbers such forms cannot be told apart from the usual one
(textbook). Suppose that `N` copies of a colour triplet have components in `E`, that is, that they form a space of
dimension `3 N` over `E` on which `D` acts. Then `3 ∣ N`. For `n` colours and a division algebra of dimension `n²` the
number of copies is a multiple of `n`, so the three is that of the colours. With the Standard Model's hypercharges the
anomalies carry the factor over to the leptons (`copies_equal`). -/
theorem twisted_copies_dvd (E D M : Type*) [Field E] [DivisionRing D] [Algebra E D] [AddCommGroup M] [Module E M]
    [Module D M] [IsScalarTower E D M] {n N : ℕ} (hn : 0 < n) (hD : Module.finrank E D = n * n)
    (hM : Module.finrank E M = n * N) : n ∣ N := by
  have h := twisted_dim_dvd E D M
  rw [hD, hM] at h
  exact Nat.dvd_of_mul_dvd_mul_left hn h

/-- If `a` is not of the form `b σ(b) σ²(b)`, a power `a ^ m` has this form only for `3 ∣ m`. -/
private theorem three_dvd_of_norm_pow {L : Type*} [Field L] (σ : L →+* L) {a : L} (ha0 : a ≠ 0) (ha : σ a = a)
    (hnorm : ∀ b : L, b * σ b * σ (σ b) ≠ a) {d : L} {m : ℕ} (h : d * σ d * σ (σ d) = a ^ m) : 3 ∣ m := by
  by_contra h3
  have hfix : ∀ i : ℕ, σ (a ^ i) = a ^ i := fun i => by rw [map_pow, ha]
  obtain ⟨j, hj⟩ : ∃ j, m = 3 * j + 1 ∨ m = 3 * j + 2 := ⟨m / 3, by omega⟩
  rcases hj with rfl | rfl
  · refine hnorm (d * (a ^ j)⁻¹) ?_
    have h1 : σ (a ^ j)⁻¹ = (a ^ j)⁻¹ := by rw [map_inv₀, hfix]
    rw [map_mul, map_mul, h1, h1]
    calc d * (a ^ j)⁻¹ * (σ d * (a ^ j)⁻¹) * (σ (σ d) * (a ^ j)⁻¹)
        = d * σ d * σ (σ d) * (a ^ j)⁻¹ ^ 3 := by ring
      _ = a * (a ^ j * (a ^ j)⁻¹) ^ 3 := by rw [h]; ring
      _ = a := by rw [mul_inv_cancel₀ (pow_ne_zero j ha0), one_pow, mul_one]
  · refine hnorm (a ^ (j + 1) * d⁻¹) ?_
    have hd : d * σ d * σ (σ d) ≠ 0 := by rw [h]; exact pow_ne_zero _ ha0
    rw [map_mul, map_mul, hfix, hfix, map_inv₀, map_inv₀]
    calc a ^ (j + 1) * d⁻¹ * (a ^ (j + 1) * (σ d)⁻¹) * (a ^ (j + 1) * (σ (σ d))⁻¹)
        = a ^ (3 * j + 2) * (d * σ d * σ (σ d))⁻¹ * a := by ring
      _ = a := by rw [← h, mul_inv_cancel₀ hd, one_mul]

/-- For a number of copies divisible by three, every scalar is the cube of a matrix with entries `0`, `1` and `c`. -/
private theorem exists_cube_root_matrix {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (h : 3 ∣ Fintype.card ι) (c : R) :
    ∃ S : Matrix ι ι R, S * S * S = c • (1 : Matrix ι ι R) ∧ ∀ i j, S i j = 0 ∨ S i j = 1 ∨ S i j = c := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨e⟩ : Nonempty (ι ≃ Fin 3 × Fin m) :=
    ⟨Fintype.equivOfCardEq (by rw [hm, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])⟩
  obtain ⟨P, hP, hP'⟩ : ∃ P : Matrix (Fin 3) (Fin 3) R, P * P * P = c • (1 : Matrix (Fin 3) (Fin 3) R) ∧
      ∀ i j, P i j = 0 ∨ P i j = 1 ∨ P i j = c := by
    refine ⟨!![0, 0, c; 1, 0, 0; 0, 1, 0], ?_, ?_⟩
    · have hsq : (!![0, 0, c; 1, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) R) * !![0, 0, c; 1, 0, 0; 0, 1, 0] =
          !![0, c, 0; 0, 0, c; 1, 0, 0] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
      rw [hsq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp
  have hB : (Matrix.blockDiagonal fun _ : Fin m => P) * (Matrix.blockDiagonal fun _ : Fin m => P) *
      (Matrix.blockDiagonal fun _ : Fin m => P) = c • (1 : Matrix (Fin 3 × Fin m) (Fin 3 × Fin m) R) := by
    rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one,
      ← Matrix.blockDiagonal_smul]
    exact congrArg Matrix.blockDiagonal (funext fun _ => hP)
  have h1 : (c • (1 : Matrix (Fin 3 × Fin m) (Fin 3 × Fin m) R)).submatrix e e =
      c • (1 : Matrix (Fin 3 × Fin m) (Fin 3 × Fin m) R).submatrix e e := rfl
  refine ⟨(Matrix.blockDiagonal fun _ : Fin m => P).submatrix e e, ?_, fun i j => ?_⟩
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hB, h1, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_apply, Matrix.blockDiagonal_apply]
    split_ifs
    · exact hP' _ _
    · exact Or.inl rfl

/-- **The mechanism and the objection in one formula.** Let `σ` be an endomorphism of a field `L`; in the application it
generates the symmetries of a cyclic extension `L` of degree three of the number field `E`. Let `a ≠ 0` with `σ a = a`
not be of the form `b σ(b) σ²(b)`; such an `a` twists the algebra of the 3×3 matrices over `E` into a division algebra
(cyclic algebras, textbook). For `N` copies of a space of states of `k` quarks to have components in `E`, a matrix `S`
of size `N` over `L` is needed with `S σ(S) σ²(S) = a^k`, up to the sign of the exponent (descent, textbook). It exists
exactly when `3 ∣ k N`. For single quarks, `k = 1`, the copies come in threes. For three quarks, `k = 3`, one copy is
enough, and every state without net colour has a multiple of three quarks. (An example without physics: with `σ` the
identity of `ℚ` and `a = 2`, the number `2^k` is the cube of a rational `N × N` matrix exactly when `3 ∣ k N`.) -/
theorem twisted_descent_iff {L ι : Type*} [Field L] [Fintype ι] [DecidableEq ι] (σ : L →+* L) {a : L} (ha0 : a ≠ 0)
    (ha : σ a = a) (hnorm : ∀ b : L, b * σ b * σ (σ b) ≠ a) (k : ℕ) :
    (∃ S : Matrix ι ι L, S * S.map σ * (S.map σ).map σ = a ^ k • (1 : Matrix ι ι L)) ↔ 3 ∣ k * Fintype.card ι := by
  constructor
  · rintro ⟨S, hS⟩
    have h := congrArg Matrix.det hS
    have h1 : (S.map σ).det = σ S.det := by rw [RingHom.map_det, RingHom.mapMatrix_apply]
    have h2 : ((S.map σ).map σ).det = σ (σ S.det) := by rw [← h1, RingHom.map_det, RingHom.mapMatrix_apply]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, ← pow_mul, h1, h2] at h
    exact three_dvd_of_norm_pow σ ha0 ha hnorm h
  · intro h
    obtain ⟨S, hS, hfix⟩ : ∃ S : Matrix ι ι L, S * S * S = a ^ k • (1 : Matrix ι ι L) ∧ S.map σ = S := by
      rcases Nat.prime_three.dvd_mul.mp h with hk | hn
      · obtain ⟨j, rfl⟩ := hk
        refine ⟨a ^ j • 1, ?_, ?_⟩
        · simp only [Matrix.smul_mul, Matrix.one_mul, smul_smul]
          exact congrArg (fun x : L => x • (1 : Matrix ι ι L)) (by ring)
        · ext x y
          rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, ha, Matrix.one_apply]
          split_ifs
          · rw [map_one]
          · rw [map_zero]
      · obtain ⟨S, hS, hS'⟩ := exists_cube_root_matrix hn (a ^ k)
        refine ⟨S, hS, ?_⟩
        ext i j
        rw [Matrix.map_apply]
        rcases hS' i j with h' | h' | h'
        · rw [h', map_zero]
        · rw [h', map_one]
        · rw [h', map_pow, ha]
    exact ⟨S, by rw [hfix, hfix, hS]⟩

/-- **What can be measured needs only one family.** Let `W` be a square matrix, for example the product of the links
along a closed loop, or the lattice Dirac operator of one family with its indices for colour, spin, weak force and
site. If a ring map `r` carries `W` to `T W T⁻¹`, then `r` fixes the determinant and the trace of `W`. For twisted
colour the map `σ` turns every link into the same link after one change of basis `T` of the colours, the same at every
site (cyclic algebras, textbook), and sums and products of such matrices behave in the same way. So the traces of closed
loops and the determinants lie in the number field for a single family already. The multiple of three in
`twisted_copies_dvd` rests on a demand on the components of the quark field, which nobody can measure. -/
theorem twisted_weights_fixed {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (r : R →+* R)
    (T : (Matrix ι ι R)ˣ) {W : Matrix ι ι R}
    (h : W.map r = (T : Matrix ι ι R) * W * ((T⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) :
    r W.det = W.det ∧ r W.trace = W.trace := by
  constructor
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, h, Matrix.det_units_conj]
  · rw [AddMonoidHom.map_trace, h, Matrix.trace_units_conj]

end TwistedColour

/-! ### Whole-number light rays: families in twos without them, and one number field for spin and charge -/

section LightRays

/-- If `Y² = s² · 1` with `s ≠ 0`, the trace of `Y` is a whole number times `s`: the eigenvalues are `s` and `−s`. -/
private theorem trace_of_mul_self {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] {Y : Matrix ι ι K}
    {s : K} (hs : s ≠ 0) (hY : Y * Y = (s * s) • (1 : Matrix ι ι K)) : ∃ k : ℤ, Y.trace = k * s := by
  have h20 : (2 : K) ≠ 0 := two_ne_zero
  have hZZ : s⁻¹ • Y * (s⁻¹ • Y) = 1 := by
    have e : s⁻¹ * s⁻¹ * (s * s) = 1 := by rw [mul_mul_mul_comm, inv_mul_cancel₀ hs, mul_one]
    rw [Matrix.smul_mul, Matrix.mul_smul, hY, smul_smul, smul_smul, e, one_smul]
  have hQQ : (1 + s⁻¹ • Y) * (1 + s⁻¹ • Y) = (2 : K) • (1 + s⁻¹ • Y) := by
    rw [add_mul, one_mul, mul_add, mul_one, hZZ, two_smul, add_comm (s⁻¹ • Y) 1]
  obtain ⟨P, hP⟩ : ∃ P : Matrix ι ι K, P = (2⁻¹ : K) • (1 + s⁻¹ • Y) := ⟨_, rfl⟩
  have hPP : P * P = P := by
    have e : (2⁻¹ : K) * 2⁻¹ * 2 = 2⁻¹ := by rw [mul_assoc, inv_mul_cancel₀ h20, mul_one]
    rw [hP, Matrix.smul_mul, Matrix.mul_smul, hQQ, smul_smul, smul_smul, e]
  have hQ : 1 + s⁻¹ • Y = (2 : K) • P := by rw [hP, smul_smul, mul_inv_cancel₀ h20, one_smul]
  obtain ⟨f, hf⟩ : ∃ f : ℕ, P.trace = (f : K) := by
    have h1 : IsIdempotentElem (Matrix.toLin' P) := by
      change Matrix.toLin' P ∘ₗ Matrix.toLin' P = Matrix.toLin' P
      rw [← Matrix.toLin'_mul, hPP]
    have h2 := (LinearMap.IsIdempotentElem.isProj_range _ h1).trace
    rw [Matrix.trace_toLin'_eq] at h2
    exact ⟨_, h2⟩
  have h3 := congrArg Matrix.trace hQ
  rw [Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hf] at h3
  refine ⟨2 * (f : ℤ) - (Fintype.card ι : ℤ), ?_⟩
  push_cast
  linear_combination s * h3 - Y.trace * mul_inv_cancel₀ hs

/-- A rational square matrix whose square is `D · 1` has trace zero unless `D` is a square. -/
private theorem trace_eq_zero_of_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℚ} {D : ℚ}
    (hX : X * X = D • (1 : Matrix ι ι ℚ)) (hD : ¬ IsSquare D) : X.trace = 0 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (Rat.castHom ℂ D) two_pos
  rw [pow_two] at hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hs
    have hD0 : D = 0 := (map_eq_zero (Rat.castHom ℂ)).mp hs.symm
    exact hD ⟨0, by rw [hD0, mul_zero]⟩
  have hY : X.map (Rat.castHom ℂ) * X.map (Rat.castHom ℂ) = (s * s) • (1 : Matrix ι ι ℂ) := by
    rw [← Matrix.map_mul, hX, Matrix.map_smul' (Rat.castHom ℂ) D _ (map_mul (Rat.castHom ℂ)),
      Matrix.map_one (Rat.castHom ℂ) (map_zero _) (map_one _), hs]
  obtain ⟨k, hk⟩ := trace_of_mul_self hs0 hY
  have hk' : Rat.castHom ℂ X.trace = k * s := by rw [AddMonoidHom.map_trace, hk]
  have h1 : X.trace * X.trace = (k : ℚ) * k * D := by
    apply (Rat.castHom ℂ).injective
    rw [map_mul, map_mul, map_mul, map_intCast, hk', ← hs]
    ring
  by_contra h0
  have hk0 : (k : ℚ) ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_mul] at h1
    exact h0 (mul_self_eq_zero.mp h1)
  exact hD ⟨X.trace * (k : ℚ)⁻¹, by
    linear_combination (-((k : ℚ)⁻¹ * (k : ℚ)⁻¹)) * h1 - D * ((k : ℚ) * (k : ℚ)⁻¹ + 1) * mul_inv_cancel₀ hk0⟩

/-- **Left and right can differ only if spacetime and the charges share a number field.** Let spacetime have the form
`a x² + b y² + c z² − d t²` with positive rational coefficients. The product `ω` of its four directions satisfies
`ω² = −δ` with `δ = a b c d`; it is one square root of `−δ` on left-handed spinors and the other on right-handed ones
(textbook). Suppose that the matter fields have rational components and that the charges of one type of particle need
the field `ℚ(√−ε)`, as for the colours of a quark when `SU(3)` is written over `ℚ(√−ε)`. Then there is a rational matrix
`J` with `J² = −ε` that commutes with `ω`: it is one square root of `−ε` on this type and the other on its antiparticles
(textbook). If `δ ε` is not a square, that is, if the two fields are different, the trace of `ω J` is zero, which says
that the type occurs as often left-handed as right-handed. For charges over `ℚ(√−3)` the usual form
`x² + y² + z² − t²` therefore gives no difference between left and right, while `x² + y² + z² − 3 t²` allows one. This
is a condition on models with rational components only: over the real numbers all these forms agree, so no measurement
can tell them apart. -/
theorem no_chirality_over_two_fields {ι : Type*} [Fintype ι] [DecidableEq ι] {ω J : Matrix ι ι ℚ} {δ ε : ℚ}
    (hω : ω * ω = (-δ) • (1 : Matrix ι ι ℚ)) (hJ : J * J = (-ε) • (1 : Matrix ι ι ℚ)) (hc : ω * J = J * ω)
    (hD : ¬ IsSquare (δ * ε)) : (ω * J).trace = 0 := by
  have h : ω * J * (ω * J) = (δ * ε) • (1 : Matrix ι ι ℚ) := by
    have h1 : ω * J * (ω * J) = ω * ω * (J * J) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc J, ← hc, Matrix.mul_assoc ω J J, ← Matrix.mul_assoc]
    rw [h1, hω, hJ, Matrix.smul_mul, Matrix.one_mul, smul_smul, neg_mul_neg]
  exact trace_eq_zero_of_mul_self h hD

/-- If all nonzero elements of an algebra `D` over a field are units, its dimension divides that of every module. -/
private theorem dvd_finrank_of_isUnit (E D M : Type*) [Field E] [Ring D] [Nontrivial D] [Algebra E D] [AddCommGroup M]
    [Module E M] [Module D M] [IsScalarTower E D M] {n : ℕ} (hn : Module.finrank E D = n)
    (h : ∀ q : D, IsUnit q ∨ q = 0) : n ∣ Module.finrank E M := by
  let : DivisionRing D := DivisionRing.ofIsUnitOrEqZero h
  rw [← hn]
  exact twisted_dim_dvd E D M

/-- If `r² = −m` with a rational `m > 0`, then `u + v r = 0` with rational `u`, `v` forces `u = v = 0`. -/
private theorem rat_add_mul_eq_zero {E : Type*} [Field E] [CharZero E] {r : E} {m : ℚ} (hm : 0 < m)
    (hr : r * r = -(m : E)) {u v : ℚ} (h : (u : E) + v * r = 0) : u = 0 ∧ v = 0 := by
  have h1 : u * u + m * (v * v) = 0 := by
    have h2 : ((u * u + m * (v * v) : ℚ) : E) = 0 := by
      push_cast
      linear_combination ((u : E) - v * r) * h + (v : E) * v * hr
    exact_mod_cast h2
  have hu : 0 ≤ u * u := mul_self_nonneg u
  have hv : 0 ≤ m * (v * v) := mul_nonneg hm.le (mul_self_nonneg v)
  have hu0 : u * u = 0 := by linarith
  have hv0 : m * (v * v) = 0 := by linarith
  exact ⟨mul_self_eq_zero.mp hu0, mul_self_eq_zero.mp ((mul_eq_zero.mp hv0).resolve_left hm.ne')⟩

/-- A positive form with coefficients `1`, `α`, `β`, `α β` vanishes only at zero. -/
private theorem eq_zero_of_form {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) {w₀ w₁ w₂ w₃ : ℚ}
    (h : w₀ ^ 2 + α * w₁ ^ 2 + β * w₂ ^ 2 + α * β * w₃ ^ 2 = 0) : w₀ = 0 ∧ w₁ = 0 ∧ w₂ = 0 ∧ w₃ = 0 := by
  have h0 : 0 ≤ w₀ ^ 2 := sq_nonneg w₀
  have h1 : 0 ≤ α * w₁ ^ 2 := mul_nonneg hα.le (sq_nonneg w₁)
  have h2 : 0 ≤ β * w₂ ^ 2 := mul_nonneg hβ.le (sq_nonneg w₂)
  have h3 : 0 ≤ α * β * w₃ ^ 2 := mul_nonneg (mul_pos hα hβ).le (sq_nonneg w₃)
  have e0 : w₀ ^ 2 = 0 := by linarith
  have e1 : α * w₁ ^ 2 = 0 := by linarith
  have e2 : β * w₂ ^ 2 = 0 := by linarith
  have e3 : α * β * w₃ ^ 2 = 0 := by linarith
  exact ⟨(pow_eq_zero_iff two_ne_zero).mp e0,
    (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp e1).resolve_left hα.ne'),
    (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp e2).resolve_left hβ.ne'),
    (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp e3).resolve_left (mul_pos hα hβ).ne')⟩

/-- Two rational quaternions `x`, `y` with `N(x) = a b c d N(y) ≠ 0` and orthogonal to each other give a light ray: the
imaginary part of `x ȳ`, rescaled, together with `N(y)`. -/
private theorem light_ray_of_null {a b c d : ℚ} (h₀ : a * b * c ≠ 0) {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℚ}
    (hN : y₀ ^ 2 + b * c * y₁ ^ 2 + c * a * y₂ ^ 2 + b * c * (c * a) * y₃ ^ 2 ≠ 0)
    (h1 : x₀ ^ 2 + b * c * x₁ ^ 2 + c * a * x₂ ^ 2 + b * c * (c * a) * x₃ ^ 2 =
      a * b * c * d * (y₀ ^ 2 + b * c * y₁ ^ 2 + c * a * y₂ ^ 2 + b * c * (c * a) * y₃ ^ 2))
    (h2 : x₀ * y₀ + b * c * (x₁ * y₁) + c * a * (x₂ * y₂) + b * c * (c * a) * (x₃ * y₃) = 0) :
    ∃ x y z t : ℚ, t ≠ 0 ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = d * t ^ 2 :=
  ⟨b * c * (x₁ * y₀ - x₀ * y₁ - c * a * (x₂ * y₃ - x₃ * y₂)),
    c * a * (x₂ * y₀ - x₀ * y₂ + b * c * (x₁ * y₃ - x₃ * y₁)),
    a * b * c * (x₃ * y₀ - x₀ * y₃ - (x₁ * y₂ - x₂ * y₁)),
    a * b * c * (y₀ ^ 2 + b * c * y₁ ^ 2 + c * a * y₂ ^ 2 + b * c * (c * a) * y₃ ^ 2), mul_ne_zero h₀ hN, by
      linear_combination
        (a * b * c * (y₀ ^ 2 + b * c * y₁ ^ 2 + c * a * y₂ ^ 2 + b * c * (c * a) * y₃ ^ 2)) * h1 -
          (a * b * c * (x₀ * y₀ + b * c * (x₁ * y₁) + c * a * (x₂ * y₂) + b * c * (c * a) * (x₃ * y₃))) * h2⟩

/-- Without a rational light ray every nonzero element of the quaternion algebra of the rotations, with coefficients in
the field of the spinors, is a unit. -/
private theorem isUnit_or_eq_zero_of_no_light_ray {E : Type*} [Field E] [CharZero E] {a b c d : ℚ} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {r : E} (hr : r * r = -((a : E) * b * c * d))
    (hE : ∀ z : E, ∃ x y : ℚ, z = x + y * r)
    (hno : ¬ ∃ x y z t : ℚ, t ≠ 0 ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = d * t ^ 2)
    (q : QuaternionAlgebra E (-((b : E) * c)) 0 (-((c : E) * a))) : IsUnit q ∨ q = 0 := by
  obtain ⟨n, hn⟩ : ∃ n : E, n = (q * star q).re := ⟨_, rfl⟩
  by_cases h0 : n = 0
  · right
    obtain ⟨x₀, y₀, h₀⟩ := hE q.re
    obtain ⟨x₁, y₁, h₁⟩ := hE q.imI
    obtain ⟨x₂, y₂, h₂⟩ := hE q.imJ
    obtain ⟨x₃, y₃, h₃⟩ := hE q.imK
    have h4 : q.re ^ 2 + (b : E) * c * q.imI ^ 2 + (c : E) * a * q.imJ ^ 2 +
        (b : E) * c * ((c : E) * a) * q.imK ^ 2 = 0 := by
      have h := hn.symm.trans h0
      rw [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
        QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star] at h
      linear_combination h
    rw [h₀, h₁, h₂, h₃] at h4
    have h5 : ((x₀ ^ 2 + b * c * x₁ ^ 2 + c * a * x₂ ^ 2 + b * c * (c * a) * x₃ ^ 2 -
        a * b * c * d * (y₀ ^ 2 + b * c * y₁ ^ 2 + c * a * y₂ ^ 2 + b * c * (c * a) * y₃ ^ 2) : ℚ) : E) +
        ((2 * (x₀ * y₀ + b * c * (x₁ * y₁) + c * a * (x₂ * y₂) + b * c * (c * a) * (x₃ * y₃)) : ℚ) : E) * r = 0 := by
      push_cast
      linear_combination h4 - ((y₀ : E) ^ 2 + (b : E) * c * (y₁ : E) ^ 2 + (c : E) * a * (y₂ : E) ^ 2 +
        (b : E) * c * ((c : E) * a) * (y₃ : E) ^ 2) * hr
    have hr' : r * r = -((a * b * c * d : ℚ) : E) := by
      push_cast
      exact hr
    obtain ⟨h6, h7⟩ := rat_add_mul_eq_zero (mul_pos (mul_pos (mul_pos ha hb) hc) hd) hr' h5
    have h8 := (mul_eq_zero.mp h7).resolve_left two_ne_zero
    by_cases hN : y₀ ^ 2 + b * c * y₁ ^ 2 + c * a * y₂ ^ 2 + b * c * (c * a) * y₃ ^ 2 = 0
    · rw [hN, mul_zero, sub_zero] at h6
      obtain ⟨hx₀, hx₁, hx₂, hx₃⟩ := eq_zero_of_form (mul_pos hb hc) (mul_pos hc ha) h6
      obtain ⟨hy₀, hy₁, hy₂, hy₃⟩ := eq_zero_of_form (mul_pos hb hc) (mul_pos hc ha) hN
      have e₀ : q.re = 0 := by rw [h₀, hx₀, hy₀, Rat.cast_zero, zero_mul, add_zero]
      have e₁ : q.imI = 0 := by rw [h₁, hx₁, hy₁, Rat.cast_zero, zero_mul, add_zero]
      have e₂ : q.imJ = 0 := by rw [h₂, hx₂, hy₂, Rat.cast_zero, zero_mul, add_zero]
      have e₃ : q.imK = 0 := by rw [h₃, hx₃, hy₃, Rat.cast_zero, zero_mul, add_zero]
      exact QuaternionAlgebra.ext e₀ e₁ e₂ e₃
    · exact absurd (light_ray_of_null (mul_pos (mul_pos ha hb) hc).ne' hN (sub_eq_zero.mp h6) h8) hno
  · left
    have hn' : (star q * q).re = n := by
      rw [hn, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star,
        QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
      ring
    have h1 : q * (n⁻¹ • star q) = 1 := by
      rw [mul_smul_comm, QuaternionAlgebra.mul_star_eq_coe, ← hn, QuaternionAlgebra.smul_coe, inv_mul_cancel₀ h0,
        QuaternionAlgebra.coe_one]
    have h2 : n⁻¹ • star q * q = 1 := by
      rw [smul_mul_assoc, QuaternionAlgebra.star_mul_eq_coe, hn', QuaternionAlgebra.smul_coe, inv_mul_cancel₀ h0,
        QuaternionAlgebra.coe_one]
    exact ⟨⟨q, n⁻¹ • star q, h1, h2⟩, rfl⟩

/-- **Without whole-number light rays left-handed copies come in twos.** Let spacetime have the form
`a x² + b y² + c z² − d t²` with positive rational coefficients, and let `E = ℚ(r)` with `r² = −a b c d` be the field
that its spinors need (`no_chirality_over_two_fields`). The rotations are generated by the products `S₁ = e₂e₃` and
`S₂ = e₃e₁` of directions, which satisfy `S₁² = −b c`, `S₂² = −c a` and `S₂S₁ = −S₁S₂`; on left-handed spinors the
boosts are rotations times multiples of `r` (textbook). Suppose that `N` left-handed copies of one type of particle have
components in `E`, that is, that `S₁` and `S₂` act on a space of dimension `2 N` over `E`. If `N` is odd, some light ray
passes through a whole-number point: `a x² + b y² + c z² = d t²` has a rational solution with `t ≠ 0`. The reason is
that without such a ray `S₁` and `S₂` generate a division algebra of dimension four over `E`, so that `4 ∣ 2 N`
(`twisted_dim_dvd`); the facts used are textbook. This is the counterpart of `twisted_copies_dvd` for spacetime, and the
objection is the same: it rests on a demand on the components of the matter fields, while everything measurable lies in
`E` for a single copy already (`twisted_weights_fixed`). The usual form `x² + y² + z² − t²` has such rays, for example
`3² + 4² = 5²`, and puts no condition on `N`. -/
theorem light_ray_of_odd_copies {E M : Type*} [Field E] [CharZero E] [AddCommGroup M] [Module E M] {a b c d : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {r : E} (hr : r * r = -((a : E) * b * c * d))
    (hE : ∀ z : E, ∃ x y : ℚ, z = x + y * r) {S₁ S₂ : Module.End E M}
    (h₁ : S₁ * S₁ = (-((b : E) * c)) • (1 : Module.End E M)) (h₂ : S₂ * S₂ = (-((c : E) * a)) • (1 : Module.End E M))
    (h₂₁ : S₂ * S₁ = -(S₁ * S₂)) {N : ℕ} (hM : Module.finrank E M = 2 * N) (hN : Odd N) :
    ∃ x y z t : ℚ, t ≠ 0 ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = d * t ^ 2 := by
  by_contra hno
  let B : QuaternionAlgebra.Basis (Module.End E M) (-((b : E) * c)) 0 (-((c : E) * a)) :=
    { i := S₁
      j := S₂
      k := S₁ * S₂
      i_mul_i := by rw [h₁, zero_smul, add_zero]
      j_mul_j := h₂
      i_mul_j := rfl
      j_mul_i := by rw [h₂₁, zero_smul, zero_sub] }
  let : Module (QuaternionAlgebra E (-((b : E) * c)) 0 (-((c : E) * a))) M :=
    Module.compHom M (B.liftHom : QuaternionAlgebra E (-((b : E) * c)) 0 (-((c : E) * a)) →+* Module.End E M)
  have : IsScalarTower E (QuaternionAlgebra E (-((b : E) * c)) 0 (-((c : E) * a))) M := ⟨fun e q v => by
    change B.liftHom (e • q) v = e • B.liftHom q v
    rw [map_smul, LinearMap.smul_apply]⟩
  have h : 4 ∣ Module.finrank E M :=
    dvd_finrank_of_isUnit E (QuaternionAlgebra E (-((b : E) * c)) 0 (-((c : E) * a))) M
      (QuaternionAlgebra.finrank_eq_four _ _ _) (isUnit_or_eq_zero_of_no_light_ray ha hb hc hd hr hE hno)
  rw [hM] at h
  obtain ⟨k, rfl⟩ := hN
  omega

/-- The scalar 2×2 matrices written out. -/
private theorem smul_one_fin_two {E : Type*} [Field E] (x : E) :
    x • (1 : Matrix (Fin 2) (Fin 2) E) = !![x, 0; 0, x] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- From `u² + α w² = −β` one gets two anticommuting 2×2 matrices with squares `−α` and `−β`. -/
private theorem spin_pair {E : Type*} [Field E] {α β u w : E} (h : u * u + α * (w * w) = -β) :
    ∃ S₁ S₂ : Matrix (Fin 2) (Fin 2) E, S₁ * S₁ = (-α) • (1 : Matrix (Fin 2) (Fin 2) E) ∧
      S₂ * S₂ = (-β) • (1 : Matrix (Fin 2) (Fin 2) E) ∧ S₂ * S₁ = -(S₁ * S₂) := by
  have hext : ∀ {p q s t p' q' s' t' : E}, p = p' → q = q' → s = s' → t = t' →
      (!![p, q; s, t] : Matrix (Fin 2) (Fin 2) E) = !![p', q'; s', t'] := by
    intro p q s t p' q' s' t' h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  have hneg : ∀ p q s t : E, -(!![p, q; s, t] : Matrix (Fin 2) (Fin 2) E) = !![-p, -q; -s, -t] := by
    intro p q s t
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨!![0, -α; 1, 0], !![u, α * w; w, -u], ?_, ?_, ?_⟩
  · rw [Matrix.mul_fin_two, smul_one_fin_two]
    exact hext (by ring) (by ring) (by ring) (by ring)
  · rw [Matrix.mul_fin_two, smul_one_fin_two, ← h]
    exact hext (by ring) (by ring) (by ring) (by ring)
  · rw [Matrix.mul_fin_two, Matrix.mul_fin_two, hneg]
    exact hext (by ring) (by ring) (by ring) (by ring)

/-- Clearing a common denominator in `u² + α w² = γ`. -/
private theorem form_of_scaled {E : Type*} [Field E] {U W m α γ : E} (hm : m ≠ 0)
    (h : U * U + α * (W * W) = γ * (m * m)) :
    U * m⁻¹ * (U * m⁻¹) + α * (W * m⁻¹ * (W * m⁻¹)) = γ := by
  linear_combination (m⁻¹ * m⁻¹) * h + γ * (m * m⁻¹ + 1) * mul_inv_cancel₀ hm

/-- A light ray gives the 2×2 matrices of one left-handed copy. -/
private theorem spin_pair_of_light_ray {E : Type*} [Field E] {a b c d x y z t r : E} (ha : a ≠ 0) (hb : b ≠ 0)
    (hr : r * r = -(a * b * c * d)) (h : a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = d * t ^ 2)
    (hx : b * y ^ 2 + c * z ^ 2 = 0 → x ≠ 0) :
    ∃ S₁ S₂ : Matrix (Fin 2) (Fin 2) E, S₁ * S₁ = (-(b * c)) • (1 : Matrix (Fin 2) (Fin 2) E) ∧
      S₂ * S₂ = (-(c * a)) • (1 : Matrix (Fin 2) (Fin 2) E) ∧ S₂ * S₁ = -(S₁ * S₂) := by
  by_cases hn : b * y ^ 2 + c * z ^ 2 = 0
  · have key : r * t * (r * t) + c * a * (0 * 0) = -(b * c) * (a * x * (a * x)) := by
      linear_combination t ^ 2 * hr + a * b * c * h - a * b * c * hn
    obtain ⟨T₁, T₂, h1, h2, h3⟩ := spin_pair (form_of_scaled (mul_ne_zero ha (hx hn)) key)
    exact ⟨T₂, T₁, h2, h1, by rw [h3, neg_neg]⟩
  · have key : b * (r * t * y + a * c * x * z) * (b * (r * t * y + a * c * x * z)) +
        b * c * ((a * b * x * y - r * t * z) * (a * b * x * y - r * t * z)) =
        -(c * a) * (b * (b * y ^ 2 + c * z ^ 2) * (b * (b * y ^ 2 + c * z ^ 2))) := by
      linear_combination b * (b * y ^ 2 + c * z ^ 2) * t ^ 2 * hr + a * b * c * (b * (b * y ^ 2 + c * z ^ 2)) * h
    exact spin_pair (form_of_scaled (mul_ne_zero hb hn) key)

/-- **One left-handed copy exists exactly when there is a whole-number light ray.** In the setting of
`light_ray_of_odd_copies`, 2×2 matrices over `E` with the relations of `S₁` and `S₂` exist if and only if
`a x² + b y² + c z² = d t²` has a rational solution with `t ≠ 0`. With such a ray every number of copies is possible;
without one an odd number is not. (Textbook: the quaternion algebra of the rotations then splits over `E`.) -/
theorem one_copy_iff_light_ray {E : Type*} [Field E] [CharZero E] {a b c d : ℚ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) {r : E} (hr : r * r = -((a : E) * b * c * d))
    (hE : ∀ z : E, ∃ x y : ℚ, z = x + y * r) :
    (∃ S₁ S₂ : Matrix (Fin 2) (Fin 2) E, S₁ * S₁ = (-((b : E) * c)) • (1 : Matrix (Fin 2) (Fin 2) E) ∧
      S₂ * S₂ = (-((c : E) * a)) • (1 : Matrix (Fin 2) (Fin 2) E) ∧ S₂ * S₁ = -(S₁ * S₂)) ↔
    ∃ x y z t : ℚ, t ≠ 0 ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = d * t ^ 2 := by
  constructor
  · rintro ⟨S₁, S₂, h1, h2, h3⟩
    let φ : Matrix (Fin 2) (Fin 2) E →ₐ[E] Module.End E (Fin 2 → E) :=
      (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) E ≃ₐ[E] Module.End E (Fin 2 → E)).toAlgHom
    have e1 : φ S₁ * φ S₁ = (-((b : E) * c)) • (1 : Module.End E (Fin 2 → E)) := by
      rw [← map_mul, h1, map_smul, map_one]
    have e2 : φ S₂ * φ S₂ = (-((c : E) * a)) • (1 : Module.End E (Fin 2 → E)) := by
      rw [← map_mul, h2, map_smul, map_one]
    have e3 : φ S₂ * φ S₁ = -(φ S₁ * φ S₂) := by rw [← map_mul, h3, map_neg, map_mul]
    exact light_ray_of_odd_copies ha hb hc hd hr hE e1 e2 e3
      (by rw [Module.finrank_fin_fun, mul_one] : Module.finrank E (Fin 2 → E) = 2 * 1) odd_one
  · rintro ⟨x, y, z, t, ht, h⟩
    have h' : (a : E) * (x : E) ^ 2 + (b : E) * (y : E) ^ 2 + (c : E) * (z : E) ^ 2 = (d : E) * (t : E) ^ 2 := by
      exact_mod_cast h
    refine spin_pair_of_light_ray (Rat.cast_ne_zero.mpr ha.ne') (Rat.cast_ne_zero.mpr hb.ne') hr h' fun hn hx => ?_
    have h0 : (d : E) * (t : E) ^ 2 = 0 := by linear_combination hn + (a : E) * x * hx - h'
    exact mul_ne_zero (Rat.cast_ne_zero.mpr hd.ne') (pow_ne_zero 2 (Rat.cast_ne_zero.mpr ht)) h0

/-- `−1` is not a square modulo seven. -/
private theorem seven_dvd_of_sq_add {u v : ℤ} (h : (7 : ℤ) ∣ u ^ 2 + v ^ 2) : (7 : ℤ) ∣ u ∧ (7 : ℤ) ∣ v := by
  have h7 := (ZMod.intCast_zmod_eq_zero_iff_dvd (u ^ 2 + v ^ 2) 7).2 (by exact_mod_cast h)
  push_cast at h7
  have key : ∀ x y : ZMod 7, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨hu, hv⟩ := key _ _ h7
  exact ⟨by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd u 7).1 hu,
    by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd v 7).1 hv⟩

/-- `3` is not a square modulo seven. -/
private theorem seven_dvd_of_sq_sub {u v : ℤ} (h : (7 : ℤ) ∣ u ^ 2 - 3 * v ^ 2) : (7 : ℤ) ∣ u ∧ (7 : ℤ) ∣ v := by
  have h7 := (ZMod.intCast_zmod_eq_zero_iff_dvd (u ^ 2 - 3 * v ^ 2) 7).2 (by exact_mod_cast h)
  push_cast at h7
  have key : ∀ x y : ZMod 7, x ^ 2 - 3 * y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨hu, hv⟩ := key _ _ h7
  exact ⟨by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd u 7).1 hu,
    by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd v 7).1 hv⟩

/-- `x² + y² + 7 z² = 21 m²` in whole numbers forces `m = 0`: seven divides all four numbers, again and again. -/
private theorem seven_descent :
    ∀ m : ℕ, ∀ x y z : ℤ, x ^ 2 + y ^ 2 + 7 * z ^ 2 = 21 * (m : ℤ) ^ 2 → m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x y z h
    by_contra hm
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩ :=
      seven_dvd_of_sq_add (u := x) (v := y) ⟨3 * (m : ℤ) ^ 2 - z ^ 2, by linear_combination h⟩
    have h1 : 7 * (x' ^ 2 + y' ^ 2) + z ^ 2 = 3 * (m : ℤ) ^ 2 := by
      have h2 : 7 * (7 * (x' ^ 2 + y' ^ 2) + z ^ 2) = 7 * (3 * (m : ℤ) ^ 2) := by linear_combination h
      exact mul_left_cancel₀ (by norm_num) h2
    obtain ⟨⟨z', rfl⟩, hm7⟩ :=
      seven_dvd_of_sq_sub (u := z) (v := (m : ℤ)) ⟨-(x' ^ 2 + y' ^ 2), by linear_combination h1⟩
    obtain ⟨k, rfl⟩ : 7 ∣ m := by exact_mod_cast hm7
    push_cast at h1
    have h3 : x' ^ 2 + y' ^ 2 + 7 * z' ^ 2 = 21 * (k : ℤ) ^ 2 := by
      have h4 : 7 * (x' ^ 2 + y' ^ 2 + 7 * z' ^ 2) = 7 * (21 * (k : ℤ) ^ 2) := by linear_combination h1
      exact mul_left_cancel₀ (by norm_num) h4
    have hk := ih k (by omega) x' y' z' h3
    omega

/-- `p² + q² + 7 r² = 21` has no rational solution (`seven_descent` after clearing denominators). -/
private theorem rat_ne_twentyone (p q r : ℚ) (h : p ^ 2 + q ^ 2 + 7 * r ^ 2 = 21) : False := by
  have hq : ((p.num * q.den * r.den) ^ 2 + (q.num * p.den * r.den) ^ 2 + 7 * (r.num * p.den * q.den) ^ 2 : ℚ) =
      21 * ((p.den : ℚ) * q.den * r.den) ^ 2 := by
    rw [← Rat.mul_den_eq_num p, ← Rat.mul_den_eq_num q, ← Rat.mul_den_eq_num r]
    linear_combination ((p.den : ℚ) * q.den * r.den) ^ 2 * h
  have hz : (p.num * q.den * r.den) ^ 2 + (q.num * p.den * r.den) ^ 2 + 7 * (r.num * p.den * q.den) ^ 2 =
      21 * ((p.den * q.den * r.den : ℕ) : ℤ) ^ 2 := by
    have h' : (((p.num * q.den * r.den) ^ 2 + (q.num * p.den * r.den) ^ 2 + 7 * (r.num * p.den * q.den) ^ 2 : ℤ) :
        ℚ) = ((21 * ((p.den * q.den * r.den : ℕ) : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast
      linear_combination hq
    exact_mod_cast h'
  exact Nat.mul_ne_zero (Nat.mul_ne_zero p.den_nz q.den_nz) r.den_nz (seven_descent _ _ _ _ hz)

/-- **Two light cones over the same number field.** For `x² + y² + z² = 3 t²` and for `x² + y² + 7 z² = 21 t²` the
product `a b c d` is three times a square, `3` and `3 · 7²`, so both spacetimes have spinors over `ℚ(√−3)`. The first
cone contains the whole-number point `(1, 1, 1, 1)`. The second contains no rational point with `t ≠ 0`: neither `−1`
nor `3` is a square modulo `7`, so `7` divides all four numbers, again and again. So over the first one left-handed copy
with components in `ℚ(√−3)` is possible, and over the second such copies come in twos (`one_copy_iff_light_ray`,
`light_ray_of_odd_copies`). Over the real numbers the two spacetimes are the same. -/
theorem light_cone_pair : (∃ x y z t : ℚ, t ≠ 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 = 3 * t ^ 2) ∧
    ∀ x y z t : ℚ, x ^ 2 + y ^ 2 + 7 * z ^ 2 = 21 * t ^ 2 → t = 0 := by
  refine ⟨⟨1, 1, 1, 1, one_ne_zero, by norm_num⟩, fun x y z t h => ?_⟩
  by_contra ht
  refine rat_ne_twentyone (x * t⁻¹) (y * t⁻¹) (z * t⁻¹) ?_
  linear_combination (t⁻¹ * t⁻¹) * h + 21 * (t * t⁻¹ + 1) * mul_inv_cancel₀ ht

end LightRays

/-! ### Couplings that need five variables, and three

A coupling of two antisymmetric tensors and a vector that no matrix of determinant one changes exists only in five
variables, and a coupling of three vectors only in three (`coupling_two_tens_iff`, `coupling_three_vectors_iff`). The
argument is textbook: the matrix `ζ · 1`, `ζ` a primitive `n`-th root of unity, has determinant one and multiplies the
first coupling by `ζ⁵` and the second by `ζ³`. For five variables the coupling is `∑ ε_{ijklm} A_{ij} B_{kl} w_m`, the
coupling `10 · 10 · 5` through which the up-type quarks get their masses in the model of Georgi and Glashow; for three
it is the determinant, the colour singlet of three quarks. The number of variables comes out only after the kinds of
fields are chosen, and nothing here bears on the split `3 + 2` or on the number of families. -/

section Couplings

open scoped Matrix

/-- The determinant of the matrix whose rows are the rows `f 0, …, f (n − 1)` of the identity matrix: the sign of `f`
if `f` is a permutation, and `0` otherwise. In five variables `rowSign` is the symbol `ε_{ijklm}`. -/
noncomputable def rowSign {n : ℕ} (f : Fin n → Fin n) : ℂ :=
  ((1 : Matrix (Fin n) (Fin n) ℂ).submatrix f id).det

/-- The determinant as a sum over all maps, not only over permutations: `det v = ∑_f ∏_r v r (f r) · rowSign f`. -/
private theorem det_eq_sum_rowSign {n : ℕ} (v : Matrix (Fin n) (Fin n) ℂ) :
    v.det = ∑ f : Fin n → Fin n, (∏ r, v r (f r)) * rowSign f := by
  have hrow : v = fun r => ∑ c, v r c • (1 : Matrix (Fin n) (Fin n) ℂ) c := by
    ext r j
    simp [Finset.sum_apply, Matrix.one_apply]
  conv_lhs => rw [hrow]
  unfold Matrix.det
  rw [← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [MultilinearMap.map_smul_univ, AlternatingMap.coe_multilinearMap, smul_eq_mul]
  rfl

/-- How the signs change under a matrix: `∑_f ∏_r M (f r) (h r) · rowSign f = rowSign h · det M`. -/
private theorem sum_rowSign_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (h : Fin n → Fin n) :
    ∑ f : Fin n → Fin n, (∏ r, M (f r) (h r)) * rowSign f = rowSign h * M.det := by
  have h1 : Mᵀ.submatrix h id = (1 : Matrix (Fin n) (Fin n) ℂ).submatrix h id * Mᵀ := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  have h2 := det_eq_sum_rowSign (Mᵀ.submatrix h id)
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, id_eq] at h2
  rw [← h2, h1, Matrix.det_mul, Matrix.det_transpose, rowSign]

/-- The maps `Fin 5 → Fin 5` and the quintuples. -/
private def finFiveFunEquiv : (Fin 5 → Fin 5) ≃ Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 where
  toFun f := (f 0, f 1, f 2, f 3, f 4)
  invFun x := ![x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2]
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv x := rfl

/-- A sum over the maps `Fin 5 → Fin 5` as five nested sums. -/
private theorem sum_fin_five_fun (F : (Fin 5 → Fin 5) → ℂ) :
    ∑ f, F f = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F ![a, b, c, d, e] := by
  rw [← finFiveFunEquiv.symm.sum_comp F]
  simp only [Fintype.sum_prod_type]
  rfl

private theorem sum_mul_sum_mul_sum {ι : Type*} [Fintype ι] (X Y : ι → ι → ℂ) (Z : ι → ℂ) :
    (∑ a, ∑ b, X a b) * (∑ c, ∑ d, Y c d) * (∑ e, Z e) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, X a b * (Y c d * Z e) := by
  rw [mul_assoc]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]

private theorem conjEntry (g A : Matrix (Fin 5) (Fin 5) ℂ) (i j : Fin 5) :
    (g * A * gᵀ) i j = ∑ a, ∑ b, g i a * g j b * A a b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- `g` acts on a product of two antisymmetric entries and a vector entry through `∏_r g (f r) (h r)`. -/
private theorem conj_tensor (g A B : Matrix (Fin 5) (Fin 5) ℂ) (w : Fin 5 → ℂ) (f : Fin 5 → Fin 5) :
    (g * A * gᵀ) (f 0) (f 1) * (g * B * gᵀ) (f 2) (f 3) * (g *ᵥ w) (f 4) =
      ∑ h : Fin 5 → Fin 5, (∏ r, g (f r) (h r)) * (A (h 0) (h 1) * B (h 2) (h 3) * w (h 4)) := by
  have hv : (g *ᵥ w) (f 4) = ∑ e, g (f 4) e * w e := rfl
  rw [conjEntry, conjEntry, hv, sum_mul_sum_mul_sum, sum_fin_five_fun]
  simp only [Fin.prod_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by ring

/-- The coupling of two `5 × 5` matrices `A`, `B` and a vector `w`: `∑ ε_{ijklm} A_{ij} B_{kl} w_m`, with
`ε = rowSign`. For antisymmetric `A` and `B` it is the coupling `10 · 10 · 5` of `SU(5)`. -/
noncomputable def wedgePair (A B : Matrix (Fin 5) (Fin 5) ℂ) (w : Fin 5 → ℂ) : ℂ :=
  ∑ f : Fin 5 → Fin 5, A (f 0) (f 1) * B (f 2) (f 3) * w (f 4) * rowSign f

/-- **The coupling of two tens and a five changes by the determinant.** For every `5 × 5` matrix `g`, replacing `A`
and `B` by `g A gᵀ` and `g B gᵀ` and `w` by `g w` multiplies `wedgePair A B w` by `det g`, so no `g` of determinant
one changes it. -/
theorem wedgePair_conj (g A B : Matrix (Fin 5) (Fin 5) ℂ) (w : Fin 5 → ℂ) :
    wedgePair (g * A * gᵀ) (g * B * gᵀ) (g *ᵥ w) = g.det * wedgePair A B w := by
  have step : ∀ f : Fin 5 → Fin 5,
      (g * A * gᵀ) (f 0) (f 1) * (g * B * gᵀ) (f 2) (f 3) * (g *ᵥ w) (f 4) * rowSign f =
        ∑ h : Fin 5 → Fin 5, A (h 0) (h 1) * B (h 2) (h 3) * w (h 4) * ((∏ r, g (f r) (h r)) * rowSign f) := by
    intro f
    rw [conj_tensor g A B w f, Finset.sum_mul]
    exact Finset.sum_congr rfl fun h _ => by ring
  unfold wedgePair
  rw [Finset.sum_congr rfl fun f _ => step f, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.mul_sum, sum_rowSign_mul g h]
  ring

/-- **The coupling of two tens and a five is not zero.** For `A = u vᵀ − v uᵀ` and `B = x yᵀ − y xᵀ`,
`wedgePair A B z = 4 det(u, v, x, y, z)`, the determinant of the matrix with rows `u, v, x, y, z`. -/
theorem wedgePair_decomposable (u v x y z : Fin 5 → ℂ) :
    wedgePair (Matrix.vecMulVec u v - Matrix.vecMulVec v u) (Matrix.vecMulVec x y - Matrix.vecMulVec y x) z =
      4 * (Matrix.of ![u, v, x, y, z]).det := by
  have e1 := det_eq_sum_rowSign (Matrix.of ![u, v, x, y, z])
  have e2 := det_eq_sum_rowSign (Matrix.of ![v, u, x, y, z])
  have e3 := det_eq_sum_rowSign (Matrix.of ![u, v, y, x, z])
  have e4 := det_eq_sum_rowSign (Matrix.of ![v, u, y, x, z])
  simp only [Fin.prod_univ_five, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at e1 e2 e3 e4
  have hsum : wedgePair (Matrix.vecMulVec u v - Matrix.vecMulVec v u)
      (Matrix.vecMulVec x y - Matrix.vecMulVec y x) z =
      (Matrix.of ![u, v, x, y, z]).det - (Matrix.of ![v, u, x, y, z]).det -
        (Matrix.of ![u, v, y, x, z]).det + (Matrix.of ![v, u, y, x, z]).det := by
    rw [e1, e2, e3, e4, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    unfold wedgePair
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply]
    ring
  have s2 : (Matrix.of ![v, u, x, y, z]).det = -(Matrix.of ![u, v, x, y, z]).det := by
    have hσ : (Matrix.of ![v, u, x, y, z] : Matrix (Fin 5) (Fin 5) ℂ) =
        (Matrix.of ![u, v, x, y, z]).submatrix (Equiv.swap (0 : Fin 5) 1) id := by
      ext i j
      fin_cases i <;> rfl
    rw [hσ, Matrix.det_permute, Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1)]
    simp
  have s3 : (Matrix.of ![u, v, y, x, z]).det = -(Matrix.of ![u, v, x, y, z]).det := by
    have hσ : (Matrix.of ![u, v, y, x, z] : Matrix (Fin 5) (Fin 5) ℂ) =
        (Matrix.of ![u, v, x, y, z]).submatrix (Equiv.swap (2 : Fin 5) 3) id := by
      ext i j
      fin_cases i <;> rfl
    rw [hσ, Matrix.det_permute, Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 3)]
    simp
  have s4 : (Matrix.of ![v, u, y, x, z]).det = -(Matrix.of ![v, u, x, y, z]).det := by
    have hσ : (Matrix.of ![v, u, y, x, z] : Matrix (Fin 5) (Fin 5) ℂ) =
        (Matrix.of ![v, u, x, y, z]).submatrix (Equiv.swap (2 : Fin 5) 3) id := by
      ext i j
      fin_cases i <;> rfl
    rw [hσ, Matrix.det_permute, Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 3)]
    simp
  rw [hsum, s4, s2, s3]
  ring

/-- A function of three variables that is linear in each, as a trilinear map. -/
private noncomputable def trilin {M N P : Type*} [AddCommMonoid M] [Module ℂ M] [AddCommMonoid N] [Module ℂ N]
    [AddCommMonoid P] [Module ℂ P] (f : M → N → P → ℂ)
    (h1 : ∀ a a' b c, f (a + a') b c = f a b c + f a' b c) (h2 : ∀ (s : ℂ) a b c, f (s • a) b c = s * f a b c)
    (h3 : ∀ a b b' c, f a (b + b') c = f a b c + f a b' c) (h4 : ∀ (s : ℂ) a b c, f a (s • b) c = s * f a b c)
    (h5 : ∀ a b c c', f a b (c + c') = f a b c + f a b c') (h6 : ∀ (s : ℂ) a b c, f a b (s • c) = s * f a b c) :
    M →ₗ[ℂ] N →ₗ[ℂ] P →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ
    (fun a b => ({ toFun := f a b, map_add' := h5 a b, map_smul' := fun s c => by simp [h6] } : P →ₗ[ℂ] ℂ))
    (fun a a' b => LinearMap.ext fun c => by simp [h1]) (fun s a b => LinearMap.ext fun c => by simp [h2])
    (fun a b b' => LinearMap.ext fun c => by simp [h3]) (fun s a b => LinearMap.ext fun c => by simp [h4])

/-- `wedgePair` as a trilinear map. -/
private noncomputable def wedgeCoupling :
    Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] (Fin 5 → ℂ) →ₗ[ℂ] ℂ :=
  trilin wedgePair
    (fun A A' B w => by simp only [wedgePair, Matrix.add_apply, add_mul, Finset.sum_add_distrib])
    (fun s A B w => by
      simp only [wedgePair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun A B B' w => by simp only [wedgePair, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun s A B w => by
      simp only [wedgePair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun A B w w' => by simp only [wedgePair, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun s A B w => by
      simp only [wedgePair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)

private theorem wedgeCoupling_apply (A B : Matrix (Fin 5) (Fin 5) ℂ) (w : Fin 5 → ℂ) :
    wedgeCoupling A B w = wedgePair A B w := rfl

/-- The determinant of three vectors in three variables, as a trilinear map. -/
private noncomputable def colourCoupling : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] ℂ :=
  trilin (fun x y z : Fin 3 → ℂ => (Matrix.of ![x, y, z]).det)
    (fun x x' y z => by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply]
      ring)
    (fun s x y z => by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]
      ring)
    (fun x y y' z => by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply]
      ring)
    (fun s x y z => by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]
      ring)
    (fun x y z z' => by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply]
      ring)
    (fun s x y z => by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]
      ring)

private theorem colourCoupling_apply (x y z : Fin 3 → ℂ) :
    colourCoupling x y z = (Matrix.of ![x, y, z]).det := rfl

/-- The determinant of three vectors changes by `det g` when each is replaced by `g` times it. -/
private theorem colourDet_conj (g : Matrix (Fin 3) (Fin 3) ℂ) (x y z : Fin 3 → ℂ) :
    (Matrix.of ![g *ᵥ x, g *ᵥ y, g *ᵥ z]).det = g.det * (Matrix.of ![x, y, z]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private theorem scalar_det {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    (ζ • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 1 := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, hζ.pow_eq_one]

private theorem scalar_conj {n : ℕ} (ζ : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ζ • (1 : Matrix (Fin n) (Fin n) ℂ) * A * (ζ • (1 : Matrix (Fin n) (Fin n) ℂ))ᵀ = (ζ * ζ) • A := by
  simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_smul]

private theorem scalar_mulVec {n : ℕ} (ζ : ℂ) (w : Fin n → ℂ) :
    (ζ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ w = ζ • w := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]

/-- **Two antisymmetric tensors and a vector have an invariant coupling only in five variables.** Let `t` be linear in
each of two `n × n` matrices `A`, `B` and a vector `w`, and unchanged when `A`, `B`, `w` are replaced by `g A gᵀ`,
`g B gᵀ`, `g w`, for every `g` of determinant one and all antisymmetric `A`, `B`. If `t A B w ≠ 0` for some
antisymmetric `A` and `B`, then `n = 5`. Proof: `ζ · 1`, `ζ` a primitive `n`-th root of unity, has determinant one and
multiplies `t A B w` by `ζ⁵`, so `n` divides `5`; and for `n = 1` an antisymmetric matrix is `0`. -/
theorem coupling_two_tens_five {n : ℕ}
    (t : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (ht : ∀ g : Matrix (Fin n) (Fin n) ℂ, g.det = 1 → ∀ (A B : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ),
      Aᵀ = -A → Bᵀ = -B → t (g * A * gᵀ) (g * B * gᵀ) (g *ᵥ w) = t A B w)
    {A B : Matrix (Fin n) (Fin n) ℂ} {w : Fin n → ℂ} (hA : Aᵀ = -A) (hB : Bᵀ = -B) (h0 : t A B w ≠ 0) :
    n = 5 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (by rw [show w = 0 from funext fun i => Fin.elim0 i, map_zero]) h0
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_, Complex.isPrimitiveRoot_exp n hn.ne'⟩
  have key := ht _ (scalar_det hζ) A B w hA hB
  simp only [scalar_conj, scalar_mulVec, map_smul, LinearMap.smul_apply, smul_eq_mul] at key
  have h5 : ζ ^ 5 = 1 := by
    have h : (ζ ^ 5 - 1) * t A B w = 0 := by linear_combination key
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right h0)
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp ((hζ.pow_eq_one_iff_dvd 5).mp h5) with h1 | h1
  · subst h1
    have hA0 : A = 0 := by
      ext i j
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      have h := congrFun (congrFun hA 0) 0
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      have h2 : (2 : ℂ) * A 0 0 = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    exact absurd (by simp [hA0]) h0
  · exact h1

/-- The rows of the identity matrix in five variables. -/
private noncomputable def unitRow (i : Fin 5) : Fin 5 → ℂ := (1 : Matrix (Fin 5) (Fin 5) ℂ) i

private theorem unitRows_det : (Matrix.of ![unitRow 0, unitRow 1, unitRow 2, unitRow 3, unitRow 4]).det = 1 := by
  have h : Matrix.of ![unitRow 0, unitRow 1, unitRow 2, unitRow 3, unitRow 4] = 1 := by
    ext i j
    fin_cases i <;> rfl
  rw [h, Matrix.det_one]

private theorem antisymm_vecMulVec {n : ℕ} (u v : Fin n → ℂ) :
    (Matrix.vecMulVec u v - Matrix.vecMulVec v u)ᵀ = -(Matrix.vecMulVec u v - Matrix.vecMulVec v u) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.vecMulVec_apply]
  ring

/-- **A coupling of two antisymmetric tensors and a vector exists exactly in five variables.** There is a trilinear
`t(A, B, w)` of two `n × n` matrices and a vector, unchanged by `A ↦ g A gᵀ`, `B ↦ g B gᵀ`, `w ↦ g w` for every `g`
of determinant one when `A` and `B` are antisymmetric, and not zero at some antisymmetric `A` and `B`, exactly when
`n = 5`. For `n = 5` it is `wedgePair`, `∑ ε_{ijklm} A_{ij} B_{kl} w_m`: with the antisymmetric matrices as the `10` of
`wedge_content`, the coupling `10 · 10 · 5` through which the up-type quarks get their masses in the model of Georgi and
Glashow (textbook). The five comes from the choice of the fields, two antisymmetric tensors and a vector. -/
theorem coupling_two_tens_iff (n : ℕ) :
    (∃ t : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ,
      (∀ g : Matrix (Fin n) (Fin n) ℂ, g.det = 1 → ∀ (A B : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ),
        Aᵀ = -A → Bᵀ = -B → t (g * A * gᵀ) (g * B * gᵀ) (g *ᵥ w) = t A B w) ∧
      ∃ (A B : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ), Aᵀ = -A ∧ Bᵀ = -B ∧ t A B w ≠ 0) ↔ n = 5 := by
  refine ⟨fun ⟨t, ht, A, B, w, hA, hB, h0⟩ => coupling_two_tens_five t ht hA hB h0, ?_⟩
  rintro rfl
  refine ⟨wedgeCoupling, fun g hg A B w _ _ => ?_,
    Matrix.vecMulVec (unitRow 0) (unitRow 1) - Matrix.vecMulVec (unitRow 1) (unitRow 0),
    Matrix.vecMulVec (unitRow 2) (unitRow 3) - Matrix.vecMulVec (unitRow 3) (unitRow 2), unitRow 4,
    antisymm_vecMulVec _ _, antisymm_vecMulVec _ _, ?_⟩
  · rw [wedgeCoupling_apply, wedgeCoupling_apply, wedgePair_conj, hg, one_mul]
  · rw [wedgeCoupling_apply, wedgePair_decomposable, unitRows_det]
    norm_num

/-- **Three vectors have an invariant coupling only in three variables.** Let `n ≠ 1` and let `t` be linear in each of
three vectors and unchanged when they are replaced by `g x`, `g y`, `g z`, for every `g` of determinant one. If
`t x y z ≠ 0` for some `x`, `y`, `z`, then `n = 3`: the matrix `ζ · 1` multiplies `t` by `ζ³`. For `n = 1` every
trilinear form qualifies, since only `g = 1` has determinant one. -/
theorem coupling_three_vectors_three {n : ℕ} (hn1 : n ≠ 1)
    (t : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (ht : ∀ g : Matrix (Fin n) (Fin n) ℂ, g.det = 1 → ∀ x y z : Fin n → ℂ,
      t (g *ᵥ x) (g *ᵥ y) (g *ᵥ z) = t x y z)
    {x y z : Fin n → ℂ} (h0 : t x y z ≠ 0) : n = 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (by rw [show z = 0 from funext fun i => Fin.elim0 i, map_zero]) h0
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_, Complex.isPrimitiveRoot_exp n hn.ne'⟩
  have key := ht _ (scalar_det hζ) x y z
  simp only [scalar_mulVec, map_smul, LinearMap.smul_apply, smul_eq_mul] at key
  have h3 : ζ ^ 3 = 1 := by
    have h : (ζ ^ 3 - 1) * t x y z = 0 := by linear_combination key
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right h0)
  rcases (Nat.dvd_prime Nat.prime_three).mp ((hζ.pow_eq_one_iff_dvd 3).mp h3) with h | h
  · exact absurd h hn1
  · exact h

/-- **A coupling of three vectors exists exactly in three variables.** For `n ≠ 1` there is a trilinear form on `ℂⁿ`
that no `g` of determinant one changes and that is not zero, exactly when `n = 3`; for `n = 3` it is the determinant,
which makes the colour singlet of three quarks (textbook). -/
theorem coupling_three_vectors_iff {n : ℕ} (hn1 : n ≠ 1) :
    (∃ t : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ,
      (∀ g : Matrix (Fin n) (Fin n) ℂ, g.det = 1 → ∀ x y z : Fin n → ℂ,
        t (g *ᵥ x) (g *ᵥ y) (g *ᵥ z) = t x y z) ∧
      ∃ x y z : Fin n → ℂ, t x y z ≠ 0) ↔ n = 3 := by
  refine ⟨fun ⟨t, ht, x, y, z, h0⟩ => coupling_three_vectors_three hn1 t ht h0, ?_⟩
  rintro rfl
  refine ⟨colourCoupling, fun g hg x y z => ?_, (1 : Matrix (Fin 3) (Fin 3) ℂ) 0, (1 : Matrix (Fin 3) (Fin 3) ℂ) 1,
    (1 : Matrix (Fin 3) (Fin 3) ℂ) 2, ?_⟩
  · rw [colourCoupling_apply, colourCoupling_apply, colourDet_conj, hg, one_mul]
  · rw [colourCoupling_apply]
    have h1 : Matrix.of ![(1 : Matrix (Fin 3) (Fin 3) ℂ) 0, (1 : Matrix (Fin 3) (Fin 3) ℂ) 1,
        (1 : Matrix (Fin 3) (Fin 3) ℂ) 2] = 1 := by
      ext i j
      fin_cases i <;> rfl
    rw [h1, Matrix.det_one]
    exact one_ne_zero

end Couplings

/-! ### Turning any direction into any other: at most three variables, and one copy

Kac (1998) calls a module `V` of a Lie superalgebra `g` *strongly transitive* if it is faithful and irreducible and
`g · v = V` for every nonzero even `v`. One step of his classification of the simple linearly compact Lie superalgebras
uses that `Λ²sl_n`, with the centre of the even part acting by scalars, is strongly transitive only for `n = 2` and `3`.
The condition `g · v = V` is proved here for all matrices acting on the antisymmetric `n × n` matrices by
`M ↦ A M + M Aᵀ`: it holds exactly when `n ≤ 3` (`antisymm_reach_iff`). For two matrices acting on `k × u` matrices by
`M ↦ X M + M Yᵀ` it holds exactly when `k ≤ 1` or `u ≤ 1` (`tensor_reach_iff`), so `u ≥ 2` copies of a representation of
size `k ≥ 2` never satisfy it, even when matrices act on the copies too. This is about even vectors: a module that is
odd throughout passes with nothing to check, and those of `E(5|10)` and `E(3|6)` are odd throughout (Kac 2002,
pp. 326–328). Both facts are elementary. They say which even modules pass the condition, not why nature would use it. -/

section StrongTransitivity

open scoped Matrix

/-- At an entry `(i, j)` where `u` and `v` both vanish, `A (u vᵀ − v uᵀ) + (u vᵀ − v uᵀ) Aᵀ` is zero. -/
private theorem wedge_action_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) (i j : Fin n)
    (hui : u i = 0) (hvi : v i = 0) (huj : u j = 0) (hvj : v j = 0) :
    (A * (Matrix.vecMulVec u v - Matrix.vecMulVec v u) + (Matrix.vecMulVec u v - Matrix.vecMulVec v u) * Aᵀ) i j =
      0 := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, hui, hvi, huj, hvj,
    mul_zero, zero_mul, sub_self, Finset.sum_const_zero, add_zero]

/-- At an entry `(i, j)` where `p i = 0` and `q j = 0`, `X (p qᵀ) + (p qᵀ) Yᵀ` is zero. -/
private theorem tensor_action_entry {k u : ℕ} (X : Matrix (Fin k) (Fin k) ℂ) (Y : Matrix (Fin u) (Fin u) ℂ)
    (p : Fin k → ℂ) (q : Fin u → ℂ) (i : Fin k) (j : Fin u) (hp : p i = 0) (hq : q j = 0) :
    (X * Matrix.vecMulVec p q + Matrix.vecMulVec p q * Yᵀ) i j = 0 := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, hp, hq, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero]

/-- The antisymmetric matrix `E_{ab} − E_{ba}`. -/
private noncomputable def wedgeUnit {n : ℕ} (a b : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.vecMulVec ((1 : Matrix (Fin n) (Fin n) ℂ) a) ((1 : Matrix (Fin n) (Fin n) ℂ) b) -
    Matrix.vecMulVec ((1 : Matrix (Fin n) (Fin n) ℂ) b) ((1 : Matrix (Fin n) (Fin n) ℂ) a)

private theorem wedgeUnit_antisymm {n : ℕ} (a b : Fin n) : (wedgeUnit a b)ᵀ = -wedgeUnit a b := by
  rw [wedgeUnit]
  exact antisymm_vecMulVec _ _

private theorem wedgeUnit_self {n : ℕ} {a b : Fin n} (hab : a ≠ b) : wedgeUnit a b a b = 1 := by
  rw [wedgeUnit, Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, Matrix.one_apply_eq,
    Matrix.one_apply_eq, Matrix.one_apply_ne hab.symm, mul_one, zero_mul, sub_zero]

private theorem wedgeUnit_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {a b c d : Fin n} (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) : (A * wedgeUnit a b + wedgeUnit a b * Aᵀ) c d = 0 := by
  rw [wedgeUnit]
  exact wedge_action_entry A ((1 : Matrix (Fin n) (Fin n) ℂ) a) ((1 : Matrix (Fin n) (Fin n) ℂ) b) c d
    (Matrix.one_apply_ne hac) (Matrix.one_apply_ne hbc) (Matrix.one_apply_ne had) (Matrix.one_apply_ne hbd)

/-- The antisymmetric `2 × 2` matrix with entry `x` above the diagonal. -/
private noncomputable def skewTwo (x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, x; -x, 0]

private theorem skewTwo_zero : skewTwo 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewTwo]

private theorem skewTwo_eq (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : Mᵀ = -M) : skewTwo (M 0 1) = M := by
  have h : ∀ i j, M j i = -M i j := fun i j => by
    have e := congrFun (congrFun hM i) j
    rwa [Matrix.transpose_apply, Matrix.neg_apply] at e
  have d0 : M 0 0 = 0 := by linear_combination h 0 0 / 2
  have d1 : M 1 1 = 0 := by linear_combination h 1 1 / 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewTwo, d0, d1, h 0 1]

private theorem skewTwo_action (c x : ℂ) :
    c • (1 : Matrix (Fin 2) (Fin 2) ℂ) * skewTwo x + skewTwo x * (c • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᵀ =
      skewTwo (2 * c * x) := by
  rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j
  · change c * 0 + c * 0 = 0
    ring1
  · change c * x + c * x = 2 * c * x
    ring1
  · change c * -x + c * -x = -(2 * c * x)
    ring1
  · change c * 0 + c * 0 = 0
    ring1

/-- The antisymmetric `3 × 3` matrix of a vector `m`. -/
private noncomputable def crossMat (m : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, m 2, -m 1; -m 2, 0, m 0; m 1, -m 0, 0]

/-- The matrix `c · 1 − w vᵀ` with `2 c = w · v`; it carries `crossMat m` to `crossMat v` when `w · m = 1`. -/
private noncomputable def crossAct (w v : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / 2 - w 0 * v 0, -(w 0 * v 1), -(w 0 * v 2);
    -(w 1 * v 0), (w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / 2 - w 1 * v 1, -(w 1 * v 2);
    -(w 2 * v 0), -(w 2 * v 1), (w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / 2 - w 2 * v 2]

private theorem crossMat_zero : crossMat 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMat]

private theorem crossMat_eq (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : Mᵀ = -M) :
    crossMat ![M 1 2, M 2 0, M 0 1] = M := by
  have h : ∀ i j, M j i = -M i j := fun i j => by
    have e := congrFun (congrFun hM i) j
    rwa [Matrix.transpose_apply, Matrix.neg_apply] at e
  have d0 : M 0 0 = 0 := by linear_combination h 0 0 / 2
  have d1 : M 1 1 = 0 := by linear_combination h 1 1 / 2
  have d2 : M 2 2 = 0 := by linear_combination h 2 2 / 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMat, d0, d1, d2, h 2 0, h 0 1, h 1 2]

private theorem crossMat_action (m v w : Fin 3 → ℂ) :
    crossAct w v * crossMat m + crossMat m * (crossAct w v)ᵀ =
      crossMat v + (w 0 * m 0 + w 1 * m 1 + w 2 * m 2 - 1) • crossMat v := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul,
    Matrix.transpose_apply]
  fin_cases i <;> fin_cases j
  · change ((w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / 2 - w 0 * v 0) * (0) +
        (-(w 0 * v 1)) * (-m 2) +
        (-(w 0 * v 2)) * (m 1) +
        ((0) * ((w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / 2 - w 0 * v 0) +
        (m 2) * (-(w 0 * v 1)) +
        (-m 1) * (-(w 0 * v 2))) =
        (0) + (w 0 * m 0 + w 1 * m 1 + w 2 * m 2 - 1) * (0)
    ring1
  · change ((w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / 2 - w 0 * v 0) * (m 2) +
        (-(w 0 * v 1)) * (0) +
        (-(w 0 * v 2)) * (-m 0) +
        ((0) * (-(w 1 * v 0)) +
        (m 2) * ((w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / 2 - w 1 * v 1) +
        (-m 1) * (-(w 1 * v 2))) =
        (v 2) + (w 0 * m 0 + w 1 * m 1 + w 2 * m 2 - 1) * (v 2)
    ring1
  · change ((w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / 2 - w 0 * v 0) * (-m 1) +
        (-(w 0 * v 1)) * (m 0) +
        (-(w 0 * v 2)) * (0) +
        ((0) * (-(w 2 * v 0)) +
        (m 2) * (-(w 2 * v 1)) +
        (-m 1) * ((w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / 2 - w 2 * v 2)) =
        (-v 1) + (w 0 * m 0 + w 1 * m 1 + w 2 * m 2 - 1) * (-v 1)
    ring1
  · change (-(w 1 * v 0)) * (0) +
        ((w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / 2 - w 1 * v 1) * (-m 2) +
        (-(w 1 * v 2)) * (m 1) +
        ((-m 2) * ((w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / 2 - w 0 * v 0) +
        (0) * (-(w 0 * v 1)) +
        (m 0) * (-(w 0 * v 2))) =
        (-v 2) + (w 0 * m 0 + w 1 * m 1 + w 2 * m 2 - 1) * (-v 2)
    ring1
  · change (-(w 1 * v 0)) * (m 2) +
        ((w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / 2 - w 1 * v 1) * (0) +
        (-(w 1 * v 2)) * (-m 0) +
        ((-m 2) * (-(w 1 * v 0)) +
        (0) * ((w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / 2 - w 1 * v 1) +
        (m 0) * (-(w 1 * v 2))) =
        (0) + (w 0 * m 0 + w 1 * m 1 + w 2 * m 2 - 1) * (0)
    ring1
  · change (-(w 1 * v 0)) * (-m 1) +
        ((w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / 2 - w 1 * v 1) * (m 0) +
        (-(w 1 * v 2)) * (0) +
        ((-m 2) * (-(w 2 * v 0)) +
        (0) * (-(w 2 * v 1)) +
        (m 0) * ((w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / 2 - w 2 * v 2)) =
        (v 0) + (w 0 * m 0 + w 1 * m 1 + w 2 * m 2 - 1) * (v 0)
    ring1
  · change (-(w 2 * v 0)) * (0) +
        (-(w 2 * v 1)) * (-m 2) +
        ((w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / 2 - w 2 * v 2) * (m 1) +
        ((m 1) * ((w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / 2 - w 0 * v 0) +
        (-m 0) * (-(w 0 * v 1)) +
        (0) * (-(w 0 * v 2))) =
        (v 1) + (w 0 * m 0 + w 1 * m 1 + w 2 * m 2 - 1) * (v 1)
    ring1
  · change (-(w 2 * v 0)) * (m 2) +
        (-(w 2 * v 1)) * (0) +
        ((w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / 2 - w 2 * v 2) * (-m 0) +
        ((m 1) * (-(w 1 * v 0)) +
        (-m 0) * ((w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / 2 - w 1 * v 1) +
        (0) * (-(w 1 * v 2))) =
        (-v 0) + (w 0 * m 0 + w 1 * m 1 + w 2 * m 2 - 1) * (-v 0)
    ring1
  · change (-(w 2 * v 0)) * (-m 1) +
        (-(w 2 * v 1)) * (m 0) +
        ((w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / 2 - w 2 * v 2) * (0) +
        ((m 1) * (-(w 2 * v 0)) +
        (-m 0) * (-(w 2 * v 1)) +
        (0) * ((w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / 2 - w 2 * v 2)) =
        (0) + (w 0 * m 0 + w 1 * m 1 + w 2 * m 2 - 1) * (0)
    ring1

private theorem exists_dual_one (m : Fin 3 → ℂ) (hm : m ≠ 0) :
    ∃ w : Fin 3 → ℂ, w 0 * m 0 + w 1 * m 1 + w 2 * m 2 = 1 := by
  by_cases h0 : m 0 = 0
  · by_cases h1 : m 1 = 0
    · have h2 : m 2 ≠ 0 := fun h2 => hm (by
        ext k
        fin_cases k <;> simp [h0, h1, h2])
      refine ⟨![0, 0, (m 2)⁻¹], ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination inv_mul_cancel₀ h2
    · refine ⟨![0, (m 1)⁻¹, 0], ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination inv_mul_cancel₀ h1
  · refine ⟨![(m 0)⁻¹, 0, 0], ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination inv_mul_cancel₀ h0

/-- **Matrices carry any nonzero antisymmetric matrix to any antisymmetric one exactly in at most three variables.**
For `n × n` complex matrices, every antisymmetric `N` is `A M + M Aᵀ` for some `A`, whichever nonzero antisymmetric
`M` is given, exactly when `n ≤ 3`. This is the condition `g · v = V` of strong transitivity for all matrices acting on
the antisymmetric ones. For `n ≥ 4` and `M = E₁₂ − E₂₁`, `A M + M Aᵀ` vanishes outside the first two rows and columns,
so it is never `E₃₄ − E₄₃`. For `n = 3` an antisymmetric matrix is a vector of `ℂ³` written as a matrix, and for
`n = 2` a multiple of one matrix; for `n ≤ 1` there is no nonzero antisymmetric matrix. Kac uses the fact in his
classification (V. G. Kac, ESI preprint 605, 1998, p. 43: "`Λ²sl_n` is strongly transitive only for `n = 2` and
`3`"). -/
theorem antisymm_reach_iff (n : ℕ) :
    (∀ M : Matrix (Fin n) (Fin n) ℂ, Mᵀ = -M → M ≠ 0 → ∀ N : Matrix (Fin n) (Fin n) ℂ, Nᵀ = -N →
      ∃ A : Matrix (Fin n) (Fin n) ℂ, A * M + M * Aᵀ = N) ↔ n ≤ 3 := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by simp)
    have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by simp)
    have h03 : (⟨0, by omega⟩ : Fin n) ≠ ⟨3, by omega⟩ := Fin.ne_of_val_ne (by simp)
    have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by simp)
    have h13 : (⟨1, by omega⟩ : Fin n) ≠ ⟨3, by omega⟩ := Fin.ne_of_val_ne (by simp)
    have h23 : (⟨2, by omega⟩ : Fin n) ≠ ⟨3, by omega⟩ := Fin.ne_of_val_ne (by simp)
    have hM0 : wedgeUnit (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ≠ 0 := fun h0 => by
      have e := congrFun (congrFun h0 (⟨0, by omega⟩ : Fin n)) (⟨1, by omega⟩ : Fin n)
      rw [wedgeUnit_self h01, Matrix.zero_apply] at e
      exact one_ne_zero e
    obtain ⟨A, hA⟩ := h (wedgeUnit ⟨0, by omega⟩ ⟨1, by omega⟩) (wedgeUnit_antisymm _ _) hM0
      (wedgeUnit ⟨2, by omega⟩ ⟨3, by omega⟩) (wedgeUnit_antisymm _ _)
    have e := congrFun (congrFun hA (⟨2, by omega⟩ : Fin n)) (⟨3, by omega⟩ : Fin n)
    rw [wedgeUnit_entry A h02 h03 h12 h13, wedgeUnit_self h23] at e
    exact zero_ne_one e
  · intro hn
    interval_cases n
    · intro M _ hM0
      exact (hM0 (Matrix.ext fun i _ => Fin.elim0 i)).elim
    · intro M hM hM0
      exfalso
      apply hM0
      ext i j
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      have e := congrFun (congrFun hM 0) 0
      rw [Matrix.transpose_apply, Matrix.neg_apply] at e
      show M 0 0 = 0
      linear_combination e / 2
    · intro M hM hM0 N hN
      have hm : M 0 1 ≠ 0 := fun h0 => hM0 (by rw [← skewTwo_eq M hM, h0, skewTwo_zero])
      have key := skewTwo_action (N 0 1 / (2 * M 0 1)) (M 0 1)
      have h2 : 2 * (N 0 1 / (2 * M 0 1)) * M 0 1 = N 0 1 := by
        linear_combination div_mul_cancel₀ (N 0 1) (mul_ne_zero two_ne_zero hm)
      rw [h2, skewTwo_eq M hM, skewTwo_eq N hN] at key
      exact ⟨_, key⟩
    · intro M hM hM0 N hN
      have hm : (![M 1 2, M 2 0, M 0 1] : Fin 3 → ℂ) ≠ 0 :=
        fun h0 => hM0 (by rw [← crossMat_eq M hM, h0, crossMat_zero])
      obtain ⟨w, hw⟩ := exists_dual_one _ hm
      have key := crossMat_action ![M 1 2, M 2 0, M 0 1] ![N 1 2, N 2 0, N 0 1] w
      rw [hw, sub_self, zero_smul, add_zero, crossMat_eq M hM, crossMat_eq N hN] at key
      exact ⟨_, key⟩

/-- The matrix with one entry `1`, in row `a` and column `b`. -/
private noncomputable def unitMat {k u : ℕ} (a : Fin k) (b : Fin u) : Matrix (Fin k) (Fin u) ℂ :=
  Matrix.vecMulVec ((1 : Matrix (Fin k) (Fin k) ℂ) a) ((1 : Matrix (Fin u) (Fin u) ℂ) b)

private theorem unitMat_self {k u : ℕ} (a : Fin k) (b : Fin u) : unitMat a b a b = 1 := by
  rw [unitMat, Matrix.vecMulVec_apply, Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one]

private theorem unitMat_entry {k u : ℕ} (X : Matrix (Fin k) (Fin k) ℂ) (Y : Matrix (Fin u) (Fin u) ℂ) {a a' : Fin k}
    {b b' : Fin u} (ha : a ≠ a') (hb : b ≠ b') : (X * unitMat a b + unitMat a b * Yᵀ) a' b' = 0 := by
  rw [unitMat]
  exact tensor_action_entry X Y ((1 : Matrix (Fin k) (Fin k) ℂ) a) ((1 : Matrix (Fin u) (Fin u) ℂ) b) a' b'
    (Matrix.one_apply_ne ha) (Matrix.one_apply_ne hb)

/-- **Matrices on both sides carry any nonzero matrix to any matrix only when there is one row or one column.** For
`k × u` complex matrices, every `N` is `X M + M Yᵀ` for some `X` and `Y`, whichever nonzero `M` is given, exactly when
`k ≤ 1` or `u ≤ 1`. This is the condition `g · v = V` for the matrices in `k` and in `u` variables acting on
`ℂᵏ ⊗ ℂᵘ`. For `k, u ≥ 2`, `X E₁₁ + E₁₁ Yᵀ` vanishes outside the first row and column, so it is never `E₂₂`: `u ≥ 2`
copies of a representation of size `k ≥ 2` never satisfy the condition for even vectors, even when matrices act on the
copies too. -/
theorem tensor_reach_iff (k u : ℕ) :
    (∀ M : Matrix (Fin k) (Fin u) ℂ, M ≠ 0 → ∀ N : Matrix (Fin k) (Fin u) ℂ,
      ∃ (X : Matrix (Fin k) (Fin k) ℂ) (Y : Matrix (Fin u) (Fin u) ℂ), X * M + M * Yᵀ = N) ↔ k ≤ 1 ∨ u ≤ 1 := by
  constructor
  · intro h
    by_contra hku
    push Not at hku
    obtain ⟨hk, hu⟩ := hku
    have ha : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by simp)
    have hb : (⟨0, by omega⟩ : Fin u) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by simp)
    have hM0 : unitMat (⟨0, by omega⟩ : Fin k) (⟨0, by omega⟩ : Fin u) ≠ 0 := fun h0 => by
      have e := congrFun (congrFun h0 (⟨0, by omega⟩ : Fin k)) (⟨0, by omega⟩ : Fin u)
      rw [unitMat_self, Matrix.zero_apply] at e
      exact one_ne_zero e
    obtain ⟨X, Y, hXY⟩ := h _ hM0 (unitMat (⟨1, by omega⟩ : Fin k) (⟨1, by omega⟩ : Fin u))
    have e := congrFun (congrFun hXY (⟨1, by omega⟩ : Fin k)) (⟨1, by omega⟩ : Fin u)
    rw [unitMat_entry X Y ha hb, unitMat_self] at e
    exact zero_ne_one e
  · rintro (hk | hu)
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · intro M hM0
        exact (hM0 (Matrix.ext fun i _ => Fin.elim0 i)).elim
      · intro M hM0 N
        obtain ⟨b, hb⟩ : ∃ b, M 0 b ≠ 0 := by
          by_contra hcon
          push Not at hcon
          apply hM0
          ext i j
          obtain rfl : i = 0 := Subsingleton.elim _ _
          rw [hcon j, Matrix.zero_apply]
        refine ⟨0, Matrix.of fun j l => if l = b then N 0 j / M 0 b else 0, ?_⟩
        ext i j
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rw [Matrix.zero_mul, zero_add, Matrix.mul_apply, Finset.sum_eq_single b]
        · rw [Matrix.transpose_apply, Matrix.of_apply, ite_eq_left rfl, mul_div_assoc', mul_div_cancel_left₀ _ hb]
        · intro l _ hl
          rw [Matrix.transpose_apply, Matrix.of_apply, ite_eq_right hl, mul_zero]
        · intro hb'
          exact absurd (Finset.mem_univ b) hb'
    · obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
      · intro M hM0
        exact (hM0 (Matrix.ext fun _ j => Fin.elim0 j)).elim
      · intro M hM0 N
        obtain ⟨a, ha⟩ : ∃ a, M a 0 ≠ 0 := by
          by_contra hcon
          push Not at hcon
          apply hM0
          ext i j
          obtain rfl : j = 0 := Subsingleton.elim _ _
          rw [hcon i, Matrix.zero_apply]
        refine ⟨Matrix.of fun i l => if l = a then N i 0 / M a 0 else 0, 0, ?_⟩
        ext i j
        obtain rfl : j = 0 := Subsingleton.elim _ _
        rw [Matrix.transpose_zero, Matrix.mul_zero, add_zero, Matrix.mul_apply, Finset.sum_eq_single a]
        · rw [Matrix.of_apply, ite_eq_left rfl, div_mul_cancel₀ _ ha]
        · intro l _ hl
          rw [Matrix.of_apply, ite_eq_right hl, zero_mul]
        · intro ha'
          exact absurd (Finset.mem_univ a) ha'

end StrongTransitivity

/-! ### One half-spinor, at most one net family

Let the Standard Model's group act on `ℝ^{2m}`. The two half-spinors of `Spin(2m)` differ in character by a product of
`m` factors `y^{1/2} − y^{−1/2}` over the weights, and one family minus its mirror by the same product over the five
weights of `5 + 5̄` (textbook). Along a one-parameter subgroup of the torus both become, up to sign and a power of the
variable, products of factors `X^a − 1`. If the net content of one half-spinor is `N` families, comparing the
multiplicity of the root `1` and the leading coefficients gives `m = 5` and `N = ±1` (`half_spinor_one_family`): one
half-spinor, of any size and for every action of the group, carries one net family or none. Only the polynomial step is
formalised. -/

section OneSpinor

open Polynomial

/-- `X^a − 1 ≠ 0` in `ℤ[X]` when `a ≥ 1`: its leading coefficient is `1`. -/
private theorem spinorFactor_ne_zero {a : ℕ} (ha : 0 < a) : (X ^ a - 1 : ℤ[X]) ≠ 0 := by
  intro h
  have e := leadingCoeff_X_pow_sub_one (R := ℤ) ha
  rw [h, leadingCoeff_zero] at e
  exact zero_ne_one e

/-- `X^a − 1` has the root `1` exactly once when `a ≥ 1`: it is `1 + X + ⋯ + X^{a−1}` times `X − 1`, and the first
factor is `a` at `1`. -/
private theorem spinorFactor_rootMultiplicity {a : ℕ} (ha : 0 < a) : rootMultiplicity 1 (X ^ a - 1 : ℤ[X]) = 1 := by
  have hq : (∑ i ∈ Finset.range a, (X : ℤ[X]) ^ i).eval 1 = a := by
    rw [eval_geom_sum]
    simp
  have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  have hq0 : (∑ i ∈ Finset.range a, (X : ℤ[X]) ^ i) ≠ 0 := fun h0 => ha' (by rw [← hq, h0, eval_zero])
  have hr : ¬ (∑ i ∈ Finset.range a, (X : ℤ[X]) ^ i).IsRoot 1 := fun h1 => ha' (by rw [← hq]; exact h1)
  have key : (X ^ a - 1 : ℤ[X]) = (∑ i ∈ Finset.range a, (X : ℤ[X]) ^ i) * (X - C 1) ^ 1 := by
    rw [pow_one, C_1, geom_sum_mul]
  rw [key, rootMultiplicity_mul_X_sub_C_pow hq0, rootMultiplicity_eq_zero hr, zero_add]

/-- The root `1` of `∏ (X^{a_i} − 1)`, all `a_i ≥ 1`, has multiplicity the number of factors. -/
private theorem spinorProduct_rootMultiplicity {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 0 < a i) :
    rootMultiplicity 1 (∏ i, (X ^ a i - 1 : ℤ[X])) = m := by
  induction m with
  | zero => rw [Fin.prod_univ_zero, ← C_1, rootMultiplicity_C]
  | succ k ih =>
    have h1 : rootMultiplicity 1 (∏ i : Fin k, (X ^ a i.succ - 1 : ℤ[X])) = k := ih _ fun i => ha i.succ
    have h0 : (X ^ a 0 - 1 : ℤ[X]) * ∏ i : Fin k, (X ^ a i.succ - 1 : ℤ[X]) ≠ 0 :=
      mul_ne_zero (spinorFactor_ne_zero (ha 0))
        (Finset.prod_ne_zero_iff.mpr fun i _ => spinorFactor_ne_zero (ha i.succ))
    rw [Fin.prod_univ_succ, rootMultiplicity_mul h0, spinorFactor_rootMultiplicity (ha 0), h1, add_comm]

/-- **One half-spinor carries at most one net family.** In `ℤ[X]`, let `s = ±1`, `N ≠ 0`, all `a i ≥ 1`, all `b j ≥ 1`,
and `s X^c ∏_{i < m} (X^{a_i} − 1) = N X^d ∏_{j < 5} (X^{b_j} − 1)`. Then `m = 5` and `N = ±1`: the root `1` has
multiplicity `m` on the left and `5` on the right, and the leading coefficients are `s` and `N`. Reading (textbook, not
formalised): let the Standard Model's group act on `ℝ^{2m}`, with weights `y_j^{±1}` on a maximal torus. The two
half-spinors of `Spin(2m)` differ in character by `∏_j (y_j^{1/2} − y_j^{−1/2})`, and one family minus its mirror (the
sixteen fields, the chiral spinor of `Spin(10)` on `5 + 5̄`) by the same product over the five weights `z_j` of the `5`.
If the net content of one half-spinor is `N ≠ 0` families, no `y_j` is trivial on the group, so along a one-parameter
subgroup that avoids the finitely many kernels every `y_j^{1/2}` and `z_j^{1/2}` becomes `u^α` with `α` a nonzero
integer; each factor is then `± u^k (u^{2|α|} − 1)`, and clearing powers of `u` gives the identity above with `±N` in
place of `N`. So the internal space has ten dimensions, and the half-spinor carries one net family or one net mirror,
for every action of the group on `ℝ^{2m}`: three net families never come from one half-spinor, of any size. Copies of it
give as many families as copies. -/
theorem half_spinor_one_family {m c d : ℕ} (a : Fin m → ℕ) (b : Fin 5 → ℕ) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) {s N : ℤ} (hs : s = 1 ∨ s = -1) (hN : N ≠ 0)
    (h : C s * X ^ c * ∏ i, (X ^ a i - 1 : ℤ[X]) = C N * X ^ d * ∏ j, (X ^ b j - 1 : ℤ[X])) :
    m = 5 ∧ (N = 1 ∨ N = -1) := by
  have mult : ∀ (k e : ℕ) (t : ℤ) (f : Fin k → ℕ), t ≠ 0 → (∀ i, 0 < f i) →
      rootMultiplicity 1 (C t * X ^ e * ∏ i, (X ^ f i - 1 : ℤ[X])) = k := by
    intro k e t f ht hf
    have hX : ¬ (X ^ e : ℤ[X]).IsRoot 1 := fun hr => by
      change eval 1 (X ^ e : ℤ[X]) = 0 at hr
      rw [eval_pow, eval_X, one_pow] at hr
      exact one_ne_zero hr
    have hP : (X ^ e : ℤ[X]) * ∏ i, (X ^ f i - 1 : ℤ[X]) ≠ 0 :=
      mul_ne_zero (pow_ne_zero e X_ne_zero) (Finset.prod_ne_zero_iff.mpr fun i _ => spinorFactor_ne_zero (hf i))
    have hC : (C t : ℤ[X]) ≠ 0 := fun h0 => ht (by rw [← leadingCoeff_C t, h0, leadingCoeff_zero])
    rw [mul_assoc, rootMultiplicity_mul (mul_ne_zero hC hP), rootMultiplicity_C, zero_add, rootMultiplicity_mul hP,
      rootMultiplicity_eq_zero hX, zero_add, spinorProduct_rootMultiplicity f hf]
  have lead : ∀ (k e : ℕ) (t : ℤ) (f : Fin k → ℕ), (∀ i, 0 < f i) →
      (C t * X ^ e * ∏ i, (X ^ f i - 1 : ℤ[X])).leadingCoeff = t := by
    intro k e t f hf
    have hP : (∏ i, (X ^ f i - 1 : ℤ[X])).leadingCoeff = 1 := by
      rw [leadingCoeff_prod]
      exact Finset.prod_eq_one fun i _ => leadingCoeff_X_pow_sub_one (hf i)
    rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, hP, mul_one, mul_one]
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hm : m = 5 := by
    have e := mult m c s a hs0 ha
    rw [h, mult 5 d N b hN hb] at e
    exact e.symm
  have hNs : N = s := by
    have e := lead m c s a ha
    rw [h, lead 5 d N b hb] at e
    exact e
  exact ⟨hm, by rw [hNs]; exact hs⟩

end OneSpinor

/-! ### The lock's ring has no even unimodular Hermitian form

Let `ω ∈ ℂ` be a root of `X² + X + 1`, so that `ℤ[ω] = {a + bω : a, b ∈ ℤ}` is the lock's ring. Call a Hermitian
matrix `H` with entries in `ℤ[ω]` *even* if `x* H x` is an even integer for every `x ∈ ℤ[ω]^n`. Testing `x = e_i`,
`e_i + e_j` and `e_i + ω e_j` shows that every entry of an even `H` lies in `2ℤ[ω]`, so `det H` is `2^n` times an
element of `ℤ[ω]` and `|det H| ≠ 1` (`eisenstein_even_not_unimodular`): over the lock's ring no even Hermitian form is
unimodular, in any rank. The first step is the argument of Lemma 1 of Kim, Kim and Park (arXiv 0809.0799, p. 3), here
for `ℚ(√−3)` and in matrix form; the determinant is added. -/

section EvenHermitian

open scoped Matrix

/-- `ω̄ = −1 − ω` for a complex root `ω` of `X² + X + 1`: the root is not real, so its conjugate is the other root. -/
private theorem eis_conj {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) : star ω = -1 - ω := by
  have h2 : ω * ω + ω + 1 = 0 := by linear_combination hω
  have hre := congrArg Complex.re h2
  have him := congrArg Complex.im h2
  rw [Complex.add_re, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re] at hre
  rw [Complex.add_im, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im] at him
  have hx : 2 * ω.re + 1 = 0 := by
    have h3 : ω.im * (2 * ω.re + 1) = 0 := by linear_combination him
    rcases mul_eq_zero.mp h3 with h | h
    · rw [h] at hre
      exfalso
      nlinarith [sq_nonneg (2 * ω.re + 1)]
    · exact h
  rw [Complex.star_def]
  apply Complex.ext
  · rw [Complex.conj_re, Complex.sub_re, Complex.neg_re, Complex.one_re]
    linarith
  · rw [Complex.conj_im, Complex.sub_im, Complex.neg_im, Complex.one_im]
    ring

/-- The lock's ring `ℤ[ω] = {a + bω : a, b ∈ ℤ}` inside `ℂ`, for a root `ω` of `X² + X + 1`. -/
private def eisSubring {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) : Subring ℂ where
  carrier := {z | ∃ a b : ℤ, z = a + b * ω}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a * c - b * d, a * d + b * c - b * d, by push_cast; linear_combination ((b : ℂ) * d) * hω⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩

private theorem mem_eisSubring {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) {z : ℂ} :
    z ∈ eisSubring hω ↔ ∃ a b : ℤ, z = a + b * ω :=
  Iff.rfl

/-- A matrix with entries in `ℤ[ω]` has its determinant in `ℤ[ω]`. -/
private theorem eis_det_mem {n : ℕ} {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (A B : Fin n → Fin n → ℤ) :
    ∃ p q : ℤ, (Matrix.of fun i j => (A i j : ℂ) + B i j * ω).det = p + q * ω := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) (eisSubring hω),
      (eisSubring hω).subtype.mapMatrix M = Matrix.of fun i j => (A i j : ℂ) + B i j * ω :=
    ⟨Matrix.of fun i j => (⟨A i j + B i j * ω, (mem_eisSubring hω).mpr ⟨A i j, B i j, rfl⟩⟩ : eisSubring hω), rfl⟩
  obtain ⟨p, q, hpq⟩ := (mem_eisSubring hω).mp M.det.2
  refine ⟨p, q, ?_⟩
  rw [← hM, ← RingHom.map_det]
  exact hpq

/-- `|a + bω|² = a² − ab + b²`. -/
private theorem eis_normSq {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (p q : ℤ) :
    Complex.normSq (p + q * ω) = ((p ^ 2 - p * q + q ^ 2 : ℤ) : ℝ) := by
  rw [← Complex.ofReal_inj, ← Complex.mul_conj, starRingEnd_apply, star_add, star_mul', star_intCast, star_intCast,
    eis_conj hω]
  push_cast
  linear_combination (-((q : ℂ) ^ 2)) * hω

/-- **The lock's ring has no even unimodular Hermitian form.** Let `ω ∈ ℂ` with `ω² + ω + 1 = 0`, and let `H` be an
`n × n` Hermitian matrix, `n ≥ 1`, with entries in `ℤ[ω] = {a + bω : a, b ∈ ℤ}`. If `x* H x` is an even integer for
every `x ∈ ℤ[ω]^n`, then every entry of `H` lies in `2ℤ[ω]` and `|det H| ≠ 1`, so `H` is not unimodular (the
determinant of a Hermitian matrix is real, and a unimodular one over `ℤ[ω]` has determinant `±1`). The diagonal entries
are values of the form; for an entry `a + bω`, the vectors `e_i + e_j` and `e_i + ω e_j` give `2a − b` and `−a − b`
even, so `a` and `b` are even; then `det H = 2^n (p + qω)` with `p, q ∈ ℤ`, and `|det H|² = 4^n (p² − pq + q²)` is a
multiple of `4`. Over `ℚ(√−m)` with `m ≡ 3 (mod 4)`, the first step is the argument of Lemma 1 of B. M. Kim, J. Y. Kim
and P.-S. Park, *Even universal binary Hermitian lattices over imaginary quadratic fields*, arXiv 0809.0799, p. 3: "A
primitive even Hermitian lattice exists over the field `ℚ(√−m)` only when `m ≢ 3 (mod 4)`", proved with the vectors
`u + v` and `u + ωv`. The Lean covers `m = 3`, the lock's field, and adds the determinant. -/
theorem eisenstein_even_not_unimodular {n : ℕ} (hn : 0 < n) {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0)
    (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian) (hO : ∀ i j, ∃ a b : ℤ, H i j = a + b * ω)
    (heven : ∀ x : Fin n → ℂ, (∀ k, ∃ a b : ℤ, x k = a + b * ω) → ∃ m : ℤ, star x ⬝ᵥ (H *ᵥ x) = 2 * m) :
    (∀ i j, ∃ a b : ℤ, H i j = 2 * (a + b * ω)) ∧ ‖H.det‖ ≠ 1 := by
  have hc := eis_conj hω
  have quad : ∀ (i j : Fin n) (c : ℂ), star (Pi.single i 1 + Pi.single j c : Fin n → ℂ) ⬝ᵥ
      (H *ᵥ (Pi.single i 1 + Pi.single j c)) = H i i + H i j * c + star c * (H j i + H j j * c) := by
    intro i j c
    have row : ∀ k, (H *ᵥ (Pi.single i 1 + Pi.single j c)) k = H k i + H k j * c := by
      intro k
      change (fun l => H k l) ⬝ᵥ (Pi.single i 1 + Pi.single j c) = _
      rw [dotProduct_add, dotProduct_comm, single_dotProduct, dotProduct_comm, single_dotProduct]
      ring
    rw [star_add, ← Pi.single_star, ← Pi.single_star, star_one, add_dotProduct, single_dotProduct,
      single_dotProduct, row, row, one_mul]
  have memS : ∀ (i j : Fin n) (c : ℂ), (∃ a b : ℤ, c = a + b * ω) →
      ∀ k, ∃ a b : ℤ, (Pi.single i 1 + Pi.single j c : Fin n → ℂ) k = a + b * ω := by
    rintro i j c ⟨a, b, rfl⟩ k
    refine ⟨(if k = i then 1 else 0) + (if k = j then a else 0), if k = j then b else 0, ?_⟩
    rw [Pi.add_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> push_cast <;> ring
  have diag : ∀ i, ∃ m : ℤ, H i i = 2 * m := by
    intro i
    obtain ⟨m, hm⟩ := heven (Pi.single i 1 + Pi.single i 0) (memS i i 0 ⟨0, 0, by simp⟩)
    rw [quad] at hm
    exact ⟨m, by simpa using hm⟩
  have offd : ∀ i j, ∃ a b : ℤ, H i j = 2 * (a + b * ω) := by
    intro i j
    obtain ⟨a, b, hab⟩ := hO i j
    obtain ⟨mi, hmi⟩ := diag i
    obtain ⟨mj, hmj⟩ := diag j
    have hji : H j i = a + b * (-1 - ω) := by
      rw [← hH.apply j i, hab, star_add, star_mul', star_intCast, star_intCast, hc]
    obtain ⟨m1, hm1⟩ := heven (Pi.single i 1 + Pi.single j 1) (memS i j 1 ⟨1, 0, by simp⟩)
    obtain ⟨m2, hm2⟩ := heven (Pi.single i 1 + Pi.single j ω) (memS i j ω ⟨0, 1, by simp⟩)
    rw [quad, star_one] at hm1
    rw [quad, hc] at hm2
    have E1 : (2 * a - b : ℂ) = 2 * (m1 - mi - mj) := by linear_combination hm1 - hmi - hmj - hab - hji
    have E2 : (-a - b : ℂ) = 2 * (m2 - mi - mj) := by
      linear_combination hm2 - hmi - ω * hab - (-1 - ω) * hji - (-1 - ω) * ω * hmj - (2 * (b : ℂ) - 2 * mj) * hω
    refine ⟨m1 - m2 - a, a - m1 + mi + mj, ?_⟩
    push_cast
    linear_combination hab + (1 - ω) * E1 - E2
  choose A B hAB using offd
  obtain ⟨p, q, hpq⟩ := eis_det_mem hω A B
  have hH2 : H = (2 : ℂ) • Matrix.of fun i j => (A i j : ℂ) + B i j * ω := by
    ext i j
    rw [hAB i j]
    rfl
  have hdet : H.det = ((2 ^ n * p : ℤ) : ℂ) + ((2 ^ n * q : ℤ) : ℂ) * ω := by
    rw [hH2, Matrix.det_smul, Fintype.card_fin, hpq]
    push_cast
    ring
  refine ⟨fun i j => ⟨A i j, B i j, hAB i j⟩, fun h1 => ?_⟩
  have h2 : Complex.normSq H.det = 1 := by rw [Complex.normSq_eq_norm_sq, h1, one_pow]
  rw [hdet, eis_normSq hω] at h2
  have h3 : (2 ^ n * p) ^ 2 - 2 ^ n * p * (2 ^ n * q) + (2 ^ n * q) ^ 2 = (1 : ℤ) := by exact_mod_cast h2
  obtain ⟨t, ht⟩ : (2 : ℤ) ∣ 2 ^ n := dvd_pow_self 2 hn.ne'
  have h4 : (4 : ℤ) ∣ 1 := by
    rw [← h3, ht]
    exact ⟨t ^ 2 * (p ^ 2 - p * q + q ^ 2), by ring⟩
  omega

end EvenHermitian

/-! ### The quaternion algebra `(2, 3)` over `ℚ` is a division algebra

`x² − 2y² − 3z² + 6w²` is the reduced norm of `x + yi + zj + wij` in the quaternion algebra over `ℚ` with `i² = 2`,
`j² = 3` and `ij = −ji` (textbook). In integers it vanishes only at zero (`quat_two_three_anisotropic`); clearing
denominators gives the same over `ℚ` (not formalised), so that algebra is a division algebra. The proof is a descent
by `3`: modulo `3` the form is `x² + y²`, which vanishes only when `3` divides `x` and `y`; then `3` divides `z` and
`w`, and the zero divides by `3`. -/

section QuatTwoThree

/-- The descent behind `quat_two_three_anisotropic`, by strong induction on `|x| + |y| + |z| + |w|`. -/
private theorem quat23_descent : ∀ s : ℕ, ∀ x y z w : ℤ, x.natAbs + y.natAbs + z.natAbs + w.natAbs = s →
    x ^ 2 - 2 * y ^ 2 - 3 * z ^ 2 + 6 * w ^ 2 = 0 → x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have key1 : ∀ a b c d : ZMod 3, a ^ 2 - 2 * b ^ 2 - 3 * c ^ 2 + 6 * d ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  have key2 : ∀ a b c d : ZMod 3, 3 * a ^ 2 - 6 * b ^ 2 - c ^ 2 + 2 * d ^ 2 = 0 → c = 0 ∧ d = 0 := by decide
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro x y z w hs h
    have e1 : (x : ZMod 3) ^ 2 - 2 * (y : ZMod 3) ^ 2 - 3 * (z : ZMod 3) ^ 2 + 6 * (w : ZMod 3) ^ 2 = 0 := by
      exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) h
    obtain ⟨hx, hy⟩ := key1 _ _ _ _ e1
    obtain ⟨x1, rfl⟩ : (3 : ℤ) ∣ x := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).1 hx
    obtain ⟨y1, rfl⟩ : (3 : ℤ) ∣ y := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd y 3).1 hy
    have h' : 3 * x1 ^ 2 - 6 * y1 ^ 2 - z ^ 2 + 2 * w ^ 2 = 0 :=
      mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num) (by linear_combination h)
    have e2 : 3 * (x1 : ZMod 3) ^ 2 - 6 * (y1 : ZMod 3) ^ 2 - (z : ZMod 3) ^ 2 + 2 * (w : ZMod 3) ^ 2 = 0 := by
      exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) h'
    obtain ⟨hz, hw⟩ := key2 _ _ _ _ e2
    obtain ⟨z1, rfl⟩ : (3 : ℤ) ∣ z := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).1 hz
    obtain ⟨w1, rfl⟩ : (3 : ℤ) ∣ w := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd w 3).1 hw
    have h'' : x1 ^ 2 - 2 * y1 ^ 2 - 3 * z1 ^ 2 + 6 * w1 ^ 2 = 0 :=
      mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num) (by linear_combination h')
    have h3 : (3 : ℤ).natAbs = 3 := rfl
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, h3] at hs
    have hsmall : x1 = 0 ∧ y1 = 0 ∧ z1 = 0 ∧ w1 = 0 := by
      rcases Nat.eq_zero_or_pos (x1.natAbs + y1.natAbs + z1.natAbs + w1.natAbs) with h0 | hpos
      · exact ⟨Int.natAbs_eq_zero.mp (by omega), Int.natAbs_eq_zero.mp (by omega),
          Int.natAbs_eq_zero.mp (by omega), Int.natAbs_eq_zero.mp (by omega)⟩
      · exact ih _ (by omega) x1 y1 z1 w1 rfl h''
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hsmall
    simp

/-- **`x² − 2y² − 3z² + 6w²` vanishes in integers only at zero.** Modulo `3` the equation reads `x² + y² = 0`, so `3`
divides `x` and `y`; dividing by `3` leaves `3x₁² − 6y₁² − z² + 2w² = 0`, which modulo `3` makes `3` divide `z` and
`w`; dividing by `3` again gives a zero of the same form with entries a third of the size. So the quaternion algebra
`(2, 3)` over `ℚ` is a division algebra; its Hilbert symbol at `3` is the Legendre symbol `(2/3) = −1` (textbook).
Read through the textbook rule for rescaling a quadratic form (not formalised), this means that for a nondegenerate
Hermitian form `h` of odd dimension over the lock's field the rational quadratic forms `h(x, x)` and
`Tr h(x, x) = 2h(x, x)` have different Hasse invariants at `2` and `3`: a condition on the Clifford algebra of "the"
rational form of `h` depends on which of the two is meant. -/
theorem quat_two_three_anisotropic (x y z w : ℤ) (h : x ^ 2 - 2 * y ^ 2 - 3 * z ^ 2 + 6 * w ^ 2 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 :=
  quat23_descent _ x y z w rfl h

end QuatTwoThree

/-! ### The gauge anomalies force complete families

Let `n_Q, n_u, n_d, n_L, n_e` be the net numbers of the left-handed fields `Q, u^c, d^c, L, e^c` of one family (copies
minus mirror copies). The four gauge anomalies are linear in these numbers, with the coefficients of
`hypercharge_unique` at the Standard Model's hypercharges, and they vanish exactly when the five numbers are equal
(`sm_complete_families`). The matter is then `N` complete families for one integer `N`; the gravitational anomaly and
Witten's anomaly then vanish too, whatever `N` is. -/

section CompleteFamilies

/-- **The gauge anomalies force complete families, and only that.** For net numbers `n_Q, n_u, n_d, n_L, n_e` of the
left-handed fields `Q, u^c, d^c, L, e^c` (copies minus mirror copies), the anomalies `SU(3)³`, `SU(3)²U(1)`,
`SU(2)²U(1)` and `U(1)³` vanish exactly when the five numbers are equal. Then the gravitational anomaly vanishes and the
number of weak doublets `3n_Q + n_L` is even (no Witten anomaly), for every common value `N`. So the anomalies make the
family a unit but do not count families; for identical families see `anomaly_families`. -/
theorem sm_complete_families (nQ nu nd nL ne : ℤ) :
    (((2 * nQ - nu - nd : ℚ) = 0 ∧ (nQ * 2 * (1 / 6) + nu * (-2 / 3) + nd * (1 / 3) : ℚ) = 0 ∧
        (nQ * 3 * (1 / 6) + nL * (-1 / 2) : ℚ) = 0 ∧
        (nQ * 6 * (1 / 6) ^ 3 + nu * 3 * (-2 / 3) ^ 3 + nd * 3 * (1 / 3) ^ 3 + nL * 2 * (-1 / 2) ^ 3 + ne * 1 ^ 3 : ℚ) =
          0) ↔
      nu = nQ ∧ nd = nQ ∧ nL = nQ ∧ ne = nQ) ∧
    (nu = nQ ∧ nd = nQ ∧ nL = nQ ∧ ne = nQ →
      (nQ * 6 * (1 / 6) + nu * 3 * (-2 / 3) + nd * 3 * (1 / 3) + nL * 2 * (-1 / 2) + ne * 1 : ℚ) = 0 ∧
        Even (3 * nQ + nL)) := by
  constructor
  · constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have hu : (nu : ℚ) = nQ := by linear_combination (-1 / 3 : ℚ) * h1 - h2
      have hd : (nd : ℚ) = nQ := by linear_combination (-2 / 3 : ℚ) * h1 + h2
      have hL : (nL : ℚ) = nQ := by linear_combination (-2 : ℚ) * h3
      have he : (ne : ℚ) = nQ := by
        linear_combination h4 + (8 / 9 : ℚ) * hu - (1 / 9 : ℚ) * hd + (1 / 4 : ℚ) * hL
      exact ⟨by exact_mod_cast hu, by exact_mod_cast hd, by exact_mod_cast hL, by exact_mod_cast he⟩
    · rintro ⟨hu, hd, hL, he⟩
      rw [hu, hd, hL, he]
      exact ⟨by ring, by ring, by ring, by ring⟩
  · rintro ⟨hu, hd, hL, he⟩
    rw [hu, hd, hL, he]
    exact ⟨by ring, 2 * nQ, by ring⟩

end CompleteFamilies

/-! ### Thirty short charges of `SU(5)`, and their two balanced halves

A charge of the diagonal matrices of `SU(5)` is a vector `x = (x₁, …, x₅)` of whole numbers, read modulo
`(1, 1, 1, 1, 1)` because the determinant is one. In the trace form the squared length of its class is
`∑ xᵢ² − (∑ xᵢ)²/5`, a fifth of the sum of the ten squares `(xᵢ − xⱼ)²`, and a root `eᵢ − eⱼ`, the charge of a force
carrier, has squared length `2` (textbook). The class of `x` is shorter than a root exactly when the entries of `x` take
at most two neighbouring values (`short_charges`): the zero charge and thirty others, the five `eᵢ`, the ten `eᵢ + eⱼ`
and their negatives, in fifteen opposite pairs. They are the weights of `ℂ⁵`, of `Λ²ℂ⁵` and of their duals (textbook).

Give each pair a net number, the copies of the charge minus the copies of its opposite among left-handed fields: `mᵢ`
for `eᵢ` and `nᵢⱼ` for `eᵢ + eⱼ`. A traceless diagonal direction `y` with whole-number entries gives the charge `yᵢ` to
`eᵢ` and `yᵢ + yⱼ` to `eᵢ + eⱼ`, and the cubic anomaly along `y` is `∑ mᵢ yᵢ³ + ∑ nᵢⱼ (yᵢ + yⱼ)³` (textbook, not
formalised). It vanishes along every `y` exactly when `mᵢ = −N` and `nᵢⱼ = N` for one whole number `N`
(`short_charges_balanced`): `N` copies of the ten `eᵢ + eⱼ` with the five `−eᵢ`, the family of `wedge_content`. Taking
one charge from each pair, in one of `2¹⁵` ways, the anomaly vanishes for exactly two, the family and its mirror image
(`short_charges_two_halves`). With three variables, or with four, only zero balances (`balanced_three`,
`balanced_four`). -/

section ShortCharges

/-- Twice the sum of the ten squared differences of five whole numbers is at least five times any one of them. -/
private theorem five_sq_le (a b c d e : ℤ) :
    5 * (a - b) ^ 2 ≤ 2 * ((a - b) ^ 2 + (a - c) ^ 2 + (a - d) ^ 2 + (a - e) ^ 2 + (b - c) ^ 2 + (b - d) ^ 2 +
      (b - e) ^ 2 + (c - d) ^ 2 + (c - e) ^ 2 + (d - e) ^ 2) := by
  linarith [sq_nonneg (a + b - 2 * c), sq_nonneg (a + b - 2 * d), sq_nonneg (a + b - 2 * e), sq_nonneg (c - d),
    sq_nonneg (c - e), sq_nonneg (d - e)]

/-- A whole number whose square is less than `4` lies between `−1` and `1`. -/
private theorem sq_lt_four {t : ℤ} (h : t ^ 2 < 4) : -1 ≤ t ∧ t ≤ 1 := by
  constructor
  · by_contra hlt
    have h2 : t ≤ -2 := by omega
    linarith [sq_nonneg (t + 2)]
  · by_contra hgt
    have h2 : 2 ≤ t := by omega
    linarith [sq_nonneg (t - 2)]

/-- If the ten squared differences of five whole numbers add up to less than `10`, any two of the numbers differ by
at most one. -/
private theorem diff_le_one {a b c d e : ℤ}
    (h : (a - b) ^ 2 + (a - c) ^ 2 + (a - d) ^ 2 + (a - e) ^ 2 + (b - c) ^ 2 + (b - d) ^ 2 + (b - e) ^ 2 +
      (c - d) ^ 2 + (c - e) ^ 2 + (d - e) ^ 2 < 10) : -1 ≤ a - b ∧ a - b ≤ 1 :=
  sq_lt_four (by linarith [five_sq_le a b c d e])

/-- Five numbers that are each `0` or `1`: their ten squared differences add up to less than `10`. -/
private theorem short_table : ∀ d₁ ∈ Finset.Icc (0 : ℤ) 1, ∀ d₂ ∈ Finset.Icc (0 : ℤ) 1,
    ∀ d₃ ∈ Finset.Icc (0 : ℤ) 1, ∀ d₄ ∈ Finset.Icc (0 : ℤ) 1, ∀ d₅ ∈ Finset.Icc (0 : ℤ) 1,
    (d₁ - d₂) * (d₁ - d₂) + (d₁ - d₃) * (d₁ - d₃) + (d₁ - d₄) * (d₁ - d₄) + (d₁ - d₅) * (d₁ - d₅) +
      (d₂ - d₃) * (d₂ - d₃) + (d₂ - d₄) * (d₂ - d₄) + (d₂ - d₅) * (d₂ - d₅) + (d₃ - d₄) * (d₃ - d₄) +
      (d₃ - d₅) * (d₃ - d₅) + (d₄ - d₅) * (d₄ - d₅) < 10 := by
  decide +kernel

/-- A number that is `c` or `c + 1` exceeds `c` by `0` or `1`. -/
private theorem mem_zero_one {x c : ℤ} (h : x = c ∨ x = c + 1) : x - c ∈ Finset.Icc (0 : ℤ) 1 :=
  Finset.mem_Icc.2 ⟨by omega, by omega⟩

/-- **The charges of `SU(5)` shorter than a root.** For whole numbers `x₁, …, x₅` the sum of the ten squares
`(xᵢ − xⱼ)²` is `5 ∑ xᵢ² − (∑ xᵢ)²`, five times the squared length of the class of `x` modulo `(1, 1, 1, 1, 1)` in the
trace form; for a root `eᵢ − eⱼ` it is `10`. It is less than `10` exactly when every entry is `c` or `c + 1` for one
whole number `c`. With `c` the least entry, subtracting it leaves entries `0` and `1`, not all `1`: the zero charge,
the five `eᵢ`, the ten `eᵢ + eⱼ`, and the sums of three and of four of the `eᵢ`, which are the negatives `−(eᵢ + eⱼ)`
and `−eᵢ` modulo `(1, 1, 1, 1, 1)`. So thirty non-zero charges are shorter than a root, in fifteen opposite pairs. -/
theorem short_charges (x₁ x₂ x₃ x₄ x₅ : ℤ) :
    (x₁ - x₂) ^ 2 + (x₁ - x₃) ^ 2 + (x₁ - x₄) ^ 2 + (x₁ - x₅) ^ 2 + (x₂ - x₃) ^ 2 + (x₂ - x₄) ^ 2 + (x₂ - x₅) ^ 2 +
        (x₃ - x₄) ^ 2 + (x₃ - x₅) ^ 2 + (x₄ - x₅) ^ 2 =
      5 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 + x₅ ^ 2) - (x₁ + x₂ + x₃ + x₄ + x₅) ^ 2 ∧
    ((x₁ - x₂) ^ 2 + (x₁ - x₃) ^ 2 + (x₁ - x₄) ^ 2 + (x₁ - x₅) ^ 2 + (x₂ - x₃) ^ 2 + (x₂ - x₄) ^ 2 + (x₂ - x₅) ^ 2 +
        (x₃ - x₄) ^ 2 + (x₃ - x₅) ^ 2 + (x₄ - x₅) ^ 2 < 10 ↔
      ∃ c : ℤ, (x₁ = c ∨ x₁ = c + 1) ∧ (x₂ = c ∨ x₂ = c + 1) ∧ (x₃ = c ∨ x₃ = c + 1) ∧ (x₄ = c ∨ x₄ = c + 1) ∧
        (x₅ = c ∨ x₅ = c + 1)) := by
  refine ⟨by ring, fun h => ?_, ?_⟩
  · have h12 := diff_le_one (a := x₁) (b := x₂) (c := x₃) (d := x₄) (e := x₅) (by linarith)
    have h13 := diff_le_one (a := x₁) (b := x₃) (c := x₂) (d := x₄) (e := x₅) (by linarith)
    have h14 := diff_le_one (a := x₁) (b := x₄) (c := x₂) (d := x₃) (e := x₅) (by linarith)
    have h15 := diff_le_one (a := x₁) (b := x₅) (c := x₂) (d := x₃) (e := x₄) (by linarith)
    have h23 := diff_le_one (a := x₂) (b := x₃) (c := x₁) (d := x₄) (e := x₅) (by linarith)
    have h24 := diff_le_one (a := x₂) (b := x₄) (c := x₁) (d := x₃) (e := x₅) (by linarith)
    have h25 := diff_le_one (a := x₂) (b := x₅) (c := x₁) (d := x₃) (e := x₄) (by linarith)
    have h34 := diff_le_one (a := x₃) (b := x₄) (c := x₁) (d := x₂) (e := x₅) (by linarith)
    have h35 := diff_le_one (a := x₃) (b := x₅) (c := x₁) (d := x₂) (e := x₄) (by linarith)
    have h45 := diff_le_one (a := x₄) (b := x₅) (c := x₁) (d := x₂) (e := x₃) (by linarith)
    rcases (by omega : (x₂ < x₁ ∨ x₃ < x₁ ∨ x₄ < x₁ ∨ x₅ < x₁) ∨ (x₁ ≤ x₂ ∧ x₁ ≤ x₃ ∧ x₁ ≤ x₄ ∧ x₁ ≤ x₅)) with
      hlt | hge
    · exact ⟨x₁ - 1, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨x₁, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨c, h1, h2, h3, h4, h5⟩
    have e := short_table _ (mem_zero_one h1) _ (mem_zero_one h2) _ (mem_zero_one h3) _ (mem_zero_one h4) _
      (mem_zero_one h5)
    linarith

/-- Three whole numbers `c₁, c₂, c₃` with `c₁ u³ + c₂ v³ + c₃ w³ = 0` whenever `u + v + w = 0` are all zero. -/
private theorem cubes_three {c₁ c₂ c₃ : ℤ}
    (h : ∀ u v : ℤ, c₁ * u ^ 3 + c₂ * v ^ 3 + c₃ * (-u - v) ^ 3 = 0) : c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have k : 6 * c₃ = 0 := by linear_combination h 1 0 + h 0 1 - h 1 1
  have h3 : c₃ = 0 := by omega
  exact ⟨by linear_combination h 1 0 + h3, by linear_combination h 0 1 + h3, h3⟩

/-- **With three variables nothing balances.** For net numbers `m₁, m₂, m₃` of the three charges `eᵢ` of the diagonal
matrices of `SU(3)`, the weights of `ℂ³`, the sum `∑ mᵢ yᵢ³` of the cubes of the charges along `y` vanishes for every
whole-number `y` with `y₁ + y₂ + y₃ = 0` only when all three numbers are zero. -/
theorem balanced_three (m₁ m₂ m₃ : ℤ) :
    (∀ y₁ y₂ y₃ : ℤ, y₁ + y₂ + y₃ = 0 → m₁ * y₁ ^ 3 + m₂ * y₂ ^ 3 + m₃ * y₃ ^ 3 = 0) ↔
      m₁ = 0 ∧ m₂ = 0 ∧ m₃ = 0 := by
  constructor
  · intro hb
    exact cubes_three (c₁ := m₁) (c₂ := m₂) (c₃ := m₃) fun u v => hb u v (-u - v) (by ring)
  · rintro ⟨rfl, rfl, rfl⟩ y₁ y₂ y₃ -
    ring

/-- **With four variables nothing balances.** For the diagonal matrices of `SU(4)` take net numbers `mᵢ` of the four
charges `eᵢ` and `n₁₂, n₁₃, n₁₄` of `e₁ + e₂`, `e₁ + e₃` and `e₁ + e₄`; the other three sums `eᵢ + eⱼ` are the negatives
of these modulo `(1, 1, 1, 1)`. The sum of the cubes of the charges along `y` vanishes for every whole-number `y` with
`y₁ + y₂ + y₃ + y₄ = 0` only when all seven numbers are zero. -/
theorem balanced_four (m₁ m₂ m₃ m₄ n₁₂ n₁₃ n₁₄ : ℤ) :
    (∀ y₁ y₂ y₃ y₄ : ℤ, y₁ + y₂ + y₃ + y₄ = 0 →
        m₁ * y₁ ^ 3 + m₂ * y₂ ^ 3 + m₃ * y₃ ^ 3 + m₄ * y₄ ^ 3 + n₁₂ * (y₁ + y₂) ^ 3 + n₁₃ * (y₁ + y₃) ^ 3 +
          n₁₄ * (y₁ + y₄) ^ 3 = 0) ↔
      m₁ = 0 ∧ m₂ = 0 ∧ m₃ = 0 ∧ m₄ = 0 ∧ n₁₂ = 0 ∧ n₁₃ = 0 ∧ n₁₄ = 0 := by
  constructor
  · intro hb
    have t123 := cubes_three (c₁ := m₁ + n₁₄) (c₂ := m₂ - n₁₃) (c₃ := m₃ - n₁₂) fun u v => by
      have e := hb u v (-u - v) 0 (by ring)
      linear_combination e
    have t124 := cubes_three (c₁ := m₁ + n₁₃) (c₂ := m₂ - n₁₄) (c₃ := m₄ - n₁₂) fun u v => by
      have e := hb u v 0 (-u - v) (by ring)
      linear_combination e
    have t134 := cubes_three (c₁ := m₁ + n₁₂) (c₂ := m₃ - n₁₄) (c₃ := m₄ - n₁₃) fun u v => by
      have e := hb u 0 v (-u - v) (by ring)
      linear_combination e
    have t234 := cubes_three (c₁ := m₂ + n₁₂) (c₂ := m₃ + n₁₃) (c₃ := m₄ + n₁₄) fun u v => by
      have e := hb 0 u v (-u - v) (by ring)
      linear_combination e
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ y₁ y₂ y₃ y₄ -
    ring

/-- **The cubic anomaly of the short charges vanishes only for whole families.** Let `mᵢ` and `nᵢⱼ` be the net numbers
(copies minus mirror copies, among left-handed fields) of the charges `eᵢ` and `eᵢ + eⱼ` of `short_charges`. The sum
`∑ mᵢ yᵢ³ + ∑ nᵢⱼ (yᵢ + yⱼ)³` of the cubes of the charges along `y` vanishes for every whole-number `y` with
`y₁ + … + y₅ = 0` exactly when `mᵢ = −N` and `nᵢⱼ = N` for one whole number `N`: `N` copies of the ten `eᵢ + eⱼ` with
the five `−eᵢ`, each copy one Standard Model family by `wedge_content`, or mirror families when `N < 0`. No symmetry
between the fifteen numbers is assumed: the anomaly along the diagonal directions makes each of the two multiplets
whole and ties their numbers together. The sum of the charges along `y`, the anomaly with gravity, then vanishes too.
The proof restricts `y` to three coordinates, where the sum is `c₁ u³ + c₂ v³ + c₃ w³` with `u + v + w = 0`, and such a
form vanishes only for `c₁ = c₂ = c₃ = 0`; the ten triples of coordinates give thirty linear equations. That `10 + 5̄`
is anomaly-free is textbook. The statement was found after the answer was known, and it leaves `N` free. -/
theorem short_charges_balanced (m₁ m₂ m₃ m₄ m₅ n₁₂ n₁₃ n₁₄ n₁₅ n₂₃ n₂₄ n₂₅ n₃₄ n₃₅ n₄₅ : ℤ) :
    ((∀ y₁ y₂ y₃ y₄ y₅ : ℤ, y₁ + y₂ + y₃ + y₄ + y₅ = 0 →
          m₁ * y₁ ^ 3 + m₂ * y₂ ^ 3 + m₃ * y₃ ^ 3 + m₄ * y₄ ^ 3 + m₅ * y₅ ^ 3 + n₁₂ * (y₁ + y₂) ^ 3 +
            n₁₃ * (y₁ + y₃) ^ 3 + n₁₄ * (y₁ + y₄) ^ 3 + n₁₅ * (y₁ + y₅) ^ 3 + n₂₃ * (y₂ + y₃) ^ 3 +
            n₂₄ * (y₂ + y₄) ^ 3 + n₂₅ * (y₂ + y₅) ^ 3 + n₃₄ * (y₃ + y₄) ^ 3 + n₃₅ * (y₃ + y₅) ^ 3 +
            n₄₅ * (y₄ + y₅) ^ 3 = 0) ↔
        ∃ N : ℤ, m₁ = -N ∧ m₂ = -N ∧ m₃ = -N ∧ m₄ = -N ∧ m₅ = -N ∧ n₁₂ = N ∧ n₁₃ = N ∧ n₁₄ = N ∧ n₁₅ = N ∧
          n₂₃ = N ∧ n₂₄ = N ∧ n₂₅ = N ∧ n₃₄ = N ∧ n₃₅ = N ∧ n₄₅ = N) ∧
      ∀ N y₁ y₂ y₃ y₄ y₅ : ℤ, y₁ + y₂ + y₃ + y₄ + y₅ = 0 →
        -N * y₁ + -N * y₂ + -N * y₃ + -N * y₄ + -N * y₅ + N * (y₁ + y₂) + N * (y₁ + y₃) + N * (y₁ + y₄) +
          N * (y₁ + y₅) + N * (y₂ + y₃) + N * (y₂ + y₄) + N * (y₂ + y₅) + N * (y₃ + y₄) + N * (y₃ + y₅) +
          N * (y₄ + y₅) = 0 := by
  refine ⟨⟨fun hb => ?_, ?_⟩, ?_⟩
  · have t123 := cubes_three (c₁ := m₁ + n₁₄ + n₁₅ - n₂₃) (c₂ := m₂ + n₂₄ + n₂₅ - n₁₃)
      (c₃ := m₃ + n₃₄ + n₃₅ - n₁₂) fun u v => by
      have e := hb u v (-u - v) 0 0 (by ring)
      linear_combination e
    have t124 := cubes_three (c₁ := m₁ + n₁₃ + n₁₅ - n₂₄) (c₂ := m₂ + n₂₃ + n₂₅ - n₁₄)
      (c₃ := m₄ + n₃₄ + n₄₅ - n₁₂) fun u v => by
      have e := hb u v 0 (-u - v) 0 (by ring)
      linear_combination e
    have t125 := cubes_three (c₁ := m₁ + n₁₃ + n₁₄ - n₂₅) (c₂ := m₂ + n₂₃ + n₂₄ - n₁₅)
      (c₃ := m₅ + n₃₅ + n₄₅ - n₁₂) fun u v => by
      have e := hb u v 0 0 (-u - v) (by ring)
      linear_combination e
    have t134 := cubes_three (c₁ := m₁ + n₁₂ + n₁₅ - n₃₄) (c₂ := m₃ + n₂₃ + n₃₅ - n₁₄)
      (c₃ := m₄ + n₂₄ + n₄₅ - n₁₃) fun u v => by
      have e := hb u 0 v (-u - v) 0 (by ring)
      linear_combination e
    have t135 := cubes_three (c₁ := m₁ + n₁₂ + n₁₄ - n₃₅) (c₂ := m₃ + n₂₃ + n₃₄ - n₁₅)
      (c₃ := m₅ + n₂₅ + n₄₅ - n₁₃) fun u v => by
      have e := hb u 0 v 0 (-u - v) (by ring)
      linear_combination e
    have t145 := cubes_three (c₁ := m₁ + n₁₂ + n₁₃ - n₄₅) (c₂ := m₄ + n₂₄ + n₃₄ - n₁₅)
      (c₃ := m₅ + n₂₅ + n₃₅ - n₁₄) fun u v => by
      have e := hb u 0 0 v (-u - v) (by ring)
      linear_combination e
    have t234 := cubes_three (c₁ := m₂ + n₁₂ + n₂₅ - n₃₄) (c₂ := m₃ + n₁₃ + n₃₅ - n₂₄)
      (c₃ := m₄ + n₁₄ + n₄₅ - n₂₃) fun u v => by
      have e := hb 0 u v (-u - v) 0 (by ring)
      linear_combination e
    have t235 := cubes_three (c₁ := m₂ + n₁₂ + n₂₄ - n₃₅) (c₂ := m₃ + n₁₃ + n₃₄ - n₂₅)
      (c₃ := m₅ + n₁₅ + n₄₅ - n₂₃) fun u v => by
      have e := hb 0 u v 0 (-u - v) (by ring)
      linear_combination e
    have t245 := cubes_three (c₁ := m₂ + n₁₂ + n₂₃ - n₄₅) (c₂ := m₄ + n₁₄ + n₃₄ - n₂₅)
      (c₃ := m₅ + n₁₅ + n₃₅ - n₂₄) fun u v => by
      have e := hb 0 u 0 v (-u - v) (by ring)
      linear_combination e
    have t345 := cubes_three (c₁ := m₃ + n₁₃ + n₂₃ - n₄₅) (c₂ := m₄ + n₁₄ + n₂₄ - n₃₅)
      (c₃ := m₅ + n₁₅ + n₂₅ - n₃₄) fun u v => by
      have e := hb 0 0 u v (-u - v) (by ring)
      linear_combination e
    refine ⟨n₁₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨N, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ y₁ y₂ y₃ y₄ y₅ hy
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
    linear_combination 3 * N * (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2 + y₅ ^ 2) * hy
  · intro N y₁ y₂ y₃ y₄ y₅ hy
    linear_combination 3 * N * hy

/-- **Two balanced halves.** Take one charge from each of the fifteen opposite pairs of `short_charges`: `sᵢ = 1` for
`eᵢ` and `sᵢ = −1` for `−eᵢ`, and `tᵢⱼ = 1` for `eᵢ + eⱼ` and `tᵢⱼ = −1` for `−(eᵢ + eⱼ)`. Of the `2¹⁵` choices, the sum
of the cubes of the charges vanishes along every traceless whole-number `y` for exactly two: the five `−eᵢ` with the
ten `eᵢ + eⱼ`, one Standard Model family by `wedge_content`, and the opposite choice, its mirror image. -/
theorem short_charges_two_halves (s₁ s₂ s₃ s₄ s₅ t₁₂ t₁₃ t₁₄ t₁₅ t₂₃ t₂₄ t₂₅ t₃₄ t₃₅ t₄₅ : ℤ) :
    (((s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧ (s₃ = 1 ∨ s₃ = -1) ∧ (s₄ = 1 ∨ s₄ = -1) ∧ (s₅ = 1 ∨ s₅ = -1) ∧
          (t₁₂ = 1 ∨ t₁₂ = -1) ∧ (t₁₃ = 1 ∨ t₁₃ = -1) ∧ (t₁₄ = 1 ∨ t₁₄ = -1) ∧ (t₁₅ = 1 ∨ t₁₅ = -1) ∧
          (t₂₃ = 1 ∨ t₂₃ = -1) ∧ (t₂₄ = 1 ∨ t₂₄ = -1) ∧ (t₂₅ = 1 ∨ t₂₅ = -1) ∧ (t₃₄ = 1 ∨ t₃₄ = -1) ∧
          (t₃₅ = 1 ∨ t₃₅ = -1) ∧ (t₄₅ = 1 ∨ t₄₅ = -1)) ∧
        ∀ y₁ y₂ y₃ y₄ y₅ : ℤ, y₁ + y₂ + y₃ + y₄ + y₅ = 0 →
          s₁ * y₁ ^ 3 + s₂ * y₂ ^ 3 + s₃ * y₃ ^ 3 + s₄ * y₄ ^ 3 + s₅ * y₅ ^ 3 + t₁₂ * (y₁ + y₂) ^ 3 +
            t₁₃ * (y₁ + y₃) ^ 3 + t₁₄ * (y₁ + y₄) ^ 3 + t₁₅ * (y₁ + y₅) ^ 3 + t₂₃ * (y₂ + y₃) ^ 3 +
            t₂₄ * (y₂ + y₄) ^ 3 + t₂₅ * (y₂ + y₅) ^ 3 + t₃₄ * (y₃ + y₄) ^ 3 + t₃₅ * (y₃ + y₅) ^ 3 +
            t₄₅ * (y₄ + y₅) ^ 3 = 0) ↔
      (s₁ = -1 ∧ s₂ = -1 ∧ s₃ = -1 ∧ s₄ = -1 ∧ s₅ = -1 ∧ t₁₂ = 1 ∧ t₁₃ = 1 ∧ t₁₄ = 1 ∧ t₁₅ = 1 ∧ t₂₃ = 1 ∧
          t₂₄ = 1 ∧ t₂₅ = 1 ∧ t₃₄ = 1 ∧ t₃₅ = 1 ∧ t₄₅ = 1) ∨
        (s₁ = 1 ∧ s₂ = 1 ∧ s₃ = 1 ∧ s₄ = 1 ∧ s₅ = 1 ∧ t₁₂ = -1 ∧ t₁₃ = -1 ∧ t₁₄ = -1 ∧ t₁₅ = -1 ∧ t₂₃ = -1 ∧
          t₂₄ = -1 ∧ t₂₅ = -1 ∧ t₃₄ = -1 ∧ t₃₅ = -1 ∧ t₄₅ = -1) := by
  have hbal := (short_charges_balanced s₁ s₂ s₃ s₄ s₅ t₁₂ t₁₃ t₁₄ t₁₅ t₂₃ t₂₄ t₂₅ t₃₄ t₃₅ t₄₅).1
  constructor
  · rintro ⟨⟨-, -, -, -, -, h12, -, -, -, -, -, -, -, -, -⟩, hb⟩
    obtain ⟨N, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := hbal.1 hb
    rcases h12 with h | h
    · have hN : N = 1 := e6.symm.trans h
      subst hN
      exact Or.inl ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩
    · have hN : N = -1 := e6.symm.trans h
      subst hN
      exact Or.inr ⟨e1.trans (neg_neg (1 : ℤ)), e2.trans (neg_neg (1 : ℤ)), e3.trans (neg_neg (1 : ℤ)),
        e4.trans (neg_neg (1 : ℤ)), e5.trans (neg_neg (1 : ℤ)), e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩
  · rintro (⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ |
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩)
    · exact ⟨⟨Or.inr h1, Or.inr h2, Or.inr h3, Or.inr h4, Or.inr h5, Or.inl h6, Or.inl h7, Or.inl h8, Or.inl h9,
        Or.inl h10, Or.inl h11, Or.inl h12, Or.inl h13, Or.inl h14, Or.inl h15⟩,
        hbal.2 ⟨1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩⟩
    · exact ⟨⟨Or.inl h1, Or.inl h2, Or.inl h3, Or.inl h4, Or.inl h5, Or.inr h6, Or.inr h7, Or.inr h8, Or.inr h9,
        Or.inr h10, Or.inr h11, Or.inr h12, Or.inr h13, Or.inr h14, Or.inr h15⟩,
        hbal.2 ⟨-1, h1.trans (neg_neg (1 : ℤ)).symm, h2.trans (neg_neg (1 : ℤ)).symm,
          h3.trans (neg_neg (1 : ℤ)).symm, h4.trans (neg_neg (1 : ℤ)).symm, h5.trans (neg_neg (1 : ℤ)).symm, h6, h7,
          h8, h9, h10, h11, h12, h13, h14, h15⟩⟩

end ShortCharges

/-! ### The cell of the force grid, and the chessboard on its corners

Take `n` places. The charges of the force carriers of `SU(n)` are the vectors `eᵢ − eⱼ`, and their whole-number
combinations, the whole-number vectors with sum zero, form a grid, the *force grid*. Its cell, the set of points with no
grid point nearer than the origin, is the shadow of the unit cube with `n` directions along the cube's long diagonal
(`force_grid_cell`), and its corners are the shadows of the cube's corners (`force_grid_cell_corners`). The farther a
corner lies from the middle, the fewer forces are left there (`forces_left_at_corner`), and the farthest corners are the
points of space farthest from the whole grid (`farthest_from_force_grid`).

Colour the cube's corners like a chessboard, by whether the number of their ones is even or odd. The two colours are
opposite halves, each of them balanced, exactly for an odd number of places from five on (`chessboard_balances_iff`),
and for five places the even half is one Standard Model family with a right-handed neutrino
(`chessboard_corners_one_family`). Each part is known or elementary, and the parts were put together after the answer
was known. One family comes out, not three, and no mass or strength. -/

section ForceGrid

/-- **The shadow of a corner of the cube.** The corner `S` of the unit cube with one direction for each place, seen
along the cube's long diagonal: `1` on the set `S` and `0` off it, minus the mean of these entries. For `n` places and
`S` of size `k` these are the charges of the antisymmetric power `Λᵏ ℂⁿ`. -/
noncomputable def cornerShadow {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (i : ι) : ℝ :=
  (if i ∈ S then 1 else 0) - (S.card : ℝ) / Fintype.card ι

/-- **The cell of the force grid is the shadow of a cube, and the mirror shape of the forces.** The charges of the force
carriers of `SU(n)` are the vectors `eᵢ − eⱼ` of `n` places, and their whole-number combinations are all whole-number
vectors with sum zero: the *force grid*. For a vector `h` with sum zero, three things mean the same. Its product with
every `eᵢ − eⱼ` is at most one: `h` lies in the mirror shape (the polar body) of the shape whose corners are these
charges. It is a point of the unit cube minus its mean: `h` lies in the cube's shadow along the long diagonal. And no
grid point is nearer to it than the origin: `h` lies in the cell of the origin (the Voronoi cell). All three
descriptions are known. -/
theorem force_grid_cell {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {h : ι → ℝ} (h0 : ∑ i, h i = 0) :
    ((∀ i j, h i - h j ≤ 1) ↔
        ∃ c : ι → ℝ, (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ ∀ i, h i = c i - (∑ j, c j) / Fintype.card ι) ∧
      ((∀ i j, h i - h j ≤ 1) ↔ ∀ z : ι → ℤ, ∑ i, z i = 0 → ∑ i, h i ^ 2 ≤ ∑ i, (h i - z i) ^ 2) ∧
      ∀ (j : ι) (z : ι → ℤ), ∑ i, z i = 0 → z = ∑ i, z i • (Pi.single i 1 - Pi.single j 1 : ι → ℤ) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨a, ha⟩ := Finite.exists_min h
  refine ⟨⟨fun hd => ⟨fun i => h i - h a, fun i => ⟨sub_nonneg.2 (ha i), hd i a⟩, fun i => ?_⟩, ?_⟩,
    ⟨fun hd z hz => ?_, fun hz i j => ?_⟩, fun j z hz => ?_⟩
  · rw [Finset.sum_sub_distrib, h0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  · rintro ⟨c, hc, he⟩ i j
    rw [he i, he j]
    linarith [(hc i).2, (hc j).1]
  · have hz' : ∑ i, (z i : ℝ) = 0 := by exact_mod_cast hz
    have key : ∀ i, 0 ≤ (z i : ℝ) ^ 2 + z i - 2 * (h i - h a) * z i := by
      intro i
      have h1 : 0 ≤ h i - h a := sub_nonneg.2 (ha i)
      have h2 := hd i a
      rcases le_or_gt (z i) 0 with hle | hgt
      · have h3 : (z i : ℝ) ≤ 0 := by exact_mod_cast hle
        have h4 : 0 ≤ z i ^ 2 + z i := by nlinarith [Int.le_self_sq (-z i)]
        have h5 : (0 : ℝ) ≤ (z i : ℝ) ^ 2 + z i := by exact_mod_cast h4
        nlinarith
      · have h3 : (1 : ℝ) ≤ z i := by exact_mod_cast hgt
        nlinarith
    have hs := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => key i
    have e : ∑ i, (h i - z i) ^ 2 - ∑ i, h i ^ 2 =
        ∑ i, ((z i : ℝ) ^ 2 + z i - 2 * (h i - h a) * z i) - (1 + 2 * h a) * ∑ i, (z i : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hz', mul_zero, sub_zero] at e
    linarith
  · by_cases hij : i = j
    · subst hij
      simp
    · have hs := hz (Pi.single i 1 - Pi.single j 1) (by simp)
      have e : ∑ k, (h k - ((Pi.single i 1 - Pi.single j 1 : ι → ℤ) k : ℝ)) ^ 2 =
          ∑ k, h k ^ 2 - (2 * h i - 1) + (2 * h j + 1) := by
        have e1 : ∀ k, (h k - ((Pi.single i 1 - Pi.single j 1 : ι → ℤ) k : ℝ)) ^ 2 =
            h k ^ 2 - (if k = i then 2 * h i - 1 else 0) + (if k = j then 2 * h j + 1 else 0) := by
          intro k
          by_cases hi : k = i
          · subst hi
            simp [hij]
            ring
          · by_cases hj : k = j
            · subst hj
              simp [hi]
              ring
            · simp [hi, hj]
        rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp
      rw [e] at hs
      linarith
  · funext k
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz,
      zero_mul, sub_zero]
    simp [Pi.single_apply]

/-- The entries of a corner's shadow add up to zero. -/
private theorem cornerShadow_sum {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : Finset ι) :
    ∑ i, cornerShadow S i = 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [cornerShadow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp
  field_simp
  ring

/-- The squared length of a corner's shadow. -/
private theorem cornerShadow_sq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : Finset ι) :
    ∑ i, cornerShadow S i ^ 2 = (S.card : ℝ) * (Fintype.card ι - S.card) / Fintype.card ι := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : ∀ i, cornerShadow S i ^ 2 =
      (if i ∈ S then 1 - 2 * ((S.card : ℝ) / Fintype.card ι) else 0) + ((S.card : ℝ) / Fintype.card ι) ^ 2 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [cornerShadow, hi, ite_true]
      ring
    · simp only [cornerShadow, hi, ite_false]
      ring
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

/-- Two entries of a corner's shadow differ by at most one. -/
private theorem cornerShadow_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (i j : ι) :
    cornerShadow S i - cornerShadow S j ≤ 1 := by
  unfold cornerShadow
  split_ifs <;> linarith

/-- **The corners of the cell are the shadows of the cube's corners.** For `n ≥ 2` places the corners (extreme points)
of the cell of `force_grid_cell` are exactly the vectors `cornerShadow S` for the sets `S` other than the empty and the
full one, and no two of these coincide: there are `2ⁿ − 2` corners. The two corners left out are the ends of the long
diagonal; both fall on the middle of the shadow. -/
theorem force_grid_cell_corners {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    Set.extremePoints ℝ {h : ι → ℝ | ∑ i, h i = 0 ∧ ∀ i j, h i - h j ≤ 1} =
        cornerShadow '' {S : Finset ι | S.Nonempty ∧ S ≠ Finset.univ} ∧
      (cornerShadow '' {S : Finset ι | S.Nonempty ∧ S ≠ Finset.univ}).ncard = 2 ^ Fintype.card ι - 2 ∧
      cornerShadow (∅ : Finset ι) = 0 ∧ cornerShadow (Finset.univ : Finset ι) = 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hpos : (0 : ℝ) < Fintype.card ι := lt_of_le_of_ne (Nat.cast_nonneg _) hn.symm
  refine ⟨?_, ?_, funext fun i => by simp [cornerShadow], funext fun i => by simp [cornerShadow, hn]⟩
  · ext h
    rw [mem_extremePoints_iff_left]
    constructor
    · rintro ⟨⟨h0, hd⟩, hext⟩
      obtain ⟨a, ha⟩ := Finite.exists_min h
      -- every entry is the least one or one more
      have h01 : ∀ i, h i = h a ∨ h i = h a + 1 := by
        intro i
        by_contra hcon
        rw [not_or] at hcon
        have hlo : 0 < h i - h a := sub_pos.2 (lt_of_le_of_ne (ha i) (Ne.symm hcon.1))
        have hhi : h i - h a < 1 := lt_of_le_of_ne (hd i a) fun e => hcon.2 (by linarith)
        obtain ⟨ε, hε, h1, h2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ h i - h a ∧ ε ≤ 1 - (h i - h a) :=
          ⟨min (h i - h a) (1 - (h i - h a)), lt_min hlo (by linarith), min_le_left _ _, min_le_right _ _⟩
        have hmem : ∀ δ : ℝ, |δ| ≤ ε →
            (fun k => h k + δ * ((if k = i then 1 else 0) - 1 / (Fintype.card ι : ℝ))) ∈
              {h : ι → ℝ | ∑ i, h i = 0 ∧ ∀ i j, h i - h j ≤ 1} := by
          intro δ hδ
          have hδ' := abs_le.1 hδ
          refine ⟨?_, fun j k => ?_⟩
          · rw [Finset.sum_add_distrib, h0, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul]
            simp [hn]
          · have hj := ha j
            have hk := ha k
            have hjk := hd j k
            by_cases hji : j = i
            · by_cases hki : k = i
              · simp only [hji, hki]
                linarith
              · simp only [hji, hki, ite_true, ite_false]
                linarith [hδ'.2]
            · by_cases hki : k = i
              · simp only [hji, hki, ite_true, ite_false]
                have hja := hd j a
                linarith [hδ'.1]
              · simp only [hji, hki, ite_false]
                linarith
        have hx := hext _ (hmem ε (by rw [abs_of_pos hε])) _ (hmem (-ε) (by rw [abs_neg, abs_of_pos hε]))
          ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
            funext k
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring⟩
        have hxi := congrFun hx i
        simp only [ite_true] at hxi
        have h3 : (1 : ℝ) - 1 / Fintype.card ι ≠ 0 := by
          have h4 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.one_lt_card
          have h5 : 1 / (Fintype.card ι : ℝ) < 1 := (div_lt_one hpos).2 h4
          linarith
        have h6 : ε * (1 - 1 / (Fintype.card ι : ℝ)) = 0 := by linarith
        rcases mul_eq_zero.1 h6 with h7 | h7
        · exact hε.ne' h7
        · exact h3 h7
      -- the set of the larger entries
      set S : Finset ι := Finset.univ.filter fun i => h i = h a + 1 with hS
      have hval : ∀ i, h i = h a + if i ∈ S then 1 else 0 := by
        intro i
        by_cases hi : h i = h a + 1
        · simp [hS, hi]
        · have := (h01 i).resolve_right hi
          simp [hS, this]
      have hmean : h a = -((S.card : ℝ) / Fintype.card ι) := by
        have e : ∑ i, h i = Fintype.card ι * h a + S.card := by
          rw [Finset.sum_congr rfl fun i _ => hval i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          simp
        rw [h0] at e
        field_simp
        linarith
      have hform : cornerShadow S = h := by
        funext i
        rw [hval i, hmean, cornerShadow]
        ring
      refine ⟨S, ⟨?_, ?_⟩, hform⟩
      · -- not empty: otherwise `h = 0`, the middle of a corner and its opposite
        rw [Finset.nonempty_iff_ne_empty]
        intro hSe
        have hz : ∀ i, h i = 0 := by
          intro i
          rw [hval i, hmean, hSe]
          simp
        have hx := hext (cornerShadow {a}) ⟨cornerShadow_sum _, cornerShadow_mem _⟩
          (fun i => -cornerShadow {a} i)
          ⟨by rw [Finset.sum_neg_distrib, cornerShadow_sum, neg_zero], fun i j => by
            have := cornerShadow_mem {a} j i
            linarith⟩
          ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
            funext k
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz k]
            ring⟩
        have hxa := congrFun hx a
        rw [hz a] at hxa
        have h4 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.one_lt_card
        have h5 : 1 / (Fintype.card ι : ℝ) < 1 := (div_lt_one hpos).2 h4
        simp only [cornerShadow, Finset.mem_singleton, ite_true, Finset.card_singleton, Nat.cast_one] at hxa
        linarith
      · intro hSu
        have : a ∈ S := hSu ▸ Finset.mem_univ a
        rw [hS, Finset.mem_filter] at this
        linarith [this.2]
    · rintro ⟨S, ⟨⟨i₀, hi₀⟩, hSu⟩, rfl⟩
      obtain ⟨j₀, hj₀⟩ : ∃ j, j ∉ S := by
        by_contra hcon
        push Not at hcon
        exact hSu (Finset.eq_univ_iff_forall.2 hcon)
      refine ⟨⟨cornerShadow_sum S, cornerShadow_mem S⟩, ?_⟩
      rintro x ⟨hx0, hxd⟩ y ⟨-, hyd⟩ ⟨s, t, hs, ht, hst, he⟩
      have hstep : ∀ i ∈ S, ∀ j ∉ S, x i = x j + 1 := by
        intro i hi j hj
        have e1 := congrFun he i
        have e2 := congrFun he j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cornerShadow, hi, hj, ite_true, ite_false] at e1 e2
        have h1 := hxd i j
        have h2 := hyd i j
        have e3 : s * (x i - x j) + t * (y i - y j) = 1 := by linarith
        nlinarith
      have hval : ∀ i, x i = x j₀ + if i ∈ S then 1 else 0 := by
        intro i
        by_cases hi : i ∈ S
        · simp only [hi, ite_true]
          exact hstep i hi j₀ hj₀
        · simp only [hi, ite_false]
          have h1 := hstep i₀ hi₀ i hi
          have h2 := hstep i₀ hi₀ j₀ hj₀
          linarith
      have hmean : x j₀ = -((S.card : ℝ) / Fintype.card ι) := by
        have e : ∑ i, x i = Fintype.card ι * x j₀ + S.card := by
          rw [Finset.sum_congr rfl fun i _ => hval i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          simp
        rw [hx0] at e
        field_simp
        linarith
      funext i
      rw [hval i, hmean, cornerShadow]
      ring
  · have hinj : Set.InjOn (cornerShadow (ι := ι)) {S : Finset ι | S.Nonempty ∧ S ≠ Finset.univ} := by
      rintro S ⟨⟨i₀, hi₀⟩, hSu⟩ T ⟨⟨k₀, hk₀⟩, hTu⟩ hST
      obtain ⟨j₀, hj₀⟩ : ∃ j, j ∉ S := by
        by_contra hcon
        push Not at hcon
        exact hSu (Finset.eq_univ_iff_forall.2 hcon)
      have hdiff : ∀ i j, ((if i ∈ S then (1 : ℝ) else 0) - if j ∈ S then 1 else 0) =
          (if i ∈ T then (1 : ℝ) else 0) - if j ∈ T then 1 else 0 := by
        intro i j
        have e1 := congrFun hST i
        have e2 := congrFun hST j
        simp only [cornerShadow] at e1 e2
        linarith
      have hij := hdiff i₀ j₀
      simp only [hi₀, hj₀, ite_true, ite_false] at hij
      have hi₀T : i₀ ∈ T := by
        by_contra hcon
        simp only [hcon, ite_false] at hij
        split_ifs at hij <;> linarith
      ext i
      have hi := hdiff i i₀
      simp only [hi₀, hi₀T, ite_true] at hi
      by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T <;> simp only [h1, h2, ite_true, ite_false] at hi ⊢ <;> linarith
    rw [Set.InjOn.ncard_image hinj]
    have hset : {S : Finset ι | S.Nonempty ∧ S ≠ Finset.univ} =
        ((Finset.univ \ {∅, Finset.univ} : Finset (Finset ι)) : Set (Finset ι)) := by
      ext S
      simp [Finset.nonempty_iff_ne_empty]
    rw [hset, Set.ncard_coe_finset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_finset, Finset.card_pair]
    exact Finset.univ_nonempty.ne_empty.symm

/-- **The farther out a corner, the fewer forces are left there.** Let `S` hold `k` of the `n` places. The corner
`cornerShadow S` lies at squared distance `k (n − k) / n` from the middle. A complex matrix commutes with the diagonal
matrix of its entries exactly when it does not mix the places in `S` with the others, so what leaves the corner alone
within `SU(n)` is `S(U(k) × U(n − k))`. With `d` for the squared distance, such a matrix may join `n² − 2 n d` ordered
pairs of places, a place with itself included; the number of force carriers left is one less. -/
theorem forces_left_at_corner {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : Finset ι) :
    ∑ i, cornerShadow S i ^ 2 = (S.card : ℝ) * (Fintype.card ι - S.card) / Fintype.card ι ∧
      (∀ A : Matrix ι ι ℂ, A * Matrix.diagonal (fun i => (cornerShadow S i : ℂ)) =
          Matrix.diagonal (fun i => (cornerShadow S i : ℂ)) * A ↔ ∀ i j, ¬(i ∈ S ↔ j ∈ S) → A i j = 0) ∧
      ((Finset.univ.filter fun x : ι × ι => (x.1 ∈ S ↔ x.2 ∈ S)).card : ℝ) =
        (Fintype.card ι : ℝ) ^ 2 - 2 * Fintype.card ι * ∑ i, cornerShadow S i ^ 2 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨cornerShadow_sq S, fun A => ?_, ?_⟩
  · rw [← Matrix.ext_iff]
    refine forall₂_congr fun i j => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [cornerShadow, hi, hj, mul_comm]
    · simp only [cornerShadow, hi, hj, ite_true, ite_false, iff_false, not_true_eq_false, not_false_eq_true,
        forall_const]
      constructor
      · intro h
        push_cast at h
        linear_combination -h
      · rintro h
        rw [h]
        ring
    · simp only [cornerShadow, hi, hj, ite_true, ite_false, iff_true, not_false_eq_true, forall_const]
      constructor
      · intro h
        push_cast at h
        linear_combination h
      · rintro h
        rw [h]
        ring
    · simp [cornerShadow, hi, hj, mul_comm]
  · have hset : (Finset.univ.filter fun x : ι × ι => (x.1 ∈ S ↔ x.2 ∈ S)) = (S ×ˢ S) ∪ (Sᶜ ×ˢ Sᶜ) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product,
        Finset.mem_compl]
      tauto
    have hdis : Disjoint (S ×ˢ S) (Sᶜ ×ˢ Sᶜ) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [Finset.mem_product] at hx hx'
      exact Finset.mem_compl.1 hx'.1 hx.1
    rw [hset, Finset.card_union_of_disjoint hdis, Finset.card_product, Finset.card_product, cornerShadow_sq]
    have hc : (Sᶜ.card : ℝ) = Fintype.card ι - S.card := by
      rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ S)]
    push_cast
    rw [hc]
    field_simp
    ring

/-- Every vector has a nearest point among the whole-number vectors with sum zero. -/
private theorem exists_nearest_grid_point {ι : Type*} [Fintype ι] (h : ι → ℝ) :
    ∃ z : ι → ℤ, ∑ i, z i = 0 ∧ ∀ w : ι → ℤ, ∑ i, w i = 0 → ∑ i, (h i - z i) ^ 2 ≤ ∑ i, (h i - w i) ^ 2 := by
  classical
  set R : ℝ := ∑ i, h i ^ 2 with hR
  have hRi : ∀ i, h i ^ 2 ≤ R := fun i => Finset.single_le_sum (fun j _ => sq_nonneg (h j)) (Finset.mem_univ i)
  set B : Set (ι → ℤ) := {z | ∑ i, z i = 0 ∧ ∑ i, (h i - z i) ^ 2 ≤ R} with hB
  have hfin : B.Finite := by
    refine (Set.finite_Icc (fun i => ⌊h i - (R + 1)⌋) fun i => ⌈h i + (R + 1)⌉).subset ?_
    rintro z ⟨-, hz⟩
    have hzi : ∀ i, (h i - z i) ^ 2 ≤ R := fun i =>
      (Finset.single_le_sum (fun j _ => sq_nonneg (h j - z j)) (Finset.mem_univ i)).trans hz
    have hab : ∀ i, |h i - z i| ≤ R + 1 := by
      intro i
      have h1 := hzi i
      have h2 := sq_abs (h i - z i)
      have h3 := abs_nonneg (h i - z i)
      nlinarith [sq_nonneg (|h i - z i| - 1)]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h1 := (abs_le.1 (hab i)).2
      exact Int.floor_le_iff.2 (by linarith)
    · have h1 := (abs_le.1 (hab i)).1
      exact Int.le_ceil_iff.2 (by linarith)
  have hne : B.Nonempty := ⟨0, by simp, by simp [hR]⟩
  obtain ⟨z, hz, hmin⟩ := Set.exists_min_image B (fun z => ∑ i, (h i - z i) ^ 2) hfin hne
  refine ⟨z, hz.1, fun w hw => ?_⟩
  by_cases hwB : ∑ i, (h i - w i) ^ 2 ≤ R
  · exact hmin w ⟨hw, hwB⟩
  · exact hz.2.trans (not_le.1 hwB).le

/-- Numbers `cᵢ` between `0` and `1` with sum `s`: for the whole number `k` with `k ≤ s < k + 1`, the sum of the
`cᵢ (1 − cᵢ)` is at least `(s − k)(k + 1 − s)`. -/
private theorem sum_mul_one_sub_ge {ι : Type*} (T : Finset ι) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) :
    ∃ k : ℤ, (k : ℝ) ≤ ∑ i ∈ T, c i ∧ ∑ i ∈ T, c i < k + 1 ∧
      (∑ i ∈ T, c i - k) * (k + 1 - ∑ i ∈ T, c i) ≤ ∑ i ∈ T, c i * (1 - c i) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | insert a T ha ih =>
    obtain ⟨k, h1, h2, h3⟩ := ih
    obtain ⟨c0, c1⟩ := hc a
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rcases lt_or_ge (c a + ∑ i ∈ T, c i) (k + 1) with hlt | hge
    · exact ⟨k, by linarith, hlt, by nlinarith [mul_nonneg c0 (sub_nonneg.2 h1)]⟩
    · refine ⟨k + 1, by push_cast; linarith, by push_cast; linarith, ?_⟩
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 h2.le)]

/-- For a whole number `k`, the product `k (n − k)` is at most that of the two halves of `n`, rounded down and up, and
equal to it only when `k` is one of them. -/
private theorem mul_sub_le_halves (n : ℕ) (k : ℤ) :
    k * (n - k) ≤ (n / 2 : ℕ) * ((n + 1) / 2 : ℕ) ∧
      (k * (n - k) = (n / 2 : ℕ) * ((n + 1) / 2 : ℕ) ↔ k = (n / 2 : ℕ) ∨ k = ((n + 1) / 2 : ℕ)) := by
  obtain ⟨a, b, ha, hb, hn, hab⟩ : ∃ a b : ℤ, ((n / 2 : ℕ) : ℤ) = a ∧ (((n + 1) / 2 : ℕ) : ℤ) = b ∧ (n : ℤ) = a + b ∧
      (b = a ∨ b = a + 1) := ⟨_, _, rfl, rfl, by omega, by omega⟩
  rw [ha, hb, hn]
  have e : a * b - k * (a + b - k) = (k - a) * (k - b) := by ring
  have h0 : 0 ≤ (k - a) * (k - b) := by
    rcases hab with rfl | rfl
    · exact mul_self_nonneg _
    · rcases le_or_gt k a with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
  refine ⟨by linarith, fun h => ?_, ?_⟩
  · have h1 : (k - a) * (k - b) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rintro (rfl | rfl) <;> ring

/-- The longest vectors of the cell are the corners whose set holds half of the places, rounded down or up. -/
private theorem cell_longest {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {h : ι → ℝ} (h0 : ∑ i, h i = 0)
    (hd : ∀ i j, h i - h j ≤ 1) :
    ∑ i, h i ^ 2 ≤ ((Fintype.card ι / 2 : ℕ) * ((Fintype.card ι + 1) / 2 : ℕ) : ℝ) / Fintype.card ι ∧
      (((Fintype.card ι / 2 : ℕ) * ((Fintype.card ι + 1) / 2 : ℕ) : ℝ) / Fintype.card ι ≤ ∑ i, h i ^ 2 →
        ∃ S : Finset ι, (S.card = Fintype.card ι / 2 ∨ S.card = (Fintype.card ι + 1) / 2) ∧ h = cornerShadow S) := by
  have hn1 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.one_lt_card
  obtain ⟨c, hc, he⟩ := (force_grid_cell h0).1.1 hd
  obtain ⟨k, h1, h2, h3⟩ := sum_mul_one_sub_ge Finset.univ c hc
  generalize hN : Fintype.card ι = n at *
  have hn : (0 : ℝ) < n := by linarith
  set s : ℝ := ∑ i, c i with hs
  set m : ℝ := ((n / 2 : ℕ) * ((n + 1) / 2 : ℕ) : ℝ) with hm
  have esq : n * ∑ i, h i ^ 2 = n * s - n * ∑ i, c i * (1 - c i) - s ^ 2 := by
    have e : ∀ i, h i ^ 2 = c i - c i * (1 - c i) - 2 * (s / n) * c i + (s / n) ^ 2 := by
      intro i
      rw [he i]
      ring
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, hN, nsmul_eq_mul, ← hs]
    field_simp
    ring
  have k1 : (k : ℝ) * (n - k) ≤ m := by
    have h4 := (Int.cast_le (R := ℝ)).2 (mul_sub_le_halves n k).1
    push_cast at h4
    exact h4
  have k2 : ((k : ℝ) + 1) * (n - (k + 1)) ≤ m := by
    have h4 := (Int.cast_le (R := ℝ)).2 (mul_sub_le_halves n (k + 1)).1
    push_cast at h4
    exact h4
  have t0 : 0 ≤ s - k := sub_nonneg.2 h1
  have t1 : 0 < k + 1 - s := by linarith
  -- the bound, with the two terms that vanish only at a corner
  have key : n * ∑ i, h i ^ 2 ≤ m - (n - 1) * ((s - k) * (k + 1 - s)) := by
    rw [esq]
    nlinarith [mul_le_mul_of_nonneg_left k1 t1.le, mul_le_mul_of_nonneg_left k2 t0,
      mul_le_mul_of_nonneg_left h3 hn.le]
  have hq : 0 ≤ (n - 1) * ((s - k) * (k + 1 - s)) := mul_nonneg (by linarith) (mul_nonneg t0 t1.le)
  refine ⟨by rw [le_div_iff₀ hn]; linarith, fun hge => ?_⟩
  rw [div_le_iff₀ hn] at hge
  have hz : (n - 1) * ((s - k) * (k + 1 - s)) = 0 := le_antisymm (by linarith) hq
  have hsk : s = k := by
    rcases mul_eq_zero.1 hz with h4 | h4
    · linarith
    · rcases mul_eq_zero.1 h4 with h5 | h5 <;> linarith
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ c i * (1 - c i) := fun i _ =>
    mul_nonneg (hc i).1 (sub_nonneg.2 (hc i).2)
  have hsum : ∑ i, c i * (1 - c i) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg hnn)
    rw [hsk] at esq
    nlinarith
  have hkm : (k : ℝ) * (n - k) = m := by
    rw [hsk, hsum] at esq
    linarith
  have h01 : ∀ i, c i = 0 ∨ c i = 1 := by
    intro i
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum i (Finset.mem_univ i)
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact Or.inl h5
    · exact Or.inr (by linarith)
  set S : Finset ι := Finset.univ.filter fun i => c i = 1 with hS
  have hcS : ∀ i, c i = if i ∈ S then 1 else 0 := by
    intro i
    by_cases hi : c i = 1
    · simp [hS, hi]
    · simp [hS, (h01 i).resolve_right hi]
  have hcard : (S.card : ℝ) = s := by
    rw [hs, Finset.sum_congr rfl fun i _ => hcS i]
    simp
  have hcard' : (S.card : ℤ) = k := by
    have : (S.card : ℝ) = k := by rw [hcard, hsk]
    exact_mod_cast this
  refine ⟨S, ?_, ?_⟩
  · have h5 := (mul_sub_le_halves n k).2.1 ((Int.cast_inj (α := ℝ)).1 (by
      push_cast
      exact hkm))
    rw [← hcard'] at h5
    exact_mod_cast h5
  · funext i
    rw [he i, hcS i, cornerShadow, hN, hcard]

/-- **The points farthest from the force grid.** For `n ≥ 2` places every vector with sum zero has a grid point within
squared distance `⌊n/2⌋ ⌈n/2⌉ / n`. The vectors that have no grid point nearer than that are exactly the grid points
shifted by a corner `cornerShadow S` whose set `S` holds half of the places, rounded down or up. For five places these
are the corners with two or three ones, twenty in each cell at squared distance `6/5`, and by `forces_left_at_corner`
the forces left there are those of `S(U(2) × U(3))`. -/
theorem farthest_from_force_grid {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {h : ι → ℝ}
    (h0 : ∑ i, h i = 0) :
    (∃ z : ι → ℤ, ∑ i, z i = 0 ∧ ∑ i, (h i - z i) ^ 2 ≤
        ((Fintype.card ι / 2 : ℕ) * ((Fintype.card ι + 1) / 2 : ℕ) : ℝ) / Fintype.card ι) ∧
      ((∀ z : ι → ℤ, ∑ i, z i = 0 →
          ((Fintype.card ι / 2 : ℕ) * ((Fintype.card ι + 1) / 2 : ℕ) : ℝ) / Fintype.card ι ≤ ∑ i, (h i - z i) ^ 2) ↔
        ∃ (S : Finset ι) (z : ι → ℤ), (S.card = Fintype.card ι / 2 ∨ S.card = (Fintype.card ι + 1) / 2) ∧
          ∑ i, z i = 0 ∧ ∀ i, h i = cornerShadow S i + z i) := by
  obtain ⟨z, hz, hmin⟩ := exists_nearest_grid_point h
  have hz' : ∑ i, (z i : ℝ) = 0 := by exact_mod_cast hz
  have g0 : ∑ i, (h i - z i) = 0 := by rw [Finset.sum_sub_distrib, h0, hz', sub_zero]
  have gd : ∀ i j, (h i - z i) - (h j - z j) ≤ 1 := by
    refine (force_grid_cell (h := fun i => h i - z i) g0).2.1.2 fun w hw => ?_
    have h1 := hmin (fun i => z i + w i) (by rw [Finset.sum_add_distrib, hz, hw, add_zero])
    refine h1.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    push_cast
    ring
  have hl := cell_longest (h := fun i => h i - z i) g0 gd
  refine ⟨⟨z, hz, hl.1⟩, fun hfar => ?_, ?_⟩
  · obtain ⟨S, hS, e⟩ := hl.2 (hfar z hz)
    exact ⟨S, z, hS, hz, fun i => by rw [← congrFun e i]; ring⟩
  · rintro ⟨S, w, hS, hw, e⟩ v hv
    have hcell := (force_grid_cell (cornerShadow_sum S)).2.1.1 (cornerShadow_mem S) (fun i => v i - w i)
      (by rw [Finset.sum_sub_distrib, hv, hw, sub_zero])
    have e1 : ∑ i, (h i - v i) ^ 2 = ∑ i, (cornerShadow S i - ((v i - w i : ℤ) : ℝ)) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e i]
      push_cast
      ring
    rw [e1]
    refine le_trans (le_of_eq ?_) hcell
    rw [cornerShadow_sq]
    have hk : (S.card : ℤ) * ((Fintype.card ι : ℤ) - S.card) =
        (Fintype.card ι / 2 : ℕ) * ((Fintype.card ι + 1) / 2 : ℕ) :=
      (mul_sub_le_halves (Fintype.card ι) S.card).2.2 (by exact_mod_cast hS)
    have hk' := congrArg (Int.cast : ℤ → ℝ) hk
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] at hk'
    rw [hk']

/-- **Black minus white is zero for every power below the number of places.** Colour the corners of a cube, the sets `S`
of places, by whether the number of their members is even or odd, and give each set the total `x + ∑_{i ∈ S} yᵢ`. For a
power `d` smaller than the number of places, the sum of the `d`-th powers of these totals over the even sets equals the
sum over the odd ones. This is the textbook fact that `n` differences in a row kill every polynomial of degree below
`n`. -/
theorem chessboard_sums_vanish {ι : Type*} [DecidableEq ι] (y : ι → ℤ) (d : ℕ) :
    ∀ (T : Finset ι), d < T.card → ∀ x : ℤ, ∑ S ∈ T.powerset, (-1) ^ S.card * (x + ∑ i ∈ S, y i) ^ d = 0 := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro T hT x
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hT)
    have hcard := Finset.card_erase_of_mem ha
    have hT0 : d ≤ (T.erase a).card := by omega
    have haT : a ∉ T.erase a := Finset.notMem_erase a T
    rw [← Finset.insert_erase ha, Finset.sum_powerset_insert haT, ← Finset.sum_add_distrib]
    have hterm : ∀ S ∈ (T.erase a).powerset,
        (-1) ^ S.card * (x + ∑ i ∈ S, y i) ^ d + (-1) ^ (insert a S).card * (x + ∑ i ∈ insert a S, y i) ^ d =
          -∑ j ∈ Finset.range d, y a ^ (d - j) * (d.choose j : ℤ) *
            ((-1) ^ S.card * (x + ∑ i ∈ S, y i) ^ j) := by
      intro S hS
      have haS : a ∉ S := fun h => haT (Finset.mem_powerset.1 hS h)
      have e : (x + (y a + ∑ i ∈ S, y i)) ^ d =
          ∑ j ∈ Finset.range d, (x + ∑ i ∈ S, y i) ^ j * y a ^ (d - j) * (d.choose j : ℤ) +
            (x + ∑ i ∈ S, y i) ^ d := by
        rw [show x + (y a + ∑ i ∈ S, y i) = (x + ∑ i ∈ S, y i) + y a by ring, add_pow, Finset.sum_range_succ,
          Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_one]
      have e2 : ∑ j ∈ Finset.range d, y a ^ (d - j) * (d.choose j : ℤ) * ((-1) ^ S.card * (x + ∑ i ∈ S, y i) ^ j) =
          (-1) ^ S.card *
            ∑ j ∈ Finset.range d, (x + ∑ i ∈ S, y i) ^ j * y a ^ (d - j) * (d.choose j : ℤ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.card_insert_of_notMem haS, Finset.sum_insert haS, e, e2, pow_succ]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, Finset.sum_comm]
    refine neg_eq_zero.2 (Finset.sum_eq_zero fun j hj => ?_)
    have hj' := Finset.mem_range.1 hj
    rw [← Finset.mul_sum, ih j hj' (T.erase a) (by omega) x, mul_zero]

/-- **The chessboard works for an odd number of places from five on.** Colour the corners of the cube with `n ≥ 2`
directions by whether the set `S` of its ones is even or odd. Two demands: opposite corners always have different
colours, and the even half is balanced, which means that the cubes of its charges `∑_{i ∈ S} yᵢ` add up to zero for
every whole-number `y` with sum zero. They hold together exactly when `n` is odd and at least five. The sum of cubes is
the anomaly of left-handed matter in four spacetime dimensions (textbook), so the number three in the power is what
rules out three places. -/
theorem chessboard_balances_iff {n : ℕ} (hn : 2 ≤ n) :
    ((∀ S : Finset (Fin n), Even Sᶜ.card ↔ ¬Even S.card) ∧
        ∀ y : Fin n → ℤ, ∑ i, y i = 0 → ∑ S : Finset (Fin n) with Even S.card, (∑ i ∈ S, y i) ^ 3 = 0) ↔
      Odd n ∧ 5 ≤ n := by
  constructor
  · rintro ⟨h1, h2⟩
    have hodd : Odd n := by
      have h3 := h1 ∅
      rw [Finset.compl_empty, Finset.card_univ, Fintype.card_fin, Finset.card_empty] at h3
      exact Nat.not_even_iff_odd.1 fun h4 => h3.1 h4 Even.zero
    refine ⟨hodd, ?_⟩
    by_contra hlt
    obtain ⟨m, rfl⟩ := hodd
    obtain rfl : m = 1 := by omega
    exact absurd (h2 ![1, 1, -2] (by decide)) (by decide)
  · rintro ⟨hodd, h5⟩
    refine ⟨fun S => ?_, fun y hy => ?_⟩
    · have h1 := Finset.card_add_card_compl S
      rw [Fintype.card_fin] at h1
      rw [← h1, Nat.odd_add] at hodd
      rw [← hodd, Nat.not_even_iff_odd]
    · have halt := chessboard_sums_vanish y 3 Finset.univ (by rw [Finset.card_univ, Fintype.card_fin]; omega) 0
      rw [Finset.powerset_univ] at halt
      simp only [zero_add] at halt
      have hsum : ∑ S : Finset (Fin n), (∑ i ∈ S, y i) ^ 3 = 0 := by
        have e : ∑ S : Finset (Fin n), (∑ i ∈ S, y i) ^ 3 = ∑ S : Finset (Fin n), (∑ i ∈ Sᶜ, y i) ^ 3 :=
          (Equiv.sum_comp (Function.Involutive.toPerm (compl : Finset (Fin n) → Finset (Fin n)) compl_involutive)
            fun S => (∑ i ∈ S, y i) ^ 3).symm
        have e2 : ∀ S : Finset (Fin n), (∑ i ∈ Sᶜ, y i) ^ 3 = -(∑ i ∈ S, y i) ^ 3 := by
          intro S
          have h1 := Finset.sum_add_sum_compl S y
          rw [hy] at h1
          rw [eq_neg_of_add_eq_zero_right h1]
          ring
        rw [Finset.sum_congr rfl fun S _ => e2 S, Finset.sum_neg_distrib] at e
        omega
      have e3 : 2 * ∑ S : Finset (Fin n) with Even S.card, (∑ i ∈ S, y i) ^ 3 =
          ∑ S : Finset (Fin n), (-1) ^ S.card * (∑ i ∈ S, y i) ^ 3 + ∑ S : Finset (Fin n), (∑ i ∈ S, y i) ^ 3 := by
        rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : Even S.card
        · rw [ite_eq_left hS, hS.neg_one_pow]
          ring
        · rw [ite_eq_right hS, (Nat.not_even_iff_odd.1 hS).neg_one_pow]
          ring
      rw [halt, hsum] at e3
      omega

/-- **For five places the even corners carry one family, and the odd corners its antiparticles.** Give the five places
the charges of `fiveWeights`: three colours with `6Y = −2` and two weak places with `6Y = 3`. The sixteen even corners
of the cube then have, with multiplicity, the charges of one Standard Model family and one charge zero, that of a
right-handed neutrino, and the sixteen odd corners have the opposite charges. The corners with two or three ones, the
farthest ones by `farthest_from_force_grid`, carry `Q`, `u^c` and `e^c` and their antiparticles. The same table in the
form of a code of five binary digits is in print (Baez and Huerta). -/
theorem chessboard_corners_one_family :
    ((Finset.univ : Finset (Finset (Fin 5))).filter fun S => Even S.card).val.map (fun S => ∑ i ∈ S, fiveWeights i) =
        ((0 :: smFamily.weights : List (ℤ × ℤ × ℤ × ℤ)) : Multiset (ℤ × ℤ × ℤ × ℤ)) ∧
      ((Finset.univ : Finset (Finset (Fin 5))).filter fun S => ¬Even S.card).val.map
          (fun S => ∑ i ∈ S, fiveWeights i) =
        ((0 :: smFamily.weights.map fun w => -w : List (ℤ × ℤ × ℤ × ℤ)) : Multiset (ℤ × ℤ × ℤ × ℤ)) ∧
      ((Finset.univ : Finset (Finset (Fin 5))).filter fun S => S.card = 2 ∨ S.card = 3).val.map
          (fun S => ∑ i ∈ S, fiveWeights i) =
        (((⟨[6], [], [], [-4], [1], []⟩ : Content).weights ++
          (⟨[6], [], [], [-4], [1], []⟩ : Content).weights.map fun w => -w : List (ℤ × ℤ × ℤ × ℤ)) :
          Multiset (ℤ × ℤ × ℤ × ℤ)) := by
  decide +kernel

end ForceGrid

/-! ### Three families at three points, and a gap in the mixing

In the plainest way to get three families from a geometry, the three left-handed particles of a kind, the three
right-handed ones and three Higgs fields each sit at three points of a shape with a threefold symmetry. Number the
points `0`, `1`, `2`. Three particles couple only if their numbers add up to a multiple of three. Moving all three of
them one point on changes nothing, so the strength depends only on the difference of two of the numbers. The masses of
one kind of quark then come from a table `threeWay p v` with three couplings `p` and three Higgs values `v`, all
complex. Such tables are in print since 2002 at the latest (Abel and Muñoz, arXiv hep-ph/0212258; Chamoun, Khalil and
Lashin, arXiv hep-ph/0309169).

If one family is far heavier than the other two, as for the quarks, then its left-handed direction lies near one of
twelve directions, whatever the numbers in the table (`three_way_heavy_direction`), and each of the twelve occurs
(`three_way_every_direction`). Two of the twelve are at right angles or have an overlap whose square is `1/3`
(`twelve_directions_overlap`). So two such tables, one for each kind of quark, have their heavy directions almost equal
or far apart (`three_way_mixing`). The measured quarks lie in between: with masses like theirs, the share of its changes
in which the heaviest quark of one kind turns into one of the two lighter quarks of the other kind is below one in a
million or above six in ten (`three_way_mixing_gap`), and it is measured as about 18 in 10,000. -/

section ThreeWay

open Finset Matrix

/-- **The table of couplings for three families at three points.** The rows are the left-handed particles `i` and the
columns the right-handed ones `j`. The entry is the value `v k` of the Higgs field with the number `k = -(i + j)`, which
makes the sum of the three numbers a multiple of three, times a coupling `p (j - i)` that depends only on the
difference. For `p = (A, B, C)` and `v = (v₁, v₂, v₃)` the rows are `(A v₁, B v₃, C v₂)`, `(C v₃, A v₂, B v₁)` and
`(B v₂, C v₁, A v₃)`, as in equations (34) and (35) of Chamoun, Khalil and Lashin. -/
def threeWay (p v : ZMod 3 → ℂ) : Matrix (ZMod 3) (ZMod 3) ℂ :=
  Matrix.of fun i j => p (j - i) * v (-(i + j))

/-- The cube roots of one as powers of one of them. -/
private noncomputable def chi : AddChar (ZMod 3) ℂ := ZMod.stdAddChar

/-- The three cube roots of one add up to zero. -/
private theorem chi_sum (c : ZMod 3) : ∑ k, chi (k * c) = if c = 0 then 3 else 0 := by
  have h := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod 3) ℂ)) c
    (ZMod.isPrimitive_stdAddChar 3)
  simpa [chi, ZMod.card] using h

/-- The conjugate of a cube root of one is its inverse. -/
private theorem chi_star (k : ZMod 3) : star (chi k) = chi (-k) := (AddChar.map_neg_eq_conj chi k).symm

/-- A cube root of one has absolute value one. -/
private theorem chi_norm (k : ZMod 3) : ‖chi k‖ = 1 := AddChar.norm_apply chi k

/-- A cube root of one times the conjugate of another. -/
private theorem chi_mul_star (a b : ZMod 3) : chi a * star (chi b) = chi (a - b) := by
  rw [show a - b = a + -b by revert a b; decide, AddChar.map_add_eq_mul, chi_star]

/-- The squared absolute value as a product with the conjugate. -/
private theorem sq_norm_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Three numbers and their three sums with cube roots of one: the squares agree up to the factor three. -/
private theorem parseval (a : ZMod 3 → ℂ) :
    ∑ α, ‖∑ s, chi (α * s) * a s‖ ^ 2 = 3 * ∑ s, ‖a s‖ ^ 2 := by
  have h : ∀ α s s' : ZMod 3, (chi (α * s) * a s) * star (chi (α * s') * a s') =
      chi (α * (s - s')) * (a s * star (a s')) := by
    intro α s s'
    rw [star_mul', mul_mul_mul_comm, chi_mul_star, show α * s - α * s' = α * (s - s') by
      revert α s s'; decide]
  have key : ∑ α, (∑ s, chi (α * s) * a s) * star (∑ s, chi (α * s) * a s) =
      3 * ∑ s, a s * star (a s) := by
    calc _ = ∑ α, ∑ s, ∑ s', chi (α * (s - s')) * (a s * star (a s')) := by
            refine sum_congr rfl fun α _ => ?_
            rw [star_sum, sum_mul_sum]
            exact sum_congr rfl fun s _ => sum_congr rfl fun s' _ => h α s s'
      _ = ∑ s, ∑ s', (∑ α, chi (α * (s - s'))) * (a s * star (a s')) := by
            rw [sum_comm]
            refine sum_congr rfl fun s _ => ?_
            rw [sum_comm]
            exact sum_congr rfl fun s' _ => by rw [sum_mul]
      _ = _ := by
            simp only [chi_sum, sub_eq_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, mul_sum]
  have h2 : ((∑ α, ‖∑ s, chi (α * s) * a s‖ ^ 2 : ℝ) : ℂ) = ((3 * ∑ s, ‖a s‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
    simp only [sq_norm_star]
    exact_mod_cast key
  exact_mod_cast h2

/-- The sums with cube roots of one turn a convolution into a product. -/
private theorem convolve (a b : ZMod 3 → ℂ) (α : ZMod 3) :
    ∑ i, chi (α * i) * ∑ s, a s * b (i - s) =
      (∑ s, chi (α * s) * a s) * ∑ t, chi (α * t) * b t := by
  calc _ = ∑ i, ∑ s, chi (α * i) * (a s * b (i - s)) := by simp only [mul_sum]
    _ = ∑ s, ∑ i, chi (α * i) * (a s * b (i - s)) := sum_comm
    _ = ∑ s, (chi (α * s) * a s) * ∑ t, chi (α * t) * b t := by
        refine sum_congr rfl fun s _ => ?_
        rw [mul_sum]
        refine Fintype.sum_equiv (Equiv.subRight s) _ _ fun i => ?_
        rw [Equiv.subRight_apply, show α * i = α * s + α * (i - s) by revert α i s; decide,
          AddChar.map_add_eq_mul]
        ring
    _ = _ := (sum_mul _ _ _).symm

/-- The squares of a convolution, from the sums with cube roots of one of its two parts. -/
private theorem convolve_sq (a b : ZMod 3 → ℂ) :
    3 * ∑ i, ‖∑ s, a s * b (i - s)‖ ^ 2 =
      ∑ α, ‖∑ s, chi (α * s) * a s‖ ^ 2 * ‖∑ t, chi (α * t) * b t‖ ^ 2 := by
  rw [← parseval]
  exact sum_congr rfl fun α _ => by rw [convolve, norm_mul, mul_pow]

/-- The overlap of two rows of a table is a convolution of a part from `p` and a part from `v`. -/
private theorem row_overlap (p v : ZMod 3 → ℂ) (i d : ZMod 3) :
    ∑ j, threeWay p v i j * star (threeWay p v (i + d) j) =
      ∑ s, (p s * star (p (s - d))) * (v (i - s) * star (v (i - s - d))) := by
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j => ?_
  have h1 : -(i + j) = i - (j - i) := by revert i j; decide
  have h2 : j - (i + d) = j - i - d := by revert i j d; decide
  have h3 : -(i + d + j) = i - (j - i) - d := by revert i j d; decide
  simp only [threeWay, Matrix.of_apply, Equiv.subRight_apply, star_mul', h1, h2, h3]
  ring

/-- The squares of the nine entries add up to the product of the squares of `p` and of `v`. -/
private theorem threeWay_total (p v : ZMod 3 → ℂ) :
    ∑ i, ∑ j, ‖threeWay p v i j‖ ^ 2 = (∑ s, ‖p s‖ ^ 2) * ∑ t, ‖v t‖ ^ 2 := by
  have h : ∀ i, ∑ j, ‖threeWay p v i j‖ ^ 2 = ∑ s, ‖p s‖ ^ 2 * ‖v (i - s)‖ ^ 2 := by
    intro i
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j => ?_
    have h1 : -(i + j) = i - (j - i) := by revert i j; decide
    simp only [threeWay, Matrix.of_apply, Equiv.subRight_apply, h1, norm_mul, mul_pow]
  simp only [h]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  exact Fintype.sum_equiv (Equiv.subRight s) _ _ fun i => by rw [Equiv.subRight_apply]

/-- Three changes of basis, one for each `α`. The rows are even spreads. -/
private noncomputable def turn (α : ZMod 3) : Matrix (ZMod 3) (ZMod 3) ℂ :=
  Matrix.of fun i k => chi (i * k + α * k ^ 2) / (√3 : ℝ)

/-- The square of the root of three, among the complex numbers. -/
private theorem root_three_mul : ((√3 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ) = 3 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- The root of three is real. -/
private theorem star_root_three : star ((√3 : ℝ) : ℂ) = ((√3 : ℝ) : ℂ) := Complex.conj_ofReal _

/-- The product of an entry of a change of basis with the conjugate of another. -/
private theorem turn_mul_star (α i k i' k' : ZMod 3) :
    turn α i k * star (turn α i' k') = chi ((i * k + α * k ^ 2) - (i' * k' + α * k' ^ 2)) / 3 := by
  simp only [turn, Matrix.of_apply]
  rw [star_div₀, star_root_three, div_mul_div_comm, chi_mul_star, root_three_mul]

/-- The changes of basis keep lengths and angles. -/
private theorem turn_columns (α : ZMod 3) : (turn α)ᴴ * turn α = 1 := by
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  have z1 : ∀ k l : ZMod 3, l - k = 0 ↔ k = l := by decide
  have z2 : ∀ k : ZMod 3, k ^ 2 - k ^ 2 = 0 := by decide
  have h : ∀ i, (turn α)ᴴ k i * turn α i l = chi (i * (l - k)) * (chi (α * (l ^ 2 - k ^ 2)) / 3) := by
    intro i
    rw [Matrix.conjTranspose_apply, mul_comm, turn_mul_star,
      show (i * l + α * l ^ 2) - (i * k + α * k ^ 2) = i * (l - k) + α * (l ^ 2 - k ^ 2) by
        revert α i k l; decide, AddChar.map_add_eq_mul]
    ring
  simp only [h]
  rw [← sum_mul, chi_sum]
  rcases eq_or_ne k l with rfl | hkl
  · rw [ite_eq_left ((z1 k k).mpr rfl), ite_eq_left rfl, z2, mul_zero, AddChar.map_zero_eq_one]
    norm_num
  · rw [ite_eq_right (fun h0 => hkl ((z1 k l).mp h0)), ite_eq_right hkl, zero_mul]

/-- **A change of basis turns a table of this kind into another one of the same kind**, with `p` and `v` changed by the
conjugate matrix. -/
private theorem turn_covariant (α : ZMod 3) (p v : ZMod 3 → ℂ) :
    threeWay ((turn α).map star *ᵥ p) ((turn α).map star *ᵥ v) =
      turn α * threeWay p v * (turn α)ᵀ := by
  have z : ∀ α i j s t : ZMod 3, i * (s + t) + α * (s + t) ^ 2 + (j * (t - s) + α * (t - s) ^ 2) =
      -((j - i) * s + α * s ^ 2) + -(-(i + j) * t + α * t ^ 2) := by decide
  ext i j
  have hL : threeWay ((turn α).map star *ᵥ p) ((turn α).map star *ᵥ v) i j =
      ∑ st : ZMod 3 × ZMod 3, (star (turn α (j - i) st.1) * p st.1) *
        (star (turn α (-(i + j)) st.2) * v st.2) := by
    simp only [threeWay, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [sum_mul_sum, Fintype.sum_prod_type]
  have hR : (turn α * threeWay p v * (turn α)ᵀ) i j =
      ∑ kl : ZMod 3 × ZMod 3, turn α i kl.1 * threeWay p v kl.1 kl.2 * turn α j kl.2 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_apply, sum_mul]
    exact sum_congr rfl fun k _ => by rw [Matrix.transpose_apply]
  rw [hL, hR]
  let e : ZMod 3 × ZMod 3 ≃ ZMod 3 × ZMod 3 :=
    { toFun := fun st => (st.1 + st.2, st.2 - st.1)
      invFun := fun kl => (kl.2 - kl.1, -(kl.1 + kl.2))
      left_inv := by decide
      right_inv := by decide }
  refine Fintype.sum_equiv e _ _ fun st => ?_
  obtain ⟨s, t⟩ := st
  have h1 : (t - s) - (s + t) = s := by revert s t; decide
  have h2 : -((s + t) + (t - s)) = t := by revert s t; decide
  have h3 : turn α i (s + t) * turn α j (t - s) =
      star (turn α (j - i) s) * star (turn α (-(i + j)) t) := by
    simp only [turn, Matrix.of_apply]
    rw [star_div₀, star_div₀, star_root_three, div_mul_div_comm, div_mul_div_comm, chi_star, chi_star,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    rw [z]
  change star (turn α (j - i) s) * p s * (star (turn α (-(i + j)) t) * v t) =
    turn α i (s + t) * (p ((t - s) - (s + t)) * v (-((s + t) + (t - s)))) * turn α j (t - s)
  rw [h1, h2]
  linear_combination (-(p s * v t)) * h3

/-- A change of basis keeps the sum of the squares. -/
private theorem turn_norm (α : ZMod 3) (x : ZMod 3 → ℂ) :
    ∑ i, ‖(turn α *ᵥ x) i‖ ^ 2 = ∑ k, ‖x k‖ ^ 2 := by
  have h : ∀ i, ‖(turn α *ᵥ x) i‖ ^ 2 = ‖∑ k, chi (i * k) * (chi (α * k ^ 2) * x k)‖ ^ 2 / 3 := by
    intro i
    have h1 : (turn α *ᵥ x) i = (∑ k, chi (i * k) * (chi (α * k ^ 2) * x k)) / (√3 : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, turn, Matrix.of_apply]
      rw [sum_div]
      exact sum_congr rfl fun k _ => by rw [AddChar.map_add_eq_mul]; ring
    rw [h1, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  simp only [h]
  rw [← sum_div, parseval]
  simp only [norm_mul, chi_norm, one_mul]
  ring

/-- So does its conjugate. -/
private theorem turn_norm_star (α : ZMod 3) (p : ZMod 3 → ℂ) :
    ∑ i, ‖((turn α).map star *ᵥ p) i‖ ^ 2 = ∑ k, ‖p k‖ ^ 2 := by
  have h : ∀ i, ((turn α).map star *ᵥ p) i = star ((turn α *ᵥ fun k => star (p k)) i) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, star_sum, star_mul', star_star]
  simp only [h, norm_star]
  rw [turn_norm]
  simp only [norm_star]

/-- After a change of basis, the sum that measures the clumping comes from products of neighbouring entries. -/
private theorem clump_turn (α : ZMod 3) (p : ZMod 3 → ℂ) :
    ∑ k, chi k * (((turn α).map star *ᵥ p) k * star (((turn α).map star *ᵥ p) k)) =
      chi α * ∑ s, chi (α * s) * (p s * star (p (s - 1))) := by
  have h : ∀ k s s' : ZMod 3,
      chi k * ((star (turn α k s) * p s) * star (star (turn α k s') * p s')) =
        chi (k * (1 + s' - s)) * (chi (α * (s' ^ 2 - s ^ 2)) * (p s * star (p s')) / 3) := by
    intro k s s'
    have h2 : k + ((k * s' + α * s' ^ 2) - (k * s + α * s ^ 2)) =
        k * (1 + s' - s) + α * (s' ^ 2 - s ^ 2) := by revert α k s s'; decide
    have h1 := turn_mul_star α k s' k s
    have h3 : chi k * chi ((k * s' + α * s' ^ 2) - (k * s + α * s ^ 2)) =
        chi (k * (1 + s' - s)) * chi (α * (s' ^ 2 - s ^ 2)) := by
      rw [← AddChar.map_add_eq_mul, h2, AddChar.map_add_eq_mul]
    rw [star_mul', star_star]
    linear_combination (chi k * p s * star (p s')) * h1 + (p s * star (p s') / 3) * h3
  calc _ = ∑ k, ∑ s, ∑ s', chi (k * (1 + s' - s)) *
          (chi (α * (s' ^ 2 - s ^ 2)) * (p s * star (p s')) / 3) := by
        refine sum_congr rfl fun k _ => ?_
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
        rw [star_sum, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun s' _ => h k s s'
    _ = ∑ s, ∑ s', (∑ k, chi (k * (1 + s' - s))) *
          (chi (α * (s' ^ 2 - s ^ 2)) * (p s * star (p s')) / 3) := by
        rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun s' _ => by rw [sum_mul]
    _ = ∑ s, chi (α * (s + 1)) * (p s * star (p (s - 1))) := by
        refine sum_congr rfl fun s _ => ?_
        rw [sum_eq_single (s - 1)]
        · rw [chi_sum, ite_eq_left (by revert s; decide),
            show (s - 1) ^ 2 - s ^ 2 = s + 1 by revert s; decide]
          ring
        · intro s' _ hs
          rw [chi_sum, ite_eq_right (fun h0 => hs (by revert s s'; decide)), zero_mul]
        · intro h0; exact absurd (mem_univ _) h0
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [mul_add, AddChar.map_add_eq_mul, mul_one]
        ring

/-- A sum over three places. -/
private theorem sum3 {R : Type*} [AddCommMonoid R] (f : ZMod 3 → R) : ∑ s, f s = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

/-- A sum over three places, starting from any of them. -/
private theorem sum3_from {R : Type*} [AddCommMonoid R] (f : ZMod 3 → R) (c : ZMod 3) :
    ∑ s, f s = f c + f (c + 1) + f (c + 2) := by
  rw [← Equiv.sum_comp (Equiv.addLeft c) f, sum3]
  simp only [Equiv.coe_addLeft, add_zero]

/-- How clumped a vector is: `1` for a vector with a single entry, `0` for an even spread. -/
private noncomputable def clump (p : ZMod 3 → ℂ) : ℝ := ‖∑ k, chi k * (p k * star (p k))‖ ^ 2

/-- The clumping after a change of basis. -/
private theorem clump_turned (α : ZMod 3) (p : ZMod 3 → ℂ) :
    clump ((turn α).map star *ᵥ p) = ‖∑ s, chi (α * s) * (p s * star (p (s - 1)))‖ ^ 2 := by
  rw [clump, clump_turn, norm_mul, chi_norm, one_mul]

/-- The squares of a unit vector add up to one, among the complex numbers. -/
private theorem sum_self {p : ZMod 3 → ℂ} (hp : ∑ s, ‖p s‖ ^ 2 = 1) : ∑ s, p s * star (p s) = 1 := by
  have h : ((∑ s, ‖p s‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [hp]; norm_num
  rw [Complex.ofReal_sum] at h
  simpa only [sq_norm_star] using h

/-- The three sums of the squares of a unit vector with cube roots of one. -/
private theorem clump_chars {p : ZMod 3 → ℂ} (hp : ∑ s, ‖p s‖ ^ 2 = 1) :
    ‖∑ s, chi (0 * s) * (p s * star (p s))‖ ^ 2 = 1 ∧
      ‖∑ s, chi (1 * s) * (p s * star (p s))‖ ^ 2 = clump p ∧
      ‖∑ s, chi (2 * s) * (p s * star (p s))‖ ^ 2 = clump p := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [zero_mul, AddChar.map_zero_eq_one, one_mul]
    rw [sum_self hp]; norm_num
  · simp only [one_mul]; rfl
  · have z : ∀ s : ZMod 3, 2 * s = -s := by decide
    have h : ∑ s, chi (2 * s) * (p s * star (p s)) = star (∑ s, chi s * (p s * star (p s))) := by
      rw [star_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [star_mul', star_mul', star_star, chi_star, z]
      ring
    rw [h, norm_star]; rfl

/-- The clumping from the squares of the squares. -/
private theorem clump_eq {p : ZMod 3 → ℂ} (hp : ∑ s, ‖p s‖ ^ 2 = 1) :
    1 + 2 * clump p = 3 * ∑ s, (‖p s‖ ^ 2) ^ 2 := by
  have h := parseval fun s => p s * star (p s)
  obtain ⟨h0, h1, h2⟩ := clump_chars hp
  rw [sum3, h0, h1, h2] at h
  have h3 : ∀ s, ‖p s * star (p s)‖ ^ 2 = (‖p s‖ ^ 2) ^ 2 := fun s => by rw [norm_mul, norm_star]; ring
  simp only [h3] at h
  linarith

/-- **The clumping of a unit vector and its three values after the changes of basis add up to one.** -/
private theorem clumps_add {p : ZMod 3 → ℂ} (hp : ∑ s, ‖p s‖ ^ 2 = 1) :
    clump p + ∑ α, clump ((turn α).map star *ᵥ p) = 1 := by
  have h1 := clump_eq hp
  have h2 := parseval fun s => p s * star (p (s - 1))
  simp only [clump_turned]
  have h3 : ∀ s, ‖p s * star (p (s - 1))‖ ^ 2 = ‖p s‖ ^ 2 * ‖p (s - 1)‖ ^ 2 := fun s => by
    rw [norm_mul, norm_star, mul_pow]
  simp only [h3] at h2
  rw [h2]
  rw [sum3] at h1 hp ⊢
  have z0 : (0 : ZMod 3) - 1 = 2 := by decide
  have z1 : (1 : ZMod 3) - 1 = 0 := by decide
  have z2 : (2 : ZMod 3) - 1 = 1 := by decide
  rw [z0, z1, z2]
  have h4 : (‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 + ‖p 2‖ ^ 2) ^ 2 = 1 := by rw [hp]; norm_num
  linarith [h1, h4, mul_comm (‖p 0‖ ^ 2) (‖p 1‖ ^ 2)]

/-- The squared overlaps of the rows of a table, from the clumping of `p` and of `v` in the four bases. -/
private theorem overlap_total {p v : ZMod 3 → ℂ} (hp : ∑ s, ‖p s‖ ^ 2 = 1) (hv : ∑ s, ‖v s‖ ^ 2 = 1) :
    3 * ∑ i, ∑ d, ‖∑ j, threeWay p v i j * star (threeWay p v (i + d) j)‖ ^ 2 =
      1 + 2 * (clump p * clump v +
        ∑ α, clump ((turn α).map star *ᵥ p) * clump ((turn α).map star *ᵥ v)) := by
  have hd : ∀ d, 3 * ∑ i, ‖∑ j, threeWay p v i j * star (threeWay p v (i + d) j)‖ ^ 2 =
      ∑ α, ‖∑ s, chi (α * s) * (p s * star (p (s - d)))‖ ^ 2 *
        ‖∑ t, chi (α * t) * (v t * star (v (t - d)))‖ ^ 2 := by
    intro d
    have e : ∀ i, ‖∑ j, threeWay p v i j * star (threeWay p v (i + d) j)‖ ^ 2 =
        ‖∑ s, (p s * star (p (s - d))) * (v (i - s) * star (v (i - s - d)))‖ ^ 2 := fun i => by
      rw [row_overlap]
    rw [sum_congr rfl fun i _ => e i]
    exact convolve_sq (fun s => p s * star (p (s - d))) fun t => v t * star (v (t - d))
  have h0 := hd 0
  have h1 := hd 1
  obtain ⟨p0, p1, p2⟩ := clump_chars hp
  obtain ⟨v0, v1, v2⟩ := clump_chars hv
  have z : ∀ s : ZMod 3, s - 0 = s := by decide
  simp only [z] at h0
  rw [sum3 fun α => _ * _, p0, p1, p2, v0, v1, v2] at h0
  simp only [← clump_turned] at h1
  have h2 : ∑ i, ‖∑ j, threeWay p v i j * star (threeWay p v (i + 2) j)‖ ^ 2 =
      ∑ i, ‖∑ j, threeWay p v i j * star (threeWay p v (i + 1) j)‖ ^ 2 := by
    have z : ∀ i : ZMod 3, i + 2 + 1 = i := by decide
    refine Fintype.sum_equiv (Equiv.addRight 2) _ _ fun i => ?_
    rw [Equiv.coe_addRight, z, ← norm_star, star_sum]
    congr 2
    exact sum_congr rfl fun j _ => by rw [star_mul', star_star, mul_comm]
  rw [sum_comm, sum3, h2]
  linarith

/-- The fourth power of a mass is at most the sum of the squared overlaps of the rows. -/
private theorem mass_fourth_le {M : Matrix (ZMod 3) (ZMod 3) ℂ} {m : ℝ} {x y : ZMod 3 → ℂ}
    (hx : ∑ i, ‖x i‖ ^ 2 = 1) (h1 : M *ᵥ y = (m : ℂ) • x) (h2 : Mᴴ *ᵥ x = (m : ℂ) • y) :
    m ^ 4 ≤ ∑ i, ∑ d, ‖∑ j, M i j * star (M (i + d) j)‖ ^ 2 := by
  have h3 : ∀ i, ((m : ℂ) ^ 2) * x i = ∑ d, (∑ j, M i j * star (M (i + d) j)) * x (i + d) := by
    intro i
    have e1 : (m : ℂ) * x i = ∑ j, M i j * y j := by
      have := congrFun h1 i
      simpa [Matrix.mulVec, dotProduct] using this.symm
    have e2 : ∀ j, (m : ℂ) * y j = ∑ k, star (M k j) * x k := by
      intro j
      have := congrFun h2 j
      simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] using this.symm
    calc (m : ℂ) ^ 2 * x i = ∑ j, M i j * ((m : ℂ) * y j) := by
          rw [pow_two, mul_assoc, e1, mul_sum]
          exact sum_congr rfl fun j _ => by ring
      _ = ∑ k, (∑ j, M i j * star (M k j)) * x k := by
          simp only [e2, mul_sum, sum_mul]
          rw [sum_comm]
          exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
      _ = _ := (Equiv.sum_comp (Equiv.addLeft i) fun k => (∑ j, M i j * star (M k j)) * x k).symm
  have h4 : ∀ i, m ^ 4 * ‖x i‖ ^ 2 ≤ ∑ d, ‖∑ j, M i j * star (M (i + d) j)‖ ^ 2 := by
    intro i
    have e3 : m ^ 4 * ‖x i‖ ^ 2 = ‖((m : ℂ) ^ 2) * x i‖ ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    have e4 : ∑ d, ‖x (i + d)‖ ^ 2 = 1 := by
      rw [← hx]; exact Equiv.sum_comp (Equiv.addLeft i) fun k => ‖x k‖ ^ 2
    rw [e3, h3]
    calc _ ≤ (∑ d, ‖∑ j, M i j * star (M (i + d) j)‖ * ‖x (i + d)‖) ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (le_of_eq ?_)) 2
          exact sum_congr rfl fun d _ => norm_mul _ _
      _ ≤ (∑ d, ‖∑ j, M i j * star (M (i + d) j)‖ ^ 2) * ∑ d, ‖x (i + d)‖ ^ 2 :=
          sum_mul_sq_le_sq_mul_sq _ _ _
      _ = _ := by rw [e4, mul_one]
  calc m ^ 4 = ∑ i, m ^ 4 * ‖x i‖ ^ 2 := by rw [← mul_sum, hx, mul_one]
    _ ≤ _ := sum_le_sum fun i _ => h4 i

/-- Two lists of four shares whose products add up to nearly one both have nearly everything in the same place. -/
private theorem one_dominates {A B : Option (ZMod 3) → ℝ} {κ : ℝ} (hA : ∀ k, 0 ≤ A k) (hB : ∀ k, 0 ≤ B k)
    (sA : ∑ k, A k = 1) (sB : ∑ k, B k = 1) (hκ : κ ≤ 1 / 500) (h : 1 - κ ≤ ∑ k, A k * B k) :
    ∃ k, (1 - A k) + (1 - B k) ≤ 101 / 100 * κ := by
  obtain ⟨k, hk⟩ := Finite.exists_max A
  refine ⟨k, ?_⟩
  have a1 : ∑ j, A j * B j ≤ A k := by
    calc _ ≤ ∑ j, A k * B j := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hk j) (hB j)
      _ = A k := by rw [← mul_sum, sB, mul_one]
  have oA : ∀ j, j ≠ k → A j ≤ 1 - A k := by
    intro j hj
    have : A k + A j ≤ ∑ i, A i := by
      rw [← sum_pair hj.symm]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hA i
    linarith
  have a2 : ∑ j, A j * B j ≤ A k * B k + (1 - A k) * (1 - B k) := by
    rw [← add_sum_erase _ _ (mem_univ k)]
    have e1 : ∑ j ∈ univ.erase k, A j * B j ≤ ∑ j ∈ univ.erase k, (1 - A k) * B j :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (oA j (ne_of_mem_erase hj)) (hB j)
    have e2 : ∑ j ∈ univ.erase k, B j = 1 - B k := by
      rw [← sB, ← add_sum_erase _ _ (mem_univ k)]; ring
    rw [← mul_sum, e2] at e1
    linarith
  have b1 : B k ≤ 1 := by rw [← sB]; exact single_le_sum (fun i _ => hB i) (mem_univ k)
  have b2 : A k ≤ 1 := by rw [← sA]; exact single_le_sum (fun i _ => hA i) (mem_univ k)
  have b3 : 1 - A k ≤ 1 / 500 := by linarith
  have b4 : (1 - A k) * (1 - B k) ≤ 1 / 500 * (1 - B k) :=
    mul_le_mul_of_nonneg_right b3 (by linarith)
  nlinarith [hB k]

/-- If a unit vector is nearly clumped, one entry holds nearly everything. -/
private theorem largest_share {P : ZMod 3 → ℝ} {a : ℝ} (h0 : ∀ s, 0 ≤ P s) (h1 : ∑ s, P s = 1)
    (h2 : 3 * ∑ s, P s ^ 2 = 3 - 2 * a) (ha : a ≤ 1 / 500) :
    ∃ s, P (s + 1) + P (s + 2) ≤ 1003 / 3000 * a := by
  obtain ⟨s, hs⟩ := Finite.exists_max P
  refine ⟨s, ?_⟩
  rw [sum3_from _ s] at h1 h2
  have u := h0 (s + 1)
  have w := h0 (s + 2)
  have t := h0 s
  have e1 := mul_le_mul_of_nonneg_left (hs (s + 1)) u
  have e2 := mul_le_mul_of_nonneg_left (hs (s + 2)) w
  have e3 : P s * (P s + P (s + 1) + P (s + 2)) = P s := by rw [h1, mul_one]
  have hq : P (s + 1) + P (s + 2) ≤ 2 / 3 * a := by nlinarith
  have hq0 : 0 ≤ P (s + 1) + P (s + 2) := add_nonneg u w
  have e4 : (P (s + 1) + P (s + 2)) * (P (s + 1) + P (s + 2)) ≤ (P (s + 1) + P (s + 2)) * (1 / 750) :=
    mul_le_mul_of_nonneg_left (by linarith) hq0
  have e5 : P s = 1 - (P (s + 1) + P (s + 2)) := by linarith
  rw [e5] at h2
  nlinarith [mul_nonneg u w]

/-- The entries of a table around a given one. -/
private theorem corner_entries (p v : ZMod 3 → ℂ) (s t : ZMod 3) :
    (threeWay p v (s + t + 1) (t - s) = p (s + 2) * v (t + 2) ∧
      threeWay p v (s + t + 1) (t - s + 1) = p s * v (t + 1) ∧
      threeWay p v (s + t + 1) (t - s + 2) = p (s + 1) * v t) ∧
    (threeWay p v (s + t + 2) (t - s) = p (s + 1) * v (t + 1) ∧
      threeWay p v (s + t + 2) (t - s + 1) = p (s + 2) * v t ∧
      threeWay p v (s + t + 2) (t - s + 2) = p s * v (t + 2)) ∧
    threeWay p v (s + t) (t - s + 1) = p (s + 1) * v (t + 2) ∧
      threeWay p v (s + t) (t - s + 2) = p (s + 2) * v (t + 1) := by
  have e : ∀ i j a b : ZMod 3, j - i = a → -(i + j) = b → threeWay p v i j = p a * v b := by
    rintro i j _ _ rfl rfl; rfl
  refine ⟨⟨e _ _ _ _ ?_ ?_, e _ _ _ _ ?_ ?_, e _ _ _ _ ?_ ?_⟩,
    ⟨e _ _ _ _ ?_ ?_, e _ _ _ _ ?_ ?_, e _ _ _ _ ?_ ?_⟩, e _ _ _ _ ?_ ?_, e _ _ _ _ ?_ ?_⟩ <;>
    (clear e; revert s t; decide)

/-- The size of a sum of three terms. -/
private theorem three_terms {z a b c : ℂ} {m : ℝ} (hm : 0 < m) (h : (m : ℂ) * z = a + b + c) :
    m * ‖z‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  have e : m * ‖z‖ = ‖(m : ℂ) * z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm.le]
  rw [e, h]
  exact norm_add₃_le

/-- A product is at most half the sum of the squares. -/
private theorem mul_le_half_squares (s t : ℝ) : s * t ≤ (s ^ 2 + t ^ 2) / 2 := by nlinarith [sq_nonneg (s - t)]

/-- Two numbers whose squares have a small sum. -/
private theorem sum_small {s t e : ℝ} (he : e ≤ 1 / 1600) (h : s ^ 2 + t ^ 2 ≤ 1014 / 1000 * e) :
    s + t ≤ 1 / 28 := by
  by_contra hc
  push Not at hc
  nlinarith [sq_nonneg (s - t)]

/-- A factor of at most one can be dropped on the left. -/
private theorem cut_left {s t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hs : s ≤ 1) : s * t * u ≤ t * u := by
  rw [mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg ht hu) hs

/-- A factor of at most one can be dropped on the right. -/
private theorem cut_right {s t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hs : s ≤ 1) : t * s * u ≤ t * u := by
  rw [mul_comm t s]
  exact cut_left ht hu hs

/-- The small entries of the left-handed and the right-handed direction bound each other, so both are small. -/
private theorem squeeze {e m a0 a1 a2 b0 b1 b2 x0 x1 x2 y0 y1 y2 : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 1600)
    (hm : 999 / 1000 ≤ m) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2)
    (a0' : a0 ≤ 1) (b0' : b0 ≤ 1) (x0' : x0 ≤ 1) (y0' : y0 ≤ 1)
    (hQ : (a1 ^ 2 + a2 ^ 2) + (b1 ^ 2 + b2 ^ 2) ≤ 1014 / 1000 * e)
    (h1 : m * x1 ≤ a2 * b2 * y0 + a0 * b1 * y1 + a1 * b0 * y2)
    (h2 : m * x2 ≤ a1 * b1 * y0 + a2 * b0 * y1 + a0 * b2 * y2)
    (h3 : m * y1 ≤ a1 * b2 * x0 + a0 * b1 * x1 + a2 * b0 * x2)
    (h4 : m * y2 ≤ a2 * b1 * x0 + a1 * b0 * x1 + a0 * b2 * x2) : x1 + x2 ≤ 3 / 5 * e := by
  have q1 := sq_nonneg a1
  have q2 := sq_nonneg a2
  have q3 := sq_nonneg b1
  have q4 := sq_nonneg b2
  have s1 : b1 + a2 ≤ 1 / 28 := sum_small he (by linarith)
  have s2 : a1 + b2 ≤ 1 / 28 := sum_small he (by linarith)
  have s3 : b1 + a1 ≤ 1 / 28 := sum_small he (by linarith)
  have s4 : a2 + b2 ≤ 1 / 28 := sum_small he (by linarith)
  have c1 : a2 * b2 * y0 + a1 * b1 * y0 ≤ 507 / 1000 * e := by
    have t1 := mul_le_half_squares a2 b2
    have t2 := mul_le_half_squares a1 b1
    have t3 := mul_le_of_le_one_right (mul_nonneg ha2 hb2) y0'
    have t4 := mul_le_of_le_one_right (mul_nonneg ha1 hb1) y0'
    linarith
  have c2 : a1 * b2 * x0 + a2 * b1 * x0 ≤ 507 / 1000 * e := by
    have t1 := mul_le_half_squares a1 b2
    have t2 := mul_le_half_squares a2 b1
    have t3 := mul_le_of_le_one_right (mul_nonneg ha1 hb2) x0'
    have t4 := mul_le_of_le_one_right (mul_nonneg ha2 hb1) x0'
    linarith
  have r1 : m * x1 + m * x2 ≤ 507 / 1000 * e + 1 / 28 * (y1 + y2) := by
    have d1 := cut_left hb1 hy1 a0'
    have d2 := cut_right ha1 hy2 b0'
    have d3 := cut_right ha2 hy1 b0'
    have d4 := cut_left hb2 hy2 a0'
    have f1 := mul_le_mul_of_nonneg_right s1 hy1
    have f2 := mul_le_mul_of_nonneg_right s2 hy2
    rw [add_mul] at f1 f2
    linarith
  have r2 : m * y1 + m * y2 ≤ 507 / 1000 * e + 1 / 28 * (x1 + x2) := by
    have d5 := cut_left hb1 hx1 a0'
    have d6 := cut_right ha2 hx2 b0'
    have d7 := cut_right ha1 hx1 b0'
    have d8 := cut_left hb2 hx2 a0'
    have f3 := mul_le_mul_of_nonneg_right s3 hx1
    have f4 := mul_le_mul_of_nonneg_right s4 hx2
    rw [add_mul] at f3 f4
    linarith
  have g1 := mul_le_mul_of_nonneg_right hm hx1
  have g2 := mul_le_mul_of_nonneg_right hm hx2
  have g3 := mul_le_mul_of_nonneg_right hm hy1
  have g4 := mul_le_mul_of_nonneg_right hm hy2
  linarith

/-- The clumping is not negative. -/
private theorem clump_nonneg (p : ZMod 3 → ℂ) : 0 ≤ clump p := sq_nonneg _

/-- The clumping of a unit vector is at most one. -/
private theorem clump_le_one {p : ZMod 3 → ℂ} (hp : ∑ s, ‖p s‖ ^ 2 = 1) : clump p ≤ 1 := by
  have h := clumps_add hp
  have : 0 ≤ ∑ α, clump ((turn α).map star *ᵥ p) := sum_nonneg fun α _ => clump_nonneg _
  linarith

/-- An entry of a unit vector has absolute value at most one. -/
private theorem norm_le_one_of_sum {x : ZMod 3 → ℂ} (hx : ∑ s, ‖x s‖ ^ 2 = 1) (i : ZMod 3) : ‖x i‖ ≤ 1 := by
  have : ‖x i‖ ^ 2 ≤ 1 := by
    rw [← hx]; exact single_le_sum (f := fun s => ‖x s‖ ^ 2) (fun s _ => sq_nonneg _) (mem_univ i)
  nlinarith [norm_nonneg (x i)]

/-- If `p` and `v` are nearly clumped, the heavy direction is near a corner. -/
private theorem corner {p v x y : ZMod 3 → ℂ} {e m : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 1600) (hm : 0 < m)
    (hm1 : 1 ≤ (1 + e) * m ^ 2) (hp : ∑ s, ‖p s‖ ^ 2 = 1) (hv : ∑ s, ‖v s‖ ^ 2 = 1)
    (hx : ∑ s, ‖x s‖ ^ 2 = 1) (hy : ∑ s, ‖y s‖ ^ 2 = 1)
    (h1 : threeWay p v *ᵥ y = (m : ℂ) • x) (h2 : (threeWay p v)ᴴ *ᵥ x = (m : ℂ) • y)
    (hc : (1 - clump p) + (1 - clump v) ≤ 303 / 100 * e) : ∃ i, 1 - ‖x i‖ ^ 2 ≤ (3 / 5 * e) ^ 2 := by
  have cp := clump_le_one hp
  have cv := clump_le_one hv
  obtain ⟨s, hs⟩ := largest_share (P := fun s => ‖p s‖ ^ 2) (a := 1 - clump p) (fun s => sq_nonneg _) hp
    (by have := clump_eq hp; linarith) (by linarith)
  obtain ⟨t, ht⟩ := largest_share (P := fun s => ‖v s‖ ^ 2) (a := 1 - clump v) (fun s => sq_nonneg _) hv
    (by have := clump_eq hv; linarith) (by linarith)
  obtain ⟨⟨m10, m11, m12⟩, ⟨m20, m21, m22⟩, m01, m02⟩ := corner_entries p v s t
  have rowEq : ∀ i, (m : ℂ) * x i = ∑ j, threeWay p v i j * y j := by
    intro i
    have := congrFun h1 i
    simpa [Matrix.mulVec, dotProduct] using this.symm
  have colEq : ∀ j, (m : ℂ) * y j = ∑ i, star (threeWay p v i j) * x i := by
    intro j
    have := congrFun h2 j
    simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] using this.symm
  have k1 := rowEq (s + t + 1)
  have k2 := rowEq (s + t + 2)
  have k3 := colEq (t - s + 1)
  have k4 := colEq (t - s + 2)
  rw [sum3_from _ (t - s), m10, m11, m12] at k1
  rw [sum3_from _ (t - s), m20, m21, m22] at k2
  rw [sum3_from _ (s + t), m01, m11, m21] at k3
  rw [sum3_from _ (s + t), m02, m12, m22] at k4
  have n1 := three_terms hm k1
  have n2 := three_terms hm k2
  have n3 := three_terms hm k3
  have n4 := three_terms hm k4
  simp only [norm_mul, norm_star] at n1 n2 n3 n4
  have hm2 : 999 / 1000 ≤ m := by
    by_contra hlt
    push Not at hlt
    nlinarith
  have key := squeeze he0 he hm2 (norm_nonneg (p (s + 1))) (norm_nonneg (p (s + 2)))
    (norm_nonneg (v (t + 1))) (norm_nonneg (v (t + 2))) (norm_nonneg (x (s + t + 1)))
    (norm_nonneg (x (s + t + 2))) (norm_nonneg (y (t - s + 1))) (norm_nonneg (y (t - s + 2)))
    (norm_le_one_of_sum hp s) (norm_le_one_of_sum hv t) (norm_le_one_of_sum hx _) (norm_le_one_of_sum hy _)
    (by linarith) n1 n2 n3 n4
  refine ⟨s + t, ?_⟩
  rw [sum3_from _ (s + t)] at hx
  have w1 := norm_nonneg (x (s + t + 1))
  have w2 := norm_nonneg (x (s + t + 2))
  calc 1 - ‖x (s + t)‖ ^ 2 = ‖x (s + t + 1)‖ ^ 2 + ‖x (s + t + 2)‖ ^ 2 := by linarith
    _ ≤ (‖x (s + t + 1)‖ + ‖x (s + t + 2)‖) ^ 2 := by nlinarith [mul_nonneg w1 w2]
    _ ≤ _ := pow_le_pow_left₀ (add_nonneg w1 w2) key 2

/-- **The heaviest family of a table of masses.** Its left-handed direction is `x`, its right-handed direction `y` and
its mass `m`, and the squares of the other two masses add up to at most `e m²`. The squares of the nine entries of a
table add up to the squares of its three masses, which is how the last condition is stated. -/
structure HeaviestFamily (M : Matrix (ZMod 3) (ZMod 3) ℂ) (e m : ℝ) (x y : ZMod 3 → ℂ) : Prop where
  /-- the mass is positive -/
  mass_pos : 0 < m
  /-- the left-handed direction has length one -/
  left_unit : ∑ i, ‖x i‖ ^ 2 = 1
  /-- the right-handed direction has length one -/
  right_unit : ∑ j, ‖y j‖ ^ 2 = 1
  /-- the table takes `y` to `m x` -/
  left_eq : M *ᵥ y = (m : ℂ) • x
  /-- and its conjugate transpose takes `x` to `m y` -/
  right_eq : Mᴴ *ᵥ x = (m : ℂ) • y
  /-- the squares of the other two masses add up to at most `e m²` -/
  light : ∑ i, ∑ j, ‖M i j‖ ^ 2 ≤ (1 + e) * m ^ 2

/-- The twelve directions by labels: the three corners, and the three rows of each conjugate change of basis. -/
private noncomputable def special : Option (ZMod 3) → ZMod 3 → ZMod 3 → ℂ
  | none, i => Pi.single i 1
  | some α, i => fun k => star (turn α i k)

/-- The overlap with a corner is an entry. -/
private theorem special_corner (i : ZMod 3) (x : ZMod 3 → ℂ) : ∑ k, star (special none i k) * x k = x i := by
  rw [sum_eq_single i]
  · simp [special]
  · intro k _ hk
    simp [special, Pi.single_eq_of_ne hk]
  · intro h0; exact absurd (mem_univ _) h0

/-- The overlap with an even spread is an entry after the change of basis. -/
private theorem special_spread (α i : ZMod 3) (x : ZMod 3 → ℂ) :
    ∑ k, star (special (some α) i k) * x k = (turn α *ᵥ x) i := by
  simp only [special, star_star, Matrix.mulVec, dotProduct]

/-- The heavy direction is near one of the twelve, for unit vectors `p` and `v`. -/
private theorem near_unit {p v x y : ZMod 3 → ℂ} {e m : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 1600) (hm : 0 < m)
    (hm1 : 1 ≤ (1 + e) * m ^ 2) (hp : ∑ s, ‖p s‖ ^ 2 = 1) (hv : ∑ s, ‖v s‖ ^ 2 = 1)
    (hx : ∑ s, ‖x s‖ ^ 2 = 1) (hy : ∑ s, ‖y s‖ ^ 2 = 1)
    (h1 : threeWay p v *ᵥ y = (m : ℂ) • x) (h2 : (threeWay p v)ᴴ *ᵥ x = (m : ℂ) • y) :
    ∃ l i, 1 - ‖∑ k, star (special l i k) * x k‖ ^ 2 ≤ (3 / 5 * e) ^ 2 := by
  have hAB : 3 * m ^ 4 ≤ 1 + 2 * ∑ l : Option (ZMod 3),
      (l.elim (clump p) fun α => clump ((turn α).map star *ᵥ p)) *
        l.elim (clump v) fun α => clump ((turn α).map star *ᵥ v) := by
    have t1 := mass_fourth_le hx h1 h2
    have t2 := overlap_total hp hv
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some]
    linarith
  have hm2 : 1 - e ≤ m ^ 2 := by nlinarith
  have hm4 : 1 - 2 * e ≤ m ^ 4 := by nlinarith
  obtain ⟨l, hl⟩ := one_dominates (κ := 3 * e)
    (A := fun l => l.elim (clump p) fun α => clump ((turn α).map star *ᵥ p))
    (B := fun l => l.elim (clump v) fun α => clump ((turn α).map star *ᵥ v))
    (fun l => by cases l <;> exact clump_nonneg _) (fun l => by cases l <;> exact clump_nonneg _)
    (by rw [Fintype.sum_option]; exact clumps_add hp) (by rw [Fintype.sum_option]; exact clumps_add hv)
    (by linarith) (by linarith)
  cases l with
  | none =>
    simp only [Option.elim_none] at hl
    obtain ⟨i, hi⟩ := corner he0 he hm hm1 hp hv hx hy h1 h2 (by linarith)
    exact ⟨none, i, by rw [special_corner]; exact hi⟩
  | some α =>
    simp only [Option.elim_some] at hl
    have hU : (turn α)ᵀ * (turn α).map star = 1 := by
      have := congrArg Matrix.transpose (turn_columns α)
      rw [Matrix.transpose_mul, Matrix.transpose_one] at this
      exact this
    have hc : ((turn α)ᵀ)ᴴ = (turn α).map star := rfl
    obtain ⟨i, hi⟩ := corner (x := turn α *ᵥ x) (y := (turn α).map star *ᵥ y) he0 he hm hm1
      ((turn_norm_star α p).trans hp) ((turn_norm_star α v).trans hv) ((turn_norm α x).trans hx)
      ((turn_norm_star α y).trans hy)
      (by rw [turn_covariant, Matrix.mulVec_mulVec, Matrix.mul_assoc, hU, Matrix.mul_one,
            ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul])
      (by rw [turn_covariant, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hc, Matrix.mulVec_mulVec,
            Matrix.mul_assoc, Matrix.mul_assoc, turn_columns, Matrix.mul_one, ← Matrix.mulVec_mulVec, h2,
            Matrix.mulVec_smul]) (by linarith)
    exact ⟨some α, i, by rw [special_spread]; exact hi⟩

/-- Factors in `p` and `v` come out of the table. -/
private theorem threeWay_smul (c d : ℂ) (p v : ZMod 3 → ℂ) :
    threeWay (c • p) (d • v) = (c * d) • threeWay p v := by
  ext i j
  simp only [threeWay, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

/-- A vector divided by its length is a unit vector. -/
private theorem scaled_unit {p : ZMod 3 → ℂ} (hP : 0 < ∑ s, ‖p s‖ ^ 2) :
    ∑ s, ‖((((√(∑ s, ‖p s‖ ^ 2))⁻¹ : ℝ) : ℂ) • p) s‖ ^ 2 = 1 := by
  have h : ∀ s, ‖((((√(∑ s, ‖p s‖ ^ 2))⁻¹ : ℝ) : ℂ) • p) s‖ ^ 2 = (∑ s, ‖p s‖ ^ 2)⁻¹ * ‖p s‖ ^ 2 := by
    intro s
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hP.le]
  simp only [h]
  rw [← mul_sum, inv_mul_cancel₀ hP.ne']

/-- The heavy direction is near one of the twelve labelled directions. -/
private theorem near_special {p v x y : ZMod 3 → ℂ} {e m : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 1600)
    (h : HeaviestFamily (threeWay p v) e m x y) :
    ∃ l i, 1 - ‖∑ k, star (special l i k) * x k‖ ^ 2 ≤ (3 / 5 * e) ^ 2 := by
  have tot := h.light
  rw [threeWay_total] at tot
  have hP0 : 0 ≤ ∑ s, ‖p s‖ ^ 2 := sum_nonneg fun s _ => sq_nonneg _
  have hV0 : 0 ≤ ∑ s, ‖v s‖ ^ 2 := sum_nonneg fun s _ => sq_nonneg _
  have hPV : 0 < (∑ s, ‖p s‖ ^ 2) * ∑ s, ‖v s‖ ^ 2 := by
    rcases (mul_nonneg hP0 hV0).lt_or_eq with h' | h'
    · exact h'
    · exfalso
      rw [← threeWay_total] at h'
      have z : ∀ i j, threeWay p v i j = 0 := by
        intro i j
        have e1 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _).mp h'.symm i
          (mem_univ i)
        have e2 := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp e1 j (mem_univ j)
        exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp e2)
      have z2 : ∀ i, x i = 0 := by
        intro i
        have e3 := congrFun h.left_eq i
        simp only [Matrix.mulVec, dotProduct, z, zero_mul, sum_const_zero, Pi.smul_apply, smul_eq_mul] at e3
        exact (mul_eq_zero.mp e3.symm).resolve_left (Complex.ofReal_ne_zero.mpr h.mass_pos.ne')
      have := h.left_unit
      simp [z2] at this
  have hP : 0 < ∑ s, ‖p s‖ ^ 2 := lt_of_le_of_ne hP0 fun h0 => by
    rw [← h0, zero_mul] at hPV; exact lt_irrefl _ hPV
  have hV : 0 < ∑ s, ‖v s‖ ^ 2 := lt_of_le_of_ne hV0 fun h0 => by
    rw [← h0, mul_zero] at hPV; exact lt_irrefl _ hPV
  set r : ℝ := (√(∑ s, ‖p s‖ ^ 2))⁻¹ with hr
  set t : ℝ := (√(∑ s, ‖v s‖ ^ 2))⁻¹ with ht
  have hr0 : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hP)
  have ht0 : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr hV)
  have hr2 : r ^ 2 * ∑ s, ‖p s‖ ^ 2 = 1 := by
    rw [hr, inv_pow, Real.sq_sqrt hP0, inv_mul_cancel₀ hP.ne']
  have ht2 : t ^ 2 * ∑ s, ‖v s‖ ^ 2 = 1 := by
    rw [ht, inv_pow, Real.sq_sqrt hV0, inv_mul_cancel₀ hV.ne']
  refine near_unit (p := (r : ℂ) • p) (v := (t : ℂ) • v) (m := r * t * m) he0 he
    (mul_pos (mul_pos hr0 ht0) h.mass_pos) ?_ (scaled_unit hP) (scaled_unit hV) h.left_unit h.right_unit ?_ ?_
  · have e1 : (1 : ℝ) = (r ^ 2 * t ^ 2) * ((∑ s, ‖p s‖ ^ 2) * ∑ s, ‖v s‖ ^ 2) := by
      calc (1 : ℝ) = (r ^ 2 * ∑ s, ‖p s‖ ^ 2) * (t ^ 2 * ∑ s, ‖v s‖ ^ 2) := by rw [hr2, ht2, one_mul]
        _ = _ := by ring
    calc (1 : ℝ) = (r ^ 2 * t ^ 2) * ((∑ s, ‖p s‖ ^ 2) * ∑ s, ‖v s‖ ^ 2) := e1
      _ ≤ (r ^ 2 * t ^ 2) * ((1 + e) * m ^ 2) := mul_le_mul_of_nonneg_left tot (by positivity)
      _ = _ := by ring
  · rw [threeWay_smul, Matrix.smul_mulVec, h.left_eq, smul_smul]
    push_cast; rfl
  · rw [threeWay_smul, Matrix.conjTranspose_smul, Matrix.smul_mulVec, h.right_eq, smul_smul]
    congr 1
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast; rfl

/-- **The twelve special directions.** Either a corner, `(1, 0, 0)`, `(0, 1, 0)` or `(0, 0, 1)`, or an even spread,
`(a, b, c)/√3` with three cube roots of one `a`, `b`, `c`. The 27 spreads are nine directions, because a common factor
of the three entries does not change a direction. -/
def CornerOrSpread (w : ZMod 3 → ℂ) : Prop :=
  (∃ i, w = Pi.single i 1) ∨ ∃ c : ZMod 3 → ℂ, (∀ k, c k ^ 3 = 1) ∧ ∀ k, w k = c k / (√3 : ℝ)

/-- Each labelled direction is a corner or an even spread. -/
private theorem special_special (l : Option (ZMod 3)) (i : ZMod 3) : CornerOrSpread (special l i) := by
  cases l with
  | none => exact .inl ⟨i, rfl⟩
  | some α =>
    have z : ∀ a : ZMod 3, a + a + a = 0 := by decide
    refine .inr ⟨fun k => chi (-(i * k + α * k ^ 2)), fun k => ?_, fun k => ?_⟩
    · rw [pow_succ, pow_two, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, z, AddChar.map_zero_eq_one]
    · simp only [special, turn, Matrix.of_apply]
      rw [star_div₀, star_root_three, chi_star]

/-- Two cube roots of one are equal, or the real part of the one times the conjugate of the other is `-1/2`. -/
private theorem cube_roots {a b : ℂ} (ha : a ^ 3 = 1) (hb : b ^ 3 = 1) :
    a = b ∨ (a * star b).re = -(1 / 2) := by
  have na : ‖a‖ = 1 := Complex.norm_eq_one_of_pow_eq_one ha three_ne_zero
  have nb : ‖b‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hb three_ne_zero
  have ea : a * star a = 1 := by rw [← sq_norm_star, na]; norm_num
  have eb : b * star b = 1 := by rw [← sq_norm_star, nb]; norm_num
  have h : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by linear_combination ha - hb
  rcases mul_eq_zero.mp h with h1 | h1
  · exact .inl (sub_eq_zero.mp h1)
  · right
    have h2 : a * star b + star (a * star b) = -1 := by
      rw [star_mul', star_star]
      linear_combination (star a * star b) * h1 - (a * star b + b * star b) * ea - (star a * b + 1) * eb
    have h3 := congrArg Complex.re h2
    rw [Complex.star_def, Complex.add_re, Complex.conj_re] at h3
    simp only [Complex.neg_re, Complex.one_re] at h3
    rw [Complex.star_def]
    linarith

/-- Three cube roots of one are equal, or the square of their sum is three or zero. -/
private theorem three_cube_roots {a b c : ℂ} (ha : a ^ 3 = 1) (hb : b ^ 3 = 1) (hc : c ^ 3 = 1) :
    (a = b ∧ b = c) ∨ ‖a + b + c‖ ^ 2 = 3 ∨ ‖a + b + c‖ ^ 2 = 0 := by
  have n : ∀ {z : ℂ}, z ^ 3 = 1 → z.re * z.re + z.im * z.im = 1 := fun {z} hz => by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, Complex.norm_eq_one_of_pow_eq_one hz three_ne_zero, one_pow]
  have na := n ha
  have nb := n hb
  have nc := n hc
  have hs : ‖a + b + c‖ ^ 2 = 3 + 2 * ((a.re * b.re + a.im * b.im) + (b.re * c.re + b.im * c.im) +
      (a.re * c.re + a.im * c.im)) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im]
    linear_combination na + nb + nc
  have r : ∀ u v : ℂ, (u * star v).re = u.re * v.re + u.im * v.im := fun u v => by
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [hs]
  rcases cube_roots ha hb with rfl | h1
  · rcases cube_roots ha hc with rfl | h2
    · exact .inl ⟨rfl, rfl⟩
    · right; left; rw [r] at h2; linarith
  · rcases cube_roots hb hc with rfl | h2
    · right; left; rw [r] at h1; linarith
    · rcases cube_roots ha hc with rfl | h3
      · right; left; rw [r] at h1 h2; linarith
      · right; right; rw [r] at h1 h2 h3; linarith

/-- **Two of the twelve directions are the same, at right angles, or have an overlap whose square is one third.** The
same means up to a common factor of absolute value one. For the corners and the even spreads `w` and `w'` the overlap is
the sum of the products of the conjugate of `w k` with `w' k`. -/
theorem twelve_directions_overlap {w w' : ZMod 3 → ℂ} (h : CornerOrSpread w) (h' : CornerOrSpread w') :
    (∃ c : ℂ, ‖c‖ = 1 ∧ ∀ k, w' k = c * w k) ∨ ‖∑ k, star (w k) * w' k‖ ^ 2 = 1 / 3 ∨
      ‖∑ k, star (w k) * w' k‖ ^ 2 = 0 := by
  have single_left : ∀ (i : ZMod 3) (u : ZMod 3 → ℂ),
      ∑ k, star ((Pi.single i 1 : ZMod 3 → ℂ) k) * u k = u i := special_corner
  have spread_norm : ∀ {c : ZMod 3 → ℂ}, (∀ k, c k ^ 3 = 1) → ∀ k, ‖c k / (√3 : ℝ)‖ ^ 2 = 1 / 3 := by
    intro c hc k
    rw [norm_div, div_pow, Complex.norm_eq_one_of_pow_eq_one (hc k) three_ne_zero, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num), one_pow]
  rcases h with ⟨i, rfl⟩ | ⟨c, hc, hw⟩ <;> rcases h' with ⟨j, rfl⟩ | ⟨c', hc', hw'⟩
  · rcases eq_or_ne i j with rfl | hij
    · exact .inl ⟨1, norm_one, fun k => (one_mul _).symm⟩
    · right; right
      rw [single_left, Pi.single_eq_of_ne hij]
      norm_num
  · right; left
    rw [single_left, hw', spread_norm hc']
  · right; left
    have e : ∑ k, star (w k) * (Pi.single j 1 : ZMod 3 → ℂ) k = star (w j) := by
      rw [sum_eq_single j]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h0; exact absurd (mem_univ _) h0
    rw [e, norm_star, hw, spread_norm hc]
  · have cc : ∀ k, (star (c k) * c' k) ^ 3 = 1 := fun k => by
      rw [mul_pow, ← star_pow, hc, hc', star_one, one_mul]
    have e : ∑ k, star (w k) * w' k = (∑ k, star (c k) * c' k) / 3 := by
      rw [sum_div]
      refine sum_congr rfl fun k _ => ?_
      rw [hw, hw', star_div₀, star_root_three, div_mul_div_comm, root_three_mul]
    rcases three_cube_roots (cc 0) (cc 1) (cc 2) with ⟨h1, h2⟩ | h1
    · left
      refine ⟨star (c 0) * c' 0, ?_, fun k => ?_⟩
      · exact Complex.norm_eq_one_of_pow_eq_one (cc 0) three_ne_zero
      · have h3 : star (c 0) * c' 0 = star (c k) * c' k := by
          fin_cases k
          · rfl
          · exact h1
          · exact h1.trans h2
        have h4 : c k * star (c k) = 1 := by
          rw [← sq_norm_star, Complex.norm_eq_one_of_pow_eq_one (hc k) three_ne_zero]; norm_num
        rw [h3, hw, hw']
        linear_combination (-(c' k) / (√3 : ℝ)) * h4
    · right
      rw [e, norm_div, div_pow, sum3]
      have : ‖(3 : ℂ)‖ ^ 2 = 9 := by norm_num
      rw [this]
      rcases h1 with h1 | h1 <;> rw [h1]
      · left; norm_num
      · right; norm_num

section Lines

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- What is left of a unit vector without its part along another one. -/
private theorem rest_norm {w x : E} (hw : ‖w‖ = 1) (hx : ‖x‖ = 1) :
    ‖x - inner ℂ w x • w‖ ^ 2 = 1 - ‖inner ℂ w x‖ ^ 2 := by
  rw [@norm_sub_sq ℂ, norm_smul, inner_smul_right, hw, hx, mul_one, one_pow, ← inner_conj_symm x w,
    RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  ring

/-- If `x` is near the line of `w`, its overlap with any unit vector is at most a little more than that of `w`. -/
private theorem step_line {w x z : E} {η : ℝ} (hw : ‖w‖ = 1) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (h0 : 0 ≤ η)
    (h : 1 - ‖inner ℂ w x‖ ^ 2 ≤ η ^ 2) : ‖inner ℂ x z‖ ≤ ‖inner ℂ w z‖ + η := by
  have r := rest_norm hw hx
  have r1 : ‖x - inner ℂ w x • w‖ ≤ η := abs_le_of_sq_le_sq' (by rw [r]; exact h) h0 |>.2
  have c1 : ‖inner ℂ w x‖ ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) w x
    rwa [hw, hx, one_mul] at this
  have e : inner ℂ x z = star (inner ℂ w x) * inner ℂ w z + inner ℂ (x - inner ℂ w x • w) z := by
    rw [inner_sub_left, inner_smul_left]
    simp
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) c1
  · refine (norm_inner_le_norm _ _).trans ?_
    rwa [hz, mul_one]

/-- Vectors near two lines have an overlap at most a little more than that of the lines. -/
private theorem far_lines {w w' x x' : E} {η η' : ℝ} (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1) (hx : ‖x‖ = 1)
    (hx' : ‖x'‖ = 1) (h0 : 0 ≤ η) (h0' : 0 ≤ η') (h : 1 - ‖inner ℂ w x‖ ^ 2 ≤ η ^ 2)
    (h' : 1 - ‖inner ℂ w' x'‖ ^ 2 ≤ η' ^ 2) : ‖inner ℂ x x'‖ ≤ ‖inner ℂ w w'‖ + (η + η') := by
  have s1 := step_line hw hx hx' h0 h
  have s2 := step_line hw' hx' hw h0' h'
  rw [norm_inner_symm x' w, norm_inner_symm w' w] at s2
  linarith

/-- Two vectors near the same line are near each other. -/
private theorem close_lines {w x x' : E} {η η' : ℝ} (hw : ‖w‖ = 1) (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1)
    (h0 : 0 ≤ η) (h0' : 0 ≤ η') (h : 1 - ‖inner ℂ w x‖ ^ 2 ≤ η ^ 2) (h' : 1 - ‖inner ℂ w x'‖ ^ 2 ≤ η' ^ 2) :
    1 - ‖inner ℂ x x'‖ ^ 2 ≤ (η + η') ^ 2 := by
  have r := rest_norm hw hx
  have r' := rest_norm hw hx'
  set a := ‖x - inner ℂ w x • w‖ with ha
  set b := ‖x' - inner ℂ w x' • w‖ with hb
  have a0 : 0 ≤ a := norm_nonneg _
  have b0 : 0 ≤ b := norm_nonneg _
  have a1 : a ≤ η := abs_le_of_sq_le_sq' (by rw [r]; exact h) h0 |>.2
  have b1 : b ≤ η' := abs_le_of_sq_le_sq' (by rw [r']; exact h') h0' |>.2
  have ww : inner ℂ w w = 1 := by rw [inner_self_eq_norm_sq_to_K, hw]; norm_num
  have e : star (inner ℂ w x) * inner ℂ w x' =
      inner ℂ x x' - inner ℂ (x - inner ℂ w x • w) (x' - inner ℂ w x' • w) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
      inner_smul_right, ww, ← inner_conj_symm x w]
    simp only [Complex.star_def]
    ring
  have q : ‖inner ℂ w x‖ * ‖inner ℂ w x'‖ ≤ ‖inner ℂ x x'‖ + a * b := by
    calc _ = ‖star (inner ℂ w x) * inner ℂ w x'‖ := by rw [norm_mul, norm_star]
      _ ≤ ‖inner ℂ x x'‖ + ‖inner ℂ (x - inner ℂ w x • w) (x' - inner ℂ w x' • w)‖ := by
          rw [e]; exact norm_sub_le _ _
      _ ≤ _ := by gcongr; exact norm_inner_le_norm _ _
  have C0 := norm_nonneg (inner ℂ w x)
  have C0' := norm_nonneg (inner ℂ w x')
  have Q0 := norm_nonneg (inner ℂ x x')
  have c1 : ‖inner ℂ w x‖ ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) w x
    rwa [hw, hx, one_mul] at this
  have c1' : ‖inner ℂ w x'‖ ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) w x'
    rwa [hw, hx', one_mul] at this
  generalize ‖inner ℂ w x‖ = C at *
  generalize ‖inner ℂ w x'‖ = C' at *
  generalize ‖inner ℂ x x'‖ = Q at *
  have ab : (a + b) ^ 2 ≤ (η + η') ^ 2 := pow_le_pow_left₀ (add_nonneg a0 b0) (add_le_add a1 b1) 2
  refine le_trans ?_ ab
  have p1 : (C * C') ^ 2 = (1 - a ^ 2) * (1 - b ^ 2) := by rw [r, r']; ring
  have p2 : C * C' ≤ 1 := (mul_le_of_le_one_left C0' c1).trans c1'
  have p3 : 0 ≤ a * b := mul_nonneg a0 b0
  have p4 : 0 ≤ C * C' := mul_nonneg C0 C0'
  rcases le_or_gt (a * b) (C * C') with h1 | h1
  · have h2 : (C * C' - a * b) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h3 : (C * C') * (a * b) ≤ a * b := mul_le_of_le_one_left p3 p2
    nlinarith [sq_nonneg (a * b)]
  · have h2 : (C * C') ^ 2 < (a * b) ^ 2 := pow_lt_pow_left₀ h1 p4 two_ne_zero
    nlinarith [sq_nonneg Q]

end Lines

/-- The inner product as a sum. -/
private theorem inner_as_sum (f g : ZMod 3 → ℂ) :
    inner ℂ (WithLp.toLp 2 f : EuclideanSpace ℂ (ZMod 3)) (WithLp.toLp 2 g) = ∑ k, star (f k) * g k := by
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct]
  exact sum_congr rfl fun k _ => by rw [Pi.star_apply, mul_comm]

/-- The length of a unit vector. -/
private theorem norm_one_of_sum {f : ZMod 3 → ℂ} (h : ∑ k, ‖f k‖ ^ 2 = 1) :
    ‖(WithLp.toLp 2 f : EuclideanSpace ℂ (ZMod 3))‖ = 1 := by
  have h1 := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 f : EuclideanSpace ℂ (ZMod 3))
  have h2 : ∑ k, ‖(WithLp.toLp 2 f : EuclideanSpace ℂ (ZMod 3)) k‖ ^ 2 = 1 := h
  rw [h2] at h1
  nlinarith [norm_nonneg (WithLp.toLp 2 f : EuclideanSpace ℂ (ZMod 3))]

/-- Each of the twelve directions is a unit vector. -/
private theorem special_unit {w : ZMod 3 → ℂ} (h : CornerOrSpread w) : ∑ k, ‖w k‖ ^ 2 = 1 := by
  rcases h with ⟨i, rfl⟩ | ⟨c, hc, hw⟩
  · rw [sum_eq_single i]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h0; exact absurd (mem_univ _) h0
  · have : ∀ k, ‖w k‖ ^ 2 = 1 / 3 := fun k => by
      rw [hw, norm_div, div_pow, Complex.norm_eq_one_of_pow_eq_one (hc k) three_ne_zero, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num), one_pow]
    rw [sum3, this, this, this]; norm_num

/-- **A family that is far heavier than the other two points near one of twelve directions.** Take a table
`threeWay p v` for which the squares of the two lighter masses add up to at most `e` times the square of the heaviest
one, with `e ≤ 1/1600`. Whatever the couplings `p` and the Higgs values `v`, the left-handed direction `x` of the
heaviest family has an overlap with a corner or an even spread whose square is at least `1 - (3e/5)²`. -/
theorem three_way_heavy_direction {p v x y : ZMod 3 → ℂ} {e m : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 1600)
    (h : HeaviestFamily (threeWay p v) e m x y) :
    ∃ w, CornerOrSpread w ∧ 1 - ‖∑ i, star (w i) * x i‖ ^ 2 ≤ (3 / 5 * e) ^ 2 := by
  obtain ⟨l, i, hi⟩ := near_special he0 he h
  exact ⟨special l i, special_special l i, hi⟩

/-- Three cube roots of one are a common factor times the values of a quadratic exponent. -/
private theorem quadratic_exponent {c : ZMod 3 → ℂ} (hc : ∀ k, c k ^ 3 = 1) :
    ∃ (g : ℂ) (a b : ZMod 3), ∀ k, c k = g * chi (a * k ^ 2 + b * k) := by
  have root : ∀ z : ℂ, z ^ 3 = 1 → ∃ n : ZMod 3, z = chi n := by
    intro z hz
    have hω : IsPrimitiveRoot (chi 1) 3 := by
      have h1 := Complex.isPrimitiveRoot_exp 3 three_ne_zero
      have h2 : chi ((1 : ℤ) : ZMod 3) = Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) / (3 : ℕ)) :=
        ZMod.stdAddChar_coe 1
      rw [Int.cast_one, Int.cast_one, mul_one] at h2
      rwa [h2]
    obtain ⟨n, -, hn⟩ := hω.eq_pow_of_pow_eq_one hz
    exact ⟨n, by rw [← hn, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]⟩
  have c0 : c 0 * star (c 0) = 1 := by
    rw [← sq_norm_star, Complex.norm_eq_one_of_pow_eq_one (hc 0) three_ne_zero]; norm_num
  obtain ⟨n1, h1⟩ := root (star (c 0) * c 1) (by rw [mul_pow, ← star_pow, hc, hc, star_one, one_mul])
  obtain ⟨n2, h2⟩ := root (star (c 0) * c 2) (by rw [mul_pow, ← star_pow, hc, hc, star_one, one_mul])
  have z1 : ∀ n1 n2 : ZMod 3, (-(n1 + n2)) * 1 ^ 2 + (n2 - n1) * 1 = n1 := by decide
  have z2 : ∀ n1 n2 : ZMod 3, (-(n1 + n2)) * 2 ^ 2 + (n2 - n1) * 2 = n2 := by decide
  have z0 : ∀ a b : ZMod 3, a * 0 ^ 2 + b * 0 = 0 := by decide
  refine ⟨c 0, -(n1 + n2), n2 - n1, fun k => ?_⟩
  fin_cases k
  · change c 0 = c 0 * chi (_ * 0 ^ 2 + _ * 0)
    rw [z0, AddChar.map_zero_eq_one, mul_one]
  · change c 1 = c 0 * chi (_ * 1 ^ 2 + _ * 1)
    rw [z1, ← h1]; linear_combination (-(c 1)) * c0
  · change c 2 = c 0 * chi (_ * 2 ^ 2 + _ * 2)
    rw [z2, ← h2]; linear_combination (-(c 2)) * c0

/-- **Each of the twelve directions occurs.** For a corner or an even spread `w` there are couplings `p` and Higgs
values `v` for which the table `threeWay p v` has the entries `w i * w j`. Its heaviest family points exactly along `w`,
and the other two have no mass. -/
theorem three_way_every_direction {w : ZMod 3 → ℂ} (h : CornerOrSpread w) :
    ∃ p v, (∀ i j, threeWay p v i j = w i * w j) ∧ HeaviestFamily (threeWay p v) 0 1 w (star w) := by
  have unit := special_unit h
  have done : ∀ p v : ZMod 3 → ℂ, (∀ i j, threeWay p v i j = w i * w j) →
      HeaviestFamily (threeWay p v) 0 1 w (star w) := by
    intro p v hM
    have self := sum_self unit
    refine ⟨one_pos, unit, by simpa only [Pi.star_apply, norm_star] using unit, ?_, ?_, ?_⟩
    · ext i
      simp only [Matrix.mulVec, dotProduct, hM, Pi.star_apply, Complex.ofReal_one, one_smul]
      simp only [mul_assoc]
      rw [← mul_sum, self, mul_one]
    · ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, hM, star_mul', Complex.ofReal_one,
        one_smul, Pi.star_apply]
      calc _ = star (w j) * ∑ i, w i * star (w i) := by
            rw [mul_sum]
            exact sum_congr rfl fun i _ => by ring
        _ = _ := by rw [self, mul_one]
    · simp only [hM, norm_mul, mul_pow]
      rw [← sum_mul_sum, unit]
      norm_num
  rcases h with ⟨i, rfl⟩ | ⟨c, hc, hw⟩
  · refine ⟨Pi.single 0 1, Pi.single (-(i + i)) 1, ?_, done _ _ ?_⟩ <;>
    · intro a b
      simp only [threeWay, Matrix.of_apply, Pi.single_apply]
      have z : ∀ a b i : ZMod 3, (b - a = 0 ∧ -(a + b) = -(i + i)) ↔ (a = i ∧ b = i) := by decide
      rw [ite_zero_mul_ite_zero, ite_zero_mul_ite_zero]
      simp only [z a b i]
  · obtain ⟨g, α, β, hg⟩ := quadratic_exponent hc
    refine ⟨fun s => g * chi (-(α * s ^ 2)) / (√3 : ℝ), fun t => g * chi (-(α * t ^ 2) - β * t) / (√3 : ℝ), ?_,
      done _ _ ?_⟩ <;>
    · intro a b
      have z : ∀ α β a b : ZMod 3, -(α * (b - a) ^ 2) + (-(α * (-(a + b)) ^ 2) - β * (-(a + b))) =
          (α * a ^ 2 + β * a) + (α * b ^ 2 + β * b) := by decide
      have e : chi (-(α * (b - a) ^ 2)) * chi (-(α * (-(a + b)) ^ 2) - β * (-(a + b))) =
          chi (α * a ^ 2 + β * a) * chi (α * b ^ 2 + β * b) := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, z]
      simp only [threeWay, Matrix.of_apply]
      rw [hw, hw, hg, hg]
      linear_combination (g * g / ((√3 : ℝ) * (√3 : ℝ))) * e

/-- **Two such tables are almost perfectly paired or badly mismatched.** Take one table for each of two kinds of quarks,
each with a heaviest family as in `three_way_heavy_direction`; the couplings and the Higgs values of the two tables may
be different. One minus the squared overlap of the two heavy left-handed directions, the mismatch, is at most
`(3(e + e')/5)²` or at least `2/3 - (e + e')`. For the quarks the mismatch is `1 - |V_tb|² = |V_ub|² + |V_cb|²`, the
share of its changes in which a top quark turns into a quark other than the bottom (read in, not formalised). -/
theorem three_way_mixing {p v x y p' v' x' y' : ZMod 3 → ℂ} {e e' m m' : ℝ} (he0 : 0 ≤ e)
    (he : e ≤ 1 / 1600) (he0' : 0 ≤ e') (he' : e' ≤ 1 / 1600) (h : HeaviestFamily (threeWay p v) e m x y)
    (h' : HeaviestFamily (threeWay p' v') e' m' x' y') :
    1 - ‖∑ i, star (x i) * x' i‖ ^ 2 ≤ (3 / 5 * (e + e')) ^ 2 ∨
      2 / 3 - (e + e') ≤ 1 - ‖∑ i, star (x i) * x' i‖ ^ 2 := by
  obtain ⟨l, i, hi⟩ := near_special he0 he h
  obtain ⟨l', i', hi'⟩ := near_special he0' he' h'
  have sw := special_special l i
  have sw' := special_special l' i'
  generalize special l i = w at *
  generalize special l' i' = w' at *
  have ux := norm_one_of_sum h.left_unit
  have ux' := norm_one_of_sum h'.left_unit
  have uw := norm_one_of_sum (special_unit sw)
  have uw' := norm_one_of_sum (special_unit sw')
  have n0 : (0 : ℝ) ≤ 3 / 5 * e := by positivity
  have n0' : (0 : ℝ) ≤ 3 / 5 * e' := by positivity
  rcases twelve_directions_overlap sw sw' with ⟨c, hc, hcw⟩ | hov
  · left
    have hi2 : 1 - ‖∑ k, star (w k) * x' k‖ ^ 2 ≤ (3 / 5 * e') ^ 2 := by
      have e1 : ∑ k, star (w' k) * x' k = star c * ∑ k, star (w k) * x' k := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by rw [hcw, star_mul']; ring
      rwa [e1, norm_mul, norm_star, hc, one_mul] at hi'
    rw [← inner_as_sum] at hi hi2 ⊢
    have := close_lines uw ux ux' n0 n0' hi hi2
    rwa [← mul_add] at this
  · right
    replace hov : ‖∑ k, star (w k) * w' k‖ ^ 2 ≤ 1 / 3 := by
      rcases hov with h1 | h1 <;> rw [h1]
      norm_num
    rw [← inner_as_sum] at hi hi' hov ⊢
    have key := far_lines uw uw' ux ux' n0 n0' hi hi'
    rw [← mul_add] at key
    have q0 := norm_nonneg (inner ℂ (WithLp.toLp 2 w : EuclideanSpace ℂ (ZMod 3)) (WithLp.toLp 2 w'))
    have Q0 := norm_nonneg (inner ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ (ZMod 3)) (WithLp.toLp 2 x'))
    generalize ‖inner ℂ (WithLp.toLp 2 w : EuclideanSpace ℂ (ZMod 3)) (WithLp.toLp 2 w')‖ = q at *
    generalize ‖inner ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ (ZMod 3)) (WithLp.toLp 2 x')‖ = Q at *
    have q1 : q ≤ 29 / 50 := by nlinarith
    have s0 : 0 ≤ e + e' := by linarith
    have s1 : (e + e') * (e + e') ≤ (e + e') * (1 / 800) := mul_le_mul_of_nonneg_left (by linarith) s0
    have s2 : q * (e + e') ≤ 29 / 50 * (e + e') := mul_le_mul_of_nonneg_right q1 s0
    have s3 : Q ^ 2 ≤ (q + 3 / 5 * (e + e')) ^ 2 := pow_le_pow_left₀ Q0 key 2
    nlinarith

/-- **With masses like those of the quarks, the mismatch is below one in a million or above six in ten.** Let the
squares of the two lighter masses of each kind add up to at most `1/1600` of the square of the heaviest one. In nature
the ratio is about `1/2900` for the bottom quark's kind and smaller for the top quark's kind, and the measured mismatch,
about 18 in 10,000, lies in the gap. So two tables of this kind cannot give both the masses and the mixing of the
quarks. -/
theorem three_way_mixing_gap {p v x y p' v' x' y' : ZMod 3 → ℂ} {m m' : ℝ}
    (h : HeaviestFamily (threeWay p v) (1 / 1600) m x y)
    (h' : HeaviestFamily (threeWay p' v') (1 / 1600) m' x' y') :
    1 - ‖∑ i, star (x i) * x' i‖ ^ 2 < 1 / 1000000 ∨ 3 / 5 < 1 - ‖∑ i, star (x i) * x' i‖ ^ 2 := by
  rcases three_way_mixing (by norm_num) le_rfl (by norm_num) le_rfl h h' with h1 | h1
  · left; exact h1.trans_lt (by norm_num)
  · right; exact lt_of_lt_of_le (by norm_num) h1

end ThreeWay

/-! ### A sign change and an element of order three give every shear along `e₁`

Let `F` be a commutative ring with an involution `star` and an element `ω` with `ω² + ω + 1 = 0` and `star ω = ω²`,
for instance `ℂ` with `ω = e^{2πi/3}`. In the basis `e₁, e₂, u, f₂, f₁` (indices `0, …, 4`) take the Hermitian form
`h(v, w) = Σ v_i star(w_{4−i})`, whose Gram matrix `antiDiag5` is antidiagonal; on `ℤ[ω]⁵` it is `H ⊕ H ⊕ ⟨1⟩`, of
signature `(3, 2)` over `ℂ`. The group `Γ` (`eisSU`) consists of the matrices `A + Bω` with whole-number `A` and `B`
that preserve `h` and have determinant one; over `ℂ` it is the special unitary group of the lattice `ℤ[ω]⁵` with this
form.

Over `ℤ[ω]` the form is diagonal: `b₁ = −ωe₁ + f₁`, `b₂ = −ωe₂ + f₂`, `b₃ = u`, `b₄ = −ω²e₁ − f₁`, `b₅ = −ω²e₂ − f₂`
is a basis of `ℤ[ω]⁵` with Gram matrix `diag(1, 1, 1, −1, −1)` (`noShuffle_diagonal`). In that basis take the sign
changes `s₁ = diag(1, 1, 1, −1, −1)` and `s₂ = diag(1, −1, −1, 1, 1)` and the elements `t₁ = diag(1, 1, 1, ω, ω²)` and
`t₂ = diag(1, ω², ω, 1, 1)` of order three; all four lie in `Γ` (`noShuffle_mem`).

A shear along `e₁` is given by `x = (a₁ + b₁ω)e₂ + (a₂ + b₂ω)u + (a₃ + b₃ω)f₂` and `z = c + dω` with
`z + star z = h(x, x)`: it fixes `e₁`, sends each `v` among `e₂, u, f₂` to `v − h(v, x)e₁`, and sends `f₁` to
`f₁ + x − ze₁`. A subgroup of `GL₅(F)` normalised by `Γ` that contains `s₁` or `s₂`, and `t₁` or `t₂`, contains every
such shear (`shear_mem_of_signs`); so a homomorphism from `Γ` that kills `s₁` or `s₂`, and `t₁` or `t₂`, kills every
shear along `e₁` (`shear_ker_of_signs`). The proof takes commutators with explicit elements of `Γ` until it reaches the
shears with `x` one of `e₂, ωe₂, u, ωu, f₂, ωf₂` and the shear with `x = 0` and `z = 1 + 2ω`, which generate all shears
along `e₁`. Every matrix identity used is an identity between whole-number matrices, checked by the kernel.

The sections on generation by shears below show, when `1` and `ω` are independent over `ℤ` (as in `ℂ`), that the
shears along `e₁` generate `Γ` up to the sign change `δ = diag(−1, 1, 1, 1, −1)`: a subgroup of `GL₅(F)` normalised by
`Γ` that contains them contains `g` or `gδ` for each `g ∈ Γ` (`mem_or_flip_of_shears`). So such a homomorphism takes at
most two values, `1` and `f(δ)` (`hom_image_two`). -/

section NoShuffle

open scoped Matrix

/-- The matrix `A + Bω` over `F`, for whole-number matrices `A` and `B`. -/
def eisMat {F : Type*} [CommRing F] (ω : F) (A B : Matrix (Fin 5) (Fin 5) ℤ) : Matrix (Fin 5) (Fin 5) F :=
  Matrix.of fun i j => (A i j : F) + (B i j : F) * ω

/-- The antidiagonal Gram matrix of `h(v, w) = Σ v_i star(w_{4−i})` in the basis `e₁, e₂, u, f₂, f₁`. -/
def antiDiag5 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 1; 0, 0, 0, 1, 0; 0, 0, 1, 0, 0; 0, 1, 0, 0, 0; 1, 0, 0, 0, 0]

/-- Products of matrices `A + Bω`, as whole-number identities: `ω² = −1 − ω`. -/
private theorem eisMat_mul {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    {A B C D : Matrix (Fin 5) (Fin 5) ℤ} :
    eisMat ω A B * eisMat ω C D = eisMat ω (A * C - B * D) (A * D + B * C - B * D) := by
  ext i j
  simp only [eisMat, Matrix.mul_apply, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply, Fin.sum_univ_five]
  push_cast
  linear_combination ((B i 0 : F) * D 0 j + (B i 1 : F) * D 1 j + (B i 2 : F) * D 2 j + (B i 3 : F) * D 3 j +
    (B i 4 : F) * D 4 j) * hω

/-- The conjugate transpose of `A + Bω`: `star ω = ω² = −1 − ω`. -/
private theorem eisMat_conjTranspose {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) (A B : Matrix (Fin 5) (Fin 5) ℤ) :
    (eisMat ω A B)ᴴ = eisMat ω (Aᵀ - Bᵀ) (-Bᵀ) := by
  ext i j
  simp only [eisMat, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.transpose_apply, star_add, star_mul', star_intCast, hstar]
  push_cast
  linear_combination (B j i : F) * hω

private theorem eisMat_one {F : Type*} [CommRing F] (ω : F) : eisMat ω 1 0 = 1 := by
  ext i j
  simp only [eisMat, Matrix.of_apply, Matrix.zero_apply, Int.cast_zero, zero_mul, add_zero, Matrix.one_apply]
  split_ifs <;> simp

private theorem eisMat_congr {F : Type*} [CommRing F] {ω : F} {A B A' B' : Matrix (Fin 5) (Fin 5) ℤ} (hA : A = A')
    (hB : B = B') : eisMat ω A B = eisMat ω A' B' := by
  rw [hA, hB]

private theorem eisMat_eq_one {F : Type*} [CommRing F] {ω : F} {A B : Matrix (Fin 5) (Fin 5) ℤ} (hA : A = 1)
    (hB : B = 0) : eisMat ω A B = 1 := by
  rw [hA, hB]
  exact eisMat_one ω

/-- **The group `Γ`.** The invertible matrices `A + Bω` with whole-number `A` and `B` that preserve the Hermitian form
with Gram matrix `antiDiag5` and have determinant one. Over `ℂ` with `ω = e^{2πi/3}` it is the special unitary group of
the lattice `ℤ[ω]⁵` with the form `H ⊕ H ⊕ ⟨1⟩`, of signature `(3, 2)`. -/
def eisSU {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (hstar : star ω = ω ^ 2) :
    Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ where
  carrier := {g | (∃ A B, g.val = eisMat ω A B) ∧ g.valᴴ * eisMat ω antiDiag5 0 * g.val = eisMat ω antiDiag5 0 ∧
    g.val.det = 1}
  mul_mem' := by
    rintro x y ⟨⟨A, B, hx⟩, hxu, hxd⟩ ⟨⟨C, D, hy⟩, hyu, hyd⟩
    refine ⟨⟨A * C - B * D, A * D + B * C - B * D, ?_⟩, ?_, ?_⟩
    · show x.val * y.val = eisMat ω (A * C - B * D) (A * D + B * C - B * D)
      rw [hx, hy, eisMat_mul hω]
    · show (x.val * y.val)ᴴ * eisMat ω antiDiag5 0 * (x.val * y.val) = eisMat ω antiDiag5 0
      rw [Matrix.conjTranspose_mul]
      calc y.valᴴ * x.valᴴ * eisMat ω antiDiag5 0 * (x.val * y.val)
          = y.valᴴ * (x.valᴴ * eisMat ω antiDiag5 0 * x.val) * y.val := by simp only [Matrix.mul_assoc]
        _ = eisMat ω antiDiag5 0 := by rw [hxu, hyu]
    · show (x.val * y.val).det = 1
      rw [Matrix.det_mul, hxd, hyd, mul_one]
  one_mem' := by
    refine ⟨⟨1, 0, (eisMat_one ω).symm⟩, ?_, ?_⟩
    · show (1 : Matrix (Fin 5) (Fin 5) F)ᴴ * eisMat ω antiDiag5 0 * 1 = eisMat ω antiDiag5 0
      rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    · exact Matrix.det_one
  inv_mem' := by
    rintro g ⟨⟨A, B, hg⟩, hgu, hgd⟩
    have hJJ : eisMat ω antiDiag5 0 * eisMat ω antiDiag5 0 = (1 : Matrix (Fin 5) (Fin 5) F) := by
      rw [eisMat_mul hω]
      exact eisMat_eq_one (by decide +kernel) (by decide +kernel)
    have hinv : (g⁻¹).val = eisMat ω antiDiag5 0 * g.valᴴ * eisMat ω antiDiag5 0 := by
      apply Units.inv_eq_of_mul_eq_one_left
      calc eisMat ω antiDiag5 0 * g.valᴴ * eisMat ω antiDiag5 0 * g.val
          = eisMat ω antiDiag5 0 * (g.valᴴ * eisMat ω antiDiag5 0 * g.val) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hgu, hJJ]
    have hu1 : g.val * (g⁻¹).val = 1 := Units.mul_inv g
    refine ⟨?_, ?_, ?_⟩
    · rw [hinv, hg, eisMat_conjTranspose hω hstar, eisMat_mul hω, eisMat_mul hω]
      exact ⟨_, _, rfl⟩
    · calc (g⁻¹).valᴴ * eisMat ω antiDiag5 0 * (g⁻¹).val
          = (g⁻¹).valᴴ * (g.valᴴ * eisMat ω antiDiag5 0 * g.val) * (g⁻¹).val := by rw [hgu]
        _ = (g.val * (g⁻¹).val)ᴴ * eisMat ω antiDiag5 0 * (g.val * (g⁻¹).val) := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
        _ = eisMat ω antiDiag5 0 := by rw [hu1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    · have h := congrArg Matrix.det hu1
      rw [Matrix.det_mul, hgd, one_mul, Matrix.det_one] at h
      exact h

private theorem mem_eisSU {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) (g : (Matrix (Fin 5) (Fin 5) F)ˣ) :
    g ∈ eisSU hω hstar ↔ (∃ A B, g.val = eisMat ω A B) ∧
      g.valᴴ * eisMat ω antiDiag5 0 * g.val = eisMat ω antiDiag5 0 ∧ g.val.det = 1 :=
  Iff.rfl

/-- A unit made of two matrices `A + Bω` and `A' + B'ω` whose products are one, as whole-number identities. -/
private def mkGL {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (A B A' B' : Matrix (Fin 5) (Fin 5) ℤ)
    (h : (A * A' - B * B' = 1 ∧ A * B' + B * A' - B * B' = 0) ∧
      (A' * A - B' * B = 1 ∧ A' * B + B' * A - B' * B = 0)) : (Matrix (Fin 5) (Fin 5) F)ˣ where
  val := eisMat ω A B
  inv := eisMat ω A' B'
  val_inv := by
    show eisMat ω A B * eisMat ω A' B' = 1
    rw [eisMat_mul hω, h.1.1, h.1.2]
    exact eisMat_one ω
  inv_val := by
    show eisMat ω A' B' * eisMat ω A B = 1
    rw [eisMat_mul hω, h.2.1, h.2.2]
    exact eisMat_one ω

/-- The determinant of an upper triangular `A + Bω` is the product of its diagonal entries. -/
private theorem det_eisMat_upper {F : Type*} [CommRing F] (ω : F) (A B : Matrix (Fin 5) (Fin 5) ℤ)
    (x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : ℤ) (hA : ∀ i j : Fin 5, j < i → A i j = 0)
    (hB : ∀ i j : Fin 5, j < i → B i j = 0)
    (hd : A 0 0 = x₀ ∧ B 0 0 = y₀ ∧ A 1 1 = x₁ ∧ B 1 1 = y₁ ∧ A 2 2 = x₂ ∧ B 2 2 = y₂ ∧ A 3 3 = x₃ ∧ B 3 3 = y₃ ∧
      A 4 4 = x₄ ∧ B 4 4 = y₄) :
    (eisMat ω A B).det = ((x₀ : F) + y₀ * ω) * ((x₁ : F) + y₁ * ω) * ((x₂ : F) + y₂ * ω) * ((x₃ : F) + y₃ * ω) *
      ((x₄ : F) + y₄ * ω) := by
  obtain ⟨h0, g0, h1, g1, h2, g2, h3, g3, h4, g4⟩ := hd
  rw [Matrix.det_of_isUpperTriangular (M := eisMat ω A B) (fun i j hij => by
      simp only [eisMat, Matrix.of_apply, hA i j hij, hB i j hij, Int.cast_zero, zero_mul, add_zero]),
    Fin.prod_univ_five]
  simp only [eisMat, Matrix.of_apply, h0, g0, h1, g1, h2, g2, h3, g3, h4, g4]

private theorem upper_diag (d : Fin 5 → ℤ) : ∀ i j : Fin 5, j < i → Matrix.diagonal d i j = 0 :=
  fun _ _ hij => Matrix.diagonal_apply_ne d hij.ne'

private theorem upper_zero : ∀ i j : Fin 5, j < i → (0 : Matrix (Fin 5) (Fin 5) ℤ) i j = 0 :=
  fun _ _ _ => rfl

private theorem det_conj {F : Type*} [CommRing F] (P D Q : Matrix (Fin 5) (Fin 5) F) (h : P * Q = 1) :
    (P * D * Q).det = D.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, h, Matrix.det_one, one_mul]

/-- The whole-number part of `s₁`. -/
private def nsS1A : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1, 0, 0, 0, 2; 0, -1, 0, 2, 0; 0, 0, 1, 0, 0; 0, 2, 0, 1, 0; 2, 0, 0, 0, 1]

/-- The `ω`-part of `s₁`. -/
private def nsS1B : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-2, 0, 0, 0, 0; 0, -2, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 2, 0; 0, 0, 0, 0, 2]

/-- The whole-number part of `s₂`. -/
private def nsS2A : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 0, 1, 0, -2, 0; 0, 0, -1, 0, 0; 0, -2, 0, -1, 0; 0, 0, 0, 0, 1]

/-- The `ω`-part of `s₂`. -/
private def nsS2B : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 0; 0, 2, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, -2, 0; 0, 0, 0, 0, 0]

/-- The whole-number part of `t₁`. -/
private def nsT1A : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1, 0, 0, 0, 1; 0, 0, 0, 2, 0; 0, 0, 1, 0, 0; 0, 2, 0, 0, 0; 1, 0, 0, 0, 2]

/-- The `ω`-part of `t₁`. -/
private def nsT1B : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1, 0, 0, 0, -1; 0, -2, 0, 1, 0; 0, 0, 0, 0, 0; 0, 1, 0, 1, 0; -1, 0, 0, 0, 2]

/-- The whole-number part of the inverse of `t₁`. -/
private def nsT1iA : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 2; 0, -1, 0, 1, 0; 0, 0, 1, 0, 0; 0, 1, 0, 2, 0; 2, 0, 0, 0, 0]

/-- The `ω`-part of the inverse of `t₁`. -/
private def nsT1iB : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-2, 0, 0, 0, 1; 0, -1, 0, -1, 0; 0, 0, 0, 0, 0; 0, -1, 0, 2, 0; 1, 0, 0, 0, 1]

/-- The whole-number part of `t₂`. -/
private def nsT2A : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 0, 0, 0, -2, 0; 0, 0, 0, 0, 0; 0, -2, 0, 0, 0; 0, 0, 0, 0, 1]

/-- The `ω`-part of `t₂`. -/
private def nsT2B : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 0; 0, 1, 0, -1, 0; 0, 0, 1, 0, 0; 0, -1, 0, -2, 0; 0, 0, 0, 0, 0]

/-- The whole-number part of the inverse of `t₂`. -/
private def nsT2iA : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 0, 2, 0, -1, 0; 0, 0, -1, 0, 0; 0, -1, 0, -1, 0; 0, 0, 0, 0, 1]

/-- The `ω`-part of the inverse of `t₂`. -/
private def nsT2iB : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 0; 0, 2, 0, 1, 0; 0, 0, -1, 0, 0; 0, 1, 0, -1, 0; 0, 0, 0, 0, 0]

/-- The whole-number part of the unipotent element `k`. -/
private def nsKA : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 0, 1, -1, 0, 0; 0, 0, 1, 1, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]

/-- The `ω`-part of the unipotent element `k`. -/
private def nsKB : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]

/-- The whole-number part of the inverse of the unipotent element `k`. -/
private def nsKiA : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 0, 1, 1, -1, 0; 0, 0, 1, -1, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]

/-- The `ω`-part of the inverse of the unipotent element `k`. -/
private def nsKiB : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 0; 0, 0, 0, -1, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]

/-- The whole-number part of `diag(1, ω, ω, ω, 1)`. -/
private def nsWA : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]

/-- The `ω`-part of `diag(1, ω, ω, ω, 1)`. -/
private def nsWB : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 0]

/-- The whole-number part of the inverse of `diag(1, ω, ω, ω, 1)`. -/
private def nsWiA : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 0, -1, 0, 0, 0; 0, 0, -1, 0, 0; 0, 0, 0, -1, 0; 0, 0, 0, 0, 1]

/-- The `ω`-part of the inverse of `diag(1, ω, ω, ω, 1)`. -/
private def nsWiB : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 0; 0, -1, 0, 0, 0; 0, 0, -1, 0, 0; 0, 0, 0, -1, 0; 0, 0, 0, 0, 0]

/-- The whole-number part of the commutator `s₁ k s₁⁻¹ k⁻¹`. -/
private def nsAA : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 0, 5, 6, -4, 0; 0, 2, 3, -2, 0; 0, 0, -2, 3, 0; 0, 0, 0, 0, 1]

/-- The `ω`-part of the commutator `s₁ k s₁⁻¹ k⁻¹`. -/
private def nsAB : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 0; 0, 2, 4, -4, 0; 0, 0, 0, 0, 0; 0, 4, 4, -2, 0; 0, 0, 0, 0, 0]

/-- The whole-number part of the inverse of the commutator `s₁ k s₁⁻¹ k⁻¹`. -/
private def nsAiA : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 0, 5, -2, 0, 0; 0, -6, 3, 2, 0; 0, -4, 2, 3, 0; 0, 0, 0, 0, 1]

/-- The `ω`-part of the inverse of the commutator `s₁ k s₁⁻¹ k⁻¹`. -/
private def nsAiB : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 0; 0, 2, 0, 4, 0; 0, -4, 0, -4, 0; 0, -4, 0, -2, 0; 0, 0, 0, 0, 0]

/-- The whole-number part of the commutator `t₁ k t₁⁻¹ k⁻¹`. -/
private def nsBA : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 0, 5, 5, -3, 0; 0, 1, 2, -1, 0; 0, 0, -2, 2, 0; 0, 0, 0, 0, 1]

/-- The `ω`-part of the commutator `t₁ k t₁⁻¹ k⁻¹`. -/
private def nsBB : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 0; 0, 2, 4, -3, 0; 0, -1, -1, 1, 0; 0, 3, 2, -1, 0; 0, 0, 0, 0, 0]

/-- The whole-number part of the inverse of the commutator `t₁ k t₁⁻¹ k⁻¹`. -/
private def nsBiA : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 0, 3, -2, 0, 0; 0, -4, 3, 1, 0; 0, -3, 2, 3, 0; 0, 0, 0, 0, 1]

/-- The `ω`-part of the inverse of the commutator `t₁ k t₁⁻¹ k⁻¹`. -/
private def nsBiB : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 0; 0, 1, -1, 3, 0; 0, -2, 1, -4, 0; 0, -3, 1, -2, 0; 0, 0, 0, 0, 0]

/-- The whole-number part of the basis change `diagBasis`. -/
private def nsPA : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 1, 0; 0, 0, 0, 0, 1; 0, 0, 1, 0, 0; 0, 1, 0, 0, -1; 1, 0, 0, -1, 0]

/-- The `ω`-part of the basis change `diagBasis`. -/
private def nsPB : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1, 0, 0, 1, 0; 0, -1, 0, 0, 1; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]

/-- The whole-number part of the inverse of the basis change `diagBasis`. -/
private def nsPiA : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 1; 0, 1, 0, 1, 0; 0, 0, 1, 0, 0; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0]

/-- The `ω`-part of the inverse of the basis change `diagBasis`. -/
private def nsPiB : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 1; 0, 0, 0, 1, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, 1, 0]

private theorem nsP_mul_inv {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    eisMat ω nsPA nsPB * eisMat ω nsPiA nsPiB = 1 := by
  rw [eisMat_mul hω]
  exact eisMat_eq_one (by decide +kernel) (by decide +kernel)

/-- A matrix `P D P⁻¹`, with `P` the basis change `diagBasis`, has the determinant of `D`. -/
private theorem det_split {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    {A B DA DB : Matrix (Fin 5) (Fin 5) ℤ}
    (h1 : A = (nsPA * DA - nsPB * DB) * nsPiA - (nsPA * DB + nsPB * DA - nsPB * DB) * nsPiB)
    (h2 : B = (nsPA * DA - nsPB * DB) * nsPiB + (nsPA * DB + nsPB * DA - nsPB * DB) * nsPiA -
      (nsPA * DB + nsPB * DA - nsPB * DB) * nsPiB) :
    (eisMat ω A B).det = (eisMat ω DA DB).det := by
  have e : eisMat ω A B = eisMat ω nsPA nsPB * eisMat ω DA DB * eisMat ω nsPiA nsPiB := by
    rw [eisMat_mul hω, eisMat_mul hω]
    exact eisMat_congr h1 h2
  rw [e]
  exact det_conj _ _ _ (nsP_mul_inv hω)

/-- Membership in `Γ` from the whole-number identities that say `A + Bω` preserves the form. -/
private theorem mem_of_ids {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) {g : (Matrix (Fin 5) (Fin 5) F)ˣ} {A B : Matrix (Fin 5) (Fin 5) ℤ}
    (hg : g.val = eisMat ω A B)
    (h1 : ((Aᵀ - Bᵀ) * antiDiag5 - -Bᵀ * 0) * A - ((Aᵀ - Bᵀ) * 0 + -Bᵀ * antiDiag5 - -Bᵀ * 0) * B = antiDiag5)
    (h2 : ((Aᵀ - Bᵀ) * antiDiag5 - -Bᵀ * 0) * B + ((Aᵀ - Bᵀ) * 0 + -Bᵀ * antiDiag5 - -Bᵀ * 0) * A -
      ((Aᵀ - Bᵀ) * 0 + -Bᵀ * antiDiag5 - -Bᵀ * 0) * B = 0)
    (hd : (eisMat ω A B).det = 1) : g ∈ eisSU hω hstar := by
  refine (mem_eisSU hω hstar g).2 ⟨⟨A, B, hg⟩, ?_, ?_⟩
  · rw [hg, eisMat_conjTranspose hω hstar, eisMat_mul hω, eisMat_mul hω]
    exact eisMat_congr h1 h2
  · rw [hg]
    exact hd

/-- **The data of a shear along `e₁`.** The vector `x = (a₁ + b₁ω)e₂ + (a₂ + b₂ω)u + (a₃ + b₃ω)f₂` and the number
`z = c + dω`, with `z + star z = h(x, x)` written out in whole numbers. -/
@[ext] structure ShearData where
  /-- The whole-number part of the coefficient of `e₂`. -/
  a₁ : ℤ
  /-- The `ω`-part of the coefficient of `e₂`. -/
  b₁ : ℤ
  /-- The whole-number part of the coefficient of `u`. -/
  a₂ : ℤ
  /-- The `ω`-part of the coefficient of `u`. -/
  b₂ : ℤ
  /-- The whole-number part of the coefficient of `f₂`. -/
  a₃ : ℤ
  /-- The `ω`-part of the coefficient of `f₂`. -/
  b₃ : ℤ
  /-- The whole-number part of `z`. -/
  c : ℤ
  /-- The `ω`-part of `z`. -/
  d : ℤ
  valid : 2 * c - d = a₂ ^ 2 - a₂ * b₂ + b₂ ^ 2 + 2 * a₁ * a₃ - a₁ * b₃ - a₃ * b₁ + 2 * b₁ * b₃

/-- The whole-number part of the shear matrix. -/
def ShearData.intPart (p : ShearData) : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, p.b₃ - p.a₃, p.b₂ - p.a₂, p.b₁ - p.a₁, -p.c; 0, 1, 0, 0, p.a₁; 0, 0, 1, 0, p.a₂; 0, 0, 0, 1, p.a₃;
    0, 0, 0, 0, 1]

/-- The `ω`-part of the shear matrix. -/
def ShearData.omegaPart (p : ShearData) : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, p.b₃, p.b₂, p.b₁, -p.d; 0, 0, 0, 0, p.b₁; 0, 0, 0, 0, p.b₂; 0, 0, 0, 0, p.b₃; 0, 0, 0, 0, 0]

/-- The data of the product of two shears. -/
def ShearData.mul (p q : ShearData) : ShearData where
  a₁ := p.a₁ + q.a₁
  b₁ := p.b₁ + q.b₁
  a₂ := p.a₂ + q.a₂
  b₂ := p.b₂ + q.b₂
  a₃ := p.a₃ + q.a₃
  b₃ := p.b₃ + q.b₃
  c := p.c + q.c + (q.a₁ * p.a₃ - q.a₁ * p.b₃ + q.b₁ * p.b₃ + q.a₂ * p.a₂ - q.a₂ * p.b₂ + q.b₂ * p.b₂ + q.a₃ * p.a₁ -
    q.a₃ * p.b₁ + q.b₃ * p.b₁)
  d := p.d + q.d + (-q.a₁ * p.b₃ + q.b₁ * p.a₃ - q.a₂ * p.b₂ + q.b₂ * p.a₂ - q.a₃ * p.b₁ + q.b₃ * p.a₁)
  valid := by linear_combination p.valid + q.valid

/-- The data of the inverse shear: `x` becomes `−x` and `z` becomes `star z`. -/
def ShearData.neg (p : ShearData) : ShearData where
  a₁ := -p.a₁
  b₁ := -p.b₁
  a₂ := -p.a₂
  b₂ := -p.b₂
  a₃ := -p.a₃
  b₃ := -p.b₃
  c := p.c - p.d
  d := -p.d
  valid := by linear_combination p.valid

/-- The data of the identity. -/
def ShearData.zero : ShearData := ⟨0, 0, 0, 0, 0, 0, 0, 0, by norm_num⟩

/-- The coordinates `(a₁, b₁, a₂, b₂, a₃, b₃)` of `x`. -/
def ShearData.xVec (p : ShearData) : Fin 6 → ℤ := ![p.a₁, p.b₁, p.a₂, p.b₂, p.a₃, p.b₃]

private theorem zero_intPart : ShearData.zero.intPart = 1 := by decide +kernel

private theorem zero_omegaPart : ShearData.zero.omegaPart = 0 := by decide +kernel

set_option maxHeartbeats 1600000 in
/-- The whole-number part of a product of shears. -/
private theorem shear_mul_int (p q : ShearData) :
    p.intPart * q.intPart - p.omegaPart * q.omegaPart = (p.mul q).intPart := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> simp [ShearData.intPart, ShearData.omegaPart, ShearData.mul] <;> ring

set_option maxHeartbeats 1600000 in
/-- The `ω`-part of a product of shears. -/
private theorem shear_mul_omega (p q : ShearData) :
    p.intPart * q.omegaPart + p.omegaPart * q.intPart - p.omegaPart * q.omegaPart = (p.mul q).omegaPart := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> simp [ShearData.intPart, ShearData.omegaPart, ShearData.mul] <;> ring

set_option maxHeartbeats 1600000 in
/-- The whole-number part of `S(p)ᴴ J = J S(p)⁻¹`. -/
private theorem shear_flip_int (p : ShearData) :
    (p.intPartᵀ - p.omegaPartᵀ) * antiDiag5 - -p.omegaPartᵀ * 0 = antiDiag5 * p.neg.intPart - 0 * p.neg.omegaPart := by
  simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero]
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> simp [ShearData.intPart, ShearData.omegaPart, ShearData.neg, antiDiag5] <;> ring

set_option maxHeartbeats 1600000 in
/-- The `ω`-part of `S(p)ᴴ J = J S(p)⁻¹`. -/
private theorem shear_flip_omega (p : ShearData) :
    (p.intPartᵀ - p.omegaPartᵀ) * 0 + -p.omegaPartᵀ * antiDiag5 - -p.omegaPartᵀ * 0 =
      antiDiag5 * p.neg.omegaPart + 0 * p.neg.intPart - 0 * p.neg.omegaPart := by
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, sub_zero]
  ext i j
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> simp [ShearData.omegaPart, ShearData.neg, antiDiag5]

/-- The whole-number identities behind products of shears and behind `S(p)ᴴ J = J S(p)⁻¹`. -/
private theorem shear_identities (p q : ShearData) :
    p.intPart * q.intPart - p.omegaPart * q.omegaPart = (p.mul q).intPart ∧
      p.intPart * q.omegaPart + p.omegaPart * q.intPart - p.omegaPart * q.omegaPart = (p.mul q).omegaPart ∧
      (p.intPartᵀ - p.omegaPartᵀ) * antiDiag5 - -p.omegaPartᵀ * 0 = antiDiag5 * p.neg.intPart - 0 * p.neg.omegaPart ∧
      (p.intPartᵀ - p.omegaPartᵀ) * 0 + -p.omegaPartᵀ * antiDiag5 - -p.omegaPartᵀ * 0 =
        antiDiag5 * p.neg.omegaPart + 0 * p.neg.intPart - 0 * p.neg.omegaPart :=
  ⟨shear_mul_int p q, shear_mul_omega p q, shear_flip_int p, shear_flip_omega p⟩

private theorem shear_mul_neg (p : ShearData) : p.mul p.neg = ShearData.zero := by
  refine ShearData.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [ShearData.mul, ShearData.neg, ShearData.zero] <;>
    first | ring1 | linear_combination p.valid

private theorem shear_neg_mul (p : ShearData) : p.neg.mul p = ShearData.zero := by
  refine ShearData.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [ShearData.mul, ShearData.neg, ShearData.zero] <;>
    first | ring1 | linear_combination p.valid

private theorem shear_inv_ids (p : ShearData) :
    (p.intPart * p.neg.intPart - p.omegaPart * p.neg.omegaPart = 1 ∧
        p.intPart * p.neg.omegaPart + p.omegaPart * p.neg.intPart - p.omegaPart * p.neg.omegaPart = 0) ∧
      (p.neg.intPart * p.intPart - p.neg.omegaPart * p.omegaPart = 1 ∧
        p.neg.intPart * p.omegaPart + p.neg.omegaPart * p.intPart - p.neg.omegaPart * p.omegaPart = 0) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [(shear_identities p p.neg).1, shear_mul_neg, zero_intPart]
  · rw [(shear_identities p p.neg).2.1, shear_mul_neg, zero_omegaPart]
  · rw [(shear_identities p.neg p).1, shear_neg_mul, zero_intPart]
  · rw [(shear_identities p.neg p).2.1, shear_neg_mul, zero_omegaPart]

private theorem shear_lower (p : ShearData) :
    (∀ i j : Fin 5, j < i → p.intPart i j = 0) ∧ ∀ i j : Fin 5, j < i → p.omegaPart i j = 0 := by
  constructor <;> intro i j hij <;> fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

/-- **The shear `S(p)` along `e₁`**, as a unit: the matrix `A + Bω` with `A = p.intPart` and `B = p.omegaPart`. It
fixes `e₁`, sends each `v` among `e₂, u, f₂` to `v − h(v, x)e₁` and sends `f₁` to `f₁ + x − ze₁`; its inverse is the
shear of `p.neg`. -/
def shearE {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (p : ShearData) :
    (Matrix (Fin 5) (Fin 5) F)ˣ :=
  mkGL hω p.intPart p.omegaPart p.neg.intPart p.neg.omegaPart (shear_inv_ids p)

private theorem shearE_mul {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (p q : ShearData) :
    shearE hω p * shearE hω q = shearE hω (p.mul q) := by
  apply Units.ext
  show eisMat ω p.intPart p.omegaPart * eisMat ω q.intPart q.omegaPart =
    eisMat ω (p.mul q).intPart (p.mul q).omegaPart
  rw [eisMat_mul hω]
  exact eisMat_congr (shear_identities p q).1 (shear_identities p q).2.1

private theorem shearE_inv {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (p : ShearData) :
    (shearE hω p)⁻¹ = shearE hω p.neg := by
  apply Units.ext
  rfl

private theorem shearE_zero {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    shearE hω ShearData.zero = 1 := by
  apply Units.ext
  show eisMat ω ShearData.zero.intPart ShearData.zero.omegaPart = 1
  rw [zero_intPart, zero_omegaPart]
  exact eisMat_one ω

private theorem mem_shearE {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) (p : ShearData) : shearE hω p ∈ eisSU hω hstar := by
  have hflip : (eisMat ω p.intPart p.omegaPart)ᴴ * eisMat ω antiDiag5 0 =
      eisMat ω antiDiag5 0 * eisMat ω p.neg.intPart p.neg.omegaPart := by
    rw [eisMat_conjTranspose hω hstar, eisMat_mul hω, eisMat_mul hω]
    exact eisMat_congr (shear_identities p p).2.2.1 (shear_identities p p).2.2.2
  have hinv : eisMat ω p.neg.intPart p.neg.omegaPart * eisMat ω p.intPart p.omegaPart = 1 :=
    (shearE hω p).inv_val
  refine (mem_eisSU hω hstar _).2 ⟨⟨p.intPart, p.omegaPart, rfl⟩, ?_, ?_⟩
  · show (eisMat ω p.intPart p.omegaPart)ᴴ * eisMat ω antiDiag5 0 * eisMat ω p.intPart p.omegaPart =
      eisMat ω antiDiag5 0
    rw [hflip, Matrix.mul_assoc, hinv, Matrix.mul_one]
  · show (eisMat ω p.intPart p.omegaPart).det = 1
    rw [det_eisMat_upper ω p.intPart p.omegaPart 1 0 1 0 1 0 1 0 1 0 (shear_lower p).1 (shear_lower p).2
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
    norm_num

/-- **The sign change `s₁`**, `diag(1, 1, 1, −1, −1)` in the basis `diagBasis` (`noShuffle_diagonal`). -/
def signOne {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) : (Matrix (Fin 5) (Fin 5) F)ˣ :=
  mkGL hω nsS1A nsS1B nsS1A nsS1B ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- **The sign change `s₂`**, `diag(1, −1, −1, 1, 1)` in the basis `diagBasis` (`noShuffle_diagonal`). -/
def signTwo {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) : (Matrix (Fin 5) (Fin 5) F)ˣ :=
  mkGL hω nsS2A nsS2B nsS2A nsS2B ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- **The element `t₁` of order three**, `diag(1, 1, 1, ω, ω²)` in the basis `diagBasis` (`noShuffle_diagonal`). -/
def rootOne {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) : (Matrix (Fin 5) (Fin 5) F)ˣ :=
  mkGL hω nsT1A nsT1B nsT1iA nsT1iB ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- **The element `t₂` of order three**, `diag(1, ω², ω, 1, 1)` in the basis `diagBasis` (`noShuffle_diagonal`). -/
def rootTwo {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) : (Matrix (Fin 5) (Fin 5) F)ˣ :=
  mkGL hω nsT2A nsT2B nsT2iA nsT2iB ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- The unipotent element `k` of `Γ`: `e₂ ↦ e₂`, `u ↦ u − e₂`, `f₂ ↦ f₂ + ωe₂ + u`. -/
private def nsKu {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (Matrix (Fin 5) (Fin 5) F)ˣ :=
  mkGL hω nsKA nsKB nsKiA nsKiB ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- The element `diag(1, ω, ω, ω, 1)` of `Γ`. -/
private def nsWu {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (Matrix (Fin 5) (Fin 5) F)ˣ :=
  mkGL hω nsWA nsWB nsWiA nsWiB ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- The commutator `s₁ k s₁⁻¹ k⁻¹`. -/
private def nsAu {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (Matrix (Fin 5) (Fin 5) F)ˣ :=
  mkGL hω nsAA nsAB nsAiA nsAiB ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- The commutator `t₁ k t₁⁻¹ k⁻¹`. -/
private def nsBu {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (Matrix (Fin 5) (Fin 5) F)ˣ :=
  mkGL hω nsBA nsBB nsBiA nsBiB ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

private theorem signOne_val {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (signOne hω).val = eisMat ω nsS1A nsS1B :=
  rfl

private theorem signTwo_val {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (signTwo hω).val = eisMat ω nsS2A nsS2B :=
  rfl

private theorem rootOne_val {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (rootOne hω).val = eisMat ω nsT1A nsT1B :=
  rfl

private theorem rootTwo_val {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (rootTwo hω).val = eisMat ω nsT2A nsT2B :=
  rfl

private theorem nsKu_val {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (nsKu hω).val = eisMat ω nsKA nsKB :=
  rfl

private theorem nsWu_val {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (nsWu hω).val = eisMat ω nsWA nsWB :=
  rfl

private theorem nsAu_val {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (nsAu hω).val = eisMat ω nsAA nsAB :=
  rfl

private theorem nsBu_val {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (nsBu hω).val = eisMat ω nsBA nsBB :=
  rfl

private theorem mem_signOne {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) : signOne hω ∈ eisSU hω hstar := by
  refine mem_of_ids hω hstar (signOne_val hω) (by decide +kernel) (by decide +kernel) ?_
  rw [det_split hω (A := nsS1A) (B := nsS1B) (DA := Matrix.diagonal ![1, 1, 1, -1, -1])
      (DB := 0) (by decide +kernel) (by decide +kernel),
    det_eisMat_upper ω (Matrix.diagonal ![1, 1, 1, -1, -1]) 0 1 0 1 0 1 0 (-1) 0 (-1) 0
      (upper_diag _) upper_zero (by decide +kernel)]
  norm_num

private theorem mem_signTwo {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) : signTwo hω ∈ eisSU hω hstar := by
  refine mem_of_ids hω hstar (signTwo_val hω) (by decide +kernel) (by decide +kernel) ?_
  rw [det_split hω (A := nsS2A) (B := nsS2B) (DA := Matrix.diagonal ![1, -1, -1, 1, 1])
      (DB := 0) (by decide +kernel) (by decide +kernel),
    det_eisMat_upper ω (Matrix.diagonal ![1, -1, -1, 1, 1]) 0 1 0 (-1) 0 (-1) 0 1 0 1 0
      (upper_diag _) upper_zero (by decide +kernel)]
  norm_num

private theorem mem_rootOne {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) : rootOne hω ∈ eisSU hω hstar := by
  refine mem_of_ids hω hstar (rootOne_val hω) (by decide +kernel) (by decide +kernel) ?_
  rw [det_split hω (A := nsT1A) (B := nsT1B) (DA := Matrix.diagonal ![1, 1, 1, 0, -1])
      (DB := Matrix.diagonal ![0, 0, 0, 1, -1]) (by decide +kernel) (by decide +kernel),
    det_eisMat_upper ω (Matrix.diagonal ![1, 1, 1, 0, -1]) (Matrix.diagonal ![0, 0, 0, 1, -1]) 1 0 1 0 1 0 0 1 (-1) (-1)
      (upper_diag _) (upper_diag _) (by decide +kernel)]
  push_cast
  linear_combination (-1 : F) * hω

private theorem mem_rootTwo {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) : rootTwo hω ∈ eisSU hω hstar := by
  refine mem_of_ids hω hstar (rootTwo_val hω) (by decide +kernel) (by decide +kernel) ?_
  rw [det_split hω (A := nsT2A) (B := nsT2B) (DA := Matrix.diagonal ![1, -1, 0, 1, 1])
      (DB := Matrix.diagonal ![0, -1, 1, 0, 0]) (by decide +kernel) (by decide +kernel),
    det_eisMat_upper ω (Matrix.diagonal ![1, -1, 0, 1, 1]) (Matrix.diagonal ![0, -1, 1, 0, 0]) 1 0 (-1) (-1) 0 1 1 0 1 0
      (upper_diag _) (upper_diag _) (by decide +kernel)]
  push_cast
  linear_combination (-1 : F) * hω

private theorem nsK_upper : (∀ i j : Fin 5, j < i → nsKA i j = 0) ∧ ∀ i j : Fin 5, j < i → nsKB i j = 0 := by
  constructor <;> intro i j hij <;> fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

private theorem mem_nsKu {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) : nsKu hω ∈ eisSU hω hstar := by
  refine mem_of_ids hω hstar (nsKu_val hω) (by decide +kernel) (by decide +kernel) ?_
  rw [det_eisMat_upper ω nsKA nsKB 1 0 1 0 1 0 1 0 1 0 nsK_upper.1 nsK_upper.2 (by decide +kernel)]
  norm_num

private theorem nsW_upper : (∀ i j : Fin 5, j < i → nsWA i j = 0) ∧ ∀ i j : Fin 5, j < i → nsWB i j = 0 := by
  constructor <;> intro i j hij <;> fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

private theorem mem_nsWu {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) : nsWu hω ∈ eisSU hω hstar := by
  refine mem_of_ids hω hstar (nsWu_val hω) (by decide +kernel) (by decide +kernel) ?_
  rw [det_eisMat_upper ω nsWA nsWB 1 0 0 1 0 1 0 1 1 0 nsW_upper.1 nsW_upper.2 (by decide +kernel)]
  push_cast
  linear_combination (ω - 1) * hω

/-- The basis `b₁, …, b₅` of `noShuffle_diagonal`, as the columns of a matrix. -/
def diagBasis {F : Type*} [CommRing F] (ω : F) : Matrix (Fin 5) (Fin 5) F :=
  eisMat ω nsPA nsPB

/-- **Over `ℤ[ω]` the form is diagonal, and `s₁, s₂, t₁, t₂` are diagonal in the new basis.** The columns of
`diagBasis ω` are `b₁ = −ωe₁ + f₁`, `b₂ = −ωe₂ + f₂`, `b₃ = u`, `b₄ = −ω²e₁ − f₁` and `b₅ = −ω²e₂ − f₂`. Their Gram
matrix is `diag(1, 1, 1, −1, −1)`; the matrix has an inverse of the form `A + Bω` with whole-number `A` and `B`, so it
is a basis of `ℤ[ω]⁵`; and in this basis `s₁ = diag(1, 1, 1, −1, −1)`, `s₂ = diag(1, −1, −1, 1, 1)`,
`t₁ = diag(1, 1, 1, ω, −1 − ω)` and `t₂ = diag(1, −1 − ω, ω, 1, 1)`, where `−1 − ω = ω²`. -/
theorem noShuffle_diagonal {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) :
    (diagBasis ω)ᴴ * eisMat ω antiDiag5 0 * diagBasis ω = eisMat ω (Matrix.diagonal ![1, 1, 1, -1, -1]) 0 ∧
      (∃ A B : Matrix (Fin 5) (Fin 5) ℤ, diagBasis ω * eisMat ω A B = 1 ∧ eisMat ω A B * diagBasis ω = 1) ∧
      (signOne hω).val * diagBasis ω = diagBasis ω * eisMat ω (Matrix.diagonal ![1, 1, 1, -1, -1]) 0 ∧
      (signTwo hω).val * diagBasis ω = diagBasis ω * eisMat ω (Matrix.diagonal ![1, -1, -1, 1, 1]) 0 ∧
      (rootOne hω).val * diagBasis ω =
        diagBasis ω * eisMat ω (Matrix.diagonal ![1, 1, 1, 0, -1]) (Matrix.diagonal ![0, 0, 0, 1, -1]) ∧
      (rootTwo hω).val * diagBasis ω =
        diagBasis ω * eisMat ω (Matrix.diagonal ![1, -1, 0, 1, 1]) (Matrix.diagonal ![0, -1, 1, 0, 0]) := by
  refine ⟨?_, ⟨nsPiA, nsPiB, nsP_mul_inv hω, ?_⟩, ?_, ?_, ?_, ?_⟩
  · show (eisMat ω nsPA nsPB)ᴴ * eisMat ω antiDiag5 0 * eisMat ω nsPA nsPB =
      eisMat ω (Matrix.diagonal ![1, 1, 1, -1, -1]) 0
    rw [eisMat_conjTranspose hω hstar, eisMat_mul hω, eisMat_mul hω]
    exact eisMat_congr (by decide +kernel) (by decide +kernel)
  · show eisMat ω nsPiA nsPiB * eisMat ω nsPA nsPB = 1
    rw [eisMat_mul hω]
    exact eisMat_eq_one (by decide +kernel) (by decide +kernel)
  · show eisMat ω nsS1A nsS1B * eisMat ω nsPA nsPB =
      eisMat ω nsPA nsPB * eisMat ω (Matrix.diagonal ![1, 1, 1, -1, -1]) 0
    rw [eisMat_mul hω, eisMat_mul hω]
    exact eisMat_congr (by decide +kernel) (by decide +kernel)
  · show eisMat ω nsS2A nsS2B * eisMat ω nsPA nsPB =
      eisMat ω nsPA nsPB * eisMat ω (Matrix.diagonal ![1, -1, -1, 1, 1]) 0
    rw [eisMat_mul hω, eisMat_mul hω]
    exact eisMat_congr (by decide +kernel) (by decide +kernel)
  · show eisMat ω nsT1A nsT1B * eisMat ω nsPA nsPB =
      eisMat ω nsPA nsPB * eisMat ω (Matrix.diagonal ![1, 1, 1, 0, -1]) (Matrix.diagonal ![0, 0, 0, 1, -1])
    rw [eisMat_mul hω, eisMat_mul hω]
    exact eisMat_congr (by decide +kernel) (by decide +kernel)
  · show eisMat ω nsT2A nsT2B * eisMat ω nsPA nsPB =
      eisMat ω nsPA nsPB * eisMat ω (Matrix.diagonal ![1, -1, 0, 1, 1]) (Matrix.diagonal ![0, -1, 1, 0, 0])
    rw [eisMat_mul hω, eisMat_mul hω]
    exact eisMat_congr (by decide +kernel) (by decide +kernel)

/-- **`s₁, s₂, t₁, t₂` and every shear along `e₁` lie in `Γ`.** Each preserves the form with Gram matrix
`antiDiag5` and has determinant one; for `s₁, s₂, t₁, t₂` the determinant is read off in the basis `diagBasis`, and a
shear is unipotent upper triangular. -/
theorem noShuffle_mem {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) :
    signOne hω ∈ eisSU hω hstar ∧ signTwo hω ∈ eisSU hω hstar ∧ rootOne hω ∈ eisSU hω hstar ∧
      rootTwo hω ∈ eisSU hω hstar ∧ ∀ p : ShearData, shearE hω p ∈ eisSU hω hstar :=
  ⟨mem_signOne hω hstar, mem_signTwo hω hstar, mem_rootOne hω hstar, mem_rootTwo hω hstar, mem_shearE hω hstar⟩

/-- Conjugating a shear by an element of `Γ` that fixes `e₁`, from whole-number identities. -/
private theorem conj_shear {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (g : (Matrix (Fin 5) (Fin 5) F)ˣ) {A B : Matrix (Fin 5) (Fin 5) ℤ} (hg : g.val = eisMat ω A B)
    (p q : ShearData) (h1 : A * p.intPart - B * p.omegaPart = q.intPart * A - q.omegaPart * B)
    (h2 : A * p.omegaPart + B * p.intPart - B * p.omegaPart = q.intPart * B + q.omegaPart * A - q.omegaPart * B) :
    g * shearE hω p * g⁻¹ = shearE hω q := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  show g.val * eisMat ω p.intPart p.omegaPart = eisMat ω q.intPart q.omegaPart * g.val
  rw [hg, eisMat_mul hω, eisMat_mul hω]
  exact eisMat_congr h1 h2

private theorem conj_mem {F : Type*} [CommRing F] [StarRing F] {ω : F} {hω : ω ^ 2 + ω + 1 = 0}
    {hstar : star ω = ω ^ 2} {N : Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ}
    (hN : ∀ n ∈ N, ∀ g ∈ eisSU hω hstar, g * n * g⁻¹ ∈ N) {g : (Matrix (Fin 5) (Fin 5) F)ˣ}
    (hg : g ∈ eisSU hω hstar) {p q : ShearData} (hp : shearE hω p ∈ N) (h : g * shearE hω p * g⁻¹ = shearE hω q) :
    shearE hω q ∈ N := by
  rw [← h]
  exact hN _ hp g hg

private theorem mul_mem_sh {F : Type*} [CommRing F] {ω : F} {hω : ω ^ 2 + ω + 1 = 0}
    {N : Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ} {p q : ShearData} (hp : shearE hω p ∈ N) (hq : shearE hω q ∈ N) :
    shearE hω (p.mul q) ∈ N := by
  rw [← shearE_mul]
  exact N.mul_mem hp hq

private theorem neg_mem_sh {F : Type*} [CommRing F] {ω : F} {hω : ω ^ 2 + ω + 1 = 0}
    {N : Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ} {p : ShearData} (hp : shearE hω p ∈ N) : shearE hω p.neg ∈ N := by
  rw [← shearE_inv]
  exact N.inv_mem hp

/-- A commutator `n g n⁻¹ g⁻¹` with `n ∈ N` and `g ∈ Γ` lies in `N`. -/
private theorem comm_mem {F : Type*} [CommRing F] [StarRing F] {ω : F} {hω : ω ^ 2 + ω + 1 = 0}
    {hstar : star ω = ω ^ 2} {N : Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ}
    (hN : ∀ n ∈ N, ∀ g ∈ eisSU hω hstar, g * n * g⁻¹ ∈ N) {n g c : (Matrix (Fin 5) (Fin 5) F)ˣ} (hn : n ∈ N)
    (hg : g ∈ eisSU hω hstar) (h : n * g * n⁻¹ * g⁻¹ = c) : c ∈ N := by
  have m : n * (g * n⁻¹ * g⁻¹) ∈ N := N.mul_mem hn (hN _ (N.inv_mem hn) g hg)
  rw [← mul_assoc, ← mul_assoc, h] at m
  exact m

private theorem comm_left_mem {F : Type*} [CommRing F] [StarRing F] {ω : F} {hω : ω ^ 2 + ω + 1 = 0}
    {hstar : star ω = ω ^ 2} {N : Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ}
    (hN : ∀ n ∈ N, ∀ g ∈ eisSU hω hstar, g * n * g⁻¹ ∈ N) {n : (Matrix (Fin 5) (Fin 5) F)ˣ} (hn : n ∈ N)
    {p q : ShearData} (h : n * shearE hω p * n⁻¹ = shearE hω q) : shearE hω (q.mul p.neg) ∈ N :=
  comm_mem hN hn (mem_shearE hω hstar p) (by rw [h, shearE_inv, shearE_mul])

/-- The shear with `x = 0` and `z = m(1 + 2ω)`. -/
private def thetaData (m : ℤ) : ShearData := ⟨0, 0, 0, 0, 0, 0, m, 2 * m, by ring⟩

/-! The data of the shears met along the way. -/

private def nsU0 : ShearData := ⟨0, 0, 1, 0, 0, 0, 0, -1, by norm_num⟩

private def nsE : ShearData := ⟨1, 0, 0, 0, 0, 0, 0, 0, by norm_num⟩

private def nsF0 : ShearData := ⟨0, 0, 0, 0, 1, 0, 0, 0, by norm_num⟩

private def nsQ1 : ShearData := ⟨0, 0, -1, 0, 0, 0, 0, -1, by norm_num⟩

private def nsQ2 : ShearData := ⟨2, 0, -2, 0, 0, 0, 2, 0, by norm_num⟩

private def nsQ3 : ShearData := ⟨0, 0, 0, 1, 0, 0, 0, -1, by norm_num⟩

private def nsQ4 : ShearData := ⟨1, -1, -1, 1, 0, 0, 2, 1, by norm_num⟩

private def nsQa1 : ShearData := ⟨5, 2, 2, 0, 0, 4, 0, 0, by norm_num⟩

private def nsQa2 : ShearData := ⟨-4, -4, -2, 0, 3, -2, 0, 0, by norm_num⟩

private def nsKy1 : ShearData := ⟨-2, -2, 2, 2, 2, 2, 0, 4, by norm_num⟩

private def nsKy2 : ShearData := ⟨-4, -2, 2, 2, 0, 0, 0, -4, by norm_num⟩

private def nsY4 : ShearData := ⟨2, 0, 0, 0, 0, 0, 0, 0, by norm_num⟩

private def nsQb1 : ShearData := ⟨5, 2, 1, -1, 0, 3, 0, 0, by norm_num⟩

private def nsQb2 : ShearData := ⟨-3, -3, -1, 1, 2, -1, 0, 0, by norm_num⟩

private def nsKz1 : ShearData := ⟨-1, -2, 1, 2, 1, 2, 0, 3, by norm_num⟩

private def nsKz2 : ShearData := ⟨-3, -3, 1, 2, 0, 0, 0, -3, by norm_num⟩

private def nsWz3 : ShearData := ⟨2, 1, 0, 0, 0, 0, 0, 0, by norm_num⟩

private def nsZ4 : ShearData := ⟨-1, 1, 0, 0, 0, 0, 0, 0, by norm_num⟩

private def nsW1 : ShearData := ⟨-1, -2, 0, 0, 0, 0, 0, 0, by norm_num⟩

private def nsW2 : ShearData := ⟨2, 1, 0, 0, 0, 0, 0, 0, by norm_num⟩

private def nsEw : ShearData := ⟨0, 1, 0, 0, 0, 0, 0, 0, by norm_num⟩

private def nsSE : ShearData := ⟨1, 2, 0, 0, -2, 0, 0, 0, by norm_num⟩

private def nsTE : ShearData := ⟨0, 1, 0, 0, -2, -1, 0, 0, by norm_num⟩

private def nsGFw : ShearData := ⟨0, 0, 0, 0, 1, -1, -1, -2, by norm_num⟩

private def nsFw : ShearData := ⟨0, 0, 0, 0, 0, 1, -2, -4, by norm_num⟩

private def nsKF : ShearData := ⟨0, 1, 1, 0, 1, 0, -2, -4, by norm_num⟩

private def nsUw : ShearData := ⟨0, 0, 0, 1, 0, 0, 1, 1, by norm_num⟩

private def nsR1 : ShearData := nsQ1.mul nsU0.neg

private def nsM2 : ShearData := nsR1.mul nsQ2.neg

private def nsR3 : ShearData := nsQ3.mul nsU0.neg

private def nsT : ShearData := nsR3.mul nsQ4.neg

private def nsCa1 : ShearData := nsQa1.mul nsE.neg

private def nsCa2 : ShearData := nsQa2.mul nsF0.neg

private def nsY1 : ShearData := nsCa1.mul nsCa2

private def nsY2 : ShearData := nsY1.neg.mul nsKy1

private def nsY3 : ShearData := nsY2.neg.mul nsKy2

private def nsCb1 : ShearData := nsQb1.mul nsE.neg

private def nsCb2 : ShearData := nsQb2.mul nsF0.neg

private def nsZ1 : ShearData := nsCb1.mul nsCb2

private def nsZ2 : ShearData := nsZ1.neg.mul nsKz1

private def nsZ3 : ShearData := nsZ2.neg.mul nsKz2

private def nsD3 : ShearData := nsW2.mul nsT.neg

private def nsMth : ShearData := (nsE.neg.mul nsEw.neg).mul nsEw.neg

private def nsM2F : ShearData := nsMth.mul nsSE

private def nsGF : ShearData := nsEw.neg.mul nsTE

private def nsD3F : ShearData := nsGFw.mul nsGF.neg

private def nsF : ShearData := nsD3F.mul nsM2F

private def nsUU : ShearData := (nsF.neg.mul nsEw.neg).mul nsKF

private theorem chain_signTwo {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) {N : Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ}
    (hN : ∀ n ∈ N, ∀ g ∈ eisSU hω hstar, g * n * g⁻¹ ∈ N) (hs : signTwo hω ∈ N) :
    shearE hω nsM2 ∈ N := by
  have h1 : shearE hω nsR1 ∈ N :=
    comm_left_mem hN hs (conj_shear hω _ (signTwo_val hω) nsU0 nsQ1 (by decide +kernel) (by decide +kernel))
  have h2 : shearE hω nsQ2 ∈ N :=
    conj_mem hN (mem_nsKu hω hstar) h1
      (conj_shear hω _ (nsKu_val hω) nsR1 nsQ2 (by decide +kernel) (by decide +kernel))
  exact mul_mem_sh h1 (neg_mem_sh h2)

private theorem chain_rootTwo {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) {N : Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ}
    (hN : ∀ n ∈ N, ∀ g ∈ eisSU hω hstar, g * n * g⁻¹ ∈ N) (ht : rootTwo hω ∈ N) :
    shearE hω nsT ∈ N := by
  have h1 : shearE hω nsR3 ∈ N :=
    comm_left_mem hN ht (conj_shear hω _ (rootTwo_val hω) nsU0 nsQ3 (by decide +kernel) (by decide +kernel))
  have h2 : shearE hω nsQ4 ∈ N :=
    conj_mem hN (mem_nsKu hω hstar) h1
      (conj_shear hω _ (nsKu_val hω) nsR3 nsQ4 (by decide +kernel) (by decide +kernel))
  exact mul_mem_sh h1 (neg_mem_sh h2)

private theorem chain_signOne {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) {N : Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ}
    (hN : ∀ n ∈ N, ∀ g ∈ eisSU hω hstar, g * n * g⁻¹ ∈ N) (hs : signOne hω ∈ N) :
    shearE hω nsM2 ∈ N := by
  have ha : nsAu hω ∈ N := comm_mem hN hs (mem_nsKu hω hstar) (by
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
    apply Units.ext
    show eisMat ω nsS1A nsS1B * eisMat ω nsKA nsKB =
      eisMat ω nsAA nsAB * eisMat ω nsKA nsKB * eisMat ω nsS1A nsS1B
    rw [eisMat_mul hω, eisMat_mul hω, eisMat_mul hω]
    exact eisMat_congr (by decide +kernel) (by decide +kernel))
  have hq1 : shearE hω nsCa1 ∈ N :=
    comm_left_mem hN ha (conj_shear hω _ (nsAu_val hω) nsE nsQa1 (by decide +kernel) (by decide +kernel))
  have hq2 : shearE hω nsCa2 ∈ N :=
    comm_left_mem hN ha (conj_shear hω _ (nsAu_val hω) nsF0 nsQa2 (by decide +kernel) (by decide +kernel))
  have hy1 : shearE hω nsY1 ∈ N := mul_mem_sh hq1 hq2
  have hk1 : shearE hω nsKy1 ∈ N :=
    conj_mem hN (mem_nsKu hω hstar) hy1
      (conj_shear hω _ (nsKu_val hω) nsY1 nsKy1 (by decide +kernel) (by decide +kernel))
  have hy2 : shearE hω nsY2 ∈ N := mul_mem_sh (neg_mem_sh hy1) hk1
  have hk2 : shearE hω nsKy2 ∈ N :=
    conj_mem hN (mem_nsKu hω hstar) hy2
      (conj_shear hω _ (nsKu_val hω) nsY2 nsKy2 (by decide +kernel) (by decide +kernel))
  have hy3 : shearE hω nsY3 ∈ N := mul_mem_sh (neg_mem_sh hy2) hk2
  have hy4 : shearE hω nsY4 ∈ N :=
    conj_mem hN (mem_nsWu hω hstar) hy3
      (conj_shear hω _ (nsWu_val hω) nsY3 nsY4 (by decide +kernel) (by decide +kernel))
  have e : nsY4.neg = nsM2 := by ext <;> decide +kernel
  rw [← e]
  exact neg_mem_sh hy4

private theorem chain_rootOne {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) {N : Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ}
    (hN : ∀ n ∈ N, ∀ g ∈ eisSU hω hstar, g * n * g⁻¹ ∈ N) (ht : rootOne hω ∈ N) :
    shearE hω nsT ∈ N := by
  have hb : nsBu hω ∈ N := comm_mem hN ht (mem_nsKu hω hstar) (by
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
    apply Units.ext
    show eisMat ω nsT1A nsT1B * eisMat ω nsKA nsKB =
      eisMat ω nsBA nsBB * eisMat ω nsKA nsKB * eisMat ω nsT1A nsT1B
    rw [eisMat_mul hω, eisMat_mul hω, eisMat_mul hω]
    exact eisMat_congr (by decide +kernel) (by decide +kernel))
  have hq1 : shearE hω nsCb1 ∈ N :=
    comm_left_mem hN hb (conj_shear hω _ (nsBu_val hω) nsE nsQb1 (by decide +kernel) (by decide +kernel))
  have hq2 : shearE hω nsCb2 ∈ N :=
    comm_left_mem hN hb (conj_shear hω _ (nsBu_val hω) nsF0 nsQb2 (by decide +kernel) (by decide +kernel))
  have hz1 : shearE hω nsZ1 ∈ N := mul_mem_sh hq1 hq2
  have hk1 : shearE hω nsKz1 ∈ N :=
    conj_mem hN (mem_nsKu hω hstar) hz1
      (conj_shear hω _ (nsKu_val hω) nsZ1 nsKz1 (by decide +kernel) (by decide +kernel))
  have hz2 : shearE hω nsZ2 ∈ N := mul_mem_sh (neg_mem_sh hz1) hk1
  have hk2 : shearE hω nsKz2 ∈ N :=
    conj_mem hN (mem_nsKu hω hstar) hz2
      (conj_shear hω _ (nsKu_val hω) nsZ2 nsKz2 (by decide +kernel) (by decide +kernel))
  have hz3 : shearE hω nsZ3 ∈ N := mul_mem_sh (neg_mem_sh hz2) hk2
  have hw3 : shearE hω nsWz3 ∈ N :=
    conj_mem hN (mem_nsWu hω hstar) hz3
      (conj_shear hω _ (nsWu_val hω) nsZ3 nsWz3 (by decide +kernel) (by decide +kernel))
  have hz4 : shearE hω nsZ4 ∈ N :=
    conj_mem hN (mem_nsWu hω hstar) hw3
      (conj_shear hω _ (nsWu_val hω) nsWz3 nsZ4 (by decide +kernel) (by decide +kernel))
  have e : nsZ4 = nsT := by ext <;> decide +kernel
  rw [← e]
  exact hz4

private theorem chain_close {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) {N : Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ}
    (hN : ∀ n ∈ N, ∀ g ∈ eisSU hω hstar, g * n * g⁻¹ ∈ N) (hM : shearE hω nsM2 ∈ N)
    (hT : shearE hω nsT ∈ N) :
    shearE hω nsE ∈ N ∧ shearE hω nsEw ∈ N ∧ shearE hω nsUU ∈ N ∧ shearE hω nsUw ∈ N ∧ shearE hω nsF ∈ N ∧
      shearE hω nsFw ∈ N ∧ shearE hω (thetaData 1) ∈ N := by
  have hw1 : shearE hω nsW1 ∈ N :=
    conj_mem hN (mem_nsWu hω hstar) hT
      (conj_shear hω _ (nsWu_val hω) nsT nsW1 (by decide +kernel) (by decide +kernel))
  have hw2 : shearE hω nsW2 ∈ N :=
    conj_mem hN (mem_nsWu hω hstar) hw1
      (conj_shear hω _ (nsWu_val hω) nsW1 nsW2 (by decide +kernel) (by decide +kernel))
  have hd3 : shearE hω nsD3 ∈ N := mul_mem_sh hw2 (neg_mem_sh hT)
  have hE : shearE hω nsE ∈ N := by
    have e : nsD3.mul nsM2 = nsE := by ext <;> decide +kernel
    rw [← e]
    exact mul_mem_sh hd3 hM
  have hEw : shearE hω nsEw ∈ N :=
    conj_mem hN (mem_nsWu hω hstar) hE
      (conj_shear hω _ (nsWu_val hω) nsE nsEw (by decide +kernel) (by decide +kernel))
  have hSE : shearE hω nsSE ∈ N :=
    conj_mem hN (mem_signTwo hω hstar) hE
      (conj_shear hω _ (signTwo_val hω) nsE nsSE (by decide +kernel) (by decide +kernel))
  have hTE : shearE hω nsTE ∈ N :=
    conj_mem hN (mem_rootTwo hω hstar) hE
      (conj_shear hω _ (rootTwo_val hω) nsE nsTE (by decide +kernel) (by decide +kernel))
  have hMth : shearE hω nsMth ∈ N := mul_mem_sh (mul_mem_sh (neg_mem_sh hE) (neg_mem_sh hEw)) (neg_mem_sh hEw)
  have hM2F : shearE hω nsM2F ∈ N := mul_mem_sh hMth hSE
  have hGF : shearE hω nsGF ∈ N := mul_mem_sh (neg_mem_sh hEw) hTE
  have hGFw : shearE hω nsGFw ∈ N :=
    conj_mem hN (mem_nsWu hω hstar) hGF
      (conj_shear hω _ (nsWu_val hω) nsGF nsGFw (by decide +kernel) (by decide +kernel))
  have hD3F : shearE hω nsD3F ∈ N := mul_mem_sh hGFw (neg_mem_sh hGF)
  have hF : shearE hω nsF ∈ N := mul_mem_sh hD3F hM2F
  have hFw : shearE hω nsFw ∈ N :=
    conj_mem hN (mem_nsWu hω hstar) hF
      (conj_shear hω _ (nsWu_val hω) nsF nsFw (by decide +kernel) (by decide +kernel))
  have hKF : shearE hω nsKF ∈ N :=
    conj_mem hN (mem_nsKu hω hstar) hF
      (conj_shear hω _ (nsKu_val hω) nsF nsKF (by decide +kernel) (by decide +kernel))
  have hU : shearE hω nsUU ∈ N := mul_mem_sh (mul_mem_sh (neg_mem_sh hF) (neg_mem_sh hEw)) hKF
  have hUw : shearE hω nsUw ∈ N :=
    conj_mem hN (mem_nsWu hω hstar) hU
      (conj_shear hω _ (nsWu_val hω) nsUU nsUw (by decide +kernel) (by decide +kernel))
  have hTh : shearE hω (thetaData 1) ∈ N := by
    have e : ((nsE.mul nsFw).mul nsE.neg).mul nsFw.neg = thetaData 1 := by ext <;> decide +kernel
    rw [← e]
    exact mul_mem_sh (mul_mem_sh (mul_mem_sh hE hFw) (neg_mem_sh hE)) (neg_mem_sh hFw)
  exact ⟨hE, hEw, hU, hUw, hF, hFw, hTh⟩

private theorem thetaData_mul (m n : ℤ) : (thetaData m).mul (thetaData n) = thetaData (m + n) := by
  ext <;> simp only [thetaData, ShearData.mul] <;> ring

private theorem theta_mem {F : Type*} [CommRing F] {ω : F} {hω : ω ^ 2 + ω + 1 = 0}
    {N : Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ} (h1 : shearE hω (thetaData 1) ∈ N) (m : ℤ) :
    shearE hω (thetaData m) ∈ N := by
  induction m using Int.induction_on with
  | zero =>
    have e : thetaData 0 = ShearData.zero := by ext <;> decide +kernel
    rw [e, shearE_zero]
    exact N.one_mem
  | succ n ih =>
    rw [← thetaData_mul, ← shearE_mul]
    exact N.mul_mem ih h1
  | pred n ih =>
    have e : thetaData (-(n : ℤ) - 1) = (thetaData (-(n : ℤ))).mul (thetaData 1).neg := by
      ext <;> simp only [thetaData, ShearData.mul, ShearData.neg] <;> ring
    show shearE hω (thetaData (-(n : ℤ) - 1)) ∈ N
    rw [e, ← shearE_mul, ← shearE_inv]
    exact N.mul_mem ih (N.inv_mem h1)

private theorem eq_theta (r : ShearData) (h1 : r.a₁ = 0) (h2 : r.b₁ = 0) (h3 : r.a₂ = 0) (h4 : r.b₂ = 0)
    (h5 : r.a₃ = 0) (h6 : r.b₃ = 0) : r = thetaData r.c := by
  have hv := r.valid
  rw [h1, h2, h3, h4, h5, h6] at hv
  ext
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · rfl
  · show r.d = 2 * r.c
    linear_combination (-1 : ℤ) * hv

/-- The vectors `x` of the shears in `N`, as a group. -/
private def shearSet {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (N : Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ) : AddSubgroup (Fin 6 → ℤ) where
  carrier := {v | ∃ p : ShearData, p.xVec = v ∧ shearE hω p ∈ N}
  add_mem' := by
    rintro _ _ ⟨p, rfl, hp⟩ ⟨q, rfl, hq⟩
    refine ⟨p.mul q, ?_, ?_⟩
    · funext i
      fin_cases i <;> rfl
    · rw [← shearE_mul]
      exact N.mul_mem hp hq
  zero_mem' := by
    refine ⟨ShearData.zero, ?_, ?_⟩
    · funext i
      fin_cases i <;> rfl
    · rw [shearE_zero]
      exact N.one_mem
  neg_mem' := by
    rintro _ ⟨p, rfl, hp⟩
    refine ⟨p.neg, ?_, ?_⟩
    · funext i
      fin_cases i <;> rfl
    · rw [← shearE_inv]
      exact N.inv_mem hp

private theorem mem_shearSet {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (N : Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ) (v : Fin 6 → ℤ) :
    v ∈ shearSet hω N ↔ ∃ p : ShearData, p.xVec = v ∧ shearE hω p ∈ N :=
  Iff.rfl

/-- **A subgroup normalised by `Γ` that contains a sign change and an element of order three contains every shear
along `e₁`.** Let `N` be a subgroup of `GL₅(F)` with `g n g⁻¹ ∈ N` for `n ∈ N` and `g ∈ Γ` (`eisSU`) that contains `s₁`
or `s₂` (`signOne`, `signTwo`) and `t₁` or `t₂` (`rootOne`, `rootTwo`). Then `N` contains the shear `S(p)` along `e₁`
for every `p`. The proof takes commutators with explicit elements of `Γ` until it reaches the shears with `x` one of
`e₂, ωe₂, u, ωu, f₂, ωf₂` and the shear with `x = 0` and `z = 1 + 2ω`, which generate all shears along `e₁`. -/
theorem shear_mem_of_signs {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) {N : Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ}
    (hN : ∀ n ∈ N, ∀ g ∈ eisSU hω hstar, g * n * g⁻¹ ∈ N) (hs : signOne hω ∈ N ∨ signTwo hω ∈ N)
    (ht : rootOne hω ∈ N ∨ rootTwo hω ∈ N) (p : ShearData) : shearE hω p ∈ N := by
  have hM : shearE hω nsM2 ∈ N := by
    rcases hs with h | h
    · exact chain_signOne hω hstar hN h
    · exact chain_signTwo hω hstar hN h
  have hT : shearE hω nsT ∈ N := by
    rcases ht with h | h
    · exact chain_rootOne hω hstar hN h
    · exact chain_rootTwo hω hstar hN h
  obtain ⟨hE, hEw, hU, hUw, hF, hFw, hTh⟩ := chain_close hω hstar hN hM hT
  have hb : ∀ i : Fin 6, (Pi.single i 1 : Fin 6 → ℤ) ∈ shearSet hω N := by
    intro i
    fin_cases i
    · exact (mem_shearSet hω N _).2 ⟨nsE, by decide +kernel, hE⟩
    · exact (mem_shearSet hω N _).2 ⟨nsEw, by decide +kernel, hEw⟩
    · exact (mem_shearSet hω N _).2 ⟨nsUU, by decide +kernel, hU⟩
    · exact (mem_shearSet hω N _).2 ⟨nsUw, by decide +kernel, hUw⟩
    · exact (mem_shearSet hω N _).2 ⟨nsF, by decide +kernel, hF⟩
    · exact (mem_shearSet hω N _).2 ⟨nsFw, by decide +kernel, hFw⟩
  have hn : ∀ (i : Fin 6) (n : ℤ), (Pi.single i n : Fin 6 → ℤ) ∈ shearSet hω N := by
    intro i n
    induction n using Int.induction_on with
    | zero =>
      rw [Pi.single_zero]
      exact (shearSet hω N).zero_mem
    | succ n ih =>
      rw [Pi.single_add]
      exact (shearSet hω N).add_mem ih (hb i)
    | pred n ih =>
      have e : (Pi.single i (-(n : ℤ) - 1) : Fin 6 → ℤ) =
          (Pi.single i (-(n : ℤ)) : Fin 6 → ℤ) + -(Pi.single i 1 : Fin 6 → ℤ) := by
        rw [← Pi.single_neg, ← Pi.single_add, sub_eq_add_neg]
      show (Pi.single i (-(n : ℤ) - 1) : Fin 6 → ℤ) ∈ shearSet hω N
      rw [e]
      exact (shearSet hω N).add_mem ih ((shearSet hω N).neg_mem (hb i))
  have hv : p.xVec ∈ shearSet hω N := by
    rw [← Finset.univ_sum_single p.xVec]
    exact AddSubgroup.sum_mem _ fun i _ => hn i (p.xVec i)
  obtain ⟨p', hp'x, hp'⟩ := (mem_shearSet hω N _).1 hv
  have hx : ∀ k : Fin 6, p'.xVec k = p.xVec k := fun k => congrFun hp'x k
  have e1 : p'.a₁ = p.a₁ := hx 0
  have e2 : p'.b₁ = p.b₁ := hx 1
  have e3 : p'.a₂ = p.a₂ := hx 2
  have e4 : p'.b₂ = p.b₂ := hx 3
  have e5 : p'.a₃ = p.a₃ := hx 4
  have e6 : p'.b₃ = p.b₃ := hx 5
  have hr : p'.neg.mul p = thetaData (p'.neg.mul p).c :=
    eq_theta _ (show -p'.a₁ + p.a₁ = 0 by omega) (show -p'.b₁ + p.b₁ = 0 by omega)
      (show -p'.a₂ + p.a₂ = 0 by omega) (show -p'.b₂ + p.b₂ = 0 by omega) (show -p'.a₃ + p.a₃ = 0 by omega)
      (show -p'.b₃ + p.b₃ = 0 by omega)
  have hth : shearE hω (p'.neg.mul p) ∈ N := by
    rw [hr]
    exact theta_mem hTh _
  have key : shearE hω p' * shearE hω (p'.neg.mul p) = shearE hω p := by
    rw [← shearE_mul, ← shearE_inv, mul_inv_cancel_left]
  rw [← key]
  exact N.mul_mem hp' hth

/-- **A homomorphism from `Γ` that kills a sign change and an element of order three kills every shear along `e₁`.**
If a group homomorphism `f` from `Γ` (`eisSU`) has `f(s₁) = 1` or `f(s₂) = 1`, and `f(t₁) = 1` or `f(t₂) = 1`, then
`f(S(p)) = 1` for every shear `S(p)` along `e₁`: apply `shear_mem_of_signs` to the image of the kernel of `f`. -/
theorem shear_ker_of_signs {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) {H : Type*} [Group H] (f : eisSU hω hstar →* H)
    (hs : f ⟨signOne hω, (noShuffle_mem hω hstar).1⟩ = 1 ∨ f ⟨signTwo hω, (noShuffle_mem hω hstar).2.1⟩ = 1)
    (ht : f ⟨rootOne hω, (noShuffle_mem hω hstar).2.2.1⟩ = 1 ∨
      f ⟨rootTwo hω, (noShuffle_mem hω hstar).2.2.2.1⟩ = 1)
    (p : ShearData) : f ⟨shearE hω p, (noShuffle_mem hω hstar).2.2.2.2 p⟩ = 1 := by
  have hN : ∀ n ∈ f.ker.map (eisSU hω hstar).subtype, ∀ g ∈ eisSU hω hstar,
      g * n * g⁻¹ ∈ f.ker.map (eisSU hω hstar).subtype := by
    rintro n hn g hg
    obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hn
    have hc : (⟨g, hg⟩ : eisSU hω hstar) * k * (⟨g, hg⟩ : eisSU hω hstar)⁻¹ ∈ f.ker :=
      (MonoidHom.normal_ker f).conj_mem k hk ⟨g, hg⟩
    exact Subgroup.mem_map.2 ⟨_, hc, rfl⟩
  have hmem : ∀ g : eisSU hω hstar, f g = 1 →
      (g : (Matrix (Fin 5) (Fin 5) F)ˣ) ∈ f.ker.map (eisSU hω hstar).subtype :=
    fun g hg => Subgroup.mem_map.2 ⟨g, MonoidHom.mem_ker.2 hg, rfl⟩
  have hs' : signOne hω ∈ f.ker.map (eisSU hω hstar).subtype ∨
      signTwo hω ∈ f.ker.map (eisSU hω hstar).subtype := by
    rcases hs with h | h
    · exact Or.inl (hmem _ h)
    · exact Or.inr (hmem _ h)
  have ht' : rootOne hω ∈ f.ker.map (eisSU hω hstar).subtype ∨
      rootTwo hω ∈ f.ker.map (eisSU hω hstar).subtype := by
    rcases ht with h | h
    · exact Or.inl (hmem _ h)
    · exact Or.inr (hmem _ h)
  obtain ⟨k, hk, hk'⟩ := Subgroup.mem_map.1 (shear_mem_of_signs hω hstar hN hs' ht' p)
  have e : k = ⟨shearE hω p, (noShuffle_mem hω hstar).2.2.2.2 p⟩ := Subtype.ext hk'
  rw [← e]
  exact MonoidHom.mem_ker.1 hk

end NoShuffle

section NoShuffleGen

open scoped Matrix

/-! ### Generation by shears: norms, rounding and the entries of the form -/

/-- The norm `a² − ab + b²` of `a + bω`. -/
private def eisN (a b : ℤ) : ℤ := a * a - a * b + b * b

private theorem eisN_four (a b : ℤ) : 4 * eisN a b = (2 * a - b) * (2 * a - b) + 3 * (b * b) := by
  unfold eisN
  ring

private theorem eisN_nonneg (a b : ℤ) : 0 ≤ eisN a b := by
  have h := eisN_four a b
  nlinarith [mul_self_nonneg (2 * a - b), mul_self_nonneg b]

private theorem eisN_eq_zero {a b : ℤ} (h : eisN a b = 0) : a = 0 ∧ b = 0 := by
  have h4 := eisN_four a b
  rw [h] at h4
  have hb : b * b = 0 := by nlinarith [mul_self_nonneg (2 * a - b), mul_self_nonneg b]
  have hb' : b = 0 := mul_self_eq_zero.1 hb
  rw [hb'] at h4
  have ha : (2 * a - 0) * (2 * a - 0) = 0 := by linarith
  have ha' := mul_self_eq_zero.1 ha
  exact ⟨by linarith, hb'⟩

private theorem eisN_pos {a b : ℤ} (h : ¬(a = 0 ∧ b = 0)) : 0 < eisN a b :=
  lt_of_le_of_ne (eisN_nonneg a b) fun h0 => h (eisN_eq_zero h0.symm)

/-- Equal matrices `A + Bω` have equal whole-number parts, when `1` and `ω` are independent over `ℤ`. -/
private theorem eisMat_inj {F : Type*} [CommRing F] {ω : F}
    (hind : ∀ a b : ℤ, (a : F) + b * ω = 0 → a = 0 ∧ b = 0) {A B C D : Matrix (Fin 5) (Fin 5) ℤ}
    (h : eisMat ω A B = eisMat ω C D) : A = C ∧ B = D := by
  have key : ∀ i j, A i j = C i j ∧ B i j = D i j := by
    intro i j
    have hij := congrFun (congrFun h i) j
    simp only [eisMat, Matrix.of_apply] at hij
    have h0 := hind (A i j - C i j) (B i j - D i j) (by push_cast; linear_combination hij)
    exact ⟨sub_eq_zero.1 h0.1, sub_eq_zero.1 h0.2⟩
  exact ⟨Matrix.ext fun i j => (key i j).1, Matrix.ext fun i j => (key i j).2⟩

/-- The whole-number part of `h(gₐ, g_b)` for the columns `gₐ` and `g_b` of `A + Bω`. -/
private def hermRe (A B : Matrix (Fin 5) (Fin 5) ℤ) (a b : Fin 5) : ℤ :=
  (A 0 a - B 0 a) * A 4 b + B 0 a * B 4 b + ((A 1 a - B 1 a) * A 3 b + B 1 a * B 3 b) +
    ((A 2 a - B 2 a) * A 2 b + B 2 a * B 2 b) + ((A 3 a - B 3 a) * A 1 b + B 3 a * B 1 b) +
    ((A 4 a - B 4 a) * A 0 b + B 4 a * B 0 b)

/-- The `ω`-part of `h(gₐ, g_b)` for the columns `gₐ` and `g_b` of `A + Bω`. -/
private def hermIm (A B : Matrix (Fin 5) (Fin 5) ℤ) (a b : Fin 5) : ℤ :=
  A 0 a * B 4 b - B 0 a * A 4 b + (A 1 a * B 3 b - B 1 a * A 3 b) + (A 2 a * B 2 b - B 2 a * A 2 b) +
    (A 3 a * B 1 b - B 3 a * A 1 b) + (A 4 a * B 0 b - B 4 a * A 0 b)

private theorem antiDiag5_mul (M : Matrix (Fin 5) (Fin 5) ℤ) :
    antiDiag5 * M = Matrix.of ![M 4, M 3, M 2, M 1, M 0] := by
  ext i j
  fin_cases i <;> simp [antiDiag5, Matrix.mul_apply, Fin.sum_univ_five]

private theorem herm_expand (A B : Matrix (Fin 5) (Fin 5) ℤ) (a b : Fin 5) :
    ((((Aᵀ - Bᵀ) * antiDiag5 - -Bᵀ * 0) * A - ((Aᵀ - Bᵀ) * 0 + -Bᵀ * antiDiag5 - -Bᵀ * 0) * B :
      Matrix (Fin 5) (Fin 5) ℤ)) a b = hermRe A B a b := by
  simp only [Matrix.mul_zero, sub_zero, zero_add, Matrix.mul_assoc, antiDiag5_mul]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_five, Matrix.transpose_apply, Matrix.neg_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  unfold hermRe
  ring

private theorem himg_expand (A B : Matrix (Fin 5) (Fin 5) ℤ) (a b : Fin 5) :
    ((((Aᵀ - Bᵀ) * antiDiag5 - -Bᵀ * 0) * B + ((Aᵀ - Bᵀ) * 0 + -Bᵀ * antiDiag5 - -Bᵀ * 0) * A -
      ((Aᵀ - Bᵀ) * 0 + -Bᵀ * antiDiag5 - -Bᵀ * 0) * B : Matrix (Fin 5) (Fin 5) ℤ)) a b = hermIm A B a b := by
  simp only [Matrix.mul_zero, sub_zero, zero_add, Matrix.mul_assoc, antiDiag5_mul]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_five, Matrix.transpose_apply,
    Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  unfold hermIm
  ring

/-- The entries of `gᴴ J g = J` for `g = A + Bω` in `Γ`, as whole-number identities. -/
private theorem uni_ids {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) (hind : ∀ a b : ℤ, (a : F) + b * ω = 0 → a = 0 ∧ b = 0)
    {g : (Matrix (Fin 5) (Fin 5) F)ˣ} (hg : g ∈ eisSU hω hstar) {A B : Matrix (Fin 5) (Fin 5) ℤ}
    (hAB : g.val = eisMat ω A B) (a b : Fin 5) : hermRe A B a b = antiDiag5 a b ∧ hermIm A B a b = 0 := by
  have hu := ((mem_eisSU hω hstar g).1 hg).2.1
  rw [hAB, eisMat_conjTranspose hω hstar, eisMat_mul hω, eisMat_mul hω] at hu
  obtain ⟨h1, h2⟩ := eisMat_inj hind hu
  exact ⟨(herm_expand A B a b).symm.trans (congrFun (congrFun h1 a) b),
    (himg_expand A B a b).symm.trans (congrFun (congrFun h2 a) b)⟩

private theorem shear_mul_val {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (p : ShearData)
    {g : (Matrix (Fin 5) (Fin 5) F)ˣ} {A B : Matrix (Fin 5) (Fin 5) ℤ} (hAB : g.val = eisMat ω A B) :
    (shearE hω p * g).val =
      eisMat ω (p.intPart * A - p.omegaPart * B) (p.intPart * B + p.omegaPart * A - p.omegaPart * B) := by
  rw [Units.val_mul, hAB]
  show eisMat ω p.intPart p.omegaPart * eisMat ω A B = _
  exact eisMat_mul hω
/-- Column `c` of `S(p)(A + Bω)`, whole-number part: rows `1, 2, 3` gain `xᵢ` times row `4`. -/
private theorem shear_colA (p : ShearData) (A B : Matrix (Fin 5) (Fin 5) ℤ) (c : Fin 5) :
    (p.intPart * A - p.omegaPart * B) 4 c =
      A 4 c ∧
      (p.intPart * A - p.omegaPart * B) 1 c =
        A 1 c + p.a₁ * A 4 c - p.b₁ * B 4 c ∧
      (p.intPart * A - p.omegaPart * B) 2 c =
        A 2 c + p.a₂ * A 4 c - p.b₂ * B 4 c ∧
      (p.intPart * A - p.omegaPart * B) 3 c =
        A 3 c + p.a₃ * A 4 c - p.b₃ * B 4 c ∧
      (p.intPart * A - p.omegaPart * B) 0 c =
        A 0 c + (p.b₃ - p.a₃) * A 1 c + (p.b₂ - p.a₂) * A 2 c + (p.b₁ - p.a₁) * A 3 c -
          p.c * A 4 c - (p.b₃ * B 1 c + p.b₂ * B 2 c + p.b₁ * B 3 c - p.d * B 4 c) := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_five]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show 0 * A 0 c + 0 * A 1 c + 0 * A 2 c + 0 * A 3 c + 1 * A 4 c - (0 * B 0 c + 0 * B 1 c + 0 * B 2 c + 0 * B 3 c +
      0 * B 4 c) = _
    ring
  · show 0 * A 0 c + 1 * A 1 c + 0 * A 2 c + 0 * A 3 c + p.a₁ * A 4 c - (0 * B 0 c + 0 * B 1 c + 0 * B 2 c +
      0 * B 3 c + p.b₁ * B 4 c) = _
    ring
  · show 0 * A 0 c + 0 * A 1 c + 1 * A 2 c + 0 * A 3 c + p.a₂ * A 4 c - (0 * B 0 c + 0 * B 1 c + 0 * B 2 c +
      0 * B 3 c + p.b₂ * B 4 c) = _
    ring
  · show 0 * A 0 c + 0 * A 1 c + 0 * A 2 c + 1 * A 3 c + p.a₃ * A 4 c - (0 * B 0 c + 0 * B 1 c + 0 * B 2 c +
      0 * B 3 c + p.b₃ * B 4 c) = _
    ring
  · show 1 * A 0 c + (p.b₃ - p.a₃) * A 1 c + (p.b₂ - p.a₂) * A 2 c + (p.b₁ - p.a₁) * A 3 c + (-p.c) * A 4 c -
      (0 * B 0 c + p.b₃ * B 1 c + p.b₂ * B 2 c + p.b₁ * B 3 c + (-p.d) * B 4 c) = _
    ring

/-- Column `c` of `S(p)(A + Bω)`, `ω`-part. -/
private theorem shear_colB (p : ShearData) (A B : Matrix (Fin 5) (Fin 5) ℤ) (c : Fin 5) :
    (p.intPart * B + p.omegaPart * A - p.omegaPart * B) 4 c =
      B 4 c ∧
      (p.intPart * B + p.omegaPart * A - p.omegaPart * B) 1 c =
        B 1 c + p.a₁ * B 4 c + p.b₁ * A 4 c - p.b₁ * B 4 c ∧
      (p.intPart * B + p.omegaPart * A - p.omegaPart * B) 2 c =
        B 2 c + p.a₂ * B 4 c + p.b₂ * A 4 c - p.b₂ * B 4 c ∧
      (p.intPart * B + p.omegaPart * A - p.omegaPart * B) 3 c =
        B 3 c + p.a₃ * B 4 c + p.b₃ * A 4 c - p.b₃ * B 4 c ∧
      (p.intPart * B + p.omegaPart * A - p.omegaPart * B) 0 c =
        B 0 c + (p.b₃ - p.a₃) * B 1 c + (p.b₂ - p.a₂) * B 2 c + (p.b₁ - p.a₁) * B 3 c -
          p.c * B 4 c + (p.b₃ * A 1 c + p.b₂ * A 2 c + p.b₁ * A 3 c - p.d * A 4 c) -
          (p.b₃ * B 1 c + p.b₂ * B 2 c + p.b₁ * B 3 c - p.d * B 4 c) := by
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_five]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show 0 * B 0 c + 0 * B 1 c + 0 * B 2 c + 0 * B 3 c + 1 * B 4 c + (0 * A 0 c + 0 * A 1 c + 0 * A 2 c + 0 * A 3 c +
      0 * A 4 c) - (0 * B 0 c + 0 * B 1 c + 0 * B 2 c + 0 * B 3 c + 0 * B 4 c) = _
    ring
  · show 0 * B 0 c + 1 * B 1 c + 0 * B 2 c + 0 * B 3 c + p.a₁ * B 4 c + (0 * A 0 c + 0 * A 1 c + 0 * A 2 c +
      0 * A 3 c + p.b₁ * A 4 c) - (0 * B 0 c + 0 * B 1 c + 0 * B 2 c + 0 * B 3 c + p.b₁ * B 4 c) = _
    ring
  · show 0 * B 0 c + 0 * B 1 c + 1 * B 2 c + 0 * B 3 c + p.a₂ * B 4 c + (0 * A 0 c + 0 * A 1 c + 0 * A 2 c +
      0 * A 3 c + p.b₂ * A 4 c) - (0 * B 0 c + 0 * B 1 c + 0 * B 2 c + 0 * B 3 c + p.b₂ * B 4 c) = _
    ring
  · show 0 * B 0 c + 0 * B 1 c + 0 * B 2 c + 1 * B 3 c + p.a₃ * B 4 c + (0 * A 0 c + 0 * A 1 c + 0 * A 2 c +
      0 * A 3 c + p.b₃ * A 4 c) - (0 * B 0 c + 0 * B 1 c + 0 * B 2 c + 0 * B 3 c + p.b₃ * B 4 c) = _
    ring
  · show 1 * B 0 c + (p.b₃ - p.a₃) * B 1 c + (p.b₂ - p.a₂) * B 2 c + (p.b₁ - p.a₁) * B 3 c + (-p.c) * B 4 c +
      (0 * A 0 c + p.b₃ * A 1 c + p.b₂ * A 2 c + p.b₁ * A 3 c + (-p.d) * A 4 c) - (0 * B 0 c + p.b₃ * B 1 c +
      p.b₂ * B 2 c + p.b₁ * B 3 c + (-p.d) * B 4 c) = _
    ring

/-- The nearest whole number to `α / N`, halves rounded up. -/
private def rnd (α N : ℤ) : ℤ := (2 * α + N) / (2 * N)

private theorem rnd_spec (α N : ℤ) (hN : 0 < N) :
    -N ≤ 2 * (α - rnd α N * N) ∧ 2 * (α - rnd α N * N) < N := by
  unfold rnd
  have h1 := Int.mul_ediv_add_emod (2 * α + N) (2 * N)
  have h2 := Int.emod_nonneg (2 * α + N) (show (2 * N : ℤ) ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos (2 * α + N) (show (0 : ℤ) < 2 * N by omega)
  constructor <;> linarith

private theorem rnd_zero (N : ℤ) (hN : 0 < N) : rnd 0 N = 0 := by
  unfold rnd
  exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

private theorem theta_spec (β N : ℤ) (hN : 0 < N) :
    -N ≤ β - 2 * N * ((β + N) / (2 * N)) ∧ β - 2 * N * ((β + N) / (2 * N)) < N := by
  have h1 := Int.mul_ediv_add_emod (β + N) (2 * N)
  have h2 := Int.emod_nonneg (β + N) (show (2 * N : ℤ) ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos (β + N) (show (0 : ℤ) < 2 * N by omega)
  constructor <;> linarith

/-- In the box `|s|, |t| ≤ N/2` the norm of `s + tω` is at most `3N²/4`. -/
private theorem quad_bound {s t N : ℤ} (hs : -N ≤ 2 * s ∧ 2 * s < N) (ht : -N ≤ 2 * t ∧ 2 * t < N) :
    4 * eisN s t ≤ 3 * (N * N) := by
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨ht1, ht2⟩ := ht
  unfold eisN
  have a1 : 0 ≤ (N - 2 * s) * (N + 2 * s) := mul_nonneg (by linarith) (by linarith)
  have a2 : 0 ≤ (N - 2 * t) * (N + 2 * t) := mul_nonneg (by linarith) (by linarith)
  have a3 : 0 ≤ (N + 2 * s) * (N + 2 * t) := mul_nonneg (by linarith) (by linarith)
  have a4 : 0 ≤ (N - 2 * s) * (N - 2 * t) := mul_nonneg (by linarith) (by linarith)
  linarith

private theorem row_bound {x y s t N : ℤ} (hN : 0 < N) (key : eisN x y * N = eisN s t)
    (hq : 4 * eisN s t ≤ 3 * (N * N)) : 4 * eisN x y ≤ 3 * N := by
  have h : 4 * eisN x y * N ≤ 3 * N * N := by linarith
  exact le_of_mul_le_mul_right h hN

/-- **Division with remainder in `ℤ[ω]`.** For a pivot `z = P₁ + P₂ω ≠ 0` and any `v = x + yω` there is `q = u + vω`
with `N(v − qz) ≤ 3N(z)/4`, and `q = 0` when `v = 0`. -/
private theorem round_exists (x y P1 P2 : ℤ) (hN : 0 < eisN P1 P2) :
    ∃ u v : ℤ, 4 * eisN (x + -u * P1 - -v * P2) (y + -u * P2 + -v * P1 - -v * P2) ≤ 3 * eisN P1 P2 ∧
      (x = 0 ∧ y = 0 → u = 0 ∧ v = 0) := by
  refine ⟨rnd ((P1 - P2) * x + P2 * y) (eisN P1 P2), rnd (P1 * y - P2 * x) (eisN P1 P2), ?_, ?_⟩
  · obtain ⟨s1, s2⟩ := rnd_spec ((P1 - P2) * x + P2 * y) (eisN P1 P2) hN
    obtain ⟨t1, t2⟩ := rnd_spec (P1 * y - P2 * x) (eisN P1 P2) hN
    refine row_bound hN ?_ (quad_bound ⟨s1, s2⟩ ⟨t1, t2⟩)
    unfold eisN
    ring
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mul_zero, mul_zero, add_zero]
      exact rnd_zero _ hN
    · rw [mul_zero, mul_zero, sub_zero]
      exact rnd_zero _ hN

/-- The shear with the given `x` and `c = 0`. -/
private def shearOf (a₁ b₁ a₂ b₂ a₃ b₃ : ℤ) : ShearData :=
  ⟨a₁, b₁, a₂, b₂, a₃, b₃, 0, -(a₂ ^ 2 - a₂ * b₂ + b₂ ^ 2 + 2 * a₁ * a₃ - a₁ * b₃ - a₃ * b₁ + 2 * b₁ * b₃), by ring⟩

/-- **Rounding against the pivot.** A shear leaves row `4` of column `c` alone and makes rows `1, 2, 3` of it at most
`3/4` of the pivot's norm; where rows `1` and `3` vanish, it has no `e₂` or `f₂` part and they stay zero. -/
private theorem round_step {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    {g : (Matrix (Fin 5) (Fin 5) F)ˣ} {A B : Matrix (Fin 5) (Fin 5) ℤ} (hAB : g.val = eisMat ω A B) (c : Fin 5)
    (hz : 0 < eisN (A 4 c) (B 4 c)) :
    ∃ p : ShearData, ∃ A' B' : Matrix (Fin 5) (Fin 5) ℤ, (shearE hω p * g).val = eisMat ω A' B' ∧
      A' 4 c = A 4 c ∧ B' 4 c = B 4 c ∧ 4 * eisN (A' 1 c) (B' 1 c) ≤ 3 * eisN (A 4 c) (B 4 c) ∧
      4 * eisN (A' 2 c) (B' 2 c) ≤ 3 * eisN (A 4 c) (B 4 c) ∧
      4 * eisN (A' 3 c) (B' 3 c) ≤ 3 * eisN (A 4 c) (B 4 c) ∧
      (A 1 c = 0 ∧ B 1 c = 0 → p.a₁ = 0 ∧ p.b₁ = 0 ∧ A' 1 c = 0 ∧ B' 1 c = 0) ∧
      (A 3 c = 0 ∧ B 3 c = 0 → p.a₃ = 0 ∧ p.b₃ = 0 ∧ A' 3 c = 0 ∧ B' 3 c = 0) := by
  obtain ⟨u1, v1, hu1, hz1⟩ := round_exists (A 1 c) (B 1 c) (A 4 c) (B 4 c) hz
  obtain ⟨u2, v2, hu2, -⟩ := round_exists (A 2 c) (B 2 c) (A 4 c) (B 4 c) hz
  obtain ⟨u3, v3, hu3, hz3⟩ := round_exists (A 3 c) (B 3 c) (A 4 c) (B 4 c) hz
  have hcA := shear_colA (shearOf (-u1) (-v1) (-u2) (-v2) (-u3) (-v3)) A B c
  have hcB := shear_colB (shearOf (-u1) (-v1) (-u2) (-v2) (-u3) (-v3)) A B c
  refine ⟨shearOf (-u1) (-v1) (-u2) (-v2) (-u3) (-v3), _, _, shear_mul_val hω _ hAB, hcA.1, hcB.1, ?_, ?_, ?_,
    fun h => ?_, fun h => ?_⟩
  · rw [hcA.2.1, hcB.2.1]
    exact hu1
  · rw [hcA.2.2.1, hcB.2.2.1]
    exact hu2
  · rw [hcA.2.2.2.1, hcB.2.2.2.1]
    exact hu3
  · obtain ⟨e1, e2⟩ := hz1 h
    refine ⟨show -u1 = 0 by rw [e1, neg_zero], show -v1 = 0 by rw [e2, neg_zero], ?_, ?_⟩
    · rw [hcA.2.1]
      show A 1 c + -u1 * A 4 c - -v1 * B 4 c = 0
      rw [h.1, e1, e2]
      ring
    · rw [hcB.2.1]
      show B 1 c + -u1 * B 4 c + -v1 * A 4 c - -v1 * B 4 c = 0
      rw [h.2, e1, e2]
      ring
  · obtain ⟨e1, e2⟩ := hz3 h
    refine ⟨show -u3 = 0 by rw [e1, neg_zero], show -v3 = 0 by rw [e2, neg_zero], ?_, ?_⟩
    · rw [hcA.2.2.2.1]
      show A 3 c + -u3 * A 4 c - -v3 * B 4 c = 0
      rw [h.1, e1, e2]
      ring
    · rw [hcB.2.2.2.1]
      show B 3 c + -u3 * B 4 c + -v3 * A 4 c - -v3 * B 4 c = 0
      rw [h.2, e1, e2]
      ring

/-- **The `θ`-shear.** A shear with `x = 0` moves the `ω`-part `β` of `v₀ z̄` into `[−N(z), N(z))` and leaves rows
`1` to `4` of column `c` alone. -/
private theorem theta_step {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    {g : (Matrix (Fin 5) (Fin 5) F)ˣ} {A B : Matrix (Fin 5) (Fin 5) ℤ} (hAB : g.val = eisMat ω A B) (c : Fin 5)
    (hz : 0 < eisN (A 4 c) (B 4 c)) :
    ∃ m : ℤ, ∃ A' B' : Matrix (Fin 5) (Fin 5) ℤ, (shearE hω (thetaData m) * g).val = eisMat ω A' B' ∧
      A' 1 c = A 1 c ∧ B' 1 c = B 1 c ∧ A' 2 c = A 2 c ∧ B' 2 c = B 2 c ∧ A' 3 c = A 3 c ∧ B' 3 c = B 3 c ∧
      A' 4 c = A 4 c ∧ B' 4 c = B 4 c ∧ -eisN (A 4 c) (B 4 c) ≤ B' 0 c * A 4 c - A' 0 c * B 4 c ∧
      B' 0 c * A 4 c - A' 0 c * B 4 c < eisN (A 4 c) (B 4 c) := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ,
      m = (B 0 c * A 4 c - A 0 c * B 4 c + eisN (A 4 c) (B 4 c)) / (2 * eisN (A 4 c) (B 4 c)) := ⟨_, rfl⟩
  obtain ⟨t1, t2⟩ := theta_spec (B 0 c * A 4 c - A 0 c * B 4 c) (eisN (A 4 c) (B 4 c)) hz
  rw [← hm] at t1 t2
  have hcA := shear_colA (thetaData m) A B c
  have hcB := shear_colB (thetaData m) A B c
  have e : ((thetaData m).intPart * B + (thetaData m).omegaPart * A - (thetaData m).omegaPart * B) 0 c * A 4 c -
      ((thetaData m).intPart * A - (thetaData m).omegaPart * B) 0 c * B 4 c =
      B 0 c * A 4 c - A 0 c * B 4 c - 2 * eisN (A 4 c) (B 4 c) * m := by
    rw [hcA.2.2.2.2, hcB.2.2.2.2]
    simp only [thetaData]
    unfold eisN
    ring
  refine ⟨m, _, _, shear_mul_val hω _ hAB, ?_, ?_, ?_, ?_, ?_, ?_, hcA.1, hcB.1, by rw [e]; linarith,
    by rw [e]; linarith⟩
  · rw [hcA.2.1]
    simp only [thetaData]
    ring
  · rw [hcB.2.1]
    simp only [thetaData]
    ring
  · rw [hcA.2.2.1]
    simp only [thetaData]
    ring
  · rw [hcB.2.2.1]
    simp only [thetaData]
    ring
  · rw [hcA.2.2.2.1]
    simp only [thetaData]
    ring
  · rw [hcB.2.2.2.1]
    simp only [thetaData]
    ring

/-- **The cases after one pivot step.** If rows `1, 2, 3` of an isotropic column are at most `3/4` of the pivot's
norm and the `ω`-part of `v₀ z̄` lies in `[−N(z), N(z))`, then rows `0` to `3` vanish, or one of rows `0, 1, 3` is a
nonzero entry of smaller norm than the pivot. -/
private theorem pivot_cases (A B : Matrix (Fin 5) (Fin 5) ℤ) (c : Fin 5) (hN : 0 < eisN (A 4 c) (B 4 c))
    (h1 : 4 * eisN (A 1 c) (B 1 c) ≤ 3 * eisN (A 4 c) (B 4 c))
    (h2 : 4 * eisN (A 2 c) (B 2 c) ≤ 3 * eisN (A 4 c) (B 4 c))
    (h3 : 4 * eisN (A 3 c) (B 3 c) ≤ 3 * eisN (A 4 c) (B 4 c))
    (hb1 : -eisN (A 4 c) (B 4 c) ≤ B 0 c * A 4 c - A 0 c * B 4 c)
    (hb2 : B 0 c * A 4 c - A 0 c * B 4 c < eisN (A 4 c) (B 4 c)) (hiso : hermRe A B c c = 0) :
    (∀ i : Fin 5, i ≠ 4 → A i c = 0 ∧ B i c = 0) ∨ ∃ k : Fin 5, (k = 0 ∨ k = 1 ∨ k = 3) ∧
      ¬(A k c = 0 ∧ B k c = 0) ∧ eisN (A k c) (B k c) < eisN (A 4 c) (B 4 c) := by
  unfold hermRe at hiso
  by_cases hv1 : A 1 c = 0 ∧ B 1 c = 0
  · by_cases hv3 : A 3 c = 0 ∧ B 3 c = 0
    · rw [hv1.1, hv1.2, hv3.1, hv3.2] at hiso
      by_cases hv0 : A 0 c = 0 ∧ B 0 c = 0
      · rw [hv0.1, hv0.2] at hiso
        have hz2 : eisN (A 2 c) (B 2 c) = 0 := by
          unfold eisN
          linarith
        have hv2 := eisN_eq_zero hz2
        left
        intro i hi
        fin_cases i
        exacts [hv0, hv1, hv2, hv3, (hi rfl).elim]
      · right
        refine ⟨0, Or.inl rfl, hv0, ?_⟩
        have key : 4 * (eisN (A 0 c) (B 0 c) * eisN (A 4 c) (B 4 c)) = eisN (A 2 c) (B 2 c) * eisN (A 2 c) (B 2 c) +
            3 * ((B 0 c * A 4 c - A 0 c * B 4 c) * (B 0 c * A 4 c - A 0 c * B 4 c)) := by
          simp only [eisN]
          linear_combination (2 * (A 0 c * A 4 c - A 0 c * B 4 c + B 0 c * B 4 c) - (B 0 c * A 4 c - A 0 c * B 4 c) -
            (A 2 c * A 2 c - A 2 c * B 2 c + B 2 c * B 2 c)) * hiso
        have hE := eisN_nonneg (A 2 c) (B 2 c)
        have hE2 := mul_self_le_mul_self (by linarith : (0 : ℤ) ≤ 4 * eisN (A 2 c) (B 2 c)) h2
        have hB2 : 0 ≤ (eisN (A 4 c) (B 4 c) - (B 0 c * A 4 c - A 0 c * B 4 c)) *
            (eisN (A 4 c) (B 4 c) + (B 0 c * A 4 c - A 0 c * B 4 c)) :=
          mul_nonneg (by linarith) (by linarith)
        have h64 : 64 * eisN (A 0 c) (B 0 c) * eisN (A 4 c) (B 4 c) ≤
            57 * eisN (A 4 c) (B 4 c) * eisN (A 4 c) (B 4 c) := by
          linarith
        have h64' : 64 * eisN (A 0 c) (B 0 c) ≤ 57 * eisN (A 4 c) (B 4 c) := le_of_mul_le_mul_right h64 hN
        linarith
    · right
      exact ⟨3, Or.inr (Or.inr rfl), hv3, by linarith⟩
  · right
    exact ⟨1, Or.inr (Or.inl rfl), hv1, by linarith⟩

/-- **One pivot step.** For `g` in `Γ` with an isotropic column `c` whose row `4` is `z ≠ 0`, a shear `S(p)` keeps
`z` and either clears rows `0` to `3` of column `c` or leaves a nonzero entry of norm below `N(z)` in row `0, 1` or
`3`. The shear has no `e₂` or `f₂` part, and rows `1` and `3` stay zero, when rows `1` and `3` of column `c` vanish. -/
private theorem pivot_step {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) (hind : ∀ a b : ℤ, (a : F) + b * ω = 0 → a = 0 ∧ b = 0)
    {g : (Matrix (Fin 5) (Fin 5) F)ˣ} (hg : g ∈ eisSU hω hstar) {A B : Matrix (Fin 5) (Fin 5) ℤ}
    (hAB : g.val = eisMat ω A B) (c : Fin 5) (hc : antiDiag5 c c = 0) (hz : 0 < eisN (A 4 c) (B 4 c)) :
    ∃ p : ShearData, ∃ A' B' : Matrix (Fin 5) (Fin 5) ℤ, (shearE hω p * g).val = eisMat ω A' B' ∧
      A' 4 c = A 4 c ∧ B' 4 c = B 4 c ∧
      ((∀ i : Fin 5, i ≠ 4 → A' i c = 0 ∧ B' i c = 0) ∨ ∃ k : Fin 5, (k = 0 ∨ k = 1 ∨ k = 3) ∧
        ¬(A' k c = 0 ∧ B' k c = 0) ∧ eisN (A' k c) (B' k c) < eisN (A 4 c) (B 4 c)) ∧
      (A 1 c = 0 ∧ B 1 c = 0 ∧ A 3 c = 0 ∧ B 3 c = 0 → p.a₁ = 0 ∧ p.b₁ = 0 ∧ p.a₃ = 0 ∧ p.b₃ = 0 ∧
        A' 1 c = 0 ∧ B' 1 c = 0 ∧ A' 3 c = 0 ∧ B' 3 c = 0) := by
  obtain ⟨p1, A1, B1, h1, h14a, h14b, hb1, hb2, hb3, ht1, ht3⟩ := round_step hω hAB c hz
  have hz1 : 0 < eisN (A1 4 c) (B1 4 c) := by
    rw [h14a, h14b]
    exact hz
  obtain ⟨m, A2, B2, h2, e1a, e1b, e2a, e2b, e3a, e3b, e4a, e4b, hβ1, hβ2⟩ := theta_step hω h1 c hz1
  have hmem : shearE hω (thetaData m) * (shearE hω p1 * g) ∈ eisSU hω hstar :=
    (eisSU hω hstar).mul_mem (mem_shearE hω hstar _) ((eisSU hω hstar).mul_mem (mem_shearE hω hstar _) hg)
  have hiso := (uni_ids hω hstar hind hmem h2 c c).1
  rw [hc] at hiso
  have hz2 : 0 < eisN (A2 4 c) (B2 4 c) := by
    rw [e4a, e4b]
    exact hz1
  have hcase := pivot_cases A2 B2 c hz2 (by rw [e1a, e1b, e4a, e4b, h14a, h14b]; exact hb1)
    (by rw [e2a, e2b, e4a, e4b, h14a, h14b]; exact hb2) (by rw [e3a, e3b, e4a, e4b, h14a, h14b]; exact hb3)
    (by rw [e4a, e4b]; exact hβ1) (by rw [e4a, e4b]; exact hβ2) hiso
  rw [e4a, e4b, h14a, h14b] at hcase
  refine ⟨(thetaData m).mul p1, A2, B2, ?_, e4a.trans h14a, e4b.trans h14b, hcase, ?_⟩
  · rw [← shearE_mul, mul_assoc]
    exact h2
  · rintro ⟨ha1, hb1', ha3, hb3'⟩
    obtain ⟨u1, u2, w1, w2⟩ := ht1 ⟨ha1, hb1'⟩
    obtain ⟨u3, u4, w3, w4⟩ := ht3 ⟨ha3, hb3'⟩
    exact ⟨show 0 + p1.a₁ = 0 by omega, show 0 + p1.b₁ = 0 by omega, show 0 + p1.a₃ = 0 by omega,
      show 0 + p1.b₃ = 0 by omega, e1a.trans w1, e1b.trans w2, e3a.trans w3, e3b.trans w4⟩

/-! ### Generation by shears: moving entries, clearing columns, and the diagonal -/

/-- Column `c` of `A + Bω` is zero outside row `r`. -/
private def ColAt (A B : Matrix (Fin 5) (Fin 5) ℤ) (c r : Fin 5) : Prop :=
  ∀ i : Fin 5, i ≠ r → A i c = 0 ∧ B i c = 0

/-- `A' + B'ω` has the rows `1` and `3` of `A + Bω`. -/
private def Same13 (A B A' B' : Matrix (Fin 5) (Fin 5) ℤ) : Prop :=
  ∀ j : Fin 5, A' 1 j = A 1 j ∧ B' 1 j = B 1 j ∧ A' 3 j = A 3 j ∧ B' 3 j = B 3 j

private theorem same13_trans {A B A' B' A'' B'' : Matrix (Fin 5) (Fin 5) ℤ} (h : Same13 A B A' B')
    (h' : Same13 A' B' A'' B'') : Same13 A B A'' B'' := fun j =>
  ⟨(h' j).1.trans (h j).1, (h' j).2.1.trans (h j).2.1, (h' j).2.2.1.trans (h j).2.2.1,
    (h' j).2.2.2.trans (h j).2.2.2⟩

/-- The whole-number part of the element `w`: `e₁ ↦ ωf₁`, `u ↦ −ωu`, `f₁ ↦ ωe₁`, fixing `e₂` and `f₂`. -/
private def nwA : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 0]

/-- The `ω`-part of `w`. -/
private def nwB : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 1; 0, 0, 0, 0, 0; 0, 0, -1, 0, 0; 0, 0, 0, 0, 0; 1, 0, 0, 0, 0]

/-- The whole-number part of `w⁻¹`. -/
private def nwiA : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, -1; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; -1, 0, 0, 0, 0]

/-- The `ω`-part of `w⁻¹`. -/
private def nwiB : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, -1; 0, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 0; -1, 0, 0, 0, 0]

/-- The element `v`: `e₁ ↦ e₂ ↦ −e₁` and `f₁ ↦ f₂ ↦ −f₁`, fixing `u`. -/
private def nvA : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, -1, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, -1, 0]

/-- The inverse of `v`. -/
private def nviA : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 1, 0, 0, 0; -1, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, -1; 0, 0, 0, 1, 0]

/-- The permutation matrix that swaps `e₁ ↔ e₂` and `f₁ ↔ f₂`. -/
private def frP : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 1, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, 1, 0]

/-! Frames for the determinants of `antiDiag5` and `frP`: each is `X T Y` with `X Y = 1` and `T` upper triangular. -/

private def frJX : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 1, 0, 1, 0; 1, 0, 0, 0, 1]

private def frJT : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 1; 0, 1, 0, 1, 0; 0, 0, 1, 0, 0; 0, 0, 0, -1, 0; 0, 0, 0, 0, -1]

private def frJY : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, -1, 0, 1, 0; -1, 0, 0, 0, 1]

private def frPX : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 1, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 1, 1]

private def frPT : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 1, 0, 0, 0; 0, -1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 1; 0, 0, 0, 0, -1]

private def frPY : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; -1, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, -1, 1]

/-- The whole-number part of `J S J` for the shear `S` of `nsG1`. -/
private def nT1A : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, -1, 0, 1]

/-- The `ω`-part of `J S J` for the shear `S` of `nsG1`. -/
private def nT1B : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; -1, 0, 0, 0, 0; 0, 0, 0, 0, 0; 1, 0, -1, 0, 0]

/-- `P S P` for the permutation `P = frP` and the shear `S` of `nsG3`, a whole-number matrix. -/
private def nT2A : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 1, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, -1, 1]

private def nsG1 : ShearData := ⟨0, 0, 0, -1, 0, 0, 0, -1, by norm_num⟩

private def nsG2 : ShearData := ⟨0, 0, -1, -1, 0, 0, 0, -1, by norm_num⟩

private def nsG3 : ShearData := ⟨0, 0, 0, 0, -1, 0, 0, 0, by norm_num⟩

/-- `J` as a unit: it swaps `e₁ ↔ f₁` and `e₂ ↔ f₂`. -/
private def genJ {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) : (Matrix (Fin 5) (Fin 5) F)ˣ :=
  mkGL hω antiDiag5 0 antiDiag5 0 ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- `frP` as a unit. -/
private def genP {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) : (Matrix (Fin 5) (Fin 5) F)ˣ :=
  mkGL hω frP 0 frP 0 ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- The element `w` as a unit. -/
private def genW {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) : (Matrix (Fin 5) (Fin 5) F)ˣ :=
  mkGL hω nwA nwB nwiA nwiB ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- The element `v` as a unit. -/
private def genV {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) : (Matrix (Fin 5) (Fin 5) F)ˣ :=
  mkGL hω nvA 0 nviA 0 ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- **The sign change `δ`**, `diag(−1, 1, 1, 1, −1)` in the basis `e₁, e₂, u, f₂, f₁`: it negates `e₁` and `f₁`. -/
def signFlip {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) : (Matrix (Fin 5) (Fin 5) F)ˣ :=
  mkGL hω (Matrix.diagonal ![-1, 1, 1, 1, -1]) 0 (Matrix.diagonal ![-1, 1, 1, 1, -1]) 0
    ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

private theorem signFlip_val {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (signFlip hω).val = eisMat ω (Matrix.diagonal ![-1, 1, 1, 1, -1]) 0 :=
  rfl

/-- A matrix `X T Y` with `X Y = 1` has the determinant of `T`. -/
private theorem det_frame {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    {M X T Y : Matrix (Fin 5) (Fin 5) ℤ} (hXY : X * Y - 0 * 0 = 1 ∧ X * 0 + 0 * Y - 0 * 0 = 0)
    (h1 : M = (X * T - 0 * 0) * Y - (X * 0 + 0 * T - 0 * 0) * 0)
    (h2 : (0 : Matrix (Fin 5) (Fin 5) ℤ) = (X * T - 0 * 0) * 0 + (X * 0 + 0 * T - 0 * 0) * Y -
      (X * 0 + 0 * T - 0 * 0) * 0) :
    (eisMat ω M 0).det = (eisMat ω T 0).det := by
  have e : eisMat ω M 0 = eisMat ω X 0 * eisMat ω T 0 * eisMat ω Y 0 := by
    rw [eisMat_mul hω, eisMat_mul hω]
    exact eisMat_congr h1 h2
  rw [e]
  refine det_conj _ _ _ ?_
  rw [eisMat_mul hω]
  exact eisMat_eq_one hXY.1 hXY.2

private theorem frJT_upper : ∀ i j : Fin 5, j < i → frJT i j = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

private theorem mem_genJ {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) : genJ hω ∈ eisSU hω hstar := by
  refine mem_of_ids hω hstar (show (genJ hω).val = eisMat ω antiDiag5 0 from rfl) (by decide +kernel)
    (by decide +kernel) ?_
  rw [det_frame hω (M := antiDiag5) (X := frJX) (T := frJT) (Y := frJY) ⟨by decide +kernel, by decide +kernel⟩
      (by decide +kernel) (by decide +kernel),
    det_eisMat_upper ω frJT 0 1 0 1 0 1 0 (-1) 0 (-1) 0 frJT_upper upper_zero (by decide +kernel)]
  norm_num

private theorem frPT_upper : ∀ i j : Fin 5, j < i → frPT i j = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

private theorem mem_genP {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) : genP hω ∈ eisSU hω hstar := by
  refine mem_of_ids hω hstar (show (genP hω).val = eisMat ω frP 0 from rfl) (by decide +kernel)
    (by decide +kernel) ?_
  rw [det_frame hω (M := frP) (X := frPX) (T := frPT) (Y := frPY) ⟨by decide +kernel, by decide +kernel⟩
      (by decide +kernel) (by decide +kernel),
    det_eisMat_upper ω frPT 0 1 0 (-1) 0 1 0 1 0 (-1) 0 frPT_upper upper_zero (by decide +kernel)]
  norm_num

/-- **The sign change `δ` lies in `Γ`.** -/
theorem mem_signFlip {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) : signFlip hω ∈ eisSU hω hstar := by
  refine mem_of_ids hω hstar (signFlip_val hω) (by decide +kernel) (by decide +kernel) ?_
  rw [det_eisMat_upper ω (Matrix.diagonal ![-1, 1, 1, 1, -1]) 0 (-1) 0 1 0 1 0 1 0 (-1) 0 (upper_diag _) upper_zero
    (by decide +kernel)]
  norm_num

/-- `w = S(nsU0) · J S(nsG1) J⁻¹ · S(nsG2)`. -/
private theorem genW_word {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    genW hω = shearE hω nsU0 * (genJ hω * shearE hω nsG1 * (genJ hω)⁻¹) * shearE hω nsG2 := by
  have e1 : eisMat ω antiDiag5 0 * eisMat ω nsG1.intPart nsG1.omegaPart * eisMat ω antiDiag5 0 =
      eisMat ω nT1A nT1B := by
    rw [eisMat_mul hω, eisMat_mul hω]
    exact eisMat_congr (by decide +kernel) (by decide +kernel)
  have e2 : eisMat ω nsU0.intPart nsU0.omegaPart * eisMat ω nT1A nT1B * eisMat ω nsG2.intPart nsG2.omegaPart =
      eisMat ω nwA nwB := by
    rw [eisMat_mul hω, eisMat_mul hω]
    exact eisMat_congr (by decide +kernel) (by decide +kernel)
  apply Units.ext
  show eisMat ω nwA nwB = eisMat ω nsU0.intPart nsU0.omegaPart *
    (eisMat ω antiDiag5 0 * eisMat ω nsG1.intPart nsG1.omegaPart * eisMat ω antiDiag5 0) *
    eisMat ω nsG2.intPart nsG2.omegaPart
  rw [e1, e2]

/-- `v = S(nsF0) · P S(nsG3) P⁻¹ · S(nsF0)`. -/
private theorem genV_word {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    genV hω = shearE hω nsF0 * (genP hω * shearE hω nsG3 * (genP hω)⁻¹) * shearE hω nsF0 := by
  have e1 : eisMat ω frP 0 * eisMat ω nsG3.intPart nsG3.omegaPart * eisMat ω frP 0 = eisMat ω nT2A 0 := by
    rw [eisMat_mul hω, eisMat_mul hω]
    exact eisMat_congr (by decide +kernel) (by decide +kernel)
  have e2 : eisMat ω nsF0.intPart nsF0.omegaPart * eisMat ω nT2A 0 * eisMat ω nsF0.intPart nsF0.omegaPart =
      eisMat ω nvA 0 := by
    rw [eisMat_mul hω, eisMat_mul hω]
    exact eisMat_congr (by decide +kernel) (by decide +kernel)
  apply Units.ext
  show eisMat ω nvA 0 = eisMat ω nsF0.intPart nsF0.omegaPart *
    (eisMat ω frP 0 * eisMat ω nsG3.intPart nsG3.omegaPart * eisMat ω frP 0) * eisMat ω nsF0.intPart nsF0.omegaPart
  rw [e1, e2]

private theorem genW_mem {F : Type*} [CommRing F] [StarRing F] {ω : F} {hω : ω ^ 2 + ω + 1 = 0}
    {hstar : star ω = ω ^ 2} {M : Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ}
    (hM : ∀ n ∈ M, ∀ g ∈ eisSU hω hstar, g * n * g⁻¹ ∈ M) (hsh : ∀ p : ShearData, shearE hω p ∈ M) :
    genW hω ∈ M := by
  rw [genW_word hω]
  exact M.mul_mem (M.mul_mem (hsh _) (hM _ (hsh _) _ (mem_genJ hω hstar))) (hsh _)

private theorem genV_mem {F : Type*} [CommRing F] [StarRing F] {ω : F} {hω : ω ^ 2 + ω + 1 = 0}
    {hstar : star ω = ω ^ 2} {M : Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ}
    (hM : ∀ n ∈ M, ∀ g ∈ eisSU hω hstar, g * n * g⁻¹ ∈ M) (hsh : ∀ p : ShearData, shearE hω p ∈ M) :
    genV hω ∈ M := by
  rw [genV_word hω]
  exact M.mul_mem (M.mul_mem (hsh _) (hM _ (hsh _) _ (mem_genP hω hstar))) (hsh _)

private theorem genW_mul_val {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    {g : (Matrix (Fin 5) (Fin 5) F)ˣ} {A B : Matrix (Fin 5) (Fin 5) ℤ} (hAB : g.val = eisMat ω A B) :
    (genW hω * g).val = eisMat ω (nwA * A - nwB * B) (nwA * B + nwB * A - nwB * B) := by
  rw [Units.val_mul, hAB]
  show eisMat ω nwA nwB * eisMat ω A B = _
  exact eisMat_mul hω

private theorem genV_mul_val {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    {g : (Matrix (Fin 5) (Fin 5) F)ˣ} {A B : Matrix (Fin 5) (Fin 5) ℤ} (hAB : g.val = eisMat ω A B) :
    (genV hω * g).val = eisMat ω (nvA * A) (nvA * B) := by
  rw [Units.val_mul, hAB]
  show eisMat ω nvA 0 * eisMat ω A B = _
  rw [eisMat_mul hω]
  simp only [Matrix.zero_mul, sub_zero, add_zero]

/-- The rows of `w(A + Bω)`, whole-number part: `−B₄, A₁, B₂, A₃, −B₀`. -/
private theorem genW_rowA (A B : Matrix (Fin 5) (Fin 5) ℤ) (j : Fin 5) :
    (nwA * A - nwB * B) 0 j = -B 4 j ∧ (nwA * A - nwB * B) 1 j = A 1 j ∧
      (nwA * A - nwB * B) 2 j = B 2 j ∧ (nwA * A - nwB * B) 3 j = A 3 j ∧
      (nwA * A - nwB * B) 4 j = -B 0 j := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_five]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show 0 * A 0 j + 0 * A 1 j + 0 * A 2 j + 0 * A 3 j + 0 * A 4 j -
      (0 * B 0 j + 0 * B 1 j + 0 * B 2 j + 0 * B 3 j + 1 * B 4 j) = _
    ring
  · show 0 * A 0 j + 1 * A 1 j + 0 * A 2 j + 0 * A 3 j + 0 * A 4 j -
      (0 * B 0 j + 0 * B 1 j + 0 * B 2 j + 0 * B 3 j + 0 * B 4 j) = _
    ring
  · show 0 * A 0 j + 0 * A 1 j + 0 * A 2 j + 0 * A 3 j + 0 * A 4 j -
      (0 * B 0 j + 0 * B 1 j + -1 * B 2 j + 0 * B 3 j + 0 * B 4 j) = _
    ring
  · show 0 * A 0 j + 0 * A 1 j + 0 * A 2 j + 1 * A 3 j + 0 * A 4 j -
      (0 * B 0 j + 0 * B 1 j + 0 * B 2 j + 0 * B 3 j + 0 * B 4 j) = _
    ring
  · show 0 * A 0 j + 0 * A 1 j + 0 * A 2 j + 0 * A 3 j + 0 * A 4 j -
      (1 * B 0 j + 0 * B 1 j + 0 * B 2 j + 0 * B 3 j + 0 * B 4 j) = _
    ring

/-- The rows of `w(A + Bω)`, `ω`-part: `A₄ − B₄, B₁, B₂ − A₂, B₃, A₀ − B₀`. -/
private theorem genW_rowB (A B : Matrix (Fin 5) (Fin 5) ℤ) (j : Fin 5) :
    (nwA * B + nwB * A - nwB * B) 0 j = A 4 j - B 4 j ∧ (nwA * B + nwB * A - nwB * B) 1 j = B 1 j ∧
      (nwA * B + nwB * A - nwB * B) 2 j = B 2 j - A 2 j ∧ (nwA * B + nwB * A - nwB * B) 3 j = B 3 j ∧
      (nwA * B + nwB * A - nwB * B) 4 j = A 0 j - B 0 j := by
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_five]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show 0 * B 0 j + 0 * B 1 j + 0 * B 2 j + 0 * B 3 j + 0 * B 4 j +
      (0 * A 0 j + 0 * A 1 j + 0 * A 2 j + 0 * A 3 j + 1 * A 4 j) -
      (0 * B 0 j + 0 * B 1 j + 0 * B 2 j + 0 * B 3 j + 1 * B 4 j) = _
    ring
  · show 0 * B 0 j + 1 * B 1 j + 0 * B 2 j + 0 * B 3 j + 0 * B 4 j +
      (0 * A 0 j + 0 * A 1 j + 0 * A 2 j + 0 * A 3 j + 0 * A 4 j) -
      (0 * B 0 j + 0 * B 1 j + 0 * B 2 j + 0 * B 3 j + 0 * B 4 j) = _
    ring
  · show 0 * B 0 j + 0 * B 1 j + 0 * B 2 j + 0 * B 3 j + 0 * B 4 j +
      (0 * A 0 j + 0 * A 1 j + -1 * A 2 j + 0 * A 3 j + 0 * A 4 j) -
      (0 * B 0 j + 0 * B 1 j + -1 * B 2 j + 0 * B 3 j + 0 * B 4 j) = _
    ring
  · show 0 * B 0 j + 0 * B 1 j + 0 * B 2 j + 1 * B 3 j + 0 * B 4 j +
      (0 * A 0 j + 0 * A 1 j + 0 * A 2 j + 0 * A 3 j + 0 * A 4 j) -
      (0 * B 0 j + 0 * B 1 j + 0 * B 2 j + 0 * B 3 j + 0 * B 4 j) = _
    ring
  · show 0 * B 0 j + 0 * B 1 j + 0 * B 2 j + 0 * B 3 j + 0 * B 4 j +
      (1 * A 0 j + 0 * A 1 j + 0 * A 2 j + 0 * A 3 j + 0 * A 4 j) -
      (1 * B 0 j + 0 * B 1 j + 0 * B 2 j + 0 * B 3 j + 0 * B 4 j) = _
    ring

/-- The rows of `v X`: `−X₁, X₀, X₂, X₄, −X₃`. -/
private theorem genV_row (X : Matrix (Fin 5) (Fin 5) ℤ) (j : Fin 5) :
    (nvA * X) 0 j = -X 1 j ∧ (nvA * X) 1 j = X 0 j ∧ (nvA * X) 2 j = X 2 j ∧ (nvA * X) 3 j = X 4 j ∧
      (nvA * X) 4 j = -X 3 j := by
  simp only [Matrix.mul_apply, Fin.sum_univ_five]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show 0 * X 0 j + -1 * X 1 j + 0 * X 2 j + 0 * X 3 j + 0 * X 4 j = _
    ring
  · show 1 * X 0 j + 0 * X 1 j + 0 * X 2 j + 0 * X 3 j + 0 * X 4 j = _
    ring
  · show 0 * X 0 j + 0 * X 1 j + 1 * X 2 j + 0 * X 3 j + 0 * X 4 j = _
    ring
  · show 0 * X 0 j + 0 * X 1 j + 0 * X 2 j + 0 * X 3 j + 1 * X 4 j = _
    ring
  · show 0 * X 0 j + 0 * X 1 j + 0 * X 2 j + -1 * X 3 j + 0 * X 4 j = _
    ring

private theorem genW_same13 (A B : Matrix (Fin 5) (Fin 5) ℤ) :
    Same13 A B (nwA * A - nwB * B) (nwA * B + nwB * A - nwB * B) := fun j =>
  ⟨(genW_rowA A B j).2.1, (genW_rowB A B j).2.1, (genW_rowA A B j).2.2.2.1, (genW_rowB A B j).2.2.2.1⟩

/-- `w` moves a column that lives in row `4` to row `0`. -/
private theorem genW_col40 {A B : Matrix (Fin 5) (Fin 5) ℤ} {c : Fin 5} (h : ColAt A B c 4) :
    ColAt (nwA * A - nwB * B) (nwA * B + nwB * A - nwB * B) c 0 := by
  obtain ⟨a0, b0⟩ := h 0 (by decide)
  obtain ⟨a1, b1⟩ := h 1 (by decide)
  obtain ⟨a2, b2⟩ := h 2 (by decide)
  obtain ⟨a3, b3⟩ := h 3 (by decide)
  have rA := genW_rowA A B c
  have rB := genW_rowB A B c
  have e1 : (nwA * A - nwB * B) 1 c = 0 ∧ (nwA * B + nwB * A - nwB * B) 1 c = 0 :=
    ⟨rA.2.1.trans a1, rB.2.1.trans b1⟩
  have e2 : (nwA * A - nwB * B) 2 c = 0 ∧ (nwA * B + nwB * A - nwB * B) 2 c = 0 :=
    ⟨rA.2.2.1.trans b2, by linear_combination rB.2.2.1 + b2 - a2⟩
  have e3 : (nwA * A - nwB * B) 3 c = 0 ∧ (nwA * B + nwB * A - nwB * B) 3 c = 0 :=
    ⟨rA.2.2.2.1.trans a3, rB.2.2.2.1.trans b3⟩
  have e4 : (nwA * A - nwB * B) 4 c = 0 ∧ (nwA * B + nwB * A - nwB * B) 4 c = 0 :=
    ⟨by linear_combination rA.2.2.2.2 - b0, by linear_combination rB.2.2.2.2 + a0 - b0⟩
  intro i hi
  fin_cases i
  exacts [(hi rfl).elim, e1, e2, e3, e4]

/-- `w` moves a column that lives in row `0` to row `4`. -/
private theorem genW_col04 {A B : Matrix (Fin 5) (Fin 5) ℤ} {c : Fin 5} (h : ColAt A B c 0) :
    ColAt (nwA * A - nwB * B) (nwA * B + nwB * A - nwB * B) c 4 := by
  obtain ⟨a1, b1⟩ := h 1 (by decide)
  obtain ⟨a2, b2⟩ := h 2 (by decide)
  obtain ⟨a3, b3⟩ := h 3 (by decide)
  obtain ⟨a4, b4⟩ := h 4 (by decide)
  have rA := genW_rowA A B c
  have rB := genW_rowB A B c
  have e0 : (nwA * A - nwB * B) 0 c = 0 ∧ (nwA * B + nwB * A - nwB * B) 0 c = 0 :=
    ⟨by linear_combination rA.1 - b4, by linear_combination rB.1 + a4 - b4⟩
  have e1 : (nwA * A - nwB * B) 1 c = 0 ∧ (nwA * B + nwB * A - nwB * B) 1 c = 0 :=
    ⟨rA.2.1.trans a1, rB.2.1.trans b1⟩
  have e2 : (nwA * A - nwB * B) 2 c = 0 ∧ (nwA * B + nwB * A - nwB * B) 2 c = 0 :=
    ⟨rA.2.2.1.trans b2, by linear_combination rB.2.2.1 + b2 - a2⟩
  have e3 : (nwA * A - nwB * B) 3 c = 0 ∧ (nwA * B + nwB * A - nwB * B) 3 c = 0 :=
    ⟨rA.2.2.2.1.trans a3, rB.2.2.2.1.trans b3⟩
  intro i hi
  fin_cases i
  exacts [e0, e1, e2, e3, (hi rfl).elim]

/-- A shear with no `e₂` or `f₂` part keeps rows `1` and `3`. -/
private theorem shear_same13 {p : ShearData} (hp : p.a₁ = 0 ∧ p.b₁ = 0 ∧ p.a₃ = 0 ∧ p.b₃ = 0)
    (A B : Matrix (Fin 5) (Fin 5) ℤ) :
    Same13 A B (p.intPart * A - p.omegaPart * B) (p.intPart * B + p.omegaPart * A - p.omegaPart * B) := by
  intro j
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have cA := shear_colA p A B j
  have cB := shear_colB p A B j
  exact ⟨by linear_combination cA.2.1 + A 4 j * h1 - B 4 j * h2,
    by linear_combination cB.2.1 + B 4 j * h1 + (A 4 j - B 4 j) * h2,
    by linear_combination cA.2.2.2.1 + A 4 j * h3 - B 4 j * h4,
    by linear_combination cB.2.2.2.1 + B 4 j * h3 + (A 4 j - B 4 j) * h4⟩

/-- A shear keeps a column that lives in row `0`. -/
private theorem shear_col0 (p : ShearData) {A B : Matrix (Fin 5) (Fin 5) ℤ} {c : Fin 5} (h : ColAt A B c 0) :
    ColAt (p.intPart * A - p.omegaPart * B) (p.intPart * B + p.omegaPart * A - p.omegaPart * B) c 0 := by
  obtain ⟨a1, b1⟩ := h 1 (by decide)
  obtain ⟨a2, b2⟩ := h 2 (by decide)
  obtain ⟨a3, b3⟩ := h 3 (by decide)
  obtain ⟨a4, b4⟩ := h 4 (by decide)
  have cA := shear_colA p A B c
  have cB := shear_colB p A B c
  have e1 : (p.intPart * A - p.omegaPart * B) 1 c = 0 ∧
      (p.intPart * B + p.omegaPart * A - p.omegaPart * B) 1 c = 0 :=
    ⟨by linear_combination cA.2.1 + a1 + p.a₁ * a4 - p.b₁ * b4,
      by linear_combination cB.2.1 + b1 + p.a₁ * b4 + p.b₁ * a4 - p.b₁ * b4⟩
  have e2 : (p.intPart * A - p.omegaPart * B) 2 c = 0 ∧
      (p.intPart * B + p.omegaPart * A - p.omegaPart * B) 2 c = 0 :=
    ⟨by linear_combination cA.2.2.1 + a2 + p.a₂ * a4 - p.b₂ * b4,
      by linear_combination cB.2.2.1 + b2 + p.a₂ * b4 + p.b₂ * a4 - p.b₂ * b4⟩
  have e3 : (p.intPart * A - p.omegaPart * B) 3 c = 0 ∧
      (p.intPart * B + p.omegaPart * A - p.omegaPart * B) 3 c = 0 :=
    ⟨by linear_combination cA.2.2.2.1 + a3 + p.a₃ * a4 - p.b₃ * b4,
      by linear_combination cB.2.2.2.1 + b3 + p.a₃ * b4 + p.b₃ * a4 - p.b₃ * b4⟩
  have e4 : (p.intPart * A - p.omegaPart * B) 4 c = 0 ∧
      (p.intPart * B + p.omegaPart * A - p.omegaPart * B) 4 c = 0 :=
    ⟨cA.1.trans a4, cB.1.trans b4⟩
  intro i hi
  fin_cases i
  exacts [(hi rfl).elim, e1, e2, e3, e4]

/-- `h(gₐ, g_b)` when column `b` lives in row `4`. -/
private theorem herm_r4 {A B : Matrix (Fin 5) (Fin 5) ℤ} {b : Fin 5} (h : ColAt A B b 4) (a : Fin 5) :
    hermRe A B a b = (A 0 a - B 0 a) * A 4 b + B 0 a * B 4 b ∧
      hermIm A B a b = A 0 a * B 4 b - B 0 a * A 4 b := by
  obtain ⟨z0, w0⟩ := h 0 (by decide)
  obtain ⟨z1, w1⟩ := h 1 (by decide)
  obtain ⟨z2, w2⟩ := h 2 (by decide)
  obtain ⟨z3, w3⟩ := h 3 (by decide)
  unfold hermRe hermIm
  rw [z0, w0, z1, w1, z2, w2, z3, w3]
  constructor <;> ring

/-- `h(gₐ, g_b)` when column `b` lives in row `0`. -/
private theorem herm_r0 {A B : Matrix (Fin 5) (Fin 5) ℤ} {b : Fin 5} (h : ColAt A B b 0) (a : Fin 5) :
    hermRe A B a b = (A 4 a - B 4 a) * A 0 b + B 4 a * B 0 b ∧
      hermIm A B a b = A 4 a * B 0 b - B 4 a * A 0 b := by
  obtain ⟨z1, w1⟩ := h 1 (by decide)
  obtain ⟨z2, w2⟩ := h 2 (by decide)
  obtain ⟨z3, w3⟩ := h 3 (by decide)
  obtain ⟨z4, w4⟩ := h 4 (by decide)
  unfold hermRe hermIm
  rw [z1, w1, z2, w2, z3, w3, z4, w4]
  constructor <;> ring

/-- `h(gₐ, g_b)` when column `b` lives in row `1`. -/
private theorem herm_r1 {A B : Matrix (Fin 5) (Fin 5) ℤ} {b : Fin 5} (h : ColAt A B b 1) (a : Fin 5) :
    hermRe A B a b = (A 3 a - B 3 a) * A 1 b + B 3 a * B 1 b ∧
      hermIm A B a b = A 3 a * B 1 b - B 3 a * A 1 b := by
  obtain ⟨z0, w0⟩ := h 0 (by decide)
  obtain ⟨z2, w2⟩ := h 2 (by decide)
  obtain ⟨z3, w3⟩ := h 3 (by decide)
  obtain ⟨z4, w4⟩ := h 4 (by decide)
  unfold hermRe hermIm
  rw [z0, w0, z2, w2, z3, w3, z4, w4]
  constructor <;> ring

/-- An isotropic column whose rows `0` and `4`, and row `1` or row `3`, vanish has row `2` zero. -/
private theorem iso_mid {A B : Matrix (Fin 5) (Fin 5) ℤ} {c : Fin 5} (hiso : hermRe A B c c = 0)
    (h0 : A 0 c = 0 ∧ B 0 c = 0) (h4 : A 4 c = 0 ∧ B 4 c = 0)
    (h13 : (A 1 c = 0 ∧ B 1 c = 0) ∨ (A 3 c = 0 ∧ B 3 c = 0)) : A 2 c = 0 ∧ B 2 c = 0 := by
  unfold hermRe at hiso
  rw [h0.1, h0.2, h4.1, h4.2] at hiso
  refine eisN_eq_zero ?_
  unfold eisN
  rcases h13 with h | h
  · rw [h.1, h.2] at hiso
    linear_combination hiso
  · rw [h.1, h.2] at hiso
    linear_combination hiso

/-- If `x̄z = 0` with `z ≠ 0` in `ℤ[ω]`, then `x = 0`. -/
private theorem pair_zero {x1 x2 z1 z2 : ℤ} (hP : (x1 - x2) * z1 + x2 * z2 = 0) (hQ : x1 * z2 - x2 * z1 = 0)
    (hN : 0 < eisN z1 z2) : x1 = 0 ∧ x2 = 0 := by
  have e2 : eisN z1 z2 * x2 = 0 := by
    unfold eisN
    linear_combination z2 * hP - z1 * hQ
  have e1 : eisN z1 z2 * x1 = 0 := by
    unfold eisN
    linear_combination z1 * hP + (z2 - z1) * hQ
  exact ⟨(mul_eq_zero.1 e1).resolve_left hN.ne', (mul_eq_zero.1 e2).resolve_left hN.ne'⟩

/-- If `x̄z = 1` in `ℤ[ω]`, then `x` and `z` have norm one. -/
private theorem unit_of_conj {x1 x2 z1 z2 : ℤ} (hP : (x1 - x2) * z1 + x2 * z2 = 1) (hQ : x1 * z2 - x2 * z1 = 0) :
    eisN x1 x2 = 1 ∧ eisN z1 z2 = 1 := by
  have key : eisN x1 x2 * eisN z1 z2 = eisN ((x1 - x2) * z1 + x2 * z2) (x1 * z2 - x2 * z1) := by
    unfold eisN
    ring
  rw [hP, hQ] at key
  have k1 : eisN x1 x2 * eisN z1 z2 = 1 := key.trans (by unfold eisN; norm_num)
  have hm := eisN_nonneg x1 x2
  have hn := eisN_nonneg z1 z2
  have hm0 : eisN x1 x2 ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at k1
    exact absurd k1 zero_ne_one
  have hn0 : eisN z1 z2 ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at k1
    exact absurd k1 zero_ne_one
  have hm1 : 1 ≤ eisN x1 x2 := by omega
  have hn1 : 1 ≤ eisN z1 z2 := by omega
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hm1) (sub_nonneg.2 hn1)]

/-- The six units of `ℤ[ω]`: `±1, ±ω, ±(1 + ω)`. -/
private theorem eisN_one_cases {x y : ℤ} (h : eisN x y = 1) :
    (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1) ∨ (x = 1 ∧ y = 1) ∨
      (x = -1 ∧ y = -1) := by
  have h4 := eisN_four x y
  rw [h] at h4
  have hy : y * y ≤ 1 := by nlinarith [mul_self_nonneg (2 * x - y)]
  have hx : x * x ≤ 1 := by nlinarith [mul_self_nonneg (2 * y - x)]
  have hy1 : -1 ≤ y := by nlinarith
  have hy2 : y ≤ 1 := by nlinarith
  have hx1 : -1 ≤ x := by nlinarith
  have hx2 : x ≤ 1 := by nlinarith
  unfold eisN at h
  interval_cases x <;> interval_cases y <;> omega

/-- A column `c` of `g ∈ Γ` with `antiDiag5 c c = 0` has a nonzero entry in row `0, 1, 3` or `4`. -/
private theorem col_entry {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) (hind : ∀ a b : ℤ, (a : F) + b * ω = 0 → a = 0 ∧ b = 0)
    {g : (Matrix (Fin 5) (Fin 5) F)ˣ} (hg : g ∈ eisSU hω hstar) {A B : Matrix (Fin 5) (Fin 5) ℤ}
    (hAB : g.val = eisMat ω A B) (c : Fin 5) (hc : antiDiag5 c c = 0) :
    ∃ k : Fin 5, (k = 0 ∨ k = 1 ∨ k = 3 ∨ k = 4) ∧ ¬(A k c = 0 ∧ B k c = 0) := by
  by_cases h0 : A 0 c = 0 ∧ B 0 c = 0
  · by_cases h1 : A 1 c = 0 ∧ B 1 c = 0
    · by_cases h3 : A 3 c = 0 ∧ B 3 c = 0
      · by_cases h4 : A 4 c = 0 ∧ B 4 c = 0
        · exfalso
          have hiso : hermRe A B c c = 0 := (uni_ids hω hstar hind hg hAB c c).1.trans hc
          have h2 := iso_mid hiso h0 h4 (Or.inl h1)
          have hcol : ∀ i : Fin 5, eisMat ω A B i c = 0 := by
            intro i
            have hz : A i c = 0 ∧ B i c = 0 := by
              fin_cases i
              exacts [h0, h1, h2, h3, h4]
            simp only [eisMat, Matrix.of_apply, hz.1, hz.2, Int.cast_zero, zero_mul, add_zero]
          have hdet := ((mem_eisSU hω hstar g).1 hg).2.2
          rw [hAB, Matrix.det_eq_zero_of_column_eq_zero c hcol] at hdet
          have h10 := hind 1 0 (by rw [Int.cast_one, Int.cast_zero, zero_mul, add_zero]; exact hdet.symm)
          exact absurd h10.1 one_ne_zero
        · exact ⟨4, Or.inr (Or.inr (Or.inr rfl)), h4⟩
      · exact ⟨3, Or.inr (Or.inr (Or.inl rfl)), h3⟩
    · exact ⟨1, Or.inr (Or.inl rfl), h1⟩
  · exact ⟨0, Or.inl rfl, h0⟩

/-- **Moving an entry to row `4`.** For `k = 0, 1, 3` an element of `M` moves row `k` of `g` to row `4`, up to a
unit, so the norm of the entry in column `c` is kept; for `k = 0` rows `1` and `3` are kept. -/
private theorem move_row {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    {M : Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ} (hW : genW hω ∈ M) (hV : genV hω ∈ M)
    {g : (Matrix (Fin 5) (Fin 5) F)ˣ} {A B : Matrix (Fin 5) (Fin 5) ℤ} (hAB : g.val = eisMat ω A B)
    (c k : Fin 5) (hk : k = 0 ∨ k = 1 ∨ k = 3) :
    ∃ n ∈ M, ∃ A' B' : Matrix (Fin 5) (Fin 5) ℤ, (n * g).val = eisMat ω A' B' ∧
      eisN (A' 4 c) (B' 4 c) = eisN (A k c) (B k c) ∧ (k = 0 → Same13 A B A' B') := by
  rcases hk with rfl | rfl | rfl
  · refine ⟨genW hω, hW, nwA * A - nwB * B, nwA * B + nwB * A - nwB * B, genW_mul_val hω hAB, ?_,
      fun _ => genW_same13 A B⟩
    rw [(genW_rowA A B c).2.2.2.2, (genW_rowB A B c).2.2.2.2]
    unfold eisN
    ring
  · have h := genW_mul_val hω (genV_mul_val hω hAB)
    rw [← mul_assoc] at h
    refine ⟨genW hω * genV hω, M.mul_mem hW hV, _, _, h, ?_, fun h1 => absurd h1 (by decide)⟩
    rw [(genW_rowA (nvA * A) (nvA * B) c).2.2.2.2, (genW_rowB (nvA * A) (nvA * B) c).2.2.2.2,
      (genV_row A c).1, (genV_row B c).1]
    unfold eisN
    ring
  · refine ⟨genV hω, hV, nvA * A, nvA * B, genV_mul_val hω hAB, ?_, fun h1 => absurd h1 (by decide)⟩
    rw [(genV_row A c).2.2.2.2, (genV_row B c).2.2.2.2]
    unfold eisN
    ring

/-- **Descent on the pivot's norm.** If row `4` of an isotropic column `c` of `g ∈ Γ` is nonzero, an element of `M`
clears rows `0` to `3` of column `c`; where rows `1` and `3` of column `c` vanish, it keeps rows `1` and `3`. -/
private theorem descent {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) (hind : ∀ a b : ℤ, (a : F) + b * ω = 0 → a = 0 ∧ b = 0)
    {M : Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ} (hMG : ∀ n ∈ M, n ∈ eisSU hω hstar)
    (hsh : ∀ p : ShearData, shearE hω p ∈ M) (hW : genW hω ∈ M) (hV : genV hω ∈ M) (c : Fin 5)
    (hc : antiDiag5 c c = 0) (b : ℕ) :
    ∀ g ∈ eisSU hω hstar, ∀ A B : Matrix (Fin 5) (Fin 5) ℤ, g.val = eisMat ω A B →
      0 < eisN (A 4 c) (B 4 c) → eisN (A 4 c) (B 4 c) ≤ b →
      ∃ n ∈ M, ∃ A' B' : Matrix (Fin 5) (Fin 5) ℤ, (n * g).val = eisMat ω A' B' ∧ ColAt A' B' c 4 ∧
        (A 1 c = 0 ∧ B 1 c = 0 ∧ A 3 c = 0 ∧ B 3 c = 0 → Same13 A B A' B') := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro g hg A B hAB hz hb
    obtain ⟨p, A1, B1, h1, -, -, hcase, htr⟩ := pivot_step hω hstar hind hg hAB c hc hz
    have hrel := eisMat_inj hind (h1.symm.trans (shear_mul_val hω p hAB))
    have hs1 : A 1 c = 0 ∧ B 1 c = 0 ∧ A 3 c = 0 ∧ B 3 c = 0 → Same13 A B A1 B1 := by
      intro ht
      obtain ⟨q1, q2, q3, q4, -⟩ := htr ht
      rw [hrel.1, hrel.2]
      exact shear_same13 ⟨q1, q2, q3, q4⟩ A B
    rcases hcase with hdone | ⟨k, hk, hnz, hlt⟩
    · exact ⟨shearE hω p, hsh p, A1, B1, h1, hdone, hs1⟩
    · have hg1 : shearE hω p * g ∈ eisSU hω hstar := (eisSU hω hstar).mul_mem (hMG _ (hsh p)) hg
      obtain ⟨n2, hn2M, A2, B2, h2, hn2, hs2⟩ := move_row hω hW hV h1 c k hk
      have hg2 : n2 * (shearE hω p * g) ∈ eisSU hω hstar := (eisSU hω hstar).mul_mem (hMG _ hn2M) hg1
      have hpos : 0 < eisN (A2 4 c) (B2 4 c) := by
        rw [hn2]
        exact eisN_pos hnz
      obtain ⟨n3, hn3M, A3, B3, h3, hcol3, hs3⟩ := ih (b - 1) (by omega) _ hg2 A2 B2 h2 hpos (by omega)
      refine ⟨n3 * n2 * shearE hω p, M.mul_mem (M.mul_mem hn3M hn2M) (hsh p), A3, B3, ?_, hcol3, ?_⟩
      · rw [mul_assoc, mul_assoc]
        exact h3
      · intro ht
        obtain ⟨-, -, -, -, r1, r2, r3, r4⟩ := htr ht
        have hk0 : k = 0 := by
          rcases hk with hk | hk | hk
          · exact hk
          · rw [hk] at hnz
            exact (hnz ⟨r1, r2⟩).elim
          · rw [hk] at hnz
            exact (hnz ⟨r3, r4⟩).elim
        have s2 := hs2 hk0
        have s3 := hs3 ⟨(s2 c).1.trans r1, (s2 c).2.1.trans r2, (s2 c).2.2.1.trans r3, (s2 c).2.2.2.trans r4⟩
        exact same13_trans (same13_trans (hs1 ht) s2) s3

/-- **Clearing a column.** For an isotropic column `c` of `g ∈ Γ`, an element of `M` makes column `c` zero outside
row `4`; where rows `1` and `3` of column `c` vanish, it keeps rows `1` and `3`. -/
private theorem clear_col {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) (hind : ∀ a b : ℤ, (a : F) + b * ω = 0 → a = 0 ∧ b = 0)
    {M : Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ} (hMG : ∀ n ∈ M, n ∈ eisSU hω hstar)
    (hsh : ∀ p : ShearData, shearE hω p ∈ M) (hW : genW hω ∈ M) (hV : genV hω ∈ M) (c : Fin 5)
    (hc : antiDiag5 c c = 0) {g : (Matrix (Fin 5) (Fin 5) F)ˣ} (hg : g ∈ eisSU hω hstar)
    {A B : Matrix (Fin 5) (Fin 5) ℤ} (hAB : g.val = eisMat ω A B) :
    ∃ n ∈ M, ∃ A' B' : Matrix (Fin 5) (Fin 5) ℤ, (n * g).val = eisMat ω A' B' ∧ ColAt A' B' c 4 ∧
      (A 1 c = 0 ∧ B 1 c = 0 ∧ A 3 c = 0 ∧ B 3 c = 0 → Same13 A B A' B') := by
  obtain ⟨k, hk, hnz⟩ := col_entry hω hstar hind hg hAB c hc
  by_cases h4 : k = 4
  · rw [h4] at hnz
    exact descent hω hstar hind hMG hsh hW hV c hc (eisN (A 4 c) (B 4 c)).toNat g hg A B hAB (eisN_pos hnz)
      (Int.self_le_toNat _)
  · have hk' : k = 0 ∨ k = 1 ∨ k = 3 := by
      rcases hk with hk | hk | hk | hk
      · exact Or.inl hk
      · exact Or.inr (Or.inl hk)
      · exact Or.inr (Or.inr hk)
      · exact absurd hk h4
    obtain ⟨n1, hn1M, A1, B1, h1, hn1, hs1⟩ := move_row hω hW hV hAB c k hk'
    have hg1 : n1 * g ∈ eisSU hω hstar := (eisSU hω hstar).mul_mem (hMG _ hn1M) hg
    have hpos : 0 < eisN (A1 4 c) (B1 4 c) := by
      rw [hn1]
      exact eisN_pos hnz
    obtain ⟨n2, hn2M, A2, B2, h2, hcol, hs2⟩ := descent hω hstar hind hMG hsh hW hV c hc
      (eisN (A1 4 c) (B1 4 c)).toNat _ hg1 A1 B1 h1 hpos (Int.self_le_toNat _)
    refine ⟨n2 * n1, M.mul_mem hn2M hn1M, A2, B2, ?_, hcol, ?_⟩
    · rw [mul_assoc]
      exact h2
    · intro ht
      have hk0 : k = 0 := by
        rcases hk' with hk | hk | hk
        · exact hk
        · rw [hk] at hnz
          exact (hnz ⟨ht.1, ht.2.1⟩).elim
        · rw [hk] at hnz
          exact (hnz ⟨ht.2.2.1, ht.2.2.2⟩).elim
      have s1 := hs1 hk0
      exact same13_trans s1 (hs2 ⟨(s1 c).1.trans ht.1, (s1 c).2.1.trans ht.2.1, (s1 c).2.2.1.trans ht.2.2.1,
        (s1 c).2.2.2.trans ht.2.2.2⟩)

/-- **Clearing the partner column.** If column `c` of `g ∈ Γ` lives in row `4` and `h(e_{c'}, e_c) = 1` with `c'`
isotropic, an element of `M` keeps column `c` in row `4` and makes column `c'` zero outside row `0`; where rows `1`
and `3` of column `c'` vanish, it keeps rows `1` and `3`. -/
private theorem clean_partner {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) (hind : ∀ a b : ℤ, (a : F) + b * ω = 0 → a = 0 ∧ b = 0)
    {M : Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ} (hMG : ∀ n ∈ M, n ∈ eisSU hω hstar)
    (hsh : ∀ p : ShearData, shearE hω p ∈ M) (hW : genW hω ∈ M) {g : (Matrix (Fin 5) (Fin 5) F)ˣ}
    (hg : g ∈ eisSU hω hstar) {A B : Matrix (Fin 5) (Fin 5) ℤ} (hAB : g.val = eisMat ω A B) (c c' : Fin 5)
    (hcc : antiDiag5 c' c = 1) (hc' : antiDiag5 c' c' = 0) (hcol : ColAt A B c 4) :
    ∃ n ∈ M, ∃ A' B' : Matrix (Fin 5) (Fin 5) ℤ, (n * g).val = eisMat ω A' B' ∧ ColAt A' B' c 4 ∧
      ColAt A' B' c' 0 ∧ (A 1 c' = 0 ∧ B 1 c' = 0 ∧ A 3 c' = 0 ∧ B 3 c' = 0 → Same13 A B A' B') := by
  have hu := uni_ids hω hstar hind hg hAB c' c
  have hr := herm_r4 hcol c'
  have hunit := (unit_of_conj (hr.1.symm.trans (hu.1.trans hcc)) (hr.2.symm.trans hu.2)).1
  have h1 := genW_mul_val hω hAB
  have hg1 : genW hω * g ∈ eisSU hω hstar := (eisSU hω hstar).mul_mem (hMG _ hW) hg
  have hN1 : eisN ((nwA * A - nwB * B) 4 c') ((nwA * B + nwB * A - nwB * B) 4 c') = 1 := by
    rw [(genW_rowA A B c').2.2.2.2, (genW_rowB A B c').2.2.2.2]
    refine Eq.trans ?_ hunit
    unfold eisN
    ring
  have hz1 : 0 < eisN ((nwA * A - nwB * B) 4 c') ((nwA * B + nwB * A - nwB * B) 4 c') := by
    rw [hN1]
    exact one_pos
  obtain ⟨p, A2, B2, h2, -, -, hcase, htr⟩ := pivot_step hω hstar hind hg1 h1 c' hc' hz1
  have hrel := eisMat_inj hind (h2.symm.trans (shear_mul_val hω p h1))
  have hdone : ColAt A2 B2 c' 4 := by
    rcases hcase with hd | ⟨k, -, hnz, hlt⟩
    · exact hd
    · exfalso
      have hpos := eisN_pos hnz
      rw [hN1] at hlt
      omega
  have hcol2 : ColAt A2 B2 c 0 := by
    rw [hrel.1, hrel.2]
    exact shear_col0 p (genW_col40 hcol)
  have h3 := genW_mul_val hω h2
  refine ⟨genW hω * shearE hω p * genW hω, M.mul_mem (M.mul_mem hW (hsh p)) hW, nwA * A2 - nwB * B2,
    nwA * B2 + nwB * A2 - nwB * B2, ?_, genW_col04 hcol2, genW_col40 hdone, ?_⟩
  · rw [mul_assoc, mul_assoc]
    exact h3
  · intro ht
    have s1 := genW_same13 A B
    obtain ⟨q1, q2, q3, q4, -⟩ := htr ⟨(s1 c').1.trans ht.1, (s1 c').2.1.trans ht.2.1,
      (s1 c').2.2.1.trans ht.2.2.1, (s1 c').2.2.2.trans ht.2.2.2⟩
    have s2 : Same13 (nwA * A - nwB * B) (nwA * B + nwB * A - nwB * B) A2 B2 := by
      rw [hrel.1, hrel.2]
      exact shear_same13 ⟨q1, q2, q3, q4⟩ _ _
    exact same13_trans (same13_trans s1 s2) (genW_same13 A2 B2)

/-- **Reduction to a diagonal matrix.** For `g ∈ Γ` an element `n` of `M` makes `n g` diagonal: clear column `f₁`
and its partner `e₁`, move them to `e₂` and `f₂`, clear column `f₂` and its partner `e₂` without touching rows `1` and
`3`, and read off the remaining zeros from `gᴴ J g = J`. -/
private theorem reduce_diag {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) (hind : ∀ a b : ℤ, (a : F) + b * ω = 0 → a = 0 ∧ b = 0)
    {M : Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ} (hMG : ∀ n ∈ M, n ∈ eisSU hω hstar)
    (hsh : ∀ p : ShearData, shearE hω p ∈ M) (hW : genW hω ∈ M) (hV : genV hω ∈ M)
    {g : (Matrix (Fin 5) (Fin 5) F)ˣ} (hg : g ∈ eisSU hω hstar) :
    ∃ n ∈ M, ∃ a b : Fin 5 → ℤ, (n * g).val = eisMat ω (Matrix.diagonal a) (Matrix.diagonal b) := by
  have ad0 : ∀ j : Fin 5, j ≠ 4 → antiDiag5 j 0 = 0 := by decide +kernel
  have ad1 : ∀ j : Fin 5, j ≠ 3 → antiDiag5 j 1 = 0 := by decide +kernel
  have ad3 : ∀ j : Fin 5, j ≠ 1 → antiDiag5 j 3 = 0 := by decide +kernel
  have ad4 : ∀ j : Fin 5, j ≠ 0 → antiDiag5 j 4 = 0 := by decide +kernel
  obtain ⟨A, B, hAB⟩ := ((mem_eisSU hω hstar g).1 hg).1
  -- the first pass: columns `4` and `0`
  obtain ⟨n1, hn1, A1, B1, h1, hc1, -⟩ := clear_col hω hstar hind hMG hsh hW hV 4 (by decide +kernel) hg hAB
  have hg1 : n1 * g ∈ eisSU hω hstar := (eisSU hω hstar).mul_mem (hMG _ hn1) hg
  obtain ⟨n2, hn2, A2, B2, h2, hc24, hc20, -⟩ :=
    clean_partner hω hstar hind hMG hsh hW hg1 h1 4 0 (by decide +kernel) (by decide +kernel) hc1
  have hg2 : n2 * (n1 * g) ∈ eisSU hω hstar := (eisSU hω hstar).mul_mem (hMG _ hn2) hg1
  have hu2 := uni_ids hω hstar hind hg2 h2
  have hN2 := unit_of_conj ((herm_r4 hc24 0).1.symm.trans ((hu2 0 4).1.trans (by decide +kernel)))
    ((herm_r4 hc24 0).2.symm.trans (hu2 0 4).2)
  have hrow0 : ∀ j : Fin 5, j ≠ 0 → A2 0 j = 0 ∧ B2 0 j = 0 := fun j hj =>
    pair_zero ((herm_r4 hc24 j).1.symm.trans ((hu2 j 4).1.trans (ad4 j hj)))
      ((herm_r4 hc24 j).2.symm.trans (hu2 j 4).2) (lt_of_lt_of_eq one_pos hN2.2.symm)
  have hrow4 : ∀ j : Fin 5, j ≠ 4 → A2 4 j = 0 ∧ B2 4 j = 0 := fun j hj =>
    pair_zero ((herm_r0 hc20 j).1.symm.trans ((hu2 j 0).1.trans (ad0 j hj)))
      ((herm_r0 hc20 j).2.symm.trans (hu2 j 0).2) (lt_of_lt_of_eq one_pos hN2.1.symm)
  -- move rows `0` and `4` to rows `1` and `3`
  have h3 := genV_mul_val hω h2
  have hg3 : genV hω * (n2 * (n1 * g)) ∈ eisSU hω hstar := (eisSU hω hstar).mul_mem (hMG _ hV) hg2
  -- the second pass: columns `3` and `1`, keeping rows `1` and `3`
  obtain ⟨n4, hn4, A4, B4, h4, hc43, hs4⟩ := clear_col hω hstar hind hMG hsh hW hV 3 (by decide +kernel) hg3 h3
  have s4 := hs4 ⟨(genV_row A2 3).2.1.trans (hrow0 3 (by decide)).1,
    (genV_row B2 3).2.1.trans (hrow0 3 (by decide)).2, (genV_row A2 3).2.2.2.1.trans (hrow4 3 (by decide)).1,
    (genV_row B2 3).2.2.2.1.trans (hrow4 3 (by decide)).2⟩
  have hg4 : n4 * (genV hω * (n2 * (n1 * g))) ∈ eisSU hω hstar := (eisSU hω hstar).mul_mem (hMG _ hn4) hg3
  obtain ⟨n5, hn5, A5, B5, h5, hc53, hc51, hs5⟩ :=
    clean_partner hω hstar hind hMG hsh hW hg4 h4 3 1 (by decide +kernel) (by decide +kernel) hc43
  have s5 := hs5 ⟨(s4 1).1.trans ((genV_row A2 1).2.1.trans (hrow0 1 (by decide)).1),
    (s4 1).2.1.trans ((genV_row B2 1).2.1.trans (hrow0 1 (by decide)).2),
    (s4 1).2.2.1.trans ((genV_row A2 1).2.2.2.1.trans (hrow4 1 (by decide)).1),
    (s4 1).2.2.2.trans ((genV_row B2 1).2.2.2.1.trans (hrow4 1 (by decide)).2)⟩
  have s45 := same13_trans s4 s5
  have hg5 : n5 * (n4 * (genV hω * (n2 * (n1 * g)))) ∈ eisSU hω hstar :=
    (eisSU hω hstar).mul_mem (hMG _ hn5) hg4
  -- the zeros of the last matrix
  have hu5 := uni_ids hω hstar hind hg5 h5
  have hN5 := unit_of_conj ((herm_r4 hc53 1).1.symm.trans ((hu5 1 3).1.trans (by decide +kernel)))
    ((herm_r4 hc53 1).2.symm.trans (hu5 1 3).2)
  have R0 : ∀ j : Fin 5, j ≠ 1 → A5 0 j = 0 ∧ B5 0 j = 0 := fun j hj =>
    pair_zero ((herm_r4 hc53 j).1.symm.trans ((hu5 j 3).1.trans (ad3 j hj)))
      ((herm_r4 hc53 j).2.symm.trans (hu5 j 3).2) (lt_of_lt_of_eq one_pos hN5.2.symm)
  have R4 : ∀ j : Fin 5, j ≠ 3 → A5 4 j = 0 ∧ B5 4 j = 0 := fun j hj =>
    pair_zero ((herm_r0 hc51 j).1.symm.trans ((hu5 j 1).1.trans (ad1 j hj)))
      ((herm_r0 hc51 j).2.symm.trans (hu5 j 1).2) (lt_of_lt_of_eq one_pos hN5.1.symm)
  have R1 : ∀ j : Fin 5, j ≠ 0 → A5 1 j = 0 ∧ B5 1 j = 0 := fun j hj =>
    ⟨(s45 j).1.trans ((genV_row A2 j).2.1.trans (hrow0 j hj).1),
      (s45 j).2.1.trans ((genV_row B2 j).2.1.trans (hrow0 j hj).2)⟩
  have R3 : ∀ j : Fin 5, j ≠ 4 → A5 3 j = 0 ∧ B5 3 j = 0 := fun j hj =>
    ⟨(s45 j).2.2.1.trans ((genV_row A2 j).2.2.2.1.trans (hrow4 j hj).1),
      (s45 j).2.2.2.trans ((genV_row B2 j).2.2.2.1.trans (hrow4 j hj).2)⟩
  have r20 : A5 2 0 = 0 ∧ B5 2 0 = 0 :=
    iso_mid ((hu5 0 0).1.trans (by decide +kernel)) (R0 0 (by decide)) (R4 0 (by decide))
      (Or.inr (R3 0 (by decide)))
  have r24 : A5 2 4 = 0 ∧ B5 2 4 = 0 :=
    iso_mid ((hu5 4 4).1.trans (by decide +kernel)) (R0 4 (by decide)) (R4 4 (by decide))
      (Or.inl (R1 4 (by decide)))
  have R2 : ∀ j : Fin 5, j ≠ 2 → A5 2 j = 0 ∧ B5 2 j = 0 := by
    intro j hj
    have r21 : A5 2 1 = 0 ∧ B5 2 1 = 0 := hc51 2 (by decide)
    have r23 : A5 2 3 = 0 ∧ B5 2 3 = 0 := hc53 2 (by decide)
    fin_cases j
    exacts [r20, r21, (hj rfl).elim, r23, r24]
  -- `v` makes it diagonal
  have o0 : ∀ j : Fin 5, (0 : Fin 5) ≠ j → (nvA * A5) 0 j = 0 ∧ (nvA * B5) 0 j = 0 := fun j hj =>
    ⟨by linear_combination (genV_row A5 j).1 - (R1 j (Ne.symm hj)).1,
      by linear_combination (genV_row B5 j).1 - (R1 j (Ne.symm hj)).2⟩
  have o1 : ∀ j : Fin 5, (1 : Fin 5) ≠ j → (nvA * A5) 1 j = 0 ∧ (nvA * B5) 1 j = 0 := fun j hj =>
    ⟨(genV_row A5 j).2.1.trans (R0 j (Ne.symm hj)).1, (genV_row B5 j).2.1.trans (R0 j (Ne.symm hj)).2⟩
  have o2 : ∀ j : Fin 5, (2 : Fin 5) ≠ j → (nvA * A5) 2 j = 0 ∧ (nvA * B5) 2 j = 0 := fun j hj =>
    ⟨(genV_row A5 j).2.2.1.trans (R2 j (Ne.symm hj)).1, (genV_row B5 j).2.2.1.trans (R2 j (Ne.symm hj)).2⟩
  have o3 : ∀ j : Fin 5, (3 : Fin 5) ≠ j → (nvA * A5) 3 j = 0 ∧ (nvA * B5) 3 j = 0 := fun j hj =>
    ⟨(genV_row A5 j).2.2.2.1.trans (R4 j (Ne.symm hj)).1,
      (genV_row B5 j).2.2.2.1.trans (R4 j (Ne.symm hj)).2⟩
  have o4 : ∀ j : Fin 5, (4 : Fin 5) ≠ j → (nvA * A5) 4 j = 0 ∧ (nvA * B5) 4 j = 0 := fun j hj =>
    ⟨by linear_combination (genV_row A5 j).2.2.2.2 - (R3 j (Ne.symm hj)).1,
      by linear_combination (genV_row B5 j).2.2.2.2 - (R3 j (Ne.symm hj)).2⟩
  have hoff : ∀ i j : Fin 5, i ≠ j → (nvA * A5) i j = 0 ∧ (nvA * B5) i j = 0 := by
    intro i
    fin_cases i
    exacts [o0, o1, o2, o3, o4]
  have eA : nvA * A5 = Matrix.diagonal fun i => (nvA * A5) i i := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact (hoff i j hij).1
  have eB : nvA * B5 = Matrix.diagonal fun i => (nvA * B5) i i := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact (hoff i j hij).2
  have hD := genV_mul_val hω h5
  refine ⟨genV hω * n5 * n4 * genV hω * n2 * n1,
    M.mul_mem (M.mul_mem (M.mul_mem (M.mul_mem (M.mul_mem hV hn5) hn4) hV) hn2) hn1,
    fun i => (nvA * A5) i i, fun i => (nvA * B5) i i, ?_⟩
  rw [← eA, ← eB]
  simp only [mul_assoc]
  exact hD

/-! ### Generation by shears: the diagonal elements -/

private theorem good_of_mul_left {G : Type*} [Group G] {M : Subgroup G} {d n X : G} (hn : n ∈ M)
    (h : n * X ∈ M ∨ n * X * d ∈ M) : X ∈ M ∨ X * d ∈ M := by
  rcases h with h | h
  · left
    have h' := M.mul_mem (M.inv_mem hn) h
    rwa [inv_mul_cancel_left] at h'
  · right
    have h' := M.mul_mem (M.inv_mem hn) h
    rwa [mul_assoc n X d, inv_mul_cancel_left] at h'

private theorem good_of_mul_right {G : Type*} [Group G] {M : Subgroup G} {d X T : G} (hT : T ∈ M)
    (hc : d⁻¹ * T⁻¹ * d ∈ M) (h : X * T ∈ M ∨ X * T * d ∈ M) : X ∈ M ∨ X * d ∈ M := by
  rcases h with h | h
  · left
    have h' := M.mul_mem h (M.inv_mem hT)
    rwa [mul_inv_cancel_right] at h'
  · right
    have h' := M.mul_mem h hc
    rwa [show X * T * d * (d⁻¹ * T⁻¹ * d) = X * d by group] at h'

private theorem good_of_mul_delta {G : Type*} [Group G] {M : Subgroup G} {d X : G} (hd : d * d = 1)
    (h : X * d ∈ M ∨ X * d * d ∈ M) : X ∈ M ∨ X * d ∈ M := by
  rcases h with h | h
  · exact Or.inr h
  · left
    rwa [mul_assoc, hd, mul_one] at h

/-- The product of two diagonal matrices `a + bω` and `a' + b'ω`. -/
private theorem diag_mul_val {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    {X T : (Matrix (Fin 5) (Fin 5) F)ˣ} {a b a' b' : Fin 5 → ℤ}
    (hX : X.val = eisMat ω (Matrix.diagonal a) (Matrix.diagonal b))
    (hT : T.val = eisMat ω (Matrix.diagonal a') (Matrix.diagonal b')) :
    (X * T).val = eisMat ω (Matrix.diagonal fun i => a i * a' i - b i * b' i)
      (Matrix.diagonal fun i => a i * b' i + b i * a' i - b i * b' i) := by
  rw [Units.val_mul, hX, hT, eisMat_mul hω]
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub, Matrix.diagonal_add]

/-- `w² = diag(ω², 1, ω², 1, ω²)`. -/
private theorem tA_val {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (genW hω * genW hω).val =
      eisMat ω (Matrix.diagonal ![-1, 1, -1, 1, -1]) (Matrix.diagonal ![-1, 0, -1, 0, -1]) := by
  show eisMat ω nwA nwB * eisMat ω nwA nwB = _
  rw [eisMat_mul hω]
  exact eisMat_congr (by decide +kernel) (by decide +kernel)

/-- `v w² v⁻¹ = diag(1, ω², ω², ω², 1)`. -/
private theorem tB_val {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (genV hω * (genW hω * genW hω) * (genV hω)⁻¹).val =
      eisMat ω (Matrix.diagonal ![1, -1, -1, -1, 1]) (Matrix.diagonal ![0, -1, -1, -1, 0]) := by
  show eisMat ω nvA 0 * (genW hω * genW hω).val * eisMat ω nviA 0 = _
  rw [tA_val hω, eisMat_mul hω, eisMat_mul hω]
  exact eisMat_congr (by decide +kernel) (by decide +kernel)

/-- `v² δ = diag(1, −1, 1, −1, 1)`. -/
private theorem flipV_val {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (genV hω * genV hω * signFlip hω).val =
      eisMat ω (Matrix.diagonal ![1, -1, 1, -1, 1]) (Matrix.diagonal ![0, 0, 0, 0, 0]) := by
  show eisMat ω nvA 0 * eisMat ω nvA 0 * eisMat ω (Matrix.diagonal ![-1, 1, 1, 1, -1]) 0 = _
  rw [eisMat_mul hω, eisMat_mul hω]
  exact eisMat_congr (by decide +kernel) (by decide +kernel)

private theorem signFlip_diag {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (signFlip hω).val = eisMat ω (Matrix.diagonal ![-1, 1, 1, 1, -1]) (Matrix.diagonal ![0, 0, 0, 0, 0]) := by
  show eisMat ω (Matrix.diagonal ![-1, 1, 1, 1, -1]) 0 = _
  exact eisMat_congr rfl (by decide +kernel)

private theorem signFlip_sq {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    signFlip hω * signFlip hω = 1 := by
  apply Units.ext
  show eisMat ω (Matrix.diagonal ![-1, 1, 1, 1, -1]) 0 * eisMat ω (Matrix.diagonal ![-1, 1, 1, 1, -1]) 0 = 1
  rw [eisMat_mul hω]
  exact eisMat_eq_one (by decide +kernel) (by decide +kernel)

private theorem diag_col (a b : Fin 5 → ℤ) (c : Fin 5) : ColAt (Matrix.diagonal a) (Matrix.diagonal b) c c :=
  fun _ hi => ⟨Matrix.diagonal_apply_ne a hi, Matrix.diagonal_apply_ne b hi⟩

/-- The entries `d₀ = a₀ + b₀ω` and `d₁ = a₁ + b₁ω` of a diagonal element of `Γ` satisfy `d̄₄d₀ = 1` and
`d̄₃d₁ = 1`, written out. -/
private theorem diag_herm {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) (hind : ∀ a b : ℤ, (a : F) + b * ω = 0 → a = 0 ∧ b = 0)
    {X : (Matrix (Fin 5) (Fin 5) F)ˣ} (hX : X ∈ eisSU hω hstar) {a b : Fin 5 → ℤ}
    (hXv : X.val = eisMat ω (Matrix.diagonal a) (Matrix.diagonal b)) :
    ((a 4 - b 4) * a 0 + b 4 * b 0 = 1 ∧ a 4 * b 0 - b 4 * a 0 = 0) ∧
      ((a 3 - b 3) * a 1 + b 3 * b 1 = 1 ∧ a 3 * b 1 - b 3 * a 1 = 0) := by
  have hu := uni_ids hω hstar hind hX hXv
  have r0 := herm_r0 (diag_col a b 0) 4
  have r1 := herm_r1 (diag_col a b 1) 3
  simp only [Matrix.diagonal_apply_eq] at r0 r1
  exact ⟨⟨r0.1.symm.trans ((hu 4 0).1.trans (by decide +kernel)), r0.2.symm.trans (hu 4 0).2⟩,
    ⟨r1.1.symm.trans ((hu 3 1).1.trans (by decide +kernel)), r1.2.symm.trans (hu 3 1).2⟩⟩

/-- A diagonal element of `Γ` with `d₀ = d₁ = 1` is the identity. -/
private theorem diag_one {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) (hind : ∀ a b : ℤ, (a : F) + b * ω = 0 → a = 0 ∧ b = 0)
    {X : (Matrix (Fin 5) (Fin 5) F)ˣ} (hX : X ∈ eisSU hω hstar) {a b : Fin 5 → ℤ}
    (hXv : X.val = eisMat ω (Matrix.diagonal a) (Matrix.diagonal b)) (ha0 : a 0 = 1) (hb0 : b 0 = 0)
    (ha1 : a 1 = 1) (hb1 : b 1 = 0) : X = 1 := by
  obtain ⟨⟨hP0, hQ0⟩, ⟨hP1, hQ1⟩⟩ := diag_herm hω hstar hind hX hXv
  rw [ha0, hb0] at hP0 hQ0
  rw [ha1, hb1] at hP1 hQ1
  have hb4 : b 4 = 0 := by linear_combination -hQ0
  have ha4 : a 4 = 1 := by linear_combination hP0 - hQ0
  have hb3 : b 3 = 0 := by linear_combination -hQ1
  have ha3 : a 3 = 1 := by linear_combination hP1 - hQ1
  have hd := ((mem_eisSU hω hstar X).1 hX).2.2
  rw [hXv, det_eisMat_upper ω (Matrix.diagonal a) (Matrix.diagonal b) (a 0) (b 0) (a 1) (b 1) (a 2) (b 2) (a 3)
    (b 3) (a 4) (b 4) (upper_diag a) (upper_diag b) ⟨Matrix.diagonal_apply_eq a 0, Matrix.diagonal_apply_eq b 0,
    Matrix.diagonal_apply_eq a 1, Matrix.diagonal_apply_eq b 1, Matrix.diagonal_apply_eq a 2,
    Matrix.diagonal_apply_eq b 2, Matrix.diagonal_apply_eq a 3, Matrix.diagonal_apply_eq b 3,
    Matrix.diagonal_apply_eq a 4, Matrix.diagonal_apply_eq b 4⟩, ha0, hb0, ha1, hb1, ha3, hb3, ha4, hb4] at hd
  push_cast at hd
  have h2 := hind (a 2 - 1) (b 2) (by push_cast; linear_combination hd)
  have ha2 : a 2 = 1 := by linear_combination h2.1
  have ea : a = fun _ => 1 := by
    funext i
    fin_cases i
    exacts [ha0, ha1, ha2, ha3, ha4]
  have eb : b = fun _ => 0 := by
    funext i
    fin_cases i
    exacts [hb0, hb1, h2.2, hb3, hb4]
  apply Units.ext
  rw [hXv, ea, eb, Matrix.diagonal_one, Matrix.diagonal_zero, Units.val_one]
  exact eisMat_one ω

/-- **A diagonal element with `d₀ = 1`.** It lies in `M` or does after a sign change: multiply on the right by `v w²
v⁻¹` and `v² δ` until `d₁ = 1`. -/
private theorem diag_d1 {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) (hind : ∀ a b : ℤ, (a : F) + b * ω = 0 → a = 0 ∧ b = 0)
    {M : Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ} (hM : ∀ n ∈ M, ∀ g ∈ eisSU hω hstar, g * n * g⁻¹ ∈ M)
    (hMG : ∀ n ∈ M, n ∈ eisSU hω hstar) (hW : genW hω ∈ M) (hV : genV hω ∈ M)
    {X : (Matrix (Fin 5) (Fin 5) F)ˣ} (hX : X ∈ eisSU hω hstar) {a b : Fin 5 → ℤ}
    (hXv : X.val = eisMat ω (Matrix.diagonal a) (Matrix.diagonal b)) (ha0 : a 0 = 1) (hb0 : b 0 = 0) :
    X ∈ M ∨ X * signFlip hω ∈ M := by
  have hδ := mem_signFlip hω hstar
  have hconj : ∀ T ∈ M, (signFlip hω)⁻¹ * T⁻¹ * signFlip hω ∈ M := by
    intro T hT
    have h := hM _ (M.inv_mem hT) _ ((eisSU hω hstar).inv_mem hδ)
    rwa [inv_inv] at h
  have htB : genV hω * (genW hω * genW hω) * (genV hω)⁻¹ ∈ M :=
    M.mul_mem (M.mul_mem hV (M.mul_mem hW hW)) (M.inv_mem hV)
  have hVV : genV hω * genV hω ∈ M := M.mul_mem hV hV
  have S1 : ∀ Y ∈ eisSU hω hstar, ∀ a b : Fin 5 → ℤ,
      Y.val = eisMat ω (Matrix.diagonal a) (Matrix.diagonal b) → a 0 = 1 → b 0 = 0 → a 1 = 1 → b 1 = 0 →
      Y ∈ M ∨ Y * signFlip hω ∈ M := by
    intro Y hY a b hYv ha0 hb0 ha1 hb1
    left
    rw [diag_one hω hstar hind hY hYv ha0 hb0 ha1 hb1]
    exact M.one_mem
  have S2 : ∀ Y ∈ eisSU hω hstar, ∀ a b : Fin 5 → ℤ,
      Y.val = eisMat ω (Matrix.diagonal a) (Matrix.diagonal b) → a 0 = 1 → b 0 = 0 → a 1 = 0 → b 1 = 1 →
      Y ∈ M ∨ Y * signFlip hω ∈ M := by
    intro Y hY a b hYv ha0 hb0 ha1 hb1
    refine good_of_mul_right htB (hconj _ htB) (S1 _ ((eisSU hω hstar).mul_mem hY (hMG _ htB)) _ _
      (diag_mul_val hω hYv (tB_val hω)) ?_ ?_ ?_ ?_)
    · show a 0 * 1 - b 0 * 0 = 1
      linear_combination ha0
    · show a 0 * 0 + b 0 * 1 - b 0 * 0 = 0
      linear_combination hb0
    · show a 1 * -1 - b 1 * -1 = 1
      linear_combination hb1 - ha1
    · show a 1 * -1 + b 1 * -1 - b 1 * -1 = 0
      linear_combination (-1 : ℤ) * ha1
  have S3 : ∀ Y ∈ eisSU hω hstar, ∀ a b : Fin 5 → ℤ,
      Y.val = eisMat ω (Matrix.diagonal a) (Matrix.diagonal b) → a 0 = 1 → b 0 = 0 → a 1 = -1 → b 1 = -1 →
      Y ∈ M ∨ Y * signFlip hω ∈ M := by
    intro Y hY a b hYv ha0 hb0 ha1 hb1
    refine good_of_mul_right htB (hconj _ htB) (S2 _ ((eisSU hω hstar).mul_mem hY (hMG _ htB)) _ _
      (diag_mul_val hω hYv (tB_val hω)) ?_ ?_ ?_ ?_)
    · show a 0 * 1 - b 0 * 0 = 1
      linear_combination ha0
    · show a 0 * 0 + b 0 * 1 - b 0 * 0 = 0
      linear_combination hb0
    · show a 1 * -1 - b 1 * -1 = 0
      linear_combination hb1 - ha1
    · show a 1 * -1 + b 1 * -1 - b 1 * -1 = 1
      linear_combination (-1 : ℤ) * ha1
  have hYV : ∀ Y ∈ eisSU hω hstar, Y * (genV hω * genV hω * signFlip hω) ∈ eisSU hω hstar := fun Y hY =>
    (eisSU hω hstar).mul_mem hY ((eisSU hω hstar).mul_mem (hMG _ hVV) hδ)
  have hflip : ∀ Y : (Matrix (Fin 5) (Fin 5) F)ˣ, Y * (genV hω * genV hω * signFlip hω) ∈ M ∨
      Y * (genV hω * genV hω * signFlip hω) * signFlip hω ∈ M → Y ∈ M ∨ Y * signFlip hω ∈ M := by
    intro Y h
    rw [← mul_assoc Y (genV hω * genV hω) (signFlip hω)] at h
    exact good_of_mul_right hVV (hconj _ hVV) (good_of_mul_delta (signFlip_sq hω) h)
  have S4 : ∀ Y ∈ eisSU hω hstar, ∀ a b : Fin 5 → ℤ,
      Y.val = eisMat ω (Matrix.diagonal a) (Matrix.diagonal b) → a 0 = 1 → b 0 = 0 → a 1 = -1 → b 1 = 0 →
      Y ∈ M ∨ Y * signFlip hω ∈ M := by
    intro Y hY a b hYv ha0 hb0 ha1 hb1
    refine hflip Y (S1 _ (hYV Y hY) _ _ (diag_mul_val hω hYv (flipV_val hω)) ?_ ?_ ?_ ?_)
    · show a 0 * 1 - b 0 * 0 = 1
      linear_combination ha0
    · show a 0 * 0 + b 0 * 1 - b 0 * 0 = 0
      linear_combination hb0
    · show a 1 * -1 - b 1 * 0 = 1
      linear_combination (-1 : ℤ) * ha1
    · show a 1 * 0 + b 1 * -1 - b 1 * 0 = 0
      linear_combination (-1 : ℤ) * hb1
  have S5 : ∀ Y ∈ eisSU hω hstar, ∀ a b : Fin 5 → ℤ,
      Y.val = eisMat ω (Matrix.diagonal a) (Matrix.diagonal b) → a 0 = 1 → b 0 = 0 → a 1 = 0 → b 1 = -1 →
      Y ∈ M ∨ Y * signFlip hω ∈ M := by
    intro Y hY a b hYv ha0 hb0 ha1 hb1
    refine hflip Y (S2 _ (hYV Y hY) _ _ (diag_mul_val hω hYv (flipV_val hω)) ?_ ?_ ?_ ?_)
    · show a 0 * 1 - b 0 * 0 = 1
      linear_combination ha0
    · show a 0 * 0 + b 0 * 1 - b 0 * 0 = 0
      linear_combination hb0
    · show a 1 * -1 - b 1 * 0 = 0
      linear_combination (-1 : ℤ) * ha1
    · show a 1 * 0 + b 1 * -1 - b 1 * 0 = 1
      linear_combination (-1 : ℤ) * hb1
  have S6 : ∀ Y ∈ eisSU hω hstar, ∀ a b : Fin 5 → ℤ,
      Y.val = eisMat ω (Matrix.diagonal a) (Matrix.diagonal b) → a 0 = 1 → b 0 = 0 → a 1 = 1 → b 1 = 1 →
      Y ∈ M ∨ Y * signFlip hω ∈ M := by
    intro Y hY a b hYv ha0 hb0 ha1 hb1
    refine hflip Y (S3 _ (hYV Y hY) _ _ (diag_mul_val hω hYv (flipV_val hω)) ?_ ?_ ?_ ?_)
    · show a 0 * 1 - b 0 * 0 = 1
      linear_combination ha0
    · show a 0 * 0 + b 0 * 1 - b 0 * 0 = 0
      linear_combination hb0
    · show a 1 * -1 - b 1 * 0 = -1
      linear_combination (-1 : ℤ) * ha1
    · show a 1 * 0 + b 1 * -1 - b 1 * 0 = -1
      linear_combination (-1 : ℤ) * hb1
  obtain ⟨-, ⟨hP1, hQ1⟩⟩ := diag_herm hω hstar hind hX hXv
  rcases eisN_one_cases (unit_of_conj hP1 hQ1).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩
  · exact S1 X hX a b hXv ha0 hb0 h1 h2
  · exact S4 X hX a b hXv ha0 hb0 h1 h2
  · exact S2 X hX a b hXv ha0 hb0 h1 h2
  · exact S5 X hX a b hXv ha0 hb0 h1 h2
  · exact S6 X hX a b hXv ha0 hb0 h1 h2
  · exact S3 X hX a b hXv ha0 hb0 h1 h2

/-- **The diagonal elements of `Γ`.** Each lies in `M` or does after the sign change `δ`: multiply on the right by
`w²` and `δ` until `d₀ = 1`, then use `diag_d1`. -/
private theorem diag_good {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) (hind : ∀ a b : ℤ, (a : F) + b * ω = 0 → a = 0 ∧ b = 0)
    {M : Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ} (hM : ∀ n ∈ M, ∀ g ∈ eisSU hω hstar, g * n * g⁻¹ ∈ M)
    (hMG : ∀ n ∈ M, n ∈ eisSU hω hstar) (hW : genW hω ∈ M) (hV : genV hω ∈ M)
    {X : (Matrix (Fin 5) (Fin 5) F)ˣ} (hX : X ∈ eisSU hω hstar) {a b : Fin 5 → ℤ}
    (hXv : X.val = eisMat ω (Matrix.diagonal a) (Matrix.diagonal b)) :
    X ∈ M ∨ X * signFlip hω ∈ M := by
  have hδ := mem_signFlip hω hstar
  have hconj : ∀ T ∈ M, (signFlip hω)⁻¹ * T⁻¹ * signFlip hω ∈ M := by
    intro T hT
    have h := hM _ (M.inv_mem hT) _ ((eisSU hω hstar).inv_mem hδ)
    rwa [inv_inv] at h
  have htA : genW hω * genW hω ∈ M := M.mul_mem hW hW
  have C1 : ∀ Y ∈ eisSU hω hstar, ∀ a b : Fin 5 → ℤ,
      Y.val = eisMat ω (Matrix.diagonal a) (Matrix.diagonal b) → a 0 = 1 → b 0 = 0 →
      Y ∈ M ∨ Y * signFlip hω ∈ M := fun Y hY a b hYv ha0 hb0 =>
    diag_d1 hω hstar hind hM hMG hW hV hY hYv ha0 hb0
  have C2 : ∀ Y ∈ eisSU hω hstar, ∀ a b : Fin 5 → ℤ,
      Y.val = eisMat ω (Matrix.diagonal a) (Matrix.diagonal b) → a 0 = 0 → b 0 = 1 →
      Y ∈ M ∨ Y * signFlip hω ∈ M := by
    intro Y hY a b hYv ha0 hb0
    refine good_of_mul_right htA (hconj _ htA) (C1 _ ((eisSU hω hstar).mul_mem hY (hMG _ htA)) _ _
      (diag_mul_val hω hYv (tA_val hω)) ?_ ?_)
    · show a 0 * -1 - b 0 * -1 = 1
      linear_combination hb0 - ha0
    · show a 0 * -1 + b 0 * -1 - b 0 * -1 = 0
      linear_combination (-1 : ℤ) * ha0
  have C3 : ∀ Y ∈ eisSU hω hstar, ∀ a b : Fin 5 → ℤ,
      Y.val = eisMat ω (Matrix.diagonal a) (Matrix.diagonal b) → a 0 = -1 → b 0 = -1 →
      Y ∈ M ∨ Y * signFlip hω ∈ M := by
    intro Y hY a b hYv ha0 hb0
    refine good_of_mul_right htA (hconj _ htA) (C2 _ ((eisSU hω hstar).mul_mem hY (hMG _ htA)) _ _
      (diag_mul_val hω hYv (tA_val hω)) ?_ ?_)
    · show a 0 * -1 - b 0 * -1 = 0
      linear_combination hb0 - ha0
    · show a 0 * -1 + b 0 * -1 - b 0 * -1 = 1
      linear_combination (-1 : ℤ) * ha0
  have hYd : ∀ Y ∈ eisSU hω hstar, Y * signFlip hω ∈ eisSU hω hstar := fun Y hY =>
    (eisSU hω hstar).mul_mem hY hδ
  have C4 : ∀ Y ∈ eisSU hω hstar, ∀ a b : Fin 5 → ℤ,
      Y.val = eisMat ω (Matrix.diagonal a) (Matrix.diagonal b) → a 0 = -1 → b 0 = 0 →
      Y ∈ M ∨ Y * signFlip hω ∈ M := by
    intro Y hY a b hYv ha0 hb0
    refine good_of_mul_delta (signFlip_sq hω) (C1 _ (hYd Y hY) _ _ (diag_mul_val hω hYv (signFlip_diag hω)) ?_ ?_)
    · show a 0 * -1 - b 0 * 0 = 1
      linear_combination (-1 : ℤ) * ha0
    · show a 0 * 0 + b 0 * -1 - b 0 * 0 = 0
      linear_combination (-1 : ℤ) * hb0
  have C5 : ∀ Y ∈ eisSU hω hstar, ∀ a b : Fin 5 → ℤ,
      Y.val = eisMat ω (Matrix.diagonal a) (Matrix.diagonal b) → a 0 = 0 → b 0 = -1 →
      Y ∈ M ∨ Y * signFlip hω ∈ M := by
    intro Y hY a b hYv ha0 hb0
    refine good_of_mul_delta (signFlip_sq hω) (C2 _ (hYd Y hY) _ _ (diag_mul_val hω hYv (signFlip_diag hω)) ?_ ?_)
    · show a 0 * -1 - b 0 * 0 = 0
      linear_combination (-1 : ℤ) * ha0
    · show a 0 * 0 + b 0 * -1 - b 0 * 0 = 1
      linear_combination (-1 : ℤ) * hb0
  have C6 : ∀ Y ∈ eisSU hω hstar, ∀ a b : Fin 5 → ℤ,
      Y.val = eisMat ω (Matrix.diagonal a) (Matrix.diagonal b) → a 0 = 1 → b 0 = 1 →
      Y ∈ M ∨ Y * signFlip hω ∈ M := by
    intro Y hY a b hYv ha0 hb0
    refine good_of_mul_delta (signFlip_sq hω) (C3 _ (hYd Y hY) _ _ (diag_mul_val hω hYv (signFlip_diag hω)) ?_ ?_)
    · show a 0 * -1 - b 0 * 0 = -1
      linear_combination (-1 : ℤ) * ha0
    · show a 0 * 0 + b 0 * -1 - b 0 * 0 = -1
      linear_combination (-1 : ℤ) * hb0
  obtain ⟨⟨hP0, hQ0⟩, -⟩ := diag_herm hω hstar hind hX hXv
  rcases eisN_one_cases (unit_of_conj hP0 hQ0).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩
  · exact C1 X hX a b hXv h1 h2
  · exact C4 X hX a b hXv h1 h2
  · exact C2 X hX a b hXv h1 h2
  · exact C5 X hX a b hXv h1 h2
  · exact C6 X hX a b hXv h1 h2
  · exact C3 X hX a b hXv h1 h2

/-- **Shears along `e₁` generate `Γ` up to one sign change.** Let `N` be a subgroup of `GL₅(F)` with `g n g⁻¹ ∈ N`
for `n ∈ N` and `g ∈ Γ` (`eisSU`) that contains every shear `S(p)` along `e₁` (`shearE`), and let `1` and `ω` be
independent over `ℤ`. Then every `g ∈ Γ` lies in `N` or has `g δ ∈ N` for the sign change `δ = diag(−1, 1, 1, 1, −1)`
(`signFlip`). The proof makes `g` diagonal by left multiplication with shears and the elements `w` and `v` of `N`,
clearing each column by repeated division with remainder in `ℤ[ω]`, and then multiplies the diagonal on the right by
`w²`, `v w² v⁻¹`, `v²` and `δ`. -/
theorem mem_or_flip_of_shears {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) (hind : ∀ a b : ℤ, (a : F) + b * ω = 0 → a = 0 ∧ b = 0)
    {N : Subgroup (Matrix (Fin 5) (Fin 5) F)ˣ} (hN : ∀ n ∈ N, ∀ g ∈ eisSU hω hstar, g * n * g⁻¹ ∈ N)
    (hsh : ∀ p : ShearData, shearE hω p ∈ N) {g : (Matrix (Fin 5) (Fin 5) F)ˣ} (hg : g ∈ eisSU hω hstar) :
    g ∈ N ∨ g * signFlip hω ∈ N := by
  have hMG : ∀ n ∈ N ⊓ eisSU hω hstar, n ∈ eisSU hω hstar := fun n hn => (Subgroup.mem_inf.1 hn).2
  have hM : ∀ n ∈ N ⊓ eisSU hω hstar, ∀ g ∈ eisSU hω hstar, g * n * g⁻¹ ∈ N ⊓ eisSU hω hstar :=
    fun n hn g hg => Subgroup.mem_inf.2 ⟨hN n (Subgroup.mem_inf.1 hn).1 g hg,
      (eisSU hω hstar).mul_mem ((eisSU hω hstar).mul_mem hg (Subgroup.mem_inf.1 hn).2) ((eisSU hω hstar).inv_mem hg)⟩
  have hshM : ∀ p : ShearData, shearE hω p ∈ N ⊓ eisSU hω hstar := fun p =>
    Subgroup.mem_inf.2 ⟨hsh p, mem_shearE hω hstar p⟩
  have hW := genW_mem hM hshM
  have hV := genV_mem hM hshM
  obtain ⟨n, hn, a, b, hD⟩ := reduce_diag hω hstar hind hMG hshM hW hV hg
  have hDg : n * g ∈ eisSU hω hstar := (eisSU hω hstar).mul_mem (hMG _ hn) hg
  rcases good_of_mul_left hn (diag_good hω hstar hind hM hMG hW hV hDg hD) with h | h
  · exact Or.inl (Subgroup.mem_inf.1 h).1
  · exact Or.inr (Subgroup.mem_inf.1 h).1

/-- **A homomorphism from `Γ` that kills every shear along `e₁` takes at most two values.** If a group homomorphism
`f` from `Γ` (`eisSU`) has `f(S(p)) = 1` for every shear `S(p)` along `e₁`, and `1` and `ω` are independent over `ℤ`,
then `f(g)` is `1` or `f(δ)` for every `g`, where `δ` is the sign change `signFlip`. -/
theorem hom_eq_of_shears {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) (hind : ∀ a b : ℤ, (a : F) + b * ω = 0 → a = 0 ∧ b = 0) {H : Type*} [Group H]
    (f : eisSU hω hstar →* H) (hf : ∀ p : ShearData, f ⟨shearE hω p, (noShuffle_mem hω hstar).2.2.2.2 p⟩ = 1)
    (g : eisSU hω hstar) : f g = 1 ∨ f g = f ⟨signFlip hω, mem_signFlip hω hstar⟩ := by
  have hN : ∀ n ∈ f.ker.map (eisSU hω hstar).subtype, ∀ g ∈ eisSU hω hstar,
      g * n * g⁻¹ ∈ f.ker.map (eisSU hω hstar).subtype := by
    rintro n hn g hg
    obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hn
    have hc : (⟨g, hg⟩ : eisSU hω hstar) * k * (⟨g, hg⟩ : eisSU hω hstar)⁻¹ ∈ f.ker :=
      (MonoidHom.normal_ker f).conj_mem k hk ⟨g, hg⟩
    exact Subgroup.mem_map.2 ⟨_, hc, rfl⟩
  have hsh : ∀ p : ShearData, shearE hω p ∈ f.ker.map (eisSU hω hstar).subtype := fun p =>
    Subgroup.mem_map.2 ⟨⟨shearE hω p, (noShuffle_mem hω hstar).2.2.2.2 p⟩, MonoidHom.mem_ker.2 (hf p), rfl⟩
  have hsq : f ⟨signFlip hω, mem_signFlip hω hstar⟩ * f ⟨signFlip hω, mem_signFlip hω hstar⟩ = 1 := by
    rw [← map_mul]
    have e : (⟨signFlip hω, mem_signFlip hω hstar⟩ : eisSU hω hstar) * ⟨signFlip hω, mem_signFlip hω hstar⟩ = 1 :=
      Subtype.ext (signFlip_sq hω)
    rw [e, map_one]
  rcases mem_or_flip_of_shears hω hstar hind hN hsh g.2 with h | h
  · left
    obtain ⟨k, hk, hk'⟩ := Subgroup.mem_map.1 h
    have e : k = g := Subtype.ext hk'
    rw [← e]
    exact MonoidHom.mem_ker.1 hk
  · right
    obtain ⟨k, hk, hk'⟩ := Subgroup.mem_map.1 h
    have e : k = g * ⟨signFlip hω, mem_signFlip hω hstar⟩ := Subtype.ext hk'
    have h1 : f k = 1 := MonoidHom.mem_ker.1 hk
    rw [e, map_mul] at h1
    exact (eq_inv_of_mul_eq_one_left h1).trans (inv_eq_of_mul_eq_one_right hsq)

/-- **The image of a homomorphism from `Γ` that kills a sign change and an element of order three has at most two
elements.** If `f(s₁) = 1` or `f(s₂) = 1`, and `f(t₁) = 1` or `f(t₂) = 1`, then `f(g)` is `1` or `f(δ)` for every
`g ∈ Γ`: `shear_ker_of_signs` kills every shear along `e₁`, and `hom_eq_of_shears` does the rest. -/
theorem hom_image_two {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) (hind : ∀ a b : ℤ, (a : F) + b * ω = 0 → a = 0 ∧ b = 0) {H : Type*} [Group H]
    (f : eisSU hω hstar →* H)
    (hs : f ⟨signOne hω, (noShuffle_mem hω hstar).1⟩ = 1 ∨ f ⟨signTwo hω, (noShuffle_mem hω hstar).2.1⟩ = 1)
    (ht : f ⟨rootOne hω, (noShuffle_mem hω hstar).2.2.1⟩ = 1 ∨
      f ⟨rootTwo hω, (noShuffle_mem hω hstar).2.2.2.1⟩ = 1)
    (g : eisSU hω hstar) : f g = 1 ∨ f g = f ⟨signFlip hω, mem_signFlip hω hstar⟩ :=
  hom_eq_of_shears hω hstar hind f (shear_ker_of_signs hω hstar f hs ht) g

/-! ### No homomorphism from `Γ` cycles three things

The quarter turn `z` (`quarterTurn`), which in the basis `b₁, …, b₅` fixes `b₁`, `b₄` and `b₅` and sends `b₂ ↦ b₃` and
`b₃ ↦ −b₂`, lies in `Γ`; it squares to `s₂`, commutes with `t₁` and inverts `t₂`. In a group where every element whose
fourth power is `1` has square `1`, and where no element inverts one element of order three while commuting with
another, a homomorphism from `Γ` therefore kills `s₂`, and `t₁` or `t₂`, and takes at most two values by `hom_image_two`
(`hom_image_two_of_facts`). Both facts hold in the dihedral group of order six, checked element by element, and that
group is the group of permutations of three things; so every homomorphism `f` from `Γ` to the permutations of `Fin 3`
takes only the values `1` and `f(δ)` (`hom_perm_three_image_two`), and sends every element to the identity or a swap,
never to a cycle of all three (`hom_perm_three_sq`). -/

/-- The whole-number part of the quarter turn `z`. -/
private def nsZA : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 0, 1, 0, -1, 0; 0, 1, 0, 1, 0; 0, -1, -1, 0, 0; 0, 0, 0, 0, 1]

/-- The `ω`-part of the quarter turn `z`. -/
private def nsZB : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 0; 0, 1, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, -1, 0; 0, 0, 0, 0, 0]

/-- The whole-number part of the inverse of `z`. -/
private def nsZiA : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 0, 1, 0, -1, 0; 0, -1, 0, -1, 0; 0, -1, 1, 0, 0; 0, 0, 0, 0, 1]

/-- The `ω`-part of the inverse of `z`. -/
private def nsZiB : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 0; 0, 1, -1, 0, 0; 0, 0, 0, -1, 0; 0, 0, 0, -1, 0; 0, 0, 0, 0, 0]

/-- **The quarter turn `z`**: in the basis `diagBasis` (`noShuffle_diagonal`) it fixes the first, fourth and fifth
vectors, sends the second to the third and the third to minus the second. -/
def quarterTurn {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) : (Matrix (Fin 5) (Fin 5) F)ˣ :=
  mkGL hω nsZA nsZB nsZiA nsZiB ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- `z` in the basis `diagBasis`. -/
private def nsZdA : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 0, 0, -1, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]

/-- The swap of the second and third basis vectors. -/
private def nsSwA : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]

/-- A whole-number change of basis in which the swap is upper triangular. -/
private def nsSwX : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 1, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]

/-- The inverse of `nsSwX`. -/
private def nsSwY : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, -1, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]

/-- The swap in the basis `nsSwX`: upper triangular, with diagonal `1, 1, −1, 1, 1`. -/
private def nsSwT : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 0, 1, 1, 0, 0; 0, 0, -1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]

private theorem nsSwT_upper : ∀ i j : Fin 5, j < i → nsSwT i j = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

/-- The quarter turn lies in `Γ`: its determinant is that of `nsZdA`, the product of a sign change and a swap. -/
private theorem mem_quarterTurn {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) : quarterTurn hω ∈ eisSU hω hstar := by
  refine mem_of_ids hω hstar (show (quarterTurn hω).val = eisMat ω nsZA nsZB from rfl) (by decide +kernel)
    (by decide +kernel) ?_
  have e : eisMat ω nsZdA 0 = eisMat ω (Matrix.diagonal ![1, -1, 1, 1, 1]) 0 * eisMat ω nsSwA 0 := by
    rw [eisMat_mul hω]
    exact eisMat_congr (by decide +kernel) (by decide +kernel)
  rw [det_split hω (A := nsZA) (B := nsZB) (DA := nsZdA) (DB := 0) (by decide +kernel) (by decide +kernel), e,
    Matrix.det_mul,
    det_eisMat_upper ω (Matrix.diagonal ![1, -1, 1, 1, 1]) 0 1 0 (-1) 0 1 0 1 0 1 0 (upper_diag _) upper_zero
      (by decide +kernel),
    det_frame hω (M := nsSwA) (X := nsSwX) (T := nsSwT) (Y := nsSwY) ⟨by decide +kernel, by decide +kernel⟩
      (by decide +kernel) (by decide +kernel),
    det_eisMat_upper ω nsSwT 0 1 0 1 0 (-1) 0 1 0 1 0 nsSwT_upper upper_zero (by decide +kernel)]
  norm_num

private theorem quarterTurn_sq {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    quarterTurn hω * quarterTurn hω = signTwo hω := by
  apply Units.ext
  show eisMat ω nsZA nsZB * eisMat ω nsZA nsZB = eisMat ω nsS2A nsS2B
  rw [eisMat_mul hω]
  exact eisMat_congr (by decide +kernel) (by decide +kernel)

private theorem signTwo_sq {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    signTwo hω * signTwo hω = 1 := by
  apply Units.ext
  show eisMat ω nsS2A nsS2B * eisMat ω nsS2A nsS2B = 1
  rw [eisMat_mul hω]
  exact eisMat_eq_one (by decide +kernel) (by decide +kernel)

private theorem rootOne_cube {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    rootOne hω * rootOne hω * rootOne hω = 1 := by
  apply Units.ext
  show eisMat ω nsT1A nsT1B * eisMat ω nsT1A nsT1B * eisMat ω nsT1A nsT1B = 1
  rw [eisMat_mul hω, eisMat_mul hω]
  exact eisMat_eq_one (by decide +kernel) (by decide +kernel)

private theorem rootTwo_cube {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    rootTwo hω * rootTwo hω * rootTwo hω = 1 := by
  apply Units.ext
  show eisMat ω nsT2A nsT2B * eisMat ω nsT2A nsT2B * eisMat ω nsT2A nsT2B = 1
  rw [eisMat_mul hω, eisMat_mul hω]
  exact eisMat_eq_one (by decide +kernel) (by decide +kernel)

private theorem quarterTurn_rootOne {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    quarterTurn hω * rootOne hω = rootOne hω * quarterTurn hω := by
  apply Units.ext
  show eisMat ω nsZA nsZB * eisMat ω nsT1A nsT1B = eisMat ω nsT1A nsT1B * eisMat ω nsZA nsZB
  rw [eisMat_mul hω, eisMat_mul hω]
  exact eisMat_congr (by decide +kernel) (by decide +kernel)

private theorem quarterTurn_rootTwo {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    quarterTurn hω * rootTwo hω = (rootTwo hω)⁻¹ * quarterTurn hω := by
  apply Units.ext
  show eisMat ω nsZA nsZB * eisMat ω nsT2A nsT2B = eisMat ω nsT2iA nsT2iB * eisMat ω nsZA nsZB
  rw [eisMat_mul hω, eisMat_mul hω]
  exact eisMat_congr (by decide +kernel) (by decide +kernel)

/-- Four elements of a group with the relations of `z`, `s₂`, `t₁` and `t₂`: in a group `H` with the two facts below,
a homomorphism to `H` kills `s`, and `t₁` or `t₂`. -/
private theorem kill_of_rels {G H : Type*} [Group G] [Group H]
    (h4 : ∀ p : H, p * p * (p * p) = 1 → p * p = 1)
    (h3 : ∀ a b p : H, a * a * a = 1 → b * b * b = 1 → p * a = a⁻¹ * p → p * b = b * p → a = 1 ∨ b = 1)
    (f : G →* H) {z s t₁ t₂ : G} (hzz : z * z = s) (hss : s * s = 1) (h1 : t₁ * t₁ * t₁ = 1)
    (h2 : t₂ * t₂ * t₂ = 1) (hz1 : z * t₁ = t₁ * z) (hz2 : z * t₂ = t₂⁻¹ * z) :
    f s = 1 ∧ (f t₁ = 1 ∨ f t₂ = 1) := by
  have hp : f z * f z * (f z * f z) = 1 := by rw [← map_mul, hzz, ← map_mul, hss, map_one]
  have hs : f s = 1 := by
    rw [← hzz, map_mul]
    exact h4 _ hp
  refine ⟨hs, ?_⟩
  have ha : f t₂ * f t₂ * f t₂ = 1 := by rw [← map_mul, ← map_mul, h2, map_one]
  have hb : f t₁ * f t₁ * f t₁ = 1 := by rw [← map_mul, ← map_mul, h1, map_one]
  have hpa : f z * f t₂ = (f t₂)⁻¹ * f z := by rw [← map_mul, hz2, map_mul, map_inv]
  have hpb : f z * f t₁ = f t₁ * f z := by rw [← map_mul, hz1, map_mul]
  exact (h3 _ _ _ ha hb hpa hpb).symm

/-- **A homomorphism from `Γ` to a group with two facts about elements of order two and three takes at most two
values.** Let `H` be a group in which every element whose fourth power is `1` has square `1`, and in which, of two
elements `a` and `b` with `a³ = b³ = 1`, one is `1` whenever some `p` has `pa = a⁻¹p` and `pb = bp`. If `1` and `ω` are
independent over `ℤ`, every homomorphism `f` from `Γ` (`eisSU`) to `H` has `f(g) = 1` or `f(g) = f(δ)` for every `g`,
where `δ` is the sign change `signFlip`. The quarter turn `quarterTurn` lies in `Γ`, squares to `s₂`, commutes with `t₁`
and inverts `t₂`; so `f` kills `s₂`, and `t₁` or `t₂`, and `hom_image_two` applies. -/
theorem hom_image_two_of_facts {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) (hind : ∀ a b : ℤ, (a : F) + b * ω = 0 → a = 0 ∧ b = 0) {H : Type*} [Group H]
    (h4 : ∀ p : H, p * p * (p * p) = 1 → p * p = 1)
    (h3 : ∀ a b p : H, a * a * a = 1 → b * b * b = 1 → p * a = a⁻¹ * p → p * b = b * p → a = 1 ∨ b = 1)
    (f : eisSU hω hstar →* H) (g : eisSU hω hstar) : f g = 1 ∨ f g = f ⟨signFlip hω, mem_signFlip hω hstar⟩ := by
  obtain ⟨hs, ht⟩ := kill_of_rels h4 h3 f (z := ⟨quarterTurn hω, mem_quarterTurn hω hstar⟩)
    (s := ⟨signTwo hω, (noShuffle_mem hω hstar).2.1⟩) (t₁ := ⟨rootOne hω, (noShuffle_mem hω hstar).2.2.1⟩)
    (t₂ := ⟨rootTwo hω, (noShuffle_mem hω hstar).2.2.2.1⟩) (Subtype.ext (quarterTurn_sq hω))
    (Subtype.ext (signTwo_sq hω)) (Subtype.ext (rootOne_cube hω)) (Subtype.ext (rootTwo_cube hω))
    (Subtype.ext (quarterTurn_rootOne hω)) (Subtype.ext (quarterTurn_rootTwo hω))
  exact hom_image_two hω hstar hind f (Or.inr hs) ht g

/-- The two facts of `hom_image_two_of_facts` in the dihedral group of order six, checked element by element. -/
private theorem dihedral_three_facts :
    (∀ p : DihedralGroup 3, p * p * (p * p) = 1 → p * p = 1) ∧
      ∀ a b p : DihedralGroup 3, a * a * a = 1 → b * b * b = 1 → p * a = a⁻¹ * p → p * b = b * p → a = 1 ∨ b = 1 := by
  decide +kernel

/-- The two facts of `hom_image_two_of_facts` carry over along an isomorphism. -/
private theorem facts_of_mulEquiv {H K : Type*} [Group H] [Group K] (e : K ≃* H)
    (h : (∀ p : K, p * p * (p * p) = 1 → p * p = 1) ∧
      ∀ a b p : K, a * a * a = 1 → b * b * b = 1 → p * a = a⁻¹ * p → p * b = b * p → a = 1 ∨ b = 1) :
    (∀ p : H, p * p * (p * p) = 1 → p * p = 1) ∧
      ∀ a b p : H, a * a * a = 1 → b * b * b = 1 → p * a = a⁻¹ * p → p * b = b * p → a = 1 ∨ b = 1 := by
  have one : ∀ x : H, e.symm x = 1 → x = 1 := fun x hx => e.symm.injective (hx.trans (map_one e.symm).symm)
  refine ⟨fun p hp => one _ ?_, fun a b p ha hb hpa hpb => ?_⟩
  · have hp' := congrArg e.symm hp
    simp only [map_mul, map_one] at hp' ⊢
    exact h.1 _ hp'
  · have ha' := congrArg e.symm ha
    have hb' := congrArg e.symm hb
    have hpa' := congrArg e.symm hpa
    have hpb' := congrArg e.symm hpb
    simp only [map_mul, map_inv, map_one] at ha' hb' hpa' hpb'
    exact (h.2 _ _ _ ha' hb' hpa' hpb').imp (one a) (one b)

/-- The corner `i` of a triangle with corners `0`, `1` and `2`. -/
private def triCorner (i : ZMod 3) : Fin 3 :=
  ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩

/-- The permutation of the corners of a triangle that an element of the dihedral group of order six gives: the rotation
`r i` sends `v ↦ v − i` and the reflection `sr i` sends `v ↦ i − v`. -/
private def trianglePerm : DihedralGroup 3 → Equiv.Perm (Fin 3)
  | .r i => Equiv.subRight (triCorner i)
  | .sr i => Equiv.subLeft (triCorner i)

private theorem trianglePerm_one : ∀ v : Fin 3, trianglePerm 1 v = (1 : Equiv.Perm (Fin 3)) v := by
  decide +kernel

private theorem trianglePerm_mul : ∀ (x y : DihedralGroup 3) (v : Fin 3),
    trianglePerm (x * y) v = (trianglePerm x * trianglePerm y) v := by
  decide +kernel

private theorem trianglePerm_inj : ∀ x y : DihedralGroup 3, trianglePerm x 0 = trianglePerm y 0 →
    trianglePerm x 1 = trianglePerm y 1 → x = y := by
  decide +kernel

/-- `trianglePerm` as a homomorphism. -/
private def triangleHom : DihedralGroup 3 →* Equiv.Perm (Fin 3) where
  toFun := trianglePerm
  map_one' := Equiv.ext trianglePerm_one
  map_mul' x y := Equiv.ext (trianglePerm_mul x y)

/-- The dihedral group of order six is the group of permutations of three things. -/
private theorem triangleHom_bijective : Function.Bijective triangleHom := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => trianglePerm_inj x y (DFunLike.congr_fun h 0)
    (DFunLike.congr_fun h 1), ?_⟩
  rw [DihedralGroup.card, Fintype.card_perm, Fintype.card_fin]
  decide

/-- **No homomorphism from `Γ` to the permutations of three things cycles them.** If `1` and `ω` are independent over
`ℤ`, every homomorphism `f` from `Γ` (`eisSU`) to the permutations of `Fin 3` has `f(g) = 1` or `f(g) = f(δ)` for every
`g`, where `δ` is the sign change `signFlip`: the two facts of `hom_image_two_of_facts` hold in the dihedral group of
order six, element by element, and that group is isomorphic to the permutations of `Fin 3`. -/
theorem hom_perm_three_image_two {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) (hind : ∀ a b : ℤ, (a : F) + b * ω = 0 → a = 0 ∧ b = 0)
    (f : eisSU hω hstar →* Equiv.Perm (Fin 3)) (g : eisSU hω hstar) :
    f g = 1 ∨ f g = f ⟨signFlip hω, mem_signFlip hω hstar⟩ :=
  have h := facts_of_mulEquiv (MulEquiv.ofBijective triangleHom triangleHom_bijective) dihedral_three_facts
  hom_image_two_of_facts hω hstar hind h.1 h.2 f g

/-- **Every element of `Γ` acts on three things as the identity or as a swap.** If `1` and `ω` are independent over
`ℤ`, a homomorphism `f` from `Γ` (`eisSU`) to the permutations of `Fin 3` has `f(g)² = 1` for every `g`: no element is
sent to a cycle of all three. -/
theorem hom_perm_three_sq {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) (hind : ∀ a b : ℤ, (a : F) + b * ω = 0 → a = 0 ∧ b = 0)
    (f : eisSU hω hstar →* Equiv.Perm (Fin 3)) (g : eisSU hω hstar) : f g * f g = 1 := by
  rcases hom_perm_three_image_two hω hstar hind f g with h | h
  · rw [h, one_mul]
  · have e : (⟨signFlip hω, mem_signFlip hω hstar⟩ : eisSU hω hstar) * ⟨signFlip hω, mem_signFlip hω hstar⟩ = 1 :=
      Subtype.ext (signFlip_sq hω)
    rw [h, ← map_mul, e, map_one]

/-! ### A homomorphism from `Γ` to a commutative group takes at most two values

A second quarter turn `y` (`sideTurn`), which in the basis `b₁, …, b₅` fixes `b₃`, `b₄` and `b₅` and sends `b₁ ↦ b₂` and
`b₂ ↦ −b₁`, lies in `Γ`. With the quarter turn `z` it satisfies two relations that hold among the rotations of a cube:
`y z y⁻¹ = z y⁻¹ z⁻¹` and `(z y⁻¹)³ = 1`. For a homomorphism `f` to a commutative group the first says `f(y) = f(z)⁻¹`,
the second then `f(z)⁶ = 1`, and `z⁴ = 1` leaves `f(s₂) = f(z)² = 1`. Since `z` inverts `t₂`, which has order three,
`f(t₂) = 1` as well. So `hom_image_two` applies: `f` takes only the values `1` and `f(δ)` (`hom_comm_image_two`), and
since `δ² = 1` the square of every value is `1` (`hom_comm_sq`). -/

/-- The whole-number part of the quarter turn `y`. -/
private def nsYA : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, -1, -1; 0, 1, 0, -1, 1; 0, 0, 1, 0, 0; 1, -1, 0, 0, 1; -1, -1, 0, -1, 0]

/-- The `ω`-part of the quarter turn `y`. -/
private def nsYB : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 1, 0, 0, 0; -1, 1, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, -1, 1; 0, 0, 0, -1, -1]

/-- The whole-number part of the inverse of `y`. -/
private def nsYiA : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 1, -1; 0, 1, 0, -1, -1; 0, 0, 1, 0, 0; -1, -1, 0, 0, -1; -1, 1, 0, 1, 0]

/-- The `ω`-part of the inverse of `y`. -/
private def nsYiB : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, -1, 0, 0, 0; 1, 1, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, -1, -1; 0, 0, 0, 1, -1]

/-- **The quarter turn `y`**: in the basis `diagBasis` (`noShuffle_diagonal`) it fixes the last three vectors, sends the
first to the second and the second to minus the first. -/
def sideTurn {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) : (Matrix (Fin 5) (Fin 5) F)ˣ :=
  mkGL hω nsYA nsYB nsYiA nsYiB ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

private theorem sideTurn_quarterTurn {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    sideTurn hω * quarterTurn hω * (sideTurn hω)⁻¹ = quarterTurn hω * (sideTurn hω)⁻¹ * (quarterTurn hω)⁻¹ := by
  apply Units.ext
  show eisMat ω nsYA nsYB * eisMat ω nsZA nsZB * eisMat ω nsYiA nsYiB =
    eisMat ω nsZA nsZB * eisMat ω nsYiA nsYiB * eisMat ω nsZiA nsZiB
  rw [eisMat_mul hω, eisMat_mul hω, eisMat_mul hω, eisMat_mul hω]
  exact eisMat_congr (by decide +kernel) (by decide +kernel)

private theorem quarterTurn_sideTurn_cube {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    quarterTurn hω * (sideTurn hω)⁻¹ * (quarterTurn hω * (sideTurn hω)⁻¹) * (quarterTurn hω * (sideTurn hω)⁻¹) =
      1 := by
  apply Units.ext
  show eisMat ω nsZA nsZB * eisMat ω nsYiA nsYiB * (eisMat ω nsZA nsZB * eisMat ω nsYiA nsYiB) *
    (eisMat ω nsZA nsZB * eisMat ω nsYiA nsYiB) = 1
  rw [eisMat_mul hω, eisMat_mul hω, eisMat_mul hω]
  exact eisMat_eq_one (by decide +kernel) (by decide +kernel)

/-- If `y z y⁻¹ = z y⁻¹ z⁻¹`, a homomorphism to a commutative group sends `y` to the inverse of the image of `z`. -/
private theorem comm_turn {G A : Type*} [Group G] [CommGroup A] (f : G →* A) {y z : G}
    (h : y * z * y⁻¹ = z * y⁻¹ * z⁻¹) : f y = (f z)⁻¹ := by
  have e := congrArg f h
  simp only [map_mul, map_inv] at e
  rw [mul_right_comm (f y), mul_inv_cancel, one_mul, mul_right_comm (f z), mul_inv_cancel, one_mul] at e
  rw [e, inv_inv]

/-- The quarter turn `y` lies in `Γ`: by its relation with `z`, its determinant is the inverse of that of `z`. -/
private theorem mem_sideTurn {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) : sideTurn hω ∈ eisSU hω hstar := by
  have hz : Units.map (Matrix.detMonoidHom (n := Fin 5) (R := F)) (quarterTurn hω) = 1 :=
    Units.ext ((mem_eisSU hω hstar _).1 (mem_quarterTurn hω hstar)).2.2
  have hy : Units.map (Matrix.detMonoidHom (n := Fin 5) (R := F)) (sideTurn hω) = 1 :=
    (comm_turn (Units.map (Matrix.detMonoidHom (n := Fin 5) (R := F))) (sideTurn_quarterTurn hω)).trans
      ((congrArg Inv.inv hz).trans inv_one)
  have hd := congrArg Units.val hy
  have e : (sideTurn hω).val = eisMat ω nsYA nsYB := rfl
  rw [Units.coe_map, Units.val_one, Matrix.coe_detMonoidHom, e] at hd
  exact mem_of_ids hω hstar e (by decide +kernel) (by decide +kernel) hd

private theorem eq_one_of_cube_sq {A : Type*} [Group A] {u : A} (h3 : u * u * u = 1) (h2 : u * u = 1) : u = 1 := by
  rw [h2, one_mul] at h3
  exact h3

/-- A homomorphism to a commutative group kills `s = z²` when `z⁴ = 1`, `y z y⁻¹ = z y⁻¹ z⁻¹` and `(z y⁻¹)³ = 1`. -/
private theorem comm_kill_of_turns {G A : Type*} [Group G] [CommGroup A] (f : G →* A) {y z s : G} (hzz : z * z = s)
    (hss : s * s = 1) (hyz : y * z * y⁻¹ = z * y⁻¹ * z⁻¹) (h3 : z * y⁻¹ * (z * y⁻¹) * (z * y⁻¹) = 1) : f s = 1 := by
  have e3 := congrArg f h3
  have e4 := congrArg f hss
  rw [← hzz] at e4 ⊢
  simp only [map_mul, map_inv, map_one, comm_turn f hyz, inv_inv] at e3 e4 ⊢
  exact eq_one_of_cube_sq e3 e4

/-- A homomorphism to a commutative group kills `t` when `z t = t⁻¹ z` and `t³ = 1`. -/
private theorem comm_kill_of_inv {G A : Type*} [Group G] [CommGroup A] (f : G →* A) {z t : G} (hzt : z * t = t⁻¹ * z)
    (h3 : t * t * t = 1) : f t = 1 := by
  have e3 := congrArg f h3
  have e := congrArg f hzt
  simp only [map_mul, map_inv, map_one] at e3 e
  rw [mul_comm (f z)] at e
  exact eq_one_of_cube_sq e3 (mul_eq_one_iff_eq_inv.2 (mul_right_cancel e))

/-- **A homomorphism from `Γ` to a commutative group takes at most two values.** If `1` and `ω` are independent over
`ℤ`, every homomorphism `f` from `Γ` (`eisSU`) to a commutative group has `f(g) = 1` or `f(g) = f(δ)` for every `g`,
where `δ` is the sign change `signFlip`. The relations between the quarter turns `sideTurn` and `quarterTurn` of `Γ`
make `f` kill `s₂`, the order-three element `t₂` is inverted by `quarterTurn` and so killed too, and `hom_image_two`
applies. -/
theorem hom_comm_image_two {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) (hind : ∀ a b : ℤ, (a : F) + b * ω = 0 → a = 0 ∧ b = 0) {A : Type*} [CommGroup A]
    (f : eisSU hω hstar →* A) (g : eisSU hω hstar) : f g = 1 ∨ f g = f ⟨signFlip hω, mem_signFlip hω hstar⟩ := by
  have hs := comm_kill_of_turns f (y := ⟨sideTurn hω, mem_sideTurn hω hstar⟩)
    (z := ⟨quarterTurn hω, mem_quarterTurn hω hstar⟩) (s := ⟨signTwo hω, (noShuffle_mem hω hstar).2.1⟩)
    (Subtype.ext (quarterTurn_sq hω)) (Subtype.ext (signTwo_sq hω)) (Subtype.ext (sideTurn_quarterTurn hω))
    (Subtype.ext (quarterTurn_sideTurn_cube hω))
  have ht := comm_kill_of_inv f (z := ⟨quarterTurn hω, mem_quarterTurn hω hstar⟩)
    (t := ⟨rootTwo hω, (noShuffle_mem hω hstar).2.2.2.1⟩) (Subtype.ext (quarterTurn_rootTwo hω))
    (Subtype.ext (rootTwo_cube hω))
  exact hom_image_two hω hstar hind f (Or.inr hs) (Or.inr ht) g

/-- **Every value of a homomorphism from `Γ` to a commutative group has square one.** If `1` and `ω` are independent
over `ℤ`, a homomorphism `f` from `Γ` (`eisSU`) to a commutative group has `f(g)² = 1` for every `g`; so a homomorphism
to the nonzero complex numbers takes only the values `1` and `−1`. -/
theorem hom_comm_sq {F : Type*} [CommRing F] [StarRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (hstar : star ω = ω ^ 2)
    (hind : ∀ a b : ℤ, (a : F) + b * ω = 0 → a = 0 ∧ b = 0) {A : Type*} [CommGroup A] (f : eisSU hω hstar →* A)
    (g : eisSU hω hstar) : f g * f g = 1 := by
  rcases hom_comm_image_two hω hstar hind f g with h | h
  · rw [h, one_mul]
  · have e : (⟨signFlip hω, mem_signFlip hω hstar⟩ : eisSU hω hstar) * ⟨signFlip hω, mem_signFlip hω hstar⟩ = 1 :=
      Subtype.ext (signFlip_sq hω)
    rw [h, ← map_mul, e, map_one]

end NoShuffleGen

/-! ### A home for the Higgs field: two mirrors on six variables

The Standard Model's forces are the blocks `3 + 2` of matrices in five variables, and its Higgs field has the charges
of an entry that joins the weak pair to something neutral. Five variables leave no such entry: the entries that join
colour to weak carry colour. Published work breaks a larger symmetry with one hidden direction, an interval whose two
ends act as mirrors (Kawamura), and, with a sixth variable added, finds the Higgs field among the components of the
force field along that direction: "gauge-Higgs unification" (Hall, Nomura and Smith; Burdman and Nomura; Haba, Hosotani,
Kawamura and Yamashita; Lim and Maru). A mirror reverses some of the variables: it is a diagonal matrix of signs. At low
energy a component of the force field survives when both mirrors keep it, and a component along the hidden direction
survives, as a scalar field, when both mirrors flip it. That rule, the hidden direction and the sixth variable are
physics, taken from those sources and put in by hand; this section proves the bookkeeping that follows from them.

Write a mirror as a function `s` to `Bool`, `true` for a reversed variable. For a pair of mirrors `s, t` and two
different variables `i, j`, the entry `(i, j)` is kept as a force when `s i = s j` and `t i = t j` (`KeptForce`), kept
as a scalar when `s i ≠ s j` and `t i ≠ t j` (`KeptScalar`), and removed otherwise.

* `higgs_home`, `higgs_home_charges`: Lim and Maru's pair, with the variables ordered colour, weak, sixth, keeps as
  forces the 8 entries inside the colour block and the weak block, keeps as scalars exactly the 4 entries that join
  the weak pair to the sixth variable, and removes the other 18. The 4 scalars carry the charges of one Higgs doublet
  and its conjugate.
* `higgs_home_unique`, `higgs_home_six`, `higgs_home_conditions`: for any number of variables and any pair of mirrors,
  if the forces are exactly the entries inside a colour block and a weak block, no scalar touches colour, and there is
  a scalar, then there is exactly one further variable and the scalars are exactly the entries that join it to the
  weak block. With three colours and a weak pair that is six variables; the pair above meets the conditions.
* `mirrors_keep_iff`, `mirrors_flip_iff`, `higgs_home_fields`: the same for matrices in place of single entries.
* `higgs_hexagon`: on three variables the mirror that reverses the third, used at both ends, keeps 2 entries as forces
  and the other 4 as scalars (the weak half of the two-hexagon model of Haba, Hosotani, Kawamura and Yamashita).
* `tilt_alone_keeps_directions`, `tilt_into_mirror`, `tilt_keeps_iff`, `tilt_keeps_charge`, `tilt_ends`,
  `higgs_home_full_tilt`: what a nonzero value of the scalar, a tilt, does. Alone it keeps a full set of commuting
  directions. With the mirrors it can be moved into the second mirror (Haba, Harada, Hosotani and Kawamura), and then
  a diagonal direction survives exactly when its fifth and sixth entries agree: of isospin and hypercharge only their
  sum, the electric charge. At full tilt the second mirror reverses the fifth variable in place of the sixth, and the
  forces are those of a block of four variables.

Only mirrors that are diagonal matrices of signs are covered. Nothing here derives the Higgs field from arithmetic,
fixes a mass, or proves the physical rule; the statements were written after the answer was known. -/

section HiggsHome

/-- The entry `(i, j)` is kept as a force by the pair of mirrors `s, t`: the two variables differ and neither mirror
tells them apart. -/
abbrev KeptForce {ι : Type*} (s t : ι → Bool) (i j : ι) : Prop := i ≠ j ∧ s i = s j ∧ t i = t j

/-- The entry `(i, j)` is kept as a scalar by the pair of mirrors `s, t`: both mirrors tell the two variables apart. -/
abbrev KeptScalar {ι : Type*} (s t : ι → Bool) (i j : ι) : Prop := s i ≠ s j ∧ t i ≠ t j

/-- The first mirror of the home: it reverses the sixth variable only, `diag(+, +, +, +, +, −)`. -/
def homeFirst : Fin 6 → Bool := ![false, false, false, false, false, true]

/-- The second mirror of the home: it reverses the three colours and the sixth variable, `diag(−, −, −, +, +, −)`. This
is Lim and Maru's `diag(+, +, −, −, −, −)` with the variables ordered colour, weak, sixth. -/
def homeSecond : Fin 6 → Bool := ![true, true, true, false, false, true]

/-- The second mirror at full tilt: it reverses the fifth variable in place of the sixth, `diag(−, −, −, +, −, +)`. -/
def homeTurned : Fin 6 → Bool := ![true, true, true, false, true, false]

/-- The half turn of the plane of the fifth and sixth variables, as a mirror: `diag(+, +, +, +, −, −)`. -/
def homeFlip : Fin 6 → Bool := ![false, false, false, false, true, true]

/-- The three colour variables among the six. -/
def homeColour : Finset (Fin 6) := {0, 1, 2}

/-- The two weak variables among the six. -/
def homeWeak : Finset (Fin 6) := {3, 4}

/-- The charges of the six variables under the Standard Model's forces: the two labels of colour, the label of the weak
force and six times the hypercharge. The first five are `fiveWeights`; the sixth variable is given no charge, as in Lim
and Maru's model, where the hypercharge lies in the block of the first five variables. -/
def sixWeights : Fin 6 → ℤ × ℤ × ℤ × ℤ :=
  ![(1, 0, 0, -2), (-1, 1, 0, -2), (0, -1, 0, -2), (0, 0, 1, 3), (0, 0, -1, 3), (0, 0, 0, 0)]

/-- The mirror on three variables that reverses the third, `diag(+, +, −)`. -/
def hexMirror : Fin 3 → Bool := ![false, false, true]

/-- **Two mirrors on six variables keep the Standard Model's forces and one Higgs doublet.** Of the 30 entries `(i, j)`,
`i ≠ j`, the mirrors `diag(+, +, +, +, +, −)` and `diag(−, −, −, +, +, −)` keep as forces exactly the entries inside the
colour block and inside the weak block, 8 of them; they keep as scalars exactly the entries that join a weak variable
to the sixth, 4 of them; and they remove the other 18. The pair is that of Lim and Maru (arXiv:0706.1397) and, up to
the overall sign of the second mirror, that of Hall, Nomura and Smith (arXiv:hep-ph/0107331, section 5); that the kept
entries are the fields that survive at low energy is physics from those sources, not proved here. -/
theorem higgs_home :
    (∀ i j : Fin 6, KeptForce homeFirst homeSecond i j ↔
        i ≠ j ∧ ((i ∈ homeColour ∧ j ∈ homeColour) ∨ (i ∈ homeWeak ∧ j ∈ homeWeak))) ∧
      (∀ i j : Fin 6, KeptScalar homeFirst homeSecond i j ↔ (i ∈ homeWeak ∧ j = 5) ∨ (i = 5 ∧ j ∈ homeWeak)) ∧
      ((Finset.univ : Finset (Fin 6 × Fin 6)).filter fun x => KeptForce homeFirst homeSecond x.1 x.2).card = 8 ∧
      ((Finset.univ : Finset (Fin 6 × Fin 6)).filter fun x => KeptScalar homeFirst homeSecond x.1 x.2).card = 4 ∧
      ((Finset.univ : Finset (Fin 6 × Fin 6)).filter fun x =>
        x.1 ≠ x.2 ∧ ¬KeptForce homeFirst homeSecond x.1 x.2 ∧ ¬KeptScalar homeFirst homeSecond x.1 x.2).card = 18 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The kept scalars have the charges of the Higgs field.** With the charges `sixWeights`, an entry `(i, j)` carrying
the charge of `i` minus that of `j`, the 4 kept scalars are a weak doublet without colour of hypercharge `1/2` and its
conjugate, and the 8 kept forces carry the charges of the gluons and of the two charged weak bosons. The sixth variable
is given no charge: Lim and Maru take the hypercharge inside the block of the first five variables. The mirrors keep a
second direction of this kind (`higgs_home_fields`); which combination is the hypercharge is physics from the source,
not proved here. -/
theorem higgs_home_charges :
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter fun x => KeptScalar homeFirst homeSecond x.1 x.2).val.map
          (fun x => sixWeights x.1 - sixWeights x.2) =
        (multipletWeights [(0, 0, 1), (0, 0, -1)] [3, -3] : Multiset (ℤ × ℤ × ℤ × ℤ)) ∧
      ((Finset.univ : Finset (Fin 6 × Fin 6)).filter fun x => KeptForce homeFirst homeSecond x.1 x.2).val.map
          (fun x => sixWeights x.1 - sixWeights x.2) =
        (([(2, -1, 0, 0), (1, 1, 0, 0), (-1, 2, 0, 0), (-2, 1, 0, 0), (-1, -1, 0, 0), (1, -2, 0, 0),
          (0, 0, 2, 0), (0, 0, -2, 0)] : List (ℤ × ℤ × ℤ × ℤ)) : Multiset (ℤ × ℤ × ℤ × ℤ)) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- **The home meets the conditions of the uniqueness statement.** Three colours, a weak pair that shares no variable
with them, no scalar that touches colour, and at least one scalar: with the first part of `higgs_home` these are the
hypotheses of `higgs_home_unique` and `higgs_home_six`, so those statements are not empty. -/
theorem higgs_home_conditions :
    homeColour.card = 3 ∧ homeWeak.card = 2 ∧ (∀ i : Fin 6, i ∈ homeColour → i ∉ homeWeak) ∧
      (∀ i j : Fin 6, KeptScalar homeFirst homeSecond i j → i ∉ homeColour) ∧
      ∃ i j : Fin 6, KeptScalar homeFirst homeSecond i j := by
  decide +kernel

/-- **One mirror on three variables keeps a weak force and a doublet.** With the mirror `diag(+, +, −)` at both ends, of
the 6 entries of three variables the 2 between the first two variables are kept as forces and the other 4 as scalars;
none is removed. This is the weak half of the model of Haba, Hosotani, Kawamura and Yamashita (arXiv:hep-ph/0401183),
whose mirror `diag(1, −1, −1)` is this one up to an overall sign and the order of the variables, and whose colour half
is a second, untouched set of three variables. -/
theorem higgs_hexagon :
    (∀ i j : Fin 3, KeptForce hexMirror hexMirror i j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ∧
      (∀ i j : Fin 3, KeptScalar hexMirror hexMirror i j ↔ (i ≠ 2 ∧ j = 2) ∨ (i = 2 ∧ j ≠ 2)) ∧
      ∀ i j : Fin 3, i ≠ j → KeptForce hexMirror hexMirror i j ∨ KeptScalar hexMirror hexMirror i j := by
  decide +kernel

/-- Two truth values that both differ from a third are equal. -/
private theorem bool_ne_ne : ∀ x y z : Bool, x ≠ y → y ≠ z → x = z := by
  decide +kernel

/-- Of the four pairs of truth values, two that are neither equal nor opposite to a third pair are equal or opposite
to each other. -/
private theorem bool_adjacent : ∀ sx tx sy ty sc tc : Bool, ¬(sx = sc ∧ tx = tc) → ¬(sx ≠ sc ∧ tx ≠ tc) →
    ¬(sy = sc ∧ ty = tc) → ¬(sy ≠ sc ∧ ty ≠ tc) → (sx = sy ∧ tx = ty) ∨ (sx ≠ sy ∧ tx ≠ ty) := by
  decide +kernel

/-- Under the conditions of `higgs_home_unique`, two variables outside the colour block are told apart by neither
mirror or by both. -/
private theorem home_adjacent {ι : Type*} {s t : ι → Bool} {C W : Finset ι} {c : ι} (hc : c ∈ C)
    (hCW : ∀ i, i ∈ C → i ∉ W)
    (hF : ∀ i j, KeptForce s t i j ↔ i ≠ j ∧ ((i ∈ C ∧ j ∈ C) ∨ (i ∈ W ∧ j ∈ W)))
    (hS : ∀ i j, KeptScalar s t i j → i ∉ C) {x y : ι} (hx : x ∉ C) (hy : y ∉ C) :
    (s x = s y ∧ t x = t y) ∨ (s x ≠ s y ∧ t x ≠ t y) := by
  have key : ∀ z, z ∉ C → ¬(s z = s c ∧ t z = t c) ∧ ¬(s z ≠ s c ∧ t z ≠ t c) := by
    intro z hz
    refine ⟨fun hsame => ?_, fun hopp => hS c z ⟨fun e => hopp.1 e.symm, fun e => hopp.2 e.symm⟩ hc⟩
    have hne : z ≠ c := by
      intro e
      rw [e] at hz
      exact hz hc
    rcases ((hF z c).mp ⟨hne, hsame.1, hsame.2⟩).2 with h1 | h1
    · exact hz h1.1
    · exact hCW c hc h1.2
  exact bool_adjacent (s x) (t x) (s y) (t y) (s c) (t c) (key x hx).1 (key x hx).2 (key y hy).1 (key y hy).2

/-- Under the conditions of `higgs_home_unique`, a variable `h` outside the colour block that forms a scalar with a
weak variable is the only variable outside both blocks, and the scalars are the entries that join it to the weak
block. -/
private theorem home_core {ι : Type*} {s t : ι → Bool} {C W : Finset ι} {c w h : ι} (hc : c ∈ C) (hw : w ∈ W)
    (hCW : ∀ i, i ∈ C → i ∉ W)
    (hF : ∀ i j, KeptForce s t i j ↔ i ≠ j ∧ ((i ∈ C ∧ j ∈ C) ∨ (i ∈ W ∧ j ∈ W)))
    (hS : ∀ i j, KeptScalar s t i j → i ∉ C) (hh : h ∉ C) (hwh : KeptScalar s t w h) :
    h ∉ W ∧ (∀ i, i ∈ C ∨ i ∈ W ∨ i = h) ∧
      ∀ i j, KeptScalar s t i j ↔ (i ∈ W ∧ j = h) ∨ (i = h ∧ j ∈ W) := by
  have hwC : w ∉ C := fun hwc => hCW w hwc hw
  have hWcls : ∀ i, i ∈ W → s i = s w ∧ t i = t w := by
    intro i hi
    rcases eq_or_ne i w with e | e
    · exact ⟨congrArg s e, congrArg t e⟩
    · exact ((hF i w).mpr ⟨e, Or.inr ⟨hi, hw⟩⟩).2
  have hhW : h ∉ W := fun hhw => hwh.1 (hWcls h hhw).1.symm
  have htri : ∀ i, i ∈ C ∨ i ∈ W ∨ i = h := by
    intro i
    by_cases hi : i ∈ C
    · exact Or.inl hi
    · rcases home_adjacent hc hCW hF hS hi hwC with h1 | h1
      · rcases eq_or_ne i w with e | e
        · rw [e]
          exact Or.inr (Or.inl hw)
        · rcases ((hF i w).mp ⟨e, h1.1, h1.2⟩).2 with h3 | h3
          · exact absurd h3.1 hi
          · exact Or.inr (Or.inl h3.1)
      · rcases eq_or_ne i h with e | e
        · exact Or.inr (Or.inr e)
        · rcases ((hF i h).mp ⟨e, bool_ne_ne (s i) (s w) (s h) h1.1 hwh.1,
            bool_ne_ne (t i) (t w) (t h) h1.2 hwh.2⟩).2 with h3 | h3
          · exact absurd h3.2 hh
          · exact absurd h3.2 hhW
  refine ⟨hhW, htri, fun i j => ⟨fun hij => ?_, ?_⟩⟩
  · have hi : i ∉ C := hS i j hij
    have hj : j ∉ C := hS j i ⟨fun e => hij.1 e.symm, fun e => hij.2 e.symm⟩
    rcases htri i with h1 | h1 | h1
    · exact absurd h1 hi
    · rcases htri j with h2 | h2 | h2
      · exact absurd h2 hj
      · exact absurd ((hWcls i h1).1.trans (hWcls j h2).1.symm) hij.1
      · exact Or.inl ⟨h1, h2⟩
    · rcases htri j with h2 | h2 | h2
      · exact absurd h2 hj
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (congrArg s (h1.trans h2.symm)) hij.1
  · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
    · rw [hj]
      exact ⟨fun e => hwh.1 ((hWcls i hi).1.symm.trans e), fun e => hwh.2 ((hWcls i hi).2.symm.trans e)⟩
    · rw [hi]
      exact ⟨fun e => hwh.1 (e.trans (hWcls j hj).1).symm, fun e => hwh.2 (e.trans (hWcls j hj).2).symm⟩

/-- **The home is forced: one further variable, joined to the weak block.** Take any set of variables and any pair of
mirrors `s, t`, each a choice of variables to reverse. Suppose the entries kept as forces are exactly those inside a
colour block `C` and inside a weak block `W`, two nonempty sets with no common variable; no entry kept as a scalar
starts at a colour; and some entry is kept as a scalar. Then there is a variable `h` outside both blocks, every
variable is a colour, a weak variable or `h`, and the entries kept as scalars are exactly those that join `h` to the
weak block, in either order. That every scalar touches the weak block is a conclusion, not a hypothesis. Mirrors that
are not diagonal matrices of signs are not covered. -/
theorem higgs_home_unique {ι : Type*} (s t : ι → Bool) (C W : Finset ι) (hC : C.Nonempty) (hW : W.Nonempty)
    (hCW : ∀ i, i ∈ C → i ∉ W)
    (hF : ∀ i j, KeptForce s t i j ↔ i ≠ j ∧ ((i ∈ C ∧ j ∈ C) ∨ (i ∈ W ∧ j ∈ W)))
    (hS : ∀ i j, KeptScalar s t i j → i ∉ C) (hE : ∃ i j, KeptScalar s t i j) :
    ∃ h, h ∉ C ∧ h ∉ W ∧ (∀ i, i ∈ C ∨ i ∈ W ∨ i = h) ∧
      ∀ i j, KeptScalar s t i j ↔ (i ∈ W ∧ j = h) ∨ (i = h ∧ j ∈ W) := by
  obtain ⟨c, hc⟩ := hC
  obtain ⟨w, hw⟩ := hW
  obtain ⟨a, b, hab⟩ := hE
  have hwC : w ∉ C := fun hwc => hCW w hwc hw
  have haC : a ∉ C := hS a b hab
  have hbC : b ∉ C := hS b a ⟨fun e => hab.1 e.symm, fun e => hab.2 e.symm⟩
  rcases home_adjacent hc hCW hF hS hwC haC with h1 | h1
  · exact ⟨b, hbC, home_core hc hw hCW hF hS hbC
      ⟨fun e => hab.1 (h1.1.symm.trans e), fun e => hab.2 (h1.2.symm.trans e)⟩⟩
  · exact ⟨a, haC, home_core hc hw hCW hF hS haC h1⟩

/-- **Three colours and a weak pair need exactly six variables.** Under the conditions of `higgs_home_unique`, if the
colour block has three variables and the weak block two, the number of variables is six. So with five variables, or
with seven or more, no pair of mirrors of this kind meets the conditions. -/
theorem higgs_home_six {ι : Type*} [Fintype ι] (s t : ι → Bool) (C W : Finset ι)
    (hC : C.card = 3) (hW : W.card = 2) (hCW : ∀ i, i ∈ C → i ∉ W)
    (hF : ∀ i j, KeptForce s t i j ↔ i ≠ j ∧ ((i ∈ C ∧ j ∈ C) ∨ (i ∈ W ∧ j ∈ W)))
    (hS : ∀ i j, KeptScalar s t i j → i ∉ C) (hE : ∃ i j, KeptScalar s t i j) : Fintype.card ι = 6 := by
  classical
  obtain ⟨h, hhC, hhW, htri, -⟩ := higgs_home_unique s t C W (Finset.card_pos.mp (by omega))
    (Finset.card_pos.mp (by omega)) hCW hF hS hE
  have hu : (Finset.univ : Finset ι) = insert h (C ∪ W) := by
    ext i
    refine ⟨fun _ => ?_, fun _ => Finset.mem_univ i⟩
    rcases htri i with hi | hi | hi
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hi)))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hi)))
    · exact Finset.mem_insert.mpr (Or.inl hi)
  have hn : h ∉ C ∪ W := fun hm => (Finset.mem_union.mp hm).elim hhC hhW
  have h0 : (Finset.univ : Finset ι).card = (insert h (C ∪ W)).card := congrArg Finset.card hu
  have h1 : (insert h (C ∪ W)).card = (C ∪ W).card + 1 := Finset.card_insert_of_notMem hn
  have h2 : (C ∪ W).card = C.card + W.card :=
    Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun i hi => hCW i hi)
  have h3 : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  omega

/-- The sign a mirror gives a variable: `-1` if it reverses the variable, `1` if it keeps it. -/
noncomputable def mirrorSign : Bool → ℂ
  | true => -1
  | false => 1

/-- A mirror as a matrix: the diagonal matrix of its signs. -/
noncomputable def mirrorMat {ι : Type*} [DecidableEq ι] (s : ι → Bool) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => mirrorSign (s i)

/-- Two equal signs leave a number as it is. -/
private theorem mirrorSign_same : ∀ (x : Bool) (a : ℂ), mirrorSign x * a * mirrorSign x = a
  | false, a => by
    change (1 : ℂ) * a * 1 = a
    ring
  | true, a => by
    change (-1 : ℂ) * a * -1 = a
    ring

/-- Two different signs turn a number into its negative. -/
private theorem mirrorSign_diff : ∀ x y : Bool, x ≠ y → ∀ a : ℂ, mirrorSign x * a * mirrorSign y = -a
  | false, false, h, _ => absurd rfl h
  | false, true, _, a => by
    change (1 : ℂ) * a * -1 = -a
    ring
  | true, false, _, a => by
    change (-1 : ℂ) * a * 1 = -a
    ring
  | true, true, h, _ => absurd rfl h

/-- A mirror's sign squares to one. -/
private theorem mirrorSign_sq : ∀ x : Bool, mirrorSign x * mirrorSign x = 1
  | false => by
    change (1 : ℂ) * 1 = 1
    ring
  | true => by
    change (-1 : ℂ) * -1 = 1
    ring

/-- The signs of two mirrors multiply to the sign of the two applied in turn. -/
private theorem mirrorSign_mul : ∀ x y : Bool, mirrorSign x * mirrorSign y = mirrorSign (x != y)
  | false, false => by
    change (1 : ℂ) * 1 = 1
    ring
  | false, true => by
    change (1 : ℂ) * -1 = -1
    ring
  | true, false => by
    change (-1 : ℂ) * 1 = -1
    ring
  | true, true => by
    change (-1 : ℂ) * -1 = 1
    ring

/-- An entry of a matrix reflected in a mirror: the entry times the signs of its row and its column. -/
private theorem mirror_conj_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → Bool) (A : Matrix ι ι ℂ)
    (i j : ι) : (mirrorMat s * A * mirrorMat s) i j = mirrorSign (s i) * A i j * mirrorSign (s j) := by
  rw [mirrorMat, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- A mirror keeps a matrix exactly when the matrix has no entry between a reversed and a kept variable. -/
private theorem mirror_fixes_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → Bool) (A : Matrix ι ι ℂ) :
    mirrorMat s * A * mirrorMat s = A ↔ ∀ i j, s i ≠ s j → A i j = 0 := by
  constructor
  · intro h i j hij
    have e : mirrorSign (s i) * A i j * mirrorSign (s j) = A i j :=
      (mirror_conj_apply s A i j).symm.trans (congrFun (congrFun h i) j)
    rw [mirrorSign_diff (s i) (s j) hij] at e
    linear_combination (-1 / 2 : ℂ) * e
  · intro h
    ext i j
    rw [mirror_conj_apply]
    rcases eq_or_ne (s i) (s j) with e | e
    · rw [e]
      exact mirrorSign_same (s j) (A i j)
    · rw [h i j e, mul_zero, zero_mul]

/-- A mirror flips a matrix exactly when every entry of the matrix lies between a reversed and a kept variable. -/
private theorem mirror_flips_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → Bool) (A : Matrix ι ι ℂ) :
    mirrorMat s * A * mirrorMat s = -A ↔ ∀ i j, s i = s j → A i j = 0 := by
  constructor
  · intro h i j hij
    have e : mirrorSign (s i) * A i j * mirrorSign (s j) = -A i j :=
      ((mirror_conj_apply s A i j).symm.trans (congrFun (congrFun h i) j)).trans (Matrix.neg_apply A i j)
    rw [hij, mirrorSign_same] at e
    linear_combination (1 / 2 : ℂ) * e
  · intro h
    ext i j
    rw [Matrix.neg_apply, mirror_conj_apply]
    rcases eq_or_ne (s i) (s j) with e | e
    · rw [h i j e, mul_zero, zero_mul, neg_zero]
    · exact mirrorSign_diff (s i) (s j) e (A i j)

/-- **What two mirrors keep.** A matrix is kept by both mirrors, `P A P = A` for each mirror matrix `P`, exactly when
every nonzero entry `(i, j)` joins two variables that neither mirror tells apart: an entry kept as a force, or a
diagonal entry. In the physics of a hidden interval these are the components of the force field that survive at low
energy (Kawamura; Lim and Maru); that reading is not proved here. -/
theorem mirrors_keep_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (s t : ι → Bool) (A : Matrix ι ι ℂ) :
    (mirrorMat s * A * mirrorMat s = A ∧ mirrorMat t * A * mirrorMat t = A) ↔
      ∀ i j, A i j ≠ 0 → s i = s j ∧ t i = t j := by
  constructor
  · rintro ⟨h1, h2⟩ i j hA
    exact ⟨Classical.byContradiction fun e => hA ((mirror_fixes_iff s A).mp h1 i j e),
      Classical.byContradiction fun e => hA ((mirror_fixes_iff t A).mp h2 i j e)⟩
  · intro h
    exact ⟨(mirror_fixes_iff s A).mpr fun i j e => Classical.byContradiction fun hA => e (h i j hA).1,
      (mirror_fixes_iff t A).mpr fun i j e => Classical.byContradiction fun hA => e (h i j hA).2⟩

/-- **What two mirrors flip.** A matrix is flipped by both mirrors, `P A P = -A` for each mirror matrix `P`, exactly
when every nonzero entry is kept as a scalar. In the physics of a hidden interval these are the components along the
hidden direction that survive at low energy as scalar fields; that reading is not proved here. -/
theorem mirrors_flip_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (s t : ι → Bool) (A : Matrix ι ι ℂ) :
    (mirrorMat s * A * mirrorMat s = -A ∧ mirrorMat t * A * mirrorMat t = -A) ↔
      ∀ i j, A i j ≠ 0 → KeptScalar s t i j := by
  constructor
  · rintro ⟨h1, h2⟩ i j hA
    exact ⟨fun e => hA ((mirror_flips_iff s A).mp h1 i j e), fun e => hA ((mirror_flips_iff t A).mp h2 i j e)⟩
  · intro h
    exact ⟨(mirror_flips_iff s A).mpr fun i j e => Classical.byContradiction fun hA => (h i j hA).1 e,
      (mirror_flips_iff t A).mpr fun i j e => Classical.byContradiction fun hA => (h i j hA).2 e⟩

/-- **The fields of the home.** For the pair of mirrors of `higgs_home`, a matrix in six variables is kept by both
exactly when it has a colour block, a weak block and one entry for the sixth variable, and nothing else: the Standard
Model's forces, one further diagonal direction (the extra `U(1)` of Lim and Maru's model) and the multiples of the
identity. It is flipped by both exactly when its only entries join a weak variable to the sixth: for a Hermitian
matrix, two complex numbers, one doublet. -/
theorem higgs_home_fields (A : Matrix (Fin 6) (Fin 6) ℂ) :
    ((mirrorMat homeFirst * A * mirrorMat homeFirst = A ∧ mirrorMat homeSecond * A * mirrorMat homeSecond = A) ↔
        ∀ i j, A i j ≠ 0 →
          (i ∈ homeColour ∧ j ∈ homeColour) ∨ (i ∈ homeWeak ∧ j ∈ homeWeak) ∨ (i = 5 ∧ j = 5)) ∧
      ((mirrorMat homeFirst * A * mirrorMat homeFirst = -A ∧
          mirrorMat homeSecond * A * mirrorMat homeSecond = -A) ↔
        ∀ i j, A i j ≠ 0 → (i ∈ homeWeak ∧ j = 5) ∨ (i = 5 ∧ j ∈ homeWeak)) := by
  have hk : ∀ i j : Fin 6, (homeFirst i = homeFirst j ∧ homeSecond i = homeSecond j) ↔
      ((i ∈ homeColour ∧ j ∈ homeColour) ∨ (i ∈ homeWeak ∧ j ∈ homeWeak) ∨ (i = 5 ∧ j = 5)) := by
    decide +kernel
  exact ⟨(mirrors_keep_iff homeFirst homeSecond A).trans
      ⟨fun h i j hA => (hk i j).mp (h i j hA), fun h i j hA => (hk i j).mpr (h i j hA)⟩,
    (mirrors_flip_iff homeFirst homeSecond A).trans
      ⟨fun h i j hA => (higgs_home.2.1 i j).mp (h i j hA), fun h i j hA => (higgs_home.2.1 i j).mpr (h i j hA)⟩⟩

/-- Two diagonal matrices commute. -/
private theorem diagonal_mul_comm {n : Type*} [Fintype n] [DecidableEq n] (a b : n → ℂ) :
    Matrix.diagonal a * Matrix.diagonal b = Matrix.diagonal b * Matrix.diagonal a := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm (a i) (b i)

/-- Two matrices written in the same basis multiply entry by entry in that basis. -/
private theorem conj_mul_conj {n : Type*} [Fintype n] [DecidableEq n] {U V : Matrix n n ℂ} (h : V * U = 1)
    (M N : Matrix n n ℂ) : U * M * V * (U * N * V) = U * (M * N) * V := by
  have hc : ∀ X : Matrix n n ℂ, V * (U * X) = X := fun X => by rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  simp only [Matrix.mul_assoc, hc]

open scoped Matrix in
/-- **A tilt alone keeps a full set of directions.** A tilt, a constant value of a field in the hidden direction, is a
Hermitian matrix `X`. In a unitary basis `U` that makes it diagonal, every diagonal matrix commutes with it: as many
independent commuting directions as there are variables survive, whatever the tilt. So a tilt with no mirrors cannot
remove a direction; in the home below it removes one, and that needs the mirrors. -/
theorem tilt_alone_keeps_directions {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ}
    (hX : X.IsHermitian) :
    ∃ U : Matrix n n ℂ, U * Uᴴ = 1 ∧
      ∀ d : n → ℂ, X * (U * Matrix.diagonal d * Uᴴ) = U * Matrix.diagonal d * Uᴴ * X := by
  obtain ⟨U, l, hU, hX', -⟩ := exists_unitary_diagonal hX
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  refine ⟨U, hU, fun d => ?_⟩
  rw [hX', conj_mul_conj hU', conj_mul_conj hU', diagonal_mul_comm (fun i => (l i : ℂ)) d]

/-- **A tilt can be moved into a mirror.** Let `P` be a mirror, `P * P = 1`, and let `A` be kept by it, `A * P = P * A`.
Then `A` commutes with the tilted mirror `W * P` exactly when it commutes with `W`. With `W` the turn made by a tilt,
this is the rule of Haba, Harada, Hosotani and Kawamura (arXiv:hep-ph/0212035): a tilt is equivalent to no tilt and the
second mirror replaced by `W * P`, and the surviving symmetry is what commutes with the two mirrors so obtained. The
equivalence itself is physics from that source, not proved here. -/
theorem tilt_into_mirror {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) {A P : Matrix n n ℂ}
    (hP : P * P = 1) (hA : A * P = P * A) : A * (W * P) = W * P * A ↔ A * W = W * A := by
  constructor
  · intro h
    calc A * W = A * W * (P * P) := by rw [hP, Matrix.mul_one]
      _ = A * (W * P) * P := by simp only [Matrix.mul_assoc]
      _ = W * P * A * P := by rw [h]
      _ = W * (P * A) * P := by simp only [Matrix.mul_assoc]
      _ = W * (A * P) * P := by rw [hA]
      _ = W * A * (P * P) := by simp only [Matrix.mul_assoc]
      _ = W * A := by rw [hP, Matrix.mul_one]
  · intro h
    calc A * (W * P) = A * W * P := by rw [Matrix.mul_assoc]
      _ = W * A * P := by rw [h]
      _ = W * (A * P) := by rw [Matrix.mul_assoc]
      _ = W * (P * A) := by rw [hA]
      _ = W * P * A := by rw [Matrix.mul_assoc]

/-- A diagonal matrix commutes with a matrix exactly when it takes equal values on the two variables of every nonzero
entry. -/
private theorem diagonal_commute_iff {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ) (M : Matrix n n ℂ) :
    Matrix.diagonal d * M = M * Matrix.diagonal d ↔ ∀ i j, M i j ≠ 0 → d i = d j := by
  constructor
  · intro h i j hij
    have e := congrFun (congrFun h i) j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at e
    exact mul_right_cancel₀ hij (e.trans (mul_comm (M i j) (d j)))
  · intro h
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hij : M i j = 0
    · rw [hij, mul_zero, zero_mul]
    · rw [h i j hij]
      exact mul_comm (d j) (M i j)

/-- The turn made by a tilt of the Higgs field: the rotation of the plane of the fifth and sixth variables with cosine
`c` and sine `s`, and the identity on the other four. The tilt is taken along the entry that joins the fifth variable,
the neutral member of the weak pair, to the sixth. -/
noncomputable def tiltTurn (c s : ℂ) : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun i j =>
  if i = j then (if i = 4 ∨ i = 5 then c else 1)
  else if i = 4 ∧ j = 5 then -s else if i = 5 ∧ j = 4 then s else 0

/-- The turn's entry from the fifth variable to the sixth is minus the sine. -/
private theorem tiltTurn_four_five (c s : ℂ) : tiltTurn c s 4 5 = -s := by
  rw [tiltTurn, Matrix.of_apply, ite_eq_right (by decide), ite_eq_left (by decide)]

/-- Off the diagonal, the turn has entries only between the fifth and the sixth variable. -/
private theorem tiltTurn_support {c s : ℂ} {i j : Fin 6} (hij : i ≠ j) (h : tiltTurn c s i j ≠ 0) :
    (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) := by
  rw [tiltTurn, Matrix.of_apply, ite_eq_right hij] at h
  by_cases h1 : i = 4 ∧ j = 5
  · exact Or.inl h1
  · by_cases h2 : i = 5 ∧ j = 4
    · exact Or.inr h2
    · rw [ite_eq_right h1, ite_eq_right h2] at h
      exact (h rfl).elim

/-- A mirror applied twice is the identity. -/
private theorem mirrorMat_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → Bool) :
    mirrorMat s * mirrorMat s = 1 := by
  rw [mirrorMat, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact mirrorSign_sq (s i)

/-- Two mirrors applied in turn make the mirror that reverses a variable when exactly one of them does. -/
private theorem mirrorMat_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → Bool) :
    mirrorMat a * mirrorMat b = mirrorMat fun i => a i != b i := by
  unfold mirrorMat
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mirrorSign_mul (a i) (b i)

/-- **Under a tilt a diagonal direction survives exactly when it agrees on the fifth and sixth variables.** Let the
tilt turn the plane of the fifth and sixth variables by an angle with cosine `c` and sine `s ≠ 0`, and move it into the
second mirror of the home, which becomes `tiltTurn c s * mirrorMat homeSecond`. A diagonal matrix, which the first
mirror and the untilted second mirror always keep, commutes with the tilted second mirror exactly when its fifth and
sixth entries are equal. So the tilt removes one of the diagonal directions and no more. The matrices kept by the
mirrors and the tilt together are these and the colour block: `tilt_keeps_fields`. -/
theorem tilt_keeps_iff {c s : ℂ} (hs : s ≠ 0) (d : Fin 6 → ℂ) :
    Matrix.diagonal d * (tiltTurn c s * mirrorMat homeSecond) =
        tiltTurn c s * mirrorMat homeSecond * Matrix.diagonal d ↔ d 4 = d 5 := by
  have hP : mirrorMat homeSecond * mirrorMat homeSecond = 1 := mirrorMat_mul_self homeSecond
  have hA : Matrix.diagonal d * mirrorMat homeSecond = mirrorMat homeSecond * Matrix.diagonal d :=
    diagonal_mul_comm d fun i => mirrorSign (homeSecond i)
  refine (tilt_into_mirror (tiltTurn c s) hP hA).trans
    ((diagonal_commute_iff d (tiltTurn c s)).trans ⟨fun h => ?_, fun h i j hij => ?_⟩)
  · refine h 4 5 ?_
    rw [tiltTurn_four_five]
    exact neg_ne_zero.mpr hs
  · rcases eq_or_ne i j with e | e
    · rw [e]
    · rcases tiltTurn_support e hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        exact h
      · rw [h1, h2]
        exact h.symm

/-- Weak isospin's third component on the six variables: `1/2` and `-1/2` on the weak pair. -/
noncomputable def homeIsospin : Fin 6 → ℂ := ![0, 0, 0, 1 / 2, -1 / 2, 0]

/-- Hypercharge on the six variables: `-1/3` on the colours, `1/2` on the weak pair, none on the sixth, which is one
sixth of the last entry of `sixWeights`. -/
noncomputable def homeHyper : Fin 6 → ℂ := ![-1 / 3, -1 / 3, -1 / 3, 1 / 2, 1 / 2, 0]

/-- **Of isospin and hypercharge, only the electric charge survives the tilt.** A combination `a` times weak isospin
plus `b` times hypercharge commutes with the tilted second mirror exactly when `a = b`: when it is a multiple of their
sum, the electric charge. This is the pattern of the Standard Model's Higgs mechanism; the tilt is taken along the
neutral member of the doublet, as is conventional. -/
theorem tilt_keeps_charge {c s : ℂ} (hs : s ≠ 0) (a b : ℂ) :
    Matrix.diagonal (fun i => a * homeIsospin i + b * homeHyper i) * (tiltTurn c s * mirrorMat homeSecond) =
        tiltTurn c s * mirrorMat homeSecond * Matrix.diagonal (fun i => a * homeIsospin i + b * homeHyper i) ↔
      a = b := by
  have e1 : homeIsospin 4 = -1 / 2 := rfl
  have e2 : homeIsospin 5 = 0 := rfl
  have e3 : homeHyper 4 = 1 / 2 := rfl
  have e4 : homeHyper 5 = 0 := rfl
  have key : a * homeIsospin 4 + b * homeHyper 4 = a * homeIsospin 5 + b * homeHyper 5 ↔ a = b := by
    rw [e1, e2, e3, e4]
    constructor
    · intro h
      linear_combination (-2 : ℂ) * h
    · intro h
      rw [h]
      ring
  exact (tilt_keeps_iff hs fun i => a * homeIsospin i + b * homeHyper i).trans key

/-- A number that two different signs multiply to the same result is zero. -/
private theorem mirrorSign_cancel :
    ∀ x y : Bool, x ≠ y → ∀ a : ℂ, a * mirrorSign y = mirrorSign x * a → a = 0
  | false, false, h, _, _ => absurd rfl h
  | false, true, _, a, e => by
    change a * (-1 : ℂ) = (1 : ℂ) * a at e
    linear_combination (-1 / 2 : ℂ) * e
  | true, false, _, a, e => by
    change a * (1 : ℂ) = (-1 : ℂ) * a at e
    linear_combination (1 / 2 : ℂ) * e
  | true, true, h, _, _ => absurd rfl h

/-- An entry of the tilted second mirror: the turn's entry times the second mirror's sign on the column. -/
private theorem tiltMirror_apply (c s : ℂ) (i j : Fin 6) :
    (tiltTurn c s * mirrorMat homeSecond) i j = tiltTurn c s i j * mirrorSign (homeSecond j) := by
  rw [mirrorMat, Matrix.mul_diagonal]

/-- Off the diagonal, the tilted second mirror has entries only between the fifth and the sixth variable. -/
private theorem tiltMirror_support {c s : ℂ} {i j : Fin 6} (hij : i ≠ j)
    (h : (tiltTurn c s * mirrorMat homeSecond) i j ≠ 0) : (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) := by
  rw [tiltMirror_apply] at h
  exact tiltTurn_support hij (left_ne_zero_of_mul h)

/-- The tilted second mirror's entry from the fifth variable to the sixth is the sine. -/
private theorem tiltMirror_four_five (c s : ℂ) : (tiltTurn c s * mirrorMat homeSecond) 4 5 = s := by
  have b : homeSecond 5 = true := by
    decide +kernel
  have e : mirrorSign (homeSecond 5) = -1 := congrArg mirrorSign b
  rw [tiltMirror_apply, tiltTurn_four_five, e]
  ring

/-- The tilted second mirror's entry from the sixth variable to the fifth is the sine. -/
private theorem tiltMirror_five_four (c s : ℂ) : (tiltTurn c s * mirrorMat homeSecond) 5 4 = s := by
  have b : homeSecond 4 = false := by
    decide +kernel
  have e : mirrorSign (homeSecond 4) = 1 := congrArg mirrorSign b
  have t : tiltTurn c s 5 4 = s := by
    rw [tiltTurn, Matrix.of_apply, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
  rw [tiltMirror_apply, t, e, mul_one]

/-- Away from the fifth and sixth variables, the tilted second mirror's diagonal entry is the second mirror's sign. -/
private theorem tiltMirror_diag (c s : ℂ) {i : Fin 6} (h4 : i ≠ 4) (h5 : i ≠ 5) :
    (tiltTurn c s * mirrorMat homeSecond) i i = mirrorSign (homeSecond i) := by
  have h : ¬(i = 4 ∨ i = 5) := fun e => e.elim h4 h5
  rw [tiltMirror_apply, tiltTurn, Matrix.of_apply, ite_eq_left (rfl : i = i), ite_eq_right h, one_mul]

/-- A column of a matrix times the tilted second mirror, away from the fifth and sixth variables: the column times one
diagonal entry of the mirror. -/
private theorem tilt_col_single (c s : ℂ) (A : Matrix (Fin 6) (Fin 6) ℂ) (i j : Fin 6) (h4 : j ≠ 4) (h5 : j ≠ 5) :
    (A * (tiltTurn c s * mirrorMat homeSecond)) i j = A i j * (tiltTurn c s * mirrorMat homeSecond) j j := by
  have h2 : ∀ k ≠ j, A i k * (tiltTurn c s * mirrorMat homeSecond) k j = 0 := fun k hk => by
    have h0 : (tiltTurn c s * mirrorMat homeSecond) k j = 0 := by
      by_contra h
      rcases tiltMirror_support hk h with ⟨-, e⟩ | ⟨-, e⟩
      · exact h5 e
      · exact h4 e
    rw [h0, mul_zero]
  rw [Matrix.mul_apply, Fintype.sum_eq_single j h2]

/-- A row of the tilted second mirror times a matrix, away from the fifth and sixth variables: one diagonal entry of
the mirror times the row. -/
private theorem tilt_row_single (c s : ℂ) (A : Matrix (Fin 6) (Fin 6) ℂ) (i j : Fin 6) (h4 : i ≠ 4) (h5 : i ≠ 5) :
    (tiltTurn c s * mirrorMat homeSecond * A) i j = (tiltTurn c s * mirrorMat homeSecond) i i * A i j := by
  have h2 : ∀ k ≠ i, (tiltTurn c s * mirrorMat homeSecond) i k * A k j = 0 := fun k hk => by
    have h0 : (tiltTurn c s * mirrorMat homeSecond) i k = 0 := by
      by_contra h
      rcases tiltMirror_support (Ne.symm hk) h with ⟨e, -⟩ | ⟨e, -⟩
      · exact h4 e
      · exact h5 e
    rw [h0, zero_mul]
  rw [Matrix.mul_apply, Fintype.sum_eq_single i h2]

/-- A column of a matrix times the tilted second mirror, at the fifth or the sixth variable: two terms. -/
private theorem tilt_col_pair (c s : ℂ) (A : Matrix (Fin 6) (Fin 6) ℂ) (i j : Fin 6) (hj : j = 4 ∨ j = 5) :
    (A * (tiltTurn c s * mirrorMat homeSecond)) i j =
      A i 4 * (tiltTurn c s * mirrorMat homeSecond) 4 j + A i 5 * (tiltTurn c s * mirrorMat homeSecond) 5 j := by
  have h2 : ∀ k : Fin 6, k ≠ 4 ∧ k ≠ 5 → A i k * (tiltTurn c s * mirrorMat homeSecond) k j = 0 := fun k hk => by
    have h0 : (tiltTurn c s * mirrorMat homeSecond) k j = 0 := by
      by_contra h
      have hkj : k ≠ j := fun e => hj.elim (fun e4 => hk.1 (e.trans e4)) fun e5 => hk.2 (e.trans e5)
      rcases tiltMirror_support hkj h with ⟨e, -⟩ | ⟨e, -⟩
      · exact hk.1 e
      · exact hk.2 e
    rw [h0, mul_zero]
  rw [Matrix.mul_apply, Fintype.sum_eq_add (4 : Fin 6) 5 (by decide) h2]

/-- A row of the tilted second mirror times a matrix, at the fifth or the sixth variable: two terms. -/
private theorem tilt_row_pair (c s : ℂ) (A : Matrix (Fin 6) (Fin 6) ℂ) (i j : Fin 6) (hi : i = 4 ∨ i = 5) :
    (tiltTurn c s * mirrorMat homeSecond * A) i j =
      (tiltTurn c s * mirrorMat homeSecond) i 4 * A 4 j + (tiltTurn c s * mirrorMat homeSecond) i 5 * A 5 j := by
  have h2 : ∀ k : Fin 6, k ≠ 4 ∧ k ≠ 5 → (tiltTurn c s * mirrorMat homeSecond) i k * A k j = 0 := fun k hk => by
    have h0 : (tiltTurn c s * mirrorMat homeSecond) i k = 0 := by
      by_contra h
      have hik : i ≠ k := fun e => hi.elim (fun e4 => hk.1 (e.symm.trans e4)) fun e5 => hk.2 (e.symm.trans e5)
      rcases tiltMirror_support hik h with ⟨-, e⟩ | ⟨-, e⟩
      · exact hk.2 e
      · exact hk.1 e
    rw [h0, zero_mul]
  rw [Matrix.mul_apply, Fintype.sum_eq_add (4 : Fin 6) 5 (by decide) h2]

/-- **What the mirrors and a tilt keep, in full.** Let the tilt turn the plane of the fifth and sixth variables by an
angle with cosine `c` and sine `s ≠ 0`. A matrix in six variables is kept by the first mirror and commutes with the
tilted second mirror exactly when its only entries off the diagonal lie in the colour block and its fifth and sixth
diagonal entries are equal. Against `higgs_home_fields`, the tilt removes the two entries that join the weak pair, the
charged weak forces, and one diagonal direction; it keeps the colour block and the diagonal directions of
`tilt_keeps_iff`, among them the electric charge of `tilt_keeps_charge`. No relation between `c` and `s` is used. That
the matrices so kept are the symmetry a tilt leaves is the rule quoted at `tilt_into_mirror`, not proved here. -/
theorem tilt_keeps_fields {c s : ℂ} (hs : s ≠ 0) (A : Matrix (Fin 6) (Fin 6) ℂ) :
    (mirrorMat homeFirst * A * mirrorMat homeFirst = A ∧
        A * (tiltTurn c s * mirrorMat homeSecond) = tiltTurn c s * mirrorMat homeSecond * A) ↔
      (∀ i j : Fin 6, i ≠ j → A i j ≠ 0 → i ∈ homeColour ∧ j ∈ homeColour) ∧ A 4 4 = A 5 5 := by
  have h45 : (tiltTurn c s * mirrorMat homeSecond) 4 5 = s := tiltMirror_four_five c s
  have h54 : (tiltTurn c s * mirrorMat homeSecond) 5 4 = s := tiltMirror_five_four c s
  constructor
  · rintro ⟨h1, h2⟩
    have hF : ∀ i : Fin 6, i ≠ 5 → homeFirst i ≠ homeFirst 5 := by
      decide +kernel
    have hD : ∀ i j : Fin 6, i ≠ j → i ≠ 4 → i ≠ 5 → j ≠ 4 → j ≠ 5 → homeSecond i = homeSecond j →
        i ∈ homeColour ∧ j ∈ homeColour := by
      decide +kernel
    have h0 : ∀ i j : Fin 6, homeFirst i ≠ homeFirst j → A i j = 0 := (mirror_fixes_iff homeFirst A).mp h1
    have hr : ∀ i : Fin 6, i ≠ 5 → A i 5 = 0 := fun i hi => h0 i 5 (hF i hi)
    have hc : ∀ j : Fin 6, j ≠ 5 → A 5 j = 0 := fun j hj => h0 5 j (Ne.symm (hF j hj))
    have hE : ∀ i j : Fin 6, (A * (tiltTurn c s * mirrorMat homeSecond)) i j =
        (tiltTurn c s * mirrorMat homeSecond * A) i j := fun i j => congrFun (congrFun h2 i) j
    refine ⟨fun i j hij hA => ?_, ?_⟩
    · by_cases hj5 : j = 5
      · rw [hj5] at hij hA
        exact absurd (hr i hij) hA
      by_cases hi5 : i = 5
      · rw [hi5] at hA
        exact absurd (hc j hj5) hA
      by_cases hj4 : j = 4
      · rw [hj4] at hij hA
        have e := hE i 5
        rw [tilt_col_pair c s A i 5 (Or.inr rfl), tilt_row_single c s A i 5 hij hi5, hr i hi5, h45] at e
        have z : A i 4 * s = 0 := by linear_combination e
        exact absurd ((mul_eq_zero.mp z).resolve_right hs) hA
      by_cases hi4 : i = 4
      · rw [hi4] at hA
        have e := hE 5 j
        rw [tilt_col_single c s A 5 j hj4 hj5, tilt_row_pair c s A 5 j (Or.inr rfl), hc j hj5, h54] at e
        have z : s * A 4 j = 0 := by linear_combination (-1 : ℂ) * e
        exact absurd ((mul_eq_zero.mp z).resolve_left hs) hA
      have e := hE i j
      rw [tilt_col_single c s A i j hj4 hj5, tilt_row_single c s A i j hi4 hi5, tiltMirror_diag c s hi4 hi5,
        tiltMirror_diag c s hj4 hj5] at e
      by_cases hb : homeSecond i = homeSecond j
      · exact hD i j hij hi4 hi5 hj4 hj5 hb
      · exact absurd (mirrorSign_cancel (homeSecond i) (homeSecond j) hb (A i j) e) hA
    · have e := hE 4 5
      rw [tilt_col_pair c s A 4 5 (Or.inr rfl), tilt_row_pair c s A 4 5 (Or.inl rfl), hr 4 (by decide), h45] at e
      have z : s * A 4 4 = s * A 5 5 := by linear_combination e
      exact mul_left_cancel₀ hs z
  · rintro ⟨hS, h44⟩
    have hG : ∀ i j : Fin 6, i ∈ homeColour → j ∈ homeColour →
        homeFirst i = homeFirst j ∧ homeSecond i = homeSecond j := by
      decide +kernel
    have h4C : (4 : Fin 6) ∉ homeColour := by
      decide +kernel
    have h5C : (5 : Fin 6) ∉ homeColour := by
      decide +kernel
    have r4 : ∀ i : Fin 6, i ≠ 4 → A i 4 = 0 := fun i hi => by
      by_contra h
      exact h4C (hS i 4 hi h).2
    have r5 : ∀ i : Fin 6, i ≠ 5 → A i 5 = 0 := fun i hi => by
      by_contra h
      exact h5C (hS i 5 hi h).2
    have c4 : ∀ j : Fin 6, j ≠ 4 → A 4 j = 0 := fun j hj => by
      by_contra h
      exact h4C (hS 4 j (Ne.symm hj) h).1
    have c5 : ∀ j : Fin 6, j ≠ 5 → A 5 j = 0 := fun j hj => by
      by_contra h
      exact h5C (hS 5 j (Ne.symm hj) h).1
    refine ⟨(mirror_fixes_iff homeFirst A).mpr fun i j hne => ?_, ?_⟩
    · by_contra hA
      have hij : i ≠ j := fun e => hne (congrArg homeFirst e)
      exact hne (hG i j (hS i j hij hA).1 (hS i j hij hA).2).1
    · ext i j
      by_cases hi4 : i = 4
      · subst hi4
        by_cases hj4 : j = 4
        · subst hj4
          rw [tilt_col_pair c s A 4 4 (Or.inl rfl), tilt_row_pair c s A 4 4 (Or.inl rfl), r5 4 (by decide),
            c5 4 (by decide)]
          ring
        by_cases hj5 : j = 5
        · subst hj5
          rw [tilt_col_pair c s A 4 5 (Or.inr rfl), tilt_row_pair c s A 4 5 (Or.inl rfl), r5 4 (by decide), h44]
          ring
        rw [tilt_col_single c s A 4 j hj4 hj5, tilt_row_pair c s A 4 j (Or.inl rfl), c4 j hj4, c5 j hj5]
        ring
      by_cases hi5 : i = 5
      · subst hi5
        by_cases hj4 : j = 4
        · subst hj4
          rw [tilt_col_pair c s A 5 4 (Or.inl rfl), tilt_row_pair c s A 5 4 (Or.inr rfl), c5 4 (by decide), h44]
          ring
        by_cases hj5 : j = 5
        · subst hj5
          rw [tilt_col_pair c s A 5 5 (Or.inr rfl), tilt_row_pair c s A 5 5 (Or.inr rfl), c5 4 (by decide),
            r5 4 (by decide)]
          ring
        rw [tilt_col_single c s A 5 j hj4 hj5, tilt_row_pair c s A 5 j (Or.inr rfl), c5 j hj5, c4 j hj4]
        ring
      by_cases hj4 : j = 4
      · subst hj4
        rw [tilt_col_pair c s A i 4 (Or.inl rfl), tilt_row_single c s A i 4 hi4 hi5, r4 i hi4, r5 i hi5]
        ring
      by_cases hj5 : j = 5
      · subst hj5
        rw [tilt_col_pair c s A i 5 (Or.inr rfl), tilt_row_single c s A i 5 hi4 hi5, r4 i hi4, r5 i hi5]
        ring
      rw [tilt_col_single c s A i j hj4 hj5, tilt_row_single c s A i j hi4 hi5, tiltMirror_diag c s hi4 hi5,
        tiltMirror_diag c s hj4 hj5]
      by_cases hA : A i j = 0
      · rw [hA, zero_mul, mul_zero]
      · have hb : homeSecond i = homeSecond j := by
          by_cases hij : i = j
          · rw [hij]
          · exact (hG i j (hS i j hij hA).1 (hS i j hij hA).2).2
        rw [hb]
        exact mul_comm _ _

/-- With no tilt the turn is the identity. -/
private theorem tiltTurn_one : tiltTurn 1 0 = 1 := by
  ext i j
  rw [tiltTurn, Matrix.of_apply]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_self, h, Matrix.one_apply_eq]
  · rw [ite_eq_right h, Matrix.one_apply_ne h]
    by_cases h1 : i = 4 ∧ j = 5
    · rw [ite_eq_left h1, neg_zero]
    · rw [ite_eq_right h1, ite_self]

/-- At full tilt, a half turn, the turn is itself a mirror: it reverses the fifth and the sixth variable. -/
private theorem tiltTurn_half : tiltTurn (-1) 0 = mirrorMat homeFlip := by
  have hT : ∀ i : Fin 6, i = 4 ∨ i = 5 → homeFlip i = true := by
    decide +kernel
  have hN : ∀ i : Fin 6, ¬(i = 4 ∨ i = 5) → homeFlip i = false := by
    decide +kernel
  ext i j
  rw [tiltTurn, Matrix.of_apply, mirrorMat, Matrix.diagonal_apply]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h]
    by_cases h4 : i = 4 ∨ i = 5
    · have e : mirrorSign (homeFlip i) = -1 := congrArg mirrorSign (hT i h4)
      rw [ite_eq_left h4, e]
    · have e : mirrorSign (homeFlip i) = 1 := congrArg mirrorSign (hN i h4)
      rw [ite_eq_right h4, e]
  · rw [ite_eq_right h, ite_eq_right h]
    by_cases h1 : i = 4 ∧ j = 5
    · rw [ite_eq_left h1, neg_zero]
    · rw [ite_eq_right h1, ite_self]

/-- **The two ends of the tilt.** With no tilt the second mirror is unchanged. At full tilt, a half turn of the plane of
the fifth and sixth variables, it becomes the mirror `diag(−, −, −, +, −, +)`, which reverses the fifth variable in
place of the sixth. -/
theorem tilt_ends :
    tiltTurn 1 0 * mirrorMat homeSecond = mirrorMat homeSecond ∧
      tiltTurn (-1) 0 * mirrorMat homeSecond = mirrorMat homeTurned := by
  have h2 : ∀ i : Fin 6, (homeFlip i != homeSecond i) = homeTurned i := by
    decide +kernel
  have h3 : (fun i : Fin 6 => homeFlip i != homeSecond i) = homeTurned := funext h2
  constructor
  · rw [tiltTurn_one, Matrix.one_mul]
  · rw [tiltTurn_half, mirrorMat_mul]
    exact congrArg (fun m : Fin 6 → Bool => mirrorMat m) h3

/-- **At full tilt the forces are those of four variables.** With the second mirror of `tilt_ends` at full tilt, the
entries kept as forces are exactly the 12 between the three colours and the fifth variable: the forces of a block of
four variables, not the Standard Model's. Haba, Hosotani, Kawamura and Yamashita (arXiv:hep-ph/0401183) compute that
with the force fields alone the tilt settles at this end, and add further fields to hold it small. -/
theorem higgs_home_full_tilt :
    (∀ i j : Fin 6, KeptForce homeFirst homeTurned i j ↔
        i ≠ j ∧ i ∈ ({0, 1, 2, 4} : Finset (Fin 6)) ∧ j ∈ ({0, 1, 2, 4} : Finset (Fin 6))) ∧
      ((Finset.univ : Finset (Fin 6 × Fin 6)).filter fun x => KeptForce homeFirst homeTurned x.1 x.2).card = 12 := by
  decide +kernel

end HiggsHome

/-! ### The hill: the cell of a grid as one of its steps leans

A grid here is the set of whole-number combinations of finitely many vectors, its steps, and its cell is the volume
of the box that the steps span (`GramVolume.vol`, the library's `√det` of the table of overlaps). Add one new step `w`
to steps `u`. The shadow of `w` is its part in the space spanned by `u`, its height is the length of the rest, which
is at right angles to that space, and its lean is the angle between `w` and that rest. This section records how the
cell depends on the new step while the step keeps its length. All of it is textbook Euclidean geometry (base times
height, Pythagoras, the inequalities of Hadamard and Fischer), built on the library's projection formula
`GramVolume.vol_sumElim` and its Fischer inequality `GramVolume.vol_sumElim_le`.

* `hill_base_height`, `hill_dome`: the new cell is the old cell times the height, and its square is the square of the
  old cell times `‖w‖²` minus the squared length of the shadow.
* `hill_top`, `hill_top_iff`: the new cell is at most the old cell times `‖w‖`, and for independent `u` it is equal
  to it exactly when `w` is at right angles to the old steps, the top of the hill.
* `hill_height_only`, `hill_mirror`, `hill_cos`: the cell depends on the new step only through its height, so
  reversing the shadow leaves it unchanged, and a step of length `|m|` that leans by the angle `θ` gives the old cell
  times `|m cos θ|`.
* `hill_free_lean`, `hill_first_touch`: let the new step have length `m` and a shadow at most half as long, a lean of
  at most 30 degrees. Added to a vector of the old space that is zero or at least as long as `m`, no whole multiple
  of the step gives a nonzero vector shorter than `m`. If the shadow is `t` times a vector `x` of the old space of
  length `m`, the step minus `x` has squared length `2(1 − t)m²`, which is `m²` at `t = 1/2`.
* `hill_summit`, `hill_summit_cube`: `n` steps of length `m` span a cell of at most `mⁿ`, and steps at right angles
  to one another span exactly that.
* `hill_standard_model`, `hill_standard_model_cell`: for two steps of squared length `2` with overlap `−1`, a
  hexagon's pair, and a third step of squared length `2` with overlaps `a` and `b` with them, the square of the cell
  is `6 − 2(a² + ab + b²)`: at most `6`, equal to `6` only for `a = b = 0`, and `4` at `(a, b) = (−1, 0)`. The table
  at `a = b = 0` is that of the root lattices `A₂` and `A₁`, of the colour force and the weak force, side by side,
  and the table at `(−1, 0)` is that of the root lattice `A₃` (textbook).

The last statements add a fourth step to the three of `hill_standard_model` at the top of their hill: a hexagon's
pair and a third step at right angles to both, all of squared length `2`. The fourth step has squared length `2` and
overlaps `a` and `b` with the pair and `c` with the third step.

* `hill_fourth_step`, `hill_fourth_step_top`: the square of the cell of the four steps is
  `12 − 4(a² + ab + b²) − 3c²`, at most `12` and `12` only at `a = b = c = 0`. The shadow of the fourth step is
  `(2a + b)/3` and `(a + 2b)/3` times the steps of the pair plus `c/2` times the third step, and the square of its
  height is the square of the cell divided by `6`.
* `hill_fourth_step_free`: every whole-number combination of the four steps whose coefficients are not all zero has
  squared length at least `2` exactly when `|a| ≤ 1`, `|b| ≤ 1`, `|a + b| ≤ 1` and `|c| ≤ 1`, a prism over a
  hexagon.
* `hill_fourth_step_floor`, `hill_fourth_step_landing`: on that prism the square of the cell is at least `5`, and it
  is `5` exactly at the twelve corners: `(a, b)` one of `(1, 0)`, `(0, 1)`, `(−1, 1)`, `(−1, 0)`, `(0, −1)`,
  `(1, −1)`, and `c = ±1`.
* `hill_fourth_step_hypercharge`, `hill_fourth_step_six`: in five whole-number coordinates the steps
  `(1, −1, 0, 0, 0)`, `(0, 1, −1, 0, 0)`, `(0, 0, 0, 1, −1)` and `(0, 0, 1, −1, 0)` sit at the corner
  `(a, b, c) = (0, −1, −1)`. Their table of overlaps is that of the root lattice `A₄`, of the group `SU(5)`
  (textbook). Six times the part of the fourth step at right angles to the other three is `(2, 2, 2, −3, −3)`, minus
  the charges `6Y` of `fiveWeights`, and a whole multiple of that part is a whole-number combination of the four
  steps exactly when the multiple is divisible by `6`.

Nothing here says that a grid moves, by which rule, or in which direction. That an energy grows with the cell, the
rule of motion and any link with the cosmological constant are not formalised. The five coordinates are put in by
hand, the twelve corners and the six copies count places and copies of a vector and not families of particles, and
the statements were written after the answer was known. -/

section Hill

/-- The cell of a single step is its length. -/
private theorem hill_vol_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : Fin 1 → E) :
    GramVolume.vol v = ‖v 0‖ := by
  rw [GramVolume.vol, Matrix.det_unique, Matrix.gram, Matrix.of_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]
  rfl

/-- Pythagoras for a vector, its part in a subspace and the rest. -/
private theorem hill_split {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (w : E) :
    ‖w‖ ^ 2 = ‖K.starProjection w‖ ^ 2 + ‖Kᗮ.starProjection w‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real
    (Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem K w)
      (Submodule.starProjection_apply_mem Kᗮ w))
  rw [Submodule.starProjection_add_starProjection_orthogonal] at h
  linear_combination h

/-- The squared length of a multiple of a vector. -/
private theorem hill_norm_smul_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : ℝ) (v : E) :
    ‖c • v‖ * ‖c • v‖ = c ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs]
  linear_combination ‖v‖ ^ 2 * abs_mul_abs_self c

/-- **Base times height.** Add one step `w` to a finite family of steps `u`. The cell of the larger family is the
cell of `u` times the height of `w`: the length of the part of `w` at right angles to the space spanned by `u`. This
is the library's projection formula `GramVolume.vol_sumElim` for a single new step. -/
theorem hill_base_height {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → E) (w : E) :
    GramVolume.vol (Sum.elim u fun _ : Fin 1 => w) =
      GramVolume.vol u * ‖(Submodule.span ℝ (Set.range u))ᗮ.starProjection w‖ := by
  have h := GramVolume.vol_sumElim u fun _ : Fin 1 => w
  rw [hill_vol_one] at h
  exact h

/-- **The dome.** The square of the new cell is the square of the old cell times `‖w‖²` minus the squared length of
the shadow of `w`, its part in the space spanned by the old steps. -/
theorem hill_dome {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → E) (w : E) :
    GramVolume.vol (Sum.elim u fun _ : Fin 1 => w) ^ 2 =
      GramVolume.vol u ^ 2 * (‖w‖ ^ 2 - ‖(Submodule.span ℝ (Set.range u)).starProjection w‖ ^ 2) := by
  rw [hill_base_height, mul_pow]
  linear_combination (-(GramVolume.vol u ^ 2)) * hill_split (Submodule.span ℝ (Set.range u)) w

/-- **The top bounds the cell.** The new cell is at most the old cell times the length of the new step. -/
theorem hill_top {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → E) (w : E) :
    GramVolume.vol (Sum.elim u fun _ : Fin 1 => w) ≤ GramVolume.vol u * ‖w‖ := by
  rw [hill_base_height]
  exact mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le _ w) (GramVolume.vol_nonneg u)

/-- **The top is the step at right angles.** For independent steps `u`, the new cell is the old cell times the
length of the new step exactly when the new step is at right angles to the space spanned by `u`. -/
theorem hill_top_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → E) (hu : LinearIndependent ℝ u) (w : E) :
    GramVolume.vol (Sum.elim u fun _ : Fin 1 => w) = GramVolume.vol u * ‖w‖ ↔
      w ∈ (Submodule.span ℝ (Set.range u))ᗮ := by
  have hpos : 0 < GramVolume.vol u := GramVolume.vol_pos_iff.2 hu
  rw [hill_base_height]
  constructor
  · intro h
    have h1 := mul_left_cancel₀ hpos.ne' h
    have h2 := hill_split (Submodule.span ℝ (Set.range u)) w
    have h3 : ‖(Submodule.span ℝ (Set.range u)).starProjection w‖ ^ 2 = 0 := by
      rw [h1] at h2
      linarith
    exact (Submodule.starProjection_apply_eq_zero_iff _).1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))
  · intro h
    rw [Submodule.starProjection_eq_self_iff.2 h]

/-- **Only the height counts.** If the new step is `p + q`, with `p` in the space spanned by the old steps and `q`
at right angles to it, the new cell is the old cell times the length of `q`, whatever `p` is. -/
theorem hill_height_only {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → E) {p q : E} (hp : p ∈ Submodule.span ℝ (Set.range u))
    (hq : q ∈ (Submodule.span ℝ (Set.range u))ᗮ) :
    GramVolume.vol (Sum.elim u fun _ : Fin 1 => p + q) = GramVolume.vol u * ‖q‖ := by
  rw [hill_base_height, map_add, Submodule.starProjection_orthogonal_apply_eq_zero hp, zero_add,
    Submodule.starProjection_eq_self_iff.2 hq]

/-- **The two sides of the hill are mirror images.** Reversing the shadow `p` of the new step `p + q` leaves the
cell unchanged. -/
theorem hill_mirror {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → E) {p q : E} (hp : p ∈ Submodule.span ℝ (Set.range u))
    (hq : q ∈ (Submodule.span ℝ (Set.range u))ᗮ) :
    GramVolume.vol (Sum.elim u fun _ : Fin 1 => -p + q) = GramVolume.vol (Sum.elim u fun _ : Fin 1 => p + q) := by
  rw [hill_height_only u (neg_mem hp) hq, hill_height_only u hp hq]

/-- **The cell as the step leans.** Let `e` be a unit vector in the space spanned by the old steps and `f` a unit
vector at right angles to it. For every angle `θ` the step `m sin θ · e + m cos θ · f` has squared length `m²`, and
the new cell is the old cell times `|m cos θ|`. -/
theorem hill_cos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → E) {e f : E} (he : e ∈ Submodule.span ℝ (Set.range u))
    (hf : f ∈ (Submodule.span ℝ (Set.range u))ᗮ) (he1 : ‖e‖ = 1) (hf1 : ‖f‖ = 1) (m θ : ℝ) :
    ‖(m * Real.sin θ) • e + (m * Real.cos θ) • f‖ ^ 2 = m ^ 2 ∧
      GramVolume.vol (Sum.elim u fun _ : Fin 1 => (m * Real.sin θ) • e + (m * Real.cos θ) • f) =
        GramVolume.vol u * |m * Real.cos θ| := by
  have h1 : (m * Real.sin θ) • e ∈ Submodule.span ℝ (Set.range u) := Submodule.smul_mem _ _ he
  have h2 : (m * Real.cos θ) • f ∈ (Submodule.span ℝ (Set.range u))ᗮ := Submodule.smul_mem _ _ hf
  refine ⟨?_, ?_⟩
  · have h3 := norm_add_sq_eq_norm_sq_add_norm_sq_real (Submodule.inner_right_of_mem_orthogonal h1 h2)
    have n1 := hill_norm_smul_sq (m * Real.sin θ) e
    have n2 := hill_norm_smul_sq (m * Real.cos θ) f
    rw [he1] at n1
    rw [hf1] at n2
    linear_combination h3 + n1 + n2 + m ^ 2 * Real.sin_sq_add_cos_sq θ
  · rw [hill_height_only u h1 h2, norm_smul, hf1, mul_one, Real.norm_eq_abs]

/-- **A lean of up to 30 degrees brings no shorter vector.** Let `K` be a subspace, `p` a vector of `K` and `q` a
vector at right angles to `K` with `‖p‖² + ‖q‖² = m²` and `4‖p‖² ≤ m²`: the step `p + q` has length `|m|` and its
shadow `p` is at most half as long. Let `x` be a vector of `K` that is zero or of length at least `|m|`. Then for
every whole number `k`, unless `k = 0` and `x = 0`, the vector `k(p + q) + x` has length at least `|m|`. -/
theorem hill_free_lean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : Submodule ℝ E)
    {p q x : E} (hp : p ∈ K) (hq : q ∈ Kᗮ) (hx : x ∈ K) (m : ℝ) (k : ℤ)
    (htouch : ‖p‖ ^ 2 + ‖q‖ ^ 2 = m ^ 2) (hlean : 4 * ‖p‖ ^ 2 ≤ m ^ 2)
    (hold : x ≠ 0 → m ^ 2 ≤ ‖x‖ ^ 2) (hne : k ≠ 0 ∨ x ≠ 0) :
    m ^ 2 ≤ ‖(k : ℝ) • (p + q) + x‖ ^ 2 := by
  rcases eq_or_ne k 0 with hk | hk
  · rw [hk, Int.cast_zero, zero_smul, zero_add]
    exact hold (hne.resolve_left fun h => h hk)
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have h : (1 : ℤ) ≤ k ^ 2 := by
        rcases lt_trichotomy k 0 with h | h | h
        · nlinarith [mul_self_nonneg (k + 1)]
        · exact absurd h hk
        · nlinarith [mul_self_nonneg (k - 1)]
      exact_mod_cast h
    have t3 : m ^ 2 ≤ (k : ℝ) ^ 2 * m ^ 2 := le_mul_of_one_le_left (sq_nonneg m) hk1
    rcases eq_or_ne x 0 with hx0 | hx0
    · have hpq := norm_add_sq_eq_norm_sq_add_norm_sq_real (Submodule.inner_right_of_mem_orthogonal hp hq)
      have nk := hill_norm_smul_sq (k : ℝ) (p + q)
      have e : ‖(k : ℝ) • (p + q) + x‖ ^ 2 = (k : ℝ) ^ 2 * m ^ 2 := by
        rw [hx0, add_zero]
        linear_combination nk + (k : ℝ) ^ 2 * hpq + (k : ℝ) ^ 2 * htouch
      exact t3.trans_eq e.symm
    · have hX := hold hx0
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_real (Submodule.inner_right_of_mem_orthogonal
        (K.add_mem (K.smul_mem (k : ℝ) hp) hx) (Kᗮ.smul_mem (k : ℝ) hq))
      have hpar := parallelogram_law_with_norm ℝ ((k : ℝ) • p + x) ((k : ℝ) • p)
      rw [add_sub_cancel_left] at hpar
      have np := hill_norm_smul_sq (k : ℝ) p
      have nq := hill_norm_smul_sq (k : ℝ) q
      have hsplit : (k : ℝ) • (p + q) + x = (k : ℝ) • p + x + (k : ℝ) • q := by
        rw [smul_add]
        abel
      have e1 : ‖(k : ℝ) • (p + q) + x‖ ^ 2 = ‖(k : ℝ) • p + x‖ ^ 2 + (k : ℝ) ^ 2 * ‖q‖ ^ 2 := by
        rw [hsplit]
        linear_combination hpyth + nq
      have e2 : ‖(k : ℝ) • p + x + (k : ℝ) • p‖ ^ 2 + ‖x‖ ^ 2 =
          2 * ‖(k : ℝ) • p + x‖ ^ 2 + 2 * ((k : ℝ) ^ 2 * ‖p‖ ^ 2) := by
        linear_combination hpar + 2 * np
      have t1 : (k : ℝ) ^ 2 * ‖p‖ ^ 2 + (k : ℝ) ^ 2 * ‖q‖ ^ 2 = (k : ℝ) ^ 2 * m ^ 2 := by
        linear_combination (k : ℝ) ^ 2 * htouch
      have t2 : (k : ℝ) ^ 2 * (4 * ‖p‖ ^ 2) ≤ (k : ℝ) ^ 2 * m ^ 2 :=
        mul_le_mul_of_nonneg_left hlean (sq_nonneg _)
      linarith [sq_nonneg ‖(k : ℝ) • p + x + (k : ℝ) • p‖, e1, e2, t1, t2, t3, hX]

/-- **Where the free lean ends.** Let `x` be a vector of the subspace `K` with `‖x‖² = m²`, and let the step
`t·x + q`, with `q` at right angles to `K`, have squared length `m²` as well. Then the step minus `x` has squared
length `2(1 − t)m²`, which is `m²` at `t = 1/2`. -/
theorem hill_first_touch {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : Submodule ℝ E)
    {x q : E} (hx : x ∈ K) (hq : q ∈ Kᗮ) (m t : ℝ) (hxm : ‖x‖ ^ 2 = m ^ 2)
    (htouch : ‖t • x + q‖ ^ 2 = m ^ 2) : ‖t • x + q - x‖ ^ 2 = 2 * (1 - t) * m ^ 2 := by
  have e : t • x + q - x = (t - 1) • x + q := by
    rw [sub_smul, one_smul]
    abel
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_real
    (Submodule.inner_right_of_mem_orthogonal (K.smul_mem t hx) hq)
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_real
    (Submodule.inner_right_of_mem_orthogonal (K.smul_mem (t - 1) hx) hq)
  have n1 := hill_norm_smul_sq t x
  have n2 := hill_norm_smul_sq (t - 1) x
  rw [e]
  linear_combination h2 + n2 - h1 - n1 + htouch + (1 - 2 * t) * hxm

/-- **The summit bound.** In a finite-dimensional space, `n` steps of length `m` span a cell of at most `mⁿ`
(Hadamard's inequality for steps of one length), by induction from the library's Fischer inequality
`GramVolume.vol_sumElim_le`. -/
theorem hill_summit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (v : Fin n → E) (m : ℝ) (hv : ∀ i, ‖v i‖ = m) : GramVolume.vol v ≤ m ^ n := by
  revert v
  induction n with
  | zero =>
    intro v _
    exact ((GramVolume.vol_of_isEmpty v).trans (pow_zero m).symm).le
  | succ n ih =>
    intro v hv
    have hm : 0 ≤ m := (norm_nonneg (v 0)).trans_eq (hv 0)
    have hc : v ∘ (finSumFinEquiv (m := n) (n := 1)) =
        Sum.elim (fun i : Fin n => v (Fin.castAdd 1 i)) fun j : Fin 1 => v (Fin.natAdd n j) := by
      funext x
      cases x <;> rfl
    have h1 : GramVolume.vol v = GramVolume.vol (Sum.elim (fun i : Fin n => v (Fin.castAdd 1 i))
        fun j : Fin 1 => v (Fin.natAdd n j)) :=
      (GramVolume.vol_comp_equiv v (finSumFinEquiv (m := n) (n := 1))).symm.trans
        (congrArg (fun f : Fin n ⊕ Fin 1 → E => GramVolume.vol f) hc)
    have h2 := GramVolume.vol_sumElim_le (fun i : Fin n => v (Fin.castAdd 1 i))
      fun j : Fin 1 => v (Fin.natAdd n j)
    have h3 := ih (fun i : Fin n => v (Fin.castAdd 1 i)) fun i => hv _
    have h4 : GramVolume.vol (fun j : Fin 1 => v (Fin.natAdd n j)) = m :=
      (hill_vol_one fun j : Fin 1 => v (Fin.natAdd n j)).trans (hv _)
    calc GramVolume.vol v = GramVolume.vol (Sum.elim (fun i : Fin n => v (Fin.castAdd 1 i))
          fun j : Fin 1 => v (Fin.natAdd n j)) := h1
      _ ≤ GramVolume.vol (fun i : Fin n => v (Fin.castAdd 1 i)) *
          GramVolume.vol (fun j : Fin 1 => v (Fin.natAdd n j)) := h2
      _ = GramVolume.vol (fun i : Fin n => v (Fin.castAdd 1 i)) * m := by rw [h4]
      _ ≤ m ^ n * m := mul_le_mul_of_nonneg_right h3 hm
      _ = m ^ (n + 1) := by ring

/-- **The summit is reached by steps at right angles.** `n` steps of length `m` that are at right angles to one
another span a cell of exactly `mⁿ`. -/
theorem hill_summit_cube {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (v : Fin n → E)
    (m : ℝ) (hm : 0 ≤ m) (hv : ∀ i, ‖v i‖ = m) (hperp : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = 0) :
    GramVolume.vol v = m ^ n := by
  have hg : Matrix.gram ℝ v = Matrix.diagonal fun _ => m ^ 2 := by
    ext i j
    rw [Matrix.gram, Matrix.of_apply]
    by_cases h : i = j
    · subst h
      rw [Matrix.diagonal_apply_eq, real_inner_self_eq_norm_sq, hv]
    · rw [Matrix.diagonal_apply_ne _ h]
      exact hperp i j h
  have e : (m ^ 2) ^ n = (m ^ n) ^ 2 := by ring
  rw [GramVolume.vol, hg, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, e]
  exact Real.sqrt_sq (pow_nonneg hm n)

/-- The table of overlaps of three steps of squared length `2`: the first two with overlap `−1`, a hexagon's pair,
and a third with overlaps `a` and `b` with them. -/
noncomputable def hexStep (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2, -1, a], ![-1, 2, b], ![a, b, 2]]

/-- **The hill over a hexagon and one more step.** The determinant of the table `hexStep a b` is
`6 − 2(a² + ab + b²)`. It is at most `6`, it is `6` only for `a = b = 0`, the third step at right angles to the
first two, and it is `4` at `(a, b) = (−1, 0)`. The table at `a = b = 0` is that of the root lattices `A₂` and `A₁`,
of the colour force and the weak force, side by side, and the table at `(−1, 0)` is that of the root lattice `A₃`
(textbook). -/
theorem hill_standard_model (a b : ℝ) :
    (hexStep a b).det = 6 - 2 * (a ^ 2 + a * b + b ^ 2) ∧ (hexStep a b).det ≤ 6 ∧
      ((hexStep a b).det = 6 ↔ a = 0 ∧ b = 0) ∧ (hexStep (-1) 0).det = 4 := by
  have hd : ∀ x y : ℝ, (hexStep x y).det = 6 - 2 * (x ^ 2 + x * y + y ^ 2) := by
    intro x y
    simp only [hexStep, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  refine ⟨hd a b, ?_, ?_, ?_⟩
  · rw [hd]
    nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
  · rw [hd]
    constructor
    · intro h
      have hb : b = 0 :=
        mul_self_eq_zero.mp (le_antisymm (by nlinarith [sq_nonneg (2 * a + b)]) (mul_self_nonneg b))
      have ha : a = 0 :=
        mul_self_eq_zero.mp (le_antisymm (by nlinarith [sq_nonneg (a + 2 * b)]) (mul_self_nonneg a))
      exact ⟨ha, hb⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
  · rw [hd]
    norm_num

/-- **The cell over a hexagon and one more step.** Three vectors whose table of overlaps is `hexStep a b` span a
cell whose square is `6 − 2(a² + ab + b²)`. -/
theorem hill_standard_model_cell {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : Fin 3 → E)
    (a b : ℝ) (hv : Matrix.gram ℝ v = hexStep a b) :
    GramVolume.vol v ^ 2 = 6 - 2 * (a ^ 2 + a * b + b ^ 2) := by
  rw [GramVolume.vol_sq, hv, (hill_standard_model a b).1]

/-- The square of a number between `−1` and `1` is at most `1`. -/
private theorem hill_sq_le_one {x : ℝ} (h : |x| ≤ 1) : x ^ 2 ≤ 1 := by
  have h1 : 0 ≤ 1 + x := by linarith [(abs_le.1 h).1]
  have h2 : 0 ≤ 1 - x := by linarith [(abs_le.1 h).2]
  nlinarith [mul_nonneg h1 h2]

/-- On the hexagon `|a| ≤ 1`, `|b| ≤ 1`, `|a + b| ≤ 1` the value `a² + ab + b²` is at most `1`, and it is `1` only
at the six corners. -/
private theorem hill_hexagon (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hab : |a + b| ≤ 1) :
    a ^ 2 + a * b + b ^ 2 ≤ 1 ∧
      (a ^ 2 + a * b + b ^ 2 = 1 →
        (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = -1 ∧ b = 1) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = -1) ∨
          (a = 1 ∧ b = -1)) := by
  have a1 : 0 ≤ 1 + a := by linarith [(abs_le.1 ha).1]
  have a2 : 0 ≤ 1 - a := by linarith [(abs_le.1 ha).2]
  have b1 : 0 ≤ 1 + b := by linarith [(abs_le.1 hb).1]
  have b2 : 0 ≤ 1 - b := by linarith [(abs_le.1 hb).2]
  have s1 : 0 ≤ 1 + (a + b) := by linarith [(abs_le.1 hab).1]
  have s2 : 0 ≤ 1 - (a + b) := by linarith [(abs_le.1 hab).2]
  have hP : 0 ≤ (1 + a) * (1 + b) * (1 - (a + b)) := mul_nonneg (mul_nonneg a1 b1) s2
  have hQ : 0 ≤ (1 - a) * (1 - b) * (1 + (a + b)) := mul_nonneg (mul_nonneg a2 b2) s1
  have hid : 2 * (1 - (a ^ 2 + a * b + b ^ 2)) =
      (1 + a) * (1 + b) * (1 - (a + b)) + (1 - a) * (1 - b) * (1 + (a + b)) := by ring
  refine ⟨by linarith [hP, hQ, hid], fun h => ?_⟩
  have hP0 : (1 + a) * (1 + b) * (1 - (a + b)) = 0 := by linarith [hP, hQ, hid, h]
  have hQ0 : (1 - a) * (1 - b) * (1 + (a + b)) = 0 := by linarith [hP, hQ, hid, h]
  have hP' : 1 + a = 0 ∨ 1 + b = 0 ∨ 1 - (a + b) = 0 := by
    rcases mul_eq_zero.1 hP0 with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h1)
  have hQ' : 1 - a = 0 ∨ 1 - b = 0 ∨ 1 + (a + b) = 0 := by
    rcases mul_eq_zero.1 hQ0 with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h1)
  rcases hP' with p | p | p <;> rcases hQ' with q | q | q
  · exfalso
    linarith [p, q]
  · exact Or.inr (Or.inr (Or.inl ⟨by linarith [p], by linarith [q]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith [p], by linarith [p, q]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith [q], by linarith [p]⟩))))
  · exfalso
    linarith [p, q]
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith [p, q], by linarith [p]⟩))))
  · exact Or.inl ⟨by linarith [q], by linarith [p, q]⟩
  · exact Or.inr (Or.inl ⟨by linarith [p, q], by linarith [q]⟩)
  · exfalso
    linarith [p, q]

/-- The squared lengths and the overlaps of three steps whose table of overlaps is `hexStep 0 0`. -/
private theorem hill_hex_overlaps {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : Fin 3 → E)
    (hu : Matrix.gram ℝ u = hexStep 0 0) :
    (‖u 0‖ ^ 2 = 2 ∧ ‖u 1‖ ^ 2 = 2 ∧ ‖u 2‖ ^ 2 = 2) ∧
      inner ℝ (u 0) (u 1) = -1 ∧ inner ℝ (u 0) (u 2) = 0 ∧ inner ℝ (u 1) (u 2) = 0 := by
  have h : ∀ i j : Fin 3, inner ℝ (u i) (u j) = hexStep 0 0 i j := by
    intro i j
    have e := congrFun (congrFun hu i) j
    rw [Matrix.gram, Matrix.of_apply] at e
    exact e
  have t00 : hexStep 0 0 0 0 = 2 := rfl
  have t11 : hexStep 0 0 1 1 = 2 := rfl
  have t22 : hexStep 0 0 2 2 = 2 := rfl
  have t01 : hexStep 0 0 0 1 = -1 := rfl
  have t02 : hexStep 0 0 0 2 = 0 := rfl
  have t12 : hexStep 0 0 1 2 = 0 := rfl
  exact ⟨⟨(real_inner_self_eq_norm_sq (u 0)).symm.trans ((h 0 0).trans t00),
    (real_inner_self_eq_norm_sq (u 1)).symm.trans ((h 1 1).trans t11),
    (real_inner_self_eq_norm_sq (u 2)).symm.trans ((h 2 2).trans t22)⟩,
    (h 0 1).trans t01, (h 0 2).trans t02, (h 1 2).trans t12⟩

/-- The squared length of a combination of four vectors, in their squared lengths and overlaps. -/
private theorem hill_norm_comb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x₁ x₂ x₃ x₄ : E)
    (r₁ r₂ r₃ r₄ : ℝ) :
    ‖r₁ • x₁ + r₂ • x₂ + r₃ • x₃ + r₄ • x₄‖ ^ 2 =
      r₁ ^ 2 * ‖x₁‖ ^ 2 + r₂ ^ 2 * ‖x₂‖ ^ 2 + r₃ ^ 2 * ‖x₃‖ ^ 2 + r₄ ^ 2 * ‖x₄‖ ^ 2 +
        2 * (r₁ * r₂ * inner ℝ x₁ x₂ + r₁ * r₃ * inner ℝ x₁ x₃ + r₁ * r₄ * inner ℝ x₁ x₄ +
          r₂ * r₃ * inner ℝ x₂ x₃ + r₂ * r₄ * inner ℝ x₂ x₄ + r₃ * r₄ * inner ℝ x₃ x₄) := by
  rw [← real_inner_self_eq_norm_sq (r₁ • x₁ + r₂ • x₂ + r₃ • x₃ + r₄ • x₄), ← real_inner_self_eq_norm_sq x₁,
    ← real_inner_self_eq_norm_sq x₂, ← real_inner_self_eq_norm_sq x₃, ← real_inner_self_eq_norm_sq x₄]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x₁ x₂, real_inner_comm x₁ x₃, real_inner_comm x₁ x₄, real_inner_comm x₂ x₃,
    real_inner_comm x₂ x₄, real_inner_comm x₃ x₄]
  ring

/-- The square of a nonzero whole number is at least `1`. -/
private theorem hill_int_one_le_sq {k : ℤ} (hk : k ≠ 0) : 1 ≤ k ^ 2 := by
  rcases lt_trichotomy k 0 with h | h | h
  · nlinarith [mul_self_nonneg (k + 1), h]
  · exact absurd h hk
  · nlinarith [mul_self_nonneg (k - 1), h]

/-- A whole number and its negative are at most its square. -/
private theorem hill_int_le_sq (k : ℤ) : (k : ℝ) ≤ (k : ℝ) ^ 2 ∧ -(k : ℝ) ≤ (k : ℝ) ^ 2 := by
  have h1 : k ≤ k ^ 2 := by
    rcases lt_trichotomy k 0 with h | h | h
    · linarith [mul_self_nonneg k, h]
    · linarith [mul_self_nonneg k, h]
    · linarith [mul_self_nonneg (k - 1), h]
  have h2 : -k ≤ k ^ 2 := by
    rcases lt_trichotomy k 0 with h | h | h
    · linarith [mul_self_nonneg (k + 1), h]
    · linarith [mul_self_nonneg k, h]
    · linarith [mul_self_nonneg k, h]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- For `|c| ≤ 1` and a number `t` with `t ≤ t²` and `−t ≤ t²`, as every whole number has, `t² + ct ≥ 0`. -/
private theorem hill_segment {c t : ℝ} (hc : |c| ≤ 1) (ht : t ≤ t ^ 2 ∧ -t ≤ t ^ 2) : 0 ≤ t ^ 2 + c * t := by
  have c1 : 0 ≤ 1 + c := by linarith [(abs_le.1 hc).1]
  have c2 : 0 ≤ 1 - c := by linarith [(abs_le.1 hc).2]
  rcases le_total 0 t with h | h
  · linarith [mul_nonneg c1 h, ht.1]
  · linarith [mul_nonneg c2 (neg_nonneg.2 h), ht.2]

/-- For `(a, b)` in the hexagon and whole numbers `x`, `y`, the value `x² − xy + y² + ax + by` is not negative. -/
private theorem hill_hex_int {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hab : |a + b| ≤ 1) (x y : ℤ) :
    0 ≤ (x : ℝ) ^ 2 - (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2 + (a * (x : ℝ) + b * (y : ℝ)) := by
  have hx := hill_int_le_sq x
  have hy := hill_int_le_sq y
  have hxy := hill_int_le_sq (x - y)
  have hyx := hill_int_le_sq (y - x)
  rw [Int.cast_sub] at hxy
  rw [Int.cast_sub] at hyx
  rcases le_total 0 (x : ℝ) with sx | sx
  · rcases le_total 0 (y : ℝ) with sy | sy
    · rcases le_total (x : ℝ) (y : ℝ) with s | s
      · linarith [hill_segment hab hx, hill_segment hb hyx, mul_nonneg sx (sub_nonneg.2 s)]
      · linarith [hill_segment ha hxy, hill_segment hab hy, mul_nonneg (sub_nonneg.2 s) sy]
    · linarith [hill_segment ha hx, hill_segment hb hy, mul_nonneg sx (neg_nonneg.2 sy)]
  · rcases le_total 0 (y : ℝ) with sy | sy
    · linarith [hill_segment ha hx, hill_segment hb hy, mul_nonneg (neg_nonneg.2 sx) sy]
    · rcases le_total (x : ℝ) (y : ℝ) with s | s
      · linarith [hill_segment ha hxy, hill_segment hab hy,
          mul_nonneg (neg_nonneg.2 (sub_nonpos.2 s)) (neg_nonneg.2 sy)]
      · linarith [hill_segment hab hx, hill_segment hb hyx,
          mul_nonneg (neg_nonneg.2 sx) (neg_nonneg.2 (sub_nonpos.2 s))]

/-- On the prism, a combination of the four steps whose fourth coefficient has square at least `4` has squared
length at least `2`; the coefficients may be any real numbers. -/
private theorem hill_prism_far {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hab : |a + b| ≤ 1) (hc : |c| ≤ 1)
    (x₁ x₂ x₃ x₄ : ℝ) (h4 : 4 ≤ x₄ ^ 2) :
    2 ≤ 2 * x₁ ^ 2 - 2 * x₁ * x₂ + 2 * x₂ ^ 2 + 2 * x₃ ^ 2 + 2 * x₄ ^ 2 +
      2 * x₄ * (a * x₁ + b * x₂ + c * x₃) := by
  have hfloor : (5 : ℝ) ≤ 12 - 4 * (a ^ 2 + a * b + b ^ 2) - 3 * c ^ 2 := by
    linarith [(hill_hexagon a b ha hb hab).1, hill_sq_le_one hc]
  have hprod : (4 : ℝ) * 5 ≤ x₄ ^ 2 * (12 - 4 * (a ^ 2 + a * b + b ^ 2) - 3 * c ^ 2) :=
    mul_le_mul h4 hfloor (by norm_num) (sq_nonneg x₄)
  have hid : 6 * (2 * x₁ ^ 2 - 2 * x₁ * x₂ + 2 * x₂ ^ 2 + 2 * x₃ ^ 2 + 2 * x₄ ^ 2 +
      2 * x₄ * (a * x₁ + b * x₂ + c * x₃)) =
      3 * (2 * x₁ - x₂ + a * x₄) ^ 2 + (3 * x₂ + (a + 2 * b) * x₄) ^ 2 + 3 * (2 * x₃ + c * x₄) ^ 2 +
        x₄ ^ 2 * (12 - 4 * (a ^ 2 + a * b + b ^ 2) - 3 * c ^ 2) := by ring
  linarith [hid, hprod, sq_nonneg (2 * x₁ - x₂ + a * x₄), sq_nonneg (3 * x₂ + (a + 2 * b) * x₄),
    sq_nonneg (2 * x₃ + c * x₄)]

/-- On the prism, a whole-number combination of the four steps with coefficients not all zero has squared length
at least `2`, written in the coefficients. -/
private theorem hill_prism_form {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hab : |a + b| ≤ 1) (hc : |c| ≤ 1)
    (k₁ k₂ k₃ k₄ : ℤ) (hk : k₁ ≠ 0 ∨ k₂ ≠ 0 ∨ k₃ ≠ 0 ∨ k₄ ≠ 0) :
    2 ≤ 2 * (k₁ : ℝ) ^ 2 - 2 * (k₁ : ℝ) * (k₂ : ℝ) + 2 * (k₂ : ℝ) ^ 2 + 2 * (k₃ : ℝ) ^ 2 + 2 * (k₄ : ℝ) ^ 2 +
      2 * (k₄ : ℝ) * (a * (k₁ : ℝ) + b * (k₂ : ℝ) + c * (k₃ : ℝ)) := by
  have hcases : k₄ ≤ -2 ∨ k₄ = -1 ∨ k₄ = 0 ∨ k₄ = 1 ∨ 2 ≤ k₄ := by omega
  rcases hcases with h | h | h | h | h
  · have h4 : (4 : ℤ) ≤ k₄ ^ 2 := by nlinarith [mul_self_nonneg (k₄ + 2), h]
    exact hill_prism_far ha hb hab hc _ _ _ _ (by exact_mod_cast h4)
  · have e4 : (k₄ : ℝ) = -1 := by exact_mod_cast h
    have h1 := hill_hex_int ha hb hab (-k₁) (-k₂)
    have h2 := hill_segment hc (hill_int_le_sq (-k₃))
    rw [Int.cast_neg, Int.cast_neg] at h1
    rw [Int.cast_neg] at h2
    rw [e4]
    linarith [h1, h2]
  · have e4 : (k₄ : ℝ) = 0 := by exact_mod_cast h
    have h3 : k₁ ≠ 0 ∨ k₂ ≠ 0 ∨ k₃ ≠ 0 := by
      rcases hk with g | g | g | g
      · exact Or.inl g
      · exact Or.inr (Or.inl g)
      · exact Or.inr (Or.inr g)
      · exact absurd h g
    have hN : (1 : ℤ) ≤ k₁ ^ 2 - k₁ * k₂ + k₂ ^ 2 + k₃ ^ 2 := by
      rcases h3 with g | g | g
      · nlinarith [hill_int_one_le_sq g, sq_nonneg (2 * k₂ - k₁), sq_nonneg k₃]
      · nlinarith [hill_int_one_le_sq g, sq_nonneg (2 * k₁ - k₂), sq_nonneg k₃]
      · nlinarith [hill_int_one_le_sq g, sq_nonneg (2 * k₁ - k₂), sq_nonneg k₂]
    have hN' : (1 : ℝ) ≤ (k₁ : ℝ) ^ 2 - (k₁ : ℝ) * (k₂ : ℝ) + (k₂ : ℝ) ^ 2 + (k₃ : ℝ) ^ 2 := by
      exact_mod_cast hN
    rw [e4]
    linarith [hN']
  · have e4 : (k₄ : ℝ) = 1 := by exact_mod_cast h
    rw [e4]
    linarith [hill_hex_int ha hb hab k₁ k₂, hill_segment hc (hill_int_le_sq k₃)]
  · have h4 : (4 : ℤ) ≤ k₄ ^ 2 := by nlinarith [mul_self_nonneg (k₄ - 2), h]
    exact hill_prism_far ha hb hab hc _ _ _ _ (by exact_mod_cast h4)

/-- **A fourth step over the hexagon and one more step.** Let three steps have the table of overlaps `hexStep 0 0`:
a hexagon's pair and a third step at right angles to both, all of squared length `2`. Let `w` have squared length `2`
and overlaps `a`, `b` and `c` with the three. Then the square of the cell of the four steps is
`12 − 4(a² + ab + b²) − 3c²`; the shadow of `w`, its part in the space of the three, is `(2a + b)/3` times the first
plus `(a + 2b)/3` times the second plus `c/2` times the third; and the square of the height of `w` is the square of
the cell divided by `6`. -/
theorem hill_fourth_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (u : Fin 3 → E) (hu : Matrix.gram ℝ u = hexStep 0 0) (w : E) (a b c : ℝ) (hw : ‖w‖ ^ 2 = 2)
    (ha : inner ℝ (u 0) w = a) (hb : inner ℝ (u 1) w = b) (hc : inner ℝ (u 2) w = c) :
    GramVolume.vol (Sum.elim u fun _ : Fin 1 => w) ^ 2 = 12 - 4 * (a ^ 2 + a * b + b ^ 2) - 3 * c ^ 2 ∧
      (Submodule.span ℝ (Set.range u)).starProjection w =
        ((2 * a + b) / 3) • u 0 + ((a + 2 * b) / 3) • u 1 + (c / 2) • u 2 ∧
      ‖(Submodule.span ℝ (Set.range u))ᗮ.starProjection w‖ ^ 2 =
        (12 - 4 * (a ^ 2 + a * b + b ^ 2) - 3 * c ^ 2) / 6 := by
  obtain ⟨⟨n0, n1, n2⟩, h01, h02, h12⟩ := hill_hex_overlaps u hu
  have h00 : inner ℝ (u 0) (u 0) = 2 := (real_inner_self_eq_norm_sq (u 0)).trans n0
  have h11 : inner ℝ (u 1) (u 1) = 2 := (real_inner_self_eq_norm_sq (u 1)).trans n1
  have h22 : inner ℝ (u 2) (u 2) = 2 := (real_inner_self_eq_norm_sq (u 2)).trans n2
  have h10 : inner ℝ (u 1) (u 0) = -1 := (real_inner_comm _ _).trans h01
  have h20 : inner ℝ (u 2) (u 0) = 0 := (real_inner_comm _ _).trans h02
  have h21 : inner ℝ (u 2) (u 1) = 0 := (real_inner_comm _ _).trans h12
  obtain ⟨p, hpdef⟩ :
      ∃ p : E, p = ((2 * a + b) / 3) • u 0 + ((a + 2 * b) / 3) • u 1 + (c / 2) • u 2 := ⟨_, rfl⟩
  have hmem : ∀ i, u i ∈ Submodule.span ℝ (Set.range u) := fun i =>
    Submodule.subset_span (Set.mem_range_self i)
  have hp : p ∈ Submodule.span ℝ (Set.range u) := by
    rw [hpdef]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem 0))
      (Submodule.smul_mem _ _ (hmem 1))) (Submodule.smul_mem _ _ (hmem 2))
  have hi : ∀ x : E, inner ℝ x p =
      (2 * a + b) / 3 * inner ℝ x (u 0) + (a + 2 * b) / 3 * inner ℝ x (u 1) + c / 2 * inner ℝ x (u 2) := by
    intro x
    rw [hpdef, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right]
  have e0 : inner ℝ (u 0) (w - p) = 0 := by
    rw [inner_sub_right, ha, hi, h00, h01, h02]
    ring
  have e1 : inner ℝ (u 1) (w - p) = 0 := by
    rw [inner_sub_right, hb, hi, h10, h11, h12]
    ring
  have e2 : inner ℝ (u 2) (w - p) = 0 := by
    rw [inner_sub_right, hc, hi, h20, h21, h22]
    ring
  have horth : ∀ i : Fin 3, inner ℝ (u i) (w - p) = 0 := by
    intro i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  have hq : w - p ∈ (Submodule.span ℝ (Set.range u))ᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun x hx => ?_
    induction hx using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact horth i
    | zero => exact inner_zero_left _
    | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
    | smul r y _ hy => rw [real_inner_smul_left, hy, mul_zero]
  have ha' : inner ℝ w (u 0) = a := (real_inner_comm _ _).trans ha
  have hb' : inner ℝ w (u 1) = b := (real_inner_comm _ _).trans hb
  have hc' : inner ℝ w (u 2) = c := (real_inner_comm _ _).trans hc
  have hwp : inner ℝ w p = 2 / 3 * (a ^ 2 + a * b + b ^ 2) + c ^ 2 / 2 := by
    rw [hi, ha', hb', hc']
    ring
  have hnorm : ‖w - p‖ ^ 2 = 2 - (2 / 3 * (a ^ 2 + a * b + b ^ 2) + c ^ 2 / 2) := by
    have h1 : inner ℝ p (w - p) = 0 := Submodule.inner_right_of_mem_orthogonal hp hq
    rw [← real_inner_self_eq_norm_sq (w - p), inner_sub_left, h1, sub_zero, inner_sub_right,
      real_inner_self_eq_norm_sq, hw, hwp]
  have hvol : GramVolume.vol u ^ 2 = 6 := by
    rw [hill_standard_model_cell u 0 0 hu]
    norm_num
  have hsplit : p + (w - p) = w := by abel
  have hsh : (Submodule.span ℝ (Set.range u)).starProjection (p + (w - p)) = p := by
    rw [map_add, Submodule.starProjection_eq_self_iff.2 hp,
      (Submodule.starProjection_apply_eq_zero_iff _).2 hq, add_zero]
  have hst : (Submodule.span ℝ (Set.range u))ᗮ.starProjection (p + (w - p)) = w - p := by
    rw [map_add, Submodule.starProjection_orthogonal_apply_eq_zero hp, zero_add,
      Submodule.starProjection_eq_self_iff.2 hq]
  rw [hsplit] at hsh hst
  refine ⟨?_, hsh.trans hpdef, ?_⟩
  · rw [hill_base_height, hst, mul_pow, hvol, hnorm]
    ring
  · rw [hst, hnorm]
    ring

/-- **The top of the hill over four steps.** The value `12 − 4(a² + ab + b²) − 3c²`, the square of the cell in
`hill_fourth_step`, is at most `12`, and it is `12` only at `a = b = c = 0`: the fourth step at right angles to the
other three. -/
theorem hill_fourth_step_top (a b c : ℝ) :
    12 - 4 * (a ^ 2 + a * b + b ^ 2) - 3 * c ^ 2 ≤ 12 ∧
      (12 - 4 * (a ^ 2 + a * b + b ^ 2) - 3 * c ^ 2 = 12 ↔ a = 0 ∧ b = 0 ∧ c = 0) := by
  refine ⟨by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b, sq_nonneg c], ⟨fun h => ?_, ?_⟩⟩
  · have hb : b = 0 :=
      mul_self_eq_zero.mp (le_antisymm (by nlinarith [sq_nonneg (2 * a + b), sq_nonneg c]) (mul_self_nonneg b))
    have ha : a = 0 :=
      mul_self_eq_zero.mp (le_antisymm (by nlinarith [sq_nonneg (a + 2 * b), sq_nonneg c]) (mul_self_nonneg a))
    have hc : c = 0 :=
      mul_self_eq_zero.mp (le_antisymm (by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]) (mul_self_nonneg c))
    exact ⟨ha, hb, hc⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- **The lowest value on the prism is at its twelve corners.** For `|a| ≤ 1`, `|b| ≤ 1`, `|a + b| ≤ 1` and
`|c| ≤ 1`, a prism over a hexagon, the value `12 − 4(a² + ab + b²) − 3c²` is at least `5`, and it is `5` exactly when
`(a, b)` is one of `(1, 0)`, `(0, 1)`, `(−1, 1)`, `(−1, 0)`, `(0, −1)`, `(1, −1)` and `c` is `1` or `−1`. -/
theorem hill_fourth_step_floor (a b c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hab : |a + b| ≤ 1) (hc : |c| ≤ 1) :
    5 ≤ 12 - 4 * (a ^ 2 + a * b + b ^ 2) - 3 * c ^ 2 ∧
      (12 - 4 * (a ^ 2 + a * b + b ^ 2) - 3 * c ^ 2 = 5 ↔
        ((a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = -1 ∧ b = 1) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = -1) ∨
          (a = 1 ∧ b = -1)) ∧ (c = 1 ∨ c = -1)) := by
  obtain ⟨hN, hcorner⟩ := hill_hexagon a b ha hb hab
  have hc2 : c ^ 2 ≤ 1 := hill_sq_le_one hc
  refine ⟨by linarith [hN, hc2], ⟨fun h => ?_, ?_⟩⟩
  · have hN1 : a ^ 2 + a * b + b ^ 2 = 1 := by linarith [hN, hc2, h]
    have hc1 : c ^ 2 = 1 := by linarith [hN, hc2, h]
    refine ⟨hcorner hN1, ?_⟩
    have hc0 : (c - 1) * (c + 1) = 0 := by linear_combination hc1
    rcases mul_eq_zero.1 hc0 with h1 | h1
    · exact Or.inl (by linarith [h1])
    · exact Or.inr (by linarith [h1])
  · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), (rfl | rfl)⟩ <;>
      norm_num

/-- **The free region is a prism over a hexagon.** With the steps and overlaps of `hill_fourth_step`: every
whole-number combination of the four steps whose coefficients are not all zero has squared length at least `2`, the
squared length of the steps, exactly when `|a| ≤ 1`, `|b| ≤ 1`, `|a + b| ≤ 1` and `|c| ≤ 1`. -/
theorem hill_fourth_step_free {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : Fin 3 → E)
    (hu : Matrix.gram ℝ u = hexStep 0 0) (w : E) (a b c : ℝ) (hw : ‖w‖ ^ 2 = 2) (ha : inner ℝ (u 0) w = a)
    (hb : inner ℝ (u 1) w = b) (hc : inner ℝ (u 2) w = c) :
    (∀ k₁ k₂ k₃ k₄ : ℤ, k₁ ≠ 0 ∨ k₂ ≠ 0 ∨ k₃ ≠ 0 ∨ k₄ ≠ 0 →
        2 ≤ ‖(k₁ : ℝ) • u 0 + (k₂ : ℝ) • u 1 + (k₃ : ℝ) • u 2 + (k₄ : ℝ) • w‖ ^ 2) ↔
      |a| ≤ 1 ∧ |b| ≤ 1 ∧ |a + b| ≤ 1 ∧ |c| ≤ 1 := by
  obtain ⟨⟨n0, n1, n2⟩, h01, h02, h12⟩ := hill_hex_overlaps u hu
  have hq : ∀ r₁ r₂ r₃ r₄ : ℝ, ‖r₁ • u 0 + r₂ • u 1 + r₃ • u 2 + r₄ • w‖ ^ 2 =
      2 * r₁ ^ 2 - 2 * r₁ * r₂ + 2 * r₂ ^ 2 + 2 * r₃ ^ 2 + 2 * r₄ ^ 2 +
        2 * r₄ * (a * r₁ + b * r₂ + c * r₃) := by
    intro r₁ r₂ r₃ r₄
    rw [hill_norm_comb, n0, n1, n2, hw, h01, h02, ha, h12, hb, hc]
    ring
  constructor
  · intro h
    have key : ∀ k₁ k₂ k₃ : ℤ, (2 : ℝ) ≤ 2 * (k₁ : ℝ) ^ 2 - 2 * (k₁ : ℝ) * (k₂ : ℝ) + 2 * (k₂ : ℝ) ^ 2 +
        2 * (k₃ : ℝ) ^ 2 + 2 + 2 * (a * (k₁ : ℝ) + b * (k₂ : ℝ) + c * (k₃ : ℝ)) := by
      intro k₁ k₂ k₃
      have e := h k₁ k₂ k₃ 1 (Or.inr (Or.inr (Or.inr one_ne_zero)))
      rw [hq, Int.cast_one] at e
      linarith [e]
    have e1 := key (-1) 0 0
    have e2 := key 1 0 0
    have e3 := key 0 (-1) 0
    have e4 := key 0 1 0
    have e5 := key (-1) (-1) 0
    have e6 := key 1 1 0
    have e7 := key 0 0 (-1)
    have e8 := key 0 0 1
    push_cast at e1 e2 e3 e4 e5 e6 e7 e8
    exact ⟨abs_le.2 ⟨by linarith [e2], by linarith [e1]⟩, abs_le.2 ⟨by linarith [e4], by linarith [e3]⟩,
      abs_le.2 ⟨by linarith [e6], by linarith [e5]⟩, abs_le.2 ⟨by linarith [e8], by linarith [e7]⟩⟩
  · rintro ⟨h1, h2, h3, h4⟩ k₁ k₂ k₃ k₄ hk
    rw [hq]
    linarith [hill_prism_form h1 h2 h3 h4 k₁ k₂ k₃ k₄ hk]

/-- **The lowest cell with no shorter vector.** With the steps and overlaps of `hill_fourth_step`: if every
whole-number combination of the four steps whose coefficients are not all zero has squared length at least `2`, the
square of the cell of the four steps is at least `5`, and it is `5` exactly when `(a, b)` is one of `(1, 0)`,
`(0, 1)`, `(−1, 1)`, `(−1, 0)`, `(0, −1)`, `(1, −1)` and `c` is `1` or `−1`. -/
theorem hill_fourth_step_landing {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (u : Fin 3 → E) (hu : Matrix.gram ℝ u = hexStep 0 0) (w : E) (a b c : ℝ)
    (hw : ‖w‖ ^ 2 = 2) (ha : inner ℝ (u 0) w = a) (hb : inner ℝ (u 1) w = b) (hc : inner ℝ (u 2) w = c)
    (hfree : ∀ k₁ k₂ k₃ k₄ : ℤ, k₁ ≠ 0 ∨ k₂ ≠ 0 ∨ k₃ ≠ 0 ∨ k₄ ≠ 0 →
      2 ≤ ‖(k₁ : ℝ) • u 0 + (k₂ : ℝ) • u 1 + (k₃ : ℝ) • u 2 + (k₄ : ℝ) • w‖ ^ 2) :
    5 ≤ GramVolume.vol (Sum.elim u fun _ : Fin 1 => w) ^ 2 ∧
      (GramVolume.vol (Sum.elim u fun _ : Fin 1 => w) ^ 2 = 5 ↔
        ((a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = -1 ∧ b = 1) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = -1) ∨
          (a = 1 ∧ b = -1)) ∧ (c = 1 ∨ c = -1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := (hill_fourth_step_free u hu w a b c hw ha hb hc).1 hfree
  rw [(hill_fourth_step u hu w a b c hw ha hb hc).1]
  exact hill_fourth_step_floor a b c h1 h2 h3 h4

/-- Four steps in five whole-number coordinates: `(1, −1, 0, 0, 0)` and `(0, 1, −1, 0, 0)`, a hexagon's pair in the
first three coordinates; `(0, 0, 0, 1, −1)` in the last two; and `(0, 0, 1, −1, 0)`, which joins the two groups of
coordinates. -/
def fiveSteps : Fin 4 → Fin 5 → ℤ :=
  ![![1, -1, 0, 0, 0], ![0, 1, -1, 0, 0], ![0, 0, 0, 1, -1], ![0, 0, 1, -1, 0]]

/-- The list `(2, 2, 2, −3, −3)`: by `hill_fourth_step_hypercharge`, six times the part of the fourth step of
`fiveSteps` at right angles to the other three. -/
def fiveStanding : Fin 5 → ℤ := ![2, 2, 2, -3, -3]

/-- **At a corner the part left standing is the hypercharge direction.** The four steps `fiveSteps` have squared
length `2`, and their overlaps are those of the corner `(a, b, c) = (0, −1, −1)` of `hill_fourth_step_floor`: the
first two overlap by `−1`, the third is at right angles to both, and the fourth has overlaps `0`, `−1`, `−1` with
them. The list `fiveStanding = (2, 2, 2, −3, −3)` is `2`, `4`, `3` and `6` times the four steps added up, it is at
right angles to the first three steps, and its squared length is `30`. So one sixth of it is the part of the fourth
step at right angles to the other three, of squared length `5/6`. It is minus the charges `6Y` of `fiveWeights`. -/
theorem hill_fourth_step_hypercharge :
    (∀ i j : Fin 4, (∑ x, fiveSteps i x * fiveSteps j x) =
        (![![2, -1, 0, 0], ![-1, 2, 0, -1], ![0, 0, 2, -1], ![0, -1, -1, 2]] : Fin 4 → Fin 4 → ℤ) i j) ∧
      (∀ x : Fin 5, fiveStanding x =
        2 * fiveSteps 0 x + 4 * fiveSteps 1 x + 3 * fiveSteps 2 x + 6 * fiveSteps 3 x) ∧
      ((∑ x, fiveSteps 0 x * fiveStanding x) = 0 ∧ (∑ x, fiveSteps 1 x * fiveStanding x) = 0 ∧
        (∑ x, fiveSteps 2 x * fiveStanding x) = 0) ∧
      (∑ x, fiveStanding x * fiveStanding x) = 30 ∧ ∀ x : Fin 5, fiveStanding x = -(fiveWeights x).2.2.2 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Six copies of the standing part close.** A whole number `k` times one sixth of `fiveStanding`, the part of the
fourth step of `fiveSteps` at right angles to the other three, is a whole-number combination of the four steps
exactly when `6` divides `k`. -/
theorem hill_fourth_step_six (k : ℤ) :
    (∃ m₁ m₂ m₃ m₄ : ℤ, ∀ x : Fin 5, k * fiveStanding x =
        6 * (m₁ * fiveSteps 0 x + m₂ * fiveSteps 1 x + m₃ * fiveSteps 2 x + m₄ * fiveSteps 3 x)) ↔
      (6 : ℤ) ∣ k := by
  constructor
  · rintro ⟨m₁, m₂, m₃, m₄, hm⟩
    have hv : (fiveStanding 0 = 2 ∧ fiveSteps 0 0 = 1 ∧ fiveSteps 1 0 = 0 ∧ fiveSteps 2 0 = 0 ∧
        fiveSteps 3 0 = 0) ∧ fiveStanding 4 = -3 ∧ fiveSteps 0 4 = 0 ∧ fiveSteps 1 4 = 0 ∧
        fiveSteps 2 4 = -1 ∧ fiveSteps 3 4 = 0 := by decide +kernel
    obtain ⟨⟨a1, a2, a3, a4, a5⟩, b1, b2, b3, b4, b5⟩ := hv
    have h0 := hm 0
    have h4 := hm 4
    rw [a1, a2, a3, a4, a5] at h0
    rw [b1, b2, b3, b4, b5] at h4
    omega
  · rintro ⟨t, rfl⟩
    refine ⟨2 * t, 4 * t, 3 * t, 6 * t, fun x => ?_⟩
    rw [hill_fourth_step_hypercharge.2.1 x]
    ring

end Hill

/-! ### A grid of spacetime points: the ruler with no gaps, its mirrors and one family

The four steps `fiveSteps` of the last section were measured with the plain overlap `∑ xᵢ yᵢ` of two lists of five
whole numbers. This section measures them with other rulers. A ruler here gives a whole number, the overlap, to two
lists, the same in either order and additive in each. The value of a list is its overlap with itself, and two lists
are at right angles when their overlap is `0`. The grid is the set of whole-number combinations of the four steps.
The mirror in a list `v` is the map `x ↦ x − 2 (x·v)/(v·v) v`, which reverses `v` and fixes every list at right
angles to `v`.

* `spacetime_ruler_mirrors`, `spacetime_ruler_forced`: the rulers `fiveRuler f`, the plain overlap plus `f` times the
  product of the sums of the first three entries of the two lists, are unchanged when the first two coordinates of
  both lists are exchanged, or the second and third, or the last two. On the four steps their table is the plain one
  with `f` added to the value of the fourth step. Conversely, a ruler unchanged by those exchanges that gives the
  value `2` to the first step and to the third has that table, with only the value of the fourth step left free.
* `spacetime_ruler_overlaps`, `spacetime_ruler_gap_free`: the overlaps of a combination of the steps with the four
  steps are four whole numbers. Every list of four whole numbers arises in this way exactly when `f = −1`: only that
  ruler has no gaps.
* `spacetime_frame`, `spacetime_frame_ruler`: for `f = −1` the grid has a frame `fiveFrame`, four lists at right
  angles to one another, three of value `1` and one of value `−1`, and the steps are whole-number combinations of
  them. So the grid is that of the whole-number points of a spacetime with three directions of space and one of time,
  with the ruler `stForm x y = x₀y₀ + x₁y₁ + x₂y₂ − x₃y₃`. In the frame the four steps are `stSteps`, and the charges
  `6Y` of `fiveWeights` are `stCorner = (1, 1, 1, 3)`.
* `spacetime_mirror`, `spacetime_basic_mirrors`: the mirror in a whole-number list that has overlap `1` with some
  whole-number list takes whole-number lists to whole-number lists exactly when the value of the list is `±1` or
  `±2`. The four steps have values `2, 2, 2, 1`.
* `spacetime_corners`: the lists at right angles to three of the four steps are the multiples of one list, a corner:
  `(0, 0, 0, 1)`, `(1, 1, 1, 3)`, `(1, 1, 0, 2)` and `(1, 0, 0, 1)`, of values `−1`, `−6`, `−2` and `0`.
* `spacetime_corner_mirrors`, `spacetime_corner_six`: a list at right angles to the corner `(1, 1, 1, 3)` has value at
  least `0` and never `1`, and it has value `2` exactly when it is one of the six lists `±(eᵢ − eⱼ)` in the three
  directions of space or `±(1, 1, 1, 1)`. These are the roots of `A₂` and of `A₁`, the root systems of the colour
  force and the weak force (textbook). A whole-number list is a whole-number combination of the three steps through
  the corner and of the corner itself exactly when `6` divides its overlap with the corner.
* `spacetime_cell`, `spacetime_cell_symmetry`: six lists of value `1`, the faces, with overlap `1` with that corner;
  three lists of value `0`, each at right angles to four faces; two lists of value `−1`, each at right angles to three
  faces; and three lists of value `−2`, each at right angles to two faces. The mirrors in the three steps through the
  corner take each of these four kinds to itself, and they take the first list of a kind to every other.
* `spacetime_cell_family`: the overlaps of a list with the three steps through the corner and with the corner are
  four charges. The six faces, the three lists of value `−2`, the three lists of value `0` reversed, the two lists of
  value `−1` and the corner reversed carry together exactly the fifteen charges of one family `smFamily`.
* `spacetime_cell_balanced`, `spacetime_cell_two_orientations`: with whole numbers of copies of the five kinds, the
  sums of all products of three entries vanish exactly for whole multiples of that family; with each kind taken once,
  forwards or reversed, they vanish exactly for the family and for the family reversed.

The lattice geometry is published and is not formalised beyond the statements above. The grid of whole-number points
of this spacetime is the odd lattice `I₃,₁`. That the mirrors in four lists generate all its symmetries that keep the
direction of time is a theorem of Wall (1964), quoted by Lee (arXiv:2112.13500, Theorem 2.5). Up to sign, which does
not change a mirror, the four steps `stSteps` are those four lists with the three directions of space reversed, and
they are the four lists of Boyle and Mygdalas (arXiv:2601.07769, Table I); Lorente (arXiv:hep-lat/0401006) gives the
same four mirrors up to the signs of the coordinates. The finite groups of these symmetries that lie in no larger
finite one are, up to the symmetries themselves, the groups of the mirrors through the three corners of negative
value (Lee, Lemma 2.7). None of these papers mentions the charges of a family.

Nothing here gives the grid a physical meaning. A grid of charges and a grid of spacetime points are different
spaces; that their whole-number geometry is the same says nothing about why. The five coordinates are put in by hand.
The result is one family, not three, and no masses; the counts of three and six count colours, corners and faces, not
families of particles; and the statements were written after the answer was known. -/

section SpacetimeGrid

/-- The ruler `fiveRuler f` on lists of five whole numbers: the plain overlap `∑ xᵢ yᵢ` plus `f` times the product of
the sums of the first three entries of the two lists. For `f = 0` it is the plain overlap of
`hill_fourth_step_hypercharge`. -/
def fiveRuler (f : ℤ) (x y : Fin 5 → ℤ) : ℤ :=
  (∑ i, x i * y i) + f * ((x 0 + x 1 + x 2) * (y 0 + y 1 + y 2))

/-- The whole-number combination `m₀ s₀ + m₁ s₁ + m₂ s₂ + m₃ s₃` of the four steps `sₖ = fiveSteps k`. -/
def fiveComb (m₀ m₁ m₂ m₃ : ℤ) (x : Fin 5) : ℤ :=
  m₀ * fiveSteps 0 x + m₁ * fiveSteps 1 x + m₂ * fiveSteps 2 x + m₃ * fiveSteps 3 x

/-- **A family of rulers that treat three coordinates alike and two alike.** For every whole number `f` the ruler
`fiveRuler f` gives the same overlap in either order, is additive, and is unchanged when the first two coordinates of
both lists are exchanged, or the second and third, or the last two. On the four steps `fiveSteps` its table is the
table of the plain overlap, that of `hill_fourth_step_hypercharge`, with `f` added to the value of the fourth
step. -/
theorem spacetime_ruler_mirrors (f : ℤ) :
    (∀ x y : Fin 5 → ℤ, fiveRuler f x y = fiveRuler f y x) ∧
      (∀ x y z : Fin 5 → ℤ, fiveRuler f x (y + z) = fiveRuler f x y + fiveRuler f x z) ∧
      (∀ x y : Fin 5 → ℤ, fiveRuler f (x ∘ ⇑(Equiv.swap (0 : Fin 5) 1)) (y ∘ ⇑(Equiv.swap (0 : Fin 5) 1)) =
        fiveRuler f x y) ∧
      (∀ x y : Fin 5 → ℤ, fiveRuler f (x ∘ ⇑(Equiv.swap (1 : Fin 5) 2)) (y ∘ ⇑(Equiv.swap (1 : Fin 5) 2)) =
        fiveRuler f x y) ∧
      (∀ x y : Fin 5 → ℤ, fiveRuler f (x ∘ ⇑(Equiv.swap (3 : Fin 5) 4)) (y ∘ ⇑(Equiv.swap (3 : Fin 5) 4)) =
        fiveRuler f x y) ∧
      ∀ i j : Fin 4, fiveRuler f (fiveSteps i) (fiveSteps j) =
        (![![2, -1, 0, 0], ![-1, 2, 0, -1], ![0, 0, 2, -1], ![0, -1, -1, 2]] : Fin 4 → Fin 4 → ℤ) i j +
          f * ((![0, 0, 0, 1] : Fin 4 → ℤ) i * (![0, 0, 0, 1] : Fin 4 → ℤ) j) := by
  refine ⟨fun x y => ?_, fun x y z => ?_, fun x y => ?_, fun x y => ?_, fun x y => ?_, fun i j => ?_⟩
  · simp only [fiveRuler, Fin.sum_univ_five]
    ring
  · simp only [fiveRuler, Fin.sum_univ_five, Pi.add_apply]
    ring
  · have s : (Equiv.swap (0 : Fin 5) 1) 0 = 1 ∧ (Equiv.swap (0 : Fin 5) 1) 1 = 0 ∧
        (Equiv.swap (0 : Fin 5) 1) 2 = 2 ∧ (Equiv.swap (0 : Fin 5) 1) 3 = 3 ∧
        (Equiv.swap (0 : Fin 5) 1) 4 = 4 := by decide +kernel
    simp only [fiveRuler, Fin.sum_univ_five, Function.comp_apply, s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2]
    ring
  · have s : (Equiv.swap (1 : Fin 5) 2) 0 = 0 ∧ (Equiv.swap (1 : Fin 5) 2) 1 = 2 ∧
        (Equiv.swap (1 : Fin 5) 2) 2 = 1 ∧ (Equiv.swap (1 : Fin 5) 2) 3 = 3 ∧
        (Equiv.swap (1 : Fin 5) 2) 4 = 4 := by decide +kernel
    simp only [fiveRuler, Fin.sum_univ_five, Function.comp_apply, s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2]
    ring
  · have s : (Equiv.swap (3 : Fin 5) 4) 0 = 0 ∧ (Equiv.swap (3 : Fin 5) 4) 1 = 1 ∧
        (Equiv.swap (3 : Fin 5) 4) 2 = 2 ∧ (Equiv.swap (3 : Fin 5) 4) 3 = 4 ∧
        (Equiv.swap (3 : Fin 5) 4) 4 = 3 := by decide +kernel
    simp only [fiveRuler, Fin.sum_univ_five, Function.comp_apply, s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2]
    ring
  · have hsum : ∀ k : Fin 4, fiveSteps k 0 + fiveSteps k 1 + fiveSteps k 2 = (![0, 0, 0, 1] : Fin 4 → ℤ) k := by
      decide +kernel
    unfold fiveRuler
    rw [hsum i, hsum j]
    linear_combination hill_fourth_step_hypercharge.1 i j

/-- **Treating three coordinates alike and two alike leaves one number free.** Let `B` be a ruler on lists of five
whole numbers: the same in either order, additive, and unchanged when the first two coordinates of both lists are
exchanged, or the second and third, or the last two. If it gives the value `2` to the first step of `fiveSteps` and
to the third, then on the four steps it has the table of `fiveRuler f` in `spacetime_ruler_mirrors`, except that the
value of the fourth step is not fixed. Such a ruler is fixed on the grid by its table on the steps (by hand, not
formalised), so there it is `fiveRuler f`, with `f` the value of the fourth step minus `2`. -/
theorem spacetime_ruler_forced (B : (Fin 5 → ℤ) → (Fin 5 → ℤ) → ℤ) (hsym : ∀ x y : Fin 5 → ℤ, B x y = B y x)
    (hadd : ∀ x y z : Fin 5 → ℤ, B x (y + z) = B x y + B x z)
    (h01 : ∀ x y : Fin 5 → ℤ, B (x ∘ ⇑(Equiv.swap (0 : Fin 5) 1)) (y ∘ ⇑(Equiv.swap (0 : Fin 5) 1)) = B x y)
    (h12 : ∀ x y : Fin 5 → ℤ, B (x ∘ ⇑(Equiv.swap (1 : Fin 5) 2)) (y ∘ ⇑(Equiv.swap (1 : Fin 5) 2)) = B x y)
    (h34 : ∀ x y : Fin 5 → ℤ, B (x ∘ ⇑(Equiv.swap (3 : Fin 5) 4)) (y ∘ ⇑(Equiv.swap (3 : Fin 5) 4)) = B x y)
    (h0 : B (fiveSteps 0) (fiveSteps 0) = 2) (h2 : B (fiveSteps 2) (fiveSteps 2) = 2) :
    B (fiveSteps 0) (fiveSteps 1) = -1 ∧ B (fiveSteps 0) (fiveSteps 2) = 0 ∧ B (fiveSteps 0) (fiveSteps 3) = 0 ∧
      B (fiveSteps 1) (fiveSteps 1) = 2 ∧ B (fiveSteps 1) (fiveSteps 2) = 0 ∧
      B (fiveSteps 1) (fiveSteps 3) = -1 ∧ B (fiveSteps 2) (fiveSteps 3) = -1 := by
  have hl : ∀ x y z : Fin 5 → ℤ, B (x + y) z = B x z + B y z := fun x y z => by
    rw [hsym (x + y) z, hadd z x y, hsym z x, hsym z y]
  have hexp : ∀ x y : Fin 5 → ℤ, B (x + y) (x + y) = B x x + 2 * B x y + B y y := fun x y => by
    rw [hl x y (x + y), hadd x x y, hadd y x y, hsym y x]
    ring
  have hv : ∀ x : Fin 5,
      (fiveSteps 1 ∘ ⇑(Equiv.swap (0 : Fin 5) 1)) x = (fiveSteps 0 + fiveSteps 1) x ∧
        (fiveSteps 2 ∘ ⇑(Equiv.swap (0 : Fin 5) 1)) x = fiveSteps 2 x ∧
        (fiveSteps 3 ∘ ⇑(Equiv.swap (0 : Fin 5) 1)) x = fiveSteps 3 x ∧
        (fiveSteps 0 ∘ ⇑(Equiv.swap (1 : Fin 5) 2)) x = (fiveSteps 0 + fiveSteps 1) x ∧
        (fiveSteps 2 ∘ ⇑(Equiv.swap (1 : Fin 5) 2)) x = fiveSteps 2 x ∧
        (fiveSteps 3 ∘ ⇑(Equiv.swap (1 : Fin 5) 2)) x = (fiveSteps 1 + fiveSteps 3) x ∧
        (fiveSteps 3 ∘ ⇑(Equiv.swap (3 : Fin 5) 4)) x = (fiveSteps 2 + fiveSteps 3) x := by decide +kernel
  have a1 : fiveSteps 1 ∘ ⇑(Equiv.swap (0 : Fin 5) 1) = fiveSteps 0 + fiveSteps 1 := funext fun x => (hv x).1
  have a2 : fiveSteps 2 ∘ ⇑(Equiv.swap (0 : Fin 5) 1) = fiveSteps 2 := funext fun x => (hv x).2.1
  have a3 : fiveSteps 3 ∘ ⇑(Equiv.swap (0 : Fin 5) 1) = fiveSteps 3 := funext fun x => (hv x).2.2.1
  have b0 : fiveSteps 0 ∘ ⇑(Equiv.swap (1 : Fin 5) 2) = fiveSteps 0 + fiveSteps 1 :=
    funext fun x => (hv x).2.2.2.1
  have b2 : fiveSteps 2 ∘ ⇑(Equiv.swap (1 : Fin 5) 2) = fiveSteps 2 := funext fun x => (hv x).2.2.2.2.1
  have b3 : fiveSteps 3 ∘ ⇑(Equiv.swap (1 : Fin 5) 2) = fiveSteps 1 + fiveSteps 3 :=
    funext fun x => (hv x).2.2.2.2.2.1
  have c3 : fiveSteps 3 ∘ ⇑(Equiv.swap (3 : Fin 5) 4) = fiveSteps 2 + fiveSteps 3 :=
    funext fun x => (hv x).2.2.2.2.2.2
  have e1 := h01 (fiveSteps 1) (fiveSteps 1)
  have e2 := h01 (fiveSteps 1) (fiveSteps 2)
  have e3 := h01 (fiveSteps 1) (fiveSteps 3)
  have e4 := h12 (fiveSteps 0) (fiveSteps 2)
  have e5 := h12 (fiveSteps 3) (fiveSteps 3)
  have e6 := h34 (fiveSteps 3) (fiveSteps 3)
  have e7 := h12 (fiveSteps 0) (fiveSteps 0)
  rw [a1, hexp] at e1
  rw [a1, a2, hl] at e2
  rw [a1, a3, hl] at e3
  rw [b0, b2, hl] at e4
  rw [b3, hexp] at e5
  rw [c3, hexp] at e6
  rw [b0, hexp] at e7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **The overlaps of a combination with the steps.** Under the ruler `fiveRuler f` the combination
`m₀ s₀ + m₁ s₁ + m₂ s₂ + m₃ s₃` of the four steps `fiveSteps` has overlaps `2m₀ − m₁`, `−m₀ + 2m₁ − m₃`, `2m₂ − m₃`
and `−m₁ − m₂ + (2 + f) m₃` with the four steps. -/
theorem spacetime_ruler_overlaps (f m₀ m₁ m₂ m₃ : ℤ) :
    fiveRuler f (fiveComb m₀ m₁ m₂ m₃) (fiveSteps 0) = 2 * m₀ - m₁ ∧
      fiveRuler f (fiveComb m₀ m₁ m₂ m₃) (fiveSteps 1) = -m₀ + 2 * m₁ - m₃ ∧
      fiveRuler f (fiveComb m₀ m₁ m₂ m₃) (fiveSteps 2) = 2 * m₂ - m₃ ∧
      fiveRuler f (fiveComb m₀ m₁ m₂ m₃) (fiveSteps 3) = -m₁ - m₂ + (2 + f) * m₃ := by
  have hs : fiveSteps 0 0 = 1 ∧ fiveSteps 0 1 = -1 ∧ fiveSteps 0 2 = 0 ∧ fiveSteps 0 3 = 0 ∧ fiveSteps 0 4 = 0 ∧
      fiveSteps 1 0 = 0 ∧ fiveSteps 1 1 = 1 ∧ fiveSteps 1 2 = -1 ∧ fiveSteps 1 3 = 0 ∧ fiveSteps 1 4 = 0 ∧
      fiveSteps 2 0 = 0 ∧ fiveSteps 2 1 = 0 ∧ fiveSteps 2 2 = 0 ∧ fiveSteps 2 3 = 1 ∧ fiveSteps 2 4 = -1 ∧
      fiveSteps 3 0 = 0 ∧ fiveSteps 3 1 = 0 ∧ fiveSteps 3 2 = 1 ∧ fiveSteps 3 3 = -1 ∧ fiveSteps 3 4 = 0 := by
    decide +kernel
  obtain ⟨s00, s01, s02, s03, s04, s10, s11, s12, s13, s14, s20, s21, s22, s23, s24, s30, s31, s32, s33, s34⟩ := hs
  simp only [fiveRuler, fiveComb, Fin.sum_univ_five]
  rw [s00, s01, s02, s03, s04, s10, s11, s12, s13, s14, s20, s21, s22, s23, s24, s30, s31, s32, s33, s34]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **Only one of the rulers has no gaps.** Under the ruler `fiveRuler f`, every list of four whole numbers is the
list of overlaps of some whole-number combination of the four steps `fiveSteps` with the four steps exactly when
`f = −1`. For any other `f` the list `(0, 0, 0, 1)` is missed: it would need a whole number `m₀` with
`m₀ (5 + 6f) = 2`. -/
theorem spacetime_ruler_gap_free (f : ℤ) :
    (∀ r₀ r₁ r₂ r₃ : ℤ, ∃ m₀ m₁ m₂ m₃ : ℤ,
        fiveRuler f (fiveComb m₀ m₁ m₂ m₃) (fiveSteps 0) = r₀ ∧
          fiveRuler f (fiveComb m₀ m₁ m₂ m₃) (fiveSteps 1) = r₁ ∧
          fiveRuler f (fiveComb m₀ m₁ m₂ m₃) (fiveSteps 2) = r₂ ∧
          fiveRuler f (fiveComb m₀ m₁ m₂ m₃) (fiveSteps 3) = r₃) ↔
      f = -1 := by
  constructor
  · intro h
    obtain ⟨m₀, m₁, m₂, m₃, e0, e1, e2, e3⟩ := h 0 0 0 1
    obtain ⟨o0, o1, o2, o3⟩ := spacetime_ruler_overlaps f m₀ m₁ m₂ m₃
    rw [o0] at e0
    rw [o1] at e1
    rw [o2] at e2
    rw [o3] at e3
    have key : m₀ * (5 + 6 * f) = 2 := by
      linear_combination (4 + 4 * f) * e0 + (3 + 2 * f) * e1 + e2 + 2 * e3
    have d1 : 5 + 6 * f ∣ 2 := Dvd.intro_left m₀ key
    have d2 : -(5 + 6 * f) ∣ 2 := Dvd.intro_left (-m₀) (by linear_combination key)
    have h1 := Int.le_of_dvd two_pos d1
    have h2 := Int.le_of_dvd two_pos d2
    omega
  · rintro rfl r₀ r₁ r₂ r₃
    obtain ⟨o0, o1, o2, o3⟩ := spacetime_ruler_overlaps (-1) (-r₁ - r₂ - 2 * r₃)
      (-r₀ - 2 * r₁ - 2 * r₂ - 4 * r₃) (-r₀ - 2 * r₁ - r₂ - 3 * r₃) (-2 * r₀ - 4 * r₁ - 3 * r₂ - 6 * r₃)
    exact ⟨-r₁ - r₂ - 2 * r₃, -r₀ - 2 * r₁ - 2 * r₂ - 4 * r₃, -r₀ - 2 * r₁ - r₂ - 3 * r₃,
      -2 * r₀ - 4 * r₁ - 3 * r₂ - 6 * r₃, o0.trans (by ring), o1.trans (by ring), o2.trans (by ring),
      o3.trans (by ring)⟩

/-- Four lists of five whole numbers, `(1, 0, 0, −1, 0)`, `(0, 1, 0, −1, 0)`, `(0, 0, 1, −1, 0)` and
`(−1, −1, −1, 2, 1)`: by `spacetime_frame`, a frame of the grid of `fiveSteps` for the ruler `fiveRuler (−1)`. -/
def fiveFrame : Fin 4 → Fin 5 → ℤ :=
  ![![1, 0, 0, -1, 0], ![0, 1, 0, -1, 0], ![0, 0, 1, -1, 0], ![-1, -1, -1, 2, 1]]

/-- The list of five whole numbers with coordinates `n` in the frame `fiveFrame`: `n₀ F₀ + n₁ F₁ + n₂ F₂ + n₃ F₃`. -/
def fromFrame (n : Fin 4 → ℤ) (x : Fin 5) : ℤ :=
  n 0 * fiveFrame 0 x + n 1 * fiveFrame 1 x + n 2 * fiveFrame 2 x + n 3 * fiveFrame 3 x

/-- The ruler of a spacetime with three directions of space and one of time, on lists of four whole numbers:
`x₀y₀ + x₁y₁ + x₂y₂ − x₃y₃`. -/
def stForm (x y : Fin 4 → ℤ) : ℤ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2 - x 3 * y 3

/-- The four steps `fiveSteps` in the coordinates of the frame `fiveFrame` (`spacetime_frame`): `(1, −1, 0, 0)`,
`(0, 1, −1, 0)`, `(−1, −1, −1, −1)` and `(0, 0, 1, 0)`. -/
def stSteps : Fin 4 → Fin 4 → ℤ := ![![1, -1, 0, 0], ![0, 1, -1, 0], ![-1, -1, -1, -1], ![0, 0, 1, 0]]

/-- The list `(1, 1, 1, 3)`: by `spacetime_frame` the charges `6Y` of `fiveWeights` in the coordinates of the frame
`fiveFrame`, and by `spacetime_corners` the corner at right angles to the first three of `stSteps`. -/
def stCorner : Fin 4 → ℤ := ![1, 1, 1, 3]

/-- **With the gap-free ruler the grid is that of whole-number spacetime points.** Under `fiveRuler (−1)` the four
lists `fiveFrame` are at right angles to one another, the first three of value `1` and the fourth of value `−1`. Each
is a whole-number combination of the four steps `fiveSteps`, and each step is a whole-number combination of them,
with the coordinates `stSteps`. The combination with coordinates `stCorner = (1, 1, 1, 3)` is the list of the charges
`6Y` of `fiveWeights`, `(−2, −2, −2, 3, 3)`. -/
theorem spacetime_frame :
    (∀ i j : Fin 4, fiveRuler (-1) (fiveFrame i) (fiveFrame j) =
        (![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]] : Fin 4 → Fin 4 → ℤ) i j) ∧
      (∀ x : Fin 5, fiveFrame 0 x = fiveComb 1 1 0 1 x ∧ fiveFrame 1 x = fiveComb 0 1 0 1 x ∧
        fiveFrame 2 x = fiveComb 0 0 0 1 x ∧ fiveFrame 3 x = fiveComb (-1) (-2) (-1) (-3) x) ∧
      (∀ (i : Fin 4) (x : Fin 5), fiveSteps i x = fromFrame (stSteps i) x) ∧
      ∀ x : Fin 5, fromFrame stCorner x = (fiveWeights x).2.2.2 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **In the frame the gap-free ruler is that of spacetime.** For two lists with coordinates `n` and `n'` in the frame
`fiveFrame`, the overlap under `fiveRuler (−1)` is `stForm n n' = n₀n'₀ + n₁n'₁ + n₂n'₂ − n₃n'₃`. -/
theorem spacetime_frame_ruler (n n' : Fin 4 → ℤ) :
    fiveRuler (-1) (fromFrame n) (fromFrame n') = stForm n n' := by
  have hg : fiveFrame 0 0 = 1 ∧ fiveFrame 0 1 = 0 ∧ fiveFrame 0 2 = 0 ∧ fiveFrame 0 3 = -1 ∧ fiveFrame 0 4 = 0 ∧
      fiveFrame 1 0 = 0 ∧ fiveFrame 1 1 = 1 ∧ fiveFrame 1 2 = 0 ∧ fiveFrame 1 3 = -1 ∧ fiveFrame 1 4 = 0 ∧
      fiveFrame 2 0 = 0 ∧ fiveFrame 2 1 = 0 ∧ fiveFrame 2 2 = 1 ∧ fiveFrame 2 3 = -1 ∧ fiveFrame 2 4 = 0 ∧
      fiveFrame 3 0 = -1 ∧ fiveFrame 3 1 = -1 ∧ fiveFrame 3 2 = -1 ∧ fiveFrame 3 3 = 2 ∧ fiveFrame 3 4 = 1 := by
    decide +kernel
  obtain ⟨g00, g01, g02, g03, g04, g10, g11, g12, g13, g14, g20, g21, g22, g23, g24, g30, g31, g32, g33, g34⟩ := hg
  simp only [fiveRuler, fromFrame, stForm, Fin.sum_univ_five]
  rw [g00, g01, g02, g03, g04, g10, g11, g12, g13, g14, g20, g21, g22, g23, g24, g30, g31, g32, g33, g34]
  ring

/-- The overlap of a list with a list whose four entries are known. -/
private theorem stForm_eval (x v : Fin 4 → ℤ) (a b c d : ℤ) (h : v 0 = a ∧ v 1 = b ∧ v 2 = c ∧ v 3 = d) :
    stForm x v = x 0 * a + x 1 * b + x 2 * c - x 3 * d := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- **The four steps as lists of spacetime, and four corners.** Under `stForm` the steps `stSteps` have values
`2, 2, 2, 1`; the first two overlap by `−1`, the third is at right angles to both, and the fourth has overlaps
`0, −1, −1` with them. The lists `(0, 0, 0, 1)`, `(1, 1, 1, 3)`, `(1, 1, 0, 2)` and `(1, 0, 0, 1)`, the corners of
`spacetime_corners`, have values `−1`, `−6`, `−2` and `0`. The list `(1, 0, 0, 0)` of value `1` is at right angles to
the first of them and the list `(0, 0, 1, 0)` of value `1` to the third; by `spacetime_corner_mirrors` no list of
value `1` is at right angles to the second. -/
theorem spacetime_basic_mirrors :
    (∀ i j : Fin 4, stForm (stSteps i) (stSteps j) =
        (![![2, -1, 0, 0], ![-1, 2, 0, -1], ![0, 0, 2, -1], ![0, -1, -1, 1]] : Fin 4 → Fin 4 → ℤ) i j) ∧
      (stForm ![0, 0, 0, 1] ![0, 0, 0, 1] = -1 ∧ stForm stCorner stCorner = -6 ∧
        stForm ![1, 1, 0, 2] ![1, 1, 0, 2] = -2 ∧ stForm ![1, 0, 0, 1] ![1, 0, 0, 1] = 0) ∧
      (stForm ![1, 0, 0, 0] ![1, 0, 0, 0] = 1 ∧ stForm ![1, 0, 0, 0] ![0, 0, 0, 1] = 0) ∧
      stForm ![0, 0, 1, 0] ![0, 0, 1, 0] = 1 ∧ stForm ![0, 0, 1, 0] ![1, 1, 0, 2] = 0 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Which mirrors keep the whole-number points.** Let `v` be a list of four whole numbers that has overlap `1`
under `stForm` with some whole-number list `u`. The mirror `x ↦ x − 2 (x·v)/(v·v) v` takes every whole-number list to
a whole-number list exactly when the value `v·v` is `1`, `−1`, `2` or `−2`. The statement avoids division: for every
whole-number list `x` there is a whole-number list `y` with `(v·v) y = (v·v) x − 2 (x·v) v`. That lists of these four
values give mirrors is in Lee (arXiv:2112.13500, §2.3). -/
theorem spacetime_mirror (v u : Fin 4 → ℤ) (hu : stForm u v = 1) :
    (∀ x : Fin 4 → ℤ, ∃ y₀ y₁ y₂ y₃ : ℤ,
        stForm v v * y₀ = stForm v v * x 0 - 2 * stForm x v * v 0 ∧
          stForm v v * y₁ = stForm v v * x 1 - 2 * stForm x v * v 1 ∧
          stForm v v * y₂ = stForm v v * x 2 - 2 * stForm x v * v 2 ∧
          stForm v v * y₃ = stForm v v * x 3 - 2 * stForm x v * v 3) ↔
      stForm v v = 1 ∨ stForm v v = -1 ∨ stForm v v = 2 ∨ stForm v v = -2 := by
  constructor
  · intro h
    obtain ⟨y₀, y₁, y₂, y₃, H0, H1, H2, H3⟩ := h u
    rw [hu] at H0 H1 H2 H3
    have hu' : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3 = 1 := hu
    obtain ⟨k, hk⟩ : ∃ k : ℤ, stForm v v * k = 2 :=
      ⟨u 0 * (u 0 - y₀) + u 1 * (u 1 - y₁) + u 2 * (u 2 - y₂) - u 3 * (u 3 - y₃), by
        linear_combination (-(u 0)) * H0 + (-(u 1)) * H1 + (-(u 2)) * H2 + u 3 * H3 + 2 * hu'⟩
    have d1 : stForm v v ∣ 2 := Dvd.intro k hk
    have d2 : -stForm v v ∣ 2 := Dvd.intro (-k) (by linear_combination hk)
    have h1 := Int.le_of_dvd two_pos d1
    have h2 := Int.le_of_dvd two_pos d2
    have hne : stForm v v ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hk
      omega
    omega
  · rintro (h | h | h | h) x
    · rw [h]
      exact ⟨x 0 - 2 * stForm x v * v 0, x 1 - 2 * stForm x v * v 1, x 2 - 2 * stForm x v * v 2,
        x 3 - 2 * stForm x v * v 3, by ring, by ring, by ring, by ring⟩
    · rw [h]
      exact ⟨x 0 + 2 * stForm x v * v 0, x 1 + 2 * stForm x v * v 1, x 2 + 2 * stForm x v * v 2,
        x 3 + 2 * stForm x v * v 3, by ring, by ring, by ring, by ring⟩
    · rw [h]
      exact ⟨x 0 - stForm x v * v 0, x 1 - stForm x v * v 1, x 2 - stForm x v * v 2,
        x 3 - stForm x v * v 3, by ring, by ring, by ring, by ring⟩
    · rw [h]
      exact ⟨x 0 + stForm x v * v 0, x 1 + stForm x v * v 1, x 2 + stForm x v * v 2,
        x 3 + stForm x v * v 3, by ring, by ring, by ring, by ring⟩

/-- **The four corners.** Under `stForm`, a list `x` of four whole numbers is at right angles to the first, second and
fourth of the steps `stSteps` exactly when its first three entries are `0`, a multiple of `(0, 0, 0, 1)`; to the first
three steps exactly when it is `x₀` times `(1, 1, 1, 3)`; to the first, fourth and third exactly when it is `x₀` times
`(1, 1, 0, 2)`; and to the second, fourth and third exactly when it is `x₀` times `(1, 0, 0, 1)`. -/
theorem spacetime_corners (x : Fin 4 → ℤ) :
    ((stForm x (stSteps 0) = 0 ∧ stForm x (stSteps 1) = 0 ∧ stForm x (stSteps 3) = 0) ↔
        x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) ∧
      ((stForm x (stSteps 0) = 0 ∧ stForm x (stSteps 1) = 0 ∧ stForm x (stSteps 2) = 0) ↔
        x 1 = x 0 ∧ x 2 = x 0 ∧ x 3 = 3 * x 0) ∧
      ((stForm x (stSteps 0) = 0 ∧ stForm x (stSteps 3) = 0 ∧ stForm x (stSteps 2) = 0) ↔
        x 1 = x 0 ∧ x 2 = 0 ∧ x 3 = 2 * x 0) ∧
      ((stForm x (stSteps 1) = 0 ∧ stForm x (stSteps 3) = 0 ∧ stForm x (stSteps 2) = 0) ↔
        x 1 = 0 ∧ x 2 = 0 ∧ x 3 = x 0) := by
  rw [stForm_eval x (stSteps 0) 1 (-1) 0 0 (by decide +kernel),
    stForm_eval x (stSteps 1) 0 1 (-1) 0 (by decide +kernel),
    stForm_eval x (stSteps 2) (-1) (-1) (-1) (-1) (by decide +kernel),
    stForm_eval x (stSteps 3) 0 0 1 0 (by decide +kernel)]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intro h <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The last four of the eight lists of `corner_table`. -/
private def CornerLast (a b c d : ℤ) : Prop :=
  (a = 0 ∧ b = 1 ∧ c = -1 ∧ d = 0) ∨ (a = 0 ∧ b = -1 ∧ c = 1 ∧ d = 0) ∨
    (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨ (a = -1 ∧ b = -1 ∧ c = -1 ∧ d = -1)

private instance (a b c d : ℤ) : Decidable (CornerLast a b c d) := by
  unfold CornerLast; infer_instance

/-- The eight lists of `corner_table`. -/
private def CornerLists (a b c d : ℤ) : Prop :=
  (a = 1 ∧ b = -1 ∧ c = 0 ∧ d = 0) ∨ (a = -1 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨ (a = 1 ∧ b = 0 ∧ c = -1 ∧ d = 0) ∨
    (a = -1 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨ CornerLast a b c d

private instance (a b c d : ℤ) : Decidable (CornerLists a b c d) := by
  unfold CornerLists; infer_instance

/-- What `corner_table` concludes. -/
private def CornerEnd (a b c d : ℤ) : Prop :=
  a * a + b * b + c * c - d * d ≠ 1 ∧ (a * a + b * b + c * c - d * d = 2 ↔ CornerLists a b c d)

private instance (a b c d : ℤ) : Decidable (CornerEnd a b c d) := by
  unfold CornerEnd; infer_instance

private theorem corner_rows : ∀ a ∈ Finset.Icc (-1 : ℤ) 1, ∀ b ∈ Finset.Icc (-1 : ℤ) 1,
    ∀ c ∈ Finset.Icc (-1 : ℤ) 1, ∀ d ∈ Finset.Icc (-1 : ℤ) 1, a + b + c - 3 * d = 0 → CornerEnd a b c d := by
  decide +kernel

/-- Four whole numbers between `−1` and `1` with `a + b + c = 3d`: the value `a² + b² + c² − d²` is never `1`, and
it is `2` exactly for eight of the lists. -/
private theorem corner_table : ∀ a ∈ Finset.Icc (-1 : ℤ) 1, ∀ b ∈ Finset.Icc (-1 : ℤ) 1,
    ∀ c ∈ Finset.Icc (-1 : ℤ) 1, ∀ d ∈ Finset.Icc (-1 : ℤ) 1, a + b + c - 3 * d = 0 →
      a * a + b * b + c * c - d * d ≠ 1 ∧ (a * a + b * b + c * c - d * d = 2 ↔
        (a = 1 ∧ b = -1 ∧ c = 0 ∧ d = 0) ∨ (a = -1 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨ (a = 1 ∧ b = 0 ∧ c = -1 ∧ d = 0) ∨
          (a = -1 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨ (a = 0 ∧ b = 1 ∧ c = -1 ∧ d = 0) ∨ (a = 0 ∧ b = -1 ∧ c = 1 ∧ d = 0) ∨
          (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨ (a = -1 ∧ b = -1 ∧ c = -1 ∧ d = -1)) :=
  corner_rows

/-- **At the corner `(1, 1, 1, 3)` the mirrors are a hexagon's and one more.** Under `stForm`, a list of four whole
numbers at right angles to `stCorner` has value at least `0`, its value is never `1`, and its value is `2` exactly
when it is one of eight lists: `±(1, −1, 0, 0)`, `±(1, 0, −1, 0)`, `±(0, 1, −1, 0)` and `±(1, 1, 1, 1)`. The first
six are the roots of `A₂`, a hexagon, and the last two those of `A₁`: the root systems of the colour force and of the
weak force (textbook). So the mirrors through this corner that keep the whole-number points (`spacetime_mirror`) are
the four mirrors in these eight lists (by hand, not formalised). -/
theorem spacetime_corner_mirrors (x : Fin 4 → ℤ) (hx : stForm x stCorner = 0) :
    0 ≤ stForm x x ∧ stForm x x ≠ 1 ∧
      (stForm x x = 2 ↔
        (x 0 = 1 ∧ x 1 = -1 ∧ x 2 = 0 ∧ x 3 = 0) ∨ (x 0 = -1 ∧ x 1 = 1 ∧ x 2 = 0 ∧ x 3 = 0) ∨
          (x 0 = 1 ∧ x 1 = 0 ∧ x 2 = -1 ∧ x 3 = 0) ∨ (x 0 = -1 ∧ x 1 = 0 ∧ x 2 = 1 ∧ x 3 = 0) ∨
          (x 0 = 0 ∧ x 1 = 1 ∧ x 2 = -1 ∧ x 3 = 0) ∨ (x 0 = 0 ∧ x 1 = -1 ∧ x 2 = 1 ∧ x 3 = 0) ∨
          (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 1) ∨ (x 0 = -1 ∧ x 1 = -1 ∧ x 2 = -1 ∧ x 3 = -1)) := by
  have hN : stForm x x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 - x 3 * x 3 := rfl
  rw [stForm_eval x stCorner 1 1 1 3 (by decide +kernel)] at hx
  rw [hN]
  have h9 : 9 * (x 3 * x 3) = (x 0 + x 1 + x 2) ^ 2 := by
    linear_combination (-(x 0 + x 1 + x 2 + 3 * x 3)) * hx
  have hs : x 0 + x 1 + x 2 - 3 * x 3 = 0 := by omega
  have key : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 - x 3 * x 3 ≤ 2 →
      x 0 ∈ Finset.Icc (-1 : ℤ) 1 ∧ x 1 ∈ Finset.Icc (-1 : ℤ) 1 ∧ x 2 ∈ Finset.Icc (-1 : ℤ) 1 ∧
        x 3 ∈ Finset.Icc (-1 : ℤ) 1 := by
    intro hle
    have hb : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 3 := by
      linarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 0 - x 2)]
    have b0 := sq_lt_four (t := x 0) (by linarith [sq_nonneg (x 1), sq_nonneg (x 2)])
    have b1 := sq_lt_four (t := x 1) (by linarith [sq_nonneg (x 0), sq_nonneg (x 2)])
    have b2 := sq_lt_four (t := x 2) (by linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    have b3 := sq_lt_four (t := x 3) (by
      linarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 0 - x 2)])
    exact ⟨Finset.mem_Icc.2 b0, Finset.mem_Icc.2 b1, Finset.mem_Icc.2 b2, Finset.mem_Icc.2 b3⟩
  refine ⟨?_, fun h1 => ?_, fun h2 => ?_, fun hc => ?_⟩
  · linarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 0 - x 2), sq_nonneg (x 0),
      sq_nonneg (x 1), sq_nonneg (x 2)]
  · obtain ⟨m0, m1, m2, m3⟩ := key (by omega)
    exact (corner_table (x 0) m0 (x 1) m1 (x 2) m2 (x 3) m3 hs).1 h1
  · obtain ⟨m0, m1, m2, m3⟩ := key (by omega)
    exact (corner_table (x 0) m0 (x 1) m1 (x 2) m2 (x 3) m3 hs).2.1 h2
  · have hr : (-1 ≤ x 0 ∧ x 0 ≤ 1) ∧ (-1 ≤ x 1 ∧ x 1 ≤ 1) ∧ (-1 ≤ x 2 ∧ x 2 ≤ 1) ∧ -1 ≤ x 3 ∧ x 3 ≤ 1 := by
      omega
    exact (corner_table (x 0) (Finset.mem_Icc.2 hr.1) (x 1) (Finset.mem_Icc.2 hr.2.1) (x 2)
      (Finset.mem_Icc.2 hr.2.2.1) (x 3) (Finset.mem_Icc.2 hr.2.2.2) hs).2.2 hc

/-- **A lock of six at the corner.** A list of four whole numbers is a whole-number combination of the first three
steps of `stSteps`, the steps at right angles to the corner `stCorner`, and of the corner itself exactly when `6`
divides its overlap with the corner under `stForm`. That overlap is the charge `6Y` of `spacetime_cell_family`; six
counts classes of charges, the lock `ℤ₆` of the Standard Model's group (textbook), and not families. -/
theorem spacetime_corner_six (x : Fin 4 → ℤ) :
    (∃ m₀ m₁ m₂ m₃ : ℤ, ∀ i : Fin 4,
        x i = m₀ * stSteps 0 i + m₁ * stSteps 1 i + m₂ * stSteps 2 i + m₃ * stCorner i) ↔
      (6 : ℤ) ∣ stForm x stCorner := by
  have hv : (stSteps 0 0 = 1 ∧ stSteps 1 0 = 0 ∧ stSteps 2 0 = -1 ∧ stCorner 0 = 1) ∧
      (stSteps 0 1 = -1 ∧ stSteps 1 1 = 1 ∧ stSteps 2 1 = -1 ∧ stCorner 1 = 1) ∧
      (stSteps 0 2 = 0 ∧ stSteps 1 2 = -1 ∧ stSteps 2 2 = -1 ∧ stCorner 2 = 1) ∧
      stSteps 0 3 = 0 ∧ stSteps 1 3 = 0 ∧ stSteps 2 3 = -1 ∧ stCorner 3 = 3 := by decide +kernel
  obtain ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩, ⟨c0, c1, c2, c3⟩, d0, d1, d2, d3⟩ := hv
  rw [stForm_eval x stCorner 1 1 1 3 ⟨a3, b3, c3, d3⟩]
  constructor
  · rintro ⟨m₀, m₁, m₂, m₃, hm⟩
    have h0 := hm 0
    have h1 := hm 1
    have h2 := hm 2
    have h3 := hm 3
    rw [a0, a1, a2, a3] at h0
    rw [b0, b1, b2, b3] at h1
    rw [c0, c1, c2, c3] at h2
    rw [d0, d1, d2, d3] at h3
    omega
  · rintro ⟨t, ht⟩
    have e0 : x 0 = (x 0 - x 3 - 2 * t) * stSteps 0 0 + (-x 2 + x 3 + 2 * t) * stSteps 1 0 +
        (-3 * t - x 3) * stSteps 2 0 + -t * stCorner 0 := by
      rw [a0, a1, a2, a3]
      omega
    have e1 : x 1 = (x 0 - x 3 - 2 * t) * stSteps 0 1 + (-x 2 + x 3 + 2 * t) * stSteps 1 1 +
        (-3 * t - x 3) * stSteps 2 1 + -t * stCorner 1 := by
      rw [b0, b1, b2, b3]
      omega
    have e2 : x 2 = (x 0 - x 3 - 2 * t) * stSteps 0 2 + (-x 2 + x 3 + 2 * t) * stSteps 1 2 +
        (-3 * t - x 3) * stSteps 2 2 + -t * stCorner 2 := by
      rw [c0, c1, c2, c3]
      omega
    have e3 : x 3 = (x 0 - x 3 - 2 * t) * stSteps 0 3 + (-x 2 + x 3 + 2 * t) * stSteps 1 3 +
        (-3 * t - x 3) * stSteps 2 3 + -t * stCorner 3 := by
      rw [d0, d1, d2, d3]
      omega
    refine ⟨x 0 - x 3 - 2 * t, -x 2 + x 3 + 2 * t, -3 * t - x 3, -t, fun i => ?_⟩
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3

/-- Six lists of four whole numbers of value `1` under `stForm`, the faces of the cell of `spacetime_cell`:
`(1, 0, 0, 0)`, `(0, 1, 0, 0)`, `(0, 0, 1, 0)`, `(0, −1, −1, −1)`, `(−1, 0, −1, −1)` and `(−1, −1, 0, −1)`. -/
def cellFaces : Fin 6 → Fin 4 → ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, -1, -1, -1], ![-1, 0, -1, -1], ![-1, -1, 0, -1]]

/-- Three lists of value `0` under `stForm`: `(1, 0, 0, 1)`, `(0, 1, 0, 1)` and `(0, 0, 1, 1)`. -/
def cellBase : Fin 3 → Fin 4 → ℤ := ![![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1]]

/-- Two lists of value `−1` under `stForm`: `(0, 0, 0, 1)` and `(1, 1, 1, 2)`. -/
def cellTips : Fin 2 → Fin 4 → ℤ := ![![0, 0, 0, 1], ![1, 1, 1, 2]]

/-- Three lists of value `−2` under `stForm`: `(0, 1, 1, 2)`, `(1, 0, 1, 2)` and `(1, 1, 0, 2)`. -/
def cellMiddles : Fin 3 → Fin 4 → ℤ := ![![0, 1, 1, 2], ![1, 0, 1, 2], ![1, 1, 0, 2]]

/-- **A cell around the corner `(1, 1, 1, 3)`.** Under `stForm`: the six lists `cellFaces` have value `1` and overlap
`1` with the corner `stCorner`; the three lists `cellBase` have value `0` and overlap `−2` with the corner, and each
is at right angles to four of the six faces; the two lists `cellTips` have value `−1` and overlap `−3` with the
corner, and each is at right angles to three faces; the three lists `cellMiddles` have value `−2` and overlap `−4`
with the corner, and each is at right angles to two faces. Their overlaps with the faces are all at least `0`. Each
list of `cellMiddles` is the sum of two of `cellBase`, and the corner is the sum of the three lists of `cellBase` and
the sum of the two of `cellTips`. In the hyperbolic picture, where a list of negative value is a point and a list of
value `0` a point at infinity (textbook), the six faces bound a double pyramid: the lists of value `0` are the corners
of its base, those of value `−1` its two tips, those of value `−2` the middles of the edges of the base, and the
corner `(1, 1, 1, 3)` its centre (by hand, not formalised). Three and six count corners and faces, not families. -/
theorem spacetime_cell :
    (∀ k : Fin 6, stForm (cellFaces k) (cellFaces k) = 1 ∧ stForm (cellFaces k) stCorner = 1) ∧
      (∀ k : Fin 3, stForm (cellBase k) (cellBase k) = 0 ∧ stForm (cellBase k) stCorner = -2 ∧
        ((Finset.univ : Finset (Fin 6)).filter fun j => stForm (cellBase k) (cellFaces j) = 0).card = 4) ∧
      (∀ k : Fin 2, stForm (cellTips k) (cellTips k) = -1 ∧ stForm (cellTips k) stCorner = -3 ∧
        ((Finset.univ : Finset (Fin 6)).filter fun j => stForm (cellTips k) (cellFaces j) = 0).card = 3) ∧
      (∀ k : Fin 3, stForm (cellMiddles k) (cellMiddles k) = -2 ∧ stForm (cellMiddles k) stCorner = -4 ∧
        ((Finset.univ : Finset (Fin 6)).filter fun j => stForm (cellMiddles k) (cellFaces j) = 0).card = 2) ∧
      (∀ j : Fin 6, (∀ k : Fin 3, 0 ≤ stForm (cellBase k) (cellFaces j)) ∧
        (∀ k : Fin 2, 0 ≤ stForm (cellTips k) (cellFaces j)) ∧
        ∀ k : Fin 3, 0 ≤ stForm (cellMiddles k) (cellFaces j)) ∧
      ∀ i : Fin 4, cellMiddles 0 i = cellBase 1 i + cellBase 2 i ∧
        cellMiddles 1 i = cellBase 0 i + cellBase 2 i ∧ cellMiddles 2 i = cellBase 0 i + cellBase 1 i ∧
        stCorner i = cellBase 0 i + cellBase 1 i + cellBase 2 i ∧ stCorner i = cellTips 0 i + cellTips 1 i :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- **The mirrors through the corner take each kind of list to itself.** For each `m` of the first three steps of
`stSteps`, the steps at right angles to the corner, the mirror `x ↦ x − (x·m) m` takes every list of `cellFaces` to a
list of `cellFaces`, and likewise for `cellBase`, `cellTips` and `cellMiddles`; it fixes the corner `stCorner`. Within
each kind these mirrors reach every list from the first: the second and third faces from the first by the first and
then the second mirror, the other three faces from the first three by the third mirror, the base lists and the middle
lists as the first three faces, and the second tip from the first by the third mirror. -/
theorem spacetime_cell_symmetry :
    (∀ j : Fin 4, j ≠ 3 →
        (∀ k : Fin 6, ∃ k' : Fin 6, ∀ i : Fin 4,
          cellFaces k i - stForm (cellFaces k) (stSteps j) * stSteps j i = cellFaces k' i) ∧
        (∀ k : Fin 3, ∃ k' : Fin 3, ∀ i : Fin 4,
          cellBase k i - stForm (cellBase k) (stSteps j) * stSteps j i = cellBase k' i) ∧
        (∀ k : Fin 2, ∃ k' : Fin 2, ∀ i : Fin 4,
          cellTips k i - stForm (cellTips k) (stSteps j) * stSteps j i = cellTips k' i) ∧
        (∀ k : Fin 3, ∃ k' : Fin 3, ∀ i : Fin 4,
          cellMiddles k i - stForm (cellMiddles k) (stSteps j) * stSteps j i = cellMiddles k' i) ∧
        ∀ i : Fin 4, stCorner i - stForm stCorner (stSteps j) * stSteps j i = stCorner i) ∧
      ∀ i : Fin 4,
        (cellFaces 1 i = cellFaces 0 i - stForm (cellFaces 0) (stSteps 0) * stSteps 0 i ∧
          cellFaces 2 i = cellFaces 1 i - stForm (cellFaces 1) (stSteps 1) * stSteps 1 i ∧
          cellFaces 3 i = cellFaces 0 i - stForm (cellFaces 0) (stSteps 2) * stSteps 2 i ∧
          cellFaces 4 i = cellFaces 1 i - stForm (cellFaces 1) (stSteps 2) * stSteps 2 i ∧
          cellFaces 5 i = cellFaces 2 i - stForm (cellFaces 2) (stSteps 2) * stSteps 2 i) ∧
        (cellBase 1 i = cellBase 0 i - stForm (cellBase 0) (stSteps 0) * stSteps 0 i ∧
          cellBase 2 i = cellBase 1 i - stForm (cellBase 1) (stSteps 1) * stSteps 1 i) ∧
        cellTips 1 i = cellTips 0 i - stForm (cellTips 0) (stSteps 2) * stSteps 2 i ∧
        cellMiddles 1 i = cellMiddles 0 i - stForm (cellMiddles 0) (stSteps 0) * stSteps 0 i ∧
        cellMiddles 2 i = cellMiddles 1 i - stForm (cellMiddles 1) (stSteps 1) * stSteps 1 i :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The four charges of a list of four whole numbers: its overlaps under `stForm` with the first three steps of
`stSteps`, two charges of the colour force and one of the weak force, and with the corner `stCorner`, the charge
`6Y`. -/
def stCharges (v : Fin 4 → ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (stForm v (stSteps 0), stForm v (stSteps 1), stForm v (stSteps 2), stForm v stCorner)

/-- **The cell carries the charges of one family.** With the four charges `stCharges`, the six lists `cellFaces`, the
three lists `cellMiddles`, the three lists `cellBase` reversed, the two lists `cellTips` and the corner `stCorner`
reversed have together exactly the fifteen charges of one family `smFamily`. Read off the charges (by hand), these
are in turn the quark doublet, the anti-up quark, the anti-down quark, the lepton doublet and the anti-electron. This
is one family, not three: three and six here count colours, corners and faces. -/
theorem spacetime_cell_family :
    (Finset.univ : Finset (Fin 6)).val.map (fun k => stCharges (cellFaces k)) +
        (Finset.univ : Finset (Fin 3)).val.map (fun k => stCharges (cellMiddles k)) +
        (Finset.univ : Finset (Fin 3)).val.map (fun k => stCharges (-cellBase k)) +
        (Finset.univ : Finset (Fin 2)).val.map (fun k => stCharges (cellTips k)) +
        ({stCharges (-stCorner)} : Multiset (ℤ × ℤ × ℤ × ℤ)) =
      (smFamily.weights : Multiset (ℤ × ℤ × ℤ × ℤ)) := by
  decide +kernel

/-- The sum over the lists `v k` of the products `(v k)ᵢ (v k)ⱼ (v k)ₗ` of three of their entries. -/
def stCubes {n : ℕ} (v : Fin n → Fin 4 → ℤ) (i j l : Fin 4) : ℤ := ∑ k, v k i * v k j * v k l

/-- The sum over the lists `v k` of their `i`-th entries. -/
def stLines {n : ℕ} (v : Fin n → Fin 4 → ℤ) (i : Fin 4) : ℤ := ∑ k, v k i

/-- **Balance fixes the family up to a whole multiple.** Take `mF` copies of the six lists `cellFaces`, `mM` of
`cellMiddles`, `mB` of `cellBase`, `mT` of `cellTips` and `mC` of the corner `stCorner`, a negative number of copies
standing for copies of the reversed lists. The sums over all these lists of the products `vᵢ vⱼ vₗ` of three entries
vanish for all `i, j, l` exactly when `mM = mF`, `mB = −mF`, `mT = mF` and `mC = −mF`: `mF` copies of the family of
`spacetime_cell_family`. For that family the sums of the entries vanish too. The sums of products vanish exactly when
the sum of the cubes of every combination of the four charges `stCharges` does, the cubic balance that physics asks
of the charges (the anomaly condition; by hand and textbook, not formalised). Here each kind is taken whole, as in
`sm_complete_families`; `short_charges_balanced` treats the fifteen charges one by one. The statement leaves `mF`
free. -/
theorem spacetime_cell_balanced (mF mM mB mT mC : ℤ) :
    ((∀ i j l : Fin 4, mF * stCubes cellFaces i j l + mM * stCubes cellMiddles i j l +
          mB * stCubes cellBase i j l + mT * stCubes cellTips i j l +
          mC * (stCorner i * stCorner j * stCorner l) = 0) ↔
        mM = mF ∧ mB = -mF ∧ mT = mF ∧ mC = -mF) ∧
      ∀ i : Fin 4, stLines cellFaces i + stLines cellMiddles i - stLines cellBase i + stLines cellTips i -
        stCorner i = 0 := by
  have hT : ∀ i j l : Fin 4, stCubes cellFaces i j l + stCubes cellMiddles i j l - stCubes cellBase i j l +
      stCubes cellTips i j l - stCorner i * stCorner j * stCorner l = 0 := by decide +kernel
  have hc : (stCubes cellFaces 0 1 2 = 0 ∧ stCubes cellMiddles 0 1 2 = 0 ∧ stCubes cellBase 0 1 2 = 0 ∧
        stCubes cellTips 0 1 2 = 1 ∧ stCorner 0 * stCorner 1 * stCorner 2 = 1) ∧
      (stCubes cellFaces 0 0 1 = -1 ∧ stCubes cellMiddles 0 0 1 = 1 ∧ stCubes cellBase 0 0 1 = 0 ∧
        stCubes cellTips 0 0 1 = 1 ∧ stCorner 0 * stCorner 0 * stCorner 1 = 1) ∧
      (stCubes cellFaces 0 1 3 = -1 ∧ stCubes cellMiddles 0 1 3 = 2 ∧ stCubes cellBase 0 1 3 = 0 ∧
        stCubes cellTips 0 1 3 = 2 ∧ stCorner 0 * stCorner 1 * stCorner 3 = 3) ∧
      stCubes cellFaces 0 0 0 = -1 ∧ stCubes cellMiddles 0 0 0 = 2 ∧ stCubes cellBase 0 0 0 = 1 ∧
        stCubes cellTips 0 0 0 = 1 ∧ stCorner 0 * stCorner 0 * stCorner 0 = 1 := by decide +kernel
  obtain ⟨⟨p1, p2, p3, p4, p5⟩, ⟨q1, q2, q3, q4, q5⟩, ⟨r1, r2, r3, r4, r5⟩, t1, t2, t3, t4, t5⟩ := hc
  refine ⟨⟨fun h => ?_, ?_⟩, by decide +kernel⟩
  · have e1 := h 0 1 2
    have e2 := h 0 0 1
    have e3 := h 0 1 3
    have e4 := h 0 0 0
    rw [p1, p2, p3, p4, p5] at e1
    rw [q1, q2, q3, q4, q5] at e2
    rw [r1, r2, r3, r4, r5] at e3
    rw [t1, t2, t3, t4, t5] at e4
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨h1, h2, h3, h4⟩ i j l
    rw [h1, h2, h3, h4]
    linear_combination mF * hT i j l

/-- **Two orientations.** Take each of the five kinds of `spacetime_cell_balanced` once, forwards or reversed: signs
`sF, sM, sB, sT, sC`, each `1` or `−1`. The sums of the products of three entries vanish for all `i, j, l` for
exactly two of the thirty-two choices of signs: `(1, 1, −1, 1, −1)`, the family of `spacetime_cell_family`, and
`(−1, −1, 1, −1, 1)`, the same family reversed. -/
theorem spacetime_cell_two_orientations (sF sM sB sT sC : ℤ) :
    ((sF = 1 ∨ sF = -1) ∧ (sM = 1 ∨ sM = -1) ∧ (sB = 1 ∨ sB = -1) ∧ (sT = 1 ∨ sT = -1) ∧ (sC = 1 ∨ sC = -1)) ∧
        (∀ i j l : Fin 4, sF * stCubes cellFaces i j l + sM * stCubes cellMiddles i j l +
          sB * stCubes cellBase i j l + sT * stCubes cellTips i j l +
          sC * (stCorner i * stCorner j * stCorner l) = 0) ↔
      (sF = 1 ∧ sM = 1 ∧ sB = -1 ∧ sT = 1 ∧ sC = -1) ∨ (sF = -1 ∧ sM = -1 ∧ sB = 1 ∧ sT = -1 ∧ sC = 1) := by
  constructor
  · rintro ⟨⟨hF, -, -, -, -⟩, hb⟩
    obtain ⟨h1, h2, h3, h4⟩ := (spacetime_cell_balanced sF sM sB sT sC).1.1 hb
    rcases hF with hF | hF
    · exact Or.inl ⟨hF, by omega, by omega, by omega, by omega⟩
    · exact Or.inr ⟨hF, by omega, by omega, by omega, by omega⟩
  · rintro (⟨hF, hM, hB, hT, hC⟩ | ⟨hF, hM, hB, hT, hC⟩)
    · exact ⟨⟨Or.inl hF, Or.inl hM, Or.inr hB, Or.inl hT, Or.inr hC⟩,
        (spacetime_cell_balanced sF sM sB sT sC).1.2 ⟨by omega, by omega, by omega, by omega⟩⟩
    · exact ⟨⟨Or.inr hF, Or.inr hM, Or.inl hB, Or.inr hT, Or.inl hC⟩,
        (spacetime_cell_balanced sF sM sB sT sC).1.2 ⟨by omega, by omega, by omega, by omega⟩⟩

end SpacetimeGrid

/-! ### The ruler with no gaps exists only for the split `2 + 3`

The last section found, on the grid of five places split as `3 + 2`, one ruler with no gaps among the rulers
`fiveRuler f`. This section asks the same question for every split into two blocks. Take `m + n` places, `m` in a
first block and `n` in a second. A list gives a whole number to each place, and the grid is the set of lists whose
entries add up to `0`. The ruler `splitRuler f` gives two lists the plain overlap `∑ xᵢ yᵢ` plus `f` times the product
of the sums of their first blocks. It has no gaps on the grid, `SplitGapFree`, when every list `c` of whole numbers is
matched by a list `x` of the grid: the overlap of `x` with each list `y` of the grid is `∑ cᵢ yᵢ`.

* `split_ruler_symm`, `split_ruler_inside`, `split_ruler_five`: the overlap is the same in either order. It is the
  plain overlap whenever the first block of the second list adds up to `0`; a step inside a block, with one entry `1`
  and one entry `−1` in the same block and `0` elsewhere, is such a list. For the split `3 + 2` the ruler is
  `fiveRuler f`.
* `split_gap_free_iff`: when both blocks have at least one place, `splitRuler f` has no gaps exactly when
  `m + n + f m n` is `1` or `−1`.
* `split_gap_free_arith`, `split_gap_free_two_three`: when both blocks have at least two places, that happens only
  for the sizes `2` and `3`, in either order, and `f = −1`. So among these rulers on these grids exactly one has no
  gaps, up to the order of the blocks.
* `split_gap_free_one`, `split_gap_free_five`: with a first block of one place the ruler with `f = −1` has no gaps
  whatever the size of the second block, so the condition on the sizes is needed. For the split `3 + 2`, no gaps in
  the sense of this section and in the sense of `spacetime_ruler_gap_free` hold for the same `f`.

What is not formalised. The family `splitRuler f` is put in. A ruler that treats the places of each block alike and
gives every step inside a block the value `2` agrees with one of the family on the grid: `spacetime_ruler_forced`
shows this on the steps for the split `3 + 2`, and for the other splits it is by hand. If the steps of one block are
given the value `−2` in place of `2`, the same calculation gives, for blocks of at least two places, no gaps exactly
when `f = 0` and the sizes differ by one (by hand), so the result needs the steps of both blocks to have the same
sign. With three blocks there are more rulers with no gaps, for instance for the sizes `k`, `2` and `3` with any `k`
(by hand).

Nothing here says why a physical theory should ask for a ruler with no gaps, and the statements were written after
the answer was known. -/

section SplitRuler

/-- The ruler `splitRuler f` on lists of whole numbers on `m + n` places, `m` in a first block and `n` in a second. A
list is given by its two blocks `a` and `b`. The overlap of the lists `(a, b)` and `(a', b')` is the plain overlap
`∑ aᵢ a'ᵢ + ∑ bⱼ b'ⱼ` plus `f` times the product of the sums of the two first blocks. -/
def splitRuler {m n : ℕ} (f : ℤ) (a : Fin m → ℤ) (b : Fin n → ℤ) (a' : Fin m → ℤ) (b' : Fin n → ℤ) : ℤ :=
  (∑ i, a i * a' i) + (∑ j, b j * b' j) + f * ((∑ i, a i) * ∑ i, a' i)

/-- The ruler `splitRuler f` has no gaps on the grid of the lists whose entries add up to `0`: for every list
`(c, d)` of whole numbers there is a list `(a, b)` of the grid whose overlap with each list `(a', b')` of the grid is
`∑ cᵢ a'ᵢ + ∑ dⱼ b'ⱼ`. -/
def SplitGapFree (m n : ℕ) (f : ℤ) : Prop :=
  ∀ (c : Fin m → ℤ) (d : Fin n → ℤ), ∃ (a : Fin m → ℤ) (b : Fin n → ℤ),
    (∑ i, a i) + ∑ j, b j = 0 ∧
      ∀ (a' : Fin m → ℤ) (b' : Fin n → ℤ), (∑ i, a' i) + ∑ j, b' j = 0 →
        splitRuler f a b a' b' = (∑ i, c i * a' i) + ∑ j, d j * b' j

/-- The first three of five places: the first block of the split `3 + 2`. -/
def fiveFirst : Fin 3 → Fin 5 := ![0, 1, 2]

/-- The last two of five places: the second block of the split `3 + 2`. -/
def fiveLast : Fin 2 → Fin 5 := ![3, 4]

/-- **The overlap is the same in either order.** For every `f` the ruler `splitRuler f` gives two lists the same
overlap in either order. -/
theorem split_ruler_symm {m n : ℕ} (f : ℤ) (a a' : Fin m → ℤ) (b b' : Fin n → ℤ) :
    splitRuler f a b a' b' = splitRuler f a' b' a b := by
  have e1 : ∑ i, a i * a' i = ∑ i, a' i * a i := Finset.sum_congr rfl fun i _ => mul_comm _ _
  have e2 : ∑ j, b j * b' j = ∑ j, b' j * b j := Finset.sum_congr rfl fun j _ => mul_comm _ _
  unfold splitRuler
  linear_combination e1 + e2

/-- **Inside the blocks every ruler of the family is the plain one.** If the first block of the second list adds up
to `0`, the overlap under `splitRuler f` is the plain overlap `∑ aᵢ a'ᵢ + ∑ bⱼ b'ⱼ`, whatever `f`. A step inside a
block is such a second list: it has one entry `1` and one entry `−1` in the same block and `0` elsewhere. -/
theorem split_ruler_inside {m n : ℕ} (f : ℤ) (a a' : Fin m → ℤ) (b b' : Fin n → ℤ) (h : ∑ i, a' i = 0) :
    splitRuler f a b a' b' = (∑ i, a i * a' i) + ∑ j, b j * b' j := by
  unfold splitRuler
  linear_combination f * (∑ i, a i) * h

/-- **For the split `3 + 2` the ruler is the one of the last section.** For two lists `x`, `y` of five whole numbers,
`splitRuler f` on their first three entries and their last two is `fiveRuler f x y`. -/
theorem split_ruler_five (f : ℤ) (x y : Fin 5 → ℤ) :
    splitRuler f (fun i => x (fiveFirst i)) (fun j => x (fiveLast j)) (fun i => y (fiveFirst i))
      (fun j => y (fiveLast j)) = fiveRuler f x y := by
  have hs : fiveFirst 0 = 0 ∧ fiveFirst 1 = 1 ∧ fiveFirst 2 = 2 ∧ fiveLast 0 = 3 ∧ fiveLast 1 = 4 := by
    decide +kernel
  obtain ⟨s0, s1, s2, s3, s4⟩ := hs
  simp only [splitRuler, fiveRuler, Fin.sum_univ_five, Fin.sum_univ_three, Fin.sum_univ_two]
  rw [s0, s1, s2, s3, s4]
  ring

/-- If `a i = c i + s` at each of `k` places, then `∑ a = ∑ c + k s`. -/
private theorem sum_shifted {k : ℕ} (c a : Fin k → ℤ) (s : ℤ) (ha : ∀ i, a i = c i + s) :
    ∑ i, a i = (∑ i, c i) + k * s := by
  have h1 : ∑ i, a i = ∑ i, (c i + s) := Finset.sum_congr rfl fun i _ => ha i
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- If `a i = c i + s` at each place, then the plain overlap of `a` with a list `x` is that of `c` with `x` plus `s`
times the sum of `x`. -/
private theorem sum_shifted_mul {k : ℕ} (c a x : Fin k → ℤ) (s : ℤ) (ha : ∀ i, a i = c i + s) :
    ∑ i, a i * x i = (∑ i, c i * x i) + s * ∑ i, x i := by
  have e1 : ∑ i, s * x i = s * ∑ i, x i := (Finset.mul_sum _ _ _).symm
  have e2 : ∑ i, a i * x i = ∑ i, (c i * x i + s * x i) :=
    Finset.sum_congr rfl fun i _ => by rw [ha i, add_mul]
  rw [e2, Finset.sum_add_distrib, e1]

/-- A list with the whole number `r` at one of `k` places and `0` at the others: its entries add up to `r`, and its
plain overlap with a list `x` is the entry of `x` at that place times `r`. -/
private theorem unit_list {k : ℕ} (i : Fin k) (r : ℤ) :
    ∃ u : Fin k → ℤ, (∑ l, u l) = r ∧ ∀ x : Fin k → ℤ, (∑ l, x l * u l) = x i * r := by
  obtain ⟨u, hu⟩ : ∃ u : Fin k → ℤ, ∀ l, u l = if l = i then r else 0 := ⟨_, fun _ => rfl⟩
  refine ⟨u, ?_, fun x => ?_⟩
  · have h1 : ∑ l, u l = ∑ l, if l = i then r else 0 := Finset.sum_congr rfl fun l _ => hu l
    rw [h1, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
  · have h1 : ∑ l, x l * u l = ∑ l, if l = i then x l * r else 0 := Finset.sum_congr rfl fun l _ => by
      rw [hu l]
      by_cases h : l = i
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    rw [h1, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]

/-- **No gaps exactly when `m + n + f m n` is `1` or `−1`.** Let both blocks have at least one place. The ruler
`splitRuler f` has no gaps on the grid of the lists of `m + n` whole numbers that add up to `0` exactly when
`m + n + f m n` is `1` or `−1`. In the proof, with `D = m + n + f m n`, a list `(c, d)` is matched by the list with
entries `cᵢ + T − f S` and `dⱼ + T`, where `S = D (n ∑c − m ∑d)` and `T = −D (∑c + (1 + m f) ∑d)`; and a match for
the list with `1` at one place of the first block and `0` elsewhere gives a whole number `β` with `−β D = 1`. -/
theorem split_gap_free_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (f : ℤ) :
    SplitGapFree m n f ↔ ((m : ℤ) + n + f * m * n = 1 ∨ (m : ℤ) + n + f * m * n = -1) := by
  constructor
  · intro hG
    obtain ⟨i₀⟩ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    obtain ⟨j₀⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨c, hc1, -⟩ := unit_list i₀ 1
    obtain ⟨d, hd⟩ : ∃ d : Fin n → ℤ, ∀ j, d j = 0 := ⟨_, fun _ => rfl⟩
    have hd0 : ∀ y : Fin n → ℤ, ∑ j, d j * y j = 0 := fun y =>
      Finset.sum_eq_zero fun j _ => by rw [hd j, zero_mul]
    obtain ⟨a, b, h0, hov⟩ := hG c d
    obtain ⟨w, hw1, hwx⟩ := unit_list j₀ (-1)
    have key1 : ∀ i, a i = c i + (b j₀ - f * ∑ k, a k) := by
      intro i
      obtain ⟨u, hu1, hux⟩ := unit_list i 1
      have h := hov u w (by linear_combination hu1 + hw1)
      unfold splitRuler at h
      rw [hux a, hwx b, hu1, hux c, hd0 w] at h
      linear_combination h
    have key2 : ∀ j, b j = b j₀ := by
      intro j
      obtain ⟨u, hu1, hux⟩ := unit_list i₀ 1
      obtain ⟨w', hw1', hwx'⟩ := unit_list j (-1)
      have h := hov u w' (by linear_combination hu1 + hw1')
      unfold splitRuler at h
      rw [hux a, hwx' b, hu1, hux c, hd0 w'] at h
      linear_combination key1 i₀ - h
    have hA := sum_shifted c a (b j₀ - f * ∑ k, a k) key1
    have hB : ∑ j, b j = n * b j₀ := by
      have h1 : ∑ j, b j = ∑ _j : Fin n, b j₀ := Finset.sum_congr rfl fun j _ => key2 j
      rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    obtain ⟨D, hD⟩ : ∃ D : ℤ, D = (m : ℤ) + n + f * m * n := ⟨_, rfl⟩
    rw [← hD]
    have hkey : -(b j₀) * D = 1 := by
      linear_combination hA + hc1 - (1 + (m : ℤ) * f) * h0 + (1 + (m : ℤ) * f) * hB - b j₀ * hD
    have hne : D ≠ 0 := fun hz => by
      rw [hz, mul_zero] at hkey
      omega
    have h1 := Int.le_of_dvd one_pos (Dvd.intro_left (-(b j₀)) hkey)
    have h2 := Int.le_of_dvd one_pos (Dvd.intro_left (b j₀) (show b j₀ * -D = 1 by linear_combination hkey))
    omega
  · intro hD c d
    have hsq : ((m : ℤ) + n + f * m * n) * ((m : ℤ) + n + f * m * n) = 1 := by
      rcases hD with h | h
      · linear_combination ((m : ℤ) + n + f * m * n + 1) * h
      · linear_combination ((m : ℤ) + n + f * m * n - 1) * h
    obtain ⟨S, hS⟩ : ∃ S : ℤ, S = ((m : ℤ) + n + f * m * n) * (n * ∑ i, c i - m * ∑ j, d j) := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T : ℤ,
        T = -(((m : ℤ) + n + f * m * n) * ((∑ i, c i) + (1 + m * f) * ∑ j, d j)) := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a : Fin m → ℤ, ∀ i, a i = c i + (T - f * S) := ⟨_, fun _ => rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin n → ℤ, ∀ j, b j = d j + T := ⟨_, fun _ => rfl⟩
    have hA : ∑ i, a i = S := by
      rw [sum_shifted c a (T - f * S) ha]
      linear_combination (m : ℤ) * hT - (1 + (m : ℤ) * f) * hS - (∑ i, c i) * hsq
    have hB : (∑ i, a i) + ∑ j, b j = 0 := by
      rw [sum_shifted c a (T - f * S) ha, sum_shifted d b T hb]
      linear_combination ((m : ℤ) + n) * hT - (m : ℤ) * f * hS - ((∑ i, c i) + ∑ j, d j) * hsq
    refine ⟨a, b, hB, fun a' b' h' => ?_⟩
    unfold splitRuler
    rw [sum_shifted_mul c a a' (T - f * S) ha, sum_shifted_mul d b b' T hb, hA]
    linear_combination T * h'

/-- **With both blocks of at least two places, `m + n + f m n = ±1` only for `2 + 3` and `f = −1`.** For whole
numbers `m, n ≥ 2` and a whole number `f`, the number `m + n + f m n` is `1` or `−1` exactly when the sizes are `2`
and `3`, in either order, and `f = −1`. -/
theorem split_gap_free_arith {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (f : ℤ) :
    ((m : ℤ) + n + f * m * n = 1 ∨ (m : ℤ) + n + f * m * n = -1) ↔
      ((m = 2 ∧ n = 3) ∨ (m = 3 ∧ n = 2)) ∧ f = -1 := by
  constructor
  · intro h
    have hM : (2 : ℤ) ≤ m := by exact_mod_cast hm
    have hN : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have hP : 0 ≤ (m : ℤ) * n := mul_nonneg (by linarith) (by linarith)
    have hQ : 0 ≤ (m : ℤ) * n - 2 * m - 2 * n + 4 :=
      (mul_nonneg (by linarith : (0 : ℤ) ≤ (m : ℤ) - 2) (by linarith : (0 : ℤ) ≤ (n : ℤ) - 2)).trans_eq (by ring)
    rcases lt_trichotomy f (-1) with hf | rfl | hf
    · exfalso
      have h2 : 0 ≤ -2 * ((m : ℤ) * n) - f * m * n :=
        (mul_nonneg (by omega : (0 : ℤ) ≤ -2 - f) hP).trans_eq (by ring)
      rcases h with h | h
      · linarith
      · linarith
    · rcases h with h | h
      · exfalso
        have h' : (m : ℤ) * n = m + n - 1 := by linear_combination -h
        linarith
      · have h' : (m : ℤ) * n = m + n + 1 := by linear_combination -h
        have hs : (m : ℤ) + n ≤ 5 := by linarith
        have hm' : m = 2 ∨ m = 3 := by omega
        have hn' : n = 2 ∨ n = 3 := by omega
        rcases hm' with rfl | rfl <;> rcases hn' with rfl | rfl
        · norm_num at h
        · exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
        · exact ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩
        · norm_num at h
    · exfalso
      have h2 : 0 ≤ f * (m : ℤ) * n := mul_nonneg (mul_nonneg (by omega) (by linarith)) (by linarith)
      rcases h with h | h
      · linarith
      · linarith
  · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩
    · right
      norm_num
    · right
      norm_num

/-- **Among the splits into two blocks of at least two places, only `2 + 3` has a ruler with no gaps.** Let
`m, n ≥ 2`. The ruler `splitRuler f` has no gaps on the grid of the lists of `m + n` whole numbers that add up to `0`
exactly when the sizes are `2` and `3`, in either order, and `f = −1`. By `split_ruler_five`, for `3 + 2` this is the
ruler `fiveRuler (−1)` of `spacetime_frame_ruler`. -/
theorem split_gap_free_two_three {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (f : ℤ) :
    SplitGapFree m n f ↔ ((m = 2 ∧ n = 3) ∨ (m = 3 ∧ n = 2)) ∧ f = -1 :=
  (split_gap_free_iff (by omega) (by omega) f).trans (split_gap_free_arith hm hn f)

/-- **A block of one place always has a ruler with no gaps.** If the first block has one place and the second at
least one, the ruler `splitRuler (−1)` has no gaps. So the condition in `split_gap_free_two_three` that both blocks
have at least two places cannot be dropped. -/
theorem split_gap_free_one {n : ℕ} (hn : 0 < n) : SplitGapFree 1 n (-1) :=
  (split_gap_free_iff (m := 1) Nat.one_pos hn (-1)).mpr (Or.inl (by push_cast; ring))

/-- **For the split `3 + 2` the two senses of no gaps agree.** The ruler `splitRuler f` has no gaps on the grid of
the split `3 + 2`, in the sense of `SplitGapFree`, exactly when every list of four whole numbers is the list of
overlaps under `fiveRuler f` of some whole-number combination of the four steps `fiveSteps` with the four steps, the
sense of `spacetime_ruler_gap_free`. Both hold exactly for `f = −1`. -/
theorem split_gap_free_five (f : ℤ) :
    SplitGapFree 3 2 f ↔
      (∀ r₀ r₁ r₂ r₃ : ℤ, ∃ m₀ m₁ m₂ m₃ : ℤ,
        fiveRuler f (fiveComb m₀ m₁ m₂ m₃) (fiveSteps 0) = r₀ ∧
          fiveRuler f (fiveComb m₀ m₁ m₂ m₃) (fiveSteps 1) = r₁ ∧
          fiveRuler f (fiveComb m₀ m₁ m₂ m₃) (fiveSteps 2) = r₂ ∧
          fiveRuler f (fiveComb m₀ m₁ m₂ m₃) (fiveSteps 3) = r₃) :=
  ⟨fun h => (spacetime_ruler_gap_free f).mpr
      ((split_gap_free_two_three (m := 3) (n := 2) (by norm_num) (by norm_num) f).mp h).2,
    fun h => (split_gap_free_two_three (m := 3) (n := 2) (by norm_num) (by norm_num) f).mpr
      ⟨Or.inr ⟨rfl, rfl⟩, (spacetime_ruler_gap_free f).mp h⟩⟩

end SplitRuler

/-! ### The corner `(1, 1, 1, 3)` is the direction of time for which the grid is spread widest

In the grid of whole-number spacetime points of `spacetime_frame_ruler`, a list `t` of negative value under `stForm`
is a direction of time. An observer who moves along `t` measures a list `p` by the square of its ordinary length:
the value of the part of `p` at right angles to `t` minus the value of the part along `t`, which is
`p·p + 2 (p·t)² / (−t·t)` with `·` the overlap `stForm` (textbook). The spacing of the grid for `t` is the smallest
squared length of a nonzero whole-number list, and it depends on `t`. This section finds the whole-number direction
of time with the largest spacing:

* `spacetime_mirror_keeps`: the mirror in a list of value `2` keeps the ruler and the squared lengths, and applied
  twice it changes nothing.
* `spacetime_corner_spacing`, `spacetime_corner_shortest`: for the corner `(1, 1, 1, 3)` the spacing is `4/3`, and
  exactly eighteen lists have that squared length: the six faces and the three lists of value `0` of the cell of
  `spacetime_cell`, and their negatives.
* `spacetime_corner_widest`, `spacetime_spacing_bound`: for the corner every nonzero list has squared length at
  least `4/3`, and for every whole-number direction of time some nonzero list has squared length at most `4/3`.
* `spacetime_spacing_unique`: a whole-number direction of time with spacing `4/3` is carried by finitely many mirrors
  in lists of value `2` to a positive multiple of the corner, up to the signs of its entries.

The lengths are cleared of the division: `stLength t p` is `−t·t` times the squared length. The last two results are
proved by a descent on `t₃²`. If `|t₃| < |t₀| + |t₁| + |t₂|`, the mirror in the list of the signs of the entries of
`t` makes `|t₃|` smaller. Otherwise one of the unit lists `(1, 0, 0, 0)`, `(0, 1, 0, 0)` and `(0, 0, 1, 0)`, the one
at the smallest of `|t₀|`, `|t₁|` and `|t₂|`, has squared length at most `4/3`, with equality only if
`|t₀| = |t₁| = |t₂|` and `|t₃| = 3 |t₀|`.

What is not formalised. The statements are about whole-number directions of time and so, by scaling, about
directions with fractional entries. For every real direction of time the result is a published theorem: the largest
spacing is `4/3`, and it is reached at one point up to the symmetries of the grid, the corner `(1, 1, 1, 3)`
(C. Bavard, Comment. Math. Helv. 82 (2007), 39–60, Théorème 1 and its proof; with the squared lengths of the corner
the grid is the lattice `Λ₄` of his arXiv:1411.2142, §4.7). Neither paper mentions the Standard Model. That the
squared length is positive for nonzero lists, and that a change of sign of one entry is a mirror too, are not
formalised. The corner is the list of the charges `6Y` (`spacetime_frame`); eighteen counts lists of charges and not
families. Nothing here says why a physical theory should ask for the widest spacing, and the statements were written
after the answer was known. -/

section WidestSpacing

/-- `−t·t` times the squared length of the list `p` for an observer who moves along the direction of time `t`:
`(p·p)(−t·t) + 2 (t·p)²`, with `·` the overlap `stForm`. The squared length `p·p + 2 (t·p)² / (−t·t)` is the value
of the part of `p` at right angles to `t` minus the value of the part along `t` (textbook). -/
def stLength (t p : Fin 4 → ℤ) : ℤ := stForm p p * (-(stForm t t)) + 2 * (stForm t p * stForm t p)

/-- The mirror in a list `v` of value `2` under `stForm`: it takes `x` to `x − (x·v) v`. This is the mirror
`x ↦ x − 2 (x·v)/(v·v) v` of `spacetime_mirror`. -/
def stMirror (v x : Fin 4 → ℤ) (i : Fin 4) : ℤ := x i - stForm x v * v i

/-- The mirrors in the lists of `vs`, applied to `t` one after another, the first of the lists first. -/
def stMirrors (vs : List (Fin 4 → ℤ)) (t : Fin 4 → ℤ) : Fin 4 → ℤ :=
  vs.foldl (fun (x v : Fin 4 → ℤ) => stMirror v x) t

/-- The direction of time `t` spreads the grid at least as wide as the corner `(1, 1, 1, 3)` does
(`spacetime_corner_widest`): every nonzero whole-number list has squared length at least `4/3` for `t`. Without
division: `4 (−t·t) ≤ 3 stLength t p`. -/
def StWidest (t : Fin 4 → ℤ) : Prop := ∀ p : Fin 4 → ℤ, p ≠ 0 → 4 * (-(stForm t t)) ≤ 3 * stLength t p

/-- The overlap is the same in either order. -/
private theorem stForm_comm (x y : Fin 4 → ℤ) : stForm x y = stForm y x := by
  simp only [stForm]
  ring

/-- A mirror in a list of value `2` keeps the overlap. -/
private theorem stMirror_form (v x y : Fin 4 → ℤ) (hv : stForm v v = 2) :
    stForm (stMirror v x) (stMirror v y) = stForm x y := by
  have hv' : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 - v 3 * v 3 = 2 := hv
  simp only [stMirror, stForm]
  linear_combination ((x 0 * v 0 + x 1 * v 1 + x 2 * v 2 - x 3 * v 3) *
    (y 0 * v 0 + y 1 * v 1 + y 2 * v 2 - y 3 * v 3)) * hv'

/-- A mirror in a list of value `2`, applied twice, changes nothing. -/
private theorem stMirror_invol (v x : Fin 4 → ℤ) (hv : stForm v v = 2) : stMirror v (stMirror v x) = x := by
  have hv' : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 - v 3 * v 3 = 2 := hv
  funext i
  simp only [stMirror, stForm]
  linear_combination ((x 0 * v 0 + x 1 * v 1 + x 2 * v 2 - x 3 * v 3) * v i) * hv'

/-- A mirror keeps the list of zeros. -/
private theorem stMirror_zero (v : Fin 4 → ℤ) : stMirror v 0 = 0 := by
  funext i
  simp only [stMirror, stForm, Pi.zero_apply]
  ring

/-- A mirror in a list of value `2` takes a nonzero list to a nonzero list. -/
private theorem stMirror_ne_zero (v p : Fin 4 → ℤ) (hv : stForm v v = 2) (hp : p ≠ 0) : stMirror v p ≠ 0 := by
  intro h
  apply hp
  have h2 := stMirror_invol v p hv
  rw [h, stMirror_zero] at h2
  exact h2.symm

/-- A mirror in a list of value `2` keeps the cleared lengths. -/
private theorem stLength_mirror (v t p : Fin 4 → ℤ) (hv : stForm v v = 2) :
    stLength (stMirror v t) (stMirror v p) = stLength t p := by
  simp only [stLength]
  rw [stMirror_form v p p hv, stMirror_form v t t hv, stMirror_form v t p hv]

/-- A mirror in a list of value `2` keeps the property `StWidest`. -/
private theorem widest_mirror (v t : Fin 4 → ℤ) (hv : stForm v v = 2) (hw : StWidest t) :
    StWidest (stMirror v t) := by
  intro p hp
  have h := hw (stMirror v p) (stMirror_ne_zero v p hv hp)
  have e1 := stLength_mirror v (stMirror v t) p hv
  rw [stMirror_invol v t hv] at e1
  rw [stMirror_form v t t hv, ← e1]
  exact h

/-- **A mirror in a list of value `2` keeps the ruler and the lengths.** Let `v` be a list of four whole numbers of
value `2` under `stForm`, and `stMirror v` the mirror `x ↦ x − (x·v) v`. It keeps the overlap of two lists; applied
twice it changes nothing; it keeps the cleared length `stLength t p` when the direction of time `t` and the list `p`
are both moved; and a direction of time spreads the grid as wide as the corner does (`StWidest`) exactly when its
image does. By `spacetime_mirror` the mirror takes whole-number lists to whole-number lists. -/
theorem spacetime_mirror_keeps (v : Fin 4 → ℤ) (hv : stForm v v = 2) :
    (∀ x y : Fin 4 → ℤ, stForm (stMirror v x) (stMirror v y) = stForm x y) ∧
      (∀ x : Fin 4 → ℤ, stMirror v (stMirror v x) = x) ∧
      (∀ t p : Fin 4 → ℤ, stLength (stMirror v t) (stMirror v p) = stLength t p) ∧
      ∀ t : Fin 4 → ℤ, StWidest (stMirror v t) ↔ StWidest t := by
  refine ⟨fun x y => stMirror_form v x y hv, fun x => stMirror_invol v x hv,
    fun t p => stLength_mirror v t p hv, fun t => ⟨fun h => ?_, widest_mirror v t hv⟩⟩
  have h2 := widest_mirror v (stMirror v t) hv h
  rw [stMirror_invol v t hv] at h2
  exact h2

/-- Half the cleared length of the list `(a, b, c, d)` for the corner `(1, 1, 1, 3)` (`stLength_corner`):
`3 (a² + b² + c² − d²) + (a + b + c − 3d)²`. -/
private def wideVal (a b c d : ℤ) : ℤ :=
  3 * (a * a + b * b + c * c - d * d) + (a + b + c - 3 * d) * (a + b + c - 3 * d)

/-- The last two of the eighteen lists of `wide_table`. -/
private def WideLast (a b c d : ℤ) : Prop :=
  (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨ (a = 0 ∧ b = 0 ∧ c = -1 ∧ d = -1)

private instance (a b c d : ℤ) : Decidable (WideLast a b c d) := by
  unfold WideLast; infer_instance

/-- The last six of the eighteen lists of `wide_table`. -/
private def WideFourth (a b c d : ℤ) : Prop :=
  (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨ (a = -1 ∧ b = 0 ∧ c = 0 ∧ d = -1) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨
    (a = 0 ∧ b = -1 ∧ c = 0 ∧ d = -1) ∨ WideLast a b c d

private instance (a b c d : ℤ) : Decidable (WideFourth a b c d) := by
  unfold WideFourth; infer_instance

/-- The last ten of the eighteen lists of `wide_table`. -/
private def WideThird (a b c d : ℤ) : Prop :=
  (a = -1 ∧ b = 0 ∧ c = -1 ∧ d = -1) ∨ (a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨ (a = -1 ∧ b = -1 ∧ c = 0 ∧ d = -1) ∨
    (a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨ WideFourth a b c d

private instance (a b c d : ℤ) : Decidable (WideThird a b c d) := by
  unfold WideThird; infer_instance

/-- The last fourteen of the eighteen lists of `wide_table`. -/
private def WideSecond (a b c d : ℤ) : Prop :=
  (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨ (a = 0 ∧ b = 0 ∧ c = -1 ∧ d = 0) ∨ (a = 0 ∧ b = -1 ∧ c = -1 ∧ d = -1) ∨
    (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨ WideThird a b c d

private instance (a b c d : ℤ) : Decidable (WideSecond a b c d) := by
  unfold WideSecond; infer_instance

/-- The eighteen lists of `wide_table`. -/
private def WideLists (a b c d : ℤ) : Prop :=
  (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = -1 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨
    (a = 0 ∧ b = -1 ∧ c = 0 ∧ d = 0) ∨ WideSecond a b c d

private instance (a b c d : ℤ) : Decidable (WideLists a b c d) := by
  unfold WideLists; infer_instance

/-- What `wide_table` concludes. -/
private def WideEnd (a b c d : ℤ) : Prop :=
  (wideVal a b c d ≤ 3 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∧ (wideVal a b c d = 4 ↔ WideLists a b c d)

private instance (a b c d : ℤ) : Decidable (WideEnd a b c d) := by
  unfold WideEnd; infer_instance

private theorem wide_rows : ∀ a ∈ Finset.Icc (-1 : ℤ) 1, ∀ b ∈ Finset.Icc (-1 : ℤ) 1,
    ∀ c ∈ Finset.Icc (-1 : ℤ) 1, ∀ d ∈ Finset.Icc (-1 : ℤ) 1, WideEnd a b c d := by
  decide +kernel

/-- Four whole numbers between `−1` and `1`: the value `wideVal` is at most `3` only for the list of zeros, and it is
`4` exactly for eighteen of the lists. -/
private theorem wide_table : ∀ a ∈ Finset.Icc (-1 : ℤ) 1, ∀ b ∈ Finset.Icc (-1 : ℤ) 1,
    ∀ c ∈ Finset.Icc (-1 : ℤ) 1, ∀ d ∈ Finset.Icc (-1 : ℤ) 1,
      (wideVal a b c d ≤ 3 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∧ (wideVal a b c d = 4 ↔
        (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = -1 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨
          (a = 0 ∧ b = -1 ∧ c = 0 ∧ d = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨ (a = 0 ∧ b = 0 ∧ c = -1 ∧ d = 0) ∨
          (a = 0 ∧ b = -1 ∧ c = -1 ∧ d = -1) ∨ (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨
          (a = -1 ∧ b = 0 ∧ c = -1 ∧ d = -1) ∨ (a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨
          (a = -1 ∧ b = -1 ∧ c = 0 ∧ d = -1) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
          (a = -1 ∧ b = 0 ∧ c = 0 ∧ d = -1) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨ (a = 0 ∧ b = -1 ∧ c = 0 ∧ d = -1) ∨
          (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨ (a = 0 ∧ b = 0 ∧ c = -1 ∧ d = -1)) :=
  wide_rows

/-- A list whose value `wideVal` is at most `4` has all its entries between `−1` and `1`. -/
private theorem wide_box (a b c d : ℤ) (h : wideVal a b c d ≤ 4) :
    a ∈ Finset.Icc (-1 : ℤ) 1 ∧ b ∈ Finset.Icc (-1 : ℤ) 1 ∧ c ∈ Finset.Icc (-1 : ℤ) 1 ∧
      d ∈ Finset.Icc (-1 : ℤ) 1 := by
  have h' : 3 * (a * a + b * b + c * c - d * d) + (a + b + c - 3 * d) * (a + b + c - 3 * d) ≤ 4 := h
  have b0 := sq_lt_four (t := a) (by
    linarith [sq_nonneg (2 * d - a - b - c), sq_nonneg (5 * b - a - c), sq_nonneg (4 * c - a)])
  have b1 := sq_lt_four (t := b) (by
    linarith [sq_nonneg (2 * d - a - b - c), sq_nonneg (5 * a - b - c), sq_nonneg (4 * c - b)])
  have b2 := sq_lt_four (t := c) (by
    linarith [sq_nonneg (2 * d - a - b - c), sq_nonneg (5 * b - a - c), sq_nonneg (4 * a - c)])
  have b3 := sq_lt_four (t := d) (by
    linarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c), sq_nonneg (2 * (a + b + c) - 3 * d)])
  exact ⟨Finset.mem_Icc.2 b0, Finset.mem_Icc.2 b1, Finset.mem_Icc.2 b2, Finset.mem_Icc.2 b3⟩

/-- The cleared length for the corner `(1, 1, 1, 3)` is twice `wideVal`. -/
private theorem stLength_corner (p : Fin 4 → ℤ) :
    stLength stCorner p = 2 * wideVal (p 0) (p 1) (p 2) (p 3) := by
  have hcc : stForm stCorner stCorner = -6 := by decide +kernel
  have hpp : stForm p p = p 0 * p 0 + p 1 * p 1 + p 2 * p 2 - p 3 * p 3 := rfl
  have hcp : stForm stCorner p = p 0 + p 1 + p 2 - 3 * p 3 := by
    rw [stForm_comm stCorner p, stForm_eval p stCorner 1 1 1 3 (by decide +kernel)]
    ring
  simp only [stLength, wideVal]
  rw [hcc, hpp, hcp]
  ring

/-- A list with a nonzero entry is not the list of zeros. -/
private theorem ne_zero_of_entry (p : Fin 4 → ℤ) (i : Fin 4) (h : p i ≠ 0) : p ≠ 0 :=
  fun hp => h (congrFun hp i)

/-- A list whose four entries are zero is the list of zeros. -/
private theorem eq_zero_of_entries (p : Fin 4 → ℤ) (h0 : p 0 = 0) (h1 : p 1 = 0) (h2 : p 2 = 0)
    (h3 : p 3 = 0) : p = 0 := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- **For the corner `(1, 1, 1, 3)` the grid has spacing `4/3`.** Let `p` be a list of four whole numbers. If `p` is
not the list of zeros, its cleared length `stLength stCorner p` for the corner is at least `8`; the corner has value
`−6`, so the squared length of `p` is at least `8/6 = 4/3`. The cleared length is `8` exactly for eighteen lists:
`±(1, 0, 0, 0)`, `±(0, 1, 0, 0)`, `±(0, 0, 1, 0)`, `±(0, 1, 1, 1)`, `±(1, 0, 1, 1)`, `±(1, 1, 0, 1)`,
`±(1, 0, 0, 1)`, `±(0, 1, 0, 1)` and `±(0, 0, 1, 1)`. Eighteen counts lists, not families. -/
theorem spacetime_corner_spacing (p : Fin 4 → ℤ) :
    (p ≠ 0 → 8 ≤ stLength stCorner p) ∧
      (stLength stCorner p = 8 ↔
        (p 0 = 1 ∧ p 1 = 0 ∧ p 2 = 0 ∧ p 3 = 0) ∨ (p 0 = -1 ∧ p 1 = 0 ∧ p 2 = 0 ∧ p 3 = 0) ∨
          (p 0 = 0 ∧ p 1 = 1 ∧ p 2 = 0 ∧ p 3 = 0) ∨ (p 0 = 0 ∧ p 1 = -1 ∧ p 2 = 0 ∧ p 3 = 0) ∨
          (p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 1 ∧ p 3 = 0) ∨ (p 0 = 0 ∧ p 1 = 0 ∧ p 2 = -1 ∧ p 3 = 0) ∨
          (p 0 = 0 ∧ p 1 = -1 ∧ p 2 = -1 ∧ p 3 = -1) ∨ (p 0 = 0 ∧ p 1 = 1 ∧ p 2 = 1 ∧ p 3 = 1) ∨
          (p 0 = -1 ∧ p 1 = 0 ∧ p 2 = -1 ∧ p 3 = -1) ∨ (p 0 = 1 ∧ p 1 = 0 ∧ p 2 = 1 ∧ p 3 = 1) ∨
          (p 0 = -1 ∧ p 1 = -1 ∧ p 2 = 0 ∧ p 3 = -1) ∨ (p 0 = 1 ∧ p 1 = 1 ∧ p 2 = 0 ∧ p 3 = 1) ∨
          (p 0 = 1 ∧ p 1 = 0 ∧ p 2 = 0 ∧ p 3 = 1) ∨ (p 0 = -1 ∧ p 1 = 0 ∧ p 2 = 0 ∧ p 3 = -1) ∨
          (p 0 = 0 ∧ p 1 = 1 ∧ p 2 = 0 ∧ p 3 = 1) ∨ (p 0 = 0 ∧ p 1 = -1 ∧ p 2 = 0 ∧ p 3 = -1) ∨
          (p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 1 ∧ p 3 = 1) ∨ (p 0 = 0 ∧ p 1 = 0 ∧ p 2 = -1 ∧ p 3 = -1)) := by
  rw [stLength_corner p]
  refine ⟨fun hp => ?_, fun h8 => ?_, fun hc => ?_⟩
  · by_contra hlt
    obtain ⟨m0, m1, m2, m3⟩ := wide_box (p 0) (p 1) (p 2) (p 3) (by omega)
    obtain ⟨z0, z1, z2, z3⟩ := (wide_table (p 0) m0 (p 1) m1 (p 2) m2 (p 3) m3).1 (by omega)
    exact hp (eq_zero_of_entries p z0 z1 z2 z3)
  · obtain ⟨m0, m1, m2, m3⟩ := wide_box (p 0) (p 1) (p 2) (p 3) (by omega)
    exact (wide_table (p 0) m0 (p 1) m1 (p 2) m2 (p 3) m3).2.1 (by omega)
  · have hr : (-1 ≤ p 0 ∧ p 0 ≤ 1) ∧ (-1 ≤ p 1 ∧ p 1 ≤ 1) ∧ (-1 ≤ p 2 ∧ p 2 ≤ 1) ∧ -1 ≤ p 3 ∧ p 3 ≤ 1 := by
      omega
    have h4 := (wide_table (p 0) (Finset.mem_Icc.2 hr.1) (p 1) (Finset.mem_Icc.2 hr.2.1) (p 2)
      (Finset.mem_Icc.2 hr.2.2.1) (p 3) (Finset.mem_Icc.2 hr.2.2.2)).2.2 hc
    linarith

/-- **The shortest lists at the corner are the faces and the lists of value `0` of the cell.** Each of the six lists
`cellFaces` and of the three lists `cellBase` of `spacetime_cell`, and each of their negatives, has cleared length
`8` for the corner `stCorner`, the smallest value of `spacetime_corner_spacing`; these are its eighteen lists. In the
reading of `spacetime_cell_family` the six faces are the lists of the quark doublet and the three reversed lists of
value `0` those of the anti-down quark (by hand). Eighteen counts lists of charges, not families. -/
theorem spacetime_corner_shortest :
    (∀ k : Fin 6, stLength stCorner (cellFaces k) = 8 ∧ stLength stCorner (-cellFaces k) = 8) ∧
      ∀ k : Fin 3, stLength stCorner (cellBase k) = 8 ∧ stLength stCorner (-cellBase k) = 8 := by
  decide +kernel

/-- **For the corner every nonzero list has squared length at least `4/3`.** The corner `stCorner = (1, 1, 1, 3)`
has the property `StWidest`: for every nonzero list `p` of four whole numbers, `4 (−t·t) ≤ 3 stLength t p` with `t`
the corner. By `spacetime_spacing_bound` no whole-number direction of time does better. -/
theorem spacetime_corner_widest : StWidest stCorner := by
  intro p hp
  have hcc : stForm stCorner stCorner = -6 := by decide +kernel
  have h8 := (spacetime_corner_spacing p).1 hp
  linarith

/-- If `x² + y² + z² < w²` with `x` and `w` at least `0`, then `x < w`. -/
private theorem lt_of_sq_sum_lt {x y z w : ℤ} (hx : 0 ≤ x) (hw : 0 ≤ w)
    (h : x * x + y * y + z * z < w * w) : x < w := by
  by_contra hc
  have hle : w ≤ x := not_lt.mp hc
  have h5 : 0 ≤ (x - w) * (x + w) := mul_nonneg (by linarith) (by linarith)
  linarith [mul_self_nonneg y, mul_self_nonneg z]

/-- The absolute value of a whole number is the number times a sign. -/
private theorem abs_as_sign (x : ℤ) : ∃ e : ℤ, e * e = 1 ∧ |x| = e * x := by
  rcases le_total 0 x with h | h
  · exact ⟨1, by norm_num, by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h]; ring⟩

/-- Inside the tent the smallest entry of space is small: if `0 ≤ c ≤ a`, `c ≤ b` and `a + b + c ≤ d`, then
`6c² ≤ d² − a² − b² − c²`. -/
private theorem tent_scalar (a b c d : ℤ) (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) (hd : a + b + c ≤ d) :
    6 * (c * c) ≤ d * d - a * a - b * b - c * c := by
  have h1 : 0 ≤ (d - a - b - c) * (d + a + b + c) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (a - c) * (b - c) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ c * (a - c) := mul_nonneg hc (by linarith)
  have h4 : 0 ≤ c * (b - c) := mul_nonneg hc (by linarith)
  linarith

/-- The case of equality in `tent_scalar`: if moreover `0 < d² − a² − b² − c² ≤ 6c²`, then `c` is positive,
`a = b = c` and `d = 3c`. -/
private theorem tent_equal (a b c d : ℤ) (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) (hd : a + b + c ≤ d)
    (hM : 0 < d * d - a * a - b * b - c * c) (h6 : d * d - a * a - b * b - c * c ≤ 6 * (c * c)) :
    0 < c ∧ a = c ∧ b = c ∧ d = 3 * c := by
  have h1 : 0 ≤ (d - a - b - c) * (d + a + b + c) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (a - c) * (b - c) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ c * (a - c) := mul_nonneg hc (by linarith)
  have h4 : 0 ≤ c * (b - c) := mul_nonneg hc (by linarith)
  have hcpos : 0 < c := by
    by_contra hn
    have hle : c ≤ 0 := not_lt.mp hn
    have h5 : 0 ≤ (0 - c) * c := mul_nonneg (by linarith) hc
    linarith
  have h1' : (d - a - b - c) * (d + a + b + c) = 0 := le_antisymm (by linarith) h1
  have h3' : c * (a - c) = 0 := le_antisymm (by linarith) h3
  have h4' : c * (b - c) = 0 := le_antisymm (by linarith) h4
  have ha : a = c := by
    rcases mul_eq_zero.mp h3' with h | h
    · omega
    · omega
  have hb : b = c := by
    rcases mul_eq_zero.mp h4' with h | h
    · omega
    · omega
  have hd' : d = 3 * c := by
    rcases mul_eq_zero.mp h1' with h | h
    · omega
    · omega
  exact ⟨hcpos, ha, hb, hd'⟩

/-- The cleared lengths of the three unit lists of space `(1, 0, 0, 0)`, `(0, 1, 0, 0)` and `(0, 0, 1, 0)`. -/
private theorem unit_lengths (t : Fin 4 → ℤ) :
    stLength t (cellFaces 0) = -(stForm t t) + 2 * (t 0 * t 0) ∧
      stLength t (cellFaces 1) = -(stForm t t) + 2 * (t 1 * t 1) ∧
      stLength t (cellFaces 2) = -(stForm t t) + 2 * (t 2 * t 2) := by
  have d0 : stForm (cellFaces 0) (cellFaces 0) = 1 := by decide +kernel
  have d1 : stForm (cellFaces 1) (cellFaces 1) = 1 := by decide +kernel
  have d2 : stForm (cellFaces 2) (cellFaces 2) = 1 := by decide +kernel
  have e0 := stForm_eval t (cellFaces 0) 1 0 0 0 (by decide +kernel)
  have e1 := stForm_eval t (cellFaces 1) 0 1 0 0 (by decide +kernel)
  have e2 := stForm_eval t (cellFaces 2) 0 0 1 0 (by decide +kernel)
  simp only [stLength]
  rw [d0, d1, d2, e0, e1, e2]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Inside the tent `|t₀| + |t₁| + |t₂| ≤ |t₃|`, one of the three unit lists of space has squared length at most
`4/3`: the one at the smallest of `|t₀|`, `|t₁|` and `|t₂|`. -/
private theorem tent_bound (t : Fin 4 → ℤ) (h : |t 0| + |t 1| + |t 2| ≤ |t 3|) :
    ∃ p : Fin 4 → ℤ, p ≠ 0 ∧ 3 * stLength t p ≤ 4 * (-(stForm t t)) := by
  have hN : stForm t t = t 0 * t 0 + t 1 * t 1 + t 2 * t 2 - t 3 * t 3 := rfl
  have a0 := abs_nonneg (t 0)
  have a1 := abs_nonneg (t 1)
  have a2 := abs_nonneg (t 2)
  have s0 := abs_mul_abs_self (t 0)
  have s1 := abs_mul_abs_self (t 1)
  have s2 := abs_mul_abs_self (t 2)
  have s3 := abs_mul_abs_self (t 3)
  obtain ⟨u0, u1, u2⟩ := unit_lengths t
  have c0 : |t 0| ≤ |t 1| → |t 0| ≤ |t 2| →
      ∃ p : Fin 4 → ℤ, p ≠ 0 ∧ 3 * stLength t p ≤ 4 * (-(stForm t t)) := by
    intro h1 h2
    have k := tent_scalar (|t 1|) (|t 2|) (|t 0|) (|t 3|) a0 h1 h2 (by linarith)
    refine ⟨cellFaces 0, ne_zero_of_entry (cellFaces 0) 0 (by decide +kernel), ?_⟩
    rw [u0, hN]
    linarith
  have c1 : |t 1| ≤ |t 0| → |t 1| ≤ |t 2| →
      ∃ p : Fin 4 → ℤ, p ≠ 0 ∧ 3 * stLength t p ≤ 4 * (-(stForm t t)) := by
    intro h1 h2
    have k := tent_scalar (|t 0|) (|t 2|) (|t 1|) (|t 3|) a1 h1 h2 (by linarith)
    refine ⟨cellFaces 1, ne_zero_of_entry (cellFaces 1) 1 (by decide +kernel), ?_⟩
    rw [u1, hN]
    linarith
  have c2 : |t 2| ≤ |t 0| → |t 2| ≤ |t 1| →
      ∃ p : Fin 4 → ℤ, p ≠ 0 ∧ 3 * stLength t p ≤ 4 * (-(stForm t t)) := by
    intro h1 h2
    have k := tent_scalar (|t 0|) (|t 1|) (|t 2|) (|t 3|) a2 h1 h2 (by linarith)
    refine ⟨cellFaces 2, ne_zero_of_entry (cellFaces 2) 2 (by decide +kernel), ?_⟩
    rw [u2, hN]
    linarith
  rcases le_total (|t 0|) (|t 1|) with h01 | h10
  · rcases le_total (|t 0|) (|t 2|) with h02 | h20
    · exact c0 h01 h02
    · exact c2 h20 (le_trans h20 h01)
  · rcases le_total (|t 1|) (|t 2|) with h12 | h21
    · exact c1 h10 h12
    · exact c2 (le_trans h21 h10) h21

/-- Inside the tent `|t₀| + |t₁| + |t₂| ≤ |t₃|`, a direction of time with the property `StWidest` has
`|t₀| = |t₁| = |t₂|` and `|t₃| = 3 |t₀|`. -/
private theorem tent_unique (t : Fin 4 → ℤ) (ht : stForm t t < 0) (h : |t 0| + |t 1| + |t 2| ≤ |t 3|)
    (hw : StWidest t) : ∃ c : ℤ, 0 < c ∧ |t 0| = c ∧ |t 1| = c ∧ |t 2| = c ∧ |t 3| = 3 * c := by
  have hN : stForm t t = t 0 * t 0 + t 1 * t 1 + t 2 * t 2 - t 3 * t 3 := rfl
  have a0 := abs_nonneg (t 0)
  have a1 := abs_nonneg (t 1)
  have a2 := abs_nonneg (t 2)
  have s0 := abs_mul_abs_self (t 0)
  have s1 := abs_mul_abs_self (t 1)
  have s2 := abs_mul_abs_self (t 2)
  have s3 := abs_mul_abs_self (t 3)
  obtain ⟨u0, u1, u2⟩ := unit_lengths t
  have w0 := hw (cellFaces 0) (ne_zero_of_entry (cellFaces 0) 0 (by decide +kernel))
  have w1 := hw (cellFaces 1) (ne_zero_of_entry (cellFaces 1) 1 (by decide +kernel))
  have w2 := hw (cellFaces 2) (ne_zero_of_entry (cellFaces 2) 2 (by decide +kernel))
  rw [u0] at w0
  rw [u1] at w1
  rw [u2] at w2
  rw [hN] at ht w0 w1 w2
  have c0 : |t 0| ≤ |t 1| → |t 0| ≤ |t 2| →
      ∃ c : ℤ, 0 < c ∧ |t 0| = c ∧ |t 1| = c ∧ |t 2| = c ∧ |t 3| = 3 * c := by
    intro h1 h2
    obtain ⟨hc, e1, e2, e3⟩ :=
      tent_equal (|t 1|) (|t 2|) (|t 0|) (|t 3|) a0 h1 h2 (by linarith) (by linarith) (by linarith)
    exact ⟨|t 0|, hc, rfl, e1, e2, e3⟩
  have c1 : |t 1| ≤ |t 0| → |t 1| ≤ |t 2| →
      ∃ c : ℤ, 0 < c ∧ |t 0| = c ∧ |t 1| = c ∧ |t 2| = c ∧ |t 3| = 3 * c := by
    intro h1 h2
    obtain ⟨hc, e0, e2, e3⟩ :=
      tent_equal (|t 0|) (|t 2|) (|t 1|) (|t 3|) a1 h1 h2 (by linarith) (by linarith) (by linarith)
    exact ⟨|t 1|, hc, e0, rfl, e2, e3⟩
  have c2 : |t 2| ≤ |t 0| → |t 2| ≤ |t 1| →
      ∃ c : ℤ, 0 < c ∧ |t 0| = c ∧ |t 1| = c ∧ |t 2| = c ∧ |t 3| = 3 * c := by
    intro h1 h2
    obtain ⟨hc, e0, e1, e3⟩ :=
      tent_equal (|t 0|) (|t 1|) (|t 2|) (|t 3|) a2 h1 h2 (by linarith) (by linarith) (by linarith)
    exact ⟨|t 2|, hc, e0, e1, rfl, e3⟩
  rcases le_total (|t 0|) (|t 1|) with h01 | h10
  · rcases le_total (|t 0|) (|t 2|) with h02 | h20
    · exact c0 h01 h02
    · exact c2 h20 (le_trans h20 h01)
  · rcases le_total (|t 1|) (|t 2|) with h12 | h21
    · exact c1 h10 h12
    · exact c2 (le_trans h21 h10) h21

/-- Outside the tent, `|t₃| < |t₀| + |t₁| + |t₂|`, the mirror in the list of the signs of the entries of a direction
of time `t` makes `t₃²` smaller. -/
private theorem tent_step (t : Fin 4 → ℤ) (ht : stForm t t < 0) (h : |t 3| < |t 0| + |t 1| + |t 2|) :
    ∃ v : Fin 4 → ℤ, stForm v v = 2 ∧ stMirror v t 3 * stMirror v t 3 < t 3 * t 3 := by
  have hN : stForm t t = t 0 * t 0 + t 1 * t 1 + t 2 * t 2 - t 3 * t 3 := rfl
  rw [hN] at ht
  choose v hv hu using fun i : Fin 4 => abs_as_sign (t i)
  have a0 := abs_nonneg (t 0)
  have a1 := abs_nonneg (t 1)
  have a2 := abs_nonneg (t 2)
  have a3 := abs_nonneg (t 3)
  have s0 := abs_mul_abs_self (t 0)
  have s1 := abs_mul_abs_self (t 1)
  have s2 := abs_mul_abs_self (t 2)
  have s3 := abs_mul_abs_self (t 3)
  have l0 : |t 0| < |t 3| := lt_of_sq_sum_lt (y := |t 1|) (z := |t 2|) a0 a3 (by linarith)
  have l1 : |t 1| < |t 3| := lt_of_sq_sum_lt (y := |t 0|) (z := |t 2|) a1 a3 (by linarith)
  have l2 : |t 2| < |t 3| := lt_of_sq_sum_lt (y := |t 0|) (z := |t 1|) a2 a3 (by linarith)
  have hvv : stForm v v = 2 := by
    have e : stForm v v = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 - v 3 * v 3 := rfl
    rw [e]
    linarith [hv 0, hv 1, hv 2, hv 3]
  have hm : stForm t v = |t 0| + |t 1| + |t 2| - |t 3| := by
    have e : stForm t v = t 0 * v 0 + t 1 * v 1 + t 2 * v 2 - t 3 * v 3 := rfl
    rw [e]
    linear_combination -hu 0 - hu 1 - hu 2 + hu 3
  have h3 : stMirror v t 3 = t 3 - stForm t v * v 3 := rfl
  have e : stMirror v t 3 * stMirror v t 3 = t 3 * t 3 - stForm t v * (2 * |t 3| - stForm t v) := by
    rw [h3]
    linear_combination (2 * stForm t v) * hu 3 + (stForm t v * stForm t v) * hv 3
  have hpos : 0 < stForm t v * (2 * |t 3| - stForm t v) := mul_pos (by linarith) (by linarith)
  refine ⟨v, hvv, ?_⟩
  rw [e]
  linarith

/-- The descent behind `spacetime_spacing_bound`, on a bound `n` for `t₃²`. -/
private theorem spacing_descent : ∀ (n : ℕ) (t : Fin 4 → ℤ), t 3 * t 3 ≤ (n : ℤ) → stForm t t < 0 →
    ∃ p : Fin 4 → ℤ, p ≠ 0 ∧ 3 * stLength t p ≤ 4 * (-(stForm t t)) := by
  intro n
  induction n with
  | zero =>
    intro t hn ht
    exfalso
    have hN : stForm t t = t 0 * t 0 + t 1 * t 1 + t 2 * t 2 - t 3 * t 3 := rfl
    have q0 := mul_self_nonneg (t 0)
    have q1 := mul_self_nonneg (t 1)
    have q2 := mul_self_nonneg (t 2)
    omega
  | succ n ih =>
    intro t hn ht
    by_cases h : |t 0| + |t 1| + |t 2| ≤ |t 3|
    · exact tent_bound t h
    · obtain ⟨v, hv, hlt⟩ := tent_step t ht (not_le.mp h)
      have ht' : stForm (stMirror v t) (stMirror v t) < 0 := by
        rw [stMirror_form v t t hv]
        exact ht
      obtain ⟨p, hp, hpl⟩ := ih (stMirror v t) (by omega) ht'
      refine ⟨stMirror v p, stMirror_ne_zero v p hv hp, ?_⟩
      have e1 := stLength_mirror v (stMirror v t) p hv
      rw [stMirror_invol v t hv] at e1
      rw [stMirror_form v t t hv] at hpl
      rw [e1]
      exact hpl

/-- The descent behind `spacetime_spacing_unique`, on a bound `n` for `t₃²`. -/
private theorem unique_descent : ∀ (n : ℕ) (t : Fin 4 → ℤ), t 3 * t 3 ≤ (n : ℤ) → stForm t t < 0 → StWidest t →
    ∃ vs : List (Fin 4 → ℤ), (∀ v ∈ vs, stForm v v = 2) ∧
      ∃ c : ℤ, 0 < c ∧ |stMirrors vs t 0| = c ∧ |stMirrors vs t 1| = c ∧ |stMirrors vs t 2| = c ∧
        |stMirrors vs t 3| = 3 * c := by
  intro n
  induction n with
  | zero =>
    intro t hn ht _
    exfalso
    have hN : stForm t t = t 0 * t 0 + t 1 * t 1 + t 2 * t 2 - t 3 * t 3 := rfl
    have q0 := mul_self_nonneg (t 0)
    have q1 := mul_self_nonneg (t 1)
    have q2 := mul_self_nonneg (t 2)
    omega
  | succ n ih =>
    intro t hn ht hw
    by_cases h : |t 0| + |t 1| + |t 2| ≤ |t 3|
    · obtain ⟨c, hc, e0, e1, e2, e3⟩ := tent_unique t ht h hw
      exact ⟨[], fun w hw' => absurd hw' List.not_mem_nil, c, hc, e0, e1, e2, e3⟩
    · obtain ⟨v, hv, hlt⟩ := tent_step t ht (not_le.mp h)
      have ht' : stForm (stMirror v t) (stMirror v t) < 0 := by
        rw [stMirror_form v t t hv]
        exact ht
      obtain ⟨vs, hvs, c, hc, e0, e1, e2, e3⟩ :=
        ih (stMirror v t) (by omega) ht' (widest_mirror v t hv hw)
      refine ⟨v :: vs, ?_, c, hc, e0, e1, e2, e3⟩
      intro w hw'
      rcases List.mem_cons.1 hw' with h' | h'
      · rw [h']
        exact hv
      · exact hvs w h'

/-- **No whole-number direction of time spreads the grid wider than the corner.** Let `t` be a list of four whole
numbers of negative value under `stForm`. Then some nonzero list `p` of whole numbers has squared length at most
`4/3` for `t`: `3 stLength t p ≤ 4 (−t·t)`. With `spacetime_corner_widest`, the largest spacing of the grid over the
whole-number directions of time is `4/3`, that of the corner `(1, 1, 1, 3)`. For all real directions of time this is
a theorem of Bavard (Comment. Math. Helv. 82 (2007), Théorème 1), which is not formalised here. -/
theorem spacetime_spacing_bound (t : Fin 4 → ℤ) (ht : stForm t t < 0) :
    ∃ p : Fin 4 → ℤ, p ≠ 0 ∧ 3 * stLength t p ≤ 4 * (-(stForm t t)) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = t 3 * t 3 :=
    ⟨(t 3 * t 3).toNat, Int.toNat_of_nonneg (mul_self_nonneg (t 3))⟩
  exact spacing_descent n t (le_of_eq hn.symm) ht

/-- **Only the corner spreads the grid that wide.** Let `t` be a list of four whole numbers of negative value under
`stForm` for which every nonzero list has squared length at least `4/3` (`StWidest`). Then there are finitely many
lists of value `2` whose mirrors `stMirror`, applied one after another, take `t` to a list `(±c, ±c, ±c, ±3c)` with
`c` a positive whole number: a positive multiple of the corner `(1, 1, 1, 3)`, up to the signs of its entries. By
`spacetime_mirror_keeps` the mirrors keep the ruler and the lengths. A change of sign of one entry is a mirror too,
in a list of value `1` or `−1` (by hand, not formalised). -/
theorem spacetime_spacing_unique (t : Fin 4 → ℤ) (ht : stForm t t < 0) (hw : StWidest t) :
    ∃ vs : List (Fin 4 → ℤ), (∀ v ∈ vs, stForm v v = 2) ∧
      ∃ c : ℤ, 0 < c ∧ |stMirrors vs t 0| = c ∧ |stMirrors vs t 1| = c ∧ |stMirrors vs t 2| = c ∧
        |stMirrors vs t 3| = 3 * c := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = t 3 * t 3 :=
    ⟨(t 3 * t 3).toNat, Int.toNat_of_nonneg (mul_self_nonneg (t 3))⟩
  exact unique_descent n t (le_of_eq hn.symm) ht hw

end WidestSpacing

/-! ### The three force strengths do not meet, with the known particles or with the further ones of `SU(5)`

Follow the three inverse force strengths upward in energy: hypercharge in the units of unification, the weak force
and colour. To first order each moves along a straight line in the logarithm of the energy. With the known particles
the three slopes are `−41/10`, `19/6` and `7` (textbook; the logarithm is scaled so that the factor `2π` is absorbed).
Above its mass a further particle changes the three slopes by amounts `d₁`, `d₂`, `d₃` that its charges fix. The
hypercharge-to-weak gap closes at the rate `109/15` and the weak-to-colour gap at the rate `23/6`; their ratio is
`115/218`, about `0.53`. This section proves, for these straight lines:

* `known_particles_no_meeting`: if the weak-to-colour gap is more than `115/218` of the hypercharge-to-weak gap, the
  three lines never pass through one point.
* `strength_gap_measured`: the measured gaps satisfy this hypothesis; their ratio is about `0.72`.
* `extra_slopes_no_meeting`: a further particle can change this only if it closes the weak-to-colour gap more than
  `115/218` times as fast as the hypercharge-to-weak gap.
* `extra_field_no_meeting`: Higgs-like fields with the charges of the force carriers that a unified group `SU(5)` adds
  to the known ones (colour triplet, weak pair, hypercharge `5/6`; textbook) close it exactly half as fast, so no
  number of them and no mass makes the three strengths meet.

What is not formalised. That the strengths move along these lines is physics, and the slopes are quoted, not derived.
The lines are the first-order ones; with the next order included, a computation for one to five such fields at four
masses gives the same answer. If the same charges enter as force carriers the change of the slopes has the opposite
sign and `extra_slopes_no_meeting` does not apply; a computation then finds no meeting below the Planck mass. The
statements were written after the answer was known. -/

section StrengthGap

/-- **With the known particles alone the three strengths do not meet.** Let `a₁`, `a₂`, `a₃` be the inverse strengths
of hypercharge, the weak force and colour at one energy, and let the weak-to-colour gap be more than `115/218` of the
hypercharge-to-weak gap. After any amount `s` of running along the three lines, where hypercharge and the weak force
agree, colour differs. -/
theorem known_particles_no_meeting (a₁ a₂ a₃ s : ℚ) (hgap : 115 / 218 * (a₁ - a₂) < a₂ - a₃)
    (h₁₂ : a₁ - 41 / 10 * s = a₂ + 19 / 6 * s) : a₂ + 19 / 6 * s ≠ a₃ + 7 * s := by
  intro h₂₃
  linarith

/-- **The measured gaps satisfy the hypothesis.** With the values measured at the Z mass (the squared sine of the weak
mixing angle `0.23122`, the inverse electromagnetic strength `127.930`, the strong strength `0.1180`; Particle Data
Group, 2026) the inverse strengths are `(3/5)(1 − 0.23122) · 127.930`, `0.23122 · 127.930` and `1/0.1180`, and the
weak-to-colour gap is more than `115/218` of the hypercharge-to-weak gap. -/
theorem strength_gap_measured :
    (115 : ℚ) / 218 * (3 / 5 * (1 - 23122 / 100000) * (127930 / 1000) - 23122 / 100000 * (127930 / 1000)) <
      23122 / 100000 * (127930 / 1000) - 10000 / 1180 := by
  norm_num

/-- **Which further particles could help.** Above its mass a further particle changes the three slopes by `d₁`, `d₂`
and `d₃`. Suppose that it closes the weak-to-colour gap at most `115/218` times as fast as the hypercharge-to-weak
gap: `d₂ − d₃ ≤ 115/218 (d₁ − d₂)`. Then, with the gaps as in `known_particles_no_meeting`, the three strengths still
do not meet: after running `s` with the known particles alone and then `t ≥ 0` with the further particle, where
hypercharge and the weak force agree, colour differs. -/
theorem extra_slopes_no_meeting (a₁ a₂ a₃ d₁ d₂ d₃ s t : ℚ) (ht : 0 ≤ t)
    (hd : d₂ - d₃ ≤ 115 / 218 * (d₁ - d₂)) (hgap : 115 / 218 * (a₁ - a₂) < a₂ - a₃)
    (h₁₂ : a₁ - 41 / 10 * (s + t) - d₁ * t = a₂ + 19 / 6 * (s + t) - d₂ * t) :
    a₂ + 19 / 6 * (s + t) - d₂ * t ≠ a₃ + 7 * (s + t) - d₃ * t := by
  intro h₂₃
  have hpos : 0 ≤ (115 / 218 * (d₁ - d₂) - (d₂ - d₃)) * t := mul_nonneg (by linarith) ht
  have key : a₂ - a₃ - 115 / 218 * (a₁ - a₂) = -((115 / 218 * (d₁ - d₂) - (d₂ - d₃)) * t) := by
    linear_combination h₂₃ - 115 / 218 * h₁₂
  linarith

/-- **Higgs-like fields with the further charges of `SU(5)` cannot make the strengths meet.** A unified group `SU(5)`
adds to the known force carriers one set of charges: colour triplet, weak pair, hypercharge `5/6` (textbook). `k`
Higgs-like fields with these charges change the three slopes by `k (5/6, 1/2, 1/3)` (textbook). For every `k ≥ 0`, and
whatever their mass, the three strengths do not meet, by `extra_slopes_no_meeting`: such fields close the
weak-to-colour gap half as fast as the hypercharge-to-weak gap, and `1/2 < 115/218`. -/
theorem extra_field_no_meeting (a₁ a₂ a₃ s t k : ℚ) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (hgap : 115 / 218 * (a₁ - a₂) < a₂ - a₃)
    (h₁₂ : a₁ - 41 / 10 * (s + t) - 5 / 6 * k * t = a₂ + 19 / 6 * (s + t) - 1 / 2 * k * t) :
    a₂ + 19 / 6 * (s + t) - 1 / 2 * k * t ≠ a₃ + 7 * (s + t) - 1 / 3 * k * t :=
  extra_slopes_no_meeting a₁ a₂ a₃ (5 / 6 * k) (1 / 2 * k) (1 / 3 * k) s t ht (by linarith) hgap h₁₂

end StrengthGap

/-! ### Mass along time: the Higgs field's list is one whole step of time

In the grid of whole-number spacetime points of `spacetime_frame_ruler`, the two lists `cellTips` carry the charges of
the lepton doublet (`spacetime_cell_family`). The Higgs field has the charges of the lepton doublet reversed
(textbook). So the list of its part without electric charge is, up to its sign, the first tip `(0, 0, 0, 1)`: one
whole step of time. This section calls that list the tick and records what follows when the fourth entry is read as
time:

* `spacetime_tick_nearest`: a list of value `−1` has overlap at least `3` in size with the corner, and overlap `−3`
  exactly for the two tips. Values are whole numbers, so no list of negative value is shorter.
* `spacetime_tick_mirrors`: of the eight mirror lists through the corner, the six of the hexagon are at right angles
  to the tick and the weak pair is not; the list `(1, 1, 1, 0)` is at right angles to the tick and to the hexagon.
* `spacetime_tick_charge`: for every list, three times the weak charge plus the charge `6Y` is `−2` times the sum of
  the first three entries.
* `spacetime_tick_masses`, `spacetime_tick_pairs`: the pairs of lists of one family that add up to the tick or to its
  reverse are exactly seven, the pairs that a mass term joins.
* `spacetime_five`: three lists of value `0` and the two tips reversed add up to nothing, and the fifteen lists of
  one family are the sums of two of the five and the reverses of single ones.

What is not formalised. That a force carrier stays without mass exactly when its list is at right angles to the list
of the field that gives mass, that a mass term joins two lists whose sum is that list or its reverse, and that
electric charge is half the weak charge plus `Y`, are textbook (the Higgs mechanism). Read that way, the second
statement says that the eight gluons and the photon stay without mass and the two W particles and the Z do not, and
the third that electric charge is minus a third of the sum of the first three entries. The five lists are the
bookkeeping of the unified group `SU(5)` in these coordinates (textbook). Nothing here fixes the size of any mass:
every mass term carries exactly one tick. The statements were written after the answer was known, and no link between
this grid and space and time themselves is established. -/

section MassAlongTime

/-- The tick: one whole step of time, the list `(0, 0, 0, 1)`. It is the first of the two lists `cellTips`. -/
def stTick : Fin 4 → ℤ := ![0, 0, 0, 1]

/-- The eight lists of value `2` at right angles to the corner `stCorner` (`spacetime_corner_mirrors`): first the six
of the hexagon, then the weak pair `(1, 1, 1, 1)` and its reverse. -/
def stCornerMirrors : Fin 8 → Fin 4 → ℤ :=
  ![![1, -1, 0, 0], ![-1, 1, 0, 0], ![1, 0, -1, 0], ![-1, 0, 1, 0], ![0, 1, -1, 0], ![0, -1, 1, 0],
    ![1, 1, 1, 1], ![-1, -1, -1, -1]]

/-- The list `(1, 1, 1, 0)`: the direction of electric charge. -/
def stCharge : Fin 4 → ℤ := ![1, 1, 1, 0]

/-- The fifteen lists of one family: the six lists `cellFaces`, the three lists `cellMiddles`, the three lists
`cellBase` reversed, the two lists `cellTips` and the corner `stCorner` reversed, in this order. -/
def stFamilyLists : Fin 15 → Fin 4 → ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, -1, -1, -1], ![-1, 0, -1, -1], ![-1, -1, 0, -1],
    ![0, 1, 1, 2], ![1, 0, 1, 2], ![1, 1, 0, 2], ![-1, 0, 0, -1], ![0, -1, 0, -1], ![0, 0, -1, -1],
    ![0, 0, 0, 1], ![1, 1, 1, 2], ![-1, -1, -1, -3]]

/-- Three lists of value `0`, the lists `cellBase`, and the two lists `cellTips` reversed. -/
def stFive : Fin 5 → Fin 4 → ℤ :=
  ![![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1], ![0, 0, 0, -1], ![-1, -1, -1, -2]]

/-- The end of `tick_rows`: whole numbers with `a² + b² + c² − d² = −1` and `a + b + c − 3d = −3` form the list
`(0, 0, 0, 1)` or the list `(1, 1, 1, 2)`. -/
private def TickEnd (a b c d : ℤ) : Prop :=
  a * a + b * b + c * c - d * d = -1 → a + b + c - 3 * d = -3 →
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 2)

private instance (a b c d : ℤ) : Decidable (TickEnd a b c d) := by
  unfold TickEnd; infer_instance

private theorem tick_rows : ∀ a ∈ Finset.Icc (-1 : ℤ) 1, ∀ b ∈ Finset.Icc (-1 : ℤ) 1,
    ∀ c ∈ Finset.Icc (-1 : ℤ) 1, ∀ d ∈ Finset.Icc (1 : ℤ) 2, TickEnd a b c d := by
  decide +kernel

/-- Three whole numbers between `−1` and `1` and a fourth that is `1` or `2`, with `a² + b² + c² − d² = −1` and
`a + b + c − 3d = −3`: the list is `(0, 0, 0, 1)` or `(1, 1, 1, 2)`. -/
private theorem tick_table : ∀ a ∈ Finset.Icc (-1 : ℤ) 1, ∀ b ∈ Finset.Icc (-1 : ℤ) 1,
    ∀ c ∈ Finset.Icc (-1 : ℤ) 1, ∀ d ∈ Finset.Icc (1 : ℤ) 2, a * a + b * b + c * c - d * d = -1 →
      a + b + c - 3 * d = -3 → (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 2) :=
  tick_rows

/-- **A unit step of time is nearest the corner at the two tips.** Let `x` be a list of four whole numbers of value
`−1` under `stForm`. Its overlap with the corner `stCorner` is at least `3` or at most `−3`, and it is `−3` exactly
when `x` is `(0, 0, 0, 1)` or `(1, 1, 1, 2)`, the two lists `cellTips`. In the proof, with `w` the overlap, the
inequality `(x₀ + x₁ + x₂)² ≤ 3 (x₀² + x₁² + x₂²)` gives `3 (2 x₃ + w)² + 6 ≤ w²`. -/
theorem spacetime_tick_nearest (x : Fin 4 → ℤ) (hx : stForm x x = -1) :
    (3 ≤ stForm x stCorner ∨ stForm x stCorner ≤ -3) ∧
      (stForm x stCorner = -3 ↔
        (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 1) ∨ (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 2)) := by
  have hN : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 - x 3 * x 3 = -1 := hx
  rw [stForm_eval x stCorner 1 1 1 3 (by decide +kernel)]
  have hc : (x 0 + x 1 + x 2) ^ 2 ≤ 3 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) := by
    linarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 0 - x 2)]
  obtain ⟨w, hw⟩ : ∃ w : ℤ, w = x 0 * 1 + x 1 * 1 + x 2 * 1 - x 3 * 3 := ⟨_, rfl⟩
  rw [← hw]
  have h6 : 3 * (2 * x 3 + w) ^ 2 + 6 ≤ w ^ 2 := by
    rw [hw]
    linarith [hc, hN]
  refine ⟨?_, fun h3 => ?_, ?_⟩
  · by_contra hcon
    have hlt : -2 ≤ w ∧ w ≤ 2 := by omega
    linarith [h6, sq_nonneg (2 * x 3 + w),
      mul_nonneg (show (0 : ℤ) ≤ w + 2 by linarith [hlt.1]) (show (0 : ℤ) ≤ 2 - w by linarith [hlt.2])]
  · have hs : x 0 + x 1 + x 2 = 3 * x 3 - 3 := by linarith [hw, h3]
    have hc' : (3 * x 3 - 3) ^ 2 ≤ 3 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) := by
      rw [← hs]
      exact hc
    have hd : (x 3 - 1) * (x 3 - 2) ≤ 0 := by linarith [hc', hN]
    have hd1 : 1 ≤ x 3 := by
      by_contra hlt
      linarith [hd, mul_nonneg (show (0 : ℤ) ≤ -x 3 by omega) (show (0 : ℤ) ≤ 1 - x 3 by omega)]
    have hd2 : x 3 ≤ 2 := by
      by_contra hgt
      linarith [hd, mul_nonneg (show (0 : ℤ) ≤ x 3 - 3 by omega) (show (0 : ℤ) ≤ x 3 - 2 by omega)]
    have hq : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 ≤ 3 := by linarith [hd, hd2, hN]
    have b0 := sq_lt_four (t := x 0) (by linarith [hq, mul_self_nonneg (x 1), mul_self_nonneg (x 2)])
    have b1 := sq_lt_four (t := x 1) (by linarith [hq, mul_self_nonneg (x 0), mul_self_nonneg (x 2)])
    have b2 := sq_lt_four (t := x 2) (by linarith [hq, mul_self_nonneg (x 0), mul_self_nonneg (x 1)])
    exact tick_table (x 0) (Finset.mem_Icc.2 b0) (x 1) (Finset.mem_Icc.2 b1) (x 2) (Finset.mem_Icc.2 b2) (x 3)
      (Finset.mem_Icc.2 ⟨hd1, hd2⟩) hN (by linarith [hs])
  · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩) <;> linarith [hw, h0, h1, h2, h3]

/-- **Without mass means at right angles to the tick.** The eight lists `stCornerMirrors` have value `2` and are at
right angles to the corner. The six of the hexagon are at right angles to the tick `stTick`, and the weak pair is
not. The list `stCharge` is at right angles to the tick and to the six of the hexagon, and twice it is three times
the weak list `(1, 1, 1, 1)` minus the corner; the corner and the weak list are not at right angles to the tick.
Read with the Higgs mechanism (textbook, not formalised): the eight gluons and the photon stay without mass, and the
two W particles and the Z do not. -/
theorem spacetime_tick_mirrors :
    (∀ k : Fin 8, stForm (stCornerMirrors k) (stCornerMirrors k) = 2 ∧ stForm (stCornerMirrors k) stCorner = 0) ∧
      (∀ k : Fin 8, stForm (stCornerMirrors k) stTick = 0 ↔ k.val < 6) ∧
      (stForm stCharge stTick = 0 ∧ ∀ k : Fin 8, k.val < 6 → stForm stCharge (stCornerMirrors k) = 0) ∧
      (∀ i : Fin 4, 2 * stCharge i = 3 * stCornerMirrors 6 i - stCorner i) ∧
      stForm stCorner stTick = -3 ∧ stForm (stCornerMirrors 6) stTick = -1 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Electric charge is read off the first three entries.** For every list `v` of four whole numbers, three times
its weak charge, the overlap with the third step of `stSteps`, plus its charge `6Y`, the overlap with the corner, is
`−2` times the sum of its first three entries. With electric charge half the weak charge plus `Y` (textbook), the
electric charge is minus a third of that sum. -/
theorem spacetime_tick_charge (v : Fin 4 → ℤ) :
    3 * stForm v (stSteps 2) + stForm v stCorner = -2 * (v 0 + v 1 + v 2) := by
  rw [stForm_eval v (stSteps 2) (-1) (-1) (-1) (-1) (by decide +kernel),
    stForm_eval v stCorner 1 1 1 3 (by decide +kernel)]
  ring

/-- **The fifteen lists are those of the cell.** With the four charges `stCharges`, the lists `stFamilyLists` have
exactly the fifteen charges of one family `smFamily`, as the lists of the cell in `spacetime_cell_family`. -/
theorem spacetime_family_lists :
    (Finset.univ : Finset (Fin 15)).val.map (fun k => stCharges (stFamilyLists k)) =
      (smFamily.weights : Multiset (ℤ × ℤ × ℤ × ℤ)) := by
  decide +kernel

/-- **Every mass term carries exactly one tick.** Each of the first three lists `cellFaces` minus the matching list
`cellBase` is the tick reversed; each of the last three lists `cellFaces` plus the matching list `cellMiddles` is the
tick; the second tip minus the corner is the tick reversed; and the first tip is the tick. Read off the charges (by
hand): the three colours of the down quark with the anti-down quark, the three of the up quark with the anti-up
quark, the electron with the anti-electron, and the neutrino, whose partner would be the list of zeros. -/
theorem spacetime_tick_masses :
    (∀ i : Fin 4, cellFaces 0 i - cellBase 0 i = -stTick i ∧ cellFaces 1 i - cellBase 1 i = -stTick i ∧
        cellFaces 2 i - cellBase 2 i = -stTick i) ∧
      (∀ i : Fin 4, cellFaces 3 i + cellMiddles 0 i = stTick i ∧ cellFaces 4 i + cellMiddles 1 i = stTick i ∧
        cellFaces 5 i + cellMiddles 2 i = stTick i) ∧
      (∀ i : Fin 4, cellTips 1 i - stCorner i = -stTick i) ∧ ∀ i : Fin 4, cellTips 0 i = stTick i :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **No other pair of the family adds up to a tick.** Among the fifteen lists `stFamilyLists`, exactly seven pairs
add up to the tick or to its reverse: the seven of `spacetime_tick_masses`. -/
theorem spacetime_tick_pairs :
    ((Finset.univ : Finset (Fin 15 × Fin 15)).filter fun p =>
        p.1 < p.2 ∧ ((∀ i : Fin 4, stFamilyLists p.1 i + stFamilyLists p.2 i = stTick i) ∨
          ∀ i : Fin 4, stFamilyLists p.1 i + stFamilyLists p.2 i = -stTick i)).card = 7 := by
  decide +kernel

/-- **Five lists that add up to nothing carry the family.** The five lists `stFive` add up to the list of zeros; the
first three have value `0` under `stForm` and the last two value `−1`. The sum of any two of them, and the reverse of
any one, is one of the fifteen lists `stFamilyLists`, and each of the fifteen arises so. This is the bookkeeping of
the unified group `SU(5)` (textbook) in the coordinates of the grid: three of its five basic charges are lists of
value `0` and two are unit steps of time. Five, three and two count charges, not families. -/
theorem spacetime_five :
    (∀ i : Fin 4, stFive 0 i + stFive 1 i + stFive 2 i + stFive 3 i + stFive 4 i = 0) ∧
      (∀ k : Fin 5, (stForm (stFive k) (stFive k) = 0 ↔ k.val < 3) ∧
        (stForm (stFive k) (stFive k) = -1 ↔ 3 ≤ k.val)) ∧
      (∀ a b : Fin 5, a < b → ∃ k : Fin 15, ∀ i : Fin 4, stFamilyLists k i = stFive a i + stFive b i) ∧
      (∀ a : Fin 5, ∃ k : Fin 15, ∀ i : Fin 4, stFamilyLists k i = -stFive a i) ∧
      ∀ k : Fin 15, (∃ a b : Fin 5, a < b ∧ ∀ i : Fin 4, stFamilyLists k i = stFive a i + stFive b i) ∨
        ∃ a : Fin 5, ∀ i : Fin 4, stFamilyLists k i = -stFive a i :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end MassAlongTime

/-! ### An odd ruler with no gaps and a direction of time exists only for the split `2 + 3`

The section on the ruler with no gaps (`split_gap_free_two_three`) needed both blocks to have at least two places,
because a block of one place always has a ruler with no gaps (`split_gap_free_one`). This section replaces that
condition by properties of the ruler itself. Call a list of the grid whose value under the ruler is negative a
direction of time, and one whose value is positive a direction of space.

* `split_ruler_one_first`, `split_ruler_one_last`: with a block of one place and `f = −1`, the value of a list of the
  grid is a sum of squares. So the ruler of `split_gap_free_one` has no direction of time: it is the plain overlap on
  the other block.
* `split_ruler_one_two`, `split_ruler_two_one`: for the sizes `1` and `2` and `f = −2`, the value of a list of the
  grid is `−2` times the product of the two entries of the block of two places. So every value is even.
* `split_gap_free_time`: if `splitRuler f` has no gaps and the grid has a direction of time and a direction of space,
  then the sizes are `2` and `3` with `f = −1`, or `1` and `2` with `f = −2`, in either order.
* `split_gap_free_spacetime`: if moreover some list of the grid has an odd value, then the sizes are `2` and `3` and
  `f = −1`. This is the grid of whole-number spacetime points of `spacetime_frame_ruler`, with three directions of
  space and one of time.
* `split_time_lists`: lists with these values exist in the cases named.

On five places this reads: the split `4 + 1` has a ruler with no gaps but no direction of time, and the split `3 + 2`
has both.

What is not formalised. The family `splitRuler f` gives the steps inside both blocks the value `2`. If the steps of
the two blocks may have any whole-number values, `block_gap_free_iff` of a later section says which rulers have no
gaps. Besides the rulers of the family and their negatives they are, for consecutive sizes `k` and `k + 1`, a ruler
with `k` directions of each kind, all of whose values are even, and its negative; for the sizes `1` and `2` it is the
ruler above (by hand from that statement; checked by machine for sizes up to `12`). So in the wider family too, an odd
ruler with no gaps and directions of both kinds exists only for `2 + 3`. A single block of `n ≥ 2` places has no ruler
with no gaps (by hand). A ruler that treats the places of each block alike does so for every finer grouping of the
places, so on five places every grouping finer than `3 + 2` inherits its ruler (by hand). With three blocks there are
further odd rulers with no gaps and one direction of time, for other numbers of places (machine search). Nothing here
says why a physical theory should ask for a ruler with no gaps, and these statements were written after the answer was
known. -/

section SplitTime

/-- **With a first block of one place the ruler with `f = −1` is a sum of squares.** For a list with one entry in
the first block, the value under `splitRuler (−1)` is the sum of the squares of the entries of the second block. So
no list has a negative value: the ruler of `split_gap_free_one` has no direction of time. -/
theorem split_ruler_one_first {n : ℕ} (a : Fin 1 → ℤ) (b : Fin n → ℤ) :
    splitRuler (-1) a b a b = ∑ j, b j * b j := by
  unfold splitRuler
  simp only [Fin.sum_univ_one]
  ring

/-- **The same with a second block of one place.** For a list of the grid, with entries adding up to `0`, whose
second block has one entry, the value under `splitRuler (−1)` is the sum of the squares of the entries of the first
block. -/
theorem split_ruler_one_last {m : ℕ} (a : Fin m → ℤ) (b : Fin 1 → ℤ) (h : (∑ i, a i) + ∑ j, b j = 0) :
    splitRuler (-1) a b a b = ∑ i, a i * a i := by
  unfold splitRuler
  simp only [Fin.sum_univ_one] at h ⊢
  linear_combination (b 0 - ∑ i, a i) * h

/-- **For the split `1 + 2` every value is even.** For a list of the grid with one entry in the first block and two
in the second, the value under `splitRuler (−2)` is `−2` times the product of the two entries of the second block. -/
theorem split_ruler_one_two (a : Fin 1 → ℤ) (b : Fin 2 → ℤ) (h : (∑ i, a i) + ∑ j, b j = 0) :
    splitRuler (-2) a b a b = -2 * (b 0 * b 1) := by
  unfold splitRuler
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h ⊢
  linear_combination (b 0 + b 1 - a 0) * h

/-- **For the split `2 + 1` every value is even.** For a list of the grid with two entries in the first block and
one in the second, the value under `splitRuler (−2)` is `−2` times the product of the two entries of the first
block. -/
theorem split_ruler_two_one (a : Fin 2 → ℤ) (b : Fin 1 → ℤ) (h : (∑ i, a i) + ∑ j, b j = 0) :
    splitRuler (-2) a b a b = -2 * (a 0 * a 1) := by
  unfold splitRuler
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h ⊢
  linear_combination (b 0 - a 0 - a 1) * h

/-- **A ruler with no gaps and directions of time and of space: only `1 + 2` and `2 + 3`.** Let both blocks have at
least one place. If `splitRuler f` has no gaps on the grid, some list of the grid has a negative value and some list
of the grid has a positive value, then the sizes are `2` and `3` and `f = −1`, or the sizes are `1` and `2` and
`f = −2`, in either order. Compared with `split_gap_free_two_three`, the condition that both blocks have at least
two places is replaced by a direction of time. -/
theorem split_gap_free_time {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (f : ℤ) (h : SplitGapFree m n f)
    (hneg : ∃ (a : Fin m → ℤ) (b : Fin n → ℤ), (∑ i, a i) + ∑ j, b j = 0 ∧ splitRuler f a b a b < 0)
    (hpos : ∃ (a : Fin m → ℤ) (b : Fin n → ℤ), (∑ i, a i) + ∑ j, b j = 0 ∧ 0 < splitRuler f a b a b) :
    (((m = 2 ∧ n = 3) ∨ (m = 3 ∧ n = 2)) ∧ f = -1) ∨ (((m = 1 ∧ n = 2) ∨ (m = 2 ∧ n = 1)) ∧ f = -2) := by
  have h' := (split_gap_free_iff hm hn f).mp h
  by_cases hm2 : 2 ≤ m
  · by_cases hn2 : 2 ≤ n
    · exact Or.inl ((split_gap_free_arith hm2 hn2 f).mp h')
    · obtain rfl : n = 1 := by omega
      push_cast at h'
      rcases h' with h1 | h1
      · exfalso
        have hz : (m : ℤ) * (1 + f) = 0 := by linear_combination h1
        have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
        have hf : f = -1 := by
          rcases mul_eq_zero.mp hz with h0 | h0
          · exact absurd h0 hm0
          · linarith
        subst hf
        obtain ⟨a, b, hab, hv⟩ := hneg
        rw [split_ruler_one_last a b hab] at hv
        have ha : 0 ≤ ∑ i, a i * a i := Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
        linarith
      · have hz : (m : ℤ) * (-(1 + f)) = 2 := by linear_combination -h1
        have hle : (m : ℤ) ≤ 2 := Int.le_of_dvd two_pos (Dvd.intro _ hz)
        obtain rfl : m = 2 := by omega
        push_cast at hz
        have hf : f = -2 := by linarith
        exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hf⟩
  · obtain rfl : m = 1 := by omega
    push_cast at h'
    rcases h' with h1 | h1
    · exfalso
      have hz : (n : ℤ) * (1 + f) = 0 := by linear_combination h1
      have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
      have hf : f = -1 := by
        rcases mul_eq_zero.mp hz with h0 | h0
        · exact absurd h0 hn0
        · linarith
      subst hf
      obtain ⟨a, b, -, hv⟩ := hneg
      rw [split_ruler_one_first a b] at hv
      have hb : 0 ≤ ∑ j, b j * b j := Finset.sum_nonneg fun j _ => mul_self_nonneg (b j)
      linarith
    · have hz : (n : ℤ) * (-(1 + f)) = 2 := by linear_combination -h1
      have hle : (n : ℤ) ≤ 2 := Int.le_of_dvd two_pos (Dvd.intro _ hz)
      have hn' : n = 1 ∨ n = 2 := by omega
      rcases hn' with rfl | rfl
      · exfalso
        push_cast at hz
        have hf : f = -3 := by linarith
        subst hf
        obtain ⟨a, b, hab, hv⟩ := hpos
        unfold splitRuler at hv
        simp only [Fin.sum_univ_one] at hab hv
        have hb : b 0 * b 0 = a 0 * a 0 := by linear_combination (b 0 - a 0) * hab
        linarith [mul_self_nonneg (a 0)]
      · push_cast at hz
        have hf : f = -2 := by linarith
        exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hf⟩

/-- **An odd ruler with no gaps and directions of time and of space: only `2 + 3`.** Let both blocks have at least
one place. If `splitRuler f` has no gaps on the grid, and the grid has a list of negative value, a list of positive
value and a list of odd value, then the sizes are `2` and `3`, in either order, and `f = −1`. By
`split_ruler_five` and `spacetime_frame_ruler` the grid is then the grid of whole-number spacetime points, with
three directions of space and one of time. No condition on the sizes of the blocks is needed. -/
theorem split_gap_free_spacetime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (f : ℤ) (h : SplitGapFree m n f)
    (hneg : ∃ (a : Fin m → ℤ) (b : Fin n → ℤ), (∑ i, a i) + ∑ j, b j = 0 ∧ splitRuler f a b a b < 0)
    (hpos : ∃ (a : Fin m → ℤ) (b : Fin n → ℤ), (∑ i, a i) + ∑ j, b j = 0 ∧ 0 < splitRuler f a b a b)
    (hodd : ∃ (a : Fin m → ℤ) (b : Fin n → ℤ), (∑ i, a i) + ∑ j, b j = 0 ∧ ¬ (2 : ℤ) ∣ splitRuler f a b a b) :
    ((m = 2 ∧ n = 3) ∨ (m = 3 ∧ n = 2)) ∧ f = -1 := by
  rcases split_gap_free_time hm hn f h hneg hpos with h1 | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩
  · exact h1
  · exfalso
    obtain ⟨a, b, hab, hv⟩ := hodd
    rw [split_ruler_one_two a b hab] at hv
    exact hv (Dvd.intro (-(b 0 * b 1)) (by ring))
  · exfalso
    obtain ⟨a, b, hab, hv⟩ := hodd
    rw [split_ruler_two_one a b hab] at hv
    exact hv (Dvd.intro (-(a 0 * a 1)) (by ring))

/-- **Lists of negative, positive and odd value.** Under `splitRuler (−1)` on the split `2 + 3`, the list
`(3, 3 | −2, −2, −2)` has value `−6`, the list `(1, −1 | 0, 0, 0)` value `2` and the list `(1, 0 | −1, 0, 0)` value
`1`. Under `splitRuler (−2)` on the split `1 + 2`, the list `(−2 | 1, 1)` has value `−2` and the list `(0 | 1, −1)`
value `2`. The entries of each list add up to `0`. So the cases of `split_gap_free_time` and
`split_gap_free_spacetime` do occur. -/
theorem split_time_lists :
    splitRuler (m := 2) (n := 3) (-1) ![3, 3] ![-2, -2, -2] ![3, 3] ![-2, -2, -2] = -6 ∧
      splitRuler (m := 2) (n := 3) (-1) ![1, -1] ![0, 0, 0] ![1, -1] ![0, 0, 0] = 2 ∧
      splitRuler (m := 2) (n := 3) (-1) ![1, 0] ![-1, 0, 0] ![1, 0] ![-1, 0, 0] = 1 ∧
      splitRuler (m := 1) (n := 2) (-2) ![-2] ![1, 1] ![-2] ![1, 1] = -2 ∧
      splitRuler (m := 1) (n := 2) (-2) ![0] ![1, -1] ![0] ![1, -1] = 2 := by
  decide +kernel

end SplitTime

/-! ### The mirror lists at the three corners

`spacetime_corners` names three corners of negative value in the mirror pattern of the grid of whole-number spacetime
points: `(0, 0, 0, 1)` of value `−1`, `(1, 1, 1, 3)` of value `−6` and `(1, 1, 0, 2)` of value `−2`. Call a list of
value `1` or `2` a mirror list: the mirror in it keeps the whole-number points (`spacetime_mirror`).
`spacetime_corner_mirrors` found the mirror lists at right angles to the second corner: none of value `1` and eight
of value `2`. This section finds them at the other two corners and compares the three.

* `spacetime_tick_corner`: at right angles to `(0, 0, 0, 1)` there are six lists of value `1` and twelve of value `2`.
* `spacetime_middle_corner`: at right angles to `(1, 1, 0, 2)` there are four lists of value `1` and six of value `2`.
* `spacetime_corner_triples`: at each of these two corners three of the mirror lists are at right angles to one
  another; among the eight at `(1, 1, 1, 3)` no three are.
* `spacetime_corner_cubic`, `spacetime_corner_cubic_odd`: the mirrors in the eight lists at `(1, 1, 1, 3)` keep a
  cubic expression that changes sign when a list is reversed.

What is not formalised. Three mirrors in lists at right angles to one another, applied one after the other, reverse
every list at right angles to the corner (by hand). So at the first and the third corner the reversal is a product of
the mirrors of the corner. At `(1, 1, 1, 3)` it is not: no product of those mirrors sends the list `(1, 1, −2, 0)` to
its reverse (by hand from the last two statements, one mirror at a time). Read with the textbook dictionary between
mirror lists and groups of forces, the first corner carries a group with `24` force carriers and the third one with
`16`, and in both every kind of matter is its own mirror image. These numbers count the corner's own list, of value
`−1` or `−2`, as a mirror list too, since its mirror keeps the whole-number points as well: `21 + 3` and
`10 + 3 + 3` (by hand). The second corner, of value `−6`, is not such a list; it carries the colour force, the weak
force and the hypercharge, with `12` force carriers, and is the only one of the three where matter can differ from
its mirror image. That the pattern has no further corners of negative value is taken from the literature and is not
stated here. Nothing says why a physical theory should ask for this grid, and these statements were written after
the answer was known. Six, twelve, four, eight and three count lists and mirrors, not families. -/

section ThreeCorners

/-- The corner `(1, 1, 0, 2)` of `spacetime_corners`, of value `−2`. It is the third of the lists `cellMiddles`. -/
def stMiddle : Fin 4 → ℤ := ![1, 1, 0, 2]

/-- Three lists of value `1` at right angles to the tick `stTick` and to one another: `(1, 0, 0, 0)`, `(0, 1, 0, 0)`
and `(0, 0, 1, 0)`, the first three of the lists `cellFaces`. -/
def stTickTriple : Fin 3 → Fin 4 → ℤ := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]]

/-- Three lists at right angles to the corner `stMiddle` and to one another: `(0, 0, 1, 0)` and `(1, 1, 0, 1)` of
value `1`, and `(1, −1, 0, 0)` of value `2`. -/
def stMiddleTriple : Fin 3 → Fin 4 → ℤ := ![![0, 0, 1, 0], ![1, 1, 0, 1], ![1, -1, 0, 0]]

/-- The cubic `(2x₀ − x₁ − x₂)(2x₁ − x₀ − x₂)(2x₂ − x₀ − x₁)` of a list `x` of four whole numbers. -/
def stCubic (x : Fin 4 → ℤ) : ℤ :=
  (2 * x 0 - x 1 - x 2) * (2 * x 1 - x 0 - x 2) * (2 * x 2 - x 0 - x 1)

/-- The six lists of `tick_corner_table`: two of three whole numbers are `0` and the third is `1` or `−1`. -/
private def TickShort (a b c : ℤ) : Prop :=
  (b = 0 ∧ c = 0 ∧ (a = 1 ∨ a = -1)) ∨ (a = 0 ∧ c = 0 ∧ (b = 1 ∨ b = -1)) ∨ (a = 0 ∧ b = 0 ∧ (c = 1 ∨ c = -1))

private instance (a b c : ℤ) : Decidable (TickShort a b c) := by
  unfold TickShort; infer_instance

/-- The twelve lists of `tick_corner_table`: one of three whole numbers is `0` and the other two are `1` or `−1`. -/
private def TickLong (a b c : ℤ) : Prop :=
  (a = 0 ∧ (b = 1 ∨ b = -1) ∧ (c = 1 ∨ c = -1)) ∨ (b = 0 ∧ (a = 1 ∨ a = -1) ∧ (c = 1 ∨ c = -1)) ∨
    (c = 0 ∧ (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1))

private instance (a b c : ℤ) : Decidable (TickLong a b c) := by
  unfold TickLong; infer_instance

/-- What `tick_corner_table` concludes. -/
private def TickCornerEnd (a b c : ℤ) : Prop :=
  (a * a + b * b + c * c = 1 ↔ TickShort a b c) ∧ (a * a + b * b + c * c = 2 ↔ TickLong a b c)

private instance (a b c : ℤ) : Decidable (TickCornerEnd a b c) := by
  unfold TickCornerEnd; infer_instance

private theorem tick_corner_rows : ∀ a ∈ Finset.Icc (-1 : ℤ) 1, ∀ b ∈ Finset.Icc (-1 : ℤ) 1,
    ∀ c ∈ Finset.Icc (-1 : ℤ) 1, TickCornerEnd a b c := by
  decide +kernel

/-- Three whole numbers between `−1` and `1`: the sum of their squares is `1` exactly when two of them are `0`, and
`2` exactly when one of them is `0`. -/
private theorem tick_corner_table : ∀ a ∈ Finset.Icc (-1 : ℤ) 1, ∀ b ∈ Finset.Icc (-1 : ℤ) 1,
    ∀ c ∈ Finset.Icc (-1 : ℤ) 1,
      (a * a + b * b + c * c = 1 ↔
        (b = 0 ∧ c = 0 ∧ (a = 1 ∨ a = -1)) ∨ (a = 0 ∧ c = 0 ∧ (b = 1 ∨ b = -1)) ∨
          (a = 0 ∧ b = 0 ∧ (c = 1 ∨ c = -1))) ∧
      (a * a + b * b + c * c = 2 ↔
        (a = 0 ∧ (b = 1 ∨ b = -1) ∧ (c = 1 ∨ c = -1)) ∨ (b = 0 ∧ (a = 1 ∨ a = -1) ∧ (c = 1 ∨ c = -1)) ∨
          (c = 0 ∧ (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1))) :=
  tick_corner_rows

/-- **At the corner `(0, 0, 0, 1)` there are eighteen mirror lists.** Under `stForm`, a list `x` of four whole numbers
at right angles to the tick `stTick` has fourth entry `0` and value at least `0`. Its value is `1` exactly when two of
its first three entries are `0` and the third is `1` or `−1`: six lists. Its value is `2` exactly when one of its
first three entries is `0` and the other two are `1` or `−1`: twelve lists. The tick itself has value `−1`, so the
mirror in it also keeps the whole-number points (`spacetime_mirror`). Six, twelve and eighteen count lists, not
families. -/
theorem spacetime_tick_corner (x : Fin 4 → ℤ) (hx : stForm x stTick = 0) :
    x 3 = 0 ∧ 0 ≤ stForm x x ∧
      (stForm x x = 1 ↔
        (x 1 = 0 ∧ x 2 = 0 ∧ (x 0 = 1 ∨ x 0 = -1)) ∨ (x 0 = 0 ∧ x 2 = 0 ∧ (x 1 = 1 ∨ x 1 = -1)) ∨
          (x 0 = 0 ∧ x 1 = 0 ∧ (x 2 = 1 ∨ x 2 = -1))) ∧
      (stForm x x = 2 ↔
        (x 0 = 0 ∧ (x 1 = 1 ∨ x 1 = -1) ∧ (x 2 = 1 ∨ x 2 = -1)) ∨
          (x 1 = 0 ∧ (x 0 = 1 ∨ x 0 = -1) ∧ (x 2 = 1 ∨ x 2 = -1)) ∨
          (x 2 = 0 ∧ (x 0 = 1 ∨ x 0 = -1) ∧ (x 1 = 1 ∨ x 1 = -1))) := by
  have hN : stForm x x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 - x 3 * x 3 := rfl
  rw [stForm_eval x stTick 0 0 0 1 (by decide +kernel)] at hx
  have h3 : x 3 = 0 := by omega
  have hv : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 - x 3 * x 3 = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := by
    linear_combination (-x 3) * h3
  rw [hN, hv]
  have key : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 ≤ 2 →
      x 0 ∈ Finset.Icc (-1 : ℤ) 1 ∧ x 1 ∈ Finset.Icc (-1 : ℤ) 1 ∧ x 2 ∈ Finset.Icc (-1 : ℤ) 1 := by
    intro hle
    have b0 := sq_lt_four (t := x 0) (by linarith [mul_self_nonneg (x 1), mul_self_nonneg (x 2)])
    have b1 := sq_lt_four (t := x 1) (by linarith [mul_self_nonneg (x 0), mul_self_nonneg (x 2)])
    have b2 := sq_lt_four (t := x 2) (by linarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)])
    exact ⟨Finset.mem_Icc.2 b0, Finset.mem_Icc.2 b1, Finset.mem_Icc.2 b2⟩
  refine ⟨h3, ?_, ⟨fun h1 => ?_, fun hc => ?_⟩, fun h2 => ?_, fun hc => ?_⟩
  · linarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
  · obtain ⟨m0, m1, m2⟩ := key (by omega)
    exact (tick_corner_table (x 0) m0 (x 1) m1 (x 2) m2).1.1 h1
  · have hr : (-1 ≤ x 0 ∧ x 0 ≤ 1) ∧ (-1 ≤ x 1 ∧ x 1 ≤ 1) ∧ -1 ≤ x 2 ∧ x 2 ≤ 1 := by omega
    exact (tick_corner_table (x 0) (Finset.mem_Icc.2 hr.1) (x 1) (Finset.mem_Icc.2 hr.2.1) (x 2)
      (Finset.mem_Icc.2 hr.2.2)).1.2 hc
  · obtain ⟨m0, m1, m2⟩ := key (by omega)
    exact (tick_corner_table (x 0) m0 (x 1) m1 (x 2) m2).2.1 h2
  · have hr : (-1 ≤ x 0 ∧ x 0 ≤ 1) ∧ (-1 ≤ x 1 ∧ x 1 ≤ 1) ∧ -1 ≤ x 2 ∧ x 2 ≤ 1 := by omega
    exact (tick_corner_table (x 0) (Finset.mem_Icc.2 hr.1) (x 1) (Finset.mem_Icc.2 hr.2.1) (x 2)
      (Finset.mem_Icc.2 hr.2.2)).2.2 hc

/-- The four lists of value `1` of `middle_corner_table`. -/
private def MiddleShort (a b c d : ℤ) : Prop :=
  (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨ (a = 0 ∧ b = 0 ∧ c = -1 ∧ d = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨
    (a = -1 ∧ b = -1 ∧ c = 0 ∧ d = -1)

private instance (a b c d : ℤ) : Decidable (MiddleShort a b c d) := by
  unfold MiddleShort; infer_instance

/-- The last four of the six lists of value `2` of `middle_corner_table`. -/
private def MiddleLast (a b c d : ℤ) : Prop :=
  (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨ (a = -1 ∧ b = -1 ∧ c = -1 ∧ d = -1) ∨ (a = 1 ∧ b = 1 ∧ c = -1 ∧ d = 1) ∨
    (a = -1 ∧ b = -1 ∧ c = 1 ∧ d = -1)

private instance (a b c d : ℤ) : Decidable (MiddleLast a b c d) := by
  unfold MiddleLast; infer_instance

/-- The six lists of value `2` of `middle_corner_table`. -/
private def MiddleLong (a b c d : ℤ) : Prop :=
  (a = 1 ∧ b = -1 ∧ c = 0 ∧ d = 0) ∨ (a = -1 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨ MiddleLast a b c d

private instance (a b c d : ℤ) : Decidable (MiddleLong a b c d) := by
  unfold MiddleLong; infer_instance

/-- What `middle_corner_table` concludes. -/
private def MiddleEnd (a b c d : ℤ) : Prop :=
  (a * a + b * b + c * c - d * d = 1 ↔ MiddleShort a b c d) ∧
    (a * a + b * b + c * c - d * d = 2 ↔ MiddleLong a b c d)

private instance (a b c d : ℤ) : Decidable (MiddleEnd a b c d) := by
  unfold MiddleEnd; infer_instance

private theorem middle_corner_rows : ∀ a ∈ Finset.Icc (-2 : ℤ) 2, ∀ b ∈ Finset.Icc (-2 : ℤ) 2,
    ∀ c ∈ Finset.Icc (-1 : ℤ) 1, ∀ d ∈ Finset.Icc (-1 : ℤ) 1, a + b - 2 * d = 0 → MiddleEnd a b c d := by
  decide +kernel

/-- Whole numbers `a`, `b` between `−2` and `2` and `c`, `d` between `−1` and `1` with `a + b = 2d`: the value
`a² + b² + c² − d²` is `1` exactly for four of the lists and `2` exactly for six. -/
private theorem middle_corner_table : ∀ a ∈ Finset.Icc (-2 : ℤ) 2, ∀ b ∈ Finset.Icc (-2 : ℤ) 2,
    ∀ c ∈ Finset.Icc (-1 : ℤ) 1, ∀ d ∈ Finset.Icc (-1 : ℤ) 1, a + b - 2 * d = 0 →
      (a * a + b * b + c * c - d * d = 1 ↔
        (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨ (a = 0 ∧ b = 0 ∧ c = -1 ∧ d = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨
          (a = -1 ∧ b = -1 ∧ c = 0 ∧ d = -1)) ∧
      (a * a + b * b + c * c - d * d = 2 ↔
        (a = 1 ∧ b = -1 ∧ c = 0 ∧ d = 0) ∨ (a = -1 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨
          (a = -1 ∧ b = -1 ∧ c = -1 ∧ d = -1) ∨ (a = 1 ∧ b = 1 ∧ c = -1 ∧ d = 1) ∨
          (a = -1 ∧ b = -1 ∧ c = 1 ∧ d = -1)) :=
  middle_corner_rows

/-- **At the corner `(1, 1, 0, 2)` there are ten mirror lists.** Under `stForm`, a list of four whole numbers at
right angles to the corner `stMiddle` has value at least `0`. Its value is `1` exactly for four lists,
`±(0, 0, 1, 0)` and `±(1, 1, 0, 1)`, and `2` exactly for six, `±(1, −1, 0, 0)`, `±(1, 1, 1, 1)` and
`±(1, 1, −1, 1)`. The corner itself has value `−2`, so the mirror in it also keeps the whole-number points
(`spacetime_mirror`). In the proof, with `x₀ + x₁ = 2 x₃` the value is `x₃² + 2 (x₀ − x₃)² + x₂²`. Four, six and ten
count lists, not families. -/
theorem spacetime_middle_corner (x : Fin 4 → ℤ) (hx : stForm x stMiddle = 0) :
    0 ≤ stForm x x ∧
      (stForm x x = 1 ↔
        (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 1 ∧ x 3 = 0) ∨ (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = -1 ∧ x 3 = 0) ∨
          (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 0 ∧ x 3 = 1) ∨ (x 0 = -1 ∧ x 1 = -1 ∧ x 2 = 0 ∧ x 3 = -1)) ∧
      (stForm x x = 2 ↔
        (x 0 = 1 ∧ x 1 = -1 ∧ x 2 = 0 ∧ x 3 = 0) ∨ (x 0 = -1 ∧ x 1 = 1 ∧ x 2 = 0 ∧ x 3 = 0) ∨
          (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 1) ∨ (x 0 = -1 ∧ x 1 = -1 ∧ x 2 = -1 ∧ x 3 = -1) ∨
          (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = -1 ∧ x 3 = 1) ∨ (x 0 = -1 ∧ x 1 = -1 ∧ x 2 = 1 ∧ x 3 = -1)) := by
  have hN : stForm x x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 - x 3 * x 3 := rfl
  rw [stForm_eval x stMiddle 1 1 0 2 (by decide +kernel)] at hx
  rw [hN]
  have hs : x 0 + x 1 - 2 * x 3 = 0 := by omega
  have hv : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 - x 3 * x 3 = x 3 ^ 2 + 2 * (x 0 - x 3) ^ 2 + x 2 ^ 2 := by
    linear_combination (x 1 - x 0 + 2 * x 3) * hs
  have key : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 - x 3 * x 3 ≤ 2 →
      x 0 ∈ Finset.Icc (-2 : ℤ) 2 ∧ x 1 ∈ Finset.Icc (-2 : ℤ) 2 ∧ x 2 ∈ Finset.Icc (-1 : ℤ) 1 ∧
        x 3 ∈ Finset.Icc (-1 : ℤ) 1 := by
    intro hle
    have b3 := sq_lt_four (t := x 3) (by linarith [sq_nonneg (x 0 - x 3), sq_nonneg (x 2)])
    have b2 := sq_lt_four (t := x 2) (by linarith [sq_nonneg (x 0 - x 3), sq_nonneg (x 3)])
    have be := sq_lt_four (t := x 0 - x 3) (by linarith [sq_nonneg (x 2), sq_nonneg (x 3)])
    have r0 : -2 ≤ x 0 ∧ x 0 ≤ 2 := by omega
    have r1 : -2 ≤ x 1 ∧ x 1 ≤ 2 := by omega
    exact ⟨Finset.mem_Icc.2 r0, Finset.mem_Icc.2 r1, Finset.mem_Icc.2 b2, Finset.mem_Icc.2 b3⟩
  refine ⟨?_, ⟨fun h1 => ?_, fun hc => ?_⟩, fun h2 => ?_, fun hc => ?_⟩
  · linarith [sq_nonneg (x 0 - x 3), sq_nonneg (x 2), sq_nonneg (x 3)]
  · obtain ⟨m0, m1, m2, m3⟩ := key (by omega)
    exact (middle_corner_table (x 0) m0 (x 1) m1 (x 2) m2 (x 3) m3 hs).1.1 h1
  · have hr : (-2 ≤ x 0 ∧ x 0 ≤ 2) ∧ (-2 ≤ x 1 ∧ x 1 ≤ 2) ∧ (-1 ≤ x 2 ∧ x 2 ≤ 1) ∧ -1 ≤ x 3 ∧ x 3 ≤ 1 := by
      omega
    exact (middle_corner_table (x 0) (Finset.mem_Icc.2 hr.1) (x 1) (Finset.mem_Icc.2 hr.2.1) (x 2)
      (Finset.mem_Icc.2 hr.2.2.1) (x 3) (Finset.mem_Icc.2 hr.2.2.2) hs).1.2 hc
  · obtain ⟨m0, m1, m2, m3⟩ := key (by omega)
    exact (middle_corner_table (x 0) m0 (x 1) m1 (x 2) m2 (x 3) m3 hs).2.1 h2
  · have hr : (-2 ≤ x 0 ∧ x 0 ≤ 2) ∧ (-2 ≤ x 1 ∧ x 1 ≤ 2) ∧ (-1 ≤ x 2 ∧ x 2 ≤ 1) ∧ -1 ≤ x 3 ∧ x 3 ≤ 1 := by
      omega
    exact (middle_corner_table (x 0) (Finset.mem_Icc.2 hr.1) (x 1) (Finset.mem_Icc.2 hr.2.1) (x 2)
      (Finset.mem_Icc.2 hr.2.2.1) (x 3) (Finset.mem_Icc.2 hr.2.2.2) hs).2.2 hc

/-- **Three mirror lists at right angles to one another: at two corners, not at the third.** The three lists
`stTickTriple` have value `1` and are at right angles to the tick `stTick` and to one another. The three lists
`stMiddleTriple` have values `1`, `1` and `2` and are at right angles to the corner `stMiddle` and to one another.
Among the eight lists `stCornerMirrors` at right angles to the corner `stCorner` no three are at right angles to one
another. Three mirrors in lists at right angles to one another, applied one after the other, reverse every list at
right angles to the corner (by hand, not formalised). Three counts mirrors, not families. -/
theorem spacetime_corner_triples :
    ((∀ k : Fin 3, stForm (stTickTriple k) stTick = 0 ∧ stForm (stTickTriple k) (stTickTriple k) = 1) ∧
        ∀ k l : Fin 3, k ≠ l → stForm (stTickTriple k) (stTickTriple l) = 0) ∧
      ((∀ k : Fin 3, stForm (stMiddleTriple k) stMiddle = 0) ∧
        (stForm (stMiddleTriple 0) (stMiddleTriple 0) = 1 ∧ stForm (stMiddleTriple 1) (stMiddleTriple 1) = 1 ∧
          stForm (stMiddleTriple 2) (stMiddleTriple 2) = 2) ∧
        ∀ k l : Fin 3, k ≠ l → stForm (stMiddleTriple k) (stMiddleTriple l) = 0) ∧
      ∀ i j k : Fin 8, ¬(stForm (stCornerMirrors i) (stCornerMirrors j) = 0 ∧
        stForm (stCornerMirrors i) (stCornerMirrors k) = 0 ∧ stForm (stCornerMirrors j) (stCornerMirrors k) = 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The mirrors at the corner `(1, 1, 1, 3)` keep a cubic.** Let `v` be a list of value `2` at right angles to the
corner `stCorner`, one of the eight of `spacetime_corner_mirrors`, and let `y` be the image of a list `x` under the
mirror in `v`: `y = x − (x · v) v`, with `x · v` the overlap under `stForm`. Then `stCubic y = stCubic x`. In the
proof, the mirrors in the six lists of the hexagon exchange two of the first three entries, and the mirror in the
weak pair changes the first three entries by the same amount. -/
theorem spacetime_corner_cubic (x y v : Fin 4 → ℤ) (hv : stForm v stCorner = 0) (hval : stForm v v = 2)
    (hy : ∀ i, y i = x i - stForm x v * v i) : stCubic y = stCubic x := by
  have hc : stCubic y = (2 * y 0 - y 1 - y 2) * (2 * y 1 - y 0 - y 2) * (2 * y 2 - y 0 - y 1) := rfl
  have hd : stCubic x = (2 * x 0 - x 1 - x 2) * (2 * x 1 - x 0 - x 2) * (2 * x 2 - x 0 - x 1) := rfl
  rw [hc, hd, hy 0, hy 1, hy 2]
  rcases (spacetime_corner_mirrors v hv).2.2.1 hval with
    ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · rw [stForm_eval x v 1 (-1) 0 0 ⟨h0, h1, h2, h3⟩, h0, h1, h2]
    ring
  · rw [stForm_eval x v (-1) 1 0 0 ⟨h0, h1, h2, h3⟩, h0, h1, h2]
    ring
  · rw [stForm_eval x v 1 0 (-1) 0 ⟨h0, h1, h2, h3⟩, h0, h1, h2]
    ring
  · rw [stForm_eval x v (-1) 0 1 0 ⟨h0, h1, h2, h3⟩, h0, h1, h2]
    ring
  · rw [stForm_eval x v 0 1 (-1) 0 ⟨h0, h1, h2, h3⟩, h0, h1, h2]
    ring
  · rw [stForm_eval x v 0 (-1) 1 0 ⟨h0, h1, h2, h3⟩, h0, h1, h2]
    ring
  · rw [stForm_eval x v 1 1 1 1 ⟨h0, h1, h2, h3⟩, h0, h1, h2]
    ring
  · rw [stForm_eval x v (-1) (-1) (-1) (-1) ⟨h0, h1, h2, h3⟩, h0, h1, h2]
    ring

/-- **Reversing a list changes the sign of the cubic.** If `y` is the list `x` reversed, then
`stCubic y = −stCubic x`. The list `(1, 1, −2, 0)` is at right angles to the corner `stCorner` and its cubic is
`−54`, not `0`. With `spacetime_corner_cubic`: no product of the mirrors at this corner sends that list to its
reverse (by hand, one mirror at a time). So here, unlike at the other two corners (`spacetime_corner_triples`), the
reversal of the lists at right angles to the corner is not a product of the mirrors of the corner. -/
theorem spacetime_corner_cubic_odd :
    (∀ x y : Fin 4 → ℤ, (∀ i, y i = -x i) → stCubic y = -stCubic x) ∧
      stForm ![1, 1, -2, 0] stCorner = 0 ∧ stCubic ![1, 1, -2, 0] = -54 := by
  refine ⟨fun x y hy => ?_, by decide +kernel, by decide +kernel⟩
  have hc : stCubic y = (2 * y 0 - y 1 - y 2) * (2 * y 1 - y 0 - y 2) * (2 * y 2 - y 0 - y 1) := rfl
  have hd : stCubic x = (2 * x 0 - x 1 - x 2) * (2 * x 1 - x 0 - x 2) * (2 * x 2 - x 0 - x 1) := rfl
  rw [hc, hd, hy 0, hy 1, hy 2]
  ring

end ThreeCorners

/-! ### Counting light rays only, another direction of time spreads the grid widest

The section on the widest spacing asks for the direction of time whose shortest nonzero whole-number list is longest. A
second version of that question looks only at the lists of value `0` under `stForm`, the light rays of the grid. For the
theories of free particles on a torus these are the states without spin, and the largest gap among them is studied
beside the largest gap among all states (A. Mehra, arXiv:2612.03720, introduction). This section answers the second
version for the grid of `stForm`, and the answer is not the corner `(1, 1, 1, 3)`:

* `spacetime_light_tick`: for the tick `(0, 0, 0, 1)` every nonzero list of value `0` has squared length at least `2`,
  and the list `(1, 0, 0, 1)` has squared length `2`.
* `spacetime_light_corner`: for the corner the three lists `cellBase` of value `0` have squared length `4/3`.
* `spacetime_light_bound`: for every whole-number direction of time some nonzero list of value `0` has squared length at
  most `2`.
* `spacetime_light_unique`: a whole-number direction of time for which it is never below `2` is carried by finitely many
  mirrors in lists of value `2` to a multiple of the tick.

At right angles to the tick there are twelve lists of value `2` (`spacetime_tick_corner`), the pattern of the roots of
`SU(4)` (textbook), and at right angles to the corner there are eight, those of colour and of the weak force
(`spacetime_corner_mirrors`). So the statement that the widest spacing picks the corner depends on which lists are
counted.

What is not formalised. The statements are about whole-number directions of time. For all real ones the result is
published in the paper already used for the widest spacing: the largest value is `2` in up to six dimensions, and in
four it is reached at one point up to the symmetries of the grid, `(0, 0, 0, 1)` (C. Bavard, Comment. Math. Helv. 82
(2007), 39–60, Proposition 3.4 and Table 4). The torus theories of the first paragraph have an even ruler and as many
directions of time as of space, unlike `stForm`. Nothing here says which of the two versions, if any, a physical theory
should ask for. The statements were written after the answer was known. Three, eight and twelve count lists, not
families. -/

section LightSpacing

/-- The direction of time `t` spreads the light rays of the grid at least as wide as the tick `(0, 0, 0, 1)` does
(`spacetime_light_tick`): every nonzero whole-number list of value `0` has squared length at least `2` for `t`. Without
division: `2 (−t·t) ≤ stLength t p`. -/
def StLightWidest (t : Fin 4 → ℤ) : Prop :=
  ∀ p : Fin 4 → ℤ, p ≠ 0 → stForm p p = 0 → 2 * (-(stForm t t)) ≤ stLength t p

/-- **For the tick every light ray has squared length at least `2`.** The tick `stTick = (0, 0, 0, 1)` has the
property `StLightWidest`, and the list `(1, 0, 0, 1)`, the first of the lists `cellBase`, has value `0` and squared
length exactly `2` for it. By `spacetime_light_bound` no whole-number direction of time does better. -/
theorem spacetime_light_tick :
    StLightWidest stTick ∧ stForm (cellBase 0) (cellBase 0) = 0 ∧
      stLength stTick (cellBase 0) = 2 * (-(stForm stTick stTick)) := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  intro p hp h0
  have hT : stForm stTick stTick = -1 := by decide +kernel
  have e : stForm stTick p = -(p 3) := by
    rw [stForm_comm stTick p, stForm_eval p stTick 0 0 0 1 (by decide +kernel)]
    ring
  have hN : p 0 * p 0 + p 1 * p 1 + p 2 * p 2 - p 3 * p 3 = 0 := h0
  have q0 := mul_self_nonneg (p 0)
  have q1 := mul_self_nonneg (p 1)
  have q2 := mul_self_nonneg (p 2)
  have h3 : p 3 ≠ 0 := by
    intro h
    rw [h] at hN
    exact hp (eq_zero_of_entries p (mul_self_eq_zero.mp (by linarith)) (mul_self_eq_zero.mp (by linarith))
      (mul_self_eq_zero.mp (by linarith)) h)
  have h4 : 0 < p 3 * p 3 := mul_self_pos.mpr h3
  have h5 : 1 ≤ p 3 * p 3 := by omega
  simp only [stLength]
  rw [hT, h0, e]
  linarith

/-- **For the corner three light rays are shorter.** The three lists `cellBase`, `(1, 0, 0, 1)`, `(0, 1, 0, 1)` and
`(0, 0, 1, 1)`, have value `0` and squared length `4/3` for the corner `stCorner = (1, 1, 1, 3)`. So the corner does not
have the property `StLightWidest`. -/
theorem spacetime_light_corner :
    (∀ k : Fin 3, stForm (cellBase k) (cellBase k) = 0 ∧
        3 * stLength stCorner (cellBase k) = 4 * (-(stForm stCorner stCorner))) ∧
      ¬ StLightWidest stCorner := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have h1 := h (cellBase 0) (ne_zero_of_entry (cellBase 0) 0 (by decide +kernel)) (by decide +kernel)
  revert h1
  decide +kernel

/-- A mirror in a list of value `2` keeps the property `StLightWidest`. -/
private theorem light_mirror (v t : Fin 4 → ℤ) (hv : stForm v v = 2) (hw : StLightWidest t) :
    StLightWidest (stMirror v t) := by
  intro p hp hp0
  have h0 : stForm (stMirror v p) (stMirror v p) = 0 := by
    rw [stMirror_form v p p hv]
    exact hp0
  have h := hw (stMirror v p) (stMirror_ne_zero v p hv hp) h0
  have e1 := stLength_mirror v (stMirror v t) p hv
  rw [stMirror_invol v t hv] at e1
  rw [stMirror_form v t t hv, ← e1]
  exact h

/-- Inside the tent the light ray towards the largest entry of space is short: if `0 ≤ b ≤ a`, `0 ≤ c ≤ a` and
`a + b + c ≤ d`, then `(d − a)² ≤ d² − a² − b² − c²`. -/
private theorem light_scalar (a b c d : ℤ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hba : b ≤ a) (hca : c ≤ a)
    (hd : a + b + c ≤ d) : (d - a) * (d - a) ≤ d * d - a * a - b * b - c * c := by
  have h1 : 0 ≤ a * (d - a - b - c) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ b * (2 * a - b) := mul_nonneg hb (by linarith)
  have h3 : 0 ≤ c * (2 * a - c) := mul_nonneg hc (by linarith)
  linarith

/-- The case of equality in `light_scalar`: if moreover `0 < d² − a² − b² − c² ≤ (d − a)²`, then `a`, `b` and `c` are
`0`. -/
private theorem light_equal (a b c d : ℤ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hba : b ≤ a) (hca : c ≤ a)
    (hd : a + b + c ≤ d) (hM : 0 < d * d - a * a - b * b - c * c)
    (h : d * d - a * a - b * b - c * c ≤ (d - a) * (d - a)) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1 : 0 ≤ a * (d - a - b - c) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ b * (2 * a - b) := mul_nonneg hb (by linarith)
  have h3 : 0 ≤ c * (2 * a - c) := mul_nonneg hc (by linarith)
  have z1 : a * (d - a - b - c) = 0 := le_antisymm (by linarith) h1
  have z2 : b * (2 * a - b) = 0 := le_antisymm (by linarith) h2
  have z3 : c * (2 * a - c) = 0 := le_antisymm (by linarith) h3
  have hb0 : b = 0 := by
    rcases mul_eq_zero.mp z2 with k | k
    · exact k
    · omega
  have hc0 : c = 0 := by
    rcases mul_eq_zero.mp z3 with k | k
    · exact k
    · omega
  have ha0 : a = 0 := by
    rcases mul_eq_zero.mp z1 with k | k
    · exact k
    · exfalso
      have hda : d = a := by omega
      rw [hda, hb0, hc0] at hM
      linarith
  exact ⟨ha0, hb0, hc0⟩

/-- For every direction of time `t` and each of the three directions of space there is a nonzero list of value `0` with
cleared length `2 (|t₃| − |tᵢ|)²`: the signs of `tᵢ` and of `t₃` at those two places, and `0` elsewhere. -/
private theorem light_lists (t : Fin 4 → ℤ) :
    (∃ p : Fin 4 → ℤ, p ≠ 0 ∧ stForm p p = 0 ∧ stLength t p = 2 * ((|t 3| - |t 0|) * (|t 3| - |t 0|))) ∧
      (∃ p : Fin 4 → ℤ, p ≠ 0 ∧ stForm p p = 0 ∧ stLength t p = 2 * ((|t 3| - |t 1|) * (|t 3| - |t 1|))) ∧
      ∃ p : Fin 4 → ℤ, p ≠ 0 ∧ stForm p p = 0 ∧ stLength t p = 2 * ((|t 3| - |t 2|) * (|t 3| - |t 2|)) := by
  choose v hv hu using fun i : Fin 4 => abs_as_sign (t i)
  have hne : v 3 ≠ 0 := by
    intro h
    have h1 := hv 3
    rw [h] at h1
    norm_num at h1
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨p, p0, p1, p2, p3⟩ : ∃ p : Fin 4 → ℤ, p 0 = v 0 ∧ p 1 = 0 ∧ p 2 = 0 ∧ p 3 = v 3 :=
      ⟨![v 0, 0, 0, v 3], rfl, rfl, rfl, rfl⟩
    have hN : stForm p p = 0 := by
      rw [stForm_eval p p (v 0) 0 0 (v 3) ⟨p0, p1, p2, p3⟩, p0, p3]
      linear_combination hv 0 - hv 3
    have hT : stForm t p = |t 0| - |t 3| := by
      rw [stForm_eval t p (v 0) 0 0 (v 3) ⟨p0, p1, p2, p3⟩]
      linear_combination hu 3 - hu 0
    refine ⟨p, ne_zero_of_entry p 3 (by rw [p3]; exact hne), hN, ?_⟩
    simp only [stLength]
    rw [hN, hT]
    ring
  · obtain ⟨p, p0, p1, p2, p3⟩ : ∃ p : Fin 4 → ℤ, p 0 = 0 ∧ p 1 = v 1 ∧ p 2 = 0 ∧ p 3 = v 3 :=
      ⟨![0, v 1, 0, v 3], rfl, rfl, rfl, rfl⟩
    have hN : stForm p p = 0 := by
      rw [stForm_eval p p 0 (v 1) 0 (v 3) ⟨p0, p1, p2, p3⟩, p1, p3]
      linear_combination hv 1 - hv 3
    have hT : stForm t p = |t 1| - |t 3| := by
      rw [stForm_eval t p 0 (v 1) 0 (v 3) ⟨p0, p1, p2, p3⟩]
      linear_combination hu 3 - hu 1
    refine ⟨p, ne_zero_of_entry p 3 (by rw [p3]; exact hne), hN, ?_⟩
    simp only [stLength]
    rw [hN, hT]
    ring
  · obtain ⟨p, p0, p1, p2, p3⟩ : ∃ p : Fin 4 → ℤ, p 0 = 0 ∧ p 1 = 0 ∧ p 2 = v 2 ∧ p 3 = v 3 :=
      ⟨![0, 0, v 2, v 3], rfl, rfl, rfl, rfl⟩
    have hN : stForm p p = 0 := by
      rw [stForm_eval p p 0 0 (v 2) (v 3) ⟨p0, p1, p2, p3⟩, p2, p3]
      linear_combination hv 2 - hv 3
    have hT : stForm t p = |t 2| - |t 3| := by
      rw [stForm_eval t p 0 0 (v 2) (v 3) ⟨p0, p1, p2, p3⟩]
      linear_combination hu 3 - hu 2
    refine ⟨p, ne_zero_of_entry p 3 (by rw [p3]; exact hne), hN, ?_⟩
    simp only [stLength]
    rw [hN, hT]
    ring

/-- Inside the tent `|t₀| + |t₁| + |t₂| ≤ |t₃|` some light ray has squared length at most `2`: the one towards the
largest of `|t₀|`, `|t₁|` and `|t₂|`. -/
private theorem tent_light (t : Fin 4 → ℤ) (h : |t 0| + |t 1| + |t 2| ≤ |t 3|) :
    ∃ p : Fin 4 → ℤ, p ≠ 0 ∧ stForm p p = 0 ∧ stLength t p ≤ 2 * (-(stForm t t)) := by
  have hN : stForm t t = t 0 * t 0 + t 1 * t 1 + t 2 * t 2 - t 3 * t 3 := rfl
  have a0 := abs_nonneg (t 0)
  have a1 := abs_nonneg (t 1)
  have a2 := abs_nonneg (t 2)
  have s0 := abs_mul_abs_self (t 0)
  have s1 := abs_mul_abs_self (t 1)
  have s2 := abs_mul_abs_self (t 2)
  have s3 := abs_mul_abs_self (t 3)
  obtain ⟨⟨p, hp, hp0, hpl⟩, ⟨q, hq, hq0, hql⟩, ⟨r, hr, hr0, hrl⟩⟩ := light_lists t
  have c0 : |t 1| ≤ |t 0| → |t 2| ≤ |t 0| →
      ∃ p : Fin 4 → ℤ, p ≠ 0 ∧ stForm p p = 0 ∧ stLength t p ≤ 2 * (-(stForm t t)) := by
    intro h1 h2
    have k := light_scalar (|t 0|) (|t 1|) (|t 2|) (|t 3|) a1 a2 h1 h2 (by linarith)
    refine ⟨p, hp, hp0, ?_⟩
    rw [hpl, hN]
    linarith
  have c1 : |t 0| ≤ |t 1| → |t 2| ≤ |t 1| →
      ∃ p : Fin 4 → ℤ, p ≠ 0 ∧ stForm p p = 0 ∧ stLength t p ≤ 2 * (-(stForm t t)) := by
    intro h1 h2
    have k := light_scalar (|t 1|) (|t 0|) (|t 2|) (|t 3|) a0 a2 h1 h2 (by linarith)
    refine ⟨q, hq, hq0, ?_⟩
    rw [hql, hN]
    linarith
  have c2 : |t 0| ≤ |t 2| → |t 1| ≤ |t 2| →
      ∃ p : Fin 4 → ℤ, p ≠ 0 ∧ stForm p p = 0 ∧ stLength t p ≤ 2 * (-(stForm t t)) := by
    intro h1 h2
    have k := light_scalar (|t 2|) (|t 0|) (|t 1|) (|t 3|) a0 a1 h1 h2 (by linarith)
    refine ⟨r, hr, hr0, ?_⟩
    rw [hrl, hN]
    linarith
  rcases le_total (|t 0|) (|t 1|) with h01 | h10
  · rcases le_total (|t 1|) (|t 2|) with h12 | h21
    · exact c2 (le_trans h01 h12) h12
    · exact c1 h01 h21
  · rcases le_total (|t 0|) (|t 2|) with h02 | h20
    · exact c2 h02 (le_trans h10 h02)
    · exact c0 h10 h20

/-- Inside the tent `|t₀| + |t₁| + |t₂| ≤ |t₃|`, a direction of time with the property `StLightWidest` has
`t₀ = t₁ = t₂ = 0`. -/
private theorem tent_light_unique (t : Fin 4 → ℤ) (ht : stForm t t < 0) (h : |t 0| + |t 1| + |t 2| ≤ |t 3|)
    (hw : StLightWidest t) : t 0 = 0 ∧ t 1 = 0 ∧ t 2 = 0 := by
  have hN : stForm t t = t 0 * t 0 + t 1 * t 1 + t 2 * t 2 - t 3 * t 3 := rfl
  have a0 := abs_nonneg (t 0)
  have a1 := abs_nonneg (t 1)
  have a2 := abs_nonneg (t 2)
  have s0 := abs_mul_abs_self (t 0)
  have s1 := abs_mul_abs_self (t 1)
  have s2 := abs_mul_abs_self (t 2)
  have s3 := abs_mul_abs_self (t 3)
  obtain ⟨⟨p, hp, hp0, hpl⟩, ⟨q, hq, hq0, hql⟩, ⟨r, hr, hr0, hrl⟩⟩ := light_lists t
  have w0 := hw p hp hp0
  have w1 := hw q hq hq0
  have w2 := hw r hr hr0
  rw [hpl] at w0
  rw [hql] at w1
  rw [hrl] at w2
  rw [hN] at ht w0 w1 w2
  have c0 : |t 1| ≤ |t 0| → |t 2| ≤ |t 0| → t 0 = 0 ∧ t 1 = 0 ∧ t 2 = 0 := by
    intro h1 h2
    obtain ⟨e0, e1, e2⟩ :=
      light_equal (|t 0|) (|t 1|) (|t 2|) (|t 3|) a1 a2 h1 h2 (by linarith) (by linarith) (by linarith)
    exact ⟨abs_eq_zero.mp e0, abs_eq_zero.mp e1, abs_eq_zero.mp e2⟩
  have c1 : |t 0| ≤ |t 1| → |t 2| ≤ |t 1| → t 0 = 0 ∧ t 1 = 0 ∧ t 2 = 0 := by
    intro h1 h2
    obtain ⟨e1, e0, e2⟩ :=
      light_equal (|t 1|) (|t 0|) (|t 2|) (|t 3|) a0 a2 h1 h2 (by linarith) (by linarith) (by linarith)
    exact ⟨abs_eq_zero.mp e0, abs_eq_zero.mp e1, abs_eq_zero.mp e2⟩
  have c2 : |t 0| ≤ |t 2| → |t 1| ≤ |t 2| → t 0 = 0 ∧ t 1 = 0 ∧ t 2 = 0 := by
    intro h1 h2
    obtain ⟨e2, e0, e1⟩ :=
      light_equal (|t 2|) (|t 0|) (|t 1|) (|t 3|) a0 a1 h1 h2 (by linarith) (by linarith) (by linarith)
    exact ⟨abs_eq_zero.mp e0, abs_eq_zero.mp e1, abs_eq_zero.mp e2⟩
  rcases le_total (|t 0|) (|t 1|) with h01 | h10
  · rcases le_total (|t 1|) (|t 2|) with h12 | h21
    · exact c2 (le_trans h01 h12) h12
    · exact c1 h01 h21
  · rcases le_total (|t 0|) (|t 2|) with h02 | h20
    · exact c2 h02 (le_trans h10 h02)
    · exact c0 h10 h20

/-- The descent behind `spacetime_light_bound`, on a bound `n` for `t₃²`. -/
private theorem light_descent : ∀ (n : ℕ) (t : Fin 4 → ℤ), t 3 * t 3 ≤ (n : ℤ) → stForm t t < 0 →
    ∃ p : Fin 4 → ℤ, p ≠ 0 ∧ stForm p p = 0 ∧ stLength t p ≤ 2 * (-(stForm t t)) := by
  intro n
  induction n with
  | zero =>
    intro t hn ht
    exfalso
    have hN : stForm t t = t 0 * t 0 + t 1 * t 1 + t 2 * t 2 - t 3 * t 3 := rfl
    have q0 := mul_self_nonneg (t 0)
    have q1 := mul_self_nonneg (t 1)
    have q2 := mul_self_nonneg (t 2)
    omega
  | succ n ih =>
    intro t hn ht
    by_cases h : |t 0| + |t 1| + |t 2| ≤ |t 3|
    · exact tent_light t h
    · obtain ⟨v, hv, hlt⟩ := tent_step t ht (not_le.mp h)
      have ht' : stForm (stMirror v t) (stMirror v t) < 0 := by
        rw [stMirror_form v t t hv]
        exact ht
      obtain ⟨p, hp, hp0, hpl⟩ := ih (stMirror v t) (by omega) ht'
      refine ⟨stMirror v p, stMirror_ne_zero v p hv hp, ?_, ?_⟩
      · rw [stMirror_form v p p hv]
        exact hp0
      · have e1 := stLength_mirror v (stMirror v t) p hv
        rw [stMirror_invol v t hv] at e1
        rw [stMirror_form v t t hv] at hpl
        rw [e1]
        exact hpl

/-- The descent behind `spacetime_light_unique`, on a bound `n` for `t₃²`. -/
private theorem light_unique_descent : ∀ (n : ℕ) (t : Fin 4 → ℤ), t 3 * t 3 ≤ (n : ℤ) → stForm t t < 0 →
    StLightWidest t → ∃ vs : List (Fin 4 → ℤ), (∀ v ∈ vs, stForm v v = 2) ∧
      stMirrors vs t 0 = 0 ∧ stMirrors vs t 1 = 0 ∧ stMirrors vs t 2 = 0 ∧ stMirrors vs t 3 ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro t hn ht _
    exfalso
    have hN : stForm t t = t 0 * t 0 + t 1 * t 1 + t 2 * t 2 - t 3 * t 3 := rfl
    have q0 := mul_self_nonneg (t 0)
    have q1 := mul_self_nonneg (t 1)
    have q2 := mul_self_nonneg (t 2)
    omega
  | succ n ih =>
    intro t hn ht hw
    by_cases h : |t 0| + |t 1| + |t 2| ≤ |t 3|
    · obtain ⟨e0, e1, e2⟩ := tent_light_unique t ht h hw
      have e3 : t 3 ≠ 0 := by
        intro h3
        have hN : t 0 * t 0 + t 1 * t 1 + t 2 * t 2 - t 3 * t 3 < 0 := ht
        rw [e0, e1, e2, h3] at hN
        norm_num at hN
      exact ⟨[], fun w hw' => absurd hw' List.not_mem_nil, e0, e1, e2, e3⟩
    · obtain ⟨v, hv, hlt⟩ := tent_step t ht (not_le.mp h)
      have ht' : stForm (stMirror v t) (stMirror v t) < 0 := by
        rw [stMirror_form v t t hv]
        exact ht
      obtain ⟨vs, hvs, e0, e1, e2, e3⟩ := ih (stMirror v t) (by omega) ht' (light_mirror v t hv hw)
      refine ⟨v :: vs, ?_, e0, e1, e2, e3⟩
      intro w hw'
      rcases List.mem_cons.1 hw' with h' | h'
      · rw [h']
        exact hv
      · exact hvs w h'

/-- **No whole-number direction of time spreads the light rays wider than the tick.** Let `t` be a list of four whole
numbers of negative value under `stForm`. Then some nonzero list `p` of value `0` has squared length at most `2` for
`t`: `stLength t p ≤ 2 (−t·t)`. For all real directions of time this is part of a theorem of Bavard (Comment. Math.
Helv. 82 (2007), Proposition 3.4), which is not formalised here. -/
theorem spacetime_light_bound (t : Fin 4 → ℤ) (ht : stForm t t < 0) :
    ∃ p : Fin 4 → ℤ, p ≠ 0 ∧ stForm p p = 0 ∧ stLength t p ≤ 2 * (-(stForm t t)) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = t 3 * t 3 :=
    ⟨(t 3 * t 3).toNat, Int.toNat_of_nonneg (mul_self_nonneg (t 3))⟩
  exact light_descent n t (le_of_eq hn.symm) ht

/-- **Only the tick spreads the light rays that wide.** Let `t` be a list of four whole numbers of negative value under
`stForm` for which every nonzero list of value `0` has squared length at least `2` (`StLightWidest`). Then there are
finitely many lists of value `2` whose mirrors `stMirror`, applied one after another, take `t` to a list `(0, 0, 0, c)`
with `c` not `0`: a multiple of the tick. By `spacetime_mirror_keeps` the mirrors keep the ruler and the lengths. -/
theorem spacetime_light_unique (t : Fin 4 → ℤ) (ht : stForm t t < 0) (hw : StLightWidest t) :
    ∃ vs : List (Fin 4 → ℤ), (∀ v ∈ vs, stForm v v = 2) ∧
      stMirrors vs t 0 = 0 ∧ stMirrors vs t 1 = 0 ∧ stMirrors vs t 2 = 0 ∧ stMirrors vs t 3 ≠ 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = t 3 * t 3 :=
    ⟨(t 3 * t 3).toNat, Int.toNat_of_nonneg (mul_self_nonneg (t 3))⟩
  exact light_unique_descent n t (le_of_eq hn.symm) ht hw

end LightSpacing

/-! ### An axion's couplings as a ruler, and three colours

An axion is a hypothetical light particle, looked for as a possible form of dark matter; none has been seen. It
would couple to the three forces of the Standard Model through three whole numbers: `K₃` for colour, `K₂` for the weak
force and `K₁` for hypercharge, with the charges counted as `6Y`. When the group is the one of one family, with its
lock of order six, the three numbers obey a published rule (Choi, Forslund, Lam and Shao, arXiv:2309.03937,
eq. (2.21); see also Reece, arXiv:2309.03939): `K₁` is a multiple of `6` and `24 K₃ + 18 K₂ + K₁` is a multiple of
`36`. This section reads the rule as a ruler on the grid of the section `SplitRuler` for `3 + 2` places, the lists of
five whole numbers that add up to `0`, which are the magnetic charges the group allows (textbook), and asks when that
ruler has no gaps.

* `axion_rule_iff`, `axion_ruler_parts`: the rule holds exactly when `K₁ = 12 K₃ + 18 K₂ + 36 r` for a whole number
  `r`. Then `36` times the value of a list under the ruler with the three numbers `K₃`, `K₂`, `r` is a colour part
  with factor `K₃`, a weak part with factor `K₂` and a hypercharge part with factor `K₁`. The ruler `blockRuler p q r`
  gives two lists `p` times the plain overlap of their first blocks, plus `q` times that of their second blocks, plus
  `r` times the product of the sums of their first blocks, and the same in either order (`block_ruler_symm`). For
  `p = q = 1` it is `splitRuler r`, with the same sense of no gaps (`block_ruler_split`, `block_gap_free_split`).
* `block_gap_free_iff`: on `m + n` places, with at least one place in each block, `blockRuler p q r` has no gaps
  exactly when `p = ±1` or `m = 1`, `q = ±1` or `n = 1`, and `n p + m q + m n r = ±1`.
* `axion_gap_free_above`, `axion_gap_free_six`: for `3 + 2` there are two such rulers up to an overall sign,
  `(K₃, K₂, r) = (1, 1, −1)`, the ruler of whole-number spacetime points of `spacetime_frame_ruler`, and
  `(1, −1, 0)`. They are the choices with `|K₃| = |K₂| = 1` and `|K₁| = 6`.
* `block_ruler_one_place`, `axion_gap_free_below`: when the Higgs field takes its value the weak force breaks, and the
  magnetic charges that stay free are the lists whose last entry is `0` (textbook): lists on `3 + 1` places. There
  the ruler has no gaps exactly when `K₃ = ±1` and `K₂ + r = 0`, and it is then the plain overlap of three whole
  numbers, up to the sign.
* `block_gap_free_two_scales`: ask for no gaps both before and after one place is taken from the second block. With at
  least two places in the first block and at least one left in the second, that happens only for `3 + 2` places and
  `(p, q, r) = ±(1, 1, −1)`. `block_gap_free_swap`: exchanging the two blocks changes nothing. `block_gap_free_one`:
  when the first block has one place, every size of the second is possible, so the condition on the first block is
  needed.
* `block_gap_free_charge`, `block_gap_free_any_charge`: the same for a Higgs field with any list of charges. A ruler
  with no gaps keeps none on the lists of charge `0` exactly when the list that matches the charges of the field has
  value `1` or `−1`. With at least two places in each block, that can happen only for `3 + 2` or `2 + 3` places and
  `(p, q, r) = ±(1, 1, −1)`, whatever the charges of the field. `axion_higgs_list`: for `3 + 2` and the Higgs field of
  the Standard Model the matching list is `(1, 1, 1 | −2, −1)`, of value `−1`.
* `axion_light_number`, `axion_light_below`, `axion_light_above`: how strongly an axion of a given mass couples to
  light goes with the size of `E/N − 1.92(4)` (the same paper, eq. (3.2)), where `E = (K₁ + 18 K₂)/36` and `N = K₃/2`
  (eqs. (2.3) and (2.4)), so the whole numbers enter through `E/N`. It is `2/3 + 2 (K₂ + r)/K₃`. No gaps after the weak
  force breaks gives `E/N = 2/3`; no gaps before it breaks gives `2/3` or `−4/3`; the couplings of SU(5), `(1, 1, 0)`,
  whose ruler has gaps, give `8/3`.

What is not formalised. That an axion exists, and that its couplings are such numbers, is physics and is taken from
the papers. That a ruler with no gaps means that one turn of the axion hands each allowed electric charge to exactly
one magnetic charge is a reading, by hand. The two blocks are put in, and so is a Higgs field whose value sits at one
list of charges: a field that takes two places at once allows every size `m ≥ 2` of the first block, since
`blockRuler 1 (−1) 0` has no gaps on `m + (m + 1)` and on `m + (m − 1)` places (`block_gap_free_iff`). Before the weak
force breaks the ruler also depends on how the phases of the quarks and leptons are chosen (next section). Nothing here
says why an axion should have a ruler with no gaps. The value `2/3` is not special to these rulers: a single heavy
quark with the charge of the down quark gives it too. No mass follows, neither for the axion nor for any known
particle. Three is the number of places of the first block, which is the number of colours, and not a number of
families. The statements were written after the answer was known. -/

section AxionRuler

/-- The ruler `blockRuler p q r` on lists of whole numbers on `m + n` places, `m` in a first block and `n` in a
second. The overlap of the lists `(a, b)` and `(a', b')` is `p` times `∑ aᵢ a'ᵢ`, plus `q` times `∑ bⱼ b'ⱼ`, plus `r`
times the product of the sums of the two first blocks. -/
def blockRuler {m n : ℕ} (p q r : ℤ) (a : Fin m → ℤ) (b : Fin n → ℤ) (a' : Fin m → ℤ) (b' : Fin n → ℤ) : ℤ :=
  p * (∑ i, a i * a' i) + q * (∑ j, b j * b' j) + r * ((∑ i, a i) * ∑ i, a' i)

/-- The ruler `blockRuler p q r` has no gaps on the grid of the lists whose entries add up to `0`: for every list
`(c, d)` of whole numbers there is a list `(a, b)` of the grid whose overlap with each list `(a', b')` of the grid is
`∑ cᵢ a'ᵢ + ∑ dⱼ b'ⱼ`. -/
def BlockGapFree (m n : ℕ) (p q r : ℤ) : Prop :=
  ∀ (c : Fin m → ℤ) (d : Fin n → ℤ), ∃ (a : Fin m → ℤ) (b : Fin n → ℤ),
    (∑ i, a i) + ∑ j, b j = 0 ∧
      ∀ (a' : Fin m → ℤ) (b' : Fin n → ℤ), (∑ i, a' i) + ∑ j, b' j = 0 →
        blockRuler p q r a b a' b' = (∑ i, c i * a' i) + ∑ j, d j * b' j

/-- The number `E/N` that fixes how strongly an axion of a given mass couples to light, from its couplings `K₃`, `K₂`
and `K₁` to colour, to the weak force and to hypercharge: `E = (K₁ + 18 K₂)/36` and `N = K₃/2` (Choi, Forslund, Lam
and Shao, arXiv:2309.03937, eqs. (2.3) and (2.4)). -/
def axionLight (K₃ K₂ K₁ : ℤ) : ℚ :=
  (((K₁ : ℚ) + 18 * K₂) / 36) / ((K₃ : ℚ) / 2)

/-- **With equal factors `1` it is the ruler of the splits.** `blockRuler 1 1 r` is `splitRuler r`. So for `3 + 2`
places `blockRuler 1 1 (−1)` is the ruler `fiveRuler (−1)` of `spacetime_frame_ruler`, by `split_ruler_five`. -/
theorem block_ruler_split {m n : ℕ} (r : ℤ) (a a' : Fin m → ℤ) (b b' : Fin n → ℤ) :
    blockRuler 1 1 r a b a' b' = splitRuler r a b a' b' := by
  unfold blockRuler splitRuler
  ring

/-- **The overlap is the same in either order.** The ruler `blockRuler p q r` gives two lists the same overlap in
either order. -/
theorem block_ruler_symm {m n : ℕ} (p q r : ℤ) (a a' : Fin m → ℤ) (b b' : Fin n → ℤ) :
    blockRuler p q r a b a' b' = blockRuler p q r a' b' a b := by
  have e1 : ∑ i, a i * a' i = ∑ i, a' i * a i := Finset.sum_congr rfl fun i _ => mul_comm _ _
  have e2 : ∑ j, b j * b' j = ∑ j, b' j * b j := Finset.sum_congr rfl fun j _ => mul_comm _ _
  unfold blockRuler
  linear_combination p * e1 + q * e2

/-- **With equal factors `1` the two senses of no gaps agree.** `BlockGapFree m n 1 1 r` and `SplitGapFree m n r` are
the same condition, by `block_ruler_split`. -/
theorem block_gap_free_split (m n : ℕ) (r : ℤ) : BlockGapFree m n 1 1 r ↔ SplitGapFree m n r := by
  unfold BlockGapFree SplitGapFree
  simp only [block_ruler_split]

/-- **The published rule is the rule of a ruler.** For whole numbers `K₃`, `K₂` and `K₁`, the number `K₁` is a
multiple of `6` and `24 K₃ + 18 K₂ + K₁` is a multiple of `36` exactly when `K₁ = 12 K₃ + 18 K₂ + 36 r` for a whole
number `r`. The rule is the one an axion's couplings obey when the group is that of one family (Choi, Forslund, Lam
and Shao, arXiv:2309.03937, eq. (2.21)). -/
theorem axion_rule_iff (K₃ K₂ K₁ : ℤ) :
    ((6 : ℤ) ∣ K₁ ∧ (36 : ℤ) ∣ 24 * K₃ + 18 * K₂ + K₁) ↔ ∃ r : ℤ, K₁ = 12 * K₃ + 18 * K₂ + 36 * r := by
  constructor
  · rintro ⟨-, t, ht⟩
    exact ⟨t - K₃ - K₂, by linear_combination ht⟩
  · rintro ⟨r, hr⟩
    exact ⟨⟨2 * K₃ + 3 * K₂ + 6 * r, by linear_combination hr⟩, ⟨K₃ + K₂ + r, by linear_combination hr⟩⟩

/-- **The ruler splits into a colour part, a weak part and a hypercharge part.** Let `(a, b)` be a list on `3 + 2`
places that adds up to `0`, and let `K₁ = 12 K₃ + 18 K₂ + 36 r`. Then `36` times the value of the list under
`blockRuler K₃ K₂ r` is `12 K₃` times the sum of the squares of the three differences in the first block, plus
`18 K₂` times the square of the difference in the second block, plus `K₁` times the square of the sum of the first
block. The first part is `0` when the first block has equal entries, and the second when the second block has. -/
theorem axion_ruler_parts (K₃ K₂ K₁ r : ℤ) (hK : K₁ = 12 * K₃ + 18 * K₂ + 36 * r) (a : Fin 3 → ℤ) (b : Fin 2 → ℤ)
    (h : (∑ i, a i) + ∑ j, b j = 0) :
    36 * blockRuler K₃ K₂ r a b a b =
      12 * K₃ * ((a 0 - a 1) ^ 2 + (a 0 - a 2) ^ 2 + (a 1 - a 2) ^ 2) + 18 * K₂ * (b 0 - b 1) ^ 2 +
        K₁ * (a 0 + a 1 + a 2) ^ 2 := by
  rw [Fin.sum_univ_three, Fin.sum_univ_two] at h
  simp only [blockRuler, Fin.sum_univ_three, Fin.sum_univ_two]
  linear_combination 18 * K₂ * (b 0 + b 1 - (a 0 + a 1 + a 2)) * h - (a 0 + a 1 + a 2) ^ 2 * hK

/-- A whole number with a whole-number multiple equal to `1` is `1` or `−1`. -/
private theorem unit_of_mul_one {p x : ℤ} (h : p * x = 1) : p = 1 ∨ p = -1 := by
  have hne : p ≠ 0 := fun hz => by
    rw [hz, zero_mul] at h
    omega
  have h1 := Int.le_of_dvd one_pos (Dvd.intro_left x (show x * p = 1 by linear_combination h))
  have h2 := Int.le_of_dvd one_pos (Dvd.intro_left (-x) (show -x * -p = 1 by linear_combination h))
  omega

/-- The square of `1` and of `−1` is `1`. -/
private theorem unit_sq {D : ℤ} (h : D = 1 ∨ D = -1) : D * D = 1 := by
  rcases h with h | h
  · linear_combination (D + 1) * h
  · linear_combination (D - 1) * h

/-- The list with `1` at one of `k` places and `0` at the others: its sum and its entries. -/
private theorem unit_values {k : ℕ} (i : Fin k) :
    ∃ u : Fin k → ℤ, (∑ l, u l) = 1 ∧ u i = 1 ∧ ∀ l, l ≠ i → u l = 0 := by
  obtain ⟨u, hu⟩ : ∃ u : Fin k → ℤ, ∀ l, u l = if l = i then (1 : ℤ) else 0 := ⟨_, fun _ => rfl⟩
  refine ⟨u, ?_, ?_, fun l hl => ?_⟩
  · have h1 : ∑ l, u l = ∑ l, if l = i then (1 : ℤ) else 0 := Finset.sum_congr rfl fun l _ => hu l
    rw [h1, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
  · rw [hu i, ite_eq_left rfl]
  · rw [hu l, ite_eq_right hl]

/-- A block of more than one place has two different places. -/
private theorem two_places {k : ℕ} (hk : 1 < k) : ∃ i i' : Fin k, i' ≠ i := by
  refine ⟨⟨0, by omega⟩, ⟨1, hk⟩, fun h => ?_⟩
  have h' : (1 : ℕ) = 0 := congrArg Fin.val h
  omega

/-- If `p aᵢ = cᵢ + s` at each of `k` places, then `p` times the plain overlap of `a` with a list `x` is the plain
overlap of `c` with `x` plus `s` times the sum of `x`. -/
private theorem scaled_mul {k : ℕ} (p s : ℤ) (c a x : Fin k → ℤ) (h : ∀ i, p * a i = c i + s) :
    p * ∑ i, a i * x i = (∑ i, c i * x i) + s * ∑ i, x i := by
  obtain ⟨g, hg⟩ : ∃ g : Fin k → ℤ, ∀ i, g i = p * a i := ⟨_, fun _ => rfl⟩
  have e1 : ∑ i, g i * x i = ∑ i, p * (a i * x i) :=
    Finset.sum_congr rfl fun i _ => by rw [hg i, mul_assoc]
  have e2 : ∑ i, p * (a i * x i) = p * ∑ i, a i * x i := (Finset.mul_sum _ _ _).symm
  have e3 := sum_shifted_mul c g x s fun i => (hg i).trans (h i)
  linear_combination e3 - e1 - e2

/-- If `p aᵢ = cᵢ + s` at each of `k` places, then `p ∑ a = ∑ c + k s`. -/
private theorem scaled_sum {k : ℕ} (p s : ℤ) (c a : Fin k → ℤ) (h : ∀ i, p * a i = c i + s) :
    p * ∑ i, a i = (∑ i, c i) + k * s := by
  obtain ⟨g, hg⟩ : ∃ g : Fin k → ℤ, ∀ i, g i = p * a i := ⟨_, fun _ => rfl⟩
  have e1 : ∑ i, g i = ∑ i, p * a i := Finset.sum_congr rfl fun i _ => hg i
  have e2 : ∑ i, p * a i = p * ∑ i, a i := (Finset.mul_sum _ _ _).symm
  have e3 := sum_shifted c g s fun i => (hg i).trans (h i)
  linear_combination e3 - e1 - e2

/-- Let `p` be `1` or `−1`, or any whole number if there is only one place. If `p X = ∑ c + k s`, then some list `a`
on the `k` places adds up to `X` and has `p aᵢ = cᵢ + s` at each place. -/
private theorem scaled_block {k : ℕ} (p s X : ℤ) (c : Fin k → ℤ) (hp : k = 1 ∨ p = 1 ∨ p = -1)
    (hX : p * X = (∑ i, c i) + k * s) :
    ∃ a : Fin k → ℤ, (∑ i, a i) = X ∧ ∀ i, p * a i = c i + s := by
  rcases hp with rfl | hp
  · obtain ⟨a, ha⟩ : ∃ a : Fin 1 → ℤ, ∀ i, a i = X := ⟨_, fun _ => rfl⟩
    rw [Fin.sum_univ_one, Nat.cast_one] at hX
    refine ⟨a, ?_, fun i => ?_⟩
    · rw [Fin.sum_univ_one, ha 0]
    · rw [Subsingleton.elim i 0, ha 0]
      linear_combination hX
  · have hsq := unit_sq hp
    obtain ⟨g, hg⟩ : ∃ g : Fin k → ℤ, ∀ i, g i = c i + s := ⟨_, fun _ => rfl⟩
    obtain ⟨a, ha⟩ : ∃ a : Fin k → ℤ, ∀ i, a i = p * g i := ⟨_, fun _ => rfl⟩
    refine ⟨a, ?_, fun i => ?_⟩
    · have e1 : ∑ i, a i = ∑ i, p * g i := Finset.sum_congr rfl fun i _ => ha i
      have e2 : ∑ i, p * g i = p * ∑ i, g i := (Finset.mul_sum _ _ _).symm
      have e3 := sum_shifted c g s hg
      linear_combination e1 + e2 + p * e3 - p * hX + X * hsq
    · rw [ha i, hg i]
      linear_combination (c i + s) * hsq

/-- What a match `(a, b)` of the list `(c, d)` means on the step from place `j` of the second block to place `i` of the
first, the list with `1` at `i`, `−1` at `j` and `0` elsewhere. -/
private theorem match_step {m n : ℕ} (p q r : ℤ) (a c : Fin m → ℤ) (b d : Fin n → ℤ)
    (hov : ∀ (a' : Fin m → ℤ) (b' : Fin n → ℤ), (∑ i, a' i) + ∑ j, b' j = 0 →
      blockRuler p q r a b a' b' = (∑ i, c i * a' i) + ∑ j, d j * b' j) (i : Fin m) (j : Fin n) :
    p * a i + r * (∑ k, a k) - q * b j = c i - d j := by
  obtain ⟨u, hu1, hux⟩ := unit_list i 1
  obtain ⟨w, hw1, hwx⟩ := unit_list j (-1)
  have h := hov u w (by linear_combination hu1 + hw1)
  unfold blockRuler at h
  rw [hux a, hwx b, hu1, hux c, hwx d] at h
  linear_combination h

/-- **When a ruler with three factors has no gaps.** Let both blocks have at least one place. The ruler
`blockRuler p q r` has no gaps on the grid of the lists of `m + n` whole numbers that add up to `0` exactly when three
conditions hold: `p` is `1` or `−1`, unless the first block has only one place; `q` is `1` or `−1`, unless the second
block has only one place; and `n p + m q + m n r` is `1` or `−1`. In the proof, a match for a list that is `1` at one
place and `0` elsewhere gives each condition; and with `D = n p + m q + m n r` a list `(c, d)` is matched by the list
`(a, b)` with `p aᵢ = cᵢ + s − r X` and `q bⱼ = dⱼ + s`, where `X = D (n ∑c − m ∑d)` is the sum of its first block
and `s = −D (q ∑c + (p + m r) ∑d)`. -/
theorem block_gap_free_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (p q r : ℤ) :
    BlockGapFree m n p q r ↔
      (m = 1 ∨ p = 1 ∨ p = -1) ∧ (n = 1 ∨ q = 1 ∨ q = -1) ∧
        ((n : ℤ) * p + m * q + m * n * r = 1 ∨ (n : ℤ) * p + m * q + m * n * r = -1) := by
  constructor
  · intro hG
    obtain ⟨i₀⟩ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    obtain ⟨j₀⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hp : m = 1 ∨ p = 1 ∨ p = -1 := by
      rcases (show m = 1 ∨ 1 < m by omega) with h | h
      · exact Or.inl h
      · obtain ⟨i, i', hi⟩ := two_places h
        obtain ⟨c, -, hc1, hc0⟩ := unit_values i
        obtain ⟨d⟩ : Nonempty (Fin n → ℤ) := ⟨fun _ => 0⟩
        obtain ⟨a, b, -, hov⟩ := hG c d
        have e1 := match_step p q r a c b d hov i j₀
        have e2 := match_step p q r a c b d hov i' j₀
        exact Or.inr (unit_of_mul_one
          (show p * (a i - a i') = 1 by linear_combination e1 - e2 + hc1 - hc0 i' hi))
    have hq : n = 1 ∨ q = 1 ∨ q = -1 := by
      rcases (show n = 1 ∨ 1 < n by omega) with h | h
      · exact Or.inl h
      · obtain ⟨j, j', hj⟩ := two_places h
        obtain ⟨d, -, hd1, hd0⟩ := unit_values j
        obtain ⟨c⟩ : Nonempty (Fin m → ℤ) := ⟨fun _ => 0⟩
        obtain ⟨a, b, -, hov⟩ := hG c d
        have e1 := match_step p q r a c b d hov i₀ j
        have e2 := match_step p q r a c b d hov i₀ j'
        exact Or.inr (unit_of_mul_one
          (show q * (b j - b j') = 1 by linear_combination e2 - e1 + hd1 - hd0 j' hj))
    refine ⟨hp, hq, ?_⟩
    obtain ⟨c, hc1, -, -⟩ := unit_values i₀
    obtain ⟨d, hd⟩ : ∃ d : Fin n → ℤ, ∀ j, d j = 0 := ⟨_, fun _ => rfl⟩
    obtain ⟨a, b, h0, hov⟩ := hG c d
    have key := match_step p q r a c b d hov
    have hb : ∀ j, b j = b j₀ := by
      intro j
      rcases hq with h | h
      · have h1 := j.isLt
        have h2 := j₀.isLt
        rw [show j = j₀ from Fin.ext (by omega)]
      · have hsq := unit_sq h
        have h1 : q * (b j - b j₀) = 0 := by
          linear_combination key i₀ j₀ - key i₀ j + hd j - hd j₀
        linear_combination q * h1 - (b j - b j₀) * hsq
    have hB : ∑ j, b j = n * b j₀ := by
      have h1 : ∑ j, b j = ∑ _j : Fin n, b j₀ := Finset.sum_congr rfl fun j _ => hb j
      rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hS := scaled_sum p (q * b j₀ - r * ∑ k, a k) c a fun i => by
      linear_combination key i j₀ - hd j₀
    exact unit_of_mul_one (show ((n : ℤ) * p + m * q + m * n * r) * -(b j₀) = 1 by
      linear_combination hS + hc1 - (p + (m : ℤ) * r) * h0 + (p + (m : ℤ) * r) * hB)
  · rintro ⟨hp, hq, hD⟩
    intro c d
    obtain ⟨D, hDe⟩ : ∃ D : ℤ, D = (n : ℤ) * p + m * q + m * n * r := ⟨_, rfl⟩
    rw [← hDe] at hD
    have hsq := unit_sq hD
    obtain ⟨X, hX⟩ : ∃ X : ℤ, X = D * (n * ∑ i, c i - m * ∑ j, d j) := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : ℤ, s = -(D * (q * ∑ i, c i + (p + m * r) * ∑ j, d j)) := ⟨_, rfl⟩
    obtain ⟨a, haX, ha⟩ := scaled_block p (s - r * X) X c hp (by
      linear_combination (p + (m : ℤ) * r) * hX - (m : ℤ) * hs - D * (∑ i, c i) * hDe + (∑ i, c i) * hsq)
    obtain ⟨b, hbX, hb⟩ := scaled_block q s (-X) d hq (by
      linear_combination -q * hX - (n : ℤ) * hs - D * (∑ j, d j) * hDe + (∑ j, d j) * hsq)
    refine ⟨a, b, by linear_combination haX + hbX, fun a' b' h' => ?_⟩
    have e1 := scaled_mul p (s - r * X) c a a' ha
    have e2 := scaled_mul q s d b b' hb
    unfold blockRuler
    linear_combination e1 + e2 + s * h' + r * (∑ i, a' i) * haX

/-- **Exchanging the two blocks changes nothing.** With at least one place in each block, `blockRuler p q r` has no
gaps on `m + n` places exactly when `blockRuler q p r` has none on `n + m` places. -/
theorem block_gap_free_swap {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (p q r : ℤ) :
    BlockGapFree m n p q r ↔ BlockGapFree n m q p r := by
  have hs : (m : ℤ) * q + n * p + n * m * r = n * p + m * q + m * n * r := by ring
  rw [block_gap_free_iff hm hn p q r, block_gap_free_iff hn hm q p r, hs]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, h3⟩

/-- **A first block of one place leaves the second free.** For every number `n ≥ 1` of places, `blockRuler 1 1 (−1)`
has no gaps on `1 + (n + 1)` places and none on `1 + n` places. So the condition in `block_gap_free_two_scales` that
the first block has at least two places cannot be dropped. -/
theorem block_gap_free_one {n : ℕ} (hn : 0 < n) :
    BlockGapFree 1 (n + 1) 1 1 (-1) ∧ BlockGapFree 1 n 1 1 (-1) :=
  ⟨(block_gap_free_iff (m := 1) (n := n + 1) Nat.one_pos (Nat.succ_pos n) 1 1 (-1)).mpr
      ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inl (by push_cast; ring)⟩,
    (block_gap_free_iff (m := 1) (n := n) Nat.one_pos hn 1 1 (-1)).mpr
      ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inl (by push_cast; ring)⟩⟩

/-- The arithmetic of `block_gap_free_two_scales`: subtracting the two conditions leaves `p + m r`, which is `0` or
`±2`, so `m` divides `3`. -/
private theorem two_scales_arith {m n p q r : ℤ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hp : p = 1 ∨ p = -1)
    (hq : q = 1 ∨ q = -1)
    (h₁ : (n + 1) * p + m * q + m * (n + 1) * r = 1 ∨ (n + 1) * p + m * q + m * (n + 1) * r = -1)
    (h₀ : n * p + m * q + m * n * r = 1 ∨ n * p + m * q + m * n * r = -1) :
    m = 3 ∧ n = 1 ∧ ((p = 1 ∧ q = 1 ∧ r = -1) ∨ (p = -1 ∧ q = -1 ∧ r = 1)) := by
  obtain ⟨E, hE⟩ : ∃ E : ℤ, E = n * p + m * q + m * n * r := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = m * r := ⟨_, rfl⟩
  have h₁' : E + p + k = 1 ∨ E + p + k = -1 := by
    rcases h₁ with h | h
    · left
      linear_combination h + hE + hk
    · right
      linear_combination h + hE + hk
  have h₀' : E = 1 ∨ E = -1 := by
    rcases h₀ with h | h
    · left
      linear_combination h + hE
    · right
      linear_combination h + hE
  clear h₁ h₀
  have hk' : k = 1 ∨ k = -1 ∨ k = 3 ∨ k = -3 := by
    rcases hp with h | h
    · rcases h₁' with h1 | h1 <;> rcases h₀' with h0 | h0 <;> omega
    · rcases h₁' with h1 | h1 <;> rcases h₀' with h0 | h0 <;> omega
  have hd : m ∣ 3 := by
    rcases hk' with h | h | h | h
    · exact ⟨3 * r, by linear_combination 3 * hk - 3 * h⟩
    · exact ⟨-(3 * r), by linear_combination -3 * hk + 3 * h⟩
    · exact ⟨r, by linear_combination hk - h⟩
    · exact ⟨-r, by linear_combination h - hk⟩
  have hle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 3) hd
  have h23 : m = 2 ∨ m = 3 := by omega
  rcases h23 with rfl | rfl
  · exfalso
    omega
  · rcases hp with rfl | rfl
    · have hr : r = -1 := by omega
      subst hr
      have hE' : E = 3 * q - 2 * n := by linear_combination hE
      have hn1 : n = 1 := by omega
      have hq1 : q = 1 := by omega
      exact ⟨rfl, hn1, Or.inl ⟨rfl, hq1, rfl⟩⟩
    · have hr : r = 1 := by omega
      subst hr
      have hE' : E = 3 * q + 2 * n := by linear_combination hE
      have hn1 : n = 1 := by omega
      have hq1 : q = -1 := by omega
      exact ⟨rfl, hn1, Or.inr ⟨rfl, hq1, rfl⟩⟩

/-- **No gaps before and after one place is taken away happens only for `3 + 2`.** Let the first block have at least
two places, and let the second have `n + 1` places before and `n ≥ 1` after one of its places is taken away. The ruler
`blockRuler p q r` has no gaps both on `m + (n + 1)` and on `m + n` places exactly when `m = 3`, `n = 1` and
`(p, q, r)` is `(1, 1, −1)` or `(−1, −1, 1)`. Taking away one place is what a Higgs field with the charges of that
place does to the magnetic charges (textbook); the Higgs field of the Standard Model is of this kind. Read for the
Standard Model: the block that stays whole has three places, the colours, and the block that breaks has two. Three is
not a number of families. -/
theorem block_gap_free_two_scales {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (p q r : ℤ) :
    (BlockGapFree m (n + 1) p q r ∧ BlockGapFree m n p q r) ↔
      m = 3 ∧ n = 1 ∧ ((p = 1 ∧ q = 1 ∧ r = -1) ∨ (p = -1 ∧ q = -1 ∧ r = 1)) := by
  have hA := block_gap_free_iff (m := m) (n := n + 1) (by omega) (Nat.succ_pos n) p q r
  have hB := block_gap_free_iff (m := m) (n := n) (by omega) (by omega) p q r
  rw [hA, hB]
  constructor
  · rintro ⟨⟨hp, hq, h₁⟩, -, -, h₀⟩
    have hp' : p = 1 ∨ p = -1 := hp.resolve_left (by omega)
    have hq' : q = 1 ∨ q = -1 := hq.resolve_left (by omega)
    have h₁' : ((n : ℤ) + 1) * p + m * q + m * (n + 1) * r = 1 ∨
        ((n : ℤ) + 1) * p + m * q + m * (n + 1) * r = -1 := by
      rcases h₁ with h | h
      · left
        push_cast at h
        linear_combination h
      · right
        push_cast at h
        linear_combination h
    obtain ⟨e1, e2, e3⟩ := two_scales_arith (by exact_mod_cast hm) (by exact_mod_cast hn) hp' hq' h₁' h₀
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2, e3⟩
  · rintro ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), Or.inr (by norm_num)⟩,
        Or.inr (Or.inl rfl), Or.inl rfl, Or.inl (by norm_num)⟩
    · exact ⟨⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), Or.inl (by norm_num)⟩,
        Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (by norm_num)⟩

/-- The ruler `blockRuler p q r` has no gaps on the lists of charge `0`: the lists `(a, b)` whose entries add up to
`0` and for which `∑ cᵢ aᵢ + ∑ dⱼ bⱼ`, the charge under the list `(c, d)`, is `0` as well. When a Higgs field with the
charges `(c, d)` takes its value, these are the magnetic charges that stay free (textbook). -/
def BlockGapFreeAt {m n : ℕ} (p q r : ℤ) (c : Fin m → ℤ) (d : Fin n → ℤ) : Prop :=
  ∀ (e : Fin m → ℤ) (f : Fin n → ℤ), ∃ (a : Fin m → ℤ) (b : Fin n → ℤ),
    ((∑ i, a i) + ∑ j, b j = 0 ∧ (∑ i, c i * a i) + ∑ j, d j * b j = 0) ∧
      ∀ (a' : Fin m → ℤ) (b' : Fin n → ℤ), (∑ i, a' i) + ∑ j, b' j = 0 →
        (∑ i, c i * a' i) + ∑ j, d j * b' j = 0 →
          blockRuler p q r a b a' b' = (∑ i, e i * a' i) + ∑ j, f j * b' j

/-- The sum of the list `u − t x`. -/
private theorem comb_sum {k : ℕ} (t : ℤ) (u x z : Fin k → ℤ) (h : ∀ i, z i = u i - t * x i) :
    ∑ i, z i = (∑ i, u i) - t * ∑ i, x i := by
  have e1 : ∑ i, z i = ∑ i, (u i - t * x i) := Finset.sum_congr rfl fun i _ => h i
  rw [e1, Finset.sum_sub_distrib, Finset.mul_sum]

/-- The plain overlap of a list `g` with the list `u − t x`. -/
private theorem comb_overlap {k : ℕ} (t : ℤ) (g u x z : Fin k → ℤ) (h : ∀ i, z i = u i - t * x i) :
    ∑ i, g i * z i = (∑ i, g i * u i) - t * ∑ i, g i * x i := by
  have e1 : ∑ i, g i * z i = ∑ i, (g i * u i - t * (g i * x i)) :=
    Finset.sum_congr rfl fun i _ => by linear_combination g i * h i
  rw [e1, Finset.sum_sub_distrib, Finset.mul_sum]

/-- The overlap under `blockRuler p q r` of a list with the list `u − t x`, taken in both blocks. -/
private theorem comb_ruler {m n : ℕ} (p q r t : ℤ) (a u x z : Fin m → ℤ) (b w y z' : Fin n → ℤ)
    (h : ∀ i, z i = u i - t * x i) (h' : ∀ j, z' j = w j - t * y j) :
    blockRuler p q r a b z z' = blockRuler p q r a b u w - t * blockRuler p q r a b x y := by
  unfold blockRuler
  rw [comb_overlap t a u x z h, comb_overlap t b w y z' h', comb_sum t u x z h]
  ring

/-- Let `(v, v')` be a list of the grid that matches the charges `(c, d)`, let some list of the grid have charge `1`,
and let the ruler have no gaps on the lists of charge `0`. Then the charge of `(v, v')` divides `1`. In the proof, a
list `(u, w)` of charge `1` is corrected by a list of charge `0` to a list `(z, z')` at right angles to all lists of
charge `0`; its value is the cofactor. -/
private theorem charge_divides_one {m n : ℕ} {p q r : ℤ} {c : Fin m → ℤ} {d : Fin n → ℤ} {v : Fin m → ℤ}
    {v' : Fin n → ℤ} (hv0 : (∑ i, v i) + ∑ j, v' j = 0)
    (hv : ∀ (a' : Fin m → ℤ) (b' : Fin n → ℤ), (∑ i, a' i) + ∑ j, b' j = 0 →
      blockRuler p q r v v' a' b' = (∑ i, c i * a' i) + ∑ j, d j * b' j)
    (h1 : ∃ (u : Fin m → ℤ) (w : Fin n → ℤ),
      (∑ i, u i) + ∑ j, w j = 0 ∧ (∑ i, c i * u i) + ∑ j, d j * w j = 1)
    (hB : BlockGapFreeAt p q r c d) :
    ∃ N : ℤ, ((∑ i, c i * v i) + ∑ j, d j * v' j) * N = 1 := by
  obtain ⟨u, w, hu0, hu1⟩ := h1
  obtain ⟨e, he⟩ : ∃ e : Fin m → ℤ, ∀ i, e i = p * u i + r * ∑ k, u k := ⟨_, fun _ => rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin n → ℤ, ∀ j, f j = q * w j := ⟨_, fun _ => rfl⟩
  obtain ⟨x, y, ⟨hx0, hx1⟩, hx⟩ := hB e f
  obtain ⟨z, hz⟩ : ∃ z : Fin m → ℤ, ∀ i, z i = u i - 1 * x i := ⟨_, fun _ => rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z' : Fin n → ℤ, ∀ j, z' j = w j - 1 * y j := ⟨_, fun _ => rfl⟩
  have z0 : (∑ i, z i) + ∑ j, z' j = 0 := by
    rw [comb_sum 1 u x z hz, comb_sum 1 w y z' hz']
    linear_combination hu0 - hx0
  have z1 : (∑ i, c i * z i) + ∑ j, d j * z' j = 1 := by
    rw [comb_overlap 1 c u x z hz, comb_overlap 1 d w y z' hz']
    linear_combination hu1 - hx1
  have hzK : ∀ (a' : Fin m → ℤ) (b' : Fin n → ℤ), (∑ i, a' i) + ∑ j, b' j = 0 →
      (∑ i, c i * a' i) + ∑ j, d j * b' j = 0 → blockRuler p q r a' b' z z' = 0 := by
    intro a' b' h0 h0'
    have s1 := scaled_mul p (-(r * ∑ k, u k)) e u a' fun i => by linear_combination -he i
    have s2 := scaled_mul q 0 f w b' fun j => by linear_combination -hf j
    have s3 := hx a' b' h0 h0'
    have s4 : blockRuler p q r u w a' b' = (∑ i, e i * a' i) + ∑ j, f j * b' j := by
      unfold blockRuler
      linear_combination s1 + s2
    rw [comb_ruler p q r 1 a' u x z b' w y z' hz hz', block_ruler_symm p q r a' u b' w,
      block_ruler_symm p q r a' x b' y]
    linear_combination s4 - s3
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = (∑ i, c i * v i) + ∑ j, d j * v' j := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin m → ℤ, ∀ i, g i = v i - t * z i := ⟨_, fun _ => rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g' : Fin n → ℤ, ∀ j, g' j = v' j - t * z' j := ⟨_, fun _ => rfl⟩
  have g0 : (∑ i, g i) + ∑ j, g' j = 0 := by
    rw [comb_sum t v z g hg, comb_sum t v' z' g' hg']
    linear_combination hv0 - t * z0
  have g1 : (∑ i, c i * g i) + ∑ j, d j * g' j = 0 := by
    rw [comb_overlap t c v z g hg, comb_overlap t d v' z' g' hg']
    linear_combination -ht - t * z1
  have k1 := hzK g g' g0 g1
  rw [block_ruler_symm p q r g z g' z', comb_ruler p q r t z v z g z' v' z' g' hg hg',
    block_ruler_symm p q r z v z' v'] at k1
  have k2 := hv z z' z0
  refine ⟨blockRuler p q r z z' z z', ?_⟩
  rw [← ht]
  linear_combination k2 + z1 - k1

/-- **When no gaps stay no gaps.** Let `blockRuler p q r` have no gaps on the grid, let `(c, d)` be the charges of a
Higgs field, and let `(v, v')` be the list of the grid that matches them: its overlap with each list of the grid is
the charge of that list. Then some list of the grid has charge `1` and the ruler has no gaps on the lists of charge
`0` exactly when the value of `(v, v')` is `1` or `−1`. All other charges that are not `0` on the whole grid are
multiples of charges for which some list has charge `1`, with the same lists of charge `0` (by hand). This is a
standard fact about grids whose ruler has no gaps. -/
theorem block_gap_free_charge {m n : ℕ} {p q r : ℤ} (hA : BlockGapFree m n p q r) (c : Fin m → ℤ)
    (d : Fin n → ℤ) (v : Fin m → ℤ) (v' : Fin n → ℤ) (hv0 : (∑ i, v i) + ∑ j, v' j = 0)
    (hv : ∀ (a' : Fin m → ℤ) (b' : Fin n → ℤ), (∑ i, a' i) + ∑ j, b' j = 0 →
      blockRuler p q r v v' a' b' = (∑ i, c i * a' i) + ∑ j, d j * b' j) :
    ((∃ (u : Fin m → ℤ) (w : Fin n → ℤ),
          (∑ i, u i) + ∑ j, w j = 0 ∧ (∑ i, c i * u i) + ∑ j, d j * w j = 1) ∧ BlockGapFreeAt p q r c d) ↔
      (blockRuler p q r v v' v v' = 1 ∨ blockRuler p q r v v' v v' = -1) := by
  have hself := hv v v' hv0
  constructor
  · rintro ⟨h1, hB⟩
    obtain ⟨N, hN⟩ := charge_divides_one hv0 hv h1 hB
    rw [hself]
    exact unit_of_mul_one hN
  · intro hE
    have hsq := unit_sq hE
    obtain ⟨E, hEe⟩ : ∃ E : ℤ, E = blockRuler p q r v v' v v' := ⟨_, rfl⟩
    rw [← hEe] at hsq hself
    refine ⟨?_, ?_⟩
    · obtain ⟨u, hu⟩ : ∃ u : Fin m → ℤ, ∀ i, u i = v i - (1 - E) * v i := ⟨_, fun _ => rfl⟩
      obtain ⟨w, hw⟩ : ∃ w : Fin n → ℤ, ∀ j, w j = v' j - (1 - E) * v' j := ⟨_, fun _ => rfl⟩
      refine ⟨u, w, ?_, ?_⟩
      · rw [comb_sum (1 - E) v v u hu, comb_sum (1 - E) v' v' w hw]
        linear_combination E * hv0
      · rw [comb_overlap (1 - E) c v v u hu, comb_overlap (1 - E) d v' v' w hw]
        linear_combination hsq - E * hself
    · intro e f
      obtain ⟨x, y, hx0, hx⟩ := hA e f
      obtain ⟨s, hs⟩ : ∃ s : ℤ, s = (∑ i, c i * x i) + ∑ j, d j * y j := ⟨_, rfl⟩
      obtain ⟨z, hz⟩ : ∃ z : Fin m → ℤ, ∀ i, z i = x i - E * s * v i := ⟨_, fun _ => rfl⟩
      obtain ⟨z', hz'⟩ : ∃ z' : Fin n → ℤ, ∀ j, z' j = y j - E * s * v' j := ⟨_, fun _ => rfl⟩
      refine ⟨z, z', ⟨?_, ?_⟩, fun a' b' h0 h0' => ?_⟩
      · rw [comb_sum (E * s) x v z hz, comb_sum (E * s) y v' z' hz']
        linear_combination hx0 - E * s * hv0
      · rw [comb_overlap (E * s) c x v z hz, comb_overlap (E * s) d y v' z' hz']
        linear_combination E * s * hself - hs - s * hsq
      · rw [block_ruler_symm p q r z a' z' b', comb_ruler p q r (E * s) a' x v z b' y v' z' hz hz',
          block_ruler_symm p q r a' x b' y, block_ruler_symm p q r a' v b' v', hx a' b' h0, hv a' b' h0]
        linear_combination -(E * s) * h0'

/-- The sum of the squares of a list of whole numbers differs from its sum by an even number. -/
private theorem sum_sq_parity {k : ℕ} (x : Fin k → ℤ) : ∃ A : ℤ, ∑ i, x i * x i = (∑ i, x i) + 2 * A := by
  have h : ∀ i, ∃ y : ℤ, x i * x i = x i + 2 * y := by
    intro i
    obtain ⟨y, hy | hy⟩ := Int.even_or_odd' (x i)
    · exact ⟨y * (2 * y - 1), by linear_combination (x i + 2 * y - 1) * hy⟩
    · exact ⟨y * (2 * y + 1), by linear_combination (x i + 2 * y) * hy⟩
  choose y hy using h
  refine ⟨∑ i, y i, ?_⟩
  have e1 : ∑ i, x i * x i = ∑ i, (x i + 2 * y i) := Finset.sum_congr rfl fun i _ => hy i
  rw [e1, Finset.sum_add_distrib, Finset.mul_sum]

/-- With opposite factors and `r = 0` every list of the grid has an even value. -/
private theorem opposite_even {m n : ℕ} {p q r : ℤ} (hq : q = -p) (hr : r = 0) (a : Fin m → ℤ) (b : Fin n → ℤ)
    (h : (∑ i, a i) + ∑ j, b j = 0) : ∃ K : ℤ, blockRuler p q r a b a b = 2 * K := by
  obtain ⟨A, hA⟩ := sum_sq_parity a
  obtain ⟨B, hB⟩ := sum_sq_parity b
  refine ⟨p * ((∑ i, a i) + A - B), ?_⟩
  unfold blockRuler
  rw [hq, hr]
  linear_combination p * hA - p * hB - p * h

/-- With opposite factors `1` and `−1` and at least two places in each block, no gaps forces `r = 0`. -/
private theorem opposite_zero {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {p q r : ℤ} (hp : p = 1 ∨ p = -1) (hq : q = -p)
    (hD : (n : ℤ) * p + m * q + m * n * r = 1 ∨ (n : ℤ) * p + m * q + m * n * r = -1) : r = 0 := by
  have hM : (2 : ℤ) ≤ m := by exact_mod_cast hm
  have hN : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hP : 0 ≤ (m : ℤ) * n := mul_nonneg (by linarith) (by linarith)
  have h1 : 0 ≤ (m : ℤ) * n - 2 * m + n - 2 :=
    (mul_nonneg (by linarith : (0 : ℤ) ≤ (m : ℤ) + 1) (by linarith : (0 : ℤ) ≤ (n : ℤ) - 2)).trans_eq (by ring)
  have h2 : 0 ≤ (m : ℤ) * n + m - 2 * n - 2 :=
    (mul_nonneg (by linarith : (0 : ℤ) ≤ (n : ℤ) + 1) (by linarith : (0 : ℤ) ≤ (m : ℤ) - 2)).trans_eq (by ring)
  have hD' : ((n : ℤ) - m + m * n * r ≤ 1 ∧ -1 ≤ (n : ℤ) - m + m * n * r) ∨
      ((m : ℤ) - n + m * n * r ≤ 1 ∧ -1 ≤ (m : ℤ) - n + m * n * r) := by
    rcases hp with h | h
    · left
      rw [hq, h] at hD
      rcases hD with h3 | h3
      · constructor <;> linarith
      · constructor <;> linarith
    · right
      rw [hq, h] at hD
      rcases hD with h3 | h3
      · constructor <;> linarith
      · constructor <;> linarith
  rcases lt_trichotomy r 0 with hr | hr | hr
  · exfalso
    have h4 : 0 ≤ -((m : ℤ) * n) - m * n * r :=
      (mul_nonneg hP (by omega : (0 : ℤ) ≤ -1 - r)).trans_eq (by ring)
    rcases hD' with h3 | h3
    · linarith [h3.2]
    · linarith [h3.2]
  · exact hr
  · exfalso
    have h4 : 0 ≤ (m : ℤ) * n * r - m * n := (mul_nonneg hP (by omega : (0 : ℤ) ≤ r - 1)).trans_eq (by ring)
    rcases hD' with h3 | h3
    · linarith [h3.1]
    · linarith [h3.1]

/-- **No gaps before and after happens only for `3 + 2`, whatever the charges of the Higgs field.** Let both blocks
have at least two places, and let `blockRuler p q r` have no gaps on the grid. Let `(c, d)` be the charges of a Higgs
field, any list of whole numbers for which some list of the grid has charge `1`. If the ruler has no gaps on the lists
of charge `0` either, then the sizes are `3` and `2`, in either order, and `(p, q, r)` is `(1, 1, −1)` or
`(−1, −1, 1)`. In the proof: for the other rulers with no gaps, `±(1, −1, 0)` on blocks whose sizes differ by one,
every list of the grid has an even value, which contradicts `block_gap_free_charge`. Three and two count places, not
families. -/
theorem block_gap_free_any_charge {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (p q r : ℤ) (hA : BlockGapFree m n p q r)
    (c : Fin m → ℤ) (d : Fin n → ℤ)
    (h1 : ∃ (u : Fin m → ℤ) (w : Fin n → ℤ),
      (∑ i, u i) + ∑ j, w j = 0 ∧ (∑ i, c i * u i) + ∑ j, d j * w j = 1)
    (hB : BlockGapFreeAt p q r c d) :
    ((m = 2 ∧ n = 3) ∨ (m = 3 ∧ n = 2)) ∧ ((p = 1 ∧ q = 1 ∧ r = -1) ∨ (p = -1 ∧ q = -1 ∧ r = 1)) := by
  obtain ⟨hp', hq', hD⟩ := (block_gap_free_iff (m := m) (n := n) (by omega) (by omega) p q r).mp hA
  have hp : p = 1 ∨ p = -1 := hp'.resolve_left (by omega)
  have hq : q = 1 ∨ q = -1 := hq'.resolve_left (by omega)
  obtain ⟨v, v', hv0, hv⟩ := hA c d
  have hval := (block_gap_free_charge hA c d v v' hv0 hv).mp ⟨h1, hB⟩
  have hne : q ≠ -p := by
    intro hop
    obtain ⟨K, hK⟩ := opposite_even hop (opposite_zero hm hn hp hop hD) v v' hv0
    rw [hK] at hval
    omega
  rcases hp with e1 | e1
  · have e2 : q = 1 := by omega
    rw [e1, e2] at hD
    have h := (split_gap_free_arith hm hn r).mp (by
      rcases hD with h | h
      · exact Or.inl (by linear_combination h)
      · exact Or.inr (by linear_combination h))
    exact ⟨h.1, Or.inl ⟨e1, e2, h.2⟩⟩
  · have e2 : q = -1 := by omega
    rw [e1, e2] at hD
    have h := (split_gap_free_arith hm hn (-r)).mp (by
      rcases hD with h | h
      · exact Or.inr (by linear_combination -h)
      · exact Or.inl (by linear_combination -h))
    exact ⟨h.1, Or.inr ⟨e1, e2, by linarith [h.2]⟩⟩

/-- **Before the weak force breaks there are two rulers with no gaps, up to an overall sign.** For `3 + 2` places the
ruler `blockRuler K₃ K₂ r` has no gaps exactly when `(K₃, K₂, r)` is `±(1, 1, −1)` or `±(1, −1, 0)`. The first is the
ruler of whole-number spacetime points. -/
theorem axion_gap_free_above (K₃ K₂ r : ℤ) :
    BlockGapFree 3 2 K₃ K₂ r ↔
      (K₃ = 1 ∧ K₂ = 1 ∧ r = -1) ∨ (K₃ = -1 ∧ K₂ = -1 ∧ r = 1) ∨ (K₃ = 1 ∧ K₂ = -1 ∧ r = 0) ∨
        (K₃ = -1 ∧ K₂ = 1 ∧ r = 0) := by
  rw [block_gap_free_iff (m := 3) (n := 2) (by norm_num) (by norm_num) K₃ K₂ r]
  constructor
  · rintro ⟨h1, h2, h3⟩
    push_cast at h3
    have h1' : K₃ = 1 ∨ K₃ = -1 := h1.resolve_left (by norm_num)
    have h2' : K₂ = 1 ∨ K₂ = -1 := h2.resolve_left (by norm_num)
    rcases h1' with e1 | e1
    · rcases h2' with e2 | e2
      · exact Or.inl ⟨e1, e2, by omega⟩
      · exact Or.inr (Or.inr (Or.inl ⟨e1, e2, by omega⟩))
    · rcases h2' with e2 | e2
      · exact Or.inr (Or.inr (Or.inr ⟨e1, e2, by omega⟩))
      · exact Or.inr (Or.inl ⟨e1, e2, by omega⟩)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), Or.inr (by norm_num)⟩
    · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), Or.inl (by norm_num)⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inr (by norm_num)⟩
    · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl (by norm_num)⟩

/-- **They are the couplings of sizes `1`, `1` and `6`.** With `K₁ = 12 K₃ + 18 K₂ + 36 r`, the ruler
`blockRuler K₃ K₂ r` has no gaps on `3 + 2` places exactly when `K₃` and `K₂` are `1` or `−1` and `K₁` is `6` or
`−6`. By `axion_rule_iff` these are the smallest sizes that nonzero couplings can have. -/
theorem axion_gap_free_six (K₃ K₂ K₁ r : ℤ) (hK : K₁ = 12 * K₃ + 18 * K₂ + 36 * r) :
    BlockGapFree 3 2 K₃ K₂ r ↔ (K₃ = 1 ∨ K₃ = -1) ∧ (K₂ = 1 ∨ K₂ = -1) ∧ (K₁ = 6 ∨ K₁ = -6) := by
  rw [axion_gap_free_above K₃ K₂ r]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · omega
    · omega
    · omega
  · rintro ⟨h1, h2, h3⟩
    rcases h1 with e1 | e1
    · rcases h2 with e2 | e2
      · exact Or.inl ⟨e1, e2, by omega⟩
      · exact Or.inr (Or.inr (Or.inl ⟨e1, e2, by omega⟩))
    · rcases h2 with e2 | e2
      · exact Or.inr (Or.inr (Or.inr ⟨e1, e2, by omega⟩))
      · exact Or.inr (Or.inl ⟨e1, e2, by omega⟩)

/-- **With one place in the second block the ruler has two parts.** For two lists of the grid on `m + 1` places,
`blockRuler p q r` gives `p` times the plain overlap of the first blocks plus `q + r` times the product of their sums.
-/
theorem block_ruler_one_place {m : ℕ} (p q r : ℤ) (a a' : Fin m → ℤ) (b b' : Fin 1 → ℤ)
    (h : (∑ i, a i) + ∑ j, b j = 0) (h' : (∑ i, a' i) + ∑ j, b' j = 0) :
    blockRuler p q r a b a' b' = p * (∑ i, a i * a' i) + (q + r) * ((∑ i, a i) * ∑ i, a' i) := by
  have e : ∑ j, b j * b' j = b 0 * b' 0 := Fin.sum_univ_one _
  have e1 : ∑ j, b j = b 0 := Fin.sum_univ_one _
  have e2 : ∑ j, b' j = b' 0 := Fin.sum_univ_one _
  rw [e1] at h
  rw [e2] at h'
  unfold blockRuler
  rw [e]
  linear_combination q * b 0 * h' - q * (∑ i, a' i) * h

/-- **After the weak force breaks the ruler with no gaps is the plain one.** For `3 + 1` places the ruler
`blockRuler K₃ K₂ r` has no gaps exactly when `K₃` is `1` or `−1` and `K₂ + r = 0`. By `block_ruler_one_place` it then
gives two lists `K₃` times the plain overlap of their first three entries. -/
theorem axion_gap_free_below (K₃ K₂ r : ℤ) :
    BlockGapFree 3 1 K₃ K₂ r ↔ (K₃ = 1 ∨ K₃ = -1) ∧ K₂ + r = 0 := by
  rw [block_gap_free_iff (m := 3) (n := 1) (by norm_num) (by norm_num) K₃ K₂ r]
  constructor
  · rintro ⟨h1, -, h3⟩
    push_cast at h3
    refine ⟨?_, ?_⟩
    · omega
    · omega
  · rintro ⟨h1, h2⟩
    refine ⟨Or.inr h1, Or.inl rfl, ?_⟩
    push_cast
    omega

/-- **The list that matches the Higgs field is a whole step of time.** On `3 + 2` places let `(v, w)` be the list
`(1, 1, 1 | −2, −1)`. Its overlap under `blockRuler 1 1 (−1)` with each list of the grid is the last entry of that
list, which is the charge of the Higgs field of the Standard Model up to its sign (textbook), and its value is `−1`.
So `block_gap_free_charge` applies: the ruler of whole-number spacetime points still has no gaps after the weak force
breaks, as in `axion_gap_free_below`. The list is the reverse of the fourth list `fiveFrame 3` of `spacetime_frame`,
so in the coordinates of the spacetime grid it is the tick `(0, 0, 0, 1)` of `spacetime_tick_masses`, reversed. -/
theorem axion_higgs_list (v : Fin 3 → ℤ) (w : Fin 2 → ℤ) (hv : ∀ i, v i = 1) (h0 : w 0 = -2) (h1 : w 1 = -1) :
    (∀ (a : Fin 3 → ℤ) (b : Fin 2 → ℤ), (∑ i, a i) + ∑ j, b j = 0 → blockRuler 1 1 (-1) v w a b = b 1) ∧
      (∑ i, v i) + ∑ j, w j = 0 ∧ blockRuler 1 1 (-1) v w v w = -1 := by
  have key : ∀ (a : Fin 3 → ℤ) (b : Fin 2 → ℤ), (∑ i, a i) + ∑ j, b j = 0 →
      blockRuler 1 1 (-1) v w a b = b 1 := by
    intro a b h
    rw [Fin.sum_univ_three, Fin.sum_univ_two] at h
    simp only [blockRuler, Fin.sum_univ_three, Fin.sum_univ_two]
    rw [hv 0, hv 1, hv 2, h0, h1]
    linear_combination -2 * h
  have hs : (∑ i, v i) + ∑ j, w j = 0 := by
    have e1 : ∑ i, v i = v 0 + v 1 + v 2 := Fin.sum_univ_three _
    have e2 : ∑ j, w j = w 0 + w 1 := Fin.sum_univ_two _
    linear_combination e1 + e2 + hv 0 + hv 1 + hv 2 + h0 + h1
  exact ⟨key, hs, (key v w hs).trans h1⟩

/-- **The number `E/N` in terms of the ruler.** If `K₃` is not `0`, the couplings `K₃`, `K₂` and
`K₁ = 12 K₃ + 18 K₂ + 36 r` have `E/N = 2/3 + 2 (K₂ + r)/K₃`. For `K₃ = ±1` it differs from `2/3` by an even whole
number. -/
theorem axion_light_number (K₃ K₂ r : ℤ) (h : K₃ ≠ 0) :
    axionLight K₃ K₂ (12 * K₃ + 18 * K₂ + 36 * r) = 2 / 3 + 2 * ((K₂ : ℚ) + r) / K₃ := by
  have h3 : (K₃ : ℚ) ≠ 0 := by exact_mod_cast h
  have hinv : (K₃ : ℚ)⁻¹ * K₃ = 1 := inv_mul_cancel₀ h3
  have h2 : (K₃ : ℚ) / 2 ≠ 0 := div_ne_zero h3 two_ne_zero
  unfold axionLight
  rw [div_eq_iff h2]
  push_cast
  linear_combination -((K₂ : ℚ) + r) * hinv

/-- **No gaps after the weak force breaks gives `E/N = 2/3`.** If `blockRuler K₃ K₂ r` has no gaps on `3 + 1` places,
an axion with the couplings `K₃`, `K₂` and `K₁ = 12 K₃ + 18 K₂ + 36 r` has `E/N = 2/3`. -/
theorem axion_light_below (K₃ K₂ r : ℤ) (h : BlockGapFree 3 1 K₃ K₂ r) :
    axionLight K₃ K₂ (12 * K₃ + 18 * K₂ + 36 * r) = 2 / 3 := by
  obtain ⟨h1, h2⟩ := (axion_gap_free_below K₃ K₂ r).mp h
  have h3 : (K₂ : ℚ) + r = 0 := by exact_mod_cast h2
  rw [axion_light_number K₃ K₂ r (by omega), h3, mul_zero, zero_div, add_zero]

/-- **No gaps before the weak force breaks gives `E/N = 2/3` or `−4/3`.** If `blockRuler K₃ K₂ r` has no gaps on
`3 + 2` places, an axion with the couplings `K₃`, `K₂` and `K₁ = 12 K₃ + 18 K₂ + 36 r` has `E/N = 2/3`, when
`K₂ = K₃`, or `E/N = −4/3`, when `K₂ = −K₃`. The couplings `(1, 1, 0)` of SU(5), with `K₁ = 30`, have `E/N = 8/3`, and
their ruler has gaps. -/
theorem axion_light_above :
    (∀ K₃ K₂ r : ℤ, BlockGapFree 3 2 K₃ K₂ r →
      (K₂ = K₃ ∧ axionLight K₃ K₂ (12 * K₃ + 18 * K₂ + 36 * r) = 2 / 3) ∨
        (K₂ = -K₃ ∧ axionLight K₃ K₂ (12 * K₃ + 18 * K₂ + 36 * r) = -(4 / 3))) ∧
      axionLight 1 1 30 = 8 / 3 ∧ ¬ BlockGapFree 3 2 1 1 0 := by
  refine ⟨fun K₃ K₂ r h => ?_, ?_, fun h => ?_⟩
  · rcases (axion_gap_free_above K₃ K₂ r).mp h with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, by norm_num [axionLight]⟩
    · exact Or.inl ⟨rfl, by norm_num [axionLight]⟩
    · exact Or.inr ⟨rfl, by norm_num [axionLight]⟩
    · exact Or.inr ⟨by norm_num, by norm_num [axionLight]⟩
  · norm_num [axionLight]
  · have h' := (axion_gap_free_above 1 1 0).mp h
    omega

end AxionRuler

/-! ### Which part of an axion's ruler could be measured

The three couplings of an axion are not physical one by one. Quarks and leptons can be given a phase that turns with
the axion, and this moves a part of the couplings into a direct coupling of the axion to quarks and leptons (Choi,
Forslund, Lam and Shao, arXiv:2309.03937, footnote 8; Reece, arXiv:2309.03939, section 4.2). This section asks what such
a change can do to the ruler of the last section when the masses of the quarks and of the charged leptons stay free of
the axion, and what it leaves alone.

* `axion_phase_fields`: for one family such a change adds a multiple of `(0, 1, −18)` to `(K₃, K₂, K₁)`. The changes
  are those by baryon number and by lepton number, and this is in print (Bonilla, Brivio, Gavela and Sanz,
  arXiv:2107.11392, eqs. (2.10) and (2.11)). With three families of quarks and of leptons that all mix, changes of phase
  alone reach only the multiples by `3`; the other whole numbers need a direct coupling of the axion to baryon or lepton
  number (by hand). This `3` is the number of families put in.
* `axion_phase_ruler`: on the ruler the change is `(K₃, K₂, r) ↦ (K₃, K₂ + n, r − n)`, and `E/N` stays the same.
* `axion_same_below_iff`: two rulers agree after the weak force breaks exactly when they differ by such a change. So
  what does not depend on the choice of the phases is `K₃` together with the ruler after the weak force breaks.
* `axion_gap_free_once`, `axion_gap_free_form`: among the rulers that differ in this way at most one has no gaps
  before the weak force breaks. For `K₃ = 1` and `E/N = 2/3` the rulers are `(1, q, −q)`, and only `q = 1` has none. So
  before the weak force breaks "no gaps" belongs to the way the couplings are written, and not to the axion.
* `axion_time_every_form`: for a whole number `q` each of these rulers has a list of negative value, a direction of
  time, except `(1, 0, 0)`, the ruler of one heavy quark with the charge of the down quark (by hand).

What is not formalised. That the couplings change in this way is physics and is taken from the papers. The numbers in
`axion_phase_fields` are the sums over the fields of one family, written out by hand. A direct coupling of the axion to
baryon number may have any real size, so no measurement can read off `K₂` as a whole number as long as nothing but the
weak force itself breaks baryon number; a term that lets protons decay would end this (by hand). What the couplings and
the mass can give is `E/N` and the energy scale of the axion divided by `|K₃|`, not `K₃` by itself (the paper by Reece,
eqs. (5) and (6)). Nothing here is new, no mass follows, and the statements were written after the answer was known. -/

section AxionPhase

/-- **A change of phase that leaves the masses alone moves the couplings along one line.** Let the left-handed fields of
one family, the quark doublet, the anti-up quark, the anti-down quark, the lepton doublet and the anti-electron, turn
with the phases `cQ`, `cu`, `cd`, `cL` and `ce`, and the Higgs field with the phase `h`, so that the masses of the up
quark, of the down quark and of the electron do not turn. Then the sum over the fields for colour, `2 cQ + cu + cd`, is
`0`, and the sum for hypercharge, counted as `6Y`, is `−18` times the sum `3 cQ + cL` for the weak force. -/
theorem axion_phase_fields (cQ cu cd cL ce h : ℚ) (hu : cQ + cu + h = 0) (hd : cQ + cd - h = 0)
    (he : cL + ce - h = 0) :
    2 * cQ + cu + cd = 0 ∧
      6 * cQ * 1 ^ 2 + 3 * cu * (-4) ^ 2 + 3 * cd * 2 ^ 2 + 2 * cL * (-3) ^ 2 + ce * 6 ^ 2 = -18 * (3 * cQ + cL) :=
  ⟨by linear_combination hu + hd, by linear_combination 48 * hu + 12 * hd + 36 * he⟩

/-- **The change on the ruler, and the number that stays.** Let `K₁ = 12 K₃ + 18 K₂ + 36 r`. Adding `n (0, 1, −18)` to
the couplings `(K₃, K₂, K₁)` replaces the ruler `(K₃, K₂, r)` by `(K₃, K₂ + n, r − n)`, and `E/N` stays the same. -/
theorem axion_phase_ruler (K₃ K₂ K₁ r n : ℤ) (hK : K₁ = 12 * K₃ + 18 * K₂ + 36 * r) :
    K₁ - 18 * n = 12 * K₃ + 18 * (K₂ + n) + 36 * (r - n) ∧
      axionLight K₃ (K₂ + n) (K₁ - 18 * n) = axionLight K₃ K₂ K₁ := by
  refine ⟨by linear_combination hK, ?_⟩
  unfold axionLight
  push_cast
  ring

/-- **What is left after the weak force breaks is exactly what does not change.** Two rulers give the same overlaps on
the grid of `3 + 1` places exactly when they differ by a change `(K₃, K₂, r) ↦ (K₃, K₂ + n, r − n)`. -/
theorem axion_same_below_iff (p q r p' q' r' : ℤ) :
    (∀ (a a' : Fin 3 → ℤ) (b b' : Fin 1 → ℤ), (∑ i, a i) + ∑ j, b j = 0 → (∑ i, a' i) + ∑ j, b' j = 0 →
        blockRuler p' q' r' a b a' b' = blockRuler p q r a b a' b') ↔
      ∃ n : ℤ, p' = p ∧ q' = q + n ∧ r' = r - n := by
  constructor
  · intro h
    obtain ⟨u, u0, u1, u2⟩ : ∃ u : Fin 3 → ℤ, u 0 = 1 ∧ u 1 = 0 ∧ u 2 = 0 := ⟨![1, 0, 0], rfl, rfl, rfl⟩
    obtain ⟨v, v0, v1, v2⟩ : ∃ v : Fin 3 → ℤ, v 0 = 0 ∧ v 1 = 1 ∧ v 2 = 0 := ⟨![0, 1, 0], rfl, rfl, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : Fin 1 → ℤ, ∀ j, w j = -1 := ⟨_, fun _ => rfl⟩
    have eu : ∑ i, u i = u 0 + u 1 + u 2 := Fin.sum_univ_three _
    have ev : ∑ i, v i = v 0 + v 1 + v 2 := Fin.sum_univ_three _
    have ew : ∑ j, w j = w 0 := Fin.sum_univ_one _
    have e1 : ∑ i, u i * u i = u 0 * u 0 + u 1 * u 1 + u 2 * u 2 := Fin.sum_univ_three _
    have e2 : ∑ i, u i * v i = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := Fin.sum_univ_three _
    have hu : (∑ i, u i) + ∑ j, w j = 0 := by linear_combination eu + ew + u0 + u1 + u2 + hw 0
    have hv : (∑ i, v i) + ∑ j, w j = 0 := by linear_combination ev + ew + v0 + v1 + v2 + hw 0
    have h1 := h u u w w hu hu
    have h2 := h u v w w hu hv
    rw [block_ruler_one_place p' q' r' u u w w hu hu, block_ruler_one_place p q r u u w w hu hu, e1, eu, u0, u1,
      u2] at h1
    rw [block_ruler_one_place p' q' r' u v w w hu hv, block_ruler_one_place p q r u v w w hu hv, e2, eu, ev, u0, u1,
      u2, v0, v1, v2] at h2
    exact ⟨q' - q, by linear_combination h1 - h2, by ring, by linear_combination h2⟩
  · rintro ⟨n, hp, hq, hr⟩ a a' b b' h h'
    rw [block_ruler_one_place p' q' r' a a' b b' h h', block_ruler_one_place p q r a a' b b' h h', hp, hq, hr]
    ring

/-- **Among rulers that agree after the weak force breaks at most one has no gaps before.** If `(K₃, K₂, r)` and
`(K₃, K₂ + n, r − n)` both have no gaps on `3 + 2` places, then `n = 0`. -/
theorem axion_gap_free_once (K₃ K₂ r n : ℤ) (h : BlockGapFree 3 2 K₃ K₂ r)
    (h' : BlockGapFree 3 2 K₃ (K₂ + n) (r - n)) : n = 0 := by
  have e := (axion_gap_free_above K₃ K₂ r).mp h
  have e' := (axion_gap_free_above K₃ (K₂ + n) (r - n)).mp h'
  omega

/-- **Rulers with and without gaps that agree after the weak force breaks.** The rulers `(1, q, −q)` all belong to
`K₃ = 1` and `E/N = 2/3` and are all the plain ruler after the weak force breaks. On `3 + 2` places only the one with
`q = 1` has no gaps. -/
theorem axion_gap_free_form (q : ℤ) :
    axionLight 1 q (12 * 1 + 18 * q + 36 * -q) = 2 / 3 ∧ BlockGapFree 3 1 1 q (-q) ∧
      (BlockGapFree 3 2 1 q (-q) ↔ q = 1) := by
  have h1 : BlockGapFree 3 1 1 q (-q) := (axion_gap_free_below 1 q (-q)).mpr ⟨Or.inl rfl, by ring⟩
  refine ⟨axion_light_below 1 q (-q) h1, h1, ?_⟩
  rw [axion_gap_free_above 1 q (-q)]
  constructor
  · intro h
    omega
  · intro h
    exact Or.inl ⟨rfl, h, by omega⟩

/-- **A direction of time in every way of writing it but one.** Let `q` be a whole number. Under the ruler `(1, q, −q)`
on `3 + 2` places some list of the grid has a negative value exactly when `q` is not `0`: the list
`(−1, −1, −1 | 2, 1)`, of value `3 − 4q`, for `q ≥ 1`, and the list `(0, 0, 0 | 1, −1)`, of value `2q`, for
`q ≤ −1`. -/
theorem axion_time_every_form (q : ℤ) :
    (∃ (a : Fin 3 → ℤ) (b : Fin 2 → ℤ), (∑ i, a i) + ∑ j, b j = 0 ∧ blockRuler 1 q (-q) a b a b < 0) ↔ q ≠ 0 := by
  have val : ∀ (a : Fin 3 → ℤ) (b : Fin 2 → ℤ), blockRuler 1 q (-q) a b a b =
      a 0 * a 0 + a 1 * a 1 + a 2 * a 2 + q * (b 0 * b 0 + b 1 * b 1) -
        q * ((a 0 + a 1 + a 2) * (a 0 + a 1 + a 2)) := by
    intro a b
    simp only [blockRuler, Fin.sum_univ_three, Fin.sum_univ_two]
    ring
  constructor
  · rintro ⟨a, b, -, h⟩ hq
    rw [val a b, hq] at h
    linarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1), mul_self_nonneg (a 2)]
  · intro hq
    rcases (show q ≤ -1 ∨ 1 ≤ q by omega) with h | h
    · obtain ⟨a, ha⟩ : ∃ a : Fin 3 → ℤ, ∀ i, a i = 0 := ⟨_, fun _ => rfl⟩
      obtain ⟨b, b0, b1⟩ : ∃ b : Fin 2 → ℤ, b 0 = 1 ∧ b 1 = -1 := ⟨![1, -1], rfl, rfl⟩
      have ea : ∑ i, a i = a 0 + a 1 + a 2 := Fin.sum_univ_three _
      have eb : ∑ j, b j = b 0 + b 1 := Fin.sum_univ_two _
      refine ⟨a, b, by linear_combination ea + eb + ha 0 + ha 1 + ha 2 + b0 + b1, ?_⟩
      rw [val a b, ha 0, ha 1, ha 2, b0, b1]
      linarith
    · obtain ⟨a, ha⟩ : ∃ a : Fin 3 → ℤ, ∀ i, a i = -1 := ⟨_, fun _ => rfl⟩
      obtain ⟨b, b0, b1⟩ : ∃ b : Fin 2 → ℤ, b 0 = 2 ∧ b 1 = 1 := ⟨![2, 1], rfl, rfl⟩
      have ea : ∑ i, a i = a 0 + a 1 + a 2 := Fin.sum_univ_three _
      have eb : ∑ j, b j = b 0 + b 1 := Fin.sum_univ_two _
      refine ⟨a, b, by linear_combination ea + eb + ha 0 + ha 1 + ha 2 + b0 + b1, ?_⟩
      rw [val a b, ha 0, ha 1, ha 2, b0, b1]
      linarith

end AxionPhase

/-! ### A ruler that may leave a force alone, and what "no gaps" means for the string of an axion

An axion has a string: a line around which it makes one full turn (textbook). The couplings of the axion then take
charge out of the space around the string, and the string has to carry modes that make up for it. Heidenreich, Reece
and Rudelius (arXiv:2108.11383, appendix B) build the case with the smallest number of new degrees of freedom, one
periodic field for each gauge field, and note that it makes sense when the table of the axion's couplings is
unimodular. For a table of whole numbers that is the condition of no gaps, `BlockGapFree`, read on the diagonal gauge
fields (that reading is by hand). So a ruler with no gaps has a published meaning: the string needs nothing beyond one
mode for each gauge field. It is a condition of simplicity and not of consistency, since the axion of an `SU(5)` theory
with one heavy multiplet of five has a ruler with gaps (`axion_light_above`).

A string can also leave a force alone. This section asks for no gaps only among the charges that the ruler sees.

* `BlockGapFreeSeen`: each list `(c, d)` that gives `0` on the lists the ruler does not see has a match in the grid.
  `block_seen_of_gap_free`: a ruler with no gaps has this property.
* `axion_seen_above`: for `3 + 2` places and `K₃ ≠ 0` it adds `±(1, 0, 0)` to the rulers of `axion_gap_free_above`.
  That ruler leaves the weak force alone; it belongs to one heavy quark with the charge of the down quark (by hand).
* `axion_seen_below`, `axion_seen_light`: after the weak force breaks it adds nothing. With `K₃ ≠ 0` the ruler is the
  plain one, and `E/N = 2/3`.
* `block_seen_first_only`: the ruler `±(1, 0, 0)` has the property for all sizes of the two blocks. So the choice of
  `3 + 2` in `block_gap_free_two_scales` needs a ruler that sees every force.

Before the weak force breaks the ruler depends on how the phases of the quarks and leptons are chosen (last section), so
`axion_seen_above` and `block_seen_first_only` are about a way of writing the couplings; `(1, 0, 0)` and `(1, 1, −1)`
agree after the weak force breaks (`axion_same_below_iff`). `axion_seen_below` and `axion_seen_light` do not depend on
that choice.

The statements were written after the answer was known. No axion has been seen, and no mass follows. -/

section AxionString

/-- The ruler `blockRuler p q r` has no gaps among the charges that it sees. The lists of the grid that have overlap `0`
with the whole grid are not seen. For every list `(c, d)` of whole numbers that gives `0` on each of those, there is a
list `(a, b)` of the grid whose overlap with each list `(a', b')` of the grid is `∑ cᵢ a'ᵢ + ∑ dⱼ b'ⱼ`. -/
def BlockGapFreeSeen (m n : ℕ) (p q r : ℤ) : Prop :=
  ∀ (c : Fin m → ℤ) (d : Fin n → ℤ),
    (∀ (u : Fin m → ℤ) (w : Fin n → ℤ), (∑ i, u i) + ∑ j, w j = 0 →
      (∀ (a' : Fin m → ℤ) (b' : Fin n → ℤ), (∑ i, a' i) + ∑ j, b' j = 0 → blockRuler p q r u w a' b' = 0) →
        (∑ i, c i * u i) + ∑ j, d j * w j = 0) →
      ∃ (a : Fin m → ℤ) (b : Fin n → ℤ), (∑ i, a i) + ∑ j, b j = 0 ∧
        ∀ (a' : Fin m → ℤ) (b' : Fin n → ℤ), (∑ i, a' i) + ∑ j, b' j = 0 →
          blockRuler p q r a b a' b' = (∑ i, c i * a' i) + ∑ j, d j * b' j

/-- **No gaps at all gives no gaps among the charges that are seen.** -/
theorem block_seen_of_gap_free {m n : ℕ} {p q r : ℤ} (h : BlockGapFree m n p q r) : BlockGapFreeSeen m n p q r :=
  fun c d _ => h c d

/-- **A ruler that sees only the first block has no gaps among the charges it sees, for all sizes.** Let the second
block have at least one place and let `p` be `1` or `−1`. Then `blockRuler p 0 0` has the property
`BlockGapFreeSeen`, whatever the two sizes are. In the proof the lists that are not seen force `d` to have equal
entries `e`, and `(c, d)` is matched by the list with `aᵢ = p (cᵢ − e)`. -/
theorem block_seen_first_only {m n : ℕ} (hn : 0 < n) (p : ℤ) (hp : p = 1 ∨ p = -1) : BlockGapFreeSeen m n p 0 0 := by
  intro c d hnull
  have hsq := unit_sq hp
  obtain ⟨j₀, -⟩ : ∃ j : Fin n, j = j := ⟨⟨0, hn⟩, rfl⟩
  have hd : ∀ j, d j = d j₀ := by
    intro j
    obtain ⟨z, hz⟩ : ∃ z : Fin m → ℤ, ∀ i, z i = 0 := ⟨_, fun _ => rfl⟩
    obtain ⟨u, hu1, hux⟩ := unit_list j 1
    obtain ⟨w, hw1, hwx⟩ := unit_list j₀ (-1)
    obtain ⟨g, hg⟩ : ∃ g : Fin n → ℤ, ∀ k, g k = u k + w k := ⟨_, fun _ => rfl⟩
    have e1 : ∑ i, z i = 0 := Finset.sum_eq_zero fun i _ => hz i
    have e2 : ∑ k, g k = (∑ k, u k) + ∑ k, w k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => hg k
    have e3 : ∑ k, d k * g k = (∑ k, d k * u k) + ∑ k, d k * w k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [hg k, mul_add]
    have e4 : ∑ i, c i * z i = 0 := Finset.sum_eq_zero fun i _ => by rw [hz i, mul_zero]
    have h := hnull z g (by linear_combination e1 + e2 + hu1 + hw1) (by
      intro a' b' _
      have e5 : ∑ i, z i * a' i = 0 := Finset.sum_eq_zero fun i _ => by rw [hz i, zero_mul]
      unfold blockRuler
      linear_combination p * e5)
    have h1 := hux d
    have h2 := hwx d
    linear_combination h - e4 - e3 - h1 - h2
  obtain ⟨a, ha⟩ : ∃ a : Fin m → ℤ, ∀ i, a i = p * (c i - d j₀) := ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb, -⟩ := unit_list j₀ (-∑ i, a i)
  refine ⟨a, b, by linear_combination hb, ?_⟩
  intro a' b' h'
  have e1 := scaled_mul p (-(d j₀)) c a a' fun i => by
    rw [ha i]
    linear_combination (c i - d j₀) * hsq
  have e2 : ∑ j, d j * b' j = d j₀ * ∑ j, b' j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hd j]
  unfold blockRuler
  linear_combination e1 - e2 - d j₀ * h'

/-- The overlap of a list on `3 + n` places with a list that lies in the first block and adds up to `0` there. -/
private theorem ruler_inside {n : ℕ} (p q r : ℤ) (u x : Fin 3 → ℤ) (w z : Fin n → ℤ) (hz : ∀ j, z j = 0)
    (hx : x 0 + x 1 + x 2 = 0) :
    blockRuler p q r u w x z = p * (u 0 * x 0 + u 1 * x 1 + u 2 * x 2) := by
  have e1 : ∑ j, w j * z j = 0 := Finset.sum_eq_zero fun j _ => by rw [hz j, mul_zero]
  have e2 : ∑ i, x i = 0 := (Fin.sum_univ_three x).trans hx
  have e3 : ∑ i, u i * x i = u 0 * x 0 + u 1 * x 1 + u 2 * x 2 := Fin.sum_univ_three _
  unfold blockRuler
  linear_combination q * e1 + r * (∑ i, u i) * e2 + p * e3

/-- With three places in the first block and `p ≠ 0`, no gaps among the charges that are seen gives `p = ±1`: match the
list `(1, −1, 0)` of the first block and take the overlap with `(1, 0, −1)`. -/
private theorem seen_colour {n : ℕ} {p q r : ℤ} (hp : p ≠ 0) (h : BlockGapFreeSeen 3 n p q r) : p = 1 ∨ p = -1 := by
  obtain ⟨c, c0, c1, c2⟩ : ∃ c : Fin 3 → ℤ, c 0 = 1 ∧ c 1 = -1 ∧ c 2 = 0 := ⟨![1, -1, 0], rfl, rfl, rfl⟩
  obtain ⟨x, x0, x1, x2⟩ : ∃ x : Fin 3 → ℤ, x 0 = 1 ∧ x 1 = 0 ∧ x 2 = -1 := ⟨![1, 0, -1], rfl, rfl, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : Fin n → ℤ, ∀ j, z j = 0 := ⟨_, fun _ => rfl⟩
  have hc : c 0 + c 1 + c 2 = 0 := by linear_combination c0 + c1 + c2
  have hx : x 0 + x 1 + x 2 = 0 := by linear_combination x0 + x1 + x2
  have hz0 : ∑ j, z j = 0 := Finset.sum_eq_zero fun j _ => hz j
  have hzw : ∀ w : Fin n → ℤ, ∑ j, z j * w j = 0 := fun w =>
    Finset.sum_eq_zero fun j _ => by rw [hz j, zero_mul]
  have ec : ∑ i, c i = c 0 + c 1 + c 2 := Fin.sum_univ_three _
  have ex : ∑ i, x i = x 0 + x 1 + x 2 := Fin.sum_univ_three _
  obtain ⟨a, b, -, hov⟩ := h c z (by
    intro u w _ hnull
    have h1 := hnull c z (by linear_combination ec + hc + hz0)
    rw [ruler_inside p q r u c w z hz hc, c0, c1, c2] at h1
    have h2 : u 0 - u 1 = 0 :=
      (mul_eq_zero.mp (show p * (u 0 - u 1) = 0 by linear_combination h1)).resolve_left hp
    have e : ∑ i, c i * u i = c 0 * u 0 + c 1 * u 1 + c 2 * u 2 := Fin.sum_univ_three _
    rw [c0, c1, c2] at e
    linear_combination e + hzw w + h2)
  have h1 := hov x z (by linear_combination ex + hx + hz0)
  have e : ∑ i, c i * x i = c 0 * x 0 + c 1 * x 1 + c 2 * x 2 := Fin.sum_univ_three _
  rw [ruler_inside p q r a x b z hz hx, hzw z, e, x0, x1, x2, c0, c1, c2] at h1
  exact unit_of_mul_one (show p * (a 0 - a 2) = 1 by linear_combination h1)

/-- A list whose overlap with the whole grid is `0`, on the steps between the two blocks. -/
private theorem null_step {m n : ℕ} {p q r : ℤ} (u : Fin m → ℤ) (w : Fin n → ℤ)
    (hnull : ∀ (a' : Fin m → ℤ) (b' : Fin n → ℤ), (∑ i, a' i) + ∑ j, b' j = 0 → blockRuler p q r u w a' b' = 0)
    (i : Fin m) (j : Fin n) : p * u i + r * (∑ k, u k) - q * w j = 0 := by
  obtain ⟨y, hy⟩ : ∃ y : Fin m → ℤ, ∀ i, y i = 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : Fin n → ℤ, ∀ j, z j = 0 := ⟨_, fun _ => rfl⟩
  have h := match_step p q r u y w z (fun a' b' h' => by
    have e1 : ∑ i, y i * a' i = 0 := Finset.sum_eq_zero fun i _ => by rw [hy i, zero_mul]
    have e2 : ∑ j, z j * b' j = 0 := Finset.sum_eq_zero fun j _ => by rw [hz j, zero_mul]
    linear_combination hnull a' b' h' - e1 - e2) i j
  linear_combination h + hy i - hz j

/-- If `p` and `n p + m q + m n r` are not `0`, and `q` is not `0` either unless the second block has one place, then
only the zero list has overlap `0` with the whole grid. -/
private theorem null_lists {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {p q r : ℤ} (hp : p ≠ 0) (hq : n = 1 ∨ q ≠ 0)
    (hD : (n : ℤ) * p + m * q + m * n * r ≠ 0) (u : Fin m → ℤ) (w : Fin n → ℤ) (hs : (∑ i, u i) + ∑ j, w j = 0)
    (hnull : ∀ (a' : Fin m → ℤ) (b' : Fin n → ℤ), (∑ i, a' i) + ∑ j, b' j = 0 → blockRuler p q r u w a' b' = 0) :
    (∀ i, u i = 0) ∧ ∀ j, w j = 0 := by
  obtain ⟨y, hy⟩ : ∃ y : Fin m → ℤ, ∀ i, y i = 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : Fin n → ℤ, ∀ j, z j = 0 := ⟨_, fun _ => rfl⟩
  have hys : ∑ i, y i = 0 := Finset.sum_eq_zero fun i _ => hy i
  have hzs : ∑ j, z j = 0 := Finset.sum_eq_zero fun j _ => hz j
  have hst := null_step u w hnull
  have h1 : ∀ j, ((m : ℤ) * q) * w j = z j + (p + m * r) * ∑ k, u k := by
    intro j
    have h := scaled_sum p (q * w j - r * ∑ k, u k) y u fun i => by linear_combination hst i j - hy i
    linear_combination -h - hys - hz j
  have h2 := scaled_sum ((m : ℤ) * q) ((p + m * r) * ∑ k, u k) z w h1
  have h3 : ((n : ℤ) * p + m * q + m * n * r) * ∑ k, u k = 0 := by
    linear_combination (m : ℤ) * q * hs - h2 - hzs
  have hU : ∑ k, u k = 0 := (mul_eq_zero.mp h3).resolve_left hD
  have hw : ∀ j, w j = 0 := by
    rcases hq with hn1 | hq
    · subst hn1
      intro j
      have e : ∑ k, w k = w 0 := Fin.sum_univ_one _
      rw [Subsingleton.elim j 0]
      linear_combination hs - hU - e
    · intro j
      have hm0 : (m : ℤ) ≠ 0 := by omega
      have h4 : (m : ℤ) * q * w j = 0 := by linear_combination h1 j + hz j + (p + m * r) * hU
      exact (mul_eq_zero.mp h4).resolve_left (mul_ne_zero hm0 hq)
  refine ⟨fun i => ?_, hw⟩
  have h5 : p * u i = 0 := by linear_combination hst i ⟨0, hn⟩ - r * hU + q * hw ⟨0, hn⟩
  exact (mul_eq_zero.mp h5).resolve_left hp

/-- When only the zero list has overlap `0` with the whole grid, every charge is seen. -/
private theorem seen_full {m n : ℕ} {p q r : ℤ}
    (h0 : ∀ (u : Fin m → ℤ) (w : Fin n → ℤ), (∑ i, u i) + ∑ j, w j = 0 →
      (∀ (a' : Fin m → ℤ) (b' : Fin n → ℤ), (∑ i, a' i) + ∑ j, b' j = 0 → blockRuler p q r u w a' b' = 0) →
        (∀ i, u i = 0) ∧ ∀ j, w j = 0)
    (h : BlockGapFreeSeen m n p q r) : BlockGapFree m n p q r := by
  intro c d
  refine h c d fun u w hs hnull => ?_
  obtain ⟨hu, hw⟩ := h0 u w hs hnull
  have e1 : ∑ i, c i * u i = 0 := Finset.sum_eq_zero fun i _ => by rw [hu i, mul_zero]
  have e2 : ∑ j, d j * w j = 0 := Finset.sum_eq_zero fun j _ => by rw [hw j, mul_zero]
  linear_combination e1 + e2

/-- **Before the weak force breaks, a ruler may also leave the weak force alone.** Let `K₃` not be `0`. For `3 + 2`
places the ruler `blockRuler K₃ K₂ r` has no gaps among the charges that it sees exactly when it has no gaps at all, as
in `axion_gap_free_above`, or `(K₃, K₂, r)` is `±(1, 0, 0)`. -/
theorem axion_seen_above (K₃ K₂ r : ℤ) (h3 : K₃ ≠ 0) :
    BlockGapFreeSeen 3 2 K₃ K₂ r ↔ BlockGapFree 3 2 K₃ K₂ r ∨ ((K₃ = 1 ∨ K₃ = -1) ∧ K₂ = 0 ∧ r = 0) := by
  constructor
  · intro h
    have hp := seen_colour h3 h
    by_cases hq : K₂ = 0
    · refine Or.inr ⟨hp, hq, ?_⟩
      obtain ⟨c, c0, c1, c2⟩ : ∃ c : Fin 3 → ℤ, c 0 = 1 ∧ c 1 = 0 ∧ c 2 = 0 := ⟨![1, 0, 0], rfl, rfl, rfl⟩
      obtain ⟨z, hz⟩ : ∃ z : Fin 2 → ℤ, ∀ j, z j = 0 := ⟨_, fun _ => rfl⟩
      obtain ⟨a, b, -, hov⟩ := h c z (by
        intro u w _ hnull
        have s0 := null_step u w hnull 0 0
        have s1 := null_step u w hnull 1 0
        have s2 := null_step u w hnull 2 0
        have eU : ∑ k, u k = u 0 + u 1 + u 2 := Fin.sum_univ_three _
        rw [hq, eU] at s0 s1 s2
        have hU := (mul_eq_zero.mp (show (K₃ + 3 * r) * (u 0 + u 1 + u 2) = 0 by
          linear_combination s0 + s1 + s2)).resolve_left (by omega)
        have h0 := (mul_eq_zero.mp (show K₃ * u 0 = 0 by linear_combination s0 - r * hU)).resolve_left h3
        have e1 : ∑ i, c i * u i = c 0 * u 0 + c 1 * u 1 + c 2 * u 2 := Fin.sum_univ_three _
        have e2 : ∑ j, z j * w j = 0 := Finset.sum_eq_zero fun j _ => by rw [hz j, zero_mul]
        rw [c0, c1, c2] at e1
        linear_combination e1 + e2 + h0)
      have s0 := match_step K₃ K₂ r a c b z hov 0 0
      have s1 := match_step K₃ K₂ r a c b z hov 1 0
      have s2 := match_step K₃ K₂ r a c b z hov 2 0
      have eA : ∑ k, a k = a 0 + a 1 + a 2 := Fin.sum_univ_three _
      rw [hq, eA, hz 0] at s0 s1 s2
      have hA : (K₃ + 3 * r) * (a 0 + a 1 + a 2) = 1 := by linear_combination s0 + s1 + s2 + c0 + c1 + c2
      have hu := unit_of_mul_one hA
      omega
    · exact Or.inl (seen_full (null_lists (by norm_num) (by norm_num) h3 (Or.inr hq) (by push_cast; omega)) h)
  · rintro (h | ⟨hp, hq, hr⟩)
    · exact block_seen_of_gap_free h
    · rw [hq, hr]
      exact block_seen_first_only (by norm_num) K₃ hp

/-- **After the weak force breaks, leaving a force alone adds nothing.** Let `K₃` not be `0`. For `3 + 1` places the
ruler `blockRuler K₃ K₂ r` has no gaps among the charges that it sees exactly when it has no gaps at all, so by
`axion_gap_free_below` exactly when `K₃` is `1` or `−1` and `K₂ + r = 0`. -/
theorem axion_seen_below (K₃ K₂ r : ℤ) (h3 : K₃ ≠ 0) :
    BlockGapFreeSeen 3 1 K₃ K₂ r ↔ BlockGapFree 3 1 K₃ K₂ r := by
  constructor
  · intro h
    have hp := seen_colour h3 h
    exact seen_full (null_lists (by norm_num) (by norm_num) h3 (Or.inl rfl) (by push_cast; omega)) h
  · exact block_seen_of_gap_free

/-- **The simplest string after the weak force breaks gives `E/N = 2/3`.** If the axion couples to colour, `K₃ ≠ 0`,
and `blockRuler K₃ K₂ r` has no gaps on `3 + 1` places among the charges that it sees, then the couplings `K₃`, `K₂`
and `K₁ = 12 K₃ + 18 K₂ + 36 r` have `E/N = 2/3`. -/
theorem axion_seen_light (K₃ K₂ r : ℤ) (h3 : K₃ ≠ 0) (h : BlockGapFreeSeen 3 1 K₃ K₂ r) :
    axionLight K₃ K₂ (12 * K₃ + 18 * K₂ + 36 * r) = 2 / 3 :=
  axion_light_below K₃ K₂ r ((axion_seen_below K₃ K₂ r h3).mp h)

end AxionString

/-! ### How far the group reaches

`S(U(2) × U(3))`, one family of particles repeated any number of times, cancelled anomalies, the lock of six and one
Higgs doublet: this section exhibits, for every number of families, every three positive force strengths and every
table of masses and mixings, a world with all of these properties. So none of the three follows from the properties, nor
does any further particle: the known content is itself such a world, with massless neutrinos. The table of neutrino
masses below uses neutral partners `ν^c`, which feel no force and are not counted in the content. A number of families
has to come from an added demand, and the last three theorems say which kinds of demand cannot single out one number,
and which can. Everything here is elementary or textbook physics. It says nothing about demands of other kinds. -/

section HowFar

open scoped Matrix

namespace Content

/-- Two fermion contents side by side, under the same forces: the lists of both. -/
def stack (c c' : Content) : Content :=
  ⟨c.s ++ c'.s, c.d ++ c'.d, c.t ++ c'.t, c.tb ++ c'.tb, c.q ++ c'.q, c.qb ++ c'.qb⟩

/-- `N` copies of a fermion content side by side. -/
def copies (c : Content) : ℕ → Content
  | 0 => ⟨[], [], [], [], [], []⟩
  | N + 1 => stack c (copies c N)

end Content

/-- **Cancelled anomalies and the lock survive putting two worlds side by side.** If two contents are free of anomalies
and the part of order `m` of the lock acts trivially on both, the same holds for the two together. -/
theorem content_stack {c c' : Content} {m : ℤ} (h : c.AnomalyFree ∧ c.Lock m) (h' : c'.AnomalyFree ∧ c'.Lock m) :
    (c.stack c').AnomalyFree ∧ (c.stack c').Lock m := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, l1, l2, l3, l4, l5, l6⟩ := h
  obtain ⟨⟨b1, b2, b3, b4, b5, b6⟩, k1, k2, k3, k4, k5, k6⟩ := h'
  constructor
  · simp only [Content.AnomalyFree, Content.stack, List.length_append, List.sum_append, List.map_append, Nat.cast_add]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · omega
    · linarith
    · linarith
    · linarith
    · linarith
  · simp only [Content.Lock, Content.stack, List.forall_mem_append]
    exact ⟨⟨l1, k1⟩, ⟨l2, k2⟩, ⟨l3, k3⟩, ⟨l4, k4⟩, ⟨l5, k5⟩, ⟨l6, k6⟩⟩

/-- **Copies add.** `m + n` copies of a content are `m` copies and `n` copies side by side. -/
theorem content_copies_add (c : Content) (m n : ℕ) : c.copies (m + n) = (c.copies m).stack (c.copies n) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ m ih =>
    have e : m + 1 + n = m + n + 1 := by omega
    rw [e]
    change c.stack (c.copies (m + n)) = (c.stack (c.copies m)).stack (c.copies n)
    rw [ih]
    simp only [Content.stack, List.append_assoc]

/-- **Every number of families passes.** For every `N ≥ 1`, `N` copies of one family of the Standard Model are free of
anomalies, have no mass term without the Higgs field, feel all three forces, have `15 N` fermions, and the lock of order
six acts trivially on them. -/
theorem families_every_number {N : ℕ} (hN : 1 ≤ N) :
    (smFamily.copies N).AnomalyFree ∧ (smFamily.copies N).Chiral ∧ (smFamily.copies N).Nontrivial ∧
      (smFamily.copies N).weyl = 15 * N ∧ (smFamily.copies N).Lock 6 := by
  have base := smFamily_consistent
  have hal : ∀ M : ℕ, (smFamily.copies M).AnomalyFree ∧ (smFamily.copies M).Lock 6 := by
    intro M
    induction M with
    | zero =>
      change Content.AnomalyFree ⟨[], [], [], [], [], []⟩ ∧ Content.Lock ⟨[], [], [], [], [], []⟩ 6
      unfold Content.AnomalyFree Content.Lock
      decide
    | succ M ih => exact content_stack ⟨base.1, base.2.2.2.2⟩ ih
  have hw : ∀ M : ℕ, (smFamily.copies M).weyl = 15 * M := by
    intro M
    induction M with
    | zero => rfl
    | succ M ih =>
      have e : (smFamily.copies (M + 1)).weyl = smFamily.weyl + (smFamily.copies M).weyl := by
        change (smFamily.stack (smFamily.copies M)).weyl = _
        simp only [Content.weyl, Content.stack, List.length_append]
        ring
      rw [e, ih, base.2.2.2.1]
      ring
  have hm : ∀ M : ℕ, (∀ x ∈ (smFamily.copies M).s, x = 6) ∧ (∀ x ∈ (smFamily.copies M).d, x = -3) ∧
      (∀ x ∈ (smFamily.copies M).t, False) ∧ ∀ x ∈ (smFamily.copies M).qb, False := by
    intro M
    induction M with
    | zero =>
      change (∀ x ∈ ([] : List ℤ), x = 6) ∧ (∀ x ∈ ([] : List ℤ), x = -3) ∧ (∀ x ∈ ([] : List ℤ), False) ∧
        ∀ x ∈ ([] : List ℤ), False
      decide
    | succ M ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      change (∀ x ∈ ([6] : List ℤ) ++ (smFamily.copies M).s, x = 6) ∧
        (∀ x ∈ ([-3] : List ℤ) ++ (smFamily.copies M).d, x = -3) ∧
        (∀ x ∈ ([] : List ℤ) ++ (smFamily.copies M).t, False) ∧ ∀ x ∈ ([] : List ℤ) ++ (smFamily.copies M).qb, False
      refine ⟨List.forall_mem_append.2 ⟨fun x hx => List.mem_singleton.1 hx, h1⟩,
        List.forall_mem_append.2 ⟨fun x hx => List.mem_singleton.1 hx, h2⟩, ?_, ?_⟩
      · rw [List.nil_append]
        exact h3
      · rw [List.nil_append]
        exact h4
  obtain ⟨hs, hd, ht, hqb⟩ := hm N
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hq : (1 : ℤ) ∈ (smFamily.copies (M + 1)).q := by
    change (1 : ℤ) ∈ ([1] : List ℤ) ++ (smFamily.copies M).q
    exact List.mem_append_left _ (List.mem_singleton.2 rfl)
  have hl : 0 < (smFamily.copies (M + 1)).q.length := List.length_pos_of_mem hq
  refine ⟨(hal _).1, ?_, ?_, hw _, (hal _).2⟩
  · unfold Content.Chiral
    refine ⟨fun x hx => ?_, List.pairwise_of_forall_mem_list fun x hx y hy => ?_,
      List.pairwise_of_forall_mem_list fun x hx y hy => ?_, fun x hx => (ht x hx).elim,
      fun _ _ y hy => (hqb y hy).elim⟩
    · rw [hs x hx]
      norm_num
    · rw [hs x hx, hs y hy]
      norm_num
    · rw [hd x hx, hd y hy]
      norm_num
  · unfold Content.Nontrivial
    exact ⟨by omega, by omega, 1, List.mem_append_left _ (List.mem_append_right _ hq), one_ne_zero⟩

/-! ### The mass terms -/

/-- The matter fields of `N` families and one Higgs doublet at a point. The two rows of `Q i` are its two weak places,
the three columns its colours. -/
structure FamilyFields (N : ℕ) where
  /-- the quark doublets -/
  Q : Fin N → Matrix (Fin 2) (Fin 3) ℂ
  /-- the up-type antiquarks -/
  u : Fin N → Fin 3 → ℂ
  /-- the down-type antiquarks -/
  d : Fin N → Fin 3 → ℂ
  /-- the lepton doublets -/
  L : Fin N → Fin 2 → ℂ
  /-- the charged antileptons -/
  e : Fin N → ℂ
  /-- the neutral partners -/
  n : Fin N → ℂ
  /-- the Higgs field -/
  H : Fin 2 → ℂ

/-- `v₀ w₁ − v₁ w₀`, the invariant of two weak doublets. -/
noncomputable def weakPair (v w : Fin 2 → ℂ) : ℂ := v 0 * w 1 - v 1 * w 0

/-- **The invariant of two doublets is multiplied by the determinant.** -/
theorem weakPair_mulVec (A : Matrix (Fin 2) (Fin 2) ℂ) (v w : Fin 2 → ℂ) :
    weakPair (A *ᵥ v) (A *ᵥ w) = A.det * weakPair v w := by
  simp only [weakPair, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

namespace FamilyFields

/-- An element `(A, B)` of `S(U(2) × U(3))` acts in the same way on every family: `Q ↦ A Q Bᵀ`,
`u^c ↦ det B · conj(B) u^c`, `d^c ↦ conj(B) d^c`, `L ↦ conj(A) L`, `e^c ↦ det A · e^c`, `ν^c ↦ ν^c`, and `H ↦ A H`.
On `(u³, u⁻²)` with a phase `u` these are the phases `u, u⁻⁴, u², u⁻³, u⁶, 1`, and `u³` for `H`. The first five
exponents are the values of `6Y` in `smFamily`; `ν^c` has `6Y = 0` and is not in `smFamily`. -/
noncomputable def act {N : ℕ} (g : smGroup) (f : FamilyFields N) : FamilyFields N where
  Q i := (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ) * f.Q i * (g.1.2 : Matrix (Fin 3) (Fin 3) ℂ)ᵀ
  u i := (g.1.2 : Matrix (Fin 3) (Fin 3) ℂ).det • (((g.1.2 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ)ᵀ *ᵥ f.u i)
  d i := ((g.1.2 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ)ᵀ *ᵥ f.d i
  L i := ((g.1.1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)ᵀ *ᵥ f.L i
  e i := (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ).det * f.e i
  n i := f.n i
  H := (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ f.H

/-- The mass terms of `N` families with one Higgs doublet, for four `N × N` tables of couplings. -/
noncomputable def massTerm {N : ℕ} (yu yd ye yn : Matrix (Fin N) (Fin N) ℂ) (f : FamilyFields N) : ℂ :=
  ∑ i, ∑ j, (yu i j * weakPair f.H (f.Q i *ᵥ f.u j) + yd i j * (star f.H ⬝ᵥ (f.Q i *ᵥ f.d j)) +
    ye i j * (weakPair (star f.H) (f.L i) * f.e j) + yn i j * ((f.L i ⬝ᵥ f.H) * f.n j))

end FamilyFields

/-- The four kinds of mass term, one at a time, are unchanged by a pair of unitary matrices with `det A · det B = 1`. -/
private theorem mass_pieces {A : Matrix (Fin 2) (Fin 2) ℂ} {B : Matrix (Fin 3) (Fin 3) ℂ} (hA : Aᴴ * A = 1)
    (hB : Bᴴ * B = 1) (hdet : A.det * B.det = 1) (Q : Matrix (Fin 2) (Fin 3) ℂ) (u d : Fin 3 → ℂ)
    (L H : Fin 2 → ℂ) (e : ℂ) :
    weakPair (A *ᵥ H) ((A * Q * Bᵀ) *ᵥ (B.det • ((Bᴴ)ᵀ *ᵥ u))) = weakPair H (Q *ᵥ u) ∧
      star (A *ᵥ H) ⬝ᵥ ((A * Q * Bᵀ) *ᵥ ((Bᴴ)ᵀ *ᵥ d)) = star H ⬝ᵥ (Q *ᵥ d) ∧
      weakPair (star (A *ᵥ H)) ((Aᴴ)ᵀ *ᵥ L) * (A.det * e) = weakPair (star H) L * e ∧
      ((Aᴴ)ᵀ *ᵥ L) ⬝ᵥ (A *ᵥ H) = L ⬝ᵥ H := by
  have hBT : Bᵀ * (Bᴴ)ᵀ = 1 := by rw [← Matrix.transpose_mul, hB, Matrix.transpose_one]
  have hQ : ∀ w : Fin 3 → ℂ, (A * Q * Bᵀ) *ᵥ ((Bᴴ)ᵀ *ᵥ w) = A *ᵥ (Q *ᵥ w) := by
    intro w
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (A * Q), hBT, Matrix.mul_one]
  have hAd : ((Aᴴ)ᵀ).det * A.det = 1 := by
    rw [Matrix.det_transpose, ← Matrix.det_mul, hA, Matrix.det_one]
  have hsmul : ∀ (c : ℂ) (v w : Fin 2 → ℂ), weakPair v (c • w) = c * weakPair v w := by
    intro c v w
    simp only [weakPair, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mulVec_smul, hQ, hsmul, weakPair_mulVec]
    linear_combination weakPair H (Q *ᵥ u) * hdet
  · rw [hQ, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hA, Matrix.vecMul_one]
  · rw [Matrix.star_mulVec, ← Matrix.mulVec_transpose, weakPair_mulVec]
    linear_combination weakPair (star H) L * e * hAd
  · rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hA, Matrix.vecMul_one]

/-- **The mass terms allow every table of couplings, for every number of families.** Whatever the four `N × N` tables
of couplings are, the mass terms of `N` families are unchanged by every element of `S(U(2) × U(3))`, so also by every
element with whole-number entries of any kind. -/
theorem massTerm_act {N : ℕ} (yu yd ye yn : Matrix (Fin N) (Fin N) ℂ) (g : smGroup) (f : FamilyFields N) :
    (f.act g).massTerm yu yd ye yn = f.massTerm yu yd ye yn := by
  have hA : (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp g.1.1.2
  have hB : (g.1.2 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ * (g.1.2 : Matrix (Fin 3) (Fin 3) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp g.1.2.2
  have hdet : (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ).det * (g.1.2 : Matrix (Fin 3) (Fin 3) ℂ).det = 1 := g.2
  unfold FamilyFields.massTerm
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := mass_pieces hA hB hdet (f.Q i) (f.u j) (f.d j) (f.L i) f.H (f.e j)
  have h1 : weakPair (f.act g).H ((f.act g).Q i *ᵥ (f.act g).u j) = weakPair f.H (f.Q i *ᵥ f.u j) := h.1
  have h2 : star (f.act g).H ⬝ᵥ ((f.act g).Q i *ᵥ (f.act g).d j) = star f.H ⬝ᵥ (f.Q i *ᵥ f.d j) := h.2.1
  have h3 : weakPair (star (f.act g).H) ((f.act g).L i) * (f.act g).e j = weakPair (star f.H) (f.L i) * f.e j :=
    h.2.2.1
  have h4 : (f.act g).L i ⬝ᵥ (f.act g).H = f.L i ⬝ᵥ f.H := h.2.2.2
  have h5 : (f.act g).n j = f.n j := rfl
  rw [h1, h2, h3, h4, h5]

/-- **Any masses and any mixing.** Give the Higgs field the value `(0, v)`, `v ≠ 0`. For every four `N × N` tables
`Mu, Md, Me, Mn` there are couplings for which the mass terms are exactly the ones with these mass tables: `Mu` between
the upper quarks (the first row of `Q`) and `u^c`, `Md` between the lower quarks and `d^c`, `Me` between the charged
leptons (the first place of `L`) and `e^c`, `Mn` between the neutrinos and `ν^c`. With `Mu = diag(m_u)` and
`Md = V diag(m_d)` the quark masses and the quark mixing table (the complex conjugate of `V` in the usual convention)
are any we like, and likewise for the leptons. -/
theorem massTerm_any {N : ℕ} {v : ℂ} (hv : v ≠ 0) (Mu Md Me Mn : Matrix (Fin N) (Fin N) ℂ) :
    ∃ yu yd ye yn : Matrix (Fin N) (Fin N) ℂ, ∀ f : FamilyFields N, f.H = ![0, v] →
      f.massTerm yu yd ye yn = ∑ i, ∑ j, (Mu i j * (f.Q i 0 ⬝ᵥ f.u j) + Md i j * (f.Q i 1 ⬝ᵥ f.d j) +
        Me i j * (f.L i 0 * f.e j) + Mn i j * (f.L i 1 * f.n j)) := by
  have h1 : v⁻¹ * v = 1 := inv_mul_cancel₀ hv
  have h2 : (star v)⁻¹ * star v = 1 := inv_mul_cancel₀ (star_ne_zero.2 hv)
  refine ⟨-(v⁻¹ • Mu), (star v)⁻¹ • Md, -((star v)⁻¹ • Me), v⁻¹ • Mn, fun f hf => ?_⟩
  unfold FamilyFields.massTerm
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e1 : weakPair f.H (f.Q i *ᵥ f.u j) = -(v * (f.Q i 0 ⬝ᵥ f.u j)) := by
    rw [hf]
    change (0 : ℂ) * (f.Q i *ᵥ f.u j) 1 - v * (f.Q i 0 ⬝ᵥ f.u j) = _
    ring
  have e2 : star f.H ⬝ᵥ (f.Q i *ᵥ f.d j) = star v * (f.Q i 1 ⬝ᵥ f.d j) := by
    rw [hf, dotProduct, Fin.sum_univ_two]
    change star (0 : ℂ) * (f.Q i *ᵥ f.d j) 0 + star v * (f.Q i 1 ⬝ᵥ f.d j) = _
    rw [star_zero, zero_mul, zero_add]
  have e3 : weakPair (star f.H) (f.L i) = -(star v * f.L i 0) := by
    rw [hf]
    change star (0 : ℂ) * f.L i 1 - star v * f.L i 0 = _
    rw [star_zero, zero_mul, zero_sub]
  have e4 : f.L i ⬝ᵥ f.H = v * f.L i 1 := by
    rw [hf, dotProduct, Fin.sum_univ_two]
    change f.L i 0 * (0 : ℂ) + f.L i 1 * v = _
    ring
  rw [e1, e2, e3, e4]
  simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (Mu i j * (f.Q i 0 ⬝ᵥ f.u j) + Mn i j * (f.L i 1 * f.n j)) * h1 +
    (Md i j * (f.Q i 1 ⬝ᵥ f.d j) + Me i j * (f.L i 0 * f.e j)) * h2

/-! ### The three strengths -/

/-- The sum of the squared sizes of the entries of a matrix. -/
noncomputable def sizeSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2

/-- The energy of a force field `(P, R)`, a 2×2 and a 3×3 matrix, with three numbers `k₁, k₂, k₃`: `k₁` weighs the
trace of `P` (hypercharge), `k₂` the traceless part of `P` (the weak force) and `k₃` the traceless part of `R` (the
strong force). Up to fixed factors the numbers are the inverse squares of the three couplings. -/
noncomputable def fieldEnergy (k₁ k₂ k₃ : ℝ) (P : Matrix (Fin 2) (Fin 2) ℂ) (R : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  k₁ * ‖P.trace‖ ^ 2 + k₂ * sizeSq (P - (P.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
    k₃ * sizeSq (R - (R.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))

/-- The sum of squared sizes is the trace of `M Mᴴ`. -/
private theorem sizeSq_eq_trace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ((sizeSq M : ℝ) : ℂ) = (M * Mᴴ).trace := by
  unfold sizeSq
  change _ = ∑ i, (M * Mᴴ) i i
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_pow, Matrix.conjTranspose_apply]
  exact (Complex.mul_conj' (M i j)).symm

/-- The sum of squared sizes does not change when a unitary matrix turns the directions. -/
private theorem sizeSq_conj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : Aᴴ * A = 1)
    (M : Matrix (Fin n) (Fin n) ℂ) : sizeSq (A * M * Aᴴ) = sizeSq M := by
  have e : A * M * Aᴴ * (A * M * Aᴴ)ᴴ = A * (M * Mᴴ) * Aᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc A * M * Aᴴ * (A * (Mᴴ * Aᴴ)) = A * M * (Aᴴ * A) * (Mᴴ * Aᴴ) := by simp only [Matrix.mul_assoc]
      _ = A * (M * Mᴴ) * Aᴴ := by rw [hA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h : ((sizeSq (A * M * Aᴴ) : ℝ) : ℂ) = ((sizeSq M : ℝ) : ℂ) := by
    rw [sizeSq_eq_trace, sizeSq_eq_trace, e, Matrix.trace_mul_cycle, hA, Matrix.one_mul]
  exact_mod_cast h

/-- Taking off the average of the diagonal commutes with turning the directions. -/
private theorem traceless_conj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : Aᴴ * A = 1) (hA' : A * Aᴴ = 1) (r : ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    (A * M * Aᴴ).trace = M.trace ∧ A * M * Aᴴ - r • (1 : Matrix (Fin n) (Fin n) ℂ) = A * (M - r • 1) * Aᴴ := by
  constructor
  · rw [Matrix.trace_mul_cycle, hA, Matrix.one_mul]
  · rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hA']

/-- **Any three strengths.** For every three positive numbers `k₁, k₂, k₃` the energy of the force fields of
`S(U(2) × U(3))` with these three numbers does not change under the group, and it is positive for every field that is
not zero. So the group accepts every three positive strengths. -/
theorem strengths_every_three {k₁ k₂ k₃ : ℝ} (h1 : 0 < k₁) (h2 : 0 < k₂) (h3 : 0 < k₃) :
    (∀ (g : smGroup) (P : Matrix (Fin 2) (Fin 2) ℂ) (R : Matrix (Fin 3) (Fin 3) ℂ),
      fieldEnergy k₁ k₂ k₃ ((g.1.1 : Matrix (Fin 2) (Fin 2) ℂ) * P * (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)
        ((g.1.2 : Matrix (Fin 3) (Fin 3) ℂ) * R * (g.1.2 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ) = fieldEnergy k₁ k₂ k₃ P R) ∧
      ∀ (P : Matrix (Fin 2) (Fin 2) ℂ) (R : Matrix (Fin 3) (Fin 3) ℂ), P.trace + R.trace = 0 → (P ≠ 0 ∨ R ≠ 0) →
        0 < fieldEnergy k₁ k₂ k₃ P R := by
  have hnn : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ), 0 ≤ sizeSq M := by
    intro n M
    unfold sizeSq
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg ‖M i j‖
  have hzero : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ), sizeSq M = 0 → M = 0 := by
    intro n M h
    unfold sizeSq at h
    ext i j
    have g1 : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ ∑ j, ‖M i j‖ ^ 2 := fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg ‖M i j‖
    have hi := (Finset.sum_eq_zero_iff_of_nonneg g1).1 h i (Finset.mem_univ i)
    have g2 : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ ‖M i j‖ ^ 2 := fun j _ => sq_nonneg ‖M i j‖
    have hj := (Finset.sum_eq_zero_iff_of_nonneg g2).1 hi j (Finset.mem_univ j)
    rw [Matrix.zero_apply]
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hj)
  constructor
  · intro g P R
    have hA : (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp g.1.1.2
    have hA' : (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ) * (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp g.1.1.2
    have hB : (g.1.2 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ * (g.1.2 : Matrix (Fin 3) (Fin 3) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp g.1.2.2
    have hB' : (g.1.2 : Matrix (Fin 3) (Fin 3) ℂ) * (g.1.2 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp g.1.2.2
    unfold fieldEnergy
    rw [(traceless_conj hA hA' 0 P).1, (traceless_conj hB hB' 0 R).1, (traceless_conj hA hA' _ P).2,
      (traceless_conj hB hB' _ R).2, sizeSq_conj hA, sizeSq_conj hB]
  · intro P R htr hne
    have a1 : 0 ≤ k₁ * ‖P.trace‖ ^ 2 := mul_nonneg h1.le (sq_nonneg _)
    have a2 := mul_nonneg h2.le (hnn (P - (P.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))
    have a3 := mul_nonneg h3.le (hnn (R - (R.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)))
    by_contra hneg
    have hle := not_lt.1 hneg
    unfold fieldEnergy at hle
    have b1 : k₁ * ‖P.trace‖ ^ 2 = 0 := by linarith
    have b2 : k₂ * sizeSq (P - (P.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by linarith
    have b3 : k₃ * sizeSq (R - (R.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 0 := by linarith
    have c1 : P.trace = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 b1).resolve_left h1.ne'))
    have c2 := hzero _ ((mul_eq_zero.1 b2).resolve_left h2.ne')
    have c3 := hzero _ ((mul_eq_zero.1 b3).resolve_left h3.ne')
    have c4 : R.trace = 0 := by rwa [c1, zero_add] at htr
    rw [c1, zero_div, zero_smul, sub_zero] at c2
    rw [c4, zero_div, zero_smul, sub_zero] at c3
    exact hne.elim (fun h => h c2) fun h => h c3

/-! ### What the group leaves open, and which demands cannot settle it -/

/-- **The group and its family leave the number of families, the strengths and the masses open.** For every number
`N ≥ 1` of families, every three positive strengths and every four tables of masses and mixings there is a world with
the forces' group `S(U(2) × U(3))`, `N` ordinary families, cancelled anomalies, no mass without the Higgs field, the
lock of six acting trivially, and one Higgs doublet that gives exactly these masses. The fourth table, `Mn`, is between
the neutrinos and neutral partners `ν^c`. These feel no force and are not among the `15 N` fermions counted here, and
the group would allow them a mass without the Higgs field; for `Mn = 0` they are not needed. So no statement that holds
in all worlds with these properties fixes any of the three, and none asks for a further particle. The matching
statement for other properties is not claimed. -/
theorem group_leaves_open {N : ℕ} (hN : 1 ≤ N) {k₁ k₂ k₃ : ℝ} (h1 : 0 < k₁) (h2 : 0 < k₂) (h3 : 0 < k₃) {v : ℂ}
    (hv : v ≠ 0) (Mu Md Me Mn : Matrix (Fin N) (Fin N) ℂ) :
    ((smFamily.copies N).AnomalyFree ∧ (smFamily.copies N).Chiral ∧ (smFamily.copies N).Nontrivial ∧
      (smFamily.copies N).weyl = 15 * N ∧ (smFamily.copies N).Lock 6) ∧
    (∀ (g : smGroup) (P : Matrix (Fin 2) (Fin 2) ℂ) (R : Matrix (Fin 3) (Fin 3) ℂ),
      fieldEnergy k₁ k₂ k₃ ((g.1.1 : Matrix (Fin 2) (Fin 2) ℂ) * P * (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)
        ((g.1.2 : Matrix (Fin 3) (Fin 3) ℂ) * R * (g.1.2 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ) = fieldEnergy k₁ k₂ k₃ P R) ∧
    (∀ (P : Matrix (Fin 2) (Fin 2) ℂ) (R : Matrix (Fin 3) (Fin 3) ℂ), P.trace + R.trace = 0 → (P ≠ 0 ∨ R ≠ 0) →
      0 < fieldEnergy k₁ k₂ k₃ P R) ∧
    ∃ yu yd ye yn : Matrix (Fin N) (Fin N) ℂ,
      (∀ (g : smGroup) (f : FamilyFields N), (f.act g).massTerm yu yd ye yn = f.massTerm yu yd ye yn) ∧
      ∀ f : FamilyFields N, f.H = ![0, v] →
        f.massTerm yu yd ye yn = ∑ i, ∑ j, (Mu i j * (f.Q i 0 ⬝ᵥ f.u j) + Md i j * (f.Q i 1 ⬝ᵥ f.d j) +
          Me i j * (f.L i 0 * f.e j) + Mn i j * (f.L i 1 * f.n j)) := by
  obtain ⟨yu, yd, ye, yn, h⟩ := massTerm_any hv Mu Md Me Mn
  obtain ⟨s1, s2⟩ := strengths_every_three h1 h2 h3
  exact ⟨families_every_number hN, s1, s2, yu, yd, ye, yn, massTerm_act yu yd ye yn, h⟩

/-- **A demand that survives putting worlds side by side never stops at one number of families.** If a demand on the
matter holds for two contents together whenever it holds for each, and it holds for `N` copies of a content, then it
holds for `2N, 3N, …` copies. Cancelled anomalies and a trivial lock are such demands (`content_stack`). By hand, so is
every anomaly condition of the form "the total vanishes", also one counted modulo a whole number. -/
theorem demand_side_by_side {D : Content → Prop} (hD : ∀ c c' : Content, D c → D c' → D (c.stack c')) {c : Content}
    {N : ℕ} (h : D (c.copies N)) (k : ℕ) : D (c.copies ((k + 1) * N)) := by
  induction k with
  | zero =>
    rw [zero_add, one_mul]
    exact h
  | succ k ih =>
    rw [add_mul, one_mul, content_copies_add]
    exact hD _ _ ih h

/-- **Demands without a cap never single out one number above one.** Take any collection of demands on the number of
families, each of which either survives adding two allowed numbers (as every anomaly condition of the form "the total
over the families vanishes" does) or survives adding one family. Then the numbers that meet all of them are not a single
number `N > 1`: with `N` they also allow `2 N`. Neither are they when every demand survives taking one family away. So a
collection that singles out one number above one must contain a demand that stops the number from above and one that
stops it from below, or demands of other kinds. -/
theorem demands_without_a_cap {ι : Type*} (A : ι → ℕ → Prop) {N : ℕ} (hN : 1 < N)
    (h : (∀ i, (∀ m n, A i m → A i n → A i (m + n)) ∨ ∀ n, A i n → A i (n + 1)) ∨
      ∀ i n, 1 ≤ n → A i (n + 1) → A i n) :
    ¬ ∀ n : ℕ, 1 ≤ n → ((∀ i, A i n) ↔ n = N) := by
  intro hall
  have hA : ∀ i, A i N := (hall N hN.le).2 rfl
  rcases h with h | h
  · have hup : ∀ i, A i (N + N) := by
      intro i
      rcases h i with h' | h'
      · exact h' N N (hA i) (hA i)
      · have hk : ∀ k, A i (N + k) := by
          intro k
          induction k with
          | zero => exact hA i
          | succ k ih => exact h' (N + k) ih
        exact hk N
    have := (hall (N + N) (by omega)).1 hup
    omega
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have := (hall M (by omega)).1 fun i => h i M (by omega) (hA i)
    omega

/-- **What can single out a number.** A balance `n • x = y`, in which one family's share `x` has no multiple zero, holds
for exactly one number `N` precisely when `y = N • x`: the number is the ratio of what the families are weighed against
to one family's share. And a lower and an upper limit can meet, but they can meet at every number. -/
theorem demands_that_count {A : Type*} [AddCommGroup A] {x y : A} (hx : ∀ n : ℕ, n • x = 0 → n = 0) (N : ℕ) :
    ((∀ n : ℕ, n • x = y ↔ n = N) ↔ y = N • x) ∧
      ∃ lower upper : ℕ → Prop, (∀ n, lower n → lower (n + 1)) ∧ (∀ n, upper (n + 1) → upper n) ∧
        ∀ n, (lower n ∧ upper n) ↔ n = N := by
  constructor
  · constructor
    · intro h
      exact ((h N).2 rfl).symm
    · rintro rfl n
      constructor
      · intro h
        rcases le_total N n with hle | hle
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
          rw [add_nsmul] at h
          have := hx k (add_eq_left.1 h)
          omega
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
          rw [add_nsmul] at h
          have := hx k (add_eq_left.1 h.symm)
          omega
      · rintro rfl
        rfl
  · exact ⟨fun n => N ≤ n, fun n => n ≤ N, fun n (h : N ≤ n) => (by omega : N ≤ n + 1),
      fun n (h : n + 1 ≤ N) => (by omega : n ≤ N), fun n => (by omega : (N ≤ n ∧ n ≤ N) ↔ n = N)⟩

end HowFar

/-! ### The smallest light on the grid `E₈`

Take twelve branes that go round exactly once. Apart from loops round all of them, the strings between them form the
grid `E₈` (known, not formalised). It has eight directions, and what is called a string here is one of its `240`
shortest vectors (`gridStrings`). A string feels a light if its product with it is not zero. Now let some of the strings
belong to forces, for example because branes lie in stacks. Take away from a vector of the grid everything that these
forces feel. What is left is a part of a light (`LeftOver`), and its product with itself is called its size here.

If anything is left, its size is at least `1/30`, and only one kind of light reaches this (`smallest_light_iff`). The
strings that do not feel it are those of three stacks with three, two and five branes. Under the forces of the first two
stacks and this light the other strings have the charges of quarks and leptons, with their hypercharges, of one further
kind of field and of their mirror images (`CarriesHypercharge`). The charges of all vectors of the grid are exactly
those that the lock of six allows (`lock_of_the_smallest_light`). What is left of a string is its charge `6Y` times the
smallest vector, so each of the first six multiples of this vector belongs to one kind of field
(`each_field_has_its_multiple`). Seen from the other side: among the lights that are the only one left over, this one is
the longest (`longest_light_iff`), and only eight lengths are possible (`only_light_lengths`).

That `1/30` is the smallest size is known. K. Oguiso and T. Shioda proved it in 1991 for families of curves over the
complex numbers that go round once. There the vectors that are left over are the points of the family, apart from points
of finite order, and the size is the usual one for points of curves. Only the part about the grid is proved here.

This is not the Standard Model. The stack of five has a further force `SU(5)`, which nobody has seen. Quarks and leptons
come in five and in ten copies and not in three. Every field comes with its mirror image, so nothing in this grid keeps
it from being heavy. No strength and no mass follows. The grid, "exactly once" and "smallest" are choices, and the link
was found by looking at a table and not forecast. That the forces of the Standard Model and a family fit into `E₈` is
long known. -/

section SmallestLight

/-- The product of two vectors of the grid `E₈`. A vector is given by eight numbers, one for each of eight strings that
span the grid, and the products of these eight strings are the entries of Mathlib's matrix `CartanMatrix.E 8`. Whole
numbers give the vectors of the grid, fractions the points between them. -/
def gridProduct {R : Type*} [CommRing R] (x y : Fin 8 → R) : R :=
  dotProduct x (((CartanMatrix.E 8).map (Int.cast : ℤ → R)).mulVec y)

/-- The product, written out. -/
private theorem product_eq {R : Type*} [CommRing R] (x y : Fin 8 → R) : gridProduct x y =
    x 0 * (2 * y 0 - y 2) + x 1 * (2 * y 1 - y 3) + x 2 * (2 * y 2 - y 0 - y 3) +
      x 3 * (2 * y 3 - y 1 - y 2 - y 4) + x 4 * (2 * y 4 - y 3 - y 5) + x 5 * (2 * y 5 - y 4 - y 6) +
      x 6 * (2 * y 6 - y 5 - y 7) + x 7 * (2 * y 7 - y 6) := by
  simp [gridProduct, CartanMatrix.E_eight_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- The order of the two vectors makes no difference. -/
private theorem product_comm {R : Type*} [CommRing R] (x y : Fin 8 → R) : gridProduct x y = gridProduct y x := by
  simp only [product_eq]
  ring

/-- The product of two differences. -/
private theorem product_sub {R : Type*} [CommRing R] (x y e f : Fin 8 → R) (a b : R) :
    gridProduct (x - a • e) (y - b • f) =
      gridProduct x y - b * gridProduct x f - a * gridProduct e y + a * b * gridProduct e f := by
  simp only [product_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A factor can be taken out. -/
private theorem product_smul {R : Type*} [CommRing R] (a : R) (x y : Fin 8 → R) :
    gridProduct (a • x) y = a * gridProduct x y := by
  simp only [product_eq, Pi.smul_apply, smul_eq_mul]
  ring

/-- Whole numbers have the same product when they are read as fractions. -/
private theorem product_cast (x y : Fin 8 → ℤ) :
    gridProduct (fun i => (x i : ℚ)) (fun i => (y i : ℚ)) = (gridProduct x y : ℤ) := by
  simp only [product_eq]
  push_cast
  ring

/-- The product of a vector with itself as a sum of squares. -/
private theorem product_self (x : Fin 8 → ℚ) : gridProduct x x =
    2 * (x 0 - x 2 / 2) ^ 2 + 2 * (x 1 - x 3 / 2) ^ 2 + 3 / 2 * (x 2 - 2 / 3 * x 3) ^ 2 +
      5 / 6 * (x 3 - 6 / 5 * x 4) ^ 2 + 4 / 5 * (x 4 - 5 / 4 * x 5) ^ 2 + 3 / 4 * (x 5 - 4 / 3 * x 6) ^ 2 +
      2 / 3 * (x 6 - 3 / 2 * x 7) ^ 2 + 1 / 2 * x 7 ^ 2 := by
  rw [product_eq]
  ring

/-- The product of a vector with itself is never negative. -/
private theorem product_nonneg (x : Fin 8 → ℚ) : 0 ≤ gridProduct x x := by
  rw [product_self]
  positivity

/-- It is zero only for the zero vector. -/
private theorem product_zero {x : Fin 8 → ℚ} (h : gridProduct x x = 0) : x = 0 := by
  rw [product_self] at h
  obtain ⟨h, h7⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 h
  obtain ⟨h, h6⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 h
  obtain ⟨h, h5⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 h
  obtain ⟨h, h4⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 h
  obtain ⟨h, h3⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 h
  obtain ⟨h, h2⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 h
  obtain ⟨h0, h1⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 h
  have k : ∀ {a b : ℚ}, a ≠ 0 → a * b ^ 2 = 0 → b = 0 := fun ha hb =>
    (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 hb).resolve_left ha)
  have e7 := k (by norm_num) h7
  have e6 := k (by norm_num) h6
  have e5 := k (by norm_num) h5
  have e4 := k (by norm_num) h4
  have e3 := k (by norm_num) h3
  have e2 := k (by norm_num) h2
  have e1 := k (by norm_num) h1
  have e0 := k (by norm_num) h0
  funext i
  fin_cases i <;> simp <;> linarith

/-- A vector of the grid that is not zero has at least the product `2` with itself. -/
private theorem product_pos {x : Fin 8 → ℤ} (h : x ≠ 0) : 2 ≤ gridProduct x x := by
  have h1 : gridProduct x x ≠ 0 := by
    intro h2
    have h3 := product_cast x x
    rw [h2, Int.cast_zero] at h3
    have h4 := product_zero h3
    exact h (funext fun i => by simpa using congrFun h4 i)
  have h2 : 0 ≤ gridProduct x x := by
    have := product_nonneg fun i => (x i : ℚ)
    rw [product_cast] at this
    exact_mod_cast this
  have h3 : gridProduct x x = 2 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5 + x 6 * x 6 +
      x 7 * x 7 - x 0 * x 2 - x 1 * x 3 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5 - x 5 * x 6 - x 6 * x 7) := by
    rw [product_eq]
    ring
  omega

/-- The square of a product is at most the product of the two squares. -/
private theorem cauchy (y z : Fin 8 → ℚ) : gridProduct y z ^ 2 ≤ gridProduct y y * gridProduct z z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [product_eq]
  · have h1 : 0 < gridProduct z z := (product_nonneg z).lt_of_ne fun h => hz (product_zero h.symm)
    have h2 := product_nonneg (y - (gridProduct y z / gridProduct z z) • z)
    rw [product_sub, product_comm z y] at h2
    have h3 : gridProduct y y - gridProduct y z / gridProduct z z * gridProduct y z -
        gridProduct y z / gridProduct z z * gridProduct y z +
        gridProduct y z / gridProduct z z * (gridProduct y z / gridProduct z z) * gridProduct z z =
        (gridProduct y y * gridProduct z z - gridProduct y z ^ 2) / gridProduct z z := by
      field_simp
      ring
    rw [h3] at h2
    have h4 := (div_nonneg_iff.1 h2).resolve_right fun h => absurd h.2 (not_le.2 h1)
    linarith [h4.1]

/-- The mirror of the string number `i`: it turns this string into its opposite and keeps every vector that has the
product zero with it. -/
private def mirrorAt (i : Fin 8) (v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  v - gridProduct (Pi.single i 1) v • Pi.single i 1

/-- The eight strings that span the grid have the product `2` with themselves. -/
private theorem single_two (i : Fin 8) : gridProduct (Pi.single i 1 : Fin 8 → ℤ) (Pi.single i 1) = 2 := by
  fin_cases i <;> simp [product_eq]

/-- A mirror keeps all products. -/
private theorem mirror_product (i : Fin 8) (x y : Fin 8 → ℤ) :
    gridProduct (mirrorAt i x) (mirrorAt i y) = gridProduct x y := by
  have h := product_comm x (Pi.single i 1)
  unfold mirrorAt
  rw [product_sub, single_two, h]
  ring

/-- A mirror used twice changes nothing. -/
private theorem mirror_twice (i : Fin 8) (v : Fin 8 → ℤ) : mirrorAt i (mirrorAt i v) = v := by
  have h1 : gridProduct (Pi.single i 1) (mirrorAt i v) = -gridProduct (Pi.single i 1) v := by
    have := product_sub (Pi.single i 1) v (0 : Fin 8 → ℤ) (Pi.single i 1) 0 (gridProduct (Pi.single i 1) v)
    rw [zero_smul, sub_zero, single_two] at this
    unfold mirrorAt
    rw [this]
    ring
  conv_lhs => rw [mirrorAt, h1, mirrorAt]
  simp

/-- A mirror can be moved from one factor of a product to the other. -/
private theorem mirror_flip (i : Fin 8) (x y : Fin 8 → ℤ) :
    gridProduct x (mirrorAt i y) = gridProduct (mirrorAt i x) y := by
  rw [← mirror_product i, mirror_twice]

/-- Eight lights. The light number `i` is felt by the string number `i` of the eight and by none of the other seven. -/
private def lightOf : Fin 8 → Fin 8 → ℤ :=
  ![![4, 5, 7, 10, 8, 6, 4, 2], ![5, 8, 10, 15, 12, 9, 6, 3], ![7, 10, 14, 20, 16, 12, 8, 4],
    ![10, 15, 20, 30, 24, 18, 12, 6], ![8, 12, 16, 24, 20, 15, 10, 5], ![6, 9, 12, 18, 15, 12, 8, 4],
    ![4, 6, 8, 12, 10, 8, 6, 3], ![2, 3, 4, 6, 5, 4, 3, 2]]

/-- Under the light number `i` a vector has its entry number `i` as its charge. -/
private theorem product_light (x : Fin 8 → ℤ) (i : Fin 8) : gridProduct x (lightOf i) = x i := by
  fin_cases i <;> simp [product_eq, lightOf]

/-- The products of the eight lights with themselves. -/
private theorem light_square : ∀ i, gridProduct (lightOf i) (lightOf i) = ![4, 8, 14, 30, 20, 12, 6, 2] i := by
  intro i
  rw [product_light]
  fin_cases i <;> rfl

/-- All entries of the eight lights are at least two. -/
private theorem light_two : ∀ i j, 2 ≤ lightOf i j := by decide

/-- The table of the eight lights is symmetric. -/
private theorem light_symm : ∀ i j, lightOf i j = lightOf j i := by decide

/-- An entry of a vector is at most thirty times the product of the vector with itself. -/
private theorem entry_le (v : Fin 8 → ℤ) (i : Fin 8) : v i ≤ 30 * gridProduct v v := by
  have h1 := cauchy (fun j => (v j : ℚ)) (fun j => (lightOf i j : ℚ))
  rw [product_cast, product_cast, product_cast, product_light, light_square] at h1
  have h2 : (v i) ^ 2 ≤ gridProduct v v * ![4, 8, 14, 30, 20, 12, 6, 2] i := by exact_mod_cast h1
  have h3 : (![4, 8, 14, 30, 20, 12, 6, 2] : Fin 8 → ℤ) i ≤ 30 := by fin_cases i <;> decide
  have h4 : 0 ≤ gridProduct v v := by
    rcases eq_or_ne v 0 with rfl | h
    · simp [product_eq]
    · linarith [product_pos h]
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

/-- What holds for all vectors that have no negative product with the eight strings, and is kept by the eight mirrors,
holds for all vectors. -/
private theorem by_mirrors {P : (Fin 8 → ℤ) → Prop}
    (h1 : ∀ v, (∀ i, 0 ≤ gridProduct (Pi.single i 1) v) → P v) (h2 : ∀ i v, P (mirrorAt i v) → P v)
    (v : Fin 8 → ℤ) : P v := by
  induction h : (240 * gridProduct v v - ∑ i, v i).toNat using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    by_cases h3 : ∀ i, 0 ≤ gridProduct (Pi.single i 1) v
    · exact h1 v h3
    · push Not at h3
      obtain ⟨i, hi⟩ := h3
      refine h2 i v (ih _ ?_ _ rfl)
      have h4 : ∑ j, mirrorAt i v j = ∑ j, v j - gridProduct (Pi.single i 1) v := by
        simp [mirrorAt, Finset.sum_sub_distrib, Pi.single_apply]
      have h5 : ∑ j, mirrorAt i v j ≤ 240 * gridProduct v v := by
        have h6 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => entry_le (mirrorAt i v) j
        rw [mirror_product] at h6
        simp at h6
        linarith
      rw [mirror_product]
      omega

/-- The product, summed over the entries of the first vector. -/
private theorem product_sum (x y : Fin 8 → ℤ) :
    gridProduct x y = ∑ i, x i * gridProduct (Pi.single i 1) y := by
  have h : ∀ i, gridProduct (Pi.single i 1) y = (((CartanMatrix.E 8).map (Int.cast : ℤ → ℤ)).mulVec y) i := fun i => by
    rw [gridProduct, single_one_dotProduct]
  simp only [h]
  rfl

/-- The entries of a vector from its products with the eight strings. -/
private theorem entry_eq (v : Fin 8 → ℤ) (i : Fin 8) : v i = ∑ j, lightOf i j * gridProduct (Pi.single j 1) v := by
  rw [← product_sum, product_comm, product_light]

/-- Only the zero vector has the product zero with all eight strings. -/
private theorem no_product {v : Fin 8 → ℤ} (h : ∀ i, gridProduct (Pi.single i 1) v = 0) : v = 0 := by
  funext i
  rw [entry_eq v i]
  exact Finset.sum_eq_zero fun j _ => by rw [h j, mul_zero]

/-- The entries of a string are all at least zero or all at most zero. -/
private theorem string_sign {r : Fin 8 → ℤ} (h : gridProduct r r = 2) : (∀ i, 0 ≤ r i) ∨ ∀ i, r i ≤ 0 := by
  by_contra h1
  push Not at h1
  obtain ⟨⟨i, hi⟩, j, hj⟩ := h1
  obtain ⟨p, hp⟩ : ∃ p : Fin 8 → ℤ, p = fun i => max (r i) 0 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin 8 → ℤ, q = fun i => max (-r i) 0 := ⟨_, rfl⟩
  have p0 : ∀ i, 0 ≤ p i := fun i => by rw [hp]; exact le_max_right _ _
  have q0 : ∀ i, 0 ≤ q i := fun i => by rw [hq]; exact le_max_right _ _
  have pq : ∀ i, p i * q i = 0 := fun i => by
    rw [hp, hq]
    rcases le_total (r i) 0 with h2 | h2
    · simp [h2]
    · simp [h2]
  have e : r = p - (1 : ℤ) • q := by
    funext i
    simp only [hp, hq, Pi.sub_apply, one_smul]
    omega
  have h2 : p ≠ 0 := fun h3 => by
    have := congrFun h3 j
    simp only [hp, Pi.zero_apply] at this
    omega
  have h3 : q ≠ 0 := fun h3 => by
    have := congrFun h3 i
    simp only [hq, Pi.zero_apply] at this
    omega
  have h4 := product_pos h2
  have h5 := product_pos h3
  have h6 : gridProduct p q ≤ 0 := by
    rw [product_eq]
    have k : ∀ i j, 0 ≤ p i * q j := fun i j => mul_nonneg (p0 i) (q0 j)
    linarith [k 0 2, k 1 3, k 2 0, k 2 3, k 3 1, k 3 2, k 3 4, k 4 3, k 4 5, k 5 4, k 5 6, k 6 5, k 6 7, k 7 6, pq 0,
      pq 1, pq 2, pq 3, pq 4, pq 5, pq 6, pq 7]
  rw [e, product_sub, product_comm q p] at h
  linarith

/-- The `240` strings as numbers. Each of the eight hexadecimal digits of a number, less eight, is one entry of the
string. The order is that of the charges in `CarriesHypercharge`. -/
private def stringCodes : List ℕ := [
  0xabcedcba, 0x66545678, 0x76545678, 0x76645678, 0x99999999, 0x98999999, 0x89999999, 0x88999999, 0x89899999,
  0x88899999, 0xabcedcb9, 0x66545677, 0x76545677, 0x76645677, 0x99999998, 0x98999998, 0x89999998, 0x88999998,
  0x89899998, 0x88899998, 0xabcedca9, 0x66545667, 0x76545667, 0x76645667, 0x99999988, 0x98999988, 0x89999988,
  0x88999988, 0x89899988, 0x88899988, 0xabcedba9, 0x66545567, 0x76545567, 0x76645567, 0x99999888, 0x98999888,
  0x89999888, 0x88999888, 0x89899888, 0x88899888, 0xabcecba9, 0x66544567, 0x76544567, 0x76644567, 0x99998888,
  0x98998888, 0x89998888, 0x88998888, 0x89898888, 0x88898888, 0x77656788, 0x76656788, 0x899aaaa9, 0x999aaaa9,
  0x99aaaaa9, 0x77656778, 0x76656778, 0x899aaa99, 0x999aaa99, 0x99aaaa99, 0x77656777, 0x76656777, 0x899aaa98,
  0x999aaa98, 0x99aaaa98, 0x77656678, 0x76656678, 0x899aa999, 0x999aa999, 0x99aaa999, 0x77656677, 0x76656677,
  0x899aa998, 0x999aa998, 0x99aaa998, 0x77656667, 0x76656667, 0x899aa988, 0x999aa988, 0x99aaa988, 0x77655678,
  0x76655678, 0x899a9999, 0x999a9999, 0x99aa9999, 0x77655677, 0x76655677, 0x899a9998, 0x999a9998, 0x99aa9998,
  0x77655667, 0x76655667, 0x899a9988, 0x999a9988, 0x99aa9988, 0x77655567, 0x76655567, 0x899a9888, 0x999a9888,
  0x99aa9888, 0x9bbdcba9, 0x9abdcba9, 0xabbdcba9, 0xaabdcba9, 0xabcdcba9, 0xaacdcba9, 0x65424567, 0xaabccba9,
  0x9abccba9, 0x9aaccba9, 0x77778888, 0x78778888, 0x87778888, 0x88778888, 0x87878888, 0x88878888, 0x65423567,
  0xaabcbba9, 0x9abcbba9, 0x9aacbba9, 0x77777888, 0x78777888, 0x87777888, 0x88777888, 0x87877888, 0x88877888,
  0x65423467, 0xaabcbaa9, 0x9abcbaa9, 0x9aacbaa9, 0x77777788, 0x78777788, 0x87777788, 0x88777788, 0x87877788,
  0x88877788, 0x65423457, 0xaabcba99, 0x9abcba99, 0x9aacba99, 0x77777778, 0x78777778, 0x87777778, 0x88777778,
  0x87877778, 0x88877778, 0x65423456, 0xaabcba98, 0x9abcba98, 0x9aacba98, 0x77777777, 0x78777777, 0x87777777,
  0x88777777, 0x87877777, 0x88877777, 0x99abbba9, 0x9aabbba9, 0x87767888, 0x77767888, 0x77667888, 0x99abbaa9,
  0x9aabbaa9, 0x87767788, 0x77767788, 0x77667788, 0x99abba99, 0x9aabba99, 0x87767778, 0x77767778, 0x77667778,
  0x99abba98, 0x9aabba98, 0x87767777, 0x77767777, 0x77667777, 0x99abaaa9, 0x9aabaaa9, 0x87766788, 0x77766788,
  0x77666788, 0x99abaa99, 0x9aabaa99, 0x87766778, 0x77766778, 0x77666778, 0x99abaa98, 0x9aabaa98, 0x87766777,
  0x77766777, 0x77666777, 0x99aba999, 0x9aaba999, 0x87766678, 0x77766678, 0x77666678, 0x99aba998, 0x9aaba998,
  0x87766677, 0x77766677, 0x77666677, 0x99aba988, 0x9aaba988, 0x87766667, 0x77766667, 0x77666667, 0x75534567,
  0x76534567, 0x65534567, 0x66534567, 0x65434567, 0x66434567, 0x98888888, 0x88988888, 0x98988888, 0x89888888,
  0x78888888, 0x88788888, 0x78788888, 0x87888888, 0x88889999, 0x88889998, 0x88889988, 0x88889888, 0x88888999,
  0x88888998, 0x88888988, 0x88888899, 0x88888898, 0x88888889, 0x88888887, 0x88888878, 0x88888877, 0x88888788,
  0x88888778, 0x88888777, 0x88887888, 0x88887788, 0x88887778, 0x88887777]

/-- One of the eight hexadecimal digits of a number. -/
private def digit (k j : ℕ) : ℕ := k / 16 ^ (7 - j) % 16

/-- The string of a number of the list. -/
private def decode (k : ℕ) : Fin 8 → ℤ := fun j => (digit k j : ℤ) - 8

/-- The digit that a mirror changes, after the mirror. -/
private def mirrorDigit (k : ℕ) : ℕ → ℕ
  | 0 => digit k 2 + 8 - digit k 0
  | 1 => digit k 3 + 8 - digit k 1
  | 2 => digit k 0 + digit k 3 - digit k 2
  | 3 => digit k 1 + digit k 2 + digit k 4 - 8 - digit k 3
  | 4 => digit k 3 + digit k 5 - digit k 4
  | 5 => digit k 4 + digit k 6 - digit k 5
  | 6 => digit k 5 + digit k 7 - digit k 6
  | _ => digit k 6 + 8 - digit k 7

/-- The number of a string after a mirror. -/
private def mirrorCode (i k : ℕ) : ℕ := k + mirrorDigit k i * 16 ^ (7 - i) - digit k i * 16 ^ (7 - i)

/-- No string is listed twice. -/
private theorem codes_nodup : (stringCodes.map decode).Nodup := by
  refine List.Nodup.map_on (fun x hx y hy h => ?_) (by decide +kernel)
  have small : ∀ k ∈ stringCodes, k < 2 ^ 32 := by decide +kernel
  have hx := small x hx
  have hy := small y hy
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  have h6 := congrFun h 6
  have h7 := congrFun h 7
  simp [decode, digit] at h0 h1 h2 h3 h4 h5 h6 h7
  omega

/-- The mirrors lead from the list to the list. -/
private theorem codes_closed : ∀ k ∈ stringCodes, ∀ i : Fin 8, mirrorCode i k ∈ stringCodes := by
  decide +kernel

/-- A mirror changes only one digit. -/
private theorem codes_mirror : ∀ k ∈ stringCodes, ∀ i j : Fin 8, digit (mirrorCode i k) j =
    if j = i then mirrorDigit k i else digit k j := by
  decide +kernel

/-- In `mirrorDigit` nothing is cut off at zero. -/
private theorem codes_bound : ∀ k ∈ stringCodes, digit k 0 ≤ digit k 2 + 8 ∧ digit k 1 ≤ digit k 3 + 8 ∧
    digit k 2 ≤ digit k 0 + digit k 3 ∧ digit k 3 + 8 ≤ digit k 1 + digit k 2 + digit k 4 ∧
    digit k 4 ≤ digit k 3 + digit k 5 ∧ digit k 5 ≤ digit k 4 + digit k 6 ∧ digit k 6 ≤ digit k 5 + digit k 7 ∧
    digit k 7 ≤ digit k 6 + 8 := by
  decide +kernel

/-- Every string of the list has the product `2` with itself, written for the digits. -/
private theorem codes_square : ∀ k ∈ stringCodes,
    digit k 0 * digit k 0 + digit k 1 * digit k 1 + digit k 2 * digit k 2 + digit k 3 * digit k 3 +
      digit k 4 * digit k 4 + digit k 5 * digit k 5 + digit k 6 * digit k 6 + digit k 7 * digit k 7 +
      8 * digit k 3 + 63 =
    digit k 0 * digit k 2 + digit k 1 * digit k 3 + digit k 2 * digit k 3 + digit k 3 * digit k 4 +
      digit k 4 * digit k 5 + digit k 5 * digit k 6 + digit k 6 * digit k 7 + 8 * digit k 0 + 8 * digit k 1 +
      8 * digit k 7 := by
  decide +kernel

/-- The strings of the grid `E₈`: its `240` vectors with the product `2` with themselves (`mem_gridStrings`). No other
vector but zero is as short. -/
def gridStrings : Finset (Fin 8 → ℤ) := ⟨stringCodes.map decode, codes_nodup⟩

/-- The strings are the vectors whose numbers are in the list. -/
private theorem mem_list (r : Fin 8 → ℤ) : r ∈ gridStrings ↔ ∃ k ∈ stringCodes, decode k = r := by
  change r ∈ stringCodes.map decode ↔ _
  exact List.mem_map

/-- The products with the eight strings, written out. -/
private theorem single_product (i : Fin 8) (r : Fin 8 → ℤ) : gridProduct (Pi.single i 1) r =
    ![2 * r 0 - r 2, 2 * r 1 - r 3, 2 * r 2 - r 0 - r 3, 2 * r 3 - r 1 - r 2 - r 4, 2 * r 4 - r 3 - r 5,
      2 * r 5 - r 4 - r 6, 2 * r 6 - r 5 - r 7, 2 * r 7 - r 6] i := by
  fin_cases i <;> simp [product_eq]

/-- The mirror of a string of the list. -/
private theorem mirror_decode {k : ℕ} (hk : k ∈ stringCodes) (i : Fin 8) :
    mirrorAt i (decode k) = decode (mirrorCode i k) := by
  funext j
  have h := codes_mirror k hk i j
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := codes_bound k hk
  rw [mirrorAt, single_product]
  simp only [decode, h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with hj
  · subst hj
    fin_cases j <;> simp [mirrorDigit] <;> omega
  · simp

/-- A vector that has the product `2` with itself and no negative product with the eight strings is one of the eight
lights. -/
private theorem first_light {v : Fin 8 → ℤ} (hv : ∀ i, 0 ≤ gridProduct (Pi.single i 1) v) (h : gridProduct v v = 2) :
    ∃ i, v = lightOf i := by
  obtain ⟨c, hc⟩ : ∃ c : Fin 8 → ℤ, ∀ i, gridProduct (Pi.single i 1) v = c i := ⟨_, fun _ => rfl⟩
  have e : ∀ i, v i = ∑ j, lightOf i j * c j := fun i => by
    rw [entry_eq v i]
    exact Finset.sum_congr rfl fun j _ => by rw [hc]
  have c0 : ∀ i, 0 ≤ c i := fun i => by rw [← hc]; exact hv i
  have h1 : ∀ i, 2 * ∑ j, c j ≤ v i := fun i => by
    rw [e i, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (light_two i j) (c0 j)
  have h2 : 2 * (∑ j, c j) ^ 2 ≤ 2 := by
    calc 2 * (∑ j, c j) ^ 2 = ∑ i, (2 * ∑ j, c j) * c i := by rw [← Finset.mul_sum]; ring
      _ ≤ ∑ i, v i * c i := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h1 i) (c0 i)
      _ = 2 := by
        rw [← h, product_sum v v]
        exact Finset.sum_congr rfl fun j _ => by rw [hc]
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra h4
    push Not at h4
    have h5 := no_product fun i => (hc i).trans (h4 i)
    rw [h5] at h
    simp [product_eq] at h
  have h5 : c i + ∑ j ∈ Finset.univ.erase i, c j = ∑ j, c j := Finset.add_sum_erase _ _ (Finset.mem_univ i)
  have h6 : 0 ≤ ∑ j ∈ Finset.univ.erase i, c j := Finset.sum_nonneg fun j _ => c0 j
  have h7 : 1 ≤ c i := by have := c0 i; omega
  have h8 : ∑ j, c j ≤ 1 := by nlinarith
  have h9 : ∀ j, j ≠ i → c j = 0 := fun j hj => by
    have h10 := Finset.single_le_sum (fun j _ => c0 j) (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
    have h11 := c0 j
    omega
  have h10 : c i = 1 := by omega
  refine ⟨i, funext fun k => ?_⟩
  rw [e k, Finset.sum_eq_single i (fun j _ hj => by rw [h9 j hj, mul_zero]) fun h => absurd (Finset.mem_univ i) h, h10,
    mul_one, light_symm]

/-- A vector of the grid is one of the strings exactly if its product with itself is `2`. -/
theorem mem_gridStrings (r : Fin 8 → ℤ) : r ∈ gridStrings ↔ gridProduct r r = 2 := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := (mem_list r).1 h
    have h1 := codes_square k hk
    zify at h1
    rw [product_eq]
    simp only [decode, Fin.val_zero]
    norm_num
    linear_combination 2 * h1
  · refine by_mirrors (P := fun r => gridProduct r r = 2 → r ∈ gridStrings) (fun v hv h => ?_) (fun i v h1 h => ?_) r
    · obtain ⟨i, rfl⟩ := first_light hv h
      rw [light_square] at h
      have h1 : i = 7 := by
        revert h
        revert i
        decide
      subst h1
      exact (mem_list _).2 ⟨0xabcedcba, by decide, by decide⟩
    · obtain ⟨k, hk, h3⟩ := (mem_list _).1 (h1 (by rw [mirror_product]; exact h))
      refine (mem_list v).2 ⟨_, codes_closed k hk i, ?_⟩
      rw [← mirror_decode hk, h3, mirror_twice]

/-- `y` is what is left of the vector `x` of the grid when everything is taken away that the forces of the strings in
`T` feel. No string of `T` feels `y`, and the rest `x - y` is made up of strings of `T`, each taken any whole or broken
number of times. For every `x` there is exactly one such `y` (textbook). -/
def LeftOver (T : Finset (Fin 8 → ℤ)) (x : Fin 8 → ℤ) (y : Fin 8 → ℚ) : Prop :=
  (∀ r ∈ T, gridProduct (fun i => (r i : ℚ)) y = 0) ∧
    (fun i => (x i : ℚ) - y i) ∈ Submodule.span ℚ ((fun (r : Fin 8 → ℤ) i => (r i : ℚ)) '' (T : Set (Fin 8 → ℤ)))

/-- The light `v` is the only one that is left over beside the forces of the strings that do not feel it: every light
that none of these strings feels is a whole multiple of `v`. The charge of a string `r` under `v` is `gridProduct r v`.
-/
def OnlyLight (v : Fin 8 → ℤ) : Prop :=
  v ≠ 0 ∧ ∀ w : Fin 8 → ℤ, (∀ r ∈ gridStrings, gridProduct r v = 0 → gridProduct r w = 0) → ∃ k : ℤ, w = k • v

/-- The charges of five copies of a family of quarks and leptons, of five further copies of its down-type antiquark and
its lepton doublet, and of one field `(3̄, 2)` with `6Y = 5`, which is neither a quark nor a lepton. As in
`Content.weights`, the first two numbers belong to the strong force, the third to the weak force, and the last one is
`6Y`. -/
def matterCharges : Multiset (ℤ × ℤ × ℤ × ℤ) :=
  5 • (smFamily.weights : Multiset (ℤ × ℤ × ℤ × ℤ)) +
    5 • ((⟨[], [-3], [], [2], [], []⟩ : Content).weights : Multiset (ℤ × ℤ × ℤ × ℤ)) +
    ((⟨[], [], [], [], [], [5]⟩ : Content).weights : Multiset (ℤ × ℤ × ℤ × ℤ))

/-- The charges of the strings that do not feel the light: the six of a stack of three branes, the two of a stack of
two, and twenty that feel neither of these stacks. -/
def carrierCharges : Multiset (ℤ × ℤ × ℤ × ℤ) :=
  {(2, -1, 0, 0), (-1, 2, 0, 0), (1, 1, 0, 0), (-2, 1, 0, 0), (1, -2, 0, 0), (-1, -1, 0, 0), (0, 0, 2, 0),
    (0, 0, -2, 0)} + Multiset.replicate 20 (0, 0, 0, 0)

/-- The products of the strings between neighbouring branes in stacks of three, two and five branes. A string has the
product `2` with itself, `-1` with the next one in its stack, and `0` with all others. -/
def threeStacks : Fin 7 → Fin 7 → ℤ :=
  ![![2, -1, 0, 0, 0, 0, 0], ![-1, 2, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0], ![0, 0, 0, 2, -1, 0, 0],
    ![0, 0, 0, -1, 2, -1, 0], ![0, 0, 0, 0, -1, 2, -1], ![0, 0, 0, 0, 0, -1, 2]]

/-- The light `v` leaves stacks of three, two and five branes, and under it the strings have the hypercharges of quarks
and leptons and of one further kind of field. The strings between neighbouring branes are `s 0` and `s 1` in the stack
of three, `s 2` in the stack of two and `s 3` to `s 6` in the stack of five. None of them feels `v`. Under the forces of
the stacks of three and of two and under `v`, which plays the part of `6Y`, the `240` strings have exactly the charges
`matterCharges`, their opposites and `carrierCharges`. So `28` strings do not feel `v`. That is as many as the three
stacks have, `6 + 2 + 20`, so there are no others. -/
def CarriesHypercharge (v : Fin 8 → ℤ) : Prop :=
  ∃ s : Fin 7 → Fin 8 → ℤ,
    (∀ i j, gridProduct (s i) (s j) = threeStacks i j) ∧
    (∀ i, gridProduct (s i) v = 0) ∧
    gridStrings.val.map (fun r => (gridProduct r (s 0), gridProduct r (s 1), gridProduct r (s 2), gridProduct r v)) =
      matterCharges + matterCharges.map (fun x => -x) + carrierCharges

/-- A mirror only puts the strings in another order. -/
private theorem strings_mirror (i : Fin 8) : gridStrings.val.map (mirrorAt i) = gridStrings.val := by
  have h : gridStrings.map ⟨mirrorAt i, Function.Involutive.injective (mirror_twice i)⟩ = gridStrings := by
    ext r
    rw [Finset.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [mem_gridStrings] at ha ⊢
      change gridProduct (mirrorAt i a) (mirrorAt i a) = 2
      rw [mirror_product, ha]
    · intro h
      refine ⟨mirrorAt i r, ?_, mirror_twice i r⟩
      rw [mem_gridStrings] at h ⊢
      rw [mirror_product, h]
  exact congrArg Finset.val h

/-- The mirror image of a light with hypercharges is one, too. -/
private theorem hypercharge_mirror (i : Fin 8) {v : Fin 8 → ℤ} (h : CarriesHypercharge v) :
    CarriesHypercharge (mirrorAt i v) := by
  obtain ⟨s, h1, h2, h3⟩ := h
  refine ⟨fun j => mirrorAt i (s j), fun j k => by rw [mirror_product]; exact h1 j k, fun j => by
    rw [mirror_product]; exact h2 j, ?_⟩
  rw [← h3]
  conv_rhs => rw [← strings_mirror i, Multiset.map_map]
  refine Multiset.map_congr rfl fun r _ => ?_
  simp only [Function.comp, mirror_flip]

/-- The longest of the eight lights is one with hypercharges. -/
private theorem hypercharge_light : CarriesHypercharge (lightOf 3) := by
  refine ⟨![Pi.single 0 1, Pi.single 2 1, Pi.single 1 1, Pi.single 4 1, Pi.single 5 1, Pi.single 6 1, Pi.single 7 1],
    ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · have h : gridStrings.val.map (fun r => (gridProduct r (Pi.single 0 1), gridProduct r (Pi.single 2 1),
        gridProduct r (Pi.single 1 1), gridProduct r (lightOf 3))) =
        (stringCodes.map fun k => ((2 * digit k 0 - digit k 2 - 8 : ℤ), (2 * digit k 2 - digit k 0 - digit k 3 : ℤ),
          (2 * digit k 1 - digit k 3 - 8 : ℤ), (digit k 3 - 8 : ℤ)) : Multiset (ℤ × ℤ × ℤ × ℤ)) := by
      change (↑(stringCodes.map decode) : Multiset (Fin 8 → ℤ)).map _ = _
      rw [Multiset.map_coe, List.map_map]
      refine congrArg _ (List.map_congr_left fun k _ => ?_)
      have p : ∀ i, gridProduct (decode k) (Pi.single i 1) = _ := fun i => (product_comm _ _).trans (single_product i _)
      rw [Function.comp_apply, p 0, p 2, p 1, product_light]
      refine Prod.ext_iff.2 ⟨?_, Prod.ext_iff.2 ⟨?_, Prod.ext_iff.2 ⟨?_, rfl⟩⟩⟩
      · change 2 * ((digit k 0 : ℤ) - 8) - ((digit k 2 : ℤ) - 8) = _
        ring
      · change 2 * ((digit k 2 : ℤ) - 8) - ((digit k 0 : ℤ) - 8) - ((digit k 3 : ℤ) - 8) = _
        ring
      · change 2 * ((digit k 1 : ℤ) - 8) - ((digit k 3 : ℤ) - 8) = _
        ring
    refine h.trans ?_
    decide +kernel

/-- For every vector `u` that is not zero there is a light which has a positive product with `u` and which only strings
feel that feel `u`. It is a mirror image of one of the eight lights. -/
private theorem light_between {u : Fin 8 → ℤ} (hu : u ≠ 0) : ∃ v : Fin 8 → ℤ,
    (∀ r, gridProduct r r = 2 → gridProduct r u = 0 → gridProduct r v = 0) ∧ 0 < gridProduct u v ∧
      (∃ r, gridProduct r v = 1) ∧ (∃ i, gridProduct v v = ![4, 8, 14, 30, 20, 12, 6, 2] i) ∧
      (gridProduct v v = 30 → CarriesHypercharge v) := by
  revert hu
  refine by_mirrors (P := fun u => u ≠ 0 → ∃ v : Fin 8 → ℤ,
    (∀ r, gridProduct r r = 2 → gridProduct r u = 0 → gridProduct r v = 0) ∧ 0 < gridProduct u v ∧
      (∃ r, gridProduct r v = 1) ∧ (∃ i, gridProduct v v = ![4, 8, 14, 30, 20, 12, 6, 2] i) ∧
      (gridProduct v v = 30 → CarriesHypercharge v)) (fun u hc hu => ?_) (fun i u h hu => ?_) u
  · obtain ⟨i, hi⟩ : ∃ i, gridProduct (Pi.single i 1) u ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (no_product h)
    refine ⟨lightOf i, fun r hr h => ?_, ?_, ⟨Pi.single i 1, ?_⟩, ⟨i, light_square i⟩, fun h => ?_⟩
    · rw [product_light]
      rw [product_sum] at h
      have h1 : ∀ j, r j * gridProduct (Pi.single j 1) u = 0 := by
        rcases string_sign hr with h1 | h1
        · exact fun j => (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (h1 j) (hc j)).1 h j
            (Finset.mem_univ j)
        · exact fun j => (Finset.sum_eq_zero_iff_of_nonpos fun j _ =>
            mul_nonpos_of_nonpos_of_nonneg (h1 j) (hc j)).1 h j (Finset.mem_univ j)
      exact (mul_eq_zero.1 (h1 i)).resolve_right hi
    · rw [product_light, entry_eq u i]
      have pos : ∀ j, 0 < lightOf i j := fun j => by have := light_two i j; omega
      exact Finset.sum_pos' (fun j _ => mul_nonneg (pos j).le (hc j))
        ⟨i, Finset.mem_univ i, mul_pos (pos i) ((hc i).lt_of_ne' hi)⟩
    · rw [product_light, Pi.single_eq_same]
    · have h1 : i = 3 := by
        rw [light_square] at h
        exact (by decide : ∀ i : Fin 8, (![4, 8, 14, 30, 20, 12, 6, 2] : Fin 8 → ℤ) i = 30 → i = 3) i h
      subst h1
      exact hypercharge_light
  · obtain ⟨v, h1, h2, ⟨r, h3⟩, ⟨j, h4⟩, h5⟩ := h fun h0 => hu (by
      rw [← mirror_twice i u, h0]
      simp [mirrorAt, product_eq])
    refine ⟨mirrorAt i v, fun r hr h => ?_, ?_, ⟨mirrorAt i r, ?_⟩, ⟨j, ?_⟩, fun h => ?_⟩
    · rw [mirror_flip]
      exact h1 _ (by rw [mirror_product]; exact hr) (by rw [mirror_product]; exact h)
    · rw [mirror_flip]
      exact h2
    · rw [mirror_product]
      exact h3
    · rw [mirror_product]
      exact h4
    · rw [mirror_product] at h
      exact hypercharge_mirror i (h5 h)

/-- The sums of the products of two entries over all strings. -/
private theorem strings_pair : ∀ i j : Fin 8, ∑ r ∈ gridStrings, r i * r j = 60 * lightOf i j := by decide +kernel

/-- A light with hypercharges has the product `30` with itself. -/
private theorem hypercharge_square {v : Fin 8 → ℤ} (h : CarriesHypercharge v) : gridProduct v v = 30 := by
  obtain ⟨s, -, -, h3⟩ := h
  have h1 : ∑ r ∈ gridStrings, gridProduct r v ^ 2 = 60 * gridProduct v v := by
    obtain ⟨c, hc⟩ : ∃ c : Fin 8 → ℤ, ∀ i, gridProduct (Pi.single i 1) v = c i := ⟨_, fun _ => rfl⟩
    calc ∑ r ∈ gridStrings, gridProduct r v ^ 2
        = ∑ r ∈ gridStrings, ∑ i, ∑ j, r i * r j * (c i * c j) := Finset.sum_congr rfl fun r _ => by
          rw [product_sum r v, sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hc, hc]
          ring
      _ = ∑ i, ∑ j, (∑ r ∈ gridStrings, r i * r j) * (c i * c j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ = 60 * gridProduct v v := by
          rw [product_sum v v, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [entry_eq v i, hc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [strings_pair, hc]
          ring
  have h2 : ∑ r ∈ gridStrings, gridProduct r v ^ 2 = 1800 := by
    have h4 := congrArg (fun m : Multiset (ℤ × ℤ × ℤ × ℤ) => (m.map fun x => x.2.2.2 ^ 2).sum) h3
    simp only [Multiset.map_map, Function.comp] at h4
    refine h4.trans ?_
    decide +kernel
  omega

/-- Fractions have a common denominator. -/
private theorem cleared (y : Fin 8 → ℚ) : ∃ N : ℚ, 0 < N ∧ ∃ u : Fin 8 → ℤ, (fun i => (u i : ℚ)) = N • y := by
  refine ⟨((∏ i, (y i).den : ℕ) : ℚ), by exact_mod_cast Finset.prod_pos fun i _ => (y i).den_pos,
    fun i => (y i).num * ∏ j ∈ Finset.univ.erase i, ((y j).den : ℤ), funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_prod_erase Finset.univ (fun j => (y j).den) (Finset.mem_univ i)]
  push_cast
  rw [← Rat.mul_den_eq_num (y i)]
  ring

/-- Beside every vector that is left over there is a light under which it has a whole charge above zero. -/
private theorem light_found {T : Finset (Fin 8 → ℤ)} (hT : T ⊆ gridStrings) {x : Fin 8 → ℤ} {y : Fin 8 → ℚ}
    (h : LeftOver T x y) (hy : y ≠ 0) : ∃ v : Fin 8 → ℤ, ∃ m : ℤ, 1 ≤ m ∧ gridProduct y (fun i => (v i : ℚ)) = m ∧
      gridProduct v v ≤ 30 ∧ (gridProduct v v = 30 → CarriesHypercharge v) := by
  obtain ⟨N, hN, u, hu⟩ := cleared y
  have hu0 : u ≠ 0 := by
    rintro rfl
    refine hy (funext fun i => ?_)
    have h1 := congrFun hu i
    simp only [Pi.zero_apply, Int.cast_zero, Pi.smul_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hN.ne'
  obtain ⟨v, h1, h2, -, ⟨j, h4⟩, h5⟩ := light_between hu0
  have h6 : gridProduct (fun i => (x i : ℚ) - y i) (fun i => (v i : ℚ)) = 0 := by
    refine Submodule.span_induction (p := fun z _ => gridProduct z (fun i => (v i : ℚ)) = 0) ?_ ?_ ?_ ?_ h.2
    · rintro _ ⟨r, hr, rfl⟩
      have h7 : gridProduct (fun i => (u i : ℚ)) (fun i => (r i : ℚ)) = 0 := by
        rw [hu, product_smul, product_comm, h.1 r hr, mul_zero]
      rw [product_cast, Int.cast_eq_zero, product_comm] at h7
      change gridProduct (fun i => (r i : ℚ)) _ = 0
      rw [product_cast, h1 r ((mem_gridStrings r).1 (hT hr)) h7, Int.cast_zero]
    · simp [product_eq]
    · intro a b _ _ ha hb
      have h7 : gridProduct (a + b) (fun i => (v i : ℚ)) = gridProduct a (fun i => (v i : ℚ)) +
          gridProduct b (fun i => (v i : ℚ)) := by
        simp only [product_eq, Pi.add_apply]
        ring
      rw [h7, ha, hb, add_zero]
    · intro a b _ hb
      rw [product_smul, hb, mul_zero]
  have h7 : gridProduct y (fun i => (v i : ℚ)) = (gridProduct x v : ℤ) := by
    have h8 : gridProduct (fun i => (x i : ℚ) - y i) (fun i => (v i : ℚ)) =
        gridProduct (fun i => (x i : ℚ)) (fun i => (v i : ℚ)) - gridProduct y (fun i => (v i : ℚ)) := by
      simp only [product_eq]
      ring
    rw [h8, product_cast] at h6
    linarith
  refine ⟨v, gridProduct x v, ?_, h7, ?_, h5⟩
  · have h9 : (0 : ℚ) < (gridProduct u v : ℤ) := by exact_mod_cast h2
    rw [← product_cast, hu, product_smul, h7] at h9
    have h10 : 0 < gridProduct x v := by exact_mod_cast (mul_pos_iff_of_pos_left hN).1 h9
    omega
  · rw [h4]
    exact (by decide : ∀ i : Fin 8, (![4, 8, 14, 30, 20, 12, 6, 2] : Fin 8 → ℤ) i ≤ 30) j

/-- The product with a fixed vector, as a linear map. -/
private def productWith (y : Fin 8 → ℚ) : (Fin 8 → ℚ) →ₗ[ℚ] ℚ where
  toFun x := gridProduct x y
  map_add' a b := by
    simp only [product_eq, Pi.add_apply]
    ring
  map_smul' a b := by
    rw [product_smul]
    rfl

/-- The same for whole numbers: the square of a product is at most the product of the two squares. -/
private theorem cauchy_whole (x y : Fin 8 → ℤ) : gridProduct x y ^ 2 ≤ gridProduct x x * gridProduct y y := by
  have h := cauchy (fun i => (x i : ℚ)) (fun i => (y i : ℚ))
  rw [product_cast, product_cast, product_cast] at h
  exact_mod_cast h

/-- Two lights are equal if both have at most the product `30` with themselves, one of them exactly, and if they have
the product `30` with each other. -/
private theorem same_light {v w : Fin 8 → ℤ} (hv : gridProduct v v = 30) (hw : gridProduct w w ≤ 30)
    (h : gridProduct v w = 30) : v = w := by
  by_contra h1
  have h2 := product_pos (sub_ne_zero.2 h1)
  have h3 := product_sub v v w w 1 1
  rw [one_smul, hv, h, product_comm w v, h] at h3
  omega

/-- Let `v` have the product `30` with itself. Take a set of strings, and let `v` have only whole multiples of `30` as
products with the lights that none of these strings feels. Then those of these lights that have a positive product with
`v` are whole multiples of `v`. -/
private theorem only_multiples (u : Fin 8 → ℤ) : ∀ (T : Set (Fin 8 → ℤ)) (v x : Fin 8 → ℤ),
    (∀ r ∈ T, gridProduct r r = 2) → (∀ r ∈ T, gridProduct r u = 0) → gridProduct v v = 30 →
      (∀ z, (∀ r ∈ T, gridProduct r z = 0) → gridProduct v z = 30 * gridProduct x z) → 0 < gridProduct u v →
        ∃ k : ℤ, u = k • v := by
  refine by_mirrors (P := fun u => ∀ (T : Set (Fin 8 → ℤ)) (v x : Fin 8 → ℤ),
    (∀ r ∈ T, gridProduct r r = 2) → (∀ r ∈ T, gridProduct r u = 0) → gridProduct v v = 30 →
      (∀ z, (∀ r ∈ T, gridProduct r z = 0) → gridProduct v z = 30 * gridProduct x z) → 0 < gridProduct u v →
        ∃ k : ℤ, u = k • v) (fun u hc T v x h1 h2 h3 h4 h5 => ?_) (fun i u ih T v x h1 h2 h3 h4 h5 => ?_) u
  · have deaf : ∀ i, gridProduct (Pi.single i 1) u ≠ 0 → ∀ r ∈ T, gridProduct r (lightOf i) = 0 := fun i hi r hr => by
      rw [product_light]
      have h := h2 r hr
      rw [product_sum] at h
      have h1 : ∀ j, r j * gridProduct (Pi.single j 1) u = 0 := by
        rcases string_sign (h1 r hr) with h1 | h1
        · exact fun j => (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (h1 j) (hc j)).1 h j
            (Finset.mem_univ j)
        · exact fun j => (Finset.sum_eq_zero_iff_of_nonpos fun j _ =>
            mul_nonpos_of_nonpos_of_nonneg (h1 j) (hc j)).1 h j (Finset.mem_univ j)
      exact (mul_eq_zero.1 (h1 i)).resolve_right hi
    have small : ∀ i, gridProduct (lightOf i) (lightOf i) ≤ 30 := fun i => by
      rw [light_square]
      exact (by decide : ∀ i : Fin 8, (![4, 8, 14, 30, 20, 12, 6, 2] : Fin 8 → ℤ) i ≤ 30) i
    have equal : ∀ i, gridProduct (Pi.single i 1) u ≠ 0 → 0 < gridProduct v (lightOf i) → v = lightOf i :=
      fun i hi hp => by
        have h6 := h4 _ (deaf i hi)
        have h7 := cauchy_whole v (lightOf i)
        rw [h3] at h7
        refine same_light h3 (small i) ?_
        have h8 := small i
        have h9 : gridProduct v (lightOf i) ^ 2 ≤ 900 := by linarith
        rw [h6] at h9 hp ⊢
        have h10 : 0 < gridProduct x (lightOf i) := by omega
        nlinarith
    rw [product_comm, product_sum] at h5
    obtain ⟨i, hi⟩ : ∃ i, 0 < v i * gridProduct (Pi.single i 1) u := by
      by_contra h
      push Not at h
      exact absurd (Finset.sum_nonpos fun i _ => h i) (not_le.2 h5)
    have h6 : 0 < v i := by
      by_contra h
      exact absurd (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (hc i)) (not_le.2 hi)
    have h7 : gridProduct (Pi.single i 1) u ≠ 0 := fun h => by rw [h, mul_zero] at hi; exact lt_irrefl _ hi
    have h8 : v = lightOf i := equal i h7 (by rw [product_light]; exact h6)
    have h9 : ∀ j, j ≠ i → gridProduct (Pi.single j 1) u = 0 := fun j hj => by
      by_contra h
      have h10 := equal j h (by rw [product_light, h8]; have := light_two i j; omega)
      exact hj ((by decide : ∀ i j : Fin 8, lightOf i = lightOf j → j = i) i j (h8 ▸ h10))
    refine ⟨gridProduct (Pi.single i 1) u, funext fun j => ?_⟩
    rw [entry_eq u j, Finset.sum_eq_single i (fun k _ hk => by rw [h9 k hk, mul_zero])
      fun h => absurd (Finset.mem_univ i) h, h8, Pi.smul_apply, smul_eq_mul, light_symm j i, mul_comm]
  · obtain ⟨k, hk⟩ := ih (mirrorAt i ⁻¹' T) (mirrorAt i v) (mirrorAt i x) (fun r hr => by
        rw [← mirror_product i]; exact h1 _ hr) (fun r hr => by rw [mirror_flip]; exact h2 _ hr)
      (by rw [mirror_product]; exact h3) (fun z hz => by
        rw [← mirror_flip, ← mirror_flip]
        refine h4 _ fun r hr => ?_
        rw [mirror_flip]
        exact hz _ (by rw [Set.mem_preimage, mirror_twice]; exact hr)) (by rw [mirror_product]; exact h5)
    refine ⟨k, ?_⟩
    have h6 : mirrorAt i (k • mirrorAt i v) = k • mirrorAt i (mirrorAt i v) := by
      conv_lhs => rw [mirrorAt, product_comm, product_smul, product_comm]
      conv_rhs => rw [mirrorAt, smul_sub, smul_smul]
    rw [← mirror_twice i u, hk, h6, mirror_twice]

/-- If a thirtieth of a light with hypercharges is left of a vector beside the forces of some strings, then this light
is the only one that none of these strings feels. -/
private theorem all_joined {T : Finset (Fin 8 → ℤ)} (hT : T ⊆ gridStrings) {x v : Fin 8 → ℤ} (hv : CarriesHypercharge v)
    (h : LeftOver T x fun i => (v i : ℚ) / 30) (w : Fin 8 → ℤ) (hw : ∀ r ∈ T, gridProduct r w = 0) :
    ∃ k : ℤ, w = k • v := by
  have third : ∀ z : Fin 8 → ℤ, gridProduct (fun i => (v i : ℚ) / 30) (fun i => (z i : ℚ)) =
      (gridProduct v z : ℤ) / 30 := fun z => by
    rw [← product_cast]
    simp only [product_eq]
    ring
  have h1 : ∀ r ∈ T, gridProduct r v = 0 := fun r hr => by
    have h2 := h.1 r hr
    rw [product_comm, third, product_comm] at h2
    have h3 : ((gridProduct r v : ℤ) : ℚ) = 0 := by linarith
    exact_mod_cast h3
  have h2 : ∀ z, (∀ r ∈ T, gridProduct r z = 0) → gridProduct v z = 30 * gridProduct x z := fun z hz => by
    have h3 : Submodule.span ℚ ((fun (r : Fin 8 → ℤ) i => (r i : ℚ)) '' (T : Set (Fin 8 → ℤ))) ≤
        LinearMap.ker (productWith fun i => (z i : ℚ)) := Submodule.span_le.2 (by
      rintro _ ⟨r, hr, rfl⟩
      change gridProduct (fun i => (r i : ℚ)) (fun i => (z i : ℚ)) = 0
      rw [product_cast, hz r hr, Int.cast_zero])
    have h4 : gridProduct (fun i => (x i : ℚ) - (v i : ℚ) / 30) (fun i => (z i : ℚ)) = 0 := h3 h.2
    have h5 : gridProduct (fun i => (x i : ℚ) - (v i : ℚ) / 30) (fun i => (z i : ℚ)) =
        gridProduct (fun i => (x i : ℚ)) (fun i => (z i : ℚ)) - gridProduct (fun i => (v i : ℚ) / 30)
          (fun i => (z i : ℚ)) := by
      simp only [product_eq]
      ring
    rw [h5, product_cast, third] at h4
    have h6 : ((gridProduct v z : ℤ) : ℚ) = 30 * (gridProduct x z : ℤ) := by linarith
    exact_mod_cast h6
  have h3 := hypercharge_square hv
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = |gridProduct w v| + 1 := ⟨_, rfl⟩
  have add : ∀ a : Fin 8 → ℤ, gridProduct a (w + m • v) = gridProduct a w + m * gridProduct a v := fun a => by
    simp only [product_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨k, hk⟩ := only_multiples (w + m • v) T v x (fun r hr => (mem_gridStrings r).1 (hT hr))
    (fun r hr => by rw [add, hw r hr, h1 r hr]; ring) h3 h2 (by
      rw [product_comm, add, h3, product_comm]
      have h4 := neg_abs_le (gridProduct w v)
      have h5 := abs_nonneg (gridProduct w v)
      rw [hm]
      linarith)
  refine ⟨k - m, ?_⟩
  rw [sub_smul, ← hk, add_sub_cancel_right]

/-- **Take away from a vector of the grid `E₈` everything that the forces of some of its strings feel. If anything is
left, its product with itself is at least `1/30`. This value occurs, and what is left has it if and only if it is a
thirtieth of a light that leaves stacks of three, two and five branes and under which the other strings have the
hypercharges of quarks and leptons, of one further kind of field and of their mirror images.** The product with itself
is called the size here. So the three and the two of the strong and the weak force come out of "as small as possible".
The strings whose forces were taken away can be a part of those of the three stacks. But beside their forces no other
light is left over (this is the last part of the statement), so they join all branes of each stack. This is not the
Standard Model: the stack of five has a force of its own, quarks and leptons come in five and ten copies, and all of
them have their mirror images (`CarriesHypercharge`). That `1/30` is the smallest size is known for the points of
families of curves over the complex numbers that go round once (K. Oguiso, T. Shioda 1991). -/
theorem smallest_light_iff :
    (∃ T x y, T ⊆ gridStrings ∧ LeftOver T x y ∧ gridProduct y y = 1 / 30) ∧
      ∀ (T : Finset (Fin 8 → ℤ)) (x : Fin 8 → ℤ) (y : Fin 8 → ℚ), T ⊆ gridStrings → LeftOver T x y → y ≠ 0 →
        1 / 30 ≤ gridProduct y y ∧
          (gridProduct y y = 1 / 30 ↔ ∃ v, CarriesHypercharge v ∧ (y = fun i => (v i : ℚ) / 30) ∧
            ∀ w : Fin 8 → ℤ, (∀ r ∈ T, gridProduct r w = 0) → ∃ k : ℤ, w = k • v) := by
  have size : ∀ v : Fin 8 → ℤ, gridProduct (fun i => (v i : ℚ) / 30) (fun i => (v i : ℚ) / 30) =
      (gridProduct v v : ℤ) / 900 := fun v => by
    rw [← product_cast]
    simp only [product_eq]
    ring
  constructor
  · refine ⟨gridStrings.filter fun r => r 3 = 0, Pi.single 3 1, fun i => (lightOf 3 i : ℚ) / 30,
      Finset.filter_subset _ _, ⟨?_, ?_⟩, ?_⟩
    · intro r hr
      have h1 : gridProduct (fun i => (r i : ℚ)) (fun i => (lightOf 3 i : ℚ) / 30) =
          (gridProduct r (lightOf 3) : ℤ) / 30 := by
        rw [← product_cast]
        simp only [product_eq]
        ring
      rw [h1, product_light, (Finset.mem_filter.1 hr).2]
      simp
    · have h1 : (fun i => ((Pi.single 3 1 : Fin 8 → ℤ) i : ℚ) - (lightOf 3 i : ℚ) / 30) =
          ∑ j ∈ Finset.univ.erase 3, (-(lightOf 3 j : ℚ) / 30) • fun i => ((Pi.single j 1 : Fin 8 → ℤ) i : ℚ) := by
        funext i
        fin_cases i <;> simp [Finset.sum_apply, lightOf, Pi.single_apply, Finset.sum_ite_eq] <;> norm_num
      rw [h1]
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single j 1,
        Finset.mem_filter.2 ⟨?_, ?_⟩, rfl⟩)
      · rw [mem_gridStrings, single_two]
      · rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj).symm]
    · rw [size, light_square]
      norm_num
  · intro T x y hT h hy
    obtain ⟨v, m, h1, h2, h3, h4⟩ := light_found hT h hy
    have h5 := cauchy y fun i => (v i : ℚ)
    rw [h2, product_cast] at h5
    have h6 : (1 : ℚ) ≤ m := by exact_mod_cast h1
    have h7 : ((gridProduct v v : ℤ) : ℚ) ≤ 30 := by exact_mod_cast h3
    have h8 := product_nonneg y
    have h9 : (1 : ℚ) ≤ (m : ℚ) ^ 2 := one_le_pow₀ h6
    have h10 := mul_le_mul_of_nonneg_left h7 h8
    refine ⟨by linarith, fun h11 => ?_, ?_⟩
    · have h12 : ((gridProduct v v : ℤ) : ℚ) = 30 := by
        rw [h11] at h5
        linarith
      have h13 : (m : ℚ) = 1 := by
        rw [h11, h12] at h5
        nlinarith
      have h17 := h4 (by exact_mod_cast h12)
      have h14 : gridProduct (y - (1 : ℚ) • fun i => (v i : ℚ) / 30) (y - (1 : ℚ) • fun i => (v i : ℚ) / 30) = 0 := by
        have h15 : gridProduct y (fun i => (v i : ℚ) / 30) = 1 / 30 := by
          rw [h13] at h2
          rw [← h2]
          simp only [product_eq]
          ring
        rw [product_sub, product_comm (fun i => (v i : ℚ) / 30) y, h15, size, h12, h11]
        norm_num
      have h16 := product_zero h14
      rw [one_smul, sub_eq_zero] at h16
      exact ⟨v, h17, h16, all_joined hT h17 (h16 ▸ h)⟩
    · rintro ⟨w, hw, rfl, -⟩
      rw [size, hypercharge_square hw]
      norm_num

/-- What `light_between` says about a light that is the only one left over. -/
private theorem only_light {v : Fin 8 → ℤ} (h : OnlyLight v) :
    (∃ i, gridProduct v v = ![4, 8, 14, 30, 20, 12, 6, 2] i) ∧ (gridProduct v v = 30 → CarriesHypercharge v) := by
  obtain ⟨w, h1, h2, ⟨r, h3⟩, h4, h5⟩ := light_between h.1
  obtain ⟨k, rfl⟩ := h.2 w fun r hr => h1 r ((mem_gridStrings r).1 hr)
  have h6 : ∀ x, gridProduct x (k • v) = k * gridProduct x v := fun x => by
    rw [product_comm, product_smul, product_comm]
  rw [h6] at h2 h3
  have h7 : k = 1 := by
    have h8 := product_pos h.1
    have h9 : 0 < k := by
      by_contra h9
      nlinarith
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h3) with h10 | h10
    · exact h10
    · omega
  subst h7
  rw [one_smul] at h4 h5
  exact ⟨h4, h5⟩

/-- The strings that do not feel the light `v`. -/
private def deafTo (v : Fin 8 → ℤ) : Finset (Fin 8 → ℤ) := gridStrings.filter fun r => gridProduct r v = 0

/-- Whatever has the product zero with a light with hypercharges is made up of strings that do not feel this light. -/
private theorem stacks_span {v : Fin 8 → ℤ} (h : CarriesHypercharge v) {z : Fin 8 → ℚ}
    (hz : gridProduct z (fun i => (v i : ℚ)) = 0) :
    z ∈ Submodule.span ℚ ((fun (r : Fin 8 → ℤ) i => (r i : ℚ)) '' (deafTo v : Set (Fin 8 → ℤ))) := by
  have h30 := hypercharge_square h
  obtain ⟨s, h1, h2, -⟩ := h
  obtain ⟨f, hf⟩ : ∃ f : Fin 7 → Fin 8 → ℚ, ∀ i, f i = fun j => (s i j : ℚ) := ⟨_, fun _ => rfl⟩
  have p : ∀ i j, gridProduct (f i) (f j) = (threeStacks i j : ℤ) := fun i j => by rw [hf, hf, product_cast, h1]
  have q : ∀ i, productWith (fun j => (v j : ℚ)) (f i) = 0 := fun i => by
    change gridProduct (f i) _ = 0
    rw [hf, product_cast, h2, Int.cast_zero]
  have ind : LinearIndependent ℚ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have e : ∀ j, ∑ i, g i * (threeStacks i j : ℤ) = 0 := fun j => by
      have h3 := congrArg (productWith (f j)) hg
      rw [map_sum, map_zero] at h3
      rw [← h3]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, ← p]; rfl
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have e3 := e 3
    have e4 := e 4
    have e5 := e 5
    have e6 := e 6
    simp [Fin.sum_univ_succ, threeStacks] at e0 e1 e2 e3 e4 e5 e6
    intro i
    fin_cases i <;> simp <;> linarith
  have out : (fun j => (v j : ℚ)) ∉ Submodule.span ℚ (Set.range f) := fun h3 => by
    have h4 : Submodule.span ℚ (Set.range f) ≤ LinearMap.ker (productWith fun j => (v j : ℚ)) :=
      Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact q i)
    have h5 : gridProduct (fun j => (v j : ℚ)) (fun j => (v j : ℚ)) = 0 := h4 h3
    rw [product_cast, h30] at h5
    norm_num at h5
  have ind8 : LinearIndependent ℚ (fun o : Option (Fin 7) => o.elim (fun j => (v j : ℚ)) f) :=
    linearIndependent_option.2 ⟨ind, out⟩
  have top := ind8.span_eq_top_of_card_eq_finrank' (by simp)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (top ▸ Submodule.mem_top : z ∈ _)
  rw [Fintype.sum_option] at hc
  have c0 : c none = 0 := by
    have h3 := congrArg (productWith fun j => (v j : ℚ)) hc
    rw [map_add, map_sum, map_smul, Finset.sum_eq_zero fun i _ => by
      rw [map_smul]
      exact (congrArg _ (q i)).trans (smul_zero _)] at h3
    change c none • gridProduct (fun j => (v j : ℚ)) (fun j => (v j : ℚ)) + 0 = gridProduct z _ at h3
    rw [hz, product_cast, h30, add_zero, smul_eq_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_right (by norm_num)
  rw [c0, zero_smul, zero_add] at hc
  rw [← hc]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s i, ?_, (hf i).symm⟩)
  exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(mem_gridStrings _).2 (by rw [h1]; fin_cases i <;> rfl), h2 i⟩)

/-- Beside the strings that do not feel a light with hypercharges, the charge times the smallest vector is left of every
vector. -/
private theorem multiple_left {v : Fin 8 → ℤ} (h : CarriesHypercharge v) (x : Fin 8 → ℤ) :
    LeftOver (deafTo v) x fun i => (gridProduct x v : ℤ) * ((v i : ℚ) / 30) := by
  refine ⟨fun r hr => ?_, stacks_span h ?_⟩
  · have h1 : gridProduct (fun i => (r i : ℚ)) (fun i => (gridProduct x v : ℤ) * ((v i : ℚ) / 30)) =
        (gridProduct x v : ℤ) / 30 * (gridProduct r v : ℤ) := by
      rw [← product_cast r v]
      simp only [product_eq (fun i => (r i : ℚ))]
      ring
    rw [h1, (Finset.mem_filter.1 hr).2, Int.cast_zero, mul_zero]
  · have h1 : gridProduct (fun i => (x i : ℚ) - (gridProduct x v : ℤ) * ((v i : ℚ) / 30)) (fun i => (v i : ℚ)) =
        (gridProduct x v : ℤ) - (gridProduct x v : ℤ) / 30 * (gridProduct v v : ℤ) := by
      rw [← product_cast v v]
      nth_rw 2 [← product_cast x v]
      simp only [product_eq _ fun i => (v i : ℚ)]
      ring
    rw [h1, hypercharge_square h]
    push_cast
    ring

/-- A light with hypercharges is the only one left over beside the strings that do not feel it. -/
private theorem hypercharge_only {v : Fin 8 → ℤ} (h : CarriesHypercharge v) : OnlyLight v := by
  have h30 := hypercharge_square h
  refine ⟨fun h1 => ?_, fun w hw => ?_⟩
  · rw [h1] at h30
    simp [product_eq] at h30
  · obtain ⟨r, hr, h1⟩ : ∃ r ∈ gridStrings, gridProduct r v = 1 := by
      obtain ⟨s, -, -, h3⟩ := h
      have h4 : ((1, 0, 1, 1) : ℤ × ℤ × ℤ × ℤ) ∈
          matterCharges + matterCharges.map (fun x => -x) + carrierCharges := by decide +kernel
      rw [← h3, Multiset.mem_map] at h4
      obtain ⟨r, hr, h5⟩ := h4
      exact ⟨r, hr, congrArg (fun x => x.2.2.2) h5⟩
    obtain ⟨h2, h3⟩ := multiple_left h w
    obtain ⟨z, hz⟩ : ∃ z : Fin 8 → ℚ, z = fun i => (w i : ℚ) - (gridProduct w v : ℤ) * ((v i : ℚ) / 30) := ⟨_, rfl⟩
    have pull : ∀ t : Fin 8 → ℤ, gridProduct (fun i => (t i : ℚ)) z =
        (gridProduct t w : ℤ) - (gridProduct w v : ℤ) / 30 * (gridProduct t v : ℤ) := fun t => by
      rw [hz, ← product_cast t w, ← product_cast t v]
      simp only [product_eq (fun i => (t i : ℚ))]
      ring
    have h4 : z = 0 := by
      refine product_zero ?_
      have h5 : Submodule.span ℚ ((fun (r : Fin 8 → ℤ) i => (r i : ℚ)) '' (deafTo v : Set (Fin 8 → ℤ))) ≤
          LinearMap.ker (productWith z) := Submodule.span_le.2 (by
        rintro _ ⟨t, ht, rfl⟩
        obtain ⟨h6, h7⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
        change gridProduct (fun i => (t i : ℚ)) z = 0
        rw [pull, hw t h6 h7, h7, Int.cast_zero, mul_zero, sub_zero])
      exact h5 (hz ▸ h3)
    have h5 : ((gridProduct r w : ℤ) : ℚ) = (gridProduct w v : ℤ) / 30 := by
      have h6 := pull r
      rw [h4, h1] at h6
      simp only [product_eq (fun i => (r i : ℚ)), Pi.zero_apply] at h6
      push_cast at h6
      linarith
    refine ⟨gridProduct r w, funext fun i => ?_⟩
    have h6 := congrFun (hz.symm.trans h4) i
    have h7 : (w i : ℚ) = (gridProduct r w : ℤ) * (v i : ℚ) := by
      rw [h5]
      simp only [Pi.zero_apply] at h6
      linarith
    exact_mod_cast h7

/-- **Take a light of the grid `E₈` that leaves stacks of three, two and five branes and under which the other strings
have the hypercharges of quarks and leptons, of one further kind of field and of their mirror images. Some strings do
not feel this light. Take away everything that the forces of these strings feel. Then of every string its charge `6Y`
times a thirtieth of the light is left, and these charges are the whole numbers from minus six to six.** A thirtieth of
the light is the smallest vector of `smallest_light_iff`. So the first six multiples of the smallest vector belong to
one kind of field each. By the list of charges in `CarriesHypercharge`, from which the second part is read off, these
are the quark doublet, the down-type antiquark, the lepton doublet, the up-type antiquark, the further kind and the
positron, in this order and up to mirror images. The first part holds for every vector of the grid. N. D. Elkies shows
for families of curves that go round once that a point has the smallest size exactly if its first six multiples are
integral points (not formalised). -/
theorem each_field_has_its_multiple {v : Fin 8 → ℤ} (h : CarriesHypercharge v) :
    (∀ x : Fin 8 → ℤ, LeftOver (gridStrings.filter fun r => gridProduct r v = 0) x
      fun i => (gridProduct x v : ℤ) * ((v i : ℚ) / 30)) ∧
      ∀ m : ℤ, (∃ r ∈ gridStrings, gridProduct r v = m) ↔ |m| ≤ 6 := by
  refine ⟨multiple_left h, fun m => ?_⟩
  obtain ⟨s, -, -, h3⟩ := h
  constructor
  · rintro ⟨r, hr, rfl⟩
    have h4 : ∀ x ∈ matterCharges + matterCharges.map (fun x => -x) + carrierCharges, |x.2.2.2| ≤ 6 := by
      decide +kernel
    exact h4 _ (h3 ▸ Multiset.mem_map_of_mem _ hr)
  · intro h5
    have h4 : ∀ m ∈ Finset.Icc (-6 : ℤ) 6,
        m ∈ (matterCharges + matterCharges.map (fun x => -x) + carrierCharges).map fun x => x.2.2.2 := by
      decide +kernel
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 (h4 m (Finset.mem_Icc.2 (abs_le.1 h5)))
    rw [← h3, Multiset.mem_map] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    exact ⟨r, hr, rfl⟩

/-- **Take a light of the grid `E₈` that leaves stacks of three, two and five branes and under which the other strings
have the hypercharges of quarks and leptons, of one further kind of field and of their mirror images. Under the forces
of the stacks of three and two and under this light the vectors of the grid have exactly the charges that the lock of
six allows.** So everything that is made of strings and has no colour has a whole electric charge. The three strings `s`
belong to the stacks of three and two, and the charges are listed as in `lockCharges`. So on this grid the three forces
form the group `S(U(2) × U(3))` and none of the three other versions of the Standard Model's group (a compact group is
known from its charges and those of its force carriers; textbook, not formalised). That is so in every theory in which
these forces come from one `SU(5)` (known). -/
theorem lock_of_the_smallest_light {v : Fin 8 → ℤ} (h : CarriesHypercharge v) :
    ∃ s : Fin 3 → Fin 8 → ℤ, (∀ i j, gridProduct (s i) (s j) = ![![2, -1, 0], ![-1, 2, 0], ![0, 0, 2]] i j) ∧
      (∀ i, gridProduct (s i) v = 0) ∧
      ∀ c : Fin 4 → ℤ, (∃ x : Fin 8 → ℤ, c = ![gridProduct x (s 0), gridProduct x (s 1), gridProduct x (s 2),
        gridProduct x v]) ↔ c ∈ lockCharges 6 := by
  obtain ⟨s, h1, h2, h3⟩ := h
  refine ⟨![s 0, s 1, s 2], ?_, ?_, fun c => ⟨?_, fun hc => ?_⟩⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [h1, threeStacks]
  · intro i
    fin_cases i <;> simp [h2]
  · rintro ⟨x, rfl⟩
    have h4 : ∀ q ∈ matterCharges + matterCharges.map (fun q => -q) + carrierCharges,
        (6 : ℤ) ∣ q.2.2.2 - 3 * q.2.2.1 + 2 * (q.1 - q.2.1) := by
      decide +kernel
    have h5 : ∀ i, (6 : ℤ) ∣ gridProduct (Pi.single i 1) v - 3 * gridProduct (Pi.single i 1) (s 2) +
        2 * (gridProduct (Pi.single i 1) (s 0) - gridProduct (Pi.single i 1) (s 1)) := fun i =>
      h4 _ (h3 ▸ Multiset.mem_map_of_mem _ ((mem_gridStrings _).2 (single_two i)))
    have h6 : gridProduct x v - 3 * gridProduct x (s 2) + 2 * (gridProduct x (s 0) - gridProduct x (s 1)) =
        ∑ i, x i * (gridProduct (Pi.single i 1) v - 3 * gridProduct (Pi.single i 1) (s 2) +
          2 * (gridProduct (Pi.single i 1) (s 0) - gridProduct (Pi.single i 1) (s 1))) := by
      rw [product_sum x v, product_sum x (s 0), product_sum x (s 1), product_sum x (s 2), Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    change (6 : ℤ) ∣ gridProduct x v - 3 * gridProduct x (s 2) + 2 * (gridProduct x (s 0) - gridProduct x (s 1))
    rw [h6]
    exact Finset.dvd_sum fun i _ => Dvd.dvd.mul_left (h5 i) _
  · obtain ⟨n, hn⟩ : (6 : ℤ) ∣ c 3 - 3 * c 2 + 2 * (c 0 - c 1) := hc
    have found : ∀ q ∈ matterCharges, ∃ r, (gridProduct r (s 0), gridProduct r (s 1), gridProduct r (s 2),
        gridProduct r v) = q := fun q hq => by
      have h4 : q ∈ matterCharges + matterCharges.map (fun q => -q) + carrierCharges :=
        Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inl hq)))
      rw [← h3, Multiset.mem_map] at h4
      obtain ⟨r, -, hr⟩ := h4
      exact ⟨r, hr⟩
    obtain ⟨p, hp⟩ := found (1, 0, 1, 1) (by decide +kernel)
    obtain ⟨d, hd⟩ := found (0, 1, 0, 2) (by decide +kernel)
    obtain ⟨l, hl⟩ := found (0, 0, 1, -3) (by decide +kernel)
    obtain ⟨e, he⟩ := found (0, 0, 0, 6) (by decide +kernel)
    simp only [Prod.mk.injEq] at hp hd hl he
    have add : ∀ z, gridProduct (c 0 • p + c 1 • d + (c 2 - c 0) • l + (n + c 2 - c 0) • e) z =
        c 0 * gridProduct p z + c 1 * gridProduct d z + (c 2 - c 0) * gridProduct l z +
          (n + c 2 - c 0) * gridProduct e z := fun z => by
      simp only [product_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    refine ⟨c 0 • p + c 1 • d + (c 2 - c 0) • l + (n + c 2 - c 0) • e, funext fun i => ?_⟩
    fin_cases i
    · change c 0 = gridProduct _ (s 0)
      rw [add, hp.1, hd.1, hl.1, he.1]
      ring
    · change c 1 = gridProduct _ (s 1)
      rw [add, hp.2.1, hd.2.1, hl.2.1, he.2.1]
      ring
    · change c 2 = gridProduct _ (s 2)
      rw [add, hp.2.2.1, hd.2.2.1, hl.2.2.1, he.2.2.1]
      ring
    · change c 3 = gridProduct _ v
      rw [add, hp.2.2.2, hd.2.2.2, hl.2.2.2, he.2.2.2]
      linarith

/-- Each of the eight lights is the only one left over beside the forces of the strings that do not feel it. -/
private theorem light_only (i : Fin 8) : OnlyLight (lightOf i) := by
  refine ⟨fun h => ?_, fun w hw => ⟨gridProduct (Pi.single i 1) w, funext fun k => ?_⟩⟩
  · have h1 := light_two i i
    rw [h] at h1
    simp at h1
  · rw [entry_eq w k, Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h, Pi.smul_apply,
      smul_eq_mul, light_symm, mul_comm]
    rw [hw (Pi.single j 1) ((mem_gridStrings _).2 (single_two j)) (by rw [product_light, Pi.single_eq_of_ne hj.symm]),
      mul_zero]

/-- **A light of the grid `E₈` that is the only one left over beside the forces of the strings that do not feel it has
the product `2`, `4`, `6`, `8`, `12`, `14`, `20` or `30` with itself, and each of these eight numbers occurs.** By
`OnlyLight` the light is measured in its smallest unit. The smallest size of a vector that is left over beside the same
forces is one divided by this number (textbook), so the longest of these lights gives the smallest size. -/
theorem only_light_lengths (N : ℤ) : (∃ v, OnlyLight v ∧ gridProduct v v = N) ↔
    N ∈ ({2, 4, 6, 8, 12, 14, 20, 30} : Finset ℤ) := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨i, hi⟩ := (only_light hv).1
    rw [hi]
    exact (by decide : ∀ i : Fin 8, (![4, 8, 14, 30, 20, 12, 6, 2] : Fin 8 → ℤ) i ∈
      ({2, 4, 6, 8, 12, 14, 20, 30} : Finset ℤ)) i
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, (![4, 8, 14, 30, 20, 12, 6, 2] : Fin 8 → ℤ) i = N := by
      revert h
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨7, rfl⟩, ⟨0, rfl⟩, ⟨6, rfl⟩, ⟨1, rfl⟩, ⟨5, rfl⟩, ⟨2, rfl⟩, ⟨4, rfl⟩, ⟨3, rfl⟩]
    exact ⟨lightOf i, light_only i, (light_square i).trans hi⟩

/-- **Among the lights of the grid `E₈` that are the only one left over beside the forces of the strings that do not
feel them, the longest are exactly those that leave stacks of three, two and five branes and under which the other
strings have the hypercharges of quarks and leptons, of one further kind of field and of their mirror images.** By
`only_light_lengths` the longest are those with the product `30` with themselves. What else comes with these stacks is
said at `smallest_light_iff`. -/
theorem longest_light_iff (v : Fin 8 → ℤ) : OnlyLight v ∧ gridProduct v v = 30 ↔ CarriesHypercharge v :=
  ⟨fun h => (only_light h.1).2 h.2, fun h => ⟨hypercharge_only h, hypercharge_square h⟩⟩

end SmallestLight

/-! ### How far the smallest light reaches, the smaller grids and the tightest lock

This section goes on with the grid `E₈` of the section before. It answers three questions.

How many multiples of the smallest vector belong to strings? Of what is left of a vector at most the first six multiples
are left of strings, and the sixth is left of one exactly if the size is `1/30` (`sixth_multiple_iff`). In terms of
charges: under a light that is the only one left over no string has a charge beyond six, and only hypercharge reaches
six (`charges_end_at_six`).

What happens on smaller grids? The first seven, six, five and four of the eight strings that span the grid `E₈` span the
grids `E₇`, `E₆`, `D₅` and `A₄`. On each of them the smallest light leaves stacks of three and two branes as well. But
only `E₈` has all five kinds of fields of a family (`smallest_light_on_smaller_grids`).

What if more than one light may be left over? Then one can ask for the tightest lock between the forces and the lights
instead of the smallest light. The lock consists of those elements of the groups of the forces and of the lights, taken
together, that no vector of the grid feels. It has at most `36` elements, and it has `36` exactly if the forces are
those of the Standard Model twice, each copy with its own hypercharge and its own lock of six (`tightest_lock_iff`).
With one light it has at most `30` elements, and with three or more lights at most `24`
(`largest_lock_for_each_number`).

This is not the Standard Model either. Nobody has seen a second copy of our forces. Every quark and every lepton of one
copy feels the other copy too, and every field has its mirror image. No strength and no mass follows. The grid, "exactly
once" and "as tight as possible" are choices, and the statement was found by looking at the grid and not forecast. That
two groups `SU(5)`, each of them with room for our forces, fit into `E₈` is long known. -/

section TightestLock

/-- The entries of a string are at most six, and only the entry number `3` reaches six. -/
private theorem entry_six : ∀ r ∈ gridStrings, ∀ i, r i ≤ 6 ∧ (r i = 6 → i = 3) := by decide +kernel

/-- The step behind the two results on the number six. Take the lights that are felt only by strings that also feel `u`.
Let a string `r` have `m` times the charges of a vector `x` under all of them, and let `x` have a positive charge where
`u` has one. Then `m` is at most six, and for `m = 6` the vector `u` is a multiple of a light that acts as hypercharge.
-/
private theorem chain_end (m : ℤ) (u : Fin 8 → ℤ) : ∀ x r : Fin 8 → ℤ, gridProduct r r = 2 → u ≠ 0 →
    (∀ z, (∀ s, gridProduct s s = 2 → gridProduct s u = 0 → gridProduct s z = 0) →
      gridProduct r z = m * gridProduct x z ∧ (0 < gridProduct u z → 0 < gridProduct x z)) →
      m ≤ 6 ∧ (m = 6 → ∃ v : Fin 8 → ℤ, ∃ k : ℤ, CarriesHypercharge v ∧ u = k • v ∧ gridProduct x v = 1) := by
  refine by_mirrors (P := fun u => ∀ x r : Fin 8 → ℤ, gridProduct r r = 2 → u ≠ 0 →
    (∀ z, (∀ s, gridProduct s s = 2 → gridProduct s u = 0 → gridProduct s z = 0) →
      gridProduct r z = m * gridProduct x z ∧ (0 < gridProduct u z → 0 < gridProduct x z)) →
      m ≤ 6 ∧ (m = 6 → ∃ v : Fin 8 → ℤ, ∃ k : ℤ, CarriesHypercharge v ∧ u = k • v ∧ gridProduct x v = 1))
    (fun u hc x r hr hu hz => ?_) (fun i u ih x r hr hu hz => ?_) u
  · have key : ∀ i, gridProduct (Pi.single i 1) u ≠ 0 → r i = m * x i ∧ 0 < x i := fun i hi => by
      have h1 : 0 < gridProduct u (lightOf i) := by
        rw [product_light, entry_eq u i]
        have pos : ∀ j, 0 < lightOf i j := fun j => by have := light_two i j; omega
        exact Finset.sum_pos' (fun j _ => mul_nonneg (pos j).le (hc j))
          ⟨i, Finset.mem_univ i, mul_pos (pos i) ((hc i).lt_of_ne' hi)⟩
      obtain ⟨h2, h3⟩ := hz (lightOf i) fun s hs h => by
        rw [product_light]
        rw [product_sum] at h
        have h1 : ∀ j, s j * gridProduct (Pi.single j 1) u = 0 := by
          rcases string_sign hs with h1 | h1
          · exact fun j => (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (h1 j) (hc j)).1 h j
              (Finset.mem_univ j)
          · exact fun j => (Finset.sum_eq_zero_iff_of_nonpos fun j _ =>
              mul_nonpos_of_nonpos_of_nonneg (h1 j) (hc j)).1 h j (Finset.mem_univ j)
        exact (mul_eq_zero.1 (h1 i)).resolve_right hi
      rw [product_light, product_light] at h2
      have h4 := h3 h1
      rw [product_light] at h4
      exact ⟨h2, h4⟩
    have six := entry_six r ((mem_gridStrings r).2 hr)
    obtain ⟨i, hi⟩ : ∃ i, gridProduct (Pi.single i 1) u ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (no_product h)
    obtain ⟨h1, h2⟩ := key i hi
    have h3 := (six i).1
    refine ⟨by nlinarith, fun hm => ?_⟩
    have only : ∀ j, gridProduct (Pi.single j 1) u ≠ 0 → j = 3 ∧ x j = 1 := fun j hj => by
      obtain ⟨h4, h5⟩ := key j hj
      have h6 := (six j).1
      have h7 : x j = 1 := by rw [h4, hm] at h6; omega
      exact ⟨(six j).2 (by rw [h4, hm, h7]; norm_num), h7⟩
    obtain rfl := (only i hi).1
    refine ⟨lightOf 3, gridProduct (Pi.single 3 1) u, hypercharge_light, funext fun j => ?_, ?_⟩
    · rw [entry_eq u j, Finset.sum_eq_single 3 (fun k _ hk => ?_) fun h => absurd (Finset.mem_univ _) h, Pi.smul_apply,
        smul_eq_mul, light_symm j 3, mul_comm]
      have h4 : gridProduct (Pi.single k 1) u = 0 := by
        by_contra h
        exact hk (only k h).1
      rw [h4, mul_zero]
    · rw [product_light]
      exact (only 3 hi).2
  · obtain ⟨h1, h2⟩ := ih (mirrorAt i x) (mirrorAt i r) (by rw [mirror_product]; exact hr) (fun h => hu (by
        rw [← mirror_twice i u, h]
        simp [mirrorAt, product_eq])) fun z hz' => by
      rw [← mirror_flip, ← mirror_flip, ← mirror_flip]
      refine hz _ fun s hs h => ?_
      rw [mirror_flip]
      exact hz' _ (by rw [mirror_product]; exact hs) (by rw [mirror_product]; exact h)
    refine ⟨h1, fun hm => ?_⟩
    obtain ⟨v, k, h3, h4, h5⟩ := h2 hm
    refine ⟨mirrorAt i v, k, hypercharge_mirror i h3, ?_, ?_⟩
    · have h6 : mirrorAt i (k • v) = k • mirrorAt i v := by
        conv_lhs => rw [mirrorAt, product_comm, product_smul, product_comm]
        conv_rhs => rw [mirrorAt, smul_sub, smul_smul]
      rw [← mirror_twice i u, h4, h6]
    · rw [mirror_flip]
      exact h5

/-- If `v` is the only light that no string of `T` feels, then the strings of `T` span everything that has the product
zero with `v`. -/
private theorem joined_span {T : Finset (Fin 8 → ℤ)} {v : Fin 8 → ℤ}
    (hT : ∀ w : Fin 8 → ℤ, (∀ r ∈ T, gridProduct r w = 0) → ∃ k : ℤ, w = k • v) {z : Fin 8 → ℚ}
    (hz : gridProduct z (fun i => (v i : ℚ)) = 0) :
    z ∈ Submodule.span ℚ ((fun (r : Fin 8 → ℤ) i => (r i : ℚ)) '' (T : Set (Fin 8 → ℤ))) := by
  by_contra h
  obtain ⟨f, h1, h2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  obtain ⟨w, hw⟩ : ∃ w : Fin 8 → ℚ, w = fun i => ∑ j, f (Pi.single j 1) * (lightOf j i : ℚ) := ⟨_, rfl⟩
  have h3 : ∀ x, gridProduct x w = f x := fun x => by
    have h4 : gridProduct x w = ∑ j, x j * f (Pi.single j 1) := by
      rw [hw]
      simp only [product_eq, Fin.sum_univ_eight, lightOf]
      simp
      ring
    rw [h4]
    conv_rhs => rw [← Finset.univ_sum_single x, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h5 : (Pi.single j (x j) : Fin 8 → ℚ) = x j • Pi.single j 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h5, map_smul, smul_eq_mul]
  obtain ⟨N, hN, u, hu⟩ := cleared w
  have h6 : ∀ x : Fin 8 → ℚ, gridProduct x (fun i => (u i : ℚ)) = N * f x := fun x => by
    rw [hu, product_comm, product_smul, product_comm, h3]
  obtain ⟨k, rfl⟩ := hT u fun r hr => by
    have h7 : f (fun i => (r i : ℚ)) = 0 := by
      have h8 : f (fun i => (r i : ℚ)) ∈ (Submodule.span ℚ ((fun (r : Fin 8 → ℤ) i => (r i : ℚ)) ''
          (T : Set (Fin 8 → ℤ)))).map f := Submodule.mem_map_of_mem (Submodule.subset_span ⟨r, hr, rfl⟩)
      rw [h2] at h8
      exact (Submodule.mem_bot ℚ).1 h8
    have h9 := h6 fun i => (r i : ℚ)
    rw [product_cast, h7, mul_zero] at h9
    exact_mod_cast h9
  have h10 := h6 z
  have h11 : gridProduct z (fun i => ((k • v) i : ℚ)) = k * gridProduct z (fun i => (v i : ℚ)) := by
    simp only [product_eq, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [h11, hz, mul_zero] at h10
  exact h1 ((mul_eq_zero.1 h10.symm).resolve_left hN.ne')

/-- **If something is left of a vector of the grid `E₈` beside some forces, then at most its first six multiples are
left of strings, and the sixth exactly if the size is `1/30`.** Here `y` is what is left of some vector `x` of the grid
beside the strings `T` (`LeftOver`), and it is not zero. If `m` times `y` is left of a string, then `m` is at most six.
Six times `y` is left of a string exactly if the product of `y` with itself is `1/30`, the smallest possible value. Then
each of the multiples from zero to six is left of a string. -/
theorem sixth_multiple_iff {T : Finset (Fin 8 → ℤ)} (hT : T ⊆ gridStrings) {x : Fin 8 → ℤ} {y : Fin 8 → ℚ}
    (h : LeftOver T x y) (hy : y ≠ 0) :
    (∀ m : ℕ, (∃ r ∈ gridStrings, LeftOver T r fun i => m * y i) → m ≤ 6) ∧
      ((∃ r ∈ gridStrings, LeftOver T r fun i => 6 * y i) ↔ gridProduct y y = 1 / 30) ∧
      (gridProduct y y = 1 / 30 → ∀ m : ℕ, m ≤ 6 → ∃ r ∈ gridStrings, LeftOver T r fun i => m * y i) := by
  have all : gridProduct y y = 1 / 30 → ∀ m : ℕ, m ≤ 6 → ∃ r ∈ gridStrings, LeftOver T r fun i => m * y i := by
    intro hy2 m hm
    obtain ⟨v, h1, h2, h3⟩ := ((smallest_light_iff.2 T x y hT h hy).2).1 hy2
    obtain ⟨r, hr, h4⟩ := ((each_field_has_its_multiple h1).2 m).2 (by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hm)
    refine ⟨r, hr, fun s hs => ?_, joined_span h3 ?_⟩
    · have h5 : gridProduct (fun i => (s i : ℚ)) (fun i => (m : ℚ) * y i) = m * gridProduct (fun i => (s i : ℚ)) y := by
        simp only [product_eq (fun i => (s i : ℚ))]
        ring
      rw [h5, h.1 s hs, mul_zero]
    · have h5 : gridProduct (fun i => (r i : ℚ) - (m : ℚ) * y i) (fun i => (v i : ℚ)) =
          (gridProduct r v : ℤ) - (m : ℚ) / 30 * (gridProduct v v : ℤ) := by
        rw [h2, ← product_cast v v, ← product_cast r v]
        simp only [product_eq _ fun i => (v i : ℚ)]
        ring
      rw [h5, hypercharge_square h1, h4]
      push_cast
      ring
  obtain ⟨N, hN, u, hu⟩ := cleared y
  have hu0 : u ≠ 0 := by
    rintro rfl
    refine hy (funext fun i => ?_)
    have h1 := congrFun hu i
    simp only [Pi.zero_apply, Int.cast_zero, Pi.smul_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hN.ne'
  have hc : ∀ s : Fin 8 → ℤ, ((gridProduct s u : ℤ) : ℚ) = N * gridProduct (fun i => (s i : ℚ)) y := fun s => by
    rw [← product_cast, hu, product_comm, product_smul, product_comm]
  have left : ∀ {z : Fin 8 → ℤ}, (∀ s, gridProduct s s = 2 → gridProduct s u = 0 → gridProduct s z = 0) →
      ∀ {a : Fin 8 → ℤ} {b : Fin 8 → ℚ}, LeftOver T a b →
        ((gridProduct a z : ℤ) : ℚ) = gridProduct b (fun i => (z i : ℚ)) := fun {z} hz {a b} hab => by
    have h3 : Submodule.span ℚ ((fun (r : Fin 8 → ℤ) i => (r i : ℚ)) '' (T : Set (Fin 8 → ℤ))) ≤
        LinearMap.ker (productWith fun i => (z i : ℚ)) := Submodule.span_le.2 (by
      rintro _ ⟨r, hr, rfl⟩
      change gridProduct (fun i => (r i : ℚ)) (fun i => (z i : ℚ)) = 0
      have h4 : gridProduct r u = 0 := by
        have h5 := hc r
        rw [h.1 r hr, mul_zero] at h5
        exact_mod_cast h5
      rw [product_cast, hz r ((mem_gridStrings r).1 (hT hr)) h4, Int.cast_zero])
    have h4 : gridProduct (fun i => (a i : ℚ) - b i) (fun i => (z i : ℚ)) = 0 := h3 hab.2
    have h5 : gridProduct (fun i => (a i : ℚ) - b i) (fun i => (z i : ℚ)) =
        gridProduct (fun i => (a i : ℚ)) (fun i => (z i : ℚ)) - gridProduct b (fun i => (z i : ℚ)) := by
      simp only [product_eq]
      ring
    rw [h5, product_cast] at h4
    linarith
  have ends : ∀ m : ℕ, (∃ r ∈ gridStrings, LeftOver T r fun i => m * y i) → (m : ℤ) ≤ 6 ∧ ((m : ℤ) = 6 →
      ∃ v : Fin 8 → ℤ, ∃ k : ℤ, CarriesHypercharge v ∧ u = k • v ∧ gridProduct x v = 1) := by
    rintro m ⟨r, hr, h1⟩
    refine chain_end m u x r ((mem_gridStrings r).1 hr) hu0 fun z hz => ?_
    have h2 := left hz h
    have h3 := left hz h1
    have h4 : gridProduct (fun i => (m : ℚ) * y i) (fun i => (z i : ℚ)) = m * gridProduct y (fun i => (z i : ℚ)) := by
      simp only [product_eq]
      ring
    rw [h4, ← h2] at h3
    refine ⟨by exact_mod_cast h3, fun h5 => ?_⟩
    have h6 : ((gridProduct u z : ℤ) : ℚ) = N * (gridProduct x z : ℤ) := by
      rw [h2, ← product_cast, hu, product_smul]
    have h7 : (0 : ℚ) < (gridProduct u z : ℤ) := by exact_mod_cast h5
    rw [h6] at h7
    exact_mod_cast (mul_pos_iff_of_pos_left hN).1 h7
  refine ⟨fun m hm => by exact_mod_cast (ends m hm).1, ⟨fun hm => ?_, fun hy2 => by simpa using all hy2 6 le_rfl⟩, all⟩
  · obtain ⟨v, k, h1, h2, h3⟩ := (ends 6 (by simpa using hm)).2 rfl
    have hk : k ≠ 0 := by
      rintro rfl
      exact hu0 (by rw [h2, zero_smul])
    have h4 := left (z := v) (fun s _ hs => by
      rw [h2, product_comm, product_smul, product_comm] at hs
      exact (mul_eq_zero.1 hs).resolve_left hk) h
    have h5 : ∀ i, N * y i = k * v i := fun i => by
      have h6 := congrFun hu i
      rw [h2] at h6
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul] at h6
      exact h6.symm
    have h6 : N * gridProduct y (fun i => (v i : ℚ)) = k * 30 := by
      have h7 : N * gridProduct y (fun i => (v i : ℚ)) = gridProduct (N • y) (fun i => (v i : ℚ)) :=
        (product_smul _ _ _).symm
      have h8 : N • y = (k : ℚ) • fun i => (v i : ℚ) := funext fun i => h5 i
      rw [h7, h8, product_smul, product_cast, hypercharge_square h1]
      norm_num
    rw [← h4, h3, Int.cast_one, mul_one] at h6
    have h7 : N * N * gridProduct y y = k * k * 30 := by
      have h8 : N * N * gridProduct y y = gridProduct (N • y) (N • y) := by
        rw [product_smul, product_comm y (N • y), product_smul]
        ring
      have h9 : N • y = (k : ℚ) • fun i => (v i : ℚ) := funext fun i => h5 i
      rw [h8, h9, product_smul, product_comm _ ((k : ℚ) • _), product_smul, product_cast, hypercharge_square h1]
      push_cast
      ring
    have h8 : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    rw [h6] at h7
    have h9 : (k : ℚ) * k * (900 * gridProduct y y - 30) = 0 := by linear_combination h7
    have h10 := (mul_eq_zero.1 h9).resolve_left (mul_ne_zero h8 h8)
    linarith

/-- If a light is the only one left over, then its charge times a fixed vector is left of every vector. -/
private theorem left_of_light {v : Fin 8 → ℤ} (h : OnlyLight v) (x : Fin 8 → ℤ) :
    LeftOver (gridStrings.filter fun r => gridProduct r v = 0) x
      fun i => (gridProduct x v : ℤ) * ((v i : ℚ) / (gridProduct v v : ℤ)) := by
  have hv : ((gridProduct v v : ℤ) : ℚ) ≠ 0 := by
    have := product_pos h.1
    exact_mod_cast (by omega : gridProduct v v ≠ 0)
  refine ⟨fun r hr => ?_, joined_span (v := v) (fun w hw => h.2 w fun r hr hrv => hw r ?_) ?_⟩
  · have h1 : gridProduct (fun i => (r i : ℚ)) (fun i => (gridProduct x v : ℤ) * ((v i : ℚ) / (gridProduct v v : ℤ))) =
        (gridProduct x v : ℤ) / (gridProduct v v : ℤ) * (gridProduct r v : ℤ) := by
      rw [← product_cast r v]
      simp only [product_eq (fun i => (r i : ℚ))]
      ring
    rw [h1, (Finset.mem_filter.1 hr).2, Int.cast_zero, mul_zero]
  · exact Finset.mem_filter.2 ⟨hr, hrv⟩
  · obtain ⟨q, hq⟩ : ∃ q : ℚ, q = (gridProduct x v : ℤ) / (gridProduct v v : ℤ) := ⟨_, rfl⟩
    have h1 : gridProduct (fun i => (x i : ℚ) - (gridProduct x v : ℤ) * ((v i : ℚ) / (gridProduct v v : ℤ)))
        (fun i => (v i : ℚ)) = (gridProduct x v : ℤ) - q * (gridProduct v v : ℤ) := by
      have h2 : (fun i => (x i : ℚ) - (gridProduct x v : ℤ) * ((v i : ℚ) / (gridProduct v v : ℤ))) =
          fun i => (x i : ℚ) - q * v i := funext fun i => by rw [hq]; ring
      rw [h2, ← product_cast v v, ← product_cast x v]
      simp only [product_eq _ fun i => (v i : ℚ)]
      ring
    rw [h1, hq, div_mul_cancel₀ _ hv, sub_self]

/-- **Under a light that is the only one left over no string of the grid `E₈` has a charge beyond six, and only
hypercharge reaches six.** The light `v` can be any vector with `OnlyLight v`. All its charges are then whole numbers
without a common factor. The charges of the strings lie between `-6` and `6`, and some string has the charge `6` exactly
if `v` acts as hypercharge (`CarriesHypercharge`). -/
theorem charges_end_at_six {v : Fin 8 → ℤ} (h : OnlyLight v) :
    (∀ r ∈ gridStrings, |gridProduct r v| ≤ 6) ∧
      ((∃ r ∈ gridStrings, gridProduct r v = 6) ↔ CarriesHypercharge v) := by
  obtain ⟨x, hx⟩ : ∃ x, gridProduct x v = 1 := by
    obtain ⟨w, h1, -, ⟨r, h3⟩, -⟩ := light_between h.1
    obtain ⟨k, rfl⟩ := h.2 w fun r hr => h1 r ((mem_gridStrings r).1 hr)
    exact ⟨k • r, by rw [product_smul, ← h3, product_comm r (k • v), product_smul, product_comm v r]⟩
  have hv : ((gridProduct v v : ℤ) : ℚ) ≠ 0 := by
    have := product_pos h.1
    exact_mod_cast (by omega : gridProduct v v ≠ 0)
  have h0 : LeftOver (gridStrings.filter fun r => gridProduct r v = 0) x
      fun i => (v i : ℚ) / (gridProduct v v : ℤ) := by
    simpa [hx] using left_of_light h x
  have hy : (fun i => (v i : ℚ) / (gridProduct v v : ℤ)) ≠ 0 := fun h1 => h.1 (funext fun i => by
    have h2 := congrFun h1 i
    simp only [Pi.zero_apply, div_eq_zero_iff, hv, or_false] at h2
    exact_mod_cast h2)
  obtain ⟨h1, h2, -⟩ := sixth_multiple_iff (Finset.filter_subset _ _) h0 hy
  have flip : ∀ r ∈ gridStrings, -r ∈ gridStrings ∧ gridProduct (-r) v = -gridProduct r v := fun r hr => by
    have h3 : ∀ z : Fin 8 → ℤ, gridProduct (-r) z = -gridProduct r z := fun z => by
      rw [← neg_one_smul ℤ r, product_smul, neg_one_mul]
    refine ⟨(mem_gridStrings _).2 ?_, h3 v⟩
    rw [h3, product_comm, h3, neg_neg]
    exact (mem_gridStrings r).1 hr
  have small : ∀ r ∈ gridStrings, gridProduct r v ≤ 6 := fun r hr => by
    by_contra h3
    have h4 := h1 (gridProduct r v).toNat ⟨r, hr, by
      have h5 := left_of_light h r
      have h6 : (((gridProduct r v).toNat : ℕ) : ℚ) = (gridProduct r v : ℤ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ gridProduct r v)
      rw [h6]
      exact h5⟩
    omega
  refine ⟨fun r hr => abs_le.2 ⟨?_, small r hr⟩, ?_⟩
  · have h3 := small (-r) (flip r hr).1
    rw [(flip r hr).2] at h3
    omega
  · rw [← longest_light_iff v, and_iff_right h]
    have h3 : gridProduct (fun i => (v i : ℚ) / (gridProduct v v : ℤ)) (fun i => (v i : ℚ) / (gridProduct v v : ℤ)) =
        1 / (gridProduct v v : ℤ) := by
      obtain ⟨q, hq⟩ : ∃ q : ℚ, q = 1 / (gridProduct v v : ℤ) := ⟨_, rfl⟩
      have h4 : (fun i => (v i : ℚ) / (gridProduct v v : ℤ)) = q • fun i => (v i : ℚ) := funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, hq]
        ring
      rw [h4, product_smul, product_comm, product_smul, product_cast, hq]
      field_simp
    rw [h3] at h2
    constructor
    · rintro ⟨r, hr, h4⟩
      have h5 := left_of_light h r
      rw [h4] at h5
      have h6 := h2.1 ⟨r, hr, by simpa using h5⟩
      have h7 : ((gridProduct v v : ℤ) : ℚ) = 30 := by
        field_simp at h6
        linarith
      exact_mod_cast h7
    · intro h4
      exact ((each_field_has_its_multiple ((longest_light_iff v).1 ⟨h, h4⟩)).2 6).2 (by norm_num)

/-- A factor can be taken out of the second vector. -/
private theorem product_smul_right {R : Type*} [CommRing R] (a : R) (x y : Fin 8 → R) :
    gridProduct x (a • y) = a * gridProduct x y := by
  rw [product_comm x (a • y), product_smul, product_comm y x]

/-- The product with a sum. -/
private theorem product_add_right {R : Type*} [CommRing R] (x y z : Fin 8 → R) :
    gridProduct x (y + z) = gridProduct x y + gridProduct x z := by
  simp only [product_eq, Pi.add_apply]
  ring

/-- The products with each other of the strings of a stack of three branes (the first two) and of a stack of two (the
third). -/
def threeAndTwo : Fin 3 → Fin 3 → ℤ := ![![2, -1, 0], ![-1, 2, 0], ![0, 0, 2]]

/-- The smaller grids. A vector of the grid `E₈` lies on the grid number `k` if only the first `k + 4` of the eight
strings that span the grid occur in it, that is, if it does not feel the last `4 - k` of the eight lights. For `k = 0,
1, 2, 3, 4` these are the grids `A₄`, `D₅`, `E₆`, `E₇` and `E₈`. -/
def OnSmallerGrid (k : Fin 5) (x : Fin 8 → ℤ) : Prop := ∀ i : Fin 8, (k : ℕ) + 4 ≤ i → x i = 0

/-- It can be checked whether a vector lies on a smaller grid. -/
instance instOnSmallerGrid (k : Fin 5) : DecidablePred (OnSmallerGrid k) := fun x =>
  inferInstanceAs (Decidable (∀ i : Fin 8, (k : ℕ) + 4 ≤ i → x i = 0))

/-- The smallest sizes on the grids `A₄`, `D₅`, `E₆`, `E₇` and `E₈`. -/
def smallestSize : Fin 5 → ℚ := ![5 / 6, 1 / 3, 1 / 6, 1 / 12, 1 / 30]

/-- How often each kind of field occurs on each of the five grids. The kinds are, in this order: the quark doublet, the
down-type antiquark, the lepton doublet, the up-type antiquark, the further kind with `6Y = 5`, and the positron. -/
def copiesOnGrid : Fin 5 → Fin 6 → ℕ :=
  ![![1, 0, 0, 0, 0, 0], ![2, 1, 0, 0, 0, 0], ![3, 3, 1, 0, 0, 0], ![4, 6, 4, 1, 0, 0], ![5, 10, 10, 5, 1, 5]]

/-- The charges of these fields under the stack of three, the stack of two and the light. The charges under the light
are counted in units of the smallest one and then read as `6Y`. -/
def matterOnGrid (k : Fin 5) : Multiset (ℤ × ℤ × ℤ × ℤ) :=
  ∑ i, copiesOnGrid k i • (((![⟨[], [], [], [], [1], []⟩, ⟨[], [], [], [2], [], []⟩, ⟨[], [-3], [], [], [], []⟩,
    ⟨[], [], [], [-4], [], []⟩, ⟨[], [], [], [], [], [5]⟩, ⟨[6], [], [], [], [], []⟩] : Fin 6 → Content) i).weights :
      Multiset (ℤ × ℤ × ℤ × ℤ))

/-- The charges of the strings that do not feel the light: the six of the stack of three, the two of the stack of two
and `k (k + 1)` further strings, which feel none of the three. That is the number of strings of a stack of `k + 1`
branes. -/
def carriersOnGrid (k : Fin 5) : Multiset (ℤ × ℤ × ℤ × ℤ) :=
  {(2, -1, 0, 0), (-1, 2, 0, 0), (1, 1, 0, 0), (-2, 1, 0, 0), (1, -2, 0, 0), (-1, -1, 0, 0), (0, 0, 2, 0),
    (0, 0, -2, 0)} + (k * (k + 1) : ℕ) • {(0, 0, 0, 0)}

/-- The lights of the five grids. The light number `i` of the grid number `k` has the product `5 - k` with the string
number `i` and zero with the other strings that span this grid. It lies on the grid itself, which is why the product is
not one. The rows for strings that do not belong to the grid are zero. -/
private def gridLight : Fin 5 → Fin 8 → Fin 8 → ℤ := ![
  ![![4, 1, 3, 2, 0, 0, 0, 0], ![1, 4, 2, 3, 0, 0, 0, 0], ![3, 2, 6, 4, 0, 0, 0, 0], ![2, 3, 4, 6, 0, 0, 0, 0],
    0, 0, 0, 0],
  ![![4, 2, 4, 4, 2, 0, 0, 0], ![2, 5, 4, 6, 3, 0, 0, 0], ![4, 4, 8, 8, 4, 0, 0, 0], ![4, 6, 8, 12, 6, 0, 0, 0],
    ![2, 3, 4, 6, 5, 0, 0, 0], 0, 0, 0],
  ![![4, 3, 5, 6, 4, 2, 0, 0], ![3, 6, 6, 9, 6, 3, 0, 0], ![5, 6, 10, 12, 8, 4, 0, 0], ![6, 9, 12, 18, 12, 6, 0, 0],
    ![4, 6, 8, 12, 10, 5, 0, 0], ![2, 3, 4, 6, 5, 4, 0, 0], 0, 0],
  ![![4, 4, 6, 8, 6, 4, 2, 0], ![4, 7, 8, 12, 9, 6, 3, 0], ![6, 8, 12, 16, 12, 8, 4, 0], ![8, 12, 16, 24, 18, 12, 6, 0],
    ![6, 9, 12, 18, 15, 10, 5, 0], ![4, 6, 8, 12, 10, 8, 4, 0], ![2, 3, 4, 6, 5, 4, 3, 0], 0],
  lightOf]

/-- The light `v` gives the strings of the grid number `k` the charges that belong to the smallest size, all multiplied
by `5 - k`. -/
private def CarriesSmaller (k : Fin 5) (v : Fin 8 → ℤ) : Prop :=
  ∃ s : Fin 3 → Fin 8 → ℤ, (∀ i, OnSmallerGrid k (s i)) ∧ (∀ i j, gridProduct (s i) (s j) = threeAndTwo i j) ∧
    (∀ i, gridProduct (s i) v = 0) ∧ (gridStrings.filter (OnSmallerGrid k)).val.map (fun r =>
      (gridProduct r (s 0), gridProduct r (s 1), gridProduct r (s 2), gridProduct r v)) =
      (matterOnGrid k + (matterOnGrid k).map (fun c => -c) + carriersOnGrid k).map
        fun c => (c.1, c.2.1, c.2.2.1, (5 - (k : ℤ)) * c.2.2.2)

/-- The charges of the strings of each grid under its light number `3`, checked by computation. -/
private theorem smaller_table : ∀ k : Fin 5, (gridStrings.filter (OnSmallerGrid k)).val.map
    (fun r => (gridProduct r (Pi.single 0 1), gridProduct r (Pi.single 2 1), gridProduct r (Pi.single 1 1),
      gridProduct r (gridLight k 3))) =
      (matterOnGrid k + (matterOnGrid k).map (fun c => -c) + carriersOnGrid k).map
        fun c => (c.1, c.2.1, c.2.2.1, (5 - (k : ℤ)) * c.2.2.2) := by
  decide +kernel

/-- On the smallest grid the light number `2` gives the same charges. -/
private theorem other_table : (gridStrings.filter (OnSmallerGrid 0)).val.map
    (fun r => (gridProduct r (Pi.single 1 1), gridProduct r (Pi.single 3 1), gridProduct r (Pi.single 0 1),
      gridProduct r (gridLight 0 2))) =
      (matterOnGrid 0 + (matterOnGrid 0).map (fun c => -c) + carriersOnGrid 0).map
        fun c => (c.1, c.2.1, c.2.2.1, (5 - ((0 : Fin 5) : ℤ)) * c.2.2.2) := by
  decide +kernel

/-- What the computation shows for the lights of the five grids. They lie on their grid, have the products named at
`gridLight` and positive entries, and their product with themselves is at most `6 (k + 1) (5 - k)`. Only the light
number `3` reaches this, and on the smallest grid also the number `2`. -/
private theorem smaller_facts : ∀ (k : Fin 5) (i : Fin 8), (i : ℕ) < k + 4 →
    OnSmallerGrid k (gridLight k i) ∧
    (∀ j : Fin 8, (j : ℕ) < k + 4 → gridProduct (Pi.single j 1) (gridLight k i) = if j = i then 5 - (k : ℤ) else 0) ∧
    (∀ j : Fin 8, (j : ℕ) < k + 4 → 0 < gridLight k i j) ∧
    gridProduct (gridLight k i) (gridLight k i) ≤ 6 * (k + 1) * (5 - (k : ℤ)) ∧
    (gridProduct (gridLight k i) (gridLight k i) = 6 * (k + 1) * (5 - (k : ℤ)) → i = 3 ∨ k = 0 ∧ i = 2) := by
  decide +kernel

/-- The mirrors of the strings that span a smaller grid keep this grid. -/
private theorem below_mirror {k : Fin 5} {i : Fin 8} (hi : (i : ℕ) < k + 4) {x : Fin 8 → ℤ} (h : OnSmallerGrid k x) :
    OnSmallerGrid k (mirrorAt i x) := fun j hj => by
  have h1 : j ≠ i := fun h2 => by rw [h2] at hj; omega
  rw [mirrorAt, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne h1, h j hj, smul_zero, sub_zero]

/-- What holds for all vectors of a smaller grid that have no negative product with the strings that span it, and is
kept by their mirrors, holds for all vectors of this grid. -/
private theorem by_smaller_mirrors {k : Fin 5} {P : (Fin 8 → ℤ) → Prop}
    (h1 : ∀ v, OnSmallerGrid k v → (∀ i : Fin 8, (i : ℕ) < k + 4 → 0 ≤ gridProduct (Pi.single i 1) v) → P v)
    (h2 : ∀ i : Fin 8, (i : ℕ) < k + 4 → ∀ v, P (mirrorAt i v) → P v)
    {v : Fin 8 → ℤ} (hv : OnSmallerGrid k v) : P v := by
  induction h : (240 * gridProduct v v - ∑ i, v i).toNat using Nat.strong_induction_on generalizing v with
  | _ N ih =>
    by_cases h3 : ∀ i : Fin 8, (i : ℕ) < k + 4 → 0 ≤ gridProduct (Pi.single i 1) v
    · exact h1 v hv h3
    · push Not at h3
      obtain ⟨i, hi', hi⟩ := h3
      refine h2 i hi' v (ih _ ?_ (below_mirror hi' hv) rfl)
      have h4 : ∑ j, mirrorAt i v j = ∑ j, v j - gridProduct (Pi.single i 1) v := by
        simp [mirrorAt, Finset.sum_sub_distrib, Pi.single_apply]
      have h5 : ∑ j, mirrorAt i v j ≤ 240 * gridProduct v v := by
        have h6 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => entry_le (mirrorAt i v) j
        rw [mirror_product] at h6
        simp at h6
        linarith
      rw [mirror_product]
      omega

/-- These mirrors carry the charges along. -/
private theorem smaller_mirror {k : Fin 5} {i : Fin 8} (hi : (i : ℕ) < k + 4) {v : Fin 8 → ℤ} (h : CarriesSmaller k v) :
    CarriesSmaller k (mirrorAt i v) := by
  obtain ⟨s, h0, h1, h2, h3⟩ := h
  have h4 : (gridStrings.filter (OnSmallerGrid k)).val.map (mirrorAt i) =
      (gridStrings.filter (OnSmallerGrid k)).val := by
    have h5 : (gridStrings.filter (OnSmallerGrid k)).map
        ⟨mirrorAt i, Function.Involutive.injective (mirror_twice i)⟩ = gridStrings.filter (OnSmallerGrid k) := by
      ext r
      rw [Finset.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [Finset.mem_filter, mem_gridStrings] at ha ⊢
        exact ⟨(mirror_product i a a).trans ha.1, below_mirror hi ha.2⟩
      · intro hr
        refine ⟨mirrorAt i r, ?_, mirror_twice i r⟩
        rw [Finset.mem_filter, mem_gridStrings] at hr ⊢
        exact ⟨(mirror_product i r r).trans hr.1, below_mirror hi hr.2⟩
    exact congrArg Finset.val h5
  refine ⟨fun j => mirrorAt i (s j), fun j => below_mirror hi (h0 j), fun j l => by
    rw [mirror_product]; exact h1 j l, fun j => by rw [mirror_product]; exact h2 j, ?_⟩
  rw [← h3]
  conv_rhs => rw [← h4, Multiset.map_map]
  refine Multiset.map_congr rfl fun r _ => ?_
  simp only [Function.comp, mirror_flip]

/-- The light number `3` of each grid has the charges of `CarriesSmaller`. -/
private theorem smaller_hyper (k : Fin 5) : CarriesSmaller k (gridLight k 3) :=
  ⟨![Pi.single 0 1, Pi.single 2 1, Pi.single 1 1], by revert k; decide +kernel, by decide +kernel,
    by revert k; decide +kernel, smaller_table k⟩

/-- So has the light number `2` of the smallest grid. -/
private theorem other_hyper : CarriesSmaller 0 (gridLight 0 2) :=
  ⟨![Pi.single 1 1, Pi.single 3 1, Pi.single 0 1], by decide +kernel, by decide +kernel, by decide +kernel, other_table⟩

/-- Under a light of its grid a vector has `5 - k` times one of its entries as its charge. -/
private theorem smaller_product {k : Fin 5} {i : Fin 8} (hi : (i : ℕ) < k + 4) {x : Fin 8 → ℤ}
    (hx : OnSmallerGrid k x) :
    gridProduct x (gridLight k i) = (5 - (k : ℤ)) * x i := by
  rw [product_sum, Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h,
    (smaller_facts k i hi).2.1 i hi, ite_eq_left rfl, mul_comm]
  by_cases h : (j : ℕ) < k + 4
  · rw [(smaller_facts k i hi).2.1 j h, ite_eq_right hj, mul_zero]
  · rw [hx j (by omega), zero_mul]

/-- For every vector `u` of a smaller grid that is not zero there is a light of this grid that has a positive product
with `u` and is felt only by strings of the grid that also feel `u`. Its product with itself is bounded, and if it
reaches the bound, it has the charges of `CarriesSmaller`. -/
private theorem smaller_between {k : Fin 5} {u : Fin 8 → ℤ} (hu : OnSmallerGrid k u) (hu0 : u ≠ 0) :
    ∃ v : Fin 8 → ℤ, OnSmallerGrid k v ∧
      (∀ r, gridProduct r r = 2 → OnSmallerGrid k r → gridProduct r u = 0 → gridProduct r v = 0) ∧ 0 < gridProduct u v ∧
      (∀ x, OnSmallerGrid k x → 5 - (k : ℤ) ∣ gridProduct x v) ∧
      gridProduct v v ≤ 6 * (k + 1) * (5 - (k : ℤ)) ∧
      (gridProduct v v = 6 * (k + 1) * (5 - (k : ℤ)) → CarriesSmaller k v) := by
  revert hu0
  refine by_smaller_mirrors (k := k) (P := fun u => u ≠ 0 → ∃ v : Fin 8 → ℤ, OnSmallerGrid k v ∧
      (∀ r, gridProduct r r = 2 → OnSmallerGrid k r → gridProduct r u = 0 → gridProduct r v = 0) ∧ 0 < gridProduct u v ∧
      (∀ x, OnSmallerGrid k x → 5 - (k : ℤ) ∣ gridProduct x v) ∧
      gridProduct v v ≤ 6 * (k + 1) * (5 - (k : ℤ)) ∧
      (gridProduct v v = 6 * (k + 1) * (5 - (k : ℤ)) → CarriesSmaller k v))
    (fun u hu hc hu0 => ?_) (fun i hi u h hu => ?_) hu
  · obtain ⟨i, hi, hi'⟩ : ∃ i : Fin 8, (i : ℕ) < k + 4 ∧ gridProduct (Pi.single i 1) u ≠ 0 := by
      by_contra h
      push Not at h
      have h1 : gridProduct u u = 0 := by
        rw [product_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases h2 : (i : ℕ) < k + 4
        · rw [h i h2, mul_zero]
        · rw [hu i (by omega), zero_mul]
      have h2 := product_pos hu0
      omega
    obtain ⟨f1, f2, f3, f4, f5⟩ := smaller_facts k i hi
    refine ⟨gridLight k i, f1, fun r hr hr' h => ?_, ?_, fun x hx => ?_, f4, fun h => ?_⟩
    · rw [smaller_product hi hr']
      rw [product_sum] at h
      have h0 : ∀ j, 0 ≤ gridProduct (Pi.single j 1) u ∨ r j = 0 := fun j => by
        by_cases h2 : (j : ℕ) < k + 4
        · exact Or.inl (hc j h2)
        · exact Or.inr (hr' j (by omega))
      have h1 : ∀ j, r j * gridProduct (Pi.single j 1) u = 0 := by
        rcases string_sign hr with h1 | h1
        · exact fun j => (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by
            rcases h0 j with h3 | h3
            · exact mul_nonneg (h1 j) h3
            · rw [h3, zero_mul]).1 h j (Finset.mem_univ j)
        · exact fun j => (Finset.sum_eq_zero_iff_of_nonpos fun j _ => by
            rcases h0 j with h3 | h3
            · exact mul_nonpos_of_nonpos_of_nonneg (h1 j) h3
            · rw [h3, zero_mul]).1 h j (Finset.mem_univ j)
      rw [(mul_eq_zero.1 (h1 i)).resolve_right hi', mul_zero]
    · rw [product_comm, product_sum]
      refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, mul_pos (f3 i hi) ((hc i hi).lt_of_ne' hi')⟩
      by_cases h2 : (j : ℕ) < k + 4
      · exact mul_nonneg (f3 j h2).le (hc j h2)
      · rw [f1 j (by omega), zero_mul]
    · exact ⟨x i, smaller_product hi hx⟩
    · rcases f5 h with rfl | ⟨rfl, rfl⟩
      · exact smaller_hyper k
      · exact other_hyper
  · obtain ⟨v, h0, h1, h2, h3, h4, h5⟩ := h fun h0 => hu (by
      rw [← mirror_twice i u, h0]
      simp [mirrorAt, product_eq])
    refine ⟨mirrorAt i v, below_mirror hi h0, fun r hr hr' h => ?_, ?_, fun x hx => ?_, ?_, fun h => ?_⟩
    · rw [mirror_flip]
      exact h1 _ (by rw [mirror_product]; exact hr) (below_mirror hi hr') (by rw [mirror_product]; exact h)
    · rw [mirror_flip]
      exact h2
    · rw [mirror_flip]
      exact h3 _ (below_mirror hi hx)
    · rw [mirror_product]
      exact h4
    · rw [mirror_product] at h
      exact smaller_mirror hi (h5 h)

/-- The stacks and the fields that belong to the smallest size on the grid number `k`. There are strings `s` of a stack
of three and of a stack of two on this grid that do not feel `y`. Every vector `r` of the grid has a whole number `c r`
as its charge: its product with `y` is `c r` times that of `y` with itself. And the charges of the strings of this grid
under `s` and `y` are exactly those of `matterOnGrid`, of their mirror images and of `carriersOnGrid`. -/
def SmallestOnGrid (k : Fin 5) (y : Fin 8 → ℚ) : Prop :=
  ∃ (s : Fin 3 → Fin 8 → ℤ) (c : (Fin 8 → ℤ) → ℤ), (∀ i, OnSmallerGrid k (s i)) ∧
    (∀ i j, gridProduct (s i) (s j) = threeAndTwo i j) ∧ (∀ i, gridProduct (fun j => (s i j : ℚ)) y = 0) ∧
    (∀ r, OnSmallerGrid k r → gridProduct (fun j => (r j : ℚ)) y = c r * gridProduct y y) ∧
    (gridStrings.filter (OnSmallerGrid k)).val.map (fun r => (gridProduct r (s 0), gridProduct r (s 1),
      gridProduct r (s 2), c r)) = matterOnGrid k + (matterOnGrid k).map (fun c => -c) + carriersOnGrid k

/-- The five smallest sizes by one formula. -/
private theorem smallest_sizes (k : Fin 5) : smallestSize k * (6 * ((k : ℚ) + 1)) = 5 - (k : ℚ) := by
  fin_cases k <;> simp [smallestSize] <;> norm_num

/-- The largest entry of the light number `3`. -/
private theorem branch_entry : ∀ k : Fin 5, gridLight k 3 3 = 6 * (k + 1) := by decide

/-- A light that reaches the bound, divided by `6 (k + 1)`, has the smallest size. -/
private theorem smaller_given {k : Fin 5} {v : Fin 8 → ℤ} (h1 : CarriesSmaller k v)
    (h2 : ∀ x, OnSmallerGrid k x → 5 - (k : ℤ) ∣ gridProduct x v)
    (h3 : gridProduct v v = 6 * (k + 1) * (5 - (k : ℤ))) :
    gridProduct ((1 / (6 * ((k : ℚ) + 1))) • fun i => (v i : ℚ)) ((1 / (6 * ((k : ℚ) + 1))) • fun i => (v i : ℚ)) =
        smallestSize k ∧
      SmallestOnGrid k ((1 / (6 * ((k : ℚ) + 1))) • fun i => (v i : ℚ)) := by
  have b0 : (0 : ℚ) < 6 * ((k : ℚ) + 1) := by positivity
  have hk : (k : ℤ) < 5 := by have := k.2; omega
  have size : gridProduct ((1 / (6 * ((k : ℚ) + 1))) • fun i => (v i : ℚ))
      ((1 / (6 * ((k : ℚ) + 1))) • fun i => (v i : ℚ)) = smallestSize k := by
    rw [product_smul, product_smul_right, product_cast, h3, ← mul_left_inj' b0.ne', smallest_sizes]
    push_cast
    field_simp
  obtain ⟨s, h0, h4, h5, h6⟩ := h1
  refine ⟨size, s, fun r => gridProduct r v / (5 - (k : ℤ)), h0, h4, fun i => ?_, fun r hr => ?_, ?_⟩
  · rw [product_smul_right, product_cast, h5, Int.cast_zero, mul_zero]
  · obtain ⟨c, hc⟩ := h2 r hr
    have h7 : gridProduct r v / (5 - (k : ℤ)) = c := by
      rw [hc]
      exact Int.mul_ediv_cancel_left _ (by omega)
    change _ = ((gridProduct r v / (5 - (k : ℤ)) : ℤ) : ℚ) * _
    rw [h7, size, product_smul_right, product_cast, hc, ← mul_left_inj' b0.ne', mul_assoc (c : ℚ), smallest_sizes]
    push_cast
    field_simp
  · have h7 := congrArg (Multiset.map fun c : ℤ × ℤ × ℤ × ℤ => (c.1, c.2.1, c.2.2.1, c.2.2.2 / (5 - (k : ℤ)))) h6
    rw [Multiset.map_map, Multiset.map_map] at h7
    refine h7.trans ((Multiset.map_congr rfl fun c _ => ?_).trans (Multiset.map_id _))
    simp only [Function.comp, id]
    rw [Int.mul_ediv_cancel_left _ (by omega)]

/-- **On the grids `A₄`, `D₅`, `E₆` and `E₇` the smallest light leaves stacks of three and two branes as well, but only
`E₈` has all five kinds of fields of a family.** Take only strings and vectors of the grid number `k` (`OnSmallerGrid`).
What is left of a vector beside such strings is zero or has at least the size `smallestSize k`, that is `5/6`, `1/3`,
`1/6`, `1/12` and `1/30` on the five grids. The smallest size is reached. Wherever it is reached, the strings of the
grid have the charges listed in `SmallestOnGrid`. The charges under the light are counted in units of the smallest one
and then read as `6Y`. On `A₄` only the charges of the quark doublet occur, on `D₅` those of the down-type antiquark
come in, on `E₆` those of the lepton doublet, on `E₇` those of the up-type antiquark, and on `E₈` those of the positron
and of one further kind. -/
theorem smallest_light_on_smaller_grids (k : Fin 5) :
    (∃ T x y, T ⊆ gridStrings ∧ (∀ r ∈ T, OnSmallerGrid k r) ∧ OnSmallerGrid k x ∧ LeftOver T x y ∧
        gridProduct y y = smallestSize k) ∧
      ∀ (T : Finset (Fin 8 → ℤ)) (x : Fin 8 → ℤ) (y : Fin 8 → ℚ), T ⊆ gridStrings → (∀ r ∈ T, OnSmallerGrid k r) →
        OnSmallerGrid k x → LeftOver T x y → y ≠ 0 →
          smallestSize k ≤ gridProduct y y ∧ (gridProduct y y = smallestSize k → SmallestOnGrid k y) := by
  have b0 : (0 : ℚ) < 6 * ((k : ℚ) + 1) := by positivity
  have hk : (k : ℤ) < 5 := by have := k.2; omega
  have a0 : (0 : ℚ) < 5 - (k : ℚ) := by exact_mod_cast (show (0 : ℤ) < 5 - (k : ℤ) by omega)
  constructor
  · have h3 : ((3 : Fin 8) : ℕ) < k + 4 := by change 3 < _; omega
    obtain ⟨f1, f2, -, -, -⟩ := smaller_facts k 3 h3
    have f6 := branch_entry k
    have f7 : gridProduct (gridLight k 3) (gridLight k 3) = 6 * (k + 1) * (5 - (k : ℤ)) := by
      rw [smaller_product h3 f1, f6]
      ring
    refine ⟨(Finset.univ.filter fun j : Fin 8 => (j : ℕ) < k + 4 ∧ j ≠ 3).image fun j => Pi.single j 1, Pi.single 3 1,
      (1 / (6 * ((k : ℚ) + 1))) • fun i => (gridLight k 3 i : ℚ), ?_, ?_, ?_, ⟨?_, ?_⟩,
      (smaller_given (smaller_hyper k) (fun x hx => ⟨x 3, smaller_product h3 hx⟩) f7).1⟩
    · intro r hr
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hr
      exact (mem_gridStrings _).2 (single_two j)
    · intro r hr i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hr
      rw [Finset.mem_filter] at hj
      exact Pi.single_eq_of_ne (fun h => by rw [h] at hi; omega) _
    · intro i hi
      exact Pi.single_eq_of_ne (fun h => by rw [h] at hi; change _ ≤ 3 at hi; omega) _
    · intro r hr
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hr
      rw [Finset.mem_filter] at hj
      rw [product_smul_right, product_cast, f2 j hj.2.1, ite_eq_right hj.2.2, Int.cast_zero, mul_zero]
    · have h1 : (fun i => ((Pi.single 3 1 : Fin 8 → ℤ) i : ℚ) -
          ((1 / (6 * ((k : ℚ) + 1))) • fun i => (gridLight k 3 i : ℚ)) i) =
          ∑ j ∈ Finset.univ.filter fun j : Fin 8 => (j : ℕ) < k + 4 ∧ j ≠ 3,
            (-(1 / (6 * ((k : ℚ) + 1)) * (gridLight k 3 j : ℚ))) • fun i => ((Pi.single j 1 : Fin 8 → ℤ) i : ℚ) := by
        funext i
        rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi : (i : ℕ) < k + 4 ∧ i ≠ 3
        · rw [Finset.sum_eq_single i (fun j _ hj => by
            rw [Pi.smul_apply, Pi.single_eq_of_ne hj.symm, Int.cast_zero, smul_zero]) fun h => absurd (by simp [hi]) h,
            Pi.single_eq_of_ne hi.2, Pi.smul_apply, Pi.single_eq_same]
          simp
        · rw [Finset.sum_eq_zero fun j hj => by
            rw [Finset.mem_filter] at hj
            rw [Pi.smul_apply, Pi.single_eq_of_ne (fun h => hi (by rw [h]; exact hj.2)), Int.cast_zero, smul_zero]]
          by_cases h3' : i = 3
          · subst h3'
            rw [Pi.single_eq_same, f6]
            push_cast
            field_simp
            ring
          · rw [Pi.single_eq_of_ne h3', f1 i (by omega)]
            simp
      rw [h1]
      exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨Pi.single j 1, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hj), rfl⟩)
  · intro T x y hT hT' hx h hy
    obtain ⟨N, hN, u, hu⟩ := cleared y
    have hu0 : u ≠ 0 := by
      rintro rfl
      refine hy (funext fun i => ?_)
      have h1 := congrFun hu i
      simp only [Pi.zero_apply, Int.cast_zero, Pi.smul_apply, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left hN.ne'
    have hy' : ∀ i : Fin 8, (k : ℕ) + 4 ≤ i → y i = 0 := fun i hi => by
      have h1 : (x i : ℚ) - y i = 0 := by
        refine Submodule.span_induction (p := fun z _ => z i = 0) ?_ rfl ?_ ?_ h.2
        · rintro _ ⟨r, hr, rfl⟩
          change (r i : ℚ) = 0
          rw [hT' r hr i hi, Int.cast_zero]
        · intro a b _ _ ha hb
          rw [Pi.add_apply, ha, hb, add_zero]
        · intro a b _ hb
          rw [Pi.smul_apply, hb, smul_zero]
      rw [hx i hi, Int.cast_zero, zero_sub, neg_eq_zero] at h1
      exact h1
    have hu' : OnSmallerGrid k u := fun i hi => by
      have h1 := congrFun hu i
      simp only [Pi.smul_apply, smul_eq_mul, hy' i hi, mul_zero] at h1
      exact_mod_cast h1
    obtain ⟨v, v0, h1, h2, h3, h4, h5⟩ := smaller_between hu' hu0
    have h6 : gridProduct (fun i => (x i : ℚ) - y i) (fun i => (v i : ℚ)) = 0 := by
      refine Submodule.span_induction (p := fun z _ => gridProduct z (fun i => (v i : ℚ)) = 0) ?_ ?_ ?_ ?_ h.2
      · rintro _ ⟨r, hr, rfl⟩
        have h7 : gridProduct (fun i => (u i : ℚ)) (fun i => (r i : ℚ)) = 0 := by
          rw [hu, product_smul, product_comm, h.1 r hr, mul_zero]
        rw [product_cast, Int.cast_eq_zero, product_comm] at h7
        change gridProduct (fun i => (r i : ℚ)) _ = 0
        rw [product_cast, h1 r ((mem_gridStrings r).1 (hT hr)) (hT' r hr) h7, Int.cast_zero]
      · simp [product_eq]
      · intro a b _ _ ha hb
        have h7 : gridProduct (a + b) (fun i => (v i : ℚ)) = gridProduct a (fun i => (v i : ℚ)) +
            gridProduct b (fun i => (v i : ℚ)) := by
          simp only [product_eq, Pi.add_apply]
          ring
        rw [h7, ha, hb, add_zero]
      · intro a b _ hb
        rw [product_smul, hb, mul_zero]
    obtain ⟨m, hm⟩ := h3 x hx
    have h7 : gridProduct y (fun i => (v i : ℚ)) = (5 - (k : ℚ)) * m := by
      have h8 : gridProduct (fun i => (x i : ℚ) - y i) (fun i => (v i : ℚ)) =
          gridProduct (fun i => (x i : ℚ)) (fun i => (v i : ℚ)) - gridProduct y (fun i => (v i : ℚ)) := by
        simp only [product_eq]
        ring
      rw [h8, product_cast, hm] at h6
      push_cast at h6
      linarith
    have h8 : 1 ≤ m := by
      have h9 : (0 : ℚ) < (gridProduct u v : ℤ) := by exact_mod_cast h2
      rw [← product_cast, hu, product_smul, h7] at h9
      have h10 : 0 < m := by exact_mod_cast (mul_pos_iff_of_pos_left a0).1 ((mul_pos_iff_of_pos_left hN).1 h9)
      omega
    have h8' : (1 : ℚ) ≤ m := by exact_mod_cast h8
    have h9 : (1 : ℚ) ≤ (m : ℚ) ^ 2 := one_le_pow₀ h8'
    have h10 := cauchy y fun i => (v i : ℚ)
    rw [h7, product_cast, mul_pow] at h10
    have h11 : ((gridProduct v v : ℤ) : ℚ) ≤ 6 * ((k : ℚ) + 1) * (5 - (k : ℚ)) := by exact_mod_cast h4
    have h12 := product_nonneg y
    have h13 := smallest_sizes k
    have h14 : (5 - (k : ℚ)) ^ 2 * (m : ℚ) ^ 2 ≤ gridProduct y y * (6 * ((k : ℚ) + 1) * (5 - (k : ℚ))) :=
      h10.trans (mul_le_mul_of_nonneg_left h11 h12)
    have h15 : (5 - (k : ℚ)) * (m : ℚ) ^ 2 ≤ gridProduct y y * (6 * ((k : ℚ) + 1)) := by
      refine le_of_mul_le_mul_right ?_ a0
      linarith
    have h16 : smallestSize k * (6 * ((k : ℚ) + 1)) ≤ gridProduct y y * (6 * ((k : ℚ) + 1)) := by
      rw [h13]
      nlinarith
    refine ⟨le_of_mul_le_mul_right h16 b0, fun h17 => ?_⟩
    have h18 : (m : ℚ) ^ 2 = 1 := by
      rw [h17, h13] at h15
      nlinarith
    have h19 : (m : ℚ) = 1 := by nlinarith
    have h20 : ((gridProduct v v : ℤ) : ℚ) = 6 * ((k : ℚ) + 1) * (5 - (k : ℚ)) := by
      refine le_antisymm h11 ?_
      rw [h18, h17, mul_one] at h10
      have h21 : (0 : ℚ) < smallestSize k := by
        by_contra h22
        nlinarith
      refine le_of_mul_le_mul_left ?_ h21
      calc smallestSize k * (6 * ((k : ℚ) + 1) * (5 - (k : ℚ)))
          = (smallestSize k * (6 * ((k : ℚ) + 1))) * (5 - (k : ℚ)) := by ring
        _ = (5 - (k : ℚ)) ^ 2 := by rw [h13]; ring
        _ ≤ _ := h10
    have h21 : gridProduct v v = 6 * (k + 1) * (5 - (k : ℤ)) := by exact_mod_cast h20
    obtain ⟨h22, h23⟩ := smaller_given (h5 h21) h3 h21
    have h24 : y = (1 / (6 * ((k : ℚ) + 1))) • fun i => (v i : ℚ) := by
      refine sub_eq_zero.1 (product_zero ?_)
      have h25 := product_sub y y (fun i => (v i : ℚ)) (fun i => (v i : ℚ)) (1 / (6 * ((k : ℚ) + 1)))
        (1 / (6 * ((k : ℚ) + 1)))
      have h26 : 1 / (6 * ((k : ℚ) + 1)) * (6 * ((k : ℚ) + 1)) = 1 := by field_simp
      have h27 : smallestSize k = (5 - (k : ℚ)) * (1 / (6 * ((k : ℚ) + 1))) := by
        rw [← h13]
        field_simp
      rw [h25, product_comm (fun i => (v i : ℚ)) y, h7, h19, product_cast, h20, h17, h27]
      linear_combination (5 - (k : ℚ)) * (1 / (6 * ((k : ℚ) + 1))) * h26
    rw [h24]
    exact h23

/-- The vectors of the grid that have the product zero with everything in `W`. If `W` is a set of strings, these are the
lights that are left over beside their forces. If `W` is this set of lights, they are the vectors that feel none of
them. -/
def atRightAngles (W : Set (Fin 8 → ℤ)) : AddSubgroup (Fin 8 → ℤ) where
  carrier := {x | ∀ w ∈ W, gridProduct w x = 0}
  zero_mem' := fun w _ => by simp [product_eq]
  add_mem' := fun {a b} ha hb w hw => by
    have h1 : gridProduct w (a + b) = gridProduct w a + gridProduct w b := by
      simp only [product_eq, Pi.add_apply]
      ring
    rw [h1, ha w hw, hb w hw, add_zero]
  neg_mem' := fun {a} ha w hw => by
    have h1 : gridProduct w (-a) = -gridProduct w a := by
      simp only [product_eq, Pi.neg_apply]
      ring
    rw [h1, ha w hw, neg_zero]

/-- The number of elements of the lock beside the strings `T`. It is the lock between the lights that are left over
beside `T` and the forces of all strings that feel none of these lights. The sums of such a light and of a vector that
feels no such light form a part of the grid, and the number says how many copies of this part fill the grid. That these
are as many as the lock has elements is known and not formalised. -/
noncomputable def lockSize (T : Set (Fin 8 → ℤ)) : ℕ :=
  (atRightAngles (atRightAngles T : Set (Fin 8 → ℤ)) ⊔ atRightAngles T).index

/-- When a vector is one of the strings that do not feel `u`. -/
private theorem mem_deaf {r u : Fin 8 → ℤ} :
    r ∈ (deafTo u : Set (Fin 8 → ℤ)) ↔ gridProduct r r = 2 ∧ gridProduct r u = 0 := by
  rw [Finset.mem_coe, deafTo, Finset.mem_filter, mem_gridStrings]

/-- Among the lights beside `T` there is one that is felt by every string that feels any of them. -/
private theorem loudest_light (T : Set (Fin 8 → ℤ)) : ∃ u ∈ atRightAngles T, ∀ r ∈ gridStrings, gridProduct r u = 0 →
    r ∈ atRightAngles (atRightAngles T : Set (Fin 8 → ℤ)) := by
  classical
  have key : ∀ A : Finset (Fin 8 → ℤ), (∀ r ∈ A, r ∉ atRightAngles (atRightAngles T : Set (Fin 8 → ℤ))) →
      ∃ u ∈ atRightAngles T, ∀ r ∈ A, gridProduct r u ≠ 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact fun _ => ⟨0, zero_mem _, by simp⟩
    | insert a A ha ih =>
      intro h
      obtain ⟨u, hu, h1⟩ := ih fun r hr => h r (Finset.mem_insert_of_mem hr)
      obtain ⟨w, hw, h3⟩ : ∃ w ∈ atRightAngles T, gridProduct a w ≠ 0 := by
        by_contra h4
        push Not at h4
        exact h a (Finset.mem_insert_self a A) fun w hw => by rw [product_comm]; exact h4 w hw
      have hN : ∀ r ∈ insert a A, |gridProduct r w| < ∑ r ∈ insert a A, |gridProduct r w| + 1 := fun r hr => by
        have := Finset.single_le_sum (f := fun r => |gridProduct r w|) (fun _ _ => abs_nonneg _) hr
        linarith
      obtain ⟨N, hN'⟩ : ∃ N, N = ∑ r ∈ insert a A, |gridProduct r w| + 1 := ⟨_, rfl⟩
      rw [← hN'] at hN
      refine ⟨N • u + w, add_mem (zsmul_mem hu N) hw, fun r hr h5 => ?_⟩
      rw [product_add_right, product_smul_right] at h5
      by_cases h7 : gridProduct r u = 0
      · rw [h7, mul_zero, zero_add] at h5
        rcases Finset.mem_insert.1 hr with rfl | h8
        · exact h3 h5
        · exact h1 r h8 h7
      · have h8 := hN r hr
        have h9 : |N * gridProduct r u| = |gridProduct r w| := by rw [eq_neg_of_add_eq_zero_left h5, abs_neg]
        have h10 : 1 ≤ |gridProduct r u| := Int.one_le_abs h7
        have h11 : 0 ≤ |gridProduct r w| := abs_nonneg _
        rw [abs_mul, abs_of_pos (by linarith : 0 < N)] at h9
        nlinarith
  obtain ⟨u, hu, h⟩ := key (gridStrings.filter fun r => r ∉ atRightAngles (atRightAngles T : Set (Fin 8 → ℤ)))
    fun r hr => (Finset.mem_filter.1 hr).2
  refine ⟨u, hu, fun r hr h1 => ?_⟩
  by_contra h2
  exact h r (Finset.mem_filter.2 ⟨hr, h2⟩) h1

/-- So the lights beside `T` are the lights beside all strings that do not feel one suitable vector. -/
private theorem same_lights {T : Set (Fin 8 → ℤ)} (hT : ∀ r ∈ T, r ∈ gridStrings) :
    ∃ u, atRightAngles T = atRightAngles (deafTo u : Set (Fin 8 → ℤ)) := by
  obtain ⟨u, hu, h⟩ := loudest_light T
  refine ⟨u, le_antisymm (fun w hw r hr => ?_) fun w hw r hr => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_deaf.1 hr
    rw [product_comm]
    exact h r ((mem_gridStrings r).2 h1) h2 w hw
  · exact hw r (mem_deaf.2 ⟨(mem_gridStrings r).1 (hT r hr), hu r hr⟩)

/-- A mirror as a symmetry of the grid. -/
private def mirrorMap (i : Fin 8) : (Fin 8 → ℤ) ≃+ (Fin 8 → ℤ) where
  toFun := mirrorAt i
  invFun := mirrorAt i
  left_inv := mirror_twice i
  right_inv := mirror_twice i
  map_add' x y := by
    simp only [mirrorAt, product_add_right, add_smul]
    abel

/-- Some of the eight strings that span the grid. -/
private def faceStrings (J : Finset (Fin 8)) : Set (Fin 8 → ℤ) := {r | ∃ i ∈ J, r = Pi.single i 1}

/-- Up to a symmetry of the grid, the lights beside the strings that do not feel `u` are the lights beside some of the
eight strings that span the grid. -/
private theorem lights_of_a_face (u : Fin 8 → ℤ) : ∃ σ : (Fin 8 → ℤ) ≃+ (Fin 8 → ℤ), ∃ J : Finset (Fin 8),
    (∀ x y, gridProduct (σ x) (σ y) = gridProduct x y) ∧
      atRightAngles (deafTo u : Set (Fin 8 → ℤ)) =
        (atRightAngles (faceStrings J)).map (σ : (Fin 8 → ℤ) →+ (Fin 8 → ℤ)) := by
  refine by_mirrors (P := fun u => ∃ σ : (Fin 8 → ℤ) ≃+ (Fin 8 → ℤ), ∃ J : Finset (Fin 8),
    (∀ x y, gridProduct (σ x) (σ y) = gridProduct x y) ∧
      atRightAngles (deafTo u : Set (Fin 8 → ℤ)) = (atRightAngles (faceStrings J)).map (σ : (Fin 8 → ℤ) →+ (Fin 8 → ℤ)))
    (fun u hu => ?_) (fun i u ih => ?_) u
  · refine ⟨AddEquiv.refl _, Finset.univ.filter fun i => gridProduct (Pi.single i 1) u = 0, fun _ _ => rfl, ?_⟩
    have h1 : (atRightAngles (faceStrings (Finset.univ.filter fun i => gridProduct (Pi.single i 1) u = 0))).map
        ((AddEquiv.refl (Fin 8 → ℤ) : (Fin 8 → ℤ) ≃+ (Fin 8 → ℤ)) : (Fin 8 → ℤ) →+ (Fin 8 → ℤ)) =
        atRightAngles (faceStrings (Finset.univ.filter fun i => gridProduct (Pi.single i 1) u = 0)) := by
      ext x
      simp
    rw [h1]
    refine le_antisymm (fun w hw r hr => ?_) fun w hw r hr => ?_
    · obtain ⟨i, hi, rfl⟩ := hr
      exact hw _ (mem_deaf.2 ⟨single_two i, (Finset.mem_filter.1 hi).2⟩)
    · obtain ⟨h0, h2⟩ := mem_deaf.1 hr
      rw [product_sum]
      rw [product_sum] at h2
      have h3 : ∀ j, r j * gridProduct (Pi.single j 1) u = 0 := by
        rcases string_sign h0 with h3 | h3
        · exact fun j => (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (h3 j) (hu j)).1 h2 j
            (Finset.mem_univ j)
        · exact fun j => (Finset.sum_eq_zero_iff_of_nonpos fun j _ =>
            mul_nonpos_of_nonpos_of_nonneg (h3 j) (hu j)).1 h2 j (Finset.mem_univ j)
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases mul_eq_zero.1 (h3 j) with h4 | h4
      · rw [h4, zero_mul]
      · rw [hw _ ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, h4⟩, rfl⟩, mul_zero]
  · obtain ⟨σ, J, h1, h2⟩ := ih
    refine ⟨σ.trans (mirrorMap i), J, fun x y => ?_, ?_⟩
    · change gridProduct (mirrorAt i (σ x)) (mirrorAt i (σ y)) = _
      rw [mirror_product, h1]
    · have h3 : atRightAngles (deafTo u : Set (Fin 8 → ℤ)) =
          (atRightAngles (deafTo (mirrorAt i u) : Set (Fin 8 → ℤ))).map (mirrorMap i : (Fin 8 → ℤ) →+ (Fin 8 → ℤ)) := by
        ext w
        rw [AddSubgroup.mem_map]
        constructor
        · intro hw
          refine ⟨mirrorAt i w, fun r hr => ?_, mirror_twice i w⟩
          obtain ⟨h4, h5⟩ := mem_deaf.1 hr
          rw [mirror_flip]
          exact hw _ (mem_deaf.2 ⟨by rw [mirror_product]; exact h4, by rw [← mirror_flip]; exact h5⟩)
        · rintro ⟨w, hw, rfl⟩ r hr
          obtain ⟨h4, h5⟩ := mem_deaf.1 hr
          change gridProduct r (mirrorAt i w) = 0
          rw [mirror_flip]
          exact hw _ (mem_deaf.2 ⟨by rw [mirror_product]; exact h4, by rw [mirror_product]; exact h5⟩)
      rw [h3, h2, AddSubgroup.map_map]
      rfl

/-- The determinant, expanded along the first row, zeros left out. This form can be evaluated quickly. -/
private def rowDet : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n + 1, M => ∑ j : Fin (n + 1),
      if M 0 j = 0 then 0 else (-1) ^ (j : ℕ) * M 0 j * rowDet n (M.submatrix Fin.succ j.succAbove)

/-- It is the determinant. -/
private theorem rowDet_eq : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ), rowDet n M = M.det
  | 0, M => by simp [rowDet]
  | n + 1, M => by
    rw [rowDet, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rowDet_eq n]
    split_ifs with h
    · rw [h]; ring
    · rfl

/-- The table of the products of some of the eight strings, filled up with ones. -/
private def faceTable (J : Finset (Fin 8)) : Matrix (Fin 8) (Fin 8) ℤ :=
  fun i j => if j ∈ J then gridProduct (Pi.single i 1) (Pi.single j 1) else if i = j then 1 else 0

/-- The largest number of elements of the lock beside zero, one, two and up to eight independent lights. -/
def largestLock : Fin 9 → ℕ := ![1, 30, 36, 24, 16, 8, 4, 2, 1]

/-- The determinants of all `256` choices among the eight strings, checked by computation. They are positive, for each
number of lights at most as large as `largestLock` says, and `36` for two choices only. -/
private theorem face_locks : ∀ J : Finset (Fin 8), 0 < rowDet 8 (faceTable J) ∧
    (∀ k : Fin 9, Jᶜ.card = k → rowDet 8 (faceTable J) ≤ largestLock k) ∧
      (rowDet 8 (faceTable J) = 36 → J = {0, 1, 2, 4, 6, 7} ∨ J = {0, 1, 2, 4, 5, 7}) := by
  decide +kernel

/-- For each number of lights a choice of strings with the largest determinant. -/
private def largestFace : Fin 9 → Finset (Fin 8) :=
  ![Finset.univ, {0, 1, 2, 4, 5, 6, 7}, {0, 1, 2, 4, 5, 7}, {0, 1, 2, 4, 6}, {0, 1, 4, 6}, {0, 1, 4}, {0, 1}, {0}, ∅]

/-- These choices reach the numbers of `largestLock`. -/
private theorem face_locks_reached : ∀ k : Fin 9, (largestFace k)ᶜ.card = k ∧
    rowDet 8 (faceTable (largestFace k)) = largestLock k := by
  decide +kernel

/-- No determinant is larger than `36`. -/
private theorem face_bound (J : Finset (Fin 8)) : rowDet 8 (faceTable J) ≤ 36 := by
  have h : Jᶜ.card < 9 := Nat.lt_succ_of_le (Finset.card_le_univ _)
  refine ((face_locks J).2.1 ⟨_, h⟩ rfl).trans ?_
  exact_mod_cast (by decide : ∀ k : Fin 9, largestLock k ≤ 36) _

/-- The whole-number sums of the columns of a table form a part of the grid, and as many copies of it fill the grid as
the determinant says. -/
private theorem index_of_range {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (h : A.det ≠ 0) :
    (A.mulVecLin.toAddMonoidHom.range).index = A.det.natAbs := by
  have inj : Function.Injective A.mulVecLin.toAddMonoidHom := by
    rw [injective_iff_map_eq_zero]
    exact fun v hv => Matrix.eq_zero_of_mulVec_eq_zero h hv
  rw [AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin n)) _
    ((Pi.basisFun ℤ (Fin n)).map (AddMonoidHom.ofInjective inj).toIntLinearEquiv), Pi.basisFun_det]
  congr 1
  rw [← Matrix.det_transpose]
  change Matrix.det _ = Matrix.det _
  congr 1
  ext i j
  change (A.mulVec (Pi.basisFun ℤ (Fin n) i)) j = A.transpose i j
  simp

/-- The chosen strings and the lights that belong to the others, as the columns of a table. -/
private def faceColumns (J : Finset (Fin 8)) : Matrix (Fin 8) (Fin 8) ℤ :=
  fun i j => if j ∈ J then (Pi.single j 1 : Fin 8 → ℤ) i else lightOf j i

/-- The products of the eight strings with these columns. -/
private theorem face_product (J : Finset (Fin 8)) :
    faceTable Finset.univ * faceColumns J = faceTable J := by
  ext i j
  have h1 : (faceTable Finset.univ * faceColumns J) i j =
      gridProduct (Pi.single i 1) (fun k => faceColumns J k j) := by
    rw [product_comm, product_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [faceTable, ite_eq_left (Finset.mem_univ k), product_comm, mul_comm]
  rw [h1]
  by_cases hj : j ∈ J
  · have h2 : (fun k => faceColumns J k j) = Pi.single j 1 := funext fun k => by simp [faceColumns, hj]
    rw [h2]
    simp [faceTable, hj]
  · have h2 : (fun k => faceColumns J k j) = lightOf j := funext fun k => by simp [faceColumns, hj]
    rw [h2, product_light]
    simp [faceTable, hj, Pi.single_apply, eq_comm]

/-- The determinant of these columns. -/
private theorem face_det (J : Finset (Fin 8)) : (faceColumns J).det = rowDet 8 (faceTable J) := by
  have h1 : (faceTable Finset.univ).det = 1 := by
    rw [← rowDet_eq]
    decide +kernel
  rw [rowDet_eq, ← face_product J, Matrix.det_mul, h1, one_mul]

/-- A light beside the chosen strings has the product zero with each of them. -/
private theorem right_face (J : Finset (Fin 8)) (w : Fin 8 → ℤ) :
    w ∈ atRightAngles (faceStrings J) ↔ ∀ i ∈ J, gridProduct (Pi.single i 1) w = 0 :=
  ⟨fun h i hi => h _ ⟨i, hi, rfl⟩, by rintro h _ ⟨i, hi, rfl⟩; exact h i hi⟩

/-- A vector feels none of the lights beside the chosen strings exactly if only the chosen strings occur in it. -/
private theorem right_right_face (J : Finset (Fin 8)) (x : Fin 8 → ℤ) :
    x ∈ atRightAngles (atRightAngles (faceStrings J) : Set (Fin 8 → ℤ)) ↔ ∀ i ∉ J, x i = 0 := by
  constructor
  · intro h i hi
    have h1 := h (lightOf i) ((right_face J _).2 fun j hj => by
      rw [product_light, Pi.single_eq_of_ne (show i ≠ j from fun h2 => hi (by rw [h2]; exact hj))])
    rwa [product_comm, product_light] at h1
  · intro h w hw
    rw [product_comm, product_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ J
    · rw [(right_face J w).1 hw i hi, mul_zero]
    · rw [h i hi, zero_mul]

/-- The columns span exactly the sums that `lockSize` speaks of. -/
private theorem face_reach (J : Finset (Fin 8)) :
    atRightAngles (atRightAngles (faceStrings J) : Set (Fin 8 → ℤ)) ⊔ atRightAngles (faceStrings J) =
      (faceColumns J).mulVecLin.toAddMonoidHom.range := by
  refine le_antisymm (sup_le (fun x hx => ?_) fun w hw => ?_) ?_
  · refine ⟨x, funext fun i => ?_⟩
    change ((faceColumns J).mulVec x) i = x i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · by_cases hi : i ∈ J
      · simp [faceColumns, hi]
      · rw [(right_right_face J x).1 hx i hi, mul_zero]
    · intro k _ hk
      by_cases hk' : k ∈ J
      · simp [faceColumns, hk', hk.symm]
      · rw [(right_right_face J x).1 hx k hk', mul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  · refine ⟨fun j => gridProduct (Pi.single j 1) w, funext fun i => ?_⟩
    change ((faceColumns J).mulVec fun j => gridProduct (Pi.single j 1) w) i = w i
    rw [Matrix.mulVec, dotProduct, entry_eq w i]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J
    · rw [(right_face J w).1 hw j hj, mul_zero, mul_zero]
    · simp [faceColumns, hj, light_symm i j]
  · rintro _ ⟨c, rfl⟩
    change (faceColumns J).mulVec c ∈ _
    have h1 : (faceColumns J).mulVec c = ∑ j, c j • fun i => faceColumns J i j := funext fun i => by
      rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [h1]
    refine sum_mem fun j _ => zsmul_mem ?_ (c j)
    by_cases hj : j ∈ J
    · refine AddSubgroup.mem_sup_left ((right_right_face J _).2 fun i hi => ?_)
      simp [faceColumns, hj, show i ≠ j from fun h => hi (h ▸ hj)]
    · refine AddSubgroup.mem_sup_right ((right_face J _).2 fun i hi => ?_)
      have h2 : (fun k => faceColumns J k j) = lightOf j := funext fun k => by simp [faceColumns, hj]
      rw [h2, product_light, Pi.single_eq_of_ne (show j ≠ i from fun h => hj (by rw [h]; exact hi))]

/-- So the lock beside the chosen strings has as many elements as the determinant says. -/
private theorem face_lock (J : Finset (Fin 8)) : (lockSize (faceStrings J) : ℤ) = rowDet 8 (faceTable J) := by
  have h4 := (face_locks J).1
  rw [lockSize, face_reach, index_of_range _ (by rw [face_det]; exact h4.ne'), face_det]
  exact Int.natAbs_of_nonneg h4.le

/-- Up to a symmetry of the grid, every set of strings has the lights and the lock of some of the eight strings. -/
private theorem lock_of_a_face {T : Set (Fin 8 → ℤ)} (hT : ∀ r ∈ T, r ∈ gridStrings) :
    ∃ σ : (Fin 8 → ℤ) ≃+ (Fin 8 → ℤ), ∃ J : Finset (Fin 8), (∀ x y, gridProduct (σ x) (σ y) = gridProduct x y) ∧
      atRightAngles T = (atRightAngles (faceStrings J)).map (σ : (Fin 8 → ℤ) →+ (Fin 8 → ℤ)) ∧
      atRightAngles (atRightAngles T : Set (Fin 8 → ℤ)) =
        (atRightAngles (atRightAngles (faceStrings J) : Set (Fin 8 → ℤ))).map (σ : (Fin 8 → ℤ) →+ (Fin 8 → ℤ)) ∧
      (lockSize T : ℤ) = rowDet 8 (faceTable J) := by
  obtain ⟨u, hu⟩ := same_lights hT
  obtain ⟨σ, J, h1, h2⟩ := lights_of_a_face u
  rw [← hu] at h2
  have h3 : atRightAngles (atRightAngles T : Set (Fin 8 → ℤ)) =
      (atRightAngles (atRightAngles (faceStrings J) : Set (Fin 8 → ℤ))).map
        (σ : (Fin 8 → ℤ) →+ (Fin 8 → ℤ)) := by
    rw [h2]
    ext x
    rw [AddSubgroup.mem_map]
    constructor
    · intro hx
      refine ⟨σ.symm x, fun w hw => ?_, σ.apply_symm_apply x⟩
      rw [← h1, σ.apply_symm_apply]
      exact hx _ ⟨w, hw, rfl⟩
    · rintro ⟨x, hx, rfl⟩ _ ⟨w, hw, rfl⟩
      exact (h1 w x).trans (hx w hw)
  refine ⟨σ, J, h1, h2, h3, ?_⟩
  rw [← face_lock J, lockSize, h3, h2, ← AddSubgroup.map_sup, AddSubgroup.index_map_equiv, lockSize]

/-- The charges of the vector `r` under a stack of three and a stack of two, given by the strings `s`, and under the
light `v`. -/
def chargesUnder (s : Fin 3 → Fin 8 → ℤ) (v r : Fin 8 → ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (gridProduct r (s 0), gridProduct r (s 1), gridProduct r (s 2), gridProduct r v)

/-- The charges of a positron, an up-type antiquark and a quark doublet. Together they are a `10` of the group `SU(5)`.
-/
def tenCharges : Multiset (ℤ × ℤ × ℤ × ℤ) :=
  ((⟨[6], [], [], [-4], [1], []⟩ : Content).weights : Multiset (ℤ × ℤ × ℤ × ℤ))

/-- The charges of a lepton doublet and a down-type antiquark. Together they are a `5̄` of the group `SU(5)`. -/
def fiveCharges : Multiset (ℤ × ℤ × ℤ × ℤ) :=
  ((⟨[], [-3], [], [2], [], []⟩ : Content).weights : Multiset (ℤ × ℤ × ℤ × ℤ))

/-- The charges of the twenty strings that feel only one of two copies, under this copy: six belong to its stack of
three, two to its stack of two, and twelve have the charges of the `X` and `Y` particles of grand unification. -/
def oneCopyCharges : Multiset (ℤ × ℤ × ℤ × ℤ) :=
  {(2, -1, 0, 0), (-1, 2, 0, 0), (1, 1, 0, 0), (-2, 1, 0, 0), (1, -2, 0, 0), (-1, -1, 0, 0), (0, 0, 2, 0),
    (0, 0, -2, 0)} + ((⟨[], [], [], [], [-5], [5]⟩ : Content).weights : Multiset (ℤ × ℤ × ℤ × ℤ))

/-- The charges of the `240` strings under two copies of the forces of the Standard Model. Twenty strings feel only the
first copy, and twenty feel only the second. The other `200` feel both. Up to mirror images they have the charges of a
field of `tenCharges` under one copy and those of a field of `fiveCharges` under the other. -/
def twoCopyCharges : Multiset ((ℤ × ℤ × ℤ × ℤ) × ℤ × ℤ × ℤ × ℤ) :=
  oneCopyCharges.map (fun c => (c, 0)) + oneCopyCharges.map (fun c => (0, c)) +
    (tenCharges ×ˢ fiveCharges + fiveCharges ×ˢ tenCharges.map fun c => -c) +
      (tenCharges ×ˢ fiveCharges + fiveCharges ×ˢ tenCharges.map fun c => -c).map fun c => -c

/-- The strings of the stacks of the first copy. -/
private def faceA : Fin 3 → Fin 8 → ℤ := ![Pi.single 0 1, Pi.single 2 1, Pi.single 1 1]
/-- The strings of the stacks of the second copy, for the first of the two choices with `36`. -/
private def faceB : Fin 3 → Fin 8 → ℤ := ![Pi.single 6 1, Pi.single 7 1, Pi.single 4 1]
/-- The strings of the stacks of the second copy, for the second choice. -/
private def faceC : Fin 3 → Fin 8 → ℤ := ![Pi.single 4 1, Pi.single 5 1, Pi.single 7 1]
/-- The hypercharge of the second copy, for the first choice. -/
private def lightB : Fin 8 → ℤ := ![0, 0, 0, 0, 3, 6, 4, 2]
/-- The hypercharge of the second copy, for the second choice. -/
private def lightC : Fin 8 → ℤ := ![0, 0, 0, 0, -2, -4, -6, -3]

/-- The charges of the `240` strings for the first choice, checked by computation. -/
private theorem copies_table_B : gridStrings.val.map
    (fun r => (chargesUnder faceA (lightOf 3) r, chargesUnder faceB lightB r)) = twoCopyCharges := by decide +kernel

/-- The charges of the `240` strings for the second choice, checked by computation. -/
private theorem copies_table_C : gridStrings.val.map
    (fun r => (chargesUnder faceA (lightOf 3) r, chargesUnder faceC lightC r)) = twoCopyCharges := by decide +kernel

/-- The light of the second copy acts as hypercharge, for the first choice. -/
private theorem hypercharge_B : CarriesHypercharge lightB :=
  ⟨![Pi.single 6 1, Pi.single 7 1, Pi.single 4 1, Pi.single 0 1, Pi.single 2 1, ![-2, -3, -4, -5, -4, -3, -2, -1],
    Pi.single 1 1], by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The light of the second copy acts as hypercharge, for the second choice. -/
private theorem hypercharge_C : CarriesHypercharge lightC :=
  ⟨![Pi.single 4 1, Pi.single 5 1, Pi.single 7 1, Pi.single 0 1, Pi.single 2 1, ![-2, -3, -4, -5, -4, -3, -2, -1],
    Pi.single 1 1], by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Beside the strings `T` the forces are those of the Standard Model twice. The strings `s` belong to a stack of three
and a stack of two, the strings `t` to another two such stacks, and they have the product zero with each other. There
are no further forces: every vector that feels none of the lights beside `T` is a sum of these six strings and their
opposites. The vectors `v` and `w` are two of these lights with the product zero. Each acts as hypercharge, `v` for the
first copy and `w` for the second. The strings have the charges of `twoCopyCharges`. And the charges of all vectors of
the grid are exactly those that obey the lock of six for each copy and one more condition: the hypercharge number of the
second copy is twice that of the first, up to a multiple of five. -/
def TwoCopies (T : Set (Fin 8 → ℤ)) (s t : Fin 3 → Fin 8 → ℤ) (v w : Fin 8 → ℤ) : Prop :=
  ((∀ i j, gridProduct (s i) (s j) = threeAndTwo i j) ∧ (∀ i j, gridProduct (t i) (t j) = threeAndTwo i j) ∧
      ∀ i j, gridProduct (s i) (t j) = 0) ∧
    atRightAngles (atRightAngles T : Set (Fin 8 → ℤ)) = AddSubgroup.closure (Set.range s ∪ Set.range t) ∧
    (v ∈ atRightAngles T ∧ w ∈ atRightAngles T ∧ gridProduct v w = 0 ∧ CarriesHypercharge v ∧ CarriesHypercharge w) ∧
    gridStrings.val.map (fun r => (chargesUnder s v r, chargesUnder t w r)) = twoCopyCharges ∧
    ∀ c d : Fin 4 → ℤ, (∃ x : Fin 8 → ℤ,
        c = ![gridProduct x (s 0), gridProduct x (s 1), gridProduct x (s 2), gridProduct x v] ∧
          d = ![gridProduct x (t 0), gridProduct x (t 1), gridProduct x (t 2), gridProduct x w]) ↔
      c ∈ lockCharges 6 ∧ d ∈ lockCharges 6 ∧ 5 ∣ d 3 - 2 * c 3

/-- There is a vector with any given whole numbers as its products with the eight strings. -/
private theorem with_products (g : Fin 8 → ℤ) : ∃ x : Fin 8 → ℤ, (∀ i, gridProduct x (Pi.single i 1) = g i) ∧
    ∀ k, x k = ∑ i, lightOf k i * g i := by
  refine ⟨fun k => ∑ i, lightOf k i * g i, fun i => ?_, fun k => rfl⟩
  simp only [product_eq, lightOf, Fin.sum_univ_eight]
  fin_cases i <;> simp <;> ring

/-- A vector that feels none of the lights beside the chosen strings is a sum of these strings and their opposites. -/
private theorem face_closure (J : Finset (Fin 8)) : atRightAngles (atRightAngles (faceStrings J) : Set (Fin 8 → ℤ)) =
    AddSubgroup.closure (faceStrings J) := by
  refine le_antisymm (fun x hx => ?_) ((AddSubgroup.closure_le _).2 fun r hr w hw => ?_)
  · rw [← Finset.univ_sum_single x]
    refine sum_mem fun i _ => ?_
    by_cases hi : i ∈ J
    · have h1 : (Pi.single i (x i) : Fin 8 → ℤ) = x i • Pi.single i 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [h1]
      exact zsmul_mem (AddSubgroup.subset_closure (show Pi.single i 1 ∈ faceStrings J from ⟨i, hi, rfl⟩)) _
    · rw [(right_right_face J x).1 hx i hi, Pi.single_zero]
      exact zero_mem _
  · rw [product_comm]
    exact hw r hr

/-- The six strings of the first choice. -/
private theorem faceB_strings : faceStrings {0, 1, 2, 4, 6, 7} = Set.range faceA ∪ Set.range faceB := by
  ext r
  simp only [faceStrings, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, Set.mem_union, Set.mem_range,
    Fin.exists_fin_succ, IsEmpty.exists_iff, faceA, faceB, exists_eq_or_imp, exists_eq_left]
  simp [eq_comm]
  tauto

/-- The six strings of the second choice. -/
private theorem faceC_strings : faceStrings {0, 1, 2, 4, 5, 7} = Set.range faceA ∪ Set.range faceC := by
  ext r
  simp only [faceStrings, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, Set.mem_union, Set.mem_range,
    Fin.exists_fin_succ, IsEmpty.exists_iff, faceA, faceC, exists_eq_or_imp, exists_eq_left]
  simp [eq_comm]
  tauto

/-- The first choice gives two copies. -/
private theorem copies_B : TwoCopies (faceStrings {0, 1, 2, 4, 6, 7}) faceA faceB (lightOf 3) lightB := by
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_, ⟨?_, ?_, by decide +kernel, hypercharge_light,
    hypercharge_B⟩, copies_table_B, fun c d => ⟨?_, ?_⟩⟩
  · rw [face_closure, faceB_strings]
  · exact (right_face _ _).2 (by decide +kernel)
  · exact (right_face _ _).2 (by decide +kernel)
  · rintro ⟨x, rfl, rfl⟩
    change (6 : ℤ) ∣ gridProduct x (lightOf 3) - 3 * gridProduct x (Pi.single 1 1) +
      2 * (gridProduct x (Pi.single 0 1) - gridProduct x (Pi.single 2 1)) ∧
      (6 : ℤ) ∣ gridProduct x lightB - 3 * gridProduct x (Pi.single 4 1) +
        2 * (gridProduct x (Pi.single 6 1) - gridProduct x (Pi.single 7 1)) ∧
      (5 : ℤ) ∣ gridProduct x lightB - 2 * gridProduct x (lightOf 3)
    have h1 : gridProduct x lightB = 3 * gridProduct x (Pi.single 4 1) + 6 * gridProduct x (Pi.single 5 1) +
        4 * gridProduct x (Pi.single 6 1) + 2 * gridProduct x (Pi.single 7 1) := by
      simp only [product_eq, lightB]
      simp
      ring
    rw [h1, product_light]
    simp only [product_eq]
    simp
    refine ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    replace h1 : (6 : ℤ) ∣ c 3 - 3 * c 2 + 2 * (c 0 - c 1) := h1
    replace h2 : (6 : ℤ) ∣ d 3 - 3 * d 2 + 2 * (d 0 - d 1) := h2
    obtain ⟨p, hp⟩ : ∃ p, 6 * p = d 3 - 3 * d 2 - 4 * d 0 - 2 * d 1 := by
      obtain ⟨n, hn⟩ := h2
      exact ⟨n - d 0, by linarith⟩
    obtain ⟨q, hq⟩ : ∃ q, 30 * q = c 3 - (10 * c 0 + 20 * c 1 + 15 * c 2 + 24 * d 2 + 18 * p + 12 * d 0 + 6 * d 1) := by
      have h4 : (30 : ℤ) ∣ c 3 - (10 * c 0 + 20 * c 1 + 15 * c 2 + 24 * d 2 + 18 * p + 12 * d 0 + 6 * d 1) := by omega
      obtain ⟨q, hq⟩ := h4
      exact ⟨q, hq.symm⟩
    obtain ⟨x, h4, h5⟩ := with_products ![c 0, c 2, c 1, q, d 2, p, d 0, d 1]
    refine ⟨x, funext fun i => ?_, funext fun i => ?_⟩
    · fin_cases i
      · exact (h4 0).symm
      · exact (h4 2).symm
      · exact (h4 1).symm
      · change c 3 = gridProduct x (lightOf 3)
        rw [product_light, h5]
        simp [Fin.sum_univ_eight, lightOf]
        linarith
    · fin_cases i
      · exact (h4 6).symm
      · exact (h4 7).symm
      · exact (h4 4).symm
      · change d 3 = gridProduct x lightB
        have h6 : gridProduct x lightB = 3 * gridProduct x (Pi.single 4 1) + 6 * gridProduct x (Pi.single 5 1) +
            4 * gridProduct x (Pi.single 6 1) + 2 * gridProduct x (Pi.single 7 1) := by
          simp only [product_eq, lightB]
          simp
          ring
        rw [h6, h4, h4, h4, h4]
        simp
        linarith

/-- The second choice gives two copies. -/
private theorem copies_C : TwoCopies (faceStrings {0, 1, 2, 4, 5, 7}) faceA faceC (lightOf 3) lightC := by
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_, ⟨?_, ?_, by decide +kernel, hypercharge_light,
    hypercharge_C⟩, copies_table_C, fun c d => ⟨?_, ?_⟩⟩
  · rw [face_closure, faceC_strings]
  · exact (right_face _ _).2 (by decide +kernel)
  · exact (right_face _ _).2 (by decide +kernel)
  · rintro ⟨x, rfl, rfl⟩
    change (6 : ℤ) ∣ gridProduct x (lightOf 3) - 3 * gridProduct x (Pi.single 1 1) +
      2 * (gridProduct x (Pi.single 0 1) - gridProduct x (Pi.single 2 1)) ∧
      (6 : ℤ) ∣ gridProduct x lightC - 3 * gridProduct x (Pi.single 7 1) +
        2 * (gridProduct x (Pi.single 4 1) - gridProduct x (Pi.single 5 1)) ∧
      (5 : ℤ) ∣ gridProduct x lightC - 2 * gridProduct x (lightOf 3)
    have h1 : gridProduct x lightC = -(2 * gridProduct x (Pi.single 4 1) + 4 * gridProduct x (Pi.single 5 1) +
        6 * gridProduct x (Pi.single 6 1) + 3 * gridProduct x (Pi.single 7 1)) := by
      simp only [product_eq, lightC]
      simp
      ring
    rw [h1, product_light]
    simp only [product_eq]
    simp
    refine ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    replace h1 : (6 : ℤ) ∣ c 3 - 3 * c 2 + 2 * (c 0 - c 1) := h1
    replace h2 : (6 : ℤ) ∣ d 3 - 3 * d 2 + 2 * (d 0 - d 1) := h2
    obtain ⟨p, hp⟩ : ∃ p, 6 * p = -d 3 - 3 * d 2 - 2 * d 0 - 4 * d 1 := by
      obtain ⟨n, hn⟩ := h2
      exact ⟨-n - d 2 - d 1, by linarith⟩
    obtain ⟨q, hq⟩ : ∃ q, 30 * q = c 3 - (10 * c 0 + 20 * c 1 + 15 * c 2 + 24 * d 0 + 18 * d 1 + 12 * p + 6 * d 2) := by
      have h4 : (30 : ℤ) ∣ c 3 - (10 * c 0 + 20 * c 1 + 15 * c 2 + 24 * d 0 + 18 * d 1 + 12 * p + 6 * d 2) := by omega
      obtain ⟨q, hq⟩ := h4
      exact ⟨q, hq.symm⟩
    obtain ⟨x, h4, h5⟩ := with_products ![c 0, c 2, c 1, q, d 0, d 1, p, d 2]
    refine ⟨x, funext fun i => ?_, funext fun i => ?_⟩
    · fin_cases i
      · exact (h4 0).symm
      · exact (h4 2).symm
      · exact (h4 1).symm
      · change c 3 = gridProduct x (lightOf 3)
        rw [product_light, h5]
        simp [Fin.sum_univ_eight, lightOf]
        linarith
    · fin_cases i
      · exact (h4 4).symm
      · exact (h4 5).symm
      · exact (h4 7).symm
      · change d 3 = gridProduct x lightC
        have h6 : gridProduct x lightC = -(2 * gridProduct x (Pi.single 4 1) +
            4 * gridProduct x (Pi.single 5 1) + 6 * gridProduct x (Pi.single 6 1) +
              3 * gridProduct x (Pi.single 7 1)) := by
          simp only [product_eq, lightC]
          simp
          ring
        rw [h6, h4, h4, h4, h4]
        simp
        linarith

/-- A symmetry of the grid takes the strings to the strings. -/
private theorem strings_moved (σ : (Fin 8 → ℤ) ≃+ (Fin 8 → ℤ)) (h : ∀ x y, gridProduct (σ x) (σ y) = gridProduct x y) :
    gridStrings.val.map σ = gridStrings.val := by
  have h1 : gridStrings.map ⟨σ, σ.injective⟩ = gridStrings := by
    ext r
    rw [Finset.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [mem_gridStrings] at ha ⊢
      exact (h a a).trans ha
    · intro hr
      refine ⟨σ.symm r, ?_, σ.apply_symm_apply r⟩
      rw [mem_gridStrings] at hr ⊢
      rw [← h, σ.apply_symm_apply, hr]
  exact congrArg Finset.val h1

/-- It takes a light that acts as hypercharge to another one. -/
private theorem hypercharge_moved {σ : (Fin 8 → ℤ) ≃+ (Fin 8 → ℤ)}
    (h : ∀ x y, gridProduct (σ x) (σ y) = gridProduct x y) {v : Fin 8 → ℤ} (hv : CarriesHypercharge v) :
    CarriesHypercharge (σ v) := by
  obtain ⟨s, h1, h2, h3⟩ := hv
  refine ⟨fun j => σ (s j), fun j k => by rw [h]; exact h1 j k, fun j => by rw [h]; exact h2 j, ?_⟩
  rw [← h3]
  conv_lhs => rw [← strings_moved σ h, Multiset.map_map]
  refine Multiset.map_congr rfl fun r _ => ?_
  simp only [Function.comp, h]

/-- It takes two copies to two copies. -/
private theorem copies_moved {T : Set (Fin 8 → ℤ)} {F : Set (Fin 8 → ℤ)} {s t : Fin 3 → Fin 8 → ℤ} {v w : Fin 8 → ℤ}
    (hF : TwoCopies F s t v w) {σ : (Fin 8 → ℤ) ≃+ (Fin 8 → ℤ)} (h : ∀ x y, gridProduct (σ x) (σ y) = gridProduct x y)
    (h2 : atRightAngles T = (atRightAngles F).map (σ : (Fin 8 → ℤ) →+ (Fin 8 → ℤ)))
    (h3 : atRightAngles (atRightAngles T : Set (Fin 8 → ℤ)) =
      (atRightAngles (atRightAngles F : Set (Fin 8 → ℤ))).map (σ : (Fin 8 → ℤ) →+ (Fin 8 → ℤ))) :
    TwoCopies T (fun i => σ (s i)) (fun i => σ (t i)) (σ v) (σ w) := by
  obtain ⟨⟨a1, a2, a3⟩, a4, ⟨a5, a6, a7, a8, a9⟩, a10, a11⟩ := hF
  refine ⟨⟨fun i j => by rw [h, a1], fun i j => by rw [h, a2], fun i j => by rw [h, a3]⟩, ?_,
    ⟨?_, ?_, by rw [h, a7], hypercharge_moved h a8, hypercharge_moved h a9⟩, ?_, fun c d => ?_⟩
  · rw [h3, a4, AddMonoidHom.map_closure, Set.image_union, ← Set.range_comp, ← Set.range_comp]
    rfl
  · rw [h2]
    exact ⟨v, a5, rfl⟩
  · rw [h2]
    exact ⟨w, a6, rfl⟩
  · rw [← a10]
    conv_lhs => rw [← strings_moved σ h, Multiset.map_map]
    refine Multiset.map_congr rfl fun r _ => ?_
    simp only [Function.comp, chargesUnder, h]
  · rw [← a11 c d]
    constructor
    · rintro ⟨x, h4, h5⟩
      obtain ⟨y, rfl⟩ := σ.surjective x
      exact ⟨y, by rw [h4]; simp only [h], by rw [h5]; simp only [h]⟩
    · rintro ⟨x, h4, h5⟩
      exact ⟨σ x, by rw [h4]; simp only [h], by rw [h5]; simp only [h]⟩

/-- The products of the six strings of two copies with each other. -/
private def twiceTable : Matrix (Fin 6) (Fin 6) ℤ :=
  !![2, -1, 0, 0, 0, 0; -1, 2, 0, 0, 0, 0; 0, 0, 2, 0, 0, 0; 0, 0, 0, 2, -1, 0; 0, 0, 0, -1, 2, 0; 0, 0, 0, 0, 0, 2]

/-- Beside two copies the lock has `36` elements. -/
private theorem lock_of_two_copies {T : Set (Fin 8 → ℤ)} {s t : Fin 3 → Fin 8 → ℤ} {v w : Fin 8 → ℤ}
    (h : TwoCopies T s t v w) :
    lockSize T = 36 := by
  obtain ⟨⟨a1, a2, a3⟩, a4, -, -, a11⟩ := h
  obtain ⟨S, hS⟩ : ∃ S : Fin 6 → Fin 8 → ℤ, S = ![s 0, s 1, s 2, t 0, t 1, t 2] := ⟨_, rfl⟩
  have table : ∀ i j, gridProduct (S i) (S j) = twiceTable i j := by
    intro i j
    rw [hS]
    fin_cases i <;> fin_cases j <;> simp [twiceTable, a1, a2, a3, threeAndTwo, product_comm (t _) (s _)]
  have range_S : Set.range S = Set.range s ∪ Set.range t := by
    rw [hS]
    ext r
    simp only [Set.mem_union, Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff]
    simp
    tauto
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin 8 → ℤ) →+ (Fin 6 → ℤ), ∀ x i, ψ x i = gridProduct (S i) x :=
    ⟨{ toFun := fun x i => gridProduct (S i) x
       map_zero' := funext fun i => by simp [product_eq]
       map_add' := fun x y => funext fun i => product_add_right _ _ _ }, fun _ _ => rfl⟩
  have ker : ψ.ker = atRightAngles T := by
    ext x
    rw [AddMonoidHom.mem_ker]
    constructor
    · intro hx r hr
      have h1 : atRightAngles (atRightAngles T : Set (Fin 8 → ℤ)) ≤ atRightAngles {x} := by
        rw [a4, ← range_S, AddSubgroup.closure_le]
        rintro _ ⟨i, rfl⟩ _ rfl
        rw [product_comm, ← hψ, hx]
        rfl
      have h2 := h1 (show r ∈ atRightAngles (atRightAngles T : Set (Fin 8 → ℤ)) from fun y hy => by
        rw [product_comm]; exact hy r hr) x rfl
      rwa [product_comm] at h2
    · intro hx
      funext i
      have h1 : S i ∈ atRightAngles (atRightAngles T : Set (Fin 8 → ℤ)) := by
        rw [a4, ← range_S]
        exact AddSubgroup.subset_closure ⟨i, rfl⟩
      rw [hψ, product_comm]
      exact h1 x hx
  have onto : Function.Surjective ψ := by
    intro g
    obtain ⟨A, hA⟩ : ∃ A, A = 2 * (3 * g 2 - 2 * (g 0 - g 1)) - 3 * g 5 + 2 * (g 3 - g 4) := ⟨_, rfl⟩
    obtain ⟨x, h1, h2⟩ := (a11 ![g 0, g 1, g 2, 3 * g 2 - 2 * (g 0 - g 1)]
      ![g 3, g 4, g 5, 2 * (3 * g 2 - 2 * (g 0 - g 1)) + 5 * A]).2 ⟨by
        change (6 : ℤ) ∣ 3 * g 2 - 2 * (g 0 - g 1) - 3 * g 2 + 2 * (g 0 - g 1)
        exact ⟨0, by ring⟩, by
        change (6 : ℤ) ∣ 2 * (3 * g 2 - 2 * (g 0 - g 1)) + 5 * A - 3 * g 5 + 2 * (g 3 - g 4)
        exact ⟨A, by rw [hA]; ring⟩, by
        change (5 : ℤ) ∣ 2 * (3 * g 2 - 2 * (g 0 - g 1)) + 5 * A - 2 * (3 * g 2 - 2 * (g 0 - g 1))
        exact ⟨A, by ring⟩⟩
    refine ⟨x, funext fun i => ?_⟩
    rw [hψ, product_comm, hS]
    fin_cases i
    · exact (congrFun h1 0).symm
    · exact (congrFun h1 1).symm
    · exact (congrFun h1 2).symm
    · exact (congrFun h2 0).symm
    · exact (congrFun h2 1).symm
    · exact (congrFun h2 2).symm
  have image : (atRightAngles (atRightAngles T : Set (Fin 8 → ℤ))).map ψ =
      twiceTable.mulVecLin.toAddMonoidHom.range := by
    have col : ∀ j, ψ (S j) = twiceTable.mulVec (Pi.single j 1) := fun j => funext fun i => by
      rw [hψ, table]
      simp
    rw [a4, ← range_S, AddMonoidHom.map_closure]
    refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) ?_
    · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨Pi.single j 1, (col j).symm⟩
    · rintro _ ⟨c, rfl⟩
      change twiceTable.mulVec c ∈ _
      have h1 : twiceTable.mulVec c = ∑ j, c j • ψ (S j) := by
        simp only [col]
        conv_lhs => rw [← Finset.univ_sum_single c, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Matrix.mulVec_smul]
        congr 1
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [h1]
      exact sum_mem fun j _ => zsmul_mem (AddSubgroup.subset_closure
        (show ψ (S j) ∈ ψ '' Set.range S from ⟨S j, ⟨j, rfl⟩, rfl⟩)) _
  have det : twiceTable.det = 36 := by
    rw [← rowDet_eq]
    decide +kernel
  rw [lockSize, ← ker, ← AddSubgroup.comap_map_eq, AddSubgroup.index_comap_of_surjective _ onto, ker, image,
    index_of_range _ (by rw [det]; norm_num), det]
  rfl

/-- Some of the eight strings, as a finite set of strings. -/
private theorem face_image (J : Finset (Fin 8)) :
    (Finset.image (fun i => Pi.single i 1) J : Finset (Fin 8 → ℤ)) ⊆ gridStrings ∧
    ((Finset.image (fun i => Pi.single i 1) J : Finset (Fin 8 → ℤ)) : Set (Fin 8 → ℤ)) = faceStrings J := by
  constructor
  · intro r hr
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hr
    exact (mem_gridStrings _).2 (single_two i)
  · ext r
    simp only [Finset.coe_image, Set.mem_image, faceStrings]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩

/-- **On the grid `E₈` the lock between forces and lights has at most `36` elements, and it has `36` exactly if the
forces are those of the Standard Model twice.** The strings `T` can be any strings, with any number of lights left over
beside them. `lockSize T` counts the elements of the lock, and `TwoCopies` says what the two copies are: stacks of
three, two, three and two branes, two lights that act as hypercharge, one for each copy, and no other force. It also
gives the charges of all `240` strings and of all vectors. The `36` is reached. It is the product of the numbers of
branes of the four stacks, six for each copy. The two hypercharges do not span all lights beside `T`, which is why their
charges obey one more condition, modulo five. The lock consists of those elements of the groups of the forces and of all
these lights, taken together, that no string feels (known, not formalised). This is not the Standard Model and no anchor
of it: nobody has seen a second copy, every quark and every lepton of one copy feels the other one too, every field has
its mirror image, and the statement was found by looking at the grid. -/
theorem tightest_lock_iff :
    (∃ T : Finset (Fin 8 → ℤ), T ⊆ gridStrings ∧ lockSize T = 36) ∧
      ∀ T : Finset (Fin 8 → ℤ), T ⊆ gridStrings →
        0 < lockSize T ∧ lockSize T ≤ 36 ∧ (lockSize T = 36 ↔ ∃ s t v w, TwoCopies T s t v w) := by
  constructor
  · obtain ⟨h1, h2⟩ := face_image {0, 1, 2, 4, 6, 7}
    exact ⟨_, h1, by rw [h2]; exact lock_of_two_copies copies_B⟩
  · intro T hT
    obtain ⟨σ, J, h1, h2, h3, h4⟩ := lock_of_a_face (T := (T : Set (Fin 8 → ℤ))) fun r hr => hT hr
    obtain ⟨h5, -, h7⟩ := face_locks J
    have h6 := face_bound J
    rw [← h4] at h5 h6 h7
    refine ⟨by exact_mod_cast h5, by exact_mod_cast h6, fun h8 => ?_, ?_⟩
    · rcases h7 (by exact_mod_cast h8) with rfl | rfl
      · exact ⟨_, _, _, _, copies_moved copies_B h1 h2 h3⟩
      · exact ⟨_, _, _, _, copies_moved copies_C h1 h2 h3⟩
    · rintro ⟨s, t, v, w, h8⟩
      exact lock_of_two_copies h8

/-- The charge of a vector under a sum of multiples of the eight lights. -/
private theorem product_lights (a x : Fin 8 → ℤ) : gridProduct x (∑ j, a j • lightOf j) = ∑ j, a j * x j := by
  have h : ∀ s : Finset (Fin 8), gridProduct x (∑ j ∈ s, a j • lightOf j) = ∑ j ∈ s, a j * x j := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [product_eq]
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, product_add_right, product_smul_right,
        product_light, ih]
  exact h Finset.univ

/-- The number of independent lights beside the chosen strings is the number of the strings that were not chosen. -/
private theorem face_rank (J : Finset (Fin 8)) : Module.finrank ℤ (atRightAngles (faceStrings J)) = Jᶜ.card := by
  have mem : ∀ c : {i // i ∈ Jᶜ} → ℤ, ∑ j : Fin 8, (if h : j ∈ Jᶜ then c ⟨j, h⟩ else 0) • lightOf j ∈
      atRightAngles (faceStrings J) := fun c =>
    sum_mem fun j _ => by
      by_cases h : j ∈ Jᶜ
      · exact zsmul_mem ((right_face J _).2 fun i hi => by
          rw [product_light, Pi.single_eq_of_ne (show j ≠ i from fun h2 =>
            Finset.mem_compl.1 h (by rw [h2]; exact hi))]) _
      · rw [dite_eq_right h, zero_smul]
        exact zero_mem _
  let e : atRightAngles (faceStrings J) ≃+ ({i // i ∈ Jᶜ} → ℤ) :=
    { toFun := fun w i => gridProduct (Pi.single (i : Fin 8) 1) (w : Fin 8 → ℤ)
      invFun := fun c => ⟨∑ j : Fin 8, (if h : j ∈ Jᶜ then c ⟨j, h⟩ else 0) • lightOf j, mem c⟩
      left_inv := fun w => Subtype.ext (funext fun k => by
        rw [entry_eq (w : Fin 8 → ℤ) k]
        change (∑ j : Fin 8, (if h : j ∈ Jᶜ then gridProduct (Pi.single j 1) (w : Fin 8 → ℤ) else 0) • lightOf j) k = _
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, mul_comm, light_symm]
        by_cases h : j ∈ Jᶜ
        · rw [dite_eq_left h]
        · rw [dite_eq_right h, (right_face J _).1 w.2 j (by simpa using h)])
      right_inv := fun c => funext fun i => by
        change gridProduct (Pi.single (i : Fin 8) 1)
          (∑ j : Fin 8, (if h : j ∈ Jᶜ then c ⟨j, h⟩ else 0) • lightOf j) = c i
        rw [product_lights, Finset.sum_eq_single (i : Fin 8) (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
          fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same, mul_one, dite_eq_left i.2]
      map_add' := fun x y => funext fun i => product_add_right _ _ _ }
  rw [LinearEquiv.finrank_eq e.toIntLinearEquiv, Module.finrank_pi, Fintype.card_coe]

/-- **On the grid `E₈` the lock between forces and lights has at most `30` elements with one light, `36` with two and
`24` with three.** For four, five, six, seven and eight independent lights the largest numbers are `16`, `8`, `4`, `2`
and `1` (`largestLock`). Without any light the number is `1`: then every string feels none of the lights, and `lockSize`
counts all of them as strings of the forces. Each of these numbers is reached. -/
theorem largest_lock_for_each_number (k : Fin 9) :
    IsGreatest {N : ℕ | ∃ T : Finset (Fin 8 → ℤ), T ⊆ gridStrings ∧
      Module.finrank ℤ (atRightAngles (T : Set (Fin 8 → ℤ))) = k ∧ lockSize T = N} (largestLock k) := by
  constructor
  · obtain ⟨h1, h2⟩ := face_locks_reached k
    obtain ⟨h3, h4⟩ := face_image (largestFace k)
    refine ⟨_, h3, ?_, ?_⟩
    · rw [h4, face_rank, h1]
    · rw [h4]
      exact_mod_cast (face_lock _).trans h2
  · rintro N ⟨T, hT, h1, rfl⟩
    obtain ⟨σ, J, -, h2, -, h3⟩ := lock_of_a_face (T := (T : Set (Fin 8 → ℤ))) fun r hr => hT hr
    have h4 : Jᶜ.card = k := by
      rw [← h1, h2, ← face_rank J]
      exact LinearEquiv.finrank_eq ((atRightAngles (faceStrings J)).equivMapOfInjective
        (σ : (Fin 8 → ℤ) →+ (Fin 8 → ℤ)) σ.injective).toIntLinearEquiv
    have h5 := (face_locks J).2.1 k h4
    rw [← h3] at h5
    exact_mod_cast h5

end TightestLock

end SMAnchor
