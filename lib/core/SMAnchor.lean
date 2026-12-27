/-
# The Standard Model's gauge group: what arithmetic fixes, and what it leaves open

Plain statement. The gauge group of the Standard Model is taken here to be `S(U(2) × U(3)) = (U(1) × SU(2) × SU(3))/Z₆`.
The six-element subgroup divided out, the *lock*, acts trivially on every known particle, so these particles do not show
whether it is divided out in nature. This module proves the arithmetic facts behind the question whether number theory
singles the group out, and the facts that limit the answer.

* **Rotation orders** (`totient_le_two_iff`): `φ(n) ≤ 2` exactly for `n = 1, 2, 3, 4, 6`; so a cyclic group of
  order `n` has at most two automorphisms exactly then (`units_card_le_two_iff`).
* **Roots of unity in a quadratic field** (`order_of_primitiveRoot`, `quadratic_roots_of_unity`): a field of degree
  2 over `ℚ` has a primitive `n`-th root of unity only for `n = 1, 2, 3, 4, 6`; for `n = 3, 6` it contains a
  square root of `−3`, for `n = 4` one of `−1`.
* **The lock test** (`lockRational_six_iff`, `lockRational_two`): over a field of characteristic zero, a lock of
  order 6 is made of rational points exactly when the field contains `√−3`; a lock of order 2, as for `Sp(n)·U(1)`
  with any `n`, always is. The test sees the order of the lock and the field, nothing else of the group.
* **The lock** (`lock_kernel`, `lock_mem_kernel`): on `F^× × SL₂(F) × SL₃(F)` the map `(s, A, B) ↦ (s³A, s⁻²B)`
  has kernel `{(s, s⁻³, s²) : s⁶ = 1}` (scalar matrices).
* **The groups `S(U(m) × U(n))`** (`lock_order`, `lock_order_mem`, `lock_quadratic_pairs`, `lcm_six_iff`,
  `sm_smallest`): the lock of `S(U(m) × U(n))` has order `lcm(m, n)`. Of these groups, `1 ≤ m ≤ n`, thirteen have a lock
  that passes the test over an imaginary quadratic field; five of them have the largest lock that such a field allows,
  of order 6, and `S(U(2) × U(3))` is the smallest of those five. Asking for this largest lock picks the Standard
  Model's group only together with minimality, and with the family `S(U(m) × U(n))` chosen beforehand.
* **The lock on the particles** (`lockPhase_eq_one_iff`, `sm_lock_trivial`): the lock's generator acts on a
  multiplet with `6Y = y`, `2j = j₂` and triality `t` by `ζ^(y − 3j₂ + 2t)`, `ζ` a primitive sixth root of unity, so
  trivially exactly when `6 ∣ y − 3j₂ + 2t`; this holds for each of the seven multiplets `Q, u^c, d^c, L, e^c, ν^c, H`.
* **The lock's ring with a prime inverted** (`eisenstein_two_norms_three_pow`, `eisenstein_norm_four_pow`,
  `eisenstein_prime_witnesses`): over `ℤ[ω]` every unitary matrix is monomial with sixth roots of unity as entries, so
  `S(U(2, ℤ[ω]) × U(3, ℤ[ω]))` is finite. Allowing `√−3` in denominators leaves `U(2)` monomial but not `U(3)`; allowing
  `2` gives `U(2)` a matrix that is not monomial but adds no element of norm one, so `U(1)` is still the lock's `μ₆`;
  allowing `7 = N(3 + ω)` gives `U(1)` an element of infinite order. What other primes do is a question of the local
  theory of Hermitian forms; whether the groups that become infinite are dense in the real groups is one of strong
  approximation. Of all this only one case is proved here: with powers of `13` as denominators the points are dense in
  `S(U(2) × U(3))` (`eisenstein_sm_dense`). With denominators that keep `U(1)` equal to `μ₆`, the groups `U(2)`, `U(3)`
  and `S(U(2) × U(3))` are not dense, because every determinant lies in `μ₆` (a short argument, not formalised).
* **No quaternion group over the lock's field** (`three_sq_ne_seven_sq`, `rat_three_sq_ne_seven`,
  `eisenstein_su2_no_quaternion`, `gaussian_su2_quaternion`, `eisenstein_other_form_quaternion`, `two_sq_ne_three_sq`,
  `rat_two_sq_ne_three`, `eisenstein_su2_dicyclic`, `gaussian_su2_no_dicyclic`): an element of `SU(2)` with entries in
  `ℚ(√−3)` that squares to `−1` is `[[s√−3, u + v√−3], [−u + v√−3, −s√−3]]` with `3s² + u² + 3v² = 1`, and two of them
  anticommute exactly when `3ss′ + uu′ + 3vv′ = 0`. No such pair exists, so `SU(2)` over `ℚ(√−3)`, with any
  denominators, contains no quaternion group: a pair would write `7 = 3·1² + 2²` as a sum of three rational squares.
  Over `ℚ(i)` the form is `s² + u² + v²` and the pair exists. This is about the standard Hermitian form: for
  `|x|² + 2|y|²` over `ℚ(√−3)` a quaternion group exists. The other way round, `SU(2)` over `ℚ(√−3)` contains the
  dicyclic group of order 12, and `SU(2)` over `ℚ(i)` does not, because `3` is not a sum of two rational squares.
* **The lock and self-dual phases** (`lock_order_norms`): of the lock orders the test allows, `1` and `4` are norms
  from both `ℤ[i]` and `ℤ[ω]`, `2` only from `ℤ[i]`, `3` only from `ℤ[ω]`, and `6` from neither, the least positive
  integer that is neither. By a criterion of Córdova, Hsin and Zhang, a theory in 3 + 1 dimensions with a `ℤ₆` one-form
  symmetry and a non-invertible duality or triality is therefore gapless or breaks that duality or triality. The
  description was found knowing the answer, and it selects no behaviour: at the self-dual coupling of the Villain
  lattice theory `ℤ₅` and `ℤ₆` are both expected to be gapless, and the Wilson action of `ℤ₆` has no self-dual coupling
  at all (`z6_wilson_not_selfdual`).
* **Whole-number gauge fields** (`summable_const_eq_zero`, `summable_class_eq_zero`, `summable_pow_class_eq_zero`,
  `gauge_weight_support`, `gauge_weight_support_sharp`, `central_of_conj_finite`, `gauge_weight_central`,
  `summable_discontinuous_dense`, `controlled_translation_covariant`, `single_link_update_central`, `fc_scalar_fin_two`,
  `eisHalfA_mem`, `eisHalfB_mem`, `eisenstein_weak_fc_scalar`, `eisenstein_weak_fc_pm_one`,
  `eisenstein_weak_gauge_weight`, `scalar_of_commute_blocks`, `blkUp_mem`, `blkDown_mem`, `eisenstein_colour_fc_scalar`,
  `eisenstein_sm_fc_central`, `eisenstein_sm_gauge_weight`, `matter_average_support`): *whole-number* links are matrices
  with entries in the S-integers of `ℚ(ω)`, that is, in `ℤ[ω]` with the primes in a set `S` inverted, such as
  `ℤ[ω, 1/2]` for `S = {2}`. A summable real function constant on an infinite set is zero there, so a summable class
  function on a group vanishes on every infinite conjugacy class, and a summable weight on configurations `ι → G`
  invariant under conjugating every coordinate by the same element is nonzero only where every coordinate has finitely
  many conjugates; with finitely many coordinates, every such configuration carries one (`gauge_weight_support_sharp`).
  In a lattice gauge theory with link variables in a countable group, counting measure and the links of a maximal tree
  fixed, a finite partition function therefore sees only links in the FC-centre, the elements with finitely many
  conjugates. In a subgroup dense in a connected group with closed points such an element is central in the whole group
  (`central_of_conj_finite`, `gauge_weight_central`). The S-integer points of the Standard Model's group are not dense
  in it for `S = {2}`: the determinant of their `U(2)` part is one of the six units (`eisenstein_norm_four_pow`).
  Density of the S-integer points of `SU(2)` and `SU(3)` in these groups is enough (`fixed_of_dense_finite_orbit`); it
  is proved here for sets `S` that contain `13` (`eisenstein_su2_dense`, `eisenstein_su3_dense`). For the weak factor at
  `S = {2}` no density is needed: two non-commuting elements of `SU(2, ℤ[ω, 1/2])` with no scalar positive power,
  `eisHalfA ω` and `eisHalfB ω` (`eisHalfA_mem`, `eisHalfB_mem`), leave only `±1` with finitely many conjugates in any
  group of determinant-one 2×2 matrices over a field of characteristic zero that contains them (`fc_scalar_fin_two`,
  `eisenstein_weak_fc_scalar`, `eisenstein_weak_fc_pm_one`), so a summable gauge-invariant weight on such links sees
  only `±1` (`eisenstein_weak_gauge_weight`). Colour goes the same way: the two matrices placed in the two corners of a
  3×3 matrix lie in `SU(3, ℤ[ω, 1/2])` (`blkUp_mem`, `blkDown_mem`), and a 3×3 matrix that commutes with positive powers
  of all four is scalar (`scalar_of_commute_blocks`, `eisenstein_colour_fc_scalar`). So for `S(U(2) × U(3))` with
  entries in `ℤ[ω, 1/2]` a summable gauge-invariant weight sees only links whose `U(2)` and `U(3)` parts are both
  scalar, which is the centre (`eisenstein_sm_fc_central`, `eisenstein_sm_gauge_weight`). Averaging over matter fields
  in a way that gauge transformations preserve, as with an ordinary Higgs field, changes nothing
  (`matter_average_support`). On a dense subset of a connected space with closed points and more than one point, a
  summable real function is discontinuous at every point where it is nonzero (`summable_discontinuous_dense`), so a
  summable one-link weight on a dense link group is not a continuous function of the link. Updates `u ↦ pu`, with `p` a
  holonomy, are gauge covariant in any group, so deterministic dynamics are not restricted this way; an update that
  looks only at the link itself is covariant only if it is a central translation (`single_link_update_central`).
* **Tables and site fields on whole-number links** (`table_weight_support`, `eisenstein_weak_adjoint_table`,
  `eisenstein_colour_adjoint_table`, `eisenstein_doublet_table`, `eisenstein_triplet_table`, `infinite_dist_of_compact`,
  `gauge_class_sum_diverges`, `summable_prod_links`, `exists_biinvariant_weight`, `exists_ruler_weight`,
  `summable_den_pow`, `exists_local_ruler_weight`, `finite_mod_centraliser`, `eisenstein_stabiliser_finite`,
  `eisenstein_site_field_finite`, `holonomy_sum_diverges`, `exists_invariant_lattice`, `exists_equivariant_lattice`,
  `fixed_of_dense_finite_orbit`): tables of numbers on which the gauge group acts are no better than links if the weight
  has to be summable over them as well. A summable invariant weight sees only tables with finitely many images, and over
  `ℤ[ω, 1/2]` these are the zero table when the group acts on one doublet or triplet index and on no other, and the
  multiples of `1` when it acts on an adjoint pair of indices. A field at each site helps only if few gauge
  transformations fix it. It can be a table: only `1` in `SU(2)` fixes a nonzero doublet. Take loops at one site, with
  values in a group that sits in a compact metric space, with conjugation preserving distances: if infinitely many loops
  are images of one loop under transformations that fix the site field, the sum of a product of two gauge-invariant
  one-loop weights, nonzero there, diverges even when each gauge class is counted once (`gauge_class_sum_diverges`). For
  a countable link group `Γ`, a site field in `Γ/K` with `K` finite is enough: a finite graph then has a positive
  gauge-invariant weight that is summable over the links (`exists_ruler_weight`), and one that is a product over the
  links and summable over the gauge classes (`exists_local_ruler_weight`). For the whole-number group of the Standard
  Model with `2` inverted a finite stabiliser is also needed, up to the centre: if a weight that is one gauge-invariant
  factor for each of two loops has a finite total over gauge classes, and neither factor vanishes on six explicit loops,
  the transformations that fix the site field are finitely many up to elements that are scalar in both parts
  (`eisenstein_site_field_finite`). On a periodic lattice they are finitely many outright, if the total is finite and
  all holonomies that fix the site field have the same nonzero weight (`holonomy_sum_diverges`). A site field with a
  finite stabiliser carries a lattice at each site that gauge transformations move along with it
  (`exists_equivariant_lattice`), a ruler. When the entries of the links are bounded, a high enough negative power of
  their common denominator is an explicit summable one-link weight (`summable_den_pow`).
* **Rulers without compactness, and at the real place** (`eq_zero_of_trace_mul`, `scalar_of_commute_all`,
  `finite_mod_scalars_of_finite_traces`, `site_field_finite_of_span`, `exists_invariant_posDef`,
  `exists_equivariant_posDef`, `exists_real_ruler`): for a group of `n × n` matrices over any field and a weight that is
  a product of one gauge-invariant factor for each of two loops at a site, if the loops that each factor allows span all
  matrices and the total over gauge classes is finite, the transformations that fix the site field are finitely many up
  to multiples of `1` (`site_field_finite_of_span`). Only traces are used, no compactness, so this covers the rational
  points of indefinite unitary groups. If the matrices are complex and preserve a nonzero sesquilinear form, each site
  then also carries a positive definite Hermitian form that moves with the site field (`exists_real_ruler`): for an
  indefinite form, a ruler at the real place as well.
* **What a ruler leaves at a site** (`exists_split_basis`, `split_of_preserves`, `stabiliser_split`,
  `unitary_ruler_stabiliser`, `indefinite_ruler_stabiliser`, `isotropic_subspace_iff`, `isotropic_plane_iff`,
  `isotropic_half_iff`): a positive definite matrix and an invertible Hermitian matrix are diagonal in one common basis,
  the second with entries `±1`. So if, for a weight as in the item before, the total over gauge classes is finite and
  the preserved form is Hermitian and invertible, the transformations that fix a site field are, in one basis for all of
  them, pairs of unitary blocks, one block for each sign (`stabiliser_split`). With `p` plus and `q` minus signs and
  determinant one, what fixes the standard ruler is exactly `S(U(p) × U(q))` (`indefinite_ruler_stabiliser`). That is
  the Standard Model's group for the signs `(3, 2)`, which are put in by hand; five variables and a plane on which the
  form vanishes leave only `(3, 2)` and `(2, 3)` (`isotropic_plane_iff`).
* **Rulers at the primes alone, and loops that do not span** (`not_summable_of_fixed_unipotent`,
  `unipotent_pair_indefinite`, `site_field_span_needed`): if a site field is fixed by a transformation `1 + N` with
  `N² = 0`, and the weight allows a second loop `1 + N'` of this kind with `tr (N'N N'N) ≠ 0`, the total over gauge
  classes is infinite. The form `diag(1, −1)` is preserved by such a pair with entries in `ℤ[ω]`, and matrices over
  `ℤ[ω]` with inverses over `ℤ[ω]` leave the standard lattice at every prime as it is, so for an indefinite form rulers
  at the primes alone can leave the total infinite. The hypothesis of `site_field_finite_of_span` that the loops span
  all matrices cannot be dropped.
* **Signs that no prime can see** (`sum_two_eisenstein_norms`, `exists_fin_two_scaled_unitary`, `signs_invisible_mod`,
  `signs_invisible_of_cast_eq_zero`, `neg_form_isometry_iff`): every natural number is a sum of two norms from `ℤ[ω]`.
  So modulo every whole number the Hermitian form over `ℤ[ω]` with any plus signs and an even number of minus signs is
  the form with plus signs only, written in other coordinates. In an odd number of variables the form or its negative
  has an even number of minus signs, and the two have the same isometries. No congruence therefore tells three plus and
  two minus signs from five plus signs: a choice of `3 + 2` has to be made at the real place.
* **A ruler hides the larger group** (`ruler_invisible`, `gauge_ruler_invisible`, `gauge_matter_ruler_invisible`,
  `finite_gauge_in_disguise`): if a group acts transitively on the site fields, its invariant functions of
  configurations and site fields correspond one to one to the functions of the configurations alone that are invariant
  under the stabiliser of one site field. So a law in which the site field may appear freely carries no trace of the
  larger group; only a restriction on how it appears could. On a lattice, with a ruler at every site and one element of
  the group at every site as a gauge transformation, the same holds for link variables and matter fields. If the
  stabiliser of a ruler is finite, what is left is invariance under a finite group at each site, though the links still
  take values in the larger group.
* **Whole numbers fill the forces' group, and a few configurations are enough** (`circle_denseRange_zpow_of_trace`,
  `eisenstein_su2_dense`, `eisenstein_su3_dense`, `eisenstein_sm_dense`, `eisenstein_sm_gauge_weight_thirteen`,
  `exists_exact_finite_average`, `exists_exact_link_average`, `exists_exact_weighted_average`,
  `sm_averages_whole_numbers`): the matrices with entries in `ℤ[ω, 1/13]` are dense in `SU(2)`, in `SU(3)` and in
  `S(U(2) × U(3))`. With the links of a maximal tree fixed, a gauge-invariant weight that is summable over such links
  still sees only hypercharge. But take a continuous law, such as Wilson's weight on a finite lattice, and any `k`
  continuous functions of the links: at most `k + 2` configurations of such links, with suitable positive
  multiplicities, give exactly the same `k` averages as the integral over all links. The multiplicities are real
  numbers, depend on the list of functions and need not be local. None of this singles out the Standard Model: every
  compact group with a dense set of whole-number points allows the same, and `13` is only the smallest prime for which
  this short proof works.
* **When the total is finite** (`finite_total_iff_finite_stabilisers`, `finite_total_links_iff`,
  `exists_finite_total_of_finite_stabilisers`, `exists_finite_joint_centraliser`): take links with values in a countable
  group and a site field on a finite graph with a few links to spare. A positive gauge-invariant weight that is a
  product of local factors, bounded plaquette factors included, can have a finite total over the gauge classes if and
  only if the site values form countably many orbits and each is fixed by only finitely many transformations; without a
  site field, if and only if the group is finite. This holds whether each class is counted once or divided by the number
  of transformations that fix one of its configurations.
* **Exact averages with a local weight, and what a fixed law can do** (`exists_exact_biinvariant_weight`,
  `exact_weight_links`, `fixed_law_sum_mean_le`, `exists_exact_integrals_on_open`): for links in a dense subgroup of a
  compact group and finitely many continuous functions of one link there is a weight for one link with finite support,
  the exact averages and exact invariance under a given finite subgroup on both sides, so a local weight that is exactly
  gauge invariant when the sites carry rulers; and the product of these weights has the exact averages of all products
  of the functions. One law for all couplings cannot do this: the steps of the coupling parameter times the mean
  energies have a bounded sum. Integrals of complex functions over an open set, such as those of a chiral lattice
  theory, are exact finite sums over any dense set as well.
* **Hypercharge from anomalies** (`hypercharge_unique`, `sm_anomaly_free`): without a right-handed neutrino the four
  anomaly equations of one family have, for rational charges, two solutions up to scale and the exchange `u^c ↔ d^c`:
  the Standard Model's hypercharges, and `Y_Q = Y_L = Y_e = 0`, `Y_d = −Y_u`, that is, the fourteen-fermion content
  below with a neutral `e^c`. With a right-handed neutrino (`hypercharge_not_unique`), every `a·Y + b·(B − L)` solves
  them. Without one, the gravitational equation is not needed for rational charges (`hypercharge_unique_rat`,
  `grav_of_gauge_rat`): the cubic is then Fermat's `v³ + w³ = 1`, and Fermat's last theorem for cubes, proved in `ℤ[ω]`,
  decides it; over `ℝ` the gravitational equation is needed (`gauge_not_grav_real`).
* **With a right-handed neutrino** (`anomaly_planes`, `lock_hypercharge_free`): the rational solutions of the four
  anomaly equations are exactly three planes: the charges `a·Y + b·(B − L)`, their image under `u^c ↔ d^c`, and
  `Y_Q = Y_L = 0`, `Y_d = −Y_u`, `Y_ν = −Y_e`. On the first, for integers `a, b`, the lock acts trivially exactly when
  `6 ∣ a + 2b − 1`, so for infinitely many directions. Without `ν^c` the anomalies and the lock fix the hypercharges up
  to scale and that exchange (`hypercharge_unique_rat`, the lock excluding `Y_Q = 0`); with it they do not.
* **The smallest consistent matter** (`weyl_ge_fourteen`, `weyl_ge_fifteen`, `exotic_fourteen`,
  `smFamily_consistent`): among contents made of colour singlets and triplets and weak singlets and doublets, an
  anomaly-free one (Witten's `SU(2)` anomaly included) with no gauge-invariant mass term, on which `SU(3)`, `SU(2)` and
  `U(1)` all act, has at least fourteen Weyl fermions, and the only one with fourteen, up to the scale of `Y` and the
  exchange of colour triplets and antitriplets, has `Y = 0` on its `(3,2)` and `(1,2)`. If a part of the lock (`Z₂`,
  `Z₃` or `Z₆`) acts trivially, it has at least fifteen, and the only one with fifteen, in the same sense, is one family
  of the Standard Model. The lock does the work of Frampton and Mohapatra's assumption "no fermion has `Y = 0`"; that
  the full lock excludes the content with fourteen was observed by Froggatt, Smith and Nielsen. The minimality is still
  an input, and it gives one family, not three.
* **The smallest matter in antisymmetric powers, and the fewest force carriers** (`wedge_anomaly`,
  `wedge_anomaly_compl`, `wedge_gravity`, `wedgeAnomaly_sum_cubes`, `antisymmetric_matter`,
  `antisymmetric_matter_attained`, `fewest_carriers`, `wedge_content`): along a traceless diagonal `h` the sum of the
  cubes of the charges of the antisymmetric power `Λᵏ ℂⁿ` is `C(n−1, k−1) − 3 C(n−2, k−2) + 2 C(n−3, k−3)` times `∑ h³`.
  For `SU(n)` with any `n`, a chiral anomaly-free content made of antisymmetric powers has at least fifteen Weyl
  fermions, and fifteen only for `n = 5` with `Λ² + Λ⁴` or its mirror image. Split as `3 + 2`, that is one family of the
  Standard Model (`wedge_content`), and among the groups `S(U(p) × U(q))` with `p + q = 5` the one with the fewest force
  carriers is `S(U(3) × U(2))`. So "smallest matter, then fewest force carriers" gives the Standard Model's group and
  one family with no number theory at all. The rule was found after the answer was known, its second step looks at
  two-block groups only, and it says nothing about the number of families.
* **Fifteen states from fractions** (`fraction_packets`, `fifteen_le_fraction_packets`, `fraction_packets_attained`,
  `fraction_packets_bound_needed`, `cutCharges_two_blocks`): let a charge `p / q` in lowest terms come only in packets
  of `q` states, let no charge exceed `1`, and let the charges and their cubes sum to zero. A content that is not
  left-right symmetric then has at least fifteen states, and up to exchanging left and right exactly two contents have
  fifteen: the hypercharges of one Standard Model family, and a second list with the charges `1, 1/2, 1/4, 3/4`. They
  are the two ways to cut five into two blocks, `3 + 2` and `4 + 1`. The bound on the charges is an assumption: with
  charges up to `3/2` eleven states are enough. The statement was found with the family in view, so it describes a
  family and gives no reason for it.
* **Families** (`yukawa_charges`, `family_anomalies`, `family_anomaly_free_iff`, `family_number_free`): for a symmetry
  acting alike on `N` families and respecting the four Yukawa couplings, every anomaly coefficient is `N(3a + b)` times
  a fixed polynomial in the charge of the Higgs field, where `a` and `b` are the charges of `Q` and `L`, so the
  conditions modulo `n` are `n ∣ N(3a + b)`; every `N ≥ 2` is the least number of families that some such `ℤ_N` allows,
  so anomalies single out no number of families. In models where the weak group is enlarged to `SU(3)_L` or `SU(4)_L`,
  with each lepton family in one copy of the same triplet or quartet and each quark family in such a multiplet or its
  conjugate (`families_eq_colours`), the cubic anomaly and asymptotic freedom give as many families as colours: the
  three is copied from the colours, not derived. Discrete and topological conditions do not derive it either
  (`triality_families`, `z16_families`, `wang_families`): baryon triality's mod-9 anomaly asks `3 ∣ N` because one
  family contributes `−3`, the mod-16 anomaly ties the right-handed neutrinos to the families without fixing their
  number, and a mod-24 condition on the chiral central charge makes three the least number of families only for
  `c ≡ 3, 7 (mod 12)` colours. In general an anomaly is additive over identical families, so it allows `N` families
  exactly when the order of one family's anomaly divides `N` (`anomaly_families`).
* **Families from the trace anomaly** (`trace_anomaly_ray`, `trace_anomaly_colours`, `trace_anomaly_families`,
  `trace_anomaly_relation`, `trace_anomaly_one_colour`, `trace_anomaly_weight`, `trace_anomaly_singlets`,
  `trace_anomaly_vectors`, `trace_anomaly_spinor`, `trace_anomaly_spinor_two`, `trace_anomaly_three_blocks`,
  `trace_anomaly_spinor_lock`, `trace_anomaly_spinor_chiral`): if
  dimension-zero scalars cancel the vacuum energy and both coefficients of the trace anomaly, as Boyle and Turok
  propose, there are four times as many Weyl fermions as vectors and no ordinary (dimension-one) scalars. For
  `su(2) ⊕ su(n) ⊕ u(1)` with Standard Model families this holds, with more than one colour, only for three colours and
  three families, right-handed neutrinos included; the one-colour solution is vector-like if each family is anomaly-free
  (`trace_anomaly_one_colour`), and without ordinary scalars two of the three conditions imply the third
  (`trace_anomaly_relation`). The count needs the vacuum-energy weight `2` of the dimension-zero scalars
  (`trace_anomaly_weight`). For three families it needs exactly one `ν^c` in each (`trace_anomaly_singlets`; the
  smallest consistent family, without `ν^c`, gives no solution), and with the vectors of the left-right or the
  Pati-Salam algebra it has no solution with three colours (`trace_anomaly_vectors`). With spinor families (the even
  exterior algebra of `C^{m+n}`) for `S(U(m) × U(n))`, the condition also picks the gauge group: with `m, n ≥ 2` only
  `(2, 3)` with three families (`trace_anomaly_spinor`, `trace_anomaly_spinor_two`), though a third block admits
  `S(U(2) × U(2) × U(3))` with one family (`trace_anomaly_three_blocks`). Of the two-block solutions, those whose lock
  passes the test over an imaginary quadratic field are `(1, 1)`, `(1, 2)`, `(1, 4)` and `(2, 3)`, and `(2, 3)` has the
  largest lock (`trace_anomaly_spinor_lock`). Asking also for a chiral family free of perturbative gauge anomalies
  leaves `(1, 4)` with four families and `(2, 3)` with three, whose locks are rational exactly over `ℚ(i)` and `ℚ(√−3)`
  (`trace_anomaly_spinor_chiral`). With two or more blocks of any sizes the same conditions leave five theories
  (`trace_anomaly_spinor_five`), while asking instead for more than one family (the observed replication) and a lock
  made of points of an imaginary quadratic field but not of `ℚ` (`φ(lcm) = 2`), both chosen after the answer was known,
  leaves the same two (`trace_anomaly_spinor_replicated`), as does a cyclic lock that needs such a field
  (`trace_anomaly_spinor_cyclic`). With two or more blocks the count alone has exactly nine solutions
  (`trace_anomaly_spinor_all`); their locks need `ℚ` for five, `ℚ(i)` only for `(1, 4)` with four families, `ℚ(√−3)`
  for `(2, 3)` with three and `(2, 2, 3)` with one, and `ℚ(ζ₈)` for `(1, 8)` with one (`trace_anomaly_spinor_fields`);
  Wang's mod-24 condition leaves only `(2, 3)` with three (`trace_anomaly_spinor_wang`). The coefficients are physics
  taken as given. These selections were found by this project after the answer was known; Boyle and Turok's proposal
  was made knowing the answer, and its physics is disputed.
* **Spinor families: anomalies and chirality** (`spinor_family_anomaly`, `spinor_family_conjugate`,
  `spinor_family_centre`): the even exterior algebra of `C^s` has no cubic gauge anomaly and no mixed
  gauge-gravitational anomaly under any subgroup of `SU(s)` when `s ≥ 4`, while for `s = 3` its cubic anomaly along a
  diagonal direction `h` is `−∑ hᵢ³` (after Roepstorff); it is equivalent to its conjugate for even `s`, and for odd
  `s ≥ 3` it is chiral under `SU(s)` and under every subgroup containing the centre of `SU(s)`, such as every
  `S(U(n₁) × ⋯ × U(n_k))`, though not under every subgroup (under `SU(4) ⊂ SU(5)` it is equivalent to its conjugate).
* **Light beside a strong force** (`familyTrace_sub_inv`, `family_symmetric_iff`, `family_chirality`,
  `light_beside_iff`, `lightBeside_iff`, `lightBeside_five`, `light_is_unique`, `copies_equal`): for a matrix `g` of
  determinant one on an odd number `n` of directions, the trace of `g` on the even antisymmetric powers minus that of
  `g⁻¹` is `det (1 − g)`, so `g` treats left and right alike exactly when it fixes a vector. A circle beside an `SU(p)`
  on `p ≥ 2` of the directions therefore sees one family as equivalent to its dual exactly when it leaves one of the
  other directions neutral, and a nontrivial circle of this kind exists exactly when at least two directions are left
  over. Of `5 + 0`, `4 + 1` and `3 + 2` only the last has one beside its larger force, and it is the electric charge.
  The identity is textbook; the selection was found after the answer was known, takes "there is light" as an input and
  contains no number theory. With the Standard Model's hypercharges the five kinds of multiplets come in equal numbers,
  and the anomalies leave that number free.
* **Twisted colour** (`twisted_dim_dvd`, `twisted_copies_dvd`, `twisted_descent_iff`, `twisted_weights_fixed`): a
  division algebra of dimension `n²` acts only on spaces whose dimension is a multiple of `n²`. So if the colour group
  is written over a number field with the help of a division algebra of dimension nine, a quark field with components in
  that field comes in multiples of three copies. States without net colour, determinants and traces need one copy only:
  the multiple of three rests on a demand on the quark field, not on anything that can be measured.
* **Whole-number light rays** (`no_chirality_over_two_fields`, `light_ray_of_odd_copies`, `one_copy_iff_light_ray`,
  `light_cone_pair`): suppose that spacetime has a quadratic form with rational coefficients and that the matter fields
  have components in a number field. Left and right can then differ only if the form and the charges need the same
  imaginary quadratic field, and an odd number of left-handed copies needs a light ray through a point with rational
  coordinates. As for twisted colour, this is a demand on the components of the fields, not on anything that can be
  measured.
* **Couplings that need five variables, and three** (`wedgePair_conj`, `wedgePair_decomposable`,
  `coupling_two_tens_five`, `coupling_two_tens_iff`, `coupling_three_vectors_three`, `coupling_three_vectors_iff`): a
  coupling of two antisymmetric tensors and a vector, linear in each, not zero, and unchanged by every matrix of
  determinant one, exists exactly in five variables. There it is `∑ ε_{ijklm} A_{ij} B_{kl} w_m`, the coupling
  `10 · 10 · 5` that gives the up-type quarks their masses in the model of Georgi and Glashow. Apart from one variable,
  where every trilinear form qualifies, a coupling of three vectors exists exactly in three: the determinant, the colour
  singlet of three quarks. Both are textbook. The five and the three come from the kinds of fields chosen, and nothing
  here bears on the split `3 + 2` or on the number of families.
* **Turning any direction into any other: at most three variables, and one copy** (`antisymm_reach_iff`,
  `tensor_reach_iff`): all matrices acting on the antisymmetric `n × n` matrices by `M ↦ A M + M Aᵀ` carry every
  nonzero one to every one exactly when `n ≤ 3`, the step "`Λ²sl_n` is strongly transitive only for `n = 2` and `3`"
  in Kac's classification of the simple linearly compact Lie superalgebras (Kac 1998). Matrices acting on both sides
  of `k × u` matrices do the same exactly when `k ≤ 1` or `u ≤ 1`, so two or more copies of a representation of size
  at least two never pass. Both are elementary, and they say which modules pass Kac's condition, not why nature would
  use it.
* **One half-spinor, one net family** (`half_spinor_one_family`): if `s X^c ∏_{i < m} (X^{a_i} − 1)` equals
  `N X^d ∏_{j < 5} (X^{b_j} − 1)` in `ℤ[X]`, with `s = ±1`, `N ≠ 0` and all exponents positive, then `m = 5` and
  `N = ±1` (the multiplicity of the root `1` and the leading coefficient). Read through the characters of the two
  half-spinors along a one-parameter subgroup (textbook, not formalised), a half-spinor of any size whose net content is
  a whole number of families carries one net family or one net mirror, for every action of the Standard Model's group:
  three never come from one half-spinor.
* **The lock's ring has no even unimodular Hermitian form** (`eisenstein_even_not_unimodular`): if `H` is an `n × n`
  Hermitian matrix, `n ≥ 1`, with entries in `ℤ[ω]` (`ω² + ω + 1 = 0`) and `x* H x` is an even integer for every
  `x ∈ ℤ[ω]^n`, then every entry of `H` lies in `2ℤ[ω]` and `|det H| ≠ 1`. The first step is the argument of Lemma 1
  of Kim, Kim and Park (arXiv 0809.0799) for `ℚ(√−3)`. The statement is elementary; it says that a rule asking for an
  even unimodular Hermitian lattice over the field's own ring never holds for the lock's field, in any rank.
* **The quaternion algebra `(2, 3)` over `ℚ` is a division algebra** (`quat_two_three_anisotropic`):
  `x² − 2y² − 3z² + 6w²` vanishes in integers only at zero (descent by `3`). Read through the textbook rule for
  rescaling a quadratic form (not formalised), it means that for a Hermitian form `h` of odd dimension over the
  lock's field the rational forms `h(x, x)` and `Tr h(x, x) = 2h(x, x)` have different Hasse invariants, so a rule
  about the Clifford algebra of "the" rational form of `h` has to say which of the two it means.
* **The gauge anomalies force complete families** (`sm_complete_families`): for net numbers (copies minus mirror
  copies) `n_Q, n_u, n_d, n_L, n_e` of the fields `Q, u^c, d^c, L, e^c`, the four gauge anomalies vanish exactly when
  the five numbers are equal, and the gravitational and Witten anomalies then vanish for every common value `N`.
  The anomalies make the family a unit; they do not count families.
* **Thirty short charges, and their two balanced halves** (`short_charges`, `short_charges_balanced`,
  `short_charges_two_halves`, `balanced_three`, `balanced_four`): a charge of the diagonal matrices of `SU(5)` is a
  vector of five whole numbers modulo `(1, 1, 1, 1, 1)`. It is shorter than a root, the charge of a force carrier,
  exactly when its entries take at most two neighbouring values: the zero charge and thirty others, `±eᵢ` and
  `±(eᵢ + eⱼ)`. For net numbers on the fifteen opposite pairs, the cubic anomaly vanishes along every traceless diagonal
  direction exactly for `N` copies of the ten `eᵢ + eⱼ` with the five `−eᵢ`, the family of `wedge_content`; so of the
  `2¹⁵` ways to take one charge from each pair exactly two balance, the family and its mirror image. With three or
  four variables only zero balances. No symmetry between the fifteen numbers is assumed; that `10 + 5̄` is anomaly-free
  is textbook. The statement was found after the answer was known, and `N` is free: one family, not three.
* **A home for the Higgs field** (`higgs_home`, `higgs_home_charges`, `higgs_home_unique`, `higgs_home_six`,
  `higgs_home_conditions`, `mirrors_keep_iff`, `mirrors_flip_iff`, `higgs_home_fields`, `higgs_hexagon`,
  `tilt_alone_keeps_directions`, `tilt_into_mirror`, `tilt_keeps_iff`, `tilt_keeps_charge`, `tilt_keeps_fields`,
  `tilt_ends`, `higgs_home_full_tilt`): published gauge-Higgs unification adds a sixth variable and a hidden direction
  whose two ends act as mirrors, diagonal matrices of signs; a component of the force field survives when both mirrors
  keep it, and a scalar when both flip it. For Lim and Maru's pair the 30 off-diagonal entries of six variables sort
  into the 8 of the Standard Model's forces, 4 scalars with the charges of one Higgs doublet and its conjugate, and 18
  removed. For any number of variables and any pair of such mirrors, forces in exactly a colour block and a weak block,
  no coloured scalar and at least one scalar force exactly one further variable, with the scalars joining it to the
  weak block: six variables for three colours and a weak pair. A nonzero scalar, a tilt, alone keeps a full set of
  commuting directions; moved into the second mirror it keeps a diagonal direction exactly when its fifth and sixth
  entries agree, so of isospin and hypercharge only their sum, the electric charge, survives, and the matrices kept are
  exactly the colour block and those diagonal directions: the two entries of the charged weak forces go. At full tilt
  the forces are those of a block of four variables. The construction, the survival rule and the sixth variable are
  taken from the sources and put in by hand, only mirrors that are diagonal matrices of signs are covered, and nothing
  here derives the Higgs field from arithmetic or fixes a mass. The statements were written after the answer was known.
* **The hill** (`hill_base_height`, `hill_dome`, `hill_top`, `hill_top_iff`, `hill_height_only`, `hill_mirror`,
  `hill_cos`, `hill_free_lean`, `hill_first_touch`, `hill_summit`, `hill_summit_cube`, `hill_standard_model`,
  `hill_standard_model_cell`): add one step `w` to a grid with steps `u`. The cell of the new grid, the volume of the
  box that its steps span, is the old cell times the height of `w` above the space of the old steps. It is at most the
  old cell times the length of `w`, with equality, for independent `u`, exactly when `w` is at right angles to them.
  It depends on `w` only through the height, so reversing the shadow of `w`, its part in the space of the old steps,
  changes nothing, and a step of length `|m|` that leans by the angle `θ` gives the old cell times `|m cos θ|`. If
  the new step has length `m` and a shadow at most half as long, a lean of at most 30 degrees, then added to a vector
  of the old space that is zero or at least as long as `m`, no whole multiple of it gives a nonzero vector shorter
  than `m`; if the shadow is `t` times a vector `x` of the old space of length `m`, the step minus `x` has squared
  length `2(1 − t)m²`, which is `m²` at `t = 1/2`. `n` steps of length `m` span a cell of at most `mⁿ`, and steps at
  right angles to one another span exactly that. For a hexagon's pair of steps and a third of the same length with
  overlaps `a, b`, the square of the cell is `6 − 2(a² + ab + b²)`: `6` only at `a = b = 0`, the root lattices `A₂`
  and `A₁` of the colour and weak forces side by side, and `4` at `(−1, 0)`, the root lattice `A₃`. This is textbook
  geometry, built on the library's `GramVolume`. That a grid moves, the rule of motion, the direction in which an
  energy changes with the cell and any link with the cosmological constant are not formalised, and the statements
  were written after the answer was known.
* **A fourth step** (`hill_fourth_step`, `hill_fourth_step_top`, `hill_fourth_step_free`, `hill_fourth_step_floor`,
  `hill_fourth_step_landing`, `hill_fourth_step_hypercharge`, `hill_fourth_step_six`): add a fourth step of the same
  length to the hexagon's pair and the step at right angles to it, the colour and weak forces side by side, with
  overlaps `a, b` with the pair and `c` with the third step. The square of the cell is
  `12 − 4(a² + ab + b²) − 3c²`: at most `12`, and `12` only when the new step is at right angles to the other three.
  No whole-number combination of the four steps, with coefficients not all zero, is shorter than the steps exactly on
  the prism `|a| ≤ 1`, `|b| ≤ 1`, `|a + b| ≤ 1`, `|c| ≤ 1`; there the square of the cell is at least `5`, and it is
  `5` exactly at the twelve corners. In five whole-number coordinates one corner has the overlaps of the root lattice
  `A₄` of `SU(5)` (textbook); there the part of the fourth step at right angles to the other three is one sixth of
  `(2, 2, 2, −3, −3)`, minus the hypercharges, and a whole multiple of it is a whole-number combination of the four
  steps exactly when the multiple is divisible by six. This is textbook lattice geometry. The five coordinates are put
  in by hand, nothing here says that a grid moves, twelve and six count corners and copies of a vector and not
  families, and the statements were written after the answer was known.
* **A grid of spacetime points** (`spacetime_ruler_mirrors`, `spacetime_ruler_forced`, `spacetime_ruler_overlaps`,
  `spacetime_ruler_gap_free`, `spacetime_frame`, `spacetime_frame_ruler`, `spacetime_basic_mirrors`,
  `spacetime_mirror`, `spacetime_corners`, `spacetime_corner_mirrors`, `spacetime_corner_six`, `spacetime_cell`,
  `spacetime_cell_symmetry`, `spacetime_cell_family`, `spacetime_cell_balanced`, `spacetime_cell_two_orientations`):
  measure the four steps of the last item with another ruler, a rule that gives a whole number, the overlap, to two
  lists of five whole numbers; the value of a list is its overlap with itself. A ruler that is unchanged when the
  first two coordinates of both lists are exchanged, or the second and third, or the last two, and that gives the
  first and third steps the value `2`, has on the four steps the plain table except for the value of the fourth step;
  the rulers `fiveRuler f`, the plain overlap plus `f` times the product of the sums of the first three entries, are
  such rulers, with that value `2 + f`. Every list of four whole numbers is the list of overlaps of some whole-number
  combination of the steps with the four steps exactly when `f = −1`: only that ruler has no gaps. With it the grid
  has a frame of four lists at right angles, three of value `1` and one of value `−1`, so it is the grid of
  whole-number points of a spacetime with three directions of space and one of time, and in the frame the charges `6Y`
  are the list `(1, 1, 1, 3)`. The mirror in a list that has overlap `1` with some whole-number list keeps the
  whole-number points exactly when the value of the list is `±1` or `±2`; the four steps have values `2, 2, 2, 1`, and
  the lists at right angles to three of them are the multiples of one of four corners, `(1, 1, 1, 3)` among them. The
  lists of value `2` at right angles to that corner are the six roots of `A₂` and the two of `A₁`, the root systems of
  the colour and weak forces (textbook), and a whole-number list is a whole-number combination of the three steps
  through the corner and of the corner exactly when six divides its overlap with the corner. Around the corner sit six
  lists of value `1`, three of value `0`, two of value `−1` and three of value `−2`, each kind taken to itself by the
  mirrors through the corner. The overlaps of the six, of the three of value `−2`, of the three of value `0` reversed,
  of the two of value `−1` and of the corner reversed with the three steps through the corner and with the corner are
  exactly the fifteen charges of one family, and with whole numbers of copies of the five kinds the sums of all
  products of three entries vanish exactly for whole multiples of that family, the cubic balance of
  `sm_complete_families` in other coordinates (by hand). The lattice geometry is published (Wall 1964, quoted by Lee,
  arXiv:2112.13500) with no mention of the charges of a family. Nothing here gives the grid a physical meaning: a grid
  of charges and a grid of spacetime points are different spaces. The five coordinates are put in by hand, the result
  is one family and not three, three and six count colours, corners and faces and not families, and the statements
  were written after the answer was known.
* **The Standard Model's fibre** (`fibre_twin`): of the sixteen toric fibres of F-theory, `F₁₁` gives the Standard
  Model's group and matter. A relabelling of the sixteen that preserves their network of Higgsings exchanges `F₁₁`
  with `F₁₂` (gauge algebra `su(2)² ⊕ u(1)²`), so no property of the network alone singles out the Standard Model's
  fibre. Over a base (`fibre_three_families`, `fibre_d3_families`), the D3-brane count of the three-family models with
  `S₇ = S₉ = K̄` (the two divisor classes that choose the fibration, both set to the anticanonical class of the base)
  allows exactly six positive values, `K̄³ = 2, 6, 10, 18, 30, 90`; generalised to `N` families it does not fix `N`:
  `N = K̄³/2` is always allowed, `K̄³ = 4` admits only `N = 2`, and `K̄³ = 2` admits `N = 1` and `N = 3`.

What this does not prove. That no *natural* arithmetic condition singles out the Standard Model is not a
mathematical statement until "natural" is fixed: any finite structure is singled out by an arithmetic description of
itself. What is proved is relative: the lock test sees only the lock's order and the field, so it also passes
`Sp(n)·U(1)` for every `n` (`lockRational_two`), anomaly cancellation fixes hypercharges only for a chosen particle
content (`hypercharge_unique` against `hypercharge_not_unique`; with `ν^c` not even together with the lock,
`lock_hypercharge_free`), it fixes no number of families by itself (`family_number_free`; in `families_eq_colours` the
number comes from the colours), nor do discrete and topological anomalies or the D3-brane count (`triality_families`,
`z16_families`, `wang_families`, `fibre_d3_families`), and the toric fibres of F-theory do not single out the Standard
Model's by their Higgsing network (`fibre_twin`). Singling the Standard Model out does not by itself make a condition an
anchor, which would also have to be canonical and take nothing from the Standard Model: every finite set of rational
points is exactly the set of rational zeros of a polynomial (`data_zero_set`), so any finite data are singled out by
some equation. Nor does measurement decide whether the exact constants have a rule, whatever language the rules are
written in: almost no list of real numbers has one (`described_null`), yet, if the language can write down every list of
fractions, every open window of values contains a list with a rule and a list without (`window_undecided`). What can
speak for a rule is that it is short: fewer than `2 ^ (L + 1)` outcomes of a measurement are predicted by a rule of at
most `L` binary letters (`short_rules_predict_few`). The physics is taken as given, not proved: the anomaly equations,
the counts modulo 9, 16 and 24, the trace-anomaly coefficients, the groups and Higgsings of F-theory's fibres and the
formula for the number of D3-branes. The form of that formula for `N` families is this project's and gives necessary
conditions only. The facts about compact Lie groups used to read these statements (the centres of the simple groups,
that `S(U(m) × U(n))` is the image of `U(1) × SU(m) × SU(n)` under the map in `lock_order`, and that central elements
act on an irreducible representation by a scalar) are textbook and are not proved here, as are the readings of the
spinor-family statements: that the subset sums are the weights of the exterior algebra, that a representation of `SU(s)`
is determined by its weights, that anomalies along diagonal directions determine them on all of `su(s)`, and that a
quadratic field containing `√−1` or `√−3` is `ℚ(i)` or `ℚ(√−3)`. The same goes for the lattice behind the statements on
link variables: that fixing the links of a maximal tree to `1` leaves, of all gauge transformations, only the
conjugation of all remaining links by one common element, and that counting measure is, up to a factor, the invariant
measure on a link with values in a countable group. For the bullets on the lock's ring with a prime inverted and on
quaternion groups, only statements about integers and rationals are proved. Not proved here: the step from these to
matrices and groups, which the docstrings explain; that an element of norm one in `ℤ[ω]` is a sixth root of unity; that
the lock of `S(U(n₁) × ⋯ × U(n_k))` has exponent `lcm(nᵢ)` for `k ≥ 3`; and the remark on `SU(4) ⊂ SU(5)`.
-/
import Mathlib
import GramVolume

namespace SMAnchor

/-! ### Rotation orders -/

/-- A divisor of `n > 0` with `φ(n) ≤ 2` has `φ ≤ 2`. -/
theorem totient_le_two_of_dvd {n d : ℕ} (hn : 0 < n) (h : n.totient ≤ 2) (hd : d ∣ n) :
    d.totient ≤ 2 :=
  (Nat.le_of_dvd (Nat.totient_pos.2 hn) (Nat.totient_dvd_of_dvd hd)).trans h

/-- **Rotation orders.** For `n > 0`, `φ(n) ≤ 2` exactly for `n = 1, 2, 3, 4, 6`, the orders of the rotations that map a
lattice in the plane to itself (the crystallographic restriction: textbook, not formalised here). -/
theorem totient_le_two_iff {n : ℕ} (hn : 0 < n) :
    n.totient ≤ 2 ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  constructor
  · intro h
    obtain ⟨a, m, hm2, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by norm_num)
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at hn
    obtain ⟨b, r, hr3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 3 (by norm_num)
    -- a prime factor of `r` would be at least 5, and its totient at least 4
    have hr : r = 1 := by
      by_contra hr1
      obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hr1
      have h1 := totient_le_two_of_dvd hn h ((hpr.mul_left (3 ^ b)).mul_left (2 ^ a))
      rw [Nat.totient_prime hp] at h1
      have h2 := hp.two_le
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact hm2 (hpr.mul_left _)
      have hp3 : p ≠ 3 := by
        rintro rfl
        exact hr3 hpr
      omega
    subst hr
    rw [mul_one] at h hn
    rw [mul_one]
    -- `8` and `9` do not divide `n`
    have ha : a ≤ 2 := by
      by_contra ha
      have h8 := totient_le_two_of_dvd hn h ((pow_dvd_pow (2 : ℕ) (by omega : 3 ≤ a)).mul_right (3 ^ b))
      rw [Nat.totient_prime_pow Nat.prime_two (by norm_num : 0 < 3)] at h8
      norm_num at h8
    have hb : b ≤ 1 := by
      by_contra hb
      have h9 := totient_le_two_of_dvd hn h ((pow_dvd_pow (3 : ℕ) (by omega : 2 ≤ b)).mul_left (2 ^ a))
      rw [Nat.totient_prime_pow Nat.prime_three (by norm_num : 0 < 2)] at h9
      norm_num at h9
    -- `12` does not divide `n`: `φ(12) = 4`
    have h12 : ¬ (a = 2 ∧ b = 1) := by
      rintro ⟨rfl, rfl⟩
      rw [Nat.totient_mul (Nat.Coprime.pow 2 1 (by norm_num : Nat.Coprime 2 3)),
        Nat.totient_prime_pow Nat.prime_two (by norm_num : 0 < 2),
        Nat.totient_prime_pow Nat.prime_three (by norm_num : 0 < 1)] at h
      norm_num at h
    rcases (by omega : (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨
        (a = 2 ∧ b = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · simp
    · exact (Nat.totient_prime Nat.prime_two).le.trans (by norm_num)
    · exact (Nat.totient_prime Nat.prime_three).le.trans (by norm_num)
    · calc Nat.totient 4 = Nat.totient (2 ^ 2) := by norm_num
        _ = 2 ^ (2 - 1) * (2 - 1) := Nat.totient_prime_pow Nat.prime_two (by norm_num : 0 < 2)
        _ ≤ 2 := by norm_num
    · calc Nat.totient 6 = Nat.totient (2 * 3) := by norm_num
        _ = Nat.totient 2 * Nat.totient 3 := Nat.totient_mul (by norm_num : Nat.Coprime 2 3)
        _ = (2 - 1) * (3 - 1) := by rw [Nat.totient_prime Nat.prime_two, Nat.totient_prime Nat.prime_three]
        _ ≤ 2 := by norm_num

/-- **Automorphisms of a cyclic group.** `ℤ/n` has at most two units (so at most the automorphisms `±1`) exactly
for `n = 1, 2, 3, 4, 6`. -/
theorem units_card_le_two_iff (n : ℕ) [NeZero n] :
    Fintype.card (ZMod n)ˣ ≤ 2 ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  rw [ZMod.card_units_eq_totient]
  exact totient_le_two_iff (Nat.pos_of_ne_zero (NeZero.ne n))

/-! ### Roots of unity in a quadratic field -/

/-- **Roots of unity in a quadratic field.** A field of degree 2 over `ℚ` has a primitive `n`-th root of unity only
for `n = 1, 2, 3, 4, 6`. -/
theorem order_of_primitiveRoot {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]
    (hK : Module.finrank ℚ K = 2) {ζ : K} {n : ℕ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  have h : (minpoly ℚ ζ).natDegree ≤ Module.finrank ℚ K := minpoly.natDegree_le ζ
  rw [hK, ← Polynomial.cyclotomic_eq_minpoly_rat hζ hn, Polynomial.natDegree_cyclotomic] at h
  exact (totient_le_two_iff hn).1 h

/-- A cube root of unity `ω ≠ 1` has `(2ω + 1)² = −3`. -/
theorem sq_eq_neg_three_of_cube {K : Type*} [Field K] {ω : K} (h3 : ω ^ 3 = 1) (h1 : ω ≠ 1) :
    (2 * ω + 1) ^ 2 = -3 := by
  have h0 : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination h3
  have h2 : ω ^ 2 + ω + 1 = 0 := (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 h1)
  linear_combination 4 * h2

/-- A field with a primitive root of unity of order 3 or 6 contains a square root of `−3`. -/
theorem sq_eq_neg_three {K : Type*} [Field K] {ζ : K} {n : ℕ} (hζ : IsPrimitiveRoot ζ n)
    (hn : n = 3 ∨ n = 6) : ∃ x : K, x ^ 2 = -3 := by
  rcases hn with rfl | rfl
  · refine ⟨2 * ζ + 1, sq_eq_neg_three_of_cube hζ.pow_eq_one fun h => ?_⟩
    have h' : (3 : ℕ) ∣ 1 := (hζ.pow_eq_one_iff_dvd 1).1 (by rw [pow_one]; exact h)
    omega
  · refine ⟨2 * ζ ^ 2 + 1, sq_eq_neg_three_of_cube ?_ fun h => ?_⟩
    · calc (ζ ^ 2) ^ 3 = ζ ^ 6 := by ring
        _ = 1 := hζ.pow_eq_one
    · have h' : (6 : ℕ) ∣ 2 := (hζ.pow_eq_one_iff_dvd 2).1 h
      omega

/-- A field with a primitive fourth root of unity contains a square root of `−1`. -/
theorem sq_eq_neg_one {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 4) : ∃ x : K, x ^ 2 = -1 := by
  refine ⟨ζ, ?_⟩
  have h0 : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by linear_combination hζ.pow_eq_one
  have h2 : ζ ^ 2 ≠ 1 := fun h => by
    have h' : (4 : ℕ) ∣ 2 := (hζ.pow_eq_one_iff_dvd 2).1 h
    omega
  linear_combination (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 h2)

/-- **The quadratic fields with more roots of unity than `±1`.** A field of degree 2 over `ℚ` with a primitive
`n`-th root of unity, `n > 2`, has `n = 3` or `6` and contains `√−3`, or has `n = 4` and contains `√−1`. -/
theorem quadratic_roots_of_unity {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]
    (hK : Module.finrank ℚ K = 2) {ζ : K} {n : ℕ} (hn : 2 < n) (hζ : IsPrimitiveRoot ζ n) :
    ((n = 3 ∨ n = 6) ∧ ∃ x : K, x ^ 2 = -3) ∨ (n = 4 ∧ ∃ x : K, x ^ 2 = -1) := by
  rcases order_of_primitiveRoot hK (by omega) hζ with h | h | h | h | h
  · omega
  · omega
  · exact Or.inl ⟨Or.inl h, sq_eq_neg_three hζ (Or.inl h)⟩
  · subst h
    exact Or.inr ⟨rfl, sq_eq_neg_one hζ⟩
  · exact Or.inl ⟨Or.inr h, sq_eq_neg_three hζ (Or.inr h)⟩

/-! ### The lock test -/

/-- A lock of order `m` is made of rational points over `K` when `K` has a primitive `m`-th root of unity. -/
def LockRational (K : Type*) [Field K] (m : ℕ) : Prop :=
  ∃ ζ : K, IsPrimitiveRoot ζ m

/-- In characteristic zero, a square root `x` of `−3` gives the primitive sixth root of unity `ζ = (1 + x)/2`. -/
theorem primitiveRoot_six_of_sq {K : Type*} [Field K] [CharZero K] {x ζ : K} (hx : x ^ 2 = -3)
    (hζ : 2 * ζ = 1 + x) : IsPrimitiveRoot ζ 6 := by
  have h4 : (4 : K) * (ζ ^ 2 - ζ + 1) = 0 := by linear_combination (2 * ζ - 1 + x) * hζ + hx
  have h0 : ζ ^ 2 - ζ + 1 = 0 := (mul_eq_zero.1 h4).resolve_left (by norm_num)
  have h3 : ζ ^ 3 = -1 := by linear_combination (ζ + 1) * h0
  have h6 : ζ ^ 6 = 1 := by linear_combination (ζ ^ 3 - 1) * h3
  refine IsPrimitiveRoot.mk_of_lt ζ (by norm_num) h6 fun l hl0 hl6 hl => ?_
  interval_cases l
  · have h' : (1 : K) = 0 := by linear_combination h0 - ζ * hl
    norm_num at h'
  · have h' : (3 : K) = 0 := by linear_combination (ζ + 2) * h0 - (ζ + 1) * hl
    norm_num at h'
  · have h' : (2 : K) = 0 := by linear_combination h3 - hl
    norm_num at h'
  · have h' : (3 : K) = 0 := by linear_combination (1 - (ζ - 2) * (ζ ^ 2 + ζ)) * h0 + (ζ - 2) * hl
    norm_num at h'
  · have h' : (1 : K) = 0 := by
      linear_combination (1 - (ζ - 1) * (ζ ^ 3 + ζ ^ 2 - 1)) * h0 + (ζ - 1) * hl
    norm_num at h'

/-- **The lock test for order 6.** Over a field of characteristic zero a lock of order 6 is made of rational
points exactly when the field contains a square root of `−3`. -/
theorem lockRational_six_iff (K : Type*) [Field K] [CharZero K] :
    LockRational K 6 ↔ ∃ x : K, x ^ 2 = -3 := by
  constructor
  · rintro ⟨ζ, hζ⟩
    exact sq_eq_neg_three hζ (Or.inr rfl)
  · rintro ⟨x, hx⟩
    exact ⟨(1 + x) / 2, primitiveRoot_six_of_sq hx (by ring)⟩

/-- **The lock test for order 2.** Over every field of characteristic zero a lock of order 2 is made of rational
points: the test passes `Sp(n)·U(1) = (Sp(n) × U(1))/Z₂` for every `n`. -/
theorem lockRational_two (K : Type*) [Field K] [CharZero K] : LockRational K 2 :=
  ⟨-1, IsPrimitiveRoot.neg_one 0 (by norm_num)⟩

/-- **The lock test over a quadratic field** sees only the order: it passes at most the orders `1, 2, 3, 4, 6`. -/
theorem lockRational_quadratic {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]
    (hK : Module.finrank ℚ K = 2) {m : ℕ} (hm : 0 < m) (h : LockRational K m) :
    m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 := by
  obtain ⟨ζ, hζ⟩ := h
  exact order_of_primitiveRoot hK hm hζ

/-! ### The lock -/

/-- **The lock.** On `F^× × SL₂(F) × SL₃(F)`, if `(s³A, s⁻²B)` is the identity then `s⁶ = 1`, `A = s⁻³` and
`B = s²` (scalar matrices). -/
theorem lock_kernel {F : Type*} [Field F] {s : F} (hs : s ≠ 0) {A : Matrix (Fin 2) (Fin 2) F}
    {B : Matrix (Fin 3) (Fin 3) F} (hA : A.det = 1) (h2 : s ^ 3 • A = 1) (h3 : s⁻¹ ^ 2 • B = 1) :
    s ^ 6 = 1 ∧ A = s⁻¹ ^ 3 • (1 : Matrix (Fin 2) (Fin 2) F) ∧
      B = s ^ 2 • (1 : Matrix (Fin 3) (Fin 3) F) := by
  have hA' : A = s⁻¹ ^ 3 • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [← h2, smul_smul, ← mul_pow, inv_mul_cancel₀ hs, one_pow, one_smul]
  have hB' : B = s ^ 2 • (1 : Matrix (Fin 3) (Fin 3) F) := by
    rw [← h3, smul_smul, ← mul_pow, mul_inv_cancel₀ hs, one_pow, one_smul]
  refine ⟨?_, hA', hB'⟩
  have hdet := hA
  rw [hA', Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at hdet
  exact inv_eq_one.1 (by rw [← hdet]; ring)

/-- Each `(s, s⁻³, s²)` with `s⁶ = 1` lies in `F^× × SL₂(F) × SL₃(F)` and maps to the identity. -/
theorem lock_mem_kernel {F : Type*} [Field F] {s : F} (h6 : s ^ 6 = 1) :
    (s⁻¹ ^ 3 • (1 : Matrix (Fin 2) (Fin 2) F)).det = 1 ∧ (s ^ 2 • (1 : Matrix (Fin 3) (Fin 3) F)).det = 1 ∧
      s ^ 3 • s⁻¹ ^ 3 • (1 : Matrix (Fin 2) (Fin 2) F) = 1 ∧
      s⁻¹ ^ 2 • s ^ 2 • (1 : Matrix (Fin 3) (Fin 3) F) = 1 := by
  have hs : s ≠ 0 := by
    rintro rfl
    norm_num at h6
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one,
      show (s⁻¹ ^ 3) ^ 2 = (s ^ 6)⁻¹ by ring, h6, inv_one]
  · rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, show (s ^ 2) ^ 3 = s ^ 6 by ring, h6]
  · rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hs, one_pow, one_smul]
  · rw [smul_smul, ← mul_pow, inv_mul_cancel₀ hs, one_pow, one_smul]

/-! ### The groups `S(U(m) × U(n))` -/

/-- `(n / gcd(m, n))·m = lcm(m, n)`. -/
theorem lcm_eq_div_mul (m n : ℕ) : n / Nat.gcd m n * m = Nat.lcm m n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hg : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.gcd_mul_lcm, mul_comm (n / _) m, ← mul_assoc, mul_comm (Nat.gcd m n) m, mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)]

/-- **The lock of `S(U(m) × U(n))`.** With `g = gcd(m, n)`, `S(U(m) × U(n))` is the image of `(s, A, B) ↦ (s^{n/g}A,
s^{−m/g}B)` on `U(1) × SU(m) × SU(n)` (textbook, not proved here). Over any field, an element of `F^× × SL_m(F) ×
SL_n(F)` in the kernel of this map has `s^{lcm(m, n)} = 1`, `A = s^{−n/g}` and `B = s^{m/g}`. The kernel is known (J. M.
Møller, arXiv:1106.5650, p. 31). -/
theorem lock_order {F : Type*} [Field F] {m n : ℕ} {s : F} (hs : s ≠ 0)
    {A : Matrix (Fin m) (Fin m) F} {B : Matrix (Fin n) (Fin n) F} (hA : A.det = 1)
    (h2 : s ^ (n / Nat.gcd m n) • A = 1) (h3 : (s ^ (m / Nat.gcd m n))⁻¹ • B = 1) :
    s ^ Nat.lcm m n = 1 ∧ A = (s ^ (n / Nat.gcd m n))⁻¹ • (1 : Matrix (Fin m) (Fin m) F) ∧
      B = s ^ (m / Nat.gcd m n) • (1 : Matrix (Fin n) (Fin n) F) := by
  have hA' : A = (s ^ (n / Nat.gcd m n))⁻¹ • (1 : Matrix (Fin m) (Fin m) F) := by
    rw [← h2, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hs), one_smul]
  have hB' : B = s ^ (m / Nat.gcd m n) • (1 : Matrix (Fin n) (Fin n) F) := by
    rw [← h3, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hs), one_smul]
  refine ⟨?_, hA', hB'⟩
  have hdet := hA
  rw [hA', Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, inv_pow, inv_eq_one, ← pow_mul,
    lcm_eq_div_mul] at hdet
  exact hdet

/-- With `g = gcd(m, n)`, each `s` with `s^{lcm(m, n)} = 1` gives scalar matrices `s^{−n/g}` and `s^{m/g}` of
determinant `1`. For `s ≠ 0` the element `(s, s^{−n/g}, s^{m/g})` is then in the kernel of the map in `lock_order`: that
it maps to the identity is immediate. -/
theorem lock_order_mem {F : Type*} [Field F] {m n : ℕ} {s : F} (hl : s ^ Nat.lcm m n = 1) :
    ((s ^ (n / Nat.gcd m n))⁻¹ • (1 : Matrix (Fin m) (Fin m) F)).det = 1 ∧
      (s ^ (m / Nat.gcd m n) • (1 : Matrix (Fin n) (Fin n) F)).det = 1 := by
  constructor
  · rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, inv_pow, ← pow_mul, lcm_eq_div_mul, hl,
      inv_one]
  · rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, ← pow_mul, Nat.gcd_comm, lcm_eq_div_mul n m,
      Nat.lcm_comm, hl]

/-- **The lock test on `S(U(m) × U(n))`.** For `1 ≤ m ≤ n` the lock's order `lcm(m, n)` has `φ ≤ 2` for exactly thirteen
pairs. A lock made of rational points over a quadratic field has such an order (`lockRational_quadratic`), and each of
these orders occurs over an imaginary one: `1, 2, 3, 6` over `ℚ(√−3)` and `4` over `ℚ(i)` (textbook). -/
theorem lock_quadratic_pairs {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (Nat.lcm m n).totient ≤ 2 ↔
      (m = 1 ∧ (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6)) ∨ (m = 2 ∧ (n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6)) ∨
        (m = 3 ∧ (n = 3 ∨ n = 6)) ∨ (m = 4 ∧ n = 4) ∨ (m = 6 ∧ n = 6) := by
  have hpos : 0 < Nat.lcm m n := Nat.lcm_pos (by omega) (by omega)
  have hl : n ≤ Nat.lcm m n := Nat.le_of_dvd hpos (Nat.dvd_lcm_right m n)
  rw [totient_le_two_iff hpos]
  by_cases hn : n < 7
  · have hm7 : m < 7 := by omega
    interval_cases m <;> interval_cases n <;> decide
  · constructor <;> intro h <;> omega

/-- **The largest lock.** For `1 ≤ m ≤ n` the lock has order 6, the largest order allowed over an imaginary
quadratic field and that of the units `±1, ±ω, ±ω²` of `ℤ[ω]`, for exactly five pairs:
`(1, 6), (2, 3), (2, 6), (3, 6), (6, 6)`. -/
theorem lcm_six_iff {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Nat.lcm m n = 6 ↔
      (m = 1 ∧ n = 6) ∨ (m = 2 ∧ n = 3) ∨ (m = 2 ∧ n = 6) ∨ (m = 3 ∧ n = 6) ∨ (m = 6 ∧ n = 6) := by
  have hpos : 0 < Nat.lcm m n := Nat.lcm_pos (by omega) (by omega)
  have hl : n ≤ Nat.lcm m n := Nat.le_of_dvd hpos (Nat.dvd_lcm_right m n)
  by_cases hn : n < 7
  · have hm7 : m < 7 := by omega
    interval_cases m <;> interval_cases n <;> decide
  · constructor <;> intro h <;> omega

/-- **Of the groups `S(U(m) × U(n))` whose lock has order 6, the Standard Model's is the smallest.** Among these five
groups, `1 ≤ m ≤ n`, `S(U(2) × U(3))` has the least dimension, `m² + n² − 1 = 12`; the others have 36, 39, 44 and 71. -/
theorem sm_smallest {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (h : Nat.lcm m n = 6) :
    12 ≤ m ^ 2 + n ^ 2 - 1 ∧ (m ^ 2 + n ^ 2 - 1 = 12 ↔ m = 2 ∧ n = 3) := by
  rcases (lcm_six_iff hm hmn).1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-! ### The lock on the particles -/

/-- The phase by which the lock's generator `(ζ, ζ⁻³, ζ²)` acts on a multiplet with `6Y = y`, weak isospin
`j₂/2` and triality `t`: `ζ^y` from `U(1)`, `(ζ⁻³)^j₂` from the centre of `SU(2)` (which acts on isospin `j` by
`(−1)^{2j}`) and `(ζ²)^t` from the centre of `SU(3)`. -/
def lockPhase {K : Type*} [Field K] (ζ : K) (y j₂ t : ℤ) : K :=
  ζ ^ y * (ζ ^ (-3 : ℤ)) ^ j₂ * (ζ ^ (2 : ℤ)) ^ t

theorem lockPhase_eq {K : Type*} [Field K] {ζ : K} (hζ : ζ ≠ 0) (y j₂ t : ℤ) :
    lockPhase ζ y j₂ t = ζ ^ (y - 3 * j₂ + 2 * t) := by
  rw [lockPhase, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hζ, ← zpow_add₀ hζ]
  congr 1
  ring

/-- **The lock on a multiplet.** The lock's generator acts trivially exactly when `6 ∣ 6Y − 3·2j + 2t`. -/
theorem lockPhase_eq_one_iff {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 6) (y j₂ t : ℤ) :
    lockPhase ζ y j₂ t = 1 ↔ (6 : ℤ) ∣ y - 3 * j₂ + 2 * t := by
  rw [lockPhase_eq (hζ.ne_zero (by norm_num))]
  exact_mod_cast hζ.zpow_eq_one_iff_dvd (y - 3 * j₂ + 2 * t)

/-- **The lock on the particles.** The lock acts trivially on one family of the Standard Model, on a right-handed
neutrino and on the Higgs field, given as `(6Y, 2j, t)`: `Q = (1, 1, 1)`, `u^c = (−4, 0, 2)`, `d^c = (2, 0, 2)`,
`L = (−3, 1, 0)`, `e^c = (6, 0, 0)`, `ν^c = (0, 0, 0)` and `H = (3, 1, 0)`. -/
theorem sm_lock_trivial {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 6) :
    lockPhase ζ 1 1 1 = 1 ∧ lockPhase ζ (-4) 0 2 = 1 ∧ lockPhase ζ 2 0 2 = 1 ∧ lockPhase ζ (-3) 1 0 = 1 ∧
      lockPhase ζ 6 0 0 = 1 ∧ lockPhase ζ 0 0 0 = 1 ∧ lockPhase ζ 3 1 0 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [lockPhase_eq_one_iff hζ] <;> omega

/-! ### The lock's ring with a prime inverted -/

/-- The norm form `x² − xy + y²` of `ℤ[ω]` vanishes only at `0`. -/
private lemma eis_norm_eq_zero {x y : ℤ} (h : x ^ 2 - x * y + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  have hy : y = 0 := mul_self_eq_zero.mp (le_antisymm (by nlinarith [sq_nonneg (2 * x - y)]) (mul_self_nonneg y))
  subst hy
  exact ⟨mul_self_eq_zero.mp (le_antisymm (by nlinarith) (mul_self_nonneg x)), rfl⟩

/-- **Inverting `√−3` leaves `U(2)` monomial.** If two norms `N(x + yω) = x² − xy + y²` from `ℤ[ω]` add up to a
power of `3`, one of the two numbers is `0`. Every element of `ℤ[ω, 1/3]` is `α/√−3^k` with `α ∈ ℤ[ω]`, so a row
`(α, β)/√−3^k` of a unitary matrix over `ℤ[ω, 1/3]` has `N(α) + N(β) = 3^k` and a zero entry: every matrix in
`U(2, ℤ[ω, 1/3])` is monomial, as every matrix in `U(2, ℤ[ω])` is (`k = 0`). Its nonzero entries have norm one and
are sixth roots of unity (unique factorisation in `ℤ[ω]`, not formalised). The proof divides by `√−3`: three
divides `N(x + yω)` exactly when it divides `x + y`. -/
theorem eisenstein_two_norms_three_pow (k : ℕ) :
    ∀ x y z w : ℤ, x ^ 2 - x * y + y ^ 2 + (z ^ 2 - z * w + w ^ 2) = 3 ^ k → (x = 0 ∧ y = 0) ∨ (z = 0 ∧ w = 0) := by
  induction k with
  | zero =>
    intro x y z w h
    have h1 : 0 ≤ x ^ 2 - x * y + y ^ 2 := by nlinarith [sq_nonneg (2 * x - y), sq_nonneg y]
    have h2 : 0 ≤ z ^ 2 - z * w + w ^ 2 := by nlinarith [sq_nonneg (2 * z - w), sq_nonneg w]
    rw [pow_zero] at h
    rcases (show x ^ 2 - x * y + y ^ 2 = 0 ∨ z ^ 2 - z * w + w ^ 2 = 0 by omega) with h0 | h0
    · exact Or.inl (eis_norm_eq_zero h0)
    · exact Or.inr (eis_norm_eq_zero h0)
  | succ k ih =>
    intro x y z w h
    have hd : (3 : ℤ) ∣ x ^ 2 - x * y + y ^ 2 + (z ^ 2 - z * w + w ^ 2) := by
      rw [h, pow_succ]
      exact dvd_mul_left 3 _
    have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 - x * y + y ^ 2 + (z ^ 2 - z * w + w ^ 2)) 3).2
      (by exact_mod_cast hd)
    push_cast at h3
    have key : ∀ a b c d : ZMod 3, a ^ 2 - a * b + b ^ 2 + (c ^ 2 - c * d + d ^ 2) = 0 → a + b = 0 ∧ c + d = 0 := by
      decide
    obtain ⟨hab, hcd⟩ := key _ _ _ _ h3
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x + y) 3).1 (by push_cast; exact hab)
    obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z + w) 3).1 (by push_cast; exact hcd)
    push_cast at hm hn
    obtain rfl : y = 3 * m - x := by linarith
    obtain rfl : w = 3 * n - z := by linarith
    have h' : 3 * ((x - m) ^ 2 - (x - m) * m + m ^ 2 + ((z - n) ^ 2 - (z - n) * n + n ^ 2)) = 3 * 3 ^ k := by
      linear_combination h
    rcases ih _ _ _ _ (mul_left_cancel₀ (by norm_num) h') with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

/-- **Inverting `2` adds no element of norm one.** If `N(x + yω) = 4^k` then `2^k` divides `x` and `y`. An element
`α/2^k` of `ℤ[ω, 1/2]` of norm one has `N(α) = 4^k`, so it lies in `ℤ[ω]` and is one of the six units:
`U(1, ℤ[ω, 1/2])` is still the lock's `μ₆`. The proof uses that `N(x + yω)` is odd unless `x` and `y` are even. -/
theorem eisenstein_norm_four_pow (k : ℕ) : ∀ x y : ℤ, x ^ 2 - x * y + y ^ 2 = 4 ^ k → 2 ^ k ∣ x ∧ 2 ^ k ∣ y := by
  induction k with
  | zero => intro x y _; simp
  | succ k ih =>
    intro x y h
    have hd : (2 : ℤ) ∣ x ^ 2 - x * y + y ^ 2 := by
      rw [h, pow_succ]
      exact dvd_mul_of_dvd_right (by norm_num) _
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 - x * y + y ^ 2) 2).2 (by exact_mod_cast hd)
    push_cast at h2
    have key : ∀ a b : ZMod 2, a ^ 2 - a * b + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
    obtain ⟨ha, hb⟩ := key _ _ h2
    obtain ⟨u, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).1 ha
    obtain ⟨v, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 2).1 hb
    push_cast at h ⊢
    have h' : 4 * (u ^ 2 - u * v + v ^ 2) = 4 * 4 ^ k := by linear_combination h
    obtain ⟨hu, hv⟩ := ih u v (mul_left_cancel₀ (by norm_num) h')
    rw [pow_succ']
    exact ⟨mul_dvd_mul_left 2 hu, mul_dvd_mul_left 2 hv⟩

/-- **Inverting `2`, `√−3` or `7`: an example of what each allows.** `N(1) + N(1 + 2ω) = 1 + 3 = 2²`, so `(1, √−3)/2`
(with `√−3 = 1 + 2ω`) is a row of `[[1, √−3], [√−3, 1]]/2 ∈ SU(2, ℤ[ω, 1/2])`, which is not monomial;
`N(1) + N(1) + N(1) = 3`, so `(1, 1, 1)/√−3` is a row of the discrete Fourier matrix `(ω^{ij})/√−3 ∈ U(3, ℤ[ω, 1/3])`;
and `N(8 + 5ω) = 7²` with `7 ∤ 8`, so `(8 + 5ω)/7 = (3 + ω)²/7` has norm one and lies outside `ℤ[ω]`, hence is not a
root of unity, and `U(1, ℤ[ω, 1/7])` is infinite. -/
theorem eisenstein_prime_witnesses :
    (1 : ℤ) ^ 2 - 1 * 0 + 0 ^ 2 + (1 ^ 2 - 1 * 2 + 2 ^ 2) = 2 ^ 2 ∧ 3 * ((1 : ℤ) ^ 2 - 1 * 0 + 0 ^ 2) = 3 ∧
      (8 : ℤ) ^ 2 - 8 * 5 + 5 ^ 2 = 7 ^ 2 ∧ ¬ (7 : ℤ) ∣ 8 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by omega⟩

/-! ### No quaternion group over the lock's field -/

/-- **Seven times a nonzero square is not a sum of three squares.** If `a² + b² + c² = 7m²` in integers then
`m = 0`: for odd `m` the right side is `7` modulo `8`, which no sum of three squares is, and for even `m` the left
side is divisible by `4`, so `a`, `b`, `c` are even and the equation descends to `m/2`. -/
theorem three_sq_ne_seven_sq : ∀ m : ℕ, ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = 7 * (m : ℤ) ^ 2 → m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a b c h
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · by_contra hm
      have hd : (4 : ℤ) ∣ a ^ 2 + b ^ 2 + c ^ 2 := ⟨7 * (k : ℤ) ^ 2, by rw [h, hk]; push_cast; ring⟩
      have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2 + c ^ 2) 4).2 (by exact_mod_cast hd)
      push_cast at h4
      have key : ∀ x y z : ZMod 4, x ^ 2 + y ^ 2 + z ^ 2 = 0 → 2 * x = 0 ∧ 2 * y = 0 ∧ 2 * z = 0 := by decide
      obtain ⟨ha, hb, hc⟩ := key _ _ _ h4
      obtain ⟨a', ha'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * a) 4).1 (by push_cast; exact ha)
      obtain ⟨b', hb'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * b) 4).1 (by push_cast; exact hb)
      obtain ⟨c', hc'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * c) 4).1 (by push_cast; exact hc)
      push_cast at ha' hb' hc'
      have hk' : (m : ℤ) = 2 * k := by rw [hk]; push_cast; ring
      have h4' : 4 * (a' ^ 2 + b' ^ 2 + c' ^ 2) = 4 * (7 * (k : ℤ) ^ 2) := by
        have ea : a = 2 * a' := by linarith
        have eb : b = 2 * b' := by linarith
        have ec : c = 2 * c' := by linarith
        rw [ea, eb, ec, hk'] at h
        linear_combination h
      have hk0 := ih k (by omega) a' b' c' (mul_left_cancel₀ (by norm_num) h4')
      omega
    · exfalso
      subst hk
      have h8 := congrArg (Int.cast : ℤ → ZMod 8) h
      push_cast at h8
      have odd8 : ∀ w : ZMod 8, (2 * w + 1) ^ 2 = 1 := by decide
      rw [odd8, mul_one] at h8
      have key : ∀ x y z : ZMod 8, x ^ 2 + y ^ 2 + z ^ 2 ≠ 7 := by decide
      exact key _ _ _ h8

/-- **Seven is not a sum of three rational squares** (`three_sq_ne_seven_sq` after clearing denominators). -/
theorem rat_three_sq_ne_seven (p q r : ℚ) (h : p ^ 2 + q ^ 2 + r ^ 2 = 7) : False := by
  have hq : ((p.num * q.den * r.den) ^ 2 + (q.num * p.den * r.den) ^ 2 + (r.num * p.den * q.den) ^ 2 : ℚ) =
      7 * ((p.den : ℚ) * q.den * r.den) ^ 2 := by
    rw [← Rat.mul_den_eq_num p, ← Rat.mul_den_eq_num q, ← Rat.mul_den_eq_num r]
    linear_combination ((p.den : ℚ) * q.den * r.den) ^ 2 * h
  have hz : (p.num * q.den * r.den) ^ 2 + (q.num * p.den * r.den) ^ 2 + (r.num * p.den * q.den) ^ 2 =
      7 * ((p.den * q.den * r.den : ℕ) : ℤ) ^ 2 := by
    have h' : (((p.num * q.den * r.den) ^ 2 + (q.num * p.den * r.den) ^ 2 + (r.num * p.den * q.den) ^ 2 : ℤ) : ℚ) =
        ((7 * ((p.den * q.den * r.den : ℕ) : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast
      linear_combination hq
    exact_mod_cast h'
  exact Nat.mul_ne_zero (Nat.mul_ne_zero p.den_nz q.den_nz) r.den_nz (three_sq_ne_seven_sq _ _ _ _ hz)

/-- **`SU(2)` over the lock's field contains no quaternion group.** An element of `SU(2)` (standard Hermitian form)
with entries in `ℚ(√−3)` that squares to `−1` has trace `0`, so it is `[[s√−3, u + v√−3], [−u + v√−3, −s√−3]]` with
rational `s, u, v` and `3s² + u² + 3v² = 1`; two such elements `g, h` satisfy `gh + hg = −2(3ss′ + uu′ + 3vv′)`. A
quaternion group `Q₈ = {±1, ±g, ±h, ±gh}` would therefore give the rationals below, and there are none, whatever
denominators are allowed. The proof: for an orthonormal pair `x, y` of the form `3s² + u² + 3v²`, the Gram determinant
of `x, y, w` equals `9` times the square of the determinant of `x, y, w`, which for `w = (1, 2, 0)`, of value
`3 + 4 = 7`, writes `7` as a sum of three rational squares (`rat_three_sq_ne_seven`). -/
theorem eisenstein_su2_no_quaternion (s u v s' u' v' : ℚ) (h₁ : 3 * s ^ 2 + u ^ 2 + 3 * v ^ 2 = 1)
    (h₂ : 3 * s' ^ 2 + u' ^ 2 + 3 * v' ^ 2 = 1) (h₃ : 3 * s * s' + u * u' + 3 * v * v' = 0) : False :=
  rat_three_sq_ne_seven (3 * s + 2 * u) (3 * s' + 2 * u') (3 * (u * v' - v * u' - 2 * (s * v' - v * s'))) (by
    linear_combination (7 * (3 * s' ^ 2 + u' ^ 2 + 3 * v' ^ 2) - (3 * s' + 2 * u') ^ 2) * h₁ +
      (7 - (3 * s + 2 * u) ^ 2) * h₂ +
      (2 * (3 * s + 2 * u) * (3 * s' + 2 * u') - 7 * (3 * s * s' + u * u' + 3 * v * v')) * h₃)

/-- **Over the Gaussian field the quaternion group is there.** With entries in `ℚ(i)` the same description gives
`[[si, u + vi], [−u + vi, −si]]` with `s² + u² + v² = 1` and the anticommutator `−2(ss′ + uu′ + vv′)`, and
`diag(i, −i)` and `[[0, 1], [−1, 0]]` are such a pair. -/
theorem gaussian_su2_quaternion :
    ∃ s u v s' u' v' : ℚ, s ^ 2 + u ^ 2 + v ^ 2 = 1 ∧ s' ^ 2 + u' ^ 2 + v' ^ 2 = 1 ∧ s * s' + u * u' + v * v' = 0 :=
  ⟨1, 0, 0, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩

/-- **Another Hermitian form over the same field does have a quaternion group.** For the form `|x|² + 2|y|²` over
`ℚ(√−3)` the elements of determinant `1` that square to `−1` are `[[s√−3, −u + v√−3], [(u + v√−3)/2, −s√−3]]` with
rational `s, u, v` and `3s² + (u² + 3v²)/2 = 1`, two of them satisfy `gh + hg = −2(3ss′ + (uu′ + 3vv′)/2)`, and the
rationals below are an anticommuting pair. So `eisenstein_su2_no_quaternion` is a statement about the standard form
`|x|² + |y|²`, not about the field alone. -/
theorem eisenstein_other_form_quaternion :
    ∃ s u v s' u' v' : ℚ, 3 * s ^ 2 + (u ^ 2 + 3 * v ^ 2) / 2 = 1 ∧ 3 * s' ^ 2 + (u' ^ 2 + 3 * v' ^ 2) / 2 = 1 ∧
      3 * s * s' + (u * u' + 3 * v * v') / 2 = 0 :=
  ⟨1 / 3, 0, 2 / 3, 1 / 3, 1, -1 / 3, by norm_num, by norm_num, by norm_num⟩

/-- **Three times a nonzero square is not a sum of two squares.** If `a² + b² = 3m²` in integers then `m = 0`: modulo
`3` a sum of two squares vanishes only if both do, so `3` divides `a`, `b` and then `m`, and the equation descends to
`m/3`. -/
theorem two_sq_ne_three_sq : ∀ m : ℕ, ∀ a b : ℤ, a ^ 2 + b ^ 2 = 3 * (m : ℤ) ^ 2 → m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a b h
    by_contra hm
    have hd : (3 : ℤ) ∣ a ^ 2 + b ^ 2 := ⟨(m : ℤ) ^ 2, h⟩
    have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) 3).2 (by exact_mod_cast hd)
    push_cast at h3
    have key : ∀ x y : ZMod 3, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
    obtain ⟨ha, hb⟩ := key _ _ h3
    obtain ⟨a', ha'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 ha
    obtain ⟨b', hb'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).1 hb
    push_cast at ha' hb'
    have h1 : (m : ℤ) ^ 2 = 3 * (a' ^ 2 + b' ^ 2) := by
      refine mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) ?_
      rw [ha', hb'] at h
      linear_combination (-1 : ℤ) * h
    have hm3 : 3 ∣ m ^ 2 := by
      have hz : (3 : ℤ) ∣ (m : ℤ) ^ 2 := ⟨_, h1⟩
      exact_mod_cast hz
    obtain ⟨k, hk⟩ := Nat.prime_three.dvd_of_dvd_pow hm3
    have hk' : (m : ℤ) = 3 * k := by exact_mod_cast hk
    have h2 : a' ^ 2 + b' ^ 2 = 3 * (k : ℤ) ^ 2 := by
      refine mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) ?_
      rw [hk'] at h1
      linear_combination (-1 : ℤ) * h1
    have hk0 := ih k (by omega) a' b' h2
    omega

/-- **Three is not a sum of two rational squares** (`two_sq_ne_three_sq` after clearing denominators). -/
theorem rat_two_sq_ne_three (x y : ℚ) (h : x ^ 2 + y ^ 2 = 3) : False := by
  have hq : ((x.num * y.den) ^ 2 + (y.num * x.den) ^ 2 : ℚ) = 3 * ((x.den : ℚ) * y.den) ^ 2 := by
    rw [← Rat.mul_den_eq_num x, ← Rat.mul_den_eq_num y]
    linear_combination ((x.den : ℚ) * y.den) ^ 2 * h
  have hz : (x.num * y.den) ^ 2 + (y.num * x.den) ^ 2 = 3 * ((x.den * y.den : ℕ) : ℤ) ^ 2 := by
    have h' : (((x.num * y.den) ^ 2 + (y.num * x.den) ^ 2 : ℤ) : ℚ) =
        ((3 * ((x.den * y.den : ℕ) : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast
      linear_combination hq
    exact_mod_cast h'
  exact Nat.mul_ne_zero x.den_nz y.den_nz (two_sq_ne_three_sq _ _ _ hz)

/-- **Over the lock's field `SU(2)` contains the dicyclic group of order 12.** It is generated by an element `x` of
order 6, which has trace `1`, and an element `y` of order 4, which has trace `0` and satisfies `yxy⁻¹ = x⁻¹`. In the
description of `eisenstein_su2_no_quaternion` the matrix `2x − 1` is given by rationals with `3a² + b² + 3c² = 3`, `y`
by rationals with `3a′² + b′² + 3c′² = 1`, and `yxy⁻¹ = x⁻¹` says `3aa′ + bb′ + 3cc′ = 0`. The solution below is `x =
diag(−ω², −ω)`, `y = [[0, 1], [−1, 0]]`, and the group is `SU(2, ℤ[ω])`. -/
theorem eisenstein_su2_dicyclic :
    ∃ a b c a' b' c' : ℚ, 3 * a ^ 2 + b ^ 2 + 3 * c ^ 2 = 3 ∧ 3 * a' ^ 2 + b' ^ 2 + 3 * c' ^ 2 = 1 ∧
      3 * a * a' + b * b' + 3 * c * c' = 0 :=
  ⟨1, 0, 0, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩

/-- **Over the Gaussian field `SU(2)` does not contain the dicyclic group of order 12.** With entries in `ℚ(i)`
(standard Hermitian form) the same description asks for rationals with `a² + b² + c² = 3`, `a′² + b′² + c′² = 1` and
`aa′ + bb′ + cc′ = 0`. Then `a² + (bc′ − cb′)² = 3(b′² + c′²)`, so `3` would be a sum of two rational squares
(`rat_two_sq_ne_three`), as a product of two sums of two squares is one. So each of the two fields has in its `SU(2)` a
finite non-abelian group that the other lacks: the quaternion group over `ℚ(i)` (`gaussian_su2_quaternion`), the
dicyclic group of order 12 over `ℚ(√−3)`. -/
theorem gaussian_su2_no_dicyclic (a b c a' b' c' : ℚ) (h₁ : a ^ 2 + b ^ 2 + c ^ 2 = 3)
    (h₂ : a' ^ 2 + b' ^ 2 + c' ^ 2 = 1) (h₃ : a * a' + b * b' + c * c' = 0) : False := by
  have key : a ^ 2 + (b * c' - c * b') ^ 2 = 3 * (b' ^ 2 + c' ^ 2) := by
    linear_combination (b' ^ 2 + c' ^ 2) * h₁ - a ^ 2 * h₂ + (2 * a * a' - (a * a' + b * b' + c * c')) * h₃
  by_cases hd : b' ^ 2 + c' ^ 2 = 0
  · rw [hd, mul_zero] at key
    have ha : a ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (b * c' - c * b')]) (sq_nonneg a)
    exact rat_two_sq_ne_three b c (by linarith)
  · refine rat_two_sq_ne_three ((a * b' + (b * c' - c * b') * c') / (b' ^ 2 + c' ^ 2))
      ((a * c' - (b * c' - c * b') * b') / (b' ^ 2 + c' ^ 2)) ?_
    rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hd)]
    linear_combination (b' ^ 2 + c' ^ 2) * key

/-! ### The lock and self-dual phases -/

/-- **Which lock orders are norms from `ℤ[i]` and from `ℤ[ω]`.** Of the orders `1, 2, 3, 4, 6` that the lock test
allows, `1` and `4` have both the form `a² + b²` (a norm from `ℤ[i]`) and the form `a² + ab + b²` (a norm from
`ℤ[ω]`), `2` only the first, `3` only the second, and `6` neither; `6` is also the least positive integer of neither
form. The proof reads `a² + b²` modulo `9` and `a² + ab + b²` modulo `8`. Córdova, Hsin and Zhang (arXiv:2308.11706,
eq. (2.19)) find that a theory in 3 + 1 dimensions with a `ℤ_N` one-form symmetry and a non-invertible duality `S` can
be gapped with that symmetry kept only when `N = a² + b²`, and with a triality `ST` only when `N = a² + ab + b²`; for
other `N` the duality or triality defects "can only appear in gapless phases". For `S` they find no further obstruction;
for `ST` a second invariant can exclude symmetric gapped phases for the allowed `N` too (their §3.5.1). Apte, Córdova
and Lam (arXiv:2212.14605, Theorems 5 and 6) give the same conditions in the form `N = k²ℓ` with `x² + 1`, or
`x² + x + 1`, divisible by `ℓ` for some integer `x`. So `6` is the only allowed lock order excluded for both. This was
found after the answer was known, and it does not single out what happens: the conditions are those found on spin
manifolds, gapped phases without topological order are excluded for both already at `N = 4`, in the phase diagram
that Apte, Córdova and Lam advocate for the Villain lattice theory at its self-dual coupling the orders `5` and `6`
behave alike (both gapless), and the conditions ask for a `ℤ_N` one-form symmetry, while the Standard Model with the
whole `ℤ₆` divided out has no electric one (arXiv:2610.00461, eq. (2.14)). -/
theorem lock_order_norms :
    (∀ n ∈ ({1, 2, 4} : Finset ℤ), ∃ a b : ℤ, a ^ 2 + b ^ 2 = n) ∧
      (∀ n ∈ ({1, 3, 4} : Finset ℤ), ∃ a b : ℤ, a ^ 2 + a * b + b ^ 2 = n) ∧
      (∀ a b : ℤ, a ^ 2 + b ^ 2 ≠ 3 ∧ a ^ 2 + b ^ 2 ≠ 6) ∧
      (∀ a b : ℤ, a ^ 2 + a * b + b ^ 2 ≠ 2 ∧ a ^ 2 + a * b + b ^ 2 ≠ 6) ∧
      ∀ n : ℤ, 0 < n → n < 6 → (∃ a b : ℤ, a ^ 2 + b ^ 2 = n) ∨ ∃ a b : ℤ, a ^ 2 + a * b + b ^ 2 = n := by
  refine ⟨?_, ?_, fun a b => ?_, fun a b => ?_, fun n h0 h6 => ?_⟩
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl
    exacts [⟨1, 0, by norm_num⟩, ⟨1, 1, by norm_num⟩, ⟨2, 0, by norm_num⟩]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl
    exacts [⟨1, 0, by norm_num⟩, ⟨1, 1, by norm_num⟩, ⟨2, 0, by norm_num⟩]
  · have key : ∀ x y : ZMod 9, x ^ 2 + y ^ 2 ≠ 3 ∧ x ^ 2 + y ^ 2 ≠ 6 := by decide
    constructor
    · intro h
      have h9 := congrArg (Int.cast : ℤ → ZMod 9) h
      push_cast at h9
      exact (key a b).1 h9
    · intro h
      have h9 := congrArg (Int.cast : ℤ → ZMod 9) h
      push_cast at h9
      exact (key a b).2 h9
  · have key : ∀ x y : ZMod 8, x ^ 2 + x * y + y ^ 2 ≠ 2 ∧ x ^ 2 + x * y + y ^ 2 ≠ 6 := by decide
    constructor
    · intro h
      have h8 := congrArg (Int.cast : ℤ → ZMod 8) h
      push_cast at h8
      exact (key a b).1 h8
    · intro h
      have h8 := congrArg (Int.cast : ℤ → ZMod 8) h
      push_cast at h8
      exact (key a b).2 h8
  · interval_cases n
    · exact Or.inl ⟨1, 0, by norm_num⟩
    · exact Or.inl ⟨1, 1, by norm_num⟩
    · exact Or.inr ⟨1, 1, by norm_num⟩
    · exact Or.inl ⟨2, 0, by norm_num⟩
    · exact Or.inl ⟨1, 2, by norm_num⟩

/-- The Wilson weight `exp(b cos(πk/3))` of a plaquette carrying `ℤ₆` flux `k`. -/
noncomputable def z6Wilson (b : ℝ) (k : ℕ) : ℝ := Real.exp (b * Real.cos (Real.pi * k / 3))

/-- The Fourier transform over `ℤ₆` of an even weight `w`, `m ↦ ∑ₖ w(k) cos(πkm/3)`. In four dimensions the duality of
a `ℤ₆` lattice gauge theory replaces the weight of a plaquette by its transform. -/
noncomputable def z6Fourier (w : ℕ → ℝ) (m : ℕ) : ℝ := ∑ k ∈ Finset.range 6, w k * Real.cos (Real.pi * ((k * m : ℕ) : ℝ) / 3)

/-- `cos(πr/3)` for `r < 6`. -/
private noncomputable def cosSixth : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 2
  | 2 => -(1 / 2)
  | 3 => -1
  | 4 => -(1 / 2)
  | 5 => 1 / 2
  | _ => 0

private theorem cos_pi_div_three_add_six (r q : ℕ) :
    Real.cos (Real.pi * ((r + 6 * q : ℕ) : ℝ) / 3) = Real.cos (Real.pi * (r : ℝ) / 3) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show Real.pi * ((r + 6 * (q + 1) : ℕ) : ℝ) / 3 = Real.pi * ((r + 6 * q : ℕ) : ℝ) / 3 + Real.pi + Real.pi by
        push_cast; ring, Real.cos_add_pi, Real.cos_add_pi, neg_neg, ih]

private theorem cos_pi_nat_div_three (n : ℕ) : Real.cos (Real.pi * (n : ℝ) / 3) = cosSixth (n % 6) := by
  have h := cos_pi_div_three_add_six (n % 6) (n / 6)
  rw [Nat.mod_add_div] at h
  rw [h]
  have h6 : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize n % 6 = r at h6 ⊢
  interval_cases r
  · simp [cosSixth]
  · rw [show Real.pi * ((1 : ℕ) : ℝ) / 3 = Real.pi / 3 by push_cast; ring, Real.cos_pi_div_three]
    simp [cosSixth]
  · rw [show Real.pi * ((2 : ℕ) : ℝ) / 3 = Real.pi - Real.pi / 3 by push_cast; ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    simp [cosSixth]
  · rw [show Real.pi * ((3 : ℕ) : ℝ) / 3 = Real.pi by push_cast; ring, Real.cos_pi]
    simp [cosSixth]
  · rw [show Real.pi * ((4 : ℕ) : ℝ) / 3 = Real.pi / 3 + Real.pi by push_cast; ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
    simp [cosSixth]
  · rw [show Real.pi * ((5 : ℕ) : ℝ) / 3 = -(Real.pi / 3) + Real.pi + Real.pi by push_cast; ring, Real.cos_add_pi,
      Real.cos_add_pi, neg_neg, Real.cos_neg, Real.cos_pi_div_three]
    simp [cosSixth]

private theorem z6Wilson_vals (b : ℝ) :
    z6Wilson b 0 = Real.exp b ∧ z6Wilson b 1 = Real.exp (b / 2) ∧ z6Wilson b 2 = Real.exp (-(b / 2)) ∧
      z6Wilson b 3 = Real.exp (-b) ∧ z6Wilson b 4 = Real.exp (-(b / 2)) ∧ z6Wilson b 5 = Real.exp (b / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [z6Wilson, cos_pi_nat_div_three, Nat.reduceMod, cosSixth]; congr 1; ring)

private theorem z6Fourier_wilson (b : ℝ) :
    z6Fourier (z6Wilson b) 0 = Real.exp b + 2 * Real.exp (b / 2) + 2 * Real.exp (-(b / 2)) + Real.exp (-b) ∧
      z6Fourier (z6Wilson b) 1 = Real.exp b + Real.exp (b / 2) - Real.exp (-(b / 2)) - Real.exp (-b) ∧
      z6Fourier (z6Wilson b) 2 = Real.exp b - Real.exp (b / 2) - Real.exp (-(b / 2)) + Real.exp (-b) ∧
      z6Fourier (z6Wilson b) 3 = Real.exp b - 2 * Real.exp (b / 2) + 2 * Real.exp (-(b / 2)) - Real.exp (-b) := by
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := z6Wilson_vals b
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [z6Fourier, Finset.sum_range_succ, Finset.sum_range_zero, w0, w1, w2, w3, w4, w5, Nat.reduceMul,
      cos_pi_nat_div_three, Nat.reduceMod, cosSixth]; ring)

/-- The algebra behind `z6_wilson_not_selfdual`, with `A, B, C, D` for `e^b, e^{b/2}, e^{−b/2}, e^{−b}` and
`E₀, …, E₃` for the four values of a Wilson weight with coupling `b'`. -/
private theorem z6_wilson_alg {A B C D c E0 E1 E2 E3 : ℝ} (hA : A = B * B) (hD : D = C * C) (hBC : B * C = 1)
    (hB : 0 < B) (hE : 0 < E1) (k1 : E0 * E3 = 1) (k2 : E1 * E2 = 1) (h0 : A + 2 * B + 2 * C + D = c * E0)
    (h1 : A + B - C - D = c * E1) (h2 : A - B - C + D = c * E2) (h3 : A - 2 * B + 2 * C - D = c * E3) : False := by
  subst hA hD
  have hzero : (B - C) * (B + C - 2) = 0 := by
    linear_combination (-1 / 3 : ℝ) * ((B * B - 2 * B + 2 * C - C * C) * h0 + c * E0 * h3 -
      (B * B - B - C + C * C) * h1 - c * E1 * h2 + c ^ 2 * k1 - c ^ 2 * k2) + 2 * (B - C) * hBC
  have hsq : (B - C) ^ 2 = 0 := by
    rcases mul_eq_zero.mp hzero with h | h
    · linear_combination (B - C) * h
    · linear_combination (B + C + 2) * h - 4 * hBC
  rw [sq_eq_zero_iff, sub_eq_zero] at hsq
  subst hsq
  have hc : c * E1 = 0 := by linear_combination -h1
  rw [(mul_eq_zero.mp hc).resolve_right hE.ne', zero_mul] at h0
  linarith [mul_pos hB hB]

/-- **The Wilson action of `ℤ₆` gauge theory has no self-dual coupling.** In four dimensions the duality of a `ℤ_N`
lattice gauge theory replaces the weight of a plaquette by its Fourier transform over `ℤ_N` (`z6Fourier`). For `ℤ₆` the
transform of a Wilson weight `exp(b cos(πk/3))` (`z6Wilson`) is never a multiple of a Wilson weight, whatever the
couplings `b` and `b'`: a Wilson weight has `w(0)w(3) = w(1)w(2)`, while with `x = e^{b/2}` the transform has
`ŵ(0)ŵ(3) − ŵ(1)ŵ(2) = −3(x − 1/x)(x + 1/x − 2)`, which vanishes only at `b = 0`, where `ŵ(1) = 0`. So the self-dual
coupling used for the self-dual phases of `lock_order_norms` belongs to the Villain action, not to the Wilson action.
That only `N ≤ 4` is self-dual with the Wilson action has been known since Korthals Altes (1978), who expands at small
coupling. -/
theorem z6_wilson_not_selfdual (b : ℝ) : ¬ ∃ c b' : ℝ, ∀ m < 6, z6Fourier (z6Wilson b) m = c * z6Wilson b' m := by
  rintro ⟨c, b', h⟩
  obtain ⟨f0, f1, f2, f3⟩ := z6Fourier_wilson b
  obtain ⟨v0, v1, v2, v3, -, -⟩ := z6Wilson_vals b'
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  rw [f0, v0] at h0
  rw [f1, v1] at h1
  rw [f2, v2] at h2
  rw [f3, v3] at h3
  have e : ∀ x : ℝ, Real.exp x * Real.exp (-x) = 1 := fun x => by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine z6_wilson_alg ?_ ?_ ?_ ?_ ?_ ?_ ?_ h0 h1 h2 h3
  · rw [← Real.exp_add, add_halves]
  · rw [← Real.exp_add]
    congr 1
    ring
  · exact e _
  · exact Real.exp_pos _
  · exact Real.exp_pos _
  · exact e _
  · exact e _

/-! ### Whole-number gauge fields -/

/-- **A summable function is constant on an infinite set only with value `0`.** Summability makes `f` tend to `0`
along the cofinite filter, so `f` takes no nonzero value infinitely often. -/
theorem summable_const_eq_zero {α : Type*} {f : α → ℝ} (hf : Summable f) {s : Set α} (hs : s.Infinite) {c : ℝ}
    (hc : ∀ x ∈ s, f x = c) : c = 0 := by
  by_contra hne
  have h := hf.tendsto_cofinite_zero.eventually (eventually_ne_nhds (Ne.symm hne))
  rw [Filter.eventually_cofinite] at h
  exact hs (h.subset fun x hx => by simpa using hc x hx)

/-- **A summable class function vanishes on every infinite conjugacy class.** -/
theorem summable_class_eq_zero {G : Type*} [Group G] {f : G → ℝ} (hf : Summable f)
    (hc : ∀ g h : G, f (h * g * h⁻¹) = f g) {g : G} (hg : (Set.range fun h : G => h * g * h⁻¹).Infinite) :
    f g = 0 :=
  summable_const_eq_zero hf hg (by rintro _ ⟨h, rfl⟩; exact hc g h)

/-- **A class function with a summable power vanishes on every infinite conjugacy class.** In a lattice a link lies in
several plaquettes, so the configurations that differ from the trivial one in a single link give the summability of a
power of the plaquette weight rather than of the weight itself. -/
theorem summable_pow_class_eq_zero {G : Type*} [Group G] {w : G → ℝ} {k : ℕ} (hk : k ≠ 0)
    (hw : Summable fun x => w x ^ k) (hc : ∀ g h : G, w (h * g * h⁻¹) = w g) {g : G}
    (hg : (Set.range fun h : G => h * g * h⁻¹).Infinite) : w g = 0 :=
  (pow_eq_zero_iff hk).mp (summable_class_eq_zero hw (fun g h => by simp only [hc g h]) hg)

/-- **A summable gauge-invariant weight lives on the FC-centre.** Let `ι` index the links outside a maximal tree of a
lattice, so that a configuration with the tree's links set to `1` is `U : ι → G`, and the gauge transformations that
keep the tree's links at `1` conjugate every link by the same element. A summable weight invariant under them is nonzero
only on configurations each of whose links has finitely many conjugates. Neither a product form of the weight, nor its
sign, nor any symmetry of it beyond this invariance is used. The principle is classical: an invariant weight with a
finite total on a countable set lives on finite orbits (a case of Y. Benoist and J.-F. Quint, arXiv:1610.05912, Lemma
8.3). -/
theorem gauge_weight_support {G ι : Type*} [Group G] {W : (ι → G) → ℝ} (hW : Summable W)
    (hinv : ∀ (h : G) (U : ι → G), W (fun i => h * U i * h⁻¹) = W U) {U : ι → G} (hU : W U ≠ 0) (i : ι) :
    (Set.range fun h : G => h * U i * h⁻¹).Finite := by
  by_contra hfin
  refine hU (summable_const_eq_zero hW (s := Set.range fun h : G => fun j => h * U j * h⁻¹) ?_ ?_)
  · intro horb
    exact hfin ((horb.image fun V : ι → G => V i).subset (by rintro _ ⟨h, rfl⟩; exact ⟨_, ⟨h, rfl⟩, rfl⟩))
  · rintro _ ⟨h, rfl⟩
    exact hinv h U

/-- **The FC-centre condition is sharp.** With finitely many links outside the tree, every configuration whose links
each have finitely many conjugates carries a summable weight invariant under simultaneous conjugation, the
indicator of its orbit, which is finite. So `gauge_weight_support` describes exactly the configurations that a
finite partition function can see. -/
theorem gauge_weight_support_sharp {G ι : Type*} [Group G] [Finite ι] (U : ι → G)
    (hU : ∀ i, (Set.range fun h : G => h * U i * h⁻¹).Finite) :
    ∃ W : (ι → G) → ℝ, Summable W ∧ (∀ (h : G) (V : ι → G), W (fun i => h * V i * h⁻¹) = W V) ∧ W U ≠ 0 := by
  classical
  have hO : (Set.range fun h : G => fun i => h * U i * h⁻¹).Finite := by
    refine (Set.Finite.pi hU).subset ?_
    rintro _ ⟨h, rfl⟩
    exact Set.mem_univ_pi.mpr fun i => ⟨h, rfl⟩
  have hmem : ∀ (h : G) (V : ι → G), (fun i => h * V i * h⁻¹) ∈ (Set.range fun h : G => fun i => h * U i * h⁻¹) ↔
      V ∈ (Set.range fun h : G => fun i => h * U i * h⁻¹) := by
    intro h V
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨h⁻¹ * k, funext fun i => ?_⟩
      have hi : k * U i * k⁻¹ = h * V i * h⁻¹ := congrFun hk i
      calc h⁻¹ * k * U i * (h⁻¹ * k)⁻¹ = h⁻¹ * (k * U i * k⁻¹) * h := by group
        _ = h⁻¹ * (h * V i * h⁻¹) * h := by rw [hi]
        _ = V i := by group
    · rintro ⟨k, rfl⟩
      exact ⟨h * k, funext fun i => by group⟩
  refine ⟨fun V => if V ∈ (Set.range fun h : G => fun i => h * U i * h⁻¹) then 1 else 0, ?_, ?_, ?_⟩
  · exact summable_of_ne_finset_zero (s := hO.toFinset) fun V hV => ite_eq_right (by simpa using hV)
  · intro h V
    simp only [hmem h V]
  · dsimp only
    rw [ite_eq_left ⟨1, funext fun i => by group⟩]
    exact one_ne_zero

/-- **Controlled translations are gauge covariant in any group.** A link variable `u` transforms as `u ↦ g u k⁻¹`
under gauge transformations `g` and `k` at its two ends, and a holonomy `p` based at its first end as `p ↦ g p g⁻¹`;
the update `u ↦ p u` commutes with these transformations. Deterministic dynamics built from such updates therefore
exist for link variables in any group, and `gauge_weight_support`, which is about summable weights, does not restrict
them. -/
theorem controlled_translation_covariant {G : Type*} [Group G] (g k p u : G) :
    g * p * g⁻¹ * (g * u * k⁻¹) = g * (p * u) * k⁻¹ := by
  group

/-- **A covariant update of a single link is a central translation.** If an update `φ` of one link commutes with
gauge transformations at both of its ends, `φ (a u b⁻¹) = a (φ u) b⁻¹`, then `φ u = c u` with `c = φ 1`, and `c`
commutes with every element. So an exactly gauge-covariant update that looks only at the link itself moves it by
the centre; the updates of `controlled_translation_covariant` escape because they also look at a holonomy. -/
theorem single_link_update_central {G : Type*} [Group G] (φ : G → G)
    (h : ∀ a b u : G, φ (a * u * b⁻¹) = a * φ u * b⁻¹) : (∀ g : G, g * φ 1 = φ 1 * g) ∧ ∀ u : G, φ u = φ 1 * u := by
  have h1 : ∀ u, φ u = u * φ 1 := fun u => by simpa using h u 1 1
  have h2 : ∀ u, φ u = φ 1 * u := fun u => by simpa using h 1 u⁻¹ 1
  exact ⟨fun g => (h1 g).symm.trans (h2 g), h2⟩

/-- **In a dense subgroup of a connected group, an element with finitely many conjugates is central.** Let the points of
the connected group be closed. If the conjugates `h g h⁻¹` with `h` in a dense set `S` are finitely many, then by
continuity every conjugate `x g x⁻¹` lies in that finite set, and the set of `x` with `x g x⁻¹ = g` is open and closed
and contains `1`, so it is the whole connected group. -/
theorem central_of_conj_finite {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G] [ContinuousInv G]
    [T1Space G] [ConnectedSpace G] {S : Set G} (hS : Dense S) {g : G}
    (hfin : ((fun h => h * g * h⁻¹) '' S).Finite) (x : G) : x * g * x⁻¹ = g := by
  have hφ : Continuous fun h : G => h * g * h⁻¹ := by fun_prop
  have hall : ∀ y : G, y * g * y⁻¹ ∈ (fun h => h * g * h⁻¹) '' S := fun y =>
    hfin.isClosed.closure_subset
      (image_closure_subset_closure_image hφ ⟨y, hS y, rfl⟩)
  have hrest : ((fun h => h * g * h⁻¹) '' S \ {g}).Finite := hfin.subset Set.sdiff_subset
  have hcl : IsClosed ((fun h : G => h * g * h⁻¹) ⁻¹' {g}) := isClosed_singleton.preimage hφ
  have hop : IsOpen ((fun h : G => h * g * h⁻¹) ⁻¹' {g}) := by
    have he : ((fun h : G => h * g * h⁻¹) ⁻¹' {g})ᶜ =
        (fun h : G => h * g * h⁻¹) ⁻¹' ((fun h => h * g * h⁻¹) '' S \ {g}) :=
      Set.ext fun y => ⟨fun hy => ⟨hall y, hy⟩, fun hy => hy.2⟩
    rw [← isClosed_compl_iff, he]
    exact hrest.isClosed.preimage hφ
  have hclo : IsClopen ((fun h : G => h * g * h⁻¹) ⁻¹' {g}) := by
    refine ⟨?_, ?_⟩ <;> assumption
  have hx : x ∈ (fun h : G => h * g * h⁻¹) ⁻¹' {g} := Set.eq_univ_iff_forall.mp (hclo.eq_univ ⟨1, by simp⟩) x
  exact hx

/-- **On links in a dense subgroup of a connected group, a summable gauge-invariant weight sees only the centre.**
With link variables in a subgroup `Γ` dense in a connected group `G` with closed points, a summable weight on
configurations `ι → Γ` that is invariant under conjugating every link by the same element of `Γ` is nonzero only on
configurations whose links are all central in `G` (`gauge_weight_support` and `central_of_conj_finite`). -/
theorem gauge_weight_central {G ι : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G] [ContinuousInv G]
    [T1Space G] [ConnectedSpace G] {Γ : Subgroup G} (hΓ : Dense (Γ : Set G)) {W : (ι → Γ) → ℝ} (hW : Summable W)
    (hinv : ∀ (h : Γ) (U : ι → Γ), W (fun i => h * U i * h⁻¹) = W U) {U : ι → Γ} (hU : W U ≠ 0) (i : ι) (x : G) :
    x * (U i : G) * x⁻¹ = (U i : G) := by
  refine central_of_conj_finite hΓ ?_ x
  refine ((gauge_weight_support hW hinv hU i).image Subtype.val).subset ?_
  rintro _ ⟨h, hh, rfl⟩
  exact ⟨(⟨h, hh⟩ : Γ) * U i * (⟨h, hh⟩ : Γ)⁻¹, ⟨⟨h, hh⟩, rfl⟩, rfl⟩

/-- **On a dense subset of a connected space with closed points and more than one point, a summable function is
discontinuous wherever it is nonzero.** Let `S` be the dense subset and `f` a summable real function on it. If `f` were
continuous, for the topology `S` inherits, at a point `s` with `f s ≠ 0`, the points of `S` near `s` with
`|f| > |f s| / 2` would contain a nonempty open set of `S` with finitely many points; such a set is cut out by an open
set of the whole space, which by density is itself finite, and a finite nonempty open set has an isolated point, which a
connected space with closed points and more than one point does not have. So on link variables in a subgroup dense in a
connected group, a summable one-link weight is not a continuous function of the link near any link it does not suppress:
Wilson's weight and every other continuous weight are excluded, and a normalisable weight has to depend on something the
group's topology does not see, such as the denominators of the entries. -/
theorem summable_discontinuous_dense {X : Type*} [TopologicalSpace X] [T1Space X] [ConnectedSpace X] [Nontrivial X]
    {S : Set X} (hS : Dense S) {f : S → ℝ} (hsum : Summable f) {s : S} (hs : f s ≠ 0) : ¬ ContinuousAt f s := by
  intro hf
  have hc : 0 < |f s| / 2 := half_pos (abs_pos.mpr hs)
  have hev : ∀ᶠ z in nhds (0 : ℝ), |z| < |f s| / 2 :=
    (isOpen_lt continuous_abs (continuous_const : Continuous fun _ : ℝ => |f s| / 2)).mem_nhds
      (show |(0 : ℝ)| < |f s| / 2 by rw [abs_zero]; exact hc)
  have h := hsum.tendsto_cofinite_zero.eventually hev
  rw [Filter.eventually_cofinite] at h
  have hfin : {t : S | |f s| / 2 < |f t|}.Finite := h.subset fun t ht h' => lt_asymm h' ht
  have hnhds : {t : S | |f s| / 2 < |f t|} ∈ nhds s :=
    (continuous_abs.continuousAt.comp hf).preimage_mem_nhds
      ((isOpen_lt (continuous_const : Continuous fun _ : ℝ => |f s| / 2) continuous_id).mem_nhds
        (half_lt_self (abs_pos.mpr hs)))
  obtain ⟨U, hUsub, hU, hsU⟩ := mem_nhds_iff.mp hnhds
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.mp hU
  have key := Set.ext_iff.mp hVU
  have hsV : (s : X) ∈ V := (key s).mpr hsU
  have hF : IsClosed (Subtype.val '' {t : S | |f s| / 2 < |f t|}) := (hfin.image Subtype.val).isClosed
  have hVF : V ⊆ Subtype.val '' {t : S | |f s| / 2 < |f t|} := by
    intro y hy
    by_contra hyF
    have hSW : S ⊆ (V ∩ (Subtype.val '' {t : S | |f s| / 2 < |f t|})ᶜ)ᶜ := by
      intro w hwS hw
      exact hw.2 ⟨⟨w, hwS⟩, hUsub ((key ⟨w, hwS⟩).mp hw.1), rfl⟩
    exact closure_minimal hSW (isClosed_compl_iff.mpr (hV.inter hF.isOpen_compl)) (hS y) ⟨hy, hyF⟩
  have hVfin : V.Finite := (hfin.image Subtype.val).subset hVF
  have hso : IsOpen ({(s : X)} : Set X) := by
    have hW : IsClosed (V ∩ {(s : X)}ᶜ) := (hVfin.subset Set.inter_subset_left).isClosed
    have he : ({(s : X)} : Set X) = V ∩ (V ∩ {(s : X)}ᶜ)ᶜ := by
      ext y
      constructor
      · rintro rfl
        exact ⟨hsV, fun h => h.2 (Set.mem_singleton _)⟩
      · rintro ⟨hyV, hy⟩
        by_contra hne
        exact hy ⟨hyV, hne⟩
    rw [he]
    exact hV.inter hW.isOpen_compl
  have hcl : IsClosed ({(s : X)} : Set X) := isClosed_singleton
  have hclo : IsClopen ({(s : X)} : Set X) := by
    refine ⟨?_, ?_⟩ <;> assumption
  obtain ⟨y, hy⟩ := exists_ne (s : X)
  have hys : y ∈ ({(s : X)} : Set X) := by
    rw [hclo.eq_univ ⟨_, Set.mem_singleton _⟩]
    exact Set.mem_univ y
  exact hy hys

/-- **A 2×2 matrix commuting with a non-scalar one is a polynomial in it.** If `A` is not a multiple of `1` and
`AB = BA`, then `B = a • 1 + b • A`. -/
theorem fin_two_commute_eq {F : Type*} [Field F] {A B : Matrix (Fin 2) (Fin 2) F}
    (hA : ∀ c : F, A ≠ c • (1 : Matrix (Fin 2) (Fin 2) F)) (hAB : A * B = B * A) :
    ∃ a b : F, B = a • (1 : Matrix (Fin 2) (Fin 2) F) + b • A := by
  have e : ∀ i j, (A * B) i j = (B * A) i j := fun i j => by rw [hAB]
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10
  by_cases hb : A 0 1 = 0
  · by_cases hc : A 1 0 = 0
    · have hd : A 0 0 - A 1 1 ≠ 0 := by
        intro hd
        apply hA (A 0 0)
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hb, hc]
        linear_combination -hd
      have h01 : B 0 1 = 0 := by
        have h : B 0 1 * (A 0 0 - A 1 1) = 0 := by linear_combination e01 + (B 0 0 - B 1 1) * hb
        exact (mul_eq_zero.mp h).resolve_right hd
      have h10 : B 1 0 = 0 := by
        have h : B 1 0 * (A 0 0 - A 1 1) = 0 := by linear_combination -e10 + (B 0 0 - B 1 1) * hc
        exact (mul_eq_zero.mp h).resolve_right hd
      have hs : (A 0 0 - A 1 1) • B = ((A 0 0 - A 1 1) * B 0 0 - (B 0 0 - B 1 1) * A 0 0) •
          (1 : Matrix (Fin 2) (Fin 2) F) + (B 0 0 - B 1 1) • A := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hb, hc, h01, h10]
        ring1
      refine ⟨(A 0 0 - A 1 1)⁻¹ * ((A 0 0 - A 1 1) * B 0 0 - (B 0 0 - B 1 1) * A 0 0),
        (A 0 0 - A 1 1)⁻¹ * (B 0 0 - B 1 1), ?_⟩
      rw [mul_smul, mul_smul, ← smul_add, ← hs, smul_smul, inv_mul_cancel₀ hd, one_smul]
    · have hs : A 1 0 • B = (A 1 0 * B 0 0 - B 1 0 * A 0 0) • (1 : Matrix (Fin 2) (Fin 2) F) + B 1 0 • A := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;>
          first | ring1 | linear_combination -e00 | linear_combination -e10
      refine ⟨(A 1 0)⁻¹ * (A 1 0 * B 0 0 - B 1 0 * A 0 0), (A 1 0)⁻¹ * B 1 0, ?_⟩
      rw [mul_smul, mul_smul, ← smul_add, ← hs, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · have hs : A 0 1 • B = (A 0 1 * B 0 0 - B 0 1 * A 0 0) • (1 : Matrix (Fin 2) (Fin 2) F) + B 0 1 • A := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;>
        first | ring1 | linear_combination e00 | linear_combination e01
    refine ⟨(A 0 1)⁻¹ * (A 0 1 * B 0 0 - B 0 1 * A 0 0), (A 0 1)⁻¹ * B 0 1, ?_⟩
    rw [mul_smul, mul_smul, ← smul_add, ← hs, smul_smul, inv_mul_cancel₀ hb, one_smul]

/-- **An element with finitely many conjugates commutes with a positive power of every element.** The conjugates of
`g` by the powers `x ^ k` cannot all differ. -/
theorem exists_pow_commute_of_conj_finite {G : Type*} [Group G] (x g : G)
    (hg : (Set.range fun h : G => h * g * h⁻¹).Finite) : ∃ n : ℕ, x ^ (n + 1) * g = g * x ^ (n + 1) := by
  have := hg.to_subtype
  obtain ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨x ^ k * g * (x ^ k)⁻¹, ⟨x ^ k, rfl⟩⟩ : Set.range fun h : G => h * g * h⁻¹))
  have hf' : x ^ i * g * (x ^ i)⁻¹ = x ^ j * g * (x ^ j)⁻¹ := congrArg Subtype.val hf
  have aux : ∀ a b : ℕ, a < b → x ^ a * g * (x ^ a)⁻¹ = x ^ b * g * (x ^ b)⁻¹ →
      ∃ n : ℕ, x ^ (n + 1) * g = g * x ^ (n + 1) := by
    intro a b hab h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hab
    refine ⟨n, ?_⟩
    have h3 : g = x ^ (n + 1) * g * (x ^ (n + 1))⁻¹ := by
      calc g = (x ^ a)⁻¹ * (x ^ a * g * (x ^ a)⁻¹) * x ^ a := by group
        _ = (x ^ a)⁻¹ * (x ^ (a + n + 1) * g * (x ^ (a + n + 1))⁻¹) * x ^ a := by rw [h]
        _ = x ^ (n + 1) * g * (x ^ (n + 1))⁻¹ := by
          rw [add_assoc a n 1, pow_add x a (n + 1)]
          group
    calc x ^ (n + 1) * g = x ^ (n + 1) * g * (x ^ (n + 1))⁻¹ * x ^ (n + 1) := by group
      _ = g * x ^ (n + 1) := by rw [← h3]
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact aux i j hlt hf'
  · exact aux j i hlt hf'.symm

/-- **Two non-commuting 2×2 matrices without scalar powers leave only scalars with finitely many conjugates.** Let a
group act by 2×2 matrices over a field, and let it contain two elements whose matrices do not commute and have no
positive power that is a multiple of `1`. Then every element with finitely many conjugates acts by a multiple of `1`:
it commutes with a power of each of the two, hence with each of them (`fin_two_commute_eq`), and two matrices that
commute with the same non-scalar matrix commute with each other. No topology is used. -/
theorem fc_scalar_fin_two {F G : Type*} [Field F] [Group G] (ρ : G →* Matrix (Fin 2) (Fin 2) F) {g₁ g₂ : G}
    (hc : ρ g₁ * ρ g₂ ≠ ρ g₂ * ρ g₁)
    (h₁ : ∀ (n : ℕ) (c : F), ρ g₁ ^ (n + 1) ≠ c • (1 : Matrix (Fin 2) (Fin 2) F))
    (h₂ : ∀ (n : ℕ) (c : F), ρ g₂ ^ (n + 1) ≠ c • (1 : Matrix (Fin 2) (Fin 2) F))
    {g : G} (hg : (Set.range fun h : G => h * g * h⁻¹).Finite) :
    ∃ c : F, ρ g = c • (1 : Matrix (Fin 2) (Fin 2) F) := by
  by_contra hns
  push Not at hns
  have key : ∀ x : G, (∀ (n : ℕ) (c : F), ρ x ^ (n + 1) ≠ c • (1 : Matrix (Fin 2) (Fin 2) F)) →
      ρ x * ρ g = ρ g * ρ x := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_pow_commute_of_conj_finite x g hg
    have hρ : ρ x ^ (n + 1) * ρ g = ρ g * ρ x ^ (n + 1) := by
      rw [← map_pow ρ, ← map_mul ρ, ← map_mul ρ, hn]
    obtain ⟨a, b, hab⟩ := fin_two_commute_eq (hx n) hρ
    rw [hab]
    exact (((Commute.one_right (ρ x)).smul_right a).add_right
      (((Commute.refl (ρ x)).pow_right (n + 1)).smul_right b)).eq
  obtain ⟨a₁, b₁, e₁⟩ := fin_two_commute_eq hns (key g₁ h₁).symm
  obtain ⟨a₂, b₂, e₂⟩ := fin_two_commute_eq hns (key g₂ h₂).symm
  apply hc
  rw [e₁, e₂]
  have hX : Commute (a₁ • (1 : Matrix (Fin 2) (Fin 2) F) + b₁ • ρ g) (ρ g) :=
    ((Commute.one_left (ρ g)).smul_left a₁).add_left ((Commute.refl (ρ g)).smul_left b₁)
  exact (((Commute.one_right _).smul_right a₂).add_right (hX.smul_right b₂)).eq

/-- **Cayley–Hamilton for 2×2 matrices:** `M² = (tr M) M − (det M) 1`. -/
theorem fin_two_mul_self {F : Type*} [CommRing F] (M : Matrix (Fin 2) (Fin 2) F) :
    M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring1

/-- **Traces of powers of a 2×2 matrix of determinant `1`** satisfy `t_{n+2} = t₁ t_{n+1} − t_n`. -/
theorem fin_two_trace_pow_succ_succ {F : Type*} [CommRing F] (M : Matrix (Fin 2) (Fin 2) F) (hM : M.det = 1)
    (n : ℕ) : (M ^ (n + 1 + 1)).trace = M.trace * (M ^ (n + 1)).trace - (M ^ n).trace := by
  have h : M ^ (n + 1 + 1) = M.trace • M ^ (n + 1) - M ^ n := by
    rw [pow_succ M (n + 1), pow_succ M n, mul_assoc, fin_two_mul_self M, hM, one_smul, mul_sub, Matrix.mul_smul,
      mul_one]
  rw [h, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]

/-- The integer recursion `(u_n, u_{n+1}) ↦ (u_{n+1}, t u_{n+1} − q² u_n)` from `(2, t)`: for a 2×2 matrix `M` of
determinant `1` with `q · tr M = t`, `u_n = qⁿ tr(Mⁿ)` (`traceSeqPair_cast`). -/
def traceSeqPair (q t : ℤ) : ℕ → ℤ × ℤ
  | 0 => (2, t)
  | n + 1 => ((traceSeqPair q t n).2, t * (traceSeqPair q t n).2 - q ^ 2 * (traceSeqPair q t n).1)

/-- **`qⁿ tr(Mⁿ)` is the integer sequence `traceSeqPair q t`** for a 2×2 matrix of determinant `1` with
`q · tr M = t`. -/
theorem traceSeqPair_cast {F : Type*} [Field F] {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det = 1) {q t : ℤ}
    (htr : (q : F) * M.trace = t) (n : ℕ) :
    (q : F) ^ n * (M ^ n).trace = (traceSeqPair q t n).1 ∧
      (q : F) ^ (n + 1) * (M ^ (n + 1)).trace = (traceSeqPair q t n).2 := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [traceSeqPair]
    · simpa [traceSeqPair] using htr
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [fin_two_trace_pow_succ_succ M hM n]
    simp only [traceSeqPair]
    push_cast
    linear_combination (q : F) ^ (n + 1) * (M ^ (n + 1)).trace * htr + (t : F) * ih.2 - (q : F) ^ 2 * ih.1

/-- **With `q` even and `t` odd, `u_{n+1}` is odd for every `n`:** `u_{n+2} = t u_{n+1} − q² u_n` with `q²`
even. -/
theorem traceSeqPair_odd {q t : ℤ} (hq : Even q) (ht : Odd t) (n : ℕ) : Odd (traceSeqPair q t n).2 := by
  obtain ⟨d, hd⟩ := hq
  obtain ⟨c, hc⟩ := ht
  induction n with
  | zero =>
    show Odd t
    exact ⟨c, hc⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨2 * c * a + c + a - 2 * d ^ 2 * (traceSeqPair q t n).1, ?_⟩
    show t * (traceSeqPair q t n).2 - q ^ 2 * (traceSeqPair q t n).1 = _
    rw [ha, hd, hc]
    ring

/-- **No positive power is scalar** for a 2×2 matrix of determinant `1` over a field of characteristic zero with
`q · tr M = t`, `q` even and `t` odd: `qⁿ tr(Mⁿ)` is then odd for `n ≥ 1`, while `Mⁿ = c • 1` would force `c² = 1` and
make its square `4 q²ⁿ`. -/
theorem pow_ne_smul_one_of_odd {F : Type*} [Field F] [CharZero F] {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det = 1)
    {q t : ℤ} (hq : Even q) (ht : Odd t) (htr : (q : F) * M.trace = t) (n : ℕ) (c : F) :
    M ^ (n + 1) ≠ c • (1 : Matrix (Fin 2) (Fin 2) F) := by
  intro h
  have hc2 : c ^ 2 = 1 := by
    have hd := congrArg Matrix.det h
    rw [Matrix.det_pow, hM, one_pow, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hd
    exact hd.symm
  have htr' := (traceSeqPair_cast hM htr n).2
  simp only [h, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat] at htr'
  obtain ⟨a, ha⟩ := traceSeqPair_odd hq ht n
  have hsq : (((2 * a + 1) ^ 2 : ℤ) : F) = (((2 * q ^ (n + 1)) ^ 2 : ℤ) : F) := by
    rw [← ha]
    push_cast
    rw [← htr']
    linear_combination 4 * (q : F) ^ (2 * (n + 1)) * hc2
  have hint := Int.cast_injective hsq
  have h4 : (4 : ℤ) ∣ 1 := ⟨q ^ (2 * (n + 1)) - a ^ 2 - a, by linear_combination hint⟩
  omega

/-- `(1/4)·[[3 − ω, −(1 − ω²)], [1 − ω, 3 − ω²]]`, of determinant `1` and trace `7/4` when `ω² + ω + 1 = 0`. For
`ω = e^{2πi/3}` it is `(1/4)·[[a, −b̄], [b, ā]]` with `a = 3 − ω`, `b = 1 − ω`, `|a|² + |b|² = 13 + 3 = 16`: an element
of `SU(2)` with entries in `ℤ[ω, 1/2]` (`eisHalfA_mem`). -/
def eisHalfA {F : Type*} [Field F] (ω : F) : Matrix (Fin 2) (Fin 2) F :=
  !![(3 - ω) / 4, -((1 - ω ^ 2) / 4); (1 - ω) / 4, (3 - ω ^ 2) / 4]

/-- `(1/4)·[[3, −(2 − ω²)], [2 − ω, 3]]`, of determinant `1` and trace `3/2` when `ω² + ω + 1 = 0`. For
`ω = e^{2πi/3}` it is `(1/4)·[[a, −b̄], [b, ā]]` with `a = 3`, `b = 2 − ω`, `|a|² + |b|² = 9 + 7 = 16`: an element of
`SU(2)` with entries in `ℤ[ω, 1/2]` (`eisHalfB_mem`). -/
def eisHalfB {F : Type*} [Field F] (ω : F) : Matrix (Fin 2) (Fin 2) F :=
  !![3 / 4, -((2 - ω ^ 2) / 4); (2 - ω) / 4, 3 / 4]

/-- **`eisHalfA ω` has determinant `1`.** -/
theorem eisHalfA_det {F : Type*} [Field F] [CharZero F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (eisHalfA ω).det = 1 := by
  rw [eisHalfA, Matrix.det_fin_two_of]
  linear_combination (2 * ω - 6) / 16 * hω

/-- **`eisHalfB ω` has determinant `1`.** -/
theorem eisHalfB_det {F : Type*} [Field F] [CharZero F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (eisHalfB ω).det = 1 := by
  rw [eisHalfB, Matrix.det_fin_two_of]
  linear_combination (ω - 3) / 16 * hω

/-- **`4 · tr(eisHalfA ω) = 7`.** -/
theorem eisHalfA_trace {F : Type*} [Field F] [CharZero F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    ((4 : ℤ) : F) * (eisHalfA ω).trace = ((7 : ℤ) : F) := by
  rw [Matrix.trace_fin_two]
  change ((4 : ℤ) : F) * ((3 - ω) / 4 + (3 - ω ^ 2) / 4) = ((7 : ℤ) : F)
  push_cast
  linear_combination (-1 : F) * hω

/-- **`2 · tr(eisHalfB ω) = 3`.** -/
theorem eisHalfB_trace {F : Type*} [Field F] [CharZero F] (ω : F) :
    ((2 : ℤ) : F) * (eisHalfB ω).trace = ((3 : ℤ) : F) := by
  rw [Matrix.trace_fin_two]
  change ((2 : ℤ) : F) * ((3 : F) / 4 + 3 / 4) = ((3 : ℤ) : F)
  push_cast
  ring1

/-- **`eisHalfA ω` and `eisHalfB ω` do not commute:** equal `(0, 1)` entries of the two products would force
`5ω + 1 = 0`, and `ω = −1/5` is not a root of `ω² + ω + 1`. -/
theorem eisHalf_mul_ne {F : Type*} [Field F] [CharZero F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    eisHalfA ω * eisHalfB ω ≠ eisHalfB ω * eisHalfA ω := by
  intro h
  have h01 : (eisHalfA ω * eisHalfB ω) 0 1 = (eisHalfB ω * eisHalfA ω) 0 1 := by rw [h]
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h01
  change (3 - ω) / 4 * -((2 - ω ^ 2) / 4) + -((1 - ω ^ 2) / 4) * (3 / 4) =
      3 / 4 * -((1 - ω ^ 2) / 4) + -((2 - ω ^ 2) / 4) * ((3 - ω ^ 2) / 4) at h01
  have h5 : 5 * ω + 1 = 0 := by linear_combination 16 * h01 - (ω ^ 2 - 2 * ω - 1) * hω
  have hω' : ω = -1 / 5 := by linear_combination h5 / 5
  rw [hω'] at hω
  norm_num at hω

/-- **A matrix `[[a, −b̄], [b, ā]]` with `āa + b̄b = 1` is special unitary.** -/
theorem su2_form_mem {F : Type*} [Field F] [StarRing F] {a b : F} (h : star a * a + star b * b = 1) :
    !![a, -star b; b, star a] ∈ Matrix.specialUnitaryGroup (Fin 2) F := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, by rw [Matrix.det_fin_two_of]; linear_combination h⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | ring1 | linear_combination h

/-- **`eisHalfA ω` is special unitary** over any field of characteristic zero with an involution taking `ω` to `ω²`, if
`ω² + ω + 1 = 0`; for example over `ℂ` with complex conjugation and `ω = e^{2πi/3}`. -/
theorem eisHalfA_mem {F : Type*} [Field F] [StarRing F] [CharZero F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) : eisHalfA ω ∈ Matrix.specialUnitaryGroup (Fin 2) F := by
  have ha : star ((3 - ω) / 4) = (3 - ω ^ 2) / 4 := by
    rw [← starRingEnd_apply, map_div₀, map_sub, map_ofNat, map_ofNat, starRingEnd_apply, hstar]
  have hb : star ((1 - ω) / 4) = (1 - ω ^ 2) / 4 := by
    rw [← starRingEnd_apply, map_div₀, map_sub, map_one, map_ofNat, starRingEnd_apply, hstar]
  have e : eisHalfA ω = !![(3 - ω) / 4, -star ((1 - ω) / 4); (1 - ω) / 4, star ((3 - ω) / 4)] := by
    rw [ha, hb, eisHalfA]
  rw [e]
  refine su2_form_mem ?_
  rw [ha, hb]
  linear_combination (2 * ω - 6) / 16 * hω

/-- **`eisHalfB ω` is special unitary** over any field of characteristic zero with an involution taking `ω` to `ω²`, if
`ω² + ω + 1 = 0`. -/
theorem eisHalfB_mem {F : Type*} [Field F] [StarRing F] [CharZero F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (hstar : star ω = ω ^ 2) : eisHalfB ω ∈ Matrix.specialUnitaryGroup (Fin 2) F := by
  have ha : star ((3 : F) / 4) = 3 / 4 := by
    rw [← starRingEnd_apply, map_div₀, map_ofNat, map_ofNat]
  have hb : star ((2 - ω) / 4) = (2 - ω ^ 2) / 4 := by
    rw [← starRingEnd_apply, map_div₀, map_sub, map_ofNat, map_ofNat, starRingEnd_apply, hstar]
  have e : eisHalfB ω = !![3 / 4, -star ((2 - ω) / 4); (2 - ω) / 4, star ((3 : F) / 4)] := by
    rw [ha, hb, eisHalfB]
  rw [e]
  refine su2_form_mem ?_
  rw [ha, hb]
  linear_combination (ω - 3) / 16 * hω

/-- **Over `ℤ[ω, 1/2]` the weak group has no non-scalar element with finitely many conjugates.** Any group acting by
2×2 matrices over a field of characteristic zero, containing elements that act by `eisHalfA ω` and `eisHalfB ω`
(`ω² + ω + 1 = 0`), has every element with finitely many conjugates acting by a multiple of `1`. The two matrices do
not commute, and their traces `7/4` and `3/2` make `4ⁿ tr(Aⁿ)` and `2ⁿ tr(Bⁿ)` odd, so no positive power of either
is scalar. Both lie in `SU(2)` with entries in `ℤ[ω, 1/2]` (`eisHalfA_mem`, `eisHalfB_mem`), so this applies to
`SU(2, ℤ[ω, 1/2])` and to every group of matrices containing it, with no density statement. -/
theorem eisenstein_weak_fc_scalar {F G : Type*} [Field F] [CharZero F] [Group G] {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (ρ : G →* Matrix (Fin 2) (Fin 2) F) {g₁ g₂ : G} (h₁ : ρ g₁ = eisHalfA ω)
    (h₂ : ρ g₂ = eisHalfB ω) {g : G} (hg : (Set.range fun h : G => h * g * h⁻¹).Finite) :
    ∃ c : F, ρ g = c • (1 : Matrix (Fin 2) (Fin 2) F) :=
  fc_scalar_fin_two ρ (g₁ := g₁) (g₂ := g₂) (by rw [h₁, h₂]; exact eisHalf_mul_ne hω)
    (fun n c => by
      rw [h₁]
      exact pow_ne_smul_one_of_odd (q := 4) (t := 7) (eisHalfA_det hω) ⟨2, by norm_num⟩
        ⟨3, by norm_num⟩ (eisHalfA_trace hω) n c)
    (fun n c => by
      rw [h₂]
      exact pow_ne_smul_one_of_odd (q := 2) (t := 3) (eisHalfB_det hω) ⟨1, by norm_num⟩
        ⟨1, by norm_num⟩ (eisHalfB_trace ω) n c)
    hg

/-- **Over `ℤ[ω, 1/2]` the FC-centre of the weak group is `{±1}`.** In `eisenstein_weak_fc_scalar`, if every element
acts with determinant `1`, as in `SU(2, ℤ[ω, 1/2])`, an element with finitely many conjugates acts by `1` or `−1`. -/
theorem eisenstein_weak_fc_pm_one {F G : Type*} [Field F] [CharZero F] [Group G] {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (ρ : G →* Matrix (Fin 2) (Fin 2) F) (hdet : ∀ x : G, (ρ x).det = 1) {g₁ g₂ : G}
    (h₁ : ρ g₁ = eisHalfA ω) (h₂ : ρ g₂ = eisHalfB ω) {g : G}
    (hg : (Set.range fun h : G => h * g * h⁻¹).Finite) : ρ g = 1 ∨ ρ g = -1 := by
  obtain ⟨c, hc⟩ := eisenstein_weak_fc_scalar hω ρ h₁ h₂ hg
  have hc2 : (c - 1) * (c + 1) = 0 := by
    have hd := hdet g
    rw [hc, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hd
    linear_combination hd
  rcases mul_eq_zero.mp hc2 with h | h
  · left
    rw [hc, show c = 1 by linear_combination h, one_smul]
  · right
    rw [hc, show c = -1 by linear_combination h, neg_smul, one_smul]

/-- **Weak links over `ℤ[ω, 1/2]`: a summable gauge-invariant weight sees only `±1`.** With link variables in a group of
determinant-one 2×2 matrices over a field of characteristic zero containing `eisHalfA ω` and `eisHalfB ω`
(`ω² + ω + 1 = 0`), such as `SU(2, ℤ[ω, 1/2])`, counting measure and the links of a maximal tree fixed, a summable
weight invariant under the remaining gauge transformations is nonzero only where every link outside the tree acts by `1`
or `−1` (`gauge_weight_support`, `eisenstein_weak_fc_pm_one`). -/
theorem eisenstein_weak_gauge_weight {F G ι : Type*} [Field F] [CharZero F] [Group G] {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (ρ : G →* Matrix (Fin 2) (Fin 2) F) (hdet : ∀ x : G, (ρ x).det = 1) {g₁ g₂ : G}
    (h₁ : ρ g₁ = eisHalfA ω) (h₂ : ρ g₂ = eisHalfB ω) {W : (ι → G) → ℝ} (hW : Summable W)
    (hinv : ∀ (h : G) (U : ι → G), W (fun i => h * U i * h⁻¹) = W U) {U : ι → G} (hU : W U ≠ 0) (i : ι) :
    ρ (U i) = 1 ∨ ρ (U i) = -1 :=
  eisenstein_weak_fc_pm_one hω ρ hdet h₁ h₂ (gauge_weight_support hW hinv hU i)

/-! ### The colour part of the whole-number links -/

/-- **A 2×2 matrix commuting with a non-scalar power of `A` commutes with `A`:** it is `a • 1 + b • Aⁿ⁺¹`
(`fin_two_commute_eq`). -/
theorem commute_of_commute_pow {F : Type*} [Field F] {A X : Matrix (Fin 2) (Fin 2) F} {n : ℕ}
    (hn : ∀ c : F, A ^ (n + 1) ≠ c • (1 : Matrix (Fin 2) (Fin 2) F)) (h : X * A ^ (n + 1) = A ^ (n + 1) * X) :
    X * A = A * X := by
  obtain ⟨a, b, hab⟩ := fin_two_commute_eq hn h.symm
  rw [hab]
  exact (((Commute.one_left A).smul_left a).add_left (((Commute.refl A).pow_left (n + 1)).smul_left b)).eq

/-- **A 2×2 matrix commuting with two non-commuting matrices is scalar:** otherwise both would be polynomials in it
(`fin_two_commute_eq`) and would commute. -/
theorem scalar_of_commute_two {F : Type*} [Field F] {A B X : Matrix (Fin 2) (Fin 2) F} (hAB : A * B ≠ B * A)
    (hA : X * A = A * X) (hB : X * B = B * X) : ∃ c : F, X = c • (1 : Matrix (Fin 2) (Fin 2) F) := by
  by_contra hns
  push Not at hns
  obtain ⟨a₁, b₁, e₁⟩ := fin_two_commute_eq hns hA
  obtain ⟨a₂, b₂, e₂⟩ := fin_two_commute_eq hns hB
  apply hAB
  rw [e₁, e₂]
  have hX : Commute (a₁ • (1 : Matrix (Fin 2) (Fin 2) F) + b₁ • X) X :=
    ((Commute.one_left X).smul_left a₁).add_left ((Commute.refl X).smul_left b₁)
  exact (((Commute.one_right _).smul_right a₂).add_right (hX.smul_right b₂)).eq

/-- **No positive power has trace `2`** for a 2×2 matrix of determinant `1` over a field of characteristic zero with
`q · tr M = t`, `q` an even and `t` an odd integer: `qⁿ tr(Mⁿ)` is odd for `n ≥ 1` (`traceSeqPair_odd`). -/
theorem trace_pow_ne_two_of_odd {F : Type*} [Field F] [CharZero F] {M : Matrix (Fin 2) (Fin 2) F}
    (hM : M.det = 1) {q t : ℤ} (hq : Even q) (ht : Odd t) (htr : (q : F) * M.trace = t) (n : ℕ) :
    (M ^ (n + 1)).trace ≠ 2 := by
  intro h
  have htr' := (traceSeqPair_cast hM htr n).2
  obtain ⟨a, ha⟩ := traceSeqPair_odd hq ht n
  rw [h, ha] at htr'
  have hint : ((2 * q ^ (n + 1) : ℤ) : F) = ((2 * a + 1 : ℤ) : F) := by
    push_cast at htr' ⊢
    linear_combination htr'
  have h2 := Int.cast_injective hint
  have h21 : (2 : ℤ) ∣ 1 := ⟨q ^ (n + 1) - a, by linear_combination -h2⟩
  omega

/-- **Positive powers of `eisHalfA ω`**, for `ω² + ω + 1 = 0` in characteristic zero, have determinant `1`, trace other
than `2`, and are not scalar. -/
theorem eisHalfA_pow {F : Type*} [Field F] [CharZero F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (n : ℕ) :
    (eisHalfA ω ^ (n + 1)).det = 1 ∧ (eisHalfA ω ^ (n + 1)).trace ≠ 2 ∧
      ∀ c : F, eisHalfA ω ^ (n + 1) ≠ c • (1 : Matrix (Fin 2) (Fin 2) F) :=
  ⟨by rw [Matrix.det_pow, eisHalfA_det hω, one_pow],
    trace_pow_ne_two_of_odd (q := 4) (t := 7) (eisHalfA_det hω) ⟨2, by norm_num⟩ ⟨3, by norm_num⟩
      (eisHalfA_trace hω) n,
    pow_ne_smul_one_of_odd (q := 4) (t := 7) (eisHalfA_det hω) ⟨2, by norm_num⟩ ⟨3, by norm_num⟩
      (eisHalfA_trace hω) n⟩

/-- **Positive powers of `eisHalfB ω`**, for `ω² + ω + 1 = 0` in characteristic zero, have determinant `1`, trace other
than `2`, and are not scalar. -/
theorem eisHalfB_pow {F : Type*} [Field F] [CharZero F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (n : ℕ) :
    (eisHalfB ω ^ (n + 1)).det = 1 ∧ (eisHalfB ω ^ (n + 1)).trace ≠ 2 ∧
      ∀ c : F, eisHalfB ω ^ (n + 1) ≠ c • (1 : Matrix (Fin 2) (Fin 2) F) :=
  ⟨by rw [Matrix.det_pow, eisHalfB_det hω, one_pow],
    trace_pow_ne_two_of_odd (q := 2) (t := 3) (eisHalfB_det hω) ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
      (eisHalfB_trace ω) n,
    pow_ne_smul_one_of_odd (q := 2) (t := 3) (eisHalfB_det hω) ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
      (eisHalfB_trace ω) n⟩

/-- A 2×2 matrix in the top-left corner of a 3×3 matrix, with `1` in the remaining diagonal place. -/
def blkUp {F : Type*} [Field F] (M : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 3) (Fin 3) F :=
  !![M 0 0, M 0 1, 0; M 1 0, M 1 1, 0; 0, 0, 1]

/-- A 2×2 matrix in the bottom-right corner of a 3×3 matrix, with `1` in the remaining diagonal place. -/
def blkDown {F : Type*} [Field F] (M : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 3) (Fin 3) F :=
  !![1, 0, 0; 0, M 0 0, M 0 1; 0, M 1 0, M 1 1]

/-- **`blkUp` is multiplicative.** -/
theorem blkUp_mul {F : Type*} [Field F] (M N : Matrix (Fin 2) (Fin 2) F) : blkUp (M * N) = blkUp M * blkUp N := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [blkUp, Matrix.mul_apply, Fin.sum_univ_two]

/-- **`blkDown` is multiplicative.** -/
theorem blkDown_mul {F : Type*} [Field F] (M N : Matrix (Fin 2) (Fin 2) F) :
    blkDown (M * N) = blkDown M * blkDown N := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [blkDown, Matrix.mul_apply, Fin.sum_univ_two]

/-- **`blkUp 1 = 1`.** -/
theorem blkUp_one {F : Type*} [Field F] : blkUp (1 : Matrix (Fin 2) (Fin 2) F) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blkUp]

/-- **`blkDown 1 = 1`.** -/
theorem blkDown_one {F : Type*} [Field F] : blkDown (1 : Matrix (Fin 2) (Fin 2) F) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blkDown]

/-- **`blkUp (Mⁿ) = (blkUp M)ⁿ`.** -/
theorem blkUp_pow {F : Type*} [Field F] (M : Matrix (Fin 2) (Fin 2) F) (n : ℕ) : blkUp (M ^ n) = blkUp M ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, blkUp_one]
  | succ n ih => rw [pow_succ, pow_succ, blkUp_mul, ih]

/-- **`blkDown (Mⁿ) = (blkDown M)ⁿ`.** -/
theorem blkDown_pow {F : Type*} [Field F] (M : Matrix (Fin 2) (Fin 2) F) (n : ℕ) :
    blkDown (M ^ n) = blkDown M ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, blkDown_one]
  | succ n ih => rw [pow_succ, pow_succ, blkDown_mul, ih]

/-- **`blkUp` of a special unitary matrix is special unitary.** -/
theorem blkUp_mem {F : Type*} [Field F] [StarRing F] {M : Matrix (Fin 2) (Fin 2) F}
    (hM : M ∈ Matrix.specialUnitaryGroup (Fin 2) F) : blkUp M ∈ Matrix.specialUnitaryGroup (Fin 3) F := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff] at hM ⊢
  obtain ⟨hu, hd⟩ := hM
  have hs : star (blkUp M) = blkUp (star M) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blkUp]
  refine ⟨by rw [hs, ← blkUp_mul, hu, blkUp_one], ?_⟩
  rw [← hd]
  simp [blkUp, Matrix.det_fin_three, Matrix.det_fin_two]

/-- **`blkDown` of a special unitary matrix is special unitary.** -/
theorem blkDown_mem {F : Type*} [Field F] [StarRing F] {M : Matrix (Fin 2) (Fin 2) F}
    (hM : M ∈ Matrix.specialUnitaryGroup (Fin 2) F) : blkDown M ∈ Matrix.specialUnitaryGroup (Fin 3) F := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff] at hM ⊢
  obtain ⟨hu, hd⟩ := hM
  have hs : star (blkDown M) = blkDown (star M) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blkDown]
  refine ⟨by rw [hs, ← blkDown_mul, hu, blkDown_one], ?_⟩
  rw [← hd]
  simp [blkDown, Matrix.det_fin_three, Matrix.det_fin_two]

/-- **A 3×3 matrix commuting with `blkUp M`**, for `M` of determinant `1` and trace other than `2` (so without the
eigenvalue `1`), is block diagonal, and its top-left 2×2 block commutes with `M`. -/
theorem commute_blkUp {F : Type*} [Field F] {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det = 1) (ht : M.trace ≠ 2)
    {X : Matrix (Fin 3) (Fin 3) F} (h : X * blkUp M = blkUp M * X) :
    X 0 2 = 0 ∧ X 1 2 = 0 ∧ X 2 0 = 0 ∧ X 2 1 = 0 ∧
      !![X 0 0, X 0 1; X 1 0, X 1 1] * M = M * !![X 0 0, X 0 1; X 1 0, X 1 1] := by
  have e : ∀ i j, (X * blkUp M) i j = (blkUp M * X) i j := fun i j => by rw [h]
  have e00 := e 0 0
  have e01 := e 0 1
  have e02 := e 0 2
  have e10 := e 1 0
  have e11 := e 1 1
  have e12 := e 1 2
  have e20 := e 2 0
  have e21 := e 2 1
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three] at e00 e01 e02 e10 e11 e12 e20 e21
  change X 0 0 * M 0 0 + X 0 1 * M 1 0 + X 0 2 * 0 = M 0 0 * X 0 0 + M 0 1 * X 1 0 + 0 * X 2 0 at e00
  change X 0 0 * M 0 1 + X 0 1 * M 1 1 + X 0 2 * 0 = M 0 0 * X 0 1 + M 0 1 * X 1 1 + 0 * X 2 1 at e01
  change X 0 0 * 0 + X 0 1 * 0 + X 0 2 * 1 = M 0 0 * X 0 2 + M 0 1 * X 1 2 + 0 * X 2 2 at e02
  change X 1 0 * M 0 0 + X 1 1 * M 1 0 + X 1 2 * 0 = M 1 0 * X 0 0 + M 1 1 * X 1 0 + 0 * X 2 0 at e10
  change X 1 0 * M 0 1 + X 1 1 * M 1 1 + X 1 2 * 0 = M 1 0 * X 0 1 + M 1 1 * X 1 1 + 0 * X 2 1 at e11
  change X 1 0 * 0 + X 1 1 * 0 + X 1 2 * 1 = M 1 0 * X 0 2 + M 1 1 * X 1 2 + 0 * X 2 2 at e12
  change X 2 0 * M 0 0 + X 2 1 * M 1 0 + X 2 2 * 0 = 0 * X 0 0 + 0 * X 1 0 + 1 * X 2 0 at e20
  change X 2 0 * M 0 1 + X 2 1 * M 1 1 + X 2 2 * 0 = 0 * X 0 1 + 0 * X 1 1 + 1 * X 2 1 at e21
  have hM' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by rwa [Matrix.det_fin_two] at hM
  have htr : M.trace = M 0 0 + M 1 1 := Matrix.trace_fin_two M
  have hne : 2 - M.trace ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  have z02 : X 0 2 * (2 - M.trace) = 0 := by
    linear_combination (1 - M 1 1) * e02 + M 0 1 * e12 - X 0 2 * hM' - X 0 2 * htr
  have z12 : X 1 2 * (2 - M.trace) = 0 := by
    linear_combination M 1 0 * e02 + (1 - M 0 0) * e12 - X 1 2 * hM' - X 1 2 * htr
  have z20 : X 2 0 * (2 - M.trace) = 0 := by
    linear_combination (M 1 1 - 1) * e20 - M 1 0 * e21 - X 2 0 * hM' - X 2 0 * htr
  have z21 : X 2 1 * (2 - M.trace) = 0 := by
    linear_combination -M 0 1 * e20 + (M 0 0 - 1) * e21 - X 2 1 * hM' - X 2 1 * htr
  refine ⟨(mul_eq_zero.mp z02).resolve_right hne, (mul_eq_zero.mp z12).resolve_right hne,
    (mul_eq_zero.mp z20).resolve_right hne, (mul_eq_zero.mp z21).resolve_right hne, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · change X 0 0 * M 0 0 + X 0 1 * M 1 0 = M 0 0 * X 0 0 + M 0 1 * X 1 0
    linear_combination e00
  · change X 0 0 * M 0 1 + X 0 1 * M 1 1 = M 0 0 * X 0 1 + M 0 1 * X 1 1
    linear_combination e01
  · change X 1 0 * M 0 0 + X 1 1 * M 1 0 = M 1 0 * X 0 0 + M 1 1 * X 1 0
    linear_combination e10
  · change X 1 0 * M 0 1 + X 1 1 * M 1 1 = M 1 0 * X 0 1 + M 1 1 * X 1 1
    linear_combination e11

/-- **A 3×3 matrix commuting with `blkDown M`**, for `M` of determinant `1` and trace other than `2`, is block
diagonal, and its bottom-right 2×2 block commutes with `M`. -/
theorem commute_blkDown {F : Type*} [Field F] {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det = 1) (ht : M.trace ≠ 2)
    {X : Matrix (Fin 3) (Fin 3) F} (h : X * blkDown M = blkDown M * X) :
    X 0 1 = 0 ∧ X 0 2 = 0 ∧ X 1 0 = 0 ∧ X 2 0 = 0 ∧
      !![X 1 1, X 1 2; X 2 1, X 2 2] * M = M * !![X 1 1, X 1 2; X 2 1, X 2 2] := by
  have e : ∀ i j, (X * blkDown M) i j = (blkDown M * X) i j := fun i j => by rw [h]
  have e01 := e 0 1
  have e02 := e 0 2
  have e10 := e 1 0
  have e11 := e 1 1
  have e12 := e 1 2
  have e20 := e 2 0
  have e21 := e 2 1
  have e22 := e 2 2
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three] at e01 e02 e10 e11 e12 e20 e21 e22
  change X 0 0 * 0 + X 0 1 * M 0 0 + X 0 2 * M 1 0 = 1 * X 0 1 + 0 * X 1 1 + 0 * X 2 1 at e01
  change X 0 0 * 0 + X 0 1 * M 0 1 + X 0 2 * M 1 1 = 1 * X 0 2 + 0 * X 1 2 + 0 * X 2 2 at e02
  change X 1 0 * 1 + X 1 1 * 0 + X 1 2 * 0 = 0 * X 0 0 + M 0 0 * X 1 0 + M 0 1 * X 2 0 at e10
  change X 1 0 * 0 + X 1 1 * M 0 0 + X 1 2 * M 1 0 = 0 * X 0 1 + M 0 0 * X 1 1 + M 0 1 * X 2 1 at e11
  change X 1 0 * 0 + X 1 1 * M 0 1 + X 1 2 * M 1 1 = 0 * X 0 2 + M 0 0 * X 1 2 + M 0 1 * X 2 2 at e12
  change X 2 0 * 1 + X 2 1 * 0 + X 2 2 * 0 = 0 * X 0 0 + M 1 0 * X 1 0 + M 1 1 * X 2 0 at e20
  change X 2 0 * 0 + X 2 1 * M 0 0 + X 2 2 * M 1 0 = 0 * X 0 1 + M 1 0 * X 1 1 + M 1 1 * X 2 1 at e21
  change X 2 0 * 0 + X 2 1 * M 0 1 + X 2 2 * M 1 1 = 0 * X 0 2 + M 1 0 * X 1 2 + M 1 1 * X 2 2 at e22
  have hM' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by rwa [Matrix.det_fin_two] at hM
  have htr : M.trace = M 0 0 + M 1 1 := Matrix.trace_fin_two M
  have hne : 2 - M.trace ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  have z01 : X 0 1 * (2 - M.trace) = 0 := by
    linear_combination (M 1 1 - 1) * e01 - M 1 0 * e02 - X 0 1 * hM' - X 0 1 * htr
  have z02 : X 0 2 * (2 - M.trace) = 0 := by
    linear_combination -M 0 1 * e01 + (M 0 0 - 1) * e02 - X 0 2 * hM' - X 0 2 * htr
  have z10 : X 1 0 * (2 - M.trace) = 0 := by
    linear_combination (1 - M 1 1) * e10 + M 0 1 * e20 - X 1 0 * hM' - X 1 0 * htr
  have z20 : X 2 0 * (2 - M.trace) = 0 := by
    linear_combination M 1 0 * e10 + (1 - M 0 0) * e20 - X 2 0 * hM' - X 2 0 * htr
  refine ⟨(mul_eq_zero.mp z01).resolve_right hne, (mul_eq_zero.mp z02).resolve_right hne,
    (mul_eq_zero.mp z10).resolve_right hne, (mul_eq_zero.mp z20).resolve_right hne, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · change X 1 1 * M 0 0 + X 1 2 * M 1 0 = M 0 0 * X 1 1 + M 0 1 * X 2 1
    linear_combination e11
  · change X 1 1 * M 0 1 + X 1 2 * M 1 1 = M 0 0 * X 1 2 + M 0 1 * X 2 2
    linear_combination e12
  · change X 2 1 * M 0 0 + X 2 2 * M 1 0 = M 1 0 * X 1 1 + M 1 1 * X 2 1
    linear_combination e21
  · change X 2 1 * M 0 1 + X 2 2 * M 1 1 = M 1 0 * X 1 2 + M 1 1 * X 2 2
    linear_combination e22

/-- **The entries of a scalar 2×2 matrix.** -/
theorem fin_two_scalar_entries {F : Type*} [Field F] {a b c d z : F}
    (h : !![a, b; c, d] = z • (1 : Matrix (Fin 2) (Fin 2) F)) : a = z ∧ b = 0 ∧ c = 0 ∧ d = z := by
  have e : ∀ i j, (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) F) i j = (z • (1 : Matrix (Fin 2) (Fin 2) F)) i j :=
    fun i j => by rw [h]
  exact ⟨by simpa using e 0 0, by simpa using e 0 1, by simpa using e 1 0, by simpa using e 1 1⟩

/-- **A 3×3 matrix commuting with powers of four block matrices is scalar.** Let `A` and `B` be 2×2 matrices that do
not commute, every positive power of each having determinant `1`, trace other than `2` and not being scalar. A matrix
commuting with positive powers of `blkUp A`, `blkUp B`, `blkDown A` and `blkDown B` is block diagonal for both corners
(`commute_blkUp`, `commute_blkDown`), each of its two 2×2 blocks commutes with `A` and `B`
(`commute_of_commute_pow`), so each is scalar (`scalar_of_commute_two`), and the two blocks share an entry. -/
theorem scalar_of_commute_blocks {F : Type*} [Field F] {A B : Matrix (Fin 2) (Fin 2) F} (hAB : A * B ≠ B * A)
    (hA : ∀ n : ℕ, (A ^ (n + 1)).det = 1 ∧ (A ^ (n + 1)).trace ≠ 2 ∧
      ∀ c : F, A ^ (n + 1) ≠ c • (1 : Matrix (Fin 2) (Fin 2) F))
    (hB : ∀ n : ℕ, (B ^ (n + 1)).det = 1 ∧ (B ^ (n + 1)).trace ≠ 2 ∧
      ∀ c : F, B ^ (n + 1) ≠ c • (1 : Matrix (Fin 2) (Fin 2) F))
    {T : Matrix (Fin 3) (Fin 3) F} {n₁ n₂ n₃ n₄ : ℕ}
    (e₁ : blkUp A ^ (n₁ + 1) * T = T * blkUp A ^ (n₁ + 1)) (e₂ : blkUp B ^ (n₂ + 1) * T = T * blkUp B ^ (n₂ + 1))
    (e₃ : blkDown A ^ (n₃ + 1) * T = T * blkDown A ^ (n₃ + 1))
    (e₄ : blkDown B ^ (n₄ + 1) * T = T * blkDown B ^ (n₄ + 1)) :
    ∃ c : F, T = c • (1 : Matrix (Fin 3) (Fin 3) F) := by
  rw [← blkUp_pow] at e₁ e₂
  rw [← blkDown_pow] at e₃ e₄
  obtain ⟨u02, -, u20, -, uA⟩ := commute_blkUp (hA n₁).1 (hA n₁).2.1 e₁.symm
  obtain ⟨-, -, -, -, uB⟩ := commute_blkUp (hB n₂).1 (hB n₂).2.1 e₂.symm
  obtain ⟨-, -, -, -, dA⟩ := commute_blkDown (hA n₃).1 (hA n₃).2.1 e₃.symm
  obtain ⟨-, -, -, -, dB⟩ := commute_blkDown (hB n₄).1 (hB n₄).2.1 e₄.symm
  obtain ⟨c, hc⟩ := scalar_of_commute_two hAB (commute_of_commute_pow (hA n₁).2.2 uA)
    (commute_of_commute_pow (hB n₂).2.2 uB)
  obtain ⟨d, hd⟩ := scalar_of_commute_two hAB (commute_of_commute_pow (hA n₃).2.2 dA)
    (commute_of_commute_pow (hB n₄).2.2 dB)
  obtain ⟨t00, t01, t10, t11⟩ := fin_two_scalar_entries hc
  obtain ⟨s11, s12, s21, s22⟩ := fin_two_scalar_entries hd
  have t22 : T 2 2 = c := s22.trans (s11.symm.trans t11)
  refine ⟨c, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [t00, t01, u02, t10, t11, s12, u20, s21, t22]

/-- **A point with finitely many images is fixed by a positive power of every element.** For an action `act` of a
group, the images of `x` under `1, g, g², …` cannot all differ. -/
theorem exists_pow_fixed_of_finite {G X : Type*} [Group G] {act : G → X → X} (h1 : ∀ x, act 1 x = x)
    (hmul : ∀ (a b : G) (x : X), act (a * b) x = act a (act b x)) (g : G) {x : X}
    (hx : (Set.range fun h : G => act h x).Finite) : ∃ n : ℕ, act (g ^ (n + 1)) x = x := by
  have := hx.to_subtype
  obtain ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨act (g ^ k) x, ⟨g ^ k, rfl⟩⟩ : Set.range fun h : G => act h x))
  have hf' : act (g ^ i) x = act (g ^ j) x := congrArg Subtype.val hf
  have aux : ∀ a b : ℕ, a < b → act (g ^ a) x = act (g ^ b) x → ∃ n : ℕ, act (g ^ (n + 1)) x = x := by
    intro a b hab h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hab
    refine ⟨n, ?_⟩
    have e : (g ^ a)⁻¹ * g ^ (a + n + 1) = g ^ (n + 1) := by
      rw [add_assoc a n 1, pow_add g a (n + 1), inv_mul_cancel_left]
    rw [← e, hmul, ← h, ← hmul, inv_mul_cancel, h1]
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact aux i j hlt hf'
  · exact aux j i hlt hf'.symm

/-- **A table with an adjoint pair of indices and finitely many images commutes with a positive power of every
element:** `exists_pow_fixed_of_finite` for the action `T ↦ ρ(h) T ρ(h)⁻¹`. -/
theorem exists_pow_commute_table {F G m : Type*} [Field F] [Group G] [Fintype m] [DecidableEq m]
    (ρ : G →* Matrix m m F) (x : G) {T : Matrix m m F} (hT : (Set.range fun h : G => ρ h * T * ρ h⁻¹).Finite) :
    ∃ n : ℕ, ρ x ^ (n + 1) * T = T * ρ x ^ (n + 1) := by
  have h1 : ∀ S : Matrix m m F, ρ 1 * S * ρ (1 : G)⁻¹ = S := fun S => by
    rw [inv_one, map_one ρ, one_mul, mul_one]
  have hm : ∀ (a b : G) (S : Matrix m m F), ρ (a * b) * S * ρ (a * b)⁻¹ = ρ a * (ρ b * S * ρ b⁻¹) * ρ a⁻¹ :=
    fun a b S => by
      rw [mul_inv_rev, map_mul ρ, map_mul ρ]
      simp only [mul_assoc]
  obtain ⟨n, hn⟩ := exists_pow_fixed_of_finite (act := fun (h : G) (S : Matrix m m F) => ρ h * S * ρ h⁻¹) h1 hm x hT
  have hn' : ρ (x ^ (n + 1)) * T * ρ (x ^ (n + 1))⁻¹ = T := hn
  refine ⟨n, ?_⟩
  rw [← map_pow ρ]
  calc ρ (x ^ (n + 1)) * T = ρ (x ^ (n + 1)) * T * (ρ (x ^ (n + 1))⁻¹ * ρ (x ^ (n + 1))) := by
        rw [← map_mul ρ, inv_mul_cancel, map_one ρ, mul_one]
    _ = ρ (x ^ (n + 1)) * T * ρ (x ^ (n + 1))⁻¹ * ρ (x ^ (n + 1)) := (mul_assoc _ _ _).symm
    _ = T * ρ (x ^ (n + 1)) := by rw [hn']

/-- **Weak tables with an adjoint pair of indices: only multiples of `1`.** Let a group act by 2×2 matrices over a
field of characteristic zero, two of them `eisHalfA ω` and `eisHalfB ω` (`ω² + ω + 1 = 0`). A 2×2 table with finitely
many images `ρ(h) T ρ(h)⁻¹` is a multiple of `1`. -/
theorem eisenstein_weak_adjoint_table {F G : Type*} [Field F] [CharZero F] [Group G] {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (ρ : G →* Matrix (Fin 2) (Fin 2) F) {g₁ g₂ : G} (h₁ : ρ g₁ = eisHalfA ω)
    (h₂ : ρ g₂ = eisHalfB ω) {T : Matrix (Fin 2) (Fin 2) F}
    (hT : (Set.range fun h : G => ρ h * T * ρ h⁻¹).Finite) : ∃ c : F, T = c • (1 : Matrix (Fin 2) (Fin 2) F) := by
  obtain ⟨n₁, e₁⟩ := exists_pow_commute_table ρ g₁ hT
  obtain ⟨n₂, e₂⟩ := exists_pow_commute_table ρ g₂ hT
  rw [h₁] at e₁
  rw [h₂] at e₂
  exact scalar_of_commute_two (eisHalf_mul_ne hω) (commute_of_commute_pow (eisHalfA_pow hω n₁).2.2 e₁.symm)
    (commute_of_commute_pow (eisHalfB_pow hω n₂).2.2 e₂.symm)

/-- **Colour tables with an adjoint pair of indices: only multiples of `1`.** Let a group act by 3×3 matrices over a
field of characteristic zero, four of them `blkUp` and `blkDown` of `eisHalfA ω` and `eisHalfB ω` (`ω² + ω + 1 = 0`). A
3×3 table with finitely many images `ρ(h) T ρ(h)⁻¹` is a multiple of `1` (`scalar_of_commute_blocks`). -/
theorem eisenstein_colour_adjoint_table {F G : Type*} [Field F] [CharZero F] [Group G] {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (ρ : G →* Matrix (Fin 3) (Fin 3) F) {g₁ g₂ g₃ g₄ : G}
    (h₁ : ρ g₁ = blkUp (eisHalfA ω)) (h₂ : ρ g₂ = blkUp (eisHalfB ω)) (h₃ : ρ g₃ = blkDown (eisHalfA ω))
    (h₄ : ρ g₄ = blkDown (eisHalfB ω)) {T : Matrix (Fin 3) (Fin 3) F}
    (hT : (Set.range fun h : G => ρ h * T * ρ h⁻¹).Finite) : ∃ c : F, T = c • (1 : Matrix (Fin 3) (Fin 3) F) := by
  obtain ⟨n₁, e₁⟩ := exists_pow_commute_table ρ g₁ hT
  obtain ⟨n₂, e₂⟩ := exists_pow_commute_table ρ g₂ hT
  obtain ⟨n₃, e₃⟩ := exists_pow_commute_table ρ g₃ hT
  obtain ⟨n₄, e₄⟩ := exists_pow_commute_table ρ g₄ hT
  rw [h₁] at e₁
  rw [h₂] at e₂
  rw [h₃] at e₃
  rw [h₄] at e₄
  exact scalar_of_commute_blocks (eisHalf_mul_ne hω) (eisHalfA_pow hω) (eisHalfB_pow hω) e₁ e₂ e₃ e₄

/-- **Over `ℤ[ω, 1/2]` the colour group has no non-scalar element with finitely many conjugates.** Any group acting
by 3×3 matrices over a field of characteristic zero that contains elements acting by `blkUp` and `blkDown` of
`eisHalfA ω` and `eisHalfB ω` (`ω² + ω + 1 = 0`) has every element with finitely many conjugates acting by a multiple
of `1` (`eisenstein_colour_adjoint_table`). These four lie in `SU(3)` with entries in `ℤ[ω, 1/2]` (`blkUp_mem`,
`blkDown_mem`), so this applies to `SU(3, ℤ[ω, 1/2])` and to every group of matrices containing it, with no density
statement. -/
theorem eisenstein_colour_fc_scalar {F G : Type*} [Field F] [CharZero F] [Group G] {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (ρ : G →* Matrix (Fin 3) (Fin 3) F) {g₁ g₂ g₃ g₄ : G}
    (h₁ : ρ g₁ = blkUp (eisHalfA ω)) (h₂ : ρ g₂ = blkUp (eisHalfB ω)) (h₃ : ρ g₃ = blkDown (eisHalfA ω))
    (h₄ : ρ g₄ = blkDown (eisHalfB ω)) {g : G} (hg : (Set.range fun h : G => h * g * h⁻¹).Finite) :
    ∃ c : F, ρ g = c • (1 : Matrix (Fin 3) (Fin 3) F) := by
  refine eisenstein_colour_adjoint_table hω ρ h₁ h₂ h₃ h₄ ((hg.image ⇑ρ).subset ?_)
  rintro _ ⟨h, rfl⟩
  exact ⟨h * g * h⁻¹, ⟨h, rfl⟩, show ρ (h * g * h⁻¹) = ρ h * ρ g * ρ h⁻¹ by rw [map_mul ρ, map_mul ρ]⟩

/-- **In the Standard Model's group over `ℤ[ω, 1/2]` only the centre has finitely many conjugates.** Let a group act
through a `U(2)` part `ρ₂` and a `U(3)` part `ρ₃`, matrices over a field of characteristic zero, and contain elements
whose `U(2)` parts are `eisHalfA ω` and `eisHalfB ω` (`ω² + ω + 1 = 0`) and elements whose `U(3)` parts are `blkUp` and
`blkDown` of them, as `S(U(2) × U(3))` with entries in `ℤ[ω, 1/2]` does (with the other part `1`). An element with
finitely many conjugates has both parts scalar, so it lies in the centre of the Standard Model's group
(`eisenstein_weak_fc_scalar`, `eisenstein_colour_fc_scalar`). -/
theorem eisenstein_sm_fc_central {F G : Type*} [Field F] [CharZero F] [Group G] {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (ρ₂ : G →* Matrix (Fin 2) (Fin 2) F) (ρ₃ : G →* Matrix (Fin 3) (Fin 3) F) {w₁ w₂ c₁ c₂ c₃ c₄ : G}
    (hw₁ : ρ₂ w₁ = eisHalfA ω) (hw₂ : ρ₂ w₂ = eisHalfB ω) (hc₁ : ρ₃ c₁ = blkUp (eisHalfA ω))
    (hc₂ : ρ₃ c₂ = blkUp (eisHalfB ω)) (hc₃ : ρ₃ c₃ = blkDown (eisHalfA ω)) (hc₄ : ρ₃ c₄ = blkDown (eisHalfB ω))
    {g : G} (hg : (Set.range fun h : G => h * g * h⁻¹).Finite) :
    (∃ z : F, ρ₂ g = z • (1 : Matrix (Fin 2) (Fin 2) F)) ∧ ∃ w : F, ρ₃ g = w • (1 : Matrix (Fin 3) (Fin 3) F) :=
  ⟨eisenstein_weak_fc_scalar hω ρ₂ hw₁ hw₂ hg, eisenstein_colour_fc_scalar hω ρ₃ hc₁ hc₂ hc₃ hc₄ hg⟩

/-- **Standard Model links over `ℤ[ω, 1/2]`: a summable gauge-invariant weight sees only the centre.** With link
variables in a group as in `eisenstein_sm_fc_central`, such as `S(U(2) × U(3))` with entries in `ℤ[ω, 1/2]`, counting
measure and the links of a maximal tree fixed, a summable weight invariant under the remaining gauge transformations
is nonzero only where every link outside the tree has scalar `U(2)` and `U(3)` parts (`gauge_weight_support`). -/
theorem eisenstein_sm_gauge_weight {F G ι : Type*} [Field F] [CharZero F] [Group G] {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (ρ₂ : G →* Matrix (Fin 2) (Fin 2) F) (ρ₃ : G →* Matrix (Fin 3) (Fin 3) F)
    {w₁ w₂ c₁ c₂ c₃ c₄ : G} (hw₁ : ρ₂ w₁ = eisHalfA ω) (hw₂ : ρ₂ w₂ = eisHalfB ω)
    (hc₁ : ρ₃ c₁ = blkUp (eisHalfA ω)) (hc₂ : ρ₃ c₂ = blkUp (eisHalfB ω)) (hc₃ : ρ₃ c₃ = blkDown (eisHalfA ω))
    (hc₄ : ρ₃ c₄ = blkDown (eisHalfB ω)) {W : (ι → G) → ℝ} (hW : Summable W)
    (hinv : ∀ (h : G) (U : ι → G), W (fun i => h * U i * h⁻¹) = W U) {U : ι → G} (hU : W U ≠ 0) (i : ι) :
    (∃ z : F, ρ₂ (U i) = z • (1 : Matrix (Fin 2) (Fin 2) F)) ∧
      ∃ w : F, ρ₃ (U i) = w • (1 : Matrix (Fin 3) (Fin 3) F) :=
  eisenstein_sm_fc_central hω ρ₂ ρ₃ hw₁ hw₂ hc₁ hc₂ hc₃ hc₄ (gauge_weight_support hW hinv hU i)

/-- **Matter that can be averaged over does not help.** Let the links carry a weight that also depends on matter
fields `φ`, invariant when links and matter are transformed together, and let `I` be an average over the matter fields
that gauge transformations preserve, such as the integral of an ordinary Higgs field against an invariant measure. If
the averaged weight is summable over the links, it is again invariant, so it is nonzero only where every link has
finitely many conjugates (`gauge_weight_support`). -/
theorem matter_average_support {G ι Φ : Type*} [Group G] [SMul G Φ] {I : (Φ → ℝ) → ℝ}
    (hI : ∀ (h : G) (f : Φ → ℝ), I (fun φ => f (h • φ)) = I f) {W : (ι → G) → Φ → ℝ}
    (hinv : ∀ (h : G) (U : ι → G) (φ : Φ), W (fun i => h * U i * h⁻¹) (h • φ) = W U φ)
    (hW : Summable fun U => I (W U)) {U : ι → G} (hU : I (W U) ≠ 0) (i : ι) :
    (Set.range fun h : G => h * U i * h⁻¹).Finite := by
  refine gauge_weight_support (W := fun V => I (W V)) hW (fun h V => ?_) hU i
  calc I (W fun j => h * V j * h⁻¹) = I (fun φ => W (fun j => h * V j * h⁻¹) (h • φ)) :=
        (hI h (W fun j => h * V j * h⁻¹)).symm
    _ = I (W V) := congrArg I (funext fun φ => hinv h V φ)

/-! ### Tables on whole-number links -/

/-- **A summable weight on tables that is invariant under a family of transformations is nonzero only on tables with
finitely many images** (`summable_const_eq_zero`). `gauge_weight_support` is the case of links. -/
theorem table_weight_support {G X : Type*} {act : G → X → X} {f : X → ℝ} (hf : Summable f)
    (hinv : ∀ (g : G) (x : X), f (act g x) = f x) {x : X} (hx : f x ≠ 0) :
    (Set.range fun g : G => act g x).Finite := by
  by_contra hinf
  exact hx (summable_const_eq_zero hf hinf (by rintro _ ⟨g, rfl⟩; exact hinv g x))

/-- **A 2×2 matrix of determinant `1` and trace other than `2` fixes no nonzero vector:** it has no eigenvalue
`1`. -/
theorem fin_two_fixed {F : Type*} [Field F] {N : Matrix (Fin 2) (Fin 2) F} (hN : N.det = 1) (ht : N.trace ≠ 2)
    {x y : F} (hx : N 0 0 * x + N 0 1 * y = x) (hy : N 1 0 * x + N 1 1 * y = y) : x = 0 ∧ y = 0 := by
  rw [Matrix.det_fin_two] at hN
  rw [Matrix.trace_fin_two] at ht
  have hne : 2 - (N 0 0 + N 1 1) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  have zx : x * (2 - (N 0 0 + N 1 1)) = 0 := by
    linear_combination (N 1 1 - 1) * hx - N 0 1 * hy - x * hN
  have zy : y * (2 - (N 0 0 + N 1 1)) = 0 := by
    linear_combination (N 0 0 - 1) * hy - N 1 0 * hx - y * hN
  exact ⟨(mul_eq_zero.mp zx).resolve_right hne, (mul_eq_zero.mp zy).resolve_right hne⟩

/-- **A table fixed by `blkUp N` has zero first and second rows**, for `N` as in `fin_two_fixed`. -/
theorem blkUp_fixed {F n : Type*} [Field F] {N : Matrix (Fin 2) (Fin 2) F} (hN : N.det = 1) (ht : N.trace ≠ 2)
    {T : Matrix (Fin 3) n F} (h : blkUp N * T = T) (j : n) : T 0 j = 0 ∧ T 1 j = 0 := by
  have e0 : (blkUp N * T) 0 j = T 0 j := by rw [h]
  have e1 : (blkUp N * T) 1 j = T 1 j := by rw [h]
  rw [Matrix.mul_apply, Fin.sum_univ_three] at e0 e1
  change N 0 0 * T 0 j + N 0 1 * T 1 j + 0 * T 2 j = T 0 j at e0
  change N 1 0 * T 0 j + N 1 1 * T 1 j + 0 * T 2 j = T 1 j at e1
  exact fin_two_fixed hN ht (by linear_combination e0) (by linear_combination e1)

/-- **A table fixed by `blkDown N` has zero second and third rows**, for `N` as in `fin_two_fixed`. -/
theorem blkDown_fixed {F n : Type*} [Field F] {N : Matrix (Fin 2) (Fin 2) F} (hN : N.det = 1) (ht : N.trace ≠ 2)
    {T : Matrix (Fin 3) n F} (h : blkDown N * T = T) (j : n) : T 1 j = 0 ∧ T 2 j = 0 := by
  have e1 : (blkDown N * T) 1 j = T 1 j := by rw [h]
  have e2 : (blkDown N * T) 2 j = T 2 j := by rw [h]
  rw [Matrix.mul_apply, Fin.sum_univ_three] at e1 e2
  change 0 * T 0 j + N 0 0 * T 1 j + N 0 1 * T 2 j = T 1 j at e1
  change 0 * T 0 j + N 1 0 * T 1 j + N 1 1 * T 2 j = T 2 j at e2
  exact fin_two_fixed hN ht (by linear_combination e1) (by linear_combination e2)

/-- **A table with finitely many images under left multiplication is fixed by a positive power of every element.** -/
theorem exists_pow_mul_table {F G m n : Type*} [Field F] [Group G] [Fintype m] [DecidableEq m]
    (ρ : G →* Matrix m m F) (x : G) {T : Matrix m n F} (hT : (Set.range fun h : G => ρ h * T).Finite) :
    ∃ k : ℕ, ρ x ^ (k + 1) * T = T := by
  have h1 : ∀ S : Matrix m n F, ρ 1 * S = S := fun S => by rw [map_one ρ, Matrix.one_mul]
  have hm : ∀ (a b : G) (S : Matrix m n F), ρ (a * b) * S = ρ a * (ρ b * S) := fun a b S => by
    rw [map_mul ρ, Matrix.mul_assoc]
  obtain ⟨k, hk⟩ := exists_pow_fixed_of_finite (act := fun (h : G) (S : Matrix m n F) => ρ h * S) h1 hm x hT
  refine ⟨k, ?_⟩
  rw [← map_pow ρ]
  exact hk

/-- **Weak tables with one doublet index: only the zero table.** Let a group act by 2×2 matrices `ρ(h)` over a field of
characteristic zero, one of them `eisHalfA ω` (`ω² + ω + 1 = 0`), on the doublet index of a table, `T ↦ ρ(h) T`, and on
none of its other indices `n`. A table with finitely many images is zero: a positive power of `eisHalfA ω` fixes it, and
that power has determinant `1` and trace other than `2`. So a summable weight on such tables that is invariant under the
group, for instance under `SU(2)` with entries in `ℤ[ω, 1/2]`, is nonzero only at the zero table
(`table_weight_support`). -/
theorem eisenstein_doublet_table {F G n : Type*} [Field F] [CharZero F] [Group G] {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (ρ : G →* Matrix (Fin 2) (Fin 2) F) {g : G} (hg : ρ g = eisHalfA ω)
    {T : Matrix (Fin 2) n F} (hT : (Set.range fun h : G => ρ h * T).Finite) : T = 0 := by
  obtain ⟨k, hk⟩ := exists_pow_mul_table ρ g hT
  rw [hg] at hk
  have key : ∀ j, T 0 j = 0 ∧ T 1 j = 0 := fun j => by
    have e0 : (eisHalfA ω ^ (k + 1) * T) 0 j = T 0 j := by rw [hk]
    have e1 : (eisHalfA ω ^ (k + 1) * T) 1 j = T 1 j := by rw [hk]
    rw [Matrix.mul_apply, Fin.sum_univ_two] at e0 e1
    exact fin_two_fixed (eisHalfA_pow hω k).1 (eisHalfA_pow hω k).2.1 e0 e1
  ext i j
  fin_cases i
  · exact (key j).1
  · exact (key j).2

/-- **Colour tables with one triplet index: only the zero table.** The same for a group acting by 3×3 matrices, two of
them `blkUp (eisHalfA ω)` and `blkDown (eisHalfA ω)`, such as `SU(3)` with entries in `ℤ[ω, 1/2]`, on the triplet index
of a table, `T ↦ ρ(h) T`, and on none of its other indices. -/
theorem eisenstein_triplet_table {F G n : Type*} [Field F] [CharZero F] [Group G] {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (ρ : G →* Matrix (Fin 3) (Fin 3) F) {g₁ g₂ : G} (h₁ : ρ g₁ = blkUp (eisHalfA ω))
    (h₂ : ρ g₂ = blkDown (eisHalfA ω)) {T : Matrix (Fin 3) n F} (hT : (Set.range fun h : G => ρ h * T).Finite) :
    T = 0 := by
  obtain ⟨k₁, e₁⟩ := exists_pow_mul_table ρ g₁ hT
  obtain ⟨k₂, e₂⟩ := exists_pow_mul_table ρ g₂ hT
  rw [h₁, ← blkUp_pow] at e₁
  rw [h₂, ← blkDown_pow] at e₂
  ext i j
  fin_cases i
  · exact (blkUp_fixed (eisHalfA_pow hω k₁).1 (eisHalfA_pow hω k₁).2.1 e₁ j).1
  · exact (blkUp_fixed (eisHalfA_pow hω k₁).1 (eisHalfA_pow hω k₁).2.1 e₁ j).2
  · exact (blkDown_fixed (eisHalfA_pow hω k₂).1 (eisHalfA_pow hω k₂).2.1 e₂ j).2

/-! ### Site fields that make whole-number links summable -/

/-- **Distances within an infinite set of points of a compact metric space take infinitely many values.** If they
took finitely many, the positive ones would all be at least some `ε`; finitely many balls of radius `ε/2` cover the
space, and each would contain at most one point of the set. The points are given by an injective map `e`. -/
theorem infinite_dist_of_compact {Γ X : Type*} [MetricSpace X] [CompactSpace X] {e : Γ → X}
    (he : Function.Injective e) {O : Set Γ} (hO : O.Infinite) :
    {r : ℝ | ∃ a ∈ O, ∃ b ∈ O, dist (e a) (e b) = r}.Infinite := by
  intro hfin
  have hU : ({r : ℝ | ∃ a ∈ O, ∃ b ∈ O, dist (e a) (e b) = r} \ {0})ᶜ ∈ nhds (0 : ℝ) :=
    (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 (Set.mem_singleton _)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hsep : ∀ a ∈ O, ∀ b ∈ O, dist (e a) (e b) < ε → a = b := by
    intro a ha b hb hab
    by_contra hne
    have hmem : dist (e a) (e b) ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
      exact hab
    exact hball hmem ⟨⟨a, ha, b, hb, rfl⟩, fun h0 => hne (he (dist_eq_zero.mp (Set.mem_singleton_iff.mp h0)))⟩
  have hone : ∀ z : X, {a : Γ | a ∈ O ∧ dist (e a) z < ε / 2}.Finite := by
    intro z
    refine Set.Subsingleton.finite fun a ha b hb => hsep a ha.1 b hb.1 ?_
    have h1 : dist (e a) z < ε / 2 := ha.2
    have h2 : dist z (e b) < ε / 2 := by
      rw [dist_comm]
      exact hb.2
    linarith [dist_triangle (e a) z (e b)]
  obtain ⟨t, -, hcov⟩ := isCompact_univ.elim_nhds_subcover (fun x : X => Metric.ball x (ε / 2))
    fun x _ => Metric.ball_mem_nhds x (half_pos hε)
  refine hO ((t.finite_toSet.biUnion fun z _ => hone z).subset fun a ha => ?_)
  obtain ⟨z, hz, haz⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ (e a)))
  exact Set.mem_iUnion₂.mpr ⟨z, Finset.mem_coe.mpr hz, ha, Metric.mem_ball.mp haz⟩

/-- **Counting each gauge class once does not by itself make a local whole-number weight summable.** Take loops at one
site with values in a group `Γ` that sits, by an injective map `e`, in a compact metric space whose distances
conjugation by `Γ` preserves, such as a whole-number group in a compact Lie group, and a site field with values in any
set `S` on which `Γ` acts. Let two loops `a` and `b` have the weight `φ a s · ψ b s`, each factor gauge invariant, and
count each gauge class once, `cls` being any labelling that gives the same label only to gauge-equivalent
configurations. If infinitely many loops are images of one loop `u`, allowed by both factors, under gauge
transformations that fix the site field `s`, the sum over labels diverges: two loops taken from these images always have
the same weight, while the distance between them, which is gauge invariant, takes infinitely many values
(`infinite_dist_of_compact`). -/
theorem gauge_class_sum_diverges {Γ S X Q : Type*} [Group Γ] [MulAction Γ S] [MetricSpace X] [CompactSpace X]
    {e : Γ → X} (he : Function.Injective e)
    (hiso : ∀ g a b : Γ, dist (e (g * a * g⁻¹)) (e (g * b * g⁻¹)) = dist (e a) (e b))
    {φ ψ : Γ → S → ℝ} (hφ : ∀ (g a : Γ) (s : S), φ (g * a * g⁻¹) (g • s) = φ a s)
    (hψ : ∀ (g a : Γ) (s : S), ψ (g * a * g⁻¹) (g • s) = ψ a s) {u : Γ} {s : S} (hφu : φ u s ≠ 0)
    (hψu : ψ u s ≠ 0) {O : Set Γ} (hO : O.Infinite) (hOu : ∀ a ∈ O, ∃ g : Γ, g • s = s ∧ g * u * g⁻¹ = a)
    {cls : Γ → Γ → S → Q}
    (hcls : ∀ {a b a' b' : Γ} {r r' : S}, cls a b r = cls a' b' r' →
      ∃ g : Γ, g * a * g⁻¹ = a' ∧ g * b * g⁻¹ = b' ∧ g • r = r')
    {f : Q → ℝ} (hf : ∀ (a b : Γ) (r : S), f (cls a b r) = φ a r * ψ b r) : ¬ Summable f := by
  intro hsum
  have hφO : ∀ a ∈ O, φ a s = φ u s := by
    intro a ha
    obtain ⟨g, hg, rfl⟩ := hOu a ha
    calc φ (g * u * g⁻¹) s = φ (g * u * g⁻¹) (g • s) := by rw [hg]
      _ = φ u s := hφ g u s
  have hψO : ∀ a ∈ O, ψ a s = ψ u s := by
    intro a ha
    obtain ⟨g, hg, rfl⟩ := hOu a ha
    calc ψ (g * u * g⁻¹) s = ψ (g * u * g⁻¹) (g • s) := by rw [hg]
      _ = ψ u s := hψ g u s
  obtain ⟨D, hD, hpick⟩ : ∃ D : Set ℝ, D.Infinite ∧ ∀ r ∈ D, ∃ a ∈ O, ∃ b ∈ O, dist (e a) (e b) = r :=
    ⟨_, infinite_dist_of_compact he hO, fun _ hr => hr⟩
  choose! a ha b hb hab using hpick
  have hinj : Set.InjOn (fun r => cls (a r) (b r) s) D := by
    intro r hr r' hr' h
    obtain ⟨g, h1, h2, -⟩ := hcls h
    calc r = dist (e (a r)) (e (b r)) := (hab r hr).symm
      _ = dist (e (g * a r * g⁻¹)) (e (g * b r * g⁻¹)) := (hiso g (a r) (b r)).symm
      _ = dist (e (a r')) (e (b r')) := by rw [h1, h2]
      _ = r' := hab r' hr'
  refine mul_ne_zero hφu hψu (summable_const_eq_zero hsum (s := (fun r => cls (a r) (b r) s) '' D) ?_ ?_)
  · intro hfin
    exact hD (Set.Finite.of_finite_image hfin hinj)
  · rintro _ ⟨r, hr, rfl⟩
    show f (cls (a r) (b r) s) = φ u s * ψ u s
    rw [hf, hφO _ (ha r hr), hψO _ (hb r hr)]

/-- **A product of summable one-link weights is summable over link configurations.** -/
theorem summable_prod_links {Γ ι : Type*} [Fintype ι] {φ : ι → Γ → ℝ} (h0 : ∀ l u, 0 ≤ φ l u)
    (hφ : ∀ l, Summable (φ l)) : Summable fun U : ι → Γ => ∏ l, φ l (U l) := by
  classical
  refine summable_of_sum_le (c := ∏ l, ∑' u, φ l u) (fun U => Finset.prod_nonneg fun l _ => h0 l (U l)) fun s => ?_
  calc ∑ U ∈ s, ∏ l, φ l (U l)
      ≤ ∑ U ∈ Fintype.piFinset (fun l => s.image fun U : ι → Γ => U l), ∏ l, φ l (U l) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun U hU => ?_)
          fun U _ _ => Finset.prod_nonneg fun l _ => h0 l (U l)
        exact Fintype.mem_piFinset.mpr fun l => Finset.mem_image_of_mem _ hU
    _ = ∏ l, ∑ u ∈ s.image (fun U : ι → Γ => U l), φ l u := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ l, ∑' u, φ l u :=
        Finset.prod_le_prod₀ (fun l _ => Finset.sum_nonneg fun u _ => h0 l u)
          fun l _ => (hφ l).sum_le_tsum _ fun u _ => h0 l u

/-- **A countable group has a positive summable function invariant on both sides under a finite subgroup:** average
one over the subgroup. -/
theorem exists_biinvariant_weight {Γ : Type*} [Group Γ] [Countable Γ] (K : Subgroup Γ) [Finite K] :
    ∃ φ : Γ → ℝ, Summable φ ∧ (∀ u, 0 < φ u) ∧ ∀ (c d : K) (u : Γ), φ ((c : Γ) * u * (d : Γ)) = φ u := by
  let _ : Fintype K := Fintype.ofFinite K
  obtain ⟨⟨j, hj⟩⟩ := (inferInstance : Countable Γ)
  have hf : Summable fun u : Γ => (1 / 2 : ℝ) ^ j u := summable_geometric_two.comp_injective hj
  refine ⟨fun u => ∑ a : K, ∑ b : K, (1 / 2 : ℝ) ^ j ((a : Γ) * u * (b : Γ)), ?_, ?_, ?_⟩
  · refine summable_sum fun a _ => summable_sum fun b _ => ?_
    exact hf.comp_injective (i := fun u : Γ => (a : Γ) * u * (b : Γ)) fun u v h =>
      mul_left_cancel (mul_right_cancel h)
  · intro u
    exact Finset.sum_pos (fun a _ => Finset.sum_pos (fun b _ => by positivity) Finset.univ_nonempty)
      Finset.univ_nonempty
  · intro c d u
    calc ∑ a : K, ∑ b : K, (1 / 2 : ℝ) ^ j ((a : Γ) * ((c : Γ) * u * (d : Γ)) * (b : Γ))
        = ∑ a : K, ∑ b : K, (1 / 2 : ℝ) ^ j (((a * c : K) : Γ) * u * ((d * b : K) : Γ)) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have h : (a : Γ) * ((c : Γ) * u * (d : Γ)) * (b : Γ) = ((a * c : K) : Γ) * u * ((d * b : K) : Γ) := by
            simp only [Subgroup.coe_mul, mul_assoc]
          rw [h]
      _ = ∑ a : K, ∑ b : K, (1 / 2 : ℝ) ^ j (((a * c : K) : Γ) * u * (b : Γ)) :=
          Finset.sum_congr rfl fun a _ => Fintype.sum_equiv (Equiv.mulLeft d) _ _ fun _ => rfl
      _ = ∑ a : K, ∑ b : K, (1 / 2 : ℝ) ^ j ((a : Γ) * u * (b : Γ)) :=
          Fintype.sum_equiv (Equiv.mulRight c) _ _ fun _ => rfl

/-- **Site fields with a finite stabiliser make whole-number links summable.** Let the links `l`, from site `s l` to
site `t l` of a finite graph, take values in a countable group `Γ`, and let each site carry a point of `Γ / K` for a
finite subgroup `K`, written as an element `x v` of `Γ` that matters only up to right multiplication by `K`. There is a
weight that is positive on every configuration, invariant under gauge transformations at every site, dependent on `x v`
only through its class in `Γ / K`, and summable over the links for every choice of site fields. The proof takes a
product of one factor `φ (x(s l)⁻¹ U_l x(t l))` for each link; the statement does not record this, that of
`exists_local_ruler_weight` does. On the links alone there is no such weight for `Γ = SU(2, ℤ[ω, 1/2])`: with the links
of a maximal tree fixed, a summable gauge-invariant weight sees only `±1` (`eisenstein_weak_gauge_weight`). -/
theorem exists_ruler_weight {Γ ι V : Type*} [Group Γ] [Countable Γ] [Finite ι] (K : Subgroup Γ) [Finite K]
    (s t : ι → V) :
    ∃ W : (ι → Γ) → (V → Γ) → ℝ, (∀ U x, 0 < W U x) ∧ (∀ x, Summable fun U => W U x) ∧
      (∀ (g : V → Γ) U x, W (fun l => g (s l) * U l * (g (t l))⁻¹) (fun v => g v * x v) = W U x) ∧
      ∀ (k : V → K) U x, W U (fun v => x v * (k v : Γ)) = W U x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨φ, hφ, h0, hK⟩ := exists_biinvariant_weight K
  refine ⟨fun U x => ∏ l, φ ((x (s l))⁻¹ * U l * x (t l)), fun U x => Finset.prod_pos fun l _ => h0 _,
    fun x => ?_, fun g U x => ?_, fun k U x => ?_⟩
  · refine summable_prod_links (φ := fun l u => φ ((x (s l))⁻¹ * u * x (t l))) (fun l u => (h0 _).le) fun l => ?_
    exact hφ.comp_injective (i := fun u : Γ => (x (s l))⁻¹ * u * x (t l)) fun u v h =>
      mul_left_cancel (mul_right_cancel h)
  · refine Finset.prod_congr rfl fun l _ => ?_
    have h : (g (s l) * x (s l))⁻¹ * (g (s l) * U l * (g (t l))⁻¹) * (g (t l) * x (t l)) =
        (x (s l))⁻¹ * U l * x (t l) := by
      group
    exact congrArg φ h
  · refine Finset.prod_congr rfl fun l _ => ?_
    have h : (x (s l) * (k (s l) : Γ))⁻¹ * U l * (x (t l) * (k (t l) : Γ)) =
        (((k (s l))⁻¹ : K) : Γ) * ((x (s l))⁻¹ * U l * x (t l)) * (k (t l) : Γ) := by
      rw [Subgroup.coe_inv]
      group
    exact (congrArg φ h).trans (hK _ _ _)

/-- **`∑ (1 + |a|)⁻²` over the integers converges.** -/
theorem summable_int_one_add_abs_sq_inv : Summable fun a : ℤ => ((1 + |(a : ℝ)|) ^ 2)⁻¹ := by
  have h : Summable fun n : ℕ => ((1 + (n : ℝ)) ^ 2)⁻¹ := by
    have h1 := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine h1.congr fun n => ?_
    show 1 / ((n + 1 : ℕ) : ℝ) ^ 2 = ((1 + (n : ℝ)) ^ 2)⁻¹
    rw [one_div, Nat.cast_add, Nat.cast_one, add_comm (n : ℝ) 1]
  refine Summable.of_nat_of_neg ?_ ?_
  · refine h.congr fun n => ?_
    simp only [Int.cast_natCast, Nat.abs_cast]
  · refine h.congr fun n => ?_
    simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]

/-- **Denominators make links summable.** Let links be told apart by finitely many integers `c u i`, each at most `C`
times a positive integer `n u` in size. Then `n u ^ (-2m)`, with `m` the number of integers, is summable: it is at most
a constant times `∏ (1 + |c u i|)⁻²`. -/
theorem summable_den_pow {Γ ι : Type*} [Fintype ι] {c : Γ → ι → ℤ} (hc : Function.Injective c) {n : Γ → ℕ}
    (hn : ∀ u, 0 < n u) {C : ℝ} (hcn : ∀ u i, |(c u i : ℝ)| ≤ C * n u) :
    Summable fun u => (((n u : ℝ) ^ 2)⁻¹) ^ Fintype.card ι := by
  have hprod : Summable fun a : ι → ℤ => ∏ i, ((1 + |(a i : ℝ)|) ^ 2)⁻¹ :=
    summable_prod_links (φ := fun (_ : ι) (a : ℤ) => ((1 + |(a : ℝ)|) ^ 2)⁻¹)
      (fun _ _ => inv_nonneg.mpr (sq_nonneg _)) fun _ => summable_int_one_add_abs_sq_inv
  have hcomp := (hprod.comp_injective hc).mul_left (((1 + C) ^ 2) ^ Fintype.card ι)
  refine Summable.of_nonneg_of_le (fun u => by positivity) (fun u => ?_) hcomp
  have h1 : (1 : ℝ) ≤ n u := by exact_mod_cast hn u
  have hi : ∀ i, ((n u : ℝ) ^ 2)⁻¹ ≤ (1 + C) ^ 2 * ((1 + |(c u i : ℝ)|) ^ 2)⁻¹ := fun i => by
    have h2 : 1 + |(c u i : ℝ)| ≤ (1 + C) * n u := by nlinarith [hcn u i]
    have h3 : (1 + |(c u i : ℝ)|) ^ 2 ≤ ((1 + C) * n u) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    have hp : (0 : ℝ) < (n u : ℝ) ^ 2 := pow_pos (by linarith) 2
    have hq : (0 : ℝ) < (1 + |(c u i : ℝ)|) ^ 2 := by positivity
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hp hq, one_mul, ← mul_pow]
    exact h3
  calc (((n u : ℝ) ^ 2)⁻¹) ^ Fintype.card ι = ∏ _i : ι, ((n u : ℝ) ^ 2)⁻¹ := by
        rw [Finset.prod_const, Finset.card_univ]
    _ ≤ ∏ i, (1 + C) ^ 2 * ((1 + |(c u i : ℝ)|) ^ 2)⁻¹ :=
        Finset.prod_le_prod₀ (fun _ _ => inv_nonneg.mpr (sq_nonneg _)) fun i _ => hi i
    _ = ((1 + C) ^ 2) ^ Fintype.card ι * ∏ i, ((1 + |(c u i : ℝ)|) ^ 2)⁻¹ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-! ### Site fields with a finite stabiliser are forced -/

/-- **Rulers give a local weight whose total is finite when each gauge class is counted once.** The setting is that of
`exists_ruler_weight`: links `U l` from site `s l` to site `t l` with values in a countable group `Γ`, and a site
field with values in `Γ / K` for a finite subgroup `K`, written as `x v ∈ Γ` up to right multiplication by `K`. Let
`cls` be a labelling of the configurations by gauge classes: every label is taken, gauge-equivalent configurations
have the same label, and only configurations equivalent up to `K` do. There is a positive function `φ` of one link,
invariant under `K` on both sides, for which the product over the links of `φ (x(s l)⁻¹ U_l x(t l))` is a summable
function of the gauge class: every class has a configuration with `x = 1`, and different classes have different ones.
Multiplying by bounded gauge-invariant factors, such as plaquette weights, keeps it summable. -/
theorem exists_local_ruler_weight {Γ ι V Q : Type*} [Group Γ] [Countable Γ] [Fintype ι] (K : Subgroup Γ) [Finite K]
    (s t : ι → V) {cls : (ι → Γ) → (V → Γ) → Q} (hsurj : ∀ q, ∃ U x, cls U x = q)
    (hcls : ∀ (g : V → Γ) (U : ι → Γ) (x : V → Γ),
      cls (fun l => g (s l) * U l * (g (t l))⁻¹) (fun v => g v * x v) = cls U x)
    (hcls' : ∀ {U U' : ι → Γ} {x x' : V → Γ}, cls U x = cls U' x' →
      ∃ (g : V → Γ) (k : V → K), (∀ l, g (s l) * U l * (g (t l))⁻¹ = U' l) ∧ ∀ v, g v * x v * (k v : Γ) = x' v) :
    ∃ φ : Γ → ℝ, (∀ u, 0 < φ u) ∧ (∀ (c d : K) (u : Γ), φ ((c : Γ) * u * (d : Γ)) = φ u) ∧
      ∃ f : Q → ℝ, Summable f ∧ ∀ (U : ι → Γ) (x : V → Γ), f (cls U x) = ∏ l, φ ((x (s l))⁻¹ * U l * x (t l)) := by
  obtain ⟨φ, hφ, h0, hK⟩ := exists_biinvariant_weight K
  have hrep : ∀ q, ∃ U : ι → Γ, cls U (fun _ => 1) = q := by
    intro q
    obtain ⟨U, x, rfl⟩ := hsurj q
    refine ⟨fun l => (x (s l))⁻¹ * U l * ((x (t l))⁻¹)⁻¹, ?_⟩
    rw [← hcls (fun v => (x v)⁻¹) U x]
    exact congrArg (cls _) (funext fun v => (inv_mul_cancel (x v)).symm)
  choose U₀ hU₀ using hrep
  have hinj : Function.Injective U₀ := fun p q h => by rw [← hU₀ p, ← hU₀ q, h]
  refine ⟨φ, h0, hK, fun q => ∏ l, φ (U₀ q l), ?_, fun U x => ?_⟩
  · exact (summable_prod_links (φ := fun (_ : ι) (u : Γ) => φ u) (fun _ u => (h0 u).le) fun _ => hφ).comp_injective hinj
  · obtain ⟨g, k, hg, hk⟩ := hcls' (hU₀ (cls U x))
    refine Finset.prod_congr rfl fun l _ => ?_
    have h : (x (s l))⁻¹ * U l * x (t l) = (((k (s l))⁻¹ : K) : Γ) * U₀ (cls U x) l * (k (t l) : Γ) := by
      rw [← hk (s l), ← hk (t l), ← hg l, Subgroup.coe_inv]
      group
    rw [h, hK]

/-- **Finitely many conjugates of finitely many elements: finite up to their common centraliser.** If conjugation by
the elements of a subgroup `H` takes each of finitely many elements `w i` to only finitely many elements, then `H` is
covered by finitely many translates `t C`, `t ∈ H`, of the part `C` of `H` that commutes with every `w i`. -/
theorem finite_mod_centraliser {Γ ι : Type*} [Group Γ] [Finite ι] (H : Subgroup Γ) (w : ι → Γ)
    (hfin : ∀ i, (Set.range fun h : H => (h : Γ) * w i * (h : Γ)⁻¹).Finite) :
    ∃ T : Set Γ, T.Finite ∧ T ⊆ (H : Set Γ) ∧ ∀ h ∈ H, ∃ t ∈ T, ∀ i, t⁻¹ * h * w i = w i * (t⁻¹ * h) := by
  have key : ∀ t h w : Γ, t * w * t⁻¹ = h * w * h⁻¹ → t⁻¹ * h * w = w * (t⁻¹ * h) := by
    intro t h w e
    calc t⁻¹ * h * w = t⁻¹ * (h * w * h⁻¹) * h := by group
      _ = t⁻¹ * (t * w * t⁻¹) * h := by rw [e]
      _ = w * (t⁻¹ * h) := by group
  have hR : (Set.range fun (h : H) (i : ι) => (h : Γ) * w i * (h : Γ)⁻¹).Finite := by
    refine (Set.Finite.pi hfin).subset ?_
    rintro _ ⟨h, rfl⟩
    exact Set.mem_univ_pi.mpr fun i => ⟨h, rfl⟩
  have hc : ∀ y ∈ Set.range (fun (h : H) (i : ι) => (h : Γ) * w i * (h : Γ)⁻¹),
      ∃ t : Γ, t ∈ H ∧ ∀ i, t * w i * t⁻¹ = y i := by
    rintro _ ⟨h, rfl⟩
    exact ⟨h, h.2, fun _ => rfl⟩
  choose! t ht hty using hc
  refine ⟨t '' Set.range (fun (h : H) (i : ι) => (h : Γ) * w i * (h : Γ)⁻¹), hR.image t, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ht y hy
  · intro h hh
    have hy : (fun i => h * w i * h⁻¹) ∈ Set.range (fun (h : H) (i : ι) => (h : Γ) * w i * (h : Γ)⁻¹) :=
      ⟨⟨h, hh⟩, rfl⟩
    exact ⟨_, Set.mem_image_of_mem t hy, fun i => key _ h (w i) (hty _ hy i)⟩

/-- **Finitely many conjugates of six matrices: finite up to the centre.** Let a group act through a `U(2)` part `ρ₂`
and a `U(3)` part `ρ₃`, let `w 0` and `w 1` be elements whose `U(2)` parts are `eisHalfA ω` and `eisHalfB ω`, and let
`w 2, …, w 5` be elements whose `U(3)` parts are `blkUp` and `blkDown` of these, as in `eisenstein_sm_fc_central`. If a
subgroup `H` takes each of the six to finitely many elements by conjugation, then `H` is covered by finitely many
translates of its elements that act by multiples of `1` in both parts: what commutes with the six is scalar in both
(`scalar_of_commute_two`, `scalar_of_commute_blocks`). -/
theorem eisenstein_stabiliser_finite {F G : Type*} [Field F] [CharZero F] [Group G] {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (ρ₂ : G →* Matrix (Fin 2) (Fin 2) F) (ρ₃ : G →* Matrix (Fin 3) (Fin 3) F) {w : Fin 6 → G}
    (h0 : ρ₂ (w 0) = eisHalfA ω) (h1 : ρ₂ (w 1) = eisHalfB ω) (h2 : ρ₃ (w 2) = blkUp (eisHalfA ω))
    (h3 : ρ₃ (w 3) = blkUp (eisHalfB ω)) (h4 : ρ₃ (w 4) = blkDown (eisHalfA ω))
    (h5 : ρ₃ (w 5) = blkDown (eisHalfB ω)) (H : Subgroup G)
    (hfin : ∀ i, (Set.range fun h : H => (h : G) * w i * (h : G)⁻¹).Finite) :
    ∃ T : Set G, T.Finite ∧ T ⊆ (H : Set G) ∧ ∀ h ∈ H, ∃ t ∈ T,
      (∃ z : F, ρ₂ (t⁻¹ * h) = z • (1 : Matrix (Fin 2) (Fin 2) F)) ∧
        ∃ z : F, ρ₃ (t⁻¹ * h) = z • (1 : Matrix (Fin 3) (Fin 3) F) := by
  obtain ⟨T, hT, hTH, hcov⟩ := finite_mod_centraliser H w hfin
  refine ⟨T, hT, hTH, fun h hh => ?_⟩
  obtain ⟨t, ht, hcomm⟩ := hcov h hh
  have c2 : ∀ i, ρ₂ (t⁻¹ * h) * ρ₂ (w i) = ρ₂ (w i) * ρ₂ (t⁻¹ * h) := fun i => by
    rw [← map_mul ρ₂, ← map_mul ρ₂, hcomm i]
  have c3 : ∀ i, ρ₃ (w i) ^ (0 + 1) * ρ₃ (t⁻¹ * h) = ρ₃ (t⁻¹ * h) * ρ₃ (w i) ^ (0 + 1) := fun i => by
    rw [zero_add, pow_one, ← map_mul ρ₃, ← map_mul ρ₃, hcomm i]
  have e0 := c2 0
  have e1 := c2 1
  have e2 := c3 2
  have e3 := c3 3
  have e4 := c3 4
  have e5 := c3 5
  rw [h0] at e0
  rw [h1] at e1
  rw [h2] at e2
  rw [h3] at e3
  rw [h4] at e4
  rw [h5] at e5
  exact ⟨t, ht, scalar_of_commute_two (eisHalf_mul_ne hω) e0 e1,
    scalar_of_commute_blocks (eisHalf_mul_ne hω) (eisHalfA_pow hω) (eisHalfB_pow hω) e2 e3 e4 e5⟩

/-- **The site field that frees the whole-number links has a stabiliser that is finite up to the centre.** Take the
setting of `gauge_class_sum_diverges`: two loops at one site with values in a group whose elements sit in a compact
metric space with distances that conjugation preserves, a site field with values in any set on which the group acts
(it may collect the values of several fields near the loops), a weight that is a product of one gauge-invariant factor
for each loop, and each gauge class counted once. Let the group contain six elements as in
`eisenstein_stabiliser_finite`, as `S(U(2) × U(3))` with entries in `ℤ[ω, 1/2]` does, and let neither factor vanish on
them for the site field `s`. If the total is finite, the gauge transformations that fix `s` are finitely many up to
elements that act by multiples of `1` in the weak and in the colour part. No density statement is used. -/
theorem eisenstein_site_field_finite {F G S X Q : Type*} [Field F] [CharZero F] [Group G] [MulAction G S]
    [MetricSpace X] [CompactSpace X] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (ρ₂ : G →* Matrix (Fin 2) (Fin 2) F)
    (ρ₃ : G →* Matrix (Fin 3) (Fin 3) F) {w : Fin 6 → G} (h0 : ρ₂ (w 0) = eisHalfA ω) (h1 : ρ₂ (w 1) = eisHalfB ω)
    (h2 : ρ₃ (w 2) = blkUp (eisHalfA ω)) (h3 : ρ₃ (w 3) = blkUp (eisHalfB ω)) (h4 : ρ₃ (w 4) = blkDown (eisHalfA ω))
    (h5 : ρ₃ (w 5) = blkDown (eisHalfB ω)) {e : G → X} (he : Function.Injective e)
    (hiso : ∀ g a b : G, dist (e (g * a * g⁻¹)) (e (g * b * g⁻¹)) = dist (e a) (e b))
    {φ ψ : G → S → ℝ} (hφ : ∀ (g a : G) (s : S), φ (g * a * g⁻¹) (g • s) = φ a s)
    (hψ : ∀ (g a : G) (s : S), ψ (g * a * g⁻¹) (g • s) = ψ a s) {s : S} (hφw : ∀ i, φ (w i) s ≠ 0)
    (hψw : ∀ i, ψ (w i) s ≠ 0) {cls : G → G → S → Q}
    (hcls : ∀ {a b a' b' : G} {r r' : S}, cls a b r = cls a' b' r' →
      ∃ g : G, g * a * g⁻¹ = a' ∧ g * b * g⁻¹ = b' ∧ g • r = r')
    {f : Q → ℝ} (hf : ∀ (a b : G) (r : S), f (cls a b r) = φ a r * ψ b r) (hsum : Summable f) :
    ∃ T : Set G, T.Finite ∧ (∀ t ∈ T, t • s = s) ∧ ∀ g : G, g • s = s → ∃ t ∈ T,
      (∃ z : F, ρ₂ (t⁻¹ * g) = z • (1 : Matrix (Fin 2) (Fin 2) F)) ∧
        ∃ z : F, ρ₃ (t⁻¹ * g) = z • (1 : Matrix (Fin 3) (Fin 3) F) := by
  have hfin : ∀ i, (Set.range fun h : MulAction.stabilizer G s => (h : G) * w i * (h : G)⁻¹).Finite := by
    intro i
    by_contra hinf
    refine gauge_class_sum_diverges he hiso hφ hψ (hφw i) (hψw i)
      (O := Set.range fun h : MulAction.stabilizer G s => (h : G) * w i * (h : G)⁻¹) hinf ?_ hcls hf hsum
    rintro _ ⟨h, rfl⟩
    exact ⟨h, MulAction.mem_stabilizer_iff.mp h.2, rfl⟩
  obtain ⟨T, hT, hTH, hcov⟩ := eisenstein_stabiliser_finite hω ρ₂ ρ₃ h0 h1 h2 h3 h4 h5 (MulAction.stabilizer G s) hfin
  exact ⟨T, hT, fun t ht => MulAction.mem_stabilizer_iff.mp (SetLike.mem_coe.mp (hTH ht)),
    fun g hg => hcov g (MulAction.mem_stabilizer_iff.mpr hg)⟩

/-- **On a periodic lattice the stabiliser has to be finite outright.** Give every site of a periodic lattice the same
value of a site field, with stabiliser `H`, and set every link to `1` except those that cross one cut around the
lattice, which are all `h ∈ H`. No plaquette and no factor of one link and its two site fields can tell this from the
configuration with `h = 1`, so all these configurations have the same weight `c`, and two of them are gauge equivalent
only if their `h` are conjugate. If the group sits in a compact metric space whose distances multiplication on either
side preserves, and `H` is infinite, then the distance from `h` to `1` takes infinitely many values
(`infinite_dist_of_compact`) and depends only on the class of `h`, so the sum over gauge classes diverges, the centre
included, unless `c = 0`. The lattice is not part of the statement: the equal weights (`hf`) and the conjugacy (`hcls`)
are hypotheses. -/
theorem holonomy_sum_diverges {Γ X Q : Type*} [Group Γ] [MetricSpace X] [CompactSpace X] {e : Γ → X}
    (he : Function.Injective e) (hl : ∀ g a b : Γ, dist (e (g * a)) (e (g * b)) = dist (e a) (e b))
    (hr : ∀ g a b : Γ, dist (e (a * g)) (e (b * g)) = dist (e a) (e b)) {H : Subgroup Γ} (hH : (H : Set Γ).Infinite)
    {cls : Γ → Q} (hcls : ∀ {a b : Γ}, cls a = cls b → ∃ g : Γ, g * a * g⁻¹ = b) {f : Q → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hf : ∀ h ∈ H, f (cls h) = c) : ¬ Summable f := by
  intro hsum
  have hconj : ∀ g a : Γ, dist (e (g * a * g⁻¹)) (e 1) = dist (e a) (e 1) := fun g a => by
    calc dist (e (g * a * g⁻¹)) (e 1) = dist (e (g * a * g⁻¹)) (e (g * 1 * g⁻¹)) := by rw [mul_one, mul_inv_cancel]
      _ = dist (e (g * a)) (e (g * 1)) := hr g⁻¹ (g * a) (g * 1)
      _ = dist (e a) (e 1) := hl g a 1
  obtain ⟨D, hD, hpick⟩ : ∃ D : Set ℝ, D.Infinite ∧ ∀ r ∈ D, ∃ h ∈ H, dist (e h) (e 1) = r := by
    refine ⟨_, infinite_dist_of_compact he hH, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    refine ⟨b⁻¹ * a, H.mul_mem (H.inv_mem (SetLike.mem_coe.mp hb)) (SetLike.mem_coe.mp ha), ?_⟩
    calc dist (e (b⁻¹ * a)) (e 1) = dist (e (b⁻¹ * a)) (e (b⁻¹ * b)) := by rw [inv_mul_cancel]
      _ = dist (e a) (e b) := hl b⁻¹ a b
  choose! h hh hd using hpick
  have hinj : Set.InjOn (fun r => cls (h r)) D := by
    intro r hr₁ r' hr₂ hEq
    obtain ⟨g, hg⟩ := hcls hEq
    calc r = dist (e (h r)) (e 1) := (hd r hr₁).symm
      _ = dist (e (g * h r * g⁻¹)) (e 1) := (hconj g (h r)).symm
      _ = dist (e (h r')) (e 1) := by rw [hg]
      _ = r' := hd r' hr₂
  refine hc (summable_const_eq_zero hsum (s := (fun r => cls (h r)) '' D) ?_ ?_)
  · intro hfin
    exact hD (Set.Finite.of_finite_image hfin hinj)
  · rintro _ ⟨r, hr₁, rfl⟩
    exact hf _ (hh r hr₁)

/-- **A finite group of symmetries keeps a lattice.** If a group acts linearly on a module over a ring `R` and `H` is
a finite subgroup, every finitely generated `R`-submodule `L₀` lies in one that `H` preserves: the sum of the images
of `L₀` under `H`. -/
theorem exists_invariant_lattice {Γ R V : Type*} [Group Γ] [Ring R] [AddCommGroup V] [Module R V]
    (ρ : Γ →* Module.End R V) (H : Subgroup Γ) [Finite H] (L₀ : Submodule R V) (hL₀ : L₀.FG) :
    ∃ L : Submodule R V, L₀ ≤ L ∧ L.FG ∧ ∀ h ∈ H, L.map (ρ h) = L := by
  have hstep : ∀ h ∈ H, (⨆ k : H, L₀.map (ρ (k : Γ))).map (ρ h) ≤ ⨆ k : H, L₀.map (ρ (k : Γ)) := by
    intro h hh
    refine Submodule.map_le_iff_le_comap.mpr (iSup_le fun k => ?_)
    rintro _ ⟨y, hy, rfl⟩
    have e : ρ h (ρ (k : Γ) y) = ρ (h * (k : Γ)) y := by rw [map_mul ρ, Module.End.mul_apply]
    rw [Submodule.mem_comap, e]
    exact Submodule.mem_iSup_of_mem ((⟨h, hh⟩ : H) * k) ⟨y, hy, rfl⟩
  refine ⟨⨆ k : H, L₀.map (ρ (k : Γ)), ?_, Submodule.fg_iSup _ fun k => hL₀.map _,
    fun h hh => le_antisymm (hstep h hh) ?_⟩
  · intro x hx
    have e : ρ ((1 : H) : Γ) x = x := by simp
    exact Submodule.mem_iSup_of_mem (1 : H) ⟨x, hx, e⟩
  · intro x hx
    have e : ρ h (ρ h⁻¹ x) = x := by
      rw [← Module.End.mul_apply, ← map_mul ρ, mul_inv_cancel, map_one ρ, Module.End.one_apply]
    have hmem : ρ h⁻¹ x ∈ ⨆ k : H, L₀.map (ρ (k : Γ)) := hstep h⁻¹ (H.inv_mem hh) ⟨x, hx, rfl⟩
    exact ⟨ρ h⁻¹ x, hmem, e⟩

/-- **A site field with a finite stabiliser carries a ruler.** Let a group act on a set and linearly on a module over
`R`, and let `s` be a point with a finite stabiliser. Then every point of the orbit of `s` can be given a finitely
generated `R`-submodule, containing a given one at `s`, so that gauge transformations carry the submodule at a point
to the submodule at its image. With `R = ℤ[ω]`, the action of the whole-number group on `F² ⊕ F³`, `F = ℚ(ω)`, and a
lattice as the given submodule, this is a lattice at each site that moves with the site field. A site field that frees
the whole-number links has a stabiliser that is finite up to the centre (`eisenstein_site_field_finite`); if it is
finite, the site field carries such a lattice. Conversely, a site field with values in one orbit and a finite stabiliser
frees the links (`exists_local_ruler_weight`). -/
theorem exists_equivariant_lattice {Γ R V S : Type*} [Group Γ] [MulAction Γ S] [Ring R] [AddCommGroup V] [Module R V]
    (ρ : Γ →* Module.End R V) (s : S) [Finite (MulAction.stabilizer Γ s)] (L₀ : Submodule R V) (hL₀ : L₀.FG) :
    ∃ L : S → Submodule R V, L₀ ≤ L s ∧ (∀ g : Γ, (L (g • s)).FG) ∧
      ∀ g h : Γ, L (g • h • s) = (L (h • s)).map (ρ g) := by
  obtain ⟨L₁, hle, hfg, hinv⟩ := exists_invariant_lattice ρ (MulAction.stabilizer Γ s) L₀ hL₀
  obtain ⟨c, hc⟩ : ∃ c : S → Γ, ∀ g : Γ, c (g • s) • s = g • s := by
    have h : ∀ r : S, (∃ g : Γ, g • s = r) → ∃ g : Γ, g • s = r := fun _ h => h
    choose! c hc using h
    exact ⟨c, fun g => hc _ ⟨g, rfl⟩⟩
  have hL : ∀ g : Γ, L₁.map (ρ (c (g • s))) = L₁.map (ρ g) := by
    intro g
    have hstab : g⁻¹ * c (g • s) ∈ MulAction.stabilizer Γ s := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, hc g, inv_smul_smul]
    have e : ρ (c (g • s)) = ρ g * ρ (g⁻¹ * c (g • s)) := by rw [← map_mul ρ, mul_inv_cancel_left]
    rw [e, Module.End.mul_eq_comp, Submodule.map_comp, hinv _ hstab]
  refine ⟨fun r => L₁.map (ρ (c r)), ?_, fun g => ?_, fun g h => ?_⟩
  · have h1 := hL 1
    rw [one_smul, map_one ρ, Module.End.one_eq_id, Submodule.map_id] at h1
    show L₀ ≤ L₁.map (ρ (c s))
    rw [h1]
    exact hle
  · show (L₁.map (ρ (c (g • s)))).FG
    rw [hL g]
    exact hfg.map _
  · show L₁.map (ρ (c (g • h • s))) = (L₁.map (ρ (c (h • s)))).map (ρ g)
    rw [hL h, ← mul_smul, hL (g * h), map_mul ρ, Module.End.mul_eq_comp, Submodule.map_comp]

/-- **A point with finitely many images under a dense part of a connected group is fixed by the whole group**, if the
group acts continuously on a space whose points are closed. By continuity the whole orbit lies in the finite set, and
the elements that fix the point form a set that is open and closed and contains `1`. For a table on which the group acts
continuously: with links in a subgroup dense in a connected group, a summable invariant weight sees only tables that the
whole group fixes (`table_weight_support`). This is `central_of_conj_finite` for an arbitrary action. -/
theorem fixed_of_dense_finite_orbit {G X : Type*} [Group G] [TopologicalSpace G] [ConnectedSpace G]
    [TopologicalSpace X] [T1Space X] [MulAction G X] {S : Set G} (hS : Dense S) {x : X}
    (hcont : Continuous fun g : G => g • x) (hfin : ((fun g : G => g • x) '' S).Finite) (g : G) : g • x = x := by
  have hall : ∀ y : G, y • x ∈ (fun g : G => g • x) '' S := fun y =>
    hfin.isClosed.closure_subset (image_closure_subset_closure_image hcont ⟨y, hS y, rfl⟩)
  have hrest : ((fun g : G => g • x) '' S \ {x}).Finite := hfin.subset Set.sdiff_subset
  have hcl : IsClosed ((fun g : G => g • x) ⁻¹' {x}) := isClosed_singleton.preimage hcont
  have hop : IsOpen ((fun g : G => g • x) ⁻¹' {x}) := by
    have he : ((fun g : G => g • x) ⁻¹' {x})ᶜ = (fun g : G => g • x) ⁻¹' ((fun g : G => g • x) '' S \ {x}) :=
      Set.ext fun y => ⟨fun hy => ⟨hall y, hy⟩, fun hy => hy.2⟩
    rw [← isClosed_compl_iff, he]
    exact hrest.isClosed.preimage hcont
  have hclo : IsClopen ((fun g : G => g • x) ⁻¹' {x}) := by
    refine ⟨?_, ?_⟩ <;> assumption
  have hg : g ∈ (fun g : G => g • x) ⁻¹' {x} := Set.eq_univ_iff_forall.mp (hclo.eq_univ ⟨1, by simp⟩) g
  exact hg

/-! ### Rulers without compactness, and a ruler at the real place -/

/-- **A matrix whose products with all matrices have trace `0` is `0`.** -/
theorem eq_zero_of_trace_mul {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {X : Matrix n n K}
    (h : ∀ Y : Matrix n n K, (Y * X).trace = 0) : X = 0 := by
  ext i j
  have h1 : ∑ a, ∑ b, (if a = j ∧ b = i then (1 : K) else 0) * X b a = 0 :=
    h (Matrix.of fun a b => if a = j ∧ b = i then (1 : K) else 0)
  have h2 : ∀ a ≠ j, ∑ b, (if a = j ∧ b = i then (1 : K) else 0) * X b a = 0 := fun a ha =>
    Finset.sum_eq_zero fun b _ => by simp [ha]
  have h3 : ∀ b ≠ i, (if j = j ∧ b = i then (1 : K) else 0) * X b j = 0 := fun b hb => by simp [hb]
  rw [Fintype.sum_eq_single j h2, Fintype.sum_eq_single i h3] at h1
  simpa using h1

/-- **A matrix that commutes with all matrices is a multiple of `1`.** -/
theorem scalar_of_commute_all {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {A : Matrix n n K}
    (h : ∀ M : Matrix n n K, A * M = M * A) : ∃ z : K, A = z • (1 : Matrix n n K) := by
  have key : ∀ i k j : n, A i k = if i = k then A j j else 0 := by
    intro i k j
    have h1 : ∑ c, A i c * (if c = k ∧ j = j then (1 : K) else 0) =
        ∑ c, (if i = k ∧ c = j then (1 : K) else 0) * A c j :=
      congrFun (congrFun (h (Matrix.of fun a b => if a = k ∧ b = j then (1 : K) else 0)) i) j
    have h2 : ∀ c ≠ k, A i c * (if c = k ∧ j = j then (1 : K) else 0) = 0 := fun c hc => by simp [hc]
    have h3 : ∀ c ≠ j, (if i = k ∧ c = j then (1 : K) else 0) * A c j = 0 := fun c hc => by simp [hc]
    rw [Fintype.sum_eq_single k h2, Fintype.sum_eq_single j h3] at h1
    simpa using h1
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨0, Matrix.ext fun i => (hn.false i).elim⟩
  · obtain ⟨i₀⟩ := hn
    refine ⟨A i₀ i₀, Matrix.ext fun i k => ?_⟩
    rw [key i k i₀, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- **Finitely many traces leave finitely many conjugations.** Let `ρ` map a group to the `n × n` matrices over a field,
and let `A` and `B` be sets of elements whose images span all matrices. Let `H` be a subgroup such that, for each `u ∈
A` and `v ∈ B`, the trace of `ρ (u · h v h⁻¹)` takes only finitely many values as `h` runs over `H`. Then `H` is covered
by finitely many translates of its elements that act by multiples of `1`: traces against a basis determine the
conjugates of a basis, and these determine the conjugation. This is Burnside's argument (H. Bass, Pacific J. Math. 86
(1980), Lemma 1.2) applied to conjugation. -/
theorem finite_mod_scalars_of_finite_traces {K Γ n : Type*} [Field K] [Group Γ] [Fintype n] [DecidableEq n]
    (ρ : Γ →* Matrix n n K) {A B : Set Γ} (hA : Submodule.span K (ρ '' A) = ⊤) (hB : Submodule.span K (ρ '' B) = ⊤)
    (H : Subgroup Γ)
    (hfin : ∀ u ∈ A, ∀ v ∈ B, (Set.range fun h : H => (ρ (u * ((h : Γ) * v * (h : Γ)⁻¹))).trace).Finite) :
    ∃ T : Set Γ, T.Finite ∧ T ⊆ (H : Set Γ) ∧
      ∀ h ∈ H, ∃ t ∈ T, ∃ z : K, ρ (t⁻¹ * h) = z • (1 : Matrix n n K) := by
  obtain ⟨s, hs, hsA, hli⟩ := exists_linearIndependent K (ρ '' A)
  obtain ⟨r, hr, hrB, hli'⟩ := exists_linearIndependent K (ρ '' B)
  have : Finite s := hli.finite
  have : Finite r := hli'.finite
  choose a haA ha using fun i : s => hs i.2
  choose b hbB hb using fun j : r => hr j.2
  have key : ∀ t h : Γ,
      (∀ (i : s) (j : r), (ρ (a i * (t * b j * t⁻¹))).trace = (ρ (a i * (h * b j * h⁻¹))).trace) →
        ∃ z : K, ρ (t⁻¹ * h) = z • (1 : Matrix n n K) := by
    intro t h hth
    have h1 : ∀ j : r, ρ (t * b j * t⁻¹) = ρ (h * b j * h⁻¹) := by
      intro j
      refine sub_eq_zero.mp (eq_zero_of_trace_mul fun Y => ?_)
      have hY : Y ∈ Submodule.span K s := by
        rw [hsA, hA]
        exact Submodule.mem_top
      induction hY using Submodule.span_induction with
      | mem x hx =>
        have h2 := hth ⟨x, hx⟩ j
        rw [map_mul ρ (a ⟨x, hx⟩) (t * b j * t⁻¹), map_mul ρ (a ⟨x, hx⟩) (h * b j * h⁻¹), ha ⟨x, hx⟩] at h2
        rw [Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero]
        exact h2
      | zero => rw [Matrix.zero_mul, Matrix.trace_zero]
      | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.trace_add, hx, hy, add_zero]
      | smul c x _ hx => rw [Matrix.smul_mul, Matrix.trace_smul, hx, smul_zero]
    have h2 : ∀ j : r, ρ (t⁻¹ * h) * ρ (b j) = ρ (b j) * ρ (t⁻¹ * h) := by
      intro j
      calc ρ (t⁻¹ * h) * ρ (b j) = ρ t⁻¹ * ρ (h * b j * h⁻¹) * ρ h := by
            rw [← map_mul ρ, ← map_mul ρ, ← map_mul ρ, show t⁻¹ * h * b j = t⁻¹ * (h * b j * h⁻¹) * h by group]
        _ = ρ t⁻¹ * ρ (t * b j * t⁻¹) * ρ h := by rw [h1 j]
        _ = ρ (b j) * ρ (t⁻¹ * h) := by
            rw [← map_mul ρ, ← map_mul ρ, ← map_mul ρ, show t⁻¹ * (t * b j * t⁻¹) * h = b j * (t⁻¹ * h) by group]
    refine scalar_of_commute_all fun M => ?_
    have hM : M ∈ Submodule.span K r := by
      rw [hrB, hB]
      exact Submodule.mem_top
    induction hM using Submodule.span_induction with
    | mem x hx =>
      have h3 := h2 ⟨x, hx⟩
      rw [hb ⟨x, hx⟩] at h3
      exact h3
    | zero => rw [Matrix.mul_zero, Matrix.zero_mul]
    | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul, hx, hy]
    | smul c x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul, hx]
  obtain ⟨F, hF⟩ : ∃ F : Γ → s × r → K, ∀ h p, F h p = (ρ (a p.1 * (h * b p.2 * h⁻¹))).trace :=
    ⟨fun h p => (ρ (a p.1 * (h * b p.2 * h⁻¹))).trace, fun _ _ => rfl⟩
  have hFfin : (F '' (H : Set Γ)).Finite := by
    refine (Set.Finite.pi fun p : s × r => hfin (a p.1) (haA p.1) (b p.2) (hbB p.2)).subset ?_
    rintro _ ⟨h, hh, rfl⟩
    exact Set.mem_univ_pi.mpr fun p => ⟨⟨h, SetLike.mem_coe.mp hh⟩, (hF h p).symm⟩
  have hc : ∀ y ∈ F '' (H : Set Γ), ∃ t : Γ, t ∈ H ∧ F t = y := by
    rintro _ ⟨h, hh, rfl⟩
    exact ⟨h, SetLike.mem_coe.mp hh, rfl⟩
  choose! t ht hty using hc
  refine ⟨t '' (F '' (H : Set Γ)), hFfin.image t, ?_, fun h hh => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ht y hy
  · have hy : F h ∈ F '' (H : Set Γ) := Set.mem_image_of_mem F (SetLike.mem_coe.mpr hh)
    refine ⟨_, Set.mem_image_of_mem t hy, key _ h fun i j => ?_⟩
    exact (hF (t (F h)) (i, j)).symm.trans ((congrFun (hty _ hy) (i, j)).trans (hF h (i, j)))

/-- **Without compactness: a finite total forces a stabiliser that is finite up to multiples of `1`.** Two loops at one
site take values in a group that acts on `Kⁿ`, for any field `K`, and a site field takes values in any set on which
the group acts. The weight is a product of one factor for each loop, the second unchanged by gauge transformations,
and each gauge class is counted once. For each of the two factors, let the matrices of the loops on which it does not
vanish, at the site field `s`, span all `n × n` matrices, with coefficients in `K`; for positive factors this says that
the group acts irreducibly on `Kⁿ`, also after extending `K`. If the total is finite, the gauge transformations that fix
`s` are finitely many up to elements that act by multiples of `1`. Otherwise two loops `u` and `v` would give
configurations `(u, h v h⁻¹)` of equal weight whose products have infinitely many different traces, so lie in infinitely
many gauge classes. Nothing is asked of the real points of the group: this covers the rational points of `SL(2)` or of a
unitary group of any signature, as well as compact groups (`gauge_class_sum_diverges` asks for a compact metric space).
-/
theorem site_field_finite_of_span {K Γ S n Q : Type*} [Field K] [Group Γ] [MulAction Γ S] [Fintype n] [DecidableEq n]
    (ρ : Γ →* Matrix n n K) {φ ψ : Γ → S → ℝ} (hψ : ∀ (g a : Γ) (s : S), ψ (g * a * g⁻¹) (g • s) = ψ a s) {s : S}
    (hφs : Submodule.span K (ρ '' {a | φ a s ≠ 0}) = ⊤) (hψs : Submodule.span K (ρ '' {a | ψ a s ≠ 0}) = ⊤)
    {cls : Γ → Γ → S → Q} (hcls : ∀ {a b a' b' : Γ} {r r' : S}, cls a b r = cls a' b' r' →
      ∃ g : Γ, g * a * g⁻¹ = a' ∧ g * b * g⁻¹ = b' ∧ g • r = r')
    {f : Q → ℝ} (hf : ∀ (a b : Γ) (r : S), f (cls a b r) = φ a r * ψ b r) (hsum : Summable f) :
    ∃ T : Set Γ, T.Finite ∧ (∀ t ∈ T, t • s = s) ∧
      ∀ g : Γ, g • s = s → ∃ t ∈ T, ∃ z : K, ρ (t⁻¹ * g) = z • (1 : Matrix n n K) := by
  have hconj : ∀ g x : Γ, (ρ (g * x * g⁻¹)).trace = (ρ x).trace := fun g x => by
    rw [map_mul ρ, Matrix.trace_mul_comm, ← map_mul ρ, inv_mul_cancel_left]
  have hfin : ∀ u ∈ {a | φ a s ≠ 0}, ∀ v ∈ {a | ψ a s ≠ 0}, (Set.range fun h : MulAction.stabilizer Γ s =>
      (ρ (u * ((h : Γ) * v * (h : Γ)⁻¹))).trace).Finite := by
    intro u hu v hv
    by_contra hinf
    have hu' : φ u s ≠ 0 := hu
    have hv' : ψ v s ≠ 0 := hv
    obtain ⟨D, hD, hpick⟩ : ∃ D : Set K, D.Infinite ∧ ∀ y ∈ D, ∃ h : Γ, h • s = s ∧
        (ρ (u * (h * v * h⁻¹))).trace = y := by
      refine ⟨Set.range fun h : MulAction.stabilizer Γ s => (ρ (u * ((h : Γ) * v * (h : Γ)⁻¹))).trace, hinf, ?_⟩
      rintro _ ⟨h, rfl⟩
      exact ⟨h, MulAction.mem_stabilizer_iff.mp h.2, rfl⟩
    choose! h hh hd using hpick
    have hinj : Set.InjOn (fun y => cls u (h y * v * (h y)⁻¹) s) D := by
      intro y hy y' hy' hEq
      obtain ⟨g, hg₁, hg₂, -⟩ := hcls hEq
      calc y = (ρ (u * (h y * v * (h y)⁻¹))).trace := (hd y hy).symm
        _ = (ρ (g * (u * (h y * v * (h y)⁻¹)) * g⁻¹)).trace := (hconj g _).symm
        _ = (ρ (g * u * g⁻¹ * (g * (h y * v * (h y)⁻¹) * g⁻¹))).trace := by
            rw [show g * (u * (h y * v * (h y)⁻¹)) * g⁻¹ = g * u * g⁻¹ * (g * (h y * v * (h y)⁻¹) * g⁻¹) by group]
        _ = (ρ (u * (h y' * v * (h y')⁻¹))).trace := by rw [hg₁, hg₂]
        _ = y' := hd y' hy'
    refine mul_ne_zero hu' hv'
      (summable_const_eq_zero hsum (s := (fun y => cls u (h y * v * (h y)⁻¹) s) '' D) ?_ ?_)
    · intro hfin
      exact hD (Set.Finite.of_finite_image hfin hinj)
    · rintro _ ⟨y, hy, rfl⟩
      have h1 := hψ (h y) v s
      rw [hh y hy] at h1
      show f (cls u (h y * v * (h y)⁻¹) s) = φ u s * ψ v s
      rw [hf, h1]
  obtain ⟨T, hT, hTH, hcov⟩ := finite_mod_scalars_of_finite_traces ρ hφs hψs (MulAction.stabilizer Γ s) hfin
  exact ⟨T, hT, fun t ht => MulAction.mem_stabilizer_iff.mp (SetLike.mem_coe.mp (hTH ht)),
    fun g hg => hcov g (MulAction.mem_stabilizer_iff.mpr hg)⟩

open scoped ComplexOrder Matrix in
/-- **A group of symmetries that is finite up to phases keeps a positive form.** Let a group act on `ℂⁿ` through `ρ`,
and let `H` be a subgroup for which the matrices `ρ(h) ρ(h)ᴴ` are finitely many, as for a finite group, or one that is
finite up to multiples of `1` by numbers of absolute value `1`. Their sum is positive definite, and `H` preserves it
(averaging over the group): `h` permutes them. -/
theorem exists_invariant_posDef {Γ n : Type*} [Group Γ] [Fintype n] [DecidableEq n] (ρ : Γ →* Matrix n n ℂ)
    (H : Subgroup Γ) (hfin : (Set.range fun h : H => ρ (h : Γ) * (ρ (h : Γ))ᴴ).Finite) :
    ∃ P : Matrix n n ℂ, P.PosDef ∧ ∀ h ∈ H, ρ h * P * (ρ h)ᴴ = P := by
  obtain ⟨I, hI⟩ : ∃ I : Set (Matrix n n ℂ), I = Set.range fun h : H => ρ (h : Γ) * (ρ (h : Γ))ᴴ := ⟨_, rfl⟩
  rw [← hI] at hfin
  let _ : Fintype I := hfin.fintype
  have hk : ∀ X : I, ∃ k : Γ, ρ k * (ρ k)ᴴ = (X : Matrix n n ℂ) := by
    rintro ⟨X, hX⟩
    rw [hI] at hX
    obtain ⟨k, rfl⟩ := hX
    exact ⟨k, rfl⟩
  choose k hk using hk
  have hmem : ∀ h ∈ H, ∀ X ∈ I, ρ h * X * (ρ h)ᴴ ∈ I := by
    intro h hh X hX
    rw [hI] at hX ⊢
    obtain ⟨l, rfl⟩ := hX
    refine ⟨⟨h, hh⟩ * l, ?_⟩
    show ρ (h * (l : Γ)) * (ρ (h * (l : Γ)))ᴴ = ρ h * (ρ (l : Γ) * (ρ (l : Γ))ᴴ) * (ρ h)ᴴ
    rw [map_mul ρ, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hcancel : ∀ (h : Γ) (X : Matrix n n ℂ), ρ h⁻¹ * (ρ h * X * (ρ h)ᴴ) * (ρ h⁻¹)ᴴ = X := by
    intro h X
    calc ρ h⁻¹ * (ρ h * X * (ρ h)ᴴ) * (ρ h⁻¹)ᴴ = ρ h⁻¹ * ρ h * X * ((ρ h)ᴴ * (ρ h⁻¹)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = X := by
          rw [← Matrix.conjTranspose_mul, ← map_mul ρ, inv_mul_cancel, map_one ρ, Matrix.conjTranspose_one,
            Matrix.one_mul, Matrix.mul_one]
  have hone : (1 : Matrix n n ℂ) ∈ I := by
    rw [hI]
    refine ⟨1, ?_⟩
    show ρ 1 * (ρ 1)ᴴ = 1
    rw [map_one ρ, Matrix.conjTranspose_one, Matrix.mul_one]
  obtain ⟨E, hE⟩ : ∃ E : Matrix n (I × n) ℂ, ∀ (i : n) (X : I) (j : n), E i (X, j) = ρ (k X) i j :=
    ⟨Matrix.of fun i p => ρ (k p.1) i p.2, fun _ _ _ => rfl⟩
  have hvec : ∀ (y : n → ℂ) (j : n), Matrix.vecMul y E (⟨1, hone⟩, j) = Matrix.vecMul y (ρ (k ⟨1, hone⟩)) j := by
    intro y j
    show ∑ i, y i * E i (⟨1, hone⟩, j) = ∑ i, y i * ρ (k ⟨1, hone⟩) i j
    exact Finset.sum_congr rfl fun i _ => by rw [hE]
  have hback : ∀ y : n → ℂ,
      Matrix.vecMul (Matrix.vecMul y (ρ (k ⟨1, hone⟩))) (ρ (k ⟨1, hone⟩)⁻¹) = y := by
    intro y
    rw [Matrix.vecMul_vecMul, ← map_mul ρ, mul_inv_cancel, map_one ρ, Matrix.vecMul_one]
  have hinj : Function.Injective E.vecMul := by
    intro y z hyz
    have h1 : Matrix.vecMul y (ρ (k ⟨1, hone⟩)) = Matrix.vecMul z (ρ (k ⟨1, hone⟩)) := by
      funext j
      rw [← hvec y j, ← hvec z j]
      exact congrFun hyz (⟨1, hone⟩, j)
    rw [← hback y, h1, hback z]
  have hsum : E * Eᴴ = ∑ X : I, (X : Matrix n n ℂ) := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [← hk X, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, hE, hE]
  refine ⟨E * Eᴴ, Matrix.PosDef.mul_conjTranspose_self E hinj, fun h hh => ?_⟩
  rw [hsum, Matrix.mul_sum, Matrix.sum_mul]
  let e : I ≃ I :=
    { toFun := fun X => ⟨ρ h * X * (ρ h)ᴴ, hmem h hh X X.2⟩
      invFun := fun X => ⟨ρ h⁻¹ * X * (ρ h⁻¹)ᴴ, hmem h⁻¹ (H.inv_mem hh) X X.2⟩
      left_inv := fun X => Subtype.ext (hcancel h X)
      right_inv := fun X => Subtype.ext (by
        have h1 := hcancel h⁻¹ (X : Matrix n n ℂ)
        rw [inv_inv] at h1
        exact h1) }
  exact Equiv.sum_comp e fun X : I => (X : Matrix n n ℂ)

open scoped ComplexOrder Matrix in
/-- **A positive form that moves with the site field.** Let a group act on a set and on `ℂⁿ`, and let the matrices
`ρ(h) ρ(h)ᴴ` be finitely many for the elements `h` that fix a point `s`. Then every point of the orbit of `s` can be
given a positive definite Hermitian form so that gauge transformations carry the form at a point to the form at its
image. This is the counterpart of `exists_equivariant_lattice`, with a positive form in place of a lattice. -/
theorem exists_equivariant_posDef {Γ S n : Type*} [Group Γ] [MulAction Γ S] [Fintype n] [DecidableEq n]
    (ρ : Γ →* Matrix n n ℂ) (s : S)
    (hfin : (Set.range fun h : MulAction.stabilizer Γ s => ρ (h : Γ) * (ρ (h : Γ))ᴴ).Finite) :
    ∃ P : S → Matrix n n ℂ, (∀ g : Γ, (P (g • s)).PosDef) ∧
      ∀ g h : Γ, P (g • h • s) = ρ g * P (h • s) * (ρ g)ᴴ := by
  obtain ⟨P₁, hpos, hinv⟩ := exists_invariant_posDef ρ (MulAction.stabilizer Γ s) hfin
  obtain ⟨c, hc⟩ : ∃ c : S → Γ, ∀ g : Γ, c (g • s) • s = g • s := by
    have h : ∀ r : S, (∃ g : Γ, g • s = r) → ∃ g : Γ, g • s = r := fun _ h => h
    choose! c hc using h
    exact ⟨c, fun g => hc _ ⟨g, rfl⟩⟩
  have hP : ∀ g : Γ, ρ (c (g • s)) * P₁ * (ρ (c (g • s)))ᴴ = ρ g * P₁ * (ρ g)ᴴ := by
    intro g
    have hstab : g⁻¹ * c (g • s) ∈ MulAction.stabilizer Γ s := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, hc g, inv_smul_smul]
    have e : ρ (c (g • s)) = ρ g * ρ (g⁻¹ * c (g • s)) := by rw [← map_mul ρ, mul_inv_cancel_left]
    calc ρ (c (g • s)) * P₁ * (ρ (c (g • s)))ᴴ
        = ρ g * (ρ (g⁻¹ * c (g • s)) * P₁ * (ρ (g⁻¹ * c (g • s)))ᴴ) * (ρ g)ᴴ := by
          rw [e, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = ρ g * P₁ * (ρ g)ᴴ := by rw [hinv _ hstab]
  refine ⟨fun r => ρ (c r) * P₁ * (ρ (c r))ᴴ, fun g => ?_, fun g h => ?_⟩
  · have hone : ρ (c (g • s)) * ρ (c (g • s))⁻¹ = 1 := by rw [← map_mul ρ, mul_inv_cancel, map_one ρ]
    exact hpos.mul_mul_conjTranspose_same (B := ρ (c (g • s))) fun x y hxy => by
      simpa [Matrix.vecMul_vecMul, hone] using congrArg (fun v => Matrix.vecMul v (ρ (c (g • s))⁻¹)) hxy
  · show ρ (c (g • h • s)) * P₁ * (ρ (c (g • h • s)))ᴴ = ρ g * (ρ (c (h • s)) * P₁ * (ρ (c (h • s)))ᴴ) * (ρ g)ᴴ
    rw [hP h, ← mul_smul, hP (g * h), map_mul ρ, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

open scoped ComplexOrder Matrix in
/-- **A finite total forces a ruler at the real place too.** Let the group act on `ℂⁿ` by matrices that preserve some
nonzero form `J`, Hermitian or not and of any signature, and take a weight as in `site_field_finite_of_span`: for each
of its two factors, the matrices of the loops on which it does not vanish, at the site field `s`, span all matrices,
with coefficients in `ℂ`. If the total is finite, every point of the orbit of `s` can be given a positive definite
Hermitian form that moves with it under gauge transformations: the multiples of `1` that preserve `J` have absolute
value `1`, so the elements that fix `s` give finitely many matrices `ρ(h) ρ(h)ᴴ`. When all the matrices are unitary the
identity matrix is such a form at every point, and this says nothing new; for an indefinite `J` it says that the site
field carries a choice of positive form at each site, and the matrices that preserve both `J` and that form make up a
compact group. -/
theorem exists_real_ruler {Γ S n Q : Type*} [Group Γ] [MulAction Γ S] [Fintype n] [DecidableEq n]
    (ρ : Γ →* Matrix n n ℂ) {J : Matrix n n ℂ} (hJ : J ≠ 0) (hρJ : ∀ g, ρ g * J * (ρ g)ᴴ = J)
    {φ ψ : Γ → S → ℝ} (hψ : ∀ (g a : Γ) (s : S), ψ (g * a * g⁻¹) (g • s) = ψ a s) {s : S}
    (hφs : Submodule.span ℂ (ρ '' {a | φ a s ≠ 0}) = ⊤) (hψs : Submodule.span ℂ (ρ '' {a | ψ a s ≠ 0}) = ⊤)
    {cls : Γ → Γ → S → Q} (hcls : ∀ {a b a' b' : Γ} {r r' : S}, cls a b r = cls a' b' r' →
      ∃ g : Γ, g * a * g⁻¹ = a' ∧ g * b * g⁻¹ = b' ∧ g • r = r')
    {f : Q → ℝ} (hf : ∀ (a b : Γ) (r : S), f (cls a b r) = φ a r * ψ b r) (hsum : Summable f) :
    ∃ P : S → Matrix n n ℂ, (∀ g : Γ, (P (g • s)).PosDef) ∧
      ∀ g h : Γ, P (g • h • s) = ρ g * P (h • s) * (ρ g)ᴴ := by
  obtain ⟨T, hT, -, hcov⟩ := site_field_finite_of_span ρ hψ hφs hψs hcls hf hsum
  refine exists_equivariant_posDef ρ s ((hT.image fun t => ρ t * (ρ t)ᴴ).subset ?_)
  rintro _ ⟨g, rfl⟩
  obtain ⟨t, ht, z, hz⟩ := hcov g (MulAction.mem_stabilizer_iff.mp g.2)
  have hzz : z * star z = 1 := by
    have h1 := hρJ (t⁻¹ * (g : Γ))
    rw [hz, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul] at h1
    have h2 : (star z * z - 1) • J = 0 := by rw [sub_smul, one_smul, h1, sub_self]
    linear_combination (smul_eq_zero.mp h2).resolve_right hJ
  have h1 : ρ (g : Γ) = z • ρ t := by
    calc ρ (g : Γ) = ρ t * ρ (t⁻¹ * (g : Γ)) := by rw [← map_mul ρ, mul_inv_cancel_left]
      _ = z • ρ t := by rw [hz, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨t, ht, ?_⟩
  show ρ t * (ρ t)ᴴ = ρ (g : Γ) * (ρ (g : Γ))ᴴ
  rw [h1, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hzz, one_smul]

/-- **A ruler hides the larger group.** Let a group `G` act on configurations `X` and, transitively, on site fields `S`,
and let `s₀` be a site field. Every function of the configurations alone that the stabiliser of `s₀` leaves unchanged is
the value at `s₀` of exactly one function of configurations and site fields that `G` leaves unchanged. So the laws
allowed by the symmetry that is left at `s₀`, and the laws allowed by the whole group together with a site field, are
the same laws: a law that uses the site field freely says nothing about the larger group. This is the usual relation
between a nonlinearly realised group and its stabiliser (for the electroweak group, C. P. Burgess and D. London,
arXiv:hep-ph/9203215). -/
theorem ruler_invisible {G X S Y : Type*} [Group G] [MulAction G X] [MulAction G S] [MulAction.IsPretransitive G S]
    (s₀ : S) {f : X → Y} (hf : ∀ k ∈ MulAction.stabilizer G s₀, ∀ x, f (k • x) = f x) :
    ∃! F : X → S → Y, (∀ (g : G) (x : X) (s : S), F (g • x) (g • s) = F x s) ∧ ∀ x, F x s₀ = f x := by
  choose c hc using fun s : S => MulAction.exists_smul_eq G s₀ s
  have key : ∀ (g h : G) (x : X), g • s₀ = h • s₀ → f (g⁻¹ • x) = f (h⁻¹ • x) := by
    intro g h x hgh
    have hk : g⁻¹ * h ∈ MulAction.stabilizer G s₀ := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, ← hgh, inv_smul_smul]
    rw [← hf _ hk (h⁻¹ • x), smul_smul, mul_inv_cancel_right]
  refine ⟨fun x s => f ((c s)⁻¹ • x), ⟨fun g x s => ?_, fun x => ?_⟩, fun F hF => ?_⟩
  · show f ((c (g • s))⁻¹ • g • x) = f ((c s)⁻¹ • x)
    have h1 : c (g • s) • s₀ = (g * c s) • s₀ := by rw [hc, mul_smul, hc]
    rw [key _ _ _ h1, mul_inv_rev, smul_smul, inv_mul_cancel_right]
  · show f ((c s₀)⁻¹ • x) = f x
    have h1 : c s₀ • s₀ = (1 : G) • s₀ := by rw [hc, one_smul]
    rw [key _ _ _ h1, inv_one, one_smul]
  · funext x s
    show F x s = f ((c s)⁻¹ • x)
    rw [← hF.2, ← hF.1 (c s) ((c s)⁻¹ • x) s₀, smul_inv_smul, hc]

/-- **On a lattice, a ruler at every site hides the larger gauge group.** The link `e` runs from the site `src e` to the
site `tgt e` and has a value `u e` in a group `G`. The site `v` carries a site field, its ruler: a point `s v` of a set
`S` on which `G` acts transitively. A gauge transformation `g` is one element of `G` for each site; it takes `u e` to
`g (tgt e) * u e * (g (src e))⁻¹` and `s v` to `g v • s v`. Let `s₀` be one ruler. Every function of the links alone
that the gauge transformations with values in the stabiliser of `s₀` leave unchanged is the value, with `s₀` at every
site, of exactly one function of links and rulers that all gauge transformations leave unchanged. The converse is
immediate and is not part of the statement: a function of links and rulers that all gauge transformations leave
unchanged has, with `s₀` at every site, a value that the gauge transformations with values in the stabiliser of `s₀`
leave unchanged. So the weights that a lattice gauge theory of `G` may have when they use the rulers freely are, in
other words, the weights of the links alone that are gauge invariant for the stabiliser of one ruler. The links still
take values in `G`. This is the case of `ruler_invisible` in which the group is the group of all gauge transformations.
It does not say which of these functions is a law of nature. -/
theorem gauge_ruler_invisible {G S V E Y : Type*} [Group G] [MulAction G S] [MulAction.IsPretransitive G S]
    (src tgt : E → V) (s₀ : S) {f : (E → G) → Y}
    (hf : ∀ k : V → G, (∀ v, k v ∈ MulAction.stabilizer G s₀) →
      ∀ u : E → G, f (fun e => k (tgt e) * u e * (k (src e))⁻¹) = f u) :
    ∃! F : (E → G) → (V → S) → Y,
      (∀ (g : V → G) (u : E → G) (s : V → S),
        F (fun e => g (tgt e) * u e * (g (src e))⁻¹) (fun v => g v • s v) = F u s) ∧
      ∀ u : E → G, F u (fun _ => s₀) = f u := by
  choose c hc using fun s : S => MulAction.exists_smul_eq G s₀ s
  have key : ∀ (g h : V → G) (u : E → G), (∀ v, g v • s₀ = h v • s₀) →
      f (fun e => (g (tgt e))⁻¹ * u e * g (src e)) = f (fun e => (h (tgt e))⁻¹ * u e * h (src e)) := by
    intro g h u hgh
    have hk : ∀ v, (g v)⁻¹ * h v ∈ MulAction.stabilizer G s₀ := by
      intro v
      rw [MulAction.mem_stabilizer_iff, mul_smul, ← hgh v, inv_smul_smul]
    calc f (fun e => (g (tgt e))⁻¹ * u e * g (src e))
        = f (fun e => (g (tgt e))⁻¹ * h (tgt e) * ((h (tgt e))⁻¹ * u e * h (src e)) *
            ((g (src e))⁻¹ * h (src e))⁻¹) := congrArg f (funext fun e => by group)
      _ = f (fun e => (h (tgt e))⁻¹ * u e * h (src e)) :=
          hf (fun v => (g v)⁻¹ * h v) hk (fun e => (h (tgt e))⁻¹ * u e * h (src e))
  refine ⟨fun u s => f (fun e => (c (s (tgt e)))⁻¹ * u e * c (s (src e))),
    ⟨fun g u s => ?_, fun u => ?_⟩, fun F hF => ?_⟩
  · have h1 : ∀ v, c (g v • s v) • s₀ = (g v * c (s v)) • s₀ := fun v => by rw [hc, mul_smul, hc]
    calc f (fun e => (c (g (tgt e) • s (tgt e)))⁻¹ * (g (tgt e) * u e * (g (src e))⁻¹) *
            c (g (src e) • s (src e)))
        = f (fun e => (g (tgt e) * c (s (tgt e)))⁻¹ * (g (tgt e) * u e * (g (src e))⁻¹) *
            (g (src e) * c (s (src e)))) :=
          key (fun v => c (g v • s v)) (fun v => g v * c (s v))
            (fun e => g (tgt e) * u e * (g (src e))⁻¹) h1
      _ = f (fun e => (c (s (tgt e)))⁻¹ * u e * c (s (src e))) := congrArg f (funext fun e => by group)
  · have h1 : c s₀ • s₀ = (1 : G) • s₀ := by rw [hc, one_smul]
    calc f (fun e => (c s₀)⁻¹ * u e * c s₀)
        = f (fun e => (1 : G)⁻¹ * u e * 1) := key (fun _ => c s₀) (fun _ => 1) u fun _ => h1
      _ = f u := congrArg f (funext fun e => by rw [inv_one, one_mul, mul_one])
  · funext u s
    calc F u s
        = F (fun e => c (s (tgt e)) * ((c (s (tgt e)))⁻¹ * u e * c (s (src e))) * (c (s (src e)))⁻¹)
            (fun v => c (s v) • s₀) :=
          congrArg₂ F (funext fun e => by group) (funext fun v => (hc (s v)).symm)
      _ = F (fun e => (c (s (tgt e)))⁻¹ * u e * c (s (src e))) (fun _ => s₀) :=
          hF.1 (fun v => c (s v)) (fun e => (c (s (tgt e)))⁻¹ * u e * c (s (src e))) (fun _ => s₀)
      _ = f (fun e => (c (s (tgt e)))⁻¹ * u e * c (s (src e))) := hF.2 _

/-- **A finite gauge group in disguise.** In the setting of `gauge_ruler_invisible` let the stabiliser of the ruler `s₀`
be finite. Then there is a finite subgroup `K` of `G` (the proof takes this stabiliser) such that putting `s₀` at every
site is a one-to-one correspondence between the functions of links and rulers that all gauge transformations with values
in `G` leave unchanged, and the functions of the links alone that all gauge transformations with values in `K` leave
unchanged. For example `S` may be one orbit, under a group of rational matrices, of pairs of a lattice (a ruler at every
prime) and a positive definite form (a ruler at the real place); then the stabiliser is finite, which is textbook and
not proved here. The links still take values in `G` and not in `K`, so this is not the usual lattice gauge theory of the
finite group `K`. -/
theorem finite_gauge_in_disguise {G S V E Y : Type*} [Group G] [MulAction G S] [MulAction.IsPretransitive G S]
    (src tgt : E → V) (s₀ : S) [Finite (MulAction.stabilizer G s₀)] :
    ∃ K : Subgroup G, Finite K ∧
      Set.BijOn (fun (F : (E → G) → (V → S) → Y) (u : E → G) => F u fun _ => s₀)
        {F | ∀ (g : V → G) (u : E → G) (s : V → S),
          F (fun e => g (tgt e) * u e * (g (src e))⁻¹) (fun v => g v • s v) = F u s}
        {f | ∀ (k : V → K) (u : E → G), f (fun e => (k (tgt e) : G) * u e * (k (src e) : G)⁻¹) = f u} := by
  have hres : ∀ F : (E → G) → (V → S) → Y,
      (∀ (g : V → G) (u : E → G) (s : V → S),
        F (fun e => g (tgt e) * u e * (g (src e))⁻¹) (fun v => g v • s v) = F u s) →
      ∀ k : V → G, (∀ v, k v ∈ MulAction.stabilizer G s₀) → ∀ u : E → G,
        F (fun e => k (tgt e) * u e * (k (src e))⁻¹) (fun _ => s₀) = F u (fun _ => s₀) := by
    intro F hF k hk u
    have h1 : (fun _ : V => s₀) = fun v => k v • s₀ :=
      funext fun v => (MulAction.mem_stabilizer_iff.mp (hk v)).symm
    calc F (fun e => k (tgt e) * u e * (k (src e))⁻¹) (fun _ => s₀)
        = F (fun e => k (tgt e) * u e * (k (src e))⁻¹) (fun v => k v • s₀) := congrArg (F _) h1
      _ = F u (fun _ => s₀) := hF k u (fun _ => s₀)
  refine ⟨MulAction.stabilizer G s₀, inferInstance, ?_, ?_, ?_⟩
  · intro F hF k u
    exact hres F hF (fun v => (k v : G)) (fun v => (k v).2) u
  · intro F hF F' hF' h
    obtain ⟨_, -, huniq⟩ :=
      gauge_ruler_invisible (G := G) src tgt s₀ (f := fun u => F u fun _ => s₀) (hres F hF)
    exact (huniq F ⟨hF, fun _ => rfl⟩).trans (huniq F' ⟨hF', fun u => (congrFun h u).symm⟩).symm
  · intro f hf
    have hf' : ∀ (k : V → MulAction.stabilizer G s₀) (u : E → G),
        f (fun e => (k (tgt e) : G) * u e * (k (src e) : G)⁻¹) = f u := hf
    obtain ⟨F, ⟨hF, hFf⟩, -⟩ :=
      gauge_ruler_invisible (G := G) src tgt s₀ (f := f) fun k hk u => hf' (fun v => ⟨k v, hk v⟩) u
    exact ⟨F, hF, funext hFf⟩

/-- **The same with matter fields.** As `gauge_ruler_invisible`, with one more field at each site: `φ v` lies in a set
`X` on which `G` acts, and a gauge transformation `g` takes it to `g v • φ v`. Every function of links and matter fields
that the gauge transformations with values in the stabiliser of `s₀` leave unchanged is the value, with `s₀` at every
site, of exactly one function of links, matter fields and rulers that all gauge transformations leave unchanged. -/
theorem gauge_matter_ruler_invisible {G S X V E Y : Type*} [Group G] [MulAction G S]
    [MulAction.IsPretransitive G S] [MulAction G X] (src tgt : E → V) (s₀ : S) {f : (E → G) → (V → X) → Y}
    (hf : ∀ k : V → G, (∀ v, k v ∈ MulAction.stabilizer G s₀) → ∀ (u : E → G) (φ : V → X),
      f (fun e => k (tgt e) * u e * (k (src e))⁻¹) (fun v => k v • φ v) = f u φ) :
    ∃! F : (E → G) → (V → X) → (V → S) → Y,
      (∀ (g : V → G) (u : E → G) (φ : V → X) (s : V → S),
        F (fun e => g (tgt e) * u e * (g (src e))⁻¹) (fun v => g v • φ v) (fun v => g v • s v) = F u φ s) ∧
      ∀ (u : E → G) (φ : V → X), F u φ (fun _ => s₀) = f u φ := by
  choose c hc using fun s : S => MulAction.exists_smul_eq G s₀ s
  have key : ∀ (g h : V → G) (u : E → G) (φ : V → X), (∀ v, g v • s₀ = h v • s₀) →
      f (fun e => (g (tgt e))⁻¹ * u e * g (src e)) (fun v => (g v)⁻¹ • φ v) =
        f (fun e => (h (tgt e))⁻¹ * u e * h (src e)) (fun v => (h v)⁻¹ • φ v) := by
    intro g h u φ hgh
    have hk : ∀ v, (g v)⁻¹ * h v ∈ MulAction.stabilizer G s₀ := by
      intro v
      rw [MulAction.mem_stabilizer_iff, mul_smul, ← hgh v, inv_smul_smul]
    calc f (fun e => (g (tgt e))⁻¹ * u e * g (src e)) (fun v => (g v)⁻¹ • φ v)
        = f (fun e => (g (tgt e))⁻¹ * h (tgt e) * ((h (tgt e))⁻¹ * u e * h (src e)) *
            ((g (src e))⁻¹ * h (src e))⁻¹) (fun v => ((g v)⁻¹ * h v) • (h v)⁻¹ • φ v) :=
          congrArg₂ f (funext fun e => by group) (funext fun v => by rw [smul_smul, mul_inv_cancel_right])
      _ = f (fun e => (h (tgt e))⁻¹ * u e * h (src e)) (fun v => (h v)⁻¹ • φ v) :=
          hf (fun v => (g v)⁻¹ * h v) hk (fun e => (h (tgt e))⁻¹ * u e * h (src e)) (fun v => (h v)⁻¹ • φ v)
  refine ⟨fun u φ s => f (fun e => (c (s (tgt e)))⁻¹ * u e * c (s (src e))) (fun v => (c (s v))⁻¹ • φ v),
    ⟨fun g u φ s => ?_, fun u φ => ?_⟩, fun F hF => ?_⟩
  · have h1 : ∀ v, c (g v • s v) • s₀ = (g v * c (s v)) • s₀ := fun v => by rw [hc, mul_smul, hc]
    calc f (fun e => (c (g (tgt e) • s (tgt e)))⁻¹ * (g (tgt e) * u e * (g (src e))⁻¹) *
            c (g (src e) • s (src e))) (fun v => (c (g v • s v))⁻¹ • g v • φ v)
        = f (fun e => (g (tgt e) * c (s (tgt e)))⁻¹ * (g (tgt e) * u e * (g (src e))⁻¹) *
            (g (src e) * c (s (src e)))) (fun v => (g v * c (s v))⁻¹ • g v • φ v) :=
          key (fun v => c (g v • s v)) (fun v => g v * c (s v))
            (fun e => g (tgt e) * u e * (g (src e))⁻¹) (fun v => g v • φ v) h1
      _ = f (fun e => (c (s (tgt e)))⁻¹ * u e * c (s (src e))) (fun v => (c (s v))⁻¹ • φ v) :=
          congrArg₂ f (funext fun e => by group)
            (funext fun v => by rw [mul_inv_rev, smul_smul, inv_mul_cancel_right])
  · have h1 : c s₀ • s₀ = (1 : G) • s₀ := by rw [hc, one_smul]
    calc f (fun e => (c s₀)⁻¹ * u e * c s₀) (fun v => (c s₀)⁻¹ • φ v)
        = f (fun e => (1 : G)⁻¹ * u e * 1) (fun v => (1 : G)⁻¹ • φ v) :=
          key (fun _ => c s₀) (fun _ => 1) u φ fun _ => h1
      _ = f u φ :=
          congrArg₂ f (funext fun e => by rw [inv_one, one_mul, mul_one])
            (funext fun v => by rw [inv_one, one_smul])
  · funext u φ s
    calc F u φ s
        = F (fun e => c (s (tgt e)) * ((c (s (tgt e)))⁻¹ * u e * c (s (src e))) * (c (s (src e)))⁻¹)
            (fun v => c (s v) • (c (s v))⁻¹ • φ v) s :=
          congrArg₂ (fun a b => F a b s) (funext fun e => by group)
            (funext fun v => (smul_inv_smul (c (s v)) (φ v)).symm)
      _ = F (fun e => c (s (tgt e)) * ((c (s (tgt e)))⁻¹ * u e * c (s (src e))) * (c (s (src e)))⁻¹)
            (fun v => c (s v) • (c (s v))⁻¹ • φ v) (fun v => c (s v) • s₀) :=
          congrArg (F _ _) (funext fun v => (hc (s v)).symm)
      _ = F (fun e => (c (s (tgt e)))⁻¹ * u e * c (s (src e))) (fun v => (c (s v))⁻¹ • φ v) (fun _ => s₀) :=
          hF.1 (fun v => c (s v)) (fun e => (c (s (tgt e)))⁻¹ * u e * c (s (src e)))
            (fun v => (c (s v))⁻¹ • φ v) (fun _ => s₀)
      _ = f (fun e => (c (s (tgt e)))⁻¹ * u e * c (s (src e))) (fun v => (c (s v))⁻¹ • φ v) := hF.2 _ _

/-! ### What a ruler leaves at a site -/

open scoped ComplexOrder Matrix in
/-- **A Hermitian matrix is diagonal in a unitary basis.** This is Mathlib's spectral theorem written as a product of
three matrices, `A = U * diag(l) * Uᴴ` with `U` unitary and every `l i` real. If `A` is positive definite, every `l i`
is positive. -/
theorem exists_unitary_diagonal {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ (U : Matrix n n ℂ) (l : n → ℝ), U * Uᴴ = 1 ∧ A = U * Matrix.diagonal (fun i => (l i : ℂ)) * Uᴴ ∧
      (A.PosDef → ∀ i, 0 < l i) := by
  refine ⟨(hA.eigenvectorUnitary : Matrix n n ℂ), hA.eigenvalues, ?_, ?_, fun h i => h.eigenvalues_pos i⟩
  · have h : (hA.eigenvectorUnitary : Matrix n n ℂ) * star (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
      Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
    exact h
  · have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h

open scoped Matrix in
/-- **Rescaling the columns of a matrix.** Let `W' = W * diag(s)` be the matrix `W` with its columns multiplied by real
numbers `s i`. Then, for real numbers `e i`, `W' * diag(e) * W'ᴴ = W * diag(s i * e i * s i) * Wᴴ`. -/
theorem rescale_diagonal {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) (s e : n → ℝ) :
    W * Matrix.diagonal (fun i => (s i : ℂ)) * Matrix.diagonal (fun i => (e i : ℂ)) *
        (W * Matrix.diagonal (fun i => (s i : ℂ)))ᴴ =
      W * Matrix.diagonal (fun i => ((s i * e i * s i : ℝ) : ℂ)) * Wᴴ := by
  have h : Matrix.diagonal (fun i => (s i : ℂ)) * Matrix.diagonal (fun i => (e i : ℂ)) *
      (Matrix.diagonal (fun i => (s i : ℂ)))ᴴ = Matrix.diagonal (fun i => ((s i * e i * s i : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  rw [Matrix.conjTranspose_mul, ← h]
  simp only [Matrix.mul_assoc]

open scoped ComplexOrder Matrix in
/-- **A positive form and an invertible Hermitian form have a common basis.** Let `P` be a positive definite matrix and
`J` an invertible Hermitian matrix of the same size. Then one invertible matrix `B` gives `J = B * diag(ε) * Bᴴ` and
`P = B * diag(d) * Bᴴ`, where every `ε i` is `1` or `-1` and every `d i` is positive. This is textbook: write
`P = C * Cᴴ`, diagonalise `C⁻¹ * J * (C⁻¹)ᴴ` by a unitary matrix, and rescale the basis so that its eigenvalues, which
are real and not zero, become `1` or `-1`. -/
theorem exists_split_basis {n : Type*} [Fintype n] [DecidableEq n] {P J : Matrix n n ℂ} (hP : P.PosDef)
    (hJ : J.IsHermitian) (hdet : IsUnit J.det) :
    ∃ (B : Matrix n n ℂ) (ε d : n → ℝ), IsUnit B.det ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧ (∀ i, 0 < d i) ∧
      J = B * Matrix.diagonal (fun i => (ε i : ℂ)) * Bᴴ ∧ P = B * Matrix.diagonal (fun i => (d i : ℂ)) * Bᴴ := by
  obtain ⟨C, hPC⟩ : ∃ C : Matrix n n ℂ, P = C * Cᴴ := by
    obtain ⟨V, a, -, hPV, ha⟩ := exists_unitary_diagonal hP.isHermitian
    obtain ⟨r, hr⟩ : ∃ r : n → ℝ, ∀ i, r i * 1 * r i = a i := by
      refine ⟨fun i => Real.sqrt (a i), fun i => ?_⟩
      show Real.sqrt (a i) * 1 * Real.sqrt (a i) = a i
      rw [mul_one, Real.mul_self_sqrt (ha hP i).le]
    refine ⟨V * Matrix.diagonal (fun i => (r i : ℂ)), ?_⟩
    calc P = V * Matrix.diagonal (fun i => (a i : ℂ)) * Vᴴ := hPV
      _ = V * Matrix.diagonal (fun i => ((r i * 1 * r i : ℝ) : ℂ)) * Vᴴ := by simp only [hr]
      _ = V * Matrix.diagonal (fun i => (r i : ℂ)) * Matrix.diagonal (fun _ : n => ((1 : ℝ) : ℂ)) *
          (V * Matrix.diagonal (fun i => (r i : ℂ)))ᴴ := (rescale_diagonal V r fun _ => 1).symm
      _ = V * Matrix.diagonal (fun i => (r i : ℂ)) * (V * Matrix.diagonal (fun i => (r i : ℂ)))ᴴ := by
          simp only [Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one]
  have hC : C * C⁻¹ = 1 := by
    have h := (Matrix.isUnit_iff_isUnit_det P).1 hP.isUnit
    rw [hPC, Matrix.det_mul] at h
    exact Matrix.mul_nonsing_inv C (isUnit_of_mul_isUnit_left h)
  obtain ⟨U, l, hU, hN, -⟩ := exists_unitary_diagonal (Matrix.isHermitian_mul_mul_conjTranspose C⁻¹ hJ)
  obtain ⟨W, hPW, hJW⟩ : ∃ W : Matrix n n ℂ, P = W * Wᴴ ∧
      J = W * Matrix.diagonal (fun i => (l i : ℂ)) * Wᴴ := by
    refine ⟨C * U, ?_, ?_⟩
    · calc P = C * Cᴴ := hPC
        _ = C * (U * Uᴴ) * Cᴴ := by rw [hU, Matrix.mul_one]
        _ = C * U * (C * U)ᴴ := by
            rw [Matrix.conjTranspose_mul C U]
            simp only [Matrix.mul_assoc]
    · calc J = C * C⁻¹ * J * (C * C⁻¹)ᴴ := by
            rw [hC, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
        _ = C * (C⁻¹ * J * (C⁻¹)ᴴ) * Cᴴ := by
            rw [Matrix.conjTranspose_mul C C⁻¹]
            simp only [Matrix.mul_assoc]
        _ = C * (U * Matrix.diagonal (fun i => (l i : ℂ)) * Uᴴ) * Cᴴ := by rw [hN]
        _ = C * U * Matrix.diagonal (fun i => (l i : ℂ)) * (C * U)ᴴ := by
            rw [Matrix.conjTranspose_mul C U]
            simp only [Matrix.mul_assoc]
  have hu := hdet
  rw [hJW, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hu
  have hWl := isUnit_of_mul_isUnit_left hu
  have hW : IsUnit W.det := isUnit_of_mul_isUnit_left hWl
  have hl : ∀ i, l i ≠ 0 := fun i => Complex.ofReal_ne_zero.mp
    (Finset.prod_ne_zero_iff.mp (isUnit_of_mul_isUnit_right hWl).ne_zero i (Finset.mem_univ i))
  have key : ∀ b : ℝ, 0 < b → ∃ s d : ℝ, s ≠ 0 ∧ 0 < d ∧ s * s = b ∧ s * d * s = 1 := by
    intro b hb
    have hq : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb.le
    refine ⟨Real.sqrt b, b⁻¹, (Real.sqrt_pos.mpr hb).ne', inv_pos.mpr hb, hq, ?_⟩
    rw [mul_right_comm, hq, mul_inv_cancel₀ hb.ne']
  have hreal : ∀ i, ∃ s e d : ℝ, s ≠ 0 ∧ (e = 1 ∨ e = -1) ∧ 0 < d ∧ s * e * s = l i ∧ s * d * s = 1 := by
    intro i
    rcases lt_or_gt_of_ne (hl i) with h | h
    · obtain ⟨s, d, hs, hd, hss, hsd⟩ := key (-l i) (neg_pos.mpr h)
      exact ⟨s, -1, d, hs, Or.inr rfl, hd, by linear_combination (-1 : ℝ) * hss, hsd⟩
    · obtain ⟨s, d, hs, hd, hss, hsd⟩ := key (l i) h
      exact ⟨s, 1, d, hs, Or.inl rfl, hd, by linear_combination hss, hsd⟩
  choose s ε d hs hε hd hsε hsd using hreal
  refine ⟨W * Matrix.diagonal (fun i => (s i : ℂ)), ε, d, ?_, hε, hd, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_diagonal]
    exact hW.mul (isUnit_iff_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ => Complex.ofReal_ne_zero.mpr (hs i)))
  · calc J = W * Matrix.diagonal (fun i => (l i : ℂ)) * Wᴴ := hJW
      _ = W * Matrix.diagonal (fun i => ((s i * ε i * s i : ℝ) : ℂ)) * Wᴴ := by simp only [hsε]
      _ = W * Matrix.diagonal (fun i => (s i : ℂ)) * Matrix.diagonal (fun i => (ε i : ℂ)) *
          (W * Matrix.diagonal (fun i => (s i : ℂ)))ᴴ := (rescale_diagonal W s ε).symm
  · calc P = W * Wᴴ := hPW
      _ = W * Matrix.diagonal (fun i => ((s i * d i * s i : ℝ) : ℂ)) * Wᴴ := by
          simp only [hsd, Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one]
      _ = W * Matrix.diagonal (fun i => (s i : ℂ)) * Matrix.diagonal (fun i => (d i : ℂ)) *
          (W * Matrix.diagonal (fun i => (s i : ℂ)))ᴴ := (rescale_diagonal W s d).symm

open scoped Matrix in
/-- **What preserves diagonal signs and a positive diagonal form is unitary and split.** Let every `ε i` be `1` or `-1`
and every `d i` positive. If `M * diag(ε) * Mᴴ = diag(ε)` and `M * diag(d) * Mᴴ = diag(d)`, then `M` is unitary, and its
entry at `(i, j)` is zero whenever `ε i ≠ ε j`. The first equation gives `Mᴴ * diag(ε) * M = diag(ε)`, and with the
second one `M` commutes with the diagonal matrix with entries `d i * ε i`. These have the sign of `ε i`, so `M` commutes
with `diag(ε)` too, and the first equation becomes `M * Mᴴ = 1`. -/
theorem split_of_preserves_diagonal {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} {ε d : n → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hd : ∀ i, 0 < d i)
    (h1 : M * Matrix.diagonal (fun i => (ε i : ℂ)) * Mᴴ = Matrix.diagonal (fun i => (ε i : ℂ)))
    (h2 : M * Matrix.diagonal (fun i => (d i : ℂ)) * Mᴴ = Matrix.diagonal (fun i => (d i : ℂ))) :
    M * Mᴴ = 1 ∧ ∀ i j, ε i ≠ ε j → M i j = 0 := by
  obtain ⟨E, hE⟩ : ∃ E : Matrix n n ℂ, E = Matrix.diagonal (fun i => (ε i : ℂ)) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Matrix n n ℂ, D = Matrix.diagonal (fun i => (d i : ℂ)) := ⟨_, rfl⟩
  rw [← hE] at h1
  rw [← hD] at h2
  have hEE : E * E = 1 := by
    rw [hE, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rcases hε i with h | h
    · rw [h, Complex.ofReal_one, mul_one]
    · rw [h, Complex.ofReal_neg, Complex.ofReal_one, neg_mul_neg, mul_one]
  have h3 : E * Mᴴ * E * M = 1 := by
    have h : M * (E * Mᴴ * E) = 1 := by
      calc M * (E * Mᴴ * E) = M * E * Mᴴ * E := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1, hEE]
    exact mul_eq_one_comm.1 h
  have h4 : Mᴴ * E * M = E := by
    calc Mᴴ * E * M = E * E * (Mᴴ * E * M) := by rw [hEE, Matrix.one_mul]
      _ = E * (E * Mᴴ * E * M) := by simp only [Matrix.mul_assoc]
      _ = E := by rw [h3, Matrix.mul_one]
  have h5 : M * (D * E) = D * E * M := by
    calc M * (D * E) = M * D * (Mᴴ * E * M) := by rw [h4, Matrix.mul_assoc]
      _ = M * D * Mᴴ * (E * M) := by simp only [Matrix.mul_assoc]
      _ = D * E * M := by rw [h2, Matrix.mul_assoc]
  have h6 : ∀ i j, M i j * ((d j : ℂ) * (ε j : ℂ)) = (d i : ℂ) * (ε i : ℂ) * M i j := by
    intro i j
    have h := congrFun (congrFun h5 i) j
    rw [hD, hE, Matrix.diagonal_mul_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    exact h
  have h7 : ∀ i j, ε i ≠ ε j → M i j = 0 := by
    intro i j hij
    have h8 : M i j * ((d j * ε j - d i * ε i : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
      linear_combination h6 i j
    have h9 : d j * ε j - d i * ε i ≠ 0 := by
      rcases hε i with hi | hi
      · have hj : ε j = -1 := (hε j).resolve_left fun h => hij (hi.trans h.symm)
        rw [hi, hj]
        exact (show d j * -1 - d i * 1 < 0 by linarith [hd i, hd j]).ne
      · have hj : ε j = 1 := (hε j).resolve_right fun h => hij (hi.trans h.symm)
        rw [hi, hj]
        exact (show 0 < d j * 1 - d i * -1 by linarith [hd i, hd j]).ne'
    exact (mul_eq_zero.mp h8).resolve_right (Complex.ofReal_ne_zero.mpr h9)
  have h10 : M * E = E * M := by
    rw [hE]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases eq_or_ne (ε i) (ε j) with h | h
    · rw [h, mul_comm]
    · rw [h7 i j h, zero_mul, mul_zero]
  refine ⟨?_, h7⟩
  calc M * Mᴴ = E * E * (M * Mᴴ) := by rw [hEE, Matrix.one_mul]
    _ = E * (E * M * Mᴴ) := by simp only [Matrix.mul_assoc]
    _ = E * (M * E * Mᴴ) := by rw [h10]
    _ = 1 := by rw [h1, hEE]

open scoped Matrix in
/-- **What preserves both forms is a pair of unitary blocks.** Let `B`, `ε` and `d` describe `J` and `P` as in
`exists_split_basis`. If a matrix `A` preserves both forms, `A * J * Aᴴ = J` and `A * P * Aᴴ = P`, then `B⁻¹ * A * B`,
which is `A` in the basis of the columns of `B`, is unitary, and its entries between a place with `ε = 1` and a place
with `ε = -1` are zero. -/
theorem split_of_preserves {n : Type*} [Fintype n] [DecidableEq n] {P J B : Matrix n n ℂ} {ε d : n → ℝ}
    (hB : IsUnit B.det) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hd : ∀ i, 0 < d i)
    (hJ : J = B * Matrix.diagonal (fun i => (ε i : ℂ)) * Bᴴ) (hP : P = B * Matrix.diagonal (fun i => (d i : ℂ)) * Bᴴ)
    {A : Matrix n n ℂ} (hAJ : A * J * Aᴴ = J) (hAP : A * P * Aᴴ = P) :
    (B⁻¹ * A * B) * (B⁻¹ * A * B)ᴴ = 1 ∧ ∀ i j, ε i ≠ ε j → (B⁻¹ * A * B) i j = 0 := by
  have hBB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hB
  have key : ∀ E F : Matrix n n ℂ, F = B * E * Bᴴ → A * F * Aᴴ = F →
      B⁻¹ * A * B * E * (B⁻¹ * A * B)ᴴ = E := by
    intro E F hF hAF
    calc B⁻¹ * A * B * E * (B⁻¹ * A * B)ᴴ = B⁻¹ * (A * (B * E * Bᴴ) * Aᴴ) * (B⁻¹)ᴴ := by
          rw [Matrix.conjTranspose_mul (B⁻¹ * A) B, Matrix.conjTranspose_mul B⁻¹ A]
          simp only [Matrix.mul_assoc]
      _ = B⁻¹ * F * (B⁻¹)ᴴ := by rw [← hF, hAF]
      _ = B⁻¹ * B * E * (B⁻¹ * B)ᴴ := by
          rw [hF, Matrix.conjTranspose_mul B⁻¹ B]
          simp only [Matrix.mul_assoc]
      _ = E := by rw [hBB, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  exact split_of_preserves_diagonal hε hd (key _ J hJ hAJ) (key _ P hP hAP)

open scoped ComplexOrder Matrix in
/-- **A finite total leaves only pairs of unitary blocks at a site.** In the setting of `exists_real_ruler`, let the
form `J` that the group preserves be Hermitian and invertible. If the total is finite, there are an invertible matrix
`B` and numbers `ε i`, each `1` or `-1`, with `J = B * diag(ε) * Bᴴ`, such that for every gauge transformation `g` that
fixes the site field `s` the matrix `B⁻¹ * ρ g * B`, which is `ρ g` in the basis of the columns of `B`, is unitary and
its entries between a place with `ε = 1` and a place with `ε = -1` are zero: a pair of unitary blocks. One `B` serves
for all these `g`. The theorem does not say how many signs of each kind there are, nor that every such pair of blocks
occurs, and it takes the form `J` as given. -/
theorem stabiliser_split {Γ S n Q : Type*} [Group Γ] [MulAction Γ S] [Fintype n] [DecidableEq n]
    (ρ : Γ →* Matrix n n ℂ) {J : Matrix n n ℂ} (hJ : J.IsHermitian) (hdet : IsUnit J.det)
    (hρJ : ∀ g, ρ g * J * (ρ g)ᴴ = J)
    {φ ψ : Γ → S → ℝ} (hψ : ∀ (g a : Γ) (s : S), ψ (g * a * g⁻¹) (g • s) = ψ a s) {s : S}
    (hφs : Submodule.span ℂ (ρ '' {a | φ a s ≠ 0}) = ⊤) (hψs : Submodule.span ℂ (ρ '' {a | ψ a s ≠ 0}) = ⊤)
    {cls : Γ → Γ → S → Q} (hcls : ∀ {a b a' b' : Γ} {r r' : S}, cls a b r = cls a' b' r' →
      ∃ g : Γ, g * a * g⁻¹ = a' ∧ g * b * g⁻¹ = b' ∧ g • r = r')
    {f : Q → ℝ} (hf : ∀ (a b : Γ) (r : S), f (cls a b r) = φ a r * ψ b r) (hsum : Summable f) :
    ∃ (B : Matrix n n ℂ) (ε : n → ℝ), IsUnit B.det ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧
      J = B * Matrix.diagonal (fun i => (ε i : ℂ)) * Bᴴ ∧
      ∀ g : Γ, g • s = s → (B⁻¹ * ρ g * B) * (B⁻¹ * ρ g * B)ᴴ = 1 ∧
        ∀ i j, ε i ≠ ε j → (B⁻¹ * ρ g * B) i j = 0 := by
  obtain ⟨P, hP, hinv⟩ : ∃ P : Matrix n n ℂ, P.PosDef ∧ ∀ g : Γ, g • s = s → ρ g * P * (ρ g)ᴴ = P := by
    rcases isEmpty_or_nonempty n with hn | hn
    · exact ⟨1, Matrix.PosDef.one, fun _ _ => Matrix.ext fun i => (hn.false i).elim⟩
    · have hJ0 : J ≠ 0 := by
        intro h0
        obtain ⟨i₀⟩ := hn
        refine hdet.ne_zero (Matrix.det_eq_zero_of_row_eq_zero i₀ fun j => ?_)
        rw [h0, Matrix.zero_apply]
      obtain ⟨P, hpos, hmove⟩ := exists_real_ruler ρ hJ0 hρJ hψ hφs hψs hcls hf hsum
      refine ⟨P s, ?_, fun g hg => ?_⟩
      · have h := hpos 1
        rw [one_smul] at h
        exact h
      · have h := hmove g 1
        rw [one_smul, hg] at h
        exact h.symm
  obtain ⟨B, ε, d, hB, hε, hd, hJB, hPB⟩ := exists_split_basis hP hJ hdet
  exact ⟨B, ε, hB, hε, hJB, fun g hg => split_of_preserves hB hε hd hJB hPB (hρJ g) (hinv g hg)⟩

/-- The diagonal matrix with `1` on `m` and `-1` on `n`: the Gram matrix of the standard form with `|m|` plus signs and
`|n|` minus signs. -/
def signMatrix (m n R : Type*) [DecidableEq m] [DecidableEq n] [CommRing R] : Matrix (m ⊕ n) (m ⊕ n) R :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- **A matrix commutes with the matrix of signs exactly when it is block diagonal.** In an off-diagonal block the two
products differ by a sign, so an entry `x` there has to satisfy `x = -x`; in a domain in which `2 ≠ 0` only `0` does. -/
theorem signMatrix_commute_iff {R m n : Type*} [CommRing R] [IsDomain R] [NeZero (2 : R)] [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] {A : Matrix m m R} {C : Matrix m n R} {D : Matrix n m R}
    {B : Matrix n n R} :
    signMatrix m n R * Matrix.fromBlocks A C D B = Matrix.fromBlocks A C D B * signMatrix m n R ↔
      C = 0 ∧ D = 0 := by
  have hz : ∀ x : R, x = -x → x = 0 := fun x hx =>
    (mul_eq_zero.mp (show (2 : R) * x = 0 by linear_combination hx)).resolve_left two_ne_zero
  rw [signMatrix, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg,
    add_zero, zero_add, true_and, and_true]
  constructor
  · rintro ⟨h12, h21⟩
    refine ⟨Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_⟩
    · have h := congrFun (congrFun h12 i) j
      rw [Matrix.neg_apply] at h
      rw [Matrix.zero_apply]
      exact hz (C i j) h
    · have h := congrFun (congrFun h21 i) j
      rw [Matrix.neg_apply] at h
      rw [Matrix.zero_apply]
      exact hz (D i j) h.symm
  · rintro ⟨rfl, rfl⟩
    simp

/-- **A block diagonal matrix is unitary exactly when its two blocks are.** -/
theorem fromBlocks_mem_unitaryGroup {R m n : Type*} [CommRing R] [StarRing R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m R} {B : Matrix n n R} :
    Matrix.fromBlocks A 0 0 B ∈ Matrix.unitaryGroup (m ⊕ n) R ↔
      A ∈ Matrix.unitaryGroup m R ∧ B ∈ Matrix.unitaryGroup n R := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.mem_unitaryGroup_iff, Matrix.mem_unitaryGroup_iff,
    Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
  simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, true_and]

/-- **What fixes the standard ruler in a unitary group with `|m|` plus and `|n|` minus signs is a pair of unitary
blocks.** A matrix preserves both the form with these signs and the form with plus signs only (the standard ruler)
exactly when it is block diagonal with unitary blocks: a unitary matrix that preserves the first form commutes with
its matrix of signs (`signMatrix_commute_iff`). The entries may lie in any commutative domain with an involution in
which `2 ≠ 0`, for example in `ℂ` or in `ℤ[ω]` with complex conjugation. -/
theorem unitary_ruler_stabiliser {R m n : Type*} [CommRing R] [IsDomain R] [NeZero (2 : R)] [StarRing R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (g : Matrix (m ⊕ n) (m ⊕ n) R) :
    (star g * signMatrix m n R * g = signMatrix m n R ∧ g ∈ Matrix.unitaryGroup (m ⊕ n) R) ↔
      ∃ (A : Matrix m m R) (B : Matrix n n R), A ∈ Matrix.unitaryGroup m R ∧ B ∈ Matrix.unitaryGroup n R ∧
        g = Matrix.fromBlocks A 0 0 B := by
  constructor
  · rintro ⟨hJ, hg⟩
    have hU : g * star g = 1 := Unitary.mul_star_self_of_mem hg
    have hcomm : signMatrix m n R * g = g * signMatrix m n R := by
      calc signMatrix m n R * g = g * star g * (signMatrix m n R * g) := by rw [hU, Matrix.one_mul]
        _ = g * (star g * signMatrix m n R * g) := by simp only [Matrix.mul_assoc]
        _ = g * signMatrix m n R := by rw [hJ]
    obtain ⟨A, C, D, B, rfl⟩ : ∃ (A : Matrix m m R) (C : Matrix m n R) (D : Matrix n m R) (B : Matrix n n R),
        g = Matrix.fromBlocks A C D B :=
      ⟨g.toBlocks₁₁, g.toBlocks₁₂, g.toBlocks₂₁, g.toBlocks₂₂, (Matrix.fromBlocks_toBlocks g).symm⟩
    obtain ⟨rfl, rfl⟩ := signMatrix_commute_iff.mp hcomm
    obtain ⟨hA, hB⟩ := fromBlocks_mem_unitaryGroup.mp hg
    exact ⟨A, B, hA, hB, rfl⟩
  · rintro ⟨A, B, hA, hB, rfl⟩
    have hg : Matrix.fromBlocks A 0 0 B ∈ Matrix.unitaryGroup (m ⊕ n) R :=
      fromBlocks_mem_unitaryGroup.mpr ⟨hA, hB⟩
    have hU : star (Matrix.fromBlocks A 0 0 B) * Matrix.fromBlocks A 0 0 B = 1 :=
      Unitary.star_mul_self_of_mem hg
    have hcomm : signMatrix m n R * Matrix.fromBlocks A 0 0 B = Matrix.fromBlocks A 0 0 B * signMatrix m n R :=
      signMatrix_commute_iff.mpr ⟨rfl, rfl⟩
    refine ⟨?_, hg⟩
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- **With determinant one, what fixes the standard ruler is the group `S(U(p) × U(q))`.** Here `p = |m|` and `q = |n|`.
For `p = 3` and `q = 2` over `ℂ`, the elements of `SU(3, 2)` that also preserve the standard positive form are the pairs
`(A, B) ∈ U(3) × U(2)` with `det A · det B = 1`. That is the gauge group of the Standard Model with its lock divided
out; but the signs `(3, 2)` are put in by hand, so this is a statement about `SU(3, 2)` and not a reason for that
group. -/
theorem indefinite_ruler_stabiliser {R m n : Type*} [CommRing R] [IsDomain R] [NeZero (2 : R)] [StarRing R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (g : Matrix (m ⊕ n) (m ⊕ n) R) :
    (star g * signMatrix m n R * g = signMatrix m n R ∧ g ∈ Matrix.specialUnitaryGroup (m ⊕ n) R) ↔
      ∃ (A : Matrix m m R) (B : Matrix n n R), A ∈ Matrix.unitaryGroup m R ∧ B ∈ Matrix.unitaryGroup n R ∧
        A.det * B.det = 1 ∧ g = Matrix.fromBlocks A 0 0 B := by
  constructor
  · rintro ⟨hJ, hg⟩
    obtain ⟨hU, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hg
    obtain ⟨A, B, hA, hB, rfl⟩ := (unitary_ruler_stabiliser g).mp ⟨hJ, hU⟩
    rw [Matrix.det_fromBlocks_zero₂₁] at hdet
    exact ⟨A, B, hA, hB, hdet, rfl⟩
  · rintro ⟨A, B, hA, hB, hdet, rfl⟩
    obtain ⟨hJ, hU⟩ := (unitary_ruler_stabiliser (Matrix.fromBlocks A 0 0 B)).mpr ⟨A, B, hA, hB, rfl⟩
    refine ⟨hJ, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hU, ?_⟩⟩
    rw [Matrix.det_fromBlocks_zero₂₁]
    exact hdet

/-- **A sum of squared absolute values is `0` exactly for the zero vector.** -/
theorem sum_norm_sq_eq_zero {𝕜 ι : Type*} [NormedField 𝕜] [Fintype ι] {x : ι → 𝕜} :
    ∑ i, ‖x i‖ ^ 2 = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ ‖x i‖ ^ 2 := fun i _ => sq_nonneg ‖x i‖
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg h0).mp h
    funext i
    rw [Pi.zero_apply]
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (h1 i (Finset.mem_univ i)))
  · rintro rfl
    simp

/-- **A subspace on which `p` plus signs and `q` minus signs cancel has dimension at most `p` and at most `q`.** Here
`p = |m|` and `q = |n|`. If `Σ |x_i|² = Σ |y_j|²` on a subspace of `𝕜ᵖ × 𝕜^q`, for `𝕜 = ℝ`, `ℂ` or any other normed
field, then `x = 0` forces `y = 0` there and the other way round, so both projections are injective on it. -/
theorem isotropic_finrank_le {𝕜 m n : Type*} [NormedField 𝕜] [Fintype m] [Fintype n]
    (W : Submodule 𝕜 ((m → 𝕜) × (n → 𝕜))) (hW : ∀ w ∈ W, ∑ i, ‖w.1 i‖ ^ 2 = ∑ j, ‖w.2 j‖ ^ 2) :
    Module.finrank 𝕜 W ≤ Fintype.card m ∧ Module.finrank 𝕜 W ≤ Fintype.card n := by
  have h1 : Function.Injective (LinearMap.fst 𝕜 (m → 𝕜) (n → 𝕜) ∘ₗ W.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have hx : (w : (m → 𝕜) × (n → 𝕜)).1 = 0 := hw
    have hy : (w : (m → 𝕜) × (n → 𝕜)).2 = 0 :=
      sum_norm_sq_eq_zero.mp ((hW w w.2).symm.trans (sum_norm_sq_eq_zero.mpr hx))
    have h0 : (w : (m → 𝕜) × (n → 𝕜)) = 0 := Prod.ext hx hy
    exact Subtype.ext h0
  have h2 : Function.Injective (LinearMap.snd 𝕜 (m → 𝕜) (n → 𝕜) ∘ₗ W.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have hy : (w : (m → 𝕜) × (n → 𝕜)).2 = 0 := hw
    have hx : (w : (m → 𝕜) × (n → 𝕜)).1 = 0 :=
      sum_norm_sq_eq_zero.mp ((hW w w.2).trans (sum_norm_sq_eq_zero.mpr hy))
    have h0 : (w : (m → 𝕜) × (n → 𝕜)) = 0 := Prod.ext hx hy
    exact Subtype.ext h0
  have e1 := LinearMap.finrank_le_finrank_of_injective h1
  have e2 := LinearMap.finrank_le_finrank_of_injective h2
  rw [Module.finrank_fintype_fun_eq_card] at e1 e2
  exact ⟨e1, e2⟩

/-- **`p` plus signs and `q` minus signs cancel on some subspace of dimension `d` exactly when `d ≤ p` and `d ≤ q`.**
So the largest dimension of a subspace of `𝕜ᵖ × 𝕜^q` on which `Σ |x_i|² = Σ |y_j|²` is the smaller of `p` and `q`. The
bound is `isotropic_finrank_le`; when it holds, the pairs `((y, 0), (y, 0))` with `y ∈ 𝕜ᵈ` form such a subspace. -/
theorem isotropic_subspace_iff {𝕜 : Type*} [NormedField 𝕜] (p q d : ℕ) :
    (∃ W : Submodule 𝕜 ((Fin p → 𝕜) × (Fin q → 𝕜)), Module.finrank 𝕜 W = d ∧
        ∀ w ∈ W, ∑ i, ‖w.1 i‖ ^ 2 = ∑ j, ‖w.2 j‖ ^ 2) ↔ d ≤ p ∧ d ≤ q := by
  constructor
  · rintro ⟨W, rfl, hW⟩
    have h := isotropic_finrank_le W hW
    rw [Fintype.card_fin, Fintype.card_fin] at h
    exact h
  · rintro ⟨hp, hq⟩
    have key : ∀ r : ℕ, d ≤ r → ∃ P : (Fin d → 𝕜) →ₗ[𝕜] (Fin r → 𝕜), Function.Injective P ∧
        ∀ y : Fin d → 𝕜, ∑ i, ‖P y i‖ ^ 2 = ∑ j, ‖y j‖ ^ 2 := by
      intro r hr
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hr
      obtain ⟨P, hP, hP'⟩ : ∃ P : (Fin d → 𝕜) →ₗ[𝕜] (Fin (d + a) → 𝕜),
          (∀ (y : Fin d → 𝕜) (i : Fin d), P y (Fin.castAdd a i) = y i) ∧
            ∀ (y : Fin d → 𝕜) (i : Fin a), P y (Fin.natAdd d i) = 0 := by
        refine ⟨LinearMap.pi (Fin.append (fun i : Fin d => (LinearMap.proj i : (Fin d → 𝕜) →ₗ[𝕜] 𝕜))
          fun _ : Fin a => (0 : (Fin d → 𝕜) →ₗ[𝕜] 𝕜)), fun y i => ?_, fun y i => ?_⟩
        · rw [LinearMap.pi_apply, Fin.append_left, LinearMap.proj_apply]
        · rw [LinearMap.pi_apply, Fin.append_right, LinearMap.zero_apply]
      refine ⟨P, fun x y h => funext fun i => ?_, fun y => ?_⟩
      · exact (hP x i).symm.trans ((congrFun h (Fin.castAdd a i)).trans (hP y i))
      · have h1 : ∑ i : Fin d, ‖P y (Fin.castAdd a i)‖ ^ 2 = ∑ j, ‖y j‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [hP]
        have h2 : ∑ i : Fin a, ‖P y (Fin.natAdd d i)‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hP', norm_zero, zero_pow two_ne_zero]
        rw [Fin.sum_univ_add, h1, h2, add_zero]
    obtain ⟨P, hP, hPn⟩ := key p hp
    obtain ⟨Q, -, hQn⟩ := key q hq
    have hinj : Function.Injective (P.prod Q) := fun x y h => hP (congrArg Prod.fst h)
    refine ⟨LinearMap.range (P.prod Q), ?_, ?_⟩
    · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    · rintro _ ⟨y, rfl⟩
      show ∑ i, ‖P y i‖ ^ 2 = ∑ j, ‖Q y j‖ ^ 2
      exact (hPn y).trans (hQn y).symm

/-- **Five variables and an isotropic plane mean three signs of one kind and two of the other.** With `p` plus and `q`
minus signs, `p + q = 5`, there is a plane on which `Σ |x_i|² = Σ |y_j|²` exactly when `(p, q)` is `(3, 2)` or `(2, 3)`
(`isotropic_subspace_iff` with `d = 2`); for `𝕜 = ℂ` it is an isotropic plane of the standard Hermitian form with these
signs. Two textbook facts, not proved here, say why one may ask for it: the unitary group of a Hermitian form in five
variables is quasi-split exactly when the form has an isotropic plane, and over every non-archimedean completion (at the
primes) that is automatic. The number five is put in by hand; see `isotropic_half_iff`. -/
theorem isotropic_plane_iff {𝕜 : Type*} [NormedField 𝕜] {p q : ℕ} (h : p + q = 5) :
    (∃ W : Submodule 𝕜 ((Fin p → 𝕜) × (Fin q → 𝕜)), Module.finrank 𝕜 W = 2 ∧
        ∀ w ∈ W, ∑ i, ‖w.1 i‖ ^ 2 = ∑ j, ‖w.2 j‖ ^ 2) ↔ p = 3 ∧ q = 2 ∨ p = 2 ∧ q = 3 := by
  refine (isotropic_subspace_iff (𝕜 := 𝕜) p q 2).trans ⟨fun h1 => ?_, fun h1 => ?_⟩
  · omega
  · omega

/-- **In any number of variables, a cancelling subspace of half the dimension leaves one pair of signs, up to order.**
There is a subspace of dimension `⌊(p + q)/2⌋` on which `p` plus signs and `q` minus signs cancel exactly when `p` and
`q` differ by at most one. For `p + q = 5` this is the plane of `isotropic_plane_iff`, but the condition does not single
out five variables: four give `(2, 2)`, six give `(3, 3)` and seven give `(4, 3)` or `(3, 4)`. -/
theorem isotropic_half_iff {𝕜 : Type*} [NormedField 𝕜] (p q : ℕ) :
    (∃ W : Submodule 𝕜 ((Fin p → 𝕜) × (Fin q → 𝕜)), Module.finrank 𝕜 W = (p + q) / 2 ∧
        ∀ w ∈ W, ∑ i, ‖w.1 i‖ ^ 2 = ∑ j, ‖w.2 j‖ ^ 2) ↔ p ≤ q + 1 ∧ q ≤ p + 1 := by
  refine (isotropic_subspace_iff (𝕜 := 𝕜) p q ((p + q) / 2)).trans ⟨fun h1 => ?_, fun h1 => ?_⟩
  · omega
  · omega

/-! ### Rulers at the primes alone, and loops that do not span -/

/-- **`(1 + X)(1 − X) = 1` when `X² = 0`.** -/
private theorem one_add_mul_one_sub_of_sq {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {X : Matrix n n K}
    (hX : X * X = 0) : (1 + X) * (1 - X) = 1 := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hX, sub_zero, sub_add_cancel]

/-- **The trace of a unipotent times one of its conjugates.** If `X² = 0` and `Y² = 0`, the product of `1 + Y` with
`(1 + X)(1 + Y)(1 − X)`, which is the conjugate of `1 + Y` by `1 + X`, has trace `tr 1 + 2 tr Y − tr (Y X Y X)`. When
the product is multiplied out, `X Y` and `−Y X` cancel under the trace, and every other word that is not in the formula
contains `X X` or `Y Y`, if need be after a cyclic shift. -/
theorem trace_mul_conj_unipotent {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {X Y : Matrix n n K}
    (hX : X * X = 0) (hY : Y * Y = 0) : ((1 + Y) * ((1 + X) * (1 + Y) * (1 - X))).trace =
      (1 : Matrix n n K).trace + 2 * Y.trace - (Y * X * (Y * X)).trace := by
  have h1 : (1 + X) * (1 + Y) * (1 - X) = 1 + (1 + X) * Y * (1 - X) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, one_add_mul_one_sub_of_sq hX]
  have h2 : (1 + X) * Y * (1 - X) = Y + X * Y - (Y * X + X * Y * X) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul]
  have h3 : ∀ Z : Matrix n n K, (1 + Y) * (1 + Z) = 1 + Z + (Y + Y * Z) := fun Z => by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
  have h4 : Y * (Y * X) = 0 := by
    rw [← Matrix.mul_assoc, hY, Matrix.zero_mul]
  have h5 : Y * (X * Y * X) = Y * X * (Y * X) := by
    rw [Matrix.mul_assoc X Y X, ← Matrix.mul_assoc Y X (Y * X)]
  have h6 : Y * (Y + X * Y - (Y * X + X * Y * X)) = Y * (X * Y) - Y * X * (Y * X) := by
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, hY, h4, h5, zero_add, zero_add]
  have t1 : (X * Y).trace = (Y * X).trace := Matrix.trace_mul_comm X Y
  have t2 : (X * Y * X).trace = 0 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hX, Matrix.zero_mul, Matrix.trace_zero]
  have t3 : (Y * (X * Y)).trace = 0 := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hY, Matrix.mul_zero, Matrix.trace_zero]
  rw [h1, h2, h3, h6]
  simp only [Matrix.trace_add, Matrix.trace_sub]
  linear_combination t1 - t2 + t3

/-- **Rulers at the primes alone are not enough: a site field that a unipotent fixes can give an infinite total.** Two
loops at one site take values in a group that acts on `Kⁿ` through `ρ`, for a field `K` of characteristic zero, and a
site field takes values in any set on which the group acts. The weight is a product of one factor for each loop, the
second unchanged by gauge transformations, and each gauge class is counted once, `cls` being any labelling that gives
the same label only to gauge-equivalent configurations. Let `T` and `T'` act by `1 + N` and `1 + N'` with `N² = 0`,
`N'² = 0` and `tr (N'N N'N) ≠ 0`, let `T` fix the site field `s`, and let neither factor vanish on `T'` at `s`. Then the
sum over labels diverges: the configurations `(T', Tᵃ T' T⁻ᵃ)`, for `a = 0, 1, …`, have equal weight, and the products
of their two loops have the traces `c − a² tr (N'N N'N)`, which are all different, so they lie in infinitely many gauge
classes.

What this says about rulers is a reading, not part of the statement. A site field made of rulers at the primes only is
a choice of a lattice at each prime. A matrix with whole-number entries whose inverse also has whole-number entries
keeps the standard lattice at every prime, and `1 + N` and `1 + N'` can be such matrices and preserve an indefinite
form (`unipotent_pair_indefinite`). So if the factors do not vanish on `T'`, a finite total needs a site field that `T`
moves; compare `exists_real_ruler`, which finds a positive form at the real place. -/
theorem not_summable_of_fixed_unipotent {Γ S n K Q : Type*} [Group Γ] [MulAction Γ S] [Fintype n] [DecidableEq n]
    [Field K] [CharZero K] (ρ : Γ →* Matrix n n K) {T T' : Γ} {N N' : Matrix n n K} (hT : ρ T = 1 + N)
    (hT' : ρ T' = 1 + N') (hN : N * N = 0) (hN' : N' * N' = 0) (htr : (N' * N * (N' * N)).trace ≠ 0)
    {φ ψ : Γ → S → ℝ} (hψ : ∀ (g a : Γ) (s : S), ψ (g * a * g⁻¹) (g • s) = ψ a s) {s : S} (hs : T • s = s)
    (h1 : φ T' s ≠ 0) (h2 : ψ T' s ≠ 0) {cls : Γ → Γ → S → Q}
    (hcls : ∀ {a b a' b' : Γ} {r r' : S}, cls a b r = cls a' b' r' →
      ∃ g : Γ, g * a * g⁻¹ = a' ∧ g * b * g⁻¹ = b' ∧ g • r = r')
    {f : Q → ℝ} (hf : ∀ (a b : Γ) (r : S), f (cls a b r) = φ a r * ψ b r) : ¬ Summable f := by
  intro hsum
  have hconj : ∀ g x : Γ, (ρ (g * x * g⁻¹)).trace = (ρ x).trace := fun g x => by
    rw [map_mul ρ, Matrix.trace_mul_comm, ← map_mul ρ, inv_mul_cancel_left]
  have hfix : ∀ a : ℕ, T ^ a • s = s := by
    intro a
    induction a with
    | zero => rw [pow_zero, one_smul]
    | succ a ih => rw [pow_succ, mul_smul, hs, ih]
  have hsq : ∀ c : K, c • N * (c • N) = 0 := fun c => by
    rw [Matrix.smul_mul, Matrix.mul_smul, hN, smul_zero, smul_zero]
  have hstep : ∀ c : K, (1 + c • N) * (1 + N) = 1 + (c + 1) • N := fun c => by
    have h3 : (c + 1) • N = c • N + N := by
      have h4 := add_smul c 1 N
      rw [one_smul] at h4
      exact h4
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hN, smul_zero, add_zero, h3,
      add_assoc]
  have hpow : ∀ a : ℕ, ρ (T ^ a) = 1 + (a : K) • N := by
    intro a
    induction a with
    | zero => rw [pow_zero, map_one ρ, Nat.cast_zero, zero_smul, add_zero]
    | succ a ih =>
      have h3 : ((a + 1 : ℕ) : K) = (a : K) + 1 := by rw [Nat.cast_add, Nat.cast_one]
      rw [pow_succ, map_mul ρ, ih, hT, hstep, h3]
  have hinv : ∀ a : ℕ, ρ (T ^ a)⁻¹ = 1 - (a : K) • N := by
    intro a
    have h3 : (1 + (a : K) • N) * (1 - (a : K) • N) = 1 := one_add_mul_one_sub_of_sq (hsq (a : K))
    have h4 : ρ (T ^ a)⁻¹ * ρ (T ^ a) = 1 := by rw [← map_mul ρ, inv_mul_cancel, map_one ρ]
    calc ρ (T ^ a)⁻¹ = ρ (T ^ a)⁻¹ * (ρ (T ^ a) * (1 - (a : K) • N)) := by rw [hpow a, h3, Matrix.mul_one]
      _ = 1 - (a : K) • N := by rw [← Matrix.mul_assoc, h4, Matrix.one_mul]
  obtain ⟨u, hu⟩ : ∃ u : ℕ → Γ, ∀ a, u a = T ^ a * T' * (T ^ a)⁻¹ :=
    ⟨fun a => T ^ a * T' * (T ^ a)⁻¹, fun _ => rfl⟩
  have hψu : ∀ a : ℕ, ψ (u a) s = ψ T' s := fun a => by
    have h3 := hψ (T ^ a) T' s
    rw [hfix a, ← hu a] at h3
    exact h3
  have htrace : ∀ a : ℕ, (ρ (T' * u a)).trace =
      (1 : Matrix n n K).trace + 2 * N'.trace - (a : K) ^ 2 * (N' * N * (N' * N)).trace := fun a => by
    have h3 : N' * ((a : K) • N) * (N' * ((a : K) • N)) = (a : K) ^ 2 • (N' * N * (N' * N)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
    rw [hu a, map_mul ρ, map_mul ρ, map_mul ρ, hT', hpow a, hinv a, trace_mul_conj_unipotent (hsq (a : K)) hN', h3,
      Matrix.trace_smul, smul_eq_mul]
  have hinj : Function.Injective fun a : ℕ => cls T' (u a) s := by
    intro a b hab
    obtain ⟨g, hg₁, hg₂, -⟩ := hcls hab
    have h3 : (ρ (T' * u a)).trace = (ρ (T' * u b)).trace := by
      calc (ρ (T' * u a)).trace = (ρ (g * (T' * u a) * g⁻¹)).trace := (hconj g _).symm
        _ = (ρ (g * T' * g⁻¹ * (g * u a * g⁻¹))).trace := by
            rw [show g * (T' * u a) * g⁻¹ = g * T' * g⁻¹ * (g * u a * g⁻¹) by group]
        _ = (ρ (T' * u b)).trace := by rw [hg₁, hg₂]
    have h4 : (a : K) ^ 2 = (b : K) ^ 2 := by
      refine mul_right_cancel₀ htr ?_
      linear_combination htrace a - htrace b - h3
    have h5 : ((a ^ 2 : ℕ) : K) = ((b ^ 2 : ℕ) : K) := by rw [Nat.cast_pow, Nat.cast_pow, h4]
    have h6 : a ^ 2 = b ^ 2 := Nat.cast_injective h5
    exact Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) h6
  refine mul_ne_zero h1 h2 (summable_const_eq_zero hsum (Set.infinite_range_of_injective hinj) ?_)
  rintro _ ⟨a, rfl⟩
  show f (cls T' (u a) s) = φ T' s * ψ T' s
  rw [hf, hψu a]

open scoped Matrix in
/-- **A square-zero infinitesimal symmetry of a form gives an isometry.** If `N² = 0` and `J Nᴴ = −N J`, then `1 + N`
preserves the form `J`: `(1 + N) J (1 + N)ᴴ = J`. -/
theorem one_add_preserves_form {K n : Type*} [Field K] [StarRing K] [Fintype n] [DecidableEq n] {J N : Matrix n n K}
    (hN : N * N = 0) (hJ : J * Nᴴ = -(N * J)) : (1 + N) * J * (1 + N)ᴴ = J := by
  have h1 : (1 + N) * J = J + N * J := by rw [Matrix.add_mul, Matrix.one_mul]
  have h2 : (J + N * J) * Nᴴ = -(N * J) := by
    rw [Matrix.add_mul, Matrix.mul_assoc, hJ, Matrix.mul_neg, ← Matrix.mul_assoc, hN, Matrix.zero_mul, neg_zero,
      add_zero]
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, h1, Matrix.mul_add, Matrix.mul_one, h2, add_neg_cancel_right]

open scoped Matrix in
/-- **A pair of unipotents that preserves the indefinite form `diag(1, −1)`.** In a field of characteristic zero with an
involution `*` let `t* = −t ≠ 0`, and let `J = diag(1, −1)`, `N = (t, −t; t, −t)` and `N' = (t, t; −t, −t)`. Then
`N² = 0` and `N'² = 0`, the matrices `1 + N` and `1 + N'` preserve `J`, and `tr (N'N N'N) = 16 t⁴ ≠ 0`, so `N` and `N'`
meet the conditions that `not_summable_of_fixed_unipotent` puts on them. For `t = √−3` and complex conjugation the
entries of `1 + N` and `1 + N'` are whole numbers of the field `ℚ(√−3)`, and so are those of their inverses `1 − N` and
`1 − N'` (a short check, not formalised here). -/
theorem unipotent_pair_indefinite {K : Type*} [Field K] [StarRing K] [CharZero K] {t : K} (ht : star t = -t)
    (h0 : t ≠ 0) {J N N' : Matrix (Fin 2) (Fin 2) K} (hJ : J = Matrix.diagonal (![1, -1] : Fin 2 → K))
    (hN : N = !![t, -t; t, -t]) (hN' : N' = !![t, t; -t, -t]) :
    N * N = 0 ∧ N' * N' = 0 ∧ (1 + N) * J * (1 + N)ᴴ = J ∧ (1 + N') * J * (1 + N')ᴴ = J ∧
      (N' * N * (N' * N)).trace = 16 * t ^ 4 ∧ (N' * N * (N' * N)).trace ≠ 0 := by
  have ht' : star (-t) = t := by rw [star_neg, ht, neg_neg]
  have e1 : N * N = 0 := by
    rw [hN]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
    fin_cases i <;> fin_cases j
    · change t * t + -t * t = 0
      ring1
    · change t * -t + -t * -t = 0
      ring1
    · change t * t + -t * t = 0
      ring1
    · change t * -t + -t * -t = 0
      ring1
  have e2 : N' * N' = 0 := by
    rw [hN']
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
    fin_cases i <;> fin_cases j
    · change t * t + t * -t = 0
      ring1
    · change t * t + t * -t = 0
      ring1
    · change -t * t + -t * -t = 0
      ring1
    · change -t * t + -t * -t = 0
      ring1
  have s1 : J * Nᴴ = -(N * J) := by
    rw [hJ, hN]
    ext i j
    rw [Matrix.neg_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j
    · change 1 * star t = -(t * 1)
      linear_combination ht
    · change 1 * star t = -(-t * -1)
      linear_combination ht
    · change -1 * star (-t) = -(t * 1)
      linear_combination -ht'
    · change -1 * star (-t) = -(-t * -1)
      linear_combination -ht'
  have s2 : J * N'ᴴ = -(N' * J) := by
    rw [hJ, hN']
    ext i j
    rw [Matrix.neg_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j
    · change 1 * star t = -(t * 1)
      linear_combination ht
    · change 1 * star (-t) = -(t * -1)
      linear_combination ht'
    · change -1 * star t = -(-t * 1)
      linear_combination -ht
    · change -1 * star (-t) = -(-t * -1)
      linear_combination -ht'
  have m1 : N' * N = !![2 * t ^ 2, -(2 * t ^ 2); -(2 * t ^ 2), 2 * t ^ 2] := by
    rw [hN, hN']
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · change t * t + t * t = 2 * t ^ 2
      ring1
    · change t * -t + t * -t = -(2 * t ^ 2)
      ring1
    · change -t * t + -t * t = -(2 * t ^ 2)
      ring1
    · change -t * -t + -t * -t = 2 * t ^ 2
      ring1
  have m2 : (N' * N * (N' * N)).trace = 16 * t ^ 4 := by
    rw [m1, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    change 2 * t ^ 2 * (2 * t ^ 2) + -(2 * t ^ 2) * -(2 * t ^ 2) +
      (-(2 * t ^ 2) * -(2 * t ^ 2) + 2 * t ^ 2 * (2 * t ^ 2)) = 16 * t ^ 4
    ring1
  refine ⟨e1, e2, one_add_preserves_form e1 s1, one_add_preserves_form e2 s2, m2, ?_⟩
  rw [m2]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 4 h0)

/-- **The affine maps `x ↦ a x + b` of the rational line**, `a ≠ 0`: the group of the example in
`site_field_span_needed`. -/
@[ext] structure RatAffine where
  /-- The factor. -/
  a : ℚ
  /-- The shift. -/
  b : ℚ
  ne : a ≠ 0

/-- The product of two affine maps is their composition. -/
instance ratAffineGroup : Group RatAffine where
  mul g h := ⟨g.a * h.a, g.a * h.b + g.b, mul_ne_zero g.ne h.ne⟩
  one := ⟨1, 0, one_ne_zero⟩
  inv g := ⟨g.a⁻¹, -(g.a⁻¹ * g.b), inv_ne_zero g.ne⟩
  mul_assoc g h k := RatAffine.ext (mul_assoc g.a h.a k.a)
    (show g.a * h.a * k.b + (g.a * h.b + g.b) = g.a * (h.a * k.b + h.b) + g.b by ring)
  one_mul g := RatAffine.ext (one_mul g.a) (show 1 * g.b + 0 = g.b by ring)
  mul_one g := RatAffine.ext (mul_one g.a) (show g.a * 0 + g.b = g.b by ring)
  inv_mul_cancel g := RatAffine.ext (inv_mul_cancel₀ g.ne) (show g.a⁻¹ * g.b + -(g.a⁻¹ * g.b) = 0 by ring)

/-- **The spanning hypotheses of `site_field_finite_of_span` cannot be dropped.** There are a group that acts by 2×2
matrices over `ℚ`, a single site field, and a weight with two equal factors `φ ≥ 0`, unchanged by gauge
transformations, for which all the other hypotheses hold: two pairs of loops get the same label exactly when they are
gauge equivalent, and the total over the labels is finite. Yet the gauge transformations that fix the site field are
not finitely many up to elements that act by multiples of `1`. There are two loops with `φ ≠ 0` whose matrices do not
commute, so by `scalar_of_commute_two` only multiples of `1` commute with all such loops: this weaker condition in
place of the spanning hypotheses would not be enough either. The proof takes the maps `x ↦ a x + b` with `a ≠ 0`
(`RatAffine`), and `φ = 1` for `a = 2`, `φ = 0` otherwise: a gauge transformation carries any two different maps with
`a = 2` to any two others, so the pairs that count lie in only two gauge classes. -/
theorem site_field_span_needed :
    ∃ (Γ : Type) (_ : Group Γ) (ρ : Γ →* Matrix (Fin 2) (Fin 2) ℚ) (φ : Γ → Unit → ℝ) (Q : Type)
      (cls : Γ → Γ → Unit → Q) (f : Q → ℝ), (∀ (a : Γ) (s : Unit), 0 ≤ φ a s) ∧
      (∃ a b : Γ, φ a () ≠ 0 ∧ φ b () ≠ 0 ∧ ρ a * ρ b ≠ ρ b * ρ a) ∧
      (∀ (g a : Γ) (s : Unit), φ (g * a * g⁻¹) (g • s) = φ a s) ∧
      (∀ (a b a' b' : Γ) (r r' : Unit), cls a b r = cls a' b' r' ↔
        ∃ g : Γ, g * a * g⁻¹ = a' ∧ g * b * g⁻¹ = b' ∧ g • r = r') ∧
      (∀ (a b : Γ) (r : Unit), f (cls a b r) = φ a r * φ b r) ∧ Summable f ∧
      ¬ ∃ T : Set Γ, T.Finite ∧ (∀ t ∈ T, t • () = ()) ∧
        ∀ g : Γ, g • () = () → ∃ t ∈ T, ∃ z : ℚ, ρ (t⁻¹ * g) = z • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  have hS {Γ : Type} [Group Γ] : Equivalence fun p q : Γ × Γ => ∃ g : Γ, g * p.1 * g⁻¹ = q.1 ∧ g * p.2 * g⁻¹ = q.2 :=
    ⟨fun _ => ⟨1, by group, by group⟩, fun ⟨g, h1, h2⟩ => ⟨g⁻¹, by rw [← h1]; group, by rw [← h2]; group⟩,
      fun ⟨g, h1, h2⟩ ⟨k, h3, h4⟩ => ⟨k * g, by rw [← h3, ← h1]; group, by rw [← h4, ← h2]; group⟩⟩
  let S : Setoid (RatAffine × RatAffine) := ⟨_, hS⟩
  let ρ : RatAffine →* Matrix (Fin 2) (Fin 2) ℚ :=
    { toFun := fun g => !![g.a, g.b; 0, 1]
      map_one' := (Matrix.one_fin_two.symm : !![(1 : ℚ), 0; 0, 1] = 1)
      map_mul' := fun g h => by
        show !![g.a * h.a, g.a * h.b + g.b; 0, 1] = !![g.a, g.b; 0, 1] * !![h.a, h.b; 0, 1]
        simp only [Matrix.mul_fin_two, mul_zero, add_zero, mul_one, zero_mul, zero_add] }
  let F : ℚ → ℝ := fun r => if r = 2 then 1 else 0
  let d : ℚ → RatAffine := fun b => ⟨2, b, two_ne_zero⟩
  have hF : ∀ r, F r ≠ 0 → r = 2 := fun r hr => (ite_ne_right_iff.1 (show (if r = 2 then (1 : ℝ) else 0) ≠ 0 from hr)).1
  have hF2 : F 2 ≠ 0 := by show (if (2 : ℚ) = 2 then (1 : ℝ) else 0) ≠ 0; norm_num
  have hconj : ∀ g x : RatAffine, (g * x * g⁻¹).a = x.a := fun g x =>
    show g.a * x.a * g.a⁻¹ = x.a by rw [mul_right_comm, mul_inv_cancel₀ g.ne, one_mul]
  let f : Quotient S → ℝ := Quotient.lift (fun p : RatAffine × RatAffine => F p.1.a * F p.2.a) (by
    rintro p q ⟨g, h1, h2⟩
    exact congrArg₂ (fun r s => F r * F s) ((hconj g p.1).symm.trans (congrArg RatAffine.a h1))
      ((hconj g p.2).symm.trans (congrArg RatAffine.a h2)))
  have hsum : Summable f := by
    classical
    refine summable_of_ne_finset_zero (s := {Quotient.mk S (d 0, d 0), Quotient.mk S (d 0, d 1)}) fun q hq => ?_
    obtain ⟨⟨x, y⟩, rfl⟩ := Quotient.exists_rep q
    show F x.a * F y.a = 0
    refine by_contra fun (hxy : F x.a * F y.a ≠ 0) => hq (Finset.mem_insert.mpr ?_)
    obtain ⟨b, rfl⟩ : ∃ b, x = d b := ⟨x.b, RatAffine.ext (hF x.a (left_ne_zero_of_mul hxy)) rfl⟩
    obtain ⟨c, rfl⟩ : ∃ c, y = d c := ⟨y.b, RatAffine.ext (hF y.a (right_ne_zero_of_mul hxy)) rfl⟩
    have key : ∀ u : ℚ, u ≠ 0 → Quotient.mk S (d b, d c) = Quotient.mk S (d 0, d (u * (c - b))) := fun u hu =>
      Quotient.sound ⟨⟨u, u * b, hu⟩,
        mul_inv_eq_iff_eq_mul.mpr (RatAffine.ext (mul_comm u 2) (show u * b + u * b = 2 * (u * b) + 0 by ring)),
        mul_inv_eq_iff_eq_mul.mpr (RatAffine.ext (mul_comm u 2)
          (show u * c + u * b = 2 * (u * b) + u * (c - b) by ring))⟩
    rcases eq_or_ne (c - b) 0 with h | h
    · exact Or.inl (by rw [key 1 one_ne_zero, h, mul_zero])
    · exact Or.inr (Finset.mem_singleton.mpr (by rw [key _ (inv_ne_zero h), inv_mul_cancel₀ h]))
  refine ⟨RatAffine, ratAffineGroup, ρ, fun x _ => F x.a, Quotient S, fun x y _ => Quotient.mk S (x, y), f,
    fun x _ => ?_, ⟨d 0, d 1, hF2, hF2, fun h => ?_⟩, fun g x _ => congrArg F (hconj g x),
    fun x y x' y' _ _ => ⟨fun h => ?_, fun ⟨g, h1, h2, _⟩ => Quotient.sound ⟨g, h1, h2⟩⟩, fun _ _ _ => rfl, hsum, ?_⟩
  · show (0 : ℝ) ≤ if x.a = 2 then (1 : ℝ) else 0
    split_ifs <;> norm_num
  · have h1 : ρ (d 0 * d 1) = ρ (d 1 * d 0) := (map_mul ρ (d 0) (d 1)).trans (h.trans (map_mul ρ (d 1) (d 0)).symm)
    have h2 : ∀ g : RatAffine, ρ g 0 1 = g.b := fun _ => rfl
    have h3 : (d 0 * d 1).b = (d 1 * d 0).b := by rw [← h2, ← h2, h1]
    exact absurd (show (2 : ℚ) * 1 + 0 = 2 * 0 + 1 from h3) (by norm_num)
  · obtain ⟨g, h1, h2⟩ := Quotient.exact h
    exact ⟨g, h1, h2, Subsingleton.elim _ _⟩
  · rintro ⟨T, hT, -, hcov⟩
    refine Set.infinite_of_injective_forall_mem (s := T) (f := d)
      (fun b c h => (congrArg RatAffine.b h : (d b).b = (d c).b)) (fun b => ?_) hT
    obtain ⟨t, ht, z, hz⟩ := hcov (d b) (Subsingleton.elim _ _)
    obtain ⟨h1, h2, -, h3⟩ := fin_two_scalar_entries (F := ℚ)
      (show !![(t⁻¹ * d b).a, (t⁻¹ * d b).b; 0, 1] = z • (1 : Matrix (Fin 2) (Fin 2) ℚ) from hz)
    have e : t = d b := inv_mul_eq_one.mp (RatAffine.ext (h1.trans h3.symm) h2)
    rwa [← e]

/-! ### Signs of a form that no prime can see -/

/-- The norm form `x² − xy + y²` of `ℤ[ω]` is never negative. -/
private lemma eis_norm_nonneg (x y : ℤ) : 0 ≤ x ^ 2 - x * y + y ^ 2 := by
  nlinarith [sq_nonneg (2 * x - y), sq_nonneg y]

/-- For `m > 0`, every integer is at most `m` away from an even multiple of `m`. -/
private lemma exists_near_even_multiple (t : ℤ) {m : ℤ} (hm : 0 < m) :
    ∃ k : ℤ, -m ≤ t - 2 * m * k ∧ t - 2 * m * k ≤ m := by
  obtain ⟨q, r, hr0, hr, h⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 2 * m ∧ t + m = 2 * m * q + r :=
    ⟨(t + m) / (2 * m), (t + m) % (2 * m), Int.emod_nonneg (t + m) (by omega),
      Int.emod_lt_of_pos (t + m) (by omega), (Int.mul_ediv_add_emod (t + m) (2 * m)).symm⟩
  exact ⟨q, by linarith, by linarith⟩

/-- **Division with remainder in `ℤ[ω]`.** For `m > 0`, subtracting a suitable multiple of `m` from `a + bω` leaves
`A + Bω` with `N(A + Bω) ≤ (7/16)m²`: choose `B` with `|2B| ≤ m`, then `A` with `|2A − B| ≤ m`, and use
`16(A² − AB + B²) = 4(2A − B)² + 3(2B)²`. -/
private lemma exists_eis_norm_reduce (a b : ℤ) {m : ℤ} (hm : 0 < m) :
    ∃ s t : ℤ, 16 * ((a - m * s) ^ 2 - (a - m * s) * (b - m * t) + (b - m * t) ^ 2) ≤ 7 * m ^ 2 := by
  obtain ⟨t, ht1, ht2⟩ := exists_near_even_multiple (2 * b) hm
  obtain ⟨s, hs1, hs2⟩ := exists_near_even_multiple (2 * a - (b - m * t)) hm
  have h1 : (2 * b - 2 * m * t) ^ 2 ≤ m ^ 2 := sq_le_sq' ht1 ht2
  have h2 : (2 * a - (b - m * t) - 2 * m * s) ^ 2 ≤ m ^ 2 := sq_le_sq' hs1 hs2
  refine ⟨s, t, ?_⟩
  calc 16 * ((a - m * s) ^ 2 - (a - m * s) * (b - m * t) + (b - m * t) ^ 2)
      = 4 * (2 * a - (b - m * t) - 2 * m * s) ^ 2 + 3 * (2 * b - 2 * m * t) ^ 2 := by ring
    _ ≤ 7 * m ^ 2 := by linarith only [h1, h2]

/-- **One step of the descent.** Let `m > 0`. If `mp` is a sum of two norms from `ℤ[ω]`, then so is `rp` for some `r`
with `0 ≤ r < m`, and `r = 0` only if `m` divides `p`. If `α`, `β` are the two numbers and `α − mσ`, `β − mτ` their
remainders, then `mr = N(α − mσ) + N(β − mτ)` and `rp = N(p − ασ̄ − βτ̄) + N(ατ − βσ)`. -/
private lemma two_eis_norms_step {a b c d m p : ℤ} (hm : 0 < m)
    (h : a ^ 2 - a * b + b ^ 2 + (c ^ 2 - c * d + d ^ 2) = m * p) :
    ∃ r a' b' c' d' : ℤ, 0 ≤ r ∧ r < m ∧ (r = 0 → m ∣ p) ∧
      a' ^ 2 - a' * b' + b' ^ 2 + (c' ^ 2 - c' * d' + d' ^ 2) = r * p := by
  obtain ⟨s, t, h1⟩ := exists_eis_norm_reduce a b hm
  obtain ⟨u, v, h2⟩ := exists_eis_norm_reduce c d hm
  have n1 := eis_norm_nonneg (a - m * s) (b - m * t)
  have n2 := eis_norm_nonneg (c - m * u) (d - m * v)
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = p - (2 * a * s - a * t - b * s + 2 * b * t +
      (2 * c * u - c * v - d * u + 2 * d * v)) + m * (s ^ 2 - s * t + t ^ 2 + (u ^ 2 - u * v + v ^ 2)) := ⟨_, rfl⟩
  have hmr : (a - m * s) ^ 2 - (a - m * s) * (b - m * t) + (b - m * t) ^ 2 +
      ((c - m * u) ^ 2 - (c - m * u) * (d - m * v) + (d - m * v) ^ 2) = m * r := by
    rw [hr]
    linear_combination h
  have hr0 : m * 0 ≤ m * r := by rw [mul_zero]; linarith only [hmr, n1, n2]
  have hrm : m * r < m * m := by linarith only [hmr, h1, h2, mul_pos hm hm]
  refine ⟨r, p - (a * s - a * t + b * t) - (c * u - c * v + d * v), -(b * s - a * t) - (d * u - c * v),
    a * u - b * v - (c * s - d * t), a * v + b * u - b * v - (c * t + d * s - d * t),
    le_of_mul_le_mul_left hr0 hm, lt_of_mul_lt_mul_left hrm hm.le, fun h0 => ?_, ?_⟩
  · rw [h0, mul_zero] at hmr
    obtain ⟨e1, e2⟩ := eis_norm_eq_zero (x := a - m * s) (y := b - m * t) (by linarith only [hmr, n1, n2])
    obtain ⟨e3, e4⟩ := eis_norm_eq_zero (x := c - m * u) (y := d - m * v) (by linarith only [hmr, n1, n2])
    have ea : a = m * s := by linarith only [e1]
    have eb : b = m * t := by linarith only [e2]
    have ec : c = m * u := by linarith only [e3]
    have ed : d = m * v := by linarith only [e4]
    rw [ea, eb, ec, ed] at h
    refine ⟨s ^ 2 - s * t + t ^ 2 + (u ^ 2 - u * v + v ^ 2), mul_left_cancel₀ hm.ne' ?_⟩
    linear_combination (-1 : ℤ) * h
  · rw [hr]
    linear_combination (s ^ 2 - s * t + t ^ 2 + (u ^ 2 - u * v + v ^ 2)) * h

/-- **The descent.** If `mp` with `0 < m < p` is a sum of two norms from `ℤ[ω]`, then so is the prime `p`. -/
private lemma two_eis_norms_descent {p : ℕ} (hp : p.Prime) : ∀ m : ℕ, 0 < m → m < p → ∀ a b c d : ℤ,
    a ^ 2 - a * b + b ^ 2 + (c ^ 2 - c * d + d ^ 2) = m * p →
    ∃ a b c d : ℤ, a ^ 2 - a * b + b ^ 2 + (c ^ 2 - c * d + d ^ 2) = p := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hmp a b c d h
    rcases eq_or_ne m 1 with rfl | hm1
    · exact ⟨a, b, c, d, by rw [h, Nat.cast_one, one_mul]⟩
    · have hm' : (0 : ℤ) < m := by exact_mod_cast hm
      obtain ⟨r, a', b', c', d', hr0, hrm, hdvd, h'⟩ := two_eis_norms_step hm' h
      have hr : r ≠ 0 := by
        intro h0
        rcases (Nat.dvd_prime hp).1 (Int.natCast_dvd_natCast.1 (hdvd h0)) with h1 | h1
        · exact hm1 h1
        · exact hmp.ne h1
      lift r to ℕ using hr0
      have hrm' : r < m := by exact_mod_cast hrm
      have hr' : r ≠ 0 := by exact_mod_cast hr
      exact ih r hrm' (Nat.pos_of_ne_zero hr') (hrm'.trans hmp) a' b' c' d' h'

/-- **Every prime is a sum of two norms from `ℤ[ω]`.** For an odd prime `p` there are `u, v ≤ p/2` with
`u² + v² ≡ −3` modulo `p`, so `u² + v² + 3 = N((u + 1) + 2ω) + N(v)` is `kp` with `0 < k < p`, and the descent
applies. -/
private lemma prime_two_eis_norms {p : ℕ} (hp : p.Prime) :
    ∃ a b c d : ℤ, a ^ 2 - a * b + b ^ 2 + (c ^ 2 - c * d + d ^ 2) = p := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact ⟨1, 0, 1, 0, by norm_num⟩
  · have h2 := hp.two_le
    have hp3 : (3 : ℤ) ≤ p := by omega
    have := Fact.mk hp
    obtain ⟨u, v, hu, hv, huv⟩ := Nat.sq_add_sq_zmodEq p (-3)
    have hu2 : 2 * (u : ℤ) ≤ p := by omega
    have hv2 : 2 * (v : ℤ) ≤ p := by omega
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 huv.symm
    have hp0 : (0 : ℤ) < p := by linarith only [hp3]
    have hp9 : (3 : ℤ) ^ 2 ≤ (p : ℤ) ^ 2 := pow_le_pow_left₀ (by norm_num) hp3 2
    have hu4 : (2 * (u : ℤ)) ^ 2 ≤ (p : ℤ) ^ 2 := pow_le_pow_left₀ (by positivity) hu2 2
    have hv4 : (2 * (v : ℤ)) ^ 2 ≤ (p : ℤ) ^ 2 := pow_le_pow_left₀ (by positivity) hv2 2
    have h1 : (p : ℤ) * 0 < p * k := by rw [mul_zero]; linarith only [hk, sq_nonneg (u : ℤ), sq_nonneg (v : ℤ)]
    have h3 : (p : ℤ) * k < p * p := by linarith only [hk, hp9, hu4, hv4]
    have hk0 : 0 < k := lt_of_mul_lt_mul_left h1 hp0.le
    have hkp : k < p := lt_of_mul_lt_mul_left h3 hp0.le
    lift k to ℕ using hk0.le
    exact two_eis_norms_descent hp k (by exact_mod_cast hk0) (by exact_mod_cast hkp) ((u : ℤ) + 1) 2 v 0
      (by linear_combination hk)

/-- **Every natural number is a sum of two norms from `ℤ[ω]`.** Here `a² − ab + b²` is the norm of `a + bω`, where
`ω² + ω + 1 = 0`. This is Lagrange's argument for four squares, carried out in the quaternion ring `ℤ[ω] + ℤ[ω]j` with
`j² = −1` and `jz = z̄j`, where `x + yj` has norm `N(x) + N(y)`: norms multiply, so primes suffice; an odd prime `p` has
a multiple `kp` with `0 < k < p` that is such a sum; division with remainder makes `k` smaller until it is `1`. -/
theorem sum_two_eisenstein_norms (n : ℕ) :
    ∃ a b c d : ℤ, (a ^ 2 - a * b + b ^ 2) + (c ^ 2 - c * d + d ^ 2) = n := by
  induction n using Nat.recOnMul with
  | zero => exact ⟨0, 0, 0, 0, by norm_num⟩
  | one => exact ⟨1, 0, 0, 0, by norm_num⟩
  | prime p hp => exact prime_two_eis_norms hp
  | mul m n hm hn =>
    obtain ⟨a, b, c, d, h1⟩ := hm
    obtain ⟨e, f, g, h, h2⟩ := hn
    refine ⟨a * e - b * f - (c * g - c * h + d * h), a * f + b * e - b * f - (d * g - c * h),
      a * g - b * h + (c * e - c * f + d * f), a * h + b * g - b * h + (d * e - c * f), ?_⟩
    rw [Nat.cast_mul, ← h1, ← h2]
    ring

open scoped Matrix in
/-- **A 2×2 matrix that multiplies the plus form by `l`.** If `x̄x + ȳy = l`, then `W = [[x, −ȳ], [y, x̄]]` satisfies
`Wᴴ W = l · 1` and has determinant `l`. -/
theorem fin_two_scaled_unitary {R : Type*} [CommRing R] [StarRing R] {x y l : R} (h : star x * x + star y * y = l) :
    (!![x, -star y; y, star x] : Matrix (Fin 2) (Fin 2) R)ᴴ * !![x, -star y; y, star x] =
        l • (1 : Matrix (Fin 2) (Fin 2) R) ∧
      (!![x, -star y; y, star x] : Matrix (Fin 2) (Fin 2) R).det = l := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | ring1 | linear_combination h
  · rw [Matrix.det_fin_two_of]
    linear_combination h

open scoped Matrix in
/-- **Every natural number `l` is the multiplier of a 2×2 matrix over `ℤ[ω]`:** `Wᴴ W = l · 1` for some `W`. More
generally, in a commutative ring with an involution that contains `ω` with `ω² + ω + 1 = 0` and `ω̄ = −1 − ω`, there is
such a `W` with determinant `l`: write `l` as a sum of two norms. -/
theorem exists_fin_two_scaled_unitary {R : Type*} [CommRing R] [StarRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (hs : star ω = -1 - ω) (l : ℕ) :
    ∃ W : Matrix (Fin 2) (Fin 2) R, Wᴴ * W = (l : R) • (1 : Matrix (Fin 2) (Fin 2) R) ∧ W.det = l := by
  obtain ⟨a, b, c, d, h⟩ := sum_two_eisenstein_norms l
  have hl := congrArg (Int.cast : ℤ → R) h
  push_cast at hl
  have key : star ((a : R) + b * ω) * ((a : R) + b * ω) + star ((c : R) + d * ω) * ((c : R) + d * ω) = l := by
    simp only [star_add, star_mul', star_intCast, hs]
    linear_combination hl - ((b : R) ^ 2 + (d : R) ^ 2) * hω
  exact ⟨_, fin_two_scaled_unitary key⟩

open scoped Matrix in
/-- **Copies of a matrix along the diagonal.** If `Wᴴ W = c · 1`, then some matrix `V`, with rows and columns indexed by
`k × n`, satisfies `Vᴴ V = c · 1` and `det V = (det W)^|k|`: put one copy of `W` on the diagonal for each element of
`k`, that is, take the Kronecker product of the identity matrix with `W`. -/
private lemma exists_diagonal_copies {R k n : Type*} [CommRing R] [StarRing R] [Fintype k] [DecidableEq k] [Fintype n]
    [DecidableEq n] {W : Matrix n n R} {c : R} (hW : Wᴴ * W = c • (1 : Matrix n n R)) :
    ∃ V : Matrix (k × n) (k × n) R,
      Vᴴ * V = c • (1 : Matrix (k × n) (k × n) R) ∧ V.det = W.det ^ Fintype.card k := by
  refine ⟨Matrix.kroneckerMap (· * ·) (1 : Matrix k k R) W, ?_, ?_⟩
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul, hW,
      Matrix.kronecker_smul, Matrix.one_kronecker_one]
  · rw [Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul]

open scoped Matrix in
/-- **Over `ℤ[ω]` the primes cannot see how a form splits into plus signs and pairs of minus signs.** Let `R` be a
commutative ring with an involution that contains `ω` with `ω² + ω + 1 = 0` and `ω̄ = −1 − ω`, for example `ℤ[ω]` with
complex conjugation. For every `n > 0` there is a matrix `P` over `R` such that `Pᴴ P` is `diag(1, …, 1, −1, …, −1)` up
to a multiple of `n`, with `|m|` plus signs and `2|k|` minus signs, and `det P = (n − 1)^|k|`, which is `±1` modulo `n`.
So modulo every whole number the form with these signs is the form with plus signs only, written in other coordinates;
the next theorem says this in a ring where `n = 0`. With `|m| = 3` and `|k| = 1`: no congruence tells three plus and two
minus signs from five plus signs. Over the complex numbers the matrices of determinant 1 that preserve these two forms
make up groups with maximal compact subgroups `S(U(3) × U(2))` and `SU(5)` (textbook, not proved here), so a choice of
`3 + 2` has to be made at the real place, not at a prime. The step from all powers of a prime to the `p`-adic integers
is textbook and not proved here. An odd number of minus signs can be seen modulo `3`, where a norm from `ℤ[ω]` is `0` or
`1` and never `−1` (not proved here); but for an odd number of variables the form or its negative has an even number of
minus signs, and the two have the same isometries (`neg_form_isometry_iff`). The proof writes `n − 1` as a sum of two
norms (`sum_two_eisenstein_norms`) and puts one block `[[x, −ȳ], [y, x̄]]` on each pair of minus signs. -/
theorem signs_invisible_mod {R m k : Type*} [CommRing R] [StarRing R] [Fintype m] [DecidableEq m] [Fintype k]
    [DecidableEq k] {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (hs : star ω = -1 - ω) {n : ℕ} (hn : 0 < n) :
    ∃ P M : Matrix (m ⊕ k × Fin 2) (m ⊕ k × Fin 2) R,
      Pᴴ * P = Matrix.fromBlocks (1 : Matrix m m R) 0 0 (-1 : Matrix (k × Fin 2) (k × Fin 2) R) + (n : R) • M ∧
        P.det = ((n : R) - 1) ^ Fintype.card k := by
  obtain ⟨W, hW, hWdet⟩ := exists_fin_two_scaled_unitary hω hs (n - 1)
  obtain ⟨V, hV, hVdet⟩ := exists_diagonal_copies (k := k) hW
  have h1 : 1 ≤ n := hn
  have hc : ((n - 1 : ℕ) : R) = (n : R) - 1 := by rw [Nat.cast_sub h1, Nat.cast_one]
  have hV' : Vᴴ * V = (-1 : Matrix (k × Fin 2) (k × Fin 2) R) + (n : R) • (1 : Matrix (k × Fin 2) (k × Fin 2) R) := by
    rw [hV, hc]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  refine ⟨Matrix.fromBlocks 1 0 0 V, Matrix.fromBlocks 0 0 0 1, ?_, ?_⟩
  · rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul, Matrix.fromBlocks_add,
      hV']
    simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, smul_zero]
  · rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, hVdet, hWdet, hc]

open scoped Matrix in
/-- **Over `ℤ[ω]/n` a form with pairs of minus signs is the form with plus signs only, in other coordinates.** This is
`signs_invisible_mod` in a commutative ring `R` with an involution, an `ω` as there, and `n = 0` for some `n > 0`, for
example `ℤ[ω]/n`: there is a matrix `P` with `Pᴴ P = diag(1, …, 1, −1, …, −1)`, with `|m|` plus signs and `2|k|` minus
signs, and `det P = (−1)^|k|`. -/
theorem signs_invisible_of_cast_eq_zero {R m k : Type*} [CommRing R] [StarRing R] [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (hs : star ω = -1 - ω) {n : ℕ} (hn : 0 < n)
    (h0 : (n : R) = 0) :
    ∃ P : Matrix (m ⊕ k × Fin 2) (m ⊕ k × Fin 2) R,
      Pᴴ * P = Matrix.fromBlocks (1 : Matrix m m R) 0 0 (-1 : Matrix (k × Fin 2) (k × Fin 2) R) ∧
        P.det = (-1) ^ Fintype.card k := by
  obtain ⟨P, M, hP, hdet⟩ := signs_invisible_mod (m := m) (k := k) hω hs hn
  exact ⟨P, by rw [hP, h0, zero_smul, add_zero], by rw [hdet, h0, zero_sub]⟩

open scoped Matrix in
/-- **A form and its negative have the same isometries**: `gᴴ(−J)g = −J` exactly when `gᴴJg = J`. -/
theorem neg_form_isometry_iff {R n : Type*} [CommRing R] [StarRing R] [Fintype n] (J g : Matrix n n R) :
    gᴴ * -J * g = -J ↔ gᴴ * J * g = J := by
  rw [Matrix.mul_neg, Matrix.neg_mul]
  exact neg_inj

/-! ### Hypercharge from anomalies -/

/-- **Hypercharge from anomalies.** For rational hypercharges of the left-handed fields `Q, u^c, d^c, L, e^c` of one
family, the anomalies `SU(3)²U(1)`, `SU(2)²U(1)`, gravitational and `U(1)³` vanish only if `Y_L = −3Y_Q`, `Y_e = 6Y_Q`
and either `{Y_u, Y_d} = {−4Y_Q, 2Y_Q}`, or `Y_Q = 0` and `Y_d = −Y_u`. With `Y_Q = 1/6` these are the Standard Model's.
-/
theorem hypercharge_unique {yQ yu yd yL ye : ℚ} (h3 : 2 * yQ + yu + yd = 0) (h2 : 3 * yQ + yL = 0)
    (hg : 6 * yQ + 3 * yu + 3 * yd + 2 * yL + ye = 0)
    (hc : 6 * yQ ^ 3 + 3 * yu ^ 3 + 3 * yd ^ 3 + 2 * yL ^ 3 + ye ^ 3 = 0) :
    yL = -3 * yQ ∧ ye = 6 * yQ ∧
      ((yu = -4 * yQ ∧ yd = 2 * yQ) ∨ (yu = 2 * yQ ∧ yd = -4 * yQ) ∨ (yQ = 0 ∧ yd = -yu)) := by
  have hL : yL = -3 * yQ := by linarith
  have hd : yd = -2 * yQ - yu := by linarith
  have he : ye = 6 * yQ := by linarith
  refine ⟨hL, he, ?_⟩
  have key : yQ * ((yu + 4 * yQ) * (yu - 2 * yQ)) = 0 := by
    rw [hL, hd, he] at hc
    linear_combination (-1 / 18 : ℚ) * hc
  rcases mul_eq_zero.1 key with h0 | h0
  · exact Or.inr (Or.inr ⟨h0, by rw [hd, h0]; ring⟩)
  · rcases mul_eq_zero.1 h0 with h1 | h1
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)

/-- The Standard Model's hypercharges `1/6, −2/3, 1/3, −1/2, 1` solve the four anomaly equations. -/
theorem sm_anomaly_free :
    2 * (1 / 6 : ℚ) + (-2 / 3) + 1 / 3 = 0 ∧ 3 * (1 / 6 : ℚ) + (-1 / 2) = 0 ∧
      6 * (1 / 6 : ℚ) + 3 * (-2 / 3) + 3 * (1 / 3) + 2 * (-1 / 2) + 1 = 0 ∧
      6 * (1 / 6 : ℚ) ^ 3 + 3 * (-2 / 3) ^ 3 + 3 * (1 / 3) ^ 3 + 2 * (-1 / 2) ^ 3 + 1 ^ 3 = 0 := by
  norm_num

/-- **With a right-handed neutrino, no uniqueness.** Adding `ν^c` (charge `y_n`, in the gravitational and cubic
anomalies), every combination `a·Y + b·(B − L)` solves the four anomaly equations: its charges on
`Q, u^c, d^c, L, e^c, ν^c` are `a/6 + b/3, −2a/3 − b/3, a/3 − b/3, −a/2 − b, a + b, b`. -/
theorem hypercharge_not_unique (a b : ℚ) :
    2 * (a / 6 + b / 3) + (-2 * a / 3 - b / 3) + (a / 3 - b / 3) = 0 ∧
      3 * (a / 6 + b / 3) + (-a / 2 - b) = 0 ∧
      6 * (a / 6 + b / 3) + 3 * (-2 * a / 3 - b / 3) + 3 * (a / 3 - b / 3) + 2 * (-a / 2 - b) + (a + b) + b = 0 ∧
      6 * (a / 6 + b / 3) ^ 3 + 3 * (-2 * a / 3 - b / 3) ^ 3 + 3 * (a / 3 - b / 3) ^ 3 + 2 * (-a / 2 - b) ^ 3 +
        (a + b) ^ 3 + b ^ 3 = 0 :=
  ⟨by ring, by ring, by ring, by ring⟩

/-- **Hypercharge from the gauge anomalies alone, for rational charges** (Lohitsiri and Tong). For rational
hypercharges of `Q, u^c, d^c, L, e^c`, the gauge anomalies `SU(3)²U(1)`, `SU(2)²U(1)` and `U(1)³` vanish only for the
Standard Model's hypercharges up to scale (with `u^c ↔ d^c`), or for `Y_Q = Y_L = Y_e = 0`, `Y_d = −Y_u`. The
substitution `v = (3Y_Q − s/2)/Y_e`, `w = (3Y_Q + s/2)/Y_e`, `s = Y_u − Y_d`, turns the cubic into the Fermat cubic
`v³ + w³ = 1`, and Fermat's last theorem for cubes (Mathlib's `fermatLastTheoremThree`) leaves `v = 0` or `w = 0`. -/
theorem hypercharge_unique_rat {yQ yu yd yL ye : ℚ} (h3 : 2 * yQ + yu + yd = 0) (h2 : 3 * yQ + yL = 0)
    (hc : 6 * yQ ^ 3 + 3 * yu ^ 3 + 3 * yd ^ 3 + 2 * yL ^ 3 + ye ^ 3 = 0) :
    yL = -3 * yQ ∧ ((ye = 6 * yQ ∧ ((yu = -4 * yQ ∧ yd = 2 * yQ) ∨ (yu = 2 * yQ ∧ yd = -4 * yQ))) ∨
      (yQ = 0 ∧ ye = 0 ∧ yd = -yu)) := by
  have hL : yL = -3 * yQ := by linarith
  have hd : yd = -2 * yQ - yu := by linarith
  refine ⟨hL, ?_⟩
  have key : ye ^ 3 = 9 / 2 * yQ * (yu - yd) ^ 2 + 54 * yQ ^ 3 := by
    rw [hL, hd] at hc
    rw [hd]
    linear_combination hc
  rcases eq_or_ne yQ 0 with h0 | h0
  · have he : ye = 0 := by
      have h' : ye ^ 3 = 0 := by rw [key, h0]; ring
      exact (pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).1 h'
    exact Or.inr ⟨h0, he, by rw [hd, h0]; ring⟩
  · have hQ : 0 < yQ ^ 2 := lt_of_le_of_ne (sq_nonneg yQ) (Ne.symm (pow_ne_zero 2 h0))
    have hye : ye ≠ 0 := by
      intro he
      have h' : yQ * (9 / 2 * (yu - yd) ^ 2 + 54 * yQ ^ 2) = 0 := by
        rw [he] at key
        linear_combination -key
      rcases mul_eq_zero.1 h' with h | h
      · exact h0 h
      · linarith [sq_nonneg (yu - yd)]
    have hflt := fermatLastTheoremFor_iff_rat.1 fermatLastTheoremThree
    have hvw : 3 * yQ - (yu - yd) / 2 = 0 ∨ 3 * yQ + (yu - yd) / 2 = 0 := by
      by_contra hne
      obtain ⟨hv, hw⟩ := not_or.1 hne
      refine hflt ((3 * yQ - (yu - yd) / 2) / ye) ((3 * yQ + (yu - yd) / 2) / ye) 1
        (div_ne_zero hv hye) (div_ne_zero hw hye) one_ne_zero ?_
      rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 3 hye)]
      linear_combination -key
    have hs : yu - yd = 6 * yQ ∨ yu - yd = -6 * yQ := by
      rcases hvw with h | h
      · left
        linarith
      · right
        linarith
    have hye6 : ye = 6 * yQ := by
      have h216 : ye ^ 3 = (6 * yQ) ^ 3 := by
        rcases hs with h | h <;> rw [key, h] <;> ring
      have hf : (ye - 6 * yQ) * ((ye + 3 * yQ) ^ 2 + 27 * yQ ^ 2) = 0 := by linear_combination h216
      have hpos : 0 < (ye + 3 * yQ) ^ 2 + 27 * yQ ^ 2 := by
        have := sq_nonneg (ye + 3 * yQ)
        linarith
      linarith [(mul_eq_zero.1 hf).resolve_right hpos.ne']
    refine Or.inl ⟨hye6, ?_⟩
    rcases hs with h | h
    · right
      constructor <;> linarith
    · left
      constructor <;> linarith

/-- **Without `ν^c` and for rational hypercharges, the gravitational anomaly of one family vanishes when the gauge
anomalies do** (Lohitsiri and Tong; formalised by Tooby-Smith in HepLean with Fermat's last theorem for cubes as an
assumption). -/
theorem grav_of_gauge_rat {yQ yu yd yL ye : ℚ} (h3 : 2 * yQ + yu + yd = 0) (h2 : 3 * yQ + yL = 0)
    (hc : 6 * yQ ^ 3 + 3 * yu ^ 3 + 3 * yd ^ 3 + 2 * yL ^ 3 + ye ^ 3 = 0) :
    6 * yQ + 3 * yu + 3 * yd + 2 * yL + ye = 0 := by
  rcases hypercharge_unique_rat h3 h2 hc with ⟨hL, ⟨he, ⟨hu, hd⟩ | ⟨hu, hd⟩⟩ | ⟨h0, he, hd⟩⟩ <;> linarith

/-- **For real hypercharges the gauge anomalies can vanish while the gravitational one does not**: at `Y_Q = 1`,
`Y_u = Y_d = −1`, `Y_L = −3`, where the two linear gauge anomalies vanish (`2 − 1 − 1` and `3 − 3`, not part of the
statement), some real `Y_e`, namely `54^{1/3}`, makes the `U(1)³` anomaly vanish and not the gravitational one. -/
theorem gauge_not_grav_real : ∃ ye : ℝ,
    6 * 1 ^ 3 + 3 * (-1) ^ 3 + 3 * (-1) ^ 3 + 2 * (-3) ^ 3 + ye ^ 3 = 0 ∧
      6 * 1 + 3 * (-1) + 3 * (-1) + 2 * (-3) + ye ≠ 0 := by
  have h : ((54 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 54 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 54)]
    norm_num
  refine ⟨(54 : ℝ) ^ ((1 : ℝ) / 3), by rw [h]; norm_num, fun h' => ?_⟩
  have h6 : (54 : ℝ) ^ ((1 : ℝ) / 3) = 6 := by linarith
  rw [h6] at h
  norm_num at h

/-- **With a right-handed neutrino the solutions are three planes.** For rational charges `q, u, d, l, e, n` of
`Q, u^c, d^c, L, e^c, ν^c`, the anomalies `SU(3)²U(1)`, `SU(2)²U(1)`, gravitational and `U(1)³` vanish exactly on three
planes: the charges `a·Y + b·(B − L)` of `hypercharge_not_unique`, the same with `u^c` and `d^c` exchanged, and the
plane `q = l = 0`, `d = −u`, `n = −e`. With `x = 2u + d`, `y = u + 2d`, `z = e`, `w = n` the linear equations give
`x + y + z + w = 0`, and the `U(1)³` anomaly is then `x³ + y³ + z³ + w³ = 3(x + y)(x + z)(x + w)`, a product; so, as in
`hypercharge_unique`, no theorem of Fermat type is needed. One is needed in `hypercharge_unique_rat`, which drops the
gravitational equation. Lohitsiri and Tong state the case `q ≠ 0`: the solutions are the combinations of `Y` and
`B − L`; they do not mention the exchange. -/
theorem anomaly_planes (q u d l e n : ℚ) :
    (2 * q + u + d = 0 ∧ 3 * q + l = 0 ∧ 6 * q + 3 * u + 3 * d + 2 * l + e + n = 0 ∧
      6 * q ^ 3 + 3 * u ^ 3 + 3 * d ^ 3 + 2 * l ^ 3 + e ^ 3 + n ^ 3 = 0) ↔
      ((∃ a b : ℚ, q = a / 6 + b / 3 ∧ u = -2 * a / 3 - b / 3 ∧ d = a / 3 - b / 3 ∧ l = -a / 2 - b ∧
          e = a + b ∧ n = b) ∨
        (∃ a b : ℚ, q = a / 6 + b / 3 ∧ d = -2 * a / 3 - b / 3 ∧ u = a / 3 - b / 3 ∧ l = -a / 2 - b ∧
          e = a + b ∧ n = b) ∨
        (q = 0 ∧ l = 0 ∧ d = -u ∧ n = -e)) := by
  constructor
  · rintro ⟨h3, h2, hg, hc⟩
    have hd : d = -2 * q - u := by linarith
    have hl : l = -3 * q := by linarith
    have hn : n = 6 * q - e := by linarith
    subst hd hl hn
    have key : q * ((u - 2 * q + e) * (u + 4 * q - e)) = 0 := by linear_combination (-1 / 18 : ℚ) * hc
    rcases mul_eq_zero.1 key with h0 | h0
    · subst h0
      exact Or.inr (Or.inr ⟨rfl, by ring, by ring, by ring⟩)
    · rcases mul_eq_zero.1 h0 with h1 | h1
      · refine Or.inl ⟨2 * e - 6 * q, 6 * q - e, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
      · refine Or.inr (Or.inl ⟨2 * e - 6 * q, 6 * q - e, ?_, ?_, ?_, ?_, ?_, ?_⟩) <;> linarith
  · rintro (⟨a, b, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    · exact ⟨by ring, by ring, by ring, by ring⟩
    · exact ⟨by ring, by ring, by ring, by ring⟩
    · exact ⟨by ring, by ring, by ring, by ring⟩

/-- **With a right-handed neutrino the lock does not fix the hypercharges.** For integers `a, b`, the charges
`6·(a·Y + b·(B − L))`, that is `a + 2b, −4a − 2b, 2a − 2b, −3a − 6b, 6a + 6b, 6b` on `Q, u^c, d^c, L, e^c, ν^c`, are
anomaly-free (`hypercharge_not_unique`), and the lock acts trivially on all six multiplets exactly when
`6 ∣ a + 2b − 1`. The Standard Model's `(a, b) = (1, 0)` passes, and so does `(6k − 1, 1)` for every integer `k`:
infinitely many directions. -/
theorem lock_hypercharge_free {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 6) (a b : ℤ) :
    (lockPhase ζ (a + 2 * b) 1 1 = 1 ∧ lockPhase ζ (-4 * a - 2 * b) 0 2 = 1 ∧
      lockPhase ζ (2 * a - 2 * b) 0 2 = 1 ∧ lockPhase ζ (-3 * a - 6 * b) 1 0 = 1 ∧
      lockPhase ζ (6 * a + 6 * b) 0 0 = 1 ∧ lockPhase ζ (6 * b) 0 0 = 1) ↔ (6 : ℤ) ∣ a + 2 * b - 1 := by
  simp only [lockPhase_eq_one_iff hζ]
  constructor
  · rintro ⟨h, -⟩
    omega
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ### The smallest consistent matter -/

/-- A fermion content made of colour singlets and triplets and weak singlets and doublets: for each of the six kinds
`(1,1), (1,2), (3,1), (3̄,1), (3,2), (3̄,2)` of `SU(3) × SU(2)` multiplet, the list of the values `6Y` of its
left-handed Weyl multiplets. -/
structure Content where
  /-- the `(1,1)` multiplets -/
  s : List ℤ
  /-- the `(1,2)` multiplets -/
  d : List ℤ
  /-- the `(3,1)` multiplets -/
  t : List ℤ
  /-- the `(3̄,1)` multiplets -/
  tb : List ℤ
  /-- the `(3,2)` multiplets -/
  q : List ℤ
  /-- the `(3̄,2)` multiplets -/
  qb : List ℤ

namespace Content

/-- The number of Weyl fermions. -/
def weyl (c : Content) : ℕ :=
  c.s.length + 2 * c.d.length + 3 * c.t.length + 3 * c.tb.length + 6 * c.q.length + 6 * c.qb.length

/-- The anomalies cancel: `SU(3)³`; Witten's `SU(2)` anomaly (an even number of doublets); `SU(3)²U(1)` and
`SU(2)²U(1)` (each doubled); gravity`²U(1)`; and `U(1)³`. -/
def AnomalyFree (c : Content) : Prop :=
  (c.t.length : ℤ) - c.tb.length + 2 * c.q.length - 2 * c.qb.length = 0 ∧
    (c.d.length + 3 * c.q.length + 3 * c.qb.length) % 2 = 0 ∧
    c.t.sum + c.tb.sum + 2 * c.q.sum + 2 * c.qb.sum = 0 ∧
    c.d.sum + 3 * c.q.sum + 3 * c.qb.sum = 0 ∧
    c.s.sum + 2 * c.d.sum + 3 * c.t.sum + 3 * c.tb.sum + 6 * c.q.sum + 6 * c.qb.sum = 0 ∧
    (c.s.map (· ^ 3)).sum + 2 * (c.d.map (· ^ 3)).sum + 3 * (c.t.map (· ^ 3)).sum +
      3 * (c.tb.map (· ^ 3)).sum + 6 * (c.q.map (· ^ 3)).sum + 6 * (c.qb.map (· ^ 3)).sum = 0

/-- No gauge-invariant mass term: no singlet with `Y = 0` (it is real), no two singlets and no two doublets with
opposite `Y`, and no triplet and antitriplet of the same weak kind with opposite `Y`. One doublet with `Y = 0` has
none: the doublet is pseudoreal. -/
def Chiral (c : Content) : Prop :=
  (∀ x ∈ c.s, x ≠ 0) ∧ c.s.Pairwise (fun x y => x + y ≠ 0) ∧ c.d.Pairwise (fun x y => x + y ≠ 0) ∧
    (∀ x ∈ c.t, ∀ y ∈ c.tb, x + y ≠ 0) ∧ ∀ x ∈ c.q, ∀ y ∈ c.qb, x + y ≠ 0

/-- `SU(3)`, `SU(2)` and `U(1)` all act. -/
def Nontrivial (c : Content) : Prop :=
  0 < c.t.length + c.tb.length + c.q.length + c.qb.length ∧ 0 < c.d.length + c.q.length + c.qb.length ∧
    ∃ x ∈ c.s ++ c.d ++ c.t ++ c.tb ++ c.q ++ c.qb, x ≠ 0

/-- The content is a representation of `(U(1) × SU(2) × SU(3))/Z_m`, `m = 2, 3, 6`: the part of order `m` of the
lock acts trivially, `6Y ≡ 3·(2j) − 2·(triality) (mod m)` (compare `sm_lock_trivial`). -/
def Lock (c : Content) (m : ℤ) : Prop :=
  (∀ x ∈ c.s, x % m = 0) ∧ (∀ x ∈ c.d, x % m = 3 % m) ∧ (∀ x ∈ c.t, x % m = -2 % m) ∧
    (∀ x ∈ c.tb, x % m = -4 % m) ∧ (∀ x ∈ c.q, x % m = 1 % m) ∧ ∀ x ∈ c.qb, x % m = -1 % m

end Content

/-- One family of the Standard Model, `e^c + L + u^c + d^c + Q`; the numbers are the values of `6Y`. -/
def smFamily : Content := ⟨[6], [-3], [], [-4, 2], [1], []⟩

/-- The fourteen-fermion content `(3,2)₀ + (3̄,1)₁ + (3̄,1)₋₁ + (1,2)₀`. -/
def exotic : Content := ⟨[], [0], [], [1, -1], [0], []⟩

/-- One family of the Standard Model is consistent and chiral, with fifteen Weyl fermions, and the lock acts
trivially on it. -/
theorem smFamily_consistent : smFamily.AnomalyFree ∧ smFamily.Chiral ∧ smFamily.Nontrivial ∧
    smFamily.weyl = 15 ∧ smFamily.Lock 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Content.AnomalyFree smFamily
    decide
  · unfold Content.Chiral smFamily
    decide
  · unfold Content.Nontrivial smFamily
    decide
  · unfold Content.weyl smFamily
    decide
  · unfold Content.Lock smFamily
    decide

/-- `exotic` is consistent and chiral, with fourteen Weyl fermions; no part of the lock acts trivially on it, since
its `(3,2)` has `Y = 0`. -/
theorem exotic_fourteen : exotic.AnomalyFree ∧ exotic.Chiral ∧ exotic.Nontrivial ∧ exotic.weyl = 14 ∧
    ∀ m : ℤ, m = 2 ∨ m = 3 ∨ m = 6 → ¬ exotic.Lock m := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Content.AnomalyFree exotic
    decide
  · unfold Content.Chiral exotic
    decide
  · unfold Content.Nontrivial exotic
    decide
  · unfold Content.weyl exotic
    decide
  · rintro m hm ⟨-, -, -, -, hq, -⟩
    have h := hq 0 (by simp [exotic])
    rcases hm with rfl | rfl | rfl <;> omega

private theorem eq_nil_of_length {l : List ℤ} (h : l.length = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons _ _ => simp at h

private theorem eq_single_of_length {l : List ℤ} (h : l.length = 1) : ∃ a, l = [a] := by
  rcases l with _ | ⟨a, _ | ⟨_, _⟩⟩
  · simp at h
  · exact ⟨a, rfl⟩
  · simp at h

private theorem eq_pair_of_length {l : List ℤ} (h : l.length = 2) : ∃ a b, l = [a, b] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
  · simp at h
  · simp at h
  · exact ⟨a, b, rfl⟩
  · simp at h

/-- The shapes of a consistent chiral content with at most fifteen Weyl fermions: one `(3,2)`, two `(3̄,1)`, one
`(1,2)` and at most one singlet, or the colour mirror of that. -/
private theorem shape {c : Content} (ha : c.AnomalyFree) (hc : c.Chiral) (hn : c.Nontrivial)
    (hw : c.weyl ≤ 15) :
    (c.t = [] ∧ c.qb = [] ∧ c.q.length = 1 ∧ c.tb.length = 2 ∧ c.d.length = 1 ∧ c.s.length ≤ 1) ∨
      (c.tb = [] ∧ c.q = [] ∧ c.qb.length = 1 ∧ c.t.length = 2 ∧ c.d.length = 1 ∧ c.s.length ≤ 1) := by
  obtain ⟨h33, hW, h1, -, -, -⟩ := ha
  obtain ⟨-, -, -, htt, hqq⟩ := hc
  obtain ⟨n3, n2, -⟩ := hn
  unfold Content.weyl at hw
  have hcases : (c.q.length = 0 ∧ c.qb.length = 0 ∧ c.t.length = 1 ∧ c.tb.length = 1) ∨
      (c.q.length = 1 ∧ c.qb.length = 1 ∧ c.t.length = 0 ∧ c.tb.length = 0) ∨
      (c.t.length = 0 ∧ c.qb.length = 0 ∧ c.q.length = 1 ∧ c.tb.length = 2 ∧ c.d.length = 1 ∧
        c.s.length ≤ 1) ∨
      (c.tb.length = 0 ∧ c.q.length = 0 ∧ c.qb.length = 1 ∧ c.t.length = 2 ∧ c.d.length = 1 ∧
        c.s.length ≤ 1) := by
    omega
  rcases hcases with ⟨hq, hqb, ht, htb⟩ | ⟨hq, hqb, ht, htb⟩ | ⟨ht, hqb, hq, htb, hd, hs⟩ |
      ⟨htb, hq, hqb, ht, hd, hs⟩
  · obtain ⟨x, hx⟩ := eq_single_of_length ht
    obtain ⟨y, hy⟩ := eq_single_of_length htb
    rw [eq_nil_of_length hq, eq_nil_of_length hqb, hx, hy] at h1
    rw [hx, hy] at htt
    have h : x + y = 0 := by
      simp at h1
      linarith
    exact absurd h (htt x (by simp) y (by simp))
  · obtain ⟨x, hx⟩ := eq_single_of_length hq
    obtain ⟨y, hy⟩ := eq_single_of_length hqb
    rw [eq_nil_of_length ht, eq_nil_of_length htb, hx, hy] at h1
    rw [hx, hy] at hqq
    have h : x + y = 0 := by
      simp at h1
      linarith
    exact absurd h (hqq x (by simp) y (by simp))
  · exact Or.inl ⟨eq_nil_of_length ht, eq_nil_of_length hqb, hq, htb, hd, hs⟩
  · exact Or.inr ⟨eq_nil_of_length htb, eq_nil_of_length hq, hqb, ht, hd, hs⟩

/-- The equations of the shape `(3,2)_x + (3̄,1)_y + (3̄,1)_z + (1,2)_w`, plus at most one singlet (the colour
mirror has the same equations). -/
private theorem shape_solve {x y z w : ℤ} {s : List ℤ} (hs : s.length ≤ 1) (hs0 : ∀ e ∈ s, e ≠ 0)
    (h1 : y + z + 2 * x = 0) (h2 : w + 3 * x = 0) (hg : s.sum + 2 * w + 3 * y + 3 * z + 6 * x = 0)
    (hc : (s.map (· ^ 3)).sum + 2 * w ^ 3 + 3 * y ^ 3 + 3 * z ^ 3 + 6 * x ^ 3 = 0) :
    (s = [] ∧ x = 0 ∧ w = 0 ∧ z = -y) ∨
      (s = [6 * x] ∧ x ≠ 0 ∧ w = -3 * x ∧ ((y = -4 * x ∧ z = 2 * x) ∨ (y = 2 * x ∧ z = -4 * x))) := by
  rcases s with _ | ⟨e, _ | ⟨_, _⟩⟩
  · simp only [List.sum_nil, zero_add] at hg
    exact Or.inl ⟨rfl, by linarith, by linarith, by linarith⟩
  · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil] at hg hc
    have he0 : e ≠ 0 := hs0 e (by simp)
    have he : e = 6 * x := by linarith
    have hw : w = -3 * x := by linarith
    have hz : z = -2 * x - y := by linarith
    subst he hw hz
    have key : -18 * (x * ((y + 4 * x) * (y - 2 * x))) = 0 := by linear_combination hc
    have hx : x ≠ 0 := by
      rintro rfl
      exact he0 (by ring)
    refine Or.inr ⟨rfl, hx, rfl, ?_⟩
    rcases mul_eq_zero.1 key with h | h
    · norm_num at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hx
    rcases mul_eq_zero.1 h with h | h
    · left
      constructor <;> linarith
    · right
      constructor <;> linarith
  · simp at hs

/-- **Fourteen without a lock.** A consistent chiral content (anomaly-free, with no gauge-invariant mass term, and on
which `SU(3)`, `SU(2)` and `U(1)` all act) made of colour singlets and triplets and weak singlets and doublets has at
least fourteen Weyl fermions; with fourteen it is `(3,2)₀ + (3̄,1)_y + (3̄,1)_{−y} + (1,2)₀`, as `exotic`, or its
colour mirror. -/
theorem weyl_ge_fourteen {c : Content} (ha : c.AnomalyFree) (hc : c.Chiral) (hn : c.Nontrivial) :
    14 ≤ c.weyl ∧ (c.weyl = 14 → c.s = [] ∧ c.d = [0] ∧ ∃ y : ℤ, y ≠ 0 ∧
      ((c.t = [] ∧ c.qb = [] ∧ c.q = [0] ∧ c.tb = [y, -y]) ∨
        (c.tb = [] ∧ c.q = [] ∧ c.qb = [0] ∧ c.t = [y, -y]))) := by
  by_cases hw : c.weyl ≤ 15
  swap
  · exact ⟨by omega, fun _ => by omega⟩
  have hs0 : ∀ e ∈ c.s, e ≠ 0 := hc.1
  have hsh := shape ha hc hn hw
  obtain ⟨-, -, v, hv, hv0⟩ := hn
  rcases hsh with ⟨ht, hqb, hq, htb, hd, hs⟩ | ⟨htb, hq, hqb, ht, hd, hs⟩
  · obtain ⟨x, hx⟩ := eq_single_of_length hq
    obtain ⟨y, z, hyz⟩ := eq_pair_of_length htb
    obtain ⟨w, hwd⟩ := eq_single_of_length hd
    obtain ⟨-, -, h1, h2, hg, hcub⟩ := ha
    rw [ht, hyz, hx, hqb] at h1
    rw [hwd, hx, hqb] at h2
    rw [hwd, ht, hyz, hx, hqb] at hg hcub
    simp only [List.sum_cons, List.sum_nil, List.map_cons, List.map_nil] at h1 h2 hg hcub
    rcases shape_solve (x := x) (y := y) (z := z) (w := w) hs hs0 (by linarith) (by linarith) (by linarith)
        (by linear_combination hcub) with
      ⟨hs', rfl, rfl, rfl⟩ | ⟨hs', -, -, -⟩
    · have hy : y ≠ 0 := by
        rintro rfl
        rw [hs', hwd, ht, hyz, hx, hqb] at hv
        simp at hv
        omega
      have h14 : c.weyl = 14 := by simp [Content.weyl, hs', hwd, ht, hyz, hx, hqb]
      exact ⟨by omega, fun _ => ⟨hs', hwd, y, hy, Or.inl ⟨ht, hqb, hx, hyz⟩⟩⟩
    · have h15 : c.weyl = 15 := by simp [Content.weyl, hs', hwd, ht, hyz, hx, hqb]
      exact ⟨by omega, fun _ => by omega⟩
  · obtain ⟨x, hx⟩ := eq_single_of_length hqb
    obtain ⟨y, z, hyz⟩ := eq_pair_of_length ht
    obtain ⟨w, hwd⟩ := eq_single_of_length hd
    obtain ⟨-, -, h1, h2, hg, hcub⟩ := ha
    rw [hyz, htb, hq, hx] at h1
    rw [hwd, hq, hx] at h2
    rw [hwd, hyz, htb, hq, hx] at hg hcub
    simp only [List.sum_cons, List.sum_nil, List.map_cons, List.map_nil] at h1 h2 hg hcub
    rcases shape_solve (x := x) (y := y) (z := z) (w := w) hs hs0 (by linarith) (by linarith) (by linarith)
        (by linear_combination hcub) with
      ⟨hs', rfl, rfl, rfl⟩ | ⟨hs', -, -, -⟩
    · have hy : y ≠ 0 := by
        rintro rfl
        rw [hs', hwd, hyz, htb, hq, hx] at hv
        simp at hv
        omega
      have h14 : c.weyl = 14 := by simp [Content.weyl, hs', hwd, hyz, htb, hq, hx]
      exact ⟨by omega, fun _ => ⟨hs', hwd, y, hy, Or.inr ⟨htb, hq, hx, hyz⟩⟩⟩
    · have h15 : c.weyl = 15 := by simp [Content.weyl, hs', hwd, hyz, htb, hq, hx]
      exact ⟨by omega, fun _ => by omega⟩

/-- **Fifteen with a lock: one family.** If the content is moreover a representation of
`(U(1) × SU(2) × SU(3))/Z_m` for `m = 2, 3` or `6` (`m = 6`: the Standard Model's group), it has at least fifteen
Weyl fermions, and with fifteen it is one family of the Standard Model, `Q = (3,2)_x`, `{u^c, d^c} =
{(3̄,1)_{−4x}, (3̄,1)_{2x}}`, `L = (1,2)_{−3x}`, `e^c = (1,1)_{6x}`, or its colour mirror. -/
theorem weyl_ge_fifteen {c : Content} {m : ℤ} (hm : m = 2 ∨ m = 3 ∨ m = 6) (ha : c.AnomalyFree)
    (hc : c.Chiral) (hn : c.Nontrivial) (hl : c.Lock m) :
    15 ≤ c.weyl ∧ (c.weyl = 15 → ∃ x : ℤ, x ≠ 0 ∧ c.d = [-3 * x] ∧ c.s = [6 * x] ∧
      ((c.t = [] ∧ c.qb = [] ∧ c.q = [x] ∧ (c.tb = [-4 * x, 2 * x] ∨ c.tb = [2 * x, -4 * x])) ∨
        (c.tb = [] ∧ c.q = [] ∧ c.qb = [x] ∧ (c.t = [-4 * x, 2 * x] ∨ c.t = [2 * x, -4 * x])))) := by
  by_cases hw : c.weyl ≤ 15
  swap
  · exact ⟨by omega, fun _ => by omega⟩
  have hs0 : ∀ e ∈ c.s, e ≠ 0 := hc.1
  obtain ⟨-, -, -, -, hlq, hlqb⟩ := hl
  rcases shape ha hc hn hw with ⟨ht, hqb, hq, htb, hd, hs⟩ | ⟨htb, hq, hqb, ht, hd, hs⟩
  · obtain ⟨x, hx⟩ := eq_single_of_length hq
    obtain ⟨y, z, hyz⟩ := eq_pair_of_length htb
    obtain ⟨w, hwd⟩ := eq_single_of_length hd
    obtain ⟨-, -, h1, h2, hg, hcub⟩ := ha
    rw [ht, hyz, hx, hqb] at h1
    rw [hwd, hx, hqb] at h2
    rw [hwd, ht, hyz, hx, hqb] at hg hcub
    simp only [List.sum_cons, List.sum_nil, List.map_cons, List.map_nil] at h1 h2 hg hcub
    rcases shape_solve (x := x) (y := y) (z := z) (w := w) hs hs0 (by linarith) (by linarith) (by linarith)
        (by linear_combination hcub) with
      ⟨-, rfl, -, -⟩ | ⟨hs', hx0, rfl, hyz'⟩
    · have h := hlq 0 (by simp [hx])
      rcases hm with rfl | rfl | rfl <;> omega
    · have h15 : c.weyl = 15 := by simp [Content.weyl, hs', hwd, ht, hyz, hx, hqb]
      refine ⟨by omega, fun _ => ⟨x, hx0, hwd, hs', Or.inl ⟨ht, hqb, hx, ?_⟩⟩⟩
      rcases hyz' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hyz
      · exact Or.inr hyz
  · obtain ⟨x, hx⟩ := eq_single_of_length hqb
    obtain ⟨y, z, hyz⟩ := eq_pair_of_length ht
    obtain ⟨w, hwd⟩ := eq_single_of_length hd
    obtain ⟨-, -, h1, h2, hg, hcub⟩ := ha
    rw [hyz, htb, hq, hx] at h1
    rw [hwd, hq, hx] at h2
    rw [hwd, hyz, htb, hq, hx] at hg hcub
    simp only [List.sum_cons, List.sum_nil, List.map_cons, List.map_nil] at h1 h2 hg hcub
    rcases shape_solve (x := x) (y := y) (z := z) (w := w) hs hs0 (by linarith) (by linarith) (by linarith)
        (by linear_combination hcub) with
      ⟨-, rfl, -, -⟩ | ⟨hs', hx0, rfl, hyz'⟩
    · have h := hlqb 0 (by simp [hx])
      rcases hm with rfl | rfl | rfl <;> omega
    · have h15 : c.weyl = 15 := by simp [Content.weyl, hs', hwd, hyz, htb, hq, hx]
      refine ⟨by omega, fun _ => ⟨x, hx0, hwd, hs', Or.inr ⟨htb, hq, hx, ?_⟩⟩⟩
      rcases hyz' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hyz
      · exact Or.inr hyz

/-! ### The cubic anomaly of antisymmetric powers -/

/-- **Weighing subsets one element at a time.** Write `σ_S = ∑_{i ∈ S} h i`. The sum of `σ_S · g S` over the subsets
`S` of `U` with `k` elements can be taken element by element: the subsets with `k` elements that contain `i` are all
of them except the subsets with `k` elements of `U` without `i`. -/
private theorem sum_powersetCard_mul {ι : Type*} [DecidableEq ι] (h : ι → ℚ) (g : Finset ι → ℚ) (U : Finset ι)
    (k : ℕ) :
    ∑ S ∈ U.powersetCard k, (∑ i ∈ S, h i) * g S =
      ∑ i ∈ U, h i * (∑ S ∈ U.powersetCard k, g S - ∑ S ∈ (U.erase i).powersetCard k, g S) := by
  have hsplit : ∀ i : ι, (U.powersetCard k).filter (fun S => ¬ i ∈ S) = (U.erase i).powersetCard k := by
    intro i
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hSU, hSk⟩, hiS⟩
      exact ⟨fun x hx => Finset.mem_erase.2 ⟨fun e => hiS (e ▸ hx), hSU hx⟩, hSk⟩
    · rintro ⟨hSU, hSk⟩
      exact ⟨⟨fun x hx => (Finset.mem_erase.1 (hSU hx)).2, hSk⟩, fun hiS => (Finset.mem_erase.1 (hSU hiS)).1 rfl⟩
  calc ∑ S ∈ U.powersetCard k, (∑ i ∈ S, h i) * g S
      = ∑ S ∈ U.powersetCard k, ∑ i ∈ S, h i * g S :=
        Finset.sum_congr rfl fun S _ => Finset.sum_mul _ _ _
    _ = ∑ i ∈ U, ∑ S ∈ (U.powersetCard k).filter (fun S => i ∈ S), h i * g S := by
        refine Finset.sum_comm' fun S i => ?_
        constructor
        · rintro ⟨hS, hiS⟩
          exact ⟨Finset.mem_filter.2 ⟨hS, hiS⟩, (Finset.mem_powersetCard.1 hS).1 hiS⟩
        · rintro ⟨hS, -⟩
          exact Finset.mem_filter.1 hS
    _ = ∑ i ∈ U, h i * (∑ S ∈ U.powersetCard k, g S - ∑ S ∈ (U.erase i).powersetCard k, g S) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have e1 : ∑ S ∈ (U.powersetCard k).filter (fun S => i ∈ S), h i * g S =
            h i * ∑ S ∈ (U.powersetCard k).filter (fun S => i ∈ S), g S := (Finset.mul_sum _ _ _).symm
        have e2 : ∑ S ∈ (U.powersetCard k).filter (fun S => i ∈ S), g S +
            ∑ S ∈ (U.erase i).powersetCard k, g S = ∑ S ∈ U.powersetCard k, g S := by
          rw [← hsplit i]
          exact Finset.sum_filter_add_sum_filter_not (U.powersetCard k) (fun S => i ∈ S) g
        linear_combination e1 + h i * e2

/-- The sum of two weighted functions is the weighted sum of their two sums. -/
private theorem sum_two_weighted {ι : Type*} (U : Finset ι) (a b : ℚ) (f g : ι → ℚ) :
    ∑ i ∈ U, (a * f i + b * g i) = a * ∑ i ∈ U, f i + b * ∑ i ∈ U, g i := by
  have e1 : ∑ i ∈ U, a * f i = a * ∑ i ∈ U, f i := (Finset.mul_sum _ _ _).symm
  have e2 : ∑ i ∈ U, b * g i = b * ∑ i ∈ U, g i := (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_add_distrib]
  linear_combination e1 + e2

/-- First moment of the subset sums `σ_S` over the subsets of `U` with `k` elements. With `n = |U|` and `p₁ = ∑ h` it
is `(C(n, k) − C(n − 1, k)) p₁`, for every `n` and `k`. Here and below `n − 1`, `n − 2` and `n − 3` are differences of
natural numbers, so `0 − 1 = 0`. -/
private theorem wedge_moment_one {ι : Type*} [DecidableEq ι] (h : ι → ℚ) (U : Finset ι) (k : ℕ) :
    ∑ S ∈ U.powersetCard k, ∑ i ∈ S, h i =
      ((U.card.choose k : ℚ) - (U.card - 1).choose k) * ∑ i ∈ U, h i := by
  have hc : ∀ V : Finset ι, ∑ _S ∈ V.powersetCard k, (1 : ℚ) = (V.card.choose k : ℚ) := by
    intro V
    rw [Finset.sum_const, Finset.card_powersetCard]
    exact nsmul_one _
  calc ∑ S ∈ U.powersetCard k, ∑ i ∈ S, h i
      = ∑ S ∈ U.powersetCard k, (∑ i ∈ S, h i) * 1 :=
        Finset.sum_congr rfl fun S _ => by ring
    _ = ∑ i ∈ U, h i * (∑ _S ∈ U.powersetCard k, (1 : ℚ) - ∑ _S ∈ (U.erase i).powersetCard k, (1 : ℚ)) :=
        sum_powersetCard_mul h (fun _ => 1) U k
    _ = ∑ i ∈ U, ((U.card.choose k : ℚ) - (U.card - 1).choose k) * h i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hc U, hc (U.erase i), Finset.card_erase_of_mem hi]
        ring
    _ = ((U.card.choose k : ℚ) - (U.card - 1).choose k) * ∑ i ∈ U, h i :=
        (Finset.mul_sum _ _ _).symm

/-- Second moment of the same subset sums: with `p₂ = ∑ h²` it is
`(C(n, k) − 2 C(n − 1, k) + C(n − 2, k)) p₁² + (C(n − 1, k) − C(n − 2, k)) p₂`, for every `n` and `k`. -/
private theorem wedge_moment_two {ι : Type*} [DecidableEq ι] (h : ι → ℚ) (U : Finset ι) (k : ℕ) :
    ∑ S ∈ U.powersetCard k, (∑ i ∈ S, h i) ^ 2 =
      ((U.card.choose k : ℚ) - 2 * (U.card - 1).choose k + (U.card - 2).choose k) * (∑ i ∈ U, h i) ^ 2 +
        (((U.card - 1).choose k : ℚ) - (U.card - 2).choose k) * ∑ i ∈ U, h i ^ 2 := by
  calc ∑ S ∈ U.powersetCard k, (∑ i ∈ S, h i) ^ 2
      = ∑ S ∈ U.powersetCard k, (∑ i ∈ S, h i) * ∑ i ∈ S, h i :=
        Finset.sum_congr rfl fun S _ => by ring
    _ = ∑ i ∈ U, h i * (∑ S ∈ U.powersetCard k, ∑ j ∈ S, h j -
          ∑ S ∈ (U.erase i).powersetCard k, ∑ j ∈ S, h j) :=
        sum_powersetCard_mul h (fun S => ∑ j ∈ S, h j) U k
    _ = ∑ i ∈ U, (((U.card.choose k : ℚ) - 2 * (U.card - 1).choose k + (U.card - 2).choose k) *
          (∑ j ∈ U, h j) * h i + (((U.card - 1).choose k : ℚ) - (U.card - 2).choose k) * h i ^ 2) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have c1 : (U.erase i).card = U.card - 1 := Finset.card_erase_of_mem hi
        have c2 : (U.erase i).card - 1 = U.card - 2 := by omega
        have s1 : ∑ j ∈ U.erase i, h j = ∑ j ∈ U, h j - h i := by
          have e : h i + ∑ j ∈ U.erase i, h j = ∑ j ∈ U, h j := Finset.add_sum_erase U h hi
          linear_combination e
        rw [wedge_moment_one h U k, wedge_moment_one h (U.erase i) k, c2, c1, s1]
        ring
    _ = ((U.card.choose k : ℚ) - 2 * (U.card - 1).choose k + (U.card - 2).choose k) * (∑ j ∈ U, h j) *
          ∑ i ∈ U, h i + (((U.card - 1).choose k : ℚ) - (U.card - 2).choose k) * ∑ i ∈ U, h i ^ 2 :=
        sum_two_weighted U _ _ h (fun i => h i ^ 2)
    _ = ((U.card.choose k : ℚ) - 2 * (U.card - 1).choose k + (U.card - 2).choose k) * (∑ i ∈ U, h i) ^ 2 +
          (((U.card - 1).choose k : ℚ) - (U.card - 2).choose k) * ∑ i ∈ U, h i ^ 2 := by
        ring

/-- Third moment of the same subset sums when `∑ h = 0`: with `p₃ = ∑ h³` it is
`(3 C(n − 2, k) − C(n − 1, k) − 2 C(n − 3, k)) p₃`, for every `n` and `k`. -/
private theorem wedge_moment_three {ι : Type*} [DecidableEq ι] (h : ι → ℚ) {U : Finset ι}
    (h0 : ∑ i ∈ U, h i = 0) (k : ℕ) :
    ∑ S ∈ U.powersetCard k, (∑ i ∈ S, h i) ^ 3 =
      (3 * ((U.card - 2).choose k : ℚ) - (U.card - 1).choose k - 2 * (U.card - 3).choose k) *
        ∑ i ∈ U, h i ^ 3 := by
  calc ∑ S ∈ U.powersetCard k, (∑ i ∈ S, h i) ^ 3
      = ∑ S ∈ U.powersetCard k, (∑ i ∈ S, h i) * (∑ i ∈ S, h i) ^ 2 :=
        Finset.sum_congr rfl fun S _ => by ring
    _ = ∑ i ∈ U, h i * (∑ S ∈ U.powersetCard k, (∑ j ∈ S, h j) ^ 2 -
          ∑ S ∈ (U.erase i).powersetCard k, (∑ j ∈ S, h j) ^ 2) :=
        sum_powersetCard_mul h (fun S => (∑ j ∈ S, h j) ^ 2) U k
    _ = ∑ i ∈ U, ((((U.card - 1).choose k : ℚ) - 2 * (U.card - 2).choose k + (U.card - 3).choose k) *
          (∑ j ∈ U, h j ^ 2) * h i +
          (3 * ((U.card - 2).choose k : ℚ) - (U.card - 1).choose k - 2 * (U.card - 3).choose k) * h i ^ 3) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have c1 : (U.erase i).card = U.card - 1 := Finset.card_erase_of_mem hi
        have c2 : (U.erase i).card - 1 = U.card - 2 := by omega
        have c3 : (U.erase i).card - 2 = U.card - 3 := by omega
        have s1 : ∑ j ∈ U.erase i, h j = -h i := by
          have e : h i + ∑ j ∈ U.erase i, h j = ∑ j ∈ U, h j := Finset.add_sum_erase U h hi
          linear_combination e + h0
        have s2 : ∑ j ∈ U.erase i, h j ^ 2 = ∑ j ∈ U, h j ^ 2 - h i ^ 2 := by
          have e : h i ^ 2 + ∑ j ∈ U.erase i, h j ^ 2 = ∑ j ∈ U, h j ^ 2 :=
            Finset.add_sum_erase U (fun j => h j ^ 2) hi
          linear_combination e
        rw [wedge_moment_two h U k, wedge_moment_two h (U.erase i) k, c2, c3, c1, s1, s2, h0]
        ring
    _ = (((U.card - 1).choose k : ℚ) - 2 * (U.card - 2).choose k + (U.card - 3).choose k) * (∑ j ∈ U, h j ^ 2) *
          ∑ i ∈ U, h i + (3 * ((U.card - 2).choose k : ℚ) - (U.card - 1).choose k - 2 * (U.card - 3).choose k) *
            ∑ i ∈ U, h i ^ 3 :=
        sum_two_weighted U _ _ h (fun i => h i ^ 3)
    _ = (3 * ((U.card - 2).choose k : ℚ) - (U.card - 1).choose k - 2 * (U.card - 3).choose k) *
          ∑ i ∈ U, h i ^ 3 := by
        rw [h0]
        ring

/-- **The cubic anomaly of an antisymmetric power, in one formula.** For `n = |U| = m + 3`, `∑ h = 0` and `k = j + 1`,
the sum of the cubes of the subset sums `σ_S = ∑_{i ∈ S} h i` over the subsets `S` of `U` with `k` elements is
`2 C(n − 3, k − 1) − C(n − 2, k − 1)` times `∑ h³`. This is the coefficient of `wedge_anomaly`, written so that it holds
for every `k ≥ 1` without separate small cases. -/
theorem wedge_anomaly_succ {ι : Type*} [DecidableEq ι] (h : ι → ℚ) {U : Finset ι} {m : ℕ} (hU : U.card = m + 3)
    (h0 : ∑ i ∈ U, h i = 0) (j : ℕ) :
    ∑ S ∈ U.powersetCard (j + 1), (∑ i ∈ S, h i) ^ 3 =
      (2 * (m.choose j : ℚ) - (m + 1).choose j) * ∑ i ∈ U, h i ^ 3 := by
  have c1 : U.card - 1 = m + 2 := by omega
  have c2 : U.card - 2 = m + 1 := by omega
  have c3 : U.card - 3 = m := by omega
  have q1 : (m + 1).choose (j + 1) = m.choose j + m.choose (j + 1) := Nat.choose_succ_succ' m j
  have q2 : (m + 2).choose (j + 1) = (m + 1).choose j + (m + 1).choose (j + 1) :=
    Nat.choose_succ_succ' (m + 1) j
  rw [wedge_moment_three h h0 (j + 1), c1, c2, c3, q2, q1]
  push_cast
  ring

/-- **The cubic anomaly of antisymmetric powers.** Let `h` be a charge matrix of `SU(n)` in diagonal form with
rational entries, so `∑ h = 0`, with `n = |U| = m + 3 ≥ 3`. The weights of the `k`-th antisymmetric power `Λ^k ℂⁿ`
along `h` are the sums `σ_S = ∑_{i ∈ S} h i` over the subsets `S` with `k` elements, and the sum of their cubes is the
cubic anomaly of one left-handed multiplet in `Λ^k ℂⁿ` along `h` (textbook, not formalised). It is the cubic anomaly
`∑ h³` of `ℂⁿ` itself times `C(n − 1, k − 1) − 3 C(n − 2, k − 2) + 2 C(n − 3, k − 3)`, where a binomial with a negative
lower entry counts as `0`: the coefficient is `1` for `k = 1`, `n − 4` for `k = 2`, and the full expression for
`k = j + 3`. -/
theorem wedge_anomaly {ι : Type*} [DecidableEq ι] (h : ι → ℚ) {U : Finset ι} {m : ℕ} (hU : U.card = m + 3)
    (h0 : ∑ i ∈ U, h i = 0) :
    ∑ S ∈ U.powersetCard 1, (∑ i ∈ S, h i) ^ 3 = ∑ i ∈ U, h i ^ 3 ∧
      ∑ S ∈ U.powersetCard 2, (∑ i ∈ S, h i) ^ 3 = ((U.card : ℚ) - 4) * ∑ i ∈ U, h i ^ 3 ∧
      ∀ j : ℕ, ∑ S ∈ U.powersetCard (j + 3), (∑ i ∈ S, h i) ^ 3 =
        (((m + 2).choose (j + 2) : ℚ) - 3 * (m + 1).choose (j + 1) + 2 * m.choose j) * ∑ i ∈ U, h i ^ 3 := by
  refine ⟨?_, ?_, fun j => ?_⟩
  · have e : ∑ S ∈ U.powersetCard 1, (∑ i ∈ S, h i) ^ 3 =
        (2 * (m.choose 0 : ℚ) - (m + 1).choose 0) * ∑ i ∈ U, h i ^ 3 := wedge_anomaly_succ h hU h0 0
    rw [Nat.choose_zero_right, Nat.choose_zero_right, Nat.cast_one] at e
    linear_combination e
  · have e : ∑ S ∈ U.powersetCard 2, (∑ i ∈ S, h i) ^ 3 =
        (2 * (m.choose 1 : ℚ) - (m + 1).choose 1) * ∑ i ∈ U, h i ^ 3 := wedge_anomaly_succ h hU h0 1
    rw [e, Nat.choose_one_right, Nat.choose_one_right, hU]
    push_cast
    ring
  · have e : ∑ S ∈ U.powersetCard (j + 3), (∑ i ∈ S, h i) ^ 3 =
        (2 * (m.choose (j + 2) : ℚ) - (m + 1).choose (j + 2)) * ∑ i ∈ U, h i ^ 3 :=
      wedge_anomaly_succ h hU h0 (j + 2)
    have q1 : (m + 1).choose (j + 1) = m.choose j + m.choose (j + 1) := Nat.choose_succ_succ' m j
    have q2 : (m + 1).choose (j + 2) = m.choose (j + 1) + m.choose (j + 2) := Nat.choose_succ_succ' m (j + 1)
    have q3 : (m + 2).choose (j + 2) = (m + 1).choose (j + 1) + (m + 1).choose (j + 2) :=
      Nat.choose_succ_succ' (m + 1) (j + 1)
    rw [e, q3, q2, q1]
    push_cast
    ring

/-- **The cubic anomaly changes sign from `Λ^k ℂⁿ` to `Λ^(n − k) ℂⁿ`.** If `∑ h = 0`, the sum of `h` over a subset is
minus the sum over the remaining elements, so for `j + k = n = |U|` the sums of the cubes over the subsets with `j` and
with `k` elements are opposite. No lower bound on `n` is needed. -/
theorem wedge_anomaly_compl {ι : Type*} [DecidableEq ι] (h : ι → ℚ) {U : Finset ι} (h0 : ∑ i ∈ U, h i = 0)
    {j k : ℕ} (hjk : j + k = U.card) :
    ∑ S ∈ U.powersetCard j, (∑ i ∈ S, h i) ^ 3 = -∑ S ∈ U.powersetCard k, (∑ i ∈ S, h i) ^ 3 := by
  have hmem : ∀ a b : ℕ, a + b = U.card → ∀ S ∈ U.powersetCard a, U \ S ∈ U.powersetCard b := by
    intro a b hab S hS
    obtain ⟨hSU, hSa⟩ := Finset.mem_powersetCard.1 hS
    refine Finset.mem_powersetCard.2 ⟨Finset.sdiff_subset, ?_⟩
    have h1 := Finset.card_sdiff_of_subset hSU
    omega
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nbij' (fun S => U \ S) (fun S => U \ S) (hmem j k hjk) (hmem k j (by omega)) ?_ ?_ ?_
  · intro S hS
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.1 hS).1
  · intro S hS
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.1 hS).1
  · intro S hS
    have hs := Finset.sum_sdiff (Finset.mem_powersetCard.1 hS).1 (f := h)
    have e : ∑ i ∈ U \ S, h i = -∑ i ∈ S, h i := by linear_combination hs + h0
    show (∑ i ∈ S, h i) ^ 3 = -(∑ i ∈ U \ S, h i) ^ 3
    rw [e]
    ring

/-- **The coefficient changes sign under `k ↦ n − k`.** Take `n = m + 3`, `k = j + 1` and `n − k = l + 1`, so
`j + l = m + 1`. Then the coefficients `2 C(n − 3, k − 1) − C(n − 2, k − 1)` of `wedge_anomaly_succ` for `Λ^k ℂⁿ` and
for `Λ^(n − k) ℂⁿ` are opposite. -/
theorem wedge_coefficient_compl {m j l : ℕ} (hjl : j + l = m + 1) :
    2 * (m.choose j : ℚ) - (m + 1).choose j = -(2 * (m.choose l : ℚ) - (m + 1).choose l) := by
  have key : ∀ a b : ℕ, a + b = m + 1 → (m + 1).choose a = m.choose a + m.choose b := by
    intro a b hab
    by_cases ha : a = 0
    · subst ha
      have p1 : (m + 1).choose 0 = 1 := Nat.choose_zero_right (m + 1)
      have p2 : m.choose 0 = 1 := Nat.choose_zero_right m
      have p3 : m.choose b = 0 := Nat.choose_eq_zero_of_lt (by omega)
      omega
    · obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
      have p1 : (m + 1).choose (i + 1) = m.choose i + m.choose (i + 1) := Nat.choose_succ_succ' m i
      have p2 : m.choose (m - i) = m.choose i := Nat.choose_symm (by omega)
      have p3 : m - i = b := by omega
      rw [p3] at p2
      omega
  rw [key j l hjl, key l j (by omega)]
  push_cast
  ring

/-- **Antisymmetric powers have no mixed anomaly with gravity.** That anomaly is the sum of the charges (textbook, not
formalised). If `∑ h = 0`, the sums of `h` over the subsets of `U` with `k` elements, the charges of `Λ^k ℂⁿ` along a
traceless diagonal `h`, add up to `0`, for every `k`. -/
theorem wedge_gravity {ι : Type*} [DecidableEq ι] (h : ι → ℚ) {U : Finset ι} (h0 : ∑ i ∈ U, h i = 0) (k : ℕ) :
    ∑ S ∈ U.powersetCard k, ∑ i ∈ S, h i = 0 := by
  rw [wedge_moment_one h U k, h0, mul_zero]

/-! ### The smallest chiral matter in antisymmetric powers, and the fewest force carriers -/

/-- The cubic anomaly coefficient of the `k`-th antisymmetric power `Λᵏ` of `ℂⁿ`, `1 ≤ k ≤ n − 1`, by the textbook
formula `C(n−1, k−1) − 3 C(n−2, k−2) + 2 C(n−3, k−3)`, where a binomial with a negative lower entry is `0`: it is `1`
for `k = 1` and `n − 4` for `k = 2`. For numbers `h₁, …, hₙ` with sum `0`, the sum of `(∑_{i ∈ S} hᵢ)³` over all sets
`S` of `k` indices is this number times `∑ hᵢ³` (`wedgeAnomaly_sum_cubes`). The value `0` at `k = 0` is not used. -/
def wedgeAnomaly (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => (n : ℤ) - 4
  | k + 3 => ((n - 1).choose (k + 2) : ℤ) - 3 * ((n - 2).choose (k + 1) : ℤ) + 2 * ((n - 3).choose k : ℤ)

/-- **`wedgeAnomaly n k` is the cubic anomaly of `Λ^k ℂⁿ`.** For `n = |U| ≥ 3`, `∑ h = 0` and `k ≥ 1`, the sum of the
cubes of the subset sums `∑_{i ∈ S} h i` over the subsets `S` of `U` with `k` elements is `wedgeAnomaly n k` times
`∑ h³`. So the formula in the definition of `wedgeAnomaly` is proved here and not only cited. -/
theorem wedgeAnomaly_sum_cubes {ι : Type*} [DecidableEq ι] (h : ι → ℚ) {U : Finset ι} (hU : 3 ≤ U.card)
    (h0 : ∑ i ∈ U, h i = 0) {k : ℕ} (hk : 1 ≤ k) :
    ∑ S ∈ U.powersetCard k, (∑ i ∈ S, h i) ^ 3 = (wedgeAnomaly U.card k : ℚ) * ∑ i ∈ U, h i ^ 3 := by
  obtain ⟨m, hm⟩ : ∃ m, U.card = m + 3 := ⟨U.card - 3, by omega⟩
  obtain ⟨e1, e2, e3⟩ := wedge_anomaly h hm h0
  rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
  · have e : wedgeAnomaly U.card 1 = 1 := rfl
    rw [e1, e, Int.cast_one, one_mul]
  · have e : wedgeAnomaly U.card 2 = (U.card : ℤ) - 4 := rfl
    have e' := congrArg (Int.cast : ℤ → ℚ) e
    push_cast at e'
    rw [e2]
    linear_combination -(∑ i ∈ U, h i ^ 3) * e'
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have c1 : U.card - 1 = m + 2 := by omega
    have c2 : U.card - 2 = m + 1 := by omega
    have c3 : U.card - 3 = m := by omega
    have e : wedgeAnomaly U.card (j + 3) = ((U.card - 1).choose (j + 2) : ℤ) -
        3 * ((U.card - 2).choose (j + 1) : ℤ) + 2 * ((U.card - 3).choose j : ℤ) := rfl
    rw [c1, c2, c3] at e
    have e' := congrArg (Int.cast : ℤ → ℚ) e
    push_cast at e'
    rw [e3 j]
    linear_combination -(∑ i ∈ U, h i ^ 3) * e'

/-- For `n = m + 4` the last power `Λⁿ⁻¹` has the anomaly coefficient `−1`. -/
private theorem wedgeAnomaly_top (m : ℕ) : wedgeAnomaly (m + 4) (m + 3) = -1 := by
  have e : wedgeAnomaly (m + 4) (m + 3) = ((m + 4 - 1).choose (m + 2) : ℤ) -
      3 * ((m + 4 - 2).choose (m + 1) : ℤ) + 2 * ((m + 4 - 3).choose m : ℤ) := rfl
  rw [e, show m + 4 - 1 = m + 2 + 1 by omega, show m + 4 - 2 = m + 1 + 1 by omega, show m + 4 - 3 = m + 1 by omega,
    Nat.choose_succ_self_right (m + 2), Nat.choose_succ_self_right (m + 1), Nat.choose_succ_self_right m]
  push_cast
  ring

/-- The sum over `1 ≤ k < 3`, written out; the next three theorems do the same for `4`, `5` and `6`. -/
private theorem sum_Ico_one_three {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ Finset.Ico 1 3, f k = f 1 + f 2 := by
  have h1 : ∑ k ∈ Finset.Ico 1 1, f k = 0 := by simp
  have h2 : ∑ k ∈ Finset.Ico 1 2, f k = (∑ k ∈ Finset.Ico 1 1, f k) + f 1 := Finset.sum_Ico_succ_top (by omega) f
  have h3 : ∑ k ∈ Finset.Ico 1 3, f k = (∑ k ∈ Finset.Ico 1 2, f k) + f 2 := Finset.sum_Ico_succ_top (by omega) f
  rw [h3, h2, h1, zero_add]

private theorem sum_Ico_one_four {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ Finset.Ico 1 4, f k = f 1 + f 2 + f 3 := by
  have h : ∑ k ∈ Finset.Ico 1 4, f k = (∑ k ∈ Finset.Ico 1 3, f k) + f 3 := Finset.sum_Ico_succ_top (by omega) f
  rw [h, sum_Ico_one_three f]

private theorem sum_Ico_one_five {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ Finset.Ico 1 5, f k = f 1 + f 2 + f 3 + f 4 := by
  have h : ∑ k ∈ Finset.Ico 1 5, f k = (∑ k ∈ Finset.Ico 1 4, f k) + f 4 := Finset.sum_Ico_succ_top (by omega) f
  rw [h, sum_Ico_one_four f]

private theorem sum_Ico_one_six {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ Finset.Ico 1 6, f k = f 1 + f 2 + f 3 + f 4 + f 5 := by
  have h : ∑ k ∈ Finset.Ico 1 6, f k = (∑ k ∈ Finset.Ico 1 5, f k) + f 5 := Finset.sum_Ico_succ_top (by omega) f
  rw [h, sum_Ico_one_five f]

/-- For `n ≥ 7` every `Λᵏ` with `2 ≤ k ≤ n − 2` has dimension at least `21 = C(7, 2)`. -/
private theorem twentyone_le_choose {n : ℕ} (hn : 7 ≤ n) : ∀ k : ℕ, 2 ≤ k → k + 2 ≤ n → 21 ≤ n.choose k := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro k h1 h2
    rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl <;> decide
  | succ n hn ih =>
    intro k h1 h2
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.choose_succ_succ']
    rcases Nat.lt_or_ge (j + 2) n with h | h
    · have h3 := ih (j + 1) h1 (by omega)
      omega
    · have h3 := ih j (by omega) (by omega)
      omega

/-- For `n ≥ 4` a chiral anomaly-free content holds some `Λᵏ` with `2 ≤ k ≤ n − 2`: without one the anomaly equation
reads `c 1 = c (n − 1)`, and the content is not chiral. -/
private theorem exists_middle {n : ℕ} (hn : 4 ≤ n) {c : ℕ → ℕ} (hc : ∃ k ∈ Finset.Ico 1 n, c k ≠ c (n - k))
    (ha : ∑ k ∈ Finset.Ico 1 n, (c k : ℤ) * wedgeAnomaly n k = 0) : ∃ k, 2 ≤ k ∧ k + 2 ≤ n ∧ c k ≠ 0 := by
  by_contra hcon
  have h0 : ∀ k : ℕ, 2 ≤ k → k + 2 ≤ n → c k = 0 := by
    intro k h1 h2
    by_contra h3
    exact hcon ⟨k, h1, h2, h3⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hs : ∑ k ∈ Finset.Ico 1 (m + 4), (c k : ℤ) * wedgeAnomaly (m + 4) k =
      (c 1 : ℤ) * wedgeAnomaly (m + 4) 1 + (c (m + 3) : ℤ) * wedgeAnomaly (m + 4) (m + 3) := by
    refine Finset.sum_eq_add 1 (m + 3) (by omega) ?_ ?_ ?_
    · intro k hk hk'
      rw [Finset.mem_Ico] at hk
      rw [h0 k (by omega) (by omega), Nat.cast_zero, zero_mul]
    · intro h
      exact (h (Finset.mem_Ico.2 ⟨by omega, by omega⟩)).elim
    · intro h
      exact (h (Finset.mem_Ico.2 ⟨by omega, by omega⟩)).elim
  rw [hs, wedgeAnomaly_top m, show wedgeAnomaly (m + 4) 1 = 1 from rfl] at ha
  have h1 : c 1 = c (m + 3) := by omega
  obtain ⟨k, hk, hne⟩ := hc
  rw [Finset.mem_Ico] at hk
  rcases (by omega : k = 1 ∨ k = m + 3 ∨ (2 ≤ k ∧ k + 2 ≤ m + 4)) with rfl | rfl | ⟨h2, h3⟩
  · rw [show m + 4 - 1 = m + 3 by omega] at hne
    exact hne h1
  · rw [show m + 4 - (m + 3) = 1 by omega] at hne
    exact hne h1.symm
  · exact hne ((h0 k h2 h3).trans (h0 (m + 4 - k) (by omega) (by omega)).symm)

/-- **The smallest chiral anomaly-free matter in antisymmetric powers has fifteen Weyl fermions.** For the group `SU(n)`
let `c k` be the number of left-handed multiplets in `Λᵏ` of `ℂⁿ`, `1 ≤ k ≤ n − 1`. The dual of `Λᵏ` is `Λⁿ⁻ᵏ`, so the
content is chiral, not equivalent to its conjugate, when `c k ≠ c (n − k)` for some `k`; its cubic anomaly vanishes
when `∑ c k · wedgeAnomaly n k = 0`; it has `∑ c k · C(n, k)` Weyl fermions. For every `n` a chiral anomaly-free
content has at least fifteen, and it has fifteen exactly for `n = 5` with one `Λ²` and one `Λ⁴` (`10 + 5̄`, one
Standard Model family by `wedge_content`) or with one `Λ¹` and one `Λ³`, the mirror image. That such a content exists
is `antisymmetric_matter_attained`. Other simple groups and other representations are not treated here. -/
theorem antisymmetric_matter {n : ℕ} {c : ℕ → ℕ} (hc : ∃ k ∈ Finset.Ico 1 n, c k ≠ c (n - k))
    (ha : ∑ k ∈ Finset.Ico 1 n, (c k : ℤ) * wedgeAnomaly n k = 0) :
    15 ≤ ∑ k ∈ Finset.Ico 1 n, c k * n.choose k ∧
      (∑ k ∈ Finset.Ico 1 n, c k * n.choose k = 15 ↔
        n = 5 ∧ ((c 1 = 0 ∧ c 2 = 1 ∧ c 3 = 0 ∧ c 4 = 1) ∨ (c 1 = 1 ∧ c 2 = 0 ∧ c 3 = 1 ∧ c 4 = 0))) := by
  rcases Nat.lt_or_ge n 7 with h7 | h7
  · obtain ⟨k, hk, hne⟩ := hc
    rw [Finset.mem_Ico] at hk
    rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6) with rfl | rfl | rfl | rfl | rfl
    · obtain rfl : k = 1 := by omega
      exact (hne rfl).elim
    · have h : c 1 ≠ c 2 := by
        rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
        · exact hne
        · exact Ne.symm hne
      rw [sum_Ico_one_three, show wedgeAnomaly 3 1 = 1 by decide, show wedgeAnomaly 3 2 = -1 by decide] at ha
      exact (h (by omega)).elim
    · have h : c 1 ≠ c 3 := by
        rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
        · exact hne
        · exact (hne rfl).elim
        · exact Ne.symm hne
      rw [sum_Ico_one_four, show wedgeAnomaly 4 1 = 1 by decide, show wedgeAnomaly 4 2 = 0 by decide,
        show wedgeAnomaly 4 3 = -1 by decide] at ha
      exact (h (by omega)).elim
    · have h : c 1 ≠ c 4 ∨ c 2 ≠ c 3 := by
        rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl
        · exact Or.inl hne
        · exact Or.inr hne
        · exact Or.inr (Ne.symm hne)
        · exact Or.inl (Ne.symm hne)
      rw [sum_Ico_one_five, show wedgeAnomaly 5 1 = 1 by decide, show wedgeAnomaly 5 2 = 1 by decide,
        show wedgeAnomaly 5 3 = -1 by decide, show wedgeAnomaly 5 4 = -1 by decide] at ha
      rw [sum_Ico_one_five, show Nat.choose 5 1 = 5 by decide, show Nat.choose 5 2 = 10 by decide,
        show Nat.choose 5 3 = 10 by decide, show Nat.choose 5 4 = 5 by decide]
      refine ⟨by omega, ⟨fun h15 => ⟨rfl, ?_⟩, fun h5 => by omega⟩⟩
      rcases Nat.lt_or_ge (c 1) (c 4) with h14 | h14
      · exact Or.inl ⟨by omega, by omega, by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega, by omega, by omega⟩
    · have h : c 1 ≠ c 5 ∨ c 2 ≠ c 4 := by
        rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl hne
        · exact Or.inr hne
        · exact (hne rfl).elim
        · exact Or.inr (Ne.symm hne)
        · exact Or.inl (Ne.symm hne)
      rw [sum_Ico_one_six, show wedgeAnomaly 6 1 = 1 by decide, show wedgeAnomaly 6 2 = 2 by decide,
        show wedgeAnomaly 6 3 = 0 by decide, show wedgeAnomaly 6 4 = -2 by decide,
        show wedgeAnomaly 6 5 = -1 by decide] at ha
      rw [sum_Ico_one_six, show Nat.choose 6 1 = 6 by decide, show Nat.choose 6 2 = 15 by decide,
        show Nat.choose 6 3 = 20 by decide, show Nat.choose 6 4 = 15 by decide, show Nat.choose 6 5 = 6 by decide]
      have h27 : 27 ≤ c 1 * 6 + c 2 * 15 + c 3 * 20 + c 4 * 15 + c 5 * 6 := by omega
      exact ⟨by omega, ⟨fun h15 => absurd h15 (by omega), fun h5 => absurd h5.1 (by decide)⟩⟩
  · obtain ⟨k, h2, h3, h0⟩ := exists_middle (by omega) hc ha
    have h1 : c k * n.choose k ≤ ∑ j ∈ Finset.Ico 1 n, c j * n.choose j :=
      Finset.single_le_sum (f := fun j => c j * n.choose j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
    have h21 : 21 ≤ ∑ j ∈ Finset.Ico 1 n, c j * n.choose j :=
      calc 21 ≤ n.choose k := twentyone_le_choose h7 k h2 h3
        _ ≤ c k * n.choose k := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
        _ ≤ ∑ j ∈ Finset.Ico 1 n, c j * n.choose j := h1
    exact ⟨by omega, ⟨fun h15 => absurd h15 (by omega), fun h5 => absurd h5.1 (by omega)⟩⟩

/-- **The bound is attained.** For `n = 5` there is a chiral anomaly-free content with fifteen Weyl fermions; the proof
takes one `Λ²` and one `Λ⁴`. So fifteen is the least number in `antisymmetric_matter`. -/
theorem antisymmetric_matter_attained : ∃ c : ℕ → ℕ, (∃ k ∈ Finset.Ico 1 5, c k ≠ c (5 - k)) ∧
    ∑ k ∈ Finset.Ico 1 5, (c k : ℤ) * wedgeAnomaly 5 k = 0 ∧
      ∑ k ∈ Finset.Ico 1 5, c k * Nat.choose 5 k = 15 := by
  refine ⟨fun k => if k = 2 ∨ k = 4 then 1 else 0, ⟨2, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by decide⟩, ?_, ?_⟩
  · rewrite [sum_Ico_one_five]
    decide
  · rewrite [sum_Ico_one_five]
    decide

/-- Of two pairs of numbers with the same sum, the outer pair has at least the sum of squares of the inner one. -/
private theorem sq_add_sq_le_of_outer {a b p q : ℕ} (hs : a + b = p + q) (hp : a ≤ p) (hq : a ≤ q) :
    p ^ 2 + q ^ 2 ≤ a ^ 2 + b ^ 2 := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hq
  obtain rfl : b = a + x + y := by omega
  calc (a + x) ^ 2 + (a + y) ^ 2 ≤ (a + x) ^ 2 + (a + y) ^ 2 + 2 * (x * y) := Nat.le_add_right _ _
    _ = a ^ 2 + (a + x + y) ^ 2 := by ring

/-- **The fewest force carriers.** The group `S(U(p) × U(q))` has dimension `p² + q² − 1`, the number of its force
carriers. For `p + q = 5` this is at least `12`, and `12` exactly for `{p, q} = {2, 3}`. In general, for a given sum
`p + q`, the number `p² + q²` is least exactly when `p` and `q` differ by at most one; and `p² + q² = 2pq + 1` exactly
when they differ by one. So the rule "smallest matter first, then fewest force carriers" gives, among the contents of
`antisymmetric_matter` and then among the groups `S(U(p) × U(q))` with `p + q = 5`, the group `S(U(3) × U(2))` with one
family (`wedge_content`) or its mirror image. The rule contains no number theory, and it was found after the answer was
known. Its second step compares two-block groups only: `S(U(2) × U(2) × U(1))` has `8` carriers. -/
theorem fewest_carriers (p q : ℕ) :
    (p + q = 5 → 12 ≤ p ^ 2 + q ^ 2 - 1 ∧ (p ^ 2 + q ^ 2 - 1 = 12 ↔ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2))) ∧
      ((∀ a b : ℕ, a + b = p + q → p ^ 2 + q ^ 2 ≤ a ^ 2 + b ^ 2) ↔ p ≤ q + 1 ∧ q ≤ p + 1) ∧
      (p ^ 2 + q ^ 2 = 2 * p * q + 1 ↔ p = q + 1 ∨ q = p + 1) := by
  refine ⟨fun h => ?_, ⟨fun h => ⟨?_, ?_⟩, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · have hp : p ≤ 5 := by omega
    obtain rfl : q = 5 - p := by omega
    interval_cases p <;> decide
  · by_contra hlt
    obtain ⟨d, rfl⟩ : ∃ d, p = q + 2 + d := ⟨p - (q + 2), by omega⟩
    have h1 := h (q + 1 + d) (q + 1) (by omega)
    have h2 : (q + 2 + d) ^ 2 + q ^ 2 = (q + 1 + d) ^ 2 + (q + 1) ^ 2 + (2 * d + 2) := by ring
    rw [h2] at h1
    exact absurd h1 (Nat.not_le.2 (Nat.lt_add_of_pos_right (by omega)))
  · by_contra hlt
    obtain ⟨d, rfl⟩ : ∃ d, q = p + 2 + d := ⟨q - (p + 2), by omega⟩
    have h1 := h (p + 1) (p + 1 + d) (by omega)
    have h2 : p ^ 2 + (p + 2 + d) ^ 2 = (p + 1) ^ 2 + (p + 1 + d) ^ 2 + (2 * d + 2) := by ring
    rw [h2] at h1
    exact absurd h1 (Nat.not_le.2 (Nat.lt_add_of_pos_right (by omega)))
  · rintro ⟨h1, h2⟩ a b hab
    rcases Nat.le_total a b with h | h
    · exact sq_add_sq_le_of_outer hab (by omega) (by omega)
    · calc p ^ 2 + q ^ 2 ≤ b ^ 2 + a ^ 2 := sq_add_sq_le_of_outer (by omega) (by omega) (by omega)
        _ = a ^ 2 + b ^ 2 := Nat.add_comm _ _
  · have hz : (p : ℤ) ^ 2 + (q : ℤ) ^ 2 = 2 * (p : ℤ) * (q : ℤ) + 1 := by exact_mod_cast h
    have key : ((p : ℤ) - q - 1) * ((p : ℤ) - q + 1) = 0 := by linear_combination hz
    rcases mul_eq_zero.1 key with h1 | h1
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rintro (rfl | rfl) <;> ring

/-- The weights of all multiplets of one kind of `SU(3) × SU(2)`: `w` lists the weights of the kind, each given by two
Dynkin labels of `SU(3)` and one of `SU(2)`, and `l` lists the values `6Y` of the multiplets. Each Weyl fermion gives
one entry, with its `6Y` in the last place. -/
def multipletWeights (w : List (ℤ × ℤ × ℤ)) (l : List ℤ) : List (ℤ × ℤ × ℤ × ℤ) :=
  l.flatMap fun y => w.map fun x => (x.1, x.2.1, x.2.2, y)

/-- The weights of a content, one for each Weyl fermion. The colour triplet has the weights `(1, 0), (−1, 1), (0, −1)`,
the antitriplet their negatives, and the weak doublet has `1, −1`. -/
def Content.weights (c : Content) : List (ℤ × ℤ × ℤ × ℤ) :=
  multipletWeights [(0, 0, 0)] c.s ++ multipletWeights [(0, 0, 1), (0, 0, -1)] c.d ++
    multipletWeights [(1, 0, 0), (-1, 1, 0), (0, -1, 0)] c.t ++
    multipletWeights [(-1, 0, 0), (1, -1, 0), (0, 1, 0)] c.tb ++
    multipletWeights [(1, 0, 1), (1, 0, -1), (-1, 1, 1), (-1, 1, -1), (0, -1, 1), (0, -1, -1)] c.q ++
    multipletWeights [(-1, 0, 1), (-1, 0, -1), (1, -1, 1), (1, -1, -1), (0, 1, 1), (0, 1, -1)] c.qb

/-- The five weights `e₀, …, e₄` of `ℂ⁵ = ℂ³ ⊕ ℂ²`, a colour triplet and a weak doublet, with the charge
`6Y = diag(−2, −2, −2, 3, 3)`, the powers of `s` in the map `(s, A, B) ↦ (s³A, s⁻²B)` of `lock_kernel`. -/
def fiveWeights : Fin 5 → ℤ × ℤ × ℤ × ℤ :=
  ![(1, 0, 0, -2), (-1, 1, 0, -2), (0, -1, 0, -2), (0, 0, 1, 3), (0, 0, -1, 3)]

/-- **The content `Λ² + Λ⁴` of `ℂ⁵` is one Standard Model family.** Split `ℂ⁵ = ℂ³ ⊕ ℂ²` with the charge
`6Y = diag(−2, −2, −2, 3, 3)` (`fiveWeights`). The ten sums `eᵢ + eⱼ`, `i < j`, are the weights of `Λ²`, and the five
negatives `−eᵢ` those of the dual of `ℂ⁵`, which has the weights of `Λ⁴` because the five `eᵢ` add up to `0`. Together
they are, with multiplicity, the weights of `smFamily`; by the charges, `u^c`, `Q` and `e^c` lie in `Λ²`, and `d^c` and
`L` in the dual. That weights with multiplicity determine a representation is textbook. -/
theorem wedge_content :
    (∑ i, fiveWeights i) = 0 ∧
      ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun x => x.1 < x.2).val.map
          (fun x => fiveWeights x.1 + fiveWeights x.2) +
        (Finset.univ : Finset (Fin 5)).val.map (fun i => -fiveWeights i) =
      (smFamily.weights : Multiset (ℤ × ℤ × ℤ × ℤ)) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ### Fifteen states from fractions -/

/-- Two finite index sets that both contain the support of `f` give the same sum. -/
private theorem sum_eq_of_support {β : Type*} [AddCommMonoid β] {s t : Finset (ℕ × ℕ)} {f : ℕ × ℕ → β}
    (hs : ∀ i, f i ≠ 0 → i ∈ s) (ht : ∀ i, f i ≠ 0 → i ∈ t) : ∑ i ∈ s, f i = ∑ i ∈ t, f i := by
  have h1 : ∑ i ∈ s, f i = ∑ i ∈ s ∪ t, f i :=
    Finset.sum_subset Finset.subset_union_left fun i _ hi => by
      by_contra h
      exact hi (hs i h)
  have h2 : ∑ i ∈ t, f i = ∑ i ∈ s ∪ t, f i :=
    Finset.sum_subset Finset.subset_union_right fun i _ hi => by
      by_contra h
      exact hi (ht i h)
  rw [h1, h2]

/-- The square of a common multiple of the denominators clears the sum of `m p³ / q²`. -/
private theorem cubes_cleared {t : Finset (ℕ × ℕ)} {m : ℕ × ℕ → ℤ} (L : ℕ)
    (h : ∀ i ∈ t, m i ≠ 0 → i.2 ≠ 0 ∧ i.2 ∣ L) :
    ∃ z : ℤ, (L : ℚ) ^ 2 * ∑ i ∈ t, (m i : ℚ) * (i.1 : ℚ) ^ 3 / (i.2 : ℚ) ^ 2 = z := by
  have hterm : ∀ i ∈ t, ∃ z : ℤ, (L : ℚ) ^ 2 * ((m i : ℚ) * (i.1 : ℚ) ^ 3 / (i.2 : ℚ) ^ 2) = z := by
    intro i hi
    by_cases hm : m i = 0
    · exact ⟨0, by simp [hm]⟩
    · obtain ⟨h0, k, hk⟩ := h i hi hm
      have hq : (i.2 : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr h0)
      refine ⟨m i * (i.1 : ℤ) ^ 3 * (k : ℤ) ^ 2, ?_⟩
      rw [hk]
      push_cast
      rw [← mul_div_assoc, div_eq_iff hq]
      ring
  choose! f hf using hterm
  refine ⟨∑ i ∈ t, f i, ?_⟩
  rw [Finset.mul_sum, Int.cast_sum]
  exact Finset.sum_congr rfl hf

/-- If one packet has denominator `q` and `L` is a common multiple of all the other denominators, then `q ∣ L`. -/
private theorem dvd_of_single {s : Finset (ℕ × ℕ)} {m : ℕ × ℕ → ℤ} {j : ℕ × ℕ} (L : ℕ) (hjs : j ∈ s)
    (hq : j.2 ≠ 0) (hco : j.1.Coprime j.2) (hj : m j = 1 ∨ m j = -1)
    (h3 : ∑ i ∈ s, (m i : ℚ) * (i.1 : ℚ) ^ 3 / (i.2 : ℚ) ^ 2 = 0)
    (h : ∀ i ∈ s.erase j, m i ≠ 0 → i.2 ≠ 0 ∧ i.2 ∣ L) : j.2 ∣ L := by
  obtain ⟨z, hz⟩ := cubes_cleared L h
  have e : (m j : ℚ) * (j.1 : ℚ) ^ 3 / (j.2 : ℚ) ^ 2 +
      ∑ i ∈ s.erase j, (m i : ℚ) * (i.1 : ℚ) ^ 3 / (i.2 : ℚ) ^ 2 = 0 := by
    refine Eq.trans ?_ h3
    exact Finset.add_sum_erase s (fun i => (m i : ℚ) * (i.1 : ℚ) ^ 3 / (i.2 : ℚ) ^ 2) hjs
  have hq' : (j.2 : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hq)
  have e1 : (m j : ℚ) * (j.1 : ℚ) ^ 3 =
      -(∑ i ∈ s.erase j, (m i : ℚ) * (i.1 : ℚ) ^ 3 / (i.2 : ℚ) ^ 2) * (j.2 : ℚ) ^ 2 :=
    (div_eq_iff hq').mp (eq_neg_of_add_eq_zero_left e)
  have e2 : (m j : ℚ) * (j.1 : ℚ) ^ 3 * (L : ℚ) ^ 2 = -(z : ℚ) * (j.2 : ℚ) ^ 2 := by
    rw [← hz]
    linear_combination (L : ℚ) ^ 2 * e1
  have e3 : m j * (j.1 : ℤ) ^ 3 * (L : ℤ) ^ 2 = -z * (j.2 : ℤ) ^ 2 := by exact_mod_cast e2
  have hd : (j.2 : ℤ) ^ 2 ∣ (j.1 : ℤ) ^ 3 * (L : ℤ) ^ 2 := by
    rcases hj with hj | hj
    · rw [hj] at e3
      exact ⟨-z, by linear_combination e3⟩
    · rw [hj] at e3
      exact ⟨z, by linear_combination (-1 : ℤ) * e3⟩
  have hd' : j.2 ^ 2 ∣ j.1 ^ 3 * L ^ 2 := by exact_mod_cast hd
  have hc2 : Nat.Coprime (j.2 ^ 2) (j.1 ^ 3) := hco.symm.pow 2 3
  exact (Nat.pow_dvd_pow_iff two_ne_zero).1 (hc2.dvd_of_dvd_mul_left hd')

/-- For `8 ≤ q ≤ 15`, `q ≠ 10`, some common multiple of the numbers up to `15 - q` is not a multiple of `q`. -/
private theorem clearing {q : ℕ} (h8 : 8 ≤ q) (h15 : q ≤ 15) (h10 : q ≠ 10) :
    ∃ L : ℕ, (∀ r : ℕ, 0 < r → r + q ≤ 15 → r ∣ L) ∧ ¬q ∣ L := by
  have key : ∀ q ∈ Finset.Icc (8 : ℕ) 15, q ≠ 10 → ∃ L ∈ ({420, 60, 12, 6, 2, 1} : Finset ℕ),
      (∀ r ∈ Finset.Icc (1 : ℕ) 7, r + q ≤ 15 → r ∣ L) ∧ ¬q ∣ L := by
    decide +kernel
  obtain ⟨L, -, h1, h2⟩ := key q (Finset.mem_Icc.mpr ⟨h8, h15⟩) h10
  exact ⟨L, fun r h0 hr => h1 r (Finset.mem_Icc.mpr ⟨h0, by omega⟩) hr, h2⟩

/-- With at most fifteen states no packet has a denominator above seven, except possibly ten. -/
private theorem denominator_low {s : Finset (ℕ × ℕ)} {m : ℕ × ℕ → ℤ}
    (hs : ∀ i, m i ≠ 0 → i ∈ s ∧ 0 < i.1 ∧ i.1 ≤ i.2 ∧ i.1.Coprime i.2)
    (h3 : ∑ i ∈ s, (m i : ℚ) * (i.1 : ℚ) ^ 3 / (i.2 : ℚ) ^ 2 = 0)
    (hc : ∑ i ∈ s, (i.2 : ℤ) * |m i| ≤ 15) {j : ℕ × ℕ} (hj : m j ≠ 0) : j.2 ≤ 7 ∨ j.2 = 10 := by
  obtain ⟨hjs, -, -, hco⟩ := hs j hj
  have hsum : (j.2 : ℤ) * |m j| + ∑ i ∈ s.erase j, (i.2 : ℤ) * |m i| = ∑ i ∈ s, (i.2 : ℤ) * |m i| :=
    Finset.add_sum_erase s (fun i => (i.2 : ℤ) * |m i|) hjs
  have hjm : 1 ≤ |m j| := Int.one_le_abs hj
  have hq : (j.2 : ℤ) ≤ (j.2 : ℤ) * |m j| := le_mul_of_one_le_right (by positivity) hjm
  have hrest : 0 ≤ ∑ i ∈ s.erase j, (i.2 : ℤ) * |m i| := Finset.sum_nonneg fun i _ => by positivity
  by_contra hno
  obtain ⟨h7, h10⟩ := not_or.mp hno
  have h8 : (8 : ℤ) ≤ (j.2 : ℤ) := by omega
  have hone : |m j| = 1 := by
    by_contra hne
    have h2 : 2 ≤ |m j| := by omega
    have h16 : 8 * |m j| ≤ (j.2 : ℤ) * |m j| := mul_le_mul_of_nonneg_right h8 (abs_nonneg _)
    linarith only [h2, h16, hsum, hrest, hc]
  have hsign : m j = 1 ∨ m j = -1 := (abs_eq zero_le_one).mp hone
  have hsmall : ∀ i ∈ s.erase j, m i ≠ 0 → i.2 + j.2 ≤ 15 := by
    intro i hi hmi
    have hle : (i.2 : ℤ) * |m i| ≤ ∑ k ∈ s.erase j, (k.2 : ℤ) * |m k| :=
      Finset.single_le_sum (f := fun k => (k.2 : ℤ) * |m k|) (fun k _ => by positivity) hi
    have hi2 : (i.2 : ℤ) ≤ (i.2 : ℤ) * |m i| := le_mul_of_one_le_right (by positivity) (Int.one_le_abs hmi)
    have h15 : (i.2 : ℤ) + (j.2 : ℤ) ≤ 15 := by linarith only [hle, hi2, hq, hsum, hc]
    omega
  have hlow : ∀ i, m i ≠ 0 → 0 < i.2 := fun i hmi => lt_of_lt_of_le (hs i hmi).2.1 (hs i hmi).2.2.1
  have hj15 : j.2 ≤ 15 := by
    have h15 : (j.2 : ℤ) ≤ 15 := by linarith only [hq, hsum, hrest, hc]
    omega
  obtain ⟨L, hL, hnot⟩ := clearing (by omega) hj15 h10
  exact hnot (dvd_of_single L hjs (by omega) hco hsign h3 fun i hi hmi =>
    ⟨(hlow i hmi).ne', hL i.2 (hlow i hmi) (hsmall i hi hmi)⟩)

/-- The reduced fractions `p / q` in `(0, 1]` with `q ≤ 7` or `q = 10`, as pairs `(p, q)`. -/
private def lowPairs : Finset (ℕ × ℕ) :=
  {(1, 1), (1, 2), (1, 3), (2, 3), (1, 4), (3, 4), (1, 6), (5, 6), (1, 5), (2, 5), (3, 5), (4, 5),
    (1, 10), (3, 10), (7, 10), (9, 10), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)}

private theorem mem_lowPairs {i : ℕ × ℕ} (h0 : 0 < i.1) (hle : i.1 ≤ i.2) (hco : i.1.Coprime i.2)
    (hq : i.2 ≤ 7 ∨ i.2 = 10) : i ∈ lowPairs := by
  have key : ∀ q ∈ Finset.Icc (1 : ℕ) 10, (q ≤ 7 ∨ q = 10) → ∀ p ∈ Finset.Icc (1 : ℕ) q,
      p.Coprime q → (p, q) ∈ lowPairs := by
    decide +kernel
  exact key i.2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hq i.1 (Finset.mem_Icc.mpr ⟨h0, hle⟩) hco

private theorem sum_lowPairs {β : Type*} [AddCommMonoid β] (g : ℕ × ℕ → β) :
    ∑ i ∈ lowPairs, g i = g (1, 1) + (g (1, 2) + (g (1, 3) + (g (2, 3) + (g (1, 4) + (g (3, 4) +
      (g (1, 6) + (g (5, 6) + (g (1, 5) + (g (2, 5) + (g (3, 5) + (g (4, 5) + (g (1, 10) + (g (3, 10) +
      (g (7, 10) + (g (9, 10) + (g (1, 7) + (g (2, 7) + (g (3, 7) + (g (4, 7) + (g (5, 7) +
      g (6, 7))))))))))))))))))))) := by
  unfold lowPairs
  iterate 21 rw [Finset.sum_insert (by decide +kernel)]
  rw [Finset.sum_singleton]

/-- At most two packets of sevenths, with sum of `m p³` divisible by `49`: none, or two whose charges sum to `± 2`. -/
private theorem sevenths_table : ∀ v₁ ∈ Finset.Icc (-2 : ℤ) 2, ∀ v₂ ∈ Finset.Icc (-2 : ℤ) 2,
    ∀ v₃ ∈ Finset.Icc (-2 : ℤ) 2, |v₁| + |v₂| + |v₃| ≤ 2 → ∀ v₄ ∈ Finset.Icc (-2 : ℤ) 2,
    ∀ v₅ ∈ Finset.Icc (-2 : ℤ) 2, ∀ v₆ ∈ Finset.Icc (-2 : ℤ) 2,
    |v₁| + |v₂| + |v₃| + |v₄| + |v₅| + |v₆| ≤ 2 →
    (49 : ℤ) ∣ v₁ + 8 * v₂ + 27 * v₃ + 64 * v₄ + 125 * v₅ + 216 * v₆ →
    (v₁ = 0 ∧ v₂ = 0 ∧ v₃ = 0 ∧ v₄ = 0 ∧ v₅ = 0 ∧ v₆ = 0) ∨
      (|v₁| + |v₂| + |v₃| + |v₄| + |v₅| + |v₆| = 2 ∧
        (v₁ + 2 * v₂ + 3 * v₃ + 4 * v₄ + 5 * v₅ + 6 * v₆ = 2 ∨
          v₁ + 2 * v₂ + 3 * v₃ + 4 * v₄ + 5 * v₅ + 6 * v₆ = -2)) := by
  decide +kernel

/-- What `fifths_table` concludes: no packet at all, or exactly fifteen states whose charges do not sum to zero. -/
private def FifthsEnd (t₁ t₃ t₇ t₉ u₁ u₂ u₃ u₄ : ℤ) : Prop :=
  (u₁ = 0 ∧ u₂ = 0 ∧ u₃ = 0 ∧ u₄ = 0 ∧ t₁ = 0 ∧ t₃ = 0 ∧ t₇ = 0 ∧ t₉ = 0) ∨
    (|u₁| + |u₂| + |u₃| + |u₄| + 2 * (|t₁| + |t₃| + |t₇| + |t₉|) = 3 ∧
      u₁ + 2 * u₂ + 3 * u₃ + 4 * u₄ + (t₁ + 3 * t₃ + 7 * t₇ + 9 * t₉) ≠ 0)

private instance (t₁ t₃ t₇ t₉ u₁ u₂ u₃ u₄ : ℤ) : Decidable (FifthsEnd t₁ t₃ t₇ t₉ u₁ u₂ u₃ u₄) := by
  unfold FifthsEnd; infer_instance

/-- The part of `fifths_table` that runs over the fifths, for given tenths. -/
private def FifthsRow (t₁ t₃ t₇ t₉ : ℤ) : Prop :=
  ∀ u₁ ∈ Finset.Icc (-3 : ℤ) 3, ∀ u₂ ∈ Finset.Icc (-3 : ℤ) 3, |u₁| + |u₂| ≤ 3 →
    ∀ u₃ ∈ Finset.Icc (-3 : ℤ) 3, ∀ u₄ ∈ Finset.Icc (-3 : ℤ) 3,
    |u₁| + |u₂| + |u₃| + |u₄| + 2 * (|t₁| + |t₃| + |t₇| + |t₉|) ≤ 3 →
    (25 : ℤ) ∣ 4 * (u₁ + 8 * u₂ + 27 * u₃ + 64 * u₄) + (t₁ + 27 * t₃ + 343 * t₇ + 729 * t₉) →
    FifthsEnd t₁ t₃ t₇ t₉ u₁ u₂ u₃ u₄

private instance (t₁ t₃ t₇ t₉ : ℤ) : Decidable (FifthsRow t₁ t₃ t₇ t₉) := by
  unfold FifthsRow; infer_instance

private theorem fifths_rows : ∀ t₁ ∈ Finset.Icc (-1 : ℤ) 1, ∀ t₃ ∈ Finset.Icc (-1 : ℤ) 1,
    ∀ t₇ ∈ Finset.Icc (-1 : ℤ) 1, ∀ t₉ ∈ Finset.Icc (-1 : ℤ) 1, |t₁| + |t₃| + |t₇| + |t₉| ≤ 1 →
    FifthsRow t₁ t₃ t₇ t₉ := by
  decide +kernel

/-- Fifths and tenths with at most fifteen states and the divisibility by `25`: none, or exactly fifteen states whose
charges do not sum to zero. -/
private theorem fifths_table : ∀ t₁ ∈ Finset.Icc (-1 : ℤ) 1, ∀ t₃ ∈ Finset.Icc (-1 : ℤ) 1,
    ∀ t₇ ∈ Finset.Icc (-1 : ℤ) 1, ∀ t₉ ∈ Finset.Icc (-1 : ℤ) 1, |t₁| + |t₃| + |t₇| + |t₉| ≤ 1 →
    ∀ u₁ ∈ Finset.Icc (-3 : ℤ) 3, ∀ u₂ ∈ Finset.Icc (-3 : ℤ) 3, |u₁| + |u₂| ≤ 3 →
    ∀ u₃ ∈ Finset.Icc (-3 : ℤ) 3, ∀ u₄ ∈ Finset.Icc (-3 : ℤ) 3,
    |u₁| + |u₂| + |u₃| + |u₄| + 2 * (|t₁| + |t₃| + |t₇| + |t₉|) ≤ 3 →
    (25 : ℤ) ∣ 4 * (u₁ + 8 * u₂ + 27 * u₃ + 64 * u₄) + (t₁ + 27 * t₃ + 343 * t₇ + 729 * t₉) →
    (u₁ = 0 ∧ u₂ = 0 ∧ u₃ = 0 ∧ u₄ = 0 ∧ t₁ = 0 ∧ t₃ = 0 ∧ t₇ = 0 ∧ t₉ = 0) ∨
      (|u₁| + |u₂| + |u₃| + |u₄| + 2 * (|t₁| + |t₃| + |t₇| + |t₉|) = 3 ∧
        u₁ + 2 * u₂ + 3 * u₃ + 4 * u₄ + (t₁ + 3 * t₃ + 7 * t₇ + 9 * t₉) ≠ 0) :=
  fifths_rows

/-- The final list, after the numbers of packets of thirds, quarters and sixths have been reduced to four unknowns. -/
private theorem small_table : ∀ y ∈ Finset.Icc (-7 : ℤ) 7, ∀ b ∈ Finset.Icc (-5 : ℤ) 5,
    ∀ c ∈ Finset.Icc (-2 : ℤ) 2, ∀ e ∈ Finset.Icc (-1 : ℤ) 1,
    |y + (b + 2 * c - 2 * (3 * y + 8 * b + 11 * c + 9 * e)) + 2 * b + 4 * e + c +
        5 * (3 * y + 8 * b + 11 * c + 9 * e)| + 2 * |y| +
      3 * |b + 2 * c - 2 * (3 * y + 8 * b + 11 * c + 9 * e)| + 3 * |b| + 8 * |e| + 6 * |c| +
      6 * |3 * y + 8 * b + 11 * c + 9 * e| ≤ 15 →
    (y = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0) ∨ (y = -1 ∧ b = -1 ∧ c = 1 ∧ e = 0) ∨
      (y = 1 ∧ b = 1 ∧ c = -1 ∧ e = 0) ∨ (y = 3 ∧ b = 0 ∧ c = 0 ∧ e = -1) ∨
      (y = -3 ∧ b = 0 ∧ c = 0 ∧ e = 1) := by
  decide +kernel

private theorem zero_of_four {z K : ℤ} (h : z = 4 * K) (h1 : z ≤ 3) (h2 : -3 ≤ z) : z = 0 := by omega

private theorem zero_of_nine {z K : ℤ} (h : z = 9 * K) (h1 : z ≤ 8) (h2 : -8 ≤ z) : z = 0 := by omega

private theorem dvd_of_sevenths {W V : ℤ} (h : 49 * W + 3600 * V = 0) : (49 : ℤ) ∣ V := by omega

private theorem dvd_of_fifths {W V : ℤ} (h : 25 * W + 1764 * V = 0) : (25 : ℤ) ∣ V := by omega

private theorem mem_box {z k : ℤ} (h : |z| ≤ k) : z ∈ Finset.Icc (-k) k :=
  Finset.mem_Icc.mpr (abs_le.mp h)

/-- No charge exceeds one: the total charge is at most the number of states. -/
private theorem charge_le_states (x y a b e f c d : ℤ) :
    |x + y + a + 2 * b + e + 3 * f + c + 5 * d| ≤
      |x| + 2 * |y| + 3 * |a| + 3 * |b| + 4 * |e| + 4 * |f| + 6 * |c| + 6 * |d| := by
  rw [abs_le]
  constructor <;>
    linarith only [le_abs_self x, neg_abs_le x, abs_nonneg x, le_abs_self y, neg_abs_le y, abs_nonneg y,
      le_abs_self a, neg_abs_le a, abs_nonneg a, le_abs_self b, neg_abs_le b, abs_nonneg b,
      le_abs_self e, neg_abs_le e, abs_nonneg e, le_abs_self f, neg_abs_le f, abs_nonneg f,
      le_abs_self c, neg_abs_le c, abs_nonneg c, le_abs_self d, neg_abs_le d, abs_nonneg d]

private theorem charge_le_states' (u₁ u₂ u₃ u₄ t₁ t₃ t₇ t₉ : ℤ) :
    |u₁ + 2 * u₂ + 3 * u₃ + 4 * u₄ + (t₁ + 3 * t₃ + 7 * t₇ + 9 * t₉)| ≤
      5 * (|u₁| + |u₂| + |u₃| + |u₄| + 2 * (|t₁| + |t₃| + |t₇| + |t₉|)) := by
  rw [abs_le]
  constructor <;>
    linarith only [le_abs_self u₁, neg_abs_le u₁, abs_nonneg u₁, le_abs_self u₂, neg_abs_le u₂, abs_nonneg u₂,
      le_abs_self u₃, neg_abs_le u₃, abs_nonneg u₃, le_abs_self u₄, neg_abs_le u₄, abs_nonneg u₄,
      le_abs_self t₁, neg_abs_le t₁, abs_nonneg t₁, le_abs_self t₃, neg_abs_le t₃, abs_nonneg t₃,
      le_abs_self t₇, neg_abs_le t₇, abs_nonneg t₇, le_abs_self t₉, neg_abs_le t₉, abs_nonneg t₉]

/-- With at most fifteen states there are no packets of sevenths, fifths or tenths. The unknowns are the numbers of
packets: `x` for the charge `1`, `y` for `1/2`, `a`, `b` for thirds, `e`, `f` for quarters, `c`, `d` for sixths, `uᵢ` for
fifths, `tᵢ` for tenths and `vᵢ` for sevenths. The square of a prime divides the part of the cube equation that carries
it, and the tables leave no case. -/
private theorem packets_integer {x y a b e f c d u₁ u₂ u₃ u₄ t₁ t₃ t₇ t₉ v₁ v₂ v₃ v₄ v₅ v₆ : ℤ}
    (h1 : x + y + a + 2 * b + e + 3 * f + c + 5 * d +
        (u₁ + 2 * u₂ + 3 * u₃ + 4 * u₄ + (t₁ + 3 * t₃ + 7 * t₇ + 9 * t₉)) +
        (v₁ + 2 * v₂ + 3 * v₃ + 4 * v₄ + 5 * v₅ + 6 * v₆) = 0)
    (h3 : 1225 * (144 * x + 36 * y + 16 * (a + 8 * b) + 9 * (e + 27 * f) + 4 * (c + 125 * d)) +
        1764 * (4 * (u₁ + 8 * u₂ + 27 * u₃ + 64 * u₄) + (t₁ + 27 * t₃ + 343 * t₇ + 729 * t₉)) +
        3600 * (v₁ + 8 * v₂ + 27 * v₃ + 64 * v₄ + 125 * v₅ + 216 * v₆) = 0)
    (hc : |x| + 2 * |y| + 3 * |a| + 3 * |b| + 4 * |e| + 4 * |f| + 6 * |c| + 6 * |d| +
        5 * (|u₁| + |u₂| + |u₃| + |u₄| + 2 * (|t₁| + |t₃| + |t₇| + |t₉|)) +
        7 * (|v₁| + |v₂| + |v₃| + |v₄| + |v₅| + |v₆|) ≤ 15) :
    (v₁ = 0 ∧ v₂ = 0 ∧ v₃ = 0 ∧ v₄ = 0 ∧ v₅ = 0 ∧ v₆ = 0) ∧
      (u₁ = 0 ∧ u₂ = 0 ∧ u₃ = 0 ∧ u₄ = 0 ∧ t₁ = 0 ∧ t₃ = 0 ∧ t₇ = 0 ∧ t₉ = 0) := by
  obtain ⟨hR1, hR2⟩ := abs_le.mp (charge_le_states x y a b e f c d)
  obtain ⟨hU1, hU2⟩ := abs_le.mp (charge_le_states' u₁ u₂ u₃ u₄ t₁ t₃ t₇ t₉)
  have nR : 0 ≤ |x| + 2 * |y| + 3 * |a| + 3 * |b| + 4 * |e| + 4 * |f| + 6 * |c| + 6 * |d| := by positivity
  have nU : 0 ≤ |u₁| + |u₂| + |u₃| + |u₄| + 2 * (|t₁| + |t₃| + |t₇| + |t₉|) := by positivity
  have nV : 0 ≤ |v₁| + |v₂| + |v₃| + |v₄| + |v₅| + |v₆| := by positivity
  have hV2 : |v₁| + |v₂| + |v₃| + |v₄| + |v₅| + |v₆| ≤ 2 := by linarith only [hc, nR, nU]
  have w₁ := abs_nonneg v₁
  have w₂ := abs_nonneg v₂
  have w₃ := abs_nonneg v₃
  have w₄ := abs_nonneg v₄
  have w₅ := abs_nonneg v₅
  have w₆ := abs_nonneg v₆
  have b₁ : |v₁| ≤ 2 := by linarith only [hV2, w₂, w₃, w₄, w₅, w₆]
  have b₂ : |v₂| ≤ 2 := by linarith only [hV2, w₁, w₃, w₄, w₅, w₆]
  have b₃ : |v₃| ≤ 2 := by linarith only [hV2, w₁, w₂, w₄, w₅, w₆]
  have b₄ : |v₄| ≤ 2 := by linarith only [hV2, w₁, w₂, w₃, w₅, w₆]
  have b₅ : |v₅| ≤ 2 := by linarith only [hV2, w₁, w₂, w₃, w₄, w₆]
  have b₆ : |v₆| ≤ 2 := by linarith only [hV2, w₁, w₂, w₃, w₄, w₅]
  have b₀ : |v₁| + |v₂| + |v₃| ≤ 2 := by linarith only [hV2, w₄, w₅, w₆]
  have h7 : (49 : ℤ) ∣ v₁ + 8 * v₂ + 27 * v₃ + 64 * v₄ + 125 * v₅ + 216 * v₆ :=
    dvd_of_sevenths (W := 25 * (144 * x + 36 * y + 16 * (a + 8 * b) + 9 * (e + 27 * f) + 4 * (c + 125 * d)) +
      36 * (4 * (u₁ + 8 * u₂ + 27 * u₃ + 64 * u₄) + (t₁ + 27 * t₃ + 343 * t₇ + 729 * t₉)))
      (by linear_combination h3)
  rcases sevenths_table v₁ (mem_box b₁) v₂ (mem_box b₂) v₃ (mem_box b₃) b₀ v₄ (mem_box b₄) v₅ (mem_box b₅)
    v₆ (mem_box b₆) hV2 h7 with hv | ⟨hV, hA⟩
  · have hU3 : |u₁| + |u₂| + |u₃| + |u₄| + 2 * (|t₁| + |t₃| + |t₇| + |t₉|) ≤ 3 := by
      linarith only [hc, nR, nV]
    have p₁ := abs_nonneg u₁
    have p₂ := abs_nonneg u₂
    have p₃ := abs_nonneg u₃
    have p₄ := abs_nonneg u₄
    have q₁ := abs_nonneg t₁
    have q₃ := abs_nonneg t₃
    have q₇ := abs_nonneg t₇
    have q₉ := abs_nonneg t₉
    have c₀ : |t₁| + |t₃| + |t₇| + |t₉| ≤ 1 := by linarith only [hU3, p₁, p₂, p₃, p₄]
    have c₁ : |t₁| ≤ 1 := by linarith only [c₀, q₃, q₇, q₉]
    have c₃ : |t₃| ≤ 1 := by linarith only [c₀, q₁, q₇, q₉]
    have c₇ : |t₇| ≤ 1 := by linarith only [c₀, q₁, q₃, q₉]
    have c₉ : |t₉| ≤ 1 := by linarith only [c₀, q₁, q₃, q₇]
    have d₀ : |u₁| + |u₂| ≤ 3 := by linarith only [hU3, p₃, p₄, q₁, q₃, q₇, q₉]
    have d₁ : |u₁| ≤ 3 := by linarith only [d₀, p₂]
    have d₂ : |u₂| ≤ 3 := by linarith only [d₀, p₁]
    have d₃ : |u₃| ≤ 3 := by linarith only [hU3, p₁, p₂, p₄, q₁, q₃, q₇, q₉]
    have d₄ : |u₄| ≤ 3 := by linarith only [hU3, p₁, p₂, p₃, q₁, q₃, q₇, q₉]
    have h5 : (25 : ℤ) ∣ 4 * (u₁ + 8 * u₂ + 27 * u₃ + 64 * u₄) + (t₁ + 27 * t₃ + 343 * t₇ + 729 * t₉) :=
      dvd_of_fifths (W := 49 * (144 * x + 36 * y + 16 * (a + 8 * b) + 9 * (e + 27 * f) + 4 * (c + 125 * d)) +
        144 * (v₁ + 8 * v₂ + 27 * v₃ + 64 * v₄ + 125 * v₅ + 216 * v₆)) (by linear_combination h3)
    rcases fifths_table t₁ (mem_box c₁) t₃ (mem_box c₃) t₇ (mem_box c₇) t₉ (mem_box c₉) c₀ u₁ (mem_box d₁)
      u₂ (mem_box d₂) d₀ u₃ (mem_box d₃) u₄ (mem_box d₄) hU3 h5 with hu | ⟨hU, hA⟩
    · exact ⟨hv, hu⟩
    · exfalso
      obtain ⟨z₁, z₂, z₃, z₄, z₅, z₆⟩ := hv
      have hR0 : |x| + 2 * |y| + 3 * |a| + 3 * |b| + 4 * |e| + 4 * |f| + 6 * |c| + 6 * |d| ≤ 0 := by
        linarith only [hc, hU, nV]
      exact hA (by linarith only [h1, hR1, hR2, hR0, z₁, z₂, z₃, z₄, z₅, z₆])
  · exfalso
    have hrest : |x| + 2 * |y| + 3 * |a| + 3 * |b| + 4 * |e| + 4 * |f| + 6 * |c| + 6 * |d| +
        5 * (|u₁| + |u₂| + |u₃| + |u₄| + 2 * (|t₁| + |t₃| + |t₇| + |t₉|)) ≤ 1 := by
      linarith only [hc, hV]
    rcases hA with hA | hA
    · linarith only [h1, hA, hR1, hU1, hrest]
    · linarith only [h1, hA, hR2, hU2, hrest]

/-- **Denominators one, two, three, four and six**: nothing, or one of the two lists, up to an overall sign. The two
equations modulo `4` and `9` give `e = f` and `a + 2d = b + 2c`, so four unknowns are left. -/
private theorem packets_core {x y a b e f c d : ℤ}
    (h1 : x + y + a + 2 * b + e + 3 * f + c + 5 * d = 0)
    (h3 : 144 * x + 36 * y + 16 * (a + 8 * b) + 9 * (e + 27 * f) + 4 * (c + 125 * d) = 0)
    (hc : |x| + 2 * |y| + 3 * |a| + 3 * |b| + 4 * |e| + 4 * |f| + 6 * |c| + 6 * |d| ≤ 15) :
    (x = 0 ∧ y = 0 ∧ a = 0 ∧ b = 0 ∧ e = 0 ∧ f = 0 ∧ c = 0 ∧ d = 0) ∨
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        ((x = ε ∧ y = -ε ∧ a = ε ∧ b = -ε ∧ e = 0 ∧ f = 0 ∧ c = ε ∧ d = 0) ∨
          (x = ε ∧ y = 3 * ε ∧ a = 0 ∧ b = 0 ∧ e = -ε ∧ f = -ε ∧ c = 0 ∧ d = 0)) := by
  have n₁ := abs_nonneg x
  have n₂ := abs_nonneg y
  have n₃ := abs_nonneg a
  have n₄ := abs_nonneg b
  have n₅ := abs_nonneg e
  have n₆ := abs_nonneg f
  have n₇ := abs_nonneg c
  have n₈ := abs_nonneg d
  have hef : e - f = 0 := by
    refine zero_of_four (K := 34 * e + 47 * f + 27 * y + 32 * a + 40 * b + 35 * c + 55 * d) ?_ ?_ ?_
    · linear_combination (-144 : ℤ) * h1 + h3
    · linarith only [hc, n₁, n₂, n₃, n₄, n₇, n₈, le_abs_self e, neg_abs_le f]
    · linarith only [hc, n₁, n₂, n₃, n₄, n₇, n₈, neg_abs_le e, le_abs_self f]
  have hE : 27 * y + 32 * a + 40 * b + 81 * e + 35 * c + 55 * d = 0 := by linarith only [h1, h3, hef]
  have hD : a - b - 2 * c + 2 * d = 0 := by
    refine zero_of_nine (K := -(6 * y + 7 * a + 9 * b + 8 * c + 12 * d + 18 * e)) ?_ ?_ ?_
    · linear_combination (2 : ℤ) * hE
    · linarith only [hc, n₁, n₂, n₅, n₆, le_abs_self a, neg_abs_le b, neg_abs_le c, le_abs_self d]
    · linarith only [hc, n₁, n₂, n₅, n₆, neg_abs_le a, le_abs_self b, le_abs_self c, neg_abs_le d]
  have ha : a = b + 2 * c - 2 * d := by linarith only [hD]
  have hd : d = 3 * y + 8 * b + 11 * c + 9 * e := by linarith only [hE, ha]
  have hx : x = -(y + a + 2 * b + 4 * e + c + 5 * d) := by linarith only [h1, hef]
  have hfe : f = e := by linarith only [hef]
  have hf : |f| = |e| := by rw [hfe]
  have hxa : |y + a + 2 * b + 4 * e + c + 5 * d| = |x| := by rw [hx, abs_neg]
  have hy7 : |y| ≤ 7 := by linarith only [hc, n₁, n₃, n₄, n₅, n₆, n₇, n₈]
  have hb5 : |b| ≤ 5 := by linarith only [hc, n₁, n₂, n₃, n₅, n₆, n₇, n₈]
  have hc2 : |c| ≤ 2 := by linarith only [hc, n₁, n₂, n₃, n₄, n₅, n₆, n₈]
  have he1 : |e| ≤ 1 := by linarith only [hc, hf, n₁, n₂, n₃, n₄, n₇, n₈]
  have hcost : |y + (b + 2 * c - 2 * (3 * y + 8 * b + 11 * c + 9 * e)) + 2 * b + 4 * e + c +
        5 * (3 * y + 8 * b + 11 * c + 9 * e)| + 2 * |y| +
      3 * |b + 2 * c - 2 * (3 * y + 8 * b + 11 * c + 9 * e)| + 3 * |b| + 8 * |e| + 6 * |c| +
      6 * |3 * y + 8 * b + 11 * c + 9 * e| ≤ 15 := by
    rw [← hd, ← ha, hxa]
    linarith only [hc, hf]
  rcases small_table y (mem_box hy7) b (mem_box hb5) c (mem_box hc2) e (mem_box he1) hcost with
    ⟨k₁, k₂, k₃, k₄⟩ | ⟨k₁, k₂, k₃, k₄⟩ | ⟨k₁, k₂, k₃, k₄⟩ | ⟨k₁, k₂, k₃, k₄⟩ | ⟨k₁, k₂, k₃, k₄⟩
  · refine Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [hx, ha, hd, hef, k₁, k₂, k₃, k₄]
  · refine Or.inr ⟨1, Or.inl rfl, Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      linarith only [hx, ha, hd, hef, k₁, k₂, k₃, k₄]
  · refine Or.inr ⟨-1, Or.inr rfl, Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      linarith only [hx, ha, hd, hef, k₁, k₂, k₃, k₄]
  · refine Or.inr ⟨1, Or.inl rfl, Or.inr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      linarith only [hx, ha, hd, hef, k₁, k₂, k₃, k₄]
  · refine Or.inr ⟨-1, Or.inr rfl, Or.inr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      linarith only [hx, ha, hd, hef, k₁, k₂, k₃, k₄]

/-- **Fifteen states from fractions.** Let the charge `p / q`, in lowest terms with `0 < p / q ≤ 1`, come only in
packets of `q` states, and let `m (p, q)` be the number of left-handed minus right-handed packets. If the charges sum to
zero, the cubes of the charges sum to zero, and there are at most fifteen states, then there are none at all, or exactly
fifteen, and up to exchanging left and right they are one of two lists: charges `1, 1/2, 1/3, 2/3, 1/6` with
`1, -1, 1, -1, 1` packets, which are the hypercharges of one Standard Model family with their multiplicities, or charges
`1, 1/2, 1/4, 3/4` with `1, 3, -1, -1` packets. The packets and the bound on the charges are hypotheses; without the
bound eleven states are enough (`fraction_packets_bound_needed`). -/
theorem fraction_packets {s : Finset (ℕ × ℕ)} {m : ℕ × ℕ → ℤ}
    (hs : ∀ i, m i ≠ 0 → i ∈ s ∧ 0 < i.1 ∧ i.1 ≤ i.2 ∧ i.1.Coprime i.2)
    (h1 : ∑ i ∈ s, (i.2 : ℚ) * (m i : ℚ) * ((i.1 : ℚ) / (i.2 : ℚ)) = 0)
    (h3 : ∑ i ∈ s, (i.2 : ℚ) * (m i : ℚ) * ((i.1 : ℚ) / (i.2 : ℚ)) ^ 3 = 0)
    (hc : ∑ i ∈ s, (i.2 : ℤ) * |m i| ≤ 15) :
    (∀ i, m i = 0) ∨
      (∑ i ∈ s, (i.2 : ℤ) * |m i| = 15 ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        ((m (1, 1) = ε ∧ m (1, 2) = -ε ∧ m (1, 3) = ε ∧ m (2, 3) = -ε ∧ m (1, 6) = ε ∧
            ∀ i ∉ ({(1, 1), (1, 2), (1, 3), (2, 3), (1, 6)} : Finset (ℕ × ℕ)), m i = 0) ∨
          (m (1, 1) = ε ∧ m (1, 2) = 3 * ε ∧ m (1, 4) = -ε ∧ m (3, 4) = -ε ∧
            ∀ i ∉ ({(1, 1), (1, 2), (1, 4), (3, 4)} : Finset (ℕ × ℕ)), m i = 0))) := by
  have hq : ∀ i, m i ≠ 0 → (i.2 : ℚ) ≠ 0 := fun i hi =>
    Nat.cast_ne_zero.mpr (lt_of_lt_of_le (hs i hi).2.1 (hs i hi).2.2.1).ne'
  have g1 : ∑ i ∈ s, m i * (i.1 : ℤ) = 0 := by
    refine (Int.cast_eq_zero (α := ℚ)).mp ?_
    rw [Int.cast_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
    by_cases hi : m i = 0
    · simp [hi]
    · push_cast
      rw [← mul_div_assoc, eq_div_iff (hq i hi)]
      ring
  have g3 : ∑ i ∈ s, (m i : ℚ) * (i.1 : ℚ) ^ 3 / (i.2 : ℚ) ^ 2 = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h3
    by_cases hi : m i = 0
    · simp [hi]
    · rw [div_pow, ← mul_div_assoc, div_eq_div_iff (pow_ne_zero 2 (hq i hi)) (pow_ne_zero 3 (hq i hi))]
      ring
  have hlow : ∀ i, m i ≠ 0 → i ∈ lowPairs := fun i hi =>
    mem_lowPairs (hs i hi).2.1 (hs i hi).2.2.1 (hs i hi).2.2.2 (denominator_low hs g3 hc hi)
  have r1 : ∑ i ∈ lowPairs, m i * (i.1 : ℤ) = 0 := by
    have hne : ∀ i, m i * (i.1 : ℤ) ≠ 0 → m i ≠ 0 := fun i hi hm => hi (by simp [hm])
    have h := sum_eq_of_support (s := lowPairs) (t := s) (f := fun i => m i * (i.1 : ℤ))
      (fun i hi => hlow i (hne i hi)) (fun i hi => (hs i (hne i hi)).1)
    exact h.trans g1
  have r3 : ∑ i ∈ lowPairs, (m i : ℚ) * (i.1 : ℚ) ^ 3 / (i.2 : ℚ) ^ 2 = 0 := by
    have hne : ∀ i, (m i : ℚ) * (i.1 : ℚ) ^ 3 / (i.2 : ℚ) ^ 2 ≠ 0 → m i ≠ 0 := fun i hi hm => hi (by simp [hm])
    have h := sum_eq_of_support (s := lowPairs) (t := s)
      (f := fun i => (m i : ℚ) * (i.1 : ℚ) ^ 3 / (i.2 : ℚ) ^ 2)
      (fun i hi => hlow i (hne i hi)) (fun i hi => (hs i (hne i hi)).1)
    exact h.trans g3
  have rc : ∑ i ∈ lowPairs, (i.2 : ℤ) * |m i| = ∑ i ∈ s, (i.2 : ℤ) * |m i| := by
    have hne : ∀ i, (i.2 : ℤ) * |m i| ≠ 0 → m i ≠ 0 := fun i hi hm => hi (by simp [hm])
    exact sum_eq_of_support (s := lowPairs) (t := s) (f := fun i => (i.2 : ℤ) * |m i|)
      (fun i hi => hlow i (hne i hi)) (fun i hi => (hs i (hne i hi)).1)
  have k1 : m (1, 1) + m (1, 2) + m (1, 3) + 2 * m (2, 3) + m (1, 4) + 3 * m (3, 4) + m (1, 6) + 5 * m (5, 6) +
      (m (1, 5) + 2 * m (2, 5) + 3 * m (3, 5) + 4 * m (4, 5) +
        (m (1, 10) + 3 * m (3, 10) + 7 * m (7, 10) + 9 * m (9, 10))) +
      (m (1, 7) + 2 * m (2, 7) + 3 * m (3, 7) + 4 * m (4, 7) + 5 * m (5, 7) + 6 * m (6, 7)) = 0 := by
    simp only [sum_lowPairs] at r1
    push_cast at r1
    linarith only [r1]
  have k3 : 1225 * (144 * m (1, 1) + 36 * m (1, 2) + 16 * (m (1, 3) + 8 * m (2, 3)) +
        9 * (m (1, 4) + 27 * m (3, 4)) + 4 * (m (1, 6) + 125 * m (5, 6))) +
      1764 * (4 * (m (1, 5) + 8 * m (2, 5) + 27 * m (3, 5) + 64 * m (4, 5)) +
        (m (1, 10) + 27 * m (3, 10) + 343 * m (7, 10) + 729 * m (9, 10))) +
      3600 * (m (1, 7) + 8 * m (2, 7) + 27 * m (3, 7) + 64 * m (4, 7) + 125 * m (5, 7) + 216 * m (6, 7)) = 0 := by
    simp only [sum_lowPairs] at r3
    push_cast at r3
    refine (Int.cast_eq_zero (α := ℚ)).mp ?_
    push_cast
    linear_combination (176400 : ℚ) * r3
  have kc : ∑ i ∈ s, (i.2 : ℤ) * |m i| = |m (1, 1)| + 2 * |m (1, 2)| + 3 * |m (1, 3)| + 3 * |m (2, 3)| +
      4 * |m (1, 4)| + 4 * |m (3, 4)| + 6 * |m (1, 6)| + 6 * |m (5, 6)| +
      5 * (|m (1, 5)| + |m (2, 5)| + |m (3, 5)| + |m (4, 5)| +
        2 * (|m (1, 10)| + |m (3, 10)| + |m (7, 10)| + |m (9, 10)|)) +
      7 * (|m (1, 7)| + |m (2, 7)| + |m (3, 7)| + |m (4, 7)| + |m (5, 7)| + |m (6, 7)|) := by
    rw [← rc]
    simp only [sum_lowPairs]
    push_cast
    ring
  have hc' := hc
  rw [kc] at hc'
  obtain ⟨⟨v₁, v₂, v₃, v₄, v₅, v₆⟩, u₁, u₂, u₃, u₄, t₁, t₃, t₇, t₉⟩ := packets_integer k1 k3 hc'
  have c1 : m (1, 1) + m (1, 2) + m (1, 3) + 2 * m (2, 3) + m (1, 4) + 3 * m (3, 4) + m (1, 6) +
      5 * m (5, 6) = 0 := by
    linarith only [k1, v₁, v₂, v₃, v₄, v₅, v₆, u₁, u₂, u₃, u₄, t₁, t₃, t₇, t₉]
  have c3 : 144 * m (1, 1) + 36 * m (1, 2) + 16 * (m (1, 3) + 8 * m (2, 3)) + 9 * (m (1, 4) + 27 * m (3, 4)) +
      4 * (m (1, 6) + 125 * m (5, 6)) = 0 := by
    linarith only [k3, v₁, v₂, v₃, v₄, v₅, v₆, u₁, u₂, u₃, u₄, t₁, t₃, t₇, t₉]
  have cc : |m (1, 1)| + 2 * |m (1, 2)| + 3 * |m (1, 3)| + 3 * |m (2, 3)| + 4 * |m (1, 4)| + 4 * |m (3, 4)| +
      6 * |m (1, 6)| + 6 * |m (5, 6)| ≤ 15 := by
    have nU : 0 ≤ |m (1, 5)| + |m (2, 5)| + |m (3, 5)| + |m (4, 5)| +
        2 * (|m (1, 10)| + |m (3, 10)| + |m (7, 10)| + |m (9, 10)|) := by positivity
    have nV : 0 ≤ |m (1, 7)| + |m (2, 7)| + |m (3, 7)| + |m (4, 7)| + |m (5, 7)| + |m (6, 7)| := by positivity
    linarith only [hc', nU, nV]
  rcases packets_core c1 c3 cc with ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ | ⟨ε, hε, hlist⟩
  · refine Or.inl fun i => ?_
    by_contra hi
    have hl := hlow i hi
    simp only [lowPairs, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> exact hi (by assumption)
  · refine Or.inr ?_
    rcases hlist with ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ | ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩
    · refine ⟨?_, ε, hε, Or.inl ⟨a₁, a₂, a₃, a₄, a₇, fun i hi => ?_⟩⟩
      · rw [kc, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, u₁, u₂, u₃, u₄, t₁, t₃, t₇, t₉, v₁, v₂, v₃, v₄, v₅, v₆]
        rcases hε with rfl | rfl <;> norm_num
      · by_contra hne
        have hl := hlow i hne
        simp only [lowPairs, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
          | exact hne (by assumption)
          | exact hi (by simp)
    · refine ⟨?_, ε, hε, Or.inr ⟨a₁, a₂, a₅, a₆, fun i hi => ?_⟩⟩
      · rw [kc, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, u₁, u₂, u₃, u₄, t₁, t₃, t₇, t₉, v₁, v₂, v₃, v₄, v₅, v₆]
        rcases hε with rfl | rfl <;> norm_num
      · by_contra hne
        have hl := hlow i hne
        simp only [lowPairs, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
          | exact hne (by assumption)
          | exact hi (by simp)

/-- **Fewer than fifteen states are impossible.** In the setting of `fraction_packets`, if the numbers `m (p, q)` are not
all zero there are at least fifteen states. -/
theorem fifteen_le_fraction_packets {s : Finset (ℕ × ℕ)} {m : ℕ × ℕ → ℤ}
    (hs : ∀ i, m i ≠ 0 → i ∈ s ∧ 0 < i.1 ∧ i.1 ≤ i.2 ∧ i.1.Coprime i.2)
    (h1 : ∑ i ∈ s, (i.2 : ℚ) * (m i : ℚ) * ((i.1 : ℚ) / (i.2 : ℚ)) = 0)
    (h3 : ∑ i ∈ s, (i.2 : ℚ) * (m i : ℚ) * ((i.1 : ℚ) / (i.2 : ℚ)) ^ 3 = 0)
    (hne : ∃ i, m i ≠ 0) : 15 ≤ ∑ i ∈ s, (i.2 : ℤ) * |m i| := by
  by_contra hlt
  obtain ⟨i, hi⟩ := hne
  rcases fraction_packets hs h1 h3 (not_le.mp hlt).le with h0 | ⟨h15, -⟩
  · exact hi (h0 i)
  · exact hlt h15.ge

/-- **Both lists are solutions.** The charges and their cubes sum to zero for `1` state of charge `1`, `2` of charge
`-1/2`, `3` of charge `1/3`, `3` of charge `-2/3` and `6` of charge `1/6`, and for `1` of charge `1`, `6` of charge
`1/2`, `4` of charge `-1/4` and `4` of charge `-3/4`. -/
theorem fraction_packets_attained :
    ((1 : ℚ) * 1 + 2 * (-1 / 2) + 3 * (1 / 3) + 3 * (-2 / 3) + 6 * (1 / 6) = 0 ∧
        (1 : ℚ) * 1 ^ 3 + 2 * (-1 / 2) ^ 3 + 3 * (1 / 3) ^ 3 + 3 * (-2 / 3) ^ 3 + 6 * (1 / 6) ^ 3 = 0) ∧
      (1 : ℚ) * 1 + 6 * (1 / 2) + 4 * (-1 / 4) + 4 * (-3 / 4) = 0 ∧
        (1 : ℚ) * 1 ^ 3 + 6 * (1 / 2) ^ 3 + 4 * (-1 / 4) ^ 3 + 4 * (-3 / 4) ^ 3 = 0 := by
  norm_num

/-- **The bound on the charges is needed.** With charges up to `3/2` eleven states are enough: `4` of charge `5/4`,
`4` of charge `-1/4`, `2` of charge `-3/2` and `1` of charge `-1`. -/
theorem fraction_packets_bound_needed :
    (4 : ℚ) * (5 / 4) + 4 * (-1 / 4) + 2 * (-3 / 2) + 1 * (-1) = 0 ∧
      (4 : ℚ) * (5 / 4) ^ 3 + 4 * (-1 / 4) ^ 3 + 2 * (-3 / 2) ^ 3 + 1 * (-1) ^ 3 = 0 := by
  norm_num

/-- The fifteen charges made from five numbers `h`: the ten sums `h i + h j` with `i < j`, and the five `-h i`. -/
def cutCharges (h : Fin 5 → ℤ) : Multiset ℤ :=
  ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.1 < p.2).val.map (fun p => h p.1 + h p.2) +
    (Finset.univ : Finset (Fin 5)).val.map fun i => -h i

/-- **The two lists are the two ways to cut five into two blocks.** With the five numbers `-1/3, -1/3, -1/3, 1/2, 1/2`
(three and two; here in sixths) the ten sums and the five negatives are the first list of `fraction_packets_attained`;
with `1/4, 1/4, 1/4, 1/4, -1` (four and one; here in quarters) they are the second. -/
theorem cutCharges_two_blocks :
    cutCharges ![-2, -2, -2, 3, 3] = Multiset.replicate 1 6 + Multiset.replicate 2 (-3) + Multiset.replicate 3 2 +
        Multiset.replicate 3 (-4) + Multiset.replicate 6 1 ∧
      cutCharges ![1, 1, 1, 1, -4] = Multiset.replicate 1 4 + Multiset.replicate 6 2 + Multiset.replicate 4 (-1) +
        Multiset.replicate 4 (-3) := by
  decide +kernel

/-! ### Families -/

/-- **Families.** A symmetry acting alike on `N` families with charges `q, u, d, l, e, n` on
`Q, u^c, d^c, L, e^c, ν^c` and `h` on the Higgs field respects the four Yukawa couplings exactly when
`u = −q − h`, `d = −q + h`, `e = −l + h`, `n = −l − h`. -/
theorem yukawa_charges (q u d l e n h : ℚ) :
    (q + u + h = 0 ∧ q + d - h = 0 ∧ l + e - h = 0 ∧ l + n + h = 0) ↔
      (u = -q - h ∧ d = -q + h ∧ e = -l + h ∧ n = -l - h) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **The anomalies of a family symmetry.** With the charges `a, −a − h, −a + h, b, −b + h, −b − h` of
`yukawa_charges`, the anomaly coefficients `SU(3)²X`, `Y²X`, `YX²`, gravitational and `X³` of `N` families are
`0`, `−N(3a + b)/2`, `−2hN(3a + b)`, `0` and `−6h²N(3a + b)`; that of `SU(2)²X` is `N(3a + b)`. -/
theorem family_anomalies (N a b h : ℚ) :
    N * (2 * a + (-a - h) + (-a + h)) = 0 ∧
      N * (6 * (1 / 6) ^ 2 * a + 3 * (-2 / 3) ^ 2 * (-a - h) + 3 * (1 / 3) ^ 2 * (-a + h) +
        2 * (-1 / 2) ^ 2 * b + (-b + h)) = -(N * (3 * a + b)) / 2 ∧
      N * (6 * (1 / 6) * a ^ 2 + 3 * (-2 / 3) * (-a - h) ^ 2 + 3 * (1 / 3) * (-a + h) ^ 2 +
        2 * (-1 / 2) * b ^ 2 + (-b + h) ^ 2) = -2 * h * (N * (3 * a + b)) ∧
      N * (6 * a + 3 * (-a - h) + 3 * (-a + h) + 2 * b + (-b + h) + (-b - h)) = 0 ∧
      N * (6 * a ^ 3 + 3 * (-a - h) ^ 3 + 3 * (-a + h) ^ 3 + 2 * b ^ 3 + (-b + h) ^ 3 + (-b - h) ^ 3) =
        -6 * h ^ 2 * (N * (3 * a + b)) :=
  ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- **Discrete family symmetries.** For integer charges as in `family_anomalies` and `N` families, the six anomaly
conditions of a `ℤ_n` symmetry modulo `n` (the hypercharge ones in the integer normalisations `36·Y²X` and
`6·YX²`) hold exactly when `n ∣ N(3a + b)`. -/
theorem family_anomaly_free_iff (n N a b h : ℤ) :
    (n ∣ N * (2 * a + (-a - h) + (-a + h)) ∧ n ∣ N * (3 * a + b) ∧
      n ∣ N * (6 * a + 3 * 16 * (-a - h) + 3 * 4 * (-a + h) + 2 * 9 * b + 36 * (-b + h)) ∧
      n ∣ N * (6 * a ^ 2 + 3 * (-4) * (-a - h) ^ 2 + 3 * 2 * (-a + h) ^ 2 + 2 * (-3) * b ^ 2 + 6 * (-b + h) ^ 2) ∧
      n ∣ N * (6 * a + 3 * (-a - h) + 3 * (-a + h) + 2 * b + (-b + h) + (-b - h)) ∧
      n ∣ N * (6 * a ^ 3 + 3 * (-a - h) ^ 3 + 3 * (-a + h) ^ 3 + 2 * b ^ 3 + (-b + h) ^ 3 + (-b - h) ^ 3)) ↔
      n ∣ N * (3 * a + b) := by
  constructor
  · rintro ⟨-, h2, -⟩
    exact h2
  · intro hd
    have e1 : N * (2 * a + (-a - h) + (-a + h)) = 0 := by ring
    have e3 : N * (6 * a + 3 * 16 * (-a - h) + 3 * 4 * (-a + h) + 2 * 9 * b + 36 * (-b + h)) =
        -18 * (N * (3 * a + b)) := by ring
    have e4 : N * (6 * a ^ 2 + 3 * (-4) * (-a - h) ^ 2 + 3 * 2 * (-a + h) ^ 2 + 2 * (-3) * b ^ 2 +
        6 * (-b + h) ^ 2) = -12 * h * (N * (3 * a + b)) := by ring
    have e5 : N * (6 * a + 3 * (-a - h) + 3 * (-a + h) + 2 * b + (-b + h) + (-b - h)) = 0 := by ring
    have e6 : N * (6 * a ^ 3 + 3 * (-a - h) ^ 3 + 3 * (-a + h) ^ 3 + 2 * b ^ 3 + (-b + h) ^ 3 + (-b - h) ^ 3) =
        -6 * h ^ 2 * (N * (3 * a + b)) := by ring
    rw [e1, e3, e4, e5, e6]
    exact ⟨dvd_zero n, hd, hd.mul_left _, hd.mul_left _, dvd_zero n, hd.mul_left _⟩

/-- **No number of families is singled out.** For every `N ≥ 2` there is a family symmetry, lepton number modulo `N`
(`a = 0`, `b = 1`, `h = 0`: charge `1` on `L` and `−1` on `e^c` and `ν^c`), that is anomalous for one family and
anomaly-free for `N`. -/
theorem family_number_free (N : ℤ) (hN : 2 ≤ N) :
    ∃ n a b h : ℤ, 2 ≤ n ∧ ¬ n ∣ 1 * (3 * a + b) ∧
      (n ∣ N * (2 * a + (-a - h) + (-a + h)) ∧ n ∣ N * (3 * a + b) ∧
        n ∣ N * (6 * a + 3 * 16 * (-a - h) + 3 * 4 * (-a + h) + 2 * 9 * b + 36 * (-b + h)) ∧
        n ∣ N * (6 * a ^ 2 + 3 * (-4) * (-a - h) ^ 2 + 3 * 2 * (-a + h) ^ 2 + 2 * (-3) * b ^ 2 +
          6 * (-b + h) ^ 2) ∧
        n ∣ N * (6 * a + 3 * (-a - h) + 3 * (-a + h) + 2 * b + (-b + h) + (-b - h)) ∧
        n ∣ N * (6 * a ^ 3 + 3 * (-a - h) ^ 3 + 3 * (-a + h) ^ 3 + 2 * b ^ 3 + (-b + h) ^ 3 +
          (-b - h) ^ 3)) := by
  refine ⟨N, 0, 1, 0, hN, fun h1 => ?_, (family_anomaly_free_iff N N 0 1 0).2 (dvd_mul_right N _)⟩
  rw [show (1 : ℤ) * (3 * 0 + 1) = 1 by norm_num] at h1
  have := Int.le_of_dvd one_pos h1
  omega

/-- **With each lepton family one copy of the same `n`-plet, `SU(3)_L` and `SU(4)_L` copy the number of colours**
(Frampton; Pisano and Pleitez). Let the weak group be enlarged to `SU(n)_L`, `n = 3` or `4`, with each of the `N_g ≥ 1`
lepton families in one `n`-plet, `n_t` quark families in `n`-plets and `n_a` in conjugate `n`-plets, each quark family
in `N_c` colours, and `n_t + n_a = N_g`. The cubic `SU(n)_L` anomaly cancels when `N_g + N_c·n_t = N_c·n_a`, and
`SU(N_c)` with `n·N_g` quark flavours is asymptotically free at one loop when `2n·N_g < 11·N_c`. Then the number of
families equals the number of colours, and it is odd. With other assignments the anomalies can cancel inside each family
(Ponce, Flórez and Sánchez, arXiv hep-ph/0103100, §2), and then they fix no number of families. -/
theorem families_eq_colours {Nc Ng nt na n : ℕ} (hn : n = 3 ∨ n = 4) (hg : 0 < Ng) (hs : nt + na = Ng)
    (ha : Ng + Nc * nt = Nc * na) (haf : 2 * n * Ng < 11 * Nc) : Ng = Nc ∧ Odd Nc := by
  have hlt : nt < na := by
    by_contra hle
    have h1 : Nc * na ≤ Nc * nt := Nat.mul_le_mul_left Nc (by omega)
    omega
  have h1 : na = nt + 1 := by
    by_contra hne
    have h3 : Nc * (nt + 2) ≤ Nc * na := Nat.mul_le_mul_left Nc (by omega)
    have h4 : Nc * (nt + 2) = Nc * nt + 2 * Nc := by ring
    have h5 : 6 * Ng ≤ 2 * n * Ng := Nat.mul_le_mul_right Ng (by omega)
    omega
  subst h1
  have h6 : Nc * (nt + 1) = Nc * nt + Nc := by ring
  exact ⟨by omega, ⟨nt, by omega⟩⟩

/-- **Baryon triality asks for a multiple of three families** (García-Etxebarria and Montero, arXiv 1808.00009, §4.1,
eq. (4.10), and §4.2, table 1). For a `ℤ₃` symmetry the Dai–Freed anomaly is the number of Weyl fermions of charge `1`
minus the number of charge `2`, modulo `9`. Baryon triality gives `Q, Ū, D̄, L, Ē, H_u` the charges
`0, −1, 1, −1, −1, 1`; with `H_d ↦ −1` the count for `N` families (multiplicities `6, 3, 3, 2, 1`) and the two Higgsino
doublets is `−3N`, which vanishes modulo `9` exactly when `3 ∣ N`. The three is the order of one family's count, `−3`,
in `ℤ₉`. Table 1 prints `H_d ↦ 1`; with that value the count is `4 − 3N`, never `0` modulo `9`, and the couplings
`Q D̄ H_d`, `L Ē H_d` and `H_u H_d` carry charge `2`, so the count here uses `−1`, the value those couplings require. -/
theorem triality_families (N : ℤ) :
    ((9 : ℤ) ∣ N * (6 * 0 + 3 * (-1) + 3 * 1 + 2 * (-1) + 1 * (-1)) + (2 * 1 + 2 * (-1)) ↔ 3 ∣ N) ∧
      ¬ (9 : ℤ) ∣ N * (6 * 0 + 3 * (-1) + 3 * 1 + 2 * (-1) + 1 * (-1)) + (2 * 1 + 2 * 1) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩ <;> omega

/-- **The mod-16 anomaly ties the neutrinos to the families** (García-Etxebarria and Montero, §4.3). Under the `ℤ₄`
of their eq. (4.13), a combination of hypercharge and `B − L`, every Weyl fermion of a family, `ν^c` included, has
charge `1` modulo `4`, and the anomaly vanishes exactly when the number of such fermions is a multiple of `16`. For `N`
families of fifteen and `n` right-handed neutrinos this reads `n ≡ N (mod 16)`: it fixes the neutrinos given the
families, not the number of families. A family with `c` colours and `ν^c` has `4(c + 1)` Weyl fermions, a multiple of
`16` exactly when `c ≡ 3 (mod 4)`; whether a `ℤ₄` giving all of them charge `1` exists for `c ≠ 3` is not
considered. -/
theorem z16_families (N n c : ℕ) :
    (16 ∣ 15 * N + n ↔ n % 16 = N % 16) ∧ (16 ∣ 4 * (c + 1) ↔ c % 4 = 3) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩ <;> omega

/-- **With three colours and `ν^c`, a mod-24 condition makes the number of families a multiple of `3`** (Wang, arXiv
2312.14928, eqs. (6) and (17)). Reduced to two dimensions with one chirality, each Weyl fermion gives a Majorana–Weyl
fermion of chiral central charge `1/2`, and Wang imposes `c₋ ≡ 0 (mod 24)`. With `c` colours and `ν^c` a family has
`4(c + 1)` Weyl fermions, so `N` families give `c₋ = 2(c + 1)N`: three is the least number of families allowed exactly
when `c ≡ 3` or `7 (mod 12)`, and for three colours the condition is `3 ∣ N`. -/
theorem wang_families (c N : ℕ) :
    ((24 ∣ 2 * (c + 1) * 3 ∧ ¬ 24 ∣ 2 * (c + 1) * 1 ∧ ¬ 24 ∣ 2 * (c + 1) * 2) ↔ c % 12 = 3 ∨ c % 12 = 7) ∧
      (24 ∣ 2 * (3 + 1) * N ↔ 3 ∣ N) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩ <;> omega

/-- **An anomaly gives the families only the order of one family's anomaly.** An anomaly is additive: for `N`
identical families it is `N` times one family's anomaly `x`, in an abelian group (`ℤ` for a perturbative anomaly, a
finite group such as `ℤ₉`, `ℤ₁₆` or `ℤ₂₄` for a discrete or global one). So `N` families are anomaly-free exactly
when the order of `x` divides `N`, and the least number of families is that order: a three from an anomaly is the
order of one family's `x`, such as `−3` in `ℤ₉` (`triality_families`) or `8` in `ℤ₂₄` (`wang_families`), so it depends
on the condition imposed and on the content of a family. An integer anomaly allows no positive number of families unless
it vanishes for one. -/
theorem anomaly_families {A : Type*} [AddCommGroup A] (x : A) (N : ℕ) :
    (N • x = 0 ↔ addOrderOf x ∣ N) ∧ (∀ y : ℤ, 0 < N → (N • y = 0 ↔ y = 0)) := by
  refine ⟨addOrderOf_dvd_iff_nsmul_eq_zero.symm, fun y hN => ?_⟩
  rw [nsmul_eq_mul]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · omega
    · exact h
  · rintro rfl
    simp

/-! ### Families from the trace anomaly -/

/-- **The trace-anomaly ray** (Boyle and Turok). For `n₀` conformally coupled real scalars, `nh` Weyl fermions, `n₁`
vectors and `n₀'` dimension-zero scalars on a curved background, Boyle and Turok (arXiv 2110.06258, eqs. (13), (16a) and
(16b)) give the one-loop vacuum energy per mode and the two coefficients `a` and `c` of the trace anomaly as positive
multiples of the three left-hand sides below. All three vanish exactly when `n₀ = 0`, `nh = 4 n₁` and `n₀' = 3 n₁`,
their eq. (17). The coefficients are taken as given; the field theory behind them is not formalised. The two trace
anomalies alone give the same ratios when `n₀ = 0` and no further kinds of field are allowed (G. de Berredo-Peixoto and
I. L. Shapiro, arXiv:hep-th/0101158, eq. (38)). -/
theorem trace_anomaly_ray (n₀ nh n₁ n₀' : ℚ) :
    (n₀ - 2 * nh + 2 * n₁ + 2 * n₀' = 0 ∧ n₀ + 11 / 2 * nh + 62 * n₁ - 28 * n₀' = 0 ∧
      n₀ + 3 * nh + 12 * n₁ - 8 * n₀' = 0) ↔ (n₀ = 0 ∧ nh = 4 * n₁ ∧ n₀' = 3 * n₁) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (8 / 15 : ℚ) * h1 - (2 / 15 : ℚ) * h2 + (3 / 5 : ℚ) * h3
    · linear_combination (-4 / 15 : ℚ) * h1 - (2 / 15 : ℚ) * h2 + (2 / 5 : ℚ) * h3
    · linear_combination (-1 / 30 : ℚ) * h1 - (1 / 15 : ℚ) * h2 + (1 / 10 : ℚ) * h3
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨by ring, by ring, by ring⟩

/-- **Without ordinary scalars (`n₀ = 0`), two of the three conditions suffice.** Write `E`, `a` and `c` for the three
left-hand sides in `trace_anomaly_ray`, in that order. Then `E − a/4 + 9c/8 = (15/8) n₀`; so when `n₀ = 0`, any two of
the vacuum-energy and trace-anomaly conditions imply the third, and when any two hold, the third holds exactly when
`n₀ = 0`. -/
theorem trace_anomaly_relation (n₀ nh n₁ n₀' : ℚ) :
    (n₀ - 2 * nh + 2 * n₁ + 2 * n₀') - (n₀ + 11 / 2 * nh + 62 * n₁ - 28 * n₀') / 4 +
      9 / 8 * (n₀ + 3 * nh + 12 * n₁ - 8 * n₀') = 15 / 8 * n₀ := by
  ring

/-- **The vacuum-energy weight decides `n₀ = 0`.** Give the dimension-zero scalars weight `w` in the vacuum-energy
condition instead of Boyle and Turok's `2`. The three conditions force `n₀ = 0` exactly when `w = 2`; otherwise
`(48(2 − w), 80 + 20w, 32 − w, 90)` solves them, with all entries non-negative only for `−4 ≤ w ≤ 2`. Cline and Hell
(arXiv 2603.05683, eq. (62)) write the weight as `s₁ + s₂`, the signs of the `iε` prescriptions of the two fields of
a dimension-zero scalar; `w = 2` needs both positive, which gives the ghost among them positive energy and negative
norm. -/
theorem trace_anomaly_weight (w : ℚ) :
    (∀ n₀ nh n₁ n₀' : ℚ, n₀ - 2 * nh + 2 * n₁ + w * n₀' = 0 → n₀ + 11 / 2 * nh + 62 * n₁ - 28 * n₀' = 0 →
      n₀ + 3 * nh + 12 * n₁ - 8 * n₀' = 0 → n₀ = 0) ↔ w = 2 := by
  constructor
  · intro h
    have h0 := h (48 * (2 - w)) (80 + 20 * w) (32 - w) 90 (by ring) (by ring) (by ring)
    linarith
  · rintro rfl n₀ nh n₁ n₀' h1 h2 h3
    linear_combination (8 / 15 : ℚ) * h1 - (2 / 15 : ℚ) * h2 + (3 / 5 : ℚ) * h3

/-- **Colours and families from `nh = 4 n₁`.** Take the gauge algebra `su(2) ⊕ su(n) ⊕ u(1)`, with `n * n + 3`
vectors, and `N` copies of the family `Q, u^c, d^c, L, e^c, ν^c` with `n` colours, `4n + 4` Weyl fermions each. The
condition `nh = 4 n₁` of `trace_anomaly_ray` holds exactly for `n = 1, N = 2` and for `n = 3, N = 3`. Without `ν^c`,
`4n + 3` Weyl fermions per family, it holds exactly for `n = N = 4`. -/
theorem trace_anomaly_colours {n N : ℕ} (hn : 1 ≤ n) :
    (N * (4 * n + 4) = 4 * (n * n + 3) ↔ (n = 1 ∧ N = 2) ∨ (n = 3 ∧ N = 3)) ∧
      (N * (4 * n + 3) = 4 * (n * n + 3) ↔ n = 4 ∧ N = 4) := by
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · have hn3 : n ≤ 3 := by
      by_contra hc
      have h4 : 4 ≤ n := by omega
      rcases Nat.lt_or_ge N n with hN | hN
      · have hN' : N + 1 ≤ n := by omega
        have h5 : (N + 1) * (4 * n + 4) ≤ n * (4 * n + 4) := Nat.mul_le_mul_right (4 * n + 4) hN'
        nlinarith
      · have h5 : n * (4 * n + 4) ≤ N * (4 * n + 4) := Nat.mul_le_mul_right (4 * n + 4) hN
        nlinarith
    interval_cases n <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega
  · have hn4 : n ≤ 4 := by
      by_contra hc
      have h5 : 5 ≤ n := by omega
      rcases Nat.lt_or_ge N n with hN | hN
      · have hN' : N + 1 ≤ n := by omega
        have h6 : (N + 1) * (4 * n + 3) ≤ n * (4 * n + 3) := Nat.mul_le_mul_right (4 * n + 3) hN'
        nlinarith
      · have h6 : n * (4 * n + 3) ≤ N * (4 * n + 3) := Nat.mul_le_mul_right (4 * n + 3) hN
        nlinarith
    interval_cases n <;> omega
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **Families from the trace anomaly.** For the gauge algebra `su(2) ⊕ su(n) ⊕ u(1)` with `N` families
`Q, u^c, d^c, L, e^c, ν^c` of `n` colours, `n₀` conformally coupled real scalars and `n₀'` dimension-zero scalars, the
vacuum energy and both trace-anomaly coefficients of `trace_anomaly_ray` vanish exactly when `n₀ = 0` and either
`n = 1, N = 2, n₀' = 12` or `n = 3, N = 3, n₀' = 36`. With more than one colour the only solution is three colours,
three families and 36 dimension-zero scalars, Boyle and Turok's solution for the Standard Model; it needs `ν^c`
(`trace_anomaly_colours`) and leaves no room for an elementary Higgs field (`n₀ = 0`). -/
theorem trace_anomaly_families {n N n₀ n₀' : ℕ} (hn : 1 ≤ n) :
    ((n₀ : ℚ) - 2 * (N * (4 * n + 4)) + 2 * (n * n + 3) + 2 * n₀' = 0 ∧
        (n₀ : ℚ) + 11 / 2 * (N * (4 * n + 4)) + 62 * (n * n + 3) - 28 * n₀' = 0 ∧
        (n₀ : ℚ) + 3 * (N * (4 * n + 4)) + 12 * (n * n + 3) - 8 * n₀' = 0) ↔
      n₀ = 0 ∧ ((n = 1 ∧ N = 2 ∧ n₀' = 12) ∨ (n = 3 ∧ N = 3 ∧ n₀' = 36)) := by
  rw [trace_anomaly_ray]
  constructor
  · rintro ⟨h0, h1, h2⟩
    have h1' : N * (4 * n + 4) = 4 * (n * n + 3) := by exact_mod_cast h1
    have h2' : n₀' = 3 * (n * n + 3) := by exact_mod_cast h2
    refine ⟨by exact_mod_cast h0, ?_⟩
    rcases (trace_anomaly_colours hn).1.1 h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, by omega⟩
    · exact Or.inr ⟨rfl, rfl, by omega⟩
  · rintro ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ <;> norm_num

/-- **With three colours the count gives three families exactly when each has four colour singlets.** A family has the
twelve coloured Weyl fermions of `Q, u^c, d^c` and `L` colour singlets (four in the Standard Model with `ν^c`: two in
the lepton doublet, `e^c` and `ν^c`). The condition `nh = 4 n₁ = 48` of `trace_anomaly_ray` holds for `N` such families
exactly when `(L, N) = (0, 4), (4, 3), (12, 2)` or `(36, 1)`: beside the doublet and `e^c`, one `ν^c` per family for
three families, nine for two and 33 for one. -/
theorem trace_anomaly_singlets {L N : ℕ} :
    N * (12 + L) = 48 ↔ (L = 0 ∧ N = 4) ∨ (L = 4 ∧ N = 3) ∨ (L = 12 ∧ N = 2) ∨ (L = 36 ∧ N = 1) := by
  constructor
  · intro h
    have hN : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0
        omega
      · omega
    have h2 : 1 * (12 + L) ≤ N * (12 + L) := Nat.mul_le_mul_right (12 + L) hN
    have hL : L ≤ 36 := by nlinarith
    interval_cases L <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega

/-- **The left-right and Pati-Salam vectors give no solution with three colours.** Keep the families of
`trace_anomaly_colours`, `n ≥ 1`, but count the vectors of a larger algebra: `su(2) ⊕ su(2) ⊕ su(n) ⊕ u(1)` (left-right,
`n * n + 6` vectors) or `su(n + 1) ⊕ su(2) ⊕ su(2)` (Pati-Salam, `n * n + 2 * n + 6`). Then `nh = 4 n₁` holds only for
`n = N = 6` in the first case and only for `n = 4, N = 6` in the second: never with three colours. -/
theorem trace_anomaly_vectors {n N : ℕ} (hn : 1 ≤ n) :
    (N * (4 * n + 4) = 4 * (n * n + 6) ↔ n = 6 ∧ N = 6) ∧
      (N * (4 * n + 4) = 4 * (n * n + 2 * n + 6) ↔ n = 4 ∧ N = 6) := by
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · have hn6 : n ≤ 6 := by
      by_contra hc
      have h7 : 7 ≤ n := by omega
      rcases Nat.lt_or_ge N n with hN | hN
      · have hN' : N + 1 ≤ n := by omega
        have h5 : (N + 1) * (4 * n + 4) ≤ n * (4 * n + 4) := Nat.mul_le_mul_right (4 * n + 4) hN'
        nlinarith
      · have h5 : n * (4 * n + 4) ≤ N * (4 * n + 4) := Nat.mul_le_mul_right (4 * n + 4) hN
        nlinarith
    interval_cases n <;> omega
  · rintro ⟨rfl, rfl⟩
    omega
  · have hn4 : n ≤ 4 := by
      by_contra hc
      have h5 : 5 ≤ n := by omega
      rcases Nat.lt_or_ge N (n + 2) with hN | hN
      · have hN' : N ≤ n + 1 := by omega
        have h6 : N * (4 * n + 4) ≤ (n + 1) * (4 * n + 4) := Nat.mul_le_mul_right (4 * n + 4) hN'
        nlinarith
      · have h6 : (n + 2) * (4 * n + 4) ≤ N * (4 * n + 4) := Nat.mul_le_mul_right (4 * n + 4) hN
        nlinarith
    interval_cases n <;> omega
  · rintro ⟨rfl, rfl⟩
    omega

/-- **The one-colour solution is vector-like if each family is anomaly-free.** For `n = 1` the family of
`trace_anomaly_colours` is two doublets `Q, L` and four singlets `u^c, d^c, e^c, ν^c` of `su(2) ⊕ u(1)`. If the
anomalies `SU(2)²U(1)`, gravitational and `U(1)³` of the family vanish, then `Y_L = −Y_Q` and the singlets fall into two
pairs of opposite hypercharge, so every field has a gauge-invariant mass partner. Hence, if each family is anomaly-free
(as in an anomaly-free theory with identical families), three colours and three families is the only chiral solution of
`trace_anomaly_families`. -/
theorem trace_anomaly_one_colour {yQ yu yd yL ye yn : ℚ} (h2 : yQ + yL = 0)
    (hg : 2 * yQ + yu + yd + 2 * yL + ye + yn = 0)
    (hc : 2 * yQ ^ 3 + yu ^ 3 + yd ^ 3 + 2 * yL ^ 3 + ye ^ 3 + yn ^ 3 = 0) :
    yL = -yQ ∧ ((yu + yd = 0 ∧ ye + yn = 0) ∨ (yu + ye = 0 ∧ yd + yn = 0) ∨
      (yu + yn = 0 ∧ yd + ye = 0)) := by
  have hL : yL = -yQ := by linarith
  have hn : yn = -(yu + yd + ye) := by linarith
  subst hL hn
  refine ⟨rfl, ?_⟩
  have key : (yu + yd) * ((yd + ye) * (ye + yu)) = 0 := by linear_combination (-1 / 3 : ℚ) * hc
  rcases mul_eq_zero.1 key with h | h
  · exact Or.inl ⟨h, by linarith⟩
  · rcases mul_eq_zero.1 h with h' | h'
    · exact Or.inr (Or.inr ⟨by linarith, h'⟩)
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)

/-- `8 s² < 2 ^ s` from `s = 10` on: the bound behind `trace_anomaly_spinor` and `trace_anomaly_three_blocks`. -/
private theorem eight_sq_lt_two_pow {s : ℕ} (hs : 10 ≤ s) : 8 * (s * s) < 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith

/-- **Spinor families: the count leaves five two-block solutions.** Give `S(U(m) × U(n))`, which has `m² + n² − 1`
vectors, families equal to the even exterior algebra of `C^{m+n}`, the chiral spinor of `Spin(2(m + n))`:
`2^{m+n−1}` Weyl fermions, with no choice of particles. For `(2, 3)` this is one Standard Model family with `ν^c`,
hypercharges included. The condition `nh = 4 n₁` of `trace_anomaly_ray`, `N · 2^{m+n−1} = 4(m² + n² − 1)`, written
here without subtraction, holds with `1 ≤ m ≤ n` exactly for `(m, n, N) = (1, 1, 2), (1, 2, 4), (1, 4, 4), (2, 3, 3)`
and `(1, 8, 1)`. A direct check (this project), made after the answer was known. -/
theorem trace_anomaly_spinor {m n N : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    N * 2 ^ (m + n) + 8 = 8 * (m * m + n * n) ↔
      (m = 1 ∧ n = 1 ∧ N = 2) ∨ (m = 1 ∧ n = 2 ∧ N = 4) ∨ (m = 1 ∧ n = 4 ∧ N = 4) ∨
        (m = 2 ∧ n = 3 ∧ N = 3) ∨ (m = 1 ∧ n = 8 ∧ N = 1) := by
  constructor
  · intro h
    have hN1 : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0
        nlinarith
      · omega
    have hs : m + n ≤ 9 := by
      by_contra hc
      have h1 := eight_sq_lt_two_pow (s := m + n) (by omega)
      have h2 : 1 * 2 ^ (m + n) ≤ N * 2 ^ (m + n) := Nat.mul_le_mul_right (2 ^ (m + n)) hN1
      have h3 : m * m + n * n ≤ (m + n) * (m + n) := by nlinarith
      linarith
    have hm4 : m ≤ 4 := by omega
    have hn8 : n ≤ 8 := by omega
    interval_cases m <;> interval_cases n <;> norm_num at h ⊢ <;> omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num

/-- **With two blocks, both of size at least `2`, only the Standard Model remains.** In `trace_anomaly_spinor`, asking
for `m, n ≥ 2` leaves only `S(U(2) × U(3))` with three families: one condition gives the gauge group and the number of
families together. The inputs are the two-block class, the spinor family, `m, n ≥ 2` and Boyle and Turok's
physical hypothesis. -/
theorem trace_anomaly_spinor_two {m n N : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    N * 2 ^ (m + n) + 8 = 8 * (m * m + n * n) ↔ m = 2 ∧ n = 3 ∧ N = 3 := by
  rw [trace_anomaly_spinor (by omega) hmn]
  constructor
  · rintro (⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | h | ⟨rfl, -, -⟩)
    all_goals omega
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- **A third block lets in a one-family model.** For `S(U(a) × U(b) × U(c))` (`a² + b² + c² − 1` vectors) with the
even exterior algebra of `C^{a+b+c}` per family and every block of size at least `2`, the condition holds exactly for
`(a, b, c, N) = (2, 2, 3, 1)`: one family of 64 Weyl fermions, the chiral spinor of `Spin(14)`, which is chiral and
anomaly-free. So `trace_anomaly_spinor_two` also needs the restriction to two blocks. -/
theorem trace_anomaly_three_blocks {a b c N : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    N * 2 ^ (a + b + c) + 8 = 8 * (a * a + b * b + c * c) ↔ a = 2 ∧ b = 2 ∧ c = 3 ∧ N = 1 := by
  constructor
  · intro h
    have hN1 : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0
        nlinarith
      · omega
    have hs : a + b + c ≤ 9 := by
      by_contra hc
      have h1 := eight_sq_lt_two_pow (s := a + b + c) (by omega)
      have h2 : 1 * 2 ^ (a + b + c) ≤ N * 2 ^ (a + b + c) := Nat.mul_le_mul_right (2 ^ (a + b + c)) hN1
      have h3 : a * a + b * b + c * c ≤ (a + b + c) * (a + b + c) := by nlinarith
      linarith
    have ha3 : a ≤ 3 := by omega
    have hb3 : b ≤ 3 := by omega
    have hc5 : c ≤ 5 := by omega
    interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at h ⊢ <;> omega
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    norm_num

/-- **The spinor count and the lock test leave four two-block solutions.** Of the five pairs the spinor count allows
(`trace_anomaly_spinor`), exactly four have a lock that passes the test over an imaginary quadratic field
(`lock_quadratic_pairs`): `(1, 1)`, `(1, 2)`, `(1, 4)` and `(2, 3)`, with locks of order 1, 2, 4 and 6; `(1, 8)`, with a
lock of order 8, fails. The largest lock among the four, of order 6, is that of `S(U(2) × U(3))`, with three families;
the lock of order 4, over `ℚ(i)`, goes with `S(U(1) × U(4))` and four. So with the spinor count, the largest lock the
test allows picks the Standard Model's group and its three families without asking for the smallest group. Both
selections were found knowing the answer, and the count rests on Boyle and Turok's hypothesis. -/
theorem trace_anomaly_spinor_lock {m n N : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (N * 2 ^ (m + n) + 8 = 8 * (m * m + n * n) ∧ (Nat.lcm m n).totient ≤ 2) ↔
      (m = 1 ∧ n = 1 ∧ N = 2) ∨ (m = 1 ∧ n = 2 ∧ N = 4) ∨ (m = 1 ∧ n = 4 ∧ N = 4) ∨
        (m = 2 ∧ n = 3 ∧ N = 3) := by
  rw [trace_anomaly_spinor hm hmn, lock_quadratic_pairs hm hmn]
  constructor
  · rintro ⟨h | h | h | h | ⟨rfl, rfl, rfl⟩, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · revert h2
      decide
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide

/-! ### Spinor families: anomalies and chirality -/

/-- Moments of the subset sums `σ_t = ∑_{i ∈ t} h i` over all subsets `t ⊆ U`, up to the third. With
`n = |U|`, `p₁ = ∑ h` and `p₂ = ∑ h²` they are `2ⁿ`, `2ⁿ⁻¹ p₁`, `2ⁿ⁻² (p₁² + p₂)` and
`2ⁿ⁻³ (p₁³ + 3 p₁ p₂)`. -/
private theorem subset_moments {ι : Type*} [DecidableEq ι] (h : ι → ℚ) (U : Finset ι) :
    ∑ _t ∈ U.powerset, (1 : ℚ) = 2 ^ U.card ∧
      2 * ∑ t ∈ U.powerset, ∑ i ∈ t, h i = 2 ^ U.card * ∑ i ∈ U, h i ∧
      4 * ∑ t ∈ U.powerset, (∑ i ∈ t, h i) ^ 2 = 2 ^ U.card * ((∑ i ∈ U, h i) ^ 2 + ∑ i ∈ U, h i ^ 2) ∧
      8 * ∑ t ∈ U.powerset, (∑ i ∈ t, h i) ^ 3 =
        2 ^ U.card * ((∑ i ∈ U, h i) ^ 3 + 3 * (∑ i ∈ U, h i) * ∑ i ∈ U, h i ^ 2) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert x U hx ih =>
    obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
    have hs : ∀ t ∈ U.powerset, ∑ i ∈ insert x t, h i = h x + ∑ i ∈ t, h i := fun t ht =>
      Finset.sum_insert fun hxt => hx (Finset.mem_powerset.1 ht hxt)
    have e1 : ∑ t ∈ U.powerset, ∑ i ∈ insert x t, h i =
        h x * ∑ _t ∈ U.powerset, (1 : ℚ) + ∑ t ∈ U.powerset, ∑ i ∈ t, h i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t ht => by rw [hs t ht]; ring
    have e2 : ∑ t ∈ U.powerset, (∑ i ∈ insert x t, h i) ^ 2 =
        h x ^ 2 * ∑ _t ∈ U.powerset, (1 : ℚ) + 2 * h x * ∑ t ∈ U.powerset, ∑ i ∈ t, h i +
          ∑ t ∈ U.powerset, (∑ i ∈ t, h i) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t ht => by rw [hs t ht]; ring
    have e3 : ∑ t ∈ U.powerset, (∑ i ∈ insert x t, h i) ^ 3 =
        h x ^ 3 * ∑ _t ∈ U.powerset, (1 : ℚ) + 3 * h x ^ 2 * ∑ t ∈ U.powerset, ∑ i ∈ t, h i +
          3 * h x * ∑ t ∈ U.powerset, (∑ i ∈ t, h i) ^ 2 + ∑ t ∈ U.powerset, (∑ i ∈ t, h i) ^ 3 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t ht => by rw [hs t ht]; ring
    rw [Finset.sum_powerset_insert hx, Finset.sum_powerset_insert hx, Finset.sum_powerset_insert hx,
      Finset.sum_powerset_insert hx, e1, e2, e3, Finset.card_insert_of_notMem hx, Finset.sum_insert hx,
      Finset.sum_insert hx]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination 2 * ih0
    · linear_combination 2 * ih1 + 2 * h x * ih0
    · linear_combination 2 * ih2 + 4 * h x ^ 2 * ih0 + 4 * h x * ih1
    · linear_combination 2 * ih3 + 8 * h x ^ 3 * ih0 + 12 * h x ^ 2 * ih1 + 6 * h x * ih2

/-- Alternating moments of the subset sums, up to the third: for `j ≤ 3`, `A_j = ∑_{t ⊆ U} (−1)^{|t|} σ_t^j` vanishes
when `|U| > j`, and when `|U| = j` it is `(−1)^j j! ∏_{i ∈ U} h i` (finite differences of a degree-`j` polynomial). -/
private theorem subset_moments_alt {ι : Type*} [DecidableEq ι] (h : ι → ℚ) (U : Finset ι) :
    (1 ≤ U.card → ∑ t ∈ U.powerset, (-1 : ℚ) ^ t.card = 0) ∧
      (U.card = 0 → ∑ t ∈ U.powerset, (-1 : ℚ) ^ t.card = 1) ∧
      (2 ≤ U.card → ∑ t ∈ U.powerset, (-1 : ℚ) ^ t.card * ∑ i ∈ t, h i = 0) ∧
      (U.card = 1 → ∑ t ∈ U.powerset, (-1 : ℚ) ^ t.card * ∑ i ∈ t, h i = -∏ i ∈ U, h i) ∧
      (3 ≤ U.card → ∑ t ∈ U.powerset, (-1 : ℚ) ^ t.card * (∑ i ∈ t, h i) ^ 2 = 0) ∧
      (U.card = 2 → ∑ t ∈ U.powerset, (-1 : ℚ) ^ t.card * (∑ i ∈ t, h i) ^ 2 = 2 * ∏ i ∈ U, h i) ∧
      (4 ≤ U.card → ∑ t ∈ U.powerset, (-1 : ℚ) ^ t.card * (∑ i ∈ t, h i) ^ 3 = 0) ∧
      (U.card = 3 → ∑ t ∈ U.powerset, (-1 : ℚ) ^ t.card * (∑ i ∈ t, h i) ^ 3 = -6 * ∏ i ∈ U, h i) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert x U hx ih =>
    obtain ⟨a0, a0', a1, a1', a2, a2', -, -⟩ := ih
    have hs : ∀ t ∈ U.powerset, ∑ i ∈ insert x t, h i = h x + ∑ i ∈ t, h i := fun t ht =>
      Finset.sum_insert fun hxt => hx (Finset.mem_powerset.1 ht hxt)
    have hc : ∀ t ∈ U.powerset, (insert x t).card = t.card + 1 := fun t ht =>
      Finset.card_insert_of_notMem fun hxt => hx (Finset.mem_powerset.1 ht hxt)
    have g0 : ∑ t ∈ U.powerset, (-1 : ℚ) ^ (insert x t).card = -∑ t ∈ U.powerset, (-1 : ℚ) ^ t.card := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun t ht => by rw [hc t ht]; ring
    have g1 : ∑ t ∈ U.powerset, (-1 : ℚ) ^ (insert x t).card * ∑ i ∈ insert x t, h i =
        -(h x * ∑ t ∈ U.powerset, (-1 : ℚ) ^ t.card) - ∑ t ∈ U.powerset, (-1 : ℚ) ^ t.card * ∑ i ∈ t, h i := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t ht => by rw [hc t ht, hs t ht]; ring
    have g2 : ∑ t ∈ U.powerset, (-1 : ℚ) ^ (insert x t).card * (∑ i ∈ insert x t, h i) ^ 2 =
        -(h x ^ 2 * ∑ t ∈ U.powerset, (-1 : ℚ) ^ t.card) -
          2 * h x * ∑ t ∈ U.powerset, (-1 : ℚ) ^ t.card * ∑ i ∈ t, h i -
          ∑ t ∈ U.powerset, (-1 : ℚ) ^ t.card * (∑ i ∈ t, h i) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t ht => by rw [hc t ht, hs t ht]; ring
    have g3 : ∑ t ∈ U.powerset, (-1 : ℚ) ^ (insert x t).card * (∑ i ∈ insert x t, h i) ^ 3 =
        -(h x ^ 3 * ∑ t ∈ U.powerset, (-1 : ℚ) ^ t.card) -
          3 * h x ^ 2 * ∑ t ∈ U.powerset, (-1 : ℚ) ^ t.card * ∑ i ∈ t, h i -
          3 * h x * ∑ t ∈ U.powerset, (-1 : ℚ) ^ t.card * (∑ i ∈ t, h i) ^ 2 -
          ∑ t ∈ U.powerset, (-1 : ℚ) ^ t.card * (∑ i ∈ t, h i) ^ 3 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t ht => by rw [hc t ht, hs t ht]; ring
    rw [Finset.sum_powerset_insert hx, Finset.sum_powerset_insert hx, Finset.sum_powerset_insert hx,
      Finset.sum_powerset_insert hx, g0, g1, g2, g3, Finset.card_insert_of_notMem hx, Finset.prod_insert hx]
    refine ⟨fun _ => by ring, fun hn => absurd hn (by omega), fun hn => ?_, fun hn => ?_, fun hn => ?_,
      fun hn => ?_, fun hn => ?_, fun hn => ?_⟩
    · rw [a0 (by omega)]
      ring
    · rw [a0' (by omega), Finset.card_eq_zero.1 (show U.card = 0 by omega), Finset.prod_empty]
      ring
    · rw [a0 (by omega), a1 (by omega)]
      ring
    · rw [a0 (by omega), a1' (by omega)]
      ring
    · rw [a0 (by omega), a1 (by omega), a2 (by omega)]
      ring
    · rw [a0 (by omega), a1 (by omega), a2' (by omega)]
      ring

/-- **Spinor families are free of perturbative gauge anomalies, except over three indices.** Take a family to be the
even exterior algebra of `C^s` (the chiral spinor of `Spin(2s)`), whose weights along a diagonal direction `h` of
`su(s)` (so `∑ h = 0`) are the sums `σ_t = ∑_{i ∈ t} h i` over the subsets `t` of even size of a set `U` with `s`
elements. The cubic sum `∑ σ_t³` is the cubic gauge anomaly along `h`: it vanishes for every such `h` when `s ≥ 4`,
while for `s = 3` it is `−∑ h³`, which is not zero in general (the even part of `C³` is `1 + 3̄`; for `h = (1, 1, −2)`
it is `6`). The linear sum, the mixed gauge-gravitational anomaly, vanishes for `s ≥ 2`. The identities are polynomial
in `h` with rational coefficients, so they hold for real `h` too. Every element of `su(s)` is conjugate to a diagonal
one, and mixed anomalies follow by polarisation, so this covers every subgroup of `SU(s)`, among them every
`S(U(n₁) × ⋯ × U(n_k))` with `∑ nᵢ = s` (textbook, not formalised; Roepstorff's eq. (23) states the anomaly on all of
`su(s)`). For `s ≥ 4` global anomalies on manifolds with a spin structure cancel too (not formalised): the family is the
restriction of a representation of `SU(s)` with no perturbative anomaly, and `Ω₅^Spin(BSU(s)) = 0` for `s > 2`
(García-Etxebarria and Montero, arXiv 1808.00009, eq. (3.25)), so it has none on any subgroup, as they argue for the
Standard Model inside `SU(5)`. Exterior-algebra families and the exceptional role of `SU(3)` are in Roepstorff (2000);
the proof here goes through the moments of the subset sums, with and without the signs `(−1)^{|t|}`. -/
theorem spinor_family_anomaly {ι : Type*} [DecidableEq ι] (h : ι → ℚ) (U : Finset ι)
    (h0 : ∑ i ∈ U, h i = 0) :
    (2 ≤ U.card → ∑ t ∈ U.powerset.filter (fun t => Even t.card), ∑ i ∈ t, h i = 0) ∧
      (4 ≤ U.card → ∑ t ∈ U.powerset.filter (fun t => Even t.card), (∑ i ∈ t, h i) ^ 3 = 0) ∧
      (U.card = 3 →
        ∑ t ∈ U.powerset.filter (fun t => Even t.card), (∑ i ∈ t, h i) ^ 3 = -∑ i ∈ U, h i ^ 3) := by
  have key : ∀ f : Finset ι → ℚ, 2 * ∑ t ∈ U.powerset.filter (fun t => Even t.card), f t =
      ∑ t ∈ U.powerset, f t + ∑ t ∈ U.powerset, (-1 : ℚ) ^ t.card * f t := by
    intro f
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases Nat.even_or_odd t.card with he | ho
    · rw [ite_eq_left he, he.neg_one_pow]
      ring
    · rw [ite_eq_right (Nat.not_even_iff_odd.2 ho), ho.neg_one_pow]
      ring
  have k1 : 2 * ∑ t ∈ U.powerset.filter (fun t => Even t.card), ∑ i ∈ t, h i =
      ∑ t ∈ U.powerset, ∑ i ∈ t, h i + ∑ t ∈ U.powerset, (-1 : ℚ) ^ t.card * ∑ i ∈ t, h i := key _
  have k3 : 2 * ∑ t ∈ U.powerset.filter (fun t => Even t.card), (∑ i ∈ t, h i) ^ 3 =
      ∑ t ∈ U.powerset, (∑ i ∈ t, h i) ^ 3 + ∑ t ∈ U.powerset, (-1 : ℚ) ^ t.card * (∑ i ∈ t, h i) ^ 3 :=
    key _
  obtain ⟨-, m1, -, m3⟩ := subset_moments h U
  obtain ⟨-, -, a1, -, -, -, a3, a3'⟩ := subset_moments_alt h U
  refine ⟨fun hn => ?_, fun hn => ?_, fun hn => ?_⟩
  · linear_combination (1 / 2 : ℚ) * k1 + (1 / 2 : ℚ) * a1 hn + (1 / 4 : ℚ) * m1 +
      (1 / 4 : ℚ) * 2 ^ U.card * h0
  · linear_combination (1 / 2 : ℚ) * k3 + (1 / 2 : ℚ) * a3 hn + (1 / 16 : ℚ) * m3 +
      (1 / 16 : ℚ) * 2 ^ U.card * ((∑ i ∈ U, h i) ^ 2 + 3 * ∑ i ∈ U, h i ^ 2) * h0
  · have e := a3' hn
    rw [hn] at m3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hn
    have ha : a ∉ ({b, c} : Finset ι) := by simp [hab, hac]
    have hb : b ∉ ({c} : Finset ι) := by simp [hbc]
    have q1 : ∑ i ∈ ({a, b, c} : Finset ι), h i = h a + h b + h c := by
      rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton]
      ring
    have q3 : ∑ i ∈ ({a, b, c} : Finset ι), h i ^ 3 = h a ^ 3 + h b ^ 3 + h c ^ 3 := by
      rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton]
      ring
    have p : ∏ i ∈ ({a, b, c} : Finset ι), h i = h a * h b * h c := by
      rw [Finset.prod_insert ha, Finset.prod_insert hb, Finset.prod_singleton]
      ring
    linear_combination (1 / 2 : ℚ) * k3 + (1 / 16 : ℚ) * m3 +
      (1 / 2 : ℚ) * ((∑ i ∈ ({a, b, c} : Finset ι), h i) ^ 2 + 3 * ∑ i ∈ ({a, b, c} : Finset ι), h i ^ 2) * h0 +
      (1 / 2 : ℚ) * e - 3 * p + q3 +
      (h a ^ 2 + h b ^ 2 + h c ^ 2 - h a * h b - h b * h c - h c * h a) * (h0 - q1)

/-- **For even `s` the spinor family is not chiral.** If `|U|` is even, taking complements `t ↦ U \ t` maps the subsets
of even size to themselves and, when `∑ h = 0`, changes the sign of every weight `σ_t`. So for every function `g` the
sums of `g(σ_t)` and of `g(−σ_t)` over the even subsets agree: the weights are symmetric under `σ ↦ −σ`, and the
family is equivalent to its conjugate. For even `s` the wedge pairing `Λ^k × Λ^{s−k} → Λ^s` is moreover a symmetric
`SU(s)`-invariant form on it, so under any subgroup of `SU(s)` every fermion can have a gauge-invariant mass
(textbook, not formalised). -/
theorem spinor_family_conjugate {ι : Type*} [DecidableEq ι] (h : ι → ℚ) (U : Finset ι) (hU : Even U.card)
    (h0 : ∑ i ∈ U, h i = 0) (g : ℚ → ℚ) :
    ∑ t ∈ U.powerset.filter (fun t => Even t.card), g (∑ i ∈ t, h i) =
      ∑ t ∈ U.powerset.filter (fun t => Even t.card), g (-∑ i ∈ t, h i) := by
  have hmem : ∀ t ∈ U.powerset.filter (fun t => Even t.card),
      U \ t ∈ U.powerset.filter (fun t => Even t.card) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_powerset] at ht ⊢
    refine ⟨Finset.sdiff_subset, ?_⟩
    have h1 := Finset.card_sdiff_of_subset ht.1
    have h2 := Finset.card_le_card ht.1
    have h3 : (U \ t).card + t.card = U.card := by omega
    rw [← h3, Nat.even_add] at hU
    exact hU.2 ht.2
  refine Finset.sum_nbij' (fun t => U \ t) (fun t => U \ t) hmem hmem ?_ ?_ ?_
  · intro t ht
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 (Finset.mem_filter.1 ht).1)
  · intro t ht
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 (Finset.mem_filter.1 ht).1)
  · intro t ht
    have hs := Finset.sum_sdiff (Finset.mem_powerset.1 (Finset.mem_filter.1 ht).1) (f := h)
    show g (∑ i ∈ t, h i) = g (-∑ i ∈ U \ t, h i)
    congr 1
    linarith

/-- **For odd `s ≥ 3` the spinor family is chiral.** The centre of `SU(s)`, the scalars whose `s`-th power is `1`,
lies in every `S(U(n₁) × ⋯ × U(n_k))`. Let `ζ` be a primitive `s`-th root of unity; the scalar `ζ` acts on `Λ^k C^s`,
the subsets of size `k`, by `ζ^k`. The family has no state on which it acts by `ζ`, since no even `k ≤ s` is `1`
modulo `s`; its conjugate, on which it acts by `ζ^{−k}`, has `s` of them, the subsets of size `s − 1`. So the family
is not equivalent to its conjugate under any subgroup of `SU(s)` that contains the centre. Under a subgroup without
it, such as `SU(4) ⊂ SU(5)`, it can be: for `(1, 4)` only the `U(1)` makes the family chiral (a check made in this
project, not formalised). -/
theorem spinor_family_centre {s : ℕ} (hs : 3 ≤ s) (hodd : Odd s) :
    ((Finset.univ : Finset (Fin s)).powerset.filter (fun t => Even t.card ∧ t.card % s = 1)).card = 0 ∧
      ((Finset.univ : Finset (Fin s)).powerset.filter (fun t => Even t.card ∧ t.card % s = s - 1)).card = s := by
  have hle : ∀ t : Finset (Fin s), t.card ≤ s := fun t => by
    simpa using Finset.card_le_univ t
  have he1 : Even (s - 1) := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  constructor
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro t - ⟨he, hm⟩
    rcases (hle t).lt_or_eq with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at hm
      rw [hm] at he
      exact absurd he (by decide)
    · rw [heq, Nat.mod_self] at hm
      omega
  · have hset : (Finset.univ : Finset (Fin s)).powerset.filter (fun t => Even t.card ∧ t.card % s = s - 1) =
        Finset.powersetCard (s - 1) Finset.univ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨-, hm⟩
        rcases (hle t).lt_or_eq with hlt | heq
        · rwa [Nat.mod_eq_of_lt hlt] at hm
        · rw [heq, Nat.mod_self] at hm
          omega
      · intro hc
        refine ⟨by rw [hc]; exact he1, ?_⟩
        rw [hc, Nat.mod_eq_of_lt (show s - 1 < s by omega)]
    rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_symm (show 1 ≤ s by omega),
      Nat.choose_one_right]

/-- **Two blocks, two theories.** Add to the spinor count of `trace_anomaly_spinor` three conditions on
`S(U(m) × U(n))`: the family is chiral, which for spinor families means `m + n` odd (`spinor_family_conjugate`,
`spinor_family_centre`; the singlet `Λ⁰`, `ν^c` for `(2, 3)`, can still take a mass); it is free of perturbative gauge
anomalies, which for `m, n ≥ 1` means `m + n ≠ 3` (`spinor_family_anomaly` covers `m + n ≥ 4`, for `m + n = 2` every
weight is `0`, and for `m + n = 3` the `U(1)³` anomaly of `S(U(1) × U(2))` along `diag(−2, 1, 1)` is `6`); and its lock
passes the test over an imaginary quadratic field (`lock_quadratic_pairs`). Exactly two theories remain: `(1, 4)` with
four families, whose lock of order 4 is rational exactly over `ℚ(i)`, and `(2, 3)` with three, whose lock of order 6 is
rational exactly over `ℚ(√−3)`; these are the two imaginary quadratic fields with roots of unity other than `±1`
(`quadratic_roots_of_unity`). Chirality removes `(1, 1)`, the anomaly removes `(1, 2)`, and the lock test removes only
`(1, 8)`: that the survivors use the two special fields follows from their lock orders, and is not evidence. The
selection is over-determined: among the five two-block solutions, `φ(lcm(m, n)) = 2` alone leaves the same two
(`trace_anomaly_spinor_fields`), and so do more than one family with chirality and anomaly freedom (read off the list in
`trace_anomaly_spinor`). Global anomalies do not change this: for `m + n ≥ 4` they cancel, by the argument in
`spinor_family_anomaly` (not formalised); in particular an `SU(2)` block carries `2^{m+n−3}` doublets, an even number.
Under its `SU(4)` alone the `(1, 4)` family is equivalent to its conjugate, so its chirality rests on the `U(1)` (a
check made in this project, not formalised). Found after the answer was known; the count rests on Boyle and Turok's
hypothesis. -/
theorem trace_anomaly_spinor_chiral {m n N : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (N * 2 ^ (m + n) + 8 = 8 * (m * m + n * n) ∧ Odd (m + n) ∧ m + n ≠ 3 ∧ (Nat.lcm m n).totient ≤ 2) ↔
      (m = 1 ∧ n = 4 ∧ N = 4) ∨ (m = 2 ∧ n = 3 ∧ N = 3) := by
  constructor
  · rintro ⟨h1, hodd, h3, hl⟩
    rcases (trace_anomaly_spinor_lock hm hmn).1 ⟨h1, hl⟩ with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact absurd hodd (by decide)
    · exact (h3 rfl).elim
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl, rfl⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide

/-- `4 s² ≤ 2^s` from `s = 8` on. -/
private theorem four_sq_le_two_pow {s : ℕ} (hs : 8 ≤ s) : 4 * (s * s) ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith

/-- The sum of the squares of a list of naturals is at most the square of its sum. -/
private theorem list_sum_sq_le (l : List ℕ) : (l.map (fun x => x * x)).sum ≤ l.sum * l.sum := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons]
    nlinarith [ih, Nat.zero_le (x * t.sum)]

/-- **Any number of blocks, with two conditions changed.** Let the gauge group be `S(U(n₁) × ⋯ × U(n_k))` with `k ≥ 2`
blocks, given by the list `l` of block sizes in increasing order, and let each family be the even exterior algebra of
`C^s`, `s = ∑ nᵢ`. The lock, the kernel of the covering of the group by its central torus times `∏ SU(nᵢ)`, has exponent
`lcm(nᵢ)` and order `∏ nᵢ / gcd(nᵢ)` (a short check, not formalised here), so it is made of points of an imaginary
quadratic field but not of `ℚ` exactly when `φ(lcm(nᵢ)) = 2`. With the spinor count of `trace_anomaly_spinor`, more than
one family (the observed replication of families, used as an input) and such a lock, exactly two theories remain,
`S(U(1) × U(4))` with four families and `S(U(2) × U(3))` with three. The conditions of `trace_anomaly_spinor_chiral`
(chirality, no perturbative anomaly, `φ(lcm) ≤ 2`, any number of families) leave five theories with `k ≥ 2` blocks
(`trace_anomaly_spinor_five`): the two conditions here were chosen with those alternatives in view, and chirality and
anomaly freedom then follow from `s = 5` and select nothing (`spinor_family_conjugate`, `spinor_family_centre`,
`spinor_family_anomaly`). Allowing one family adds `S(U(2) × U(2) × U(3))`, whose lock `ℤ/2 × ℤ/6` is not cyclic; asking
for a cyclic lock instead of more than one family leaves the same two (`trace_anomaly_spinor_cyclic`). Cyclicity is an
extra condition: with two blocks the central torus is a circle and the lock is cyclic, but with `k ≥ 3` blocks it lies
in a torus of dimension `k − 1` and need not be. Allowing a lock made of points of `ℚ` adds groups whose locks consist
of signs (that of `S(U(1) × U(2) × U(2))` is `ℤ/2 × ℤ/2`, of order 4); the chiral, anomaly-free ones among them are
`S(U(1) × U(2) × U(2))` with two families and, with a single block and a trivial lock, `SU(5)` with six families and
`SU(7)` with three (for a single block a check made in this project, not formalised). Found after the answer was known;
the count rests on Boyle and Turok's hypothesis. -/
theorem trace_anomaly_spinor_replicated {l : List ℕ} {N : ℕ} (hk : 2 ≤ l.length) (hl : l.Pairwise (· ≤ ·))
    (hpos : ∀ x ∈ l, 1 ≤ x) :
    (N * 2 ^ l.sum + 8 = 8 * (l.map (fun x => x * x)).sum ∧ 2 ≤ N ∧ (l.foldr Nat.lcm 1).totient = 2) ↔
      (l = [1, 4] ∧ N = 4) ∨ (l = [2, 3] ∧ N = 3) := by
  constructor
  · rintro ⟨hc, hN, hphi⟩
    have hs7 : l.sum ≤ 7 := by
      by_contra hcon
      have hq := list_sum_sq_le l
      have h1 := four_sq_le_two_pow (s := l.sum) (by omega)
      have h2 : 2 * 2 ^ l.sum ≤ N * 2 ^ l.sum := Nat.mul_le_mul_right (2 ^ l.sum) hN
      linarith
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨i, t⟩⟩⟩⟩⟩⟩⟩⟩
    · simp at hk
    · simp at hk
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hs7
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hpos
      obtain ⟨ha, hb⟩ := hpos
      have ha' : a ≤ 6 := by omega
      have hb' : b ≤ 6 := by omega
      interval_cases a <;> interval_cases b <;>
        first | omega | exact absurd hl (by decide) | exact absurd hphi (by decide) | (norm_num at hc ⊢; omega)
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hs7
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hpos
      obtain ⟨ha, hb, hc'⟩ := hpos
      have ha' : a ≤ 5 := by omega
      have hb' : b ≤ 5 := by omega
      have hc'' : c ≤ 5 := by omega
      interval_cases a <;> interval_cases b <;> interval_cases c <;>
        first | omega | exact absurd hl (by decide) | exact absurd hphi (by decide) | (norm_num at hc ⊢; omega)
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hs7
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hpos
      obtain ⟨ha, hb, hc', hd⟩ := hpos
      have ha' : a ≤ 4 := by omega
      have hb' : b ≤ 4 := by omega
      have hc'' : c ≤ 4 := by omega
      have hd' : d ≤ 4 := by omega
      interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
        first | omega | exact absurd hl (by decide) | exact absurd hphi (by decide) | (norm_num at hc ⊢; omega)
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hs7
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hpos
      obtain ⟨ha, hb, hc', hd, he⟩ := hpos
      have ha' : a ≤ 3 := by omega
      have hb' : b ≤ 3 := by omega
      have hc'' : c ≤ 3 := by omega
      have hd' : d ≤ 3 := by omega
      have he' : e ≤ 3 := by omega
      interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> interval_cases e <;>
        first | omega | exact absurd hl (by decide) | exact absurd hphi (by decide) | (norm_num at hc ⊢; omega)
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hs7
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hpos
      obtain ⟨ha, hb, hc', hd, he, hf⟩ := hpos
      have ha' : a ≤ 2 := by omega
      have hb' : b ≤ 2 := by omega
      have hc'' : c ≤ 2 := by omega
      have hd' : d ≤ 2 := by omega
      have he' : e ≤ 2 := by omega
      have hf' : f ≤ 2 := by omega
      interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> interval_cases e <;>
        interval_cases f <;>
        first | omega | exact absurd hl (by decide) | exact absurd hphi (by decide)
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hs7
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hpos
      obtain ⟨ha, hb, hc', hd, he, hf, hg⟩ := hpos
      have ha' : a = 1 := by omega
      have hb' : b = 1 := by omega
      have hc'' : c = 1 := by omega
      have hd' : d = 1 := by omega
      have he' : e = 1 := by omega
      have hf' : f = 1 := by omega
      have hg' : g = 1 := by omega
      subst ha' hb' hc'' hd' he' hf' hg'
      exact absurd hphi (by decide)
    · simp only [List.sum_cons] at hs7
      simp only [List.forall_mem_cons] at hpos
      obtain ⟨ha, hb, hc', hd, he, hf, hg, hi, -⟩ := hpos
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- The sum of a list of naturals is at most the sum of their squares. -/
private theorem list_sum_le_sum_sq (l : List ℕ) : l.sum ≤ (l.map (fun x => x * x)).sum := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx : x ≤ x * x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · simp [h]
      · have h1 : 1 ≤ x := by omega
        have h2 := Nat.mul_le_mul_right x h1
        linarith
    linarith

/-- The first two entries of a list in increasing order. -/
private theorem pw_head {a b : ℕ} {t : List ℕ} (h : (a :: b :: t).Pairwise (· ≤ ·)) :
    a ≤ b ∧ (b :: t).Pairwise (· ≤ ·) :=
  ⟨List.rel_of_pairwise_cons h List.mem_cons_self, h.of_cons⟩

/-- **Every theory that passes the spinor count with two or more blocks.** For `S(U(n₁) × ⋯ × U(n_k))` with `k ≥ 2`
blocks, given by the list `l` of block sizes in increasing order, and `N` families, each the even exterior algebra of
`C^s` with `s = ∑ nᵢ`, the count of `trace_anomaly_spinor` (`N · 2^(s−1)` Weyl fermions, four for each of the
`∑ nᵢ² − 1` gauge bosons) holds for exactly nine theories: `S(U(1) × U(1))` with two families, `S(U(1) × U(2))` with
four, `S(U(1)³)` with two, `S(U(1) × U(4))` with four, `S(U(2) × U(3))` with three, `S(U(1) × U(2) × U(2))` with two,
`S(U(1)⁵)` with one, `S(U(2) × U(2) × U(3))` with one and `S(U(1) × U(8))` with one. Only the count is asked for, with
no condition on chirality, anomalies or the lock. The count makes `N · 2^s` eight times `∑ nᵢ² − 1 ≤ s² − 1`, which
bounds `s` by `9`. The count rests on Boyle and Turok's hypothesis. -/
theorem trace_anomaly_spinor_all {l : List ℕ} {N : ℕ} (hk : 2 ≤ l.length) (hl : l.Pairwise (· ≤ ·))
    (hpos : ∀ x ∈ l, 1 ≤ x) :
    N * 2 ^ l.sum + 8 = 8 * (l.map (fun x => x * x)).sum ↔
      (l = [1, 1] ∧ N = 2) ∨ (l = [1, 2] ∧ N = 4) ∨ (l = [1, 1, 1] ∧ N = 2) ∨ (l = [1, 4] ∧ N = 4) ∨
        (l = [2, 3] ∧ N = 3) ∨ (l = [1, 2, 2] ∧ N = 2) ∨ (l = [1, 1, 1, 1, 1] ∧ N = 1) ∨ (l = [2, 2, 3] ∧ N = 1) ∨
        (l = [1, 8] ∧ N = 1) := by
  constructor
  · intro hc
    have hs9 : l.sum ≤ 9 := by
      by_contra hcon
      by_cases h0 : N = 0
      · subst h0
        have hq' := list_sum_le_sum_sq l
        simp only [zero_mul, zero_add] at hc
        omega
      · have hq := list_sum_sq_le l
        have h1 := eight_sq_lt_two_pow (s := l.sum) (by omega)
        have h2 : 1 * 2 ^ l.sum ≤ N * 2 ^ l.sum := Nat.mul_le_mul_right (2 ^ l.sum) (by omega)
        linarith
    rcases l with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨x8, _ | ⟨x9, _ | ⟨x10, t⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · simp at hk
    · simp at hk
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hs9
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hpos
      obtain ⟨p1, p2⟩ := hpos
      obtain ⟨o1, -⟩ := pw_head hl
      have u1 : x1 ≤ 4 := by omega
      have u2 : x2 ≤ 8 := by omega
      interval_cases x1 <;> interval_cases x2 <;> first | omega | (norm_num at hc ⊢; omega)
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hs9
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hpos
      obtain ⟨p1, p2, p3⟩ := hpos
      obtain ⟨o1, hl⟩ := pw_head hl
      obtain ⟨o2, -⟩ := pw_head hl
      have u1 : x1 ≤ 3 := by omega
      have u2 : x2 ≤ 4 := by omega
      have u3 : x3 ≤ 7 := by omega
      interval_cases x1 <;> interval_cases x2 <;> interval_cases x3 <;> first | omega | (norm_num at hc ⊢; omega)
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hs9
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hpos
      obtain ⟨p1, p2, p3, p4⟩ := hpos
      obtain ⟨o1, hl⟩ := pw_head hl
      obtain ⟨o2, hl⟩ := pw_head hl
      obtain ⟨o3, -⟩ := pw_head hl
      have u1 : x1 ≤ 2 := by omega
      have u2 : x2 ≤ 2 := by omega
      have u3 : x3 ≤ 3 := by omega
      have u4 : x4 ≤ 6 := by omega
      interval_cases x1 <;> interval_cases x2 <;> interval_cases x3 <;> interval_cases x4 <;>
        first | omega | (norm_num at hc ⊢; omega)
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hs9
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hpos
      obtain ⟨p1, p2, p3, p4, p5⟩ := hpos
      obtain ⟨o1, hl⟩ := pw_head hl
      obtain ⟨o2, hl⟩ := pw_head hl
      obtain ⟨o3, hl⟩ := pw_head hl
      obtain ⟨o4, -⟩ := pw_head hl
      have e1 : x1 = 1 := by omega
      subst e1
      have u2 : x2 ≤ 2 := by omega
      have u3 : x3 ≤ 2 := by omega
      have u4 : x4 ≤ 3 := by omega
      have u5 : x5 ≤ 5 := by omega
      interval_cases x2 <;> interval_cases x3 <;> interval_cases x4 <;> interval_cases x5 <;>
        first | omega | (norm_num at hc ⊢; omega)
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hs9
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hpos
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hpos
      obtain ⟨o1, hl⟩ := pw_head hl
      obtain ⟨o2, hl⟩ := pw_head hl
      obtain ⟨o3, hl⟩ := pw_head hl
      obtain ⟨o4, hl⟩ := pw_head hl
      obtain ⟨o5, -⟩ := pw_head hl
      have e1 : x1 = 1 := by omega
      have e2 : x2 = 1 := by omega
      have e3 : x3 = 1 := by omega
      subst e1 e2 e3
      have u4 : x4 ≤ 2 := by omega
      have u5 : x5 ≤ 2 := by omega
      have u6 : x6 ≤ 4 := by omega
      interval_cases x4 <;> interval_cases x5 <;> interval_cases x6 <;> first | omega | (norm_num at hc ⊢; omega)
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hs9
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hpos
      obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hpos
      obtain ⟨o1, hl⟩ := pw_head hl
      obtain ⟨o2, hl⟩ := pw_head hl
      obtain ⟨o3, hl⟩ := pw_head hl
      obtain ⟨o4, hl⟩ := pw_head hl
      obtain ⟨o5, hl⟩ := pw_head hl
      obtain ⟨o6, -⟩ := pw_head hl
      have e1 : x1 = 1 := by omega
      have e2 : x2 = 1 := by omega
      have e3 : x3 = 1 := by omega
      have e4 : x4 = 1 := by omega
      have e5 : x5 = 1 := by omega
      subst e1 e2 e3 e4 e5
      have u6 : x6 ≤ 2 := by omega
      have u7 : x7 ≤ 3 := by omega
      interval_cases x6 <;> interval_cases x7 <;> first | omega | (norm_num at hc ⊢; omega)
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hs9
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hpos
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hpos
      obtain ⟨o1, hl⟩ := pw_head hl
      obtain ⟨o2, hl⟩ := pw_head hl
      obtain ⟨o3, hl⟩ := pw_head hl
      obtain ⟨o4, hl⟩ := pw_head hl
      obtain ⟨o5, hl⟩ := pw_head hl
      obtain ⟨o6, hl⟩ := pw_head hl
      obtain ⟨o7, -⟩ := pw_head hl
      have e1 : x1 = 1 := by omega
      have e2 : x2 = 1 := by omega
      have e3 : x3 = 1 := by omega
      have e4 : x4 = 1 := by omega
      have e5 : x5 = 1 := by omega
      have e6 : x6 = 1 := by omega
      have e7 : x7 = 1 := by omega
      subst e1 e2 e3 e4 e5 e6 e7
      have u8 : x8 ≤ 2 := by omega
      interval_cases x8 <;> (norm_num at hc ⊢; omega)
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hs9
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hpos
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := hpos
      have e1 : x1 = 1 := by omega
      have e2 : x2 = 1 := by omega
      have e3 : x3 = 1 := by omega
      have e4 : x4 = 1 := by omega
      have e5 : x5 = 1 := by omega
      have e6 : x6 = 1 := by omega
      have e7 : x7 = 1 := by omega
      have e8 : x8 = 1 := by omega
      have e9 : x9 = 1 := by omega
      subst e1 e2 e3 e4 e5 e6 e7 e8 e9
      norm_num at hc ⊢
      omega
    · simp only [List.sum_cons] at hs9
      simp only [List.forall_mem_cons] at hpos
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, -⟩ := hpos
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩) <;> decide

/-- **The field each theory's lock needs.** For the nine theories of `trace_anomaly_spinor_all`, `φ(lcm(nᵢ))` is the
degree of the field generated by the roots of unity that make up the lock, whose exponent is `lcm(nᵢ)` for two or more
blocks (a short check, not formalised here). It is `1` for five theories, whose locks consist of signs, `2` for three
and `4` for one. The fields of degree `2` are `ℚ(i)` for `S(U(1) × U(4))` with four families and `ℚ(√−3)` for
`S(U(2) × U(3))` with three and `S(U(2) × U(2) × U(3))` with one; the field of degree `4` is `ℚ(ζ₈)`, for
`S(U(1) × U(8))` with one family (the fields from the exponents `4`, `6` and `8`: textbook). Each of the two imaginary
quadratic fields with roots of unity other than `±1` thus belongs to exactly one theory with more than one family. The
condition "more than one family" was chosen after the answer was known; with one family `ℚ(√−3)` also belongs to
`S(U(2) × U(2) × U(3))`, so this is a property of the list, not evidence. -/
theorem trace_anomaly_spinor_fields {l : List ℕ} {N : ℕ} (hk : 2 ≤ l.length) (hl : l.Pairwise (· ≤ ·))
    (hpos : ∀ x ∈ l, 1 ≤ x) (hc : N * 2 ^ l.sum + 8 = 8 * (l.map (fun x => x * x)).sum) :
    ((l.foldr Nat.lcm 1).totient = 1 ↔
        (l = [1, 1] ∧ N = 2) ∨ (l = [1, 2] ∧ N = 4) ∨ (l = [1, 1, 1] ∧ N = 2) ∨ (l = [1, 2, 2] ∧ N = 2) ∨
          (l = [1, 1, 1, 1, 1] ∧ N = 1)) ∧
      ((l.foldr Nat.lcm 1).totient = 2 ↔ (l = [1, 4] ∧ N = 4) ∨ (l = [2, 3] ∧ N = 3) ∨ (l = [2, 2, 3] ∧ N = 1)) ∧
      ((l.foldr Nat.lcm 1).totient = 4 ↔ l = [1, 8] ∧ N = 1) := by
  rcases (trace_anomaly_spinor_all hk hl hpos).mp hc with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    decide

/-- **Wang's mod-24 condition on the nine.** Wang's condition `c₋ ≡ 0 (mod 24)` (`wang_families`), with `c₋` half the
number of Weyl fermions, reads `96 ∣ N · 2^s` for `N` spinor families of `C^s`. Of the nine theories of
`trace_anomaly_spinor_all` it holds only for `S(U(2) × U(3))` with three families: under the count it says that `12`
divides the number of gauge bosons. With a single block, `SU(5)` with six families and `SU(7)` with three also meet
both conditions (a check made in this project, not formalised). Wang's condition was proposed knowing the answer and
its physical status is open; the count rests on Boyle and Turok's hypothesis. -/
theorem trace_anomaly_spinor_wang {l : List ℕ} {N : ℕ} (hk : 2 ≤ l.length) (hl : l.Pairwise (· ≤ ·))
    (hpos : ∀ x ∈ l, 1 ≤ x) :
    (N * 2 ^ l.sum + 8 = 8 * (l.map (fun x => x * x)).sum ∧ 96 ∣ N * 2 ^ l.sum) ↔ l = [2, 3] ∧ N = 3 := by
  constructor
  · rintro ⟨hc, hw⟩
    rcases (trace_anomaly_spinor_all hk hl hpos).mp hc with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact ⟨rfl, rfl⟩ | exact absurd hw (by decide)
  · rintro ⟨rfl, rfl⟩
    decide

/-- **A cyclic lock instead of more than one family.** The lock of `S(U(n₁) × ⋯ × U(n_k))`, `k ≥ 2`, has order
`n₁ ⋯ n_k / gcd(nᵢ)` and exponent `lcm(nᵢ)` (a computation made in this project, not formalised), so it is cyclic
exactly when `lcm(nᵢ) · gcd(nᵢ) = n₁ ⋯ n_k`. Of the nine theories of `trace_anomaly_spinor_all`, a cyclic lock that
needs an imaginary quadratic field leaves the same two as `trace_anomaly_spinor_replicated`, `S(U(1) × U(4))` with four
families and `S(U(2) × U(3))` with three, without asking for more than one family: it removes `S(U(2) × U(2) × U(3))`,
whose lock `ℤ/2 × ℤ/6` is not cyclic. A finite group of roots of unity in a field is cyclic (textbook), so this asks
that the lock can sit in the units of one field. The count rests on Boyle and Turok's hypothesis. -/
theorem trace_anomaly_spinor_cyclic {l : List ℕ} {N : ℕ} (hk : 2 ≤ l.length) (hl : l.Pairwise (· ≤ ·))
    (hpos : ∀ x ∈ l, 1 ≤ x) :
    (N * 2 ^ l.sum + 8 = 8 * (l.map (fun x => x * x)).sum ∧ (l.foldr Nat.lcm 1).totient = 2 ∧
        l.foldr Nat.lcm 1 * l.foldr Nat.gcd 0 = l.prod) ↔
      (l = [1, 4] ∧ N = 4) ∨ (l = [2, 3] ∧ N = 3) := by
  constructor
  · rintro ⟨hc, hf, hy⟩
    rcases (trace_anomaly_spinor_all hk hl hpos).mp hc with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩ | exact absurd hf (by decide) | exact absurd hy (by decide)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- **The two-block conditions, with any number of blocks.** The conditions of `trace_anomaly_spinor_chiral` (the
spinor count, `s` odd, `s ≠ 3` and `φ(lcm(nᵢ)) ≤ 2`, any number of families) leave five theories once two or more blocks
are allowed: `S(U(1) × U(4))` with four families, `S(U(2) × U(3))` with three, `S(U(1) × U(2) × U(2))` with two,
`S(U(1)⁵)` with one and `S(U(2) × U(2) × U(3))` with one. So the two survivors of `trace_anomaly_spinor_chiral` rest on
the two-block input, or on the changed conditions of `trace_anomaly_spinor_replicated` and
`trace_anomaly_spinor_cyclic`. The count rests on Boyle and Turok's hypothesis. -/
theorem trace_anomaly_spinor_five {l : List ℕ} {N : ℕ} (hk : 2 ≤ l.length) (hl : l.Pairwise (· ≤ ·))
    (hpos : ∀ x ∈ l, 1 ≤ x) :
    (N * 2 ^ l.sum + 8 = 8 * (l.map (fun x => x * x)).sum ∧ Odd l.sum ∧ l.sum ≠ 3 ∧ (l.foldr Nat.lcm 1).totient ≤ 2) ↔
      (l = [1, 4] ∧ N = 4) ∨ (l = [2, 3] ∧ N = 3) ∨ (l = [1, 2, 2] ∧ N = 2) ∨ (l = [1, 1, 1, 1, 1] ∧ N = 1) ∨
        (l = [2, 2, 3] ∧ N = 1) := by
  constructor
  · rintro ⟨hc, ho, h3, hf⟩
    rcases (trace_anomaly_spinor_all hk hl hpos).mp hc with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | decide | exact absurd ho (by decide) | exact absurd h3 (by decide) | exact absurd hf (by decide)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-! ### The Standard Model's fibre -/

/-- The toric Higgsings between the sixteen toric hypersurface fibrations `X_{F_i}` of F-theory, as listed by Klevers,
Mayorga Peña, Oehlmann, Piragua and Reuter (appendix D): the pair `(i, j)` stands for the Higgsing `X_{F_j} → X_{F_i}`.
In the same pairs the reflexive polygon `F_i` is obtained from `F_j` by cutting off one vertex, up to `GL(2, ℤ)`. The
list is taken as given; the geometry is not formalised here. -/
def fibreHiggsings : List (ℕ × ℕ) :=
  [(1, 3), (2, 5), (3, 5), (3, 6), (4, 6), (5, 7), (5, 8), (5, 9), (6, 8), (6, 9), (6, 10), (7, 12), (8, 11),
    (8, 12), (9, 11), (9, 12), (10, 11), (11, 13), (11, 14), (12, 14), (12, 15), (14, 16)]

/-- The relabelling `F₂ ↔ F₄`, `F₅ ↔ F₆`, `F₇ ↔ F₁₀`, `F₁₁ ↔ F₁₂`, `F₁₃ ↔ F₁₅` of the sixteen fibres. -/
def fibreSwap (i : ℕ) : ℕ :=
  if i = 2 then 4 else if i = 4 then 2 else if i = 5 then 6 else if i = 6 then 5 else if i = 7 then 10
  else if i = 10 then 7 else if i = 11 then 12 else if i = 12 then 11 else if i = 13 then 15
  else if i = 15 then 13 else i

/-- **The Higgsing network does not single out the Standard Model's fibre.** The fibre `F₁₁` gives the Standard
Model's gauge group with its matter representations (Klevers et al.; the quotient by `Z₆`, Cvetič and Lin), and `F₁₂`
gives the gauge algebra `su(2)² ⊕ u(1)²`. The relabelling `fibreSwap` is an involution of the sixteen fibres that maps
the network of Higgsings onto itself and `F₁₁` to `F₁₂`; so a property defined from the network alone holds for
`F₁₁` exactly when it holds for `F₁₂`. -/
theorem fibre_twin : (∀ i < 17, fibreSwap (fibreSwap i) = i) ∧
    (∀ i < 17, ∀ j < 17, ((i, j) ∈ fibreHiggsings ↔ (fibreSwap i, fibreSwap j) ∈ fibreHiggsings)) ∧
    fibreSwap 11 = 12 := by
  decide +kernel

/-! ### The fibre over a base: the D3-brane count -/

/-- **Three families: the bases the D3 count allows** (Cvetič, Halverson, Lin, Liu and Tian, arXiv 1903.00009). Let `K̄`
be the anticanonical class of the base, `K = K̄³` its triple self-intersection number, and let the two divisor classes
that choose the fibration both be `K̄` (`S₇ = S₉ = K̄`). For the fibre `F₁₁` and their flux giving three families, the
number of D3-branes is then `n_{D3} = 12 + 5K/8 − 45/(2K)` (their eqs. (9) and (A8), taken as given). For `K > 0` it is
a natural number exactly when `K = 2, 6, 10, 18, 30, 90`, their list (10). -/
theorem fibre_three_families {K : ℕ} (hK : 0 < K) :
    (∃ m : ℕ, (m : ℚ) = 12 + 5 * K / 8 - 45 / (2 * K)) ↔
      K = 2 ∨ K = 6 ∨ K = 10 ∨ K = 18 ∨ K = 30 ∨ K = 90 := by
  constructor
  · rintro ⟨m, hm⟩
    have h2K : (2 * K : ℚ) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hK.ne')
    have ht : 45 / (2 * (K : ℚ)) * (2 * K) = 45 := by
      rw [div_mul_eq_mul_div, mul_div_assoc, div_self h2K, mul_one]
    have h : (8 * K * m + 180 : ℚ) = 96 * K + 5 * K * K := by
      linear_combination (8 * (K : ℚ)) * hm - 4 * ht
    have h' : 8 * K * m + 180 = 96 * K + 5 * K * K := by exact_mod_cast h
    have hdvd : K ∣ 180 := by
      have h1 : K ∣ 8 * K * m + 180 := by
        rw [h']
        exact ⟨96 + 5 * K, by ring⟩
      have h2 : K ∣ 8 * K * m := ⟨8 * m, by ring⟩
      exact (Nat.dvd_add_right h2).1 h1
    have hle : K ≤ 180 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases K <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨2, by norm_num⟩
    · exact ⟨12, by norm_num⟩
    · exact ⟨16, by norm_num⟩
    · exact ⟨22, by norm_num⟩
    · exact ⟨30, by norm_num⟩
    · exact ⟨68, by norm_num⟩

/-- **The D3 count does not fix the number of families.** Scaling the three-family flux by `N/3` scales its square by
`N²/9`, so `N` families give `n_{D3} = 12 + 5K/8 − 5N²/(2K) = 12 + 5(K − 2N)(K + 2N)/(8K)`. This generalisation is made
in this project (the source treats `N = 3`), and asking `n_{D3}` to be a natural number gives necessary conditions
only. Then `N = K/2` gives `12` on every base; `K = 4`, the smallest `K̄³` among the toric bases examined in this
project, admits only `N = 2`; `K = 2`, the sextic double solid, admits `N = 1` and `N = 3`; and `K = 10` admits
`N = 1, 3, 5, 7`. -/
theorem fibre_d3_families :
    (∀ K : ℚ, K ≠ 0 → 12 + 5 * K / 8 - 5 * (K / 2) ^ 2 / (2 * K) = 12) ∧
      (∀ N : ℕ, (∃ m : ℕ, (m : ℚ) = 12 + 5 * 4 / 8 - 5 * N ^ 2 / (2 * 4)) ↔ N = 2) ∧
      (∀ N : ℕ, (∃ m : ℕ, (m : ℚ) = 12 + 5 * 2 / 8 - 5 * N ^ 2 / (2 * 2)) ↔ N = 1 ∨ N = 3) ∧
      (∀ N : ℕ, (∃ m : ℕ, (m : ℚ) = 12 + 5 * 10 / 8 - 5 * N ^ 2 / (2 * 10)) ↔
        N = 1 ∨ N = 3 ∨ N = 5 ∨ N = 7) := by
  refine ⟨fun K hK => ?_, fun N => ⟨?_, ?_⟩, fun N => ⟨?_, ?_⟩, fun N => ⟨?_, ?_⟩⟩
  · have h : 5 * (K / 2) ^ 2 / (2 * K) = 5 * K / 8 := by
      rw [div_eq_iff (mul_ne_zero two_ne_zero hK)]
      ring
    rw [h]
    ring
  · rintro ⟨m, hm⟩
    have h : (8 * m + 5 * (N * N) : ℚ) = 116 := by linear_combination 8 * hm
    have h' : 8 * m + 5 * (N * N) = 116 := by exact_mod_cast h
    have hN : N ≤ 4 := by nlinarith
    interval_cases N <;> omega
  · rintro rfl
    exact ⟨12, by norm_num⟩
  · rintro ⟨m, hm⟩
    have h : (4 * m + 5 * (N * N) : ℚ) = 53 := by linear_combination 4 * hm
    have h' : 4 * m + 5 * (N * N) = 53 := by exact_mod_cast h
    have hN : N ≤ 3 := by nlinarith
    interval_cases N <;> omega
  · rintro (rfl | rfl)
    · exact ⟨12, by norm_num⟩
    · exact ⟨2, by norm_num⟩
  · rintro ⟨m, hm⟩
    have h : (4 * m + N * N : ℚ) = 73 := by linear_combination 4 * hm
    have h' : 4 * m + N * N = 73 := by exact_mod_cast h
    have hN : N ≤ 8 := by nlinarith
    interval_cases N <;> omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨18, by norm_num⟩
    · exact ⟨16, by norm_num⟩
    · exact ⟨12, by norm_num⟩
    · exact ⟨6, by norm_num⟩

/-! ### What being singled out shows, and what it does not -/

/-- **Any finite data are singled out by an equation.** For every finite set `S` of points of `ℚ^k` there is a
polynomial with rational coefficients whose rational zeros are exactly the points of `S`: the product over `S` of
`∑ᵢ (Xᵢ − sᵢ)²`. Finite data, such as charges or parameters measured to finite precision, are a point of some `ℚ^k`,
so the Standard Model's are always the solution set of some arithmetic condition, and a statement that no such
condition singles them out is false. What would make a condition an anchor, that it is canonical and takes nothing
from the Standard Model, is a judgement about the condition, which this statement does not test. -/
theorem data_zero_set {k : ℕ} (S : Finset (Fin k → ℚ)) :
    ∃ p : MvPolynomial (Fin k) ℚ, ∀ x : Fin k → ℚ, MvPolynomial.eval x p = 0 ↔ x ∈ S := by
  refine ⟨∏ s ∈ S, ∑ i, (MvPolynomial.X i - MvPolynomial.C (s i)) ^ 2, fun x => ?_⟩
  simp only [map_prod, map_sum, map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨s, hs, h⟩
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _] at h
    have hx : x = s := by
      funext i
      have hi := h i (Finset.mem_univ _)
      rw [sq_eq_zero_iff, sub_eq_zero] at hi
      exact hi
    rw [hx]
    exact hs
  · intro hx
    exact ⟨x, hx, by simp⟩

/-- The points that a countable stock of rules singles out are countably many: a rule singles out at most one. -/
theorem described_countable {R X : Type*} [Countable R] (read : R → Option X) :
    {x : X | ∃ r, read r = some x}.Countable := by
  refine ((Set.countable_range read).preimage (Option.some_injective X)).mono ?_
  rintro x ⟨r, hr⟩
  exact ⟨r, hr⟩

/-- **Whatever counts as a rule, almost no exact constants have one.** Rules are finite texts, so there are countably
many; `read` says which list of real numbers, one for each index in `ι`, a rule singles out, if it singles out any. The
lists that have a rule form a set of volume `0`. Nothing is assumed about the language of the rules or about what makes
a rule natural. -/
theorem described_null {R ι : Type*} [Countable R] [Fintype ι] [Nonempty ι] (read : R → Option (ι → ℝ)) :
    MeasureTheory.volume {x : ι → ℝ | ∃ r, read r = some x} = 0 :=
  (described_countable read).measure_zero _

/-- **No measurement decides whether the constants have a rule.** A measurement of finite precision leaves an open set
`U` of possible values for a list of real constants. If every list of fractions has a rule, for instance the one that
writes it down, then `U` contains a list with a rule and a list without one. So neither "some rule singles out the
exact constants" nor its opposite follows from such a measurement. -/
theorem window_undecided {R ι : Type*} [Countable R] [Fintype ι] [Nonempty ι] (read : R → Option (ι → ℝ))
    (hread : ∀ q : ι → ℚ, ∃ r, read r = some fun i => (q i : ℝ)) {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty) : (∃ x ∈ U, ∃ r, read r = some x) ∧ ∃ y ∈ U, ∀ r, read r ≠ some y := by
  constructor
  · have hd : DenseRange (Pi.map fun _ : ι => ((↑) : ℚ → ℝ)) := DenseRange.piMap fun _ => Rat.denseRange_cast
    obtain ⟨q, hq⟩ := hd.exists_mem_open hU hne
    exact ⟨_, hq, hread q⟩
  · obtain ⟨y, hy, hyU⟩ := ((described_countable read).dense_compl ℝ).exists_mem_open hU hne
    exact ⟨y, hyU, fun r hr => hy ⟨r, hr⟩⟩

/-- **Few rules predict few outcomes.** If every outcome in the finite set `E` is predicted by some rule of a finite
list, then `E` has at most as many elements as the list. -/
theorem rules_predict_few {R X O : Type*} (rules : Finset R) (read : R → Option X) (outcome : X → O) (E : Finset O)
    (hE : ∀ o ∈ E, ∃ r ∈ rules, ∃ x, read r = some x ∧ outcome x = o) : E.card ≤ rules.card := by
  classical
  have h : E.image some ⊆ rules.image fun r => (read r).map outcome := by
    intro z hz
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨r, hr, x, hx, rfl⟩ := hE o ho
    exact Finset.mem_image.2 ⟨r, hr, by simp [hx]⟩
  calc E.card = (E.image some).card := (Finset.card_image_of_injective E (Option.some_injective O)).symm
    _ ≤ (rules.image fun r => (read r).map outcome).card := Finset.card_le_card h
    _ ≤ rules.card := Finset.card_image_le

/-- The texts of at most `L` letters in a two-letter alphabet are fewer than `2 ^ (L + 1)`. -/
theorem exists_short_texts (L : ℕ) :
    ∃ T : Finset (List Bool), T.card < 2 ^ (L + 1) ∧ ∀ t : List Bool, t.length ≤ L → t ∈ T := by
  refine ⟨(Finset.range (L + 1)).biUnion fun i =>
    (Finset.univ : Finset (List.Vector Bool i)).image List.Vector.toList, ?_, fun t ht =>
      Finset.mem_biUnion.2 ⟨t.length, Finset.mem_range.2 (Nat.lt_succ_of_le ht),
        Finset.mem_image.2 ⟨⟨t, rfl⟩, Finset.mem_univ _, rfl⟩⟩⟩
  calc _ ≤ ∑ i ∈ Finset.range (L + 1),
          ((Finset.univ : Finset (List.Vector Bool i)).image List.Vector.toList).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range (L + 1), 2 ^ i := Finset.sum_le_sum fun i _ => Finset.card_image_le.trans (le_of_eq (by
        rw [Finset.card_univ, card_vector, Fintype.card_bool]))
    _ < 2 ^ (L + 1) := Nat.geomSum_lt le_rfl fun i hi => Finset.mem_range.1 hi

/-- **What a rule is worth.** In whatever language, fewer than `2 ^ (L + 1)` outcomes of a measurement are predicted
by a rule of at most `L` binary letters. So if a measurement has `N` equally likely outcomes, the chance that the
observed one has such a rule is below `2 ^ (L + 1) / N`: a rule counts for something when it is much shorter than the
`log₂ N` letters it takes to write the outcome down. -/
theorem short_rules_predict_few {X O : Type*} (L : ℕ) (read : List Bool → Option X) (outcome : X → O)
    (E : Finset O) (hE : ∀ o ∈ E, ∃ t : List Bool, t.length ≤ L ∧ ∃ x, read t = some x ∧ outcome x = o) :
    E.card < 2 ^ (L + 1) := by
  obtain ⟨T, hT, hmem⟩ := exists_short_texts L
  refine (rules_predict_few T read outcome E fun o ho => ?_).trans_lt hT
  obtain ⟨t, ht, hx⟩ := hE o ho
  exact ⟨t, hmem t ht, hx⟩

/-! ### Exact averages from whole-number links

A finite list of averages over a space is reproduced exactly by finitely many points of any dense set, for instance by
link variables with whole-number entries over fixed denominators, as soon as those are dense. The argument uses no
arithmetic and holds for every gauge group. That finitely many points suffice, without the dense set, is a classical
theorem (Richter, Tchakaloff; textbook). -/

section WholeNumberAverages

open MeasureTheory

/-- **A point in the convex hull of values is an average of few of them.** If `y` lies in the convex hull of the values
of `F` on a set `D`, then `y` is an average, with positive weights, of at most `dim E + 1` values of `F` at points of
`D` (Carathéodory's theorem). -/
theorem exists_weights_of_mem_convexHull_image {X E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {D : Set X} {F : X → E} {y : E} (hy : y ∈ convexHull ℝ (F '' D)) :
    ∃ (n : ℕ) (d : Fin n → X) (w : Fin n → ℝ), n ≤ Module.finrank ℝ E + 1 ∧ (∀ i, d i ∈ D) ∧
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • F (d i) = y := by
  obtain ⟨ι, _, z, w, hz, hind, hw, hsum, hcomb⟩ := eq_pos_convex_span_of_mem_convexHull hy
  have hex : ∀ i, ∃ x ∈ D, F x = z i := by
    intro i
    obtain ⟨x, hx, hxz⟩ := hz (Set.mem_range_self i)
    exact ⟨x, hx, hxz⟩
  choose d hdD hdF using hex
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => d (e.symm i), fun i => w (e.symm i), ?_, fun i => hdD _,
    fun i => hw _, ?_, ?_⟩
  · exact hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  · exact (Equiv.sum_comp e.symm w).trans hsum
  · calc ∑ i, w (e.symm i) • F (d (e.symm i)) = ∑ i, w i • F (d i) :=
          Equiv.sum_comp e.symm fun i => w i • F (d i)
      _ = ∑ i, w i • z i := by simp only [hdF]
      _ = y := hcomb

/-- **A centred average lies inside the hull of the values on a dense set.** Let `G` be continuous and integrable with
mean `0` for a probability measure that charges every nonempty open set, and let no nonzero linear functional vanish on
all values of `G`. Then `0` is an interior point of the convex hull of the values of `G` on any dense set. -/
theorem zero_mem_interior_convexHull_image {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (μ : Measure X)
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {D : Set X} (hD : Dense D) {G : X → E}
    (hG : Continuous G) (hint : Integrable G μ) (h0 : ∫ x, G x ∂μ = 0)
    (hspan : ∀ f : E →L[ℝ] ℝ, (∀ x, f (G x) = 0) → f = 0) :
    (0 : E) ∈ interior (convexHull ℝ (G '' D)) := by
  have hcomplete : CompleteSpace E := FiniteDimensional.complete ℝ E
  -- a functional that is nonpositive on the values at points of `D` is zero
  have key : ∀ f : E →L[ℝ] ℝ, (∀ d ∈ D, f (G d) ≤ 0) → f = 0 := by
    intro f hf
    have hcont : Continuous fun x => f (G x) := f.continuous.comp hG
    have hcl : IsClosed {x : X | f (G x) ≤ 0} := isClosed_le hcont continuous_const
    have hsub : closure D ⊆ {x : X | f (G x) ≤ 0} := closure_minimal (fun d hd => hf d hd) hcl
    have hle : ∀ x, 0 ≤ -(f (G x)) := fun x => neg_nonneg.mpr (hsub (hD x))
    have hint' : Integrable (fun x => -(f (G x))) μ := (f.integrable_comp hint).neg
    have hzero : ∫ x, -(f (G x)) ∂μ = 0 := by
      rw [integral_neg, f.integral_comp_comm hint, h0, map_zero, neg_zero]
    have hae : (fun x => -(f (G x))) =ᵐ[μ] fun _ => (0 : ℝ) :=
      (integral_eq_zero_iff_of_nonneg (f := fun x => -(f (G x))) hle hint').mp hzero
    have heq : (fun x => -(f (G x))) = fun _ => (0 : ℝ) :=
      (Continuous.ae_eq_iff_eq μ hcont.neg continuous_const).mp hae
    exact hspan f fun x => neg_eq_zero.mp (congrFun heq x)
  -- the hull has interior points: otherwise some nonzero functional is constant on the values
  have hne : (interior (convexHull ℝ (G '' D))).Nonempty := by
    have hX : Nonempty X := nonempty_of_isProbabilityMeasure μ
    obtain ⟨d₀, hd₀⟩ := hD.nonempty
    have hDne : (G '' D).Nonempty := ⟨G d₀, Set.mem_image_of_mem G hd₀⟩
    refine interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
      ((AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E hDne).mpr ?_)
    by_contra htop
    obtain ⟨g, hg, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr htop)
    have hconst : ∀ d ∈ D, g (G d) = g (G d₀) := by
      intro d hd
      have h := hker (vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem G hd) (Set.mem_image_of_mem G hd₀))
      rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at h
      exact h
    have hcoe : ∀ (g' : E →ₗ[ℝ] ℝ) (y : E), LinearMap.toContinuousLinearMap g' y = g' y := fun g' y =>
      congrFun (LinearMap.coe_toContinuousLinearMap' g') y
    apply hg
    rcases le_total (g (G d₀)) 0 with hc | hc
    · have h1 := key (LinearMap.toContinuousLinearMap g) fun d hd => by
        rw [hcoe g, hconst d hd]
        exact hc
      exact LinearMap.ext fun y => (hcoe g y).symm.trans (DFunLike.congr_fun h1 y)
    · have h1 := key (LinearMap.toContinuousLinearMap (-g)) fun d hd => by
        rw [hcoe (-g), LinearMap.neg_apply, hconst d hd]
        exact neg_nonpos.mpr hc
      exact neg_eq_zero.mp
        (LinearMap.ext fun y => (hcoe (-g) y).symm.trans (DFunLike.congr_fun h1 y))
  -- separate `0` from the open interior
  by_contra hnot
  obtain ⟨f, hf⟩ :=
    geometric_hahn_banach_open_point (convex_convexHull ℝ (G '' D)).interior isOpen_interior hnot
  have hneg : ∀ y ∈ interior (convexHull ℝ (G '' D)), f y ≤ 0 := by
    intro y hy
    have h := hf y hy
    rw [map_zero] at h
    exact h.le
  have hsub : closure (interior (convexHull ℝ (G '' D))) ⊆ {y : E | f y ≤ 0} :=
    closure_minimal (fun y hy => hneg y hy) (isClosed_le f.continuous continuous_const)
  have hmem : ∀ d ∈ D, G d ∈ closure (interior (convexHull ℝ (G '' D))) := by
    intro d hd
    rw [(convex_convexHull ℝ (G '' D)).closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure (subset_convexHull ℝ (G '' D) (Set.mem_image_of_mem G hd))
  have hf0 : f = 0 := key f fun d hd => hsub (hmem d hd)
  obtain ⟨a, ha⟩ := hne
  have hlt := hf a ha
  rw [hf0] at hlt
  exact lt_irrefl (0 : ℝ) hlt

/-- **An average is an exact finite average over any dense set.** For a continuous, integrable function `F` with values
in a finite-dimensional space and a probability measure that charges every nonempty open set, the mean of `F` lies in
the convex hull of the values of `F` at the points of any dense set. -/
theorem integral_mem_convexHull_image_of_dense {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {D : Set X} (hD : Dense D) {F : X → E}
    (hF : Continuous F) (hint : Integrable F μ) : ∫ x, F x ∂μ ∈ convexHull ℝ (F '' D) := by
  have hcomplete : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨b, hb⟩ : ∃ b, b = ∫ x, F x ∂μ := ⟨_, rfl⟩
  have hcentre : ∫ x, (F x - b) ∂μ = 0 := by
    rw [integral_sub hint (integrable_const b), integral_const, probReal_univ, one_smul, ← hb, sub_self]
  rw [← hb]
  -- work in the span `W` of the centred values
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℝ E, W = Submodule.span ℝ (Set.range fun x => F x - b) := ⟨_, rfl⟩
  have hmemW : ∀ x, F x - b ∈ W := by
    intro x
    rw [hW]
    exact Submodule.subset_span (Set.mem_range_self x)
  obtain ⟨G, hGc, hG⟩ : ∃ G : X → W, Continuous G ∧ ∀ x, (G x : E) = F x - b :=
    ⟨fun x => ⟨F x - b, hmemW x⟩, Continuous.subtype_mk (hF.sub continuous_const) hmemW, fun _ => rfl⟩
  have hGi : Integrable G μ := by
    refine (hint.sub (integrable_const b)).mono hGc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    change ‖(G x : E)‖ ≤ ‖F x - b‖
    exact (congrArg norm (hG x)).le
  have hcompleteW : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hG0 : ∫ x, G x ∂μ = 0 := by
    have h1 : W.subtypeL (∫ x, G x ∂μ) = 0 := by
      rw [← W.subtypeL.integral_comp_comm hGi]
      simp only [Submodule.subtypeL_apply, hG]
      exact hcentre
    rw [Submodule.subtypeL_apply] at h1
    exact Submodule.coe_eq_zero.mp h1
  have hspan : ∀ f : W →L[ℝ] ℝ, (∀ x, f (G x) = 0) → f = 0 := by
    intro f hf
    subst hW
    refine ContinuousLinearMap.coe_injective
      (LinearMap.ext_on Submodule.span_span_coe_preimage fun w hw => ?_)
    obtain ⟨x, hx⟩ := hw
    have hwx : w = G x := Subtype.ext (hx.symm.trans (hG x).symm)
    rw [hwx]
    exact hf x
  have hin := interior_subset (zero_mem_interior_convexHull_image μ hD hGc hGi hG0 hspan)
  obtain ⟨ι, _, w, z, hw, hsum, hz, hcomb⟩ := mem_convexHull_iff_exists_fintype.mp hin
  have hex : ∀ i, ∃ d ∈ D, G d = z i := by
    intro i
    obtain ⟨d, hd, hdz⟩ := hz i
    exact ⟨d, hd, hdz⟩
  choose d hdD hdG using hex
  refine mem_convexHull_of_exists_fintype w (fun i => F (d i)) hw hsum
    (fun i => Set.mem_image_of_mem F (hdD i)) ?_
  have h2 : ∑ i, w i • (F (d i) - b) = 0 := by
    calc ∑ i, w i • (F (d i) - b) = ∑ i, W.subtype (w i • z i) :=
          Finset.sum_congr rfl fun i _ => by
            rw [map_smul, Submodule.subtype_apply, ← hdG i, hG]
      _ = W.subtype (∑ i, w i • z i) := (map_sum W.subtype _ _).symm
      _ = 0 := by rw [hcomb, map_zero]
  have h3 : ∑ i, w i • b = b := by rw [← Finset.sum_smul, hsum, one_smul]
  simp only [smul_sub] at h2
  rw [Finset.sum_sub_distrib, h3, sub_eq_zero] at h2
  exact h2

/-- **Any finite list of averages is reproduced exactly by few points of a dense set.** For `k` continuous integrable
real functions and a probability measure that charges every nonempty open set, at most `k + 1` points of a given dense
set, with positive weights of sum `1`, have exactly the same `k` averages. -/
theorem exists_exact_finite_average {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {D : Set X}
    (hD : Dense D) {k : ℕ} {f : Fin k → X → ℝ} (hf : ∀ j, Continuous (f j))
    (hint : ∀ j, Integrable (f j) μ) :
    ∃ (n : ℕ) (d : Fin n → X) (w : Fin n → ℝ), n ≤ k + 1 ∧ (∀ i, d i ∈ D) ∧ (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧ ∀ j, ∑ i, w i * f j (d i) = ∫ x, f j x ∂μ := by
  have hF : Continuous fun (x : X) (j : Fin k) => f j x := continuous_pi hf
  have hFi : Integrable (fun (x : X) (j : Fin k) => f j x) μ := Integrable.of_eval hint
  obtain ⟨n, d, w, hn, hd, hw, hsum, hcomb⟩ :=
    exists_weights_of_mem_convexHull_image (integral_mem_convexHull_image_of_dense μ hD hF hFi)
  rw [Module.finrank_fin_fun] at hn
  refine ⟨n, d, w, hn, hd, hw, hsum, fun j => ?_⟩
  calc ∑ i, w i * f j (d i) = (∑ i, w i • fun j' => f j' (d i)) j := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    _ = (∫ x, (fun j' => f j' x) ∂μ) j := congrFun hcomb j
    _ = ∫ x, f j x ∂μ := eval_integral hint j

/-- **Averages over link variables are exact averages over links from a dense set.** Let `G` be compact and let `Γ` be
dense in it, for instance the matrices of a compact gauge group with entries in a ring of whole numbers over fixed
denominators, when these are dense. Take a probability measure on the configurations of links `L → G`, for finitely or
infinitely many links, that charges every nonempty open set. Then `k` averages of continuous functions are exactly those
of at most `k + 1` weighted configurations whose links all lie in `Γ`. The weights depend on the list and need not be
local, and nothing is said about gauge invariance. -/
theorem exists_exact_link_average {L G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace (L → G)]
    [OpensMeasurableSpace (L → G)] (μ : Measure (L → G)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {Γ : Set G} (hΓ : Dense Γ) {k : ℕ} {f : Fin k → (L → G) → ℝ} (hf : ∀ j, Continuous (f j)) :
    ∃ (n : ℕ) (U : Fin n → L → G) (w : Fin n → ℝ), n ≤ k + 1 ∧ (∀ i l, U i l ∈ Γ) ∧
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∀ j, ∑ i, w i * f j (U i) = ∫ x, f j x ∂μ := by
  have hD : Dense (Set.univ.pi fun _ : L => Γ) := dense_pi _ fun _ _ => hΓ
  obtain ⟨n, d, w, hn, hd, hw, hsum, hcomb⟩ := exists_exact_finite_average μ hD hf fun j =>
    (hf j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace (f j))
  exact ⟨n, d, w, hn, fun i => Set.mem_univ_pi.mp (hd i), hw, hsum, hcomb⟩

/-- **Averages with a law are exact averages with the same law over links from a dense set.** Let the law be a
continuous function `W` of the links, such as Wilson's weight on a finite lattice, and let `ν` be a probability measure
that charges every nonempty open set, such as the product of the invariant measures. Then at most `k + 2` configurations
with links in the dense set `Γ`, counted with positive multiplicities `m` of sum `1` and weighted by the same law `W`,
give exactly the total `∫ W` and the `k` weighted integrals `∫ f W`, so also the averages, their quotients. -/
theorem exists_exact_weighted_average {L G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace (L → G)]
    [OpensMeasurableSpace (L → G)] (ν : Measure (L → G)) [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
    {Γ : Set G} (hΓ : Dense Γ) {W : (L → G) → ℝ} (hW : Continuous W) {k : ℕ} {f : Fin k → (L → G) → ℝ}
    (hf : ∀ j, Continuous (f j)) :
    ∃ (n : ℕ) (U : Fin n → L → G) (m : Fin n → ℝ), n ≤ k + 2 ∧ (∀ i l, U i l ∈ Γ) ∧ (∀ i, 0 < m i) ∧
      ∑ i, m i = 1 ∧ ∑ i, m i * W (U i) = ∫ x, W x ∂ν ∧
      ∀ j, ∑ i, m i * (f j (U i) * W (U i)) = ∫ x, f j x * W x ∂ν := by
  obtain ⟨F, hF0, hFs⟩ : ∃ F : Fin (k + 1) → (L → G) → ℝ, F 0 = W ∧ ∀ j : Fin k, F j.succ = fun x => f j x * W x :=
    ⟨Fin.cons W fun j x => f j x * W x, rfl, fun _ => rfl⟩
  have hc : ∀ j, Continuous (F j) := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [hF0]
      exact hW
    · rw [hFs]
      exact (hf j).mul hW
  obtain ⟨n, U, m, hn, hU, hm, hsum, havg⟩ := exists_exact_link_average ν hΓ hc
  refine ⟨n, U, m, hn, hU, hm, hsum, ?_, fun j => ?_⟩
  · have h := havg 0
    rw [hF0] at h
    exact h
  · have h := havg j.succ
    rw [hFs] at h
    exact h

end WholeNumberAverages

/-! ### Whole-number points fill the Standard Model's group once `13` is allowed below the line

A phase whose trace is a rational number but not an integer has dense powers. Over `ℤ[ω]` with the denominator `13`
there is such a phase, `(15 + 7ω)/13`, and also such a rotation with rational entries, `(5 + 12i)/13`. Phases and
rotations make up `SU(2)`, three corners of `SU(2)` make up `SU(3)`, and these two with a phase make up
`S(U(2) × U(3))`, so in all of these groups the matrices with entries in `ℤ[ω, 1/13]` are dense. Nothing is special
about `13`: it is the smallest prime that gives both a phase and a rotation. By strong approximation (textbook, not used
here) any prime other than `3` does the same for `SU(2)` and `SU(3)`, and any prime of the form `3k + 1` for
`S(U(2) × U(3))`. -/

section WholeNumberLinksDense

/-- **Powers of a phase without finite order are dense in the circle.** The closed subgroups of the circle are the
finite ones and the whole circle. -/
theorem circle_denseRange_zpow {u : Circle} (hu : ∀ n : ℕ, 0 < n → u ^ n ≠ 1) :
    DenseRange fun n : ℤ => u ^ n := by
  have hp : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hT : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  obtain ⟨a, ha⟩ := (AddCircle.homeomorphCircle hT).surjective u
  rw [AddCircle.homeomorphCircle_apply] at ha
  have hord : addOrderOf a = 0 := by
    refine addOrderOf_eq_zero_iff'.mpr fun n hn h0 => hu n hn ?_
    rw [← ha, ← AddCircle.toCircle_nsmul, h0, AddCircle.toCircle_zero]
  have hdense : DenseRange fun m : ℤ => m • a := AddCircle.denseRange_zsmul_iff.mpr hord
  have hfun : (fun n : ℤ => u ^ n) = AddCircle.homeomorphCircle hT ∘ fun m : ℤ => m • a := by
    funext n
    rw [Function.comp_apply, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul, ha]
  rw [hfun]
  exact (AddCircle.homeomorphCircle hT).surjective.denseRange.comp hdense
    (AddCircle.homeomorphCircle hT).continuous

/-- **A rational trace that is not a whole number gives dense powers.** If `u + u⁻¹` is a rational number and not an
integer, then the powers of the phase `u` are dense in the circle: `uⁿ = 1` with `n > 0` would make `u`, `u⁻¹` and their
sum algebraic integers, and a rational algebraic integer is an integer. -/
theorem circle_denseRange_zpow_of_trace {u : Circle} {q : ℚ} (hq : (u : ℂ) + ((u⁻¹ : Circle) : ℂ) = (q : ℂ))
    (hnot : ∀ m : ℤ, (m : ℚ) ≠ q) : DenseRange fun n : ℤ => u ^ n := by
  refine circle_denseRange_zpow fun n hn h => ?_
  have hi : IsIntegral ℤ (u : ℂ) := by
    refine IsIntegral.of_pow hn ?_
    rw [← Circle.coe_pow, h, Circle.coe_one]
    exact isIntegral_one
  have hi' : IsIntegral ℤ ((u⁻¹ : Circle) : ℂ) := by
    refine IsIntegral.of_pow hn ?_
    rw [← Circle.coe_pow, inv_pow, h, inv_one, Circle.coe_one]
    exact isIntegral_one
  have hsum : IsIntegral ℤ (algebraMap ℚ ℂ q) := by
    rw [eq_ratCast (algebraMap ℚ ℂ) q, ← hq]
    exact hi.add hi'
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp hsum)
  exact hnot m ((eq_intCast (algebraMap ℤ ℚ) m).symm.trans hm)

/-- **The complex conjugate of `ω` is `ω²`,** if `ω² + ω + 1 = 0`: the other root of the equation is `−1 − ω`, and `ω`
is not real. -/
theorem star_eisenstein {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) : star ω = ω ^ 2 := by
  have h1 : star ω ^ 2 + star ω + 1 = 0 := by
    have h : star (ω ^ 2 + ω + 1) = star (0 : ℂ) := congrArg star hω
    rwa [star_add, star_add, star_pow, star_one, star_zero] at h
  have h2 : (star ω - ω) * (star ω + ω + 1) = 0 := by linear_combination h1 - hω
  rcases mul_eq_zero.mp h2 with h3 | h3
  · -- `ω` would be real, but `x² + x + 1 > 0` for real `x`
    exfalso
    have him : ω.im = 0 := Complex.conj_eq_iff_im.mp (sub_eq_zero.mp h3)
    have hre := congrArg Complex.re hω
    simp only [pow_two, Complex.add_re, Complex.mul_re, him, Complex.one_re, Complex.zero_re] at hre
    nlinarith [sq_nonneg (2 * ω.re + 1)]
  · linear_combination h3 - hω

/-- **With the denominator `13` there is a phase over `ℤ[ω]` with dense powers.** For `ω² + ω + 1 = 0` in `ℂ` there is a
point `u` of the circle with `13u = 15 + 7ω` and `13u⁻¹ = 8 − 7ω`; its trace is `23/13`. The denominator `2`, in
contrast, adds no phase to the six units of `ℤ[ω]` (`eisenstein_norm_four_pow`). -/
theorem exists_circle_eisenstein_thirteen {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) :
    ∃ u : Circle, 13 * (u : ℂ) = 15 + 7 * ω ∧ 13 * ((u⁻¹ : Circle) : ℂ) = 8 - 7 * ω ∧
      DenseRange fun n : ℤ => u ^ n := by
  have hconj : (starRingEnd ℂ) ω = -1 - ω := by
    rw [starRingEnd_apply, star_eisenstein hω]
    linear_combination hω
  have hprod : (3 - ω) * (4 + ω) = 13 := by linear_combination (-1) * hω
  have hne : (3 - ω : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    norm_num at hprod
  obtain ⟨u, hu⟩ : ∃ u : Circle, (u : ℂ) = (4 + ω) / (3 - ω) := by
    refine ⟨Circle.ofConjDivSelf (3 - ω) hne, ?_⟩
    rw [Circle.ofConjDivSelf_coe, map_sub, hconj, map_ofNat]
    congr 1
    ring
  have hu13 : 13 * (u : ℂ) = 15 + 7 * ω := by
    rw [hu, mul_div_assoc', div_eq_iff hne]
    linear_combination 7 * hω
  have hinv : ((u⁻¹ : Circle) : ℂ) = (8 - 7 * ω) / 13 := by
    rw [Circle.coe_inv]
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination (8 - 7 * ω) / 169 * hu13 - 49 / 169 * hω
  refine ⟨u, hu13, by rw [hinv]; ring, circle_denseRange_zpow_of_trace (q := 23 / 13) ?_ ?_⟩
  · rw [hinv]
    push_cast
    linear_combination hu13 / 13
  · intro m hm
    have h1 : (13 * m : ℚ) = 23 := by
      rw [hm]
      norm_num
    have h2 : 13 * m = 23 := by exact_mod_cast h1
    omega

/-- The phases `z` for which `z` and `z⁻¹` lie in a subring `R` of `ℂ`. -/
def phasesIn (R : Subring ℂ) : Subgroup Circle where
  carrier := {z | (z : ℂ) ∈ R ∧ ((z⁻¹ : Circle) : ℂ) ∈ R}
  mul_mem' := by
    intro a b ha hb
    refine ⟨?_, ?_⟩
    · rw [Circle.coe_mul]
      exact R.mul_mem ha.1 hb.1
    · rw [mul_inv, Circle.coe_mul]
      exact R.mul_mem ha.2 hb.2
  one_mem' := by
    refine ⟨?_, ?_⟩
    · rw [Circle.coe_one]
      exact R.one_mem
    · rw [inv_one, Circle.coe_one]
      exact R.one_mem
  inv_mem' := by
    intro a ha
    refine ⟨ha.2, ?_⟩
    rw [inv_inv]
    exact ha.1

/-- **Membership in `phasesIn`.** -/
theorem mem_phasesIn {R : Subring ℂ} {z : Circle} :
    z ∈ phasesIn R ↔ (z : ℂ) ∈ R ∧ ((z⁻¹ : Circle) : ℂ) ∈ R :=
  Iff.rfl

/-- The points of the circle whose real and imaginary parts lie in a subring `R` of `ℂ`. -/
def rotationsIn (R : Subring ℂ) : Subgroup Circle where
  carrier := {z | (((z : ℂ).re : ℝ) : ℂ) ∈ R ∧ (((z : ℂ).im : ℝ) : ℂ) ∈ R}
  mul_mem' := by
    intro a b ha hb
    refine ⟨?_, ?_⟩
    · rw [Circle.coe_mul, Complex.mul_re, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
      exact R.sub_mem (R.mul_mem ha.1 hb.1) (R.mul_mem ha.2 hb.2)
    · rw [Circle.coe_mul, Complex.mul_im, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
      exact R.add_mem (R.mul_mem ha.1 hb.2) (R.mul_mem ha.2 hb.1)
  one_mem' := by
    refine ⟨?_, ?_⟩
    · rw [Circle.coe_one, Complex.one_re, Complex.ofReal_one]
      exact R.one_mem
    · rw [Circle.coe_one, Complex.one_im, Complex.ofReal_zero]
      exact R.zero_mem
  inv_mem' := by
    intro a ha
    refine ⟨?_, ?_⟩
    · rw [Circle.coe_inv_eq_conj, Complex.conj_re]
      exact ha.1
    · rw [Circle.coe_inv_eq_conj, Complex.conj_im, Complex.ofReal_neg]
      exact R.neg_mem ha.2

/-- **Membership in `rotationsIn`.** -/
theorem mem_rotationsIn {R : Subring ℂ} {z : Circle} :
    z ∈ rotationsIn R ↔ (((z : ℂ).re : ℝ) : ℂ) ∈ R ∧ (((z : ℂ).im : ℝ) : ℂ) ∈ R :=
  Iff.rfl

/-- **Two phases and a point `c + is` of the circle give a column of length one:** `|p c|² + |q s|² = 1`. -/
theorem su2_phases_norm (p q z : Circle) :
    star ((p : ℂ) * (((z : ℂ).re : ℝ) : ℂ)) * ((p : ℂ) * (((z : ℂ).re : ℝ) : ℂ)) +
      star ((q : ℂ) * (((z : ℂ).im : ℝ) : ℂ)) * ((q : ℂ) * (((z : ℂ).im : ℝ) : ℂ)) = 1 := by
  have hp : (starRingEnd ℂ) (p : ℂ) * (p : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  have hq : (starRingEnd ℂ) (q : ℂ) * (q : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  have hz : (((z : ℂ).re : ℝ) : ℂ) * (((z : ℂ).re : ℝ) : ℂ) +
      (((z : ℂ).im : ℝ) : ℂ) * (((z : ℂ).im : ℝ) : ℂ) = 1 := by
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    exact_mod_cast h
  have h1 : star ((p : ℂ) * (((z : ℂ).re : ℝ) : ℂ)) = (starRingEnd ℂ) (p : ℂ) * (((z : ℂ).re : ℝ) : ℂ) := by
    rw [← starRingEnd_apply, map_mul, Complex.conj_ofReal]
  have h2 : star ((q : ℂ) * (((z : ℂ).im : ℝ) : ℂ)) = (starRingEnd ℂ) (q : ℂ) * (((z : ℂ).im : ℝ) : ℂ) := by
    rw [← starRingEnd_apply, map_mul, Complex.conj_ofReal]
  rw [h1, h2]
  linear_combination (((z : ℂ).re : ℝ) : ℂ) ^ 2 * hp + (((z : ℂ).im : ℝ) : ℂ) ^ 2 * hq + hz

/-- The matrix `[[p c, −q̄ s], [q s, p̄ c]]` of `SU(2)` for `x = (p, q, c + is)`. -/
noncomputable def su2OfPhases (x : Circle × Circle × Circle) : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![(x.1 : ℂ) * (((x.2.2 : ℂ).re : ℝ) : ℂ), -star ((x.2.1 : ℂ) * (((x.2.2 : ℂ).im : ℝ) : ℂ));
      (x.2.1 : ℂ) * (((x.2.2 : ℂ).im : ℝ) : ℂ), star ((x.1 : ℂ) * (((x.2.2 : ℂ).re : ℝ) : ℂ))],
    su2_form_mem (su2_phases_norm x.1 x.2.1 x.2.2)⟩

/-- **The matrix depends continuously on the two phases and the point of the circle.** -/
theorem continuous_su2OfPhases : Continuous su2OfPhases := by
  have hcoe : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  have hz : Continuous fun x : Circle × Circle × Circle => (x.2.2 : ℂ) :=
    hcoe.comp (continuous_snd.comp continuous_snd)
  have hc : Continuous fun x : Circle × Circle × Circle => (x.1 : ℂ) * (((x.2.2 : ℂ).re : ℝ) : ℂ) :=
    (hcoe.comp continuous_fst).mul (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hz))
  have hs : Continuous fun x : Circle × Circle × Circle => (x.2.1 : ℂ) * (((x.2.2 : ℂ).im : ℝ) : ℂ) :=
    (hcoe.comp (continuous_fst.comp continuous_snd)).mul
      (Complex.continuous_ofReal.comp (Complex.continuous_im.comp hz))
  have hc' : Continuous fun x : Circle × Circle × Circle => star ((x.1 : ℂ) * (((x.2.2 : ℂ).re : ℝ) : ℂ)) :=
    hc.star
  have hs' : Continuous fun x : Circle × Circle × Circle =>
      -star ((x.2.1 : ℂ) * (((x.2.2 : ℂ).im : ℝ) : ℂ)) := hs.star.neg
  refine Continuous.subtype_mk (continuous_matrix ?_) _
  exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨hc, hs'⟩, Fin.forall_fin_two.2 ⟨hs, hc'⟩⟩

/-- **A complex number is a phase times its absolute value.** -/
theorem exists_phase (w : ℂ) : ∃ p : Circle, (p : ℂ) * ((‖w‖ : ℝ) : ℂ) = w := by
  refine ⟨Circle.exp (Complex.arg w), ?_⟩
  rw [Circle.coe_exp, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I w

/-- **Two real numbers with `x² + y² = 1` are the coordinates of a point of the circle.** -/
theorem exists_circle_re_im {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ z : Circle, (z : ℂ).re = x ∧ (z : ℂ).im = y := by
  obtain ⟨z, hz⟩ := exists_phase ⟨x, y⟩
  have hn : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [Complex.sq_norm, Complex.normSq_mk]
    linear_combination h
  rw [hn, Complex.ofReal_one, mul_one] at hz
  exact ⟨z, congrArg Complex.re hz, congrArg Complex.im hz⟩

/-- **Every matrix of `SU(2)` comes from two phases and a point of the circle.** Its inverse is both its conjugate
transpose and its adjugate, so it is `[[a, −b̄], [b, ā]]` with `|a|² + |b|² = 1`; take the phases of `a` and `b` and the
point `|a| + i|b|`. -/
theorem su2OfPhases_surjective : Function.Surjective su2OfPhases := by
  intro g
  obtain ⟨hU, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp g.2
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin 2) (Fin 2) ℂ, A = (g : Matrix (Fin 2) (Fin 2) ℂ) := ⟨_, rfl⟩
  rw [← hA] at hU hdet
  have h3 : A * A.adjugate = 1 := by rw [Matrix.mul_adjugate, hdet, one_smul]
  have h4 : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hadj : star A = A.adjugate := by
    calc star A = star A * (A * A.adjugate) := by rw [h3, Matrix.mul_one]
      _ = star A * A * A.adjugate := (Matrix.mul_assoc _ _ _).symm
      _ = A.adjugate := by rw [h4, Matrix.one_mul]
  rw [Matrix.adjugate_fin_two] at hadj
  have h1 : star (A 0 0) = A 1 1 := congrFun (congrFun hadj 0) 0
  have h2 : star (A 1 0) = -A 0 1 := congrFun (congrFun hadj 0) 1
  have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact hdet
  have h5 : ((‖A 0 0‖ : ℝ) : ℂ) ^ 2 + ((‖A 1 0‖ : ℝ) : ℂ) ^ 2 = 1 := by
    have e1 : A 0 0 * star (A 0 0) = ((‖A 0 0‖ : ℝ) : ℂ) ^ 2 := Complex.mul_conj' (A 0 0)
    have e2 : A 1 0 * star (A 1 0) = ((‖A 1 0‖ : ℝ) : ℂ) ^ 2 := Complex.mul_conj' (A 1 0)
    rw [← e1, ← e2, h1, h2]
    linear_combination hdet'
  have h6 : ‖A 0 0‖ ^ 2 + ‖A 1 0‖ ^ 2 = 1 := by exact_mod_cast h5
  obtain ⟨p, hp⟩ := exists_phase (A 0 0)
  obtain ⟨q, hq⟩ := exists_phase (A 1 0)
  obtain ⟨z, hre, him⟩ := exists_circle_re_im h6
  refine ⟨(p, q, z), Subtype.ext ?_⟩
  change !![(p : ℂ) * (((z : ℂ).re : ℝ) : ℂ), -star ((q : ℂ) * (((z : ℂ).im : ℝ) : ℂ));
      (q : ℂ) * (((z : ℂ).im : ℝ) : ℂ), star ((p : ℂ) * (((z : ℂ).re : ℝ) : ℂ))] =
    (g : Matrix (Fin 2) (Fin 2) ℂ)
  rw [hre, him, hp, hq, h1, h2, neg_neg, ← hA]
  exact (Matrix.eta_fin_two A).symm

/-- **Whole-number points of `SU(2)` are dense as soon as two phases of infinite order are available.** Let `R` be a
subring of `ℂ`. Let `u` be a phase with `u` and `u⁻¹` in `R`, let `v` be a point of the circle with real and imaginary
part in `R`, and let both have dense powers. Then the matrices of `SU(2)` with entries in `R` are dense in `SU(2)`. -/
theorem su2_dense_of_phases (R : Subring ℂ) {u v : Circle} (hu : DenseRange fun n : ℤ => u ^ n)
    (hv : DenseRange fun n : ℤ => v ^ n) (huR : u ∈ phasesIn R) (hvR : v ∈ rotationsIn R) :
    Dense {g : Matrix.specialUnitaryGroup (Fin 2) ℂ | ∀ i j, (g : Matrix (Fin 2) (Fin 2) ℂ) i j ∈ R} := by
  have hP : Dense (phasesIn R : Set Circle) := by
    refine Dense.mono ?_ hu
    rintro _ ⟨n, rfl⟩
    exact Subgroup.zpow_mem (phasesIn R) huR n
  have hQ : Dense (rotationsIn R : Set Circle) := by
    refine Dense.mono ?_ hv
    rintro _ ⟨n, rfl⟩
    exact Subgroup.zpow_mem (rotationsIn R) hvR n
  refine Dense.mono ?_
    (su2OfPhases_surjective.denseRange.dense_image continuous_su2OfPhases (hP.prod (hP.prod hQ)))
  rintro _ ⟨⟨p, q, z⟩, ⟨hp, hq, hz⟩, rfl⟩
  have hp' : (p : ℂ) ∈ R ∧ ((p⁻¹ : Circle) : ℂ) ∈ R := hp
  have hq' : (q : ℂ) ∈ R ∧ ((q⁻¹ : Circle) : ℂ) ∈ R := hq
  have hz' : (((z : ℂ).re : ℝ) : ℂ) ∈ R ∧ (((z : ℂ).im : ℝ) : ℂ) ∈ R := hz
  have hstar : ∀ (r : Circle) (t : ℝ), star ((r : ℂ) * (t : ℂ)) = ((r⁻¹ : Circle) : ℂ) * (t : ℂ) := by
    intro r t
    rw [Circle.coe_inv_eq_conj, ← starRingEnd_apply, map_mul, Complex.conj_ofReal]
  have h00 : (p : ℂ) * (((z : ℂ).re : ℝ) : ℂ) ∈ R := R.mul_mem hp'.1 hz'.1
  have h01 : -star ((q : ℂ) * (((z : ℂ).im : ℝ) : ℂ)) ∈ R := by
    rw [hstar]
    exact R.neg_mem (R.mul_mem hq'.2 hz'.2)
  have h10 : (q : ℂ) * (((z : ℂ).im : ℝ) : ℂ) ∈ R := R.mul_mem hq'.1 hz'.2
  have h11 : star ((p : ℂ) * (((z : ℂ).re : ℝ) : ℂ)) ∈ R := by
    rw [hstar]
    exact R.mul_mem hp'.2 hz'.1
  change ∀ i j, ((su2OfPhases (p, q, z) : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ) i j ∈ R
  exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨h00, h01⟩, Fin.forall_fin_two.2 ⟨h10, h11⟩⟩

/-- **The phases over `ℤ[ω]` with powers of `13` below the line are dense in the circle.** `R` is any subring of `ℂ`
that contains `ω`, with `ω² + ω + 1 = 0`, and `1/13`; `phasesIn R` consists of the `z` on the circle with `z` and `z⁻¹`
in `R`. -/
theorem eisenstein_phases_dense {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (R : Subring ℂ) (hωR : ω ∈ R)
    (h13 : (1 / 13 : ℂ) ∈ R) : ∃ u ∈ phasesIn R, DenseRange fun n : ℤ => u ^ n := by
  have hnat : ∀ n : ℕ, (n : ℂ) ∈ R := fun n => natCast_mem R n
  obtain ⟨u, hu, hu', hdense⟩ := exists_circle_eisenstein_thirteen hω
  refine ⟨u, mem_phasesIn.2 ⟨?_, ?_⟩, hdense⟩
  · have e : (u : ℂ) = ((15 : ℕ) : ℂ) * (1 / 13) + ((7 : ℕ) : ℂ) * (ω * (1 / 13)) := by
      push_cast
      linear_combination hu / 13
    rw [e]
    exact R.add_mem (R.mul_mem (hnat 15) h13) (R.mul_mem (hnat 7) (R.mul_mem hωR h13))
  · have e : ((u⁻¹ : Circle) : ℂ) = ((8 : ℕ) : ℂ) * (1 / 13) - ((7 : ℕ) : ℂ) * (ω * (1 / 13)) := by
      push_cast at hu' ⊢
      linear_combination hu' / 13
    rw [e]
    exact R.sub_mem (R.mul_mem (hnat 8) h13) (R.mul_mem (hnat 7) (R.mul_mem hωR h13))

/-- **The weak force's group is filled by whole numbers over powers of `13`.** Let the subring `R` of `ℂ` contain `ω`,
with `ω² + ω + 1 = 0`, and `1/13`. Then the matrices of `SU(2)` with entries in `R` are dense in `SU(2)`: the phases are
the powers of `(15 + 7ω)/13`, the rotations those of `(5 + 12i)/13`. -/
theorem eisenstein_su2_dense {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (R : Subring ℂ) (hωR : ω ∈ R)
    (h13 : (1 / 13 : ℂ) ∈ R) :
    Dense {g : Matrix.specialUnitaryGroup (Fin 2) ℂ | ∀ i j, (g : Matrix (Fin 2) (Fin 2) ℂ) i j ∈ R} := by
  have hnat : ∀ n : ℕ, (n : ℂ) ∈ R := fun n => natCast_mem R n
  obtain ⟨u, huR, hu⟩ := eisenstein_phases_dense hω R hωR h13
  obtain ⟨v, hre, him⟩ := exists_circle_re_im (x := 5 / 13) (y := 12 / 13) (by norm_num)
  have hv : DenseRange fun n : ℤ => v ^ n := by
    refine circle_denseRange_zpow_of_trace (q := 10 / 13) ?_ ?_
    · rw [Circle.coe_inv_eq_conj, Complex.add_conj, hre]
      push_cast
      norm_num
    · intro m hm
      have h1 : (13 * m : ℚ) = 10 := by
        rw [hm]
        norm_num
      have h2 : 13 * m = 10 := by exact_mod_cast h1
      omega
  have hvR : v ∈ rotationsIn R := by
    refine mem_rotationsIn.2 ⟨?_, ?_⟩
    · have e : (((v : ℂ).re : ℝ) : ℂ) = ((5 : ℕ) : ℂ) * (1 / 13) := by
        rw [hre]
        push_cast
        ring
      rw [e]
      exact R.mul_mem (hnat 5) h13
    · have e : (((v : ℂ).im : ℝ) : ℂ) = ((12 : ℕ) : ℂ) * (1 / 13) := by
        rw [him]
        push_cast
        ring
      rw [e]
      exact R.mul_mem (hnat 12) h13
  exact su2_dense_of_phases R hu hv huR hvR

/-- **A pair of complex numbers is turned into `(r, 0)` with `r ≥ 0` by a matrix of `SU(2)`:** for `r > 0` by
`[[x̄, ȳ], [−y, x]]/r`, where `r² = |x|² + |y|²`. -/
theorem exists_su2_rotate (x y : ℂ) :
    ∃ g ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ r : ℝ, 0 ≤ r ∧ g 0 0 * x + g 0 1 * y = (r : ℂ) ∧
      g 1 0 * x + g 1 1 * y = 0 := by
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 :=
    ⟨Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2), Real.sqrt_nonneg _, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))⟩
  rcases hr0.eq_or_lt with h0 | hpos
  · have hsum : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 0 := by
      rw [← hr]
      exact (pow_eq_zero_iff two_ne_zero).2 h0.symm
    have hx2 : ‖x‖ ^ 2 = 0 := by linarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
    have hy2 : ‖y‖ ^ 2 = 0 := by linarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
    have hx : x = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hx2)
    have hy : y = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hy2)
    refine ⟨1, one_mem _, 0, le_rfl, ?_, ?_⟩
    · rw [hx, hy, mul_zero, mul_zero, add_zero, Complex.ofReal_zero]
    · rw [hx, hy, mul_zero, mul_zero, add_zero]
  · have hrC : (r : ℂ) ^ 2 = star x * x + star y * y := by
      have hx : star x * x = ((‖x‖ : ℝ) : ℂ) ^ 2 := Complex.conj_mul' x
      have hy : star y * y = ((‖y‖ : ℝ) : ℂ) ^ 2 := Complex.conj_mul' y
      rw [hx, hy]
      exact_mod_cast hr
    obtain ⟨t, ht, hst⟩ : ∃ t : ℂ, (r : ℂ) * t = 1 ∧ star t = t := by
      refine ⟨((r⁻¹ : ℝ) : ℂ), ?_, Complex.conj_ofReal _⟩
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
    have hsx : star (star x * t) = x * t := by rw [star_mul', star_star, hst]
    have hsy : star (-(y * t)) = -(star y * t) := by rw [star_neg, star_mul', hst]
    refine ⟨_, su2_form_mem (a := star x * t) (b := -(y * t)) ?_, r, hr0, ?_, ?_⟩
    · rw [hsx, hsy]
      linear_combination (-t ^ 2) * hrC + ((r : ℂ) * t + 1) * ht
    · change star x * t * x + -star (-(y * t)) * y = (r : ℂ)
      rw [hsy]
      linear_combination (-t) * hrC + (r : ℂ) * ht
    · change -(y * t) * x + star (star x * t) * y = 0
      rw [hsx]
      ring

/-- **Rows of `blkUp M * A`.** The first two rows of `A` are mixed by `M`, the third stays. -/
theorem blkUp_mul_apply {F : Type*} [Field F] (M : Matrix (Fin 2) (Fin 2) F) (A : Matrix (Fin 3) (Fin 3) F)
    (j : Fin 3) : (blkUp M * A) 0 j = M 0 0 * A 0 j + M 0 1 * A 1 j ∧
      (blkUp M * A) 1 j = M 1 0 * A 0 j + M 1 1 * A 1 j ∧ (blkUp M * A) 2 j = A 2 j := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Matrix.mul_apply, Fin.sum_univ_three] <;> simp [blkUp]

/-- **Rows of `blkDown M * A`.** The last two rows of `A` are mixed by `M`, the first stays. -/
theorem blkDown_mul_apply {F : Type*} [Field F] (M : Matrix (Fin 2) (Fin 2) F) (A : Matrix (Fin 3) (Fin 3) F)
    (j : Fin 3) : (blkDown M * A) 0 j = A 0 j ∧ (blkDown M * A) 1 j = M 0 0 * A 1 j + M 0 1 * A 2 j ∧
      (blkDown M * A) 2 j = M 1 0 * A 1 j + M 1 1 * A 2 j := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Matrix.mul_apply, Fin.sum_univ_three] <;> simp [blkDown]

/-- **A corner of a special unitary matrix is special unitary:** if `blkDown M` lies in `SU(3)`, then `M` lies in
`SU(2)`. -/
theorem mem_of_blkDown_mem {F : Type*} [Field F] [StarRing F] {M : Matrix (Fin 2) (Fin 2) F}
    (h : blkDown M ∈ Matrix.specialUnitaryGroup (Fin 3) F) : M ∈ Matrix.specialUnitaryGroup (Fin 2) F := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff] at h ⊢
  obtain ⟨hu, hd⟩ := h
  have hs : star (blkDown M) = blkDown (star M) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blkDown]
  rw [hs, ← blkDown_mul, ← blkDown_one] at hu
  have hinj : ∀ {P Q : Matrix (Fin 2) (Fin 2) F}, blkDown P = blkDown Q → P = Q := by
    intro P Q hPQ
    have h00 : P 0 0 = Q 0 0 := congrFun (congrFun hPQ 1) 1
    have h01 : P 0 1 = Q 0 1 := congrFun (congrFun hPQ 1) 2
    have h10 : P 1 0 = Q 1 0 := congrFun (congrFun hPQ 2) 1
    have h11 : P 1 1 = Q 1 1 := congrFun (congrFun hPQ 2) 2
    exact Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨h00, h01⟩, Fin.forall_fin_two.2 ⟨h10, h11⟩⟩)
  refine ⟨hinj hu, ?_⟩
  rw [← hd]
  simp [blkDown, Matrix.det_fin_three, Matrix.det_fin_two]

/-- **The conjugate transpose of a special unitary matrix is special unitary.** -/
theorem star_mem_specialUnitary {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (h : M ∈ Matrix.specialUnitaryGroup n ℂ) : star M ∈ Matrix.specialUnitaryGroup n ℂ := by
  obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp h
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · rw [star_star]
    exact Matrix.mem_unitaryGroup_iff'.mp hu
  · rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hd, star_one]

/-- **Every matrix of `SU(3)` is a product of three corners from `SU(2)`:** lower corner, upper corner, lower corner.
Rotate the last two rows until the first column is `(x, r, 0)`, then the first two rows until it is `(1, 0, 0)`. The
first row is then `(1, 0, 0)` too, and a lower corner is left. -/
theorem exists_su3_corners {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    ∃ a ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ b ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ c ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, blkDown a * blkUp b * blkDown c = A := by
  obtain ⟨g, hg, r, -, hr1, hr2⟩ := exists_su2_rotate (A 1 0) (A 2 0)
  obtain ⟨h, hh, s, hs, hs1, hs2⟩ := exists_su2_rotate (A 0 0) (r : ℂ)
  obtain ⟨C, hC⟩ : ∃ C, C = blkUp h * (blkDown g * A) := ⟨_, rfl⟩
  have hCmem : C ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
    rw [hC]
    exact mul_mem (blkUp_mem hh) (mul_mem (blkDown_mem hg) hA)
  have hB0 : (blkDown g * A) 0 0 = A 0 0 := (blkDown_mul_apply g A 0).1
  have hB1 : (blkDown g * A) 1 0 = (r : ℂ) := (blkDown_mul_apply g A 0).2.1.trans hr1
  have hB2 : (blkDown g * A) 2 0 = 0 := (blkDown_mul_apply g A 0).2.2.trans hr2
  have hC00 : C 0 0 = (s : ℂ) := by
    rw [hC, (blkUp_mul_apply h (blkDown g * A) 0).1, hB0, hB1]
    exact hs1
  have hC10 : C 1 0 = 0 := by
    rw [hC, (blkUp_mul_apply h (blkDown g * A) 0).2.1, hB0, hB1]
    exact hs2
  have hC20 : C 2 0 = 0 := by
    rw [hC, (blkUp_mul_apply h (blkDown g * A) 0).2.2]
    exact hB2
  have hU : star C * C = 1 := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hCmem).1
  have hrow : ∀ j, star (C 0 0) * C 0 j = (1 : Matrix (Fin 3) (Fin 3) ℂ) 0 j := by
    intro j
    rw [← hU, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, Matrix.star_apply, Matrix.star_apply, hC10,
      hC20, star_zero, zero_mul, zero_mul, add_zero, add_zero]
  have hs' : s = 1 := by
    have e : (s : ℂ) * (s : ℂ) = 1 := by
      have e0 := hrow 0
      rw [hC00, Matrix.one_apply_eq] at e0
      have hss : star (s : ℂ) = (s : ℂ) := Complex.conj_ofReal s
      rwa [hss] at e0
    have e' : s * s = 1 := by exact_mod_cast e
    have h2 : (s - 1) * (s + 1) = 0 := by linear_combination e'
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith
  have h00 : C 0 0 = 1 := by rw [hC00, hs', Complex.ofReal_one]
  have h01 : C 0 1 = 0 := by
    have e := hrow 1
    rwa [h00, star_one, one_mul, Matrix.one_apply_ne (show (0 : Fin 3) ≠ 1 by decide)] at e
  have h02 : C 0 2 = 0 := by
    have e := hrow 2
    rwa [h00, star_one, one_mul, Matrix.one_apply_ne (show (0 : Fin 3) ≠ 2 by decide)] at e
  obtain ⟨c, hc⟩ : ∃ c : Matrix (Fin 2) (Fin 2) ℂ, C = blkDown c := by
    refine ⟨!![C 1 1, C 1 2; C 2 1, C 2 2], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blkDown, h00, h01, h02, hC10, hC20]
  have hcmem : c ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := mem_of_blkDown_mem (by rw [← hc]; exact hCmem)
  have hgg : star g * g = 1 := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hg).1
  have hhh : star h * h = 1 := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hh).1
  refine ⟨star g, star_mem_specialUnitary hg, star h, star_mem_specialUnitary hh, c, hcmem, ?_⟩
  calc blkDown (star g) * blkUp (star h) * blkDown c
      = blkDown (star g) * (blkUp (star h) * blkUp h * (blkDown g * A)) := by
        rw [← hc, hC, Matrix.mul_assoc, Matrix.mul_assoc (blkUp (star h))]
    _ = blkDown (star g) * (blkDown g * A) := by rw [← blkUp_mul, hhh, blkUp_one, Matrix.one_mul]
    _ = A := by rw [← Matrix.mul_assoc, ← blkDown_mul, hgg, blkDown_one, Matrix.one_mul]

/-- The matrix `blkDown a * blkUp b * blkDown c` of `SU(3)` for three matrices `a`, `b`, `c` of `SU(2)`. -/
noncomputable def su3OfCorners (x : Matrix.specialUnitaryGroup (Fin 2) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ ×
    Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  ⟨blkDown (x.1 : Matrix (Fin 2) (Fin 2) ℂ) * blkUp (x.2.1 : Matrix (Fin 2) (Fin 2) ℂ) *
      blkDown (x.2.2 : Matrix (Fin 2) (Fin 2) ℂ),
    mul_mem (mul_mem (blkDown_mem x.1.2) (blkUp_mem x.2.1.2)) (blkDown_mem x.2.2.2)⟩

/-- **The product of the three corners depends continuously on them.** -/
theorem continuous_su3OfCorners : Continuous su3OfCorners := by
  have h0 : Continuous fun _ : Matrix (Fin 2) (Fin 2) ℂ => (0 : ℂ) := continuous_const
  have h1 : Continuous fun _ : Matrix (Fin 2) (Fin 2) ℂ => (1 : ℂ) := continuous_const
  have he : ∀ i j, Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j := fun i j => continuous_id.matrix_elem i j
  have hd : Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ => blkDown M := by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    exacts [h1, h0, h0, h0, he 0 0, he 0 1, h0, he 1 0, he 1 1]
  have hu : Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ => blkUp M := by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    exacts [he 0 0, he 0 1, h0, he 1 0, he 1 1, h0, h0, h0, h1]
  have h2 : Continuous fun g : Matrix.specialUnitaryGroup (Fin 2) ℂ => (g : Matrix (Fin 2) (Fin 2) ℂ) :=
    continuous_subtype_val
  exact Continuous.subtype_mk (((hd.comp (h2.comp continuous_fst)).matrix_mul
    (hu.comp (h2.comp (continuous_fst.comp continuous_snd)))).matrix_mul
      (hd.comp (h2.comp (continuous_snd.comp continuous_snd)))) _

/-- **The three corners reach all of `SU(3)`** (`exists_su3_corners`). -/
theorem su3OfCorners_surjective : Function.Surjective su3OfCorners := by
  intro A
  obtain ⟨a, ha, b, hb, c, hc, h⟩ := exists_su3_corners A.2
  exact ⟨(⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩), Subtype.ext h⟩

/-- **If the points of `SU(2)` with entries in `R` are dense, so are those of `SU(3)`,** for every subring `R` of `ℂ`:
products of corners have entries in `R`. -/
theorem su3_dense_of_su2 (R : Subring ℂ)
    (h : Dense {g : Matrix.specialUnitaryGroup (Fin 2) ℂ | ∀ i j, (g : Matrix (Fin 2) (Fin 2) ℂ) i j ∈ R}) :
    Dense {g : Matrix.specialUnitaryGroup (Fin 3) ℂ | ∀ i j, (g : Matrix (Fin 3) (Fin 3) ℂ) i j ∈ R} := by
  have hd : ∀ {M : Matrix (Fin 2) (Fin 2) ℂ}, (∀ i j, M i j ∈ R) → ∀ i j, blkDown M i j ∈ R := by
    intro M hM i j
    fin_cases i <;> fin_cases j
    exacts [R.one_mem, R.zero_mem, R.zero_mem, R.zero_mem, hM 0 0, hM 0 1, R.zero_mem, hM 1 0, hM 1 1]
  have hu : ∀ {M : Matrix (Fin 2) (Fin 2) ℂ}, (∀ i j, M i j ∈ R) → ∀ i j, blkUp M i j ∈ R := by
    intro M hM i j
    fin_cases i <;> fin_cases j
    exacts [hM 0 0, hM 0 1, R.zero_mem, hM 1 0, hM 1 1, R.zero_mem, R.zero_mem, R.zero_mem, R.one_mem]
  have hm : ∀ {M N : Matrix (Fin 3) (Fin 3) ℂ}, (∀ i j, M i j ∈ R) → (∀ i j, N i j ∈ R) →
      ∀ i j, (M * N) i j ∈ R := by
    intro M N hM hN i j
    rw [Matrix.mul_apply]
    exact R.sum_mem fun k _ => R.mul_mem (hM i k) (hN k j)
  refine Dense.mono ?_ (su3OfCorners_surjective.denseRange.dense_image continuous_su3OfCorners (h.prod (h.prod h)))
  rintro _ ⟨⟨a, b, c⟩, ⟨ha, hb, hc⟩, rfl⟩
  have ha' : ∀ i j, (a : Matrix (Fin 2) (Fin 2) ℂ) i j ∈ R := ha
  have hb' : ∀ i j, (b : Matrix (Fin 2) (Fin 2) ℂ) i j ∈ R := hb
  have hc' : ∀ i j, (c : Matrix (Fin 2) (Fin 2) ℂ) i j ∈ R := hc
  change ∀ i j, (blkDown (a : Matrix (Fin 2) (Fin 2) ℂ) * blkUp (b : Matrix (Fin 2) (Fin 2) ℂ) *
    blkDown (c : Matrix (Fin 2) (Fin 2) ℂ)) i j ∈ R
  exact hm (hm (hd ha') (hu hb')) (hd hc')

/-- **The strong force's group is filled by whole numbers over powers of `13`.** For a subring `R` of `ℂ` that contains
`ω`, with `ω² + ω + 1 = 0`, and `1/13`, the matrices of `SU(3)` with entries in `R` are dense in `SU(3)`. -/
theorem eisenstein_su3_dense {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (R : Subring ℂ) (hωR : ω ∈ R)
    (h13 : (1 / 13 : ℂ) ∈ R) :
    Dense {g : Matrix.specialUnitaryGroup (Fin 3) ℂ | ∀ i j, (g : Matrix (Fin 3) (Fin 3) ℂ) i j ∈ R} :=
  su3_dense_of_su2 R (eisenstein_su2_dense hω R hωR h13)

/-- The Standard Model's gauge group `S(U(2) × U(3))`: the pairs of a unitary 2×2 matrix and a unitary 3×3 matrix whose
determinants multiply to `1`. -/
def smGroup : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ × Matrix.unitaryGroup (Fin 3) ℂ) where
  carrier := {g | (g.1 : Matrix (Fin 2) (Fin 2) ℂ).det * (g.2 : Matrix (Fin 3) (Fin 3) ℂ).det = 1}
  mul_mem' := by
    intro a b ha hb
    have ha' : (a.1 : Matrix (Fin 2) (Fin 2) ℂ).det * (a.2 : Matrix (Fin 3) (Fin 3) ℂ).det = 1 := ha
    have hb' : (b.1 : Matrix (Fin 2) (Fin 2) ℂ).det * (b.2 : Matrix (Fin 3) (Fin 3) ℂ).det = 1 := hb
    change ((a.1 : Matrix (Fin 2) (Fin 2) ℂ) * (b.1 : Matrix (Fin 2) (Fin 2) ℂ)).det *
      ((a.2 : Matrix (Fin 3) (Fin 3) ℂ) * (b.2 : Matrix (Fin 3) (Fin 3) ℂ)).det = 1
    rw [Matrix.det_mul, Matrix.det_mul]
    linear_combination (b.1 : Matrix (Fin 2) (Fin 2) ℂ).det * (b.2 : Matrix (Fin 3) (Fin 3) ℂ).det * ha' + hb'
  one_mem' := by
    change (1 : Matrix (Fin 2) (Fin 2) ℂ).det * (1 : Matrix (Fin 3) (Fin 3) ℂ).det = 1
    rw [Matrix.det_one, Matrix.det_one, one_mul]
  inv_mem' := by
    intro a ha
    have ha' : (a.1 : Matrix (Fin 2) (Fin 2) ℂ).det * (a.2 : Matrix (Fin 3) (Fin 3) ℂ).det = 1 := ha
    change (star (a.1 : Matrix (Fin 2) (Fin 2) ℂ)).det * (star (a.2 : Matrix (Fin 3) (Fin 3) ℂ)).det = 1
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
      Matrix.det_conjTranspose, ← star_mul', ha', star_one]

/-- The elements of `S(U(2) × U(3))` all of whose matrix entries lie in a subring `R` of `ℂ`. -/
def smPoints (R : Subring ℂ) : Set smGroup :=
  {g | (∀ i j, (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ) i j ∈ R) ∧ ∀ i j, (g.1.2 : Matrix (Fin 3) (Fin 3) ℂ) i j ∈ R}

/-- **A phase times a unitary matrix is unitary.** -/
theorem circle_smul_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n] (z : Circle) {M : Matrix n n ℂ}
    (hM : M ∈ Matrix.unitaryGroup n ℂ) : (z : ℂ) • M ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  have hz : (z : ℂ) * star (z : ℂ) = 1 := by
    rw [← starRingEnd_apply, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hM, hz, one_smul]

/-- The element `(u³ a, u⁻² b)` of `S(U(2) × U(3))` for a phase `u`, a matrix `a` of `SU(2)` and a matrix `b` of
`SU(3)`. The six triples `(ζ, ζ³, ζ²)` with `ζ⁶ = 1` go to `1`: this is the lock. -/
noncomputable def smOfFactors
    (x : Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ × Matrix.specialUnitaryGroup (Fin 3) ℂ) : smGroup :=
  ⟨(⟨((x.1 ^ 3 : Circle) : ℂ) • (x.2.1 : Matrix (Fin 2) (Fin 2) ℂ),
      circle_smul_mem_unitaryGroup _ (Matrix.mem_specialUnitaryGroup_iff.mp x.2.1.2).1⟩,
    ⟨((x.1⁻¹ ^ 2 : Circle) : ℂ) • (x.2.2 : Matrix (Fin 3) (Fin 3) ℂ),
      circle_smul_mem_unitaryGroup _ (Matrix.mem_specialUnitaryGroup_iff.mp x.2.2.2).1⟩), by
    change (((x.1 ^ 3 : Circle) : ℂ) • (x.2.1 : Matrix (Fin 2) (Fin 2) ℂ)).det *
      (((x.1⁻¹ ^ 2 : Circle) : ℂ) • (x.2.2 : Matrix (Fin 3) (Fin 3) ℂ)).det = 1
    have e : (x.1 ^ 3) ^ 2 * (x.1⁻¹ ^ 2) ^ 3 = 1 := by group
    rw [Matrix.det_smul, Matrix.det_smul, Fintype.card_fin, Fintype.card_fin,
      (Matrix.mem_specialUnitaryGroup_iff.mp x.2.1.2).2, (Matrix.mem_specialUnitaryGroup_iff.mp x.2.2.2).2, mul_one,
      mul_one, ← Circle.coe_pow, ← Circle.coe_pow, ← Circle.coe_mul, e, Circle.coe_one]⟩

/-- **The element of `S(U(2) × U(3))` depends continuously on its three factors.** -/
theorem continuous_smOfFactors : Continuous smOfFactors := by
  have hcoe : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  have h1 : Continuous fun x : Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ × Matrix.specialUnitaryGroup (Fin 3) ℂ =>
      ((x.1 ^ 3 : Circle) : ℂ) := hcoe.comp (continuous_fst.pow 3)
  have h2 : Continuous fun x : Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ × Matrix.specialUnitaryGroup (Fin 3) ℂ =>
      ((x.1⁻¹ ^ 2 : Circle) : ℂ) := hcoe.comp (continuous_fst.inv.pow 2)
  have h3 : Continuous fun x : Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ × Matrix.specialUnitaryGroup (Fin 3) ℂ =>
      (x.2.1 : Matrix (Fin 2) (Fin 2) ℂ) := continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have h4 : Continuous fun x : Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ × Matrix.specialUnitaryGroup (Fin 3) ℂ =>
      (x.2.2 : Matrix (Fin 3) (Fin 3) ℂ) := continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · exact Continuous.subtype_mk (h1.smul h3) _
  · exact Continuous.subtype_mk (h2.smul h4) _

/-- **Every element of `S(U(2) × U(3))` is `(u³ a, u⁻² b)`** with a phase `u`, `a` in `SU(2)` and `b` in `SU(3)`: take a
sixth root `u` of the determinant of the 2×2 part. -/
theorem smOfFactors_surjective : Function.Surjective smOfFactors := by
  rintro ⟨⟨⟨A, hA⟩, ⟨B, hB⟩⟩, h⟩
  have hdet : A.det * B.det = 1 := h
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq A.det (show (0 : ℕ) < 6 by norm_num)
  have hn : ‖z‖ = 1 := by
    have e : A.det * star A.det = 1 := by
      rw [← Matrix.det_conjTranspose, ← Matrix.star_eq_conjTranspose, ← Matrix.det_mul,
        Matrix.mem_unitaryGroup_iff.mp hA, Matrix.det_one]
    have e' : ((‖A.det‖ : ℝ) : ℂ) ^ 2 = 1 := (Complex.mul_conj' A.det).symm.trans e
    have h1 : ‖A.det‖ ^ 2 = 1 := by exact_mod_cast e'
    have h2 : ‖A.det‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg z) (show (6 : ℕ) ≠ 0 by norm_num)).1 ?_
    rw [← norm_pow, hz, h2]
  obtain ⟨u, hu⟩ := exists_phase z
  rw [hn, Complex.ofReal_one, mul_one] at hu
  have hu6 : ((u ^ 6 : Circle) : ℂ) = A.det := by rw [Circle.coe_pow, hu, hz]
  have ha : (((u ^ 3)⁻¹ : Circle) : ℂ) • A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨circle_smul_mem_unitaryGroup _ hA, ?_⟩
    have e : ((u ^ 3)⁻¹) ^ 2 * u ^ 6 = 1 := by group
    rw [Matrix.det_smul, Fintype.card_fin, ← hu6, ← Circle.coe_pow, ← Circle.coe_mul, e, Circle.coe_one]
  have hb : ((u ^ 2 : Circle) : ℂ) • B ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
    refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨circle_smul_mem_unitaryGroup _ hB, ?_⟩
    have e : (u ^ 2) ^ 3 = u ^ 6 := (pow_mul u 2 3).symm
    rw [Matrix.det_smul, Fintype.card_fin, ← Circle.coe_pow, e, hu6, hdet]
  refine ⟨(u, ⟨_, ha⟩, ⟨_, hb⟩), Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
  · change ((u ^ 3 : Circle) : ℂ) • ((((u ^ 3)⁻¹ : Circle) : ℂ) • A) = A
    rw [smul_smul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]
  · change ((u⁻¹ ^ 2 : Circle) : ℂ) • (((u ^ 2 : Circle) : ℂ) • B) = B
    rw [smul_smul, ← Circle.coe_mul, inv_pow, inv_mul_cancel, Circle.coe_one, one_smul]

/-- **`S(U(2) × U(3))` is compact and connected.** It is a continuous image of circles, through `SU(2)` and `SU(3)`. -/
theorem smGroup_compact_connected : CompactSpace smGroup ∧ ConnectedSpace smGroup := by
  have c2 : CompactSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
    Function.Surjective.compactSpace continuous_su2OfPhases su2OfPhases_surjective
  have k2 : ConnectedSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
    su2OfPhases_surjective.connectedSpace continuous_su2OfPhases
  have c3 : CompactSpace (Matrix.specialUnitaryGroup (Fin 3) ℂ) :=
    Function.Surjective.compactSpace continuous_su3OfCorners su3OfCorners_surjective
  have k3 : ConnectedSpace (Matrix.specialUnitaryGroup (Fin 3) ℂ) :=
    su3OfCorners_surjective.connectedSpace continuous_su3OfCorners
  exact ⟨Function.Surjective.compactSpace continuous_smOfFactors smOfFactors_surjective,
    smOfFactors_surjective.connectedSpace continuous_smOfFactors⟩

/-- **The Standard Model's group is filled by whole numbers over powers of `13`.** Let the subring `R` of `ℂ` contain
`ω`, with `ω² + ω + 1 = 0`, and `1/13`; the smallest such ring is `ℤ[ω, 1/13]`. Then the elements of `S(U(2) × U(3))`
with entries in `R` are dense in `S(U(2) × U(3))`. With the denominator `2` alone they are not, because the determinant
of the 2×2 part is then one of six units (`eisenstein_norm_four_pow`). -/
theorem eisenstein_sm_dense {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (R : Subring ℂ) (hωR : ω ∈ R) (h13 : (1 / 13 : ℂ) ∈ R) :
    Dense (smPoints R) := by
  have h1 : Dense (phasesIn R : Set Circle) := by
    obtain ⟨u, huR, hu⟩ := eisenstein_phases_dense hω R hωR h13
    refine Dense.mono ?_ hu
    rintro _ ⟨n, rfl⟩
    exact Subgroup.zpow_mem (phasesIn R) huR n
  refine Dense.mono ?_ (smOfFactors_surjective.denseRange.dense_image continuous_smOfFactors
    (h1.prod ((eisenstein_su2_dense hω R hωR h13).prod (eisenstein_su3_dense hω R hωR h13))))
  rintro _ ⟨⟨u, a, b⟩, ⟨hu, ha, hb⟩, rfl⟩
  have hu' : u ∈ phasesIn R := hu
  have ha' : ∀ i j, (a : Matrix (Fin 2) (Fin 2) ℂ) i j ∈ R := ha
  have hb' : ∀ i j, (b : Matrix (Fin 3) (Fin 3) ℂ) i j ∈ R := hb
  have h3 : ((u ^ 3 : Circle) : ℂ) ∈ R := (mem_phasesIn.1 ((phasesIn R).pow_mem hu' 3)).1
  have h2 : ((u⁻¹ ^ 2 : Circle) : ℂ) ∈ R := (mem_phasesIn.1 ((phasesIn R).pow_mem ((phasesIn R).inv_mem hu') 2)).1
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · change ((u ^ 3 : Circle) : ℂ) * (a : Matrix (Fin 2) (Fin 2) ℂ) i j ∈ R
    exact R.mul_mem h3 (ha' i j)
  · change ((u⁻¹ ^ 2 : Circle) : ℂ) * (b : Matrix (Fin 3) (Fin 3) ℂ) i j ∈ R
    exact R.mul_mem h2 (hb' i j)

/-- **Once `13` is allowed below the line, a summable gauge-invariant weight sees only hypercharge.** This is
`eisenstein_sm_gauge_weight` for the denominator `13` instead of `2`. Let the links lie in a subgroup `Γ` of
`S(U(2) × U(3))` that contains every element with entries in a ring `R` with `ω` and `1/13` in it. A summable weight on
the links outside a maximal tree that does not change when all of them are conjugated by the same element of `Γ` is
nonzero only where every link has two blocks that are multiples of `1`. By density such a link commutes with the whole
group (`gauge_weight_central`). -/
theorem eisenstein_sm_gauge_weight_thirteen {ι : Type*} {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (R : Subring ℂ)
    (hωR : ω ∈ R) (h13 : (1 / 13 : ℂ) ∈ R) {Γ : Subgroup smGroup} (hΓ : smPoints R ⊆ (Γ : Set smGroup))
    {W : (ι → Γ) → ℝ} (hW : Summable W) (hinv : ∀ (h : Γ) (U : ι → Γ), W (fun i => h * U i * h⁻¹) = W U)
    {U : ι → Γ} (hU : W U ≠ 0) (i : ι) :
    (∃ z : ℂ, ((U i : smGroup).1.1 : Matrix (Fin 2) (Fin 2) ℂ) = z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ∃ w : ℂ, ((U i : smGroup).1.2 : Matrix (Fin 3) (Fin 3) ℂ) = w • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have hconn : ConnectedSpace smGroup := smGroup_compact_connected.2
  have hcentral : ∀ x : smGroup, x * (U i : smGroup) * x⁻¹ = (U i : smGroup) :=
    gauge_weight_central (Dense.mono hΓ (eisenstein_sm_dense hω R hωR h13)) hW hinv hU i
  have hfin : (Set.range fun x : smGroup => x * (U i : smGroup) * x⁻¹).Finite := by
    refine (Set.finite_singleton (U i : smGroup)).subset ?_
    rintro _ ⟨x, rfl⟩
    exact hcentral x
  have hstar : star ω = ω ^ 2 := star_eisenstein hω
  -- the two blocks as representations of the group
  obtain ⟨ρ₂, hρ₂⟩ : ∃ ρ : smGroup →* Matrix (Fin 2) (Fin 2) ℂ, ∀ g, ρ g = (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨{ toFun := fun g => (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ), map_one' := rfl, map_mul' := fun _ _ => rfl },
      fun _ => rfl⟩
  obtain ⟨ρ₃, hρ₃⟩ : ∃ ρ : smGroup →* Matrix (Fin 3) (Fin 3) ℂ, ∀ g, ρ g = (g.1.2 : Matrix (Fin 3) (Fin 3) ℂ) :=
    ⟨{ toFun := fun g => (g.1.2 : Matrix (Fin 3) (Fin 3) ℂ), map_one' := rfl, map_mul' := fun _ _ => rfl },
      fun _ => rfl⟩
  have hw : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g : smGroup, ρ₂ g = M := by
    intro M hM
    obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hM
    refine ⟨⟨(⟨M, hu⟩, 1), ?_⟩, hρ₂ _⟩
    change M.det * (1 : Matrix (Fin 3) (Fin 3) ℂ).det = 1
    rw [hd, Matrix.det_one, one_mul]
  have hc : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ, ∃ g : smGroup, ρ₃ g = M := by
    intro M hM
    obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hM
    refine ⟨⟨(1, ⟨M, hu⟩), ?_⟩, hρ₃ _⟩
    change (1 : Matrix (Fin 2) (Fin 2) ℂ).det * M.det = 1
    rw [hd, Matrix.det_one, one_mul]
  have hA := eisHalfA_mem hω hstar
  have hB := eisHalfB_mem hω hstar
  obtain ⟨w₁, hw₁⟩ := hw _ hA
  obtain ⟨w₂, hw₂⟩ := hw _ hB
  obtain ⟨c₁, hc₁⟩ := hc _ (blkUp_mem hA)
  obtain ⟨c₂, hc₂⟩ := hc _ (blkUp_mem hB)
  obtain ⟨c₃, hc₃⟩ := hc _ (blkDown_mem hA)
  obtain ⟨c₄, hc₄⟩ := hc _ (blkDown_mem hB)
  have h := eisenstein_sm_fc_central hω ρ₂ ρ₃ hw₁ hw₂ hc₁ hc₂ hc₃ hc₄ hfin
  rwa [hρ₂, hρ₃] at h

open MeasureTheory in
/-- **A few whole-number configurations reproduce the Standard Model's forces on a lattice exactly, for any finite list
of measurements.** Let the links of a lattice, finitely or infinitely many, take values in `S(U(2) × U(3))`, let the law
be a continuous function `W` of them, for instance Wilson's weight on a finite lattice, and let `ν` be a probability
measure that charges every nonempty open set, for instance the product of the invariant measures. Then for any `k`
continuous functions of the links there are at most `k + 2` configurations, all of whose matrix entries lie in `R`, for
instance in `ℤ[ω, 1/13]`, with positive multiplicities of sum `1`, that give exactly the same total weight and the same
`k` weighted integrals, so the same `k` averages. The multiplicities are real numbers that depend on the list and need
not be local; nothing is said about gauge invariance of the finite list, about matter fields or about the continuum.
Every compact gauge group with a dense set of whole-number points allows the same (`exists_exact_weighted_average`), so
this does not single out the Standard Model. -/
theorem sm_averages_whole_numbers {L : Type*} {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (R : Subring ℂ) (hωR : ω ∈ R)
    (h13 : (1 / 13 : ℂ) ∈ R) [MeasurableSpace (L → smGroup)] [OpensMeasurableSpace (L → smGroup)]
    (ν : Measure (L → smGroup)) [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure] {W : (L → smGroup) → ℝ}
    (hW : Continuous W) {k : ℕ} {f : Fin k → (L → smGroup) → ℝ} (hf : ∀ j, Continuous (f j)) :
    ∃ (n : ℕ) (U : Fin n → L → smGroup) (m : Fin n → ℝ), n ≤ k + 2 ∧ (∀ i l, U i l ∈ smPoints R) ∧ (∀ i, 0 < m i) ∧
      ∑ i, m i = 1 ∧ ∑ i, m i * W (U i) = ∫ x, W x ∂ν ∧
      ∀ j, ∑ i, m i * (f j (U i) * W (U i)) = ∫ x, f j x * W x ∂ν := by
  have hcomp : CompactSpace smGroup := smGroup_compact_connected.1
  exact exists_exact_weighted_average ν (eisenstein_sm_dense hω R hωR h13) hW hf

end WholeNumberLinksDense

/-! ### When the total is finite: exactly when no site value is fixed by infinitely many transformations -/

section FiniteTotal

/-- Links and site values on a finite graph: the link `i`, from the site `s i` to the site `t i`, carries an element of
a group `Γ`, and every site carries a point of a set `S` on which `Γ` acts. -/
@[ext] structure LinkSite (Γ S : Type*) {ι V : Type*} (s t : ι → V) where
  /-- the values of the links -/
  link : ι → Γ
  /-- the values at the sites -/
  site : V → S

/-- Gauge transformations: one group element `g v` for each site changes the link `i` to `g (s i) U_i g (t i)⁻¹` and
the site value `x_v` to `g v • x_v`. -/
instance LinkSite.gaugeAction {Γ S ι V : Type*} [Group Γ] [MulAction Γ S] (s t : ι → V) :
    MulAction (V → Γ) (LinkSite Γ S s t) where
  smul g c := ⟨fun i => g (s i) * c.link i * (g (t i))⁻¹, fun v => g v • c.site v⟩
  one_smul c := by
    refine LinkSite.ext (funext fun i => ?_) (funext fun v => one_smul Γ (c.site v))
    show (1 : Γ) * c.link i * (1 : Γ)⁻¹ = c.link i
    rw [one_mul, inv_one, mul_one]
  mul_smul g h c := by
    refine LinkSite.ext (funext fun i => ?_) (funext fun v => mul_smul (g v) (h v) (c.site v))
    show g (s i) * h (s i) * c.link i * (g (t i) * h (t i))⁻¹ =
      g (s i) * (h (s i) * c.link i * (h (t i))⁻¹) * (g (t i))⁻¹
    group

/-- A local weight: a factor `A v` for the value at each site, a factor `B i` for each link and the values at its two
ends, and finitely many further factors `D p`, such as plaquette factors. -/
def localWeight {Γ S ι V P : Type*} [Fintype ι] [Fintype V] [Fintype P] {s t : ι → V} (A : V → S → ℝ)
    (B : ι → S → Γ → S → ℝ) (D : P → LinkSite Γ S s t → ℝ) (c : LinkSite Γ S s t) : ℝ :=
  (∏ v, A v (c.site v)) * (∏ i, B i (c.site (s i)) (c.link i) (c.site (t i))) * ∏ p, D p c

/-- Enlarging a relation keeps what it connects connected. -/
private theorem eqvGen_of_le {α : Type*} {r p : α → α → Prop} {a b : α} (hab : Relation.EqvGen r a b)
    (h : ∀ a b, r a b → p a b) : Relation.EqvGen p a b := by
  induction hab with
  | rel a b hab => exact Relation.EqvGen.rel a b (h a b hab)
  | refl a => exact Relation.EqvGen.refl a
  | symm a b _ ih => exact Relation.EqvGen.symm a b ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans a b c ih₁ ih₂

/-- The configuration `c` with the value of the link `l₀` replaced by `y`. -/
private def setLink {Γ S ι V : Type*} [DecidableEq ι] {s t : ι → V} (c : LinkSite Γ S s t) (l₀ : ι) (y : Γ) :
    LinkSite Γ S s t :=
  ⟨Function.update c.link l₀ y, c.site⟩

/-- The gauge transformations that relate two configurations differing from `c` only on the link `l₀`: if the other
links on which `c` is `1` connect all sites, such a transformation is the same at all sites, fixes the site values of
`c` and commutes with its other links. -/
private theorem setLink_gauge {Γ S ι V : Type*} [Group Γ] [MulAction Γ S] [DecidableEq ι] {s t : ι → V}
    {c : LinkSite Γ S s t} {l₀ : ι}
    (hconn : ∀ v w, Relation.EqvGen (fun v w => ∃ i, i ≠ l₀ ∧ c.link i = 1 ∧ s i = v ∧ t i = w) v w)
    {g : V → Γ} {y y' : Γ} (h : g • setLink c l₀ y = setLink c l₀ y') :
    (∀ v, g v = g (s l₀)) ∧ ((∀ v, g (s l₀) • c.site v = c.site v) ∧
      ∀ i, i ≠ l₀ → g (s l₀) * c.link i = c.link i * g (s l₀)) ∧ g (s l₀) * y * (g (s l₀))⁻¹ = y' := by
  have hsite : ∀ v, g v • c.site v = c.site v := fun v => congrFun (congrArg LinkSite.site h) v
  have hlink : ∀ i, g (s i) * Function.update c.link l₀ y i * (g (t i))⁻¹ = Function.update c.link l₀ y' i :=
    fun i => congrFun (congrArg LinkSite.link h) i
  have hlink' : ∀ i, i ≠ l₀ → g (s i) * c.link i * (g (t i))⁻¹ = c.link i := by
    intro i hi
    have e := hlink i
    rwa [Function.update_of_ne hi, Function.update_of_ne hi] at e
  have hstep : ∀ v w, Relation.EqvGen (fun v w => ∃ i, i ≠ l₀ ∧ c.link i = 1 ∧ s i = v ∧ t i = w) v w →
      g v = g w := by
    intro v w hvw
    induction hvw with
    | rel v w h' =>
      obtain ⟨i, hi, h1, rfl, rfl⟩ := h'
      have e := hlink' i hi
      rw [h1, mul_one] at e
      exact mul_inv_eq_one.1 e
    | refl v => rfl
    | symm v w _ h' => exact h'.symm
    | trans u v w _ _ h₁ h₂ => exact h₁.trans h₂
  have hc : ∀ v, g v = g (s l₀) := fun v => hstep v (s l₀) (hconn v (s l₀))
  refine ⟨hc, ⟨fun v => ?_, fun i hi => ?_⟩, ?_⟩
  · have e := hsite v
    rwa [hc v] at e
  · have e := hlink' i hi
    rw [hc (s i), hc (t i)] at e
    exact mul_inv_eq_iff_eq_mul.1 e
  · have e := hlink l₀
    rwa [Function.update_self, Function.update_self, hc (t l₀)] at e

/-- Replacing the value `U` of the link `l₀` by `h U h⁻¹` changes no factor, if `h` fixes the site values and commutes
with the other links seen by each factor that sees `l₀`. -/
private theorem setLink_factor {Γ S ι V P : Type*} [Group Γ] [MulAction Γ S] [DecidableEq ι] {s t : ι → V}
    {D : P → LinkSite Γ S s t → ℝ} {L : P → Set ι}
    (hD : ∀ p (g : V → Γ) (c : LinkSite Γ S s t), D p (g • c) = D p c)
    (hL : ∀ p (c c' : LinkSite Γ S s t), c.site = c'.site → (∀ i ∈ L p, c.link i = c'.link i) → D p c = D p c')
    {c : LinkSite Γ S s t} {l₀ : ι} {h : Γ} (h1 : ∀ v, h • c.site v = c.site v)
    (h2 : ∀ p, l₀ ∈ L p → ∀ i ∈ L p, i ≠ l₀ → h * c.link i = c.link i * h) (p : P) :
    D p (setLink c l₀ (h * c.link l₀ * h⁻¹)) = D p c := by
  by_cases hp : l₀ ∈ L p
  · rw [← hD p (fun _ => h) c]
    refine hL p _ _ (funext fun v => (h1 v).symm) fun i hi => ?_
    show Function.update c.link l₀ (h * c.link l₀ * h⁻¹) i = h * c.link i * h⁻¹
    by_cases hil : i = l₀
    · rw [hil, Function.update_self]
    · rw [Function.update_of_ne hil, h2 p hp i hi hil, mul_inv_cancel_right]
  · refine hL p _ _ rfl fun i hi => ?_
    have hil : i ≠ l₀ := fun hil => hp (hil ▸ hi)
    show Function.update c.link l₀ (h * c.link l₀ * h⁻¹) i = c.link i
    exact Function.update_of_ne hil _ _

/-- A configuration gauge equivalent to one that differs from `c` only on `l₀` is fixed by at least one and at most as
many gauge transformations as a finite set `C` has elements, if `C` contains all group elements that fix the site
values of `c` and commute with its other links. -/
private theorem card_stabilizer_setLink {Γ S ι V : Type*} [Group Γ] [MulAction Γ S] [DecidableEq ι] {s t : ι → V}
    {c : LinkSite Γ S s t} {l₀ : ι}
    (hconn : ∀ v w, Relation.EqvGen (fun v w => ∃ i, i ≠ l₀ ∧ c.link i = 1 ∧ s i = v ∧ t i = w) v w)
    {C : Set Γ} (hC : C.Finite)
    (hCc : ∀ g : Γ, ((∀ v, g • c.site v = c.site v) ∧ ∀ i, i ≠ l₀ → g * c.link i = c.link i * g) → g ∈ C)
    {c' : LinkSite Γ S s t} {y : Γ} (hc' : c' ∈ MulAction.orbit (V → Γ) (setLink c l₀ y)) :
    (Nat.card C : ℝ)⁻¹ ≤ (Nat.card (MulAction.stabilizer (V → Γ) c') : ℝ)⁻¹ := by
  have hCf : Finite C := hC.to_subtype
  have e : MulAction.stabilizer (V → Γ) c' ≃* MulAction.stabilizer (V → Γ) (setLink c l₀ y) :=
    MulAction.stabilizerEquivStabilizerOfOrbitRel (MulAction.orbitRel_apply.2 hc')
  have hg : ∀ g : MulAction.stabilizer (V → Γ) (setLink c l₀ y),
      (g : V → Γ) • setLink c l₀ y = setLink c l₀ y := fun g => MulAction.mem_stabilizer_iff.1 g.2
  have hinj : Function.Injective fun g : MulAction.stabilizer (V → Γ) (setLink c l₀ y) =>
      (⟨(g : V → Γ) (s l₀), hCc _ (setLink_gauge hconn (hg g)).2.1⟩ : C) := by
    intro g g' hgg
    refine Subtype.ext (funext fun v => ?_)
    rw [(setLink_gauge hconn (hg g)).1 v, (setLink_gauge hconn (hg g')).1 v]
    exact congrArg Subtype.val hgg
  have hfin : Finite (MulAction.stabilizer (V → Γ) (setLink c l₀ y)) := Finite.of_injective _ hinj
  have hfin' : Finite (MulAction.stabilizer (V → Γ) c') := Finite.of_injective e e.injective
  have h1 : Nat.card (MulAction.stabilizer (V → Γ) c') ≤ Nat.card C := by
    rw [Nat.card_congr e.toEquiv]
    exact Nat.card_le_card_of_injective _ hinj
  have h0 : 0 < Nat.card (MulAction.stabilizer (V → Γ) c') := Nat.card_pos
  exact inv_anti₀ (Nat.cast_pos.2 h0) (Nat.cast_le.2 h1)

/-- **A finite total leaves every link finitely many images under what its surroundings leave free.** Links lie in a
group `Γ`, site values in a set on which `Γ` acts, and the weight is a product of finitely many gauge-invariant factors
`D p`, where `D p` depends on the site values and on the links in `L p` only. Add up the weights of the gauge classes,
each class counted with a number `m q` that is at least one over the number of transformations that fix a
configuration of the class (`0` if they are infinitely many): counting each class once is a special case, and so is
dividing by the volume of the gauge group. Let `c` be a configuration of nonzero weight and `l₀` a link such that the
other links on which `c` is `1` connect all sites and only finitely many elements of `Γ` both fix all site values and
commute with all other links. If the total is finite, `h U h⁻¹` takes only finitely many values, where `U` is the value
of `l₀` and `h` runs over the elements that fix the site values and commute with the links next to `l₀`, that is, with
the other links seen by a factor that sees `l₀`. -/
theorem finite_conjugates_of_finite_total {Γ S ι V P : Type*} [Group Γ] [MulAction Γ S] [Fintype P] {s t : ι → V}
    {D : P → LinkSite Γ S s t → ℝ} {L : P → Set ι}
    (hD : ∀ p (g : V → Γ) (c : LinkSite Γ S s t), D p (g • c) = D p c)
    (hL : ∀ p (c c' : LinkSite Γ S s t), c.site = c'.site → (∀ i ∈ L p, c.link i = c'.link i) → D p c = D p c')
    {m : MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t) → ℝ}
    (hm : ∀ q : MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t),
      (Nat.card (MulAction.stabilizer (V → Γ) q.out) : ℝ)⁻¹ ≤ m q)
    (hsum : Summable fun q : MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t) => m q * ∏ p, D p q.out)
    {c : LinkSite Γ S s t} {l₀ : ι}
    (hconn : ∀ v w, Relation.EqvGen (fun v w => ∃ i, i ≠ l₀ ∧ c.link i = 1 ∧ s i = v ∧ t i = w) v w)
    (hC : {g : Γ | (∀ v, g • c.site v = c.site v) ∧ ∀ i, i ≠ l₀ → g * c.link i = c.link i * g}.Finite)
    (hW : ∏ p, D p c ≠ 0) :
    {y : Γ | ∃ h : Γ, (∀ v, h • c.site v = c.site v) ∧
      (∀ p, l₀ ∈ L p → ∀ i ∈ L p, i ≠ l₀ → h * c.link i = c.link i * h) ∧ h * c.link l₀ * h⁻¹ = y}.Finite := by
  classical
  obtain ⟨C, hCf, hCc⟩ : ∃ C : Set Γ, C.Finite ∧
      ∀ g : Γ, ((∀ v, g • c.site v = c.site v) ∧ ∀ i, i ≠ l₀ → g * c.link i = c.link i * g) → g ∈ C :=
    ⟨_, hC, fun _ h => h⟩
  obtain ⟨cl, horb, hfib⟩ : ∃ cl : Γ → MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t),
      (∀ y, (cl y).out ∈ MulAction.orbit (V → Γ) (setLink c l₀ y)) ∧
        ∀ y y', cl y = cl y' → setLink c l₀ y ∈ MulAction.orbit (V → Γ) (setLink c l₀ y') :=
    ⟨fun y => Quotient.mk (MulAction.orbitRel (V → Γ) (LinkSite Γ S s t)) (setLink c l₀ y),
      fun _ => MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel (V → Γ) (LinkSite Γ S s t)) _),
      fun _ _ h => MulAction.orbitRel_apply.1 (Quotient.exact h)⟩
  have hpos : 0 < (Nat.card C : ℝ)⁻¹ * |∏ p, D p c| := by
    have hCf' : Finite C := hCf.to_subtype
    have hCn : Nonempty C := ⟨⟨1, hCc 1 ⟨fun _ => one_smul Γ _, fun _ _ => (one_mul _).trans (mul_one _).symm⟩⟩⟩
    exact mul_pos (inv_pos.2 (Nat.cast_pos.2 Nat.card_pos)) (abs_pos.2 hW)
  refine Set.Finite.of_finite_fibers cl ?_ ?_
  · have hev := Metric.tendsto_nhds.1 hsum.tendsto_cofinite_zero _ hpos
    rw [Filter.eventually_cofinite] at hev
    refine hev.subset ?_
    rintro _ ⟨_, ⟨h, h1, h2, rfl⟩, rfl⟩
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (horb (h * c.link l₀ * h⁻¹))
    have hw : ∏ p, D p (cl (h * c.link l₀ * h⁻¹)).out = ∏ p, D p c := by
      rw [← hg]
      exact Finset.prod_congr rfl fun p _ => (hD p g _).trans (setLink_factor hD hL h1 h2 p)
    have hcard := (card_stabilizer_setLink hconn hCf hCc (horb (h * c.link l₀ * h⁻¹))).trans (hm _)
    show ¬ dist (m (cl (h * c.link l₀ * h⁻¹)) * ∏ p, D p (cl (h * c.link l₀ * h⁻¹)).out) 0 <
      (Nat.card C : ℝ)⁻¹ * |∏ p, D p c|
    rw [Real.dist_0_eq_abs, not_lt, abs_mul, hw]
    exact mul_le_mul_of_nonneg_right (hcard.trans (le_abs_self _)) (abs_nonneg _)
  · rintro _ ⟨y₀, _, rfl⟩
    refine (hCf.image fun k => k * y₀ * k⁻¹).subset ?_
    rintro y ⟨_, hy⟩
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (hfib y y₀ hy)
    exact ⟨g (s l₀), hCc _ (setLink_gauge hconn hg).2.1, (setLink_gauge hconn hg).2.2⟩

/-- All factors of a local weight in one list. -/
private def allFactors {Γ S ι V P : Type*} {s t : ι → V} (A : V → S → ℝ) (B : ι → S → Γ → S → ℝ)
    (D : P → LinkSite Γ S s t → ℝ) : V ⊕ (ι ⊕ P) → LinkSite Γ S s t → ℝ
  | Sum.inl v, c => A v (c.site v)
  | Sum.inr (Sum.inl i), c => B i (c.site (s i)) (c.link i) (c.site (t i))
  | Sum.inr (Sum.inr p), c => D p c

/-- The links that each factor of a local weight sees. -/
private def allLinks {ι P : Type*} (V : Type*) (L : P → Set ι) : V ⊕ (ι ⊕ P) → Set ι
  | Sum.inl _ => ∅
  | Sum.inr (Sum.inl i) => {i}
  | Sum.inr (Sum.inr p) => L p

private theorem localWeight_eq_prod {Γ S ι V P : Type*} [Fintype ι] [Fintype V] [Fintype P] {s t : ι → V}
    (A : V → S → ℝ) (B : ι → S → Γ → S → ℝ) (D : P → LinkSite Γ S s t → ℝ) (c : LinkSite Γ S s t) :
    localWeight A B D c = ∏ p, allFactors A B D p c := by
  have h1 : ∏ p, allFactors A B D p c =
      (∏ v, A v (c.site v)) * ∏ q : ι ⊕ P, allFactors A B D (Sum.inr q) c := Fintype.prod_sum_type _
  have h2 : ∏ q : ι ⊕ P, allFactors A B D (Sum.inr q) c =
      (∏ i, B i (c.site (s i)) (c.link i) (c.site (t i))) * ∏ p, D p c := Fintype.prod_sum_type _
  rw [h1, h2]
  exact mul_assoc _ _ _

/-- **A finite total forces finite stabilisers and countably many kinds of site values.** Take the links and site
values of `LinkSite` on a finite graph and a weight that is a product of positive gauge-invariant factors: one for
each site value, one for each link together with the values at its ends, and finitely many further ones, such as
plaquette factors, the factor `D p` seeing only the links in `L p`. Let the gauge classes be counted as in
`finite_conjugates_of_finite_total`. Suppose the graph has a link `l₀` and further links `l j`, never seen together
with `l₀` by one of the further factors, such that the remaining links still connect all sites, and that `Γ` has
elements `u j` such that only finitely many elements that fix a given site value commute with all `u j`. If the total
is finite, every site value is fixed by only finitely many elements of `Γ`, and the site values form countably many
orbits. The proof puts one value at all sites, `u j` on `l j`, a value `y` on `l₀` and `1` on the other links: the
images of `y` under the stabiliser give as many classes of the same weight, up to a finite number. -/
theorem finite_stabilisers_of_finite_total {Γ S ι V P κ : Type*} [Group Γ] [MulAction Γ S] [Fintype ι] [Fintype V]
    [Fintype P] [Finite κ] {s t : ι → V} {u : κ → Γ} {l₀ : ι} {l : κ → ι} (hl : Function.Injective l)
    (hl₀ : ∀ j, l j ≠ l₀)
    (hconn : ∀ v w, Relation.EqvGen (fun v w => ∃ i, i ≠ l₀ ∧ (∀ j, i ≠ l j) ∧ s i = v ∧ t i = w) v w)
    (hu : ∀ x : S, {g : Γ | g • x = x ∧ ∀ j, g * u j = u j * g}.Finite)
    {A : V → S → ℝ} {B : ι → S → Γ → S → ℝ} {D : P → LinkSite Γ S s t → ℝ} {L : P → Set ι}
    (hA0 : ∀ v x, 0 < A v x) (hB0 : ∀ i x w y, 0 < B i x w y) (hD0 : ∀ p c, 0 < D p c)
    (hA : ∀ v (g : Γ) x, A v (g • x) = A v x)
    (hB : ∀ i (g h : Γ) x w y, B i (g • x) (g * w * h⁻¹) (h • y) = B i x w y)
    (hD : ∀ p (g : V → Γ) (c : LinkSite Γ S s t), D p (g • c) = D p c)
    (hDL : ∀ p (c c' : LinkSite Γ S s t), c.site = c'.site → (∀ i ∈ L p, c.link i = c'.link i) → D p c = D p c')
    (hL : ∀ p, l₀ ∈ L p → ∀ j, l j ∉ L p)
    {m : MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t) → ℝ}
    (hm : ∀ q : MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t),
      (Nat.card (MulAction.stabilizer (V → Γ) q.out) : ℝ)⁻¹ ≤ m q)
    (hsum : Summable fun q : MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t) =>
      m q * localWeight A B D q.out) :
    Countable (MulAction.orbitRel.Quotient Γ S) ∧ ∀ x : S, Finite (MulAction.stabilizer Γ x) := by
  classical
  have hpos : ∀ p c, 0 < allFactors A B D p c := by
    rintro (v | i | p) c
    · exact hA0 v _
    · exact hB0 i _ _ _
    · exact hD0 p c
  have hinv : ∀ p (g : V → Γ) (c : LinkSite Γ S s t), allFactors A B D p (g • c) = allFactors A B D p c := by
    rintro (v | i | p) g c
    · exact hA v (g v) (c.site v)
    · exact hB i (g (s i)) (g (t i)) (c.site (s i)) (c.link i) (c.site (t i))
    · exact hD p g c
  have hsee : ∀ p (c c' : LinkSite Γ S s t), c.site = c'.site → (∀ i ∈ allLinks V L p, c.link i = c'.link i) →
      allFactors A B D p c = allFactors A B D p c' := by
    rintro (v | i | p) c c' hs hlk
    · exact congrArg (A v) (congrFun hs v)
    · show B i (c.site (s i)) (c.link i) (c.site (t i)) = B i (c'.site (s i)) (c'.link i) (c'.site (t i))
      have e : c.link i = c'.link i := hlk i (Set.mem_singleton i)
      rw [hs, e]
    · exact hDL p c c' hs hlk
  have hsum' : Summable fun q : MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t) =>
      m q * ∏ p, allFactors A B D p q.out :=
    hsum.congr fun q => congrArg (m q * ·) (localWeight_eq_prod A B D q.out)
  -- the stabiliser of a site value takes each group element to finitely many conjugates
  have hconj : ∀ (x : S) (y : Γ),
      (Set.range fun h : MulAction.stabilizer Γ x => (h : Γ) * y * (h : Γ)⁻¹).Finite := by
    intro x y
    obtain ⟨c, hc1, hcl, hc0, hcs⟩ : ∃ c : LinkSite Γ S s t, (∀ i, i ≠ l₀ → (∀ j, i ≠ l j) → c.link i = 1) ∧
        (∀ j, c.link (l j) = u j) ∧ c.link l₀ = y ∧ ∀ v, c.site v = x := by
      refine ⟨⟨Function.update (Function.extend l u 1) l₀ y, fun _ => x⟩, fun i hi hij => ?_, fun j => ?_, ?_,
        fun _ => rfl⟩
      · have hni : ¬∃ j, l j = i := fun ⟨j, hj⟩ => hij j hj.symm
        show Function.update (Function.extend l u 1) l₀ y i = 1
        rw [Function.update_of_ne hi, Function.extend_apply' _ _ _ hni, Pi.one_apply]
      · show Function.update (Function.extend l u 1) l₀ y (l j) = u j
        rw [Function.update_of_ne (hl₀ j), hl.extend_apply]
      · exact Function.update_self _ _ _
    have hconn' : ∀ v w, Relation.EqvGen (fun v w => ∃ i, i ≠ l₀ ∧ c.link i = 1 ∧ s i = v ∧ t i = w) v w :=
      fun v w => eqvGen_of_le (hconn v w) fun _ _ ⟨i, h1, h2, h3⟩ => ⟨i, h1, hc1 i h1 h2, h3⟩
    have hC : {g : Γ | (∀ v, g • c.site v = c.site v) ∧ ∀ i, i ≠ l₀ → g * c.link i = c.link i * g}.Finite := by
      refine (hu x).subset fun g hg => ⟨?_, fun j => ?_⟩
      · have e := hg.1 (s l₀)
        rwa [hcs] at e
      · have e := hg.2 (l j) (hl₀ j)
        rwa [hcl] at e
    refine (finite_conjugates_of_finite_total hinv hsee hm hsum' hconn' hC
      (Finset.prod_pos fun p _ => hpos p c).ne').subset ?_
    rintro _ ⟨h, rfl⟩
    refine ⟨h, fun v => ?_, ?_, ?_⟩
    · rw [hcs]
      exact MulAction.mem_stabilizer_iff.1 h.2
    · rintro (v | i | p) hp i' hi' hne
      · exact False.elim hp
      · have e1 : l₀ = i := hp
        have e2 : i' = i := hi'
        exact absurd (e2.trans e1.symm) hne
      · have hij : ∀ j, i' ≠ l j := by
          intro j hj
          rw [hj] at hi'
          exact hL p hp j hi'
        rw [hc1 i' hne hij, mul_one, one_mul]
    · exact congrArg (fun z => (h : Γ) * z * (h : Γ)⁻¹) hc0
  have hstab : ∀ x : S, Finite (MulAction.stabilizer Γ x) := by
    intro x
    obtain ⟨T, hT, hTH, hcov⟩ := finite_mod_centraliser (MulAction.stabilizer Γ x) u fun j => hconj x (u j)
    have hfin : ((MulAction.stabilizer Γ x : Subgroup Γ) : Set Γ).Finite := by
      refine (hT.biUnion fun a _ => (hu x).image fun b => a * b).subset fun h hh => ?_
      obtain ⟨a, ha, hcomm⟩ := hcov h hh
      have hah : a⁻¹ * h ∈ MulAction.stabilizer Γ x :=
        (MulAction.stabilizer Γ x).mul_mem ((MulAction.stabilizer Γ x).inv_mem (hTH ha)) hh
      exact Set.mem_biUnion ha
        ⟨a⁻¹ * h, ⟨MulAction.mem_stabilizer_iff.1 hah, hcomm⟩, mul_inv_cancel_left a h⟩
    exact hfin.to_subtype
  refine ⟨?_, hstab⟩
  -- one class of positive weight for each orbit of site values
  obtain ⟨cl, horb, hinj⟩ : ∃ cl : MulAction.orbitRel.Quotient Γ S →
      MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t),
      (∀ o, (cl o).out ∈ MulAction.orbit (V → Γ) (⟨fun _ => 1, fun _ => o.out⟩ : LinkSite Γ S s t)) ∧
        Function.Injective cl := by
    refine ⟨fun o => Quotient.mk (MulAction.orbitRel (V → Γ) (LinkSite Γ S s t)) ⟨fun _ => 1, fun _ => o.out⟩,
      fun _ => MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel (V → Γ) (LinkSite Γ S s t)) _),
      fun o o' h => ?_⟩
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h))
    have e : g (s l₀) • o'.out = o.out := congrFun (congrArg LinkSite.site hg) (s l₀)
    have h1 : Quotient.mk (MulAction.orbitRel Γ S) o.out = Quotient.mk (MulAction.orbitRel Γ S) o'.out :=
      Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨_, e⟩))
    exact (Quotient.out_eq o).symm.trans (h1.trans (Quotient.out_eq o'))
  have hmpos : ∀ o, 0 < m (cl o) := by
    intro o
    have e := MulAction.stabilizerEquivStabilizerOfOrbitRel (MulAction.orbitRel_apply.2 (horb o))
    have hmem : ∀ (g : MulAction.stabilizer (V → Γ) (⟨fun _ => 1, fun _ => o.out⟩ : LinkSite Γ S s t)) (v : V),
        (g : V → Γ) v ∈ MulAction.stabilizer Γ o.out := fun g v =>
      MulAction.mem_stabilizer_iff.2 (congrFun (congrArg LinkSite.site (MulAction.mem_stabilizer_iff.1 g.2)) v)
    have hf : Finite (MulAction.stabilizer (V → Γ) (⟨fun _ => 1, fun _ => o.out⟩ : LinkSite Γ S s t)) :=
      Finite.of_injective (fun g v => (⟨(g : V → Γ) v, hmem g v⟩ : MulAction.stabilizer Γ o.out))
        fun _ _ h => Subtype.ext (funext fun v => congrArg Subtype.val (congrFun h v))
    have hf' : Finite (MulAction.stabilizer (V → Γ) (cl o).out) := Finite.of_injective e e.injective
    have h0 : 0 < Nat.card (MulAction.stabilizer (V → Γ) (cl o).out) := Nat.card_pos
    have h1 : (0 : ℝ) < (Nat.card (MulAction.stabilizer (V → Γ) (cl o).out) : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 h0)
    exact h1.trans_le (hm (cl o))
  have hsupp : ∀ o, cl o ∈ Function.support fun q : MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t) =>
      m q * ∏ p, allFactors A B D p q.out := fun o =>
    (mul_pos (hmpos o) (Finset.prod_pos fun p _ => hpos p _)).ne'
  have hcount : Countable (Function.support fun q : MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t) =>
      m q * ∏ p, allFactors A B D p q.out) := hsum'.countable_support.to_subtype
  exact Function.Injective.countable (f := fun o => (⟨cl o, hsupp o⟩ : Function.support
    fun q : MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t) => m q * ∏ p, allFactors A B D p q.out))
    fun _ _ h => hinj (congrArg Subtype.val h)

/-- One positive summable function for all pairs of finite subgroups: let `K o` be finite subgroups of a countable
group, for `o` in a countable set. A power of `1/2` whose exponent is the largest label of an element of the double
coset `K o w K o'` is summable over all triples `(o, o', w)` and depends on `w` only through the double coset. -/
private theorem exists_biinvariant_weight_family {Γ O : Type*} [Group Γ] [Countable Γ] [Countable O]
    (K : O → Subgroup Γ) [∀ o, Finite (K o)] :
    ∃ φ : O → O → Γ → ℝ, (∀ o o' w, 0 < φ o o' w) ∧ (Summable fun z : O × O × Γ => φ z.1 z.2.1 z.2.2) ∧
      ∀ (o o' : O) (a : K o) (b : K o') (w : Γ), φ o o' ((a : Γ) * w * (b : Γ)) = φ o o' w := by
  obtain ⟨⟨J, hJ⟩⟩ := (inferInstance : Countable (O × O × Γ))
  have h0 : ∀ o o' w, (0 : ℝ) < (1 / 2 : ℝ) ^ (⨆ p : K o × K o', J (o, o', (p.1 : Γ) * w * (p.2 : Γ))) :=
    fun _ _ _ => pow_pos (by norm_num) _
  refine ⟨fun o o' w => (1 / 2 : ℝ) ^ (⨆ p : K o × K o', J (o, o', (p.1 : Γ) * w * (p.2 : Γ))), h0, ?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun z => (h0 z.1 z.2.1 z.2.2).le) (fun z => ?_)
      (summable_geometric_two.comp_injective hJ)
    obtain ⟨o, o', w⟩ := z
    show (1 / 2 : ℝ) ^ (⨆ p : K o × K o', J (o, o', (p.1 : Γ) * w * (p.2 : Γ))) ≤ (1 / 2 : ℝ) ^ J (o, o', w)
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    have h := le_ciSup (f := fun p : K o × K o' => J (o, o', (p.1 : Γ) * w * (p.2 : Γ)))
      (Set.finite_range _).bddAbove (1, 1)
    have e : ((1 : K o) : Γ) * w * ((1 : K o') : Γ) = w := by
      rw [Subgroup.coe_one, Subgroup.coe_one, one_mul, mul_one]
    exact (congrArg (fun x => J (o, o', x)) e).symm.le.trans h
  · intro o o' a b w
    have hp : ∀ p : K o × K o', J (o, o', (p.1 : Γ) * ((a : Γ) * w * (b : Γ)) * (p.2 : Γ)) =
        J (o, o', ((p.1 * a : K o) : Γ) * w * ((b * p.2 : K o') : Γ)) := by
      intro p
      have e : (p.1 : Γ) * ((a : Γ) * w * (b : Γ)) * (p.2 : Γ) =
          ((p.1 * a : K o) : Γ) * w * ((b * p.2 : K o') : Γ) := by
        simp only [Subgroup.coe_mul, mul_assoc]
      rw [e]
    have h : (⨆ p : K o × K o', J (o, o', (p.1 : Γ) * ((a : Γ) * w * (b : Γ)) * (p.2 : Γ))) =
        ⨆ p : K o × K o', J (o, o', (p.1 : Γ) * w * (p.2 : Γ)) :=
      Equiv.iSup_congr (Equiv.prodCongr (Equiv.mulRight a) (Equiv.mulLeft b)) fun p => (hp p).symm
    exact congrArg (fun n : ℕ => (1 / 2 : ℝ) ^ n) h

/-- **Finite stabilisers and countably many kinds of site values are enough.** Let a countable group `Γ` act on a set
`S` with countably many orbits and finite stabilisers. There are a positive function `A` of the site value and a
positive function `B` of a link and the values at its ends, both gauge invariant, such that on every finite graph and
for every choice of further factors with values between `0` and a bound, such as plaquette factors, the weights of the
gauge classes have a finite sum, each class counted once or with any number between `0` and `1`. -/
theorem exists_finite_total_of_finite_stabilisers {Γ S : Type*} [Group Γ] [Countable Γ] [MulAction Γ S]
    (hO : Countable (MulAction.orbitRel.Quotient Γ S)) (hS : ∀ x : S, Finite (MulAction.stabilizer Γ x)) :
    ∃ (A : S → ℝ) (B : S → Γ → S → ℝ), (∀ x, 0 < A x) ∧ (∀ x w y, 0 < B x w y) ∧ (∀ (g : Γ) x, A (g • x) = A x) ∧
      (∀ (g h : Γ) x w y, B (g • x) (g * w * h⁻¹) (h • y) = B x w y) ∧
      ∀ (ι V P : Type*) (_ : Fintype ι) (_ : Fintype V) (_ : Fintype P) (s t : ι → V) (D : P → LinkSite Γ S s t → ℝ)
        (m : MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t) → ℝ), (∀ p c, 0 ≤ D p c) →
          (∃ M, ∀ p c, D p c ≤ M) → (∀ q, 0 ≤ m q) → (∀ q, m q ≤ 1) →
            Summable fun q : MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t) =>
              m q * localWeight (fun _ => A) (fun _ => B) D q.out := by
  obtain ⟨⟨j, hj⟩⟩ := hO
  have hO' : Countable (MulAction.orbitRel.Quotient Γ S) := ⟨⟨j, hj⟩⟩
  have hK : ∀ o : MulAction.orbitRel.Quotient Γ S, Finite (MulAction.stabilizer Γ o.out) := fun o => hS o.out
  obtain ⟨φ, hφ0, hφs, hφK⟩ :=
    exists_biinvariant_weight_family fun o : MulAction.orbitRel.Quotient Γ S => MulAction.stabilizer Γ o.out
  -- the orbit of a site value, and an element that takes the chosen point of the orbit to it
  obtain ⟨cl, τ, hcl, hτ⟩ : ∃ (cl : S → MulAction.orbitRel.Quotient Γ S) (τ : S → Γ),
      (∀ (g : Γ) (x : S), cl (g • x) = cl x) ∧ ∀ x : S, τ x • (cl x).out = x := by
    have h : ∀ x : S, ∃ g : Γ, g • (Quotient.mk (MulAction.orbitRel Γ S) x).out = x := fun x =>
      MulAction.mem_orbit_iff.1 (MulAction.mem_orbit_symm.1
        (MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel Γ S) x)))
    choose τ hτ using h
    exact ⟨fun x => Quotient.mk (MulAction.orbitRel Γ S) x, τ,
      fun g x => Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit x g)), hτ⟩
  have hτ' : ∀ x, (τ x)⁻¹ • x = (cl x).out := fun x => inv_smul_eq_iff.2 (hτ x).symm
  have hst : ∀ (g : Γ) x, (τ (g • x))⁻¹ * g * τ x ∈ MulAction.stabilizer Γ (cl x).out := by
    intro g x
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hτ x, hτ' (g • x), hcl g x]
  refine ⟨fun x => (1 / 2 : ℝ) ^ j (cl x), fun x w y => φ (cl x) (cl y) ((τ x)⁻¹ * w * τ y),
    fun _ => pow_pos (by norm_num) _, fun _ _ _ => hφ0 _ _ _, fun g x => ?_, fun g h x w y => ?_, ?_⟩
  · show (1 / 2 : ℝ) ^ j (cl (g • x)) = (1 / 2 : ℝ) ^ j (cl x)
    rw [hcl g x]
  · show φ (cl (g • x)) (cl (h • y)) ((τ (g • x))⁻¹ * (g * w * h⁻¹) * τ (h • y)) =
      φ (cl x) (cl y) ((τ x)⁻¹ * w * τ y)
    have e : (τ (g • x))⁻¹ * (g * w * h⁻¹) * τ (h • y) =
        ((τ (g • x))⁻¹ * g * τ x) * ((τ x)⁻¹ * w * τ y) * ((τ (h • y))⁻¹ * h * τ y)⁻¹ := by
      group
    rw [hcl g x, hcl h y, e]
    exact hφK (cl x) (cl y) ⟨_, hst g x⟩ ⟨_, (MulAction.stabilizer Γ (cl y).out).inv_mem (hst h y)⟩ _
  · intro ι V P _ _ _ s t D m hD0 hDb hm0 hm1
    obtain ⟨M, hM⟩ := hDb
    have hV : Summable fun a : V → MulAction.orbitRel.Quotient Γ S => ∏ v, (1 / 2 : ℝ) ^ j (a v) :=
      summable_prod_links (φ := fun (_ : V) (o : MulAction.orbitRel.Quotient Γ S) => (1 / 2 : ℝ) ^ j o)
        (fun _ _ => (pow_pos (by norm_num) _).le) fun _ => summable_geometric_two.comp_injective hj
    have hE : Summable fun b : ι → MulAction.orbitRel.Quotient Γ S × MulAction.orbitRel.Quotient Γ S × Γ =>
        ∏ i, φ (b i).1 (b i).2.1 (b i).2.2 :=
      summable_prod_links
        (φ := fun (_ : ι) (z : MulAction.orbitRel.Quotient Γ S × MulAction.orbitRel.Quotient Γ S × Γ) =>
          φ z.1 z.2.1 z.2.2) (fun _ _ => (hφ0 _ _ _).le) fun _ => hφs
    have hV0 : ∀ a : V → MulAction.orbitRel.Quotient Γ S, 0 ≤ ∏ v, (1 / 2 : ℝ) ^ j (a v) := fun _ =>
      Finset.prod_nonneg fun _ _ => (pow_pos (by norm_num) _).le
    have hE0 : ∀ b : ι → MulAction.orbitRel.Quotient Γ S × MulAction.orbitRel.Quotient Γ S × Γ,
        0 ≤ ∏ i, φ (b i).1 (b i).2.1 (b i).2.2 := fun _ => Finset.prod_nonneg fun _ _ => (hφ0 _ _ _).le
    have hF := hV.mul_of_nonneg hE (fun a => hV0 a) fun b => hE0 b
    -- the orbits and the links read in the chosen points determine the gauge class
    have hinj : Function.Injective fun q : MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t) =>
        ((fun v => cl (q.out.site v), fun i => (cl (q.out.site (s i)), cl (q.out.site (t i)),
          (τ (q.out.site (s i)))⁻¹ * q.out.link i * τ (q.out.site (t i)))) :
          (V → MulAction.orbitRel.Quotient Γ S) ×
            (ι → MulAction.orbitRel.Quotient Γ S × MulAction.orbitRel.Quotient Γ S × Γ)) := by
      intro q q' h
      have hsite : ∀ v, cl (q.out.site v) = cl (q'.out.site v) := fun v => congrFun (congrArg Prod.fst h) v
      have hlink : ∀ i, (τ (q.out.site (s i)))⁻¹ * q.out.link i * τ (q.out.site (t i)) =
          (τ (q'.out.site (s i)))⁻¹ * q'.out.link i * τ (q'.out.site (t i)) := fun i =>
        congrArg (fun z : MulAction.orbitRel.Quotient Γ S × MulAction.orbitRel.Quotient Γ S × Γ => z.2.2)
          (congrFun (congrArg Prod.snd h) i)
      have hg : (fun v => τ (q'.out.site v) * (τ (q.out.site v))⁻¹) • q.out = q'.out := by
        refine LinkSite.ext (funext fun i => ?_) (funext fun v => ?_)
        · have e : τ (q'.out.site (s i)) * (τ (q.out.site (s i)))⁻¹ * q.out.link i *
              (τ (q'.out.site (t i)) * (τ (q.out.site (t i)))⁻¹)⁻¹ =
              τ (q'.out.site (s i)) * ((τ (q.out.site (s i)))⁻¹ * q.out.link i * τ (q.out.site (t i))) *
                (τ (q'.out.site (t i)))⁻¹ := by
            group
          have e' : τ (q'.out.site (s i)) * ((τ (q'.out.site (s i)))⁻¹ * q'.out.link i * τ (q'.out.site (t i))) *
              (τ (q'.out.site (t i)))⁻¹ = q'.out.link i := by
            group
          rw [hlink i, e'] at e
          exact e
        · show (τ (q'.out.site v) * (τ (q.out.site v))⁻¹) • q.out.site v = q'.out.site v
          rw [mul_smul, hτ', hsite v, hτ]
      have h1 : Quotient.mk (MulAction.orbitRel (V → Γ) (LinkSite Γ S s t)) q.out =
          Quotient.mk (MulAction.orbitRel (V → Γ) (LinkSite Γ S s t)) q'.out :=
        Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_symm.1 (MulAction.mem_orbit_iff.2 ⟨_, hg⟩)))
      exact (Quotient.out_eq q).symm.trans (h1.trans (Quotient.out_eq q'))
    have hG : Summable fun q : MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t) =>
        (∏ v, (1 / 2 : ℝ) ^ j (cl (q.out.site v))) * (∏ i, φ (cl (q.out.site (s i))) (cl (q.out.site (t i)))
          ((τ (q.out.site (s i)))⁻¹ * q.out.link i * τ (q.out.site (t i)))) * ∏ _p : P, M :=
      (hF.comp_injective hinj).mul_right _
    have h1 : ∀ q : MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t),
        0 ≤ (∏ v, (1 / 2 : ℝ) ^ j (cl (q.out.site v))) * (∏ i, φ (cl (q.out.site (s i))) (cl (q.out.site (t i)))
          ((τ (q.out.site (s i)))⁻¹ * q.out.link i * τ (q.out.site (t i)))) := fun q =>
      mul_nonneg (hV0 fun v => cl (q.out.site v)) (Finset.prod_nonneg fun _ _ => (hφ0 _ _ _).le)
    have h2 : ∀ q : MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t), 0 ≤ ∏ p, D p q.out := fun _ =>
      Finset.prod_nonneg fun p _ => hD0 p _
    have h3 : ∀ q : MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t), ∏ p, D p q.out ≤ ∏ _p : P, M := fun _ =>
      Finset.prod_le_prod₀ (fun p _ => hD0 p _) fun p _ => hM p _
    exact Summable.of_nonneg_of_le (fun q => mul_nonneg (hm0 q) (mul_nonneg (h1 q) (h2 q)))
      (fun q => (mul_le_of_le_one_left (mul_nonneg (h1 q) (h2 q)) (hm1 q)).trans
        (mul_le_mul_of_nonneg_left (h3 q) (h1 q))) hG

/-- **When the total is finite: exactly when no site value is fixed by infinitely many transformations.** Links lie in
a countable group `Γ`, site values in a set `S` on which `Γ` acts, on a finite graph. Given are finitely many positive,
bounded, gauge-invariant factors `D p`, such as Wilson's plaquette factors, where `D p` sees only the links in `L p`,
and a way of counting the gauge classes: each once, each with one over the number of transformations that fix a
configuration of it (the lattice version of dividing by the volume of the gauge group), or anything in between. The
graph has a link `l₀` and further links `l j`, never seen together with `l₀` by one factor, without which it is still
connected, and only finitely many elements that fix a given site value commute with the group elements `u j`. Then
there are positive gauge-invariant factors `A v` for the site values and `B i` for the links that make the total
finite if and only if `S` has countably many orbits and all stabilisers are finite. -/
theorem finite_total_iff_finite_stabilisers {Γ S ι V P κ : Type*} [Group Γ] [Countable Γ] [MulAction Γ S] [Fintype ι]
    [Fintype V] [Fintype P] [Finite κ] {s t : ι → V} {u : κ → Γ} {l₀ : ι} {l : κ → ι} (hl : Function.Injective l)
    (hl₀ : ∀ j, l j ≠ l₀)
    (hconn : ∀ v w, Relation.EqvGen (fun v w => ∃ i, i ≠ l₀ ∧ (∀ j, i ≠ l j) ∧ s i = v ∧ t i = w) v w)
    (hu : ∀ x : S, {g : Γ | g • x = x ∧ ∀ j, g * u j = u j * g}.Finite)
    {D : P → LinkSite Γ S s t → ℝ} {L : P → Set ι} (hD0 : ∀ p c, 0 < D p c) (hDb : ∃ M, ∀ p c, D p c ≤ M)
    (hD : ∀ p (g : V → Γ) (c : LinkSite Γ S s t), D p (g • c) = D p c)
    (hDL : ∀ p (c c' : LinkSite Γ S s t), c.site = c'.site → (∀ i ∈ L p, c.link i = c'.link i) → D p c = D p c')
    (hL : ∀ p, l₀ ∈ L p → ∀ j, l j ∉ L p)
    {m : MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t) → ℝ}
    (hm : ∀ q : MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t),
      (Nat.card (MulAction.stabilizer (V → Γ) q.out) : ℝ)⁻¹ ≤ m q) (hm1 : ∀ q, m q ≤ 1) :
    (∃ (A : V → S → ℝ) (B : ι → S → Γ → S → ℝ), (∀ v x, 0 < A v x) ∧ (∀ i x w y, 0 < B i x w y) ∧
      (∀ v (g : Γ) x, A v (g • x) = A v x) ∧
      (∀ i (g h : Γ) x w y, B i (g • x) (g * w * h⁻¹) (h • y) = B i x w y) ∧
      Summable fun q : MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t) => m q * localWeight A B D q.out) ↔
    Countable (MulAction.orbitRel.Quotient Γ S) ∧ ∀ x : S, Finite (MulAction.stabilizer Γ x) := by
  constructor
  · rintro ⟨A, B, hA0, hB0, hA, hB, hsum⟩
    exact finite_stabilisers_of_finite_total hl hl₀ hconn hu hA0 hB0 hD0 hA hB hD hDL hL hm hsum
  · rintro ⟨hO, hS⟩
    obtain ⟨A, B, hA0, hB0, hA, hB, h⟩ := exists_finite_total_of_finite_stabilisers hO hS
    exact ⟨fun _ => A, fun _ => B, fun _ => hA0, fun _ => hB0, fun _ => hA, fun _ => hB,
      h ι V P _ _ _ s t D m (fun p c => (hD0 p c).le) hDb
        (fun q => (inv_nonneg.2 (Nat.cast_nonneg _)).trans (hm q)) hm1⟩

/-- **Without a site field the total is finite only for a finite group.** In the setting of
`finite_total_iff_finite_stabilisers`, let the site field have a single value, that is, let there be none. A positive
gauge-invariant factor of one link is then a constant, and the total of the weights `∏ D p`, with the gauge classes
counted once, with one over the number of transformations that fix a configuration, or anything in between, is finite
if and only if `Γ` is finite. So an infinite group with elements `u j` that commute with only finitely many others
together cannot be the link group of a theory with a positive local weight and a finite total, even after dividing by
the volume of the gauge group. -/
theorem finite_total_links_iff {Γ S ι V P κ : Type*} [Group Γ] [MulAction Γ S] [Subsingleton S] [Nonempty S]
    [Fintype ι] [Fintype V] [Fintype P] [Finite κ] {s t : ι → V} {u : κ → Γ} {l₀ : ι} {l : κ → ι}
    (hl : Function.Injective l) (hl₀ : ∀ j, l j ≠ l₀)
    (hconn : ∀ v w, Relation.EqvGen (fun v w => ∃ i, i ≠ l₀ ∧ (∀ j, i ≠ l j) ∧ s i = v ∧ t i = w) v w)
    (hu : {g : Γ | ∀ j, g * u j = u j * g}.Finite) {D : P → LinkSite Γ S s t → ℝ} {L : P → Set ι}
    (hD0 : ∀ p c, 0 < D p c) (hD : ∀ p (g : V → Γ) (c : LinkSite Γ S s t), D p (g • c) = D p c)
    (hDL : ∀ p (c c' : LinkSite Γ S s t), c.site = c'.site → (∀ i ∈ L p, c.link i = c'.link i) → D p c = D p c')
    (hL : ∀ p, l₀ ∈ L p → ∀ j, l j ∉ L p)
    {m : MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t) → ℝ}
    (hm : ∀ q : MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t),
      (Nat.card (MulAction.stabilizer (V → Γ) q.out) : ℝ)⁻¹ ≤ m q) :
    (Summable fun q : MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t) => m q * ∏ p, D p q.out) ↔ Finite Γ := by
  constructor
  · intro hsum
    obtain ⟨x⟩ := (inferInstance : Nonempty S)
    have hsum' : Summable fun q : MulAction.orbitRel.Quotient (V → Γ) (LinkSite Γ S s t) =>
        m q * localWeight (fun _ _ => 1) (fun _ _ _ _ => 1) D q.out := by
      refine hsum.congr fun q => ?_
      simp only [localWeight, Finset.prod_const_one, one_mul]
    have h : Finite (MulAction.stabilizer Γ x) :=
      (finite_stabilisers_of_finite_total (A := fun _ _ => 1) (B := fun _ _ _ _ => 1) hl hl₀ hconn
        (fun _ => hu.subset fun _ hg => hg.2) (fun _ _ => one_pos) (fun _ _ _ _ => one_pos) hD0 (fun _ _ _ => rfl)
        (fun _ _ _ _ _ _ => rfl) hD hDL hL hm hsum').2 x
    exact Finite.of_injective
      (fun g : Γ => (⟨g, MulAction.mem_stabilizer_iff.2 (Subsingleton.elim _ _)⟩ : MulAction.stabilizer Γ x))
      fun _ _ h => congrArg Subtype.val h
  · intro hΓ
    have h : Finite (LinkSite Γ S s t) :=
      Finite.of_injective (fun c : LinkSite Γ S s t => (c.link, c.site)) fun _ _ h =>
        LinkSite.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    exact Summable.of_finite

/-- **Finitely many elements see every transformation that is not a multiple of `1`.** Let a group `Γ` act by matrices
over a field, through finitely many representations `ρ i` whose images span all matrices, such as the weak part and
the colour part of `S(U(2) × U(3))`, and let only finitely many elements of a set `H` act by a multiple of `1` in all
of them. Then there are finitely many elements `u j` of `Γ` such that only finitely many elements of `H` commute with
all of them. So the group elements that `finite_total_iff_finite_stabilisers` asks for exist, with `H` the elements
that fix a site value. -/
theorem exists_finite_joint_centraliser {K Γ a : Type*} [Field K] [Group Γ] [Finite a] {n : a → Type*}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] (ρ : ∀ i, Γ →* Matrix (n i) (n i) K)
    (hspan : ∀ i, Submodule.span K (Set.range (ρ i)) = ⊤) {H : Set Γ}
    (hH : {g ∈ H | ∀ i, ∃ z : K, ρ i g = z • (1 : Matrix (n i) (n i) K)}.Finite) :
    ∃ (k : ℕ) (u : Fin k → Γ), Function.Injective u ∧ {g ∈ H | ∀ j, g * u j = u j * g}.Finite := by
  have hT : ∀ i, ∃ T : Set Γ, T.Finite ∧ Submodule.span K (ρ i '' T) = ⊤ := by
    intro i
    obtain ⟨b, hb, hbs, hli⟩ := exists_linearIndependent K (Set.range (ρ i))
    have hbf : Finite b := hli.setFinite.to_subtype
    have hb' : ∀ X : b, ∃ g, ρ i g = X := fun X => hb X.2
    choose r hr using hb'
    refine ⟨Set.range r, Set.finite_range r, ?_⟩
    have e : ρ i '' Set.range r = b := by
      refine Set.Subset.antisymm ?_ fun X hX => ⟨r ⟨X, hX⟩, ⟨⟨X, hX⟩, rfl⟩, hr ⟨X, hX⟩⟩
      rintro _ ⟨_, ⟨X, rfl⟩, rfl⟩
      rw [hr X]
      exact X.2
    rw [e, hbs, hspan i]
  choose T hTf hTs using hT
  obtain ⟨k, u, hinj, hu⟩ := (Set.finite_iUnion hTf).fin_param
  refine ⟨k, u, hinj, hH.subset fun g hg => ⟨hg.1, fun i => scalar_of_commute_all fun M => ?_⟩⟩
  have hM : M ∈ Submodule.span K (ρ i '' T i) := by
    rw [hTs i]
    exact Submodule.mem_top
  induction hM using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨v, hv, rfl⟩ := hX
    have hv' : v ∈ Set.range u := by
      rw [hu]
      exact Set.mem_iUnion.2 ⟨i, hv⟩
    obtain ⟨j, rfl⟩ := hv'
    rw [← map_mul (ρ i), ← map_mul (ρ i), hg.2 j]
  | zero => rw [Matrix.mul_zero, Matrix.zero_mul]
  | add X Y _ _ hX hY => rw [Matrix.mul_add, Matrix.add_mul, hX, hY]
  | smul z X _ hX => rw [Matrix.mul_smul, Matrix.smul_mul, hX]

end FiniteTotal

/-! ### Exact averages and exact gauge invariance together, and what one fixed law can do

Four additions to the exact averages of whole-number links: weights that are local and exactly gauge invariant, all
links of a finite graph at once, complex densities on open sets, and a bound that every fixed law obeys. -/

section LocalExactAverages

open MeasureTheory

/-- Two tests with the same answer choose the same number. -/
private theorem ite_of_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (x y : ℝ) :
    (if p then x else y) = if q then x else y := by
  by_cases hq : q
  · rw [ite_eq_left hq, ite_eq_left (h.2 hq)]
  · rw [ite_eq_right hq, ite_eq_right fun hp => hq (h.1 hp)]

/-- **A law for one link with finite support, exact averages and exact invariance.** Let `Γ` be a dense subgroup of a
compact group `G`, for instance the elements with entries in a ring of whole numbers over fixed denominators when these
are dense, let `K` be a finite subgroup of `Γ`, and let `f j` be finitely many continuous functions on `G`. There is a
function `φ ≥ 0` on `Γ` with finite support and sum `1`, invariant under `K` on both sides, with `∑ φ u f j u = ∫ f j`
for all `j`. With site values in `Γ / K`, such a `φ` is the factor of one link in a local weight that is exactly gauge
invariant, as in `exists_local_ruler_weight`. -/
theorem exists_exact_biinvariant_weight {G J : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {Γ : Subgroup G} (hΓ : Dense (Γ : Set G)) (K : Subgroup Γ)
    [Finite K] [Finite J] {f : J → G → ℝ} (hf : ∀ j, Continuous (f j)) :
    ∃ φ : Γ → ℝ, (Function.support φ).Finite ∧ (∀ u, 0 ≤ φ u) ∧
      (∀ (c d : K) (u : Γ), φ ((c : Γ) * u * (d : Γ)) = φ u) ∧ HasSum φ 1 ∧
      ∀ j, HasSum (fun u : Γ => φ u * f j (u : G)) (∫ x, f j x ∂μ) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype J := Fintype.ofFinite J
  -- exact averages of all translated functions `x ↦ f j (a x b)` with `a` and `b` in `K`
  obtain ⟨e⟩ : Nonempty (J × K × K ≃ Fin (Fintype.card (J × K × K))) := ⟨Fintype.equivFin _⟩
  have hcont : ∀ i, Continuous fun x : G =>
      f (e.symm i).1 ((((e.symm i).2.1 : Γ) : G) * x * (((e.symm i).2.2 : Γ) : G)) := fun i =>
    (hf _).comp ((continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨n, d, w, -, hd, hw, hsum, havg⟩ := exists_exact_finite_average μ hΓ hcont fun i =>
    (hcont i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd' : ∀ i, ∃ u : Γ, (u : G) = d i := fun i => ⟨⟨d i, hd i⟩, rfl⟩
  choose v hv using hd'
  have havg' : ∀ (j : J) (a b : K),
      ∑ i, w i * f j (((a : Γ) * v i * (b : Γ) : Γ) : G) = ∫ x, f j x ∂μ := by
    intro j a b
    have h := havg (e (j, a, b))
    simp only [Equiv.symm_apply_apply] at h
    have hint : ∫ x, f j (((a : Γ) : G) * x * ((b : Γ) : G)) ∂μ = ∫ x, f j x ∂μ :=
      (integral_mul_left_eq_self (μ := μ) (fun x => f j (x * ((b : Γ) : G))) ((a : Γ) : G)).trans
        (integral_mul_right_eq_self (μ := μ) (f j) ((b : Γ) : G))
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h.trans hint)
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hv]
  -- average over `K` on both sides
  obtain ⟨φ, hφdef⟩ : ∃ φ : Γ → ℝ, ∀ u, φ u = ((Fintype.card K : ℝ) ^ 2)⁻¹ *
      ∑ a : K, ∑ b : K, ∑ i, if u = (a : Γ) * v i * (b : Γ) then w i else 0 := ⟨_, fun _ => rfl⟩
  have hc : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hconst : ∀ I : ℝ, ((Fintype.card K : ℝ) ^ 2)⁻¹ * ∑ _a : K, ∑ _b : K, I = I := by
    intro I
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul,
      ← mul_assoc (Fintype.card K : ℝ) (Fintype.card K : ℝ) I, ← pow_two, inv_mul_cancel_left₀ (pow_ne_zero 2 hc)]
  have hφ : ∀ F : Γ → ℝ, HasSum (fun u => φ u * F u) (((Fintype.card K : ℝ) ^ 2)⁻¹ *
      ∑ a : K, ∑ b : K, ∑ i, w i * F ((a : Γ) * v i * (b : Γ))) := by
    intro F
    have h1 : ∀ (a b : K) (i : Fin n), HasSum
        (fun u : Γ => (if u = (a : Γ) * v i * (b : Γ) then w i else 0) * F u) (w i * F ((a : Γ) * v i * (b : Γ))) := by
      intro a b i
      have h := hasSum_single (f := fun u : Γ => (if u = (a : Γ) * v i * (b : Γ) then w i else 0) * F u)
        ((a : Γ) * v i * (b : Γ)) fun u hu => by
          show (if u = (a : Γ) * v i * (b : Γ) then w i else 0) * F u = 0
          rw [ite_eq_right hu, zero_mul]
      have h' : (if (a : Γ) * v i * (b : Γ) = (a : Γ) * v i * (b : Γ) then w i else 0) *
          F ((a : Γ) * v i * (b : Γ)) = w i * F ((a : Γ) * v i * (b : Γ)) :=
        congrArg (· * F ((a : Γ) * v i * (b : Γ))) (ite_eq_left rfl)
      rw [← h']
      exact h
    have h2 := (hasSum_sum (s := (Finset.univ : Finset K)) fun a _ =>
      hasSum_sum (s := (Finset.univ : Finset K)) fun b _ =>
        hasSum_sum (s := (Finset.univ : Finset (Fin n))) fun i _ => h1 a b i).mul_left
          ((Fintype.card K : ℝ) ^ 2)⁻¹
    have h3 : (fun u => φ u * F u) = fun u => ((Fintype.card K : ℝ) ^ 2)⁻¹ *
        ∑ a : K, ∑ b : K, ∑ i, (if u = (a : Γ) * v i * (b : Γ) then w i else 0) * F u := by
      funext u
      rw [hφdef, mul_assoc]
      simp only [Finset.sum_mul]
    rw [h3]
    exact h2
  refine ⟨φ, ?_, fun u => ?_, fun c d u => ?_, ?_, fun j => ?_⟩
  · refine (Set.finite_range fun t : K × K × Fin n => (t.1 : Γ) * v t.2.2 * (t.2.1 : Γ)).subset fun u hu => ?_
    by_contra hnot
    have hne : φ u ≠ 0 := hu
    have hz : ∀ (a b : K) (i : Fin n), (if u = (a : Γ) * v i * (b : Γ) then w i else 0) = 0 := fun a b i =>
      ite_eq_right fun h => hnot ⟨(a, b, i), h.symm⟩
    refine hne ?_
    rw [hφdef]
    simp only [hz, Finset.sum_const_zero, mul_zero]
  · rw [hφdef]
    refine mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun i _ => ?_)
    split_ifs
    · exact (hw i).le
    · exact le_rfl
  · rw [hφdef, hφdef]
    refine congrArg _ ?_
    calc ∑ a : K, ∑ b : K, ∑ i, (if (c : Γ) * u * (d : Γ) = (a : Γ) * v i * (b : Γ) then w i else 0)
        = ∑ a : K, ∑ b : K, ∑ i,
            (if u = ((c⁻¹ * a : K) : Γ) * v i * ((b * d⁻¹ : K) : Γ) then w i else 0) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
            ite_of_iff ?_ _ _
          rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv]
          constructor
          · intro h
            calc u = (c : Γ)⁻¹ * ((c : Γ) * u * (d : Γ)) * (d : Γ)⁻¹ := by group
              _ = (c : Γ)⁻¹ * (a : Γ) * v i * ((b : Γ) * (d : Γ)⁻¹) := by rw [h]; group
          · intro h
            rw [h]
            group
      _ = ∑ a : K, ∑ b : K, ∑ i, (if u = (a : Γ) * v i * ((b * d⁻¹ : K) : Γ) then w i else 0) :=
          Fintype.sum_equiv (Equiv.mulLeft c⁻¹) _ _ fun _ => rfl
      _ = ∑ a : K, ∑ b : K, ∑ i, (if u = (a : Γ) * v i * (b : Γ) then w i else 0) :=
          Finset.sum_congr rfl fun a _ => Fintype.sum_equiv (Equiv.mulRight d⁻¹) _ _ fun _ => rfl
  · have h := hφ fun _ => 1
    simpa only [mul_one, hsum, hconst] using h
  · have h := hφ fun u => f j (u : G)
    simpa only [havg', hconst] using h

/-- **The same for all links of a finite graph at once.** If a law `φ` for one link, with finite support, has the
averages of the measure `μ` for the functions `f j`, then the product law has the averages of the product measure for
every product of these functions over the links, and so, by linearity, for every polynomial in the entries of the links
of bounded degree in each link: a polynomial plaquette weight times a polynomial in the links, for example. -/
theorem exact_weight_links {G J ι : Type*} [Group G] [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    [Fintype ι] {Γ : Subgroup G} {φ : Γ → ℝ} (hfin : (Function.support φ).Finite) {f : J → G → ℝ}
    (h : ∀ j, HasSum (fun u : Γ => φ u * f j (u : G)) (∫ x, f j x ∂μ)) (s : ι → J) :
    HasSum (fun U : ι → Γ => (∏ l, φ (U l)) * ∏ l, f (s l) (U l : G))
      (∫ U, ∏ l, f (s l) (U l) ∂(Measure.pi fun _ : ι => μ)) := by
  classical
  have hzero : ∀ u ∉ hfin.toFinset, φ u = 0 := by
    intro u hu
    by_contra hne
    exact hu (hfin.mem_toFinset.mpr hne)
  have h1 : ∀ l, ∫ x, f (s l) x ∂μ = ∑ u ∈ hfin.toFinset, φ u * f (s l) (u : G) := fun l =>
    (h (s l)).unique (hasSum_sum_of_ne_finset_zero fun u hu => by rw [hzero u hu, zero_mul])
  have h2 : ∫ U, ∏ l, f (s l) (U l) ∂(Measure.pi fun _ : ι => μ) =
      ∑ U ∈ Fintype.piFinset fun _ : ι => hfin.toFinset, (∏ l, φ (U l)) * ∏ l, f (s l) (U l : G) := by
    rw [integral_fintype_prod_eq_prod fun l => f (s l), Finset.prod_congr rfl fun l _ => h1 l, Finset.prod_univ_sum]
    exact Finset.sum_congr rfl fun U _ => Finset.prod_mul_distrib
  rw [h2]
  refine hasSum_sum_of_ne_finset_zero fun U hU => ?_
  rw [Fintype.mem_piFinset, not_forall] at hU
  obtain ⟨l, hl⟩ := hU
  rw [Finset.prod_eq_zero (Finset.mem_univ l) (hzero _ hl), zero_mul]

/-- **A fixed law freezes.** Let `p ≥ 0` be a law of total at most `1` on any set of configurations, `S ≥ 0` an energy
and `x₀` a configuration with `S x₀ = 0` and `p x₀ > 0`. For an increasing sequence `b` of coupling parameters, the
steps of `b` times the mean energies add up to at most `log (1 / p x₀)`. For `b k = 2 ^ k` the `k`-th term is
`2 ^ k ⟨S⟩` at `2 ^ (k + 1)`; for a smooth law on a compact group it tends to a quarter of the number of directions in
which `S` grows (textbook). So a law on whole-number links that is not adjusted follows such a theory for finitely many
doublings of the parameter only. -/
theorem fixed_law_sum_mean_le {X : Type*} {p S : X → ℝ} (hp : Summable p) (hp0 : ∀ x, 0 ≤ p x)
    (hp1 : ∑' x, p x ≤ 1) (hS : ∀ x, 0 ≤ S x) {x₀ : X} (hx : 0 < p x₀) (hSx : S x₀ = 0) {b : ℕ → ℝ}
    (hb : Monotone b) (hb0 : 0 ≤ b 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, (b (k + 1) - b k) * ((∑' x, p x * Real.exp (-(b (k + 1) * S x)) * S x) /
      ∑' x, p x * Real.exp (-(b (k + 1) * S x))) ≤ Real.log (1 / p x₀) := by
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → ℝ, ∀ β, Z β = ∑' x, p x * Real.exp (-(β * S x)) := ⟨_, fun _ => rfl⟩
  have hle : ∀ β, 0 ≤ β → ∀ x, p x * Real.exp (-(β * S x)) ≤ p x := fun β hβ x =>
    mul_le_of_le_one_right (hp0 x) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ (hS x))))
  have hnn : ∀ β x, 0 ≤ p x * Real.exp (-(β * S x)) := fun β x => mul_nonneg (hp0 x) (Real.exp_pos _).le
  have hsum : ∀ β, 0 ≤ β → Summable fun x => p x * Real.exp (-(β * S x)) := fun β hβ =>
    Summable.of_nonneg_of_le (hnn β) (hle β hβ) hp
  have hlow : ∀ β, 0 ≤ β → p x₀ ≤ Z β := by
    intro β hβ
    have h := (hsum β hβ).le_tsum x₀ fun x _ => hnn β x
    rw [hSx, mul_zero, neg_zero, Real.exp_zero, mul_one] at h
    rw [hZ β]
    exact h
  have hpos : ∀ β, 0 ≤ β → 0 < Z β := fun β hβ => hx.trans_le (hlow β hβ)
  have hZ1 : ∀ β, 0 ≤ β → Z β ≤ 1 := by
    intro β hβ
    rw [hZ β]
    exact ((hsum β hβ).tsum_le_tsum (hle β hβ) hp).trans hp1
  -- one step
  have hstep : ∀ a β, 0 ≤ a → a ≤ β →
      (β - a) * ((∑' x, p x * Real.exp (-(β * S x)) * S x) / ∑' x, p x * Real.exp (-(β * S x))) ≤
        Real.log (Z a) - Real.log (Z β) := by
    intro a β ha hab
    rcases hab.eq_or_lt with rfl | hlt
    · rw [sub_self, sub_self, zero_mul]
    have hβ : 0 < β := ha.trans_lt hlt
    have hM : Summable fun x => p x * Real.exp (-(β * S x)) * S x := by
      refine Summable.of_nonneg_of_le (fun x => mul_nonneg (hnn β x) (hS x)) (fun x => ?_) (hp.mul_left β⁻¹)
      have h1 : S x * Real.exp (-(β * S x)) ≤ β⁻¹ := by
        have h2 := Real.add_one_le_exp (β * S x)
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), inv_mul_eq_div, le_div_iff₀ hβ]
        nlinarith
      calc p x * Real.exp (-(β * S x)) * S x = p x * (S x * Real.exp (-(β * S x))) := by ring
        _ ≤ p x * β⁻¹ := mul_le_mul_of_nonneg_left h1 (hp0 x)
        _ = β⁻¹ * p x := mul_comm _ _
    obtain ⟨m, hm⟩ : ∃ m, m = (∑' x, p x * Real.exp (-(β * S x)) * S x) / Z β := ⟨_, rfl⟩
    rw [← hZ β, ← hm]
    have h1 := (hsum β hβ.le).hasSum
    have h2 := hM.hasSum
    rw [← hZ β] at h1
    have h3 := (h1.add ((h2.sub (h1.mul_left m)).mul_left (β - a))).mul_left (Real.exp ((β - a) * m))
    have h4 := (hsum a ha).hasSum
    rw [← hZ a] at h4
    have hzero : (∑' x, p x * Real.exp (-(β * S x)) * S x) - m * Z β = 0 := by
      rw [hm, div_mul_cancel₀ _ (hpos β hβ.le).ne', sub_self]
    have hpt : ∀ x, Real.exp ((β - a) * m) * (p x * Real.exp (-(β * S x)) +
        (β - a) * (p x * Real.exp (-(β * S x)) * S x - m * (p x * Real.exp (-(β * S x))))) ≤
        p x * Real.exp (-(a * S x)) := by
      intro x
      have e : Real.exp (-(a * S x)) =
          Real.exp (-(β * S x)) * Real.exp ((β - a) * m) * Real.exp ((β - a) * (S x - m)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have h5 := Real.add_one_le_exp ((β - a) * (S x - m))
      have h6 : 0 ≤ p x * Real.exp (-(β * S x)) * Real.exp ((β - a) * m) :=
        mul_nonneg (hnn β x) (Real.exp_pos _).le
      calc Real.exp ((β - a) * m) * (p x * Real.exp (-(β * S x)) +
            (β - a) * (p x * Real.exp (-(β * S x)) * S x - m * (p x * Real.exp (-(β * S x)))))
          = p x * Real.exp (-(β * S x)) * Real.exp ((β - a) * m) * ((β - a) * (S x - m) + 1) := by ring
        _ ≤ p x * Real.exp (-(β * S x)) * Real.exp ((β - a) * m) * Real.exp ((β - a) * (S x - m)) :=
            mul_le_mul_of_nonneg_left h5 h6
        _ = p x * Real.exp (-(a * S x)) := by rw [e]; ring
    have key : Real.exp ((β - a) * m) * Z β ≤ Z a := by
      have h := hasSum_le hpt h3 h4
      rwa [hzero, mul_zero, add_zero] at h
    have h := Real.log_le_log (mul_pos (Real.exp_pos _) (hpos β hβ.le)) key
    rw [Real.log_mul (Real.exp_pos _).ne' (hpos β hβ.le).ne', Real.log_exp] at h
    linarith
  have hbn : ∀ k, 0 ≤ b k := fun k => hb0.trans (hb (Nat.zero_le k))
  calc ∑ k ∈ Finset.range n, (b (k + 1) - b k) * ((∑' x, p x * Real.exp (-(b (k + 1) * S x)) * S x) /
        ∑' x, p x * Real.exp (-(b (k + 1) * S x)))
      ≤ ∑ k ∈ Finset.range n, (Real.log (Z (b k)) - Real.log (Z (b (k + 1)))) :=
        Finset.sum_le_sum fun k _ => hstep _ _ (hbn k) (hb (Nat.le_succ k))
    _ = Real.log (Z (b 0)) - Real.log (Z (b n)) := Finset.sum_range_sub' (fun k => Real.log (Z (b k))) n
    _ ≤ 0 - Real.log (p x₀) :=
        sub_le_sub (Real.log_nonpos (hpos _ (hbn 0)).le (hZ1 _ (hbn 0))) (Real.log_le_log hx (hlow _ (hbn n)))
    _ = Real.log (1 / p x₀) := by rw [one_div, Real.log_inv, zero_sub]

/-- **Integrals over an open set are exact finite sums over any dense set, also for complex densities.** Let `A` be open
and not empty, `D` dense, `μ` a finite measure that charges every nonempty open set, and `F j` finitely many complex
functions, continuous and integrable on `A`. Then at most `2 k + 1` points of `D` in `A`, with positive weights of sum
`μ A`, give all `k` integrals over `A` exactly. With `F 0 = ρ` and `F (j + 1) = f j * ρ` this reproduces the averages
`∫ f ρ / ∫ ρ` for a complex density `ρ`, for instance one that is defined only for links with small plaquettes, as in
constructions of chiral lattice theories. Whole-number links are then no further obstacle for a finite list of
averages. -/
theorem exists_exact_integrals_on_open {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {D A : Set X} (hD : Dense D) (hA : IsOpen A)
    (hne : A.Nonempty) {k : ℕ} {F : Fin k → X → ℂ} (hF : ∀ j, ContinuousOn (F j) A)
    (hi : ∀ j, IntegrableOn (F j) A μ) :
    ∃ (n : ℕ) (d : Fin n → X) (w : Fin n → ℝ), n ≤ 2 * k + 1 ∧ (∀ i, d i ∈ D ∧ d i ∈ A) ∧ (∀ i, 0 < w i) ∧
      ∑ i, w i = μ.real A ∧ ∀ j, ∑ i, (w i : ℂ) * F j (d i) = ∫ x in A, F j x ∂μ := by
  have hAm : MeasurableSet A := hA.measurableSet
  have h0 : μ A ≠ 0 := hA.measure_ne_zero μ hne
  have htop : μ A ≠ ⊤ := measure_ne_top μ A
  have hr : 0 < μ.real A := ENNReal.toReal_pos h0 htop
  have hinv : ((μ A)⁻¹).toReal = (μ.real A)⁻¹ := ENNReal.toReal_inv _
  have hcomap : ∀ U : Set A, μ.comap (Subtype.val : A → X) U = μ (Subtype.val '' U) := fun U =>
    (MeasurableEmbedding.subtype_coe hAm).comap_apply μ U
  -- the normalised restriction of `μ` to `A`
  obtain ⟨ν, hν⟩ : ∃ ν : Measure A, ν = (μ A)⁻¹ • μ.comap (Subtype.val : A → X) := ⟨_, rfl⟩
  have hprob : IsProbabilityMeasure ν := ⟨by
    rw [hν, Measure.smul_apply, hcomap, Set.image_univ, Subtype.range_coe, smul_eq_mul,
      ENNReal.inv_mul_cancel h0 htop]⟩
  have hopen : ν.IsOpenPosMeasure := ⟨fun U hU hUne => by
    rw [hν, Measure.smul_apply, hcomap, smul_eq_mul]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr htop)
      ((hA.isOpenMap_subtype_val U hU).measure_ne_zero μ (hUne.image _))⟩
  have hFc : Continuous fun (x : A) (j : Fin k) => F j x :=
    continuous_pi fun j => continuousOn_iff_continuous_domRestrict.mp (hF j)
  have hFe : ∀ j, Integrable (fun x : A => F j x) ν := by
    intro j
    rw [hν]
    exact ((integrableOn_iff_comap_subtypeVal hAm).mp (hi j)).smul_measure (ENNReal.inv_ne_top.mpr h0)
  obtain ⟨n, d, w, hn, hd, hw, hsum, hcomb⟩ := exists_weights_of_mem_convexHull_image
    (integral_mem_convexHull_image_of_dense ν (hD.preimage hA.isOpenMap_subtype_val) hFc (Integrable.of_eval hFe))
  have hfr : Module.finrank ℝ (Fin k → ℂ) = 2 * k := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Complex.finrank_real_complex,
      smul_eq_mul, mul_comm]
  rw [hfr] at hn
  refine ⟨n, fun i => (d i : X), fun i => μ.real A * w i, hn, fun i => ⟨hd i, (d i).2⟩,
    fun i => mul_pos hr (hw i), ?_, fun j => ?_⟩
  · rw [← Finset.mul_sum, hsum, mul_one]
  · have h1 : ∑ i, (w i : ℂ) * F j (d i) = ∫ x, F j (x : X) ∂ν := by
      calc ∑ i, (w i : ℂ) * F j (d i) = (∑ i, w i • fun j' => F j' (d i : X)) j := by
            simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul]
        _ = (∫ x, (fun j' => F j' (x : X)) ∂ν) j := congrFun hcomb j
        _ = ∫ x, F j (x : X) ∂ν := eval_integral hFe j
    have h2 : ∫ x, F j (x : X) ∂ν = ((μ.real A)⁻¹ : ℝ) • ∫ x in A, F j x ∂μ := by
      rw [hν, integral_smul_measure, integral_subtype_comap hAm (F j), hinv]
    calc ∑ i, ((μ.real A * w i : ℝ) : ℂ) * F j (d i) = (μ.real A : ℂ) * ∑ i, (w i : ℂ) * F j (d i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.ofReal_mul, mul_assoc]
      _ = ∫ x in A, F j x ∂μ := by
          rw [h1, h2, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one,
            one_mul]

end LocalExactAverages

/-! ### Left minus right as a determinant, and light beside a strong force -/

section LightBesideColour

open scoped Matrix

/-- **The trace of a link on one family.** For a matrix `g` on `Kⁿ` this is `(det (1 + g) + det (1 − g))/2`, the trace
of `g` on the sum `Λ⁰ + Λ² + Λ⁴ + ⋯` of the even antisymmetric powers of `Kⁿ`: `det (1 + t g)` is the sum of the traces
on the `Λᵏ` times `tᵏ` (textbook; `familyTrace_diagonal` proves it for diagonal matrices). For `n = 5` and `g` in
`S(U(3) × U(2))` it is the trace on one Standard Model family with a right-handed neutrino, the `1` of `Λ⁰`
(`wedge_content`). -/
noncomputable def familyTrace {n K : Type*} [Fintype n] [DecidableEq n] [Field K] (g : Matrix n n K) : K :=
  ((1 + g).det + (1 - g).det) / 2

/-- **The trace on one family in terms of eigenvalues.** For the diagonal matrix with entries `z i` the family's trace
is the sum of the products `∏_{i ∈ S} z i` over the sets `S` of even size, the trace on `Λ⁰ + Λ² + Λ⁴ + ⋯`. -/
theorem familyTrace_diagonal {n K : Type*} [Fintype n] [DecidableEq n] [Field K] (h2 : (2 : K) ≠ 0) (z : n → K) :
    familyTrace (Matrix.diagonal z) =
      ∑ S ∈ (Finset.univ : Finset n).powerset.filter (fun S => Even S.card), ∏ i ∈ S, z i := by
  have hp : (1 + Matrix.diagonal z).det = ∑ S ∈ (Finset.univ : Finset n).powerset, ∏ i ∈ S, z i := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.det_diagonal]
    exact Finset.prod_one_add _
  have hm : (1 - Matrix.diagonal z).det =
      ∑ S ∈ (Finset.univ : Finset n).powerset, (-1 : K) ^ S.card * ∏ i ∈ S, z i := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.det_diagonal]
    calc ∏ i, (1 - z i) = ∏ i, (1 + -z i) := Finset.prod_congr rfl fun i _ => sub_eq_add_neg _ _
      _ = ∑ S ∈ (Finset.univ : Finset n).powerset, ∏ i ∈ S, -z i := Finset.prod_one_add _
      _ = ∑ S ∈ (Finset.univ : Finset n).powerset, (-1 : K) ^ S.card * ∏ i ∈ S, z i :=
        Finset.sum_congr rfl fun S _ => Finset.prod_neg z
  rw [familyTrace, hp, hm, ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rcases Nat.even_or_odd S.card with he | ho
  · rw [ite_eq_left he, he.neg_one_pow, one_mul, ← two_mul, mul_div_cancel_left₀ _ h2]
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 ho), ho.neg_one_pow, neg_one_mul, add_neg_cancel, zero_div]

/-- **Left minus right is a determinant.** Let `g` have determinant one. If the number `n` of directions is odd, the
trace of `g` on one family minus the trace of `g⁻¹`, which is the trace of `g` on the dual family (the antiparticles),
equals `det (1 − g)`. If `n` is even the two traces agree, and the even powers cannot tell left from right. The identity
is the textbook one for the difference of the two half-spinor characters. It also shows why the family has no anomaly of
low degree: along `g = exp (t h)` with `tr h = 0` the determinant vanishes to order `n` at `t = 0`, and an anomaly in
four dimensions has degree three (textbook; `spinor_family_anomaly` proves it by sums). So for these contents "left
differs from right" asks for an odd `n`, "no anomaly in four dimensions" asks for `n > 3`, and five is the first number
that does both. -/
theorem familyTrace_sub_inv {n K : Type*} [Fintype n] [DecidableEq n] [Field K] (h2 : (2 : K) ≠ 0)
    {g : Matrix n n K} (hg : g.det = 1) :
    (Odd (Fintype.card n) → familyTrace g - familyTrace g⁻¹ = (1 - g).det) ∧
      (Even (Fintype.card n) → familyTrace g = familyTrace g⁻¹) := by
  have hgi : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g (by rw [hg]; exact isUnit_one)
  have hp : (1 + g⁻¹).det = (1 + g).det := by
    calc (1 + g⁻¹).det = (g * (1 + g⁻¹)).det := by rw [Matrix.det_mul, hg, one_mul]
      _ = (1 + g).det := by rw [mul_add, mul_one, hgi, add_comm]
  have hm : (1 - g⁻¹).det = (-1) ^ Fintype.card n * (1 - g).det := by
    calc (1 - g⁻¹).det = (g * (1 - g⁻¹)).det := by rw [Matrix.det_mul, hg, one_mul]
      _ = (-(1 - g)).det := by rw [mul_sub, mul_one, hgi, neg_sub]
      _ = (-1) ^ Fintype.card n * (1 - g).det := Matrix.det_neg _
  constructor
  · intro hn
    rw [familyTrace, familyTrace, hp, hm, hn.neg_one_pow, ← sub_div, div_eq_iff h2]
    ring
  · intro hn
    rw [familyTrace, familyTrace, hp, hm, hn.neg_one_pow, one_mul]

/-- **A link treats left and right alike exactly when it leaves a direction alone.** For an odd number of directions
and determinant one, the traces of `g` on one family and on its dual agree exactly when `g v = v` for some `v ≠ 0`. -/
theorem family_symmetric_iff {n K : Type*} [Fintype n] [DecidableEq n] [Field K] (h2 : (2 : K) ≠ 0)
    (hn : Odd (Fintype.card n)) {g : Matrix n n K} (hg : g.det = 1) :
    familyTrace g = familyTrace g⁻¹ ↔ ∃ v : n → K, v ≠ 0 ∧ g *ᵥ v = v := by
  have h1 : familyTrace g = familyTrace g⁻¹ ↔ (1 - g).det = 0 := by
    rw [← (familyTrace_sub_inv h2 hg).1 hn, sub_eq_zero]
  rw [h1, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  exact eq_comm

/-- **The same for unitary links.** For `g ∈ SU(n)`, `n` odd, the trace on the dual family is the complex conjugate of
the trace on the family. So left minus right at `g` is `det (1 − g)`, and it vanishes exactly when `g` fixes a nonzero
vector. A representation of a compact group is determined by its trace (textbook); so a compact subgroup of `SU(n)` sees
one family as equivalent to its dual exactly when each of its elements fixes a nonzero vector of `ℂⁿ`. The
transformations that fix the value of a Higgs field in `ℂ⁵`, for example a weak doublet, form such a subgroup. -/
theorem family_chirality {n : Type*} [Fintype n] [DecidableEq n] (hn : Odd (Fintype.card n)) {g : Matrix n n ℂ}
    (hg : g ∈ Matrix.specialUnitaryGroup n ℂ) :
    familyTrace g - star (familyTrace g) = (1 - g).det ∧
      (familyTrace g = star (familyTrace g) ↔ ∃ v : n → ℂ, v ≠ 0 ∧ g *ᵥ v = v) := by
  obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hg
  have hinv : star (familyTrace g) = familyTrace g⁻¹ := by
    have h1 : g⁻¹ = gᴴ := Matrix.inv_eq_right_inv (Matrix.mem_unitaryGroup_iff.mp hu)
    rw [h1, familyTrace, familyTrace, star_div₀, star_add, ← Matrix.det_conjTranspose, ← Matrix.det_conjTranspose,
      Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, star_ofNat]
  rw [hinv]
  exact ⟨(familyTrace_sub_inv two_ne_zero hd).1 hn, family_symmetric_iff two_ne_zero hn hd⟩

/-- **A strong force together with a circle.** There are `p + q` directions. A matrix `A` of the strong force acts on
the first `p`; an element `s` of the circle acts by `s^a` on all of these and by `s^(b j)` on the others. The whole
numbers `a` and `b j` are the charges of the directions. Every circle in `SU(p + q)` that commutes with `SU(p)`,
`p ≥ 2`, has this shape in a suitable basis of the last `q` directions (textbook). -/
noncomputable def strongLight {p q : ℕ} (a : ℤ) (b : Fin q → ℤ) (s : ℂ) (A : Matrix (Fin p) (Fin p) ℂ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  Matrix.fromBlocks (s ^ a • A) 0 0 (Matrix.diagonal fun j => s ^ b j)

private theorem prod_zpow_sum {ι : Type*} {s : ℂ} (hs : s ≠ 0) (T : Finset ι) (b : ι → ℤ) :
    ∏ j ∈ T, s ^ b j = s ^ ∑ j ∈ T, b j := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, zpow_zero]
  | insert j T hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, zpow_add₀ hs, ih]

private theorem zpow_mul_star {s : ℂ} (hs : ‖s‖ = 1) (m : ℤ) : s ^ m * star (s ^ m) = 1 := by
  have h : s ^ m * star (s ^ m) = ((‖s ^ m‖ : ℝ) : ℂ) ^ 2 := Complex.mul_conj' (s ^ m)
  rw [h, norm_zpow, hs, one_zpow, Complex.ofReal_one, one_pow]

private theorem diagonal_zpow_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℂ} (hs : ‖s‖ = 1) (b : ι → ℤ) :
    (Matrix.diagonal fun j => s ^ b j) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext fun j => zpow_mul_star hs (b j))

private theorem strongLight_mem {p q : ℕ} {a : ℤ} {b : Fin q → ℤ} (h0 : (p : ℤ) * a + ∑ j, b j = 0) {s : ℂ}
    (hs : ‖s‖ = 1) {A : Matrix (Fin p) (Fin p) ℂ} (hA : A ∈ Matrix.specialUnitaryGroup (Fin p) ℂ) :
    strongLight a b s A ∈ Matrix.specialUnitaryGroup (Fin p ⊕ Fin q) ℂ := by
  obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hA
  have hs0 : s ≠ 0 := norm_ne_zero_iff.mp (by rw [hs]; exact one_ne_zero)
  have hX : s ^ a • A ∈ Matrix.unitaryGroup (Fin p) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff] at hu ⊢
    rw [Matrix.star_eq_conjTranspose] at hu ⊢
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, zpow_mul_star hs, one_smul, hu]
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨fromBlocks_mem_unitaryGroup.mpr ⟨hX, diagonal_zpow_mem hs b⟩, ?_⟩
  rw [strongLight, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, hd, mul_one, Fintype.card_fin, Matrix.det_diagonal,
    prod_zpow_sum hs0, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hs0, mul_comm a, h0, zpow_zero]

private theorem det_one_sub_strongLight {p q : ℕ} (a : ℤ) (b : Fin q → ℤ) (s : ℂ) (A : Matrix (Fin p) (Fin p) ℂ) :
    (1 - strongLight a b s A).det = (1 - s ^ a • A).det * ∏ j, (1 - s ^ b j) := by
  have h1 : (1 : Matrix (Fin q) (Fin q) ℂ) - Matrix.diagonal (fun j => s ^ b j) =
      Matrix.diagonal fun j => 1 - s ^ b j := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
  have h2 : 1 - strongLight a b s A =
      Matrix.fromBlocks (1 - s ^ a • A) 0 0 (1 - Matrix.diagonal fun j => s ^ b j) := by
    rw [strongLight, ← Matrix.fromBlocks_one, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    simp only [neg_zero, add_zero, sub_eq_add_neg]
  rw [h2, Matrix.det_fromBlocks_zero₂₁, h1, Matrix.det_diagonal]

private theorem zpow_ne_one_of_natAbs_lt {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M) {m : ℤ} (h0 : m ≠ 0)
    (hm : m.natAbs < M) : ζ ^ m ≠ 1 := by
  intro h
  obtain ⟨c, hc⟩ := (hζ.zpow_eq_one_iff_dvd m).mp h
  have hc0 : c ≠ 0 := fun h' => h0 (by rw [hc, h', mul_zero])
  have h1 : M ≤ m.natAbs := by
    calc M = M * 1 := (mul_one M).symm
      _ ≤ M * c.natAbs := Nat.mul_le_mul_left M (Int.natAbs_pos.mpr hc0)
      _ = m.natAbs := by rw [hc, Int.natAbs_mul, Int.natAbs_natCast]
  exact absurd hm (not_lt.mpr h1)

/-- If none of the other directions is neutral, some element of the strong force times the circle moves every vector. -/
private theorem exists_strongLight_det_ne_zero {p q : ℕ} (hp : 2 ≤ p) (a : ℤ) {b : Fin q → ℤ} (hb : ∀ j, b j ≠ 0) :
    ∃ s : ℂ, ‖s‖ = 1 ∧ ∃ A ∈ Matrix.specialUnitaryGroup (Fin p) ℂ, (1 - strongLight a b s A).det ≠ 0 := by
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, 0 < a + k ∧ a < k :=
    ⟨|a| + 1, by linarith [neg_abs_le a], by linarith [le_abs_self a]⟩
  have hpk : 2 * k ≤ (p : ℤ) * k := mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by linarith)
  have hk3 : a + (k - p * k) < 0 := by linarith
  have hlt : ∀ x y z : ℕ, x < x + y + z + 1 ∧ y < x + y + z + 1 ∧ ∀ w ≤ z, w < x + y + z + 1 :=
    fun x y z => ⟨by omega, by omega, fun w hw => by omega⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = (a + k).natAbs + (a + (k - p * k)).natAbs + ∑ j, (b j).natAbs + 1 := ⟨_, rfl⟩
  have hM0 : M ≠ 0 := by rw [hM]; exact Nat.succ_ne_zero _
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ M := ⟨_, Complex.isPrimitiveRoot_exp M hM0⟩
  have hn : ‖ζ‖ = 1 := hζ.norm'_eq_one hM0
  have h0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  obtain ⟨i₀⟩ : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  obtain ⟨e, he⟩ : ∃ e : Fin p → ℤ, ∀ i, e i = k + if i = i₀ then -((p : ℤ) * k) else 0 := ⟨_, fun _ => rfl⟩
  have hsum : ∑ i, e i = 0 := by
    have h1 : ∑ i, e i = ∑ i, (k + if i = i₀ then -((p : ℤ) * k) else 0) := Finset.sum_congr rfl fun i _ => he i
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ i₀), nsmul_eq_mul, add_neg_cancel]
  have hA : (Matrix.diagonal fun i => ζ ^ e i) ∈ Matrix.specialUnitaryGroup (Fin p) ℂ :=
    Matrix.mem_specialUnitaryGroup_iff.mpr ⟨diagonal_zpow_mem hn e, by
      rw [Matrix.det_diagonal, prod_zpow_sum h0, hsum, zpow_zero]⟩
  have hdiag : (1 : Matrix (Fin p) (Fin p) ℂ) - ζ ^ a • Matrix.diagonal (fun i => ζ ^ e i) =
      Matrix.diagonal fun i => 1 - ζ ^ (a + e i) := by
    rw [← Matrix.diagonal_smul, ← Matrix.diagonal_one, Matrix.diagonal_sub]
    simp only [Pi.smul_apply, smul_eq_mul, zpow_add₀ h0]
  refine ⟨ζ, hn, _, hA, ?_⟩
  rw [det_one_sub_strongLight, hdiag, Matrix.det_diagonal]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (Ne.symm ?_))
    (Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (Ne.symm ?_))
  · rcases eq_or_ne i i₀ with hi | hi
    · have h2 : a + e i = a + (k - p * k) := by
        rw [he, ite_eq_left hi, sub_eq_add_neg]
      rw [h2]
      exact zpow_ne_one_of_natAbs_lt hζ hk3.ne (by rw [hM]; exact (hlt _ _ _).2.1)
    · have h2 : a + e i = a + k := by
        rw [he, ite_eq_right hi, add_zero]
      rw [h2]
      exact zpow_ne_one_of_natAbs_lt hζ hk1.ne' (by rw [hM]; exact (hlt _ _ _).1)
  · refine zpow_ne_one_of_natAbs_lt hζ (hb j) ?_
    rw [hM]
    exact (hlt _ _ _).2.2 _ (Finset.single_le_sum (f := fun j => (b j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j))

/-- **What a circle must do to survive beside a strong force.** Let `SU(p)`, `p ≥ 2`, act on `p` of `n = p + q`
directions, `n` odd, and let a circle act with charge `a` on these and with charges `b j` on the others, where
`p a + ∑ b j = 0`. The two together see one family (the even antisymmetric powers of `ℂⁿ`) as equivalent to its dual
exactly when one of the other directions is neutral, `b j = 0`. In physics: when the force on the `p` directions gets
strong, its particles pair up, and the circle's force carrier stays massless only if all pairs can be neutral, which is
this condition (the usual picture of chiral symmetry breaking; not formalised). -/
theorem light_beside_iff {p q : ℕ} (hp : 2 ≤ p) (hpq : Odd (p + q)) {a : ℤ} {b : Fin q → ℤ}
    (h0 : (p : ℤ) * a + ∑ j, b j = 0) :
    (∀ s : ℂ, ‖s‖ = 1 → ∀ A ∈ Matrix.specialUnitaryGroup (Fin p) ℂ,
      familyTrace (strongLight a b s A) = star (familyTrace (strongLight a b s A))) ↔ ∃ j, b j = 0 := by
  have hcard : Odd (Fintype.card (Fin p ⊕ Fin q)) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact hpq
  have key : ∀ s : ℂ, ‖s‖ = 1 → ∀ A ∈ Matrix.specialUnitaryGroup (Fin p) ℂ,
      (familyTrace (strongLight a b s A) = star (familyTrace (strongLight a b s A)) ↔
        (1 - strongLight a b s A).det = 0) := by
    intro s hs A hA
    rw [← (family_chirality hcard (strongLight_mem h0 hs hA)).1, sub_eq_zero]
  constructor
  · intro h
    by_contra hb
    obtain ⟨s, hs, A, hA, hne⟩ := exists_strongLight_det_ne_zero (b := b) hp a fun j hj => hb ⟨j, hj⟩
    exact hne ((key s hs A hA).mp (h s hs A hA))
  · rintro ⟨j, hj⟩ s hs A hA
    have h1 : ∏ i, (1 - s ^ b i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, zpow_zero, sub_self])
    refine (key s hs A hA).mpr ?_
    rw [det_one_sub_strongLight, h1, mul_zero]

/-- **There is light beside the strong force on `p` directions**, with `q` directions left over: some circle that
commutes with `SU(p)` and does not act trivially sees one family, together with `SU(p)`, as equivalent to its dual. -/
def LightBeside (p q : ℕ) : Prop :=
  ∃ (a : ℤ) (b : Fin q → ℤ), (a ≠ 0 ∨ ∃ j, b j ≠ 0) ∧ (p : ℤ) * a + ∑ j, b j = 0 ∧
    ∀ s : ℂ, ‖s‖ = 1 → ∀ A ∈ Matrix.specialUnitaryGroup (Fin p) ℂ,
      familyTrace (strongLight a b s A) = star (familyTrace (strongLight a b s A))

/-- **Light beside a strong force needs two directions to be left over.** For `p ≥ 2` and `p + q` odd there is such a
circle exactly when `q ≥ 2`. -/
theorem lightBeside_iff {p q : ℕ} (hp : 2 ≤ p) (hpq : Odd (p + q)) : LightBeside p q ↔ 2 ≤ q := by
  constructor
  · rintro ⟨a, b, hne, h0, h⟩
    obtain ⟨j, hj⟩ := (light_beside_iff hp hpq h0).mp h
    by_contra hq
    have hsub : Subsingleton (Fin q) := Fin.subsingleton_iff_le_one.mpr (by omega)
    have hb : ∀ i, b i = 0 := fun i => by rw [Subsingleton.elim i j, hj]
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    have hb0 : ∑ i, b i = 0 := Finset.sum_eq_zero fun i _ => hb i
    have ha : a = 0 := by
      rw [hb0, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left hp0
    rcases hne with h1 | ⟨i, hi⟩
    · exact h1 ha
    · exact hi (hb i)
  · intro hq
    obtain ⟨j₀, j₁, hj⟩ : ∃ j₀ j₁ : Fin q, j₁ ≠ j₀ := by
      refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => ?_⟩
      have h' : (1 : ℕ) = 0 := congrArg Fin.val h
      omega
    obtain ⟨b, hb⟩ : ∃ b : Fin q → ℤ, ∀ j, b j = if j = j₀ then -(p : ℤ) else 0 := ⟨_, fun _ => rfl⟩
    have h0 : (p : ℤ) * 1 + ∑ j, b j = 0 := by
      have h1 : ∑ j, b j = ∑ j, if j = j₀ then -(p : ℤ) else 0 := Finset.sum_congr rfl fun j _ => hb j
      rw [h1, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j₀), mul_one, add_neg_cancel]
    exact ⟨1, b, Or.inl one_ne_zero, h0, (light_beside_iff hp hpq h0).mpr ⟨j₁, by rw [hb, ite_eq_right hj]⟩⟩

/-- **Of the splits of five directions only `3 + 2` leaves light beside its larger force.** For `p + q = 5`, `q ≤ p`,
there is light beside the strong force on `p` directions exactly for `p = 3`, `q = 2`: not for `5 + 0`, where only the
centre commutes with `SU(5)`, and not for `4 + 1`, where the only circle there is tells left from right. By
`lightBeside_iff` with `p = 2`, `q = 3` there is light beside the smaller force of `3 + 2` as well. This was found after
the answer was known, takes "there is light" as an input, and contains no number theory. -/
theorem lightBeside_five {p q : ℕ} (h5 : p + q = 5) (hqp : q ≤ p) : LightBeside p q ↔ p = 3 ∧ q = 2 := by
  have hodd : Odd (p + q) := by
    rw [h5]
    exact ⟨2, rfl⟩
  have hp : 2 ≤ p := by omega
  rw [lightBeside_iff hp hodd]
  constructor <;> intro h <;> omega

/-- **The light that is left is the electric charge.** With two directions left over the circle is unique up to its
speed and the order of the two: charge `a` on the `p` directions, `−p a` on one of the others and `0` on the last. For
`p = 3` and `a = −1/3`, in units of the elementary charge, the five directions have the charges `−1/3`, `−1/3`, `−1/3`,
`1` and `0`, and one family (`wedge_content`) then has `±1/3` and `±2/3` for its quarks, `±1` for its charged lepton and
`0` for its neutrino. That the unbroken forces of the Standard Model treat left and right alike is textbook. -/
theorem light_is_unique {p : ℕ} (hp : 2 ≤ p) (hodd : Odd p) {a : ℤ} {b : Fin 2 → ℤ}
    (h0 : (p : ℤ) * a + ∑ j, b j = 0) :
    (∀ s : ℂ, ‖s‖ = 1 → ∀ A ∈ Matrix.specialUnitaryGroup (Fin p) ℂ,
      familyTrace (strongLight a b s A) = star (familyTrace (strongLight a b s A))) ↔
      (b 0 = 0 ∧ b 1 = -((p : ℤ) * a)) ∨ (b 1 = 0 ∧ b 0 = -((p : ℤ) * a)) := by
  refine (light_beside_iff hp (hodd.add_even even_two) h0).trans ?_
  rw [Fin.exists_fin_two]
  rw [Fin.sum_univ_two] at h0
  constructor
  · rintro (h | h)
    · exact Or.inl ⟨h, by linarith⟩
    · exact Or.inr ⟨h, by linarith⟩
  · rintro (h | h)
    · exact Or.inl h.1
    · exact Or.inr h.1

/-- **The five kinds of particles come in equal numbers.** Let `nQ, nu, nd, nL, ne` count the multiplets
`Q, u^c, d^c, L, e^c`, left-handed minus mirror images, with the Standard Model's hypercharges `6Y = 1, −4, 2, −3, 6`.
The colour anomaly, the two mixed ones of hypercharge with colour and with the weak force, and the gravitational one
vanish exactly when the five numbers are equal; so with these charges "the number of families" is one whole number, and
these equations leave it free (textbook). -/
theorem copies_equal (nQ nu nd nL ne : ℤ) :
    (2 * nQ - nu - nd = 0 ∧ 2 * nQ - 4 * nu + 2 * nd = 0 ∧ 3 * nQ - 3 * nL = 0 ∧
      6 * nQ - 12 * nu + 6 * nd - 6 * nL + 6 * ne = 0) ↔ nu = nQ ∧ nd = nQ ∧ nL = nQ ∧ ne = nQ := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

end LightBesideColour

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
`M ↦ X M + M Yᵀ` it holds exactly when `k ≤ 1` or `u ≤ 1` (`tensor_reach_iff`), so `u ≥ 2` copies of a representation
of size `k ≥ 2` never satisfy it, even when matrices act on the copies too. Both facts are elementary. They say which
modules pass the condition, not why nature would use it. -/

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
copies of a representation of size `k ≥ 2` never satisfy the condition, even when matrices act on the copies too. -/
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
force field along that direction: "gauge-Higgs unification" (Burdman and Nomura; Haba, Hosotani, Kawamura and
Yamashita; Lim and Maru). A mirror reverses some of the variables: it is a diagonal matrix of signs. At low energy a
component of the force field survives when both mirrors keep it, and a component along the hidden direction survives,
as a scalar field, when both mirrors flip it. That rule, the hidden direction and the sixth variable are physics, taken
from those sources and put in by hand; this section proves the bookkeeping that follows from them.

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
to the sixth, 4 of them; and they remove the other 18. The pair is that of Lim and Maru (arXiv:0706.1397); that the
kept entries are the fields that survive at low energy is physics from that source, not proved here. -/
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

end SMAnchor
