# The Standard Model's gauge group: what arithmetic fixes, and what it leaves open

**Lean:** `SMAnchor.lock_kernel`, `SMAnchor.sm_lock_trivial`, `SMAnchor.lockRational_six_iff`,
`SMAnchor.hypercharge_unique`, `SMAnchor.family_number_free` and the others listed below (`lib/core/SMAnchor.lean`,
`lib/core/SMAnchorMatter.lean`, `lib/core/SMAnchorGrids.lean` and `lib/core/SMAnchorLimits.lean`):

```lean
theorem totient_le_two_iff {n : ℕ} (hn : 0 < n) :
    n.totient ≤ 2 ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6

theorem lockRational_six_iff (K : Type*) [Field K] [CharZero K] :
    LockRational K 6 ↔ ∃ x : K, x ^ 2 = -3

theorem lock_kernel {F : Type*} [Field F] {s : F} (hs : s ≠ 0) {A : Matrix (Fin 2) (Fin 2) F}
    {B : Matrix (Fin 3) (Fin 3) F} (hA : A.det = 1) (h2 : s ^ 3 • A = 1) (h3 : s⁻¹ ^ 2 • B = 1) :
    s ^ 6 = 1 ∧ A = s⁻¹ ^ 3 • (1 : Matrix (Fin 2) (Fin 2) F) ∧
      B = s ^ 2 • (1 : Matrix (Fin 3) (Fin 3) F)

theorem hypercharge_unique {yQ yu yd yL ye : ℚ} (h3 : 2 * yQ + yu + yd = 0) (h2 : 3 * yQ + yL = 0)
    (hg : 6 * yQ + 3 * yu + 3 * yd + 2 * yL + ye = 0)
    (hc : 6 * yQ ^ 3 + 3 * yu ^ 3 + 3 * yd ^ 3 + 2 * yL ^ 3 + ye ^ 3 = 0) :
    yL = -3 * yQ ∧ ye = 6 * yQ ∧
      ((yu = -4 * yQ ∧ yd = 2 * yQ) ∨ (yu = 2 * yQ ∧ yd = -4 * yQ) ∨ (yQ = 0 ∧ yd = -yu))

theorem family_number_free (N : ℤ) (hN : 2 ≤ N) :
    ∃ n a b h : ℤ, 2 ≤ n ∧ ¬ n ∣ 1 * (3 * a + b) ∧ (the six anomaly conditions of `ℤ_n` for `N` families)
```

with `LockRational K m` the statement that the field `K` has a primitive `m`-th root of unity (a lock of exponent `m` is
then made of `K`-points).

In short. The question is whether number theory singles out the Standard Model: its gauge group, its matter, the number
of its families, its masses and the strengths of its forces. The results below give the group a place in arithmetic, and
not more:

- *The group.* Several arithmetic conditions pick `S(U(2) × U(3))` out of the lists on which they are tried. Of the five
  groups `S(U(m) × U(n))` with a lock of order six, for example, it is the smallest (`SMAnchor.sm_smallest`). All these
  conditions were found with the group in view, and most need an input that is not arithmetic.
- *One family.* The anomalies allow a family without a right-handed neutrino the known hypercharges, up to scale and one
  exchange, and one degenerate solution (`SMAnchor.hypercharge_unique`). They make families complete
  (`SMAnchor.sm_complete_families`), but they do not count them (`SMAnchor.family_number_free`).
- *Three families.* The three comes out where a further demand is put in, and every such demand was chosen after the
  three had been seen. The main example are stacks of branes such that going once round all of them changes no charge.
  If four such stacks carry families of the Standard Model, or of its mirror image, there are three of them
  (`SMAnchor.families_are_the_threefold_charge`), but eight can carry any number
  (`SMAnchor.any_number_of_families_on_eight_pieces`).
- *Masses and strengths.* None comes out. The group leaves them all open, and the number of families as well
  (`SMAnchor.group_leaves_open`). Which kinds of rule for the masses are ruled out, and which are not, is listed in
  [a map](#a-map-of-the-rules-that-could-set-the-masses).
- *Nature.* The theorems are about numbers, matrices and lists. Nothing here shows that branes, mirrors or hidden
  directions exist, and no experiment has decided which of the four groups below is the one in nature.

In words. The known particles allow four gauge groups for the Standard Model, `(U(1) × SU(2) × SU(3))/Γ` with `Γ ⊆ Z₆`.
This note is about the one with `Γ = Z₆`, which is `S(U(2) × U(3))`; the subgroup divided out, the *lock*
`{(s, s⁻³, s²) : s⁶ = 1}`, acts trivially on every known particle. The lock of another compact connected group is the
kernel of its covering by the identity component of its centre times a simply connected group. The *lock test* over a
field asks that the lock be made of points of that field; over some imaginary quadratic field this holds exactly when
the exponent `m` of the lock has `φ(m) ≤ 2`, `φ` Euler's function. With `ω = e^{2πi/3}`, *the lock's field* is
`ℚ(√−3) = ℚ(ω)`, and *the lock's ring* is `ℤ[ω]`, whose units are the six sixth roots of unity.

The particles enter as irreducible representations of `SU(3) × SU(2) × U(1)`, called multiplets and written `(a, b)_Y`:
`a` and `b` are the dimensions, a bar marks the dual, and `s ∈ U(1)` acts by `s^{6Y}`, `Y` the *hypercharge*. One
*family* is `Q = (3,2)_{1/6}`, `u^c = (3̄,1)_{−2/3}`, `d^c = (3̄,1)_{1/3}`, `L = (1,2)_{−1/2}` and `e^c = (1,1)_1`; a
right-handed neutrino `ν^c = (1,1)_0` may be added. On `Q, u^c, d^c, L, e^c, ν^c` the charge `B − L` is
`1/3, −1/3, −1/3, −1, 1, 1`. The Higgs field is `(1,2)_{1/2}`. The number of *Weyl fermions* in a set of multiplets is
its dimension: 15 for a family, 16 with `ν^c`. The set is *vector-like* if it is equivalent to its dual and *chiral* if
not; a *mass term* is a nonzero symmetric invariant bilinear form on it. The *anomalies* of a gauge symmetry are
expressions in the multiplets and their charges that have to vanish for the quantum theory to be consistent; the Lean
statements write out those that they use.

A lattice gauge theory with group `G` puts an element of `G`, the *link variable*, on every oriented edge (*link*) of a
graph and, if wanted, a point of a set on which `G` acts, the *site field*, on every vertex (*site*). A *gauge
transformation* chooses `g_x ∈ G` for every site `x`; it replaces the variable `u` of a link from `x` to `y` by
`g_x u g_y⁻¹` and moves the site field at `x` by `g_x`. The orbits are the *gauge classes*. The product of the link
variables round a closed path from `x`, its *holonomy*, is conjugated by `g_x`; below, such a product is also called a
*loop* at `x`. A *weight* is a real function of the configuration; the *partition function* is its sum, over the
configurations whose links on a maximal tree are `1` or over one configuration from each gauge class; and an *update* is
a map from configurations to configurations. *Whole-number* links are matrices with entries in the S-integers of `ℚ(ω)`,
that is, in `ℤ[ω]` with the primes in a set `S` inverted, such as `ℤ[ω, 1/2]` for `S = {2}`. A *ruler* is a site field
whose values form one orbit of `G`, each fixed by only finitely many elements of `G`, or the lattice or positive
definite form that it carries.

The module proves:

- **The lock** (`SMAnchor.lock_kernel`, `SMAnchor.lock_mem_kernel`): over any field, the kernel of
  `(s, A, B) ↦ (s³A, s⁻²B)` on `F^× × SL₂(F) × SL₃(F)` is `{(s, s⁻³, s²) : s⁶ = 1}`, scalar matrices.
- **The groups `S(U(m) × U(n))`** (`SMAnchor.lock_order`, `SMAnchor.lock_order_mem`): with `g = gcd(m, n)`, the
  kernel of `(s, A, B) ↦ (s^{n/g}A, s^{−m/g}B)` on `F^× × SL_m(F) × SL_n(F)` is `{(s, s^{−n/g}, s^{m/g}) :
  s^{lcm(m, n)} = 1}`, so the lock of `S(U(m) × U(n))` has order `lcm(m, n)`.
- **Which of them pass** (`SMAnchor.lock_quadratic_pairs`, `SMAnchor.lcm_six_iff`, `SMAnchor.sm_smallest`): for
  `1 ≤ m ≤ n`, `φ(lcm(m, n)) ≤ 2`, the lock test over imaginary quadratic fields, holds for thirteen pairs; the lock
  has order 6, the largest the test allows, for five, `(1, 6), (2, 3), (2, 6), (3, 6), (6, 6)`; and of those five,
  `S(U(2) × U(3))` has the least dimension (12, against 36, 39, 44 and 71).
- **The lock on the particles** (`SMAnchor.lockPhase_eq_one_iff`, `SMAnchor.sm_lock_trivial`): take a multiplet with
  `6Y = y`, an `SU(2)` part of dimension `j₂ + 1` (`j₂ = 2j`, `j` the weak isospin), and an `SU(3)` part on which the
  central element `e^{2πi/3}` acts by its `t`-th power (`t` is the triality). The lock's generator acts on it by
  `ζ^(y − 3j₂ + 2t)`, `ζ` a primitive sixth root of unity, so trivially exactly when `6 ∣ y − 3j₂ + 2t`; this holds for
  `Q, u^c, d^c, L, e^c, ν^c` and the Higgs field.
- **What a measurement could say about the lock** (`SMAnchor.lock_part_iff`, `SMAnchor.lock_free_charges`,
  `SMAnchor.lock_whole_charges_iff`, `SMAnchor.lock_monopole_iff`): let `kl = 6`, and divide out only the part of the
  lock of order `k`, so that the group is `(U(1) × SU(2) × SU(3))/Z_k`. A multiplet is allowed exactly when
  `k ∣ y − 3j₂ + 2t`. A state without colour then has the electric charge `c/6` for some allowed multiplet exactly when
  `k ∣ c`, and every such state has a whole charge exactly when `k = 6`. A magnetic monopole of `n` Dirac units is
  allowed exactly when `l ∣ n`, so the smallest has `1`, `2`, `3` and `6` units for `k = 6, 3, 2, 1`. All of this is in
  print (Koren and Martin 2024; Tong 2017).
- **Which version of the group is its own partner** (`SMAnchor.lock_of_six_own_partner`,
  `SMAnchor.lock_own_partner_iff`): let `kl = 6` with `k > 0`, and let `X` be the group of all lists `(a, b, c, y)` of
  whole numbers with `k ∣ y − 3c + 2(a − b)` (`SMAnchor.lockCharges`). These are the charges of the single states in the
  multiplets that the last item allows: two colour labels, twice the third part of the weak isospin, and `6Y`. Let `X*`
  be the group of the additive maps from `X` to the whole numbers, the magnetic charges. For `k = 6` there is an
  isomorphism `f` from `X` to `X*` with `6 f(v)(w) = 2 (2aa′ + 2bb′ + ab′ + ba′) + 3cc′ − yy′` for `v = (a, b, c, y)`
  and `w = (a′, b′, c′, y′)`. It takes the charges `(2, −1, 0, 0)`, `(−1, 2, 0, 0)` and `(0, 0, 2, 0)` of force carriers
  to the maps that read off `a`, `b` and `c`, their coroots (`SMAnchor.lock_of_six_own_partner`). An isomorphism from
  `X` to `X*` that takes the group generated by these three charges exactly to the group generated by these three maps
  exists only for `k = 6` (`SMAnchor.lock_own_partner_iff`).
- **The lock's ring with a prime inverted** (`SMAnchor.eisenstein_two_norms_three_pow`,
  `SMAnchor.eisenstein_norm_four_pow`, `SMAnchor.eisenstein_prime_witnesses`): with `N(x + yω) = x² − xy + y²`, if
  `N(α) + N(β) = 3^k` then `α = 0` or `β = 0`, so every matrix in `U(2, ℤ[ω, 1/3])` is monomial; if `N(α) = 4^k` then
  `2^k ∣ α`, so the elements of norm one in `ℤ[ω, 1/2]` are the six units; and `N(1) + N(1 + 2ω) = 2²`,
  `3·N(1) = 3` and `N(8 + 5ω) = 7²` with `7 ∤ 8` give a matrix in `SU(2, ℤ[ω, 1/2])` that is not monomial, the
  discrete Fourier matrix in `U(3, ℤ[ω, 1/3])` and an element of infinite order in `U(1, ℤ[ω, 1/7])`.
- **No quaternion group over the lock's field** (`SMAnchor.three_sq_ne_seven_sq`, `SMAnchor.rat_three_sq_ne_seven`,
  `SMAnchor.eisenstein_su2_no_quaternion`, `SMAnchor.gaussian_su2_quaternion`,
  `SMAnchor.eisenstein_other_form_quaternion`, `SMAnchor.two_sq_ne_three_sq`, `SMAnchor.rat_two_sq_ne_three`,
  `SMAnchor.eisenstein_su2_dicyclic`, `SMAnchor.gaussian_su2_no_dicyclic`): if `a² + b² + c² = 7m²` in integers then
  `m = 0`, so `7` is not a sum of three rational squares; and there are no rationals with
  `3s² + u² + 3v² = 1 = 3s′² + u′² + 3v′²` and `3ss′ + uu′ + 3vv′ = 0`. An element of `SU(2)` with entries in `ℚ(√−3)`
  that squares to `−1` is `[[s√−3, u + v√−3], [−u + v√−3, −s√−3]]` with `3s² + u² + 3v² = 1`, and two such elements
  anticommute exactly when `3ss′ + uu′ + 3vv′ = 0`; so `SU(2)` over `ℚ(√−3)`, with any denominators, contains no
  quaternion group `{±1, ±g, ±h, ±gh}`. Over `ℚ(i)` the same description gives `s² + u² + v² = 1` and
  `ss′ + uu′ + vv′ = 0`, which `(1, 0, 0)` and `(0, 1, 0)` satisfy. The statement is about the standard Hermitian form:
  for `|x|² + 2|y|²` over `ℚ(√−3)` the conditions become `3s² + (u² + 3v²)/2 = 1` for both and
  `3ss′ + (uu′ + 3vv′)/2 = 0`, which `(1/3, 0, 2/3)` and `(1/3, 1, −1/3)` satisfy. The other way round, `SU(2)` over
  `ℚ(√−3)` contains the dicyclic group of order 12, which is `SU(2, ℤ[ω])`, and over `ℚ(i)` it does not: it would need
  rationals with `a² + b² + c² = 3`, `a′² + b′² + c′² = 1` and `aa′ + bb′ + cc′ = 0`, and then `3` would be a sum of two
  rational squares.
- **The lock and self-dual phases** (`SMAnchor.lock_order_norms`): `1, 2, 4` have the form `a² + b²` and `1, 3, 4`
  the form `a² + ab + b²`; `3` and `6` do not have the first, `2` and `6` not the second; and every integer from `1`
  to `5` has one of them. So of the lock orders the test allows, only `6` is a norm from neither `ℤ[i]` nor `ℤ[ω]`;
  the integers of neither form are OEIS A383785 (`6, 11, 14, 15, 22, …`).
- **The Wilson action has no self-dual coupling** (`SMAnchor.z6_wilson_not_selfdual`): in a lattice gauge theory with
  group `ℤ₆`, the Wilson action with coupling `b` gives each smallest square of the lattice (*plaquette*) the weight
  `exp(b cos(πk/3))`, `k ∈ ℤ₆` its holonomy (`SMAnchor.z6Wilson`). In four dimensions the dual theory has the Fourier
  transform of this weight over `ℤ₆` (`SMAnchor.z6Fourier`), which is never a multiple of a Wilson weight, whatever the
  two couplings. That only `N ≤ 4` gives the same form again has been known since Korthals Altes (1978, p. 10), who
  expands at small coupling; here `N = 6` is settled at every coupling.
- **Whole-number gauge fields** (`SMAnchor.summable_const_eq_zero`, `SMAnchor.summable_class_eq_zero`,
  `SMAnchor.summable_pow_class_eq_zero`, `SMAnchor.gauge_weight_support`, `SMAnchor.gauge_weight_support_sharp`,
  `SMAnchor.central_of_conj_finite`, `SMAnchor.gauge_weight_central`, `SMAnchor.summable_discontinuous_dense`,
  `SMAnchor.controlled_translation_covariant`, `SMAnchor.single_link_update_central`, `SMAnchor.fc_scalar_fin_two`,
  `SMAnchor.eisHalfA_mem`, `SMAnchor.eisHalfB_mem`, `SMAnchor.eisenstein_weak_fc_scalar`,
  `SMAnchor.eisenstein_weak_fc_pm_one`, `SMAnchor.eisenstein_weak_gauge_weight`, `SMAnchor.scalar_of_commute_blocks`,
  `SMAnchor.blkUp_mem`, `SMAnchor.blkDown_mem`, `SMAnchor.eisenstein_colour_fc_scalar`,
  `SMAnchor.eisenstein_sm_fc_central`, `SMAnchor.eisenstein_sm_gauge_weight`, `SMAnchor.matter_average_support`): a
  summable real function that is constant on an infinite set is zero there. So a summable class function on a group
  vanishes on every infinite conjugacy class, as does a class function with a summable power. Let a weight on
  configurations `ι → G` (one element of `G` for each `i ∈ ι`) be summable and invariant under conjugating every
  coordinate by the same element. It is nonzero only on configurations whose coordinates each have finitely many
  conjugates; conversely, for finite `ι`, every such configuration has a weight of this kind that is not zero on it
  (`SMAnchor.gauge_weight_support_sharp`). If the conjugates of an element by a dense subset of a connected group (with
  continuous product and inverse and closed points) are finitely many, the element is central in the group
  (`SMAnchor.central_of_conj_finite`); so for link variables in a subgroup dense in a connected group, such a weight is
  nonzero only on configurations whose links are all central in the connected group (`SMAnchor.gauge_weight_central`).
  On a dense subset of a connected space with closed points and more than one point, a summable real function is
  discontinuous at every point where it is nonzero (`SMAnchor.summable_discontinuous_dense`). An update `u ↦ pu`, where
  `u` transforms as `u ↦ g u k⁻¹` and `p` as `p ↦ g p g⁻¹`, commutes with these transformations in any group; an update
  `φ` of one link with `φ (a u b⁻¹) = a (φ u) b⁻¹` for all `a, b, u` is `u ↦ c u` with `c = φ 1` central
  (`SMAnchor.single_link_update_central`). If a group acting by 2×2 matrices over a field contains two elements whose
  matrices do not commute and have no positive power that is a multiple of `1`, every element with finitely many
  conjugates acts by a multiple of `1` (`SMAnchor.fc_scalar_fin_two`). For `ω² + ω + 1 = 0` the matrices
  `eisHalfA ω = ¼[[3 − ω, −(1 − ω²)], [1 − ω, 3 − ω²]]` and `eisHalfB ω = ¼[[3, −(2 − ω²)], [2 − ω, 3]]` are such a pair
  over any field of characteristic zero, and they are special unitary when an involution takes `ω` to `ω²`
  (`SMAnchor.eisHalfA_mem`, `SMAnchor.eisHalfB_mem`). So in a group containing them every element with finitely many
  conjugates acts by a multiple of `1` (`SMAnchor.eisenstein_weak_fc_scalar`), by `±1` if every element acts with
  determinant `1` (`SMAnchor.eisenstein_weak_fc_pm_one`), and then a summable invariant weight on links with values in
  the group is nonzero only where every link acts by `±1` (`SMAnchor.eisenstein_weak_gauge_weight`). For 3×3 matrices,
  let `blkUp M` and `blkDown M` be a 2×2 matrix `M` placed in the top-left and in the bottom-right corner, with `1` in
  the remaining diagonal place; they are special unitary when `M` is (`SMAnchor.blkUp_mem`, `SMAnchor.blkDown_mem`). If
  `A` and `B` do not commute, and their positive powers have determinant `1`, trace other than `2` and are not scalar, a
  3×3 matrix that commutes with positive powers of `blkUp A`, `blkUp B`, `blkDown A` and `blkDown B` is a multiple of
  `1` (`SMAnchor.scalar_of_commute_blocks`); `eisHalfA ω` and `eisHalfB ω` are such a pair. So in a group acting by 3×3
  matrices that contains these four, every element with finitely many conjugates acts by a multiple of `1`
  (`SMAnchor.eisenstein_colour_fc_scalar`). Now let a group act both by 2×2 matrices, its `U(2)` part, and by 3×3
  matrices, its `U(3)` part, and contain elements with the two 2×2 matrices and elements with the four 3×3 matrices
  above. Then an element with finitely many conjugates acts by a multiple of `1` in each part
  (`SMAnchor.eisenstein_sm_fc_central`), and a summable invariant weight on links with values in the group is nonzero
  only where every link does (`SMAnchor.eisenstein_sm_gauge_weight`). A weight that also depends on matter fields,
  transformed together with the links, does no better: averaged over them by any functional that gauge transformations
  preserve, it is again nonzero only where every link has finitely many conjugates, if the average is summable
  (`SMAnchor.matter_average_support`).
- **Whole-number links fill the groups of the forces** (`SMAnchor.circle_denseRange_zpow_of_trace`,
  `SMAnchor.eisenstein_su2_dense`, `SMAnchor.eisenstein_su3_dense`, `SMAnchor.smOfFactors_surjective`,
  `SMAnchor.smGroup_compact_connected`, `SMAnchor.eisenstein_sm_dense`, `SMAnchor.eisenstein_sm_gauge_weight_thirteen`):
  if `u` is a point of the unit circle and `u + u⁻¹` is a rational number but not an integer, the powers of `u` are
  dense in the circle. Let `R` be a subring of `ℂ` that contains `ω`, with `ω² + ω + 1 = 0`, and `1/13`; the smallest is
  `ℤ[ω, 1/13]`. Then the matrices with entries in `R` are dense in `SU(2)`, in `SU(3)` and in `S(U(2) × U(3))`, the
  group of pairs of unitary matrices whose determinants multiply to `1`; each of its elements is `(u³a, u⁻²b)` for a
  phase `u`, an `a` in `SU(2)` and a `b` in `SU(3)`, and it is compact and connected. So the statement above for the
  denominator `2` holds for `13` as well: for links in a subgroup of `S(U(2) × U(3))` that contains all elements with
  entries in `R`, a summable weight that is invariant under conjugating every link by the same element is nonzero only
  where both blocks of every link are multiples of `1` (`SMAnchor.eisenstein_sm_gauge_weight_thirteen`).
- **Finite lists of averages** (`SMAnchor.exists_exact_finite_average`, `SMAnchor.exists_exact_link_average`,
  `SMAnchor.exists_exact_weighted_average`, `SMAnchor.sm_averages_whole_numbers`): let `μ` be a probability measure on a
  topological space that gives every nonempty open set a positive measure, `D` a dense set and `f₁, …, f_k` continuous
  integrable real functions. Then at most `k + 1` points of `D`, with positive weights of sum `1`, have exactly the
  averages `∫ f_j dμ`. Let the links, finitely or infinitely many, lie in a compact group `G`, let `Γ` be dense in `G`,
  and let the law `W` and `f₁, …, f_k` be continuous real functions of the links. Then at most `k + 2` configurations
  `U_i` with all links in `Γ`, with positive multiplicities `m_i` of sum `1`, give `∑ m_i W(U_i) = ∫ W` and
  `∑ m_i f_j(U_i) W(U_i) = ∫ f_j W` for every `j`. By the previous item this applies to `G = S(U(2) × U(3))` and links
  with entries in `ℤ[ω, 1/13]` (`SMAnchor.sm_averages_whole_numbers`).
- **Exact averages with a local weight, and what a fixed law can do** (`SMAnchor.exists_exact_biinvariant_weight`,
  `SMAnchor.exact_weight_links`, `SMAnchor.fixed_law_sum_mean_le`, `SMAnchor.exists_exact_integrals_on_open`): let `Γ`
  be a dense subgroup of a compact group `G`, `K` a finite subgroup of `Γ` and `f₁, …, f_k` continuous real functions on
  `G`. There is a function `φ ≥ 0` on `Γ`, zero outside a finite set, with sum `1` and invariant under `K` on both
  sides, for which `∑ φ(u) f_j(u) = ∫ f_j` for every `j`; so for site values in `Γ/K` the product of the factors
  `φ(x⁻¹ U x′)` over the links is an exactly gauge-invariant weight. On a finite graph the product of the factors
  `φ(U_l)` gives every product of these functions over the links its exact average. The list of functions is fixed
  first. For one law and all couplings there is a bound: let `p ≥ 0` be a law of total at most `1` on any set of
  configurations, `S ≥ 0` an energy with `S(x₀) = 0` and `p(x₀) > 0`, and `0 ≤ b₀ ≤ b₁ ≤ …` coupling parameters. Then
  `∑ (b_{k+1} − b_k) ⟨S⟩_{k+1} ≤ log (1/p(x₀))`, where `⟨S⟩_k` is the mean of `S` for the law `p e^{−b_k S}` made to
  have total `1` (`SMAnchor.fixed_law_sum_mean_le`). Last, let `A` be a nonempty open set, `μ` a finite measure that
  gives every nonempty open set a positive measure, and `F₁, …, F_k` complex functions, continuous and integrable on
  `A`. At most `2k + 1` points of a given dense set, all in `A`, with positive weights of sum `μ(A)`, give all the
  integrals `∫_A F_j dμ` exactly (`SMAnchor.exists_exact_integrals_on_open`).
- **When the total is finite** (`SMAnchor.finite_total_iff_finite_stabilisers`, `SMAnchor.finite_total_links_iff`,
  `SMAnchor.exists_finite_total_of_finite_stabilisers`, `SMAnchor.exists_finite_joint_centraliser`): on a finite graph
  let every link carry an element of a countable group `Γ` and every site a point of a set `S` on which `Γ` acts. A
  gauge transformation is one element of `Γ` for each site. Given are finitely many further factors, positive, bounded
  and gauge invariant, such as Wilson's plaquette factors. Count each gauge class once, or with one over the number of
  transformations that fix one of its configurations, which is what dividing by the volume of the gauge group means on a
  lattice, or with any number in between. Suppose the graph has a link `l₀` and further links, never in one factor with
  `l₀`, without which it is still connected, and that `Γ` has elements, one for each of the further links, such that
  only finitely many elements that fix a given site value commute with all of them. Then there are positive
  gauge-invariant factors, one for each site value and one for each link with the values at its ends, that make the
  total over the gauge classes finite if and only if the site values form countably many orbits and each is fixed by
  only finitely many elements of `Γ` (`SMAnchor.finite_total_iff_finite_stabilisers`). Without a site field the total is
  finite if and only if `Γ` is finite (`SMAnchor.finite_total_links_iff`). If the stabilisers are finite and the orbits
  countably many, one pair of functions of a site value and of a link serves on every finite graph and with all further
  factors (`SMAnchor.exists_finite_total_of_finite_stabilisers`). The elements asked for exist if `Γ` acts by matrices
  over a field, through finitely many representations whose images each span all matrices, and only finitely many of the
  elements that fix a site value act by a multiple of `1` in all of them (`SMAnchor.exists_finite_joint_centraliser`).
- **Tables and site fields on whole-number links** (`SMAnchor.table_weight_support`,
  `SMAnchor.eisenstein_weak_adjoint_table`, `SMAnchor.eisenstein_colour_adjoint_table`,
  `SMAnchor.eisenstein_doublet_table`, `SMAnchor.eisenstein_triplet_table`, `SMAnchor.infinite_dist_of_compact`,
  `SMAnchor.gauge_class_sum_diverges`, `SMAnchor.summable_prod_links`, `SMAnchor.exists_biinvariant_weight`,
  `SMAnchor.exists_ruler_weight`, `SMAnchor.summable_den_pow`, `SMAnchor.exists_local_ruler_weight`,
  `SMAnchor.finite_mod_centraliser`, `SMAnchor.eisenstein_stabiliser_finite`, `SMAnchor.eisenstein_site_field_finite`,
  `SMAnchor.holonomy_sum_diverges`, `SMAnchor.exists_invariant_lattice`, `SMAnchor.exists_equivariant_lattice`,
  `SMAnchor.fixed_of_dense_finite_orbit`): a *table* is a matrix `T` of numbers that a gauge transformation `h` changes
  to `ρ(h) T` (one doublet index if the `ρ(h)` are 2×2, one triplet index if they are 3×3) or to `ρ(h) T ρ(h)⁻¹` (an
  adjoint pair of indices). A summable weight on tables that is invariant under a group is nonzero only on tables with
  finitely many images. For the groups above, a table with finitely many images is `0` if it has a doublet or a triplet
  index, and a multiple of `1` if it has an adjoint pair of indices. Let loops at one site take values in a group that
  sits in a compact metric space whose distances conjugation preserves, let the site carry a field with values in any
  set the group acts on, and give two loops `a, b` and a site value `s` the weight `φ(a, s) ψ(b, s)`, each factor gauge
  invariant. If infinitely many loops are images of one loop `u`, with `φ(u, s) ψ(u, s) ≠ 0`, under elements that fix
  `s`, the sum of the weight diverges even when each gauge class is counted once (`SMAnchor.gauge_class_sum_diverges`).
  For a countable group `Γ` and a finite subgroup `K`, a finite graph has a positive weight on link variables in `Γ` and
  site fields in `Γ/K` that is gauge invariant and, for every choice of the site fields, summable over the links
  (`SMAnchor.exists_ruler_weight`). It also has one that is a product of one factor per link and summable with each
  gauge class counted once: there is a positive function `φ` of one link for which `∏ φ(x⁻¹ U x′)`, over the links `U`
  with site values `x`, `x′` at their ends, is a summable function of the gauge class
  (`SMAnchor.exists_local_ruler_weight`). Denominators are one source of summable factors: if a link `u` is determined
  by `m` integers, each in absolute value at most a constant times a positive integer `n(u)`, then `n(u)^(−2m)` is
  summable (`SMAnchor.summable_den_pow`). For a converse, in the setting of the divergence above let the group contain
  elements whose `U(2)` parts are `eisHalfA ω` and `eisHalfB ω` and elements whose `U(3)` parts are `blkUp` and
  `blkDown` of these, and let neither factor vanish on them at `s`. If the total over gauge classes is finite, the
  elements that fix `s` are finitely many up to elements with both parts scalar
  (`SMAnchor.eisenstein_site_field_finite`, from `SMAnchor.finite_mod_centraliser` and
  `SMAnchor.eisenstein_stabiliser_finite`). Suppose instead that multiplication on either side preserves the distances
  and that infinitely many `h` fix `s`. If the configurations with holonomy `h` around a periodic lattice all have the
  same nonzero weight, the total over gauge classes diverges (`SMAnchor.holonomy_sum_diverges`); here each class is
  counted once, and counted with the inverse of the number of transformations that fix it, such a configuration weighs
  `0` if `h` has infinite order, because the powers of `h` fix it. If a finite group acts linearly on a module, every
  finitely generated submodule `L₀` lies in a finitely generated submodule that the group maps to itself
  (`SMAnchor.exists_invariant_lattice`). So if `s` has a finite stabiliser, each point of its orbit can be given a
  finitely generated submodule, the one at `s` containing a given `L₀`, so that the group carries the submodule at a
  point to the one at its image (`SMAnchor.exists_equivariant_lattice`). In a space with closed points, a point with
  finitely many images under a dense part of a connected group that acts continuously is fixed by the whole group
  (`SMAnchor.fixed_of_dense_finite_orbit`).
- **Rulers without compactness, and at the real place** (`SMAnchor.eq_zero_of_trace_mul`,
  `SMAnchor.scalar_of_commute_all`, `SMAnchor.finite_mod_scalars_of_finite_traces`,
  `SMAnchor.site_field_finite_of_span`, `SMAnchor.exists_invariant_posDef`, `SMAnchor.exists_equivariant_posDef`,
  `SMAnchor.exists_real_ruler`): let a group act on `Kⁿ` by matrices `ρ(g)`, `K` any field, and give two loops `a, b`
  and a site value `s` the weight `φ(a, s) ψ(b, s)`; of the two factors only `ψ` has to be gauge invariant. Suppose that
  the matrices `ρ(a)` with `φ(a, s) ≠ 0` span all `n × n` matrices, that the `ρ(b)` with `ψ(b, s) ≠ 0` do too, and that
  the total with each gauge class counted once is finite. Then the elements that fix `s` are finitely many up to
  elements that act by multiples of `1` (`SMAnchor.site_field_finite_of_span`). The reason: for two loops `u`, `v` with
  `φ(u, s) ψ(v, s) ≠ 0`, the pairs `u, h v h⁻¹` with `h` fixing `s` all have the same weight, so they lie in finitely
  many gauge classes; the trace of `ρ(u h v h⁻¹)` depends only on the class, and only the zero matrix has trace `0`
  against every matrix. No compact space is needed, so this covers groups whose real points are not compact. If moreover
  `K = ℂ` and the group preserves a nonzero sesquilinear form `J`, `ρ(g) J ρ(g)ᴴ = J`, each point of the orbit of `s`
  can be given a positive definite Hermitian form so that the group carries the form at a point to the one at its image
  (`SMAnchor.exists_real_ruler`); the form at `s` is the sum of the finitely many `ρ(h) ρ(h)ᴴ`, `h` fixing `s`.
- **What a ruler leaves at a site** (`SMAnchor.exists_split_basis`, `SMAnchor.split_of_preserves`,
  `SMAnchor.stabiliser_split`, `SMAnchor.unitary_ruler_stabiliser`, `SMAnchor.indefinite_ruler_stabiliser`,
  `SMAnchor.isotropic_subspace_iff`, `SMAnchor.isotropic_plane_iff`, `SMAnchor.isotropic_half_iff`): for a positive
  definite matrix `P` and an invertible Hermitian matrix `J` there is an invertible `B` with `J = B diag(ε) Bᴴ`, each
  `ε_i = ±1`, and `P = B diag(d) Bᴴ`, each `d_i > 0`. A matrix that preserves both forms is, in the basis `B`, unitary
  and without entries between places with different `ε` (`SMAnchor.split_of_preserves`). So if in the previous item the
  preserved form is Hermitian and invertible and the total is finite, one basis turns all elements that fix `s` into
  pairs of unitary blocks (`SMAnchor.stabiliser_split`). For the form with `p` plus and `q` minus signs and the standard
  ruler, over `ℂ` or any commutative domain with an involution in which `2 ≠ 0`, the matrices of determinant one that
  preserve both are exactly the pairs `(A, B) ∈ U(p) × U(q)` with `det A · det B = 1`
  (`SMAnchor.indefinite_ruler_stabiliser`). The form vanishes on some subspace of dimension `d` exactly when `d ≤ p` and
  `d ≤ q` (`SMAnchor.isotropic_subspace_iff`). For `p + q = 5` it vanishes on a plane exactly for `(3, 2)` and `(2, 3)`
  (`SMAnchor.isotropic_plane_iff`); in any number of variables it vanishes on a subspace of half the dimension, rounded
  down, exactly when `p` and `q` differ by at most one (`SMAnchor.isotropic_half_iff`).
- **Rulers at the primes alone, and loops that do not span** (`SMAnchor.not_summable_of_fixed_unipotent`,
  `SMAnchor.unipotent_pair_indefinite`, `SMAnchor.site_field_span_needed`): let `T` and `T'` act on `Kⁿ`, for a field
  `K` of characteristic zero, by `1 + N` and `1 + N'` with `N² = N'² = 0` and `tr (N'N N'N) ≠ 0`, let `T` fix the site
  value `s`, and let neither factor of the weight vanish on `T'` at `s`. Then the total with each gauge class counted
  once is infinite (`SMAnchor.not_summable_of_fixed_unipotent`). For `t = √−3` the matrices `N = (t, −t; t, −t)` and
  `N' = (t, t; −t, −t)` are such a pair, and `1 + N` and `1 + N'` preserve the form `diag(1, −1)`
  (`SMAnchor.unipotent_pair_indefinite`). The hypothesis of `SMAnchor.site_field_finite_of_span` that the loops span all
  matrices cannot be dropped: on a group of 2×2 matrices over `ℚ` there is a gauge-invariant weight with finite total
  for which the elements that fix the site value are not finitely many up to multiples of `1`
  (`SMAnchor.site_field_span_needed`).
- **Signs that no prime can see** (`SMAnchor.sum_two_eisenstein_norms`, `SMAnchor.exists_fin_two_scaled_unitary`,
  `SMAnchor.signs_invisible_mod`, `SMAnchor.signs_invisible_of_cast_eq_zero`, `SMAnchor.neg_form_isometry_iff`): every
  natural number is `(a² − ab + b²) + (c² − cd + d²)`, a sum of two norms from `ℤ[ω]`
  (`SMAnchor.sum_two_eisenstein_norms`). So for every `n > 0`, every `p` and every `k` there is a matrix `P` over `ℤ[ω]`
  with `Pᴴ P ≡ diag(1, …, 1, −1, …, −1)` modulo `n`, with `p` plus and `2k` minus signs, and `det P = (n − 1)^k`
  (`SMAnchor.signs_invisible_mod`). In a ring where `n = 0`, such as `ℤ[ω]/n`, the two forms are then the same form in
  other coordinates (`SMAnchor.signs_invisible_of_cast_eq_zero`). A form and its negative have the same isometries
  (`SMAnchor.neg_form_isometry_iff`), and in an odd number of variables one of the two has an even number of minus
  signs.
- **A ruler hides the larger group** (`SMAnchor.ruler_invisible`, `SMAnchor.ruler_invisible_iff`,
  `SMAnchor.ruler_invisible_self_iff`, `SMAnchor.ruler_invisible_quotient`, `SMAnchor.gauge_ruler_invisible`,
  `SMAnchor.gauge_matter_ruler_invisible`, `SMAnchor.finite_gauge_in_disguise`): let `G` act on sets `X` and `S`, on `S`
  transitively, and let `K` be the stabiliser of `s₀ ∈ S`, all the elements of `G` that fix it. Every `K`-invariant
  function `f` on `X` is `x ↦ F(x, s₀)` for exactly one `G`-invariant function `F` on `X × S`, namely
  `F(x, g s₀) = f(g⁻¹ x)`. For another subgroup `K` of `G` this sentence, for functions with values in a set of at least
  two elements, is true exactly when the stabiliser of `s₀` moves no point of `X` out of its orbit under `K`
  (`SMAnchor.ruler_invisible_iff`). So a smaller group that fixes `s₀` will do exactly when it has the same orbits on
  `X` as the stabiliser. On `X = G`, moved by multiplication from the left, no smaller group will do
  (`SMAnchor.ruler_invisible_self_iff`). With a ruler of its own every subgroup `K` will do: take the cosets `gK` for
  `S` and the coset `K` for `s₀` (`SMAnchor.ruler_invisible_quotient`). The first statement also holds on a lattice,
  where the links take values in `G`, every site carries a point of `S`, and a gauge transformation is one element of
  `G` for each site: every function of the links that is gauge invariant for the stabiliser of `s₀` is, with `s₀` at
  every site, the value of exactly one gauge-invariant function of links and site values
  (`SMAnchor.gauge_ruler_invisible`; with matter fields, `SMAnchor.gauge_matter_ruler_invisible`). If that stabiliser is
  finite, this is a one-to-one correspondence between the gauge-invariant functions of links and site values for `G` and
  the functions of the links alone that are gauge invariant for a finite group (`SMAnchor.finite_gauge_in_disguise`).
- **Rotation orders** (`SMAnchor.totient_le_two_iff`, `SMAnchor.units_card_le_two_iff`): `φ(n) ≤ 2` exactly for
  `n = 1, 2, 3, 4, 6`, so `ℤ/n` has only the automorphisms `±1` exactly then.
- **Roots of unity in a quadratic field** (`SMAnchor.order_of_primitiveRoot`, `SMAnchor.quadratic_roots_of_unity`,
  `SMAnchor.lockRational_quadratic`): a field of degree 2 over `ℚ` has a primitive `n`-th root of unity only for
  `n = 1, 2, 3, 4, 6`; for `n = 3, 6` it contains `√−3`, for `n = 4` it contains `√−1`.
- **The lock test** (`SMAnchor.lockRational_six_iff`, `SMAnchor.lockRational_two`): in characteristic zero a lock of
  order 6 is made of rational points exactly when the field contains `√−3`, that is, over a quadratic field, exactly
  for `ℚ(√−3)`; a lock of order 2, as for `Sp(n)·U(1)`, always is.
- **Hypercharge from anomalies** (`SMAnchor.hypercharge_unique`, `SMAnchor.sm_anomaly_free`): for rational hypercharges
  of the fields `Q, u^c, d^c, L, e^c` of one family, the anomalies `SU(3)²U(1)`, `SU(2)²U(1)`, gravitational and `U(1)³`
  vanish only for the Standard Model's hypercharges up to scale (and the exchange `u^c ↔ d^c`), or for
  `Y_Q = Y_L = Y_e = 0`, `Y_d = −Y_u`: a neutral `e^c` and the fourteen-fermion content below. With a right-handed
  neutrino (`SMAnchor.hypercharge_not_unique`) every `aY + b(B − L)` solves them.
- **Rational charges need no gravity** (`SMAnchor.hypercharge_unique_rat`, `SMAnchor.grav_of_gauge_rat`,
  `SMAnchor.gauge_not_grav_real`): without `ν^c`, for rational hypercharges, the three gauge anomalies alone give the
  same answer, and the gravitational anomaly follows. The substitution `v = (3Y_Q − s/2)/Y_e`, `w = (3Y_Q + s/2)/Y_e`,
  `s = Y_u − Y_d`, turns the cubic into `v³ + w³ = 1`, and Fermat's last theorem for cubes (Mathlib's
  `fermatLastTheoremThree`, proved in `ℤ[ω]`) leaves `v = 0` or `w = 0`. Over `ℝ` the gravitational anomaly is not
  implied: `Y_e = 54^{1/3}` with `Y_Q = 1` solves the gauge anomalies and not it.
- **With a right-handed neutrino** (`SMAnchor.anomaly_planes`, `SMAnchor.lock_hypercharge_free`): the rational solutions
  of the four anomaly equations for `Q, u^c, d^c, L, e^c, ν^c` are exactly three planes: the charges `aY + b(B − L)`,
  the same with `u^c ↔ d^c`, and the plane `Y_Q = Y_L = 0`, `Y_d = −Y_u`, `Y_ν = −Y_e`. With `x = 2Y_u + Y_d`,
  `y = Y_u + 2Y_d`, `z = Y_e`, `w = Y_ν`, the linear equations give `x + y + z + w = 0`, and then the cubic is
  `x³ + y³ + z³ + w³ = 3(x + y)(x + z)(x + w)`. On the first plane, for integers `a, b`, the lock acts trivially on all
  six multiplets exactly when `6 ∣ a + 2b − 1`: `(1, 0)`, the Standard Model, passes, and so does `(6k − 1, 1)` for
  every integer `k`.
- **The smallest consistent matter** (`SMAnchor.weyl_ge_fourteen`, `SMAnchor.weyl_ge_fifteen`,
  `SMAnchor.exotic_fourteen`, `SMAnchor.smFamily_consistent`): take a fermion content made of colour singlets and
  triplets and weak singlets and doublets, anomaly-free (including Witten's `SU(2)` anomaly), with no gauge-invariant
  mass term, and with `SU(3)`, `SU(2)` and `U(1)` all acting. It has at least fourteen Weyl fermions, and the only
  content with fourteen is `(3,2)₀ + (3̄,1)_y + (3̄,1)_{−y} + (1,2)₀`, `y ≠ 0`, or its colour mirror (`3` and `3̄`
  exchanged). If a part of the lock (`Z₂`, `Z₃` or `Z₆`) acts trivially, it has at least fifteen, and the only content
  with fifteen is one family of the Standard Model, `Q + u^c + d^c + L + e^c` with the hypercharges up to scale, or its
  colour mirror.
- **The smallest charges, for any number of families** (`SMAnchor.lock_smallest_charges`,
  `SMAnchor.lock_part_smaller_charges`): let the hypercharges differ from family to family, and take a content without
  multiplets `(3,1)` and `(3̄,2)` that is anomaly-free (including Witten's `SU(2)` anomaly) and on which the lock of six
  acts trivially. If no value of `6Y` is larger than `6` in size, every `(3,2)` has `6Y = 1`, and of the `(3̄,1)` as
  many as there are `(3,2)` have `−4` and as many have `2`. If there are as many `(1,2)` as `(3,2)`, each of them has
  `−3`, and if there are as many `(1,1)` as `(3,2)`, each of them has `6`. So for any number of families, each with the
  five kinds `Q, u^c, d^c, L, e^c`, the largest `|6Y|` is at least `6`, and when it is `6` every family has the observed
  hypercharges. With a part of the lock this fails: with the part of order three two families can have all `|6Y| ≤ 3`,
  and with the part of order two three families can have all `|6Y| ≤ 2`, both without a gauge-invariant mass term.
- **The smallest matter in antisymmetric powers, and the fewest force carriers** (`SMAnchor.wedge_anomaly`,
  `SMAnchor.wedge_anomaly_succ`, `SMAnchor.wedge_anomaly_compl`, `SMAnchor.wedge_gravity`,
  `SMAnchor.wedgeAnomaly_sum_cubes`, `SMAnchor.antisymmetric_matter`, `SMAnchor.antisymmetric_matter_attained`,
  `SMAnchor.fewest_carriers`, `SMAnchor.wedge_content`): for `n ≥ 3` and `h₁ + … + hₙ = 0` the sum of `(∑_{i ∈ S} hᵢ)³`
  over the sets `S` of `k` indices is `C(n−1, k−1) − 3 C(n−2, k−2) + 2 C(n−3, k−3)` times `∑ hᵢ³` (a binomial with a
  negative lower entry is `0`; for `k ≥ 1` the factor is also `2 C(n−3, k−1) − C(n−2, k−1)`), and it changes sign under
  `k ↦ n − k`, as its coefficient does (`SMAnchor.wedge_coefficient_compl`); this is the cubic anomaly of `Λᵏ ℂⁿ`. For
  `SU(n)` with any `n`, take `c_k` left-handed multiplets in `Λᵏ ℂⁿ`, `1 ≤ k ≤ n − 1`, with vanishing cubic anomaly and
  with `c_k ≠ c_{n−k}` for some `k`. Then there are at least fifteen Weyl fermions, and exactly fifteen only for `n = 5`
  with one `Λ²` and one `Λ⁴`, or one `Λ¹` and one `Λ³` (`SMAnchor.antisymmetric_matter`). With `ℂ⁵ = ℂ³ ⊕ ℂ²` and
  `6Y = diag(−2, −2, −2, 3, 3)` the first has exactly the weights of one Standard Model family
  (`SMAnchor.wedge_content`). For `p + q = 5` the dimension `p² + q² − 1` of `S(U(p) × U(q))` is least, `12`, exactly
  for `{p, q} = {2, 3}` (`SMAnchor.fewest_carriers`).
- **Fifteen states from fractions** (`SMAnchor.fraction_packets`, `SMAnchor.fifteen_le_fraction_packets`,
  `SMAnchor.fraction_packets_attained`, `SMAnchor.fraction_packets_bound_needed`, `SMAnchor.cutCharges_two_blocks`): for
  coprime `0 < p ≤ q` let the integer `m(p, q)` be the number of left-handed minus right-handed packets of `q` states
  with charge `p/q`. If `∑ q m · (p/q) = 0` and `∑ q m · (p/q)³ = 0` and `m` is not zero everywhere, then
  `∑ q |m| ≥ 15`. Up to an overall sign there are exactly two solutions with `15`: `m = 1, −1, 1, −1, 1` at the charges
  `1, 1/2, 1/3, 2/3, 1/6`, the hypercharges of one Standard Model family, and `m = 1, 3, −1, −1` at `1, 1/2, 1/4, 3/4`
  (`SMAnchor.fraction_packets`). They are the numbers `hᵢ + hⱼ` (`i < j`) and `−hᵢ` for
  `h = (−1/3, −1/3, −1/3, 1/2, 1/2)` and for `h = (1/4, 1/4, 1/4, 1/4, −1)` (`SMAnchor.cutCharges_two_blocks`). With
  charges up to `3/2` eleven states are enough (`SMAnchor.fraction_packets_bound_needed`).
- **Fifteen states from pieces with a slope** (`SMAnchor.smallest_pieces`, `SMAnchor.low_pieces`,
  `SMAnchor.pieces_charge`, `SMAnchor.pieces_charge_balanced`, `SMAnchor.upward_arrows_never_balance`): let finitely
  many pieces have ranks `nⱼ ≥ 1` and degrees `0 ≤ dⱼ ≤ nⱼ`, whole numbers, with pairwise different slopes `dⱼ/nⱼ`. An
  *arrow* from piece `j` to piece `k` stands for `nⱼ nₖ` states of charge `dₖ/nₖ − dⱼ/nⱼ`, and `m(j, k) = −m(k, j)` is
  the number of its left-handed minus right-handed copies. Suppose that the cubic anomaly of `SU(nⱼ)` vanishes at every
  piece with `nⱼ ≥ 3`, the mixed anomaly of `SU(nⱼ)` and the charge at every piece with `nⱼ ≥ 2`, and the sum of all
  charges, and that some piece with `nⱼ ≥ 3` has matter. Then `∑ nⱼ ≥ 7`. For `∑ nⱼ = 7` the pieces are
  `(n, d) = (1, 0)`, `(1, 1)`, `(2, 1)` and either `(3, 1)` or `(3, 2)`, and the matter is `|u|` copies of one Standard
  Model family or of its mirror image, with a whole number `u ≠ 0` that nothing fixes; the doublet may be the arrow from
  `(1, 0)` to `(2, 1)` or the one from `(2, 1)` to `(1, 1)`, and only the sum of the two numbers is fixed. Pieces of
  ranks one and two alone carry no balanced one-handed matter (`SMAnchor.low_pieces`). On the four pieces with `(3, 1)`,
  give each piece a rational charge and each arrow the difference of the charges at its ends. For one family the mixed
  anomalies with `SU(3)` and `SU(2)` vanish exactly when the charges are, up to a shift and a factor, the slopes
  (`SMAnchor.pieces_charge`), and for the slopes the sums of the charges and of their cubes vanish
  (`SMAnchor.pieces_charge_balanced`). If every arrow that has copies leads to a larger slope and no number of copies is
  negative, the sum of the charges vanishes only without copies (`SMAnchor.upward_arrows_never_balance`).
- **Pieces that balance in full** (`SMAnchor.balanced_pieces`): take the pieces and arrows of the item before, and ask
  that they *balance in full*: `∑ⱼ m(k, j) nⱼ = 0` and `∑ⱼ m(k, j) dⱼ = 0` at every piece `k`, whatever its rank. If
  there is any arrow, that is, if some `m(j, k)` is not zero, then `∑ nⱼ ≥ 7`. For `∑ nⱼ = 7` the pieces are the ones of
  the item before, and one whole number `u ≠ 0`, which nothing fixes, gives all the numbers of copies: `|u|` copies of
  one Standard Model family without a right-handed neutrino, or of its mirror image, each with one pair of Higgs-like
  doublets, `(1,2)_{1/2}` and `(1,2)_{−1/2}`.
- **The fewest pieces that close up** (`SMAnchor.markov_factor_le`, `SMAnchor.fewest_pieces_close`,
  `SMAnchor.closed_pieces_threefold`, `SMAnchor.family_closes_with_three`, `SMAnchor.neutrino_family_closes_with_two`,
  `SMAnchor.copies_from_closing`, `SMAnchor.six_pieces_one_copy`): give every piece `j` a pair of whole numbers
  `(pⱼ, qⱼ)`, its *charge* (not to be mixed up with the charge of an arrow), and let the numbers of arrows be
  `m(j, k) = pⱼ qₖ − qⱼ pₖ`. A charge `v = (p, q)` *shears* the plane by `x ↦ x + (p x₁ − q x₀) v`; with a factor `s`
  before the bracket it is a shear of *strength* `s`. Pieces, taken in some order, *close up exactly* if their shears,
  one after the other, bring every point back to its place. If pieces close up exactly and there is an arrow, there are
  at least four of them; if there are four, `3` divides every number of arrows, and no larger number does
  (`SMAnchor.fewest_pieces_close`). Suppose now that the pieces also balance in full, as in the item before, and that
  each is taken once. If there is an arrow, then `∑ nⱼ ≥ 7`, and for `∑ nⱼ = 7` the pieces carry one Standard Model
  family without a right-handed neutrino, or its mirror image, three times over, each copy with one pair of Higgs-like
  doublets (`SMAnchor.closed_pieces_threefold`). The charges `(−2, −3)`, `(1, 0)`, `(0, 3)`, `(−1, −3)` on the pieces
  `(1, 0)`, `(3, 1)`, `(2, 1)`, `(1, 1)` do this (`SMAnchor.family_closes_with_three`). The answer depends on the
  pieces. Take the piece `(1, 0)` twice, so that a right-handed neutrino can be an arrow between the two; two pieces
  then have the same slope, which the items before exclude. In this case two copies close up in a weaker sense, with one
  single shear left over, of strength `−4` (`SMAnchor.neutrino_family_closes_with_two`). The same holds for any number
  of copies `u`. The charges `(1, 0)`, `(0, u)`, `(−1, −u)`, `(−2, −u)` on the pieces `(3, 1)`, `(2, 1)`, `(1, 1)`,
  `(1, 0)`, in this order, give `u` copies of one family, and `(1, 0)`, `(0, u)`, `(−1, −u)`, `(−1, −u)`, `(−1, 0)` on
  `(3, 1)`, `(2, 1)`, `(1, 1)`, `(1, 0)`, `(1, 0)` give `u` copies with a right-handed neutrino. The product of the
  shears in this order, in which the last one acts first, has trace two, so that one single shear is left or nothing,
  only for `u = 0` and `u = 3` in the first case and only for `u = 0` and `u = 2` in the second
  (`SMAnchor.copies_from_closing`). The four pieces of one family and two more of slope `0`, with opposite charges, can
  close up exactly with a single copy; the arrows of the two come in mirror pairs (`SMAnchor.six_pieces_one_copy`). That
  three divides every number of arrows follows from remainders modulo three. That no larger number does comes from an
  old equation: `x² + y² + z² = u x y z` has solutions in positive whole numbers only for `u ≤ 3`
  (`SMAnchor.markov_factor_le`).
- **One kind of light** (`SMAnchor.light_count`, `SMAnchor.light_is_slope`, `SMAnchor.one_light_threefold`): let the
  numbers of arrows be `m(j, k) = pⱼ qₖ − qⱼ pₖ` as before. A force of the kind of light gives every piece `j` a
  rational number `xⱼ` and every arrow from `j` to `k` the charge `xₖ − xⱼ`. Where the arrows balance in number, these
  charges balance at the piece `k` exactly when `∑ⱼ m(k, j) nⱼ xⱼ = 0`. If there is an arrow, the lists `x` that meet
  this at every piece form a space with two dimensions less than there are pieces (`SMAnchor.light_count`). If the
  pieces balance in number, the constant lists are among them, and they give every arrow the charge `0`. The dimensions
  that remain without them are the *kinds of light*: as many as there are pieces, less three, so one for four pieces and
  two for five. For four pieces that balance in full, with an arrow and with at least two different slopes, the lists
  are `xⱼ = α + β dⱼ/nⱼ` with rational `α` and `β`: the only light is the slope, which for the pieces of one family is
  the hypercharge (`SMAnchor.light_is_slope`). If pieces, each taken once, close up exactly and there is an arrow, the
  space has at least two dimensions, and if it has exactly two, `3` divides every number of arrows, and no larger number
  does (`SMAnchor.one_light_threefold`).
- **The pieces of one family as directions modulo three** (`SMAnchor.family_directions`, `SMAnchor.family_shears_close`,
  `SMAnchor.three_le_copies`): call two pairs of whole numbers the same direction modulo `u` if they agree modulo `u` up
  to sign. The pieces `(1, 0)`, `(3, 1)`, `(2, 1)`, `(1, 1)` are pairwise different modulo `u`, and every pair of
  coprime numbers is the same direction as one of them, for `u = 3` and for no other `u > 0`
  (`SMAnchor.family_directions`). Shears of strength `u` along these four directions themselves, the maps
  `x ↦ x + u (p x₁ − q x₀) v`, first along `(1, 0)`, then along `(3, 1)`, `(2, 1)` and `(1, 1)`, bring every point back
  to its place exactly for `u = 0` and `u = 3`; the same holds for `(1, 0)`, `(2, 1)`, `(3, 2)`, `(1, 1)`, the pieces of
  the mirror image (`SMAnchor.family_shears_close`). If finitely many pieces `(nⱼ, dⱼ)` with `nⱼ ≥ 1` and coprime
  entries are pairwise different modulo `u > 0`, balance in full and have at least one arrow, then `u ≥ 3`
  (`SMAnchor.three_le_copies`).
- **The triangle behind the up-type masses** (`SMAnchor.trace_two_iff_shear`, `SMAnchor.closed_triangle_threefold`,
  `SMAnchor.up_quark_triangle`, `SMAnchor.triangle_and_one_more_shear`, `SMAnchor.triangle_against_the_arrows`,
  `SMAnchor.triangle_ranks`, `SMAnchor.triangle_two_equal_pieces`, `SMAnchor.triangle_unequal_pieces`): a 2×2 table of
  whole numbers with determinant one has trace two exactly when it is a single shear, of some strength along some
  direction, or moves nothing (`SMAnchor.trace_two_iff_shear`). Let the numbers of arrows be `m(j, k) = pⱼ qₖ − qⱼ pₖ`
  as before, and let `x`, `y`, `z > 0` arrows run from a first piece to a second, from there to a third and from there
  back to the first. If the product of the three shears in this order, in which the last one acts first, has trace two,
  then `3` divides `x`, `y` and `z`, and no larger number divides all three (`SMAnchor.closed_triangle_threefold`). Now
  let `u > 0` left-handed quark doublets run from the piece `i` to the piece `c`, `h` Higgs-like doublets from `c` to
  `b` and `u` right-handed up-type quarks from `b` to `i`. The product of the shears of `i`, `c`, `b` has trace two
  exactly for `u = 3` with `h = 3` or `h = 6` (`SMAnchor.up_quark_triangle`), and exactly then one further shear, or
  none, undoes it (`SMAnchor.triangle_and_one_more_shear`). In the order `i`, `b`, `c`, with `h ≥ 0`, no further shear
  undoes it (`SMAnchor.triangle_against_the_arrows`). If the trace is two and the arrows between the three pieces also
  balance in number at each of them, the ranks of `i`, `c`, `b` are in the proportion `1 : 1 : 1` for `h = 3` and
  `2 : 1 : 1` for `h = 6` (`SMAnchor.triangle_ranks`). The three depends on how the quarks are shared. Let `y > 0`
  right-handed quarks come from each of two pieces of the same charge, with `2y` quark doublets and `h` Higgs-like
  doublets to each of the two: the trace is two exactly for `y = 2`, so for four copies, with `h = 2` or `h = 6`
  (`SMAnchor.triangle_two_equal_pieces`). With the charges `(1, 0)`, `(1, n)`, `(−1, 2 − n)`, `(−1, −2)` it is two for
  every `n`; here `n` quark doublets run from the first piece to the second, and `n − 2` and `2` right-handed quarks
  from the last two to the first (`SMAnchor.triangle_unequal_pieces`).
- **The triangle as all the breaks outside infinity** (`SMAnchor.triangle_fits_iff`,
  `SMAnchor.plain_breaks_one_or_three`): `SMAnchor.FitsInfinity` says of a 2×2 table of whole numbers that its trace is
  `−1`, `0` or `1`, or that the table, or minus the table, is a single shear of strength `−n` with `n ≥ 0`. Take the
  three pieces of the item before, with `u > 0` and with any whole number `h` of arrows from `c` to `b`, counted as
  negative if they run from `b` to `c`. The product of the shears of `i`, `c`, `b` meets this condition exactly for
  `u = 1` with `−1 ≤ h ≤ 2`, for `u = 2` with `h = 2` and for `u = 3` with `h = 3` or `h = 6`, and in the order `i`,
  `b`, `c` exactly for the same pairs with `−h` in place of `h` (`SMAnchor.triangle_fits_iff`). If each of the three
  charges is a pair of coprime numbers, only `u = 1` and `u = 3` are left, for any `h` and in either order, and both
  occur (`SMAnchor.plain_breaks_one_or_three`).
- **Shears without a relation that generate a group of finite index** (`SMAnchor.family_finite_index_iff`,
  `SMAnchor.triangle_shears_free_iff`, `SMAnchor.finite_index_free_iff`,
  `SMAnchor.up_quark_triangle_finite_index_free_iff`, `SMAnchor.two_directions_iff`): take the grid of whole-number
  combinations of the charges of the pieces of rank three and two, with `u > 0` arrows from the first to the second. In
  this grid the four pieces of one family have, up to sign, the directions `(1, 0)`, `(0, 1)`, `(1, 1)`, `(2, 1)`, and
  each shears with strength `u`. Let `D` be the first two of these directions together with one of the last two or both.
  The shears of strength `u` along `D` generate a subgroup of finite index in `SL₂(ℤ)`, the group of the 2×2 tables of
  whole numbers with determinant one, exactly for `u ≤ 3` (`SMAnchor.family_finite_index_iff`). The three shears of
  strength `u` along `(1, 0)`, `(0, 1)` and `(r, 1)`, with `r = 1` or `r = 2`, satisfy no relation, so that they
  generate a free group, exactly for `u ≥ 3` (`SMAnchor.triangle_shears_free_iff`). Both together hold exactly for
  `u = 3` (`SMAnchor.finite_index_free_iff`), and so they do for the shears of `i`, `c`, `b` in the grid of all
  whole-number charges, whatever the charges are, if each of the `u` copies has `r` Higgs-like doublets
  (`SMAnchor.up_quark_triangle_finite_index_free_iff`). For `(1, 0)` and `(0, 1)` alone both together hold exactly for
  `u = 2` (`SMAnchor.two_directions_iff`).
- **Pieces as the breaks of one equation** (`SMAnchor.equation_breaks`, `SMAnchor.breaks_count`,
  `SMAnchor.four_equal_breaks_iff`, `SMAnchor.family_from_equation_iff`): let `A` and `B` be polynomials in `t` with
  complex coefficients and without a common root, of degree at most `4n` and `6n`, and let `A³ − B²` have degree exactly
  `12n`, with `n > 0`. Then `A³ − B²` has at least `2n + 2` different roots (`SMAnchor.equation_breaks`). At these
  values of `t` and at no others the curve `y² = x³ − 3 A x + 2 B` has a double point. Call them the *breaks* of the
  equation, and the multiplicity of the root the *strength* of the break. The strengths add up to `12n`, so to twelve if
  there are only four breaks (`SMAnchor.breaks_count`). An equation with exactly four breaks of the same strength `u`
  exists for `u = 3` and for no other `u` (`SMAnchor.four_equal_breaks_iff`). Now give the pieces `(1, 0)`, `(3, 1)`,
  `(2, 1)`, `(1, 1)` of one family charges for which every piece balances in number and in slope and `u > 0` arrows run
  from the second to the third, and let a charge that is `g` times a pair of coprime numbers have strength `g²`. Such
  charges, and an equation with four breaks of these strengths, exist exactly for `u = 3, 9, 15, …`, the odd multiples
  of three (`SMAnchor.family_from_equation_iff`).
- **One full turn has room for at most three copies** (`SMAnchor.one_turn_triangle`, `SMAnchor.one_turn_at_most_three`,
  `SMAnchor.three_copies_fill_one_turn`, `SMAnchor.four_pieces_one_turn`, `SMAnchor.shared_quarks_six_copies`,
  `SMAnchor.four_copies_other_doublets`, `SMAnchor.against_the_arrows_five_copies`, `SMAnchor.two_turns_five_copies`): a
  shear turns every direction of the plane the same way round by less than half a turn, or leaves it alone, and
  `SMAnchor.fullTurns` counts how often a direction comes full circle under the shears of a list of pieces. Suppose that
  the pieces of a list close up exactly and turn no direction more than once full circle. If three of them are met in
  the order `i`, `j`, `k`, with any other pieces before, between and after them, and `x`, `y`, `z` arrows run from `i`
  to `j`, from `j` to `k` and from `k` to `i`, then `x y z ≤ x² + y² + z²` (`SMAnchor.one_turn_triangle`). For `u > 0`
  copies with `r u` Higgs-like doublets, `r = 1`, `2` or `3`, this gives `u ≤ 3` (`SMAnchor.one_turn_at_most_three`). If
  three copies with trace two sit on the last three pieces of the list, no arrow runs between any two of the others
  (`SMAnchor.three_copies_fill_one_turn`). At most four pieces never turn a direction more than once full circle
  (`SMAnchor.four_pieces_one_turn`), so the pieces of `SMAnchor.family_closes_with_three` meet these demands and three
  copies are reached. The conditions matter. With three right-handed quarks on each of two different pieces, four pieces
  of strengths `1`, `1`, `1` and `9` close up exactly with six copies (`SMAnchor.shared_quarks_six_copies`). Twelve
  pieces with coprime charges close up exactly with four copies and sixteen Higgs-like doublets, and six pieces of
  strengths `4`, `4`, `1`, `1`, `1` and `1` with four copies and two Higgs-like doublets, both in the order `i`, `c`,
  `b` (`SMAnchor.four_copies_other_doublets`). Twelve pieces with coprime charges close up exactly with five copies
  whose three pieces are met in the order `i`, `b`, `c` (`SMAnchor.against_the_arrows_five_copies`). And twenty-four
  pieces with coprime charges close up exactly with five copies met in the order `i`, `c`, `b`
  (`SMAnchor.two_turns_five_copies`).
- **Everything in alike copies** (`SMAnchor.alike_copies_trace`, `SMAnchor.copies_divide_squares`,
  `SMAnchor.alike_copies_close`, `SMAnchor.alike_copies_own_grid`, `SMAnchor.alike_copies_left_over`,
  `SMAnchor.alike_breaks_at_most_five`, `SMAnchor.three_or_more_is_three`, `SMAnchor.equal_breaks_iff`): let there be
  any number of pieces with any charges, and let every number of arrows be `N` times a whole number,
  `m(j, k) = N a(j, k)`. Let `S` be the sum of the squares `a(j, k)²` over all pairs of pieces in a list. The product of
  the shears along the list has the trace `2 − N² S`, up to a multiple of `N³` (`SMAnchor.alike_copies_trace`). So if
  the trace is two and `N ≠ 0`, `N` divides `S` (`SMAnchor.copies_divide_squares`), and for `N ≥ 3` the trace lies in
  the range from `−2` to `2` exactly when the product is one single shear or moves nothing
  (`SMAnchor.alike_copies_close`). The grid of the whole-number combinations of the charges is spanned by two charges
  with a multiple of `N` arrows between them, and in the coordinates of this grid each piece shears with this multiple
  as its strength (`SMAnchor.alike_copies_own_grid`). If one single shear along a pair of coprime numbers is left over,
  `N` divides its strength in this grid as well (`SMAnchor.alike_copies_left_over`). Equations and breaks are those of
  the item before the last. If every break of an equation has strength `N` or more, then `N ≤ 5`, and `N ≤ 3` if the
  strengths add up to twelve (`SMAnchor.alike_breaks_at_most_five`). If they add up to twelve and each of them is three
  or more, there are exactly four breaks, each of strength three (`SMAnchor.three_or_more_is_three`). An equation whose
  breaks all have the same strength `N` exists exactly for `N = 1`, `2`, `3`, `4` and `5`, and with strengths that add
  up to twelve exactly for `N = 1`, `2` and `3` (`SMAnchor.equal_breaks_iff`).
- **A whole family on all the breaks outside infinity** (`SMAnchor.family_closes_in_any_order`,
  `SMAnchor.family_fits_iff`): let `u > 0` be the number of copies, and take four versions of one family: the charges
  `(1, 0)`, `(0, u)`, `(−1, −u)`, `(−2, −u)` without a right-handed neutrino and `(1, 0)`, `(0, u)`, `(−1, −u)`,
  `(−1, −u)`, `(−1, 0)` with one, as in `SMAnchor.copies_from_closing`; `(1, 0)`, `(0, u)`, `(−1, −u)`, `(−1, 0)` for
  the left-right symmetric family; and `(1, 0)`, `(0, u)`, `(−2, −u)`, `(−2, −u)`, `(1, 0)` for the family with leptons
  as a fourth colour. An order of the pieces in which the product of their shears has trace two exists only for `u = 3`
  in the first version, only for `u = 2` in the second and for no `u` in the last two
  (`SMAnchor.family_closes_in_any_order`). An order in which the product meets the condition `SMAnchor.FitsInfinity`
  exists exactly for `u = 1` and `u = 3` in the first version, for `u = 1` and `u = 2` in the second, for `u = 1` in the
  third and for no `u` in the last (`SMAnchor.family_fits_iff`).
- **Twelve for every full turn** (`SMAnchor.strengths_count_turns`, `SMAnchor.strengths_in_every_grid`,
  `SMAnchor.one_turn_iff_twelve`, `SMAnchor.twelve_at_most_three`, `SMAnchor.turns_need_pieces`): let a piece whose
  charge is `g` times a pair of coprime numbers have the strength `g²`, and let going once round the pieces of a list
  leave nothing. Then the strengths add up to twelve times the number of full turns, whichever direction is followed
  (`SMAnchor.strengths_count_turns`). So no direction is turned more than once full circle exactly when the strengths
  add up to twelve or less (`SMAnchor.one_turn_iff_twelve`), and a list without zero charges that makes `t` full turns
  has at least `2t + 2` pieces, unless it is empty (`SMAnchor.turns_need_pieces`). If the strengths add up to twelve,
  the limit `u ≤ 3` of `SMAnchor.one_turn_at_most_three` holds under its other conditions
  (`SMAnchor.twelve_at_most_three`). Let shears of strength zero or more close up exactly, and let each of them keep a
  smaller grid and be a shear of strength zero or more in its coordinates too. Then the strengths there add up to the
  same number (`SMAnchor.strengths_in_every_grid`).
- **Everything in alike copies, for any pieces that close up** (`SMAnchor.alike_copies_limit`,
  `SMAnchor.alike_copies_iff`, `SMAnchor.alike_copies_least_strength`): let every number of arrows between the pieces of
  a list be a multiple of `N`, and let one of them not be zero. Let the pieces close up exactly, by themselves or with
  one more shear of strength `s ≥ 0` along a pair of coprime numbers, and let `S` be the sum of their strengths and `s`.
  Then `N ≤ 5` and `N (S + 12) ≤ 6 S`. For `S = 12` this leaves `N ≤ 3`, and for `N = 3` there are then exactly four
  breaks: the pieces with a charge other than zero, and the further shear if `s > 0` (`SMAnchor.alike_copies_limit`).
  Lists of pieces that close up exactly, have an arrow and have every number of arrows divisible by `N` exist exactly
  for `N = 1`, `2`, `3`, `4` and `5`, and with strengths that add up to twelve exactly for `N = 1`, `2` and `3`
  (`SMAnchor.alike_copies_iff`). For `N = 4` the least sum of the strengths is twenty-four, and for `N = 5` it is sixty
  (`SMAnchor.alike_copies_least_strength`).
- **Four pieces that close up exactly** (`SMAnchor.four_pieces_all_joined`, `SMAnchor.four_ranks_threefold`,
  `SMAnchor.one_more_piece_closes`, `SMAnchor.three_ranks_threefold`, `SMAnchor.smallest_on_every_piece`,
  `SMAnchor.other_ranks_on_every_piece`): let going once round four pieces leave nothing, and let an arrow run between
  two of them. Then the number of arrows between any two different pieces is a multiple of three but not of nine, and so
  not zero (`SMAnchor.four_pieces_all_joined`). Let the pieces have any whole numbers `nⱼ` as ranks, and let the arrows
  balance in number, `∑ⱼ m(k, j) nⱼ = 0`, at two pieces `k`. Then exactly one of the four ranks is a multiple of three,
  or all four are (`SMAnchor.four_ranks_threefold`). If besides every rank is at least one and two of them are at least
  two, the ranks add up to seven or more, and to seven only for `3, 2, 1, 1` in some order
  (`SMAnchor.smallest_on_every_piece`). The ranks `3, 1, 1, 1` occur (`SMAnchor.other_ranks_on_every_piece`), and
  `3, 2, 1, 1` occur with three arrows between the pieces of rank three and two (`SMAnchor.family_closes_with_three`)
  and with six (`SMAnchor.other_ranks_on_every_piece`). If three pieces leave at most one single shear and an arrow runs
  between two of them, one more piece closes them up exactly (`SMAnchor.one_more_piece_closes`), and if the arrows
  balance in number at two of the three, then all three ranks are multiples of three or none is
  (`SMAnchor.three_ranks_threefold`).
- **Small lists of four pieces that close up exactly** (`SMAnchor.ranks_fix_arrows`, `SMAnchor.lists_below_ten_branes`,
  `SMAnchor.fewest_matter_fields`, `SMAnchor.equal_copies_are_three`, `SMAnchor.five_pieces_never_close`): let going
  once round four pieces with the charges `vⱼ` leave nothing, let an arrow run between two of them, and let
  `∑ⱼ nⱼ vⱼ = 0` for their ranks `nⱼ`, read as numbers of like *branes* (the objects of string theory on which forces
  live). Let `m(j, k)` be the number of arrows from `j` to `k`, and `S = ∑ⱼ nⱼ²` the number of carriers of force. If no
  rank is zero, there is a sign `s = ±1` with `m(0, 1) (n₀ n₁ + s n₂ n₃) = S`, `m(1, 2) (n₁ n₂ − s n₀ n₃) = S`,
  `m(2, 3) = s m(0, 1)` and `m(0, 3) = s m(1, 2)`, and the balance gives the other two numbers of arrows
  (`SMAnchor.ranks_fix_arrows`). Let every rank be at least one, and let the number `M` of matter fields be the sum of
  `|m(j, k)| nⱼ nₖ` over all pairs of pieces. Then the list is that of three copies of one family, or of its mirror
  image, with `M = 57`; or the ranks are `3, 1, 1, 1` in some order, with `M = 60`; or they are `3, 2, 1, 1` in some
  order, with `M = 165`; or there are at least ten branes, `S ≥ 30` and `M ≥ 114` (`SMAnchor.lists_below_ten_branes`).
  So `M ≥ 57`, and `M < 60` only for the first list (`SMAnchor.fewest_matter_fields`). If `|m(i, j)| = |m(i, k)|` for
  three different pieces, whatever the ranks are, both are three (`SMAnchor.equal_copies_are_three`). Five pieces with
  charges other than zero never close up exactly (`SMAnchor.five_pieces_never_close`).
- **Light beside a strong force on pieces that close up exactly** (`SMAnchor.light_needs_three_stacks`,
  `SMAnchor.smallest_with_light_and_force`, `SMAnchor.two_like_branes_are_enough`,
  `SMAnchor.fewest_branes_with_light_and_force`): where a Higgs field takes a value, branes of different pieces bind
  into new ones. A way to bind is a list of stacks. The stack `b` holds `μ_b ≥ 1` like branes, each made of `x_b(j)`
  branes of the piece `j`, not all of them zero, with `∑_b μ_b x_b(j) = nⱼ`, and each has the charge
  `w_b = ∑ⱼ x_b(j) vⱼ` (`SMAnchor.Binding`). A strong force of `N` or more colours is left if `μ_b ≥ N` for a stack `b`
  from which no arrows are left to any stack, that is, if the pairing of `w_b` with the charge of every stack is zero.
  Light is left if there are whole numbers `l_b`, not all equal, with `∑_b l_b μ_b w_b = 0`. If `∑ⱼ nⱼ vⱼ = 0`, light is
  left and one of the charges `w_b` is not zero, there are at least three stacks (`SMAnchor.light_needs_three_stacks`).
  Let four pieces close up exactly, with an arrow and with `∑ⱼ nⱼ vⱼ = 0`, and let a way to bind leave a strong force of
  three or more colours and either light or at least three stacks. Then the list is that of three copies of one family,
  or of its mirror image, or it has more than seven branes, `S > 15` and `M > 57`, and if no rank is zero it has at
  least ten branes, `S ≥ 30` and `M ≥ 114` (`SMAnchor.smallest_with_light_and_force`). The last bounds hold for two or
  more colours too if no two stacks consist of single branes of the same piece (`SMAnchor.two_like_branes_are_enough`).
  With three or more colours, for any number of occupied pieces with charges other than zero, the list is the same or
  has more than seven branes (`SMAnchor.fewest_branes_with_light_and_force`).
- **The same without the closing, and the limits** (`SMAnchor.light_and_force_without_closing`,
  `SMAnchor.families_leave_light`, `SMAnchor.any_number_of_families_leaves_light`,
  `SMAnchor.three_families_close_with_light`, `SMAnchor.one_fact_alone`, `SMAnchor.empty_piece_and_two_like_branes`,
  `SMAnchor.six_pieces_with_light_and_force`, `SMAnchor.open_list_with_light_and_force`): let arrows run between any two
  of four occupied pieces with at most seven branes and `∑ⱼ nⱼ vⱼ = 0`. Let a way to bind in which no two stacks consist
  of single branes of the same piece leave a strong force of three or more colours and light. Then the pieces can be
  called `a`, `b`, `c`, `d` with the ranks `3, 2, 1, 1`, and for some `u ≠ 0` and `h` the numbers of arrows are
  `m(a, b) = m(c, a) = m(d, a) = u`, `m(b, c) = h`, `m(b, d) = 3u − h` and `m(d, c) = 3u − 2h`. The stacks are three
  branes `a`, one brane `b + c` and one `b + d`, and the charges `U` and `D` of the arrows from the first stack to the
  second and to the third satisfy `h U = −(3u − h) D` (`SMAnchor.light_and_force_without_closing`). For `h = u` these
  are `u` copies of one family. They occur for every `u ≠ 0` (`SMAnchor.any_number_of_families_leaves_light`), they can
  bind in this way, and it is the only way that leaves both; then as many arrows run one way as back between any two
  stacks (`SMAnchor.families_leave_light`). For `u = 3` they can close up (`SMAnchor.three_families_close_with_light`).
  Four examples show what the conditions do. The ranks `3, 1, 1, 1` can leave the strong force or light, not both, and
  light beside two like branes if like branes may part (`SMAnchor.one_fact_alone`). The ranks `0, 2, 2, 2` can leave
  light beside two colours, with `M = 36` (`SMAnchor.empty_piece_and_two_like_branes`). Six pieces can leave light
  beside three colours with `M = 34`, and beside two with `M = 27` (`SMAnchor.six_pieces_with_light_and_force`). And the
  ranks `3, 1, 1, 1` can leave light beside three colours with `M = 20` if one further shear is needed to close up
  (`SMAnchor.open_list_with_light_and_force`).
- **The lock on four pieces that balance** (`SMAnchor.closing_common_divisor`, `SMAnchor.full_lock`,
  `SMAnchor.closing_locks_light`, `SMAnchor.no_lock_without_the_condition`,
  `SMAnchor.light_charges_count_opposite_matter`): let a list of any number of pieces close up exactly, and take out one
  of them. If a whole number divides the numbers of arrows between any two of the others, it divides the numbers of
  arrows between the one taken out and the others too (`SMAnchor.closing_common_divisor`). Now let four pieces with the
  charges `vⱼ` and the ranks `nⱼ` have an arrow and balance in number, `∑ⱼ nⱼ vⱼ = 0`. Let light give them whole numbers
  `lⱼ` and have no anomaly, `∑ⱼ lⱼ nⱼ vⱼ = 0`, and let only `±1` divide all differences of the `lⱼ`. A *string* from `i`
  to `j` has the charge `lⱼ − lᵢ`. Something built from strings, with `Nⱼ` more ends than starts on the piece `j`, has
  `∑ⱼ Nⱼ = 0` and the charge `∑ⱼ Nⱼ lⱼ`. It is called *free* if every rank `nⱼ` divides `Nⱼ`, as when it feels none of
  the forces `SU(nⱼ)`. Suppose that for each piece, whatever divides all arrows between the three others divides its own
  arrows too. Then the charges of free things are exactly the common multiples of the four ranks (`SMAnchor.full_lock`).
  For `3, 2, 1, 1` this is a lock of order six. The condition holds if the four pieces close up exactly
  (`SMAnchor.closing_locks_light`). Without the condition there may be no lock at all: with the ranks `3, 2, 1, 1` and
  arrows between any two pieces, something free can have the charge one (`SMAnchor.no_lock_without_the_condition`). If
  four pieces with ranks of at least one have an arrow and balance in number, there is a rational number `s` with
  `|lⱼ − lᵢ| = s |m(k, r)| nₖ nᵣ` for any two pieces `i`, `j` and the two others `k`, `r`
  (`SMAnchor.light_charges_count_opposite_matter`).
- **The group that the pieces of one family leave** (`SMAnchor.family_light_charges`,
  `SMAnchor.family_forces_are_sm_group`, `SMAnchor.family_matter_is_standard`, `SMAnchor.disturbances_spare_the_group`,
  `SMAnchor.bound_forces_are_strong_and_light`): let four pieces `a`, `b`, `c`, `d` carry `u` copies of one family
  (`SMAnchor.CarriesFamilies`). If `u ≠ 0` and light has no anomaly, there is a whole number `k` such that light charges
  the arrows from `a` to `b`, `c` to `a`, `d` to `a`, `b` to `c`, `b` to `d` and `d` to `c` with `k`, `−4k`, `2k`, `3k`,
  `−3k` and `6k`, and the charges of free things are exactly the multiples of `6k` (`SMAnchor.family_light_charges`).
  The forces on the pieces are `U(3) × U(2) × U(1) × U(1)`. Say that an element of them with the determinants `δᵢ` on
  the pieces has *no anomaly* if `∏ᵢ δᵢ^{m(i, j)} = 1` for every piece `j` (`SMAnchor.NoAnomaly`). There is an
  isomorphism of topological groups from `U(1) × S(U(2) × U(3)) × U(1) × U(1)` onto the forces, the same for every `u`
  (`SMAnchor.familyForces`). In its coordinates `z`, `(B, A)`, `ζ`, `ω` the elements without an anomaly are those with
  `ζ^u = 1` and `ω^u = 1` (`SMAnchor.family_forces_are_sm_group`). The phase `z`, common to all branes, acts on no
  matter field, and `S(U(2) × U(3))` acts on the six kinds of arrows as on the fields of one family with a pair of
  Higgs-like doublets (`SMAnchor.family_matter_is_standard`). For whole numbers `wᵢ` that leave this phase and light
  alone, `3w₀ + 2w₁ + w₂ + w₃ = 0` and `2w₁ + 4w₂ − 2w₃ = 0`, the product `∏ᵢ δᵢ^{wᵢ}` is `ζ^{w₀} ω^{w₁}`
  (`SMAnchor.disturbances_spare_the_group`). Where each of the two branes `b` is bound to one of the branes `c` and `d`,
  the forces are `U(3) × U(1) × U(1)`, and what has no anomaly is a common phase, `U(3)`, and one phase whose `u`-th
  power is one (`SMAnchor.bound_forces_are_strong_and_light`).
- **Pieces with images in a mirror** (`SMAnchor.mirrored_pieces_close`, `SMAnchor.mirrored_sets_twist`,
  `SMAnchor.mirror_needs_three_pairs`, `SMAnchor.mirror_needs_six_places`, `SMAnchor.mirrored_force_needs_ten_branes`):
  call a table `R` of whole numbers with `R² = 1` and determinant `−1` a *mirror* (`SMAnchor.IsMirror`; it stands for an
  orientifold, a reflection of the hidden space), and give each piece with the charge `v` an image with the charge `Rv`
  (this is not the mirror image of a family). Go round the pieces in some order, and then round their images in the
  reverse order. Pieces and images together close up exactly if and only if going round the pieces alone gives `1` or
  `−1` (`SMAnchor.mirrored_pieces_close`). So they still do after all pieces are sheared along a direction that the
  mirror reverses. Such a shear also keeps the strengths of the pieces, the arrows among them and what each piece and
  its image bring to the balance, and changes only the arrows between pieces and images and those from the mirror plane
  (`SMAnchor.mirrored_sets_twist`). If there is at least one piece and no charge is zero, there are then at least three
  pieces, and if there are three, two arrows run between any two of them (`SMAnchor.mirror_needs_three_pairs`). Now let
  a set of pieces with charges other than zero have an arrow and close up exactly, and let the mirror only reorder its
  charges. Then it has at least six pieces, images included (`SMAnchor.mirror_needs_six_places`). If moreover every
  piece has at least one brane and as many as its image, and some piece with three or more branes is not its own image,
  there are at least ten branes, images included (`SMAnchor.mirrored_force_needs_ten_branes`).
- **Families on pieces with images** (`SMAnchor.mirrored_families_two_or_four`,
  `SMAnchor.mirrored_two_and_four_families`, `SMAnchor.mirrored_three_families_with_an_empty_piece`,
  `SMAnchor.mirrored_two_families`, `SMAnchor.mirrored_three_families_alone`, `SMAnchor.mirrored_three_families`,
  `SMAnchor.mirrored_any_number_of_families`, `SMAnchor.mirrored_any_number_on_three_stacks`,
  `SMAnchor.mirrored_four_places`, `SMAnchor.five_branes_and_their_images`): with images the balance asks that the
  charges of all branes and images add up to four times a charge `o`, that of the mirror plane, which the reflection
  leaves in place. If `t` arrows run from the image of a stack to the stack and `s` from `o` to it, `(t + s)/2` of the
  `t` count as antisymmetric tensors and `(t − s)/2` as symmetric ones (*sextets* for three branes). Let just three
  stacks (pieces with branes), of `3`, `2` and `1` branes, close up exactly with their images and balance. Then the net
  number `u` of quark doublets is even. Suppose there are no colour sextets. If `u` up antiquarks run from the single
  brane, or `u` from its image, `u` is `0`, `±2` or `±4`, and if the up antiquarks are `u` antisymmetric tensors, `u` is
  `0` (`SMAnchor.mirrored_families_two_or_four`). Two and four families of the Standard Model both occur, and four can
  come without any other matter (`SMAnchor.mirrored_two_and_four_families`). With an empty piece and its image besides,
  three occur too (`SMAnchor.mirrored_three_families_with_an_empty_piece`). Stacks of `3`, `2`, `1` and `1` branes can
  carry every number of families, besides fields in pairs of opposite charge or without charge
  (`SMAnchor.mirrored_any_number_of_families`), and so can stacks of `3`, `3` and `1` branes, with one brane of the
  second stack apart from the other two (`SMAnchor.mirrored_any_number_on_three_stacks`). For three families the matter
  on these three stacks is that of a known model (`SMAnchor.mirrored_three_families`). A stack of three, a single brane,
  their images and a stack of two that is its own image can carry two families and no other matter if there is also one
  empty piece (`SMAnchor.mirrored_two_families`), and three families and no other matter if there are three
  (`SMAnchor.mirrored_three_families_alone`). With one empty piece, a stack of five, its image and a single brane can
  carry three families of `SU(5)` (`SMAnchor.mirrored_four_places`). Stacks of `3`, `1` and `1` branes with images can
  leave light beside a strong force of three colours whose matter can be heavy, and no weak force
  (`SMAnchor.five_branes_and_their_images`). All these sets close up exactly and balance.
- **Any number of families on more than four pieces** (`SMAnchor.closed_sets_twist`,
  `SMAnchor.further_pieces_close_any_set`, `SMAnchor.balance_and_light_give_families`,
  `SMAnchor.net_families_leave_light`, `SMAnchor.any_number_of_families_on_eight_pieces`,
  `SMAnchor.seven_branes_or_nine`, `SMAnchor.other_numbers_need_nine_branes`, `SMAnchor.seven_branes_with_empty_pieces`,
  `SMAnchor.nine_branes_are_enough`): write `⟨v, w⟩ = v₀ w₁ − v₁ w₀`, so that `m(j, k) = ⟨vⱼ, vₖ⟩`. Let two sets of
  pieces close up exactly when one goes round the first and then round the second, and let going round the second alone
  give `1` or `−1`. Then they still do after all charges of the second set are sheared along a direction `e`, by
  `vₖ ↦ vₖ + c ⟨vₖ, e⟩ e`. The strengths of the pieces and the arrows within each set stay the same, and `m(j, k)` grows
  by `c ⟨vⱼ, e⟩ ⟨vₖ, e⟩` for `j` in the first set and `k` in the second (`SMAnchor.closed_sets_twist`). To any set of
  pieces further ones with charges other than zero can be added so that the whole closes up exactly
  (`SMAnchor.further_pieces_close_any_set`). So the four pieces with `3`, `2`, `1` and `1` branes that carry `u` copies
  of one family can be closed up by further pieces for every `u` other than zero
  (`SMAnchor.seven_branes_with_empty_pieces`). Now let a piece `a` hold three branes, a piece `b` two and every other
  piece one, and give them the hypercharges `−1`, `0` and `3` or `−3`, in sixths. If the pieces balance in number and
  the hypercharge has no anomaly, the net numbers of quark doublets, up antiquarks, down antiquarks, lepton doublets and
  positrons are all equal to `u = m(a, b)` (`SMAnchor.balance_and_light_give_families`), and for `u ≠ 0` a way to bind
  leaves light beside a strong force of three colours (`SMAnchor.net_families_leave_light`). For every whole number `u`
  there are eight such pieces with charges other than zero and the ranks `3, 1, 1, 1, 2, 1, 1, 1` that close up exactly,
  each half of four by itself, balance and carry `u` families (`SMAnchor.any_number_of_families_on_eight_pieces`). Let
  any number of pieces, none of them empty and none with the charge zero, close up exactly and balance, and let one hold
  at least three branes and another at least two. Then there are seven branes and `S = 15`, or at least nine branes and
  `S ≥ 17`; and if on seven branes a way to bind leaves light beside a strong force of three colours whose matter can be
  heavy, the pieces carry three copies of one family, or of its mirror image (`SMAnchor.seven_branes_or_nine`). So if
  the pieces carry `u` families in the sense above, then `|u| = 3` with seven branes and no arrow between pieces of like
  hypercharge, or there are at least nine branes (`SMAnchor.other_numbers_need_nine_branes`). Six such pieces, with nine
  branes, can carry any number of families from one to seven, with at least as many arrows between single branes of like
  hypercharge, and one family with `M = 35` (`SMAnchor.nine_branes_are_enough`).
- **The threefold charge among four pieces, and demands that do not notice the twist**
  (`SMAnchor.closing_needs_threefold_charge`, `SMAnchor.families_are_the_threefold_charge`,
  `SMAnchor.coprime_charges_prime_to_six`, `SMAnchor.twist_blind_rules_set_no_limit`,
  `SMAnchor.twist_blind_rules_allow_all_or_none`): call a charge coprime if its two numbers have no common factor. If
  four pieces close up exactly, in the order given, and there is an arrow between two of them, then one charge is three
  times a coprime one and the other three are coprime (`SMAnchor.closing_needs_threefold_charge`). If the four are
  stacks of `3`, `2`, `1` and `1` branes that carry `u` copies of one family, in the sense of
  `SMAnchor.CarriesFamilies`, and `u` is not zero, then `|u| = 3`, and `|u|` is the greatest common divisor of one of
  the charges (`SMAnchor.families_are_the_threefold_charge`). For a whole number `u` other than zero there are four
  coprime charges with which such stacks carry `u` copies exactly if `u` is prime to six
  (`SMAnchor.coprime_charges_prime_to_six`). Nothing is asked there about closing up. Now let two sets of pieces close
  up exactly when one goes round the first and then round the second, and let going round the second alone give `1` or
  `−1`. Let a demand on the charges of the second set stay true when all of them are sheared along a direction `e`, by
  any amount, and let it hold. If `⟨vᵢ, e⟩ ≠ 0` for a piece `i` of the first set and `⟨vⱼ, e⟩ ≠ 0` for a piece `j` of
  the second, then for every `N` the second set can be changed so that the whole still closes up exactly, the demand
  still holds and `|m(i, j)| > N` (`SMAnchor.twist_blind_rules_set_no_limit`). Last, take the eight charges `(1, −2)`,
  `(0, 3)`, `(−1, −1)`, `(−2, 1)`, `(1, u − 2)`, `(−3, 9 − 3u)`, `(2, 2u − 7)` and `(−1, 5 − u)`, which carry `u`
  families and with which `SMAnchor.any_number_of_families_on_eight_pieces` is proved. Let a demand on eight charges
  stay true when the last four are twisted against the first four, that is, sheared along any direction and by any
  amount, as long as each half closes up exactly by itself. If the demand holds for these charges with one whole number
  `u`, it holds for them with any other (`SMAnchor.twist_blind_rules_allow_all_or_none`).
- **The round trip as a braid of three strands** (`SMAnchor.trivial_table_iff`, `SMAnchor.same_braid_iff`,
  `SMAnchor.piece_is_one_braid`, `SMAnchor.closing_is_full_twists`, `SMAnchor.closing_loops_wind_evenly`,
  `SMAnchor.odd_families_give_three_loops`, `SMAnchor.loops_of_few_families`): a braid of three strands is a word in the
  crossing `a` of the first two strands, the crossing `b` of the last two and their reverses, with the one rule
  `aba = bab`. A reversed crossing always counts as minus one. Let `a` act on the charges as a piece with the charge
  `(1, 0)` does and `b` as a piece with the charge `(0, 1)`. One full twist is `(ab)³`. A braid leaves every charge
  unchanged exactly when it is an even number of full twists, in either direction or none at all
  (`SMAnchor.trivial_table_iff`), and two braids are the same as soon as they act alike on the charges and have equally
  many crossings (`SMAnchor.same_braid_iff`). For every charge `(p, q)` there is exactly one braid that acts as the
  piece does and has `gcd(p, q)²` crossings, and it has the form `v a^(gcd(p, q)²) v⁻¹` for a braid `v`
  (`SMAnchor.piece_is_one_braid`). A list of pieces closes up exactly if and only if the braids of its pieces, one after
  the other, make up an even number of full twists (`SMAnchor.closing_is_full_twists`). In that case the strengths add
  up to `12 t` for a whole number `t` that is not negative, the braid is `2 t` full twists, every strand ends at the
  place where it started, and every two strands cross `4 t` times (`SMAnchor.closing_loops_wind_evenly`). If four stacks
  carry `u` families in the sense of `SMAnchor.CarriesFamilies` and `u` is odd, every strand of the round trip that
  takes the stacks in the order of that definition ends where it started, whatever the charges are. For `u = 2` there
  are charges with which this fails (`SMAnchor.odd_families_give_three_loops`). The four pieces with the charges
  `(1, 0)`, `(0, u)`, `(−1, −u)` and `(−2, −u)` carry `u` families, and for every `u` every strand of the round trip
  that takes them in this order ends where it started. The three pairs of strands cross 2, 2 and 0 times for `u = 1`, 2,
  6 and 2 times for `u = 2`, and 4, 4 and 4 times for `u = 3` (`SMAnchor.loops_of_few_families`).
- **The number of families between two limits** (`SMAnchor.matter_differs_iff`,
  `SMAnchor.three_families_from_both_sides`, `SMAnchor.stack_rule_gives_three`, `SMAnchor.stack_rule_iff`): say that a
  table of complex numbers can be made real if all its entries become real when its rows and columns are multiplied by
  suitable numbers of absolute value one. Every unitary `n × n` table can be made real for `n ≤ 2`, and for every
  `n ≥ 3` there is one that cannot (`SMAnchor.matter_differs_iff`). Let pieces close up exactly, with strengths that add
  up to twelve and with an arrow between two of them. Let all numbers of arrows be multiples of `N`, and let there be a
  unitary `N × N` table that cannot be made real. Then `N = 3`, and exactly four of the pieces have a charge other than
  zero (`SMAnchor.three_families_from_both_sides`). The whole rule for the stacks (`SMAnchor.StackRule`) asks in
  addition that every piece has a charge other than zero and holds a brane, that the charges of all branes add up to
  zero, and that the branes can bind, like branes parting only to bind, so that light is left beside a strong force of
  two or more colours whose matter can be heavy. Whenever pieces obey it, there are four of them and `N` is three, and
  if they hold fewer than ten branes they carry three families, or three copies of the mirror image, in the sense of
  `SMAnchor.CarriesFamilies` (`SMAnchor.stack_rule_gives_three`). There are pieces that obey it for `N = 3` and for no
  other `N` (`SMAnchor.stack_rule_iff`).
- **The quarks as a curve and a point on it** (`SMAnchor.three_families_give_a_curve_and_a_point`,
  `SMAnchor.such_a_curve_can_be_elliptic`, `SMAnchor.antimatter_has_the_same_curve`,
  `SMAnchor.antimatter_is_the_opposite_point`, `SMAnchor.curve_and_point_know_everything`,
  `SMAnchor.matter_is_like_antimatter_iff`, `SMAnchor.alike_iff_mixing_can_be_made_real`,
  `SMAnchor.curve_knows_everything_iff`): let `A` and `B` be Hermitian `n × n` tables of complex numbers. Call the
  function `det (z + x A + y B)` of three complex numbers their plane curve (`SMAnchor.massCurve`), and say that two
  pairs of tables agree up to the basis if one unitary table turns both tables of the first pair into those of the
  second (`SMAnchor.SameUpToBasis`). Let `w = tr (A²) tr (B²) / 2 − tr (A² B²)` (`SMAnchor.evenNumber`) and
  `v = det (A B − B A)` (`SMAnchor.oddNumber`). If `n = 3` and both traces are zero, there are numbers `r`, `s`, `t`,
  `k`, `l`, `m` and `p` such that the plane curve is `z³ + (r x² + s x y + t y²) z + k x³ + l x² y + m x y² + p y³`, and
  `X = w`, `Y = v / 2` solve the equation `Y² = X³ + a₂ X² + a₄ X + a₆` of `SMAnchor.pointCurve`, whose coefficients are
  fixed polynomials in these seven numbers (`SMAnchor.three_families_give_a_curve_and_a_point`). There are two such
  tables for which this equation describes an elliptic curve and `v ≠ 0` (`SMAnchor.such_a_curve_can_be_elliptic`). The
  complex conjugate tables have the same plane curve, for every `n` (`SMAnchor.antimatter_has_the_same_curve`). For
  `n = 3` they have the same `w` and `−v` in place of `v`, and `w` is real and `v` is `i` times a real number
  (`SMAnchor.antimatter_is_the_opposite_point`). For `n = 3` two pairs of Hermitian tables agree up to the basis if and
  only if they have the same plane curve, the same `w` and the same `v` (`SMAnchor.curve_and_point_know_everything`),
  and a pair agrees with its complex conjugate up to the basis if and only if `v = 0`
  (`SMAnchor.matter_is_like_antimatter_iff`). For every `n` let `A` be diagonal with different real entries, and let
  `B = V D V†` with a unitary `V` and a diagonal `D` with different real entries. This pair agrees with its complex
  conjugate up to the basis if and only if `V` can be made real by phases for its rows and columns
  (`SMAnchor.alike_iff_mixing_can_be_made_real`). That any two pairs of Hermitian `n × n` tables with the same plane
  curve agree up to the basis holds if and only if `n ≤ 2` (`SMAnchor.curve_knows_everything_iff`).
- **The masses that the four stacks allow** (`SMAnchor.masses_on_four_stacks`, `SMAnchor.neutrino_mass_on_four_stacks`,
  `SMAnchor.higgs_fields_stay_apart`, `SMAnchor.outside_effect_leaves_two_charges`): give a string from the stack `i` to
  the stack `j` the charge one under `i` and minus one under `j`, and take the four stacks of
  `SMAnchor.CarriesFamilies`. The charges of `Q`, `u^c` and one further string add up to zero just when that string runs
  from the weak stack to the first single one, those of `Q`, `d^c` and a string just when it runs from the weak stack to
  the second single one, and those of `L`, `e^c` and a string just when it runs from the first single stack to the weak
  one. In every product of strings whose charges add up to zero, as many strings start at the strong stack and end
  elsewhere as the other way round. The charges of two `L` and two further strings add up to zero just when both further
  ones run from the second single stack to the weak one (`SMAnchor.neutrino_mass_on_four_stacks`). If such a product
  consists only of the two Higgs strings and of these strings run backwards, each of the two occurs as often forwards as
  backwards, and no single further string makes up for the charges of one of each (`SMAnchor.higgs_fields_stay_apart`).
  One Higgs string of each kind together have the same charges as `L`, `e^c` and the second Higgs string together. Give
  every stack a number, and a string the number of the stack where it starts less that of the stack where it ends. The
  sum for one Higgs string of each kind is zero just when this number of every string is a multiple of the number of
  quarks less antiquarks plus a multiple of the hypercharge (`SMAnchor.outside_effect_leaves_two_charges`).
- **Doublets left over** (`SMAnchor.doublets_left_over`): let the charges of all branes of some stacks add up to zero,
  and let `N` arrows run from the stack `a` to the stack `b`. Multiply the number of arrows from `b` to every stack
  other than `a` by the number of branes of that stack, and count arrows that arrive at `b` as negative. The sum is `N`
  times the number of branes of `a`. Two strings that start at `b` and end elsewhere, together with one further string,
  never have the charge zero.
- **Families that stand alone, with images** (`SMAnchor.own_image_even`, `SMAnchor.never_three_without_empty_pieces`,
  `SMAnchor.two_families_without_empty_pieces`): let pieces close up exactly, one of which stands alone while all others
  come in pairs of a piece and its image in a mirror. Then the number of arrows between the one that stands alone and
  any charge is even (`SMAnchor.own_image_even`). Now let every stack have an image of its own, a stack `a` three
  branes, a stack `b` two and every further stack at least one, and let them close up exactly and balance, with a
  hypercharge that has no anomaly. Let there be no colour sextets and no triplets of the weak force, let every string
  between `a` and `b` or its image have the hypercharge of a quark doublet, and let every string between `a` and a
  further stack or its image be an antiquark with the hypercharge of a down or an up antiquark. Nothing is asked of the
  strings from `a` to its own image that are not sextets, which can be down antiquarks. Then the number of quark
  doublets, those that run the other way taken off, is not three, and if `b` has no hypercharge and all further stacks
  have odd numbers of branes, it is even (`SMAnchor.never_three_without_empty_pieces`). Two families with right-handed
  neutrinos and no other matter fit on a stack of three, three single branes, their images and a stack of two that is
  its own image (`SMAnchor.two_families_without_empty_pieces`).
- **Masses for every known particle, and for every further one** (`SMAnchor.equal_numbers_of_charge`,
  `SMAnchor.families_leave_light_doublets`, `SMAnchor.odd_families_leave_a_massless_quark`,
  `SMAnchor.three_families_with_every_mass`, `SMAnchor.two_families_with_every_mass`,
  `SMAnchor.three_families_every_piece_filled`): take a square table of complex numbers, give every row and every column
  a charge, and let an entry differ from zero only if the two charges add up to zero. If the determinant is not zero,
  then for every `x` as many rows have the charge `x` as columns have the charge `-x`
  (`SMAnchor.equal_numbers_of_charge`). Now let the charges of all branes of some stacks add up to zero, and let `N ≠ 0`
  arrows run from a stack of three branes to a stack `b`. Take all strings from `b` to other stacks but the first, each
  as often as the other stack has branes, with the charge `1` if they start at `b` and `-1` if they end there. Leave out
  some for which those that start less those that end are at most `|N|` in number. If the rest are the rows and also the
  columns of such a table, its determinant is zero (`SMAnchor.families_leave_light_doublets`). Next let stacks come with
  their images in a mirror, without colour sextets, and let the number of arrows from the strong stack to a second stack
  and to its image, those that run the other way taken off, be odd. Let the triplets of colour be the rows of such a
  table and the antitriplets its columns, with their charges under the strong stack. There an antisymmetric tensor is an
  antitriplet with the charge `2` and its partner a triplet with the charge `-2`. Then the determinant is zero
  (`SMAnchor.odd_families_leave_a_massless_quark`). The other statements are examples. On the stacks of
  `SMAnchor.mirrored_three_families_alone` the charges of a quark doublet, an up antiquark and a string from the single
  brane to the weak stack add up to zero. So do those of a quark doublet, a down antiquark and the complex conjugate of
  the same string, and those of a lepton doublet, a positron and this conjugate
  (`SMAnchor.three_families_with_every_mass`). The same holds for two families, on stacks that close up exactly with
  their images and balance with one empty piece (`SMAnchor.two_families_with_every_mass`). And there are twenty pieces,
  images included and none of them empty, that close up exactly, balance and carry three families. Two of them are their
  own images, the weak stack and one more, and all others beside the strong stack and the leptons come in pairs of
  single branes with opposite charges and equal hypercharges. For each pair there is a third stack of the same
  hypercharge with arrows to it (`SMAnchor.three_families_every_piece_filled`).
- **The smallest set that closes up exactly, with its images added** (`SMAnchor.four_pieces_with_images`): let four
  pieces close up exactly by themselves, take their images in any mirror, and let `a` and `b` be two of the four. If no
  arrows run between `a` and its image, the arrows from `a` to `b` and from `a` to the image of `b`, counted with their
  signs, add up to a multiple of six. If moreover `b` is its own image, the number of arrows from `a` to `b` is zero,
  three or six, signs left aside.
- **Three stacks and one further place** (`SMAnchor.three_stacks_carry_families`,
  `SMAnchor.three_stacks_and_one_empty_place`, `SMAnchor.six_places_allow_one_and_two`,
  `SMAnchor.three_stacks_with_more_places`, `SMAnchor.hypercharge_alone_iff`): let `R` be a mirror, `a` a stack of three
  branes with the hypercharge `-1`, in sixths, `b` a stack of two with the hypercharge `0` that is its own image, and
  `c` a single brane. Either `c` or its image has the hypercharge `3`; call its charge `v`. Images have the opposite
  hypercharge. Let hypercharge have no anomaly, and let `N ≠ 0` arrows run from `a` to `b` and `N` from the brane with
  the charge `v` to `a` (`SMAnchor.ThreeStacks`). Then `v` is the charge of `a` less that of `b`. With a mirror plane
  whose charge is that of `a` and its image taken together, the stacks balance, there are no colour sextets, and there
  are `N` down antiquarks, `N` lepton doublets and `N` positrons, those of the opposite kind taken off
  (`SMAnchor.three_stacks_carry_families`). For `N > 0` there are such stacks among four pieces that close up exactly by
  themselves if and only if `N = 3` (`SMAnchor.three_stacks_and_one_empty_place`). Among six pieces that close up
  exactly by themselves there are such stacks with `N = 1` and with `N = 2` (`SMAnchor.six_places_allow_one_and_two`),
  and for every `N` there is a number of pieces for which such a set exists (`SMAnchor.three_stacks_with_more_places`).
  Last, give stacks of three, two and one branes any charges, and take the whole-number combinations of their abelian
  charges that are zero on every stack that is its own image and have no anomaly. They are the multiples of hypercharge
  if and only if hypercharge has no anomaly, the first stack differs from its image and the second is its own image
  (`SMAnchor.hypercharge_alone_iff`).
- **The fewest branes** (`SMAnchor.fewest_branes_three_copies`, `SMAnchor.one_light_iff_weak_stack`,
  `SMAnchor.fewest_branes_three_families`, `SMAnchor.fewest_branes_occur`, `SMAnchor.copies_with_more_places`): let `R`
  be a mirror and take a stack of `n ≥ 1` branes with the charge `v`, which is not its own image. Let `B` be a finite
  list of further branes that contains the image of each. Give every brane a whole number, `e₀` to those of the stack
  and `e b` to the others, not all zero, and the opposite one to the image, such that the charges times these numbers
  add up to zero. Let no arrows run between the stack and its image, let some arrow run between it and a further brane,
  and let the arrows between it and the branes with `e b = t` cancel for every `t` (`SMAnchor.LightAndHeavyQuarks`). Now
  let four pieces close up exactly, let `v` be the charge of one of them, and let every brane in `B` have the charge of
  a piece or of the image of a piece, with this sign (`SMAnchor.OnPieces`). Then `B` has at least four branes, and if it
  has four, exactly three arrows run between the stack and each of them, one way or the other, and the charges in `B`
  add up to zero (`SMAnchor.fewest_branes_three_copies`). If `B` has four branes, any two combinations of the abelian
  charges of the stacks without an anomaly are multiples of one another if and only if some brane in `B` has the charge
  of its image (`SMAnchor.one_light_iff_weak_stack`). For `n ≥ 3` there are at least ten branes, images included. If
  there are ten, if such combinations are multiples of one another and if every stack in `B` that is its own image has
  an even number of doublets, then `n = 3`, and the branes are the three stacks of `SMAnchor.ThreeStacks` with `N = 3`
  or `N = -3` (`SMAnchor.fewest_branes_three_families`). Such sets exist, and so do sets with ten branes where one of
  the last two demands fails (`SMAnchor.fewest_branes_occur`). For every `N ≠ 0` there are a number of places and a set
  on them that meets all demands, with four branes in `B` and `N` arrows between the stack and each of them, signs left
  aside (`SMAnchor.copies_with_more_places`).
- **No empty place** (`SMAnchor.mirror_on_four_places`, `SMAnchor.ten_branes_fill_all_places`,
  `SMAnchor.filled_places_occur`): let a mirror carry the charge of each of four pieces to that of one of them, up to
  the sign, let the pieces close up exactly, and let some arrow run between two of them. Then three arrows run between
  any two neighbours. The mirror keeps the charge of one piece, turns that of the opposite piece round and exchanges the
  other two, up to the sign, and between opposite pieces there are three arrows for one pair and six for the other
  (`SMAnchor.mirror_on_four_places`). Now take any finite number of pieces that close up exactly, and a stack of `n ≥ 3`
  branes and a list `B` as in the last item. Let the mirror exchange the pieces or keep them, up to signs. Let every
  brane lie on a piece, with its charge or the opposite one, let its image lie on the mirrored piece, and let every
  piece hold the stack, its image or a brane in `B` (`SMAnchor.FillsPlaces`). Then there are at least ten branes, images
  included. If there are ten, then `n = 3`, every stack in `B` that is its own image has an even number of doublets, and
  one of two things holds. Either there are four pieces, the stack and its image lie on the same one, the branes are the
  three stacks with `N = 3` or `N = -3`, and any two combinations of the abelian charges without an anomaly are
  multiples of one another. Or there are six pieces, the stack and its image lie on two of them, no brane in `B` lies on
  the piece of its image, and two arrows run between the stack and each brane in `B`, one way or the other. In this case
  not all combinations without an anomaly are multiples of one another, if branes on different pieces count as different
  stacks. And either the branes are the three stacks with `N = 2` or `N = -2`, and all these combinations are multiples
  of one another if branes with the same charge count as one stack, or the four branes in `B` have four different
  charges (`SMAnchor.ten_branes_fill_all_places`). All this occurs. On six pieces there is also such a set with twelve
  branes that contains the three stacks with `N = 1` (`SMAnchor.filled_places_occur`).
- **The equation behind ten branes** (`SMAnchor.four_breaks_one_equation`, `SMAnchor.four_breaks_iff`,
  `SMAnchor.real_equation_with_four_breaks`, `SMAnchor.six_breaks_can_be_moved`, `SMAnchor.ten_branes_on_an_equation`):
  let `A` and `B` be polynomials as in the item on pieces as the breaks of one equation, and let the equation break at
  just four values `z₀, …, z₃` of `t`, with the strengths `g₀², …, g₃²`. Then one `gᵢ` is `3` and the others are `1`,
  and there are complex numbers `α ≠ 0`, `β` and `m ≠ 0` such that `A(t) = (m (t − zᵢ)²)² (w⁴ + w)` and
  `B(t) = (m (t − zᵢ)²)³ (w⁶ + 3/2 w³ + 3/8)` for every `t ≠ zᵢ`, with `w = α/(t − zᵢ) + β`
  (`SMAnchor.four_breaks_one_equation`). Four different complex numbers are the breaks of such an equation, with the
  strengths `gⱼ²`, if and only if one `gᵢ` is `3`, the others are `1`, and the three numbers `1/(zⱼ − zᵢ)` with `j ≠ i`
  are the corners of an equilateral triangle (`SMAnchor.four_breaks_iff`). If `A` and `B` are real, complex conjugation
  keeps `zᵢ` and one more break and exchanges the other two (`SMAnchor.real_equation_with_four_breaks`). The strengths
  `4, 4, 1, 1, 1, 1` occur at `i, −i, u, −u, v, −v` whenever these are six different numbers. Also, for all `r` and `s`
  other than `0` and `1` with `r ≠ s` and `rs ≠ 1`, there is an equation with breaks `z₀, …, z₅` of these strengths for
  which `(z₀ − z₂)(z₁ − z₃) = r (z₀ − z₃)(z₁ − z₂)` and `(z₀ − z₄)(z₁ − z₅) = s (z₀ − z₅)(z₁ − z₄)`
  (`SMAnchor.six_breaks_can_be_moved`). Now let ten branes, images included, fill all places as in the last item, and
  let the places be the breaks of an equation in which a piece whose charge is `g` times a pair of coprime numbers has
  the strength `g²`. Then one of two things holds. Either the branes are the three stacks with `N = 3` or `N = −3`,
  there are four places, and their breaks lie as just said. Or two arrows run between the strong stack and each further
  brane, one way or the other, there are six places, two of them have a charge that is twice a pair of coprime numbers,
  and the charges of the other four are pairs of coprime numbers (`SMAnchor.ten_branes_on_an_equation`).
- **Nothing left to adjust** (`SMAnchor.nothing_to_adjust_iff`, `SMAnchor.nothing_to_adjust_gives_threes`,
  `SMAnchor.nothing_to_adjust_iff_three_families`, `SMAnchor.nothing_to_adjust_and_fewest_branes`,
  `SMAnchor.two_turns_allow_four_families`, `SMAnchor.shared_breaks_allow_one_and_two`): fix a list of strengths and
  take all equations of the last item that have breaks of these strengths, at places `z₀, z₁, …`, and no others. They
  can be adjusted if for some four of the places the double ratio `(zᵢ − zₖ)(zⱼ − zₗ) / ((zᵢ − zₗ)(zⱼ − zₖ))` takes
  infinitely many values among these equations (`SMAnchor.CanBeAdjusted`). Let the strengths be squares that add up to
  `12`, and let there be such an equation. Then the equations cannot be adjusted if and only if there are four places
  (`SMAnchor.nothing_to_adjust_iff`). Now let pieces, each met once, close up exactly, and let their places be all the
  breaks of an equation, where a piece whose charge is `g` times a pair of coprime numbers has the strength `g²`. Let
  the strengths add up to `12`, and let the equations with these strengths not be adjustable. Then the number of arrows
  between any two of the pieces is a multiple of three (`SMAnchor.nothing_to_adjust_gives_threes`). For `N > 0` the
  three stacks of `SMAnchor.ThreeStacks` lie on some such set of pieces if and only if `N = 3`
  (`SMAnchor.nothing_to_adjust_iff_three_families`). If the pieces are the places of the item on no empty place, the
  number of arrows between the strong stack and each further brane is a multiple of three, there are at least ten
  branes, images included, and ten branes are the three stacks with `N = 3` or `N = −3`
  (`SMAnchor.nothing_to_adjust_and_fewest_branes`). Two theorems mark the limits. Six pieces of strength four, with the
  sum `24`, can close up exactly and be the breaks of an equation that cannot be adjusted, and the three stacks with
  `N = 4` lie on them (`SMAnchor.two_turns_allow_four_families`). And if several pieces with charges along one line may
  share a break and their strengths are added up, twelve pieces that close up exactly can share the four breaks of the
  strengths `9, 1, 1, 1`, and so can six. The three stacks with `N = 1` lie on the twelve and those with `N = 2` on the
  six (`SMAnchor.shared_breaks_allow_one_and_two`).
- **One full turn with a mirror** (`SMAnchor.one_turn_with_mirror_at_most_three`,
  `SMAnchor.one_turn_with_mirror_occurs`, `SMAnchor.one_turn_mirror_and_mixing_iff`,
  `SMAnchor.five_families_without_a_demand`, `SMAnchor.three_families_with_simple_charges`,
  `SMAnchor.simple_charges_odd_families`): let the pieces `b, i₁, …, iₖ` close up exactly in this order, and let going
  once round them turn no direction full circle more than once. Let a mirror `R` carry the charge of `iⱼ` to that of
  `iₖ₊₁₋ⱼ` for every `j`, up to the sign (`SMAnchor.MirroredTrip`). Let the three stacks of `SMAnchor.ThreeStacks` have
  the charges of three of these pieces, the weak stack that of `b`, and let the piece of the single brane be neither
  that of the strong stack nor the one to which `R` carries it (`SMAnchor.StacksOnTrip`). Then `|N| ≤ 3`. If `|N| = 3`,
  then `R` carries the piece of the strong stack to itself and turns its charge round, or it does so with the piece of
  the single brane, or the image of the brane with the hypercharge `3` has the opposite charge of the strong stack. If
  besides arrows run between this image and the strong stack, in the same direction as between this brane and the strong
  stack, the first of the three holds (`SMAnchor.one_turn_with_mirror_at_most_three`). All of `N = 1`, `N = 2` and
  `N = 3` occur. For `N = 3` each of the three cases occurs. For `N = 1` and `N = 2` there are examples where `R` turns
  the charge of the strong stack round and carries neither this stack's piece nor that of the single brane to itself
  (`SMAnchor.one_turn_with_mirror_occurs`). For a natural number `N` there are such pieces with the three stacks and
  also a unitary table with `N` rows that cannot be made real if and only if `N = 3`
  (`SMAnchor.one_turn_mirror_and_mixing_iff`). The case `N = 5` occurs as soon as one demand is dropped: if two full
  turns are allowed, or if `R` has to give only the images of the three stacks, or if the single brane may have the
  piece to which `R` carries that of the strong stack (`SMAnchor.five_families_without_a_demand`). If the three stacks
  have coprime charges and `|N| = 3`, only the last of the three cases is possible
  (`SMAnchor.three_families_with_simple_charges`). Last, without any closing: for `N ≠ 0` the three stacks of
  `SMAnchor.ThreeStacks` can have coprime charges if and only if `N` is odd, and if besides no arrows are to run between
  the strong stack and its image, if and only if `|N| = 1` (`SMAnchor.simple_charges_odd_families`).
- **Two full turns with a mirror** (`SMAnchor.families_apart_from_image_iff`, `SMAnchor.fewest_places_apart_from_image`,
  `SMAnchor.two_turns_with_mirror_occurs`, `SMAnchor.families_limited_by_turns`): let the three stacks of
  `SMAnchor.ThreeStacks` have the charges of three pieces `b, i₁, …, iₖ` as in the last item (`SMAnchor.StacksOnTrip`),
  but let going once round turn no direction full circle more than `t` times. Let the mirror carry the piece of the
  strong stack to another piece, and let no arrows run between the two (`SMAnchor.ApartFromImage`). For `t = 1` such
  pieces with a natural number `N > 0` exist if and only if `N` is `1` or `2`, and for `t = 2` if and only if `N` is
  `1`, `2`, `3`, `4`, `6` or `12` (`SMAnchor.families_apart_from_image_iff`; sets for `t = 2` are in
  `SMAnchor.two_turns_with_mirror_occurs`). For every `t` and every whole number `N`, `N² ≤ 72 t²`
  (`SMAnchor.families_limited_by_turns`). Now let `N ≠ 0`. For `t = 1` there are at least six pieces, and if there are
  exactly six, `|N| = 2`. For `t = 2`, if the pieces make more than one full turn, there are at least eight. If there
  are exactly eight, `|N| = 3`, and of the charges of the strong and of the weak stack one is coprime and the other
  three times a coprime one (`SMAnchor.fewest_places_apart_from_image`). Both ways occur.
- **One strong stack for each family** (`SMAnchor.families_on_several_strong_stacks_iff`,
  `SMAnchor.strong_stacks_limited_by_turns`, `SMAnchor.strong_stacks_carry_families`,
  `SMAnchor.three_strong_stacks_on_one_turn`, `SMAnchor.four_families_with_leptons_as_a_fourth_colour`,
  `SMAnchor.quark_masses_keep_the_strong_stack`): let `b, i₁, …, iₖ` be pieces on a round trip as in the last two items,
  which a mirror `R` carries into itself and on which no direction is turned full circle more than `t` times. Let `s` be
  a set of `K ≥ 1` of the pieces `i₁, …, iₖ` and `c` one that is not in `s`, and let the charges of `b`, of `c` and of
  the pieces in `s` be pairs of coprime numbers. Let `R` keep the charge of `b`, and let it carry no piece in `s` to `c`
  or to a piece in `s`. Let no arrows run between a piece in `s` and its image, at least one from each piece in `s` to
  `b`, and as many from `v` to this piece, where `v` is the charge of `c` or its image under `R`. Let hypercharge have
  no anomaly, as in `SMAnchor.ThreeStacks` (all this is `SMAnchor.StrongStacksOnTrip`). Then all pieces in `s` have one
  charge `e`, their images have `-e`, and for a number `n`, which is `1`, or `2` with `K` even, `n` arrows run from each
  piece in `s` to `b`, and `n` from `v` and `n` from the image of `v` to each piece in `s`. From `v` to `b` run `K n`
  arrows and from the image of `v` to `v` twice as many (`SMAnchor.strong_stacks_carry_families`, where the balance of
  the charges is shown as well). For `t = 1`, `K ≤ 3` and `n = 1`; for `t = 2`, `K ≤ 8`; and for every `t`,
  `K ≤ 6 t − 2` (`SMAnchor.strong_stacks_limited_by_turns`). Such pieces with `N` arrows from the pieces in `s` to `b`,
  all counted together, exist for `t = 1` if and only if `N` is `1`, `2` or `3`, and for `t = 2` if and only if
  `1 ≤ N ≤ 8`, `N = 12` or `N = 16` (`SMAnchor.families_on_several_strong_stacks_iff`; sets for `t = 1` are in
  `SMAnchor.three_strong_stacks_on_one_turn`). Four pieces in `s` fit for `t = 1` if the demand on hypercharge is
  dropped and no arrows run between `b` and `v`. With a fourth brane on each piece in `s` hypercharge then has no
  anomaly again (`SMAnchor.four_families_with_leptons_as_a_fourth_colour`). And for `i` in `s` and any piece `j` whole
  numbers `m` and `n` with `eᵢ − eⱼ + m e_b + n e_c = 0` for the unit vectors exist if and only if `i = j`
  (`SMAnchor.quark_masses_keep_the_strong_stack`).
- **All stacks at one point** (`SMAnchor.families_at_one_point_with_mirror_iff`,
  `SMAnchor.families_filling_a_point_with_mirror_iff`, `SMAnchor.families_and_colours_filling_a_point_iff`,
  `SMAnchor.point_fits_on_one_turn`, `SMAnchor.strong_stacks_at_one_point`,
  `SMAnchor.strong_stacks_filling_a_point_with_mirror`, `SMAnchor.fourth_colour_filling_a_point_with_mirror`,
  `SMAnchor.stacks_without_mirror_carry_families`, `SMAnchor.stacks_filling_a_point`,
  `SMAnchor.further_colour_filling_a_point`, `SMAnchor.eight_families_with_a_further_colour`,
  `SMAnchor.four_families_at_one_point_without_mirror`, `SMAnchor.one_strong_stack_at_one_point`,
  `SMAnchor.families_on_one_strong_stack_at_one_point_iff`): let `b, i₁, …, iₘ` be pieces whose charges are pairs of
  coprime numbers. Let one trip round them be a shear by `k ≥ 1` steps along such a pair `d`, the other way than a
  single piece, and let the number of pieces and `k` be twelve together (`SMAnchor.AtOnePoint`). Let a mirror `R` keep
  the charge of `b` and carry `i₁, …, iₘ` into each other in the reverse order. Then `k` further pieces with pairs of
  coprime numbers can be put in so that the trip closes up, no direction is turned full circle more than once, and `R`
  carries the trip into itself (`SMAnchor.point_fits_on_one_turn`). Now let `s`, `K`, `c` and the arrows be as in the
  last item, on such a trip and not on a closed one. Then `K ≤ 3`, and one arrow runs from each piece in `s` to `b`
  (`SMAnchor.strong_stacks_at_one_point`). Such pieces with `N` arrows from the pieces in `s` to `b`, all counted
  together, exist if and only if `N` is `1`, `2` or `3` (`SMAnchor.families_at_one_point_with_mirror_iff`). For one
  strong stack `a` as in `SMAnchor.ThreeStacks`, which may have arrows to its image, and with `c` not on the place of
  the image of `a`, `|N|` is `1` or `3` if `N ≠ 0`, and both occur (`SMAnchor.one_strong_stack_at_one_point`,
  `SMAnchor.families_on_one_strong_stack_at_one_point_iff`). Next let every piece but `b` be `c`, one in `s` or an image
  of one of these, each met once (`SMAnchor.FilledWithMirror`, which does not ask for the sum twelve). Then the sum
  twelve follows, one arrow runs from each piece in `s` to `b`, and `K` is `2` or `3`
  (`SMAnchor.strong_stacks_filling_a_point_with_mirror`). If the demand on hypercharge is replaced by two others, that
  no arrows run between `b` and `c` and that `c` is not its own image, and if `k ≥ 1`, then `K` is `3` or `4`
  (`SMAnchor.fourth_colour_filling_a_point_with_mirror`). If besides no piece outside `s` is met between two pieces in
  `s` (`SMAnchor.SideBySide`), `K` is `3` both times. All these numbers occur
  (`SMAnchor.families_filling_a_point_with_mirror_iff`). Without a mirror let `v` and `w` be two more pieces and `n ≥ 1`
  and `m` whole numbers. Let at least one arrow run from each piece `i` in `s` to `b`, and as many from `v` and from `w`
  to `i`, and let `n` times the charges of the pieces in `s`, `m` times the charge of `b` and the charges of `v` and `w`
  add up to zero (`SMAnchor.StacksWithoutMirror`). If the charges of the pieces in `s` are pairs of coprime numbers,
  they are all the same, `m = 2`, and as many arrows run from `w` to `v` as from `b` to `w` less those from `b` to `v`
  (`SMAnchor.stacks_without_mirror_carry_families`, which also says when hypercharge has no anomaly). Let all charges be
  pairs of coprime numbers, let every piece but `b` be one in `s` or one of `v ≠ w`, each met once, and let the trip be
  a shear by `k` steps back (`SMAnchor.StacksFillPoint`). If as many arrows run between `v` and `w`, in either
  direction, as from the pieces in `s` to `b`, then one arrow runs from each piece in `s` to `b`, pieces and `k` are
  twelve together, and `(K, n)` is one of `(3, 3)`, `(2, 3)`, `(2, 4)`, `(8, 2)`, `(3, 1)` and `(8, 1)`
  (`SMAnchor.stacks_filling_a_point`). All six occur, and if no piece outside `s` is met between two pieces in `s`,
  exactly `(3, 3)` and `(3, 1)` (`SMAnchor.families_and_colours_filling_a_point_iff`). If no arrows run between `v` and
  `w` and `n ≥ 3`, then `K = 8`, and somewhere a piece outside `s` is met between two in `s`
  (`SMAnchor.further_colour_filling_a_point`). Such pieces exist for every `n ≥ 1`
  (`SMAnchor.eight_families_with_a_further_colour`). On a trip as in `SMAnchor.AtOnePoint` with eleven pieces, of which
  four are none of those named, `n = 3` and `K = 4` occurs (`SMAnchor.four_families_at_one_point_without_mirror`).
- **Which stacks can stay together at one point** (`SMAnchor.arrows_into_weak_stack_at_one_point`,
  `SMAnchor.families_staying_together_at_one_point`, `SMAnchor.families_staying_together_with_mirror_iff`,
  `SMAnchor.families_filling_a_point_and_staying_together_iff`, `SMAnchor.filled_without_mirror_staying_together_iff`,
  `SMAnchor.more_families_staying_together_without_mirror`, `SMAnchor.four_families_staying_together_with_mirror`): let
  pieces with the charges `z₁, …, zₘ` lie on places in this order, and write `u ∧ z = u₁z₂ − u₂z₁`, so that `zᵢ ∧ zⱼ`
  arrows run from the piece `i` to the piece `j`. Two things are asked for (`SMAnchor.StayTogether`). First, there is a
  pair `u₀` of coprime numbers for which `Nᵢ = uᵢ₋₁ ∧ zᵢ` and `uᵢ = uᵢ₋₁ + Nᵢ zᵢ` give `Nᵢ ≥ 1` for every `i`, and
  `uₘ = u₀` (`SMAnchor.SplitsAlong`). Second, take for any piece the pieces after it and then those before it, in this
  order. They are a run of pieces whose arrows to it all have one direction, followed by a run with the other direction,
  where no arrows are allowed in both (`SMAnchor.WellSplit`). Now let such pieces lie at one point as in
  `SMAnchor.AtOnePoint`, and let a mirror keep the charge of the first piece `b` and carry the others into each other in
  the reverse order. Then the sum of `Nᵢ · max(zᵢ ∧ b, 0)` over the other pieces is `3` if none of them is its own
  image, and else `2`, `3` or `4` (`SMAnchor.arrows_into_weak_stack_at_one_point`). Let `s` be a set of these pieces
  with `zᵢ ∧ b ≥ 1` for each. Then at most four arrows run from `s` to `b`. If no piece but `b` is its own image, there
  are at most three. If there are three in this case, no arrows run between `b` and a piece that is neither in `s` nor
  the image of one in `s`. And if `s` is not empty and as many arrows run to `b` from a second set of this kind, which
  shares no piece with `s`, there is only one (`SMAnchor.families_staying_together_at_one_point`). Next let `s`, `c` and
  the arrows be as in the last item, with no piece but `b` its own image. With the demands for a fourth colour the
  number of arrows from `s` to `b` can be `1`, `2` or `3`, and with the demand on hypercharge only `1`
  (`SMAnchor.families_staying_together_with_mirror_iff`). If besides every piece but `b` is `c`, one in `s` or an image
  of one of these, then with the demands for a fourth colour the number can only be `3`, and with the demand on
  hypercharge there are no such pieces (`SMAnchor.families_filling_a_point_and_staying_together_iff`). If `c` is its own
  image too, four pieces in `s` with one arrow each to `b` and one each from `c` can stay together
  (`SMAnchor.four_families_staying_together_with_mirror`). Without a mirror let pieces as in `SMAnchor.StacksFillPoint`
  stay together. If as many arrows run between `v` and `w`, in either direction, as from `s` to `b`, there are three,
  and `n = 1`, and such pieces exist. If no arrows run between `v` and `w`, then `n = 1` as well
  (`SMAnchor.filled_without_mirror_staying_together_iff`). If other pieces are allowed besides those named, pieces as in
  `SMAnchor.StacksWithoutMirror` with `n = 3` and `m = 2` can stay together with `4`, `5` and `6` arrows from `s` to
  `b`, and as many between `v` and `w` (`SMAnchor.more_families_staying_together_without_mirror`).
- **Stacks that bind** (`SMAnchor.bound_stacks_carry_all_families`, `SMAnchor.three_stacks_are_bound_stacks`,
  `SMAnchor.families_on_bound_stacks_iff`): let `R`, `s`, `b` and `c` be as in `SMAnchor.FourthColour`, with the charges
  `zᵢ`, and let `K` be the sum of `zᵢ ∧ b` over `s`. Then the three charges `∑ zᵢ`, `b` and `c + ∑ zᵢ`
  (`SMAnchor.boundCharge`) meet the demands of `SMAnchor.ThreeStacks` with `K` families, and `∑ zᵢ` is parallel to its
  image. The other way round, let `a`, `b` and `c` be as in `SMAnchor.ThreeStacks` with `N ≥ 1` families, let `R` be a
  mirror, let `b` be a pair of coprime numbers, and let `a` be parallel to its image. Then there are charges as in
  `SMAnchor.FourthColour` with `∑ zᵢ = a`, with the same `b`, with `c + ∑ zᵢ` equal to the charge of the single brane or
  of its image, whichever has the hypercharge `3`, and with `K = N`. The number of charges in `s` is the greatest common
  divisor of the two numbers of `a`. If the charges in `SMAnchor.FourthColour` belong to one point as in
  `SMAnchor.families_staying_together_with_mirror_iff`, then `K` can be `1`, `2` or `3` for the three charges after they
  have bound, and no other number. If every place is filled as in
  `SMAnchor.families_filling_a_point_and_staying_together_iff`, only `K = 3` is left.
- **The point with the fewest places** (`SMAnchor.three_places_at_least`, `SMAnchor.three_places_with_mirror`,
  `SMAnchor.branes_on_three_places_iff`, `SMAnchor.fewest_branes_with_lasting_matter_iff`,
  `SMAnchor.three_families_on_three_places`, `SMAnchor.three_places_alike`, `SMAnchor.fewest_branes_without_mirror_iff`,
  `SMAnchor.three_families_without_mirror`, `SMAnchor.heaviest_mass_is_the_sum`,
  `SMAnchor.fewest_branes_on_three_places_iff`, `SMAnchor.equal_numbers_on_three_places_iff`): a list of places that is
  not empty and meets `SMAnchor.StayTogether` has at least three entries. First let it have three, `b`, `a'` and `a` in
  this order, let them lie at one point with a mirror `R` as in `SMAnchor.PointWithMirror`, and let `R b = b`. Then nine
  steps are left, the numbers of `SMAnchor.StayTogether` are `N_a = N_a' = 1` and `N_b = 1` or `2`, and
  `a ∧ b = b ∧ a' = 3` and `a' ∧ a = 3 N_b`. Now let `n`, `m`, `A` and `S` be natural numbers with `A + S = a' ∧ a` and
  `A (n − 4) + S (n + 4) = m (a ∧ b)` (`SMAnchor.BranesOnThreePlaces`). Such charges exist exactly in five cases:
  `(A, S) = (3, 0)` with `n = m + 4`, `(0, 3)` with `m = n + 4`, `(6, 0)` with `2n = m + 8`, `(0, 6)` with `m = 2n + 8`,
  and `(3, 3)` with `m = 2n`. The charges of all strings under `SU(n)` and under the force of the kept place are `A`
  times those of `Λ²`, `S` times those of `Sym²`, and three times those of the dual of `ℂⁿ` with the vector of `SO(m)`
  or `Sp(m)` (`SMAnchor.mirrorWeights`). With `m + 2n ≤ 11` this list differs from the list of the opposite charges
  (`SMAnchor.StaysMassless`) only for `n = 5`, `m = 1`, `A = 3` and `S = 0`. In this case let `n = x + y` with `x ≥ y`
  and with `x² + y² − 1` as small as possible. Then `x = 3` and `y = 2`, and `A` copies of the weights of `Λ²` with `3m`
  copies of those of the dual of `ℂ⁵` are, with multiplicity, three copies of the weights of one Standard Model family
  as in `SMAnchor.wedge_content`. Next let `a`, `b` and `c` meet `SMAnchor.StayTogether` without a mirror, with
  `a ∧ b = b ∧ c = c ∧ a = k`. Then `k = 3`, and the three numbers `N` are equal. Let `x`, `y` and `z` branes lie there,
  with as many strings ending as starting on every stack: `k y = k z`, `k z = k x` and `k x = k y`
  (`SMAnchor.BranesOnPlacesAlike`). With `x + y + z ≤ 9` the list of the charges under the three groups `SU` differs
  from that of the opposite charges only for `x = y = z = 3`. Under a map to the charges of the Standard Model that
  depends only on the charges under the three copies of `SU(3)` (`SMAnchor.forcesInside`), the strings of this set are
  three copies of the weights of one family and three copies of the weights of
  `(1,1)₀ + (1,1)₀ + (1,2)₃ + (1,2)₋₃ + (3,1)₋₂ + (3̄,1)₂`, with the index `6Y`, and the list of these further weights
  is its own opposite. Let `|q| = 1`, let `h i j k` be `1` for the even orders of `0, 1, 2`, `−q` for the odd ones and
  else `0`, and let `M` be the table with the entries `∑ h i j k v k` (`SMAnchor.massTable`). If `a ≤ b ≤ c` are the
  masses, so that `a²`, `b²` and `c²` are the eigenvalues of `Mᴴ M`, then `c = a + b`, and `q³ = 1` gives `a = 0` and
  `b = c`. Last, let every place at the point with a mirror hold a brane, so that `n ≥ 1` and `m ≥ 1`. If `S = 0`, then
  `m + 2n ≤ 11` only for `n = 5`, `m = 1` and `A = 3`. If `A = 0` and `m` is even, then `m + 2n ≤ 10` only for `n = 2`,
  `m = 6` and `S = 3`. The equation `(k + 4)² + k(k − 1)/2 = r² + (r + 4)(r + 5)/2` holds exactly for `r = k + 1`, and
  so does `3((k + 4)(k + 3)/2 + (k + 4)k) = 3(r(r + 1)/2 + r(r + 4))`.
- **The smallest set of stacks with lasting matter and light** (`SMAnchor.matter_lasts_iff`,
  `SMAnchor.six_branes_with_lasting_matter_iff`, `SMAnchor.seven_branes_with_light`,
  `SMAnchor.families_with_light_pass`, `SMAnchor.one_family_is_the_smallest_iff`,
  `SMAnchor.one_family_has_the_fewest_carriers_iff`, `SMAnchor.strings_of_families_with_light`,
  `SMAnchor.fourteen_fields_on_eight_branes`, `SMAnchor.light_alone_keeps_matter_massless`,
  `SMAnchor.families_with_light_are_locked`, `SMAnchor.lasting_matter_needs_fourteen_fields`,
  `SMAnchor.one_family_is_the_smallest_matter_iff`): let `n i ≥ 0` branes lie on the place `i` of a finite set of
  places, and let `m i j = −m j i` be the net number of strings from `i` to `j`. A string from a brane of `i` to a brane
  of `j` has the charges `e_y − e_x` under the groups `SU(n i)` (`SMAnchor.stringOn`), and `SMAnchor.stringsOnStacks`
  lists these charges for all strings. Let `∑ⱼ m i j n j = 0` for every `i` with `n i ≥ 3`. Then this list differs from
  the list of the opposite charges (`SMAnchor.StaysMassless`) exactly if `m i j ≠ 0` for some `i` and `j` with `n i ≥ 3`
  and `n j ≥ 2`. If so, there are at least six branes. There are exactly six if and only if the ranks are `3`, `2` and
  `1` on three places `i`, `j` and `k` and zero elsewhere, with `m i j ≠ 0` and `m k i = 2 m i j`. Now give the branes
  of `i` the charge `l i` as well (`SMAnchor.LastsWithLight`). Let `∑ⱼ m i j n j` be zero for `n i ≥ 3` and even for
  `n i = 2`, let `∑ⱼ m i j n j (l j − l i) = 0` for `n i ≥ 2`, let `∑ᵢ ∑ⱼ m i j n i n j (l j − l i)³ = 0`, let some
  string have `l i ≠ l j`, and let the list of the charges under the groups `SU(n i)` differ from that of the opposite
  ones. Then `∑ n i ≥ 7` and `∑ (n i)² ≥ 15`. If there is equality in one of them, the ranks are `3, 2, 1, 1` on four
  places and zero elsewhere, with strings between the first two. Let `SMAnchor.CarriesFamiliesWithLight u v y` say that
  the ranks are `3, 2, 1, 1` on `a`, `b`, `c` and `d` and zero elsewhere, that `m a b = m c a = m d a = m d c = u`,
  `m b c = v` and `m b d = u + v`, and that `l b − l a = y` and `l c − l b = l b − l d = 3 y`. For `u ≠ 0` and `y ≠ 0`
  such sets meet all demands. Those with `u = ±1`, with `v = 0` or `v = −u` and with `y ≠ 0` are exactly the sets with
  the smallest number of branes and then of matter fields, which are seven and fifteen, and exactly those with the
  smallest `∑ (n i)²` and then the smallest number of matter fields. Let `s = ±1` with `s u ≥ 0`, and give the branes
  the charges of `SMAnchor.braneWeights`, which for `s = −1` have colour and hypercharge turned over. Then the list of
  the charges of all strings under the strong force, the weak force and `6Y` is `|u|` times that of `SMAnchor.smFamily`
  and `max(s v, 0) + max(−s (u + v), 0)` times that of `(1,2)₃ + (1,2)₋₃`, and light gives every string `s y` times its
  `6Y`. The numbers `∑ N j l j` for whole numbers `N j` with `n j ∣ N j` and `∑ N j = 0` are exactly the multiples of
  `6 y`. There is also a set on five places with `∑ n i = 8` and fourteen matter fields that meets all demands. No set
  has fewer: if `∑ⱼ m i j n j` is zero for `n i ≥ 3` and even for `n i = 2`, and if the list of the charges under the
  groups `SU(n i)` differs from that of the opposite ones, it has at least `14` entries, with or without light. Now let
  light act on all matter as well, so that `l i ≠ l j` whenever `m i j`, `n i` and `n j` are not zero
  (`SMAnchor.LightActsOnAll`). Then the sets with the smallest number of matter fields, which is `15`, are exactly the
  following. There are places `a` and `b` with `n a = 3` and `n b = 2`, a sign `s = ±1` and `y ≠ 0` such that, with the
  charges of `SMAnchor.lightWeights` for the branes, the list of the charges of all strings under the strong force, the
  weak force and light is the list of `SMAnchor.smFamily` with `y` times its `6Y`. For `s = −1` colour is turned over in
  `SMAnchor.lightWeights`. Three single branes have strings such that `∑ m i j (l j − l i)` and `∑ m i j (l j − l i)³`
  are zero and the list of the charges `l j − l i` of the strings differs from that of the opposite ones, and so do four
  single branes on places that close up exactly.
- **The smallest closing sets with lasting matter and light** (`SMAnchor.smallest_closing_set`,
  `SMAnchor.both_doublet_numbers_close`, `SMAnchor.smallest_closing_set_iff`, `SMAnchor.strings_are_matter_fields`,
  `SMAnchor.smallest_closing_set_with_light`, `SMAnchor.families_with_light_close`,
  `SMAnchor.smallest_closing_set_with_light_iff`, `SMAnchor.smallest_closing_set_with_every_place_filled_iff`,
  `SMAnchor.families_close_with_empty_places`, `SMAnchor.smallest_closing_set_with_free_places_iff`): let `k` places
  with the charges `(p i, q i)` close up exactly in their order, let `n i ≥ 0` branes lie on them, and let
  `m i j = p i q j − q i p j`. The list `SMAnchor.stringsOnStacks` then has `SMAnchor.matterFields` entries. First let
  `∑ⱼ m i j n j = 0` for `n i ≥ 3`, and let the list of the charges under the groups `SU(n i)` differ from that of the
  opposite ones (`SMAnchor.ClosesWithLastingMatter`). Then `k ≥ 4` and `∑ n i ≥ 6`. For `k = 4` and `∑ n i = 6` the
  ranks are `3`, `2`, `1` and `0`, and with `u` and `t` as in `SMAnchor.CarriesQuarks`, the numbers of strings between
  the stacks, `|u| = 3` and `|t| = 3` or `15`. Both occur. The sets with `k = 4`, `|u| = 3` and `|t| = 3` are exactly
  those that have the smallest `k`, the smallest `∑ n i` and, among the sets with both, the smallest number of matter
  fields, `42`. Now let the demands of `SMAnchor.LastsWithLight` hold and let the places close up exactly
  (`SMAnchor.ClosesWithLight`). Then `k ≥ 4` and `∑ n i ≥ 7`. For `k = 4` and `∑ n i = 7` either
  `SMAnchor.CarriesFamiliesWithLight u v y` holds with `|u| = 3`, with `v = u` or `v = −2u` and with `y ≠ 0`, and there
  are `57` matter fields, or there are `165`. All these cases occur. The first are exactly the sets that have the
  smallest `k`, the smallest `∑ n i` and, among the sets with both, the smallest number of matter fields. Among the sets
  with `n i ≥ 1` for all `i` they are exactly those with the smallest `∑ n i` and then the smallest number of matter
  fields, whatever `k` is. For every `u ≠ 0` and every `v` there are places that close up exactly, more than four in
  general, that meet these demands and carry `SMAnchor.CarriesFamiliesWithLight u v 1`. So among all sets of this kind,
  whatever `k` is, those with the smallest `∑ n i` and then the smallest number of matter fields are exactly those with
  `u = ±1` and `v = 0` or `−u`.
- **The smallest matter with a Higgs field, a neutrino and whole charges** (`SMAnchor.higgs_stack_has_two_branes`,
  `SMAnchor.colours_differ_iff`, `SMAnchor.copies_have_the_features`, `SMAnchor.families_are_the_smallest_matter_iff`,
  `SMAnchor.three_families_are_the_smallest_matter_iff`, `SMAnchor.whole_families_are_the_smallest_iff`,
  `SMAnchor.matter_with_neutrino_masses_iff`, `SMAnchor.one_neutrino_has_no_mass`, `SMAnchor.each_feature_is_needed`):
  let `n i ≥ 0` branes with the charge `l i` under light lie on the place `i` of a finite set of places, and let
  `m i j = −m j i` be the net number of strings from `i` to `j`. Let `b` be a place with `n b ≥ 1` and let `x ≠ 0` be a
  whole number. `SMAnchor.matterLeft` lists the charges of all strings under the forces that are left over when a field
  takes its value that ends on `b`, as a string does, and has the charge `x` under light. The value points along the
  first brane of `b`. The charges are those under `SU(n k)` for `k ≠ b`, under the group `SU(n b − 1)` of the other
  branes of `b`, and under one mixture of light and `SU(n b)`, which is `(n b − 1) l i` for the branes of `i ≠ b`,
  `(n b − 1) (l b − x)` for the first brane of `b` and `(n b − 1) l b + x` for its others. `SMAnchor.MassesFromOneHiggs`
  says that the strings on `b` whose charges are not all zero have, as a list, exactly the opposite charges of the
  strings off `b` whose charges are not all zero. If this holds, some string joins `b` with a stack that is not empty,
  and some string has a charge under the mixture that is not zero, then `n b = 2`. The list of the charges of `k` branes
  under `SU(k)` differs from that of the opposite ones exactly for `k ≥ 3`. `SMAnchor.FeaturesOfOurWorld` says that
  `SMAnchor.MassesFromOneHiggs` holds and that there is a place `a` for whose `n a` branes these two lists differ. It
  also says that `∑ⱼ m b j n j` is even if `n b = 2`, that `∑ⱼ m b j n j (l j − l b) = 0`, and that some string on `b`
  has only charges that are zero. And it says that some string has the charge `e ≠ 0` under the mixture and no other
  charge, and that `e` divides `q` whenever charges of strings and their opposites add up to the charge `q` under the
  mixture and to zero otherwise. With a set of strings any number `K ≥ 1` of copies has these features too.
  `SMAnchor.IsFamilies K r` says that there are `a` and `b` with `n a = 3` and `n b = 2`, that no string joins a brane
  with another stack of two or more branes, and that there are a sign `s = ±1` and `y ≠ 0` such that, with the charges
  of `SMAnchor.lightWeights` for the branes, the list of the charges of all strings under the strong force, the weak
  force and light is `K` times the list of `SMAnchor.smFamily` with `y` times its `6Y`, together with `r` entries whose
  charges are all zero. For `s = −1` colour is turned over in `SMAnchor.lightWeights`. Now let `K` be `1`, `2` or `3`.
  Of the sets with these features and with `|m a b| ≥ K`, those with the smallest number of matter fields, which is
  `15 K`, are exactly those with `SMAnchor.IsFamilies K 0`. If in place of `|m a b| ≥ K` some unitary matrix with
  `|m a b|` rows cannot be made real by phases for its rows and columns, they are exactly those with
  `SMAnchor.IsFamilies 3 0`. Let `K ≥ 1` be any number, and let a set have `SMAnchor.IsFamilies K 0`. Then no set with
  these features and with `|m a b| ≥ K` has fewer matter fields if and only if `K ≤ 3`. For `K ≥ 4` a set with
  `15 K − 5` matter fields is in the proof. Let `z` and `z'` be the numbers of strings on `b` and off `b` whose charges
  are all zero (`SMAnchor.neutrinos`, `SMAnchor.partners`). `SMAnchor.NeutrinosCanHaveMass r` says that some complex
  matrix with `z` rows and `z'` columns has at least the rank `r`. Let `r ≤ 3`. Of the sets with the features, with such
  a unitary matrix for `|m a b|` and with `SMAnchor.NeutrinosCanHaveMass r`, those with the smallest number of matter
  fields, which is `45 + r`, are exactly those with `SMAnchor.IsFamilies 3 r`. For `r = 2` such a set has `z = 3`, and
  for all complex matrices `M` with three rows and two columns and `R` with two rows and two columns some vector `v ≠ 0`
  with three entries is, with two zeros after it, taken to zero by the matrix with the blocks `0`, `M`, `Mᵀ` and `R`.
  And there are sets with `m a b = 3` and fewer than `45` matter fields that have all these features but one: `24`
  without the demand that the two lists of strings are opposite, `39` without the demand on `e`, `40` without a string
  on `b` whose charges are zero, `30` with `n a = 2`, `39` without `∑ⱼ m b j n j (l j − l b) = 0`, and `43` with an odd
  `∑ⱼ m b j n j`.
- **Dark matter beside the smallest matter** (`SMAnchor.smallest_matter_with_dark_matter_iff`,
  `SMAnchor.one_neutrino_has_no_mass_beside_dark_matter`): in the setting of the item before this one, say that there is
  dark matter beside neutrinos with a mass if there is a table `M` of complex numbers with one row for each neutrino and
  one column for each string off `b` that feels nothing, such that the rank of `M` is at least two and one of its
  columns is zero (`SMAnchor.DarkMatterBesideNeutrinos`). Take the sets with the features `SMAnchor.FeaturesOfOurWorld`
  for which some unitary table with `|m a b|` rows cannot be made real and for which such an `M` exists. Those with the
  fewest matter fields are exactly those with `SMAnchor.IsFamilies 3 3`: their matter is three families of the Standard
  Model or of its mirror image and three strings that feel none of the forces, `48` matter fields
  (`SMAnchor.smallest_matter_with_dark_matter_iff`). Such a set has three neutrinos and three strings off `b` that feel
  nothing, and for every table `M` of this size with a column of zeros and every table `R` there is a `v ≠ 0` such that
  the table with the blocks `0`, `M`, `Mᵀ` and `R` takes `(v, 0)` to zero
  (`SMAnchor.one_neutrino_has_no_mass_beside_dark_matter`).
- **The smallest world** (`SMAnchor.smallest_world_iff`, `SMAnchor.least_numbers_of_a_world`,
  `SMAnchor.hot_universe_count_iff`): places, branes and strings are as in the statement on the smallest matter with a
  Higgs field, now with a whole charge `q k i` of the place `i` under each of `L` lights. There are `h` Higgs fields on
  one place `b`. The field `j` has the whole charge `H j k` under the light `k` and a value in `ℂ ^ (n b)`.
  `SMAnchor.LightIsLeft` says of whole numbers `c k` for the lights and `d r` for the branes of `b` that `∑ᵣ d r = 0`,
  that `∑ₖ c k H j k + d r = 0` for every entry `r` of the value of `j` that is not zero, and that `∑ₖ c k H j k ≠ 0`
  for some field `j` whose value is not zero. `SMAnchor.matterLeftOver` lists the charges of all strings under `SU(n i)`
  for `i ≠ b` and under the mixture that is `∑ₖ c k q k i` for the branes of `i ≠ b` and `∑ₖ c k q k b + d r` for the
  brane `r` of `b`. `SMAnchor.IsWorld r s` says that there are a place `a`, values and such `c` and `d` with the
  following properties. The sums `∑ⱼ m a j n j` and, for every `k`, `∑ⱼ m b j n j (q k j − q k b)` are zero. The lists
  of the charges of `n a` branes and of their opposites under `SU(n a)` differ. If `n b ≥ 3`, then also
  `∑ⱼ m b j n j = 0`, and `|m a b| ≥ 2`, or for some `r` some unitary matrix with `|m a b|` times as many rows as there
  are `t` with `d t = d r` cannot be made real by phases for its rows and columns. Nothing more is asked then. If
  `n b = 2`, this sum is even, and some unitary matrix with `|m a b|` rows cannot be made real by phases for its rows
  and columns. In this case the strings on `b` whose charges in the list are not all zero also have, as a list, exactly
  the opposite charges of the strings off `b` whose charges are not all zero. Some string on `b` has only charges that
  are zero, and charges are whole as in `SMAnchor.FeaturesOfOurWorld`. And there is a complex table of rank at least `r`
  with at least `s` columns of zeros, which has a row for each string on `b` and a column for each string off `b` whose
  charges are all zero. Now let `r + s ≤ 3`. Then every such world has `L + ∑ᵢ (n i ^ 2 − 1) ≥ 12`, where an empty place
  counts zero, and `h · n b ≥ 2`. It has at least `45 + r + s` matter fields, or it has `n b ≥ 4`, at least `36` matter
  fields and `L + ∑ᵢ (n i ^ 2 − 1) ≥ 24`. One world has exactly `45 + r + s`, `12` and `2`. Let `u`, `v` and `w` be real
  numbers with `0 < u ≤ v` and `0 < w`, and let the size of a world be `u` times its number of matter fields, `v` times
  `L + ∑ᵢ (n i ^ 2 − 1)` and `w` times `h · n b`, added up. Then a world is a smallest one if and only if `L = 1`,
  `h = 1`, `∑ᵢ (n i ^ 2 − 1) = 11` and `SMAnchor.IsFamilies 3 (r + s)` holds for its light. For `r = s = 0`, `u = 7/4`
  and `v = w = 2` the size of every world is at least `427/4`, with equality if and only if the same holds.
- **The smallest light on the grid `E₈`** (`SMAnchor.smallest_light_iff`, `SMAnchor.lock_of_the_smallest_light`,
  `SMAnchor.each_field_has_its_multiple`, `SMAnchor.longest_light_iff`, `SMAnchor.only_light_lengths`): let `(x, y)` be
  the product on `ℚ⁸` whose table is the Cartan matrix of `E₈` (`CartanMatrix.E 8` in Mathlib). The strings are the
  `240` vectors `r ∈ ℤ⁸` with `(r, r) = 2` (`SMAnchor.mem_gridStrings`). Let `T` be a set of strings, let `x ∈ ℤ⁸`, and
  let `y ∈ ℚ⁸` be what is left of `x`: `(r, y) = 0` for all `r ∈ T`, and `x − y` is a combination of elements of `T`
  with rational coefficients. If `y ≠ 0`, then `(y, y) ≥ 1/30`. Equality holds if and only if `y = v/30` for some
  `v ∈ ℤ⁸` with `SMAnchor.CarriesHypercharge v` such that every `w ∈ ℤ⁸` with `(r, w) = 0` for all `r ∈ T` is a whole
  multiple of `v`. Some `T` and `x` reach `1/30`. `SMAnchor.CarriesHypercharge v` says two things. There are seven
  strings `s` with `(s, v) = 0` whose products with each other are the Cartan matrices of `A₂`, `A₁` and `A₄`, side by
  side. And the `240` strings have the following charges under `SU(3)`, `SU(2)` and `v`, which is read as `6Y`, each
  exactly as often as listed: five copies of a family `(3, 2)₁`, `(3̄, 1)₋₄`, `(3̄, 1)₂`, `(1, 2)₋₃`, `(1, 1)₆`, five
  further copies of `(3̄, 1)₂` and `(1, 2)₋₃`, one `(3̄, 2)₅`, the opposites of all these, the six strings of `SU(3)`
  and the two of `SU(2)` with `6Y = 0`, and twenty times only zeros. Now let `v` be such a vector. There are strings
  `s₁`, `s₂`, `s₃` with `(sᵢ, v) = 0` whose products with each other are the Cartan matrices of `A₂` and `A₁`, side by
  side, and such that the lists `((x, s₁), (x, s₂), (x, s₃), (x, v))` for `x ∈ ℤ⁸` are exactly the elements of
  `SMAnchor.lockCharges 6`, that is, the lists `(a, b, c, y)` of whole numbers with `6 ∣ y − 3c + 2(a − b)`. If `T` is
  the set of all strings `r` with `(r, v) = 0`, then `(x, v) · v/30` is left of every `x ∈ ℤ⁸`, and for a whole number
  `m` there is a string `r` with `(r, v) = m` if and only if `|m| ≤ 6`. A vector `v ∈ ℤ⁸` is called the only light if
  `v ≠ 0` and if every `w ∈ ℤ⁸` that has the product zero with all strings `r` with `(r, v) = 0` is a whole multiple of
  `v`. For these lights `(v, v)` takes exactly the values `2`, `4`, `6`, `8`, `12`, `14`, `20` and `30`, and those with
  `(v, v) = 30` are exactly the `v` with `SMAnchor.CarriesHypercharge v`.
- **The tightest lock on the grid `E₈`, and smaller grids** (`SMAnchor.sixth_multiple_iff`,
  `SMAnchor.charges_end_at_six`, `SMAnchor.smallest_light_on_smaller_grids`, `SMAnchor.tightest_lock_iff`,
  `SMAnchor.largest_lock_for_each_number`): the product, the strings and the words are those of the item on the smallest
  light on the grid `E₈`. Let `T` be a set of strings, and let `y ≠ 0` be what is left of some `x ∈ ℤ⁸`. If `m ≥ 0` is a
  whole number and `m y` is left of a string, then `m ≤ 6`. The vector `6 y` is left of a string if and only if
  `(y, y) = 1/30`, and then each of `0`, `y`, `2y`, …, `6y` is left of a string. If `v` is the only light, then
  `|(r, v)| ≤ 6` for all strings `r`, and `(r, v) = 6` holds for some string `r` if and only if
  `SMAnchor.CarriesHypercharge v`. For `k = 0, 1, 2, 3, 4` the smaller grid number `k` consists of the vectors of `ℤ⁸`
  whose last `4 − k` entries are zero. With the product of `E₈` these are the root lattices `A₄`, `D₅`, `E₆`, `E₇` and
  `E₈`. Let `T` and `x` lie on such a grid, and let `y ≠ 0`. Then `(y, y)` is at least `5/6`, `1/3`, `1/6`, `1/12` and
  `1/30` for the five grids, and these values are reached. If one is reached, there are strings `s₁`, `s₂`, `s₃` on this
  grid with `(sᵢ, y) = 0` whose products with each other are the Cartan matrices of `A₂` and `A₁`, side by side. Every
  vector `r` of the grid has a whole number `c(r)` with `(r, y) = c(r) (y, y)`. And the lists
  `((r, s₁), (r, s₂), (r, s₃), c(r))` for the strings `r` of the grid are the following, each exactly as often as
  listed, where the numbers belong to `A₄`, `D₅`, `E₆`, `E₇` and `E₈` in this order: `1`, `2`, `3`, `4`, `5` copies of
  `(3, 2)₁`, `0`, `1`, `3`, `6`, `10` copies of `(3̄, 1)₂`, `0`, `0`, `1`, `4`, `10` copies of `(1, 2)₋₃`, `0`, `0`,
  `0`, `1`, `5` copies of `(3̄, 1)₋₄`, for `E₈` alone one `(3̄, 2)₅` and five `(1, 1)₆`, the opposites of all these, the
  six strings of `SU(3)` and the two of `SU(2)` with `c = 0`, and `k (k + 1)` times only zeros. For a set `W` of vectors
  let `W^⊥` be the set of all `x ∈ ℤ⁸` with `(w, x) = 0` for all `w ∈ W` (`SMAnchor.atRightAngles`). For a set `T` of
  strings let `N(T)` be the index of `T^⊥⊥ + T^⊥` in `ℤ⁸` (`SMAnchor.lockSize`). Then `1 ≤ N(T) ≤ 36`, and `36` is
  reached. Moreover `N(T) = 36` if and only if there are `s`, `t`, `v` and `w` with `SMAnchor.TwoCopies T s t v w`,
  which means the following. The products of the three strings `s` with each other are the Cartan matrices of `A₂` and
  `A₁`, side by side, those of the three strings `t` are the same, and all `(sᵢ, tⱼ)` are zero. The sums of these six
  strings and of their opposites are exactly the elements of `T^⊥⊥`. The vectors `v` and `w` lie in `T^⊥`, `(v, w) = 0`,
  and both have `SMAnchor.CarriesHypercharge`. The charges of the `240` strings under `s`, `v` and `t`, `w` are those of
  the list `SMAnchor.twoCopyCharges`, each exactly as often as listed. And the charges `(a, b, c, y)` and
  `(a′, b′, c′, y′)` of the vectors of `ℤ⁸` under `s`, `v` and `t`, `w` are exactly the lists of whole numbers with
  `6 ∣ y − 3c + 2(a − b)`, `6 ∣ y′ − 3c′ + 2(a′ − b′)` and `5 ∣ y′ − 2y`. If `T^⊥` has the rank `k`, then the largest
  value of `N(T)` is `1`, `30`, `36`, `24`, `16`, `8`, `4`, `2` and `1` for `k = 0, 1, …, 8`.
- **Sizes as sums, and the volume of what is left over** (`SMAnchor.square_rule`, `SMAnchor.two_squares_rule`,
  `SMAnchor.volume_and_lock`, `SMAnchor.smallest_volume_iff`, `SMAnchor.smallest_volume_for_each_number`): the product,
  the strings and the words are those of the two items before. For whole numbers let `S₃(a, b) = ⅔ (a² + ab + b²)` and
  `S₂(c) = ½ c²`, and let `S₅` be the quadratic form of the inverse of the Cartan matrix of `A₄`
  (`SMAnchor.shareOfThree`, `SMAnchor.shareOfTwo`, `SMAnchor.shareOfFive`). Let `v` have
  `SMAnchor.CarriesHypercharge v`. Then there are seven strings `s₁, …, s₇` with `(sᵢ, v) = 0` whose products with each
  other are the Cartan matrices of `A₂`, `A₁` and `A₄`, side by side, such that the following holds with `aᵢ = (x, sᵢ)`.
  First, `(x, x) = (x, v)²/30 + S₃(a₁, a₂) + S₂(a₃) + S₅(a₄, a₅, a₆, a₇)` for all `x ∈ ℤ⁸`. Second, for every string `x`
  with `(x, v) ≠ 0` the three shares lie in `{0, 2/3}`, `{0, 1/2}` and `{0, 4/5, 6/5}`. Third, for all `a`, `b` and `c`
  from these three sets there is a string with the shares `a`, `b` and `c` if and only if `30 (2 − a − b − c)` is the
  square of a whole number. Fourth, two strings with the same products with all `sᵢ` are equal. Now let
  `SMAnchor.TwoCopies T s t v w` hold. Then
  `(x, x) = ((x, v)² + (x, w)²)/30 + S₃((x, s₁), (x, s₂)) + S₂((x, s₃)) + S₃((x, t₁), (x, t₂)) + S₂((x, t₃))` for all
  `x ∈ ℤ⁸`. For every string `x` that does not have the product zero with both `v` and `w` the four shares lie in
  `{0, 2/3}`, `{0, 1/2}`, `{0, 2/3}` and `{0, 1/2}`. And for all `a`, `b`, `c` and `d` from these sets there is a string
  with these shares if and only if `30 (2 − a − b − c − d)` is the sum of two squares of whole numbers. For the rest let
  `T` be a finite set of vectors of `ℤ⁸`. The vectors `b₁, …, b_k ∈ ℚ⁸` are building blocks of what is left over beside
  `T` (`SMAnchor.SpansWhatIsLeft T b`) if they are linearly independent over `ℚ` and their sums with whole coefficients
  are exactly the vectors that are left of some `x ∈ ℤ⁸`. Let `V(b)` be the determinant of the table of the products
  `(bᵢ, bⱼ)` (`SMAnchor.cellSquare`). There always are building blocks. For all building blocks `k` is the rank of
  `T^⊥`, and `V(b) · N(T) = 1` with the index `N(T)` of the item before. If `T` consists of strings, then `V(b) ≥ 1/36`,
  and `V(b) = 1/36` if and only if there are `s`, `t`, `v` and `w` with `SMAnchor.TwoCopies T s t v w`. This value is
  reached, with two building blocks. For `k = 0, 1, …, 8` the smallest value of `V(b)` for sets `T` of strings and `k`
  building blocks is `1`, `1/30`, `1/36`, `1/24`, `1/16`, `1/8`, `1/4`, `1/2` and `1`.
- **The five branes used up by the hidden space** (`SMAnchor.pair_copies_of_one`, `SMAnchor.hidden_lights_need_three`,
  `SMAnchor.mixed_branes_need_three`, `SMAnchor.pair_copies_on_any_space`, `SMAnchor.half_bending_needs_three`,
  `SMAnchor.families_from_a_field`, `SMAnchor.balance_leaves_no_anomaly`, `SMAnchor.no_mirror_needs_three`,
  `SMAnchor.three_families_pattern`, `SMAnchor.coupling_needs_two_labels`, `SMAnchor.zero_diagonal_masses`,
  `SMAnchor.even_along_three_pairs`, `SMAnchor.multiple_of_four_families`, `SMAnchor.balanced_field_unstable`,
  `SMAnchor.twisted_box_holds_families`, `SMAnchor.anomalies_leave_whole_families`): the product, the strings and the
  words are those of the items before. For numbers `f_ab` with `1 ≤ a < b ≤ 6` let `Pf(f)` be the Pfaffian of the
  antisymmetric table with these entries (`SMAnchor.fluxCount`). Let `D₁, …, D_n` be such tables with the sum zero, and
  let `∑ᵢ (Dᵢ,ab Dᵢ,cd − Dᵢ,ac Dᵢ,bd + Dᵢ,ad Dᵢ,bc) = 0` for all `a < b < c < d`. Then
  `∑_{j ≠ i} Pf(Dᵢ + Dⱼ) = ∑ⱼ Pf(Dⱼ) + (n − 8) Pf(Dᵢ)` for every `i`. Next let `Qᵢ` for `1 ≤ i ≤ 5` and `Lᵢⱼ` for
  `1 ≤ i < j ≤ 5` be whole numbers, none of them negative, with `∑ Qᵢ = ∑ Lᵢⱼ = N`, and let
  `∑ 3 qᵢ Qᵢ + ∑ (qᵢ + qⱼ) Lᵢⱼ = 0` for all whole numbers `q₁, …, q₅` with the sum zero. Then `N = 0` or `N ≥ 3`. If
  `N = 3`, there are `i < j` with `Lᵢⱼ = 3` and `Qᵢ = Qⱼ = 0`, the three other `Q` are one, and all other `L` are zero.
  For fields that mix branes let `x₁, …, x₅` be tables of fractions with the sum zero that balance in the same way as
  the `Dᵢ`, and let `mᵢ` be the number of `j` with `xⱼ = xᵢ`. If every `mᵢ Pf(xᵢ)` is a whole number, and if no `Pf(xᵢ)`
  and no `Pf(xᵢ + xⱼ)` with `i < j` is negative, then `∑ Pf(xᵢ)` is zero or at least three. For curved spaces let `A` be
  an abelian group, let `C(x, y, z)` for `x, y, z ∈ A` be a rational number that is symmetric and additive in each
  place, let `b : A → ℚ` be additive, and let `χ(x) = C(x, x, x)/6 + b(x)/12` (`SMAnchor.copiesOn`). If `D₁, …, D_n ∈ A`
  have the sum zero, then `∑_{j ≠ i} χ(Dᵢ + Dⱼ) = ∑ⱼ χ(Dⱼ) + (n − 8) χ(Dᵢ) + ½ (∑ⱼ C(Dᵢ, Dⱼ, Dⱼ) + b(Dᵢ))`. Now let
  `n = 5`, let `∑ⱼ C(Dᵢ, Dⱼ, Dⱼ) = −b(Dᵢ)` for every `i`, and let all `Qᵢ = χ(Dᵢ)` and all `Lᵢⱼ = χ(Dᵢ + Dⱼ)` be whole
  numbers, none of them negative. Then for `N = ∑ Qᵢ` the statement about `N`, `Q` and `L` holds again. On the grid let
  `v` have `SMAnchor.CarriesHypercharge v`. Then there are seven strings `s₁, …, s₇` as in the definition of this word
  (`SMAnchor.HyperchargeStacks`) such that the following holds. A field `F` on the five has a vector `F_ab ∈ ℤ⁸` with
  `(F_ab, v) = (F_ab, s₁) = (F_ab, s₂) = (F_ab, s₃) = 0` for all `a` and `b` (`SMAnchor.FieldOnFive`). The number of a
  string `r` is `n(r) = Pf((r, F_ab))` (`SMAnchor.stringCopies`), and its charges are
  `((r, s₁), (r, s₂), (r, s₃), (r, v))`. For every field `F` on the five there is a whole number `N` with the following
  two properties (`SMAnchor.WholeFamilies`). For each of the fifteen lists of charges of a family the sum of `n(r)` over
  all strings `r` with these charges is `N`. And every other string with `n(r) ≠ 0` has the negative of one of these
  lists or only charges zero. The field balances by itself if `(F_ab, F_cd) − (F_ac, F_bd) + (F_ad, F_bc) = 0` for all
  `a < b < c < d` (`SMAnchor.SelfBalanced`). Then the sums of `(r, u) (r, s₃)² n(r)` and of `(r, u) (r, s₁)² n(r)` over
  all strings `r` are zero for every `u ∈ ℤ⁸` with `(u, v) = (u, s₁) = (u, s₂) = (u, s₃) = 0`. The field leaves no
  mirror matter if `n(r) ≥ 0` for every string `r` with the charges of a particle of a family
  (`SMAnchor.NoMirrorMatter`). A field on the five with both properties and with `N` families exists if and only if
  `N = 0` or `N ≥ 3`. For `N = 3` there is one that also has the following two properties (`SMAnchor.OnlyOurForces`). A
  string `r` with `(r, F_ab) = 0` for all `a < b` is `±s₁`, `±s₂`, `±(s₁ + s₂)` or `±s₃`, or it has `(r, v) = ±5`. And
  every `u ∈ ℤ⁸` that has the product zero with `s₁`, `s₂`, `s₃` and all `F_ab` with `a < b` is a whole multiple of `v`.
  If the field only has to balance by itself, every whole number `N` occurs, and if it only has to leave no mirror
  matter, every `N ≥ 0`. Let `ℓ₁, …, ℓ₅` be `(−1, 0, 0, 0)`, `(1, −1, 0, 0)`, `(0, 1, −1, 0)`, `(0, 0, 1, −1)` and
  `(0, 0, 0, 1)` (`SMAnchor.labelCharge`), and for a string `r` let `t(r) = ((r, s₄), (r, s₅), (r, s₆), (r, s₇))`
  (`SMAnchor.stackCharges`). Let `F` balance by itself and leave no mirror matter and exactly three families. Then there
  are `i < j` such that the following holds for every string `r` with the charges of a particle of a family. If `(r, v)`
  is `1`, `−4` or `6`, then `t(r) = ℓ_k` for some `k`, and `n(r)` is `0` if `k` is `i` or `j`, and `1` otherwise. If
  `(r, v)` is `2` or `−3`, then `t(r) = ℓ_k + ℓ_m` for some `k < m`, and `n(r)` is `3` if `k = i` and `m = j`, and `0`
  otherwise. If `q`, `u` and `q + u` are strings with `(q, v) = 1` and `(u, v) = −4`, then `t(q) = ℓ_i` and `t(u) = ℓ_j`
  for some `i ≠ j`. For a complex `3 × 3` table `M` with `M_ii = 0` and `|M_ij| = |M_ji|` for all `i` and `j`, one of
  the square roots of the three eigenvalues of `M Mᴴ` is the sum of the two others. Let `F` balance by itself and let
  `F_ab = 0` for all `a < b` other than `(1, 2)`, `(3, 4)` and `(5, 6)` (`SMAnchor.AlongThreePairs`). Then `N` is even.
  If there is no mirror matter as well, then `N = 0` or `N ≥ 4`, and `N = 4` occurs. Now let a field `F` on the five
  balance by itself and leave `N` families and no mirror matter, and let there be a string `q` with `(q, v) = 1` and
  `(q, F_ab) = 0` for all `a < b`. Then `4` divides `N`. Next let `F_ab ∈ ℝ⁸` for `a < b` be vectors that need not lie
  on the five, let them balance as before, and let them not all be zero. For a string `r` let `f_r` be the antisymmetric
  table with the entries `(r, F_ab)` for `a < b` (`SMAnchor.feltTable`). Then for every real `6 × 6` table `E` with
  `det E ≠ 0` there are a string `r` and numbers `y, z ≥ 0` and `x > y + z` such that `E f_r Eᵀ` has the characteristic
  polynomial `(X² + x²)(X² + y²)(X² + z²)`. For every whole number `n ≥ 1` there are a field `F` on the five and vectors
  `A₁, …, A₆ ∈ ℝ⁸` as follows. `F_ba = −F_ab` for all `a` and `b`. `F` balances by itself and leaves `4n` families and
  no mirror matter, and `F_ab = 0` for all `a < b` other than `(1, 2)`, `(3, 4)` and `(5, 6)`. Let
  `ℓ = (1, n, 1, 1, 1, 1)`. For a string `r` let `t₁`, `t₂` and `t₃` be the sizes of its products with `F₁₂`, `F₃₄` and
  `F₅₆`, divided by `ℓ₁ℓ₂`, `ℓ₃ℓ₄` and `ℓ₅ℓ₆`. For `p ∈ {1, 2, 3}` and whole numbers `k₁, …, k₆` let
  `m(r, k, p) = t₁ + t₂ + t₃ − 2 t_p + 2π ∑ ((k_a + (r, A_a)) / ℓ_a)²`, where the sum has the directions `2q − 1` and
  `2q` for every `q` with `t_q = 0` (`SMAnchor.massOnBox`). Then every string `r` has `m(r, k, p) ≥ 1` for all `k` and
  `p`, or it is `±s₁`, `±s₂`, `±(s₁ + s₂)` or `±s₃` and has the product zero with all `A_a`. If `n` is odd, the
  following holds as well. For the signs `e = (1, 1, 1, −1, 1, −1)` and the numbers `h = (0, 1, 1, 0, 1, 0)` there is a
  symmetry `τ` of the grid that keeps all products and the vectors `v`, `s₁`, `s₂` and `s₃`, such that for every
  `r ∈ ℤ⁸` and all `a` and `b` the product `(τr, F_ab)` is `e_a e_b (r, F_ab)` and the difference of `(τr, A_a)` and
  `e_a ((r, A_a) + ½ ∑_b h_b (r, F_ba))` is a whole number (`SMAnchor.KeptByTwist`). The same is true for the signs
  `e = (1, −1, 1, 1, 1, −1)` and the numbers `h = (1, 0, 0, 1, 1, 1)`. Last, let `n₁, …, n₆` be whole numbers with
  `2n₁ − n₂ + n₄ − 2n₅ = 0`, `2n₁ + 2n₂ + 4n₄ + 10n₅ = 0`, `3n₁ + 3n₃ + 15n₅ = 0`,
  `6n₁ + 24n₂ + 54n₃ + 192n₄ + 750n₅ + 216n₆ = 0` and `6n₁ + 6n₂ + 6n₃ + 12n₄ + 30n₅ + 6n₆ = 0`. Then
  `(n₁, …, n₆) = n₁ · (1, 1, −1, −1, 0, 1)`.
- **Like arrows at an orbifold point** (`SMAnchor.like_arrows_le`, `SMAnchor.orbifold_families`): natural numbers with
  `x > 0`, `m x ≤ d y` and `m y ≤ d x` have `m ≤ d`. Here `d` stands for the number of complex hidden directions, on
  which a finite group acts that keeps a supersymmetry; `x` and `y` are the dimensions of two of its irreducible
  representations, the two kinds of brane; and `m` is the number of like arrows, those that run from the first kind to
  the second. Let the cyclic group `ℤ_N` turn three complex directions by the angles `2π aᵣ/N`, where `a₀ + a₁ + a₂ = 0`
  in `ℤ_N` and the `aᵣ` generate `ℤ_N`. Then the number of `r` with `aᵣ = j` minus the number with `aᵣ = −j`, the
  left-handed minus the right-handed arrows from the branes of kind `i` to those of kind `i + j`, is at most three, and
  it is three exactly when `N = 3` and `aᵣ = j` for every `r`.
- **Three families at three points: the heavy direction, and a gap in the mixing**
  (`SMAnchor.three_way_heavy_direction`, `SMAnchor.three_way_every_direction`, `SMAnchor.twelve_directions_overlap`,
  `SMAnchor.three_way_mixing`, `SMAnchor.three_way_mixing_gap`): number three left-handed particles, three right-handed
  ones and three Higgs fields by `0`, `1`, `2`. Let three of them couple only if their numbers add up to a multiple of
  three, with a strength that depends only on the difference of two of the numbers. The masses then come from the table
  `SMAnchor.threeWay p v` with the rows `(A v₁, B v₃, C v₂)`, `(C v₃, A v₂, B v₁)` and `(B v₂, C v₁, A v₃)`, where the
  couplings `p = (A, B, C)` and the Higgs values `v = (v₁, v₂, v₃)` are complex numbers. Let `m` be the heaviest mass,
  and let the squares of the other two add up to at most `e m²` with `e ≤ 1/1600`. Then the left-handed direction of the
  heaviest family has an overlap with one of twelve directions whose square is at least `1 − (3e/5)²`, whatever `p` and
  `v` are (`SMAnchor.three_way_heavy_direction`). The twelve are the corners `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)` and
  the nine even spreads `(a, b, c)/√3` with three cube roots of one, counted up to a common factor. Each of them is the
  exact heavy direction of a table of this kind whose other two masses are zero (`SMAnchor.three_way_every_direction`),
  and two different ones have an overlap whose square is `0` or `1/3` (`SMAnchor.twelve_directions_overlap`). Now take
  two such tables, with the limits `e` and `e'`; their couplings and Higgs values may be different. One minus the
  squared overlap of their heavy directions, the *mismatch*, is at most `(3(e + e')/5)²` or at least `2/3 − (e + e')`
  (`SMAnchor.three_way_mixing`). For `e = e' = 1/1600` it is below `10⁻⁶` or above `3/5`
  (`SMAnchor.three_way_mixing_gap`).
- **Families** (`SMAnchor.yukawa_charges`, `SMAnchor.family_anomalies`, `SMAnchor.family_anomaly_free_iff`,
  `SMAnchor.family_number_free`): a symmetry that acts alike on `N` families and respects the four Yukawa couplings
  `Q u^c H`, `Q d^c H̄`, `L e^c H̄` and `L ν^c H`, `H` the Higgs field with charge `h`, gives `Q, u^c, d^c, L, e^c, ν^c`
  the charges `a, −a − h, −a + h, b, −b + h, −b − h`. Every anomaly coefficient is `N(3a + b)` times a fixed polynomial
  in `h`, so a `ℤ_n` symmetry meets the six anomaly conditions modulo `n` exactly when `n ∣ N(3a + b)`. Every `N ≥ 2` is
  the least number of families that these conditions allow for some `ℤ_n` symmetry: for `n = N`, `a = h = 0`, `b = 1`
  the allowed numbers are the multiples of `N`.
- **Families from colours** (`SMAnchor.families_eq_colours`): let the weak group be enlarged to `SU(n)_L`, `n = 3` or
  `4`, with each of the `N_g ≥ 1` lepton families in one `n`-plet, `n_t` quark families in `n`-plets and `n_a` in
  conjugate `n`-plets, `n_t + n_a = N_g`, each quark family in `N_c` colours. The cubic `SU(n)_L` anomaly cancels when
  `N_g + N_c n_t = N_c n_a`; with one-loop asymptotic freedom of `SU(N_c)` with `n N_g` flavours, `2n N_g < 11 N_c`,
  this forces `N_g = N_c`, and `N_c` odd.
- **Families from discrete and topological anomalies** (`SMAnchor.triality_families`, `SMAnchor.z16_families`,
  `SMAnchor.wang_families`): baryon triality is a `ℤ₃` symmetry of the supersymmetric Standard Model, which has two
  Higgs fields, `H_u` and `H_d`, with fermionic partners, the Higgsinos. With its charges and `H_d ↦ −1`, the number of
  Weyl fermions of charge `1` minus the number of charge `2` in `N` families and the Higgsinos is `−3N`, which vanishes
  modulo 9 exactly when `3 ∣ N`; with `H_d ↦ 1`, the value printed in García-Etxebarria and Montero's table 1, it is
  `4 − 3N` and never vanishes modulo 9. The mod-16 condition `16 ∣ 15N + n`, for a gauged `ℤ₄` made of hypercharge and
  `B − L`, holds exactly when the number `n` of right-handed neutrinos is `≡ N (mod 16)`, and the `4(c + 1)` Weyl
  fermions of a family with `c` colours and `ν^c` are a multiple of 16 exactly when `c ≡ 3 (mod 4)`. With
  `c₋ = 2(c + 1)N`, half the number of Weyl fermions, the condition `c₋ ≡ 0 (mod 24)` makes three the least number of
  families exactly when `c ≡ 3` or `7 (mod 12)`, and for three colours it reads `3 ∣ N`. In general
  (`SMAnchor.anomaly_families`), for `x` in any abelian group, `N • x = 0` exactly when the order of `x` divides `N`;
  for `x ∈ ℤ` and `N > 0`, exactly when `x = 0`.
- **Families from the trace anomaly** (`SMAnchor.trace_anomaly_ray`, `SMAnchor.trace_anomaly_relation`,
  `SMAnchor.trace_anomaly_weight`, `SMAnchor.trace_anomaly_colours`, `SMAnchor.trace_anomaly_families`,
  `SMAnchor.trace_anomaly_singlets`, `SMAnchor.trace_anomaly_vectors`, `SMAnchor.trace_anomaly_one_colour`,
  `SMAnchor.trace_anomaly_spinor`, `SMAnchor.trace_anomaly_spinor_two`, `SMAnchor.trace_anomaly_three_blocks`,
  `SMAnchor.trace_anomaly_spinor_lock`, `SMAnchor.trace_anomaly_spinor_chiral`,
  `SMAnchor.trace_anomaly_spinor_replicated`, `SMAnchor.trace_anomaly_spinor_all`,
  `SMAnchor.trace_anomaly_spinor_fields`, `SMAnchor.trace_anomaly_spinor_wang`, `SMAnchor.trace_anomaly_spinor_cyclic`,
  `SMAnchor.trace_anomaly_spinor_five`): take `n₀` conformally coupled real scalars, `nh` Weyl fermions, `n₁` vectors
  (gauge fields) and `n₀'` dimension-zero scalars (scalar fields whose action has four derivatives). The vacuum energy
  per mode and the two coefficients of the trace anomaly (the failure of the quantum theory to keep the scale invariance
  of the classical one), in Boyle and Turok's one-loop values, are proportional to `E = n₀ − 2nh + 2n₁ + 2n₀'`,
  `a = n₀ + (11/2)nh + 62n₁ − 28n₀'` and `c = n₀ + 3nh + 12n₁ − 8n₀'`. All three vanish exactly when `n₀ = 0`,
  `nh = 4n₁` and `n₀' = 3n₁`. For `su(2) ⊕ su(n) ⊕ u(1)` (`n² + 3` vectors) with `N` families `Q, u^c, d^c, L, e^c, ν^c`
  (`4n + 4` Weyl fermions each) this holds exactly for `n = 1, N = 2` and `n = 3, N = 3`, the latter with 36
  dimension-zero scalars; without `ν^c` exactly for `n = N = 4`. The three forms satisfy `E − a/4 + 9c/8 = (15/8) n₀`,
  so with `n₀ = 0` any two of the conditions imply the third. For `n = 1`, if each family is free of gauge and
  gravitational anomalies, `Y_L = −Y_Q` and its four singlets fall into pairs of opposite hypercharge: that solution is
  vector-like, and three colours with three families is the only chiral one. With weight `w` for the dimension-zero
  scalars in the vacuum energy, the conditions, as equations over `ℚ`, force `n₀ = 0` exactly when `w = 2`. With three
  colours, `N` families of `12 + L` Weyl fermions (`L` colour singlets) meet `nh = 48` only for
  `(L, N) = (0, 4), (4, 3), (12, 2), (36, 1)`. Counting the vectors of `su(2) ⊕ su(2) ⊕ su(n) ⊕ u(1)` instead gives only
  `n = N = 6`, and those of `su(n + 1) ⊕ su(2) ⊕ su(2)` only `n = 4, N = 6`. If instead each family of `S(U(m) × U(n))`
  (`m² + n² − 1` vectors) is a *spinor family*, the even exterior algebra of `C^{m+n}` (`2^{m+n−1}` Weyl fermions; for
  `(2, 3)` one Standard Model family with `ν^c`), `nh = 4n₁` holds with `1 ≤ m ≤ n` exactly for
  `(m, n, N) = (1, 1, 2), (1, 2, 4), (1, 4, 4), (2, 3, 3), (1, 8, 1)`, so with `m, n ≥ 2` only for `(2, 3)` and three
  families. With three blocks, all of size at least 2, it holds exactly for `S(U(2) × U(2) × U(3))` with one family. Of
  the five two-block solutions, exactly `(1, 1)`, `(1, 2)`, `(1, 4)` and `(2, 3)` have `φ(lcm(m, n)) ≤ 2`, with locks of
  order 1, 2, 4 and 6; `(1, 8)` has a lock of order 8. Adding `m + n` odd and `m + n ≠ 3` leaves exactly
  `(m, n, N) = (1, 4, 4)` and `(2, 3, 3)`. For any number of blocks, given as a list `l` of sizes in non-decreasing
  order with sum `s`, the condition `nh = 4n₁` reads `N · 2^{s−1} = 4(∑_{x ∈ l} x² − 1)`; call it *the count*. With
  `N ≥ 2` and `φ(lcm l) = 2` it holds, for lists of length at least 2, exactly for `l = [1, 4]`, `N = 4` and
  `l = [2, 3]`, `N = 3`; so does the count with `lcm l · gcd l = ∏ l` (a cyclic lock) and `φ(lcm l) = 2`, while the
  count with `∑ l` odd, `∑ l ≠ 3` and `φ(lcm l) ≤ 2` holds exactly for `([1, 4], 4)`, `([2, 3], 3)`, `([1, 2, 2], 2)`,
  `([1, 1, 1, 1, 1], 1)` and `([2, 2, 3], 1)`. The count alone holds, for lists of length at least 2, exactly for the
  nine pairs `(l, N)` = `([1, 1], 2)`, `([1, 2], 4)`, `([1, 1, 1], 2)`, `([1, 4], 4)`, `([2, 3], 3)`, `([1, 2, 2], 2)`,
  `([1, 1, 1, 1, 1], 1)`, `([2, 2, 3], 1)` and `([1, 8], 1)`; for them `φ(lcm l)` is `1` for the five whose sizes are
  all `1` or `2`, `2` for `[1, 4]`, `[2, 3]` and `[2, 2, 3]`, and `4` for `[1, 8]`. Adding Wang's condition
  `96 ∣ N · 2^s` (`c₋ ≡ 0 (mod 24)` with `c₋` half the number of Weyl fermions) leaves only `l = [2, 3]`, `N = 3`.
- **Spinor families: anomalies and chirality** (`SMAnchor.spinor_family_anomaly`, `SMAnchor.spinor_family_conjugate`,
  `SMAnchor.spinor_family_centre`): for a finite set `U` and `h : U → ℚ` with `∑ h = 0`, write `σ_t = ∑_{i ∈ t} h i`.
  Summing over the subsets `t ⊆ U` of even size, `∑ σ_t = 0` when `|U| ≥ 2`, `∑ σ_t³ = 0` when `|U| ≥ 4`, and
  `∑ σ_t³ = −∑ h³` when `|U| = 3`. If `|U|` is even, `∑ g(σ_t) = ∑ g(−σ_t)` for every function `g`. If `s ≥ 3` is
  odd, no subset of `{1, …, s}` of even size has size `1` modulo `s`, and exactly `s` have size `−1` modulo `s`.
- **Light beside a strong force** (`SMAnchor.familyTrace_diagonal`, `SMAnchor.familyTrace_sub_inv`,
  `SMAnchor.family_symmetric_iff`, `SMAnchor.family_chirality`, `SMAnchor.light_beside_iff`, `SMAnchor.lightBeside_iff`,
  `SMAnchor.lightBeside_five`, `SMAnchor.light_is_unique`): for an `n × n` matrix `g` over a field in which `2 ≠ 0` let
  `T(g) = (det(1 + g) + det(1 − g))/2` (`SMAnchor.familyTrace`); for a diagonal `g` this is the sum of the products
  `∏_{i ∈ S} gᵢᵢ` over the sets `S` of even size. If `det g = 1` and `n` is odd, then `T(g) − T(g⁻¹) = det(1 − g)`, so
  `T(g) = T(g⁻¹)` exactly when `g v = v` for some `v ≠ 0`; if `det g = 1` and `n` is even, `T(g) = T(g⁻¹)`. For
  `g ∈ SU(n)`, `n` odd, `T(g⁻¹)` is the complex conjugate of `T(g)`. Let `p ≥ 2`, let `p + q` be odd, and for integers
  `a, b₁, …, b_q` with `p a + ∑ bⱼ = 0` let `g(s, A)` be the block diagonal matrix with the blocks `s^a A` and
  `diag(s^{b₁}, …, s^{b_q})`. Then `T(g(s, A))` is real for all complex `s` with `|s| = 1` and all `A ∈ SU(p)` exactly
  when some `bⱼ` is `0`. Integers with this property that are not all `0` exist exactly when `q ≥ 2`; for `p + q = 5`
  and `q ≤ p` this means `p = 3`, `q = 2`. For `q = 2` they are those with `b = (0, −p a)` or `b = (−p a, 0)`.
- **Equal numbers of the five multiplets** (`SMAnchor.copies_equal`): let the integers `n_Q, n_u, n_d, n_L, n_e` count
  the multiplets `Q, u^c, d^c, L, e^c`, mirror images counted negatively, with `6Y = 1, −4, 2, −3, 6`. The colour
  anomaly `2n_Q − n_u − n_d`, the mixed ones `2n_Q − 4n_u + 2n_d` and `3n_Q − 3n_L` and the gravitational one
  `6n_Q − 12n_u + 6n_d − 6n_L + 6n_e` all vanish exactly when the five numbers are equal.
- **Light, heavy matter and one Higgs field** (`SMAnchor.cubic_total`, `SMAnchor.families_complete`,
  `SMAnchor.netFamilies_pairs`, `SMAnchor.mirrorPairs_iff`, `SMAnchor.light_with_heavy_matter_iff`,
  `SMAnchor.lightAlone_iff`, `SMAnchor.three_plus_two_iff`, `SMAnchor.two_colours_too`): let `c` be a function from the
  natural numbers to the integers, `C_r(e)` the sum of `c(e + |S|)` over the sets `S ⊆ {1, …, r}`
  (`SMAnchor.netSets`) and `F = C_r(2) − C_r(3)` (`SMAnchor.netFamilies`). For integers `y_1, …, y_{n+3}` with the sum
  `0`, the sum of `c(|S|) (∑_{i ∈ S} y_i)³` over the sets `S ⊆ {1, …, n + 3}` is `(C_n(1) − C_n(2)) ∑ y_i³`. The
  equation (A), `C_{r+2}(1) = C_{r+2}(2)`, holds exactly when `C_r(4) − C_r(1) = F`; and if `c(k) = 0` for
  `3 ≤ k ≤ r + 3`, then `F = c(2)`. Let now `p + q = 5 + r` and `F ≠ 0`, let the integers `a, b_1, …, b_q` be not all
  `0`, with `p a + ∑ b_j = 0`, and let `M_j(m)` be the sum of `c(j + |S|)` over the sets `S ⊆ {1, …, q}` with
  `j a + ∑_{i ∈ S} b_i = m` (`SMAnchor.netContent`). The *mirror condition* (`SMAnchor.MirrorPairs`) asks for all
  integers `m` that `M_j(m) = M_{p−j}(−m)` when `0 < j < p`, and that `M_0(m) + M_p(m) = M_0(−m) + M_p(−m)`. For
  `p ≥ 3` it holds exactly when (A) holds, `p = 3`, one `b_j` is `−3a` and the others are `0`; so for `p ≥ 3` some such
  `a, b_1, …, b_q` satisfy it exactly when (A) holds and `p = 3`. The *Higgs condition* (`SMAnchor.LightAlone`) for an
  index `h` asks that `b_h = 0` and that all integers `a', b'_1, …, b'_q` with `p a' + ∑ b'_j = 0` and `b'_h = 0` be
  proportional to `a, b_1, …, b_q`. For `p + q ≥ 2`, some `h` and some `a, b_1, …, b_q`, not all `0`, with
  `p a + ∑ b_j = 0` satisfy it exactly when `q = 2`. Both conditions together can be satisfied, for `p + q = 5 + r` and
  `F ≠ 0`, exactly when (A) holds, `p = 3` and `q = 2`. For `p = 2` and `q = r + 3`, (A) gives the mirror condition when
  one `b_j` is `−2a` and the others are `0`.
- **Each kind of matter at most once** (`SMAnchor.once_each_gives_three`, `SMAnchor.once_each_eleven`): with `C_r`, `F`
  and (A) as in the last item, if `r ≤ 6`, every `c(k)` is `0` or `1`, (A) holds and `|F| > 1`, then `r = 6` and
  `|F| = 3`. For `r = 6` some `c` with the values `0` and `1` satisfies (A), with `C_6(2) = 16`, `C_6(3) = 13` and
  `F = 3`; the proof takes `1` at `4, 8, 9, 10` and `0` elsewhere.
- **Two hidden directions** (`SMAnchor.hidden_three_two_iff`, `SMAnchor.hidden_directions_iff`,
  `SMAnchor.hidden_two_unlike`): for integers `u, m, w, d, l` and lists `x ∈ ℤ^p`, `y ∈ ℤ^q` let `T(x, y)` be
  `u ∑_{i<j} (x_i + x_j)⁴ + m ∑_{i,j} (x_i + y_j)⁴ + w ∑_{i<j} (y_i + y_j)⁴ + d ∑ x_i⁴ + l ∑ y_j⁴`
  (`SMAnchor.fourthTotal`), and let `X = ∑ x_i²`, `Y = ∑ y_j²`, `Z = ∑ x_i`. The *printed conditions*
  (`SMAnchor.HiddenBalance`) ask that for some integer `k ≠ 0` the number `k T(x, y)` be one and the same integer
  combination of `X²`, `X Y`, `Y²`, `Z² X`, `Z² Y` and `Z⁴` for all `x, y` with `∑ x_i + ∑ y_j = 0`
  (`SMAnchor.FourthSplits`), and that `6 ∣ q m + d` if `p = 2`, `6 ∣ p m + l` if `q = 2`, `6 ∣ q m + u + d` if `p = 3`
  and `6 ∣ p m + w + l` if `q = 3`. For `p = 3`, `q = 2` they hold exactly when `d = 2u + m`, `6 ∣ 3m + l` and
  `6 ∣ 2m + u + d`. If `p + q = 5`, `q ≤ p` and `N ≥ 1`, the numbers `N u, N m, N w, N d, N l` satisfy them for some
  choice of `u, m, w, d, l ∈ {1, −1}` exactly when `p = 3`, `q = 2` and `3 ∣ N`. For `p = 3`, `q = 2` the numbers
  `−2, 2, 0, −2, 0` satisfy them as well.
- **Copies under twisted colour** (`SMAnchor.twisted_dim_dvd`, `SMAnchor.twisted_copies_dvd`,
  `SMAnchor.twisted_descent_iff`, `SMAnchor.twisted_weights_fixed`): if a division algebra `D` over a field `E` acts on
  a vector space `M` over `E`, then `dim_E D` divides `dim_E M`; so `dim_E D = n²` and `dim_E M = n N` with `n ≥ 1` give
  `n ∣ N`. Let `σ` be an endomorphism of a field `L`, and let `a ≠ 0` with `σ(a) = a` not be of the form `b σ(b) σ²(b)`,
  `b ∈ L`. Then `S σ(S) σ²(S) = a^k` has a solution `S` among the `N × N` matrices over `L` exactly when `3 ∣ k N`. If
  an endomorphism `r` of a commutative ring carries a square matrix `W` to `T W T⁻¹`, it fixes `det W` and `tr W`.
- **Whole-number light rays** (`SMAnchor.no_chirality_over_two_fields`, `SMAnchor.light_ray_of_odd_copies`,
  `SMAnchor.one_copy_iff_light_ray`, `SMAnchor.light_cone_pair`): if two rational square matrices `ω` and `J` commute,
  with `ω² = −δ` and `J² = −ε`, and `δ ε` is not the square of a rational number, then `tr(ω J) = 0`. Let `a`, `b`, `c`,
  `d` be positive rational numbers, let `E = ℚ(r)` be a field with `r² = −a b c d`, and let `S₁`, `S₂` be linear maps of
  a vector space over `E` with `S₁² = −b c`, `S₂² = −c a` and `S₂ S₁ = −S₁ S₂`. If the space has dimension `2 N` with
  `N` odd, then `a x² + b y² + c z² = d t²` has a rational solution with `t ≠ 0`; and 2×2 matrices over `E` with these
  relations exist exactly when it has one. The equation `x² + y² + z² = 3 t²` has such a solution, and
  `x² + y² + 7 z² = 21 t²` has none.
- **Couplings that need five variables, and three** (`SMAnchor.wedgePair_conj`, `SMAnchor.wedgePair_decomposable`,
  `SMAnchor.coupling_two_tens_five`, `SMAnchor.coupling_two_tens_iff`, `SMAnchor.coupling_three_vectors_three`,
  `SMAnchor.coupling_three_vectors_iff`): with `ε_{ijklm}` the sign symbol (`SMAnchor.rowSign`), the coupling
  `t(A, B, w) = ∑ ε_{ijklm} A_{ij} B_{kl} w_m` of two `5 × 5` matrices and a vector is multiplied by `det g` when `A`,
  `B`, `w` are replaced by `g A gᵀ`, `g B gᵀ`, `g w`, and for `A = u vᵀ − v uᵀ` and `B = x yᵀ − y xᵀ` it is
  `4 det(u, v, x, y, z)`. A trilinear `t` of two `n × n` matrices and a vector of `ℂⁿ` that is unchanged by these
  replacements whenever `det g = 1` and `A`, `B` are antisymmetric, and is not zero at some antisymmetric `A`, `B`,
  exists exactly when `n = 5`. For `n ≠ 1`, a trilinear form on `ℂⁿ` that no `g` of determinant one changes and that is
  not zero exists exactly when `n = 3`.
- **Turning any direction into any other** (`SMAnchor.antisymm_reach_iff`, `SMAnchor.tensor_reach_iff`): for `n × n`
  complex matrices, every antisymmetric `N` is `A M + M Aᵀ` for some `A`, whichever nonzero antisymmetric `M` is given,
  exactly when `n ≤ 3`. For `k × u` complex matrices, every `N` is `X M + M Yᵀ` for some square `X` and `Y`, whichever
  nonzero `M` is given, exactly when `k ≤ 1` or `u ≤ 1`. Kac calls a module `V` of a Lie superalgebra `g` *strongly
  transitive* if it is faithful, irreducible and `g · v = V` for every nonzero even `v` (Kac 1998, p. 15), and one step
  of his classification of the simple linearly compact Lie superalgebras uses that "`Λ²sl_n` is strongly transitive
  only for `n = 2` and `3`" (p. 43), where the centre of the even part acts by scalars. The first theorem is the
  condition `g · v = V` in that statement, for all matrices; the proof is elementary. Read `k × u` matrices as `u`
  copies of a representation of size `k`: by the second theorem, two or more copies of a representation of size at least
  two never satisfy the condition, even when matrices act on the copies too. This is about even vectors: a module that
  is odd throughout passes with nothing to check (Kac 2002, p. 326), and those of `E(5|10)` and `E(3|6)`, the
  antisymmetric `5 × 5` and the `3 × 2` matrices, are odd throughout (pp. 327–328). The classification's list contains
  `E(3|6)`, "whose maximal compact group of automorphisms is the gauge group of the Standard Model (= a quotient of SU3
  × SU2 × U1 by a cyclic group of order 6)", and Kac adds that its representation theory "accurately predicts the number
  of generations of leptons (= 3), but not so accurately the number of generations of quarks (= 5)" (Kac 2002, p. 320).
  Neither theorem bears on that proposal: they say which even modules pass Kac's condition, and they do not explain
  three colours, or a single family, in nature.
- **One half-spinor, one net family** (`SMAnchor.half_spinor_one_family`): if `s X^c ∏_{i < m} (X^{a_i} − 1)` equals
  `N X^d ∏_{j < 5} (X^{b_j} − 1)` in `ℤ[X]`, with `s = ±1`, `N ≠ 0` and all exponents positive, then `m = 5` and
  `N = ±1`: the root `1` has multiplicity `m` on one side and `5` on the other, and the leading coefficients are `s`
  and `N`. The reading uses textbook characters. When a group acts on `ℝ^{2m}` with weights `y_j^{±1}`, the two
  half-spinors of `Spin(2m)` differ in character by `∏_j (y_j^{1/2} − y_j^{−1/2})`, and one family minus its mirror
  (the chiral spinor of `Spin(10)`, restricted to the Standard Model's group) by the same product over the five
  weights of the `5`. Along a one-parameter subgroup on which no weight is trivial, each factor becomes
  `± u^k (u^{2|α|} − 1)`. So if one half-spinor contains `N ≠ 0` net families, for any action of the Standard Model's
  group on `ℝ^{2m}`, then `m = 5` and it carries one net family or one net mirror; for `m > 5` the net number is zero.
  Three net families never come from one half-spinor; they need copies, or other structure.
- **No even unimodular Hermitian form over the lock's ring** (`SMAnchor.eisenstein_even_not_unimodular`): let
  `ω² + ω + 1 = 0` and let `H` be an `n × n` Hermitian matrix, `n ≥ 1`, with entries in `ℤ[ω]`. If `x* H x` is an even
  integer for every `x ∈ ℤ[ω]^n`, then every entry of `H` lies in `2ℤ[ω]` and `|det H| ≠ 1`, so `H` is not
  unimodular. The vectors `e_i + e_j` and `e_i + ω e_j` make both coordinates of an entry `a + bω` even. Kim, Kim
  and Park prove "a primitive even Hermitian lattice exists over the field `ℚ(√−m)` only when `m ≢ 3 (mod 4)`" with
  the same two vectors; the Lean covers `m = 3`, the lock's field, in matrix form, and adds the determinant. So a rule
  that asks for an even unimodular Hermitian lattice over the field's own ring never holds for the lock's field, in
  any rank. The statement is elementary.
- **The quaternion algebra `(2, 3)` over `ℚ` is a division algebra** (`SMAnchor.quat_two_three_anisotropic`): if
  `x² − 2y² − 3z² + 6w² = 0` in integers then `x = y = z = w = 0`. The form is the reduced norm of `x + yi + zj + wij`
  in the quaternion algebra over `ℚ` with `i² = 2`, `j² = 3` and `ij = −ji`, so that algebra has no zero divisors
  (textbook). The fact matters for one kind of rule. A Hermitian form `h` of dimension `n` over the lock's field gives
  two natural rational quadratic forms in `2n` variables, `h(x, x)` and the trace `Tr h(x, x) = 2h(x, x)`. Scaling
  a quadratic form of dimension `2n` and discriminant `d` by `2` multiplies its Hasse invariant by
  `(2, 2)^{n(2n−1)} (2, d)^{2n−1}` (textbook, not formalised). Here `(2, 2)` is trivial and `d` is `3^n` up to
  squares, so for odd `n` the two forms differ by the class of `(2, 3)`, which the theorem shows is not trivial. A
  rule stated through the Clifford algebra of "the" rational form of `h` therefore has to fix that factor `2`. The
  statement is elementary.
- **The gauge anomalies force complete families** (`SMAnchor.sm_complete_families`): let `n_Q, n_u, n_d, n_L, n_e`
  be the net numbers (copies minus mirror copies) of the left-handed fields `Q, u^c, d^c, L, e^c`. The anomalies
  `SU(3)³`, `SU(3)²U(1)`, `SU(2)²U(1)` and `U(1)³` are linear in these numbers and vanish exactly when all five are
  equal; the gravitational anomaly then vanishes, and the number of weak doublets, `3n_Q + n_L = 4N`, is even. So
  anomaly cancellation explains why the fields come in complete families and says nothing about how many: none of
  these anomalies, nor Witten's, limits `N` (for identical families, `SMAnchor.anomaly_families`). The statement is
  elementary and the argument textbook.
- **Thirty short charges of `SU(5)`, and their two balanced halves** (`SMAnchor.short_charges`,
  `SMAnchor.short_charges_balanced`, `SMAnchor.short_charges_two_halves`, `SMAnchor.balanced_three`,
  `SMAnchor.balanced_four`): a charge of the diagonal matrices of `SU(5)` is a vector of five whole numbers, read modulo
  `(1, 1, 1, 1, 1)`. Five times its squared length in the trace form is the sum of the ten squares `(xᵢ − xⱼ)²`, which
  is `10` for a root, the charge of a force carrier, and is less than `10` exactly when the entries take at most two
  neighbouring values (`SMAnchor.short_charges`). That leaves the zero charge and thirty others, `±eᵢ` and `±(eᵢ + eⱼ)`,
  in fifteen opposite pairs: the weights of `5`, `10` and their duals (textbook). Let `mᵢ` and `nᵢⱼ` be the net numbers,
  copies minus mirror copies among left-handed fields, of `eᵢ` and `eᵢ + eⱼ`. The cubic anomaly along a traceless
  diagonal direction `y` with whole-number entries is `∑ mᵢ yᵢ³ + ∑ nᵢⱼ (yᵢ + yⱼ)³`, and it vanishes for every `y`
  exactly when `mᵢ = −N` and `nᵢⱼ = N` for one whole number `N`; the anomaly with gravity then vanishes too
  (`SMAnchor.short_charges_balanced`). These are `N` copies of the `10 + 5̄` of `SMAnchor.wedge_content`, one Standard
  Model family each. No symmetry between the fifteen numbers is assumed: the diagonal directions alone make the two
  multiplets whole and tie their numbers together. Of the `2¹⁵` ways to take one charge from each pair, exactly two
  balance, the family and its mirror image (`SMAnchor.short_charges_two_halves`). The same condition with three
  variables (the weights of `3` and `3̄`) or with four (those of `4`, `4̄` and `6`) is met only by zero
  (`SMAnchor.balanced_three`, `SMAnchor.balanced_four`). That `10 + 5̄` is anomaly-free is textbook, and the statement
  is elementary. It was found after the answer was known, and it leaves `N` free.
- **The cell of the force grid, and the chessboard on its corners** (`SMAnchor.force_grid_cell`,
  `SMAnchor.force_grid_cell_corners`, `SMAnchor.forces_left_at_corner`, `SMAnchor.farthest_from_force_grid`,
  `SMAnchor.chessboard_sums_vanish`, `SMAnchor.chessboard_balances_iff`, `SMAnchor.chessboard_corners_one_family`): the
  charges of the force carriers of `SU(n)` are the vectors `eᵢ − eⱼ` of `n` places, and their whole-number combinations
  are the whole-number vectors with sum zero. Call them the force grid. Its cell, the set of points with no grid point
  nearer than the origin, is also the set of points whose product with every `eᵢ − eⱼ` is at most one, and also the
  shadow of the unit cube with `n` directions along the cube's long diagonal (`SMAnchor.force_grid_cell`). For `n ≥ 2`
  the cell has `2ⁿ − 2` corners, the shadows of the cube's corners other than the two ends of the diagonal, which fall
  on the middle (`SMAnchor.force_grid_cell_corners`). So a corner is a set of `k` places. It lies at squared distance
  `d = k(n − k)/n` from the middle, and what leaves it alone within `SU(n)` is `S(U(k) × U(n − k))`, with `n² − 1 − 2nd`
  force carriers: the farther out, the fewer forces (`SMAnchor.forces_left_at_corner`). The corners that hold half of
  the places, rounded down or up, and their shifts by grid points are exactly the points of space farthest from the grid
  (`SMAnchor.farthest_from_force_grid`). Now colour the cube's corners like a chessboard, by whether the number of their
  ones is even or odd. For `n ≥ 2`, opposite corners differ in colour and the even half is balanced, the cubes of its
  charges adding up to zero along every whole-number direction with sum zero, exactly when `n` is odd and at least five
  (`SMAnchor.chessboard_balances_iff`); the even and the odd corners agree in every power below `n`
  (`SMAnchor.chessboard_sums_vanish`). For `n = 5`, with three places of colour and two weak ones, the even half is one
  Standard Model family with a right-handed neutrino, and the odd half its antiparticles. The farthest corners, with two
  or three ones, carry `Q`, `u^c`, `e^c` and their antiparticles (`SMAnchor.chessboard_corners_one_family`), and each of
  them leaves a copy of `S(U(2) × U(3))`. The parts are known or elementary (see Source).
- **A home for the Higgs field: two mirrors on six variables** (`SMAnchor.higgs_home`, `SMAnchor.higgs_home_charges`,
  `SMAnchor.higgs_home_fields`, `SMAnchor.mirrors_keep_iff`, `SMAnchor.mirrors_flip_iff`, `SMAnchor.higgs_home_unique`,
  `SMAnchor.higgs_home_six`, `SMAnchor.higgs_home_conditions`, `SMAnchor.higgs_hexagon`,
  `SMAnchor.tilt_alone_keeps_directions`, `SMAnchor.tilt_into_mirror`, `SMAnchor.tilt_keeps_iff`,
  `SMAnchor.tilt_keeps_charge`, `SMAnchor.tilt_keeps_fields`, `SMAnchor.tilt_ends`, `SMAnchor.higgs_home_full_tilt`):
  the Higgs field is a weak doublet without colour. Among the entries of a matrix in five variables, the blocks `3 + 2`
  are the Standard Model's forces, and every entry outside them joins a colour to a weak variable, so none has the
  Higgs field's charges.
  Published gauge-Higgs unification adds a sixth variable and one hidden direction, an interval whose two ends act as
  mirrors (see Source). A mirror reverses some of the variables: it is a diagonal matrix `P` of signs. A component `A`
  of the force field survives at low energy when both mirrors keep it, `P A P = A`, and a component along the hidden
  direction survives, as a scalar field, when both flip it, `P A P = −A`. That rule is physics from the sources and is
  not proved here; what is proved is the bookkeeping that follows from it. For two mirrors and two different variables
  `i` and `j`, call the entry `(i, j)` a force when neither mirror tells `i` from `j`, a scalar when both do, and
  removed otherwise. For the pair of Lim and Maru, `diag(+, +, +, +, +, −)` and `diag(−, −, −, +, +, −)` with the
  variables ordered colour, weak, sixth, the 30 entries are 8 forces, those inside the colour block and the weak
  block, 4 scalars, those that join the weak pair to the sixth variable, and 18 removed (`SMAnchor.higgs_home`). With
  the charges of the five-variable picture, and none on the sixth variable, the 4 scalars are a weak doublet without
  colour of hypercharge `1/2` and its conjugate (`SMAnchor.higgs_home_charges`). The same holds for matrices. What
  both mirrors keep has entries only between variables that neither tells apart, and what both flip has entries only
  between variables that both tell apart (`SMAnchor.mirrors_keep_iff`, `SMAnchor.mirrors_flip_iff`); for the pair
  above these are a colour block, a weak block and one entry for the sixth variable, and the entries between the weak
  pair and the sixth variable (`SMAnchor.higgs_home_fields`). The shape is forced among mirrors of this kind. Take any
  set of variables and any two mirrors. If the forces are exactly the entries inside a colour block and inside a weak
  block, no scalar starts at a colour, and there is a scalar, then there is exactly one further variable, and the
  scalars are exactly the entries that join it to the weak block (`SMAnchor.higgs_home_unique`). With three colours and
  a weak pair the number of variables is six (`SMAnchor.higgs_home_six`), and the pair above meets the conditions
  (`SMAnchor.higgs_home_conditions`). On three variables the mirror `diag(+, +, −)` at both ends keeps 2 entries as
  forces and the other 4 as scalars (`SMAnchor.higgs_hexagon`), the weak half of a second published model. A nonzero
  value of the scalar, a tilt, is a Hermitian matrix. Alone it removes no direction: in a basis that makes it diagonal
  every diagonal matrix commutes with it (`SMAnchor.tilt_alone_keeps_directions`). With the mirrors, the sources
  replace the tilt by a turn `W` of the second mirror `P`, and a matrix that `P` keeps commutes with `W P` exactly when
  it commutes with `W` (`SMAnchor.tilt_into_mirror`). For the turn of the plane of the fifth and sixth variables by an
  angle whose sine is not zero, a diagonal matrix commutes with the turned mirror exactly when its fifth and sixth
  entries agree (`SMAnchor.tilt_keeps_iff`); of weak isospin and hypercharge only the multiples of their sum, the
  electric charge, do (`SMAnchor.tilt_keeps_charge`). In full, a matrix is kept by the first mirror and commutes with
  the turned second mirror exactly when its only entries off the diagonal lie in the colour block and its fifth and
  sixth diagonal entries agree (`SMAnchor.tilt_keeps_fields`): of what the two mirrors kept, the two entries that join
  the weak pair, the charged weak forces, and one diagonal direction are gone, and the colour block stays. With no
  turn the second mirror is unchanged, and at a half turn it is `diag(−, −, −, +, −, +)` (`SMAnchor.tilt_ends`), for
  which the forces are the 12 entries of a block of four variables (`SMAnchor.higgs_home_full_tilt`). The statements
  are elementary. The construction is the sources', nothing in it comes from arithmetic, and it was formalised after
  the answer was known.
- **The hill: the cell of a grid as one of its steps leans** (`SMAnchor.hill_base_height`, `SMAnchor.hill_dome`,
  `SMAnchor.hill_top`, `SMAnchor.hill_top_iff`, `SMAnchor.hill_height_only`, `SMAnchor.hill_mirror`,
  `SMAnchor.hill_cos`, `SMAnchor.hill_free_lean`, `SMAnchor.hill_first_touch`, `SMAnchor.hill_summit`,
  `SMAnchor.hill_summit_cube`, `SMAnchor.hill_standard_model`, `SMAnchor.hill_standard_model_cell`): a grid is the set
  of whole-number combinations of finitely many vectors, its steps, and its cell is the volume of the box that the steps
  span, the square root of the determinant of their table of overlaps (the library's `GramVolume.vol`). Add one step `w`
  to steps `u`. Its shadow is its part in the space spanned by `u`, its height is the length of the rest, which is at
  right angles to that space, and its lean is the angle between `w` and that rest. The new cell is the old cell times
  the height (`SMAnchor.hill_base_height`), so its square is the square of the old cell times `‖w‖²` minus the squared
  length of the shadow (`SMAnchor.hill_dome`). It is at most the old cell times `‖w‖` (`SMAnchor.hill_top`), and for
  independent `u` it is equal to that exactly when `w` is at right angles to the old steps (`SMAnchor.hill_top_iff`):
  among steps of one length the cell has a single top. The cell depends on the step only through its height
  (`SMAnchor.hill_height_only`), so reversing the shadow leaves it unchanged (`SMAnchor.hill_mirror`), and a step of
  length `|m|` that leans by the angle `θ` gives the old cell times `|m cos θ|` (`SMAnchor.hill_cos`). A small lean
  brings no shorter vector. Let the new step have length `m` and a shadow at most half as long, a lean of at most 30
  degrees, and add whole multiples of it to a vector of the old space that is zero or at least as long as `m`: no
  nonzero vector shorter than `m` results (`SMAnchor.hill_free_lean`). The bound is where a new vector of that length
  appears: if the shadow is `t` times a vector `x` of the old space of length `m`, the step minus `x` has squared length
  `2(1 − t)m²`, which is `m²` at `t = 1/2` (`SMAnchor.hill_first_touch`). `n` steps of length `m` span a cell of at most
  `mⁿ` (`SMAnchor.hill_summit`), and steps at right angles to one another span exactly that
  (`SMAnchor.hill_summit_cube`). For two steps of squared length `2` with overlap `−1`, the pair of a hexagon, and a
  third step of squared length `2` with overlaps `a` and `b` with them, the square of the cell is `6 − 2(a² + ab + b²)`:
  at most `6`, equal to `6` only for `a = b = 0`, and `4` at `(a, b) = (−1, 0)` (`SMAnchor.hill_standard_model`,
  `SMAnchor.hill_standard_model_cell`). The table at `a = b = 0` is that of the root lattices `A₂` and `A₁`, of the
  colour force and the weak force, side by side, and the table at `(−1, 0)` is that of the root lattice `A₃`, of `SU(4)`
  (textbook). All of this is textbook Euclidean geometry: base times height, Pythagoras, and the inequalities of
  Hadamard and Fischer, here from the library's `GramVolume.vol_sumElim` and `GramVolume.vol_sumElim_le`. Nothing in it
  comes from arithmetic, and it was formalised after the answer was known.
- **A fourth step over the hexagon and one more step** (`SMAnchor.hill_fourth_step`, `SMAnchor.hill_fourth_step_top`,
  `SMAnchor.hill_fourth_step_free`, `SMAnchor.hill_fourth_step_floor`, `SMAnchor.hill_fourth_step_landing`,
  `SMAnchor.hill_fourth_step_hypercharge`, `SMAnchor.hill_fourth_step_six`): take the three steps of
  `SMAnchor.hill_standard_model` at the top of their hill, a hexagon's pair and a third step at right angles to both,
  all of squared length `2`, and add a fourth step of squared length `2` with overlaps `a` and `b` with the pair and `c`
  with the third step. The square of the cell of the four steps is `12 − 4(a² + ab + b²) − 3c²`, the shadow of the
  fourth step is `(2a + b)/3` and `(a + 2b)/3` times the steps of the pair plus `c/2` times the third step, and the
  square of its height is the square of the cell divided by `6` (`SMAnchor.hill_fourth_step`). The square of the cell is
  at most `12`, and it is `12` only for `a = b = c = 0`, the fourth step at right angles to the other three
  (`SMAnchor.hill_fourth_step_top`). Every whole-number combination of the four steps whose coefficients are not all
  zero has squared length at least `2`, that of the steps, exactly when `|a| ≤ 1`, `|b| ≤ 1`, `|a + b| ≤ 1` and `|c| ≤
  1`: a prism over a hexagon (`SMAnchor.hill_fourth_step_free`). On that prism the square of the cell is at least `5`,
  and it is `5` exactly at the twelve corners, where `(a, b)` is one of `(1, 0)`, `(0, 1)`, `(−1, 1)`, `(−1, 0)`, `(0,
  −1)`, `(1, −1)` and `c` is `1` or `−1` (`SMAnchor.hill_fourth_step_floor`, and `SMAnchor.hill_fourth_step_landing` for
  four vectors with no shorter combination). In five whole-number coordinates the steps `(1, −1, 0, 0, 0)`, `(0, 1, −1,
  0, 0)`, `(0, 0, 0, 1, −1)` and `(0, 0, 1, −1, 0)` have the overlaps of the corner `(0, −1, −1)`. The list `(2, 2, 2,
  −3, −3)` is `2`, `4`, `3` and `6` times these steps added up, it is at right angles to the first three, and its
  squared length is `30`; so one sixth of it is the part of the fourth step at right angles to the other three, of
  squared length `5/6`. It is minus the charges `6Y = (−2, −2, −2, 3, 3)` of `SMAnchor.fiveWeights`, the hypercharges of
  a colour triplet and a weak doublet (`SMAnchor.hill_fourth_step_hypercharge`). A whole multiple of that part is a
  whole-number combination of the four steps exactly when the multiple is divisible by `6`
  (`SMAnchor.hill_fourth_step_six`). The table of overlaps at the corner is that of the root lattice `A₄`, of `SU(5)`,
  which contains `SU(3) × SU(2) × U(1)` (textbook; Ramond). All of this is textbook lattice geometry. The five
  coordinates are put in by hand, nothing in it comes from arithmetic, and it was formalised after the answer was known.
- **A grid of spacetime points: the ruler with no gaps, its mirrors and one family**
  (`SMAnchor.spacetime_ruler_mirrors`, `SMAnchor.spacetime_ruler_forced`, `SMAnchor.spacetime_ruler_overlaps`,
  `SMAnchor.spacetime_ruler_gap_free`, `SMAnchor.spacetime_frame`, `SMAnchor.spacetime_frame_ruler`,
  `SMAnchor.spacetime_basic_mirrors`, `SMAnchor.spacetime_mirror`, `SMAnchor.spacetime_corners`,
  `SMAnchor.spacetime_corner_mirrors`, `SMAnchor.spacetime_corner_six`, `SMAnchor.spacetime_cell`,
  `SMAnchor.spacetime_cell_symmetry`, `SMAnchor.spacetime_cell_family`, `SMAnchor.spacetime_cell_balanced`,
  `SMAnchor.spacetime_cell_two_orientations`): take the four steps `SMAnchor.fiveSteps` of the last item, lists of five
  whole numbers, and measure them with other rulers. A ruler here, unlike the rulers of site fields above, gives a whole
  number, the overlap, to two lists, the same in either order and additive in each; the value of a list is its overlap
  with itself, two lists are at right angles when their overlap is `0`, and the grid is the set of whole-number
  combinations of the four steps. The rulers `SMAnchor.fiveRuler f`, the plain overlap `∑ xᵢyᵢ` plus `f` times the
  product of the sums of the first three entries of the two lists, are unchanged when the first two coordinates of both
  lists are exchanged, or the second and third, or the last two, and on the four steps their table is the plain one with
  `f` added to the value of the fourth step (`SMAnchor.spacetime_ruler_mirrors`). Conversely, a ruler that is unchanged
  by those exchanges and gives the value `2` to the first step and to the third has that table, with only the value of
  the fourth step left free (`SMAnchor.spacetime_ruler_forced`). The overlaps of the combination `m₀s₀ + m₁s₁ + m₂s₂ +
  m₃s₃` with the four steps are `2m₀ − m₁`, `−m₀ + 2m₁ − m₃`, `2m₂ − m₃` and `−m₁ − m₂ + (2 + f)m₃`
  (`SMAnchor.spacetime_ruler_overlaps`), and every list of four whole numbers arises in this way exactly when `f = −1`:
  only that ruler has no gaps (`SMAnchor.spacetime_ruler_gap_free`). For `f = −1` the four lists `(1, 0, 0, −1, 0)`,
  `(0, 1, 0, −1, 0)`, `(0, 0, 1, −1, 0)` and `(−1, −1, −1, 2, 1)` are at right angles to one another, the first three of
  value `1` and the fourth of value `−1`; each is a whole-number combination of the steps and each step of them; and on
  combinations of these four lists the ruler is `x₀y₀ + x₁y₁ + x₂y₂ − x₃y₃`, that of the whole-number points of a
  spacetime with three directions of space and one of time (`SMAnchor.spacetime_frame`,
  `SMAnchor.spacetime_frame_ruler`). In these coordinates the four steps are `(1, −1, 0, 0)`, `(0, 1, −1, 0)`, `(−1, −1,
  −1, −1)` and `(0, 0, 1, 0)`, of values `2, 2, 2, 1`, and the charges `6Y = (−2, −2, −2, 3, 3)` of
  `SMAnchor.fiveWeights` are the list `(1, 1, 1, 3)`, of value `−6` (`SMAnchor.spacetime_frame`,
  `SMAnchor.spacetime_basic_mirrors`). The mirror in a list `v` is the map `x ↦ x − 2(x·v)/(v·v) v`, which reverses `v`
  and fixes the lists at right angles to it. For a whole-number list `v` that has overlap `1` with some whole-number
  list, it takes whole-number lists to whole-number lists exactly when the value of `v` is `1`, `−1`, `2` or `−2`
  (`SMAnchor.spacetime_mirror`). The lists at right angles to three of the four steps are the multiples of one list, a
  corner: `(0, 0, 0, 1)`, `(1, 1, 1, 3)`, `(1, 1, 0, 2)` and `(1, 0, 0, 1)` (`SMAnchor.spacetime_corners`), of values
  `−1`, `−6`, `−2` and `0` (`SMAnchor.spacetime_basic_mirrors`). A list at right angles to the corner `(1, 1, 1, 3)` has
  value at least `0` and never `1`, and it has value `2` exactly when it is one of `±(1, −1, 0, 0)`, `±(1, 0, −1, 0)`,
  `±(0, 1, −1, 0)` and `±(1, 1, 1, 1)` (`SMAnchor.spacetime_corner_mirrors`): the six roots of `A₂` and the two of `A₁`,
  the root systems of the colour force and of the weak force (textbook). A whole-number list is a whole-number
  combination of the three steps through that corner and of the corner itself exactly when `6` divides its overlap with
  the corner (`SMAnchor.spacetime_corner_six`). Around the corner there are six lists of value `1`, each with overlap
  `1` with the corner; three of value `0`, each at right angles to four of the six; two of value `−1`, each at right
  angles to three; and three of value `−2`, each at right angles to two (`SMAnchor.spacetime_cell`). The mirrors in the
  three steps through the corner take each of these four kinds to itself and reach every list of a kind from the first
  (`SMAnchor.spacetime_cell_symmetry`). The overlaps of a list with the three steps through the corner and with the
  corner are four whole numbers, its charges. For the six lists of value `1`, the three of value `−2`, the three of
  value `0` reversed, the two of value `−1` and the corner reversed, they are together exactly the fifteen charges of
  one family `SMAnchor.smFamily` (`SMAnchor.spacetime_cell_family`); read off kind by kind (by hand), they are the
  charges of the quark doublet, the anti-up quark, the anti-down quark, the lepton doublet and the anti-electron. With
  whole numbers of copies of the five kinds, the sums of all products of three entries of the lists vanish exactly for
  whole multiples of that family (`SMAnchor.spacetime_cell_balanced`), and with each kind taken once, forwards or
  reversed, exactly for the family and for the family reversed (`SMAnchor.spacetime_cell_two_orientations`). This is the
  cubic balance of the four charges (by hand), which forces complete families by `SMAnchor.sm_complete_families`. The
  lattice geometry is published: the whole-number points of this spacetime are the odd lattice `I₃,₁`, that four mirrors
  generate all its symmetries that keep the direction of time is a theorem of Wall (1964), quoted by Lee together with
  the finite groups of such symmetries, and the lists at right angles to the corner are the case `E₃ = A₁ × A₂` of a
  series of Friedman and Morgan, who attach to this lattice the group `E₃ ×_{Z/6} ℂ*`, whose compact form is the
  Standard Model's group with its lock of six (by hand); none of these sources mentions the charges of a family. Papers
  on magnetic monopoles do: written in the five coordinates of the grid, the five kinds of lists around the corner are,
  up to sign, the charges of the magnetic monopoles of a theory with the group `SU(5)` broken to the Standard Model's
  group that are stable in the classical theory if one part of the Higgs field that breaks `SU(5)` is much lighter than
  another, as printed by Liu and Vachaspati (by hand), and the match of those monopoles with one family is Vachaspati's
  (1995). The five coordinates are put in by hand, nothing in it comes from arithmetic, and it was formalised after the
  answer was known.
- **The ruler with no gaps exists only for the split `2 + 3`** (`SMAnchor.split_ruler_symm`,
  `SMAnchor.split_ruler_inside`, `SMAnchor.split_ruler_five`, `SMAnchor.split_gap_free_iff`,
  `SMAnchor.split_gap_free_arith`, `SMAnchor.split_gap_free_two_three`, `SMAnchor.split_gap_free_one`,
  `SMAnchor.split_gap_free_five`): ask the question of the last item for every split into two blocks. Take `m + n`
  places, `m` in a first block and `n` in a second. A list gives a whole number to each place, and the grid is the set
  of lists whose entries add up to `0`; for the split `3 + 2` these are the whole-number combinations of the four steps
  of the last item (by hand). The ruler `SMAnchor.splitRuler f` gives two lists the plain overlap `∑ xᵢyᵢ` plus `f`
  times the product of the sums of their first blocks. It gives the same overlap in either order
  (`SMAnchor.split_ruler_symm`). It is the plain overlap whenever the first block of the second list adds up to `0`
  (`SMAnchor.split_ruler_inside`). A step inside a block, a list with one entry `1` and one entry `−1` in the same block
  and `0` elsewhere, is such a list, so every `f` gives these steps the value `2` and the plain overlaps with one
  another (by hand). For the split `3 + 2` the ruler is `SMAnchor.fiveRuler f` of the last item
  (`SMAnchor.split_ruler_five`). The ruler has no gaps on the grid, `SMAnchor.SplitGapFree`, when every list `c` of
  whole numbers is matched by a list `x` of the grid: the overlap of `x` with each list `y` of the grid is `∑ cᵢyᵢ`.
  When both blocks have at least one place, that holds exactly when `m + n + fmn` is `1` or `−1`
  (`SMAnchor.split_gap_free_iff`). When both blocks have at least two places, `m + n + fmn` is `1` or `−1` only for the
  sizes `2` and `3`, in either order, and `f = −1` (`SMAnchor.split_gap_free_arith`). So among these rulers on these
  grids exactly one has no gaps, up to the order of the blocks (`SMAnchor.split_gap_free_two_three`). It is the ruler of
  the last item: for the split `3 + 2`, no gaps in this sense and in the sense of `SMAnchor.spacetime_ruler_gap_free`
  hold for the same `f` (`SMAnchor.split_gap_free_five`). With a first block of one place the ruler with `f = −1` has no
  gaps whatever the size of the second block (`SMAnchor.split_gap_free_one`), so the condition on the sizes cannot be
  dropped. The family of rulers is put in by hand, the statements are about two blocks only, and they were formalised
  after the answer was known.
- **The corner `(1, 1, 1, 3)` is the direction of time that spreads the grid of spacetime points widest**
  (`SMAnchor.spacetime_mirror_keeps`, `SMAnchor.spacetime_corner_spacing`, `SMAnchor.spacetime_corner_shortest`,
  `SMAnchor.spacetime_corner_widest`, `SMAnchor.spacetime_spacing_bound`, `SMAnchor.spacetime_spacing_unique`): take the
  grid of whole-number spacetime points of the item before the last, with the ruler `x·y = x₀y₀ + x₁y₁ + x₂y₂ − x₃y₃`. A
  list `t` of negative value is a direction of time. An observer who moves along `t` measures a list `p` by the square
  of its ordinary length, which is the value of the part of `p` at right angles to `t` minus the value of the part along
  `t`: `p·p + 2(p·t)²/(−t·t)` (textbook). It is positive for every nonzero list (by hand). The spacing of the grid for
  `t` is the smallest squared length of a nonzero whole-number list; it does not change when `t` is multiplied by a
  number, and it depends on `t`. The Lean statements avoid the division: `SMAnchor.stLength t p` is `(p·p)(−t·t) +
  2(t·p)²`, which is `−t·t` times the squared length. For the corner `(1, 1, 1, 3)`, the list of the charges `6Y`, of
  value `−6`, every nonzero whole-number list has `stLength` at least `8`, so squared length at least `8/6 = 4/3`, and
  `stLength` is `8` exactly for eighteen lists: `±(1, 0, 0, 0)`, `±(0, 1, 0, 0)`, `±(0, 0, 1, 0)`, `±(0, 1, 1, 1)`,
  `±(1, 0, 1, 1)`, `±(1, 1, 0, 1)`, `±(1, 0, 0, 1)`, `±(0, 1, 0, 1)` and `±(0, 0, 1, 1)`
  (`SMAnchor.spacetime_corner_spacing`). These are the six lists of value `1` and the three of value `0` around the
  corner, and their negatives (`SMAnchor.spacetime_corner_shortest`). So the spacing for the corner is `4/3`;
  `SMAnchor.spacetime_corner_widest` states the bound in the form used below. For every whole-number direction of time
  some nonzero whole-number list has squared length at most `4/3` (`SMAnchor.spacetime_spacing_bound`), so no
  whole-number direction of time has a larger spacing. The mirror in a list `v` of value `2`, the map `x ↦ x − (x·v)v`,
  keeps the ruler, undoes itself, and keeps `stLength` when the direction of time and the list are both moved
  (`SMAnchor.spacetime_mirror_keeps`). A whole-number direction of time with spacing `4/3` is taken by finitely many
  such mirrors, one after another, to a list `(±c, ±c, ±c, ±3c)` with `c` a positive whole number: a positive multiple
  of the corner, up to the signs of its entries (`SMAnchor.spacetime_spacing_unique`). For all real directions of time
  the result is published: the largest spacing is `4/3`, and it is reached at one point up to the symmetries of the
  grid, the corner `(1, 1, 1, 3)` (Bavard 2007). The Lean statements cover the directions of time with whole-number
  entries, their proof follows his in elementary form, and they were formalised after the answer was known. Eighteen
  counts lists of charges, not families.
- **If only light rays are counted, another direction of time spreads the grid widest**
  (`SMAnchor.spacetime_light_tick`, `SMAnchor.spacetime_light_corner`, `SMAnchor.spacetime_light_bound`,
  `SMAnchor.spacetime_light_unique`): the last item counts every nonzero list. Count only the nonzero lists of value
  `0`, the light rays. For the direction of time `(0, 0, 0, 1)` each of them has squared length at least `2`, and
  `(1, 0, 0, 1)` has exactly `2` (`SMAnchor.spacetime_light_tick`). For the corner `(1, 1, 1, 3)` the light rays
  `(1, 0, 0, 1)`, `(0, 1, 0, 1)` and `(0, 0, 1, 1)` have squared length `4/3` (`SMAnchor.spacetime_light_corner`). For
  every whole-number direction of time some light ray has squared length at most `2` (`SMAnchor.spacetime_light_bound`),
  and a direction for which none is shorter than `2` is taken by finitely many mirrors in lists of value `2` to a
  multiple of `(0, 0, 0, 1)` (`SMAnchor.spacetime_light_unique`). For all real directions of time this is published in
  the paper used for the last item: with one to four directions of space the largest value is `2`, reached only at
  `(0, …, 0, 1)` up to the symmetries of the grid, and there the grid with its squared lengths is the plain cubic grid
  (Bavard 2007, Proposition 3.4 and Table 4). So the corner `(1, 1, 1, 3)` is singled out by the widest spacing of all
  lists, and not by the widest spacing of the light rays. The statements were written after the answer was known.
- **The three force strengths do not meet, with the known particles or with the further ones of `SU(5)`**
  (`SMAnchor.known_particles_no_meeting`, `SMAnchor.strength_gap_measured`, `SMAnchor.extra_slopes_no_meeting`,
  `SMAnchor.extra_field_no_meeting`): followed upward in energy, the inverse strengths of hypercharge (in the units of
  unification), of the weak force and of colour move, to first order, along straight lines in the logarithm of the
  energy, and with the known particles the slopes are `−41/10`, `19/6` and `7` (textbook; lines and slopes are quoted,
  not derived). So the gap between hypercharge and the weak force closes at the rate `109/15` and the gap between the
  weak force and colour at the rate `23/6`, in the ratio `115/218`, about `0.53`. If the second gap is more than
  `115/218` of the first, colour differs wherever hypercharge and the weak force agree
  (`SMAnchor.known_particles_no_meeting`). The measured gaps are in the ratio `0.72` and satisfy this
  (`SMAnchor.strength_gap_measured`). Above its mass a further particle changes the three slopes by `d₁`, `d₂` and `d₃`.
  As long as `d₂ − d₃ ≤ (115/218)(d₁ − d₂)`, the strengths still do not meet, whatever its mass
  (`SMAnchor.extra_slopes_no_meeting`). Higgs-like fields with the charges of the force carriers that a unified group
  `SU(5)` adds to the known ones, a colour triplet and weak pair of hypercharge `5/6`, have `d₂ − d₃ = (d₁ − d₂)/2`, so
  no number of them makes the strengths meet (`SMAnchor.extra_field_no_meeting`).
- **In the grid of spacetime points the list of the Higgs field is one whole step of time**
  (`SMAnchor.spacetime_tick_nearest`, `SMAnchor.spacetime_tick_mirrors`, `SMAnchor.spacetime_tick_charge`,
  `SMAnchor.spacetime_family_lists`, `SMAnchor.spacetime_tick_masses`, `SMAnchor.spacetime_tick_pairs`,
  `SMAnchor.spacetime_five`): take again the grid of whole-number spacetime points with its corner `(1, 1, 1, 3)` and
  the lists around it that carry the charges of one family. The Higgs field has the charges of the lepton doublet
  reversed (textbook). So the list of its part without electric charge is, up to its sign, the first of the two lists of
  the lepton doublet, `(0, 0, 0, 1)`: one whole step of time (by hand), called the tick, `SMAnchor.stTick`. A list of
  value `−1` has overlap at least `3` in size with the corner, and overlap `−3` exactly if it is `(0, 0, 0, 1)` or
  `(1, 1, 1, 2)` (`SMAnchor.spacetime_tick_nearest`). Of the eight lists of value `2` at right angles to the corner, the
  six of the colour force are at right angles to the tick and the two of the weak force are not; the list `(1, 1, 1, 0)`
  is at right angles to the tick and to those six (`SMAnchor.spacetime_tick_mirrors`). For every list, three times the
  weak charge plus the charge `6Y` is `−2` times the sum of the first three entries, so that these three entries fix the
  electric charge (`SMAnchor.spacetime_tick_charge`). The fifteen lists `SMAnchor.stFamilyLists` have the fifteen
  charges of one family (`SMAnchor.spacetime_family_lists`), and exactly seven pairs of them add up to the tick or to
  its reverse (`SMAnchor.spacetime_tick_pairs`). Read off the charges (by hand), these are the pairs that a mass term
  joins: the down quark and the up quark in three colours each, and the electron; the list of the neutrino is the tick
  itself (`SMAnchor.spacetime_tick_masses`). Five lists that add up to nothing, three of value `0` and two of value
  `−1`, give the family as the sums of two of them and the reverses of single ones (`SMAnchor.spacetime_five`), which is
  the bookkeeping of `SU(5)` (textbook). With the textbook Higgs mechanism the statements on the eight lists and on
  `(1, 1, 1, 0)` say that the gluons and the photon stay without mass and the W particles and the Z do not (by hand). No
  mass follows, and the statements were written after the answer was known.
- **With a direction of time asked for, `2 + 3` is the only split for blocks of any sizes**
  (`SMAnchor.split_ruler_one_first`, `SMAnchor.split_ruler_one_last`, `SMAnchor.split_ruler_one_two`,
  `SMAnchor.split_ruler_two_one`, `SMAnchor.split_gap_free_time`, `SMAnchor.split_gap_free_spacetime`,
  `SMAnchor.split_time_lists`): the item on the splits needed at least two places in each block. Here that condition is
  replaced by properties of the ruler. Call a list of the grid of negative value a direction of time and one of positive
  value a direction of space. With a block of one place and `f = −1` the value of a list of the grid is a sum of
  squares, so there is no direction of time (`SMAnchor.split_ruler_one_first`, `SMAnchor.split_ruler_one_last`); for the
  sizes `1` and `2` and `f = −2` it is `−2` times the product of the two entries of the larger block, so it is even
  (`SMAnchor.split_ruler_one_two`, `SMAnchor.split_ruler_two_one`). If `SMAnchor.splitRuler f` has no gaps and there are
  directions of time and of space, the sizes are `2` and `3` with `f = −1`, or `1` and `2` with `f = −2`, in either
  order (`SMAnchor.split_gap_free_time`). If some list has an odd value as well, the sizes are `2` and `3` and the grid
  is that of whole-number spacetime points (`SMAnchor.split_gap_free_spacetime`). Lists with these values exist in the
  cases named (`SMAnchor.split_time_lists`). For five places: the split `4 + 1` has a ruler with no gaps but no
  direction of time, and the split `3 + 2` has both.
- **The three corners of negative value differ in their mirrors** (`SMAnchor.spacetime_tick_corner`,
  `SMAnchor.spacetime_middle_corner`, `SMAnchor.spacetime_corner_triples`, `SMAnchor.spacetime_corner_cubic`,
  `SMAnchor.spacetime_corner_cubic_odd`): the mirror pattern of the grid of whole-number spacetime points has the
  corners `(0, 0, 0, 1)`, `(1, 1, 1, 3)` and `(1, 1, 0, 2)` of negative value (`SMAnchor.spacetime_corners`). At right
  angles to `(0, 0, 0, 1)` there are six lists of value `1` and twelve of value `2` (`SMAnchor.spacetime_tick_corner`),
  at right angles to `(1, 1, 0, 2)` four of value `1` and six of value `2` (`SMAnchor.spacetime_middle_corner`), and at
  right angles to `(1, 1, 1, 3)` none of value `1` and eight of value `2` (`SMAnchor.spacetime_corner_mirrors`). At the
  first two of these corners three of the lists are at right angles to one another; at `(1, 1, 1, 3)` no three are
  (`SMAnchor.spacetime_corner_triples`). The mirrors in the eight lists there keep the cubic
  `(2x₀ − x₁ − x₂)(2x₁ − x₀ − x₂)(2x₂ − x₀ − x₁)` (`SMAnchor.spacetime_corner_cubic`), which changes sign when a list is
  reversed and is not `0` for the list `(1, 1, −2, 0)` at right angles to the corner
  (`SMAnchor.spacetime_corner_cubic_odd`). So at `(1, 1, 1, 3)`, and only there, the reversal of the lists at right
  angles to the corner is not a product of the mirrors of the corner (by hand).
- **An axion's couplings are a ruler on the grid of `3 + 2` places** (`SMAnchor.axion_rule_iff`,
  `SMAnchor.block_ruler_symm`, `SMAnchor.block_ruler_split`, `SMAnchor.block_gap_free_split`,
  `SMAnchor.axion_ruler_parts`, `SMAnchor.block_gap_free_iff`, `SMAnchor.axion_gap_free_above`,
  `SMAnchor.axion_gap_free_six`, `SMAnchor.axion_gap_free_below`, `SMAnchor.block_ruler_one_place`,
  `SMAnchor.axion_light_number`, `SMAnchor.axion_light_below`, `SMAnchor.axion_light_above`): an axion is a hypothetical
  light particle, looked for as a possible form of dark matter; none has been seen. It would couple to colour, to the
  weak force and to hypercharge, counted as `6Y`, through three whole numbers `K₃`, `K₂` and `K₁`; for axions made
  partly of Higgs fields, the DFSZ type, only the couplings to colour and to light after the weak force breaks have a
  meaning (Choi, Forslund, Lam and Shao 2023, p. 6). When the group is that of one family, with its lock of six, they
  obey the published rule that `K₁` is a multiple of `6` and `24K₃ + 18K₂ + K₁` a multiple of `36` (the same paper).
  This says exactly that `K₁ = 12K₃ + 18K₂ + 36r` for a whole number `r` (`SMAnchor.axion_rule_iff`), and three whole
  numbers `K₃`, `K₂` and `r` are a ruler on the grid of the splits. On `m + n` places `SMAnchor.blockRuler p q r` gives
  two lists `p` times the plain overlap of their first blocks, plus `q` times that of their second blocks, plus `r`
  times the product of the sums of their first blocks; the order of the two lists does not matter
  (`SMAnchor.block_ruler_symm`). For `p = q = 1` it is the ruler of the splits, with the same sense of no gaps
  (`SMAnchor.block_ruler_split`, `SMAnchor.block_gap_free_split`). For `3 + 2` places and the factors `K₃`, `K₂` and
  `r`, `36` times the value of a list of the grid is a colour part with factor `12K₃`, a weak part with factor `18K₂`
  and a hypercharge part with factor `K₁` (`SMAnchor.axion_ruler_parts`). With at least one place in each block,
  `SMAnchor.blockRuler p q r` has no gaps exactly when `p = ±1` or `m = 1`, `q = ±1` or `n = 1`, and
  `np + mq + mnr = ±1` (`SMAnchor.block_gap_free_iff`). For `3 + 2` this leaves, up to an overall sign, `(1, 1, −1)`,
  the ruler of whole-number spacetime points, and `(1, −1, 0)` (`SMAnchor.axion_gap_free_above`); they are the choices
  with `|K₃| = |K₂| = 1` and `|K₁| = 6` (`SMAnchor.axion_gap_free_six`). When the Higgs field takes its value the weak
  force breaks, and the magnetic charges that stay free are the lists whose last entry is `0` (textbook), a grid of
  `3 + 1` places. There the ruler has no gaps exactly when `K₃ = ±1` and `K₂ + r = 0` (`SMAnchor.axion_gap_free_below`),
  and it is then the plain overlap of three whole numbers up to its sign (`SMAnchor.block_ruler_one_place`); so of the
  two rulers only the first passes both tests. How strongly an axion of a given mass couples to light goes with the size
  of `E/N − 1.92(4)`, where the `1.92` comes from mixing with the pion (the same paper, eq. (3.2)); the three whole
  numbers fix `E/N`, here `SMAnchor.axionLight`, which is `2/3 + 2(K₂ + r)/K₃` (`SMAnchor.axion_light_number`). No gaps
  after the weak force breaks gives `E/N = 2/3` (`SMAnchor.axion_light_below`), no gaps before it breaks gives `2/3` or
  `−4/3`, and the couplings of `SU(5)`, whose ruler has gaps, give `8/3` (`SMAnchor.axion_light_above`); at the same
  mass `2/3` is the stronger coupling of the two, about `1.25` against `0.75` in size. That an axion exists and that its
  ruler has no gaps are assumptions, no mass follows, and the statements were written after the answer was known.
- **Among the splits into two blocks of at least two places, only `3 + 2` keeps such a ruler free of gaps when a Higgs
  field with one list of charges takes its value** (`SMAnchor.block_gap_free_two_scales`,
  `SMAnchor.block_gap_free_swap`, `SMAnchor.block_gap_free_one`, `SMAnchor.block_gap_free_charge`,
  `SMAnchor.block_gap_free_any_charge`, `SMAnchor.axion_higgs_list`): ask for no gaps both before and after one place is
  taken from the second block. With at least two places in the first block, and at least one left in the second, that
  happens only for `3 + 2` places and `±(1, 1, −1)` (`SMAnchor.block_gap_free_two_scales`). Exchanging the two blocks
  changes nothing (`SMAnchor.block_gap_free_swap`), and with a first block of one place every size of the second is
  possible (`SMAnchor.block_gap_free_one`), so the condition on the first block is needed. The charges of the Higgs
  field need not be chosen for this. Let a ruler have no gaps on the grid, and let a Higgs field have any list of
  charges for which some list of the grid has charge `1`. When the field takes its value, the lists of charge `0` stay
  free (textbook). The ruler has no gaps on them exactly when the list of the grid that matches the charges of the field
  has value `1` or `−1` (`SMAnchor.block_gap_free_charge`), and with at least two places in each block that happens only
  for `3 + 2` places, in either order, and `±(1, 1, −1)` (`SMAnchor.block_gap_free_any_charge`). For the Higgs field of
  the Standard Model the matching list is `(1, 1, 1; −2, −1)`, of value `−1` (`SMAnchor.axion_higgs_list`); in the
  coordinates of `SMAnchor.spacetime_frame` it is the tick `(0, 0, 0, 1)` reversed (by hand). The two blocks and the
  single list of charges are put in by hand, three is the number of colours and not a number of families, and the
  statements were written after the answer was known.
- **Only a part of an axion's ruler could be measured** (`SMAnchor.axion_phase_fields`, `SMAnchor.axion_phase_ruler`,
  `SMAnchor.axion_same_below_iff`, `SMAnchor.axion_gap_free_once`, `SMAnchor.axion_gap_free_form`,
  `SMAnchor.axion_time_every_form`): the three couplings of an axion are not physical one by one. Quarks and leptons can
  be given a phase that turns with the axion, and this moves a part of the couplings into a direct coupling of the axion
  to quarks and leptons (Choi, Forslund, Lam and Shao 2023, footnote 8; Reece 2023, §4.2). For one family, a change that
  keeps the masses of the quarks and of the charged leptons free of the axion adds a multiple of `(0, 1, −18)` to
  `(K₃, K₂, K₁)` (`SMAnchor.axion_phase_fields`; Bonilla, Brivio, Gavela and Sanz 2021, eqs. (2.10) and (2.11), for the
  changes by baryon number and by lepton number). With three families that all mix, phases alone add only multiples of
  `(0, 3, −54)`, where the `3` is the number of families put in, and the other multiples of `(0, 1, −18)` need a direct
  coupling to baryon or lepton number (by hand). On the ruler the change is `(K₃, K₂, r) ↦ (K₃, K₂ + n, r − n)`, and
  `E/N` stays the same (`SMAnchor.axion_phase_ruler`); two rulers agree after the weak force breaks exactly when they
  differ in this way (`SMAnchor.axion_same_below_iff`). So, as long as nothing but the weak force itself breaks baryon
  number, no gaps after the weak force breaks is a property of the axion, and no gaps before it breaks is a property of
  the way its couplings are written: of the rulers that differ in this way at most one has no gaps on `3 + 2` places
  (`SMAnchor.axion_gap_free_once`). With `K₃ = 1` and `E/N = 2/3` they are `(1, q, −q)`; only the one with `q = 1` has
  no gaps (`SMAnchor.axion_gap_free_form`), and for a whole number `q` each has a list of negative value except
  `(1, 0, 0)` (`SMAnchor.axion_time_every_form`), the ruler of one heavy quark with the charge of the down quark (by
  hand). The statements were written after the answer was known.
- **A ruler may leave a force alone, and no gaps has a meaning for the string of an axion**
  (`SMAnchor.block_seen_of_gap_free`, `SMAnchor.block_seen_first_only`, `SMAnchor.axion_seen_above`,
  `SMAnchor.axion_seen_below`, `SMAnchor.axion_seen_light`): an axion has a string, a line around which it makes one
  full turn, and the string has to carry fields that make up for the charge that the couplings take out of the space
  around it (textbook). Heidenreich, Reece and Rudelius (2021, appendix B) build the case with the smallest number of
  new fields, one periodic field for each gauge field, and note that it makes sense when the table of the couplings is
  unimodular; for the diagonal gauge fields that is the condition of no gaps (by hand). It is a condition of simplicity
  and not of consistency. A string can also leave a force alone, so ask for no gaps only among the charges that the
  ruler sees. `SMAnchor.BlockGapFreeSeen` asks for a match only for the lists of whole numbers that give `0` on every
  list of the grid whose overlap with the whole grid is `0`. A ruler with no gaps has this property
  (`SMAnchor.block_seen_of_gap_free`). For `K₃ ≠ 0` and `3 + 2` places it adds only `±(1, 0, 0)` to the rulers with no
  gaps (`SMAnchor.axion_seen_above`); on `3 + 1` places, after the weak force breaks, it adds nothing
  (`SMAnchor.axion_seen_below`), so `E/N` is `2/3` again (`SMAnchor.axion_seen_light`). The ruler `±(1, 0, 0)` has the
  property for every size of the first block and at least one place in the second (`SMAnchor.block_seen_first_only`), so
  it does not pick `3 + 2`. No string of an axion has been seen, and the statements were written after the answer was
  known.
- **A sign change and an element of order three give every shear along one light ray, and leave an image of at most
  two elements** (`SMAnchor.shear_mem_of_signs`, `SMAnchor.shear_ker_of_signs`, `SMAnchor.hom_image_two`): take the
  Hermitian form
  `h(v, w) = Σ v_i w̄_{4−i}` on `ℤ[ω]⁵` in the basis `e₁, e₂, u, f₂, f₁`, which is `H ⊕ H ⊕ ⟨1⟩`, of signature
  `(3, 2)`, and let `Γ` (`SMAnchor.eisSU`) be the matrices `A + Bω` with whole-number `A` and `B` that preserve it and
  have determinant one. Over `ℤ[ω]` the form is diagonal: in the basis `−ωe₁ + f₁`, `−ωe₂ + f₂`, `u`, `−ω²e₁ − f₁`,
  `−ω²e₂ − f₂` it is `diag(1, 1, 1, −1, −1)` (`SMAnchor.noShuffle_diagonal`). In that basis the sign changes
  `s₁ = diag(1, 1, 1, −1, −1)` and `s₂ = diag(1, −1, −1, 1, 1)` and the elements `t₁ = diag(1, 1, 1, ω, ω²)` and
  `t₂ = diag(1, ω², ω, 1, 1)` of order three lie in `Γ`, and so does every shear along `e₁`
  (`SMAnchor.noShuffle_mem`). Such a shear fixes `e₁`, sends each `v` among `e₂, u, f₂` to `v − h(v, x)e₁` and sends
  `f₁` to `f₁ + x − ze₁`, for `x` in the span of `e₂, u, f₂` and `z + z̄ = h(x, x)`. A subgroup of `GL₅` normalised by
  `Γ` that contains `s₁` or `s₂`, and `t₁` or `t₂`, contains every shear along `e₁`; so a homomorphism from `Γ` that
  kills `s₁` or `s₂`, and `t₁` or `t₂`, kills every shear along `e₁`. The shears along `e₁` generate `Γ` up to one sign
  change: if `1` and `ω` are independent over `ℤ`, as in `ℂ`, a subgroup of `GL₅` normalised by `Γ` that contains every
  shear along `e₁` contains `g` or `gδ` for each `g` in `Γ`, where `δ = diag(−1, 1, 1, 1, −1)` in the basis
  `e₁, e₂, u, f₂, f₁` lies in `Γ` (`SMAnchor.mem_or_flip_of_shears`, `SMAnchor.mem_signFlip`). So a homomorphism `f`
  from `Γ` that kills every shear along `e₁` takes only the values `1` and `f(δ)` (`SMAnchor.hom_eq_of_shears`), and
  one that kills `s₁` or `s₂`, and `t₁` or `t₂`, has an image with at most two elements (`SMAnchor.hom_image_two`).
  The statement is elementary.
- **No homomorphism from that group cycles three things** (`SMAnchor.hom_image_two_of_facts`,
  `SMAnchor.hom_perm_three_image_two`, `SMAnchor.hom_perm_three_sq`): in the basis above in which the form is
  `diag(1, 1, 1, −1, −1)`, the quarter turn `z` that fixes the first, fourth and fifth vectors, sends the second to the
  third and the third to minus the second lies in `Γ`; it squares to `s₂`, commutes with `t₁` and inverts `t₂`. So if
  every element of a group `H` whose fourth power is `1` has square `1`, and no element of `H` inverts one element of
  order three while commuting with another, a homomorphism `f` from `Γ` to `H` kills `s₂`, and `t₁` or `t₂`, and takes
  only the values `1` and `f(δ)` when `1` and `ω` are independent over `ℤ`. Both facts hold in the group of
  permutations of three things, so a homomorphism from `Γ` to that group sends every element to the identity or to one
  and the same swap, and sends no element to a cycle of all three. The statement is elementary.
- **A homomorphism from that group to a commutative group takes at most two values** (`SMAnchor.hom_comm_image_two`,
  `SMAnchor.hom_comm_sq`): the quarter turn `y` that in the same basis fixes the last three vectors, sends the first to
  the second and the second to minus the first also lies in `Γ`, with `y z y⁻¹ = z y⁻¹ z⁻¹` and `(z y⁻¹)³ = 1`. So a
  homomorphism `f` from `Γ` to a commutative group kills `s₂` and `t₂`, and takes only the values `1` and `f(δ)` when
  `1` and `ω` are independent over `ℤ`. The square of every value is `1`, so a homomorphism to the nonzero complex
  numbers takes only the values `1` and `−1`. The statement is elementary.
- **The Standard Model's fibre** (`SMAnchor.fibre_twin`): F-theory attaches a gauge theory to a space fibred in curves
  of genus one. Curves that are hypersurfaces in the toric surface of one of the sixteen reflexive polygons `F₁, …, F₁₆`
  give sixteen such constructions, linked by 22 toric Higgsings, steps to a smaller gauge group
  (`SMAnchor.fibreHiggsings`). The relabelling `F₂ ↔ F₄, F₅ ↔ F₆, F₇ ↔ F₁₀, F₁₁ ↔ F₁₂, F₁₃ ↔ F₁₅` (`SMAnchor.fibreSwap`)
  is an involution that maps this network onto itself, and it sends `F₁₁`, the fibre with the Standard Model's group and
  matter, to `F₁₂`, whose gauge algebra is `su(2)² ⊕ u(1)²`.
- **The fibre over a base** (`SMAnchor.fibre_three_families`, `SMAnchor.fibre_d3_families`): over a complex threefold
  with anticanonical class `K̄`, the constructions with fibre `F₁₁` depend on two divisor classes `S₇`, `S₉` and on a
  background field, the flux, which sets the number of families. For `S₇ = S₉ = K̄` and three families the published
  formula for the number of D3-branes (Cvetič, Halverson, Lin, Liu and Tian 2019, eq. (9)),
  `n_{D3} = 12 + 5K/8 − 45/(2K)` with `K = K̄³` the triple self-intersection number, is a natural number for exactly six
  positive values of `K`: `2, 6, 10, 18, 30, 90`. For `N` families, `12 + 5K/8 − 5N²/(2K)` equals `12` at `N = K/2` for
  every `K ≠ 0`; it is a natural number for `K = 4` only at `N = 2`, for `K = 2` exactly at `N = 1, 3`, and for `K = 10`
  exactly at `N = 1, 3, 5, 7`. `N = 3` is the only positive value exactly for `K = 6`; for `K = 8` the only positive
  value is `N = 4`, and for `K = 12` it is `N = 6` (`SMAnchor.fibre_forced_families`).
- **What the group and its family leave open** (`SMAnchor.families_every_number`, `SMAnchor.strengths_every_three`,
  `SMAnchor.weakPair_mulVec`, `SMAnchor.massTerm_act`, `SMAnchor.massTerm_any`, `SMAnchor.group_leaves_open`): for every
  number `N ≥ 1` of families, every three positive numbers `k₁, k₂, k₃` and every four `N × N` tables of complex numbers
  there is a world with all of the following. Its matter is `N` copies of the ordinary family, `15N` fermions, whose
  anomalies cancel; none of these fermions has a mass term without the Higgs field, all three forces act on them, and
  the lock of six acts trivially. The energy of the force fields of `S(U(2) × U(3))`, with the weights `k₁, k₂, k₃` for
  hypercharge, the weak force and the strong force, does not change under the group and is positive for every field that
  is not zero. And there are couplings to one Higgs doublet whose mass terms the group leaves unchanged and which, when
  the doublet has the value `(0, v)` with `v ≠ 0`, give exactly the four tables as the mass tables of the upper quarks,
  the lower quarks, the charged leptons and the neutrinos. The neutrinos' table uses neutral partners `ν^c`, which are
  not among the `15N` and could have a mass without the Higgs field.
- **Which demands single out a number of families** (`SMAnchor.content_stack`, `SMAnchor.content_copies_add`,
  `SMAnchor.demand_side_by_side`, `SMAnchor.demands_without_a_cap`, `SMAnchor.demands_that_count`): if two contents are
  free of anomalies and a part of the lock acts trivially on both, the same holds for the two side by side. A demand on
  the matter that passes in this way from two contents to the two side by side, and that holds for `N` copies of a
  content, holds for `2N, 3N, …` copies. Take a collection of demands on the number of families, each of which passes
  either from two numbers to their sum or from `n` to `n + 1`. Then no number `N > 1` is the only one that meets them
  all; and the same is true of a collection in which every demand passes from `n + 1` to `n`. A balance `n · x = y` in
  an abelian group, where `n · x = 0` only for `n = 0`, holds for `N` and for no other number precisely when
  `y = N · x`. For every `N` there are a lower limit and an upper limit that only `N` meets.
- **Any finite data** (`SMAnchor.data_zero_set`): every finite set `S` of points of `ℚ^k` is exactly the set of
  rational zeros of a polynomial with rational coefficients, `∏_{s ∈ S} ∑ᵢ (Xᵢ − sᵢ)²`.
- **Rules and measurements** (`SMAnchor.described_countable`, `SMAnchor.described_null`, `SMAnchor.window_undecided`,
  `SMAnchor.rules_predict_few`, `SMAnchor.exists_short_texts`, `SMAnchor.short_rules_predict_few`): let `R` be a
  countable set of rules, each of which singles out at most one point of `ℝ^k`, `k ≥ 1`. The points that some rule
  singles out are countably many and form a set of volume `0`. If every rational point has a rule, every nonempty open
  `U ⊆ ℝ^k` contains a point with a rule and a point without. If a measurement assigns an outcome to each point, a
  finite set of outcomes each predicted by one of `m` rules has at most `m` elements, and a finite set of outcomes each
  predicted by a rule of at most `L` letters in a two-letter alphabet has fewer than `2^{L+1}`.
- **What a proof can say about rules** (`SMAnchor.every_data_has_a_rule`, `SMAnchor.few_data_have_short_rules`,
  `SMAnchor.one_text_is_never_ruled_out`, `SMAnchor.no_rule_cannot_be_proved`, `SMAnchor.true_but_never_proved`,
  `SMAnchor.each_length_has_a_method`, `SMAnchor.no_test_for_rules`, `SMAnchor.no_method_finds_shortest_rules`,
  `SMAnchor.search_finds_a_rule`, `SMAnchor.search_has_no_deadline`, `SMAnchor.time_limit_settles_it`,
  `SMAnchor.one_language_is_shortest`, `SMAnchor.measured_values_meet_demands`): let `read` be a partial function from
  the texts in a two-letter alphabet to `ℕ`, and let a computable map take every program to a text with the same result.
  Let it be computable whether `d` fits `w`, for `w, d ∈ ℕ`, and let some `d` fit every `w`. Write `N(w, L)` for the
  sentence that no text of at most `L` letters gives a `d` that fits `w`. For every `w` there is a text that fits, so
  `N(w, L)` is false for all large `L`. For every computable list of true sentences "the text `t` does not fit `w`"
  there is a text that gives nothing at all and that the list does not contain for any `w`. In every computable list of
  true sentences `N(w, L)` the numbers `L` are bounded. If every `d` fits at most `m ≥ 1` numbers `w`, then `N(w, L)` is
  false for fewer than `m · 2^{L+1}` numbers `w`. If every `d` fits only finitely many `w`, then for every single `L`
  some computable list of true sentences contains all true `N(w, L)`. If some `d` fits `w`, no computable test tells of
  every text whether it fits `w`. No computable map takes every `d` to a shortest text with the result `d`. If `read` is
  a partial computable function, a partial computable function takes `(w, L)` to a text of at most `L` letters that fits
  `w` if there is one, and gives nothing if there is none. However the steps of `read` are counted in a computable way,
  no computable function of `(w, L)` bounds the number of steps after which such a text has shown up if there is one,
  provided that every `d` fits only finitely many `w`. For some such count of steps it is decidable whether a text of at
  most `L` letters gives within `k` steps a `d` that fits `w`. Among the partial computable `read` that meet the demand
  there is one such that for every other partial computable `read'` some number `c` has this property: every text `t`
  has a text of at most `c` more letters that means for `read` what `t` means for `read'`. For this `read` some number
  `c` is such that every `d` is the result of a text with at most `c` letters more than `d` has binary digits. For every
  `e` the test "`d` and `w` differ by at most `e`" meets the demands, and every `d` fits at most `2e + 1` numbers `w`.
- **Which kinds of rule cannot fix the masses and mixings** (`SMAnchor.counts_miss_the_masses`,
  `SMAnchor.counts_that_fix_a_mass_jump`, `SMAnchor.endless_counts_fix_without_jump`,
  `SMAnchor.leftover_symmetry_misses_masses`, `SMAnchor.quarks_leave_one_phase`,
  `SMAnchor.energy_treats_families_alike`, `SMAnchor.lowest_point_rests`, `SMAnchor.fourth_powers_no_mixing`,
  `SMAnchor.energy_blind_to_mixing`, `SMAnchor.fourth_powers_two_masses`, `SMAnchor.fourth_powers_leave_three_open`,
  `SMAnchor.determinants_let_any_masses_rest`, `SMAnchor.few_masses_from_low_powers`,
  `SMAnchor.any_masses_from_some_energy`): let `W` be the set of all lists of three positive strengths and four complex
  `N × N` tables. A map from `W` to a discrete space that is continuous on `W` is constant. Let finitely many maps from
  a space to a discrete space be given, and let a further map `μ` take the value `μ(x)` wherever these maps take the
  values that they have at `x`. If `μ` takes other values as near to `x` as one likes, one of the maps is not continuous
  at `x`. Only one real number has the whole parts `⌊k x⌋`, `k = 0, 1, 2, …`, and if `x` is irrational each of them is
  continuous there. Let `D_a` be the diagonal matrix of different positive numbers `a`. For unitary `U, V` one has
  `U D_a = D_a V` exactly if `U D_b = D_b V`, for all such `a` and `b`. If `K` is unitary and has a row without zeros,
  unitary `U, V, W` satisfy `U D_a = D_a V` and `U K D_b = K D_b W` exactly if `U = V = W` is a multiple of the unit
  matrix. For `N × N` tables `A, B` with `P = A Aᴴ` and `Q = B Bᴴ` let
  `E = c₀ tr P + c₁ tr Q + d₀ (tr P)² + d₁ (tr Q)² + d′ tr P tr Q + e₀ tr P² + e₁ tr Q² + e₂ tr P Q` with real numbers
  `c, d, d′, e`, and for `N = 3` let `E′ = E + 2 Re(f det A) + 2 Re(g det B)` with complex numbers `f, g`. For `N = 3`
  and unitary `U, V, W` the tables `U A V, U B W` have the same `E` as `A, B`, and the same `E′` if `U, V, W` have
  determinant one. Say that `E` rests at `A, B` if its derivative is zero there in every direction. At a local minimum
  `E` rests, and so does `E′`. Where `E′` rests, `P Q = Q P` if `e₂ ≠ 0`; if `e₂ = 0`, `E′` is the same for `U A, B` as
  for `A, B`, for unitary `U` with determinant one. Where `E` rests, `P` and `Q` have at most two different non-zero
  eigenvalues each, if `e₀, e₁ ≠ 0` and either `e₂ = 0` or `e₂² ≠ 4 e₀ e₁`. If `E` rests at two diagonal tables with
  entries `m_l, n_l ≥ 0`, and three of the `m_l` are different and not zero, then for every `ε > 0` other entries, each
  of them less than `ε` away, have the same `E`, and not all `m_l` are the old ones. For any three different positive
  numbers `a_l` and any three different positive numbers `b_l` there are numbers `c, d, d′, e, f, g` with `e₂ ≠ 0` for
  which `E′` rests at the diagonal tables with the entries `a_l` and `b_l`. Let `F` be a function of `k` real numbers,
  and let `F(Σ m_i², Σ m_i⁴, …, Σ m_i^{2k})` have the derivative zero in every direction of the `m_i`. If `F` has there
  a derivative, and it is not zero, fewer than `k` different non-zero numbers occur among the `m_i²`. For real
  `x₁, x₂, x₃` and `m₁, m₂, m₃` the sum of `(Σ m_i^{2k} − Σ x_i^{2k})²` over `k = 1, 2, 3` is zero exactly if the `m_i²`
  are the `x_i²` in some order.
- **Which numbers made of the quarks' masses and mixings can be the same at every energy**
  (`SMAnchor.three_numbers_cannot_all_rest`, `SMAnchor.steady_ratios_forbid_mixing`, `SMAnchor.rest_needs_equal_gaps`,
  `SMAnchor.equal_gaps_can_rest`, `SMAnchor.one_loop_rests_only_when_empty`, `SMAnchor.product_table_only_scales`,
  `SMAnchor.product_keeps_its_ratios`, `SMAnchor.product_ratios_are_steady`,
  `SMAnchor.steady_numbers_follow_two_ratios`, `SMAnchor.steady_numbers_are_made_of_two_ratios`,
  `SMAnchor.mixing_ratio_is_steady`, `SMAnchor.four_families_allow_more`): for complex `N × N` tables `A(t), B(t)` let
  `P = A Aᴴ` and `Q = B Bᴴ`, and let `A′ = (r P + s Q + a) A` and `B′ = (r′ Q + s′ P + b) B` at `t`, with real numbers
  `r, s, r′, s′, a, b`. Let `s s′ > 0`. If `tr P² / (tr P)²`, `tr Q² / (tr Q)²` and `tr P Q / (tr P · tr Q)` have the
  derivative zero at `t`, then `P Q = Q P` at `t`. The same follows if for every `u` near `t` there are a unitary `U`
  and real `x, y ≠ 0` with `P(u) = x U P(t) Uᴴ` and `Q(u) = y U Q(t) Uᴴ`. Now let `r = r′ = −s = −s′`. If `r ≠ 0` and
  the three derivatives are zero, there are numbers `x, y` such that the eigenvalues `p, q` of `P, Q` on a common
  eigenvector satisfy `p − q = x` if `p ≠ 0`, and `q − p = y` if `q ≠ 0`. If real numbers satisfy `m_i² − n_i² = x` for
  all `i`, there are curves `A, B` through the diagonal tables with the entries `m_i` and `n_i` at `t = 0` that satisfy
  the two equations there, and for every `u` the squares `P(u), Q(u)` are `P(0), Q(0)` up to one common unitary turning
  and one factor each. Let three forces `g_i`, four tables `F_i` and a self-coupling `λ` be such that all right-hand
  sides of their equations of first order vanish (`SMAnchor.OneLoopAtRest`). If `r > 0`, and the coefficients of `g_i³`
  and of `λ²` are not zero, all `g_i`, all `F_i` and `λ` are zero. Let the two equations with `r = r′ = −s = −s′` hold
  on an interval, with continuous `a(t), b(t)`. Then for `t₀ ≤ t₁` in it there is an `f > 0` with
  `A(t₁)ᴴ B(t₁) = f A(t₀)ᴴ B(t₀)`, and there is an `f > 0` such that `P Q` at `t₁` and `f P Q` at `t₀` have the same
  characteristic polynomial. Call a real function `f` on an open set `W` of pairs `(A, B)` steady for a law of change
  (`SMAnchor.SteadyNumber`) if it is twice continuously differentiable on `W`, if `f(U A V, U B V′) = f(A, B)` for
  unitary `U, V, V′`, and if its derivative along the equations of this law is zero at every point of `W`, for all
  positive strengths of the three forces and every contribution of the leptons that is not negative. In the rest of this
  item the law is that of first order of the Standard Model (`SMAnchor.StandardModelRuns`). For all `N` and `m` the
  function `tr (C Cᴴ)^m / (tr C Cᴴ)^m` with `C = Aᴴ B` is steady where `C ≠ 0`. Let `N = 3`, let `f` be steady on `W`,
  and let `det A` and `det B` be different from zero on a differentiable path in `W`. If the two functions with `m = 2`
  and `m = 3` are constant on the path, `f` is constant on it. If `W` contains all pairs with `det A ≠ 0` and
  `det B ≠ 0`, then `f` has the same value at any two such pairs at which these two functions agree. For all `N` the
  function `|det M₂|² / (|det M₁|² (tr P Q)^{2N})` with `M₁ = P Q − Q P` and `M₂ = (P Q)² − (Q P)²` is steady where
  `det M₁`, `det M₂` and `tr P Q` are not zero. For `N = 4` there are a set `W`, a function `f` that is steady on it,
  and a differentiable path in `W` on which `det A`, `det B` and `det (P Q − Q P)` are different from zero, `Aᴴ B` is
  constant and `f` is not.
- **Which numbers can be the same at every energy with two Higgs fields, with supersymmetry, and for electrons and
  neutrinos** (`SMAnchor.other_theories_leave_nothing_steady`, `SMAnchor.lepton_gaps_keep_their_ratio`,
  `SMAnchor.lepton_gap_ratio_is_steady`, `SMAnchor.lepton_mass_numbers_follow_one_ratio`, `SMAnchor.koide_number_grows`,
  `SMAnchor.neutrino_table_only_stretches`, `SMAnchor.massless_neutrino_stays_massless`,
  `SMAnchor.weighted_neutrino_table_only_scales`, `SMAnchor.supersymmetric_neutrinos_keep_ratios`): let `N = 3`, and let
  `f` be steady on a connected `W` for the law of first order with two Higgs fields (`SMAnchor.TwoHiggsRuns`,
  `r = r′ = 3/2` and `s = s′ = 1/2`) or with supersymmetry (`SMAnchor.SupersymmetryRuns`, `r = r′ = 3` and
  `s = s′ = 1`). Then `f` is constant on `W`. Now let `m_i(t)` satisfy `m_i′ = (r m_i² + a) m_i` for all `t` in an
  interval from `t₀` to `t₁`, with a continuous `a(t)`, and let all `m_i(t₀)` be positive. Then there is an `η > 0` with
  `1/m_i(t₁)² − 1/m_j(t₁)² = η (1/m_i(t₀)² − 1/m_j(t₀)²)` for all `i, j`. Call a real function `f` on an open set of
  triples steady (`SMAnchor.SteadyMassNumber`) if it is differentiable there and its derivative along the triple
  `(r m_i² + a) m_i` is zero for every real `a`. The function `q = (1/m₀² − 1/m₁²) / (1/m₁² − 1/m₂²)` is steady where
  all `m_i` are positive and `m₁ ≠ m₂`. Let `r ≠ 0`, and let `f` be steady. On every differentiable path of triples in
  its set with positive entries that are not all equal, on which `1/m₀² − 1/m₁²` and `1/m₁² − 1/m₂²` keep their ratio,
  `f` is constant. If `r > 0` and the three masses are not all equal, `(m₀ + m₁ + m₂) / (√m₀ + √m₁ + √m₂)²` is strictly
  increasing between `t₀` and `t₁`. Let in addition `K_ij′ = (s (m_i² + m_j²) + c) K_ij` with a continuous `c(t)`. Then
  there are `κ_i > 0` with `K_ij(t₁) = κ_i κ_j K_ij(t₀)` for all `i, j`, and `det K(t₁) = 0` exactly if `det K(t₀) = 0`.
  If `s = −r`, there is an `η > 0` such that `m_i m_j K_ij` at `t₁` is `η` times its value at `t₀` for all `i, j`. If
  `r = 3` and `s = 1`, the same holds for `|K_ij|³ / (m_i m_j)`.
- **Which equations between the quarks' masses and mixings, and between the masses of the electron, the muon and the
  tau, can be right at every energy** (`SMAnchor.standard_model_allows_at_most_two_equations`,
  `SMAnchor.two_equations_are_possible`, `SMAnchor.equations_follow_two_ratios`,
  `SMAnchor.other_theories_allow_no_equation`, `SMAnchor.lepton_masses_allow_at_most_one_equation`,
  `SMAnchor.one_lepton_equation_is_possible`, `SMAnchor.lepton_equations_follow_one_ratio`): let `W` be an open set of
  pairs `(A, B)` of complex `3 × 3` tables and `F` a function on it with values in `ℝ^m`. Call `F = 0` a system of `m`
  equations (`SMAnchor.QuarkEquations`) if `F` is twice continuously differentiable on `W`, if its derivative at every
  zero in `W` is onto `ℝ^m`, and if with `(A, B)` also `(U A V, U B V′)` is a zero, for unitary `U, V, V′`, as long as
  it lies in `W`. Let `E` be a set of real numbers and let `g(t)` be the strengths of the three forces at `t`. The
  system is right at every energy of `E` for a law of change (`SMAnchor.RightAtEveryEnergy`) if the following holds for
  every interval `a < t < b` inside of `E`, for all curves `A(t), B(t)` in `W` and for every function `e(t) ≥ 0`, the
  contribution of the leptons: if the curves obey the law on the interval with the strengths `g(t)` and the contribution
  `e(t)`, and if `F = 0` at one `t₀` in it, then `F = 0` at all `t` in it. From here on let `E` be open and `g`
  continuously differentiable on it, and call a pair `(A, B)` ordinary if `det A`, `det B` and `det (P Q − Q P)` are
  different from zero. First take the law of the Standard Model (`SMAnchor.StandardModelRuns`), and let `g₀²` have two
  different values on `E`. If a system is right at every energy of `E` and has an ordinary zero, then `m ≤ 2`. For every
  ordinary pair there is a system with `m = 2` that has a zero there and is right at every energy of every `E`, for all
  positive strengths. If a system is right at every energy of `E`, if `(A, B)` is ordinary on a continuously
  differentiable path in `W` on which the two functions `tr (C Cᴴ)^k / (tr C Cᴴ)^k` with `C = Aᴴ B` and `k = 2, 3` are
  constant, and if `F = 0` at one point of the path, then `F = 0` on the whole path. Now take the law with two Higgs
  fields (`SMAnchor.TwoHiggsRuns`), and let `17/20 g₀² + 9/4 g₁² + 8 g₂²` have two different values on `E`, or the law
  with supersymmetry (`SMAnchor.SupersymmetryRuns`), and let `13/15 g₀² + 3 g₁² + 16/3 g₂²` have two different values on
  `E`. Then a system with `m ≥ 1` that is right at every energy of `E` has no ordinary zero. Last, let `W` be an open
  set of lists `x` of `N` real numbers, let `r ≠ 0`, and let `F` be a twice continuously differentiable function on `W`
  with values in `ℝ^m`, whose derivative at every zero in `W` is onto `ℝ^m`. For all curves in `W` that obey
  `x_i′ = (r x_i² + a) x_i` on an interval, with any function `a(t)`, let `F = 0` hold on the whole interval if it holds
  at one of its points (`SMAnchor.LeptonEquations`). If such an `F` has a zero with two different positive entries, then
  `m + 2 ≤ N`. Now let `N = 3`. For every list with positive entries and `x₁ ≠ x₂` there is such an `F` with `m = 1`
  that is zero there. And if on a continuously differentiable path of such lists in `W` the number
  `(1/x₀² − 1/x₁²) / (1/x₁² − 1/x₂²)` is constant and `F = 0` at one point, then `F = 0` on the whole path.
- **Which equations that tie the quarks, the electron and its relatives, and the strengths of the forces together can be
  right at every energy** (`SMAnchor.five_numbers_are_steady`, `SMAnchor.rules_without_one_group_are_few`,
  `SMAnchor.separate_rules_are_at_most_five`, `SMAnchor.as_many_rules_are_possible`,
  `SMAnchor.rules_without_one_group_follow_five_numbers`, `SMAnchor.rules_for_every_list_of_particles`,
  `SMAnchor.a_sixth_number_names_all_groups`): let `M` be the real vector space of all `x = (A, B, y, g, λ)` with two
  complex `3 × 3` tables `A, B`, with `y, g` in `ℝ³` and `λ` in `ℝ` (`SMAnchor.AllNumbers`), and let `b` be in `ℝ³`.
  With `P = A Aᴴ`, `Q = B Bᴴ` and `T = 3 tr P + 3 tr Q + Σ y_i²` the law of change is
  `A′ = (3/2 (P − Q) + T − 17/20 g₀² − 9/4 g₁² − 8 g₂²) A`, `B′ = (3/2 (Q − P) + T − 1/4 g₀² − 9/4 g₁² − 8 g₂²) B`,
  `y_i′ = (3/2 y_i² + T − 9/4 g₀² − 9/4 g₁²) y_i`, `g_i′ = b_i g_i³` and
  `λ′ = 12 λ² − (9/5 g₀² + 9 g₁²) λ + 27/100 g₀⁴ + 9/10 g₀² g₁² + 9/4 g₁⁴ + 4 T λ − 4 (3 tr P² + 3 tr Q² + Σ y_i⁴)`
  (`SMAnchor.AllNumbersRun`). Let `W` be an open set in `M` and `F` a twice continuously differentiable function on it
  with values in `ℝ^m`. Call `F = 0` a system of `m` equations (`SMAnchor.WorldEquations`) if the derivative of `F` at
  every zero in `W` is onto `ℝ^m`, and if with `(A, B, y, g, λ)` also `(U A V, U B V′, y, g, λ)` is a zero, for unitary
  `U, V, V′`, as long as it lies in `W`. The system is right at every energy for `b` (`SMAnchor.AlwaysRight`) if for
  every interval and every curve in `W` that obeys the law on it, `F = 0` at one point of the interval gives `F = 0` on
  the whole interval. The system leaves out `(A, B)`, or `y`, or `g`, if of two points of `W` that differ in this part
  alone both are zeros of `F` or neither is (`SMAnchor.LeavesOutQuarks`, `SMAnchor.LeavesOutLeptons`,
  `SMAnchor.LeavesOutStrengths`). Call a point like ours (`SMAnchor.LikeOurs`) if `det A`, `det B` and `det (P Q − Q P)`
  are different from zero, all `y_i` are positive, `y₁ ≠ y₂`, and all `g_i` are positive. Take the five functions
  `tr (C Cᴴ)^k / (tr C Cᴴ)^k` with `C = Aᴴ B` and `k = 2, 3`, `(1/y₀² − 1/y₁²) / (1/y₁² − 1/y₂²)`, `b₀/g₁² − b₁/g₀²` and
  `b₀/g₂² − b₂/g₀²` (`SMAnchor.fiveNumbers`). They are constant along every curve of points like ours that obeys the law
  on an interval. From here on let `b₀ ≠ 0`. If a system is right at every energy and has a zero like ours, then `m ≤ 3`
  if it leaves out `(A, B)`, `m ≤ 3` if it leaves out `g`, and `m ≤ 4` if it leaves out `y`. If each of the `m`
  components of `F` is by itself a system with one equation that is right at every energy and leaves out `(A, B)`, or
  `g`, or `y`, and if at a common zero like ours the derivative of `F` is onto `ℝ^m`, then `m ≤ 5`. On the set of all
  points like ours there are, for every point in it, systems of these kinds with `m = 3`, `m = 3` and `m = 4` and
  components of this kind with `m = 5` that are zero there, and the one that leaves out `g` is right at every energy for
  every `b`. If a system is right at every energy and leaves out one of the three parts, if the points of a continuously
  differentiable path in `W` are like ours and the five functions are constant on it, and if `F = 0` at one point of the
  path, then `F = 0` on the whole path. If a system is right at every energy for all `b` in a set that contains for each
  `i` two lists which differ in `b_i` alone, then `m ≤ 3` if it has a zero like ours, and the same holds for paths on
  which the first three functions are constant, also without the condition `b₀ ≠ 0`. Last, let `b₀` and `b₂` both be
  different from zero and take the function `log |det C| + 3 log |1/y₀² − 1/y₁²| − 51/(5 b₀) log g₀ + 48/b₂ log g₂`
  (`SMAnchor.sixthNumber`) on the set of all points like ours with `y₀ ≠ y₁`. For every point of this set, that the
  function has the value of this point is a system with `m = 1` that is right at every energy and leaves out none of the
  three parts, and the set contains a point with the same five values and another value of this function.
- **Which products of powers of masses, mixings and strengths can be right at every energy**
  (`SMAnchor.no_product_is_right_at_every_energy`, `SMAnchor.no_product_keeps_its_value`,
  `SMAnchor.two_products_can_be_right`, `SMAnchor.worlds_like_ours_have_masses`): let `M` and the law of change be as in
  the item before, with `b = (41/10, −19/6, −7)`. Numbers `0 < u₀ < u₁ < u₂` and `0 < d₀ < d₁ < d₂` and a table `V`
  belong to the point `x = (A, B, y, g, λ)` (`SMAnchor.HasMasses`) if there are unitary tables `U, U′, R, R′` with
  `A = U diag(u) Rᴴ`, `B = U′ diag(d) R′ᴴ` and `V = Uᴴ U′`. To every point like ours such numbers belong, and `u`, `d`
  and all `|V_ij|` are determined by the point. For a list of twenty-two real exponents (`SMAnchor.PowerRule`) take the
  product of the powers of `u_i`, `d_i`, `|V_ij|`, `y_i`, `g_i` and `|λ|` with these exponents
  (`SMAnchor.PowerRule.product`). Let `W` be an open set in `M` and `K` a real number. The rule that the product is `K`
  is right at every energy on `W` (`SMAnchor.PowerRule.RightAtEveryEnergy`) if for every interval and every curve in `W`
  that obeys the law on it and whose points have such numbers the following holds: if the product is `K` at one point of
  the interval, it is `K` on the whole interval. If the rule is right at every energy on `W`, and if there is a point
  like ours in `W` with `y₀ ≠ y₁`, `y₀ ≠ y₂` and `19/6 · g₁² ≠ 7 · g₂²` at which the product is `K`, then all twenty-two
  exponents are zero. If the rule is right at every energy on `W` for every `K`, one point of this kind in `W` is
  enough, whatever the product is there. On the set of all points with positive `y_i` the rule `y_i / y_k = 1` is right
  at every energy, for all `i` and `k`, and on the set of all points with positive `g_i` the rule `g₁ / g₂ = √(42/19)`
  is.
- **What a rule that is right at every energy can fix, and how many basic numbers masses and strengths need**
  (`SMAnchor.steady_rules_fix_no_product`, `SMAnchor.no_products_hold_together`,
  `SMAnchor.every_number_needs_a_basic_one`, `SMAnchor.every_size_needs_a_basic_one`,
  `SMAnchor.strengths_keep_no_product`, `SMAnchor.strengths_need_basic_numbers`,
  `SMAnchor.lepton_ratios_keep_no_product`): let `M`, the law of change, the numbers `u`, `d`, `V` of a point
  `x = (A, B, y, g, λ)` and the products of powers be as in the item on products of powers. A rule `P` is any statement
  about `u`, `d`, `V` and `x`. It is right at every energy on an open set `W` in `M` (`SMAnchor.StaysRight`) if for
  every interval and every curve in `W` that obeys the law on it and whose points have such numbers the following holds:
  if `P` is true at one point of the interval, it is true on the whole interval. Let `P` be right at every energy on
  `W`, and let it be either a statement about `u, d, y, g, λ` only or a statement about `V` only. Let `r` be a list of
  twenty-two exponents, and let its product have one and the same value `K` at all points like ours in `W` with `λ ≠ 0`
  at which `P` is true. If `P` is true at some point like ours in `W` with `y₀ ≠ y₁`, `y₀ ≠ y₂` and
  `19/6 · g₁² ≠ 7 · g₂²`, then all exponents in `r` are zero. A special case: `P` says that any number of products have
  certain values, and either none of them has an exponent for a `|V_ij|` or all of them have only such exponents. If
  this is right at every energy on `W` and true at a point as above, then all exponents in all of the products are zero.
  Numbers `v_i` are fixed powers of `m` basic numbers (`SMAnchor.ArePowers`), for given real `c_i` and `e_ik`, if there
  are positive `z₁, …, z_m` with `v_i = c_i ∏ z_k^(e_ik)` for all `i`. Take `n` of the thirteen numbers `u_i`, `d_i`,
  `y_i`, `g_i` and `|λ|` (`SMAnchor.thirteenNumbers`). If the rule that these are fixed powers of `m` basic numbers is
  right at every energy on `W` and true at a point as above, then `n ≤ m`. The same holds for `n` of the nine numbers
  `|V_ij|`, and there every point like ours in `W` will do. Now take one single curve. Let `g₀, g₁, g₂` be positive with
  `g_i′ = b_i g_i³` on an interval. If a product `g₀^(s₀) g₁^(s₁) g₂^(s₂)` is constant there and `19/6 · g₁² ≠ 7 · g₂²`
  at one point, then `s₀ = s₁ = s₂ = 0`. If `g₀, g₁, g₂` are fixed powers of `m` basic numbers at every point of the
  interval, then `m ≥ 2`, and `m ≥ 3` if `19/6 · g₁² ≠ 7 · g₂²` at one point. Let `y₀, y₁, y₂` be positive with
  `y_i′ = (3/2 y_i² + c) y_i` on an interval, for any function `c`, and all different at one point. If a product
  `y₀^(p₀) y₁^(p₁) y₂^(p₂)` with `p₀ + p₁ + p₂ = 0` is constant there, then `p₀ = p₁ = p₂ = 0`.
- **In a world with roughly our numbers every mass ratio drifts** (`SMAnchor.every_mass_ratio_is_changing`,
  `SMAnchor.no_rule_sets_a_mass_ratio`, `SMAnchor.no_rule_sets_a_mass`, `SMAnchor.ratio_rests_only_at_equal_paces`,
  `SMAnchor.small_additions_leave_ratios_moving`): let the law of change, the numbers `u`, `d`, `V` of a point
  `x = (A, B, y, g, λ)` and the words "right at every energy" be as in the item before. Twelve numbers of a point are
  `u₀, u₁, u₂`, `d₀, d₁, d₂`, `y₀, y₁, y₂`, `g₁/√2`, `√((g₁² + 3/5 · g₀²)/2)` and `√(2λ)` (`SMAnchor.twelveMasses`). Let
  certain ranges be given for a point (`SMAnchor.RoughlyOurs`): `u₀ < 1/50000`, `1/400 < u₁ < 1/250`,
  `37/40 < u₂ < 19/20`, `d₁ < 1/2000`, `d₂ < 1/50`, `1/40 < |V₂₁| < 1/20`, `|V₂₀| < 1/80`, `|V₁₂| < 1/20`,
  `0 < y₀ < y₁ < y₂ < 1/50`, `1/5 < g₀² < 9/40`, `2/5 < g₁² < 11/25`, `0 < g₁`, `13/10 < g₂² < 7/5` and
  `6/25 < λ < 13/50`. Let a curve obey the law on an interval, let numbers `u(t)`, `d(t)`, `V(t)` belong to its point at
  every `t`, and let its point at `t₀` lie in these ranges. Then each of the twelve numbers, and each quotient of two of
  them, has at `t₀` a derivative that is not zero. Let a rule `P` be right at every energy on an open set `W`, whatever
  it says about `u`, `d`, `V` and `x`. If one of the twelve numbers, or the quotient of two of them, has one and the
  same value `K` at all points of `W` at which `P` is true, then `P` is false at every point of `W` in these ranges. Let
  positive numbers `y_i` obey `y_i′ = f(y_i) · y_i` at one point, with the same function `f` for all `i`. Then the
  quotient `y_i/y_k` has the derivative zero there exactly if `f(y_i) = f(y_k)`. Let positive numbers `m_i` obey
  `m_i′ = (p_i + r_i) · m_i` at one point. If `|r_i − r_k| < |p_i − p_k|`, the quotient `m_i/m_k` has a derivative there
  that is not zero.
- **Five small facts about masses as the zeros of a function** (`SMAnchor.loop_tones_are_whole_numbers`,
  `SMAnchor.flat_tones_come_in_steps`, `SMAnchor.electron_muon_tau_are_no_flat_tones`, `SMAnchor.swaps_allow_two_signs`,
  `SMAnchor.koide_is_about_zeros`): for a real number `k`, `exp(i k (x + 2π)) = exp(i k x)` holds for all real `x` if
  and only if `k` is a whole number. Let `E` be a real vector space with an inner product, `Λ` an additive subgroup of
  `E`, `a ∈ E`, `M ∈ ℝ` and `m(k) = √(M² + |k|²)` (`SMAnchor.toneMass`), and call `k ∈ E` allowed if `k − a ∈ Λ`. If `v`
  and `w` are allowed and `m(v) < m(w)`, then there are allowed `k₀ = v`, `k₁ = w`, `k₂`, … with
  `m(k₀) < m(k₁) < m(k₂) < …` and `m(k_n) ≤ m(v) + n (m(v) + m(w))` for all `n`. If in addition `m(v) ≤ 0.511` and
  `105.6 ≤ m(w) ≤ 105.66`, then at least fifteen numbers `m(k)` with allowed `k` lie strictly between `m(w)` and `1776`.
  Every homomorphism from the group of permutations of `n` things into the non-zero complex numbers is either constant,
  with the value 1, or the sign of the permutation. For real `r₀, r₁, r₂` with the sum 6,
  `(r₀² + r₁² + r₂²) / (r₀ + r₁ + r₂)² = 2/3` holds if and only if
  `(x − r₀)(x − r₁)(x − r₂) = x³ − 6 x² + 6 x − r₀ r₁ r₂` for all real `x`.
- **The unit ball of all states, special directions, and the waves and the volume of a ball**
  (`SMAnchor.slope_vanishes_exactly_at_definite_mass`, `SMAnchor.every_list_of_masses_fits_on_one_ball`,
  `SMAnchor.different_masses_need_special_directions`, `SMAnchor.special_directions_suffice`,
  `SMAnchor.energy_of_a_wave`, `SMAnchor.zeros_cost_energy`, `SMAnchor.energy_counts_the_zero_planes`,
  `SMAnchor.ball_volume_vanishes_at_negative_even`): let `E` be a complex vector space with an inner product, `D` a
  dense subspace and `M : D → E` linear with `⟨M x, y⟩ = ⟨x, M y⟩` on `D`. For `x ∈ D` let `m(x)` be the real part of
  `⟨x, M x⟩` (`SMAnchor.expectedMass`). Let `x ∈ D` have length one. Say that the slope vanishes at `x` if for every
  `y ∈ D` of length one with `Re ⟨x, y⟩ = 0` the function `t ↦ m(cos t · x + sin t · y)` has the derivative zero at
  `t = 0` (`SMAnchor.SlopeVanishes`). This is so if and only if `M x = m(x) · x`. Let `S(M)` be the set of the numbers
  `m(x)` at all such `x` (`SMAnchor.restingMasses`). For every countable set `S` of real numbers that is not empty there
  is a self-adjoint `M` on `ℓ²` (`SMAnchor.InfiniteSpace`) with `S(M) = S`. Let `W` be a subspace of `E` with finite
  dimension `k`, and suppose that every unitary map of `E` onto itself that leaves all points of `W` in place maps `D`
  into `D` and does not change `m` (`SMAnchor.AlikeOutside`). Then `S(M)` has at most `k + 1` elements. For all real
  `m₁, …, m_k` and `b` there are a subspace `W` of `ℓ²` with dimension `k` and a self-adjoint `M` with this property and
  with `S(M) = {b, m₁, …, m_k}`. Let `P` be a polynomial with complex coefficients in `x₁, …, x_n`, homogeneous of
  degree `l`, with `Σ ∂_i² P = 0`. Then `−½ Σ_{i,j} (x_i ∂_j − x_j ∂_i)² P = l (l + n − 2) P` (`SMAnchor.surfaceEnergy`,
  `SMAnchor.swirl`). If `P` is only homogeneous of degree `l`, and if for some `u, v ∈ ℝⁿ` it is not zero at all points
  `cos t · u + sin t · v`, then it is zero at these points for at most `l` numbers `t` with `0 ≤ t < π`. For each
  `l ≥ 1` and each `n ≥ 2` there is a `P` as in the first sentence that is zero at a point of `ℝⁿ` exactly if the point
  lies in one of `l` different subspaces of dimension `n − 1`, and for fixed `l` the quotient `l (l + n − 2) / (n − 1)`
  tends to `l` for `n → ∞`. The function `v(s) = π^(s/2) / Γ(s/2 + 1)` (`SMAnchor.ballVolume`) has a derivative at every
  complex `s`, is the volume of the unit ball of `ℝⁿ` for each whole number `n ≥ 0`, and is zero exactly at
  `s = −2, −4, −6, …`.
- **How many special directions two heights on one ball need if they tell matter from antimatter**
  (`SMAnchor.antimatter_differs_needs_three_directions`, `SMAnchor.three_directions_tell_antimatter_apart`,
  `SMAnchor.both_heights_kept_iff_like_antimatter`): let `E` be a complex Hilbert space, and for `i = 1, 2` let `D_i` be
  a dense subspace and `M_i : D_i → E` linear with `⟨M_i x, y⟩ = ⟨x, M_i y⟩` on `D_i`. Let `m_i(x)` be the real part of
  `⟨x, M_i x⟩`, and let `W_i` be a subspace of finite dimension such that `m_i` treats all directions outside `W_i`
  alike (`SMAnchor.AlikeOutside`). Let `C` be a map of `E` onto itself that keeps lengths and has `C(x + y) = C x + C y`
  and `C(a x) = ā C x` for all complex `a`. It keeps the height of `M_i` if it maps `D_i` into `D_i` and if
  `m_i(C x) = m_i(x)` for all `x ∈ D_i` (`SMAnchor.KeepsHeight`). If there is no such `C` that has `C(C x) = x` for all
  `x` and keeps both heights, then `dim W₁ ≥ 2`, `dim W₂ ≥ 2` and `dim (W₁ + W₂) ≥ 3`. On `ℓ²` there are self-adjoint
  `M₁` and `M₂` and subspaces `W₁` and `W₂` as above with `dim W₁ = dim W₂ = 2` and `dim (W₁ + W₂) = 3`, with the
  definite values `0, 1, 4` of `M₁` and `0, 3, 4` of `M₂`, such that no `C` at all keeps both heights. For two Hermitian
  tables `A` and `B` with `n` rows and columns let `M₁ = A` and `M₂ = B` on `ℂⁿ` (`SMAnchor.tableHeight`). Then there is
  a `C` that keeps both heights if and only if there is a unitary table `U` with `Ā = U A U*` and `B̄ = U B U*`, where
  `Ā` and `B̄` are the complex conjugates (`SMAnchor.SameUpToBasis`).
- **A ball that gains directions** (`SMAnchor.new_masses_sit_between_the_old`, `SMAnchor.zeros_move_to_the_equator`):
  let `E` be a complex vector space with an inner product and with dimension `n + m`, and let `W` be a subspace of
  dimension `n`. Let `T` on `E` and `S` on `W` be symmetric operators with `Re ⟨x, T x⟩ = Re ⟨x, S x⟩` for all `x ∈ W`.
  Let `λ₁ ≥ … ≥ λ_{n+m}` be the eigenvalues of `T` and `μ₁ ≥ … ≥ μ_n` those of `S`, each as often as its multiplicity
  says. Then `λ_{k+m} ≤ μ_k ≤ λ_k` for `k = 1, …, n`. For every `n ≥ 1` there is a homogeneous polynomial `P` of degree
  two in `x₁, …, x_n` with `Σ ∂_i² P = 0` such that a point of `ℝⁿ` with length one is a zero of `P` if and only if
  `|x₁| = 1/√n`.
- **What the law of change leaves open** (`SMAnchor.any_values_at_one_energy`, `SMAnchor.one_energy_fixes_the_others`,
  `SMAnchor.the_law_names_no_energy`, `SMAnchor.lepton_ratio_is_nearly_steady`,
  `SMAnchor.quark_ratio_is_nearly_steady`): let the numbers of a world change with `t = ln(energy)/(16π²)` by the
  equations of first order (`SMAnchor.AllNumbersRun`, for any `b` in the first four results). For all `0 < u₁ < u₂ < u₃`
  and `0 < d₁ < d₂ < d₃`, every unitary `V`, all real masses of the electron, the muon and the tau, all real strengths,
  every real value of the Higgs field's own number and every `t₀` there is a solution near `t₀` that has these numbers
  at `t₀`. Two solutions on an open interval that agree at one point agree on the whole interval. The curve
  `s ↦ x(s + c)` obeys the equations at `t` if and only if `x` obeys them at `t + c`. Let `m_i` and `m_k` be two of the
  masses of the electron, the muon and the tau with `0 < m_i, m_k ≤ M` between `a` and `c`. Then
  `m_i(c)/m_k(c) = e^r · m_i(a)/m_k(a)` with `|r| ≤ (3/2) M² |c − a|`. If
  `|u_i² − u_k² − Σ_j (|V_ij|² − |V_kj|²) d_j²| ≤ C` on an open interval that contains `a` and `c`, then
  `u_i(c)/u_k(c) = e^r · u_i(a)/u_k(a)` with `|r| ≤ (3/2) C |c − a|`, and the same holds with the two kinds of quarks
  exchanged.
- **Whether zooming brings the same numbers back** (`SMAnchor.numbers_never_come_back`): let `b₁, b₂, b₃` be real
  numbers other than zero, let `t₁ < t₂`, and let the numbers of a world obey the equations of first order
  (`SMAnchor.AllNumbersRun`) for all `t` with `t₁ ≤ t ≤ t₂`. If `g_i(t₁)² = g_i(t₂)²` for one of the strengths, then
  `g_i(t) = 0` for all these `t`. Suppose that this holds for all three strengths, that the sum
  `S = 3 tr(AA*) + 3 tr(BB*) + Σ y_i²` of the squares of all masses has the same value at `t₁` and `t₂`, and that the
  Higgs field's own number has as well. Then all numbers are zero for all these `t`.
- **One neutrino without a mass and a rare decay of nuclei** (`SMAnchor.two_partners_leave_two_windows`,
  `SMAnchor.three_masses_leave_no_gap`): let `M` be a complex table with three rows and two columns, `S` a complex table
  with two rows and two columns, `U` a unitary matrix with three rows and `m₁, m₂, m₃ ≥ 0`, with
  `M S Mᵀ = U diag(m₁, m₂, m₃) Uᵀ`. Let `68 ≤ m₂² − m₁² ≤ 82`, `2300 ≤ |m₃² − m₁²| ≤ 2620`, `0.25 ≤ |U₁₂|² ≤ 0.35` and
  `0.019 ≤ |U₁₃|² ≤ 0.025`. Then either `m₁ = 0`, `0.7 ≤ |(M S Mᵀ)₁₁| ≤ 4.5` and `56 ≤ m₁ + m₂ + m₃ ≤ 61`, or `m₃ = 0`,
  `12 ≤ |(M S Mᵀ)₁₁| ≤ 51` and `96 ≤ m₁ + m₂ + m₃ ≤ 104`. For every `0 ≤ r ≤ 19` there are a unitary `U` and masses
  `m₁, m₂, m₃ > 0` within the same ranges with `|(U diag(m₁, m₂, m₃) Uᵀ)₁₁| = r`.
- **One and the same rule at every tick** (`SMAnchor.same_rule_gives_a_band`,
  `SMAnchor.separate_masses_need_special_ticks`, `SMAnchor.special_ticks_can_give_any_masses`,
  `SMAnchor.equal_links_end_as_squares`, `SMAnchor.equal_ties_leave_one_giant`,
  `SMAnchor.endless_ties_can_give_any_giants`, `SMAnchor.masses_follow_the_own_values`,
  `SMAnchor.fading_rule_gives_a_ladder`): let `c_k` be a complex number for every whole `k`, with `c_{−k}` the complex
  conjugate of `c_k`. Let `T_n` be the table with `n` rows and columns and the entries `c_{i−j}` (`SMAnchor.sameRule`).
  Except where something else is said, let `Σ |c_k| < ∞`, and let `f(s) = Σ c_k e^{iks}` for real `s`
  (`SMAnchor.waveMass`). Then there are `lo` and `hi` such that the values of `f` are exactly the numbers from `lo` to
  `hi`, and all eigenvalues of all `T_n` lie between `lo` and `hi`. For every `e > 0` there is an `N` such that for all
  `n ≥ N` every number between `lo` and `hi` has an eigenvalue of `T_n` at most `e` away. If `c_k = 0` for `|k| > r`,
  this holds for every `n ≥ 1` with `e = √(2r/n) Σ |c_k|`. Let `A` be a Hermitian table with `n` rows and `S` a set of
  `k` of its rows, with `A_ij = c_{i−j}` for all `i` and `j` outside `S`, and let `lo ≤ f(s) ≤ hi` for all `s`. Then `A`
  has at most `k` eigenvalues above `hi` and at most `k` below `lo`, each counted as often as its multiplicity says. For
  every `S` and all real `m_i` there is such an `A` that has the eigenvalue `m_i` for every `i` in `S`. If `c_0 = 2`,
  `c_1 = c_{−1} = −1` and all other `c_k` are zero, the eigenvalues of `T_n` are the numbers `2 − 2 cos(kπ/(n + 1))`
  with `k = 1, …, n`, with the eigenvectors `v_j = sin(j k π/(n + 1))` for `j = 1, …, n`. For every whole `k ≥ 0` the
  quotient of `2 − 2 cos(kπ/(n + 1))` and `2 − 2 cos(π/(n + 1))` tends to `k²` for `n → ∞`. Without a finite sum: if all
  entries of a table with `n ≥ 2` rows are the real number `b`, except for the real number `a` on the diagonal, its
  eigenvalues are `a − b` and `a − b + n b`, and for `b ≠ 0` the eigenvectors for `a − b` are those with `Σ v_j = 0`.
  For all real `m_1, …, m_p` there are `c_k` with `c_{k+p} = c_k` and a number `K` such that for every `n ≥ 1` and every
  `l` there is an eigenvalue of `T_n` that differs from `n m_l` by at most `K`, and every eigenvalue of `T_n` other than
  0 differs from one of the `n m_l` by at most `K`. Again with a finite sum and with `lo ≤ f(s) ≤ hi` for all `s`: for
  all real `e_1, …, e_n` the table `T_n + diag(e_1, …, e_n)` has a full list of eigenvectors at right angles to each
  other whose eigenvalues `m_1 ≤ … ≤ m_n` satisfy `e_(j) + lo ≤ m_j ≤ e_(j) + hi`, where `e_(j)` is number `j` of the
  `e_i` in order of size. Let `d_0, d_1, …` be real numbers with `|d_0| ≥ |d_1| ≥ …`, and let `lo ≥ 0`. Then the table
  with the entries `d_i d_j c_{i−j}` for `i, j = 0, …, n − 1` (`SMAnchor.fadingRule`) has a full list of eigenvectors at
  right angles to each other whose eigenvalues `m_0 ≥ … ≥ m_{n−1}` satisfy `lo · d_j² ≤ m_j ≤ hi · d_j²`.
- **A polynomial that builds itself** (`SMAnchor.masses_are_zeros_of_a_growing_polynomial`,
  `SMAnchor.linked_ticks_give_different_masses`, `SMAnchor.every_tick_moves_every_mass`,
  `SMAnchor.a_mass_stays_within_the_next_tie`, `SMAnchor.a_special_first_tick_leaves_a_steady_mass`,
  `SMAnchor.any_different_masses_from_linked_ticks`, `SMAnchor.famous_polynomials_build_themselves`,
  `SMAnchor.simplest_ties_know_the_primes`): let `a_k` be real and `b_k` complex numbers for `k = 0, 1, …`. Let `J_n` be
  the Hermitian table with `n` rows that has `a_0, …, a_{n−1}` on its diagonal, `b_k` in row `k` and column `k + 1`, and
  zeros further away from the diagonal (`SMAnchor.chainTable`). Let `P_0 = 1`, `P_1 = x − a_0` and
  `P_{n+2} = (x − a_{n+1}) P_{n+1} − |b_n|² P_n` (`SMAnchor.growingPolynomial`). Then a real number is an eigenvalue of
  `J_n` exactly if it is a zero of `P_n`. If `b_k ≠ 0` for all `k`, then `J_n` has `n` different eigenvalues, and those
  of `J_n` and `J_{n+1}` alternate strictly. For every eigenvalue `E` of `J_{n+1}` and every `m ≥ 0` the table
  `J_{n+1+m}` has an eigenvalue at most `|b_n|` away from `E`. If all `b_k = 1`, `a_0 = A` with `|A| > 1` and all other
  `a_k = 0`, then `J_n` has for every `n ≥ 1` an eigenvalue at most `|A|^(−n)` away from `A + 1/A`. For every list of
  `n` different real numbers there are `a_k` and `b_k ≠ 0` for which it is the list of the eigenvalues of `J_n`. If all
  `a_k` and all `|b_k|²` are whole numbers, `P_n` has whole coefficients, the degree `n` and the first coefficient 1.
  For `a_k = 0` and `|b_k|² = 1` it is Chebyshev's polynomial `S_n`, and for `a_k = 0` and `|b_k|² = k + 1` it is
  Hermite's polynomial `He_n`. Let now `a_k = 2` and `b_k = −1` for all `k`, and `n ≥ 1`. Then the product of the
  eigenvalues of `J_n` is `n + 1`. For `1 ≤ k ≤ n` the eigenvalue `2 − 2 cos(kπ/(n + 1))` of `J_n` is also one of some
  `J_l` with `l < n` exactly if `k` and `n + 1` have a common divisor larger than 1. And `n + 1` is a prime number
  exactly if `J_n` has no eigenvalue in common with any `J_l` with `l < n`.
- **Primes in the simplest growing ball** (`SMAnchor.each_tick_splits_a_prime`,
  `SMAnchor.primes_per_tick_leave_no_big_gap`): let again `a_k = 2` and `b_k = −1` for all `k`, and let `n ≥ 0`. Take
  the product of the eigenvalues `2 − 2 cos(kπ/(n + 1))` of `J_n` over those `k` with `1 ≤ k ≤ n` that have no common
  divisor with `n + 1` except 1. It is the prime number `p` if `n + 1` is a power `p^j` with `j ≥ 1`, and 1 otherwise.
  For each of these `k` the number `2 − 2 cos(kπ/(n + 1))` is an eigenvalue of `J_l` exactly if `n + 1` divides `l + 1`.
  And let `p` and `q` be prime numbers, `0 ≤ c ≤ 1`, and let `k ≥ 0` be a whole number with `2^k/(q − c) < 1/(p − c)`.
  Then at least `k` different numbers `1/(r − c)` with a prime number `r` lie strictly between `1/(q − c)` and
  `1/(p − c)`.
- **Primes as clocks** (`SMAnchor.clocks_agree_only_at_the_top`, `SMAnchor.loops_of_primes_and_their_clocks`,
  `SMAnchor.cost_of_a_tick_counts_clocks_at_the_top`, `SMAnchor.new_clocks_start_when_no_hand_is_up`,
  `SMAnchor.masses_of_all_primes_return_together`, `SMAnchor.alignment_rates_are_not_our_masses`): write `N#` for the
  product of all prime numbers up to `N`. Let `N ≥ 3` and let `t` be a real number. The fractional parts of `t/p` for
  the prime numbers `p ≤ N` are all equal exactly if `t` is a whole multiple of `N#`. A whole number `n ≥ 2` is prime
  exactly if no smaller prime number divides it, and if `N#` divides `n`, every prime number that divides `n + 1` is
  larger than `N`. Let again `a_k = 2` and `b_k = −1` for all `k`, and let `l ≥ 0`. All numbers `2 − 2 cos(kπ/p)` with a
  prime number `p ≤ N` and `1 ≤ k ≤ p − 1` are eigenvalues of `J_l` exactly if `N#` divides `l + 1`. And there are no
  natural numbers `M` and `N` for which `N#/M#` lies between 206.7 and 206.8. If `p` and `q` are different prime numbers
  and `k log p = l log q` for natural numbers `k` and `l`, both are zero, and `exp(Σ_{p ≤ N} log p) = N#`, where the sum
  runs over prime numbers. And for every natural number `n ≥ 1`,
  `log n = Σ_{p ≤ n} log p · #{k : 1 ≤ k ≤ n, p^k divides n}`, where the sum runs over prime numbers.
- **A clock for every whole number, and shuffles** (`SMAnchor.all_clocks_are_up_once_a_full_round`,
  `SMAnchor.costs_of_all_clocks_at_the_top`, `SMAnchor.shuffles_are_clocks`, `SMAnchor.whole_steps_are_not_our_masses`,
  `SMAnchor.full_rounds_and_shuffle_counts_fail`, `SMAnchor.counts_for_the_muon_start_at_82`): let `n` and `t` be
  natural numbers. Every `d` with `1 ≤ d ≤ n` divides `t` exactly if the least common multiple of `1, …, n` divides `t`.
  For `n ≥ 1`, `Σ_{d | n} log d = (number of divisors of n) · (log n)/2`. Every permutation `σ` of a finite set is a
  product of transpositions, and for every natural number `k`, `σ^k = 1` exactly if the length of every cycle of `σ`
  divides `k`. Let `f` map the natural numbers to the positive natural numbers so that `f(m)` divides `f(n)` whenever
  `m ≤ n`. Then there are no natural numbers `M` and `N` for which `f(N)/f(M)` lies between 206.7 and 206.8. This holds
  in particular for `f(n) = lcm(1, …, n)` and for `f(n) = n!`. And there are no natural numbers `a` and `b` with
  `1 ≤ b ≤ 81` for which `a/b` lies between 206.76826 and 206.76830, while `16955/82` does lie between them.
- **The saving at whole ticks, and the cost of a wire** (`SMAnchor.raw_saving_of_a_tick`,
  `SMAnchor.rescaled_saving_of_a_tick`, `SMAnchor.raw_saving_at_a_full_alignment`,
  `SMAnchor.raw_saving_is_the_log_of_a_whole_number`, `SMAnchor.one_distance_needs_a_huge_rank`,
  `SMAnchor.saving_factor_of_a_stretch`, `SMAnchor.free_whole_numbers_fit_any_ratios`,
  `SMAnchor.lepton_masses_need_a_lopsided_table`): let `Λ` be von Mangoldt's function, `Λ(d) = log p` if `d = p^j` with
  `p` prime and `j ≥ 1`, and `Λ(d) = 0` otherwise. For every natural number `n ≥ 1`,
  `log n ≤ Σ_{m | n} m · Λ(n/m) ≤ (n/2) · log n` and `Σ_{d | n} Λ(d)/√d ≤ (log n)/√2`. If `n` is squarefree,
  `Σ_{m | n} m · Λ(n/m) = n · Σ_{p | n, p prime} (log p)/p`. For every natural number `n` there is a natural number
  `K ≥ 1` with `Σ_{m | n} m · Λ(n/m) = log K`. And for natural numbers `r₁ ≥ 2` and `r₂` with `log r₂ / log r₁ > 206.7`,
  `r₂ > 2^206`. For real `m > 0` and `δ`, `∫_{log m}^{log m + δ} e^x dx = m (e^δ − 1)`. And for all real `ρ₁, ρ₂, ε > 0`
  there are natural numbers `d₁, d₂, d₃ ≥ 1` and `r₁, r₂, r₃ ≥ 2` with `|d₂ log r₂ / (d₁ log r₁) − ρ₁| < ε` and
  `|d₃ log r₃ / (d₂ log r₂) − ρ₂| < ε`. Let `A` be a real symmetric 3 × 3 matrix and `λ₁`, `λ₂`, `λ₃` its eigenvalues in
  some order, with `λ₁ > 0`. If `λ₂ ≥ 206.7 λ₁` and `λ₃ ≥ 16.8 λ₂`, or `λ₂ ≥ 16.8 λ₁` and `λ₃ ≥ 206.7 λ₂`, then
  `58339 · det A ≤ (tr A)³`, and in the second case `717778 · det A ≤ (tr A)³`.
- **Which numbers can trade places** (`SMAnchor.savings_pin_every_tick`,
  `SMAnchor.divisibility_shuffle_fixes_small_numbers`, `SMAnchor.divisibility_shuffle_keeps_primes`,
  `SMAnchor.divisibility_shuffle_moves_only_with_a_prime`, `SMAnchor.divisibility_shuffle_takes_multiples_along`,
  `SMAnchor.two_large_primes_can_trade_places`, `SMAnchor.divisibility_shuffle_fixes_smooth_numbers`,
  `SMAnchor.divisibility_shuffle_fixes_powers_of_two`, `SMAnchor.doubling_keeps_the_number_of_ones`,
  `SMAnchor.equally_long_ticks_are_not_aligned`, `SMAnchor.exchange_moves_two_digits`,
  `SMAnchor.no_digit_exchange_keeps_alignments`, `SMAnchor.savings_need_the_earlier_tick`): let `N` be a natural number
  and `f` a map of the natural numbers with `1 ≤ f(n) ≤ N` for `1 ≤ n ≤ N`. Suppose that for all `m`, `n`, `p`, `j` with
  `m ≥ 1`, `n ≤ N`, `p` prime, `j ≥ 1` and `n = m · p^j` there are a prime `q` and an `i ≥ 1` with `f(n) = f(m) · q^i`
  and `f(m) · log q = m · log p`. Then `f(n) = n` for `1 ≤ n ≤ N`. If `f(m) = f(n) · q^i` with
  `f(n) · log q = m · log p` is allowed as well, this fails: for `N = 4` the map with `f(1) = 1`, `f(2) = 4`,
  `f(3) = 3`, `f(4) = 2` satisfies the condition. Suppose instead that `a | b` exactly if `f(a) | f(b)`, for all `a` and
  `b` from 1 to `N`. Then `f(a) = a` if `a ≥ 1` and `a² ≤ N`. For a prime `p ≤ N`, `f(p)` is prime and
  `⌊N/f(p)⌋ = ⌊N/p⌋`. If `1 ≤ n ≤ N` and `f(p) = p` for all primes `p | n`, then `f(n) = n`; this is so in particular if
  all prime factors `p` of `n` have `p² ≤ N`, and for `n = 2^k ≤ N` if `N ≥ 4`. And `f(m · p) = m · f(p)` for a prime
  `p` with `p² > N`, `m ≥ 1` and `m · p ≤ N`. For primes `p ≠ q` with `p² > N`, `q² > N` and `⌊N/p⌋ = ⌊N/q⌋` there is
  such an `f` with `f(p) = q`, `f(q) = p` and `f(n) = n` for every `n` that neither `p` nor `q` divides. For binary
  digits: the sum of the binary digits of `2m` is that of `m`. If `m | n`, `n ≠ 0`, and `m` and `n` have equally many
  binary digits, then `m = n`. Let `exchangeDigits i j n` be `n` if the binary digits of `n` at the places `i` and `j`
  agree, and `n XOR (2^i XOR 2^j)` otherwise. Then its digit at the place `k` is the digit of `n` at the place to which
  the transposition of `i` and `j` sends `k`. And for `i < j`: `2^i | 3 · 2^i`, `3 · 2^i < 2^(j+1)`, and neither of
  `exchangeDigits i j (2^i)` and `exchangeDigits i j (3 · 2^i)` divides the other.
- **Whole-number masses, and families that trade places** (`SMAnchor.whole_number_leptons_need_285101`,
  `SMAnchor.swappable_copies_have_two_values`, `SMAnchor.swappable_families_have_two_masses`,
  `SMAnchor.one_swap_keeps_the_difference`, `SMAnchor.one_swap_allows_any_three_values`): if `a`, `b`, `c` are natural
  numbers with `a, b ≥ 1`, `206.76826 < b/a < 206.76830` and `16.8151 < c/b < 16.8203`, then `c ≥ 285101`, and
  `82, 16955, 285101` satisfy the four inequalities. If `e`, `m`, `t` are natural numbers with `m, t ≥ 1`,
  `206.76826 < e/m < 206.76830` and `16.8151 < m/t < 16.8203`, then `e ≥ 302502`, and `302502, 1463, 87` satisfy the
  four inequalities. Let `M` be a square matrix over a field, indexed by a finite set, with `M(σi, σj) = M(i, j)` for
  every permutation `σ` of the index set. Then there are `x` and `y` in the field with `M v = x v` for every `v` with
  `Σ v_i = 0`, and every `μ` with `M v = μ v` for some `v ≠ 0` is `x` or `y`. The same holds for `Yᴴ Y` if the complex
  matrix `Y` has this property. If `M(τi, τj) = M(i, j)` for the transposition `τ` of two indices `a ≠ b`, then
  `M (e_a − e_b) = (M(a, a) − M(a, b)) (e_a − e_b)`. And for all real `x`, `y`, `z` there is a real symmetric 3 × 3
  matrix `S` that the transposition of the second and the third index leaves unchanged and that has `(1, 0, 0)`,
  `(0, 1, 1)`, `(0, 1, −1)` as characteristic vectors with the values `x`, `y`, `z`; the same three vectors are
  characteristic vectors of `Sᵀ S` with the values `x²`, `y²`, `z²`; every `c` with `S v = c v` for some `v ≠ 0` is `x`,
  `y` or `z`, and every `c` with `Sᵀ S v = c v` for some `v ≠ 0` is `x²`, `y²` or `z²`.
- **A ball without a favourite** (`SMAnchor.no_favourite_leaves_one_function`,
  `SMAnchor.square_root_ties_have_no_favourite`, `SMAnchor.masses_rest_like_equal_charges`,
  `SMAnchor.no_favourite_leaves_no_big_gap`): let `a` be a real number and `g > 0`. For every `n ≥ 0` let `T_n` be a
  Hermitian table with `n` rows. Let `T_n` be what is left of `T_{n+1}` without its last row and column, and let the
  last number on the diagonal of `T_{n+1}` be `a`. Let `c_n` be the last column of `T_{n+1}` without its last entry, and
  let `|⟨v, c_n⟩|² = g` for every eigenvector `v` of `T_n` with the length 1 (`SMAnchor.HasNoFavourite`). Then a real
  number `E` is an eigenvalue of `T_n` exactly if `(E − a)/√g` is a zero of Hermite's polynomial `He_n`. The tables
  `J_n` with `a_k = a` and `b_k = √(g (k + 1))` are an example. `T_n` has `n` different eigenvalues `m_1 < … < m_n`, and
  for each of them `(m_j − a)/g` is the sum of `2/(m_j − m_k)` over all `k ≠ j`. If two different eigenvalues have a
  size of at most `A` and a third one, `E`, has a size of at least `7 A`, there is an eigenvalue whose size lies
  strictly between `A` and the size of `E`.
- **How high the powers of an energy have to be** (`SMAnchor.tenth_powers_leave_a_mass_open`,
  `SMAnchor.twelfth_powers_can_fix_three_masses`, `SMAnchor.seventh_powers_leave_a_mass_open`,
  `SMAnchor.eighth_powers_can_fix_three_masses`, `SMAnchor.fourteenth_powers_leave_the_mixing_open`,
  `SMAnchor.sixteenth_powers_can_fix_masses_and_mixing`): let `A` and `B` be complex `3 × 3` tables, `P = A Aᴴ` and
  `Q = B Bᴴ`. Take the ten numbers `tr P, tr P², tr P³, tr Q, tr Q², tr Q³, tr PQ, tr P²Q, tr PQ², tr P²Q²`, the real
  and the imaginary part of `det A` and of `det B`, and the imaginary part of `tr P²Q²PQ` (`SMAnchor.familyNumbers`).
  Count them with the weights 2, 4, 6, 2, 4, 6, 4, 6, 6, 8, four times 3, and 12 (`SMAnchor.familyPowers`): so many
  entries of the tables are multiplied in them. Let `f` be a real polynomial in these fifteen numbers whose value does
  not change if all entries of `A` and `B` are replaced by their complex conjugates. If no term of `f` has a weight
  above 14 and the determinant of `PQ − QP` is not zero, then for every `ε > 0` there is a unitary `W` such that every
  entry of `W B − B` has a size below `ε`, the fifteen numbers of `A, W B` are not all those of `A, B`, and the value of
  `f` at `A, W B` is at most the one at `A, B`. Let `u` and `d` be three different positive numbers each, in rising
  order, and let `V` be unitary. Then there is such an `f` without a term of a weight above 16 that is never negative,
  and it is zero at `A, B` exactly if `A = U D_u Rᴴ` and `B = U′ D_d R′ᴴ` with unitary `U, R, U′, R′`, where `D_u` and
  `D_d` are the diagonal tables of `u` and `d` and the entries of `Uᴴ U′` have the same sizes as those of `V`. For the
  first three numbers alone, which belong to `A`: let `g` be a real polynomial in them without a term of a weight above
  10, let `m` be three different positive numbers in rising order, and let `U` and `R` be unitary. Then for every
  `ε > 0` there are three different positive numbers `m′` in rising order, not all equal to those of `m` and each less
  than `ε` away from its partner, such that the value of `g` at `U D_{m′} Rᴴ` is at most the one at `U D_m Rᴴ`. For
  every list `m` of three positive numbers in rising order, in which neighbours may be equal, there is a `g` without a
  term of a weight above 12 that is never negative and is zero exactly at the tables `U D_m Rᴴ` with unitary `U` and
  `R`. If `g` may also contain the two parts of `det A`, the first of these two statements holds with 7 instead of 10.
  The second holds with 8 instead of 12, where the zeros of `g` are those tables `U D_m Rᴴ` whose determinant is the
  product of the three numbers.
- **How simple a function can be whose zeros are the masses** (`SMAnchor.small_numbers_keep_zeros_together`,
  `SMAnchor.electron_and_tau_need_a_large_number`, `SMAnchor.three_leptons_need_a_larger_number`,
  `SMAnchor.energy_for_three_leptons_has_large_numbers`, `SMAnchor.large_numbers_fit_any_masses`): let `p` be a
  polynomial in one variable that is not zero, with whole numbers as coefficients, none of them larger in size than `H`.
  If `x` and `y ≠ 0` are complex zeros of `p`, then `|x| < (1 + H)² |y|`. Let `e ≠ 0` and `t` be real numbers with
  `|t| ≥ 3477 |e|`. If `e` and `t` are zeros of `p`, some coefficient of `p` has at least the size 58, and if `e²` and
  `t²` are zeros of `p`, some coefficient has at least the size 3477. Let `a ≠ 0, b, c, d` be whole numbers and
  `x ≠ 0, y, z` real numbers with `|y| ≥ 206.7 |x|` and `|z| ≥ 3477 |x|`. If
  `a X³ + b X² + c X + d = a (X − x)(X − y)(X − z)`, then `|c| ≥ 90`. If the same equation holds with `x², y², z²` in
  place of `x, y, z`, then `|c| ≥ 8000`. Let `m₁, m₂, m₃` be positive numbers with `m₃ ≥ 16.8 m₂` and `m₃ ≥ 3477 m₁`,
  let `D_m` be their diagonal table, and let `U` and `R` be unitary. If the traces `tr P, tr P², tr P³` with `P = A Aᴴ`
  have whole numbers `c₁, c₂, c₃` as their values at `A = U D_m Rᴴ`, then `c₁ ≥ 829`, `c₂ ≥ 686,000` and
  `c₃ ≥ 568,000,000`. For `n` different real numbers `x_i` and every `ε > 0` there is a polynomial of degree `n` with
  whole numbers as coefficients that has `n` different real zeros `y_i` with `|y_i − x_i| < ε`.
- **In how many dimensions the charges of quarks and leptons cancel**
  (`SMAnchor.from_six_dimensions_only_mirror_matter`, `SMAnchor.dimensions_where_charges_cancel`,
  `SMAnchor.families_fit_only_four_dimensions`, `SMAnchor.hypercharge_alone_wants_four_dimensions`,
  `SMAnchor.sizes_of_charge_in_many_dimensions`): for a natural number `r`, real numbers `Y₀, …, Y₄`, whole numbers
  `n₀, …, n₄` and real numbers `t₁, t₂, t₃, s, y` let `S_r = n₀ Q + n₁ U + n₂ D + n₃ L + n₄ E`, where
  `Q = Σᵢ ((tᵢ + s + Y₀y)^r + (tᵢ − s + Y₀y)^r)`, `U = Σᵢ (−tᵢ + Y₁y)^r`, `D = Σᵢ (−tᵢ + Y₂y)^r`,
  `L = (s + Y₃y)^r + (−s + Y₃y)^r` and `E = (Y₄y)^r`. Say that the charges cancel for `m` if `S_{m+1} = 0` for all
  `s, y` and all `t` with `t₁ + t₂ + t₃ = 0`. For `m ≥ 3` they cancel exactly if `n₀ = 0`, `n₁ + n₂ = 0`, one of
  `n₁ = 0` and `Y₁ = Y₂` holds, `n₃ = 0` or `Y₃ = 0` with `m` even, and one of `n₄ = 0` and `Y₄ = 0` holds. Now let
  `Y = (1, −4, 2, −3, 6)` and `m ≥ 1`. Then the charges cancel exactly in these three cases. First, `m = 1`,
  `2n₀ + n₁ + n₂ = 0`, `3n₀ + n₃ = 0` and `n₀ + 8n₁ + 2n₂ + 3n₃ + 6n₄ = 0`. Second, `m = 2` and all `n_k` are equal.
  Third, `m ≥ 3` and all `n_k` are zero. So if all `|n_k|` are equal and not zero, they cancel exactly if `m = 2` and
  all `n_k` are equal, and then `S₁ = 0` as well. For `m ≥ 1` the number
  `6 + 3(−4)^(m+1) + 3·2^(m+1) + 2(−3)^(m+1) + 6^(m+1)` is zero exactly for `m = 2`. For `m ≥ 3` it is also not zero if
  each of its five terms is given any sign. Let `a₀, …, a_k` be different positive real numbers. If `Σ cᵢ aᵢ^(2j+1) = 0`
  for all `j ≤ k`, all `cᵢ` are zero. For `k + 2` different positive whole numbers `aᵢ` there are whole numbers `cᵢ`,
  none of them zero, with `Σ cᵢ aᵢ^(2j+1) = 0` for all `j ≤ k`, and every list `d` of whole numbers with the same
  property satisfies `c₀ d = d₀ c`.

The theorems hold with no hypothesis beyond those stated, and depend on `propext`, `Classical.choice` and `Quot.sound`
only (`lib/check/CheckAll.lean`).

## What the results say, and what they do not

The question behind them: does number theory single out the Standard Model's gauge group? The results give the group
an arithmetic home and show where that home stops.

- **A home.** The lock is the group of units `{±1, ±ω, ±ω²}` of `ℤ[ω]`, `ω = e^{2πi/3}`: over `ℚ(√−3)` and no other
  quadratic field the lock of order 6 is made of rational points (`SMAnchor.lockRational_six_iff`,
  `SMAnchor.quadratic_roots_of_unity`), and so is the centre `{±1} × {1, ω, ω²}` of `SU(2) × SU(3)`. The centre of the
  whole group is a circle. The facts behind this are known: the kernel for `S(U(m) × U(n))` is in Møller (2011, p. 31)
  and its order in Blau, Hussain and Thompson (1996, p. 58), and Ogonowski (2026, version 3, §3.5) matches the units of
  `ℤ[ω]` with the centre of `SU(3) × SU(2)`.
- **Not a selection by itself.** The lock test sees only the exponent of the lock (its order, if the lock is cyclic) and
  the field: a lock of order 2 passes over every field of characteristic zero (`SMAnchor.lockRational_two`), so
  `U(2) = (U(1) × SU(2))/Z₂`, `Sp(n)·U(1)` and many other groups pass it as well. Of the groups `S(U(m) × U(n))`,
  `1 ≤ m ≤ n`, thirteen have a lock that passes it over an imaginary quadratic field (`SMAnchor.lock_quadratic_pairs`).
- **The lock and the matter: known, now formal.** Froggatt, Smith and Nielsen (1996, appendix A.3, arXiv:hep-ph/9605251)
  report the fourteen-fermion content as the smallest solution found by Geng and Marshak, who set it aside with
  arguments about masses and about the gravitational anomaly; Frampton and Mohapatra (1994) instead assume that no
  fermion has `Y = 0`. Froggatt, Smith and Nielsen observed that the Standard Model's charge quantisation rule, the `Z₆`
  quotient, already excludes that content and, if all three factors of the group act, leaves one family with its
  hypercharges scaled by `6n + 1`; Gomes (2026, arXiv:2612.29358) makes the same remark about `Y = 0` for `Q`. The Lean
  theorems prove this for the six kinds of multiplet (`SMAnchor.exotic_fourteen`, `SMAnchor.weyl_ge_fifteen`), with the
  family's colour mirror (`3` and `3̄` exchanged) as the only other content with fifteen, and show that the `Z₂` or the
  `Z₃` part of the lock alone suffices; the `6n + 1` is the condition `6Y ≡ 1 (mod 6)` on the `(3,2)`, part of
  `SMAnchor.Content.Lock 6`. The minimality is still an input, and it gives one family where three are observed.
- **A characterisation, with two inputs that are not arithmetic.** Asking for the largest lock that an imaginary
  quadratic field allows, the whole unit group of `ℤ[ω]`, leaves five groups `S(U(m) × U(n))`, and `S(U(2) × U(3))` is
  the smallest (`SMAnchor.lcm_six_iff`, `SMAnchor.sm_smallest`). So the Standard Model's group is "the smallest
  `S(U(m) × U(n))` whose lock is the unit group of `ℤ[ω]`". The family `S(U(m) × U(n))` and the minimality are inputs,
  and the statement was found knowing the answer: it characterises the group and predicts nothing else.
- **Hypercharges need the particle content.** Anomaly cancellation fixes the hypercharges only once the content is
  chosen: without a right-handed neutrino it does, up to scale and the exchange `u^c ↔ d^c`, apart from a second
  solution with `Y_Q = Y_L = Y_e = 0` (`SMAnchor.hypercharge_unique`); with one it leaves a free parameter besides the
  scale (`SMAnchor.hypercharge_not_unique`), and the solutions are then three planes (`SMAnchor.anomaly_planes`). The
  lock does not remove the freedom: it leaves the whole coset `a + 2b ≡ 1 (mod 6)` of integers `a`, `b`
  (`SMAnchor.lock_hypercharge_free`). Lohitsiri and Tong state the first part for `Y_Q ≠ 0`: with `ν^c`, the gauge and
  gravitational anomalies together leave only the combinations of `Y` and `B − L` (if `ν^c` has no Majorana mass; with
  one it carries no hypercharge, and the charges are fixed as without it, their p. 4); they do not mention the exchange.
  That for rational charges without `ν^c` the gauge anomalies alone force the gravitational one is theirs too.
  Tooby-Smith (2024, §3.3) formalised it in the Lean library HepLean, taking Fermat's last theorem for cubes as an
  assumption because Mathlib did not contain it then; `SMAnchor.grav_of_gauge_rat` needs no assumption. The form with
  the lock is a direct check.
- **The observed hypercharges are the smallest that balance, and nothing here says why a theory should take the
  smallest.** When the hypercharges may differ from family to family, the anomalies and the lock of six leave infinitely
  many choices for three families (Bandyopadhyay 2026, abstract), so something else has to choose. By
  `SMAnchor.lock_smallest_charges` the observed choice is the one whose largest `|6Y|` is the smallest, for every number
  of families; for three families Bandyopadhyay found this by a search with a computer, for this measure of size and for
  three others (Table SI there). It takes the whole lock of six (`SMAnchor.lock_part_smaller_charges`). The same paper
  puts a rule from physics in the place of "smallest": if every magnetic monopole that the lock allows exists, the
  observed hypercharges are, for three families, the only ones whose smallest monopole binds the fewest one-handed
  modes. The limits. The lock and the kinds of multiplets are put in, "smallest" is a choice and not a law of physics,
  the statement holds for every number of families and so does not say why there are three, and it was written after the
  answer was known.
- **No number of families.** Anomalies of family symmetries scale with `N`, and every `N ≥ 2` is the least number of
  families that some `ℤ_N` allows (`SMAnchor.family_number_free` for the symmetry, `SMAnchor.family_anomaly_free_iff`
  for the count), so anomalies alone single out no number of families. Those of the gauge group itself only make the
  five kinds of multiplets come in equal numbers (`SMAnchor.copies_equal`, textbook). Where a model does fix the number,
  it takes it from another input: from the colours in models with `SU(3)_L` in which every lepton family is one triplet
  and every quark family one triplet or its conjugate (`SMAnchor.families_eq_colours`; Frampton 1992; in other `SU(3)_L`
  models the anomalies can cancel inside each family, Ponce, Flórez and Sánchez 2002), and from the choice of flux in
  the F-theory models below, where "three chiral families" is imposed as a condition (Cvetič, Halverson, Lin, Liu and
  Tian 2019, eq. (8)). Discrete and topological conditions behave the same way. Baryon triality's mod-9 anomaly asks for
  a multiple of three families because one family contributes `−3` (`SMAnchor.triality_families`; the `H_d` charge
  printed in García-Etxebarria and Montero's table 1, `1`, would give the two Yukawa couplings of `H_d` and the `μ`-term
  charge `2`, so the count uses `−1`). Coupling the symmetry to a topological field theory can remove a condition of
  this kind, so it is not needed for consistency at low energies (same paper, p. 62). The mod-16 anomaly belongs to an
  extra `ℤ₄` symmetry made of hypercharge and `B − L`, which the authors assume to be gauged (their §4.3); it fixes the
  number of right-handed neutrinos modulo 16 given the families, not the families (`SMAnchor.z16_families`), and the
  Standard Model without that symmetry has no such condition (their p. 24). Wang's condition `c₋ ≡ 0 (mod 24)`, on the
  chiral central charge `c₋` after a reduction to 1 + 1 dimensions, gives `3 ∣ N` from the sixteen Weyl fermions of a
  family, so from the three colours (`SMAnchor.wang_families`), and it assumes that all fermions have the same chirality
  after that reduction. The first and the last are cases of one fact: an anomaly is additive over identical families, so
  the least number of families it allows is the order of one family's anomaly in the anomaly group
  (`SMAnchor.anomaly_families`). Whether that order is three depends on the condition imposed, which sets the group, and
  on the content of a family: it is the order of `−3` in `ℤ₉` for baryon triality, and of `8` in `ℤ₂₄` for Wang's
  condition, which imposes no symmetry.
- **The group and its family leave the number of families, the strengths and the masses open.** By
  `SMAnchor.group_leaves_open` every number of families, every three positive strengths and every table of masses and
  mixings occurs in a world with the group, ordinary families, cancelled anomalies, no mass without the Higgs field, a
  trivial lock of six and one Higgs doublet. So these properties fix none of them, and they ask for no further particle:
  the known content, with massless neutrinos, is itself such a world. (Masses for the neutrinos need neutral partners,
  which are not counted here and could have a mass without the Higgs field.) This is how the Standard Model is usually
  presented, with couplings of the quarks to the Higgs field that are "3×3 complex matrices" (review 12 of the Particle
  Data Group, eq. (12.1)); what is added here is the general `N` and a proof. Whatever fixes one of these numbers has to
  be added. Demands that only add up, such as that the total of an anomaly vanishes, allow `2N` families whenever they
  allow `N`, together with any lower limits, so they never single out a number above one
  (`SMAnchor.demands_without_a_cap`). To single out `N` a demand has to be added that holds for `N` and fails for `2N`:
  for example a cap, or a balance of the families against something that does not grow with them. In a balance the
  number is the ratio of the two (`SMAnchor.demands_that_count`), as in the trace-anomaly count of the next item, where
  the families are weighed against the force carriers. The limits. Only the listed properties are covered, at one
  energy; a property that ties the matter or the strengths to the group in another way is not. The statement was written
  after the answer was known, and it is about this group with these properties, not about the universe.
- **Families from the trace anomaly, on a physical hypothesis.** Boyle and Turok (2021) propose that dimension-zero
  scalars cancel the vacuum energy and both coefficients of the trace anomaly. Then the Weyl fermions number four times
  the vectors, 48 for the Standard Model's 12, which is three families with right-handed neutrinos, and there is no
  elementary Higgs field. The ratio is older than the proposal: for the two coefficients of the trace anomaly alone, de
  Berredo-Peixoto and Shapiro (2001, eq. (38)) had counted the four-derivative scalars and three-derivative spinors that
  cancel them, and without ordinary scalars and three-derivative spinors their formulas give four Weyl fermions and
  three four-derivative scalars for each vector. In that form the colours enter through the 12 vectors and the 16
  fermions per family. With the number of colours left free, for `su(2) ⊕ su(n) ⊕ u(1)` and families of the same shape,
  the condition holds with more than one colour only for three colours and three families
  (`SMAnchor.trace_anomaly_families`), and the one-colour solution is vector-like if each family is anomaly-free
  (`SMAnchor.trace_anomaly_one_colour`). A divisibility condition of this kind has few solutions in general, so the
  failure of the other numbers of colours is a check of the condition rather than evidence for it. The count rests on a
  hypothesis about physics, not on arithmetic: free, massless fields at lowest order (the authors stress that
  interactions strongly affect the vacuum energy and the trace anomaly), the weight `2` of the dimension-zero scalars in
  the vacuum energy (`SMAnchor.trace_anomaly_weight`), exactly one `ν^c` per family and no other fermions
  (`SMAnchor.trace_anomaly_singlets`; the smallest consistent family, 15 Weyl fermions without `ν^c`, would be needed
  `48/15` times), only the Standard Model's vectors (`SMAnchor.trace_anomaly_vectors`: those of the left-right and the
  Pati-Salam algebra give no solution with three colours), no elementary Higgs field, and dimension-zero scalars as the
  only fields that cancel. Given the hypothesis, the count can also pick the gauge group: with spinor families (the even
  exterior algebra, which leaves no choice of particles), among the groups `S(U(m) × U(n))` with two non-abelian factors
  it holds only for `S(U(2) × U(3))`, with three families (`SMAnchor.trace_anomaly_spinor_two`). That still needs the
  two-block class and the two non-abelian factors as inputs: without the second, `(1, 1)`, `(1, 2)`, `(1, 4)` and
  `(1, 8)` pass, and a third block admits `S(U(2) × U(2) × U(3))` with one family
  (`SMAnchor.trace_anomaly_three_blocks`). Asking for the largest lock the test allows can replace the second input: of
  the five two-block solutions, four have a lock that passes it, and the largest of their locks, of order 6, is that of
  `S(U(2) × U(3))` with three families; the lock of order 4, over `ℚ(i)`, goes with `S(U(1) × U(4))` and four
  (`SMAnchor.trace_anomaly_spinor_lock`). Two physical conditions sharpen this. A spinor family has no perturbative
  gauge anomaly (cubic, or mixed with gravity) under any subgroup of `SU(m + n)` unless `m + n = 3`:
  `SMAnchor.spinor_family_anomaly` proves this along diagonal directions for `m + n ≥ 4` (for `m + n = 2` every weight
  is `0`), and the extension to the whole Lie algebra is Roepstorff's eq. (23), not formalised. For `m + n ≥ 4` every
  global anomaly on manifolds with a spin structure cancels too (not formalised): the family is the restriction of an
  `SU(m + n)` representation with no perturbative anomaly, and `Ω₅^Spin(BSU(s)) = 0` for `s > 2` (García-Etxebarria and
  Montero), so it has none on any subgroup, as they argue for the Standard Model inside `SU(5)`. The family is chiral
  under `S(U(m) × U(n))` exactly when `m + n` is odd (`SMAnchor.spinor_family_conjugate`,
  `SMAnchor.spinor_family_centre`; reading the subset sums as weights is textbook). Together with the lock test these
  conditions leave only two theories, `S(U(1) × U(4))` with four families and `S(U(2) × U(3))` with three, and their
  locks, of orders 4 and 6, are rational exactly over `ℚ(i)` and `ℚ(√−3)`, the two imaginary quadratic fields with roots
  of unity other than `±1` (`SMAnchor.trace_anomaly_spinor_chiral`; the fields by `SMAnchor.quadratic_roots_of_unity`).
  The two physical conditions alone also leave `S(U(1) × U(8))` with one family, whose lock of order 8 fails the test;
  the lock test removes only that one. That the survivors use the two special fields follows from their lock orders and
  is not evidence. Among the five two-block solutions the selection is over-determined: `φ(lcm(m, n)) = 2` alone leaves
  the same two (`SMAnchor.trace_anomaly_spinor_fields`), and so does asking for more than one family together with
  chirality and anomaly freedom (read off from the five solutions), so the arithmetic and the physical conditions are
  interchangeable here and the selection carries little weight as evidence. With two or more blocks of any sizes,
  chirality, anomaly freedom and the lock test leave five theories: the two, `S(U(1) × U(2) × U(2))` with two families,
  `S(U(1)⁵)` with one and `S(U(2) × U(2) × U(3))` with one (`SMAnchor.trace_anomaly_spinor_five`). For two or more
  blocks the lock is the kernel of the map from the group's central torus times `∏ SU(nᵢ)` onto the group, and its
  exponent is `lcm(nᵢ)` (a short check, not formalised). Two other conditions, chosen with these alternatives in view,
  leave the same two, both chiral and anomaly-free: more than one family (the observed replication of families) and a
  lock made of points of an imaginary quadratic field but not of `ℚ` (`SMAnchor.trace_anomaly_spinor_replicated`). One
  family would also admit `S(U(2) × U(2) × U(3))`, whose lock `ℤ/2 × ℤ/6` is not cyclic (a cyclic lock instead of more
  than one family gives the same two: `SMAnchor.trace_anomaly_spinor_cyclic`; with three or more blocks cyclicity is an
  extra condition), and a lock over `ℚ` would admit groups whose locks are made of signs, the chiral anomaly-free ones
  being `S(U(1) × U(2) × U(2))` with two families and, with a single block and a trivial lock, `SU(5)` with six and
  `SU(7)` with three (for a single block a check, not formalised). The full list for two or more blocks has nine
  theories, and it gives a dictionary from fields to theories (`SMAnchor.trace_anomaly_spinor_all`,
  `SMAnchor.trace_anomaly_spinor_fields`): five locks are made of signs, `ℚ(i)` belongs only to `S(U(1) × U(4))` with
  four families, `ℚ(√−3)` to `S(U(2) × U(3))` with three and `S(U(2) × U(2) × U(3))` with one, and `ℚ(ζ₈)` to
  `S(U(1) × U(8))` with one (the field from the exponent of the lock: textbook). Wang's mod-24 condition, imposed on the
  nine, leaves only `S(U(2) × U(3))` with three families (`SMAnchor.trace_anomaly_spinor_wang`; with a single block
  `SU(5)` with six and `SU(7)` with three also pass, a check not formalised); it was proposed knowing the answer and its
  physical status is open, so this is one more selection made after the fact, not evidence. The two survivors differ in
  kind: the `(1, 4)` family is equivalent to its conjugate under its `SU(4)` alone, so its chirality rests on the
  `U(1)`, while the `(2, 3)` family is chiral under `SU(2) × SU(3)` (checks made in this project, not formalised). What
  remains is a choice between two fields, not among many groups, and the arithmetic does not make it: choosing `ℚ(√−3)`
  over `ℚ(i)` still needs the larger lock or two non-abelian factors. Both survivors have `m + n = 5`, and they are the
  only ways to split five into two blocks, so the same pair returns wherever a rule asks for two blocks of total size
  five. In grand unification an `SU(5)` adjoint Higgs field with a potential even in the field leaves `S(U(2) × U(3))`
  or `S(U(1) × U(4))` according to the sign of one quartic coupling (checked numerically in this project; the classic
  analysis of such breaking patterns is Li's): that moves the choice to a sign and does not make it. Krasnov (2025)
  meets the same pair as the subgroups of `SO(10)` that commute with two commuting complex structures, `U(4) × U(1)` and
  `U(3) × U(2)`, and picks the second by a condition on pure spinors. The count with spinor families was found by this
  project after the answer was known, and the project's prediction for three blocks of size at least 2 (no solution)
  failed (`SMAnchor.trace_anomaly_three_blocks`). Boyle and Turok's proposal was made knowing the answer, and its
  physics is disputed: Cline and Hell (2026) argue that the theory has a ghost that violates unitarity (the weight `2`
  needs it), that without it the vacuum energy is not cancelled, that with the allowed linear couplings of the new
  fields to curvature the cancellation would be possible for any field content, and that their coupling to ordinary
  matter gives a confining fifth force. Bateman and Turok (2026) present a four-derivative scalar theory quantised on an
  indefinite (Krein) space of states, with perturbative unitarity in the form of the optical theorem and positive
  tree-level probabilities; whether this answers the objections for the dimension-zero scalars is not settled here: it
  treats one shift-symmetric scalar in flat space, which it relates to the conformal factor of the metric in quadratic
  gravity, not 36 conformally coupled scalars on a curved background. For unitary conformal matter the coefficient `c`
  is positive (it is proportional to the two-point function of the stress tensor; textbook), so such matter alone cannot
  cancel `c`, and a cancellation needs fields that contribute negatively, such as the dimension-zero scalars; Boyle and
  Turok note that gravitinos, which are not conformal matter, also contribute negatively. Boyle, Turok and Vaibhav
  (2025) give a related condition, that the stress tensor and its correlators be finite in the ultraviolet; it amounts
  to the same three linear conditions, so it is met by the same content (12 vectors, three families of 16 Weyl fermions
  and 36 four-derivative scalars) and selects nothing new. An older count of the same kind fixes the size of a gauge
  group: the divergences and anomalies of `N = 4` conformal supergravity (`N` here counts supersymmetries, not families)
  cancel when it is coupled to `N = 4` super Yang–Mills theory with a gauge group of dimension 4 (reviewed by Tseytlin,
  2017).
- **F-theory gives the group a second home, and does not select it either.** Among the sixteen toric fibres, `F₁₁` gives
  exactly the gauge group `(SU(3) × SU(2) × U(1))/Z₆` and the five representations of one family (Klevers, Mayorga Peña,
  Oehlmann, Piragua and Reuter 2014; the `Z₆` by Cvetič and Lin 2017). Nothing in the construction picks `F₁₁` out of
  the sixteen; the Higgsing network cannot, since a symmetry of it exchanges `F₁₁` and `F₁₂` (`SMAnchor.fibre_twin`),
  and the number of families is set by the flux. That the network has exactly four symmetries, with `F₁₁` and `F₁₂` the
  only images of `F₁₁`, is a computer check, not in Lean. Over a base, if the two divisor classes that choose the
  fibration are both the anticanonical class `K̄` of the base (`S₇ = S₉ = K̄`), the D3 count of the three-family models
  allows exactly six positive values of `K̄³`, those that Cvetič, Halverson, Lin, Liu and Tian (2019) list
  (`SMAnchor.fibre_three_families`). Generalised to `N` families (our step, giving necessary conditions only), it does
  not fix `N`: `N = K̄³/2` is allowed on every base. The source puts three families in (its eq. (8)) and asks which
  bases allow them; by its estimate toric bases with `K̄³ = 6` dominate the count, and these are the ones that admit
  only `N = 3` (`SMAnchor.fibre_forced_families`). This is a condition on that one flux: with further flux switched on
  it need not hold (Jefferson, Taylor and Turner 2022, p. 57). Nor do the common bases suit the strengths of the forces:
  where the theory is under control, realistic strengths occur, by the estimate of Cvetič, Halverson, Lin and Long
  (2020), only on bases with `h^{1,1} ≤ 5` (at most five independent divisor classes), a share of about `10⁻¹¹`. The
  smallest `K̄³` among the toric bases examined in this project, 4, admits only `N = 2`, and the sextic double solid,
  `K̄³ = 2`, admits `N = 1` and `N = 3` (`SMAnchor.fibre_d3_families`). Whether these flux choices pass every other
  consistency condition is not checked.
- **Self-dual phases: a description, not a selection.** Córdova, Hsin and Zhang show that a theory in 3 + 1 dimensions
  with a `ℤ_N` one-form symmetry and a non-invertible duality `S` can have a symmetric gapped phase only when
  `N = a² + b²`, and with a triality `ST` only when `N = a² + ab + b²`; for other `N` the duality or triality defects
  "can only appear in gapless phases". For `S` they find no further obstruction to a symmetric gapped phase, but a
  second invariant can exclude one without topological order (their Theorems 1 and 2); for `ST` it can exclude every
  symmetric gapped phase, for the allowed `N` too (§3.5.1). Apte, Córdova and Lam give the same conditions in another
  form, and their table of the duality case lists `6` among the orders for which a theory that keeps the duality is
  gapless. With `SMAnchor.lock_order_norms`, `6` is the only lock order the test allows that is excluded for both (for
  another self-duality of the same family, the gauging `ST⁴`, their (2.19) allows it: `6 = 1 + 1 + 4`). This was found
  after the answer was known, and it selects no behaviour. The conditions are those found on spin manifolds; gapped
  phases without topological order are excluded for both already at `N = 4`; in the phase diagram that Apte, Córdova and
  Lam advocate for the Villain lattice theory at its self-dual coupling, `N = 5` and `N = 6` alike flow to the photon
  (Maxwell) phase with `e² = 2π/N`, while `N ≤ 4` breaks the duality (for `N = 4` with this action an early simulation
  saw instead two transitions close together with a `U(1)` phase between them: Fukugita, Kaneko and Kobayashi 1982, p.
  10), and the ordinary Wilson action of `ℤ₆` has no self-dual coupling at all (`SMAnchor.z6_wilson_not_selfdual`); with
  that action simulations found long ago a single first-order transition for `N ≤ 4` and, for `N ≥ 5`, two transitions
  with a massless `U(1)` phase between them (Creutz, Jacobs and Rebbi 1979; Fukugita, Kaneko and Kobayashi 1982), so
  what separates `ℤ₄` from `ℤ₆` there is the size of `N`, not the rings `ℤ[i]` and `ℤ[ω]`; in the Cardy–Rabinovici
  model, a lattice model whose continuum description has the triality, a mixed anomaly with gravity excludes
  triality-invariant gapped phases for every `N` (Apte, Córdova and Lam, §IV, after Hayashi and Tanizaki 2022); and the
  criterion asks for a `ℤ_N` one-form symmetry, while the Standard Model with the whole `ℤ₆` divided out has no electric
  one, only a magnetic `U(1)` one if there are no dynamical monopoles (Bai and Yang 2026). On links in
  `S(U(2, ℤ[ω]) × U(3, ℤ[ω]))` without matter, the centre (a `ℤ₆`) gives an exact one at every coupling, but it does not
  act on hypercharge: both determinants are `1` on it (a short argument, not formalised). The relation between duality
  defects and complex multiplication is itself published: van de Heisteeg, Lin and Maggiorotti recast duality defects of
  Maxwell theory in terms of complex multiplication for two-tori. Separately, and without complex multiplication, Chen,
  Cherman and Neuzil note that the topological manipulations of a `ℤ₆` one-form symmetry in a fermionic theory such as
  the Standard Model form a group of order 72, `PSL(2, ℤ₂) × PSL(2, ℤ₃)`, leaving open which of the 72 resulting
  theories are equivalent.
- **A sum over whole-number links is finite only if the sites carry a field that finitely many transformations fix.** In
  a lattice gauge theory the links could take values in a countable group, such as the S-integer points of the Standard
  Model's group, with a sum over configurations in the place of the integral. Take a finite graph with a few links to
  spare and a positive gauge-invariant weight that is a product of local factors, bounded plaquette factors such as
  Wilson's included. Its total over the gauge classes can be finite if and only if the field values at a site form
  countably many orbits and each is fixed by only finitely many gauge transformations
  (`SMAnchor.finite_total_iff_finite_stabilisers`); for links alone, if and only if the group is finite
  (`SMAnchor.finite_total_links_iff`). This holds whether each gauge class is counted once or, as is usual for a finite
  gauge group (Freed and Quinn 1991, p. 9), with the inverse of the number of gauge transformations that fix one of its
  configurations. The reason: two links that both differ from `1` and lie far apart have a relative orientation that no
  plaquette sees, and an infinite group has infinitely many of these, all with the same weight. The theorem needs a few
  link values with which only finitely many of the elements that fix a given site value commute. For links alone no
  infinite commutative group has them, and there the total can be finite: an example is the `ℤ` gauge theory dual to
  `U(1)` theory in four dimensions, if certain cohomologies of the lattice are trivial (Oeckl and Pfeiffer 2001, pp. 3
  and 22–25). For links alone and `S ∋ 2` the S-integer points of `SU(2)` and of `SU(3)` have them, namely the matrices
  listed under "Whole-number gauge fields" (a short step, not formalised). So do those of `S(U(2) × U(3))` if no prime
  in `S` splits in `ℚ(√−3)`; if one does, infinitely many scalar pairs fix every configuration of links, and the second
  way of counting gives every class the weight `0`. This is a statement about weights of this kind, not about forces. A
  weight that is not local escapes it: there are countably many gauge classes, and the weight `2^{−j}` on the `j`-th has
  a finite total and vanishes nowhere. So do Wilson's integral over the whole compact group; the dual form of the
  ordinary theory, an exact sum over representations (Oeckl and Pfeiffer 2001, p. 18), whose terms can be negative
  (Cherrington, Christensen and Khavkine 2007, p. 8); and quantum link models, in which the entries of a link are
  operators (Chandrasekharan and Wiese 1996, pp. 1–3). The question matters to those who want link values closed under
  multiplication and as fine as they like: for every Lie group but `U(1)`, Hartung and coauthors (2022, p. 1) write,
  "there is no class of asymptotically dense discrete subgroups". A countable dense group looks like a way out; by the
  theorem it is one only with a site field, and then the gauge symmetry that is left at a site is finite. That an
  infinite gauge group needs care is well known. Birmingham and Rakowski (1993, p. 17) ask that the group "should have
  an invariant measure and finite volume, or new ideas are required"; for a noncompact Lie group Freidel and Livine
  (2002, p. 4) "divide by the infinite volume of the gauge group"; for links in a Lie group whose elements are counted
  one by one, Bahr, Dittrich and Geiller (2015, pp. 16–17) note that states averaged over the gauge group "have infinite
  norm" and build the space of gauge-invariant states in another way; and Borsten and Kim (2026, p. 3) name countably
  infinite subgroups of `SU(2)` and set them aside, because "these are not truly discrete". The theorem for a countable
  nonabelian link group was not found in print; its proof uses only classical arguments.
- **With a maximal tree fixed, a summable weight on the links alone sees only the FC-centre.** A cruder way of counting
  shows which links cause the trouble. For links in a countable group a measure on one link that is invariant under
  gauge transformations at its two ends is a multiple of counting measure (a standard fact, not formalised here), and
  once the links of a maximal tree are fixed the remaining gauge transformations conjugate every link by the same
  element. The partition function is then the sum of the weight over the configurations of the other links. If it is
  finite, the weight is summable, so by `SMAnchor.gauge_weight_support` it vanishes unless every link lies in the
  FC-centre, the elements with finitely many conjugates; on a finite lattice every configuration of such links carries a
  summable invariant weight, the indicator of its orbit (`SMAnchor.gauge_weight_support_sharp`). This sum does not
  divide by the remaining transformations. If the group is infinite, there are infinitely many of these, and the item
  before is the one to rely on. The principle behind this condition is classical. On a countable set on which a group
  acts, an invariant weight with a finite total lives on finite orbits; Benoist and Quint (2011, Lemma 8.3) prove a more
  general statement and call it a classical result. In operator algebras, the centre of a group's von Neumann algebra
  consists, in Banica's words, "of the functions which are constant on the finite conjugacy classes"; on the infinite
  classes these functions vanish; and Amrutam and Jiang (2022, Lemma 2.7) have the form for conjugation by the elements
  of a subgroup. That in a lattice in a centre-free semisimple group without compact factors over the real and the
  `p`-adic numbers every element but `1` has infinitely many conjugates is Lemma 5.4 of Bader, Gelander and Levit
  (2024). When the link group is dense in a connected group, the surviving links are central in it
  (`SMAnchor.gauge_weight_central`). The centre of the Standard Model's group is a circle, the scalar pairs `(z, w)`
  with `z²w³ = 1`, which is hypercharge. For `S = {2}` the S-integer points are not dense in the whole group, because
  the determinant of the `U(2)` part is then one of the six units of `ℤ[ω]` (`SMAnchor.eisenstein_norm_four_pow`). But
  it is enough that the S-integer points of `SU(2)` and of `SU(3)` are dense in these two groups. They are if `S`
  contains `13` (`SMAnchor.eisenstein_su2_dense`, `SMAnchor.eisenstein_su3_dense`) and, by strong approximation, if `S`
  contains any prime other than `3` (textbook, not proved here). The surviving links are then scalar in both parts
  (`SMAnchor.fixed_of_dense_finite_orbit`, for conjugation), so this sum sees only links in the circle of hypercharge.
  When `2` is in `S`, no density is needed: with `ω = e^{2πi/3}`, `eisHalfA ω` and `eisHalfB ω` lie in
  `SU(2, ℤ[ω, 1/2])`, and `blkUp` and `blkDown` of them in `SU(3, ℤ[ω, 1/2])`, so a summable gauge-invariant weight on
  links in `S(U(2) × U(3))` with entries in the S-integers of `ℚ(ω)`, for any `S` containing `2`, sees only links whose
  two blocks are multiples of `1` (`SMAnchor.eisenstein_sm_gauge_weight`): with a tree fixed, the sum over the
  whole-number Standard Model's links sees only links in the circle of hypercharge, and for `S = {2}` there are just six
  of these, `(±1, w)` with `w³ = 1`, because the elements of norm one in `ℤ[ω, 1/2]` are the six units
  (`SMAnchor.eisenstein_norm_four_pow`). On links in `SU(2, ℤ[ω, 1/2])` it sees only `±1`
  (`SMAnchor.eisenstein_weak_gauge_weight`). For sets `S` that contain `13` the same follows from density
  (`SMAnchor.eisenstein_sm_gauge_weight_thirteen`). For other sets with a prime different from `3` it follows from the
  density just quoted, and for `S = ∅` and `S = {3}` it is false: the `U(2)` parts are then monomial, with one nonzero
  entry in each row and column (`SMAnchor.eisenstein_two_norms_three_pow`), so `(diag(1, −1), −1)` has only two
  conjugates and is not scalar. Nor can a summable weight on links in a dense group be a continuous function of the link
  near any link it does not suppress (`SMAnchor.summable_discontinuous_dense`): a continuous weight such as Wilson's can
  stay as a factor on the plaquettes, but the factor of a single link has to depend on something the group's topology
  does not see, such as the denominators of the entries. The statement is about summable weights: deterministic updates
  of the kind in `SMAnchor.controlled_translation_covariant` are exactly gauge covariant in any group, while an update
  that looks only at the link itself is covariant only if it is a central translation
  (`SMAnchor.single_link_update_central`). 't Hooft wrote that it "may well be that we have to replace the usual local
  symmetry group by a unitary transformation group based on integers", and left the question open; R. A. Wilson proposed
  a finite group, isomorphic to the binary icosahedral group of order 120, as the answer. That group contains the
  quaternion group `{±1, ±i, ±j, ±k}` (textbook); `SU(2)` over `ℚ(√−3)` has no quaternion subgroup
  (`SMAnchor.eisenstein_su2_no_quaternion`), while over `ℚ(i)` it has one (`SMAnchor.gaussian_su2_quaternion`).
- **For any finite list of measurements a few whole-number configurations are enough, for these forces as for others.**
  Take the ordinary theory on a finite lattice, without matter fields, with links in the whole of `S(U(2) × U(3))` and
  Wilson's weight, and any finite list of continuous real functions of the links, such as the real and imaginary parts
  of all Wilson loops up to a given length. Their averages are exactly those of a few configurations whose links have
  entries in `ℤ[ω, 1/13]`, weighted by the same law and counted with suitable positive multiplicities
  (`SMAnchor.sm_averages_whole_numbers`). This does not contradict the item before. There the weight had to be exactly
  gauge invariant and summable over all whole-number links; here there is a finite list of configurations, its
  multiplicities are real numbers that depend on the functions chosen and need not be local, and no gauge invariance is
  claimed. With rulers at the sites a weight can be local, exactly gauge invariant and exact at once, for the average
  over all links with no plaquette factor: for any finite list of functions of one link there is a factor for each link,
  nonzero on finitely many values, that gives all products of these functions over the links their exact averages
  (`SMAnchor.exists_exact_biinvariant_weight`, `SMAnchor.exact_weight_links`). The list has to be chosen anew as the
  coupling changes. For one law on whole-number links, the steps of the coupling parameter `b` times the mean energies
  add up to a bounded sum (`SMAnchor.fixed_law_sum_mean_le`), while in the ordinary theory the mean energy falls only
  like a constant over `b` (textbook) and such sums have no bound. Nor does it favour the Standard Model: the proof
  needs only a compact group and a dense set of links (`SMAnchor.exists_exact_weighted_average`), and `13` has no
  meaning beyond being the smallest prime for which the short proof below works. Nothing is said about a continuum
  limit. For matter fields there is only the remark that integrals of complex functions over an open set of link
  configurations, as chiral theories need, are exact finite sums over whole-number ones as well
  (`SMAnchor.exists_exact_integrals_on_open`). That finitely many points reproduce finitely many integrals is a
  classical theorem (Richter, Tchakaloff; textbook).
- **A ruler at every site is enough.** A *ruler* is here a site field whose values form one orbit of the gauge group,
  each fixed by only finitely many gauge transformations. With one, a finite graph has a positive, exactly
  gauge-invariant weight, one factor for each link, whose total is finite (`SMAnchor.exists_local_ruler_weight`), and
  bounded plaquette factors may be added (`SMAnchor.exists_finite_total_of_finite_stabilisers`). Give the ruler one
  value at every site, which physicists call unitary gauge. What is left is a gauge theory of the finite group that
  fixes this value, with links in the larger group: the symmetry left is that of a finite group and no more
  (`SMAnchor.finite_gauge_in_disguise`). Site fields with values in the gauge group, and unitary gauge, are old for Lie
  groups. Fradkin and Shenker (1979, p. 36) take matrices in `SU(N)`, with which "the gauge symmetry is completely
  broken", and note (p. 8) that Higgs fields blind to the centre leave a `Z_N` gauge theory; and a law that breaks the
  gauge symmetry is the unitary gauge of an invariant one with a Higgs field, which for `U(1)` "holds for a general
  action" (Kasamatsu, Ichinose and Matsui 2012, p. 3). In the continuum such a field is called a Stueckelberg field, and
  with one "any theory can be made gauge-invariant" (Arkani-Hamed, Rodina and Trnka 2016, p. 1). To tame a gauge group
  with such a field is not new either: for the Lorentz group, which is not compact, Livine (2002) attaches a point of
  `SO(3, 1)/SO(3)` to every vertex of a graph, so that the gauge symmetry left there is the compact `SO(3)`. That totals
  can diverge when the gauge group is not compact is well known, for example for flat `SL(2, ℝ)` connections (Dijkgraaf
  and Witten 2018, p. 10) and for electromagnetism with real-valued links on a periodic lattice (Bonati, Pelissetto and
  Vicari 2020, p. 7). A Higgs field can do the work of a ruler if it is a whole-number field too. In `SU(2)` only `1`
  fixes a nonzero doublet, and the nonzero doublets with entries in `ℚ(√−3)` form countably many orbits, so by the
  theorem of the leading item the total for the weak force can be finite. The value `0` has to be left out, since every
  transformation fixes it. With complex entries there are uncountably many orbits, and every such total is infinite. For
  colour, a triplet that may take the value `(1, 0, 0)` is not enough: what fixes that value is the `SU(2)` of the other
  two colours, which has infinitely many whole-number points if `2 ∈ S` (short arguments, not formalised). With a tree
  fixed and nothing divided out, as in the item on the FC-centre, no site field helps, a ruler included; there an
  ordinary Higgs field, integrated against a gauge-invariant measure, leaves only links with finitely many conjugates
  (`SMAnchor.matter_average_support`), and a weight that is summed over tables of numbers in the representations of the
  group as well sees only tables with finitely many images (`SMAnchor.table_weight_support`). That a finite total forces
  finite stabilisers holds for two loops at one site as well, without a lattice, up to the centre: for links in
  `S(U(2) × U(3))` with entries in the S-integers of `ℚ(ω)`, `S ∋ 2`, and a positive weight that is one gauge-invariant
  factor for each loop, the gauge transformations that fix the field there are finitely many up to scalar pairs
  (`SMAnchor.eisenstein_site_field_finite`). A field with a finite stabiliser carries a whole-number grid: it gives
  every site a `ℤ[ω]`-lattice in `K² ⊕ K³`, `K = ℚ(ω)`, that gauge transformations move along with it
  (`SMAnchor.exists_equivariant_lattice`). That a finite total forces finite stabilisers, up to scalars, holds for
  groups of matrices whose real points are not compact too, such as the rational points of a unitary group of indefinite
  signature, if for each factor the loops on which it does not vanish span all matrices
  (`SMAnchor.site_field_finite_of_span`). The proof compares traces (`SMAnchor.finite_mod_scalars_of_finite_traces`),
  which is Burnside's old argument (Bass 1980, Lemma 1.2) applied to conjugation; with an integral over the gauge group
  in place of the sum over gauge classes, de la Hamette and coauthors (2021, Lemma 1) state that a finite total forces a
  compact stabiliser. If the matrices are complex and preserve a nonzero form, as those of a unitary group do, the field
  then also gives every site a positive definite form that moves along with it, the counterpart of the grid at the real
  place (`SMAnchor.exists_real_ruler`). Such a form, an "internal metric tensor", is in Cahill (1978, abstract), for
  `GL(n, ℝ)`; with a field of this kind Julia and Luciani (1980, abstract) gave gauge theories of noncompact groups
  positive energies. Grids at the primes alone can leave the total infinite for such groups
  (`SMAnchor.not_summable_of_fixed_unipotent`): a matrix over `ℤ[ω]` whose inverse is also over `ℤ[ω]` moves the
  standard lattice at no prime. In one dimension the construction is that of Hartnoll and Yang (2026, §5.3): link
  variables between successive times in the group of nonzero rational quaternions modulo scalars, a site field with a
  vertex of every Bruhat–Tits tree (one orbit) and a point of the sphere (averaged over), a gauge-invariant link weight
  that falls off with the distance in the trees, and gauge fixing that leaves a finite group of order 12. Finite sums
  over lattices are familiar in number theory: in the system of Connes and Marcolli (2004, Theorem 1.26) the sum over
  the sublattices of a plane lattice, weighted by a power `−β` of the index, is `ζ(β)ζ(β − 1)`. None of this selects the
  Standard Model: the sufficiency holds for every countable group. Whether such a theory has the forces of the ordinary
  one at long distance is not addressed here.
- **What a ruler leaves is a pair of unitary blocks.** If, for a weight as in the item before, the total is finite and
  the form that the group preserves is Hermitian and invertible, there is one basis in which every gauge transformation
  that fixes a given site field is a pair of unitary blocks, one for the plus signs of the form and one for the minus
  signs (`SMAnchor.stabiliser_split`). With a finite total only finitely many such pairs are left at a site, up to
  scalars (`SMAnchor.site_field_finite_of_span`). The whole of `S(U(3) × U(2))`, the Standard Model's group, is what the
  standard positive form alone leaves in the real Lie group `SU(3, 2)` (`SMAnchor.indefinite_ruler_stabiliser`), where
  one integrates over the links and no whole numbers are needed. This is a home for the group and not a reason for it:
  the signs are put in by hand, and so is the condition that yields them, five variables and a plane on which the form
  vanishes (`SMAnchor.isotropic_plane_iff`). No prime can supply the signs: over `ℤ[ω]`, modulo every whole number, the
  form with three plus and two minus signs is the form with five plus signs in other coordinates
  (`SMAnchor.signs_invisible_mod`), so the choice of `3 + 2` rests on the real numbers alone. This is classical: at a
  prime, Hermitian forms are told apart by their dimension and discriminant, and by a theorem of Landherr a form exists
  for every choice of signs, tied to the discriminants at the primes only by one condition of parity (quoted by Kammeyer
  and Kionke 2020, p. 9). The larger group is not new either: Morel (1980) studied `SU(p, q)` with the forces
  `SU(p) × SU(q) × U(1)`, `SU(3, 2)` among them, Love (1984) proposed `SU(3, 2)` as the group of a unified theory, and
  Rajeev (2024, p. 11) finds `SU(2, 3)` "intriguing" because its maximal compact subgroup is `S(U(2) × U(3))`.
- **A ruler hides the larger group.** One way to look for the Standard Model's group is to start from a larger
  whole-number group with rulers at the sites and to read the forces off from the symmetry that is left. Laws that may
  use the ruler freely then say nothing about the larger group: every law that respects the symmetry left at a site
  comes from exactly one law of the larger group with its ruler (`SMAnchor.ruler_invisible`). In invariant theory this
  is the transfer principle, which goes back to Roberts (1861; quoted by Grosshans 2010, p. 16). It is well known in
  physics too: the general action that respects only electromagnetism is equivalent to the general one in which the
  electroweak group is nonlinearly realised (Burgess and London 1992), and for `SU(5)` and `SU(3, 2)` with the Standard
  Model's forces, Morel (1980, p. 7) notes that the effective theory keeps "no memory of the compactness" of the larger
  group. So such a construction can give the group, but a prediction beyond it needs a principle that restricts how the
  ruler enters the law, or which fields there are. Hidden does not mean unreal: the statement applies to the electroweak
  group as well, with the Higgs field in the place of the ruler, and that group is established. Terms that break its
  relations are suppressed by powers of the Higgs field over the energy at which other terms could enter the law
  (textbook), so the relations hold to a good approximation and have been measured. That way is closed to `SU(3, 2)`:
  the group is simple and not compact, so its only invariant kinetic term without a ruler has both signs (textbook), and
  terms that use the ruler must outweigh it if the energy is to be positive. The statement is about site fields that are
  all images of one another. If the site field includes a positive definite form that ranges over a continuum, a
  countable group cannot carry one of them to every other, and a law may also depend on where the ruler sits; what such
  a dependence could give is not studied here.
- **A rule without number theory gets just as far.** Among the contents made of antisymmetric powers of `SU(n)`, `n`
  arbitrary, the smallest chiral anomaly-free one has fifteen fermions and belongs to `SU(5)`: the `10 + 5̄` of Georgi
  and Glashow (1974, textbook), or its mirror image (`SMAnchor.antisymmetric_matter`). Lists of the anomaly-free
  contents of `SU(n)`, under the further condition of asymptotic freedom, are older (Eichten, Kang and Koh 1982,
  abstract), and in a list for all simple groups under that condition `SU(5)` with its fifteen fermions comes first
  (Cacciapaglia and coauthors 2026, Table I). Among the groups `S(U(p) × U(q))` in five dimensions the one with the
  fewest force carriers is `S(U(3) × U(2))` (`SMAnchor.fewest_carriers`), and under it that content is one family of the
  Standard Model with its hypercharges (`SMAnchor.wedge_content`). So "smallest matter, then fewest force carriers"
  reaches the group and one family without any arithmetic. The rule was found after the answer was known, its second
  step compares two-block groups only, and it predicts neither three families nor a mass. It is a yardstick: an
  arithmetic rule that yields only the group and one family does no better than this one. The same family appears when
  single charges are counted. Among the thirty charges of `SU(5)` shorter than a root, the cubic anomaly along the
  diagonal directions vanishes only for whole copies of `10 + 5̄`, and one charge from each opposite pair leaves that
  family or its mirror image (`SMAnchor.short_charges_balanced`, `SMAnchor.short_charges_two_halves`); with three or
  four variables nothing balances (`SMAnchor.balanced_three`, `SMAnchor.balanced_four`). This is the same textbook
  cancellation read charge by charge: it uses no arithmetic, and it counts no families. The couplings point the same
  way. A coupling of two antisymmetric tensors and a vector that every matrix of determinant one leaves alone exists
  only in five variables (`SMAnchor.coupling_two_tens_iff`); it is the coupling `10 · 10 · 5` that gives the up-type
  quarks their masses in the model of Georgi and Glashow (textbook). The same argument puts the coupling of three quarks
  without net colour in three variables (`SMAnchor.coupling_three_vectors_iff`). The argument is textbook: the scalar
  matrices of determinant one multiply the couplings by `ζ⁵` and `ζ³`, `ζ` a root of unity of order `n`. The five and
  the three come from the kinds of fields chosen, and nothing here bears on the split `3 + 2` or on the number of
  families.
- **One grid holds the forces and one family, and that is not an anchor.** The block on the force grid can be read as
  one rule: take the first number of places, from two on, for which the chessboard works; matter is one colour of the
  corners, and the forces are those left at a farthest corner. No measured number goes in, and out come
  `S(U(2) × U(3))`, with its lock of six, and one family with a right-handed neutrino. But the rule was put together
  after the answer was known. It makes two choices, the first number and the farthest corner. And it says in the
  language of shapes what the `SU(5)` of Georgi and Glashow and the spinors of `SO(10)` have said since the 1970s; the
  table with one bit for each place is in print as well (see Source). It is the yardstick of the item before in another
  form. It gives one family and not three, and no mass and no force strength. If the whole of `SU(5)` acts as a force,
  there are twelve further force carriers, and none has been seen. The number of places must be above three because the
  anomaly in four spacetime dimensions is a sum of cubes; in `2m` dimensions the power is `m + 1` (textbook), and
  `SMAnchor.chessboard_sums_vanish` covers every power below the number of places.
- **The Higgs field has a home one variable up, and the home is borrowed.** The five variables of these results hold
  the Standard Model's forces and one family of its matter, but not its Higgs field. Six variables and a hidden
  interval with a mirror at each end give the field a place among the components of the force field, with the right
  charges (`SMAnchor.higgs_home`, `SMAnchor.higgs_home_charges`, `SMAnchor.higgs_home_fields`). This is the gauge-Higgs
  unification of Hall, Nomura and Smith (2001, section 5), of Burdman and Nomura (2002), of Haba, Hosotani, Kawamura and
  Yamashita (2004) and of Lim and Maru (2007), on an interval with a parity at each end as in Kawamura (2000). Among
  pairs of mirrors that are diagonal matrices of signs, on any number of variables, the Standard Model's forces, no
  coloured scalar and at least one scalar leave only this shape: one further variable, joined to the weak block
  (`SMAnchor.higgs_home_unique`, `SMAnchor.higgs_home_six`, `SMAnchor.higgs_home_conditions`). A value of the field then
  acts on the forces as the Higgs field does. Alone it would remove no direction
  (`SMAnchor.tilt_alone_keeps_directions`); with the mirrors it removes the two charged weak forces and one of the
  diagonal directions, keeps the colour forces and leaves, of isospin and hypercharge, the electric charge
  (`SMAnchor.tilt_into_mirror`, `SMAnchor.tilt_keeps_fields`, `SMAnchor.tilt_keeps_iff`, `SMAnchor.tilt_keeps_charge`).
  None of this is derived. The sixth variable, the hidden direction, the mirrors, the rule for what survives and the
  replacement of a tilt by a turned mirror are taken from the sources, and no arithmetic enters. The uniqueness covers
  one kind of mirror in one family of groups, it was stated after the answer was known, and whether it is in the
  literature was not checked. The sources also show what the home costs. The mirrors keep a further force of `U(1)`
  type, which has to be removed by other means: in Lim and Maru's model it is anomalous and becomes heavy, and Haba,
  Hosotani, Kawamura and Yamashita assume a further Higgs field for it. With the force fields alone the tilt settles at
  a half turn (Haba, Hosotani, Kawamura and Yamashita), where the forces are those of a block of four variables
  (`SMAnchor.tilt_ends`, `SMAnchor.higgs_home_full_tilt`), so both models add further fields to hold the tilt small. In
  Lim and Maru's example the Higgs field is heavy enough only with more than twenty of them, and the energy scale of the
  hidden direction still comes out too low for the data; they call it an existence proof and not a realistic example
  (their p. 7). Hypercharge has the strength, relative to the weak force, of the five-variable picture (Lim and Maru),
  unless extra terms at the ends of the interval change it, and the comparison of this ratio with measurement is left
  open there; Haba, Hosotani, Kawamura and Yamashita assume such terms to get the measured ratio, and a conserved baryon
  number so that protons do not decay rapidly (their p. 1). Nor does the field by itself give quarks and leptons their
  different masses. A direct coupling at the ends of the interval is forbidden (Hall, Nomura and Smith, p. 23), and the
  coupling inside it is that of the force, the same for every family, which Lim and Maru call a fundamental problem
  (their p. 8). The sources get different masses from couplings that reach across the interval (Hall, Nomura and Smith,
  p. 23) or from masses of the matter fields inside it (Burdman and Nomura, p. 2), and the sizes of these are free. The
  results fix no mass, and they say nothing on the number of families.
- **The cell of a grid has a single top, and nothing here says that a grid sits on it or leaves it.** If one step of a
  grid turns while it keeps its length, the cell is largest when the step is at right angles to the others, it falls off
  as the cosine of the lean, the same on both sides, and a lean of up to 30 degrees brings no vector shorter than the
  step (`SMAnchor.hill_top_iff`, `SMAnchor.hill_cos`, `SMAnchor.hill_mirror`, `SMAnchor.hill_free_lean`,
  `SMAnchor.hill_first_touch`). Among grids with steps of one length the cube's has the largest cell
  (`SMAnchor.hill_summit`, `SMAnchor.hill_summit_cube`). The root lattices of the colour force and the weak force side
  by side are at such a top: the weak step is at right angles to the colour hexagon and the square of the cell is `6`,
  while at the overlaps `(−1, 0)`, the table of the root lattice `A₃`, it is `4` (`SMAnchor.hill_standard_model`). This
  is geometry and no more. The results do not say that a grid moves, by which rule, or whether a larger cell costs
  energy or releases it, and they do not bear on the cosmological constant. In a gauge theory the roots of two different
  forces are at right angles by construction (textbook), so a lean of one force's step towards another's has no
  established physical meaning. The statements are textbook, they were written after the answer was known, and they say
  nothing on the number of families or on any mass.
- **With a fourth step of the same length, the lowest cell that has no shorter vector is at the grid of one larger
  group, and nothing here says that a grid goes there.** Add a fourth step to the colour hexagon's pair and the weak
  step. As long as no whole-number combination is shorter than the steps, the overlaps stay in a prism over a hexagon;
  the cell is largest when the fourth step is at right angles to the others, and smallest at the twelve corners of the
  prism (`SMAnchor.hill_fourth_step_top`, `SMAnchor.hill_fourth_step_free`, `SMAnchor.hill_fourth_step_landing`). At the
  corner written in coordinates the table of overlaps is that of the root lattice `A₄` of `SU(5)`, and the part of the
  fourth step at right angles to the colour and weak steps points along the hypercharge of a colour triplet and a weak
  doublet (`SMAnchor.hill_fourth_step_hypercharge`). This is the textbook fact that `SU(5)` contains `SU(3) × SU(2) ×
  U(1)`, with the hypercharge as the direction that is left over, read off from the lattice (Ramond). A force with the
  group `SU(5)` has not been observed, and the results are no evidence for one. The twelve corners are places on the
  prism, and the six of `SMAnchor.hill_fourth_step_six` counts copies of one vector; neither is a number of families.
  The results do not say that a grid moves, by which rule, or towards a corner, and they do not bear on the strengths of
  the forces or on the cosmological constant. The statements are textbook, they were written after the answer was known,
  and they say nothing on the number of families or on any mass.
- **The charges of one family sit around one corner of the mirrors of whole-number spacetime, and nothing here says
  why.** With the one ruler of its kind that leaves no gaps, the grid of the colour, weak and hypercharge steps has the
  whole-number geometry of the points of a spacetime with three directions of space and one of time
  (`SMAnchor.spacetime_ruler_gap_free`, `SMAnchor.spacetime_frame`, `SMAnchor.spacetime_frame_ruler`). There the
  hypercharge is a corner where three mirrors meet, the mirrors through it are those of the colour and weak forces, and
  lists around it carry the fifteen charges of one family (`SMAnchor.spacetime_corners`,
  `SMAnchor.spacetime_corner_mirrors`, `SMAnchor.spacetime_cell_family`). A grid of charges and a grid of spacetime
  points are different spaces. That the two have the same whole-number geometry is a statement about two tables of whole
  numbers, and the results give it no physical meaning; they do not say that the three colours are the three directions
  of space. The ruler is the one without gaps among rulers of one kind, those that treat the three colour coordinates
  alike and the two weak coordinates alike (`SMAnchor.spacetime_ruler_forced`); that kind, the five coordinates, the
  four steps and the value `2` asked of the colour and weak steps are put in by hand. Because the ruler has no gaps,
  four charges `q₀, q₁, q₂, q₃` are carried by some list of the grid exactly when `6` divides `q₃ + 2q₀ + 4q₁ + 3q₂` (by
  hand), and the charges of every field of the Standard Model meet that condition, which says that the lock acts
  trivially (textbook). So that a family's charges are carried by lists of the grid is no result; what the statements
  add is where the fifteen lists sit, and that description was found after the charges were known. The balance of
  `SMAnchor.spacetime_cell_balanced` is the cubic balance of the four charges taken over whole kinds (by hand). That it
  forces complete families is `SMAnchor.sm_complete_families`, and `SMAnchor.short_charges_balanced` shows the same for
  the fifteen charges taken one by one; it is not a new condition. The result is one family: the three and the six in it
  count colours, corners and faces, and the six of `SMAnchor.spacetime_corner_six` counts classes of charges, the lock
  of the Standard Model's group; none is a number of families. The lattice geometry is published without any mention of
  a family's charges. The lists themselves are published together with a family: in the five coordinates of the grid
  they are, up to sign, the charges of the stable magnetic monopoles of `SU(5)` broken to the Standard Model's group,
  which Vachaspati (1995) matched with the fermions of one family and Liu and Vachaspati (1997) worked out. The family
  around the corner is that match, kind by kind, written in the coordinates of the spacetime grid (by hand), and it is
  not new. Their papers state what is open: at this level there are three more stable monopoles with no fermion to
  match, and the masses of the monopoles, their spin and statistics, their handedness and the three families are left
  open. Once a Higgs field breaks the weak force the match fails in the classical theory, where no monopole can stand
  for the neutrino; whether strong coupling or another way of breaking the weak force saves it is left open (Liu and
  Vachaspati 1997, pp. 17, 21 and 24). In string theory the same mirrors are duality symmetries of a theory in eight
  dimensions, and the same corner is what they leave fixed (Iqbal, Neitzke and Vafa; Hohm and Wang), with no relation to
  the colour and weak forces. The results give no mass, do not bear on the strengths of the forces or on the
  cosmological constant, and make no prediction that can be checked. The statements were written after the answer was
  known.
- **Among the splits into two blocks of at least two places, only `2 + 3` has a ruler of this family with no gaps, and
  nothing here says why a theory should ask for one.** `SMAnchor.split_gap_free_two_three` is a statement about the
  rulers `SMAnchor.splitRuler f` on the grids of the splits `m + n`: with both blocks of at least two places, exactly
  one of them has no gaps, up to the order of the blocks, and by `SMAnchor.split_ruler_five` and
  `SMAnchor.split_gap_free_five` it is the ruler of the spacetime grid of the last item. The reading in terms of groups
  is by hand and not formalised. The grid of the split `m + n` is the lattice of the cocharacters of the diagonal
  matrices in `S(U(m) × U(n))`; the lists of whole numbers, taken up to adding one number to every entry, are their
  characters; and the steps inside the blocks are the coroots. A ruler on the grid that treats the places of each block
  alike and gives those steps the value `2` agrees on the grid with one of the family. If it has no gaps it matches the
  cocharacters with the characters so that every coroot goes to its own root, and so it identifies the group with its
  dual group, the group whose roots are the coroots of the first. In this reading, among the groups `S(U(m) × U(n))`
  with both blocks of size at least two, only `S(U(2) × U(3))`, the Standard Model's group with its lock of six, has
  such an identification. The limits. The result is relative to the family and to two blocks. With a block of one place
  there is always such a ruler (`SMAnchor.split_gap_free_one`); these are the groups `U(n)` (textbook). The other groups
  are not shown to differ from their dual groups: if the steps of one block are given the value `−2`, the ruler with `f
  = 0` has no gaps whenever the sizes differ by one, and in the same reading it identifies `S(U(m) × U(m + 1))` with its
  dual group for every `m`, the coroots of one block going to minus their roots (by hand). With three blocks there are
  more rulers with no gaps, for instance for the sizes `k`, `2` and `3` with any `k` (by hand). That the dual group of
  the Standard Model's group is locally isomorphic to it is quoted by Liu and Vachaspati from Daniel, Lazarides and
  Shafi; what is added here is the comparison with the other splits, which is elementary and whose arithmetic is in
  print (Brenton and Hill 1988, for singular points of surfaces), and this is not a claim that the comparison is new.
  For the charges of the Standard Model's group the match is also written out in `SMAnchor.lock_of_six_own_partner`.
  Nothing here says why a physical theory should ask for a ruler with no gaps or for a group that is its own dual. The
  statement gives no number of families and no mass, it makes no prediction that can be checked, and it was written
  after the answer was known.
- **Among the directions of time with whole-number entries, the corner of the charges `6Y` spreads the grid widest, and
  nothing here says why a theory should ask for that.** `SMAnchor.spacetime_corner_widest`,
  `SMAnchor.spacetime_spacing_bound` and `SMAnchor.spacetime_spacing_unique` are statements about the table of
  whole-number spacetime points of the item before the last: for the direction of time `(1, 1, 1, 3)` no nonzero
  whole-number list has squared length below `4/3`; no whole-number direction of time does better; and one that does as
  well is the corner again, up to mirrors that keep the ruler, a positive factor and the signs of the entries. The
  mathematics is published and is not new here. For the whole-number points of a spacetime with one direction of time,
  Bavard (2007) studies the positive forms that the directions of time give the grid, finds the largest spacing in up to
  twelve dimensions, `4/3` in four, and shows that it is reached at one point up to the symmetries of the grid, which in
  four dimensions is the point `(1, 1, 1, 3)`; the lattice there is the one he calls `Λ₄` (Bavard 2014). The Lean
  statements formalise his argument for four dimensions and directions of time with whole-number entries. What is added
  by hand is only the identification: his point is the list of the charges `6Y` in the coordinates of
  `SMAnchor.spacetime_frame`, the corner of the item before the last, and the eighteen shortest lists are, in the
  reading of `SMAnchor.spacetime_cell_family`, the lists of the quark doublet and of the anti-down quark and their
  negatives. Neither paper mentions the Standard Model. The limits. A grid of charges and a grid of spacetime points are
  different spaces, and the results give the direction of time of a grid of charges no physical meaning. The squared
  lengths are not shown to be strengths of forces or masses, and the results say nothing about either. Eighteen counts
  lists of charges, not families. The answer also depends on which lists are counted. If only the lists of value `0` are
  counted, the widest direction of time is `(0, 0, 0, 1)` and not the corner (`SMAnchor.spacetime_light_bound`,
  `SMAnchor.spacetime_light_unique`), and the twelve lists of value `2` at right angles to it are the roots of `SU(4)`,
  not those of the colour and weak forces (textbook). Nothing here says why a physical theory should ask for the widest
  spacing, or which lists it should count; the statement gives no number of families and no mass, it makes no prediction
  that can be checked, and it was written after the answer was known.
- **The force strengths speak against the simplest unified reading, and nothing here repairs that.** The statements on
  the force strengths take the straight lines, their slopes and the measured values from the literature; what is proved
  is the arithmetic. That the strengths miss one another with the known particles alone is well known, and the review
  quoted below says so. With the next order included, a computation for one to five of the further fields at four masses
  gives the same answer. If the same charges enter as force carriers, the change of the slopes has the opposite sign and
  `SMAnchor.extra_slopes_no_meeting` does not apply; a computation then finds no meeting below the Planck mass. Other
  further particles can make the strengths meet: with the superpartners of the minimal supersymmetric model they do at
  leading order (the same review), and nothing here speaks for or against that model. The statements give no value for
  any strength.
- **The Higgs field as a step of time is the textbook mechanism in the coordinates of the grid.** That a force carrier
  stays without mass exactly when its list is at right angles to the list of the field that gives mass, that a mass term
  joins two lists that add up to that list or to its reverse, and that electric charge is half the weak charge plus `Y`,
  are the Higgs mechanism of the Standard Model (textbook). `SMAnchor.spacetime_tick_mirrors`,
  `SMAnchor.spacetime_tick_pairs`, `SMAnchor.spacetime_tick_masses` and `SMAnchor.spacetime_tick_charge` write it in the
  coordinates of the spacetime grid, where the list of the field is one step of time. The fourth entry is called time
  because the ruler counts it with a minus sign; no link between this grid and time itself is established. Every mass
  term carries exactly one tick, so the statements do not tell one mass from another, and they say nothing about three
  families. The comparison of the corners is of the same kind. Read with the textbook dictionary between mirror lists
  and groups of forces, the corner `(0, 0, 0, 1)` carries a group with `24` force carriers and the corner `(1, 1, 0, 2)`
  one with `16`, the corner's own list being counted as a mirror list in both, and in both every kind of matter is its
  own mirror image; the corner `(1, 1, 1, 3)` carries the `12` force carriers of the Standard Model and is the only one
  of the three where matter can differ from its mirror image (by hand). That there are no further corners of negative
  value rests on the published theorem on the mirrors of this grid (Wall 1964, quoted by Lee) and is not formalised.
  Nothing says why a physical theory should ask for this grid, for a corner of it or for matter that differs from its
  mirror image, and the statements were written after the answer was known.
- **A direction of time can replace the condition on the sizes; the family of rulers is still put in.**
  `SMAnchor.split_gap_free_spacetime` needs no condition on the sizes of the two blocks: a ruler of the family
  `SMAnchor.splitRuler f` with no gaps, with values of both signs and with an odd value, exists only for `2 + 3`. For
  five places this tells `3 + 2` from `4 + 1`, whose ruler with no gaps has no direction of time, and a single block of
  five places has no ruler with no gaps (by hand). The limits. If the steps inside the two blocks may have any
  whole-number values, `SMAnchor.block_gap_free_iff` describes the rulers with no gaps: besides those of the family and
  their negatives they are, for consecutive sizes `k` and `k + 1`, a ruler with `k` directions of each kind, all of
  whose values are even, and its negative (by hand; checked by machine for sizes up to `12`), so the answer for odd
  rulers stays the same. With three blocks there are further odd rulers with no gaps and one direction of time (found by
  machine). Nothing says why a physical theory should ask for these properties, and the statements were written after
  the answer was known.
- **A ruler with no gaps for an axion is an assumption that a measurement could refute, and that none could confirm.**
  The rule for the couplings of an axion is published, and `SMAnchor.axion_rule_iff` restates it. That the ruler has no
  gaps is a further assumption, and no reason for it is given here. A reading, by hand: when the axion field goes once
  around, a magnetic charge picks up an electric charge (the Witten effect, textbook), and no gaps means that each
  allowed electric charge arises from exactly one magnetic charge. This can be said of the ruler after the weak force
  breaks. Before it breaks the ruler depends on how the phases of the quarks and leptons are chosen
  (`SMAnchor.axion_phase_ruler`), so a statement about that ruler, such as the one on three colours, says only that the
  couplings can be written without gaps. This freedom is there as long as nothing but the weak force itself breaks
  baryon number; a term that lets protons decay would end it (by hand). If an axion exists and its ruler has no gaps
  after the weak force breaks, then `|K₃| = 1` and `E/N = 2/3`. An axion with another value of `E/N` would refute the
  assumption; `E/N` has to be worked out from the coupling to light and the mass, for a single axion whose mass comes
  from the strong force. An axion with `E/N = 2/3` would not confirm it. The coupling and the mass give `E/N` and the
  energy scale of the axion divided by `|K₃|`, and not the number of walls `|K₃|` (Reece 2023, eqs. (5) and (6)). With
  one wall the value `2/3` says the same as no gaps after the weak force breaks (`SMAnchor.axion_gap_free_below`,
  `SMAnchor.axion_light_number`); with more walls there are gaps. Nor would it single out the ruler of whole-number
  spacetime points, because the simplest model with one heavy quark of the down quark's charge has the same numbers (by
  hand). Seeing no axion decides nothing. The result on three colours is relative. Two blocks of places are put in, and
  so is a Higgs field whose value sits at one list of charges: a field that takes two places at once allows every size
  `m ≥ 2` of the first block, since `(1, −1, 0)` has no gaps on `m + (m + 1)` and on `m + (m − 1)` places by
  `SMAnchor.block_gap_free_iff`. The charges of the field are not put in: `SMAnchor.block_gap_free_any_charge` holds for
  every list. That the lists at right angles to a given one, itself no multiple of another, keep a ruler with no gaps
  exactly when its value is `1` or `−1` is a standard fact about such grids (textbook); what is added is the comparison
  of the splits, which is elementary, and nothing here is claimed to be new. The statements fix no mass, neither the
  axion's nor that of any known particle; three is the number of colours and not a number of families; and they were
  written after the answer was known.
- **A twisted form of the colour group asks for quark fields in threes, but nothing that can be measured asks for
  them.** The colour group can be written over an imaginary quadratic field `E` with the help of a division algebra of
  dimension nine, and over the real numbers this cannot be told apart from the usual version (textbook). A quark field
  with components in `E`, fractions allowed, then exists only in multiples of three copies
  (`SMAnchor.twisted_copies_dvd`). If the only other matter that tells left from right is one kind of lepton doublet and
  one kind of charged singlet, the anomalies carry the factor over to the leptons (`SMAnchor.copies_equal`), and
  complete families come in multiples of three. With `n` colours the same argument gives multiples of `n`, so the three
  is that of the colours, and a multiple of three is not yet three. Nor does an observation ask for it. States without
  net colour contain a multiple of three quarks, antiquarks counted negatively, and one copy is enough for them
  (`SMAnchor.twisted_descent_iff` with `3 ∣ k`); and for a single family the traces of loops and the determinants that
  come from summing over the quark field lie in `E` already (`SMAnchor.twisted_weights_fixed`). The multiple of three
  rests on a demand on the quark field, not on anything observable. Nor does twisted colour fit into a group in five
  variables over `E`, such as the one of the later items: a division algebra of dimension nine does not act on a space
  of dimension five (`SMAnchor.twisted_dim_dvd`). That a twist puts matter into multiples is not new. Quark and lepton
  fields with values in the quaternions need an even number of generations (Lim 1997, p. 2), and in a string model nine
  shifts, `ℤ₃ × ℤ₃`, that commute only up to cube roots of unity act on a space of dimension three that counts families
  (Liu, Nilles, Ramos-Sánchez and Ruiz-Luna 2026, pp. 17 and 28).
- **Matter fields made of fractions ask for more of spacetime, but again nothing that can be measured asks for it.**
  Give spacetime the form `a x² + b y² + c z² − d t²` with positive rational coefficients. Its spinors need the number
  field `ℚ(√(−a b c d))`, while over the real numbers all these forms agree (textbook). First, let the matter fields
  have rational components, and let the charges of a particle need an imaginary quadratic field, as the colours of a
  quark do when `SU(3)` is written over `ℚ(√−3)`. If this field is not that of the spinors, the particle occurs as often
  left-handed as right-handed (`SMAnchor.no_chirality_over_two_fields`). So such quarks do not go with the usual form
  `x² + y² + z² − t²`, whose field is `ℚ(i)`, if left and right are to differ; they can go with `x² + y² + z² − 3 t²`.
  Second, if no light ray passes through a point with rational coordinates, the left-handed copies of a particle come in
  twos, and so do the right-handed ones (`SMAnchor.light_ray_of_odd_copies`); an odd number of families, such as three,
  then needs such a light ray. The forms `x² + y² + z² − 3 t²` and `x² + y² + 7 z² − 21 t²` belong to the same number
  field; the first has such rays and the second has none (`SMAnchor.light_cone_pair`). Both conditions rest on a demand
  on the components of the matter fields. They disappear when the components may lie in a large enough number field; and
  in the second case the determinants and traces of a single copy lie in the smaller field all the same
  (`SMAnchor.twisted_weights_fixed`). So the conditions say which models with whole numbers are consistent, and explain
  neither the difference between left and right nor the number of families.
- **`3 + 2` is the split that leaves light, but "there is light" is then an input.** Take one family in five directions,
  the even antisymmetric powers of `ℂ⁵`, and a group `S(U(p) × U(q))` with `p + q = 5`. When the force on the larger
  block becomes strong, its particles are expected to pair up, and a second force keeps a massless carrier only if all
  pairs can be neutral under it (the usual picture of chiral symmetry breaking, textbook, not formalised). A circle with
  this property exists only for `3 + 2` (`SMAnchor.lightBeside_five`), where it is the electric charge
  (`SMAnchor.light_is_unique`). For `4 + 1` the only circle beside the strong force tells left from right, and for
  `5 + 0` there is none. The reason is one short formula: the family minus its dual has the trace `det(1 − g)`, so a
  transformation treats left and right alike exactly when it leaves a direction alone (`SMAnchor.family_chirality`), and
  a strong force on `p` directions leaves room for that, with something still acting on the rest, only if two directions
  are left over. The formula also says why five is the first number of directions with a family of this kind: left and
  right differ only for odd `n`, and the anomalies of four dimensions, which are of third order, are absent only for
  `n > 3`. The formula is the textbook one for the two half-spinor representations. That quark pairs alone would break
  the electroweak group down to electromagnetism is known, and so is the remark that a force of long range need not be
  left over in general (Quigg and Shrock 2009, pp. 4 and 15); for the Standard Model with three families and massless
  neutrinos, de Sousa Pires (1999, §I) ties the pattern of the charges, given the fermion masses and the anomaly
  conditions, to an electromagnetism that is even in left and right; with Dirac neutrinos it is even in any case, which
  does not fix the charges (pp. 6 and 15). The selection of `3 + 2` was found after the answer was known. It takes
  "there is light" from observation, contains no number theory, compares only splits of five directions, and assumes
  that the pairs form: in the `4 + 1` world one massless bound state of charge `2 − 3 − 3 = −4` would balance the
  anomalies as well (`6·2³ + 4·(−3)³ + 4·(−1)³ = (−4)³` and `6·2 + 4·(−3) + 4·(−1) = −4`), and light would survive there
  too. So this is a description of what is special about `3 + 2`, not an anchor.
- **`3 + 2` from light, heavy matter and one Higgs field, which are all inputs.** The last item compares the splits of
  five directions. Now let there be five directions or more, and call them places. The strong force, `SU(p)`, acts on
  `p` places and a second one, `SU(q)`, on the other `q`. Light would give every place a charge, the same one on all
  `p`, and these charges add up to zero. For every size of set there is a whole number of kinds of matter, left minus
  right, with one state for each set of that size, and the net number of families, counted on five of the places, is not
  zero. Put in three facts about our world: there is light; everything coloured or charged can be heavy, that is, has a
  partner of the opposite charges; and one Higgs field, a vector of the second force, leaves only light beside the
  strong force. This is possible exactly when the cubic anomaly cancels, `p = 3` and `q = 2`
  (`SMAnchor.three_plus_two_iff`). The Higgs field gives `q = 2`, whatever the matter (`SMAnchor.lightAlone_iff`). Light
  with heavy matter then gives `p = 3`, and light is the electric charge: `a` on the three coloured places, `−3a` on one
  other place and `0` on the rest (`SMAnchor.mirrorPairs_iff`). Without the Higgs field two colours pass as well
  (`SMAnchor.two_colours_too`). The limits. The three facts are taken from observation, and that the Higgs field itself
  gives the masses is not asked. The assumptions are: matter in complete antisymmetric tensors of all places, which does
  not tell the two blocks apart; two forces on separate places; a Higgs field whose `q` parts carry the charges of the
  `q` places; charges that add up to zero; and a net number of families that is not zero. The last one needs at least
  five places, so that `q = 2` leaves at least three for the strong force: what the demands exclude is more than three
  colours. The number of families stays open, and the statement was found after the answer was known. For pairs and
  single places, with an independent number of each kind and at least three colours, Gato-Rivera and Schellekens (2014,
  sections 4.2.4–4.2.6) reach the same split from demands of this kind, the last of them that their one Higgs field give
  a mass to every charged lepton. Tosa and Okubo (1981, abstract) reach three colours from grand unification with other
  demands. So this too describes our world and is not an anchor.
- **Two known rules that count families, and what they put in.** Georgi (1979) asks that every kind of matter occur at
  most once. On sets of places, and without a cubic anomaly, this allows at most one net family for five to ten places,
  and three when eleven places carry more than one (`SMAnchor.once_each_gives_three`), as in his model
  (`SMAnchor.once_each_eleven`); Frampton (1980, preprint p. 6) notes, after Georgi, that the rule gives a unique model
  with two to eight families, and that it has three. The rule is a matter of taste, and "more than one family" is asked
  for. Dobrescu and Poppitz (2001) let the forces and the matter extend into two hidden directions, where the anomalies
  are of fourth order. For five places in two blocks and families that are exactly alike, the printed conditions can be
  met exactly for `3 + 2` and a multiple of three families (`SMAnchor.hidden_directions_iff`). But nobody has seen
  hidden directions, and six families pass as well; the authors set six aside because the forces would then soon become
  too strong (p. 4). Families that are not alike need neither the multiple of three nor the split: two that differ in
  the handedness of their leptons pass for `3 + 2` (`SMAnchor.hidden_two_unlike`; p. 5 of their paper), and three pass
  for the whole of `SU(5)` (Borghini, Gouverneur and Tytgat 2002, eqs. (3.6) and (3.7)). Both rules are put in by hand,
  so neither is an anchor.
- **A family is a shortest list of fractions, which is not a reason for it.** In a representation of `G_SM` the number
  of states with hypercharge `p/q` in lowest terms is a multiple of `q` (textbook: by the lock, an even `q` needs a weak
  representation of even dimension, and a `q` divisible by `3` a colour representation whose dimension is divisible by
  `3`). If charges come in such packets and none exceeds `1`, one Standard Model family is one of the two shortest
  lists, other than the empty one, for which the charges and their cubes sum to zero (`SMAnchor.fraction_packets`). That
  the list be shortest and that no charge exceed `1` are assumptions, the second list is not excluded, and the statement
  was found with the family in view.
- **The smallest pieces with a slope that carry balanced matter with colour also give copies of one family, and no prime
  takes part in it.** Such pieces occur at every prime `p`. Over an algebraically closed field of characteristic `p` a
  `p`-divisible group is, up to isogeny, a sum of pieces, one kind for each fraction from `0` to `1` in lowest terms
  (Dieudonné and Manin); over the integers of a complete algebraically closed extension of `ℚ_p` the `p`-divisible
  groups correspond to the shtukas with one leg of a certain kind (Fargues; see Scholze and Weinstein 2020, Lecture 12);
  and the maps from one piece to another of larger slope form an object of the same kind whose slope is the difference
  of the two slopes (Chai and Oort; Caraiani and Scholze 2015, p. 49). But the list of pieces is the same for every
  prime, and the proof (`SMAnchor.smallest_pieces`) uses pairs of whole numbers only. Between two different slopes these
  maps run one way, and arrows of one hand that all run towards larger slopes never balance
  (`SMAnchor.upward_arrows_never_balance`), so the geometry does not supply the handedness. Put in are that matter
  consists of arrows only, that some of it has colour, that the ranks add up to as little as possible, that no two
  pieces share a slope, that each piece of rank two or more has a force of its own, and that an arrow may have either
  hand; the balances then fix the hands, up to exchanging all of them. The number of copies stays free, and the
  statement was found with the family in view. It describes one family, and it fixes no number of families, no strength
  and no mass.
- **The smallest pieces with an arrow that balance in full and close up exactly carry three copies of one family or of
  its mirror image, and this does not derive the three families of our world.** Four is the least number of pieces that
  can close up exactly with an arrow between them, and with four every kind of matter comes in threes, whatever the
  forces are (`SMAnchor.fewest_pieces_close`). So nobody has to put the four or the three in. The demand can also be put
  without counting pieces: close up exactly, and leave exactly one kind of light (`SMAnchor.one_light_threefold`). But
  that pieces close up is an extra demand. Both wordings were chosen here after the three had been seen, nothing says
  that nature meets them, and the answer depends on the wording and on the pieces. Branes on a del Pezzo surface meet a
  weaker condition, where a single shear may be left over; two copies of a family with a right-handed neutrino meet that
  one (`SMAnchor.neutrino_family_closes_with_two`), and they leave a second kind of light. Six pieces can close up
  exactly with a single copy and further arrows in mirror pairs (`SMAnchor.six_pieces_one_copy`), and eight can carry
  any number of families (`SMAnchor.any_number_of_families_on_eight_pieces`). In string models there can be further
  forces of the kind of light that are heavy, and that hypercharge should be the only light one is a known demand there
  (Buican, Malyshev, Morrison, Verlinde and Wijnholt 2007, who also count, at a del Pezzo point, two forces that fail
  the balances and one that acts on nothing). Nothing here fixes the strength of a force or a mass, and each copy brings
  a pair of Higgs-like doublets of its own, while one Higgs boson has been seen.
- **The mathematics of closing up is known, and so is the step that gives the three.** An elliptic surface over the
  projective line that has singular fibres, all of them multiplicative, has at least four, and Beauville (1982) listed
  the rational ones with exactly four (Schütt and Shioda 2009, sections 9.4, 9.5 and 10, who credit the study of at most
  three singular fibres to Schmickler-Hirzebruch, 1985). In string theory the shears are those that seven-branes cause
  when one goes round them; a charge that is `g` times a coprime one shears like `g²` single seven-branes of that one.
  Fukae, Yamada and Yang (1999) give an arrangement of twelve seven-branes that closes up exactly for each of the 74
  cases of Oguiso and Shioda (1991). In other coordinates, up to signs and the starting point, the one of
  `SMAnchor.family_closes_with_three`, a stack of nine and three single ones, is their number 63, and the one of
  `SMAnchor.family_shears_close`, four stacks of three, is their number 68; its four directions are the cusps of the
  modular curve `X(3)`. The surface of number 63 also belongs to the point `ℂ³/ℤ₃` described below, where its three
  single seven-branes give the three kinds of brane (Closset and Magureanu 2022, Table 7 and p. 97). So its three is the
  three of that point. The step that gives the three is in print as well: Feng, Hanany, He and Iqbal (2002) count arrows
  by the pairing of two charges and ask for trace two, get `x² + y² + z² + x y z = 0` for three kinds of brane, and
  conclude modulo three that every number of arrows is a multiple of three (eqs. (4.2) to (4.4) and section 6.2). If
  four pieces close up exactly, any three neighbours meet this equation. For four kinds of brane on a surface the
  equation of trace two is in the same paper (eq. (4.5)) and in Herzog (2003), and de Thanhoffer de Volcsey and Van den
  Bergh (2016) classify the solutions; there the numbers of arrows need not be multiples of three. The table of arrows
  with three copies is in Anastasopoulos, Dijkstra, Kiritsis and Schellekens (2006), who put the three in. The rule "on
  exactly one piece, or on all" for the ranks of four pieces is that of the tetracode, the code of four places over
  three elements that belongs to the elliptic surface with four breaks of strength three (Mizoguchi and Oikawa 2026, pp.
  4 and 9): each of its words but the zero word has exactly one zero (Marrani and Corradetti 2026, p. 4). No source was
  found that says it for numbers of branes. That no number of arrows is a multiple of nine means that no number in a
  solution of `x² + y² + z² = 3 x y z` in positive whole numbers is a multiple of three; Zhang (2006, p. 2, after
  Frobenius, 1913) shows more, that every odd prime factor of such a number leaves the remainder one when it is divided
  by four.
- **If the four pieces of a family without a right-handed neutrino, in alike copies, are all the breaks of one equation,
  there are three copies, and if infinity may be a break as well, there is one copy or there are three.** An equation is
  here an elliptic curve whose coefficients are polynomials in one variable `t`, the pieces stand for the values of `t`
  where it pinches, and matter runs between them. Going round all the breaks of an equation brings every point back. So
  if there are no others, the pieces close up, and only three copies do (`SMAnchor.family_closes_in_any_order`,
  `SMAnchor.family_closes_with_three`). If infinity may be a break too, what can sit there is in Kodaira's list, and
  this leaves one copy and three (`SMAnchor.family_fits_iff`). Both facts about equations are known and not formalised.
  No order of the pieces allows another number. From three copies on nothing more than one shear can be left for
  infinity (`SMAnchor.alike_copies_close`), and the number of copies divides the sum of the squares of the numbers of
  arrows in one copy (`SMAnchor.copies_divide_squares`), which is `1 + 1 + 4 + 1 + 1 + 1 = 9`. This is no derivation of
  three families. The demand to close up has moved, not gone: that the pieces are the breaks of an equation, that
  nothing else breaks outside infinity and that all copies are alike, the Higgs-like doublets included, are choices,
  made after the three had been seen. A family with a right-handed neutrino comes once or twice, not three times. And no
  strength of a force and no mass follows.
- **If pieces sit on all the breaks of one equation and everything between them comes in three or more alike copies,
  there are exactly three on the smallest kind of equation, and never more than five.** Let pieces sit at all the values
  of `t` where an elliptic curve with polynomial coefficients breaks, except perhaps at infinity, and let all matter
  between them come in `N ≥ 3` alike copies. In the order in which a path round all the breaks meets them the pieces
  close up, with at most one shear left over (by Kodaira's list and `SMAnchor.alike_copies_close`), and a break at
  infinity undoes this shear, so every break is a pinch. In the grid of the charges every break then counts at least
  `N`, the one at infinity included (`SMAnchor.alike_copies_own_grid`, `SMAnchor.alike_copies_left_over`). The strengths
  of all breaks of an equation of the smallest kind add up to twelve (known; formalised in `SMAnchor.breaks_count` if
  infinity is not one of them), in this grid too (`SMAnchor.strengths_in_every_grid`), and there are at least four
  breaks. So `4N ≤ 12`: there are exactly three copies and exactly four breaks, each with one piece, except that one at
  infinity may be empty (`SMAnchor.alike_copies_limit`; for equations without a break at infinity also
  `SMAnchor.alike_breaks_at_most_five` and `SMAnchor.three_or_more_is_three`). Larger equations have room for four and
  for five alike copies (known, not formalised; equations with all breaks that strong exist by
  `SMAnchor.equal_breaks_iff`, and lists of pieces by `SMAnchor.alike_copies_iff`), and none has room for six
  (`SMAnchor.alike_copies_limit`). In other words the limit is in print: on the smallest kind of equation all points of
  order `N` can come back to themselves only for `N ≤ 3` (Hajouji and Oehlmann 2019, p. 12); there no families are
  meant. The limit does not depend on which matter it is. Whether three copies fit does: the five pieces of a family
  with a right-handed neutrino have room for two copies at most (`SMAnchor.family_fits_iff`). The choices are those of
  the item before, and that the equation is of the smallest kind is one more.
- **The demand to close up can also be put to the three pieces of the triangle alone, and told in other words, and these
  are not several reasons.** Put to the pieces between which the left-handed quark doublets, the Higgs-like doublets and
  the right-handed up-type quarks run, it leaves three alike copies (`SMAnchor.up_quark_triangle`). The same answer
  comes from the demand that the three shears satisfy no relation and generate a group of finite index
  (`SMAnchor.finite_index_free_iff`, for one or two Higgs-like doublets in each copy), and from the demand that the
  three pieces and one more pinch are all the breaks of an equation, which are as few pinches as there can be
  (`SMAnchor.breaks_count`, `SMAnchor.triangle_and_one_more_shear`). Measured in the grid of their own charges, the four
  pieces of a family then have equal strengths, and `4u = 12` (`SMAnchor.four_equal_breaks_iff`). But going round all
  the breaks of an equation brings every point back, which is known, and that is the demand to close up. The answer also
  depends on the pieces that are asked. Right-handed up-type quarks shared equally by two like pieces give four copies
  (`SMAnchor.triangle_two_equal_pieces`), and shared by two different pieces they allow every number from three on
  (`SMAnchor.triangle_unequal_pieces`). All this was found after the three had been seen.
- **If only the up-type quarks come in alike copies, there are upper limits of three as well, and limits like them are
  in print.** If the three pieces of the triangle are the only breaks outside infinity, there are at most three copies,
  whatever the equation, the number of Higgs-like doublets and the order (`SMAnchor.triangle_fits_iff`), and if each of
  the three is a single plain break, there is one copy or there are three (`SMAnchor.plain_breaks_one_or_three`). If
  anything else may break as well, the limit needs more conditions. If every break is a pinch, if the strengths of all
  breaks add up to twelve and if each copy has one, two or three Higgs-like doublets of its own, there is room for at
  most three copies, in however many places the equation breaks (`SMAnchor.twelve_at_most_three`). The copies have to be
  alike (`SMAnchor.shared_quarks_six_copies`), with other numbers of doublets four copies can close up with strengths
  that add up to twelve (`SMAnchor.four_copies_other_doublets`), the three pieces have to be met in the order of their
  arrows (`SMAnchor.against_the_arrows_five_copies`), and an equation of twice the size has room for five
  (`SMAnchor.two_turns_five_copies`, with a theorem of Moishezon and Livné that is not formalised). The toric singular
  points described below have at most three families (Krippendorf, Dolan, Maharana and Quevedo 2010, with one
  exception). For theories in two dimensions with three vacua Cecotti and Vafa (1992) ask that charges at high energies
  are real numbers. They solve this for any three whole numbers of solitons (pp. 54 and 55), and for a signed number `s`
  of solitons between any two of the vacua they find `−1 ≤ s ≤ 3` (pp. 56 and 57); there no families are meant. For
  branes at a singular point string theory draws a picture with the breaks of the mirror curve for the pieces, but it
  differs from the one here: for `ℂ³/ℤ₃` the break of strength nine sits at infinity, and a break of strength `k` stands
  for `k` particles of one charge, not for one piece with a multiple charge (Closset and Magureanu 2022, pp. 22 and 92).
- **The mathematics of the triangle and of the breaks is known as well.** The equation `x² + y² + z² = x y z`, there for
  the numbers of solitons between three vacua, with `(3, 3, 3)` as its only fundamental solution, is in Cecotti and Vafa
  (1992, p. 54). That a compact model with points of the kind `ℂ³/ℤ₃` has three families without being asked for them
  was noticed by Ibáñez (1998, p. 3). That three shears of positive strengths `α`, `β`, `γ` along three directions like
  those of the triangle generate a free group if `1/α + 1/β + 1/γ ≤ 1`, with a quotient of finite area exactly for
  equality, is in Scharlemann (1979, Theorem 2.2 and Proposition 3.3), and the three shears of strength three are listed
  as free generators by Frasch (1933, p. 245). That there are at least `2n + 2` breaks follows from the remark after
  Theorem 5.2 in Schütt and Shioda (2009, p. 22), and the curve with four breaks of strength three is a form of the
  Hesse pencil `x³ + y³ + z³ = 3k x y z` (the same paper, pp. 43 and 44). Both curves used here, with the strengths `9`,
  `1`, `1`, `1` and `3`, `3`, `3`, `3`, are in Closset and Magureanu (2023, eqs. (5.2) and (5.9)), who pass from the
  first to the second for the point `ℂ³/ℤ₃` (their theory `E₀`) as one passes here to the grid of the charges. The
  equation with twelve breaks of strength five comes from Klein's identity `H³ + T² = 1728 f⁵` between the forms of the
  icosahedron (Nash 2013, eq. (2.7)). That going round all the breaks brings every point back is used, for instance, by
  Braun, Ovrut, Pantev and Reinbacher (2004, p. 21). Branes that belong to the breaks of such a curve, with spectra
  close to that of the Standard Model and three families among the examples, are in Uranga (2002), who notes that the
  round trip of these examples, which leaves one single shear, is not necessary for consistency (p. 6).
- **The limits for alike copies do not need an equation, only pieces that close up.** Going once round pieces that close
  up exactly turns all directions full circle equally often, and the strengths add up to twelve times the number of full
  turns (`SMAnchor.strengths_count_turns`). That is known (Auroux 2013, section 2.2). The proof here uses only tables of
  whole numbers and signs, so the limits hold for every list of pieces that closes up, whether or not it comes from an
  equation. If the strengths add up to twelve, there is room for at most three alike copies of the up-type quarks, under
  the conditions named two items before (`SMAnchor.twelve_at_most_three`), and for at most three alike copies of
  everything, whatever the matter is (`SMAnchor.alike_copies_limit`). Four alike copies of everything need two full
  turns, and five need five (`SMAnchor.alike_copies_least_strength`). The twenty-four seven-branes of F-theory on a
  closed sphere (Vafa 1996, pp. 3 and 4) make two full turns. So the number of full turns is a choice as well, and so
  are closing up and alike copies. Nothing says that nature makes them, and they were made after the three had been
  seen.
- **Let pieces sit on all the breaks of the smallest kind of equation, with matter between them that comes in three or
  more alike copies and balances in number. Then there are four breaks, and the number of branes is a multiple of three
  on exactly one of them, or on all four** (`SMAnchor.four_ranks_threefold`). By the items before, the copies are then
  exactly three and each break has one piece, except that the one at infinity may be empty. It then counts as a piece
  with zero branes, a multiple of three (`SMAnchor.one_more_piece_closes`), so the other three have a multiple of three
  branes each or none of them has (`SMAnchor.three_ranks_threefold`). For the point `ℂ³/ℤ₃` this follows from the
  equation for the ranks in Feng, Hanany, He and Iqbal (2002, eq. (6.4)). If no break is empty, at least one stack has
  three branes or a higher multiple of three, and if besides two stacks have more than one brane, the smallest list is
  `3, 2, 1, 1`, that of one family without a right-handed neutrino (`SMAnchor.smallest_on_every_piece`). This derives
  neither three colours nor three families, nor one from the other: the alike copies, the balance, that no break is
  empty and that two stacks have more than one brane are choices, made after the answer was known. Without the last one
  `3, 1, 1, 1` is smaller, and even with it `3, 2, 1, 1` occurs with other matter as well
  (`SMAnchor.other_ranks_on_every_piece`).
- **Among four pieces with an arrow that close up exactly and balance in number, the smallest list that can leave light
  beside a strong force of three or more colours, all of whose matter can be heavy, carries three copies of one family
  or of its mirror image.** These two facts about our world, light and such a force, take the place of the last two
  demands of the item before, that no break is empty and that two stacks have more than one brane. Where the scalar
  partner of an arrow takes a value everywhere, as the Higgs field does, a brane of one piece and a brane of another
  bind and act as one brane whose charge is the sum of the two (Verlinde and Wijnholt 2007, pp. 24 and 25, for branes at
  one point; Cremades, Ibáñez and Marchesano 2002, pp. 3, 48 and 49, for the Higgs field). Ask that the branes can bind
  in such a way that two things are left. One is a stack of at least three like branes from which as many arrows run to
  every other stack as back. The other is light: a charge that is not the same for all stacks and has no anomaly with
  any force of the pieces, the broken ones included. Then three copies of one family, or of its mirror image, are the
  smallest list, whether one counts branes (seven), carriers of force (`15`) or matter fields (`57`), even if pieces may
  be empty (`SMAnchor.smallest_with_light_and_force`). If no piece is empty and like branes stay together unless they
  bind, two like branes are enough to ask for, and then the three colours are not put in
  (`SMAnchor.two_like_branes_are_enough`). Only one way to bind leaves light and three colours: each brane of the piece
  of rank two binds with one of the two single ones. Then no chiral matter is left, and light charges the up-type
  quarks, the down-type quarks and the electron in the ratio `2 : −1 : −3` (`SMAnchor.families_leave_light`).
- **If there is an arrow and no piece is empty, the closing and the balance alone leave three kinds of list below ten
  branes; the two facts choose one of them, and its three copies come from the closing.** The three kinds are those of
  `SMAnchor.lists_below_ten_branes`. Drop the closing instead, but let no piece be empty, let arrows run between any two
  and let like branes stay together unless they bind. For at most seven branes the two facts then still give the ranks
  `3, 2, 1, 1` and equally many copies of the three kinds of quark field, but any number of them, and the quarks have
  the charges `2/3` and `−1/3` only if there are as many copies of the lepton fields
  (`SMAnchor.light_and_force_without_closing`, `SMAnchor.any_number_of_families_leaves_light`). The closing gives the
  three: if the numbers of arrows between one piece and two others are equal, they are three
  (`SMAnchor.equal_copies_are_three`). By matter fields the two facts are not needed at all. Among four occupied pieces
  that close up exactly, have an arrow and balance in number, three copies of one family, or of its mirror image, have
  the fewest, `57`, and every other list has at least `60` (`SMAnchor.fewest_matter_fields`).
- **None of this derives three colours or three families.** The list was known, and the demands were put together with
  it in view. Put in are the two facts, that there are four pieces, the fewest with an arrow that can close up exactly,
  that they do close up exactly, which nothing says of nature, that they balance, that the list is the smallest, and
  either at least three colours or that no piece is empty and like branes stay together. Counted by branes the four need
  not be put in: with three or more colours, occupied pieces with charges other than zero carry this list or have more
  than seven branes, however many pieces there are (`SMAnchor.fewest_branes_with_light_and_force`). But six pieces can
  leave light beside a strong force with fewer carriers of force and fewer matter fields
  (`SMAnchor.six_pieces_with_light_and_force`), and four can with six branes if one more shear may be left over
  (`SMAnchor.open_list_with_light_and_force`). With only one of the two facts the ranks `3, 1, 1, 1` have fewer branes
  and fewer carriers of force, and carriers and matter fields together are `72` for both lists
  (`SMAnchor.one_fact_alone`). The branes here have no images under an orientifold, a reflection of the hidden space
  (with them the answer can change, see below), and cannot move along hidden directions, and matter is counted as the
  difference between left-handed and right-handed fields. The list has no right-handed neutrino. A family that has one
  as a field of its own, as in `SMAnchor.family_fits_iff`, takes five pieces, and five never close up exactly
  (`SMAnchor.five_pieces_never_close`). The list brings three pairs of Higgs-like doublets, and three carriers of force
  beside the twelve of the Standard Model. No strength of a force and no mass follows.
- **The parts of this are in print, and no source was found for the whole.** The table of arrows is in Anastasopoulos,
  Dijkstra, Kiritsis and Schellekens (2006, p. 17), with three families put in; they call it the minimal realization of
  the Standard Model in terms of oriented strings (p. 18). A review of 2022 prints it again and knows string
  realisations of it, but no complete one (Marchesano, Schellekens and Weigand, p. 16). Heckman, Vafa, Verlinde and
  Wijnholt (2008, p. 10) argue that the matter of the Standard Model needs more than three stacks if there are no images
  under an orientifold; with them three stacks are enough (Berenstein and Pinansky 2007, p. 2). To ask for light and for
  a world without massless charged particles is the idea of Gato-Rivera and Schellekens (2014), who get the matter of
  one family from it for two stacks, leave the number of families open, and expect an endless series with other numbers
  of colours if there are more stacks (p. 56). That the Higgs field binds branes is in Cremades, Ibáñez and Marchesano
  (2002), and Schellekens (2018, p. 4) suggests the same for Higgs fields between stacks of any size. Ibáñez, Marchesano
  and Rabadán (2001, pp. 5 and 6) need at least four stacks, of `3`, `2`, `1` and `1` branes. With just the fermions of
  the Standard Model, which takes images under an orientifold, the anomalies of the weak force then tie the number of
  families to that of the colours, and in their models on a six-torus the forces of the Standard Model alone need at
  least three families. Cvetič and others (2015, pp. 4 and 15) find that three is the smallest number of families in an
  F-theory model with the forces of the Standard Model and the hidden space `ℙ³` put in.
- **Pieces that carry copies of one family keep the group `S(U(2) × U(3))`, lock of six included, beside a few phases,
  and this is no independent evidence for it.** Of the forces on such pieces, `U(3) × U(2) × U(1) × U(1)`, the anomalies
  leave the Standard Model's group `S(U(2) × U(3))`, a common phase that acts on no matter between the pieces, and two
  phases whose `u`-th power is one for `u` copies (`SMAnchor.family_forces_are_sm_group`). But it could hardly come out
  otherwise. The pieces were chosen so that the arrows between them are the fields of one family, and the lock acts
  trivially on all of these (`SMAnchor.sm_lock_trivial`). So the lock is there for any number of copies, and closing up
  has no part in it. It is also known in substance: Anastasopoulos, Dijkstra, Kiritsis and Schellekens (2006, p. 19)
  note that the strings between the stacks of such a model bring no free fractional charges, and Gato-Rivera and
  Schellekens (2014, p. 48) name the group for one stack of three branes and one of two. Whether nature has the lock is
  not settled by this. Light itself can still become heavy, depending on the rest of the hidden space (Buican and others
  2007, p. 7), and strings that end on further branes can carry fractions of the electron's charge (Schellekens 2013, p.
  30). One of the leftover phases has a name: for three copies `ζ` is baryon triality (Berasaluce-González and others
  2011, p. 18, who note a link between it and the number of families; Anastasopoulos, Cvetič, Richter and Vaudrevange
  2013, p. 15, for four stacks with the Standard Model's matter).
- **If four pieces with an arrow balance in number, closing up exactly is enough, but not needed, for the largest lock
  that the ranks allow.** The pieces need not carry a family. With this lock, whatever is built from strings between
  them and feels none of the forces `SU(nⱼ)` has a charge that is a multiple of every rank, counted in the largest unit
  that fits all strings (`SMAnchor.closing_locks_light`). The balance alone does not give this: pieces with the ranks
  `3, 2, 1, 1` can balance and leave light without any lock (`SMAnchor.no_lock_without_the_condition`). It is enough
  that the charges of any three of the four pieces span the same grid as all four (`SMAnchor.full_lock`), and those of
  one family do so for any number of copies. So a tight lock is no sign that pieces close up. No source was found for
  this statement, which was noticed in examples before it was proved. It is about four pieces only, before a Higgs field
  takes a value, and it says nothing about strengths or masses.
- **The hypercharges of one family can be read off its table of arrows, from the opposite side.** For four balanced
  pieces with an arrow, the size of the charge of light between two of them is the number of matter fields between the
  two others, up to one common factor (`SMAnchor.light_charges_count_opposite_matter`). For quark doublets, up
  antiquarks, down antiquarks, the two kinds of doublets without colour, and positrons these numbers are `1`, `4`, `2`,
  `3`, `3` and `6`, and the hypercharges have the sizes `1/6`, `4/6`, `2/6`, `3/6`, `3/6` and `6/6`. This is Cramer's
  rule for the two equations that leave light without an anomaly. It is a way to do the sum and gives no reason for the
  charges, and it needs the Higgs-like doublets, because without them the pieces do not balance. The charges that
  Intriligator and Wecht (2004, p. 19) print for four other pieces have the sizes `3`, `2`, `2`, `1`, `1` and `1` and
  fit it too.
- **Closing up exactly fixes the number of families only together with a demand for few pieces.** With four pieces, the
  fewest that can close up exactly with an arrow between them, every number of arrows is a multiple of three
  (`SMAnchor.fewest_pieces_close`), and five pieces with charges other than zero never close up exactly
  (`SMAnchor.five_pieces_never_close`). But eight pieces can carry any number of families, besides fields in pairs of
  opposite charge or without charge (`SMAnchor.any_number_of_families_on_eight_pieces`), because two sets that each
  close up exactly can be twisted against each other (`SMAnchor.closed_sets_twist`). Six pieces can carry any number
  from one to seven (`SMAnchor.nine_branes_are_enough`). And if further pieces may be empty, the closing asks for
  nothing at all: any set of pieces can be closed up exactly by adding some (`SMAnchor.further_pieces_close_any_set`),
  and an empty piece brings no matter and no force. So seven branes are then enough for any number of families
  (`SMAnchor.seven_branes_with_empty_pieces`). So the three comes from the closing together with the demand for few
  pieces, or for few branes and no empty piece.
- **The three families of four pieces are the three in `12 = 9 + 1 + 1 + 1`.** Four pieces that close up exactly, with
  an arrow between two of them, turn every direction once full circle. Their strengths are squares above zero and add up
  to twelve, and apart from the order there is one way only to write twelve like this. So one charge is three times a
  coprime one and the other three are coprime (`SMAnchor.closing_needs_threefold_charge`), and if the four carry
  families of the Standard Model, their number is this three (`SMAnchor.families_are_the_threefold_charge`). To ask
  instead that all charges are coprime shuts out three: the four stacks can then carry one, five, seven, eleven and so
  on copies of a family, any number that neither two nor three divides (`SMAnchor.coprime_charges_prime_to_six`). So
  four pieces with an arrow between two of them cannot both close up exactly and have only coprime charges. On the eight
  pieces used for `SMAnchor.any_number_of_families_on_eight_pieces` a demand that does not notice the twist of
  `SMAnchor.closed_sets_twist` cannot choose the number of families, because it holds for all numbers or for none
  (`SMAnchor.twist_blind_rules_allow_all_or_none`). Demands on the strengths of the pieces and on the arrows within each
  half are of this kind. A rule that singles out three there has to notice the twist. All this is about lists of
  whole-number charges. Nothing here says that nature asks its pieces to close up, or that it follows any other rule
  named here.
- **The round trip as three loops, which are not the three families.** A round trip can be drawn as three strands side
  by side: every piece brings two of them next to each other, lets them cross once for every unit of its strength, and
  undoes the way there (`SMAnchor.piece_is_one_braid`). The trip closes up exactly just when the strands make an even
  number of full twists (`SMAnchor.closing_is_full_twists`), two for every full turn: one full twist turns every charge
  into its opposite, and a second one turns it back. Join the end of every strand with its beginning, and a trip that
  closes up exactly gives three loops, every two of them wound round each other twice for every full turn
  (`SMAnchor.closing_loops_wind_evenly`). There are three strands because every whole-number table with determinant one
  comes from a braid of three strands, which the table fixes up to an even number of full twists. This is so whatever
  the pieces carry. So the three loops are not the three families: four stacks that carry an odd number of families give
  three loops with any charges, one family as well as three (`SMAnchor.odd_families_give_three_loops`; the order is that
  of the definition of `SMAnchor.CarriesFamilies`). What differs is how the loops are wound. With the simplest charges,
  of one, two and three families only three wind them evenly (`SMAnchor.loops_of_few_families`). That the braids of
  three strands stand above these tables, and that a braid is fixed by its table and its number of crossings, is known
  mathematics (Auroux 2013, section 2.2, which does not speak of the three loops). The drawing shows the rule more
  clearly, and it gives no reason why nature should follow it.
- **Among sets that close up exactly, with a strong and a weak force and no empty piece, three is the cheapest number of
  families by branes, but not by matter fields.** Pieces with charges other than zero that close up exactly and balance,
  none of them empty, with a stack of three or more branes and another of two or more, have seven branes or at least
  nine, whatever the other pieces are, and seven carry three families, if light is left and all matter of the strong
  force can be heavy (`SMAnchor.seven_branes_or_nine`). So any other number of families takes at least nine branes and
  seventeen carriers of force, against seven and fifteen (`SMAnchor.other_numbers_need_nine_branes`). But one family on
  nine branes can have `35` matter fields, against `57` for three on seven (`SMAnchor.nine_branes_are_enough`). And the
  seven branes have no right-handed neutrino. If every family is to have one among the arrows, three families take nine
  branes as well, and nine are enough for any number from one to seven, so three is then no longer special. Whether
  there are right-handed neutrinos is not known. Light and a strong force whose matter can be heavy are possible for any
  number of families (`SMAnchor.net_families_leave_light`), so these two facts do not choose the number; the closing
  with few branes does. To ask for few branes is to ask for few pieces again, not a second reason for the three. With
  such stacks there are at least three branes more than pieces, so fewer than nine branes leave room for at most five
  pieces. Five never close up exactly, and for four the three was known. This was asked after the three had been seen,
  and nothing says that nature asks for few branes. So it does not derive the three.
- **The steps behind this are known, and no source was found for the comparison.** To put two closed sets together, the
  second one sheared as a whole, is a twisted fibre sum of families of curves (Baykur and Hamada 2020, p. 28, for curves
  of any genus; Auroux 2013, p. 7, the same step for shears of a torus that do not close up). In physics, two closed
  sets of twelve seven-branes put together without a twist are known to give the closed space with twenty-four (DeWolfe,
  Hauer, Iqbal and Zwiebach 1999, p. 19). That shears of one sense give every table of whole numbers with determinant
  one follows from `(a b)⁶ = 1` for the shears `a` and `b` along `(1, 0)` and `(0, 1)` (Auroux 2013, section 2.2). That
  the anomalies ask for whole families is well known, see above.
- **If branes may have images in a mirror, closing up exactly allows any number of families.** In many string models the
  hidden space has an orientifold, a reflection that gives every brane an image. The statements above leave images out,
  and this choice matters. With images the balance includes the charge of the mirror plane, and that the closing does
  not is a choice. Stacks of `3`, `2`, `1` and `1` branes that meet both can carry any number of families of the
  Standard Model, besides fields in pairs of opposite charge or without charge
  (`SMAnchor.mirrored_any_number_of_families`), because pieces and images can be twisted against each other without any
  change in the closing, the balance and the strengths (`SMAnchor.mirrored_sets_twist`). Without images and further
  pieces, stacks of these sizes close up exactly for three families only (`SMAnchor.family_closes_in_any_order`). With
  just three stacks any number is possible too, on `3`, `3` and `1` branes
  (`SMAnchor.mirrored_any_number_on_three_stacks`). Just three stacks of `3`, `2` and `1` branes, each with an image of
  its own, can carry two families or four and never three (`SMAnchor.mirrored_two_and_four_families`,
  `SMAnchor.mirrored_families_two_or_four`). But as soon as an empty piece and its image are added, they can carry three
  as well (`SMAnchor.mirrored_three_families_with_an_empty_piece`).
- **Which set is the smallest then depends on how images are counted.** If a brane and its image count as one, five
  branes are enough for light beside a strong force of three colours whose matter can be heavy, without a weak force
  (`SMAnchor.five_branes_and_their_images`), and, if further pieces may be empty, also for two or three families of the
  Standard Model and no other matter (`SMAnchor.mirrored_two_families`, `SMAnchor.mirrored_three_families_alone`). If
  every image counts as a brane of its own, the five are ten, and with no piece empty and the stack of the strong force
  not its own image there are no sets with fewer (`SMAnchor.mirrored_force_needs_ten_branes`), so the seven branes
  without images that carry three families stay the fewest (`SMAnchor.fewest_branes_with_light_and_force`). Heckman and
  others (2008, pp. 10 and 11) count a stack and its image once when they compare sets with and without images by the
  number of stacks, but that is a choice too. So these seven are the fewest only if images are left out, or if each
  image counts as a brane of its own. Whether nature has such a mirror is open.
- **Families on branes with images are well known, and no source was found that asks branes with images to close up
  exactly.** For stacks on a six-torus, each with an image of its own, and a mirror that changes one sign, the number of
  families is even (Blumenhagen, Görlich, Körs and Lüst 2000, pp. 18 and 19). Three come with a tilted torus, which
  gives the other kind of mirror, in suitable coordinates `(x, y) ↦ (y, x)` (Blumenhagen, Körs and Lüst 2001, pp. 6 and
  8), or with a stack that is its own image (Douglas and Taylor 2007, p. 37). The matter on the stacks of `3`, `3` and
  `1` branes is, for three families, that of a model of Foot, Long and Tran (1994, p. 3), whose anomalies cancel only if
  the number of families is a multiple of three, and Addazi, Valle and Vaquera-Araujo (2016) put a model of this kind on
  branes with images. The sets with two and with three families and no other matter have the stacks of the minimal
  quiver Standard Model of Berenstein and Pinansky (2007, p. 2), and the matter of the second, with a pair of Higgs
  doublets, is in Heckman and others (2008, pp. 11 and 12). Three families on stacks of `3`, `2` and `1` branes are also
  in Anastasopoulos and others (2006, pp. 27 and 28). None of them asks for exact closing. In the set with two families
  the down antiquarks are antisymmetric tensors, and Berenstein and Pinansky note that this forbids some of the quark
  masses. Without its empty piece the set with three families of `SU(5)` (`SMAnchor.mirrored_four_places`), for the
  point `ℂ³/ℤ₃` with a mirror, is in Lykken, Poppitz and Trivedi (1999, p. 8) and in Aldazabal, Ibáñez, Quevedo and
  Uranga (2000, p. 29); its three is the number of complex hidden directions. Degtyarev and Salepci (2013, Theorem 4.9)
  classify sets of shears of strength one that close up and that a mirror maps to themselves, if at least one shear is
  its own image. The case of `SMAnchor.mirrored_pieces_close`, where every piece has an image of its own, was not found
  in print, but its key step was: a table `X` of whole numbers with determinant one and `X R X⁻¹ R = 1` is `1` or `−1`
  (Salepci 2012, Lemma 3.6, for sets in which every shear is its own image).
- **If pieces close up exactly in one full turn, all matter between them comes in as many alike copies as there are
  families, and the mixing of the quarks tells matter from antimatter, then three is the only number of families.** From
  above, one full turn has room for at most three alike copies of everything (`SMAnchor.alike_copies_limit`). From below
  there is a limit of another kind. The quarks of up type and of down type mix by a unitary table. If the phases of the
  quark fields can be chosen so that the table is real, antiquarks mix just as quarks do. For one or two families this
  is always possible, for three or more there are tables for which it is not (`SMAnchor.matter_differs_iff`). That is
  the theorem of M. Kobayashi and T. Maskawa (1973). The difference has been measured. In a fit to all measurements that
  takes three families for granted, a number that is zero for every table that can be made real comes out as
  `3.12 · 10⁻⁵`, with an error of about four in a hundred (Particle Data Group 2025, pp. 12 and 13). So the two limits
  together leave three, and then exactly four of the pieces have a charge (`SMAnchor.three_families_from_both_sides`).
  In the items above on pieces that close up, the three came out only after something else had been put in, such as that
  there are three or more copies, that certain three or four pieces are all there are, or that the branes are as few as
  possible. Here neither the four pieces nor the fewness of the branes is put in. In place of three or more copies
  stands the difference between matter and antimatter, which has been measured, and which by the theorem above asks for
  just that. Pieces that close up exactly and carry another number of families, such as the eight stacks and the lists
  with images above, fail at least one of the demands: they go round more than once, or not everything between them
  comes in as many alike copies as there are families, or they have fewer than three families. For branes at toric
  singular points the limit from above is in print, with one exception (Krippendorf, Dolan, Maharana and Quevedo 2010,
  p. 4). This still does not derive three families. That pieces close up, that they go round only once and that
  everything between them comes in alike copies are choices, and they were made with the three in view. In two full
  turns there would be room for four alike copies as well (`SMAnchor.alike_copies_least_strength`). No mass and no
  strength of a force follows.
- **For three families the masses and the mixing of the quarks are the same thing as a plane cubic curve together with
  one point on a second curve that belongs to it. Antimatter has the same curves and the opposite point. For one or two
  families the plane curve alone would be enough. This is a translation, and it explains none of the numbers.**
  (`SMAnchor.curve_and_point_know_everything`, `SMAnchor.antimatter_is_the_opposite_point`,
  `SMAnchor.curve_knows_everything_iff`) Six masses, three angles and one phase sit in two Hermitian tables, those of
  the squared masses of the up-type and of the down-type quarks. The equation of the plane curve has nine free real
  numbers, and the place of the point is the tenth, because its two coordinates are linked by an equation. They are made
  from the tables less their averages, and the coefficients of the equation depend only on the plane curve
  (`SMAnchor.three_families_give_a_curve_and_a_point`). Two of the nine numbers are the averages, and to take them off
  only shifts the plane curve. Not every plane cubic and not every point comes from such tables. The statement is that
  two pairs of tables with the same curve and the same point have the same masses and the same mixing. If the
  discriminant of this equation is not zero, it is that of an elliptic curve. For the measured masses and the measured
  mixing it is not zero (computed, not formalised). If matter is exchanged for antimatter, the point goes to its
  opposite. So matter is like antimatter, as far as the masses and the mixing of the quarks go, exactly if the point is
  its own opposite, which means that its second coordinate is zero (`SMAnchor.matter_is_like_antimatter_iff`). For `n`
  families the plane curve leaves `(n − 1) (n − 2) / 2` numbers open in a count of the free numbers. This is also the
  number of phases that M. Kobayashi and T. Maskawa counted, and the genus of a smooth plane curve of degree `n` (not
  formalised). The parts of this picture are known. The equation is in print as a relation among numbers that do not
  depend on the basis (M. P. Bento, J. P. Silva and A. Trautner 2023), that the point is its own opposite exactly if
  matter is like antimatter is in other words the well-known statement on C. Jarlskog's determinant, and that
  determinants like this one belong to plane curves with further data on them is known in geometry. No source was found
  that puts the parts together. Nothing here says which curve or which point nature has, or why there are three
  families. For the measured plane curve the possible points form a closed loop on the second curve, and at two places
  of this loop matter is like antimatter. A guess that was written down beforehand, that the point lies midway between
  these two places in the curve's own measure of length, does not fit the measured numbers (computed, not formalised).
  So this is no anchor.
- **On the four stacks that carry the families here, the electron can share a Higgs field with the up-type quarks, if
  there is no supersymmetry, but not with the down-type quarks.** A mass comes from two matter fields and a Higgs field
  whose charges under all four stacks add up to zero. The up-type quarks have one such Higgs field and the down-type
  quarks another one. For the electron and its heavier copies only the complex conjugate of the first will do, that is
  the same field with all charges reversed (`SMAnchor.masses_on_four_stacks`). With supersymmetry a complex conjugate
  may not appear in such a term, and then they get no mass from a single Higgs field, unless a separate one runs the
  other way. The same pattern was found for one of the two versions of a model with three stacks by Antoniadis, Kiritsis
  and Tomaras (2000, eq. (12)). In the other version the electron shares its Higgs field with the down-type quarks (eq.
  (11)). In the physics of Higgs fields the pattern is known as the flipped one (Logan and MacLennan 2010, abstract). If
  one Higgs field of each kind gives all these masses, it can be tested: the couplings of the known Higgs particle to
  the top quark, the tau and the muon are then their usual values times one common factor, and the coupling to the
  bottom quark is its usual value times another (not formalised). Both factors can be close to one. Today's measurements
  agree with the usual values for all four, with errors of about one part in ten, and of two for the muon (CMS
  Collaboration 2026, table 10), so they neither support the pattern nor exclude it. The charges also allow neutrinos a
  small mass, although these stacks have no right-handed ones: a term with two lepton doublets and twice the complex
  conjugate of the Higgs field of the down-type quarks (`SMAnchor.neutrino_mass_on_four_stacks`). A term of this form is
  the usual way to such a mass (Particle Data Group 2025, review 14, pp. 5 and 6). Neutrinos with it are their own
  antiparticles, and experiments look for a decay that only such neutrinos allow (the same review, pp. 43 and 44). With
  supersymmetry it is forbidden here too. No allowed term changes the number of quarks less the number of antiquarks, so
  by such terms three quarks cannot turn into a lepton. This has a price. The term that would mix the two Higgs fields
  is forbidden as well (`SMAnchor.higgs_fields_stay_apart`). So a very light particle is left over, an axion at the
  energy of the weak force. Antoniadis, Kiritsis, Rizos and Tomaras (2002, p. 19) note this for such models and call it
  unwanted, for axions of that kind have been excluded by experiment (Particle Data Group 2025, review 89, p. 1). For
  the same reason no single Higgs field gives a mass to the three pairs of matter particles that the stacks bring along
  beside the families. They have the charges of the two Higgs fields, but they are particles of the kind of the
  electron, not further Higgs particles. With the complex conjugates of both Higgs fields at once a mass is allowed if
  there is no supersymmetry, but it is smaller than the usual masses from a Higgs field by about the ratio of the energy
  of the weak force to that of the strings. The search for excited quarks and gluons puts the strings above `7.9 TeV`
  (CMS Collaboration 2020, table 1). With a coupling of about one such a pair then weighs at most `2 GeV`, while new
  charged particles of this kind have been excluded up to about `100 GeV` (Particle Data Group 2025, table of leptons).
  So that coupling would have to be some fifty times as large, and the axion would be there in any case (not
  formalised). The four stacks alone are therefore ruled out as a picture of our world. Something outside them can
  repair both if it supplies the charge of a product of the two Higgs fields. In string theory such effects are known
  for models with supersymmetry (Blumenhagen, Cvetič and Weigand 2006, abstract). Then the two Higgs fields mix, the
  pairs get a mass, and with supersymmetry the electron can get one as well. Only two charges are left that every term
  keeps, the number of quarks less the number of antiquarks and the hypercharge
  (`SMAnchor.outside_effect_leaves_two_charges`). How heavy the pairs are is then open. What these stacks still say for
  experiment is that protons do not decay by such terms, and an outside effect with another charge could change even
  that.
- **On stacks that balance and have no mirror images, with the strong and the weak force on one stack each, every family
  brings two doublets of the weak force besides its lepton doublet, while with mirror images even stacks of `3`, `2`,
  `1` and `1` branes that close up exactly can carry any number of families.** In the first case all quark doublets run
  the same way, once arrows that run opposite ways are set off against each other. For every one of them as many
  doublets as there are colours have to leave the weak stack, not counting those that only make up for others that
  arrive (`SMAnchor.doublets_left_over`). With three colours these are the lepton doublet of the family and two more. No
  single Higgs field gives the two a mass together, so they stay light, unless there are further particles for them to
  pair with or something breaks the charges. On the four stacks they are the pairs of the last item. So the pairs that
  stay too light are no accident of the four stacks. That three families need nine such doublets was noted by Ibáñez,
  Marchesano and Rabadán (2001, pp. 5 and 6), who avoid the six extra ones with images under an orientifold: two of the
  three quark doublets then run one way and the third the other way. With images nothing has to be left over, as the
  next item says. So one of the demands that together single out three families here, that there are no images, also
  brings the particles that speak against it.
- **With images in a mirror, three families do not stand alone either, if the pieces close up exactly, no piece is empty
  and no piece but perhaps the weak stack is its own image.** Here the strong force lives on one stack of three branes,
  the weak force on one stack of two, and all charges balance. If the weak stack is its own image, the number of quark
  doublets is even, whatever other matter there is (`SMAnchor.own_image_even`). If every stack has an image of its own,
  three families always bring other coloured particles or triplets of the weak force, whether or not the weak stack has
  a hypercharge, as long as the hypercharge has no anomaly (`SMAnchor.never_three_without_empty_pieces`). Two families
  can stand alone (`SMAnchor.two_families_without_empty_pieces`, with right-handed neutrinos), and so can four
  (`SMAnchor.mirrored_two_and_four_families`). With empty pieces two can do so if there is one
  (`SMAnchor.mirrored_two_families`), and three if there are three of them (`SMAnchor.mirrored_three_families_alone`).
  With other matter every number is possible (`SMAnchor.mirrored_any_number_of_families`). If the weak stack has an
  image of its own and the mirror only changes a sign, the number of quark doublets is even also without the closing,
  and for branes on a six-torus this has been in print since 2000 (Blumenhagen, Görlich, Körs and Lüst, p. 19). For a
  mirror that exchanges the two numbers of a charge, or for a weak stack that is its own image, the closing is needed.
  So under these conditions images can remove the extra doublets of the last item, but not together with three families.
  Either some places stay empty, or further particles or something outside the stacks make the extra ones heavy, or the
  three has another reason. All this is about the rule that pieces close up exactly, and nothing says that nature
  follows it.
- **If further particles are allowed as long as they can be heavy, three families can pass, but only if the weak stack
  is its own image, and one, two or four can pass too.** The items above ask that nothing is left over beside the
  families. That is more than experiments ask. A fourth family that gets its masses from the known Higgs field is
  excluded, but new doublets that get most of their mass from elsewhere are not (Particle Data Group 2026, p. 45). So
  ask instead that every known particle with a mass can get it from a Higgs field, and that every further particle can
  get one of its own. In both cases only terms count in which the charges of all strings add up to zero, where strings
  that feel none of the forces may help. The strong and the weak force live on one stack each, all charges balance, and
  there are no colour sextets. A table of masses that leaves no particle without one pairs equally many particles of
  opposite charge (`SMAnchor.equal_numbers_of_charge`). Without images every family then leaves doublets of the weak
  force, beside its lepton doublet, without a mass of their own, because no string that could help has a charge under
  the weak stack (`SMAnchor.families_leave_light_doublets`). With images strings from the weak stack to its own image
  can cure that, because some of them feel none of the forces and have two units of its charge. But then another weak
  spot appears. If the weak stack has an image of its own, the strings between the strong stack and its image are odd in
  number for an odd number of families, with antiquarks counted plus and their partners of opposite charge minus. They
  have two units of the charge of this stack where all other quarks and antiquarks have one, and no string without
  colour has any. So some quark, a known or a further one, stays without a mass, whatever other matter there is, and
  whether or not the pieces close up (`SMAnchor.odd_families_leave_a_massless_quark`). That such antiquarks forbid some
  of the masses is known (Berenstein and Pinansky 2007, p. 2). So three families need a weak stack that is its own
  image. If the pieces close up exactly, they also need a second piece that stands alone as its own image
  (`SMAnchor.own_image_even`). This piece can be empty. The set of `SMAnchor.mirrored_three_families_alone` has three
  empty pieces, this one and another with its image, and it leaves nothing over. A single Higgs field can give a mass to
  all its quarks and to the electron and its heavier copies, neutrinos can have a small mass, and no allowed term
  changes the number of quarks less the number of antiquarks (`SMAnchor.three_families_with_every_mass`). These are the
  stacks of the minimal quiver Standard Model of Berenstein and Pinansky (2007, pp. 1 to 4), with the same masses for
  the quarks and for the electron and its copies. They do not ask for exact closing, and they note that it is hard to
  explain in this model why neutrinos are so light. Beside the known particles their model has just one more, a heavy
  relative of the photon that acts on quarks and hardly on leptons. Its strength follows from that of the strong force,
  and its mass is open. Its coupling to quarks is about `0.4`, and more if it is lighter. Searches at the LHC exclude
  such a particle from `0.01 TeV` up to about `4.3 TeV` (CMS Collaboration 2026 and 2019 and ATLAS Collaboration 2025 up
  to `1.8 TeV`; above that read off from ATLAS Collaboration 2020, figure 5; not formalised). If it is heavier than
  that, this set has all known particles and none that these searches should have seen. The second piece can also hold
  branes, and then the up and the down antiquarks can be strings between it and the strong stack. In this way three
  families fit with no piece empty at all (`SMAnchor.three_families_every_piece_filled`). The price is a crowd of
  further particles. All of them have the charges of known particles or of their antiparticles, or feel no force at all,
  and all can be heavy. But none of this explains why there are three families. Two can stand alone in the same way with
  one empty piece (`SMAnchor.two_families_with_every_mass`). With no piece empty one and two families also pass if a
  second stack is its own image, two and four if only the weak stack is, and six if every stack has an image of its own
  (found by computer, not formalised). And that pieces close up, and which of them are empty, is put in by hand.
- **If the images of the smallest set that closes up exactly are added, and every quark is to have a mass without colour
  sextets, three is the only number of families left from one to five.** Four pieces are the fewest that close up
  exactly with an arrow between two of them, and without images they carry the Standard Model's matter only in three
  copies (`SMAnchor.fewest_pieces_close`, `SMAnchor.families_are_the_threefold_charge`). With images every number of
  families fits on stacks of `3`, `2`, `1` and `1` branes (`SMAnchor.mirrored_any_number_of_families`), but there masses
  were not asked for. Now let four pieces close up exactly by themselves, add their images in any mirror, and let the
  strong and the weak force live on two of the four. A piece that is its own image is then met twice, once for itself
  and once for its image, and only one of the two holds the branes. As in the last item, the quarks can all have a mass
  without colour sextets only if no arrows run between the strong stack and its image. Then the number of families is a
  multiple of six if the weak stack has an image of its own, and zero, three or six if it is its own image
  (`SMAnchor.four_pieces_with_images`). So of the numbers from one to five only three is left. The stacks of the minimal
  quiver Standard Model with their empty pieces are such a set, see the last item. This does not explain the three
  either. That the pieces close up exactly before their images are added is a choice, made after the answer was known.
  Three pieces that close up only together with their images are fewer, and they can carry two families
  (`SMAnchor.two_families_with_every_mass`).
- **If only three stacks hold branes, one for the strong force, a weak one that is its own image and a single brane, if
  they carry families of the Standard Model at all, and if they close up exactly by themselves with one further place,
  there are exactly three families.** The last item leaves zero, three or six, or a multiple of six. This one asks for
  less matter and fewer forces, and then only three is left. Nothing is asked about masses, about balance or about
  further matter. What is needed is that the weak stack is its own image, that hypercharge has no anomaly, and that
  there are equally many quark doublets and up antiquarks, at least one of each. The first of these can be traded for a
  demand on the forces: hypercharge is to be the only combination of the abelian charges without an anomaly. This says
  exactly that hypercharge has none, that the strong stack differs from its image and that the weak stack is its own
  (`SMAnchor.hypercharge_alone_iff`). A second such combination could bring a second kind of light, which nobody has
  seen. The demand asks for a little more than experiments do, because a combination without an anomaly can still have a
  massive force (Ibáñez, Marchesano and Rabadán 2001, p. 8). The rest then falls into place: the charge of the single
  brane is that of the strong stack less that of the weak one, the stacks balance with a mirror plane of the right
  charge, and all five kinds of particle of a family occur equally often, once those of the opposite kind are taken off
  (`SMAnchor.three_stacks_carry_families`). These are the stacks of the minimal quiver Standard Model of Berenstein and
  Pinansky (2007, p. 2), who take the matter as given. The three comes in with the closing. Four pieces that close up
  exactly ask `x² + y² + z² = x y z` of the numbers of arrows between any three of them, up to a sign. If the single
  brane with the hypercharge `3` is among the four, `N` arrows run between any two of the three stacks, in one direction
  or the other. So `3 N² = N³`, and `N` is three. If its image is among them instead, two of the three numbers are `N`,
  and this leaves three as well (`SMAnchor.three_stacks_and_one_empty_place`). The number of colours plays no part in
  this, so the three is not the number of colours. The set of `SMAnchor.mirrored_three_families_alone` is the example.
  It has all known particles, a mass for every quark and for the electron and its heavier copies, and one new heavy
  particle (see the item on further particles). But this does not explain why there are three families. The rule asks
  for as few places as possible. With six places, the next number that is possible if no piece has the charge zero
  (`SMAnchor.five_pieces_never_close`), one and two families fit as well (`SMAnchor.six_places_allow_one_and_two`), and
  with enough places every number does (`SMAnchor.three_stacks_with_more_places`). That pieces close up at all, that
  they do so before their images are added, and that there are as few as possible are choices, made after the answer was
  known. The three stacks and their forces are put in too; the next item puts in
  less.
- **If less is put in, but one kind of light to begin with and an even number of weak doublets are asked for, the
  smallest sets with at least three colours on four places are still the stacks of the Standard Model with three
  families.** In the last item the three stacks were put in. Now the list of demands does not ask for a weak force,
  hypercharge, certain kinds of matter, a number of families or an empty place. It is this: pieces close up exactly and
  by themselves, on as few places as possible, which is four. A mirror gives every brane an image. There is a strong
  force that tells quarks from antiquarks, so it has at least three colours. There is one kind of light to begin with,
  before any Higgs field. In the end light is left over, there are quarks, and every quark can be heavy, with masses
  that keep the number of quarks less antiquarks. If there is a weak force, the number of its doublets is even, because
  of Witten's anomaly. The branes lie on the four places, no two with opposite charges on the same place, while their
  images need not lie there. And there are as few branes as possible. Then there are ten branes, five and their images:
  three for the strong force, one that forms the weak stack together with its image, and a single brane. They carry
  exactly three families, and the light sees the quarks with charges in the ratio of `2/3` to `-1/3`
  (`SMAnchor.fewest_branes_three_families`). Two parts of this need fewer demands. Three copies of every kind of quark
  come with the fewest branes for any number of colours, whether or not there is a weak force
  (`SMAnchor.fewest_branes_three_copies`). And the smallest sets have a weak force exactly when there is one kind of
  light to begin with (`SMAnchor.one_light_iff_weak_stack`). Without this demand a set with the same quarks and no weak
  force is just as small (`SMAnchor.fewest_branes_occur`). But this is not an explanation. The demands were chosen with
  the answer in view, and two of them were added after a first computer search, which had left other sets over: that the
  doublets are even in number, which is no choice, and that masses keep the number of quarks less antiquarks. If they
  need to keep only the light's charge, there is a set just as small with one kind of light and no weak force: its
  strong stack has four branes to begin with, and a Higgs field takes one of them off, so that three colours are left
  (computed, not formalised). That pieces close up at all, that they do so by themselves, that there is a mirror and
  that nature takes the smallest set are assumptions, and nothing outside these pages supports them. To ask for light
  and for heavy charged matter is not new either: Gato-Rivera and Schellekens (2014) get the forces and the matter of
  one family from this for a pair of stacks, and leave the number of families open. With more places other numbers of
  families are possible, one and two with six (`SMAnchor.six_places_allow_one_and_two`) and every number in the end
  (`SMAnchor.copies_with_more_places`).
- **If no place may be empty, ten branes are the fewest, and they fill all places in two ways only. One of them is the
  Standard Model's stacks with three families.** This list of demands is shorter than the last one. The mirror carries
  the places into one another, up to the sign of a charge, and every place holds a brane or an image. There is a strong
  force with at least three colours. Light is left over, there are quarks, and every quark can be heavy, with masses
  that keep the number of quarks less antiquarks. And there are as few branes as possible. How many places there are is
  not asked, nor how many kinds of light, nor whether the doublets of a weak force are even in number. Ten branes,
  images included, can meet this on four places or on six (`SMAnchor.ten_branes_fill_all_places`), and both occur
  (`SMAnchor.filled_places_occur`). The doublets of a weak force are even in number in both ways, without being asked
  for. On four places they are the three stacks of the last item with three families, and there is one kind of light to
  begin with. The place that stayed empty in the items above now holds the image of the single brane. This does not
  contradict the item on three families that do not stand alone. There a stack and its image have a place each, unless
  they have the same charge. Here the strong stack and its image can share one, and on four places they do. On six
  places every kind of quark comes in two copies. A brane and its image may have the same charge there, on two different
  places. If these two count as a weak stack, all branes together are the stacks of the Standard Model with two
  families, and there is one kind of light to begin with. If there is no such pair, there is no weak force, and there is
  more than one kind of light. So it is the number of places that tells three families from two, and to ask for as few
  places as possible is one more choice. This does not explain three families either. The list was again made with the
  answer in view, and that pieces close up, that there is a mirror, that no place is empty and that nature takes the
  fewest branes are assumptions. The last one decides: with one brane more, and its image, one family fits as well, on
  six places and beside further matter without colour (`SMAnchor.filled_places_occur`). There is also a price. On four
  places, and also in this set with one family, the strong stack and its image share one place with opposite charges,
  like a brane and an antibrane. In string theory such a pair is unstable (Sen 1998), and nothing here says what would
  hold it. If it is not allowed, then of the two ways with ten branes only the second is left, with two copies of every
  kind of quark.
- **Of the two ways to fill all places with ten branes, the one with three families belongs to an equation with no
  number left to adjust, if the places are the breaks of one equation, and the one with two copies to equations with two
  free numbers.** In the last item only the number of places told the two ways apart. Another demand can do this too.
  Let the places be the breaks of one equation with a dial, where a piece whose charge is `g` times a simple one has the
  strength `g²`. With four places the strengths are nine, one, one and one, and up to a change of the dial and of the
  scale there is only one such equation (`SMAnchor.four_breaks_one_equation`). With six places they are four, four, one,
  one, one and one (`SMAnchor.ten_branes_on_an_equation`). There two numbers can be chosen freely
  (`SMAnchor.six_breaks_can_be_moved`), and there are no more (Schütt and Shioda 2009, p. 47). So "as few places as
  possible" can be replaced by "no number left to adjust". The mirror can come from the equation too, if one asks for
  real coefficients instead. Then complex conjugation keeps two of the four places and exchanges the other two
  (`SMAnchor.real_equation_with_four_breaks`), and it acts on the charges as a mirror (known, not formalised). The
  theorem on the ten branes still puts the mirror in. The four places lie like the corners of a regular tetrahedron
  (`SMAnchor.four_breaks_iff`). This is no reason for three families either. Both ways were known when the question was
  asked, so "no number left to adjust" is one more choice made with the answer in view. Nothing says that nature has
  such an equation, that its coefficients are real, or that it has no free numbers. Sets with more than ten branes are
  in the next item. The price stays the same: on four places the strong stack and its image share one place with
  opposite charges. And the equation fixes where the breaks are and, up to its scale, what the curve looks like over
  every value of the dial, but no size. So it gives no mass and no strength of a force. The mathematics is known. That
  there is one equation for each list of four strengths that occurs is a theorem of Miranda and Persson (Schütt and
  Shioda 2009, Theorem 9.2).
- **If the places are all the breaks of one equation that makes one full turn and has nothing left to adjust, one place
  for each break, the stacks of the Standard Model with a mirror carry exactly three families, if they carry any.** In
  the last item "no number left to adjust" only decided between two ways with ten branes. It can be asked from the
  start. Let pieces that close up exactly be all the breaks of one equation, one piece for each break, and let the
  strengths add up to twelve, which is one full turn. Then nothing is left to adjust exactly when there are four breaks
  (`SMAnchor.nothing_to_adjust_iff`). In this case all matter between the pieces comes in multiples of three copies
  (`SMAnchor.nothing_to_adjust_gives_threes`), and the strong stack, a weak stack that is its own image and a single
  brane carry exactly three families, if they carry any (`SMAnchor.nothing_to_adjust_iff_three_families`). The number of
  places is not put in, and a place may stay empty. With the demands of the last two items, no empty place and quarks
  that can be heavy among them, the stacks of the Standard Model with three families are the only way with as few branes
  as possible (`SMAnchor.nothing_to_adjust_and_fewest_branes`). This does not explain three families. Every demand on
  the equation is needed, and nothing here says why any of them should hold. If two numbers are left to adjust, one and
  two families fit (`SMAnchor.six_places_allow_one_and_two`). With two full turns and nothing left to adjust, four
  families fit, on six breaks that lie like the corners of a regular octahedron
  (`SMAnchor.two_turns_allow_four_families`). And if one break may hold several pieces, one and two families fit again
  (`SMAnchor.shared_breaks_allow_one_and_two`). The demands were chosen with the answer in view, and the stacks of the
  Standard Model are put in. No mass and no strength of a force follows. The equations are known as well: those with six
  breaks and two full turns have all been written down (Beukers and Montanus, as reported by Schütt and Shioda 2009, p.
  66).
- **If a strong stack, a weak stack that is its own image and a single brane lie on three different places of a round
  trip with one full turn that a mirror carries into itself, and the single brane does not lie on the place of the
  strong stack's image, they carry at most three families, however many places there are.** The items above fixed the
  number of places, or left nothing in an equation to adjust. Here neither is asked. The places close up exactly in one
  full turn, and the mirror that gives every stack its image also carries the whole round trip into itself, run
  backwards. What lies on the other places is left open. Then at most three families fit
  (`SMAnchor.one_turn_with_mirror_at_most_three`), and one, two and three do (`SMAnchor.one_turn_with_mirror_occurs`).
  This is a limit from above. A limit from below is known: the mixing of the quarks can tell matter from antimatter only
  if there are at least three families (Kobayashi and Maskawa 1973; `SMAnchor.matter_differs_iff`), and that it does has
  been measured. Both together leave exactly three (`SMAnchor.one_turn_mirror_and_mixing_iff`). This does not explain
  three families. The answer was known when the question was asked, and the three stacks are put in. One full turn, the
  mirror of the round trip and the place of the single brane are choices, and nothing here says why any of them should
  hold. If one of them is dropped, five families fit (`SMAnchor.five_families_without_a_demand`). There is also a price,
  and only three families have to pay it. Either the strong stack lies on the place of its own image with the opposite
  charge, like branes on top of antibranes. In string theory such a pair is unstable (Sen 1998). Or all down antiquarks
  are strings between the strong stack and its image. Then the charge of the strong stack forbids the down-type quarks a
  mass from a Higgs field, and only effects that break this charge could give them one. Wijnholt (2007, p. 6) calls such
  models "problematic at the level of interactions" and sets them aside. This second possibility comes in two ways, and
  in one of them the single brane lies on the place of its own image with the opposite charge. For one family and for
  two there are examples without either flaw. Where the strong stack or the single brane lies on the place of its own
  image, it or the weak stack also has three times a simple charge. If all three stacks have simple charges, only the
  other of these two ways is left, so that no down-type quark gets such a mass
  (`SMAnchor.three_families_with_simple_charges`). With simple charges the number of families is odd, whatever else
  holds, and if besides no arrows run between the strong stack and its image, so that every down antiquark can take part
  in such a mass, there is just one family (`SMAnchor.simple_charges_odd_families`). No mass and no strength of a force
  follows from any of this.
- **If besides the strong stack has to lie apart from its image, on another place and with no strings between the two,
  such a round trip leaves one or two families if it makes one full turn, and one, two, three, four, six or twelve if it
  makes at most two.** The last item named the price that three families pay on a trip with one full turn. Here this
  price is ruled out, and with one full turn three families are ruled out with it. But nothing here speaks for one full
  turn rather than two. In F-theory, one version of string theory, a hidden space closes up into a sphere when the
  strengths add up to `24`, which is two full turns (Vafa 1996, pp. 3 and 4). With two full turns three families fit
  without the price, and so do one, two, four, six and twelve (`SMAnchor.families_apart_from_image_iff`,
  `SMAnchor.two_turns_with_mirror_occurs`). So these demands do not single out three. For any number of full turns there
  is a limit, at most 8.5 families for each of them (`SMAnchor.families_limited_by_turns`). One thing was noticed after
  the sets had been listed: a trip with two full turns has at least eight places, and with exactly eight it has three
  families (`SMAnchor.fewest_places_apart_from_image`). The charges of one such set, up to signs, were in this library
  before (`SMAnchor.mirrored_three_families_alone`). Its three stacks are those of the minimal quiver Standard Model
  (Berenstein and Pinansky 2007), where nothing has to close up. This is no prediction. The answer was known, to ask for
  the fewest places is one more choice, and with one full turn this choice means two families. There is also a weak
  point: with eight places the strong or the weak stack has three times a simple charge. If all three stacks have simple
  charges and no strings run between the strong stack and its image, there is just one family, whatever else holds
  (`SMAnchor.simple_charges_odd_families`). No mass and no strength of a force follows from any of this.
- **Let a round trip with one full turn, which a mirror carries into itself, hold one weak stack that is its own image,
  one single brane that brings the leptons and any number of strong stacks, all with simple charges and on places of
  their own that hold no image of a strong stack. If every strong stack carries families and lies apart from its image,
  there are at most three strong stacks, with exactly one family each.** The last item ruled out three families on one
  full turn, if the strong stack lies apart from its image. One strong stack for each family is a way around this. Three
  families then fit on one full turn and four do not. No strong stack lies on its opposite, no charge forbids a quark or
  an electron its mass from a Higgs field, and no stack needs more than a simple charge
  (`SMAnchor.strong_stacks_limited_by_turns`, `SMAnchor.three_strong_stacks_on_one_turn`). But there is a new price:
  such a theory has one strong force for each family, and we know only one. Theories of this kind are in print. Agrawal
  and Howe (2018) give each family of quarks a strong force of its own and add fields that merge the three, to explain
  why the strong force treats matter and antimatter alike. Here nothing says what merges them. Three is not singled out
  either. One and two families fit as well. With at most two full turns every number from one to eight fits, and so do
  twelve and sixteen (`SMAnchor.families_on_several_strong_stacks_iff`). And if the leptons sit on a fourth brane of
  each strong stack instead, as a fourth colour, four families fit on one full turn
  (`SMAnchor.four_families_with_leptons_as_a_fourth_colour`). As long as the strong forces are not merged, the quarks of
  different strong stacks do not mix, because a mass term that keeps the charges of all stacks joins a quark and an
  antiquark of the same strong stack (`SMAnchor.quark_masses_keep_the_strong_stack`). For electrons and neutrinos these
  charges set no such limit. In nature quarks mix little and neutrinos much (Particle Data Group 2025, reviews 12 and
  14). This was known before the question was asked, so it is no prediction. The number of families was known too, and
  the mirror, the one full turn and the simple charges are choices. No mass and no strength of a force follows from any
  of this.
- **Let all stacks sit at one point of a hidden space of a known kind, with simple charges only: any number of strong
  stacks with three colours, each with whole families of quarks, one weak stack, and single branes that bring all
  leptons, two of them, or one if there is a mirror. Let all charges balance, and let a mirror, if there is one, keep
  the weak stack and carry every strong stack to another place, which holds no other stack, with no strings between the
  two. As far as the charges go, at most three families then fit with a mirror. If every place holds a stack, two or
  three fit, with or without a mirror, and if the strong stacks also lie side by side, exactly three.** In the last item
  the one full turn was a choice. Here it follows. The papers read for this describe points of a hidden space to which a
  small surface has shrunk. Such a point has at most eleven places for stacks, and with a mirror everything on them also
  fits on a trip with one full turn (`SMAnchor.point_fits_on_one_turn`). Most of the limit can then be counted. Every
  strong stack needs two places, for itself and for its image, the single brane needs two as well and the weak stack
  one. So there are at most four strong stacks, and four would need all eleven places, which does not work out
  (`SMAnchor.strong_stacks_at_one_point`). One, two and three families all occur if places may be empty. If every place
  holds a stack, no mirror is needed, and the number of colours can be left open as well. With at least two colours,
  three families then come with three colours, two with three or four, and eight with two
  (`SMAnchor.families_and_colours_filling_a_point_iff`). If the strong stacks have to lie side by side, so that no other
  stack comes between two of them, only three families with three colours are left. This explains neither number. The
  strings of one family are put in, both numbers were known beforehand, and the demand that the strong stacks lie side
  by side was added after the lists were known. The place of the leptons matters too. As a fourth colour they leave
  three or four families, if there is a mirror, every place holds a stack and the single brane is not its own image
  (`SMAnchor.fourth_colour_filling_a_point_with_mirror`), and again exactly three if the strong stacks lie side by side.
  As one more colour without a mirror, with at least two colours and a stack on every place, they leave only eight, and
  never side by side (`SMAnchor.further_colour_filling_a_point`). If neither a mirror nor a stack on every place is
  asked for, four families fit (`SMAnchor.four_families_at_one_point_without_mirror`). A single strong stack at such a
  point, with a mirror, carries one family or three, and three only at the price named above, that no down-type quark
  can get a mass from a Higgs field (`SMAnchor.one_strong_stack_at_one_point`). That few families fit at one point is
  known. For the toric points, which come up again in a later item, the limit is three in their toric descriptions, with
  one exception, but there all families share one strong force. Here the price of the last item stays: every family has
  a strong force of its own, and nothing says what merges these forces into one. Hidden directions have never been seen,
  and nothing here shows that nature has such a point. No mass and no strength of a force follows from any of this. And
  all of it looks at the charges only. Of the sets with a stack on every place and at least two colours, all but one
  kind could not stay together at one point, as the next item says.
- **Stacks at one point of a hidden space also have to be able to stay there together. Here this means two things. A
  brane that is free to leave splits there into at least one brane at every place. And on the way from any place once
  round all others, the arrows between it and them change their direction at most once. Let all charges be simple, and
  let a mirror carry the places into each other and keep the weak stack and no other place. Then exactly three arrows
  end on the weak stack, each counted with the number of branes into which the free brane splits at its start.** Both
  demands come from papers on branes at a point to which a small surface has shrunk. The first is assumed there, because
  a place without a brane would have no force of its own. The second follows there if no string pulls branes at two
  different places together. The limit for families follows at once. Every family of quarks needs at least one of the
  three arrows. If its leptons are a fourth colour, they come along on the same arrow, and at most three families fit.
  If the leptons come from other places, they need at least one more arrow for each family, and only one family fits
  (`SMAnchor.families_staying_together_at_one_point`). So fewer sets are left than in the last item, where only the
  charges counted. If a stack sits on every place and there are at least two colours, only one kind of all the sets
  there is left. It has three families, a mirror and the leptons as a fourth colour
  (`SMAnchor.families_filling_a_point_and_staying_together_iff`, `SMAnchor.filled_without_mirror_staying_together_iff`).
  The families then use up all three arrows. So no Higgs field shows up among the strings at the point, as far as this
  count can tell, because two strings of opposite directions cancel in it. The limit needs the mirror, and it needs the
  weak stack alone on it. Without a mirror, and with places that stay empty, four, five and six families can stay
  together (`SMAnchor.more_families_staying_together_without_mirror`), and with a mirror four can if the single brane is
  its own image too, also with a stack on every place, a case that the last item leaves out
  (`SMAnchor.four_families_staying_together_with_mirror`). None of this explains three families. The mirror, the weak
  stack on it, the three colours and the strings of one family are put in, one and two families can stay together as
  well if places are empty, and three was known beforehand. That one point can hold three families is known too. At the
  simplest such point they come from the three complex directions of the hidden space (Aldazabal, Ibáñez, Quevedo and
  Uranga 2000). There all families share one strong force. In all examples here every family has its own, and nothing
  says what merges them. Hidden directions have never been seen, and no mass and no strength of a force follows.
- **Take three families with the leptons as a fourth colour, each with a strong stack of its own. If all strong stacks
  bind into one, and the branes of the leptons bind with the single brane, the charges add up, and three stacks with one
  strong force and three families are left. That they bind is assumed, not shown.** No family is lost, and none is won
  (`SMAnchor.bound_stacks_carry_all_families`). So from stacks that can stay together and fill one point with a mirror
  that keeps the weak stack and no other place, as in the last item, exactly three families come with one strong force,
  and one, two or three if places may be empty (`SMAnchor.families_on_bound_stacks_iff`). The three stacks that arise
  for three families are those of the minimal quiver of Berenstein and Pinansky (2006). Their strong stack has three
  times a simple charge, which was a weak point of that set. It can now be read as three strong stacks with simple
  charges that have bound, and every set of three stacks of this kind can be read in this way
  (`SMAnchor.three_stacks_are_bound_stacks`). Binding equal branes to get three families from one is known as well
  (Wijnholt 2009, pp. 22 to 24). There it takes a superpotential with terms of order four and eight that are tuned for
  it. Three was known beforehand, and no mass and no strength of a force follows.
- **The point with the fewest places gives three families, with a mirror and without, if as few branes lie there as
  possible and if some matter still has to stay massless. With a mirror the force is `SU(5)`. Without one, and if the
  places look alike, the forces are three copies of `SU(3)`. As they stand, neither set is our world.** No number of our
  world is put in here, not three colours, not the strings of one family and not the number of families. Every quark and
  lepton that we know would be massless if the Higgs field did not break the weak force. The rule asks for matter of
  this kind, for as few places as possible in the sense of `SMAnchor.StayTogether`, and for as few branes as possible
  (`SMAnchor.fewest_branes_with_lasting_matter_iff`, `SMAnchor.fewest_branes_without_mirror_iff`). As for all branes at
  a point, the strings on every stack have to balance. The two answers do not depend on the kind of the strings, and
  places may be empty. If the stack of five is then split into two parts with as few force carriers as possible, it
  leaves the group of the Standard Model, `S(U(3) × U(2))`, with three families and no other matter
  (`SMAnchor.three_families_on_three_places`). So this rule goes one step further than the yardstick rule above,
  "smallest matter, then fewest force carriers", which gives one family. The three copies of `SU(3)` contain the forces
  of the Standard Model too. Under these the matter is three families and further fields that can all get a mass, among
  them three pairs of fields like those of the Higgs field (`SMAnchor.three_families_without_mirror`). It is no anchor
  all the same. First, the results were known beforehand. The set with `SU(5)` is in print since 1998 (Lykken, Poppitz
  and Trivedi), and Banks (2010, p. 49) names the other one. There are three families because the hidden space has three
  complex directions that look alike. Second, the rule was put together afterwards, and each step is a choice: a mirror
  or places that look alike, as few places and branes as possible, matter that has to stay massless, and the split of
  the five into two parts and not more. With more parts fewer force carriers would be left, for example eight for two,
  two and one. In the three copies of `SU(3)` the place of the forces of the Standard Model is chosen by hand too. If
  the three places need not look alike, eight branes are enough, for example with `SU(4) × SU(2) × SU(2)` and three
  families (by hand, not formalised). Third, where the two sets can be tested they fail. The set with `SU(5)` has no
  Higgs field, so nothing splits `SU(5)` and nothing gives masses, and it has a coupling that violates baryon and lepton
  number (Lykken, Poppitz and Trivedi 1999, p. 11). Such a coupling lets protons decay unless something suppresses it
  (textbook). In the other set the couplings are antisymmetric in the three families (Aldazabal, Ibáñez, Quevedo and
  Uranga 2000, pp. 52 and 53). So one up-type quark has no mass and the two others are equally heavy. At related points
  the couplings get a phase, and then the heaviest mass is exactly the sum of the two others
  (`SMAnchor.heaviest_mass_is_the_sum`). So the heaviest quark would be at most twice as heavy as the next one, while in
  our world the top quark is more than a hundred times heavier than the charm quark. With such a phase and a tilted
  hidden space, whose three directions mix, other patterns are possible (p. 53). No strength of a force that fits
  follows either: with a single strength at high energies, as in `SU(5)`, the measured ones are missed unless further
  light particles exist (textbook). At the point with a mirror the set with `SU(5)` has a partner with ten branes, two
  on the stack and six on the kept place, whose charges come in opposite pairs. García-Etxebarria, Heidenreich and Wrase
  (2013) give evidence that the two are one theory, seen from the electric and from the magnetic side. The numbers of
  force carriers and of matter fields agree, and they do so only for partners of this kind
  (`SMAnchor.equal_numbers_on_three_places_iff`). Hidden directions have never been seen.
- **Take stacks of branes with strings between them as the only matter, and with light. Let neither light nor the forces
  `SU(n)` have an anomaly, and let the forces `SU(n)` alone keep some matter massless. Of these sets, those with the
  fewest branes and then the fewest matter fields carry exactly one family of the Standard Model or its mirror image.
  This is no anchor: the rule was put together after the answer was known, and our world has three families.** No number
  of our world is put in here, not three colours, not the hypercharges, not the lock and not the number of families
  (`SMAnchor.one_family_is_the_smallest_iff`, `SMAnchor.strings_of_families_with_light`,
  `SMAnchor.families_with_light_are_locked`). Counting the force carriers in place of the branes gives the same
  (`SMAnchor.one_family_has_the_fewest_carriers_iff`). The ranks have a plain reason. A string can feel two forces at
  once, and for matter that has to stay massless one of them must tell a brane from its opposite, which `SU(n)` does for
  `n ≥ 3` only, and the other must exist, which takes `n ≥ 2` (`SMAnchor.matter_lasts_iff`). A single brane is then
  needed for the anomaly of the strong force, and light needs one more. The output is that of the yardstick rule above,
  "smallest matter, then fewest force carriers": the group of the Standard Model with its lock, and one family. Like
  that rule it uses no arithmetic. So it is one more yardstick: a rule from arithmetic that yields only this does no
  better. It is no anchor for several reasons. The first is that one family is not three. Any number of families meets
  the demands (`SMAnchor.families_with_light_pass`), and the smallest set has no Higgs field and no right-handed
  neutrino. The second is that each demand is a choice, and that the answer changes with it. If the matter fields are
  counted before the branes, a set with fourteen fields on eight branes comes first, in which light acts only on the
  antiquarks (`SMAnchor.fourteen_fields_on_eight_branes`). The next item shuts it out by one more demand. It also comes
  first if only those force carriers are counted that no anomaly makes heavy, because then further single branes cost
  nothing (by hand). If light counts among the forces that keep matter massless, three single branes are enough, without
  a strong and without a weak force (`SMAnchor.light_alone_keeps_matter_massless`). With a mirror four branes are
  enough, three on one stack and one alone (by hand, not formalised). The third is that no strength of a force, no mass
  and nothing that could be tested follows. No source was found that says this for the smallest set of stacks.
- **Take stacks of branes with strings between them as the only matter, and with light that acts on all of it. Let
  neither light nor the forces `SU(n)` have an anomaly, and let the forces `SU(n)` alone keep some matter massless. Then
  only the matter fields need counting: the sets with the fewest are exactly those whose matter is one family of the
  Standard Model or its mirror image. This is no anchor: the rule was put together after the answer was known, and our
  world has three families.** Neither the branes nor the forces are counted here
  (`SMAnchor.one_family_is_the_smallest_matter_iff`). The charges come from number theory: the anomaly of light by
  itself becomes an equation between three cubes, and Fermat's last theorem for cubes leaves only the hypercharges. N.
  Lohitsiri and D. Tong found this for one family that is put in, see `SMAnchor.hypercharge_unique_rat`. So number
  theory fixes the charges here, but not the forces and not the number of families. And it is needed only because it is
  not asked that light has no anomaly together with gravity. If that is asked as well, as is usual, simple algebra gives
  the same charges (by hand). That light acts on all matter is one more choice. Hypercharge does so in a family without
  a right-handed neutrino, but the light that we see does not act on neutrinos. Without this demand fourteen fields are
  enough, and no set has fewer (`SMAnchor.fourteen_fields_on_eight_branes`,
  `SMAnchor.lasting_matter_needs_fourteen_fields`). The strings are not needed for this rule. Whatever the other forces
  and the kinds of matter are, fewer than fifteen fields are never enough if light acts on all of them, and with fifteen
  the matter is one family or its mirror image, as long as no second force of the kind of light counts among those that
  keep matter massless (by hand, not formalised). The matter of `SU(5)` has fifteen fields too, but no light without an
  anomaly acts on it. If the forces of the Standard Model are put in, much of this is known. The smallest matter on
  which all of them act, with no anomaly and no mass term, is the set with fourteen fields (Froggatt, Smith and Nielsen
  1996, `SMAnchor.weyl_ge_fourteen`), or one with twelve if the weak doublets may be odd in number (Herms and Ruhdorfer
  2024, p. 3). In both, hypercharge does not act on the left-handed quarks. A lecture of 2007 names the set with twelve
  fields as the simplest matter for these forces and one family as the next to simplest (R. Barbieri, p. 54). It does
  not mention the set with fourteen. Frampton and Mohapatra (1994) put in the strong force and hypercharge, ask among
  other things that no field has the hypercharge zero, and find fifteen as the smallest number. No source was found that
  says it without putting in the strong force.
- **Take stacks of branes with light, with strings between them as the only matter, such that neither light nor the
  forces `SU(n)` have an anomaly and the forces `SU(n)` alone keep some matter massless, and let them lie on places that
  close up exactly. The sets with the fewest places and branes and then the fewest matter fields carry three families of
  the Standard Model or of its mirror image. If the places are not counted and may be empty, the smallest sets carry one
  family. So this does not derive the three families of our world.** With four places and seven branes, the fewest of
  both, the sets with the fewest matter fields carry, besides the three families, three pairs of fields like those of
  the Higgs field (`SMAnchor.smallest_closing_set_with_light_iff`). Without light the fewest are four places and six
  branes, and one place is empty. Of these sets, those with the fewest matter fields carry three copies of the quark
  fields, or of their mirror image, and three weak doublets. That is all that the strong or the weak force acts on in
  three families (`SMAnchor.smallest_closing_set_iff`). Compared with the items above on pieces that close up exactly,
  less is put in. The ranks come out, the hypercharges come out, places may be empty, and in place of a balance of all
  charges only the anomalies are asked for. But that four pieces that close up carry families only in threes was known
  from those items, and the closing was chosen knowing it. And it is the count of the places that decides, or in its
  place the demand that no place is empty (`SMAnchor.smallest_closing_set_with_every_place_filled_iff`). With further
  places that hold no branes, any number of families closes up on seven branes
  (`SMAnchor.families_close_with_empty_places`), and if only branes and matter fields are counted, one family is the
  smallest set that closes up (`SMAnchor.smallest_closing_set_with_free_places_iff`). Nothing says that nature closes
  up, that it counts places or that it fills them. The weaker demand on the charges was put in after the stricter one
  had been tried. With it there is a second kind of three families, in which the charges of all branes do not add up to
  zero. The same holds for the sets with six branes. In a closed hidden space something else would have to carry the
  rest. Sets with four places, seven branes and `165` matter fields are left out only because they have more fields
  (`SMAnchor.families_with_light_close`). If the number of weak doublets could be odd, a set with `54` fields would come
  before the three families (by program, not formalised). As they stand, the sets are not our world. Nobody has seen
  three pairs of Higgs-like doublets. How they and the quarks and leptons get their masses is not asked here, and no
  strength of a force follows.
- **Take stacks of branes with strings between them as the only matter, and let the weak force have no anomaly. Put in
  five plain facts about our world: a single Higgs field that feels light gives all charged matter its mass, there is a
  neutrino, everything free has a whole charge, the strong force tells a colour from its opposite, and the mixing of the
  quarks can tell matter from antimatter. Then the smallest matter is exactly three families of the Standard Model or of
  its mirror image. This is no anchor: that mixing needs three families is known since 1973, and the facts were chosen
  after the answer was known.** (`SMAnchor.three_families_are_the_smallest_matter_iff`) No number of our world is put
  in, except that there is one Higgs field and one light. That the weak force has two branes
  (`SMAnchor.higgs_stack_has_two_branes`) and the strong force three comes out, and so do all charges. It is also no
  part of the demands that leptons come in families, or that there are as many of these as families of quarks. This is
  so in the smallest sets for one, two or three families of quarks (`SMAnchor.families_are_the_smallest_matter_iff`) and
  for no larger number (`SMAnchor.whole_families_are_the_smallest_iff`). From four on, one doublet with the charges `−1`
  and `−2` and its partners is less than three doublets of leptons with theirs and does the same for the anomaly. With
  three families of quarks this would leave no neutrino. So three is the largest number of families that are the
  smallest matter in this sense, and the smallest number for which mixing can tell matter from antimatter. That is no
  second reason for three, because the other facts about our world go into it, and it was noticed only when the proof
  was written. There are four reasons why this is no anchor. First, the three comes from the theorem of M. Kobayashi and
  T. Maskawa and from "as few as possible", and a review of 2002 already calls the Standard Model with three families
  the minimal model in which the laws themselves tell matter from antimatter. Second, five facts are taken from our
  world. Each of them is needed (`SMAnchor.each_feature_is_needed`), and if in place of the last one only at least one
  family of quarks is asked for, a single family is the smallest. Third, the Higgs field is put in, it is not counted,
  and only masses from couplings with this one field count. If two strings with opposite charges may have a mass of
  their own, `41` matter fields are enough (by program, not formalised). If the ends of the strings on each stack are
  conserved, the two kinds of quarks need two Higgs fields (by hand, not formalised). Fourth, no number theory is behind
  the rule, and no strength of a force and no mass follows.
- **Neutrinos have small masses. If the one Higgs field is to give a mass to at least two of them as well, by couplings
  with partners that feel none of the forces, the smallest matter with the five facts about our world named in the item
  before this one is three families of the Standard Model or of its mirror image and two such partners. Then one
  neutrino gets no mass from these couplings, whatever their strengths are.**
  (`SMAnchor.matter_with_neutrino_masses_iff`, `SMAnchor.one_neutrino_has_no_mass`) The two partners are what is often
  called right-handed neutrinos. That two of them leave one neutrino without a mass is no new result. P. H. Frampton, S.
  L. Glashow and T. Yanagida wrote such a model down in 2002, and the number two is put in here, because two different
  gaps between the masses of neutrinos are measured. What is added here is that the rest of the matter and this zero
  come from the same demand for as few matter fields as possible. A mass of the lightest neutrino could contradict it.
  With the measured gaps the sum of the three masses would have to be about `0.059` or about `0.099` electronvolts,
  depending on their order. Limits from the sky lie between about `0.05` and `0.14` electronvolts, depending on the data
  and on what is assumed about the universe. The strictest one lies below `0.059`, which is less than the measured gaps
  allow for any masses, and its authors put this down to the method. Some others allow `0.059` but not `0.099`, and the
  weakest allow both. So they neither confirm this nor rule it out. The statement is about the table of masses. Quantum
  corrections can still give this neutrino a mass, in the Standard Model of about `10⁻¹³` electronvolts. It also holds
  only if neutrinos get their masses in this way, and not from couplings that contain the Higgs field twice and need no
  partner, and only if nature took as few matter fields as possible. No reason for this is known. So this is no anchor
  either, but it is a statement of this rule that can fail.
- **Put in one more fact, that there is dark matter, and take it to be a matter field that feels none of the forces and
  has no coupling with the Higgs field. Then the smallest matter of the item before this one gets one more such field
  and nothing else, and one neutrino still gets no mass from the couplings with the Higgs field.**
  (`SMAnchor.smallest_matter_with_dark_matter_iff`, `SMAnchor.one_neutrino_has_no_mass_beside_dark_matter`) What dark
  matter is made of is not known. That it is a field of this kind is a choice, and so is the count of one such field.
  The matter that comes out is that of models in print. T. Asaka, S. Blanchet and M. Shaposhnikov take three
  right-handed neutrinos, of which one is the dark matter with a very small coupling, and find a mass of less than about
  `10⁻⁵` electronvolts for the lightest neutrino (2005). L. Boyle, K. Finn and N. Turok give this one no coupling at all
  and find zero (2018). A mass of the lightest neutrino larger than the tiny one that quantum corrections can give, or a
  particle of the dark matter that feels the weak force, would contradict this rule, the first of them only if neutrinos
  get their masses in this way. No reason is known why nature should take as few matter fields as possible. The dark
  matter does not help to fix the number of families. The demand that gives three is about the mixing of the quarks.
  That matter won over antimatter after the Big Bang would not do in its place, because with two heavy partners of the
  neutrinos this can happen with a single family as well (by hand, not formalised). So this is no anchor either.
- **If the three neutrinos get their masses from the Higgs field and two heavy partners, as in the smallest matter named
  above, and if they are their own antiparticles, then a decay of nuclei happens that nobody has seen yet, and the
  number that sets how often lies in one of two windows.** (`SMAnchor.two_partners_leave_two_windows`,
  `SMAnchor.three_masses_leave_no_gap`) In this decay two neutrons turn into two protons and two electrons, and no
  neutrino comes out. How often it happens depends on the nucleus and on what is called the effective mass of the
  electron's neutrino. With the best measured values this mass lies between about `1.5` and `3.7` thousandths of an
  electronvolt if the first neutrino has no mass, and between about `18` and `48` if the third one has none (Xing and
  Zhao 2020). The proof puts in wider ranges and finds `0.7` to `4.5` and `12` to `51`. If all three have a mass, every
  value from `0` to `19` is possible. So it is the missing mass that leaves a gap. The strictest limit so far lies
  between `28` and `122`, depending on the calculation for the nucleus. So nothing contradicts the windows now. A
  planned detector with a tonne of germanium aims at `9` to `21`. That reaches into the upper window or covers it, but
  not the lower one. A decay with an effective mass clearly between `4.5` and `12`, or above `51`, would contradict this
  way of getting masses, if nothing else causes the decay. A measured rate gives the effective mass only up to a factor
  of about two to three, because the calculations for the nucleus differ that much. A value inside a window would fit,
  but it would not confirm anything, because three neutrinos with masses can give it too. If the partners have no masses
  of their own, the neutrinos are not their own antiparticles, and the decay does not happen. All of this is known for
  models with two partners, and the number two is put in because two gaps are measured. So this is one more statement of
  the rule "as few matter fields as possible" that can fail. It is no anchor: nothing has been tested yet, and apart
  from the one mass that is zero, the masses come from the measured gaps and not from the rule.
- **Take stacks of branes with strings between them as the only matter, any number of lights, and any number of Higgs
  fields that all end on one and the same stack. Ask for a few plain facts about our world and count everything: matter
  fields, force carriers and Higgs components. As long as a matter field counts no more than a force carrier, the
  smallest world is the Standard Model with three families, one Higgs field and one light, or its mirror image. This is
  no anchor: the facts were chosen knowing the answer, and that mixing needs three families is known since 1973.**
  (`SMAnchor.smallest_world_iff`, `SMAnchor.least_numbers_of_a_world`) In the item on the smallest matter it was put in
  that there is one Higgs field and one light, and only the matter was counted. Here both come out. If nothing is asked
  about the masses of the neutrinos and about dark matter, no number of our world is put in any more. The facts are
  still a choice. One of them is that some carriers of the force of that stack feel the light that is left over, as the
  `W` particles do. That all Higgs fields end on the same stack is one more choice. These choices leave out some worlds
  with fewer particles (by hand, not formalised). Matter and antimatter have to differ through the mixing of the quarks
  by the force of that stack, as has been measured. If any difference between them were enough, two families and two
  Higgs fields would do (T. D. Lee 1973, as quoted by G. C. Branco, arXiv hep-ph/0205075, p. 7). So would two families,
  two Higgs fields and a second light that acts differently on the two families. Higgs fields that end on two stacks are
  not covered. With them the matter off that stack can have a weak force of its own, as in left-right models. Its mixing
  brings further phases, and two families can be enough there too. As before, only masses from Higgs fields count. If
  two strings with opposite charges may have a mass of their own, `41` matter fields are enough (by program, not
  formalised). If the Higgs fields end on a stack of four branes, a single family of quarks can be enough, and the
  matter can have fewer fields than `45`. Such a world has at least `24` force carriers in place of twelve, so it is
  larger unless a matter field counts more than a force carrier. A second Higgs field or a further force carrier would
  show that our world is not the smallest in this sense. None has been found, but no reason is known why nature should
  take the smallest world. No strength of a force and no mass follows. One way to weigh the kinds against each other is
  that of a gas hotter than all masses, in which a matter field counts `7/4` and a force carrier and a Higgs component
  `2` each. Cosmology uses this count for the hot early universe, and for the Standard Model it is `106.75`. With the
  facts above no world has less (`SMAnchor.hot_universe_count_iff`).
- **Take twelve branes that go round exactly once and ask how small a light can be. The smallest size is `1/30`, and the
  only stacks that reach it have three, two and five branes. The other strings of the grid then have the hypercharges of
  quarks and leptons, of one further kind of field and of their mirror images. This is no anchor: the stack of five has
  a force that nobody has seen, quarks and leptons come in five and ten copies and not in three, every field has its
  mirror image, and the link was found by looking at a table.** (`SMAnchor.smallest_light_iff`) A light can be described
  here by a point that lies on all curves of a family of curves, and its size is the usual one for points of curves.
  That `1/30` is the smallest is a theorem of K. Oguiso and T. Shioda (1991). So the three and the two of the strong and
  the weak force come out of "as small as possible" here, and the lock of six comes with them
  (`SMAnchor.lock_of_the_smallest_light`). Three and two also come out in the items on the smallest matter, by other
  demands. The further kind of field has the charges of the `X` and `Y` particles of grand unification with the group
  `SU(5)`. That this group and with it the hypercharges of a family fit into `E₈` is long known. In this grid every
  field has its mirror image, so nothing keeps quarks and leptons from being heavy; further hidden directions can take
  mirror images away (known, not treated here). No strength of a force and no mass follows. That the branes go round
  exactly once and that the light is as small as possible are choices. Twelve such branes are only half of what the
  closed sphere of F-theory has. That has twenty-four, which makes two full turns (Vafa 1996, pp. 3 and 4). The smallest
  size is then `11/420`, and the stacks have seven, five, four, three and two branes (K. Nishiyama, as quoted by N. D.
  Elkies, p. 2, with the stacks on p. 14, not formalised). There is a small dictionary in this
  (`SMAnchor.each_field_has_its_multiple`). Of a string its charge `6Y` times the smallest vector is left. So each of
  the first six multiples of the smallest point belongs to one kind of field: the first to the quark doublet, the second
  to the down-type antiquark, the third to the lepton doublet, the fourth to the up-type antiquark, the fifth to the
  further kind and the sixth to the positron, up to mirror images. N. D. Elkies shows that a point has the smallest size
  exactly if its first six multiples are integral points (Theorem 1, not formalised).
- **Ask on the grid `E₈` for the tightest lock between forces and lights, with any number of lights. It has `36`
  elements, and exactly the forces of the Standard Model taken twice have it, each copy with its own hypercharge. This
  is no anchor: nobody has seen a second copy, every quark and every lepton of one copy feels the other one too, every
  field has its mirror image, and the statement was found by looking at the grid.** (`SMAnchor.tightest_lock_iff`) The
  lock consists of those elements of the groups of the forces and of the lights, taken together, that no string of the
  grid feels. In the Standard Model it is the lock of six. With one light it has at most `30` elements, for stacks of
  three, two and five branes, and this is the case of the smallest light. With two lights it has at most `36`, for
  stacks of three, two, three and two, and with more lights at most `24` (`SMAnchor.largest_lock_for_each_number`). So
  "exactly one light" is no longer put in here, but the price is a second copy of the forces. The number `36` is
  `3 · 2 · 3 · 2`, the product of the numbers of branes. The lock is made up of the two locks of six, one for each copy
  (by hand, not formalised). Each copy lies in a group `SU(5)` of its own. That two such groups fit side by side into
  `E₈`, and that all further strings feel both, is long known. One divided by the number of elements of the lock is the
  square of the volume of a cell of the grid that is formed by what is left of the vectors beside the forces
  (`SMAnchor.volume_and_lock`). For one light this is the size of the smallest vector, for two lights the square of an
  area. That it is at least `1/36` for two lights is known too (K. Oguiso and T. Shioda 1991, as quoted by S. Jain
  2009). No number of families, no strength of a force and no mass follows. That the branes go round exactly once and
  that the lock is as tight as possible are choices. The dictionary of multiples of the smallest light ends at six: no
  multiple beyond the sixth belongs to a string, and if the sixth does, then the light has the smallest size
  (`SMAnchor.sixth_multiple_iff`). In other words, among all lights that are the only one left over, hypercharge is the
  one that gives a string the largest charge, six times the smallest (`SMAnchor.charges_end_at_six`). On the smaller
  grids `A₄`, `D₅`, `E₆` and `E₇` the smallest light leaves stacks of three and two branes as well
  (`SMAnchor.smallest_light_on_smaller_grids`). That lies in the shape of these grids: the diagram of the strings that
  span them has one node from which arms of two, one and `n − 4` further nodes start, and without this node stacks of
  three, two and `n − 3` branes are left, where `n` is the number of nodes. But kinds of fields are missing. On `E₇`
  there is no positron, on `E₆` no up-type antiquark either, on `D₅` no lepton doublet either, and on `A₄` only one kind
  of field is left. Only `E₈` has all five kinds of fields of a family.
- **On the grid `E₈` every string has the same size, two, and the forces share it out. Beside the smallest light the
  part that no other force takes is the square of the hypercharge `6Y`, divided by `30`. This is no anchor: it restates
  a list of charges, one share belongs to a force that nobody has seen, and nothing follows about masses, strengths or
  the number of families.** (`SMAnchor.square_rule`) The strong force takes `2/3` from every field with colour, the weak
  force takes `1/2` from every doublet, and the further force of the stack of five takes `4/5` or `6/5` from the fields
  that feel it. The strings of the stacks themselves, which carry these forces, are not meant here: their own stack
  takes the whole two, and their charge `6Y` is zero. For the quark doublet `2 − 2/3 − 1/2 − 4/5 = 1/30` is left, so
  `6Y` is one, up to its sign. The shares leave the sign open, because they are the same for a field and its mirror
  image. The charges under all strings of the stacks fix the string itself, and with it the sign. One can think of
  twelve kinds of fields: with colour or without it, a weak doublet or not, and with none, the smaller or the larger
  share for the further force. For six of them `6Y` comes out whole, namely `1`, `2`, `3`, `4`, `5` and `6`, and exactly
  these six occur. Five of them are the fields of a family. The other one, with the charge `5`, is known from grand
  unification. For the charges that are measured this means that `(6Y)²`, plus `20` for a field with colour, plus `15`
  for a weak doublet, is `36` for the quark doublet, the up-type antiquark and the positron, and `24` for the down-type
  antiquark and the lepton doublet (N. Ardakanian 2026, Proposition 3.1, with both numbers divided by `30`; not
  formalised). In other words, the first three fit into a `10` of the group `SU(5)` and the last two into a `5̄`, which
  is long known. That `6Y` comes out whole is always needed, but it is not always enough. Beside a stack of eight branes
  and one light two kinds of fields would have a whole charge, one of them the charge four and the other the charge
  zero, and do not occur (by program, not formalised). Beside the forces of the Standard Model twice there are two
  hypercharges, and the sum of their squares takes the place of the square (`SMAnchor.two_squares_rule`): of sixteen
  kinds of fields that one can think of thirteen occur, exactly those for which a sum of two squares of whole numbers
  comes out. Here the shares fix only the sum and not each hypercharge: `25` is `25 + 0` for two kinds and `16 + 9` for
  two others. The second statement is about the grid that is formed by what is left of all vectors beside some forces.
  The square of the volume of a cell of this grid is one divided by the number of elements of the lock
  (`SMAnchor.volume_and_lock`). So the tighter the lock, the smaller the cells. The smallest square of a volume is
  `1/36`, and it belongs to the forces of the Standard Model twice and to nothing else (`SMAnchor.smallest_volume_iff`),
  with all limits that were named for the tightest lock. With one light it is `1/30`, with two `1/36`, with three `1/24`
  and with more at least `1/16` (`SMAnchor.smallest_volume_for_each_number`). All these statements were found by looking
  at tables, and they are known in other words. For families of curves over the complex numbers that go round exactly
  once, the sum is the formula for the size of a point, with one number for each value at which the curve pinches, and
  the other statement is the formula for the volume of the grid of all points, where points that differ by a point of
  finite order count as one. In string theory such a sum stands in the condition that a string has no mass, and other
  properties of the string can take a part of it there.
- **A constant field on the five branes beside the smallest light of the grid `E₈` leaves whole families of quarks and
  leptons, in any number, if mirror images are subtracted. If the field balances by itself and there is no mirror
  matter, there are no families or at least three, but only if the hidden space has no twist that swaps branes. This is
  no anchor: the demands were chosen with the answer in view, every number from three on is possible, the simplest
  couplings give wrong masses, the field does not stay as it is without help, and nothing follows about strengths.**
  (`SMAnchor.families_from_a_field`, `SMAnchor.no_mirror_needs_three`) Beside the smallest light two things had stayed
  that nobody has seen, the force of a stack of five branes and a mirror image of every field. String theory has long
  known what can be done about it: the hidden space uses up the stack of five. A field lives on these branes in the
  hidden directions. It treats a string and its mirror image differently, and if it fills the whole stack, the force of
  the stack is gone. What is left are whole families, if mirror images are subtracted. The further kind of field with
  the charge `6Y = 5` does not feel the field and has as many copies as mirror images. It is heavy only if the smallest
  light itself is switched on in the hidden directions as well, as a constant background without steps, so that it stays
  a light and changes no number of copies. Without that this kind even carries a force, and together with our forces it
  makes the larger force `SU(5)` (textbook, not formalised). The field can be chosen freely, and with it the number of
  families, which can also be zero. Two demands cut this down. First, the field balances by itself, so that nothing else
  has to make up for it, such as the bending of the hidden space, a field in a second copy of `E₈` or further branes.
  Second, there is no mirror matter, not even for a single string. Builders of such models ask for the second one too,
  because otherwise particles are left that nobody has seen. If the hidden space is a torus, a box in six directions
  whose opposite sides are glued together, the two demands together rule out one and two families. Each of them alone
  rules out no number. The factor three behind this has a plain reason (`SMAnchor.hidden_lights_need_three`). Each of
  the five branes gives a label. A quark pair carries one label, a lepton pair carries two, and four lights tell the
  labels apart. Each of these lights could have an anomaly with the weak force. In it a quark pair counts three times,
  because it comes in three colours. If the field balances by itself, these anomalies vanish
  (`SMAnchor.balance_leaves_no_anomaly`). If there is no mirror matter as well, no label can hold more than a third of
  the quark pairs. If the field does not balance, something else can cancel the anomalies, and the bound is lost. The
  colours alone do not give the bound. The five labels, two of them on each lepton pair, are needed as well, and nothing
  here explains why there are three families. If there are exactly three, only one pattern is left
  (`SMAnchor.three_families_pattern`). Their quark pairs carry three different labels, and all three lepton pairs carry
  the two others. It is known that such a pattern goes well with the small mixing of quarks and the large mixing of
  leptons. But these facts were known beforehand, so this is no forecast. The masses of the up-type quarks come out
  wrong at first. A Higgs field can tie a quark pair to an up-type antiquark only if the two carry different labels
  (`SMAnchor.coupling_needs_two_labels`). If it does so with the same strength the other way round, the heaviest up-type
  quark is as heavy as the two others together (`SMAnchor.zero_diagonal_masses`). In nature it is far heavier. If a
  field that balances by itself runs along three fixed pairs of directions, the number of families is even, and without
  mirror matter there are none or at least four (`SMAnchor.even_along_three_pairs`). On a curved hidden space the bound
  holds as well if the field takes up exactly half of the bending (`SMAnchor.half_bending_needs_three`). In the string
  theory with two copies of `E₈` this is so, for example, if both copies take the same share and there are no further
  branes. There are more limits. The demand of no mirror matter was added after it had been seen that it favours three.
  It makes no difference to the bound if a field of constant strength mixes some of the five branes on a torus
  (`SMAnchor.mixed_branes_need_three`). Fields that mix branes and change their strength from place to place are not
  covered, and neither are fields that mix branes on curved spaces. The torus also must not have a twist. It can be
  divided by two reflections, each together with a move by half a side in some directions, so that no point stays in its
  place and going round swaps four of the five branes. Then every number of families is possible, also one and two
  (`SMAnchor.twisted_box_holds_families`). A constant field that balances by itself and is not zero does not stay as it
  is on a torus, whatever the shape of the torus. Some string always feels it more strongly in one plane than in the two
  others together (`SMAnchor.balanced_field_unstable`), and by a textbook formula the squared mass of its lightest state
  is then negative. There is one way out: a further constant background without steps, which can make a string heavy if
  it does not feel the field in all six directions. For every whole number `n ≥ 1` there is a field with `4n` families
  for which this works (`SMAnchor.twisted_box_holds_families`): by the same formula every string then has a positive
  squared mass in its states without spin, except the strings of our strong and our weak force, which stay without mass.
  The quarks and leptons are states of the same strings with spin one half. For them the formula is another one, and
  they stay without mass as well. For odd `n` the two reflections keep the field and the background. So they also work
  on the divided torus, and there `n` families are left, or `2n` if only one of the reflections is used. In this way
  every number of families from one on can be held in place: an odd number with both reflections, twice an odd number
  with one of them, and a multiple of four without any. So the demand that the field stays as it is picks out no number.
  All of this is about small changes only. By a large change a field of this kind could still lose its energy bit by
  bit: it could draw together into ever smaller lumps (Taylor 1997, p. 7, there for one unit of charge on infinite
  branes). On a torus without a twist the demand leaves less. There a search by program among the fields without mirror
  matter that have at most eight families found such ones only with four and with eight families. In all of those that
  it found one of the five labels does not feel the field at all. If such a field balances by itself and leaves no
  mirror matter, the number of families on the torus is a multiple of four (`SMAnchor.multiple_of_four_families`). For
  three families without mirror matter it found only one field at all on such a torus, as far as energies tell fields
  apart, and some strings that feel it in all six directions change it. On the shape of the torus that gives this field
  its least energy all of these run between the five branes and feel none of our forces. If mirror matter is allowed,
  one field with five families can stay as well. The textbook formulas, the number of families on the divided torus and
  what the program found are not formalised. On one known curved space the program finds stable fields with the half
  share and without mirror matter, but they leave sixteen families. That whole families are left at all has nothing to
  do with the hidden space: the anomalies of our own forces ask for it (`SMAnchor.anomalies_leave_whole_families`).
- **Where the group of an orbifold point keeps a supersymmetry, three hidden directions allow at most three families,
  and the three is put in.** In some string models the forces live on branes that sit at the centre of `ℂ³` divided by a
  finite group, and matter is an arrow from one kind of brane to another. A kind is here an irreducible representation
  of the group; other descriptions of the same point can have more like arrows. If the group keeps a supersymmetry, at
  most three like arrows run from one kind to another (`SMAnchor.like_arrows_le`), and among cyclic groups three occur
  only for the one of order three that turns all three directions alike (`SMAnchor.orbifold_families`; Aldazabal,
  Ibáñez, Quevedo and Uranga 2000); without a supersymmetry there can be four. This is an upper limit, not a reason for
  three. At these points it comes from the number of complex hidden directions, which string theory supplies and which
  nobody has seen, and the forces are chosen by hand, as the numbers of branes of each kind. The toric points, a much
  larger class that contains those of the cyclic groups, obey the same limit in their toric descriptions, except for one
  point that has four families in one description and two in another (Krippendorf, Dolan, Maharana and Quevedo 2010, who
  take this as a sign that the three is not due to the three complex directions).
- **The plainest geometry for three families cannot hold the masses of the quarks together with their mixing.** In some
  string models matter sits at fixed points of a hidden space, or where branes cross, and three families are three such
  points that a threefold symmetry moves into each other. If three Higgs fields sit at such points as well, and nothing
  else mixes in, the masses of each kind of quark come from a table `SMAnchor.threeWay p v` (see Source). The mismatch
  of the two tables is `1 − |V_tb|² = |V_ub|² + |V_cb|²`, the share of its changes in which a top quark turns into a
  quark other than the bottom. With the measured `|V_cb| = 0.0418` and `|V_ub| = 0.0037` it is about `0.0018`. The
  bottom quark is about 54 times as heavy as the strange quark. So the squares of the two lighter masses of its kind add
  up to about `1/2900` of the square of its own, and for the top quark's kind this share is smaller still. The quarks
  therefore meet the condition of `SMAnchor.three_way_mixing_gap`, and the mismatch would have to be below `10⁻⁶` or
  above `3/5`. That such tables fail at the mixing was known. Abel and Muñoz (2002) showed it for real numbers and
  small, equal side couplings, to first order, and went on to mix the matter with further fields, which changes the
  tables. Chamoun, Khalil and Lashin (2003) saw it in examples with real Higgs values and expected complex ones to give
  all three angles; for these tables the theorem excludes that. No source was found for the statement about all complex
  values. It closes one construction and not the idea behind it: tables with more Higgs fields, with fields that mix or
  with other numbers of points are not covered. And it does not bear on why there are three families; here the three
  points are put in.
- **Being singled out is not an anchor.** Call an arithmetic condition an *anchor* of the Standard Model if it singles
  the Standard Model out, is canonical, and takes no input from the Standard Model. Any finite data, such as the
  Standard Model's charges or its parameters measured to finite precision, are exactly the rational solutions of some
  polynomial equation (`SMAnchor.data_zero_set`). So a statement that no arithmetic condition singles out the Standard
  Model is false, and cannot be proved; and showing that some condition singles it out proves nothing by itself. Whether
  a condition is canonical and free of such input is a judgement about the condition, not a formal property.
- **Measurement and proof cannot settle whether the constants have a rule.** Whatever language the rules are written
  in, almost no list of exact real constants has one (`SMAnchor.described_null`). But if the language can at least write
  down every list of fractions, no measurement of finite precision tells whether the actual constants are among the
  few (`SMAnchor.window_undecided`). So neither "the constants have a rule" nor "they have none" can be established in
  this way. A rule can only gain support, and the gain can be counted: fewer than `2^{L+1}` outcomes of a measurement
  are predicted by a rule of at most `L` binary letters (`SMAnchor.short_rules_predict_few`), so a rule counts for
  something when it is much shorter than the outcome it predicts, in a language fixed before the outcome is known. The
  counting is the standard argument of the incompressibility method (Buhrman, Jiang, Li and Vitányi 1998, §2).
- **If a short rule fits the measured numbers, a search finds one. If none does, a proof of that may be out of reach.**
  (`SMAnchor.search_finds_a_rule`, `SMAnchor.no_rule_cannot_be_proved`) That no rule fits at all is false, because
  writing the numbers down is a rule too (`SMAnchor.every_data_has_a_rule`). What can be true is that no shorter rule
  fits. A method of proof that never errs proves sentences of this kind only up to a certain length. If there are
  infinitely many possible data and every result fits only finitely many of them, the sentences beyond that length are
  nevertheless true for all but finitely many data (`SMAnchor.true_but_never_proved`). This is Chaitin's theorem, here
  for data with errors. That one can never prove a theory of the world to be the shortest has been said before (Barrow,
  quoted by Chaitin 2002, section VII; Lloyd 2013, pp. 6–8). The length belongs to the method. A stronger method can go
  further, and for every single length some method gets there (`SMAnchor.each_length_has_a_method`). For our own world
  the theorem does not settle the question. The numbers of the Standard Model hold only about 350 bits (our count from
  the tables of the Particle Data Group 2026, between 320 and 390 for different ranges allowed beforehand; not
  formalised). In the language of `SMAnchor.one_language_is_shortest` it takes about 350 letters and a fixed number more
  to write them down, and it is not known whether a method such as Lean gets that far. In practice the trouble starts
  early: for a certain machine with only six states it is an open problem whether it ever stops (The bbchallenge
  Collaboration 2025). The search finds some text that fits, natural or not, and no computable recipe tells for all data
  and lengths how long it takes (`SMAnchor.search_has_no_deadline`). To let every program count as a rule is the widest
  choice. For a narrower kind of rule the question can be easier, and with a limit on the running time it can be settled
  in principle (`SMAnchor.time_limit_settles_it`). What can be proved, too, is that given principles leave something
  open: two worlds that both obey them show it. That is `SMAnchor.group_leaves_open` for the forces with their families
  and one Higgs field, which fix neither the number of families nor the strengths nor the masses. Nothing here says that
  a short rule exists, or that none does.
- **A count that is defined for all strengths and masses and does not jump cannot fix a mass.**
  (`SMAnchor.counts_miss_the_masses`) The rules of this note for the forces and the matter count something: anomalies,
  the order of the lock, strings that close up. Such a count depends on the group and on the kinds of matter, and it can
  still fix them. If they are given, and the count is defined for all strengths and masses and does not jump under small
  changes of them, it is the same for all of them, so a rule made of such counts allows all masses or none. If finitely
  many whole numbers are to fix a mass, one of them has to jump right at our world
  (`SMAnchor.counts_that_fix_a_mass_jump`), and our world would lie on an edge. One edge near our world is known: the
  measured Higgs mass lies roughly where the self-coupling of the Higgs field at very high energies is as small as a
  long-lived vacuum allows (Buttazzo et al. 2013, abstract). Nothing here says that an edge fixes a mass.
- **Two more kinds of rule do not give the quarks' masses together with their mixing.** The symmetry that the masses
  leave is the same for all masses that are different and not zero (`SMAnchor.leftover_symmetry_misses_masses`,
  `SMAnchor.quarks_leave_one_phase`). And if the tables of the quarks' masses sit where an energy rests that has at most
  fourth powers and treats the three families alike, the quarks do not mix, or the energy does not notice the mixing
  (`SMAnchor.fourth_powers_no_mixing`, `SMAnchor.energy_blind_to_mixing`). In nature they mix. Masses alone are another
  matter: with the determinants such an energy can rest at any three different masses of each kind, none of them zero,
  if its ten free numbers are chosen for them (`SMAnchor.determinants_let_any_masses_rest`). For the lowest places the
  statement about the mixing is in print (Alonso et al. 2011, p. 19). It is about the quarks. For electrons and
  neutrinos it holds as well if the neutrinos get their masses in the same way as the quarks, since then only the names
  of the tables change; if the neutrinos are their own antiparticles, large mixing can come out (Alonso et al. 2013,
  abstract). The choice of these kinds of rule is ours. Not excluded are, among others, equations between the masses,
  energies with higher powers or with more fields, rules that treat the families differently, and rules about how the
  numbers change with the energy. An energy with twelfth powers can be lowest at any three masses, but then they are put
  in by hand (`SMAnchor.any_masses_from_some_energy`).
- **As long as the quarks mix, their mass ratios and their mixing cannot all be numbers that hold at every energy above
  the masses of all particles.** (`SMAnchor.three_numbers_cannot_all_rest`, `SMAnchor.steady_ratios_forbid_mixing`)
  Measured masses and mixings change with the energy of the measurement. To first order, three certain numbers made of
  them can all stand still at such an energy only if the quarks do not mix. This holds in the Standard Model, with one
  Higgs field for each kind of quark and with supersymmetry. In nature the quarks mix. So a rule that gives all ratios
  of masses within each kind and the whole mixing has to say for which energy it holds, for example for each particle at
  rest, or for the energy at which two of the forces are equally strong. Below about the mass of the top quark other
  equations hold, and there these ratios and the mixing hardly change (textbook, not formalised). The statement is about
  these numbers together and not about each alone. Some of them change very little: in the Standard Model, to first
  order, the ratio of the masses of the down and the strange quark changes by about 0.02 % between 162.5 GeV and
  1.22·10¹⁹ GeV, and the ratio of the masses of the strange and the bottom quark by about 14 % (found by a program, not
  formalised). For electrons and neutrinos the same holds if the neutrinos get their masses in the same way as the
  quarks, since then only the names of the tables change.
- **In the Standard Model, to first order, two ratios made of the quarks' masses and mixings hold at every energy above
  the masses of all particles, and with three families every other smooth number made of them that does so whatever the
  strengths of the forces are follows these two, as long as no quark is massless.**
  (`SMAnchor.product_keeps_its_ratios`, `SMAnchor.steady_numbers_follow_two_ratios`,
  `SMAnchor.steady_numbers_are_made_of_two_ratios`) Multiply the table of the up-type quarks by the table of the
  down-type quarks. The product has three values, as if it were a third table of masses, and their two ratios do not
  change with the energy. This is in print since 2010. There the two constants made of them "appear to be the only exact
  RG invariants that can be constructed from the quark Yukawa coupling matrices alone"; here it is proved that there are
  no others, in this sense: a smooth number that is made of the quarks' masses and mixings alone, and that is the same
  at every energy whatever the strengths of the forces are, does not change as long as the two ratios do not. If it is
  defined for all masses and mixings without a massless quark, it can be calculated from the two ratios. So a rule that
  speaks only about such numbers fixes at most two combinations of the ten numbers of the quarks, and no single mass or
  mixing angle. A number that is defined for a part of the worlds only can, beside the two ratios, choose between
  separate regions of worlds, for example by the sign of the difference between matter and antimatter. Not covered are
  numbers that also contain the strengths of the forces; one of them is in print (Juárez W. et al. 2017). For equations
  that stay right although no number in them is steady, such as a massless quark, see the item after the next. With four
  families there would be more such numbers (`SMAnchor.four_families_allow_more`). That there are three families is put
  in here and is not explained.
- **With two Higgs fields, one for each kind of quark, or with supersymmetry, a smooth number that is made of the masses
  and mixings of three families of quarks alone and holds at every energy above the masses of all particles, to first
  order and whatever the strengths of the forces are, says nothing about these masses and mixings, except in which of
  several separate regions they lie.** (`SMAnchor.other_theories_leave_nothing_steady`) Such a region is, for example,
  that of all worlds in which the difference between matter and antimatter has one of its two signs. So in these
  theories no ratio of masses, no mixing angle and no combination of them that changes smoothly from world to world can
  be a number that holds at every energy. Harrison, Krishnan and Scott wrote in 2010 that they had not succeeded in
  finding such numbers there. Not covered are numbers that also contain the strengths of the forces. For equations that
  stay right although no number in them is steady, such as a massless quark, see the next item. Nor are theories in
  which both Higgs fields act on the same kind of quark; there other equations hold.
- **In the Standard Model at most two independent smooth equations between the masses and mixings of three families of
  quarks alone stay right when the energy changes. Two are possible, and every such equation is about the two ratios
  named above. With two Higgs fields, one for each kind of quark, or with supersymmetry there are no independent smooth
  equations of this kind. All this holds to first order, above the masses of all particles, for worlds without a
  massless quark and with a difference between matter and antimatter.**
  (`SMAnchor.standard_model_allows_at_most_two_equations`, `SMAnchor.two_equations_are_possible`,
  `SMAnchor.equations_follow_two_ratios`, `SMAnchor.other_theories_allow_no_equation`) An equation can stay right
  although no number in it stays the same: a massless quark stays massless, and a world whose mixing does not tell
  matter from antimatter keeps that (textbook, not formalised). These two are the exceptions, and our world is neither.
  "Independent" means that small changes of the tables can change the numbers in the equations in every direction. So an
  equation that only says in which of several separate regions the world lies, for example which sign the difference
  between matter and antimatter has, is not meant. "Stays right" means here that every world that obeys the equation at
  one energy obeys it at all energies of the range, with the strengths that the forces have at each energy and whatever
  the electrons and neutrinos contribute. For the one history of our own world this would be no demand: there the ten
  numbers of the quarks run along a curve, and a curve in ten dimensions always obeys nine equations. "About the two
  ratios" means: if a world obeys such an equation, every change that keeps the two ratios leaves the equation right, as
  long as it leads only through worlds of this kind for which the equation is written down. So in the Standard Model a
  rule for the quarks that is right at every energy and speaks about their masses and mixings alone leaves at least
  eight independent combinations of their ten numbers open. At most it says which values the two ratios have, and in
  which of several separate regions the world lies. Not excluded is a rule that names an energy, for example one about
  the masses of the particles at rest. Equations that also contain the strengths of the forces, or that tie the quarks
  to the electron, the muon and the tau, come below (`SMAnchor.rules_without_one_group_are_few`). That there are three
  families is put in here.
- **If the neutrinos have no mass or are their own antiparticles, one combination of the masses of the electron, the
  muon and the tau alone is the same at every energy in the range of the equations, to first order in the Standard Model
  and with supersymmetry, and every other smooth number made of these three masses alone that is so whatever the
  strengths of the forces are follows it.** (`SMAnchor.lepton_gap_ratio_is_steady`,
  `SMAnchor.lepton_mass_numbers_follow_one_ratio`, `SMAnchor.koide_number_grows`) It is the ratio of the two differences
  between neighbours of the three numbers `1/m²`. The range is above the masses of the particles of the theory, in the
  Standard Model above about the mass of the top quark, and below the masses of possible heavy partners of the
  neutrinos. There the combination is about 44,700, and with the masses of the particles at rest it is about 42,900
  (found by a program, not formalised). Koide's relation says that `(m₀ + m₁ + m₂) / (√m₀ + √m₁ + √m₂)²` is `2/3`. This
  number grows with the energy, so the relation can be exact at one energy at most in this range. In the Standard Model
  it is off by about 0.19 % in the whole range up to the Planck energy (found by a program, not formalised; close to the
  0.2 % that Xing and Zhang printed in 2006 for an energy just below this range). The relation is meant for the
  particles at rest, each at its own energy. There it fits, and this is not touched.
- **If the neutrinos have no mass or are their own antiparticles, at most one independent smooth equation between the
  masses of the electron, the muon and the tau alone stays right when the energy changes, to first order in the Standard
  Model and with supersymmetry, as long as two of the masses are different and not zero. One such equation is possible.
  If all three masses are positive and those of the muon and the tau differ, as in nature, every such equation is about
  the one combination of the item above.** (`SMAnchor.lepton_masses_allow_at_most_one_equation`,
  `SMAnchor.one_lepton_equation_is_possible`, `SMAnchor.lepton_equations_follow_one_ratio`) The range of energies is
  that of the item above. Here too the demand is made for all masses that obey the equation, not only for the measured
  ones. For "at most one" two of the three masses have to be different and not zero. Without the condition in the last
  statement there are other equations of this kind: an electron without mass stays without mass. So a rule for these
  three masses alone that is right at every energy leaves at least two independent combinations of them open. Koide's
  relation is none of these equations, because his number grows with the energy. It is meant for the particles at rest,
  each at its own energy, and this is not touched. Equations that also contain the masses of the quarks or the strengths
  of the forces come in the next item. Not covered are equations that contain the masses of the neutrinos.
- **If independent smooth equations between the masses and mixings of the quarks, the masses of the electron, the muon
  and the tau, the strengths of the forces and the Higgs field's own number leave out one of the first three of these
  groups and stay right at every energy, then they are about five numbers only, in worlds like ours, to first order in
  the Standard Model and as long as the neutrinos have no mass or are their own antiparticles.**
  (`SMAnchor.rules_without_one_group_follow_five_numbers`, `SMAnchor.five_numbers_are_steady`,
  `SMAnchor.rules_without_one_group_are_few`, `SMAnchor.separate_rules_are_at_most_five`,
  `SMAnchor.as_many_rules_are_possible`) The five are the two ratios of the quarks, the one combination of the electron,
  the muon and the tau of the items above, and two numbers made of the strengths; the last two are in print since 2010
  (Harrison, Krishnan and Scott). The equations are between seventeen numbers that change with the energy: ten for the
  masses and mixings of the quarks, three for the masses of the electron, the muon and the tau, the strengths of the
  three forces, and the Higgs field's own number, which says how strongly the field acts on itself. No equation names
  the masses of the neutrinos. Masses stand for pure numbers, the couplings of the particles to the Higgs field. "Like
  ours" means that no quark is massless, that the mixing of the quarks tells matter from antimatter, that the electron,
  the muon and the tau have positive masses, those of the muon and the tau different ones, and that the three strengths
  are positive. "Independent", "stay right" and "about" mean the same as in the items above, and every energy is every
  energy above the masses of all particles. At most three independent equations of this kind leave out the quarks, at
  most three the strengths, and at most four the electron, the muon and the tau. If each equation leaves out at least
  one of the three groups, not necessarily the same one, and is right at every energy by itself, at most five are
  independent. As many are possible in each case. They say that some of the five numbers, or all of them, have certain
  values, and nothing here says which values. So at most such a rule says which values the five numbers have, and in
  which of several separate regions the world lies. The Higgs field's own number is not among the five. And a rule that
  is right at every energy and fixes more than these five numbers has to name all three groups, either in one equation
  or in several equations that are right at every energy only together. In the second case each of them may leave out a
  group, and nothing here bounds their number: up to sixteen such equations describe the one history of a world, for
  example with every other number as a function of the first strength (by hand, not formalised).
- **If independent smooth equations between the seventeen numbers of the item before are to stay right at every energy
  whatever further particles feel nothing but the forces, at most three are possible in a world like ours, and they are
  about the first three of the five numbers only, to first order and as long as the neutrinos have no mass or are their
  own antiparticles.** (`SMAnchor.rules_for_every_list_of_particles`) Further particles of this kind change, to first
  order, nothing but the three numbers that say how the strengths change (textbook, not formalised). So a rule that
  fixes more, or that names a strength, can be right at every energy only for some lists of particles, and it has to fit
  all particles that there are, also any that nobody has seen yet.
- **A rule that names all three groups at once can be right at every energy, to first order in the Standard Model, and
  one is given here: in worlds like ours in which the electron and the muon have different masses, the product of the
  quarks' masses, a power of a difference between the electron and the muon and powers of two strengths stays the
  same.** (`SMAnchor.a_sixth_number_names_all_groups`) Multiply the masses of the six quarks with the third power of the
  difference of `1/m²` between the electron and the muon, with the power `−102/41` of the strength that belongs to the
  hypercharge and with the power `−48/7` of the strong one. The product is the same at every energy, if the neutrinos
  have no mass or are their own antiparticles. It does not follow the five numbers, and none of the three groups can be
  left out of it. Harrison, Krishnan and Scott printed a product of this kind in 2010, for neutrinos that get their
  masses in the same way as the quarks. Here nothing says which value it should have, and it is not the only one: a
  variant of their eq. (18) with the determinant of `P Q − Q P` and the masses of all three stays the same as well (by
  hand and with a program, not formalised). If everything may be named, this way of arguing excludes nothing: near a
  given world up to sixteen independent equations between the seventeen numbers are possible (in general Heinemeyer,
  Mondragón, Tracas and Zoupanos 2019, section 2.1; not formalised), and the one history of our own world obeys as many.
  An extreme case is the demand that all couplings keep fixed ratios to a single one. Then the mass ratios and the
  mixing of the quarks would stand still, and this is excluded as long as the quarks mix
  (`SMAnchor.steady_ratios_forbid_mixing`). Without mixing and with further particles Atance, Cortés and Irastorza
  (1997) found that only the top quark can then have a mass, if the masses are to lie far apart as in nature. Not
  covered in this item and the two before it are the masses of the neutrinos, rules that name an energy, such as those
  between the masses of particles at rest or between masses in GeV, and the angle that says whether the strong force
  tells matter from antimatter. To first order this angle does not change, so a rule about it alone is right at every
  energy as well (textbook, not formalised).
- **Rules that only multiply are never right at every energy, to first order in the Standard Model and in worlds like
  ours in which the electron, the muon and the tau have three different masses and the weak and the strong force do not
  change in step, if the neutrinos have no mass or are their own antiparticles: a product of powers of masses, sizes of
  mixings and strengths that has a fixed value at every energy as soon as it has it at one has no exponent other than
  zero.** (`SMAnchor.no_product_is_right_at_every_energy`, `SMAnchor.no_product_keeps_its_value`,
  `SMAnchor.worlds_like_ours_have_masses`) The factors may be powers of the masses of the six quarks, of the sizes of
  the nine entries of their mixing, of the masses of the electron, the muon and the tau, of the three strengths and of
  the Higgs field's own number. All these numbers belong to the world: every world like ours has one list of masses and
  one of sizes of mixings. "Like ours", "every energy" and the masses mean the same as in the items above. Without the
  two demands on the three masses and on the two forces there are exceptions (next item). "Right" means right for all
  worlds near ours that obey the rule at one energy. So a number that stays the same in all these worlds is never a
  product of powers of these factors alone, and the six numbers of the items above do contain sums or differences. A
  product that happens to keep its value in one single world is not excluded. A rule such as "the bottom quark is as
  heavy as the tau" is not right at every energy, so it has to say at which energy it holds. Rules of this kind for one
  energy are not touched. The statement is about one product at a time. Several products that keep their values only
  together are the subject of a later item. A product that also contains the number that says how strongly the mixing of
  the quarks tells matter from antimatter is not covered; a program found none of that kind either (not formalised). And
  nearly right is another matter: in our world the top quark, the bottom quark, the tau and the strengths of the forces
  cause nearly all of the change, and many products hardly notice it. Between the energy that belongs to the mass of the
  top quark and the Planck energy the ratio of the masses of the down and the strange quark changes by about `0.02 %`,
  and so does the entry `V_us` of the mixing (with a program, not formalised). That the small entries `V_ub`, `V_cb`,
  `V_td` and `V_ts` change by nearly the same factor is in print since 1992 (Barger, Berger and Ohmann). Grossman,
  Ismail, Ruderman and Tsai (2022) looked for products of entries of the mixing that are nearly one at some energy. They
  found nineteen and left open whether these mean something or are accidents.
- **Two kinds of product can be right at every energy, to first order in the Standard Model and if the neutrinos have no
  mass or are their own antiparticles: two of the electron, the muon and the tau that are equally heavy at one energy
  are so at every energy, and the strength of the weak force stays `√(42/19)` times that of the strong one if it is so
  at one energy.** (`SMAnchor.two_products_can_be_right`) These are the two exceptions to the item before. Neither rule
  holds in our world: the three masses are far apart, and the weak force is the weaker one of the two at all energies
  that have been reached. To first order neither can begin to hold at a higher energy, because then it would hold at the
  energies already reached as well.
- **To first order in the Standard Model a rule of any kind that is right at every energy fixes no product of powers of
  masses, sizes of mixings and strengths, if it either does not name the mixing of the quarks or names nothing else, in
  worlds like ours in which the electron, the muon and the tau have three different masses and the weak and the strong
  force do not change in step, and if the neutrinos have no mass or are their own antiparticles.**
  (`SMAnchor.steady_rules_fix_no_product`, `SMAnchor.no_products_hold_together`) The rule may contain sums and
  differences, several equations at once, or anything else that can be said about the masses of the quarks, of the
  electron, the muon and the tau, about the strengths and about the Higgs field's own number. It is only asked that a
  world near ours which obeys it at one energy obeys it at every energy. Such rules exist: for example that the number
  made of the masses of the electron, the muon and the tau, or one of the two numbers made of the strengths, among the
  five numbers of the items above, has a certain value. They tie ratios to each other. But no such rule says how many
  times heavier the muon is than the electron, how many times heavier one quark is than another, or how many times
  stronger one force is than another. Among the worlds near ours that obey the rule these ratios have different values.
  In particular several products cannot keep their values together either, if all of them are about masses and strengths
  or all of them about the sizes of the mixing. Within the limits named here a rule that gives the ratio of two quark
  masses must therefore name an energy, or be about particles at rest, each at its own energy, or tie the mixing of the
  quarks to masses or strengths. In a world with roughly our numbers a rule of the last kind cannot do it either, as an
  item below shows (`SMAnchor.no_rule_sets_a_mass_ratio`). For other worlds this is not known here; a single product
  cannot (`SMAnchor.no_product_is_right_at_every_energy`). For the ratio of two strengths, or of two of the masses of
  the electron, the muon and the tau, not even such a rule can do it, because these ratios change with the energy in
  every single world of this kind (see the item on single worlds below). The change can be very small: the ratio of the
  masses of the muon and the electron stays the same to within one part in a million from the energy that belongs to the
  mass of the top quark up to the Planck energy (with a program, not formalised). So a rule can be nearly right at every
  energy.
- **To first order in the Standard Model, whoever writes masses and strengths as fixed powers of basic numbers at every
  energy needs at least as many basic numbers as there are masses and strengths to write, in worlds like ours in which
  the electron, the muon and the tau have three different masses and the weak and the strong force do not change in
  step, if the neutrinos have no mass or are their own antiparticles.** (`SMAnchor.every_number_needs_a_basic_one`,
  `SMAnchor.every_size_needs_a_basic_one`) The question was whether all masses and all strengths could be powers of one
  basic number, or of a few. The basic numbers may change with the energy in any way. Only the exponents and the factors
  in front must be the same at every energy and in all worlds near ours that obey the rule. Nothing is saved then: two
  masses need two basic numbers, three need three, and so on. For the sizes of the nine entries of the quarks' mixing it
  is the same, although they depend on four numbers only, and there the demands on the three masses and the two forces
  are not needed. What is not touched is the old idea behind the question, because it is meant for one energy and only
  roughly: that the ratios of the masses and the small entries of the quarks' mixing are powers of one number of about
  `0.22`, with factors left open. In 1979 C. D. Froggatt and H. B. Nielsen read this number as a measure of how strongly
  a symmetry is broken (as told by Feruglio 2015). Other functions than powers are not excluded either. If any function
  is allowed, one basic number is always enough for one world, because the energy itself is such a number. A rule of
  this kind would have to say which functions are meant.
- **To first order in the Standard Model the strengths of the three forces of one single world are never fixed powers of
  one basic number at all energies, and not of two either if the weak and the strong force do not change in step.**
  (`SMAnchor.strengths_need_basic_numbers`, `SMAnchor.strengths_keep_no_product`,
  `SMAnchor.lepton_ratios_keep_no_product`) Here one world is enough, and ours is of this kind. Its weak and its strong
  force both get weaker with rising energy, but not in step, and hypercharge gets stronger. So its three strengths need
  three basic numbers. If the weak and the strong force did change in step, two would be enough. In the same way no
  product of powers of the mass ratios of the electron, the muon and the tau keeps its value in one single world in
  which these three masses are different, if the neutrinos have no mass or are their own antiparticles. In 1984 J. Kubo,
  K. Sibold and W. Zimmermann began to express other strengths and masses of the Standard Model by the strength of the
  strong force. They met two obstacles, as Kubo tells (1999): one cannot assume that all strengths behave alike at high
  energies, and the masses of the quarks are too far apart. In the end they did it for the top quark and the Higgs field
  only, and by power series instead of single powers.
- **To first order in the Standard Model no rule that is right at every energy sets the ratio of two masses to one value
  in a world with roughly our numbers, whatever the rule names, if the neutrinos have no mass or are their own
  antiparticles and if their masses are left aside.** (`SMAnchor.no_rule_sets_a_mass_ratio`,
  `SMAnchor.no_rule_sets_a_mass`, `SMAnchor.every_mass_ratio_is_changing`) Twelve elementary particles are known that
  have a mass and are not neutrinos: six quarks, the electron, the muon, the tau, the W, the Z and the Higgs particle.
  "Roughly our numbers" means that the numbers of the world lie in certain ranges around the measured ones at the energy
  that belongs to the mass of the top quark. In such a world no two of the twelve masses change at the same pace at that
  energy, so each ratio of two of them drifts there. That masses drift is known physics. What follows for rules is this.
  A rule that is right at every energy and holds in this world holds along its whole history. So it cannot set such a
  ratio to one value, and this is so for rules that tie the mixing of the quarks to masses or strengths as well. Nor can
  it set one of these masses to one value if the mass is measured by the size of the Higgs field in the vacuum, about
  174 GeV. Three things are left. A rule may tie the ratios to each other or to other numbers, as the rules about the
  five steady numbers of the items above do. A rule may be nearly right at every energy, because some ratios drift very
  little. From the energy that belongs to the mass of the top quark up to the Planck energy the ratio of the masses of
  the muon and the electron changes by about one part in ten million, that of the strange and the down quark by about
  0.02 per cent, but that of the top and the bottom quark by about 24 per cent (with a program, not formalised). And a
  rule may name an energy, or be about particles at rest, each at its own energy, like Koide's relation. So whoever
  wants to say exactly how many times heavier the muon is than the electron must say at which energy, or speak of
  particles at rest.
- **To first order in the Standard Model, above the masses of all particles, the numbers of a world never all come back
  to the same values when one goes to higher energies, unless all of them are zero. This holds if the neutrinos have no
  mass or are their own antiparticles.** (`SMAnchor.numbers_never_come_back`) The numbers are the strengths of the three
  forces, the masses of quarks and charged leptons, the mixing of the quarks and the Higgs field's own number. Going to
  higher energies is like zooming in. One could think of a world that looks the same again after zooming in by a certain
  factor, and then again and again. Its numbers would run around a closed loop. Systems of this kind exist, for example
  three particles with a suitable force between each two of them, whose bound states repeat when one zooms by a fixed
  factor. The Standard Model is not like this. The strength of each force only grows or only falls, and without forces
  the sum of the squares of all masses only grows. The question came up with a space in number theory on which every
  prime number is a closed loop of a flow. It has been suggested that this flow is a change of scale of the kind that
  physicists use when they go to other energies. The result says nothing about that space. It is about all numbers
  together and about the strength of each force alone. That a single mass never comes back is not shown.
- **If nature tells some particles apart only by their masses, the ratio of two of these masses rests at an energy
  exactly if the law gives both masses the same pace there.** (`SMAnchor.ratio_rests_only_at_equal_paces`) This is not
  tied to first order, and there may be unknown particles, as long as these treat the particles in question alike. In
  the Standard Model with neutrinos without mass the electron, the muon and the tau are of this kind to every order
  (textbook, not formalised). To first order the heavier one has the higher pace, so their mass ratios never rest. Where
  light and the strong force act alone, far below the mass of the W particle, the pace does not depend on the mass, and
  the mass ratios of particles with the same charges rest (textbook, not formalised).
- **If something is added to the law, such as higher orders or the effect of unknown particles, the ratio of two masses
  still moves as long as the additions to the two paces differ by less than the two paces do.**
  (`SMAnchor.small_additions_leave_ratios_moving`) So the statements about first order do not hang on first order alone.
  In our world second order changes the paces of the twelve masses at the energy that belongs to the mass of the top
  quark, but it is small enough for every two of them, and the order of the paces stays the same (with a program, not
  formalised). For the electron and the muon the two paces differ very little. Unknown particles that treat these two
  differently might therefore stop their ratio, even if their effect is small.
- **If the electron and the muon were two tones of one wave on a flat closed space, then at least fifteen further tones
  of this wave would lie between the muon and the tau.** (`SMAnchor.electron_muon_tau_are_no_flat_tones`,
  `SMAnchor.flat_tones_come_in_steps`, `SMAnchor.loop_tones_are_whole_numbers`) In physics the mass of a particle is a
  zero of a function, the one whose zeros are the masses at which the equation for its waves has a solution. So one can
  ask for the simplest function that has its zeros at the measured masses. The first candidates are the tones of a
  closed space in hidden directions: a wave that runs round there looks from outside like a particle with a mass. On a
  loop the tones are exactly the whole numbers, so without a twist and without a mass of its own the masses would rise
  in equal steps. More directions do not help as long as the space is flat, also if the wave gets a twist on its way
  round or has a mass of its own. No particles of this kind have been seen between the muon and the tau. On curved
  spaces it is different: every closed space with three or more directions can be bent so that its tones, after the tone
  zero that every closed space has, begin with any given finite rising list (Y. Colin de Verdière, as quoted by He 2024;
  not formalised). So any three masses are possible there, and a rule would have to say first how the space is bent.
- **If every rearrangement of things that are alike multiplies by a number, and one after the other by the product, then
  there are two ways only: no rearrangement changes anything, or each swap of two things gives a minus sign.**
  (`SMAnchor.swaps_allow_two_signs`) This is textbook. In nature light and the other carriers of forces follow the first
  way, and electrons, neutrinos and quarks the second. The statement is about plain numbers. If a rearrangement may act
  by a table, or if it matters how the things pass each other, there are more ways. It gives no masses, and it does not
  say which particles there are.
- **For three numbers with the sum 6, Koide's relation says exactly that they are the zeros of a polynomial
  `x³ − 6 x² + 6 x − c`.** (`SMAnchor.koide_is_about_zeros`) The three numbers are the roots of the masses of the
  electron, the muon and the tau, scaled so that their sum is 6. That the second coefficient is 6 as well is all that
  the relation says. For the measured masses it comes out as `6.00004` with an error of about `0.00009`, and `c` as
  about `0.4457` (with a program, not formalised). The number `c` is left open, so the relation ties the three masses
  together but does not fix them, and nothing here says why it should hold.
- **In quantum theory the masses are the heights at which a function on the unit ball of all states has the slope zero,
  but one and the same infinite ball carries every list of masses.**
  (`SMAnchor.slope_vanishes_exactly_at_definite_mass`, `SMAnchor.every_list_of_masses_fits_on_one_ball`) Each possible
  state of the world is a point on the surface of a ball with infinitely many directions. This ball is not a place in
  space. The height over a point is the mass that one expects to find there, the average over many measurements. Its
  slope is zero in every direction exactly where the state has one definite mass, and the height there is this mass.
  This is textbook and holds for every quantity that can be measured. For a particle that decays, such as the muon, the
  tau or the top quark, it holds only nearly. So the idea that the masses are the zeros of a function has a place in
  ordinary quantum theory. But the ball is the same in every world. Which masses there are is said by the height, and
  that has to be put in.
- **If the expected mass treats all directions of the ball alike except `k` special ones, there are at most `k + 1`
  different masses, and so many are possible.** (`SMAnchor.different_masses_need_special_directions`,
  `SMAnchor.special_directions_suffice`) So the simplest height gives one mass, and each further mass needs a further
  special direction: three different masses, such as those of the electron, the muon and the tau, need at least two.
  With one special direction one state can be heavy, and all states at right angles to it have no mass. That is roughly
  what nature shows: at the energy that belongs to the mass of the top quark this quark is about 270 times as heavy as
  the charm quark, the bottom quark about 50 times as heavy as the strange quark, and the tau about 17 times as heavy as
  the muon. H. Harari, H. Haut and J. Weyers started from this pattern in 1978. It does not say how heavy the light ones
  are. All this is about the expected values of an operator, as quantum theory uses them, and not about every function
  on the ball.
- **What a ball brings with it counts 1, 2, 3 and so on: with more and more directions the energies of the waves on its
  surface come to be as the whole numbers, a wave with many isolated zeros along a great circle needs a high energy, and
  the volume of the ball, as a function of the number of directions, is zero at −2, −4, −6 and so on.**
  (`SMAnchor.energy_of_a_wave`, `SMAnchor.zeros_cost_energy`, `SMAnchor.energy_counts_the_zero_planes`,
  `SMAnchor.ball_volume_vanishes_at_negative_even`) With three directions the energies are as 1 : 3 : 6. A wave with the
  number `l` in the list of energies is zero at no more than `l` pairs of opposite points of a great circle, unless it
  is zero all along it. For each `l` there is one that is zero on exactly `l` flat cuts through the centre. The masses
  of the electron, the muon and the tau are as 1 : 207 : 3477. Neither the first three energies nor the first three
  zeros of the volume are in these ratios. Further up there are whole numbers near any ratios, so a match there would
  explain nothing. At −2, −4, −6 and so on Riemann's zeta function has the zeros that are called trivial (textbook). Its
  other zeros are not zeros of the volume.
- **If the two heights of the quarks tell matter from antimatter, each of them has at least two special directions, and
  both together have at least three, however many directions the ball has; with so many it is possible.**
  (`SMAnchor.antimatter_differs_needs_three_directions`, `SMAnchor.three_directions_tell_antimatter_apart`,
  `SMAnchor.both_heights_kept_iff_like_antimatter`) The quarks have two heights on one ball: the expected square of the
  mass for the up, the charm and the top quark, and the same for the down, the strange and the bottom quark. Experiments
  with mesons show that matter and antimatter behave slightly differently, and the masses and the mixing of the quarks
  can account for this. So the simplest choices are not possible for these two heights. One special direction for one of
  the kinds is not enough, however many the other has, and two special directions that both kinds share are not enough
  either. This is the argument of M. Kobayashi and T. Maskawa (1973) that two families are not enough, with special
  directions in the place of families, and three families are just enough for it. It is possible with so many, but not
  certain: if all entries of both tables are real, the two heights treat matter and antimatter alike. That the special
  directions should be as few as possible is a choice, and the difference between matter and antimatter is put in as a
  fact. Nothing here says how heavy a quark is.
- **If a ball with finitely many directions gains one more and the expected mass of every old state stays as it was, the
  new masses sit in the gaps between the old ones, with one more at each end.**
  (`SMAnchor.new_masses_sit_between_the_old`, `SMAnchor.zeros_move_to_the_equator`) So if a ball builds itself step by
  step and each step leaves the expected masses of the old states as they were, the old masses limit where the new ones
  can lie, but they do not say which masses these are. That depends on how each new direction is tied to the old ones.
  The zeros of one simple wave on the surface move to the equator at the same time: with `n ≥ 2` directions they are at
  the distance `1/√n`. Other waves are zero far away from the equator as well, such as the product of two coordinates.
  As a picture one can add one direction in each Planck time. Then there would be about `8 · 10⁶⁰` of them today, and
  the distance would be about `3.5 · 10⁻³¹` of the radius. Nothing says that nature does this.
- **If the ball of all states gains one direction after the other, always by one and the same rule and with ties that
  fade fast enough, its masses run together into one unbroken band, and in the long run no mass stands apart.**
  (`SMAnchor.same_rule_gives_a_band`, `SMAnchor.separate_masses_need_special_ticks`,
  `SMAnchor.special_ticks_can_give_any_masses`, `SMAnchor.equal_links_end_as_squares`,
  `SMAnchor.equal_ties_leave_one_giant`, `SMAnchor.endless_ties_can_give_any_giants`,
  `SMAnchor.masses_follow_the_own_values`, `SMAnchor.fading_rule_gives_a_ladder`) That the ball gains directions is a
  picture and not known physics. "The same rule" means here that the tie between two directions depends only on how many
  steps lie between them, which is a choice. "Fast enough" means that the sizes of all ties have a finite sum. Suppose
  that only neighbouring steps are tied and that there has been one step in every Planck time since the Big Bang, about
  `8 · 10⁶⁰`. Then the gaps between neighbouring masses are smaller than `10⁻³⁰` of the width of the band (by hand, not
  formalised). A row of equal atoms behaves in this way: an electron in it can have every energy in a band. So the band
  is more like one particle with a range of energies than like several particles. If every step adds a direction with
  the value 2 that is tied only to the one before, by −1, the state with the number `k` is a standing wave over all
  steps with `k − 1` evenly spaced zeros between its ends, and the lowest values end up in the ratios `1 : 4 : 9`, as
  for a string. Masses can stand apart if something else is assumed. With `k` special steps, for example the first ones,
  at most `k` masses lie above the band and at most `k` below it, and any `k` masses are possible. If every step brings
  a value of its own, the masses follow these values, up to the width of the band. If the ties never fade but repeat,
  several masses can run away in any ratios, and if all ties are equal, it is one. In these cases the separate masses
  have been put in, so nothing is explained. If the ties of a rule fade fast enough and all its masses lie above a
  positive number, and the rule is then made weaker by the same factor at every step, the new masses form a ladder that
  goes down by equal factors on average and gets one more rung at every step. But from the tau to the muon it is a
  factor of about 17 and from the muon to the electron one of about 207, and no charged particle lighter than the
  electron is known. If the ties fade, but too slowly for a finite sum, the largest masses can stay apart by themselves.
  For ties `1/k^a` between steps at the distance `k`, with `0 < a < 1`, they grow without end and settle into fixed
  ratios that depend only on `a` (Merlevède, Najim and Tian, Theorem 2.3; not formalised). The second one is then at
  most about 1.72 times as large as the third (by a program, not formalised), and this does not fit the muon and the
  electron. If such ties also follow a repeating pattern, other ratios are possible (by hand, not formalised), but then
  they have been put in again. Rules whose ties change from step to step in another way are not covered. The mathematics
  is known.
- **If the ball of all states gains one direction after the other, and every new one is tied only to the one before, its
  masses are exactly the zeros of a polynomial that builds itself, each time from the last two.**
  (`SMAnchor.masses_are_zeros_of_a_growing_polynomial`, `SMAnchor.linked_ticks_give_different_masses`,
  `SMAnchor.every_tick_moves_every_mass`, `SMAnchor.a_mass_stays_within_the_next_tie`,
  `SMAnchor.a_special_first_tick_leaves_a_steady_mass`, `SMAnchor.any_different_masses_from_linked_ticks`,
  `SMAnchor.famous_polynomials_build_themselves`, `SMAnchor.simplest_ties_know_the_primes`) This joins two pictures:
  masses as the zeros of a function, and a ball that grows by one direction at every step. That the ball grows is a
  picture and not known physics, and "tied only to the one before" is a choice. The function can be as plain as one
  likes: a rule made of whole numbers gives a polynomial with whole numbers. But the rule has to be put in, and every
  list of different masses comes from some rule. So neither the ball nor this way of building chooses the masses. If no
  tie is zero, every step moves every mass. Yet a mass can nearly stand still. In the example of the statement a special
  first step leaves a mass that is, after `n` steps, at most `|A|^(−n)` away from where it ends up, with a number `A` of
  size above 1. So after many steps nobody could see it move. In the simplest case, with the value 2 at every step and
  the tie −1, the product of all masses after `n ≥ 1` steps is `n + 1`, and `n + 1` is a prime number exactly if all
  these masses are there for the first time. This says something about whole numbers and nothing about particles. All of
  this is textbook mathematics, and no mass is explained.
- **In the simplest growing ball every step splits a prime number, or the number 1, into masses. But primes lie too
  close together for the particles that we know.** (`SMAnchor.each_tick_splits_a_prime`,
  `SMAnchor.primes_per_tick_leave_no_big_gap`) The first sentence is about the ball in which every new direction has the
  value 2 and the tie −1 to the one before: the masses that are there for the first time multiply to a prime number or
  to 1. The second one is about another way to tie masses to primes. If every prime had its particle, and the mass of
  the particle were how often, on average per step, the prime divides the number of the step, at least seven further
  particles would lie between the electron and the muon and at least four between the muon and the tau. Fewer elementary
  particles are known there: the up, the down and the strange quark in the first gap and the charm quark in the second.
  If one may choose a prime for every known particle and leave out all others, any masses can be matched as closely as
  one likes (not formalised), and then nothing is explained. That masses have to do with primes at all is a question
  that was tried here, not known physics. The facts about whole numbers are textbook mathematics.
- **If every prime number `p` is a clock whose hand goes round once in `p` steps, and all hands start at the top, then
  for every prime number `p` from 3 on the clocks of all prime numbers up to `p` are aligned only once in `2·3·5·…·p`
  steps. If the mass of a particle were how often or how seldom this happens, of any two masses the larger would be a
  whole multiple of the smaller, and the mass of the muon is not a whole multiple of that of the electron.**
  (`SMAnchor.clocks_agree_only_at_the_top`, `SMAnchor.loops_of_primes_and_their_clocks`,
  `SMAnchor.cost_of_a_tick_counts_clocks_at_the_top`, `SMAnchor.new_clocks_start_when_no_hand_is_up`,
  `SMAnchor.masses_of_all_primes_return_together`, `SMAnchor.alignment_rates_are_not_our_masses`) Aligned means that all
  hands point in the same direction, and then all of them are at the top. A new prime number is the opposite case: at
  its step none of the older hands is at the top. In the simplest growing ball the steps of alignment are, up to a shift
  by one, those at which the masses of all these prime numbers are there together. As a list of masses, these numbers
  have big gaps, as the real masses have. But the muon has 206.768 times the mass of the electron. The nearest three
  clocks for electron, muon and tau are those of 11, 17 and 19. They give the ratios 221 and 19 in place of 206.8 and
  16.8 (by a program, not formalised). About one in six pairs of random ratios between 2 and 1,000 is matched at least
  as well, so this is not a sign of anything. All of this is elementary. That masses have to do with prime numbers at
  all is a question that was tried here, not known physics. With one step per Planck time one can also read the number
  of alignments per second as a mass, because energy is Planck's constant times frequency. The Higgs particle then lies
  within 0.3 % of the value for the clock of 47. That is more than three times the error of its measured mass, so it is
  a miss by the test that was fixed beforehand. This near miss had been seen before the test was fixed, twelve particles
  and two versions of the rule were tried, and one in 25 lists of twelve random masses has a case that is at least as
  near. So this is not a sign of anything either. Electron, muon and tau are off by 28 to 62 % (by a program, not
  formalised). There is a second picture, in which every prime number is a closed loop of a flow and one lap takes
  `log p`. Two such loops that start together are never back at the start together. If every power of a prime number is
  a clock as well, the logarithm of the number of a step is the sum over all prime numbers `p` of `log p` times the
  number of the clocks `p`, `p²`, `p³`, … that are at the top at this step. In the papers on these loops `log n` is the
  cost of a matrix of rank `n` over the distance 1, so in this sense the cost of a step is cost times alignments, added
  up over the prime numbers. As rules for masses four products of this kind were tried: the cost `log p`, or the sum of
  these costs for all prime numbers up to `p`, times how often or how seldom the clock of `p` is aligned with all
  smaller ones. The best of the four gives the ratios 188 and 18.8 in place of 206.8 and 16.8, and 23 of 100 pairs of
  random ratios are matched at least as well by one of the four (by a program, not formalised).
- **If every whole number `d` from 1 on is a clock whose hand goes round once in `d` steps, and all hands start at the
  top, the costs `log d` of all clocks that are at the top at the step `n`, for `n` at least 1, add up to half of the
  number of these clocks times `log n`. This holds at every step from 1 on, so by itself it singles out no step and no
  mass.** (`SMAnchor.all_clocks_are_up_once_a_full_round`, `SMAnchor.costs_of_all_clocks_at_the_top`,
  `SMAnchor.shuffles_are_clocks`, `SMAnchor.whole_steps_are_not_our_masses`,
  `SMAnchor.full_rounds_and_shuffle_counts_fail`, `SMAnchor.counts_for_the_muon_start_at_82`) The clocks that are at the
  top at the step `n` are those of the numbers that divide `n`. They come in pairs `d` and `n/d`, and the costs of a
  pair add up to `log n`. The sums themselves form a list of numbers like any other; for the steps from 2 to 100 it is
  one of the rules tried by program below, and it spans only a factor of 40, while the masses of electron and tau differ
  by a factor of 3,477 (not formalised). That `log d` is the cost of the clock of `d` is a reading chosen here; in the
  papers on the tensor curve it is the cost of a matrix of rank `d` over the distance 1. All clocks from 1 to `n` are at
  the top together once in as many steps as the least common multiple of 1, …, `n` says. A second reading takes
  shuffles. A shuffle of finitely many things is a product of swaps of two things, each of its cycles is a clock, and a
  shuffle that is done again and again is back at the start exactly at the steps at which all these clocks are at the
  top. As rules for masses both readings fail wherever they give whole numbers of which each divides all later ones: of
  any two such numbers the larger is a whole multiple of the smaller, and the mass of the muon is not a whole multiple
  of that of the electron. This is so for the number of steps between two alignments of all clocks from 1 to `n` and for
  the number of all shuffles of `n` things. Other counts are whole numbers too, and then their ratios are fractions. The
  measured ratio of muon and electron is 206.7682827 with an error of about 0.000005, and all that is used is that it
  lies between 206.76826 and 206.76830. No fraction with a denominator below 82 lies there. So if both masses are whole
  numbers of one unit, the number of the electron is at least 82, and 82 with 16,955 gives a ratio in this range, about
  two errors away from the measured value. The number 82 means nothing beyond that: it is the smallest number for this
  range. Products of such counts with costs were tried by programs (not formalised). Every rule gives a list of numbers
  and has no adjustable number, and the test asks whether three numbers of the list have the ratios of electron, muon
  and tau, 206.768 and 16.818, with the numbers read as masses or as their inverses. The masses are those at rest, and
  they were known beforehand, so a match would not have been a forecast. First 212 rules chosen by hand were tried:
  shuffles, a clock for every whole number, finer kinds of alignment and of cost, and clocks that change places. None
  gives both ratios within three times their errors, and for about 35 of 100 pairs of random ratios between 2 and 1,000
  some rule of the 212 stands out at least as much as the one that stands out most for the measured pair. The rule that
  stands out most counts the shuffles of `n` things that take longest to come back to the start. For 22, 24 and 25
  things these numbers stand as 1 : 207 : 3,450, so the ratios are 207 and 16.67. Then all 3,801 different rules of one
  fixed language were tried. Its building blocks are, for the clocks of the prime numbers up to 281, the prime number
  `p`, its place in the list of prime numbers, the product of all prime numbers up to `p`, the product of these numbers
  each lowered by 1, `log p`, and the sum of `log q` over all prime numbers `q` up to `p`; and for a clock for every
  whole number `n` from 2 to 100 the number `n`, the least common multiple of 1, …, `n`, `n!`, the number of divisors of
  `n`, the longest time after which a shuffle of `n` things comes back, the number of shuffles that take this long, the
  number of shuffles made of swaps that do not touch each other, and the logarithms of four of these. A rule is a
  product or quotient of at most three blocks of one kind of clock, or the running sum of such a rule, or the running
  product of one with at most two blocks. That masses have to do with clocks or shuffles at all is a question that was
  tried here, not known physics. Which building blocks and which shapes go into the language was chosen for this test,
  and that choice is part of the test. Of the 3,801 lists, 2,324 are wide enough to hold the three masses at all. None
  gives both ratios within three times their errors. For random ratios one would expect 0.00007 such hits in the whole
  list, and 0.0003 in all rules named here together, so a hit would have meant something. And no rule comes closer than
  chance lets expect. For a third to a half of all pairs of random ratios (34 to 36 of 100 in four sets of 5,000 pairs,
  55 of 100 in the fifth) some rule of the list stands out at least as much as the one that stands out most for the
  measured pair. Counted in errors, the closest rule is 135 errors off where 3 are allowed, and for 11 of 100 pairs of
  random ratios some rule is at least as close. The nearest list with at most 60 numbers is the number of clocks so far,
  times `log p`, times the sum of `log q` over all prime numbers `q` up to `p`. For the prime numbers 5, 59 and 229 it
  gives 206.87 and 16.81. Both are 0.05 % off, which for the first is about 20,000 times the error of the measured
  ratio, and for 9 of 100 pairs of random ratios some list of at most this length is at least as near. Two programs
  written independently give the same 3,801 lists and the same scores. About 150 further rules were tried: 38 from five
  variations, 10 of them added after a look at the results (the design allowed five such rules; ten were added, five by
  each of two separate programs, and all ten are counted), and a family of 118, the number of shuffles of `n` things
  that come back for the first time after `k` steps, for every `k` from 2 to 60, alone and times `log n`. None of them
  is within three times the errors either. For 18 of 100 pairs of random ratios some rule of the family stands out at
  least as much as its best, and for 7 of 100 some rule of the 38 does, whose best was added after a look. The best rule
  of both is the same one, the number of shuffles of `n` things that first come back after 12 steps, times `log n`; it
  gives 206.4 and 16.98 for 15, 17 and 18 things. It was found after a look, and it fits none of the nine other masses.
  Taken one by one, 27 of the 118 rules fit the measured pair better than they fit 19 of 20 pairs of random ratios, and
  3 of 100 pairs of random ratios get as many such rules. This count was not fixed as a test beforehand, and it is one
  of about ten figures that were looked at. All this shows that these rules fail. It does not show that no rule of this
  kind can work.
- **If a condition sits at every whole tick, and two ticks save `m · log p` exactly when the later one is the earlier
  tick `m` times a power of a prime number `p`, then a tick `n` from 1 on saves at least `log n` and at most
  `(n/2) · log n` with all earlier ticks together. And if two masses are `log r₁` and `log r₂` times one and the same
  distance, with whole numbers `r₁` at least 2 and `r₂`, and the second is more than 206.7 times the first, as for muon
  and electron, then `r₂` is larger than `2^206`.** (`SMAnchor.raw_saving_of_a_tick`,
  `SMAnchor.rescaled_saving_of_a_tick`, `SMAnchor.raw_saving_at_a_full_alignment`,
  `SMAnchor.raw_saving_is_the_log_of_a_whole_number`, `SMAnchor.one_distance_needs_a_huge_rank`,
  `SMAnchor.saving_factor_of_a_stretch`, `SMAnchor.free_whole_numbers_fit_any_ratios`,
  `SMAnchor.lepton_masses_need_a_lopsided_table`) A tick is what the two items above call a step. The rule comes from
  the papers on the tensor curve, as read in the first of them (not formalised, proofs not checked here). The paper puts
  conditions on stretches of time. Each condition has an order, a number that says how much it counts, and one lap of
  the prime number `p` takes the time `log p`, as above. By the paper's lower bound for the local saving, a condition of
  order `a` on a stretch shorter than one lap and a condition of order `b` on the same stretch moved on by `j` laps of
  `p` save at least `a · b · log p` times a factor, the integral of `e^x` over the earlier stretch, so this factor grows
  like `e^x` with the time `x` of that stretch. A further factor, for labels, is left out here. After the paper rescales
  its functions the factor from the integral is gone, and a pair `j` laps apart has the weight `log p / √(p^j)`. The
  papers say nothing about masses. Three things are readings chosen here. A condition of order 1 sits at every whole
  tick `n`, which lies at the time `log n`. Its stretch is equally short at every tick, so that the integral at the tick
  `m` is `m` times one fixed small number, which is dropped: over a stretch of the length `δ` that starts at the time
  `log m` the integral is `m · (e^δ − 1)` (`SMAnchor.saving_factor_of_a_stretch`). This is where the factor `m` comes
  from, and stretches whose length changes from tick to tick can give another factor. And the bound is taken as the
  saving itself. Two ticks are then a whole number of laps of `p` apart exactly if their quotient is a power of `p`.
  Such a pair of ticks is called aligned (two ticks, not the hands of clocks as in the items above), and it saves
  `m · log p`, where `m` is the earlier tick. A prime number `n` saves exactly `log n`, and `n = 2` reaches the upper
  bound. In the rescaled units the tick `n` saves `log p / √(p^j)` with the earlier tick `n / p^j`, for every power
  `p^j` of a prime number that divides `n`. This is the rule above with a condition of order `1/√t` at the tick `t` in
  place of order 1 (by hand), so what a pair saves no longer grows with the earlier tick and depends only on the
  quotient of the two ticks. All savings of the tick `n` together are then at most `log n / √2`. At a tick that is a
  product of different prime numbers, where the clocks of all of them are at the top together, the saving is the tick
  times the sum of `log p / p` over these prime numbers. Every saving of a tick is the logarithm of a whole number; at
  the tick 12 it is `6 log 2 + 3 log 2 + 4 log 3 = log 41472`. As rules for masses these savings were tried by programs
  (not formalised), in the same way as the rules above: a rule is a list of numbers without an adjustable number, and
  the test asks for three numbers of the list with the ratios of electron, muon and tau, masses at rest, known
  beforehand. First came the rules of one fixed language. Its building blocks are, for the ticks from 2 to 100, the
  tick, its square root, its logarithm, its saving with all earlier ticks, the same in rescaled units, and the running
  totals of the costs `log p` and of the rescaled weights of all powers of prime numbers up to the tick; for the 76
  powers of prime numbers up to 281 in their order, the power, its place in the list, its square root, its logarithm,
  the logarithm of its prime number and the same two running totals; and for the 60 prime numbers up to 281, the prime
  number, its place, its square root, its logarithm, the product of all prime numbers up to it, the sum of `log q / q`
  over them, the rescaled weight of all its laps together and the running total of the rescaled weights. Rules are built
  as above, and there are 2,895 different ones. None gives both ratios within three times their errors, where 0.00009
  such hits would be expected for random ratios between 2 and 1,000 and 0.00002 for ratios within about 10 % of the
  measured ones. For 69 to 81 of 100 pairs of random ratios between 2 and 1,000, in four sets of random pairs fixed
  beforehand, some rule stands out at least as much as the one that stands out most for the measured pair. For random
  ratios within about 10 % of the measured ones this is so for 73 to 92 of 100 pairs, depending on the set of random
  pairs, in eight sets that were added after the run. These shares could not have shown a find: they cannot fall below
  about 22 and 15 of 100, because for that many random pairs some rule already stands out as much as a rule can at all.
  A find would have shown as a fit within the errors, or as a rule much closer, counted in errors, than random ratios
  allow. Counted in errors, the closest rule is 849 errors off where 3 are allowed, and for 69 of 100 pairs of random
  ratios between 2 and 1,000 some rule is at least as close. Of the 2,895 lists, 1,093 span the factor 3,477 between the
  masses of electron and tau, so that only these could hold the three masses at all. The rule of this language that had
  been named beforehand, the saving at the ticks `2 · 3 · 5 · … · p`, where the clocks of all prime numbers up to `p`
  are at the top, gives at best the ratios 188 and 18.6, for the prime numbers up to 7, 13 and 17. Then 50 lists were
  tried in which a whole set of conditions saves with itself, and what it saves is read as a mass: conditions at all
  divisors of `N`; at the powers of one prime number; at all ticks up to `N`, counted along the loop of one prime
  number; one tick with all later ticks up to 100 or up to 1,000; conditions whose order is the number of divisors of
  the tick, which is the number of clocks at the top if every whole number has a clock; conditions only at powers of
  prime numbers, only at ticks without a repeated prime factor, or only at the ticks 1, 2, 6, 30, …; and one condition
  on a whole stretch of time. Each was taken raw and rescaled. Which sets and ranges were taken, and that what a set
  saves with itself is read as a mass, was chosen here, as were the building blocks of the language above. None gives
  both ratios within three times their errors. Only 19 of the 50 lists could have done so at all: 27 are too narrow, at
  the length they were given, to hold the three masses, and 4 are whole numbers times one logarithm that stay below the
  285,101 of `SMAnchor.whole_number_leptons_need_285101`, which was noticed only after the run. For random ratios
  between 2 and 1,000 about 0.001 hits would be expected in the 50 lists, and 0.0002 for ratios within about 10 % of the
  measured ones. The closest list is 142 errors off, and some list is at least as close for 35 to 36 of 100 pairs of
  random ratios between 2 and 1,000 and for 22 of 100 pairs within about 10 % of the measured ones. The two figures for
  ratios within about 10 % were added after the run, and the 10 % were chosen then. One further rule names its three
  numbers by itself, with nothing to pick from a list: take the clocks of three different prime numbers, write down the
  table of what each pair of them saves, and take as the masses its three characteristic values, the three numbers by
  which the table multiplies those lists of three numbers that it only lengthens or shortens. The entry for two clocks
  `x` and `y` adds up the savings of the aligned pairs of ticks at which `x` is at the top at one tick of the pair and
  `y` at the other: fully if this holds both ways round, and half if it holds one way round only. For `x = y` these are
  the pairs with `x` at the top at both ticks. For the clocks 2, 3 and 5 and one full round of them, the ticks 1 to 30,
  the three values stand as 1 : 1.23 : 5.36, where electron, muon and tau stand as 1 : 207 : 3,477. Seven variants
  (rescaled savings, only pairs along the three clocks, ticks up to 60,000) and the same eight tables for the 119 other
  triples of clocks among the first ten prime numbers, over one full round of the three clocks and over whole rounds up
  to about 60,000 ticks, stay small as well: in all 960 tables the largest value is at most 36 times the smallest. A
  test on trace and determinant rules these tables out too: if the three characteristic values of a real symmetric table
  are positive and stand to each other as the masses of electron, muon and tau, or as one over these masses, the cube of
  the trace is at least 58,339 times the determinant (`SMAnchor.lepton_masses_need_a_lopsided_table`). Three equal
  values give 27, and in all 960 tables the values are positive and the cube of the trace is less than 379 times the
  determinant (by program, not formalised). For the tables over many ticks with all aligned pairs it could have been
  seen before the run that none would come near; this was worked out only after it. The clock of `x` is at the top at
  one tick in `x`, so a small clock is at the top often and a large one seldom. The later tick of an aligned pair has
  every clock at the top that the earlier one has. Over many ticks, and with all aligned pairs counted, each entry of
  the table is therefore close to one and the same number times how often its two clocks are at the top together, which
  is once in `x` ticks for the clock `x` with itself and once in `x · y` ticks for two different clocks `x` and `y`,
  plus, for two different clocks, an added part that is less than half of this, and 44 to 48 per cent of it for the
  clocks 2, 3 and 5 with the raw saving (by hand). A table of this kind has a value much smaller than its largest one
  only if one clock is seldom at the top, that is, only if one clock is large. By hand, in the limit of many ticks with
  all pairs, the largest value is at most 1.45 times the largest clock times the smallest value, so there three clocks
  below 2,300 cannot give the factor 3,477 of the masses. For the other tables there is no such argument; among the
  triples 2, 3 and `c`, with `c` a prime number, a program finds the factor first reached at `c` = 2,333 (not
  formalised). With larger clocks the ratios can be had by picking the clocks, which tells nothing: in the limit of many
  ticks, with the raw saving and all pairs, 16 triples with the smallest clock below 3,000 give both ratios within three
  times their errors, and about 18 would be expected by chance. Which three clocks, what a pair of clocks saves, the
  number of ticks and the form of the table were chosen here. The second statement is about the cost of a wire, which in
  the same papers is `d · log r` for `r` values carried over the distance `d`. With one distance for all particles the
  muon needs an `r` with at least 63 digits. With one `r` for all particles and whole distances the number of the
  electron is at least 82, as shown above. With both numbers whole and free for each particle every pair of positive
  ratios can be fitted as closely as wanted (`SMAnchor.free_whole_numbers_fit_any_ratios`: with `r = 2` for every
  particle the costs are whole multiples of `log 2`), so the question is how small the numbers can be. A program finds
  `1 · log 18`, `94 · log 577` and `1389 · log 1388`, with the ratios 206.76827 and 16.8167, and no fit with all six
  numbers below 1,389. Of 2,000 pairs of random ratios within 1 % of the measured ones, half need numbers up to 1,696 or
  more, and about 19 of 100 get by with numbers as small as the measured pair. So these numbers are what chance gives.
  Each of these searches was repeated by a second program written independently, with the same results. All this shows
  that these rules fail, apart from the two with freely chosen whole numbers, the cost of a wire and the table of three
  picked clocks, whose fits are what chance gives. It does not show that no rule of this kind can work.
- **If the numbers 1 to `N` are relabelled so that each number divides exactly the numbers it divided before, only prime
  numbers above the square root of `N` with equally many multiples up to `N` can trade places, each taking its multiples
  along, and every other number stays where it is. If every aligned pair of ticks is also to keep what it saves, nothing
  moves. And no exchange of two binary digits keeps the alignments.** (`SMAnchor.savings_pin_every_tick`,
  `SMAnchor.divisibility_shuffle_fixes_small_numbers`, `SMAnchor.divisibility_shuffle_keeps_primes`,
  `SMAnchor.divisibility_shuffle_moves_only_with_a_prime`, `SMAnchor.divisibility_shuffle_takes_multiples_along`,
  `SMAnchor.two_large_primes_can_trade_places`, `SMAnchor.divisibility_shuffle_fixes_smooth_numbers`,
  `SMAnchor.divisibility_shuffle_fixes_powers_of_two`, `SMAnchor.doubling_keeps_the_number_of_ones`,
  `SMAnchor.equally_long_ticks_are_not_aligned`, `SMAnchor.exchange_moves_two_digits`,
  `SMAnchor.no_digit_exchange_keeps_alignments`, `SMAnchor.savings_need_the_earlier_tick`) Whole numbers that trade
  places can be read in several ways, and the two readings here were chosen here. In the first, a relabelling `f` of the
  numbers 1 to `N` keeps divisibility: `a` divides `b` exactly when `f(a)` divides `f(b)`. Then every number up to the
  square root of `N` stays in place; a prime number goes to a prime number with equally many multiples up to `N`; a
  number moves only together with one of its prime factors; and the multiples of a prime number `p` above the square
  root of `N` go along with it, `m · p` to `m · f(p)`. A number up to `N` has at most one prime factor above the square
  root of `N`, so these statements together say where every number goes once the images of these prime numbers are
  known. Two of them with equally many multiples can trade places, and then only their multiples move. Up to 100 the
  prime numbers that can move are 17 and 19 (five multiples each), 29 and 31 (three), 37, 41, 43 and 47 (two) and the
  ten prime numbers from 53 to 97 (one). Every rearrangement inside these groups is such a relabelling, so that their
  number is the product of the factorials of the sizes of the groups, 348,364,800 for `N = 100`. This is by hand from
  the statements above (swaps of two prime numbers give every rearrangement inside a group, and two such relabellings
  done one after the other are one again) and by a search over all relabellings for `N` up to 40 (not formalised). A
  power of two never moves if `N` is at least 4. The relabellings here keep `a` divides `b` with `a` and `b` in this
  order. If only the set of aligned pairs is to be kept, whichever of the two ticks is the earlier, more can move: among
  the numbers 1 to 4, the numbers 2 and 4 can then trade places, and every aligned pair still saves what it saved
  (`SMAnchor.savings_need_the_earlier_tick`); this is why the next statement asks that the earlier tick goes to the
  earlier one. If a relabelling sends every aligned pair to an aligned pair, the earlier tick to the earlier one, and
  the new pair saves the same `m · log p`, no tick moves; for this the relabelling need not be one to one. For the
  rescaled saving `log p / √(p^j)` the same holds at least for `N` up to 1,000,000: a program finds that different
  powers of prime numbers up to there have different weights, and then a similar argument applies by hand: the saving
  names the quotient of the two ticks, so every tick `n` goes to `f(1) · n`, and `f(1)` is 1 because the image of `N` is
  at most `N` (not formalised). In the second reading the numbers are written in binary and digits trade places.
  Doubling keeps the number of ones, so two ticks that are aligned along the clock of 2 have the same digits in another
  order, once zeros are put in front. Two different ticks with equally many binary digits are never aligned. Among the
  2,877 aligned pairs with the later tick up to 1,000, all 994 pairs along the clock of 2 have equally many ones, and of
  the 1,883 pairs along odd prime numbers 202 have, where chance gives 188 to 212, depending on how it is counted.
  Further out the pairs along odd prime numbers have equally many ones more often than chance gives, by 3 to 17 per cent
  up to 10,000 and by 3 to 10 per cent up to 1,000,000 (by program, not formalised; chance was counted in three ways:
  the later tick of each pair is replaced by a random number of its length, or the earlier tick is, or the numbers of
  ones of the earlier and the later ticks are paired at random). This is a weak pull and no rule; it was not part of the
  tests, and no list of masses rests on it. And no exchange of two fixed binary digits in every number keeps the
  alignments: the exchange of the places `i < j` sends the aligned ticks `2^i` and `3 · 2^i` to two ticks neither of
  which divides the other. The exchange of the last two digits turns 1 and 3 into 2 and 3. As rules for masses 30 lists
  were built on these readings and tried by programs (not formalised; the test is the one above). Twelve lists run over
  `N`, up to 10,000 or 1,000. For the first reading, and for a neighbour of it in which two ticks can trade places if
  the same prime clocks are at the top at both, they are the number of relabellings, its logarithm, how many numbers can
  move, how many pairs can trade places, and what the numbers that can move save among themselves, raw and rescaled.
  Eighteen lists come from the binary reading: what a tick saves with the earlier ticks that have as many ones as it has
  (also along odd prime numbers only) and with those that have not, each raw and rescaled, and the running totals of
  these six, for the ticks up to 1,000; the numbers of binary words of up to 40 digits with a given number of ones, and
  the logarithms of the numbers of words of `2b` digits with `b` ones for `b` up to 2,000; and the saving that is lost
  when the two lowest or the two highest digits are exchanged in all numbers of 2 to 12 binary digits, raw and rescaled.
  None of the 30 lists gives both ratios within three times their errors. Fifteen of them could not have done so, as
  their sizes alone show: of the twelve, six are too narrow, at the length they were given, to hold the three masses or
  are whole numbers that stay below 285,101, and of the eighteen, nine are too narrow at the length they were given.
  Four more of the eighteen have only eleven numbers each, no three of them anywhere near the two ratios, so that five
  of the eighteen were really tested. Which lists could not fit was worked out only after the run for the twelve. For
  the eighteen the nine narrow lists were marked before the masses were used; that four more are too short was seen only
  in the run. For random ratios between 2 and 1,000 about 0.034 chance hits would be expected in the twelve lists and
  0.0007 in the eighteen; how both are counted was fixed before the runs. For ratios within about 10 % of the measured
  ones the figures are 0.0013 for the twelve (added after the run, with the 10 % chosen then) and 0.00003 for the
  eighteen (how it is counted was fixed beforehand). In the twelve lists most of these chance hits lie in lists that
  could not fit. Counted in errors, the closest of the twelve lists is 41 errors off, but it is a list of whole numbers
  whose largest number is 187,172, and three whole numbers up to there come no closer than about 3.3 errors, where 3 are
  allowed. Among the lists that could fit, the closest of the 50 lists above is 142 errors off, the closest of the
  twelve 775 errors and the closest of the eighteen 752 errors. The three numbers of the last are 18,564, 3,838,380 and
  64,512,240, with the ratios 206.765 and 16.807. The measured ratio 206.768 is known to two parts in a hundred million,
  so this is far off, and for 36 to 39 of 100 pairs of random ratios near the measured ones one of the eighteen lists is
  at least as close (near meaning each ratio within 2 %, within 10 % or within a factor 1.65, all three fixed
  beforehand). Nothing here says that particles are numbers that trade places, and other readings of numbers that trade
  places were not tried.
- **If the masses of electron, muon and tau are whole numbers of one unit, or one unit divided by whole numbers, and
  their ratios lie in the measured ranges, the largest of the three numbers is at least 285,101. And if the table of
  masses of three families does not change under any shuffle of the families, two of the three masses are equal, while a
  swap of only two families fixes no ratio of masses.** (`SMAnchor.whole_number_leptons_need_285101`,
  `SMAnchor.swappable_copies_have_two_values`, `SMAnchor.swappable_families_have_two_masses`,
  `SMAnchor.one_swap_keeps_the_difference`, `SMAnchor.one_swap_allows_any_three_values`) The ranges are 206.76826 to
  206.76830 for muon to electron and 16.8151 to 16.8203 for tau to muon; they contain the measured ratios with three
  times their errors. The whole numbers 82, 16,955 and 285,101 have these ratios, and so have 302,502, 1,463 and 87 if
  the masses are one unit divided by whole numbers; in both cases no three whole numbers with a smaller largest number
  do. So a list of whole numbers of one unit in which no number reaches 285,101 cannot hold the three masses, whatever
  it counts. Of the 50 and the twelve lists tried above, eight are of this kind, and for six of them it is the only
  reason why they could not fit, so their outcome was certain before they were run. The 2,895 rules of the first
  language were not sorted in this way, and some of them are of this kind too. The second half is about families that
  trade places instead of numbers. If the table of masses of some copies of a particle does not change when the copies
  are shuffled, the same shuffle on both sides and whatever the shuffle, it has one number on its diagonal and one
  number everywhere else, and the squares of the masses take at most two values, all but one of them equal. For three
  families this gives two equal masses, which electron, muon and tau do not have. If the table does not change under one
  swap of two copies, the difference of the two copies is a characteristic vector, and nothing follows for the values:
  every three real numbers are the characteristic values of such a table of three copies, and their squares are those of
  its table of squared masses, so that the masses are the three numbers without their signs. So neither the free shuffle
  of three families nor one swap of two of them gives the ratios 206.77 and 16.82. What one swap does fix is a
  direction. Applied to the table of the squared masses of the neutrinos, written for electron, muon and tau, and to the
  swap of muon and tau, it says that one neutrino is made of muon and tau in equal parts without any share of the
  electron. The smallest measured share of the electron in a neutrino, that in the third one, is 0.022 with an error of
  0.0007 (Particle Data Group 2026, table of leptons), about thirty errors away from zero. So in this plain form the
  swap does not hold in nature (a comparison made here, not formalised). That families trade places in place of numbers
  is again a reading chosen here. A swap of muon and tau is an old idea in the physics of neutrinos, known there as the
  mu–tau permutation symmetry. The review of Xing and Zhao (2016, eq. (1.1) and section 3.1) has the table of masses
  with this symmetry, with four free numbers for three masses, and one of its three neutrinos is made of muon and tau in
  equal parts and has no share of the electron; it says that the measured share of the electron requires going beyond
  this symmetry (p. 23). Nothing in this half is claimed to be new or found here.
- **If the ball grows by the same rule at every step and without a favourite among its states with a definite mass, only
  one list of masses is left for each number of steps, up to the unit and the middle. Electron, muon and tau do not fit
  into it without a further particle between the muon and the tau.** (`SMAnchor.no_favourite_leaves_one_function`,
  `SMAnchor.square_root_ties_have_no_favourite`, `SMAnchor.masses_rest_like_equal_charges`,
  `SMAnchor.no_favourite_leaves_no_big_gap`) "Without a favourite" means that every new direction is tied equally
  strongly to all states with a definite mass that are already there. "The same rule" means that this strength and the
  value of the new direction are the same at every step. Both are choices, and that the ball grows is a picture and not
  known physics. Each step then multiplies the polynomial of the masses by the variable and subtracts its slope. The
  masses sit like equal charges that push each other away and are pulled towards the middle, and so they are spread
  evenly. Up, charm and top, or down, strange and bottom, do not fit without a further particle either, because the top
  quark is about 270 times as heavy as the charm quark and the bottom quark about 50 times as heavy as the strange
  quark. By a program (for up to 1,000 steps and for the limit of very many, not formalised) electron, muon and tau
  would need at least eleven further particles in between. If the strength may change from step to step, large gaps are
  possible, but then they have been put in by hand. The polynomials and the charges are textbook knowledge, and no mass
  is explained.
- **Suppose that an energy depends on the two tables of the quarks alone and treats the three families alike, and matter
  and antimatter alike. With at most fourteenth powers it never fixes the mixing of a world in which matter and
  antimatter differ. With sixteenth powers it can be built for any three different masses of each kind, none of them
  zero, and for any sizes of the mixing.** (`SMAnchor.tenth_powers_leave_a_mass_open`,
  `SMAnchor.twelfth_powers_can_fix_three_masses`, `SMAnchor.seventh_powers_leave_a_mass_open`,
  `SMAnchor.eighth_powers_can_fix_three_masses`, `SMAnchor.fourteenth_powers_leave_the_mixing_open`,
  `SMAnchor.sixteenth_powers_can_fix_masses_and_mixing`) An energy means here a polynomial in the entries of the tables
  that could be lowest at the tables of our world, and not the energy of a measurement. That it does not fix the mixing
  means: as near as one likes there is another mixing, with the same masses, whose energy is not higher. For one kind of
  quark alone it turns earlier. Three different masses that are not zero are never fixed with at most tenth powers, and
  any three can be fixed with twelfth powers. If the energy notices the determinant of the table, these numbers are
  seven and eight. The reason is simple. A number that occurs only to the first power moves the energy along a straight
  line, and a straight line has no lowest point in its middle. Only from a certain height on can the square of this
  number occur. So up to these heights no such energy fixes all the numbers of the quarks, and from twelve, eight and
  sixteen powers on there is one for any numbers. The ones that are built here have the numbers put into them by hand.
  An energy whose own numbers are simple and that still gave the numbers of our world would be another matter, and
  nothing here rules it out. So this does not say that no energy sets the masses. It says that such an energy needs high
  powers if it is to fix all of these numbers, and that the question is then where its own numbers come from. In a
  theory that is meant to hold up to very high energies only powers up to four are usual, and small additions with
  higher powers of the two tables do not help: a quark without a mass stays without one (Fong and Nardi 2013, who cite
  an earlier proof). With further fields beside the two tables the count is another one: the same authors report such an
  energy with realistic masses and mixing of the quarks. No mass is explained here.
- **If the masses of the electron and the tau are among the zeros of a polynomial with whole numbers as coefficients,
  not all of them zero, one of these numbers has at least the size 58, whatever the unit of mass is.**
  (`SMAnchor.small_numbers_keep_zeros_together`, `SMAnchor.electron_and_tau_need_a_large_number`,
  `SMAnchor.three_leptons_need_a_larger_number`, `SMAnchor.energy_for_three_leptons_has_large_numbers`,
  `SMAnchor.large_numbers_fit_any_masses`) The thought behind this is that the masses could be the zeros of a function
  that is as simple as possible. The plainest meaning of simple is taken here: a polynomial whose coefficients are small
  whole numbers. This is a choice. Functions of other kinds are not covered, and neither are polynomials with other
  simple numbers such as `π` or square roots. The masses are those of particles at rest. If the degree is three and the
  third zero is the mass of the muon, one of the numbers has at least the size 90. If the zeros are the squares of the
  masses, as in the energy with twelfth powers above, these sizes are 3477 and 8000. This energy itself is not simple
  either. If its own three numbers are whole numbers in some unit, they are at least 829, 686,000 and 568,000,000 for
  the masses of electron, muon and tau. These are more digits than are known of the two ratios of these masses. So in
  this form the energy is a longer text than the two ratios that it gives. Nothing is said about how many digits are
  needed if its three numbers are fractions. With large whole numbers, on the other hand, some polynomial comes as near
  as one likes to any masses. So it says nothing by itself if one fits. A fit would be a sign of something only if the
  numbers in the polynomial had clearly fewer digits than the measured digits that it gets right, with everything
  counted that was tried. The counting behind this is the one of `SMAnchor.short_rules_predict_few`. A search by a
  program (not formalised) went through the polynomials of degree three with a first and a last coefficient of size up
  to 38. None of them has zeros whose two ratios agree with those of electron, muon and tau within two standard errors.
  The same holds for the squares of the masses with a first and a last coefficient up to 5. By chance one would expect a
  hit in about one of ten such double searches. So this excludes these polynomials, but it says little about others.
- **If no further fields help, the charges of whole families of quarks and leptons cancel in four dimensions and in no
  other even number of dimensions.** (`SMAnchor.from_six_dimensions_only_mirror_matter`,
  `SMAnchor.dimensions_where_charges_cancel`, `SMAnchor.families_fit_only_four_dimensions`,
  `SMAnchor.hypercharge_alone_wants_four_dimensions`, `SMAnchor.sizes_of_charge_in_many_dimensions`) Left-handed and
  right-handed matter feel the forces differently, and quantum theory allows this only if the charges cancel in a
  certain sum (no gauge anomaly). Which sum this is depends on the number of dimensions of space-time. From six
  dimensions on, the charges cancel only if all matter that feels one of the forces is its own mirror image, whatever
  the hypercharges are. The reason is that the sum then has room for two carriers of the strong force together with two
  of the weak force, and only the pairs of quarks feel both forces. With the charges of our world they cancel in four
  dimensions exactly if the number of left-handed copies minus the number of right-handed copies is the same for all
  five kinds, as was known. That means whole families or their mirror images, and besides them any matter that is its
  own mirror image. In two dimensions other mixtures are possible, but no whole families. In the first sentence, whole
  families means equally many copies of all five kinds, where each kind may be left-handed or right-handed. In four
  dimensions their charges cancel only if all five kinds have the same handedness, with antiquarks and positrons counted
  in place of quarks and electrons, as in our world or its mirror image. In every other even number of dimensions they
  cancel for no choice of handedness. The conditions are these. Space-time has one direction of time and an even number
  of dimensions, because with an odd number there is no difference between left-handed and right-handed. All matter has
  spin 1/2 and feels the three forces of our world. No further fields help to cancel. With such fields the literature
  also has quarks and leptons in six and more dimensions. If there are hidden dimensions, the statement is about matter
  that lives in all of them. This does not explain why our world has four dimensions. That was known beforehand, and the
  forces and the charges are put in. For one force of the kind of hypercharge, where the charge of a particle is one
  number, together with gravity there is a general count: in `4k` dimensions charged matter that is not its own mirror
  image needs charges of at least `k + 2` different sizes. The remark that the hypercharges of one family cancel in four
  dimensions only, if all particles have the same handedness, is due to W. Yin.
- **In the Standard Model or with supersymmetry, if the neutrinos are their own antiparticles, zeros, phases and many
  ratios in their table are the same at every energy in this range, to first order, and a neutrino without mass stays
  without mass.** (`SMAnchor.neutrino_table_only_stretches`, `SMAnchor.massless_neutrino_stays_massless`,
  `SMAnchor.weighted_neutrino_table_only_scales`, `SMAnchor.supersymmetric_neutrinos_keep_ratios`) The table is written
  in the frame in which the table of the electron, the muon and the tau is diagonal. In the Standard Model all ratios of
  its entries are the same at every energy, if each entry is first multiplied by the masses of its two charged
  particles. By counting (not formalised), nine combinations of the twelve numbers of electrons and neutrinos are the
  same at every energy: five ratios of sizes, three phases, and the combination of the three charged masses. Constants
  made of this table are in print since 2002 (Chang and Kuo). So a rule without an energy has more room here than among
  the quarks. This does not say that there is one.
- **Whether the lock is physical is a question for experiment.** The known particles allow all four groups
  `(U(1) × SU(2) × SU(3))/Γ`, `Γ ⊆ Z₆`, and local measurements on them cannot tell these apart (Gomes 2026). Magnetic
  monopoles can: in the notation of Alonso, Dimakou, Ha and Khoze (2025, §6.2), the monopole of smallest magnetic
  charge, `M₁`, is allowed only when `Γ = Z₆`, and for `Γ = Z₃`, `Z₂`, `1` the smallest are `M₂`, `M₃`, `M₆`
  (`SMAnchor.lock_monopole_iff`). So a monopole of one Dirac unit would leave only `Γ = Z₆`, and no monopole can refute
  it. A fractional charge works the other way round. With `Γ = Z_k` the particles without colour have the electric
  charges that are multiples of `k/6` (Koren and Martin 2024, §1; `SMAnchor.lock_free_charges`), and only `Γ = Z₆` keeps
  all of them whole (`SMAnchor.lock_whole_charges_iff`). So one particle without colour and with a charge that is not
  whole would refute `Γ = Z₆`, and with it this home, unless a second electromagnetic field that mixes with ours has
  shifted the charge (Holdom 1986); none can confirm it. Walls between regions of the hot early universe that differ in
  their colour and electromagnetic fields would refute `Γ = Z₆` as well: they exist for the three other groups only, and
  finding one would be hard (Bai and Yang 2026, pp. 3, 48 and 49). Neither measurement would single out the arithmetic,
  because every theory with the group `SU(5)` has `Γ = Z₆` too. The periods of the θ-angles and the quantisation of
  axion couplings also depend on `Γ` (Alonso, Chadha-Day, Dimakou, Ha and Khoze 2026). The arithmetic home above is the
  whole group of units of `ℤ[ω]`, so it is a home for `Γ = Z₆` alone; but a lock of order 3, that of `Γ = Z₃`, needs the
  same quadratic field `ℚ(√−3)` (`SMAnchor.quadratic_roots_of_unity`).
- **Of the four versions of the Standard Model's group, only the one with the whole lock of six is its own partner when
  electric and magnetic charges change places. This is no evidence for the lock, because nothing says that the forces of
  nature keep their form under this exchange.** The magnetic charges of a group are the electric charges of another one,
  its dual group, here called its partner (Goddard, Nuyts and Olive 1977, as quoted by Kapustin and Witten 2006, p. 2).
  In special theories, with much more symmetry than nature shows, it is expected that electric and magnetic charges can
  change places, and then a group is replaced by its partner (the same paper, pp. 2, 3 and 11). For `Γ = Z₆` the
  electric charges match the magnetic ones, and the charges of the force carriers go to those of their own partners
  (`SMAnchor.lock_of_six_own_partner`). For `Γ = 1`, `Z₂` and `Z₃` there is no such match
  (`SMAnchor.lock_own_partner_iff`). There a colour triplet or a weak doublet without any other charge is allowed. Three
  such triplets, or two such doublets, together have a charge that force carriers can make up, while a single one does
  not. Among the magnetic charges there is nothing of this kind. So if the forces of nature kept their form under the
  exchange, `Γ` would be `Z₆`. But nothing says that they do, and which `Γ` is real is open. The statement does not
  single out the Standard Model either, because every group `S(U(m) × U(m + 1))` is its own partner (by hand, see the
  item on the splits above). It was written after the answer was known. No source is known here for the comparison of
  the four versions, and it may well be known.

The statement that *no natural* arithmetic condition singles out the Standard Model is not proved, and is not a
mathematical statement until "natural" is fixed: any finite structure is singled out by an arithmetic description of
itself. What is proved is relative, as listed.

## A map of the rules that could set the masses

No result in this note gives a mass. But several of them say something about *rules* for the masses, and this section
puts these side by side. A rule is meant here in a wide sense: anything that says which masses the quarks, the electron,
the muon and the tau have, or how these masses are tied to each other or to other numbers. That there is no rule at all
cannot be proved, because a text that writes the numbers down is a rule as well (`SMAnchor.every_data_has_a_rule`). And
every method of proof that never errs has a length beyond which it cannot show that no rule of this length fits
(`SMAnchor.no_rule_cannot_be_proved`). What can be done is to rule out single kinds of rule. Which kinds are listed here
is a choice. The list is not complete, and a rule may belong to none of them.

**Ruled out**, each under the conditions that the named results state:

- *Counting.* A whole-number count that is defined for all strengths and masses and does not jump is the same for all of
  them (`SMAnchor.counts_miss_the_masses`).
- *Symmetry.* The symmetry that is left over by different masses, none of them zero, does not depend on the masses
  (`SMAnchor.leftover_symmetry_misses_masses`, `SMAnchor.quarks_leave_one_phase`).
- *The lowest point of a simple energy.* Take an energy with at most fourth powers that treats the three families alike.
  Where it rests, the quarks do not mix, if it notices the mixing at all (`SMAnchor.fourth_powers_no_mixing`). If it has
  no determinants, it does not fix three different masses of one kind either
  (`SMAnchor.fourth_powers_leave_three_open`). With more powers, up to fourteen, an energy of the two tables alone still
  does not fix the mixing of a world in which matter and antimatter differ, if it also treats these two alike
  (`SMAnchor.fourteenth_powers_leave_the_mixing_open`).
- *Standing still.* The strengths, the masses and the Higgs field's own number all stand still at the same energy only
  if all of them are zero (`SMAnchor.one_loop_rests_only_when_empty`), and they do not all come back to the same
  values at another energy either (`SMAnchor.numbers_never_come_back`). And as long as the quarks mix, the ratios of
  their masses and the numbers of their mixing cannot all stay the same when the energy changes
  (`SMAnchor.steady_ratios_forbid_mixing`).
- *One value at every energy.* No rule that is right at every energy and holds in a world with roughly our numbers sets
  the ratio of two masses to one value, and none sets a mass to one value if the mass is measured by the size of the
  Higgs field in the vacuum (`SMAnchor.no_rule_sets_a_mass_ratio`, `SMAnchor.no_rule_sets_a_mass`). The masses of the
  neutrinos are left aside, and rules for particles at rest are not meant.
- *Only multiplying.* The rule that a product of powers of masses, sizes of mixings and strengths has a certain value is
  not right at every energy in worlds like ours (`SMAnchor.no_product_is_right_at_every_energy`). Several such rules are
  not right together either, if none of them names the mixing or if all of them name nothing else
  (`SMAnchor.no_products_hold_together`).
- *Powers of one or two basic numbers.* If the three strengths are fixed powers of basic numbers at every energy, there
  are at least three basic numbers (`SMAnchor.strengths_need_basic_numbers`). With masses on the list as well there are
  at least as many basic numbers as there are masses and strengths on it (`SMAnchor.every_number_needs_a_basic_one`).
- *Tones of a flat space.* If the electron and the muon were two tones of one wave on a flat closed space, at least
  fifteen further tones of this wave would lie between the muon and the tau
  (`SMAnchor.electron_muon_tau_are_no_flat_tones`). No such particles have been seen.
- *The ball of all states by itself.* Every list of masses fits on it
  (`SMAnchor.every_list_of_masses_fits_on_one_ball`). So the masses come from the function on the ball. And this
  function cannot be as simple as one likes: if the difference between matter and antimatter comes from the masses and
  the mixing of the quarks, each of the two kinds of quarks has at least two special directions, and both together have
  at least three (`SMAnchor.antimatter_differs_needs_three_directions`).
- *One and the same rule at every step of a growing ball.* If this ball gains one direction after the other, always by
  the same rule and with ties that fade fast enough, its masses run together into one unbroken band
  (`SMAnchor.same_rule_gives_a_band`). Separate masses are possible with special steps
  (`SMAnchor.separate_masses_need_special_ticks`, `SMAnchor.special_ticks_can_give_any_masses`), with a value of its own
  for every step (`SMAnchor.masses_follow_the_own_values`) or with ties that never fade
  (`SMAnchor.endless_ties_can_give_any_giants`), but then they have been put in by hand. If the ties of a rule fade fast
  enough and all its masses lie above a positive bound, and the rule is then made weaker by the same factor at every
  step, the new masses form an endless ladder (`SMAnchor.fading_rule_gives_a_ladder`), which does not fit either. With
  ties that fade slowly the largest masses can stay apart by themselves, but for the ties `1/k^a` with `0 < a < 1` their
  ratios do not fit electron, muon and tau (by a program, not formalised). If every new direction is tied only to the
  one before, but each time in another way, every list of different masses is possible
  (`SMAnchor.any_different_masses_from_linked_ticks`): the growth alone chooses nothing. If each new direction is tied
  equally strongly to all states with a definite mass, and this strength and the value of the new direction are the same
  at every step, one list is left for each number of steps, up to the unit and the middle. Electron, muon and tau do not
  fit into it without a further particle between the muon and the tau (`SMAnchor.no_favourite_leaves_no_big_gap`).
- *A polynomial with small whole numbers.* If the masses of the electron and the tau are among the zeros of a polynomial
  with whole numbers as coefficients, not all of them zero, one of these has at least the size 58, whatever the unit of
  mass is (`SMAnchor.electron_and_tau_need_a_large_number`). For electron, muon and tau as the zeros of a polynomial of
  degree three it has at least the size 90 (`SMAnchor.three_leptons_need_a_larger_number`). With large enough whole
  numbers some polynomial comes as near as one likes to any masses (`SMAnchor.large_numbers_fit_any_masses`), so that
  one fits says nothing by itself.
- *Whole numbers that divide each other, or that are small.* If the numbers of a rule are whole and positive, and each
  of them divides all later ones, no two of them have a ratio between 206.7 and 206.8, which is where the ratio of the
  masses of muon and electron lies (`SMAnchor.whole_steps_are_not_our_masses`). Of this kind are the numbers of steps
  after which the clocks of more and more prime numbers, or of all whole numbers up to a bound, stand at the top
  together, and the numbers `n!` of shuffles of `n` things (`SMAnchor.alignment_rates_are_not_our_masses`,
  `SMAnchor.full_rounds_and_shuffle_counts_fail`). Without this condition whole numbers can have the measured ratios,
  but only large ones: if the masses of electron, muon and tau are whole numbers of one unit, or one unit divided by
  whole numbers, and their ratios lie in the measured ranges, the largest of the three numbers is at least 285,101
  (`SMAnchor.whole_number_leptons_need_285101`). The ratios are those of the particles at rest.
- *Families that trade places freely.* If the table of masses of the copies of a particle does not change under any
  shuffle of the copies, the same shuffle on both sides, all masses but one are equal
  (`SMAnchor.swappable_families_have_two_masses`). Electron, muon and tau have three different masses. If the table only
  has to stay the same when two of three copies are swapped, any three masses are possible: for every three real numbers
  there is such a table whose squared masses are the squares of these numbers
  (`SMAnchor.one_swap_allows_any_three_values`). So one swap fixes no ratio of masses.

The four entries from *standing still* to *powers of one or two basic numbers* are about the change of the numbers with
the energy. They hold to first order in the Standard Model and above the masses of all particles, and the last three of
them if the neutrinos have no mass or are their own antiparticles.

**Not ruled out.** Where an entry names results, these hold under the conditions that they state:

- *A rule for one named energy.* At one energy every list of masses, mixings and strengths is possible in which the
  three quarks of each kind have different masses, none of them zero (`SMAnchor.any_values_at_one_energy`), and all
  numbers of a world at one energy fix its numbers at the other energies that it reaches
  (`SMAnchor.one_energy_fixes_the_others`). The law of change does not say which energy the rule should name
  (`SMAnchor.the_law_names_no_energy`). So the rule has to take it from somewhere else, for example from the numbers of
  the world, as the energy at which two strengths are equal, or from gravity.
- *A rule that is only nearly right.* The ratio of two light masses of one kind hardly changes, for quarks under a
  further condition (`SMAnchor.lepton_ratio_is_nearly_steady`, `SMAnchor.quark_ratio_is_nearly_steady`). A well-known
  candidate says that the mixing between the up and the strange quark has about the size of the square root of the ratio
  of the masses of the down and the strange quark (Gatto, Sartori and Tonin 1968). Both sides change by less than 0.02 %
  from the mass of the top quark up to the Planck energy (by a program, not formalised). It ties known numbers to each
  other and does not say how large they are. Not every ratio is that steady: those of strange to bottom and of charm to
  top change by more than a tenth on the same way (by the same program).
- *A rule for rough sizes.* At one energy the ratios of the masses and the sizes of the mixings are roughly powers of
  one number, about 0.22 (Feruglio 2015, section 2; the idea goes back to Froggatt and Nielsen). The factors in front
  are left open, so this orders the numbers but does not fix them.
- *A rule for particles at rest*, each at its own energy. Koide's formula for the electron, the muon and the tau is one
  (`SMAnchor.koide_is_about_zeros`).
- *An equation that is right at every energy and leaves out the quarks, or the strengths, or the electron, the muon and
  the tau.* At most five independent ones fit together if each of them stays right by itself
  (`SMAnchor.separate_rules_are_at_most_five`), and they all follow five numbers that are the same at every energy
  (`SMAnchor.five_numbers_are_steady`, `SMAnchor.rules_without_one_group_follow_five_numbers`). So all that such an
  equation can do by itself is to say something about these five.
- *A rule that ties all three groups of numbers together*: the quarks, the electron and its relatives, and the
  strengths. There is an equation of this kind that is right at every energy
  (`SMAnchor.a_sixth_number_names_all_groups`). Nothing says which value its number should have. Several equations that
  leave out different groups and are right at every energy only together are not ruled out either.
- *A rule with a count that jumps, or with endlessly many counts* (`SMAnchor.counts_that_fix_a_mass_jump`,
  `SMAnchor.endless_counts_fix_without_jump`).
- *A richer energy, or one that does not treat the families alike.* For any three masses there is an energy that treats
  the families alike and is lowest at these masses (`SMAnchor.any_masses_from_some_energy`). With sixteenth powers there
  is one for any three different masses of each kind, none of them zero, and any sizes of the mixing
  (`SMAnchor.sixteenth_powers_can_fix_masses_and_mixing`). But the masses have been put into the energies that are built
  there by hand. Whether an energy whose own numbers are simple could be lowest at the masses of our world is open. The
  energy with twelfth powers that was built here is not simple for electron, muon and tau: if its own three numbers are
  whole numbers in some unit, they are at least 829, 686,000 and 568,000,000
  (`SMAnchor.energy_for_three_leptons_has_large_numbers`). So the question is where the numbers in the energy come from.
  With at most fourth powers and the determinants an energy can also rest at any three different masses of each kind,
  none of them zero, if its numbers are chosen for these masses, but then without mixing
  (`SMAnchor.determinants_let_any_masses_rest`). Further fields beside the tables change the count of the powers.
- *The shape of a hidden space.* The result on tones is about one wave on a flat space. On curved spaces of three or
  more dimensions every finite list of masses can be the beginning of the list of tones (Colin de Verdière, as named in
  the sources). Or each particle has its own place in the hidden space, and its mass measures how much its wave overlaps
  with others (Arkani-Hamed and Schmaltz 1999). Large differences between masses then come easily. But in both cases the
  shape or the places have to be chosen.
- *A pull in the law itself.* The law can draw worlds with different numbers at high energies towards each other, so
  that a number at low energies hardly depends on where it started (Schrempp and Wimmer 1996). That not everything
  stands still does not exclude this, because it is enough if one ratio settles. The pull is strong for heavy particles
  only. With the known particles alone it would give the Higgs particle about 156 GeV, for the mass of the top quark as
  it was measured in 1996. The measured value is 125 GeV.
- *Chance.* The masses may be one draw among many possible worlds, perhaps among those in which atoms and stars can
  form. Then there are likely sizes, but nothing stands behind the single values. The measured ones look like numbers
  that are drawn evenly on a logarithmic scale (Donoghue, Dutta and Ross 2006). None of the results here speaks for this
  or against it.

There are also two places that these results do not reach, or only in part:

- *Further particles and higher orders.* They change the law. The ratio of two masses still moves as long as they change
  the two paces by amounts that differ by less than the two paces do (`SMAnchor.small_additions_leave_ratios_moving`).
- *The neutrinos.* Their masses have not been measured one by one. If they are their own antiparticles, more of their
  numbers stay the same at every energy (`SMAnchor.neutrino_table_only_stretches`), and if one of them has no mass at
  one energy, one has none at any other (`SMAnchor.massless_neutrino_stays_massless`). If they get their masses from the
  Higgs field and two heavy partners that have masses of their own, as in the smallest matter named above, they are
  their own antiparticles, and one of them has no mass. With the measured gaps and mixings the effective mass in a rare
  decay of nuclei then lies in one of two windows (`SMAnchor.two_partners_leave_two_windows`). Experiments can refute
  this.

Where the results named in the last two lists are about the change with the energy, they too hold to first order only,
above the masses of all particles, and, except for those on small additions and on the neutrinos themselves, if the
neutrinos have no mass or are their own antiparticles.

Read the other way round: suppose that a rule gives one fixed number for how many times heavier one of these particles
is than another, the neutrinos aside. Then it is meant for one energy or for particles at rest, or it is only nearly
right, or the law of change is not the one that is used here. A rule that is exactly right at every energy can only tie
such a ratio to other numbers that change as well. Nothing of this is an anchor, and that a kind of rule is not ruled
out does not mean that there is such a rule in nature. For the group of the forces and for the kinds of matter the
question is another one. There are rules that give them, and all of these were found with the answer in view.

## Source

- The global form `(U(1) × SU(2) × SU(3))/Γ`, `Γ ⊆ Z₆`, and the groups allowed by the particles' charges: J. Hucks,
  *Global structure of the standard model, anomalies, and charge quantization*, Phys. Rev. D 43 (1991), 2709, abstract,
  which names the four groups and calls `S(U(3) × U(2))` the most likely; I. Agricola, *Covering groups of the gauge
  group for the standard elementary particle model*, arXiv hep-th/9801011 (1998), which finds them by congruences of
  quantum numbers and proposes the smallest one that the known particles allow, `Γ = Z₆`; D. Tong, *Line operators in
  the Standard Model*, arXiv 1705.01853 (2017).
- Hypercharge from anomaly cancellation in one family: C. Q. Geng and R. E. Marshak, Phys. Rev. D 39 (1989), 693; J. A.
  Minahan, P. Ramond and R. C. Warner, Phys. Rev. D 41 (1990), 715; N. Lohitsiri and D. Tong, *Hypercharge quantisation
  and Fermat's last theorem*, SciPost Phys. 8 (2020), 009, where the equations become `x³ + y³ = z³`; formalised in part
  by J. Tooby-Smith, *HepLean: digitalising high energy physics*, arXiv 2405.08863 (2024), §3.3. With charges that may
  differ among three families: T. Bandyopadhyay, *Monopole cores single out the Standard Model hypercharge*, arXiv
  2612.00218 (2026), abstract, section S6 with Table SI (the smallest charges) and section S7 (the smallest monopole
  with the fewest one-handed modes).
- The kernel for `S(U(m) × U(n))`: J. M. Møller, *The fundamental group and covering spaces*, arXiv 1106.5650 (2011), p.
  31; its order: M. Blau, F. Hussain and G. Thompson, *Grassmannian topological Kazama–Suzuki models and cohomology*,
  arXiv hep-th/9510194 (1996), appendix A.2. The units of `ℤ[ω]` beside the centre of `SU(3) × SU(2)`: P. Ogonowski,
  *Protected reconstruction from Codazzi defects: equianharmonic quantization and a minimal Standard-Model carrier*,
  arXiv 2606.12693 (version 3, 2026), §3.5.
- Roots of unity in quadratic fields, and `φ(n) ≤ 2`: textbook (the crystallographic restriction).
- The smallest consistent matter: C. D. Froggatt, D. J. Smith and H. B. Nielsen, *Extending the Standard Model using
  charge quantisation rules*, arXiv hep-ph/9605251 (1996), appendix A.3; with charges read only as odd or even, C. D.
  Froggatt, H. B. Nielsen and Y. Takanishi, *Neutrino oscillations in extended Anti-GUT model*, arXiv hep-ph/0011168
  (2000), section XIV (at least four charges, and then fifteen particles); P. H. Frampton and R. N. Mohapatra, Phys.
  Rev. D 50 (1994), 3569, arXiv hep-ph/9312230. In `SU(n)`: E. Eichten, K. Kang and I.-G. Koh, *Anomaly free complex
  representations in SU(N)*, J. Math. Phys. 23 (1982), 2529, abstract. In all simple groups: G. Cacciapaglia, A.
  Deandrea, K. Kollias and F. Sannino, *Selection toolkit for standard and non-standard GUTs*, arXiv 2507.06368 (v3,
  2026), Table I.
- What the group and its family leave open: F. Takahashi et al. (Particle Data Group), Int. J. Mod. Phys. A 41, 2630011
  (2026), review 12 (A. Ceccucci, Z. Ligeti and Y. Sakai, revised March 2026), eqs. (12.1) and (12.2), for the couplings
  to the Higgs field as `3 × 3` complex matrices from which the quark masses and mixings arise; textbook for the
  invariant products of two weak doublets, for the three separate strengths of a group with three factors, and for lower
  limits, upper limits and balances. The statements for `N` families and for demands were not found in this form in the
  sources read, and they are elementary.
- Observing the global form: H. Gomes, *Geometry first and the global form of the Standard Model gauge group*, arXiv
  2612.29358 (2026); R. Alonso, D. Dimakou, Y. Ha and V. V. Khoze, *Charge quantisation, monopoles and emergent
  symmetry in the Standard Model and its embeddings*, JHEP 12 (2025), 121, arXiv 2507.01777; R. Alonso,
  F. Chadha-Day, D. Dimakou, Y. Ha and V. V. Khoze, *Dyonic lattices, θ-angles and axions in the Standard Model*, arXiv
  2606.20319 (2026); D. Tong, *Line operators in the Standard Model* (above), §3.2 (the smallest monopole for each `Γ`);
  S. Koren and A. Martin, *Fractionally charged particles at the energy frontier: the SM gauge group and one-form global
  symmetry*, arXiv 2406.17850 (2024), §1 (particles seen alone have charges that are multiples of `n/6` when `Γ = Z_n`)
  and §6.3 (what each fractional charge would rule out, and that a finer unit of charge is conceivable); B. Holdom, *Two
  U(1)'s and epsilon charge shifts*, Phys. Lett. B 166 (1986), 196–198, abstract (a new `U(1)` can shift the electric
  charges of new particles).
- Families from the trace anomaly: L. Boyle and N. Turok, *Cancelling the vacuum energy and Weyl anomaly in the
  standard model with dimension-zero scalar fields*, arXiv 2110.06258 (2021, revised 2022), eqs. (13), (16a), (16b)
  and (17).
- The same ratio from the two trace anomalies: G. de Berredo-Peixoto and I. L. Shapiro, *On the high derivative
  fermionic operator and trace anomaly*, arXiv hep-th/0101158 (2001), eqs. (36)–(38).
- The critique: J. M. Cline and A. Hell, *Pathologies of dimension-zero scalar fields*, arXiv 2603.05683 (2026).
- Later work: L. Boyle, N. Turok and V. Vaibhav, *Fixed points of classical gravity coupled with a Standard-Model-like
  theory*, arXiv 2509.09346 (2025); S. Bateman and N. Turok, *Escape from Ostrogradsky via hidden ghost parity*,
  arXiv 2607.00096 (2026).
- Exterior-algebra families and the exceptional role of `SU(3)`: G. Roepstorff, *A class of anomaly-free gauge
  theories*, arXiv hep-th/0005079 (2000).
- The Standard Model family as the exterior algebra of `C^5`: J. C. Baez and J. Huerta, *The algebra of grand unified
  theories*, Bull. Amer. Math. Soc. 47 (2010), 483, arXiv 0904.1556. Families from spinors: F. Wilczek and A. Zee,
  *Families from spinors*, Phys. Rev. D 25 (1982), 553.
- The cell of the force grid: M. Koca, N. Ozdes Koca and A. Al-Siyabi, *SU(5) grand unified theory, its polytopes and
  5-fold symmetric aperiodic tiling*, arXiv 1611.01018 (2016), pp. 1, 2 and 7 (the thirty corners of the cell for five
  places are the charges of `5̄ + 10` and of their antiparticles, and the cell is the dual of the shape with the charges
  of the twenty charged force carriers as corners); M. Kim, *Algebraic characterization of the Voronoi cell structure of
  the `A_n` lattice*, arXiv 2304.10186 (2023), p. 13, Lemma 10 (the cell is the projection of the unit cube along its
  diagonal); P. Cellini and M. Marietti, *Polar root polytopes that are zonotopes*, arXiv 1502.06377 (2015), pp. 2–4
  (the polar body as a union of alcoves, and the root systems for which it is the shadow of a cube). The farthest points
  of these grids are textbook. The table of one family as a code of five binary digits, with the left-handed particles
  at the even places: Baez and Huerta, in the entry on the exterior algebra of `C^5`, p. 41 of the arXiv version, Table
  4.
- Light beside a strong force: C. Quigg and R. Shrock, *Gedanken worlds without Higgs: QCD-induced electroweak symmetry
  breaking*, Phys. Rev. D 79 (2009), 096002, arXiv 0901.3958, pp. 4 and 15; C. A. de S. Pires, *Remark on the vectorlike
  nature of the electromagnetism and the electric charge quantization*, Phys. Rev. D 60 (1999), 075013, arXiv
  hep-ph/9902406, §I.
- Light, heavy matter and one Higgs field: B. Gato-Rivera and A. N. Schellekens, *GUTs without guts*, Nucl. Phys. B 883
  (2014), 529, arXiv 1401.1782, sections 4.2.4–4.2.6; Y. Tosa and S. Okubo, *How unique are SU(5) and SO(10) grand
  unified theories?*, Phys. Rev. D 23 (1981), 2486 (abstract).
- Pieces with a slope: P. Scholze and J. Weinstein, *Berkeley Lectures on p-adic Geometry*, Annals of Mathematics
  Studies 207 (2020), Lecture 12 (pp. 98 and 100) and Remark 13.4.2; A. Caraiani and P. Scholze, *On the generic part of
  the cohomology of compact unitary Shimura varieties*, arXiv 1511.02418 (2015), section 4.1, which credits the maps
  between pieces to C.-L. Chai and F. Oort, and the proof of Proposition 4.2.11 (p. 49).
- Pieces that balance and close up: H. Verlinde and M. Wijnholt, *Building the standard model on a D3-brane*, JHEP 01
  (2007), 106, arXiv hep-th/0508089, p. 4 (rule (c), the balance in number); P. Anastasopoulos, T. P. T. Dijkstra, E.
  Kiritsis and A. N. Schellekens, *Orientifolds, hypercharge embeddings and the Standard Model*, Nucl. Phys. B 759
  (2006), 83, arXiv hep-th/0605226, p. 17 (the table of arrows for three copies); M. Fukae, Y. Yamada and S.-K. Yang,
  *Mordell–Weil lattice via string junctions*, Nucl. Phys. B 572 (2000), 71, arXiv hep-th/9909122, section 3 (the exact
  return, `K = 1`) and Table 2, numbers 63 and 68, for the cases of K. Oguiso and T. Shioda, Comment. Math. Univ. St.
  Pauli 40 (1991), 83; M. Schütt and T. Shioda, *Elliptic surfaces*, arXiv 0907.0298 (2009), sections 9.4, 9.5 and 10,
  which credits the list to A. Beauville, C. R. Acad. Sci. Paris 294 (1982), 657, and the case of at most three singular
  fibres to U. Schmickler-Hirzebruch (Münster, 1985); for arrows as pairings of charges, for trace two and for the
  multiples of three with three kinds of brane, B. Feng, A. Hanany, Y.-H. He and A. Iqbal, *Quiver theories, soliton
  spectra and Picard–Lefschetz transformations*, JHEP 02 (2003), 056, arXiv hep-th/0206152, p. 15 (eqs. (4.2) to (4.5))
  and pp. 28 to 30 (section 6.2), who credit the equation to F. Cachazo, B. Fiol, K. Intriligator, S. Katz and C. Vafa,
  arXiv hep-th/0110028 (2001); for four kinds of brane, C. P. Herzog, *Exceptional collections and del Pezzo gauge
  theories*, JHEP 04 (2004), 069, arXiv hep-th/0310262, eqs. (33) and (34), and L. de Thanhoffer de Volcsey and M. Van
  den Bergh, *On an analogue of the Markov equation for exceptional collections of length 4*, arXiv 1607.04246 (2016),
  eq. (1.3) and Theorem A; on the balance in number with the ranks as weights and on hypercharge as the only light force
  of its kind, M. Buican, D. Malyshev, D. R. Morrison, H. Verlinde and M. Wijnholt, *D-branes at singularities,
  compactification, and hypercharge*, JHEP 01 (2007), 107, arXiv hep-th/0610007, abstract, eq. (5) and pp. 7, 14 and 23;
  on the modular curve `X(3)` and on the point `ℂ³/ℤ₃`, C. Closset and H. Magureanu, *The U-plane of rank-one 4d N = 2
  KK theories*, SciPost Phys. 12 (2022), 065, arXiv 2107.03509, Table 7, p. 55 and pp. 96 and 97; the equation
  `x² + y² + z² = u x y z` goes back to A. Markov (1879) and A. Hurwitz (1907).
- The triangle, going round, and equations with breaks: S. Cecotti and C. Vafa, *On classification of N = 2
  supersymmetric theories*, Commun. Math. Phys. 158 (1993), 569, arXiv hep-th/9211097, pp. 48 and 54 to 57; L. E.
  Ibáñez, *A chiral D = 4, N = 1 string vacuum with a finite low energy effective field theory*, JHEP 07 (1998), 002,
  arXiv hep-th/9802103, p. 3; M. Scharlemann, *Subgroups of SL(2, R) freely generated by three parabolic elements*,
  Linear and Multilinear Algebra 7 (1979), 177, Theorem 2.2 (p. 183) and Proposition 3.3 (p. 186), who credits the case
  of two shears to I. N. Sanov (1947); H. Frasch, Math. Ann. 108 (1933), 229, p. 245; M. Schütt and T. Shioda, *Elliptic
  surfaces*, arXiv 0907.0298 (2009), pp. 10 and 11 (Kodaira's list), p. 22 (Theorem 5.2 and the remark after it), p. 34
  (isogenous surfaces) and pp. 43 and 44; O. Nash, *On Klein's icosahedral solution of the quintic*, arXiv 1308.0955
  (2013), eq. (2.7); the ABC theorem for polynomials (R. C. Mason and W. W. Stothers) as formalised in Mathlib by J.
  Baek and S. Lee; D. Auroux, *Factorizations in SL(2, ℤ) and simple examples of inequivalent Stein fillings*, arXiv
  1311.0847 (2013), p. 1 and section 2.2 (twelve for one full turn, the theorem of B. Moishezon and R. Livné, and the
  group of the braids of three strands above the tables); C. Closset and H. Magureanu, *The U-plane of rank-one 4d N = 2
  KK theories*, SciPost Phys. 12 (2022), 065, arXiv 2107.03509, eq. (2.22), Table 4, pp. 22, 56 and 92 and eqs. (6.30)
  and (6.35), and *Reading between the rational sections: Global structures of 4d N = 2 KK theories*, arXiv 2308.10225
  (2023), pp. 48 and 49; N. Hajouji and P.-K. Oehlmann, *Modular Curves and Mordell-Weil Torsion in F-theory*, arXiv
  1910.04095 (2019), p. 12; V. Braun, B. A. Ovrut, T. Pantev and R. Reinbacher, *Elliptic Calabi–Yau threefolds with
  `ℤ₃ × ℤ₃` Wilson lines*, arXiv hep-th/0410055 (2004), p. 21; C. Vafa, *Evidence for F-theory*, Nucl. Phys. B 469
  (1996), 403, arXiv hep-th/9602022, pp. 3 and 4; A. M. Uranga, *Local models for intersecting brane worlds*, JHEP 12
  (2002), 058, arXiv hep-th/0208014, pp. 4, 6, 20 and 22.
- Ranks of four pieces: S. Mizoguchi and T. Oikawa, *Error-correcting codes over the Mordell-Weil groups of extremal
  rational elliptic surfaces and the `E₈` lattice*, arXiv 2603.08102 (2026), pp. 4 and 9; A. Marrani and D. Corradetti,
  *Okubo algebras and exceptional periodicity: tetracode gradings, root-lattice obstructions and Clifford cones*, arXiv
  2610.18643 (2026), p. 4; Y. Zhang, *Congruence and uniqueness of certain Markoff numbers*, arXiv math/0612620 (2006),
  p. 2 (in the proof of Theorem B, which is credited to G. Frobenius, 1913); for the ranks at the point `ℂ³/ℤ₃` the
  paper of Feng, Hanany, He and Iqbal named above, eqs. (6.3) and (6.4).
- Light beside a strong force on such pieces: D. Cremades, L. E. Ibáñez and F. Marchesano, *Intersecting brane models of
  particle physics and the Higgs mechanism*, JHEP 07 (2002), 022, arXiv hep-th/0203160, pp. 3, 48 and 49; L. E. Ibáñez,
  F. Marchesano and R. Rabadán, *Getting just the Standard Model at intersecting branes*, JHEP 11 (2001), 002, arXiv
  hep-th/0105155, pp. 5, 6 and 8; J. J. Heckman, C. Vafa, H. Verlinde and M. Wijnholt, *Cascading to the MSSM*, JHEP 06
  (2008), 016, arXiv 0711.0387, p. 10; D. Berenstein and S. Pinansky, *The minimal quiver Standard Model*, Phys. Rev. D
  75 (2007), 095009, arXiv hep-th/0610104, p. 2; F. Cachazo, S. Katz and C. Vafa, *Geometric transitions and N = 1
  quiver theories*, arXiv hep-th/0108120 (2001), pp. 6 and 7; F. Marchesano, B. Schellekens and T. Weigand, *D-brane and
  F-theory model building*, arXiv 2212.07443 (2022), p. 16; A. N. Schellekens, *Symmetry breaking by bi-fundamentals*,
  Phys. Rev. D 97 (2018), 056007, arXiv 1711.04656, p. 4; M. Cvetič, D. Klevers, D. K. Mayorga Peña, P.-K. Oehlmann and
  J. Reuter, *Three-family particle physics models from global F-theory compactifications*, JHEP 08 (2015), 087, arXiv
  1503.02068, pp. 4 and 15; and the papers of Verlinde and Wijnholt (2007), pp. 24 and 25, of Anastasopoulos and others
  (2006), pp. 17 and 18, and of Gato-Rivera and Schellekens (2014), p. 56, named above.
- The lock and the group of such pieces: M. Berasaluce-González, L. E. Ibáñez, P. Soler and A. M. Uranga, *Discrete
  gauge symmetries in D-brane models*, JHEP 12 (2011), 113, arXiv 1106.4169, eqs. (2.9) and (2.14) and p. 18; B. A.
  Burrington, J. T. Liu, M. Mahato and L. A. Pando Zayas, *Finite Heisenberg groups and Seiberg dualities in quiver
  gauge theories*, Nucl. Phys. B 757 (2006), 1, arXiv hep-th/0604092, eq. (2.7); P. Anastasopoulos, M. Cvetič, R.
  Richter and P. K. S. Vaudrevange, *String constraints on discrete symmetries in MSSM type II quivers*, JHEP 03 (2013),
  011, arXiv 1211.1017, eq. (3.13) and p. 15; that what survives is some copies of `U(1)` times a finite group, R. Arai,
  S. Fujiwara, Y. Imamura and T. Mori, *Finite N corrections to the superconformal index of toric quiver gauge
  theories*, PTEP 2020 (2020), 043B09, arXiv 1911.10794, pp. 7 and 38; A. N. Schellekens, *Life at the interface of
  particle physics and string theory*, Rev. Mod. Phys. 85 (2013), 1491, arXiv 1306.5083, p. 30; K. Intriligator and B.
  Wecht, *Baryon charges in 4D superconformal field theories and their AdS duals*, Commun. Math. Phys. 245 (2004), 407,
  arXiv hep-th/0305046, p. 19; and the papers of Anastasopoulos and others (2006), p. 19, of Gato-Rivera and Schellekens
  (2014), p. 48, and of Buican and others (2007), p. 7, named above.
- Pieces with images in a mirror: R. Blumenhagen, L. Görlich, B. Körs and D. Lüst, *Noncommutative compactifications of
  type I strings on tori with magnetic background flux*, JHEP 10 (2000), 006, arXiv hep-th/0007024, pp. 18 and 19; R.
  Blumenhagen, B. Körs and D. Lüst, *Type I strings with F- and B-flux*, JHEP 02 (2001), 030, arXiv hep-th/0012156, pp.
  6 and 8; A. Degtyarev and N. Salepci, *Products of pairs of Dehn twists and maximal real Lefschetz fibrations*, Nagoya
  Math. J. 210 (2013), 83, arXiv 1110.4093, p. 7 and Theorem 4.9; N. Salepci, *Classification of totally real elliptic
  Lefschetz fibrations via necklace diagrams*, J. Knot Theory Ramifications 21 (2012), 1250089, arXiv 1104.1794, Lemma
  3.6; M. R. Douglas and W. Taylor, *The landscape of intersecting brane models*, JHEP 01 (2007), 031, arXiv
  hep-th/0606109, p. 37; S. Franco, A. Hanany, D. Krefl, J. Park, A. M. Uranga and D. Vegh, *Dimers and orientifolds*,
  JHEP 09 (2007), 075, arXiv 0707.0298, pp. 43 and 44; J. D. Lykken, E. Poppitz and S. P. Trivedi, *Branes with GUTs and
  supersymmetry breaking*, Nucl. Phys. B 543 (1999), 105, arXiv hep-th/9806080, p. 8; R. Foot, H. N. Long and T. A.
  Tran, *`SU(3)_L ⊗ U(1)_N` and `SU(4)_L ⊗ U(1)_N` gauge models with right-handed neutrinos*, Phys. Rev. D 50 (1994),
  R34, arXiv hep-ph/9402243, abstract and p. 3; A. Addazi, J. W. F. Valle and C. A. Vaquera-Araujo, *String completion
  of an `SU(3)_c ⊗ SU(3)_L ⊗ U(1)_X` electroweak model*, Phys. Lett. B 759 (2016), 471, arXiv 1604.02117, p. 4; and the
  papers of Berenstein and Pinansky (2007), p. 2, of Heckman and others (2008), pp. 10 to 12, of Anastasopoulos and
  others (2006), pp. 27 and 28, of Anastasopoulos and others (2013), eqs. (3.2) and (3.9) and Table 4, named above, and
  of Aldazabal and others (2000), p. 29, named below.
- More than four pieces: R. İ. Baykur and N. Hamada, *Lefschetz fibrations with arbitrary signature*, arXiv 2010.11916
  (2020), p. 28, where products of conjugated factorizations of the identity are twisted fibre sums; the paper of Auroux
  (2013) named above, section 2.2 and p. 7; and O. DeWolfe, T. Hauer, A. Iqbal and B. Zwiebach, *Uncovering infinite
  symmetries on [p, q] 7-branes: Kac–Moody algebras and beyond*, Adv. Theor. Math. Phys. 3 (1999), 1835–1891,
  hep-th/9812209, p. 19, where two sets of twelve seven-branes that close up make the closed space with twenty-four.
- Like arrows at a singular point: G. Aldazabal, L. E. Ibáñez, F. Quevedo and A. M. Uranga, *D-branes at singularities:
  a bottom-up approach to the string embedding of the standard model*, JHEP 08 (2000), 002, arXiv hep-th/0005067,
  section 3.1 (p. 13), eq. (B.2) and p. 57 (at most three families with a supersymmetry, four without); S. Krippendorf,
  M. J. Dolan, A. Maharana and F. Quevedo, *D-branes at toric singularities: model building, Yukawa couplings and
  flavour physics*, JHEP 06 (2010), 092, arXiv 1002.1790, p. 4.
- The two limits for the number of families: M. Kobayashi and T. Maskawa, *CP-violation in the renormalizable theory of
  weak interaction*, Prog. Theor. Phys. 49 (1973), 652, honoured by the Nobel Prize in Physics 2008 "for the discovery
  of the origin of the broken symmetry which predicts the existence of at least three families of quarks in nature"
  (nobelprize.org); Y. Nir, *CP violation in meson decays*, arXiv hep-ph/0510413 (2005), pp. 14 and 16 (the choice of
  the phases, eq. (42), the number that does not change with them, eq. (54), and when matter and antimatter differ, eq.
  (56)); Particle Data Group, review *CKM quark-mixing matrix* (2025), pp. 12 and 13 (the fit with three families, and
  the value of this number). The limit from above for branes at toric singular points: the paper of Krippendorf, Dolan,
  Maharana and Quevedo named above, p. 4.
- The quarks as a curve and a point on it: M. P. Bento, J. P. Silva and A. Trautner, *The basis invariant flavor
  puzzle*, arXiv 2308.00019 (2023), pp. 5 and 6, eqs. (2.11) and (2.14) (C. Jarlskog's determinant, up to a factor, as
  the only basic number that does not depend on the basis and tells matter from antimatter, and the relation between its
  square and eight others); A. Beauville, *Determinantal hypersurfaces*, arXiv math/9910030 (1999), p. 1 (to write the
  equation of a curve as a determinant is the same as to choose a line bundle of a certain type on it); D. Plaumann and
  C. Vinzant, *Determinantal representations of hyperbolic plane curves: an elementary approach*, arXiv 1207.7047
  (2012), p. 1 (the same with Hermitian tables, and which plane curves have such an equation).
- The masses on four stacks: I. Antoniadis, E. Kiritsis and T. N. Tomaras, *A D-brane alternative to unification*, arXiv
  hep-ph/0004214 (2000), p. 7, eqs. (11) and (12) (the two versions of the model); H. E. Logan and D. MacLennan,
  *Charged Higgs phenomenology in the flipped two Higgs doublet model*, arXiv 1002.4916 (2010), abstract; CMS
  Collaboration, *Combined measurements and interpretations of Higgs boson production and decay rates in proton-proton
  collisions at √s = 13 TeV*, arXiv 2602.18611 (2026), table 10. Extra doublets, and how images avoid them: the paper of
  Ibáñez, Marchesano and Rabadán named above, pp. 5 and 6. The light particle that is left over: I. Antoniadis, E.
  Kiritsis, J. Rizos and T. N. Tomaras, *D-branes and the standard model*, arXiv hep-th/0210263 (2002), p. 19; Particle
  Data Group, review 89, *Axions and other similar particles* (2025), p. 1. Masses of neutrinos without right-handed
  ones: Particle Data Group, review 14, *Neutrino masses, mixing, and oscillations* (2025), pp. 5 and 6, eqs. (14.22) to
  (14.24), and on the search for a decay without neutrinos pp. 43 and 44. New charged particles: Particle Data Group,
  summary table *Leptons* (2025), heavy charged lepton searches. The energy of the strings: CMS Collaboration, *Search
  for high mass dijet resonances with a new background prediction method in proton-proton collisions at √s = 13 TeV*, J.
  High Energy Phys. 05 (2020), 033, arXiv 1911.03947, table 1, with the strings of L. A. Anchordoqui, H. Goldberg, D.
  Lüst, S. Nawata, S. Stieberger and T. R. Taylor, *Dijet signals for low mass strings at the LHC*, arXiv 0808.0497
  (2008), abstract. Effects from outside the stacks: R. Blumenhagen, M. Cvetič and T. Weigand, *Spacetime instanton
  corrections in 4D string vacua: the seesaw mechanism for D-brane models*, Nucl. Phys. B 771 (2007), 113, arXiv
  hep-th/0609191, abstract.
- Masses for every known particle, and for every further one: the paper of Berenstein and Pinansky named above, pp. 1 to
  4 (the stacks, the masses, eq. (1), the new heavy particle, whose coupling to quarks is close to `g₃/√6`, and the
  remark on neutrinos); the paper of the CMS Collaboration on dijet resonances named above, figure 11 and eq. (5), and
  for lighter ones CMS Collaboration, *Search for low-mass resonances decaying into a quark-antiquark pair produced with
  an initial-state radiation photon in proton-proton collisions at √s = 13 TeV*, arXiv 2612.13898 (2026), figure 6
  (`0.01` to `0.15 TeV`), CMS Collaboration, *Search for low mass vector resonances decaying into quark-antiquark pairs
  in proton-proton collisions at √s = 13 TeV*, arXiv 1909.04114 (2019), summary (`0.05` to `0.45 TeV`), and ATLAS
  Collaboration, *Search for electroweak-scale dijet resonances using trigger-level analysis with the ATLAS detector in
  132 fb⁻¹ of pp collisions at √s = 13 TeV*, Phys. Rev. D 112 (2025), 092015, arXiv 2509.01219, figure 9 (`0.375` to
  `1.8 TeV`); ATLAS Collaboration, *Search for new resonances in mass distributions of jet pairs using 139 fb⁻¹ of pp
  collisions at √s = 13 TeV with the ATLAS detector*, J. High Energy Phys. 03 (2020), 145, arXiv 1910.08447, figure 5
  and table 2; Particle Data Group, review *Electroweak model and constraints on new physics* (2026), p. 45 (a fourth
  family, and new doublets with a mass from elsewhere).
- Three stacks and one further place: the paper of Berenstein and Pinansky named above, p. 2 (the stacks and their
  matter), and that of Ibáñez, Marchesano and Rabadán, p. 8 (which combinations of abelian charges can have a massless
  force).
- The fewest branes: the papers of Berenstein and Pinansky and of Ibáñez, Marchesano and Rabadán named above, for the
  stacks and for massless forces, and that of Gato-Rivera and Schellekens (2014), for the demands on light and on
  charged matter. That a brane and an antibrane on top of each other are unstable: A. Sen, *Tachyon condensation on the
  brane antibrane system*, JHEP 08 (1998), 012, arXiv hep-th/9805170, abstract.
- The equation behind ten branes: the survey of Schütt and Shioda named above, Theorem 9.2 with the table of four breaks
  (p. 44), which credits R. Miranda and U. Persson, *On extremal rational elliptic surfaces*, Math. Z. 193 (1986), 537,
  section 10.6 (p. 47) for the number of free numbers, and section 12.14 (p. 66) for two full turns and six breaks.
- One full turn with a mirror: the papers of Kobayashi and Maskawa and of Sen named above; M. Wijnholt, *Geometry of
  particle physics*, arXiv hep-th/0703047 (2007), p. 6, footnote 5 (models whose right-handed quarks are strings between
  the strong stack and its image are "problematic at the level of interactions"); C. P. Herzog and J. Walcher,
  *Dibaryons from exceptional collections*, arXiv hep-th/0306298 (2003), p. 35 (the rank and the degree of the sheaves
  in one block are coprime, after S. A. Kuleshov and D. O. Orlov). For branes at toric singular points without images an
  upper limit of three families is known, with one exception: the paper of Krippendorf, Dolan, Maharana and Quevedo
  named above, p. 4.
- Two full turns with a mirror: the papers of Vafa, of Sen and of Berenstein and Pinansky named above.
- One strong stack for each family: P. Agrawal and K. Howe, *A flavorful factoring of the strong CP problem*, J. High
  Energy Phys. 12 (2018), 035, arXiv 1712.05803, abstract, pp. 5 and 6 (each family of quarks has a strong force of its
  own, and fields that belong to two of them merge the three into one) and p. 9 (what a mixing of the quarks then
  needs). The measured mixing: Particle Data Group 2025, review 12, *CKM quark-mixing matrix*, p. 12, eq. (12.27), and
  review 14, *Neutrino masses, mixing, and oscillations*, p. 37, table 14.7. That single branes at one point have simple
  charges: the paper of Herzog and Walcher named above.
- All stacks at one point: T. Hauer and A. Iqbal, *Del Pezzo surfaces and affine 7-brane backgrounds*, J. High Energy
  Phys. 01 (2000), 043, arXiv hep-th/9910054, pp. 5 and 6 (the projective plane blown up at `N` points has `N + 3`
  branes, and one trip round them leaves a shear by `9 − N` steps); M. Wijnholt, *Geometry of particle physics*, Adv.
  Theor. Math. Phys. 13 (2009), 947–990, arXiv hep-th/0703047, p. 8 (which surfaces can shrink to such a point) and pp.
  14 to 22 (mirrors there, and a model with eight places that holds one family and gets three by binding branes). That
  single branes there have simple charges: the paper of Herzog and Walcher named above. The limit at toric points: the
  paper of Krippendorf, Dolan, Maharana and Quevedo named above.
- Which stacks can stay together at one point: P. S. Aspinwall and I. V. Melnikov, *D-branes on vanishing del Pezzo
  surfaces*, J. High Energy Phys. 12 (2004), 042, arXiv hep-th/0405134, p. 1 (a brane at such a point splits into
  others, each with a multiplicity), pp. 3 and 15 (when a string pulls two of them together) and p. 16 (the
  multiplicities); C. P. Herzog, *Seiberg duality is an exceptional mutation*, J. High Energy Phys. 08 (2004), 064,
  arXiv hep-th/0405118, p. 16 (well split), p. 20 (lemma 5.5) and p. 21 (no place without a brane). The rule on signs
  for a mirror at such a point: the paper of Franco, Hanany, Krefl, Park, Uranga and Vegh named above, pp. 8 to 15.
  Three families from the three complex directions, and the same point with a mirror: the paper of Aldazabal, Ibáñez,
  Quevedo and Uranga named below, pp. 22 and 29.
- Stacks that bind: M. Wijnholt's paper named above, pp. 22 to 24 (three equal branes bind into one with three times the
  charge); D. Berenstein and S. Pinansky's paper named above, p. 2 (the three stacks with three families).
- The point with the fewest places: J. D. Lykken, E. Poppitz and S. P. Trivedi's paper named below, p. 8 (eleven branes
  and `SU(5)` with three families), p. 10 (three because of the three complex directions) and p. 11 (why it is not
  realistic); T. Banks, *TASI lectures on holographic space-time, SUSY and gravitational effective field theory*, arXiv
  1007.4001, p. 49 (three copies of `SU(3)` with three families from three free branes at this point, which are the nine
  branes counted here, and that the pattern of the couplings comes out wrong); G. Aldazabal, L. E. Ibáñez, F. Quevedo
  and A. M. Uranga, *D-branes at singularities: a bottom-up approach to the string embedding of the Standard Model*, J.
  High Energy Phys. 08 (2000), 002, arXiv hep-th/0005067, pp. 52 and 53 (the couplings are antisymmetric in the
  families, or get a phase, and what a tilted hidden space changes); I. García-Etxebarria, B. Heidenreich and T. Wrase,
  *New N = 1 dualities from orientifold transitions. Part I. Field theory*, J. High Energy Phys. 10 (2013), 007, arXiv
  1210.7799, pp. 10 to 13 (the two kinds of sets and which belong together) and pp. 17 to 21 (the two smallest); the
  paper of Franco, Hanany, Krefl, Park, Uranga and Vegh named above, p. 22 (the rule on signs for this point).
- The smallest set of stacks with lasting matter and light: N. Lohitsiri and D. Tong's paper named above (the
  hypercharges of one family from Fermat's last theorem for cubes); P. H. Frampton and R. N. Mohapatra's paper named
  above (fifteen as the smallest number if no field has the hypercharge zero, with the strong force and hypercharge put
  in); C. D. Froggatt, D. J. Smith and H. B. Nielsen's paper named above, appendix A.3 (the set with fourteen fields, if
  the forces of the Standard Model are put in); J. Herms and M. Ruhdorfer, *How common are grand unified theories?*,
  arXiv 2408.11089, p. 3 (the same forces, with Witten's anomaly left aside: twelve fields); R. Barbieri, *Ten lectures
  on the electroweak interactions*, arXiv 0706.0684, p. 54 (the set with twelve fields as the simplest matter for these
  forces and one family as the next to simplest); K. Intriligator and N. Seiberg, *The runaway quiver*, J. High Energy
  Phys. 02 (2006), 031, arXiv hep-th/0512347, pp. 3 and 4 (stacks of three, two and one branes with the numbers of
  strings found here, for branes at a singular point).
- The smallest matter with a Higgs field, a neutrino and whole charges: M. Kobayashi and T. Maskawa's theorem as named
  above; G. C. Branco, *CP violation and the search for new physics*, arXiv hep-ph/0205075, p. 4 (the Standard Model
  with three families as the minimal model of the kind in which the laws themselves tell matter from antimatter); C. D.
  Froggatt, D. J. Smith and H. B. Nielsen, *Could there be a fourth generation of quarks without more leptons?*, arXiv
  hep-ph/9603436, p. 1 (the question for a fourth family, answered there with other matter that feels a further force);
  O. Antipin, M. Heikinheimo and K. Tuominen, *The next generation*, arXiv 1002.1872, p. 4 (a doublet of leptons with
  the hypercharge `∓3/2`, one of them with two units of charge, against the anomalies of the matter of a new strong
  force).
- The neutrino without a mass: P. H. Frampton, S. L. Glashow and T. Yanagida, *Cosmological sign of neutrino CP
  violation*, Phys. Lett. B 548 (2002), 119, arXiv hep-ph/0208157, p. 1 (two right-handed neutrinos); W.-l. Guo, Z.-z.
  Xing and S. Zhou, arXiv hep-ph/0612033, pp. 3 and 5 (with two of them one neutrino has no mass); S. Davidson, G.
  Isidori and A. Strumia, *The smallest neutrino mass*, arXiv hep-ph/0611389, p. 1 (the quantum corrections); H. Hou, S.
  Wang, Z.-C. Zhao and X. Zhang, arXiv 2606.17994, p. 10 (the smallest sums that the measured gaps allow, and limits
  from the sky); D. Gorbunov and N. Nedelko, arXiv 2601.16277, abstract (further limits); the two gaps as quoted there.
- Dark matter beside the smallest matter: T. Asaka, S. Blanchet and M. Shaposhnikov, *The νMSM, dark matter and neutrino
  masses*, arXiv hep-ph/0503065 (2005), abstract (at least three right-handed neutrinos, and the limit for the lightest
  neutrino); L. Boyle, K. Finn and N. Turok, *CPT-symmetric universe*, arXiv 1803.08928 (2018), abstract (one stable
  right-handed neutrino as the dark matter, and a lightest neutrino without a mass).
- A rare decay of nuclei with two partners: Z.-z. Xing and Z.-h. Zhao, *The minimal seesaw and leptogenesis models*,
  arXiv 2008.12090 (2020), eqs. (2.9) to (2.12) for the two windows and section 7.1 for heavy partners; M. C.
  Gonzalez-Garcia and M. Yokoyama, *Neutrino masses, mixing, and oscillations*, in the Review of Particle Physics
  (2026), table 14.7 for the measured ranges and section 14.9.2 for the rate and the limits; KamLAND-Zen Collaboration,
  Phys. Rev. Lett. 135 (2025), 262501, arXiv 2406.11438, abstract (`28` to `122`); LEGEND Collaboration, arXiv
  2107.11462 (2021), abstract (`9` to `21`).
- One and the same rule at every tick: R. M. Gray, *Toeplitz and Circulant Matrices: A review* (Stanford University),
  section 1.1 for the theorem of G. Szegő on the distribution of the masses in the band, Lemma 4.1 for its bounds and
  Corollary 4.2 for its ends. A. Bourget, A. Alvarez Loya and T. McMillen, *Spectral asymptotics for Kac-Murdock-Szegő
  matrices*, arXiv 1610.00084v1 (2016), section 2.4: a change of fixed rank does not alter this distribution in the
  limit. A. Eremenko, *String with beads* (2024), eqs. (4) and (5), for the simplest rule. S. Longhi and G. Della Valle,
  *Tamm-Hubbard surface states in the continuum*, arXiv 1306.0658v1 (2013), section 2, for the band of a row of equal
  atoms and for the single state outside it if the last atom is special enough. S. Mandal and R. Mehatari, *Spectral
  properties of C-graphs*, arXiv 2212.07319v3 (2025), Theorem 2.3 for H. Weyl's inequality and Theorem 2.5 for A. M.
  Ostrowski's. F. Merlevède, J. Najim and P. Tian, *Unbounded largest eigenvalue of large sample covariance matrices:
  asymptotics, fluctuations and applications*, arXiv 1802.01874v2 (2021), Theorem 2.3, for ties that fade too slowly for
  a finite sum. For the special steps S. Fisk and for equal ties H. Fritzsch, Z. Xing and D. Zhang, both as named above.
- A polynomial that builds itself: V. Totik, *Orthogonal polynomials*, arXiv math/0512424v1 (2005), pages 79 and 80 for
  the rule that makes each polynomial from the last two and for the zeros that alternate, and pages 85 and 86 for the
  tables, for their eigenvalues as the zeros, and for the fact that every bounded self-adjoint operator with a cyclic
  vector has such a table in a suitable basis. S. Longhi, *Invisible surface defects in a tight-binding lattice*, arXiv
  1406.6380v1 (2014), section 2.1, for the state that an unusual atom at the end of a row holds: with the numbers of the
  statement here its energy is `A + 1/A`. The statements about Chebyshev's and Hermite's polynomials, about the product
  of the masses and about prime numbers are simple textbook facts; no source was looked up for them.
- Primes in the simplest growing ball: D. Spector, *Duality, partial supersymmetry, and arithmetic number theory*, arXiv
  hep-th/9710002v2 (1997), section 2, for another toy world with primes, in which every whole number is a state and its
  prime factors are the particles in it. Nothing here builds on it. The product over the fractions in lowest terms and
  the prime between a number and its double (Bertrand's postulate) are textbook facts; no source was looked up for them.
- A ball without a favourite: V. Gorin and V. Kleptsyn, *Universal objects of the infinite beta random matrix theory*,
  arXiv 2009.02006v3 (2021), page 13, equation (2.11), for the balance at the zeros of Hermite's polynomials, which they
  trace back to T. Stieltjes. W. Van Assche, *Orthogonal and multiple orthogonal polynomials, random matrices, and
  Painlevé equations*, arXiv 1904.07518v2 (2020), page 13, for Hermite's polynomials as the average over tables whose
  entries are independent and have the same spread around zero. V. Gorin and A. W. Marcus, *Crystallization of random
  matrix orbits*, arXiv 1706.07393v2 (2018), Theorem 1.1, for a relative of the step: if the directions of a table are
  turned by chance, taking some of them away acts on the average polynomial like taking slopes. No source was found for
  the statement about a ball without a favourite itself. It is a short calculation.
- How high the powers of an energy have to be: E. E. Jenkins and A. V. Manohar, *Algebraic structure of lepton and quark
  flavor invariants and CP violation*, arXiv 0907.4763 (2009), pages 13 and 14, equations (76) to (82), for the list of
  the ten traces and of the one that changes its sign if matter and antimatter are exchanged, and for the fact that all
  other traces are polynomials in them. C. S. Fong and E. Nardi, *Quark masses, mixings, and CP violation from
  spontaneous breaking of flavor SU(3)³*, arXiv 1307.4412v2 (2013), pages 1 and 2, for what an energy with at most
  fourth powers does with the two tables alone, for the fact that small additions with higher powers of these tables do
  not give a mass to a quark that has none there (they cite an earlier proof), and for further fields that change this.
  That only the determinants have to be added if the energy may notice a common phase of a table is a textbook fact
  about invariants; no source was looked up for it. Two searches found no source for the turning points themselves, from
  ten to twelve, from seven to eight and from fourteen to sixteen. They follow from the list of the traces by a short
  calculation.
- How simple a function can be whose zeros are the masses: the bound for the size of the zeros of a polynomial is
  Cauchy's. It is taken from Mathlib, where it has the name `Polynomial.cauchyBound`. The masses of electron, muon and
  tau (`105.6583755 MeV` for the muon, `1776.93 ± 0.09 MeV` for the tau) are those of the Particle Data Group 2026,
  table of leptons. The idea that masses are the zeros of a polynomial with whole numbers is old. A. S. Eddington,
  *Theory of the Stern–Gerlach effect*, Nature 137, 1029 (1936), took the masses of proton and electron as the two zeros
  of `10 m² − 136 m m₀ + m₀²`. This gives the ratio `1847.6` (I. T. Durham, *Sir Arthur Eddington and the foundations of
  modern physics*, arXiv quant-ph/0603146, p. 214), and the measured ratio is `1836.15`. Two searches found no earlier
  work that asks for polynomials with whole numbers that have the masses of electron, muon and tau as zeros.
- In how many dimensions the charges of quarks and leptons cancel: W. Yin, *Why 4D? Anomaly cancellation and grand
  unification*, arXiv:2612.39697, shows that the hypercharges of one family cancel in four dimensions only, if all
  particles have the same handedness and no further fields help. The paper also gives the mixture `1, −1, −1, −3, 3` in
  two dimensions, and then asks which larger symmetries single out four dimensions even with further fields. That the
  charges of quarks and leptons do not cancel in six dimensions without further fields is stated in B. A. Dobrescu, E.
  Poppitz, *Number of fermion generations derived from anomaly cancellation*, arXiv:hep-ph/0102010, p. 3. They name the
  share of two carriers of the strong and two of the weak force among those that need such fields. Six, eight and ten
  dimensions are treated in N. Borghini, Y. Gouverneur, M. H. G. Tytgat, *Anomalies and fermion content of grand unified
  theories in extra dimensions*, arXiv:hep-ph/0108094, where further fields are allowed. For four dimensions J. Lee, F.
  Takahashi, Y.-D. Tsai, arXiv:2603.12320, compare the conditions for one force with an old problem about equal sums of
  powers. Four searches found no earlier text that lists the solutions for every even number of dimensions or counts the
  sizes of charge that `4k` dimensions need.
- The count of particle states in the hot early universe: K. A. Olive and J. A. Peacock, *Big-Bang Cosmology*, in the
  Review of Particle Physics (2026), p. 12, whose table gives `427` for four times this count above the mass of the top
  quark.
- The smallest light on the grid `E₈`: N. D. Elkies, *Points of low height on elliptic curves and surfaces I*, arXiv
  math/0608593 (2006), Theorem 1 (p. 2) for the smallest size `1/30`, which is quoted there from K. Oguiso and T.
  Shioda, *The Mordell–Weil lattice of a rational elliptic surface*, Comment. Math. Univ. St. Pauli 40 (1991), 83–99,
  for all families of curves that reach it and for the six integral multiples; p. 4 for the two special families with
  one more brane on a stack; Theorem 2 (p. 2) and p. 14, eq. (30), for two full turns, where the smallest size `11/420`
  is quoted from K. Nishiyama. The points as strings between twelve branes: M. Fukae, Y. Yamada and S.-K. Yang,
  *Mordell–Weil Lattice via String Junctions*, arXiv hep-th/9909122 (1999), whose Table 2 lists `A₄ ⊕ A₂ ⊕ A₁` with
  `1/30` as No. 56 (p. 15). That the group of the Standard Model fits into the series of the groups `Eₙ`: K.-S. Choi,
  *On the Standard Model Group in F-theory*, arXiv 1309.7297 (2013), p. 2.
- The tightest lock on the grid `E₈`, and smaller grids: S. Jain, *Minimal Regulators for Rank-2 Subgroups of Rational
  and K3 Elliptic Surfaces*, Experimental Mathematics 18 (2009), 429–447, of which only the abstract was read, for the
  smallest value `1/36` of the square of the volume for two lights, which is quoted there from K. Oguiso and T. Shioda
  (1991). The stacks that belong to it, twice three and twice two branes, and the grid of the lights stand as No. 40 in
  their table, as printed in R. D. Costa, *Geometric and arithmetic aspects of rational elliptic surfaces*, arXiv
  2302.05485 (2022), pp. 62 and 79. That at most the first six multiples of a point in a row are integral points: N. D.
  Elkies, arXiv math/0608593 (2006), Lemma 4 (p. 11) and p. 14. Two groups `SU(5)` side by side in `E₈`, with the list
  of all strings: J. Marsano, N. Saulina and S. Schäfer-Nameki, *Monodromies, Fluxes, and Compact Three-Generation
  F-theory GUTs*, arXiv 0906.4672 (2009), eq. (2.7) (p. 9). The list of the charges of all strings under `SU(3)`,
  `SU(2)` and hypercharge that `SMAnchor.CarriesHypercharge` states: K.-S. Choi, *SU(3) × SU(2) × U(1) Vacua in
  F-Theory*, arXiv 1007.3843 (2010), p. 9.
- Sizes as sums, and the volume of what is left over: M. Schütt and T. Shioda, *Elliptic surfaces*, arXiv 0907.0298
  (2009), section 11.8 and Table 4 (pp. 51 and 52), for the size of a point as a sum with one number for each pinch,
  which is `i (n − i)/n` for a stack of `n` branes, and eq. (22) (p. 52) for the volume of the grid of all points up to
  points of finite order. K. R. Dienes, *String Theory and the Path to Unification: A Review of Recent Developments*,
  arXiv hep-th/9602045 (1996), eq. (4.3) and Table 1 (pp. 22 and 23), for the condition that a string has no mass, where
  every share is half as large and all of them together with the other properties of the string add up to one, and eq.
  (5.16) (p. 42) for the share of hypercharge. N. Ardakanian, *A localisation bound for Standard-Model representations
  in heterotic orbifolds*, arXiv 2610.31873 (2026), Proposition 3.1 and Table 1 (p. 4), for the shares of the strong
  force, of the weak force and of hypercharge and for their sum, which is `6/5` or `4/5` for every quark and every
  lepton.
- The five branes used up by the hidden space: L. B. Anderson, J. Gray, A. Lukas and E. Palti, *Heterotic Line Bundle
  Standard Models*, arXiv 1202.1757 (2012), p. 3 for fields of this kind in `E₈` on curved hidden spaces, which leave
  the group `SU(5)` and further lights, eq. (2.3) (p. 6) for the labels, one for a `10` and two for a `5̄`, and p. 43
  for the demand that no pair of labels has more mirror images than copies. V. Bouchard and R. Donagi, *An SU(5)
  Heterotic Standard Model*, arXiv hep-th/0512149 (2005), abstract, for a field of the group `SU(5)` on a curved hidden
  space that leaves exactly the fields of the Standard Model with supersymmetry. C. Corianò and D. Melle, *The SU(3)_C ×
  SU(3)_L × U(1)_X (331) Model: Addressing the Fermion Families Problem within Horizontal Anomalies Cancellation*, arXiv
  2404.05821 (2024), abstract, for models in which the anomalies cancel only between the families, so that their number
  has to be three. N. Haba and H. Murayama, *Anarchy and Hierarchy*, arXiv hep-ph/0009174 (2000), abstract and eq. (29),
  for charges that tell apart the `10` of the families and not the `5̄`, and for the small mixing of quarks and the
  large mixing of leptons that go with them. C. Bachas, *A Way to Break Supersymmetry*, arXiv hep-th/9503030 (1995),
  abstract for fields of this kind in the group `SO(32)` that leave three families, eq. (3.11) (p. 8) for the squared
  masses of strings in weak constant fields in three hidden planes, and p. 9 for the negative ones and for constant
  backgrounds without steps (Wilson lines) that can remove them. W. Taylor, *Adhering 0-branes to 6-branes and
  8-branes*, arXiv hep-th/9705116 (1997), p. 7 for why one unit of charge spread over infinite branes shrinks to a
  point, pp. 7 and 8 for the field with four families in `SMAnchor.twisted_box_holds_families`, there as a field on four
  branes that carry four units of charge, and p. 11 for why it stays as it is to second order, with some directions in
  which its energy does not change at first.
- Three families at three points: S. A. Abel and C. Muñoz, *Quark and lepton masses and mixing angles from superstring
  constructions*, arXiv hep-ph/0212258 (2002), eqs. (19) and (20) and section 3.1 (the table with equal side couplings,
  for fixed points of a threefold symmetry, and why its mixing is too small); N. Chamoun, S. Khalil and E. Lashin,
  *Fermion masses and mixing in intersecting branes scenarios*, arXiv hep-ph/0309169 (2003), pp. 15–18, eqs. (31)–(43)
  (the table for branes that cross three times, examples with real Higgs values, and the expectation for complex ones);
  M. Sabir, A. Mansha, T. Li and Z.-W. Wang, *Fermion masses and mixings in the supersymmetric Pati-Salam landscape from
  intersecting D6-branes*, arXiv 2409.09110 (2024), p. 4 (a model with three Higgs fields, whose table is written
  differently, cannot account for the mixings either). The twelve directions are four bases such that any two vectors of
  different bases have the same overlap: A. Klappenecker and M. Rötteler, *Constructions of mutually unbiased bases*,
  arXiv quant-ph/0309120 (2003), abstract. The measured mixing: Particle Data Group, review *CKM quark-mixing matrix*
  (2024), eq. (12.27); the mass ratio: A. Bazavov and others, *Up-, down-, strange-, charm-, and bottom-quark masses
  from four-flavor lattice QCD*, arXiv 1802.04248 (2018), abstract (`m_b/m_s = 53.94(12)`).
- Each kind of matter at most once: H. Georgi, *Towards a grand unified theory of flavor*, Nucl. Phys. B 156 (1979),
  126, as quoted by N. Chen, Y. Mao and Z. Teng, *The global `B − L` symmetry in the flavor-unified `SU(N)` theories*,
  JHEP 04 (2024), 046, arXiv 2307.07921, section 3.1; P. H. Frampton, *Unification of flavor*, Phys. Lett. B 89 (1980),
  352 (preprint, p. 6).
- Two hidden directions: B. A. Dobrescu and E. Poppitz, *Number of fermion generations derived from anomaly
  cancellation*, Phys. Rev. Lett. 87 (2001), 031801, arXiv hep-ph/0102010, eqs. (1)–(4) and pp. 2, 4 and 5;
  N. Borghini, Y. Gouverneur and M. H. G. Tytgat, *Anomalies and fermion content of grand unified theories in extra
  dimensions*, Phys. Rev. D 65 (2002), 025017, arXiv hep-ph/0108094, section III A with eqs. (3.6) and (3.7).
- Twists that put matter into multiples: C. S. Lim, *Quaternionic mass matrices and CP symmetry*, Mod. Phys. Lett. A 12
  (1997), 2829–2836, arXiv hep-ph/9704294, p. 2; X.-G. Liu, H. P. Nilles, S. Ramos-Sánchez and W. Ruiz-Luna, *Matter and
  flavor from asymmetric Narain orbifolds*, arXiv 2612.23118 (2026), pp. 17 and 28.
- Global anomalies of spinor families: I. García-Etxebarria and M. Montero, arXiv 1808.00009 (below), eq. (3.25) and the
  argument after it.
- Breaking patterns of `SU(n)` by Higgs fields up to second-rank tensors: L.-F. Li, *Group theory of the spontaneously
  broken gauge symmetries*, Phys. Rev. D 9 (1974), 1723.
- `U(4) × U(1)` and `U(3) × U(2)` inside `SO(10)`: K. Krasnov, *Octonions, complex structures and Standard Model
  fermions*, arXiv 2504.16465 (2025), eq. (12).
- An anomaly count that fixes the dimension of a gauge group, for `N = 4` conformal supergravity: A. A. Tseytlin, *On
  divergences in non-minimal N=4 conformal supergravity*, arXiv 1708.08727 (2017).
- Families from colours: P. H. Frampton, *Chiral dilepton model and the flavor question*, Phys. Rev. Lett. 69
  (1992), 2889; F. Pisano and V. Pleitez, *SU(3) ⊗ U(1) model for electroweak interactions*, arXiv hep-ph/9206242
  (1992), and, for `SU(4)_L`, *SU(4)_L ⊗ U(1)_N model for the electroweak interactions*, Phys. Rev. D 51 (1995), 3865,
  arXiv hep-ph/9401272; with asymptotic freedom as the second condition: D. T. Huong and P. V. Dong, *Left-right
  asymmetry and 750 GeV diphoton excess*, Phys. Rev. D 93 (2016), 095019, arXiv 1603.05146, abstract. Models with
  `SU(3)_L` whose anomalies cancel inside each family: W. A. Ponce, J. B. Flórez and L. A. Sánchez, *Analysis of SU(3)_c
  ⊗ SU(3)_L ⊗ U(1)_X local gauge theory*, Int. J. Mod. Phys. A 17 (2002), 643, arXiv hep-ph/0103100, §2.
- The Standard Model's fibre: D. Klevers, D. K. Mayorga Peña, P.-K. Oehlmann, H. Piragua and J. Reuter, *F-theory on
  all toric hypersurface fibrations and its Higgs branches*, arXiv 1408.4808 (2014), section 3.5.1 and appendix D
  (tables 36–38); M. Cvetič and L. Lin, *The global gauge group structure of F-theory compactification with U(1)s*,
  arXiv 1706.08521 (2017); M. Cvetič, J. Halverson, L. Lin, M. Liu and J. Tian, *A quadrillion Standard Models from
  F-theory*, arXiv 1903.00009 (2019), eqs. (9), (10) and (A8); on the strengths of the forces, M. Cvetič, J. Halverson,
  L. Lin and C. Long, *Constraints on Standard Model constructions in F-theory*, arXiv 2004.00630 (2020), section IV; on
  the flux, P. Jefferson, W. Taylor and A. P. Turner, *Chiral spectrum of the universal tuned (SU(3) × SU(2) × U(1))/Z₆
  4D F-theory model*, arXiv 2210.09473 (2022), p. 57.
- Discrete and topological family conditions: I. García-Etxebarria and M. Montero, *Dai-Freed anomalies in particle
  physics*, arXiv 1808.00009 (v3, 2020), §4.1 (eq. (4.10)), §4.2 (table 1) and §4.3 (eq. (4.13)); J. Wang, *Family
  puzzle, framing topology, c₋ = 24 and 3(E₈)₁ conformal field theories*, arXiv 2312.14928 (2023), eqs. (6) and (17).
- The lock's ring with a prime inverted: A. Bocharov, X. Cui, V. Kliuchnikov and Z. Wang, *Efficient topological
  compilation for a weakly integral anyonic model*, Phys. Rev. A 93 (2016), 012313, arXiv 1504.03383, Lemma 25 (the
  descent behind `SMAnchor.eisenstein_two_norms_three_pow`, for unit vectors with two entries in `ℤ[ω, 1/3]`) and
  Theorem 26 (`U(3, ℤ[ω, 1/3])` as the gates of metaplectic anyons); R. Dalal, S. Evra and O. Parzanchevski, *Optimal
  expansion in unitary groups I: golden adelic groups and cutoff*, arXiv 2509.09047 (v2, 2026), proof of Proposition
  4.11 (`U(4, ℤ[ω])` is the monomial group `⟨ζ₆⟩⁴ ⋊ S₄`, of order 31104 and class number one).
- Self-dual phases: C. Córdova, P.-S. Hsin and C. Zhang, *Anomalies of non-invertible symmetries in (3+1)d*, arXiv
  2308.11706 (2023), eqs. (2.17)–(2.21), §3.5.1 and Theorems 1 and 2; A. Apte, C. Córdova and H. T. Lam, *Obstructions
  to gapped phases from non-invertible symmetries*, arXiv 2212.14605 (2022), Theorems 5 and 6, Table I and §IV; Y.
  Hayashi and Y. Tanizaki, *Non-invertible self-duality defects of Cardy–Rabinovici model and mixed gravitational
  anomaly*, arXiv 2204.07440 (2022); Y. Bai and Y. Yang, *The Great Wall of the Standard Model*, arXiv 2610.00461
  (2026), eq. (2.14) and pp. 3, 48 and 49; OEIS A383785, *Numbers not occurring as norms of vectors in any regular
  planar lattice*; D. van de Heisteeg, L. Lin and G. Maggiorotti, *Arithmetic of duality defects in 4d Maxwell theory*,
  arXiv 2610.18959 (2026), abstract; S. Chen, A. Cherman and M. Neuzil, *Symmetry theta angles and topological Witten
  effects*, arXiv 2507.00220 (2025), §8, eq. (8.3).
- Phases of `ℤ_N` lattice gauge theory with the Wilson action: M. Creutz, L. Jacobs and C. Rebbi, *Monte Carlo study of
  Abelian lattice gauge theories*, preprint BNL-26307 (1979), abstract; M. Fukugita, T. Kaneko and M. Kobayashi, *Phase
  structure and duality of Z_N lattice gauge theory with generalised actions in four space-time dimensions*, preprint
  KEK-TH 48 (1982), §1 and p. 10; self-duality: C. P. Korthals Altes, *Duality for Z(N) gauge theories*, Nucl. Phys. B
  142 (1978), 315, read as preprint 78/P.1003, pp. 9–10.
- Whole-number gauge fields: T. Banica, *Principles of operator algebras*, arXiv 2208.03600 (v5, 2024), p. 260 and
  Definition 11.18 (the centre of `L(Γ)` and the FC subgroup); G. 't Hooft, *Projecting local and global symmetries to
  the Planck scale*, arXiv 2202.05367 (2022), p. 10; R. A. Wilson, *Integer versions of Yang–Mills theory*, arXiv
  2202.08263 (2022), abstract and §2.1; S. A. Hartnoll and M. Yang, *Adelic sigma models and L-functions*, arXiv
  2612.30019 (2026), §5.3, eqs. (110)–(120).
- Finite totals and finite orbits: Y. Benoist and J.-F. Quint, *Mesures stationnaires et fermés invariants des espaces
  homogènes*, Ann. of Math. 174 (2011), read in B. Weiss's translation, arXiv 1610.05912, Lemma 8.3; T. Amrutam and Y.
  Jiang, *On invariant von Neumann subalgebras rigidity property*, arXiv 2205.10700 (2022), Lemma 2.7; B. Bahr, B.
  Dittrich and M. Geiller, *A new realization of quantum geometry*, arXiv 1506.08571 (2015), p. 16; U. Bader, T.
  Gelander and A. Levit, *Spectral gap for products and a strong normal subgroup theorem*, arXiv 2411.07033 (2024),
  Lemma 5.4. Counting by automorphisms: D. S. Freed and F. Quinn, *Chern–Simons theory with finite gauge group*, arXiv
  hep-th/9111004 (1991), p. 9. The volume of an infinite gauge group: D. Birmingham and M. Rakowski, *Subdivision
  invariant models in lattice gauge theory*, arXiv hep-th/9302135 (1993), p. 17; L. Freidel and E. R. Livine, *Spin
  networks for non-compact groups*, arXiv hep-th/0205268 (2002), pp. 4–5; L. Borsten and H. Kim, *Discrete
  approximations to U(1) principal bundles in abelian gauge theory*, SIGMA 22 (2026), 068, arXiv 2512.22114, p. 3; T.
  Hartung, T. Jakobs, K. Jansen, J. Ostmeyer and C. Urbach, *Digitising SU(2) gauge fields and the freezing transition*,
  arXiv 2201.09625 (2022), p. 1. Forms of the ordinary theory with discrete labels: R. Oeckl and H. Pfeiffer, *The dual
  of pure non-Abelian lattice gauge theory as a spin foam model*, arXiv hep-th/0008095 (2001), pp. 1, 3, 18 and 22–25;
  J. W. Cherrington, J. D. Christensen and I. Khavkine, *Dual computations of non-abelian Yang–Mills on the lattice*,
  arXiv 0705.2629 (2007), pp. 1 and 8; S. Chandrasekharan and U.-J. Wiese, *Quantum link models: a discrete approach to
  gauge theories*, arXiv hep-lat/9609042 (1996), pp. 1–3.
- Site fields that leave a smaller group, and finite stabilisers: E. R. Livine, *Projected spin networks for Lorentz
  connection: linking spin foams and loop gravity*, arXiv gr-qc/0207084 (2002), eqs. (4) and (20); E. Fradkin and S. H.
  Shenker, *Phase diagrams of lattice gauge theories with Higgs fields*, Phys. Rev. D 19 (1979), 3682, read as preprint
  SLAC-PUB-2238, pp. 8 and 36; K. Kasamatsu, I. Ichinose and T. Matsui, *Atomic quantum simulation of the lattice
  gauge-Higgs model: Higgs couplings and emergence of exact local gauge symmetry*, arXiv 1212.4952 (2012), p. 3; H.
  Bass, *Groups of integral representation type*, Pacific J. Math. 86 (1980), 15, Lemma 1.2; A.-C. de la Hamette, T. D.
  Galley, P. A. Höhn, L. Loveridge and M. P. Müller, *Perspective-neutral approach to quantum frame covariance for
  general symmetry groups*, arXiv 2110.13824 (2021), Lemma 1; K. E. Cahill, *General internal gauge symmetry*, Phys.
  Rev. D 18 (1978), 2930, abstract; B. Julia and J.-F. Luciani, *Non-linear realizations of compact and non-compact
  gauge groups*, Phys. Lett. B 90 (1980), 270, abstract; N. Arkani-Hamed, L. Rodina and J. Trnka, *Locality and
  unitarity from singularities and gauge invariance*, arXiv 1612.02797 (2016), p. 1; A. Connes and M. Marcolli, *From
  physics to number theory via noncommutative geometry*, arXiv math/0404128 (2004), Theorem 1.26. Infinite totals for
  noncompact groups: R. Dijkgraaf and E. Witten, *Developments in topological gravity*, arXiv 1804.03275 (2018), p. 10;
  C. Bonati, A. Pelissetto and E. Vicari, *Lattice Abelian-Higgs model with noncompact gauge fields*, arXiv 2010.06311
  (2020), p. 7.
- Signs that no prime can see: H. Kammeyer and S. Kionke, *On the profinite rigidity of lattices in higher rank Lie
  groups*, arXiv 2009.13442 (2020), p. 9 (Landherr's theorem).
- A ruler hides the larger group: F. Grosshans, *The invariant theory of unipotent groups*, lecture slides, Aachen (June
  2010), p. 16 (the transfer principle); C. P. Burgess and D. London, *Light spin-one particles imply gauge invariance*,
  arXiv hep-ph/9203215 (1992), abstract (the same statement for the electroweak group); B. Morel, *Local non-linear
  realizations and grand unified theories*, Harvard preprint HUTP-80/A025 (1980), pp. 3–7; T. R. Love, *The geometry of
  grand unification*, Int. J. Theor. Phys. 23 (1984), 801, abstract; S. G. Rajeev, *Gauge theories with infinite
  multiplets of fermions*, arXiv 2403.19528 (2024), p. 11.
- Strong transitivity: V. G. Kac, *Classification of infinite-dimensional simple linearly compact Lie superalgebras*,
  ESI preprint 605 (1998), pp. 15 and 43. `E(3|6)` and the Standard Model: V. G. Kac, *Classification of
  supersymmetries*, Proceedings of the ICM 2002, Vol. I, 319–344, arXiv math-ph/0302016, pp. 320 and 326–328.
- Even Hermitian lattices: B. M. Kim, J. Y. Kim and P.-S. Park, *Even universal binary Hermitian lattices over
  imaginary quadratic fields*, arXiv 0809.0799 (2008), p. 3 (Lemma 1).
- What a rule is worth: H. Buhrman, T. Jiang, M. Li and P. Vitányi, *New applications of the incompressibility method:
  Part II*, arXiv cs/9809060 (1998), §2 (the counting argument of `SMAnchor.short_rules_predict_few`).
- What a proof can say about rules: G. J. Chaitin, *On the intelligibility of the universe and the notions of
  simplicity, complexity and irreducibility*, arXiv math/0210035 (2002), section VII, with J. D. Barrow's remark that a
  compression of the world can never be proved to be the ultimate one; S. Lloyd, *Uncomputability and physical law*,
  arXiv 1312.4456 (2013), pp. 6–8. J. D. Hamkins, *The modal logic of arithmetic potentialism and the universal
  algorithm*, arXiv 1801.04599 (2018), Theorem 14 and its proof, for Woodin's universal algorithm, of which the text of
  `SMAnchor.one_text_is_never_ruled_out` is a simple case. Earlier proofs of this kind that a computer has checked: E.
  Catt and M. Norrish, *On the formalisation of Kolmogorov complexity*, Certified Programs and Proofs (2021), 291–299,
  abstract (that no method finds shortest texts, and the invariance theorem); T. Coquand, *Auto formalisation of Chaitin
  and of the surprise incompleteness Theorem*, arXiv 2606.12462 (2026), abstract. D. Larchey-Wendling and Y. Forster,
  *Hilbert's Tenth Problem in Coq*, arXiv 2003.04604 (2020), abstract, for equations in whole numbers. The bbchallenge
  Collaboration, *Determination of the fifth Busy Beaver value*, arXiv 2509.12337 (2025), section 1.2, for the machine
  with six states ("Antihydra"). The measured numbers: Particle Data Group 2026, tables of the quarks, the leptons and
  the physical constants, and review *CKM quark-mixing matrix*, eq. (12.26). A number that no program can work out also
  occurs in a world with simple laws: for six equal masses that move under Newton's gravity and start at random, with
  normally distributed positions and velocities, the probability that the motion goes on until time one is a halting
  probability of Chaitin's kind (OpenAI, *Universal computation and algorithmic randomness in Newtonian gravity*,
  preprint of 29 December 2026, github.com/openai/math, Theorem 1.1 and Corollary 1.2; not used here).
- Which kinds of rule cannot fix the masses and mixings: R. Alonso, M. B. Gavela, L. Merlo and S. Rigolin, *On the
  scalar potential of minimal flavour violation*, arXiv 1103.2915v3 (2011), eqs. (50) and (53) for the energy of three
  families with at most fourth powers, and p. 19: at its minimum "only vanishing or undetermined mixing angles are
  allowed". They let the energy change the phases of the tables, so the determinants are among their terms. R. Alonso,
  M. B. Gavela, G. Isidori and L. Maiani, *Neutrino mixing and masses from a minimum principle*, arXiv 1306.5927 (2013),
  abstract: with right-handed neutrinos that are their own antiparticles one mixing angle comes out close to maximal and
  a second one potentially large. D. Buttazzo et al., *Investigating the near-criticality of the Higgs boson*, arXiv
  1307.3536 (2013), abstract.
- Which numbers can be the same at every energy: P. F. Harrison, R. Krishnan and W. G. Scott, *Exact one-loop evolution
  invariants in the Standard Model*, arXiv 1007.3810v1 (2010), eqs. (3)–(8) for the equations of first order, eqs. (13)
  and (14) for the two constants, the text after them for the quotation, and p. 9 for the ratios of the eigenvalues. M.
  Luo and Y. Xiao, *Two-loop renormalization group equations in the Standard Model*, arXiv hep-ph/0207271 (2002), eqs.
  (3)–(9), for the numbers in `SMAnchor.StandardModelRuns`. C. R. Das and M. K. Parida, *New formulas and predictions
  for running fermion masses at higher scales in SM, 2HDM, and MSSM*, arXiv hep-ph/0010004v2 (2000), eqs. (2.2)–(2.12),
  for the signs with one Higgs field, with two and with supersymmetry. S. R. Juárez W., P. Kielanowski, G. Mora and A.
  Bohm, *Renormalization group: new relations between the parameters of the Standard Model*, arXiv 1703.01523v2 (2017),
  abstract: a constant built from the product of the quarks' masses and the strengths of two forces. R. Alkofer et al.,
  *Quark masses and mixings in minimally parameterized UV completions of the Standard Model*, arXiv 2003.08401v1 (2020),
  section 5.2.2: the places where the mixing alone stands still for three families, each factor of the equations being
  zero by itself, are the six permutations.
- Two Higgs fields, supersymmetry, electrons and neutrinos: for `SMAnchor.TwoHiggsRuns` the paper of Das and Parida just
  named, and for `SMAnchor.SupersymmetryRuns` S. P. Martin, *A supersymmetry primer*, arXiv hep-ph/9709356v7 (2016),
  eqs. (6.5.22)–(6.5.24). S. Antusch, J. Kersten, M. Lindner and M. Ratz, *Running neutrino masses, mixings and CP
  phases: analytical results and phenomenological consequences*, arXiv hep-ph/0305273v2 (2003), eqs. (3)–(5), for the
  equation of the table of the neutrinos; that of the electron, the muon and the tau is eq. (5) of Luo and Xiao and,
  with supersymmetry, eq. (6.5.24) of Martin. S. Chang and T. K. Kuo, *Renormalization invariants of the neutrino mass
  matrix*, arXiv hep-ph/0205147v1 (2002), eq. (16) and section 4: three complex constants made of this table. N. Haba
  and R. Takahashi, *Renormalization group invariants in neutrino sector*, arXiv 1306.1375v3 (2013), eqs. (3) and
  (7)–(10): ratios of its entries with supersymmetry. Z.-z. Xing and H. Zhang, *On the Koide-like relations for the
  running masses of charged leptons, neutrinos and quarks*, arXiv hep-ph/0602134v1 (2006), abstract and pp. 1–4: Koide's
  relation at rest and at the mass of the Z particle.
- Equations that stay right: S. Heinemeyer, M. Mondragón, N. D. Tracas and G. Zoupanos, *Reduction of couplings and its
  application in particle physics*, arXiv 1904.00410v1 (2019), section 2.1: relations between numbers that change with
  the energy can hold at every energy, up to `n − 1` independent ones between `n` numbers. In the prologue R. Stora
  writes that it is natural to look for such relations, and that W. Zimmermann began a systematic search in the early
  eighties. The equations of first order are those of the two items above.
- Equations that tie the groups together: the equations of first order are printed by Luo and Xiao, eqs. (3)–(5) for the
  masses and eq. (9) for the Higgs field's own number, and by Harrison, Krishnan and Scott, eq. (15) for the strengths.
  There eqs. (19) and (20) are two constants made of the strengths alone, and eq. (16) is a product of masses of quarks
  and leptons and powers of two strengths, for neutrinos that get their masses in the same way as the quarks. In
  `SMAnchor.fiveNumbers` the two constants are multiplied by a factor, and the first strength is normalised so that its
  square is `5/3` times theirs. Heinemeyer, Mondragón, Tracas and Zoupanos as in the item before. M. Atance, J. L.
  Cortés and I. G. Irastorza, *An extension of the standard model with a single coupling parameter*, arXiv
  hep-ph/9702204v1 (1997), eqs. (10)–(12) and the sentence after them: if to first order all couplings keep fixed ratios
  to a single one, "the only solution which is compatible with the hierarchy of masses in the standard model corresponds
  to take all the Yukawa couplings except y_t equal to zero".
- Rules that only multiply: V. Barger, M. S. Berger and P. Ohmann, *Universal evolution of CKM matrix elements*, arXiv
  hep-ph/9210260v2 (1992), abstract: to leading order `V_ub`, `V_cb`, `V_td` and `V_ts` and the number that tells matter
  from antimatter scale in the same way, and the other entries do not change. P. Kielanowski, S. R. Juárez W. and J. G.
  Mora H., *Theorems on the renormalization group evolution of quark Yukawa couplings and CKM matrix*, arXiv
  hep-ph/0002062v2 (2000), abstract: for the observed order of the masses the mixing depends on the energy through one
  function only, and the ratios of the down-type masses through the same one. Y. Grossman, A. Ismail, J. T. Ruderman and
  T.-H. Tsai, *CKM substructure from the weak to the Planck scale*, arXiv 2201.10561v1 (2022), abstract: products of
  entries of the mixing with whole-number exponents that are nearly one at some energy. No source is known here for the
  statement that no product of powers is right at every energy.
- What a rule can fix, and basic numbers: F. Feruglio, *Pieces of the flavour puzzle*, arXiv 1503.04071 (2015), section
  2: ratios of masses and entries of the quarks' mixing as rough powers of `0.22`, with the masses taken at the energy
  that belongs to the Z particle, and the symmetry of C. D. Froggatt and H. B. Nielsen (1979) behind them. J. Kubo,
  *Applications of the reduction of couplings*, arXiv hep-ph/9903482v1 (1999), pp. 2 and 3: the attempt of 1984, its two
  obstacles, and the restriction to the top quark and the Higgs field. No source is known here for the statements that a
  rule of this kind fixes no product, or that masses and strengths need as many basic numbers as there are of them.
- Drifting mass ratios: Z. Xing, H. Zhang and S. Zhou, *Impacts of the Higgs mass on vacuum stability, running fermion
  masses and two-body Higgs decays*, arXiv 1112.3112v2 (2012), tables I and II, for the masses at the energy that
  belongs to the mass of the top quark. D. Buttazzo and others, *Investigating the near-criticality of the Higgs boson*,
  arXiv 1307.3536v4 (2014), eqs. (55) and (57) to (60), for the top quark, the strengths and the Higgs field's own
  number, which is twice theirs here. That masses change with the energy, and at different paces, is textbook. No source
  is known here for the statements about rules.
- Masses as the zeros of a function: X. He, *Prescription of finite Dirichlet eigenvalues and area on surface with
  boundary*, arXiv 2308.04190v3 (2024), introduction, for the theorem of Y. Colin de Verdière: on every closed smooth
  manifold of dimension three or more any finite list `0 = a₁ < a₂ ≤ … ≤ a_N` is the beginning of the list of
  eigenvalues for some metric. Koide's relation as in Xing and Zhang, named above. The rest is textbook.
- The infinite unit ball: A. Ashtekar and T. A. Schilling, *Geometrical formulation of quantum mechanics*, arXiv
  gr-qc/9706069v1 (1997), Definition II.3 and the passage before it: the states with a definite value are the critical
  points of the expected value as a function on the space of states, and the values there are the definite ones. A.
  Takatsu, *Spectral convergence of high-dimensional spheres to Gaussian spaces*, arXiv 2106.09452v2 (2021), Theorem 1.1
  and eq. (2.3), for the energies of the waves on a sphere with more and more directions. H. Fritzsch, Z. Xing and D.
  Zhang, *The breaking of flavor democracy in the quark sector*, arXiv 1705.01391v2 (2017), introduction, for the
  pattern with one heavy quark of each kind, which goes back to H. Harari, H. Haut and J. Weyers (1978). The masses at
  the energy of the top quark are those of Xing, Zhang and Zhou, named above. The rest is textbook. No source is known
  here for the count of special directions in this form, but it is a short argument.
- Two heights on one ball, and a ball that gains directions: the theorem of Kobayashi and Maskawa as named above. G. C.
  Branco, R. González Felipe and F. R. Joaquim, *Leptonic CP violation*, arXiv 1111.5332v2 (2012), section II C with
  eqs. (2.19) to (2.21), for the exchange of matter and antimatter: it may be combined with any change of the basis of
  the families, because the forces do not tell these apart (written there for the leptons). F. del Aguila, J. A.
  Aguilar-Saavedra and G. C. Branco, *CP violation from new quarks in the chiral limit*, arXiv hep-ph/9703410v3 (1999),
  introduction: with three families matter and antimatter can differ even if the up and the down quark have no mass, but
  not if two quarks of the same charge have the same mass. S. Fisk, *A very short proof of Cauchy's interlace theorem
  for eigenvalues of Hermitian matrices*, arXiv math/0502408v1 (2005). For the numbers in the picture with one direction
  in each Planck time: Particle Data Group 2026, *Astrophysical constants and parameters* (age of the universe
  `13.797 · 10⁹` years). No source is known here for the count of special directions in this form, but it is a short
  argument.
- What the law of change leaves open: that such equations have exactly one solution through every starting point is
  textbook. F. Feruglio, *Pieces of the flavour puzzle*, as named above, eq. (48) and the remark on it in the section on
  textures, for the relation between the mixing and the masses of the down and the strange quark, and section 2 for the
  powers of 0.22. N. Arkani-Hamed and M. Schmaltz, *Hierarchies without symmetries from extra dimensions*, arXiv
  hep-ph/9903417 (1999), abstract. B. Schrempp and M. Wimmer, *Top quark and Higgs boson masses: interplay between
  infrared and ultraviolet physics*, arXiv hep-ph/9606386 (1996), abstract, for the pull of the law and the 156 GeV. J.
  F. Donoghue, K. Dutta and A. Ross, *Quark and lepton masses and mixing in the landscape*, Phys. Rev. D 73 (2006),
  113002, arXiv hep-ph/0511219, abstract. It goes back to R. Gatto, G. Sartori and M. Tonin (1968) and has there a
  second part, made of the masses of the up and the charm quark. The bounds and the changes in numbers are from a
  program that uses the measured values named above for the ratios that drift.
- Whether zooming brings the same numbers back, and the loops in *Primes as clocks*: E. Braaten and H.-W. Hammer,
  *Universality in few-body systems with large scattering length*, arXiv:cond-mat/0410417, abstract, for bound states of
  three particles that repeat after a change of scale. M. A. Luty, J. Polchinski and R. Rattazzi, *The a-theorem and the
  asymptotics of 4D quantum field theory*, arXiv:1204.5221, abstract, for the general statement in four dimensions. E.
  Leichtnam, *Scaling group flow and Lefschetz trace formula for laminated spaces with p-adic transversal*,
  arXiv:math/0603576, abstract and p. 2, for C. Deninger's idea of a space with a flow whose closed loops belong to the
  prime numbers, and for the suggestion that this flow is a renormalisation group flow in the sense of K. Wilson.
  OpenAI, *The arithmetic tensor curve. A guide to Papers I–XXIX*, 30 December 2026, p. 1, where the loop of the prime
  number `p` has the length `log p`. None of these texts is used in the proofs.
- The saving at whole ticks, numbers that trade places, whole-number masses and families that trade places: OpenAI, *The
  arithmetic tensor curve*, Paper I, *The arithmetic tensor curve and the zeros of Euler products*, as in the
  collection's update of 31 December 2026: section *Choosing the tensor price* for the cost `d · log r` of a wire that
  carries `r` values over the distance `d`; section *Excess intersection at a retained prime*, the example after the
  proposition on the local saving, for a lower bound on what two conditions save that lie a whole number of laps of a
  prime number apart; section *The spectrum of the section cost* for the weights `log p / √(p^j)` after rescaling. The
  paper was read for these statements only. Its proofs were not checked, it says nothing about masses, and nothing from
  it is used in the proofs here. Putting conditions at whole ticks, each on a stretch of the same short length of time,
  and taking the bound as the saving are readings chosen here. The ranges for the ratios of the masses of electron, muon
  and tau come from the masses of the Particle Data Group 2026, table of leptons, named above. The share of the electron
  in the third neutrino, `sin² θ₁₃ = (2.17 ± 0.07) · 10⁻²`, is from the same table. The swap of muon and tau in the
  physics of neutrinos is in Z.-z. Xing and Z.-h. Zhao, *A review of μ-τ flavor symmetry in neutrino physics*, Rep.
  Prog. Phys. 79 (2016), 076201, arXiv 1512.04207, version 2: eq. (1.1), section 3.1 with eqs. (3.3) to (3.9), and p.
  23. No source was looked up for tables of masses that no shuffle of the families changes, for relabellings of the
  numbers 1 to `N` that keep divisibility, for the statements on binary digits, or for the smallest whole numbers with
  the measured ratios; none of these is claimed to be new.
- A home for the Higgs field: Y. Kawamura, *Triplet-doublet splitting, proton stability and extra dimension*, Prog.
  Theor. Phys. 105 (2001), 999, arXiv hep-ph/0012125, abstract (an `SU(5)` model on `S¹/(Z₂ × Z₂′)`, a hidden interval
  with a parity at each end); L. Hall, Y. Nomura and D. Smith, *Gauge-Higgs unification in higher dimensions*, arXiv
  hep-ph/0107331 (2001), p. 3 (with two hidden directions the Higgs doublets are scalar superpartners of the force
  field) and section 5, pp. 22–23 (an `SU(6)` model with one hidden interval and the pair of mirrors of
  `SMAnchor.higgs_home` up to the overall sign of the second, in which some components of the Higgs doublets are
  components of the force field along the hidden direction; a direct coupling to quarks and leptons at the ends is
  forbidden, one through a line across the interval is not); G. Burdman and Y. Nomura, *Unification of Higgs and gauge
  fields in five dimensions*, arXiv hep-ph/0210257 (2002), abstract and pp. 1–2 (the same with the weak force in `SU(3)`
  or all forces in `SU(6)`; different masses from masses of the matter fields inside the interval), both with
  supersymmetry and two Higgs doublets; N. Haba, Y. Hosotani, Y. Kawamura and T. Yamashita, *Dynamical symmetry breaking
  in gauge-Higgs unification on orbifold*, arXiv hep-ph/0401183 (2004), p. 1 (the terms at the ends and the conserved
  baryon number are assumed), eq. (11) and eqs. (34)–(41) with the text after them (the mirror `diag(1, −1, −1)` for the
  weak `SU(3)`; a pair for `SU(6)` that is the pair of `SMAnchor.higgs_home` up to the order of the two ends, overall
  signs and the order of the variables; with the force fields alone the tilt settles at a half turn, and further fields
  are added; the further `U(1)`); C. S. Lim and N. Maru, *Towards a realistic grand gauge-Higgs unification*, arXiv
  0706.1397 (2007), eqs. (1) and (10)–(11) with the text after them, and pp. 5–8 (the pair of mirrors; the surviving
  symmetry `SU(3) × SU(2) × U(1) × U(1)`, with the hypercharge inside the first five variables; one Higgs doublet; the
  further `U(1)`; the fields added for the tilt, the mass of the Higgs field and what is left open); N. Haba, M. Harada,
  Y. Hosotani and Y. Kawamura, *Dynamical rearrangement of gauge symmetry on the orbifold `S¹/Z₂`*, arXiv hep-ph/0212035
  (2002), eqs. (2.23)–(2.25) (a tilt is equivalent to a turn of the second mirror, and the surviving symmetry is what
  commutes with both mirrors).
- The cell of a grid: textbook Euclidean geometry (the volume of a box as base times height, Pythagoras, and the
  inequalities of Hadamard and Fischer for the determinant of a table of overlaps). The library proves the projection
  formula and Fischer's inequality (`GramVolume.vol_sumElim` and `GramVolume.vol_sumElim_le`,
  `lib/core/GramVolume.lean`) and the inequality for any grouping of the steps (`GramVolume.vol_le_prod_fiber`,
  `lib/core/KLatticeVolume.lean`). The tables of the root lattices `A₂`, `A₁` and `A₃` are their Cartan matrices
  (textbook).
- The fourth step: textbook lattice geometry. The root lattice `A₄` is spanned by the differences of the five coordinate
  vectors, and the table of overlaps of the four steps used here is its Cartan matrix (textbook). That the charges of
  quarks and leptons fit into `SU(5) ⊃ SU(3) × SU(2) × U(1)`, and that the Dynkin diagram of the Standard Model's `SU(3)
  × SU(2)` is reached from those of the larger groups by removing one node at a time, is in P. Ramond, *Exceptional
  groups and physics*, arXiv hep-th/0301050 (2003), section 3, eq. (4) and the diagrams after eq. (7).
- The grid of spacetime points: the whole-number points of a spacetime with three directions of space and one of time,
  with the ruler `x₀y₀ + x₁y₁ + x₂y₂ − x₃y₃`, are the odd unimodular lattice `I₃,₁` (textbook). That the mirrors in four
  lists generate all the symmetries of this lattice that keep the direction of time is C. T. C. Wall, *On the orthogonal
  groups of unimodular quadratic forms. II*, J. Reine Angew. Math. 213 (1964), 122–136, as quoted in S. E. B. Lee, *The
  Nielsen realization problem for high degree del Pezzo surfaces*, arXiv 2112.13500 (2021), Theorem 2.5. Section 2.3
  there has the mirrors in lists of value `±1` and `±2`, and Lemma 2.7 says that every finite group of these symmetries
  that lies in no larger finite one is, up to the symmetries themselves, generated by three of the four mirrors, for one
  of three of the four choices. Up to sign, which does not change a mirror, the steps `SMAnchor.stSteps` are Wall's four
  lists with the three directions of space reversed, and they are the four lists of L. Boyle and S. Mygdalas, *Spacetime
  quasicrystals*, arXiv 2601.07769 (2026), Table I (by hand); M. Lorente, *Discrete reflection groups and induced
  representations of Poincaré group on the lattice*, arXiv hep-lat/0401006 (2004), the section *Reflection groups*,
  gives the same four mirrors up to the signs of the coordinates (and credits them, on p. 5, to Coxeter, in the appendix
  of a paper by A. Schild). That the lists at right angles to `3h − e₁ − e₂ − e₃`, which is the corner `(1, 1, 1, 3)`
  with the three directions of space reversed, form the root lattice of `E₃ = A₁ × A₂`, the first member of a series
  that continues with `E₄ = A₄` and `E₅ = D₅`, and that the symmetries that fix that list are those generated by the
  mirrors in the roots, is in R. Friedman and J. W. Morgan, *Exceptional groups and del Pezzo surfaces*, arXiv
  math/0009155 (2000), the introduction, the example before Lemma 1.1 and Lemma 1.1. The same list and the same roots
  appear in physics in another role: in the dictionary between del Pezzo surfaces and M-theory on a torus of A. Iqbal,
  A. Neitzke and C. Vafa, *A mysterious duality*, arXiv hep-th/0111068 (2001), eqs. (6), (11) and (12), they are, up to
  sign, the canonical class and the roots of `E₃`, and the mirrors in the roots are duality symmetries of the theory in
  eight dimensions, whose duality group is `SL(3) × SL(2)` (O. Hohm and Y.-N. Wang, *Tensor hierarchy and generalized
  Cartan calculus in SL(3) × SL(2) exceptional field theory*, arXiv 1501.01600 (2015), eq. (1.1)). C. R. Brodie and A.
  Constantin, *Cohomology chambers on complex surfaces and elliptically fibered Calabi–Yau three-folds*, arXiv
  2009.01275 (2020), eqs. (4.29) and (4.31), print the same ruler, the same list and the eight lists at right angles to
  it, with the signs of the ruler reversed, to count sections on surfaces. None of these papers mentions the charges of
  a family. That the series `E₈, E₇, …` ends with the group of the three forces is said, without a grid, by H. P.
  Nilles, *Five golden rules for superstring phenomenology*, arXiv hep-th/0410160 (2004), p. 8. Friedman and Morgan
  attach to the lattice with basis `h, e₁, e₂, e₃` the group `E₃ ×_{Z/6} ℂ*`, where `E₃` is the simply connected group
  of type `A₁ × A₂` (their section 2, with `9 − r = 6`); its compact form is `[SU(2) × SU(3) × U(1)]/Z₆`, the Standard
  Model's group with its lock of six (by hand), and their paper does not mention the Standard Model. The lists around
  the corner are published as charges of magnetic monopoles. For a theory with the group `SU(5)` broken to
  `[SU(3) × SU(2) × U(1)]/Z₆`, T. Vachaspati, *An attempt to construct the Standard Model with monopoles*, arXiv
  hep-ph/9509271 (1995), Table 1 and eq. (4), matches the monopoles of winding `+1, −2, −3, +4, −6` with the left-handed
  quark doublet, the right-handed down quark, the left-handed lepton doublet, the right-handed up quark and the
  right-handed electron of one family; the monopoles of winding `±5` are unstable, and those of winding `2`, `3`, `4`
  and `6` are stable only if one part of the Higgs field that breaks `SU(5)` is much lighter than another, by an
  argument of C. L. Gardner and J. A. Harvey (1984) quoted there. H. Liu and T. Vachaspati, *SU(5) monopoles and the
  dual Standard Model*, arXiv hep-th/9604138 (1997), section II and Table II, print the charges
  `M₁ = diag(0, 0, 1, 0, −1)`, `M₂ = diag(1, 1, 0, −1, −1)`, `M₃ = diag(1, 1, 1, −1, −2)`, `M₄ = diag(1, 1, 2, −2, −2)`
  and `M₆ = diag(2, 2, 2, −3, −3)`, for `6, 3, 2, 3, 1` monopoles. Written in the five coordinates of the grid, the six
  lists of value `1` of `SMAnchor.spacetime_cell` are `M₁` and its rearrangements inside the first three places and
  inside the last two, and the three of value `0`, the two of value `−1`, the three of value `−2` and the corner are
  minus `M₂`, `M₃`, `M₄` and `M₆` and their rearrangements (by hand); with the reversals of
  `SMAnchor.spacetime_cell_family` the windings are those of Vachaspati's eq. (4), the right-handed fields being
  replaced by their left-handed antiparticles (by hand). The papers state what is open. Liu and Vachaspati find at this
  level three more stable monopoles, of winding `2` and charge `diag(0, 0, 2, −1, −1)` and its rearrangements, with no
  fermion to match, and their section VIII lists the masses of the monopoles, their spin and statistics, their
  handedness and the family structure as open; Vachaspati calls the link with handedness a vexing problem and says that
  the three families are not addressed. When a Higgs field breaks the weak force as well, Liu and Vachaspati find that a
  classical counterpart of the neutrino cannot exist (p. 17); they add that strong coupling must be included and may
  change this (p. 21), and otherwise ask for another way of breaking the weak force (p. 24).
- The rulers with no gaps on the splits: the statements are elementary and no source is used for the proofs. The
  arithmetic is in print for another purpose: L. Brenton and R. Hill, *On the Diophantine equation 1 = ∑1/nᵢ + 1/∏nᵢ and
  a class of homologically trivial complex surface singularities*, Pacific J. Math. 133 (1988), 41–67, Theorem 5, list
  all solutions with up to six whole numbers of at least two, and with two numbers the only one is
  `1 = 1/2 + 1/3 + 1/6`, which is `m + n − mn = −1`. There the equation says that the table of a star-shaped graph has
  determinant one; no group and no direction of time enters. For the reading through the dual group: that the magnetic
  monopoles of a theory with unbroken group `K` form representations of a dual group `K^v` is a conjecture of P.
  Goddard, J. Nuyts and D. I. Olive, Nucl. Phys. B 125 (1977), 1, as quoted in the introduction of Liu and Vachaspati
  (above, under the grid of spacetime points); D. Tong, *Line operators in the Standard Model*, arXiv 1705.01853 (2017),
  section 2, quotes the same paper for the lattice of magnetic weights. Liu and Vachaspati say in their introduction
  that the dual group of the Standard Model's group is locally isomorphic to it, quoting M. Daniel, G. Lazarides and Q.
  Shafi, Nucl. Phys. B 170 (1980), 156. Neither paper compares the groups `S(U(m) × U(n))` with one another.
- The partner of a group: A. Kapustin and E. Witten, *Electric-magnetic duality and the geometric Langlands program*,
  Commun. Number Theory Phys. 1 (2007), 1, arXiv hep-th/0604151, pp. 2, 3 and 11, who quote Goddard, Nuyts and Olive for
  the dual group and C. Montonen and D. I. Olive for the exchange; D. Tong (2017), named above, p. 2, for the four
  versions and the lack of an experiment that tells them apart.
- The widest spacing: C. Bavard, *Invariant d'Hermite isotrope et densité des réseaux orthogonaux lorentziens*, Comment.
  Math. Helv. 82 (2007), 39–60. A direction of time gives the whole-number points of a spacetime with `n` directions of
  space and one of time a positive form, the squared length used here, and so makes them a lattice; the smallest squared
  length of a nonzero whole-number list is its Hermite invariant, and `μ_{n,1}` is the largest value over the directions
  of time. His Table 1 gives `μ_{3,1} = 4/3`. His Théorème 1 says that for `n` from `1` to `11` the largest value is
  reached at one point up to the whole-number symmetries of the ruler that do not exchange future and past. Its proof
  takes the region that the mirrors cut out, for `n = 3` the region `0 ≤ X₃ ≤ X₂ ≤ X₁`, `X₁ + X₂ + X₃ ≤ X₄`, bounds
  there the single length of the unit list at the smallest coordinate, which grows with the distance to the face `X₃ =
  0`, and finds for `n` from `3` to `7` the largest value at the opposite corner `(1, …, 1, 3)`, and only there.
  `SMAnchor.spacetime_spacing_bound` and `SMAnchor.spacetime_spacing_unique` are this argument for `n = 3` and
  directions of time with whole-number entries, with the mirrors applied one at a time in a descent and with no
  hyperbolic geometry. His Proposition 3.4 and Table 4 give the version that counts only the lists of value `0`: for `n`
  from `1` to `5` the largest value is `2`, reached at `(0, …, 0, 1)`, where the lattice is the plain cubic one, and for
  `n` up to `4` only there. `SMAnchor.spacetime_light_bound` and `SMAnchor.spacetime_light_unique` are the case `n = 3`
  for directions of time with whole-number entries, by the same descent. C. Bavard, *Isodualité des réseaux euclidiens
  en petite dimension*, arXiv 1411.2142 (2014), §4.7 and Table 9, prints the table of overlaps of a lattice `Λ₄` with
  smallest squared length `4/3` and says that it gives the largest value among the lattices of this kind, quoting the
  2007 paper. With the squared lengths of the corner, the lists `(0, 0, 0, −1)`, `(1, 0, 0, 0)`, `(0, 1, 0, 0)` and
  `(0, 0, 1, 0)` have exactly that table of overlaps (by hand). Neither paper mentions the Standard Model or the charges
  of a family. For even rulers with as many directions of time as of space, both versions are studied as gaps of
  two-dimensional theories of free bosons by A. Mehra, *Extremal Geometry of Narain Lattices*, arXiv 2612.03720 (2026),
  introduction, where twice the gap of the lists of value `0` is said to be Bavard's invariant.
- The force strengths: F. Takahashi et al. (Particle Data Group), Int. J. Mod. Phys. A 41, 2630011 (2026), review 92,
  *Grand Unified Theories* (revised 2025 by N. Nagata, with A. Hebecker and J. Hisano). Its eq. (92.4) and the text
  after it give the straight lines and the numbers `41/10`, `−19/6` and `−7` for the known particles; the text around
  eqs. (92.5) and (92.8) gives the measured values `127.930`, `0.23122` and `0.1180` at the mass of the Z. The review
  says that the strengths meet with the superpartners of the minimal supersymmetric model and that this fails with the
  known particles alone.
- The couplings of an axion: Y. Choi, M. Forslund, H. T. Lam and S.-H. Shao, *Quantization of Axion-Gauge Couplings and
  Non-Invertible Higher Symmetries*, arXiv 2309.03937 (2023), eq. (2.21) for the rule when the group has the lock of
  six, eqs. (2.3) and (2.4) for the number of walls `|K₃|` and for `N` and `E`, eq. (3.2) for the coupling to light,
  footnote 8 for the change of the couplings with the phases of the fermions, and p. 6 for axions of the DFSZ type; M.
  Reece, *Axion-Gauge Coupling Quantization with a Twist*, arXiv 2309.03939 (2023), for the same link between the
  couplings to colour and to light, eqs. (5) and (6) for what the coupling to light and the mass give, and §4.2 for the
  change with the phases. A text search finds no condition like that of a ruler with no gaps in either paper. J.
  Bonilla, I. Brivio, M. B. Gavela and V. Sanz, *One-loop corrections to ALP couplings*, arXiv 2107.11392 (2021), eqs.
  (2.10) and (2.11), for the changes by baryon number and by lepton number. B. Heidenreich, M. Reece and T. Rudelius,
  *The Weak Gravity Conjecture and Axion Strings*, arXiv 2108.11383 (2021), appendix B, for the string of an axion with
  the smallest number of new fields and for the word unimodular there. For the θ-angles, the electric charges of
  monopoles and axions with this group see also Alonso, Chadha-Day, Dimakou, Ha and Khoze (above), who find on pp. 17–19
  that the change by baryon and lepton number makes one combination of the θ-angles unphysical. For the statements on
  rulers with no gaps no source is used; that the lists at right angles to a list of value `1` or `−1` have a ruler with
  no gaps again is standard (textbook).

No paper here uses these results; they are formalised for their own sake.

## How the Lean statement differs

- **Algebra, not Lie groups.** The lock is computed in `F^× × SL₂(F) × SL₃(F)` over a field, with scalar matrices; the
  compact groups are not used there. That `S(U(m) × U(n))` is the image of `U(1) × SU(m) × SU(n)` under the map of
  `SMAnchor.lock_order` is textbook, and proved in Lean only for `(m, n) = (2, 3)` (`SMAnchor.smOfFactors_surjective`).
  That central elements act on an irreducible representation by a scalar, and the centres of `SU(2)` and `SU(3)`, are
  taken as known: the multiplets enter as `(6Y, 2j, t)` (`SMAnchor.lockPhase`).
- **The lock test** is stated as the existence of a primitive root of unity in the field, the condition for `μ_m` to
  be made of `K`-points; the compact `ℚ`-forms of the groups are not constructed. For the pairs `S(U(m) × U(n))` and the
  spinor families it is stated as `φ(lcm) ≤ 2` or `φ(lcm) = 2` instead. Lean proves that an order with `φ > 2` never
  passes over a quadratic field, and that order 6 passes when the field contains `√−3`; that order 3 then passes too,
  and order 4 over `ℚ(i)`, is not formalised.
- **Charges and monopoles as whole numbers.** In `SMAnchor.lock_free_charges` and the statements after it a state is a
  list `y, j₂, m₂, t` with `|m₂| ≤ j₂` and `j₂ − m₂` even, where `m₂` is twice the third part of the weak isospin; no
  representation is formed. The number `3m₂ + y` is six times the electric charge (textbook), and "without colour" is
  `3 ∣ t`, which holds for every state without colour and also for some with colour, such as a gluon. That `y` is a
  whole number is an assumption about particles not seen yet. In `SMAnchor.lock_monopole_iff` a monopole is the number
  `n` of its Dirac units with a whole number `τ` for its colour field, and the condition is the one by which its string
  cannot be seen (Tong, §3.2). The fields of a monopole, its mass and whether any exists are not formalised.
- **Matrices as equations.** The theorems under "The lock's ring with a prime inverted" are about integers, those under
  "No quaternion group over the lock's field" about integers and rational numbers. The steps from unitary matrices and
  groups to these equations, and back, are sketched above and in the docstrings and are not formalised.
- **Anomalies as polynomials.** The anomaly equations are written out, with each field's multiplicity (colours times
  weak components). The hypercharges are rational numbers or integers, in `SMAnchor.hypercharge_unique` too; only
  `SMAnchor.gauge_not_grav_real` is about real ones. The family conditions modulo `n` use the integer normalisations
  `36·Y²X` and `6·YX²`, `X` the charge under the family symmetry. For family symmetries, non-abelian discrete groups,
  and anomalies mixed with gravity beyond the linear one (the sum of the charges), are not considered.
- **Contents as lists.** A content (`SMAnchor.Content`) lists the values `6Y`, which are integers, of its multiplets of
  each of the six kinds `(1,1), (1,2), (3,1), (3̄,1), (3,2), (3̄,2)`; hypercharges that are not multiples of `1/6` and
  larger multiplets are not covered in Lean. An exact computer search over all `SU(3) × SU(2)` multiplets of dimension
  at most fifteen (not in Lean, rules fixed before it ran) gives the same two minima. "No mass term" lists the possible
  invariant mass terms of these six kinds; the global anomalies of the quotient groups beyond Witten's are not
  considered.
- **A world as a list, three numbers and four tables.** In `SMAnchor.group_leaves_open` a world is a content, three
  positive numbers and four tables of couplings. The mass terms are the usual four products of the Higgs doublet with
  two matter fields, which the group leaves unchanged; that there are no others is not stated in Lean. They are written
  at one point and with ordinary complex numbers in the place of fermion fields; the group acts on every factor by a
  matrix, so this does not affect whether a term is unchanged. The fourth table needs neutral partners `ν^c`, which feel
  no force and are not counted in the content; for the table `0` they are not needed. The energy of the force fields is
  a weighted sum of squared sizes for a pair of matrices, without spacetime. Not formalised, and textbook: that the
  masses are the singular values of the tables and the mixings the turns between them, that up to fixed factors the
  three numbers are the inverse squares of the strengths, and how the strengths and masses change with the energy. The
  rulers and grids of the other items do not enter, and in `SMAnchor.demands_without_a_cap` a demand is any property of
  whole numbers.
- **Light as a property of traces.** `SMAnchor.LightBeside` is a statement about the function `T` above: the exterior
  powers, the notion of equivalent representations and the fact that a representation of a compact group is determined
  by its trace are not used in Lean. That a strong force makes pairs, and that a circle which allows neutral pairs keeps
  its carrier massless, is physics and is not formalised.
- **Matter on sets of places as whole numbers.** In `SMAnchor.mirrorPairs_iff`, `SMAnchor.three_plus_two_iff` and
  `SMAnchor.once_each_gives_three` the matter is a function from the sizes of sets to the integers. That the sets of `k`
  places are the states of the `k`-th antisymmetric tensor, that `SMAnchor.netContent` counts the multiplets of the
  strong force with a given charge, that a mass which respects the strong force and light needs a partner in the dual
  representation with the opposite charge, and that the sum in `SMAnchor.cubic_total` is the cubic anomaly are textbook
  facts and not formalised. `SMAnchor.LightAlone` speaks of lists of charges; the Higgs field and the group that it
  leaves unbroken do not occur.
- **Pieces as pairs of whole numbers.** `SMAnchor.smallest_pieces` is about finitely many pairs `(n, d)` and a table of
  whole numbers `m(j, k)`. That such pairs are the pieces of `p`-divisible groups or of vector bundles on a curve, that
  the maps between two of them have the difference of the slopes as their slope, and that the three sums are anomalies
  of a theory with the forces `SU(nⱼ)` and one for the slope, are not formalised. `SMAnchor.pieces_charge` and
  `SMAnchor.pieces_charge_balanced` write the sums out for the four pieces `(1, 0)`, `(3, 1)`, `(2, 1)` and `(1, 1)`.
- **Charges, shears and light as whole numbers.** `SMAnchor.planeShear` is a 2×2 table of whole numbers, and
  `SMAnchor.roundTrip` is a product of such tables along a list. That a stack of seven-branes causes such a shear when
  one goes round it, that branes on a surface may leave a single shear, and that arrangements which close up exactly
  belong to elliptic surfaces, are not formalised. That the numbers of arrows are pairings of charges is a hypothesis.
  `SMAnchor.lightCharges` is a space of lists of rational numbers; that its members are the forces of the kind of light
  that quantum effects leave massless is physics and not formalised. That the classes of `SMAnchor.SameDirection` modulo
  three are the cusps of `X(3)` is not formalised either. The strength in `SMAnchor.family_shears_close` is any whole
  number and the modulus in `SMAnchor.three_le_copies` any positive one; to read them as the number of copies is a
  choice, made after the answer was known, and no theorem ties the two. In `SMAnchor.like_arrows_le` the two
  inequalities are the hypotheses, and in `SMAnchor.orbifold_families` the arrows are counted by the rule of the source:
  branes, representations and the hidden directions do not occur.
- **Triangles, equations and turns.** The left-handed quark doublets, the Higgs-like doublets and the right-handed
  up-type quarks enter `SMAnchor.up_quark_triangle` and its neighbours as three equations between whole numbers; that
  they are arrows, and that their triangle is behind the masses of the up-type quarks, is not formalised. In
  `SMAnchor.family_fits_iff` a family is a list of charges, and which particles run between which pieces is told in
  words only; that other charges with the same numbers of arrows give the same answer is linear algebra and not
  formalised. `SMAnchor.BreaksOfEquation` speaks of two polynomials and of the roots of `A³ − B²` with their
  multiplicities, and `SMAnchor.FitsInfinity` of a 2×2 table. Known and not formalised are: that the curve has its
  double points at these roots; that going round one of them shears the grid of the two periods with the strength of the
  break; that going round all of them and round infinity brings every period back; that the degrees asked for leave
  nothing at infinity; and which breaks can sit there otherwise (Kodaira's list). So it is known and not formalised that
  the breaks of an equation, if all of them are pinches, give a list of pieces that closes up. For such lists it is
  proved that the strengths add up to the same number in every grid which all the shears keep
  (`SMAnchor.strengths_in_every_grid`) and that strengths which add up to `12n` turn every direction `n` times full
  circle (`SMAnchor.strengths_count_turns`). If the break at infinity is no pinch, the first of these holds with its
  Euler number as its strength; that is known and not formalised (the two surfaces are isogenous; Schütt and Shioda,
  section 7.7). `SMAnchor.family_from_equation_iff` compares strengths only and says nothing about the directions of the
  breaks. `SMAnchor.fullTurns` is defined by the signs of pairings of a real direction with its images. That a trace
  outside the range from `−2` to `2` means that some direction is stretched by a fixed factor in every round is linear
  algebra and not formalised.
- **Ranks of four pieces.** In `SMAnchor.four_ranks_threefold` and its neighbours the ranks are four (or three) whole
  numbers, which may be zero or negative unless the statement says otherwise. That they are numbers of branes, and that
  a rank above one gives a force of the kind of the strong or the weak one, is not formalised.
- **Branes that bind.** `SMAnchor.Binding` is a list of whole numbers: how many like branes each stack holds, and how
  many branes of each piece make up one of them, as Cachazo, Katz and Vafa (2001, pp. 6 and 7) count them. That a scalar
  field which takes a value binds two branes, that `N` like branes give a force like `U(N)`, that fields in opposite
  pairs can be heavy, that an anomaly makes the carrier of a force heavy, and that `|m(j, k)|` arrows count the chiral
  fields is physics and not formalised. The statements do not ask whether arrows join the parts of a bound brane,
  whether a potential prefers this way to bind, or whether light stays massless in a given hidden space; that it has no
  anomaly is needed for this and not enough (Ibáñez, Marchesano and Rabadán 2001, p. 8). `SMAnchor.matterFields` and the
  sums of squares count components of fields, with the heavy carriers of force included.
- **The lock and the group of four pieces.** In `SMAnchor.full_lock` and its neighbours something built from strings is
  a list of four whole numbers with the sum zero. That a string has two ends with opposite charges, that `nⱼ` divides
  the surplus of ends `Nⱼ` for something that feels no force `SU(nⱼ)`, and that `∑ⱼ lⱼ nⱼ vⱼ = 0` means that light has
  no anomaly with the forces of the pieces, is physics and not formalised. `SMAnchor.NoAnomaly` asks that certain
  products of points of the circle be one, one product for each piece. That a disturbance of the force on a piece, an
  instanton, comes with such a product as its phase is not formalised. For phases that are the same on all branes of a
  piece the condition is in print (Burrington, Liu, Mahato and Pando Zayas 2006, eq. (2.7)), there as here only for the
  disturbances on the pieces themselves. In string theory it has to hold for those elsewhere in the hidden space too
  (Berasaluce-González, Ibáñez, Soler and Uranga 2011, eqs. (2.9) and (2.14)). The numbers `wᵢ` of
  `SMAnchor.disturbances_spare_the_group` stand for these, and which of them exist is not asked.
  `SMAnchor.family_matter_is_standard` says how the matrices act on the six kinds of fields; that these are quarks,
  leptons and Higgs-like doublets is told in words.
- **Pieces with images in a mirror.** In Lean a mirror is a table `R` of whole numbers with `R² = 1` and determinant
  `−1`, and pieces and images are lists of pairs of whole numbers. The rest is taken from the literature and not
  formalised: that an orientifold acts on the charges by such a table (Degtyarev and Salepci 2013, p. 7, for the two
  kinds of table and the reversed order; Franco and others 2007, pp. 43 and 44, for an example with branes), that the
  charges of all branes and images add up to four times the charge of the mirror plane, how many tensors a stack has,
  and that light, which charges an image with the opposite sign, has no anomaly if `∑ⱼ lⱼ nⱼ vⱼ = 0` over all branes and
  images (Anastasopoulos, Cvetič, Richter and Vaudrevange 2013, eqs. (3.2) and (3.9) and Table 4). A stack that is its
  own image has orthogonal or symplectic forces. In `SMAnchor.mirrored_two_families` and
  `SMAnchor.mirrored_three_families_alone` the symplectic ones, `Sp(2) = SU(2)`, are assumed. That pieces and images
  close up exactly together, the mirror plane having no shear, is a choice, carried over from the sets without images.
  Whether a hidden space with a given set exists is not asked. That arrows are particles, and which ones, is told in
  words, as for the sets without images.
- **Families on any number of single branes.** `SMAnchor.CarriesFamiliesNet` counts arrows less arrows the other way,
  sorted by the hypercharges of the pieces they join. What is left aside, fields in pairs of opposite charge and fields
  without charge, can be many, and nothing is said about their masses. In `SMAnchor.further_pieces_close_any_set` and
  `SMAnchor.seven_branes_with_empty_pieces` the further pieces have no number of branes; that they may be empty, and
  then bring no matter and no force, is told in words.
- **Demands that do not notice the twist.** In `SMAnchor.twist_blind_rules_set_no_limit` and
  `SMAnchor.twist_blind_rules_allow_all_or_none` a demand is any property `P` of the charges, and that the shears keep
  it is a hypothesis about `P`. So the two results say nothing about a rule until this has been checked for it.
- **Braids as words, and loops as numbers.** In `SMAnchor.trivial_table_iff` and the six results after it a braid is a
  word in two crossings and their reverses, up to the one rule `aba = bab`. That these words are the braids that can be
  drawn in space, up to moving the strands without cutting them, is not formalised. Loops do not occur in the statements
  either. "Three loops" stands for "every strand ends at the place where it started", and how often two loops are wound
  round each other is half the number of crossings of the two strands, counted with sign.
- **Matter and antimatter as tables.** `SMAnchor.matter_differs_iff` is about unitary tables and the phases of their
  rows and columns. That the quarks mix by such a table, that the phases of the quark fields may be chosen freely, and
  that for three families the mixing makes matter and antimatter behave differently if and only if the table cannot be
  made real and no two quarks of the same charge have the same mass, is physics and not formalised. With more families
  this is enough, but not needed. For neutrinos the phases need not be free, so the statement is about quarks. The
  condition on `N` in `SMAnchor.three_families_from_both_sides` asks only that some table of `N` families cannot be made
  real. Other fields, such as a second Higgs field, can bring in further differences between matter and antimatter, also
  for fewer families; they are not covered. That everything comes in as many alike copies as there are families is a
  demand on all arrows between the pieces, the Higgs-like fields included. In `SMAnchor.StackRule` light and the strong
  force are something the branes can leave when they bind; that they do bind like this is not asked. In
  `SMAnchor.masses_on_four_stacks`, `SMAnchor.neutrino_mass_on_four_stacks`, `SMAnchor.higgs_fields_stay_apart`,
  `SMAnchor.outside_effect_leaves_two_charges` and `SMAnchor.doublets_left_over` only charges under the stacks are
  compared. Whether there is such an effect from outside, and how strong it is, is not formalised, and neither are the
  masses in `GeV`. In `SMAnchor.never_three_without_empty_pieces` the numbers of arrows are net numbers: fields in pairs
  of opposite charge are not seen, and that such pairs are heavy is assumed. That a string with one end on the weak
  stack is a doublet of the weak force, that a forbidden mass is zero or very small, and which masses have been
  excluded, is physics and not formalised.
- **The quarks as a curve and a point on it.** The statements are about pairs of Hermitian tables. That the masses and
  the mixing of the quarks are such a pair, that its basis has no meaning, and that antimatter has the complex conjugate
  tables is textbook and not formalised. "The same plane curve" means the same equation, so a part of a curve that
  counts twice is counted twice. For real `x` and `y` the values of `x A + y B` are the numbers `−z` on the curve.
  `SMAnchor.pointCurve` is a curve in the sense of the library's `WeierstrassCurve` and may have a singular point, and
  `SMAnchor.such_a_curve_can_be_elliptic` shows by one example that it need not have one. That the points of such a
  curve other than a singular one can be added, and that `(X, −Y)` is then the opposite of `(X, Y)`, is in the library
  and is not used here. At a singular point `Y = 0`, and "its own opposite" means only this. If two quarks of the same
  charge have the same mass, the point is such a singular one (by hand, not formalised). Only in the first two results
  are the averages of the squared masses taken off, and only there is the point meant that lies on the second curve. The
  results on pairs of tables compare the same two numbers with the averages left in. This makes no difference, because
  the plane curve fixes the averages and with them the change of the first number (by hand, not formalised). The words
  "ten numbers", the counts of free numbers and the genus are not part of the statements. The same holds for the tables
  of the charged leptons and the neutrinos, but if neutrinos are their own antiparticles there are two more phases,
  which these tables do not show. Matter can differ from antimatter in other ways too, by a second Higgs field for
  example, and this is not covered.
- **Masses as tables, and what is left out.** In `SMAnchor.equal_numbers_of_charge`,
  `SMAnchor.families_leave_light_doublets` and `SMAnchor.odd_families_leave_a_massless_quark` a mass is an entry of a
  table, and the only thing asked of it is that it keeps a charge. That the masses of particles form such a table, that
  all terms keep the charges of the stacks as long as nothing from outside breaks them, and that a particle without an
  allowed mass term has no mass or only a very small one, is physics and not formalised. The numbers of rows and columns
  with each charge are conditions, and which charge a string of each kind has is said in words. That a quark without a
  mass of this kind is in conflict with experiment is not formalised either. The examples
  `SMAnchor.three_families_with_every_mass` and `SMAnchor.two_families_with_every_mass` compare charges under the
  stacks. That an allowed term is there, and how large it is, does not follow. In
  `SMAnchor.three_families_every_piece_filled` the pieces, their images, the arrows of the families and the pairs of
  opposite charge are formal. That every further particle then has a partner, and that the two can have a mass together,
  is said in words and was checked by computer. In `SMAnchor.four_pieces_with_images` it is a condition that no arrows
  run between the strong stack and its image, and that without colour sextets the quarks need this for their masses is
  the argument of `SMAnchor.odd_families_leave_a_massless_quark`. The new heavy particle of the stacks with three empty
  pieces is not formalised.
- **Three stacks with their images.** `SMAnchor.ThreeStacks` is a list of equations between whole numbers. That the
  first two of its stacks give forces like the strong and the weak one, that an arrow is a particle with the hypercharge
  of its end less that of its start, and that a stack and its image together give one force is physics and not
  formalised. The condition that hypercharge has no anomaly is the one of `SMAnchor.CarriesMirroredFamilies`. That a
  combination of the abelian charges with an anomaly has a massive force, that one without an anomaly may have a
  massless one, and that a stack that is its own image has no abelian charge is not formalised. In
  `SMAnchor.hypercharge_alone_iff` the last of these is a condition: a combination has to be zero on such a stack. That
  the further places are empty is said in words: the statements count the pieces and do not ask what else sits on them.
- **Light and heavy quarks.** `SMAnchor.LightAndHeavyQuarks` is a list of equations between whole numbers. That a brane
  and its image have opposite charges under a light, that an abelian force with an anomaly cannot stay without a mass,
  that a Higgs field can take a stack apart, and that a mass joins two arrows of opposite charge is physics and not
  formalised. The equal numbers in this list are what masses need; that some Higgs field on the stacks then gives every
  quark a mass is not shown. The masses are assumed to keep the charge under the strong stack, also where its force is
  massive. Effects from outside the stacks could break this charge. That a stack that is its own image carries a weak
  force and has no abelian charge is an assumption about the mirror plane. With the other kind of plane a brane and its
  image give a second light instead. `SMAnchor.OneLight` compares combinations of the abelian charges; that each
  combination without an anomaly gives a kind of light is a demand rather than a fact, as in
  `SMAnchor.hypercharge_alone_iff`. Particles without colour are not asked to be heavy.
- **Places and branes.** `SMAnchor.OnPieces` and `SMAnchor.FillsPlaces` are statements about charges. A place is a piece
  in the list that closes up, not a point in space, and the sign of its charge is free, because the closing does not
  notice it. In `SMAnchor.FillsPlaces` it is free for every brane, so a brane and another one with the opposite charge
  may share a place. In `SMAnchor.OnPieces` every piece has one sign for all its branes. If opposite branes could share
  a piece there, sets with six copies of every kind of quark would be as small (computed, not formalised). In
  `SMAnchor.OneLight` it has to be said which branes form one stack. The branes are named there by their charge alone or
  by their place and their charge, and on six places the two can give different answers. Whether branes on such places
  are stable, and whether the strong stack and its image stay apart when they share one, is not formalised and not
  answered here.
- **The equation behind ten branes.** In Lean the equation is a pair of polynomials with the breaks as roots, as in the
  item on triangles, equations and turns, and it meets the branes only through the places and the strengths. The order
  in which the pieces are met does not occur, and how a break changes the charges is not formalised. So
  `SMAnchor.ten_branes_on_an_equation` does not say which stack sits on the break of strength nine. Nor do the breaks
  alone fix the charges, because these also depend on the value of the dial from which one looks. In one real equation
  with the strong stack on the break of strength nine, they are those of the set with three families on one side of the
  other real break, and on its other side six arrows run between the strong and the weak stack (computed, not
  formalised). That two equations of the form in `SMAnchor.four_breaks_one_equation` are the same up to a change of the
  dial and of the scale is told in words. That four places seen as an equilateral triangle from one of them can be
  carried to the corners of a regular tetrahedron, that no change of the dial alters the ratios `r` and `s` of
  `SMAnchor.six_breaks_can_be_moved`, and that complex conjugation acts on the charges as a mirror (Degtyarev and
  Salepci 2013, p. 7) is known and not formalised. In Lean two numbers at least are free for the strengths
  `4, 4, 1, 1, 1, 1`; that there are no more is taken from Schütt and Shioda (2009, p. 47).
- **Nothing left to adjust.** In Lean this is a statement about the places of the breaks: among the equations with the
  given strengths, no double ratio of four places takes infinitely many values. That a change of the dial does not alter
  the double ratio is textbook. An equation could have the same places and still be another one. For four breaks whose
  strengths are squares there is only one, up to the scale and a change of the dial
  (`SMAnchor.four_breaks_one_equation`); for six breaks of strength four this is not formalised. The closing and the
  equation are two demands in Lean. The pieces close up in some order, and there is an equation whose breaks have the
  strengths of the pieces. That going round all breaks of an equation changes nothing, and that it gives charges to its
  breaks, is known and not formalised.
- **One full turn with a mirror.** `SMAnchor.MirroredTrip` is a statement about a list of charges that begins with that
  of the weak stack. A round trip has no beginning, so this is no loss. The mirror is asked to carry the list into
  itself, run backwards. So, if every place is met once, at most one place besides that of the weak stack is its own
  image. An equation with real coefficients can have more breaks on the real line, and seen from one value of the dial
  the charges of these breaks need not go over into themselves. For such trips a program found at most three families as
  well, with charges up to eight (computed, not formalised). That a mirror reverses the way round is known (Degtyarev
  and Salepci 2013, p. 7) and not formalised. A stack has the charge of its place, whose sign is free in the closing.
  What the cases say about masses is told in words: under the abelian charge of the strong stack a quark doublet counts
  one, a string between this stack and its image two, signs left aside, and a Higgs field nothing, so the three cannot
  add up to zero. That a pair of opposite stacks on one place is unstable, and that the mixing table is the one of
  nature's quarks, is physics and not formalised either.
- **Two full turns with a mirror.** `SMAnchor.ApartFromImage` says only that the strong stack and its image lie on
  different places and that no arrows run between them. What this is good for is physics and not formalised: a stack on
  top of its opposite is unstable, and a down antiquark between the strong stack and its image gets no mass from a Higgs
  field. A place counts as a place also if its charge is zero, and a place that the trip meets twice counts twice. That
  a trip makes exactly two full turns is said as "at most two, and not at most one". That the strengths of the pieces
  add up to `24` when the hidden space of F-theory closes up into a sphere is cited, not formalised.
- **One strong stack for each family.** `SMAnchor.StrongStacksOnTrip` asks that every strong stack brings at least one
  quark doublet and as many up antiquarks. Sets with a strong stack that brings none, or some of the opposite hand, are
  not covered. A family is counted by its quark doublets. With more than one strong stack there is more than one strong
  force, so such a set is not yet the Standard Model. That something merges these forces into one is an assumption. That
  a mass term has to keep the charges of all stacks is physics and not formalised, and
  `SMAnchor.quark_masses_keep_the_strong_stack` is about sums of unit vectors. With leptons as a fourth colour one, two,
  three and four families fit on one full turn, and no more. Of this only the set with four is formalised, the rest was
  done by hand and with a small program (not formalised).
- **All stacks at one point.** `SMAnchor.AtOnePoint` asks only for simple charges, for the shear that one trip leaves
  and for the sum twelve. No surface occurs in Lean, and it was not checked whether one belongs to every set that serves
  as an example. Where the charges on such a surface are simple, it has all these properties and more, so the limits
  hold for it too, but a set that occurs here may be missing there. Which of the sets can stay together at one point is
  the subject of the next item. `SMAnchor.StacksFillPoint` and `SMAnchor.FilledWithMirror` do not ask for the sum
  twelve, because it follows. The mirror and the simple charges are taken over from published examples. That the strong
  stacks lie side by side is a demand on the order of the places, and nothing says that nature asks for it. In
  `SMAnchor.families_and_colours_filling_a_point_iff` a set with one colour has no strong force. The set with three
  families and three colours carries, besides the families, three pairs of fields like a pair of Higgs fields, and the
  charges of the stacks forbid a mass term that joins the two fields of a pair (by hand, not formalised). With leptons
  as a fourth colour, a mirror and empty places nothing is shown here from the charges alone.
- **Which stacks can stay together at one point.** `SMAnchor.StayTogether` asks for less than the papers do. There the
  demand is that no string pulls branes at two different places together, and that every place is well split is only a
  consequence, which also fixes the direction that comes first. So the limits hold for the points of the papers too, as
  far as their charges are simple and their mirrors are as here, but a set that occurs here may be missing there. That a
  free brane is a loop with a charge that the trip leaves unchanged, and that the numbers `Nᵢ` found from it are those
  of the papers, was worked out by hand and is not formalised. These numbers say how a free brane splits. They are not
  the numbers of branes that carry our forces, which are chosen freely (three or four, two and one). Arrows are counted
  as the difference of the two directions, so a pair of strings of opposite directions is not seen. The arrows of the
  set with three families that fills a point are those of a known point, `ℂ³` divided by a group of order nine that is a
  product of two cyclic groups of order three, after one duality step at the weak stack (checked with a small program,
  not formalised, and without regard to the mirror). With the mirror the set does not fit there, if the usual rule for
  such points holds (Franco and others 2007, pp. 8 to 15). Before that step a mirror that keeps one place of this point
  also keeps three strings, each between a strong stack and its image. The rule ties the kinds of these strings to the
  kind of force on the kept place. With a weak force of the kind used here at least one of the three is symmetric, and
  then the numbers of branes of this set do not balance (by hand and with a small program, not formalised). So no known
  point is named here that carries this set together with its mirror. For the sets without a mirror no known point was
  looked for.
- **Stacks that bind.** Lean adds up charges and nothing else. That bound branes have the sum of the charges is
  textbook. Whether stacks bind, and which strings of opposite directions stay light when they do, depends on the
  superpotential, which does not occur in Lean. The arrows after they have bound are net numbers, as everywhere here. In
  `SMAnchor.families_on_bound_stacks_iff` the demand to stay together is made of the stacks at the point, before they
  bind, and not of the three stacks afterwards.
- **The point with the fewest places.** That the places with three arrows are those of `ℂ³` divided by a group of order
  three, with a mirror and without, and that those with six arrows are the same point after a duality step at the kept
  place, was worked out by hand and is not formalised. In `SMAnchor.BranesOnThreePlaces` the two sorts of strings are
  only numbers `A` and `S`, and their share in the anomaly, `n − 4` and `n + 4`, is textbook. Lean asks for this balance
  for stacks of one or two branes and for empty places as well, and in the same way in `SMAnchor.BranesOnPlacesAlike`.
  For `SU(2)` alone there is no such anomaly. The demand is the usual one for branes at a point (textbook). The set with
  `SU(5)` does not depend on it, but the ten branes with symmetric strings and the nine branes without a mirror do. For
  the nine branes, four, two and two branes on places that look alike would else be the smaller set. Which force lies on
  the kept place is not part of the statements. By the usual rule for mirrors at this point (Franco and others 2007, p.
  22, table 5) it is `SO(m)` with three antisymmetric strings and `Sp(m)` with three symmetric ones, so that `m` is even
  in the second case. The charges of the vector of `SO(m)` and of `Sp(m)` are written in the same way in
  `SMAnchor.mirrorWeights`. The rule also allows strings of both sorts, but then the anomaly does not vanish for any
  numbers of branes, unless further branes are added. With six strings Lean also has three of each sort with `m = 2n`.
  By a duality step this case leads back to three strings with the wrong force on the kept place, so the rule leaves it
  out (by hand, not formalised). In `SMAnchor.fewest_branes_with_lasting_matter_iff` it is allowed, and it makes no
  difference. That stacks need at least three places holds in the sense of `SMAnchor.StayTogether`, which is modelled on
  a point to which a small surface has shrunk. At a point where as many strings run one way as the other, such as
  `ℂ²/ℤ₂`, two places are enough (textbook). `SMAnchor.StaysMassless` says that the charges are not the same after a
  change of sign. Then a mass for all matter is impossible as long as the forces last. The converse is not claimed: that
  all strings of the smaller sets could get a mass was checked by hand, for the forces that the rule on signs allows.
  The forces `U(1)` of the stacks are left out in the lists of charges, because they have anomalies or touch no string
  (textbook; Lykken, Poppitz and Trivedi 1999, p. 8). `SMAnchor.three_families_on_three_places` and
  `SMAnchor.three_families_without_mirror` compare weights with multiplicity. That they determine the matter is
  textbook, and so is the way in which the forces of the Standard Model lie in three copies of `SU(3)`. In
  `SMAnchor.heaviest_mass_is_the_sum` the couplings are put in. They hold for the simplest superpotential, at the energy
  of the strings and before corrections. If the phase `q` is not `1`, the kinetic terms of the fields must not mix the
  three directions, or else other patterns are possible. For `q = 1` the pattern does not depend on this (Aldazabal and
  others 2000, p. 53). A point with three places that do not look alike, without a mirror, is not examined in Lean. The
  `25` force carriers of `SMAnchor.equal_numbers_on_three_places_iff` include that of the `U(1)` of the stack, which
  gets a mass.
- **The smallest set of stacks with lasting matter and light.** Lean has finite sets of places, whole numbers of branes
  and of strings, and lists of charges, and no hidden space. The numbers of strings are net numbers. Strings that run
  both ways could get a mass in pairs, and they are not counted as matter. `SMAnchor.StaysMassless` says that the list
  of the charges is not the same after a change of sign. Then a mass for all matter is impossible as long as the forces
  last. The converse is not claimed. The demands are the usual conditions for forces without an anomaly (textbook): as
  many strings end as start on a stack of three or more branes, the number of doublets on a stack of two is even
  (Witten's `SU(2)` anomaly), light has no anomaly together with the force of a stack and none by itself. That light has
  none together with gravity is not asked. For families and pairs of doublets it holds by itself, because their
  hypercharges add up to zero. "Light" is one charge `l` for each stack, up to its unit. The other forces `U(1)` of the
  stacks are not part of the statements. Those with an anomaly are heavy (textbook), and the demands only touch the one
  that is taken as light. In the smallest sets it is hypercharge, and not the light that we see, which is left over
  after the Higgs field has broken the weak force. The number of force carriers in
  `SMAnchor.one_family_has_the_fewest_carriers_iff` is `n²` for a stack of `n` branes, so heavy ones are counted too.
  Both comparisons run over all finite sets of places. In `SMAnchor.families_with_light_are_locked` something built from
  strings is only the list of the numbers `N j` of ends minus starts on each stack. That it can be free only if `n j`
  divides `N j` is textbook: the centre of `SU(n j)` must act on it as one. In `SMAnchor.strings_of_families_with_light`
  and `SMAnchor.one_family_is_the_smallest_matter_iff` the two charges of the strong force are written with respect to
  simple roots, as in `SMAnchor.Content.weights`. The second of these statements gives the list of the charges of all
  strings and not the arrangement. The strings of the antiquarks, of the leptons' doublet and of the positron may end on
  up to five different single branes, and there may be branes that no string touches. The statements
  `SMAnchor.fourteen_fields_on_eight_branes` and `SMAnchor.light_alone_keeps_matter_massless` say only that such sets
  exist. The ranks `3, 2, 1, 1, 1`, that light acts there only on the antiquarks, and the charges `1`, `3` and `−2` of
  the strings between three single branes are those of the examples in the proofs.
- **The smallest closing sets with lasting matter and light.** The closing is `SMAnchor.roundTrip`, in the order of the
  places. A place without branes counts as a place and in the round trip, and so does one with the charge zero. In
  `SMAnchor.ClosesWithLastingMatter` Witten's condition is not asked, but the sets with four places and six branes meet
  it. "Smallest" in `SMAnchor.smallest_closing_set_iff` and `SMAnchor.smallest_closing_set_with_light_iff` means that no
  other set has fewer places, that none has fewer branes, and that none with equally many of both has fewer matter
  fields. In `SMAnchor.smallest_closing_set_with_every_place_filled_iff` the places are not compared, only the branes
  and then the matter fields. That the charges of all branes add up to zero for `v = u` and not for `v = −2u`, and never
  in the sets with six branes, was checked by hand and is not part of the statements. In
  `SMAnchor.families_close_with_empty_places` the number of places is not given. It comes from
  `SMAnchor.further_pieces_close_any_set`.
- **The smallest matter with a Higgs field, a neutrino and whole charges.** The setting is that of the smallest set of
  stacks with lasting matter: finite sets of places, net numbers of strings and lists of charges, and no hidden space.
  The Higgs field is none of the strings. It enters only through the charges that are left over when it has its value.
  That its value leaves the forces of `SMAnchor.chargesLeft`, and that a coupling with it can join a string on its stack
  with a string off it exactly if their charges under these forces are opposite, is textbook. The demand on the masses
  only says that the two lists of charges fit together. Whether the masses then differ from zero depends on the
  strengths of the couplings. "Light" is one charge `l` for each stack. In the smallest sets it is hypercharge, and the
  light that we see is the mixture that is left over. The other forces `U(1)` of the stacks are not part of the
  statements. The neutrino is a string on the stack of the Higgs field that feels nothing of what is left, so it feels
  the weak force before the breaking, as the known neutrinos do. This matters: if a string off this stack that feels
  nothing at all counted too, `41` matter fields would be enough (by program, not formalised).
  `SMAnchor.NeutrinosCanHaveMass` asks only that the table of the couplings of the neutrinos with their partners can
  have a certain rank. That the rank is the number of neutrinos that can get a mass in this way is textbook. The sizes
  of the masses are left open. In `SMAnchor.one_neutrino_has_no_mass` the first block is zero because a neutrino that
  feels the weak force has no mass of its own, and in a coupling that contains the Higgs field once it appears only
  together with a partner (textbook). Couplings that contain the Higgs field twice could join two neutrinos without a
  partner. They would fill this block, and they are left out here. In `SMAnchor.WholeCharges` something put together
  from matter and antimatter is a sum of charges of strings and of their opposites, and it counts as free if it feels at
  most the light that is left. That something with colour does not come free is physics and no part of the statement.
  The families of quarks are the strings between one stack `a` and `b`. `SMAnchor.MixingTellsAntimatter` says that some
  mixing table of their size cannot be made real, as in `SMAnchor.matter_differs_iff`. That such tables come from the
  masses of the quarks is textbook. It is not asked that the strong force has no anomaly, or that light has none by
  itself. Whole families have neither (textbook). `SMAnchor.IsFamilies` gives the list of the charges of all strings and
  not the arrangement. The strings of the antiquarks, of the leptons and of the positrons may end on many different
  single branes. All comparisons run over all finite sets of places. `SMAnchor.each_feature_is_needed` says only that
  such sets exist, and not that they are the smallest of their kind.
- **Dark matter beside the smallest matter.** That a field which feels none of the forces and has no coupling with the
  Higgs field would be dark, would last and would have come out of the Big Bang in the right amount is physics and not
  formalised. The statements only say which matter fields there are and that one column of the table of couplings is
  zero. If all three strings that feel nothing have couplings, all three neutrinos can get a mass, and nothing is said
  about that case.
- **The smallest world.** The force carriers are those before the Higgs fields take their values. The part `U(1)` of the
  force of a stack is not counted, and neither is that of a single brane. Only the `L` lights are, and it is not asked
  that they are independent of each other. A Higgs field on `b` has `n b` complex components. With equal weights every
  matter field, every force carrier and every such component counts the same, and each of them stands for two states
  (textbook). A mass from a Higgs field needs a string on `b` and one off `b` whose charges are opposite under all
  forces, together with that of the Higgs field. `SMAnchor.IsWorld` asks this only for the forces that are left over.
  With one light and one Higgs field on two branes this is enough (textbook). With more lights more would be needed, so
  there the statement asks for less than is natural. The same holds for a stack `b` with three or more branes. Nothing
  is asked about masses, neutrinos and whole charges there. In two places more is asked than one might expect. The light
  that is left over has to contain a share of the force of `b`. This leaves out a stack `b` with a single brane, which
  has no such force. There a Higgs field only breaks one of the lights, and such a world can have fewer particles, but
  it has no weak force. And matter and antimatter have to differ through the mixing of the quarks by the force of `b`,
  not only through other forces or through the Higgs fields.
- **The smallest light on the grid `E₈`.** Only statements about the grid are formalised. That the strings between
  twelve branes form this grid, apart from loops round all of them, is quoted. So is that the points of a family of
  curves over the complex numbers which goes round once are, apart from points of finite order, the vectors that are
  left over from it, with these sizes. "Stacks of three, two and five branes" stands for the forces `SU(3)`, `SU(2)` and
  `SU(5)`. In two special families with the size `1/30` one more brane lies on the stack of three or on the stack of
  two, and the forces stay the same (N. D. Elkies, p. 4, not formalised). `SMAnchor.CarriesHypercharge` names only seven
  of the strings of the three stacks. That the `28` strings with the charge zero are exactly the `6 + 2 + 20` strings of
  these stacks follows by counting. The statement holds for every set `T` of strings, also for one that belongs to no
  family of curves, and `T` can be a part of the strings of the three stacks. That `T` then joins all branes of each
  stack, so that its forces are the same, follows by hand from the last part of `SMAnchor.smallest_light_iff`. The list
  of charges gives those under the stacks of three and two and under `v`, but not those under the stack of five. That
  the five and the ten copies form a `5` and a `10` of its force `SU(5)` is known and not formalised. That the charges
  under `SU(3)`, `SU(2)` and `v` make up the group `S(U(2) × U(3))` is the textbook step from charges to a group and not
  formalised either.
- **The tightest lock on the grid `E₈`, and smaller grids.** `SMAnchor.lockSize` is defined as the number of copies of
  `T^⊥⊥ + T^⊥` that fill the grid. That this is the number of elements of the lock is the textbook step from charges to
  groups and not formalised. One divided by it is the square of the volume of a cell of the grid formed by what is left
  of the vectors (`SMAnchor.volume_and_lock`). As forces count those of all strings that feel none of the lights beside
  `T`. If one counts only the strings that `T` itself joins, the lock can have further elements, which belong to the
  forces alone. A program finds that `36` is the largest number then too, that only the same forces have it, and that
  only the number without any light changes, from `1` to `16`. The lights beside two copies form a square grid, two
  lights with squared length `6` at right angles, and the two hypercharges reach only every fifth of them. That is where
  the condition modulo five in `SMAnchor.TwoCopies` comes from (by program, not formalised). The number `36` counts with
  the group that belongs to all lights together. If one takes one circle for each of the two hypercharges instead, then
  `180` elements are felt by no string, five times as many, because five elements of these two circles are felt by no
  string already on their own (by program and by hand, not formalised). Which stack of two belongs to which stack of
  three is not fixed: both ways to pair them are possible, each with its own hypercharges (by program, not formalised).
  That each copy lies in a group `SU(5)` of its own is read off the list of charges and not formalised. On the smaller
  grids the charges are counted in units of the smallest one and then read as `6Y`. That unit has no meaning of its own
  there: the only kind of field on `A₄` can be read as the quark doublet, but also as the `X` and `Y` particles of grand
  unification with the group `SU(5)`. The smaller grids are formed by the strings of `E₈` that do not feel a further
  stack of two, three, four or five branes (by program, not formalised). On `A₄`, the strings of a stack of five branes,
  the tightest lock gives the forces of the Standard Model exactly once, because among all ways to split five the
  product of the parts is largest for `3 · 2` (by hand, not formalised). On `D₅` and `E₆` stacks of three, two and two
  and of three, three and two have the tightest lock. On `E₇` two sets of stacks share it: four, three and two, and
  three, two, two and two (by program, not formalised).
- **Sizes as sums, and the volume of what is left over.** Kinds of fields enter `SMAnchor.square_rule` and
  `SMAnchor.two_squares_rule` only by their shares. The shares do not tell a field from its mirror image, and the square
  of a charge does not show its sign. The strings that feel none of the lights are not among these kinds: they belong to
  one of the stacks, which takes the whole size two. That the shares are the numbers in the formula for points of a
  family of curves, and twice the numbers in the condition that a string has no mass, is read off the sources and not
  formalised. That the determinant `SMAnchor.cellSquare` is the square of the volume of a cell is textbook and not
  formalised either. Volumes for different numbers of lights are lengths, areas and so on, and they can be compared only
  because the length of a string gives a unit.
- **The five branes used up by the hidden space.** `SMAnchor.stringCopies` and `SMAnchor.copiesOn` are numbers that are
  computed from products. That they count the copies of a string less its mirror images is the index theorem, for a
  constant field on a torus and for a field on a curved hidden space of string theory. It is textbook and not
  formalised. The same is true for the following steps. The steps of a constant field on a torus are whole. A field that
  does not balance has to be made up for by the bending of the space, by a field in a second copy of `E₈` or by further
  branes. A string of the stack that feels the field carries no force that can be seen, and a light whose product with
  the field is not zero is heavy. A Higgs field is a string too, and three strings can be tied together only if they add
  up to zero. The masses that a table `M` of couplings gives are the square roots of the eigenvalues of `M Mᴴ`.
  `SMAnchor.OnlyOurForces` leaves room for the strings of the further kind, which do not feel the field. They are heavy
  only if the light `v` is switched on in the hidden directions as well, as a constant background without steps, so that
  it stays a light and changes no number of copies. `SMAnchor.balance_leaves_no_anomaly` adds up over all 240 strings,
  so it counts every field twice, once as a string and once as its opposite. `SMAnchor.SelfBalanced` is the condition
  for a torus. On a curved one the condition of `SMAnchor.half_bending_needs_three` takes its place, and that it stands
  for an equal share of two copies of `E₈` is not formalised either. `SMAnchor.NoMirrorMatter` is about net numbers: it
  forbids a string with more mirror images than copies, but not a string with some of both. It is asked for every single
  string, and this is more than `SMAnchor.WholeFamilies` says, where all strings with the same charges are added up. In
  the results about the grid a field is a table of vectors with whole entries, so it does not mix the five branes. The
  one exception is `SMAnchor.balanced_field_unstable`: there the entries are real numbers, and fields of constant
  strength that mix branes are covered. A field of constant strength that mixes some of them acts in the same way on all
  branes of such a group, and only the copies on the whole group have to be a whole number. This is textbook and not
  formalised, and `SMAnchor.mixed_branes_need_three` starts from it. Fields that mix branes are not covered on curved
  hidden spaces, and also not on a torus if their strength changes from place to place. `SMAnchor.KeptByTwist` says that
  a reflection with moves by half a side changes a field and a background only by a symmetry of the grid. That the torus
  can be divided by the two reflections of `SMAnchor.twisted_box_holds_families` without fixed points, that the field
  and the background go along with this, that the divided space has spinors, that going round it swaps the branes, and
  that it has `n` families, or `2n` if only one of the reflections is used, is textbook or by hand and not formalised.
  `SMAnchor.balanced_field_unstable` is a statement about numbers. That the three strengths of a string in planes at
  right angles can be read off the characteristic polynomial is textbook. So is the formula that the squared mass of its
  lightest state is proportional to `y + z − x` in a weak field, and that a negative one makes the state grow.
  `SMAnchor.massOnBox` is the same formula on a box with given sides, together with the waves that a string can have in
  the directions in which it does not feel the field. It is for the states without spin. For the states with spin one
  half, such as the quarks and leptons, the formula is another one, and they stay without mass. A further background
  without steps shifts these waves. The formula is a definition here, and that it gives the squared masses is not
  formalised either. In `SMAnchor.twisted_box_holds_families` one light beside `v` stays without mass as well. The
  strings of our strong and our weak force have no mass for any polarisation in the hidden directions. So beside the
  force carriers they leave massless fields without spin, as on every torus (textbook, not formalised). The further
  background is chosen, and at this level nothing holds it at its values. Gravity and the size of the hidden space are
  left out. `SMAnchor.WholeFamilies` says nothing about the strings that feel none of our forces. The results name one
  choice of the seven strings of the stacks. Every other choice comes from it by mirrors inside the stacks, which only
  rearrange the particles of a family, or by turning the order of the five branes round (textbook, not formalised).
- **What a proof can say about rules.** Programs are Mathlib's `Nat.Partrec.Code`, started on `0`, and the result is a
  single whole number. That a table of fractions can be packed into one number is not part of the statements. The list
  of proved sentences is any computable function `ℕ → Option (ℕ × ℕ)` whose sentences are true. That a proof checker
  such as Lean gives such a function, if what it accepts is true, is not formalised, nor is any value of the bound. That
  equations in whole numbers can serve as the language, if the result of an equation is the value of its first unknown
  in the first solution that a fixed search finds, is not formalised either.
- **Kinds of rule for the masses.** As in `SMAnchor.group_leaves_open`, a world is a list of three positive strengths
  and four tables. Textbook and not formalised: that unitary tables make every table of masses diagonal, with the masses
  as its entries; that quarks with different masses do not mix, apart from a renaming of the families, exactly if `A Aᴴ`
  and `B Bᴴ` commute; and that for three families the terms of `SMAnchor.familyEnergy` and `SMAnchor.familyEnergyDet`
  are all the terms with at most fourth powers. `SMAnchor.fourth_powers_leave_three_open` speaks of diagonal tables
  only. `SMAnchor.determinants_let_any_masses_rest` says that the energy rests there, not that it is lowest there. That
  for some masses it is also lowest there was found by a program.
- **Numbers that hold at every energy.** The equations of first order (one loop) are taken from the literature and are
  not derived here; `t` is the logarithm of the energy divided by `16 π²`. They hold where all particles of the theory
  take part, so "every energy" means every energy above the masses of all particles, in the Standard Model above about
  the mass of the top quark. Textbook and not formalised: that `P Q = Q P` means that the quarks do not mix, apart from
  a renaming of the families; that for three families `det (P Q − Q P)` is different from zero exactly if matter and
  antimatter differ in the quarks' mixing, and that then no two quarks of one kind have the same mass; and that for
  three values the numbers `SMAnchor.powerRatio` with `m = 2` and `m = 3` fix their ratios. A steady number has to be
  steady for all positive strengths of the three forces and for every contribution of the leptons that is not negative,
  not only for the measured ones. `SMAnchor.steady_numbers_follow_two_ratios` speaks of paths, and
  `SMAnchor.steady_numbers_are_made_of_two_ratios` of numbers that are defined for all worlds without a massless quark.
  For a number that is defined for a part of these worlds only, it is not claimed that two worlds with the same two
  ratios have the same value if no such path joins them. `SMAnchor.equal_gaps_can_rest` is a statement about one energy.
  All tables on the path in `SMAnchor.four_families_allow_more` are real, so matter and antimatter do not differ there,
  although the determinant of `P Q − Q P` is not zero.
- **Two Higgs fields, supersymmetry, electrons and neutrinos.** The equations of first order are again taken from the
  literature and are not derived here. With two Higgs fields each table counts the masses in units of the strength of
  its own Higgs field, and the field that gives the down-type quarks their masses also gives them to the electron, the
  muon and the tau. `SMAnchor.other_theories_leave_nothing_steady` asks for a connected set of worlds; if the set falls
  into several pieces, it can be used for each of them. The equations for electrons and neutrinos are written in the
  frame in which the table of the electron, the muon and the tau is diagonal; this frame does not change with the
  energy. The effect of the tiny masses of the neutrinos on all other equations is left out, as in the literature. If
  the neutrinos get their masses in the same way as the quarks, the equation for the electron, the muon and the tau has
  one more term, which is far too small to be noticed (by hand, not formalised). The equation for the neutrinos is that
  of the Standard Model or of supersymmetry; with two Higgs fields without supersymmetry it holds in this form only if
  the further term contains one of the two fields alone. That one of the neutrinos has no mass exactly if the
  determinant of their table is zero is textbook.
- **Equations that stay right.** The equations of first order are those of the two items before. A system of equations
  is here a list of functions of the two tables that have to be zero. That turnings of the tables do not matter says
  that it is about masses and mixings. That the first derivative is onto at the zeros says that the equations are
  independent. So one equation that stands for several, such as a sum of squares that has to be zero, is not covered in
  this form. In this count a massless quark is two equations, because the determinant of its table is a complex number.
  `SMAnchor.RightAtEveryEnergy` is a demand on all histories of the tables in `W`, for every function `e(t)` that is not
  negative and for which the tables obey the law at every `t`, while the strengths of the forces are one given list of
  functions. That `e(t)` has an equation of its own in nature is not used. That the sums of squares named in the
  theorems have two different values is so in nature, because the strengths change with the energy (textbook, not
  formalised). That a massless quark stays massless, and that a world whose mixing does not tell matter from antimatter
  keeps that, is textbook and not formalised. `SMAnchor.equations_follow_two_ratios` and
  `SMAnchor.lepton_equations_follow_one_ratio` speak of paths. For two worlds with the same ratios that no such path
  joins it is not claimed that an equation holds in both or in none. `SMAnchor.two_equations_are_possible` and
  `SMAnchor.one_lepton_equation_is_possible` give equations for each world by itself, and do not say which values the
  ratios should have.
- **Equations that tie the groups together.** Here the strengths have their own equation, while in the item before they
  are a given list of functions. In the law itself `y`, `g` and `λ` may be any real numbers; that masses and strengths
  are positive belongs to `SMAnchor.LikeOurs`. The numbers `b` are any three real numbers with `b₀ ≠ 0`. That they are
  `41/10`, `−19/6` and `−7` in the Standard Model, and that further particles which feel nothing but the forces change
  only them, is textbook and not formalised. `SMAnchor.LeavesOutQuarks` and the two definitions like it ask whether a
  world obeys the equations, not which value `F` has, and only for pairs of worlds that lie both in `W`. In
  `SMAnchor.separate_rules_are_at_most_five` every single equation has to be right at every energy by itself. A system
  that is so only as a whole, and that names all three groups only as a whole, is not covered.
  `SMAnchor.rules_without_one_group_follow_five_numbers` and `SMAnchor.rules_for_every_list_of_particles` speak of
  paths, as in the item before. That the equations of a system that leaves out a group do not depend on those of the
  five numbers that belong to this group is clear from the definition and not stated.
  `SMAnchor.as_many_rules_are_possible` and `SMAnchor.a_sixth_number_names_all_groups` give equations for each world by
  itself. Every mass is here a coupling to the Higgs field. Masses in GeV contain in addition the size of this field in
  empty space, which changes with the energy too, and equations with it name an energy. The masses of the neutrinos do
  not occur, and neither does the angle that says whether the strong force tells matter from antimatter. That this angle
  does not change to first order is textbook.
- **Rules that only multiply.** The exponents are any real numbers, and the powers are Mathlib's real powers. For the
  Higgs field's own number the absolute value is taken, because it may be negative. It may also be zero: then its power
  is zero if the exponent is not zero, and one if it is. That a rule is right at every energy is asked of all worlds in
  an open set `W` that obey it at one energy. This set may be as small as one likes, but one world alone is not enough:
  a product that happens to keep its value along the history of one single world is not excluded. On the stretch of a
  history that is looked at, the quarks of each kind have positive masses that are all different. By
  `SMAnchor.worlds_like_ours_have_masses` this is no further demand on worlds like ours, and since masses and sizes of
  mixings are unique, it does not matter which unitary tables are taken. The sizes are those of the nine entries of the
  mixing, not the mixing angles. The tangents of the angles `θ₁₂` and `θ₂₃` are quotients of two entries, so they are
  covered. Products that contain other functions of the angles, such as the cosine of `θ₁₃`, are in general not covered.
  The masses are couplings to the Higgs field. A mass in GeV contains as a further factor the size of this field in
  empty space, which changes with the energy too. This factor is not among those allowed here; it drops out of a product
  in which the exponents of all masses add up to zero. `SMAnchor.two_products_can_be_right` also covers histories of
  worlds that are not like ours.
- **What a rule can fix, and basic numbers.** A rule is any property of the numbers of a world, also one that makes no
  sense in physics. It may not contain the energy: a rule that gives a ratio as a function of the energy names an
  energy, because it needs a unit for it. A rule that does not name the mixing may speak about `u`, `d`, `y`, `g` and
  `λ`, and not about the tables `A` and `B` themselves. A rule about the mixing alone may speak about the phases of `V`
  as well. These are not determined by the point, and a rule that is right at every energy must be right for every
  choice of them. The value `K` of the product is asked only of worlds like ours with `λ ≠ 0`. In the statements about
  basic numbers nothing is asked about how these depend on the energy, not even that they do so without jumps. They are
  positive, and the exponents are any real numbers. In the statements about one single world the law is written down for
  the three strengths alone, and for the three masses alone with a common part that may be any function; that these are
  parts of the law of first order is printed and can be read off from `SMAnchor.AllNumbersRun`. A product in which
  powers of strengths and powers of mass ratios stand together is not treated there.
- **Drifting mass ratios.** The ranges are asked of the numbers of the world at one energy. That our world lies in them
  at the energy that belongs to the mass of the top quark is read off from printed tables and not formalised. They are
  wide for the light particles, and only a few per cent wide for the top quark, the strengths and the Higgs field's own
  number, because with wider ranges for these the paces of the Higgs particle and of the bottom quark could no longer be
  told apart. Other pairs have paces that are much closer together, but their order does not depend so strongly on these
  ranges. The masses of the W, the Z and the Higgs particle are put in by their formulas of lowest order. The masses are
  numbers that go with an energy and not the masses of particles at rest. The statement is about that one energy and not
  about all energies: a ratio of two particles of different kinds can stand still for a moment at another energy; for
  the electron and the Z particle this happens near `10⁹` GeV (with a program, not formalised). The numbers `V` of the
  curve need not depend on the energy without jumps.
- **Masses as the zeros of a function.** That the mass of a particle is a zero of a function, that the tones of a hidden
  space look like masses from outside, and that the tones of a flat closed space are the lengths of the vectors of a
  shifted grid is textbook and not formalised. In the theorems `Λ` is any additive subgroup of any real space with an
  inner product, so it need not be a grid. Only the tones of one wave are compared, with one shift `a` and one mass `M`
  of its own. The masses of the three particles enter as bounds in MeV. In `SMAnchor.koide_is_about_zeros` the three
  numbers may be any real ones, also negative.
- **The infinite unit ball.** In the theorems `M` is any symmetric operator with a dense domain; that the masses of
  particles are the definite values of such an operator is quantum theory and not formalised. States are vectors of
  length one, and two of them that differ by a complex factor are not identified. Quarks are never seen alone. For them
  the picture is meant with the three quarks of one kind as directions and with the table of their squared masses as the
  operator. The slope is taken along great circles on which `M` is defined. The special directions are counted over the
  complex numbers. The numbers in `SMAnchor.restingMasses` are only the definite values; an operator can have a
  continuous range of values beside them, of which the theorems say nothing. In `SMAnchor.energy_of_a_wave` the wave is
  a polynomial on the whole space and not its restriction to the surface. That `SMAnchor.surfaceEnergy` is minus the
  Laplace operator of the surface there, and that every wave on the surface is a sum of such waves, is textbook and not
  formalised. The limit in `SMAnchor.energy_counts_the_zero_planes` is one of numbers for balls with finitely many
  directions, and the wave for a given `l` is one example: other waves with the same energy can be zero on fewer or on
  curved surfaces. What holds for all of them is `SMAnchor.zeros_cost_energy`. `SMAnchor.ballVolume` is the usual
  formula; that no other way to continue the volume is as natural is not claimed.
- **Two heights on one ball, and a ball that gains directions.** That the two kinds of quarks have their heights on one
  and the same ball, that these are the expected values of the tables `A A*` and `B B*`, where `A` and `B` tie the
  quarks to the Higgs field, and that the exchange of matter and antimatter acts on this ball as a map that turns `i`
  into `−i`, is physics and not formalised. Special directions are counted over the complex numbers. `W₁` and `W₂` may
  be larger than needed, so the theorem is about the fewest special directions. On a ball that has only the three
  directions of the families, a height has two special directions if the three quarks of its kind have three different
  masses, and fewer if two of the masses are equal. There the statement is known (see the sources). The first theorem
  needs only that no exchange with `C(C x) = x` keeps both heights, and the example excludes all exchanges. In
  `SMAnchor.new_masses_sit_between_the_old` the expected values are those of symmetric operators on spaces of finite
  dimension. That a ball has more directions later than it had before is not a statement about time or about the
  universe.
- **What the law of change leaves open.** A mass stands for the coupling of a particle to the Higgs field. In
  `SMAnchor.any_values_at_one_energy` the history is only said to exist near the energy `t₀`; how far it goes on is not
  said. The conditions on the way from `a` to `c` in the two results on ratios are about the history itself, and that
  our world meets them with the bounds named in the text comes from a program. That the map lists the kinds of rule that
  people have tried is a judgement and not a theorem.
- **Whether zooming brings the same numbers back.** The number `t` is a logarithm of the energy, so zooming in by a
  fixed factor is a step of fixed length in `t`. A mass stands for the coupling of a particle to the Higgs field. The
  Lean statement compares the squares of the strengths, one sum over all masses and the Higgs field's own number. So it
  also covers a world that comes back only up to a turn of the three families or up to the sign of a strength. What
  happens at higher order, or at energies where these equations do not hold, is not said.
- **One neutrino without a mass and a rare decay of nuclei.** With the table `R` of the partners' own masses the table
  of the light neutrinos is `−M R⁻¹ Mᵀ`, up to corrections that are tiny if the partners are heavy (textbook). The
  theorem needs only that the table goes through two partners, so `S` is any table. The zero is exact for this table.
  Finer quantum corrections can give the neutrino a tiny mass, which makes no difference to the windows. That the rate
  of the decay goes with the square of the effective mass, and that partners much heavier than about a tenth of a GeV
  hardly add to it, is textbook physics too. The masses are in thousandths of an electronvolt, and their numbers
  `1, 2, 3` are the usual ones, with the second heavier than the first. The ranges that are put in contain those of
  three standard deviations in the four analyses that the Review of Particle Physics lists.
- **One and the same rule at every tick.** Time does not occur in the statements: a tick is the number of a row. A mass
  is a number `E` with `A v = E v` for some `v ≠ 0` (`SMAnchor.IsMassOf`). That for the ball of all states these are the
  heights at which the slope is zero is `SMAnchor.slope_vanishes_exactly_at_definite_mass`. That the old part of the
  table stays as it was when a tick is added can be seen from the entries and is not a hypothesis. In
  `SMAnchor.special_ticks_can_give_any_masses` the special directions are tied to nothing. In
  `SMAnchor.endless_ties_can_give_any_giants` nothing is said about multiplicities; for equal numbers in the list it may
  be the same mass. In `SMAnchor.masses_follow_the_own_values` the order of the own values is given by a list `o` of the
  ticks. That a value may stand for the square of a mass is a remark, and so are the age of the universe in Planck times
  and the bound for the gaps. For this bound one takes `c_0 = 0`, because another `c_0` only shifts all masses by the
  same amount. In the ladder the equal factors on average are a remark about `d_j = q^j` with `0 < q < 1` and `lo > 0`:
  then `m_j/q^(2j)` stays between `lo` and `hi`. That a mass outside the band would belong to a particle, and that the
  whole band is like one particle that can move, is a reading.
- **A polynomial that builds itself.** The polynomials are written with the squares of the sizes of the ties, because
  only these matter for the masses. In `SMAnchor.a_special_first_tick_leaves_a_steady_mass` the number of steps is
  written as `n + 1`, and so is the number of directions of today in `SMAnchor.a_mass_stays_within_the_next_tie`. That a
  mass "can nearly stand still" is one example with a number `A` put in by hand. Nothing is said about how long a mass
  of another rule takes to settle down. The rule for given masses in `SMAnchor.any_different_masses_from_linked_ticks`
  belongs to one number of steps: the masses after fewer or more steps are then others. The product of the masses is
  taken over the explicit list `2 − 2 cos(kπ/(n + 1))`. Chebyshev's and Hermite's polynomials are those of Mathlib
  (`Polynomial.Chebyshev.S`, `Polynomial.hermite`).
- **Primes in the simplest growing ball.** The product runs over the explicit list `2 − 2 cos(kπ/(n + 1))`. That the
  numbers `k` without a common divisor give exactly the masses that are there for the first time is part of
  `SMAnchor.simplest_ties_know_the_primes`. In `SMAnchor.primes_per_tick_leave_no_big_gap` the mass of the particle with
  the prime `r` is written as `1/(r − c)` from the start. With `c = 0` every prime counts once per step. With `c = 1` it
  counts as often as it divides, which is `1/r + 1/r² + … = 1/(r − 1)` on average. The measured masses do not occur in
  the statement: the muon is about 206.8 times as heavy as the electron, which is more than `2^7`, and the tau about
  16.8 times as heavy as the muon, which is more than `2^4`. The true number of primes in between is much larger.
- **Primes as clocks.** The direction of the hand of `p` at the time `t` is the fractional part of `t/p`. The time is a
  real number, so the hands may jump or glide. The product of all prime numbers up to `N` is `primorial N` in Mathlib.
  In the statement on the ball the number that counts after `l` steps is `l + 1`, as in
  `SMAnchor.each_tick_splits_a_prime`. The last statement is about all natural numbers `M` and `N`. That includes the
  prime numbers, and it covers both directions, often or seldom. In the statement on loops only the lap times count, not
  the space in which the loops lie. In the statement on the cost of a step the clocks are the powers `p^k` with
  `1 ≤ k ≤ n` of the prime numbers `p ≤ n`. No other power of a prime number divides `n`.
- **A clock for every whole number, and shuffles.** The clocks at the top at the step `n` are written as the numbers `d`
  from 1 to `n` that divide `n`. The step 0, at which every clock is at the top, is left out. The least common multiple
  of `1, …, n` is `(Finset.Icc 1 n).lcm id` in Mathlib, and for `n = 0` it is 1. A shuffle is a permutation of a finite
  type. Its cycles of length 1 are not in Mathlib's list of cycle lengths, and a permutation that moves nothing is the
  empty product of swaps. The statement on whole steps is about every function with the two properties and about both
  orders of the two numbers. The statement on fractions uses the range from 206.76826 to 206.76830 and nothing else
  about the measurement, and the number of the muon may be any whole number.
- **The saving at whole ticks, and the cost of a wire.** The earlier ticks are written as the numbers `m` that divide
  `n`; the term `m = n` is there and is zero, because `Λ 1 = 0`. The ticks that do not divide `n` save nothing by the
  rule and do not appear. `n / m` is the division of natural numbers, which is exact here. In the rescaled statement the
  sum runs over the quotients `d = n / m`. A product of different prime numbers is a squarefree number, and 1 is one of
  them, with saving 0. The statement that the saving is the logarithm of a whole number also covers `n = 0`, where the
  sum is empty and the whole number is 1. In the statement on one distance the distance itself does not appear, because
  it cancels in the ratio. No lower limit is asked of `r₂`: for `r₂ = 0` and `r₂ = 1` the ratio is 0, because Lean's
  logarithm of 0 is 0 like that of 1, so the hypothesis on the ratio already rules them out. In the statement on the
  integral `δ` may be any real number, also zero or a negative one, and the integral is Lean's interval integral. The
  statement on free whole numbers gives no bound for the numbers; in its proof `r` is 2 for all three particles. In the
  statement on the table of three copies the characteristic values are Mathlib's `eigenvalues` of a real symmetric
  matrix, and a permutation `σ` says in which order they are taken. Only the first of them is asked to be positive; that
  the other two are positive and that the order is the rising one follows from the other hypotheses. The numbers 206.7
  and 16.8 lie just below the measured ratios 206.77 and 16.82.
- **Which numbers can trade places.** A relabelling is a function `f` on all natural numbers of which only the values at
  1 to `N` are used, and it has to send these numbers to numbers from 1 to `N`. That it is one to one and reaches every
  number is not assumed: for a relabelling that keeps divisibility it follows, and the statement on savings does not
  need it. Keeping divisibility means that `a` divides `b` exactly if `f(a)` divides `f(b)`, with `a` and `b` in this
  order; about relabellings that keep only the set of aligned pairs the statements say nothing apart from the
  counterexample for the numbers 1 to 4. The number of multiples of `p` up to `N` is `N / p` in the division of natural
  numbers. Above the square root of `N` is written `N < p · p`, and up to the square root `a · a ≤ N`. In the statement
  on savings a pair `m`, `n = m · p^j` is sent to `f(m)`, `f(n) = f(m) · q^i` with a prime number `q` and `i ≥ 1`, and
  the saving that is compared is the raw one, `m · log p`. The shuffle in which two prime numbers trade places is
  defined on all natural numbers and moves only multiples of the two. Both prime numbers may also lie above `N`; then
  nothing from 1 to `N` moves. That the number of all shuffles that keep divisibility is a product of factorials is not
  formalised. The number of ones is the sum of the list of binary digits, and the number of binary digits is the length
  of this list, which is 0 for the number 0. `exchangeDigits i j n` is defined with the exclusive or of natural numbers,
  for any two places, also for `i = j`, where it changes nothing. The statement on exchanged digits gives, for every two
  places `i < j`, one aligned pair below `2^(j+1)` that the exchange sends to a pair in which neither number divides the
  other; it does not say how many pairs break. In the counterexample to the condition on the earlier tick the map is
  given by its four values, and the new pair may be aligned in either order; what it saves is the earlier of the two new
  ticks times the logarithm of its prime number.
- **Whole-number masses, and families that trade places.** The ranges 206.76826 to 206.76830 and 16.8151 to 16.8203 are
  all that is used of the measurement. In the first half the three whole numbers are proportional to the masses of
  electron, muon and tau; in the second half the masses are proportional to one over the three numbers. The tables are
  matrices over any field, indexed by a finite set, and a shuffle acts on rows and columns together. A characteristic
  value is spelled out as a `μ` with `M v = μ v` for some `v ≠ 0`. How often a value occurs is not stated as a count.
  That all values but one are equal is the first half of the statement: every list with sum zero is multiplied by `x`,
  and for `k` copies these lists have `k − 1` independent directions (this count is made by hand and is not in Lean);
  the value that is left is `x` or `y`. With one copy or none the statement holds trivially, and the two values `x` and
  `y` may coincide. For the masses the table is `Yᴴ Y` with `Y` complex; that the squares of the masses are its
  characteristic values is the usual convention and is not part of the statement. The swap of two copies is the
  transposition of two different indices. The last statement is about real symmetric 3 × 3 tables, and the three values
  may be any real numbers, also equal or negative ones. The table of squared masses is there the transposed table times
  the table, which for a real table is the `Yᴴ Y` of `SMAnchor.swappable_families_have_two_masses`, and its
  characteristic values are `x²`, `y²` and `z²`. That neither table has a further characteristic value is part of the
  statement. That the masses are then the three numbers without their signs is the square root of this and is not part
  of the statement.
- **A ball without a favourite.** The demand on the ties is written for every vector of length 1 that the table turns
  into a multiple of itself. So it also covers mixtures of states with the same mass, and for `g > 0` it excludes equal
  masses by itself, because some mixture of two of them would have no tie. Masses may be negative here, and the last
  statement is about their sizes. The measured masses do not occur in the statements. Everything is proved for an `a`
  and a `g` that are the same at every step.
- **How high the powers of an energy have to be.** The Lean statements are about polynomials in the fifteen numbers.
  That every polynomial in the entries of the two tables and their complex conjugates is one of these, if it treats the
  three families alike, is not formalised. The families are treated alike if nothing changes when the three left-handed
  pairs of quarks, the three right-handed quarks of the first kind or those of the second kind are turned into each
  other by a unitary table with determinant one. If a common phase does not matter either, the determinants do not
  occur. "Powers" means the number of entries of the tables that are multiplied in a term. That matter and antimatter
  are treated alike is the demand that `f` has the same value at the complex conjugate tables. An energy that tells them
  apart can contain the fifteenth number, which has twelve powers, and is not covered. Nor is an energy with exactly
  fifteen powers. It would need a determinant, because without one only even numbers of powers occur. That matter and
  antimatter differ is the demand that the determinant of `PQ − QP` is not zero. Then the three masses of each kind are
  different, and one of them may be zero. In a world in which they do not differ, for example without any mixing, fewer
  powers may be enough for both kinds of quark together. Nothing is said about this. Whether the energy of the neighbour
  is lower or the same is left open. In the statement with sixteenth powers the sizes of the entries of the mixing are
  fixed. A world and its mirror image, with matter and antimatter exchanged, have the same energy. Energies with
  logarithms, with roots, with endlessly many powers or with further fields are not covered.
- **How simple a function can be whose zeros are the masses.** The measured masses enter the Lean statements only
  through three lower bounds for their ratios: 206.7 for muon to electron, 3477 for tau to electron and 16.8 for tau to
  muon. The unit is free because the statements hold for all numbers with such ratios. The zeros may have any sign,
  because the sign of the mass of such a particle has no meaning by itself. For degree three the polynomial is given by
  its four coefficients, and the equation is demanded for every real number in place of the variable. The energy with
  twelfth powers is the sum of the squares of the three traces, each minus one of the numbers `c`. In the statement
  these numbers are the values of the traces at the wanted table, and there the energy is zero. If the numbers in the
  energy are fractions, they become whole numbers in another unit, and the bounds hold for those. Nothing is proved
  about how many digits the fractions themselves need. How many digits are known of the measured ratios is not part of
  the Lean statements. They are about 38 digits if only 0 and 1 are used, and the three numbers of the energy need at
  least 60. The search for polynomials that fit is not formalised.
- **In how many dimensions the charges of quarks and leptons cancel.** The Lean statements are about sums of powers.
  That these sums decide whether left-handed and right-handed matter can feel the forces differently in `2m` dimensions
  is textbook knowledge and not formalised. The same is true for the step from all fields of the three forces to the
  mixes `t, s, y`, which are the diagonal ones. A right-handed copy counts with a minus sign. The five kinds are written
  with antiquarks and positrons in place of quarks and electrons. In `4k` dimensions the antiparticle of a left-handed
  particle is right-handed, so a family of our world has the numbers `1, 1, 1, 1, 1`. In 2, 6, 10 and so on dimensions
  both have the same handedness, and there one may also think of `1, −1, −1, 1, −1`. The statement on whole families
  covers every choice of these signs. For the sizes of charge a right-handed particle is written as a left-handed one
  with the opposite charge, which is possible in `4k` dimensions. Gravity enters only in two places: in four dimensions
  through the sum `S₁`, and in the count of the sizes through the lower odd powers. In two dimensions gravity would also
  ask for as many left-handed as right-handed particles, and particles without any charge can take care of that.
  Conditions of the kind of Witten's, which do not show in such sums, are left out. In four dimensions whole families
  meet Witten's condition, because each family has four pairs of particles that feel the weak force. From six dimensions
  on such conditions could only add further demands.
- **The partner of a group.** `SMAnchor.lock_own_partner_iff` compares groups of whole-number lists, not the compact
  groups themselves. That a compact group has a dual group, that an isomorphism between the two gives a match of the
  charges that takes roots to coroots, and that charges and roots determine the group is textbook and not formalised.
  The theorem needs less than such an isomorphism, because only the groups generated by the roots and by the coroots are
  compared. That magnetic charges are additive maps on the electric ones is Dirac's condition, and that some theories
  allow the exchange is a conjecture of physics.
- **Three families at three points as tables of complex numbers.** The numbers `0`, `1`, `2` are the elements of
  `ZMod 3`; no space, brane or Higgs field occurs in Lean. `SMAnchor.HeaviestFamily` asks for two vectors of length one
  that the table and its conjugate transpose carry into each other with the same factor `m > 0`, and for the squares of
  the nine entries to add up to at most `(1 + e) m²`. That they add up to the squares of the three masses is textbook.
  That the mismatch is `1 − |V_tb|²` is read in, and so is that the three left-handed doublets are numbered alike in
  both tables and normalised alike. Masses and mixing are compared at one energy. The twelve are counted by hand: 27
  spreads in nine classes of three, and three corners.
- **Six dimensions as printed conditions.** `SMAnchor.HiddenBalance` writes out the conditions that the two papers print
  for `3 + 2`, and the second one for `SU(5)`, as one rule for two blocks of any size, with matter in pairs and in
  opposite single places; `4 + 1` is in neither paper. That these are the anomalies of six dimensions, and which fields
  can cancel them, is not formalised. Two conditions with gravity are left out: as many right-handed as left-handed
  particles, which partners without any force can always supply, and the mixed anomaly of gravity and the forces. The
  second can be cancelled by the same antisymmetric tensor fields (Borghini, Gouverneur and Tytgat 2002, section III A);
  Dobrescu and Poppitz (2001, p. 2) let it cancel within a family instead, which gives `L` and `e^c` opposite
  handedness. The theorems compare the cuts of five places into at most two blocks.
- **Twisted colour as algebra.** `SMAnchor.twisted_copies_dvd` is a statement about a division algebra that acts on a
  vector space, and `SMAnchor.twisted_descent_iff` one about a matrix equation. That `SU(3)` has the forms described,
  that they cannot be told apart from it over the real numbers, that `N` copies of a space of `k` quarks have components
  in `E` exactly when the equation has a solution, up to the sign of `k`, and that the symmetry `σ` moves every link by
  the same change of basis are textbook facts about cyclic algebras and descent; they are not formalised, and no example
  of `E`, `L` and `a` is given in Lean.
- **Light rays as algebra.** The theorems on whole-number light rays speak of matrices, of linear maps and of rational
  solutions of `a x² + b y² + c z² = d t²`. That the product of the four directions of spacetime squares to `−a b c d`
  and tells left-handed from right-handed spinors, that `S₁` and `S₂` generate the rotations, and that on left-handed
  spinors the boosts are rotations times multiples of `r` are textbook facts about Clifford algebras. That the charges
  of a particle give the matrix `J` is a textbook fact about representations over number fields. None of this is
  formalised.
- **The fibres as a list.** `SMAnchor.fibre_twin` is a statement about the list `SMAnchor.fibreHiggsings`. That the
  list is the network of toric Higgsings is taken from the source; that it is also the relation "`F_i` is `F_j` with one
  vertex cut off, up to `GL(2, ℤ)`" was checked by computer (not in Lean). The fibres, their gauge groups and the
  Higgsings themselves are not formalised.
- **Models with `SU(3)_L` as counts.** `SMAnchor.families_eq_colours` takes the anomaly and the asymptotic freedom
  conditions as stated; the models are not built.
- **The trace anomaly as counts.** `SMAnchor.trace_anomaly_ray` takes the three linear forms from the source; the
  one-loop computation, the dimension-zero fields and their gauge symmetry are not formalised. Fermions are counted as
  Weyl fermions, so a Majorana `ν^c` counts once.
- **Discrete anomalies as counts.** `SMAnchor.triality_families`, `SMAnchor.z16_families` and `SMAnchor.wang_families`
  take the conditions modulo 9, 16 and 24 from the sources and write the counts out; the bordism computations behind
  them are not formalised.
- **The D3 count as a formula.** `SMAnchor.fibre_three_families` takes `n_{D3}` from the source. The `N`-family form in
  `SMAnchor.fibre_d3_families` and `SMAnchor.fibre_forced_families` is our generalisation; the elliptic fibration, the
  flux and its quantisation are not formalised.
- **Strong transitivity as reachability.** `SMAnchor.antisymm_reach_iff` and `SMAnchor.tensor_reach_iff` state only
  the condition `g · v = V`, for all complex matrices acting as written; faithfulness, irreducibility, the grading and
  Lie superalgebras themselves are not formalised.
- **One half-spinor as a polynomial identity.** `SMAnchor.half_spinor_one_family` is stated for polynomials with
  integer coefficients. The characters of half-spinors, the choice of a one-parameter subgroup that avoids the kernels
  of the weights, and the clearing of signs and powers of the variable are not formalised, nor is the further step
  that the weights are then those of `5 + 5̄`.
- **Even Hermitian forms as matrices.** `SMAnchor.eisenstein_even_not_unimodular` is stated for a Hermitian complex
  matrix whose entries have the form `a + bω` with `a, b ∈ ℤ`, with evenness asked of `x* H x` for every vector of
  that form, rather than for a lattice over the ring of integers of `ℚ(√−3)`. It concludes `|det H| ≠ 1`; that a
  unimodular Hermitian matrix over `ℤ[ω]` has determinant `±1` is not formalised.
- **The quaternion algebra through its norm form.** `SMAnchor.quat_two_three_anisotropic` is stated for integers.
  Clearing denominators to reach rational numbers, the step from a norm form with no nonzero zero to a division
  algebra, and the rule for rescaling Hasse invariants are not formalised.
- **Anomalies as explicit sums.** `SMAnchor.sm_complete_families` takes each anomaly as a rational sum over the five
  kinds of field, with the Standard Model's hypercharges and the sizes of the colour and weak representations written
  in. That these sums are the anomalies is textbook and not formalised.
- **Charges as five whole numbers.** `SMAnchor.short_charges` takes a charge as five integers and measures it by the sum
  of the ten squared differences, which it shows equal to `5 ∑ xᵢ² − (∑ xᵢ)²`. That this is five times the squared
  length of the class modulo `(1, 1, 1, 1, 1)` in the trace form, that a root has squared length `2`, and the list of
  thirty classes read off from "every entry is `c` or `c + 1`" are not formalised. `SMAnchor.short_charges_balanced`
  takes the fifteen net numbers as integers and the cubic anomaly along `y` as the explicit sum over the fifteen pairs,
  for integers `y₁, …, y₅` with sum zero; it writes the solutions as `mᵢ = −N` and `nᵢⱼ = N`, and states the anomaly
  with gravity for these. `SMAnchor.short_charges_two_halves` puts the condition that each of the fifteen numbers is `1`
  or `−1` on the left of its equivalence. `SMAnchor.balanced_four` takes one charge of each opposite pair among the sums
  `eᵢ + eⱼ`: `e₁ + e₂`, `e₁ + e₃` and `e₁ + e₄`. That these sums are the anomalies, and that their vanishing along every
  whole-number direction is the vanishing of the cubic anomaly of the group of diagonal matrices, is textbook and not
  formalised.
- **The force grid.** `SMAnchor.force_grid_cell` takes a real vector with sum zero and compares sums of squares over the
  places; the grid points are the whole-number vectors with sum zero, and the words polar body and Voronoi cell are read
  into it. `SMAnchor.force_grid_cell_corners` uses Mathlib's extreme points. `SMAnchor.forces_left_at_corner` describes
  the complex matrices that commute with the corner by their zero entries; that the unitary ones of determinant one
  among them form `S(U(k) × U(n − k))` is read off. It counts the ordered pairs of places that such a matrix may join, a
  place with itself included, and the number of force carriers is one less. `SMAnchor.farthest_from_force_grid` is
  stated for one vector at a time: some grid point lies within the distance, and a condition for having no grid point
  nearer. `SMAnchor.chessboard_balances_iff` tests the cubes along whole-number directions and names only the even half;
  the odd half has the opposite charges, since the charges of a set and of its complement add up to zero. That this sum
  of cubes is the anomaly, and that weights with multiplicity determine a representation, is textbook and not
  formalised.
- **Mirrors as choices of variables to reverse.** In `SMAnchor.higgs_home` and the statements around it a mirror is a
  function from the variables to `Bool`, `true` for a reversed variable, and an entry `(i, j)` stands for the
  off-diagonal direction of the matrix algebra with that entry. `SMAnchor.KeptForce` and `SMAnchor.KeptScalar` are the
  two conditions on a pair of such functions. That the kept entries are the fields that survive at low energy on a
  hidden interval is physics from the sources and is not formalised, and neither are the interval, its two ends or the
  fields on it. `SMAnchor.mirrorMat` is the diagonal matrix of signs over the complex numbers.
  `SMAnchor.mirrors_keep_iff` and `SMAnchor.mirrors_flip_iff` are stated for all complex matrices, with no condition
  that they be Hermitian or traceless, so the kept matrices include the diagonal ones and among them the multiples of
  the identity. `SMAnchor.higgs_home_charges` compares multisets of charges, each a list of the two labels of colour,
  the label of the weak force and six times the hypercharge (`SMAnchor.sixWeights`). That these are the charges of the
  fields is not formalised, and the sixth variable carries none, as in Lim and Maru's model.
  `SMAnchor.higgs_home_unique` takes the colour block and the weak block as finite sets in an arbitrary type of
  variables. It asks that no kept scalar start at a colour; as the condition is symmetric in the two variables, none
  ends at one either. `SMAnchor.higgs_home_six` adds that the variables are finitely many, with three colours and a
  weak pair. Only mirrors of this diagonal kind are covered. In the statements on the tilt, `SMAnchor.tiltTurn c s` is
  the matrix that turns the plane of the fifth and sixth variables with cosine `c` and sine `s`, for any two complex
  numbers. That it is the exponential of a tilt along the neutral member of the doublet, and that a tilt is equivalent
  to this turn of the second mirror, are not formalised. `SMAnchor.tilt_keeps_iff` and `SMAnchor.tilt_keeps_charge`
  are about diagonal matrices only. `SMAnchor.tilt_keeps_fields` is about all matrices: it asks that the first mirror
  keep the matrix and that the matrix commute with the turned second mirror, it does not ask that the matrix be
  Hermitian or traceless, and it uses nothing about `c` and `s` beyond `s ≠ 0`. That what commutes with the two
  mirrors so obtained is the symmetry that a tilt leaves is the sources' rule and is not formalised.
  `SMAnchor.tilt_alone_keeps_directions` gives a matrix `U` with `U Uᴴ = 1` and states that every `U diag(d) Uᴴ`
  commutes with the tilt; it does not count dimensions.
- **Grids as families of vectors.** In `SMAnchor.hill_base_height` and the statements around it the old steps are a
  finite family `u` of vectors of a finite-dimensional real inner product space, the family with the new step is
  `Sum.elim u (fun _ : Fin 1 => w)`, and the cell is `GramVolume.vol`. No lattice is formed: that the cell is the
  covolume of the lattice that the steps generate, and so does not depend on the choice of steps, is not stated. The
  family `u` need not be independent, except in `SMAnchor.hill_top_iff`. The shadow is the orthogonal projection onto
  the span of `u`, and "at right angles to the old steps" is membership of the orthogonal complement of that span. In
  `SMAnchor.hill_cos` the lean is the parameter `θ` of the step `m sin θ · e + m cos θ · f`, for unit vectors `e` in the
  span and `f` at right angles to it, and `m` may be negative, whence the absolute value. `SMAnchor.hill_free_lean` and
  `SMAnchor.hill_first_touch` are about a subspace `K` and single vectors: `p` and `x` in `K` and `q` at right angles to
  it, with `‖p‖² + ‖q‖² = m²`, `4‖p‖² ≤ m²`, and `x` zero or with `m² ≤ ‖x‖²`. That `x` runs over a grid whose shortest
  nonzero vectors have length `m` is the reading and is not formalised, and neither is the angle of 30 degrees, which
  stands for `‖p‖ ≤ |m|/2`. `SMAnchor.hill_summit` is about a family indexed by `Fin n` in a finite-dimensional space,
  and `SMAnchor.hill_summit_cube` asks that `m ≥ 0`. That only steps at right angles to one another reach `mⁿ` is not
  formalised for `n` steps at once; it follows from `SMAnchor.hill_top_iff`, one step at a time. `SMAnchor.hexStep a b`
  is the 3 × 3 table with `2` on the diagonal and `−1`, `a`, `b` off it. `SMAnchor.hill_standard_model` is about its
  determinant for all real `a` and `b`, including those for which no three vectors have that table, and
  `SMAnchor.hill_standard_model_cell` is about three vectors that have it. That the tables at `(0, 0)` and `(−1, 0)` are
  those of the root lattices `A₂ ⊕ A₁` and `A₃`, and that these belong to the colour and weak forces and to `SU(4)`, is
  textbook and not formalised.
- **The fourth step through its overlaps.** `SMAnchor.hill_fourth_step` and the statements around it are about three
  vectors `u` whose table of overlaps is `SMAnchor.hexStep 0 0` and a fourth vector `w` with `‖w‖² = 2` and overlaps
  `a`, `b`, `c` with them, in a real inner product space, finite-dimensional where the cell appears.
  `SMAnchor.hill_fourth_step_top` and `SMAnchor.hill_fourth_step_floor` are about the value `12 − 4(a² + ab + b²) − 3c²`
  for real numbers `a`, `b`, `c`, including those for which no four vectors have these overlaps. In
  `SMAnchor.hill_fourth_step_free` and `SMAnchor.hill_fourth_step_landing`, that there is no shorter vector is the
  statement that every combination `k₁u₀ + k₂u₁ + k₃u₂ + k₄w` with whole numbers `kᵢ` not all zero has squared length at
  least `2`. No lattice is formed, and a combination that is the zero vector although its coefficients are not all zero
  counts as a shorter vector. Only the fourth step varies: the first three keep the table `hexStep 0 0`, so the
  statements do not compare the corner with grids in which those steps change as well. `SMAnchor.fiveSteps` and
  `SMAnchor.fiveStanding` are lists of whole numbers, and `SMAnchor.hill_fourth_step_hypercharge` states sums of their
  products; that these are overlaps of vectors of `ℝ⁵`, and that one sixth of `fiveStanding` is the part of the fourth
  step at right angles to the other three, is the reading of those sums and is not stated with a projection. Only the
  corner `(0, −1, −1)` is written in coordinates. `SMAnchor.hill_fourth_step_six` clears the denominator: it asks when
  `k` times `fiveStanding` is six times a whole-number combination of the four steps. That the table at the corner is
  that of the root lattice `A₄`, that this is the root lattice of `SU(5)`, and that the direction `(2, 2, 2, −3, −3)` is
  the hypercharge of `SU(3) × SU(2) × U(1)` inside `SU(5)` is textbook and not formalised; the Lean statement compares
  the list with the charges of `SMAnchor.fiveWeights` only.
- **The grid through lists of whole numbers.** `SMAnchor.fiveRuler`, `SMAnchor.stForm` and the statements around them
  are about lists of whole numbers and sums of their products; no lattice, no quadratic form over the real numbers and
  no hyperbolic space is formed. A ruler in `SMAnchor.spacetime_ruler_forced` is any function of two lists of five whole
  numbers that is the same in either order, additive in the second list and unchanged by the three exchanges of
  coordinates; the statement gives its values on the four steps and does not say that these fix it on the grid, which is
  by hand. `SMAnchor.spacetime_ruler_gap_free` states that there are no gaps as: every list of four whole numbers is the
  list of overlaps of some whole-number combination of the steps with the four steps. That this happens exactly when
  `5 + 6f` is `1` or `−1` follows from `SMAnchor.split_gap_free_five` and `SMAnchor.split_gap_free_iff`; that `5 + 6f`
  is the determinant of the table of `SMAnchor.spacetime_ruler_mirrors` is by hand and not formalised.
  `SMAnchor.spacetime_frame` and `SMAnchor.spacetime_frame_ruler` give the frame and the ruler in it; that the grid is
  therefore the lattice `I₃,₁` is the reading of these two statements. `SMAnchor.spacetime_mirror` avoids division: it
  asks that for every whole-number list `x` there are four whole numbers `y` with `(v·v) y = (v·v) x − 2(x·v) v`, and it
  assumes a whole-number list that has overlap `1` with `v`. `SMAnchor.spacetime_corners` describes the lists at right
  angles to three of the steps by equations between their entries, which say that the list is a whole multiple of the
  corner; that these are the corners of the region that the four mirrors cut out in hyperbolic space, one of them at
  infinity, is not stated. `SMAnchor.spacetime_corner_mirrors` names the lists of value `2` at right angles to the
  corner; that they are the roots of `A₂` and `A₁`, that these are the root systems of the colour and weak forces, and
  that the mirrors through the corner form a group of twelve elements is textbook and not formalised.
  `SMAnchor.spacetime_cell` and `SMAnchor.spacetime_cell_symmetry` are finite checks on fourteen lists and the corner;
  that the six lists of value `1` are the faces of a double pyramid whose base corners, tips and edge middles are the
  other lists is the hyperbolic picture, by hand. In `SMAnchor.spacetime_cell_family` the charges of a list are its
  overlaps with the three steps through the corner and with the corner, and they are compared, as a collection with
  repeats, with the weights of `SMAnchor.smFamily`; which kinds are reversed is chosen to match.
  `SMAnchor.spacetime_cell_balanced` and `SMAnchor.spacetime_cell_two_orientations` state the balance as the vanishing
  of the sums of all products of three entries of the lists, with one whole number of copies for each of the five kinds,
  a negative number standing for reversed lists; that this is the cubic balance of the four charges, and so the
  condition of `SMAnchor.sm_complete_families`, is by hand.
- **The splits through lists on two blocks.** In `SMAnchor.splitRuler` and `SMAnchor.SplitGapFree` a list on `m + n`
  places is given by its two blocks, a function on `Fin m` and a function on `Fin n`, and the grid is the condition that
  the two sums add up to `0`; no lattice, no torus and no group is formed. `SMAnchor.SplitGapFree` states that there are
  no gaps as: for every list `(c, d)` of whole numbers there is a list of the grid whose overlap with each list `(a',
  b')` of the grid is `∑ cᵢa'ᵢ + ∑ dⱼb'ⱼ`. That this is the same as the determinant of the table of the ruler on a basis
  of the grid being `1` or `−1`, and that this determinant is `m + n + fmn`, is by hand and not formalised.
  `SMAnchor.split_gap_free_five` shows that for the split `3 + 2` this condition and that of
  `SMAnchor.spacetime_ruler_gap_free` hold for the same `f`; it does so through the common answer `f = −1` and not by
  comparing the two definitions. `SMAnchor.split_ruler_inside` is stated for any second list whose first block adds up
  to `0`; steps are not defined, and that a step inside a block is such a list is immediate. `SMAnchor.split_ruler_five`
  cuts a list of five whole numbers into its first three entries and its last two by the maps `SMAnchor.fiveFirst` and
  `SMAnchor.fiveLast`. `SMAnchor.split_gap_free_arith` is a statement about whole numbers only, and
  `SMAnchor.split_gap_free_one` is the case `m = 1`, `f = −1` of `SMAnchor.split_gap_free_iff`, in which `m + n + fmn =
  1`; `SMAnchor.split_ruler_symm` says that the overlap does not depend on the order of the two lists. That a ruler
  which treats the places of each block alike and gives the steps inside the blocks the value `2` is one of the family
  on the grid, the variant with steps of value `−2`, the splits into three blocks and the reading through the dual group
  are by hand and not formalised.
- **The spacing through cleared lengths and whole-number directions.** A direction of time is a list `t` of four whole
  numbers with `stForm t t < 0`; real directions of time, and the hyperbolic space of all directions, are not formed.
  `SMAnchor.stLength t p` is `(p·p)(−t·t) + 2(t·p)²`, the squared length multiplied by `−t·t`, so
  `SMAnchor.spacetime_corner_spacing` says `8 ≤ stLength` where the spacing `4/3` is meant, `SMAnchor.StWidest t` says
  `4(−t·t) ≤ 3 stLength t p` for every nonzero whole-number list `p`, and `SMAnchor.spacetime_spacing_bound` gives a
  nonzero list with `3 stLength t p ≤ 4(−t·t)`. The spacing itself, a smallest value, is not defined, and that the
  squared length is positive is not stated. `SMAnchor.stMirror v` is the map `x ↦ x − (x·v)v`, which is the mirror in
  `v` when `v` has value `2`, and `SMAnchor.stMirrors` applies a finite list of such maps in turn.
  `SMAnchor.spacetime_spacing_unique` concludes with the absolute values of the entries, `c, c, c, 3c`: the mirrors that
  change the sign of one entry, in lists of value `1` and `−1`, are not applied, and that `(c, c, c, 3c)` has the
  spacing of the corner is by scaling, by hand. The map `SMAnchor.stMirror v` takes whole-number lists to whole-number
  lists by its formula; the group that the mirrors generate is not formed. `SMAnchor.spacetime_corner_shortest` checks
  the eighteen lists as the lists `SMAnchor.cellFaces` and `SMAnchor.cellBase` and their negatives; the reading of these
  lists as charges is that of `SMAnchor.spacetime_cell_family`, by hand. `SMAnchor.StLightWidest t` says
  `2(−t·t) ≤ stLength t p` for every nonzero whole-number list `p` of value `0`. `SMAnchor.spacetime_light_unique`
  concludes that the first three entries are `0` and the fourth is not; that such a list is a multiple of `(0, 0, 0, 1)`
  and has the property of `SMAnchor.StLightWidest` is by scaling, by hand.
- **The force strengths as straight lines in fractions.** The inverse strengths `a₁`, `a₂`, `a₃`, the amounts of running
  `s` and `t`, and the numbers `d₁`, `d₂`, `d₃` and `k` are rational numbers; energies, logarithms and masses are not
  formed. The running `s` is that with the known particles alone, up to the mass of the further particle, and `t ≥ 0` is
  the running above it. The conclusion is that colour differs from the weak force wherever hypercharge and the weak
  force agree. `SMAnchor.strength_gap_measured` takes the central measured values as exact fractions; the inequality
  holds with a wide margin, `21.1` against `15.5`, so the errors of the measurements do not matter (by hand).
- **The tick, the family and the corners as tables of whole numbers.** `SMAnchor.stTick`, `SMAnchor.stCornerMirrors`,
  `SMAnchor.stCharge`, `SMAnchor.stFamilyLists` and `SMAnchor.stFive` are tables; fields, mass terms and the electric
  charge of a field are not formed. `SMAnchor.spacetime_tick_pairs` counts the pairs of different lists among the
  fifteen, each pair once, whose sum is the tick or its reverse; that these are the pairs of a mass term is by hand. In
  `SMAnchor.spacetime_tick_corner` and `SMAnchor.spacetime_middle_corner` the lists are any four whole numbers at right
  angles to the corner, so the tables of lists are complete. `SMAnchor.spacetime_corner_cubic` is about one mirror, in
  any list of value `2` at right angles to the corner. That a product of such mirrors keeps the cubic, and that three
  mirrors in lists at right angles to one another reverse every list at right angles to the corner, are by hand.
- **A direction of time in the splits** is a list of the grid with `SMAnchor.splitRuler f a b a b < 0`, and a direction
  of space one with a positive value; `SMAnchor.split_gap_free_time` and `SMAnchor.split_gap_free_spacetime` take the
  existence of such lists, and of one of odd value, as hypotheses. The number of directions of each kind is not formed.
- **An axion's couplings as three whole numbers.** No axion field, no gauge field, no magnetic charge and no Higgs field
  is formed. `SMAnchor.axion_rule_iff` is a statement about divisibility; that the couplings of an axion obey the rule
  is taken from the paper. `SMAnchor.BlockGapFree` is the condition of `SMAnchor.SplitGapFree` for the ruler with three
  factors. The grid after the weak force breaks is the grid of `3 + 1` places in `SMAnchor.axion_gap_free_below`, and
  the lists of charge `0` in `SMAnchor.BlockGapFreeAt`; that these are the magnetic charges that stay free is textbook.
  The charges of a Higgs field are a list of whole numbers for which some list of the grid has charge `1`; all other
  charges that are not `0` on the whole grid are multiples of such ones and have the same lists of charge `0` (by hand).
  `SMAnchor.axionLight` is a fraction with `K₃/2` below the line; for `K₃ = 0` Lean gives it the value `0`, and the
  statements about it ask for `K₃ ≠ 0` or have `K₃ = ±1`. `SMAnchor.axion_higgs_list` is stated for the list with the
  entries `1, 1, 1` and `−2, −1`. In `SMAnchor.axion_phase_fields` the phases of the five kinds of fields and of the
  Higgs field are rational numbers and the sums over one family are written out; that these sums are the changes of the
  couplings is taken from the papers. `SMAnchor.axion_same_below_iff` compares the overlaps of all pairs of lists on
  `3 + 1` places. In `SMAnchor.BlockGapFreeSeen` the lists that the ruler does not see are those whose overlap with
  every list of the grid is `0`; no string of an axion and no field on it is formed.
- **Shears through their whole-number data.** `SMAnchor.eisSU` is defined over any commutative ring `F` with an
  involution and an element `ω` with `ω² + ω + 1 = 0` and `ω̄ = ω²`, as the invertible `5 × 5` matrices `A + Bω` with
  whole-number `A` and `B` that preserve the form and have determinant one. Over `ℂ` these are the matrices of
  determinant one with entries in `ℤ[ω]` that preserve the form; that step is not formalised. A shear is given by eight
  whole numbers (`SMAnchor.ShearData`): the parts of the three coordinates of `x` and of `z` along `1` and `ω`, with
  `z + z̄ = h(x, x)` written out. `SMAnchor.shear_mem_of_signs` asks only that `N` be normalised by `Γ`, inside all
  invertible matrices over `F`. `SMAnchor.mem_or_flip_of_shears`, `SMAnchor.hom_eq_of_shears` and
  `SMAnchor.hom_image_two` also ask that `a + bω = 0` for whole numbers `a` and `b` only when `a = b = 0`, which holds
  in `ℂ`, and `SMAnchor.hom_image_two` states its bound as `f(g) = 1` or `f(g) = f(δ)` for every `g`.
  `SMAnchor.hom_image_two_of_facts` states its two facts about `H` with products, `pp(pp) = 1 → pp = 1` and
  `aaa = 1 → bbb = 1 → pa = a⁻¹p → pb = bp → a = 1 ∨ b = 1`, and `SMAnchor.hom_perm_three_image_two` and
  `SMAnchor.hom_perm_three_sq` take the permutations of `Fin 3` and ask the same independence, as do
  `SMAnchor.hom_comm_image_two` and `SMAnchor.hom_comm_sq`, which writes its square as `f(g) f(g) = 1`.

## How it was done

- **Rotation orders.** A divisor `d` of `n` has `φ(d) ∣ φ(n)` (Mathlib's `Nat.totient_dvd_of_dvd`). So a prime
  factor `p` has `p − 1 ≤ 2`, and `n = 2^a·3^b`; `φ(8) = 4`, `φ(9) = 6` and `φ(12) = 4` leave `a ≤ 2`, `b ≤ 1`,
  `(a, b) ≠ (2, 1)`.
- **Quadratic fields.** The minimal polynomial of a primitive `n`-th root of unity over `ℚ` is the cyclotomic
  polynomial (Mathlib's `Polynomial.cyclotomic_eq_minpoly_rat`), of degree `φ(n)`, at most the degree of the field.
  For `ω³ = 1 ≠ ω`, `(2ω + 1)² = −3`; conversely `ζ = (1 + √−3)/2` has `ζ² − ζ + 1 = 0`, and the powers `ζ^l`,
  `l = 1, …, 5`, are not `1`, each by an explicit combination with that relation.
- **The lock.** `s³A = 1` gives `A = s⁻³`, and `det A = 1` gives `s⁻⁶ = 1` (Mathlib's `Matrix.det_smul`).
- **Charges and monopoles.** With `j₂ − m₂ = 2a`, `t = 3b` and `y − 3j₂ + 2t = kd` one has
  `3m₂ + y = k(d + l(m₂ + a − b))`, and the multiplet `y = c`, `j₂ = t = 0` has the charge `c/6`. The multiplet `y = k`,
  `j₂ = t = 0` forces `l ∣ n` for a monopole of `n` units, and `τ = n` serves whenever `l ∣ n`.
- **Anomalies.** With `Y_L = −3Y_Q`, `Y_d = −2Y_Q − Y_u` and `Y_e = 6Y_Q` from the linear equations, the cubic is
  `−18·Y_Q(Y_u + 4Y_Q)(Y_u − 2Y_Q)`; the rest is `ring`. Without the gravitational equation the cubic is
  `Y_e³ = (9/2)Y_Q s² + 54Y_Q³`, `s = Y_u − Y_d`, which N. Lohitsiri and D. Tong map to the Fermat cubic; Mathlib's
  `fermatLastTheoremFor_iff_rat` carries Fermat's last theorem for cubes from `ℕ` to `ℚ`. With `ν^c`, after the
  linear equations the cubic is `−18·Y_Q(Y_u − 2Y_Q + Y_e)(Y_u + 4Y_Q − Y_e)`, and each factor gives one plane.
- **The smallest charges.** The lock and `|6Y| ≤ 6` leave the values `1, −5` on the `(3,2)`, `−4, 2` on the `(3̄,1)`,
  `−3, 3` on the `(1,2)` and `−6, 0, 6` on the `(1,1)`, and on these the cube is linear in `x = 6Y`: it is `21x − 20`,
  `12x − 16`, `9x` and `36x`. With the linear equations the equation for the cubes becomes `216(∑x − N) = 0`, the sum
  taken over the `N` multiplets `(3,2)`. None of these has more than `1`, so each has `1`. The bounds `−3` and `6` give
  the `(1,2)` and the `(1,1)` in the same way, and the numbers of values `−4` and `2` follow from their sum.
- **What is left open.** The anomalies are sums over the multiplets and the lock is checked multiplet by multiplet, so
  both pass to contents side by side and, by induction, to `N` copies. In the mass terms the colour matrices cancel,
  `Bᵀ(B†)ᵀ = 1`; the product `v₀w₁ − v₁w₀` of two weak doublets is multiplied by `det A`, which the factor `det B` in
  the action on `u^c` undoes, and for the charged leptons the factor `det A` in the action on `e^c` undoes the
  determinant of the conjugate matrix. For the value `(0, v)` each product is `v`, or its conjugate, times one entry of
  the doublet, so the tables divided by it, with a sign, give any masses. In the energy the trace and the traceless part
  of each block are turned separately, and the sum of the squared sizes of a matrix `M` is the trace of `MM†`. A demand
  that passes to sums allows `N + N`, and one that passes to `n + 1` allows every number from `N` on, so `2N` as well; a
  demand that passes from `n + 1` to `n` allows `N − 1`. In a balance the difference of two solutions would be a
  multiple of `x` that is zero.
- **Families from colours.** The anomaly gives `N_g = N_c(n_a − n_t)`, so `n_a > n_t`; `n_a ≥ n_t + 2` would give
  `N_g ≥ 2N_c` and `2n N_g ≥ 12 N_c`, against asymptotic freedom; so `n_a = n_t + 1` and `N_c = N_g = 2n_t + 1`.
- **The trace anomaly.** The three forms have rank 3, with kernel spanned by `(n₀, nh, n₁, n₀') = (0, 4, 1, 3)`; each
  of `n₀`, `nh − 4n₁` and `n₀' − 3n₁` is an explicit combination of them (`linear_combination`). With `n₁ = n² + 3` and
  `nh = 4N(n + 1)`, the condition `nh = 4n₁` reads `N(n + 1) = n² + 3 = (n + 1)(n − 1) + 4`; for `n ≥ 4` this puts
  `N` strictly between `n − 1` and `n`, and the cases `n ≤ 3` are checked. Without `ν^c`, `N(4n + 3) = 4n² + 12` does
  the same for `n ≥ 5`. The relation `E − a/4 + 9c/8 = (15/8) n₀` is `ring`. For one colour, `Y_L = −Y_Q` and
  `Y_ν = −(Y_u + Y_d + Y_e)` reduce the cubic to `Y_u³ + Y_d³ + Y_e³ − (Y_u + Y_d + Y_e)³ =
  −3(Y_u + Y_d)(Y_d + Y_e)(Y_e + Y_u)`, and each factor gives one pairing. For the weight, the witness
  `(48(2 − w), 80 + 20w, 32 − w, 90)` solves the three conditions for every `w`. The singlet and vector counts are
  bounded as for the colours and then checked case by case. For the spinor families, `8s² < 2^s` for `s ≥ 10`
  (induction from `s = 10`) bounds the sum of the block sizes by 9, and the remaining cases are checked one by one.
- **Spinor-family anomalies.** Writing `[|t| even] = (1 + (−1)^{|t|})/2` splits the even sum into the sum over all
  subsets and the alternating one. By induction over `U` (adding one element `x`, `σ_{t ∪ {x}} = h x + σ_t`), the sums
  of `σ_t^j` over all subsets are `2^n`, `2^{n−1} p₁`, `2^{n−2}(p₁² + p₂)` and `2^{n−3}(p₁³ + 3p₁p₂)` for `j = 0, …, 3`,
  with `n = |U|`, `p₁ = ∑ h` and `p₂ = ∑ h²`, so for `j = 1` and `3` they vanish when `∑ h = 0`; the alternating sums of
  `σ_t^j` vanish when `|U| > j` and equal `(−1)^j j! ∏ h` when `|U| = j`. For `|U| = 3` and `h_a + h_b + h_c = 0`,
  `h_a³ + h_b³ + h_c³ = 3 h_a h_b h_c`. Self-conjugacy for even `|U|` is the bijection `t ↦ U \ t`, and the count for
  odd `s` is `C(s, s − 1) = s`. For two or more blocks of sizes `nᵢ` with sum `s`, `∑ nᵢ² ≤ s²` and `4s² ≤ 2^s` for
  `s ≥ 8` bound `s` by 7 once `N ≥ 2`, and the lists of positive sizes with sum at most 7 are checked one by one
  (`interval_cases`, with `decide` for the order and the lock). For the count alone, `s ≤ ∑ nᵢ²` rules out `N = 0` and
  `8s² < 2^s` for `s ≥ 10` bounds `s` by 9; the sizes, in non-decreasing order, are bounded one by one from the sum, and
  the lists are again checked one by one.
- **Left minus right as a determinant.** For `det g = 1`, `det(1 ± g⁻¹) = det(g ± 1)`, and
  `det(g − 1) = (−1)ⁿ det(1 − g)`, which gives `T(g) − T(g⁻¹)`; a square matrix `1 − g` has determinant `0` exactly when
  it kills a nonzero vector. For the circle, `det(1 − g(s, A)) = det(1 − s^a A) · ∏ⱼ (1 − s^{bⱼ})`. If some `bⱼ` is `0`,
  this vanishes. If none is, take for `s` a root of unity of large order `M` and for `A` the diagonal matrix with the
  entry `s^{k − pk}` once and `s^k` otherwise, `k = |a| + 1`: every eigenvalue of `g(s, A)` is then a power of `s` whose
  exponent is not `0` and is smaller than `M` in absolute value, so none is `1`.
- **Matter on sets of places.** Every list `c` is a threefold sum of neighbours, `c(k) = ∑_i (3 choose i) c₀(k + i)`,
  and a sum over the sets of a finite set of places is built up one place at a time. So for `n ≤ 3` the sums of
  `c(j + |S|) (j a + ∑_{i ∈ S} b_i)ⁿ` are combinations of the power sums of the `b_i`, with repeated sums of neighbours
  of `c₀` in front, and the mirror condition compares them. For `p = 3` it gives `F (∑ b_i² − 9a²) = 0` and
  `F (∑ b_i³ + 3a ∑ b_i²) = 0`. So for `F ≠ 0` the `b_i` have the second and third power sums of the single number
  `t = −3a`, and `∑ b_i² (t² − t b_i) = 0` has no negative term, which leaves one entry `t`. For `p = 4` it gives
  `4a F = 0` and `F (∑ b_i² − 8a²) = 0`, and for `p ≥ 5` the numbers of sets alone give `F = 0`. Conversely, for `p = 3`
  and one entry `−3a` both sides are sums of at most four terms, compared case by case. For the Higgs condition and
  `q ≥ 3` take two places `j, k` other than `h`: the lists `(0; e_j − e_k)` and `(1; −p e_j)` leave only `a = 0`,
  `b = 0`.
- **Pieces with a slope.** At a piece `i` with `nᵢ ≥ 3` the cubic and the mixed condition say that the numbers `m(i, j)`
  weight the pairs `(nⱼ, dⱼ)` to zero. No two of these pairs are proportional, so if one weight is not zero, at least
  three are. Only the slopes `0` and `1` have pieces of rank one, so three different slopes need ranks that add up to at
  least four. With `nᵢ ≥ 3` this makes seven, and at seven the ranks are `3, 1, 1, 2` and the degrees follow. What is
  left is linear in the numbers of copies. For arrows of one hand that all run upwards every term of the sum of the
  charges is positive.
- **Pieces that balance in full.** Ranks one and two allow only the slopes `0`, `1/2` and `1`, and an arrow needs four
  different pieces, so some piece has rank at least three and `SMAnchor.smallest_pieces` applies.
- **Pieces that close up.** Going round can start at any piece, and if four shears compose to the identity, the first
  three compose to the inverse of the fourth. Comparing traces gives `x² + y² + z² + x y z = 0` for the pairings `x`,
  `y`, `z` of the first three charges, and the same for any three neighbours. Modulo three this makes each pairing a
  multiple of three; for three kinds of brane this equation and this step are in Feng, Hanany, He and Iqbal (2002, eq.
  (4.4) and section 6.2). If a number `g > 3` divided all of them and they did not all vanish, dividing it out would
  leave `a² + b² + c² = g a b c` in positive whole numbers. For `g ≥ 4` there is no such solution: `g a b − c` in place
  of the largest number `c` would give a smaller one, and so on. Fewer than four pieces are filled up with the charge
  `(0, 0)`, whose shear moves nothing; then every pairing vanishes. The examples are checked by the kernel, and for `u`
  copies the traces are `2 − u²(u − 3)²` and `2 + 4u²(u − 2)`.
- **One kind of light.** With `A(x) = ∑ nⱼ pⱼ xⱼ` and `B(x) = ∑ nⱼ qⱼ xⱼ` the sum at the piece `k` is
  `pₖ B(x) − qₖ A(x)`. If there is an arrow, all these sums vanish only for `A(x) = B(x) = 0`, two independent
  conditions. For four pieces the constant lists and the slopes fill the two dimensions that are left. By that count one
  kind of light means four pieces, and `SMAnchor.fewest_pieces_close` applies.
- **Directions modulo `u`.** From `u = 4` on the direction `(1, 2)` is not met, and modulo one and two `(3, 1)` and
  `(1, 1)` agree. An arrow needs four different pieces, and modulo two there are only three directions. For the shears
  along the pieces themselves the entries of the product are compared with those of the identity.
- **The triangle.** The product of three shears has the trace `2 − (x² + y² + z²) + x y z`. If it is two, remainders
  modulo three make `x`, `y` and `z` multiples of three, and `SMAnchor.markov_factor_le` excludes a larger common
  divisor. For `x = z = u` and `y = h` the equation reads `u² (h − 2) = h²`, so `h − 2` divides four. A table with trace
  two and determinant one is `1 + N` with `N² = 0`; dividing the common divisor out of a column of `N` gives the
  direction of the shear. With two like pieces the equation is `y² (2h − 3) = h²`, and `2h − 3` divides nine.
- **The triangle outside infinity.** The trace plus two is `(h − 2)(u² − 2 − h)`. It is four only for the two solutions
  of the item before, and one, two or three only for `u = 1`. It is zero for `h = 2` and for `h = u² − 2`. Then the
  product is minus a shear, and the number of arrows from a charge to its image tells the sign of the strength of this
  shear, which is the wrong one from `u = 3` on. The other order of the three pieces is the same with the signs of the
  first charge and of `h` turned. For `u = 2` the three charges add up to zero modulo two, and two pairs of coprime
  numbers with an even number of arrows between them agree modulo two, so the third charge is even.
- **Finite index and no relation.** For `u = 2` and `u = 3` a descent shows that all tables whose entries meet certain
  congruences are products of the shears: at each step one of the shears makes a quadratic form in the first column
  smaller. These tables form a group of finite index; for `u = 1` two shears already generate the whole group. For
  `u ≥ 4` the directions close to each piece, those that its shear can reach, form arcs that do not overlap and leave
  room between them. Then no symmetry in the group but the one that moves nothing keeps a direction in that room
  (ping-pong), while a group of finite index would hold a shear along it. Wider arcs, which may touch, show for `u ≥ 3`
  that a product of shears which does not cancel by itself moves something; for the third direction `(2, 1)` at `u = 3`
  the group is brought back to the one with `(1, 1)`. The change from the grid of two charges to the grid of all charges
  is a conjugation by the table of these charges.
- **Breaks of an equation.** One root of `A³ − B²` is moved to zero, and the variable is replaced by its inverse. What
  was of degree `12n` then has a lower degree, and Mathlib's ABC theorem for polynomials, applied to
  `A³ = B² + (A³ − B²)`, bounds the number of the other roots from below. For the family, the strengths are four
  positive squares that add up to twelve, so they are `1`, `1`, `1` and `9` in some order. The charge that is three
  times a coprime one gives `3 ∣ u`. And if `u` were even, two of the charges would agree modulo two, and their sum, up
  to sign the charge of a third piece, would be even. The two equations that are used are written out: `A = 9 − 8 t³`,
  `B = 27 − 36 t³ + 8 t⁶` with strengths `1`, `1`, `1`, `9`, and `A = 1 + 8 t³`, `B = 1 − 20 t³ − 8 t⁶` with strength
  three at each of the four breaks.
- **One full turn.** Two neighbours in the list can be exchanged if the charge of one of them is sheared by the other;
  this changes neither the product nor how often a direction is turned (the moves of Hurwitz). In this way the three
  pieces are brought to the end of the list. If their shears had a trace above two, some direction would be stretched,
  and to stretch it and to undo that takes two full turns. So the trace is at most two, which is the inequality. The
  examples are checked by the kernel.
- **Alike copies.** Going round a list of pieces moves a charge by a step whose numbers of arrows with all the pieces
  are multiples of `N²`; this is an induction over the list. With it, a piece `j` at the head of a list changes the
  trace by `−N² a(j, k)²` for every other piece `k` of the list, up to multiples of `N³`, and these changes add up to
  the trace. The grid of the charges is a subgroup of `ℤ²`, and the two charges that span it come from the subgroups of
  `ℤ` formed by the first coordinates of its points and by the second coordinates of its points `(0, y)`. In its
  coordinates every shear is the identity up to multiples of `N`, and so is every product of them. The limits are a
  count: `2n + 2` breaks of strength at least `N` give `(2n + 2) N ≤ 12n`. For the examples, `A³ − B²` is a constant
  times `f ^ N` with a polynomial `f` that has only single roots: `1 − t¹²` for strength one, a product of three
  quadratic factors for strength two, and for the strengths four and five the forms with the corners of an octahedron
  and of an icosahedron as roots, in a variable for which no corner lies at infinity.
- **Whole families.** If the trace is two, the number of copies divides nine, eight, five or fourteen, and for each of
  these divisors that is left out the kernel goes through all orders of the pieces. If the product meets the condition
  at infinity, three or more copies have trace two, and one copy and two copies are again checked in all orders. Two
  copies of the first and of the third version leave minus a shear of the wrong sign in some orders and a stretched
  direction in the others.
- **Twelve for every full turn.** Euclid's divisions of two coprime numbers give a sum that is, up to a factor,
  Dedekind's sum. From it one makes a number for every 2×2 table of whole numbers with determinant one. One more shear
  of strength `n` along a pair of coprime numbers raises this number by `n`, less three times the change in the sign of
  one pairing; this is checked for the pair `(1, 0)` and carried to all others by quarter turns and the shear along
  `(1, 0)`. Round a list that closes up the number comes back to its first value, so the strengths add up to three times
  the changes of sign, and four such changes, counted with their size, make a full turn. A table with positive
  determinant keeps the signs, so the sum is the same in another grid. The shear met first does not turn its own
  direction, the second changes the sign by at most one and each further one by at most two; so `t` full turns need
  `2t + 2` pieces. For alike copies every shear counts at least `N` in the grid of the charges, and `N (2t + 2) ≤ 12t`.
  The lists that reach the limits are checked by the kernel.
- **Ranks of four pieces.** What three neighbours leave is undone by the fourth, so it is one single shear, of trace
  two, and this gives `x² + y² + z² = x y z` for the arrows counted round the three. If one of the three numbers is
  zero, all are. Remainders modulo three make them multiples of three and show that nine divides all of them or none,
  and `SMAnchor.markov_factor_le` excludes all. Two joined charges span the plane, so the balance at two pieces makes
  the total charge zero, and then the arrows balance at all four. Divide the numbers of arrows by three. Modulo three
  none of them is then zero, and the balance at each piece is an equation between three products. Three numbers that are
  not zero modulo three and add up to zero are equal, so if no rank were a multiple of three, the four balances would
  contradict each other; and if two ranks are multiples of three, the balances make the other two multiples of three as
  well. For three pieces that leave trace two the number of arrows from the first charge to its image is a square, and
  it is also a square times the strength of the shear that undoes what is left. So this strength is a square, and one
  whole-number charge shears like that.
- **Small lists of four pieces.** If four pieces close up exactly, two neighbours undo what the other two leave, so both
  pairs have the same number of arrows up to a sign. With `x² + y² + z² = x y z` for any three pieces and with the
  balance this fixes all arrows by the ranks and one sign. It follows that there are at least three times as many matter
  fields as carriers of force. So a list with at least `38` carriers has at least `114` matter fields, and the lists
  with at most nine branes or at most `37` carriers are checked by the kernel. If two of the numbers `x`, `y`, `z` are
  equal, say `z = x`, then `y = s x` with `s (x − s) = 2`, and `x` is three. Five pieces could make only one full turn,
  so their strengths would add up to twelve, and five squares above zero do not.
- **Light beside a strong force.** Take at most five branes on the first two pieces, one on each of the other two, and
  at least three like branes left as one stack. That stack can only consist of single branes of one piece. Light needs
  two further stacks, because with two stacks in all the two balances make every charge zero. A further stack without
  one of the two single branes would have to consist of branes of the first piece, and none is free, because there are
  only three or because like branes stay together; so there are exactly two, with one single brane each, and each needs
  one brane of the second piece to balance with the strong stack. For two like branes the stacks are gone through one by
  one; each case asks for one linear relation between the arrows, which the two other lists below ten branes do not
  meet. If a piece is empty, the other three balance by themselves, and their ranks satisfy `a² + b² + c² = x a b` with
  a multiple `x` of three, which has no solution with `a ≥ 3` and at most seven branes.
- **The lock on four pieces.** If pieces close up exactly, going once round all but one undoes the shear of that one.
  Let `d` divide all arrows between the others. Then going round them moves the charge of each of them by a step whose
  numbers of arrows with all of them are multiples of `d²`. Up to its sign the step is also the charge of the piece
  taken out, times its number of arrows with the one moved. So `d²` divides the square of that number, and `d` the
  number itself. For the lock, take one piece out of the four, with the rank `n₀` and the charge `l₀` under light, and
  let `D` be the greatest common divisor of the arrows between the three others. By the condition the arrows of the
  piece taken out are multiples of `D` too. For each of the three others take the number of arrows between the other two
  of them, divided by `D`. The balances say that the numbers `nᵢ (lᵢ − l₀)` are proportional to these three quotients,
  and that modulo `n₀` the ranks `nᵢ` are so too. As the quotients have no common divisor, the charge of something free
  is then a multiple of `n₀`.
- **The group of the pieces of one family.** Let `Aₐ` and `B_b` be the matrices on the pieces of rank three and two, and
  `c` and `d` the phases on the two single ones. The conditions at the first two pieces say `(det B_b)^u = (c d)^u` and
  `(det Aₐ)^u = (c d²)^u`, and those at the two others follow. So the quotients `ζ = det Aₐ / (c d²)` and
  `ω = det B_b / (c d)` are two coordinates, `d` is a third, and what is left after dividing `Aₐ` and `B_b` by the right
  products of `d`, `ζ` and `ω` is a pair of matrices whose determinants multiply to one, after a complex conjugation.
- **Pieces with images.** Seen in the mirror, an image undoes what its piece does. So if `X` is the table of going round
  the pieces and `Y` that of going round the images, `X R Y = R`, and `X Y = 1` holds exactly if `X` commutes with `R`.
  A table of whole numbers with determinant one that commutes with a mirror is `1` or `−1`. If three shears together
  give `−1`, two of them give minus the inverse of the third, and the traces show that two arrows run between any two of
  the three; if they give `1`, all charges are zero. For a set whose charges a mirror only reorders, four or five pieces
  have to be excluded. Five never close up exactly. Of four, any two are joined by arrows, so they are two pairs of a
  piece and its image, and the strengths, twice the sum of two squares, would have to add up to twelve.
- **Families on pieces with images.** For the stacks `a`, `b`, `c` of `3`, `2` and `1` branes, two arrows between any
  two mean that the charge of `c` is the sum or the difference of those of `a` and `b`, up to sign. Counting the arrows
  from `a` to both sides of the balance then shows that `u` is even. Without colour sextets, either `u` is zero or the
  charge of the mirror plane is the sum of the charges of `a` and its image. In the second case two linear equations are
  left for `u` and the number of arrows between `a` and its image, and with the up antiquarks they give the values
  named. The examples are checked by computation. For any number of families, all pieces of one set are sheared again
  and again along the direction that the mirror reverses. Going round the pieces then gives the old table seen through
  the shear, so `1` stays `1` and `−1` stays `−1`. The shear does not change the part of a charge that enters the
  balance, and each step brings two families more. So the charges are given by one formula for even and one for odd
  numbers, and what is left are identities between polynomials.
- **More than four pieces.** Going round the second of two sets gives `1` or `−1`, and both look the same through every
  shear. So the whole second set can be sheared without any change in the closing. For any number of families two lists
  of four pieces that each close up exactly are put together, one with the stack of three and one with the stack of two,
  and the second is sheared along `(0, 1)`. The charges of all branes in each half add up to a multiple of `(0, 1)`, so
  the balance stays, and each step brings one family. What is left are identities between polynomials. For the closing
  of an arbitrary set the inverse of its table is written as a product of shears: two tables generate the group
  (Mathlib), and they and their inverses are such products. The balance and a hypercharge without anomaly are linear
  equations for the sums of the charges of the single branes of either kind, and these sums give all net numbers of
  fields. For the lower bound the pieces are counted. Pieces with charges other than zero that close up exactly have an
  arrow, since without one their shears would only add up, so there are at least four of them. With one stack of at
  least three branes, another of at least two and no piece empty, four have seven branes or at least ten
  (`SMAnchor.lists_below_ten_branes`), five never close up exactly, and six or more hold at least `3 + 2 + 4`. The sets
  of six pieces were found by a search and are checked by computation.
- **The threefold charge among four pieces.** With an arrow no charge is zero (`SMAnchor.four_pieces_all_joined`), so
  the strengths `gcd(pⱼ, qⱼ)²` are at least one. By `SMAnchor.turns_need_pieces` four pieces make at most one full turn,
  and by `SMAnchor.strengths_count_turns` the strengths add up to twelve. That families on such stacks are three in
  number follows from `SMAnchor.equal_copies_are_three`. For coprime charges take `w` with `⟨v₀, w⟩ = 1`. The numbers of
  arrows of `SMAnchor.CarriesFamilies` then give `v₁ = t v₀ + u w`, `v₂ = −(t + 1) v₀ − u w` and
  `v₃ = −(t + 2) v₀ − u w` for a whole number `t`. So `u` is prime to `t`, `t + 1` and `t + 2`, whose product is a
  multiple of six. The other way round, `t = 1` serves every `u` that is prime to six. The first result on demands uses
  `SMAnchor.closed_sets_twist` with a shear that is large enough. The second uses only the hypothesis on the demand,
  once, for the shear along `(0, 1)` that leads from one number of families to the other.
- **The round trip as a braid.** Write `x = aba` and `y = ab`. The rule `aba = bab` makes both `x²` and `y³` the full
  twist, so the full twist commutes with `x` and `y` and with every braid. Because `a = y⁻¹x` and `b⁻¹ = y⁻¹y⁻¹x`, every
  braid is a power of the full twist, then perhaps `x`, then a word in `a` and `b⁻¹` alone, then perhaps `y` or `y⁻¹`.
  The tables of `a` and `b⁻¹` have no entry below zero, and a word in the two has the table `1` only if it is empty. So
  a look at six cases shows that a braid with the table `1` is a power of the full twist, and the power is even, because
  the table of the full twist is `−1`. One braid that acts as the piece with the charge `g (p', q')` does, where `p'`
  and `q'` have no common factor, is `v a^(g²) v⁻¹`, with a braid `v` whose table takes `(1, 0)` to `(p', q')`. There is
  such a `v`, because two tables that belong to braids generate all tables with determinant one (Mathlib). This braid
  has `g²` crossings, and no other braid has the same table and as many crossings. The numbers of crossings add up, and
  a full twist has six. Where the strands end, and how often two of them cross, is read off a map from the braids to the
  pairs of a list of three numbers and a permutation. The places where the strands end depend only on the table modulo
  two. That is why an odd number of families always gives three loops: modulo two the four charges are then `v`, `w`,
  `v + w` and `w` with `⟨v, w⟩ = 1`, and their round trip leaves every charge unchanged modulo two.
- **The two limits for the number of families, and the masses on four stacks.** For two families choose the phases of
  the columns so that the first row is real. The second row is at right angles to it, so it is a complex multiple of a
  real row, and one phase makes the factor real. For three families take the table with the entries `ω^(i j)/√3`, where
  `ω` is a third of a full turn, and let every further family stay by itself. In a table that can be made real all
  products `V_ij V_kl V_il* V_kj*` are real, because they do not change with the phases. For this table one of them is
  `ω/9`. The upper limit is `SMAnchor.alike_copies_limit` without a further shear. The four pieces are then handed over
  to `SMAnchor.two_like_branes_are_enough`, and the example is the one of `SMAnchor.three_families_close_with_light`.
  For the masses all sixteen strings are tried, and for the neutrinos all pairs of them. For what an effect from outside
  leaves, the strings from the weak stack to the two single ones give one factor and the string from the strong to the
  weak stack the other. For the number of quarks only the charge under the strong stack counts: a string that starts
  there and ends elsewhere adds one, a string that runs the other way takes one away, and all others change nothing. For
  the doublets the sum over all stacks is zero by the balance, and the part of the stack `a` is moved to the other side.
  Two strings that leave the weak stack have the charge two there, and one further string can take only one of it away.
  With images only odd and even numbers count. The strengths of all pieces add up to a multiple of twelve, and a piece
  and its image have the same strength. So a piece that stands alone has an even strength, and both numbers of its
  charge are even. If every stack has an image of its own, the strengths of the stacks alone add up to an even number.
  For three families the other conditions leave a charge on only three stacks, those of three and of two branes and one
  single brane, and all three strengths are odd.
- **The quarks as a curve and a point on it.** One unitary table makes `A` diagonal. Then the determinant, the traces
  and the commutator are short polynomials in the entries. Let `T` and `T'` be the products `B₀₁ B₁₂ B₂₀` and
  `B₀₂ B₂₁ B₁₀`. The number `v` is `T − T'` times the product of the three differences of the entries of `A`. If the
  three entries differ, the curve and `w` fix the products of opposite entries of `B`, `T T'` is the product of these
  three, and `T + T'` can be read off the curve once they are known. So the equation is
  `(T − T')² = (T + T')² − 4 T T'`, times the square of the product of the three differences, in other letters. The
  kernel checks it as an identity of polynomials, so it also holds if entries agree. The complex conjugate tables are
  the transposed ones. This changes neither determinants nor traces, but it turns `A B − B A` into the transposed table
  with the opposite sign, which changes the sign of a determinant with three rows. Now let two pairs have the same curve
  and the same two numbers. The curve fixes the values of both tables, so both first tables can be made the same
  diagonal table. If its three entries differ, a few points of the curve give three linear equations for the diagonal
  entries of `B`, and with `w` three more for the products of opposite entries. Then `v` gives `T`, and two phases turn
  one second table into the other. If exactly two entries agree, take the upper left block of `B` and the table of the
  products of the two entries beside it. Both are Hermitian with two rows, and they have the same curve for both pairs.
  For two families the curve is enough, by the same steps without `w` and `v`, and the unitary table found there is
  completed by one phase. If all three entries agree, only the values of `B` count. For three or more families take a
  mixing table that cannot be made real (`SMAnchor.matter_differs_iff`) and different masses. This pair and its complex
  conjugate have the same curve and do not agree up to the basis.
- **Masses for every known particle, and for every further one.** If the determinant is not zero, one of the products in
  its expansion is not zero. It belongs to a permutation, and this pairs every row with a column of the opposite charge.
  For the doublets, `SMAnchor.doublets_left_over` counts how many more of them leave the weak stack than arrive there,
  three for every family, and the lepton doublets make up for at most one. For the quarks the table gives as many
  antisymmetric tensors as partners. Without sextets their numbers differ by the number of arrows from the image of the
  strong stack to the stack itself, so this number is zero. For every mirror the number of quark doublets is then even,
  which is checked for all cases of odd and even numbers. The examples are arithmetic. For the four pieces, a stack that
  has no arrows with its image is sent by the mirror to itself or to its opposite. In the first case the arrows to a
  stack and to its image cancel. In the second they are equal, and all arrows between the four pieces come in threes
  (`SMAnchor.four_pieces_all_joined`). If the weak stack is its own image, twice the product of the greatest common
  divisors of the two charges is a multiple of the number of arrows, and these divisors are one, or three for one of the
  four pieces (`SMAnchor.closing_needs_threefold_charge`).
- **Three stacks and one further place.** That hypercharge has no anomaly says that the charge of the single brane less
  that of the strong stack is its own image. So this difference lies along the charge of the weak stack, and equally
  many arrows for up antiquarks and quark doublets leave only one multiple of it. The numbers of the other particles and
  the balance follow by adding up. For the closing, `x² + y² + z² = x y z` holds for any three neighbours of four pieces
  (as in `SMAnchor.four_pieces_all_joined`), and so, up to a sign on the right, for any three of the four in any order.
  If the single brane with the hypercharge `3` is among the four, all three numbers are `N` up to signs. If its image
  is, the numbers are `N`, `N` and some `z` with `2 N² + z² = ± N² z`. Then `N` divides `z`, and with `z = N w` the
  number `w` divides two, so again `N` is three. The sets with six places are checked by computation, and the sets for
  every number come from `SMAnchor.further_pieces_close_any_set`. For the abelian charges, the differences between the
  charges of the stacks and those of their images all lie along one line. So if the first two stacks both differ from
  their images, some combination of these two charges alone has no anomaly, and it is not a multiple of hypercharge.
- **The fewest branes.** The image of the strong stack has the opposite charge, because it differs from the stack and no
  arrows run between the two. So a brane and its image have equally many arrows to the strong stack. The anomaly forbids
  a light that sees the strong stack alone. If a brane that the light sees has arrows to the strong stack, a second
  brane with the same number under the light has to take them back, and the images of the two have the opposite number,
  which makes four. Otherwise there are two branes that the light sees and at least two others with arrows. With just
  four, these two would be their own images, and on four places they would lie on two different pieces without arrows
  between them, against `SMAnchor.four_pieces_all_joined`. With four branes, `N` arrows run to one piece and `N` back
  from another. For these two and the strong stack `x² + y² + z² = ± x y z` reads `2 N² + z² = ± N² z`, and `N` is three
  up to a sign, as in `SMAnchor.three_stacks_and_one_empty_place`. For the abelian charges, all differences between a
  charge and its image lie along the charge of the strong stack, so there is one condition for as many numbers as there
  are stacks with an image of their own. If the weak stack is its own image, its charge and that of the single brane add
  up to a multiple of the charge of the strong stack, and this multiple divides two. For three colours an even number of
  doublets leaves only `1` and `-1`, and these belong to hypercharge.
- **No empty place.** Just one of four pieces that close up exactly has a charge that is three times a simple one
  (`SMAnchor.closing_needs_threefold_charge`), so the mirror keeps its place. Then it keeps a second one. It cannot keep
  both charges or turn both round, because arrows run between the two, and for the same reason it exchanges the places
  that are left. As many arrows then run from a kept place to one of the exchanged ones as to the other, up to signs,
  and `x² + y² + z² = ± x y z` leaves three for each, and `3` or `6` for each of the two opposite pairs. The product of
  these two numbers is a sum or a difference of two nines and not zero, so it is 18, and one pair has `3` and the other
  `6`. That the kept places lie opposite each other follows from the signs. For ten branes there are four further ones
  as in the last item, and those with arrows to the strong stack have `N` each, up to signs. If the mirror keeps the
  places of two of these that are not images of one another, all other places have charges along that of the strong
  stack. Going round these changes nothing in this charge, and then the pieces do not close up. If the mirror keeps the
  place of one of them, there are four places or five, and five do not close up (`SMAnchor.five_pieces_never_close`). On
  four, `N` is three as before, and three arrows run between the weak stack and the single brane, so the multiple of the
  last item is `1` or `-1`. If the mirror keeps none, there are at most six places. Three or five do not close up, and
  four would need arrows between any two of them (`SMAnchor.four_pieces_all_joined`), also between the strong stack and
  its image, so there are six. Four pieces with `N` arrows each, with `m` rounds along the charge of the strong stack in
  between, close up only if `m N² = 8`, which follows from comparing the two halves of the way round. The strong stack
  and its image are two such rounds, so `N` is two up to a sign. If one of the four further branes has the charge of its
  image, the charges of the four, with their signs chosen alike, lie on one line, two at one point and the others at
  equal distances `z` on both sides. The two halves, and three pieces against one where three follow each other, then
  give two for `z` as well, up to a sign, as many arrows as between the strong stack and each of the four. So these are
  the stacks of the Standard Model with two families. If none of the four has the charge of its image, all four charges
  are different: the arrows between the strong stack and a brane run the same way as for its image, and the other way
  for the other two, so two branes that are not images of one another never have the same charge.
- **The equation behind ten branes.** Four positive squares that add up to twelve are `9`, `1`, `1` and `1`. The break
  of strength nine is moved to infinity by `t ↦ 1/(t − zᵢ)`. Then `A` and `B` become polynomials of degree four and six
  whose cube and square differ by a polynomial of degree three. Comparing coefficients leaves only `A = m² (s⁴ + q s)`
  and `B = m³ (s⁶ + 3/2 q s³ + 3/8 q²)` in a shifted variable `s`, and `q ≠ 0` can be scaled to `1`. The other three
  breaks lie at `s³ = −9q/8`, so they are the corners of an equilateral triangle, and every equilateral triangle occurs.
  Conjugation carries roots of a real polynomial to roots and keeps how often they count. So it keeps the break of
  strength nine, and of the other three it exchanges two, because an equilateral triangle does not lie on a line and
  three things cannot be exchanged in pairs. For six breaks the curve is `y² = x³ + (αt² + γ) x² + (t² + 1)² x`, brought
  to the form without `x²`. Its breaks lie where `αt² + γ` is `2 (t² + 1)` or `−2 (t² + 1)`, which are `±u` and `±v`,
  and where `t² + 1 = 0`. For given ratios `r` and `s`, their square roots give `u` and `v`. In
  `SMAnchor.ten_branes_on_an_equation` two arrows run on six places between the strong stack and each further brane, so
  every charge there is a coprime pair or twice one. The strengths add up to a multiple of twelve. Six strengths that
  are one or four can do this only with two fours or with six, and with six every number of arrows would be a multiple
  of four.
- **Nothing left to adjust.** Four or more squares above zero that add up to twelve are `9, 1, 1, 1`, or
  `4, 4, 1, 1, 1, 1`, or one `4` and eight ones, or twelve ones. For the last two lists `A` is a number, and `A³ − B²`
  is `−P (P + 2h)` with `P = B − h` and `h² = A³`. For all but finitely many numbers `q`, twelve breaks come from
  `P = t⁶ − 1` and `P + 2h = t⁶ − q⁶`, and nine breaks from `P = t⁴ (t² − 1)` and `P + 2h = t⁶ − t⁴ − q⁴ (q² − 1)`. In
  both cases `1, −1, q` and `−q` are among them, with the double ratio `((q − 1)/(q + 1))²`, which takes infinitely many
  values. The six breaks are those of `SMAnchor.six_breaks_can_be_moved`. For four breaks the double ratio `r`, in any
  order, solves `r² − r + 1 = 0`, because the breaks are the corners of a regular tetrahedron. For six breaks of
  strength four write `A³ − B² = c D⁴`, where `D` has the six breaks as roots. Then `A³ = (B + γ D²)(B − γ D²)` with
  `γ² = −c`. The two factors have no common root, so they are cubes, `P³` and `Q³`. Their difference `2γ D²` is a square
  up to a factor, so `P − Q`, `P − ωQ` and `P − ω²Q` are squares, where `ω² + ω + 1 = 0`, and with suitable factors
  these three add up to zero. Such a sum splits once more, into two squares `U²` and `V²` of polynomials of degree one
  at most, and the roots of `D` are those of `U V (U⁴ − V⁴)`. So `U/V` carries the six breaks to `0`, `∞` and the four
  numbers whose fourth power is one.
- **One full turn with a mirror.** The strengths of all pieces add up to twelve (`SMAnchor.strengths_count_turns`). A
  piece whose charge is `g` times a simple one does the same as `g²` pieces with the simple charge. Two simple pieces
  that the mirror keeps or turns round can be traded for one piece and its image. If their charges agree up to the sign,
  this is plain. If not, one is kept and one turned round, at most two arrows run between them, and the new piece can be
  written down in each case. After all trades the round trip is a row of pieces followed by its mirror image. What the
  row does commutes with the mirror and has determinant one, so it is `1` or `−1`. Its strengths add up to six, which is
  no multiple of twelve, so it is `−1`. The row met twice then closes up exactly in one full turn, and this makes the
  trace of any part of the row at least `−2`. For two pieces with `n` arrows the trace is `2 − n²`, so `n` is at most
  two. Let the strong stack have the charge `a`, the weak stack `b` and the single brane `v = a − b`. If `a` and `v`, up
  to signs, are both in the row, there are at most two families. If `a` and the image of `v` are, there are at most two
  as well, unless this image is `−a`. In that case the row meets `a` twice and a third piece `s`, and `b` is `s` plus
  the image of `s`, or `s` itself, or twice `s`, up to the sign. The trace of the three pieces is `2 − 2n²`, with `n`
  arrows between `a` and `s`, so `n` is at most one. Then `|N|` is `2n + 1`, `|2n − 1|`, `n` or `2n`, at most three. If
  the strong stack or the single brane lies on the axis, its image has the opposite charge. If this charge is `g` times
  a simple one and `b` is `h` times a simple one, there are `gh` or `2gh` families. Then `g² + h² + 2T = 12`, where `T`
  is at least the strength of the third stack, and going through the few cases leaves at most three. The number of
  arrows from the image of the brane with the hypercharge `3` to the strong stack is `N` if the strong stack lies on the
  axis, `−N` if the single brane does, and zero in the third case. So only the first case leaves down antiquarks of this
  kind. The examples were found by a program and are checked in Lean number by number. For the odd numbers: if `N` is
  even and `a` and `b` are simple, both have the same remainders on division by two, so `v = a − b` has two even
  entries.
- **Two full turns with a mirror.** The trip is cut at the axis of the mirror. The weak stack lies on the axis, at most
  one more place does, and the other places are pieces on one side and their images. The mirror turns the charge of the
  strong stack round and keeps that of the weak stack. Let the first be `α` times a simple charge and the second `n`
  times one. Between two such simple charges one or two arrows run. So there are `α n` or `2 α n` families, and the
  charge of the single brane has the greatest common divisor `gcd(α, n)` or `gcd(2α, α − n)`. The strengths, `n²` for
  the weak stack and twice those of the pieces on one side, add up to at most `12 t`. For `t = 1` this leaves one, two
  and four families, and four is ruled out by the last item. For `t = 2` it leaves the six numbers and eight. If the
  strength of the weak stack is even, half of a trip with two full turns closes up by itself, in one full turn. For
  eight families this half would hold eight pieces with the simple charge of the weak stack, the strong stack, the
  single brane and two more pieces of strength one. The traces then say that the square of the number of arrows between
  these two is `384` or `−128`, and neither is a square. For the fewest places with two full turns, so for at most eight
  places, a finite table of strengths leaves three cases. In the first the strong stack and the single brane are alone
  on their side, and the strengths on the axis are even. Half of the trip would close up, but if one follows the charge
  of the weak stack or that of the strong stack once round this half, it does not come back. In the second there is one
  family, and a third piece on the side has three times a simple charge. Half of the trip and one more piece would close
  up, so the trace of this half would be two, and `N` would be a multiple of three. The third case has eight places and
  three families. The sets were found with small programs, and Lean checks them.
- **One strong stack for each family.** The mirror turns the charge of every strong stack round and keeps that of the
  weak stack. So all strong stacks have the same simple charge, and one or two arrows run from each of them to the weak
  stack. Because hypercharge has no anomaly, the charge of the single brane or of its image is that of all `K` strong
  stacks together less that of the weak stack. It is simple, so with two arrows `K` is even. The trip is cut at the axis
  of the mirror, and the pieces on the axis are traded for pairs of images. What is left is a row of pieces, followed by
  its mirror image. The strengths in the row add up to `6` for every full turn, and it holds the strong stacks, the
  single brane and one more piece of strength one. With one full turn the row makes half a full turn, so every part of
  it has a trace of at least `−2`. The strong stacks with the single brane somewhere between them have the trace
  `2 − K`, or `2 − 4K` with two arrows. This leaves `K ≤ 4` and one arrow. For `K = 4` there is no room for other
  pieces, and the trace of the row would have to be `−2`. But it is not `−2`, wherever the single brane stands among the
  strong stacks. With two full turns the row makes one full turn, and its strengths leave `K ≤ 10`. For `K = 10` no
  other piece is left and for `K = 9` one of strength one, and in both cases a trace would have to be `2` and is not.
  The sets were found with small programs, and Lean checks them.
- **All stacks at one point.** With a mirror, `k` further pieces of one simple charge undo the shear that the trip
  leaves. If no place lies in the middle between the two halves of the trip, the further pieces can be carried there,
  and their charge then lies on an axis of the mirror. If one place lies in the middle, `k` is even, and half of the
  further pieces go to each side of the weak stack. So twelve pieces with simple charges close up, which is one full
  turn, and the limits of the items above apply. If a stack sits on every place, the strong stacks have one charge `e`,
  and with the charge `b` of the weak stack every single brane, and every image of one, has a charge of the form
  `±(μ e + b)`. Such a trip has the trace `X + Y + Z − X Y Z`, where the three numbers belong to the three stretches of
  strong stacks between the weak stack and the two single branes, or between it, the single brane and its image. The
  trace has to be `2`, and the sum of the three numbers is at least `−5`, because there is at least one strong stack. So
  one of the numbers is zero, or two of them are `1`. With simple charges only one arrow then runs from each strong
  stack to the weak stack. In the first case there are eight strong stacks, images counted. In both cases the place of
  the leptons and the balance of the charges then leave only the few numbers named. With a mirror and the leptons as a
  fourth colour the demand that at least one step is left is needed too. The sets were found with small programs, and
  Lean checks them.
- **Which stacks can stay together at one point.** A free brane is drawn as a loop round all places. At every place its
  charge changes by as many branes as arrows run from it to this place, and after one round it is the same again, so it
  is a charge that the trip leaves unchanged. The mirror, followed by a change of sign, carries the loop into itself.
  Now count the arrows from the loop to the weak stack. Just beside the weak stack their number is positive. In the
  middle of the trip it is negative, because a loop that closes has to go round to the other side. The mirror fixes the
  direction of the loop at both ends, and all charges of the loop are coprime pairs. So the two numbers can only be `1`
  or `2` and `−1` or `−2`. If no place but that of the weak stack is its own image, a parity argument leaves only `1`
  and `−2` or `2` and `−1`. So between the two ends lie three steps. Because the weak stack is well split, the loop
  makes these steps in one go, and they are exactly the arrows into the weak stack. If every place holds a stack and
  there is no mirror, the two demands force both single branes to come right after the weak stack, before all strong
  stacks, and they keep the charge of the second one small. Of the list of the last item only sets with one colour are
  then left. The examples were found with small programs, and Lean checks them.
- **Stacks that bind.** The charges of all strong stacks are turned over by the mirror, so their sum is too, and it
  stays apart from its image. The single brane has the charge of the weak stack with the opposite sign. So the demands
  on the three bound stacks are sums of those on the stacks before. For the converse the charge of the strong stack is a
  whole multiple `g` of a pair of coprime numbers. Take `g` stacks with this pair as charge, and a single brane with the
  charge of the weak stack with the opposite sign. The demand on hypercharge and the number of up antiquarks say that
  the brane with the hypercharge `3` has the charge of the strong stack minus that of the weak one. This is what the
  single brane has after it has bound with the `g` branes of the leptons.
- **The point with the fewest places.** With one or two places the equations for the loop of a free brane give `Nᵢ² = 0`
  or `Nᵢ² + Nⱼ² = 0`. With three places and a mirror, `SMAnchor.arrows_into_weak_stack_at_one_point` says that
  `N_a (a ∧ b) = 3`, and the loop gives one more equation, `N_b² + 2 N_a² = 3 N_b`. Its solutions are `N_a = 1` with
  `N_b = 1` or `2`. The rest is a short list of cases, and for each of them the kernel compares the list of the charges
  with that of the opposite charges. With three places that look alike the loop closes only if all three numbers `N` are
  equal, and then it gives `3 N² = k N²`. The squares of the masses are the roots of the polynomial
  `det (x − Mᴴ M) = x (x − s)² − r` with `s = ∑ |v k|²` and `r = |1 − q³|² |v 0 v 1 v 2|²`. So `a² + b² + c² = 2 s` and
  `a² b² + b² c² + c² a² = s²`, whatever `r` is. The square of the first is then four times the second, and this says
  that `(a + b + c)(b + c − a)(a + c − b)(a + b − c) = 0`. For the numbers of force carriers and of matter fields both
  equations come down to `(k + 1)(k + 4) = r(r + 3)`.
- **The smallest set of stacks with lasting matter and light.** To tell the list of charges from its opposite, add up
  over the list the sum of the cubes of the charges on `i` times the sum of the squares of those on `j`. For a string
  between `i` and `j` this is `n i (n i − 1) (n i − 2) n j (n j − 1)` up to its sign, and for all other strings it is
  zero. So the sum over a list that is its own opposite is zero, and then no strings run between `i` and `j`, unless
  `n i ≤ 2` or `n j ≤ 1`. For the converse, the opposite of a brane on a stack of two is the other brane, and on a stack
  of three or more all strings run to single branes, as many as come back. With light, the demands on the first two
  stacks make all charges equal if there are only three stacks. For seven branes and at most fifteen matter fields one
  string runs between the stacks of three and two, and each of the other numbers of strings can only be `0`, `1` or `2`
  in size. The anomaly of light by itself then leaves only one family, in which all numbers are `0` or `1` in size. For
  the count of the matter fields alone, let `a` hold at least three branes and `b` at least two, and let strings join
  them. As many strings end as start on `a`, so its strings to all stacks are at least `2 · 2` for each of its branes.
  If `a` holds four or more branes, or `b` three or more, or if more than one string joins them, these are sixteen
  fields or more. Otherwise `a` holds three branes, `b` two, and one string joins them. This gives three doublets on
  `b`, so its strings to the other stacks are odd in number, and there is at least one for each of its branes. That
  makes at least `3 · 4 + 2 · 1 = 14` fields. With at most fifteen, two strings join `a` with single branes, one joins
  `b` with a single brane, and at most one more runs between single branes. Let `q`, `C` and `D` be the charges under
  light of the string from `a` to `b` and of those from `a` to the two single branes. The demands on light with the two
  forces give `2 q = C + D`, and that on light by itself then says `(2 C + D)³ + (C + 2 D)³ = W³` for the charge `W` of
  the last string, up to its sign. Without that string `W` is zero, and then `q` is zero too, so light does not act on
  all matter. With it `W` is not zero, so by Fermat's last theorem for cubes (`fermatLastTheoremThree` in Mathlib)
  `2 C + D` or `C + 2 D` is zero, and all charges are fixed by `q`. For `SMAnchor.strings_of_families_with_light` the
  list of the strings is sorted by the four stacks, and the kernel compares the charges for each pair of stacks. For the
  sets with fifteen fields it is sorted by the stacks `a` and `b` and the one string that touches neither.
- **The smallest closing sets with lasting matter and light.** For three of four pieces that close up exactly the
  numbers of strings between them satisfy `x² + y² + z² = x y z`. For the stacks of three, two and one branes they are
  `K`, `T` and `2 K`, so `(T − K²)² = K² (K² − 5)`. Then `K² − 5` is a square, and `K = 3`. With light, let `α` and `β`
  be the numbers of strings from the stack of three to the two single branes, `γ` and `δ` those from the stack of two to
  them, and `K` those from the stack of three to that of two, with signs. The demands on light with the two forces give
  its charges. Because the numbers of strings come from the charges of the places, the anomaly of light by itself then
  becomes a product with the factors `α`, `β`, `β − α` and `γ + δ − 3 K`. The closing rule is not needed for this step.
  If the last one is zero, the charges of all branes add up to zero, and `SMAnchor.lists_below_ten_branes` gives the
  answer. If `α = β`, both are `−K`. The equation then says `K² (g − 2) = g²` for the size `g` of each of the three
  other numbers, so `|K| = 3` and `g = 3` or `6`, and only two cases have an even number of doublets and close up. None
  of the six numbers is zero, because four pieces that close up exactly with an arrow between two of them are all joined
  (`SMAnchor.four_pieces_all_joined`). If no place is empty, seven branes on stacks of three, two, one and one fill four
  places, so the places need not be counted. For the last two results the four places `(u, 0)`, `(0, 1)`, `(−v, −1)` and
  `(−u − v, −1)` carry `u` families, and `SMAnchor.further_pieces_close_any_set` adds places without branes.
- **The smallest matter with a Higgs field, a neutrino and whole charges.** If the stack `b` of the Higgs field held a
  single brane, all charges under the light that is left would be zero. If it held three or more, a string on it would
  feel the smaller force that is left there, and no string off `b` does. So `b` holds two. Every string on `b` then has
  two parts. Let `T` be the number of doublets, `z` the number of their parts that feel nothing, and `z'` the number of
  strings off `b` that feel nothing. By the demand on the masses `2 T − z` strings off `b` feel something, so there are
  `4 T − z + z'` matter fields. Let `K` be the number of the families of quarks. Then `n a K` of the doublets are
  quarks, and both parts of each of them feel the force of `a`. Of any other doublet at most one part feels nothing,
  because `x ≠ 0`, and this only if the string ends on a single brane. So `D` other doublets add at least `3 D` matter
  fields to the `4 n a K` of the quarks. There is at least one of them, because there is a neutrino, and `T` is even.
  For `K ≤ 3` and at most `15 K + z'` matter fields this leaves only `n a = 3` and `z = D ≤ K`. So one part of each
  other doublet feels nothing, and its other part has the charge `±2 x`. Then all free matter has the charge `±2 x`.
  Three quarks of the same kind, one of each colour, feel only light together, so whole charges make `2 x` a divisor of
  `3 (l a − l b − x)`. So `3 (l a − l b)` is an odd multiple of `x`. The anomaly of the weak force with light says that
  `K` times the size of this multiple is at most `D`. Hence the multiple is `±1`, `D` is `K`, and every other doublet
  has `−3` times the charge of a doublet of quarks. The charges off `b` follow from the masses, apart from the `z'`
  strings that feel nothing, and the list of all strings is compared with `K` families. So there are at least
  `15 K + z'` matter fields, and with so many there are `K` whole families, these strings and `z = K` neutrinos. A set
  with `K ≥ 4` families of quarks has at least `12 K ≥ 48` matter fields, so it is never smaller than three whole
  families. The set with `15 K − 5` matter fields consists of `K − 3` families and of the set of three families of
  quarks with one doublet of the charges `−1` and `−2`, on the same five stacks. The kernel checks the demands for the
  two sets, and they pass to the sum because the strings of both run the same way. For whole charges it is enough that
  `6` divides the charge of every string under the light that is left plus twice one of its colour numbers. The rank of
  a table with `z'` columns is at most `z'`, so `r` neutrinos with a mass need `z' ≥ r`, and three families with `r`
  strings between two single branes of the same charge have a table of rank `r`. For `r = 2` the transposed table takes
  the three-dimensional space to a two-dimensional one, so it takes some `v ≠ 0` to zero.
- **Dark matter beside the smallest matter.** A table with a column of zeros is a product through its other columns, so
  its rank is at most the number of these. For the rank two at least three strings off `b` must feel nothing, and the
  count `15 K + z'` of the item before this one gives at least `48` matter fields, with three families and three such
  strings if there are no more. The example has three strings between single branes of the same charge and a table that
  is zero in the third column. The transposed table takes the three-dimensional space to one of at most two dimensions,
  so it takes some `v ≠ 0` to zero.
- **The smallest world.** If a light is left over, there are a light and a Higgs field. The branes of `b` do not all
  have the same share `d` in it, because the shares add up to zero and one of them is not zero. So `b` holds at least
  two branes. The stack `a` holds at least three. So there are at least `1 + 8 + 3` force carriers and at least two
  Higgs components. Let `b` hold two branes. Then `d` is `−x` and `x` for some `x ≠ 0`, and with the mixture of the
  lights the set of stacks has the features of the statement on one Higgs field and one light. So there are at least
  `45 + r + s` matter fields, because the table of the couplings with rank `r` and `s` columns of zeros needs `r + s`
  columns. If there are no more, the matter is three families under the mixture. If there is only one light, the mixture
  is a multiple `c ≠ 0` of it. Some string of a family has `6Y = 1`, so `c` divides the unit `y`, and the matter is
  three families under the light itself. Now let `b` hold three branes or more. The force of `a` has no anomaly, so the
  strings that join `a` with other stacks than `b` hold at least as many fields as those between `a` and `b`. The same
  goes for `b`. Together these are at least three times the fields between `a` and `b`. With two families this makes at
  least `3 · 2 · 3 · 3 = 54`, more than `45 + r + s`. With one family there are as many quarks of one charge as branes
  of `b` with the same share. A table for their mixing that cannot be made real needs at least three of them, and some
  other brane has another share. So `b` holds at least four branes. Then there are at least `3 · 3 · 4 = 36` matter
  fields, `1 + 8 + 15 = 24` force carriers and four Higgs components. The world of the Standard Model with three
  families and `r + s` strings that feel nothing has `45 + r + s`, `12` and `2`. That is at most twelve matter fields
  more than such a world with one family, and at least twelve force carriers and two Higgs components fewer. So it is
  smaller if a matter field counts no more than a force carrier. Among all other worlds it has the smallest number of
  every kind at once. So a world is one of the smallest only if it has all three of these numbers.
- **The smallest light on the grid `E₈`.** Let `u` be a positive multiple of `y` that lies in the grid. There are eight
  mirrors, one for each of eight strings that span the grid, and they keep all products. After finitely many of them `u`
  has no negative product with the eight strings, because every step makes the sum of the entries larger and this sum is
  bounded. The same mirrors are applied to `T`, `x` and `y`, and in the last part also to `v` and `w`, and the letters
  below stand for the moved vectors. If `y ≠ 0`, then `u` has a positive product with one of them, say with the number
  `i`. The entries of a string are all at least zero or all at most zero. So a string that does not feel `u` has the
  entry number `i` equal to zero, and it does not feel the light `ωᵢ` that only the string number `i` of the eight
  feels. Therefore no string of `T` feels `ωᵢ`, and `(y, ωᵢ) = (x, ωᵢ)` is a whole number. It is positive because all
  entries of the eight lights are. So `1 ≤ (y, ωᵢ)² ≤ (y, y) (ωᵢ, ωᵢ)` by the inequality of Cauchy and Schwarz, and the
  eight numbers `(ωᵢ, ωᵢ)` are `4`, `8`, `14`, `30`, `20`, `12`, `6` and `2`. If `(y, y) = 1/30`, all of this holds with
  equality, so `y = ωᵢ/30` for the light with `30`. Its table of charges is checked by computation, and the mirrors
  carry it to every other place. In the other direction the sum of the squares `(r, v)²` over all strings is
  `60 (v, v)`, and the table gives `1800`. For the last part let `w` have the product zero with all strings of `T`, add
  a large multiple of `v` to it, and move the sum `u` in the same way. If `u` has a positive product with the string
  number `i`, then `ωᵢ` is again felt by no string of `T`. So `(v, ωᵢ) = 30 (x, ωᵢ)` is a multiple of `30`, and by
  Cauchy and Schwarz it is positive only for `ωᵢ = v`. This happens at least once, because `(u, v) > 0`. Any two of the
  eight lights have a positive product with each other, so there is no other such `i`, and `u` is a multiple of `v`. The
  list of the `240` strings is complete because the mirrors lead from the list to the list, and because the highest
  string is the only one without a negative product with the eight strings. For the multiples: the seven strings of the
  stacks and `v` are a basis of the space `ℚ⁸` (not of the grid), because the products of the seven are a table that can
  be inverted, and `v` is not zero and has the product zero with all seven. So every vector that has the product zero
  with `v` is a combination, with fractions as coefficients, of strings that do not feel `v`. For the lock of six: the
  table shows its condition for the eight strings that span the grid, and it carries over to sums. In the other
  direction the charges of the quark doublet, the down-type antiquark, the lepton doublet and the positron already span
  all charges that the lock allows.
- **The tightest lock on the grid `E₈`, and smaller grids.** The mirrors are those of the proof on the smallest light,
  and `u`, `ωᵢ` and the entries mean the same as there. For the multiples let `u` have a positive product with the
  string number `i`, and let `m y` be left of a string `r`. Then `ωᵢ` is felt by no string of `T`, so
  `(r, ωᵢ) = m (y, ωᵢ) = m (x, ωᵢ)`, that is `rᵢ = m xᵢ` with a positive whole number `xᵢ`. The entries of a string are
  at most six, and only the entry number `3` reaches six, where the numbers run from `0` to `7`. So `m ≤ 6`, and for
  `m = 6` the number `3` is the only one with a positive product, so `u` is a multiple of the light `ω₃` with the
  squared length `30`. For the charges take all strings that do not feel `v` as `T`. Then `(r, v)` times `v/(v, v)` is
  left of `r`, and `v/(v, v)` itself is left of a vector with the charge one. On the smaller grids the proof on the
  smallest light is repeated with the mirrors of the first `k + 4` strings only. Their lights are multiplied by `5 − k`,
  so that they lie on the grid. Then `(5 − k)² ≤ (y, y) · 6 (k + 1) (5 − k)`, and the charges are checked by
  computation. For the lock: among the lights beside `T` there is one that is felt by every string that feels any of
  them. To find it, add lights one after the other, and multiply the sum so far by a large number each time, so that no
  string loses a charge that it has already. Move this light with the mirrors until it has no negative product with the
  eight strings that span the grid. Then a string does not feel it exactly if only those of the eight strings occur in
  it that do not feel it either. Let `J` be the set of their numbers. So the lights beside `T` become the lights beside
  the strings in `J`. A vector feels none of the lights beside `J` exactly if its entries outside `J` are zero, and the
  lights beside `J` are the sums of the `ωᵢ` with `i` outside `J`. So the index is the determinant of the products of
  the strings in `J`. The `256` determinants are computed, and only two of them are `36`. For these two sets the charges
  of the `240` strings are computed for given hypercharges, and the mirrors carry the result to every `T` with `36`. The
  charges of all vectors follow by solving for the products of a vector with the eight strings, which can be any eight
  whole numbers. In the other direction the last condition of `SMAnchor.TwoCopies` shows that the products with the six
  strings can be any six whole numbers, so the index is the determinant of the table of these six strings, `6 · 6`. For
  `SMAnchor.largest_lock_for_each_number` the number of independent lights beside `J` is the number of strings outside
  `J`.
- **Sizes as sums, and the volume of what is left over.** The seven strings and `v` are eight vectors, and the table of
  their products with each other has the determinant `900`. So only the zero vector has the product zero with all eight.
  Take away from `x` the multiple `(x, v)/30` of `v` and the multiples of the strings that belong to the products
  `(x, sᵢ)` by the inverse Cartan matrices. The rest has the product zero with all eight, so it is zero, and the formula
  for `(x, x)` follows. For a string `(x, x) = 2`. Which shares its forces take is read off the list of charges, and the
  twelve numbers `30 (2 − a − b − c)` are compared with the squares one by one. If two strings have the same products
  with all `sᵢ`, the formula for their difference `d` says `30 (d, d) = (d, v)²`, and `(d, v)` lies between `−12` and
  `12`. No square up to `144` other than zero is thirty times a whole number, so `(d, d) = 0` and `d = 0`. For two
  copies the determinant is `32400`, and the sixteen numbers are compared with the sums of two squares. For the volume
  write what is left of `x` as `∑ cᵢ(x) bᵢ` with whole numbers `cᵢ(x)`. The determinant of the grid is one, so every
  function on it with whole values that respects sums is the product with a vector of the grid, and there are `ℓᵢ ∈ ℤ⁸`
  with `cᵢ(x) = (x, ℓᵢ)`. They lie in `T^⊥`, and `(bᵢ, ℓⱼ)` is one for `i = j` and zero otherwise. Therefore every
  element of `T^⊥` is a sum of the `ℓᵢ` with whole coefficients, and the tables of the products `(ℓᵢ, ℓⱼ)` and
  `(bᵢ, bⱼ)` are inverse to each other. The map from `x` to the list of all `cᵢ(x)` reaches every list of `k` whole
  numbers. It sends exactly `T^⊥⊥` to zero, and it sends `T^⊥` to the sums of the rows of the table `(ℓᵢ, ℓⱼ)`. So the
  index `N(T)` is the determinant of this table. The last two results are `SMAnchor.tightest_lock_iff` and
  `SMAnchor.largest_lock_for_each_number` in these words.
- **The five branes used up by the hidden space.** The Pfaffian of a sum is
  `Pf(D + E) = Pf(D) + P(D, E) + P(E, D) + Pf(E)`, where `P(D, E)` collects the products of two entries of `D` with one
  of `E`. Take `D = Dᵢ` and add up over all `E = Dⱼ`. The terms `P(Dᵢ, Dⱼ)` add up to zero because the tables have the
  sum zero, and the terms `P(Dⱼ, Dᵢ)` because the tables balance. The term for `j = i` is `Pf(2 Dᵢ) = 8 Pf(Dᵢ)`. On a
  curved space `χ(Dᵢ + Dⱼ)` is expanded in the same way. For five labels the sum rule gives `3 Qᵢ + ∑ⱼ Lᵢⱼ = N` for
  every `i`. The anomalies give the same: with the charge `1` for one label and `−1` for the last they say that
  `3 Qᵢ + ∑ⱼ Lᵢⱼ` is the same number for every label, and all five add up to `5N`. Therefore `3 Qᵢ ≤ N`. For `N = 1` and
  `N = 2` all `Qᵢ` would be zero, but their sum is `N`. For `N = 3` every `Qᵢ` is zero or one, so three of them are one.
  These three labels have no room left on their pairs, and all three lepton pairs carry the two others. For fields that
  mix branes let `P(f)` be the table of the fifteen parts of `f` that belong to four directions. Then
  `Pf(P(f)) = Pf(f)²`. If three or more branes feel the same field, or if two pairs of branes feel one field each, let
  `w` be the field of such a brane. Then the balance says `P(X) = −c P(w)` for a combination `X` of two of the fields
  and a number `c > 0`. So `Pf(X)² = −c³ Pf(w)²`, and `Pf(w)` is zero. What is left is at most one pair of branes with
  the same field. Each of the other branes has a whole number of copies that is at most a third of all, so for fewer
  than three families it has none. Then each brane of the pair has half of all copies, and this is more than a third. On
  the grid a chain of mirrors takes the light `v` to the longest of the eight lights, and strings, charges, copies and
  balance stay the same. There the list of the 240 strings is read off. The strings with the charges of one particle
  carry every label once or every pair of labels once. Every other string that feels our forces is the mirror image of
  such a string or does not feel the stack of five. So the copies of the strings are `Pf(Dᵢ)` and `Pf(Dᵢ + Dⱼ)` for the
  steps `Dᵢ` on the five labels, and the sum rule applies. For the anomalies the strings with `(r, s₃)² = 1` are sorted
  by labels: six for each label, two for each pair of labels, as many opposite ones, and twelve that do not feel the
  stack of five. All other strings give nothing. For a light with the charge `uᵢ` on the label `i` the sum is therefore
  `4 ∑ᵢ uᵢ (3 Qᵢ + ∑ⱼ Lᵢⱼ) = 4 N ∑ᵢ uᵢ = 0`. With `s₁` in the place of `s₃` the counts are the same. The numbers from
  three on come from fields with `3m + 4n` families and from one field with five. For three pairs of directions the
  number of families is `∑ᵢ xᵢ yᵢ zᵢ` for three rows of five whole numbers. Each row has the sum zero, and every two of
  them are at right angles. That the number is even is checked with all rows of zeros and ones. For the strings that
  feel too much in one plane the sum over all 240 strings is used:
  `∑ (r, x)(r, y)(r, z)(r, w) = 12 ((x, y)(z, w) + (x, z)(y, w) + (x, w)(y, z))`. For the entries of the strings it is
  read off the list. For a field that balances it gives `∑ (4 tr f_r⁴ − (tr f_r²)²) = 12 (8 tr S² − (tr S)²)`, where `S`
  is the `6 × 6` table with the entries `∑_b (F_ab, F_cb)`. This is at least `4 (tr S)²`, because `tr S²` is at least a
  sixth of `(tr S)²`, and it is positive for a field that is not zero. For one string with the strengths `x ≥ y ≥ z` the
  term is `−4 (x + y + z)(y + z − x)(x + z − y)(x + y − z)`. So for some string `y + z − x` is negative. Other
  directions of the hidden space only change the vectors `F_ab`, and the field still balances. The fields with `4n`
  families are written down as `n` times one table plus another, and one further background in steps of one eighth
  serves for all of them, because on the box the strengths do not depend on `n`. So one way through the list of the
  strings is enough, with the smaller number `6` in the place of `2π` and without the waves along the side `n`. What the
  two reflections do is checked for the two tables and the background. For odd `n` the field differs from the one for
  `n = 1` by an even number of steps, so a move by half a side adds only whole turns. For the multiple of four let the
  label `5` be the one that does not feel the field. Then `D₁ + D₂ = −(D₃ + D₄)`, so the copies on these two pairs of
  labels are opposite numbers. None of them is negative, so both are zero, and the same is true for the other ways to
  sort four labels into two pairs. The sum rule for four tables then says `N = 4 Pf(Dᵢ)` for each of the four labels.
  For the couplings all pairs of a string of a quark pair and a string of an up-type antiquark are read off the list. If
  the two have the same label, their product is not `−1`, and their sum is no string. For the masses let `a`, `b` and
  `c` be the squares of the sizes of the three pairs of entries. The eigenvalues of `M Mᴴ` have the sum `2(a + b + c)`,
  and their products in pairs have the sum `(a + b + c)²`. So for the square roots `x`, `y` and `z` of the eigenvalues
  `(x + y + z)(y + z − x)(x + z − y)(x + y − z) = 0`. The anomalies of our forces are five linear equations for six
  numbers, and they are solved directly.
- **The partner of a group.** For the lock of six the rule for `f` is whole on all allowed charges, symmetric, and takes
  the three charges of carriers to `a`, `b` and `c`. It loses nothing, because these three and one more charge read off
  all four numbers of a list, and it reaches every additive map, because four charges generate all allowed ones. For a
  smaller part of the lock, take an allowed charge outside the group generated by the carriers with a nonzero multiple
  inside it. Its magnetic image would lie outside the group generated by the coroots with a nonzero multiple inside it.
  But if a nonzero multiple of a magnetic charge is `x a + y b + z c`, then its values on `(1, 0, 0, −2)`,
  `(0, 1, 0, 2)` and `(0, 0, 1, 3)`, which every version allows, show that the charge itself is of this form.
- **Like arrows.** The two inequalities add up to `m (x + y) ≤ d (x + y)`. For a difference of three every `aᵣ` is `j`
  and none is `−j`; then `3j = 0`, and `j` generates `ℤ_N`, so `N` divides three, and `N = 1` would make `j = −j`.
- **Three families at three points.** Beside the given basis there are three others, with even spreads as rows, in which
  a table of this kind is again one, with `p` and `v` changed by the conjugate matrix. For a unit vector `p` let `C(p)`
  be the squared absolute value of `∑ₖ ωᵏ |pₖ|²`, `ω = e^{2πi/3}`. It is `1` if `p` has a single entry and `0` if it is
  spread evenly, and its values in the four bases add up to one. For unit vectors `p` and `v`, three times the sum of
  the squared overlaps of all pairs of rows is one plus twice the sum of `C(p) C(v)` over the four bases. If one mass
  dominates, this is nearly three, so in one of the four bases `C(p)` and `C(v)` are both nearly one. There `p` and `v`
  have one large entry each, so the table has one large entry, and the heavy direction is near a corner. The small
  entries of the left-handed and of the right-handed direction bound each other, which turns a first estimate of the
  size of `√e` into one of the size of `e`. For two tables, vectors near two lines have an overlap close to that of the
  lines, and two vectors near the same line are near each other.
- **Each kind at most once.** On `5 + r` places (A) and `F` depend only on the differences `c(k) − c(r + 5 − k)`, which
  are `−1`, `0` or `1`. For `r ≤ 1` the number `F` is one such difference, and for `r = 2, …, 6` the kernel goes through
  at most `3⁵` cases.
- **Two hidden directions.** In the power sums of `x` and `y` the factor of `∑ x_i⁴` in `T` is `(p − 8) u + q m + d`.
  For `p = 4` and `p = 5` two lists with the sum `0`, the square sums `2` and `4` and the fourth-power sums `2` and `4`
  show that it has to vanish, which no choice of signs allows. For `3 + 2` two pairs of lists with the same `X` and `Y`
  and the opposite `Z` give `d = 2u + m`, and Newton's identities for three and for two numbers give the converse.
- **Copies under twisted colour.** Dimensions multiply along `E ⊆ D` (Mathlib's `Module.finrank_mul_finrank`). For the
  equation let `d = det S`: then `d σ(d) σ²(d) = a^{kN}`. If `kN = 3j + 1`, the number `b = d/a^j` has
  `b σ(b) σ²(b) = a`, and if `kN = 3j + 2`, `b = a^{j+1}/d` has. Conversely, for `k = 3j` the scalar `a^j` is a
  solution, and for `N = 3m` the matrix with `m` blocks `(0 0 c; 1 0 0; 0 1 0)`, `c = a^k`: its cube is `c`, and `σ`
  fixes its entries.
- **Whole-number light rays.** Let `X² = D` for a rational matrix `X`, and let `s² = D` in `ℂ`. Then `(1 + X/s)/2` is a
  projection, and its trace is its rank. So `tr X` is a whole number times `s`, and unless it is zero, `D` is the square
  of a rational number. This is applied to `X = ω J` with `D = δ ε`. For the light rays, write a quaternion with units
  `S₁`, `S₂` and coefficients in `E` as `q = x + r y` with rational quaternions `x`, `y`. Its norm is
  `N(x) − a b c d N(y) + 2 r ⟨x, y⟩`. If this vanishes for some `q ≠ 0`, the imaginary part of `x ȳ`, each component
  rescaled, together with the time `a b c N(y)` is a rational light ray. So without such a ray every `q ≠ 0` has an
  inverse, the quaternions form a division algebra of dimension four over `E`, and `4` divides `2 N`. Conversely a light
  ray with `b y² + c z² ≠ 0` gives a solution of `u² + b c w² = −c a` in `E`, and the matrices `S₁ = (0 −bc; 1 0)` and
  `S₂ = (u bcw; w −u)` satisfy the relations; if `b y² + c z² = 0`, the same works with `S₁` and `S₂` interchanged. In
  `x² + y² + 7 z² = 21 t²` the number `7` divides `x`, `y`, `z` and `t`, again and again.
- **The fibre network** is checked by `decide`: the relabelling is an involution and maps each of the 289 pairs
  `(i, j)`, `i, j < 17`, into the list exactly when the pair is in it.
- **Discrete anomalies.** Each statement is linear with fixed moduli, and `omega` decides it. The general form is
  Mathlib's `addOrderOf_dvd_iff_nsmul_eq_zero`.
- **Any finite data.** A product of rationals vanishes exactly when one factor does, and a sum of squares exactly
  when each square does.
- **What a proof can say about rules.** Kleene's recursion theorem gives a program that searches a list of sentences
  "the text `t` does not fit `w`" for one about its own text, and in that case gives a result that fits `w`. If the
  sentences are true it never stops, and no sentence is about its text. A sentence `N(w, L)` contains one such sentence
  for every text of at most `L` letters, so `L` stays below the length of this text. A method that finds shortest texts
  would prove for every `d` that no text with fewer letters gives `d`. Then the lengths of the shortest texts would be
  bounded, but different numbers need different texts. The search goes through all pairs of a text and a number of
  steps. A computable bound on the number of steps would turn it into a proof of `N(w, L)` whenever that is true, for
  lengths without a bound. For each single `L` only finitely many `w` have a rule, and the list leaves these out. In the
  shortest language a text of `k` ones, a zero and `u` means what the program number `k` gives for the text `u`, so a
  text of another language gets longer by `k + 1` letters, where `k` is the number of the program that reads this
  language.
- **Kinds of rule for the masses.** The worlds form a convex set, so it is connected, and a continuous map from it to a
  discrete space is constant. Finitely many counts that do not jump at `x` are all constant near `x`, and then so is the
  mass that they fix. From `U D_a = D_a V` it follows that `U` commutes with `D_a²`, so `U` is diagonal, and `V = U`.
  Along a line of tables the energy is a polynomial of degree four in the step. Its linear part is the real part of the
  trace of the direction times a matrix, which has to vanish where the energy rests. Multiplied by `A` this matrix is a
  self-adjoint one plus `e₂ P Q` plus a multiple of the unit matrix. The trace of `P Q − Q P` is zero, so the multiple
  is real, and `P` and `Q` commute. On an eigenvector of `P` with the eigenvalue `x ≠ 0` the table `Q` is a number `y`,
  and `x` and `y` solve two linear equations, or `y` is zero and `x` solves one. Of three families two have `y = 0` or
  two have `y ≠ 0`, and between these two mass can be moved at no cost in energy. With the determinants the condition
  for three different squares of the masses says that a polynomial of degree two takes three given values at them, and
  there is one. With sums of even powers, the derivative in the direction of one mass `m` is `m` times a polynomial in
  `m²` with fewer than `k` zeros. Three sums of powers fix the polynomial whose zeros are the three squares.
- **Numbers that hold at every energy.** From the change of `A` a part can be taken off that is one common factor, and
  the same for `B`. If the three derivatives are zero, the sizes of the two remaining changes, one of them times `s′`
  and the other times `s`, add up to zero. As `s` and `s′` have the same sign, both changes are zero, and then `Q P` is
  self-adjoint. In the equations of the Standard Model the parts `3/2 (P − Q)` cancel in the change of `C = Aᴴ B`, so
  `C′ = (a + b) C`. For the statement about all steady numbers ask that such a number has the value that it has in a
  given world. Where its derivative is not zero, this is an equation that stays right when the energy changes. So what
  such an equation does not notice, a steady number does not notice either. Look at the moves `A′ = X A, B′ = −Xᴴ B`,
  which leave `C` as it is. The equation does not notice the common factors of `A` and of `B`, since the strengths are
  arbitrary, nor the move along `P − Q`. If it does not notice two moves, it does not notice their bracket either; for
  this the second derivatives are used, and that a function which is zero wherever independent equations hold has a
  derivative there that is made of theirs. In this way the moves along `1, P, Q, P Q, Q P Q, P Q P Q` and `Q P Q P Q`
  follow, and those along all skew-adjoint `X` are turnings of the left-handed pairs. In the basis of the three values
  of the product these moves give every `X`, if the determinant of `P Q − Q P` is not zero. This determinant is made of
  the entries of the two tables by sums and products, and it is not zero at one world with small whole numbers. So
  worlds at which it is not zero lie as close as one likes to every world, and a steady number notices none of these
  moves anywhere. If the two ratios stay the same on a path, `C` changes only by turnings and by a factor, and a steady
  number notices neither. If two or all three of the values of `C Cᴴ` are equal, they stay equal on such a path, and a
  quadratic equation for `C Cᴴ` gives the same. Two worlds without a massless quark need no path between them: moves of
  this kind and turnings lead from `(A, B)` to `(1, Aᴴ B)`, and two products with the same two ratios differ by two
  turnings and a factor. For any number of families `M₁` and `M₂` obey equations `M′ = Y M + M Y + c M` with the same
  `Y` and real `c`, so that their determinants change by factors. The path for four families is written down: `C` is the
  diagonal table with the entries `1, 2, 3, 4`, and the two determinants are `(96 − 75 y²)²` and `(19200 − 16575 y²)²`
  with `y = sin t`.
- **Two Higgs fields, supersymmetry, electrons and neutrinos.** In both theories the equations read
  `A′ = c (3 P + Q) A + a A` and `B′ = c (P + 3 Q) B + b B`. In a world without a massless quark and with a difference
  between matter and antimatter no equation stays right, as the next item says. A steady number whose derivative is not
  zero there would give one, so its derivative is zero in every direction. The three determinants that describe such
  worlds are analytic functions of the tables, and they are not zero at one world whose entries are `0`, `1`, `2`, `i`
  and `1 + i`. So such worlds lie as close as one likes to every other world, and by continuity the derivative is zero
  everywhere. For the electron, the muon and the tau `(1/m_i²)′ = −2 r − 2 a / m_i²`, so the difference of two such
  numbers obeys an equation that contains `a` alone. The derivative of Koide's number is a positive factor times the sum
  over the pairs of `x y (x − y)² (x + y) (x² + y²)`, where `x` and `y` are the square roots of two masses. The equation
  for the neutrinos is solved by `κ_i = exp ∫ (s m_i² + c/2) dt`.
- **Equations that stay right.** Histories with given tables at a given energy exist for a short while, because the
  right-hand sides of the equations have continuous derivatives. So if a system is right at every energy, the derivative
  of `F` along the law is zero at every zero, for the strengths at every energy and for every contribution of the
  leptons. Since the strengths change with the energy and the contribution of the leptons is free, the system does not
  notice the common factor of `A` alone nor that of `B` alone. Write `(X, Y)` for the move `A′ = X A, B′ = Y B`. Take a
  zero without a massless quark at which the determinant of `P Q − Q P` is not zero. With two Higgs fields or with
  supersymmetry the move `(3 P + Q, P + 3 Q)` is left. Its brackets with the two factors give `(3 P, P)` and `(Q, 3 Q)`,
  and repeated brackets of these two give moves with one letter `Q` and up to five letters `P`. Turn the tables so that
  `P` is diagonal. Then the six moves with one `Q`, taken with suitable weights, add up to `(0, (3 + E_k) Q E_k)` apart
  from turnings, where `E_k` keeps the `k`-th family alone: one column of `Q` is left. The bracket of two such moves is
  `6 |Q_kl|²` times `(0, E_l − E_k)`, apart from a turning. If the determinant of `P Q − Q P` is not zero, no `Q_kl`
  with `k ≠ l` is zero. So all moves `(0, D)` with a real diagonal `D` follow, among them `(0, P)`, and with exchanged
  names `(Q, 0)`. Then `(P, 0)` and `(0, Q)` follow, and from `(P − Q, Q − P)` all moves `(X, −Xᴴ)` as in the Standard
  Model. Their brackets with `(P, 0)` give every change of `A` alone, and with exchanged names every change of `B`
  alone. So the derivative of `F` is zero, although it has to be onto `ℝ^m`: this leaves `m = 0`. In the Standard Model
  every change of the two tables is made of a move `(X, −Xᴴ)`, of turnings and of a change of the three values of `C`. A
  common factor of the three values is not noticed, so `m ≤ 2`. That the two ratios have the values of a given world is
  such a system with `m = 2`, because the three values of `C` are different and not zero. For the statement about paths:
  at a zero of `F` a change along which the two ratios rest is not noticed by `F` either. Near a zero such a change
  alters `F` at most by a fixed multiple of `|F|` times the size of the change, because every world close to a zero has
  a zero of `F` at a distance of at most a fixed multiple of `|F|`. By Grönwall's inequality `F` stays zero along the
  path. For the electron, the muon and the tau the number `a` is arbitrary, so `F` does not notice the move along `x`
  nor that along the list of the `x_i³`. These are two different directions if two of the `x_i` are different and
  positive, so then `m + 2 ≤ N`.
- **Equations that tie the groups together.** As in the item before, the derivative of `F` along the law is zero at
  every zero, and with two changes `F` does not notice their bracket. Let `v` be a change of the group that is left out.
  Then `F` notices neither `v` nor the law `X`, so it notices none of the derivatives of `X` in the direction `v`. The
  law is a polynomial, so `F` does not notice the change `X(x + v)` either, which the law gives for another choice of
  this group. All these changes are compared with each other. If `y` is left out, `Σ y_i²` and `Σ y_i⁴` can be chosen
  independently. This shows that `F` does not notice a change of `λ` alone, nor the common growth of `A` and `B`. The
  bracket of this growth with the rest of the law separates the parts of first and third power in `A` and `B`. So `F`
  notices neither the move along `P − Q` nor the growth of `A` alone taken together with the change of the strengths by
  their law. Their brackets give all moves `(X, −Xᴴ)` as in the item before, among them `(1, −1)`. So `F` does not
  notice the growth of `A` alone either, and with it not the change of the strengths by their law. Of the tables only
  the two ratios are left and of the strengths only two numbers, so `m ≤ 4`. If `g` is left out, the parts of the law
  with `g₀²`, `g₁²`, `g₂²` and with the fourth powers show that `F` does not notice `λ`, nor the growth of `A` alone, of
  `B` alone and of `y` alone, and the brackets with the last one separate the change of the `y_i` by their cubes. Two
  ratios and one combination of the `y_i` are left, so `m ≤ 3`. If `(A, B)` is left out, `F` does not notice any change
  of the tables, and with `tr P` and `tr P²` chosen freely it does not notice `λ` nor the growth of `y`. Again the cubes
  separate, and then `F` does not notice the change of the strengths by their law either. One combination of the `y_i`
  and two numbers made of the strengths are left, so `m ≤ 3`. If the equations are right for two lists that differ in
  `b_i` alone, `F` does not notice a change of `g_i` alone. With this for all three strengths the case without `g`
  applies. In all cases a change along which the five functions rest is not noticed, and this gives `m ≤ 5` for single
  equations and, with the argument for paths of the item before, the statement about paths. For the sixth function,
  `log |det C|` changes by `6 T − 33/10 g₀² − 27/2 g₁² − 48 g₂²`, the logarithm of `|1/y₀² − 1/y₁²|` by
  `−2 (T − 9/4 g₀² − 9/4 g₁²)` and that of `g_i` by `b_i g_i²`. To see that it does not follow the five, double the
  table of the up-type quarks: the five functions stay as they are, and the sixth grows by `3 log 2`. Doubling all
  `y_i`, or `g₀` alone, changes it as well.
- **Rules that only multiply.** That every point like ours has masses and a mixing is the singular value decomposition,
  taken here from the theorem that every Hermitian table is diagonal after a unitary turning. The formula of C. Jarlskog
  `det (P Q − Q P) = 2i · ∏ (u_i² − u_k²) · ∏ (d_i² − d_k²) · Im (V₀₀ V₁₁ V₀₁* V₁₀*)`, with the pairs 01, 12, 20 in both
  products, shows that the masses of each kind are different and that no entry of `V` is zero. Instead of the point one
  then follows the longer list of `U, U′, R, R′, u, d, y, g, λ`. With `H = V diag(d²) Vᴴ` its law is
  `u_i′ = (3/2 (u_i² − H_ii) + …) u_i` and `U′ = U X` with `X_ik = 3/2 · (u_i² + u_k²)/(u_i² − u_k²) · H_ik` for `i ≠ k`
  and zeros on the diagonal, and in the same way for the other kind, where the dots stand for the part that is common to
  all masses of a kind. It has a solution for every start (Picard and Lindelöf), the tables stay unitary, and the
  solution gives a curve in `M` that obeys the law of change. So the rate at which the logarithm of the product changes
  is known, and it is zero at every point of `W` near by that obeys the rule. First `y` is changed along the rule. The
  rate of `λ` contains the fourth powers of the `y_i`, and nothing else can balance the largest of them, so `λ` has the
  exponent zero. Where `λ` itself is zero, a product with another exponent would be zero, and the rule would keep `λ` at
  zero, but the change of `λ` there depends on `y`. Next one mass is changed at a time. The fractions
  `(u_i² + u_k²)/(u_i² − u_k²)` have their poles at different places, so their coefficients vanish, and the same is done
  with the squares of `y` and of `g`. This leaves only zeros for the exponents of `u`, `d`, `y` and `g`, as long as the
  `y_i` are different and `19/6 · g₁² ≠ 7 · g₂²`. With exponents `w_ij` of the `|V_ij|` alone, the rate is zero for all
  masses only if `w_ij/|V_ij|² − w_kj/|V_kj|²` is the same for all columns `j`. This holds all along the history. Its
  change gives `w_ij/|V_ij|⁴ + w_kj/|V_kj|⁴ = 0` for every two rows `i ≠ k`, and with three rows all `w_ij` are zero.
  For the two exceptions: `y_i²/y_k² − 1` changes at the rate `3 y_i²` times itself, and `42/g₁² − 19/g₂²` does not
  change.
- **What a rule can fix, and basic numbers.** Let `S` be the set of the lists `(U, U′, R, R′, u, d, y, g, λ)` of the
  item before whose point lies in `W` and obeys the rule. Histories of lists in `S` stay in `S` for a short time. So if
  a quantity vanishes on `S`, its rate vanishes there as well. Let the rule not name the mixing. Then `S` contains with
  every list also those in which two neighbouring rows of `V` are turned into each other by a small angle, with any
  phase. From this follows the rule of rectangles: if `c + Σ |V_ij|² M_ij` vanishes for all of these, then `M_ij − M_kj`
  is the same for all columns `j`, because the three numbers `V_ij* V_kj` are the sides of a triangle that is not flat.
  First the exponents `w_ij` of the `|V_ij|`: the product keeps its value under these turnings, so
  `w_ij/|V_ij|² − w_kj/|V_kj|²` is the same for all columns `j` if `i` and `k` are neighbours, and this must remain so
  under further turnings, which leaves only `w = 0`. Next, `λ` is not zero on all of `S`: otherwise its rate would
  vanish on `S` and the rate of this rate as well, and the latter contains the mixing with a factor that is not zero,
  against the rule of rectangles. Where `λ ≠ 0`, the rate of the product vanishes. With the exponents `p_i` of the `u_i`
  and `q_j` of the `d_j` the rule of rectangles gives `(p_i − p_k)(d_j² − d_l²) + (q_j − q_l)(u_i² − u_k²) = 0`. So a
  weighted sum of the `u_i²` vanishes on `S` whose weights are the differences of the `p_i`, and its rate shows that
  these differences are zero; likewise for the `q_j`. Now the rate of the product no longer contains the mixing, but the
  rate of this rate does, through `λ` and through the part that is common to all masses. This gives the exponent zero
  for `λ` and the sum zero for the exponents of all nine masses. Two rates further on one finds `p = q` and
  `Σ e_k y_k² = 0` for the exponents `e_k` of the `y_k`, then `Σ e_k y_k⁴ = Σ e_k y_k⁶ = 0`, and so `e = 0` because the
  `y_k` are different. Hence `p = q = 0`. The same three steps with the numbers `b_i g_i²` leave no exponent for the
  strengths. If the rule names the mixing alone, then `u`, `d`, `y`, `g` and `λ` can be changed at will, so they have no
  exponents, and the rest is as in the item before. For the basic numbers: if `m < n`, there are exponents `s_i`, not
  all zero, with `Σ s_i e_ik = 0` for all `k`. Then `∏ v_i^(s_i) = ∏ c_i^(s_i)` whenever the `v_i` are powers of basic
  numbers as in the rule, so the rule fixes a product. In one single world `Σ s_i b_i g_i²` is the rate of
  `Σ s_i log g_i`, and the rate of `Σ s_i (b_i g_i²)^n` is `2n Σ s_i (b_i g_i²)^(n+1)`. So three sums of powers vanish,
  and three different numbers that are not zero allow this only for `s = 0`.
- **Drifting mass ratios.** The numbers of a world at one energy determine its history near this energy, because the
  right-hand side of the law is made of sums and products. So near `t₀` the given curve is the one in which the turnings
  `U, U′, R, R′` and the masses move as in the items before, and since the tables determine the masses, `u` and `d` are
  those masses. Hence each of the twelve numbers `m_i` has `m_i′ = p_i m_i`, where its pace `p_i` is a sum of products
  of the numbers of the world, or a quotient of two such sums for the Z and the Higgs particle. Then
  `(m_i/m_k)′ = (p_i − p_k) · m_i/m_k`. In the given ranges the paces have one order: Higgs, bottom, up, charm, strange,
  down, top, W, Z, zero, electron, muon, tau. For neighbours of one kind the order comes from the term `3/2 · m²` and
  from the mixing: for example the up quark has a lower pace than the charm quark because `u₀²` is smaller than `u₁²` by
  more than `|V₁₂|² d₂²`, and the strange quark has a lower one than the down quark because `|V₂₁|` is larger than
  `|V₂₀|`. For the rule: through the world runs a history that stays in `W` for a while. The rule is true along it, so
  the quotient would have the value `K` all along and its derivative would be zero.
- **Masses as the zeros of a function.** The wave comes back to its value exactly if `exp(2πi k) = 1`. In the flat space
  take `k_n = v + n (w − v)`. Then `|k_n|² = |v|² + 2 n ⟨v, w − v⟩ + n² |w − v|²` is larger for `n = 1` than for
  `n = 0`, so it rises with every further step, and `|k_n|` is at most `|v| + n (|v| + |w|)`. For `n = 2, …, 16` this
  stays below `0.511 + 16 · 106.171 = 1699.247`. All swaps of two things are conjugate, so a homomorphism into a
  commutative group has one value on all of them, and the square of this value is 1. And for three numbers with the sum
  6, `r₀² + r₁² + r₂² = 36 − 2 (r₀ r₁ + r₀ r₂ + r₁ r₂)`.
- **The infinite unit ball.** Along the great circle `cos t · x + sin t · y` the expected mass is
  `cos² t · m(x) + 2 cos t sin t · Re ⟨y, M x⟩ + sin² t · m(y)`, so its slope at `t = 0` is `2 Re ⟨y, M x⟩`. If this is
  zero for all `y` at right angles to `x`, then `M x − m(x) x` is at right angles to a dense set and hence zero. For a
  given list the operator multiplies the number at place `k` by the mass at place `k`, on all lists for which the result
  has a finite sum of squares; that it is its own adjoint is checked place by place. For the special directions let `R`
  be the mirror that leaves `W` in place and changes the sign of everything at right angles to it. It changes no
  expected mass, so it commutes with `M`. Hence a state `x` with `M x = m x` falls into `w = (x + R x)/2` in `W` and
  `z = (x − R x)/2` at right angles to `W`, both with the mass `m`. States with different masses are at right angles, so
  in `W` there are at most `k` masses. Let now `z` be at right angles to `W`. The mirror that leaves `W` and `z` in
  place puts `M z` into the space of both, and `R` puts it at right angles to `W`, so `M z` is a multiple of `z`. If two
  such states had different masses, their sum would not go into a multiple of itself. So outside `W` there is one mass
  only. For the waves one writes out the square of `x_i ∂_j − x_j ∂_i`, adds up, and uses Euler's rule
  `Σ x_i ∂_i P = l P` twice. On a great circle one measures the angle from a point at which the wave is not zero; up to
  a factor that is not zero at the zeros, the wave is then a polynomial of degree at most `l` in the cotangent of this
  angle, so it has at most `l` zeros. The example is the real part of `(x₀ + i x₁)^l`, which is `r^l cos(l φ)` and so is
  zero on `l` lines through the centre of the plane. The function `1/Γ` has a derivative everywhere and is zero exactly
  at `0, −1, −2, …` (Mathlib).
- **Two heights on one ball, and a ball that gains directions.** For every list of states at right angles to each other
  there is an exchange that leaves all of them in place: one continues the list to a full one and replaces all
  coordinates by their complex conjugates. If the table of a height in a list that spans its special directions has real
  entries, this exchange keeps the height, because outside the special directions the height depends on the length only.
  Now take a list of states with definite values of the second height. Each of them may still be multiplied by a number
  of size one. If the first height has only one special direction, these factors make all its parts along the list real.
  If both heights together have only two special directions, the table of the first height has one entry beside the
  diagonal and its complex conjugate, and one factor makes it real. In the example the first height has the states `e₀`
  and `e₁` with the values `1` and `4`, and the second is `|⟨f, x⟩|² + |⟨g, x⟩|²` with `f = (1, 1, 1)` and
  `g = (1, i, −1−i)`. An exchange that keeps the first height multiplies `e₀` and `e₁` by numbers of size one. If it
  kept the second height too, the product `⟨e₀, M₂ e₁⟩ ⟨e₁, M₂² e₀⟩` would be real, but it is `7 + i`. For the ball that
  gains directions take the new states with the values `λ₁, …, λ_{k+m}` and the old ones with the values `μ_k, …, μ_n`.
  They span `k + m` and `n − k + 1` directions, together one more than the ball has, so some state belongs to both. Its
  expected value is at least `λ_{k+m}` and at most `μ_k`. The other inequality is proved in the same way. The wave is
  `n x₁² − (x₁² + … + x_n²)`.
- **What the law of change leaves open.** The change of the numbers is a polynomial in these numbers. So there is one
  solution through every starting point, and two solutions that agree at one point agree near it. The points at which
  they agree form a set that is open and closed in the interval. The equations do not contain the energy, which gives
  the third result. In the ratio of two masses the terms with the strengths and the sum over all masses drop out. What
  is left of the change of its logarithm is `(3/2)(m_i² − m_k²)` for two of the electron, the muon and the tau, and for
  quarks the expression whose size `C` bounds. The mean value theorem does the rest.
- **Whether zooming brings the same numbers back.** A function that never falls and has the same value at both ends is
  constant in between, so its change is zero. For `b_i g_i²` the change is `2 b_i² g_i⁴`. Where all strengths are zero,
  the change of `S` is `9 |AA* − BB*|² + 3 Σ y_i⁴ + 2 S²`, where `|M|²` is the sum of the squares of the sizes of the
  entries of `M`. So `S = 0`, and all masses are zero. Then the change of the Higgs field's own number `h` is `12 h²`,
  and `h = 0`.
- **One neutrino without a mass and a rare decay of nuclei.** A product of tables that goes through two partners has a
  rank of two at most. So its determinant is zero, and since that of `U` is not, one of the masses is zero. It is not
  the second one, because its square is larger than that of the first. In `(U D Uᵀ)₁₁ = Σ_k m_k U₁ₖ²` two terms are
  left, with the sizes `m_k |U₁ₖ|²`, and the rest is bounds for square roots. For the second result, two complex numbers
  of the sizes `p` and `q` can have a sum of the size `t` exactly if `|p − q| ≤ t ≤ p + q`, by the intermediate value
  theorem. Used twice, this gives the three phases, and a unitary matrix with the wanted first row is written down.
- **One and the same rule at every tick.** Let first `c_k = 0` for `|k| > r`, and let `N > n + r`. With the `N`-th roots
  of one one finds `v* T_n v = Σ_m w_m f(2πm/N)` with `w_m = |Σ_j v_j e^(2πijm/N)|²/N`, because the powers of such a
  root add up to zero over a full turn. These weights add up to the square of the length of `v`. So the expected mass is
  an average of values of `f`. For ties that fade without an end one lets `r` grow. So all eigenvalues lie between the
  bounds of `f`, and the values of `f` form one closed stretch, because `f` is continuous and periodic. For the wave
  `v_j = e^(−ijs)` the difference between `T_n v` and `f(s) v` is at each place at most as large as the ties that reach
  beyond the two ends. Written with a full list of eigenvectors, this gives an eigenvalue near `f(s)`. Special ticks:
  the states that are zero at all ticks in `S` span `n − k` directions, and for them `A` has the same expected masses as
  `T_n`. If more than `k` eigenvalues were above `hi`, one of these states would also be a sum of eigenvectors for them,
  and its expected mass would be above `hi` and not above it. For the beads one uses
  `sin((j + 1)x) + sin((j − 1)x) = 2 cos x · sin(jx)`, and a table with `n` rows has no more than `n` different
  eigenvalues. The quotient is the square of `sin(ky)/sin y`, a polynomial in `cos y` that has the value `k` at `y = 0`.
  Ties that never fade: `c_k = Σ_l m_l e^(2πikl/p)`. The wave `e^(2πijl/p)` goes into `n m_l` times itself, up to a rest
  in which every other wave gives at most `p |m_l'|`, because its turns add up to zero over `p` ticks. In the other
  direction one writes `T_n v = E v` with the `p` sums `Σ_j v_j e^(−2πijl/p)` and looks at the largest of them. For own
  values and for the ladder one counts directions as for the special ticks: the expected mass of `v` is that in the
  table `T_n` plus an average of the own values, or that of the state `(d_j v_j)` in the table `T_n`. The ratio 1.72 for
  ties `1/k^a` comes from tables with 400 and 1600 rows for ten values of `a` and for the limit `a → 0`, where the ratio
  is largest.
- **A polynomial that builds itself.** The determinant of `x − J_n` is expanded along the last row, where only two
  entries are not zero. This gives the rule for `P_n`. A vector `v` with `J_n v = E v` is fixed by its first entry,
  because every row gives the next entry from the two before. So there are no two independent vectors for the same `E`,
  and all `n` eigenvalues are different. If `P_n` and `P_{n+1}` had a common zero, all earlier polynomials would be zero
  there too, but `P_0 = 1`. Together with the counting of directions in `SMAnchor.new_masses_sit_between_the_old` this
  gives the strict alternation. An eigenvector of `J_{n+1}`, continued by zeros, fails to be one of the larger table at
  one place only, by at most `|b_n|` times its length. For the special first step the same is done with the vector
  `1, A^(−1), A^(−2), …`, which fails only at its last place. For a list of different numbers `m_j`, take the table with
  these numbers on its diagonal and the vectors with the entries `m_j^k` for `k = 0, 1, …`. The first `n` of them are
  independent (Vandermonde's determinant), and the table turns each into the next. Made perpendicular one after the
  other (Gram–Schmidt), they give a basis in which the table ties only neighbours, and no tie is zero. In the simplest
  case two masses are equal exactly if `k/(n + 1) = j/(l + 1)`, because the cosine takes no value twice on half a turn.
  The product of the masses is the value of the polynomial at zero, up to the sign, and the rule for the polynomials
  gives `n + 1` for it.
- **Primes in the simplest growing ball.** Let `N = n + 1`. The fractions `k/N` with `1 ≤ k < N` are sorted by their
  lowest denominators. These are the divisors of `N` above 1, and the fractions with a given lowest denominator `d` are
  the same for every `N` that `d` divides. So the product `N` of all masses becomes a product over the divisors of `N`.
  The rule "`p` for a power of the prime `p`, and 1 otherwise" has the same property
  (`ArithmeticFunction.vonMangoldt_sum` in Mathlib, for the logarithms). So the two agree, one number after the other. A
  mass with the lowest denominator `N` is one of `J_l` exactly if `N` divides `l + 1`, because the cosine takes no value
  twice on half a turn. For the gaps, Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) is used `k` times,
  each time for the prime found before.
- **Primes as clocks.** If the hands of 2 and 3 agree, `t/2 − t/3 = t/6` is a whole number, and so `t` is one. If the
  hand of `p` agrees with that of 2 as well, `(p − 2) t` is a multiple of `2p`. So `p` divides `2t`, and therefore `t`.
  A number that each of these prime numbers divides is a multiple of their product. For the ball, a mass of `p` is there
  after `l` steps exactly if `p` divides `l + 1`. For `M ≤ N` the number `M#` divides `N#`, and for `M > N` the ratio is
  at most 1. No whole number lies between 206.7 and 206.8. If `k log p = l log q`, then `p^k = q^l`, and for `k > 0` the
  prime number `p` would divide `q`. The number of `k ≥ 1` for which `p^k` divides `n` is the exponent of `p` in `n`,
  and `log n` is the sum of these exponents times `log p`.
- **A clock for every whole number, and shuffles.** The map `d ↦ n/d` permutes the divisors of `n`, so
  `Σ log d = Σ log (n/d)`, and `log d + log (n/d) = log n`. Adding the two sums gives the number of divisors times
  `log n`. A permutation satisfies `σ^k = 1` exactly if its order divides `k`, and its order is the least common
  multiple of the lengths of its cycles. Both facts are in Mathlib, and so is the product of swaps. If `f(M)` divides
  `f(N)`, the ratio is a whole number, and no whole number lies between 206.7 and 206.8. If `f(N)` divides `f(M)`, the
  ratio is at most 1. For the fractions both bounds are multiplied by `100000 b`. For each `b` from 1 to 81 no multiple
  of 100000 lies strictly between `20676826 b` and `20676830 b`.
- **The saving at whole ticks, and the cost of a wire.** The map `m ↦ n/m` permutes the divisors of `n`, so the saving
  is `Σ_{d | n} (n/d) · Λ(d)`. Mathlib has `Σ_{d | n} Λ(d) = log n`. Each `n/d` is at least 1, which gives the lower
  bound. `Λ(1) = 0`, and for `d ≥ 2` the quotient `n/d` is at most `n/2`, which gives the upper bound; in the same way
  `1/√d ≤ 1/√2`. If `Λ(d)` is not zero, `d` is a power of a prime number, and if it divides a squarefree number it is
  that prime number itself; then `Λ(p) = log p` and `n/p` is exact. The whole number whose logarithm is the saving is
  the product, over the divisors `m` of `n` for which `n/m` is a power of a prime number, of the `m`-th power of that
  prime number. For the statement on one distance, `log r₁ ≥ log 2 > 0` gives `log r₂ > 206.7 · log 2 > log 2^206`. The
  integral of `e^x` from `a` to `b` is `e^b − e^a`, and `e^(log m) = m`. For the free whole numbers `r` is 2 three
  times; take a whole distance `D` above `1/ε` and above `1/(ρ₁ ε)`, then `d₂ = ⌈ρ₁ D⌉` and `d₃ = ⌈ρ₂ d₂⌉`. The two
  ratios are then at least the wanted ones and above them by less than `1/D` and `1/d₂`, and `d₂ ≥ ρ₁ D > 1/ε`. For the
  table of three copies, trace and determinant are the sum and the product of the characteristic values, which is in
  Mathlib, and for positive `s`, `t`, `u`, `v ≥ s u` and `w ≥ t v` one has `s t² u v w ≤ t² v² w ≤ w³ ≤ (u + v + w)³`;
  `206.7 · 16.8²` is above 58,339 and `16.8 · 206.7²` above 717,778.
- **Which numbers can trade places.** A relabelling that keeps divisibility is one to one, because two numbers with the
  same image divide each other, and a one-to-one map of the numbers 1 to `N` into themselves reaches each of them. So 1,
  the number that divides all others, goes to 1. The multiples of `a` up to `N` go to the multiples of `f(a)`, so `a`
  and `f(a)` have equally many, and a number `a` with `a² ≤ N` is the only one with `⌊N/a⌋` multiples. A prime number is
  a number other than 1 that only 1 and itself divide, which the relabelling keeps. If all prime factors of `n` stay in
  place, induction shows that all proper divisors of `n` stay in place and that `f(n)` has the same proper divisors;
  then `n` and `f(n)` have the same smallest prime factor and the same largest proper divisor, and a number is the
  product of these two. For a prime number `p` with `p² > N` and `m · p ≤ N`, the number `m` is below `p`, stays in
  place, and is coprime to `p` and to `f(p)`; the number that goes to `m · f(p)` is divisible by `m` and by `p` and
  divides `m · p`. The shuffle of two prime numbers `p` and `q` sends `m · p` to `m · q` and back and is checked case by
  case. For the savings, `a · log q = b · log p` with prime numbers `p` and `q` and `b` at least 1 gives `q = p` and
  `a = b`, because `q^a = p^b`. Applied to the pairs `m`, `2m` this fixes every `m` with `2m ≤ N`, and every other
  `n ≥ 2` is `m · p` with such an `m`, where the image `m · p^i` is at most `N` only for `i = 1`. Doubling puts a zero
  at the units place of the list of binary digits. If `m` divides `n` and `m ≠ n`, then `n ≥ 2m`, which has at least one
  binary digit more than `m`. The digits of `exchangeDigits i j n` are computed with Lean's lemmas on the digits of an
  exclusive or, and in the statement on exchanged digits the image of `2^i` is `2^j`, while the image of `3 · 2^i` is
  shown to have a one at the place `j` and a one at a lower place (it is `2^j + 2^(i+1)` or `2^j + 2^i`). For the
  counterexample the aligned pairs among the numbers 1 to 4 are gone through: 1, 2 and 1, 4 and 2, 4 for the prime
  number 2, and 1, 3 for the prime number 3.
- **Whole-number masses, and families that trade places.** The ranges are multiplied out to inequalities between whole
  numbers. In the first half the number of the electron is at least 82, since each smaller number is tried, and then the
  inequalities give at least 16,955 for the muon and 285,101 for the tau. In the second half each number below 1,463 for
  the muon is tried, by a computation in Lean's kernel, and 1,463 gives at least 302,502 for the electron. A table that
  no shuffle changes has one entry `d` on the diagonal and one entry `b` elsewhere, as swaps of two indices show. It
  sends `v` to `(d − b) v + b (Σ v_i) (1, …, 1)`. So it multiplies lists with sum zero by `d − b`, and for a
  characteristic vector whose sum is not zero, adding up the entries gives the value `d − b + k b`, where `k` is the
  number of copies. `Yᴴ Y` has the property if `Y` has it, by a change of the index of summation. For one swap the claim
  is checked entry by entry, and the table for three given values is written down; it is symmetric, so the table of
  squared masses applies it twice. Every vector is a combination of the three characteristic vectors, and if its value
  were none of the three, all three coefficients would be zero.
- **A ball without a favourite.** In a basis of eigenvectors of `T_n` the table `x − T_{n+1}` has entries only on its
  diagonal and in its last row and column. If `x` is no eigenvalue of `T_n`, its determinant is
  `P_n(x) (x − a − Σ_j g/(x − m_j))`, and here `P_n(x) Σ_j 1/(x − m_j)` is the slope of `P_n`. Two polynomials that
  agree at all but finitely many places are equal. So each step turns `P_n` into `(x − a) P_n − g P_n'`, and for `a = 0`
  and `g = 1` this is the step by which Mathlib defines Hermite's polynomials. For the example one needs that the last
  direction has the share `1/n` in every eigenvector of `J_n` with the length 1. Every row of `J_n v = E v` gives one
  entry from the two before, and with this the sums of the first squares can be written down in closed form. For the
  balance, `He_n'' − x He_n' + n He_n = 0` is read at a zero: there the bend divided by the slope is the zero itself,
  and it is also twice the sum of the inverse distances to the other zeros. Subtracting the balances of two neighbours
  bounds the gap above a mass by three times the distance to any mass below it. This gives the last statement.
- **How high the powers of an energy have to be.** Suppose that only some of the numbers change along a line, and that
  any two of these, or one of them twice, have more weight together than the energy allows. Then each term of the energy
  contains at most one of them, and only to the first power, so the energy is straight along the line. With at most
  tenth powers this is so for `tr P³` alone, because `6 + 6 > 10`. With the determinant and at most seventh powers it is
  so for `tr P²` and `tr P³` together, because `4 + 4 > 7`. If `tr P` stays the same and `tr P³` changes `3/2 · tr P`
  times as much as `tr P²`, the product of the three squares stays the same as well. Three different numbers can be
  moved in such a way, because the derivatives of the sums of their first three powers are independent (Vandermonde's
  determinant), and so the sums take all values nearby. For the mixing let `x` and `y` be the squares of the masses. The
  squares of the sizes of the mixing are changed by `s v_a w_b` with `v = (x₁ − x₂, x₂ − x₀, x₀ − x₁)` and `w` made in
  the same way from `y`. Then `tr PQ`, `tr P²Q` and `tr PQ²` stay the same, and only `tr P²Q²` changes. Such a mixing
  exists for small `s`. The products of the entries of two rows form a triangle that closes. Where matter and antimatter
  differ it is not flat, so there is a triangle for all lengths of the sides nearby. The third row is fixed by the first
  two and by the determinant. The weight `8 + 8` is more than 14, so the energy is straight along this line, up to the
  terms with the fifteenth number. Its weight is 12. For an energy that treats matter and antimatter alike one takes the
  mean of its values at a world and at its mirror image. In this mean a term survives only if it contains an even number
  of those factors that change their sign, and with the fifteenth number two of them have at least the weight `12 + 3`.
  So these terms drop out. In the other direction the energy is the sum of the squares of some of the numbers, each
  minus its wanted value. The first three traces fix the squares of the masses, because these are the zeros of a
  polynomial of degree three. The first two traces and the determinant fix them as well. And the four mixed traces
  together with the sums of the rows and columns fix the squares of the sizes of the mixing, again by Vandermonde's
  determinant.
- **How simple a function can be whose zeros are the masses.** The first coefficient of `p` has at least the size one,
  so Cauchy's bound gives `|x| < 1 + H`. The polynomial with the coefficients in the reverse order has the zero `1/y`,
  and so `1/|y| < 1 + H`. For degree three one has `c = a (xy + xz + yz)` and `d = −a xyz`, and therefore
  `|c|³ = |a| d² |xy + xz + yz|³ / (xyz)²`. Here `|a|` and `|d|` are at least one. The last factor is at least
  `206.7 · 3477 · (1 − 1/3477 − 1/206.7)³`, which is more than `89³`. For the squares of the masses it is at least
  `(206.7 · 3477)²`, which is more than `7999³`. For the energy `6 m₁² m₂² m₃² = c₁³ − 3 c₁ c₂ + 2 c₃` is a whole number
  and positive, so it is at least one. With the two ratios it follows that `m₃⁶` is at least `3477² · 16.8² / 6`, and
  the three traces are larger than `m₃²`, `m₃⁴` and `m₃⁶`. For the last statement let `q` be the polynomial with the
  zeros `x_i` and the first coefficient one. Let `p_N` have the coefficients of `N q`, each rounded down to a whole
  number. For every `t` the values `p_N(t)/N` approach `q(t)`. Choose `δ > 0` smaller than `ε` and than half of each gap
  between two of the `x_i`. Then `q` has different signs at `x_i − δ` and `x_i + δ`. For large `N` the same is true for
  `p_N`, and so `p_N` has a zero in between.
- **In how many dimensions the charges of quarks and leptons cancel.** Let `r = m + 1 ≥ 4` and take `y = 0`. If `r` is
  even, `S_r(1, −1, 0; 1) − S_r(1, −1, 0; 0) − S_r(0, 0, 0; 1) = n₀ (2·2^r − 8)`. If `r` is odd,
  `S_r(1, 1, −2; 1) − S_r(1, 1, −2; 0) = n₀ (4·2^r − 5 − 3^r)`. Both factors are not zero for `r ≥ 4`, so `n₀ = 0`, and
  then `S_r(t; 0)` gives `n₁ + n₂ = 0`. Now let `y = 1`. The coefficient of `x²` in `S_r(x, −x, 0; 0)` and that of `x³`
  in `S_r(x, x, −2x; 0)` show that `n₁ (Y₁^(r−2) − Y₂^(r−2)) = 0` and `n₁ (Y₁^(r−3) − Y₂^(r−3)) = 0`. One of the two
  exponents is odd, so `n₁ = 0` or `Y₁ = Y₂`. The coefficient of `x²` in `S_r(0, 0, 0; x)` gives `n₃ Y₃^(r−2) = 0`. If
  `r` is even, the coefficient of `x^r` gives `2 n₃ = 0` as well, so `Y₃ = 0` helps only for odd `r`, that is for even
  `m`. And `S_r(0, 0, 0; 0)` gives the last condition. For `m = 1` and `m = 2` three and four mixes give all equations.
  For hypercharge alone one has `6^r > 6 + 3·4^r + 3·2^r + 2·3^r` for `r ≥ 4`. For the sizes of charge the numbers
  `cᵢ aᵢ` solve equations with the powers of `aᵢ²`, and Vandermonde's determinant is not zero. With one more size there
  are more unknown numbers than equations, and the fractions are multiplied by a common denominator.
- **The D3 count.** Multiplying by `8K` turns `n_{D3} = m` into `8Km + 180 = 96K + 5K²`, so `K ∣ 180`, and the 180
  cases are checked by `omega`. For `N` families at fixed `K`, `n_{D3} ≥ 0` bounds `N`, and the cases are checked. Of
  the six values of `K` that allow `N = 3`, five allow a second `N` as well.
- **Norm forms.** Modulo 9, `a² + b²` takes only the values `0, 1, 2, 4, 5, 7, 8`, and modulo 8, `a² + ab + b²` only
  `0, 1, 3, 4, 5, 7` (`decide` in `ZMod`); the representations are explicit, and `interval_cases` runs through `1` to
  `5`.
- **Wilson weights.** `cos(πn/3)` depends only on `n mod 6`, which gives the four Fourier coefficients of a Wilson
  weight. A Wilson weight has `w(0)w(3) = w(1)w(2)`, while with `x = e^{b/2}` the transform has
  `ŵ(0)ŵ(3) − ŵ(1)ŵ(2) = −3(x − 1/x)(x + 1/x − 2)`; this vanishes only at `x = 1`, where `ŵ(1) = 0` while `ŵ(0) = 6`,
  so no multiple of a Wilson weight matches.
- **Summable weights.** A summable function tends to `0` along the cofinite filter (Mathlib's
  `Summable.tendsto_cofinite_zero`), so it takes no nonzero value infinitely often. A conjugacy class, or an orbit of
  configurations under simultaneous conjugation, on which the weight is constant is therefore finite or has weight `0`;
  the orbit of a configuration maps onto the conjugacy class of each of its links. Conversely, with finitely many links
  the orbit lies in the product of the links' conjugacy classes, so it is finite when they are, and its indicator is
  summable and invariant. For centrality, `x ↦ x g x⁻¹` is continuous, so it maps the closure of a dense set, the whole
  group, into the closure of a finite set, the set itself; the points it sends to `g` then form a set that is open and
  closed and contains `1`, hence everything in a connected group. For discontinuity, let `f` be summable on a dense set
  `S`. If it were continuous at `s` with `f s ≠ 0`, an open set of `S` around `s` would lie in the finite set where
  `|f| > |f s| / 2`; it is cut out by an open set of the whole space, which density makes finite, and a finite nonempty
  open set in a space with closed points has an isolated point, open and closed, which connectedness and a second point
  forbid. The covariance of `u ↦ pu` is checked by `group`; for a single-link update, `a = u, b = 1` and
  `a = 1, b = u⁻¹` at the identity give `φ u = u (φ 1) = (φ 1) u`. For the weak links, a matrix commuting with a
  non-scalar 2×2 matrix `M` is `a + bM`, solved entry by entry; an element with finitely many conjugates has
  `xⁱ g x⁻ⁱ = xʲ g x⁻ʲ` for some `i < j`, so it commutes with `x^{j−i}`. Cayley–Hamilton gives
  `tr(M^{n+2}) = tr M · tr(M^{n+1}) − tr(Mⁿ)` for determinant `1`. For `A = eisHalfA ω`, of trace `7/4`, take `q = 4`,
  and for `B = eisHalfB ω`, of trace `3/2`, take `q = 2`: then `uₙ = 4ⁿ tr(Aⁿ)` and `vₙ = 2ⁿ tr(Bⁿ)` satisfy
  `u_{n+2} = 7u_{n+1} − 16uₙ` and `v_{n+2} = 3v_{n+1} − 4vₙ` and are odd for `n ≥ 1`; a power `c • 1` would have
  `c² = 1`, and `(2qⁿ)²` would equal the square of that odd number, which is `1` modulo `4`. For the colour links, a
  positive power of `A` or `B` also has trace other than `2`, since `2qⁿ` is even, so it fixes no nonzero vector; a 3×3
  matrix that commutes with it placed in one corner is therefore block diagonal, and one that commutes with powers of
  both matrices in both corners has two overlapping 2×2 blocks that are scalar by the weak argument, so it is scalar.
- **Density and finite averages.** If `uⁿ = 1` with `n > 0`, then `u`, `u⁻¹` and their sum are algebraic integers, and a
  rational algebraic integer is an integer; and a point of the circle without finite order has dense powers (Mathlib's
  `AddCircle.denseRange_zsmul_iff`). The phase `(4 + ω)/(3 − ω) = (15 + 7ω)/13` and its inverse have the sum `23/13`,
  the point `(5 + 12i)/13` and its inverse the sum `10/13`. Every matrix of `SU(2)` is `[[p c, −q̄ s], [q s, p̄ c]]`
  with two phases `p`, `q` and a point `c + is` of the circle; every matrix of `SU(3)` is a product of three matrices of
  `SU(2)` placed in the bottom-right, the top-left and again the bottom-right corner: the inverses of the first two turn
  its first column into `(1, 0, 0)`, and a matrix in the bottom-right corner is left; and for `S(U(2) × U(3))` take a
  sixth root `u` of the determinant of the 2×2 part. These maps are continuous and onto, so they carry dense sets to
  dense sets, and compactness and connectedness come from the circle. For the averages, let `F = (f₁, …, f_k)`. In the
  span of the values of `F` minus their mean, a linear functional that is nonpositive on the values at the points of `D`
  is nonpositive everywhere and has mean `0`, so it is `0`; hence no hyperplane separates the mean of `F` from the
  values at the points of `D`, and the mean lies in their convex hull. Carathéodory's theorem leaves at most `k + 1`
  points. The law `W` counts as one more function.
- **When the total is finite.** Put one site value `x` at all sites, an element `y` on the link `l₀`, the chosen
  elements on the further links and `1` on all others. A transformation between two such configurations is the same at
  all sites, because links with value `1` connect them; it fixes `x` and commutes with the chosen elements, so there are
  finitely many. Different `y` therefore give different classes, up to a finite number. If `h` fixes `x`, replacing `y`
  by `h y h⁻¹` changes no factor, since the other links in a factor with `l₀` carry `1`. So a finite total leaves
  finitely many `h y h⁻¹` for every `y`; with the chosen elements for `y`, it leaves finitely many `h` up to elements
  that commute with all of them, and those are finitely many. In the other direction choose a point in every orbit of
  site values and read each link in the chosen points: it is then an element of `Γ` up to two finite subgroups, and a
  power of `1/2`, with the largest label of the elements in question as exponent, is a summable factor.
- **Local exact averages and fixed laws.** The weight for one link is an exact finite average for all the functions
  `x ↦ f_j(a x b)` with `a, b` in `K`, averaged over `a` and `b`. For a fixed law let `Z(b) = ∑ p e^{−bS}`. By
  `e^t ≥ 1 + t` the step from `b_k` to `b_{k+1}` times the mean of `S` at `b_{k+1}` is at most
  `log Z(b_k) − log Z(b_{k+1})`, and `Z` stays between `p(x₀)` and `1`.
- **Tables and site fields.** If `T` has finitely many images, a positive power of every element fixes it, by the
  pigeonhole argument above. For the divergence, the images of `u` under elements that fix `s` all have the weight of
  `u`; the distance between two loops is gauge invariant, and an infinite set of points of a compact metric space has
  infinitely many distances, so infinitely many gauge classes have the same nonzero weight. For the convergence, a
  positive summable function on `Γ`, `2^{−j(u)}` for an injection `j` into the natural numbers, is averaged over `K` on
  both sides, and evaluated at `x⁻¹ U y` for a link `U` from a site with field `xK` to one with field `yK`; a product of
  summable functions of separate variables is summable. Every gauge class has a configuration with site fields `K`, and
  different classes have different ones, so the sum over classes is part of the sum over links. For the converse, the
  stabiliser takes each of the six loops, two with `U(2)` parts `eisHalfA ω` and `eisHalfB ω` and four with `U(3)` parts
  `blkUp` and `blkDown` of these, to finitely many loops, so finitely many of its elements represent every combination
  of images, and the quotient of two elements with the same images commutes with the six, hence is scalar in both parts.
  For the lattice, a finite group permutes the images of a finitely generated submodule `L₀` under its elements, so it
  keeps their sum `L`, which is again finitely generated, and `g · s ↦ g L` is well defined because the stabiliser of
  `s` keeps `L`.
- **Which subgroups can take the place of the stabiliser.** If `h` fixes `s₀` and `F` is `G`-invariant, then
  `F(hx, s₀) = F(hx, hs₀) = F(x, s₀)`. So if `hx` lies outside the orbit of `x` under `K`, the function with one value
  on that orbit and another elsewhere is `K`-invariant and is not `F(·, s₀)` for any such `F`. If the stabiliser moves
  no point out of its orbit under `K`, every `K`-invariant function is invariant under the stabiliser, and
  `SMAnchor.ruler_invisible` applies. For `X = G` the orbit of `1` under `K` is `K`, so every `h = h·1` that fixes `s₀`
  must lie in `K`. In `G/K` the stabiliser of the coset `K` is `K` (Mathlib's `MulAction.stabilizer_quotient`).
- **No quaternion group.** For an orthonormal pair `x, y` of `q = 3s² + u² + 3v²` and any `w`, the Gram determinant of
  `x, y, w` is `9` times the square of the determinant of `x, y, w`; with `w = (1, 2, 0)`, `q(w) = 7`, this gives
  `7 = (3s + 2u)² + (3s′ + 2u′)² + (3 det)²`, checked by `linear_combination`. Clearing denominators gives
  `a² + b² + c² = 7m²`; for odd `m` it fails modulo `8`, and for even `m` reading it modulo `4` makes `a, b, c` even,
  and the equation descends. For the dicyclic group over `ℚ(i)`, `a² + (bc′ − cb′)² = 3(b′² + c′²)`, checked by
  `linear_combination`, and a product of sums of two squares is one; `a² + b² = 3m²` descends modulo `3`.
- **Reaching every direction.** For `n ≥ 4`, `A (E₁₂ − E₂₁) + (E₁₂ − E₂₁) Aᵀ` is zero at every entry outside the
  first two rows and the first two columns, while `E₃₄ − E₄₃` has a `1` in row `3`, column `4`. For `n = 3`, write an
  antisymmetric matrix as `[m]` for a vector `m`; if `w · m = 1`, the matrix `A = ((w · v)/2) 1 − w vᵀ` gives
  `A [m] + [m] Aᵀ = [v]`, checked entry by entry with `ring1`. For `n = 2` a multiple of `1` suffices. For `k × u`
  matrices with `k, u ≥ 2`, `X E₁₁ + E₁₁ Yᵀ` is zero in row `2`, column `2`; with one row and `M_{1b} ≠ 0`, take `X = 0`
  and `Y` with `Y_{jb} = N_{1j}/M_{1b}` and other entries `0`.
- **Counting the root `1`.** `X^a − 1 = (1 + X + ⋯ + X^{a−1})(X − 1)`, and the first factor is `a ≠ 0` at `1`, so the
  root `1` is simple; multiplicities add over products in `ℤ[X]`, and a nonzero constant or a power of `X` adds
  nothing. Leading coefficients multiply, and each `X^a − 1` has leading coefficient `1`.
- **Two test vectors.** For an entry `h = a + bω` of an even `H`, the values of `x* H x` at `x = e_i + e_j` and
  `x = e_i + ω e_j` are, apart from the even diagonal entries, `h + h̄ = 2a − b` and `hω + ω̄h̄ = −a − b`, using
  `ω̄ = −1 − ω`; so `a` and `b` are even. The determinant of a matrix over `ℤ[ω]` lies in `ℤ[ω]` (a subring of
  `ℂ`), so `det H = 2^n (p + qω)`, and `|p + qω|² = p² − pq + q²` makes `|det H|²` a multiple of `4`.
- **Descent by `3`.** Squares modulo `3` are `0` and `1`, so `x² − 2y² ≡ x² + y² ≡ 0` forces `x ≡ y ≡ 0`; after
  dividing by `3`, the equation `3x₁² − 6y₁² − z² + 2w² = 0` gives `z² + w² ≡ 0` in the same way. Each round divides
  `|x| + |y| + |z| + |w|` by `3`, so the proof is a strong induction on that sum. The two facts modulo `3` are
  checked by `decide` over `ZMod 3`.
- **Complete families.** `SU(3)³` and `SU(3)²U(1)` give `n_u = n_d = n_Q`, and `SU(2)²U(1)` gives `n_L = n_Q`; then
  `U(1)³` reads `n_e − n_Q = 0`, because `1/36 − 8/9 + 1/9 − 1/4 = −1`. Each step is a `linear_combination`.
- **Commutators that shorten shears.** The product of the shears with data `(x, z)` and `(y, w)` has data
  `(x + y, z + w + h(y, x))`, and each element of `Γ` used here fixes `e₁`, so that conjugating a shear by it gives a
  shear again, with data that the kernel checks. Let `k` be the unipotent element of `Γ` with `e₂ ↦ e₂`, `u ↦ u − e₂`
  and `f₂ ↦ f₂ + ωe₂ + u`. The commutator `R` of `s₂` with a shear of `x = u`, and the conjugate of `R` by `k`, differ
  by the shear of `x = −2e₂`; the same steps with `t₂` give `x = (−1 + ω)e₂`. From `s₁` or `t₁`, whose commutators
  with `k` lie in `N`, further commutators with shears, conjugations by `k` and by `diag(1, ω, ω, ω, 1)`, and products
  reach the same shears. Conjugating by `diag(1, ω, ω, ω, 1)` multiplies `x` by `ω`, and with it the two shears
  combine into the shear of `x = e₂`; conjugations of that by `s₂`, `t₂`, `k` and `diag(1, ω, ω, ω, 1)`, and products,
  give `x = ωe₂, u, ωu, f₂, ωf₂`, and the commutator of the shears of `x = e₂` and `x = ωf₂` has `x = 0` and
  `z = 1 + 2ω`. These seven shears generate every shear along `e₁`, since the data `x` add and the shears with
  `x = 0` are the powers of that last one. Every matrix identity is an identity between whole-number `5 × 5` matrices,
  checked by `decide +kernel`; the identities for products and inverses of general shears are `ring` identities
  entry by entry.
- **Generation by shears.** Two elements of `Γ` lie in every subgroup `N` normalised by `Γ` that contains the shears
  along `e₁`, since each is a product of shears and conjugates of shears by elements of `Γ`: `w`, with `e₁ ↦ ωf₁`,
  `f₁ ↦ ωe₁` and `u ↦ −ωu`, and `v`, with `e₁ ↦ e₂ ↦ −e₁` and `f₁ ↦ f₂ ↦ −f₁`. Take a column of `g` in `Γ` that belongs
  to an isotropic basis vector and has a nonzero entry `z` in row `4`. A shear keeps `z`, replaces the entries in rows
  `1`, `2` and `3` by their remainders on division by `z` in `ℤ[ω]`, each of norm at most `3N(z)/4`, and moves the entry
  in row `0` into a fixed window; since the column is isotropic, rows `0` to `3` then vanish, or one of rows `0`, `1`
  and `3` holds a nonzero entry of norm below `N(z)`. Then `w` or `v` moves that entry to row `4`, up to a unit, and the
  step repeats; the norm of the entry in row `4` falls each time, so the column ends with its only nonzero entry in row
  `4`. Doing this for the column of `f₁` and its partner `e₁`, moving their entries to rows `3` and `1` with `v`, and
  doing it again for the columns of `f₂` and `e₂` without touching rows `1` and `3`, leaves a matrix that one more `v`
  makes diagonal, by `gᴴJg = J`. The diagonal entries `d₀, …, d₄` are units of `ℤ[ω]` with `d̄₄d₀ = d̄₃d₁ = 1`, found by
  `interval_cases` from `a² − ab + b² = 1`. Multiplying on the right by `w² = diag(ω², 1, ω², 1, ω²)`,
  `vw²v⁻¹ = diag(1, ω², ω², ω², 1)`, `v²δ = diag(1, −1, 1, −1, 1)` and `δ` makes `d₀ = d₁ = 1`, and then the matrix is
  `1`; since `w` and `v` lie in `N`, `g` or `gδ` does. Every matrix identity is again checked by `decide +kernel` or
  entry by entry by `ring`.
- **The quarter turn and the triangle.** The quarter turn `z` and its inverse have whole-number parts; that `z`
  preserves the form, squares to `s₂`, commutes with `t₁` and inverts `t₂`, and that `s₂² = t₁³ = t₂³ = 1`, are
  identities between whole-number matrices checked by `decide +kernel`. The determinant of `z` is that of its matrix in
  the diagonal basis, the product of the sign change `diag(1, −1, 1, 1, 1)` and the swap of the second and third
  vectors, and a whole-number change of basis makes the swap upper triangular with diagonal `1, 1, −1, 1, 1`. The two
  facts about the dihedral group of order six (Mathlib's `DihedralGroup 3`) are checked by `decide +kernel` over its six
  elements. The map that sends the rotation `r i` to `v ↦ v − i` and the reflection `sr i` to `v ↦ i − v` on `Fin 3`
  is a homomorphism and is one to one, both checked the same way, and it is onto because both groups have six elements;
  through it the two facts pass to the permutations of `Fin 3`.
- **The second quarter turn.** The parts of `y` and of its inverse are whole-number matrices, and that `y` preserves the
  form and satisfies its two relations with `z` is again checked by `decide +kernel`. In a commutative group
  `y z y⁻¹ = z y⁻¹ z⁻¹` says that the image of `y` is the inverse of the image of `z`. Applied to the determinant this
  gives `det y = 1`, as `det z = 1`; applied to `f` it turns `(z y⁻¹)³ = 1` into `f(z)⁶ = 1`, and with `f(z)⁴ = 1` into
  `f(s₂) = f(z)² = 1`. Since `z t₂ = t₂⁻¹ z`, the square and the cube of `f(t₂)` are both `1`, so `f(t₂) = 1`, and
  `SMAnchor.hom_image_two` applies.
- **The short charges and their balance.** Twice the sum of the ten squared differences exceeds five times any one of
  them by a sum of squares, so a sum below `10` leaves every difference at most `1` in size, and every entry is then the
  least entry or one more; conversely the thirty-two cases of entries `0` and `1` are checked by `decide +kernel`. For
  the balance, put `y = (u, v, −u − v)` on three coordinates `a, b, c` and zero on the other two, `k` and `l`: the cubic
  sum becomes `c₁ u³ + c₂ v³ + c₃ (−u − v)³` with `c₁ = m_a + n_{ak} + n_{al} − n_{bc}` and the like. Such a form
  vanishes for all whole `u` and `v` only when `c₁ = c₂ = c₃ = 0`, since its values at `(1, 0)`, `(0, 1)` and `(1, 1)`
  give `6c₃ = 0`. The ten triples give thirty linear equations, and `omega` solves them: all `nᵢⱼ` are equal and each
  `mᵢ` is their negative. Conversely `∑_{i<j} (yᵢ + yⱼ)³ − ∑ yᵢ³ = 3 (∑ yᵢ²)(∑ yᵢ)`, which vanishes when `∑ yᵢ = 0`.
  With three and with four variables the same restriction leaves only zero.
- **The force grid.** Let `m` be the least entry of `h`. The numbers `hᵢ − m` lie between `0` and `1`, which gives the
  point of the cube. For whole numbers `zᵢ` with sum zero, `∑ (hᵢ − zᵢ)² − ∑ hᵢ²` is the sum of the
  `zᵢ² + zᵢ − 2(hᵢ − m)zᵢ`, and no term is negative; conversely the grid points `eᵢ − eⱼ` give the inequalities back. At
  a corner every `hᵢ − m` is `0` or `1`, because an entry in between could be moved both ways. For the farthest points,
  a nearest grid point exists because only finitely many are near, and subtracting it puts the vector into the cell. Let
  `cᵢ` be its coordinates in the cube and `s` their sum. With the whole number `k` for which `k ≤ s < k + 1`, the sum of
  the `cᵢ(1 − cᵢ)` is at least `(s − k)(k + 1 − s)`, by induction on the places. So `∑ hᵢ²` is at most a weighted mean
  of its values at the corners with `k` and with `k + 1` ones, with equality only at a corner, and `k(n − k)` is largest
  at the halves of `n`. For the chessboard, taking one place out turns a sum of `d`-th powers into sums of lower powers
  over the other places. The sum of cubes over all sets vanishes as well, since opposite sets cancel, so the even sets
  give zero by themselves. For three places the charges `1, 1, −2` give the even half the cubes `8 − 1 − 1`. The table
  for five places is checked by `decide +kernel`.
- **The Higgs home.** The statements about the pair of mirrors on six variables, their charges and the mirror on three
  variables are finite and are checked by `decide +kernel`. For the uniqueness, give each variable the pair of truth
  values that the two mirrors assign to it. There are four such pairs; an entry is a force when its two variables have
  the same pair, and a scalar when they have opposite pairs. Fix a colour. A variable outside the colour block has
  neither the colour's pair, or a force would join it to the colour, nor the opposite pair, or a scalar would touch
  colour. So it has one of the two remaining pairs, and two such variables have equal or opposite pairs (sixty-four
  cases, by `decide +kernel`). The variables with the pair of the weak block are joined to it by forces and so lie in
  it. Two different variables with the opposite pair would be joined by a force and would lie in one block, which they
  cannot, so there is at most one, and a scalar provides one. For matrices, the entry `(i, j)` of `P A P` is the entry
  of `A` times the signs of `i` and of `j`, which gives both equivalences. If `P² = 1` and `A P = P A`, then
  `A W P = W P A` multiplied on the right by `P` is `A W = W A`, and conversely. A diagonal matrix commutes with a
  matrix `M` exactly when it takes equal values on the two variables of each nonzero entry of `M`, and off the diagonal
  the turn has entries only between the fifth and the sixth variable. For all matrices, the turned mirror `M` has
  the same shape: off the diagonal its only entries are the sine, between the fifth and the sixth variable, and on the
  other four variables its diagonal carries the second mirror's signs. So an entry of `A M` or of `M A` is a sum of one
  or two terms. The first mirror removes the entries of `A` between the sixth variable and the others. The equation
  `A M = M A` at an entry in the sixth row or column then says that the sine times an entry of `A` in the fifth column
  or row is zero; at the entry between the fifth and the sixth variable, that the sine times the difference of the two
  diagonal entries is zero; and at an entry between two of the first four variables, that the entry times the
  difference of their signs is zero. The converse is the same computation in nine cases. The half turn is the mirror
  that reverses those two variables, and the product of two mirrors is the mirror that reverses a variable when exactly
  one of them does.
  For a tilt alone, `SMAnchor.exists_unitary_diagonal` writes it as `U D Uᴴ` with `D` diagonal, and diagonal matrices
  commute.
- **The hill.** The library's projection formula `GramVolume.vol_sumElim` gives the cell of `u` with further vectors as
  the cell of `u` times the cell of their parts at right angles to the span of `u`, and for one further vector the
  second factor is a length. Pythagoras for the shadow and the rest gives the dome and the bound. The cell of
  independent `u` is positive (`GramVolume.vol_pos_iff`), so equality in the bound makes the shadow vanish. For the free
  lean write the vector as `(kp + x) + kq`, two parts at right angles. If `x = 0` its squared length is `k²m² ≥ m²`.
  Otherwise the parallelogram law for `kp + x` and `kp` gives `2‖kp + x‖² = ‖2kp + x‖² + ‖x‖² − 2k²‖p‖² ≥ m² − 2k²‖p‖²`,
  and with `‖q‖² = m² − ‖p‖²` and `4‖p‖² ≤ m²` twice the squared length is at least `m² + 2k²m² − 4k²‖p‖² ≥ m² + k²m² ≥
  2m²`. The summit bound is an induction on the number of steps, which splits off the last step by the library's Fischer
  inequality `GramVolume.vol_sumElim_le`. For steps at right angles to one another the table of overlaps is `m²` times
  the identity. The determinant of the 3 × 3 table is expanded, and `4(a² + ab + b²) = (2a + b)² + 3b² = (a + 2b)² +
  3a²` gives the bound and the case of equality.
- **The fourth step.** The shadow is checked directly: the stated combination `p` of the three steps has the same
  overlaps with them as `w`, so `w − p` is at right angles to their span, and `‖w − p‖² = 2 − ⟨w, p⟩`. Base times height
  (`SMAnchor.hill_base_height`), with the square `6` of the cell of the three steps, gives the square of the cell. On
  the hexagon `|a| ≤ 1`, `|b| ≤ 1`, `|a + b| ≤ 1` the two products in
  `2(1 − (a² + ab + b²)) = (1 + a)(1 + b)(1 − a − b) + (1 − a)(1 − b)(1 + a + b)` are not negative, which gives
  `a² + ab + b² ≤ 1`, and equality makes both vanish, which leaves the six corners. For the free region, one direction
  evaluates the squared length at the eight combinations `w ± u₀`, `w ± u₁`, `w ± (u₀ + u₁)` and `w ± u₂`. For the
  other, the squared length of `k₁u₀ + k₂u₁ + k₃u₂ + k₄w` is
  `Q = 2k₁² − 2k₁k₂ + 2k₂² + 2k₃² + 2k₄² + 2k₄(ak₁ + bk₂ + ck₃)`. If `k₄ = 0`, `Q` is twice the whole number
  `k₁² − k₁k₂ + k₂² + k₃²`, which is positive because four times it is `3k₁² + (2k₂ − k₁)² + 4k₃²`. If `k₄ = ±1`,
  `Q = 2 + 2(x² − xy + y² + ax + by) + 2(z² + cz)` with `(x, y, z) = ±(k₁, k₂, k₃)`, and for whole numbers both brackets
  are not negative: `z² ≥ |z|`, and the first bracket is split, by the signs of `x`, `y` and `x − y`, into two terms of
  the same kind and a product that is not negative. If `|k₄| ≥ 2`, then
  `6Q = 3(2k₁ − k₂ + ak₄)² + (3k₂ + (a + 2b)k₄)² + 3(2k₃ + ck₄)² + k₄²(12 − 4(a² + ab + b²) − 3c²) ≥ 4 · 5`. The
  statements in five coordinates are finite checks by the kernel, and for the six copies the first and the last
  coordinate give `2k = 6m₁` and `3k = 6m₃`.
- **The grid of spacetime points.** The statements about fixed lists are finite checks by the kernel. For the forced
  table, the exchange of the first two coordinates takes the second step to the sum of the first two and fixes the third
  and the fourth; the exchange of the second and third takes the first step to that sum, fixes the third and takes the
  fourth to the sum of the second and the fourth; and the exchange of the last two takes the fourth step to the sum of
  the third and the fourth. Expanding the ruler on these sums gives seven equations for the seven overlaps. For the
  gaps, the overlaps of a combination are four expressions `E₀, …, E₃` in its coefficients, and
  `(4 + 4f)E₀ + (3 + 2f)E₁ + E₂ + 2E₃ = (5 + 6f)m₀`; so the list `(0, 0, 0, 1)` needs `(5 + 6f)m₀ = 2`, which leaves
  `f = −1`, and for `f = −1` the coefficients are written down. For the mirrors, if the mirror in `v` keeps the
  whole-number points and `u·v = 1`, the image of `u` gives a whole number `k` with `(v·v)k = 2`, so `v·v` divides `2`;
  conversely the four mirrors are written down. For a list at right angles to `(1, 1, 1, 3)`, `9x₃² = (x₀ + x₁ + x₂)²`,
  so nine times the value is `6(x₀² + x₁² + x₂²) + (x₀ − x₁)² + (x₁ − x₂)² + (x₀ − x₂)²`, which is not negative; a value
  of at most `2` forces every entry between `−1` and `1`, and the `81` lists that remain are checked by the kernel. For
  the lock of six, the overlap of a combination with the corner is `−6` times the coefficient of the corner, and in the
  other direction the coefficients are written down. For the balance, the sums of products at the four triples of places
  `(0, 1, 2)`, `(0, 0, 1)`, `(0, 1, 3)` and `(0, 0, 0)` give four linear equations that leave the multiples of the
  family, and for the family all sixty-four sums vanish by a check by the kernel.
- **The splits into two blocks.** Write `D = m + n + fmn`, `C = ∑ cᵢ` and `C' = ∑ dⱼ`. If `D` is `1` or `−1`, put `S =
  D(nC − mC')` and `T = −D(C + (1 + mf)C')`. The list with entries `cᵢ + T − fS` in the first block and `dⱼ + T` in the
  second has a first block that adds up to `S` and lies in the grid, and its overlap with a list of the grid differs
  from `∑ cᵢa'ᵢ + ∑ dⱼb'ⱼ` by `T` times the sum of the entries of that list, which is `0`. Conversely, take a match `(a,
  b)` for the list with `1` at one place of the first block and `0` elsewhere, and test it against the lists with `1` at
  a place of the first block and `−1` at a place of the second. The entries of the second block are then all equal to
  one number `β`, the entries of the first are `cᵢ + β − f ∑ aᵢ`, and adding up gives `−βD = 1`, so `D` divides `1`. For
  blocks of at least two places `mn ≥ 2m + 2n − 4`. So `f ≤ −2` gives `D ≤ 8 − 3(m + n) ≤ −4` and `f ≥ 0` gives `D ≥ m +
  n ≥ 4`; for `f = −1`, `D = m + n − mn ≤ 4 − m − n ≤ 0`, so `D = 1` is impossible and `D = −1` forces `m + n ≤ 5`,
  which leaves four cases, two of which hold.
- **The widest spacing.** For the corner, `stLength` of the list `(a, b, c, d)` is `2w` with `w = 3(a² + b² + c² − d²) +
  (a + b + c − 3d)²`. Four ways of writing `w` as a sum of squares, such as `w = (3/2)(2d − a − b − c)² + (1/10)(5b − a
  − c)² + (3/20)(4c − a)² + (9/4)a²`, show that `w ≤ 4` forces every entry between `−1` and `1`, and the `81` lists that
  remain are checked by the kernel: `w ≤ 3` only for the list of zeros, and `w = 4` for the eighteen. For the bound, let
  `t` be a direction of time. If `|t₃| < |t₀| + |t₁| + |t₂|`, let `v` be the list of the signs of the entries of `t`; it
  has value `2`, its overlap with `t` is `m = |t₀| + |t₁| + |t₂| − |t₃| > 0`, and the mirror in `v` changes `t₃²` by
  `−m(2|t₃| − m)`, which is negative because each of `|t₀|`, `|t₁|`, `|t₂|` is below `|t₃|`. So `t₃²` goes down, the
  value of `t` is kept, and after finitely many mirrors `|t₀| + |t₁| + |t₂| ≤ |t₃|`. There, let `c` be the smallest of
  `|t₀|`, `|t₁|`, `|t₂|`, let `a` and `b` be the other two, and write `M = −t·t`. The unit list at the place of `c` has
  `stLength` equal to `M + 2c²`, and `M − 6c² = (|t₃| − a − b − c)(|t₃| + a + b + c) + 2(a − c)(b − c) + 4c(a − c) +
  4c(b − c) ≥ 0`, so `3(M + 2c²) ≤ 4M`: its squared length is at most `4/3`. The mirrors keep `stLength`, so the list is
  carried back to the direction of time one started from. If no list is shorter than `4/3`, the four products vanish,
  and since `c > 0` this gives `a = b = c` and `|t₃| = 3c`.
- **The light rays.** For a direction of time `t` and a direction of space `i`, take the list with the sign of `tᵢ` at
  the place `i`, the sign of `t₃` at the last place and `0` elsewhere. It has value `0`, and its `stLength` is
  `2(|t₃| − |tᵢ|)²`. The mirrors of the last item bring `t` to `|t₀| + |t₁| + |t₂| ≤ |t₃|`. There, let `a` be the
  largest of `|t₀|`, `|t₁|`, `|t₂|`, let `b` and `c` be the other two, and write `d = |t₃|`. Then
  `(d² − a² − b² − c²) − (d − a)² = 2a(d − a − b − c) + b(2a − b) + c(2a − c) ≥ 0`, so the list for `a` has squared
  length at most `2`. If none is shorter than `2`, the three terms vanish, and because the value of `t` is negative this
  gives `a = b = c = 0`. For `(0, 0, 0, 1)` a nonzero list of value `0` has a fourth entry that is not `0`, and its
  squared length is twice the square of that entry.
- **The force strengths.** Call the gap between hypercharge and the weak force the first and the gap between the weak
  force and colour the second. After running `s`, hypercharge and the weak force agree when the first gap was
  `(109/15)s`, and the weak force and colour agree when the second was `(23/6)s`; so if all three agree, the second gap
  is `115/218` of the first. With a further particle the difference of the second gap and `115/218` of the first is
  `−((115/218)(d₁ − d₂) − (d₂ − d₃))t`, which is not positive.
- **The tick.** For a list of value `−1` with overlap `w` with the corner, `(x₀ + x₁ + x₂)² ≤ 3(x₀² + x₁² + x₂²)` gives
  `3(2x₃ + w)² + 6 ≤ w²`, so `|w| ≥ 3`. For `w = −3` the same inequality leaves `x₃ = 1` or `2` and entries between `−1`
  and `1` in the first three places, and the lists that remain are checked by the kernel. The statements about fixed
  tables are checks by the kernel.
- **A direction of time in the splits.** With a second block of one place the condition `m + n + fmn = ±1` reads
  `m(1 + f) = 0` or `m(1 + f) = −2`. The first gives `f = −1` and a sum of squares. The second gives `m = 2` and
  `f = −2`, or `m = 1` and `f = −3`, where every value is minus a square and there is no direction of space. The case of
  a first block of one place is the same, and for larger blocks `SMAnchor.split_gap_free_arith` applies.
- **The corners.** At right angles to `(0, 0, 0, 1)` the fourth entry is `0` and the value is a sum of three squares. At
  right angles to `(1, 1, 0, 2)` one has `x₀ + x₁ = 2x₃`, and the value is `x₃² + 2(x₀ − x₃)² + x₂²`. A value of at most
  `2` bounds the entries, and the lists that remain are checked by the kernel. The eight mirrors at `(1, 1, 1, 3)`
  exchange two of the first three entries or change all three by the same amount, and neither changes the cubic.
- **The ruler with three factors.** Write `D = np + mq + mnr`. If the ruler has no gaps, take a match for a list with
  `1` at one place and `0` elsewhere and test it against the steps from a place of the second block to a place of the
  first. Two places of the first block then give `p` times a whole number equal to `1`, two places of the second give
  the same for `q`, and adding up over the grid gives `D` times a whole number equal to `1`. Conversely let `D = ±1`,
  `X = D(n∑c − m∑d)` and `s = −D(q∑c + (p + mr)∑d)`; the list with `paᵢ = cᵢ + s − rX` and `qbⱼ = dⱼ + s` lies in the
  grid and matches `(c, d)`. For `n + 1` and `n` places in the second block the two numbers `D` differ by `p + mr`, so
  `mr` is `±1` or `±3` and `m` divides `3`. For a Higgs field with charges `(c, d)`, let `v` be the list that matches
  them, `λ` its charge, which is also its value, and `u` a list of charge `1`. If there are no gaps on the lists of
  charge `0`, some list `x` of charge `0` has the same overlaps with all of them as `u`; so `z = u − x` has charge `1`
  and is at right angles to all of them. The list `v − λz` has charge `0`, and its overlap with `z` is `1 − λ(z·z)`, so
  `λ(z·z) = 1` and `λ = ±1`. Conversely, if `λ = ±1`, subtracting `λ` times its charge times `v` from a match on the
  whole grid gives a match of charge `0`. For `q = −p` and blocks of at least two places the condition on `D` leaves
  only `r = 0`, and then the value of a list of the grid, `±(∑a² − ∑b²)`, is even, because `a² − a` is even and the
  entries add up to `0`. So `q = p`, and `SMAnchor.split_gap_free_arith` leaves `3 + 2`.
- **The phases.** The two sums in `SMAnchor.axion_phase_fields` are linear combinations of the three conditions that the
  masses do not turn. On `3 + 1` places the last entry of a list is fixed by the others, and the overlap of two lists is
  `p` times the plain overlap of their first blocks plus `q + r` times the product of the sums of these; so the overlaps
  of `(1, 0, 0)` with itself and with `(0, 1, 0)` give `p` and `q + r`, and nothing else enters. On `3 + 2` places the
  rulers with no gaps are the four of `SMAnchor.axion_gap_free_above`, and no two of them with the same `p` have the
  same `q + r`. For `(1, q, −q)` the list with first block `−1, −1, −1` and second block `2, 1` has value `3 − 4q`, and
  the list with second block `1, −1` and `0` elsewhere has value `2q`.
- **The charges that are seen.** For the ruler `±(1, 0, 0)` the lists with first block `0` have overlap `0` with the
  whole grid. So a list `(c, d)` that gives `0` on them has equal entries `dⱼ = e`, and it is matched by the list with
  `aᵢ = ±(cᵢ − e)`. Now let `p` not be `0` and the first block have three places. The match of `(1, −1, 0)`, tested
  against `(1, 0, −1)`, gives `p` times a whole number equal to `1`, so `p = ±1`. Then `np + 3q + 3nr` is not `0` for
  `n = 1` or `2`, because `3` does not divide `np`; and if it is not `0`, and `q` is not `0` or `n = 1`, only the list
  of zeros has overlap `0` with the whole grid, so every charge is seen. What is left is `n = 2` and `q = 0`, where the
  match of `(1, 0, 0)` gives `p + 3r` times a whole number equal to `1`, so `r = 0`.

## What is not here

The theory of compact groups and their rational forms; a proof that nothing in `U(1) × SU(2) × SU(3)` outside the lock
acts trivially on the Standard Model's fields, so that of its quotients by parts of the lock only `S(U(2) × U(3))` acts
faithfully on them; the F-theory geometry behind `SMAnchor.fibreHiggsings` and the D3 count; the field theory behind the
trace-anomaly coefficients; the lattice behind `SMAnchor.gauge_weight_support` and `SMAnchor.holonomy_sum_diverges`
(plaquettes, maximal trees, the cut around a periodic lattice, the uniqueness of counting measure) and the conjugacy
classes of the S-integer groups; the representation theory that reads subset sums as weights, the count of `SU(2)`
doublets in a spinor family (`2^{m+n−3}`, even for `m + n ≥ 4`, so that Witten's anomaly cancels) and the bordism
argument behind the cancellation of global anomalies of spinor families; the bordism groups behind the conditions modulo
9, 16 and 24; whether the sign change `δ` lies in the normal subgroup of `SMAnchor.eisSU` generated by the shears along
`e₁`, which would make a homomorphism that kills them trivial, and with it every homomorphism from `SMAnchor.eisSU` to
the permutations of three things or to a commutative group; the net numbers that balance the short charges of `SU(n)`
for `n ≥ 6`; the physics behind `SMAnchor.higgs_home` (the hidden interval, the rule for the fields that survive on it,
the equivalence of a tilt with a turned mirror, the potential that fixes the tilt and the mass of the Higgs field),
mirrors that are not diagonal matrices of signs, and groups other than those of matrices in `n` variables; the
representation theory and the mass terms behind `SMAnchor.MirrorPairs`, three or more forces or blocks of places there,
more than eleven places in `SMAnchor.once_each_gives_three`, and the anomalies of six dimensions behind
`SMAnchor.HiddenBalance`, with their two conditions on gravity; the geometry behind the pieces of
`SMAnchor.smallest_pieces`, pieces with equal slopes beyond the two examples with five and six pieces, pieces with
slopes outside `[0, 1]`, and matter other than arrows between them; the seven-branes and elliptic surfaces behind
`SMAnchor.roundTrip`, for which numbers of copies five or more pieces other than those of
`SMAnchor.family_closes_in_any_order` can close up, the curves, their periods and the round trips behind
`SMAnchor.BreaksOfEquation` and `SMAnchor.FitsInfinity`, and the branes and representations behind
`SMAnchor.orbifold_families`; any motion of a grid, its rule and its energy, which the statements on the cell
(`SMAnchor.hill_top_iff` and those around it) do not touch, and that the cell is the covolume of the lattice that the
steps generate; grids with more than four steps, the corners of the prism of `SMAnchor.hill_fourth_step_free` other than
the one written in coordinates, the root lattice `A₄` beyond its table of overlaps, and whether the cell at a corner is
lowest among grids in which the first three steps change as well; that the four mirrors of
`SMAnchor.spacetime_basic_mirrors` generate all the symmetries of the grid that keep the direction of time, the finite
groups of those symmetries, the determinant `5 + 6f` of the rulers of `SMAnchor.spacetime_ruler_mirrors`, the hyperbolic
picture of the cell of `SMAnchor.spacetime_cell`, and any physical meaning of a grid of charges that has the geometry of
a grid of spacetime points; rulers on the grids of the splits that treat the places of a block differently, the
determinants of the tables of the rulers, splits into three or more blocks, and the dual group of a group, apart from
the match of its charges in `SMAnchor.lock_own_partner_iff`; in the
statements on the widest spacing, directions of time that are not whole-number lists up to a factor, the positivity of
the squared lengths, the mirrors that change the sign of one entry, and that the grid with the squared lengths of the
corner is Bavard's lattice `Λ₄`; the running of the force strengths, its slopes and its next order; the Higgs mechanism
behind the statements on the tick, the groups of forces at the corners, and that the mirror pattern has no further
corners; the existence of an axion, the published rule for its couplings, their change with the phases of the quarks and
leptons, the string of an axion and the fields on it, the magnetic charges that stay free when a Higgs field takes its
value, and any reason for a ruler with no gaps; the values of the gauge couplings, the masses and the mixing angles,
none of which these results fix.
