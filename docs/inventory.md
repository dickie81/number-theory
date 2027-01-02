# Inventory of the library's results

Written by `scripts/inventory.py` from the sources; do not edit it by hand. `python3 scripts/inventory.py`
rewrites it, and CI checks that it is current (`--check`).

`lib/check/CheckAll.lean`, `lib/check/CheckZeta23.lean`, `lib/check/CheckDH.lean`, `lib/check/Check.lean`
and `lib/check/CheckLinnik.lean` print the axioms of 3634 theorems: the library's final results (those
of the zeta23 layer in `CheckZeta23`, which `CheckAll` cannot import, and those of `lib/dh` in `CheckDH`)
and the papers' theorems, with the library's headline Linnik exponent (`Check` and `CheckLinnik`), of
which there are 219, marked *paper*. The 14 marked *opt-in* rest on the Linnik paper's
certificates: only `CheckLinnik` prints them, and only its build, which is opt-in, checks them
(`docs/building.md`). Each line gives a theorem's name and the headline of its docstring, and links the
note of `formalisations/` that names it, if one does.

| Layer | Modules with results | Results |
|---|---|---|
| `lib/core` | 323 | 2346 |
| `lib/pnt` | 389 | 1175 |
| `lib/dh` | 24 | 76 |
| `lib/zeta23` | 10 | 37 |

## The results of `CheckAll`, `CheckZeta23`, `CheckDH`, `Check` and `CheckLinnik`

### `lib/core`

#### `AngularFamily`: RH is the radial member of the ball's angular grinding family

- `AngularFamily.member_zero_eq`: The radial member is `ζ · L(χ₄)` ([note](../formalisations/weil-positivity.md))
- `AngularFamily.rh_of_member_zero`: RH is in the family ([note](../formalisations/weil-positivity.md))

#### `AngularResidue`: The residue of the radial member and `L(1, χ₋₄) = π/4`

- `AngularResidue.residue_angular`: The residue of the radial member
- `AngularResidue.LFunction_chi4_one`: `L(1, χ₋₄) = π/4`

#### `ArakelovRiemannRoch`: Riemann–Roch for the Arakelov divisors of `ℚ`, and Lagarias–Rains's `Z(w, s)` as an integral over them

- `ArakelovRiemannRoch.riemann_roch`: Riemann–Roch for the Arakelov divisors of `ℚ`
- `ArakelovRiemannRoch.le_h0`: Riemann's inequality
- `ArakelovRiemannRoch.tendsto_h0_atBot`: Vanishing in negative degree
- `ArakelovRiemannRoch.tendsto_h0_sub_atTop`: `h⁰` is the degree in large degree
- `ArakelovRiemannRoch.Z_eq_integral`: Lagarias and Rains's `Z(w, s)` is van der Geer and Schoof's integral over the Arakelov divisors of `ℚ`

#### `BallBalance`: The balance identity at a constant weight, and the ball's Gram entries

- `ZetaBalance.Setting.balance_const`: Lemma B at a constant weight
- `ZetaBalance.Setting.gram_primePart`: The prime part of the ball's Gram entry
- `ZetaBalance.Setting.ASK_const`: `ASK` at a constant weight is the ball's prime part, filtered

#### `BallCurve`: The orbit curve: a realization of `K` along the positive reals

- `BallCurve.flow_inner`: `U_s` preserves the inner product
- `BallCurve.flow_orbit`: The curve is an orbit of the flow
- `BallCurve.flow_add`: `U_s U_t = U_{s+t}`.
- `BallCurve.rh_iff_curveRealization`: The Riemann hypothesis is the existence of a curve realization of `K`
- `BallCurve.continuousOn_kerK`: Every curve realization of `K` is continuous on `(0, ∞)`
- `BallCurve.injective_kerK`: In a curve realization of `K` the curve is injective on `(0, ∞)`
- `BallCurve.not_discrete`: The orbit curve spans no lattice
- `BallCurve.continuous_of_mem_closure_span`: ε/3
- `BallCurve.flow_continuous_closure`: The flow is strongly continuous on the closed span of the curve
- `BallCurve.flow_continuous_of_dense`: If the curve spans densely, the flow is strongly continuous on the whole space
- `BallCurve.flow_continuous_model`: In the model `curveRealization`, the flow is strongly continuous on all of `ℓ²` ([note](../formalisations/weil-positivity.md))

#### `BallCutoff`: Sampling at the zeros up to height `T ≍ N`: `SamplingAtZeros c C 0` under RH

- `BallCutoff.weil_htC`: Weil's explicit formula for `|D|²Φ` ([note](../formalisations/ball-rate.md))
- `BallCutoff.integral_Kc_majR_le`: The mass bound ([note](../formalisations/ball-rate.md))
- `BallCutoff.sampling_rh`: Sampling at the zeros up to height `T ≍ N` ([note](../formalisations/ball-rate.md))
- `BallCutoff.rate_cut`: The rate under RH ([note](../formalisations/ball-rate.md))

#### `BallDensity`: The density of the zeros samples the Dirichlet polynomials: `λ_N ≥ 10⁻¹²/(N log³N)` under RH

- `BallDensity.mertens_le`: Mertens' bound ([note](../formalisations/ball-rate.md))
- `BallDensity.mertens_le_sharp`: Mertens' bound with the constant `log 4 + 1` ([note](../formalisations/ball-rate.md))
- `BallDensity.landau_le`: The Landau form ([note](../formalisations/ball-rate.md))
- `BallDensity.landau_le_sharp`: The Landau form with the constant `log 4 + 1` ([note](../formalisations/ball-rate.md))
- `BallDensity.weil_htest`: Weil's explicit formula for `h` ([note](../formalisations/ball-rate.md))
- `BallDensity.density_bound`: The density bound ([note](../formalisations/ball-rate.md))
- `BallDensity.rate_rh`: The rate under RH ([note](../formalisations/ball-rate.md))

#### `BallFlat`: The flat model: with Lebesgue measure for the zeros, the orbit spans the cubic lattice

- `BallFlat.kerFlat_eq_integral`: `K₀` is `K_H` with Lebesgue measure for the zeros *paper*
- `BallFlat.gram_flat`: The orbit Gram matrix of the flat kernel is `min(a, b)` *paper*
- `BallFlat.inner_increments`: The increments are orthogonal, each of squared norm `c` *paper*
- `BallFlat.telescope`: `v_n` is the sum of the increments below it.
- `BallFlat.norm_sq_lattice`: The orbit spans the cubic lattice
- `BallFlat.flat_pivot`: The pivots of the flat model are all `c = ‖v_1‖²` *paper*
- `BallFlat.flatOrbit_pivot`: In `ℓ²` the flat orbit attains the bound of the orbit-lattice conjecture

#### `BallGap`: The Landau gap is at least `√log N`, and the rate `λ_N ≫ √log N/N` under RH

- `BallGap.gap_ge`: The Landau gap is at least `√log N` ([note](../formalisations/ball-rate.md))
- `BallGap.edge_law`: The edge law ([note](../formalisations/ball-rate.md))
- `BallGap.rate_gap`: The rate `λ_N ≫ √log N/N` ([note](../formalisations/ball-rate.md))

#### `BallHadamard`: A kernel with a cusp: `K_H(r) = Σ_ρ r^{ρ − ½}/(ρ(1 − ρ))`

- `BallHadamard.summable_hw`: The Hadamard weights are summable *paper*
- `BallHadamard.kerH_one`: `K_H(1)` is Hadamard's constant *paper*
- `BallHadamard.kerH_inv`: The kernel is even *paper*
- `BallHadamard.rh_iff_posDefH`: The Riemann hypothesis is positive-definiteness of `K_H` on the positive rationals ([note](../formalisations/weil-positivity.md))
- `BallHadamard.rh_iff_realizationH`: The Riemann hypothesis is the existence of a realization of `K_H` *paper*
- `BallHadamard.not_smooth`: `K_H` is not smooth at `1`
- `BallHadamard.unbounded_gaps`: The gaps are unbounded

#### `BallKernel`: The kernel of the ball conjecture: the Riemann hypothesis as positive-definiteness on `ℚ₊^×`

- `BallKernel.re_eq_zero_of_dense`: Twin positivity on the positive rationals puts every pole on the imaginary axis
- `BallKernel.rh_iff_posDef`: The Riemann hypothesis is positive-definiteness on the positive rationals ([note](../formalisations/weil-positivity.md))
- `BallKernel.kerK_inv`: The kernel is even
- `BallKernel.kerK_explicit`: The explicit formula computes the kernel from the primes

#### `BallLattice`: The object of step 6 for `ζ`: an orbit of similitudes, whose span is not a lattice

- `BallLattice.gram_shape`: The similitudes give the Gram matrix its shape
- `BallLattice.re_eq_half_of_eigen`: An eigenvalue `p^ρ` of a similitude of factor `p > 1` has `Re ρ = ½`
- `BallLattice.phi_single`: The eigenvalues of `φ_n` are the numbers `n^ρ`
- `BallLattice.rh_iff_realization`: The Riemann hypothesis is the existence of a realization of `K`
- `BallLattice.tendsto_norm_sub_of_smooth`: A kernel smooth at `1` has an orbit that spans no lattice
- `BallLattice.kerK_smooth`: `K` is smooth at `1`
- `BallLattice.not_discrete`: In every realization of `K`, the orbit spans no lattice ([note](../formalisations/ball-rate.md))

#### `BallLoud`: The inverse theorem on the arithmetic class, first half: a vector that does not carry `ζ` is loud (RH)

- `BallLoud.sum_profile_sub_le`: A Riemann sum with an integrable singularity ([note](../formalisations/ball-rate.md))
- `BallLoud.norm_dpoly_classVec_ge`: A class vector at a zero ([note](../formalisations/ball-rate.md))
- `BallLoud.loud`: A vector of the class that does not carry `ζ` is loud ([note](../formalisations/ball-rate.md))
- `BallLoud.loud_sum`: A vector of the class is loud at every zero where `Ĝ ≠ 0` ([note](../formalisations/ball-rate.md))
- `BallLoud.carries_zeta`: A quiet vector of the class carries `ζ` ([note](../formalisations/ball-rate.md))
- `BallLoud.quiet_carries_zeta`: The quiet vectors of the class carry `ζ` ([note](../formalisations/ball-rate.md))

#### `BallLow`: The low zeros: what the zeros above height `8N` can give, and the short vectors

- `BallLow.short_le`: Short vectors ([note](../formalisations/ball-rate.md))
- `BallLow.high_le`: The zeros above `8N` ([note](../formalisations/ball-rate.md))

#### `BallPivot`: Under RH the pivots of the orbit form grow like `log N`: the orbit-lattice inequality for all large `N`

- `BallPivot.slack_top`: The top vertex ([note](../formalisations/ball-rate.md))
- `BallPivot.pivot_ge`: The pivots grow like `log N` ([note](../formalisations/ball-rate.md))
- `BallPivot.orbitLattice_of_log_ge`: The orbit-lattice inequality for large `k` ([note](../formalisations/ball-rate.md))
- `BallPivot.pivot_tendsto`: Under RH the pivots tend to infinity ([note](../formalisations/ball-rate.md))
- `BallPivot.orbitLattice_iff`: The orbit-lattice conjecture is RH together with finitely many pivot inequalities ([note](../formalisations/ball-rate.md))
- `BallPivot.top_index_le`: The top coefficient of an integer vector ([note](../formalisations/ball-rate.md))
- `BallPivot.lattice_ge`: Under RH the orbit spans a lattice ([note](../formalisations/ball-rate.md))
- `BallPivot.rh_iff_lattice`: RH holds if and only if the orbit spans a lattice ([note](../formalisations/ball-rate.md))

#### `BallPsi`: The Hadamard kernel from the primes: `K_H` through Chebyshev's `ψ`

- `BallPsi.kerH_explicit`: The explicit formula for `K_H`, through Chebyshev's `ψ` *paper*
- `BallPsi.rh_iff_posDef_psi`: The Riemann hypothesis from the primes ([note](../formalisations/weil-positivity.md))
- `BallPsi.gram_explicit`: The Gram matrix of the orbit, through `ψ`
- `BallPsi.norm_sq_ge_of_dist`: A Gram–Schmidt bound gives a lattice
- `BallPsi.orbit_lattice`: The orbit of `K_H` spans a lattice, if the Gram–Schmidt bound holds

#### `BallRate`: The evaporation rate of the orbit form: witness level, approach, rate

- `BallRate.rh_of_frequently_balanced`: The collapse lemma ([note](../formalisations/ball-rate.md))
- `BallRate.rh_of_excess_le_inv`: Balance to within `1/N` collapses ([note](../formalisations/ball-rate.md))
- `BallRate.neg_persists`: Failures persist up the tower ([note](../formalisations/ball-rate.md))
- `BallRate.witness_level`: The witness level ([note](../formalisations/ball-rate.md))
- `BallRate.witness_level_single`: A single crossing is seen at `N₀(β, γ)` ([note](../formalisations/ball-rate.md))
- `BallRate.hasSum_form`: The form under RH as a sum over the zeros ([note](../formalisations/ball-rate.md))
- `BallRate.rate_of_sampling`: The rate ([note](../formalisations/ball-rate.md))
- `BallRate.flatForm_eq_kerFlat`: The flat form is the orbit form of the flat kernel, scaled by `H₀`. ([note](../formalisations/ball-rate.md))
- `BallRate.flat_margin`: The flat model's margin ([note](../formalisations/ball-rate.md))
- `BallRate.approach`: The approach, unconditionally ([note](../formalisations/ball-rate.md))

#### `BallSampling`: The rate of the orbit form from a gap hypothesis on the zeros

- `BallSampling.meanValue`: The mean value theorem on `[1, N]`, both ways ([note](../formalisations/ball-rate.md))
- `BallSampling.cells_bound`: The cells ([note](../formalisations/ball-rate.md))
- `BallSampling.exists_sampling`: Sampling from the gaps ([note](../formalisations/ball-rate.md))
- `BallSampling.rate_of_gaps`: The rate from the gaps ([note](../formalisations/ball-rate.md))
- `BallSampling.rate_of_zeroGaps`: The rate from a gap hypothesis at every height ([note](../formalisations/ball-rate.md))
- `BallSampling.rate_of_gapsLog`: Bounded normalised gaps give a polynomial rate ([note](../formalisations/ball-rate.md))
- `BallSampling.rate_of_gapsSqrt`: Gaps `K/√(log u)` give a quasi-polynomial rate ([note](../formalisations/ball-rate.md))
- `BallSampling.rate_of_gapsLogLog`: Gaps `K/log log u` give a rate with RH as the only deep input ([note](../formalisations/ball-rate.md))
- `BallSampling.samplingAtZeros_of_gapsLog`: The sampling hypothesis of `BallRate` from bounded normalised gaps ([note](../formalisations/ball-rate.md))

#### `BallSharp`: Sampling at the zeros in its natural form: `Σ_{|γ| ≤ T}|V_x(ρ)|² ≥ (T/11)(log(T/N) − 7)Σ x_n² n` under RH

- `BallSharp.integral_Kc_conv`: The mass of `|D|²` against a smoothed weight ([note](../formalisations/ball-rate.md))
- `BallSharp.sharp_bound_slack`: The log-growth bound, keeping Landau's slack ([note](../formalisations/ball-rate.md))
- `BallSharp.sampling_log`: Sampling at the zeros in its natural form ([note](../formalisations/ball-rate.md))
- `BallSharp.sampling_log_clean`: The clean form ([note](../formalisations/ball-rate.md))
- `BallSharp.sampling_e8`: Sampling from `T ≥ e⁸N` ([note](../formalisations/ball-rate.md))
- `BallSharp.rate_sharp`: The rate under RH ([note](../formalisations/ball-rate.md))
- `BallSharp.rate_slack`: The rate, keeping Landau's slack ([note](../formalisations/ball-rate.md))

#### `BallSilent`: No Dirichlet polynomial of length `N` vanishes at every zero up to height `2000N` (RH)

- `BallSilent.eq_zero_of_silent`: No real polynomial of length `N` is silent at the zeros up to height `2000N` ([note](../formalisations/ball-rate.md))
- `BallSilent.dirichlet_eq_zero`: No Dirichlet polynomial of length `N` vanishes at every zero up to height `2000N` ([note](../formalisations/ball-rate.md))

#### `BallSlice`: Two primes carry the Riemann hypothesis: positivity on the slice of `p` and `q`

- `BallSlice.irrational_log_div`: `log p/log q` is irrational
- `BallSlice.dense_log_pair`: `ℤ·log p + ℤ·log q` is dense in `ℝ`
- `BallSlice.re_eq_zero_of_dense_set`: Twin positivity on a dense set puts every pole on the imaginary axis
- `BallSlice.rh_iff_bound_pair`: The Riemann hypothesis is the lower Weil bound on the slice of two primes
- `BallSlice.rh_iff_two_three`: For `2` and `3`
- `BallSlice.rh_iff_posDefOn_pair`: The Riemann hypothesis is positive-definiteness on the slice of two primes
- `BallSlice.rh_iff_weil_bound_pair`: The Riemann hypothesis is the upper Weil bound for the divisors of the slice
- `BallSlice.rh_iff_castelnuovo_severi_pair`: The Riemann hypothesis is Castelnuovo–Severi for the divisors of the slice

#### `BallSlopeLattice`: The orbit lattice as an Arakelov lattice: its slopes, and multiplication by `k`

- `BallSlope.form_pos`: Under RH the orbit form is positive definite
- `BallSlope.OrbitSpace.covol_ge`: The covolume bound
- `BallSlope.OrbitSpace.covol_sq_ge`: Hadamard for the orbit lattice
- `BallSlope.OrbitSpace.covol_top`: `covol Λ_N = √det G_N`.
- `BallSlope.OrbitSpace.deg_top`: The Arakelov degree of `Λ_N`
- `BallSlope.OrbitSpace.det_ge`: The Gram determinant
- `BallSlope.OrbitSpace.inner_mulMap`: Multiplication by `k` is a similitude of ratio `√k`
- `BallSlope.OrbitSpace.norm_mulMap`: `‖kx‖ = √k·‖x‖`.
- `BallSlope.OrbitSpace.norm_mulMapL_le`: Multiplication by `k` has height `½·log k`
- `BallSlope.OrbitSpace.bost_mul`: Bost's inequality for multiplication by `k`
- `BallSlope.OrbitSpace.rk_img_mul`: Multiplication by `k` keeps ranks
- `BallSlope.OrbitSpace.deg_img_mul`: The degree shift
- `BallSlope.OrbitSpace.mul_frame`: The frame inequality for the multiplications
- `BallSlope.OrbitSpace.maxSlope`: The maximal slope of the orbit lattice

#### `BallTower`: The ball tower from integers and primes (formalised)

- `BallTower.ballVol_lt_five`: The ball volume is largest in dimension 5
- `BallTower.sphereArea_lt_seven`: The sphere area is largest in dimension 7 (the sphere `S⁶`)
- `BallTower.completing_factor_unique`: Uniqueness of the completing factor

#### `BallUnitary`: The dilations of the ball orbit are unitary, and have no wandering vector

- `BallUnitary.weights_eq_zero`: A discrete measure on the circle with vanishing Fourier coefficients is zero
- `BallUnitary.dil_apply`: `U(t)` multiplies the coordinate of `ρ` by `e^{iγt}`.
- `BallUnitary.dil_add`: `U(s + t) = U(s)U(t)`
- `BallUnitary.dil_zpow`: `U(t)^k = U(kt)`
- `BallUnitary.dil_single`: The spectrum of `U(t)` is pure point
- `BallUnitary.not_wandering_zpow`: `U(t)` has no wandering vector, over `ℤ`
- `BallUnitary.not_wandering`: `U(t)` has no wandering vector
- `BallUnitary.Up_not_wandering`: `U_p` has no wandering vector
- `BallUnitary.Up_eq_phi`: Under RH, `U_p = φ_p/√p`
- `BallUnitary.Up_orbit`: `U_p(w_r) = w_{pr}/√p`
- `BallUnitary.inner_orbit`: The orbit's Gram matrix

#### `BallUpper`: The upper bound for the rate: the mean value from above, and the alternating vector

- `BallUpper.tail_le`: The alternating tail by Abel summation ([note](../formalisations/ball-rate.md))
- `BallUpper.upper_mean`: The mean value from above ([note](../formalisations/ball-rate.md))
- `BallUpper.mean_xa_le`: The mean value at the alternating vector, from above ([note](../formalisations/ball-rate.md))
- `BallUpper.form_xa_le`: The form of the alternating vector ([note](../formalisations/ball-rate.md))

#### `BallWeil`: The Riemann hypothesis in Weil's form: Castelnuovo–Severi for divisors built from the primes

- `BallWeil.inter_one`: `D_1² = 2 − K_H(1)`
- `BallWeil.inter_mul`: Multiplication by `k` acts like a Frobenius of degree `k`
- `BallWeil.two_deg_sub_selfInt`: The fibres cancel
- `BallWeil.form_eq_norm_sq`: The form is a squared norm in every realization of `K_H` *paper* ([note](../formalisations/ball-rate.md))
- `BallWeil.rh_iff_form`: RH is the positivity of the form on integer vectors *paper* ([note](../formalisations/ball-rate.md))
- `BallWeil.rh_iff_castelnuovo_severi`: The Riemann hypothesis is the Castelnuovo–Severi inequality for the divisors `D_n`
- `BallWeil.rh_iff_hodge_index`: The Riemann hypothesis is the Hodge index theorem for the divisors `D_n`
- `BallWeil.weil_bound`: The Weil bound
- `BallWeil.rh_iff_weil_bound`: The upper Weil bound gives the Riemann hypothesis *paper*
- `BallWeil.rh_of_pivots`: The orbit-lattice conjecture implies the Riemann hypothesis *paper* ([note](../formalisations/ball-rate.md))

#### `BallWindowBridge`: The ball kernel and the rebuild's ramp error

- `BallWindow.kappa_eq`: The archimedean constant
- `BallWindow.kappa_eq_digamma`: `κ = ψ(½)`
- `BallWindow.archH_add_cosh_le`: The archimedean term less its growth is bounded
- `BallWindow.kerHψ_sub_ramp`: The bridge, exactly
- `BallWindow.abs_kerHψ_sub_ramp_le`: The ball kernel is the ramp error of `ζ`, up to a bounded term
- `BallWindow.abs_kerH_sub_ramp_le`: The two names of the kernel agree on `(0, ∞)`, so the bridge holds for `K_H` itself.
- `BallWindow.norm_kerH_le_of_rh`: Under RH, `‖K_H(x)‖ ≤ ‖K_H(1)‖`
- `BallWindow.abs_zetaRamp_le_of_rh`: Von Koch's bound for the ramp, under RH
- `WindowGRH.rh_iff_zetaWindowBound`: RH is the frontier for `ζ` alone
- `WindowGRH.riemannHypothesis_of_zetaWindowLowerBound`: The Riemann hypothesis from the mirror frontier
- `WindowGRH.rh_iff_zetaWindowLowerBound`: RH is the mirror frontier for `ζ`

#### `BohrJoins`: The geometric picture joined to the library

- `BohrJoins.shell_unconditional`: Unconditionally
- `BohrJoins.shell_radii_tendsto`: In the limit no shell short of the sphere constrains the radius
- `BohrJoins.zero_pair_of_not_RH`: If RH fails, some zero pair straddles the sphere
- `BohrJoins.completed_eq_sphereArea_bohr`: The ball tower and the Bohr lift in one identity

#### `BohrLandauCore`: For every w > 0, almost every zero lies within w of the critical line

- `BohrLandauCore.tendsto_NX_div_of_lower`: For every `w > 0`, almost every zero lies within `w` of the critical line

#### `BohrSphere`: The critical line is the unit sphere of the Bohr lift

- `BohrSphere.riemannHypothesis_iff_mem_sphere`: For every nonempty finite set of primes, RH says that every nontrivial zero lies on the unit sphere. ([note](../formalisations/weil-positivity.md))
- `BohrSphere.riemannHypothesis_iff_tendsto`: The same in the limit. ([note](../formalisations/weil-positivity.md))

#### `BohrTorus`: The Bohr torus: Vinogradov's orthogonality on the lift of a vertical line

- `BohrTorus.eq_zero_of_sum_log`: The logarithms of distinct primes are linearly independent over `ℤ`
- `BohrTorus.tendsto_mean_character`: The character means along the Bohr line
- `BohrTorus.sum_norm_sq_torus`: Every point of the torus has the same norm
- `BohrTorus.prod_eq_iff_map_eq`: The multiplicative system is rigid at every `ℓ`
- `BohrTorus.agree_not_rigid`: The additive system is not rigid beyond its dimension
- `BohrTorus.tendsto_mean_moment_rearrangements`: The limiting means of `|Σ_{p∈F} p^{−it}|^{2ℓ}` count the pairs of rearrangements

#### `BranchConst`: The branching constant is nonzero, and the Fock projection exists

- `PeriodTarget.antitone_of_interlace_right`: Interlacing makes `σ` antitone ([note](../formalisations/alpoge-rh.md))
- `PeriodTarget.brConst_ne_zero`: The branching constant is nonzero under interlacing ([note](../formalisations/alpoge-rh.md))
- `PeriodTarget.exists_isFockProj`: The Fock projection exists ([note](../formalisations/alpoge-rh.md))

#### `CAClosed`: The closed forms `c₀ = −¼ log(27/4)` and `c₁ = ¾ log(3/4)`

- `CAClosed.cA_zero`: `c₀ = −¼ log(27/4)` ([note](../formalisations/d2-density.md))
- `CAClosed.cA_one`: `c₁ = ¾ log(3/4)` ([note](../formalisations/d2-density.md))

#### `CMEquiv`: CM equivariance for `ω`, and the classification `be ≃ c·serAB` without the hermitian input

- `CMEquiv.sgStar_omK0_mul`: The CM product formula ([note](../formalisations/alpoge-rh.md))
- `CMEquiv.cm_equiv`: CM equivariance ([note](../formalisations/alpoge-rh.md))
- `CMEquiv.be_simeq_serAB_cm`: The classification without `IsHerm` ([note](../formalisations/alpoge-rh.md))
- `CMEquiv.isHerm_be_cm`: The hermitian property of `be` for the CM curve, proved ([note](../formalisations/alpoge-rh.md))
- `CMEquiv.be_classification_cm_omega`: The classification for the CM curve without the hermitian input ([note](../formalisations/alpoge-rh.md))

#### `CMFormalBiadd`: The formal Gaussian at an inert prime: biadditivity of `be`, the translates, and `c·serAB`

- `CMFormalBiadd.weierODE_lattice`: The formal differential equation for the lattice ([note](../formalisations/alpoge-rh.md))
- `CMFormalBiadd.addLaw_lattice`: The formal addition law for the lattice ([note](../formalisations/alpoge-rh.md))
- `CMFormalBiadd.addLaw_weierODE_map`: The formal identities hold for the image of every lattice ([note](../formalisations/alpoge-rh.md))
- `CMFormalBiadd.isInt_rhoLT`: `ρ = ε²T²℘(z(T))` is integral ([note](../formalisations/alpoge-rh.md))
- `CMFormalBiadd.parallelogram`: The parallelogram law ([note](../formalisations/alpoge-rh.md))
- `CMFormalBiadd.be_symm`: `be` is symmetric ([note](../formalisations/alpoge-rh.md))
- `CMFormalBiadd.be_biadd`: Biadditivity of the Gaussian pairing ([note](../formalisations/alpoge-rh.md))
- `CMFormalBiadd.be_biadd_cm`: Biadditivity for the CM curve at an inert prime ([note](../formalisations/alpoge-rh.md))
- `CMFormalBiadd.serAB_biadd`: The explicit Gaussian is biadditive ([note](../formalisations/alpoge-rh.md))
- `CMFormalBiadd.isInt_translate`: The translate in Lubin–Tate coordinates is an integral unit ([note](../formalisations/alpoge-rh.md))
- `CMFormalBiadd.th0_eq_exp_neg_ph_mul`: `th0 = exp(−ph)·U` in Lubin–Tate coordinates ([note](../formalisations/alpoge-rh.md))
- `CMFormalBiadd.isHerm_C_mul_serAB`: `c·serAB` is hermitian ([note](../formalisations/alpoge-rh.md))
- `CMFormalBiadd.be_classification`: The classification `be ≃ c·serAB` ([note](../formalisations/alpoge-rh.md))
- `CMFormalBiadd.be_classification_cm`: The classification for the CM curve ([note](../formalisations/alpoge-rh.md))

#### `CMFormalGauss`: The uniqueness half of the formal-Gaussian classification

- `CMFormalGauss.gauss_structure`: The structure theorem ([note](../formalisations/alpoge-rh.md))
- `CMFormalGauss.gaussClass_of_isClosed`: The uniqueness half of the classification, proved ([note](../formalisations/alpoge-rh.md))
- `CMFormalGauss.gaussClass_unramC`: `GaussClass` holds for `unramC` ([note](../formalisations/alpoge-rh.md))
- `CMFormalGauss.be_classification_cm'`: The classification for the CM curve without `GaussClass` ([note](../formalisations/alpoge-rh.md))
- `CMFormalGauss.be_classification_cm_bdd`: The classification for the CM curve under the bounded-coefficient form of the hermitian input ([note](../formalisations/alpoge-rh.md))

#### `CMFormalGroup`: The Lubin–Tate formal group at an inert prime: the integral group law, Dwork's converse, the formal Gaussian

- `CMFormalInert.isIntK_expLT_subst`: Hazewinkel's functional-equation lemma ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.logLT_subst_ltAdd`: The logarithm of the group law ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.isIntK_ltAdd`: The Lubin–Tate group law is integral ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.isDivK_of_isIntK_exp`: Dwork's converse ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.simeq_zero_iff_dwork`: Dwork's criterion for `≃`, both directions ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.C_mul_X_mul_exp_neg_ph`: `ph` is minus the logarithm of the formal `Σ*` ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.constantCoeff_be`: `be` has no constant term ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.isIntK_of_pow_eq`: Prime-to-`ℓ` roots of integral series are integral ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.map_be`: The Gaussian pairing is carried to the Gaussian pairing ([note](../formalisations/alpoge-rh.md))

#### `CMFormalInert`: The formal group of a CM curve at an inert prime: the Lubin–Tate exponential and the formal Gaussian

- `CMFormalInert.expLT_subst_logLT`: `e` is a left inverse ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.expLT_eq`: The exponential in terms of its integral model ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.pow_mul_coeff_expLT`: The coefficients of the exponential ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.coeff_expLT_eq_zero`: Support of the exponential ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.norm_coeff_expLT_le`: The Lubin–Tate exponential bound ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.norm_coeff_subst_expLT_le`: The divided-power comparison in `ℂ_ℓ` ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.norm_factorial_mul_coeff_subst_expLT_le`: The jets of a Lubin–Tate-integral series ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.exists_ltCoord`: Lubin–Tate coordinates ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.cm_inert_jets`: The CM curve at an inert prime ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.dwork`: Dwork's lemma ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.Simeq.refl`: `≃` is reflexive ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.Simeq.symm`: `≃` is symmetric ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.Simeq.trans`: `≃` is transitive ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.Simeq.add`: `≃` is additive ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.Simeq.neg`: `≃` is stable under negation ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.simeq_iff_sub`: `f ≃ g` iff `f − g ≃ 0` ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.Simeq.subst`: `≃` is stable under integral substitution ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.simeq_smul_ell`: `ℓ·(integral) ≃ 0` ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.simeq_zero_of_dwork`: Dwork's criterion for `≃` ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.coeff_serAB_herm`: `serAB` is hermitian ([note](../formalisations/alpoge-rh.md))
- `CMFormalInert.expand_serAB_add_smul`: The Frobenius defect of `serAB` ([note](../formalisations/alpoge-rh.md))

#### `CMHost`: The CM host of a setting

- `ZetaBalance.Setting.f_eq`: `f = |Φ| = 2|A|`. ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.Setting.card_gal`: `|Gal(E/ℚ)| = [E  ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.Setting.τ_eq`: `τ` does not depend on the lift ([note](../formalisations/alpoge-rh.md))

#### `CMThetaJets`: The jets of the one-variable CM theta, with Legendre's relation proved

- `CMThetaOne.zetaW_half'`: Masser's half-period identity ([note](../formalisations/alpoge-rh.md))
- `CMThetaOne.th0_taylor'`: The Hurwitz formula for `th0` ([note](../formalisations/alpoge-rh.md))
- `CMThetaOne.th0_jets_mem'`: The jets of `th0` are polynomials over `ℤ` in `g₂/2`, `℘(t)`, `s₂` ([note](../formalisations/alpoge-rh.md))
- `CMThetaOne.th0_jets_mem_closure'`: The jets of `th0` lie in `ℤ[g₂/2, ℘(t), s₂]` ([note](../formalisations/alpoge-rh.md))
- `CMThetaOne.th0_jets_mem_range'`: The jets of `th0` lie in `σ₀(K)` ([note](../formalisations/alpoge-rh.md))
- `CMThetaOne.th0_jets_isAlgebraic'`: The jets of `th0` are algebraic ([note](../formalisations/alpoge-rh.md))
- `CMThetaOne.th0_jets_int'`: The jets of `th0` are `ℓ`-integral ([note](../formalisations/alpoge-rh.md))
- `CMThetaOne.canon_jets_isAlgebraic'`: The canonical jets are algebraic ([note](../formalisations/alpoge-rh.md))
- `CMThetaOne.canon_jets_int'`: The canonical jets are `ℓ`-integral ([note](../formalisations/alpoge-rh.md))
- `CMThetaOne.canon_jets_mem_range'`: The canonical jets lie in `σ₀(K)` ([note](../formalisations/alpoge-rh.md))

#### `CMThetaOne`: The one-variable CM theta by the Hurwitz route

- `CMThetaOne.hasDerivAt_zetaW`: `ζ_W′ = −℘` ([note](../formalisations/alpoge-rh.md))
- `CMThetaOne.hasDerivAt_sigmaW`: `σ_W′ = σ_W·ζ_W` off the lattice ([note](../formalisations/alpoge-rh.md))
- `CMThetaOne.eqOn_deriv_derivWeierstrassP`: The second-order equation `℘″ = 6℘² − g₂/2` ([note](../formalisations/alpoge-rh.md))
- `CMThetaOne.zetaW_half`: Masser's half-period identity
- `CMThetaOne.th0L_zero`: `th0(0) = 1` ([note](../formalisations/alpoge-rh.md))
- `CMThetaOne.th0_jets_mem`: The jets of `th0` are polynomials over `ℤ` in `g₂/2`, `℘(t)`, `s₂`
- `CMThetaOne.th0_jets_mem_closure`: The jets of `th0` lie in `ℤ[g₂/2, ℘(t), s₂]`
- `CMThetaOne.th0_taylor`: The Hurwitz formula for `th0`
- `CMThetaOne.th0_jets_mem_range`: The jets of `th0` lie in `σ₀(K)`
- `CMThetaOne.th0_jets_isAlgebraic`: The jets of `th0` are algebraic
- `CMThetaOne.th0_jets_int`: The jets of `th0` are `ℓ`-integral
- `CMThetaOne.canon_jets_isAlgebraic`: The canonical jets are algebraic
- `CMThetaOne.canon_jets_int`: The canonical jets are `ℓ`-integral
- `CMThetaOne.canon_jets_mem_range`: The canonical jets lie in `σ₀(K)`

#### `CMTorsion`: CM equivariance and the classification `be ≃ c·serAB` without the torsion input

- `CMTorsion.cm_equiv'`: CM equivariance without the torsion input ([note](../formalisations/alpoge-rh.md))
- `CMTorsion.be_simeq_serAB_cm'`: The classification without `IsHerm` and without the torsion input ([note](../formalisations/alpoge-rh.md))
- `CMTorsion.isHerm_be_cm_classical`: The hermitian property of `be` for the CM curve from the classical CM inputs alone ([note](../formalisations/alpoge-rh.md))
- `CMTorsion.be_classification_cm_classical`: The classification for the CM curve from the classical CM inputs alone ([note](../formalisations/alpoge-rh.md))

#### `CapacitySpan`: Capacity-constrained spans of the path basis (T3)

- `CapacitySpan.gcomp_top_linearIndependent`: (E3) Top components are independent ([note](../formalisations/alpoge-rh.md))
- `CapacitySpan.repr_eq_zero_of_mem_capSet`: (T3, coefficient form) ([note](../formalisations/alpoge-rh.md))
- `CapacitySpan.capSet_eq_span`: (T3) The capacity set is the span of the admissible path polynomials ([note](../formalisations/alpoge-rh.md))
- `CapacitySpan.capSet_image_map`: Reduction ([note](../formalisations/alpoge-rh.md))

#### `CapacityWeights`: Capacity-constrained spans of the path basis (T3)

- `CapacitySpan.valS_pathPoly`: V4 (`val`) ([note](../formalisations/alpoge-rh.md))
- `CapacitySpan.topS_pathPoly`: V4 (`top`) ([note](../formalisations/alpoge-rh.md))
- `CapacitySpan.span_subset_capSet`: The easy inclusion over any ring ([note](../formalisations/alpoge-rh.md))
- `CapacitySpan.finrank_capSpan`: Dimension = chain sum ([note](../formalisations/alpoge-rh.md))
- `CapacitySpan.card_capOK`: The chain sum ([note](../formalisations/alpoge-rh.md))
- `CapacitySpan.mem_capSet_map_iff`: Saturation ([note](../formalisations/alpoge-rh.md))

#### `CertInstances`: The certificate theorems as instances of the weighted certificate

- `CertInstances.weilQ_ge_of_cert'`: `PoleRelax.weilQ_ge_of_cert`, verbatim statement, as the `(K, N, T) = (2, 6, 3.033953)` instance.
- `CertInstances.weilQ_ge_of_certP'`: `PrimeRelax.weilQ_ge_of_certP`, verbatim statement, as the `(K, N, T) = (3, 60, 5.098076)` instance.

#### `ChainCanon`: The canonical theta of the chain

- `ChainCanon.discr_cmLat`: `Δ(Lc) = 1` ([note](../formalisations/alpoge-rh.md))
- `ChainCanon.tC_spec`: `t = δ/2` is a 2-torsion point killed by neither `(1 ± √−d)/2` ([note](../formalisations/alpoge-rh.md))
- `ChainCanon.sC_pos`: `s > 0` ([note](../formalisations/alpoge-rh.md))
- `ChainCanon.slice_slot0`: The slices of `(v, 0, 0, 0)` ([note](../formalisations/alpoge-rh.md))
- `ChainCanon.isTheta0_canonPin_iff`: `bigG` is the `G` of `IsTheta0` ([note](../formalisations/alpoge-rh.md))
- `ChainCanon.mem_ideA`: `x ∈ 𝔟⁻¹` iff `xy` is integral for every `y ∈ 𝔟` ([note](../formalisations/alpoge-rh.md))

#### `ChainData`: Chain data, the level map, the joint projectors and the membership condition

- `ChainData.letES_X`: `E_{ab}` on a generator ([note](../formalisations/alpoge-rh.md))
- `ChainData.letES_comm`: The commutation relations ([note](../formalisations/alpoge-rh.md))
- `ChainData.isWH_derivation`: Derivations shifting weights ([note](../formalisations/alpoge-rh.md))
- `ChainData.letES_X_isWH`: `E_{ab}` shifts the weight by `e_a − e_b` ([note](../formalisations/alpoge-rh.md))
- `ChainData.letES_X_isWH_row`: `E_{ab}` keeps the letter multidegree ([note](../formalisations/alpoge-rh.md))
- `ChainData.letES_diag_X`: `E_{aa}` on a generator ([note](../formalisations/alpoge-rh.md))
- `ChainData.letES_diag_of_isWH`: `E_{aa}` on a weight vector ([note](../formalisations/alpoge-rh.md))
- `ChainData.letterRep`: The `gl_n` action on letter polynomials through the letters of `S` ([note](../formalisations/alpoge-rh.md))
- `ChainData.finiteDimensional_LHom`: The multidegree components are finite-dimensional ([note](../formalisations/alpoge-rh.md))
- `ChainData.letterRep_stable`: The multidegree components are stable ([note](../formalisations/alpoge-rh.md))
- `ChainData.modelMap`: The model map ([note](../formalisations/alpoge-rh.md))
- `ChainData.IsY`: `𝒴_{a,b}(G)` ([note](../formalisations/alpoge-rh.md))
- `ChainData.HCond`: `H(C)` ([note](../formalisations/alpoge-rh.md))
- `ChainData.Dm`: `D_m = (Σ_j (nL j + 1))·e₁` ([note](../formalisations/alpoge-rh.md))
- `ChainData.Dl`: `D_l = J(r − 1)·e₁` ([note](../formalisations/alpoge-rh.md))
- `ChainData.κp`: `κ_p = Σ_x r·ℓ(d_x)` ([note](../formalisations/alpoge-rh.md))
- `ChainData.n₀`: `n₀ = v_p(∏_x d_x!)/2` ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.Mem`: Membership ([note](../formalisations/alpoge-rh.md))

#### `ChainHeis`: The Heisenberg data and the determinant ideles of the chain

- `ChainHeis.isReps_repsOf`: `repsOf` is a set of representatives ([note](../formalisations/alpoge-rh.md))
- `ChainHeis.zero_mem_repsOf`: `0` is the representative of the zero class ([note](../formalisations/alpoge-rh.md))
- `ChainHeis.card_repsOf`: There are `[Λ₂ : Λ₁ ∩ Λ₂]` representatives ([note](../formalisations/alpoge-rh.md))
- `ChainHeis.xdPin_xdU`: The explicit Heisenberg data are the pinned ones ([note](../formalisations/alpoge-rh.md))
- `ChainHeis.not_evenPos_comp_conj`: Conjugate positions are not both even ([note](../formalisations/alpoge-rh.md))
- `ChainHeis.evenPos_or_comp_conj`: At a split place one of two conjugate positions is even ([note](../formalisations/alpoge-rh.md))
- `ChainHeis.unif_spec`: It is a uniformiser ([note](../formalisations/alpoge-rh.md))
- `ChainHeis.isIdeleFam_detComp`: The components of `dIU` form an idele ([note](../formalisations/alpoge-rh.md))

#### `ChainLocal`: The local data of the Stage-U theta chain at the level places `SG`

- `ChainLocal.ideleOf_apply`: The components of `ideleOf x` ([note](../formalisations/alpoge-rh.md))
- `ChainLocal.isLocAt_unique`: An idele is determined by being single-place at `P` with a given component ([note](../formalisations/alpoge-rh.md))
- `ChainLocal.eq_idAtE`: It is the only such idele ([note](../formalisations/alpoge-rh.md))
- `ChainLocal.psi0_add`: `ψ₀` is additive ([note](../formalisations/alpoge-rh.md))
- `ChainLocal.locOk`: The local parameters at `SG` realise `ThetaVol.LocOk` ([note](../formalisations/alpoge-rh.md))
- `ChainLocal.levG_spec`: The level group is `∏_w red_w(prX(R1 ∩ J_w))` ([note](../formalisations/alpoge-rh.md))
- `ChainLocal.levU_zero`: Step 0 has the upper unitriangular group ([note](../formalisations/alpoge-rh.md))
- `ChainLocal.levU_of_ne_zero`: The later steps have the sharp group ([note](../formalisations/alpoge-rh.md))

#### `CmAsm`: Quadrature of `∫₀¹ wψ(30s) jₙ(15s) jₘ(15s) ds` against the piecewise model and the Bessel polynomials

- `CmAsm.I_err`

#### `CmBessel`: Polynomial enclosure of `jₙ(15 s)` on `s ∈ [0,1]` (input to the `C^ψ` quadrature)

- `CmBessel.cos_tay`
- `CmBessel.jP_s`

#### `CmEncP`: `CmEnc` discharged for both sectors: unconditional positivity of the Weil form at `L = 1/2`

- `CmFin.cmEnc_even`
- `CmFin.cmEnc_odd`
- `CmFin.L05_even_uncond`: Unconditional even-sector positivity at `L = 1/2`
- `CmFin.L05_odd_uncond`: Unconditional odd-sector positivity at `L = 1/2`

#### `CmFinA`: The entry theorem: a passing rational row check gives `|Cm wψ n m − c| ≤ εc`

- `CmFin.entry`

#### `CmGlob`: Global part of the model and the pointwise bound for `wψ(30 s)`

- `CmGlob.w_model`

#### `CmMomProof`: The rounded moments `ν̂` are within `128·2^-128` of the exact model moments

- `CmMom.nu_err`

#### `CmWD`: The piecewise model with data coefficients, and the uniform pointwise bound `εw`

- `CmWD.w_data`

#### `Concave`: Pólya's theorem for even concave probes, with no representation hypothesis

- `WeilForm.realRooted_of_ae_concaveOn`: For probes ([note](../formalisations/weil-positivity.md))

#### `CrossCriteria`: GRH modulo real zeros, and the missing Props stated

- `CrossCriteria.rh_of_liouville_theta`: RH from one-sided Liouville bounds at every exponent `θ > ½` ([note](../formalisations/weil-positivity.md))

#### `CubeBall`: The infinite cube and the infinite ball are different objects

- `CubeBall.no_isometry_cube`: For every `n ≥ 2` the cube `[−1, 1]ⁿ` has no isometric copy in an inner product space
- `CubeBall.cube_distortion`: The cube against any ball, in dimension `n`
- `CubeBall.tendsto_ball_div_cube`: The Euclidean ball's share of the cube tends to `0`
- `CubeBall.norm_zCube_eq_one_iff`: The cube's surface is the line `Re s = 0`
- `CubeBall.line_inside_cube_not_in_ell2`: The critical line lies strictly inside the infinite cube, and outside `ℓ²`
- `CubeBall.vLp_mem_sphere_iff`: For every `ℓ^r` norm, `1 ≤ r ≤ ∞`, the cube's included, the normalised Bohr vector lies on the unit sphere if and only if `Re s = ½`
- `CubeBall.exists_unit_seq_tendsto_inner`: In infinite dimension every point of the closed unit ball is a weak limit of points of the unit sphere
- `CubeBall.tendsto_inner_ellUnit`: The norm is not weakly continuous
- `CubeBall.isEmpty_homeomorph_ball_hilbertCube`: So, with the norm topology, the infinite ball is not homeomorphic to the Hilbert cube

#### `CubicBinomial`: Jacobi's cubic binomial congruence `C(2k, k) ≡ −L (mod p)`

- `CubicBinomial.sum_pow_mul_one_sub_pow`: The binomial sum
- `CubicBinomial.mk_choose_eq`: The congruence at a primary prime
- `CubicBinomial.choose_modEq_trace`: The congruence for a primary element of prime norm
- `CubicBinomial.choose_modEq`: Jacobi's cubic binomial congruence
- `CubicBinomial.exists_rep`: The representation exists

#### `Curvature`: Dodging D, and the curvature sum rule

- `WeilForm.rh_of_Xi_params`: RH from real parameters ([note](../formalisations/weil-positivity.md))
- `WeilForm.rh_of_dodging`: Dodging D and real-rootedness alone give RH ([note](../formalisations/weil-positivity.md))
- `WeilForm.ghat_curvature`: The curvature sum rule, real-rooted ([note](../formalisations/weil-positivity.md))
- `WeilForm.rh_of_dodging_final`: Roadmap item 1 ⇒ `RiemannHypothesis`, with dodging D alone ([note](../formalisations/weil-positivity.md))

#### `DegenerateFlat`: Degenerate ⇒ edge-flat (the converse direction, formal)

- `WeilForm.degenerate_flat_fourier`: The edge-flat structure, in Fourier form ([note](../formalisations/weil-positivity.md))
- `WeilForm.simple_iff_no_green_pair`: Formal equivalence (both directions) ([note](../formalisations/weil-positivity.md))

#### `DigammaStirling`: Explicit Stirling remainder for the digamma function

- `DigammaStirling.phiB_bounds`
- `DigammaStirling.digamma_stirling`: Explicit digamma Stirling bound
- `DigammaStirling.re_digamma_quarter` ([note](../formalisations/ball-rate.md))

#### `DirichletCharHalfPlane`: Every Dirichlet character, `L(s, χ) ≠ 0` on `Re s > 11/12`

- `Eis.LFunction_ne_zero_of_re_gt`: The half-plane `Re s > 11/12` for every Dirichlet character *paper* ([note](../formalisations/openai-half-plane.md))

#### `EightSquareResidue`: `ζ(4) = π⁴/90` from the points of `ℤ⁸` in a ball

- `EightSquareResidue.latticeCount_eight_sqrt`: Lattice count = shell sum
- `EightSquareResidue.tendsto_sum_r8`: The points of `ℤ⁸` in a ball
- `EightSquareResidue.residue_f8`: The residue at `s = 4`
- `EightSquareResidue.riemannZeta_four_of_lattice`: `ζ(4) = π⁴/90` from counting the points of `ℤ⁸` in balls

#### `EisensteinCubicRecip`: S1, part 3b: cubic reciprocity on `ℤ[ω]`

- `Eis.cub_recip`: Cubic reciprocity *paper*

#### `EisensteinIdealCount`: The ideals of `ℤ[ω]` of bounded norm

- `Eis.card_ofNorm_split`: Split
- `Eis.card_ofNorm_inert`: Inert
- `Eis.card_ofNorm_three`: Ramified

#### `EisensteinQuadRecip`: Quadratic and sextic reciprocity in `ℤ[ω]`

- `Eis.quad_recip`: Quadratic reciprocity in `ℤ[ω]`
- `Eis.quadR_neg_one`: The first supplementary law

#### `EisensteinQuadSieveFinal`: The quadratic large sieve, part 8: Theorem 2, `(E_1)` and Lemma 6.5

- `Eis.quadLargeSieve`: The companion paper's Lemma 6.5 is proved *paper* ([note](../formalisations/quadratic-large-sieve.md))

#### `EisensteinQuadSieveSep`: The quadratic large sieve, part 3: Heath-Brown's Lemmas 2 and 10

- `Eis.fBound_gcd`: Heath-Brown's Lemma 2
- `Eis.fBound_sep`: Heath-Brown's Lemma 10

#### `EllipticAdd`: The addition theorems of the Weierstrass functions

- `EllipticAdd.sigmaW_add_mul_sub`: The `σ` addition formula ([note](../formalisations/alpoge-rh.md))
- `EllipticAdd.weierstrassP_eq_iff`: `℘(z) = ℘(w)` exactly when `z ≡ ±w` ([note](../formalisations/alpoge-rh.md))
- `EllipticAdd.zetaW_add`: The addition theorem for `ζ` ([note](../formalisations/alpoge-rh.md))
- `EllipticAdd.weierstrassP_add`: The addition theorem for `℘` ([note](../formalisations/alpoge-rh.md))
- `EllipticAdd.sigmaW_two_mul`: The duplication formula ([note](../formalisations/alpoge-rh.md))
- `EllipticAdd.wpC_eq_lc`: The Laurent coefficients of `℘` are `wpC` ([note](../formalisations/alpoge-rh.md))
- `EllipticAdd.wpC_eq_G`: The Laurent coefficients of `℘` by Eisenstein series ([note](../formalisations/alpoge-rh.md))
- `EllipticAdd.hasSum_weierstrassP`: The Laurent expansion of `℘` at `0` with the coefficients `wpC` ([note](../formalisations/alpoge-rh.md))

#### `EllipticDivPoly`: The division values of `σ` and Mathlib's division polynomials

- `EllipticDivPoly.eval_ΨSq_eq_zero`: `℘(q)` is a root of `ΨSq_N` ([note](../formalisations/alpoge-rh.md))

#### `EllipticDivisor`: Elliptic functions with poles at the periods, and the translates `G_q`

- `EllipticDivisor.legendre_ne_zero`: `η₁ω₂ − η₂ω₁ ≠ 0` ([note](../formalisations/alpoge-rh.md))
- `EllipticDivisor.EllPole.exists_poly`: Elliptic functions with poles only at the periods are polynomials in `℘` and `℘′` ([note](../formalisations/alpoge-rh.md))
- `EllipticDivisor.Gq_pow_eq_poly`: `G_qᴺ` is a polynomial in `℘` and `℘′` ([note](../formalisations/alpoge-rh.md))
- `EllipticDivisor.Gq_eq_zero_iff`: The zeros of `G_q` ([note](../formalisations/alpoge-rh.md))
- `EllipticDivisor.tendsto_mul_Gq`: The pole of `G_q` at `0` is simple with residue `1` ([note](../formalisations/alpoge-rh.md))
- `EllipticDivisor.hasDerivAt_Gq_neg`: The zero of `G_q` at `−q` is simple ([note](../formalisations/alpoge-rh.md))
- `EllipticDivisor.hasDerivAt_Gq`: The logarithmic derivative of `G_q` ([note](../formalisations/alpoge-rh.md))
- `EllipticDivisor.logDeriv_Gq`: The logarithmic derivative of `G_q` as a rational function ([note](../formalisations/alpoge-rh.md))

#### `EllipticLegendre`: Legendre's relation

- `EllipticLegendre.legendre`: Legendre's relation ([note](../formalisations/alpoge-rh.md))

#### `EllipticSigma`: The Taylor series of the normalised sigma is the formal `σ*`

- `EllipticSigma.sigE_taylor`: The Taylor series of `sigE` is `exp(logSig)` ([note](../formalisations/alpoge-rh.md))
- `EllipticSigma.sgStar_taylor`: The Taylor series of `σ*` at `0` is the formal `σ*` ([note](../formalisations/alpoge-rh.md))

#### `EpsteinFlat`: Flat lattices: the Epstein zeta function of `ℤ ⊕ yℤ` has a zero off its critical line once `y > e²`

- `EpsteinFlat.hasSum_theta`: `θ_y(t) = Σ_{(m, n) ∈ ℤ²} e^{−πt(m² + y²n²)/y}`
- `EpsteinFlat.theta_inv`: `θ_y(1/t) = tθ_y(t)`
- `EpsteinFlat.Lambda_one_sub`: The functional equation
- `EpsteinFlat.differentiableAt_Lambda`: `Λ_y` is holomorphic away from its poles `s = 0` and `s = 1`.
- `EpsteinFlat.hasMellin_theta`: On `Re s > 1`, `Λ_y(s)` is the Mellin transform
- `EpsteinFlat.hasSum_Lambda`: On `Re s > 1`, `Λ_y(s) = π^{−s}Γ(s)Σ_{(m, n) ≠ 0}(Q_y(m, n)/y)^{−s}`
- `EpsteinFlat.Lambda_one`: At `y = 1`, `Λ_1(s) = 2Z(2, 2s)`
- `EpsteinFlat.Lambda_sqrt_two`: At `y = √2`, `Λ_{√2}` is the completed Epstein zeta function of `x² + 2y²`
- `EpsteinFlat.rh_one_iff`: At `y = 1`, RH for `Λ_1` is RH for `ζ` and GRH for `χ₋₄` ([note](../formalisations/weil-positivity.md))
- `EpsteinFlat.rh_sqrt_two_iff`: At `y = √2`, RH for `Λ_{√2}` is RH for `ζ` and GRH for `χ₋₈` ([note](../formalisations/weil-positivity.md))
- `EpsteinFlat.Lambda_ofReal`: `Λ_y` on the real axis
- `EpsteinFlat.tendsto_Lambda_re`: `Λ_y(σ) → −∞` as `σ → 1⁻`
- `EpsteinFlat.le_Lambda_half`: `Λ_y(½) ≥ 2√y(log y − 2)`
- `EpsteinFlat.exists_zero_off_line`: A zero off the critical line
- `EpsteinFlat.not_rh`: RH fails for the Epstein zeta function of `ℤ ⊕ yℤ` when `y > e²` ([note](../formalisations/weil-positivity.md))
- `EpsteinFlat.exists_zero_fiftyEight`: `x² + 58y²`
- `EpsteinFlat.not_rh_fiftyEight`: RH fails for `x² + 58y²` ([note](../formalisations/weil-positivity.md))

#### `EpsteinHexagonal`: The Epstein zeta function of the hexagonal lattice is the Dedekind zeta function of `ℚ(√−3)`

- `EpsteinHexagonal.rQ_eq`: The points of the hexagonal lattice on each circle
- `EpsteinHexagonal.lseries_rQ`: The Dirichlet series of `r_Q`
- `EpsteinHexagonal.hasSum_thetaQ`: `θ_Q(t) = Σ_{v ∈ ℤ²} e^{−2πtQ(v)/√3}`.
- `EpsteinHexagonal.thetaQ_inv`: `θ_Q(1/t) = tθ_Q(t)`
- `EpsteinHexagonal.LambdaQ_one_sub`: The functional equation
- `EpsteinHexagonal.differentiableAt_LambdaQ`: `Λ_Q` is holomorphic away from its poles `s = 0` and `s = 1`.
- `EpsteinHexagonal.LambdaQ_eq_of_one_lt_re`: On `Re s > 1`, `Λ_Q(s) = 6(2π/√3)^{−s}Γ(s)ζ(s)L(s, χ₋₃)`
- `EpsteinHexagonal.LambdaQ_eq`: `Λ_Q(s) = 3·√3^s ζ̂(s)Λ(s, χ₋₃)` off `s = 0, 1`
- `EpsteinHexagonal.LambdaQ_eq_zero_iff`: In the strip `0 < Re s < 1`, `Λ_Q(s) = 0` exactly when `ζ(s) = 0` or `L(s, χ₋₃) = 0`
- `EpsteinHexagonal.rh_hex_iff`: The Riemann hypothesis for the hexagonal lattice is RH for `ζ` and GRH for `χ₋₃` ([note](../formalisations/weil-positivity.md))
- `EpsteinHexagonal.rh_hex_iff_twins`: …and so it is Weil's twin criterion for `ζ_{ℚ(√−3)}` ([note](../formalisations/weil-positivity.md))

#### `EpsteinSeven`: The Epstein zeta function of `x² + xy + 2y²` is the Dedekind zeta function of `ℚ(√−7)`

- `EpsteinSeven.ι_surjective`: The ring of integers of `ℚ(√−7)` is `ℤ[ω]`
- `EpsteinSeven.isSquare_neg_seven_iff`: Quadratic reciprocity for `−7`
- `EpsteinSeven.rA_eq`: The ideal count of `ℚ(√−7)`
- `EpsteinSeven.rQ_eq`: The points of `x² + xy + 2y²` on each ellipse
- `EpsteinSeven.lseries_rQ`: The Dirichlet series of `r_Q`
- `EpsteinSeven.hasSum_thetaQ`: `θ_Q(t) = Σ_{v ∈ ℤ²} e^{−2πtQ(v)/√7}`.
- `EpsteinSeven.thetaQ_inv`: `θ_Q(1/t) = tθ_Q(t)`
- `EpsteinSeven.LambdaQ_one_sub`: The functional equation
- `EpsteinSeven.differentiableAt_LambdaQ`: `Λ_Q` is holomorphic away from its poles `s = 0` and `s = 1`.
- `EpsteinSeven.LambdaQ_eq_of_one_lt_re`: On `Re s > 1`, `Λ_Q(s) = 2(2π/√7)^{−s}Γ(s)ζ(s)L(s, χ₋₇)`
- `EpsteinSeven.LambdaQ_eq`: `Λ_Q(s) = √7^s ζ̂(s)Λ(s, χ₋₇)` off `s = 0, 1`
- `EpsteinSeven.LambdaQ_eq_zero_iff`: In the strip `0 < Re s < 1`, `Λ_Q(s) = 0` exactly when `ζ(s) = 0` or `L(s, χ₋₇) = 0`
- `EpsteinSeven.rh_iff`: The Riemann hypothesis for `x² + xy + 2y²` is RH for `ζ` and GRH for `χ₋₇` ([note](../formalisations/weil-positivity.md))
- `EpsteinSeven.rh_iff_twins`: …and so it is Weil's twin criterion for `ζ_{ℚ(√−7)}` ([note](../formalisations/weil-positivity.md))

#### `EpsteinTwo`: The Epstein zeta function of `x² + 2y²` is the Dedekind zeta function of `ℚ(√−2)`

- `EpsteinTwo.ι_surjective`: The ring of integers of `ℚ(√−2)` is `ℤ[√−2]`
- `EpsteinTwo.rA_eq`: The ideal count of `ℚ(√−2)`
- `EpsteinTwo.rQ_eq`: The points of `x² + 2y²` on each ellipse
- `EpsteinTwo.lseries_rQ`: The Dirichlet series of `r_Q`
- `EpsteinTwo.hasSum_thetaQ`: `θ_Q(t) = Σ_{v ∈ ℤ²} e^{−πtQ(v)/√2}`.
- `EpsteinTwo.thetaQ_inv`: `θ_Q(1/t) = tθ_Q(t)`
- `EpsteinTwo.LambdaQ_one_sub`: The functional equation
- `EpsteinTwo.differentiableAt_LambdaQ`: `Λ_Q` is holomorphic away from its poles `s = 0` and `s = 1`.
- `EpsteinTwo.LambdaQ_eq_of_one_lt_re`: On `Re s > 1`, `Λ_Q(s) = 2(π/√2)^{−s}Γ(s)ζ(s)L(s, χ₋₈)`
- `EpsteinTwo.LambdaQ_eq`: `Λ_Q(s) = √8^s ζ̂(s)Λ(s, χ₋₈)` off `s = 0, 1`
- `EpsteinTwo.LambdaQ_eq_zero_iff`: In the strip `0 < Re s < 1`, `Λ_Q(s) = 0` exactly when `ζ(s) = 0` or `L(s, χ₋₈) = 0`
- `EpsteinTwo.rh_iff`: The Riemann hypothesis for `x² + 2y²` is RH for `ζ` and GRH for `χ₋₈` ([note](../formalisations/weil-positivity.md))
- `EpsteinTwo.rh_iff_twins`: …and so it is Weil's twin criterion for `ζ_{ℚ(√−2)}` ([note](../formalisations/weil-positivity.md))

#### `EuclidLattice`: Euclidean lattices and their slopes

- `EuclidLattice.supClosed`: Saturated sums of sublattices of minimal slope at least `θ` have minimal slope at least `θ`. ([note](../formalisations/alpoge-rh.md))
- `EuclidLattice.bost`: Bost's inequality ([note](../formalisations/alpoge-rh.md))
- `EuclidLattice.frame`: Euclidean frames ([note](../formalisations/alpoge-rh.md))

#### `EulerGammaBinet`: Euler's constant to seven digits, from Binet's formula

- `Electron.eulerMascheroni_bounds`: Euler's constant to seven digits

#### `ExplicitBridge`: The explicit-formula bridge: `weilQ` is the zero side of Weil's explicit formula

- `WeilForm.weilQ_symbol`: The symbol form ([note](../formalisations/weil-positivity.md))

#### `FermatCubicCount`: Gauss's count of `x³ + y³ = 1` modulo `p`

- `FermatCubicCount.card_cube_roots`: Cube roots counted by a cubic character
- `FermatCubicCount.card_eq_jacobiSum`: The Jacobi-sum count
- `FermatCubicCount.card_eq_trace`: Gauss's count at a primary element
- `FermatCubicCount.card_eq`: Gauss's count of `x³ + y³ = 1` (mod p)
- `FermatCubicCount.card_modEq`: The count modulo `p`, by Jacobi's binomial coefficient
- `FermatCubicCount.card_eq_of_mod_three_ne_one`: `p` solutions when `p ≢ 1 (mod 3)`
- `FermatCubicCount.card_infinity_eq`: Three points at infinity
- `FermatCubicCount.card_infinity_eq_of_mod_three_ne_one`: One point at infinity
- `FermatCubicCount.card_proj_eq`: The projective Fermat cubic
- `FermatCubicCount.card_proj_eq_of_mod_three_ne_one`: The projective Fermat cubic
- `FermatCubicCount.abs_sub_le`: The Hasse–Weil bound for the Fermat cubic

#### `FirstAssembly`: The first local theorem: assembly from the flat-weight ranks (L5, layer 1)

- `FirstAssembly.goodSys_le`: Sub-systems ([note](../formalisations/alpoge-rh.md))
- `FirstAssembly.goodSys_split`: Splitting the good systems of the tensor ([note](../formalisations/alpoge-rh.md))
- `FirstAssembly.key_ineq`: The key inequality ([note](../formalisations/alpoge-rh.md))
- `FirstAssembly.boxSum_kappaF_le`: The box sum of `κ_F` on a shifted window ([note](../formalisations/alpoge-rh.md))
- `FirstAssembly.llp_first`: The per-weight assembly ([note](../formalisations/alpoge-rh.md))
- `FirstAssembly.first_local`: The first local theorem (L5) ([note](../formalisations/alpoge-rh.md))

#### `FirstCloud`: The cloud step: from the flat weights to the actual top weights (L5, A-N15–N17)

- `FirstCloud.cloudStep`: The cloud step ([note](../formalisations/alpoge-rh.md))
- `FirstCloud.first_local''`: The first local theorem (L5) ([note](../formalisations/alpoge-rh.md))

#### `FirstCloudCount`: The cloud count: good directions of a flat system at the next flat weight (L5, A-N17)

- `FirstCloud.exists_retract_targets`: The retraction targets ([note](../formalisations/alpoge-rh.md))
- `FirstCloud.cloud_count`: The cloud count ([note](../formalisations/alpoge-rh.md))

#### `FirstCloudDim`: The dimensions of the cloud step (L5, A-N15, the Weyl count)

- `FirstCloud.cloud_dims`: The dimensions of the cloud step ([note](../formalisations/alpoge-rh.md))

#### `FirstCloudPair`: The cloud pairing and the cloud maps at one edge (L5, A-N16, A-N17)

- `FirstCloud.exists_adj_tgt`: The cloud targets ([note](../formalisations/alpoge-rh.md))
- `FirstCloud.goodSys_cloud`: The cloud step at one edge ([note](../formalisations/alpoge-rh.md))

#### `FirstFailure`: The first positivity failure

- `WeilForm.first_failure`: The first positivity failure ([note](../formalisations/weil-positivity.md))

#### `FirstMeans`: The first local theorem without lattices: windows, box means and numerics (L5, layer 1)

- `FirstMeans.boxSum_mono`: Box sums are monotone ([note](../formalisations/alpoge-rh.md))
- `FirstMeans.prod_sum_rho`: The shifts multiply over the tops ([note](../formalisations/alpoge-rh.md))
- `FirstMeans.ext_add`: `ext` is additive ([note](../formalisations/alpoge-rh.md))

#### `FlatDimPf`: `FlatDim` from the path basis

- `FlatDimPf.flatDim_le`: `FlatDim`, the half `FirstAssembly` uses ([note](../formalisations/alpoge-rh.md))
- `FlatDimPf.flatDim`: `FlatDim` ([note](../formalisations/alpoge-rh.md))
- `FlatDimPf.first_local_flat`: The first local theorem (L5) ([note](../formalisations/alpoge-rh.md))

#### `FockNorm`: The Fock norm of the highest weight vector

- `FockNorm.capelli`: The Capelli identity ([note](../formalisations/alpoge-rh.md))
- `FockNorm.kapN_formula`: The Fock norm of the highest weight vector ([note](../formalisations/alpoge-rh.md))
- `FockNorm.sandExp_le'`: The sandwich exponent is logarithmic ([note](../formalisations/alpoge-rh.md))

#### `ForcedOrders`: The forced orders

- `ZetaBalance.Setting.lpF_nonneg_le`: `0 ≤ lpF(ℓ, n, D) ≤ ℓ/(ℓ² − 1)·Σ D` for `ℓ > 1` and `D ≥ 0` (the archive's `FactLpF`). ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.Setting.Ranks.FTypeG_nonpos`: The forced order at `g₀, g₁` is at most `0`. ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.Setting.Ranks.FInert_nonneg`: The forced order at an inert or signal prime is nonnegative when the weights are. ([note](../formalisations/alpoge-rh.md))

#### `FormMuMax`: An upper bound for the maximal slope from integral coordinates

- `KLattice.slopeLe_of_coord`: The maximal slope from integral coordinates ([note](../formalisations/alpoge-rh.md))

#### `FormSlopeExact`: The exact cut and the slope bound (F) for the source of the forms

- `HermForms.muArch_source_ge`: C4, the slope bound for the source ([note](../formalisations/alpoge-rh.md))

#### `FormalQuad`: Rational combinations in the Lubin–Tate group and the quadratic transfer

- `FormalQuad.quad_transfer`: The rational quadratic transfer ([note](../formalisations/alpoge-rh.md))
- `FormalQuad.ph_simeq_serAB_diag`: `ph ≃ (γ/2)·serAB(X, X)` ([note](../formalisations/alpoge-rh.md))

#### `FourSquareResidue`: `ζ(2) = π²/6` from the points of `ℤ⁴` in a ball

- `FourSquareResidue.latticeCount_four_sqrt`: Lattice count = shell sum
- `FourSquareResidue.tendsto_sum_r4`: The points of `ℤ⁴` in a ball
- `FourSquareResidue.residue_sigma4`: The residue at `s = 2`
- `FourSquareResidue.riemannZeta_two_of_lattice`: `ζ(2) = π²/6` from counting the points of `ℤ⁴` in balls

#### `FourSquareTeeth`: The global step in 4D, and the alternating lattice sum of `ℤ⁴`

- `FourSquareTeeth.r4_two_pow_mul`: The count at `2`
- `FourSquareTeeth.r4_pow_mul`: The count at an odd prime
- `FourSquareTeeth.lseries_r4`: `Σ r₄(n)n^{−s} = 8(1 − 4^{1−s})ζ(s)ζ(s − 1)`
- `FourSquareTeeth.lseries_alt`: The alternating lattice sum of `ℤ⁴`
- `FourSquareTeeth.differentiableOn_rhs`: The continuation

#### `FourierGap`: A certified lower bound on `Q₀` orthogonally to `w`, for every `0 < a ≤ 0.35`

- `WeilForm.groundState_unique_below_log2`: The ground state of `Q` is unique up to sign for every `a > 0` with `2a < log 2` ([note](../formalisations/weil-positivity.md))
- `WeilForm.groundState_unique_035`: The ground state of `Q` is unique up to sign for every `0 < a ≤ 0.35` ([note](../formalisations/weil-positivity.md))

#### `FrameAtPlace`: The frame condition at one place

- `FrameAtPlace.FrameCond.codim_le`: The frame condition at one place forces rank spreading ([note](../formalisations/alpoge-rh.md))
- `FrameAtPlace.FrameCond.codim_le_padded`: The padded target ([note](../formalisations/alpoge-rh.md))
- `FrameAtPlace.FrameCond.restrictScalars`: The frame condition over `ℝ` for complex-linear maps ([note](../formalisations/alpoge-rh.md))
- `PlaceLattice.spread_of_frameCond`: Rank spreading from the frame condition at one place ([note](../formalisations/alpoge-rh.md))
- `HermitianLattice.spread_of_frameCond`: Rank spreading for hermitian frames from the frame condition at one complex place ([note](../formalisations/alpoge-rh.md))

#### `FrameRescale`: Rescaled frames, extreme slopes, duals and saturation

- `SlopeFrame.Frame.slope_rescale`: The slope of the target rescales ([note](../formalisations/alpoge-rh.md))
- `SlopeFrame.Frame.loss_le_rescale_iff`: Invariance of the conclusion ([note](../formalisations/alpoge-rh.md))
- `SlopeFrame.Frame.Spread.loss_le_rescale`: The frame inequality in the archive's units ([note](../formalisations/alpoge-rh.md))
- `SlopeFrame.SlopeLattice.slopeGe_iff_le_muMin`: `μ_min(a)` is the greatest `θ` with `SlopeGe a θ` ([note](../formalisations/alpoge-rh.md))
- `SlopeFrame.SlopeLattice.muMin_le_slope_le_muMax`: `μ_min ≤ μ ≤ μ_max` ([note](../formalisations/alpoge-rh.md))
- `SlopeFrame.SlopeLattice.muMax_rescale`: `μ_max` rescales ([note](../formalisations/alpoge-rh.md))
- `HermitianLattice.dual_anti`: Duality reverses inclusion ([note](../formalisations/alpoge-rh.md))
- `HermitianLattice.saturation_top`: Saturating in the whole space changes nothing ([note](../formalisations/alpoge-rh.md))

#### `GapBound`: The pole-overlap gap bound

- `WeilForm.simple_of_pole_overlap`: Simplicity from a nonzero pole overlap ([note](../formalisations/weil-positivity.md))

#### `GapCriterion`: The energy-gap criterion and the pole-overlap identity (formal)

- `WeilForm.pole_overlap_identity`: The pole-overlap identity ([note](../formalisations/weil-positivity.md))
- `WeilForm.simpleGround_of_gap`: Energy gap ⇒ simplicity ([note](../formalisations/weil-positivity.md))

#### `GenIndex`: The generalised index of commensurable lattices

- `AddSubgroup.logIdx_add`: The cocycle rule ([note](../formalisations/alpoge-rh.md))
- `AddSubgroup.logIdx_mono`: Monotonicity ([note](../formalisations/alpoge-rh.md))
- `Submodule.relIndex_smul`: Integral scaling ([note](../formalisations/alpoge-rh.md))
- `Submodule.logIdx_smul`: Scaling ([note](../formalisations/alpoge-rh.md))
- `Submodule.relIndex_inf_iInf_le`: Gluing local conditions ([note](../formalisations/alpoge-rh.md))
- `NumberField.log_abs_norm_map_div`: Normalised norms do not depend on the field ([note](../formalisations/alpoge-rh.md))

#### `GlRep`: Representations of `gl_n`: extremal projectors, the Casimir and complete reducibility

- `GlRep.E_pfac`: The rank-one lemma ([note](../formalisations/alpoge-rh.md))
- `GlRep.E_pfac_pfac`: The rank-two lemma ([note](../formalisations/alpoge-rh.md))
- `GlRep.xproj_of_hw`: The extremal projector fixes highest weight vectors ([note](../formalisations/alpoge-rh.md))
- `GlRep.kill_of_chain`: Consecutive pairs suffice ([note](../formalisations/alpoge-rh.md))
- `GlRep.cas_comm`: The Casimir is central ([note](../formalisations/alpoge-rh.md))
- `GlRep.cas_gen`: The Casimir on a highest weight module ([note](../formalisations/alpoge-rh.md))
- `GlRep.casVal_lt`: The Casimir value is strictly monotone ([note](../formalisations/alpoge-rh.md))
- `GlRep.isHw_xproj`: The highest weight projector ([note](../formalisations/alpoge-rh.md))
- `GlRep.le_hwSum`: Highest weight vectors generate ([note](../formalisations/alpoge-rh.md))
- `GlRep.hwSum_eq`: Highest weight vectors generate ([note](../formalisations/alpoge-rh.md))
- `GlRep.hw_eq_zero_of_mem_lowSp`: Uniqueness ([note](../formalisations/alpoge-rh.md))
- `GlRep.isoPart_indep`: The isotypic parts are independent ([note](../formalisations/alpoge-rh.md))
- `GlRep.iSup_isoPart`: The isotypic parts exhaust `W` ([note](../formalisations/alpoge-rh.md))
- `GlRep.typeProj_E`: Type projectors are equivariant ([note](../formalisations/alpoge-rh.md))
- `GlRep.typeProj_comp`: Type projectors commute with the weight projections ([note](../formalisations/alpoge-rh.md))
- `GlRep.typeProj_comm`: Type projectors commute with equivariant operators ([note](../formalisations/alpoge-rh.md))
- `GlRep.xproj_eq_typeProj`: The extremal projector is the isotypic projector on the dominant weight spaces ([note](../formalisations/alpoge-rh.md))
- `GlRep.isoAvg_spec`: The isotypic projector is an integer multiple of the average ([note](../formalisations/alpoge-rh.md))
- `GlRep.invForm_zero`: Invariant forms vanishing on highest weight pairs vanish ([note](../formalisations/alpoge-rh.md))
- `GlRep.xproj_lowSp`: The extremal projector kills the lowering images ([note](../formalisations/alpoge-rh.md))
- `GlRep.typeProj_comm_typeProj`: Type projectors of commuting actions commute ([note](../formalisations/alpoge-rh.md))

#### `GramVolume`: Volumes of parallelotopes

- `GramVolume.vol_comp_le`: Hadamard's inequality for maps ([note](../formalisations/alpoge-rh.md))
- `GramVolume.volLe_iSup`: Hadamard place by place ([note](../formalisations/alpoge-rh.md))

#### `GroundState`: Ground states of Weil's form: the structural facts

- `WeilForm.groundState_energy_ge`: The ground energy is bounded below ([note](../formalisations/weil-positivity.md))
- `WeilForm.rh_of_groundStates_dodging`: Roadmap item 1 ⇒ `RiemannHypothesis`, for the ground states of Weil's form ([note](../formalisations/weil-positivity.md))

#### `GroundStateExists`: Existence of the ground state, stage 3: the minimiser

- `WeilForm.exists_groundStates`: Ground states at every support of a sequence `a_n > 0` ([note](../formalisations/weil-positivity.md))

#### `GsFourier`: Fourier transforms of cut polynomials: integration by parts and Plancherel

- `GsFourier.six_ibp`: six integrations by parts when `q, q', q⁽⁴⁾, q⁽⁵⁾` vanish at both ends
- `GsFourier.plancherel`: Plancherel for a cut polynomial

#### `GsGap`: Ground state at `L = 1/2`: the even-sector gap on the complement of an explicit trial vector

- `GsGap.even_gap`: Even-sector gap on the complement of the trial vector

#### `GsMain`: The ground state of the Weil form at `L = 1/2` (min-max form)

- `GsMain.gap_general`: Gap on the test class
- `GsMain.gap_perp`
- `GsMain.odd_sector`: Odd sector
- `GsMain.v_upper`
- `GsMain.minmax2`: Min-max, second level
- `GsMain.ground_state`: Ground state at `L = 1/2`
- `GsMain.v_testFn`
- `GsMain.ground_state_testFn`: Rayleigh quotients on the test class

#### `GsTail`: The tail of the frequency form above `T# = 30`

- `GsTail.QF_eq`
- `GsTail.psi_upper`
- `GsTail.tail_bound`: Tail bound

#### `GsUpper`: Ground state at `L = 1/2`: the Rayleigh quotient of the trial vector is below `2·10⁻⁵`

- `GsUpper.trial_upper`: Upper bound for the ground state

#### `HClass`: The class `HClass(h)`: coefficients `Σ_i ℓ^{−i}·[hⁱ·g_i]` with `g_i` integral

- `ThetaHClass.isIntK_expMv_of_small`: `exp` of a series with small coefficients is integral ([note](../formalisations/alpoge-rh.md))
- `ThetaHClass.hClass_exp`: The class of a Gaussian ([note](../formalisations/alpoge-rh.md))
- `ThetaHClass.HClass.mul`: Integral multiples stay in the class ([note](../formalisations/alpoge-rh.md))
- `ThetaHClass.HClass.change`: Changing `h` modulo `ℓ` ([note](../formalisations/alpoge-rh.md))

#### `HadamardApply`: Hadamard's factorisation for even functions, applied to `ĝ` and `Ξ`

- `WeilForm.rh_of_D_and_realRooted_proved`: §11 item 1 ⇒ RH with Hadamard's factorisation proved ([note](../formalisations/weil-positivity.md))

#### `HalfPlaneGRH`: The Riemann hypothesis for `ζ` and every Dirichlet `L`-function, from a zero-free half-plane

- `HalfPlaneGRH.zeroFreeRightOf_half_iff`: The half-plane at `1/2` is equivalent to the Riemann hypothesis for `ζ` and every Dirichlet `L`-function ([note](../formalisations/alpoge-rh.md))

#### `HalfPlaneJoinsChar`: The band for every `L(s, χ)` and the twin-form rates at `11/12`

- `HalfPlaneJoins.LFunction_band_eleven_twelfths`: The band `|2 Re ρ − 1| ≤ 5/6` for every `L(s, χ)`, `χ ≠ 1`
- `HalfPlaneJoins.chi4_rate_eleven_twelfths`: `L(s, χ₋₄)`'s twin form
- `HalfPlaneJoins.chi8_rate_eleven_twelfths`: `L(s, χ₋₈)`'s twin form
- `HalfPlaneJoins.QK4_rate_eleven_twelfths`: The twin form `2Q_ζ + Q_{χ₋₄}` of `ζ·ζ_{ℚ(i)}`
- `HalfPlaneJoins.QC_rate_eleven_twelfths`: Every good character
- `HalfPlaneJoins.QKχ_rate_eleven_twelfths`: The twin form `2Q_ζ + Q_χ` of `ζ·L(χ)`, every good character
- `HalfPlaneJoins.realRooted_rate_eleven_twelfths`: Every real-rooted monotone base probe

#### `HalfPlaneJoinsFinal`: The half-plane's joins with no hypothesis

- `HalfPlaneJoins.zeta_band_eleven_twelfths`: Every nontrivial zero of `ζ` has `|2 Re ρ − 1| ≤ 5/6`.
- `HalfPlaneJoins.weil_rate_eleven_twelfths`: `ζ`'s twin form ([note](../formalisations/weil-positivity.md))
- `HalfPlaneJoins.chi3_rate_eleven_twelfths`: `L(s, χ₋₃)`'s twin form
- `HalfPlaneJoins.QK3_rate_eleven_twelfths`: The twin form `2Q_ζ + Q_{χ₋₃}` of `ζ·ζ_{ℚ(√−3)}`
- `HalfPlaneJoins.lam_prefactor_eleven_twelfths`: The prefactor ([note](../formalisations/weil-positivity.md))
- `BohrJoins.shell_eleven_twelfths`: The Bohr shell at `11/12`

#### `HarmDecomp`: The harmonic decomposition of letter-pair polynomials, with denominators

- `HarmDecomp.fj_mem_intP`: The harmonic pieces lose at most `p^{(k + 1)L}` ([note](../formalisations/alpoge-rh.md))
- `HarmDecomp.Pairs.sum_piL`: The harmonic decomposition at several positions ([note](../formalisations/alpoge-rh.md))
- `HarmDecomp.piL_mem_intP`: The projector of a list loses `p^{Σ_s (k + 1)L_s}` ([note](../formalisations/alpoge-rh.md))

#### `HarmSplitPf`: The harmonic splitting with denominators (L5, A-N7)

- `HarmSplitPf.harmSplit_of`: The harmonic splitting ([note](../formalisations/alpoge-rh.md))
- `HarmSplitPf.harmSplit`: The harmonic splitting ([note](../formalisations/alpoge-rh.md))
- `HarmSplitPf.first_local''`: The first local theorem (L5) ([note](../formalisations/alpoge-rh.md))

#### `HasseEisenstein`: Hasse's bound for the curves `y² = x³ + D`: the Frobenius is an Eisenstein integer of norm `q`

- `HasseEisenstein.card_points_of_mod_three_eq_two`: `y² = x³ + D` has `q + 1` points when `q ≡ 2 (mod 3)`
- `HasseEisenstein.exists_eisenstein_trace`: The Frobenius of `y² = x³ + D` is an Eisenstein integer of norm `q`
- `HasseEisenstein.abs_trace_le`: Hasse's bound for `y² = x³ + D`

#### `HeckeTheta`: The Hecke relation of the theta chain and its iteration

- `HeckeTheta.sum_conv`: A convolution in two steps ([note](../formalisations/alpoge-rh.md))
- `HeckeTheta.hecke_chain`: The Hecke operators along the chain ([note](../formalisations/alpoge-rh.md))
- `HeckeTheta.iterate_hecke`: The iteration lemma ([note](../formalisations/alpoge-rh.md))

#### `HermClasses`: Hermitian spaces, decorated unimodular lattices and their classes

- `HermClasses.instMulActionDeco`: The action is a group action ([note](../formalisations/alpoge-rh.md))
- `HermClasses.Lsh_of_isEmpty`: Sanity ([note](../formalisations/alpoge-rh.md))
- `HermClasses.dia_smul`: Sanity ([note](../formalisations/alpoge-rh.md))
- `HermClasses.mass_mk`: Sanity ([note](../formalisations/alpoge-rh.md))
- `HermClasses.act_ext_eLast`: Sanity ([note](../formalisations/alpoge-rh.md))

#### `HermFinite`: Finitely many classes of decorated unimodular lattices, finite stabilisers

- `HermClasses.finite_DCl`: Finitely many classes ([note](../formalisations/alpoge-rh.md))
- `HermClasses.finite_stab`: Finite stabilisers ([note](../formalisations/alpoge-rh.md))

#### `HermForms`: Forms on decorated lattices, the Petersson form, the ramified cut and the source lattices

- `HermForms.conj_pet`: Sanity ([note](../formalisations/alpoge-rh.md))
- `HermForms.petAt_eq_map`: Sanity ([note](../formalisations/alpoge-rh.md))
- `HermForms.dOp_mem`: Sanity ([note](../formalisations/alpoge-rh.md))
- `HermForms.gram_isHermitian`: Sanity ([note](../formalisations/alpoge-rh.md))
- `HermForms.source_G`: Sanity ([note](../formalisations/alpoge-rh.md))

#### `HermFormsLattice`: The forms are finite-dimensional, the integral forms a lattice, the Petersson form positive

- `HermForms.formsLattice`: The piece `FormsLattice` ([note](../formalisations/alpoge-rh.md))
- `HermForms.isLattice_span_Mω`: The integral forms in any subspace of the cut are a lattice ([note](../formalisations/alpoge-rh.md))

#### `HermGS`: Gram–Schmidt over `ℤ_(ℓ)[ω]` and the four-squares orthonormal basis of `C⁴`

- `HermGS.pow4_theta_edual`: `C⁴` is a self-dual theta lattice ([note](../formalisations/alpoge-rh.md))
- `HermGS.exists_gsBasis`: Existence of an `ℓ`-adapted orthogonal basis with unit diagonal ([note](../formalisations/alpoge-rh.md))
- `HermGS.orth4_spec`: The four-squares isometry ([note](../formalisations/alpoge-rh.md))

#### `HermitianLattice`: Hermitian lattices over a totally complex field

- `HermitianLattice.balanced`: Spans of stable discrete subgroups are balanced ([note](../formalisations/alpoge-rh.md))
- `HermitianLattice.frame`: Hermitian frames ([note](../formalisations/alpoge-rh.md))

#### `HodgeCounting`: The Hodge index theorem from counting: Minkowski's theorem as the bridge to `BallWeil`

- `HodgeCounting.CountingModel.riemannRoch_of_hilbertSamuel`: Hilbert–Samuel growth gives Riemann–Roch growth
- `HodgeCounting.hodge_index`: The Hodge index theorem from counting
- `HodgeCounting.rh_iff_counting`: RH is the Hodge index theorem from counting
- `HodgeCounting.rh_iff_hilbertSamuel`: RH is the Hodge index theorem from Hilbert–Samuel growth

#### `HurwitzCross`: The chain with zeros on `ℝ ∪ iℝ`

- `WeilForm.rh_of_prime_side_cross`: The chain with zeros on the cross ([note](../formalisations/weil-positivity.md))
- `WeilForm.rh_of_prime_side`: §11 item 1 ⇒ RH, with prime-side hypotheses only ([note](../formalisations/weil-positivity.md))
- `WeilForm.rh_of_simple_ground_states`: The chain with the zero-swap lemma plugged in ([note](../formalisations/weil-positivity.md))
- `WeilForm.rh_of_simple_ground_states'`: The chain, with `ζ ≠ 0` on `(0, 1)` discharged ([note](../formalisations/weil-positivity.md))

#### `HwSatPf`: Saturation of highest weight vectors (`FirstCloud.HwSat`) and the first local theorem with the cloud inputs

- `HwSatPf.hwSat_blocks`: Highest weight vectors are saturated ([note](../formalisations/alpoge-rh.md))
- `HwSatPf.hwSat`: `HwSat` ([note](../formalisations/alpoge-rh.md))
- `HwSatPf.first_local_cloud`: The first local theorem (L5) ([note](../formalisations/alpoge-rh.md))

#### `InertModel`: The inert local model: lattice tuples, local Weyl lattices and Hecke operators

- `InertModel.finite_edges`: Finiteness of the edges ([note](../formalisations/alpoge-rh.md))
- `InertModel.hecke_comm`: Commutation ([note](../formalisations/alpoge-rh.md))
- `InertModel.exists_basis_edge`: Edge bases ([note](../formalisations/alpoge-rh.md))
- `InertModel.smul_mem_DeltaT_of_edge`: Integrality, `Δ` ([note](../formalisations/alpoge-rh.md))
- `InertModel.smul_mem_NablaT_of_edge`: Integrality, `∇` ([note](../formalisations/alpoge-rh.md))
- `InertModel.hecke_mem_forms_DeltaT`: The Hecke operators keep `M` ([note](../formalisations/alpoge-rh.md))
- `InertModel.hecke_mem_forms_NablaT`: The Hecke operators keep `M∇` ([note](../formalisations/alpoge-rh.md))
- `InertModel.forms_free_DeltaT`: `M` is free of rank `d = |R|·dim ∇` ([note](../formalisations/alpoge-rh.md))
- `InertModel.forms_free_NablaT`: `M∇` is free of rank `d = |R|·dim ∇` ([note](../formalisations/alpoge-rh.md))

#### `IsoProjectors`: Isotypic projectors with bounded denominators, and Kostant integrality

- `GlRep.hwProj_int`: The highest weight projector (T5 with T6's bound) ([note](../formalisations/alpoge-rh.md))
- `GlRep.isoProj_int`: Isotypic integrality ([note](../formalisations/alpoge-rh.md))
- `GlRep.kostant_int`: Kostant integrality ([note](../formalisations/alpoge-rh.md))
- `GlRep.typeProj_int`: Type projector integrality ([note](../formalisations/alpoge-rh.md))

#### `JacobiEightSquares`: Jacobi's eight-square theorem

- `JacobiEightSquares.r8_zero`: `r₈(0) = 1`
- `JacobiEightSquares.r8_eq`: Jacobi's eight-square theorem

#### `JacobiFourSquares`: Jacobi's four-square theorem

- `JacobiFourSquares.jtp`: Jacobi's triple product identity
- `JacobiFourSquares.jacobi_cube`: Jacobi's identity
- `JacobiFourSquares.theta_pow_four`: Jacobi's four-square identity
- `JacobiFourSquares.r4_zero`: `r₄(0) = 1`
- `JacobiFourSquares.r4_eq`: Jacobi's four-square theorem

#### `JetMinor`: The jet pairing, minors and directional Hasse derivatives

- `JetMinor.det_add_rankOne`: The rank-one update of a determinant ([note](../formalisations/alpoge-rh.md))
- `JetMinor.hasseDir_minorProd_eq_zero`: Hits beyond the columns vanish ([note](../formalisations/alpoge-rh.md))
- `JetMinor.hasseDir_minorProd_eq_zero_cols`: Hits beyond the selected columns vanish ([note](../formalisations/alpoge-rh.md))
- `JetMinor.frameJet`: The frame jet ([note](../formalisations/alpoge-rh.md))

#### `KLattice`: Hermitian `O_K`-lattices in `K^ι`

- `KLattice.inner_ψ`: The metric ([note](../formalisations/alpoge-rh.md))
- `KLattice.rk_top`: Ranks ([note](../formalisations/alpoge-rh.md))
- `KLattice.slope_withLattice`: The slope after an index ([note](../formalisations/alpoge-rh.md))
- `KLattice.deg_scale`: Scaling the metrics ([note](../formalisations/alpoge-rh.md))
- `KLattice.isHermitian_map`: A matrix hermitian for a star on `K` is hermitian at an embedding `σ` where the star is complex conjugation, `σ ∘ star = conj ∘ σ`. ([note](../formalisations/alpoge-rh.md))
- `KLattice.hom_ψ`: The map of `B` extends `B` ([note](../formalisations/alpoge-rh.md))
- `KLattice.spread_of_frameCond`: Rank spreading from the frame condition at one complex place ([note](../formalisations/alpoge-rh.md))

#### `KaiserBulk`: The bulk of the Kaiser probe and the doubled rate

- `Kaiser.lam_kaiser`: Rung 0, doubled rate ([note](../formalisations/weil-positivity.md))

#### `KernelCount`: Gaussian binomials, the edge count and Hecke adjointness

- `KernelCount.qBinom_add`: q-Vandermonde ([note](../formalisations/alpoge-rh.md))
- `KernelCount.card_subspace_eq_qBinom`: Subspaces of dimension `m` number `[n, m]_q` ([note](../formalisations/alpoge-rh.md))
- `KernelCount.edge_count`: The edge count ([note](../formalisations/alpoge-rh.md))
- `KernelCount.hecke_adjoint`: Hecke adjointness ([note](../formalisations/alpoge-rh.md))

#### `KubotaCharacter`: Kubota's character

- `Eis.kub_int`: `κ` is trivial on `SL_2(ℤ) ∩ Γ_1(3)` ([note](../formalisations/cubic-theta.md))
- `Eis.kub2_mul`: `κ` is a homomorphism on `Γ_2` ([note](../formalisations/cubic-theta.md))

#### `KubotaEisenstein`: The cubic Eisenstein series on `Γ_1(3)`: convergence and automorphy

- `Eis.summable_eisTerm`: Absolute convergence ([note](../formalisations/cubic-theta.md))
- `Eis.eis1_slAct`: Automorphy ([note](../formalisations/cubic-theta.md))

#### `KubotaEnergy`: The conformality of the action, and the invariant energy

- `Eis.lintegral_energy_actP`: The energy `∫ v²·edens(F′) dz dv/v³` is invariant under `SL_2(ℂ)`
- `Eis.edens_automorphic`: The energy density of an automorphic function is invariant

#### `KubotaThetaInv`: θ is invariant under `SL_2(ℤ)`

- `Eis.isAut_thS_Gam2`: θ's Fourier series is automorphic on `Γ_2 = SL_2(ℤ)Γ_1(3)` ([note](../formalisations/cubic-theta.md))

#### `KubotaThetaPair`: The pairing with pseudo-Eisenstein series, and θ ≠ 0

- `Eis.thetaL_ne_zero`: θ ≠ 0 ([note](../formalisations/cubic-theta.md))

#### `KubotaThetaProof`: The Kubota–Patterson display, proved

- `Eis.kubotaTheta`: The display `KubotaTheta`, proved *paper* ([note](../formalisations/cubic-theta.md))
- `Eis.ne_zero_of_re_gt_eleven_twelfths`: The half-plane ([note](../formalisations/openai-half-plane.md))

#### `LSeriesLandau`: Landau's theorem for Dirichlet series with nonnegative coefficients

- `LandauLaplace.LSeries_landau`: Landau's theorem for L-series with nonnegative coefficients
- `LandauLaplace.LSeries_not_holomorphic_at_abscissa`: An L-series with nonnegative coefficients is singular at the real point of its abscissa

#### `LagariasCriterion`: Lagarias's criterion for the Riemann hypothesis, from Robin's theorem

- `LagariasCriterion.lagarias_upto_5040`: Lagarias's inequality for `1 ≤ n ≤ 5040` ([note](../formalisations/lagarias-criterion.md))
- `LagariasCriterion.lagarias_criterion`: Lagarias's criterion ([note](../formalisations/lagarias-criterion.md))

#### `LandauWindow`: Landau's theorem on windows

- `LandauWindow.re_le_of_windows`: Landau's theorem on windows ([note](../formalisations/alpoge-rh.md))

#### `LatticeCount`: The ball tower from counting integer points

- `BallTower.count_div_pow_tendsto_ballVol`: Same statement by radius
- `BallTower.counted_volume_max_five`: The counted volume (the limit of `latticeCount n R / Rⁿ`) is largest in dimension 5.

#### `LegSpan`: Polynomials on `[−1/2, 1/2]` are finite Legendre mode sums `hx N x y`; polynomial antiderivatives

- `LegSpan.poly_hx`: Every polynomial cut to `[−1/2, 1/2]` is a Legendre mode sum `hx N x y`

#### `LetterFock`: Letters, the Fock form, the lift substitution and the flat model

- `LetterFock.lfock_monomial`: The Fock form on monomials ([note](../formalisations/alpoge-rh.md))
- `LetterFock.lfock_letE`: Contravariance ([note](../formalisations/alpoge-rh.md))
- `LetterFock.bilin_eq_lfock`: Contravariant forms are multiples of the Fock form ([note](../formalisations/alpoge-rh.md))
- `LetterFock.frob_pow`: Frobenius congruence ([note](../formalisations/alpoge-rh.md))
- `LetterFock.liftSub_mem_gInt`: Coefficient divisibility ([note](../formalisations/alpoge-rh.md))
- `LetterFock.planeOf`: The plane of a matrix ([note](../formalisations/alpoge-rh.md))
- `LetterFock.rowOp_theta0`: The letter/row intertwining ([note](../formalisations/alpoge-rh.md))
- `LetterFock.theta0_mem_nabla`: `θ°` lands in `∇` ([note](../formalisations/alpoge-rh.md))
- `LetterFock.nf_theta0`: The Fock comparison ([note](../formalisations/alpoge-rh.md))
- `LetterFock.theta0_nondeg`: `θ°` is nondegenerate ([note](../formalisations/alpoge-rh.md))
- `LetterFock.theta0_injOn`: `θ°` is injective ([note](../formalisations/alpoge-rh.md))
- `LetterFock.theta_shape`: The shape condition ([note](../formalisations/alpoge-rh.md))
- `LetterFock.theta0_surj`: `θ°` is onto `∇` ([note](../formalisations/alpoge-rh.md))
- `LetterFock.theta0_mem_nablaInt_iff`: The `A`-structure ([note](../formalisations/alpoge-rh.md))
- `LetterFock.thetaB_mem_nab_iff`: The flat model and the `∇`-lattice ([note](../formalisations/alpoge-rh.md))
- `LetterFock.thetaB_mem_edgeLat_iff`: The flat model and the edge lattices ([note](../formalisations/alpoge-rh.md))

#### `Limit`: Step (iii): Theorem 1bu(ii)'s limit shape, and the chain to `RiemannHypothesis`

- `WeilForm.rh_of_pairing_and_realRooted`: 1bu(ii) + item 6, assembled ([note](../formalisations/weil-positivity.md))
- `WeilForm.rh_of_D_and_realRooted`: Theorem 1bu(ii) + item 6 in the paper's own terms ([note](../formalisations/weil-positivity.md))

#### `LocalKernels`: The local chain at a served prime and the D1 → D2 contract

- `LocalContract.LocalChain.vGe`: `F ∈ ϖ^{⌈2g⌉}·Int_j` ([note](../formalisations/alpoge-rh.md))
- `LocalContract.LocalChain.chain`: The composite ([note](../formalisations/alpoge-rh.md))
- `LocalContract.LocalChain.Iprod`: The served Hecke-product lattice ([note](../formalisations/alpoge-rh.md))
- `LocalContract.Bridge`: (K3) The bridge ([note](../formalisations/alpoge-rh.md))
- `LocalContract.NormLaw`: (K4) The normalisation law ([note](../formalisations/alpoge-rh.md))

#### `LocalLattice`: The local lattice problem: edge lattices, the pairing and the model facts

- `LocalLattice.bdual_nablaB_dualLat`: Model fact 5 for block lattices ([note](../formalisations/alpoge-rh.md))
- `LocalLattice.exists_basis_NablaT`: Model fact 4 (spanning) ([note](../formalisations/alpoge-rh.md))
- `LocalLattice.bdual_NablaT`: Model fact 5 (duality) ([note](../formalisations/alpoge-rh.md))
- `LocalLattice.bdual_NablaT_compare`: Model fact 5, up to the Gram constants ([note](../formalisations/alpoge-rh.md))
- `LocalLattice.exists_adapted_basis`: Model fact 3 (adapted basis) ([note](../formalisations/alpoge-rh.md))
- `LocalLattice.nab_subset_edgeLat`: Model fact 1, source side ([note](../formalisations/alpoge-rh.md))
- `LocalLattice.bdual_nab_le_edgeDual`: Model fact 1, target side ([note](../formalisations/alpoge-rh.md))
- `LocalLattice.edgeLat_dualPair`: Model fact 2 (perfect pairing) ([note](../formalisations/alpoge-rh.md))
- `LocalLattice.bdual_edgeDual`: Model fact 2, the duals ([note](../formalisations/alpoge-rh.md))
- `LocalLattice.nab_subset_srcLat`: `∇(L″)` lies in its source lattices ([note](../formalisations/alpoge-rh.md))
- `LocalLattice.bdual_nab_le_tgtLat`: `∇(L)^∨` lies in its target lattices ([note](../formalisations/alpoge-rh.md))
- `LocalLattice.pairE_mem_of_small`: What smallness means ([note](../formalisations/alpoge-rh.md))
- `LocalLattice.kappa_nonneg`: `κ ≥ 0` ([note](../formalisations/alpoge-rh.md))
- `LocalLattice.kappa_le_one`: `κ ≤ 1` ([note](../formalisations/alpoge-rh.md))
- `LocalLattice.kappa_le`: `κ` is at most any fraction for which the local lattice problem holds at every lattice ([note](../formalisations/alpoge-rh.md))
- `LocalLattice.llpAt_of_kappa_lt`: Above `κ` the local lattice problem holds ([note](../formalisations/alpoge-rh.md))
- `LocalLattice.llpAt_of_llpAt`: Model fact 6 (one lattice suffices) ([note](../formalisations/alpoge-rh.md))
- `LocalLattice.kappa_eq`: `κ` at one lattice ([note](../formalisations/alpoge-rh.md))

#### `LocalOrbit`: Orbits, V-tops, the tile condition and the frames of the local theorems

- `LocalOrbit.prevVDist_spec`: The previous V-top is attained ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.SegOK`: L5's segment condition ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.IsGoodSet`: The tile condition ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.even_posOf_iff`: Parity is well defined on positions ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.rows_mem`: The rows are even letters of the segment before `x` ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.rows_strictMono`: The rows are strictly increasing ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.card_evBefore_ge_anchor`: The rows are all the even letters of the segment from the anchor on ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.push_le_push_first`: The first letter of a segment has the largest push ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.Proper.le_card_evBefore`: A late letter has at least `r` even letters of its segment before it ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.Proper.anchor_mem_seg`: The anchor of a late letter is a letter of the segment ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.Proper.exists_row_of_top`: A top between the first and the last row of a frame is a row ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.Proper.anchor_lt_f`: The anchor is not a row of the frame ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.Proper.push_add_lt_push_anchor`: The anchor is pushed at least `L₁ + 1` further than the letter ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.Proper.late_eq`: The late letters are the loose letters and the rows of the frame ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.Proper.card_late`: A segment has `nL j + r` late letters ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.Proper.seg_eq`: The letters of a segment are the rows of the previous frame and the late letters ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.Proper.lateAt_mem_late`: The late letters in order are late letters ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.Proper.lateAt_strictMono`: The late letters are enumerated in increasing order ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.Proper.seg_add_J`: Segments are periodic ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.Proper.late_add_J`: Late letters are periodic ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.Proper.loose_add_J`: Loose letters are periodic ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.Proper.nL_add_J`: The number of loose letters is periodic ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.Proper.push_add_J`: Pushes are periodic ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.Proper.sum_late`: The late letters of one period read every top once ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.Proper.sum_card_late`: The late letters of one period are as many as the tops ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.Proper.lt_J_mul`: The number of frames ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.Proper.three_lt_J`: At least four frames ([note](../formalisations/alpoge-rh.md))

#### `LocalRank`: Local ranks: good systems at the edges and the assembly of the local lattice problem

- `LocalRank.smith_split`: Smith splitting ([note](../formalisations/alpoge-rh.md))
- `LocalRank.goodRank_eq_smith`: The good rank by Smith invariants ([note](../formalisations/alpoge-rh.md))
- `LocalRank.llpAt_of_rankAll`: The assembly ([note](../formalisations/alpoge-rh.md))
- `LocalRank.goodSys_transport`: Edge transport ([note](../formalisations/alpoge-rh.md))
- `LocalRank.nEdges_ge`: Edge count ([note](../formalisations/alpoge-rh.md))
- `LocalRank.nEdges_one`: Edge count, type `1` ([note](../formalisations/alpoge-rh.md))
- `LocalRank.ncard_outEdges`: As many edges out of a lattice as into one ([note](../formalisations/alpoge-rh.md))
- `LocalRank.goodSys_card_le`: Per-edge upper bound ([note](../formalisations/alpoge-rh.md))
- `LocalRank.goodSys_of_primitive`: A good system from primitive tests ([note](../formalisations/alpoge-rh.md))

#### `LocalTeeth`: The teeth, one prime at a time

- `LocalTeeth.card_two_sq`: 2D teeth mod `p`, nonzero shell
- `LocalTeeth.card_four_sq`: 4D teeth mod `p`, nonzero shell
- `LocalTeeth.teeth_mod_prime`: At a prime `p`

#### `Madelung`: The Madelung constant of the square lattice

- `Madelung.lseries_coeff`: The alternating lattice sum of the square lattice
- `Madelung.differentiableOn_rhs`: The continuation

#### `ManinFrobenius`: The Frobenius of Manin's twist: a similitude of the lattice

- `ManinHasse.frobenius_similitude`: The Frobenius of Manin's twist is a similitude of factor `q` whose orbit of `P₀` is the Frobenius points
- `ManinHasse.gram_orbit`: Along the orbit the form is Toeplitz up to `q^j`
- `ManinHasse.gram_orbit_card`: The count kernel of `E` is the Gram kernel of an orbit of the similitude
- `ManinHasse.normSq_eq_of_similitude`: A similitude of factor `q` of a positive-definite Hermitian form has every eigenvalue on `|α|² = q`

#### `ManinHasse`: Hasse's bound for every elliptic curve over a finite field of odd characteristic: Manin's proof

- `ManinHasse.pdeg_P1_sub_P0`: `deg(P₁ − P₀) = #E(𝔽_q)`
- `ManinHasse.trace_sq_le`: Hasse's bound for every elliptic curve over a finite field of odd characteristic
- `ManinHasse.abs_trace_le`: Hasse's bound for every elliptic curve over a finite field of odd characteristic

#### `ManinLattice`: The Frobenius lattice: the Riemann hypothesis for an elliptic curve in every degree, from a definite form

- `ManinHasse.gram_nonneg`: The Gram matrix of the Frobenius points is positive semidefinite
- `ManinHasse.toeplitz_nonneg`: The Riemann hypothesis for an elliptic curve in every degree, from a definite form
- `ManinHasse.trace_two_ge`: A constraint between `#E(𝔽_q)` and `#E(𝔽_{q²})`

#### `ManinTwist`: Manin's twist: the degree of the `x`-coordinate is a quadratic form

- `ManinHasse.pdeg_parallelogram`: The parallelogram law
- `ManinHasse.pdeg_add_add_pdeg_sub`: `deg(P + P₀) + deg(P − P₀) = 2 deg P + 2`

#### `MertensOmega`: Mertens and Liouville: one-sided bounds give zero-free half-planes

- `PsiOmega.mertens_omega_half`: `M(x) = Ω±(x^θ)` for every `0 < θ < ½`, unconditionally
- `PsiOmega.rh_of_liouville_bound`: A one-sided bound `εL(x) ≤ c√x` gives RH ([note](../formalisations/weil-positivity.md))
- `PsiOmega.rh_of_polya`: Pólya's conjecture implies RH ([note](../formalisations/weil-positivity.md))

#### `ModContinuation`: The completed Eisenstein series of `SL(2, ℤ)`: continuation, functional equation and constant term

- `ModContinuation.theta_inv`: The self-duality of `θ_z`
- `ModContinuation.Estar_one_sub`: The functional equation
- `ModContinuation.differentiableAt_Estar`: `E*(z, ·)` is holomorphic off `s = 0, 1`
- `ModContinuation.differentiableOn_Estar`: `E*(z, ·)` is holomorphic on `ℂ \ {0, 1}`.
- `ModContinuation.theta_smul`: `θ_{γz} = θ_z`
- `ModContinuation.Estar_smul`: `SL(2, ℤ)`-invariance
- `ModContinuation.Lambda_eq_epstein`: On `Re s > 1`, `Λ_z(s) = π^{−s}Γ(s)Σ_v(y/|v₀z + v₁|²)^s`
- `ModContinuation.Estar_eq`: `E*(z, s) = Λ(2s)E(z, s)`
- `ModContinuation.constTerm_Estar`: The constant term of `E*`

#### `ModEisenstein`: The non-holomorphic Eisenstein series of `SL(2, ℤ)`: invariance, the Epstein identity and the constant term

- `ModEisenstein.summable_norm_term`: Absolute convergence
- `ModEisenstein.term_smul`: The summand under `γ`
- `ModEisenstein.E_smul`: `SL(2, ℤ)`-invariance
- `ModEisenstein.epstein_smul`: `SL(2, ℤ)`-invariance of the Epstein sum
- `ModEisenstein.summable_norm_E`: Absolute convergence of `E` for `Re s > 1`.
- `ModEisenstein.zeta_mul_E`: The Epstein-sum identity
- `ModEisenstein.E_eq_epstein`: `E = Epstein/(2ζ(2s))` for `Re s > 1`.
- `ModEisenstein.integral_G`: `∫_ℝ (1 + u²)^{−s} du = B(½, s − ½)`
- `ModEisenstein.integral_rpow_sq_add`: `∫_ℝ (y/(t² + a²))^s dt = a(y/a²)^s B(½, s − ½)`
- `ModEisenstein.hasSum_integral_mul_add`: Unfolding a sum of shifts
- `ModEisenstein.hasSum_integral_term`: Termwise integration
- `ModEisenstein.integral_epstein`: The integral of the Epstein sum over a period
- `ModEisenstein.zeta_ratio_beta`: `√π Γ(s − ½)ζ(2s − 1)/(Γ(s)ζ(2s)) = Λ(2s − 1)/Λ(2s)`, written with the Beta integral.
- `ModEisenstein.constTerm_eq`: The constant term of `E`

#### `ModFD`: The fundamental domain of `SL(2, ℤ)`: its area, and unfolding over `Γ_∞\SL(2, ℤ)`

- `ModFD.volume_fd`: The hyperbolic area of the fundamental domain
- `ModFD.volume_fd_diff_fdo`: The boundary `𝒟 \ 𝒟ᵒ` is null for the invariant measure.
- `ModFD.ae_tsum_indicator_fd`: Off a null set, each point has exactly two `SL(2,ℤ)`-translates (`±g`) in `𝒟`.
- `ModFD.lintegral_fd_tsum_SL`: Unfolding over `SL(2,ℤ)`
- `ModFD.lintegral_fd_tsum_coprime`: Unfolding over `Γ∞\Γ`
- `ModFD.lintegral_strip_im`: Integrating a function of `im z` over the strip
- `ModFD.lintegral_fd_tsum_coprime_im`: Rankin–Selberg unfolding
- `ModFD.lintegral_fd_tsum_nq`: Rankin–Selberg unfolding, in the coordinates of `E`

#### `ModFourier`: The Fourier expansion of the completed Eisenstein series of `SL(2, ℤ)`

- `ModFourier.theta_le_zero`: The majorant
- `ModFourier.integral_mul_Λ₀`: Fubini
- `ModFourier.integral_mul_Lambda`: `∫_0^1 w(x)Λ_{x+iy}(s) dx`
- `ModFourier.differentiable_mellin_avgF`: The Mellin transform of the average is entire
- `ModFourier.integral_Estar`: The constant term of `E*` for every `s`
- `ModFourier.differentiableAt_constTerm`: `s ↦ ∫_0^1 E*(x + iy, s) dx` is holomorphic off `s = 0, 1`
- `ModFourier.constTerm_Estar_all`: The constant term of `E*` for every `s ≠ 0, ½, 1`
- `ModFourier.integral_ek_theta`: The `k`-th Fourier coefficient of `θ_{x+iy}(t)`
- `ModFourier.mellin_term`: One term of the Fourier coefficient
- `ModFourier.integral_ek_Lambda`: The `k`-th Fourier coefficient of `Λ_{x+iy}(s)`
- `ModFourier.fourierCoeff_Estar`: The nonzero Fourier coefficients of `E*`
- `ModFourier.sum_D`: The divisor sum
- `ModFourier.fourierCoeff_Estar_divisors`: The Fourier coefficients of `E*` with the divisor function
- `ModFourier.Estar_periodic`: `E*(x + iy, s)` is `1`-periodic in `x`
- `ModFourier.continuous_Estar_x`: `x ↦ E*(x + iy, s)` is continuous
- `ModFourier.norm_fourierCoeff_Estar_le`: Exponential decay of the Fourier coefficients
- `ModFourier.summable_fourierCoeff_Estar`: The Fourier coefficients of `E*` are summable
- `ModFourier.hasSum_fourier_Estar`: The Fourier series of `E*`
- `ModFourier.hasSum_cos_Estar`: The Fourier expansion of `E*` as a cosine series
- `ModFourier.hasSum_fourier_Estar_explicit`: The Fourier expansion of `E*`

#### `ModKronecker`: Kronecker's first limit formula

- `ModKronecker.besselK_half`: `K_{1/2}` is elementary
- `ModKronecker.hasSum_divisor_inv`: The `q`-series of `−log ∏(1 − qᵐ)`
- `ModKronecker.log_norm_eta`: `log|η(z)| = −πy/12 + Re Σ_{m ≥ 1} log(1 − qᵐ)`
- `ModKronecker.hasSum_cos_one`: The cosine series at `s = 1`
- `ModKronecker.Estar_sub_constTerm_one`: `E*(z, 1)` minus its constant term
- `ModKronecker.completedRiemannZeta_two`: `Λ(2) = π/6` (`Λ(2) = π^{−1}Γ(1)ζ(2)`).
- `ModKronecker.continuous_Estar_sub_constTerm`: `s ↦ E*(z, s) − ∫_0^1 E*(u + iy, s) du` is entire
- `ModKronecker.tendsto_Estar_sub_pole`: Kronecker's first limit formula
- `ModKronecker.tendsto_Lambda_sub_pole`: Kronecker's first limit formula for the Epstein zeta function
- `ModKronecker.tendsto_E_sub_pole`: Kronecker's first limit formula for `E(z, s) = E*(z, s)/Λ(2s)`

#### `ModLaplacian`: The hyperbolic Laplacian and the eigen-equation of the Eisenstein series of `SL(2, ℤ)`

- `ModLaplacian.hk_ode`: The profile equation
- `ModLaplacian.Λ₀_eq_tsum`: `Λ₀_z(s) = Σ_{v ≠ 0} h₀(q_z(v))`
- `ModLaplacian.Estar_eq_tsum`: `E*` as a lattice sum
- `ModLaplacian.tsum_boundary`: The boundary identity
- `ModLaplacian.lap_Estar`: `ΔE*(·, s) = s(1 − s)E*(·, s)`
- `ModLaplacian.lap_Estar_div`: The normalised eigen-equation
- `ModLaplacian.lap_E`: `ΔE(·, s) = s(1 − s)E(·, s)`

#### `ModLaxPhillips`: Lax–Phillips scattering for `SL(2, ℤ)\ℍ²`: the semigroup `Z(t)`, the inner scattering function, and RH

- `ModLaxPhillips.LPData.Z_zero`: `Z(0) = P_K`
- `ModLaxPhillips.LPData.Z_add`: The semigroup law
- `ModLaxPhillips.LPData.norm_Z_le`: `Z(t)` is a contraction
- `ModLaxPhillips.LPData.adjoint_Z`: `Z(t)* = P_K U(−t) P_K`
- `ModLaxPhillips.S0_eq`: `S₀(s) = ((s − 1)/s)φ(s)`
- `ModLaxPhillips.differentiableAt_S0`: `S₀` is holomorphic on a neighbourhood of every point of `Re s ≥ ½`
- `ModLaxPhillips.norm_S0_line`: `S₀` is unimodular on the critical line
- `ModLaxPhillips.S0_mul_one_sub`: The functional equation
- `ModLaxPhillips.S0_eq_zero_iff`: The zeros of `S₀` in `Re s > ½`
- `ModLaxPhillips.mem_resonances`: The resonances are half the nontrivial zeros
- `ModLaxPhillips.resonance_reflect`: The resonances come in pairs
- `ModLaxPhillips.rh_iff_resonances_quarter`: RH is one decay rate for every resonance
- `ModLaxPhillips.rh_iff_resonances_le_quarter`: RH is the slowest decay
- `ModLaxPhillips.maass_selberg_ineq`: The Maass–Selberg inequality at `Y = 1`
- `ModLaxPhillips.norm_scatteringMatrix_le`: Polynomial growth of `φ` from Maass–Selberg
- `ModLaxPhillips.norm_S0_le`: The same bound for `S₀`
- `ModLaxPhillips.e_mem_K`: Each resonant state lies in the scattering subspace
- `ModLaxPhillips.Zstar_e`: Each resonance is an eigenvalue of the Lax–Phillips semigroup
- `ModLaxPhillips.norm_Zstar_e`: The decay rate of a resonant state
- `ModLaxPhillips.exp_le_norm_Z`: No faster decay of the semigroup than any resonance
- `ModLaxPhillips.rh_iff_uniform_decay`: RH is one uniform decay rate
- `ModLaxPhillips.rh_iff_decay_le_quarter`: RH is no resonant state decaying faster than `e^{−t/4}`

#### `ModMaassSelberg`: The Maass–Selberg relation for `SL(2, ℤ)`

- `ModMaassSelberg.integral_fd_tsum`: Unfolding over `Γ_∞\SL(2, ℤ)` for integrable functions
- `ModMaassSelberg.EstarY_eq_P`: On `𝒟`, for `Y ≥ 1` and `Re s > 1`, `E*^Y(z, s) = Λ(2s)P^Y(z, s)`
- `ModMaassSelberg.integral_EstarY_mul_eq`: Dropping one truncation
- `ModMaassSelberg.integrableOn_fS`: The unfolded integrand is integrable on the strip
- `ModMaassSelberg.integral_fS`: The unfolded integral in coordinates
- `ModMaassSelberg.integral_a0_H`: The profile integral
- `ModMaassSelberg.integral_EstarY_mul_region`: Maass–Selberg, region of absolute convergence
- `ModMaassSelberg.IY_cleared`: The cleared Maass–Selberg relation
- `ModMaassSelberg.maass_selberg`: The Maass–Selberg relation
- `ModMaassSelberg.maass_selberg_diag`
- `ModMaassSelberg.memLp_EY`
- `ModMaassSelberg.maass_selberg_phi`: The Maass–Selberg relation
- `ModMaassSelberg.maass_selberg_phi_diag`: The Maass–Selberg relation on the anti-diagonal
- `ModMaassSelberg.Estar_conj`: `E*(z, s̄) = conj E*(z, s)`
- `ModMaassSelberg.EstarY_conj`
- `ModMaassSelberg.EY_conj`
- `ModMaassSelberg.integral_norm_EY_sq_critical`: The `L²` norm of `E^Y` on the critical line
- `ModMaassSelberg.integral_norm_EY_sq_critical_re`: The real form, and **positivity**
- `ModMaassSelberg.integral_norm_EY_sq`: The `L²` norm of `E^Y` off the critical line
- `ModMaassSelberg.integral_norm_EY_sq_re`: The real form, and **positivity**, off the critical line.

#### `ModMasser`: Masser's `s₂`, `E₂*` and the Kronecker limit function

- `ModMasser.tsum_telescope`: A telescoping series over `ℤ`
- `ModMasser.hasSum_e2Summand_zetaW`: The quasi-period `η₁ = 2ζ_W(1/2)` of `ℤ + ℤτ` as an iterated Eisenstein sum
- `ModMasser.zetaW_half_eq_G2`: `η₁ = G₂(τ)`
- `ModMasser.s2_tauPair`: Masser's `s₂` of `ℤ + ℤτ` is `(π²/3)E₂*(τ)`
- `ModMasser.hasDerivAt_kron_re`: `∂_x kron(τ) = −2 Re(η′/η)(τ)`
- `ModMasser.hasDerivAt_kron_im`: `∂_y kron(τ) = −1/(2y) + 2 Im(η′/η)(τ)`
- `ModMasser.wirtinger_kron`: `E₂*` is `∂_τ` of the Kronecker limit function
- `ModMasser.s2_eq_wirtinger_kron`: Masser's `s₂` is `4πi ∂_τ` of the Kronecker limit function

#### `ModTruncation`: The truncated Eisenstein series of `SL(2, ℤ)`: boundedness, square-integrability, holomorphy in `s`

- `ModTruncation.integral_eq_coords`: The invariant integral in coordinates
- `ModTruncation.differentiableOn_integral`: Holomorphy of a parameter integral
- `ModTruncation.measurable_Estar`: `z ↦ E*(z, s)` is measurable on `ℍ`
- `ModTruncation.norm_Estar_sub_ct_le`: Uniform exponential decay of `E* − a₀`
- `ModTruncation.exists_bound_EstarY`: `E*^Y` is bounded on `Im z ≥ ½`, locally uniformly in `s ∈ ℂ \ {0, ½, 1}`
- `ModTruncation.memLp_EstarY`: `E*^Y(·, s)` is square-integrable on the fundamental domain
- `ModTruncation.integrable_EstarY_mul`
- `ModTruncation.differentiableOn_integral_EstarY`: `s ↦ ∫_𝒟 E*^Y(z, s₁)E*^Y(z, s) dμ` is holomorphic on `ℂ \ {0, ½, 1}`

#### `ModWavePackets`: Eisenstein wave packets on `SL(2, ℤ)\ℍ²`: the cusp transform and the Maass–Selberg inner product

- `ModWavePackets.integral_cuspFn_Estar`: The Eisenstein transform of a cusp function is its constant-term transform
- `ModWavePackets.integral_cuspFn_EY`: The scattering matrix between incoming and outgoing cusp waves
- `ModWavePackets.memLp_wavePacket`: Eisenstein wave packets are square-integrable on `𝒟`
- `ModWavePackets.msKernel_eq`: The kernel explicitly
- `ModWavePackets.integral_wavePacket_mul_conj`: The Maass–Selberg relation for wave packets

#### `MvTay`: Multivariable Taylor series at `0`

- `MvTay.lineR_mtay`: `mtay` on a line is `tay` ([note](../formalisations/alpoge-rh.md))
- `MvTay.mtay_mul`: `mtay` is multiplicative ([note](../formalisations/alpoge-rh.md))
- `MvTay.constantCoeff_mtay`: The constant term of `mtay G` is `G(0)` ([note](../formalisations/alpoge-rh.md))
- `MvTay.mtay_congr`: `mtay` only sees a neighbourhood of `0` ([note](../formalisations/alpoge-rh.md))
- `MvTay.mtay_unit`: In one variable `mtay` is `tay` ([note](../formalisations/alpoge-rh.md))

#### `OddMargin2`: Odd-sector margin `4·10⁻⁵` at `L = 1/2`

- `OddMargin2.odd_margin2`

#### `OffTop`: The off-top step: from the top part of a weight to the weight (L5, A-N18)

- `OffTop.goodSys_offTop`: The off-top step at one edge ([note](../formalisations/alpoge-rh.md))
- `OffTop.offTop`: The off-top step ([note](../formalisations/alpoge-rh.md))
- `OffTop.first_local'`: The first local theorem (L5) ([note](../formalisations/alpoge-rh.md))

#### `OrbitWindow`: The orbit form is Weil's form on a window: the step functions of the orbit

- `OrbitWindow.weilQg_hasSum`: The explicit-formula bridge, any parity *paper* ([note](../formalisations/ball-rate.md))
- `OrbitWindow.form_eq_weilQg`: The dictionary *paper* ([note](../formalisations/ball-rate.md))
- `OrbitWindow.weilQg_step_int_ge`: The integrality gap in the window *paper* ([note](../formalisations/ball-rate.md))
- `OrbitWindow.weilQg_step_ge`: The step functions stay polynomially far from the radical ([note](../formalisations/ball-rate.md))

#### `Orthogonality`: Orthogonality forces the Euclidean structure

- `Orthogonality.tendsto_mean_sq_norm_primeSum`: The radius is the root mean square of the prime sum
- `Orthogonality.pythagoras_lpGauge_iff`: Orthogonality forces `p = 2`

#### `PadicUnits`: `p`-adic factorial units, Mahler decay and the Gram-window lemma

- `PadicUnits.legendre_lower`: Legendre, lower bound ([note](../formalisations/alpoge-rh.md))
- `PadicUnits.legendre_upper`: Legendre, upper bound ([note](../formalisations/alpoge-rh.md))
- `PadicUnits.factorial_eq_unit`: The factorisation ([note](../formalisations/alpoge-rh.md))
- `PadicUnits.norm_fUnit`: `u(e)` is a `p`-adic unit ([note](../formalisations/alpoge-rh.md))
- `PadicUnits.exists_binomial_approx`: Binomial approximation ([note](../formalisations/alpoge-rh.md))
- `PadicUnits.exists_diagonal_congr`: Jordan splitting, matrix form ([note](../formalisations/alpoge-rh.md))
- `PadicUnits.gram_window`: The Gram-window lemma ([note](../formalisations/alpoge-rh.md))

#### `PaleyGap`: The Paley graph: its eigenvalues are Gauss sums, and its spectral gap is `|g| = √p`

- `PaleyGap.mem_squares`: The nonzero squares ([note](../formalisations/paley-spectral-gap.md))
- `PaleyGap.paley_adj`: The adjacency of the Paley graph ([note](../formalisations/paley-spectral-gap.md))
- `PaleyGap.chi_corr`: The autocorrelation of `χ` ([note](../formalisations/paley-spectral-gap.md))
- `PaleyGap.two_smul_adjMatrix`: `2A = J − I + Q` ([note](../formalisations/paley-spectral-gap.md))
- `PaleyGap.jacobsthal_mul_self`: `Q² = pI − J` ([note](../formalisations/paley-spectral-gap.md))
- `PaleyGap.gauss_sq`: `g² = p` ([note](../formalisations/paley-spectral-gap.md))
- `PaleyGap.gauss_eq_sqrt`: `g = ±√p` ([note](../formalisations/paley-spectral-gap.md))
- `PaleyGap.isRegular`: The Paley graph is `(p − 1)/2`-regular ([note](../formalisations/paley-spectral-gap.md))
- `PaleyGap.adj_apply`: The adjacency operator, pointwise ([note](../formalisations/paley-spectral-gap.md))
- `PaleyGap.adj_charVec`: The characters are eigenvectors of `A` ([note](../formalisations/paley-spectral-gap.md))
- `PaleyGap.lap_eq`: `L = (p − 1)/2 − A` ([note](../formalisations/paley-spectral-gap.md))
- `PaleyGap.lap_const`: `L` kills the constants ([note](../formalisations/paley-spectral-gap.md))
- `PaleyGap.norm_jac`: `‖Qf‖ = √p‖f‖` on mean-zero `f` ([note](../formalisations/paley-spectral-gap.md))
- `PaleyGap.re_inner_adj_le`: The spectral gap, upper side ([note](../formalisations/paley-spectral-gap.md))
- `PaleyGap.neg_le_re_inner_adj`: The spectral gap, lower side ([note](../formalisations/paley-spectral-gap.md))
- `PaleyGap.norm_adj_le`: The norm bound ([note](../formalisations/paley-spectral-gap.md))
- `PaleyGap.gap_pos`: The mass gap `Δ = (p − √p)/2` is positive ([note](../formalisations/paley-spectral-gap.md))
- `PaleyGap.re_inner_lap_ge`: The mass gap ([note](../formalisations/paley-spectral-gap.md))
- `PaleyGap.lap_eq_zero_iff`: The kernel of `L` is the constants ([note](../formalisations/paley-spectral-gap.md))
- `PaleyGap.connected`: The Paley graph is connected ([note](../formalisations/paley-spectral-gap.md))
- `PaleyGap.eig_of_ne_zero`: The eigenvalues off `0` are `(−1 ± √p)/2` ([note](../formalisations/paley-spectral-gap.md))
- `PaleyGap.card_eig`: Each nontrivial eigenvalue has multiplicity `(p − 1)/2` ([note](../formalisations/paley-spectral-gap.md))
- `PaleyGap.inner_charVec`: The characters are orthogonal ([note](../formalisations/paley-spectral-gap.md))
- `PaleyGap.spectrum_adjMatrix`: The spectrum of the Paley graph ([note](../formalisations/paley-spectral-gap.md))

#### `ParityCert`: Weil positivity in both parity sectors, as far as the relaxation reaches

- `WeilForm.log_three_le`
- `WeilForm.weilQg_ge_both`: Weil positivity for every real `g`

#### `ParityCont`: The parity gap by continuation in the support

- `WeilForm.rh_of_no_crossing`: RH from no crossing ([note](../formalisations/weil-positivity.md))

#### `ParityGap`: Real zeros from the parity gap

- `WeilForm.rh_of_parity_gap`: RH from the parity gap ([note](../formalisations/weil-positivity.md))

#### `ParityGround`: A simple ground state of a parity-invariant form is even or odd

- `ParityGround.parity_of_simple`

#### `ParityRelax`: The relaxation for both parities and every prime power below the support

- `WeilForm.wP_zero`

#### `ParitySplit`: Weil's form splits by parity: positivity for every real `g`

- `WeilForm.weilQg_ge_twentieth_all`: Weil positivity for every real `g`, pure Lean ([note](../formalisations/weil-positivity.md))

#### `PathBasis`: Pieri paths, standard fillings and the path polynomials (T2: objects, columns, count)

- `PathBasis.sum_dimW_paths`: Pieri's count over the Pieri paths ([note](../formalisations/alpoge-rh.md))
- `PathBasis.card_stdFilling`: The number of standard fillings ([note](../formalisations/alpoge-rh.md))
- `PathBasis.pathPoly_eq_prod`: The path polynomial over any window ([note](../formalisations/alpoge-rh.md))
- `PathBasis.pathPoly_map`: The path polynomial is defined over `ℤ` ([note](../formalisations/alpoge-rh.md))
- `PathBasis.colK_isWH`: The column states are multilinear ([note](../formalisations/alpoge-rh.md))
- `PathBasis.PieriPath.colH_step`: The column heights of a Pieri path move by at most one per letter ([note](../formalisations/alpoge-rh.md))
- `PathBasis.PieriPath.colCond`: The columns `c ≥ 1` of a Pieri path satisfy T9f's column conditions ([note](../formalisations/alpoge-rh.md))
- `PathBasis.PieriPath.card_change`: Each letter changes exactly `B_t` column heights ([note](../formalisations/alpoge-rh.md))
- `PathBasis.PieriPath.pathPoly_isWH`: The path polynomial has multidegree `B` ([note](../formalisations/alpoge-rh.md))
- `PathBasis.isStdFilling_canFill`: The canonical filling is standard ([note](../formalisations/alpoge-rh.md))
- `PathBasis.pathFam`: The path family ([note](../formalisations/alpoge-rh.md))
- `PathBasis.card_pathIdx`: The number of pairs (Pieri path, standard filling) ([note](../formalisations/alpoge-rh.md))

#### `PathSpan`: The path basis (T2 (i), (iii)): the straightening machinery

- `PathSpan.inv_empty_left`: The inversion count with the empty set ([note](../formalisations/alpoge-rh.md))
- `PathSpan.inv_singleton_left`: The inversion count with a single left entry ([note](../formalisations/alpoge-rh.md))
- `PathSpan.sg_eq_sgn`: `sg` is an inversion sign ([note](../formalisations/alpoge-rh.md))

#### `PathStraighten`: The path basis (T2 (i), (iii)): the Garnir relations, straightening and the basis

- `PathSpan.garnir_step`: The Garnir relations propagate along one more letter ([note](../formalisations/alpoge-rh.md))
- `PathSpan.garnir_all`: (Garnir) Every path satisfies the Garnir relations ([note](../formalisations/alpoge-rh.md))
- `PathSpan.straighten`: (Straightening) The straightening law ([note](../formalisations/alpoge-rh.md))
- `PathSpan.card_monomials`: The number of monomials of multidegree `B` ([note](../formalisations/alpoge-rh.md))
- `PathBasis.pathFam_basis`: (T2) The path basis ([note](../formalisations/alpoge-rh.md))
- `PathBasis.pathFam_basis_apply`: The vectors of the path basis are the path polynomials ([note](../formalisations/alpoge-rh.md))

#### `PavlovFaddeev`: The scattering matrix of the modular surface: unitarity, and RH as one decay rate for its resonances

- `PavlovFaddeev.scatteringMatrix_mul_one_sub`: `φ(s)φ(1 − s) = 1`
- `PavlovFaddeev.completed_conj`: `Λ(s̄) = conj Λ(s)`
- `PavlovFaddeev.scatteringMatrix_conj`: `φ(s̄) = conj φ(s)`
- `PavlovFaddeev.completed_ne_zero_of_one_le_re`: `Λ` has no zero on `Re s ≥ 1`
- `PavlovFaddeev.completed_ne_zero_of_re_le_zero`: `Λ` has no zero on `Re s ≤ 0`
- `PavlovFaddeev.numerator_ne_zero`: The numerator vanishes nowhere on `Re s ≤ ½`
- `PavlovFaddeev.denominator_zero_strip`: The denominator vanishes only in `0 < Re s < ½`
- `PavlovFaddeev.norm_scatteringMatrix_line`: `φ` is unitary on the line of the continuous spectrum
- `PavlovFaddeev.tendsto_norm_scatteringMatrix`: Each zero of the denominator is a pole of `φ`
- `PavlovFaddeev.pole_iff`: In `0 < Re s < ½` the poles of `φ` are the zeros of `Λ(2s)`
- `PavlovFaddeev.rh_iff_resonances_on_quarter`: RH is one decay rate for every resonance
- `PavlovFaddeev.rh_iff_poles_on_quarter`: RH is the poles of `φ` on one line

#### `PeriodTarget`: Branching, periods, the target `C_u` and the sources `N_ω`

- `PeriodTarget.coeff_coefLast`: Sanity ([note](../formalisations/alpoge-rh.md))
- `PeriodTarget.per_eq_classSum`: Sanity ([note](../formalisations/alpoge-rh.md))
- `PeriodTarget.mem_Ctgt`: Sanity ([note](../formalisations/alpoge-rh.md))
- `PeriodTarget.Nsrc_le`: Sanity ([note](../formalisations/alpoge-rh.md))

#### `PhiDExp`: Double-exponential upper bounds on the first three rungs

- `WeilForm.lam_dexp`: Rung 0, double-exponential ([note](../formalisations/weil-positivity.md))
- `WeilForm.lamO_dexp`: Rung 1, double-exponential ([note](../formalisations/weil-positivity.md))
- `WeilForm.lam2_dexp`: Rung 2, double-exponential ([note](../formalisations/weil-positivity.md))

#### `PhiNull`: The bilinear Weil form is the bilinear zero sum

- `WeilForm.bil_zero_sum`: The bilinear Weil form is the bilinear zero sum ([note](../formalisations/weil-positivity.md))

#### `PivotCert`: The archimedean minorant lies below `φ(s)(L(Ns) − log N)`: an exact interval certificate

- `PivotCert.mu_le`: The minorant lies below the archimedean weight at every scale *paper* ([note](../formalisations/ball-rate.md))

#### `PivotMinorFT`: The archimedean minorant's transform: band limit and mass

- `PivotMinorFT.integral_mu_cos_eq_zero`: Band limit *paper* ([note](../formalisations/ball-rate.md))
- `PivotMinorFT.integral_mu_ge`: The mass of the minorant *paper* ([note](../formalisations/ball-rate.md))

#### `PivotPhi`: The test function of the pivot inequality: `φ(s) = (999/1000)(1 − K(s/5))/s²`

- `PivotPhi.integral_phi_cos`: The transform *paper* ([note](../formalisations/ball-rate.md))
- `PivotPhi.phi_nonneg`: `φ ≥ 0` *paper* ([note](../formalisations/ball-rate.md))
- `PivotPhi.phi_mul_le`: `φ ≤ w` for every `N ≥ 2` *paper* ([note](../formalisations/ball-rate.md))
- `PivotPhi.phi_le_sq`: `φ` is small at `0` *paper* ([note](../formalisations/ball-rate.md))
- `PivotPhi.differentiable_phiE` *paper*
- `PivotPhi.phiE_ofReal`: `φ_ℂ` extends `φ` *paper*
- `PivotPhi.phiE_strip`: The strip test *paper* ([note](../formalisations/ball-rate.md))
- `PivotPhi.norm_phiE_I_le`: The pole *paper* ([note](../formalisations/ball-rate.md))

#### `PivotSharp`: The pivot inequality `d_k ≥ d_1` for every `k`, from the explicit formula with `φ(t/N)/N²`

- `PivotSharp.pole_ge`: The pole *paper*
- `PivotSharp.prime_eq`: The prime side is Landau's form *paper*
- `PivotSharp.form_ge`: The explicit-formula bound *paper* ([note](../formalisations/ball-rate.md))
- `PivotSharp.muLe`: The minorant inequality holds (`PivotCert.mu_le`). *paper*
- `PivotSharp.pivot_ge_rh`: Under RH every pivot clears `d_1` *paper* ([note](../formalisations/ball-rate.md))
- `PivotSharp.orbitLattice_of_rh`: The orbit-lattice conjecture holds under RH *paper* ([note](../formalisations/ball-rate.md))
- `PivotSharp.rh_iff_orbitLattice`: RH ⟺ the orbit-lattice conjecture *paper* ([note](../formalisations/ball-rate.md))
- `PivotSharp.lattice_gap`: Away from `±δ_1` the lattice is longer *paper* ([note](../formalisations/ball-rate.md))
- `PivotSharp.shortest_of_rh`: Under RH, `w_1` is a shortest vector of the orbit lattice *paper* ([note](../formalisations/ball-rate.md))
- `PivotSharp.shortest_unique`: Under RH the shortest vectors are `±δ_1` alone *paper* ([note](../formalisations/ball-rate.md))
- `PivotSharp.lattice_second`: Every other lattice vector clears `c₀` *paper* ([note](../formalisations/ball-rate.md))
- `PivotSharp.rh_iff_shortest`: RH ⟺ `w_1` is a shortest vector of the orbit lattice *paper* ([note](../formalisations/ball-rate.md))

#### `PivotTop`: The top vertex keeps `13/10` of its diagonal: `(log N + d)Σc_n² − L(c) ≥ (13/10)c_N²` for `d ≥ 17/20`

- `PivotTop.mertens_le_small`: Mertens' bound, small range *paper*
- `PivotTop.mertens_le_uniform`: Mertens' bound, uniform *paper* ([note](../formalisations/ball-rate.md))
- `PivotTop.top_bound`: The top vertex keeps 13/10 of its diagonal *paper* ([note](../formalisations/ball-rate.md))

#### `PlaceLattice`: Lattices with places, and heights averaged over them

- `PlaceLattice.bost`: Bost's inequality with averaged heights ([note](../formalisations/alpoge-rh.md))
- `PlaceLattice.frame`: Frames with averaged heights ([note](../formalisations/alpoge-rh.md))

#### `PoleRelax`: Past `λ₀ = 0`: the pole term through a finite relaxation

- `WeilForm.memLp_ind`
- `WeilForm.ind_mul_ind`
- `WeilForm.weilQ_ge_pole`: Weil positivity with the pole term, for every support `0 < a ≤ 1/4`

#### `Positivity`: The pole-free form `Q₀`: existence, one sign, uniqueness

- `WeilForm.weilQ0_abs_le`: Beurling–Deny for `Q₀` ([note](../formalisations/weil-positivity.md))

#### `PrimeRaces`: Prime races mod 3, 4 and 8, unconditionally

- `PsiOmega.race_four_half`: The race mod 4
- `PsiOmega.hadamard_chi4`: The Hadamard product for `L(s, χ₄)`
- `PsiOmega.race_three_half`: The race mod 3
- `PsiOmega.race_eight_half`: The race mod 8

#### `PrimeRelax`: Weil positivity past the first prime: every support `2a ≤ 0.8`

- `WeilForm.weilQ_ge_prime`: Weil positivity through the first prime

#### `PrimeRelax3`: Weil positivity up to the second prime: every support `2a ≤ 1.0986 < log 3`

- `WeilForm.weilQ_ge_prime3`: Weil positivity up to the second prime

#### `PrimeSide`: §11 item 1, restated with prime-side hypotheses only

- `WeilForm.hypConv_of_D`: The D-route is a special case of (a) ([note](../formalisations/weil-positivity.md))

#### `PsiOmega`: Zeros of `ζ` from one-sided bounds on summatory functions

- `PsiOmega.psi_omega_half`: `ψ(x) − x = Ω±(x^θ)` for every `0 < θ < ½`, unconditionally

#### `PurityLadder`: The ladder of `ζ(s)ζ(s − k)`: RH as the least rate of an impure twin form

- `PurityLadder.Qk_one`: The first rung is `ℙ¹`
- `PurityLadder.explicit_formula_k`: The explicit formula for the twins of `ζ(s)ζ(s − k)`
- `PurityLadder.rate_iff_k`: The rate of `ζ(s)ζ(s − k)`'s twin defect
- `PurityLadder.rate_iff_zeta_k`: The rate of `ζ(s)ζ(s − k)` is that of `ζ` plus `k`
- `PurityLadder.not_subexp_k`: For `k ≥ 1` the defect of `ζ(s)ζ(s − k)` is never subexponential
- `PurityLadder.rh_iff_rate_k`: The ladder ([note](../formalisations/weil-positivity.md))

#### `PurityPsi`: The kernel of `ℙ¹` from the primes: a prime-side kernel that is not positive-definite

- `PurityPsi.kerP1_inv`: `K(1/r) = K(r)`
- `PurityPsi.kerP1_explicit`: The explicit formula for the kernel of `ℙ¹`, through the primes ([note](../formalisations/weil-positivity.md))
- `PurityPsi.not_posDef_psi`: A kernel from the primes that is not positive-definite ([note](../formalisations/weil-positivity.md))

#### `PurityQuaternion`: The integral quaternions: zeros on the line do not rescue positivity

- `PurityQuaternion.not_posDef_of_re_ne`: One pole off the axis forbids positivity
- `PurityQuaternion.xiQ_poleQ`: `ξ_Q` vanishes at every `1 + P`
- `PurityQuaternion.not_posDef_quaternion`: The kernel of the integral quaternions is not positive-definite ([note](../formalisations/weil-positivity.md))

#### `PurityRational`: Purity over `ℚ`: the zeta function of `ℙ¹` over `ℤ`

- `PurityRational.functional_equation`: The functional equation of `ℙ¹` ([note](../formalisations/weil-positivity.md))
- `PurityRational.euler_product`: The Euler product of `ℙ¹` ([note](../formalisations/weil-positivity.md))
- `PurityRational.xiP1_zP1`: Each `ρ` and each `ρ + 1` is a zero of `ζ̂(s)ζ̂(s − 1)`
- `PurityRational.exists_zero_re_ne_one`: `ζ̂(s)ζ̂(s − 1)` has zeros off its line `Re s = 1` ([note](../formalisations/weil-positivity.md))
- `PurityRational.not_posDef_kerG`: No weight makes the kernel of `ℙ¹` positive-definite ([note](../formalisations/weil-positivity.md))
- `PurityRational.not_posDef`: The kernel of `ℙ¹` is not positive-definite on the positive rationals ([note](../formalisations/weil-positivity.md))
- `PurityRational.not_posDef_gauss`: The Gaussian kernel of `ℙ¹` is not positive-definite on the positive rationals ([note](../formalisations/weil-positivity.md))

#### `PurityTest`: The purity test: an Euler product and a functional equation, without positivity

- `PurityTest.dvd_necklace`: The necklace congruence
- `PurityTest.card_Y`: The points of `Y`
- `PurityTest.zeta_functional_equation`: The functional equation of an elliptic curve over `𝔽_27`
- `PurityTest.euler_product`: The Euler product of `Y`
- `PurityTest.not_posDef`: The kernel of `Y`'s counts is not positive-definite
- `PurityTest.posDef_elliptic`: Every elliptic curve's kernel is positive-definite
- `PurityTest.card_ne_countY`: No elliptic curve over `𝔽_27` has `Y`'s counts

#### `PurityTwins`: The `ℙ¹` column of Weil's twin criterion: its defect is never subexponential

- `PurityTwins.explicit_formula`: The explicit formula for the twins of `ℙ¹`
- `PurityTwins.rate_iff`: The rate of `ℙ¹`'s twin defect
- `PurityTwins.rate_iff_zeta`: The rate of `ℙ¹` is that of `ζ` plus one ([note](../formalisations/weil-positivity.md))
- `PurityTwins.not_subexp`: The defect of `ℙ¹` is never subexponential ([note](../formalisations/weil-positivity.md))
- `PurityTwins.rh_iff_rate_one`: RH is the least rate for `ℙ¹` ([note](../formalisations/weil-positivity.md))

#### `QuadIdeals`: The ideals of a quadratic field of each norm, and its Dedekind zeta function

- `QuadIdeals.trichotomy`: Every prime splits, is inert or ramifies

#### `RHJoinsBall`: The rebuild's Riemann hypothesis, in the words of the ball conjecture

- `HalfPlaneGRH.RHandGRH.posDef_psi`: The kernel from the primes is positive-definite
- `HalfPlaneGRH.RHandGRH.orbitLattice`: The orbit-lattice conjecture
- `HalfPlaneGRH.RHandGRH.shortest`: `w_1` is a shortest vector of the orbit lattice
- `HalfPlaneGRH.RHandGRH.balance`: The balance of the ball
- `HalfPlaneGRH.RHandGRH.weil_bound`: The Weil bound
- `HalfPlaneGRH.RHandGRH.zetaWindowBound`: The rebuild's frontier for `ζ`
- `HalfPlaneGRH.RHandGRH.zetaRamp_le`: Von Koch's bound for the ramp
- `HalfPlaneGRH.RHandGRH.ball`: The ball conjecture's criteria, from the top

#### `RamanujanCongruences`: Ramanujan's partition congruences, from Jacobi's cube and Euler's pentagonal theorem

- `RamanujanCongruences.P_mul_E`: Euler
- `RamanujanCongruences.coeff_P_pow_eq_zero`: The reduction
- `RamanujanCongruences.ramanujan_five`: Ramanujan's congruence modulo `5`
- `RamanujanCongruences.ramanujan_seven`: Ramanujan's congruence modulo `7`
- `RamanujanCongruences.coloured_two_five`: Two-coloured partitions modulo `5`
- `RamanujanCongruences.coloured_four_five`: Four-coloured partitions modulo `5`
- `RamanujanCongruences.coloured_four_seven`: Four-coloured partitions modulo `7`
- `RamanujanCongruences.coloured_six_seven`: Six-coloured partitions modulo `7`
- `RamanujanCongruences.coloured_three_nine`: Three-coloured partitions modulo `9`

#### `RamanujanFamilies`: Ramanujan's congruences in four infinite families

- `RamanujanFamilies.not_isSquare_neg_three`: `−3` is not a square modulo a prime `ℓ ≡ 2 (mod 3)`, `ℓ ≥ 5`
- `RamanujanFamilies.family_one`: From `E`
- `RamanujanFamilies.family_three`: From `E³`
- `RamanujanFamilies.family_four`: From `E⁴ = E·E³`
- `RamanujanFamilies.family_six`: From `E⁶ = (E³)²`
- `RamanujanFamilies.ramanujan_five_of_family`: Ramanujan's congruence modulo `5`
- `RamanujanFamilies.ramanujan_seven_of_family`: Ramanujan's congruence modulo `7`
- `RamanujanFamilies.coloured_seven_eleven`: Seven-coloured partitions modulo `11`
- `RamanujanFamilies.coloured_eight_eleven`: Eight-coloured partitions modulo `11`
- `RamanujanFamilies.coloured_five_eleven`: Five-coloured partitions modulo `11`

#### `Roadmap`: §11 roadmap, item 1: the objects stated, and the reduction to RH proved

- `WeilForm.rh_of_realRooted_limit`: Item 6's step, proved ([note](../formalisations/weil-positivity.md))
- `WeilForm.rh_of_ground_states`: The roadmap's endpoint, as a theorem ([note](../formalisations/weil-positivity.md))

#### `RowSpace`: The row space `V0 = e·Amb`

- `RowSpace.idemOf_empty`: Sanity ([note](../formalisations/alpoge-rh.md))
- `RowSpace.map_Amb_eq_range`: Sanity ([note](../formalisations/alpoge-rh.md))
- `RowSpace.tyPt_mul`: Sanity ([note](../formalisations/alpoge-rh.md))
- `RowSpace.tyRep_apply`: Sanity ([note](../formalisations/alpoge-rh.md))

#### `RowsLattice`: The integral rows span the row space and lie in a finitely generated module

- `HermForms.DeltaN_subset_nablaN`: `Δ_N ⊆ ∇_N` ([note](../formalisations/alpoge-rh.md))
- `HermForms.kapN_smul_mem_DeltaN`: `κ·∇_N ⊆ Δ_N` ([note](../formalisations/alpoge-rh.md))
- `HermForms.exists_int_smul_mem_nablaN`: Every vector of `VV(σ)` has a nonzero integer multiple in `∇_N` ([note](../formalisations/alpoge-rh.md))
- `HermForms.exists_coeff_twist_mem_nablaN`: `∇_N` has bounded denominators ([note](../formalisations/alpoge-rh.md))
- `HermForms.rows_span`: The integral rows span the row space ([note](../formalisations/alpoge-rh.md))
- `HermForms.rows_fg`: The integral rows lie in a finitely generated `O_L`-module ([note](../formalisations/alpoge-rh.md))

#### `SMAnchor`: The Standard Model's gauge group: what arithmetic fixes, and what it leaves open

- `SMAnchor.totient_le_two_iff`: Rotation orders ([note](../formalisations/sm-anchor.md))
- `SMAnchor.units_card_le_two_iff`: Automorphisms of a cyclic group ([note](../formalisations/sm-anchor.md))
- `SMAnchor.order_of_primitiveRoot`: Roots of unity in a quadratic field ([note](../formalisations/sm-anchor.md))
- `SMAnchor.quadratic_roots_of_unity`: The quadratic fields with more roots of unity than `±1` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lockRational_six_iff`: The lock test for order 6 ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lockRational_two`: The lock test for order 2 ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lockRational_quadratic`: The lock test over a quadratic field ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lock_kernel`: The lock ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lock_mem_kernel`: Each `(s, s⁻³, s²)` with `s⁶ = 1` lies in `F^× × SL₂(F) × SL₃(F)` and maps to the identity. ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lock_order`: The lock of `S(U(m) × U(n))` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lock_order_mem`: With `g = gcd(m, n)`, each `s` with `s^{lcm(m, n)} = 1` gives scalar matrices `s^{−n/g}` and `s^{m/g}` of determinant `1`. ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lock_quadratic_pairs`: The lock test on `S(U(m) × U(n))` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lcm_six_iff`: The largest lock ([note](../formalisations/sm-anchor.md))
- `SMAnchor.sm_smallest`: Of the groups `S(U(m) × U(n))` whose lock has order 6, the Standard Model's is the smallest ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lockPhase_eq_one_iff`: The lock on a multiplet ([note](../formalisations/sm-anchor.md))
- `SMAnchor.sm_lock_trivial`: The lock on the particles ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lock_part_iff`: A part of the lock on a multiplet ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lock_free_charges`: The electric charges of states without colour ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lock_whole_charges_iff`: Only the whole lock keeps every state without colour at a whole charge ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lock_monopole_iff`: The magnetic monopoles of each lock ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lock_of_six_own_partner`: If the whole lock of six is divided out, the electric charges can be matched with the magnetic ones, one to one and such that sums go to sums, and the charges of the force carriers go to those of their own partners ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lock_own_partner_iff`: Of the four versions of the Standard Model's group, one for each part of the lock that can be divided out, only the one with the whole lock of six allows a match of its electric with its magnetic charges, one to one and such that sums go to sums, that takes the charges made of those of force carriers to the ones made of those of their partners ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisenstein_two_norms_three_pow`: Inverting `√−3` leaves `U(2)` monomial ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisenstein_norm_four_pow`: Inverting `2` adds no element of norm one ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisenstein_prime_witnesses`: Inverting `2`, `√−3` or `7`: an example of what each allows ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_sq_ne_seven_sq`: Seven times a nonzero square is not a sum of three squares ([note](../formalisations/sm-anchor.md))
- `SMAnchor.rat_three_sq_ne_seven`: Seven is not a sum of three rational squares ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisenstein_su2_no_quaternion`: `SU(2)` over the lock's field contains no quaternion group ([note](../formalisations/sm-anchor.md))
- `SMAnchor.gaussian_su2_quaternion`: Over the Gaussian field the quaternion group is there ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisenstein_other_form_quaternion`: Another Hermitian form over the same field does have a quaternion group ([note](../formalisations/sm-anchor.md))
- `SMAnchor.two_sq_ne_three_sq`: Three times a nonzero square is not a sum of two squares ([note](../formalisations/sm-anchor.md))
- `SMAnchor.rat_two_sq_ne_three`: Three is not a sum of two rational squares ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisenstein_su2_dicyclic`: Over the lock's field `SU(2)` contains the dicyclic group of order 12 ([note](../formalisations/sm-anchor.md))
- `SMAnchor.gaussian_su2_no_dicyclic`: Over the Gaussian field `SU(2)` does not contain the dicyclic group of order 12 ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lock_order_norms`: Which lock orders are norms from `ℤ[i]` and from `ℤ[ω]` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.z6_wilson_not_selfdual`: The Wilson action of `ℤ₆` gauge theory has no self-dual coupling ([note](../formalisations/sm-anchor.md))
- `SMAnchor.summable_const_eq_zero`: A summable function is constant on an infinite set only with value `0` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.summable_class_eq_zero`: A summable class function vanishes on every infinite conjugacy class ([note](../formalisations/sm-anchor.md))
- `SMAnchor.summable_pow_class_eq_zero`: A class function with a summable power vanishes on every infinite conjugacy class ([note](../formalisations/sm-anchor.md))
- `SMAnchor.gauge_weight_support`: A summable gauge-invariant weight lives on the FC-centre ([note](../formalisations/sm-anchor.md))
- `SMAnchor.gauge_weight_support_sharp`: The FC-centre condition is sharp ([note](../formalisations/sm-anchor.md))
- `SMAnchor.controlled_translation_covariant`: Controlled translations are gauge covariant in any group ([note](../formalisations/sm-anchor.md))
- `SMAnchor.single_link_update_central`: A covariant update of a single link is a central translation ([note](../formalisations/sm-anchor.md))
- `SMAnchor.central_of_conj_finite`: In a dense subgroup of a connected group, an element with finitely many conjugates is central ([note](../formalisations/sm-anchor.md))
- `SMAnchor.gauge_weight_central`: On links in a dense subgroup of a connected group, a summable gauge-invariant weight sees only the centre ([note](../formalisations/sm-anchor.md))
- `SMAnchor.summable_discontinuous_dense`: On a dense subset of a connected space with closed points and more than one point, a summable function is discontinuous wherever it is nonzero ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fc_scalar_fin_two`: Two non-commuting 2×2 matrices without scalar powers leave only scalars with finitely many conjugates ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisHalfA_mem`: `eisHalfA ω` is special unitary ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisHalfB_mem`: `eisHalfB ω` is special unitary ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisenstein_weak_fc_scalar`: Over `ℤ[ω, 1/2]` the weak group has no non-scalar element with finitely many conjugates ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisenstein_weak_fc_pm_one`: Over `ℤ[ω, 1/2]` the FC-centre of the weak group is `{±1}` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisenstein_weak_gauge_weight`: Weak links over `ℤ[ω, 1/2]`: a summable gauge-invariant weight sees only `±1` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.blkUp_mem`: `blkUp` of a special unitary matrix is special unitary ([note](../formalisations/sm-anchor.md))
- `SMAnchor.blkDown_mem`: `blkDown` of a special unitary matrix is special unitary ([note](../formalisations/sm-anchor.md))
- `SMAnchor.scalar_of_commute_blocks`: A 3×3 matrix commuting with powers of four block matrices is scalar ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisenstein_weak_adjoint_table`: Weak tables with an adjoint pair of indices: only multiples of `1` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisenstein_colour_adjoint_table`: Colour tables with an adjoint pair of indices: only multiples of `1` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisenstein_colour_fc_scalar`: Over `ℤ[ω, 1/2]` the colour group has no non-scalar element with finitely many conjugates ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisenstein_sm_fc_central`: In the Standard Model's group over `ℤ[ω, 1/2]` only the centre has finitely many conjugates ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisenstein_sm_gauge_weight`: Standard Model links over `ℤ[ω, 1/2]`: a summable gauge-invariant weight sees only the centre ([note](../formalisations/sm-anchor.md))
- `SMAnchor.matter_average_support`: Matter that can be averaged over does not help ([note](../formalisations/sm-anchor.md))
- `SMAnchor.table_weight_support`: A summable weight on tables that is invariant under a family of transformations is nonzero only on tables with finitely many images ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisenstein_doublet_table`: Weak tables with one doublet index: only the zero table ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisenstein_triplet_table`: Colour tables with one triplet index: only the zero table ([note](../formalisations/sm-anchor.md))
- `SMAnchor.infinite_dist_of_compact`: Distances within an infinite set of points of a compact metric space take infinitely many values ([note](../formalisations/sm-anchor.md))
- `SMAnchor.gauge_class_sum_diverges`: Counting each gauge class once does not by itself make a local whole-number weight summable ([note](../formalisations/sm-anchor.md))
- `SMAnchor.summable_prod_links`: A product of summable one-link weights is summable over link configurations ([note](../formalisations/sm-anchor.md))
- `SMAnchor.exists_biinvariant_weight`: A countable group has a positive summable function invariant on both sides under a finite subgroup ([note](../formalisations/sm-anchor.md))
- `SMAnchor.exists_ruler_weight`: Site fields with a finite stabiliser make whole-number links summable ([note](../formalisations/sm-anchor.md))
- `SMAnchor.summable_den_pow`: Denominators make links summable ([note](../formalisations/sm-anchor.md))
- `SMAnchor.exists_local_ruler_weight`: Rulers give a local weight whose total is finite when each gauge class is counted once ([note](../formalisations/sm-anchor.md))
- `SMAnchor.finite_mod_centraliser`: Finitely many conjugates of finitely many elements: finite up to their common centraliser ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisenstein_stabiliser_finite`: Finitely many conjugates of six matrices: finite up to the centre ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisenstein_site_field_finite`: The site field that frees the whole-number links has a stabiliser that is finite up to the centre ([note](../formalisations/sm-anchor.md))
- `SMAnchor.holonomy_sum_diverges`: On a periodic lattice the stabiliser has to be finite outright ([note](../formalisations/sm-anchor.md))
- `SMAnchor.exists_invariant_lattice`: A finite group of symmetries keeps a lattice ([note](../formalisations/sm-anchor.md))
- `SMAnchor.exists_equivariant_lattice`: A site field with a finite stabiliser carries a ruler ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fixed_of_dense_finite_orbit`: A point with finitely many images under a dense part of a connected group is fixed by the whole group ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eq_zero_of_trace_mul`: A matrix whose products with all matrices have trace `0` is `0` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.scalar_of_commute_all`: A matrix that commutes with all matrices is a multiple of `1` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.finite_mod_scalars_of_finite_traces`: Finitely many traces leave finitely many conjugations ([note](../formalisations/sm-anchor.md))
- `SMAnchor.site_field_finite_of_span`: Without compactness: a finite total forces a stabiliser that is finite up to multiples of `1` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.exists_invariant_posDef`: A group of symmetries that is finite up to phases keeps a positive form ([note](../formalisations/sm-anchor.md))
- `SMAnchor.exists_equivariant_posDef`: A positive form that moves with the site field ([note](../formalisations/sm-anchor.md))
- `SMAnchor.exists_real_ruler`: A finite total forces a ruler at the real place too ([note](../formalisations/sm-anchor.md))
- `SMAnchor.ruler_invisible`: A ruler hides the larger group ([note](../formalisations/sm-anchor.md))
- `SMAnchor.ruler_invisible_iff`: Which subgroups can take the place of the stabiliser ([note](../formalisations/sm-anchor.md))
- `SMAnchor.ruler_invisible_self_iff`: On the elements of the group itself nothing smaller than the stabiliser will do ([note](../formalisations/sm-anchor.md))
- `SMAnchor.ruler_invisible_quotient`: For every subgroup there is a ruler that hides the larger group ([note](../formalisations/sm-anchor.md))
- `SMAnchor.gauge_ruler_invisible`: On a lattice, a ruler at every site hides the larger gauge group ([note](../formalisations/sm-anchor.md))
- `SMAnchor.finite_gauge_in_disguise`: A finite gauge group in disguise ([note](../formalisations/sm-anchor.md))
- `SMAnchor.gauge_matter_ruler_invisible`: The same with matter fields ([note](../formalisations/sm-anchor.md))
- `SMAnchor.exists_split_basis`: A positive form and an invertible Hermitian form have a common basis ([note](../formalisations/sm-anchor.md))
- `SMAnchor.split_of_preserves`: What preserves both forms is a pair of unitary blocks ([note](../formalisations/sm-anchor.md))
- `SMAnchor.stabiliser_split`: A finite total leaves only pairs of unitary blocks at a site ([note](../formalisations/sm-anchor.md))
- `SMAnchor.unitary_ruler_stabiliser`: What fixes the standard ruler in a unitary group with `|m|` plus and `|n|` minus signs is a pair of unitary blocks ([note](../formalisations/sm-anchor.md))
- `SMAnchor.indefinite_ruler_stabiliser`: With determinant one, what fixes the standard ruler is the group `S(U(p) × U(q))` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.isotropic_subspace_iff`: `p` plus signs and `q` minus signs cancel on some subspace of dimension `d` exactly when `d ≤ p` and `d ≤ q` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.isotropic_plane_iff`: Five variables and an isotropic plane mean three signs of one kind and two of the other ([note](../formalisations/sm-anchor.md))
- `SMAnchor.isotropic_half_iff`: In any number of variables, a cancelling subspace of half the dimension leaves one pair of signs, up to order ([note](../formalisations/sm-anchor.md))
- `SMAnchor.not_summable_of_fixed_unipotent`: Rulers at the primes alone are not enough: a site field that a unipotent fixes can give an infinite total ([note](../formalisations/sm-anchor.md))
- `SMAnchor.unipotent_pair_indefinite`: A pair of unipotents that preserves the indefinite form `diag(1, −1)` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.site_field_span_needed`: The spanning hypotheses of `site_field_finite_of_span` cannot be dropped ([note](../formalisations/sm-anchor.md))
- `SMAnchor.sum_two_eisenstein_norms`: Every natural number is a sum of two norms from `ℤ[ω]` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.exists_fin_two_scaled_unitary`: Every natural number `l` is the multiplier of a 2×2 matrix over `ℤ[ω]` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.signs_invisible_mod`: Over `ℤ[ω]` the primes cannot see how a form splits into plus signs and pairs of minus signs ([note](../formalisations/sm-anchor.md))
- `SMAnchor.signs_invisible_of_cast_eq_zero`: Over `ℤ[ω]/n` a form with pairs of minus signs is the form with plus signs only, in other coordinates ([note](../formalisations/sm-anchor.md))
- `SMAnchor.neg_form_isometry_iff`: A form and its negative have the same isometries ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hypercharge_unique`: Hypercharge from anomalies ([note](../formalisations/sm-anchor.md))
- `SMAnchor.sm_anomaly_free`: The Standard Model's hypercharges `1/6, −2/3, 1/3, −1/2, 1` solve the four anomaly equations. ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hypercharge_not_unique`: With a right-handed neutrino, no uniqueness ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hypercharge_unique_rat`: Hypercharge from the gauge anomalies alone, for rational charges ([note](../formalisations/sm-anchor.md))
- `SMAnchor.grav_of_gauge_rat`: Without `ν^c` and for rational hypercharges, the gravitational anomaly of one family vanishes when the gauge anomalies do ([note](../formalisations/sm-anchor.md))
- `SMAnchor.gauge_not_grav_real`: For real hypercharges the gauge anomalies can vanish while the gravitational one does not ([note](../formalisations/sm-anchor.md))
- `SMAnchor.anomaly_planes`: With a right-handed neutrino the solutions are three planes ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lock_hypercharge_free`: With a right-handed neutrino the lock does not fix the hypercharges ([note](../formalisations/sm-anchor.md))
- `SMAnchor.smFamily_consistent`: One family of the Standard Model is consistent and chiral, with fifteen Weyl fermions, and the lock acts trivially on it. ([note](../formalisations/sm-anchor.md))
- `SMAnchor.exotic_fourteen`: `exotic` is consistent and chiral, with fourteen Weyl fermions; no part of the lock acts trivially on it, since its `(3,2)` has `Y = 0`. ([note](../formalisations/sm-anchor.md))
- `SMAnchor.weyl_ge_fourteen`: Fourteen without a lock ([note](../formalisations/sm-anchor.md))
- `SMAnchor.weyl_ge_fifteen`: Fifteen with a lock: one family ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lock_smallest_charges`: With the lock of six the observed charges are the smallest that balance, for any number of families ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lock_part_smaller_charges`: Part of the lock is not enough ([note](../formalisations/sm-anchor.md))
- `SMAnchor.wedge_anomaly_succ`: The cubic anomaly of an antisymmetric power, in one formula ([note](../formalisations/sm-anchor.md))
- `SMAnchor.wedge_anomaly`: The cubic anomaly of antisymmetric powers ([note](../formalisations/sm-anchor.md))
- `SMAnchor.wedge_anomaly_compl`: The cubic anomaly changes sign from `Λ^k ℂⁿ` to `Λ^(n − k) ℂⁿ` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.wedge_coefficient_compl`: The coefficient changes sign under `k ↦ n − k` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.wedge_gravity`: Antisymmetric powers have no mixed anomaly with gravity ([note](../formalisations/sm-anchor.md))
- `SMAnchor.wedgeAnomaly_sum_cubes`: `wedgeAnomaly n k` is the cubic anomaly of `Λ^k ℂⁿ` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.antisymmetric_matter`: The smallest chiral anomaly-free matter in antisymmetric powers has fifteen Weyl fermions ([note](../formalisations/sm-anchor.md))
- `SMAnchor.antisymmetric_matter_attained`: The bound is attained ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fewest_carriers`: The fewest force carriers ([note](../formalisations/sm-anchor.md))
- `SMAnchor.wedge_content`: The content `Λ² + Λ⁴` of `ℂ⁵` is one Standard Model family ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fraction_packets`: Fifteen states from fractions ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fifteen_le_fraction_packets`: Fewer than fifteen states are impossible ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fraction_packets_attained`: Both lists are solutions ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fraction_packets_bound_needed`: The bound on the charges is needed ([note](../formalisations/sm-anchor.md))
- `SMAnchor.cutCharges_two_blocks`: The two lists are the two ways to cut five into two blocks ([note](../formalisations/sm-anchor.md))
- `SMAnchor.smallest_pieces`: The smallest pieces whose arrows carry balanced coloured matter hold copies of one family or its mirror image ([note](../formalisations/sm-anchor.md))
- `SMAnchor.low_pieces`: Pieces of rank one and two alone carry no balanced one-handed matter ([note](../formalisations/sm-anchor.md))
- `SMAnchor.pieces_charge`: On the four pieces of one family the slope is, up to a shift and a factor, the only charge that balances ([note](../formalisations/sm-anchor.md))
- `SMAnchor.pieces_charge_balanced`: The slope balances in full on one family ([note](../formalisations/sm-anchor.md))
- `SMAnchor.upward_arrows_never_balance`: Arrows of one hand that all run upwards never balance ([note](../formalisations/sm-anchor.md))
- `SMAnchor.balanced_pieces`: The smallest pieces with an arrow that balance in full hold copies of one family or its mirror image; colour need not be put in ([note](../formalisations/sm-anchor.md))
- `SMAnchor.markov_factor_le`: Markov's equation `x² + y² + z² = u x y z` has solutions in positive whole numbers only for `u ≤ 3` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fewest_pieces_close`: To close up exactly, pieces with an arrow must be at least four, and with four all arrows come in threes ([note](../formalisations/sm-anchor.md))
- `SMAnchor.closed_pieces_threefold`: The smallest pieces with an arrow that balance in full and close up exactly carry three copies of one family or its mirror image ([note](../formalisations/sm-anchor.md))
- `SMAnchor.family_closes_with_three`: Three copies of one family do close up exactly ([note](../formalisations/sm-anchor.md))
- `SMAnchor.neutrino_family_closes_with_two`: With a right-handed neutrino two copies close up, in the weaker sense asked of branes on a surface ([note](../formalisations/sm-anchor.md))
- `SMAnchor.copies_from_closing`: Up to one single shear, one family closes up only with three copies, and a family with a right-handed neutrino only with two ([note](../formalisations/sm-anchor.md))
- `SMAnchor.six_pieces_one_copy`: Six pieces can close up exactly with a single copy of one family ([note](../formalisations/sm-anchor.md))
- `SMAnchor.light_count`: With an arrow, and arrows counted by pairs of whole numbers, the charges that the balances allow fill two dimensions less than there are pieces ([note](../formalisations/sm-anchor.md))
- `SMAnchor.light_is_slope`: With four pieces that balance in full, an arrow and two different slopes, the only light is the slope ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_light_threefold`: If pieces close up exactly and leave exactly one kind of light, every kind of matter comes in threes ([note](../formalisations/sm-anchor.md))
- `SMAnchor.family_directions`: The four pieces of one family meet every direction exactly once modulo three, and modulo no other number ([note](../formalisations/sm-anchor.md))
- `SMAnchor.family_shears_close`: Sheared along their own directions, the four pieces of one family close up exactly at the strengths zero and three and at no other ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_le_copies`: Pieces with coprime rank and degree that are all different modulo `u` hold balanced matter only for `u ≥ 3` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.trace_two_iff_shear`: A symmetry of the grid of whole-number points of the plane that keeps its orientation has trace two exactly when it is a single shear or moves nothing ([note](../formalisations/sm-anchor.md))
- `SMAnchor.closed_triangle_threefold`: If three pieces with arrows running round in a triangle close up, with at most one single shear left over, all three numbers of arrows are multiples of three, and no larger number divides them all ([note](../formalisations/sm-anchor.md))
- `SMAnchor.up_quark_triangle`: If all copies are alike, the triangle of arrows behind the up-type quark masses closes up, with at most one single shear left over, only for three copies ([note](../formalisations/sm-anchor.md))
- `SMAnchor.triangle_and_one_more_shear`: If all copies are alike, the triangle of arrows behind the up-type quark masses and one more shear close up exactly only for three copies ([note](../formalisations/sm-anchor.md))
- `SMAnchor.triangle_against_the_arrows`: Met against its arrows, the triangle behind the up-type quark masses never closes up with one more shear, if all copies are alike ([note](../formalisations/sm-anchor.md))
- `SMAnchor.triangle_fits_iff`: If the three pieces between which the up-type quark masses run are all the breaks that an equation has outside infinity, there are, by Kodaira's list, at most three alike copies, whatever the number of Higgs-like doublets and in whichever order the three are met ([note](../formalisations/sm-anchor.md))
- `SMAnchor.plain_breaks_one_or_three`: If three single plain breaks are all the breaks that an equation has outside infinity, and the up-type quark masses run between them, there is, by Kodaira's list, one copy of these quarks, or there are three alike copies ([note](../formalisations/sm-anchor.md))
- `SMAnchor.triangle_ranks`: A triangle of arrows that closes up, with at most one single shear left over, balances on its own and has equally many arrows on two of its sides has ranks in the proportion `1 : 1 : 1` or `2 : 1 : 1` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.triangle_two_equal_pieces`: If the right-handed up-type quarks sit in equal shares on two pieces of the same charge, the triangle of arrows behind their masses can close up, with at most one single shear left over, only for four copies ([note](../formalisations/sm-anchor.md))
- `SMAnchor.triangle_unequal_pieces`: If the right-handed up-type quarks are shared between two different pieces, the triangle of arrows behind their masses can close up, with at most one single shear left over, for every number of copies from three on ([note](../formalisations/sm-anchor.md))
- `SMAnchor.family_finite_index_iff`: If all copies are alike, the shears of one family's pieces generate a group of finite index in the symmetries of their grid exactly for at most three copies ([note](../formalisations/sm-anchor.md))
- `SMAnchor.triangle_shears_free_iff`: Shears of one whole-number strength `u > 0` along `(1, 0)`, `(0, 1)` and `(r, 1)`, with `r` one or two, satisfy no relation exactly for `u ≥ 3` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.finite_index_free_iff`: Shears of one whole-number strength `u > 0` along `(1, 0)`, `(0, 1)` and `(r, 1)`, with `r` one or two, satisfy no relation and generate a group of finite index in the symmetries of the grid only for `u = 3` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.up_quark_triangle_finite_index_free_iff`: If all copies are alike and have one or two Higgs-like doublets each, the shears of the three pieces behind the up-type quark masses satisfy no relation and generate a group of finite index in the symmetries of the grid of charges exactly for three copies ([note](../formalisations/sm-anchor.md))
- `SMAnchor.two_directions_iff`: Shears of one whole-number strength `u > 0` along `(1, 0)` and `(0, 1)` satisfy no relation and generate a group of finite index in the symmetries of the grid only for `u = 2` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.equation_breaks`: If a curve `y² = x³ - 3 A x + 2 B`, with polynomials `A` and `B` in one variable, breaks, but only by pinching and never at infinity, it breaks at four values of the variable or more ([note](../formalisations/sm-anchor.md))
- `SMAnchor.breaks_count`: If a curve `y² = x³ - 3 A x + 2 B`, with polynomials `A` and `B` in one variable, breaks, but only by pinching and never at infinity, the strengths of its breaks add up to a multiple of twelve, and four breaks are the fewest ([note](../formalisations/sm-anchor.md))
- `SMAnchor.four_equal_breaks_iff`: If a curve `y² = x³ - 3 A x + 2 B`, with polynomials `A` and `B` in one variable, breaks at exactly four values of the variable, only by pinching and never at infinity, and equally strongly at all four, then each break has strength three ([note](../formalisations/sm-anchor.md))
- `SMAnchor.family_from_equation_iff`: The four pieces of one family, in `u` copies, can have the strengths of the four breaks of a curve `y² = x³ - 3 A x + 2 B`, with polynomials `A` and `B` in one variable, that breaks only by pinching and never at infinity, exactly when `u` is an odd multiple of three ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_turn_triangle`: If pieces close up exactly and turn no direction more than once full circle, and `x`, `y` and `z` arrows run round three of them in the order in which these three are met, then `x y z ≤ x² + y² + z²` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_turn_at_most_three`: If pieces close up exactly and turn no direction more than once full circle, a triangle of arrows that is met in its own order has room for at most three alike copies of the up-type quarks, if each copy has one, two or three Higgs-like doublets of its own ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_copies_fill_one_turn`: If pieces close up exactly, turn no direction more than once full circle and contain three neighbours whose three alike copies of the up-type quarks close up with at most one single shear left over, then no arrow runs between any two of the other pieces ([note](../formalisations/sm-anchor.md))
- `SMAnchor.four_pieces_one_turn`: Four pieces, or fewer, turn no direction more than once full circle ([note](../formalisations/sm-anchor.md))
- `SMAnchor.shared_quarks_six_copies`: If the right-handed up-type quarks are shared between two different pieces, four pieces can close up exactly with six copies ([note](../formalisations/sm-anchor.md))
- `SMAnchor.four_copies_other_doublets`: Pieces that close up exactly and have strengths that add up to twelve can carry four alike copies of the up-type quarks, met in the order of the arrows, if each copy has four Higgs-like doublets, and also if all copies together have two ([note](../formalisations/sm-anchor.md))
- `SMAnchor.against_the_arrows_five_copies`: Twelve pieces with coprime charges that close up exactly can carry five alike copies of the up-type quarks, if the three pieces of their triangle are met against the arrows ([note](../formalisations/sm-anchor.md))
- `SMAnchor.two_turns_five_copies`: Twenty-four pieces with coprime charges that close up exactly can carry five alike copies of the up-type quarks, also if the three pieces of their triangle are met in the order of the arrows ([note](../formalisations/sm-anchor.md))
- `SMAnchor.alike_copies_trace`: If all matter comes in `N` alike copies, going round any list of pieces leaves a symmetry of the plane whose trace is `2 - N ^ 2 * S` up to a multiple of `N ^ 3`, where `S` is the sum of the squares of the numbers of arrows in one copy ([note](../formalisations/sm-anchor.md))
- `SMAnchor.copies_divide_squares`: If all matter between some pieces comes in `N` alike copies and the pieces close up, with at most one single shear left over, `N` divides the sum of the squares of the numbers of arrows in one copy, in whatever order the pieces are met ([note](../formalisations/sm-anchor.md))
- `SMAnchor.alike_copies_close`: If all numbers of arrows between some pieces are multiples of one number `N ≥ 3`, and going round the pieces stretches no direction by a fixed factor in every round, they close up, with at most one single shear left over ([note](../formalisations/sm-anchor.md))
- `SMAnchor.family_closes_in_any_order`: The four pieces of a family without a right-handed neutrino can be put in an order in which they close up, with at most one single shear left over, exactly for three alike copies, the five pieces of a family with one exactly for two, and the pieces of a left-right symmetric family and of a family with leptons as a fourth colour for no number of copies ([note](../formalisations/sm-anchor.md))
- `SMAnchor.family_fits_iff`: If the pieces of one whole family, in `u` alike copies, are all the breaks that an equation has outside infinity, then, by Kodaira's list, `u` is one or three for the four pieces of a family without a right-handed neutrino, one or two for the five pieces of a family with one, and one for the four pieces of a left-right symmetric family, and for the five pieces of a family with leptons as a fourth colour no number is possible ([note](../formalisations/sm-anchor.md))
- `SMAnchor.alike_copies_own_grid`: If all numbers of arrows between some pieces are multiples of `N`, there are two charges, with a multiple of `N` arrows between them, that span the grid of all the charges, and in this grid the shear of every piece has a multiple of `N` as its strength ([note](../formalisations/sm-anchor.md))
- `SMAnchor.alike_copies_left_over`: If every piece shears the grid of the charges with a multiple of `N` as its strength, and going round a list of pieces leaves one single shear, its strength is a multiple of `N` as well ([note](../formalisations/sm-anchor.md))
- `SMAnchor.alike_breaks_at_most_five`: If a curve `y² = x³ - 3 A x + 2 B`, with polynomials `A` and `B` in one variable, breaks, but only by pinching and never at infinity, and every break has strength `N` or more, then `N` is at most five, and at most three if the strengths add up to twelve ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_or_more_is_three`: If a curve `y² = x³ - 3 A x + 2 B`, with polynomials `A` and `B` in one variable, breaks only by pinching and never at infinity, and the strengths of its breaks add up to twelve and are all three or more, there are exactly four breaks, each of strength three ([note](../formalisations/sm-anchor.md))
- `SMAnchor.equal_breaks_iff`: A curve `y² = x³ - 3 A x + 2 B`, with polynomials `A` and `B` in one variable, that breaks only by pinching, never at infinity and everywhere equally strongly exists for the strengths one to five and for no others, and with strengths that add up to twelve for one, two and three and for no others ([note](../formalisations/sm-anchor.md))
- `SMAnchor.strengths_count_turns`: If pieces close up exactly, their strengths add up to twelve times the number of full turns ([note](../formalisations/sm-anchor.md))
- `SMAnchor.strengths_in_every_grid`: The strengths of shears that close up add up to the same number in every grid that the shears keep ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_turn_iff_twelve`: When pieces close up exactly, the strengths add up to at most twelve exactly if no direction is turned more than once full circle ([note](../formalisations/sm-anchor.md))
- `SMAnchor.twelve_at_most_three`: If pieces close up exactly and their strengths add up to twelve, a triangle of arrows that is met in its own order has room for at most three alike copies of the up-type quarks, if each copy has one, two or three Higgs-like doublets of its own ([note](../formalisations/sm-anchor.md))
- `SMAnchor.turns_need_pieces`: One or more pieces with nonzero charges that close up exactly and turn a direction `t` times full circle are at least `2 t + 2` in number ([note](../formalisations/sm-anchor.md))
- `SMAnchor.alike_copies_limit`: If pieces with an arrow between two of them close up, by themselves or with one more shear that turns the same way round, and all numbers of arrows between them are multiples of `N`, then `N` is at most five; if all strengths together add up to twelve, `N` is at most three, and for `N = 3` exactly four of the shears move anything ([note](../formalisations/sm-anchor.md))
- `SMAnchor.alike_copies_iff`: Pieces that close up exactly and have an arrow can have all their numbers of arrows divisible by `N` for the numbers `N` from one to five and for no others, and with strengths that add up to twelve for one, two and three and for no others ([note](../formalisations/sm-anchor.md))
- `SMAnchor.alike_copies_least_strength`: If pieces that close up exactly have an arrow and all their numbers of arrows are multiples of four, their strengths add up to at least twenty-four, and to at least sixty if the numbers are multiples of five; both sums occur ([note](../formalisations/sm-anchor.md))
- `SMAnchor.four_pieces_all_joined`: If four pieces close up exactly and an arrow runs between two of them, then arrows run between any two of them, and their number is a multiple of three but not of nine ([note](../formalisations/sm-anchor.md))
- `SMAnchor.four_ranks_threefold`: If four pieces close up exactly, an arrow runs between two of them and the arrows balance in number at two of them, then the number of branes is a multiple of three on exactly one of the four pieces, or on all four ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_more_piece_closes`: If three pieces close up with at most one single shear left over and an arrow runs between two of them, then one more piece closes them up exactly ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_ranks_threefold`: If three pieces close up with at most one single shear left over, an arrow runs between two of them and the arrows balance in number at two of them, then the number of branes is a multiple of three on all three pieces or on none ([note](../formalisations/sm-anchor.md))
- `SMAnchor.smallest_on_every_piece`: If four pieces close up exactly, an arrow runs between two of them, the arrows balance in number at two of them, no piece is empty and at least two have a rank above one, then the ranks add up to seven or more, and to seven only for the ranks `3, 2, 1, 1` in some order ([note](../formalisations/sm-anchor.md))
- `SMAnchor.other_ranks_on_every_piece`: Four pieces of ranks `3, 1, 1, 1` can close up exactly and balance in number at every piece, and so can four pieces of ranks `3, 2, 1, 1` with six arrows, not three, between the pieces of rank three and two ([note](../formalisations/sm-anchor.md))
- `SMAnchor.ranks_fix_arrows`: If four pieces close up exactly, an arrow runs between two of them, the charges of all branes add up to zero and no rank is zero, then the ranks and one sign fix all arrows ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lists_below_ten_branes`: Four occupied pieces that close up exactly, with an arrow between two of them and with charges that add up to zero over all branes, have the ranks `3, 1, 1, 1` or `3, 2, 1, 1`, or at least ten branes ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fewest_matter_fields`: Among four occupied pieces that close up exactly, with an arrow between two of them and with charges that add up to zero over all branes, three copies of one family, or of its mirror image, have the fewest matter fields, `57`, and every other list has at least `60` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.light_needs_three_stacks`: If branes bind into stacks, the charges of all branes add up to zero, one of the stacks has a charge, and light is left, then there are at least three stacks ([note](../formalisations/sm-anchor.md))
- `SMAnchor.smallest_with_light_and_force`: Among four pieces with an arrow that close up exactly, balance and can leave light beside a strong force of three or more colours whose matter can be heavy, three copies of one family, or of its mirror image, make the smallest list, by branes, by carriers of force and by matter fields ([note](../formalisations/sm-anchor.md))
- `SMAnchor.two_like_branes_are_enough`: If like branes part only to bind, four occupied pieces with an arrow that close up exactly, balance and can leave light beside a strong force of two or more colours whose matter can be heavy carry three copies of one family, or of its mirror image, or they have at least ten branes ([note](../formalisations/sm-anchor.md))
- `SMAnchor.light_and_force_without_closing`: Let four occupied pieces with at most seven branes balance, with arrows between any two, and let like branes part only to bind. If light is left beside a strong force of three or more colours whose matter can be heavy, the ranks are `3, 2, 1, 1` and the three kinds of quark field come in equally many copies; how many is left open ([note](../formalisations/sm-anchor.md))
- `SMAnchor.families_leave_light`: Any number of copies of one family on pieces of ranks `3, 2, 1, 1` can leave light beside a strong force of three colours whose matter can be heavy, and in only one way ([note](../formalisations/sm-anchor.md))
- `SMAnchor.equal_copies_are_three`: If four pieces with an arrow close up exactly, and between one of them and two others equally many arrows run, in whatever direction, then that number is three ([note](../formalisations/sm-anchor.md))
- `SMAnchor.five_pieces_never_close`: Five pieces with charges other than zero never close up exactly ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fewest_branes_with_light_and_force`: However many occupied pieces with charges other than zero close up exactly, with an arrow and with charges that add up to zero over all branes: to leave light beside a strong force of three or more colours whose matter can be heavy they need seven branes, and with seven they carry three copies of one family or of its mirror image ([note](../formalisations/sm-anchor.md))
- `SMAnchor.any_number_of_families_leaves_light`: Pieces that need not close up can leave light beside a strong force with any number of copies of one family ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_families_close_with_light`: Three copies of one family can close up exactly, balance and leave light beside a strong force ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_fact_alone`: Four pieces of ranks `3, 1, 1, 1` can close up exactly, balance and leave a strong force of three colours whose matter can be heavy, or leave light, with fewer branes than three families need ([note](../formalisations/sm-anchor.md))
- `SMAnchor.empty_piece_and_two_like_branes`: Four pieces of ranks `0, 2, 2, 2` can close up exactly, balance and leave light beside a strong force of two colours whose matter can be heavy ([note](../formalisations/sm-anchor.md))
- `SMAnchor.six_pieces_with_light_and_force`: Six pieces that close up exactly and balance can leave light beside a strong force with fewer matter fields than three families have ([note](../formalisations/sm-anchor.md))
- `SMAnchor.open_list_with_light_and_force`: If one more shear may be left over, four pieces of ranks `3, 1, 1, 1` can leave light beside a strong force of three colours whose matter can be heavy ([note](../formalisations/sm-anchor.md))
- `SMAnchor.matter_differs_iff`: For three or more families, and for no smaller number, there are mixing tables that cannot be made real, so that matter and antimatter can behave differently ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_families_from_both_sides`: If pieces with matter between them close up exactly in one full turn, all this matter comes in as many alike copies as there are families, and the mixing of the quarks can tell matter from antimatter, there are exactly three families, and exactly four of the pieces have a charge ([note](../formalisations/sm-anchor.md))
- `SMAnchor.stack_rule_gives_three`: Stacks that obey the whole rule are always four, the number of families in it is three, and if they hold fewer than ten branes they are the stacks of the Standard Model's families or of their mirror image ([note](../formalisations/sm-anchor.md))
- `SMAnchor.stack_rule_iff`: The whole rule can be met with three families and with no other number ([note](../formalisations/sm-anchor.md))
- `SMAnchor.masses_on_four_stacks`: On the four stacks of the families a single Higgs field can give the electron its mass only as the complex conjugate of one that serves the up-type quarks, the down-type quarks need another one, and every allowed term keeps the number of quarks less the number of antiquarks ([note](../formalisations/sm-anchor.md))
- `SMAnchor.neutrino_mass_on_four_stacks`: On the four stacks of the families two lepton doublets and two further strings have the total charge zero only if both further strings are complex conjugates of the Higgs field that serves the down-type quarks ([note](../formalisations/sm-anchor.md))
- `SMAnchor.higgs_fields_stay_apart`: On the four stacks of the families every allowed product of the two Higgs fields contains each of them as often as its complex conjugate, and no single Higgs field gives a mass to a pair of matter particles with their charges ([note](../formalisations/sm-anchor.md))
- `SMAnchor.outside_effect_leaves_two_charges`: If something outside the four stacks of the families supplies the charge of a product of the two Higgs fields, the electron can get its mass from the Higgs field of the down-type quarks as well, and every charge that all terms then keep is made up of two: the number of quarks less the number of antiquarks, and the hypercharge ([note](../formalisations/sm-anchor.md))
- `SMAnchor.doublets_left_over`: If stacks balance and `N` quark doublets run from a stack of `m` branes to the weak stack, then `m N` doublets, less those that arrive, run on from there to the other stacks, and no single string makes up for the charges of two doublets that leave ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_families_give_a_curve_and_a_point`: For three families two numbers made from the tables of squared masses, less their averages, are the coordinates of a point on a second curve, and this curve depends only on the plane curve of the two tables ([note](../formalisations/sm-anchor.md))
- `SMAnchor.such_a_curve_can_be_elliptic`: There are tables of squared masses for three families, less their averages, for which this second curve is an elliptic curve and matter differs from antimatter ([note](../formalisations/sm-anchor.md))
- `SMAnchor.antimatter_has_the_same_curve`: Matter and antimatter have the same plane curve, for any number of families ([note](../formalisations/sm-anchor.md))
- `SMAnchor.antimatter_is_the_opposite_point`: For three families antimatter is the opposite point: the first of the two numbers is the same as for matter, and the second changes its sign ([note](../formalisations/sm-anchor.md))
- `SMAnchor.curve_and_point_know_everything`: For three families two pairs of tables of squared masses agree up to the choice of the basis exactly if they have the same plane curve and the same two numbers ([note](../formalisations/sm-anchor.md))
- `SMAnchor.matter_is_like_antimatter_iff`: For three families matter and antimatter have the same masses and the same mixing exactly if C. Jarlskog's determinant is zero, that is, if the point on the curve is its own opposite ([note](../formalisations/sm-anchor.md))
- `SMAnchor.alike_iff_mixing_can_be_made_real`: If no two quarks of the same charge have the same mass, matter and antimatter have the same tables of squared masses, up to the choice of the basis, exactly if the mixing table can be made real ([note](../formalisations/sm-anchor.md))
- `SMAnchor.curve_knows_everything_iff`: The plane curve alone fixes the squared masses and the mixing exactly if there are at most two families ([note](../formalisations/sm-anchor.md))
- `SMAnchor.like_arrows_le`: At an orbifold point whose group keeps a supersymmetry, at most as many like arrows run between two kinds of brane as there are complex directions ([note](../formalisations/sm-anchor.md))
- `SMAnchor.orbifold_families`: At a cyclic orbifold point of three complex directions whose group keeps a supersymmetry, three families occur only for the group of order three ([note](../formalisations/sm-anchor.md))
- `SMAnchor.yukawa_charges`: Families ([note](../formalisations/sm-anchor.md))
- `SMAnchor.family_anomalies`: The anomalies of a family symmetry ([note](../formalisations/sm-anchor.md))
- `SMAnchor.family_anomaly_free_iff`: Discrete family symmetries ([note](../formalisations/sm-anchor.md))
- `SMAnchor.family_number_free`: No number of families is singled out ([note](../formalisations/sm-anchor.md))
- `SMAnchor.families_eq_colours`: With each lepton family one copy of the same `n`-plet, `SU(3)_L` and `SU(4)_L` copy the number of colours ([note](../formalisations/sm-anchor.md))
- `SMAnchor.triality_families`: Baryon triality asks for a multiple of three families ([note](../formalisations/sm-anchor.md))
- `SMAnchor.z16_families`: The mod-16 anomaly ties the neutrinos to the families ([note](../formalisations/sm-anchor.md))
- `SMAnchor.wang_families`: With three colours and `ν^c`, a mod-24 condition makes the number of families a multiple of `3` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.anomaly_families`: An anomaly gives the families only the order of one family's anomaly ([note](../formalisations/sm-anchor.md))
- `SMAnchor.trace_anomaly_ray`: The trace-anomaly ray ([note](../formalisations/sm-anchor.md))
- `SMAnchor.trace_anomaly_relation`: Without ordinary scalars (`n₀ = 0`), two of the three conditions suffice ([note](../formalisations/sm-anchor.md))
- `SMAnchor.trace_anomaly_weight`: The vacuum-energy weight decides `n₀ = 0` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.trace_anomaly_colours`: Colours and families from `nh = 4 n₁` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.trace_anomaly_families`: Families from the trace anomaly ([note](../formalisations/sm-anchor.md))
- `SMAnchor.trace_anomaly_singlets`: With three colours the count gives three families exactly when each has four colour singlets ([note](../formalisations/sm-anchor.md))
- `SMAnchor.trace_anomaly_vectors`: The left-right and Pati-Salam vectors give no solution with three colours ([note](../formalisations/sm-anchor.md))
- `SMAnchor.trace_anomaly_one_colour`: The one-colour solution is vector-like if each family is anomaly-free ([note](../formalisations/sm-anchor.md))
- `SMAnchor.trace_anomaly_spinor`: Spinor families: the count leaves five two-block solutions ([note](../formalisations/sm-anchor.md))
- `SMAnchor.trace_anomaly_spinor_two`: With two blocks, both of size at least `2`, only the Standard Model remains ([note](../formalisations/sm-anchor.md))
- `SMAnchor.trace_anomaly_three_blocks`: A third block lets in a one-family model ([note](../formalisations/sm-anchor.md))
- `SMAnchor.trace_anomaly_spinor_lock`: The spinor count and the lock test leave four two-block solutions ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spinor_family_anomaly`: Spinor families are free of perturbative gauge anomalies, except over three indices ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spinor_family_conjugate`: For even `s` the spinor family is not chiral ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spinor_family_centre`: For odd `s ≥ 3` the spinor family is chiral ([note](../formalisations/sm-anchor.md))
- `SMAnchor.trace_anomaly_spinor_chiral`: Two blocks, two theories ([note](../formalisations/sm-anchor.md))
- `SMAnchor.trace_anomaly_spinor_replicated`: Any number of blocks, with two conditions changed ([note](../formalisations/sm-anchor.md))
- `SMAnchor.trace_anomaly_spinor_all`: Every theory that passes the spinor count with two or more blocks ([note](../formalisations/sm-anchor.md))
- `SMAnchor.trace_anomaly_spinor_fields`: The field each theory's lock needs ([note](../formalisations/sm-anchor.md))
- `SMAnchor.trace_anomaly_spinor_wang`: Wang's mod-24 condition on the nine ([note](../formalisations/sm-anchor.md))
- `SMAnchor.trace_anomaly_spinor_cyclic`: A cyclic lock instead of more than one family ([note](../formalisations/sm-anchor.md))
- `SMAnchor.trace_anomaly_spinor_five`: The two-block conditions, with any number of blocks ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fibre_twin`: The Higgsing network does not single out the Standard Model's fibre ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fibre_three_families`: Three families: the bases the D3 count allows ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fibre_d3_families`: The D3 count does not fix the number of families ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fibre_forced_families`: The D3 count leaves three as the only number of families exactly on the bases with `K̄³ = 6` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.data_zero_set`: Any finite data are singled out by an equation ([note](../formalisations/sm-anchor.md))
- `SMAnchor.described_countable`: The points that a countable stock of rules singles out are countably many ([note](../formalisations/sm-anchor.md))
- `SMAnchor.described_null`: Whatever counts as a rule, almost no exact constants have one ([note](../formalisations/sm-anchor.md))
- `SMAnchor.window_undecided`: No measurement decides whether the constants have a rule ([note](../formalisations/sm-anchor.md))
- `SMAnchor.rules_predict_few`: Few rules predict few outcomes ([note](../formalisations/sm-anchor.md))
- `SMAnchor.exists_short_texts`: The texts of at most `L` letters in a two-letter alphabet are fewer than `2 ^ (L + 1)`. ([note](../formalisations/sm-anchor.md))
- `SMAnchor.short_rules_predict_few`: What a rule is worth ([note](../formalisations/sm-anchor.md))
- `SMAnchor.exists_exact_finite_average`: Any finite list of averages is reproduced exactly by few points of a dense set ([note](../formalisations/sm-anchor.md))
- `SMAnchor.exists_exact_link_average`: Averages over link variables are exact averages over links from a dense set ([note](../formalisations/sm-anchor.md))
- `SMAnchor.exists_exact_weighted_average`: Averages with a law are exact averages with the same law over links from a dense set ([note](../formalisations/sm-anchor.md))
- `SMAnchor.circle_denseRange_zpow_of_trace`: A rational trace that is not a whole number gives dense powers ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisenstein_su2_dense`: The weak force's group is filled by whole numbers over powers of `13` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisenstein_su3_dense`: The strong force's group is filled by whole numbers over powers of `13` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.smOfFactors_surjective`: Every element of `S(U(2) × U(3))` is `(u³ a, u⁻² b)` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.smGroup_compact_connected`: `S(U(2) × U(3))` is compact and connected ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisenstein_sm_dense`: The Standard Model's group is filled by whole numbers over powers of `13` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisenstein_sm_gauge_weight_thirteen`: Once `13` is allowed below the line, a summable gauge-invariant weight sees only hypercharge ([note](../formalisations/sm-anchor.md))
- `SMAnchor.sm_averages_whole_numbers`: A few whole-number configurations reproduce the Standard Model's forces on a lattice exactly, for any finite list of measurements ([note](../formalisations/sm-anchor.md))
- `SMAnchor.exists_finite_total_of_finite_stabilisers`: Finite stabilisers and countably many kinds of site values are enough ([note](../formalisations/sm-anchor.md))
- `SMAnchor.finite_total_iff_finite_stabilisers`: When the total is finite: exactly when no site value is fixed by infinitely many transformations ([note](../formalisations/sm-anchor.md))
- `SMAnchor.finite_total_links_iff`: Without a site field the total is finite only for a finite group ([note](../formalisations/sm-anchor.md))
- `SMAnchor.exists_finite_joint_centraliser`: Finitely many elements see every transformation that is not a multiple of `1` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.exists_exact_biinvariant_weight`: A law for one link with finite support, exact averages and exact invariance ([note](../formalisations/sm-anchor.md))
- `SMAnchor.exact_weight_links`: The same for all links of a finite graph at once ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fixed_law_sum_mean_le`: A fixed law freezes ([note](../formalisations/sm-anchor.md))
- `SMAnchor.exists_exact_integrals_on_open`: Integrals over an open set are exact finite sums over any dense set, also for complex densities ([note](../formalisations/sm-anchor.md))
- `SMAnchor.familyTrace_diagonal`: The trace on one family in terms of eigenvalues ([note](../formalisations/sm-anchor.md))
- `SMAnchor.familyTrace_sub_inv`: Left minus right is a determinant ([note](../formalisations/sm-anchor.md))
- `SMAnchor.family_symmetric_iff`: A link treats left and right alike exactly when it leaves a direction alone ([note](../formalisations/sm-anchor.md))
- `SMAnchor.family_chirality`: The same for unitary links ([note](../formalisations/sm-anchor.md))
- `SMAnchor.light_beside_iff`: What a circle must do to survive beside a strong force ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lightBeside_iff`: Light beside a strong force needs two directions to be left over ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lightBeside_five`: Of the splits of five directions only `3 + 2` leaves light beside its larger force ([note](../formalisations/sm-anchor.md))
- `SMAnchor.light_is_unique`: The light that is left is the electric charge ([note](../formalisations/sm-anchor.md))
- `SMAnchor.copies_equal`: The five kinds of particles come in equal numbers ([note](../formalisations/sm-anchor.md))
- `SMAnchor.closing_common_divisor`: If pieces close up exactly, whatever divides all arrows between all but one of them divides the arrows of that one too ([note](../formalisations/sm-anchor.md))
- `SMAnchor.full_lock`: Let four pieces with an arrow balance in number, and let the charges of any three span the same grid as all four. Then the lock between light and the other forces is as large as the ranks allow ([note](../formalisations/sm-anchor.md))
- `SMAnchor.closing_locks_light`: If four pieces with an arrow balance in number, closing up exactly is enough for the largest lock that the ranks allow ([note](../formalisations/sm-anchor.md))
- `SMAnchor.no_lock_without_the_condition`: Four pieces of ranks `3, 2, 1, 1` can balance in number and leave light without any lock ([note](../formalisations/sm-anchor.md))
- `SMAnchor.family_light_charges`: On pieces that carry any number of copies of one family, whatever is built only from strings between them and feels neither the strong nor the weak force has a whole number of the electron's charges ([note](../formalisations/sm-anchor.md))
- `SMAnchor.light_charges_count_opposite_matter`: If four occupied pieces with an arrow balance in number, the charge of light on the strings between two of them is, up to its sign and one common factor, the number of matter fields between the two others ([note](../formalisations/sm-anchor.md))
- `SMAnchor.family_forces_are_sm_group`: What the anomalies leave of the forces on pieces that carry `u` copies of one family is the Standard Model's group `S(U(2) × U(3))`, times a common phase, times two phases whose `u`-th power is one ([note](../formalisations/sm-anchor.md))
- `SMAnchor.family_matter_is_standard`: The common phase acts on no matter between the pieces of one family, and the Standard Model's group acts on this matter as on one family with a pair of Higgs-like doublets ([note](../formalisations/sm-anchor.md))
- `SMAnchor.disturbances_spare_the_group`: On the pieces of one family, a further instanton that leaves light and the common phase alone breaks nothing of the Standard Model's group ([note](../formalisations/sm-anchor.md))
- `SMAnchor.bound_forces_are_strong_and_light`: When the Higgs fields have taken their values, the anomalies leave the group `U(3)` of the strong force and light on pieces that carry `u` copies of one family, times a common phase, times a phase whose `u`-th power is one ([note](../formalisations/sm-anchor.md))
- `SMAnchor.mirrored_pieces_close`: Pieces and their images in a mirror close up exactly if and only if going round the pieces alone gives `1` or `-1` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.mirrored_sets_twist`: If all pieces are sheared along a direction that a mirror reverses, pieces and images close up exactly if and only if they did before, and the balance, the strengths and the arrows among the pieces stay the same ([note](../formalisations/sm-anchor.md))
- `SMAnchor.mirror_needs_three_pairs`: Pieces with charges other than zero that close up exactly together with their images in a mirror are at least three, and if they are exactly three, two arrows run between any two of them ([note](../formalisations/sm-anchor.md))
- `SMAnchor.mirrored_families_two_or_four`: Let just three stacks, of `3`, `2` and `1` branes, close up exactly with their images in a mirror and balance. Then the number of quark doublets is even, and if there are no colour sextets and as many up antiquarks as quark doublets, it is zero, two or four ([note](../formalisations/sm-anchor.md))
- `SMAnchor.mirror_needs_six_places`: If pieces with charges other than zero have an arrow and close up exactly, and a mirror only reorders their charges, there are at least six of them ([note](../formalisations/sm-anchor.md))
- `SMAnchor.mirrored_force_needs_ten_branes`: Let pieces with charges other than zero, none of them empty, have an arrow and close up exactly, and let a mirror only reorder them. If a stack of three or more branes is not its own image, there are at least ten branes, every image counted ([note](../formalisations/sm-anchor.md))
- `SMAnchor.five_branes_and_their_images`: Five branes and their images in a mirror can close up exactly, balance and leave light beside a strong force of three colours whose matter can be heavy, without a weak force ([note](../formalisations/sm-anchor.md))
- `SMAnchor.mirrored_two_and_four_families`: Stacks of `3`, `2` and `1` branes that close up exactly with their images in a mirror and balance can carry two families of the Standard Model, and they can carry four ([note](../formalisations/sm-anchor.md))
- `SMAnchor.mirrored_three_families_with_an_empty_piece`: Stacks of `3`, `2` and `1` branes, each with an image of its own in a mirror, can close up exactly, balance and carry three families of the Standard Model if there is also an empty piece ([note](../formalisations/sm-anchor.md))
- `SMAnchor.mirrored_two_families`: Five branes, their images in a mirror and one empty piece can close up exactly, balance and carry two families of the Standard Model and no other matter ([note](../formalisations/sm-anchor.md))
- `SMAnchor.mirrored_three_families_alone`: Five branes, their images in a mirror and three empty pieces can close up exactly, balance and carry three families of the Standard Model and no other matter ([note](../formalisations/sm-anchor.md))
- `SMAnchor.mirrored_three_families`: Stacks of `3`, `3` and `1` branes that close up exactly with their images in a mirror and balance can carry three families of the Standard Model, with the weak force inside a second `SU(3)` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.mirrored_any_number_of_families`: With images in a mirror, stacks of `3`, `2`, `1` and `1` branes that close up exactly can carry any number of families of the Standard Model ([note](../formalisations/sm-anchor.md))
- `SMAnchor.mirrored_any_number_on_three_stacks`: With images in a mirror, as few as three stacks that close up exactly, of `3`, `3` and `1` branes, can carry any number of families of the Standard Model ([note](../formalisations/sm-anchor.md))
- `SMAnchor.mirrored_four_places`: Four pieces can close up exactly while a mirror reorders the charges of three of them and reverses the fourth, and with the fourth empty they can carry three families of `SU(5)` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.own_image_even`: If pieces close up exactly, one of them stands alone and all others come in pairs of a piece and its image in a mirror, then the number of arrows between the one that stands alone and any charge is even ([note](../formalisations/sm-anchor.md))
- `SMAnchor.never_three_without_empty_pieces`: Let stacks of branes close up exactly with their images in a mirror and balance, each with an image of its own and none of them empty. If the strong force lives on one stack of three and the weak force on one stack of two, the hypercharge has no anomaly, and there are no coloured particles beside the quarks and antiquarks of the families and no triplets of the weak force, then there are not three families ([note](../formalisations/sm-anchor.md))
- `SMAnchor.two_families_without_empty_pieces`: Two families of the Standard Model with right-handed neutrinos and no other matter can live on stacks that close up exactly with their images in a mirror, without an empty piece ([note](../formalisations/sm-anchor.md))
- `SMAnchor.balance_and_light_give_families`: However many single branes there are beside a stack of three and a stack of two, the balance and a hypercharge without anomaly leave whole families of the Standard Model, as many as there are arrows from the stack of three to the stack of two ([note](../formalisations/sm-anchor.md))
- `SMAnchor.net_families_leave_light`: A stack of three, a stack of two and any number of single branes that balance and carry families of the Standard Model can leave light beside a strong force of three colours whose matter can be heavy ([note](../formalisations/sm-anchor.md))
- `SMAnchor.closed_sets_twist`: Two sets of pieces that each close up exactly can be put together and twisted against each other, and the whole still closes up exactly ([note](../formalisations/sm-anchor.md))
- `SMAnchor.further_pieces_close_any_set`: Any set of pieces whatever can be closed up exactly by adding further pieces ([note](../formalisations/sm-anchor.md))
- `SMAnchor.any_number_of_families_on_eight_pieces`: Without any images, eight pieces that close up exactly can carry any number of families of the Standard Model ([note](../formalisations/sm-anchor.md))
- `SMAnchor.seven_branes_or_nine`: Pieces with charges other than zero that close up exactly and balance, none of them empty, and that give both a strong and a weak force have seven branes or at least nine. Seven carry three families of the Standard Model, if light is left and all matter of the strong force can be heavy ([note](../formalisations/sm-anchor.md))
- `SMAnchor.other_numbers_need_nine_branes`: On a stack of three branes, a stack of two and single branes that close up exactly, three families can do with seven branes, and any other number of families takes at least nine ([note](../formalisations/sm-anchor.md))
- `SMAnchor.seven_branes_with_empty_pieces`: If pieces may be empty, seven branes are enough for any number of families, and the whole closes up exactly ([note](../formalisations/sm-anchor.md))
- `SMAnchor.nine_branes_are_enough`: Nine branes are enough for every number of families from one to seven, also with a right-handed neutrino in each family, and one family can then have fewer matter fields than three families on seven branes ([note](../formalisations/sm-anchor.md))
- `SMAnchor.closing_needs_threefold_charge`: Of four pieces that close up exactly with an arrow between two of them, one has a charge that is three times a coprime one, and the other three have coprime charges ([note](../formalisations/sm-anchor.md))
- `SMAnchor.families_are_the_threefold_charge`: If four stacks that close up exactly carry a number of families of the Standard Model other than zero, this number is the greatest common divisor of one of their charges, and the other three charges are coprime ([note](../formalisations/sm-anchor.md))
- `SMAnchor.coprime_charges_prime_to_six`: If each of the four stacks of the Standard Model has a coprime charge, the stacks can carry just those numbers of families, other than zero, that are prime to six ([note](../formalisations/sm-anchor.md))
- `SMAnchor.twist_blind_rules_set_no_limit`: If two sets of pieces each close up exactly, a demand that does not notice the twist sets no limit to the arrows between a piece of one set and a piece of the other, as long as neither has the charge zero or a charge along the direction of the twist ([note](../formalisations/sm-anchor.md))
- `SMAnchor.twist_blind_rules_allow_all_or_none`: On the eight pieces used for `any_number_of_families_on_eight_pieces`, a demand that does not notice when one closed half is twisted against the other holds for every number of families, or for none ([note](../formalisations/sm-anchor.md))
- `SMAnchor.equal_numbers_of_charge`: If a square table of masses has a determinant other than zero and every mass in it keeps a charge, then for every value of the charge there are as many particles in the rows with this value as there are in the columns with the opposite one ([note](../formalisations/sm-anchor.md))
- `SMAnchor.families_leave_light_doublets`: On stacks that balance and have no images, with the strong and the weak force on one stack each, families of the Standard Model always leave further doublets of the weak force, beside their lepton doublets, without a mass, if every mass keeps the charge under the weak stack, as those without a Higgs field do ([note](../formalisations/sm-anchor.md))
- `SMAnchor.odd_families_leave_a_massless_quark`: With images in a mirror, a weak stack that has an image of its own and no colour sextets, an odd number of families always leaves a quark without a mass, a known or a further one, as long as every mass keeps the charge under the strong stack ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_families_with_every_mass`: Three families of the Standard Model can stand alone on stacks that close up exactly with their images, with a mass for every quark and for the electron and its heavier copies from a single Higgs field, if three pieces are empty ([note](../formalisations/sm-anchor.md))
- `SMAnchor.two_families_with_every_mass`: Two families can stand alone in the same way, with a mass for every quark and for the electron and its heavier copy from a single Higgs field, if just one piece is empty ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_families_every_piece_filled`: Three families of the Standard Model also fit on stacks that close up exactly with their images and balance with no piece empty, if a second stack is its own image and all further stacks come in pairs of opposite charge ([note](../formalisations/sm-anchor.md))
- `SMAnchor.four_pieces_with_images`: Take four pieces that close up exactly by themselves, add their images in any mirror, and let the strong and the weak force live on two of the four. If no arrows run between the strong stack and its image, the number of families is a multiple of six if the weak stack has an image of its own, and zero, three or six if it is its own image ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_stacks_carry_families`: If the strong stack, a weak stack that is its own image and a single brane, with their images in a mirror, bring equally many quark doublets and up antiquarks, at least one of each, and hypercharge has no anomaly, then the charge of the single brane is that of the strong stack less that of the weak one, the stacks balance with a mirror plane of the right charge, and all five kinds of particle of a family of the Standard Model occur equally often, once those of the opposite kind are taken off ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_stacks_and_one_empty_place`: Let the strong stack, a weak stack that is its own image and a single brane, with their images in a mirror, carry a number of families of the Standard Model other than zero, with no anomaly for hypercharge. If these three and one more piece close up exactly by themselves, there are exactly three families, and this does occur ([note](../formalisations/sm-anchor.md))
- `SMAnchor.six_places_allow_one_and_two`: If a strong stack, a weak stack that is its own image and a single brane close up exactly by themselves with three further places instead of one, they can carry one family or two ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_stacks_with_more_places`: With enough further places, the strong stack, a weak stack that is its own image and a single brane close up exactly by themselves for every number of families ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hypercharge_alone_iff`: Take the abelian charges of the strong stack, the weak stack and a single brane, leaving out stacks that are their own image. Hypercharge is, up to multiples, the only combination of them without an anomaly exactly when it has no anomaly itself, the strong stack differs from its image and the weak stack is its own image ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fewest_branes_three_copies`: Let pieces close up exactly on four places. Let a strong stack and further branes lie on them, no two with opposite charges on the same place, and add the images of all branes in a mirror, such that light is left over, there are quarks, and every quark can be heavy, by masses that keep the number of quarks less antiquarks. Then there are at least four further branes, images included. If there are just four, exactly three arrows run between the strong stack and each of them, so every kind of quark comes in three copies ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_light_iff_weak_stack`: Let a strong stack and further branes lie on four places that close up exactly, no two with opposite charges on the same place, and add the images of all branes in a mirror, such that light is left over, there are quarks, and every quark can be heavy, by masses that keep the number of quarks less antiquarks. If there are just four further branes, images included, there is one kind of light to begin with exactly when there is a weak stack, one that is its own image ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fewest_branes_three_families`: Let pieces close up exactly on four places. Let a strong stack of at least three branes and further branes lie on them, no two with opposite charges on the same place, and add the images of all branes in a mirror, such that light is left over, there are quarks, and every quark can be heavy, by masses that keep the number of quarks less antiquarks. Then there are at least ten branes, images included. If there are ten, one kind of light to begin with and an even number of doublets for every weak stack, they are the stacks of the Standard Model with three families ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fewest_branes_occur`: Let a strong stack and further branes lie on four places that close up exactly, no two with opposite charges on the same place, and add the images of all branes in a mirror, such that light is left over, there are quarks, and every quark can be heavy, by masses that keep the number of quarks less antiquarks. The smallest such sets are of three sorts, and all of them exist: with one kind of light to begin with and an even number of doublets, with one kind of light and an odd number of doublets, and without a weak stack ([note](../formalisations/sm-anchor.md))
- `SMAnchor.copies_with_more_places`: If more than four pieces may close up exactly, there are sets of a strong stack and four further branes, images in a mirror included, with light left over and with quarks that can all be heavy, by masses that keep the number of quarks less antiquarks, for every number of copies other than zero ([note](../formalisations/sm-anchor.md))
- `SMAnchor.mirror_on_four_places`: If four pieces close up exactly, arrows run between some of them, and a mirror carries their places into one another, then exactly three arrows run between any two neighbours on the way round. The mirror keeps the charge of one place, turns that of the opposite place round, and exchanges the other two ([note](../formalisations/sm-anchor.md))
- `SMAnchor.ten_branes_fill_all_places`: Let pieces close up exactly, and let a mirror carry their places into one another. Let a strong stack of at least three branes, further branes and the images of all of them fill every place, such that light is left over, there are quarks, and every quark can be heavy, by masses that keep the number of quarks less antiquarks. Then there are at least ten branes, images included. Ten can do this in two ways only: on four places as the stacks of the Standard Model with three families, or on six places with two copies of every kind of quark ([note](../formalisations/sm-anchor.md))
- `SMAnchor.filled_places_occur`: Ten branes, images included, can fill all places of pieces that close up exactly, as the stacks of the Standard Model with three families on four places, and with two copies of every kind of quark on six. With one brane more, and its image, one family of the Standard Model fits as well, beside further matter without colour ([note](../formalisations/sm-anchor.md))
- `SMAnchor.four_breaks_one_equation`: If a curve `y² = x³ - 3 A x + 2 B`, with polynomials `A` and `B` in one variable, breaks at just four values of the variable, only by pinching and never at infinity, and if the strengths of the breaks are squares, it is always the same curve, up to a change of the variable and of the scale ([note](../formalisations/sm-anchor.md))
- `SMAnchor.four_breaks_iff`: Four different values of the variable are the only breaks of a curve `y² = x³ - 3 A x + 2 B`, with polynomials `A` and `B`, all of them pinches and none at infinity, with squares for strengths, exactly when one strength is nine, the others are one, and the four values lie like the corners of a regular tetrahedron ([note](../formalisations/sm-anchor.md))
- `SMAnchor.real_equation_with_four_breaks`: If a curve `y² = x³ - 3 A x + 2 B`, with real polynomials `A` and `B` in one variable, breaks at just four values of the variable, only by pinching and never at infinity, and with squares for strengths, then complex conjugation keeps the break of strength nine and one more, and exchanges the other two ([note](../formalisations/sm-anchor.md))
- `SMAnchor.six_breaks_can_be_moved`: With six breaks of the strengths four, four, one, one, one and one, at least two numbers of the curve can be chosen freely ([note](../formalisations/sm-anchor.md))
- `SMAnchor.ten_branes_on_an_equation`: Let ten branes, images included, fill all places as in `ten_branes_fill_all_places`, and let the places be the breaks of an equation in which a piece whose charge is `g` times a simple one has the strength `g²`. Then either the branes are the stacks of the Standard Model with three families, and the four breaks lie like the corners of a regular tetrahedron, or every kind of quark comes in two copies, and the six breaks have the strengths four, four, one, one, one and one ([note](../formalisations/sm-anchor.md))
- `SMAnchor.nothing_to_adjust_iff`: Let a curve `y² = x³ - 3 A x + 2 B`, with polynomials `A` and `B` in one variable, break only by pinching and never at infinity, and let the strengths be squares that add up to twelve. If there are just four breaks, nothing is left to adjust; otherwise the breaks can be moved against one another while the strengths stay the same ([note](../formalisations/sm-anchor.md))
- `SMAnchor.nothing_to_adjust_gives_threes`: Let pieces that close up exactly be all the breaks of one equation, one piece for each break, and let the strengths add up to twelve. If nothing in the equation is left to adjust, the number of arrows between any two of the pieces is a multiple of three ([note](../formalisations/sm-anchor.md))
- `SMAnchor.nothing_to_adjust_iff_three_families`: Let pieces that close up exactly be all the breaks of one equation, one piece for each break, with strengths that add up to twelve and nothing left to adjust. If the three stacks of the Standard Model with a mirror lie on three of the pieces and carry at least one family, they carry exactly three, and this does occur ([note](../formalisations/sm-anchor.md))
- `SMAnchor.nothing_to_adjust_and_fewest_branes`: Let branes and their images fill all places as in `ten_branes_fill_all_places`, and let the places be all the breaks of one equation, one place for each break, with strengths that add up to twelve and nothing left to adjust. Then every kind of quark comes in a multiple of three copies, there are at least ten branes, images included, and ten branes are the stacks of the Standard Model with three families ([note](../formalisations/sm-anchor.md))
- `SMAnchor.two_turns_allow_four_families`: An equation with two full turns, whose strengths add up to twenty-four, can also have nothing left to adjust, and there is one on whose breaks the stacks of the Standard Model with a mirror carry four families ([note](../formalisations/sm-anchor.md))
- `SMAnchor.shared_breaks_allow_one_and_two`: If several pieces may lie on one break, an equation with one full turn and nothing left to adjust has room for one family of the Standard Model, and for two ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_turn_with_mirror_at_most_three`: Let a strong stack, a weak stack that is its own image and a single brane lie on three different places of a round trip that closes up exactly in one full turn, and let the mirror carry this round trip into itself, run backwards. If the single brane does not lie on the place of the strong stack's image, the stacks carry at most three families of the Standard Model ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_turn_with_mirror_occurs`: On a round trip with one full turn that a mirror carries into itself, as in `StacksOnTrip`, there can be one family, two families or three, and three in each of the three ways that `one_turn_with_mirror_at_most_three` names ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_turn_mirror_and_mixing_iff`: Let the three stacks lie on a round trip with one full turn as in `StacksOnTrip`, and let there be a mixing table for their families that cannot be made real, so that matter and antimatter can differ. Then there are exactly three families, and this occurs ([note](../formalisations/sm-anchor.md))
- `SMAnchor.five_families_without_a_demand`: Five families fit if two full turns are allowed, if the mirror need not carry the round trip into itself, or if the single brane may lie on the place of the strong stack's image ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_families_with_simple_charges`: Let the three stacks of `StacksOnTrip` have simple charges, pairs of coprime numbers, and let the trip make one full turn. If they carry three families, the image of the brane with the hypercharge `3` has the opposite charge of the strong stack ([note](../formalisations/sm-anchor.md))
- `SMAnchor.simple_charges_odd_families`: Let a strong stack, a weak stack that is its own image and a single brane carry families of the Standard Model, at least one, and let all three have simple charges, pairs of coprime numbers. Then the number of families is odd, and every odd number occurs. If besides no arrows run between the strong stack and its image, there is exactly one family ([note](../formalisations/sm-anchor.md))
- `SMAnchor.two_turns_with_mirror_occurs`: On a round trip with two full turns that a mirror carries into itself, as in `StacksOnTrip`, and with the strong stack apart from its image, there can be one family, two, three, four, six or twelve ([note](../formalisations/sm-anchor.md))
- `SMAnchor.families_apart_from_image_iff`: Let a strong stack, a weak stack that is its own image and a single brane lie on three different places of a round trip that closes up exactly and that a mirror carries into itself, run backwards. Let the single brane not lie on the place of the strong stack's image, and let the strong stack lie apart from its image. If the trip makes one full turn, there can be one or two families of the Standard Model. If it makes at most two full turns, there can be one, two, three, four, six or twelve. If there is at least one family, other numbers of families are not possible ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fewest_places_apart_from_image`: Let the stacks of `StacksOnTrip` carry at least one family, and let the strong stack lie apart from its image. If the trip makes only one full turn, it has at least six places, and with exactly six there are two families. If it makes two full turns, it has at least eight places. With exactly eight there are three families, and either the strong or the weak stack has three times a simple charge ([note](../formalisations/sm-anchor.md))
- `SMAnchor.families_limited_by_turns`: If the stacks of `StacksOnTrip` lie on a trip with at most `t` full turns and the strong stack lies apart from its image, the square of the number of families is at most `72 t²`. So there are at most `8.5` families for every full turn ([note](../formalisations/sm-anchor.md))
- `SMAnchor.strong_stacks_carry_families`: Let strong stacks, a weak stack that is its own image and a single brane lie on a round trip as in `StrongStacksOnTrip`. Then all strong stacks have the same charge and their images the opposite one. Either every strong stack carries exactly one family of quarks, or every one carries exactly two and the number of strong stacks is even. For every family of quarks the single brane brings one family of leptons ([note](../formalisations/sm-anchor.md))
- `SMAnchor.strong_stacks_limited_by_turns`: Let all stacks have simple charges, let the strong stacks carry families and lie apart from their images, whose places hold no other stack, and let one single brane on a place of its own bring all leptons, as in `StrongStacksOnTrip`. A round trip with one full turn then has room for at most three strong stacks, and each of them carries exactly one family. A trip with at most two full turns has room for at most eight strong stacks, and one with at most `t` full turns for at most `6 t - 2` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_strong_stacks_on_one_turn`: On a round trip with one full turn that a mirror carries into itself, and with simple charges only, there can be one strong stack, two or three, with one family each ([note](../formalisations/sm-anchor.md))
- `SMAnchor.families_on_several_strong_stacks_iff`: Let strong stacks, a weak stack that is its own image and a single brane lie on different places of a round trip that closes up exactly and that a mirror carries into itself, run backwards. Let all of them have simple charges, and let no image of a strong stack lie on a place of these stacks. Let every strong stack carry at least one family of quarks and have no arrows to its own image, and let the single brane bring all leptons, so that hypercharge has no anomaly. If the trip makes one full turn, there can be one, two or three families in all, and no other number. If it makes at most two full turns, there can be any number of families from one to eight, twelve or sixteen, and no other number ([note](../formalisations/sm-anchor.md))
- `SMAnchor.four_families_with_leptons_as_a_fourth_colour`: If each strong stack gets a fourth brane, so that leptons are a fourth colour, four families fit on a round trip with one full turn that a mirror carries into itself ([note](../formalisations/sm-anchor.md))
- `SMAnchor.quark_masses_keep_the_strong_stack`: A mass term made of a quark doublet on one strong stack, an antiquark on another one and Higgs fields never keeps the charges of all stacks ([note](../formalisations/sm-anchor.md))
- `SMAnchor.stacks_without_mirror_carry_families`: Let stacks without a mirror carry the quarks of whole families as in `StacksWithoutMirror`, and let the strong stacks have simple charges. Then the weak stack has two branes, and all strong stacks have the same charge. Hypercharge has no anomaly if and only if there are as many positrons as quark doublets, and there are always as many lepton doublets as positrons ([note](../formalisations/sm-anchor.md))
- `SMAnchor.stacks_filling_a_point`: Let every place of one point hold a strong stack, the weak stack or one of two single branes, without a mirror and with simple charges only. Let every strong stack carry the quarks of at least one family, let the single branes bring one family of leptons for every family of quarks, so that hypercharge has no anomaly, and let the charges of all branes add up to zero. Then every strong stack carries exactly one family, and the weak stack has two branes. There are three families with three colours, two with three or four, eight with two, or three or eight with one. If the strong stacks lie side by side, there are exactly three families ([note](../formalisations/sm-anchor.md))
- `SMAnchor.further_colour_filling_a_point`: Let the leptons be a further colour, so that every strong stack has one brane more than there are colours, and let there be at least two colours. Then only eight families can fill a point without a mirror, if all charges are simple, and their strong stacks do not lie side by side ([note](../formalisations/sm-anchor.md))
- `SMAnchor.families_and_colours_filling_a_point_iff`: Let every place of one point hold a stack, without a mirror and with simple charges only: strong stacks with `n` branes each, a weak stack and two single branes. Let every strong stack carry the quarks of at least one family, let the single branes bring one family of leptons for every family of quarks, so that hypercharge has no anomaly, and let the charges of all branes add up to zero. Then there can be three families with three colours, two with three or four, eight with two, and three or eight with one, and nothing else. If the strong stacks have to lie side by side, only three families with three colours or with one are left ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eight_families_with_a_further_colour`: Eight families with the leptons as a further colour fill a point without a mirror, for every number of colours ([note](../formalisations/sm-anchor.md))
- `SMAnchor.four_families_at_one_point_without_mirror`: If neither a mirror nor a stack on every place is asked for, four families with three colours fit at one point, with simple charges only ([note](../formalisations/sm-anchor.md))
- `SMAnchor.strong_stacks_filling_a_point_with_mirror`: Let a mirror carry the places of one point into each other, and let every place hold a strong stack, the weak stack, which is its own image, a single brane that brings all leptons, so that hypercharge has no anomaly, or an image of one of these, all with simple charges. If every strong stack carries families and lies apart from its image, whose place holds no other stack, there are exactly two or three families, each with a strong stack of its own. If the strong stacks lie side by side, there are exactly three ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fourth_colour_filling_a_point_with_mirror`: If every strong stack has a fourth brane for the leptons, exactly three or four families fill a point with a mirror, with simple charges only, with every strong stack apart from its image, whose place holds no other stack, and with a single brane that is not its own image. Each family has a strong stack of its own. If the strong stacks lie side by side, there are exactly three ([note](../formalisations/sm-anchor.md))
- `SMAnchor.point_fits_on_one_turn`: Everything at one point with a mirror that keeps the first piece also fits on a round trip that closes up exactly, makes one full turn and is carried into itself by the same mirror ([note](../formalisations/sm-anchor.md))
- `SMAnchor.strong_stacks_at_one_point`: Let a mirror carry the places of one point into each other, and let strong stacks, a weak stack that is its own image and a single brane lie on different places, with simple charges only. If every strong stack carries families and lies apart from its image, whose place holds no other stack, and the single brane brings all leptons, so that hypercharge has no anomaly, there are at most three strong stacks, with exactly one family each ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_strong_stack_at_one_point`: Let one strong stack, a weak stack that is its own image and a single brane lie on three different places of one point with a mirror, with simple charges only, and let the single brane not lie on the place of the strong stack's image. If these stacks carry families, they carry exactly one or exactly three. If they carry three, the image of the brane with the hypercharge `3` has the opposite charge of the strong stack ([note](../formalisations/sm-anchor.md))
- `SMAnchor.families_at_one_point_with_mirror_iff`: Let a mirror carry the places of one point into each other, and let strong stacks, a weak stack that is its own image and a single brane lie on different places, with simple charges only. Let every strong stack carry families and lie apart from its image, whose place holds no other stack, and let the single brane bring all leptons, so that hypercharge has no anomaly. Then there can be one, two or three families in all, and no other number ([note](../formalisations/sm-anchor.md))
- `SMAnchor.families_filling_a_point_with_mirror_iff`: Let a mirror carry the places of one point into each other, and let every place hold a strong stack, the weak stack, which is its own image, a single brane or an image of one of these, with simple charges only. Let every strong stack carry families and lie apart from its image, whose place holds no other stack, and let hypercharge have no anomaly. If the single brane brings all leptons, there can be two or three families, and no other number. If the leptons are a fourth colour and the single brane is not its own image, there can be three or four, and no other number. If the strong stacks have to lie side by side, there are exactly three families in both cases ([note](../formalisations/sm-anchor.md))
- `SMAnchor.families_on_one_strong_stack_at_one_point_iff`: Let a mirror carry the places of one point into each other, and let one strong stack, a weak stack that is its own image and a single brane lie on different places, with simple charges only. If the single brane does not lie on the place of the strong stack's image, the stacks can carry one family of the Standard Model or three, and no other number above zero ([note](../formalisations/sm-anchor.md))
- `SMAnchor.arrows_into_weak_stack_at_one_point`: Let a mirror carry the places of one point into each other and keep the weak stack, let all charges be simple, and let the stacks be able to stay together. If no other place is its own image, exactly three arrows end on the weak stack, each counted as often as a free brane splits into branes at its start. If another place is its own image, there may be two or four instead ([note](../formalisations/sm-anchor.md))
- `SMAnchor.families_staying_together_at_one_point`: Let a mirror carry the places of one point into each other and keep the weak stack and no other place, let all charges be simple, and let the stacks be able to stay together. Then all strong stacks together carry at most three families. If they carry three, no arrows run between the weak stack and a place that holds neither a strong stack nor the image of one. If the lepton doublets come from other places than the quark doublets, one for each of them, there is only one family ([note](../formalisations/sm-anchor.md))
- `SMAnchor.families_staying_together_with_mirror_iff`: Let a mirror carry the places of one point into each other and keep the weak stack and no other place. Let all charges be simple, let every strong stack carry families and lie apart from its image, whose place holds no other stack, let the stacks lie on different places, and let them be able to stay together. If the leptons are a fourth colour, there can be one, two or three families, and no other number. If a single brane brings all leptons, so that hypercharge has no anomaly, there can be one family, and no other number ([note](../formalisations/sm-anchor.md))
- `SMAnchor.families_filling_a_point_and_staying_together_iff`: Let a mirror carry the places of one point into each other, and let every place hold a strong stack, the weak stack, which is its own image, a single brane or an image of one of these. Let all charges be simple, let every strong stack carry families and lie apart from its image, whose place holds no other stack, and let the stacks be able to stay together. If the leptons are a fourth colour and the single brane is not its own image, there are exactly three families. If the single brane brings all leptons, so that hypercharge has no anomaly, there are no such stacks ([note](../formalisations/sm-anchor.md))
- `SMAnchor.four_families_staying_together_with_mirror`: If the single brane is its own image too, four families with the leptons as a fourth colour can stay together at one point with a mirror, with simple charges only ([note](../formalisations/sm-anchor.md))
- `SMAnchor.filled_without_mirror_staying_together_iff`: Let every place of one point hold a strong stack, the weak stack or one of two single branes, without a mirror and with simple charges only. Let every strong stack carry the quarks of at least one family, let the charges of all branes add up to zero, and let the stacks be able to stay together. If the single branes bring one family of leptons for every family of quarks, there are three families, and every strong stack is only one brane, so that there is no strong force. If no arrows run between the single branes, as with the leptons as a further colour, every strong stack is only one brane too, so that there is no room for a further colour ([note](../formalisations/sm-anchor.md))
- `SMAnchor.more_families_staying_together_without_mirror`: Without a mirror, four, five and six families with three colours can stay together at one point, with simple charges only, if places may be empty ([note](../formalisations/sm-anchor.md))
- `SMAnchor.bound_stacks_carry_all_families`: Let the leptons be a fourth colour, let all strong stacks bind into one, and let the branes of the leptons bind with the single brane. Then three stacks with one strong force are left, and they carry as many families as all strong stacks together did before ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_stacks_are_bound_stacks`: Take three stacks and their images in a mirror. If they carry families, if the weak stack has a simple charge and if the strong stack lies apart from its image, then their charges are those of strong stacks with simple charges and with the leptons as a fourth colour, after all strong stacks have bound into one and the branes of the leptons have bound with the single brane ([note](../formalisations/sm-anchor.md))
- `SMAnchor.families_on_bound_stacks_iff`: Let stacks with simple charges and with the leptons as a fourth colour lie at one point with a mirror that keeps the weak stack and no other place, let every strong stack lie apart from its image, whose place holds no other stack, and let the stacks be able to stay together. If they bind to three stacks with one strong force, these carry one, two or three families, and no other number. If every place at the point held a stack or the image of one, they carry exactly three ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_places_at_least`: Stacks that can stay together at one point, in the sense of `StayTogether`, need at least three places ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_places_with_mirror`: Let a point have three places, let a mirror carry them into each other and keep the charge of one of them, let all charges be simple, and let the stacks be able to stay together. Then three arrows run from one of the two other places to the kept one and three from there to the last one, and from the last one back to the first there are three or six ([note](../formalisations/sm-anchor.md))
- `SMAnchor.branes_on_three_places_iff`: Let a point have three places and a mirror that keeps the charge of one of them, let the stacks be able to stay together, and let the strings on the stack balance, so that its force has no anomaly. If three strings run from the image of the stack to the stack, all three are antisymmetric and the stack has four branes more than the kept place, or all three are symmetric and it has four less. All these numbers occur ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fewest_branes_with_lasting_matter_iff`: Let a point have three places and a mirror that keeps the charge of one of them, let the stacks be able to stay together, and let the strings on the stack balance, so that its force has no anomaly. Then at most eleven branes, for which the charges alone keep some matter massless, are possible in exactly one way: five branes on the stack, five on its image and one on the kept place, with three antisymmetric strings between the stack and its image. They carry three families of `SU(5)` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_families_on_three_places`: Let a point have three places and a mirror that keeps the charge of one of them, let the stacks be able to stay together, let the strings on the stack balance, let the charges alone keep some matter massless, and let there be as few branes as possible. Split the stack into two parts so that as few force carriers as possible are left. Then the forces on the stack are those of the Standard Model, `S(U(3) × U(2))`, and the matter is exactly three of its families ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_places_alike`: Let three places at one point look alike, so that as many arrows run from the first to the second as from the second to the third and from the third to the first. If stacks can stay together there, these are three arrows each ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fewest_branes_without_mirror_iff`: Let three places at one point look alike, let stacks be able to stay together there, and let as many strings end as start on every stack. Then at most nine branes, for which the charges alone keep some matter massless, are possible in exactly one way: three branes on each place. The forces are three copies of `SU(3)` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_families_without_mirror`: Take three places with three branes each, and three arrows from each place to the next. Under the forces of the Standard Model inside the three copies of `SU(3)` the strings are exactly three families and further fields whose charges come in opposite pairs ([note](../formalisations/sm-anchor.md))
- `SMAnchor.heaviest_mass_is_the_sum`: Let three families get their masses from three Higgs fields. Number the families and the Higgs fields by `0, 1, 2`, so that a coupling has three numbers, two for the families and one for the Higgs field. Let a coupling be zero if two of its numbers are equal, let all couplings with an even order of `0, 1, 2` be the same, and let those with an odd order be the same up to a sign and a phase `q`. Then the heaviest mass is the sum of the two others. If the couplings are antisymmetric, one of the three particles has no mass and the two others are equally heavy ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fewest_branes_on_three_places_iff`: Let a point have three places and a mirror that keeps the charge of one of them, let the stacks be able to stay together, let every place hold a brane, and let the strings on the stack balance, so that its force has no anomaly. If all strings between the stack and its image are antisymmetric, at least eleven branes are needed, and with eleven the stack has five and carries three families of `SU(5)`. If all of them are symmetric and the kept place has an even number of branes, at least ten are needed, and with ten the stack has two and the kept place six ([note](../formalisations/sm-anchor.md))
- `SMAnchor.equal_numbers_on_three_places_iff`: Take two sets on a point with three places and a mirror, one with three antisymmetric strings between the stack and its image and one with three symmetric strings. They have equal numbers of force carriers exactly if the stack of the second has three branes less than that of the first, and equal numbers of matter fields exactly in the same case ([note](../formalisations/sm-anchor.md))

#### `SMAnchorGrids`: The Standard Model's gauge group: braids, hidden directions, grids and strengths

- `SMAnchor.trivial_table_iff`: A braid of three strands leaves every charge unchanged exactly when it is an even number of full twists ([note](../formalisations/sm-anchor.md))
- `SMAnchor.same_braid_iff`: A braid of three strands is fixed by what it does to the charges and by its number of crossings, a reversed crossing counted as minus one ([note](../formalisations/sm-anchor.md))
- `SMAnchor.piece_is_one_braid`: To every charge belongs exactly one braid of three strands that acts as the piece does and has as many crossings, counted with sign, as the piece has strength ([note](../formalisations/sm-anchor.md))
- `SMAnchor.closing_is_full_twists`: A round trip closes up exactly just when its three strands make an even number of full twists ([note](../formalisations/sm-anchor.md))
- `SMAnchor.closing_loops_wind_evenly`: If the pieces close up exactly, joining the ends of the three strands gives three loops, and every two of them are wound round each other equally often ([note](../formalisations/sm-anchor.md))
- `SMAnchor.odd_families_give_three_loops`: Four stacks that carry an odd number of families, taken in the order of `CarriesFamilies`, always give three loops, while an even number need not ([note](../formalisations/sm-anchor.md))
- `SMAnchor.loops_of_few_families`: On four stacks with the charges `(1, 0)`, `(0, u)`, `(-1, -u)` and `(-2, -u)`, which carry `u` families, every `u` gives three loops, but of one, two and three families only three winds them evenly ([note](../formalisations/sm-anchor.md))
- `SMAnchor.cubic_total`: The cubic anomaly of the matter ([note](../formalisations/sm-anchor.md))
- `SMAnchor.families_complete`: No cubic anomaly means complete families ([note](../formalisations/sm-anchor.md))
- `SMAnchor.netFamilies_pairs`: With pairs and opposite singles only, the pairs count the families ([note](../formalisations/sm-anchor.md))
- `SMAnchor.mirrorPairs_iff`: For matter with a net number of families, light and heavy charged matter beside a strong force with `p ≥ 3` colours need `p = 3` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.light_with_heavy_matter_iff`: For matter with a net number of families, light with heavy charged matter beside `p ≥ 3` colours exists only for `p = 3` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lightAlone_iff`: One Higgs field leaves only light beside the strong force exactly when two other places are left ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_plus_two_iff`: For matter with a net number of families, light with heavy charged matter and one Higgs field that leaves only light need the split `3 + 2` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.two_colours_too`: Light with heavy charged matter alone does not exclude two colours ([note](../formalisations/sm-anchor.md))
- `SMAnchor.once_each_gives_three`: If each kind of matter may occur at most once and the cubic anomaly cancels, the first world with more than one family has eleven places and exactly three families ([note](../formalisations/sm-anchor.md))
- `SMAnchor.once_each_eleven`: Georgi's world with three families ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hidden_three_two_iff`: For `3 + 2` the printed conditions are three relations between whole numbers ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hidden_directions_iff`: With two hidden directions, alike families on five places in two blocks need the split `3 + 2` and come in threes ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hidden_two_unlike`: Unlike families need not come in threes ([note](../formalisations/sm-anchor.md))
- `SMAnchor.twisted_dim_dvd`: A division algebra acts only on spaces of the right size ([note](../formalisations/sm-anchor.md))
- `SMAnchor.twisted_copies_dvd`: Under twisted colour a quark field with components in the number field comes in multiples of three copies ([note](../formalisations/sm-anchor.md))
- `SMAnchor.twisted_descent_iff`: The mechanism and the objection in one formula ([note](../formalisations/sm-anchor.md))
- `SMAnchor.twisted_weights_fixed`: What can be measured needs only one family ([note](../formalisations/sm-anchor.md))
- `SMAnchor.no_chirality_over_two_fields`: Left and right can differ only if spacetime and the charges share a number field ([note](../formalisations/sm-anchor.md))
- `SMAnchor.light_ray_of_odd_copies`: Without whole-number light rays left-handed copies come in twos ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_copy_iff_light_ray`: One left-handed copy exists exactly when there is a whole-number light ray ([note](../formalisations/sm-anchor.md))
- `SMAnchor.light_cone_pair`: Two light cones over the same number field ([note](../formalisations/sm-anchor.md))
- `SMAnchor.wedgePair_conj`: The coupling of two tens and a five changes by the determinant ([note](../formalisations/sm-anchor.md))
- `SMAnchor.wedgePair_decomposable`: The coupling of two tens and a five is not zero ([note](../formalisations/sm-anchor.md))
- `SMAnchor.coupling_two_tens_five`: Two antisymmetric tensors and a vector have an invariant coupling only in five variables ([note](../formalisations/sm-anchor.md))
- `SMAnchor.coupling_two_tens_iff`: A coupling of two antisymmetric tensors and a vector exists exactly in five variables ([note](../formalisations/sm-anchor.md))
- `SMAnchor.coupling_three_vectors_three`: Three vectors have an invariant coupling only in three variables ([note](../formalisations/sm-anchor.md))
- `SMAnchor.coupling_three_vectors_iff`: A coupling of three vectors exists exactly in three variables ([note](../formalisations/sm-anchor.md))
- `SMAnchor.antisymm_reach_iff`: Matrices carry any nonzero antisymmetric matrix to any antisymmetric one exactly in at most three variables ([note](../formalisations/sm-anchor.md))
- `SMAnchor.tensor_reach_iff`: Matrices on both sides carry any nonzero matrix to any matrix only when there is one row or one column ([note](../formalisations/sm-anchor.md))
- `SMAnchor.half_spinor_one_family`: One half-spinor carries at most one net family ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eisenstein_even_not_unimodular`: The lock's ring has no even unimodular Hermitian form ([note](../formalisations/sm-anchor.md))
- `SMAnchor.quat_two_three_anisotropic`: `x² − 2y² − 3z² + 6w²` vanishes in integers only at zero ([note](../formalisations/sm-anchor.md))
- `SMAnchor.sm_complete_families`: The gauge anomalies force complete families, and only that ([note](../formalisations/sm-anchor.md))
- `SMAnchor.short_charges`: The charges of `SU(5)` shorter than a root ([note](../formalisations/sm-anchor.md))
- `SMAnchor.balanced_three`: With three variables nothing balances ([note](../formalisations/sm-anchor.md))
- `SMAnchor.balanced_four`: With four variables nothing balances ([note](../formalisations/sm-anchor.md))
- `SMAnchor.short_charges_balanced`: The cubic anomaly of the short charges vanishes only for whole families ([note](../formalisations/sm-anchor.md))
- `SMAnchor.short_charges_two_halves`: Two balanced halves ([note](../formalisations/sm-anchor.md))
- `SMAnchor.force_grid_cell`: The cell of the force grid is the shadow of a cube, and the mirror shape of the forces ([note](../formalisations/sm-anchor.md))
- `SMAnchor.force_grid_cell_corners`: The corners of the cell are the shadows of the cube's corners ([note](../formalisations/sm-anchor.md))
- `SMAnchor.forces_left_at_corner`: The farther out a corner, the fewer forces are left there ([note](../formalisations/sm-anchor.md))
- `SMAnchor.farthest_from_force_grid`: The points farthest from the force grid ([note](../formalisations/sm-anchor.md))
- `SMAnchor.chessboard_sums_vanish`: Black minus white is zero for every power below the number of places ([note](../formalisations/sm-anchor.md))
- `SMAnchor.chessboard_balances_iff`: The chessboard works for an odd number of places from five on ([note](../formalisations/sm-anchor.md))
- `SMAnchor.chessboard_corners_one_family`: For five places the even corners carry one family, and the odd corners its antiparticles ([note](../formalisations/sm-anchor.md))
- `SMAnchor.twelve_directions_overlap`: Two of the twelve directions are the same, at right angles, or have an overlap whose square is one third ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_way_heavy_direction`: A family that is far heavier than the other two points near one of twelve directions ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_way_every_direction`: Each of the twelve directions occurs ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_way_mixing`: Two such tables are almost perfectly paired or badly mismatched ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_way_mixing_gap`: With masses like those of the quarks, the mismatch is below one in a million or above six in ten ([note](../formalisations/sm-anchor.md))
- `SMAnchor.noShuffle_diagonal`: Over `ℤ[ω]` the form is diagonal, and `s₁, s₂, t₁, t₂` are diagonal in the new basis ([note](../formalisations/sm-anchor.md))
- `SMAnchor.noShuffle_mem`: `s₁, s₂, t₁, t₂` and every shear along `e₁` lie in `Γ` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.shear_mem_of_signs`: A subgroup normalised by `Γ` that contains a sign change and an element of order three contains every shear along `e₁` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.shear_ker_of_signs`: A homomorphism from `Γ` that kills a sign change and an element of order three kills every shear along `e₁` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.mem_signFlip`: The sign change `δ` lies in `Γ` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.mem_or_flip_of_shears`: Shears along `e₁` generate `Γ` up to one sign change ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hom_eq_of_shears`: A homomorphism from `Γ` that kills every shear along `e₁` takes at most two values ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hom_image_two`: The image of a homomorphism from `Γ` that kills a sign change and an element of order three has at most two elements ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hom_image_two_of_facts`: A homomorphism from `Γ` to a group with two facts about elements of order two and three takes at most two values ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hom_perm_three_image_two`: No homomorphism from `Γ` to the permutations of three things cycles them ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hom_perm_three_sq`: Every element of `Γ` acts on three things as the identity or as a swap ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hom_comm_image_two`: A homomorphism from `Γ` to a commutative group takes at most two values ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hom_comm_sq`: Every value of a homomorphism from `Γ` to a commutative group has square one ([note](../formalisations/sm-anchor.md))
- `SMAnchor.higgs_home`: Two mirrors on six variables keep the Standard Model's forces and one Higgs doublet ([note](../formalisations/sm-anchor.md))
- `SMAnchor.higgs_home_charges`: The kept scalars have the charges of the Higgs field ([note](../formalisations/sm-anchor.md))
- `SMAnchor.higgs_home_conditions`: The home meets the conditions of the uniqueness statement ([note](../formalisations/sm-anchor.md))
- `SMAnchor.higgs_hexagon`: One mirror on three variables keeps a weak force and a doublet ([note](../formalisations/sm-anchor.md))
- `SMAnchor.higgs_home_unique`: The home is forced: one further variable, joined to the weak block ([note](../formalisations/sm-anchor.md))
- `SMAnchor.higgs_home_six`: Three colours and a weak pair need exactly six variables ([note](../formalisations/sm-anchor.md))
- `SMAnchor.mirrors_keep_iff`: What two mirrors keep ([note](../formalisations/sm-anchor.md))
- `SMAnchor.mirrors_flip_iff`: What two mirrors flip ([note](../formalisations/sm-anchor.md))
- `SMAnchor.higgs_home_fields`: The fields of the home ([note](../formalisations/sm-anchor.md))
- `SMAnchor.tilt_alone_keeps_directions`: A tilt alone keeps a full set of directions ([note](../formalisations/sm-anchor.md))
- `SMAnchor.tilt_into_mirror`: A tilt can be moved into a mirror ([note](../formalisations/sm-anchor.md))
- `SMAnchor.tilt_keeps_iff`: Under a tilt a diagonal direction survives exactly when it agrees on the fifth and sixth variables ([note](../formalisations/sm-anchor.md))
- `SMAnchor.tilt_keeps_charge`: Of isospin and hypercharge, only the electric charge survives the tilt ([note](../formalisations/sm-anchor.md))
- `SMAnchor.tilt_keeps_fields`: What the mirrors and a tilt keep, in full ([note](../formalisations/sm-anchor.md))
- `SMAnchor.tilt_ends`: The two ends of the tilt ([note](../formalisations/sm-anchor.md))
- `SMAnchor.higgs_home_full_tilt`: At full tilt the forces are those of four variables ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hill_base_height`: Base times height ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hill_dome`: The dome ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hill_top`: The top bounds the cell ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hill_top_iff`: The top is the step at right angles ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hill_height_only`: Only the height counts ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hill_mirror`: The two sides of the hill are mirror images ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hill_cos`: The cell as the step leans ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hill_free_lean`: A lean of up to 30 degrees brings no shorter vector ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hill_first_touch`: Where the free lean ends ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hill_summit`: The summit bound ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hill_summit_cube`: The summit is reached by steps at right angles ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hill_standard_model`: The hill over a hexagon and one more step ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hill_standard_model_cell`: The cell over a hexagon and one more step ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hill_fourth_step`: A fourth step over the hexagon and one more step ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hill_fourth_step_top`: The top of the hill over four steps ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hill_fourth_step_floor`: The lowest value on the prism is at its twelve corners ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hill_fourth_step_free`: The free region is a prism over a hexagon ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hill_fourth_step_landing`: The lowest cell with no shorter vector ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hill_fourth_step_hypercharge`: At a corner the part left standing is the hypercharge direction ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hill_fourth_step_six`: Six copies of the standing part close ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_ruler_mirrors`: A family of rulers that treat three coordinates alike and two alike ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_ruler_forced`: Treating three coordinates alike and two alike leaves one number free ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_ruler_overlaps`: The overlaps of a combination with the steps ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_ruler_gap_free`: Only one of the rulers has no gaps ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_frame`: With the gap-free ruler the grid is that of whole-number spacetime points ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_frame_ruler`: In the frame the gap-free ruler is that of spacetime ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_basic_mirrors`: The four steps as lists of spacetime, and four corners ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_mirror`: Which mirrors keep the whole-number points ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_corners`: The four corners ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_corner_mirrors`: At the corner `(1, 1, 1, 3)` the mirrors are a hexagon's and one more ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_corner_six`: A lock of six at the corner ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_cell`: A cell around the corner `(1, 1, 1, 3)` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_cell_symmetry`: The mirrors through the corner take each kind of list to itself ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_cell_family`: The cell carries the charges of one family ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_cell_balanced`: Balance fixes the family up to a whole multiple ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_cell_two_orientations`: Two orientations ([note](../formalisations/sm-anchor.md))
- `SMAnchor.split_ruler_symm`: The overlap is the same in either order ([note](../formalisations/sm-anchor.md))
- `SMAnchor.split_ruler_inside`: Inside the blocks every ruler of the family is the plain one ([note](../formalisations/sm-anchor.md))
- `SMAnchor.split_ruler_five`: For the split `3 + 2` the ruler is the one of the last section ([note](../formalisations/sm-anchor.md))
- `SMAnchor.split_gap_free_iff`: No gaps exactly when `m + n + f m n` is `1` or `−1` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.split_gap_free_arith`: With both blocks of at least two places, `m + n + f m n = ±1` only for `2 + 3` and `f = −1` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.split_gap_free_two_three`: Among the splits into two blocks of at least two places, only `2 + 3` has a ruler with no gaps ([note](../formalisations/sm-anchor.md))
- `SMAnchor.split_gap_free_one`: A block of one place always has a ruler with no gaps ([note](../formalisations/sm-anchor.md))
- `SMAnchor.split_gap_free_five`: For the split `3 + 2` the two senses of no gaps agree ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_mirror_keeps`: A mirror in a list of value `2` keeps the ruler and the lengths ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_corner_spacing`: For the corner `(1, 1, 1, 3)` the grid has spacing `4/3` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_corner_shortest`: The shortest lists at the corner are the faces and the lists of value `0` of the cell ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_corner_widest`: For the corner every nonzero list has squared length at least `4/3` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_spacing_bound`: No whole-number direction of time spreads the grid wider than the corner ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_spacing_unique`: Only the corner spreads the grid that wide ([note](../formalisations/sm-anchor.md))
- `SMAnchor.known_particles_no_meeting`: With the known particles alone the three strengths do not meet ([note](../formalisations/sm-anchor.md))
- `SMAnchor.strength_gap_measured`: The measured gaps satisfy the hypothesis ([note](../formalisations/sm-anchor.md))
- `SMAnchor.extra_slopes_no_meeting`: Which further particles could help ([note](../formalisations/sm-anchor.md))
- `SMAnchor.extra_field_no_meeting`: Higgs-like fields with the further charges of `SU(5)` cannot make the strengths meet ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_tick_nearest`: A unit step of time is nearest the corner at the two tips ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_tick_mirrors`: Without mass means at right angles to the tick ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_tick_charge`: Electric charge is read off the first three entries ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_family_lists`: The fifteen lists are those of the cell ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_tick_masses`: Every mass term carries exactly one tick ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_tick_pairs`: No other pair of the family adds up to a tick ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_five`: Five lists that add up to nothing carry the family ([note](../formalisations/sm-anchor.md))
- `SMAnchor.split_ruler_one_first`: With a first block of one place the ruler with `f = −1` is a sum of squares ([note](../formalisations/sm-anchor.md))
- `SMAnchor.split_ruler_one_last`: The same with a second block of one place ([note](../formalisations/sm-anchor.md))
- `SMAnchor.split_ruler_one_two`: For the split `1 + 2` every value is even ([note](../formalisations/sm-anchor.md))
- `SMAnchor.split_ruler_two_one`: For the split `2 + 1` every value is even ([note](../formalisations/sm-anchor.md))
- `SMAnchor.split_gap_free_time`: A ruler with no gaps and directions of time and of space: only `1 + 2` and `2 + 3` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.split_gap_free_spacetime`: An odd ruler with no gaps and directions of time and of space: only `2 + 3` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.split_time_lists`: Lists of negative, positive and odd value ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_tick_corner`: At the corner `(0, 0, 0, 1)` there are eighteen mirror lists ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_middle_corner`: At the corner `(1, 1, 0, 2)` there are ten mirror lists ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_corner_triples`: Three mirror lists at right angles to one another: at two corners, not at the third ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_corner_cubic`: The mirrors at the corner `(1, 1, 1, 3)` keep a cubic ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_corner_cubic_odd`: Reversing a list changes the sign of the cubic ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_light_tick`: For the tick every light ray has squared length at least `2` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_light_corner`: For the corner three light rays are shorter ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_light_bound`: No whole-number direction of time spreads the light rays wider than the tick ([note](../formalisations/sm-anchor.md))
- `SMAnchor.spacetime_light_unique`: Only the tick spreads the light rays that wide ([note](../formalisations/sm-anchor.md))
- `SMAnchor.block_ruler_split`: With equal factors `1` it is the ruler of the splits ([note](../formalisations/sm-anchor.md))
- `SMAnchor.block_ruler_symm`: The overlap is the same in either order ([note](../formalisations/sm-anchor.md))
- `SMAnchor.block_gap_free_split`: With equal factors `1` the two senses of no gaps agree ([note](../formalisations/sm-anchor.md))
- `SMAnchor.axion_rule_iff`: The published rule is the rule of a ruler ([note](../formalisations/sm-anchor.md))
- `SMAnchor.axion_ruler_parts`: The ruler splits into a colour part, a weak part and a hypercharge part ([note](../formalisations/sm-anchor.md))
- `SMAnchor.block_gap_free_iff`: When a ruler with three factors has no gaps ([note](../formalisations/sm-anchor.md))
- `SMAnchor.block_gap_free_swap`: Exchanging the two blocks changes nothing ([note](../formalisations/sm-anchor.md))
- `SMAnchor.block_gap_free_one`: A first block of one place leaves the second free ([note](../formalisations/sm-anchor.md))
- `SMAnchor.block_gap_free_two_scales`: No gaps before and after one place is taken away happens only for `3 + 2` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.block_gap_free_charge`: When no gaps stay no gaps ([note](../formalisations/sm-anchor.md))
- `SMAnchor.block_gap_free_any_charge`: No gaps before and after happens only for `3 + 2`, whatever the charges of the Higgs field ([note](../formalisations/sm-anchor.md))
- `SMAnchor.axion_gap_free_above`: Before the weak force breaks there are two rulers with no gaps, up to an overall sign ([note](../formalisations/sm-anchor.md))
- `SMAnchor.axion_gap_free_six`: They are the couplings of sizes `1`, `1` and `6` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.block_ruler_one_place`: With one place in the second block the ruler has two parts ([note](../formalisations/sm-anchor.md))
- `SMAnchor.axion_gap_free_below`: After the weak force breaks the ruler with no gaps is the plain one ([note](../formalisations/sm-anchor.md))
- `SMAnchor.axion_higgs_list`: The list that matches the Higgs field is a whole step of time ([note](../formalisations/sm-anchor.md))
- `SMAnchor.axion_light_number`: The number `E/N` in terms of the ruler ([note](../formalisations/sm-anchor.md))
- `SMAnchor.axion_light_below`: No gaps after the weak force breaks gives `E/N = 2/3` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.axion_light_above`: No gaps before the weak force breaks gives `E/N = 2/3` or `−4/3` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.axion_phase_fields`: A change of phase that leaves the masses alone moves the couplings along one line ([note](../formalisations/sm-anchor.md))
- `SMAnchor.axion_phase_ruler`: The change on the ruler, and the number that stays ([note](../formalisations/sm-anchor.md))
- `SMAnchor.axion_same_below_iff`: What is left after the weak force breaks is exactly what does not change ([note](../formalisations/sm-anchor.md))
- `SMAnchor.axion_gap_free_once`: Among rulers that agree after the weak force breaks at most one has no gaps before ([note](../formalisations/sm-anchor.md))
- `SMAnchor.axion_gap_free_form`: Rulers with and without gaps that agree after the weak force breaks ([note](../formalisations/sm-anchor.md))
- `SMAnchor.axion_time_every_form`: A direction of time in every way of writing it but one ([note](../formalisations/sm-anchor.md))
- `SMAnchor.block_seen_of_gap_free`: No gaps at all gives no gaps among the charges that are seen ([note](../formalisations/sm-anchor.md))
- `SMAnchor.block_seen_first_only`: A ruler that sees only the first block has no gaps among the charges it sees, for all sizes ([note](../formalisations/sm-anchor.md))
- `SMAnchor.axion_seen_above`: Before the weak force breaks, a ruler may also leave the weak force alone ([note](../formalisations/sm-anchor.md))
- `SMAnchor.axion_seen_below`: After the weak force breaks, leaving a force alone adds nothing ([note](../formalisations/sm-anchor.md))
- `SMAnchor.axion_seen_light`: The simplest string after the weak force breaks gives `E/N = 2/3` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.content_stack`: Cancelled anomalies and the lock survive putting two worlds side by side ([note](../formalisations/sm-anchor.md))
- `SMAnchor.content_copies_add`: Copies add ([note](../formalisations/sm-anchor.md))
- `SMAnchor.families_every_number`: Every number of families passes ([note](../formalisations/sm-anchor.md))
- `SMAnchor.weakPair_mulVec`: The invariant of two doublets is multiplied by the determinant ([note](../formalisations/sm-anchor.md))
- `SMAnchor.massTerm_act`: The mass terms allow every table of couplings, for every number of families ([note](../formalisations/sm-anchor.md))
- `SMAnchor.massTerm_any`: Any masses and any mixing ([note](../formalisations/sm-anchor.md))
- `SMAnchor.strengths_every_three`: Any three strengths ([note](../formalisations/sm-anchor.md))
- `SMAnchor.group_leaves_open`: The group and its family leave the number of families, the strengths and the masses open ([note](../formalisations/sm-anchor.md))
- `SMAnchor.demand_side_by_side`: A demand that survives putting worlds side by side never stops at one number of families ([note](../formalisations/sm-anchor.md))
- `SMAnchor.demands_without_a_cap`: Demands without a cap never single out one number above one ([note](../formalisations/sm-anchor.md))
- `SMAnchor.demands_that_count`: What can single out a number ([note](../formalisations/sm-anchor.md))
- `SMAnchor.smallest_light_iff`: Take away from a vector of the grid `E₈` everything that the forces of some of its strings feel. If anything is left, its product with itself is at least `1/30`. This value occurs, and what is left has it if and only if it is a thirtieth of a light that leaves stacks of three, two and five branes and under which the other strings have the hypercharges of quarks and leptons, of one further kind of field and of their mirror images ([note](../formalisations/sm-anchor.md))
- `SMAnchor.each_field_has_its_multiple`: Take a light of the grid `E₈` that leaves stacks of three, two and five branes and under which the other strings have the hypercharges of quarks and leptons, of one further kind of field and of their mirror images. Some strings do not feel this light. Take away everything that the forces of these strings feel. Then of every string its charge `6Y` times a thirtieth of the light is left, and these charges are the whole numbers from minus six to six ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lock_of_the_smallest_light`: Take a light of the grid `E₈` that leaves stacks of three, two and five branes and under which the other strings have the hypercharges of quarks and leptons, of one further kind of field and of their mirror images. Under the forces of the stacks of three and two and under this light the vectors of the grid have exactly the charges that the lock of six allows ([note](../formalisations/sm-anchor.md))
- `SMAnchor.only_light_lengths`: A light of the grid `E₈` that is the only one left over beside the forces of the strings that do not feel it has the product `2`, `4`, `6`, `8`, `12`, `14`, `20` or `30` with itself, and each of these eight numbers occurs ([note](../formalisations/sm-anchor.md))
- `SMAnchor.longest_light_iff`: Among the lights of the grid `E₈` that are the only one left over beside the forces of the strings that do not feel them, the longest are exactly those that leave stacks of three, two and five branes and under which the other strings have the hypercharges of quarks and leptons, of one further kind of field and of their mirror images ([note](../formalisations/sm-anchor.md))
- `SMAnchor.sixth_multiple_iff`: If something is left of a vector of the grid `E₈` beside some forces, then at most its first six multiples are left of strings, and the sixth exactly if the size is `1/30` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.charges_end_at_six`: Under a light that is the only one left over no string of the grid `E₈` has a charge beyond six, and only hypercharge reaches six ([note](../formalisations/sm-anchor.md))
- `SMAnchor.smallest_light_on_smaller_grids`: On the grids `A₄`, `D₅`, `E₆` and `E₇` the smallest light leaves stacks of three and two branes as well, but only `E₈` has all five kinds of fields of a family ([note](../formalisations/sm-anchor.md))
- `SMAnchor.tightest_lock_iff`: On the grid `E₈` the lock between forces and lights has at most `36` elements, and it has `36` exactly if the forces are those of the Standard Model twice ([note](../formalisations/sm-anchor.md))
- `SMAnchor.largest_lock_for_each_number`: On the grid `E₈` the lock between forces and lights has at most `30` elements with one light, `36` with two and `24` with three ([note](../formalisations/sm-anchor.md))
- `SMAnchor.square_rule`: On the grid `E₈`, beside the smallest light, the charges of a string under the other forces fix its hypercharge, and of twelve kinds of fields that one can think of exactly those six occur for which the charge `6Y` comes out whole ([note](../formalisations/sm-anchor.md))
- `SMAnchor.two_squares_rule`: If the forces on the grid `E₈` are those of the Standard Model twice, then of sixteen kinds of fields that one can think of exactly those thirteen occur for which thirty times the size that the forces leave is a sum of two squares of whole numbers ([note](../formalisations/sm-anchor.md))
- `SMAnchor.volume_and_lock`: On the grid `E₈` the square of the volume of a cell of what is left over beside any forces, times the number of elements of the lock, is one ([note](../formalisations/sm-anchor.md))
- `SMAnchor.smallest_volume_iff`: On the grid `E₈` the square of the volume of a cell of what is left over beside forces is at least `1/36`, and it is `1/36` exactly if the forces are those of the Standard Model twice ([note](../formalisations/sm-anchor.md))
- `SMAnchor.smallest_volume_for_each_number`: On the grid `E₈` the smallest square of the volume of a cell of what is left over beside forces is `1/30` with one light, `1/36` with two and `1/24` with three ([note](../formalisations/sm-anchor.md))
- `SMAnchor.pair_copies_of_one`: Let the steps of several branes add up to zero and balance. Then the copies on the pairs that one brane forms with each of the others add up to the copies on all single branes plus `n - 8` times the copies on this one, where `n` is the number of branes ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hidden_lights_need_three`: Let every quark pair carry one of five labels and every lepton pair two different ones. Let there be `N` quark pairs and `N` lepton pairs, no mirror images, and no anomaly of the lights of the labels with the weak force. Then `N` is zero or at least three, and for `N = 3` there is only one pattern up to the names of the labels ([note](../formalisations/sm-anchor.md))
- `SMAnchor.mixed_branes_need_three`: Let five branes feel constant fields that add up to zero and balance, and let the fields mix some of the branes or none. If every group of branes with the same field has a whole number of copies and there are no mirror images, the number of families is zero or at least three ([note](../formalisations/sm-anchor.md))
- `SMAnchor.pair_copies_on_any_space`: On a hidden space of any shape let the steps of several branes add up to zero. Then the copies on the pairs that one brane forms with each of the others add up to the copies on all single branes, plus `n - 8` times the copies on this one, plus half of what the field and the bending of the space leave over for it ([note](../formalisations/sm-anchor.md))
- `SMAnchor.half_bending_needs_three`: On a hidden space of any shape let the steps of a field on five branes add up to zero, let the field take up exactly half of the bending of the space, and let no label and no pair of labels have more mirror images than copies. Then the number of families is zero or at least three, and for three families there is only one pattern ([note](../formalisations/sm-anchor.md))
- `SMAnchor.families_from_a_field`: On the grid `E₈`, beside the smallest light, every constant field on the stack of five leaves whole families of quarks and leptons, if mirror images are subtracted, and no other kind of field that feels our forces is left over in this count ([note](../formalisations/sm-anchor.md))
- `SMAnchor.balance_leaves_no_anomaly`: If a constant field on the stack of five balances by itself, no light of this stack has an anomaly with the weak force or with the strong force ([note](../formalisations/sm-anchor.md))
- `SMAnchor.no_mirror_needs_three`: On the grid `E₈`, beside the smallest light, let a constant field on the stack of five balance by itself and leave no mirror matter. Then it leaves no family of quarks and leptons or at least three, and each of these numbers is possible. If either of the two demands is dropped, every number of families is possible ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_families_pattern`: If a constant field on the stack of five balances by itself and leaves exactly three families and no mirror matter, the families share the five labels of this stack in only one way. Three labels carry one quark pair, one up-type antiquark and one positron each, and the two others together carry all three down-type antiquarks and all three lepton pairs ([note](../formalisations/sm-anchor.md))
- `SMAnchor.coupling_needs_two_labels`: On the grid `E₈`, beside the smallest light, a Higgs field can tie a quark pair to an up-type antiquark only if the two carry different labels of the stack of five ([note](../formalisations/sm-anchor.md))
- `SMAnchor.zero_diagonal_masses`: Let three quarks get their masses from a table of couplings with zeros on its diagonal and with entries of the same size on both sides of it. Then the heaviest of them is as heavy as the two others together ([note](../formalisations/sm-anchor.md))
- `SMAnchor.even_along_three_pairs`: If a constant field on the stack of five runs along three fixed pairs of hidden directions and balances by itself, the number of families is even. Without mirror matter there are then none or at least four, and four are possible ([note](../formalisations/sm-anchor.md))
- `SMAnchor.multiple_of_four_families`: Let a constant field on the stack of five balance by itself and leave no mirror matter. If some quark pair does not feel it, the number of families is a multiple of four ([note](../formalisations/sm-anchor.md))
- `SMAnchor.balanced_field_unstable`: Let a constant field on the grid `E₈` balance by itself, and let it not be zero. Then on a six-dimensional torus of any shape there is a string that feels the field more strongly in one plane than in the two other planes together ([note](../formalisations/sm-anchor.md))
- `SMAnchor.twisted_box_holds_families`: Beside the smallest light of the grid `E₈` there is, for every whole number `n ≥ 1`, a constant field on the stack of five that balances by itself and leaves `4 n` families and no mirror matter on a box with the sides `1, n, 1, 1, 1, 1`. A further constant background without steps gives every string a positive squared mass by the textbook formula `massOnBox`, except the strings of our strong and our weak force. If `n` is odd, two reflections with moves by half a side keep the field and the background ([note](../formalisations/sm-anchor.md))
- `SMAnchor.anomalies_leave_whole_families`: Let the anomalies of our forces cancel. Then the six kinds of fields that the strings beside the smallest light of the grid `E₈` have come in whole families, and the further kind with the charge `6Y = 5` has as many copies as mirror images ([note](../formalisations/sm-anchor.md))

#### `SMAnchorLimits`: The Standard Model's gauge group: can it be proved that no rule fits?

- `SMAnchor.every_data_has_a_rule`: For all data there is a rule: a text that writes down a result that fits ([note](../formalisations/sm-anchor.md))
- `SMAnchor.few_data_have_short_rules`: If every result fits at most `m` of the possible data, fewer than `m * 2 ^ (L + 1)` of these data have a rule of at most `L` letters ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_text_is_never_ruled_out`: For every method of proof that never errs there is a text that gives no result at all, while the method does not rule it out for any data ([note](../formalisations/sm-anchor.md))
- `SMAnchor.no_rule_cannot_be_proved`: A method of proof that never errs proves "no rule of at most `L` letters fits the data" only up to a certain length `B`, the same for all data ([note](../formalisations/sm-anchor.md))
- `SMAnchor.true_but_never_proved`: If every result fits only finitely many of the data, there is for every method of proof that never errs a length beyond which "no rule of at most `L` letters fits the data" is true for all but finitely many data, while the method proves it for none ([note](../formalisations/sm-anchor.md))
- `SMAnchor.each_length_has_a_method`: If every result fits only finitely many of the data, there is for each single length `L` a method that never errs and proves every true sentence "no rule of at most `L` letters fits the data" ([note](../formalisations/sm-anchor.md))
- `SMAnchor.no_test_for_rules`: No mechanical test tells for every text whether it is a rule that fits the data ([note](../formalisations/sm-anchor.md))
- `SMAnchor.no_method_finds_shortest_rules`: No mechanical method finds for every number a shortest text that gives it ([note](../formalisations/sm-anchor.md))
- `SMAnchor.search_finds_a_rule`: If a rule of at most `L` letters fits the data, a patient search finds one; if none fits, the search never ends ([note](../formalisations/sm-anchor.md))
- `SMAnchor.time_limit_settles_it`: With a limit on the running time it can be settled in principle whether a rule of at most `L` letters fits ([note](../formalisations/sm-anchor.md))
- `SMAnchor.search_has_no_deadline`: If every result fits only finitely many of the data, no computable recipe tells for all data and all lengths how long a search for a rule has to go on ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_language_is_shortest`: There is a language in which every text of another language gets longer by at most a fixed number of letters ([note](../formalisations/sm-anchor.md))
- `SMAnchor.measured_values_meet_demands`: Measured whole numbers with a fixed error meet the demands made here on the data ([note](../formalisations/sm-anchor.md))
- `SMAnchor.counts_miss_the_masses`: A whole-number count that is defined for all strengths and masses and does not jump under small changes is the same for all of them ([note](../formalisations/sm-anchor.md))
- `SMAnchor.counts_that_fix_a_mass_jump`: If finitely many whole numbers fix a mass, one of them jumps right there ([note](../formalisations/sm-anchor.md))
- `SMAnchor.endless_counts_fix_without_jump`: Endlessly many whole numbers can fix a number without jumping there ([note](../formalisations/sm-anchor.md))
- `SMAnchor.leftover_symmetry_misses_masses`: The symmetry that different non-zero masses leave does not depend on the masses ([note](../formalisations/sm-anchor.md))
- `SMAnchor.quarks_leave_one_phase`: Quarks with different non-zero masses leave one common phase as their symmetry, whatever the masses and the mixing are, if one row of the mixing table has no zero ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fourth_powers_two_masses`: An energy with at most fourth powers that treats all families alike rests, without the determinants and apart from special values of its numbers, only at tables with at most two different non-zero masses of each kind ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lowest_point_rests`: Where an energy of this module with at most fourth powers is lowest, even if only compared with nearby tables, it rests ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fourth_powers_no_mixing`: Where an energy with at most fourth powers that treats the three families alike rests, the quarks do not mix, if the energy notices the mixing at all ([note](../formalisations/sm-anchor.md))
- `SMAnchor.energy_blind_to_mixing`: An energy with at most fourth powers that treats the three families alike does not depend on the mixing if its number `e 2` is zero ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fourth_powers_leave_three_open`: An energy with at most fourth powers that treats all families alike and has no determinants never fixes three different non-zero masses of one kind ([note](../formalisations/sm-anchor.md))
- `SMAnchor.few_masses_from_low_powers`: An energy of one table that is built from the first `k` sums of even powers of the masses, and that changes to first order with these sums, rests only where there are fewer than `k` different non-zero masses ([note](../formalisations/sm-anchor.md))
- `SMAnchor.energy_treats_families_alike`: The energies of this module with at most fourth powers stay the same when the three families are mixed ([note](../formalisations/sm-anchor.md))
- `SMAnchor.any_masses_from_some_energy`: For any three masses there is an energy that treats the families alike and is lowest at these masses and nowhere else; the masses are then put in by hand ([note](../formalisations/sm-anchor.md))
- `SMAnchor.determinants_let_any_masses_rest`: An energy with at most fourth powers and the determinants that treats the three families alike can rest at any three different non-zero masses of each kind, without mixing, if its numbers are chosen for these masses ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_numbers_cannot_all_rest`: At an energy above the masses of all particles three certain numbers made of the quarks' mass ratios and their mixing cannot all stand still if the quarks mix, to first order in the Standard Model, with one Higgs field for each kind of quark or with supersymmetry ([note](../formalisations/sm-anchor.md))
- `SMAnchor.steady_ratios_forbid_mixing`: As long as the quarks mix, the ratios of their masses and the numbers of their mixing cannot all stay the same when the energy changes above the masses of all particles, to first order in the Standard Model, with one Higgs field for each kind of quark or with supersymmetry ([note](../formalisations/sm-anchor.md))
- `SMAnchor.rest_needs_equal_gaps`: In the Standard Model, to first order and above the masses of all particles, the ratios of the quarks' masses and their mixing can all stand still at an energy only if the squares of the two masses of a family differ by the same amount in all families without a massless quark ([note](../formalisations/sm-anchor.md))
- `SMAnchor.equal_gaps_can_rest`: If the squares of the two masses of a family differ by the same amount in all families and the quarks do not mix, their mass ratios and their mixing can all stand still at one energy, to first order in the Standard Model ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_loop_rests_only_when_empty`: In the equations of first order of the Standard Model the strengths of the forces, the tables of masses and the self-coupling of the Higgs field all stand still at the same energy only if all of them are zero ([note](../formalisations/sm-anchor.md))
- `SMAnchor.product_table_only_scales`: In the Standard Model the product `Aᴴ * B` of the two tables of the quarks only gets a common positive factor when the energy changes, to first order ([note](../formalisations/sm-anchor.md))
- `SMAnchor.product_keeps_its_ratios`: In the Standard Model the values of the product of the squares of the quarks' two tables keep their ratios when the energy changes, to first order ([note](../formalisations/sm-anchor.md))
- `SMAnchor.product_ratios_are_steady`: The ratios of the values of the product of the quarks' two tables are the same at every energy, to first order in the Standard Model and for any number of families ([note](../formalisations/sm-anchor.md))
- `SMAnchor.mixing_ratio_is_steady`: A comparison of two determinants made of the quarks' two tables is the same at every energy, to first order in the Standard Model and for any number of families ([note](../formalisations/sm-anchor.md))
- `SMAnchor.four_families_allow_more`: With four families there would be more numbers that are the same at every energy, to first order in the Standard Model: one of them changes along a path of worlds on which the product of the quarks' two tables stays the same ([note](../formalisations/sm-anchor.md))
- `SMAnchor.other_theories_leave_nothing_steady`: With two Higgs fields, one for each kind of quark, or with supersymmetry, a smooth number that is made of the masses and mixings of three families of quarks alone and is the same at every energy above the masses of all particles, to first order and whatever the strengths of the forces are, has one single value on every connected piece of the worlds on which it is defined ([note](../formalisations/sm-anchor.md))
- `SMAnchor.steady_numbers_follow_two_ratios`: With three families every smooth number that is made of the quarks' masses and mixings alone and is the same at every energy above the masses of all particles, to first order in the Standard Model and whatever the strengths of the forces are, follows two ratios, as long as no quark is massless ([note](../formalisations/sm-anchor.md))
- `SMAnchor.steady_numbers_are_made_of_two_ratios`: With three families a smooth number that is defined for all masses and mixings without a massless quark, is made of them alone and is the same at every energy above the masses of all particles, to first order in the Standard Model and whatever the strengths of the forces are, can be calculated from two ratios ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lepton_gaps_keep_their_ratio`: If the neutrinos have no mass or are their own antiparticles, the differences between the numbers `1 / m²` of the electron, the muon and the tau all change by the same positive factor when the energy changes, to first order in the Standard Model and with supersymmetry ([note](../formalisations/sm-anchor.md))
- `SMAnchor.neutrino_table_only_stretches`: If the neutrinos are their own antiparticles, a change of the energy multiplies the rows and the columns of their table only by positive factors, to first order in the Standard Model and with supersymmetry ([note](../formalisations/sm-anchor.md))
- `SMAnchor.massless_neutrino_stays_massless`: If the neutrinos are their own antiparticles and one of them has no mass at one energy, one of them has no mass at any other energy, to first order in the Standard Model and with supersymmetry ([note](../formalisations/sm-anchor.md))
- `SMAnchor.weighted_neutrino_table_only_scales`: If the neutrinos are their own antiparticles, the numbers `m i * m j * K i j` all get the same positive factor when the energy changes, to first order in the Standard Model ([note](../formalisations/sm-anchor.md))
- `SMAnchor.supersymmetric_neutrinos_keep_ratios`: If the neutrinos are their own antiparticles, the numbers `|K i j|³ / (m i * m j)` all get the same positive factor when the energy changes, to first order with supersymmetry ([note](../formalisations/sm-anchor.md))
- `SMAnchor.koide_number_grows`: If the neutrinos have no mass or are their own antiparticles, Koide's number of the electron, the muon and the tau grows with the energy, to first order in the Standard Model and with supersymmetry ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lepton_mass_numbers_follow_one_ratio`: If the neutrinos have no mass or are their own antiparticles, every smooth number that is made of the masses of the electron, the muon and the tau alone and is the same at every energy, to first order in the Standard Model and with supersymmetry and whatever the strengths of the forces are, follows one single ratio ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lepton_gap_ratio_is_steady`: If the neutrinos have no mass or are their own antiparticles, the ratio of the two differences between neighbours of the three numbers `1 / m²` of the electron, the muon and the tau is the same at every energy, to first order in the Standard Model and with supersymmetry ([note](../formalisations/sm-anchor.md))
- `SMAnchor.other_theories_allow_no_equation`: With two Higgs fields, one for each kind of quark, or with supersymmetry, there are no independent smooth equations between the masses and mixings of three families of quarks alone that stay right when the energy changes, to first order, in a world without a massless quark and with a difference between matter and antimatter ([note](../formalisations/sm-anchor.md))
- `SMAnchor.standard_model_allows_at_most_two_equations`: In the Standard Model at most two independent smooth equations between the masses and mixings of three families of quarks alone stay right when the energy changes, to first order, in a world without a massless quark and with a difference between matter and antimatter ([note](../formalisations/sm-anchor.md))
- `SMAnchor.two_equations_are_possible`: In the Standard Model two independent smooth equations between the quarks' masses and mixings alone stay right when the energy changes, to first order, and such a pair holds in every world of three families without a massless quark and with a difference between matter and antimatter ([note](../formalisations/sm-anchor.md))
- `SMAnchor.equations_follow_two_ratios`: In the Standard Model all independent smooth equations between the masses and mixings of three families of quarks alone that stay right when the energy changes, to first order, follow two ratios, in worlds without a massless quark and with a difference between matter and antimatter ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lepton_masses_allow_at_most_one_equation`: If the neutrinos have no mass or are their own antiparticles, at most one independent smooth equation between the masses of the electron, the muon and the tau alone stays right when the energy changes, to first order in the Standard Model and with supersymmetry, as long as two of the masses are different and not zero ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_lepton_equation_is_possible`: If the neutrinos have no mass or are their own antiparticles, one smooth equation between the masses of the electron, the muon and the tau alone stays right when the energy changes, to first order in the Standard Model and with supersymmetry, and such an equation holds for all positive masses of which the second and the third differ ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lepton_equations_follow_one_ratio`: If the neutrinos have no mass or are their own antiparticles, every independent smooth equation between the masses of the electron, the muon and the tau alone that stays right when the energy changes, to first order in the Standard Model and with supersymmetry, follows one single ratio, as long as the masses are positive and the second and the third differ ([note](../formalisations/sm-anchor.md))
- `SMAnchor.rules_without_one_group_are_few`: To first order in the Standard Model at most three independent smooth equations between the pure numbers that change with the energy can hold in a world like ours and stay right at every energy if they leave out the quarks, at most three if they leave out the strengths of the forces, and at most four if they leave out the electron, the muon and the tau, as long as the neutrinos have no mass or are their own antiparticles and no equation names their masses ([note](../formalisations/sm-anchor.md))
- `SMAnchor.separate_rules_are_at_most_five`: To first order in the Standard Model at most five independent smooth equations between the pure numbers that change with the energy can hold together in a world like ours if each of them leaves out the quarks, or the strengths of the forces, or the electron, the muon and the tau, and if each of them stays right by itself at every energy, as long as the neutrinos have no mass or are their own antiparticles and no equation names their masses ([note](../formalisations/sm-anchor.md))
- `SMAnchor.five_numbers_are_steady`: If the neutrinos have no mass or are their own antiparticles, five numbers of every world like ours are the same at every energy, to first order in the Standard Model: two ratios of the quarks, one ratio of the electron, the muon and the tau, and two numbers made of the strengths of the three forces ([note](../formalisations/sm-anchor.md))
- `SMAnchor.as_many_rules_are_possible`: To first order in the Standard Model there are, for every given world like ours, three independent smooth equations that leave out the quarks, three that leave out the strengths of the forces, four that leave out the electron, the muon and the tau, and five of which each leaves out one of these groups, that hold in this world and stay right at every energy, if the neutrinos have no mass or are their own antiparticles ([note](../formalisations/sm-anchor.md))
- `SMAnchor.rules_without_one_group_follow_five_numbers`: If independent smooth equations between the pure numbers of the Standard Model that change with the energy leave out the quarks, or the strengths of the forces, or the electron, the muon and the tau, and stay right at every energy, then they follow five numbers in worlds like ours, to first order and as long as the neutrinos have no mass or are their own antiparticles and no equation names their masses ([note](../formalisations/sm-anchor.md))
- `SMAnchor.rules_for_every_list_of_particles`: At most three independent smooth equations between the pure numbers of the Standard Model that change with the energy can hold in a world like ours and stay right at every energy whatever further particles feel nothing but the forces, and they follow three numbers, to first order and as long as the neutrinos have no mass or are their own antiparticles and no equation names their masses ([note](../formalisations/sm-anchor.md))
- `SMAnchor.a_sixth_number_names_all_groups`: To first order in the Standard Model there is a smooth equation that names the quarks, the electron and the muon, and the strengths of two forces at once, stays right at every energy and does not follow the five numbers of `fiveNumbers`, in worlds like ours in which the electron and the muon have different masses, if the neutrinos have no mass or are their own antiparticles ([note](../formalisations/sm-anchor.md))
- `SMAnchor.worlds_like_ours_have_masses`: Every world like ours has exactly one list of masses for its six quarks and exactly one list of sizes for the nine entries of their mixing ([note](../formalisations/sm-anchor.md))
- `SMAnchor.no_product_is_right_at_every_energy`: Rules that only multiply are never right at every energy, to first order in the Standard Model and in worlds like ours in which the electron, the muon and the tau have three different masses and the weak and the strong force do not change in step, if the neutrinos have no mass or are their own antiparticles: a product of powers of masses, sizes of mixings and strengths that has a fixed value at every energy as soon as it has it at one has no exponent other than zero ([note](../formalisations/sm-anchor.md))
- `SMAnchor.no_product_keeps_its_value`: To first order in the Standard Model no product of powers of masses, sizes of mixings and strengths keeps its value in all worlds close to a world like ours when the energy changes, if the neutrinos have no mass or are their own antiparticles, unless all its exponents are zero ([note](../formalisations/sm-anchor.md))
- `SMAnchor.two_products_can_be_right`: To first order in the Standard Model two of the electron, the muon and the tau that are equally heavy at one energy are so at every energy, and the strength of the weak force stays `√(42 / 19)` times that of the strong one if it is so at one energy, if the neutrinos have no mass or are their own antiparticles ([note](../formalisations/sm-anchor.md))
- `SMAnchor.loop_tones_are_whole_numbers`: The tones of a closed loop are exactly the whole numbers: the wave `exp(i k x)` fits on a loop of length `2 π` if and only if `k` is a whole number ([note](../formalisations/sm-anchor.md))
- `SMAnchor.flat_tones_come_in_steps`: The tones of one wave on a flat closed space never lie far apart: if there are two different ones, there is an endless list of them that rises, starts with these two and has as its member number `n` one that is at most `n` times the sum of the two above the first ([note](../formalisations/sm-anchor.md))
- `SMAnchor.electron_muon_tau_are_no_flat_tones`: If the electron and the muon were two tones of one wave on a flat closed space, then at least fifteen further tones of this wave would lie between the muon and the tau ([note](../formalisations/sm-anchor.md))
- `SMAnchor.swaps_allow_two_signs`: If every rearrangement of `n` things that are alike multiplies by a number, and one after the other by the product, then there are two ways only: no rearrangement changes anything, or each swap of two things gives a minus sign ([note](../formalisations/sm-anchor.md))
- `SMAnchor.koide_is_about_zeros`: For three numbers with the sum 6, Koide's relation says exactly that they are the zeros of a polynomial `x³ - 6 x² + 6 x - c` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.steady_rules_fix_no_product`: To first order in the Standard Model a rule of any kind that is right at every energy fixes no product of powers of masses, sizes of mixings and strengths, if it either does not name the mixing of the quarks or names nothing else, in worlds like ours in which the electron, the muon and the tau have three different masses and the weak and the strong force do not change in step, and if the neutrinos have no mass or are their own antiparticles: a product that has the same value in all worlds near by that obey the rule has no exponent other than zero ([note](../formalisations/sm-anchor.md))
- `SMAnchor.no_products_hold_together`: Several rules that only multiply are not right at every energy together either, to first order in the Standard Model and in worlds like ours in which the electron, the muon and the tau have three different masses and the weak and the strong force do not change in step, if the neutrinos have no mass or are their own antiparticles and if either none of the rules names the mixing of the quarks or all of them name only the sizes of its entries: unless all exponents in all of them are zero ([note](../formalisations/sm-anchor.md))
- `SMAnchor.every_number_needs_a_basic_one`: To first order in the Standard Model, whoever writes masses and strengths as fixed powers of basic numbers at every energy needs at least as many basic numbers as there are masses and strengths to write, in worlds like ours in which the electron, the muon and the tau have three different masses and the weak and the strong force do not change in step, if the neutrinos have no mass or are their own antiparticles ([note](../formalisations/sm-anchor.md))
- `SMAnchor.every_size_needs_a_basic_one`: To first order in the Standard Model, whoever writes sizes of entries of the quarks' mixing as fixed powers of basic numbers at every energy needs at least as many basic numbers as there are sizes to write, in worlds like ours and if the neutrinos have no mass or are their own antiparticles ([note](../formalisations/sm-anchor.md))
- `SMAnchor.strengths_keep_no_product`: To first order in the Standard Model no product of powers of the strengths of the three forces keeps its value along the history of any single world in which the weak and the strong force do not change in step, unless all its exponents are zero ([note](../formalisations/sm-anchor.md))
- `SMAnchor.strengths_need_basic_numbers`: To first order in the Standard Model the strengths of the three forces of one single world are never fixed powers of one basic number at all energies, and not of two either if the weak and the strong force do not change in step ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lepton_ratios_keep_no_product`: To first order in the Standard Model no product of powers of the mass ratios of the electron, the muon and the tau keeps its value along the history of any single world in which these three masses are different, if the neutrinos have no mass or are their own antiparticles, unless all its exponents are zero ([note](../formalisations/sm-anchor.md))
- `SMAnchor.every_mass_ratio_is_changing`: In a world with roughly our numbers the masses of the quarks, the electron, the muon, the tau, the W, the Z and the Higgs particle, and the ratios of any two of these masses, are changing with the energy, to first order in the Standard Model and at the energy at which the world has these numbers, if the neutrinos have no mass or are their own antiparticles ([note](../formalisations/sm-anchor.md))
- `SMAnchor.no_rule_sets_a_mass_ratio`: No rule that is right at every energy and holds in a world with roughly our numbers sets the ratio of two masses to one value, whatever the rule names, to first order in the Standard Model, if the neutrinos have no mass or are their own antiparticles and if their masses are left aside ([note](../formalisations/sm-anchor.md))
- `SMAnchor.no_rule_sets_a_mass`: No rule that is right at every energy and holds in a world with roughly our numbers sets the mass of a quark, the electron, the muon, the tau, the W, the Z or the Higgs particle to one value, if the mass is measured by the size of the Higgs field in the vacuum, whatever the rule names, to first order in the Standard Model and if the neutrinos have no mass or are their own antiparticles ([note](../formalisations/sm-anchor.md))
- `SMAnchor.ratio_rests_only_at_equal_paces`: If nature tells some particles apart only by their masses, the ratio of two of these masses rests at an energy exactly if the law gives both masses the same pace there ([note](../formalisations/sm-anchor.md))
- `SMAnchor.small_additions_leave_ratios_moving`: If something is added to the law, such as higher orders or the effect of unknown particles, the ratio of two masses still moves as long as the additions to the two paces differ by less than the two paces do ([note](../formalisations/sm-anchor.md))
- `SMAnchor.slope_vanishes_exactly_at_definite_mass`: On the ball of all states the slope of the expected mass is zero in every direction exactly at the states that have one definite mass, and the expected mass there is this mass ([note](../formalisations/sm-anchor.md))
- `SMAnchor.every_list_of_masses_fits_on_one_ball`: Every list of masses, finite or endless, fits on one and the same infinite ball: for each list of real numbers there is an operator for which the slope of the expected value is zero exactly at these heights ([note](../formalisations/sm-anchor.md))
- `SMAnchor.different_masses_need_special_directions`: If the expected mass treats all directions of the ball alike except `k` special ones, there are at most `k + 1` different masses ([note](../formalisations/sm-anchor.md))
- `SMAnchor.special_directions_suffice`: `k` special directions are enough for any `k` masses and one more, which belongs to all other directions ([note](../formalisations/sm-anchor.md))
- `SMAnchor.energy_of_a_wave`: A wave on the surface of the ball with `n` directions has the energy `l (l + n - 2)` if it is given by a polynomial without sources whose terms all have the degree `l` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.zeros_cost_energy`: Zeros cost energy: along a great circle on which it is not zero everywhere, a wave given by a polynomial whose terms all have the degree `l` is zero at no more than `l` pairs of opposite points ([note](../formalisations/sm-anchor.md))
- `SMAnchor.energy_counts_the_zero_planes`: On balls with more and more directions the energy of certain waves comes to count their zero planes: for each `l` there is, in every number of directions from two on, a wave without sources that is zero exactly on `l` different planes through the centre, and its energy, divided by that of the wave for `l = 1`, tends to `l` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.ball_volume_vanishes_at_negative_even`: The usual formula for the volume of the unit ball makes sense for every complex number of directions, and it is zero exactly at `-2`, `-4`, `-6` and so on ([note](../formalisations/sm-anchor.md))
- `SMAnchor.antimatter_differs_needs_three_directions`: If two heights on one ball tell matter from antimatter, each of them has at least two special directions, and both together have at least three ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_directions_tell_antimatter_apart`: With two special directions each, and three together, two heights can tell matter from antimatter: on the infinite ball there are two such heights, and no map that keeps lengths and turns `i` into `-i` leaves both of them unchanged ([note](../formalisations/sm-anchor.md))
- `SMAnchor.both_heights_kept_iff_like_antimatter`: For two Hermitian tables of the same size there is a map that keeps lengths, turns `i` into `-i` and leaves the heights of both tables unchanged, exactly if one change of the basis turns both tables into their complex conjugates ([note](../formalisations/sm-anchor.md))
- `SMAnchor.new_masses_sit_between_the_old`: If a ball with finitely many directions gains one more and the expected mass of every old state stays as it was, the new masses sit in the gaps between the old ones, with one more at each end ([note](../formalisations/sm-anchor.md))
- `SMAnchor.zeros_move_to_the_equator`: On the surface of the unit ball with `n ≥ 2` directions there is a wave with two zero lines that is zero exactly at the distance `1 / √n` from the equator ([note](../formalisations/sm-anchor.md))
- `SMAnchor.any_values_at_one_energy`: At any one energy the law of change allows every list of numbers, to first order in the Standard Model and if the neutrinos have no mass or are their own antiparticles: any three different masses for each kind of quark, none of them zero, any mixing, any masses of the electron, the muon and the tau, any strengths, and any value of the Higgs field's own number ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_energy_fixes_the_others`: The numbers of a world at one energy fix them at all energies that its history reaches, to first order in the Standard Model and if the neutrinos have no mass or are their own antiparticles ([note](../formalisations/sm-anchor.md))
- `SMAnchor.the_law_names_no_energy`: The law of change singles out no energy: if the numbers of a world change by the law, they still do so after all of them are moved to other energies, each one higher by the same factor, to first order in the Standard Model and if the neutrinos have no mass or are their own antiparticles ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lepton_ratio_is_nearly_steady`: If two of the electron, the muon and the tau are light, the ratio of their masses hardly changes with the energy, to first order in the Standard Model and if the neutrinos have no mass or are their own antiparticles ([note](../formalisations/sm-anchor.md))
- `SMAnchor.quark_ratio_is_nearly_steady`: If two quarks of the same charge are light, and if the heavy quarks of the other charge mix with both by nearly the same amount or hardly at all, the ratio of their masses hardly changes with the energy, to first order in the Standard Model and if the neutrinos have no mass or are their own antiparticles ([note](../formalisations/sm-anchor.md))
- `SMAnchor.numbers_never_come_back`: To first order in the Standard Model, if the neutrinos have no mass or are their own antiparticles, the numbers of a world never all come back to the same values at another energy, unless all of them are zero ([note](../formalisations/sm-anchor.md))
- `SMAnchor.two_partners_leave_two_windows`: If the table of the three light neutrinos goes through two partners only, then with the measured gaps and mixings, put in as coarse ranges, one of two cases holds. Either the first neutrino has no mass, the effective mass in the double decay of nuclei without neutrinos lies between 0.7 and 4.5 thousandths of an electronvolt, and the three masses add up to between 56 and 61. Or the third one has no mass, and these numbers lie between 12 and 51 and between 96 and 104 ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_masses_leave_no_gap`: If none of the three neutrinos is without a mass, then every effective mass from 0 to 19 thousandths of an electronvolt is possible in the double decay of nuclei without neutrinos, with the same coarse ranges for the measured gaps and mixings ([note](../formalisations/sm-anchor.md))
- `SMAnchor.same_rule_gives_a_band`: If every tick adds one direction by one and the same rule, and the ties to earlier ticks fade so fast that their sizes have a finite sum, the masses run together into one unbroken band ([note](../formalisations/sm-anchor.md))
- `SMAnchor.separate_masses_need_special_ticks`: If one and the same rule, with ties whose sizes have a finite sum, holds between all ticks except for `k` special ones, at most `k` masses lie above the band of this rule and at most `k` below it ([note](../formalisations/sm-anchor.md))
- `SMAnchor.special_ticks_can_give_any_masses`: With `k` special ticks, and one and the same rule between all others, any `k` masses are possible ([note](../formalisations/sm-anchor.md))
- `SMAnchor.equal_links_end_as_squares`: If every tick adds a direction with the value 2 that is tied to the one before by −1 and to no other, the masses after `n` ticks are `2 - 2 cos (k π / (n + 1))` with `k = 1, …, n`, and the lowest ones end up in the ratios 1 : 4 : 9 and so on ([note](../formalisations/sm-anchor.md))
- `SMAnchor.equal_ties_leave_one_giant`: If every direction has the value `a` and is tied to every other one by the same number `b`, then after `n ≥ 2` ticks there are only the masses `a - b` and `a - b + n b` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.endless_ties_can_give_any_giants`: If the ties never fade but repeat after some number of ticks, one and the same rule can let several masses run away in any ratios, and all others are zero ([note](../formalisations/sm-anchor.md))
- `SMAnchor.masses_follow_the_own_values`: If every tick brings a value of its own, and all ties follow one and the same rule with a finite sum and with a band between `lo` and `hi`, the masses follow the own values: in order of size, number `j` lies between the own value with the number `j` plus `lo` and the same value plus `hi` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fading_rule_gives_a_ladder`: If a rule with a finite sum of ties and with only masses between `lo ≥ 0` and `hi` is multiplied by a factor whose size never grows from tick to tick, the masses follow the factor: in order of size, number `j` lies between `lo` and `hi` times the square of the factor at tick `j` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.masses_are_zeros_of_a_growing_polynomial`: If a ball gains one direction per tick and every new direction is tied only to the one before, its masses after `n` ticks are exactly the zeros of a polynomial that builds itself: each tick makes the next one from the last two ([note](../formalisations/sm-anchor.md))
- `SMAnchor.linked_ticks_give_different_masses`: If a ball gains one direction per tick, every new direction is tied only to the one before, and no tie is zero, there are `n` different masses after `n` ticks ([note](../formalisations/sm-anchor.md))
- `SMAnchor.every_tick_moves_every_mass`: If a ball gains one direction per tick, every new direction is tied only to the one before, and no tie is zero, no mass is still there at the next tick: the old and the new masses alternate ([note](../formalisations/sm-anchor.md))
- `SMAnchor.a_mass_stays_within_the_next_tie`: If a ball gains one direction per tick and every new direction is tied only to the one before, then for every mass of today there is at every later tick a mass that differs from it by at most the size of the next tie ([note](../formalisations/sm-anchor.md))
- `SMAnchor.a_special_first_tick_leaves_a_steady_mass`: A mass can nearly stand still while the ball grows: if every new direction is tied only to the one before, by 1, and all directions have the value 0 except the first one, with a value `A` of size above 1, then after `n` ticks there is a mass at most `1 / |A| ^ n` away from `A + 1 / A` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.any_different_masses_from_linked_ticks`: Every finite list of different numbers is the list of masses of a ball that gains one direction per tick, with every new direction tied only to the one before and no tie zero ([note](../formalisations/sm-anchor.md))
- `SMAnchor.famous_polynomials_build_themselves`: If the own values and the squares of the ties are whole numbers, the polynomial that builds itself after `n` ticks has whole coefficients and starts with `x ^ n`. With the own values 0 and the ties 1 it is a polynomial of Chebyshev, and with the own values 0 and the squares 1, 2, 3, … of the ties one of Hermite ([note](../formalisations/sm-anchor.md))
- `SMAnchor.simplest_ties_know_the_primes`: If every tick adds a direction with the value 2 that is tied to the one before by −1 and to no other, the product of all masses after `n ≥ 1` ticks is `n + 1`, and `n + 1` is a prime number exactly if none of these masses has been there at an earlier tick ([note](../formalisations/sm-anchor.md))
- `SMAnchor.each_tick_splits_a_prime`: If every tick adds a direction with the value 2 that is tied to the one before by −1 and to no other, the masses that are there for the first time after `n` ticks multiply to the prime `p` if `n + 1` is a power of `p`, and to 1 otherwise. From then on they are there again at every `(n + 1)`-th tick and at no other ([note](../formalisations/sm-anchor.md))
- `SMAnchor.primes_per_tick_leave_no_big_gap`: If every prime had its particle, and the mass of the particle were how often, on average per tick, the prime divides the number of the tick, at least `k` further particles would lie between any two whose masses differ by more than a factor of `2 ^ k` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.clocks_agree_only_at_the_top`: If every prime `p` is a clock whose hand goes round once in `p` ticks, and all hands start at the top, the hands of all clocks up to `N`, for `N` at least 3, point in the same direction exactly at the multiples of the product of these primes ([note](../formalisations/sm-anchor.md))
- `SMAnchor.loops_of_primes_and_their_clocks`: If every prime `p` is a closed loop and one lap takes the time `log p`, two different loops that start together are never back at the start together. And the times for one lap of each loop up to `N`, added up, are the logarithm of the product of these primes ([note](../formalisations/sm-anchor.md))
- `SMAnchor.cost_of_a_tick_counts_clocks_at_the_top`: If every power `p ^ k` of a prime is a clock whose hand goes round once in `p ^ k` ticks, and all hands start at the top, the logarithm of the number `n` of a tick is the sum over all primes `p` of `log p` times the number of the clocks `p`, `p²`, `p³`, … whose hand is at the top at the tick `n`, for every `n` from 1 on ([note](../formalisations/sm-anchor.md))
- `SMAnchor.new_clocks_start_when_no_hand_is_up`: A number from 2 on is prime exactly if at this tick no clock of a smaller prime has its hand at the top. And one tick after the hands of all clocks up to `N` have been at the top together, the number of the tick is a multiple only of primes larger than `N` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.masses_of_all_primes_return_together`: If every tick adds a direction with the value 2 that is tied to the one before by −1 and to no other, the masses that belong to the primes up to `N` are all there together after `l` ticks exactly if `l + 1` is a multiple of the product of these primes ([note](../formalisations/sm-anchor.md))
- `SMAnchor.alignment_rates_are_not_our_masses`: If every particle had a prime, and its mass were how often, or how seldom, the clock of this prime is aligned with the clocks of all smaller primes, no two particles would have the ratio of the masses of muon and electron ([note](../formalisations/sm-anchor.md))
- `SMAnchor.all_clocks_are_up_once_a_full_round`: If every whole number `d` from 1 to `n` is a clock whose hand goes round once in `d` ticks, and all hands start at the top, all these hands are at the top at the tick `t` exactly if `t` is a multiple of the least common multiple of 1, 2, …, `n` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.costs_of_all_clocks_at_the_top`: If every whole number `d` from 1 on is a clock whose hand goes round once in `d` ticks, and all hands start at the top, the costs `log d` of all clocks that are at the top at the tick `n`, for `n` at least 1, add up to half of the number of these clocks times `log n` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.shuffles_are_clocks`: Every shuffle of finitely many things is a product of swaps of two things, and doing it `k` times puts everything back exactly if the length of each of its cycles divides `k` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.whole_steps_are_not_our_masses`: If all numbers of a rule are whole and positive, and each of them divides all later ones, no two of them have a ratio between 206.7 and 206.8, which is where the ratio of the masses of muon and electron lies ([note](../formalisations/sm-anchor.md))
- `SMAnchor.full_rounds_and_shuffle_counts_fail`: No two of the numbers of ticks between two alignments of all clocks 1, 2, …, `n`, and no two of the numbers of all shuffles of `n` things, have a ratio between 206.7 and 206.8, which is where the ratio of the masses of muon and electron lies ([note](../formalisations/sm-anchor.md))
- `SMAnchor.counts_for_the_muon_start_at_82`: If the masses of electron and muon are whole numbers of one unit, and their ratio lies between 206.76826 and 206.76830 as measured, the number of the electron is at least 82; the numbers 82 and 16,955 have a ratio in this range ([note](../formalisations/sm-anchor.md))
- `SMAnchor.saving_factor_of_a_stretch`: The integral of `e^x` over a stretch of time of the length `δ` that starts at the time `log m`, for a positive number `m`, is `m · (e^δ - 1)` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.raw_saving_of_a_tick`: If the tick `n`, for `n` at least 1, saves `m · log p` with every earlier tick `m` for which `n / m` is a power `p^j` of a prime number `p` with `j ≥ 1`, and nothing with the other ticks, then all its savings together are at least `log n` and at most `(n / 2) · log n` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.rescaled_saving_of_a_tick`: In the rescaled units of the papers on the tensor curve, where the tick `n` saves `log p / √(p^j)` with the earlier tick `n / p^j` for every power `p^j` of a prime number `p`, with `j ≥ 1`, such that `p^j` divides `n`, all savings of the tick `n`, for `n` at least 1, together are at most `log n / √2` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.raw_saving_at_a_full_alignment`: If `n` is a product of different prime numbers, the tick `n` saves, by the rule of `raw_saving_of_a_tick`, `n` times the sum of `log p / p` over the prime numbers `p` that divide `n` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.raw_saving_is_the_log_of_a_whole_number`: By the rule of `raw_saving_of_a_tick`, all savings of a tick together are the logarithm of a whole number from 1 on ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_distance_needs_a_huge_rank`: If two masses are `log r₁` and `log r₂` times one and the same distance, with whole numbers `r₁` at least 2 and `r₂`, and the second mass is more than 206.7 times the first, as the muon's is of the electron's, then `r₂` is larger than `2^206`, a number with 63 digits ([note](../formalisations/sm-anchor.md))
- `SMAnchor.free_whole_numbers_fit_any_ratios`: For any two positive ratios and any tolerance above zero there are whole distances `d₁`, `d₂`, `d₃`, all positive, and whole numbers `r₁`, `r₂`, `r₃`, all at least 2, such that the cost `d₂ · log r₂` over the cost `d₁ · log r₁` is the first ratio and the cost `d₃ · log r₃` over the cost `d₂ · log r₂` is the second, each within the tolerance ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lepton_masses_need_a_lopsided_table`: Let the three characteristic values of a real symmetric table of three copies be positive. If, from the smallest to the largest, the second is at least 206.7 times the first and the third at least 16.8 times the second, as for the masses of electron, muon and tau, then the cube of the table's trace is at least 58,339 times its determinant. If the second is at least 16.8 times the first and the third at least 206.7 times the second, as for one over these masses, the cube of the trace is at least 717,778 times the determinant ([note](../formalisations/sm-anchor.md))
- `SMAnchor.savings_pin_every_tick`: Call two ticks `m < n` aligned if `n = m · p^j` for a prime number `p` and a `j ≥ 1`, and let such a pair save `m · log p`. If a relabelling of the ticks 1 to `N` sends every aligned pair of ticks to an aligned pair, the earlier tick to the earlier one, and the new pair saves as much as the old one, then it moves no tick ([note](../formalisations/sm-anchor.md))
- `SMAnchor.savings_need_the_earlier_tick`: Among the ticks 1 to 4, let the ticks 2 and 4 trade places: then every aligned pair of ticks still goes to an aligned pair that saves as much, but the earlier tick of a pair does not always stay the earlier one ([note](../formalisations/sm-anchor.md))
- `SMAnchor.divisibility_shuffle_fixes_small_numbers`: A shuffle of the numbers 1 to `N` that keeps divisibility leaves every number `a` with `a · a ≤ N` in place ([note](../formalisations/sm-anchor.md))
- `SMAnchor.divisibility_shuffle_keeps_primes`: A shuffle of the numbers 1 to `N` that keeps divisibility sends every prime number to a prime number with equally many multiples up to `N` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.divisibility_shuffle_moves_only_with_a_prime`: A shuffle of the numbers 1 to `N` that keeps divisibility leaves a number in place if it leaves all its prime factors in place ([note](../formalisations/sm-anchor.md))
- `SMAnchor.divisibility_shuffle_takes_multiples_along`: A shuffle of the numbers 1 to `N` that keeps divisibility takes the multiples of a prime number above the square root of `N` along with it: it sends `m · p` to `m` times the image of `p` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.two_large_primes_can_trade_places`: Two different prime numbers above the square root of `N` with equally many multiples up to `N` can trade places: there is a shuffle of the numbers 1 to `N` that keeps divisibility, sends `p` to `q` and `q` to `p`, and moves no number that is not a multiple of `p` or of `q` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.divisibility_shuffle_fixes_smooth_numbers`: A shuffle of the numbers 1 to `N` that keeps divisibility leaves in place every number all of whose prime factors `p` have `p · p ≤ N` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.divisibility_shuffle_fixes_powers_of_two`: If `N` is at least 4, a shuffle of the numbers 1 to `N` that keeps divisibility leaves every power of two up to `N` in place ([note](../formalisations/sm-anchor.md))
- `SMAnchor.doubling_keeps_the_number_of_ones`: Doubling a whole number keeps the number of ones in its binary form ([note](../formalisations/sm-anchor.md))
- `SMAnchor.equally_long_ticks_are_not_aligned`: If one whole number divides another, the other is not zero, and both have equally many binary digits, they are equal ([note](../formalisations/sm-anchor.md))
- `SMAnchor.exchange_moves_two_digits`: Exchanging the binary digits at two places puts each of the two digits at the other place and leaves every other digit where it is ([note](../formalisations/sm-anchor.md))
- `SMAnchor.no_digit_exchange_keeps_alignments`: No exchange of two binary digits keeps the alignments of ticks, where two ticks are aligned if the later one is the earlier one times a power of a prime number: the exchange of the digits at the places `i < j` sends the aligned ticks `2^i` and `3 · 2^i` to two ticks neither of which divides the other ([note](../formalisations/sm-anchor.md))
- `SMAnchor.whole_number_leptons_need_285101`: If the masses of electron, muon and tau are whole numbers of one unit, or one unit divided by whole numbers, and their ratios lie in the measured ranges, 206.76826 to 206.76830 for muon to electron and 16.8151 to 16.8203 for tau to muon, the largest of the three whole numbers is at least 285,101 ([note](../formalisations/sm-anchor.md))
- `SMAnchor.swappable_copies_have_two_values`: If a square table of numbers does not change when its rows and columns are shuffled in the same way, whatever the shuffle, all its characteristic values but one are equal: there are two numbers `x` and `y` such that the table multiplies every list of numbers with sum zero by `x`, and every characteristic value is `x` or `y` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.swappable_families_have_two_masses`: If the table of masses of some copies of a particle does not change when the copies are shuffled, the same shuffle on both sides and whatever the shuffle, the squares of the masses take at most two different values, and all but one of them are equal ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_swap_keeps_the_difference`: If a square table of numbers does not change when two of its copies are swapped, rows and columns together, the difference of these two copies is a characteristic vector of the table ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_swap_allows_any_three_values`: Every three real numbers are the characteristic values, and the only ones, of a symmetric table of three copies that does not change when the second and the third copy are swapped, and their squares are the characteristic values, and the only ones, of the table of squared masses that this table gives ([note](../formalisations/sm-anchor.md))
- `SMAnchor.no_favourite_leaves_one_function`: If a ball gains one direction per tick, by the same rule at every tick and without a favourite among its states with a definite mass, its masses after `n` ticks are exactly the numbers `a + √g * z`, where `z` runs through the zeros of the `n`-th polynomial of Hermite. So only the middle `a` and the unit `√g` are left to choose ([note](../formalisations/sm-anchor.md))
- `SMAnchor.square_root_ties_have_no_favourite`: A ball can grow by the same rule at every tick and without a favourite among its states with a definite mass: for example the ball in which every new direction has the value `a` and is tied only to the one before, where the square of the tie between the `k`-th direction and the next one is `g * k` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.masses_rest_like_equal_charges`: If a ball gains one direction per tick, by the same rule at every tick and without a favourite among its states with a definite mass, its masses are all different and sit like equal charges at rest: at each of them the pull towards the middle and the pushes of all the others cancel ([note](../formalisations/sm-anchor.md))
- `SMAnchor.no_favourite_leaves_no_big_gap`: If a ball gains one direction per tick, by the same rule at every tick and without a favourite among its states with a definite mass, its masses have no big gap: if two of them have a size of at most `A` and a third one has a size of at least `7 * A`, another one has a size in between ([note](../formalisations/sm-anchor.md))
- `SMAnchor.tenth_powers_leave_a_mass_open`: With at most tenth powers an energy of one kind of quark alone never fixes three different masses that are not zero, if it treats the three families alike and does not notice a common phase ([note](../formalisations/sm-anchor.md))
- `SMAnchor.twelfth_powers_can_fix_three_masses`: With twelfth powers an energy of one kind of quark alone that treats the three families alike and does not notice a common phase can be built for any three masses that are not zero ([note](../formalisations/sm-anchor.md))
- `SMAnchor.seventh_powers_leave_a_mass_open`: With at most seventh powers an energy of one kind of quark alone that treats the three families alike never fixes three different masses that are not zero, even if it notices the determinant of their table ([note](../formalisations/sm-anchor.md))
- `SMAnchor.eighth_powers_can_fix_three_masses`: With eighth powers an energy of one kind of quark alone that treats the three families alike can be built for any three masses that are not zero, if it notices the determinant of their table ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fourteenth_powers_leave_the_mixing_open`: With at most fourteenth powers an energy of the two tables of the quarks that treats the three families alike, and matter and antimatter alike, never fixes the mixing of a world in which matter and antimatter differ ([note](../formalisations/sm-anchor.md))
- `SMAnchor.sixteenth_powers_can_fix_masses_and_mixing`: With sixteenth powers an energy of the two tables of the quarks that treats the three families alike, and matter and antimatter alike, can be built for any three different masses of each kind, none of them zero, and for any sizes of the mixing ([note](../formalisations/sm-anchor.md))
- `SMAnchor.small_numbers_keep_zeros_together`: If all coefficients of a polynomial are whole numbers of size at most `H` and not all of them are zero, two of its zeros that are not zero differ in size by a factor below `(1 + H) ^ 2` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.electron_and_tau_need_a_large_number`: A polynomial with whole numbers as coefficients, not all of them zero, that has the masses of the electron and the tau among its zeros, in whatever unit and with whatever signs, has a coefficient of size at least 58. If it has the squares of these masses among its zeros, it has one of size at least 3477 ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_leptons_need_a_larger_number`: If the masses of electron, muon and tau, in whatever unit and with whatever signs, are the three zeros of a polynomial of degree three with whole numbers as coefficients, one of these has at least the size 90. If the zeros are the squares of these masses, one has at least the size 8000 ([note](../formalisations/sm-anchor.md))
- `SMAnchor.energy_for_three_leptons_has_large_numbers`: If the energy with twelfth powers that is lowest at the masses of electron, muon and tau contains only whole numbers, in whatever unit, its three numbers are at least 829, 686,000 and 568,000,000 ([note](../formalisations/sm-anchor.md))
- `SMAnchor.large_numbers_fit_any_masses`: With large enough whole numbers as coefficients a polynomial has its zeros as near as one likes to any given different numbers ([note](../formalisations/sm-anchor.md))

#### `SMAnchorMatter`: The Standard Model's gauge group: the smallest matter on stacks of branes

- `SMAnchor.matter_lasts_iff`: Let strings between stacks of branes be all the matter, and let as many of them end as start on every stack of three or more branes. Then the forces `SU(n)` of the stacks keep some matter massless exactly if strings run between a stack of at least three branes and another stack of at least two ([note](../formalisations/sm-anchor.md))
- `SMAnchor.six_branes_with_lasting_matter_iff`: Let strings between stacks of branes be all the matter, and let as many of them end as start on every stack of three or more branes. If the forces `SU(n)` of the stacks keep some matter massless, there are at least six branes, and with six they are stacks of three, two and one. If `K` strings then run from the stack of three to that of two, `2 K` run from the single brane to the stack of three ([note](../formalisations/sm-anchor.md))
- `SMAnchor.seven_branes_with_light`: Let strings between stacks of branes be all the matter, let there be light, let neither light nor the forces `SU(n)` have an anomaly, and let the forces `SU(n)` alone keep some matter massless. Then there are at least seven branes and at least fifteen force carriers. If there are seven branes or fifteen force carriers, the stacks hold three, two, one and one, and strings run between the first two ([note](../formalisations/sm-anchor.md))
- `SMAnchor.families_with_light_pass`: Stacks of three, two, one and one brane that carry any number of families of the Standard Model, as in `CarriesFamiliesWithLight`, have no anomaly, light acts on their strings, and the forces `SU(n)` alone keep some matter massless ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_family_is_the_smallest_iff`: Take all sets of stacks with light in which strings between the stacks are the only matter, neither light nor the forces `SU(n)` have an anomaly, and the forces `SU(n)` alone keep some matter massless. Look for as few branes as possible, and then for as few matter fields as possible. The sets found in this way are exactly those that carry one family of the Standard Model or its mirror image and nothing else ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_family_has_the_fewest_carriers_iff`: Take all sets of stacks with light in which strings between the stacks are the only matter, neither light nor the forces `SU(n)` have an anomaly, and the forces `SU(n)` alone keep some matter massless. Look for as few force carriers as possible, and then for as few matter fields as possible. The sets found in this way are exactly those that carry one family of the Standard Model or its mirror image and nothing else ([note](../formalisations/sm-anchor.md))
- `SMAnchor.strings_of_families_with_light`: Let stacks of three, two, one and one brane carry strings as in `CarriesFamiliesWithLight`, with `u` strings from the stack of three to that of two and `v` from the stack of two to the first single brane. Then all strings together are, charge by charge, `|u|` families of the Standard Model or of its mirror image and pairs of weak doublets with opposite hypercharge, like the Higgs fields in theories with supersymmetry. There are no such pairs if `v` lies between `0` and `-u` ([note](../formalisations/sm-anchor.md))
- `SMAnchor.fourteen_fields_on_eight_branes`: There is a set of stacks with light, with eight branes and fourteen matter fields, in which neither light nor the forces `SU(n)` have an anomaly and the forces `SU(n)` alone keep some matter massless ([note](../formalisations/sm-anchor.md))
- `SMAnchor.light_alone_keeps_matter_massless`: Light alone can keep matter massless on three single branes without any anomaly, and also on four single branes that close up exactly ([note](../formalisations/sm-anchor.md))
- `SMAnchor.families_with_light_are_locked`: On stacks that carry families as in `CarriesFamiliesWithLight`, whatever is built from the strings and feels neither the strong nor the weak force has a whole multiple of the positron's charge, and all these multiples occur ([note](../formalisations/sm-anchor.md))
- `SMAnchor.lasting_matter_needs_fourteen_fields`: Let strings between stacks of branes be all the matter, let the forces `SU(n)` of the stacks have no anomaly, and let them keep some matter massless. Then there are at least fourteen matter fields ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_family_is_the_smallest_matter_iff`: Take all sets of stacks with light in which strings between the stacks are the only matter, neither light nor the forces `SU(n)` have an anomaly, the forces `SU(n)` alone keep some matter massless, and light acts on all matter. The sets with the fewest matter fields are exactly those whose matter is one family of the Standard Model or its mirror image, with all hypercharges ([note](../formalisations/sm-anchor.md))
- `SMAnchor.smallest_closing_set`: Let places close up exactly, let strings between them be all the matter, let no force `SU(n)` with `n ≥ 3` have an anomaly, and let the forces `SU(n)` keep some matter massless. Then there are at least four places and at least six branes. With four places and six branes the stacks hold three, two, one and no brane, and the strings are the quark fields of three families, or of three mirror images, and three or fifteen further weak doublets ([note](../formalisations/sm-anchor.md))
- `SMAnchor.both_doublet_numbers_close`: Four places with stacks of three, two, one and no brane can close up exactly and carry the quark fields of three families with three further weak doublets, and also with fifteen ([note](../formalisations/sm-anchor.md))
- `SMAnchor.smallest_closing_set_iff`: Take all sets of places that close up exactly, in which strings between the places are the only matter, no force `SU(n)` with `n ≥ 3` has an anomaly and the forces `SU(n)` keep some matter massless. The smallest of them have as few places and as few branes as possible, and then as few matter fields as possible. They are exactly the sets on four places that carry the quark fields of three families, or of three mirror images, and three further weak doublets ([note](../formalisations/sm-anchor.md))
- `SMAnchor.strings_are_matter_fields`: If the numbers of strings between stacks come from charges, the list `stringsOnStacks` has as many entries as `matterFields` counts ([note](../formalisations/sm-anchor.md))
- `SMAnchor.smallest_closing_set_with_light`: Let places with light close up exactly, let strings between them be all the matter, let neither light nor the forces `SU(n)` have an anomaly, and let the forces `SU(n)` alone keep some matter massless. Then there are at least four places and at least seven branes. With four places and seven branes the stacks carry three families of the Standard Model, or of its mirror image, and three pairs of fields like those of the Higgs field, `57` matter fields in all, or there are `165` matter fields ([note](../formalisations/sm-anchor.md))
- `SMAnchor.families_with_light_close`: Four places with seven branes and light can close up exactly without an anomaly and carry three families of the Standard Model, in both kinds that `smallest_closing_set_with_light` leaves open. They can also have `165` matter fields ([note](../formalisations/sm-anchor.md))
- `SMAnchor.smallest_closing_set_with_light_iff`: Take all sets of places with light that close up exactly, in which strings between the places are the only matter, neither light nor the forces `SU(n)` have an anomaly and the forces `SU(n)` alone keep some matter massless. The smallest of them have as few places and as few branes as possible, and then as few matter fields as possible. They are exactly the sets on four places that carry three families of the Standard Model, or of its mirror image, and three pairs of fields like those of the Higgs field ([note](../formalisations/sm-anchor.md))
- `SMAnchor.smallest_closing_set_with_every_place_filled_iff`: Take all sets of places with light that close up exactly, in which every place holds at least one brane, strings between the places are the only matter, neither light nor the forces `SU(n)` have an anomaly and the forces `SU(n)` alone keep some matter massless. Look for as few branes as possible, and then for as few matter fields as possible. The sets found in this way are exactly those that carry three families of the Standard Model, or of its mirror image, and three pairs of fields like those of the Higgs field ([note](../formalisations/sm-anchor.md))
- `SMAnchor.families_close_with_empty_places`: Any number of families of the Standard Model closes up exactly on seven branes, with light and without an anomaly, if further places are added that hold no branes ([note](../formalisations/sm-anchor.md))
- `SMAnchor.smallest_closing_set_with_free_places_iff`: Take all sets of places with light that close up exactly, in which strings between the places are the only matter, neither light nor the forces `SU(n)` have an anomaly and the forces `SU(n)` alone keep some matter massless. If only the branes and then the matter fields are counted, and not the places, the smallest sets are exactly those that carry one family of the Standard Model or its mirror image and nothing else ([note](../formalisations/sm-anchor.md))
- `SMAnchor.higgs_stack_has_two_branes`: If one Higgs field on which light acts gives a mass to all charged strings on its stack, if there are strings on this stack, and if some matter feels the light that is left over, then the stack has exactly two branes ([note](../formalisations/sm-anchor.md))
- `SMAnchor.colours_differ_iff`: The force `SU(k)` of a stack can tell a colour from its opposite exactly if the stack has at least three branes ([note](../formalisations/sm-anchor.md))
- `SMAnchor.copies_have_the_features`: If a set of strings has the features of `FeaturesOfOurWorld`, then one or more copies of it on the same stacks have them too ([note](../formalisations/sm-anchor.md))
- `SMAnchor.families_are_the_smallest_matter_iff`: Of all sets of stacks with the features of `FeaturesOfOurWorld` and with at least `K` families of quarks, where `K` is one, two or three, those with the fewest matter fields are exactly those whose matter is `K` families of the Standard Model or of its mirror image, with all charges ([note](../formalisations/sm-anchor.md))
- `SMAnchor.three_families_are_the_smallest_matter_iff`: Take all sets of stacks in which strings between the stacks are the only matter, one Higgs field that feels light gives all charged matter its mass, there is a neutrino, everything free has a whole charge, the quarks feel a force that tells a colour from its opposite, their mixing can tell matter from antimatter, and the weak force has no anomaly. The sets with the fewest matter fields are exactly those whose matter is three families of the Standard Model or of its mirror image, with all charges, and nothing else ([note](../formalisations/sm-anchor.md))
- `SMAnchor.whole_families_are_the_smallest_iff`: For a whole number `K ≥ 1`, `K` whole families are the smallest matter with the features of `FeaturesOfOurWorld` and at least `K` families of quarks exactly if `K` is at most three ([note](../formalisations/sm-anchor.md))
- `SMAnchor.matter_with_neutrino_masses_iff`: Of all sets of stacks with the features of `FeaturesOfOurWorld` in which the mixing of the quarks can tell matter from antimatter and couplings of the Higgs field with neutrinos and their partners can give a mass to at least `r` neutrinos, where `r` is at most three, those with the fewest matter fields are exactly those whose matter is three families of the Standard Model or of its mirror image and `r` strings that feel none of the forces ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_neutrino_has_no_mass`: In the smallest matter with the features of `FeaturesOfOurWorld`, with a mixing of the quarks that can tell matter from antimatter and with a mass for at least two neutrinos from couplings of the Higgs field with neutrinos and their partners, there are three neutrinos, and a combination of them gets no mass from these couplings, whatever their strengths are ([note](../formalisations/sm-anchor.md))
- `SMAnchor.each_feature_is_needed`: If one of these six demands of `FeaturesOfOurWorld` is left out, fewer than 45 matter fields are enough for three families of quarks: 24 without the masses from the Higgs field, 39 without whole charges, 40 without a neutrino, 30 with two colours, 39 if the weak force may have an anomaly together with light, and 43 if the number of doublets may be odd ([note](../formalisations/sm-anchor.md))
- `SMAnchor.smallest_matter_with_dark_matter_iff`: Of all sets of stacks with the features of `FeaturesOfOurWorld` in which the mixing of the quarks can tell matter from antimatter and in which there is dark matter beside at least two neutrinos with a mass, in the sense of `DarkMatterBesideNeutrinos`, those with the fewest matter fields are exactly those whose matter is three families of the Standard Model or of its mirror image and three strings that feel none of the forces ([note](../formalisations/sm-anchor.md))
- `SMAnchor.one_neutrino_has_no_mass_beside_dark_matter`: In the smallest matter of `smallest_matter_with_dark_matter_iff` there are three neutrinos and three strings that feel nothing, and as long as one of these three has no coupling with the Higgs field, a combination of the neutrinos gets no mass from these couplings, whatever the strengths of the others are ([note](../formalisations/sm-anchor.md))
- `SMAnchor.least_numbers_of_a_world`: Let strings between stacks of branes be the only matter, and let all Higgs fields end on one and the same stack. Then a world with a few plain facts of ours has at least twelve force carriers and two Higgs components, and at least `45` matter fields unless that stack holds four or more branes ([note](../formalisations/sm-anchor.md))
- `SMAnchor.smallest_world_iff`: Let strings between stacks of branes be the only matter, let all Higgs fields end on one and the same stack, and let a matter field count no more than a force carrier. Then the smallest world with a few plain facts of ours is the Standard Model with three families, one Higgs field and one light, or its mirror image ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hot_universe_count_iff`: Let strings between stacks of branes be the only matter, and let all Higgs fields end on one and the same stack. Then a world with a few plain facts of ours has at least `106.75` particle states in the count that cosmology uses for the hot early universe, and only the Standard Model with three families, one Higgs field and one light, or its mirror image, has so few ([note](../formalisations/sm-anchor.md))
- `SMAnchor.from_six_dimensions_only_mirror_matter`: From six dimensions on the charges of quarks and leptons cancel, if no further fields help, only if all matter that feels one of the forces is its own mirror image, whatever the hypercharges are ([note](../formalisations/sm-anchor.md))
- `SMAnchor.dimensions_where_charges_cancel`: In which even numbers of dimensions the charges of quarks and leptons cancel if no further fields help, and for which numbers of copies ([note](../formalisations/sm-anchor.md))
- `SMAnchor.families_fit_only_four_dimensions`: If no further fields help, the charges of whole families of quarks and leptons cancel in no even number of dimensions other than four, whichever handedness each of the five kinds has, and in four dimensions exactly if all five kinds have the same handedness ([note](../formalisations/sm-anchor.md))
- `SMAnchor.hypercharge_alone_wants_four_dimensions`: With hypercharge alone one family of quarks and leptons cancels in four dimensions only, if all its particles have the same handedness and no further fields help ([note](../formalisations/sm-anchor.md))
- `SMAnchor.sizes_of_charge_in_many_dimensions`: The more dimensions there are, the more different sizes of charge are needed: for one force of the kind of hypercharge and gravity in `4 * k` dimensions at least `k + 2`, unless the charged matter is its own mirror image or further fields help ([note](../formalisations/sm-anchor.md))

#### `SelectionLemma`: The selection lemma

- `SelectionLemma.length_le`: The selection lemma, sharp form ([note](../formalisations/alpoge-rh.md))
- `SelectionLemma.selection`: The selection lemma ([note](../formalisations/alpoge-rh.md))

#### `ShellSchur`: Shell–interior coupling: Schur-type positivity and its finite chain

- `ShellSchur.nonneg_of_coupling`: Coupling bound ⇒ nonnegativity
- `ShellSchur.margin_of_coupling`: Coupling bound with margin
- `ShellSchur.chain_nonneg`: Finite chain of shells

#### `SiegelFour`: Siegel's formula for four squares: the points on the sphere are the volume times the local densities

- `SiegelFour.localCount_eq_card`: The local count in `(ℤ/q)⁴`
- `SiegelFour.localCount_succ`: The counts stabilise (Hensel)
- `SiegelFour.tendsto_delta`: `δ_p(n)` is the limit
- `SiegelFour.delta_odd`: The density at an odd prime
- `SiegelFour.delta_two`: The density at `2`
- `SiegelFour.siegel`: Siegel's formula for four squares

#### `SimpleCont`: Continuation for simplicity

- `WeilForm.first_degeneracy_036`: Simplicity route, with its start discharged ([note](../formalisations/weil-positivity.md))
- `WeilForm.not_simple_iff_secular`: The exact secular characterisation ([note](../formalisations/weil-positivity.md))

#### `SlopeFrame`: The frame inequality for slopes

- `SlopeFrame.frame_inequality`: The frame inequality ([note](../formalisations/alpoge-rh.md))

#### `SlopeIndex`: The slope of a hermitian `O_K`-lattice moves by an index

- `KLattice.slope_withLattice_eq`: The slope and the index ([note](../formalisations/alpoge-rh.md))
- `KLattice.slope_rescale_withLattice_eq`: The slope and the index in the archive's units ([note](../formalisations/alpoge-rh.md))

#### `SourceCore`: The realisation core of the second local theorem: key presentations, conversion, iteration (L6 N8, C4)

- `SourceCore.ordGe_of_gInt`: Graded-integral polynomials are integral ([note](../formalisations/alpoge-rh.md))
- `SourceCore.keyPres_unscaled`: Unscaled polynomials are key-presentable of degree `0` ([note](../formalisations/alpoge-rh.md))
- `SourceCore.keyPresSpan_mul`: `keyPresSpan` is closed under products ([note](../formalisations/alpoge-rh.md))
- `SourceCore.iterate`: The iteration lemma ([note](../formalisations/alpoge-rh.md))
- `SourceCore.keyprod_gInt`: The key product is graded-integral and on the tops ([note](../formalisations/alpoge-rh.md))
- `SourceCore.realise_core`: The realisation core ([note](../formalisations/alpoge-rh.md))

#### `SourceKeys`: The source keys of the second local theorem: Frobenius alignment, keys and the localiser (L6 N8, C1–C3)

- `SourceKeys.ad_one_Tp`: `Φ_1` fixes `Tp` ([note](../formalisations/alpoge-rh.md))
- `SourceKeys.locPoly_offPlane`: The localiser vanishes off the plane ([note](../formalisations/alpoge-rh.md))

#### `SourceMuMaxTw`: The maximal slope of the source of the forms

- `HermForms.slopeLe_source`: (SM1) **`μ_max` of the source of the forms** (the twin of `muArch_source_ge`) ([note](../formalisations/alpoge-rh.md))

#### `SourceOneSided`: The one-sided side of the second local theorem: interfaces, budgets, labels, other rows (L6 N8, C5)

- `SourceOneSided.GapZeroKeyed`: Interface `GapZeroKeyed` ([note](../formalisations/alpoge-rh.md))
- `SourceOneSided.DetDiv`: Interface `DetDiv` ([note](../formalisations/alpoge-rh.md))
- `SourceOneSided.budgetDet`: `Dv_j = ∏_{x ∈ late j} rowDet(j, x)^{m₁}·prevFrameDet(j)^{m₂}` ([note](../formalisations/alpoge-rh.md))
- `SourceOneSided.label_keyPres`: Labels ([note](../formalisations/alpoge-rh.md))
- `SourceOneSided.otherDeg_le`: Other-row degree bound ([note](../formalisations/alpoge-rh.md))

#### `SquaresCongruences`: Congruences for sums of squares and the binary forms of class number one

- `SquaresCongruences.odd_sigma_iff`: `σ(m)` is odd exactly when the odd number `m` is a square
- `SquaresCongruences.three_dvd_sigma`: `σ(n) ≡ 0 (mod 3)` for `n ≡ 2 (mod 3)`
- `SquaresCongruences.nine_dvd_sigma_three`: `σ₃(n) ≡ 0 (mod 9)` for `n ≡ 2 (mod 3)`
- `SquaresCongruences.seven_dvd_sigma_three`: `σ₃(n) ≡ 0 (mod 7)` for `n ≡ 3, 5, 6 (mod 7)`
- `SquaresCongruences.sigma4_two_pow_mul`: `σ*(2^a m) = σ(m)` or `3σ(m)`
- `SquaresCongruences.hex_modEq`: The hexagonal lattice modulo `3`
- `SquaresCongruences.seven_modEq`: `x² + xy + 2y²` modulo `7`
- `SquaresCongruences.two_modEq`: `x² + y²` modulo `4`
- `SquaresCongruences.r8_modEq`: `r₈(n) ≡ 2r₄(n) (mod 64)`
- `SquaresCongruences.r4_mod_sixteen`: `r₄(2^a m) ≡ 8 (mod 16)` exactly when the odd number `m` is a square
- `SquaresCongruences.r4_three_mul_add_two`: `r₄(3k + 2) ≡ 0 (mod 24)`
- `SquaresCongruences.r8_mod_seven`: `r₈(n) ≡ 0 (mod 112)` for `n ≡ 3, 5, 6 (mod 7)`

#### `StripConv`: (a) on the critical strip, and an `L²` route to it

- `WeilForm.rh_of_relgap`: RH from a relative spectral gap

#### `StructureD`: Theorem D, formal

- `WeilForm.chain_top_zeros`: Theorem D, zeros on the cross ([note](../formalisations/weil-positivity.md))
- `WeilForm.theoremD`: Theorem D, formal ([note](../formalisations/weil-positivity.md))
- `WeilForm.rh_of_hypConv_top`: The RH chain with simplicity removed ([note](../formalisations/weil-positivity.md))

#### `SwapRealize`: The swap realisation, proved

- `WeilForm.zeros_real_or_imag'`: Zeros of a simple ground state lie on `ℝ ∪ iℝ` ([note](../formalisations/weil-positivity.md))
- `WeilForm.rh_of_eventually_simple`: RH from (a) and eventual simplicity ([note](../formalisations/weil-positivity.md))

#### `SymbolData`: Twisted degrees, segment symbol spaces, symbols and one-sided elements

- `SymbolData.valS_zero`: `val_S 0 = ⊤` ([note](../formalisations/alpoge-rh.md))
- `SymbolData.topS_zero`: `top_S 0 = ⊥` ([note](../formalisations/alpoge-rh.md))
- `SymbolData.sum_piDeg`: The total `ϖ`-degree is `nd` ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.cPrime`: N8's source margin ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.mStar`: N8's realisation gap ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.half_B_le_thrStar`: The starred threshold is at least `B/2` ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.segPush_X`: The push on a generator ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.symGen`: The symbol generators ([note](../formalisations/alpoge-rh.md))
- `LocalOrbit.FrameSys.isOneSided_zero`: `0` is a one-sided element ([note](../formalisations/alpoge-rh.md))

#### `TheoremC`: Theorem C, formal, in `H²` generality

- `WeilForm.simple_iff_no_flat`: The corollary, formal in `H²` form: the ground state is simple iff no nonzero ground-space element is `H²`-flat at the edges ([note](../formalisations/weil-positivity.md))
- `WeilForm.simple_not_flat`: A simple ground state is never edge-flat ([note](../formalisations/weil-positivity.md))

#### `ThetaChain`: Hecke characters, theta kernels and the theta chain

- `ThetaChain.detShift_wt_succ`: Sanity ([note](../formalisations/alpoge-rh.md))
- `ThetaChain.instMulActionDecoF`: The action on the points is a group action ([note](../formalisations/alpoge-rh.md))
- `ThetaChain.Chain.comp_zero`: Sanity ([note](../formalisations/alpoge-rh.md))
- `ThetaChain.Chain.lift_add`: Sanity ([note](../formalisations/alpoge-rh.md))
- `ThetaChain.Data.comp_zero_inp`: Sanity ([note](../formalisations/alpoge-rh.md))
- `ThetaChain.Top.col_of_isEmpty`: Sanity ([note](../formalisations/alpoge-rh.md))
- `ThetaChain.opU_zero`: Sanity ([note](../formalisations/alpoge-rh.md))

#### `ThetaCompare`: The standard theta space is a line, and the comparison `θ = c·Θ_g`

- `ThetaCompare.eq_smul_F0c`: The standard theta space is the line `ℂ·F0` ([note](../formalisations/alpoge-rh.md))
- `ThetaCompare.theta_compare`: The per-prime comparison ([note](../formalisations/alpoge-rh.md))
- `ThetaCompare.thMoved_mem_Th`: The moved theta lies in `Th(La(N, N′))` ([note](../formalisations/alpoge-rh.md))

#### `ThetaGauss`: The Gaussian factorisation of the theta at an inert prime: `θ = c₀·exp(−Ψ)·U`

- `ThetaGauss.norm_coeff_pow_four_le`: The diagonal trick ([note](../formalisations/alpoge-rh.md))
- `ThetaGauss.theta_gauss`: D1b's Gaussian factorisation ([note](../formalisations/alpoge-rh.md))
- `ThetaGauss.theta_gauss'`: `theta_gauss` for the Frobenius lift `UnramFrobLift.frobUnram` ([note](../formalisations/alpoge-rh.md))

#### `ThetaHeis`: The Heisenberg algebra of the theta functions and the injectivity identity

- `ThetaHeis.Iop_mem_Th`: `Iop` maps `Th(Λ₁)` to `Th(Λ₂)` ([note](../formalisations/alpoge-rh.md))
- `ThetaHeis.Iop_Iop_eq_smul`: The injectivity identity ([note](../formalisations/alpoge-rh.md))
- `ThetaHeis.comp_mem_Th`: Transport of theta spaces ([note](../formalisations/alpoge-rh.md))
- `ThetaHeis.Iop_eq_finsum`: The representatives of `Iop` do not matter ([note](../formalisations/alpoge-rh.md))
- `ThetaHeis.Iop_comp`: `Iop` commutes with an `H`-isometry ([note](../formalisations/alpoge-rh.md))

#### `ThetaNorm`: The normalisation of the base theta

- `ThetaNorm.th0_zero`: `th0(0) = 1` for a pin with `Pin.Ok`. ([note](../formalisations/alpoge-rh.md))
- `ThetaNorm.F0_zero`: `F0(0) = 1` for a pin with `Pin.Ok` (spec-3 §2, as in the archive's `ProductThetaMem`). ([note](../formalisations/alpoge-rh.md))
- `ThetaNorm.sgStar_zero`: Sanity ([note](../formalisations/alpoge-rh.md))

#### `ThetaVol`: The local volumes of the theta kernels (spec-3 §1)

- `ThetaVol.volN_pos`: The volume is positive ([note](../formalisations/alpoge-rh.md))
- `ThetaVol.XiFull.scale`: Sanity ([note](../formalisations/alpoge-rh.md))

#### `TorsTransl`: Every prime-to-`ℓ` torsion translate is an integral unit

- `TorsTransl.isInt_translate'`: Every prime-to-`ℓ` torsion translate is an integral unit ([note](../formalisations/alpoge-rh.md))

#### `TraceSlope`: The trace bound for the slope of a hermitian `O_K`-lattice, and duality

- `KLattice.slopeArch_pseudo`: The archive slope of a pseudo-basis lattice ([note](../formalisations/alpoge-rh.md))
- `KLattice.slopeArch_ge_of_span`: The trace bound ([note](../formalisations/alpoge-rh.md))
- `KLattice.slopeArch_dual`: Duality ([note](../formalisations/alpoge-rh.md))
- `KLattice.slopeArch_le_of_dual_span`: The dual trace bound ([note](../formalisations/alpoge-rh.md))

#### `TwinLandau`: The Landau argument for twin forms, for any zero family

- `TwinLandau.Q_ge_of_rates`: The converse bound with a rate per pole

#### `TwistPair`: The twisted Petersson pairing is integral

- `HermForms.pair_mem_one`: Pair: the `c`-twisted pairing of `Δ_Y` with `Δ_{Y^#}` is integral ([note](../formalisations/alpoge-rh.md))
- `HermForms.pow_smul_mem_DeltaN_of_le`: Sub: shrinking the lattice ([note](../formalisations/alpoge-rh.md))
- `HermForms.petTw_mem_of_Mint`: Theorem B: the twisted Petersson form is integral up to `m^{2n·negW λ}` on integral forms ([note](../formalisations/alpoge-rh.md))

#### `TwistSlope`: The maximal slope from an integral twisted pairing

- `KLattice.slopeLe_of_twPair`: (TS10) **Theorem A, the maximal slope from an integral twisted pairing** ([note](../formalisations/alpoge-rh.md))

#### `TwistWeights`: The generic translate and the twisted exponents (H1 of T3)

- `TwistWeights.twistSub_eq_comp`: The factorisation ([note](../formalisations/alpoge-rh.md))
- `TwistWeights.twistExps_eq`: (H1, equality; domains) ([note](../formalisations/alpoge-rh.md))
- `TwistWeights.le_valS_iff`: `θ ≤ val_S F` ([note](../formalisations/alpoge-rh.md))
- `TwistWeights.topS_le_iff`: `top_S F ≤ M` ([note](../formalisations/alpoge-rh.md))

#### `TwistedDegree`: Frobenius-twisted column states (T9f)

- `TwistedDegree.twCol_deg`: (deg) ([note](../formalisations/alpoge-rh.md))
- `TwistedDegree.twCol_int`: (int) ([note](../formalisations/alpoge-rh.md))
- `TwistedDegree.twCol_ord`: (ord) ([note](../formalisations/alpoge-rh.md))
- `TwistedDegree.JoinCond.colCond`: A plane-dominant joined path satisfies the column conditions ([note](../formalisations/alpoge-rh.md))
- `TwistedDegree.colK_plane`: The plane column state with a plane box ([note](../formalisations/alpoge-rh.md))
- `TwistedDegree.colK_plane_const`: The plane column state without a plane box ([note](../formalisations/alpoge-rh.md))
- `TwistedDegree.twCol_cong`: (cong) ([note](../formalisations/alpoge-rh.md))

#### `TwoLetter`: The two-letter identification (Annex I's I4)

- `TwoLetter.eq_zero_of_beta`: The flat model is injective on polynomials harmonic at every position ([note](../formalisations/alpoge-rh.md))

#### `TwoVariableZeta`: The two-variable zeta function of Lagarias and Rains

- `TwoVariableZeta.functional_equation`: The functional equation
- `TwoVariableZeta.differentiableAt`: `Z(w, ·)` is holomorphic away from its poles `s = 0` and `s = w`.
- `TwoVariableZeta.hasMellin`: On `Re s > w`, `2Z(w, s)` is the Mellin transform
- `TwoVariableZeta.Z_one`: At `w = 1`, `Z` is the completed Riemann zeta function
- `TwoVariableZeta.Z_four`: At `w = 4`, `Z` is the zeta function of `ℙ¹` over `ℤ` with its Euler factor at `2` changed

#### `TwoVariableZetaEight`: The two-variable zeta function at `w = 8`: Jacobi's eight squares, and zeros off the line

- `TwoVariableZetaEight.LSeries_f8`: `Σ f₈(n) n^{−z} = (1 − 2^{1−z} + 2^{4−2z}) ζ(z) ζ(z − 3)`
- `TwoVariableZetaEight.Z_eight`: At `w = 8`, `Z` is a product of two zeta functions with the Euler factor at `2` changed
- `TwoVariableZetaEight.Z_eight_eq`: `Z(8, 2z) = c₈(z)·ζ̂(z)ζ̂(z − 3)` off `z = 0, 1, 3, 4`
- `TwoVariableZetaEight.exists_zero_re_ne_four`: The Riemann hypothesis fails for `Z(8, ·)`, whatever the truth of RH

#### `TwoVariableZetaPurity`: The two-variable zeta function at `w = 4` is the zeta function of `ℙ¹`, and it has zeros off its line

- `TwoVariableZetaPurity.Z_four_eq`: `Z(4, 2z) = c(z)·ζ̂(z)ζ̂(z − 1)` off `z = 0, 1, 2`
- `TwoVariableZetaPurity.Z_four_zP1`: Every zero of `ℙ¹` doubled is a zero of `Z(4, ·)`
- `TwoVariableZetaPurity.exists_zero_re_ne_two`: The Riemann hypothesis fails for `Z(4, ·)`, whatever the truth of RH

#### `TwoVariableZetaTwo`: The two-variable zeta function at `w = 2` is the completed Dedekind zeta function of `ℚ(i)`

- `TwoVariableZetaTwo.Z_two`: At `w = 2`, `Z` is the completed Dedekind zeta function of `ℚ(i)`
- `TwoVariableZetaTwo.Z_two_eq`: `Z(2, 2z) = 2^z ζ̂(z)Λ(z, χ₋₄)` off `z = 0, 1`
- `TwoVariableZetaTwo.Z_two_eq_zero_iff`: In the strip `0 < Re s < 2`, `Z(2, s) = 0` exactly when `ζ(s/2) = 0` or `L(s/2, χ₋₄) = 0`
- `TwoVariableZetaTwo.rh_two_iff`: The Riemann hypothesis for `Z(2, ·)` on its line `Re s = 1` is RH for `ζ` and GRH for `χ₋₄` ([note](../formalisations/weil-positivity.md))
- `TwoVariableZetaTwo.rh_two_iff_QK_twins`: …and so it is Weil's twin criterion for `ζ_{ℚ(i)}` ([note](../formalisations/weil-positivity.md))

#### `Unconditional`: Saturation without RH: verified zeros, a zero-counting bound, and monotonicity

- `WeilForm.pinned_unconditional_zero`: Pinning without RH, as a zero of `ĝ` ([note](../formalisations/weil-positivity.md))

#### `Uniqueness`: The ground-state space, and when the ground state is unique

- `WeilForm.groundState_unique_of_gap`: Uniqueness up to sign, gap form ([note](../formalisations/weil-positivity.md))

#### `UnramFrobLift`: A Frobenius lift on `K^ur`

- `UnramFrobLift.unramFrob`: A Frobenius lift on `K^ur` exists ([note](../formalisations/alpoge-rh.md))
- `UnramFrobLift.isHerm_be_cm'`: The hermitian property of `be` for the CM curve, without the Frobenius input ([note](../formalisations/alpoge-rh.md))
- `UnramFrobLift.be_classification_cm_omega'`: The classification for the CM curve, without the Frobenius input ([note](../formalisations/alpoge-rh.md))

#### `V3Asm`: Quadrature of `∫₀¹ wψ(30s) jₙ(15λs) jₘ(15λs) ds`, `λ = log 3`, against the `L = 1/2` piecewise model

- `V3Asm.I3_err`

#### `V3Bessel`: Polynomial enclosure of `jₙ(15 λ s)` on `s ∈ [0,1]`, `λ = log 3`

- `V3Bessel.jP_sX`
- `V3Bessel.jP_lip`: `|jP n x − jP n y| ≤ (2n X₀^{n−1} + 2X₀ⁿ)/(2^{n+1} n!) · |x − y|` for `x, y ∈ [0, X₀]`.

#### `V3Enc`: The entries `C3` enclosed at `λ = log 3`: every `|C3(2i+par, 2j+par) − ĉᵢⱼ| ≤ 3·10⁻⁹`, `i, j < 28`

- `V3Fin.c3Enc_even`
- `V3Fin.c3Enc_odd`

#### `V3FinA`: The entry theorem at `λ = log 3`: a passing rational check gives `|C3 n m − c| ≤ εc`

- `V3Fin.entry3`

#### `V3Gen`: Weil positivity on `V'` for every `C¹` test function, at every support `L ≤ log 3 / 2`

- `V3Gen.tendsto_weilQg_sc`: The rescaled form is continuous
- `V3Gen.coer_vprime`: Weil positivity on `V'` at every support `L ≤ log 3 / 2`, with a coercivity constant
- `V3Gen.pos_vprime`: Strict positivity on `V'`

#### `V3Log`: Rational bounds on `log 3` to twenty digits

- `V3Log.log_three_mem`

#### `V3Main`: Weil positivity on Connes–Consani's subspace `V'` at support `log 3 / 2`, on rescaled Legendre mode sums

- `V3Main.even_sector`: Even sector
- `V3Main.odd_sector`: Odd sector
- `V3Main.vprime_hx`: Weil positivity on `V'` at support `log 3 / 2`

#### `V3Pole`: Connes–Consani's subspace `V'` in mode coefficients, and the pole vector at `λ = log 3`

- `V3Pole.pole_mode_gen`
- `V3Pole.pole3_enc`

#### `V3Scale`: Rescaling `[−1/2, 1/2]` to `[−L*, L*]`, `L* = log 3 / 2`

- `V3Scale.weilQg_sc`: The Weil form at support `log 3 / 2` of a rescaled mode sum

#### `V3Zhu`: Zhu's reduction at support `log 3 / 2`, and the sector theorem on Connes–Consani's subspace

- `V3Zhu.QF3_ge`: Zhu's reduction at support `log 3 / 2`
- `V3Zhu.sector_margin3`: Sector theorem at support `log 3 / 2`

#### `VinoRec`: Vinogradov's mean value theorem, step I.3b: bad count and the one-step inequality

- `VinoRec.vmvt_weak`: Vinogradov's mean value theorem (weak classical form)

#### `WeilArch`: Zhu's Lemma 2.5: the archimedean term in frequency form (`ArchBridge`)

- `WeilArch.kerD`: Kernel identity
- `WeilArch.archBridge`: `ArchBridge` (Zhu's Lemma 2.5) proved
- `WeilArch.L05_even`: Even sector, unconditional except for the arb head certificate

#### `WeilCert`: Finite-mode certificate for Weil positivity (Zhu convention)

- `WeilCert.pos_of_cert`: Perturbation certificate
- `WeilCert.L05_pos`: Positive definiteness of the 24-mode even-sector Weil matrix at the corresponding L, *given* the arb enclosure.
- `WeilCert.L07_pos`: Positive definiteness of the 24-mode even-sector Weil matrix at the corresponding L, *given* the arb enclosure.
- `WeilCert.L08_pos`: Positive definiteness of the 24-mode even-sector Weil matrix at the corresponding L, *given* the arb enclosure.

#### `WeilChiB`: Theorem B for a good real character: `K(2) = √2(K₁/2 + c_a + ℓ/2)`

- `PsiOmega.theoremB`: Theorem B ([note](../formalisations/d2-density.md))

#### `WeilChiCriterion`: Weil's criterion for Dirichlet L-functions

- `PsiOmega.grh_iff_QC_subexp`: GRH for `χ` ⟺ `Q_χ/‖g‖²` has no negative part of exponential rate ([note](../formalisations/weil-positivity.md))
- `PsiOmega.QC_fails_rate`: An off-line zero makes `Q_χ` fail at an exponential rate ([note](../formalisations/weil-positivity.md))
- `PsiOmega.grh_iff_twins_chi4`: Weil's criterion for `L(s, χ₋₄)` ([note](../formalisations/weil-positivity.md))
- `PsiOmega.grh_iff_twins_chi3` ([note](../formalisations/weil-positivity.md))
- `PsiOmega.grh_iff_twins_chi8` ([note](../formalisations/weil-positivity.md))
- `PsiOmega.twins_rate_chi4`: The graded criterion for `χ₋₄` ([note](../formalisations/weil-positivity.md))
- `PsiOmega.grh_iff_QC_subexp_chi4`: GRH for `χ₋₄` ⟺ `Q_{χ₋₄}/‖g‖²` has no negative part of exponential rate ([note](../formalisations/weil-positivity.md))

#### `WeilChiDensity`: GRH(χ) gives `Q_χ ≥ 0` on every probe

- `PsiOmega.grh_iff_QC_subexp_all`: The rate form over every probe ([note](../formalisations/weil-positivity.md))

#### `WeilChiK1`: The zero sum `K₁ = Σ_ρ 1/(ρ(1 − ρ))` at `s = 1` for a good real character

- `PsiOmega.hasSum_K1`: The zero sum at `s = 1` ([note](../formalisations/d2-density.md))

#### `WeilChiPos`: `Ξ_χ` has a zero, and `K₁ > 0`, for a good real character

- `PsiOmega.K1C_pos`: `K₁ > 0` ([note](../formalisations/d2-density.md))

#### `WeilChiZ`: `Ξ_χ` with a zero at the centre

- `PsiOmega.rootNumber_eq_neg_one_pow`: The root number is `(−1)^m` ([note](../formalisations/d2-density.md))
- `PsiOmega.weil_XiZ`: Weil's explicit formula with a central zero of order `m` ([note](../formalisations/d2-density.md))

#### `WeilChiZB`: `K₁` and Theorem B with a central zero

- `PsiOmega.K1Z_eq`: `K₁` in closed form ([note](../formalisations/d2-density.md))
- `PsiOmega.K1Z_pos`: `K₁ > 0` ([note](../formalisations/d2-density.md))
- `PsiOmega.theoremBZ`: Theorem B ([note](../formalisations/d2-density.md))

#### `WeilCoer`: Coercivity on mode sums: `weilQg (1/2) h ≥ 10⁻⁸ ‖h‖²` for `h = Σ xᵢT_{2i} + Σ yᵢT_{2i+1}`

- `WeilCoer.normSq_hx`
- `WeilCoer.coer_hx`

#### `WeilConst`: Rigorous enclosures of `β*` and of the pole values `pₙ` (kernel-checked over `ℚ`)

- `WeilConst.beta_enc_even`
- `WeilConst.beta_enc_odd`
- `WeilConst.pole_enc_even`
- `WeilConst.pole_enc_odd`
- `WeilConst.L05_even`
- `WeilConst.L05_odd`

#### `WeilCont`: Continuity of `weilQg (1/2)` under bounded pointwise convergence with a uniform interior Lipschitz bound

- `WeilCont.tendsto_weilQg`: `weilQg (1/2)` is continuous along bounded, uniformly interior-Lipschitz pointwise convergence

#### `WeilConverse`: The converse: an off-line zero makes Weil's form negative somewhere

- `WeilForm.weil_criterion_finite`: Weil's criterion, both directions, for a family with finitely many off-line zeros ([note](../formalisations/weil-positivity.md))

#### `WeilDedekind`: A twin form for `ζ_{ℚ(i)} = ζ · L(s, χ₋₄)`, with the `ζ` zeros doubled

- `Dedekind4.rh_grh_iff_QK_twins`: Weil's criterion for `ζ_{ℚ(i)}`, twin boxes ([note](../formalisations/weil-positivity.md))
- `Dedekind4.rh_grh_iff_QK_subexp`: `RH ∧ GRH(χ₋₄)` ⟺ the Dedekind twin form's defect is subexponential ([note](../formalisations/weil-positivity.md))
- `Dedekind4.rh_grh_of_member_zero`: `GRHMemberZero` gives both RH and GRH(χ₋₄) ([note](../formalisations/weil-positivity.md))
- `Dedekind4.QK_nonneg_of_member_zero`: `GRHMemberZero` forces the Dedekind twin form to be nonnegative ([note](../formalisations/weil-positivity.md))
- `Dedekind4.QC_chi4_littleO`: `Q_{χ₋₄}(twin (box 1) λ) ≥ −ε e^λ` eventually ([note](../formalisations/weil-positivity.md))
- `Dedekind4.QK_littleO`: The Dedekind twin form is `≥ −o(e^λ)` ([note](../formalisations/weil-positivity.md))

#### `WeilDischarge`: Discharging `WeilExplicit` for the library's test functions

- `WeilForm.lam_decay_uncond`: The decay of the ground energy, unconditional ([note](../formalisations/weil-positivity.md))
- `WeilForm.lamO_decay_uncond`: Rung 1, unconditional ([note](../formalisations/weil-positivity.md))
- `WeilForm.lam2_decay_uncond`: Rung 2, unconditional ([note](../formalisations/weil-positivity.md))

#### `WeilFF`: Weil's criterion over a finite field

- `WeilFF.posDef_iff`: Weil's criterion over a finite field
- `WeilFF.posDef_iff_bdd`: Positive-definite exactly when bounded
- `WeilFF.posDef_of_real`: Real Toeplitz positivity is positive-definiteness
- `WeilFF.countKernel_posDef_iff`: Weil's criterion from the point counts
- `WeilFF.norm_eq_sqrt_of_bound`: A bound in every degree is enough

#### `WeilFourier`: Fourier bridge: Legendre orthonormality, the Legendre–Fourier identity and Parseval

- `WeilFourier.sL_orth`: `∫₀¹ P̃ₘ P̃ₙ = δₘₙ/(2n+1)`.
- `WeilFourier.legT_orth`: Legendre orthonormality on `[−1/2, 1/2]`
- `WeilFourier.parseval`: Parseval / Wiener–Khinchin for cut-off functions
- `WeilFourier.LF`: Legendre–Fourier identity
- `WeilFourier.LF_sec`: Sector form of the Legendre–Fourier identity
- `WeilFourier.modeOrth`: `ModeOrth par` closed
- `WeilFourier.acorr_gen`: Wiener–Khinchin
- `WeilFourier.acorr`: `EvenBridge2.acorr` closed
- `WeilFourier.L05_even`: Even sector
- `WeilFourier.L05_odd`: Odd sector

#### `WeilGen`: `L = 1/2` positivity for general test functions

- `WeilGen.coer`: Coercivity on the test class
- `WeilGen.pos`: `L = 1/2` positivity for general test functions
- `WeilGen.coer_even`: Even corollary for the repo's `weilQ`
- `WeilGen.pos_even`

#### `WeilHead`: The head certificates, kernel-checked over ℚ

- `WeilHead.even_chk`: Kernel-checked certificate inequalities (exact rational arithmetic).
- `WeilHead.odd_chk`
- `WeilHead.evenHead_of`
- `WeilHead.oddHead_of`
- `WeilHead.L05_even`: Even sector, final
- `WeilHead.L05_odd`: Odd sector, final

#### `WeilIndexConverse`: Off-line zero quadruples force negative directions of `Q`

- `WeilForm.negIndex_eq_quadruples`: The negative index of Weil's form counts the off-line quadruples ([note](../formalisations/weil-positivity.md))

#### `WeilIndexInfinite`: Every off-line quadruple gives a negative direction of `Q`

- `WeilForm.negDirections_unbounded`: Infinitely many off-line quadruples make the negative index unbounded ([note](../formalisations/weil-positivity.md))

#### `WeilIndexZeta`: Negative directions of `Q` count off-line zeros of ζ, with no named input

- `WeilForm.finrank_le_offline_zeta`: The crude count ([note](../formalisations/weil-positivity.md))
- `WeilForm.finrank_le_quadruples_C2`: The same for a space of `C²` probes vanishing near `±a` ([note](../formalisations/weil-positivity.md))
- `WeilForm.exists_offline_of_neg_C2`: One `C²` probe with `Q < 0` exhibits an off-line zero of ζ ([note](../formalisations/weil-positivity.md))

#### `WeilLandau`: Weil's criterion for `ζ` with no finiteness hypothesis

- `WeilForm.line_of_weil_twins`: Weil's criterion, twin boxes only ([note](../formalisations/weil-positivity.md))
- `WeilForm.rh_of_weil_twins`: Weil's criterion for `ζ`, twin boxes only, no finiteness hypothesis ([note](../formalisations/weil-positivity.md))
- `WeilForm.rh_of_weil`: Weil's criterion for `ζ`, no finiteness hypothesis ([note](../formalisations/weil-positivity.md))
- `WeilForm.rh_iff_twins_subexp`: RH ⟺ the twin form's defect is subexponential ([note](../formalisations/weil-positivity.md))

#### `WeilModes`: Legendre modes: Rodrigues integration by parts, the pole identity and the decay of `T̂ₙ`

- `WeilModes.rod_ibp`: Rodrigues integration by parts
- `WeilModes.pole_mode`
- `WeilModes.pole_bridge`: `EvenBridge.pole` closed
- `WeilModes.jP_decay`: `|jₙ(x)| ≤ K/(2x)`
- `WeilModes.modeDecay`: `ModeDecay` closed
- `WeilModes.L05_even_final`: Even sector, final
- `WeilModes.L05_odd_final`: Odd sector, final

#### `WeilOdd`: Both sectors in the general Weil form `weilQg`: `weilQg (1/2) (f_even + g_odd) = QF₀ + QF₁`

- `WeilOdd.weilQg_hx`: `weilQg (1/2) (f_even + g_odd) = QF₀(x) + QF₁(y)`

#### `WeilOddPos`: Unconditional positivity at `L = 1/2` for odd probes and for mixed even + odd probes, in `weilQg`

- `WeilOdd.L05_mixed`: Mixed probes
- `WeilOdd.L05_odd_weilQg`: Odd probes, general Weil form
- `WeilOdd.L05_odd_weilQ`: Odd probes, the library's even-probe form `weilQ`

#### `WeilPlanch`: Toward closing `ModePlancherel` at L = 1/2, and the Weil form on Legendre modes

- `WeilPlanch.Psi_cont`
- `WeilPlanch.Psi_growth`
- `WeilPlanch.modePlancherel_of`
- `WeilPlanch.prime_sum_L05`: The prime sum at L = 1/2 is the single `n = 2` term
- `WeilPlanch.weilQ_eq_QF`: `weilQ = QF`
- `WeilPlanch.L05_even_weilQ`: Final even-sector theorem, concrete Weil form
- `WeilPlanch.L05_odd_QF`: Final odd-sector theorem

#### `WeilRH`: RH gives `Q ≥ 0` on every probe, and Weil's criterion for `ζ`

- `WeilForm.line_of_RH` ([note](../formalisations/weil-positivity.md))
- `WeilForm.weil_criterion_zeta`: Weil's criterion for `ζ`, both directions, no named input, no finiteness hypothesis ([note](../formalisations/weil-positivity.md))

#### `WeilRate`: The ground energy's rate of failure measures the zeros

- `WeilForm.rh_iff_lam_subexp`: RH ⟺ `λ₁` has no negative part of exponential rate ([note](../formalisations/weil-positivity.md))
- `WeilForm.lam_fails_exponentially`: If RH fails, `λ₁` fails exponentially ([note](../formalisations/weil-positivity.md))

#### `WeilTail`

- `WeilTail.block_margin`: Block theorem (fully proved)
- `WeilTail.L05Tail.reduced_margin`
- `WeilTail.L05Tail.L05_even_pos`: Full-window even-sector positivity at L = 1/2 (conditional on the named hypotheses)

#### `WeilTailB`: Unconditional tail for the L = 1/2 Legendre certificate

- `WeilTailB.jP_bound`: `|j_n(x)| ≤ (x/2)ⁿ/n!` for `x ≥ 0`.
- `WeilTailB.iP_bound`: `|i_n(x)| ≤ 2 (x/2)ⁿ/n!` for `0 ≤ x ≤ 1`.
- `WeilTailB.βs_ge`
- `WeilTailB.wψ_bound`: `|Ψ_L − β*| ≤ 55` on `[0, 30]`
- `WeilTailB.sector_margin`: Sector theorem (unconditional except the head enclosure)
- `WeilTailB.even_margin`
- `WeilTailB.odd_margin`

#### `WeilTwinGeneral`: The twin criterion for every real-rooted base and every good character

- `WeilTwinGeneral.line_of_twins_g` ([note](../formalisations/weil-positivity.md))
- `WeilTwinGeneral.rh_iff_twins_realRooted`: Weil's twin criterion with any real-rooted monotone base probe ([note](../formalisations/weil-positivity.md))
- `WeilTwinGeneral.twins_rate_realRooted`: The graded form ([note](../formalisations/weil-positivity.md))
- `WeilTwinGeneral.rh_iff_twins_concave`: Weil's twin criterion with any concave base probe ([note](../formalisations/weil-positivity.md))
- `WeilTwinGeneral.rh_iff_twins_box`: `rh_of_weil_twins` (both directions), as the box instance. ([note](../formalisations/weil-positivity.md))
- `WeilTwinGeneral.grh_iff_twins_chi7` ([note](../formalisations/weil-positivity.md))
- `WeilTwinGeneral.race_seven_half`: The race mod 7 (quadratic residues against non-residues), unconditional `Ω±(x^θ)`, `θ < ½`.
- `WeilTwinGeneral.rh_grh_iff_QKχ_twins`: The twin-box criterion for every good character ([note](../formalisations/weil-positivity.md))
- `WeilTwinGeneral.rh_grh_iff_twins_Q3`: `ζ_{ℚ(√−3)}`. ([note](../formalisations/weil-positivity.md))
- `WeilTwinGeneral.rh_grh_iff_twins_Q8`: `ζ_{ℚ(√−2)}`. ([note](../formalisations/weil-positivity.md))
- `WeilTwinGeneral.rh_grh_iff_twins_Q7`: `ζ_{ℚ(√−7)}`. ([note](../formalisations/weil-positivity.md))
- `WeilTwinGeneral.rh_grh_iff_twins_Q4`: The theorem recovered as an instance. ([note](../formalisations/weil-positivity.md))

#### `WeilZeta`: The explicit formula over Mathlib's `ζ` zeros

- `WeilForm.weilExplicit_zeta`: Weil's explicit formula over the nontrivial zeros of `ζ`, proved *paper* ([note](../formalisations/ball-rate.md))

#### `WeilZhuRed`: Zhu's reduction `Q_N ≥ R_N` at `L = 1/2`, split into proved steps and named inputs

- `WeilZhuRed.prime_coeff_L05`
- `WeilZhuRed.envelope`
- `WeilZhuRed.QF_ge_R`: Zhu's reduction (Thm 1.1) at L = 1/2, T# = 30
- `WeilZhuRed.QF_even_pos`
- `WeilZhuRed.QF_odd_pos`

#### `WengRankTwo`: Weng's rank-2 zeta function of `ℚ` satisfies the Riemann hypothesis

- `WengRankTwo.weng_eq`: The entire form
- `WengRankTwo.weng_one_sub`: The functional equation
- `WengRankTwo.wengNum_one_sub`: The numerator changes sign
- `WengRankTwo.norm_xi_lt`: The domination ([note](../formalisations/weil-positivity.md))
- `WengRankTwo.rh_wengNum`: The Riemann hypothesis for the numerator
- `WengRankTwo.rh_weng`: The Riemann hypothesis for Weng's rank-2 zeta function of `ℚ` ([note](../formalisations/weil-positivity.md))
- `WengRankTwo.differenced_real`: The differenced `Ξ`

#### `WeylCount`: Weyl dimensions as Gelfand–Tsetlin counts

- `WeylCount.dimW_eq_prod`: The Weyl dimension formula ([note](../formalisations/alpoge-rh.md))
- `WeylCount.dimW_dual`: Duality ([note](../formalisations/alpoge-rh.md))
- `WeylCount.dimW_mul_choose`: Pieri ([note](../formalisations/alpoge-rh.md))
- `WeylCount.dimW_flatW`: `dim fl(α, β) = Har_m(α, β)` ([note](../formalisations/alpoge-rh.md))
- `WeylCount.sum_har`: The `Har` sum ([note](../formalisations/alpoge-rh.md))
- `WeylCount.sum_prod_har`: The `Har` sum over the tops ([note](../formalisations/alpoge-rh.md))
- `WeylCount.pow_le_card_codim`: `q^{r(k−r)}` subspaces of codimension `r` ([note](../formalisations/alpoge-rh.md))
- `WeylCount.card_hyperplanes`: The hyperplane count ([note](../formalisations/alpoge-rh.md))

#### `WeylDimPf`: The Weyl dimension formula for `∇` (`FirstCloud.WeylDim`)

- `WeylDimPf.stdProd_linearIndependent`: The block products of standard row path polynomials are independent ([note](../formalisations/alpoge-rh.md))
- `WeylDimPf.nabla_eq_span`: `∇` is the span of the block products of standard row path polynomials ([note](../formalisations/alpoge-rh.md))
- `WeylDimPf.finrank_nabla`: The Weyl dimension formula for `∇`, block by block ([note](../formalisations/alpoge-rh.md))
- `WeylDimPf.weylDim`: The Weyl dimension formula ([note](../formalisations/alpoge-rh.md))

#### `WeylFock`: Weights, dual Weyl modules, the Fock form and the lattices `Δ_N`

- `WeylFock.hw_mem_nabla`: Sanity ([note](../formalisations/alpoge-rh.md))
- `WeylFock.DeltaOL_subset_DeltaN_std`: Sanity ([note](../formalisations/alpoge-rh.md))

#### `WeylSandwich`: The sandwich `Δ_O ⊆ ∇_O` and `p^e·∇_O ⊆ Δ_O`

- `WeylSandwich.Delta_subset_nablaInt`: `Δ_A ⊆ ∇_A` ([note](../formalisations/alpoge-rh.md))
- `WeylSandwich.pow_smul_mem_Delta`: `p^e·∇_A ⊆ Δ_A` ([note](../formalisations/alpoge-rh.md))
- `WeylSandwich.sandExp_le`: The size of the exponent, given the Fock norm of `hw_ν` ([note](../formalisations/alpoge-rh.md))
- `WeylSandwich.sandwich`: The sandwich ([note](../formalisations/alpoge-rh.md))
- `WeylSandwich.DeltaT_subset_NablaT`: `Δ_L ⊆ ∇_L` ([note](../formalisations/alpoge-rh.md))
- `WeylSandwich.pow_smul_mem_DeltaT`: `p^e·∇_L ⊆ Δ_L` ([note](../formalisations/alpoge-rh.md))
- `WeylSandwich.forms_DeltaT_subset`: The sandwich for the local forms ([note](../formalisations/alpoge-rh.md))
- `WeylSandwich.pow_smul_mem_forms`: The sandwich for the local forms ([note](../formalisations/alpoge-rh.md))

#### `WeylSpan`: Bideterminants span the dual Weyl module

- `WeylFock.bidet_mem_nabla`: `⊆` ([note](../formalisations/alpoge-rh.md))
- `WeylFock.span_bidet`: Bideterminants span the dual Weyl module ([note](../formalisations/alpoge-rh.md))

#### `WindowForm`: The prime-side window form: its algebra, its certification logic, and the counterexample mechanism

- `WindowForm.ghat_cos`: The window basis transform
- `WindowForm.ghat_pole`: The pole value
- `WindowForm.product_dd`: Products of transforms are divided differences
- `WindowForm.hasDerivAt_uA`: On the diagonal, the divided difference becomes the `A`-derivative of `u_A = A c/(s − A)`, which is `c s/(s − A)²`.
- `WindowForm.phi_u_trig`: The prime term's trigonometric reduction
- `WindowForm.basis_trig`: At the basis frequencies `ω_k = kπ/a`
- `WindowForm.posDef_of_cholesky`: A Cholesky certificate
- `WindowForm.gram_pos`: A positive-definite Gram matrix makes the form strictly positive on every nonzero combination of the basis
- `WindowForm.quadruple_sum`: The off-line quadruple.
- `WindowForm.offline_negative`: The mechanism of positivity loss

#### `WindowGRH`: The Riemann hypothesis from a windowed bound on smoothed prime sums

- `WindowGRH.rhAndGRH_of_windowBound`: The Riemann hypothesis for `ζ` and every Dirichlet `L`-function, from the frontier `WindowBound` ([note](../formalisations/alpoge-rh.md))
- `WindowGRH.riemannHypothesis_of_zetaWindowBound`: The Riemann hypothesis from the frontier for `ζ` alone ([note](../formalisations/alpoge-rh.md))

#### `XiBounds`: The order of `Ξ`, from Riemann's theta kernel

- `WeilForm.rh_of_D_and_realRooted_final`: Roadmap item 1, final form ([note](../formalisations/weil-positivity.md))

#### `XiReflection`: Reflection across vertical lines: RH as a family of inequalities for `|ξ|`, and Lagarias's positivity

- `XiReflection.xi_conj`: `ξ(s̄) = conj ξ(s)`
- `XiReflection.Xi_conj`: `Ξ(t̄) = conj Ξ(t)`
- `XiReflection.reflect_lt`: Reflection across `Re s = ½ + κ`
- `XiReflection.reflect_one`: Across `Re s = 1`, with no hypothesis
- `XiReflection.reflect_xi`: Reflection across `Re s = c`
- `XiReflection.reflect_xi_one`: Across `Re s = 1`, with no hypothesis ([note](../formalisations/weil-positivity.md))
- `XiReflection.abs_im_le_of_reflect`: The reflection inequality across `Re s = ½ + κ` confines the zeros to `|Re ρ − ½| ≤ κ` ([note](../formalisations/weil-positivity.md))
- `XiReflection.rh_iff_reflect`: RH is the reflection inequality across every line `Re s = ½ + κ`, `κ > 0` ([note](../formalisations/weil-positivity.md))
- `XiReflection.rh_iff_reflect_xi`: RH is the reflection inequality across every line `Re s = c > ½` ([note](../formalisations/weil-positivity.md))
- `XiReflection.rh_iff_monotone`: Monotonicity ([note](../formalisations/weil-positivity.md))
- `XiReflection.rh_iff_logDeriv_pos`: Positivity ([note](../formalisations/weil-positivity.md))

#### `XiReflectionBand`: The library's zero-free band, as reflection inequalities for `|ξ|`

- `XiReflectionBand.reflect_band`: The band as reflection, in `Ξ`
- `XiReflectionBand.reflect_xi_band`: The band as reflection, in `ξ` ([note](../formalisations/weil-positivity.md))

#### `ZerosDense`: The zeros of `ζ` are denser than any linear rate

- `ZerosDense.not_linear`: The zeros of `ζ` are not `O(T)`

#### `ZerosInfinite`: `ζ` has infinitely many nontrivial zeros

- `ZerosInfinite.infinite_ZIdx`: `ζ` has infinitely many nontrivial zeros

#### `ZetaBalance`: The balance identity

- `ZetaBalance.Setting.balance`: Lemma B, the balance identity ([note](../formalisations/alpoge-rh.md))

#### `ZetaFrame`: From lattices to the inert-prime gap

- `ZetaBalance.riemannHypothesis_of_zetaLatticeBound`: The Riemann hypothesis from lattice data on windows ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.rhAndGRH_of_latticeBound`: The Riemann hypothesis for `ζ` and every Dirichlet `L`-function from lattice data on windows ([note](../formalisations/alpoge-rh.md))

#### `ZetaGap`: From the inert-prime gap to the Riemann hypothesis for `ζ` and every Dirichlet `L`-function

- `ZetaBalance.BalanceData.cyclicG_le`: Theorem Z ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.BalanceData.zeta_le`: Theorem Z for `ζ` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.riemannHypothesis_of_zetaBalanceBound`: The Riemann hypothesis from balance data on windows ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.rhAndGRH_of_balanceBound`: The Riemann hypothesis for `ζ` and every Dirichlet `L`-function from balance data on windows ([note](../formalisations/alpoge-rh.md))

#### `ZetaInputs`: Discharging the remaining classical inputs over the zeros of `ζ`

- `WeilForm.pinned_zeta`: The pinning theorem over the zeros of `ζ` ([note](../formalisations/weil-positivity.md))

### `lib/pnt`

#### `AlmostAllArch`: Primes in almost all short intervals, part 1: the explicit formula at one point

- `AlmostAll.arch_far`: The archimedean term far from `0`

#### `AlmostAllMean`: Primes in almost all short intervals, part 2: the zero sum in mean square

- `AlmostAll.head_mean_square`: The head in mean square

#### `AlmostAllPrimes`: Primes in almost all short intervals, part 3: the exceptional set

- `AlmostAll.almost_all_of_density`: Primes in almost all short intervals, from a density estimate ([note](../formalisations/zeta-density.md))
- `AlmostAll.almost_all_short_primes`: Primes in almost all short intervals for every `θ > 1/6` ([note](../formalisations/zeta-density.md))

#### `AuxPrimes`: The auxiliary primes (T) from the short-interval input

- `ZetaBalance.exists_prime_norm_window`: Primes of the shape of (T) in a dyadic window ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.exists_prime_arithT`: The auxiliary primes of a design ([note](../formalisations/alpoge-rh.md))

#### `BallUpperEta`: The alternating vector at the low zeros, and the rate from above

- `BallUpperEta.dpoly_xa_le`: The low zeros ([note](../formalisations/ball-rate.md))
- `BallUpperEta.rate_upper_rh`: The upper bound `λ_N ≤ 67(1 + log N)/N` ([note](../formalisations/ball-rate.md))
- `BallUpperEta.rate_upper`: `λ_N ≪ log N/N`, unconditionally ([note](../formalisations/ball-rate.md))

#### `BohrKV`: The Korobov–Vinogradov region as a shell around the Bohr sphere

- `BohrKV.shell_of_KV`: The Korobov–Vinogradov region is a shell at each height

#### `ChainField`: The coefficient field of the explicit chain

- `ThetaChain.Hecke.coe_restrict`: The restriction keeps the values ([note](../formalisations/alpoge-rh.md))
- `ThetaChain.Data.jetsRat_iff`: `JetsRat` is rationality of the jets of every first `m` steps ([note](../formalisations/alpoge-rh.md))
- `ThetaChain.Top.jetsRat_iff`: `Top.JetsRat` is rationality of the top's jets ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.muC_spec`: `μ^ℂ_{0,j}` is a lift character ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.muC_of_le`: From `j = m` on the characters repeat ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.genB_spec`: The generator generates `𝔟^h` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.gτC_pow`: `g_p^h = τ_p(a)⁻¹` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.psi0_mem`: The residue character takes values in `F` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.sqrt_mem`: `√q_P ∈ F` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.subset_chainField`: Under `KOk` the field contains the generators ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.kOk_of`: `KOk` from the two infinite families ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.isLift_muK`: Under `KOk`, `μ_{0,j}` is a lift character over `K` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.coe_gτK`: Under `KOk` the coordinate generators in the field are the `g_p` ([note](../formalisations/alpoge-rh.md))

#### `ChiPNT`: `ψ(x, χ) = O(x^{11/12+η})` for every Dirichlet character `χ ≠ 1`

- `ChiPNT.sum_le_uniform_of`: Sums of the coefficients of `−F′/F`, with explicit constants
- `ChiPNT.sum_le_uniform`: Sums of the coefficients of `−F′/F`, with their constants
- `ChiPNT.sum_isBigO_of_zeroFree`: Sums of the coefficients of `−F′/F` in a zero-free half-plane
- `ChiPNT.psiChi_isBigO_of_zeroFree`: `ψ(x, χ)` in a zero-free half-plane
- `ChiPNT.psiChi_isBigO_eleven_twelfths`: `ψ(x, χ) = O(x^{11/12+η})`

#### `ChiUniform`: Bounds for Dirichlet L-functions, uniform in the modulus

- `ChiUniform.LFunction_ctr_inv_le`: `‖L(3/2 + it, χ)‖⁻¹ ≤ ζ(3/2)`, from `1/L(s, χ) = Σ χ(n)μ(n)n^{−s}` (a step of `psiChi_le_uniform_of`).
- `ChiUniform.logDeriv_LFunction_right`: `‖L′/L(s, χ)‖ ≤ −ζ′/ζ(3/2)` on `Re s ≥ 3/2` (a step of `psiChi_le_uniform_of`).
- `ChiUniform.psiChi_le_uniform_of`: `ψ(x, χ)` uniformly in the modulus, from the constants of `sum_le_uniform`
- `ChiUniform.psiChi_le_uniform`: `ψ(x, χ)` uniformly in the modulus ([note](../formalisations/d2-density.md))

#### `ClassNumberBound`: Gauss's class number problem, with an explicit bound

- `ClassNumberBound.abs_discr_le`: Gauss's class number problem, with an explicit bound

#### `ClassNumberOne`: Gauss's class number one problem: the nine imaginary quadratic fields (Baker, Heegner, Stark)

- `ClassNumberOne.heegner_or_good`: The finite search ([note](../formalisations/class-number-one.md))
- `ClassNumberOne.discr_of_classNumber_eq_one`: Only the nine ([note](../formalisations/class-number-one.md))
- `ClassNumberOne.classNumber_eq_one_of_discr`: The nine fields have class number one ([note](../formalisations/class-number-one.md))
- `ClassNumberOne.classNumber_eq_one_iff`: Gauss's class number one problem ([note](../formalisations/class-number-one.md))

#### `ClassNumberSharp`: Class numbers of quadratic fields with explicit constants, and class number one below `2.5·10⁷`

- `ClassNumberSharp.classNumber_ge_sharp`: The class number of an imaginary quadratic field, from below, with explicit constants
- `ClassNumberSharp.classNumber_le_sharp`: The class number of an imaginary quadratic field, from above, with explicit constants
- `ClassNumberSharp.regulator_mul_classNumber_ge_sharp`: The class number and regulator of a real quadratic field, from below, with explicit constants
- `ClassNumberSharp.regulator_mul_classNumber_le_sharp`: The class number and regulator of a real quadratic field, from above, with explicit constants
- `ClassNumberSharp.classNumber_ge_85`: `h_K ≥ √|D_K|/(85(52 + log log(|D_K| + 2)))`
- `ClassNumberSharp.regulator_mul_classNumber_ge_55`: `R_K h_K ≥ √D_K/(55(52 + log log(D_K + 2)))`
- `ClassNumberSharp.abs_discr_lt_of_classNumber_eq_one`: Class number one below `2.5·10⁷` ([note](../formalisations/class-number-one.md))

#### `CyclotomicFrobenius`: Small Frobenius elements generate the cyclotomic Galois groups

- `CyclotomicFrobenius.closure_frob_eq_top`: The Frobenius elements of the small primes generate the cyclotomic Galois group
- `CyclotomicFrobenius.exists_frob_generator`: A single small Frobenius element generates the cyclotomic Galois group

#### `D2Density`: The d₂ < d₁ density for real characters: analytic assembly

- `D2Density.K1_pos`: `K₁ > 0` ([note](../formalisations/d2-density.md))
- `D2Density.d2_density_log`: `d2_density` with `L0 D = log(|D|/π) + κ` ([note](../formalisations/d2-density.md))

#### `D2Dist`: The distribution of `L′/L(1, χ_d)` — CONDITIONAL on the half-plane

- `D2Dist.moments_pos`: CONDITIONAL (half-plane). Moments of `L′/L(1, χ_d)`, d > 0 ([note](../formalisations/d2-density.md))
- `D2Dist.moments_neg`: CONDITIONAL (half-plane) ([note](../formalisations/d2-density.md))
- `D2Dist.dist_pos`: CONDITIONAL (half-plane). Distribution of `L′/L(1, χ_d)`, d > 0 ([note](../formalisations/d2-density.md))
- `D2Dist.dist_neg`: CONDITIONAL (half-plane) ([note](../formalisations/d2-density.md))

#### `D2GS`: Real quadratic and imaginary quadratic fundamental discriminants: GS Lemma 4.1 and moments

- `GSKron.gs_kron_pos`: Granville–Soundararajan Lemma 4.1, positive fundamental discriminants, all non-square `n > 1` ([note](../formalisations/d2-density.md))
- `GSKron.gs_kron_neg`: Granville–Soundararajan Lemma 4.1, negative fundamental discriminants, all non-square `n > 1` ([note](../formalisations/d2-density.md))
- `GSUncond.moment_pos_unconditional`: Unconditional moments, positive fundamental discriminants ([note](../formalisations/d2-density.md))
- `GSUncond.moment_neg_unconditional`: Unconditional moments, negative fundamental discriminants ([note](../formalisations/d2-density.md))
- `GSNu.nu1_eq`: `ν(1) = 4/π²`
- `GSNu.delta_pos_closed`: Closed form, positive discriminants ([note](../formalisations/d2-density.md))
- `GSNu.delta_neg_closed`: Closed form, negative discriminants ([note](../formalisations/d2-density.md))

#### `D2Good`: Wiring `K₁` into the d₂ density

- `D2Good.d2_density_pos'`: CONDITIONAL (half-plane). The d₂ < d₁ density, `D > 1` ([note](../formalisations/d2-density.md))
- `D2Good.d2_density_neg'`: CONDITIONAL (half-plane). The d₂ < d₁ density, `D < 0` ([note](../formalisations/d2-density.md))
- `D2Good.d2_density_pos_B`: CONDITIONAL (half-plane). The d₂ < d₁ density, `D > 1` ([note](../formalisations/d2-density.md))
- `D2Good.d2_density_neg_B`: CONDITIONAL (half-plane). The d₂ < d₁ density, `D < 0` ([note](../formalisations/d2-density.md))
- `D2Good.d2_density_pos_closed`: CONDITIONAL (half-plane). The d₂ < d₁ density, `D > 1`, with the explicit threshold ([note](../formalisations/d2-density.md))
- `D2Good.d2_density_neg_closed`: CONDITIONAL (half-plane). The d₂ < d₁ density, `D < 0`, with the explicit threshold ([note](../formalisations/d2-density.md))

#### `D2Hcount`: Quantitative `Hcount`: fundamental discriminants coprime to `r`, with an explicit error

- `GSHcount.hcount_pos`: Quantitative `Hcount`, positive discriminants ([note](../formalisations/d2-density.md))
- `GSHcount.hcount_neg`: Quantitative `Hcount`, negative discriminants ([note](../formalisations/d2-density.md))

#### `D2Hdist`: `hdist` at every `t`, and the d₂ < d₁ density — CONDITIONAL on the half-plane

- `D2Hdist.hdist_pos`: CONDITIONAL (half-plane). `hdist` for `D > 0`, at every `t` ([note](../formalisations/d2-density.md))
- `D2Hdist.hdist_neg`: CONDITIONAL (half-plane). `hdist` for `D < 0`, at every `t` ([note](../formalisations/d2-density.md))
- `D2Hdist.d2_density_pos`: CONDITIONAL (half-plane). The d₂ < d₁ density, `D > 0` ([note](../formalisations/d2-density.md))
- `D2Hdist.d2_density_neg`: CONDITIONAL (half-plane). The d₂ < d₁ density, `D < 0` ([note](../formalisations/d2-density.md))

#### `D2Parity`: The parity of `χ_D`

- `D2Parity.kron_pos`: `(d | d − 1) = 1` ([note](../formalisations/d2-density.md))
- `D2Parity.kron_neg`: `(−d | d − 1) = −1` ([note](../formalisations/d2-density.md))

#### `D2Prim`: The Kronecker character of a fundamental discriminant is primitive

- `GSPrim.primitive_pos`: Positive fundamental discriminants ([note](../formalisations/d2-density.md))
- `GSPrim.primitive_neg`: Negative fundamental discriminants

#### `D2Tail`: The tail identity for `L′/L(1, χ_D)` — CONDITIONAL on the half-plane

- `GSTail.tail_pos`: CONDITIONAL. Tail identity for positive fundamental discriminants ([note](../formalisations/d2-density.md))
- `GSTail.tail_neg`: CONDITIONAL. Tail identity for negative fundamental discriminants ([note](../formalisations/d2-density.md))

#### `DesignG2`: The Stage-2 clause G2 and the narrow window of the top shifts: statements

- `ZetaBalance.SharpDesign.BTNarrow`: (A7, Stage 2) The narrow window ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.G2At`: (G2) ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.exists_le_boxMean`: The box selection ([note](../formalisations/alpoge-rh.md))

#### `DesignOrbits`: The orbit combinatorics of the design

- `ZetaBalance.Setting.DesignAdm.lt_of_cls_ne_split`: Non-split primes are large ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.basePoint_mul_pow`: The base point is constant on orbits ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.IsVType`: A top is V-type ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.orbitPos_mem_topPositions`: A top sits at its position ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.Setting.not_collides_of_signal`: No collisions at signal primes ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.Setting.collides_iff_of_inert`: Collisions at inert primes ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.TilePar.IsGood.winCard_le_K`: Fewer than `r` tops nearby ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.TilePar.IsGood.winCard_le_N₁`: At most `N₁` tops nearby ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.TilePar.IsGood.prevV_spec`: The spacing of the V-tops ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.tilePar_ok`: The side conditions of `TilePar.IsGood.prevV_spec` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.Setting.DesignAdm.two_mul_scL1_le`: `2L₁(p) ≤ L₂` at every non-split prime ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.mem_scWb`: Membership in `W_b` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.Setting.cand`: The candidates ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.FamAt.aZ_mem_scWa`: The scales lie in `W_a` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.Setting.TwoAdic.sum_log_div_le`: Small orders are sparse ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.Setting.DesignAdm.sum_log_div_smallOrder_le`: Small orders are sparse at an admissible design ([note](../formalisations/alpoge-rh.md))

#### `DesignTiles`: The tile condition and the 2-adic clause: the definitions of the Stage-2 clauses

- `ZetaBalance.SharpDesign.badTops`: The bad tops at `p` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.fewBadTops_iff`: G1 is design-free ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.pairSetting_twoAdic`: The settings of pairs are 2-adic ([note](../formalisations/alpoge-rh.md))

#### `DesignTops`: The tops of the design: translates with approximate coset counts

- `ZetaBalance.shares_of_approx`: The shares from approximate counts ([note](../formalisations/alpoge-rh.md))

#### `DetectEM`: Zero detection by Euler–Maclaurin

- `DetectEM.density_unconditional`: Zero density

#### `DivisorExponent`: The divisor problems in a zero-free half-plane

- `DivisorExponent.integral_pow_mul_cexp`: `∫_0^∞ u^m e^{−cu} du = m!/c^{m+1}`
- `DivisorExponent.inv_sub_one_pow_eq_integral`: `(s − 1)^{−m} = ∫_0^∞ (u^{m−1}/(m−1)!) e^{−(s−1)u} du` for `Re s > 1`, `m ≥ 1`.
- `DivisorExponent.LSeries_dk`: `L(d_k, s) = ζ(s)^k` on `Re s > 1`, with absolute convergence.
- `DivisorExponent.verticalIntegral_inv_sub_one_pow`: The principal parts against the smoothing
- `DivisorExponent.zeta_pow_eq`: `ζ(s)^k = Σ_{j<k} c_j (s − 1)^{j−k} + g_k(s)`
- `DivisorExponent.smoothedSum_dk_eq`: The smoothed divisor sum
- `DivisorExponent.norm_remainder_le`: The remainder
- `DivisorExponent.coeff_Pk`: The leading coefficient
- `DivisorExponent.natDegree_Pk_eq`: `P_k` has degree exactly `k − 1`.
- `DivisorExponent.divisor_isBigO_of_zeroFree`: The divisor problems in a zero-free half-plane
- `DivisorExponent.divisor_isBigO_eleven_twelfths`: The divisor problems at `11/12`
- `DivisorExponent.divisor_isBigO_Theta`: The divisor problems at `Θ`

#### `ExplicitConstants`: Explicit constants for Littlewood's bounds and the least quadratic nonresidue

- `ExplicitConstants.psiChi_le_explicit`: `ψ(x, χ)` uniformly in the modulus, with an explicit constant
- `ExplicitConstants.logDeriv_le_explicit`: `|L′/L(σ, χ)| ≤ 10²¹ log log(N + 16)` on `(1, 2]`
- `ExplicitConstants.norm_LFunction_one_le_explicit`: `|L(1, χ)| ≤ e^{2·10²¹} log log(N + 16)`
- `ExplicitConstants.norm_LFunction_one_ge_explicit`: `|L(1, χ)| ≥ e^{−2·10²¹}/log log(N + 16)`
- `ExplicitConstants.norm_logDeriv_one_le_explicit`: `|L′/L(1, χ)| ≤ 10²¹ log log(N + 16)`
- `ExplicitConstants.exists_prime_eq_explicit`: The least primes with `χ(p) = ±1`, with an explicit constant, for every `A > 12`
- `ExplicitConstants.exists_prime_eq_13`: The least primes with `χ(p) = ±1`, at `A = 13`
- `ExplicitConstants.exists_nonsquare_le_explicit`: The least quadratic nonresidue, with an explicit constant, for every `A > 12`
- `ExplicitConstants.exists_nonsquare_le_13`: `n(p) ≤ 10³⁰⁴ (log p)¹³`
- `ExplicitConstants.exists_nonsquare_le_rpow_explicit`: `n(p) ≤ 10³⁰⁴(13/δ)¹³p^δ`

#### `ExplicitSmooth`: An explicit smoothing and its Mellin constants

- `ExplicitSmooth.contDiff_ν₀`
- `ExplicitSmooth.mass_ν₀`
- `ExplicitSmooth.mellin_ν₀_le_geom`: The Mellin transform of `Smooth1 ν₀ ε` on a line, with its constant

#### `GainAsk`: The ask

- `ZetaBalance.Setting.pos_twistTop`: The twisted top's orbit meets the frontier's partners ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.ask_eq_sum`: The ask as a finite sum ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.wt_orbit`: The gain's weight on the orbit of a top is the frontier's weight at the partner ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.askU_eq_askE`: The two coordinates agree, at every `κ` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.sum_wt_filter`: Sums of the gain's weights over a sign-defined set of places are the frontier's ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.gain_le_of_adm`: The size of the gain at an admissible design ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.fallback_le`: The fallback ([note](../formalisations/alpoge-rh.md))

#### `GainCert`: The gain's certificate: the index term from two elements and a sublattice

- `ZetaBalance.SharpObj.idx_eq_logIdx`: The index term as a generalised index ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpObj.N_eq_of_principal`: The source for principal `𝔞^±` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpObj.GainCert.le_N`: The lower sandwich ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpObj.GainCert.N_le`: The upper sandwich ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpObj.GainCert.colength_le`: The colength bound ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpObj.GainCert.idx_ge`: The index lemma ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpObj.gain_of_cert`: The gain from certificates ([note](../formalisations/alpoge-rh.md))

#### `GainCount`: The gain's numbers

- `ZetaBalance.SharpDesign.gain_numbers`: The gain's numbers ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.gain_numbers_adm`: The gain's numbers at every admissible design ([note](../formalisations/alpoge-rh.md))

#### `GainErrors`: The gain's errors

- `ZetaBalance.SharpDesign.log_sharpT_le_lam`: `log T ≤ Λ_u + log 2` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.sum_sExp_logN`: The exponent sum ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.sum_Fexp_eq_Fo`: The forced orders ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.errors_le`: The errors ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.rounding_le`: The rounding ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.cG_le`: The constant ([note](../formalisations/alpoge-rh.md))

#### `GainExponents`: The gain's exponents

- `ZetaBalance.SharpDesign.Eexp_rat_nonneg`: The error exponent at a rational prime is nonnegative ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.Eexp_gi_sub_nonneg`: The error exponent at `g_i` exceeds the forced order ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.errT_nonneg`: The error at the cut is nonnegative ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.Fexp_rat_nonneg`: The forced order at a rational prime is nonnegative ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.Fexp_gi_nonpos`: The forced order at `g_i` is at most `0` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.Fexp_sqrtd_nonpos`: The forced order at `√−d` is at most `0` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.sExp_gi`: At `g_i` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.sExp_gbar`: At `π̄_i` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.sExp_cut`: At the cut ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.sExp_sqrtd`: At `√−d` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.sExp_rat_of_not_mem`: At a rational prime beyond `inertPrimes(X″)` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.arithT_sharpT`: The auxiliary prime has the shape `ArithT` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.gainAlpha₀_ne_zero`: `α₀ ≠ 0` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.gainBeta₀_ne_zero`: `β₀ ≠ 0` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.abs_sum_round_le`: The rounding bound ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.log_norm_gain`: The norm of the gain ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.lnorm_elt_of_adm`: The values `λ(ϖ) = log N(ϖ)` at an admissible design ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.log_norm_gain_map`: The certificate's norm term ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.gain_le`: The size of the gain ([note](../formalisations/alpoge-rh.md))

#### `GainLoss2`: The losses

- `ZetaBalance.SharpDesign.losses_le`: The losses ([note](../formalisations/alpoge-rh.md))

#### `GainOrbit`: The per-orbit inequality

- `ZetaBalance.SharpDesign.orbit_ineq`: The per-orbit inequality ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.orbit_ineq_tr`: The per-orbit inequality, trivial-gain form ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.card_basePts_mul_le`: The orbits of the tops cover at most `2|A|` positions ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.gains_ge_ask`: The gains cover the asks ([note](../formalisations/alpoge-rh.md))

#### `GainSums`: The gain's sums

- `ZetaBalance.tilePar_r`: The rank `r = ⌈8(h* + 2)/ε⌉ + 1` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.gainBig_eventually`: The growth package holds eventually ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.Setting.TwoAdic.le_of_odd`: A prime of odd order is large ([note](../formalisations/alpoge-rh.md))

#### `HalfPlaneFinal`: The half-plane `Re s > 11/12` in the prime number theorem

- `HalfPlanePNT.psi_isBigO_eleven_twelfths`: The prime number theorem with error `O(x^{11/12+ε})` *paper* ([note](../formalisations/harman-sieve.md))

#### `HalfPlaneJoinsPNT`: Joins from the exponent `Θ` into older sockets

- `HalfPlaneJoinsPNT.weil_twins_rate_Theta`: The exponential rate of the negative part of `ζ`'s twin form is exactly `2Θ − 1`
- `HalfPlaneJoinsPNT.psiOmegaSqrt_of_not_RH`: If RH fails, `ψ(x) − x = Ω±(√x)`

#### `HalfPlaneLindelof`: A Lindelöf bound in a zero-free half-plane

- `HalfPlaneLindelof.norm_le_interp`: Interpolation on a rectangle
- `HalfPlaneLindelof.hasDerivAt_log_norm`: The derivative of `log |f|`
- `HalfPlaneLindelof.logDeriv_le_interp`: The interpolated bound on `ζ′/ζ`
- `HalfPlaneLindelof.zeta_bound_of_zeroFree`: A Lindelöf bound in a zero-free half-plane
- `HalfPlaneLindelof.zeta_bound_eleven_twelfths`: The Lindelöf bound on `Re s > 11/12`
- `HalfPlaneLindelof.zeta_bound_Theta`: The Lindelöf bound on `Re s > Θ`

#### `HalfPlanePNT`: A zero-free half-plane gives a power saving in the prime number theorem

- `HalfPlanePNT.logDeriv_le_of_zeroFree`: The log-derivative under a zero-free half-plane
- `HalfPlanePNT.psi_isBigO_of_zeroFree`: A zero-free half-plane gives a power saving in the prime number theorem

#### `InghamDensity`: Ingham's zero-density exponent `2 + 4c` from `|ζ(1/2 + it)| ≪ |t|^c`

- `InghamDensity.densityXi_of_zetaCrit`: Ingham's exponent from a pointwise bound on the critical line ([note](../formalisations/chen-gupta-li-density.md))
- `InghamDensity.inghamFromC`: `CrossCriteria.InghamFromC c` for every `c ≥ 0`
- `InghamDensity.densityXi_17_6`: Zero density at the exponent
- `InghamDensity.densityXi_Theta`: Zero density at `Θ`
- `InghamDensity.densityHypothesis_of_lindelof`: Lindelöf implies the density hypothesis
- `InghamDensity.short_primes_Theta`: Primes in short intervals at `Θ`

#### `InghamDetect`: A zero detector with the line moved to `Re s = 1/2`

- `InghamDensity.norm_Gamma_exp_le`: `|Γ(x + it)| ≤ KE e^{−|t|}` on `½ ≤ x ≤ 3`
- `InghamDensity.detect_identity`: The identity at a zero
- `InghamDensity.trichotomy`: The trichotomy at a zero

#### `KVBridge`: Rung 3, closed: the growth bound for ζ and the zero-free region it gives

- `KVBridge.polylogGrowth_kv`: The growth hypothesis holds for every `4/5 ≤ a ≤ 1`
- `KVBridge.polylogGrowth_sharp`: The growth hypothesis holds for every `2/3 < a ≤ 1`
- `KVBridge.zeroFree_kv`: Zero-free region
- `KVBridge.rung3_kv`: Rung 3

#### `KaiserKV`: The Korobov–Vinogradov region in the Kaiser prefactor

- `KaiserKV.lam_prefactor_KV`: The Kaiser prefactor with the Korobov–Vinogradov saving

#### `Landau`: Landau's lemma, general form: layer III of rung 3

- `Landau.zeroFree_of_growth`: L3 (Landau's theorem, general form)
- `Landau.logDerivBnd_of_growth`: L4
- `Landau.rung3_of_growth`: Layer III, assembled: polylog growth ⇒ rung 3

#### `LandauKV`: The last bit, step R3: the Korobov–Vinogradov zero-free region

- `LandauKV.zeroFree_KV`: The Korobov–Vinogradov zero-free region

#### `LeastNonresidue`: The least quadratic nonresidue, and the least primes with `χ(p) = ±1`

- `LeastNonresidue.re_psiChi_ge`: If `χ(p) = ε`, `ε = ±1`, at every prime `p ≤ x` that does not divide `q`, then `ε·Re ψ(x, χ) ≥ ψ(x) − 4√x log x − log q`.
- `LeastNonresidue.rpow_le_of_forall_eq`: If `χ(p) = ε` at every prime `p ≤ x` not dividing `q`, then `x^{1/A} ≤ K log(q + 2)`, for every `A > 12`, with `K` depending on `A` only…
- `LeastNonresidue.exists_prime_eq`: The least primes with `χ(p) = ±1`
- `LeastNonresidue.exists_prime_ne_one`: A prime with `χ(p) ≠ 1`, for every Dirichlet character `χ ≠ 1`
- `LeastNonresidue.exists_nonsquare_le_of`: The least quadratic nonresidue, with the constant
- `LeastNonresidue.exists_nonsquare_le`: Vinogradov's least quadratic nonresidue conjecture, in Ankeny's form
- `LeastNonresidue.exists_nonsquare_le_rpow_of`: `n(p) ≤ C₀(13/δ)^{13}p^δ` from `n(p) ≤ C₀(log p)^{13}`
- `LeastNonresidue.exists_nonsquare_le_rpow`: `n(p) ≪_δ p^δ`

#### `LeastPrimitiveRoot`: The least primitive root

- `LeastPrimitiveRoot.norm_sum_primRoot_sub_le`: The prime powers that are primitive roots
- `LeastPrimitiveRoot.exists_prime_primRoot_le`: The least prime primitive root
- `LeastPrimitiveRoot.exists_prime_primRoot_le_rpow`: The least prime primitive root is at most `q^ε`
- `LeastPrimitiveRoot.exists_prime_primRoot_le_rpow_prime`: The least prime primitive root mod a prime
- `LeastPrimitiveRoot.exists_prime_primRoot_le_rpow_pow`: The least prime primitive root mod a prime power
- `LeastPrimitiveRoot.exists_prime_primRoot_le_safe`: Safe primes

#### `Linnik21000`: Linnik's theorem with exponent `2100 / 1000`, by a search led by hints

- `Linnik21000.tree21000`: The first term at `2100 / 1000` *paper* *opt-in* ([note](../formalisations/harman-sieve.md))
- `Linnik21000.linnik_21000`: Linnik's theorem with exponent `2100 / 1000`, by a search led by hints *paper* *opt-in* ([note](../formalisations/chen-gupta-li-density.md))

#### `Linnik21000Count`: The number of primes in a class at the exponent `2100/1000`

- `Linnik21000.count_21000`: Primes in every class, in number, at the exponent `2100/1000` *paper* *opt-in* ([note](../formalisations/harman-sieve.md))
- `Linnik21000.count_large_21000`: The primes of a class in `(q^L, 2q^L]` at `L = 2100/1000` *paper* *opt-in* ([note](../formalisations/harman-sieve.md))

#### `Linnik21500`: Linnik's theorem with exponent `2150 / 1000`, by a search led by hints

- `Linnik21500.sound21500`: The tests at `2150 / 1000` are sound. *paper* *opt-in*
- `Linnik21500.soundF21500`: The tests in one pass at `2150 / 1000` are sound *paper* *opt-in*
- `Linnik21500.part21500`: A part of the search bounds its term *paper* *opt-in*
- `Linnik21500.tree21500`: The first term at `2150 / 1000` *paper* *opt-in* ([note](../formalisations/harman-sieve.md))
- `Linnik21500.linnik_21500`: Linnik's theorem with exponent `2150 / 1000`, by a search led by hints *paper* *opt-in* ([note](../formalisations/chen-gupta-li-density.md))

#### `Linnik21500Count`: The number of primes in a class at the exponent `2150/1000`

- `Linnik21500.count_21500`: Primes in every class, in number, at the exponent `2150/1000` *paper* *opt-in* ([note](../formalisations/harman-sieve.md))
- `Linnik21500.count_large_21500`: The primes of a class in `(q^L, 2q^L]` at `L = 2150/1000` *paper* *opt-in* ([note](../formalisations/harman-sieve.md))

#### `LinnikAFE`: The approximate functional equation for `L(s, χ)²`

- `LinnikGamma.norm_gammaFactor_ratio_le`: The ratio of two values of the Archimedean factor
- `LinnikGamma.verticalIntegral_sub_eq`: Moving the line of integration across a simple pole at `0` ([note](../formalisations/chen-gupta-li-density.md))
- `LinnikGamma.afe`: The approximate functional equation for `L(s, χ)²` ([note](../formalisations/hybrid-fourth-moment.md))

#### `LinnikAlmostAll`: Primes in almost all reduced classes: below `q^{1+η}` under GRH, and `q^{1.1667+η}` from the curve `g7d`

- `LinnikAlmostAll.sum_norm_sq_eq`: Parseval over the classes
- `LinnikAlmostAll.card_bad_le`: Counting the classes with no small prime, by Parseval
- `LinnikAlmostAll.error_sq_le`: The characters other than the trivial one, in mean square
- `LinnikAlmostAll.almostAll_of_charDensity`: Primes in almost all reduced classes, from a density estimate
- `LinnikAlmostAll.almostAll_one_of_GRH`: Primes in almost all classes under GRH, below `q^{1+η}`
- `LinnikAlmostAll.almostAll_one`: Primes in almost all classes below `q^{1+η}`, from GRH as L. Alpöge's Lean archive proves it ([note](../formalisations/alpoge-rh.md))
- `LinnikAlmostAll.almostAll_g7d`: CONDITIONAL. Primes in almost all classes below `q^{11667/10000+η}`, from the curve `g7d`
- `LinnikAlmostAll.almostAll_turan`: All the classes but `Kq^{1−δ+η}` have a prime below `Kq^{1+δ}`, under GRH as L. Alpöge's Lean archive proves it

#### `LinnikBuckets`: The off-diagonal pairs in dyadic buckets of the analytic conductor

- `LinnikReflect.pair_sum_pointwise`: Pointwise in `v`, all characters `χ ≠ χ′` at once

#### `LinnikCGL112`: Their (11.2), the blocks of their Proposition 7.2 summed

- `LinnikCGL112.S3_le_blocks`: The blocks summed ([note](../formalisations/chen-gupta-li-density.md))
- `LinnikCGL112.S3_le_112`: Their (11.2), in explicit form

#### `LinnikCGLAsum`: The sum over `a` in their Lemma 8.2, by the Ramanujan sum

- `LinnikCGLAsum.sum_a_finite_le`: The sum over `a`, finite form

#### `LinnikCGLBlock`: `S₃,₃`, `S₃,₄` and the block sums of `Ĩ`, by their Proposition 8.1 and Lemmas 9.1 and 9.2

- `LinnikCGLBlock.S34_le_P81`: `S₃,₄` on the block `k`, by their Proposition 8.1
- `LinnikCGLBlock.block_le`: The block `k`, by their Proposition 8.1 and Lemmas 9.1 and 9.2

#### `LinnikCGLCS`: The two Cauchy–Schwarz steps of their §11 (the `S₃` side)

- `LinnikCGLCS.sum_It_sq_le`: Their first Cauchy–Schwarz step
- `LinnikCGLCS.S32_le`: Their second Cauchy–Schwarz step, (11.1)

#### `LinnikCGLCase`: Their Lemma 10.10 with its case analysis, and their Remark 10.3 (the `S₃` side)

- `LinnikCGLCase.case_le`: Their case analysis (10.4)–(10.5)
- `LinnikCGLCase.remark103`: Their Remark 10.3, in the library's form ([note](../formalisations/chen-gupta-li-density.md))
- `LinnikCGLCase.lemma1010_case`: Their Lemma 10.10 (large gcd terms)

#### `LinnikCGLConst`: The constants of their Lemma 8.2

- `LinnikCGLConst.sum_gw_le`: For `q ≥ 1`, `Σ_{h mod q}(h, q) ≤ q·d(q)`, for `gw`.
- `LinnikCGLConst.KX_le`: For `q ≥ 1`, `L > 0`, `0 ≤ M₁ ≤ L`, `X ≥ 0` and `0 < δ ≤ 1`, `K_X ≤ 40πC_δB₄d(q)⁴L²q(1 + qX)^δ(1 + 2q)^δ`.

#### `LinnikCGLContinuation`: Chen–Gupta–Li's density estimate for any continuation of the `L`-series

- `LinnikCGLContinuation.eqOn_LFunction`: `LFunction χ` is the continuation of the `L`-series ([note](../formalisations/chen-gupta-li-density.md))
- `LinnikCGLContinuation.exists_continuation`: A continuation exists ([note](../formalisations/chen-gupta-li-density.md))
- `LinnikCGLContinuation.cglDensity_of_continuation`: Chen–Gupta–Li's density estimate on `[5/7, 16/21]`, for any continuation of the `L`-series ([note](../formalisations/chen-gupta-li-density.md))

#### `LinnikCGLCount`: The count of the pairs `(m₁′, n′)` in their Lemma 8.2

- `LinnikCGLCount.count_le`: Their count

#### `LinnikCGLCov`: The terms `n ≠ 0` of `ĝ_a` over `|ξ| ≤ X`, by the change of variables to their `Σ_II`

- `LinnikCGLCov.integral_r_eq`: Their change of variables
- `LinnikCGLCov.integral_gstar_le`: The terms `n ≠ 0` over `|ξ| ≤ X`

#### `LinnikCGLDecay`: The Fourier decay of their `f_b`, in the form of their Proposition 8.1 (the `S₃` side)

- `LinnikCGLDecay.fb_decay`: The decay for `j ≥ 1`
- `LinnikCGLDecay.fb_decay_all`: The decay premise of `CGLP81` for their `f_b`

#### `LinnikCGLDensity`: Chen–Gupta–Li's density estimate on `[5/7, 16/21]` for every `ε` (`LinnikCGL.CGLDensity`)

- `LinnikCGLDensity.cglDensity`: Chen–Gupta–Li's density estimate on `[5/7, 16/21]` ([note](../formalisations/chen-gupta-li-density.md))

#### `LinnikCGLDiag`: The Gram matrix's diagonal against its main term

- `LinnikCGLDiag.muP_sub_mu0_le`: The diagonal against its main term
- `LinnikCGLDiag.muP_sub_mu0_le_rpow`: For `q ≥ 1` and `N > 0`, `|μ − μ₀| ≤ C_δBq^δ` for `0 < δ ≤ 1` (the divisor bound).
- `LinnikCGLDiag.S3_eq_all`: The condition "not all equal" removed

#### `LinnikCGLEps`: Their Lemmas 10.9 and 10.10 with their `⪅`, and their Proposition 10.2

- `LinnikCGLEps.lemma109_eps`: Their Lemma 10.9 with their `⪅`
- `LinnikCGLEps.lemma1010_eps`: Their Lemma 10.10 with their `⪅` ([note](../formalisations/chen-gupta-li-density.md))
- `LinnikCGLEps.prop102`: Their Proposition 10.2

#### `LinnikCGLFb`: Their `f_b = ψR̃(·, −b)²` for §11, with a `ψ` that is `1` on the centres (the `S₃` side)

- `LinnikCGLFb.contDiff_fb`
- `LinnikCGLFb.fb_one_ge`: The lower bound of `f`
- `LinnikCGLFb.S34_le_fb`: `S₃,₄` against their `J` for this `f`

#### `LinnikCGLForm`: Their Lemma 8.2 in their form, with the parameters chosen

- `LinnikCGLForm.term2_parts`: Their `II`, the parts
- `LinnikCGLForm.lemma82_form`: Their Lemma 8.2, in their form

#### `LinnikCGLFourier`: Chen–Gupta–Li's Lemma 4.3 (1), the decay of `ĥ_t` (the `S₃` side)

- `LinnikCGLFourier.hasDerivAt_F`: `F_k′ = F_{k+1}`
- `LinnikCGLFourier.fourier_F`
- `LinnikCGLFourier.lemma43`: Chen–Gupta–Li's Lemma 4.3 (1)

#### `LinnikCGLFrob`: The off-diagonal mass of the Gram matrix, explicitly

- `LinnikCGLFrob.ls_points`: The large sieve at the points
- `LinnikCGLFrob.prod_trick_points`: The product trick at the points, squared
- `LinnikCGLFrob.sum_Dp_sq_le`: The mass of the dual sums over all pairs, at one height
- `LinnikCGLFrob.gram_sq_le`: A Gram entry, squared
- `LinnikCGLFrob.frobOff_le`: The off-diagonal mass of the Gram matrix, explicitly

#### `LinnikCGLFtil`: Their smoothing `f̃_b`, and the inner integral of their `Σ_II`

- `LinnikCGLFtil.integral_S2_le`: The inner integral
- `LinnikCGLFtil.sum_psi_norm_Phi_sq_le_ftil`: Their `Σ_II` with the majorant

#### `LinnikCGLFtilP`: Their smoothing `f̃_b` in their induction, and `Λ` against `F`

- `LinnikCGLFtilP.integral_ftil_sq_le`: `L²` against `f̃_b`
- `LinnikCGLFtilP.Lam_le`: `Λ` against `F`

#### `LinnikCGLG`: The majorant of their `J(f⃗)`, Plancherel, and its Fourier transform

- `LinnikCGLG.Jint_le_ga`: `J(f⃗) ≤ Σ_a∫g_a²`
- `LinnikCGLG.integral_sq_ga`: Plancherel for `g_a`
- `LinnikCGLG.fourier_ga`: The Fourier transform of `g_a`

#### `LinnikCGLHB101`: Heath-Brown's Theorem 10.1 with characters, and Chen–Gupta–Li's Propositions 11.1 and 3.1

- `LinnikCGLHB101.cglt101`: Heath-Brown's Theorem 10.1 with characters *paper* ([note](../formalisations/chen-gupta-li-density.md))
- `LinnikCGLHB101.cgls3`: Their Proposition 11.1, at one point per character, with no hypothesis *paper* ([note](../formalisations/chen-gupta-li-density.md))
- `LinnikCGLHB101.prop31`: Their Proposition 3.1, at one point per character, with no hypothesis *paper* ([note](../formalisations/chen-gupta-li-density.md))

#### `LinnikCGLHBIter`: Kerr's iteration with characters

- `LinnikCGLHBIter.caseB`: Case B
- `LinnikCGLHBIter.sig_bound`: Kerr's iteration with characters ([note](../formalisations/chen-gupta-li-density.md))

#### `LinnikCGLHBLen`: The lengthening of Heath-Brown's double sums

- `LinnikCGLHBLen.cqU_mul_sig_le`: The lengthening
- `LinnikCGLHBLen.sig_le_lengthen`: The lengthening with its constant ([note](../formalisations/chen-gupta-li-density.md))

#### `LinnikCGLHBPos`: Positivity, and the double sums of Heath-Brown's bound

- `LinnikCGLHBPos.dsum_le`: Positivity ([note](../formalisations/chen-gupta-li-density.md))
- `LinnikCGLHBPos.shat_sq_le`: Squaring ([note](../formalisations/chen-gupta-li-density.md))

#### `LinnikCGLHBRefl`: The reflection of Heath-Brown's double sums

- `LinnikCGLHBRefl.sum_gram_sq_le`: The Gram matrices summed
- `LinnikCGLHBRefl.sig_le_refl`: The reflection of the double sum ([note](../formalisations/chen-gupta-li-density.md))

#### `LinnikCGLJ`: Their `J(f⃗)`, their Proposition 8.1 as a displayed hypothesis, and `S₃,₃`, `S₃,₄` in its form (the `S₃` side)

- `LinnikCGLJ.S34_le_Jint`: `S₃,₄` against their `J` ([note](../formalisations/chen-gupta-li-density.md))
- `LinnikCGLJ.S33_le_S34`: `S₃,₃ ≤ 4S₃,₄` ([note](../formalisations/chen-gupta-li-density.md))

#### `LinnikCGLJtil`: Their Cauchy–Schwarz back to `J(f̃⃗)`, for the terms `|n| ≤ N₀` of their `Σ_II`

- `LinnikCGLJtil.sum_psi_norm_Phi_sq_le_J`: Their `Σ_II` against `J(f̃⃗)`
- `LinnikCGLJtil.sum_integral_Phi_le`: The terms `|n| ≤ N₀` of `B_II`

#### `LinnikCGLL1010`: Their Lemma 10.10, the large-gcd terms, before their case analysis (the `S₃` side)

- `LinnikCGLL1010.lemma106'`: Their Lemma 10.6 without a lower bound on `qT`
- `LinnikCGLL1010.lemma1010`: Their Lemma 10.10 (large gcd terms), before their case analysis

#### `LinnikCGLL105`: Their Lemma 10.5, the energy by the third moment of `R` (the `S₃` side)

- `LinnikCGLL105.sum_triple_le`: The triples bounded
- `LinnikCGLL105.lemma105`: Their Lemma 10.5

#### `LinnikCGLL107`: Their Lemma 10.7, the fourth moment of `R` (the `S₃` side)

- `LinnikCGLL107.group_le`: Their Theorem 10.1 on one group of keys
- `LinnikCGLL107.lemma107`: Their Lemma 10.7, from `CGLT101` ([note](../formalisations/chen-gupta-li-density.md))

#### `LinnikCGLL109`: Their Lemma 10.9, the small-gcd terms

- `LinnikCGLL109.sum_cube_moment_le`: The weighted third moment over the units
- `LinnikCGLL109.lemma109`: Their Lemma 10.9 (small gcd terms)

#### `LinnikCGLL82`: Their Lemma 8.2 with explicit constants

- `LinnikCGLL82.lemma82_explicit`: Their Lemma 8.2, with explicit constants

#### `LinnikCGLLV`: Chen–Gupta–Li's Proposition 3.1 as a hypothesis, and the large-values counts it gives

- `LinnikCGLLV.CGLProp31`: Chen–Gupta–Li's Proposition 3.1, one point per character *paper*
- `LinnikCGLLV.lv_range`: The large values of `D_N` on Proposition 3.1's range ([note](../formalisations/chen-gupta-li-density.md))
- `LinnikCGLLV.cgl_all`: Proposition 3.1's count over all characters mod `q` *paper*
- `LinnikCGLLV.taylor_pick`: One character off the line
- `LinnikCGLLV.cgl_shift`: Proposition 3.1's count off the line

#### `LinnikCGLLoc`: Local averages of finite exponential sums, toward their Lemmas 10.4 and 10.8 (the

- `LinnikCGLLoc.norm_esum_le_integral`: The local average
- `LinnikCGLLoc.norm_sq_esum_le`: The local average of `|F|²`
- `LinnikCGLLoc.norm_cube_esum_le`: The local average of `|F|³`

#### `LinnikCGLMat`: Chen–Gupta–Li's Proposition 3.1 from a bound on the cubic trace

- `LinnikCGLMat.refined_moment_points`: The moment inequality for the points
- `LinnikCGLMat.prop46`: Their Proposition 4.6 for the points *paper* ([note](../formalisations/chen-gupta-li-density.md))
- `LinnikCGLMat.mvt_case`: The mean value theorem at the points
- `LinnikCGLMat.alg112`: Their §11.2's algebra
- `LinnikCGLMat.prop31_of_third`: Proposition 3.1 from the bound on the cubic trace

#### `LinnikCGLMellin`: The Mellin transform of `w²`, and the Gram entries as vertical integrals

- `LinnikCGLMellin.exists_H_bound`: The decay of `H` on vertical strips
- `LinnikCGLMellin.differentiable_H`: `H` is entire
- `LinnikCGLMellin.perron_Wt`: Perron's formula for `W_τ`
- `LinnikCGLMellin.perron_gram`: Perron's formula for the Gram entries

#### `LinnikCGLMom`: Their Lemma 9.1, the second moments of `R` and `R̃`

- `LinnikCGLMom.lemma91`: Their Lemma 9.1 for `R`
- `LinnikCGLMom.lemma91_Rt`: Their Lemma 9.1 for `R̃`, exact at one point per character

#### `LinnikCGLMom4`: Their Lemma 9.2, the fourth moments of `R` and `R̃`

- `LinnikCGLMom4.lemma92`: Their Lemma 9.2 for `R`, at one point per character ([note](../formalisations/chen-gupta-li-density.md))
- `LinnikCGLMom4.lemma92_Rt`: Their Lemma 9.2 for `R̃`, at one point per character

#### `LinnikCGLN0`: The term `n = 0` of `ĝ_a`, their `I`

- `LinnikCGLN0.sum_integral_g0_le`: Their `I`, the term `n = 0`

#### `LinnikCGLNsum`: `ĝ_a` as a sum over `m₁` and `n`, and the sum over `a` for every `n ≠ 0`

- `LinnikCGLNsum.fourier_ga_split`: The term `n = 0` split off
- `LinnikCGLNsum.sum_a_fourier_ga_le`: `ĝ_a` without its term `n = 0`

#### `LinnikCGLP71`: Their Proposition 7.1 (the `S₃` side)

- `LinnikCGLP71.norm_Psi_le`: The integrand of their (7.3), bounded
- `LinnikCGLP71.prop71`: Their Proposition 7.1 ([note](../formalisations/chen-gupta-li-density.md))

#### `LinnikCGLP72`: Their Proposition 7.2 (the `S₃` side)

- `LinnikCGLP72.Ip_le_It`: Their bound for `|I′(m⃗)|`
- `LinnikCGLP72.sum_Ak_regroup`: Regrouping the bounds by the dyadic scale of `m₂`, with `−m₂` replaced by `m₂` in each block.
- `LinnikCGLP72.prop72`: Their Proposition 7.2 at one point per character

#### `LinnikCGLP81`: Their Proposition 8.1, by their downward induction

- `LinnikCGLP81.cglp81`: Their Proposition 8.1 *paper* ([note](../formalisations/chen-gupta-li-density.md))

#### `LinnikCGLPair`: The bounds of the reflected Gram entries

- `LinnikCGLPair.norm_Eu_mul_le`: The Euler factor against the conductor
- `LinnikCGLPair.norm_dualT_le`: The dual tail far left
- `LinnikCGLPair.norm_integral_Mn_le`: The main part, bounded by its dual sum
- `LinnikCGLPair.norm_integral_Tl_le`: The tail far left
- `LinnikCGLPair.norm_gram_le`: A Gram entry, bounded through its reflection

#### `LinnikCGLPhi`: The Fourier decay of `ψ·K(· − u′)`, the pieces of their `f_b`

- `LinnikCGLPhi.integral_abs_iteratedDeriv_phi_le`: `∫|φ_{u′}^{(j)}| ≤ B_j(L, X)` for `L, X > 0`.
- `LinnikCGLPhi.fourier_phi_le`: The Fourier decay of `φ_{u′}`

#### `LinnikCGLPois8`: The Poisson expansion of `ĝ_a` in residue classes

- `LinnikCGLPois8.poisson_S`: Poisson in residue classes
- `LinnikCGLPois8.fourier_ga_poisson`: `ĝ_a` by Poisson in residue classes

#### `LinnikCGLPoisson`: The Poisson expansion of the Gram entries in residue classes

- `LinnikCGLPoisson.poisson_scaled`: Poisson summation, scaled
- `LinnikCGLPoisson.sum_colsP_residue`: A finite sum over `colsP N` by residue classes
- `LinnikCGLPoisson.gram_poisson`: The Poisson expansion of a Gram entry in residue classes

#### `LinnikCGLProd`: A product of three `ĥ`s as an integral over `(v₁, v₂)`

- `LinnikCGLProd.prod_eq_iter`: The substitution
- `LinnikCGLProd.iter_swap`: Fubini
- `LinnikCGLProd.hhat_prod`: A product of three `ĥ`s

#### `LinnikCGLRFact`: Their `I′_{m⃗}` as an integral over `(v₁, v₂)`

- `LinnikCGLRFact.S2_triple`: The residue sums of a triple
- `LinnikCGLRFact.sum_Qk`: The sum over the triples of points, at one `(v₁, v₂)`
- `LinnikCGLRFact.Ip_eq`: Their `I′_{m⃗}` as an integral over `(v₁, v₂)`

#### `LinnikCGLRam`: The Ramanujan sum's bound and the decay of `J` (the `S₃` side)

- `LinnikCGLRam.norm_Cq_le`: The Ramanujan sum's bound
- `LinnikCGLRam.Jk_decay`: The decay of `J`
- `LinnikCGLRam.Jk_eq_zero_of`: `J(v₁, v₂, λ) = 0` unless `v₁, v₂ ∈ (1/2, 2)`.

#### `LinnikCGLRefl0`: The reflection of the principal Gram entries

- `LinnikCGLRefl0.reflect_gram0`: The principal reflection
- `LinnikCGLRefl0.norm_gram_le0`: A principal Gram entry, bounded through its reflection

#### `LinnikCGLReflect`: The reflection of the Gram entries

- `LinnikCGLReflect.norm_Phi_le_far`: The reflection factor far left
- `LinnikCGLReflect.LFunction_reflected`: The reflected `L`-function
- `LinnikCGLReflect.shift_of_bound`: A contour shift
- `LinnikCGLReflect.reflect_gram`: The reflection of the Perron integral
- `LinnikCGLReflect.gram_reflect`: The Gram entries reflected

#### `LinnikCGLRt`: Their `R̃` and the inner integral of Proposition 7.2

- `LinnikCGLRt.local_le_Rt_sq`: `R̃` controls the local second moment
- `LinnikCGLRt.inner_le`: The inner `v₂` integral by Cauchy–Schwarz
- `LinnikCGLRt.Vr_inner_le`: The inner integral of their Proposition 7.2

#### `LinnikCGLS2`: `CGLS2`

- `LinnikCGLS2.LSX_le`: The large-sieve factor as a power
- `LinnikCGLS2.Bmax_le`: The tail bound as a power of `P`
- `LinnikCGLS2.s2_main`: The main case of `CGLS2`
- `LinnikCGLS2.cgls2`: `CGLS2` holds *paper* ([note](../formalisations/chen-gupta-li-density.md))

#### `LinnikCGLS23`: The off-diagonal of the cubic trace as Chen–Gupta–Li's `S₂ + S₃`

- `LinnikCGLS23.third_of_s23`: `CGLThird` from the two hypotheses

#### `LinnikCGLS3`: Their Proposition 11.1, `CGLS3` from `CGLP81` and `CGLT101`

- `LinnikCGLS3.cgls3`: Their Proposition 11.1 at one point per character ([note](../formalisations/chen-gupta-li-density.md))
- `LinnikCGLS3.prop31_pt`: Their Proposition 3.1 at one point per character, from their Proposition 8.1 and Heath-Brown's Theorem 10.1 ([note](../formalisations/chen-gupta-li-density.md))

#### `LinnikCGLSep`: Separated points, and the fractions of their Lemma 10.9

- `LinnikCGLSep.log_sep`: The separation in `log`
- `LinnikCGLSep.sum_cube_le`: A finite exponential sum at separated points ([note](../formalisations/chen-gupta-li-density.md))

#### `LinnikCGLSig2`: Their `Σ_II` expanded, and their `Σ₂` by Poisson summation

- `LinnikCGLSig2.sum_psi_norm_Phi_sq_le`: Their `Σ_II`, expanded
- `LinnikCGLSig2.norm_S2_le`: For `q ≥ 1` and `N₀ > 0`, `|S₂(k₀, x)| ≤ N₀Σ_k|ψ̂₀(N₀(k − x + k₀/q))|`, a convergent series.

#### `LinnikCGLStep`: The density step from Chen–Gupta–Li's Proposition 3.1, with parameters

- `LinnikCGLStep.block_bin_cgl`: One dyadic block and one bin, by Chen–Gupta–Li's estimate
- `LinnikCGLStep.class1_cgl`: The polynomial class with Chen–Gupta–Li's estimate on `[lo, hi]`
- `LinnikCGLStep.count_cgl`: The range `[lo, hi]`
- `LinnikCGLStep.charDensity_cglGen`: A density estimate over the characters mod `q` with exponent `A` on `[lo, hi]`, under `CGLProp31` *paper* ([note](../formalisations/chen-gupta-li-density.md))

#### `LinnikCGLSteps`: Chen–Gupta–Li's Proposition 3.1 at every point of `[5/7, 131/168]`: 30 density steps with the exponent

- `LinnikCGLSteps.charDensity_s0`: Chen–Gupta–Li's Proposition 3.1 on `[5 / 7, 1201 / 1680]`, density step 0 *paper* ([note](../formalisations/chen-gupta-li-density.md))
- `LinnikCGLSteps.charDensity_s29`: Chen–Gupta–Li's Proposition 3.1 on `[163 / 210, 131 / 168]`, density step 29 *paper*
- `LinnikCGLSteps.charDensity_inT`: Ingham's last step at `ε = 1/400000` *paper* ([note](../formalisations/chen-gupta-li-density.md))

#### `LinnikCGLSym`: The support of `J` in `v₂/v₁`, and the cyclic symmetry of `I′` (the `S₃` side)

- `LinnikCGLSym.prop71r`: Their Proposition 7.1 with the support of `J` in `v₂/v₁` kept ([note](../formalisations/chen-gupta-li-density.md))
- `LinnikCGLSym.Ip_cyc`: The cyclic symmetry
- `LinnikCGLSym.sum_le_three_mul`: The reduction to `|m₂|` largest

#### `LinnikCGLT101`: Their Theorem 10.1 (Heath-Brown) displayed, and their Lemma 10.6 (the `S₃` side)

- `LinnikCGLT101.sum_sq_R2_eq`: The square of `R₂`, expanded
- `LinnikCGLT101.lemma106`: Their Lemma 10.6

#### `LinnikCGLTail`: The terms `|n| > N₀` of their `Σ_II` and the range `|ξ| > X` of `ĝ_a`, by the decay premise

- `LinnikCGLTail.sum_integral_Phi_tail_le`: The terms `|n| > N₀`
- `LinnikCGLTail.setIntegral_ga_tail_le`: The range `|ξ| > X`

#### `LinnikCGLTrace`: Chen–Gupta–Li's `S₃` at one point per character (the `S₃` side)

- `LinnikCGLTrace.S3_eq_cube`: `S₃` as a cubic trace
- `LinnikCGLTrace.Em_eq`: A Gram entry less its main term
- `LinnikCGLTrace.S3_eq_Fm`: Chen–Gupta–Li's `S₃` at one point per character

#### `LinnikCGLTrunc`: The truncation in `m` and their `I′_{m⃗}` (the `S₃` side)

- `LinnikCGLTrunc.sum_FmT_cube`: The truncated cubic trace as a sum of their `I′`
- `LinnikCGLTrunc.norm_Fm_sub_FmT_le`: The tail beyond `M`
- `LinnikCGLTrunc.S3_trunc`: Their (7.1) at one point per character, before the triangle inequality

#### `LinnikChar`: The bound for one character with the weight `e^{−n/x}`

- `Linnik.perron_exp`: Perron's formula for `e^{−n/x}`
- `Linnik.logDeriv_LFunction_le`: `L′/L(·, χ)` where `L(·, χ)` has no zero in one disc
- `Linnik.norm_Sx_le`: The bound for one character

#### `LinnikDeduction`: Linnik's theorem from a density estimate over the characters mod `q`

- `Linnik.totient_mul_SAP`: Orthogonality
- `Linnik.re_Sx_one_ge`: The trivial character
- `Linnik.SAP_le_of_noPrime`: A class with no prime up to `Y`
- `Linnik.error_le`: The characters other than the trivial one
- `Linnik.total_le`: The sizes
- `Linnik.prime_in_class`: A prime in the class up to `10x log x`
- `Linnik.linnik_of_charDensity`: Linnik's theorem from a density estimate over the characters mod `q` *paper*
- `Linnik.charDensity_twelve`: The trivial density from the half-plane
- `Linnik.linnik_twelve`: Linnik's theorem with exponent `12 + η`, from the half-plane alone *paper*

#### `LinnikDensity`: Density over the characters mod `q` from a bound on the critical line

- `LinnikDensity.class1_count`: The polynomial class ([note](../formalisations/ingham-density.md))
- `LinnikDensity.class2_count`: The integral class
- `LinnikDensity.count_nontrivial`: The two classes at one modulus
- `LinnikDensity.charDensity_of_LBound`: Density over the characters from a uniform critical-line bound
- `LinnikDensity.charDensity_of_critBound`
- `LinnikDensity.linnik_of_critBound`: Linnik's theorem from a uniform critical-line bound

#### `LinnikDetect`: Zero detection for `L(s, χ)`, `χ ≠ 1`

- `LinnikDetect.LSeries_aXχ`: `Σ χ(n)a_n n^{−s} = M_X(s, χ)L(s, χ)` on `Re s > 1`.
- `LinnikDetect.detect_identityχ`: The identity at a zero
- `LinnikDetect.dichotomy`: The dichotomy at a zero ([note](../formalisations/chen-gupta-li-density.md))

#### `LinnikDual`: The dual sums as polynomials at the points of the first character, and the kernel of a pair

- `LinnikReflect.pair_kernel_one`: The kernel on the first line
- `LinnikReflect.pair_kernel_two`: The kernel on the second line

#### `LinnikFE`: The functional equation of `L(s, χ)` on vertical lines

- `LinnikFE.rootNumber_inv`: `ε(χ⁻¹) = conj ε(χ)`.
- `LinnikFE.rootNumber_mul_inv`: For primitive `χ`, `ε(χ)ε(χ⁻¹) = 1`
- `LinnikFE.norm_rootNumber`: `|ε(χ)| = 1` for primitive `χ`
- `LinnikFE.norm_Gamma_mul_sin_le`: `|Γ(σ + it)sin(π(σ + it)/2)| ≤ 3(e⁴|σ + it|)^{σ − 1/2}` for `σ ≥ 1/2` ( `Subconvexity.norm_Gamma_mul_le_of`, as its `norm_Gamma_mul_cos_le`).
- `LinnikFE.norm_LFunction_one_sub_le`: The left line from the right one, for `L(s, χ)`

#### `LinnikFourth`: The hybrid fourth moment of `L(½ + it, χ)` over the characters mod `q`

- `LinnikFourth.norm_LFunction_four_le`: `|L(1/2 + it, χ)|⁴ ≤ 2|D(1/2 + it, χ)|² + 2|D(1/2 − it, χ⁻¹)|²` ([note](../formalisations/hybrid-fourth-moment.md))
- `LinnikFourth.sum_norm_Pd_sq_le`: Large values of `P` at one point per character ([note](../formalisations/hybrid-fourth-moment.md))
- `LinnikFourth.afeJ_split`: The split of `J` ([note](../formalisations/hybrid-fourth-moment.md))
- `LinnikFourth.sum_norm_afeD_sq_le`: The second moment of `D` at one modulus ([note](../formalisations/hybrid-fourth-moment.md))
- `LinnikFourth.fourth_moment_primitive`: The hybrid fourth moment at one modulus, for primitive characters ([note](../formalisations/hybrid-fourth-moment.md))
- `LinnikFourth.fourth_moment`: The hybrid fourth moment over the characters mod `q` *paper* ([note](../formalisations/hybrid-fourth-moment.md))

#### `LinnikG7`: Linnik's theorem with exponent `2.3334 + ε` from the curve `g7d`, by the classical deduction

- `LinnikG7.charDensity_g7d`: The density estimate of the curve `g7d`
- `LinnikG7.linnik_g7d`: Linnik's theorem with exponent `11667/5000 + η` *paper* ([note](../formalisations/chen-gupta-li-density.md))

#### `LinnikGRH`: GRH for every Dirichlet L-function gives the density hypothesis `CharDensity 2 0 1`, and so Linnik's exponent `2 + η`

- `LinnikGRH.charDensity_two_of_GRH`: GRH for every Dirichlet character gives `Linnik.CharDensity 2 0 1`
- `LinnikGRH.linnik_two_of_GRH`: The consequence *paper*
- `LinnikGRH.linnik_two`: Linnik's theorem with every exponent above `2`, from GRH as L. Alpöge's Lean archive proves it *paper* ([note](../formalisations/alpoge-rh.md))

#### `LinnikGammaRatio`: Ratios of `Γ` on vertical lines, and the functional equation reflected to the modulus `q`

- `LinnikReflect.LFunction_eq_reflect`: The functional equation, reflected to the modulus `q`

#### `LinnikHalf`: The partial-summation bound for `L(½ + it, χ)` and Linnik's exponent `4 + η`

- `LinnikDensity.LFunction_split`: The split at `M`
- `LinnikDensity.norm_LFunction_half_le`: The partial-summation bound
- `LinnikDensity.critBoundχ_half`: `CritBoundχ (1/2)`, with constant `11`.
- `LinnikDensity.linnik_four`: Linnik's theorem with exponent `4 + η`

#### `LinnikHuxStep`: A step of Huxley's bound with parameters

- `LinnikHuxStep.class1_gen`: The polynomial class with Huxley's estimate on `[lo, hi]`
- `LinnikHuxStep.count_gen`: The range `[lo, hi]`
- `LinnikHuxStep.charDensity_gen`: A density estimate over the characters mod `q` with exponent `A` on `[lo, hi]` *paper* ([note](../formalisations/huxley-density.md))
- `LinnikHuxStep.charDensity_step'`: The step from the parameters ([note](../formalisations/huxley-density.md))

#### `LinnikHuxStepY`: The step of Huxley's bound with the detector's height as a parameter, class II empty under the Weyl bound

- `LinnikHuxStepY.charDensity_genY`: A density estimate over the characters mod `q` with exponent `A` on `[lo, hi]`, class II empty under the Weyl bound

#### `LinnikHuxley`: The power trick on `23/29 ≤ σ ≤ 11/12`, and Linnik's exponent `87/35 + η`

- `LinnikHuxley.power_count`: Large values of a power, one point per character
- `LinnikHuxley.class2_count_small`: The integral class with a short mollifier ([note](../formalisations/chen-gupta-li-density.md))
- `LinnikHuxley.class1_huxley`: The polynomial class with powers
- `LinnikHuxley.count_huxley`: The range `23/29 ≤ σ ≤ 11/12`
- `LinnikHuxley.charDensity_huxley`: A density estimate over the characters mod `q` with exponent `87/35` ([note](../formalisations/chen-gupta-li-density.md))
- `LinnikHuxley.linnik_eighty_seven_thirty_fifths`: Linnik's theorem with exponent `87/35 + η`, with no hypothesis

#### `LinnikHybrid`: The hybrid mean value over the characters mod `q`

- `LinnikHybrid.mean_value_row`: The mean value theorem with a row bound ([note](../formalisations/mean-values.md))
- `LinnikHybrid.sum_chars_norm_sq_le`: Orthogonality ([note](../formalisations/mean-values.md))
- `LinnikHybrid.mean_value_chars`: The hybrid mean value *paper* ([note](../formalisations/mean-values.md))
- `LinnikHybrid.large_values_chars`: Large values at one point per character *paper* ([note](../formalisations/mean-values.md))
- `LinnikHybrid.large_values_chars_off`: Large values off the line at one point per character ([note](../formalisations/hybrid-fourth-moment.md))

#### `LinnikIngham`: Ingham's density estimate over the characters mod `q`, and Linnik's exponent `36/13 + η`

- `LinnikIngham.class2_count_ingham`: The integral class, Ingham's way ([note](../formalisations/chen-gupta-li-density.md))
- `LinnikIngham.count_nontrivial_ingham`: The two classes at one modulus, Ingham's way
- `LinnikIngham.charDensity_ingham`: Ingham's density estimate over the characters mod `q`
- `LinnikIngham.linnik_thirtysix_thirteenths`: Linnik's theorem with exponent `36/13 + η`, with no hypothesis *paper*

#### `LinnikInghamC`: Ingham's density estimate with the detector's `c` as a parameter (a staircase below `3/4`)

- `LinnikInghamC.charDensity_ingham_c`: Ingham's density estimate with exponent `2 + 4c + 4ε` on `[1/2 + δ₀, σ₂]` *paper* ([note](../formalisations/ingham-density.md))

#### `LinnikLargeValues`: A large-values estimate of Huxley's shape over the characters mod `q`

- `LinnikReflect.kernel_sum_le`: The kernel sum of the Halász–Montgomery inequality
- `LinnikReflect.huxley_large_values`: Huxley's large-values estimate over the characters mod `q` ([note](../formalisations/huxley-density.md))

#### `LinnikLindelof`: A Lindelöf bound for `L(s, χ)` on `Re s > 11/12`, uniformly in the modulus

- `LinnikLindelof.norm_LFunction_le_zeta32`: `‖L(s, χ)‖ ≤ ζ(3/2)` on `Re s ≥ 3/2`.
- `LinnikLindelof.inv_norm_LFunction_le_zeta32`: `‖L(s, χ)‖⁻¹ ≤ ζ(3/2)` on `Re s ≥ 3/2`, from `1/L(s, χ) = Σ χ(n)μ(n)n^{−s}`.
- `LinnikLindelof.logDeriv_le_interp`: The interpolated bound on `L′/L`
- `LinnikLindelof.lindelof`: A Lindelöf bound for `L(s, χ)`, uniformly in the modulus *paper* ([note](../formalisations/chen-gupta-li-density.md))

#### `LinnikMoment`: Third-moment bounds for the largest singular value

- `LinnikMoment.moment_three`: The simple bound at `r = 3`
- `LinnikMoment.moment_three_chars`: The simple bound at `r = 3` over the characters mod `q`
- `LinnikMoment.refined_moment`: Chen–Gupta–Li's Lemma 4.2 ([note](../formalisations/chen-gupta-li-density.md))
- `LinnikMoment.refined_moment_cube`: Lemma 4.2 cubed
- `LinnikMoment.refined_moment_chars`: Chen–Gupta–Li's Lemma 4.2 over the characters mod `q`

#### `LinnikOffDiag`: `L(s, χ)` on the line `Re s = 1/12 − δ` and the off-diagonal sums

- `LinnikOffDiag.left_line`: The left line for every character `χ ≠ 1`, uniformly in the modulus
- `LinnikOffDiag.norm_offK_le`: The off-diagonal bound *paper* ([note](../formalisations/halasz-montgomery.md))

#### `LinnikPoints`: Large values at several points per character

- `LinnikPoints.large_values_points`: Large values at several points per character

#### `LinnikPower`: The divisor bound, powers of Dirichlet polynomials and the Halász–Montgomery inequality

- `LinnikPower.card_divisors_le`: The divisor bound
- `LinnikPower.pv_pow`: The power of a Dirichlet polynomial ([note](../formalisations/huxley-density.md))
- `LinnikPower.hm_duality`: The Halász–Montgomery duality inequality over the characters mod `q` ([note](../formalisations/halasz-montgomery.md))

#### `LinnikStairs7`: The staircase of the Weyl-conditional route (Ingham steps on `[4/7, 5/7]`, Huxley's on `[16/21, 11/12]`)

- `LinnikStairs7.charDensity_in7_0`: Ingham's step `0` *paper* ([note](../formalisations/ingham-density.md))
- `LinnikStairs7.charDensity_in7_18`: Ingham's step `18` *paper* ([note](../formalisations/ingham-density.md))
- `LinnikStairs7.charDensity_hx7_5`: Huxley's step `5` *paper* ([note](../formalisations/huxley-density.md))
- `LinnikStairs7.charDensity_hx7_19`: Huxley's step `19` *paper*
- `LinnikStairs7.charDensity_hy_0`: The step `0` above `5/6`, under `PYWeyl`
- `LinnikStairs7.charDensity_hy_top`: The last step, extended to `σ ≤ 1`, under `PYWeyl`

#### `LinnikStep`: A step of Huxley's bound, exponent `101/50` on `5/6 ≤ σ ≤ 11/12`

- `LinnikStep.class1_step`: The polynomial class with Huxley's estimate on `5/6 ≤ σ ≤ 11/12`
- `LinnikStep.count_step`: The range `5/6 ≤ σ ≤ 11/12`
- `LinnikStep.charDensity_step`: A density estimate over the characters mod `q` with exponent `101/50` on `5/6 ≤ σ ≤ 1` *paper* ([note](../formalisations/huxley-density.md))

#### `LinnikSubconvex`: `|L(1/2 + it, χ)| ≪ (q(|t| + 2))^{5/24+ε}` uniformly in `q`, and Linnik's exponent `17/6 + η`

- `LinnikSubconvex.primitive_bound`: Subconvexity for primitive characters, uniformly in the modulus
- `LinnikSubconvex.prod_primeFactors_le`: `∏_{p | q}(1 + p^{−1/2}) ≤ 2^{⌈e^{1/ε}⌉}q^ε` for `q ≥ 1` and `ε > 0`
- `LinnikSubconvex.critBoundχ`: The bound on the critical line for every character `χ ≠ 1`, uniformly in the modulus
- `LinnikSubconvex.linnik_seventeen_sixths`: Linnik's theorem with exponent `17/6 + η`, with no hypothesis

#### `LinnikTwelve`: The power trick on `3/4 ≤ σ ≤ 11/12` with the estimate, and Linnik's exponent `12/5 + η`

- `LinnikTwelve.class1_twelve`: The polynomial class with Huxley's estimate ([note](../formalisations/chen-gupta-li-density.md))
- `LinnikTwelve.count_twelve_fifths`: The range `3/4 ≤ σ ≤ 11/12`
- `LinnikTwelve.charDensity_twelve_fifths`: A density estimate over the characters mod `q` with exponent `12/5` ([note](../formalisations/chen-gupta-li-density.md))
- `LinnikTwelve.linnik_twelve_fifths`: Linnik's theorem with exponent `12/5 + η`, with no hypothesis *paper*

#### `LinnikTwelveBins`: One block and one bin by the large-values estimate, and Ingham's method at `c = 1/10`

- `LinnikTwelve.block_bin_hux`: One dyadic block and one bin, by Huxley's estimate
- `LinnikTwelve.count_middle_c10`: The range `7/12 ≤ σ ≤ 3/4` at `Q = q(T + 6)`

#### `LinnikTwelveSizes`: One block and one bin as a power of `Q` on `3/4 ≤ σ ≤ 11/12`

- `LinnikTwelve.term1_le`: The first term
- `LinnikTwelve.term2_le`: The second term

#### `LinnikWeighted`: The Halász–Montgomery inequality with a smooth weight, its kernel through the primitive

- `LinnikReflect.hm_duality_W`: The Halász–Montgomery inequality with the weight `W(n) = e^{−n/U} − e^{−2n/U}` *paper* ([note](../formalisations/halasz-montgomery.md))
- `LinnikReflect.norm_hTerm_le_reflect`: The reflected kernel bound for one pair ([note](../formalisations/halasz-montgomery.md))
- `LinnikReflect.huxley_core`: The product trick against the large values

#### `LinnikWeyl`: The integral class is empty under a pointwise bound on the critical line

- `LinnikWeyl.class2_empty`: The integral class is empty under a pointwise bound

#### `LinnikWeylBridge`: `PYWeyl` contains `WeylBound`: the Weyl bound for every character gives the Weyl bound for ζ

- `LinnikWeylBridge.weylBound_of_PYWeyl`: `LinnikWeyl.PYWeyl` (all moduli, jointly in `q` and `t`) gives `CrossCriteria.WeylBound` (ζ alone), by its case `q = 1`.

#### `Littlewood`: Littlewood's bounds for `L(1, χ)` at the real characters

- `Littlewood.norm_LSeries_le_of_sum_le`: Partial summation for an L-series ([note](../formalisations/d2-density.md))
- `Littlewood.logDeriv_le_loglog_of`: The log-derivative on `(1, 2]`, uniformly in the modulus, from a bound on `ψ(x, χ)`
- `Littlewood.logDeriv_le_loglog`: `L′/L(σ, χ) ≪ log log q` on `(1, 2]`
- `Littlewood.norm_LFunction_le_real`: `|L(σ, χ)| ≤ σ/(σ − 1)` and `1/|L(σ, χ)| ≤ σ/(σ − 1)` for `σ > 1`, from the partial sums of `χ` and of `χμ`, each at most `t` in absolute value.
- `Littlewood.abs_log_norm_LFunction_one_le_of`: Littlewood's argument
- `Littlewood.abs_log_norm_LFunction_one_le`: Littlewood's bounds for `L(1, χ)`
- `Littlewood.norm_LFunction_one_le`: `L(1, χ) ≪ log log q`
- `Littlewood.norm_LFunction_one_ge`: `L(1, χ) ≫ 1/log log q`
- `Littlewood.norm_logDeriv_one_le`: `L′/L(1, χ) ≪ log log q`

#### `LittlewoodSharp`: Littlewood's bounds for `L(1, χ)` with explicit constants, for every Dirichlet character

- `LittlewoodSharp.norm_LFunction_one_bounds_of`: `e^{−bd} ≤ |L(1, χ)| ≤ e^{bd}`
- `LittlewoodSharp.norm_LFunction_one_bounds_sharp`: Littlewood's bounds with explicit constants, for every Dirichlet character ([note](../formalisations/class-number-one.md))

#### `LogDerivDisc`: The log-derivative of a function with no zero in a half-plane, by the disc step

- `LogDerivDisc.disc_point_ball`: The disc step
- `LogDerivDisc.logDeriv_le_ball`: The log-derivative of an entire function with no zero in one disc
- `LogDerivDisc.logDeriv_le_uniform_of`: The log-derivative of an entire function in a zero-free half-plane, with its constants

#### `LogDerivKV`: R4a: the log-derivative bound on the Korobov–Vinogradov region

- `LogDerivKV.logDerivBnd_KV`: R4a: `ζ'/ζ = O((log|t|)³)` on the Korobov–Vinogradov region

#### `LonelyJoins`: The lonely primes joined to the library: their half has the error exponent `Θ`, and they fill short windows

- `LonelyJoins.isBigO_of_sub_half`: Telescoping
- `LonelyJoins.lonely_weight_isBigO_iff`: The error of the lonely primes' half has the exponent `Θ`
- `LonelyJoins.rh_iff_lonely_weight`: RH holds exactly when the lonely primes carry half of `x` to within `x^{½+ε}`
- `LonelyJoins.lonely_in_window`: A lonely prime in every short window

#### `LonelyPrimes`: The frontier of the orbit lattice: the primes above `N/2`, always some and asymptotically half

- `LonelyPrimes.lonely_iff`: A prime `p ≤ N` has no multiple `kp ≤ N` with `k ≥ 2` exactly when `N/2 < p`.
- `LonelyPrimes.exists_lonely`: Every stage has a lonely prime
- `LonelyPrimes.lonely_pos`: The lonely primes are never absent
- `LonelyPrimes.tendsto_lonely_ratio`: The lonely primes are asymptotically half of the primes
- `LonelyPrimes.lonely_ratio_pos`: The lonely proportion is bounded below at every stage

#### `LucasWitness`: Lucas's primality test with small witnesses

- `LucasWitness.prime_iff_exists_lucas_le_rpow`: Lucas's test with small witnesses
- `LucasWitness.prime_iff_exists_lucas_le_safe`: Lucas's test for `2r + 1` in polynomial time

#### `MediumPNTW`: PNT+'s contour bounds for a zero-free region of general width

- `MediumPNTW.GenPNTW'`: Generic PNT from a width-`D` region, with the small-height abscissa given
- `MediumPNTW.GenPNTWNoEps`: Generic PNT from a width-`D` region, without `1/ε` on the left
- `MediumPNTW.GenPNTW`: Generic PNT from a width-`D` region

#### `MertensChi`: Mertens' function twisted by a character, uniformly in the modulus

- `MertensChi.LSeries_fχμ`: `L(χμ, s) = 1/L(s, χ)` on `Re s > 1` (Mathlib's `LSeries.mul_mu_eq_one`).
- `MertensChi.norm_sum_le_of`: Perron's formula with a Lindelöf bound
- `MertensChi.norm_sum_le`: Mertens' function twisted by a character, uniformly in the modulus
- `MertensChi.isBigO`: For one character `χ ≠ 1`

#### `MertensExponent`: Mertens' function in a zero-free half-plane, and `Θ` as its exponent

- `MertensExponent.mertens_isBigO_of_zeroFree`: Mertens' function in a zero-free half-plane
- `MertensExponent.mertens_isBigO_eleven_twelfths`: `M(x) = O(x^{11/12+η})`
- `MertensExponent.mertens_isBigO_Theta`: `M(x) = O(x^{Θ+η})`
- `MertensExponent.mertens_omega_Theta`: `M(x) = Ω±(x^{Θ−η})`
- `MertensExponent.rh_iff_Theta_eq_half`: `RH ⟺ Θ = ½`
- `MertensExponent.rh_iff_mertens`: Littlewood's criterion
- `MertensExponent.limsup_mexpo`: The exponent of Mertens' function is `Θ`
- `MertensExponent.moebius_tendsto_of_Theta_lt`: `Σ μ(n) n^{−s}` converges for `Re s > Θ`
- `MertensExponent.moebius_not_tendsto_of_lt_Theta`: `Σ μ(n) n^{−s}` diverges for `Re s < Θ`
- `MertensExponent.moebiusAbscissa_eq_Theta`: The abscissa of convergence of `Σ μ(n) n^{−s}` is `Θ`

#### `MillerTest`: Miller's primality test with small bases

- `MillerTest.strongProbablePrime_of_prime`: Every odd prime passes
- `MillerTest.exists_witness_le`: Miller's test with small bases
- `MillerTest.prime_iff_forall_strongProbablePrime`: Miller's test, deterministic

#### `ModelMoments`: The main-term moments are the random model's (milestone B3, unconditional)

- `ModelMoments.moment_pos_model`: B3, positive discriminants ([note](../formalisations/d2-density.md))
- `ModelMoments.moment_neg_model`: B3, negative discriminants ([note](../formalisations/d2-density.md))

#### `ModelTrunc`: Model-side truncation (unconditional)

- `ModelTrunc.moment_A_tendsto`: Model-side `L^k` convergence ([note](../formalisations/d2-density.md))

#### `MomentConv`: Method of moments on `ℝ` (milestone B1, unconditional)

- `MomentConv.ext_of_moments`: Determinacy by moments ([note](../formalisations/d2-density.md))
- `MomentConv.tendsto_of_moments`: Method of moments (B1, unconditional) ([note](../formalisations/d2-density.md))

#### `NoAtoms`: The random model has no atoms

- `NoAtoms.ν_singleton`: No atoms ([note](../formalisations/d2-density.md))

#### `PNTKV`: The prime number theorem with the Korobov–Vinogradov error term

- `PNTKV.PNT_KV`: The prime number theorem with the Korobov–Vinogradov error term

#### `PNTMertens`: Mertens' second theorem with Euler's constant

- `PNTMertens.E₂Λ.abs_le`: The error in Mertens' second theorem
- `PNTMertens.sum_mangoldt_div_log_eq`: Mertens' second theorem with Euler's constant

#### `PNTProgressions`: The prime number theorem in progressions

- `PNTProgressions.sum_dvd_le_log`: `Σ_{n ≤ N, p ∣ n} Λ(n) ≤ log N` for a prime `p`
- `PNTProgressions.sum_not_coprime_le`: `Σ_{n ≤ N, (n, q) > 1} Λ(n) ≤ ω(q) log N` for `q ≠ 0`.
- `PNTProgressions.psiChi_one`: `ψ(x, χ)` for the trivial character mod `q`
- `PNTProgressions.psiAP_eq_sum`: Orthogonality
- `PNTProgressions.psiAP_isBigO`: The prime number theorem in progressions modulo every `q`

#### `ProdWeights`: Independent selections as weighted finite sums

- `ZetaBalance.ProdWeights.ind_le_sum_powersetCard`: Counting tail ([note](../formalisations/alpoge-rh.md))

#### `PsiExponent`: The exponent of the error in the prime number theorem

- `PsiExponent.Theta_le`: `Θ ≤ 11/12`
- `PsiExponent.half_le_Theta`: `½ ≤ Θ`
- `PsiExponent.zeta_ne_zero_of_Theta_lt`: `ζ(s) ≠ 0` for `Re s > Θ`.
- `PsiExponent.psi_isBigO_Theta`: The upper half
- `PsiExponent.psi_omega_Theta`: The lower half
- `PsiExponent.limsup_expo`: The exponent of the error in the prime number theorem is `Θ`

#### `QuadClassNumber`: Class numbers, the least inert and split primes and the Euler–Kronecker constant of a quadratic field

- `QuadClassNumber.classNumber_ge`: The class number of an imaginary quadratic field, from below
- `QuadClassNumber.classNumber_le`: The class number of an imaginary quadratic field, from above
- `QuadClassNumber.classNumber_ge_sqrt`: Door 4(b)'s bound for imaginary quadratic fields
- `QuadClassNumber.regulator_mul_classNumber_ge`: The class number and regulator of a real quadratic field, from below
- `QuadClassNumber.regulator_mul_classNumber_le`: The class number and regulator of a real quadratic field, from above
- `QuadClassNumber.regulator_mul_classNumber_ge_sqrt`: Door 4(b)'s bound for real quadratic fields
- `QuadClassNumber.classNumber_ge_loglog`: Door 4(b)'s bound for imaginary quadratic fields, in the form `c√|D_K|/log log |D_K|`
- `QuadClassNumber.regulator_mul_classNumber_ge_loglog`: Door 4(b)'s bound for real quadratic fields, in the form `c√D_K/log log D_K`
- `QuadClassNumber.exists_inert_le`: An inert prime below `C_A(log(|D_K| + 2))^A`
- `QuadClassNumber.exists_split_le`: A split prime below `C_A(log(|D_K| + 2))^A`
- `QuadClassNumber.exists_inert_le_13`: An inert prime below `10²⁹⁸(log(|D_K| + 2))¹³`
- `QuadClassNumber.exists_split_le_13`: A split prime below `10²⁹⁸(log(|D_K| + 2))¹³`
- `QuadClassNumber.eulerKronecker`: The Euler–Kronecker constant of a quadratic field

#### `QuadKronecker`: The Kronecker character of a quadratic field

- `QuadKronecker.jacBot_natCast`
- `QuadKronecker.jacTop_natCast`
- `QuadKronecker.jacobiSym_natAbs`: For `d ≡ 1 (mod 4)` and an odd prime `p`, `J(p | |d|) = J(d | p)`.
- `QuadKronecker.jacobiSym_two_natAbs`: For `d ≡ 1 (mod 4)`, `J(2 | |d|)` is `1` if `d ≡ 1 (mod 8)` and `−1` if `d ≡ 5 (mod 8)`.
- `QuadKronecker.dedekindZeta_eq`: `ζ_K = ζ·L(·, χ)`
- `QuadKronecker.ne_one_of_eq`: A character in a factorization `ζ_K = ζ·L(·, χ)` is not trivial
- `QuadKronecker.type_one`: The splitting law, `d ≡ 1 (mod 4)`
- `QuadKronecker.type_two_three`: The splitting law, `d ≡ 2, 3 (mod 4)`
- `QuadKronecker.exists_kronecker`: The Kronecker character of a quadratic field
- `QuadKronecker.classNumber_formula`: The class number formula for every imaginary quadratic field, with its Kronecker character ([note](../formalisations/class-number-one.md))

#### `QuadPrincipal`: Principal ideals of prime norm in an imaginary quadratic field

- `QuadPrincipal.abs_discr_le_of_norm`: An element of `𝓞 K` of prime norm `p` (up to sign) forces `|D_K| ≤ 4p` ([note](../formalisations/class-number-one.md))
- `QuadPrincipal.classNumber_eq_one_of_inert`: Class number one from inert primes ([note](../formalisations/class-number-one.md))

#### `QuadRing`: The ring of integers of a quadratic field

- `QuadRing.int_of_mul_sq`: If `d` is squarefree and `d r² ∈ ℤ`, then `r ∈ ℤ`.
- `QuadRing.exists_eq`: Every element of `K` is `a + bs`
- `QuadRing.minpoly_eq`: The minimal polynomial of `a + bs`, `b ≠ 0`, is `X² − 2aX + (a² − db²)`
- `QuadRing.isIntegral_iff`: Integrality of `a + bs`
- `QuadRing.discr_eq_of_basis`: If `(1, θ)` is a `ℤ`-basis of `𝓞 K` with `θ² = c + eθ`, then `D_K = 4c + e²`
- `QuadRing.span_θ₁`: Every integer of `K` is `u + vθ`
- `QuadRing.adjoin_θ₁`: `𝓞 K = ℤ[θ]`
- `QuadRing.discr_θ₁`: The discriminant is `d`
- `QuadRing.minpoly_θ₁`: The minimal polynomial of `θ = (1 + s)/2` over `ℤ` is `X² − X − (d − 1)/4`
- `QuadRing.span_θ₂`
- `QuadRing.adjoin_θ₂`: `𝓞 K = ℤ[s]`
- `QuadRing.discr_θ₂`: The discriminant is `4d`
- `QuadRing.minpoly_θ₂`: The minimal polynomial of `s` over `ℤ` is `X² − d`
- `QuadRing.exists_sqrt`: Every quadratic field contains a square root `s` of a squarefree integer `d ≠ 1` ([note](../formalisations/class-number-one.md))

#### `QuadSplit`: The splitting law in a quadratic field

- `QuadSplit.split_of_factors`
- `QuadSplit.ramified_of_factors`
- `QuadSplit.inert_of_factors`
- `QuadSplit.split_of_root`: The splitting law from the roots mod `p`
- `QuadSplit.ramified_of_root`
- `QuadSplit.inert_of_no_root`
- `QuadSplit.ramified_of_dvd₂`: `p ∣ d`
- `QuadSplit.ramified_two₂`: `2` ramifies.
- `QuadSplit.split₂`: `p` odd, `p ∤ d`, `d` a square mod `p`
- `QuadSplit.inert₂`: `d` not a square mod `p`
- `QuadSplit.ramified_of_dvd₁`: `p` odd, `p ∣ d`
- `QuadSplit.split₁`: `p` odd, `p ∤ d`, `d` a square mod `p`
- `QuadSplit.inert₁`: `d` not a square mod `p`
- `QuadSplit.split_two₁`: `d ≡ 1 (mod 8)`
- `QuadSplit.inert_two₁`: `d ≡ 5 (mod 8)`

#### `QuantMoments`: Quantitative moments, uniform in `P ⊆ [1, y]` (unconditional)

- `QuantMoments.moment_quant_pos`: Quantitative moments, positive fundamental discriminants ([note](../formalisations/d2-density.md))
- `QuantMoments.moment_quant_neg`: Quantitative moments, negative fundamental discriminants ([note](../formalisations/d2-density.md))

#### `RHHarvest`: The corollaries of the top: RH and GRH through the library's zero-free half-planes

- `HalfPlaneGRH.RHandGRH.LFunction_ne_zero`: GRH: no zero of `L(s, χ)` on `Re s > 1/2`
- `HalfPlaneGRH.RHandGRH.riemannZeta_ne_zero`: RH: no zero of `ζ` on `Re s > 1/2`
- `HalfPlaneGRH.RHandGRH.weylBound`: Weyl's bound
- `HalfPlaneGRH.RHandGRH.zeta_bound`: `ζ(s)` and `1/ζ(s)` are `≪ |t|^ε` on `Re s ≥ σ₀ > 1/2`
- `HalfPlaneGRH.RHandGRH.short_primes`: Primes in short intervals
- `HalfPlaneGRH.RHandGRH.psi_isBigO`: The prime number theorem with a square-root error
- `HalfPlaneGRH.RHandGRH.psiChi_isBigO`: `ψ(x, χ) = O(x^{1/2+η})`
- `HalfPlaneGRH.RHandGRH.psiAP_isBigO`: The prime number theorem in progressions with a square-root error
- `HalfPlaneGRH.RHandGRH.divisor_isBigO`: The divisor problems
- `HalfPlaneGRH.RHandGRH.squarefree_isBigO`: Squarefree numbers
- `HalfPlaneGRH.RHandGRH.corollaries`: The corollaries of the top

#### `RHJoinsLinnik`: The rebuild's Riemann hypothesis, in the words of the Linnik results

- `LinnikGRH.dirichletRH_of_rhAndGRH`: GRH from the rebuild, in the archive's words ([note](../formalisations/alpoge-rh.md))

#### `RandModel`: Lamzouri's random model for `L'/L(1, χ_D)` (milestone B2, unconditional)

- `RandModel.ae_tendsto_X` ([note](../formalisations/d2-density.md))
- `RandModel.integrable_exp_X`: Finite mgf ([note](../formalisations/d2-density.md))
- `RandModel.integrable_exp_abs_ν` ([note](../formalisations/d2-density.md))
- `RandModel.integrable_pow_ν`: Every moment of `ν` is finite. ([note](../formalisations/d2-density.md))

#### `SharpAdm`: Admissible designs

- `ZetaBalance.Setting.Ranks.wt0_antitone`: The step-0 weights are antitone ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.Adm.log_k_le`: `log k ≤ 6 log x`. ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.Adm.card_E_le`: `[E:ℚ] ≤ Σ_t a_t/x` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.Adm.log_g_mem`: `16x^ε ≤ log(g₀g₁) ≤ 17x^ε`, from `g_i ∈ [(kb)^8, 2(kb)^8]`. ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.Adm.lam_bounds`: The size of `Λ_u` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.Adm.lam_add_log_two_le`: `Λ_u + log 2 ≤ x` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.Adm.logM_cube_le`: `(log 4dM²)³ ≤ Λ_u` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.Adm.sum_natW_le`: (F): `|ν| = Σ_{ρ,i} ν_{ρ,i} ≤ 2Σ_t a_t` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.Adm.sum_wt0_le`: (F): `(ΣΛ)⁺ = max(0, Σ_{ρ,i} λ_{ρ,i}) ≤ 2Σ_t a_t` ([note](../formalisations/alpoge-rh.md))

#### `SharpBound`: The sharp frontier `SharpBound` and its bridge to `SixTermData` — CONDITIONAL on the half-plane

- `ZetaBalance.KFrame.frame_le_of_frameCond`: The frame loss from the frame condition ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpData.nonempty_sixTermData`: Sanity ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.rhAndGRH_of_sharpBound`: CONDITIONAL. The Riemann hypothesis for `ζ` and every Dirichlet `L`-function from the sharp frontier ([note](../formalisations/alpoge-rh.md))

#### `SharpChain`: The sharp frontier with the theta chain — CONDITIONAL on the half-plane

- `ZetaBalance.sharpBoundTheta_of_pinned`: The pinned frontier implies `SharpBoundTheta`. ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.rhAndGRH_of_sharpBoundPinned`: CONDITIONAL. RH and GRH from the pinned frontier ([note](../formalisations/alpoge-rh.md))

#### `SharpCores`: The pieces (T) and (F) + (V) for the construction

- `ZetaBalance.sharpPrimes`: (T) for the construction ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.sharpSlopeFV`: (F) + (V) for the construction ([note](../formalisations/alpoge-rh.md))

#### `SharpFrame`: The frame of the construction, from (NI)

- `ZetaBalance.SharpObj.frameExists_of`: An object of one word has a frame ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.frame_of_sharpNI`: The frame of the construction, from (NI) ([note](../formalisations/alpoge-rh.md))

#### `SharpInputs`: The six-term frontier from its inputs and its pieces — CONDITIONAL on the half-plane

- `ZetaBalance.sixTermBound_of_inputs`: The six-term frontier from the inputs and the pieces ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.rhAndGRH_of_inputs`: CONDITIONAL. RH and GRH from the inputs and the pieces ([note](../formalisations/alpoge-rh.md))

#### `SharpInterlace`: The design's weights interlace

- `ZetaBalance.Setting.Ranks.interlace`: The branching weight interlaces the column weight ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpDesign.PinnedTo.interlace`: A pinned word family's `λ_m` interlaces the translate's `σ` ([note](../formalisations/alpoge-rh.md))

#### `SharpMuMaxProof`: The maximal slope of the integral forms: `SharpMuMax`

- `ZetaBalance.sharpMuMax`: (SP3) **`SharpMuMax`**, at every admissible design (`ε₁ = 1`, `x₀ = 0`) ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.sharpRange_of_certSmall`: (SP4) **(R′) from small certificates alone** ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.frameLoss_of_sharpNI_cert`: The frame loss of the construction from (NI) and small certificates ([note](../formalisations/alpoge-rh.md))

#### `SharpNI`: The frame loss of the construction from (NI) and the range

- `ZetaBalance.frameLoss_of_sharpNI`: The frame loss of the construction from (NI) and the range ([note](../formalisations/alpoge-rh.md))

#### `SharpParams`: The design's parameters

- `ZetaBalance.Setting.DesignAdm.exists_design`: An admissible design at `x` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.sharpParams`: `SharpPieces.params` ([note](../formalisations/alpoge-rh.md))

#### `SharpPiecesProved`: The pieces of the frontier's proof that are proved

- `ZetaBalance.finiteClasses_proved`: The piece `FiniteClasses`, proved ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.formsLattice_proved`: The piece `FormsLattice`, proved ([note](../formalisations/alpoge-rh.md))

#### `SharpRangeCert`: The range (R′) of the frame loss from the gain's certificate

- `KLattice.exists_smul_sublattice`: Scaling a sublattice ([note](../formalisations/alpoge-rh.md))
- `KLattice.slopeLe_rescale_of_le_smul`: The range under a sandwich ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpObj.sourceRangeLe_of_muMaxLe`: The range of `M_ω` from its maximal slope and (F) + (V) ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpObj.rangeLe_of_cert`: (R′) from the range of `M_ω` and certificates ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.sharpRange_of_cert`: (R′) from the bound on `μ_max(M_ω)` and small certificates ([note](../formalisations/alpoge-rh.md))

#### `SharpTarget`: The target metric: the Petersson metric pushed through the period map

- `KLattice.norm_hom_le_of_coisometry`: The map of a co-isometry is a contraction ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.quotGram_spec`: The quotient metric is positive definite, and `P` a co-isometry for it ([note](../formalisations/alpoge-rh.md))

#### `ShortCharSums`: Short character sums

- `ShortCharSums.norm_sum_le`: Character sums, uniformly in the modulus
- `ShortCharSums.norm_sum_le_rpow`: Short character sums
- `ShortCharSums.norm_sum_le_mul`: Short character sums are `o(X)`
- `ShortCharSums.card_squares_sub_le`: Quadratic residues in short intervals

#### `ShortKV`: Primes in short intervals: the Korobov–Vinogradov input

- `ShortKV.zeroFreeXi_KV`: The Korobov–Vinogradov region as `ZeroFreeXi (3/4)` ([note](../formalisations/zeta-density.md))

#### `ShortPrimesHalfPlane`: The zero-free region `ZeroFreeXi α` from the zero-free half-plane instead of Korobov–Vinogradov

- `ShortPrimesHalfPlane.zeroFreeXi_of_halfplane`: The zero-free half-plane gives `ZeroFreeXi α` for every `α` (here `α < 1` is what `short_primes_of_density` takes), with no Korobov–Vinogradov input. ([note](../formalisations/zeta-density.md))

#### `ShortSieve525`: θ = 21/40: the certificate's 204 root cells

- `ShortSieve525.primes_525`: The lower bound for primes in short intervals at `θ = 21/40` from the certificate ([note](../formalisations/short-intervals.md))

#### `ShortSieveBuch`: Buchstab's identity and role reversals for the terms of the certificate

- `ShortSieveBuch.count_buchstab`: Buchstab's identity on a node ([note](../formalisations/short-intervals.md))
- `ShortSieveBuch.count_rev`: The role reversal on a node ([note](../formalisations/short-intervals.md))

#### `ShortSieveCertAsym`: The certificate's Type II decision on a node

- `ShortSieveCert.Sound.asym_of_tii`: The Type II decision ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.Sound.asym_of_g2`: The decision by Li's Lemma 4.1 ([note](../formalisations/short-intervals.md))

#### `ShortSieveCertBuch`: Buchstab's step on a certificate node

- `ShortSieveCert.Sound.buch`: The Buchstab child is sound ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.count_cons_of_implied`: An implied condition

#### `ShortSieveCertCell`: The certificate's root cells

- `ShortSieveCert.cell_eq_std` ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.StdInv.cell`: The cell keeps the standard nodes' invariant ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.CondsOK.cell`: The cell's conditions are not functions of the product alone ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.Sound.cell`: The cell is sound ([note](../formalisations/short-intervals.md))

#### `ShortSieveCertChain`: The chain bound of a dropped standard node

- `ShortSieveCert.dpRun_sound`: The programme is sound ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.evLe_rbG`: The run bounds of a chain are sound ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.chainDP_sound`: The chain bound is sound ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.Sound.OK_of_dropC`: A dropped standard node with the chain bound ([note](../formalisations/short-intervals.md))

#### `ShortSieveCertChain2`: The chain bound of a dropped node with two rough items

- `ShortSieveCert.Sound.OK_of_drop2C`: A dropped node with two rough items, with the chain bound ([note](../formalisations/short-intervals.md))

#### `ShortSieveCertCheck`: The certificate's checker

- `ShortSieveCert.chainTwo_sound`: The chain bounds of a node with two rough items are sound ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.run_sound`: The checker is sound ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.primes_of_certs`: Primes in short intervals from the certificates ([note](../formalisations/short-intervals.md))

#### `ShortSieveCertDec`: The certificate's decompositions of standard nodes

- `ShortSieveCert.StdInv.cons`: More conditions keep the invariant. ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.CondsOK.split`: A split keeps the conditions not functions of the product alone ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.OK_of_split`: A split's losses add up ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.StdInv.child`: The child keeps the invariant ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.CondsOK.child`: The child's conditions are not functions of the product alone ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.Sound.std_child`: The child's coordinates ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.Sound.OK_of_dec`: The decomposition of a standard node ([note](../formalisations/short-intervals.md))

#### `ShortSieveCertDrop`: The certificate's dropped boxes

- `ShortSieveCert.Sound.OK_of_drop`: A dropped standard node ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.omegaC_le_omUpK`: `omUpK` bounds `ω*` ([note](../formalisations/short-intervals.md))

#### `ShortSieveCertDrop2`: The certificate's dropped boxes with two rough items

- `ShortSieveCert.Sound.OK_of_drop2Q`: A dropped node with two rough items, its primes in a set ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.Sound.OK_of_drop2`: A dropped node with two rough items ([note](../formalisations/short-intervals.md))

#### `ShortSieveCertRev`: The certificate's role reversals

- `ShortSieveCert.StdInv.rev`: The reversed child keeps the invariant ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.CondsOK.rev`: The reversed child's conditions are not functions of the product alone ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.Sound.rev_child`: The reversed child's coordinates ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.Sound.OK_of_rev`: The role reversal of a standard node ([note](../formalisations/short-intervals.md))

#### `ShortSieveCertSem`: The certificate's coordinates on a node's terms

- `ShortSieveCert.Sound.cut_lt`: A cut of the box along the coordinate `j` at `p` ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.Sound.cut_ge`: A cut of the box along the coordinate `j` at `p` ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.Sound.OK_of_out`: An empty region has no loss ([note](../formalisations/short-intervals.md))

#### `ShortSieveCertSplit`: A certificate checked in parts

- `ShortSieveCert.run_up_of`: `run` on a moved end (`Cert.up`) from its condition and `run` on the child, the box with the end moved. ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.run_comb_of`: `run` on a combined constraint (`Cert.comb`) from `run` on the child, with the constraint added. ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.run_split_of`: `run` on a split by a constraint from its condition and `run` on the two children ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.run_cut_of`: `run` on a box cut from its condition and `run` on the two halves ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.run_dec_std_of`: `run` on Buchstab's step of a standard node from its Type I test and `run` on the child. ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.run_dec_two_of`: `run` on Buchstab's step on the last of two rough items from its Type I test and `run` on the child. ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.run_rev_std_of`: `run` on a role reversal of a standard node from its Type I test and `run` on the reversed child. ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.run_swap_of`: `run` on the swap of the two rough items from `run` on the swapped node. ([note](../formalisations/short-intervals.md))

#### `ShortSieveCertStd`: The standard nodes of the certificate

- `ShortSieveCert.itemsOK_std`: The items of a standard node
- `ShortSieveCert.buchRows_std`: The Buchstab child of a standard node is standard

#### `ShortSieveCertTwo`: Buchstab's step on the last rough item of a node

- `ShortSieveCert.Inv.cons`: More conditions keep the invariant. ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.StdInv.inv` ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.RevInv.inv` ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.Inv.last`: The child keeps the invariant ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.CondsOK.last`: The child's conditions are not functions of the product alone ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.itemsOK_last`: The child's items ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.Sound.OK_of_decL`: Buchstab's step on the last item ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.Sound.last_child`: The child's coordinates ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.count_swap` ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.Sound.swap`: The swapped node is sound ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.Inv.swap` ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.CondsOK.swap` ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.itemsOK_swap` ([note](../formalisations/short-intervals.md))
- `ShortSieveCert.itemsOK_rev`: The reversed node's items ([note](../formalisations/short-intervals.md))

#### `ShortSieveChain`: Sums over chains of decreasing primes

- `ShortSieveChain.chainSum_split`: A chain split at `a ≤ U` ([note](../formalisations/short-intervals.md))
- `ShortSieveChain.decSum_le`: The ordered sum ([note](../formalisations/short-intervals.md))
- `ShortSieveChain.sum_filter_strictAnti`: The tuples of a box as a chain ([note](../formalisations/short-intervals.md))
- `ShortSieveChain.sum_le_two_chains`: Two chains ([note](../formalisations/short-intervals.md))

#### `ShortSieveDrop`: Upper bounds for the certificate's dropped nodes in the comparison interval

- `ShortSieveDrop.count_le_drop1`: A dropped node with one rough item ([note](../formalisations/short-intervals.md))
- `ShortSieveDrop.count_le_drop2`: A dropped node with two rough items ([note](../formalisations/short-intervals.md))

#### `ShortSieveThree`: Li's third sum, split into the certificate's root cells

- `ShortSieveThree.primes_of_cells`: Primes in short intervals from the root cells ([note](../formalisations/short-intervals.md))

#### `ShortSieveTree`: The certificate's tree: what each decision proves

- `ShortSieveTree.OK_of_asym`: An asymptotic term has no loss
- `ShortSieveTree.OK_sub`: Buchstab's step
- `ShortSieveTree.OK_mono`: A larger loss.
- `ShortSieveTree.count_split`: Splitting a node by a condition ([note](../formalisations/short-intervals.md))

#### `ShortSieveTypeI`: Type I terms of the certificate and their asymptotic formula from Li's Lemmas 3.1 and 3.2

- `ShortSieveTypeI.abs_count_sub_le_typeI`: The asymptotic formula for a Type I term from Li's Lemmas 3.1 and 3.2 ([note](../formalisations/short-intervals.md))

#### `SieveAdCount`: The number of primes that a bound of the first term gives, and every `x ≥ K·q^L`

- `SieveAd.card_units_above`: The unit classes mod `Q` above a unit class mod `q`, for `q ∣ Q` *paper* ([note](../formalisations/harman-sieve.md))
- `SieveAd.count_of_large`: Every `x ≥ K·q^L`, from the count at `Q^L` for every large modulus *paper* ([note](../formalisations/harman-sieve.md))
- `SieveAd.count_large_bd`: The count at `x = q^L`, for large `q`, from a bound of the first term *paper* ([note](../formalisations/harman-sieve.md))
- `SieveAd.count_bd`: Every `x ≥ K'·q^L`, from a bound of the first term *paper*
- `SieveAd.count_large_pr`: The count at `x = q^L` from a search *paper*
- `SieveAd.count_pr`: Primes in every class, in number, from a search *paper*

#### `SieveAdCut`: The search led by hints with a cut of any cell of a box at any point is sound

- `SieveAd.pr_of_partDYS_at`: A part of the main search with cuts of any cell, for any route ([note](../formalisations/halasz-montgomery.md))

#### `SieveAdDefs`: A tree of Buchstab steps on boxes of cells, without Mathlib

- `SieveAd.Tree`: What is done with the term over a box. *paper*
- `SieveAd.ok`: The tree is valid on the box; `par` says that the term enters the sieve with the sign `+`, so that it may be dropped. *paper*
- `SieveAd.cost`: The cost of the tree on the box, in units of `1/K` *paper*

#### `SieveAdDir`: The search led by hints is sound

- `SieveAd.solveD_sound`: The search led by hints is sound ([note](../formalisations/harman-sieve.md))
- `SieveAd.rules_frozC`: The nodes of a tree over a frozen part, with the tests that read the frozen primes once for the tree ([note](../formalisations/harman-sieve.md))
- `SieveAd.bd_flipCostD`: The cost of a reversal through the largest prime, its tree searched by hints, bounds the term ([note](../formalisations/harman-sieve.md))
- `SieveAd.altFD_sound`: The hinted bound of the main search proves `PR`
- `SieveAd.rulesMP`: The nodes of the main tree, a dropped box's cost in one pass, bound the term
- `SieveAd.pr_of_partD`: A part of the main search ([note](../formalisations/halasz-montgomery.md))
- `SieveAd.pr_of_partD_at`: A part of the main search, for any route ([note](../formalisations/harman-sieve.md))

#### `SieveAdFamCore`: The two comparisons at a floor for a family of tuples of distinct primes, on bounds for its products

- `SieveAd.evJ_fam_fill_at`: The comparison with the rest among the tree's primes, for a family of tuples of distinct primes, for any route ([note](../formalisations/harman-sieve.md))
- `SieveAd.evJ_fam_two_at`: The comparison with the rest among the tuple's primes, for a family of tuples of distinct primes, for any route ([note](../formalisations/harman-sieve.md))

#### `SieveAdFamSet`: The terms at a floor of a family of tuples of distinct primes, in any order

- `SieveAd.evJ_famSet_at`: The terms at a floor of a family of tuples of distinct primes are evaluated when its boxes are, for any route ([note](../formalisations/harman-sieve.md))

#### `SieveAdFast`: The tests in one pass are the tests

- `SieveAd.fillTestsF_eq`: The tests with no window in one pass are `fillTests` ([note](../formalisations/harman-sieve.md))
- `SieveAd.frozTestsC_okI`: The tests that read the frozen primes once for each tree imply `frozTests` ([note](../formalisations/harman-sieve.md))
- `SieveAd.frozTestsC_okJ`: The same for the terms at a floor. ([note](../formalisations/harman-sieve.md))

#### `SieveAdFill`: The tests with no window are sound

- `SieveAd.evJ_fill_core3`: The comparison with the rest among the tree's primes, on the sums of a box, the leaves cut in three, under more atoms ([note](../formalisations/halasz-montgomery.md))
- `SieveAd.fillTests_sound`: The tests with no window are sound ([note](../formalisations/harman-sieve.md))

#### `SieveAdFillCore`: The comparison with the rest among the tree's primes, on the sums of a box

- `SieveAd.evJ_fill_core`: The comparison with the rest among the tree's primes, on the sums of a box, under more atoms
- `SieveAd.evJ_two_core`: The comparison in two variables on the sums of a box, under more atoms
- `SieveAd.evJ_fill_core_at`: The comparison with the rest among the tree's primes, on the sums of a box, for any route ([note](../formalisations/harman-sieve.md))
- `SieveAd.evJ_two_core_at`: The comparison in two variables on the sums of a box, for any route ([note](../formalisations/harman-sieve.md))

#### `SieveAdFillDefs`: The test of the comparison with the rest among the tree's primes, and the tests with no window, without Mathlib

- `SieveAd.okJ3`: The test of the comparison with the rest among the tree's primes

#### `SieveAdFlip`: Role reversal through the largest prime, as an identity: the two inclusions

- `SieveAd.flip_cover`: The term of the box is at most the terms at the level over the frozen part *paper* ([note](../formalisations/harman-sieve.md))
- `SieveAd.flip_inject`: The terms at the level over the narrower frozen part are at most the term of the box *paper* ([note](../formalisations/harman-sieve.md))
- `SieveAd.inSlab_frozS_at`: The frozen part lies in the range of `r'`, for any route ([note](../formalisations/harman-sieve.md))
- `SieveAd.inSlab_frozS_inner_at`: The narrower frozen part lies in the range of `r'`, for any route ([note](../formalisations/harman-sieve.md))

#### `SieveAdFlipDefs`: The cost of the reversal of a box through its largest prime, without Mathlib

- `SieveAd.flipOK`: A box that may be reversed through its largest prime *paper* ([note](../formalisations/harman-sieve.md))

#### `SieveAdFlipPos`: The reversal of a box of the sign `+` through its largest prime, from the bound of a tree

- `SieveAd.bd_flip_core_pos`: The reversal of a box of the sign `+` through its largest prime, from the bound of a tree ([note](../formalisations/harman-sieve.md))
- `SieveAd.bd_flip_coreB`: The reversal through the largest prime, from the bound of a tree, for a box of either sign ([note](../formalisations/harman-sieve.md))

#### `SieveAdFlipSearch`: The search with the reversal of a box through its largest prime is sound

- `SieveAd.bd_flip_core`: The reversal through the largest prime, from the bound of a tree ([note](../formalisations/harman-sieve.md))
- `SieveAd.pr_of_kidsF_at`: A part of a search with the reversal through the largest prime, for any route ([note](../formalisations/harman-sieve.md))

#### `SieveAdFlipSum`: Role reversal through the largest prime, as an identity: the weights and the bound

- `SieveAd.froz_weight_le`: The weight of the narrower frozen part is at most `h₁/DEN` times the share of the box *paper*
- `SieveAd.bd_flip_neg`: The reversal bounds a term that needs an upper bound *paper*
- `SieveAd.bd_flip_pos`: The reversal bounds a term that needs a lower bound ([note](../formalisations/harman-sieve.md))
- `SieveAd.bd_flip_neg_at`: The reversal bounds a term that needs an upper bound, for any route ([note](../formalisations/harman-sieve.md))
- `SieveAd.bd_flip_pos_at`: The reversal bounds a term that needs a lower bound, for any route ([note](../formalisations/harman-sieve.md))
- `SieveAd.froz_weight_le_at`: The weight of the narrower frozen part, for any route ([note](../formalisations/harman-sieve.md))
- `SieveAd.shareLe_of_box_at`: The share of a box that may be dropped, for any route ([note](../formalisations/harman-sieve.md))

#### `SieveAdFroz`: A tree of Buchstab steps over a frozen part

- `SieveAd.famIR_eq`: The term on the multiples of `R`, as a sum over `n` *paper* ([note](../formalisations/harman-sieve.md))
- `SieveAd.famJR_eq`: The terms at a level on the multiples of `R`, as a sum over `n` *paper* ([note](../formalisations/harman-sieve.md))

#### `SieveAdFrozI`: The term of a chain's box over the frozen part, by the estimate in two variables

- `SieveAd.evIF_froz_two_at`: The term of a chain's box over the frozen part, by the estimate in two variables, for any route ([note](../formalisations/harman-sieve.md))

#### `SieveAdFrozJ`: The terms at a floor over the frozen part, as a family of tuples of distinct primes

- `SieveAd.evJF_frozP_at`: The terms at a floor over the frozen part with a cofactor of `t` primes are evaluated when the family's are, for any route ([note](../formalisations/harman-sieve.md))

#### `SieveAdFrozP`: The frozen part of a reversal as tuples of primes

- `SieveAd.evIF_frozS_at`: The term over the frozen part by the primes of the cofactor, for any route ([note](../formalisations/harman-sieve.md))
- `SieveAd.evJF_frozS_at`: The terms at a floor over the frozen part by the primes of the cofactor, for any route ([note](../formalisations/harman-sieve.md))

#### `SieveAdFrozRes`: The term of a chain's box over the frozen part, by the resonant window

- `SieveAd.evIF_froz_res`: The term of a chain's box over the frozen part, by the resonant window
- `SieveAd.evIF_froz_resT`: The term of a chain's box over the frozen part, when the resonant window's test passes the box `ch ++ β` ([note](../formalisations/halasz-montgomery.md))

#### `SieveAdFrozResCof`: The chain's cofactor over the frozen part, in the resonant window's rest

- `SieveAd.frozCof_facts`: The chain's cofactor over the frozen part is one prime
- `SieveAd.evIF_froz_resC`: The term of a chain's box over the frozen part, by the resonant window with the chain's cofactor in the rest ([note](../formalisations/halasz-montgomery.md))
- `SieveAd.evIF_froz_resTC`: The term of a chain's box over the frozen part, when the resonant window's test with the chain's cofactor passes the box `ch ++ β` ([note](../formalisations/halasz-montgomery.md))

#### `SieveAdFrozResCofG`: The chain's cofactor over the frozen part, in the rest of an estimate given as a hypothesis

- `SieveAd.evIF_froz_genC`: The term of a chain's box over the frozen part, by an estimate of the tuples with the chain's cofactor in the rest

#### `SieveAdFrozResG`: The term of a chain's box over the frozen part, by an estimate of the tuples given as a hypothesis

- `SieveAd.evIF_froz_gen`: The term of a chain's box over the frozen part, by an estimate of the tuples ([note](../formalisations/halasz-montgomery.md))

#### `SieveAdFrozResTree`: The trees over the frozen parts with the resonant window are sound

- `SieveAd.rules_frozResC`: The nodes of a tree over a frozen part, with the resonant window ([note](../formalisations/halasz-montgomery.md))
- `SieveAd.pr_of_partDR_at`: A part of the main search with the resonant window over the frozen parts, for any route ([note](../formalisations/halasz-montgomery.md))

#### `SieveAdFrozResY`: The window's test at the two corners of a box, over the frozen part, is sound

- `SieveAd.evIF_froz_resTY`: The term of a chain's box over the frozen part, when the window's test at the two corners passes the box `ch ++ β`

#### `SieveAdFrozResYTree`: The trees over the frozen parts with the window's test at the two corners are sound

- `SieveAd.pr_of_partDY_at`: A part of the main search with the window's test at the two corners over the frozen parts too, for any route ([note](../formalisations/halasz-montgomery.md))

#### `SieveAdFrozRole`: The two comparisons at a floor over the frozen part, on the cells and the slab

- `SieveAd.evJF_froz_fill_at`: The comparison with the rest among the tree's primes, over the frozen part, for any route ([note](../formalisations/harman-sieve.md))
- `SieveAd.evJF_froz_two_at`: The comparison with the rest among the tuple's primes, over the frozen part, for any route ([note](../formalisations/harman-sieve.md))

#### `SieveAdFrozTests`: The tests of the tree over the frozen part of a reversal are sound

- `SieveAd.frozTests_sound`: The tests of the tree over the frozen part are sound
- `SieveAd.frozTests_sound_at`: The tests of the tree over the frozen part are sound, for any route ([note](../formalisations/harman-sieve.md))

#### `SieveAdFrozTree`: The nodes of the tree of a reversed term over a frozen part

- `SieveAd.frozRules`: The nodes of the tree of a reversed term prove `PF` *paper* ([note](../formalisations/harman-sieve.md))
- `SieveAd.dJF_level`: The top of a reversed tree *paper*
- `SieveAd.frozSolve_sound_at`: The search over a frozen part is sound, for any route ([note](../formalisations/harman-sieve.md))
- `SieveAd.dJF_level_at`: The top of a reversed tree, for any route ([note](../formalisations/harman-sieve.md))

#### `SieveAdFull`: The estimate in two variables on tuples of primes with a given product, in no order

- `SieveAd.full2_core_at`: Tuples of primes with product in `(N₁, N₂]`, on exponents that pass the checks, for any route ([note](../formalisations/harman-sieve.md))

#### `SieveAdLeafDefs`: The leaves of the comparison in two variables cut in three, without Mathlib

- `SieveAd.leavesE`: The leaves of sizes `D₁`, `D₂` cut in three ([note](../formalisations/halasz-montgomery.md))

#### `SieveAdPlainDefs`: The tests, the reversal and its tree with the paper's conditions on the leaves alone, without Mathlib

- `SieveAd.Plain.okJ2`: The test of the comparison in two variables *paper*
- `SieveAd.Plain.okJ3`: The test of the comparison with the rest among the tree's primes *paper*
- `SieveAd.Plain.frozTests`: The tests of the tree over the frozen part *paper*
- `SieveAd.Plain.flipCostD`: The cost of the reversal of a box through its largest prime, the tree over the frozen part searched by hints *paper*

#### `SieveAdPlainDir`: The search led by hints is sound: the paper's conditions on the leaves alone

- `SieveAd.Plain.solveD_sound`: The search led by hints is sound *paper*
- `SieveAd.Plain.rules_frozC`: The nodes of a tree over a frozen part, with the tests that read the frozen primes once for the tree *paper*
- `SieveAd.Plain.bd_flipCostD`: The cost of a reversal through the largest prime, its tree searched by hints, bounds the term *paper*
- `SieveAd.Plain.altFD_sound`: The hinted bound of the main search proves `PR` *paper*
- `SieveAd.Plain.pr_of_partD`: A part of the main search *paper*

#### `SieveAdPlainFast`: The tests in one pass with the paper's conditions on the leaves alone

- `SieveAd.Plain.fillTestsF_eq`: The tests with no window in one pass are `fillTests` *paper*
- `SieveAd.Plain.frozTestsC_okI`: The tests that read the frozen primes once for each tree imply `frozTests` *paper*
- `SieveAd.Plain.frozTestsC_okJ`: The same for the terms at a floor. *paper*

#### `SieveAdPlainFill`: The tests with no window are sound: the paper's conditions on the leaves alone

- `SieveAd.Plain.fillTests_sound`: The tests with no window are sound *paper* ([note](../formalisations/harman-sieve.md))

#### `SieveAdPlainFillCore`: The comparison with the rest among the tree's primes, on the sums of a box: the paper's conditions on the leaves alone

- `SieveAd.Plain.evJ_fill_core`: The comparison with the rest among the tree's primes, on the sums of a box, under more atoms *paper*
- `SieveAd.Plain.evJ_two_core`: The comparison in two variables on the sums of a box, under more atoms *paper*

#### `SieveAdPlainFlipSearch`: The search with the reversal of a box through its largest prime is sound: the paper's conditions on the leaves alone

- `SieveAd.Plain.bd_flip_core`: The reversal through the largest prime, from the bound of a tree *paper*

#### `SieveAdPlainFrozTests`: The tests of the tree over the frozen part of a reversal are sound: the paper's conditions on the leaves alone

- `SieveAd.Plain.frozTests_sound`: The tests of the tree over the frozen part are sound *paper*

#### `SieveAdPlainTwo`: The test of the comparison in two variables for a tree of Buchstab steps is sound: the paper's conditions on the leaves alone

- `SieveAd.Plain.evI_twoE`: A box evaluated by the estimate in two variables, under more atoms *paper*

#### `SieveAdRes`: The resonant window's test of a box in the main tree is sound

- `SieveAd.evI_resE`: A box evaluated by the resonant window, under more atoms ([note](../formalisations/halasz-montgomery.md))
- `SieveAd.resTestsF_sound`: The tests with the resonant window are sound ([note](../formalisations/halasz-montgomery.md))

#### `SieveAdResCof`: The resonant window's test with the box's cofactor in the rest, in the main tree, is sound

- `SieveAd.cof_facts`: The cofactor's facts
- `SieveAd.evI_resCE`: A box evaluated by the resonant window with its cofactor in the rest, under more atoms ([note](../formalisations/halasz-montgomery.md))
- `SieveAd.resTestsFC_sound`: The tests with the resonant window and the cofactor are sound ([note](../formalisations/halasz-montgomery.md))

#### `SieveAdResH`: The resonant window's tests with the lines named by the hint are sound

- `SieveAd.evI_resEH`: A box evaluated by the resonant window, under more atoms
- `SieveAd.evI_resCEH`: A box evaluated by the resonant window with its cofactor in the rest, under more atoms
- `SieveAd.resTestsFCH_sound`: The tests with the resonant window, its lines named by the hint, and the cofactor are sound ([note](../formalisations/halasz-montgomery.md))
- `SieveAd.evIF_froz_resTCH`: The term of a chain's box over the frozen part, when the resonant window's test with the chain's cofactor passes the box `ch ++ β`
- `SieveAd.pr_of_partDRCH_at`: A part of the search with the window's lines named by the hint bounds its term ([note](../formalisations/halasz-montgomery.md))

#### `SieveAdResHDefs`: The resonant window's tests with the lines named by the hint, without Mathlib

- `SieveAd.chkIRCH`: The resonant window's test of a box with its cofactor, its lines named by the hint
- `SieveAd.chkIRFH`: The resonant window's test of a box `ch ++ β` of a tree over a frozen part, with the chain's cofactor in the rest

#### `SieveAdResY`: The resonant window's test at the two corners of a box, in the main tree, is sound

- `SieveAd.evI_resYE`: A box evaluated by the test at the two corners, under more atoms
- `SieveAd.resTestsFY_sound`: The tests with the window's test at the two corners too are sound ([note](../formalisations/halasz-montgomery.md))

#### `SieveAdResYDefs`: The resonant window's test at the two corners of a box, in the search, without Mathlib

- `SieveAd.chkIRY`: The test at the two corners of a box, with its cofactor ([note](../formalisations/halasz-montgomery.md))
- `SieveAd.chkIRFY`: The test at the two corners of a box `ch ++ β` of a tree over a frozen part, with the chain's cofactor
- `SieveAd.cfgIMY`: The configuration of an evaluation in the main tree, with the window's test at the two corners too ([note](../formalisations/halasz-montgomery.md))

#### `SieveAdResYH`: The search with the window's test at the two corners and the lines named by the hint is sound

- `SieveAd.resTestsFYH_sound`: The tests with the window's test at the two corners and the lines named by the hint are sound ([note](../formalisations/halasz-montgomery.md))
- `SieveAd.rules_frozResYH`: The nodes of a tree over a frozen part, with the window's test at the two corners and the lines named by the hint
- `SieveAd.bd_flipCostDYH`: The cost of a reversal through the largest prime, its tree searched by hints with the window's test at the two corners too, bounds the term
- `SieveAd.altFDYH_sound`: The hinted bound with the window's test at the two corners and the lines named by the hint over the frozen parts proves `PR`
- `SieveAd.solveMDYH_sound`: The main search led by hints, with the window's test at the two corners and the lines named by the hint over the frozen parts, is sound
- `SieveAd.pr_of_partDYH`: A part of the main search, with the window's test at the two corners and the lines named by the hint over the frozen parts
- `SieveAd.pr_of_partDYCH_at`: A part of the search with the window's test at the two corners and the lines named by the hint bounds its term ([note](../formalisations/halasz-montgomery.md))

#### `SieveAdResYHDefs`: The window's test at the two corners of a box and the lines named by the hint, in the search, without Mathlib

- `SieveAd.resTestsFYH`: The tests with the window's test at the two corners and the lines named by the hint ([note](../formalisations/halasz-montgomery.md))
- `SieveAd.flipCostBYH`: `flipCostB` with the tree `flipTreeDYH`.
- `SieveAd.altFDYH`: The bound that reads hints, with the window's test at the two corners and the lines named by the hint over the frozen parts

#### `SieveAdRev`: The tree of a reversed term bounds it

- `SieveAd.rootJ_sound`: The cost of the terms of an atoms' box at its level

#### `SieveAdRevDefs`: Role reversal in a tree of Buchstab steps, without Mathlib

- `SieveAd.opsK`: The nodes of the tree of a reversed term *paper*

#### `SieveAdRevFam`: The cost of an atoms' box of a reversed term

- `SieveAd.famCost_sound`: The cost of an atoms' box bounds it

#### `SieveAdRevInj`: Role reversal: the primes of the atoms' boxes are terms of the box

- `SieveAd.rev_inject`: The primes over the atoms' boxes are terms of the box

#### `SieveAdRevLemma`: Role reversal: the term of three primes and the terms of its atoms' boxes

- `SieveAd.rev_cover`: The term of the box is at most the terms of its atoms' boxes

#### `SieveAdRevSearch`: The bound of a box's term by a cost, and Linnik's theorem from it

- `SieveAd.linnik_pr`: Linnik's theorem from the bound of the box of one prime *paper*

#### `SieveAdRevSum`: Role reversal: the cost of a reversal bounds the term

- `SieveAd.bd_rev`: The cost of a reversal bounds the term

#### `SieveAdSearchDefs`: The parts of a search for a tree of Buchstab steps, without Mathlib

- `SieveAd.findSub2_eq`
- `SieveAd.bestSub_eq`
- `SieveAd.findSub1_eq`
- `SieveAd.tstarF_eq`

#### `SieveAdSearchG`: The search with its nodes' tests as parameters is sound, for any statement that the nodes prove

- `SieveAd.solveG_sound`: The search is sound *paper*

#### `SieveAdSort`: Tuples of distinct primes in cells, sorted

- `SieveAd.sum_famU_eq_at`: A sum over tuples of distinct primes in cells, by the orders of their entries, for any route ([note](../formalisations/harman-sieve.md))

#### `SieveAdTree`: A tree of Buchstab steps on boxes of cells: what a tree that passes the check gives

- `SieveAd.shareBd`: The products of a box in `(x, 2x]` *paper*
- `SieveAd.dropCost_ge`: The certificate's cost of a dropped box *paper*
- `SieveAd.dropBCost_ge`: The certificate's cost of a box dropped for its products *paper*
- `SieveAd.famI_cut`: A cut *paper*
- `SieveAd.famI_buch`: Buchstab's identity on a box *paper*
- `SieveAd.famI_vanish_box`: A box with no term *paper*
- `SieveAd.drop_bound`: A dropped box *paper* ([note](../formalisations/harman-sieve.md))
- `SieveAd.dropB_bound`: A box dropped for its products *paper*
- `SieveAd.sound`: A tree that passes the check bounds its term *paper* ([note](../formalisations/harman-sieve.md))
- `SieveAd.Ttop_eq`: The root *paper*
- `SieveAd.Ttop_gB_ge`: For `ε > 0` and large `q` *paper*
- `SieveAd.linnik_bd`: Linnik's theorem with exponent `L`, from a bound of the first term *paper*
- `SieveAd.linnik_tree`: Linnik's theorem with exponent `L`, from a tree
- `SieveAd.linnik_tree_at`: Linnik's theorem from a tree, for any route

#### `SieveAdTwo`: The test of the comparison in two variables for a tree of Buchstab steps is sound

- `SieveAd.evJ_two_core3`: The comparison in two variables on the sums of a box, the leaves cut in three, under more atoms ([note](../formalisations/halasz-montgomery.md))
- `SieveAd.evI_twoE`: A box evaluated by the estimate in two variables, under more atoms ([note](../formalisations/halasz-montgomery.md))

#### `SieveAdTwoDefs`: The tests of the estimate in two variables for a tree of Buchstab steps, without Mathlib

- `SieveAd.okJ2`: The test of the comparison in two variables
- `SieveAd.okI2`: The test of a box by the estimate in two variables *paper*

#### `SieveBox`: The share of a box of prime intervals

- `SieveRough.evLe_box_tr`: An interval's `Σ 1/p` is at most the trapezoid bound `trB(a, w)` of `log(1 + w/a)`, up to `o(1)`. *paper*
- `SieveRough.evLe_box_ex`: An interval's `log x · Σ 1/(p log p)` is at most `exB(a, w) = w·DEN/(a(a + w))`, up to `o(1)`. *paper*
- `SieveRough.shareBox`: The share of a box *paper* ([note](../formalisations/harman-sieve.md))

#### `SieveBrun`: Brun's sieve in product form, abstractly

- `SieveBrun.bonferroni`: Bonferroni's inequalities
- `SieveBrun.fundamental`: The fundamental lemma in product form, abstractly *paper* ([note](../formalisations/harman-sieve.md))
- `SieveBrun.gap_le`: For even `k_j`, `0 ≤ g ≤ 1` on each `T_j`, `C₀ ≥ 0` with `Σ_{T_j} g ≤ C₀`, and `∏_{T_j} (1 − g) ≥ c₀ > 0` ([note](../formalisations/harman-sieve.md))

#### `SieveCert`: Buchstab's `ω` on a box, and the cells' factors

- `SieveCert.omegaC_le_w`: `ω*` on a box *paper*

#### `SieveCount`: Type I counts in a residue class

- `SieveCount.card_A`: Type I for `A` *paper*
- `SieveCount.card_B`: Type I for `B` *paper*

#### `SieveCurve7D`: The curve `g7d` and its counts

- `SieveCurve7D.g7d_le_one`: `g7d ≤ 1` *paper*
- `SieveCurve7D.g7d_half` *paper*
- `SieveCurve7D.g7d_le_lin`: `g7d σ ≤ (11667 / 5000)(1 − σ)` for `σ ≤ 1` ([note](../formalisations/chen-gupta-li-density.md))
- `SieveCurve7D.counts_7d`: The counts of the curve *paper* ([note](../formalisations/chen-gupta-li-density.md))

#### `SieveCurveHx`: The curve `ghx` of the Type II estimate in two variables, and its counts

- `SieveCurveHx.charDensity_hxT`: Huxley's step at the threshold *paper* ([note](../formalisations/huxley-density.md))
- `SieveCurveHx.ghx_le_one`: `ghx ≤ 1` *paper*
- `SieveCurveHx.ghx_half` *paper*
- `SieveCurveHx.counts_hx`: The counts of the curve *paper* ([note](../formalisations/huxley-density.md))

#### `SieveDecomp`: Families of prime tuples, and Buchstab's identity at one `n`

- `SieveDecomp.buchstab_pt`: Buchstab's identity at one `n` *paper* ([note](../formalisations/harman-sieve.md))
- `SieveDecomp.famI_vanish`: A family whose products are at most `N₁` and whose products times their last prime exceed `N₂` contributes `0`

#### `SieveDyadic`: A dyadic partition of unity

- `SieveDyadic.sum_bump`: The dyadic partition of unity

#### `SieveFamilyGen`: Type II families with an abstract polynomial part

- `SieveFamilyGen.family_bound_gen`: The bound for a smooth family with an abstract polynomial part ([note](../formalisations/halasz-montgomery.md))
- `SieveFamilyGen.sharp_explicit_gen`: A sharp family with an abstract polynomial part, explicitly ([note](../formalisations/halasz-montgomery.md))
- `SieveFamilyGen.sharp_gen`: A sharp family with an abstract polynomial part, asymptotic form *paper* ([note](../formalisations/halasz-montgomery.md))

#### `SieveFamilyTwo`: Type II families in two variables

- `SieveFamilyTwo.typeIITwoAt_hx`: Proposition 3′ in two variables for the curve `ghx` on `Zone7d L` *paper* ([note](../formalisations/halasz-montgomery.md))
- `SieveFamilyTwo.typeIITwoAt_long`: Proposition 3′ for two variables of length at least `q` ([note](../formalisations/halasz-montgomery.md))
- `SieveFamilyTwo.pair_sum_eq`: A twisted sum over the pairs is a product of two polynomials *paper*
- `SieveFamilyTwo.box_two`: The estimate at one frequency of the separated sum, for the pairs *paper* ([note](../formalisations/halasz-montgomery.md))
- `SieveFamilyTwo.typeII_sharp_two`: The Type II estimate for a sharp family in two variables (Lemma 4.4 in two variables) *paper* ([note](../formalisations/halasz-montgomery.md))

#### `SieveFill`: The comparison in two variables with the rest among the tree's primes, at one modulus

- `SieveFill.stops_last_le`: The stops of the tree below the last entry *paper*
- `SieveFill.prop6_fill_core`: The comparison in two variables with the rest among the tree's primes, at one `q` ([note](../formalisations/harman-sieve.md))

#### `SieveFillComp`: The comparison in two variables with the rest among the tree's primes

- `SieveFillComp.prop6_fill`: The comparison in two variables with the rest among the tree's primes *paper* ([note](../formalisations/harman-sieve.md))
- `SieveFillComp.prop6_fill_at`: The comparison in two variables with the rest among the tree's primes, for an exponent `2 < L ≤ 5/2` *paper* ([note](../formalisations/harman-sieve.md))

#### `SieveFillCompE`: The comparison with the rest among the tree's primes, the leaves cut in three

- `SieveFillCompE.prop6_fill3_at`: The comparison with the rest among the tree's primes, the leaves cut in three, for an exponent `2 < L ≤ 5/2` ([note](../formalisations/halasz-montgomery.md))

#### `SieveFillTree`: Buchstab's tree below a chain's last entry

- `SieveFillTree.tree_last`: Buchstab's tree below the last entry, as chains *paper* ([note](../formalisations/harman-sieve.md))

#### `SieveGap`: Brun's sieve at a fixed level on a family of chains

- `SieveGap.family_leaves_le`: A family of chains at a fixed level ([note](../formalisations/harman-sieve.md))
- `SieveGap.gap_at`: Brun's sieve at a fixed level, for a family in boxes, at large `q` ([note](../formalisations/harman-sieve.md))

#### `SieveHMBin`: Halász–Montgomery for one bin of characters at one height

- `SieveTypeIIHM.dp_eq_pv`: The bridge
- `SieveTypeIIHM.sum_bin_hm`: Halász–Montgomery for one bin at one height ([note](../formalisations/halasz-montgomery.md))

#### `SieveHMBins`: The bound for one bin of characters, and a uniform kernel bound at `z = 0`

- `SieveTypeIIHM.offK_bound`: A uniform kernel bound at `z = 0` *paper* ([note](../formalisations/halasz-montgomery.md))

#### `SieveHint21000R`: The route and the parts' bound at `L = 2100 / 1000`

- `Linnik21000.sound21000`: The tests at `2100 / 1000` are sound. *paper* *opt-in*
- `Linnik21000.soundF21000`: The tests in one pass with the resonant window, its lines named by the hint, the cofactor and the test at the two corners at `2100 / 1000` are sound. *paper* *opt-in*
- `Linnik21000.part21000`: A part of the search bounds its term *paper* *opt-in*

#### `SieveLeaf`: The leaves of Buchstab's tree, by the fundamental lemma

- `SieveLeaf.leaf_A`: A leaf, for `A` ([note](../formalisations/harman-sieve.md))
- `SieveLeaf.leaf_B`: A leaf, for `B/φ(q)` ([note](../formalisations/harman-sieve.md))
- `SieveLeaf.leaf_gap`: The relative error of a leaf ([note](../formalisations/harman-sieve.md))
- `SieveLeaf.prod_primesBelow_le`: Mertens' product bound, in its elementary form *paper* ([note](../formalisations/harman-sieve.md))
- `SieveLeaf.prod_T_le`: The main term of a leaf *paper* ([note](../formalisations/harman-sieve.md))

#### `SieveLeafSplit`: The large leaves of a family split in three: two by the paper's lemma, one by the estimate in two variables

- `SieveLeafSplit.large_leaves_le3`: The large leaves of a family, split in three ([note](../formalisations/halasz-montgomery.md))
- `SieveLeafSplit.tree_leaves_le3`: The leaves of a tree, each size by the paper's lemma or split in three ([note](../formalisations/halasz-montgomery.md))

#### `SieveLeafTwo`: The leaves by the Type II estimate in two variables

- `SieveLeafTwo.leaf2_bound`: Leaves with two marked products ([note](../formalisations/halasz-montgomery.md))
- `SieveLeafTwo.leavesE_of_zone`: `LeavesE` for large `q`, from `leaf2_bound` at each length up to `K₀` ([note](../formalisations/halasz-montgomery.md))
- `SieveLeafTwo.typeIITwoAt_leaf`: Proposition 3′ in two variables on the leaves' region ([note](../formalisations/halasz-montgomery.md))
- `SieveLeafTwo.LeafZoneX`: The leaves' region with a cofactor of any length from `q^{2/5}`
- `SieveLeafTwo.zone_leafX`: The zone's exponents on `LeafZoneX L`
- `SieveLeafTwo.typeIITwoAt_leafX`: Proposition 3′ in two variables on `LeafZoneX L` ([note](../formalisations/chen-gupta-li-density.md))

#### `SieveLeafZone`: The zone of the leaves with the fourth moment, for the curve `g7d`

- `SieveTypeIIHM.LeafZone`: The region of the leaves with the fourth moment
- `SieveTypeIIHM.zone_leaf`: The zone's exponents with the fourth moment for the curve `g7d` on the region `LeafZone L` ([note](../formalisations/halasz-montgomery.md))

#### `SieveLeafZoneX`: The leaves' region above `√q` as inequalities, and its test on a box in integers

- `SieveLeafZoneX.leafZoneX_of_XL`: `LeafZoneXL` is in `LeafZoneX` ([note](../formalisations/halasz-montgomery.md))
- `SieveLeafZoneX.leafXR_sound`: The test is sound ([note](../formalisations/halasz-montgomery.md))

#### `SieveLeafZoneXDefs`: The test of the leaves' region above `√q` on a rectangle, in natural numbers, without Mathlib

- `SieveLeafZoneX.leafXR`: The test of `LeafZoneXL` on a rectangle in natural numbers

#### `SieveLemma1`: Weighted prime sums at a height inside a zero-free rectangle (Lemma 1 of the sieve route, `Λ` form)

- `SieveLemma1.perron_weight`: Perron's formula with a weight `w`
- `SieveLemma1.norm_Sw_le`: Lemma 1 in `Λ` form

#### `SieveOmegaB`: Buchstab's `ω` on `[2, 3]`, and the logarithm's bounds of the certificate's cells

- `SieveOmegaB.log_le_half_sub_inv`: `log y ≤ (y − 1/y)/2` for `y ≥ 1`
- `SieveOmegaB.omB_le_w1`: The maximum of Buchstab's `ω` on `[2, 3]` *paper*
- `SieveOmegaB.omB_mono`: Buchstab's `ω` increases on `[2, 2.76]` *paper*
- `SieveOmegaB.omB_anti`: Buchstab's `ω` decreases from `2.77` on *paper*
- `SieveOmegaB.lnT_ge`: The table *paper*
- `SieveOmegaB.omF_ge`: `omF` bounds Buchstab's `ω` *paper*

#### `SieveP6LeavesWide`: The large leaves of a family on the wider region

- `SieveP6LeavesWide.leaves_chain_wide`: The large leaves of a family, with Brun's weights, on the wider region *paper*
- `SieveP6LeavesWide.leavesOK_wide`: `LeavesOK` on the wider region *paper* ([note](../formalisations/halasz-montgomery.md))

#### `SieveP6Tree`: Buchstab's tree on a family

- `SieveP6Tree.tree_chains`: Buchstab's tree on a family, as chains *paper* ([note](../formalisations/harman-sieve.md))

#### `SieveP6TreeLeaves`: The leaves of the tree

- `SieveP6TreeLeaves.tree_leaves_le`: The leaves of a tree *paper* ([note](../formalisations/halasz-montgomery.md))

#### `SieveProp6`: The fundamental lemma at a leaf, and the arithmetic of the error terms

- `SieveProp6.leaf_bound`: A leaf *paper* ([note](../formalisations/harman-sieve.md))

#### `SieveRangeSum`: The prime sums of the ranges are at most 3

- `SieveRanges.sum_log_div_le`: Mertens' first theorem, the upper bound, in its elementary form ([note](../formalisations/harman-sieve.md))
- `SieveRanges.rng_sum_le_three`: The prime sums of the ranges are at most `3` ([note](../formalisations/harman-sieve.md))

#### `SieveRanges`: The ranges of Brun's sieve

- `SieveRanges.rng_sum_le`: The prime sums of the ranges `rng A`, `A ≥ 1`, are uniformly bounded ([note](../formalisations/harman-sieve.md))

#### `SieveResBins`: Proposition 3′ pointwise, by any classes of the characters

- `SieveTypeIIHM.sum_typeII_cls`: Proposition 3′ pointwise, by classes of the characters, with the better bound per class ([note](../formalisations/halasz-montgomery.md))

#### `SieveResChain`: The resonant window for a family and for the chains of primes times a rough cofactor

- `SieveTypeIIHM.box_res`: The resonant estimate at each frequency, for a polynomial over the integers ([note](../formalisations/halasz-montgomery.md))
- `SieveTypeIIHM.typeII_gcmp_res`: Type II with comparisons, for the resonant window ([note](../formalisations/halasz-montgomery.md))
- `SieveTypeIIHM.chainTU_res`: Chains times a rough cofactor, by the resonant window ([note](../formalisations/halasz-montgomery.md))

#### `SieveResCof`: Chains whose cofactor is one prime, the cofactor in the resonant window's rest

- `SieveTypeIIHM.chain_res_cof`: Chains whose cofactor is one prime, by the resonant window with the cofactor in the rest ([note](../formalisations/halasz-montgomery.md))

#### `SieveResCofG`: Chains whose cofactor is one prime, the cofactor in the rest of an estimate given as a hypothesis

- `SieveTypeIIHM.chain_res_cofG`: Chains whose cofactor is one prime, by an estimate of the tuples with the cofactor in the rest

#### `SieveResCorner`: The resonant window's test at the two corners of a box, sound

- `SieveResTest.two_corner`: The two corners give the box
- `SieveResTest.resY_sound`: `resY` is sound ([note](../formalisations/halasz-montgomery.md))
- `SieveResTest.resY_room`: `resY` leaves the variable room
- `SieveResTest.resYH_eq`: `resYH` is `resY` at the hints that it unpacks.

#### `SieveResCount`: The characters at which a smoothed prime sum is large

- `SieveTypeIIHM.card_Sp_large`: The characters at which a smoothed prime sum is large ([note](../formalisations/halasz-montgomery.md))

#### `SieveResFull`: The resonant window on tuples of primes with a given product, in no order

- `SieveTypeIIHM.box_res_gen`: The resonant estimate for a polynomial over a finite set ([note](../formalisations/halasz-montgomery.md))
- `SieveTypeIIHM.chain_res_core`: Families of tuples of primes, by the resonant window ([note](../formalisations/halasz-montgomery.md))
- `SieveTypeIIHM.full_res_bound`: Tuples of primes with product in `(⌊q^L⌋, ⌊2q^L⌋]`, by the resonant window
- `SieveTypeIIHM.ResBox`: The resonant window's condition on a box
- `SieveTypeIIHM.full_res_exp`: Tuples of primes with product in `(⌊q^L⌋, ⌊2q^L⌋]`, by the resonant window, in exponents ([note](../formalisations/halasz-montgomery.md))

#### `SieveResLV`: The characters at which a smoothed prime sum is large, by the large values of its powers

- `SieveTypeIIHM.card_Sp_pow_large`: The characters at which a power of a smoothed prime sum is large, by Chen, Gupta and Li's Proposition 3.1
- `SieveTypeIIHM.card_Sp_large_lv`: The characters at which a smoothed prime sum is large, by the large values of its powers, in exponents ([note](../formalisations/chen-gupta-li-density.md))

#### `SieveResLVTest`: The resonant window's test with the large values of the powers is sound

- `SieveResTest.lv_bound`: The large values' bound of a term
- `SieveResTest.lvU_le`: The kernel's term bounds the term
- `SieveResTest.resX_sound_cells`: The test in either form is sound, in the cells' units ([note](../formalisations/halasz-montgomery.md))

#### `SieveResMoment`: The 2k-th moment of a short polynomial over the characters

- `SieveTypeIIHM.sum_chars_dp_pow_le`: The `2k`-th moment of a polynomial over the characters ([note](../formalisations/halasz-montgomery.md))
- `SieveTypeIIHM.card_large_le`: The count of the large values ([note](../formalisations/halasz-montgomery.md))

#### `SieveResTerm`: Chains with a rest, by the resonant window

- `SieveTypeIIHM.chain_res_exp`: Chains with a rest, by the resonant window ([note](../formalisations/halasz-montgomery.md))

#### `SieveResTermG`: Chains with a rest, by an estimate of the tuples given as a hypothesis

- `SieveTypeIIHM.chain_res_gen`: Chains with a rest, by an estimate of the tuples ([note](../formalisations/halasz-montgomery.md))

#### `SieveResTest`: The resonant window's test on a box is sound

- `SieveResTest.binOK_of`: `ResBinOK` from the bound with the clamp.
- `SieveResTest.resT_sound`: The test is sound ([note](../formalisations/halasz-montgomery.md))
- `SieveResTest.resT_sound_cells`: The test is sound, in the cells' units ([note](../formalisations/halasz-montgomery.md))

#### `SieveResTestH`: The resonant window's test with the lines named by the hint is sound

- `SieveResTest.resXH_hs`: `resXH` passes only with `hs + 1 < DEN`.
- `SieveResTest.resXH_sound_cells`: The test with the lines named by the hint, in either form, is sound, in the cells' units ([note](../formalisations/halasz-montgomery.md))

#### `SieveResTight`: The resonant window's condition on a box with the variable tied to the rest

- `SieveTypeIIHM.ResBoxT`: The resonant window's condition on a box, the variable tied to the rest ([note](../formalisations/halasz-montgomery.md))
- `SieveTypeIIHM.resBox_of_tight`: A thin sub-cell of a box with the variable tied to the rest
- `SieveTypeIIHM.FullEst`: The estimate of the tuples of primes with a rest in a region
- `SieveTypeIIHM.fullEst_of_tight`: The estimate on a box, from the condition with the variable tied to the rest ([note](../formalisations/halasz-montgomery.md))

#### `SieveResTypeII`: The resonant window: Proposition 3′ with the characters classed by the sizes of the rest's prime sums

- `SieveTypeIIHM.ResCond`: The resonant window's condition
- `SieveTypeIIHM.typeII_res`: Proposition 3′ for the resonant window, pointwise in the heights ([note](../formalisations/chen-gupta-li-density.md))

#### `SieveResZone`: One class of characters, its exponents given: the bound of a class for the resonant window

- `SieveTypeIIHM.ResBinOK`: A class's exponents fit
- `SieveTypeIIHM.bin_bound_exp`: One class ([note](../formalisations/halasz-montgomery.md))

#### `SieveRough`: Rough numbers from above

- `SieveRough.Psi_le_buchstab`: Buchstab's inequality *paper*
- `SieveRough.super_M`: The supersolution property *paper*
- `SieveRough.psi_le`: Rough numbers from above *paper* ([note](../formalisations/harman-sieve.md))

#### `SieveRoughTuple`: Rough numbers as tuples of primes

- `SieveRoughTuple.sum_rough_eq`: Rough numbers as tuples of primes

#### `SieveSep`: Separation of smooth comparisons by Fourier inversion over `ℝ^J`

- `SieveSep.sum_sep`: Separation of a finite sum
- `SieveSep.sep_bound`: The bound after separation

#### `SieveSmooth`: The smooth cut-off and its Fourier transform

- `SieveSmooth.indicator_sub_G`: The cut-off against the indicator
- `SieveSmooth.pow_mul_norm_fourier_GC_le`: Decay of the cut-off's Fourier transform
- `SieveSmooth.integrable_fourier_GC`

#### `SieveSpline`: Weights for the bilinear Type I estimate: Parseval for the weight, intervals and splines

- `SieveSpline.what_spl`: The spline's transform
- `SieveSpline.norm_what_spl_tail`: The spline's tail
- `SieveSpline.norm_Ew_spl_le`: `E_w` for a spline

#### `SieveTreeStop`: Buchstab's tree with a stopping rule

- `SieveTreeStop.tree_weighted_stop`: Buchstab's tree with a stopping rule, weighted *paper*

#### `SieveTwoBins`: The Type II estimate in two variables, by bins of characters

- `SieveTypeIIHM.hm_duality_wt`: The Halász–Montgomery duality inequality over the characters mod `q`, with weights *paper* ([note](../formalisations/halasz-montgomery.md))
- `SieveTypeIIHM.sum_bin_hm_sq`: Halász–Montgomery in mean square, for one bin at one height *paper* ([note](../formalisations/halasz-montgomery.md))
- `SieveTypeIIHM.sum_bin_two`: One bin in two variables *paper* ([note](../formalisations/halasz-montgomery.md))
- `SieveTypeIIHM.sum_typeII_two_bins`: The Type II estimate in two variables, by bins *paper* ([note](../formalisations/halasz-montgomery.md))

#### `SieveTwoChain`: Chains of primes with two Type II variables

- `SieveTwoChain.chain_two`: Families of tuples of primes with two Type II variables (Lemma 4.6 in two variables) *paper* ([note](../formalisations/halasz-montgomery.md))

#### `SieveTwoComp`: Harman's comparison with stops in two variables and the leaves of the wider region

- `SieveTwoComp.prop6_two`: Harman's comparison with stops in two variables and the leaves of the wider region *paper* ([note](../formalisations/harman-sieve.md))
- `SieveTwoComp.prop6_two_at`: Harman's comparison with stops in two variables, for an exponent `2 < L ≤ 5/2` *paper* ([note](../formalisations/harman-sieve.md))

#### `SieveTwoCompE`: Harman's comparison in two variables with the leaves of a box cut in three

- `SieveTwoCompE.prop6_two3_at`: Harman's comparison with stops in two variables with a box of leaves cut in three, for an exponent `2 < L ≤ 5/2` ([note](../formalisations/halasz-montgomery.md))

#### `SieveTwoCross`: Conditions between the two variables of a bilinear estimate

- `SieveTwoCross.kern_eq`: The product of the indicators is the indicator of the conjunction.
- `SieveTwoCross.BilBd.cmp_list`: A list of `k` conditions between `i` and `j` costs a factor `(N + 1)^k` *paper* ([note](../formalisations/halasz-montgomery.md))

#### `SieveTwoFourth`: The fourth moment of a short polynomial over the characters, and a third bound for a bin

- `SieveTypeIIHM.sum_chars_dp_four_le`: The fourth moment of a polynomial over the characters ([note](../formalisations/hybrid-fourth-moment.md))
- `SieveTypeIIHM.sum_bin_four_le`: The third bound for a bin
- `SieveTypeIIHM.card_fiber_le_pow`: The divisor bound for the pairs

#### `SieveTwoP6`: Harman's comparison with stops in two variables, at one modulus

- `SieveTwoP6.stops_bound2`: The stops of a tree *paper* ([note](../formalisations/harman-sieve.md))
- `SieveTwoP6.prop6_two_core`: Harman's comparison with stops in two variables, at one `q` ([note](../formalisations/halasz-montgomery.md))

#### `SieveTwoPieces`: The zone's exponents by pieces of the curve, from the ends of each piece

- `SieveTypeIIHM.zonePiece_of_ends`: A piece of a zone from its two ends *paper*
- `SieveTypeIIHM.zonePiece_OO`: Both variables by orthogonality
- `SieveTypeIIHM.zonePiece_HH`: Both variables by the Halász–Montgomery inequality *paper*

#### `SieveTwoPieces4`: The zone's exponents with the fourth moment, by pieces of the curve

- `SieveTypeIIHM.zonePiece4_of_ends`: A piece of the zone with the fourth moment, from its two ends
- `SieveTypeIIHM.zonePiece4_OO`: Both variables by orthogonality
- `SieveTypeIIHM.zonePiece4_OE`: The first variable by orthogonality, the second by the fourth moment
- `SieveTypeIIHM.zonePiece4_HE`: The first variable by the Halász–Montgomery inequality, the second by the fourth moment

#### `SieveTwoTerm`: Chains with two marked products, by the Type II estimate in two variables

- `SieveTwoTerm.sum_full_eq`: The chains with their cofactor's tuples are the full tuples
- `SieveTwoTerm.chain2_bound`: Chains with two marked products *paper* ([note](../formalisations/halasz-montgomery.md))
- `SieveTwoTerm.chain2R_bound`: Chains with two marked products and the cofactor in the rest ([note](../formalisations/halasz-montgomery.md))
- `SieveTwoTerm.chainOK2_of_zone`: `ChainOK2` for every length up to `K₀ + 1` *paper* ([note](../formalisations/halasz-montgomery.md))
- `SieveTwoTerm.chain2R_at`: Chains with two marked products and the cofactor in the rest, for an exponent `2 < L ≤ 5/2` ([note](../formalisations/halasz-montgomery.md))

#### `SieveTwoTuples`: Tuples of primes as the two variables of the Type II estimate

- `SieveTwoTuples.sum_padded_mul`: A sum over `padded (T ∪ T′) Y`, for `T` and `T′` disjoint, is a double sum
- `SieveTwoTuples.sum_padded_fin`: A sum over `padded R Y` is a sum over the `n`-tuples of primes up to `Y`
- `SieveTwoTuples.card_fiber_le`: At most `(K + 1)^K` tuples of `padded T Y` have a given product
- `SieveTwoTuples.box_cross`: The estimate for two polynomials on tuples, with conditions between them

#### `SieveTwoTypeII`: Proposition 3′ in two variables, for a curve on a zone

- `SieveTypeIIHM.ZoneOK`: The zone's exponents on a region *paper*
- `SieveTypeIIHM.typeII_two_gen`: Proposition 3′ in two variables, for a curve on a region of a zone, pointwise in the heights *paper* ([note](../formalisations/halasz-montgomery.md))
- `SieveTypeIIHM.typeII_two_long`: The Type II estimate for two variables of length at least `q` ([note](../formalisations/halasz-montgomery.md))

#### `SieveTwoTypeII4`: Proposition 3′ in two variables with the fourth moment

- `SieveTypeIIHM.ZoneOK4`: The zone's exponents on a region, with the fourth moment
- `SieveTypeIIHM.typeII_two_gen4`: Proposition 3′ in two variables with the fourth moment, for a curve on a region of a zone, pointwise in the heights ([note](../formalisations/halasz-montgomery.md))

#### `SieveTwoZone`: One bin in two variables, as powers of `q`

- `SieveTypeIIHM.SqExp`: `M` is an exponent for the mean square of a polynomial of length `q^m` over a bin with about `q^g` characters *paper*
- `SieveTypeIIHM.twoBound`: The exponent bound of the estimate in two variables at `(β, m₁, m₂, w)`, for a curve value `g` *paper*
- `SieveTypeIIHM.bin_bound_two`: One bin in two variables, as a power of `q` *paper* ([note](../formalisations/halasz-montgomery.md))
- `SieveTypeIIHM.twoBound_of_long`: Two variables of length at least `q` ([note](../formalisations/halasz-montgomery.md))

#### `SieveTwoZone4`: One bin in two variables with the fourth moment, as powers of `q`

- `SieveTypeIIHM.SqExp4`: `M` is an exponent for the mean square of a polynomial of length `q^m` over a bin with about `q^g` characters by one of three bounds
- `SieveTypeIIHM.twoBound4`: The exponent bound of the estimate in two variables at `(β, m₁, m₂, w)` with the three bounds
- `SieveTypeIIHM.bin_bound_two4`: One bin in two variables with the fourth moment, as a power of `q`

#### `SieveTwoZone7D`: The zone of the Type II estimate in two variables, for the curve `ghx`

- `SieveTwoZone7D.Zone7d`: The region of the estimate in two variables *paper*
- `SieveTwoZone7D.zone7d_orth`: For `β ≤ 7789 / 10000` the zone's exponents hold on the region by orthogonality, whatever the curve. *paper*
- `SieveTwoZone7D.zone_hx`: The zone's exponents for the curve `ghx` on the region `Zone7d L` *paper* ([note](../formalisations/halasz-montgomery.md))
- `SieveTwoZone7D.typeII_two_hx`: Proposition 3′ in two variables for the curve `ghx` *paper* ([note](../formalisations/halasz-montgomery.md))

#### `SieveTypeIB`: The bilinear form of a Type I sum, and Parseval's identity

- `SieveTypeIB.sum_bilinear`: The bilinear sum in Fourier form

#### `SieveTypeIBAsymWide`: The leaves by the bilinear estimate without `2HDm < q`: the asymptotic form

- `SieveTypeIBAsymWide.bdUW_le_pow`: The uniform bound with the cut `⌈qY/ℓ⌉`, as powers of `q`
- `SieveTypeIBAsymWide.leaves_ib_wide`: The leaves by the bilinear estimate on the wider region, asymptotically *paper* ([note](../formalisations/halasz-montgomery.md))

#### `SieveTypeIBPairWide`: The leaves by the bilinear estimate without `2HDm < q`: families and a block pair

- `SieveTypeIBPairWide.typeIB_sharp0_wide`: Sharp comparisons without `2HDm < q`
- `SieveTypeIBPairWide.pair_le_wide`: A block pair, without `2HDm < q` *paper*

#### `SieveTypeIBSumWide`: The leaves by the bilinear estimate without `2HDm < q`: a family of leaves

- `SieveTypeIBSumWide.bdPW_le`: A block pair in the region, with the cut `⌈qY/ℓ⌉` *paper*
- `SieveTypeIBSumWide.leaves_family_wide`: A family of leaves by the bilinear estimate without `2HDm < q`

#### `SieveTypeIBWide`: The bilinear Type I estimate without the condition `2HDm < q`

- `SieveTypeIB.card_fiber_cong_le`: The pairs on the congruence
- `SieveTypeIB.typeIB_bound_wide`: The bilinear Type I estimate without the condition `2HDm < q` *paper*
- `SieveSpline.typeIB_spline_wide`: The bilinear Type I estimate without `2HDm < q`, with a spline weight *paper*

#### `SieveTypeII`: Parts of the Type II estimate of the sieve route (Proposition 3′, pointwise in the heights)

- `SieveTypeII.sum_chars_dp_sq_le`: Orthogonality (T1) *paper* ([note](../formalisations/mean-values.md))

#### `SieveTypeIIGen`: Parts of the Type II estimate for a curve (Proposition 3′ with parameters)

- `SieveTypeIIGen.CurveCounts`: The counts of a curve `g` *paper*
- `SieveTypeIIGen.card_bin_gen`: The count of a bin of the grid
- `SieveTypeIIGen.prod_MB_le_gen`: The product of Lemma 1's bounds

#### `SieveUnwGen`: Type II families with sharp prime ranges, with an abstract polynomial part

- `SieveUnwGen.unw_gen`: Families with sharp prime ranges, with an abstract polynomial part *paper* ([note](../formalisations/halasz-montgomery.md))

#### `SieveUnwLo`: Type II families with sharp prime ranges, each prime with its own lower bound

- `SieveUnwGen.unw_gen_lo`: `unw_gen` with a lower bound on each prime's range ([note](../formalisations/halasz-montgomery.md))

#### `SieveUnwTwo`: Type II families in two variables with sharp prime ranges

- `SieveUnwTwo.typeII_unw_two`: Type II for families in two variables with sharp prime ranges (Lemma 4.5 in two variables) *paper* ([note](../formalisations/halasz-montgomery.md))

#### `SieveWeight`: Lemma 1 of the sieve route for primes, with weights uniform in the scale

- `SieveWeight.exists_mellin_bound`: The Mellin transform of `ψ_P`, uniformly in `P ≥ 4`
- `SieveWeight.norm_Sw_wy_le`: Lemma 1 for the weights `ψ_P`, in `Λ` form, uniformly in `P ≥ 4`
- `SieveWeight.norm_Sp_le`: Lemma 1 for primes *paper* ([note](../formalisations/chen-gupta-li-density.md))

#### `SixTerm`: The six-term interface below the frame inequality — CONDITIONAL on the half-plane

- `ZetaBalance.rhAndGRH_of_sixTermBound`: CONDITIONAL. The Riemann hypothesis for `ζ` and every Dirichlet `L`-function from the six-term frontier ([note](../formalisations/alpoge-rh.md))

#### `SlopeFExact`: The piece (F) + (V) from the exact slope bound

- `ZetaBalance.SharpObj.slopeFV_exact`: (F) + (V) from the exact slope bound ([note](../formalisations/alpoge-rh.md))

#### `SlopeSingle`: The frame inequality for one word

- `KLattice.exists_ker_sublattice`: The kernel sublattice ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.KFrame.one_word_le`: The frame inequality for one word ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.KFrame.frame_le_of_one_word`: The frame loss of one word ([note](../formalisations/alpoge-rh.md))

#### `SlopeV`: The index bookkeeping (V): `SlopeFV` from the slope bound on `M_ω`

- `ZetaBalance.SharpObj.slopeFV_of_slopeM`: (V): `SlopeFV` from the slope bound on `M_ω` ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.SharpObj.isLattice_map_M`: `M_ω` is a lattice in any coordinates ([note](../formalisations/alpoge-rh.md))

#### `SmallPrimes`: The small primes generate the units mod `q`

- `SmallPrimes.exists_prime_not_mem`: The least prime outside a proper subgroup
- `SmallPrimes.closure_primes_eq_top`: The small primes generate `(ℤ/qℤ)ˣ`
- `SmallPrimes.exists_prime_not_pow`: The least `k`-th power non-residue

#### `SmoothPerron`: A smoothed Perron formula for a general Dirichlet series

- `SmoothPerron.verticalIntegral_eq_smoothedSum`: The smoothed Perron formula
- `SmoothPerron.verticalIntegral_shift`: Moving the line of integration ([note](../formalisations/chen-gupta-li-density.md))
- `SmoothPerron.mellin_le_geom_of`: The Mellin transform of `Smooth1` on a line, from two Mellin bounds
- `SmoothPerron.mellin_le_geom`: The Mellin transform of `Smooth1` on a line
- `SmoothPerron.norm_smoothedSum_sub_le`: Unsmoothing
- `SmoothPerron.verticalIntegral_integrand_shift`: Moving the Perron integral from `Re s = 2` to `Re s = σ′`
- `SmoothPerron.smoothedSum_eq_verticalIntegral_left`: The smoothed sum as an integral on a line left of `1`

#### `SourceMuMax`: The maximal slope of the source from integral coordinates

- `ZetaBalance.SharpObj.muMaxLe_of_coordCert`: The maximal slope of `M_ω` from integral coordinates ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.sharpMuMax_of_coordCert`: The bound on `μ_max(M_ω)` from integral coordinates ([note](../formalisations/alpoge-rh.md))

#### `SquarefreeCount`: Squarefree numbers in a zero-free half-plane

- `SquarefreeCount.sum_sqf_eq`: `Q(N) = Σ_{d ≤ N} μ(d)⌊N/d²⌋`
- `SquarefreeCount.hasSum_moebius_div_sq`: `Σ μ(d)/d² = 1/ζ(2) = 6/π²`.
- `SquarefreeCount.abs_sub_sum_le`: The tail of `Σ μ(d)/d²`
- `SquarefreeCount.abs_sum_sqf_sub_le`: The count at an integer
- `SquarefreeCount.squarefree_isBigO_of_zeroFree`: Squarefree numbers in a zero-free half-plane
- `SquarefreeCount.squarefree_isBigO_twelve_25ths`: `Q(x) = 6x/π² + O(x^{12/25+η})` ([note](../formalisations/d2-density.md))
- `SquarefreeCount.squarefree_isBigO_Theta`: `Q(x) = 6x/π² + O(x^{1/(3−Θ)+η})`

#### `Subconvexity`: Subconvexity from a zero-free half-plane

- `Subconvexity.zeta_strip_of_zeroFree`: Subconvexity from a zero-free half-plane
- `Subconvexity.zeta_strip_eleven_twelfths`: On the strip `1/12 ≤ σ ≤ 11/12`, with no hypothesis ([note](../formalisations/zeta-density.md))
- `Subconvexity.zetaCritBound_of_zeroFree`: On the critical line
- `Subconvexity.zetaCritBound_five_24`: Subconvexity on the critical line, with no hypothesis
- `Subconvexity.convexityBound`: The convexity bound
- `Subconvexity.zetaCritBound_Theta`: At `Θ`, the supremum of the real parts of the nontrivial zeros
- `Subconvexity.lindelof_of_RH`: RH implies Lindelöf

#### `SubconvexityCrit`: The strip bound for `ζ` from a critical-line bound and a zero-free half-plane

- `Subconvexity.zeta_strip_of_crit`: The strip bound from a critical-line bound
- `Subconvexity.zeta_strip_eleven_twelfths_of_crit`: At `11/12`, from the half-plane
- `Subconvexity.zeta_strip_eleven_twelfths_of_weyl`: At `11/12`, under Weyl's bound

#### `TileProb`: The tile condition under independent selection

- `ZetaBalance.ProdWeights.pexp_marked_ge`: A marked block ([note](../formalisations/alpoge-rh.md))

#### `TopsSelect`: The random tops: coset counts, the density window and G1 at once

- `ZetaBalance.Setting.DesignAdm.exists_tops_G1`: The tops ([note](../formalisations/alpoge-rh.md))

#### `TwinKV`: The Korobov–Vinogradov region as a lower bound on the twin form

- `TwinKV.twins_lower_KV`: The KV-graded lower bound for the twin form
- `TwinKV.twins_lower_KV'`: The KV-graded lower bound in explicit shape
- `TwinKV.twins_lower_cut`: The lower bound with a free cutoff `u`
- `TwinKV.twins_lower_KV_sharp`: The twin form with the PNT exponent

#### `TwistFamily`: A family of primes whose quadratic twists are small on a window — CONDITIONAL on the half-plane

- `TwistFamily.exists_good_fin`: CONDITIONAL. A member good for finitely many complex weights ([note](../formalisations/alpoge-rh.md))

#### `ZetaAFE`: The approximate functional equation for `ξ(s)²`

- `ZetaFourth.afe_xi`: The approximate functional equation for `ξ(s)²`

#### `ZetaFourth`: The fourth moment of `ζ(½ + it)` at well-spaced points

- `ZetaFourth.zeta_fourth_moment`: The fourth moment of `ζ(½ + it)` at well-spaced points ([note](../formalisations/zeta-density.md))

#### `ZetaGMDensity`: The density exponent `30/13` for `ζ`, and primes in short intervals for `θ > 17/30`

- `ZetaGMDensity.densityXi_thirty_thirteenths`: Zero density at Guth and Maynard's exponent `30/13` ([note](../formalisations/zeta-density.md))
- `ZetaGMDensity.short_primes_seventeen_thirtieths`: Primes in short intervals for every `θ > 17/30` ([note](../formalisations/zeta-density.md))
- `ZetaGMDensity.almost_all_short_primes_two_fifteenths`: Primes in almost all short intervals for every `θ > 2/15` ([note](../formalisations/zeta-density.md))

#### `ZetaGMHux`: Huxley's count for `ζ` on `4/5 ≤ σ ≤ 11/12`, at the exponent `30/13`

- `ZetaGMHux.nx_gmh`: The density estimate at the exponent `30/13` on `4/5 ≤ σ ≤ 11/12` ([note](../formalisations/zeta-density.md))

#### `ZetaGMIngham`: Ingham's count for `ζ` up to `σ = 7/10 + η`, at the exponent `30/13`

- `ZetaGMIngham.nx_ingham13`: The count at the exponent `30/13` on `17/30 ≤ σ ≤ 7/10 + η` ([note](../formalisations/zeta-density.md))

#### `ZetaGMLV`: Guth–Maynard's large values estimate at `1`-separated points

- `ZetaGMLV.gm_prop31_one`: Guth and Maynard's key proposition at `q = 1` ([note](../formalisations/zeta-density.md))
- `ZetaGMLV.gm_large_values`: Guth and Maynard's large values estimate ([note](../formalisations/zeta-density.md))

#### `ZetaGMWin`: Guth and Maynard's exponent for `ζ` on `7/10 + η ≤ σ ≤ 4/5`

- `ZetaGMWin.nx_gm`: The density estimate with Guth and Maynard's exponent on `7/10 + η ≤ σ ≤ 4/5` ([note](../formalisations/zeta-density.md))

#### `ZetaHuxley`: The density exponent `12/5` for `ζ` on `3/4 ≤ σ ≤ 11/12`, and primes in short intervals for `θ > 7/12`

- `ZetaHuxley.nx_huxley`: The density estimate with Huxley's exponent on `3/4 ≤ σ ≤ 11/12` ([note](../formalisations/zeta-density.md))
- `ZetaHuxley.densityXi_twelve_fifths`: Zero density at the exponent `12/5` ([note](../formalisations/zeta-density.md))
- `ZetaHuxley.short_primes_seven_twelfths`: Primes in short intervals for every `θ > 7/12` ([note](../formalisations/zeta-density.md))

#### `ZetaIngham`: Ingham's density estimate for `ζ` on `7/12 ≤ σ ≤ 3/4`

- `ZetaIngham.nx_ingham`: Ingham's density estimate for `ζ` on `7/12 ≤ σ ≤ 3/4` ([note](../formalisations/zeta-density.md))

#### `ZetaKernel`: The Halász–Montgomery inequality at well-spaced heights, and the kernel of `ζ` past its pole

- `ZetaKernel.hm_duality_pts`: The Halász–Montgomery duality inequality at points
- `ZetaKernel.norm_kz_le`: The kernel bound ([note](../formalisations/zeta-density.md))
- `ZetaKernel.power_count_pts`: Large values of a power at well-spaced heights

#### `ZetaPair`: The pair-first frontiers — CONDITIONAL on the half-plane

- `ZetaBalance.rhAndGRH_of_pairBound`: CONDITIONAL. The Riemann hypothesis for `ζ` and every Dirichlet `L`-function from the pair-first frontier ([note](../formalisations/alpoge-rh.md))
- `ZetaBalance.riemannHypothesis_of_zetaPairBound`: CONDITIONAL. The Riemann hypothesis from the pair-first frontier ([note](../formalisations/alpoge-rh.md))

#### `ZetaThin`: The thin scales for `ζ` — CONDITIONAL on the half-plane

- `ZetaBalance.riemannHypothesis_of_zetaTwistBound`: CONDITIONAL. The Riemann hypothesis from lattice data with small twists ([note](../formalisations/alpoge-rh.md))

#### `ZetaTwist`: A pair of primes with small twists on a window — CONDITIONAL on the half-plane

- `ZetaTwist.exists_winPair_twists`: CONDITIONAL. The twists for every character ([note](../formalisations/alpoge-rh.md))
- `ZetaTwist.exists_winPair_twists_one`: CONDITIONAL. The twists for `ζ` ([note](../formalisations/alpoge-rh.md))

### `lib/dh`

#### `ChiFirstFailure`: Continuity and the first positivity failure for every u-space form

- `PsiOmega.continuousOn_lamC`: `λ_χ` is continuous on `(0, ∞)` ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.lamC_pos_small`: `λ_χ ≥ log 2 − ¼` at small support ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.first_failureC`: The first positivity failure for `L(s, χ)` ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.first_failureDH`: The first positivity failure of `Q_dh`, unconditionally ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.continuousOn_lamDH`: `λ_dh` is continuous on `(0, ∞)` ([note](../formalisations/davenport-heilbronn.md))

#### `ChiGround`: The ground-state stack for `L(s, χ)`

- `PsiOmega.exists_groundStateC`: A ground state of `QCu χ` exists at every support `a > 0` ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.euler_lagrangeC_mem`: Euler–Lagrange for `QCu χ` ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.theoremDC`: Theorem D for `QCu χ` ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.grh_of_eventually_simpleC`: GRH for `χ` from eventually simple ground states with `HypConvC χ` ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.grh_chi3_of_hypConvC_top`: GRH for `χ₋₃` from `HypConvC` for its top-of-chain ground states ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.grh_chi4_of_hypConvC_top`: GRH for `χ₋₄` from `HypConvC` for its top-of-chain ground states ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.grh_chi8_of_hypConvC_top`: GRH for `χ₋₈` from `HypConvC` for its top-of-chain ground states ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.grh_chi7_of_hypConvC_top`: GRH for `χ₋₇` from `HypConvC` for its top-of-chain ground states ([note](../formalisations/davenport-heilbronn.md))

#### `DHBallKernel`: The dh column of the ball kernel: the kernel of `dh` is not positive-definite

- `PsiOmega.not_posDef_dh`: The kernel of `dh` is not positive-definite on the positive rationals ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.not_realization_dh`: The kernel of `dh` has no realization by similitudes ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.not_posDefH_dh`: The Hadamard kernel of `dh` is not positive-definite on the positive rationals ([note](../formalisations/davenport-heilbronn.md))

#### `DHBohrSphere`: A zero pair off the sphere

- `PsiOmega.dh_zero_pair_off_sphere`: A zero pair of the Davenport–Heilbronn function off the unit sphere ([note](../formalisations/davenport-heilbronn.md))

#### `DHCertificate`: The certificate — `Q_dh(packet 12/5 169/2) < 0`, hence an off-line zero of `dh` (stage 4)

- `PsiOmega.dh_offline_zero`: The Davenport–Heilbronn function has a zero off the critical line ([note](../formalisations/davenport-heilbronn.md))

#### `DHChannels`: The two channels of the Davenport–Heilbronn function

- `PsiOmega.chi5_channel_fe`: (1) for `χ₅` ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.chi5_phase_lock`: (2) for `χ₅`, the phase lock ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.chi5_channel_ratio_real`: On the critical line, `L(½ + it, χ₅)/(ε L(½ + it, χ₅⁻¹))` is real. ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.chi5_channel_ratio`: (4) The channel ratio of `χ₅` ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.dh_line_zero_iff`: On the critical line the zero condition is one real equation ([note](../formalisations/davenport-heilbronn.md))

#### `DHColumn`: The dh column of the substitution matrix, part 1

- `PsiOmega.not_D_dh`: The dh column of `rh_of_D_and_realRooted_proved` ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.QDHu_nonneg_of_DHRHcross`: `DHRHcross ⟹ Q_dh ≥ 0` ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.weil_criterion_dh`: The dh column of `weil_criterion_zeta` ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.not_GRH_dh`: GRH fails for `dh` ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.finrank_le_quadruples_dh`: The Davenport–Heilbronn instance ([note](../formalisations/davenport-heilbronn.md))

#### `DHColumnRest`: The dh column, part 4: the remaining G rows and the strip row of the P block

- `PsiOmega.not_ground_states_dh`: The dh column of `rh_of_ground_states` ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.not_groundStates_dodging_dh`: The dh column of `rh_of_groundStates_dodging` ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.not_D_and_realRooted_hadamard`: The dh column of `rh_of_D_and_realRooted` ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.not_hypConvStripDH_top`: The dh column of `rh_of_hypConvStrip_top` ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.not_XiDH_params`: The dh column of `rh_of_Xi_params` ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.not_dodging_hadamard`: The dh column of `rh_of_dodging` ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.not_pairing_and_realRooted`: The dh column of `rh_of_pairing_and_realRooted` ([note](../formalisations/davenport-heilbronn.md))

#### `DHExplicit`: The explicit formula for the Davenport–Heilbronn function

- `PsiOmega.exists_offline_dh_of_neg`: A negative Weil form certifies an off-line zero of `dh` ([note](../formalisations/davenport-heilbronn.md))

#### `DHForm`: Weil's u-space form for `dh` is a `ProbeForm`; the DH ground energy

- `PsiOmega.exists_lamDH_neg`: The `dh` column of `exists_lam_neg_of_not_RH`, unconditional ([note](../formalisations/davenport-heilbronn.md))

#### `DHGround`: The dh column, part 3: the ground-state stack of `QDHu`

- `PsiOmega.bilDH_polar`: `B_dh` is the polarisation of `QDHu` ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.euler_lagrangeDH`: Euler–Lagrange at a ground state ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.dhRHcross_of_eventually_simple`: The chain for `dh` with eventual simplicity ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.not_simple_hypConvDH`: The refutation ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.theoremDDH`: Theorem D for `QDHu` ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.dhRHcross_of_hypConv_top`: The chain for `dh` with simplicity removed ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.not_hypConvDH_top`: `HypConvDH` fails for the top-of-chain ground states of `QDHu` ([note](../formalisations/davenport-heilbronn.md))

#### `DHHurwitzEM`: The Euler–Maclaurin approximant of the Davenport–Heilbronn function `dh`

- `PsiOmega.norm_dh_sub_EM_le`: The Euler–Maclaurin bound for `dh` ([note](../formalisations/davenport-heilbronn.md))

#### `DHInert`: Coefficient localisation of the Davenport–Heilbronn prime side

- `PsiOmega.cDH_chi5_eq_of_dvd`: Coefficient localisation ([note](../formalisations/davenport-heilbronn.md))

#### `DHJoins`: Joins in the Davenport–Heilbronn layer

- `PsiOmega.dhRH_iff_cross`: `DHRH ↔ DHRHcross` ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.dh_conj_zero`: The zeros of `dh` are symmetric under conjugation. ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.QDHu_packet_plane_neg`: A negative-definite plane of `Q_dh` from the two packet certificates ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.lamC_nonneg_of_GRH`: Under GRH(χ), `λ_χ ≥ 0` at every support ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.grh_iff_lamC_eventually_nonneg`: GRH(χ) iff `λ_χ ≥ 0` at all large supports ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.grh_iff_lamC_nonneg_chi3`: GRH for `χ₋₃` iff `λ_{χ₋₃} ≥ 0` at every support ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.grh_iff_lamC_nonneg_chi4`: GRH for `χ₋₄` iff `λ_{χ₋₄} ≥ 0` at every support ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.grh_iff_lamC_nonneg_chi8`: GRH for `χ₋₈` iff `λ_{χ₋₈} ≥ 0` at every support ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.grh_iff_lamC_nonneg_chi7`: GRH for `χ₋₇` iff `λ_{χ₋₇} ≥ 0` at every support ([note](../formalisations/davenport-heilbronn.md))
- `DHNegIndex.negIndex_ge_five`: The Weil index of `Q_dh` on probes of either parity is at least `5` ([note](../formalisations/davenport-heilbronn.md))

#### `DHLocate5`: A zero of the Davenport–Heilbronn function with real part above `11/12`

- `PsiOmega.Locate.Z5.dh_zero_located_five`: The fifth located zero
- `PsiOmega.Locate.Z5.dh_zero_re_gt`: `dh` has a zero with real part above `11/12` ([note](../formalisations/davenport-heilbronn.md))

#### `DHLocateFour`: Four located off-line zeros of `dh`, and the Weil index of `Q_dh` is at least `4`

- `PsiOmega.Locate.dh_zeros_located_four_box`: The four located zeros in coordinates ([note](../formalisations/davenport-heilbronn.md))
- `DHNegIndex.negIndex_ge_four`: The Weil index of `Q_dh` is at least `4` ([note](../formalisations/davenport-heilbronn.md))

#### `DHOddPacket`: The sine packet: Weil's form of `dh` is negative on an odd probe

- `PsiOmega.not_odd_lower_dh`: The odd lower bound for `dh`, refuted ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.not_lamODH_lower`: The lower bound `λ_dh^odd(b) ≥ c·e^{(9+δ)b − 4πe^{2b}}`, refuted ([note](../formalisations/davenport-heilbronn.md))

#### `DHOffCross`: The certificate's zero is off the cross

- `PsiOmega.dh_offline_nonreal_zero`: The certificate's zero is non-real ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.dh_offline_zero_right`: The free strengthening ([note](../formalisations/davenport-heilbronn.md))

#### `DHRealAxis`: `dh` has no zero on the positive real axis

- `PsiOmega.dh_div_a1_real_ge`: `dh(σ)/a(1) ≥ 1 − 2^{−σ}` ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.dh_offcross_zero`: An off-line zero of `dh` off the real axis ([note](../formalisations/davenport-heilbronn.md))

#### `DHSecond`: The second Davenport–Heilbronn function

- `PsiOmega.dh2_functional_equation`: Its functional equation ([note](../formalisations/davenport-heilbronn.md))

#### `DHSecondZero`: A zero of the second Davenport–Heilbronn function in the half-plane of absolute convergence

- `PsiOmega.Locate.Sec.dh2_zero_located`: The zero in a box.
- `PsiOmega.Locate.Sec.dh2_zero_re_gt_one`: It has a zero in the half-plane of absolute convergence of its Dirichlet series ([note](../formalisations/davenport-heilbronn.md))

#### `DHTwin`: The dh column of the substitution matrix, part 2: the twin form

- `PsiOmega.not_twins_nonneg_dh`: The twin form of `dh` is negative somewhere ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.not_twins_subexp_dh`: The twin form of `dh` has a negative part of exponential rate ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.lamDH_fails_exponentially`: `λ_dh` fails exponentially, unconditionally ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.not_lamDH_subexp`: `λ_dh` has a negative part of exponential rate ([note](../formalisations/davenport-heilbronn.md))

#### `DHZeros`: `L(½, χ₅) ≠ 0` and the zero side for `Ξ_{DH}`

- `PsiOmega.hasSum_logDeriv_dh`: The zero side for the Davenport–Heilbronn `Ξ` ([note](../formalisations/davenport-heilbronn.md))

#### `DavenportHeilbronn`: Davenport–Heilbronn in Lean, stage 1

- `PsiOmega.dh_ne_zero`: `dh` is not identically zero ([note](../formalisations/davenport-heilbronn.md))
- `PsiOmega.dh_functional_equation`: The functional equation ([note](../formalisations/davenport-heilbronn.md))

### `lib/zeta23`

#### `BohrLandau`: Bohr and Landau's theorem in the library's zero family

- `BohrLandau.tendsto_NX_div_pos`: For every `w > 0`, the proportion of zero pairs up to height `T` with `|β − ½| ≥ w` tends to `0`
- `BohrLandau.tendsto_outside_div_pos`: The same in sphere form

#### `CountCompare`: The two local zero counts compared

- `CountCompare.local_count_le`: zeta23's local count from the library's zero weight, with the library's explicit constant

#### `CriticalLine`: The zeros of `ζ` on the critical line: Hardy, Selberg, and Alpöge and Furman's two thirds

- `CriticalLine.ncard_zeros_ge`: A positive proportion of the zeros of `ζ` lie on the critical line
- `CriticalLine.exists_zero_im_gt`: The zeros of `ζ` on the critical line have unbounded ordinates
- `CriticalLine.infinite_zeros`: Hardy's theorem
- `CriticalLine.ncard_simple_zeros_ge`: A positive proportion of the zeros of `ζ` are simple and on the critical line
- `CriticalLine.infinite_simple_zeros`: Infinitely many zeros of `ζ` on the critical line are simple
- `CriticalLine.two_thirds`: Two thirds of the zeros of `ζ` lie on the critical line
- `CriticalLine.two_thirds_cumulative`: Two thirds of the zeros of `ζ` up to height `T` lie on the critical line
- `CriticalLine.half_simple`: Half of the zeros of `ζ` are simple and on the critical line
- `CriticalLine.three_quarters_distinct`: Three quarters of the zeros of `ζ` are distinct

#### `HybridCertificate`: The same-space hybrid certificate on zeta23's zero side, with the off-line term displayed

- `HybridCert.cert_general`: The rank–trace certificate in units c
- `HybridCert.cert_offline`: The certificate with the off-line pairs written out
- `HybridCert.hybrid_cert`: The same-space hybrid certificate
- `HybridCert.hybrid_cert_pairs`: The certificate on pair representatives
- `HybridCert.hybrid_cert_of_offline`: The certificate with the off-line input displayed
- `HybridCert.hybrid_cert_of_moments`: The off-line input split by order in η
- `HybridCert.hybrid_cert_of_no_offline`: No off-line zeros
- `HybridCert.hybrid_cert_eta_zero`: Consistency (η = 0)

#### `ShellDensity`: For every `w > ¼`, almost every zero lies within `w` of the critical line, in Bohr-shell form

- `ShellDensity.emBound_zeta23`: The Euler–Maclaurin bound at a zero
- `ShellDensity.density_zeta23`: Zero density
- `ShellDensity.Ncount_le_NX`: zeta23's zeros with `T < γ ≤ 2T` inject into the library's pairs up to height `2T`
- `ShellDensity.NX_zero_ge`: Riemann–von Mangoldt in the library's family
- `ShellDensity.tendsto_NX_div_quarter`: For every `w > ¼`, the proportion of pairs up to height `T` with `|β − ½| ≥ w` tends to `0`
- `ShellDensity.tendsto_outside_div_quarter`: The same in sphere form
- `ShellDensity.ncard_outside_le_unconditional`: The count

#### `ShellSixth`: For every w > 1/6, almost every zero lies within w of the critical line

- `ShellSixth.emApprox_zeta23`: The Euler–Maclaurin approximation of `ζ` by its partial sums
- `ShellSixth.tendsto_NX_div_sixth`: For every `w > 1/6`, the proportion of zero pairs up to height `T` with `|β − ½| ≥ w` tends to `0`
- `ShellSixth.tendsto_outside_div_sixth`: The same in sphere form

#### `SlogZeta`

- `SlogZeta.Slog_eventually`: `S(T) = O(log T)`, eventually
- `SlogZeta.Slog_zeta`: `S(t) = O(log t)` on `t ≥ 14`
- `SlogZeta.wall_law_zeta_S`: 1ca(i)–(iii) for ζ, with von Mangoldt's bound proved

#### `ZeroCount`: The Riemann–von Mangoldt formula, in Mathlib's terms

- `ZeroCount.riemann_von_mangoldt`: The Riemann–von Mangoldt formula

#### `ZeroOrder`: The order of a zero of `ζ` is `O(log |γ|)`, with explicit constants

- `ZeroOrder.im_ne_zero`: No nontrivial zero of `ζ` is real
- `ZeroOrder.analyticOrderAt_le`: The order of a zero of `ζ` is `O(log |γ|)`

#### `ZeroWindow`: Bounded gaps between the ordinates of the zeros of `ζ`

- `ZeroWindow.zero_in_window`: Bounded gaps between the zeros of `ζ`
