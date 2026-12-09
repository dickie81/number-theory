# Arithmetic universes: numerical experiments

These scripts are exploratory numerics. Nothing here is proved in Lean, and nothing in `lib/` depends on them. The exceptions are the results marked as proved in Lean, in six modules on the branch `hypercharge-fermat`: `HyperchargeFermat`, `GenerationMoments`, `MinimalGeneration`, `ChargeLattice`, `ConditionalThrees` and `LevelOneTwist`.

They test one physical picture. A uniformly accelerated observer sees a Rindler wedge. Its optical metric is ℝ × H³, on which classical Yang–Mills is conformally invariant. Quotient H³ by a Bianchi group Γ = PSL(2, O_K) and you get an "arithmetic universe". There, a field's ring-down frequencies (its quasinormal modes) are zeros of L-functions. A field's stationary spectrum consists of automorphic forms.

The 2+1 analogue uses SL(2, ℤ)\H². Its Lean counterpart is `lib/core/ModLaxPhillips.lean` (`rh_iff_uniform_decay`).

Requirements: `numpy` and `mpmath`; `scipy` for the billiard, Hecke and level-statistics scripts; `sympy` for `minimal.py`, `level_one_twist.py`, `field163.py`, `observers.py` and `highdim/`. Run each script from the directory you want its `.npy` output in.

## Ring-down: a falling front

A horocycle (in 2+1) or horosphere (in 3+1) at height y = e^{−τ} falls into the cusp as boost time τ runs. Its deviation from equilibrium is a sum over L-function zeros ρ, each term proportional to e^{−(2−ρ)τ}. Here 2 − ρ is the 3+1 convention; in 2+1 the exponent is (1 − ρ/2)τ.

The fits use a matrix pencil (Prony's method) on exact prefix sums. The zeros the fit returns are checked independently against the L-functions.

| Script | Universe and channel | Signal | Fitted modes |
|---|---|---|---|
| `front.py`, `pencil.py` | SL(2, ℤ)\H², scalar | horocycle average of an incomplete Eisenstein series | zeros of ζ; one decay rate, 3/4 |
| `picard.py`, `picard_fit.py` | PSL(2, ℤ[i])\H³, scalar | y² Σ a(n)(1 − ny)₊⁴ with Σ a(n)n^{−w} = ζ_K(w−1)/ζ_K(w) | zeros of ζ·L(χ₋₄); one decay rate, 3/2 |
| `zomega.py` | PSL(2, ℤ[ω])\H³, scalar and helicity 3 | the same kind of sum | ζ·L(χ₋₃), and a weight-7 level-3 CM form |

In this picture, the Riemann hypothesis (or GRH) is equivalent to every ringing mode decaying at a single rate. The trivial zeros give overdamped modes.

## Helicity selection rule

Under γ ∈ Γ, a helicity-h field picks up the phase (c̄/c)^h. This is a Hecke character of infinity type 2h, so the cusp-to-cusp channel is governed by the L-function of a weight 2h + 1 CM form.

The channel rings only if |μ_K| divides 2h, where μ_K is the group of units of O_K. The reason is that the units act as rotations of the cusp, and a rotation kills any phase that is not invariant.

| Script | Channel | Prediction | Identified form |
|---|---|---|---|
| `gluon_check.py` | the helicity-flip phase, checked by finite differences | (c̄/c)^h | – |
| `gluon.py`, `gluon_fit.py` | level-2 Picard cover, h = 1 | rings | η(4z)⁶ (weight 3, level 16) |
| (Picard, h = 1) | full Picard group | silent, since 4 ∤ 2 | – |
| `graviton.py` | Picard, h = 2 | rings | η(z)⁴η(2z)²η(4z)⁴ |
| `zomega.py` | ℤ[ω], h = 3 | rings | weight-7 level-3 CM form |
| `photon_m2.py` | ℚ(√−2), h = 1 | rings (units ±1 only) | η(z)²η(2z)η(4z)η(8z)² (weight 3, level 8) |

**Scope note.** The Lean RH/GRH archive covers RH and Dirichlet L-functions only. The scalar channels are covered by it; every channel of helicity ≥ ½ needs GRH for Hecke characters, the fermion channels of the section "What is a particle here?" included.

## The photon gap (`gap/`)

Free Maxwell theory on PSL(2, O_K)\H³ is gapped exactly when K = ℚ(i) or ℚ(√−3). In those two fields the cusp's rotation kills dz, and H¹ = 0, so there is neither a continuous spectrum nor a zero mode. The photon modes are then the eigen-1-forms of curl: *dω = μω.

`gap/hejhal.py` implements Hejhal's method on the Picard group, for scalar Maass forms and for curl eigen-1-forms. It works by pulling sample points back into the fundamental domain with analytic Jacobians; its self-test checks these Jacobians against finite differences.

- `gap/scan_scalar.py`: the validation run. It recovers the known Picard Maass eigenvalues r = 6.62 and 8.56.
- `gap/scan_photon.py`: a coarse scan of μ ∈ [0.3, 9], then golden-section refinement in two independent setups.
- `gap/check_photon.py`: the checks on the eigenvalue it finds (depth, low-μ range, null space, Hecke relations, symmetries).

**Result:**
- **The first eigenvalue.** μ₁ = 8.64120 in curvature units; both setups agree to 5 decimals, with σ_min = 1.4 × 10⁻⁷ against a background of about 1.
- **No other eigenvalue below it.** The scan of [0.02, 9] finds no other eigenvalue, and the null space at μ₁ is 1-dimensional: the next singular value is 0.69.
- **It is a Hecke eigenform.** Its coefficients are multiplicative across coprime Gaussian integers to 5–6 digits, for example |c(1+3i)| = 0.226787 against |c(1+i)c(2+i)| = 0.226786.
- **It is odd under z → iz:** c(i) = −c(1).
- **It is not Galois-invariant:** |c(2+i)| = 0.1426 but |c(2−i)| = 1.0290 (labelled by Fourier index; in `gap/photon_hecke.txt` the same two values sit at 2 − i and 2 + i). So it is not a base change from ℚ. Its partner at −μ₁ is the complex conjugate.

## Both gapped universes, photon and scalar (`gap/bianchi.py`)

`gap/bianchi.py` is a version of the solver that works for any Euclidean O_K. It imposes no symmetry: the expansion runs over the whole dual lattice. Sample points are pulled back by translations and by the inversion S alone, which generate PSL(2, O_K) for Euclidean O_K (Cohn). Because nothing about the units is imposed, invariance under the cusp rotations is an output of the solve, so it serves as a check.

The scripts:
- `bianchi.py scan|sscan`: coarse scans of the smallest singular value, for photons and scalars respectively.
- `refine.py`: golden-section refinement in two setups.
- `hecke2.py`: tests one eigenform.
- `hecke_pair.py`: splits a 2-dimensional eigenspace into Hecke eigenforms.

**Validation.** The solver reproduces the Picard scalar eigenvalues 6.62212 and 8.55525, and the Picard photon μ₁ = 8.64120. It does so without the rotation symmetry that `hejhal.py` imposes.

**Scans.** Picard was scanned over μ ∈ [0.3, 12.5] and ℤ[ω] over μ ∈ [0.3, 13]. Each scan steps 0.01 in μ; every dip was refined in two setups, which agree to all quoted digits (σ_min ≲ 10⁻⁷). Only μ > 0 is listed. The mirror z → z̄ maps μ to −μ.

| Universe | Field | Eigenvalues (curvature units) |
|---|---|---|
| Picard ℤ[i] | photon, curl μ | 8.64120 (o), 9.20351 (e), 9.85656 (o), 11.42472 (e), 11.77958 (o), 12.21505 (e) |
| Picard ℤ[i] | scalar r | 6.62212 (o, L), 8.55525 (e, L), 10.18080 (o, L), 11.10857 (e, L), 12.11527 (mirror pair) |
| Eisenstein ℤ[ω] | photon, curl μ | 10.09110 (o), 10.54002 (e), 12.48308 (o) |
| Eisenstein ℤ[ω] | scalar r | 7.07200 (o, L), 11.00811 (o, L), 12.50010 (e, L) |

How to read the labels:
- **o / e:** odd or even under the extra isometry z → uz, where u = i for ℤ[i] and u = −ω for ℤ[ω]. This isometry normalises the group without belonging to it.
- **L:** Galois-invariant. The coefficients satisfy c(π) = c(π̄) to 10⁻⁵–10⁻⁷, which means the form is a lift (possibly twisted) from GL(2) over ℚ, with r_K = 2r_ℚ.
- **Mirror pair:** a 2-dimensional eigenspace. Splitting it gives two Hecke eigenforms that are each other's Galois conjugates (c(2+i) and c(2−i) are swapped).
- **In the billiard section's labels:** o / e is ρ = − / +, L is a single form with t = +, and a mirror pair is (ρ, +), (ρ, −).

Every listed form passes four tests:
- invariance under the PSL rotation, which was not imposed;
- the Hecke relation c(π)² − c(π²) = 1 at every prime where c(π²) is resolved;
- multiplicativity over coprime pairs;
- real coefficients.

**Galois conjugation is parity.** The mirror z → −z̄ is the Galois action c(α) → c(ᾱ) on the Fourier coefficients (it swaps 𝔭 and 𝔭̄). On ℤ[i] the mirror z → z̄ gives the same, because z → −z is in the group; on ℤ[ω] the two differ by the parity ρ. It is also an orientation-reversing isometry, so it sends a curl eigenform with eigenvalue μ to one with eigenvalue −μ. Suppose a photon mode were Galois-invariant, even up to a twist. Its mirror image would then lie in the same automorphic representation (by strong multiplicity one). That representation's archimedean component, a principal series π(±2, ν), has a single curl sign. So the mirror image would have the same μ, which is impossible for μ ≠ 0. Hence no photon mode is a lift from ℚ. Every Galois pair of photon forms is a helicity doublet ±μ.

The same conclusion follows from base change directly. Lifts from ℚ produce spin-1 forms only at ν = 0, as harmonic forms (weight 2), and H¹ = 0 here.

Scalars have no handedness. A scalar eigenform is either mirror-symmetric (a lift) or comes with its mirror image at the same r. On Picard, r = 12.11527 is the first such degenerate pair. Below it, every scalar form is a lift.

**Counting.** Below 12.5 on Picard there are 6 scalar forms (counting multiplicity) and 6 photon modes per helicity. Below 13 on ℤ[ω] there are 3 of each. This is consistent with both fields following the same Weyl law, one scalar per photon polarisation, with the same cusp correction. The photon spectrum, however, has no lifts, and at low energy lifts are most of the scalar spectrum.

**Gaps.** The photon gap is 8.64120 on Picard and 10.09110 on ℤ[ω]; the scalar gap is 6.62212 on Picard and 7.07200 on ℤ[ω]. The smaller universe (volume 0.1692 against 0.3053) has the larger gaps. Scaling by vol^(−1/3) predicts a photon gap of 10.5 for ℤ[ω].

## Three follow-up questions

### Why are ℚ(i) and ℚ(√−3) special? Light across the Euclidean universes

**The answer depends on the group.**
- **In PSL(2, O_K):** ℚ(i) and ℚ(√−3) are the only fields with units beyond ±1, so only their cusps rotate.
- **In PGL(2, O_K):** every cusp rotates by π. The element that acts by −1 on the cusp line and +1 on a complement lies in GL₂(O_K) for every K.

**Consequences for PGL universes.**
- **The dz constant terms die.** The photon spectrum is then discrete in every Bianchi PGL universe.
- **The gap becomes a cohomology question.** Light is gapped iff there are no L² harmonic 1-forms, that is, no cuspidal cohomology invariant under PGL.
- **Fourteen universes are gapped.** The cuspidal cohomology of PSL(2, O_d) vanishes for exactly 14 fields, d ∈ {1, 2, 3, 5, 6, 7, 11, 15, 19, 23, 31, 39, 47, 71} (Krämer; Vogtmann). So all 14 of these PGL universes have gapped light.
- **The zero modes outside the list.** For other d the PSL universe has harmonic photon zero modes. These are weight-2 level-one Bianchi forms: mostly lifts, rarely genuine (Rahm–Şengün, LMS J. Comput. Math. 16 (2013)), and tied to elliptic curves or abelian varieties with good reduction everywhere. An example is ℚ(√−259), whose level-one weight-2 newforms (a mirror pair) are attached to such curves.
- **Whether they survive in the PGL quotient** depends on the form. For ℚ(√−259) they do; see [Massless light](#massless-light-the-ℚ259-universe-zero_modee259py) below.

Photon gaps in the five Euclidean PGL universes (`bianchi.py scan Kp …`, where the suffix p adds the PGL rotation). Each value was refined in two setups that agree to all quoted digits. The first mode of each universe passes the Hecke tests in `hecke2.py`, as do the second modes for d = 7. Every mode tested is a Hecke eigenform and is not Galois-invariant.

| d | vol PGL(2, O_d)\H³ | photon μ (μ > 0) | μ₁ · vol^(1/3) |
|---|---|---|---|
| 1 | 0.15266 | 9.20351, 11.42472, 12.21505 (the even Picard modes) | 4.92 |
| 3 | 0.08458 | 10.54002 | 4.63 |
| 2 | 0.50192 | 6.764798, 7.458751, 8.851050, 9.393561, 9.442627 | 5.38 |
| 7 | 0.44446 | 6.914231, 7.598549, 9.399057 | 5.28 |
| 11 | 0.69130 | 5.929260, 6.531400; scan dips near 8.03, 8.26, 8.75, 9.49 (not refined) | 5.24 |
| 19 (non-Euclidean; predicted in advance) | 1.32657 | 4.622393, 4.818718, 5.692659, 6.423106 | 5.08 |
| 43 (predicted 3.19 in advance: **missed**) | 4.05650 | 2.767070, 3.115446, 3.580512, 3.768495, 4.104908 | 4.41 |
| 67 (two laws pre-registered: **both missed**) | 7.70892 | 1.878851, 2.640688; scan dip near 3.15 (not refined) | 3.71 |

For the six small universes (d ≤ 19) the gap is set mainly by the size of the universe: μ₁ ≈ 5.1 · vol^(−1/3), to within about ±6%. The law fails for the two large ones, d = 43 and d = 67; see below. The scans start at μ = 0.3 and find nothing below these gaps. The absence of a μ = 0 mode is the cohomology theorem, not a numerical result.

**A prediction tested.** ℚ(√−19) is the one gapped class-number-one field that is not Euclidean, so its group is not generated by translations and S.
- **Prediction, recorded before any computation.** The five Euclidean universes give μ₁·vol^(1/3) = 5.09 ± 0.31, so μ₁ = 4.63 (±1σ band 4.35–4.92).
- **Measurement.** The scan used the new general Ford reduction (`bianchi.py scan 19p 0.3 6.5 0.025 10 0.27 0.34`). It found nothing below 4.6, and the first mode refined to μ₁ = 4.622393 in two setups (R = 10 and R = 11) that agree to every digit.
- **Result.** μ₁·vol^(1/3) = 5.079, 0.04σ from the centre.
- **Hecke test** (`hecke2.py 19p …`). The mode passes: c(p)² − c(p²) = 1 to 10⁻⁶ at seven primes, and multiplicativity holds. It is chiral like every massive photon, with c = +0.653 and −1.882 on the two primes above 5.

**What the law says.** μ₁·vol^(1/3) = constant is the same statement as "the Weyl count vol·μ₁³/(6π²) is constant at the first mode". For curl eigenvalues of one sign that count is vol·μ³/(6π²). Its value at μ₁ is 2.01, 1.67, 2.62, 2.48, 2.43 and 2.22 for d = 1, 3, 2, 7, 11, 19. So light's first standing wave appears once the universe has Weyl room for about two.

**A failed prediction.** ℚ(√−43) has class number 1, is not Euclidean, and its PGL universe is gapped (see the zero-mode census below).
- **Prediction, made in advance.** μ₁ = 3.19, band 3.00–3.39.
- **Measurement.** `scan 43p 0.3 4.2 0.025 13 0.17 0.22` gave μ₁ = 2.767070 in two setups (R = 13 and R = 14).
- **The mode is genuine.** It passes the Hecke test to 10⁻⁶ and is chiral, so this is not a solver artefact.
- **Result.** μ₁·vol^(1/3) = 4.41, 2.2σ below the law (Weyl count 1.45). The volume law, fitted on small universes, fails on one six times larger than any of them.

**A candidate replacement, found after the miss.** For every one of these fields the smallest Kaluza–Klein momentum around the cusp is κ_min = 2π·min|k| = 4π/√|D|.
- **The ratio μ₁/κ_min** is 1.453, 1.465, 1.456, 1.523, 1.565, 1.603 and 1.444 for d = 3, 1, 7, 2, 11, 19, 43. That is 1.50 ± 4%, with no outlier. In other words μ₁ ≈ 6π/√|D|: the gap is set by the cusp's cross-section, not the volume.
- **It is a post-hoc fit** and counts for nothing until tested.

**Pre-registered test, committed before the run.** ℚ(√−67), with vol PGL = 7.70892 and κ_min = 1.5352, separates the two laws by 12%:
- volume law: μ₁ = 2.58;
- cusp law: μ₁ = 2.30 ± 0.09.

The same run counts zero modes at μ = 0. The ℚ(√−43) pattern (a twisted base change, odd under z → −z) suggests the PSL zero modes of ℚ(√−67) are all PGL-odd, which would leave the PGL universe gapped.

**Outcome: both laws fail.**
- **Measurement.**
  - `scan 67p 0.3 3.2 0.05 16 0.135 0.175` found dips at 1.90, 2.65 and 3.15, and nothing below.
  - The first refinement of the 1.90 dip stopped at the edge of its ±0.012 bracket (1.888, smin 8·10⁻³). Re-centred at 1.878, it converged to μ₁ = 1.878851 in two setups (R = 16 and R = 17). The setups agree to every digit, with smin 5·10⁻⁶ and the next singular value at 0.49.
- **The mode is genuine.**
  - It passes the Hecke test: c(p)² − c(p²) = 1 to 10⁻⁶ at six primes, and multiplicativity holds.
  - It is PGL-even and chiral, with c = −1.590 and −0.712 on the two primes above 17.
  - The second mode, 2.640688, passes the same tests.
- **Volume law.** It predicted 2.58. The measured μ₁·vol^(1/3) = 3.71 is 4.4σ below 5.09 ± 0.31.
- **Cusp law.** It predicted 2.30 ± 0.09. The measured 1.879 is 4.7σ low, and μ₁/κ_min = 1.22 against 1.45–1.60 for the seven smaller fields.
- **Weyl count at μ₁.** It is 0.86. The first standing wave of light arrives before Weyl's law makes room for one, whereas the small universes give 1.7–2.6.
- **Zero modes.** As expected, both PSL zero modes are PGL-odd (see the census below), so the PGL universe is gapped.

**What survives.** Neither one-parameter law holds as the universe grows. The first mode sinks below both: in Weyl units it falls from about 2 (d ≤ 19) to 1.45 (d = 43) and then 0.86 (d = 67).

One untested reading: in a small universe the bottom of the spectrum is sparse and rigid, so μ₁ sits near a fixed Weyl count. In a large one, μ₁ is the lowest of many levels and its position is a fluctuation. If so, the gap's scatter is set by the level statistics, which the pre-registered test below measures. They came out Poisson.

### The photon's L-function (`photon_L.py`)

Take an even (PGL-invariant) eigenform and restrict it to the geodesic z = 0, which joins the cusps 0 and ∞. The inversion S acts on this geodesic by y → 1/y.
- **Photon:** the vertical component of the 1-form flips sign, because dy → −dy/y². With Λ(s) = π^(−2s) Γ(s + ½ + iμ/2) Γ(s + ½ − iμ/2) L(s), this gives Λ(s) = −Λ(1 − s).
- **Scalar:** there is no sign, so Λ(s) = π^(−2s) Γ(s + ir/2) Γ(s − ir/2) L(s) satisfies Λ(s) = +Λ(1 − s).

In local-Langlands terms, a spin-1 mode has archimedean parameters (z/|z|)^(±1) and root number i·i = −1.

**Every even photon mode therefore has L(½) = 0.** The centre value is ∫ω, the line integral (Wilson line) of the standing wave along the cusp-to-cusp geodesic. S reverses that geodesic, so the integral vanishes.

Checks on Picard, with a(n) built from Hecke eigenvalues for n ≤ 200:
- **Functional equations.** φ(1/x) = ε x φ(x) holds to 10⁻⁵ (photon) and 10⁻⁶ (scalar) at real and complex x. The wrong sign fails with relative error 2.
- **Critical-line zeros** (sign changes of Λ, two contour rotations agreeing):
  - photon μ = 9.20351: γ = 0 (forced; |L| grows linearly away from it), then 8.120, 9.484 and 11.079;
  - scalar lift r = 8.55525: γ = 7.420 and 10.194, with L(½) = 2.756.

### Interactions: three-gluon couplings (`couplings.py`)

**What interactions break.** Hecke operators are correspondences, not isometries, so the cubic term of Yang–Mills breaks the Hecke structure.

**What survives.**
- **Isometry selection rules.** These remain exact.
- **Arithmetic coupling strengths.** For curl eigenforms the vertex between modes 1, 2, 3 is (μ₁ + μ₂ + μ₃) T₁₂₃ times f^{abc}, with T₁₂₃ = ∫ω₁∧ω₂∧ω₃. By Ichino's formula, T² is proportional to L(½, π₁×π₂×π₃) / ∏L(1, Ad πᵢ), times local factors.

**Results**, for the six Picard modes and their mirror images (220 triples):
- **Parity selection rule.** T vanishes to 10⁻¹⁴ whenever the product of z → iz parities is −1.
- **Mirror antisymmetry.** T(σ₁, σ₂, σ₃) = −T(1, 2, 3) to 10⁻¹⁶.
- **No extra vanishing.** All 110 parity-allowed couplings are nonzero, with |T| from 0.0033 to 1.0. This fits the archimedean triple-product root number for even triples, i¹² = +1.
- **The strongest vertex** is the lowest triad (8.64, 9.20, 9.86), with T = 0.996 and V = 27.6.

## Two further digs

### Massless light: the ℚ(√−259) universe (`zero_mode/e259.py`)

Outside the fourteen gapped fields light can have a zero mode: a harmonic 1-form (curl eigenvalue μ = 0), which is a weight-2 level-one Bianchi cusp form. For ℚ(√−259) these zero modes are elliptic curves.

**LMFDB data** (looked up, not recomputed):
- **Newforms.** Two level-one weight-2 newforms, 2.0.259.1-1.1-a and -b. Both have sign −1, are twists of base change, and are not CM.
- **Curves.** Four elliptic curves with good reduction everywhere: 1.1-a1, a2, b1, b2. All have rank 1 and are ℚ-curves, with j = 4096 for a1 and b1 and j = 3376³ for a2 and b2.

**What `e259.py` checks**, in exact arithmetic over O_K with a = (1 + √−259)/2. The curve a1 is y² + y = x³ + x² + (3 − a)x − 6, and b1 is its Galois conjugate.
- **j-invariant.** j = 4096 for both curves.
- **Good reduction everywhere.** The discriminant ideal is 𝔭₅¹², the twelfth power of one prime above 5. That prime is non-principal: no element has norm 5. Since j is a 5-adic unit, the model is non-minimal at 𝔭₅ by exactly one step, so the reduction is good at every prime.
- **Frobenius traces** at all 39 split primes p < 400. These are the zero mode's Hecke eigenvalues.
  - Every trace is within the Hasse bound.
  - a_P(b1) = a_P̄(a1).
  - a_P̄ = (−7/p)·a_P in every case (three primes have a_P = 0). Here (−7/p) is the genus character of ℚ(√−259) at P, since −259 = −7·37.

**Reading 1: the root number −1 is the photon's.**
- A level-one form has no ramified finite places, so its root number is purely archimedean.
- The archimedean factor Γ(s + ½)² is the μ → 0 limit of the photon's Γ(s + ½ ± iμ/2), with root number i·i = −1.
- So L(½) = 0. This is the same forced zero as the central Wilson line of every even photon.
- By the parity conjecture the rank is odd, and LMFDB lists rank 1. The forced zero that kills a massive photon's central Wilson line is, for the massless one, a point of infinite order.

**Reading 2: massless light can be non-chiral.**
- Galois conjugation is the mirror, and for μ ≠ 0 it flips helicity. So no massive photon is Galois-invariant.
- Here the mirror image of form a is form b, and the table shows b = a ⊗ χ_genus.
- χ_genus is a class-group character, so it is trivial on the principal component GL₂(O_K)\H³, which is the PGL universe.
- So a and b restrict there to the same harmonic 1-form, and that form is its own mirror image. It is a lift (a twist of the base change attached to the ℚ-curve), as the earlier rule predicts: spin-1 lifts occur only at μ = 0.

**Reading 3: the zero mode survives in the PGL quotient.**
- The LMFDB forms are level-one GL₂ forms with trivial central character.
- Restricted to the principal component, such a form gives a GL₂(O_K)-invariant harmonic 1-form. It is nonzero, because its coefficient at the ideal (1) is 1.
- So the PGL universe of ℚ(√−259) has massless light, with no gap.
- This uses the standard adelic dictionary, not a computation here.

### Wilson lines between cusps (`gap/wilson.py`)

L(½) is the Wilson line of an even photon from the cusp 0 to ∞. The other cusps a/c give the rest of the Wilson-line spectrum, W(a/c) = ∫ω along the vertical geodesic from a/c to ∞.
- **Path dependence.** For μ ≠ 0 the form is not closed, so W belongs to the geodesic, not just its ends.
- **On the name.** The photon is a U(1) gauge field, and ∫ω along a path is the phase of its Wilson line; that is the sense used here. Number theorists call the same integral a period (a modular symbol). In the arithmetic gauge theory of Ben-Zvi, Sakellaridis and Venkatesh a geodesic period is a boundary condition, and their Wilson loops are traces of Frobenius, which here are the Hecke eigenvalues c(𝔭). The two gauge theories are different (a literature sweep's correction).
- **Method.** The script moves the lower part of the geodesic to the cusp ∞ with γ = [[x, y], [c, −a]], where xa + yc = −1. The result must not depend on the height of that split, which is the automorphy test.

**Two exact rules.**
- **Reversal.** γ maps the geodesic over a/c onto the one over −a⁻¹/c, reversed. Units, translations and the PGL rotation leave W unchanged for an even form, so W(a⁻¹/c) = −W(a/c).
- **Forced zeros.** When a² ≡ unit mod c, an element of PGL(2, ℤ[i]) swaps a/c and ∞, so W(a/c) = 0. This is the same mechanism as L(½) = 0.

**From Wilson lines to L-values.**
- Fourier analysis on G = (ℤ[i]/c)^*/units turns Wilson lines into twisted central values: Σ_a χ̄(a) W(a/c) is a nonzero multiple of L(½, f ⊗ χ), by Birch's lemma (Gauss sum and gamma factor).
- Every character χ below is primitive.
- Since W(a⁻¹) = −W(a), the sum vanishes for every real χ. So every quadratic twist inherits ε = −1.

**Results** for μ = 9.20351 (the R = 20 solution), over 11 moduli c with N(c) ≤ 37: 40 cusp classes, of which 14 are forced zeros.

| check | result |
|---|---|
| forced zeros | \|W\| ≤ 4·10⁻¹³. This is mainly the computed form's evenness c(ik) = c(k), so it is a consistency check rather than an independent one. |
| unforced cusps | all 26 nonzero, \|W\| ≥ 0.64 |
| split independence (automorphy) | drift ≤ 4·10⁻⁶ for N(c) ≤ 17, ≤ 2·10⁻⁴ for N(c) ≤ 29, ≤ 10⁻³ at N(c) = 37; R = 14 and R = 20 agree to 5 digits at small c |
| quadratic characters (mod 3, 4+i, 5) | all three sums are exactly 0 |
| characters of order 3, 4, 5, 7, 9 | all 26 sums nonzero (min 0.456), so L(½, f ⊗ χ) ≠ 0 for each |

**Chirality.**
- \|W\| is 1.311 on the cusps over 3 + 2i but 4.807 over its mirror 3 − 2i. The cubic twisted values differ by the same factor of 3.67.
- Since L(½, f ⊗ χ^σ) = L(½, f^σ ⊗ χ), and f^σ is the opposite-helicity photon, left- and right-handed light see the same cubic character with different strengths.

### Massless light in the ℚ(√−43) universe: a twisted abelian surface (`zero_mode/zero43.py`)

**Solver extensions.**
- **Every class-number-one field.** `bianchi.py` now reaches the non-Euclidean fields 19, 43, 67 and 163 with a general Ford reduction: translate, then invert in the lowest sphere |cz + d|² + |c|²y² < 1 over all coprime (c, d), and repeat. On Picard it reproduces 8.641198 (PSL) and 9.203514 (PGL) exactly.
- **μ = 0 is allowed.** The photon modes are now scaled by μ, which changes nothing for μ ≠ 0. At μ = 0 each mode is d of the harmonic function y K₁(2π|k|y) e(⟨k, z⟩), so a solution there is a harmonic cusp 1-form: massless light.

**Zero-mode census.** Smallest singular value at μ = 0, with the next one in brackets.

| universe | PSL | PGL |
|---|---|---|
| ℚ(i) | 0.91 | 0.93 |
| ℚ(√−19) | 0.84 | 0.68 |
| ℚ(√−43) | **9·10⁻⁷** (0.77) | 0.52 |
| ℚ(√−67) | **1.3·10⁻⁶, 1.7·10⁻⁶** (0.68) | 0.42 |

**ℚ(√−43) has exactly one massless mode in its PSL universe.**
- **It is a true μ = 0 mode.** The smallest singular value grows linearly with μ: 0.11 at μ = 0.1 and 0.32 at 0.3.
- **It is odd under z → −z** (c(−α) = −c(α)). So the PGL universe of ℚ(√−43) is gapped, although its PSL universe is not.
- **It is a Hecke eigenform.** Two setups agree to 10⁻⁸, and c(π)² − c(π²) = 1. The eigenvalues are integers and equal on conjugate primes.

**What it is: a prediction tested against LMFDB.**
- **Hypothesis.** The mode is BC(g) ⊗ ψ_K, where:
  - ψ_K is the unitary CM character of conductor (√−43), whose finite part is the Legendre symbol mod √−43 (odd, as the unit −1 requires);
  - g is a weight-2 newform on Γ₀(43²) with trivial character.
- **Translation.** With ε(α) the Legendre character:
  - split p = N(α): a_g(p) = c(α)·√p·ε(α);
  - inert p: a_g(p)² = c(p)·p·ε(p) + 2p.
- **Predictions from the zero mode.**
  - Split primes: integers, identical from α and ᾱ.
  - Inert primes: a_g(p)² = 6 or 24, so g has coefficient field ℚ(√6).
- **Test.** LMFDB has exactly one orbit at level 1849 with that field, 1849.2.a.g, with inner twist by χ₋₄₃ and rank 1. Its coefficients, read from LMFDB's `mf_hecke_nf` record, **match at all 16 primes p ≤ 59**:
  - nine split primes, with a_g = −1, −3, −7, +1, −3, −5, −10, −1, −10 at p = 11, 13, 17, 23, 31, 41, 47, 53, 59;
  - seven inert primes, with a_g = ±√6 or ±2√6 exactly where 6 or 24 was predicted.

**Reading.**
- **Why the eigenvalues are rational.** g is an abelian surface over ℚ with real multiplication by ℚ(√6). Its inner twist g ⊗ χ₋₄₃ = g^σ makes the two conjugates share one base change, so the orbit collapses to a single rational Bianchi form. That is also why the zero mode fixes inert a_p only up to sign.
- **Why the level is one.** Twisting by ψ_K removes the ramification at 43. ψ_K is the Hecke character of the CM elliptic curve with CM by O_K, which is LMFDB's only CM form at this level, 1849.2.a.b.
- **Why the mode is PGL-odd.** The twisted form's central character has infinity type (z/|z|)².
- **Its L-function** is, by the standard identity, the Rankin–Selberg product L(1849.2.a.g × 1849.2.a.b, s). Its central value vanishes for the same geometric reason as every photon's.
- **Consistency with known results.**
  - There is no elliptic curve with good reduction everywhere over an imaginary quadratic field of class number prime to 6 (Stroeker, Pacific J. Math. 108 (1983), Theorem 1.9, which rests on a theorem of Setzer). So massless light here cannot be an elliptic curve, and it is not.
  - d = 43 is not among Rahm–Şengün's fields with genuine level-one classes, and this mode is a twist of base change.
  - LMFDB lists no level-one trivial-character Bianchi newform over ℚ(√−43), consistent with the empty PGL census.

**Caveats.**
- "Exactly one" is numerical: the next singular value is 0.77. The dimension is not printed in the sources checked.
- The LMFDB coefficients are external data.

### ℚ(√−67): two massless photons, one abelian fourfold (`zero_mode/zero_cm.py`)

`zero_cm.py` generalises `zero43.py`:
- It counts the zero modes.
- It splits the null space into Hecke eigenforms, by fitting the action of T_π at two split primes.
- It applies the same twisted-base-change dictionary to each eigenform.
- On d = 43 it reproduces the table above, and adds a_g(67) = +9 and a_g(79) = −6. These agree with the LMFDB values the lookup agent reported for 1849.2.a.g; they were not re-checked against the API record.

**ℚ(√−67) results** (R = 16, Ys = [0.135, 0.175]):
- **Two zero modes in the PSL universe, none in the PGL universe.** Both modes are odd under z → −z, as committed before the run.
- **They are Hecke eigenforms.** T_π leaves the null space invariant (residual ≤ 2·10⁻⁷), and c(π)² − c(π²) = 1 holds at the low primes.
- **They are Galois conjugates over ℚ(√5).** For example a_g(17) = ±2√5 and a_g(19) = −(5 ± 3√5)/2.
- **The inert primes need a degree-4 field.** a_g(2)² = (9 ∓ √5)/2, so the predicted g has a four-dimensional coefficient field, with minimal polynomial of a_g(2) equal to x⁴ − 9x² + 19, and an inner twist by χ₋₆₇.

**The test is Galois-invariant.** Predicted traces of g are 2·Tr a_p at split primes and 0 at inert primes, for 16 primes up to 73.
- **Traces.** Among the 18 newform orbits at level 4489 = 67² (LMFDB `mf_newforms` API), exactly one matches all 16: **4489.2.a.e**. It has dimension 4, an inner twist, no CM and rank 1.
- **Field polynomial.** LMFDB gives x⁴ − 9x² + 19 for that orbit, with generator a_2, which is the predicted polynomial.
- **Individual coefficients.** In LMFDB's basis, a₁₇ = 18 − 4a₂² = ∓2√5 and a₁₉ = 3a₂² − 16 = (−5 ± 3√5)/2, each paired with the zero mode that has the matching a₂².
- **The twist character.** The CM character ψ_K is LMFDB's only CM form at this level, 4489.2.a.b.

**Pattern so far.** For d = 43 and d = 67 every massless photon of the PSL universe is:
- PGL-odd, so the PGL universe is gapped;
- the twisted base change BC(g) ⊗ ψ_K of a non-CM rank-1 newform on Γ₀(d²) with inner twist by χ₋d.

The number of photons equals half the dimension of g's orbit: 1 for 1849.2.a.g (dimension 2) and 2 for 4489.2.a.e (dimension 4). These counts, 1 and 2, agree with LMFDB's level-one weight-2 dimensions for the two fields, and with the dimension of the lift subspace given by Finis, Grunewald and Tirao (Experiment. Math. 19 (2010), Theorem 4.17, as a reviewer evaluated it). An earlier version of this file cited their tables from memory; they computed ten smaller fields, not these.

### ℚ(√−163): six massless photons, one number field (`zero_mode/field163.py`)

**Pre-registered** in `zero_mode/prereg_163.md`, before the run returned: exactly six zero modes; all odd under z → −z; six distinct Hecke eigenvalues at the prime above 41; and, as a guess, a single Galois orbit.

**The run** (`zero_cm.py 163 17 0.105 0.125`; 5,800 modes, five minutes).
- **Six zero modes.** The six smallest singular values at μ = 0 are 1.9·10⁻⁵ to 2.7·10⁻⁵, and the next is 0.54.
- **All six are odd under z → −z**, so the PGL universe of ℚ(√−163) is gapped, like the other eight.
- **All six are Hecke eigenforms.** c(π)² − c(π²) = 1 at the primes resolved, and the eigenvalues at conjugate primes agree.
- **Integrality.** With a(p) = c(π)·√p·ε(π) as for d = 43 and 67, the sum of the six a(p) is 0, −7, −14, −5, 15, −28 at p = 41, 43, 47, 53, 61, 71, each within 10⁻³ of the integer. At the twelve inert primes up to 37 the sum of the six values of a(p)² is an integer to 4·10⁻³.

**One Galois orbit.**
- **No sub-orbit.** No proper subset of the six has a near-integer sum at every split prime.
- **The characteristic polynomials.** At p = 41, 43 and 47 the six values round to the roots of
  - x⁶ − 122x⁴ + 244x³ + 3697x² − 14385x + 12329,
  - x⁶ + 7x⁵ − 95x⁴ − 165x³ + 2746x² − 5707x + 2851,
  - x⁶ + 14x⁵ − 30x⁴ − 858x³ − 2239x² + 33x + 441.

  Their discriminants are 14,613,673, a prime, times squares, and the three square cofactors have no common factor. So the three polynomials define one field, of discriminant 14,613,673. At 53, 61 and 71 the eigenvalues are less accurate and the rounding does not reproduce this.
- **The field.** LMFDB lists one sextic field of that discriminant, 6.6.14613673.1: totally real, Galois group S₆, class number 1, defined by x⁶ − 2x⁵ − 8x⁴ + 13x³ + 18x² − 15x − 14. With θ a root of it,
  - a(41) = 15 + 5θ − 14θ² − 7θ³ + 2θ⁴ + θ⁵,
  - a(43) = −3 − 11θ + 5θ² + 8θ³ − θ⁴ − θ⁵,
  - a(47) = 9 − 19θ − 16θ² + 19θ³ + 3θ⁴ − 3θ⁵.
- **Six photons, six embeddings.** Putting the six real roots of that polynomial for θ gives, one root for each photon, all three eigenvalues of that photon, to 2·10⁻⁴.

**A second set-up agrees** (`zero_cm.py 163 18 0.10 0.12`: a larger cutoff and other matching heights, seven minutes; output in `zero_mode/zero163_b.txt`).
- The same six zero modes: singular values 1.1·10⁻⁵ to 1.8·10⁻⁵, the next 0.54. The same traces, the same three polynomials, the same three expressions in θ.
- **A fourth prime.** This run also resolves p = 71: the polynomial rounds to x⁶ + 28x⁵ + 201x⁴ − 360x³ − 6181x² − 4564x + 59, the squarefree part of its discriminant is again 14,613,673, and a(71) = 11 + 26θ − 14θ² − 16θ³ + 2θ⁴ + 2θ⁵. One labelling of the six roots now reproduces all six photons at four primes, to 2·10⁻⁴.
- **A near-integer that means nothing.** At p = 43 two of the six exact roots sum to −4.99991. The Galois group S₆ moves that pair to every other pair, so the sum is not rational, and at the other three primes the same two photons sum to nothing near an integer.

**Reading.** The massless photons of this universe are the six real places of one number field, and S₆ permutes them. The pattern over the one-cusp universes is now: one photon with rational charges at d = 43, two conjugate over ℚ(√5) at d = 67, six conjugate over an S₆ sextic at d = 163.

**Caveats.**
- The eigenvalues are good to about four digits. The identification rests on the integrality checks, on the common prime in three discriminants, and on the three expressions in θ, whose coefficients are at most 19.
- By the dictionary of the two sections above, each photon is the twisted base change of a newform of level 163² = 26,569 with an inner twist. That level is beyond LMFDB's tables of modular forms, so the eigenvalues themselves have no external check. The field does.

## Is light chaotic? Level statistics (`gap/levels.py`)

**The question.** Take one symmetry class of photon modes: PGL-even, μ > 0. Do neighbouring eigenvalues repel each other?
- **GOE (they repel).** This is the generic answer for a chaotic system with a real operator. The curl *d on real 1-forms is one, and the geodesic flow on every one of these universes is chaotic.
- **Poisson (they do not).** For scalar fields on arithmetic surfaces and on arithmetic 3D tetrahedra, the spacings come out Poisson-like instead (Bogomolny–Georgeot–Giannoni–Schmit, "Arithmetical chaos", Phys. Rep. 291 (1997); Aurich–Marklof, Physica D 92 (1996); cited from memory, not re-checked). The proposed mechanism is the length spectrum. Lengths of closed geodesics are logarithms of algebraic integers, so they come with exponentially growing multiplicities, and these wash out the correlations that cause level repulsion.

For light the trace formula weights each closed geodesic by its holonomy, so the relevant spectrum is of complex lengths. In a Bianchi group these are logarithms of algebraic integers in quadratic extensions of K, and they too have exponentially growing multiplicities. The arithmetic argument therefore carries over, but nobody (to my knowledge) has tested it for a vector field.

**Pre-registered test, committed before the run.** ℚ(√−19), PGL-even, every photon level in 4.5 ≤ μ ≤ 15. The Weyl law predicts about 70 levels.
- **Prediction: Poisson.** The mean gap ratio ⟨r̃⟩ = ⟨min(sₙ, sₙ₊₁)/max(sₙ, sₙ₊₁)⟩ needs no unfolding. It should lie within 2σ of the Poisson value 0.386 and at least 2.5σ from the GOE value 0.531. The σ values come from simulated spectra of the same size, about 0.037 for 70 levels.
- **What counts as failure.** ⟨r̃⟩ within 2σ of GOE.
- **Completeness check, not part of the prediction.** A smooth fit Aμ³ + Bμ + C to the counting function should give A within 15% of the Weyl coefficient vol/(6π²) = 0.02240. Missing levels would show up as a low A.
- **Method.**
  - Scan s₁, s₂, s₃ at step 0.01, in two segments: R = 13 for μ ≤ 9.55 and R = 17 for μ ≥ 9.45. Both use Ys = [0.27, 0.34].
  - Resolve every dip on a grid of step 0.0025 and polish each zero by a V-fit.
  - Re-check every level in a second setup.
  - A pair closer than about 0.003 in μ could merge. That is about 3% of Poisson spacings at the top of the range. The s₂ column flags it.
- **Self-test.** On synthetic 70-level spectra the script gives ⟨r̃⟩ = 0.399 for a Poisson one, 0.3σ from Poisson, and 0.525 for a GOE one, 0.2σ from GOE.

### Outcome: Poisson, as predicted

- **The levels.** There are 66 PGL-even photon levels in 4.62 ≤ μ ≤ 14.94, listed in `gap/levels19p.txt`. Every one was re-checked in the second setup, where s₁ ≤ 3.6·10⁻⁵ (most are below 10⁻⁶).
- **Merged pairs.** The s₂ column flagged six clusters with s₂ < 0.01. I fixed the rule before computing any statistic: zoom-scan each flagged cluster at step 0.0002 (`levels.py zoom`) and count the zeros of s₁. Three clusters split:
  - a partner at 11.05532, a gap of 0.0018;
  - a partner at 13.27859, a gap of 0.00055;
  - a third level at 11.92987, inside the pair 11.9232/11.9325.

  The other three are clean pairs, with gaps 0.0052, 0.0055 and 0.0035. The new levels pass the second-setup check (s₁ ≈ 3·10⁻⁷). The pre-registration expected about 3% of spacings to merge, and three of 65 did.
- **The pre-registered statistic.** ⟨r̃⟩ = 0.369. Simulated 66-level spectra give 0.386 ± 0.040 for Poisson and 0.531 ± 0.038 for GOE. The measured value is **−0.4σ from Poisson and −4.3σ from GOE**, so the prediction passes on both counts.
- **Completeness.** The fitted A = 0.02225, against the Weyl value 0.02240, a difference of 0.7%. Without the three zoom levels A was 9% low (0.02037), and ⟨r̃⟩ was 0.387 (+0.0σ from Poisson, −3.8σ from GOE). The verdict does not depend on them.
- **Not registered.** These are secondary checks:
  - 20% of unfolded spacings fall below 0.25 (Poisson 22%, GOE 5%);
  - the Brody parameter is q = 0.13;
  - the log-likelihood ratio GOE:Poisson is −20.5;
  - the KS p-values are 0.16 against Poisson and 0.055 against GOE.

**What it means.**
- **Photons do not repel.** The rays of light in this universe are chaotic, yet neighbouring photon frequencies behave as if uncorrelated, as for a scalar field. I know of no earlier test of this for a vector field.
- **The mechanism is arithmetic.** The Hecke operators commute with curl, so arithmetic adds an infinite family of symmetries. Every level carries its own Hecke eigenvalues (the Hecke tests above check this for single modes), and levels with different eigenvalues do not interact. In the trace formula, the same fact appears as the multiplicities of the complex lengths.
- **It is not a superposition of hidden classes.** Merging k independent GOE classes would give a ⟨r̃⟩ between the GOE and Poisson values. But PGL(2, O₋₁₉) has no further symmetry: the discriminant is prime, so there are no genus characters, and the mirror flips μ → −μ. And no photon is a lift from ℚ (strong multiplicity one), so the spectrum is not a mixture of lifts and non-lifts either.
- **For the gap.** In a Poisson spectrum the lowest level scatters by about one Weyl unit. That fits the drift of the Weyl count at μ₁ (about 2, then 1.45, then 0.86) and the failure of both one-parameter gap laws. A sharp law for μ₁ was never on offer; only a distribution is.

## Two 217s

### ℚ(√−217): eight cusps
- **Shape.** The class group is C₂ × C₄. I computed h = 8 from reduced forms, and LMFDB agrees. So the universe has eight cusps.
- **Size.** vol PSL(2, O)\H³ = 941.63, and the PGL volume is 470.82. That is 61 times ℚ(√−67).
- **No photon solve.** `bianchi.py` expands at one cusp. Eight cusps at this volume put Hejhal's method far beyond a dense solver.
- **The gap, guessed rather than predicted.**
  - The two failed laws would give 0.65 (volume) and 0.64 (cusp).
  - Weyl count 1 is reached at μ = 0.50, and at d = 67 the first mode arrived at Weyl count 0.86.
  - So μ₁ ≲ 0.5 is a guess, not a registered prediction.
- **Massless light exists.** 217 is not among the 14 gapped fields.
  - LMFDB (`bmf_dims`) gives dimension 14 for the weight-2, level-one cusp forms for GL₂ over this field.
  - Its form and curve tables list no rational newform and no elliptic curve with good reduction everywhere. These queries were made through the API before LMFDB started serving a captcha.
  - So, as at d = 67, the massless photons come in Galois multiplets. Whether they are again all PGL-odd is open.
- **The cusps ring with eight L-functions.** The 8 × 8 scalar scattering matrix splits by the class-group characters ψ, and each channel rings with the zeros of L(s, ψ). This is the standard theory of Eisenstein series for Bianchi groups (Elstrodt–Grunewald–Mennicke), cited from memory. The channels:
  - ψ = 1: ζ_K = ζ · L(χ₋₈₆₈);
  - the three other genus characters: L(χ₋₄)L(χ₂₁₇), L(χ₋₇)L(χ₁₂₄) and L(χ₋₃₁)L(χ₂₈);
  - the four characters of order 4: two Hecke L-functions of K (ψ and ψ̄ share one), the L-functions of weight-1 dihedral forms of level 868.

  The GRH this repo treats as proven covers ζ and Dirichlet L-functions. It makes 4 of the 8 channels isochronous, with decay 3/2. The other 4 need GRH for class-group characters. So ℚ(√−217) is the first universe here whose scalar ring-down goes beyond the proven GRH. For class number one, ζ_K alone covers the scalar field.

### A 217-dimensional universe (`highdim/ii_n1.py`)
**It exists canonically.** 217 ≡ 1 mod 8, so the even unimodular Lorentzian lattice II₂₁₇,₁ = E₈²⁷ ⊕ U exists, and the universe is PO(II₂₁₇,₁)\H²¹⁷.

**Volume.** Prasad's formula, with every local factor trivial, gives

  vol = ζ(m)/2^(m−1) · ∏_{i<m} |B₂ᵢ|/(4i), with m = (n + 1)/2 = 109.
- This closed form is Emery's (J. reine angew. Math. 690 (2014), Corollary 2), who derives it from Prasad's formula.
- It reproduces exactly the known 9-dimensional value ζ(5)/22,295,347,200 (the Coxeter simplex [3^{6,2,1}]; Johnson, Kellerhals, Ratcliffe and Tschantz, 1999).
- For n = 17 it gives ζ(9)·691·3617/(2³⁹·3¹⁰·5⁴·7²·11·13·17).
- For n = 217 it gives 10^10347.9. The volume shrinks up to dimension 17 and then grows superexponentially.

**Cusps.** They correspond to the even unimodular lattices of rank 216. By the mass formula there are at least 10^10229.3 of them. The formula reproduces the exact rank-24 mass and the rank-32 mass of 4.03·10⁷.

**Light is massive, by geometry.**
- On H^n the coclosed 1-forms have continuous spectrum from ((n − 3)/2)², so the photon gap is 107; scalars start at 108. Maxwell is conformal only in 3 + 1.
- In three dimensions the gap was arithmetic. Here geometry sets it, and arithmetic fills the spectrum above it: Weyl's law gives of order 10^10497 photon modes below ω = 108 (order of magnitude only).
- Light below the gap can only be harmonic 1-forms, which is cohomology again. Millson (Ann. Math. 1976, from memory) shows that groups of this kind have congruence subgroups with b₁ > 0. So some finite cover carries massless light. Whether the universe itself does is open.

**Pure ζ at the cusps.** In the trivial channel, Langlands' constant term gives

  C(s) = Γ(s)/Γ(s + 108) · ζ(s)ζ(s − 107)/(ζ(s + 1)ζ(s + 108)).

The ingredients are Gindikin–Karpelevich over every ℚ_p (where II₂₁₇,₁ is split) and the real rank-one c-function at ∞.
- **Check.** The Eisenstein functional equation forces C(s)C(−s) to be constant. It is, to 41 digits, at four scattered complex points.
- **The zeros ring the cusp twice.** The discriminant is 1, so no Dirichlet L-function appears, only the Riemann zeta function, twice: resonances at s = ρ − 1 and at s = ρ − 108. Both are confirmed as simple poles at the first three zeros.
- **RH ⇔ isochrony.** RH holds if and only if the ring-down has exactly two decay rates, 108.5 and 215.5. These are in the units of the 3 + 1 stitch, where the scalar rate was 3/2 = 1 + 1/2.
- **A trivial zero cancels a pole.** The trivial zero ζ(−106) = 0 cancels ζ's pole at s = 1. So the only residual mode is the constant, and C(s) vanishes at s = 3, 5, …, 105.
- **The other channels (my reading, not computed).** The scattering matrix is as large as the number of cusps. Its other channels should ring with the L-functions of level-one automorphic forms on O(216).

### Is dimension 217 special? The ball tower inside these universes (`highdim/tower.py`)

**Why ask.** 217 is one of the thresholds of the ball tower in `lib/core/BallTower.lean`. Its header lists "Part 0's thresholds 19 and 217" as not formalised, and Part 0 itself is not in the repository. That file's sphere areas, A(k) = |S^(k−1)| = 2/Γ_ℝ(k), are exactly the archimedean factors of these universes.

**Three identities.** The first two are Prasad's volume formula and the mass formula rewritten. Each was checked to 58 digits against the Bernoulli-number form, for n = 9, 17, 25, 33, 41, 209, 217, 225.
1. **Zeta values over sphere areas.** vol = ζ((n+1)/2) · ζ(2)ζ(4)⋯ζ(n−1) / (|S¹| |S²| ⋯ |S^(n−1)|). For n = 9 every power of π cancels and this is ζ(5)/22,295,347,200.
2. **Volume per cusp.** vol = mass · z / |S^(n−1)|. Here mass = Σ 1/|O(Λ)| over the cusp lattices Λ, and z = ζ((n+1)/2)ζ(n−1)/ζ((n−1)/2), which is 1 up to O(2^(−n/2)).
3. **Share of space in the cusps.** Put a horoball {|v·e| < √(−v·v/2)} at every primitive isotropic vector e. They are pairwise disjoint, and tangent when e·e′ = −1. In a cusp's half-space the horoball is y > √2. Their share of the volume is |S^(n−1)| / ((n−1) · 2^((n−1)/2) · z), which is about √2 times the volume of the n-ball of radius 1/√2. This derivation is mine.

| n | log₁₀ vol | \|S^(n−1)\| | vol / mass | share of space in the cusps |
|---|---|---|---|---|
| 9 | −10.33 | 29.7 | 0.032 | 24% |
| 17 | −17.98 | 2.40 | 0.42 | 5.9·10⁻⁴ |
| 25 | −12.48 | 0.024 | 42 | 2.4·10⁻⁷ |
| 33 | 11.82 | 6.1·10⁻⁵ | 1.6·10⁴ | 2.9·10⁻¹¹ |
| 209 | 9418.4 | 1.8·10⁻¹¹³ | 5.6·10¹¹² | 4.2·10⁻¹⁴⁷ |
| 217 | 10347.9 | 1.4·10⁻¹¹⁹ | 7.3·10¹¹⁸ | 2.0·10⁻¹⁵⁴ |
| 225 | 11326.5 | 9.1·10⁻¹²⁶ | 1.1·10¹²⁵ | 7.8·10⁻¹⁶² |

**What the tower's thresholds mean here.**
- **19.** The unit sphere's area is above 1 up to S¹⁷ (1.479) and below 1 from S¹⁸ (0.886). So the product of sphere areas is largest at n = 18, and the universe is smallest at n = 17. The volume passes the mass of the cusps between the 17- and the 25-dimensional universe.
- **217.** Nothing changes character there. The rows for 209, 217 and 225 lie on one smooth curve. The 217-dimensional universe is almost all bulk: 10¹¹⁹ units of volume per unit of cusp mass.
- **One way to land on 217 exactly.** The sphere of radius 2√π has area below 1 first at n = 217. Whether that is Part 0's definition, I do not know.
- **A coincidence that carries little weight.** The unit ball has volume 6.3·10⁻¹²² at n = 217 and 1.1·10⁻¹²² at n = 218. These bracket the cosmological constant in Planck units, 2.9·10⁻¹²² (from memory). But the volume falls by a factor 5.9 per dimension here, so every small number lies within a factor 2.4 of some ball volume. It would mean something only if 217 were fixed independently.

**Verdict.** The arithmetic does not single out 217. Every n ≡ 1 mod 8 gives the same structure, and the members with a claim to be special are 9 (E₈, the lowest dimension), 17 (the smallest volume) and 25 (the Leech lattice among the cusps). What is particular to 217 is bookkeeping: II₂₁₇,₁ = E₈²⁷ ⊕ U, and the cusp lattices have rank 216 = 27 · 8 = 9 · 24, so both E₈²⁷ and nine copies of the Leech lattice are cusps.

## Which universe is this? (`identify/fingerprint.py`)

**The question.** Suppose we lived in one of these universes. What would we have to measure to know which one? Nothing below picks out a universe. It shows how much a measurement would settle.

**The ring-down lists the primes.** The falling front of the first section has coefficients a(n) with Σ a(n)n^{−w} = ζ_K(w−1)/ζ_K(w). Each ideal of norm n switches on a term at boost time τ = log n. At a prime p this gives a(p) = (1 + χ_D(p))(p − 1): two ideals if p splits in K, one if it ramifies, none if it is inert. So the signal reads off the Kronecker symbol χ_D(p) prime by prime, and χ_D determines K.

**How many primes it takes.** The script takes every negative fundamental discriminant with |D| < X and finds the first prime P at which all the lists (χ_D(p))_{p ≤ P} differ.

| \|D\| below | universes | told apart by the primes up to | boost time log P | GRH guarantee 3 log²(X²) |
|---|---|---|---|---|
| 10³ | 305 | 29 | 3.37 | 573 |
| 10⁴ | 3,043 | 47 | 3.85 | 1,018 |
| 10⁵ | 30,392 | 73 | 4.29 | 1,591 |
| 10⁶ | 303,968 | 107 | 4.67 | 2,290 |

- **The hardest pair** below 10⁶ is D = −218936 and −832484. They agree at every prime below 107. The hardest pair of each row was re-checked with an independent Jacobi-symbol routine.
- **What GRH adds.** For D ≠ D′ the product χ_Dχ_D′ is a non-trivial real character. Under GRH for its L-function it differs from 1 at an unramified prime below 3 log²|DD′| (Bach, Math. Comp. 55 (1990), from memory). This repo treats GRH for Dirichlet L-functions as proven, so the last column is a guarantee. An arithmetic universe is identified within boost time log 3 + 2 log log|DD′|, which is doubly logarithmic in its volume. Without GRH the known bounds are a power of |DD′| (Burgess).

**Coarser observables give finite lists.**
- **Number of cusps.** It is the class number. `fingerprint.py cusps 8` counts reduced forms for |D| < 20000:

  | cusps | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
  |---|---|---|---|---|---|---|---|---|
  | universes | 9 | 18 | 16 | 54 | 25 | 51 | 31 | 131 |
  | largest \|D\| | 163 | 427 | 907 | 1555 | 2683 | 3763 | 5923 | 6307 |

  These agree with Watkins's lists (Math. Comp. 73 (2004), from memory), which are proved complete. ℚ(√−217) is one of 131 universes with eight cusps.
- **Number of massless photons, one-cusp universes.** In the PSL universes the zero-mode counts are 0 for d = 1, 2, 3, 7, 11, 19, then 1, 2 and 6 for d = 43, 67 and 163. All three are computed above; 6 is also LMFDB's SL₂ level-one dimension. All three equal the dimension of the lift subspace (Finis–Grunewald–Tirao, Theorem 4.17), so none of these photons is genuine. Here that dimension coincides with Rohlfs's lower bound φ(d)/24 − 1/4 − h/2 (Math. Z. 188 (1985), Theorem 4.2), which is a bound and not a count of lifts. Rahm and Şengün's computations (LMS J. Comput. Math. 16 (2013), Table 5) list no genuine class over these three fields. "One cusp and exactly one massless photon" therefore describes a single universe, ℚ(√−43). All nine PGL universes are gapped; for weight 2 that is a theorem, since Cremona and Pacetti (arXiv:1711.02170, Theorem 1.1) prove that there is no cuspidal Bianchi form of weight 2 and level one, in the GL₂ setting, over any of the nine fields (a literature sweep's reading).
- **PGL-invariant massless light comes in mirror pairs.** LMFDB's level-one GL₂ dimensions are 0 for 317 fields and even for the other 183. These are the 500 fields fetched before the captcha, with |D| ≤ 2468; they are not a complete range. My explanation, not checked against the literature: a form equal to its own mirror image would be a base change from ℚ, and the level and character conditions force it to be a twist of a weight-2 form of level one, which does not exist. For odd class number this means the PGL universe never has exactly one massless photon. ℚ(√−223), with dimension 2, is the first genuine pair in the literature (Rahm–Şengün, from memory).

**What the 7 December 2026 claims would add.** Alpöge's archive of that date gives statements only. Nothing in it is proved.
- **ERH and Artin.** Class-group L-functions divide the Dedekind zeta function of the Hilbert class field. So ERH would make every scalar channel of every Bianchi universe ring at 3/2, including the four open channels of ℚ(√−217). Decay rates would then never distinguish universes. Frequencies and the prime list would.
- **Effective Shafarevich and height bounds.** The massless photon at d = 259 corresponds to elliptic curves with good reduction everywhere. Faltings proves that each field has finitely many abelian varieties of a given dimension with good reduction everywhere, with no bound, and the claimed bounds would turn that part of a photon census into a finite search, in principle only, because the constants are Ackermann-sized. The photons at d = 43, 67 and 163 are not of this kind: they are twisted base changes, which no abelian variety over K carries (section "What is a particle here?"). An earlier version of this bullet listed a surface at 43 and a fourfold at 67 here; the abelian varieties of those sections live over ℚ and have bad reduction at d.
- **Zilber–Pink.** The cusp cross-section of the universe of K is the CM elliptic curve ℂ/O_K, so the catalogue of universes is the set of CM points on the j-line. Theorems of Zilber–Pink type say that an algebraic condition which is not itself arithmetic is met by finitely many special points. The nine one-cusp universes (Heegner, Stark) are the prototype.
- **abc over number fields.** It implies that χ_D has no Siegel zero (Granville–Stark, Invent. Math. 139 (2000), from memory), hence a lower bound of order √|D|/log|D| on the number of cusps. GRH gives this already.

**The one Bianchi universe that has been held against the sky.**
- **The Picard universe.** Aurich, Lustig, Steiner and Then took space to be the Picard orbifold PSL(2, ℤ[i])\H³, "stretched out into an infinitely long horn but with finite volume", and computed the microwave background from its Maass forms (Class. Quantum Grav. 21 (2004) 4901; Phys. Rev. Lett. 94 (2005) 021301). Then's Maass forms, whose table the billiard section uses as a check, were the input (Aurich–Steiner–Then, gr-qc/0404020).
- **What they found.** With Ω_tot = 0.95, chosen and not fitted, the model has the small quadrupole of the first-year WMAP data. On their large-angle statistic S(60°), WMAP gives 1699 and the concordance model 40194 on average; 0.13% of concordance skies fall below WMAP, against 13.3% of Picard skies.
- **What happened since.** Planck measures Ω_K = 0.0007 ± 0.0019 (Planck 2018 VI, with BAO). The 2004 model has Ω_K = 0.05, about 26σ away (the literature pass's arithmetic). Planck's 2013 topology search (Planck 2013 XXVI) tested flat spaces, three spherical ones and two compact hyperbolic manifolds, m004(−5,1) and v3543(2,3), not the Picard space. The first of these is Meyerhoff's manifold, which is arithmetic, and the Weeks manifold was compared with COBE and WMAP (Inoue; Cornish–Spergel), so other arithmetic manifolds have been tested. The pass found no test of the Picard topology against Planck data.
- **Where that leaves it** (my arithmetic). At the 2σ edge of Planck's bound the sky we see is a ball of radius at most 0.21 curvature radii, of volume about 0.04. The Picard cell has volume 0.305. The cell's volume is about 8 times the ball's. That does not put the topology out of sight, as an earlier version of this line said. The Picard space is an orbifold, and its rotations bring an image of the observer nearer than the ball's diameter, 0.42, from about 92% of the cell's volume (a reviewer's Monte Carlo over 3,491 group elements, so a lower bound; the half-turns about the vertical axes alone do it from 82%, which a hand estimate confirms, and the median distance to the nearest image is 0.23). The horn's narrowness does it only above height 2.5 or so, in 13% of the volume. The model is not excluded as a topology, but nothing now points to it.

**What none of it does.** No theorem here says which universe is ours. That needs a measured number, and observation does not show space to be curved at all. Within the toy, the photon count is the sharpest selector found so far.

### The integers themselves, and the field beneath them

**The integers' own universe is 2 + 1 dimensional.** It is SL(2, ℤ)\H², the first row of the ring-down table: pure ζ, with its Lean counterpart `rh_iff_uniform_decay`.

**In 3 + 1 the integers alone are not enough.**
- An arithmetic lattice of SO(3, 1) defined over ℚ comes from a rational quadratic form f of signature (3, 1). Its determinant is negative, and the group is a form of SL₂ over K = ℚ(√det f), which is an imaginary quadratic field.
- In general, for even rank n + 1 the discriminant is (−1)^((n+1)/2) · det f. It is negative, so the field is forced, exactly when n ≡ 3 mod 4: in 3, 7, 11, … spatial dimensions.
- For n ≡ 1 mod 4 the discriminant can be a square (II₂₁₇,₁ above, pure ζ). For even n there is no discriminant field.
- So 3 is the smallest spatial dimension in which an arithmetic universe must adjoin an imaginary square root to the integers. Every 3 + 1 universe rings with ζ and with one companion, L(s, χ_D). They are the 1 and the χ_D(p) in a(p) = (1 + χ_D(p))(p − 1). The zeros of ζ are common to all these universes, and the companion says which one it is.

**Primes as knots.** This is an analogy, the dictionary of arithmetic topology (Mazur; Morishita, *Knots and Primes*; from memory). Spec ℤ has étale cohomological dimension 3 with a duality of Poincaré type (Artin–Verdier), it has no unramified cover (Minkowski), and each prime sits in it like a circle. In this dictionary:
- A number field is a 3-manifold that covers the 3-sphere of the integers, branched along the knots of its ramified primes. ℚ(√D) is the double cover branched along the primes dividing D.
- χ_D(p) is the parity of the linking number of the knot p with that branch locus. The fingerprint table above is then a table of linking numbers.
- The class group is the first homology. So the number of cusps of the Bianchi universe is the order of H₁, and the nine one-cusp universes are the homology spheres. Each is branched along a single prime: 2 (twice), 3, 7, 11, 19, 43, 67, 163.

**The field with one element.** It is a hypothetical base beneath ℤ, over which the integers would be a curve. Alpöge's post of 7 December 2026 lists "a plausible candidate notion of absolute shtuki" as the definition behind the new claims (quoted from news reports of the post). The statements archive contains no such definition: no shtuka and no absolute base appear in its 41 files. Why it would matter here:
- **Shtukas are the function-field universes.** Over a function field, the spaces that play the role of these universes are moduli of shtukas (Drinfeld), and the Riemann hypothesis and the Langlands correspondence are proved through their cohomology.
- **A Bianchi universe is not an algebraic variety.** H³ has odd dimension, so it is not a Hermitian symmetric space. That is why a photon zero mode has no known construction of its abelian variety. An absolute shtuka is, speculatively, what would give Γ\H³ such a structure (a hope Scholze has described; from memory).
- **A flow with primes as orbits.** In Deninger's and Connes's pictures the universe of the integers is a space with a flow, whose closed orbits are the primes, of length log p, and whose resonances are the zeros. The Lax–Phillips universe has the resonances. It has the primes as switch-on times log n, not as closed orbits.

**What this does for identification.** Nothing yet. It restates the question: a 3 + 1 universe is the space of the integers branched along some primes, and "which universe" is "which primes".

## Special relativity over the integers (`identify/lorentz.py`, `identify/observers.py`)

**The Picard universe is the space of velocities of integer special relativity.**
- **The dictionary.** Minkowski space with x² + y² + z² − t² contains the lattice ℤ⁴, and velocity space, the hyperboloid t² − x² − y² − z² = 1, is H³. A binary Hermitian form S = [[a, b], [b̄, c]] over ℤ[i] with the form −2 det S is a vector of ℤ⁴ with t + x + y + z even, by (a + c + b₁ + b₂; a + b₁ + b₂, −c − b₁ − b₂, b₁ − b₂). PGL(2, ℤ[i]) with complex conjugation, acting by S ↦ gSg*, is exactly the integer Lorentz group O⁺(3, 1; ℤ), the Coxeter group [3, 4, 4] with chamber x ≥ y ≥ z ≥ 0, t ≥ x + y + z. The Picard group has index 4 in it: the Picard universe has volume G/3 and the quotient of velocity space by the integer Lorentz group G/12, with G Catalan's constant. The script checks the isometry, writes the generators as integer Lorentz matrices and finds a preimage of each of the four reflections.
- **Known.** Fricke and Klein (1897) generate the extended Picard group by the reflections of a tetrahedron with diagram [3, 4, 4]. Schild (1948–49) identified the proper integral Lorentz group with integral spin transformations, Coxeter and Whitrow (1950) gave the reflections, Vinberg (1972) the roots, and Johnson and Weiss (1999) state the identification. A reviewer traced these; I have not read them.
- **Observers are points, light rays are cusps.** The observer at rest in the lattice is the form [[2, −1 − i], [−1 + i, 2]], the point z = −(1 + i)/2 at height 1/√2, a translate of the corner (1 + i)/2 of Picard's domain. Its stabiliser has order 48 in the integer Lorentz group: the signed permutations of x, y, z. A lattice light ray is a primitive solution of x² + y² + z² = t², a primitive Pythagorean quadruple, and the rays are the cusps P¹(ℚ(i)). Their number with hypotenuse t is 6t ∏_{p | t} (1 − χ(p)/p) for odd t, with χ the character mod 4, and 0 for even t (checked for t ≤ 120; the formula is Hurwitz's, proved by Duke in 2003).

**What an observer sees is the Eisenstein series.**
- **The formula.** An observer with 4-velocity p sees the ray l with energy E = −p · l. The Dirichlet series of these energies is D_p(s) = Σ E^(−s) = 2^(s/2) Z_P(s)/(4 ζ_K(s)), where Z_P is the Epstein zeta function of a unimodular quaternary form attached to the point P of H³, and ζ_K = ζ · L(·, χ). This is the Eisenstein series of the Picard universe written as a sum over light rays: Elstrodt, Grunewald and Mennicke (1987, eq. 9.3, after s → s − 1); Kelmer and Yu (2023) call such sums light-cone Eisenstein series (a reviewer's references). The poles are s = 2, with residue 3/G for every observer, and the zeros ρ of ζ_K, with residue 2^(ρ/2) Z_P(ρ)/(4 ζ_K′(ρ)).
- **The observer at rest hears only L(s, χ).** At rest Z_P is the Epstein zeta function of D₄, 2^(−s/2) · 24 (1 − 2^(1 − s)) ζ(s) ζ(s − 1), so the zeros of ζ cancel.
- **The sharp count is rough.** The number N(T) of rays with energy at most T is 3T²/(2G) to leading order: 1,638,222 against 1,637,616 at T = 1000. The error is not O(T). At each odd t the count jumps by 6t ∏ (1 − χ(p)/p), which along products of primes ≡ 3 mod 4 is of size t √(log log t); the error is O(T log T), and the zeros of L(s, χ) sit in a much smaller part of it (Kaczorowski and Wiertelak, 2012, for the same sum). An earlier draft said O(T), which was wrong.
- **The smoothed count rings at the zeros of L(s, χ).** Σ (1 − E/T)^K = 3T²/(G(K + 1)(K + 2)) + 1 + Σ_ρ A_ρ T^ρ + O(T^(−1)), with nothing fitted. From the count up to T = 2·10⁷, a matrix pencil returns the first ten zeros of L(½ + it, χ), 6.0209 to 29.6564, each within 6·10⁻⁴, and nothing at the zeros of ζ (14.1347, 21.0220, 25.0109). The explicit formula over the 38 zeros below 60 matches the signal to 3·10⁻⁶, against a signal of size 2·10⁻². Leaving out the zeros of ζ changes nothing; leaving out those of L(s, χ) leaves the whole signal.
- **A moving observer hears ζ as well.** At the point z = 0.31 + 0.17i, height 0.9, with T = 4000 (26,202,157 rays, against 26,201,858 from the main term), the explicit formula matches the smoothed count to 2·10⁻⁵ against a signal of 6·10⁻³, and to 8·10⁻⁴ without the zeros of ζ. A reviewer, with zeros up to 150, finds the zeros of ζ improve the fit 600 to 1100 times, and their amplitudes, predicted from Z_P(ρ), match to the noise level, about 4·10⁻⁹. The script, with zeros below 60 only, fits each of the first three zeros of ζ separately and matches the predicted amplitudes to within its own noise, about 2·10⁻⁶. The matrix pencil is unreliable at this observer and is not used as evidence.
- **Status.** The formula is classical; the reading of its terms as what an inertial observer counts in a lattice of integer events is mine. A reviewer found no earlier extraction of zeros from counts of lattice light rays; the search was not exhaustive.

**Rational observers hear the Riemann zeros through modular forms** (`observers.py`).
- **The form.** A rational velocity is p = n/√N for a primitive integer vector n with N = −n · n > 0. Its energies are Q_n(v)/√N, v ∈ ℤ[i]², with Q_n an integral quaternary form of determinant N²/4. The theta series of Q_n is a modular form of weight 2, of level 2N, or N when all four coordinates of n are odd.
- **What carries the zeros.** The Eisenstein part with trivial character is a combination of ζ(s)ζ(s − 1) and vanishes at the zeros of ζ. The rest, cusp forms and an Eisenstein series with the character χ, is what the observer hears. If the rest is one newform f, the residue of D_p at a zero ρ of ζ is N^(ρ/2) P(ρ) L(f, ρ)/(4 ζ′(ρ) L(ρ, χ)), with P a Dirichlet polynomial. L(f, ρ) is a value on Re s = ½, the edge of the critical strip of L(f, s), where it does not vanish.
- **Deaf observers.** Of the 340 primitive observers in the chamber with N ≤ 80, nine hear no Riemann zero: N = 1, 2, 3, 4, 5, 6 (two), 9 and 14. Each is proved deaf exactly: its theta series is a combination of the E₂(τ) − d E₂(dτ), checked up to the Sturm bound. For eight of them dimension forces this, since at the level of the form there is no cusp form of weight 2 and no other Eisenstein series. The one at N = 9 (level 18) is not forced: two Eisenstein series with the character mod 3 live there, and its theta series happens to have no component along them. In all 340, an observer is deaf exactly when X₀ of its level has genus 0 and 16 does not divide the level; that is an observed pattern, not a theorem. One of them is the characteristic vector K = (3; 1, 1, 1) of the section "Anchoring the Standard Model", whose form has the theta series of A₂ ⊕ A₂ with norms doubled.
- **The rest hear them through elliptic curves and abelian varieties.** For 43 observers the rest is a single newform. The first appearance of each rational newform alone: 14a (N = 7), 20a (10), 11a (11), 24a (12), 26b (13), 30a (15), 34a (17), 36a (18), 42a (21), 50b (25), 58b (29), 15a (30), 66c (33), 19a (38), 90b (45), 27a (54) and 114a (57). About half of the observers involve a newform whose coefficients are not rational, an abelian variety rather than an elliptic curve, and 52 involve the Dirichlet term L(ρ − 1, χ); four hear the zeros only through it.
- **Checked.** For six observers the residue formula, with L(E, ρ) computed from the curve, agrees with the Epstein sum at the first three zeros of ζ to 10⁻²⁶ (at worst 9·10⁻²⁷, working at 40 digits). Each curve is identified by an exact identity between the theta series and the curve's newform, checked up to the Sturm bound. Earlier runs quoted 6·10⁻¹⁰ and 2·10⁻⁷, then 10⁻¹⁶; that was precision lost in the script, not in the formula.
- **Known.** The decomposition of these theta series into Eisenstein series and cusp forms is classical (Elstrodt, Grunewald and Mennicke; Siegel–Weil; Eichler's basis problem), and the residue formula is a corollary. A reviewer found no statement of it or of the deaf list.

## Gravity's own billiards (`gap/billiard.py`)

**Why these universes are not only a toy.** Near a spacelike singularity, Einstein gravity is expected to reduce to a billiard in hyperbolic space, whose walls generate an arithmetic reflection group (Belinskii–Khalatnikov–Lifshitz; Damour–Henneaux–Nicolai, "Cosmological billiards"). For pure gravity in 3 + 1 dimensions the table is PGL(2, ℤ)\H², the universe of the integers folded by its mirror. For pure gravity in 4 + 1 dimensions the group is the Weyl group of A₂⁺⁺, whose rotation subgroup is PSL(2, ℤ[ω]) (Feingold–Kleinschmidt–Nicolai): the Eisenstein universe of this file. In the quantum version the Wheeler–DeWitt wavefunction is a Maass form that vanishes on the walls. These statements were from memory at the time of writing; the outcome of the literature check is recorded below.

**Pre-registered identification, committed before I read any published eigenvalue for the 4 + 1 billiard.**
- **The chamber.** The A₂⁺⁺ chamber is {z in the equilateral triangle with vertices 0, e^{±iπ/6}/√3; |z|² + y² ≥ 1}. Its four walls are the lines arg z = ±π/6 and Re z = ½, and the unit sphere.
- **The symmetry class.** A PSL(2, ℤ[ω])-invariant form has a parity ρ under the extra rotation z → e^{iπ/3}z and a parity s under the mirror z → z̄. The four wall reflections all act by ρ·s. So the billiard's states (odd under every wall) are the forms with ρ·s = −1.
- **The states.** `classes` gives (ρ, s) = (−, +) for our Eisenstein scalar forms at r = 7.07200 and 11.00811, and (+, +) at 12.50010. So the ground state of the quantum billiard of pure 4 + 1 gravity should be **r = 7.07200**, that is −Δ = 1 + r² = 51.013, and the first excited state 11.00811.
- **What would count against it.** A published lowest state for this billiard that differs from 7.072 beyond rounding. Then either the symmetry analysis or the solver is wrong.

### Outcome: the pre-registered identification was wrong

- **What I got wrong.** The registered wall analysis stands: every wall acts by ρ·s, and ρ·s is t, the parity under z → −z̄ (z → −z is the cube of the extra rotation, so its parity is ρ). The error was the label. On the Fourier coefficients c(ᾱ) = ±c(α) measures t, not s, and the sign that `classes` printed as s is t. So the form at 7.07200 has s = −, and ρ·s = t = +, not −. (Two reviewers; an earlier version of this bullet put the error in the wall analysis.)
- **A Hecke eigenform is never a billiard state.** The index α = 1 is fixed by α → ᾱ, so a form with t = − has c(1) = −c(1) = 0, while a Hecke eigenform has c(1) ≠ 0. The form at r = 7.07200 has (ρ, t) = (−, +).
- **Direct test** (`billiard.py walls`, which evaluates a computed form on the walls). Relative to its size at generic points, the r = 7.07200 form is 2·10⁻⁷ on Im z = 0, but 2.0 on Re z = ½ and 0.8 on arg z = π/6. It does not vanish on the chamber's walls. The tool does not sample the unit sphere, which is a wall of all three chambers, and at a mirror pair it does not split the pair; a reviewer's test that does both finds the three ground states below at most 4·10⁻⁷ on every wall of their chambers.
- **The paper.** De Clerck, Hartnoll and Yang (arXiv:2507.08788, eqs. 56–60) impose ψ(z, y) = −ψ(−z̄, y), which is t = −. They state that an odd form cannot be a Hecke eigenform: it is the difference of a Hecke eigenform and its mirror image. They list no low eigenvalue. The failure condition I registered was met all the same, by Grunewald and Huntebrinker's 1996 table (below), which the second literature pass found: its lowest eigenvalue of this type is 261.5, that is r = 16.14, not 7.07.

### The states of four billiards

`gap/billiard_levels.txt` lists the scalar forms with their parities (ρ, t): on ℤ[i] up to r = 18.5 (19 levels, 24 forms) and on ℤ[ω] up to r = 26.2 (32 levels, 38 forms). `billiard.py scan` covered 12.4 to 18.5 and 12.9 to 26.2; the lower levels are those of the earlier sections, and 12.87937 was added from Then's table (below). The energies are −Δ = 1 + ε² in three dimensions and ¼ + ε² in two.

| Theory near a singularity | Reflection group | Which of our forms | Ground state ε₁ | Higher states found |
|---|---|---|---|---|
| gravity, 3 + 1 | PGL(2, ℤ) on H² | odd Maass forms of SL(2, ℤ) | **9.53369526** (`gap/billiard2d.py`; the value Hartnoll and Yang use) | 12.17300832, 14.35850952, 16.13807317, 16.64425920, 18.18091783 |
| gravity, 4 + 1 | A₂⁺⁺, rotations PSL(2, ℤ[ω]) | t = − | **16.13724** | 19.35097, 21.93318, 22.65486, 23.27489, 24.50334 |
| Einstein–Maxwell, 4 + 1 (bosonic minimal supergravity) | G₂⁺⁺ = [3, 3, 6] | (ρ, t) = (+, −) on ℤ[ω] | **22.65486** | none up to 26.2 |
| Einstein–Maxwell–axion–dilaton, 3 + 1 | C₂⁺⁺ = [3, 4, 4] | (ρ, t) = (+, −) on ℤ[i] | **17.45132** | 20.70799, 22.96230, 23.88978, 25.72392 |

- **In the three billiards on H³ every state is half of a mirror pair.** Each of their levels in the table is doubly degenerate in the PSL universe: a Hecke eigenform f and its mirror image. The billiard state is f minus its mirror image. The lifts from ℚ are their own mirror images, so no lift is a billiard state. The 3 + 1 row is different: an odd Maass form of SL(2, ℤ) is itself a Hecke eigenform, and its level is simple.
- **So the ground state of 4 + 1 gravity's wavefunction is the first Eisenstein form that does not come from ℚ.** Below it lie six forms, all lifts: 7.07200, 11.00811, 12.50010, 13.29316, 14.86360 and 15.00971. A reviewer computed their sources over ℚ. The first, second, fourth and fifth are twice 3.536002, 5.504057, 6.646581 and 7.431799, Maass forms of level 9 (the cubic character on PSL(2, ℤ)). The third and sixth are twice 6.250050 and 7.504853, Maass forms of weight one on Γ₀(3) with character χ₋₃. All 26 unpaired Eisenstein levels up to 26.2 arise in one of these two ways or from level one. That a Galois-invariant form is a lift is cyclic base change (Langlands).
- **Two numbers that are not the same.** The fourth state of the 3 + 1 billiard, 16.13807, and the ground state of the 4 + 1 billiard, 16.13724, differ by 0.0008. Both are resolved to eight and five decimals, and I know of no relation between them.
- **Second setups.** The three computed ground states, 24.50334 and 25.72392 were refined again with a larger cutoff. Every digit agrees, and both singular values of each pair are of order 10⁻⁹ (5·10⁻¹⁰ to 5·10⁻⁹ in a reviewer's reruns).

**Checks against published tables.** A second literature pass found the tables after the scans were done.
- **Picard: Then's Table 1** (arXiv:math-ph/0305048; the same table is in Aurich–Steiner–Then, gr-qc/0404020). His four classes D, G, C, H are (ρ, t) = (+, +), (+, −), (−, +), (−, −). Every one of our 19 levels up to 18.5 is in the table, equal to five decimals, in the right class. His class G, the forms odd on every wall (Grunewald–Huntebrinker's description), starts 17.45131992, 20.70798880, 22.96230105, 23.88978413, 25.72392169. So 17.45132 is the published lowest all-Dirichlet state, and the other four refine here to the same digits.
- **One level the scan missed.** The table has 12.87936900, which the scan did not list. It lies 0.0095 from 12.86991, closer than the scan's step, and showed only as a dip of the second singular value. Refined on its own it is 12.87937, class (−, +). Of the scan's six other dips of the second singular value, four are the second members of the listed mirror pairs and two lie between two close levels.
- **Eisenstein: Grunewald and Huntebrinker's Table 3** (Experiment. Math. 5 (1996); finite elements, three to five digits). It lists 36 eigenvalues of −Δ up to 675 for PSL(2, ℤ[ω]). Our list has 36 forms up to 675, and they pair off with the table one for one, each 0.002% to 0.6% below the finite-element value. Their only entry of the all-odd type below 675 is 515; ours is 514.24, the Einstein–Maxwell ground state. Their type J, odd on three walls, first appears at 261.5; ours is 261.41, the 4 + 1 gravity ground state.
- **Steil's theorem** (as quoted by Then): every eigenvalue of class G occurs in class D, and every one of class H in class C. That is the mirror-pair statement above.

**Checks against the billiard paper's numbers.**
- **Two eigenvalues from the paper.** It quotes a "Gaussian waveform at ε ≈ 25.7239" and an "Eisenstein waveform at ε ≈ 24.5033", each with an odd partner. Our solver finds mirror pairs at 25.72392 on ℤ[i], with ρ = +, and at 24.50334 on ℤ[ω], with ρ = −. I read these two numbers before running the solver there, so this is a check and not a prediction.
- **The 3 + 1 states, lifted.** The first two odd Maass forms of SL(2, ℤ) have ε = 9.53369526 and 12.17300832 (Then, arXiv:0712.4322, Table 1; LMFDB Maass forms 1.1 and 1.2; computed here by `gap/billiard2d.py`). Their base changes to ℚ(√−3) should sit at twice those values. The Eisenstein scan has forms with (ρ, t) = (+, +) at 19.06739 and 24.34602. Then's Picard table has the same two numbers.
- **The Bessel routine.** The scans above r = 13 needed a new one, because the old trapezoid rule cancels to e^(−πr/2). The new one integrates the Bessel equation inwards and agrees with mpmath to 2·10⁻¹¹ up to r = 28. The old one is off by 10⁻⁷ at r = 13 and 2·10⁻³ at r = 20. With the new routine the smallest singular value at a level drops from 10⁻⁶ to 10⁻⁹.

**What the literature does and does not say.** A literature pass read these sources; quotation marks are theirs.
- **The groups.** Feingold–Kleinschmidt–Nicolai (J. Algebra 322 (2009)): "W⁺(A₂⁺⁺) ≅ PSL₂(E)", and the even Weyl groups of C₂⁺⁺ and G₂⁺⁺ are PSL₂ of the Gaussian and Eisenstein integers extended by 2. For 3 + 1 gravity "the Weyl group of AE₃ is PGL₂(ℤ)" (Damour–Henneaux–Julia–Nicolai, Phys. Lett. B 509 (2001)). Pure gravity gives a finite-volume billiard only up to 9 + 1 dimensions.
- **The quantum states.** Kleinschmidt–Koehn–Nicolai (Phys. Rev. D 80 (2009)) and Perry (arXiv:2106.03715): the wavefunction is an odd Maass form, and it tends to zero at the singularity.
- **Primes.** Hartnoll–Yang (JHEP 07 (2025) 281) and De Clerck–Hartnoll–Yang (JHEP 11 (2025) 160): in a basis of dilatations the wavefunction is an L-function on its critical line, and that L-function is the partition function of a gas of oscillators labelled by the primes of ℤ, ℤ[i] or ℤ[ω].
- **Eleven dimensions.** The billiard of 11-dimensional supergravity is the Weyl chamber of E₁₀ in H⁹ (Damour–Henneaux, Phys. Rev. Lett. 86 (2001)). The Weyl group of E₁₀ is the reflection group of II₉,₁, so this is the 9-dimensional pure-ζ universe of the section "A 217-dimensional universe", of volume ζ(5)/22,295,347,200. PO(II₉,₁) is that Coxeter group itself, with index 1 (Conway, J. Algebra 80 (1983); Emery, J. reine angew. Math. 690 (2014), Sec. 3, and Corollary 2 for the volume). A reviewer checked this in Emery's paper and Borcherds's thesis; Vinberg's and Conway's papers were not read.
- **A correction to my own summary.** The two rotating universes of this file are the tables of three theories, none of them the one we live in. General relativity in 3 + 1 dimensions gives PGL(2, ℤ)\H², the universe of the integers folded by its mirror.

**The walls, checked** (`billiard.py cartan`). From the wall forms of Damour–Henneaux–Nicolai, in exact arithmetic: the Cartan matrix of gravity in 3 + 1 is that of A₁⁺⁺, of gravity in 4 + 1 a triangle with a tail (A₂⁺⁺), of Einstein–Maxwell in 4 + 1 a chain with a triple bond (G₂⁺⁺), and of 11-dimensional supergravity the E₁₀ diagram. The wall forms themselves are taken from that paper.

**Bounds for eleven dimensions** (`billiard.py threshold`).
- **The first Fourier mode is the Weyl vector.** A billiard state is antisymmetric under the finite Weyl group of its cusp, so its Fourier modes are regular vectors, and the shortest regular vector is the Weyl vector ρ. With the inversion wall the unit sphere this gives |k|² = 2|ρ|²: 1, 5, 4 and 28/3 (in the order 3 + 1 gravity, Einstein–Maxwell–axion–dilaton, 4 + 1 gravity, Einstein–Maxwell), which is where the symmetry of each class puts its first non-zero coefficient.
- **A floor.** The mode with wave vector k oscillates only below height ε/(2π|k|), and the chamber's lowest point is at height y₀. So a state needs ε ≥ x₀ = 2π|k|y₀. This is a bound (a reviewer's proof): a billiard state vanishes on the walls, so it extends by zero to the product of the cusp's alcove with a half-line; on each horizontal slice the alcove's Dirichlet inequality gives 4π²|k|², the support lies above y₀, and Hardy's inequality takes care of the derivative in y. The floors are 5.44, 9.94, 10.26 and 15.67 in the same order.
- **A ceiling.** Above height 1 the chamber is a product and the problem separates, so the ground state lies below the first zero in ε of K_{iε}(2π|k|): 9.77, 18.57, 16.93 and 24.21 (the same reviewer; recomputed here). The ground states, 9.53, 17.45, 16.14 and 22.65, are 2% to 6% below their ceilings and 1.45 to 1.76 times their floors.
- **E₁₀.** The cusp lattice is E₈, whose Weyl vector has norm 620, and y₀ = 1/√2. So the billiard of 11-dimensional supergravity has no state below ε = 2π√620 = 156.45, and its ground state lies below the first zero of K_{iε}(2π√1240), which is 232.50. Both are bounds. A reviewer's Rayleigh–Ritz computation with trial functions Φ(x)·F(|x|, y), Φ the alcove's ground state, gives ε₁ ≤ 192.5, and the same code comes within 0.02% of the four known ground states. So the ground state is probably near 192; that number is a Monte Carlo and finite-element evaluation, not a proof. An earlier version of this bullet called the floor heuristic and guessed 230 to 280 from the ratios; both statements were wrong. I know of no published computation.

**What changes for this file.**
- **The ring-down and the billiard are different sectors.** The Eisenstein series is even under every wall, so the billiard's spectrum is discrete and the zeros of ζ_K do not ring in it. The ring-down of the first sections lives in the even sector.
- **A scalar field spoils it.** With a minimally coupled massless scalar the oscillations are expected to stop after finitely many bounces, and the approach to the singularity is then no longer a billiard of finite volume.
  - That is Belinskii and Khalatnikov's argument (Sov. Phys. JETP 36 (1973) 591), and it is heuristic.
  - Andersson and Rendall (Commun. Math. Phys. 218 (2001) 479) prove that a family of analytic solutions with as many free functions as the general solution has no oscillations. They do not prove that the bounces stop in every solution.
  - A Maxwell or Yang–Mills field does not bring the oscillations back unless it couples to the scalar with strength at or above √(2/3), in their normalisation (Damour, Henneaux, Rendall and Weaver, Ann. Henri Poincaré 3 (2002) 1049). The vector field that restores them in the 1973 paper is the Kaluza–Klein one, with coupling √6.
  - A charged scalar's own gauge coupling does not bring them back either (Henneaux, JHEP 03 (2022) 062, a billiard analysis).
  - Since then there are theorems. Fournodavlos, Rodnianski and Speck (J. Amer. Math. Soc. 36 (2023), arXiv:2012.05888) prove that big-bang singularities without oscillation are nonlinearly stable for the Einstein–scalar field near sub-critical Kasner solutions, in every dimension. Ringström (arXiv:2505.00429, 2025) treats a scalar field with a potential in Bianchi class A and finds oscillation only in vacuum-dominated Bianchi VIII and IX. Both are a literature sweep's reading; I have not read them.
  - The Standard Model has a scalar, the Higgs. If its mass and potential are negligible near the singularity, as is usually assumed, it acts as such a scalar, and it has no coupling of the kind that would restore the billiard. So even the 3 + 1 statement is expected to be about gravity without scalars, not about the Standard Model coupled to gravity.
- **The universes are derived, in a limit.** A Bianchi orbifold was put in by hand at the start of this file. The billiard literature gets the same orbifolds from Einstein's equations near a singularity, as the space of shapes of the collapsing geometry. That is a statement about gravity near a singularity, conjectural in general, and not about space today.

## What is a particle here?

**The definition.** In physics a particle species is an irreducible representation of the symmetry group of spacetime (Wigner). An arithmetic universe has more symmetry than its isometries: for every prime there is a Hecke algebra, and the Hecke operators commute with the Laplacian and with curl. A species is then one irreducible piece under all of them. This is the standard adelic dictionary, an automorphic representation π = π_∞ ⊗ ⊗_𝔭 π_𝔭, in physical words.
- **π_∞** is a representation of SL(2, ℂ), the Lorentz group. It carries the mass (r or μ) and the helicity.
- **π_𝔭** is one number for each prime 𝔭, the Hecke eigenvalue c(𝔭) = 2 cos θ_𝔭.
- **The list (c(𝔭)) determines the species** (strong multiplicity one). Every mode on which the Hecke tests were run passes them, and is a species in this sense. The billiard scans and the level-statistics run classify by parity and do not run the tests (a reviewer's spot check of eight single levels of the billiard list passes to 10⁻⁸). A billiard state is the difference of two species.

**Three readings of the list.**
1. **Charges.** One conserved quantum number per prime. Levels with different charges do not repel, which is the Poisson statistics measured above.
2. **A gas of primes.** The mode's L-function is ∏_𝔭 (1 − c(𝔭)N𝔭^(−s) + N𝔭^(−2s))^(−1). Hartnoll and Yang read it as "the partition function of a gas of non-interacting charged oscillators labeled by prime numbers", of energy log N𝔭, at inverse temperature s, with chemical potential set by θ_𝔭. The older statements are Julia's and Spector's (1990): ζ(s) is the partition function of a gas with one boson of energy log p per prime, and for the gas with one fermion per prime the Möbius function is (−1)^F, so that 1/ζ(s) is that gas's index. The ring-down of this file is such a product. Its series ζ_K(w − 1)/ζ_K(w) is the bosonic gas of the prime ideals at w − 1, times the fermionic index at w. That is the "p" and the "−1" in a(p) = (1 + χ_D(p))(p − 1).
3. **A geometric object.** For a massless photon the list comes from a modular form over ℚ. At d = 259 it is the list of Frobenius traces of elliptic curves with good reduction everywhere. At d = 43 and 67 it is that of a newform g of level d², an abelian surface or fourfold over ℚ (both checked above), twisted by a CM character, and by the dictionary of those sections the same holds at d = 163. The twisted form's central character has infinite order, so its Galois representation has different Hodge–Tate weights at the two complex places of K, and no abelian variety over K carries these photons (a literature sweep's correction; an algebraic character whose unitary part is z/|z| has infinity type z^a z̄^b with a − b odd, so the weights cannot agree). The species of one such object are the embeddings of its Hecke field: at d = 163 the six massless photons are the six real embeddings of one sextic field.

**Pre-registered test: a photon's charges are Sato–Tate distributed** (`gap/sato_tate.py`; the predictions below were committed before the run, in 258bc14d, and the script with the results).
- **The claim being tested.** If a photon mode is a species in the sense above, and is neither a lift nor of CM type, its charges c(𝔭) over the primes should be distributed like the trace of a random element of SU(2): the semicircle law on [−2, 2]. De Clerck, Hartnoll and Yang report this for scalar modes of the billiards. I know of no test for a vector field.
- **Data.** The six Picard photon modes found above, μ = 8.64120, 9.20351, 9.85656, 11.42472, 11.77958, 12.21505. For each, c(π)/c(1) at every Gaussian prime π of norm at most 200 with −π/4 < arg π ≤ π/4, solved in two setups (R = 20 and R = 22). A prime is kept if the two setups agree to 10⁻³. The pooled sample should have about 270 values.
- **Predictions.**
  1. Every |c(π)| ≤ 2 (the Ramanujan bound).
  2. The pooled second moment ⟨c²⟩ is within 2σ of 1, the semicircle value, and at least 3σ away from 4/3 (uniform) and from 2 (the arcsine law of a CM form). Here σ is the standard error of the sample.
  3. A Kolmogorov–Smirnov test of |c| against the semicircle law gives p > 0.05.
  4. Over the split primes, the correlation between c(π) and c(π̄) is within 2σ of zero: the two helicity partners carry independent charges.
- **What counts as failure.** Any |c| > 2 beyond the setups' disagreement, or prediction 2 or 3 failing.
- **Two errors in this registration, found afterwards** and corrected in the outcomes below. A form of CM type has c = 0 at half the primes and the arcsine law at the rest, so its second moment is 1, not 2: the second moment cannot separate it from Sato–Tate, and the fourth moment (2 against 3) can. And predictions 2 and 4 ignore a known finite-size bias.

**Outcome of the first run: three of the four predictions missed, narrowly.** The sample is 272 eigenvalues (`gap/sato_tate.py`; 44 to 46 of the 46 primes pass the two-setup filter for each mode).
1. **Ramanujan: passed.** The largest |c| is 1.9875.
2. **Second moment: missed.** ⟨c²⟩ = 0.870 ± 0.057, which is 2.3σ below 1. It is 8σ from the uniform value and 20σ from the arcsine value.
3. **Kolmogorov–Smirnov: missed.** D = 0.086, p = 0.033 against the semicircle. The uniform and arcsine laws are rejected outright.
4. **Pair correlation: missed.** Over 122 pairs the correlation of c(π) with c(π̄) is −0.229 ± 0.091, which is 2.5σ from zero.
- **Not a truncation artefact.** ⟨c²⟩ is 0.86, 0.75, 0.92 and 0.93, each ± 0.10 to 0.13, for norms in (1, 30], (30, 75], (75, 125] and (125, 200], so the bins do not put the deficit at the large primes. By mode it runs from 0.76 to 0.94.
- **The explanation is a prime-race bias.** For a form of conductor 1 the explicit formula pulls ⟨c²⟩ below 1 by about [π(√X)/2 + π(∛X)/3]/π(X), and makes the mean of c(π)·c(π̄) over split primes negative by about π(√X)/(2·#split primes), because the symmetric square and the Asai L-functions are orthogonal (Rubinstein–Sarnak; Sarnak's letter to Mazur). At X = 200 these are 0.09 and 0.14. Against the corrected expectations nothing in the first run is off by more than 1σ.
- **I first rejected this explanation, wrongly.** I tested the formula on 60 elliptic curves and found no bias at X = 200. Those curves have conductors larger than X, and the bias shows only once X is past the conductor. The reviewer's control uses the six rational level-one eigenforms, which have conductor 1 like the photon modes. It is now in `gap/bias_check.py`: ⟨c²⟩ − 1 = −0.128 ± 0.020 at X = 200 against the formula's −0.087, and −0.067 ± 0.018 for pairs of forms against −0.065. At X = 800 and 3200 the control gives −0.053 ± 0.007 and −0.034 ± 0.003 against the formula's −0.042 and −0.022: the formula has the sign and the order, and underestimates the control by a quarter to a half.
- **So the predictions were naive.** Predictions 2 and 4 failed as registered, because they ignored a known effect, and prediction 3 failed with them.

**Follow-up, registered before the run** (`gap/hecke_op.py`).
- **A second method.** Apply the Hecke operator to the computed mode: (T_π ω)(P) = Σ g*ω(P) over the N(π) + 1 cosets, which equals |π|·c(π)·ω(P). Each point gP is pulled back into the fundamental domain, where a short Fourier sum suffices, so large primes cost no more per coset than small ones. On the two modes tried, the 34 eigenvalues at primes of norm up to 60 agree with the first run to 6·10⁻⁶.
- **Data.** The same six modes, at all 669 Gaussian primes of norm at most 5000 with −π/4 < arg π ≤ π/4: about 4000 eigenvalues, fifteen times the first sample. (The registration first said 689 primes; the count was corrected to 669 in commit 43f27f60, before the output existed.) Each is estimated six times (two base points, three components of the form) and kept if the six agree to 10⁻³.
- **Predictions.**
  1. Every |c(π)| ≤ 2.
  2. ⟨c²⟩ within 2σ of 1, where σ will be about 0.016.
  3. Kolmogorov–Smirnov of |c| against the semicircle: p > 0.05. Against the uniform law: p < 0.01, since the sample is now large enough to tell them apart.
  4. The correlation of c(π) with c(π̄) over the split primes is within 2σ of zero, with σ about 0.022.
  5. At the primes of norm at most 200 the new values agree with the first run's to 10⁻⁴.
- **What counts as failure.** Prediction 2 or 3 failing again. With fifteen times the data that would mean the charges of these modes are not Sato–Tate distributed, or that the modes are not what I take them to be.

**Outcome of the follow-up: consistent with Sato–Tate.** The sample is 4014 eigenvalues: all 669 primes for each of the six modes, every one with its six estimates within 9·10⁻⁵ (`gap/photon_hecke.txt`; statistics by `hecke_op.py stats gap/photon_hecke.txt`). A reviewer recomputed 1020 of them at other base points and found agreement to 2·10⁻⁵.
1. **Ramanujan: passed.** The largest |c| is 1.9875.
2. **Second moment: passed.** ⟨c²⟩ = 0.9845 ± 0.0156, which is 1.0σ below 1 and 22σ from the uniform value. The fourth moment is 1.94 ± 0.05: the semicircle gives 2 and a form of CM type gives 3.
3. **Kolmogorov–Smirnov: passed.** Against the semicircle D = 0.013 and p = 0.51. Against the uniform law p = 4·10⁻⁵⁸.
4. **Pair correlation: passed.** Over 1974 pairs it is −0.038 ± 0.023, which is 1.7σ from zero. It is negative in each of the six modes. The bias above predicts about −0.03 at this size.
5. **Agreement with the first run: failed as worded.** Of the 272 common values the median difference is 3·10⁻⁶, but 27 differ by more than 10⁻⁴ and the largest difference is 1.3·10⁻³. All 27 are at norms above 100, where the first method is near its cutoff and its own filter allowed 10⁻³. The first run's statistics do not change: on the primes of norm at most 200 the new values give ⟨c²⟩ = 0.861 ± 0.056.
- **The small primes carry the bias.** By norm, ⟨c²⟩ is 0.86 ± 0.06 up to 200, 0.97 ± 0.04 from 200 to 1000, 1.00 ± 0.03 from 1000 to 2500 and 1.00 ± 0.02 from 2500 to 5000. The bias formula gives 0.91 up to 200 and 0.98 over the whole range.
- **The bias, measured directly.** Take the sum of (c² − 1)·log N over the primes of norm at most X, divide by √X, and average over X from 30 to 5000 on a logarithmic scale. The explicit formula gives about −1.4. The six modes give −1.47, −1.67, −1.38, −1.30, −1.47 and −1.24.
- **The forced zero shows in the race.** The same sum with c in place of c² − 1 should be 1 − 2r, with r the order of vanishing of the mode's L-function at the centre. The three even modes give −0.99, −0.95 and −1.14, which is r = 1: the forced central zero of the section "The photon's L-function", seen in the Hecke eigenvalues alone. For the three odd modes the sign of c depends on the generator, and the sum means nothing.
- **What it shows.** Over the primes, each mode's charges are consistent with the traces of random elements of SU(2), and not with a form of CM type. For the three odd modes this is up to the sign of the generator; the tested quantities |c|, c² and c(π)·c(π̄) do not depend on it. The two helicity partners of a mode are uncorrelated up to the expected bias. This is a non-rejection on 669 primes for each mode, not a proof.
- **What is known.** For massless photons, which are Bianchi modular forms of weight 2, Sato–Tate is a theorem (Boxer, Calegari, Gee, Newton and Thorne, Forum Math. Pi 13 (2025)). For massive modes I know of no earlier numerical test; De Clerck, Hartnoll and Yang show histograms for two scalar forms.

**Bosons live at level one. A fermion needs a prime in the level, or a twist of its internal space.**
- **Why.** PSL(2, O_K) contains the half-turn S = [[0, −1], [1, 0]], and both lifts of S to SL(2, ℂ) square to −1. So the group has no lift to SL(2, ℂ), and the orbifold has no spin structure. Conversely, a discrete subgroup of PSL(2, ℂ) without elements of order 2 lifts (Culler, 1986). Without a twist (below), a level-one universe carries only integer spin: scalars, photons, gravitons. This is the helicity rule above at h = ½: |μ_K| never divides 1.
- **A twist of odd dimension never helps, in eight of the nine.** A fermion can still live at level one if its internal space carries a twist: a representation ρ of SL(2, O_K) by gauge or flavour symmetries with ρ(−1) = −1. If a² + b² = −1 in O_K, then −1 is the commutator of S and [[a, b], [b, −a]], so det ρ(−1) = 1, while det(−1) = (−1)^(dim ρ): every twist has even dimension. Over ℚ(√−d) with d = 1, 2, 3, 11, 19, 43, 67 and 163, −1 is an explicit sum of two squares, for instance (−2 + ω)² + (1 + ω)² = −1 with ω² = ω − 3 over ℚ(√−11) (Lean: `LevelOneTwist.even_twist_eight`). In particular no character, so no U(1) charge (hypercharge and B − L included), is a twist. A flat SU(2) bundle can be: SL(2, ℤ[i]) maps onto SL(2, 𝔽₅), the binary icosahedral group in SU(2) (a reviewer's example).
- **So at level one the number of generations is even, in those eight universes.** A twist has to respect the gauge theory, so it preserves the fields of each kind, the isotypic components of the gauge group; restricted to one kind it is again a twist. The anti-electron e^c is the only left-handed field that is a singlet of colour and isospin with Y = 1, so its N_g copies carry a twist of dimension N_g, and N_g is even. Three generations need a smaller group than SL(2, O_K), a level, or the ninth field, ℚ(√−7). (A level need not drop −1: over ℤ[i], Γ₀(3) keeps it, and [[a, b], [c, d]] ↦ λ(d mod 3), with λ a character of order 8 of 𝔽₉^×, sends it to −1.) Over ℚ(√−7) 2 splits and the ring maps onto ℤ/4, in which −1 is not a sum of two squares (Lean: `LevelOneTwist.not_sq_add_sq_zmod_four`), and SL(2, ℤ/4) has a character χ with values ±1, ±i and χ(−1) = −1, read off the Bruhat decomposition (Lean: `LevelOneTwist.chi_mul` and `character_map_neg_one`, where χ is written additively, with values in ℤ/4 and −1 ↦ 2). Composed with O → ℤ/4 it is a twist of SL(2, O) of dimension one (Lean: `LevelOneTwist.odd_twist_seven`), so a single field can be twisted. It sends the cusp's translations T and [[1, ω], [0, 1]] to i and −1, so by the criterion of the bullet on ringing fermions below it has no cusp channel. Over ℂ, exactly one of the nine fields has a twist of odd dimension (Lean: `LevelOneTwist.twists_complex`, with the nine rings written as ℤ[ω]; that they are the rings of integers is not proved there). The reading for generations is mine; the Lean proves the statements about representations.
- **The ninth field's character χ runs through S₄′ = Γ′₄, the double cover of modular S₄ = Γ₄ that comes from SL(2, ℤ).** Write 𝔭 = (ω) and 𝔭̄ = (1 − ω) for the two primes over 2. Modulo 𝔭 the group is SL(2, 𝔽₂) and −1 ≡ 1, so the ideal 𝔫 of least norm with −1 ≢ 1 in SL(2, O/𝔫) is 𝔭² (or 𝔭̄²), and SL(2, O/𝔭²) = SL(2, ℤ/4), by ω ↦ 2 (ω ↦ 3 for 𝔭̄²); χ itself factors through the abelianisation ℤ/4 of that group. SL(2, ℤ/4) maps onto S₄ by conjugation on its four subgroups of order 3, with kernel ±1, and χ² is the sign, so g ↦ (its permutation, χ(g)) identifies SL(2, ℤ/4) with the pairs (σ, z) in S₄ × {±1, ±i} with sign σ = z² (`standard_model/level_one_twist.py`). That is SmallGroup(48, 30), A₄ ⋊ ℤ/4, a double cover of S₄ but not a Schur cover. It is the group S₄′ = Γ′₄ = SL(2, ℤ)/Γ(4) of modular flavour symmetry (Novichkov, Penedo and Petcov, Nucl. Phys. B 963 (2021) 115301), whose weight-one modular forms of level 4 are their triplet 3̂, on which −1 acts as −1. Its irreducible twists are χ tensored with the five irreducible representations of S₄, of dimensions 1, 1, 2, 3 and 3: their 1̂′, 1̂, 2̂, 3̂′ and 3̂, with 3 the standard representation of S₄, so the weight-one triplet is χ ⊗ 3′ = χ̄ ⊗ 3 (a reviewer matched the characters). On the modular group SL(2, ℤ), which sits in SL(2, O), ω ↦ 2 is reduction modulo 4, and that maps SL(2, ℤ) onto SL(2, ℤ/4); so these twists restrict to exactly their representations of Γ′₄, with the same images (Lean: `LevelOneTwist.comp_map_toZModFour_intCast`, `map_intCast_zmod_four_surjective`, `range_restrict_intCast`). χ sends S and T to i (`characterSeven_S_T`), as the multiplier of η(τ)⁶ in weight 3 does, and their weight-3 singlet √3(εθ⁵ − ε⁵θ), of type 1̂′, is 2√3 η(τ)⁶ (a reviewer's check, to 40 digits and as an identity of q-series). So in this universe three generations can form an irreducible triplet, χ ⊗ 3 or χ ⊗ 3′ (same script). Each triplet has a line fixed by both of the cusp's translations, so one cusp channel, and the two singlets and the doublet have none: the triplets are the only twists of S₄′ that ring (below). Not every odd twist runs through S₄′: SL(2, O/𝔭³) = SL(2, ℤ/8) has four irreducible twists of dimension three that do not factor through SL(2, ℤ/4) (a reviewer's computation), and there are odd characters that are not congruence (below). For odd prime N the double covers Γ′_N = SL(2, ℤ/N), which include T′ = Γ′₃ and A₅′ = Γ′₅, have only twists of even dimension (Lean: `LevelOneTwist.even_twist_zmod_prime`). Their modular forms of odd weight carry such a twist, since f|ₖ(−1) = (−1)^k f, so they come in multiplets of even dimension; that step is not formalised. For 4 ∣ N there is a twist of dimension one over any field containing i, through ℤ/N → ℤ/4 (Lean: `LevelOneTwist.odd_twist_of_ringHom`; `not_onlyEvenTwists_zmod` states that a twist of odd dimension exists).
- **In six of the nine universes the twisting group of least level is a finite modular group.** A congruence twist factors through SL(2, O/𝔫) for an ideal 𝔫 modulo which −1 ≢ 1, that is 2 ∉ 𝔫; call SL(2, O/𝔫), for 𝔫 of least norm, the twisting group of least level (the universe itself stays at level one). It is a natural choice, not the smallest group a twist can factor through: χ factors through ℤ/4. The ideal of least norm is a prime of norm 3 for d = 2, 3 and 11, a prime of norm 5 for d = 1 and 19, 𝔭² of norm 4 for d = 7, and (3), of norm 9, for d = 43, 67 and 163. The groups are T′ = SL(2, 𝔽₃) = Γ′₃, A₅′ = SL(2, 𝔽₅) = Γ′₅, S₄′ = Γ′₄ and SL(2, 𝔽₉). The first three are the double covers of finite modular groups used in flavour model building (T′ and A₅′ are the binary tetrahedral and icosahedral groups); SL(2, 𝔽₉) is not a quotient of SL(2, ℤ) at all. Their irreducible twists have dimensions 2, 2, 2; 2, 2, 4, 6; 1, 1, 2, 3, 3; and 4, 4, 8, 8, 10, 10 (`standard_model/level_one_twist.py`, by Burnside's algorithm). So if the generations of one kind form a single irreducible twist of the twisting group of least level, three generations occur in exactly one universe, ℚ(√−7), as a triplet of S₄′, and so does one generation. Two assumptions do the selecting: the least level for the twist, and a single irreducible multiplet.
- **A twist of odd dimension is complex, and has no Majorana mass of full rank.** In SL(2, R), for any R, −1 = S², so a twist of dimension d has (det ρ(S))² = (−1)^d. So a twist of odd dimension over a field K needs a square root of −1 in K, namely det ρ(S) (Lean: `LevelOneTwist.even_twist_of_not_square`). For the ring of integers of ℚ(√−7) that is the only condition: SL(2, O) has a twist of odd dimension over K exactly when −1 is a square in K (Lean: `LevelOneTwist.odd_twist_seven_iff`). The same determinant gives the masses. If ρ(S)ᵀBρ(S) = B then det B = −det B, so every bilinear form invariant under an odd twist is singular (Lean: `LevelOneTwist.det_eq_zero_of_odd_twist`). A symmetric one has even rank, since ρ(S)² = −1 makes Bρ(S) antisymmetric (not formalised). Read on an odd family of left-handed Weyl fermions, a Majorana mass that respects its twist leaves an odd number of them massless, at least one; a mass of full rank must be Dirac, pairing the family with one that carries the dual twist (over ℂ an odd twist is equivalent neither to its dual nor to its complex conjugate, both of which have det = ∓i at S). For twists through the twisting group of least level the conclusion holds for every irreducible family in every universe, though for two reasons: no irreducible twist of T′, S₄′, A₅′ or SL(2, 𝔽₉) is orthogonal (Frobenius–Schur indicator 0, not self-dual, or −1, self-dual through an antisymmetric form only; `standard_model/level_one_twist.py`), so such a family, right-handed neutrinos included, has no Majorana mass at all that respects its twist. A reducible twist can have one (χ ⊕ χ̄ carries [[0, m], [m, 0]]). A mass that varies over space escapes, but for an odd family it is still singular on the rotation axes of S and its conjugates, where ρ(S)ᵀMρ(S) = M. Modular flavour models escape there as well, because their modulus τ is a field and not a point of space. A coupling of weight K picks up S's automorphy factor, which is i at τ = i, so with a Higgs without twist a Majorana mass satisfies ρ(S)ᵀM(i)ρ(S) = i^K M(i), and for an odd family that forces det M(i) = 0 only when 4 divides K. With weight read as spin, a twist goes with odd weights, since −1 must act trivially, (−1)^k ρ(−1) = 1. Then K ≡ 2 mod 4, and a reviewer found Weinberg operators of rank 3 at τ = i and τ = e^{2πi/3} in all twelve such cases with weights up to 5. An earlier version of this bullet said that modular-flavour masses were singular on the axes too; that holds only when 4 divides K. The readings for masses are mine.
- **Odd congruence twists break the reflection.** Write χ_𝔭 and χ_𝔭̄ for χ composed with the reductions O → O/𝔭² = ℤ/4 (ω ↦ 2) and O → O/𝔭̄² = ℤ/4 (ω ↦ 3). The congruence characters of SL(2, O) are χ_𝔭^a χ_𝔭̄^b, a group (ℤ/4)², and −1 goes to (−1)^(a+b). (The script computes that SL(2, ℤ/2^e) has abelianisation ℤ/4 for e = 2, 3, 4. For every e ≥ 2 the abelianisation is a quotient of the ℤ/12 of SL(2, ℤ) with no character of order 3, since the kernel of reduction mod 2 is a 2-group and S₃ has none, and it maps onto the ℤ/4 of SL(2, ℤ/4). At the other primes the residue field is 𝔽₇, 𝔽₉ or larger, so a unit u has u² ≠ 1, [diag(u, u⁻¹), E(x)] = E((u² − 1)x) makes every elementary matrix a commutator, and SL(2, O/𝔮^e) is perfect; a reviewer checked SL(2, 𝔽₇[ε]/ε²) and SL(2, O/9) by machine.) Complex conjugation z ↦ z̄, a reflection of ℍ³ that normalises SL(2, O), swaps 𝔭 and 𝔭̄ (ω ↦ 1 − ω). The mirror z ↦ −z̄, its composite with the half-turn z ↦ −z (conjugation by diag(1, −1)), swaps them and also inverts χ. Since 7 is the only prime dividing the discriminant, the normaliser of PSL(2, O) in PSL(2, ℂ) is PGL(2, O) (Elstrodt, Grunewald and Mennicke, Groups Acting on Hyperbolic Space, §7.4, as quoted by Krieg, Rodriguez and Wernz, arXiv:1811.08251), so up to SL(2, O) these are the only reflections of the universe. A character invariant under either, by pullback or by conjugate pullback, has a = ±b and sends −1 to 1. So the determinant of an odd twist through a congruence quotient tells 𝔭 from 𝔭̄, and no such twist is invariant under a reflection of the universe. For masses, take the charged leptons after electroweak breaking: the left-handed e's and e^c's are the only colourless fields of charge −1 and +1. A reflection maps the e's to fields with the conjugate twist pulled back by the reflection, and these must be the e^c's; a full-rank Dirac mass needs the e^c's to carry the dual twist; and for a twist with finite image, as every congruence twist has, the conjugate is the dual. So the twist of the e's must be invariant, and an odd number of generations of massive charged leptons with a congruence twist breaks the reflection. The premise matters: a reflection that permutes generations, or exchanges the gauge group with a mirror copy, escapes it, and so does a twist that is not congruence. SL(2, O) has abelianisation ℤ ⊕ ℤ/4 here, with S and T of order 4 and −1 = S² of order 2: PSL(2, O) has ℤ ⊕ ℤ/2 by Swan's presentation, as given by Finis, Grunewald and Tirao and quoted by Reese (arXiv:2206.01262), with the cusp's translation by ω free (the script gets ℤ ⊕ ℤ/4 as an upper bound from the elements of finite order alone). The free part gives odd characters that are not congruence and are invariant under pullback along complex conjugation, which sends the ω-translation U to TU⁻¹: for instance T ↦ i and U ↦ e^{iπ/4}. This reading is mine; it is not a derivation of the weak force's chirality.
- **What it takes for a spinor.** A subgroup of SL(2, O_K) that does not contain −1. Among congruence subgroups that forces a level. Every finite cover without elements of order 2 has spinors, non-congruence ones too.
- **What it takes for a ringing fermion.** In addition, a spin structure that is trivial along a cusp. Otherwise the Dirac spectrum is discrete and no channel opens (Bär, J. Differential Geom. 54 (2000)): that is the case on every hyperbolic manifold with one cusp, the figure-eight knot complement included, which covers the Eisenstein orbifold with index 12. For the group Γ₁(𝔣) the condition is a character χ of (O_K/𝔣)^× with χ(u) = u⁻¹ on the units, so the units must inject into (O_K/𝔣)^×. The cusp channel then rings with the L-function of a weight-2 form with complex multiplication, of level |D|·N𝔣 when χ is primitive.
- **The two rotating universes.** The smallest mirror-symmetric choices are 𝔣 = (3) over ℤ[ω] and 𝔣 = (1 + i)³ over ℤ[i]: levels 27 and 32. These are the L-functions of two curves of Fermat's: x³ + y³ = z³, and y² = x³ − x, the curve of his descent (no right triangle with rational sides has square area, from which fourth powers follow).
- **Checked** (`standard_model/hypercharge.py curve`, `lvalues`). For each curve the Hecke character gives a_p = p + 1 − #E(𝔽_p) at all 167 good primes below 1000. The central values are L(E, 1) = 0.588879583428 = Γ(⅓)³/(6π√3) and 0.655514388573 = Γ(¼)²/(8√(2π)). The first zeros are at 1 + it with t = 4.04304, 6.04894, 8.21765 (level 27) and t = 3.67478, 5.87146, 7.77199 (level 32).
- **The channel rings at those zeros** (`standard_model/fermion_ring.py`). The channel's coefficients are B(n) = Σ c_I φ_K(I), over the ideals I of norm n prime to 𝔣, with c_I the generator ≡ 1 mod 𝔣. Then Σ B(n)n^(−w) = L(E, w − 1)/L(E, w), checked at w = 6 to 12 digits. A matrix-pencil fit to the falling-front signal, with n up to 2·10⁷, returns fifteen frequencies for each universe at pencil order 32. The lowest eleven are the first eleven zeros, in order: the first four within 7·10⁻⁴, all eleven within 4·10⁻³ (ℤ[ω]) and 9·10⁻³ (ℤ[i]), with fitted decay rates between 1.497 and 1.502. The other four are not converged, and at order 24 only the first six or seven are. The script prints the k-th frequency beside the k-th zero, so a skipped zero would show. An earlier version of this paragraph said "eleven frequencies" and "1.500 ± 0.002 on every mode"; that mixed the two orders and was wrong for the unconverged ones.
- **What that run is.** The first three zeros of each curve were in this file (commit 238c60cd) before the signal was computed. The rest are computed from the curve in the same run, and the fit never sees any of them. The agreement is expected, because the series identity is a theorem; the run checks the bookkeeping of the level and the fit.
- **Without a fit.** A reviewer rebuilt the signal from the explicit formula over the zeros, with amplitudes computed from L(E, s) and nothing fitted. It matches to 4·10⁻⁴ against a signal of size 5·10⁻². Moving one zero off the line by 0.005 in that signal changes its fitted decay rate from 1.499 to 1.504, so the rate is measured and not imposed. As in the helicity scripts above, it is the channel's Dirichlet series, not a spinor field solved on the orbifold.

**Which twisted fermions ring at level one: in the ninth universe, an odd number of them comes in threes** (`standard_model/ringing_twists.py`; Lean: `LevelOneTwist.twist_one_T_ne_one` on the branch `hypercharge-fermat`).
- **The criterion.** A twisted fermion rings when some cusp carries a zero mode of the Dirac operator of its cross-section: a vector of spinor ⊗ twist fixed by the cusp group. Translations act trivially on spinors, and a rotation [[u, x], [0, 1/u]] acts by u on one spinor component and by 1/u on the other (a reviewer derived this lift from the spinor frame and checked it numerically). Bär proved the untwisted case on hyperbolic manifolds: the spectrum is all of ℝ if the spin structure is trivial along some cusp, and discrete otherwise (J. Differential Geom. 54 (2000), Theorem 1). For a twist of finite image only the holonomy changes, and a torsion-free cover reduces the question to his setting, but the twisted orbifold version is not proved there. A channel pairs one invariant on each spinor component; here n₊ = n₋ throughout. What the continuous spectrum is, and its multiplicity, is not established.
- **Which ring, for the twisting group of least level.** ℚ(i) and ℚ(√−19), A₅′: only the twist of dimension 6. ℚ(√−2) and ℚ(√−11), T′: two of the three doublets. ℚ(√−3), T′ through (√−3): none, because the cusp group contains diag(u, 1/u) with u = e^{2πi/3}, which is 1 modulo √−3, so it acts trivially on every twist and by u on spinors. ℚ(√−7), S₄′: exactly the two triplets, one channel each. ℚ(√−43), ℚ(√−67) and ℚ(√−163), SL(2, 𝔽₉): the two twists of dimension 10. A reviewer recomputed the table by another method, decomposing induced representations through their commutant algebras, and agrees on every entry.
- **One generation never rings** (Lean: `twist_one_T_ne_one`). In SL(2, R), for any R, (ST)³ = S² (`ST_cube`), so a homomorphism to a commutative group that kills T kills S, and so kills −1 = S² (`map_neg_one_of_map_T`). A twist of dimension one therefore moves the translation T, which fixes the cusp and acts trivially on spinors. That holds in every universe, at every level, and for any group containing SL(2, ℤ).
- **In the ninth universe, a twist of odd dimension that rings has dimension divisible by three.** At the 2-power levels 𝔭ᵃ𝔭̄ᵇ every twist that rings does. A reviewer proved this: a twist that rings lies in a principal series Ind_B^G χ with χ ≠ 1, and Clifford theory over the kernel of SL(2, ℤ/2ᵏ) → SL(2, 𝔽₂) = S₃, a 2-group, with a Mackey computation, shows that every constituent of such a series has dimension divisible by 3. Their character tables agree up to SL(2, ℤ/64) and their principal series up to ℤ/512; the script checks 𝔭², 𝔭³, 𝔭⁴ and (4) = 𝔭²𝔭̄², where the dimensions that ring are 3; 3 and 6; 3, 6 and 24; and 3, 6 and 9. At other levels twists of even dimension ring as well (of dimension 10 at the level (3), and 4 and 8 at (√−7)), but those of odd dimension still have dimension divisible by 3. Modulo an odd prime power −1 is a sum of two squares, so every twist there has even dimension (`LevelOneTwist.even_twist`). A twist of odd dimension is therefore a twist through the primes over 2 tensored with a representation of the rest, and it rings only if its 2-power factor does, because the translations map onto both factors. The script checks 𝔭²(√−7) and 𝔭²(3), where the twists of odd dimension that ring have dimensions 3 and 21, and 3, 15 and 27.
- **So three is the least odd number of generations that can all ring.** Suppose every irreducible summand of a kind's twist rings and the number of generations is odd. Then the universe is ℚ(√−7), since in the other eight every twist has even dimension (`even_twist_eight`); some summand has odd dimension; and its dimension is a multiple of three. Three is realised: at the least level, by S₄′'s two triplets and by nothing else. Through the primes over 2 alone, the number of generations is a multiple of three.
- **What this rests on.** Theorems: the parity, and that one generation never rings. A finite computation: that S₄′'s twists that ring are its triplets. A reviewer's proof, not formalised: the divisibility by three. Bär's criterion, extended to twists without proof. The rest is reading:
  - that the number of generations is the dimension of a twist;
  - that every irreducible summand must ring, that is, that every generation has states that reach the cusp (requiring the opposite, a discrete spectrum, gives no factor of three);
  - that only congruence twists count (Bianchi groups do not have the congruence subgroup property, and finite twists that are not congruence were not tested);
  - that the universe is the level-one orbifold (a congruence cover without −1 is spin and needs no twist).
  Nothing here says why the number of generations is odd.
- **The charge lattice and the odd twist are in different universes, and a cover does not join them.** The integer Lorentz group of ℤ^{3,1} belongs to the Picard universe, where every twist of SL(2, ℤ[i]) has even dimension. SL(2, ℤ/4) is not even a quotient of SL(2, ℤ[i]), whose abelianisation has exponent 2, while it is one of SL(2, O) whenever 2 splits, d ≡ 7 (mod 8) (a reviewer's computation). An 8-fold cover comes close. The subgroup Γ′ of SL(2, ℤ[i]) of matrices whose reduction modulo (1 + i)³ has entries in ℤ/4 contains SL(2, ℤ) and −1, but not diag(i, −i), whose commutator with S is the −1 that forces even twists. It maps onto SL(2, ℤ/4): ℤ meets (1 + i)³ in 4ℤ, and (1 + i)³ is the ideal of least norm that does. So the five twists of S₄′ are twists of Γ′. Γ′\ℍ³ has two cusps, a torus cusp at ∞ and one with a half-turn at i. At each, the two triplets have one channel and the singlets and the doublet none, and complex conjugation fixes Γ′ and its twists (`standard_model/picard_level_twist.py`; a reviewer's independent computation agrees on every number). But Γ′\ℍ³ is a different orbifold. Induced back to SL(2, ℤ[i]), each triplet is twice a twist of dimension 12, so on the Picard universe itself the twist is even, as the theorem says. Nor does the Lorentz group act on twisted spinors: its orientation-reversing elements and those of determinant i do not lift to SL(2, ℂ) with the twist. So the charge lattice's symmetry and the fermions' twist live on different groups.

**The twist's ℤ/4: in the ninth universe, an odd number of generations needs more fermions, right-handed neutrinos for instance** (`standard_model/twist_anomaly.py`; Lean: `LevelOneTwist.tracelessTwists_eight`, `trace_ne_zero_of_odd_twist` and `weighted_trace_odd` on the branch `hypercharge-fermat`).
- **The count.** S has order four and S² = −1, so on a twist ρ(S) has eigenvalues ±i. Restricted to ⟨S⟩, a twist gives each Weyl fermion a charge in ℤ/4, 1 or −1, whose square is fermion parity: the symmetry type (Spin × ℤ₄)/ℤ₂, named by Tachikawa and Yonekura (arXiv:1805.02772, §3.4). Bosons, the Higgs included, must have ρ(−1) = 1. No element of the Standard Model's gauge group acts as −1 on every fermion (one that acts as −1 on e^c cannot also do so on L), so a twist acts through flavour, B − L or another new symmetry. The anomaly of this symmetry type in four dimensions lies in ℤ/16 (García-Etxebarria and Montero, JHEP 08 (2019) 003, eq. (4.14)). It is the number of left-handed Weyl fermions of charge 1 minus the number of charge −1, each component counted with its gauge multiplicity; the sign for charge −1 follows from Hsieh's formula (arXiv:1808.02881, eqs. (2.49)–(2.50) and footnote 11). On a family with twist ρ that number is a(ρ) = −i tr ρ(S), up to an overall sign.
- **It vanishes in eight universes.** Where −1 = [S, Y], Y⁻¹SY = −S, so tr ρ(S) = 0 for every twist, at every level, congruence or not (Lean: `tracelessTwists_eight`, from `trace_eq_zero_of_commutator`). The script confirms it twist by twist at the least level. Other cyclic subgroups can still carry anomalies there. ⟨ST⟩, with (ST)³ = −1, has one in ℤ/9, and a reviewer found it nonzero on the doublet 2′ of T′, so this argument says nothing about those universes either way.
- **In the ninth it is odd on every twist of odd dimension.** If M² = −1, then i · tr M = dim − 2n, with n the dimension of the eigenspace of −i (Lean: `I_mul_trace_eq`, through the trace of the idempotent (1 − iM)/2). So a twist of odd dimension has an odd count (`trace_ne_zero_of_odd_twist`, `not_tracelessTwists_seven`). At the least level χ and χ̄ have ±1, the doublet 0, and the two triplets ±1; each triplet is the other's dual. At 𝔭³ and (4) every twist of odd dimension that rings has ±1.
- **So the Standard Model's fifteen fermions per generation are anomalous there, in any odd number of generations.** Each kind's N_g generations carry a twist of dimension N_g (bullet "So at level one the number of generations is even" above). The kinds Q, u^c, d^c, L and e^c come with multiplicities 6, 3, 3, 2 and 1 from colour and isospin, so the total count is 15·N_g minus an even number (Lean: `weighted_trace_odd`). That is odd when N_g is odd, whatever twists the kinds carry, so never a multiple of 16; the script checks all 32 ways of putting the two triplets on the five kinds. If the twist is gauged, as a theory with gravity and no global symmetries requires, the anomaly must cancel, and an odd number of generations in the ninth universe needs further degrees of freedom with an odd count. A gapped sector that keeps the symmetry carries only even counts (Córdova and Ohmori, arXiv:1912.13069), and on the orbifold the twist cannot be broken homogeneously, since S lies in the group. So the new sector is gapless: more fermions with an odd count, possibly a single one, right-handed neutrinos for instance. An odd count is necessary, not sufficient: the new fermions must carry minus the Standard Model's count, mod 16. If every charged fermion gets a mass from a Higgs without twist, then u^c and d^c carry minus Q's count and e^c minus L's, so the total is L's count alone, ±1 for a triplet (a reviewer's remark; for irreducible twists the Yukawa couplings put u^c and d^c in the dual of Q's twist and e^c in the dual of L's). Then a ν^c in the dual of L's twist cancels it exactly; a ν^c in L's own twist gives 2 and does not. The mixed anomalies of ⟨S⟩ with the gauge group count the same charges over colour triplets and antitriplets, over doublets, and weighted by (6Y)², each mod 4 (García-Etxebarria and Montero, eq. (4.19); Wang, arXiv:2006.16996, eqs. (4.24)–(4.28); for hypercharge, a reviewer's evaluation of Wan and Wang's classes, JHEP 07 (2020) 062, Table 9, which a second reviewer notes needs a proper bordism computation). Colour and hypercharge cancel for every Yukawa-compatible assignment. Isospin counts 3a(Q) + a(L) over the doublets, which is 2 mod 4 when Q and L carry different triplets (an earlier version of this paragraph said that it always cancels). So with one ν^c per generation, 6 of the 64 triplet assignments cancel the count mod 16, and 4 of those cancel the mixed anomalies too, all with Q and L in the same triplet. The Yukawa-compatible ones among them are exactly two: Q and L in one triplet, and u^c, d^c, e^c and ν^c in its dual (script). That is the pattern of Pati and Salam's (4, 2, 1) and (4̄, 1, 2): the quarks and leptons of each handedness share a twist. Whether something smaller than a triplet of ν^c, a single one for instance, also cancels the anomaly of all of S₄′, and not only of ⟨S⟩, is not settled here. García-Etxebarria and Montero made this argument for a ℤ₄ built from B − L and hypercharge, chosen by hand (paragraph "Sixteen" below); here the geometry imposes one. In the eight universes ⟨S⟩ imposes nothing, and the parity of twists already requires an even number of generations there.
- **Masses: the twist forbids too much if the couplings are constant.** The ν^c's carry a twist of odd dimension, so a Majorana mass that respects it is singular (Lean: `det_eq_zero_of_odd_twist`); more generally such a mass pairs the eigenspace of i with that of −i, so its rank is at most the dimension minus |a| (a reviewer's remark). For the triplets the symmetric square has no invariant at all (script), so neither ν^c ν^c nor the Weinberg operator L L H H has a twist-respecting coefficient. ⟨S⟩ alone would allow one of rank 2; the whole of S₄′ allows none. But a triplet and its dual have exactly one invariant pairing, so with couplings constant over space every Yukawa matrix is a multiple of it, and the three generations of every kind are degenerate, with no mixing (Schur's lemma; a reviewer's point). In that regime every mass, in every universe, pairs a component of charge 1 with one of charge −1, so massive neutrinos would be Dirac; but the charged masses exclude the regime. So the couplings must vary over the universe, as the modular forms of modular flavour models do, or the twist must be broken by something that varies over space. Couplings that vary allow Majorana masses again: off the rotation axes if they vary over space, and at the fixed points too if they are the modular forms of modular flavour models (bullet "A twist of odd dimension is complex" above). What survives is the field content: in the ninth universe, an odd number of generations needs further fermions with an odd count, or another gapless sector.
- **What this rests on.** Theorems: the two traces and the parity. Literature: the anomaly, its group and its count, and the parity of gapped sectors. The anomaly belongs to the field theory with this symmetry, on every background that carries the structure (the group ℤ/16 is detected on ℝP⁵), not to the orbifold. The orbifold's part is to impose the symmetry, through a structure that is a genuine Spin-ℤ₄ structure only off the rotation axes. Readings: that the twist acts by internal symmetries with ρ(−1) equal to fermion parity; that it is gauged, so that the theory must be consistent on all those backgrounds, with no Green–Schwarz term, topological sector or inflow to cancel the anomaly; that each kind carries a twist of dimension N_g. The restriction to ⟨S⟩ gives a necessary condition only: the anomaly of the whole twisting group pulls back to ⟨S⟩ (Davighi and Lohitsiri, SciPost Phys. 10, 074 (2021), §2), so a nonzero count obstructs, and a zero count does not cancel. Other subgroups and mixed anomalies with the twist were not checked.

**Where the triplets ring: a link complement with six cusps, and a CM form of level 28** (`standard_model/generation_channel.py`; the topology and the Hecke character are a reviewer's computations, each redone by a second reviewer by another method).
- **The cover.** The kernel Γ(𝔭²) of SL(2, O) → SL(2, ℤ/4) does not contain −1 and has no torsion, so Γ(𝔭²)\ℍ³ is a spin manifold, and S₄′ = SL(2, O)/Γ(𝔭²) acts on its spinor fields, −1 by −1. The twisted spinors of the level-one universe are pieces of the cover's spinors, sorted by how S₄′ acts on them. The cover has six cusps and volume 24 · 0.888914927816 = 21.3339582676, and it is the complement of a six-component link (Baker and Reid, Ann. Fac. Sci. Toulouse 23 (2014), Prop. 3.4(1); drawn in the catalogue of Baker, Goerner and Reid, arXiv:1902.04426, Fig. 18). It is a (ℤ/2)² cover of Γ(𝔭)\ℍ³, of volume 5.33348956690 with three cusps, which Baker and Reid identify, citing Grunewald and Schwermer, as the magic manifold, the complement of the three-chain link.
- **No massless photons there.** H₁ of the cover is ℤ⁶, generated by the cusps, and S₄ acts on it as 1 + 2 + 3′, the permutation representation on the six cusps (Reidemeister–Schreier from the presentation quoted above, and Fox calculus). This does not depend on the presentation being complete: it gives an upper bound, and a cusped hyperbolic 3-manifold has b₁ at least its number of cusps. So all of the cover's cohomology comes from its cusps, and it has no cuspidal cohomology: no massless photon, in the sense of the section on ℚ(√−43).
- **Six channels, two triplets.** A cusp element of Γ(𝔭²) has trace 2, so the spin structure is trivial along every cusp, and Bär's theorem applies to the cover as it stands: its Dirac spectrum is all of ℝ, with one channel at each cusp. S₄′ acts on the six channels as χ ⊗ 3 ⊕ χ ⊗ 3′, the two triplets once each, the count of the paragraph on ringing above.
- **The channel's L-function.** Both triplets scatter through one Hecke character of K, ψ((α)) = ε(α)α/|α|, with ε the nontrivial character of (O/𝔭²)^× = (ℤ/4)^×. Its conductor is exactly 𝔭², and the channel's Dirichlet series is L(ψ, s − 1)/L(ψ, s), as for the channels of the rotating universes above (a reviewer derived it from the Bruhat decomposition; a second checked it by brute force over 142 moduli). The theta series of ψ is the CM newform 28.2.d.a: weight 2, level 28 = 7 · 4, character (28/·), coefficients in ℚ(√−7) (its trace form matches one LMFDB record up to n = 200). It is the Grössencharacter of the curve √−7 y² = 4x³ − 3x² − 8x − 4 over K, the twist of 49a1 by √−7. The script builds the series from scratch, checks its Hecke relations with that character and its level by the Fricke involution, whose constant is (√7 + 3i)/4, and finds the zeros of L(ψ, s) on the line Re s = 1, each confirmed by a second split of the Mellin integral to 10⁻¹². Below height 16 they are at 1 + it with t = 4.67922, 6.62674, 7.91682, 9.48712, 10.77438, 12.76870, 14.18992 and 14.98416.
- **The two helicities ring at different frequencies.** L(ψ, s) is not self-dual, so its zeros at 1 − it lie elsewhere: t = 3.05577, 5.61838, 8.28888, 9.19514, 11.00727, 11.80582, 13.24558 and 14.46184. The other helicity hears the complex conjugate L(ψ̄, s), whose zeros are these (a reviewer's statement: its rotation phase is conjugate), and so does the mirror image of the twist, through 𝔭̄² (ω ↦ 3). So neither helicity's spectrum is symmetric under t ↦ −t, while those of the rotating universes' channels, whose L-functions are those of curves over ℚ, are. This is a property of the channel, not a derivation of the weak force's chirality.

**Handedness.**
- **In these universes it comes in pairs.** The mirror is the Galois conjugation of K. A massive photon is chiral and its mirror image is another mode. A billiard state is a mode minus its mirror image.
- **A Bianchi universe always has a mirror. A universe with none needs an algebra or a field that complex conjugation moves.** An arithmetic hyperbolic 3-orbifold comes from a number field k with one complex place, and from a quaternion algebra over k. It is commensurable with its mirror image exactly when both are unchanged by complex conjugation (Neumann–Reid, *Arithmetic of hyperbolic manifolds*, Prop. 3.4). For an imaginary quadratic k the field always is, and so is the matrix algebra of the Bianchi universes. A division algebra over k need not be: one ramified at two primes 𝔭, 𝔮 with {𝔭, 𝔮} ≠ {𝔭̄, 𝔮̄}, say (2 + i) and (3 + 2i) over ℚ(i), gives compact universes with no mirror (a reviewer's example; an earlier version of this bullet said a cubic field was needed). The simplest field that conjugation itself moves is the cubic field of discriminant −23, generated by a root of x³ − x + 1. That is the field of the Weeks manifold, the smallest arithmetic hyperbolic 3-manifold (Chinburg–Friedman–Jones–Reid), which is chiral (Hodgson–Weeks).
- **A field that conjugation moves comes with an SU(2).** The algebra must be ramified at every real place of k, and there the group is the compact SU(2). So the group of such a universe is a lattice in SL(2, ℂ) × SU(2)^r, with r the number of real places. A cubic field has r = 1. The smallest arithmetic orbifold (Chinburg–Friedman; quartic field of discriminant −275) has r = 2 and is not chiral: its field is a quadratic extension of ℚ(√5), which complex conjugation maps to itself, and its algebra is ramified only at the two real places.
- **Analogy only.** In the Standard Model the force that violates parity is an SU(2). Here the simplest field without a mirror brings a hidden SU(2); the mirrorless universes over an imaginary quadratic field have none. Nothing links the two beyond that sentence, and this SU(2) is a global symmetry of the arithmetic, not a gauge field.

## Anchoring the Standard Model

Given its gauge group, one generation of the Standard Model is the smallest consistent, chiral set of fermions on which colour and isospin both act and in which every field carries hypercharge. Its charges are then forced: by elementary algebra when the gravitational anomaly is among the conditions, as it is here, and by Fermat's theorem for cubes when it is left out. That is proved in Lean, in three modules, for fundamental representations, and a script extends the minimality to all representations. Three is the smallest number of colours for which the pattern is consistent and chiral; of that the Lean has the one-colour case, and two colours fall to Witten's anomaly. The rest of this section is one coupling ratio that follows if the forces unify, a published count of three generations, and a list of what is missing.

**Proved in Lean: the hypercharges** (`lib/core/HyperchargeFermat.lean` and `formalisations/hypercharge-fermat.md`, on the branch `hypercharge-fermat`).
- **Setting.** One generation with N colours, every field left-handed: quark doublet, anti-up, anti-down, lepton doublet, anti-electron, with hypercharges q, u, d, l, e. The gauge theory is consistent only if 2q + u + d = 0, Nq + l = 0 and 2Nq³ + Nu³ + Nd³ + 2l³ + e³ = 0.
- **Theorem.** If the charges are rational, they are (u, d, l, e) = (−(N + 1)q, (N − 1)q, −Nq, 2Nq), or the same with u and d exchanged, or the trivial q = l = e = 0, d = −u. For N = 3 and q = 1/6 this is (−2/3, 1/3, −1/2, 1): the Standard Model. The gravitational condition 2Nq + Nu + Nd + 2l + e = 0 then holds without being assumed.
- **Why.** On the two linear conditions the cubic one is x³ + y³ = e³, with x = (N + 1)q + u and y = (N − 1)q − u. The three families are x = 0, y = 0 and e = 0. That there is nothing else is Fermat's Last Theorem for cubes.
- **It is exactly Fermat's theorem.** Over any ordered field, "gauge anomalies cancel ⇒ the gravitational one cancels" holds if and only if x³ + y³ = z³ has no solution in nonzero elements. Over ℝ it fails: the charges (6, −6 + 17√2, −6 − 17√2, −18, 42) cancel the gauge anomalies and not the gravitational one, because (18 + 17√2)³ + (18 − 17√2)³ = 42³. Rational charges are the hypothesis that makes the conclusion hold, and they are what a compact U(1) gives.
- **Credit.** The theorem for N = 3 is Lohitsiri and Tong's (SciPost Phys. 8 (2020)). Its statement on the gravitational anomaly was formalised before, in physlib, which also has the N = 3 solutions in its own parametrisation. The Lean module here adds N colours, the solutions as explicit charges, the converse and the real counterexample. The kernel accepts it with the three standard axioms. I built the modules one at a time; the repository's full check file was not rebuilt locally, and no CI has run on the branch.
- **Three colours.** Witten's global anomaly needs an even number N + 1 of doublets, so N is odd. For N = 1 the weak condition is l = −q, so the two doublets are conjugate and can pair into a mass (`conjugate_doublets_of_one_colour`). Three is the smallest number of colours for which a generation is consistent and chiral.
- **Numerics** (`hypercharge.py search`). For N = 3 there are 211 integer solutions with |q|, |u| ≤ 60: 121 trivial, 30 standard, 60 exchanged, none other. The same holds for N = 1, …, 5.

**The cubic is the Eisenstein universe's fermion channel.**
- **The curve.** x³ + y³ = e³ is an elliptic curve of conductor 27 (Cremona's 27a1) with complex multiplication by ℤ[ω]. Its three rational points are the three families of charges. "Nothing else" says the curve has rank 0 and torsion ℤ/3.
- **Its L-function** is the one in the previous section: the spin-½ cusp channel of the Eisenstein universe at level (3), an ideal of norm 9.
- **A second proof of rank 0.** If a curve over ℚ has complex multiplication by the ring of integers of an imaginary quadratic field of class number one, then L(E, 1) ≠ 0 implies finitely many rational points (Coates and Wiles, Invent. Math. 39 (1977), Theorem 1). Here the ring is ℤ[ω] and L(E, 1) = 0.58888.
- **In this file's words.** The hypercharges are forced because the central value of that channel is not zero. Compare the photons: every even photon mode has a forced zero at the centre, and the massless photon of ℚ(√−259) is a curve of rank 1.
- **Status.** Each link is a theorem or a check above. The sentence that joins them is my reading. It does not explain why nature has this gauge group or these fields.

**One generation is the set of divisors of a five-prime number** (`standard_model/generation.py`).
- **The dictionary.** The 32 states of one generation with antiparticles are the exterior algebra of ℂ⁵ = ℂ² ⊕ ℂ³, isospin and colour (the SU(5) picture; Baez–Huerta's five-bit code). A basis state is a set of the five labels, so a divisor d of N = p_↑p_↓p_r p_g p_b. I used 2310 = 2·3·5·7·11; which primes carry which label is arbitrary.
- **Chirality is the Möbius function.** μ(d) = +1 on the 16 left-handed fields. Their hypercharges come out as the Standard Model's, {1: 6, −4: 3, 2: 3, −3: 2, 6: 1, 0: 1} in units of the quark doublet's.
- **Charges are additive.** Y(d) = 3·(isospin primes in d) − 2·(colour primes in d), and the electric charge is [p_↑ divides d] − ⅓·(colour primes in d). The antiparticle is N/d.
- **Anomaly cancellation is inclusion–exclusion.** A gauge rotation acts by a completely multiplicative function χ, and Σ_d μ(d)χ(d) = ∏_p (1 − χ(p)), an Euler product over five primes. Each factor vanishes to first order at the identity, so every moment of degree below 5 vanishes. The anomalies are the moments of degree 1 and 3. The script confirms all mixed moments of degree ≤ 4 vanish. The first signed moment that does not is the fifth, 8640 = −5!·3²·(−2)³ over the 32 states, which is Σ Y⁵ = 4320 over the 16 left-handed fields.
- **Why five.** With r primes the left-handed half is chiral only if r is odd, since d → N/d flips μ only then. Every cubic Möbius moment vanishes, for all additive charges, only if r > 3. For traceless charges, those of SU(r), where N/d carries the opposite charge, that moment is twice the cubic anomaly of the left-handed half. The smallest r with both is 5 (the script's last table computes the moments; its chirality column is the parity of r).
- **Proved in Lean** (`lib/core/GenerationMoments.lean` and `formalisations/generation-moments.md`, on the branch `hypercharge-fermat`). For a squarefree n with more than k prime factors, Σ_{d | n} μ(d) f₁(d)⋯f_k(d) = 0 for additive f_i. On the 32 subsets of five labels, the sixteen with μ = +1 have exactly the Standard Model's hypercharges and electric charges, the signed moments of degree below 5 vanish, the fifth is 8640, and with three labels the cubic moment is −6. That anomalies are these moments, and that chirality needs an odd number of labels, is not in the Lean.
- **Status.** This repackages known facts: the 16 of Spin(10) is anomaly-free, and Spin(10) is the smallest such group with complex spinors. It is exact and elementary. It does not explain the split 5 = 2 + 3, which is the choice of gauge group.

**The smallest chiral representations of the gauge group: a neutral 14, then the generation** (`standard_model/minimal.py`; Lean: `lib/core/MinimalGeneration.lean` on the branch `hypercharge-fermat`).
- **The question.** Fix the gauge group SU(3) × SU(2) × U(1) and nothing else. Which sets of left-handed fermions are consistent and chiral? Consistent means that the five perturbative anomalies and Witten's global SU(2) anomaly cancel. Chiral means that no gauge-invariant mass term exists. Colour and isospin must each act on something.
- **The answer up to 16 fermions**, with every irreducible representation of SU(3) and SU(2) allowed:
  - fewer than 14: none;
  - 14: a quark doublet and a lepton doublet, both neutral, with two antitriplets of charges u and −u (u = 0 included);
  - 15: exactly one, a Standard Model generation, hypercharges included;
  - 16: the charges stop being rigid. The generation with a second singlet has hypercharge mixed with B − L, one free parameter up to scale. A neutral SU(2) quadruplet beside two triplets and two antitriplets is a second family, in two decoupled sectors. A lone (8, 2) with no charge is a third theory.
- **So** one generation is the smallest chiral, anomaly-free representation of its gauge group in which every field carries hypercharge, and its charges cannot be deformed. It is enough to ask that one doublet carries hypercharge. Without any such condition the smallest is the 14, so the unqualified sentence "the generation is the smallest chiral representation" is false.
- **The global form makes the condition automatic** (Lean: `MinimalGeneration.Theory.eq_standard_of_globalForm`, `fifteen_le_fermions_of_globalForm`). For the group S(U(2) × U(3)) = (SU(3) × SU(2) × U(1))/ℤ₆ the charge 6Y of a field is an integer fixed mod 6 by its representation: 1, 5, 4, 2, 3, 0 on (3, 2), (3̄, 2), (3, 1), (3̄, 1), (1, 2), (1, 1). So every doublet has odd 6Y and is charged, the 14 is not a theory of this group, and the smallest consistent chiral set of fermions on which colour and isospin act is one generation, with no condition on the hypercharges. Any global form whose quotient contains the ℤ₂ does the same, since that alone makes 6Y odd on doublets. A literature sweep pointed this out, and notes that Baez and Schwahn (arXiv:2606.15235) obtain S(U(2) × U(3)) as a stabiliser in F₄ acting on the exceptional Jordan algebra, a derivation of the ℤ₆ for the group alone.
- **Minimality does not choose the group.** SU(2) × U(1) has a rigid chiral set of 8 fermions and SU(3) × U(1) one of 12 (a reviewer's enumeration with a second implementation; the code is not in this repository).
- **It depends on two conventions**, and the result changes with them as follows.
  - **A single neutral doublet.** It has no mass term, so the 14-fermion theory counts as chiral here. If every field must carry hypercharge, or if a field equivalent to its own conjugate does not count as chiral, there is nothing below 15 and the generation is the unique smallest theory.
  - **Witten's anomaly.** Without it the lepton doublet of the 14-fermion theory can be dropped, and the minimum is 12.
- **How exact.** The script lists every multiset of representations (85 with at most 15 fermions, 134 with at most 16). For each it solves the three linear conditions and factors the cubic over ℚ. Every case is one of four kinds: the linear conditions leave no free charge (13 of the 134; the theory with every charge zero is then tested, which is how the lone (8, 2) appears), a mass term is forced by the linear conditions (114), the cubic vanishes identically (2), or it splits into linear factors (5). So no bound on the charges is needed. The test for a mass term is symbolic. A box search gives the same list, with |Y| ≤ 12 up to 15 fermions and |Y| ≤ 8 at 16. At 17 fermions the cubic of the generation with three singlets is irreducible, and the method stops.
- **Checked independently.** A reviewer's separate implementation, built from Gelfand–Tsetlin weights and explicit generator matrices, agrees on all 134 contents and on the box searches.
- **Proved in Lean, for fundamental representations.** With fields that are triplets, antitriplets or singlets of colour and doublets or singlets of isospin: if the six anomalies cancel, no quark doublet or triplet has its conjugate present, colour acts and some doublet is charged, then there are at least 15 fermions, and with 15 the theory is one generation or its conjugate (`eq_standard_of_fermions_le`, `fifteen_le_fermions`). The 14-fermion theory is `neutral_anomalyFree`. The Lean proof fixes the charges by calling the hypercharge theorem above, and so uses Fermat's theorem for cubes. It does not need it: the gravitational condition is a hypothesis here, and with it the cubic is −3xy(x + y).
- **What is known.**
  - Geng and Marshak (Phys. Rev. D 39 (1989) 693) take colour triplets or singlets and weak doublets or singlets, with no gauge-invariant mass term. The triangle and Witten anomalies then select the fifteen states as the minimal content, and the mixed gravitational anomaly fixes the hypercharges. Their step that excludes the case with no singlet divides by the quark doublet's charge, which sets aside the branch with neutral doublets. A reviewer read this in the preprint; the published text was not read.
  - Minahan, Ramond and Warner (Phys. Rev. D 41 (1990) 715; abstract only read) keep the fifteen fields and find a second hypercharge assignment: zero for the two doublets and the lepton singlet, opposite charges for the two antiquarks. They make no claim of minimality. Dropping the neutral singlet from their assignment leaves the 14.
  - Froggatt, Smith and Nielsen (arXiv:hep-ph/9605251, App. A.3) write the 14 as the smallest set, found by Geng and Marshak and ruled out by them because its doublets can get no mass.
  - Herms and Ruhdorfer (Phys. Rev. D 112 (2025) 115041) enumerate all representations with local anomalies only and find 12 and 15.
- **What is added here.** Witten's condition imposed throughout (Herms and Ruhdorfer check its effect in a footnote), no bound on the charges or on repeated representations, the 14 under the weaker chirality convention, the complete list at 16, and the Lean proof for fundamental representations.
- **What it assumes.** The gauge group. Fermions only. Davighi, Gripaios and Lohitsiri (JHEP 07 (2020) 232) find no global anomaly beyond Witten's for this group, so the list of conditions is complete.

**One coupling, if the forces unify** (`generation.py`; Lean: `GenerationMoments.weak_mixing`).
- **The arithmetic.** Over the sixteen fields Σ T₃² = 2 and Σ Q² = 16/3. Their ratio, 3/8, is the value of sin²θ_W at a scale where the three gauge couplings are equal (Georgi and Glashow, and Georgi, Quinn and Weinberg, both 1974; I have not read the sentence in either letter). In the dictionary above it is the ratio of the squared lengths of the two weight vectors, (½, −½, 0, 0, 0) and (1, 0, −⅓, −⅓, −⅓). For N colours it is N/(2(N + 1)).
- **Against measurement.** The measured value at the Z mass is 0.23122 ± 0.00006, in the MS-bar scheme (Particle Data Group, 2026). Running 3/8 down at one loop gives 0.208 with the Standard Model's particles, which is 10% low, and 0.231 with superpartners at the Z mass (predicted by Dimopoulos, Raby and Wilczek, 1981; met by the LEP data in Ellis–Kelley–Nanopoulos, Amaldi–de Boer–Fürstenau and Langacker–Luo, 1990–91). So 3/8 agrees with experiment only if there are particles beyond the Standard Model's, and no such particle has been seen.
- **How close.** The one-loop supersymmetric value is within 0.1% of the measurement, and that is better than the formula deserves. The Particle Data Group's review calls the agreement "to some extent accidental": with two-loop running and thresholds it is at the percent level, and needs corrections of a few percent at the unification scale.
- **Status.** The 3/8 is arithmetic and is proved. That the couplings unify is a hypothesis. The running uses the one-loop coefficients as the Particle Data Group's review gives them, with no thresholds.

**A single U(1)** (Lean: `HyperchargeFermat.abelian_three`, `abelian_four`, `abelian_four_taxicab`, `abelian_five`).
- Three rational charges with a³ + b³ + c³ = 0 have abc = 0. That is Fermat's theorem for cubes again, now as the statement that no chiral U(1) theory has three fermions.
- Four charges that cancel both the cubic and the gravitational anomaly cancel in pairs. Without gravity they need not: 1³ + 12³ = 9³ + 10³, Ramanujan's taxicab number, gives a chiral four-fermion theory whose only anomaly is gravitational.
- Five charges can be chiral: 1, 5, −7, −8, 9. So five is the smallest number. Chiral means here that no charge is zero and no two sum to zero. The five and the example are in Batra, Dobrescu and Spivak (J. Math. Phys. 47 (2006) 082301, Sec. 2 and Table 1), who credit "at least five" to Babu and Seidl (2004) and to Davoudiasl, Kitano, Kribs and Murayama (2005).

**The charge lattice is integer Minkowski space** (`standard_model/charge_lattice.py`; Lean: `lib/core/ChargeLattice.lean` and `formalisations/charge-lattice.md` on the branch `hypercharge-fermat`).
- **The statement.** Write a weight of SU(3) × SU(2) × U(1) by the Dynkin labels a, b of colour and c of isospin and by q = 6Y. The weights of S(U(2) × U(3)) are those with 6 ∣ 2a + 4b + 3c + q. With the invariant form |colour|² + |isospin|² − 6Y², in which every root has norm 2, this lattice is ℤ^{3,1}: (t; x, y, z) ↦ (x − y, y − z, x + y + z − t, x + y + z − 3t) carries x² + y² + z² − t² to it. Hypercharge is the product with K = (3; 1, 1, 1), timelike of norm −6 and characteristic (v · v ≡ v · K mod 2 for every v), and the eight vectors of norm 2 orthogonal to K are the roots of SU(3) × SU(2). Lean: `labels_injective`, `exists_labels`, `six_mink`, `gram_det`, `K_characteristic`, `roots_perp_K`.
- **Only this global form.** Of the nine compact connected groups with this Lie algebra, only S(U(2) × U(3)) has an invariant unimodular integral form with roots of norm 2 (the script); in the family S(U(m) × U(n)), only (m, n) = (2, 3) does (the script for m ≤ n ≤ 9, and Lean, `family`, for the last step).
- **One generation is fifteen vectors.** Q has norm 1, u^c −2, d^c 0, L −1 and e^c −6: the weight of e^c is −K. The first and third moments of the fifteen vectors vanish in every direction, which is every perturbative anomaly at once, and the fourteen of Q, u^c, d^c and L have moments K and K ⊗ K ⊗ K, so −K is the one weight that completes them (Lean: `generation_moments`, `fourteen_moments`).
- **The corners of the integer Lorentz group are particles.** Its chamber x ≥ y ≥ z ≥ 0, t ≥ x + y + z has walls e₁ − e₂ and e₂ − e₃, the simple roots of SU(3), (1; 1, 1, 1), the weak root, and the short root e₃, a weight of Q. Its corners are (1; 0, 0, 0), a weight of L; (2; 1, 1, 0), of u^c; K, minus the weight of e^c; and the cusp (1; 1, 0, 0), minus a weight of d^c (Lean: `vertices`).
- **In the Hermitian model** of the previous section, which holds the even sublattice, the weights with 6Y even (so not Q and L), K is equivalent to the form |u|² + |v|² + |u + v|², at z = −½ and height √3/2 (placing [[a, b], [b̄, c]] at z = −b̄/c; `lorentz.py` places it at +½). That is the corner of angle π/3 of the image of the vertical plane over ℝ, which is PGL(2, ℤ)\H², the modular surface folded by its mirror. The three colours of minus d^c are the three cusps ∞, 0, −1 around it, |u|², |v|² and |u + v|², and the reflection in the weak root is complex conjugation. In the Picard universe the class of K is two points.
- **Known, and new.** Friedman and Morgan (arXiv:math/0009155, 2000) have this lattice, with the canonical class as its central direction, as the lattice of the maximal torus of (SL₃ × SL₂) ×_{ℤ/6} ℂ*, the second cohomology of the del Pezzo surface of degree 6; they do not mention the Standard Model. W. Tan (Zenodo, October 2026, not refereed) has the self-duality of S(U(2) × U(3)) with this form, and its uniqueness, with every root sent to its coroot, among the ℤ_k quotients and in the family S(U(m) × U(n)). Both were found by a reviewer. The Standard Model readings, the vectors of a generation, the moments, the corners and the selection below, were not found in the literature.
- **Status.** This is a dictionary, not a derivation: nothing known requires the gauge group to be self-dual in this sense.

**The Standard Model group sits at one corner of a space of couplings** (`standard_model/enhanced_symmetry.py`).
- **The reading.** ℤ^{3,1} is the charge lattice of three left-moving and one right-moving complex fermion in 1 + 1 dimensions, the edge of an integer quantum Hall state with K-matrix diag(1, 1, 1, −1). The lattice is odd, so the theory is fermionic, and c − c̄ = 2, so it is the edge of a (2 + 1)-dimensional invertible phase rather than a modular-invariant theory. A timelike vector n with N = −n · n is a coupling, a current–current deformation of the free point n = (1; 0, 0, 0): the operator of charge v has weights h̄ = (v · n)²/(2N) and h = v · v/2 + h̄. Every isometry of the lattice is a duality, so the space of couplings is O⁺(3, 1; ℤ)\H³, the [3, 4, 4] simplex of volume G/12, a quarter of the Picard universe. The observer of the previous section is this coupling: a light ray is an operator of spin 0 whose dimension is its energy squared.
- **Currents.** A conserved current of one chirality is a vector of norm 2 orthogonal to n. At the corners of the chamber they form so(6) at (1; 0, 0, 0), with three free fermions (and a right-moving one); su(2)³ at (2; 1, 1, 0), with two free fermions and a right-moving su(2) from ±n; and su(3) + su(2) at K, with no free fermion and only a right-moving u(1). The edge x = y = z carries su(3), the other edges and walls one or two su(2), the wall z = 0 none (it carries a free fermion), and the interior none. So su(3) + su(2) + u(1) occurs at one point of the space of couplings, the corner K.
- **Selection.** For primitive timelike n the lattice orthogonal to n is positive definite, of rank 3 and discriminant N, and it is even, that is, the operators with h̄ = 0 are all bosons, exactly when n is characteristic, which forces N ≡ 6 (mod 8). If its vectors of norm 2 have rank 3, they form A₃, A₂ + A₁ or A₁ + A₁ + A₁, of discriminants 4, 6 and 8, and the discriminant of the root lattice is N times a square. So the only bosonic point with currents of full rank is N = 6 with A₂ + A₁: the point K. Lean has the integer steps (`characteristic_iff`, `characteristic_norm`, `chamber_characteristic`); the script checks the 738 primitive timelike vectors of the chamber with coordinates below 16.
- **Any duality-invariant potential is stationary there.** The stabiliser of a corner is generated by the reflections in its three walls, whose normals span the tangent space. So the gradient of a smooth function on the space of couplings that is invariant under the integer Lorentz group, a vector the stabiliser fixes, vanishes at each of the three corners. If the couplings are dynamical with such a potential, K is a stationary point, not necessarily a minimum, and the only bosonic one: the mechanism that holds a compact boson at its self-dual radius.
- **At K the operators have the charges of a generation and the wrong statistics.** At K the lattice is A₂ + A₁ + ⟨−6⟩ glued by ℤ₆, and h̄ = 3Y². For 6Y = 1, 2, 3, 4 and 6 the operator of lowest dimension is Q, d^c, the conjugate of L, the conjugate of u^c and e^c; at 6Y = 5 it is the (3̄, 2) with Y = 5/6, the X boson of SU(5), which is not in a generation. But the spin of an operator is v · v/2, whose parity is that of 6Y: Q and L come out with half-integer spin, while d^c, u^c and e^c come out with integer spins (0, −1 and −3). The reading gets the charges and not the statistics.
- **And the wrong weak angle.** Read as a unified theory, isospin T₃ = v · W/2 is the current of norm |W/2|² = ½ of a level-one su(2), and hypercharge Y = v · K/6 a right-moving current of norm |K/6|² = 1/6, level 1/3 in the same units. Equal couplings at unification would then give sin²θ_W = 1/(1 + 1/3) = 3/4, not the 3/8 of the grand unified groups.
- **A string vacuum with this space of couplings puts nothing at K.** A reviewer found that a seven-dimensional vacuum with 16 supercharges and one vector multiplet (F-theory on (T⁴ × S¹)/ℤ₄; Parra De Freitas, 2022) has charge lattice U + A₁ + A₁, which is the even sublattice above, so its moduli space is this space of couplings if all of O(3, 1; ℤ) is a duality, as de Boer et al. propose without proof. Its gauge bosons are the vectors of norm −2 along n, which give SU(2) at (2; 1, 1, 0) and nothing at K. The same reviewer reads the chamber as the tensor-branch moduli space of six-dimensional F-theory on the plane blown up at three points, where K is the anomaly vector; that is a lead, not checked here.

**The weak wall is the modular surface, and its corners are the fixed points of modular flavour symmetry** (a reviewer's exact computation, redone by a second reviewer's own code).
- **The face.** The chamber's face in the mirror of the weak root W = (1; 1, 1, 1), the wall t = x + y + z, is the triangle with corners K, (2; 1, 1, 0) and the cusp (1; 1, 0, 0), and with angles π/3, π/2 and 0: the (2, 3, ∞) triangle. In the Hermitian model, placing [[a, b], [b̄, c]] at z = −b̄/c, the element g = [[1, 1 + i], [0, 1]] carries it to the fundamental triangle −½ ≤ Re τ ≤ 0, |τ| ≥ 1 of PGL(2, ℤ) in the vertical plane over ℝ, with K at τ = ω = e^{2πi/3}, (2; 1, 1, 0) at τ = i and the cusp at i∞. Its three edge mirrors act on τ as τ ↦ 1/τ̄, −1 − τ̄ and −τ̄, which are CP·S, CP·T and CP in Novichkov, Penedo and Petcov's notation, and the weak reflection itself becomes complex conjugation, which fixes the plane. The stabiliser of the weak mirror in the integer Lorentz group is PGL(2, ℤ) × ⟨s_W⟩, and the mirror's image in the space of couplings is exactly the face.
- **What lives on it.** On the open face the only currents are ±W, the weak su(2), and there is no free fermion (a stabiliser argument, and enumeration at 365 points). At K the currents are su(3) + su(2), and at τ = i su(2)³. So the weak wall is where the weak su(2) is unbroken, and on it the Standard Model's point is τ = ω. The three colours of minus d^c are the cusps ∞, 0 and −1 around ω, and the cyclic permutation of the colours is ST: τ ↦ −1/(τ + 1), which fixes ω.
- **The same points are the fixed points of modular flavour symmetry.** In modular flavour models τ is a field, and ω, i and i∞ are its points with a residual symmetry; the models with mass hierarchies sit near them (Novichkov, Penedo and Petcov, arXiv:2102.07488). In the ninth universe the plane is there too. The stabiliser of the plane in PSL(2, O₋₇) is PSL(2, ℤ), and the plane's image is the modular surface PSL(2, ℤ)\H², embedded and totally geodesic (no translate crosses it; a reviewer's computation). The stabilisers of the points τ = ω and τ = i are exactly ⟨ST⟩ and ⟨S⟩, no larger (a reviewer's proof, with a brute-force check over 5.76 million matrices). Along the plane the twists of S₄′ restrict to the representations of Γ′₄ that modular flavour models use (bullet on S₄′ above), and on either triplet ST has the eigenvalues 1, e^{2πi/3} and e^{4πi/3}.
- **What does not match.** The weak reflection acts trivially on the plane, as NPP's R = −1 does, but it is not R: at τ = i the part of the stabiliser that preserves the weak plane is (ℤ/2)³, where NPP's group with generalised CP is D₄ (arXiv:2006.03058, eq. (5.2)). And the dictionary joins two different orbifolds through the abstract group PGL(2, ℤ) alone. The face lies in the space of couplings, a quarter of the Picard universe, where every twist has even dimension; the triplets live in the ninth universe, where the plane's image is the modular surface, twice the triangle. No map is known that carries one orbifold to the other.
- **The corner does not give the masses.** Take Yukawa couplings that are modular forms of level 4 (a reviewer's scan of all 1152 assignments of odd weights up to 5 with a Higgs without twist; a second reviewer's rebuild agrees on every count). If both families are triplets, as ringing requires, the mass matrix has rank 3 at τ = ω and no mass is suppressed near it: the Standard Model's corner gives no hierarchy. One heavy and two light generations, with masses in the ratio 1 : ε : ε² and ε proportional to the distance of τ from ω, need a triplet facing three singlets χ or χ̄ whose weights agree mod 3, as Novichkov, Penedo and Petcov's classification already has (arXiv:2102.07488, Table 2). But singlets never ring (`LevelOneTwist.twist_one_T_ne_one`). The cusp i∞ gives rank 1 as well, for a triplet facing three singlets or a doublet and a singlet, so the masses do not single out ω either. The reading that selects three generations by ringing and the mechanism that gives them a hierarchy at the Standard Model's corner pull against each other.
- **Prior art.** Tiwari and Verrill (arXiv:2609.36629v2, Prop. 2.2 and eqs. (1.16)–(1.17)) have the slice as mathematics: the conjugation mirror of the [3, 4, 4] tetrahedron of PGL(2, ℤ[i]) cuts it along the modular triangle, and "the classical extended modular tessellation appears as a totally geodesic slice". A search found no paper relating modular flavour symmetry to Bianchi groups or hyperbolic 3-manifolds. Ding, Feruglio and Liu's automorphic framework (arXiv:2010.07952) is restricted to Hermitian symmetric spaces, which ℍ³ is not.

**The del Pezzo series, and why only its first member is the Standard Model.**
- **The series.** Put K_k = (3; 1, …, 1) in ℤ^{k,1}, of norm k − 9. For k = 3, …, 8 the roots orthogonal to K_k form A₂ + A₁, A₄, D₅, E₆, E₇ and E₈, the glue group has order 9 − k, and the vectors of norm 1 with v · K_k = 1 number 6, 10, 16, 27, 56 and 240: the lines on the del Pezzo surfaces of degree 9 − k. The groups are S(U(2) × U(3)), the double cover of U(5), that is (SU(5) × U(1))/ℤ₅ with the 10 at unit charge (the global form of flipped SU(5), not U(5)), (Spin(10) × U(1))/ℤ₄, (E₆ × U(1))/ℤ₃, (E₇ × U(1))/ℤ₂ and E₈ × U(1). Friedman and Morgan (2000) have the series, its member for k = 4 included. Each group is self-dual on ℤ^{k,1}, and it is the only self-dual group of its Lie algebra for k = 3, 6, 7 and 8. For k = 4, U(5) is self-dual too, but only on the positive-definite ℤ⁵; for k = 5, SO(10) × U(1) is self-dual on ℤ⁵ ⊕ ⟨±1⟩, which with the minus sign is ℤ^{5,1} again, with other roots (the script enumerates every global form).
- **A generation is a set of curves.** On the sextic del Pezzo surface, with intersection form minus ours and canonical class K, a rational curve C has C · C + C · K = −2 and degree −K · C = 6Y. The weights of Q, u^c, d^c and L and their conjugates are exactly the vectors of norm 2 − |6Y| with |6Y| ≤ 4: the six lines (Q), three pencils of conics (d^c), two nets of twisted cubics (conj L) and three families of rational quartics (conj u^c). e^c = −K is the anticanonical class, of degree 6 and genus 1. Iqbal, Neitzke and Vafa (arXiv:hep-th/0111068, §3.2) count these classes for their duality with M-theory on T³. The next class, 6Y = 5, is the X boson.
- **What selects k = 3.** Nothing in the lattice except its signature: ℤ^{k,1} is Minkowski space of k + 1 dimensions. k = 3 is the only reducible member, which is why it is the Standard Model and not a grand unified group. The self-duality and the anomaly-free generation of rational curves are not special to it.
- **Families are in other members.** In this surface every natural three is a colour and every natural two an isospin. The series counts families in two ways: 9 − k copies of the lines in E₈ ⊃ E_k × SU(9 − k), three at k = 6 (the (27, 3) of E₆ × SU(3), with three mirror families; Bars and Günaydin, 1980), and k − 4 copies of the 10 in E_k ⊃ SU(5) × SU(k − 4) × U(1), three at k = 7 (Kugo and Yanagida's coset E₇/(SU(5) × SU(3) × U(1)), anomalous as it stands). Three colours and three families sit in different members (a reviewer's computation).

**Three generations: one published count** (`standard_model/n8.py`).
- **The count.** N = 8 supergravity has 56 spin-½ fermions. Remove 8 Goldstinos and 48 remain: the number of quarks and leptons in three generations, with right-handed neutrinos (Gell-Mann, 1983). Under SU(3) × U(1) the 48 match weight for weight, if SU(3) is the diagonal of colour and family, U(1) is electric charge, and every charge is shifted by ±1/6 (Meissner–Nicolai, Phys. Rev. D 91 (2015)). The script reproduces the match.
- **The link to this file.** The shift is not an element of SU(8). Kleinschmidt and Nicolai (Phys. Lett. B 747 (2015)) find it in K(E₁₀). E₁₀ is the algebra whose billiard table is the 9-dimensional pure-ζ universe.
- **Their caveats, and a later paper.** In the 2015 match only colour and electric charge appear, and nothing is chiral. The vacuum has a huge negative cosmological constant, and the authors write that it "may yet turn out to be a mirage". In 2025 Meissner and Nicolai extend the match to SU(3) × SU(2) × U(1) "with correct charges and chiralities", in a quotient of K(E₁₀) (JHEP 08 (2025) 054, arXiv:2503.13155; a literature sweep's reading, which I have not checked).

**Sixteen.** If a certain ℤ₄ built from B − L is gauged, the number of Weyl fermions must be a multiple of 16, which is one generation with a right-handed neutrino (García-Etxebarria–Montero, JHEP 08 (2019) 003). The group behind it is ℤ₁₆, the bordism group Ω₄^{Pin⁺}. In the ninth universe the twist supplies such a ℤ₄ without a choice, through the half-turn S, and there an odd number of generations is anomalous unless further fermions with an odd count are added (section "What is a particle here?", paragraph "The twist's ℤ/4").

**Threes that need an extra structure** (Lean: `lib/core/ConditionalThrees.lean` and `formalisations/conditional-threes.md`).
- **Five, with their arithmetic in Lean.** Each produces three, or a multiple of it, from a structure the Standard Model does not supply. (1) D3-branes at a singularity: a triangle quiver is anomaly-free and conformal exactly when its numbers of arrows satisfy a² + b² + c² = abc, and then 3 divides each (Markov and Hurwitz); with an abelian orbifold ℂ³/ℤ_N, three families on one arrow need N ∣ 3 (Aldazabal, Ibáñez, Quevedo and Uranga). (2) Charges ≡ 1 mod 4 of an anomaly-free U(1) come in multiples of 16 (García-Etxebarria and Montero's ℤ₄); (3) ≡ 1 mod 3, in multiples of 27. (4) A generation with N colours is a spinor of Spin(2N + 4) only for N = 3. (5) Chirality as an exact ℤ₄ built from B − L and hypercharge needs N ≡ 3 mod 4.
- **Others, not formalised** (reviewers' list, not read here): six-dimensional supersymmetry on T²/ℤ₃, whose three fixed points are the three families (Watari and Yanagida, 2002); the heterotic T⁶/ℤ₃ orbifold with Wilson lines on at most two planes (Ibáñez, Kim, Nilles and Quevedo, 1987); 3-3-1 models, where anomaly cancellation needs N_f ≡ 0 mod N_c and asymptotic freedom then leaves 3; intersecting D6-branes with exactly the Standard Model's spectrum, N_gen = N_c (Ibáñez, Marchesano and Rabadán, 2001); an anomaly-free discrete R-symmetry (Evans, Ibe, Kehayias and Yanagida, 2012); the bound N_f ≤ 3 for D3-branes at toric singularities (Krippendorf, Dolan, Maharana and Quevedo, 2010); and N_f = N_c = 3 as the unique minimal solution when a ℤ_N gauge theory from a colour-centre extension replaces the right-handed neutrinos (Wan, Wang and Yau, Phys. Rev. D, 2026).
- **Two threes not to conflate.** The three fixed points of z ↦ ωz on ℂ/ℤ[ω] are ker(1 − ω), the rational 3-torsion of the curve y² + y = x³ (27a3). On the Fermat cubic (27a1) the rational points, which are the three families of hypercharges above, form a different subgroup of order 3, and ker(1 − ω) is not rational there.
- **At level one, eight of the nine Bianchi universes require an even number.** In eight of the nine level-one universes the number of generations is even (section "What is a particle here?"); the ninth, ℚ(√−7), allows an odd number, three included (Lean, for the representations: `LevelOneTwist.twists_complex`). Nothing there selects three unconditionally. If every generation must ring, an odd number there is a multiple of three, and three, the least, is realised by S₄′'s two triplets (section "What is a particle here?"; one generation never ringing is in Lean, the divisibility is a reviewer's proof). So nothing unconditional fixes the number of generations, and at level one eight of the nine universes of this file exclude three. In the ninth, if the twist is gauged, an odd number also needs further fermions with an odd count, right-handed neutrinos for instance (section "What is a particle here?").

**What is anchored, and what is not.** Given the gauge group in its global form S(U(2) × U(3)), the smallest consistent chiral set of fermions on which colour and isospin both act is one generation, with its hypercharges and electric charges, and three is the smallest number of colours that allows it. That rests on consistency and minimality; it is proved in Lean for triplets, doublets and singlets and checked by exhaustive computation for the other representations. This global form is the one with an invariant unimodular form in which the roots have norm 2: its charge lattice is integer Minkowski space ℤ^{3,1}, hypercharge is the characteristic vector K, and a generation is fifteen vectors whose first and third moments vanish. Read as a space of couplings, the integer Lorentz group's quotient of velocity space, a quarter of the Picard universe, has three corners and a cusp; K is the only corner without free fermions and the only bosonic point with a full set of currents, those of su(3) + su(2), and, as at every corner, every duality-invariant potential is stationary there. That reading gets the charges of a generation but not their statistics, and its weak angle is 3/4. If the couplings unify as in the grand unified groups, sin²θ_W = 3/8 at the unification scale; run down to the Z mass with the Standard Model's particles alone it comes out 10% low, so it agrees only with particles beyond the Standard Model's. Not anchored: why this gauge group, since each reading above, Tan's selection by self-duality included, is a dictionary, and the derivations of the ℤ₆ that I know of start from an embedding (unification is what motivates it, as Tong notes, arXiv:1705.01853); the number of generations, which nothing unconditional fixes: eight of the level-one universes of this file require it to be even, and only in the ninth, ℚ(√−7), can three generations form one irreducible twist of the twisting group of least level, there S₄′ = SL(2, ℤ/4) = Γ′₄, the finite modular group of modular flavour symmetry at level 4 (and there, if the twist is gauged, an odd number of generations is anomalous under the ℤ/4 of the half-turn unless further fermions with an odd count are added, right-handed neutrinos for instance); if every generation must ring, an odd number there is a multiple of three, and three, the least, is realised at that level by S₄′'s two triplets and by nothing else, but that every generation must ring is a reading; the weak force's violation of parity, of which that universe gives only a hint (an odd number of massive generations with a congruence twist breaks its reflection); every mass and mixing angle (with couplings constant over space the twist makes the generations degenerate, and at the corner ω of the weak wall triplets give no hierarchy, while the singlets that would give one do not ring); the cosmological constant.
