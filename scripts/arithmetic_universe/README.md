# Arithmetic universes: numerical experiments

These scripts are exploratory numerics. Nothing here is proved in Lean, and nothing in `lib/` depends on them.

They test one physical picture. A uniformly accelerated observer sees a Rindler wedge. Its optical metric is ℝ × H³, on which classical Yang–Mills is conformally invariant. Quotient H³ by a Bianchi group Γ = PSL(2, O_K) and you get an "arithmetic universe". There, a field's ring-down frequencies (its quasinormal modes) are zeros of L-functions. A field's stationary spectrum consists of automorphic forms.

The 2+1 analogue uses SL(2, ℤ)\H². Its Lean counterpart is `lib/core/ModLaxPhillips.lean` (`rh_iff_uniform_decay`).

Requirements: `numpy` and `mpmath`. Run each script from the directory you want its `.npy` output in.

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

**Scope note.** The Lean RH/GRH archive covers RH and Dirichlet L-functions only. The scalar channels are covered by it; every helicity ≥ 1 channel needs GRH for Hecke characters.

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
- **It is not Galois-invariant:** |c(2+i)| = 0.1426 but |c(2−i)| = 1.0290. So it is not a base change from ℚ. Its partner at −μ₁ is the complex conjugate.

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

Every listed form passes four tests:
- invariance under the PSL rotation, which was not imposed;
- the Hecke relation c(π)² − c(π²) = 1 at every prime where c(π²) is resolved;
- multiplicativity over coprime pairs;
- real coefficients.

**Galois conjugation is parity.** The automorphism z → z̄ is the Galois action on the Fourier coefficients (it swaps 𝔭 and 𝔭̄). It is also an orientation-reversing isometry, so it sends a curl eigenform with eigenvalue μ to one with eigenvalue −μ. Suppose a photon mode were Galois-invariant, even up to a twist. Its mirror image would then lie in the same automorphic representation (by strong multiplicity one). That representation's archimedean component, a principal series π(±2, ν), has a single curl sign. So the mirror image would have the same μ, which is impossible for μ ≠ 0. Hence no photon mode is a lift from ℚ. Every Galois pair of photon forms is a helicity doublet ±μ.

The same conclusion follows from base change directly. Lifts from ℚ produce spin-1 forms only at ν = 0, as harmonic forms (weight 2), and H¹ = 0 here.

Scalars have no handedness. A scalar eigenform is either mirror-symmetric (a lift) or comes with its mirror image at the same r. On Picard, r = 12.11527 is the first such degenerate pair. Below it, every scalar form is a lift.

**Counting.** Below 12.5 on Picard there are 6 scalar forms (counting multiplicity) and 6 photon modes per helicity. Below 13 on ℤ[ω] there are 3 of each. This is consistent with both fields following the same Weyl law, one scalar per photon polarisation, with the same cusp correction. The photon spectrum, however, has no lifts, and at low energy lifts are most of the scalar spectrum.

**Gaps.** The photon gap is 8.64120 on Picard and 10.09110 on ℤ[ω]; the scalar gap is 6.62212 on Picard and 7.07200 on ℤ[ω]. The smaller universe (volume 0.1692 against 0.3053) has the larger gaps. Scaling by vol^(−1/3) predicts a photon gap of 10.5 for ℤ[ω].
