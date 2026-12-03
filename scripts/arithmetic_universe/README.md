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
