# The Paley graph: Gauss sums as eigenvalues, and a spectral gap

**Lean:** `PaleyGap.re_inner_adj_le`, `PaleyGap.norm_adj_le`, `PaleyGap.re_inner_lap_ge`, `PaleyGap.adj_charVec`,
`PaleyGap.spectrum_adjMatrix` and the others listed below (`lib/core/PaleyGap.lean`):

```lean
theorem re_inner_adj_le (hp : p % 4 = 1) {f : EuclideanSpace ℂ (ZMod p)} (hf : ∑ x, f x = 0) :
    (⟪adj p f, f⟫_ℂ).re ≤ (√p - 1) / 2 * ‖f‖ ^ 2

theorem norm_adj_le (hp : p % 4 = 1) {f : EuclideanSpace ℂ (ZMod p)} (hf : ∑ x, f x = 0) :
    ‖adj p f‖ ≤ (√p + 1) / 2 * ‖f‖

theorem re_inner_lap_ge (hp : p % 4 = 1) {f : EuclideanSpace ℂ (ZMod p)} (hf : ∑ x, f x = 0) :
    ((p : ℝ) - √p) / 2 * ‖f‖ ^ 2 ≤ (⟪lap p f, f⟫_ℂ).re

theorem adj_charVec (hp : p % 4 = 1) (a : ZMod p) : adj p (charVec p a) = eig p a • charVec p a

theorem spectrum_adjMatrix (hp : p % 4 = 1) :
    spectrum ℂ ((paley p).adjMatrix ℂ) =
      {((p : ℂ) - 1) / 2, (-1 + ((√p : ℝ) : ℂ)) / 2, (-1 - ((√p : ℝ) : ℂ)) / 2}
```

with `p` a prime (`[Fact p.Prime]`), `paley p` Mathlib's additive Cayley graph `SimpleGraph.addCayley` of `ZMod p` on
the nonzero squares, `adj p` and `lap p` the operators on `ℓ²(ZMod p) = EuclideanSpace ℂ (ZMod p)` of Mathlib's
`SimpleGraph.adjMatrix` and `SimpleGraph.lapMatrix` of that graph, `charVec p a` the additive character
`x ↦ e(ax/p)` (Mathlib's `ZMod.stdAddChar`), and `eig p a` the number `(p − 1)/2` at `a = 0` and `(−1 + χ(a)g)/2` off
it, where `χ` is the quadratic character and `g = Σ_t χ(t)e(t/p)` the Gauss sum (Mathlib's `gaussSum`).

In words: for `p ≡ 1 mod 4` the Paley graph is `(p − 1)/2`-regular, its eigenvectors are the additive characters and
its eigenvalues are `(p − 1)/2` and `(−1 ± √p)/2`, each of the last two at `(p − 1)/2` of the characters. On the
functions of mean zero, `re⟨Af, f⟩` lies between `−((√p + 1)/2)‖f‖²` and `((√p − 1)/2)‖f‖²`, `‖Af‖` is at most
`((√p + 1)/2)‖f‖`, and the Laplacian `L = (p − 1)/2 − A`, which kills the constants, has `re⟨Lf, f⟩ ≥ Δ‖f‖²` with the
gap `Δ = (p − √p)/2 > 0`. So the kernel of `L` is the constants and the graph is connected. The theorems hold with no
hypothesis beyond `p` prime and `p % 4 = 1`, and depend on `propext`, `Classical.choice` and `Quot.sound` only
(`lib/check/CheckAll.lean`).

The other printed theorems: the graph (`PaleyGap.mem_squares`, `PaleyGap.paley_adj`: `x ~ y` if and only if
`χ(y − x) = 1`; `PaleyGap.isRegular`); the Jacobsthal matrix `Q_{xy} = χ(y − x)` (`PaleyGap.two_smul_adjMatrix`,
`2A = J − I + Q`; `PaleyGap.jacobsthal_mul_self`, `Q² = pI − J`; `PaleyGap.chi_corr`, the autocorrelation of `χ`
behind it; `PaleyGap.norm_jac`, `‖Qf‖ = √p‖f‖` on mean-zero `f`); the eigenvalues (`PaleyGap.gauss_sq`, `g² = p`;
`PaleyGap.gauss_eq_sqrt`, `g = ±√p`; `PaleyGap.eig_of_ne_zero`, `PaleyGap.card_eig`; `PaleyGap.inner_charVec`, the
characters are orthogonal); the gap (`PaleyGap.neg_le_re_inner_adj`, `PaleyGap.adj_apply`, `PaleyGap.lap_eq`,
`PaleyGap.lap_const`, `PaleyGap.gap_pos`, `PaleyGap.lap_eq_zero_iff`, `PaleyGap.connected`).

## Why it is arithmetic

The gap is `|g| = √p`: square-root cancellation in the character sum `g`. Up to sign the numbers `χ(a)g`, `a ≠ 0`, are
the eigenvalues of Frobenius on the first cohomology of the Artin–Schreier curve `y^p − y = x²`, of genus `(p − 1)/2`,
so `|g| = √p` is the Riemann hypothesis for that curve: the simplest case of Weil's theorem, and one where the proof is
a short computation (here Mathlib's `gaussSum_sq` and the Jacobi sum `J(χ, χ) = −χ(−1)`,
`jacobiSum_nontrivial_inv`). The graph's nontrivial eigenvalue is `λ_a = −(1 + ω_a)/2`, with `ω_a = −χ(a)g` the
Frobenius eigenvalue.

## Source

- R. E. A. C. Paley, *On orthogonal matrices*, J. Math. Phys. 12 (1933), 311–320: the matrix `Q` and the identity
  `Q² = pI − J`, for Hadamard matrices.
- The spectrum of the Paley graph, a strongly regular graph with parameters `(p, (p − 1)/2, (p − 5)/4, (p − 1)/4)`, is
  classical; see C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer (2001), on strongly regular graphs.
- C. F. Gauss, *Summatio quarumdam serierum singularium* (1811), for the Gauss sum and its sign; A. Weil, *Sur les
  courbes algébriques et les variétés qui s'en déduisent*, Hermann (1948), for the Riemann hypothesis for curves.

No paper here uses these results; they are formalised for their own sake.

## How the Lean statement differs

- **Primes only.** The Paley graph exists over every finite field with `q ≡ 1 mod 4` elements; here `q = p` is prime
  and the field is `ZMod p`.
- **The sign of `g` is left open.** The eigenvalues are stated through `g`, with `g = √p` or `g = −√p`
  (`PaleyGap.gauss_eq_sqrt`). Gauss's theorem `g = +√p` would say that `(−1 + √p)/2` is the eigenvalue at the nonzero
  squares; it is not proved, and nothing needs it: both multiplicities are `(p − 1)/2` either way
  (`PaleyGap.card_eig`).
- **The gap as inequalities.** The spectral gap is stated for every mean-zero `f` in `ℓ²`, with Mathlib's inner
  product and norm on `EuclideanSpace`, and the spectrum separately for Mathlib's `adjMatrix`.
- **Connectedness** is deduced from the gap. It also follows from `1` being a square (`x ~ x + 1`); the deduction is
  there to show the gap at work.

## How it was done

- **No Fourier analysis for the gap.** With `Q_{xy} = χ(y − x)` and `J` the all-ones matrix, the adjacency matrix is
  `(J − I + Q)/2` (`χ(t) = ±1` off `0`, and `χ(−1) = 1` makes the relation symmetric). `Q² = pI − J` is the
  autocorrelation `Σ_t χ(t)χ(c − t) = −1` for `c ≠ 0`, which the substitution `t = cs` turns into Mathlib's Jacobi
  sum. `Q` is Hermitian, so on mean-zero `f`, where `Jf = 0`, `‖Qf‖² = ⟨Q²f, f⟩ = p‖f‖²`; with `2Af = Qf − f` and
  Cauchy–Schwarz this gives both bounds. No Parseval identity is used.
- **The eigenvectors.** `Qψ_a = χ(a)g·ψ_a` is Mathlib's `gaussSum_mulShift` (and `Σ_t χ(t) = 0` at `a = 0`), and
  `Σ_x ψ_a(x)` is `p` or `0`; `g² = χ(−1)p` is `gaussSum_sq`, and `ḡ = g` is `star_gaussSum_eq` with
  `mul_gaussSum_inv_eq_gaussSum`.
- **The whole spectrum.** An eigenvector `v` with eigenvalue `μ` has `2μΣv = (p − 1)Σv`, since the columns of `Q` sum
  to `0`; so `μ = (p − 1)/2`, or `Σv = 0`, and then `Qv = (2μ + 1)v` and `Q²v = pv` give `(2μ + 1)² = p`. The three
  values occur, at `ψ_0` and at a square and a nonsquare frequency.
- **Regularity and the multiplicities.** The degree is `(p − 1)/2` from `2A1 = (p − 1)1`; the nonzero squares are the
  neighbours of `0`, so there are `(p − 1)/2` of them, and `λ_a = (−1 + g)/2` exactly at those, `(−1 − g)/2` exactly
  at the nonsquares.
- **The instance.** With `[Fact p.Prime]`, `−x` in `ZMod p` elaborates through Mathlib's instance "a simple nilpotent
  additive group is commutative", on which `rw` and `ring` fail; the module erases it, as `QuadSplit` does.

## What is not here

Prime powers `q`; Gauss's sign `g = +√p`; the strongly regular parameters as such (they follow from
`A² = (p − 1)/4·(J + I) − A`, which is not stated). The comparison with the Ramanujan bound `2√(d − 1)`,
`d = (p − 1)/2`, which `(√p + 1)/2` meets for every `p ≥ 5`, is `PaleyRH.paley_isRamanujan`, and with it the Riemann
hypothesis for the graph's Ihara zeta function: see [ihara-rh.md](ihara-rh.md).
