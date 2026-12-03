# The Ihara zeta function: the Ihara–Bass formula, and the Riemann hypothesis for the Paley graph

**Lean:** `IharaZeta.ihara_bass`, `IharaZeta.ihara_bass_regular`, `IharaZeta.satisfiesRH_iff_isRamanujan`,
`PaleyRH.paley_isRamanujan`, `PaleyRH.paley_satisfiesRH` and the others listed below (`lib/core/IharaZeta.lean`,
`lib/core/PaleyRH.lean`):

```lean
def hashimoto : Matrix G.Dart G.Dart R :=
  Matrix.of fun e f => if e.snd = f.fst ∧ f ≠ e.symm then 1 else 0

def zetaInv (u : ℂ) : ℂ := det (1 - u • hashimoto G ℂ)

def IsRamanujan (q : ℕ) : Prop :=
  ∀ μ ∈ spectrum ℂ (G.adjMatrix ℂ), ‖μ‖ ≠ q + 1 → ‖μ‖ ≤ 2 * √q

def SatisfiesRH (q : ℕ) : Prop :=
  ∀ u : ℂ, zetaInv G u = 0 → (q : ℝ)⁻¹ < ‖u‖ → ‖u‖ < 1 → ‖u‖ = (√q)⁻¹

theorem ihara_bass (u : R) (h : Fintype.card V ≤ #G.edgeFinset) :
    det (1 - u • hashimoto G R) =
      (1 - u ^ 2) ^ (#G.edgeFinset - Fintype.card V) *
        det (1 - u • G.adjMatrix R + u ^ 2 • (G.degMatrix R - 1))

theorem ihara_bass_regular {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (u : R) :
    det (1 - u • hashimoto G R) =
      (1 - u ^ 2) ^ (#G.edgeFinset - Fintype.card V) * det (1 - u • G.adjMatrix R + ((q : R) * u ^ 2) • 1)

theorem satisfiesRH_iff_isRamanujan {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) :
    SatisfiesRH G q ↔ IsRamanujan G q

theorem paley_isRamanujan (hp : p % 4 = 1) : IharaZeta.IsRamanujan (PaleyGap.paley p) ((p - 3) / 2)

theorem paley_satisfiesRH (hp : p % 4 = 1) : IharaZeta.SatisfiesRH (PaleyGap.paley p) ((p - 3) / 2)
```

with `G` a simple graph on a finite vertex type `V` (with decidable equality and adjacency), `R` any commutative ring,
`G.Dart` Mathlib's darts (the directed edges), `G.adjMatrix` and `G.degMatrix` Mathlib's adjacency and degree
matrices, `#G.edgeFinset` the number of edges, `p` a prime (`[Fact p.Prime]`) and `PaleyGap.paley p` the Paley graph
on `ZMod p` ([paley-spectral-gap.md](paley-spectral-gap.md)).

In words: the Hashimoto matrix `T` is the non-backtracking walk on the darts, and the Ihara zeta function of `G` is
`ζ_G(u) = 1/det(1 − uT)`. For a graph with `n` vertices and `m ≥ n` edges,
`det(1 − uT) = (1 − u²)^(m − n)·det(1 − uA + u²(D − 1))`, for every `u` in every commutative ring; for a
`(q + 1)`-regular graph, `D − 1 = q`. A `(q + 1)`-regular graph is Ramanujan when every eigenvalue `μ` of `A` with
`|μ| ≠ q + 1` has `|μ| ≤ 2√q`, and its zeta function satisfies the Riemann hypothesis when every pole `u = q^(−s)` in
the critical strip `0 < Re s < 1`, that is every zero of `det(1 − uT)` with `1/q < |u| < 1`, has `Re s = 1/2`, that
is `|u| = q^(−1/2)`. For `q ≥ 1` the two are equivalent, and the Paley graph, `(q + 1)`-regular with
`q = (p − 3)/2`, is Ramanujan; so its zeta function satisfies the Riemann hypothesis. The theorems depend on
`propext`, `Classical.choice` and `Quot.sound` only (`lib/check/CheckAll.lean`).

The other printed theorems: `IharaZeta.ihara_bass_mul`, the formula for every graph in the form
`det(1 − uT)(1 − u²)^n = (1 − u²)^m·det(1 − uA + u²(D − 1))`; `IharaZeta.det_smul_sub_mul_comm`, the homogeneous
Sylvester identity `c^l det(c − XY) = c^k det(c − YX)` for `X` of size `k × l`; `IharaZeta.zetaInv_eq_zero_iff`, the
zeros off `u = ±1` are the roots of `1 − μu + qu²`, `μ` an eigenvalue; `IharaZeta.roots_norm_eq_iff`, for real `μ`
the roots lie on `|u| = q^(−1/2)` if and only if `μ² ≤ 4q`; `IharaZeta.norm_eq_of_isRamanujan`, a Ramanujan graph's
zeros other than `±1, ±1/q` lie on that circle; `IharaZeta.isRamanujan_iff_roots`, Ramanujan as a condition on the
roots; `PaleyRH.sqrt_add_one_le`, `(√p + 1)/2 ≤ 2√((p − 3)/2)`; and `PaleyRH.paley_zeros`, the Paley graph's zeros
other than `±1, ±1/q` on the circle.

## The chain: the Riemann hypothesis for a curve, a spectral gap, the Riemann hypothesis for a graph

1. **The curve.** The Gauss sum `g = Σ_t χ(t)e(t/p)` has `g² = p` (`gauss_sq` in `PaleyGap`), so `|g| = √p`. Up to sign
   the numbers `χ(a)g`, `a ≠ 0`, are the eigenvalues of Frobenius of the Artin–Schreier curve `y^p − y = x²`, and
   `|g| = √p` is the Riemann hypothesis for that curve.
2. **The gap.** The Paley graph's eigenvalues are `(p − 1)/2` and `(−1 + χ(a)g)/2 = (−1 ± √p)/2`
   (`PaleyGap.spectrum_adjMatrix`): the nontrivial ones have absolute value at most `(√p + 1)/2`, and
   `(√p + 1)/2 ≤ 2√q` with `q = (p − 3)/2` (`PaleyRH.sqrt_add_one_le`, squared: `25 + 2√p ≤ 7p`, true for `p ≥ 5`).
   So the graph is Ramanujan (`PaleyRH.paley_isRamanujan`).
3. **The graph.** By the Ihara–Bass formula the zeros of `det(1 − uT)` off `u = ±1` are the roots of
   `1 − μu + qu²`; the trivial eigenvalue `q + 1` gives `u = 1, 1/q`, and a nontrivial `μ` with `μ² ≤ 4q` gives two
   roots on `|u| = q^(−1/2)`. So the Paley graph's zeta function satisfies the Riemann hypothesis
   (`PaleyRH.paley_satisfiesRH`), and every zero other than `±1, ±1/q` lies on the circle (`PaleyRH.paley_zeros`).

## Source

- Y. Ihara, *On discrete subgroups of the two by two projective linear group over p-adic fields*, J. Math. Soc.
  Japan 18 (1966), 219–235: the zeta function and its determinant formula, for the regular graphs that are quotients
  of the tree of `PGL₂` over a `p`-adic field.
- K. Hashimoto, *Zeta functions of finite graphs and representations of p-adic groups*, Adv. Stud. Pure Math. 15
  (1989), 211–280: the edge matrix `T` and `ζ_G(u) = 1/det(1 − uT)`.
- H. Bass, *The Ihara–Selberg zeta function of a tree lattice*, Internat. J. Math. 3 (1992), 717–797: the formula for
  every graph, by the block-matrix argument used here.
- T. Sunada, *L-functions in geometry and some applications*, Lecture Notes in Math. 1201 (1986), 266–284: the
  Riemann hypothesis for the zeta function of a regular graph as the Ramanujan condition.
- A. Lubotzky, R. Phillips and P. Sarnak, *Ramanujan graphs*, Combinatorica 8 (1988), 261–277.
- A. Terras, *Zeta Functions of Graphs: A Stroll through the Garden*, Cambridge University Press (2011): the
  Riemann hypothesis in the form used here, and the proofs of the formula.

No paper here uses these results; they are formalised for their own sake.

## How the Lean statement differs

- **The zeta function is the determinant.** `ζ_G(u)` is Ihara's Euler product over the primitive cycles of `G`;
  here it is defined as `1/det(1 − uT)` (Hashimoto's formula), and the module works with `zetaInv G u = det(1 − uT)`,
  whose zeros are the poles of `ζ_G`. The Euler product is not formalised.
- **The ring.** The Ihara–Bass formula holds over every commutative ring, for every `u`, with `u = ±1` included. The
  zeta function and the Riemann hypothesis are over `ℂ`.
- **Terras's form of the Riemann hypothesis.** `SatisfiesRH G q` speaks of the zeros with `1/q < |u| < 1`, the strip
  `0 < Re s < 1` for `u = q^(−s)`. A Ramanujan graph has the stronger property that every zero other than
  `±1, ±1/q` lies on the circle (`IharaZeta.norm_eq_of_isRamanujan`), and being Ramanujan is equivalent to both roots
  of `1 − μu + qu²` lying on it for every nontrivial eigenvalue `μ` (`IharaZeta.isRamanujan_iff_roots`).
- **`q` is a parameter.** `IsRamanujan G q` and `SatisfiesRH G q` take `q`, and the theorems assume that `G` is
  `(q + 1)`-regular with `q ≥ 1`; for `q = 0`, a perfect matching, there is no strip `1/q < |u| < 1`. The nontrivial
  eigenvalues are those with `|μ| ≠ q + 1`; the eigenvalues are real with `|μ| ≤ q + 1`
  (`IharaZeta.exists_real_of_mem_spectrum`, `IharaZeta.norm_le_of_mem_spectrum`), so these are the ones other than
  `±(q + 1)`.
- **No connectedness.** The equivalence holds for every `(q + 1)`-regular graph; a disconnected one has `q + 1` as a
  repeated eigenvalue, which changes nothing. The Paley graph is connected (`PaleyGap.connected`) but this is not used.
- **The Paley graph's `q`.** Its degree is `(p − 1)/2`, so `q = (p − 3)/2`, and `p ≡ 1 mod 4` makes `p ≥ 5` and
  `q ≥ 1`. Gauss's sign `g = +√p` is not needed.

## How it was done

- **The incidences.** With `S` and `S'` the start and end incidence matrices of the darts (`IharaZeta.startInc`,
  `IharaZeta.termInc`) and `J` the reversal (`IharaZeta.rev`): `T = S'Sᵀ − J`, `SᵀS' = A`, `SᵀS = S'ᵀS' = D`,
  `JS = S'`, `SᵀJ = S'ᵀ` and `J² = 1`, each an entrywise sum over the darts.
- **Bass's factorisation.** `(1 − uT)(1 − uJ) = (1 − u²) − (uS')(Sᵀ − uS'ᵀ)`, which Mathlib's `module` tactic checks
  once the products are expanded. The homogeneous Sylvester identity moves the determinant to the vertices, where
  `(1 − u²) − (Sᵀ − uS'ᵀ)(uS') = 1 − uA + u²(D − 1)`. It is proved with no inverse: `[[1, X], [Y, c]]` times
  `[[c, 0], [−Y, 1]]` is `[[c − XY, X], [0, c]]`, and Mathlib's `det_fromBlocks_one₁₁` gives the first determinant.
- **`det(1 − uJ) = (1 − u²)^m`.** With the dart–edge incidence matrix `B` (`IharaZeta.edgeInc`), `BBᵀ = 1 + J`
  (Mathlib's `dart_edge_eq_iff`) and `BᵀB = 2` (`dart_edge_fiber_card`), so `1 − uJ = (1 + u) − uBBᵀ` and the
  Sylvester identity gives `(1 + u)^m det(1 − uJ) = (1 + u)^(2m)(1 − u)^m`.
- **Cancelling.** Both identities hold in `R[X]` at `u = X`, where `X + 1` is monic and `1 − X² = −(X + 1)(X − 1)` is
  a non-zero-divisor (`Polynomial.Monic.isRegular`), so the powers cancel; evaluation at `u` (`RingHom.map_det`)
  gives the formula over `R`, at `u = ±1` too.
- **The spectrum.** The zeros come from `1 − uA + qu² = u((1 + qu²)/u − A)`. The eigenvalues are real by Mathlib's
  `Matrix.IsHermitian.spectrum_eq_image_range`, and `|μ| ≤ q + 1` by looking at an eigenvector where it is largest.
- **The quadratic.** For real `μ`, a root `u = x + iy` of `1 − μu + qu²` has `y(2qx − μ) = 0` from the imaginary
  part; if `y ≠ 0` then `2qx = μ` and `q|u|² = 1`, and if `y = 0` the root is real and `μ² ≥ 4q`. Conversely
  `|u| = q^(−1/2)` gives `μ = 2q·Re u`, so `μ² ≤ 4q`. When `4q < μ² < (q + 1)²` the root
  `(|μ| + √(μ² − 4q))/(2q)`, with the sign of `μ`, lies strictly between `1/q` and `1`: this is what makes the Riemann
  hypothesis fail for a graph that is not Ramanujan.

## What is not here

The Euler product over prime cycles and its equality with `1/det(1 − uT)`; the zeta functions of irregular graphs and
their Riemann hypothesis; the graph prime number theorem; the Alon–Boppana bound; and the Paley graphs over the fields
with a prime power `q ≡ 1 mod 4` of elements.
