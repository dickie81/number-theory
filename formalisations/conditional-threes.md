# Threes that need an extra structure

**Lean:** `ConditionalThrees.markov_three_dvd`, `ConditionalThrees.conformal_iff`, `ConditionalThrees.sixteen` and the
others listed below (`lib/core/ConditionalThrees.lean`):

```lean
theorem markov_three_dvd (a b c : ℤ) (h : a ^ 2 + b ^ 2 + c ^ 2 = a * b * c) : 3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c

theorem anomalyFree_iff {a b c : ℚ} (hb : b ≠ 0) (n₁ n₂ n₃ : ℚ) :
    (a * n₂ - c * n₃ = 0 ∧ b * n₃ - a * n₁ = 0 ∧ c * n₁ - b * n₂ = 0) ↔
      ∃ t : ℚ, n₁ = b * t ∧ n₂ = c * t ∧ n₃ = a * t

def nsvz₁ (a c n₁ n₂ n₃ r_a r_c : ℚ) : ℚ := 2 * n₁ + a * n₂ * (r_a - 1) + c * n₃ * (r_c - 1)
-- nsvz₂, nsvz₃ likewise for the nodes U(n₂), U(n₃)

theorem conformal_iff {a b c t : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ht : t ≠ 0) :
    (∃ r_a r_b r_c : ℚ, r_a + r_b + r_c = 2 ∧ nsvz₁ a c (b * t) (c * t) (a * t) r_a r_c = 0 ∧
        nsvz₂ a b (b * t) (c * t) (a * t) r_a r_b = 0 ∧ nsvz₃ b c (b * t) (c * t) (a * t) r_b r_c = 0) ↔
      a ^ 2 + b ^ 2 + c ^ 2 = a * b * c

theorem orbifold_three {N j : ℕ} (h : N ∣ 3 * j) (hc : Nat.Coprime j N) : N ∣ 3

theorem sixteen (l : List ℤ) (h : ∀ q ∈ l, q % 4 = 1) (h₁ : l.sum = 0) (h₃ : (l.map (· ^ 3)).sum = 0) :
    16 ∣ l.length

theorem twentySeven (l : List ℤ) (h : ∀ q ∈ l, q % 3 = 1) (h₁ : l.sum = 0) (h₃ : (l.map (· ^ 3)).sum = 0) :
    27 ∣ l.length

theorem spinor_colours (N : ℕ) : 2 ^ (N + 1) = 4 * (N + 1) ↔ N = 3

theorem mod_four_colours (N : ZMod 4) :
    (∃ a b : ZMod 4, a + b = 1 ∧ -a - b * (N + 1) = 1 ∧ -a + b * (N - 1) = 1 ∧ -a * N - b * N = 1 ∧
        a * N + 2 * b * N = 1 ∧ a * N = 1) ↔ N = 3
```

In words. Several published arguments produce the number three, or a multiple of it, for the Standard Model. Each
needs a structure that the Standard Model does not supply by itself. This file proves the arithmetic of five of them,
so that each can be quoted with its condition. It proves nothing about whether the structures are present in nature,
and none of them selects three generations without one. The theorems depend on `propext`, `Classical.choice` and
`Quot.sound` only (`lib/check/CheckAll.lean`).

1. **D3-branes at a singularity.** The gauge theory on D3-branes at a singularity of a Calabi–Yau threefold is a quiver;
   a family of chiral fields is an arrow. For a triangle quiver `U(n₁) × U(n₂) × U(n₃)` with `a`, `b`, `c` arrows
   `1 → 2`, `2 → 3`, `3 → 1`, the cubic `SU(nᵢ)` anomalies vanish exactly when the ranks are proportional to `(b, c, a)`
   (`anomalyFree_iff`). With a cubic superpotential the R-charges of the three kinds of arrow add to `2`, and the
   numerator of the NSVZ beta function of a node is `2nᵢ` plus, for each arrow at it, the rank at the other end times
   `r − 1`. All three vanish for some such R-charges exactly when `a² + b² + c² = abc` (`conformal_iff`), and every
   integer solution has all three entries divisible by `3` (`markov_three_dvd`): the positive ones are three times the
   Markov triples, `(3, 3, 3)`, `(3, 3, 6)`, `(3, 6, 15)`, … (`markov_examples`). `(3, 3, 3)` is `ℂ³/ℤ₃`, three
   families between each pair of nodes. Separately, for an abelian orbifold `ℂ³/ℤ_N` three families on one arrow need
   the twist to be `(j, j, j)/N`, and it lies in `SU(3)` only if `N ∣ 3j`, so `N ∣ 3` when `gcd(j, N) = 1`
   (`orbifold_three`).
2. **Sixteen.** If integers `q₁, …, q_n`, all `≡ 1 (mod 4)`, have `∑ q = ∑ q³ = 0`, then `16 ∣ n` (`sixteen`). Writing
   `q = 4k + 1`, the first sum gives `n = −4K` with `K = ∑ k`, the second `K = −6 ∑ k² − 8 ∑ k³`, and `∑ k² ≡ K (mod 2)`
   makes `K ≡ 0 (mod 4)`. Ten `1`s, five `−3`s and one `5` attain it (`sixteen_attained`): these are the charges
   `X = 5(B − L) − 4Y` of the sixteen left-handed fields of one generation with a right-handed neutrino. With values in
   `{1, −3, 5}`, taken `x`, `y`, `z` times, the two sums force `(x, y, z) = (10, 5, 1) z` (`sixteen_unique`).
3. **Twenty-seven.** If all `qᵢ ≡ 1 (mod 3)` and `∑ q = ∑ q³ = 0`, then `27 ∣ n` (`twentySeven`), by the same
   computation with `q = 3k + 1`.
4. **Colours as a spinor.** One generation with `N` colours and a right-handed neutrino has `4(N + 1)` Weyl fermions;
   a chiral spinor of `Spin(2N + 4)`, the group in which colour and isospin unify as `SO(2N) × SO(4)`, has `2^{N+1}`
   components. They agree only for `N = 3` (`spinor_colours`).
5. **Chirality as an exact `ℤ₄`.** In the same template, with `N(B − L) = 1, −1, −1, −N, N, N` and
   `y = 1, −(N + 1), N − 1, −N, 2N, 0` on `Q, u^c, d^c, L, e^c, ν^c`, there are `a, b` with `a · N(B − L) + b · y ≡ 1
   (mod 4)` on all six fields exactly when `N ≡ 3 (mod 4)` (`mod_four_colours`). Then `exp(iπX/2)` multiplies every
   left-handed field by `i`; for `N = 3`, `X ≡ 3 · N(B − L) + 2y ≡ 5(B − L) − 4Y (mod 4)`.

What each needs, and what it does not give:

| | structure assumed | what it gives | what it does not give |
|---|---|---|---|
| 1 | D3-branes at a singularity; a three-node conformal quiver, or an abelian orbifold | multiples of `3` arrows; `ℤ₃` among abelian twists | why branes at a singularity; the ranks `(3, 2, 1)`. The one coupling of the minimal `ℂ³/ℤ₃` model, `sin²θ_W = 3/14` at the string scale, runs to the measured value only with a left–right scale near `1 TeV`, which searches for right-handed `W` bosons exclude if `g_R = g_L` (one-loop estimate) |
| 2 | an anomaly-free `U(1)` with all charges `≡ 1 (mod 4)`, which is exact `B − L` | `16` fermions per generation | anything about the number of generations, which the condition does not see |
| 3 | the same with charges `≡ 1 (mod 3)` | `27 ∣ n` | likewise |
| 4 | that one generation is a spinor | three colours | why a spinor |
| 5 | that chirality be an exact `ℤ₄` built from `B − L` and hypercharge | `N ≡ 3 (mod 4)` | `3` rather than `7` |

Other published threes, each with its own condition, are not formalised here. Reviewers for this file listed them;
they were not read for it:

- six-dimensional supersymmetry on `T²/ℤ₃`, whose three fixed points, `ker(1 − ω)` on `ℂ/ℤ[ω]`, are taken as the three
  families (T. Watari and T. Yanagida, Phys. Lett. B 532 (2002) 252);
- the heterotic orbifold `T⁶/ℤ₃` with Wilson lines on at most two of its three planes, where every sector is triply
  degenerate (L. E. Ibáñez, J. E. Kim, H. P. Nilles and F. Quevedo, Phys. Lett. B 191 (1987) 282);
- `3-3-1` models, in which anomaly cancellation needs the number of families to be a multiple of the number of
  colours and asymptotic freedom then leaves `3` (P. H. Frampton, Phys. Rev. Lett. 69 (1992) 2889; F. Pisano and
  V. Pleitez, Phys. Rev. D 46 (1992) 410);
- intersecting D6-branes with exactly the Standard Model's spectrum, where the tadpole conditions give
  `N_gen = N_c` (L. E. Ibáñez, F. Marchesano and R. Rabadán, JHEP 11 (2001) 002);
- an anomaly-free discrete R-symmetry with a minimal unified embedding (J. L. Evans, M. Ibe, J. Kehayias and
  T. T. Yanagida, Phys. Rev. Lett. 109 (2012) 181801);
- the bound `N_f ≤ 3` for D3-branes at toric singularities, which `ℂ³/ℤ₃` attains (S. Krippendorf, M. J. Dolan,
  A. Maharana and F. Quevedo, JHEP 06 (2010) 092);
- `N_f = N_c = 3` as the unique minimal solution when a `ℤ_N` gauge theory built from an extension by the centre of
  colour replaces the right-handed neutrinos (Wan, Wang and Yau, accepted in Phys. Rev. D, 2026, arXiv:2605.26202).

The three fixed points of `z ↦ ωz` on `ℂ/ℤ[ω]` are the rational `3`-torsion of the curve `y² + y = x³` (Cremona
`27a3`). On the Fermat cubic (`27a1`), whose three rational points give the three families of hypercharges in
`formalisations/hypercharge-fermat.md`, the rational points of order dividing `3` form a different subgroup.

## Source

- G. Aldazabal, L. E. Ibáñez, F. Quevedo and A. M. Uranga, *D-branes at singularities: a bottom-up approach to the
  string embedding of the Standard Model*, JHEP 08 (2000) 002, arXiv:hep-th/0005067: among abelian orbifold twists,
  only `ℤ₃` gives three quark–lepton families.
- B. Feng, A. Hanany, Y.-H. He and A. Iqbal, *Quiver theories, soliton spectra and Picard–Lefschetz
  transformations*, JHEP 02 (2003) 056, arXiv:hep-th/0206152, eqs. (6.3)–(6.4): the equation `a² + b² + c² = abc` for
  the quivers of `ℂ³/ℤ₃` from monodromy, and its divisibility by `3`.
- A. Markov, *Sur les formes quadratiques binaires indéfinies*, Math. Ann. 17 (1880); A. Hurwitz, *Über eine Aufgabe
  der unbestimmten Analysis*, Arch. Math. Phys. (3) 11 (1907): the equation and its solutions (cited from secondary
  sources; not read).
- I. García-Etxebarria and M. Montero, *Dai–Freed anomalies in particle physics*, JHEP 08 (2019) 003,
  arXiv:1808.00009, Sec. 4.3, eqs. (4.15)–(4.16): the `ℤ₁₆` anomaly of the `ℤ₄` of `X = 5(B − L) − 4Y`, and the lemma
  of `sixteen` in their argument.
- The derivation of `conformal_iff` from the NSVZ numerators, and items 3 to 5, were checked for this file; the
  general-`N` statement of item 5 was not found in the literature, and the search was not exhaustive.

No paper here uses these results; they are formalised for their own sake.

## How the Lean statement differs

- **Physics as hypotheses.** The anomalies, the NSVZ numerators and the charges are written as the polynomial
  identities they reduce to; quivers, beta functions and bordism are not formalised. In particular `sixteen` assumes a
  whole anomaly-free `U(1)`, whereas García-Etxebarria and Montero need only its `ℤ₄`; the lemma is the elementary part
  of their argument.
- **`conformal_iff` takes the anomaly-free ranks.** The ranks enter as `(b t, c t, a t)`, which `anomalyFree_iff`
  shows is no loss when `b ≠ 0`.
- **Item 5 is about the charges only.** The statement is that a combination of `N(B − L)` and `y` is `≡ 1 (mod 4)` on
  all six fields. That the corresponding element of the gauge group times `U(1)_{B−L}` then multiplies every
  left-handed field by `i` is the reading, not formalised.

## How it was done

`markov_three_dvd` casts the equation to `ZMod 3` and checks the `27` cases by `decide`. `conformal_iff` eliminates
`t` and solves for the R-charges, `r_a = 2a/(bc)` and its permutations, by `linear_combination` and `field_simp`.
`sixteen` and `twentySeven` carry `∑ k`, `∑ k²`, `∑ k³` through an induction on the list and finish with `omega`;
`spinor_colours` checks `N ≤ 3` by cases and bounds `4(N + 1) < 2^{N+1}` for `N ≥ 4` by induction; `mod_four_colours`
and `sixteen_attained` are `decide`.

## What is not here

Any reason for the structures: branes at a singularity, an exact `B − L`, a spinor, an exact `ℤ₄`. A derivation of
three generations.
