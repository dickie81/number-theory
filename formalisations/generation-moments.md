# A generation of fermions as the divisors of a squarefree number: anomalies are Möbius moments

**Lean:** `GenerationMoments.sum_divisors_moebius_mul_prod`, `GenerationMoments.generation_hypercharges`,
`GenerationMoments.generation_moment_eq_zero` and the others listed below (`lib/core/GenerationMoments.lean`):

```lean
theorem sum_powerset_neg_one_pow_card_mul_prod_sum (y : κ → ι → R) (s : Finset ι) :
    ∀ I : Finset κ, #I < #s → ∑ t ∈ s.powerset, (-1 : R) ^ #t * ∏ i ∈ I, ∑ j ∈ t, y i j = 0

theorem sum_divisors_moebius_mul_prod {n : ℕ} (hn : Squarefree n) (y : κ → ℕ → R) (I : Finset κ)
    (h : #I < #n.primeFactors) :
    ∑ d ∈ n.divisors, (μ d : R) * ∏ i ∈ I, ∑ p ∈ d.primeFactors, y i p = 0

def hypercharge (t : Finset (Fin 5)) : ℤ := ∑ j ∈ t, if j.val < 2 then 3 else -2

def leftHanded : Finset (Finset (Fin 5)) := (Finset.univ : Finset (Fin 5)).powerset.filter fun t => Even #t

theorem generation_moment_eq_zero {k : ℕ} (hk : k < 5) :
    ∑ t ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℤ) ^ #t * hypercharge t ^ k = 0

theorem generation_hypercharges :
    leftHanded.val.map hypercharge = {0, 6, 1, 1, 1, 1, 1, 1, -4, -4, -4, 2, 2, 2, -3, -3}
```

`R` is any commutative ring, `μ` is Mathlib's Möbius function, and `#` is the number of elements.

In words. Call a function on the divisors of `n` additive when it is `d ↦ Σ_{p ∣ d} y(p)` for some weights `y` on the
primes. For a squarefree `n` with more than `k` prime factors, the Möbius moment `Σ_{d ∣ n} μ(d) f₁(d) ⋯ f_k(d)` of
any `k` additive functions is `0`. The reason is inclusion–exclusion: for a completely multiplicative `χ`,
`Σ_{d ∣ n} μ(d) χ(d) = ∏_{p ∣ n} (1 − χ(p))`, and each factor vanishes to first order at `χ = 1`, so the product
vanishes to the order of the number of primes. The theorems depend on `propext`, `Classical.choice` and
`Quot.sound` only (`lib/check/CheckAll.lean`).

It is here for one application. One generation of the Standard Model's fermions, with antiparticles and a
right-handed neutrino, is the exterior algebra of `ℂ⁵ = ℂ² ⊕ ℂ³`, isospin and colour. A basis state is a set of the
five labels, so a divisor of a squarefree number with five prime factors. In this dictionary the chirality is
`μ(d)`, every charge of the Cartan torus of the gauge group is additive, the antiparticle of `d` is `n/d`, and a
perturbative anomaly in `3 + 1` dimensions is a Möbius moment of degree `1` or `3`. So every such anomaly cancels,
because `3 < 5`.

The other printed theorems: `GenerationMoments.generation_fifth_moment`, the signed fifth moment of the
hypercharge is `8640`, the first that does not vanish; `GenerationMoments.generation_anomalies`, over the sixteen
left-handed fields the hypercharges sum to `0`, their cubes to `0` and their fifth powers to `4320`;
`GenerationMoments.gaugeAnomalyFree_generation`, the charges `(q, u, d, l, e) = (1, −4, 2, −3, 6)` read off
`generation_hypercharges` cancel the three gauge anomalies of [hypercharge-fermat.md](hypercharge-fermat.md), where
they are shown to be the only rational ones with `q = 1`, up to exchanging `u` and `d`; and `GenerationMoments.three_labels_cubic_moment`, with three
labels the cubic moment of the counting function is `−6`, so three labels are too few.

And three on the electric charge. With `T₃ = ±1/2` on the two isospin labels, also additive:
`GenerationMoments.charge_eq`, the electric charge is `Q = T₃ + Y/6` on every state;
`GenerationMoments.generation_charges`, the sixteen left-handed states have the Standard Model's electric charges
(`0, 1, ⅔, −⅓, −⅔, ⅓, 0, −1`, the quarks three times each); and `GenerationMoments.weak_mixing`,
`Σ T₃² / Σ Q² = 3/8` over them. That ratio is the value of `sin²θ_W` at a scale where the three gauge couplings are
equal; the Lean states the ratio, not that reading.

## Why five

With `r` labels the left-handed half is chiral, that is, not carried to itself by `d ↦ n/d`, exactly when `r` is odd,
because that map multiplies `μ` by `(−1)^r`. Every cubic moment vanishes for all weights exactly when `r > 3`
(`sum_powerset_neg_one_pow_card_mul_prod_sum`; `three_labels_cubic_moment` for `r = 3`). The smallest `r` with both
is `5`. This is the familiar statement that `Spin(10)` is the smallest orthogonal group with complex spinors and no
cubic invariant. The parity statement is not formalised.

## Source

- H. Georgi and S. L. Glashow, *Unity of all elementary-particle forces*, Phys. Rev. Lett. 32 (1974): the `SU(5)`
  representation `5̄ ⊕ 10`.
- J. Baez and J. Huerta, *The algebra of grand unified theories*, Bull. Amer. Math. Soc. 47 (2010), §3.1: one
  generation with antiparticles as `Λℂ⁵`, each particle named by a five-bit code, with hypercharge `1` on an isospin
  bit and `−2/3` on a colour bit (here `3` and `−2`), and the left-handed particles in the even grades.
- D. Spector, *Supersymmetry and the Möbius inversion function*, Commun. Math. Phys. 127 (1990): the Möbius
  function as `(−1)^F` for a gas of fermions labelled by the primes.
- H. Georgi, H. R. Quinn and S. Weinberg, *Hierarchy of interactions in unified gauge theories*, Phys. Rev. Lett. 33
  (1974): `sin²θ_W = 3/8` when the couplings are equal.

The vanishing of the moments is elementary and has no single source. No paper here uses these results; they are
formalised for their own sake.

## How the Lean statement differs

- **Sets and divisors.** The moment identity is proved for subsets of a finite set and transferred to the divisors
  of a squarefree `n` by `d ↦ d.primeFactors`. The generation is stated on subsets of `Fin 5`, with labels `0, 1`
  for isospin and `2, 3, 4` for colour, and not on the divisors of a chosen number: which five primes carry the
  labels is arbitrary.
- **Only the dictionary is formalised.** That anomalies of a gauge theory are these moments, and that the fermions
  of the Standard Model are these states, is physics and is not in the Lean. `generation_hypercharges` checks the
  one thing that can be checked: the sixteen charges that come out are the Standard Model's.
- **Hypercharge only.** The general theorem covers every additive charge, so every element of the Cartan torus;
  the concrete statements are for the hypercharge.
- **Units.** Hypercharge is in units of the quark doublet's, so that the charges are integers.
- **Squarefree `n`.** The divisor form assumes `n` squarefree for convenience. The Möbius function vanishes on the
  other divisors, so the identity holds for every `n ≠ 0` with more than `k` prime factors.

## How it was done

- **The moment identity** is an induction on the set `s`. Removing an element `a`, the subsets containing `a`
  contribute `−(−1)^{|t|} ∏_{i ∈ I} (y i a + Σ_{j ∈ t} y i j)`; Mathlib's `Finset.prod_add` expands the product over the
  subsets `J ⊆ I` on which the first term is taken, the term `J = ∅` cancels the subsets not containing `a`, and the
  others vanish by the induction hypothesis for `I \ J`, which has fewer elements than `I`.
- **The divisors** of a squarefree `n` correspond to the subsets of its prime factors by Mathlib's
  `Nat.prod_primeFactors_of_squarefree` and `Nat.primeFactors_prod`, and `μ(d) = (−1)^{ω(d)}` there.
- **The generation** is `decide` on the `32` subsets of `Fin 5`.

## What is not here

The representation theory: the action of `SU(5)` or of `Spin(10)` on the exterior algebra, the non-abelian
anomalies as statements about that action, and Witten's global anomaly. The statement that chirality needs an odd
number of labels. That the couplings do become equal, and the running of the mixing angle down to the energies where
it is measured. Other dimensions, where the anomaly has another degree.
