# The charge lattice of the Standard Model group is integer Minkowski space

**Lean:** `ChargeLattice.labels_injective`, `ChargeLattice.exists_labels`, `ChargeLattice.six_mink` and the others
listed below (`lib/core/ChargeLattice.lean`):

```lean
structure V where   -- a vector (t; x, y, z) of ℤ⁴
  t : ℤ
  x : ℤ
  y : ℤ
  z : ℤ

def mink (v w : V) : ℤ := v.x * w.x + v.y * w.y + v.z * w.z - v.t * w.t
def K : V := ⟨3, 1, 1, 1⟩      -- hypercharge: 6Y(v) = mink v K
def W : V := ⟨1, 1, 1, 1⟩      -- the weak root
def colA (v : V) : ℤ := mink v ⟨0, 1, -1, 0⟩     -- Dynkin labels of colour
def colB (v : V) : ℤ := mink v ⟨0, 0, 1, -1⟩
def iso (v : V) : ℤ := mink v W                  -- Dynkin label of isospin
def hyp (v : V) : ℤ := mink v K                  -- 6Y
def labels (v : V) : ℤ × ℤ × ℤ × ℤ := (colA v, colB v, iso v, hyp v)

theorem labels_injective : Function.Injective labels
theorem six_dvd_labels (v : V) : 6 ∣ 2 * colA v + 4 * colB v + 3 * iso v + hyp v
theorem exists_labels (a b c q : ℤ) (h : 6 ∣ 2 * a + 4 * b + 3 * c + q) :
    ∃ v : V, labels v = (a, b, c, q)
theorem six_mink (v w : V) :
    6 * mink v w = 2 * (2 * colA v * colA w + colA v * colB w + colB v * colA w + 2 * colB v * colB w)
      + 3 * iso v * iso w - hyp v * hyp w
theorem gram_det : (Matrix.of fun i j => mink (basis i) (basis j)).det = -1
theorem K_characteristic (v : V) : Even (mink v v - mink v K)
theorem roots_perp_K (v : V) : (mink v v = 2 ∧ mink v K = 0) ↔ v ∈ roots
theorem generation_moments (w : V) :
    (generation.map fun v => mink v w).sum = 0 ∧ (generation.map fun v => mink v w ^ 3).sum = 0
theorem fourteen_moments (w : V) :
    (fourteen.map fun v => mink v w).sum = mink K w ∧
      (fourteen.map fun v => mink v w ^ 3).sum = mink K w ^ 3
theorem family {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (z : ℤ) (hz : z = 1 ∨ z = -1)
    (h1 : (m : ℤ) ∣ 1 + n * z) (h2 : (n : ℤ) ∣ 1 + m * z) : m = 2 ∧ n = 3 ∧ z = 1
theorem characteristic_iff (n : V) :
    (∀ v : V, Even (mink v v - mink v n)) ↔ Odd n.t ∧ Odd n.x ∧ Odd n.y ∧ Odd n.z
theorem characteristic_norm (n : V) (ht : Odd n.t) (hx : Odd n.x) (hy : Odd n.y) (hz : Odd n.z) :
    mink n n % 8 = 2
theorem chamber_characteristic (n : V) (h₁ : n.y ≤ n.x) (h₂ : n.z ≤ n.y) (h₃ : 0 ≤ n.z)
    (h₄ : n.x + n.y + n.z ≤ n.t) (hz : Odd n.z) (hN : mink n n = -6) : n = K
```

`roots` is the list of the eight vectors `±(e₁ − e₂)`, `±(e₂ − e₃)`, `±(e₁ − e₃)`, `±(1; 1, 1, 1)`; `generation` is
the fifteen weights of one generation of left-handed fermions, and `fourteen` is the same without the weight of `e^c`:

| field | representation | weights `(t; x, y, z)` | norm | `6Y` |
|---|---|---|---|---|
| `Q` | `(3, 2)` | `(0; 1, 0, 0)`, `(0; 0, 1, 0)`, `(0; 0, 0, 1)`, `(−1; 0, −1, −1)`, `(−1; −1, 0, −1)`, `(−1; −1, −1, 0)` | `1` | `1` |
| `u^c` | `(3̄, 1)` | `(2; 1, 1, 0)`, `(2; 1, 0, 1)`, `(2; 0, 1, 1)` | `−2` | `−4` |
| `d^c` | `(3̄, 1)` | `(−1; −1, 0, 0)`, `(−1; 0, −1, 0)`, `(−1; 0, 0, −1)` | `0` | `2` |
| `L` | `(1, 2)` | `(1; 0, 0, 0)`, `(2; 1, 1, 1)` | `−1` | `−3` |
| `e^c` | `(1, 1)` | `(−3; −1, −1, −1)` | `−6` | `6` |

In words. Write a weight of `SU(3) × SU(2) × U(1)` by its Dynkin labels `a, b` of colour and `c` of isospin and by
`q = 6Y`. The weights of the global form of the Standard Model group, `S(U(2) × U(3)) = (SU(3) × SU(2) × U(1)) / ℤ₆`,
are those with `q ≡ a − b (mod 3)` and `q ≡ c (mod 2)`, which together say `6 ∣ 2a + 4b + 3c + q`. The map `labels` is
a bijection from `ℤ⁴` onto this lattice (`labels_injective`, `six_dvd_labels`, `exists_labels`), and it carries the
Minkowski form to `|colour|² + |isospin|² − 6Y² = (2a² + 2ab + 2b²)/3 + c²/2 − q²/6`, the Weyl-invariant form in which
every root of `SU(3)` and of `SU(2)` has norm `2` (`six_mink`). So the weight lattice of the Standard Model group with
this form is `ℤ^{3,1}`, odd (`odd_vector`) and unimodular (`gram_det`): the lattice of integer special relativity.
Hypercharge is the product with `K = (3; 1, 1, 1)`, timelike of norm `−6` (`K_norm`) and characteristic
(`K_characteristic`); the eight vectors of norm `2` orthogonal to `K` are the roots of `SU(3) × SU(2)`
(`roots_perp_K`); the weak root is characteristic too (`W_characteristic`). The theorems depend on `propext`,
`Classical.choice` and `Quot.sound` only (`lib/check/CheckAll.lean`).

The other printed theorems:

- `ChargeLattice.generation_norms`, `ChargeLattice.generation_hypercharges`, `ChargeLattice.generation_labels`: the
  table above, with each weight's Dynkin labels.
- `ChargeLattice.generation_moments`: for every `w`, the fifteen weights have `∑ v · w = 0` and `∑ (v · w)³ = 0`. A
  weight's charge under an element of the Cartan algebra is its product with a vector `w`, so the first moment is the
  mixed gravitational anomaly of every `U(1)` in the maximal torus and the third is every cubic gauge anomaly
  (`SU(3)³`, `SU(3)² U(1)`, `SU(2)² U(1)`, `U(1)³` and the mixed ones), all at once.
- `ChargeLattice.fourteen_moments` and `ChargeLattice.ec_eq`: the fourteen weights of `Q`, `u^c`, `d^c` and `L`
  have the first and third moments of `K` alone, so `−K`, the weight of `e^c`, is the one weight that completes them.
- `ChargeLattice.vertices`: the simple roots of the integer Lorentz group are `e₁ − e₂`, `e₂ − e₃`, `e₃` and
  `(1; 1, 1, 1)`, with chamber `x ≥ y ≥ z ≥ 0`, `t ≥ x + y + z`; each of `(1; 0, 0, 0)`, `(2; 1, 1, 0)`, `K` and the
  light-like `(1; 1, 0, 0)` is orthogonal to three of them and on the positive side of the fourth, and they are
  weights of `L`, `u^c`, the conjugate of `e^c` and the conjugate of `d^c`; the short simple root `e₃` is a weight of
  `Q`.
- `ChargeLattice.family`: the last step of the classification in the family `S(U(m) × U(n))`, below.
- `ChargeLattice.characteristic_iff`, `ChargeLattice.characteristic_norm`, `ChargeLattice.chamber_characteristic`:
  a vector is characteristic exactly when its four coordinates are odd, and then its norm is `2 (mod 8)`; in the
  chamber, `K` is the only one of norm `−6`. These are the integer steps of the selection argument below.

## The point `K` is selected by its orthogonal lattice

Read a primitive timelike `n` as a point of hyperbolic space, the velocity of an observer, and write `N = −n · n`.
The lattice orthogonal to `n` is positive definite of rank `3` and discriminant `N`, and it is even exactly when `n` is
characteristic (the parity form `v ↦ v · v mod 2` is `v ↦ v · c` for a characteristic `c`; on the orthogonal lattice it
vanishes only if `c ≡ n (mod 2)`, since `ℤ^{3,1}` is odd). A characteristic `n` has `N ≡ 6 (mod 8)`
(`characteristic_norm`). If the vectors of norm `2` orthogonal to `n` span a sublattice of rank `3`, it is the root
lattice `A₃`, `A₂ + A₁` or `A₁ + A₁ + A₁`, of discriminant `4`, `6` or `8`, and that is `N` times the square of its
index. With `N ≡ 6 (mod 8)` only `N = 6`, index `1` and `A₂ + A₁` remain: the orthogonal lattice is the root lattice of
`SU(3) × SU(2)`. Every timelike vector is equivalent under the integer Lorentz group to one in the chamber, and there
the only characteristic vector with `N = 6` is `K` (`chamber_characteristic`). So up to that group `K` is the only
point whose orthogonal lattice is even and spanned by roots. In Lean are the steps in `ℤ`; the parity argument, the
discriminant, the classification of root systems of rank three and Vinberg's reduction to the chamber are not
formalised. `scripts/arithmetic_universe/standard_model/enhanced_symmetry.py` on the branch `arithmetic-universe`
checks the conclusion on the `738` primitive timelike vectors of the chamber with coordinates below `16`.

## The family `S(U(m) × U(n))`

The weights of `S(U(m) × U(n))` are `ℤ^{m+n}` modulo `(1, …, 1)`. A Weyl-invariant symmetric form is
`B(eᵢ, eⱼ) = s₁[i = j] + c` on the first block, `s₂[i = j] + c'` on the second and `z` between them, with `(1, …, 1)` in
its radical: `s₁ + mc + nz = 0` and `s₂ + nc' + mz = 0`. Roots have norms `2s₁` and `2s₂`. The determinant of the form
on the weights is `−z s₁^{m−1} s₂^{n−1}` (the nonzero eigenvalues are `s₁`, `m − 1` times, `s₂`, `n − 1` times, and
`−(m + n)z`, and the cofactor of a form with radical `(1, …, 1)` is their product over `m + n`). With `s₁ = s₂ = 1`
the form is integral if and only if `m ∣ 1 + nz` and `n ∣ 1 + mz`, and unimodular if and only if `z = ±1`; `family`
proves that for `2 ≤ m ≤ n` these leave `(m, n, z) = (2, 3, 1)`. The reduction (the determinant) is not formalised;
`scripts/arithmetic_universe/standard_model/charge_lattice.py` on the branch `arithmetic-universe` computes the forms
for `2 ≤ m ≤ n ≤ 9` exactly.

## Source

- P. Goddard, J. Nuyts and D. Olive, *Gauge theories and magnetic charge*, Nucl. Phys. B 125 (1977), 1: the dual group,
  whose weights are the coweights of the original.
- The global form of the Standard Model group and its `ℤ₆`: for instance D. Tong, *Line operators in the Standard
  Model*, JHEP 07 (2017) 104.
- E. B. Vinberg, the reflection group of the lattice `I_{3,1}` (1972); its Coxeter diagram `[3, 4, 4]`.
- R. Friedman and J. W. Morgan, *Exceptional groups and del Pezzo surfaces*, arXiv:math/0009155 (2000), §§1–2: the
  lattice of the maximal torus of `(SL₃ × SL₂) ×_{ℤ/6} ℂ*`, the complexification of `S(U(2) × U(3))`, is `H²` of the
  del Pezzo surface of degree `6`, a unimodular lattice of signature `(1, 3)`, with the canonical class as its central
  direction; and the series `E_r ×_{ℤ/(9−r)} ℂ*` for the other del Pezzo surfaces, whose member for `r = 4` is the
  double cover of `GL₅`. They do not mention the Standard Model. A reviewer read the paper; it was not read for this
  file.
- W. Tan, Zenodo, 22 October 2026, doi:10.5281/zenodo.23578556, not refereed: the self-duality of `S(U(2) × U(3))`
  with the form `|colour|² + |isospin|² − 6Y²`, odd and unimodular of signature `(3, 1)`, and that it is the only
  self-dual group among the quotients by subgroups of `ℤ₆` and among the `S(U(m) × U(n))`, `m, n ≥ 2`. A reviewer read
  it. An odd indefinite unimodular lattice is determined by its signature, so this is `ℤ^{3,1}`; the record does not
  say so.
- That a canonical class is characteristic is Wu's formula. The counts of rational curve classes of each degree on
  that surface are in A. Iqbal, A. Neitzke and C. Vafa, *A mysterious duality*, arXiv:hep-th/0111068, §3.2.
- New here, as far as the reviewers found: the Standard Model readings, that is, the weights of one generation as
  vectors of `ℤ^{3,1}`, hypercharge as that characteristic vector, the moments, the weights at the vertices of the
  chamber, and the selection of `K` by its orthogonal lattice.

No paper here uses these results; they are formalised for their own sake.

## How the Lean statement differs

- **The lattice is given by its congruence.** That the weights of `S(U(2) × U(3))` are the solutions of
  `6 ∣ 2a + 4b + 3c + q` is the definition of the group's characters in these coordinates; Lie groups are not
  formalised here.
- **The anomalies are moments.** That the vanishing of the moments is the cancellation of the anomalies is the
  standard reduction to the maximal torus, not formalised; as in `HyperchargeFermat`, the conditions are identities
  on the charges. Witten's global anomaly is not among them.
- **The eight other global forms** of the Lie algebra, and the absence of an invariant unimodular form on their
  weights with roots of norm `2`, are computed in the script, not formalised.
- **The family** is formalised from the divisibility conditions on.
- **The integer Lorentz group** is used only through its simple roots: that it is the Coxeter group `[3, 4, 4]` with
  these roots, and that the four vectors are the vertices of its chamber, is Vinberg's computation, not formalised.

## How it was done

The bijection is linear algebra over `ℤ`: `omega` for injectivity, and an explicit preimage for surjectivity. The
form identity and the moments are `ring` after the definitions are unfolded. `roots_perp_K` bounds the coordinates
of a vector of norm `2` orthogonal to `K` by `1` (Cauchy–Schwarz, `nlinarith`) and checks the `81` cases by `decide`;
the tables and `vertices` are `decide`.

## What is not here

A reason for the gauge group to be self-dual, or for the charge lattice to be the lattice of special relativity; three
generations; any coupling.
