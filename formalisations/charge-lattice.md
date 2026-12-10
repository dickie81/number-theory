# The charge lattice of the Standard Model group is integer Minkowski space

**Lean:** `ChargeLattice.labels_injective`, `ChargeLattice.exists_labels`, `ChargeLattice.six_mink`,
`ChargeLattice.selected` and the others listed below (`lib/core/ChargeLattice.lean`):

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

-- cols a b c d: the 4 × 4 integer matrix with columns the coordinates of a, b, c, d
theorem selection (n w r₁ r₂ r₃ : V) (hodd : Odd n.t ∧ Odd n.x ∧ Odd n.y ∧ Odd n.z) (hn : mink n n < 0)
    (hw : mink n w = 1) (h₁ : mink r₁ r₁ = 2) (h₂ : mink r₂ r₂ = 2) (h₃ : mink r₃ r₃ = 2)
    (o₁ : mink r₁ n = 0) (o₂ : mink r₂ n = 0) (o₃ : mink r₃ n = 0) (hind : (cols r₁ r₂ r₃ n).det ≠ 0) :
    mink n n = -6 ∧ mink r₁ r₂ ^ 2 + mink r₁ r₃ ^ 2 + mink r₂ r₃ ^ 2 = 1
theorem even_perp_iff (n : V) (hp : ∃ w, mink n w = 1) :
    (∀ v, mink v n = 0 → Even (mink v v)) ↔ Odd n.t ∧ Odd n.x ∧ Odd n.y ∧ Odd n.z
theorem reduce (k : ℕ) : ∀ n : V, n.t.natAbs ≤ k → mink n n < 0 →
    ∃ g : V ≃ V, (∀ v w, mink (g v) (g w) = mink v w) ∧
      0 ≤ (g n).x ∧ 0 ≤ (g n).y ∧ 0 ≤ (g n).z ∧ (g n).x + (g n).y + (g n).z ≤ (g n).t
theorem selected (n : V) (hn : mink n n < 0) (hp : ∃ w, mink n w = 1)
    (he : ∀ v, mink v n = 0 → Even (mink v v))
    (hr : ∃ r₁ r₂ r₃ : V, mink r₁ r₁ = 2 ∧ mink r₂ r₂ = 2 ∧ mink r₃ r₃ = 2 ∧ mink r₁ n = 0 ∧
      mink r₂ n = 0 ∧ mink r₃ n = 0 ∧ (cols r₁ r₂ r₃ n).det ≠ 0) :
    ∃ g : V ≃ V, (∀ v w, mink (g v) (g w) = mink v w) ∧ g n = K
def dimN (n v : V) : ℤ := -mink n n * mink v v + 2 * mink v n ^ 2   -- 2N times the dimension of v at n
theorem max_gap :
    (∀ n : V, mink n n < 0 → ∃ v : V, v ≠ ⟨0, 0, 0, 0⟩ ∧ 3 * dimN n v ≤ 4 * -mink n n) ∧
    (∀ v : V, v ≠ ⟨0, 0, 0, 0⟩ → 4 * -mink K K ≤ 3 * dimN K v) ∧
    ∀ n : V, mink n n < 0 → (∃ w, mink n w = 1) →
      (∀ v : V, v ≠ ⟨0, 0, 0, 0⟩ → 4 * -mink n n ≤ 3 * dimN n v) →
      ∃ g : V ≃ V, (∀ v w, mink (g v) (g w) = mink v w) ∧ g n = K
theorem unimodular_bianchi (d : ℕ) (hd : d ∈ ({1, 2, 3, 7, 11, 19, 43, 67, 163} : Finset ℕ)) (c : ℚ)
    (P : Matrix (Fin 4) (Fin 4) ℚ)
    (h : (c • (P.transpose * Matrix.diagonal ![-1, 1, 1, (d : ℚ)] * P)).det = 1 ∨
      (c • (P.transpose * Matrix.diagonal ![-1, 1, 1, (d : ℚ)] * P)).det = -1) : d = 1
theorem Herm7.form_self (S : Herm7) : S.form S = -2 * (S.a * S.c - (S.x ^ 2 + S.x * S.y + 2 * S.y ^ 2))
theorem herm7_form (v w : V) : (toHerm7 v).form (toHerm7 w) = mink7 v w
theorem selected7 (n w r₁ r₂ r₃ : V) (hn : mink7 n n < 0) (hw : mink n w = 1) (h₁ : mink7 r₁ r₁ = 2)
    (h₂ : mink7 r₂ r₂ = 2) (h₃ : mink7 r₃ r₃ = 2) (o₁ : mink7 r₁ n = 0) (o₂ : mink7 r₂ n = 0)
    (o₃ : mink7 r₃ n = 0) (hind : (cols r₁ r₂ r₃ n).det ≠ 0) :
    mink7 n n = -42 ∧ mink7 r₁ r₂ ^ 2 + mink7 r₁ r₃ ^ 2 + mink7 r₂ r₃ ^ 2 = 1 ∧ ∀ u, 7 ∣ mink7 n u
theorem selected7_unique (n w r₁ r₂ r₃ : V) (hn : mink7 n n < 0) (hw : mink n w = 1) (h₁ : mink7 r₁ r₁ = 2)
    (h₂ : mink7 r₂ r₂ = 2) (h₃ : mink7 r₃ r₃ = 2) (o₁ : mink7 r₁ n = 0) (o₂ : mink7 r₂ n = 0)
    (o₃ : mink7 r₃ n = 0) (hind : (cols r₁ r₂ r₃ n).det ≠ 0) :
    ∃ g : V ≃ V, (∀ v v', mink7 (g v) (g v') = mink7 v v') ∧ g n = K
theorem covering7 : (∀ x y c : ℤ, 0 < c → ∃ m₁ m₂ : ℤ, 7 * nrd7 (x + m₁ * c) (y + m₂ * c) ≤ 4 * c ^ 2) ∧
    ∀ m₁ m₂ : ℤ, 28 ≤ nrd7 (-5 + 7 * m₁) (3 + 7 * m₂)
theorem K_extreme : (toHerm7 K).det = 21 ∧
    (∀ u₁ u₂ v₁ v₂ : ℤ, (u₁ ≠ 0 ∨ u₂ ≠ 0 ∨ v₁ ≠ 0 ∨ v₂ ≠ 0) → 7 ≤ (toHerm7 K).value u₁ u₂ v₁ v₂) ∧
    ∀ S : Herm7, 0 < S.a → 0 < S.det →
      ∃ u₁ u₂ v₁ v₂ : ℤ, (u₁ ≠ 0 ∨ u₂ ≠ 0 ∨ v₁ ≠ 0 ∨ v₂ ≠ 0) ∧ 0 < S.value u₁ u₂ v₁ v₂ ∧
        3 * S.value u₁ u₂ v₁ v₂ ^ 2 ≤ 7 * S.det
theorem extreme7_unique : (∀ k : ℤ, 0 < k → (⟨7 * k, 7 * k, -5 * k, 3 * k⟩ : Herm7).Extreme) ∧
    ∀ S : Herm7, 0 < S.a → 0 < S.det → S.Extreme → ∃ k : ℤ, 0 < k ∧ S.Isometric ⟨7 * k, 7 * k, -5 * k, 3 * k⟩
theorem weak_angle_bound (γ : ℚ) (hQ : ∃ n : ℤ, (7 / 6 - γ / 36 : ℚ) = n) :
    6 ≤ |γ| ∧ 3 / 4 ≤ 1 / (1 + 2 / |γ|)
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
  chamber, `K` is the only one of norm `−6`.
- `ChargeLattice.norm_nonneg_of_perp`, `ChargeLattice.root_product`, `ChargeLattice.selection`,
  `ChargeLattice.selection_chamber`, `ChargeLattice.selection_K`, `ChargeLattice.even_perp_iff`,
  `ChargeLattice.reduce`, `ChargeLattice.chamber_K`, `ChargeLattice.selected`, `ChargeLattice.selected_K`: the
  selection of `K`, below.
- `ChargeLattice.gap_le`, `ChargeLattice.gap_K`, `ChargeLattice.gap_eq`, `ChargeLattice.max_gap`: `K` is the coupling of
  largest gap, below.
- `ChargeLattice.unimodular_bianchi`: of the nine Bianchi universes of class number one, only the Picard universe
  has a unimodular lattice, below.
- `ChargeLattice.Herm7.normSq`, `ChargeLattice.Herm7.form_self`, `ChargeLattice.herm7_form`,
  `ChargeLattice.toHerm7_ofHerm7`, `ChargeLattice.toHerm7_K`, `ChargeLattice.selected7`, `ChargeLattice.selected7_K`,
  `ChargeLattice.selected7_unique`: the lattice of Hermitian forms of the ninth universe, `ℚ(√−7)`, its selection of
  `A₂ + A₁`, and the uniqueness of `K`, below.
- `ChargeLattice.covering7`, `ChargeLattice.K_extreme`, `ChargeLattice.extreme7_unique`: the covering radius of
  `ℤ[ω]` on the points of `ℚ(√−7)`, Hermite's bound over `ℤ[ω]` for integral forms, and `K` as the extreme form,
  below.
- `ChargeLattice.weak_angle_bound`: no integral charge lattice of this kind gives the weak angle through its levels,
  below.

## The point `K` is selected by its orthogonal lattice

Read a primitive timelike `n` as a point of hyperbolic space, the velocity of an observer, and write `N = −n · n`.
The lattice orthogonal to `n` is positive definite of rank `3` (`norm_nonneg_of_perp`), and it is even exactly when
`n` is characteristic, that is, when its coordinates are odd (`even_perp_iff`); then `N ≡ 6 (mod 8)`
(`characteristic_norm`). Suppose three vectors `r₁, r₂, r₃` of norm `2` are orthogonal to `n` and span with it a
sublattice of full rank. Two of them have product `−1`, `0` or `1`, since the lattice is positive definite
(`root_product`), so their Gram determinant `d = 8 − 2(a² + b² + c²) + 2abc` is at most `8`. The Gram determinant of
`r₁, r₂, r₃, n` is `−N d`, and it is `−D²` with `D` the determinant of their coordinates; writing `n = −N w + p` with
`n · w = 1` and `p` orthogonal to `n` shows that `N` divides `D`, so `d = N (D/N)² ≥ N`. With `N ≡ 6 (mod 8)` and
`d ≤ 8` this leaves `N = 6` and `d = 6`, and exactly one of the products is `±1`: the roots span `A₂ + A₁`
(`selection`). No classification of root systems is used.

Sign changes and the reflection in `W` are automorphisms of `ℤ^{3,1}`; making the coordinates nonnegative and
reflecting while `x + y + z > t` lowers `|t|`, so every timelike vector is carried into the chamber
`x, y, z ≥ 0`, `x + y + z ≤ t` (`reduce`, Vinberg's reduction), where the only characteristic vector of norm `−6` is `K`
(`chamber_K`). So: if `n` is timelike and primitive, its orthogonal lattice is even, and three vectors of norm `2`
orthogonal to it span with it a sublattice of full rank, then an automorphism of `ℤ^{3,1}` carries `n` to `K`
(`selected`); `K` meets these conditions (`selected_K`); and the vectors of norm `2` orthogonal to `K` are the eight
roots of `SU(3) × SU(2)` (`roots_perp_K`). `scripts/arithmetic_universe/standard_model/enhanced_symmetry.py` on the
branch `arithmetic-universe` checks the conclusion on the `738` primitive timelike vectors of the chamber with
coordinates below `16`.

## `K` is the coupling of largest gap

Read a timelike `n` as a coupling of the theory whose charge lattice is `ℤ^{3,1}`: three left-moving and one
right-moving complex fermion in `1 + 1` dimensions, in the reading of `scripts/arithmetic_universe/README.md` on the
branch `arithmetic-universe`. With `N = −n · n`, the operator of charge `v` has `h̄ = (v · n)²/(2N)` and
`h = v · v/2 + h̄`, so its dimension `Δ = h + h̄` satisfies `2NΔ = N (v · v) + 2 (v · n)²` (`dimN`). The gap at `n`
is the least `Δ` over `v ≠ 0`.

Every timelike `n` has an operator with `Δ ≤ 2/3` (`gap_le`). Carry `n` into the chamber `x, y, z ≥ 0`,
`x + y + z ≤ t` (`reduce`). There `t ≥ x + y + z ≥ 0` gives `N = t² − x² − y² − z² ≥ 2(xy + yz + zx)`, which is at
least `6c²` with `c` the least of `x, y, z`, and the unit vector `e` with `e · n = c` has `2NΔ = N + 2c² ≤ 4N/3`.

At `K` every operator has `Δ ≥ 2/3` (`gap_K`). With `N = 6` the claim is `F = 3 (v · v) + (v · K)² ≥ 4`. Twice `F`
is `3(2t − s)² + s² + 2((x − y)² + (y − z)² + (z − x)²)` with `s = x + y + z`, so `F > 0` for `v ≠ 0`; `F` is even,
since `K` is characteristic; and `F ≡ (v · K)² (mod 3)` is not `2`. So `F ≥ 4`.

Only `K` attains it (`gap_eq`). If `n` is primitive and no operator has `Δ < 2/3`, then in the chamber the three unit
vectors give `6x², 6y², 6z² ≥ N`, hence `6xy, 6yz, 6zx ≥ N`, while `N ≥ 2(xy + yz + zx)`. So all of these are
equalities, `x = y = z` and `t = 3x`, and primitivity gives `x = 1`: the vector is `K`. `max_gap` collects the three
statements.

So among the rational points of the space of couplings `K` is, up to the integer Lorentz group, the only one with the
largest gap, and no condition of characteristic or of currents enters: an extremum alone characterises the point that
`selected` picks out. This is not new. It is the case of rank `4` of Bavard's theorem on the densest orthogonal
Lorentzian lattices (Comment. Math. Helv. 82 (2007), Théorème 1; Source below): `2Δ` is his Euclidean structure at
`x = n`, the gap is half his Hermite invariant, his maximum `p₃ = [1, 1, 1, 3]` is `K`, and the proof here follows
his: the bound by the single length of `e₃` on Vinberg's chamber (§1.3) and the parity of `v · v − v · K` (§1.5). For
`3 ≤ k ≤ 7` his maximum in `ℤ^{k,1}` is `K_k = (3; 1, …, 1)`.

The gap counts every `v ≠ 0`, those of half-integer spin (`v · v` odd) included, and the extremum depends on it. The
`18` operators of dimension `2/3` at `K` carry the charges of `Q`, twelve of spin `1/2`, and of `d^c`, six of spin
`0`, with their conjugates; the currents, at dimension `1`, play no part. Over the even vectors alone, which are the
Picard universe's own lattice, the largest gap is `1`, at `(1; 0, 0, 0)`, and `K` has `2/3`; in the lattice of
Hermitian forms of `ℚ(√−7)` (below) `K` is a local minimum of the gap. At `K`, `3 · 2Δ` is `A₂ ⊗ A₂`, the lattice of
the `SU(3)₁` point of the `c = 2` Narain theories, where the gap is also largest. So the extremum belongs to a lattice
that is densest both among the lattices at the couplings of `ℤ^{3,1}` and among the `c = 2` Narain lattices, though not
among all lattices of rank `4` (`D₄` is denser), rather than to the Standard Model.
`scripts/arithmetic_universe/standard_model/enhanced_symmetry.py` on the branch `arithmetic-universe` checks these
statements, the lightest operators at `K`, and the values at `K_k` for `3 ≤ k ≤ 8`.

## Only the Picard universe has a unimodular lattice

The binary Hermitian forms `[[a, b], [b̄, c]]` over `ℤ[i]`, with `−2 det`, are the vectors of `ℤ^{3,1}` with
`t + x + y + z` even, and `PGL(2, ℤ[i])` with complex conjugation, acting by `S ↦ g S g*`, is the integer Lorentz group
(`scripts/arithmetic_universe/identify/lorentz.py` on the branch `arithmetic-universe`). For the other universes of
class number one, `ℚ(√−d)` with `d = 2, 3, 7, 11, 19, 43, 67, 163`, the Hermitian forms with `−det` are
`|b|² − ac`, the rational quadratic space `⟨−1, 1, 1, d⟩` of determinant `−d`. The Bianchi group is Zariski dense in
the Lorentz group, so a lattice it preserves spans a multiple of this space, and a form it preserves is a multiple of
`det`. Such a lattice therefore has Gram matrix `c Pᵀ diag(−1, 1, 1, d) P` with `c` and `P` rational, of determinant
`−d (c² det P)²`; it is unimodular only if `d` is a square, that is, only for `d = 1` (`unimodular_bianchi`). There the
unimodular lattice of signature `(3, 1)` is odd, since an even one needs signature divisible by `8`, and an odd
indefinite unimodular lattice is determined by its rank and signature: it is `ℤ^{3,1}`. The Zariski density and the
two classification facts are not formalised; `unimodular_bianchi` is the determinant step.

## The ninth universe selects `A₂ + A₁` and `K` in its own lattice

The ninth universe, `ℚ(√−7)`, acts on its own lattice: the binary Hermitian forms `[[a, x + yω], [x + yω̄, c]]` over
its integers, `ω = (1 + √−7)/2`, with `−2 det = −2ac + 2(x² + xy + 2y²)` (`Herm7.form_self`, with
`|x + yω|² = x² + xy + 2y²` in `Herm7.normSq`). It is even, of signature `(3, 1)` and determinant `−7`, so not
unimodular. The coordinates `(t; x, y, z) ↦ (3t − x − z, 3t − y − z, z − 2t, t)` carry it to `ℤ⁴` with the form
`v · w − (v · K)(w · K)` (`herm7_form`, inverse `toHerm7_ofHerm7`), that is, to the weights of `S(U(2) × U(3))` with
`|colour|² + |isospin|² − 42Y²` in place of `− 6Y²`; `K` goes to the form `[[7, −5 + 3ω], [−5 + 3ω̄, 7]]`
(`toHerm7_K`).

Read this lattice as the charge lattice. Since it is even, no condition of characteristic is needed. If `n` is
primitive and timelike, and three vectors of norm `2` orthogonal to it span with it a sublattice of full rank, then
`n · n = −42`, the three roots span `A₂ + A₁`, and every product of `n` with the lattice is a multiple of `7`
(`selected7`); `K` is such a vector (`selected7_K`). So any three independent roots orthogonal to such an `n` span
`A₂ + A₁`: the algebra `A₃`, which occurs in the lattices of `ℚ(√−d)` for `d ≡ 3 (mod 8)`, does not occur here.

The proof follows `selection`. Orthogonal complements of timelike vectors are positive definite: with `P = 2|b|²`,
`2ac (T · T) = (2ac − P(x, y)) P(x', y') + 7(xy' − x'y)² + (ac' − a'c)²` when `T · S = 0` (`Herm7.nonneg_of_perp`), so
roots have products `−1`, `0` or `1`. The Gram determinant gives `7D² = N e`, with `e ∈ {4, 6, 8}` that of the roots.
The vector `(n · u) n − (n · n) u` is orthogonal to `n`, so `(n · u) D = −N D_u` for every `u`. At
`u = 7w + (w · K) K`, where `n · u = 7 (n · w) = 7`, this gives `N E² = 7e`, which leaves
`N ∈ {7, 14, 28, 42, 56}`, in each case with `7 ∤ D`; so `7` divides every `n · u`, and then `n ≡ sK (mod 7)` and
`N/7 ≡ −s² (mod 7)` (`cong7`). Of `1, 2, 4, 6, 8`, only `6` is minus a square modulo `7`: `N = 42`.

Up to isometry `K` is the only such vector (`selected7_unique`), as `K` is in `ℤ^{3,1}` (`selected`). The isometries
used are those of `GL(2, ℤ[ω])`, the translations `[[1, m], [0, 1]]`, the swap `[[0, 1], [1, 0]]` and `diag(1, −1)`,
and `−1` (`Herm7.isometric_tr`, `Herm7.isometric_swap`, `Herm7.isometric_sign`, `Herm7.isometric_neg`). Hermite's
descent (`Herm7.descent`): if `c > 0`, translate `b = x + yω` by a multiple of `c` so that `|2y| ≤ c` and
`|2x + y| ≤ c`, so that `16|b|² = 4(2x + y)² + 7(2y)² ≤ 11c²` (`Herm7.exists_reduced`); if then `a < c`, swap and
descend. Otherwise `c² ≤ ac = 21 + |b|² ≤ 21 + 11c²/16`, so `c ≤ 8`. Every product of `n` with the lattice is a
multiple of `7` (`selected7`), and `−c` and `−a` are its products with two basis vectors: `c = 7`, then `a = 7` and
`|b|² = 28`. The six such `b` are `±(−5 + 3ω)`, `±(2 + 3ω)` and `±(−2 + 4ω)`, and sign, swap and the translation
by `ω − 1` carry each to `K` (`Herm7.six`). `b/7` is at distance `√(4/7)` from the integers of `ℚ(√−7)`, the most
that any point of `ℚ(√−7)` is (`covering7`; for all of `ℂ` by density, not formalised): read in the upper half-space
(not formalised), `K` is a point above a deep hole.

## `K` is the extreme form

A positive form `S = [[a, b], [b̄, c]]`, of determinant `D = ac − |b|² > 0`, is the point `(−b/a, √D/a)` of
hyperbolic space `ℍ³` (Elstrodt, Grunewald and Mennicke, Math. Ann. 277 (1987), Proposition 1.1). For coprime `u`,
`v` its height in the chart of the cusp `u/v` is `√D / S(u, v)`, with `S(u, v) = a|u|² + Tr(ū b v) + c|v|²`; so the
larger its least value `m` on nonzero vectors is against `√D`, the farther the point is from the cusp. In Lean,
`nrd7 x y = x² + xy + 2y²` is `|x + yω|²`, `Herm7.det S` is `ac − |b|²`, `Herm7.value S u₁ u₂ v₁ v₂` is `S(u, v)` at
`u = u₁ + u₂ω`, `v = v₁ + v₂ω`, and `Herm7.Extreme S` says that `3 S(u, v)² ≥ 7 det S` at every nonzero `(u, v)`.

Over `ℤ[ω]`, `3m² ≤ 7D` for every positive integral form (`Herm7.hermite`, in `K_extreme`). The proof is Hermite's
descent again, now with the covering radius of `ℤ[ω]`. In the coordinates `X = 2x + y`, `Y = y` of `b = x + yω`, where
`4|b|² = X² + 7Y²`, translate `b` so that `0 ≤ Y < c` and `−c ≤ X < c`; then `b`, `b − cω` or `b + c(1 − ω)` has
`7|b|² ≤ 4c²` (`cover7`), because on the trapezoid `0 ≤ X ≤ c`, `0 ≤ Y`, `X + 7Y ≤ 4c`,
`16c² − 7X² − 49Y² = 4(c − X)(4c − X − 7Y) + 8X(c − X) + 7Y(4c − X − 7Y) + 3X(4c − X − 7Y) ≥ 0`
(`cover7_ineq`). If then `a < c`, swap and descend; otherwise `c` is a value and `c² ≤ ac = D + |b|² ≤ D + 4c²/7`.
The bound is attained. `(−5 + 3ω)/7` is at distance exactly `√(4/7)` from `ℤ[ω]` (`covering7`), and `K`, of
determinant `21`, has least value `7`, since
`4K(u, v) = 7(2u₁ + u₂ − v₁ − 2v₂)² + (7u₂ + 3v₁ − 2v₂)² + 3(2v₁ + v₂)² + 21v₂²` (`Herm7.K_min`), and
`3 · 7² = 7 · 21` (`K_extreme`).

Up to isometry the positive integral forms that attain the bound are the multiples `kK`, `k > 0`
(`extreme7_unique`). In the descent, equality forces `a = c` and `7|b|² = 4c²`, and since every translate of `b`
gives another value `a' ≥ c`, no translate of `b` is shorter. Equality in the identity above leaves only the corners
`(X, Y) = (0, 4c/7)` and `(c, 3c/7)` (`cover7_eq`), so `c = 7k` and a translate of `b` is `k` times one of the six
numbers of norm `28` (`deep7`): over `7` these are the vertices of the Voronoi hexagon of `0`, so `b/c` is a deep hole,
`±(2 + 3ω)/7` mod `ℤ[ω]`, and the form is `kK` up to translation, sign and swap (`Herm7.six_smul`). So the vector that
the roots select (`selected7_unique`) is the extreme form of the ninth universe, the binary Hermitian form over `ℤ[ω]`
of largest minimum for its determinant.

The constant `√(7/3)` is Perron's (1933). For real forms, Chan, Icaza and Lauret (2015, Tables 1 and 2) give the
constant and the extreme forms of `ℚ(√−7)`, `[√7/√3, ±2i/√3, √7/√3]`: two classes under `SL(2, ℤ[ω])`, which up to
scale are `K` and its mirror image under `diag(1, −1)`. By their Proposition 2.9 these are the points of `ℍ³` farthest
from the cusps: `K`'s point and its mirror image are the two points of `PSL(2, ℤ[ω])\ℍ³` farthest from the cusp.
`diag(1, −1)` is in `PGL(2, ℤ[ω])` but not in `PSL(2, ℤ[ω])`, so they are one point of `PGL(2, ℤ[ω])\ℍ³`. The Lean
statements are about integral forms; the correspondence with `ℍ³`, the extension of the bound to real forms (by
density) and the uniqueness among real forms are not formalised.

That the points above the deep holes attain the bound for `ℤ`, for the other four Euclidean fields `ℚ(√−d)`,
`d = 1, 2, 3, 11`, and for the maximal orders of the definite quaternion algebras of discriminant `2`, `3` and `5` is
computed, by exact minima, in `scripts/arithmetic_universe/standard_model/quaternion_currents.py`, section 13, on
`arithmetic-universe`, not formalised.

That `ℚ(√−7)` is the only one of the nine universes whose lattice has `A₂ + A₁` as its only algebra of full currents,
that the glue of `n^⊥ + ℤn` in the lattice is `ℤ/6`, so that the global form is `S(U(2) × U(3))`, and the lattices of
the other eight are computed in `scripts/arithmetic_universe/standard_model/hermitian_currents.py` on the branch
`arithmetic-universe`, not formalised; so is the argument for `d ≡ 3 (mod 4)` prime in general, of which `selected7` is
the case `d = 7`.

## No such lattice gives the weak angle

Give the weights an invariant form `|colour|² + |isospin|² − γY²` with roots of norm `2`, as both lattices above do
(`γ = 6` for `ℤ^{3,1}`, `γ = 42` for `ℚ(√−7)`). The weight of `Q` has norm `2/3 + 1/2 − γ/36`, so an integral lattice
needs `γ ≡ 6 (mod 36)` and `|γ| ≥ 6` (`weak_angle_bound`); a scan of all weights with small labels finds every product
integral exactly then. Read through the levels of the currents, as in a unified theory, hypercharge then has level
`2/|γ| ≤ 1/3` against isospin's `1`, and equal couplings give `sin²θ_W = 1/(1 + 2/|γ|) ≥ 3/4`. The grand unified
value `3/8` needs level `5/3`, that is `|γ| = 6/5`, which no integral lattice of rank `4` has. The reading of the weak
angle through levels is the physics, not formalised; `weak_angle_bound` is the arithmetic.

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
- O. Perron, *Über das Minimum positiver Hermitescher Formen*, Math. Z. 36 (1933), 148–160: Hermite's constant
  `√(7/3)` over `ℤ[ω]`, extending A. Speiser, J. Reine Angew. Math. 167 (1932), 88–97. W. K. Chan, M. I. Icaza and
  E. A. Lauret, *A generalized Hermite constant and its computations for imaginary quadratic fields*, Math. Comp. 84
  (2015), 1883–1900, arXiv:1307.3714: Tables 1 and 2 (the constant and the extreme forms), Theorem 2.1 and
  Proposition 2.9 (forms as points of `ℍ³`, extreme forms as the points farthest from the cusps), after J. Elstrodt,
  F. Grunewald and J. Mennicke, Math. Ann. 277 (1987), 655–708, Proposition 1.1, and E. Mendoza, *Cohomology of
  `PGL₂` over imaginary quadratic integers*, Bonner Math. Schriften 128 (1979). That `K` is the extreme form of `ℤ[ω]`
  is classical.
- C. Bavard, *Invariant d'Hermite isotrope et densité des réseaux orthogonaux lorentziens*, Comment. Math. Helv. 82
  (2007), 39–60: Théorème 1 and Table 1, the largest minimum of the Euclidean structures
  `u · v − 2 (u · x)(v · x)/(x · x)` of the odd unimodular lattice of signature `(n, 1)`, `n ≤ 11`, attained at one
  point modulo the integer Lorentz group, which for `3 ≤ n ≤ 7` is `p_n = [1, …, 1, 3]`; §1.3 bounds it on Vinberg's
  chamber by a single length and §1.5 evaluates it at `p_n` by the parity of `u² − u · x₀`. `max_gap` is the case
  `n = 3` at the rational points, by the same proof; it is not new. C. Bavard, *Isodualité des réseaux euclidiens en
  petite dimension*, arXiv:1411.2142 (2014), §4.7, Proposition 4.24: the lattice at `p₃` is also the maximum among the
  orthogonal lattices of even type and signature `(2, 2)`, the `SU(3)₁` point of the `c = 2` Narain theories, where
  H. Chu and Y. Jung, arXiv:2610.22633 (2026), Theorem 1, prove the gap largest.
- New here, as far as the reviewers found: that the vector the roots select is that extreme form; the Standard Model
  readings, that is, the weights of one generation as vectors of `ℤ^{3,1}`, hypercharge as that characteristic vector,
  the moments, the weights at the vertices of the chamber, and the selection of `K` by its orthogonal lattice. That the
  discriminant of a quaternary form fixes the imaginary quadratic field of its spin group is classical; its use to
  single out the Picard universe was not checked against the literature.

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
- **The integer Lorentz group** is used through its simple roots in `vertices`: that it is the Coxeter group
  `[3, 4, 4]` with these roots, and that the four vectors are the vertices of its chamber, is Vinberg's computation,
  not formalised. `selected` uses only that sign changes and the reflection in `W` preserve the form, and its
  automorphisms are permutations of `ℤ⁴` that preserve the Minkowski product (`V ≃ V`), not elements of a Lie group.
- **Full rank** is stated as the nonvanishing of the determinant of the coordinates of `r₁, r₂, r₃, n`.
- **Rational couplings.** `max_gap` is stated for integer vectors `n`, the rational points of the space of couplings,
  and its operators are integer vectors `v`. The gap is continuous and the rational points are dense, so the bound
  holds at every point; that only the orbit of `K` attains it among the real points is Bavard's theorem, or the same
  argument once real vectors are carried into the chamber, which is not formalised.

## How it was done

The bijection is linear algebra over `ℤ`: `omega` for injectivity, and an explicit preimage for surjectivity. The
form identity and the moments are `ring` after the definitions are unfolded. `roots_perp_K` bounds the coordinates
of a vector of norm `2` orthogonal to `K` by `1` (Cauchy–Schwarz, `nlinarith`) and checks the `81` cases by `decide`;
the tables and `vertices` are `decide`. `selection` computes the Gram determinant from `Aᵀ η A` (`gram_eq`, with a
`4 × 4` determinant expanded by hand in `det_four`), takes `D = N D'` from the linearity of the determinant in its last
column, and checks the `27` triples of products by `interval_cases`. `reduce` is an induction on a bound for `|t|`.
`selected7` reuses that frame with the Gram matrix of `v · w − (v · K)(w · K)`; its arithmetic is `omega` over the
`15` values of `E` and the squares modulo `7`, in lemmas of their own (`arith7`, `div7`, `final7`). `Herm7.descent`
is an induction on a bound for `c`, with the rounding of `exists_round` from `Int.emod`, and `Herm7.six` checks the
`135` pairs `(x, y)` with `|x| ≤ 7`, `|y| ≤ 4` by `interval_cases` and `omega`. `Herm7.hermite` and
`Herm7.extreme_descent` are the same induction, with the covering `cover7` in place of `Herm7.exists_reduced`; its
inequality is `nlinarith` with the four products of the identity as hints, and its equality case `cover7_eq` is
`linarith` on the identity. `Herm7.K_min` bounds the coordinates through the sum of squares and checks the remaining
cases by `interval_cases` and `omega`, and `Herm7.six_smul` is `Herm7.six` with a scale `k`.
`gap_le` and `gap_eq` reduce by `reduce` and finish with `nlinarith` on the products of the chamber's inequalities;
`gap_K` writes `2F` as a sum of squares and reads `F` modulo `3` in `ZMod 3`, by `decide`. The argument is Bavard's,
except the step modulo `3`, which replaces his case analysis of `v · v = −1, 0, 1` (§1.5).

## What is not here

A reason for the gauge group to be self-dual, for the charge lattice to be the lattice of special relativity, or for
the hypercharge direction to have an even orthogonal lattice spanned by roots, or for the vacuum to sit at the
coupling of largest gap; three generations; any coupling.
