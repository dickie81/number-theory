/-
# The charge lattice of the Standard Model group is integer Minkowski space

Plain statement. Label a weight of `SU(3) × SU(2) × U(1)` by its Dynkin labels `a, b` of colour and `c` of isospin and
by `q = 6Y`, six times its hypercharge. The weights of `S(U(2) × U(3)) = (SU(3) × SU(2) × U(1)) / ℤ₆`, the global form
of the Standard Model group, are those with `q ≡ a − b (mod 3)` and `q ≡ c (mod 2)`, that is
`2a + 4b + 3c + q ≡ 0 (mod 6)`. The map `labels` takes a vector `v = (t; x, y, z)` of `ℤ⁴` to
`(x − y, y − z, x + y + z − t, x + y + z − 3t)`. It is injective (`labels_injective`), its values satisfy the
congruence (`six_dvd_labels`), and every solution of the congruence is a value (`exists_labels`). It carries the
Minkowski form `x x' + y y' + z z' − t t'` to the Weyl-invariant form `|colour|² + |isospin|² − 6Y²`, in which every
root has norm `2` (`six_mink`): six times the Minkowski product is
`2 (2aa' + ab' + ba' + 2bb') + 3cc' − qq'`.

So the weight lattice of the Standard Model group, with this form, is `ℤ^{3,1}`, the odd unimodular lattice of
signature `(3, 1)` (`gram_det`): the lattice of integer special relativity. Hypercharge is `6Y(v) = v · K` with
`K = (3; 1, 1, 1)`, a timelike vector of norm `−6` (`K_norm`) that is characteristic, `v · v ≡ v · K (mod 2)` for
every `v` (`K_characteristic`); the eight vectors of norm `2` orthogonal to `K` are `±(eᵢ − eⱼ)` and
`±(1; 1, 1, 1)`, the roots of `SU(3)` and of `SU(2)` (`roots_perp_K`). The weak root `W = (1; 1, 1, 1)` is
characteristic as well (`W_characteristic`).

One generation of left-handed fermions is fifteen vectors (`generation`): the quark doublet `Q` six vectors of norm
`1`, the antiquarks `u^c` three of norm `−2` and `d^c` three of norm `0` (light-like), the lepton doublet `L` two of
norm `−1`, and `e^c` one of norm `−6`, with `6Y = 1, −4, 2, −3, 6` (`generation_norms`, `generation_hypercharges`).
The gauge anomalies and the mixed gravitational anomaly of a set of weights are the vanishing of its first and third
moments, `∑ v · w = 0` and `∑ (v · w)³ = 0` for every `w`, and the fifteen vectors have both (`generation_moments`).
The fourteen weights other than `e^c` have exactly the moments of `K` alone (`fourteen_moments`), so the one weight
that completes them is `−K`, which is `e^c`.

`ℤ^{3,1}` is also the lattice whose automorphism group is the integer Lorentz group, the Coxeter group `[3, 4, 4]`,
with simple roots `e₁ − e₂`, `e₂ − e₃`, `e₃` and `(1; 1, 1, 1)`: three long ones, the simple roots of `SU(3)` and
`SU(2)`, and a short one. The four vertices of its chamber `x ≥ y ≥ z ≥ 0`, `t ≥ x + y + z` are weights of one
generation: `(1; 0, 0, 0)` of `L`, `(2; 1, 1, 0)` of `u^c`, `K` of the conjugate of `e^c`, and the cusp `(1; 1, 0, 0)`
of the conjugate of `d^c`; the short root `e₃` is a weight of `Q` (`vertices`).

A vector `n` is characteristic exactly when its four coordinates are odd (`characteristic_iff`), and then
`n · n ≡ 2 (mod 8)` (`characteristic_norm`), so a timelike one has `N = −n · n ≡ 6 (mod 8)`. In the chamber the only
such vector with `N = 6` is `K` (`chamber_characteristic`).

The selection. Let `n` be timelike, characteristic and primitive (some `w` has `n · w = 1`; the form is unimodular),
and let `r₁, r₂, r₃` be vectors of norm `2` orthogonal to `n` that with `n` span a sublattice of full rank. Then
`N = 6`, and the three roots span `A₂ + A₁`: exactly one of their products is nonzero, and it is `±1` (`selection`). In
the chamber, `n = K` (`selection_chamber`), and `K` meets the hypotheses (`selection_K`). No classification of root
systems is used. The lattice orthogonal to a timelike vector is positive definite (`norm_nonneg_of_perp`), so two
roots in it that are neither equal nor opposite have product `−1`, `0` or `1` (`root_product`), and the Gram
determinant `d` of `r₁, r₂, r₃` is `8 − 2(a² + b² + c²) + 2abc ≤ 8`. The Gram determinant of `r₁, r₂, r₃, n` is
`−N d = −D²`, with `D` the determinant of their coordinates (`gram_eq`). Writing `n = −N w + p` with `p` orthogonal to
`n` gives `D = −N D'` with `D'` an integer, so `d = N D'² ≥ N`. With `N ≡ 6 (mod 8)` this leaves `N = 6`, `D'² = 1`
and `d = 6`.

The lattice orthogonal to a primitive `n` is even exactly when `n` is characteristic (`even_perp_iff`), and every
timelike vector is carried by the integer Lorentz group into the chamber `x, y, z ≥ 0`, `x + y + z ≤ t` by sign
changes and reflections in `W` (`reduce`, Vinberg's reduction), where the only characteristic vector of norm `−6` is
`K` (`chamber_K`). Together: if `n` is timelike and primitive, its orthogonal lattice is even, and three vectors of
norm `2` orthogonal to it span with it a sublattice of full rank, then an automorphism of `ℤ^{3,1}` carries `n` to
`K` (`selected`), and `K` meets these conditions (`selected_K`).

Read as a space of couplings, a timelike `n` is a point, its orthogonal lattice holds the currents, and currents of
full rank are three independent roots. So `K` is the only point, up to the integer Lorentz group, at which the
orthogonal lattice is even and has currents of full rank, and the currents there are those of `SU(3) × SU(2)`.

The coupling of largest gap. At the coupling `n`, with `N = −n · n`, the operator of charge `v` has
`h̄ = (v · n)²/(2N)` and `h = v · v/2 + h̄`, so `2N` times its dimension is `N (v · v) + 2 (v · n)²` (`dimN`); every
`v ≠ 0` counts, odd `v · v` (half-integer spin) included. Every timelike `n` has an operator of dimension at most `2/3`
(`gap_le`): in the chamber `N ≥ (x + y + z)² − x² − y² − z² = 2(xy + yz + zx)`, which is at least `6c²` with `c` the
least of `x, y, z`, and the unit vector `e` with `e · n = c` has `2N` times its dimension `N + 2c² ≤ 4N/3`. At `K`
none is below `2/3` (`gap_K`): `3 (v · v) + (v · K)²` is positive for `v ≠ 0`, even since `K` is characteristic, and
a square modulo `3`, so never `2`. A primitive `n` with none below `2/3` is carried to `K` (`gap_eq`): equality forces
`x = y = z` and `t = 3x`. So among the rational points of the space of couplings `K` is, up to the integer Lorentz
group, the only one with the largest gap (`max_gap`), with no condition of characteristic or of currents. This is the
case of rank `4` of C. Bavard's theorem on the densest orthogonal Lorentzian lattices (Comment. Math. Helv. 82 (2007),
Théorème 1), and the proof follows his: one length bounds the gap on Vinberg's chamber (§1.3), and `v · v − v · K` is
even (§1.5). At the real points the bound follows by continuity, since the rational points are dense; that only `K`'s
orbit attains it there needs the reduction of real vectors, which is not formalised here.

The lattice is the Picard universe's: the binary Hermitian forms over `ℤ[i]` are the vectors of `ℤ^{3,1}` with
`t + x + y + z` even, and `PGL(2, ℤ[i])` with conjugation is the integer Lorentz group (computed in the script). Of
the nine Bianchi universes of class number one only this one has a unimodular lattice: the Hermitian forms over
`ℚ(√−d)` with `−det` are the rational space `⟨−1, 1, 1, d⟩`, a lattice in it with the form scaled by `c` has
determinant `−d (c² det P)²`, and that is `±1` only if `d` is a square (`unimodular_bianchi`). That every lattice
and form preserved by a Bianchi group lies in this space up to scaling (the group is Zariski dense) is not
formalised here.

In the family `S(U(m) × U(n))`, an invariant form with roots of norm `2` on both factors is integral on the weights
only if `m ∣ 1 + nz` and `n ∣ 1 + mz`, where `z` is the product of the two determinant characters, and it is
unimodular only if `z = ±1`. For `2 ≤ m ≤ n` this leaves `(m, n, z) = (2, 3, 1)` (`family`). The reduction to these
divisibility conditions (the determinant of the form is `−z`) is computed, not formalised here.

The ninth universe, `ℚ(√−7)`, has its own lattice: the binary Hermitian forms over its integers with `−2 det`, which
is `V` with `v · w − (v · K)(w · K)`, of determinant `−7` (`herm7_form`, with `Herm7.form_self` and `Herm7.normSq`
for `−2 det`), in the Standard Model's labels `|colour|² + |isospin|² − 42Y²`. Read as the charge lattice, it selects
without any condition of characteristic, since it is even: every primitive timelike vector with three independent roots
orthogonal to it has norm `−42`, its roots are `A₂ + A₁`, and its products with the lattice are multiples of `7`
(`selected7`), and `K` is one (`selected7_K`). The proof is by the Gram determinant, the vector `(n · u) n − (n · n) u`
orthogonal to `n`, and the squares modulo `7`. So any three independent roots span `A₂ + A₁`, and `A₃`, which occurs
in the universes `ℚ(√−d)` with `d ≡ 3 (mod 8)`, does not occur here. Up to isometry `K` is the only such vector
(`selected7_unique`): Hermite's reduction (translate `b` by multiples of `c`, swap `a` and `c` while `a < c`) brings
`n` to `c ≤ 8`, divisibility by `7` then gives `a = c = 7` and `|b|² = 28`, and the six such forms are `K` up to
sign, swap and translation. It is also the extreme form of the universe. Every positive integral form `S` has a
nonzero vector with `3 S(u, v)² ≤ 7 det S`, by Hermite's descent with the covering radius `√(4/7)` of `ℤ[ω]` on the
points of `ℚ(√−7)` (`covering7`); `K`, of determinant `21` and least value `7`, attains the bound (`K_extreme`), and up
to isometry only its multiples do (`extreme7_unique`), since equality puts `b/c` on a deep hole of `ℤ[ω]` (`deep7`).
The constant is Perron's (Math. Z. 36, 1933). Read in hyperbolic space, where a form of determinant `D` is a point at
height `√D / S(u, v)` in the chart of the cusp `u/v`, `K` and its mirror image under `diag(1, −1)` are the two points
of `PSL(2, ℤ[ω])\ℍ³` farthest from the cusp, one point of `PGL(2, ℤ[ω])\ℍ³`; that reading, and the step from integral
to real forms, are not formalised (see the section on the point farthest from the cusp). The other universes, and the
glue `ℤ/6`, are computed in `scripts/arithmetic_universe/standard_model/hermitian_currents.py` on the branch
`arithmetic-universe`.

Read through the levels of the currents, no such lattice gives the weak angle: integrality of the norm of `Q`'s
weight forces the hypercharge term `−γY²` to have `|γ| ≥ 6`, so `sin²θ_W ≥ 3/4` (`weak_angle_bound`).

This is a dictionary, not a derivation: nothing known requires the gauge group to be self-dual in this sense.
Computations of the same statements, of the eight other global forms, and of the model by binary Hermitian forms over
`ℤ[i]` are in `scripts/arithmetic_universe/standard_model/charge_lattice.py` on the branch `arithmetic-universe`.
-/
import Mathlib

namespace ChargeLattice

/-- A vector `(t; x, y, z)` of `ℤ⁴`. -/
@[ext]
structure V where
  /-- time -/
  t : ℤ
  /-- the first space coordinate -/
  x : ℤ
  /-- the second space coordinate -/
  y : ℤ
  /-- the third space coordinate -/
  z : ℤ
  deriving DecidableEq

instance : Neg V := ⟨fun v => ⟨-v.t, -v.x, -v.y, -v.z⟩⟩

/-- **The Minkowski form** `x x' + y y' + z z' − t t'`. -/
def mink (v w : V) : ℤ := v.x * w.x + v.y * w.y + v.z * w.z - v.t * w.t

/-- **Hypercharge**: `6Y(v) = mink v K` with `K = (3; 1, 1, 1)`. -/
def K : V := ⟨3, 1, 1, 1⟩

/-- **The weak root** `(1; 1, 1, 1)`. -/
def W : V := ⟨1, 1, 1, 1⟩

/-- The first simple root of colour, `e₁ − e₂`. -/
def α₁ : V := ⟨0, 1, -1, 0⟩

/-- The second simple root of colour, `e₂ − e₃`. -/
def α₂ : V := ⟨0, 0, 1, -1⟩

/-- The first Dynkin label of colour. -/
def colA (v : V) : ℤ := mink v α₁

/-- The second Dynkin label of colour. -/
def colB (v : V) : ℤ := mink v α₂

/-- The Dynkin label of isospin. -/
def iso (v : V) : ℤ := mink v W

/-- Six times the hypercharge. -/
def hyp (v : V) : ℤ := mink v K

/-- **The labels of a weight**: Dynkin labels of colour and isospin, and `6Y`. -/
def labels (v : V) : ℤ × ℤ × ℤ × ℤ := (colA v, colB v, iso v, hyp v)

theorem labels_eq (v : V) :
    labels v = (v.x - v.y, v.y - v.z, v.x + v.y + v.z - v.t, v.x + v.y + v.z - 3 * v.t) := by
  simp only [labels, colA, colB, iso, hyp, mink, α₁, α₂, W, K, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Different vectors have different labels.** -/
theorem labels_injective : Function.Injective labels := by
  intro v w h
  rw [labels_eq, labels_eq] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  ext <;> omega

/-- **The labels of every vector satisfy the congruence of `S(U(2) × U(3))`.** -/
theorem six_dvd_labels (v : V) : 6 ∣ 2 * colA v + 4 * colB v + 3 * iso v + hyp v :=
  ⟨v.x + v.y - v.t, by simp only [colA, colB, iso, hyp, mink, α₁, α₂, W, K]; ring⟩

/-- **Every solution of the congruence is the labels of a vector.** -/
theorem exists_labels (a b c q : ℤ) (h : 6 ∣ 2 * a + 4 * b + 3 * c + q) :
    ∃ v : V, labels v = (a, b, c, q) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨⟨a + 2 * b + 2 * c - 3 * k, a + b + c - k, b + c - k, c - k⟩, ?_⟩
  rw [labels_eq]
  simp only [Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by linarith⟩

/-- **The Minkowski form is the invariant form `|colour|² + |isospin|² − 6Y²`**, in which every root has norm `2`:
six times it is `2 (2aa' + ab' + ba' + 2bb') + 3cc' − qq'`. -/
theorem six_mink (v w : V) :
    6 * mink v w = 2 * (2 * colA v * colA w + colA v * colB w + colB v * colA w + 2 * colB v * colB w)
      + 3 * iso v * iso w - hyp v * hyp w := by
  simp only [colA, colB, iso, hyp, mink, α₁, α₂, W, K]
  ring

/-- The standard basis of `ℤ⁴`. -/
def basis : Fin 4 → V := ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

/-- **`ℤ^{3,1}` is unimodular**: its Gram matrix has determinant `−1`. -/
theorem gram_det : (Matrix.of fun i j => mink (basis i) (basis j)).det = -1 := by
  have h : (Matrix.of fun i j => mink (basis i) (basis j)) = Matrix.diagonal ![-1, 1, 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h, Matrix.det_diagonal, Fin.prod_univ_four]
  rfl

/-- **`ℤ^{3,1}` is odd**: it has a vector of norm `1`. -/
theorem odd_vector : mink (basis 1) (basis 1) = 1 := rfl

/-- **`K` is timelike, of norm `−6`.** -/
theorem K_norm : mink K K = -6 := rfl

/-- **`K` is characteristic**: `v · v ≡ v · K (mod 2)` for every `v`. -/
theorem K_characteristic (v : V) : Even (mink v v - mink v K) := by
  have e : mink v v - mink v K
      = v.x * (v.x - 1) + v.y * (v.y - 1) + v.z * (v.z - 1) - v.t * (v.t - 1) + 2 * v.t := by
    simp only [mink, K]
    ring
  rw [e]
  exact ((((Int.even_mul_pred_self v.x).add (Int.even_mul_pred_self v.y)).add
    (Int.even_mul_pred_self v.z)).sub (Int.even_mul_pred_self v.t)).add (even_two_mul v.t)

/-- **The weak root is characteristic too**: `v · v ≡ v · W (mod 2)` for every `v`. -/
theorem W_characteristic (v : V) : Even (mink v v - mink v W) := by
  have e : mink v v - mink v W
      = v.x * (v.x - 1) + v.y * (v.y - 1) + v.z * (v.z - 1) - v.t * (v.t - 1) := by
    simp only [mink, W]
    ring
  rw [e]
  exact (((Int.even_mul_pred_self v.x).add (Int.even_mul_pred_self v.y)).add
    (Int.even_mul_pred_self v.z)).sub (Int.even_mul_pred_self v.t)

/-- The eight roots of `SU(3) × SU(2)`: `±(eᵢ − eⱼ)` and `±(1; 1, 1, 1)`. -/
def roots : List V :=
  [⟨0, 1, -1, 0⟩, ⟨0, -1, 1, 0⟩, ⟨0, 0, 1, -1⟩, ⟨0, 0, -1, 1⟩, ⟨0, 1, 0, -1⟩, ⟨0, -1, 0, 1⟩,
    ⟨1, 1, 1, 1⟩, ⟨-1, -1, -1, -1⟩]

/-- An integer whose square is at most `3` is `−1`, `0` or `1`. -/
private lemma small {a : ℤ} (h : a * a ≤ 3) : a = -1 ∨ a = 0 ∨ a = 1 := by
  have h1 : -1 ≤ a := by nlinarith
  have h2 : a ≤ 1 := by nlinarith
  omega

/-- A vector of norm `2` orthogonal to `K` has coordinates in `{−1, 0, 1}`. -/
private lemma root_bounds {t x y z : ℤ} (h1 : x * x + y * y + z * z - t * t = 2) (h2 : x + y + z = 3 * t) :
    (t = -1 ∨ t = 0 ∨ t = 1) ∧ (x = -1 ∨ x = 0 ∨ x = 1) ∧ (y = -1 ∨ y = 0 ∨ y = 1) ∧
      (z = -1 ∨ z = 0 ∨ z = 1) := by
  have hsq : (x + y + z) * (x + y + z) = 9 * (t * t) := by rw [h2]; ring
  have ht : t * t ≤ 1 := by
    nlinarith [mul_self_nonneg (x - y), mul_self_nonneg (y - z), mul_self_nonneg (x - z)]
  refine ⟨small (by linarith), small ?_, small ?_, small ?_⟩
  · linarith [mul_self_nonneg y, mul_self_nonneg z]
  · linarith [mul_self_nonneg x, mul_self_nonneg z]
  · linarith [mul_self_nonneg x, mul_self_nonneg y]

/-- **The vectors of norm `2` orthogonal to `K` are the eight roots of `SU(3) × SU(2)`.** -/
theorem roots_perp_K (v : V) : (mink v v = 2 ∧ mink v K = 0) ↔ v ∈ roots := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨t, x, y, z⟩ := v
    simp only [mink, K] at h1 h2
    obtain ⟨ht, hx, hy, hz⟩ := root_bounds h1 (by linarith)
    rcases ht with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;> revert h1 h2 <;> decide
  · intro h
    simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The quark doublet `Q = (3, 2)`, `Y = 1/6`. -/
def Q : List V := [⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩, ⟨-1, 0, -1, -1⟩, ⟨-1, -1, 0, -1⟩, ⟨-1, -1, -1, 0⟩]

/-- The up antiquark `u^c = (3̄, 1)`, `Y = −2/3`. -/
def uc : List V := [⟨2, 1, 1, 0⟩, ⟨2, 1, 0, 1⟩, ⟨2, 0, 1, 1⟩]

/-- The down antiquark `d^c = (3̄, 1)`, `Y = 1/3`. -/
def dc : List V := [⟨-1, -1, 0, 0⟩, ⟨-1, 0, -1, 0⟩, ⟨-1, 0, 0, -1⟩]

/-- The lepton doublet `L = (1, 2)`, `Y = −1/2`. -/
def L : List V := [⟨1, 0, 0, 0⟩, ⟨2, 1, 1, 1⟩]

/-- The positron `e^c = (1, 1)`, `Y = 1`. -/
def ec : List V := [⟨-3, -1, -1, -1⟩]

/-- **One generation**: the fifteen weights of its left-handed fields. -/
def generation : List V := Q ++ uc ++ dc ++ L ++ ec

/-- The fourteen weights other than `e^c`. -/
def fourteen : List V := Q ++ uc ++ dc ++ L

/-- **The norms**: `1` for `Q`, `−2` for `u^c`, `0` for `d^c`, `−1` for `L`, `−6` for `e^c`. -/
theorem generation_norms :
    Q.map (fun v => mink v v) = [1, 1, 1, 1, 1, 1] ∧ uc.map (fun v => mink v v) = [-2, -2, -2] ∧
      dc.map (fun v => mink v v) = [0, 0, 0] ∧ L.map (fun v => mink v v) = [-1, -1] ∧
      ec.map (fun v => mink v v) = [-6] := by
  decide

/-- **The hypercharges**: `6Y = 1, −4, 2, −3, 6`. -/
theorem generation_hypercharges :
    Q.map hyp = [1, 1, 1, 1, 1, 1] ∧ uc.map hyp = [-4, -4, -4] ∧ dc.map hyp = [2, 2, 2] ∧
      L.map hyp = [-3, -3] ∧ ec.map hyp = [6] := by
  decide

/-- **The labels**: each field is its representation of `SU(3) × SU(2)`; for instance the first weight of `Q` has
colour labels `(1, 0)` (a triplet) and isospin label `1` (a doublet). -/
theorem generation_labels :
    Q.map labels = [(1, 0, 1, 1), (-1, 1, 1, 1), (0, -1, 1, 1), (1, 0, -1, 1), (-1, 1, -1, 1), (0, -1, -1, 1)] ∧
      uc.map labels = [(0, 1, 0, -4), (1, -1, 0, -4), (-1, 0, 0, -4)] ∧
      dc.map labels = [(-1, 0, 0, 2), (1, -1, 0, 2), (0, 1, 0, 2)] ∧
      L.map labels = [(0, 0, -1, -3), (0, 0, 1, -3)] ∧ ec.map labels = [(0, 0, 0, 6)] := by
  decide

/-- **Anomaly cancellation as moments**: the fifteen weights have zero first and third moments. -/
theorem generation_moments (w : V) :
    (generation.map fun v => mink v w).sum = 0 ∧ (generation.map fun v => mink v w ^ 3).sum = 0 := by
  constructor <;>
  · simp only [generation, Q, uc, dc, L, ec, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, mink]
    ring

/-- **The fourteen weights other than `e^c` have the moments of `K` alone**, so `−K`, the weight of `e^c`, is the one
weight that completes them. -/
theorem fourteen_moments (w : V) :
    (fourteen.map fun v => mink v w).sum = mink K w ∧
      (fourteen.map fun v => mink v w ^ 3).sum = mink K w ^ 3 := by
  constructor <;>
  · simp only [fourteen, Q, uc, dc, L, K, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, mink]
    ring

/-- **`e^c` is `−K`.** -/
theorem ec_eq : ec = [-K] := rfl

/-- The simple roots of the integer Lorentz group `[3, 4, 4]`: `e₁ − e₂`, `e₂ − e₃`, `e₃` and `(1; 1, 1, 1)`, signed so
that the chamber is `x ≥ y ≥ z ≥ 0`, `t ≥ x + y + z`. -/
def simpleRoots : List V := [α₁, α₂, ⟨0, 0, 0, 1⟩, -W]

/-- **The vertices of the chamber are weights of one generation**: each of `(1; 0, 0, 0)`, `(2; 1, 1, 0)`, `K` and the
cusp `(1; 1, 0, 0)` is orthogonal to exactly three of the four simple roots and on the positive side of the fourth;
they are weights of `L`, of `u^c`, of the conjugate of `e^c` and of the conjugate of `d^c`; and the short simple root
`e₃` is a weight of `Q`. -/
theorem vertices :
    simpleRoots.map (mink ⟨1, 0, 0, 0⟩) = [0, 0, 0, 1] ∧ simpleRoots.map (mink ⟨2, 1, 1, 0⟩) = [0, 1, 0, 0] ∧
      simpleRoots.map (mink K) = [0, 0, 1, 0] ∧ simpleRoots.map (mink ⟨1, 1, 0, 0⟩) = [1, 0, 0, 0] ∧
      (⟨1, 0, 0, 0⟩ : V) ∈ L ∧ (⟨2, 1, 1, 0⟩ : V) ∈ uc ∧ -K ∈ ec ∧ -(⟨1, 1, 0, 0⟩ : V) ∈ dc ∧
      (⟨0, 0, 0, 1⟩ : V) ∈ Q ∧ mink ⟨1, 1, 0, 0⟩ ⟨1, 1, 0, 0⟩ = 0 := by
  decide

/-- A vector `n` is characteristic, `v · v ≡ v · n (mod 2)` for every `v`, exactly when its four coordinates are
odd. -/
theorem characteristic_iff (n : V) :
    (∀ v : V, Even (mink v v - mink v n)) ↔ Odd n.t ∧ Odd n.x ∧ Odd n.y ∧ Odd n.z := by
  constructor
  · intro h
    have h₀ := h ⟨1, 0, 0, 0⟩
    have h₁ := h ⟨0, 1, 0, 0⟩
    have h₂ := h ⟨0, 0, 1, 0⟩
    have h₃ := h ⟨0, 0, 0, 1⟩
    simp only [mink, Int.even_iff, Int.odd_iff] at h₀ h₁ h₂ h₃ ⊢
    omega
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ v
    have e : mink v v - mink v n = v.x * (v.x - 1) + v.y * (v.y - 1) + v.z * (v.z - 1) - v.t * (v.t - 1) +
        2 * (a * v.t - b * v.x - c * v.y - d * v.z) := by
      simp only [mink]
      rw [ha, hb, hc, hd]
      ring
    rw [e]
    exact ((((Int.even_mul_pred_self v.x).add (Int.even_mul_pred_self v.y)).add
      (Int.even_mul_pred_self v.z)).sub (Int.even_mul_pred_self v.t)).add (even_two_mul _)

/-- A characteristic vector has norm `2 (mod 8)`: for a timelike one, `N = −n · n ≡ 6 (mod 8)`. -/
theorem characteristic_norm (n : V) (ht : Odd n.t) (hx : Odd n.x) (hy : Odd n.y) (hz : Odd n.z) :
    mink n n % 8 = 2 := by
  obtain ⟨a, ha⟩ := ht
  obtain ⟨b, hb⟩ := hx
  obtain ⟨c, hc⟩ := hy
  obtain ⟨d, hd⟩ := hz
  obtain ⟨p, hp⟩ := Int.even_mul_succ_self a
  obtain ⟨q, hq⟩ := Int.even_mul_succ_self b
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self c
  obtain ⟨s, hs⟩ := Int.even_mul_succ_self d
  have e : mink n n = 8 * (q + r + s - p) + 2 := by
    simp only [mink]
    rw [ha, hb, hc, hd]
    linear_combination 4 * hq + 4 * hr + 4 * hs - 4 * hp
  omega

/-- In the chamber `x ≥ y ≥ z ≥ 0`, `t ≥ x + y + z`, the only vector of norm `−6` with odd coordinates is `K`. -/
theorem chamber_characteristic (n : V) (h₁ : n.y ≤ n.x) (h₂ : n.z ≤ n.y) (h₃ : 0 ≤ n.z)
    (h₄ : n.x + n.y + n.z ≤ n.t) (hz : Odd n.z) (hN : mink n n = -6) : n = K := by
  obtain ⟨d, hd⟩ := hz
  have hz₁ : 1 ≤ n.z := by omega
  simp only [mink] at hN
  have hsq : (n.x + n.y + n.z) * (n.x + n.y + n.z) ≤ n.t * n.t := by nlinarith
  have hs : n.x * n.y + n.y * n.z + n.z * n.x ≤ 3 := by nlinarith
  have hx : n.x = 1 := by nlinarith
  have hy : n.y = 1 := by nlinarith
  have hz' : n.z = 1 := by nlinarith
  rw [hx, hy, hz'] at hN
  have ht : n.t = 3 := by nlinarith
  ext <;> simp [K, hx, hy, hz', ht]

/-! ### The selection, without a classification of root systems -/

@[simp] theorem neg_t (v : V) : (-v).t = -v.t := rfl
@[simp] theorem neg_x (v : V) : (-v).x = -v.x := rfl
@[simp] theorem neg_y (v : V) : (-v).y = -v.y := rfl
@[simp] theorem neg_z (v : V) : (-v).z = -v.z := rfl

theorem mink_comm (v w : V) : mink v w = mink w v := by
  simp only [mink]; ring

/-- The coordinates `(t, x, y, z)` of a vector. -/
def coord (v : V) : Fin 4 → ℤ := ![v.t, v.x, v.y, v.z]

/-- The integer matrix whose columns are the coordinates of `a, b, c, d`. -/
def cols (a b c d : V) : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => coord (![a, b, c, d] j) i

/-- The Gram matrix `diag(−1, 1, 1, 1)` of the Minkowski form in the coordinates `(t, x, y, z)`. -/
def eta : Matrix (Fin 4) (Fin 4) ℤ := Matrix.diagonal ![-1, 1, 1, 1]

/-- The determinant of a `4 × 4` matrix, expanded along the first row. -/
theorem det_four (A : Matrix (Fin 4) (Fin 4) ℤ) :
    A.det = A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1)
      + A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1))
    - A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0)
      + A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0))
    + A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0)
      + A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0))
    - A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)
      + A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [Fin.succAbove, Fin.lt_def]
  ring

/-- The Gram matrix of four vectors is `Aᵀ η A`, with `A` the matrix of their coordinates. -/
theorem gram_eq (a b c d : V) :
    Matrix.transpose (cols a b c d) * eta * cols a b c d = Matrix.of fun i j => mink (![a, b, c, d] i) (![a, b, c, d] j) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cols, coord, eta, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply, mink] <;> ring

/-- **A vector orthogonal to a timelike vector is spacelike or zero.** -/
theorem norm_nonneg_of_perp {n v : V} (hn : mink n n < 0) (hv : mink v n = 0) :
    0 ≤ mink v v ∧ (mink v v = 0 → v = ⟨0, 0, 0, 0⟩) := by
  simp only [mink] at hn hv ⊢
  have h1 : v.t * n.t = v.x * n.x + v.y * n.y + v.z * n.z := by linarith
  have hT : 0 < n.t * n.t := by nlinarith [mul_self_nonneg n.x, mul_self_nonneg n.y, mul_self_nonneg n.z]
  have e : n.t * n.t * (v.x * v.x + v.y * v.y + v.z * v.z - v.t * v.t) =
      (v.x * v.x + v.y * v.y + v.z * v.z) * (n.t * n.t - n.x * n.x - n.y * n.y - n.z * n.z) +
        ((v.x * n.y - v.y * n.x) * (v.x * n.y - v.y * n.x) + (v.x * n.z - v.z * n.x) * (v.x * n.z - v.z * n.x) +
          (v.y * n.z - v.z * n.y) * (v.y * n.z - v.z * n.y)) := by
    linear_combination (-(v.t * n.t + (v.x * n.x + v.y * n.y + v.z * n.z))) * h1
  have hs : 0 ≤ v.x * v.x + v.y * v.y + v.z * v.z :=
    add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have hN : 0 < n.t * n.t - n.x * n.x - n.y * n.y - n.z * n.z := by linarith
  have hsq : 0 ≤ (v.x * n.y - v.y * n.x) * (v.x * n.y - v.y * n.x) +
      (v.x * n.z - v.z * n.x) * (v.x * n.z - v.z * n.x) + (v.y * n.z - v.z * n.y) * (v.y * n.z - v.z * n.y) :=
    add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have hprod : 0 ≤ n.t * n.t * (v.x * v.x + v.y * v.y + v.z * v.z - v.t * v.t) := by
    rw [e]; have := mul_nonneg hs hN.le; linarith
  refine ⟨?_, fun h0 => ?_⟩
  · by_contra hneg
    have := mul_neg_of_pos_of_neg hT (not_le.mp hneg)
    linarith
  · have h2 : (v.x * v.x + v.y * v.y + v.z * v.z) * (n.t * n.t - n.x * n.x - n.y * n.y - n.z * n.z) ≤ 0 := by
      have : n.t * n.t * (v.x * v.x + v.y * v.y + v.z * v.z - v.t * v.t) = 0 := by rw [h0, mul_zero]
      linarith
    have hs0 : v.x * v.x + v.y * v.y + v.z * v.z = 0 := by
      by_contra hne
      have : 0 < (v.x * v.x + v.y * v.y + v.z * v.z) * (n.t * n.t - n.x * n.x - n.y * n.y - n.z * n.z) :=
        mul_pos (lt_of_le_of_ne hs (Ne.symm hne)) hN
      linarith
    have hx : v.x = 0 := by nlinarith [mul_self_nonneg v.x, mul_self_nonneg v.y, mul_self_nonneg v.z]
    have hy : v.y = 0 := by nlinarith [mul_self_nonneg v.x, mul_self_nonneg v.y, mul_self_nonneg v.z]
    have hz : v.z = 0 := by nlinarith [mul_self_nonneg v.x, mul_self_nonneg v.y, mul_self_nonneg v.z]
    rw [hx, hy, hz] at h1
    have ht : v.t = 0 := by
      have : v.t * n.t = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · rw [h] at hT; simp at hT
    ext <;> simp [hx, hy, hz, ht]

/-- A matrix that kills a nonzero vector has determinant zero. -/
theorem det_eq_zero_of_mulVec {A : Matrix (Fin 4) (Fin 4) ℤ} (u : Fin 4 → ℤ) (hu : u ≠ 0)
    (h : Matrix.mulVec A u = 0) : A.det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu, h⟩

/-- If four vectors span a lattice of full rank, no two of the first three are equal or opposite. -/
theorem cols_ne {a b c d : V} (h : (cols a b c d).det ≠ 0) :
    a ≠ b ∧ a ≠ -b ∧ a ≠ c ∧ a ≠ -c ∧ b ≠ c ∧ b ≠ -c := by
  have key : ∀ u : Fin 4 → ℤ, u ≠ 0 → Matrix.mulVec (cols a b c d) u ≠ 0 := fun u hu h0 =>
    h (det_eq_zero_of_mulVec u hu h0)
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · apply key ![1, -1, 0, 0] (by decide); subst e
    ext k; fin_cases k <;> simp [cols, coord, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · apply key ![1, 1, 0, 0] (by decide); subst e
    ext k; fin_cases k <;> simp [cols, coord, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · apply key ![1, 0, -1, 0] (by decide); subst e
    ext k; fin_cases k <;> simp [cols, coord, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · apply key ![1, 0, 1, 0] (by decide); subst e
    ext k; fin_cases k <;> simp [cols, coord, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · apply key ![0, 1, -1, 0] (by decide); subst e
    ext k; fin_cases k <;> simp [cols, coord, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · apply key ![0, 1, 1, 0] (by decide); subst e
    ext k; fin_cases k <;> simp [cols, coord, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- **Two roots orthogonal to a timelike vector have product `−1`, `0` or `1`**, unless they are equal or
opposite. -/
theorem root_product {n r s : V} (hn : mink n n < 0) (hr : mink r r = 2) (hs : mink s s = 2)
    (hr0 : mink r n = 0) (hs0 : mink s n = 0) (h₁ : r ≠ s) (h₂ : r ≠ -s) :
    -1 ≤ mink r s ∧ mink r s ≤ 1 := by
  have hd : mink ⟨r.t - s.t, r.x - s.x, r.y - s.y, r.z - s.z⟩ n = 0 := by
    simp only [mink] at hr0 hs0 ⊢; linarith
  have he : mink ⟨r.t + s.t, r.x + s.x, r.y + s.y, r.z + s.z⟩ n = 0 := by
    simp only [mink] at hr0 hs0 ⊢; linarith
  have dd : mink ⟨r.t - s.t, r.x - s.x, r.y - s.y, r.z - s.z⟩ ⟨r.t - s.t, r.x - s.x, r.y - s.y, r.z - s.z⟩ =
      4 - 2 * mink r s := by
    simp only [mink] at hr hs ⊢; linear_combination hr + hs
  have ee : mink ⟨r.t + s.t, r.x + s.x, r.y + s.y, r.z + s.z⟩ ⟨r.t + s.t, r.x + s.x, r.y + s.y, r.z + s.z⟩ =
      4 + 2 * mink r s := by
    simp only [mink] at hr hs ⊢; linear_combination hr + hs
  obtain ⟨d0, d1⟩ := norm_nonneg_of_perp hn hd
  obtain ⟨e0, e1⟩ := norm_nonneg_of_perp hn he
  have dne : 4 - 2 * mink r s ≠ 0 := fun h => h₁ (by
    have := d1 (dd.trans h)
    simp only [V.mk.injEq] at this
    ext <;> linarith [this.1, this.2.1, this.2.2.1, this.2.2.2])
  have ene : 4 + 2 * mink r s ≠ 0 := fun h => h₂ (by
    have := e1 (ee.trans h)
    simp only [V.mk.injEq] at this
    ext <;> simp only [neg_t, neg_x, neg_y, neg_z] <;> linarith [this.1, this.2.1, this.2.2.1, this.2.2.2])
  rw [dd] at d0
  rw [ee] at e0
  omega

/-- `n` minus `n · n` times `w`: orthogonal to `n` when `n · w = 1`. -/
def shift (n w : V) : V :=
  ⟨n.t - mink n n * w.t, n.x - mink n n * w.x, n.y - mink n n * w.y, n.z - mink n n * w.z⟩

/-- **The selection.** Let `n` be a timelike vector with odd coordinates (characteristic: the lattice orthogonal to
it is even) and primitive (some `w` has `n · w = 1`, as the form is unimodular), and let `r₁, r₂, r₃` be vectors of
norm `2` orthogonal to `n` which with `n` span a sublattice of full rank (currents of full rank). Then `n · n = −6`, and
exactly one of the three products `rᵢ · rⱼ` is nonzero, and it is `±1`: the three roots span `A₂ + A₁`, the roots of
`SU(3) × SU(2)`. -/
theorem selection (n w r₁ r₂ r₃ : V) (hodd : Odd n.t ∧ Odd n.x ∧ Odd n.y ∧ Odd n.z) (hn : mink n n < 0)
    (hw : mink n w = 1) (h₁ : mink r₁ r₁ = 2) (h₂ : mink r₂ r₂ = 2) (h₃ : mink r₃ r₃ = 2)
    (o₁ : mink r₁ n = 0) (o₂ : mink r₂ n = 0) (o₃ : mink r₃ n = 0) (hind : (cols r₁ r₂ r₃ n).det ≠ 0) :
    mink n n = -6 ∧ mink r₁ r₂ ^ 2 + mink r₁ r₃ ^ 2 + mink r₂ r₃ ^ 2 = 1 := by
  obtain ⟨n12, n12', n13, n13', n23, n23'⟩ := cols_ne hind
  obtain ⟨a0, a1⟩ := root_product hn h₁ h₂ o₁ o₂ n12 n12'
  obtain ⟨b0, b1⟩ := root_product hn h₁ h₃ o₁ o₃ n13 n13'
  obtain ⟨c0, c1⟩ := root_product hn h₂ h₃ o₂ o₃ n23 n23'
  -- the Gram determinant of `r₁, r₂, r₃, n`
  have hG : (Matrix.of fun i j => mink (![r₁, r₂, r₃, n] i) (![r₁, r₂, r₃, n] j)) =
      !![2, mink r₁ r₂, mink r₁ r₃, 0; mink r₁ r₂, 2, mink r₂ r₃, 0; mink r₁ r₃, mink r₂ r₃, 2, 0;
        0, 0, 0, mink n n] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h₁, h₂, h₃, o₁, o₂, o₃, mink_comm n r₁, mink_comm n r₂, mink_comm n r₃, mink_comm r₂ r₁,
        mink_comm r₃ r₁, mink_comm r₃ r₂]
  have hdetG : (!![2, mink r₁ r₂, mink r₁ r₃, 0; mink r₁ r₂, 2, mink r₂ r₃, 0; mink r₁ r₃, mink r₂ r₃, 2, 0;
        0, 0, 0, mink n n] : Matrix (Fin 4) (Fin 4) ℤ).det =
      mink n n * (8 - 2 * (mink r₁ r₂ ^ 2 + mink r₁ r₃ ^ 2 + mink r₂ r₃ ^ 2) +
        2 * mink r₁ r₂ * mink r₁ r₃ * mink r₂ r₃) := by
    rw [det_four]; simp; ring
  have heta : eta.det = -1 := by simp [eta, Matrix.det_diagonal, Fin.prod_univ_four]
  have hsq : -(cols r₁ r₂ r₃ n).det ^ 2 = mink n n * (8 - 2 * (mink r₁ r₂ ^ 2 + mink r₁ r₃ ^ 2 +
      mink r₂ r₃ ^ 2) + 2 * mink r₁ r₂ * mink r₁ r₃ * mink r₂ r₃) := by
    have := congrArg Matrix.det (gram_eq r₁ r₂ r₃ n)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, heta, hG, hdetG] at this
    linear_combination this
  -- primitivity: the determinant is `n · n` times an integer
  have hlin : (cols r₁ r₂ r₃ n).det = mink n n * (cols r₁ r₂ r₃ w).det + (cols r₁ r₂ r₃ (shift n w)).det := by
    rw [det_four, det_four, det_four]; simp [cols, coord, shift]; ring
  have hpn : mink (shift n w) n = 0 := by
    have e : mink (shift n w) n = mink n n - mink n n * mink w n := by simp only [shift, mink]; ring
    rw [e, mink_comm w n, hw]; ring
  have hp0 : (cols r₁ r₂ r₃ (shift n w)).det = 0 := by
    apply Matrix.exists_vecMul_eq_zero_iff.mp
    refine ⟨![-n.t, n.x, n.y, n.z], ?_, ?_⟩
    · intro h0
      have ht := congrFun h0 0
      have hx := congrFun h0 1
      have hy := congrFun h0 2
      have hz := congrFun h0 3
      simp at ht hx hy hz
      simp only [mink, ht, hx, hy, hz] at hn
      simp at hn
    · have o₁' := o₁
      have o₂' := o₂
      have o₃' := o₃
      have hpn' := hpn
      simp only [mink] at o₁' o₂' o₃'
      simp only [shift, mink] at hpn'
      ext j
      fin_cases j
      · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, cols, coord]; linear_combination o₁'
      · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, cols, coord]; linear_combination o₂'
      · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, cols, coord]; linear_combination o₃'
      · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, cols, coord, shift, mink]
        linear_combination hpn'
  rw [hp0, add_zero] at hlin
  have hN8 := characteristic_norm n hodd.1 hodd.2.1 hodd.2.2.1 hodd.2.2.2
  have hle : 8 - 2 * (mink r₁ r₂ ^ 2 + mink r₁ r₃ ^ 2 + mink r₂ r₃ ^ 2) +
      2 * mink r₁ r₂ * mink r₁ r₃ * mink r₂ r₃ ≤ 8 := by
    generalize mink r₁ r₂ = a at a0 a1 ⊢
    generalize mink r₁ r₃ = b at b0 b1 ⊢
    generalize mink r₂ r₃ = c at c0 c1 ⊢
    interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num
  rw [hlin] at hsq hind
  generalize (cols r₁ r₂ r₃ w).det = D at hsq hind
  generalize hd3 : 8 - 2 * (mink r₁ r₂ ^ 2 + mink r₁ r₃ ^ 2 + mink r₂ r₃ ^ 2) +
      2 * mink r₁ r₂ * mink r₁ r₃ * mink r₂ r₃ = d3 at hsq hle
  generalize mink n n = M at hn hN8 hsq hind ⊢
  have hD0 : D ≠ 0 := fun h => hind (by rw [h, mul_zero])
  have hk : 1 ≤ D ^ 2 := by
    rcases lt_trichotomy D 0 with h | h | h
    · nlinarith
    · exact absurd h hD0
    · nlinarith
  have key : d3 = -M * D ^ 2 := by
    have hM0 : M ≠ 0 := by omega
    have : M * (d3 + M * D ^ 2) = 0 := by linear_combination -hsq
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hM0
    · linarith
  have hNle : -M ≤ d3 := by rw [key]; nlinarith
  have hM6 : M = -6 := by omega
  refine ⟨hM6, ?_⟩
  rw [hM6] at key
  generalize D ^ 2 = k at key hk
  have h6 : d3 = 6 := by omega
  rw [h6] at hd3
  generalize mink r₁ r₂ = a at a0 a1 hd3 ⊢
  generalize mink r₁ r₃ = b at b0 b1 hd3 ⊢
  generalize mink r₂ r₃ = c at c0 c1 hd3 ⊢
  revert hd3
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num

/-- **In the chamber the selected point is `K`.** With the hypotheses of `selection` and `n` in the chamber
`x ≥ y ≥ z ≥ 0`, `t ≥ x + y + z`, `n = K`. -/
theorem selection_chamber (n w r₁ r₂ r₃ : V) (hodd : Odd n.t ∧ Odd n.x ∧ Odd n.y ∧ Odd n.z)
    (hn : mink n n < 0) (hw : mink n w = 1) (h₁ : mink r₁ r₁ = 2) (h₂ : mink r₂ r₂ = 2)
    (h₃ : mink r₃ r₃ = 2) (o₁ : mink r₁ n = 0) (o₂ : mink r₂ n = 0) (o₃ : mink r₃ n = 0)
    (hind : (cols r₁ r₂ r₃ n).det ≠ 0) (c₁ : n.y ≤ n.x) (c₂ : n.z ≤ n.y) (c₃ : 0 ≤ n.z)
    (c₄ : n.x + n.y + n.z ≤ n.t) : n = K :=
  chamber_characteristic n c₁ c₂ c₃ c₄ hodd.2.2.2
    (selection n w r₁ r₂ r₃ hodd hn hw h₁ h₂ h₃ o₁ o₂ o₃ hind).1

/-- `K` meets the hypotheses, with the roots `e₁ − e₂`, `e₂ − e₃`, `W` and `w = (0; 1, 0, 0)`. -/
theorem selection_K : (Odd K.t ∧ Odd K.x ∧ Odd K.y ∧ Odd K.z) ∧ mink K K < 0 ∧ mink K ⟨0, 1, 0, 0⟩ = 1 ∧
    mink α₁ α₁ = 2 ∧ mink α₂ α₂ = 2 ∧ mink W W = 2 ∧ mink α₁ K = 0 ∧ mink α₂ K = 0 ∧ mink W K = 0 ∧
    (cols α₁ α₂ W K).det ≠ 0 := by
  refine ⟨⟨⟨1, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩⟩, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rw [det_four]; simp [cols, coord, α₁, α₂, W, K]

/-- **The lattice orthogonal to a primitive vector is even exactly when the vector is characteristic**, that is,
when its coordinates are odd. One way, `v · v ≡ v · n = 0`; the other, the vectors `(x; t, 0, 0)`, `(y; 0, t, 0)`,
`(z; 0, 0, t)` are orthogonal to `n = (t; x, y, z)` with norms `t² − x²`, `t² − y²`, `t² − z²`, so the coordinates
have one parity, and it is odd since `n · w = 1`. -/
theorem even_perp_iff (n : V) (hp : ∃ w, mink n w = 1) :
    (∀ v, mink v n = 0 → Even (mink v v)) ↔ Odd n.t ∧ Odd n.x ∧ Odd n.y ∧ Odd n.z := by
  constructor
  · intro he
    obtain ⟨w, hw⟩ := hp
    have ex := he ⟨n.x, n.t, 0, 0⟩ (by simp only [mink]; ring)
    have ey := he ⟨n.y, 0, n.t, 0⟩ (by simp only [mink]; ring)
    have ez := he ⟨n.z, 0, 0, n.t⟩ (by simp only [mink]; ring)
    simp only [mink, mul_zero, zero_add, add_zero, Int.even_sub, Int.even_mul, or_self] at ex ey ez
    have ht : ¬Even n.t := by
      intro h
      have : Even (mink n w) := by
        simp only [mink]
        exact ((((ex.mp h).mul_right _).add ((ey.mp h).mul_right _)).add
          ((ez.mp h).mul_right _)).sub (h.mul_right _)
      rw [hw] at this
      exact Int.not_even_one this
    simp only [← Int.not_even_iff_odd]
    exact ⟨ht, fun h => ht (ex.mpr h), fun h => ht (ey.mpr h), fun h => ht (ez.mpr h)⟩
  · intro hodd v hv
    have := (characteristic_iff n).mpr hodd v
    rwa [hv, sub_zero] at this

/-- An involution of `V`, as a permutation. -/
def invol (f : V → V) (h : Function.Involutive f) : V ≃ V := ⟨f, f, h, h⟩

@[simp] theorem invol_apply (f : V → V) (h : Function.Involutive f) (v : V) : invol f h v = f v := rfl

/-- Change the signs of the coordinates marked `true`. -/
def signs (b₀ b₁ b₂ b₃ : Bool) (v : V) : V :=
  ⟨bif b₀ then -v.t else v.t, bif b₁ then -v.x else v.x, bif b₂ then -v.y else v.y,
    bif b₃ then -v.z else v.z⟩

theorem signs_involutive (b₀ b₁ b₂ b₃ : Bool) : Function.Involutive (signs b₀ b₁ b₂ b₃) := by
  intro v; cases v; cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [signs]

theorem mink_signs (b₀ b₁ b₂ b₃ : Bool) (v w : V) :
    mink (signs b₀ b₁ b₂ b₃ v) (signs b₀ b₁ b₂ b₃ w) = mink v w := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> simp only [signs, mink, Bool.cond_true, Bool.cond_false] <;> ring

theorem cond_abs (a : ℤ) : (bif decide (a < 0) then -a else a) = |a| := by
  by_cases h : a < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (not_lt.mp h)]

/-- The automorphism that makes the coordinates of `n` nonnegative. -/
def absPerm (n : V) : V ≃ V :=
  invol (signs (decide (n.t < 0)) (decide (n.x < 0)) (decide (n.y < 0)) (decide (n.z < 0)))
    (signs_involutive _ _ _ _)

theorem absPerm_self (n : V) : absPerm n n = ⟨|n.t|, |n.x|, |n.y|, |n.z|⟩ := by
  simp only [absPerm, invol_apply, signs, cond_abs]

theorem mink_absPerm (n v w : V) : mink (absPerm n v) (absPerm n w) = mink v w := mink_signs _ _ _ _ v w

/-- The reflection in the weak root, `v ↦ v − (v · W) W`. -/
def reflectW (v : V) : V := ⟨v.t - mink v W, v.x - mink v W, v.y - mink v W, v.z - mink v W⟩

theorem reflectW_involutive : Function.Involutive reflectW := by
  intro v; ext <;> simp only [reflectW, mink, W] <;> ring

theorem mink_reflectW (v w : V) : mink (reflectW v) (reflectW w) = mink v w := by
  simp only [reflectW, mink, W]; ring

/-- **Every timelike vector is carried by the integer Lorentz group into the chamber** `x, y, z ≥ 0`,
`x + y + z ≤ t`: change signs, and while `x + y + z > t` reflect in `W`, which lowers `|t|` (Vinberg's reduction).
Here `k` bounds `|t|`. -/
theorem reduce (k : ℕ) : ∀ n : V, n.t.natAbs ≤ k → mink n n < 0 →
    ∃ g : V ≃ V, (∀ v w, mink (g v) (g w) = mink v w) ∧
      0 ≤ (g n).x ∧ 0 ≤ (g n).y ∧ 0 ≤ (g n).z ∧ (g n).x + (g n).y + (g n).z ≤ (g n).t := by
  induction k with
  | zero =>
    intro n hk hn
    have ht : n.t = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hk)
    simp only [mink, ht] at hn
    exfalso
    nlinarith [mul_self_nonneg n.x, mul_self_nonneg n.y, mul_self_nonneg n.z]
  | succ k ih =>
    intro n hk hn
    by_cases hc : |n.x| + |n.y| + |n.z| ≤ |n.t|
    · refine ⟨absPerm n, mink_absPerm n, ?_⟩
      rw [absPerm_self]
      exact ⟨abs_nonneg _, abs_nonneg _, abs_nonneg _, hc⟩
    · have hq : (reflectW (absPerm n n)).t = 2 * |n.t| - (|n.x| + |n.y| + |n.z|) := by
        rw [absPerm_self]; simp only [reflectW, mink, W]; ring
      have hqn : mink (reflectW (absPerm n n)) (reflectW (absPerm n n)) = mink n n := by
        rw [mink_reflectW, mink_absPerm]
      have hn' : n.x * n.x + n.y * n.y + n.z * n.z < n.t * n.t := by simp only [mink] at hn; linarith
      have hx : |n.x| < |n.t| := sq_lt_sq.mp (by nlinarith [mul_self_nonneg n.y, mul_self_nonneg n.z])
      have hy : |n.y| < |n.t| := sq_lt_sq.mp (by nlinarith [mul_self_nonneg n.x, mul_self_nonneg n.z])
      have hz : |n.z| < |n.t| := sq_lt_sq.mp (by nlinarith [mul_self_nonneg n.x, mul_self_nonneg n.y])
      have hlt : |(reflectW (absPerm n n)).t| < |n.t| := by
        rw [hq, abs_lt]; rw [not_le] at hc; constructor <;> linarith
      have hk' : (reflectW (absPerm n n)).t.natAbs ≤ k := by
        have h1 : ((reflectW (absPerm n n)).t.natAbs : ℤ) < (n.t.natAbs : ℤ) := by
          rw [Int.natCast_natAbs, Int.natCast_natAbs]; exact hlt
        omega
      obtain ⟨g, hg, h⟩ := ih _ hk' (by rw [hqn]; exact hn)
      refine ⟨((absPerm n).trans (invol reflectW reflectW_involutive)).trans g, fun v w => ?_, h⟩
      simp only [Equiv.trans_apply, invol_apply, hg, mink_reflectW, mink_absPerm]

/-- In the chamber `x, y, z ≥ 0`, `x + y + z ≤ t`, the only vector of norm `−6` with odd coordinates is `K`. -/
theorem chamber_K (n : V) (hodd : Odd n.t ∧ Odd n.x ∧ Odd n.y ∧ Odd n.z) (c₁ : 0 ≤ n.x) (c₂ : 0 ≤ n.y)
    (c₃ : 0 ≤ n.z) (c₄ : n.x + n.y + n.z ≤ n.t) (hN : mink n n = -6) : n = K := by
  obtain ⟨t, x, y, z⟩ := n
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hodd
  simp only [mink] at hN ha hb hc hd c₁ c₂ c₃ c₄
  have hx1 : 1 ≤ x := by omega
  have hy1 : 1 ≤ y := by omega
  have hz1 : 1 ≤ z := by omega
  have hsq : (x + y + z) * (x + y + z) ≤ t * t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr c₄) (by linarith : (0 : ℤ) ≤ t + (x + y + z))]
  have h3 : x * y + y * z + z * x ≤ 3 := by nlinarith
  have hxy := mul_le_mul_of_nonneg_left hy1 c₁
  have hxz := mul_le_mul_of_nonneg_left hz1 c₁
  have hyz := mul_le_mul_of_nonneg_left hz1 c₂
  have hyx := mul_le_mul_of_nonneg_left hx1 c₂
  have hzx := mul_le_mul_of_nonneg_left hx1 c₃
  have hzy := mul_le_mul_of_nonneg_left hy1 c₃
  have ex : x = 1 := by nlinarith
  have ey : y = 1 := by nlinarith
  have ez : z = 1 := by nlinarith
  subst ex ey ez
  have et : t = 3 := by nlinarith
  subst et
  rfl

/-- The square of the determinant of four vectors is minus the determinant of their Gram matrix. -/
theorem det_sq (a b c d : V) :
    (cols a b c d).det ^ 2 = -(Matrix.of fun i j => mink (![a, b, c, d] i) (![a, b, c, d] j)).det := by
  have heta : eta.det = -1 := by simp [eta, Matrix.det_diagonal, Fin.prod_univ_four]
  have := congrArg Matrix.det (gram_eq a b c d)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, heta] at this
  linear_combination -this

/-- An isometry keeps the determinant of four vectors up to sign. -/
theorem det_sq_isom (g : V ≃ V) (hg : ∀ v w, mink (g v) (g w) = mink v w) (a b c d : V) :
    (cols (g a) (g b) (g c) (g d)).det ^ 2 = (cols a b c d).det ^ 2 := by
  have hG : (Matrix.of fun i j => mink (![g a, g b, g c, g d] i) (![g a, g b, g c, g d] j)) =
      Matrix.of fun i j => mink (![a, b, c, d] i) (![a, b, c, d] j) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hg]
  rw [det_sq, det_sq, hG]

/-- **The selection, up to the integer Lorentz group.** Let `n` be a timelike vector that is primitive (some `w`
has `n · w = 1`), whose orthogonal lattice is even, and to which three vectors of norm `2` are orthogonal that with
`n` span a sublattice of full rank. Then an automorphism of `ℤ^{3,1}` carries `n` to `K`; there the vectors of norm
`2` orthogonal to `n` are the roots of `SU(3) × SU(2)` (`roots_perp_K`). -/
theorem selected (n : V) (hn : mink n n < 0) (hp : ∃ w, mink n w = 1)
    (he : ∀ v, mink v n = 0 → Even (mink v v))
    (hr : ∃ r₁ r₂ r₃ : V, mink r₁ r₁ = 2 ∧ mink r₂ r₂ = 2 ∧ mink r₃ r₃ = 2 ∧ mink r₁ n = 0 ∧
      mink r₂ n = 0 ∧ mink r₃ n = 0 ∧ (cols r₁ r₂ r₃ n).det ≠ 0) :
    ∃ g : V ≃ V, (∀ v w, mink (g v) (g w) = mink v w) ∧ g n = K := by
  obtain ⟨w, hw⟩ := hp
  obtain ⟨r₁, r₂, r₃, h₁, h₂, h₃, o₁, o₂, o₃, hind⟩ := hr
  obtain ⟨g, hg, c₁, c₂, c₃, c₄⟩ := reduce n.t.natAbs n le_rfl hn
  refine ⟨g, hg, ?_⟩
  have hodd := (even_perp_iff (g n) ⟨g w, by rw [hg]; exact hw⟩).mp fun v hv => by
    have := he (g.symm v) (by rw [← hg, Equiv.apply_symm_apply]; exact hv)
    rwa [← hg, Equiv.apply_symm_apply] at this
  have hind' : (cols (g r₁) (g r₂) (g r₃) (g n)).det ≠ 0 := by
    intro h0
    apply hind
    have := det_sq_isom g hg r₁ r₂ r₃ n
    rw [h0] at this
    exact pow_eq_zero_iff two_ne_zero |>.mp this.symm
  have hsel := selection (g n) (g w) (g r₁) (g r₂) (g r₃) hodd (by rw [hg]; exact hn)
    (by rw [hg]; exact hw) (by rw [hg]; exact h₁) (by rw [hg]; exact h₂) (by rw [hg]; exact h₃)
    (by rw [hg]; exact o₁) (by rw [hg]; exact o₂) (by rw [hg]; exact o₃) hind'
  exact chamber_K (g n) hodd c₁ c₂ c₃ c₄ hsel.1

/-- `K` meets the hypotheses of `selected`. -/
theorem selected_K : mink K K < 0 ∧ (∃ w, mink K w = 1) ∧ (∀ v, mink v K = 0 → Even (mink v v)) ∧
    ∃ r₁ r₂ r₃ : V, mink r₁ r₁ = 2 ∧ mink r₂ r₂ = 2 ∧ mink r₃ r₃ = 2 ∧ mink r₁ K = 0 ∧
      mink r₂ K = 0 ∧ mink r₃ K = 0 ∧ (cols r₁ r₂ r₃ K).det ≠ 0 := by
  obtain ⟨hodd, hK, hw, a₁, a₂, a₃, b₁, b₂, b₃, hdet⟩ := selection_K
  exact ⟨hK, ⟨_, hw⟩, (even_perp_iff K ⟨_, hw⟩).mpr hodd, α₁, α₂, W, a₁, a₂, a₃, b₁, b₂, b₃, hdet⟩

/-! ### The coupling of largest gap -/

/-- `2N` times the dimension of the operator of charge `v` at the coupling `n`, with `N = −n · n`:
`N (v · v) + 2 (v · n)²`, since `h̄ = (v · n)² / (2N)` and `h = v · v / 2 + h̄`. -/
def dimN (n v : V) : ℤ := -mink n n * mink v v + 2 * mink v n ^ 2

/-- **At every rational coupling some operator has dimension at most `2/3`**: for timelike `n` some `v ≠ 0` has
`3 · 2NΔ ≤ 4N`. Carry `n` into the chamber `x, y, z ≥ 0`, `x + y + z ≤ t` (`reduce`); there
`N = t² − x² − y² − z² ≥ (x + y + z)² − x² − y² − z² = 2(xy + yz + zx) ≥ 6c²` with `c` the least of `x, y, z`, and
the unit vector `e` with `e · n = c` has `2NΔ = N + 2c² ≤ 4N/3`. -/
theorem gap_le (n : V) (hn : mink n n < 0) :
    ∃ v : V, v ≠ ⟨0, 0, 0, 0⟩ ∧ 3 * dimN n v ≤ 4 * -mink n n := by
  obtain ⟨g, hg, c₁, c₂, c₃, c₄⟩ := reduce n.t.natAbs n le_rfl hn
  have hN : mink n n = mink (g n) (g n) := (hg n n).symm
  have key : ∀ e : V, mink e e = 1 → 6 * mink e (g n) ^ 2 ≤ -mink (g n) (g n) →
      ∃ v : V, v ≠ ⟨0, 0, 0, 0⟩ ∧ 3 * dimN n v ≤ 4 * -mink n n := by
    intro e he hle
    have h1 : mink (g.symm e) (g.symm e) = 1 := by rw [← hg, Equiv.apply_symm_apply, he]
    have h2 : mink (g.symm e) n = mink e (g n) := by rw [← hg, Equiv.apply_symm_apply]
    refine ⟨g.symm e, fun h0 => ?_, ?_⟩
    · rw [h0] at h1; simp [mink] at h1
    · simp only [dimN, h1, h2, hN]; linarith
  have pick : ∀ c : ℤ, 0 ≤ c → c ≤ (g n).x → c ≤ (g n).y → c ≤ (g n).z → 6 * c ^ 2 ≤ -mink (g n) (g n) := by
    intro c hc0 hcx hcy hcz
    have hxy := mul_le_mul hcx hcy hc0 c₁
    have hyz := mul_le_mul hcy hcz hc0 c₂
    have hzx := mul_le_mul hcz hcx hc0 c₃
    have hT : ((g n).x + (g n).y + (g n).z) * ((g n).x + (g n).y + (g n).z) ≤ (g n).t * (g n).t :=
      mul_self_le_mul_self (by linarith) c₄
    simp only [mink]; nlinarith
  have ex : mink ⟨0, 1, 0, 0⟩ (g n) = (g n).x := by simp [mink]
  have ey : mink ⟨0, 0, 1, 0⟩ (g n) = (g n).y := by simp [mink]
  have ez : mink ⟨0, 0, 0, 1⟩ (g n) = (g n).z := by simp [mink]
  rcases le_total (g n).x (g n).y with hxy | hxy
  · rcases le_total (g n).x (g n).z with hxz | hxz
    · exact key _ rfl (by rw [ex]; exact pick _ c₁ le_rfl hxy hxz)
    · exact key _ rfl (by rw [ez]; exact pick _ c₃ hxz (hxz.trans hxy) le_rfl)
  · rcases le_total (g n).y (g n).z with hyz | hyz
    · exact key _ rfl (by rw [ey]; exact pick _ c₂ hxy le_rfl hyz)
    · exact key _ rfl (by rw [ez]; exact pick _ c₃ (hyz.trans hxy) hyz le_rfl)

/-- **At `K` every operator has dimension at least `2/3`.** Here `2NΔ = 6 (v · v) + 2 (v · K)²`, so the claim is
`F = 3 (v · v) + (v · K)² ≥ 4` for `v ≠ 0`. `F` is positive definite (`2F` is a sum of squares), even since `K` is
characteristic, and `F ≡ (v · K)² (mod 3)` is never `2`. -/
theorem gap_K (v : V) (hv : v ≠ ⟨0, 0, 0, 0⟩) : 4 * -mink K K ≤ 3 * dimN K v := by
  have hF : 3 * dimN K v - 4 * -mink K K = 6 * (3 * mink v v + mink v K ^ 2 - 4) := by
    simp only [dimN, K_norm]; ring
  suffices h : 4 ≤ 3 * mink v v + mink v K ^ 2 by linarith
  have hpos : 0 < 3 * mink v v + mink v K ^ 2 := by
    obtain ⟨t, x, y, z⟩ := v
    have e : 2 * (3 * mink ⟨t, x, y, z⟩ ⟨t, x, y, z⟩ + mink ⟨t, x, y, z⟩ K ^ 2) =
        3 * (2 * t - (x + y + z)) ^ 2 + (x + y + z) ^ 2 + 2 * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by
      simp only [mink, K]; ring
    by_contra hle
    push Not at hle
    have q1 := sq_nonneg (2 * t - (x + y + z))
    have q2 := sq_nonneg (x + y + z)
    have q3 := sq_nonneg (x - y)
    have q4 := sq_nonneg (y - z)
    have q5 := sq_nonneg (z - x)
    have s1 : x + y + z = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have s2 : x - y = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have s3 : y - z = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have s4 : 2 * t - (x + y + z) = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    exact hv (by ext <;> simp only <;> linarith)
  have heven : Even (3 * mink v v + mink v K ^ 2) := by
    obtain ⟨k, hk⟩ := K_characteristic v
    have e : 3 * mink v v + mink v K ^ 2 = 3 * (k + k) + mink v K * (mink v K + 1) + 2 * mink v K := by
      rw [← hk]; ring
    rw [e]
    exact (((show Even (k + k) from ⟨k, rfl⟩).mul_left 3).add (Int.even_mul_succ_self _)).add (even_two_mul _)
  have hne2 : 3 * mink v v + mink v K ^ 2 ≠ 2 := by
    intro h
    have h3 := congrArg (Int.cast : ℤ → ZMod 3) h
    push_cast at h3
    have z3 : (3 : ZMod 3) = 0 := rfl
    rw [z3, zero_mul, zero_add] at h3
    revert h3
    generalize ((mink v K : ℤ) : ZMod 3) = a
    revert a
    decide
  obtain ⟨r, hr⟩ := heven
  omega

/-- **Up to the integer Lorentz group, `K` is the only primitive coupling with no operator below `2/3`.** If `n` is
timelike and primitive and every operator at `n` has dimension at least `2/3`, an automorphism of `ℤ^{3,1}` carries `n`
to `K`. In the chamber the three unit vectors give `6x², 6y², 6z² ≥ N`, so `6xy, 6yz, 6zx ≥ N`, while
`N ≥ 2(xy + yz + zx)`: all are equalities, so `x = y = z`, `t = 3x`, and primitivity gives `x = 1`. -/
theorem gap_eq (n : V) (hn : mink n n < 0) (hp : ∃ w, mink n w = 1)
    (hgap : ∀ v : V, v ≠ ⟨0, 0, 0, 0⟩ → 4 * -mink n n ≤ 3 * dimN n v) :
    ∃ g : V ≃ V, (∀ v w, mink (g v) (g w) = mink v w) ∧ g n = K := by
  obtain ⟨g, hg, c₁, c₂, c₃, c₄⟩ := reduce n.t.natAbs n le_rfl hn
  refine ⟨g, hg, ?_⟩
  have hN : mink n n = mink (g n) (g n) := (hg n n).symm
  have unit : ∀ e : V, mink e e = 1 → -mink (g n) (g n) ≤ 6 * mink e (g n) ^ 2 := by
    intro e he
    have h1 : mink (g.symm e) (g.symm e) = 1 := by rw [← hg, Equiv.apply_symm_apply, he]
    have h2 : mink (g.symm e) n = mink e (g n) := by rw [← hg, Equiv.apply_symm_apply]
    have := hgap (g.symm e) (fun h0 => by rw [h0] at h1; simp [mink] at h1)
    simp only [dimN, h1, h2, hN] at this
    linarith
  have ux := unit ⟨0, 1, 0, 0⟩ rfl
  have uy := unit ⟨0, 0, 1, 0⟩ rfl
  have uz := unit ⟨0, 0, 0, 1⟩ rfl
  obtain ⟨w, hw⟩ := hp
  have hw' : mink (g n) (g w) = 1 := by rw [hg]; exact hw
  rw [hN] at hn
  generalize g n = m at *
  generalize g w = w' at *
  obtain ⟨t, x, y, z⟩ := m
  simp only [mink] at ux uy uz hn hw' c₁ c₂ c₃ c₄ ⊢
  simp only [zero_mul, one_mul, add_zero, zero_add, sub_zero] at ux uy uz
  have hNpos : 0 < t * t - x * x - y * y - z * z := by linarith
  have hT : (x + y + z) * (x + y + z) ≤ t * t := mul_self_le_mul_self (by linarith) c₄
  have p6 : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → t * t - x * x - y * y - z * z ≤ 6 * a ^ 2 →
      t * t - x * x - y * y - z * z ≤ 6 * b ^ 2 → t * t - x * x - y * y - z * z ≤ 6 * (a * b) := by
    intro a b ha hb haN hbN
    by_contra h
    push Not at h
    have h1 : (6 * (a * b)) * (6 * (a * b)) <
        (t * t - x * x - y * y - z * z) * (t * t - x * x - y * y - z * z) :=
      mul_self_lt_mul_self (by positivity) h
    have h2 := mul_le_mul haN hbN hNpos.le (by positivity)
    nlinarith
  have hxy := p6 x y c₁ c₂ (by linarith) (by linarith)
  have hyz := p6 y z c₂ c₃ (by linarith) (by linarith)
  have hzx := p6 z x c₃ c₁ (by linarith) (by linarith)
  have e1 : 6 * (x * y) = t * t - x * x - y * y - z * z := by nlinarith
  have e2 : 6 * (y * z) = t * t - x * x - y * y - z * z := by nlinarith
  have hx0 : 0 < x := by
    rcases c₁.lt_or_eq with h | h
    · exact h
    · subst h; nlinarith
  have hy0 : 0 < y := by
    rcases c₂.lt_or_eq with h | h
    · exact h
    · subst h; nlinarith
  have hz0 : 0 < z := by
    rcases c₃.lt_or_eq with h | h
    · exact h
    · subst h; nlinarith
  have exy : x = y := by
    apply le_antisymm
    · by_contra h; push Not at h; nlinarith [mul_lt_mul_of_pos_left h hy0]
    · by_contra h; push Not at h; nlinarith [mul_lt_mul_of_pos_left h hx0]
  subst exy
  have eyz : x = z := by
    apply le_antisymm
    · by_contra h; push Not at h; nlinarith [mul_lt_mul_of_pos_left h hz0]
    · by_contra h; push Not at h; nlinarith [mul_lt_mul_of_pos_left h hx0]
  subst eyz
  have et : t = 3 * x := by nlinarith
  subst et
  have h1 : x * (w'.x + w'.y + w'.z - 3 * w'.t) = 1 := by linarith
  have hx1 := Int.eq_one_of_mul_eq_one_right hx0.le h1
  subst hx1
  rfl

/-- **Up to the integer Lorentz group, `K` is the coupling of largest gap among the rational points**: every timelike
`n` has an operator of dimension at most `2/3`, every operator at `K` has dimension at least `2/3`, and a primitive
`n` where none is below `2/3` is carried to `K`. The case of rank `4` of Bavard's Théorème 1 (Comment. Math. Helv. 82
(2007)), at the rational points. -/
theorem max_gap :
    (∀ n : V, mink n n < 0 → ∃ v : V, v ≠ ⟨0, 0, 0, 0⟩ ∧ 3 * dimN n v ≤ 4 * -mink n n) ∧
    (∀ v : V, v ≠ ⟨0, 0, 0, 0⟩ → 4 * -mink K K ≤ 3 * dimN K v) ∧
    ∀ n : V, mink n n < 0 → (∃ w, mink n w = 1) →
      (∀ v : V, v ≠ ⟨0, 0, 0, 0⟩ → 4 * -mink n n ≤ 3 * dimN n v) →
      ∃ g : V ≃ V, (∀ v w, mink (g v) (g w) = mink v w) ∧ g n = K :=
  ⟨gap_le, gap_K, gap_eq⟩

/-- **Of the nine Bianchi universes of class number one, only the Picard universe has a unimodular lattice.** The
binary Hermitian forms over `ℚ(√−d)` with the form `−det` are the rational quadratic space `⟨−1, 1, 1, d⟩`. A lattice in
it, with the form scaled by any `c`, has Gram matrix `c Pᵀ diag(−1, 1, 1, d) P` for a rational `P`, of determinant
`−d (c² det P)²`. If that is `±1`, then `d` is a square, and of `1, 2, 3, 7, 11, 19, 43, 67, 163` only `1` is. -/
theorem unimodular_bianchi (d : ℕ) (hd : d ∈ ({1, 2, 3, 7, 11, 19, 43, 67, 163} : Finset ℕ)) (c : ℚ)
    (P : Matrix (Fin 4) (Fin 4) ℚ)
    (h : (c • (P.transpose * Matrix.diagonal ![-1, 1, 1, (d : ℚ)] * P)).det = 1 ∨
      (c • (P.transpose * Matrix.diagonal ![-1, 1, 1, (d : ℚ)] * P)).det = -1) : d = 1 := by
  have hdet : (c • (P.transpose * Matrix.diagonal ![-1, 1, 1, (d : ℚ)] * P)).det =
      -((d : ℚ) * (c ^ 2 * P.det) ^ 2) := by
    rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
      Fin.prod_univ_four]
    simp; ring
  rw [hdet] at h
  have hsq : IsSquare (d : ℚ) := by
    rcases h with h | h
    · exfalso
      nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℚ) ≤ d) (sq_nonneg (c ^ 2 * P.det))]
    · have h1 : (d : ℚ) * (c ^ 2 * P.det) ^ 2 = 1 := by linarith
      refine ⟨(c ^ 2 * P.det)⁻¹, ?_⟩
      rw [eq_inv_of_mul_eq_one_left h1, sq, mul_inv]
  rw [Rat.isSquare_natCast_iff] at hsq
  obtain ⟨r, hr⟩ := hsq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  have hr13 : r ≤ 13 := by
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> nlinarith
  interval_cases r <;> omega

/-- **The family `S(U(m) × U(n))`**: for `2 ≤ m ≤ n` and `z = ±1`, the conditions `m ∣ 1 + nz` and `n ∣ 1 + mz`
leave only `m = 2`, `n = 3`, `z = 1`. -/
theorem family {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (z : ℤ) (hz : z = 1 ∨ z = -1)
    (h1 : (m : ℤ) ∣ 1 + n * z) (h2 : (n : ℤ) ∣ 1 + m * z) : m = 2 ∧ n = 3 ∧ z = 1 := by
  have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
  have hmn' : (m : ℤ) ≤ n := by exact_mod_cast hmn
  rcases hz with rfl | rfl
  · obtain ⟨k, hk⟩ := h2
    have hk1 : k = 1 := by
      rcases lt_trichotomy k 1 with hlt | heq | hgt
      · have : (n : ℤ) * k ≤ 0 := by nlinarith
        linarith
      · exact heq
      · have : (n : ℤ) * k ≥ n * 2 := by nlinarith
        linarith
    subst hk1
    have hn : (n : ℤ) = m + 1 := by linarith
    rw [hn] at h1
    have h3 : (m : ℤ) ∣ 2 := by
      have : (1 : ℤ) + (↑m + 1) * 1 = m + 2 := by ring
      rw [this] at h1
      exact (Int.dvd_add_right (dvd_refl _)).mp h1
    have h4 : (m : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h3
    refine ⟨by omega, by omega, rfl⟩
  · obtain ⟨k, hk⟩ := h2
    rcases lt_or_ge k 0 with hlt | hge
    · have : (n : ℤ) * k ≤ -n := by nlinarith
      linarith
    · have : (0 : ℤ) ≤ n * k := by positivity
      linarith

/-! ### The ninth universe

The universe `ℚ(√−7)` acts on the binary Hermitian forms over its integers, with the form `−2 det`. That lattice is
`V` with `v · w − (v · K)(w · K)` (`herm7_form`). In it every primitive timelike vector with three independent roots
orthogonal to it has norm `−42`, its roots span `A₂ + A₁`, and its products with the lattice are multiples of `7`
(`selected7`); `K` is such a vector (`selected7_K`), and up to isometry the only one (`selected7_unique`). It is
also the extreme form: it attains Hermite's bound over `ℤ[ω]`, and up to isometry only its multiples do among the
positive integral forms (`K_extreme`, `extreme7_unique`). -/

/-- A binary Hermitian form `[[a, b], [b̄, c]]` over the integers of `ℚ(√−7)`, with `a, c ∈ ℤ` and `b = x + yω`,
`ω = (1 + √−7)/2`. -/
@[ext]
structure Herm7 where
  a : ℤ
  c : ℤ
  x : ℤ
  y : ℤ

/-- The form `−2 det`, polarised. -/
def Herm7.form (S T : Herm7) : ℤ :=
  -(S.a * T.c + T.a * S.c) + 2 * S.x * T.x + S.x * T.y + T.x * S.y + 4 * S.y * T.y

/-- `|x + yω|² = x² + xy + 2y²`, with `ω = (1 + √−7)/2`. -/
theorem Herm7.normSq (x y : ℤ) :
    Complex.normSq ((x : ℂ) + y * ((1 + Real.sqrt 7 * Complex.I) / 2)) = ((x ^ 2 + x * y + 2 * y ^ 2 : ℤ) : ℝ) := by
  have h7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
  have e : (x : ℂ) + y * ((1 + Real.sqrt 7 * Complex.I) / 2) = ⟨x + y / 2, y * Real.sqrt 7 / 2⟩ := by
    apply Complex.ext <;> simp <;> ring
  rw [e, Complex.normSq_mk]
  push_cast
  linear_combination (y : ℝ) ^ 2 / 4 * h7

/-- **The form is `−2 det`**: `−2 (ac − |b|²)`, with `|x + yω|² = x² + xy + 2y²` (`Herm7.normSq`). -/
theorem Herm7.form_self (S : Herm7) : S.form S = -2 * (S.a * S.c - (S.x ^ 2 + S.x * S.y + 2 * S.y ^ 2)) := by
  simp only [Herm7.form]; ring

/-- **A Hermitian form orthogonal to a timelike one is spacelike or zero.** With `S = (a, c, x, y)`,
`T = (a', c', x', y')` and `P = 2x² + 2xy + 4y² = 2|b|²`, `T · S = 0` gives
`2ac (T · T) = (2ac − P(x, y)) P(x', y') + 7(xy' − x'y)² + (ac' − a'c)²`, and `S · S < 0` gives `2ac > P(x, y) ≥ 0`. -/
theorem Herm7.nonneg_of_perp {S T : Herm7} (hS : S.form S < 0) (hT : T.form S = 0) :
    0 ≤ T.form T ∧ (T.form T = 0 → T = ⟨0, 0, 0, 0⟩) := by
  obtain ⟨a, c, x, y⟩ := S
  obtain ⟨a', c', x', y'⟩ := T
  simp only [Herm7.form] at hS hT ⊢
  have hP : 0 ≤ 2 * x * x + x * y + x * y + 4 * y * y := by
    nlinarith [sq_nonneg x, sq_nonneg (x + y), sq_nonneg y]
  have hP' : 0 ≤ 2 * x' * x' + x' * y' + x' * y' + 4 * y' * y' := by
    nlinarith [sq_nonneg x', sq_nonneg (x' + y'), sq_nonneg y']
  have hA : 0 < 2 * (a * c) - (2 * x * x + x * y + x * y + 4 * y * y) := by linarith
  have hac : 0 < a * c := by linarith
  have key : 2 * (a * c) * (-(a' * c' + a' * c') + 2 * x' * x' + x' * y' + x' * y' + 4 * y' * y') =
      (2 * (a * c) - (2 * x * x + x * y + x * y + 4 * y * y)) * (2 * x' * x' + x' * y' + x' * y' + 4 * y' * y') +
        7 * (x * y' - x' * y) ^ 2 + (a * c' - a' * c) ^ 2 := by
    linear_combination (2 * x' * x + x' * y + x * y' + 4 * y' * y + a * c' + a' * c) * hT
  have h0 : 0 ≤ 2 * (a * c) * (-(a' * c' + a' * c') + 2 * x' * x' + x' * y' + x' * y' + 4 * y' * y') := by
    rw [key]
    nlinarith [mul_nonneg hA.le hP', sq_nonneg (x * y' - x' * y), sq_nonneg (a * c' - a' * c)]
  refine ⟨by nlinarith, fun h => ?_⟩
  · rw [h, mul_zero] at key
    have e1 : (2 * (a * c) - (2 * x * x + x * y + x * y + 4 * y * y)) *
        (2 * x' * x' + x' * y' + x' * y' + 4 * y' * y') = 0 := by
      nlinarith [mul_nonneg hA.le hP', sq_nonneg (x * y' - x' * y), sq_nonneg (a * c' - a' * c)]
    have e2 : (a * c' - a' * c) ^ 2 = 0 := by
      nlinarith [mul_nonneg hA.le hP', sq_nonneg (x * y' - x' * y), sq_nonneg (a * c' - a' * c)]
    have hP0 : 2 * x' * x' + x' * y' + x' * y' + 4 * y' * y' = 0 := by
      rcases mul_eq_zero.mp e1 with h1 | h1
      · linarith
      · exact h1
    have hy0 : y' ^ 2 = 0 := by nlinarith [sq_nonneg x', sq_nonneg (x' + y'), sq_nonneg y']
    have hy' : y' = 0 := (pow_eq_zero_iff two_ne_zero).mp hy0
    subst hy'
    have hx0 : x' ^ 2 = 0 := by nlinarith [sq_nonneg x']
    have hx' : x' = 0 := (pow_eq_zero_iff two_ne_zero).mp hx0
    subst hx'
    have e3 : a * c' - a' * c = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp e2
    have e4 : a * c' = 0 := by linarith
    have e5 : a' * c = 0 := by linarith
    have ha : a ≠ 0 := by rintro rfl; simp at hac
    have hc : c ≠ 0 := by rintro rfl; simp at hac
    have hc' : c' = 0 := (mul_eq_zero.mp e4).resolve_left ha
    have ha' : a' = 0 := (mul_eq_zero.mp e5).resolve_right hc
    subst hc' ha'
    rfl

/-- The form of the ninth universe on `V`: `v · w − (v · K)(w · K)`. -/
def mink7 (v w : V) : ℤ := mink v w - mink v K * mink w K

theorem mink7_comm (v w : V) : mink7 v w = mink7 w v := by
  simp only [mink7, mink]; ring

/-- The coordinates `(t; x, y, z) ↦ (3t − x − z, 3t − y − z, z − 2t, t)`. -/
def toHerm7 (v : V) : Herm7 := ⟨3 * v.t - v.x - v.z, 3 * v.t - v.y - v.z, v.z - 2 * v.t, v.t⟩

/-- Their inverse. -/
def ofHerm7 (S : Herm7) : V := ⟨S.y, -S.a - S.x + S.y, -S.c - S.x + S.y, S.x + 2 * S.y⟩

theorem ofHerm7_toHerm7 (v : V) : ofHerm7 (toHerm7 v) = v := by
  ext <;> simp [ofHerm7, toHerm7] <;> ring

theorem toHerm7_ofHerm7 (S : Herm7) : toHerm7 (ofHerm7 S) = S := by
  ext <;> simp [ofHerm7, toHerm7] <;> ring

/-- **The lattice of Hermitian forms over the integers of `ℚ(√−7)` is `V` with `v · w − (v · K)(w · K)`**: the
bijection `toHerm7` (inverse `ofHerm7`) carries one form to the other. In the Standard Model's labels that form is
`|colour|² + |isospin|² − 42Y²`. -/
theorem herm7_form (v w : V) : (toHerm7 v).form (toHerm7 w) = mink7 v w := by
  simp only [Herm7.form, toHerm7, mink7, mink, K]; ring

theorem toHerm7_K : toHerm7 K = ⟨7, 7, -5, 3⟩ := by
  ext <;> simp [toHerm7, K]

/-- **A vector orthogonal to a timelike vector is spacelike or zero**, for `v · w − (v · K)(w · K)`. -/
theorem mink7_nonneg_of_perp {n v : V} (hn : mink7 n n < 0) (hv : mink7 v n = 0) :
    0 ≤ mink7 v v ∧ (mink7 v v = 0 → v = ⟨0, 0, 0, 0⟩) := by
  rw [← herm7_form] at hn hv ⊢
  refine ⟨(Herm7.nonneg_of_perp hn hv).1, fun h => ?_⟩
  have := congrArg ofHerm7 ((Herm7.nonneg_of_perp hn hv).2 h)
  rw [ofHerm7_toHerm7] at this
  rw [this]
  simp [ofHerm7]

/-- Two roots orthogonal to a timelike vector have product `−1`, `0` or `1`, unless they are equal or opposite. -/
theorem root_product7 {n r s : V} (hn : mink7 n n < 0) (hr : mink7 r r = 2) (hs : mink7 s s = 2)
    (hr0 : mink7 r n = 0) (hs0 : mink7 s n = 0) (h₁ : r ≠ s) (h₂ : r ≠ -s) :
    -1 ≤ mink7 r s ∧ mink7 r s ≤ 1 := by
  have hd : mink7 ⟨r.t - s.t, r.x - s.x, r.y - s.y, r.z - s.z⟩ n = 0 := by
    simp only [mink7, mink] at hr0 hs0 ⊢; linear_combination hr0 - hs0
  have he : mink7 ⟨r.t + s.t, r.x + s.x, r.y + s.y, r.z + s.z⟩ n = 0 := by
    simp only [mink7, mink] at hr0 hs0 ⊢; linear_combination hr0 + hs0
  have dd : mink7 ⟨r.t - s.t, r.x - s.x, r.y - s.y, r.z - s.z⟩ ⟨r.t - s.t, r.x - s.x, r.y - s.y, r.z - s.z⟩ =
      4 - 2 * mink7 r s := by
    simp only [mink7, mink] at hr hs ⊢; linear_combination hr + hs
  have ee : mink7 ⟨r.t + s.t, r.x + s.x, r.y + s.y, r.z + s.z⟩ ⟨r.t + s.t, r.x + s.x, r.y + s.y, r.z + s.z⟩ =
      4 + 2 * mink7 r s := by
    simp only [mink7, mink] at hr hs ⊢; linear_combination hr + hs
  obtain ⟨d0, d1⟩ := mink7_nonneg_of_perp hn hd
  obtain ⟨e0, e1⟩ := mink7_nonneg_of_perp hn he
  have dne : 4 - 2 * mink7 r s ≠ 0 := fun h => h₁ (by
    have := d1 (dd.trans h)
    simp only [V.mk.injEq] at this
    ext <;> linarith [this.1, this.2.1, this.2.2.1, this.2.2.2])
  have ene : 4 + 2 * mink7 r s ≠ 0 := fun h => h₂ (by
    have := e1 (ee.trans h)
    simp only [V.mk.injEq] at this
    ext <;> simp only [neg_t, neg_x, neg_y, neg_z] <;> linarith [this.1, this.2.1, this.2.2.1, this.2.2.2])
  rw [dd] at d0
  rw [ee] at e0
  omega

/-- The Gram matrix of `v · w − (v · K)(w · K)`, of determinant `−7`. -/
def eta7 : Matrix (Fin 4) (Fin 4) ℤ := !![-10, 3, 3, 3; 3, 0, -1, -1; 3, -1, 0, -1; 3, -1, -1, 0]

theorem eta7_det : eta7.det = -7 := by
  rw [det_four]; simp [eta7]

theorem gram_eq7 (a b c d : V) :
    Matrix.transpose (cols a b c d) * eta7 * cols a b c d =
      Matrix.of fun i j => mink7 (![a, b, c, d] i) (![a, b, c, d] j) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cols, coord, eta7, Matrix.mul_apply, Fin.sum_univ_four, mink7, mink, K] <;> ring

/-- `(n · u) n − (n · n) u`, orthogonal to `n`. -/
def shift7 (n u : V) : V :=
  ⟨mink7 n u * n.t - mink7 n n * u.t, mink7 n u * n.x - mink7 n n * u.x, mink7 n u * n.y - mink7 n n * u.y,
    mink7 n u * n.z - mink7 n n * u.z⟩

/-- `7w + (w · K) K`, whose product with every `n` is `7 (n · w)`. -/
def seven (w : V) : V := ⟨7 * w.t + 3 * mink w K, 7 * w.x + mink w K, 7 * w.y + mink w K, 7 * w.z + mink w K⟩

theorem mink7_seven (n w : V) : mink7 n (seven w) = 7 * mink n w := by
  simp only [mink7, mink, seven, K]; ring

/-- **If every product of `n` with the lattice is a multiple of `7`, then `n · n ≡ 7s² (mod 49)`**, with
`s = n · K` in `ℤ^{3,1}`: the four products with the basis give `n = (2α + 3β + 3γ + 3δ; 3α + 8β + γ + δ, …)`, and
then `n · n − 7s² = 49(β² + γ² + δ² − α²)`. -/
theorem cong7 (n : V) (h : ∀ u, 7 ∣ mink7 n u) : 49 ∣ mink7 n n - 7 * mink n K ^ 2 := by
  obtain ⟨α, hα⟩ := h ⟨1, 0, 0, 0⟩
  obtain ⟨β, hβ⟩ := h ⟨0, 1, 0, 0⟩
  obtain ⟨γ, hγ⟩ := h ⟨0, 0, 1, 0⟩
  obtain ⟨δ, hδ⟩ := h ⟨0, 0, 0, 1⟩
  obtain ⟨t, x, y, z⟩ := n
  simp only [mink7, mink, K] at hα hβ hγ hδ ⊢
  have ht : t = 2 * α + 3 * β + 3 * γ + 3 * δ := by linarith
  have hx : x = 3 * α + 8 * β + γ + δ := by linarith
  have hy : y = 3 * α + β + 8 * γ + δ := by linarith
  have hz : z = 3 * α + β + γ + 8 * δ := by linarith
  subst ht hx hy hz
  exact ⟨β ^ 2 + γ ^ 2 + δ ^ 2 - α ^ 2, by ring⟩

/-- The squares modulo `7` are `0, 1, 2, 4`. -/
theorem sq_mod_seven (s : ℤ) : s ^ 2 % 7 = 0 ∨ s ^ 2 % 7 = 1 ∨ s ^ 2 % 7 = 2 ∨ s ^ 2 % 7 = 4 := by
  have h : s ^ 2 % 7 = (s % 7) ^ 2 % 7 := by rw [pow_two, pow_two, Int.mul_emod]
  have h0 : 0 ≤ s % 7 := Int.emod_nonneg s (by norm_num)
  have h1 : s % 7 < 7 := Int.emod_lt_of_pos s (by norm_num)
  rw [h]
  generalize s % 7 = r at h0 h1
  interval_cases r <;> norm_num

/-- The five cases left by the Gram determinant in `selected7`. -/
def Cases7 (M e D : ℤ) : Prop :=
  (M = -7 ∧ e = 4 ∧ (D = 2 ∨ D = -2)) ∨ (M = -28 ∧ e = 4 ∧ (D = 4 ∨ D = -4)) ∨
    (M = -42 ∧ e = 6 ∧ (D = 6 ∨ D = -6)) ∨ (M = -14 ∧ e = 8 ∧ (D = 4 ∨ D = -4)) ∨
    (M = -56 ∧ e = 8 ∧ (D = 8 ∨ D = -8))

/-- The arithmetic of `selected7`: `−7D² = M e` and `7D = M E`, with `M < 0`, `D ≠ 0` and `e ∈ {0, 4, 6, 8}`, give
`M E² = −7e`, so `E² ∣ 7e`, which leaves five cases. -/
theorem arith7 {M D E e : ℤ} (hM : M < 0) (hD : D ≠ 0) (hsq : -7 * D ^ 2 = M * e) (hE : 7 * D = M * E)
    (he : e = 0 ∨ e = 4 ∨ e = 6 ∨ e = 8) : Cases7 M e D := by
  have hM0 : M ≠ 0 := by omega
  have key : M * E ^ 2 = -7 * e := by
    have h' : M * (M * E ^ 2 + 7 * e) = 0 := by
      linear_combination (-(7 * D + M * E)) * hE - 7 * hsq
    rcases mul_eq_zero.mp h' with h | h
    · exact absurd h hM0
    · linarith
  have hE0 : E ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hE
    omega
  have he' : e = 4 ∨ e = 6 ∨ e = 8 := by
    rcases he with h | h | h | h
    · rw [h, mul_zero] at key
      exact absurd key (mul_ne_zero hM0 (pow_ne_zero 2 hE0))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hEsq : E ^ 2 ≤ 56 := by
    have h1 : 0 ≤ -(M + 1) * E ^ 2 := mul_nonneg (by omega) (sq_nonneg E)
    rcases he' with h | h | h <;> rw [h] at key <;> nlinarith
  have hEl : -7 ≤ E := by nlinarith
  have hEu : E ≤ 7 := by nlinarith
  clear hsq he hEsq
  unfold Cases7
  rw [sq] at key
  interval_cases E <;> rcases he' with h | h | h <;> subst h <;> omega

/-- In each case `7 ∤ D`, so `x D = M y` forces `7 ∣ x`. -/
theorem div7 {M e D x y : ℤ} (hc : Cases7 M e D) (h : x * D = M * y) : 7 ∣ x := by
  rcases hc with ⟨h1, -, h3 | h3⟩ | ⟨h1, -, h3 | h3⟩ | ⟨h1, -, h3 | h3⟩ | ⟨h1, -, h3 | h3⟩ |
      ⟨h1, -, h3 | h3⟩ <;> subst h1 h3 <;> omega

/-- `M ≡ 7s² (mod 49)` leaves only `M = −42`: `−1, −4, −2, −8` are not squares mod `7`, and `−6 = 1` is. -/
theorem final7 {M e D s : ℤ} (hc : Cases7 M e D) (hs : 49 ∣ M - 7 * s ^ 2)
    (hq : s ^ 2 % 7 = 0 ∨ s ^ 2 % 7 = 1 ∨ s ^ 2 % 7 = 2 ∨ s ^ 2 % 7 = 4) : M = -42 ∧ e = 6 := by
  generalize s ^ 2 = q at hs hq
  rcases hc with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;>
    subst h1 h2 <;> omega

/-- **The selection in the ninth universe.** Let `n` be primitive (some `w` has `n · w = 1` in `ℤ^{3,1}`) and
timelike for `v · w − (v · K)(w · K)`, the lattice of Hermitian forms over the integers of `ℚ(√−7)`, and let
`r₁, r₂, r₃` be vectors of norm `2` orthogonal to `n` which with `n` span a sublattice of full rank. Then
`n · n = −42`, exactly one of the products `rᵢ · rⱼ` is nonzero, and it is `±1` (the roots span `A₂ + A₁`), and every
product of `n` with the lattice is a multiple of `7`.

The Gram determinant gives `7D² = N e`, with `N = −n · n`, `D` the determinant of `r₁, r₂, r₃, n` and `e ∈ {4, 6, 8}`
that of the roots. The vector `(n · u) n − (n · n) u` is orthogonal to `n`, so `(n · u) D = −N D_u` for every `u`; at
`u = 7w + (w · K) K`, where `n · u = 7`, this and the Gram determinant give `N E² = 7e`. That leaves
`N ∈ {7, 14, 28, 42, 56}`, each with `7 ∤ D`, so `7` divides every `n · u`, and then `N/7 ≡ −s² (mod 7)`
(`cong7`) leaves `N = 42`, as `1, 2, 4, 8` are `−` non-squares mod `7` and `6` is `−1`. -/
theorem selected7 (n w r₁ r₂ r₃ : V) (hn : mink7 n n < 0) (hw : mink n w = 1) (h₁ : mink7 r₁ r₁ = 2)
    (h₂ : mink7 r₂ r₂ = 2) (h₃ : mink7 r₃ r₃ = 2) (o₁ : mink7 r₁ n = 0) (o₂ : mink7 r₂ n = 0)
    (o₃ : mink7 r₃ n = 0) (hind : (cols r₁ r₂ r₃ n).det ≠ 0) :
    mink7 n n = -42 ∧ mink7 r₁ r₂ ^ 2 + mink7 r₁ r₃ ^ 2 + mink7 r₂ r₃ ^ 2 = 1 ∧ ∀ u, 7 ∣ mink7 n u := by
  obtain ⟨n12, n12', n13, n13', n23, n23'⟩ := cols_ne hind
  obtain ⟨a0, a1⟩ := root_product7 hn h₁ h₂ o₁ o₂ n12 n12'
  obtain ⟨b0, b1⟩ := root_product7 hn h₁ h₃ o₁ o₃ n13 n13'
  obtain ⟨c0, c1⟩ := root_product7 hn h₂ h₃ o₂ o₃ n23 n23'
  -- the Gram determinant of `r₁, r₂, r₃, n`
  have hG : (Matrix.of fun i j => mink7 (![r₁, r₂, r₃, n] i) (![r₁, r₂, r₃, n] j)) =
      !![2, mink7 r₁ r₂, mink7 r₁ r₃, 0; mink7 r₁ r₂, 2, mink7 r₂ r₃, 0; mink7 r₁ r₃, mink7 r₂ r₃, 2, 0;
        0, 0, 0, mink7 n n] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h₁, h₂, h₃, o₁, o₂, o₃, mink7_comm n r₁, mink7_comm n r₂, mink7_comm n r₃, mink7_comm r₂ r₁,
        mink7_comm r₃ r₁, mink7_comm r₃ r₂]
  have hdetG : (!![2, mink7 r₁ r₂, mink7 r₁ r₃, 0; mink7 r₁ r₂, 2, mink7 r₂ r₃, 0;
        mink7 r₁ r₃, mink7 r₂ r₃, 2, 0; 0, 0, 0, mink7 n n] : Matrix (Fin 4) (Fin 4) ℤ).det =
      mink7 n n * (8 - 2 * (mink7 r₁ r₂ ^ 2 + mink7 r₁ r₃ ^ 2 + mink7 r₂ r₃ ^ 2) +
        2 * mink7 r₁ r₂ * mink7 r₁ r₃ * mink7 r₂ r₃) := by
    rw [det_four]; simp; ring
  have hsq : -7 * (cols r₁ r₂ r₃ n).det ^ 2 = mink7 n n * (8 - 2 * (mink7 r₁ r₂ ^ 2 + mink7 r₁ r₃ ^ 2 +
      mink7 r₂ r₃ ^ 2) + 2 * mink7 r₁ r₂ * mink7 r₁ r₃ * mink7 r₂ r₃) := by
    have := congrArg Matrix.det (gram_eq7 r₁ r₂ r₃ n)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, eta7_det, hG, hdetG] at this
    linear_combination this
  -- for every `u`, `(n · u) D = (n · n) D_u`
  have hlin : ∀ u, mink7 n u * (cols r₁ r₂ r₃ n).det = mink7 n n * (cols r₁ r₂ r₃ u).det := by
    intro u
    have hsplit : (cols r₁ r₂ r₃ (shift7 n u)).det =
        mink7 n u * (cols r₁ r₂ r₃ n).det - mink7 n n * (cols r₁ r₂ r₃ u).det := by
      rw [det_four, det_four, det_four]; simp [cols, coord, shift7]; ring
    have h0 : (cols r₁ r₂ r₃ (shift7 n u)).det = 0 := by
      apply Matrix.exists_vecMul_eq_zero_iff.mp
      refine ⟨![-n.t + 3 * mink n K, n.x - mink n K, n.y - mink n K, n.z - mink n K], ?_, ?_⟩
      · intro h0
        have e : mink7 n n = n.t * (-n.t + 3 * mink n K) + n.x * (n.x - mink n K) +
            n.y * (n.y - mink n K) + n.z * (n.z - mink n K) := by
          simp only [mink7, mink, K]; ring
        have ht : -n.t + 3 * mink n K = 0 := congrFun h0 0
        have hx : n.x - mink n K = 0 := congrFun h0 1
        have hy : n.y - mink n K = 0 := congrFun h0 2
        have hz : n.z - mink n K = 0 := congrFun h0 3
        rw [e, ht, hx, hy, hz] at hn
        simp at hn
      · have o₁' := o₁
        have o₂' := o₂
        have o₃' := o₃
        simp only [mink7, mink, K] at o₁' o₂' o₃'
        ext j
        fin_cases j
        · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, cols, coord, mink, K]
          linear_combination o₁'
        · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, cols, coord, mink, K]
          linear_combination o₂'
        · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, cols, coord, mink, K]
          linear_combination o₃'
        · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, cols, coord, shift7, mink7, mink, K]
          ring
    linear_combination h0 - hsplit
  have hE := hlin (seven w)
  rw [mink7_seven, hw, mul_one] at hE
  have hd3 : ∀ a b c : ℤ, -1 ≤ a → a ≤ 1 → -1 ≤ b → b ≤ 1 → -1 ≤ c → c ≤ 1 →
      (8 - 2 * (a ^ 2 + b ^ 2 + c ^ 2) + 2 * a * b * c = 0 ∨ 8 - 2 * (a ^ 2 + b ^ 2 + c ^ 2) + 2 * a * b * c = 4 ∨
        8 - 2 * (a ^ 2 + b ^ 2 + c ^ 2) + 2 * a * b * c = 6 ∨ 8 - 2 * (a ^ 2 + b ^ 2 + c ^ 2) + 2 * a * b * c = 8) := by
    intro a b c a0 a1 b0 b1 c0 c1
    interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num
  have hpat : ∀ a b c : ℤ, -1 ≤ a → a ≤ 1 → -1 ≤ b → b ≤ 1 → -1 ≤ c → c ≤ 1 →
      8 - 2 * (a ^ 2 + b ^ 2 + c ^ 2) + 2 * a * b * c = 6 → a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    intro a b c a0 a1 b0 b1 c0 c1
    interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num
  have hd := hd3 _ _ _ a0 a1 b0 b1 c0 c1
  have hp := hpat _ _ _ a0 a1 b0 b1 c0 c1
  have hc := cong7 n
  generalize (cols r₁ r₂ r₃ n).det = D at hsq hlin hE hind
  generalize (cols r₁ r₂ r₃ (seven w)).det = E at hE
  generalize 8 - 2 * (mink7 r₁ r₂ ^ 2 + mink7 r₁ r₃ ^ 2 + mink7 r₂ r₃ ^ 2) +
      2 * mink7 r₁ r₂ * mink7 r₁ r₃ * mink7 r₂ r₃ = d3 at hsq hd hp
  generalize hM : mink7 n n = M at hn hsq hlin hE hc ⊢
  have hcases := arith7 hn hind hsq hE hd
  have hall : ∀ u, 7 ∣ mink7 n u := fun u => div7 hcases (hlin u)
  have h42 := final7 hcases (hc hall) (sq_mod_seven (mink n K))
  exact ⟨h42.1, hp h42.2, hall⟩

/-- `K` meets the hypotheses of `selected7`, with the roots `e₁ − e₂`, `e₂ − e₃`, `W` and `w = (0; 1, 0, 0)`. Under
`toHerm7` it is the Hermitian form `[[7, −5 + 3ω], [−5 + 3ω̄, 7]]` (`toHerm7_K`). -/
theorem selected7_K : mink7 K K = -42 ∧ mink K ⟨0, 1, 0, 0⟩ = 1 ∧ mink7 α₁ α₁ = 2 ∧ mink7 α₂ α₂ = 2 ∧
    mink7 W W = 2 ∧ mink7 α₁ K = 0 ∧ mink7 α₂ K = 0 ∧ mink7 W K = 0 ∧ (cols α₁ α₂ W K).det ≠ 0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [det_four]; simp [cols, coord, α₁, α₂, W, K]

/-! ### Uniqueness in the ninth universe

Up to isometry `K` is the only vector that `selected7` selects (`selected7_unique`). The isometries used are those of
`GL(2, ℤ[ω])`, the translations `[[1, m], [0, 1]]`, the swap and `diag(1, −1)`, and `−1`; Hermite's reduction of
binary Hermitian forms does the rest. -/

/-- An isometry of the lattice of Hermitian forms carries `S` to `T`. -/
def Herm7.Isometric (S T : Herm7) : Prop :=
  ∃ g : Herm7 ≃ Herm7, (∀ U W, (g U).form (g W) = U.form W) ∧ g S = T

theorem Herm7.Isometric.refl (S : Herm7) : S.Isometric S := ⟨Equiv.refl _, fun _ _ => rfl, rfl⟩

theorem Herm7.Isometric.symm {S T : Herm7} (h : S.Isometric T) : T.Isometric S := by
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨g.symm, fun U W => ?_, g.symm_apply_apply S⟩
  have := hg (g.symm U) (g.symm W)
  rw [g.apply_symm_apply, g.apply_symm_apply] at this
  exact this.symm

theorem Herm7.Isometric.trans {S T U : Herm7} (h₁ : S.Isometric T) (h₂ : T.Isometric U) : S.Isometric U := by
  obtain ⟨g, hg, rfl⟩ := h₁
  obtain ⟨g', hg', rfl⟩ := h₂
  exact ⟨g.trans g', fun U W => by simp only [Equiv.trans_apply, hg', hg], rfl⟩

theorem Herm7.Isometric.form_eq {S T : Herm7} (h : S.Isometric T) : T.form T = S.form S := by
  obtain ⟨g, hg, rfl⟩ := h
  exact hg S S

theorem Herm7.Isometric.dvd {S T : Herm7} (h : S.Isometric T) (h7 : ∀ U, 7 ∣ S.form U) (U : Herm7) :
    7 ∣ T.form U := by
  obtain ⟨g, hg, rfl⟩ := h
  rw [← g.apply_symm_apply U, hg]
  exact h7 _

/-- The translation `[[1, m], [0, 1]]`, `m = m₁ + m₂ω`: `b ↦ b + mc` and `a ↦ a + Tr(m̄b) + |m|²c`. -/
def Herm7.tr (m₁ m₂ : ℤ) (S : Herm7) : Herm7 :=
  ⟨S.a + (2 * m₁ * S.x + m₁ * S.y + m₂ * S.x + 4 * m₂ * S.y) + (m₁ ^ 2 + m₁ * m₂ + 2 * m₂ ^ 2) * S.c, S.c,
    S.x + m₁ * S.c, S.y + m₂ * S.c⟩

/-- The swap `[[0, 1], [1, 0]]`: `a ↔ c` and `b ↦ b̄ = (x + y) − yω`. -/
def Herm7.swap (S : Herm7) : Herm7 := ⟨S.c, S.a, S.x + S.y, -S.y⟩

/-- `diag(1, −1)`: `b ↦ −b`. -/
def Herm7.sign (S : Herm7) : Herm7 := ⟨S.a, S.c, -S.x, -S.y⟩

/-- `−1`. -/
def Herm7.neg (S : Herm7) : Herm7 := ⟨-S.a, -S.c, -S.x, -S.y⟩

theorem Herm7.isometric_tr (m₁ m₂ : ℤ) (S : Herm7) : S.Isometric (Herm7.tr m₁ m₂ S) :=
  ⟨⟨Herm7.tr m₁ m₂, Herm7.tr (-m₁) (-m₂), fun T => by ext <;> simp only [Herm7.tr] <;> ring,
      fun T => by ext <;> simp only [Herm7.tr] <;> ring⟩,
    fun U W => by simp only [Equiv.coe_fn_mk, Herm7.tr, Herm7.form]; ring, rfl⟩

theorem Herm7.isometric_swap (S : Herm7) : S.Isometric (Herm7.swap S) :=
  ⟨⟨Herm7.swap, Herm7.swap, fun T => by ext <;> simp only [Herm7.swap] <;> ring,
      fun T => by ext <;> simp only [Herm7.swap] <;> ring⟩,
    fun U W => by simp only [Equiv.coe_fn_mk, Herm7.swap, Herm7.form]; ring, rfl⟩

theorem Herm7.isometric_sign (S : Herm7) : S.Isometric (Herm7.sign S) :=
  ⟨⟨Herm7.sign, Herm7.sign, fun T => by ext <;> simp only [Herm7.sign, neg_neg],
      fun T => by ext <;> simp only [Herm7.sign, neg_neg]⟩,
    fun U W => by simp only [Equiv.coe_fn_mk, Herm7.sign, Herm7.form]; ring, rfl⟩

theorem Herm7.isometric_neg (S : Herm7) : S.Isometric (Herm7.neg S) :=
  ⟨⟨Herm7.neg, Herm7.neg, fun T => by ext <;> simp only [Herm7.neg, neg_neg],
      fun T => by ext <;> simp only [Herm7.neg, neg_neg]⟩,
    fun U W => by simp only [Equiv.coe_fn_mk, Herm7.neg, Herm7.form]; ring, rfl⟩

/-- Rounding: some `z + 2mk` lies in `[−k, k)`. -/
theorem exists_round (z k : ℤ) (hk : 0 < k) : ∃ m : ℤ, -k ≤ z + m * (2 * k) ∧ z + m * (2 * k) < k := by
  have h1 := Int.emod_nonneg (z + k) (by omega : 2 * k ≠ 0)
  have h2 := Int.emod_lt_of_pos (z + k) (by omega : 0 < 2 * k)
  have h3 := Int.mul_ediv_add_emod (z + k) (2 * k)
  exact ⟨-((z + k) / (2 * k)), by linarith, by linarith⟩

/-- **Translation reduces `b`**: with `c > 0`, some translate has `16|b|² ≤ 11c²`. Round `y` to `|2y| ≤ c`, then
`x` to `|2x + y| ≤ c`; then `16|b|² = 4(2x + y)² + 7(2y)²`. -/
theorem Herm7.exists_reduced (S : Herm7) (hc : 0 < S.c) : ∃ T : Herm7, S.Isometric T ∧ T.c = S.c ∧
    16 * (T.x * T.x + T.x * T.y + 2 * (T.y * T.y)) ≤ 11 * (S.c * S.c) := by
  obtain ⟨m₂, h₁, h₂⟩ := exists_round (2 * S.y) S.c hc
  obtain ⟨m₁, h₃, h₄⟩ := exists_round (2 * S.x + (S.y + m₂ * S.c)) S.c hc
  refine ⟨Herm7.tr m₁ m₂ S, Herm7.isometric_tr m₁ m₂ S, rfl, ?_⟩
  simp only [Herm7.tr]
  have hX : (2 * (S.x + m₁ * S.c) + (S.y + m₂ * S.c)) * (2 * (S.x + m₁ * S.c) + (S.y + m₂ * S.c)) ≤
      S.c * S.c := by nlinarith [mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₄.le)]
  have hY : (2 * (S.y + m₂ * S.c)) * (2 * (S.y + m₂ * S.c)) ≤ S.c * S.c := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂.le)]
  nlinarith

/-- The six forms `[[7, b], [b̄, 7]]` with `|b|² = 28`, `b = ±(−5 + 3ω), ±(2 + 3ω), ±(−2 + 4ω)`, are `K` up to sign,
swap and translation. -/
theorem Herm7.six (x y : ℤ) (h : x * x + x * y + 2 * (y * y) = 28) :
    (⟨7, 7, x, y⟩ : Herm7).Isometric ⟨7, 7, -5, 3⟩ := by
  have i₁ : (⟨7, 7, -5, 3⟩ : Herm7).Isometric ⟨7, 7, 5, -3⟩ := Herm7.isometric_sign _
  have i₂ : (⟨7, 7, -5, 3⟩ : Herm7).Isometric ⟨7, 7, -2, -3⟩ := Herm7.isometric_swap _
  have i₃ : (⟨7, 7, -2, -3⟩ : Herm7).Isometric ⟨7, 7, 2, 3⟩ := Herm7.isometric_sign _
  have i₄ : (⟨7, 7, 5, -3⟩ : Herm7).Isometric ⟨7, 7, -2, 4⟩ := Herm7.isometric_tr (-1) 1 _
  have i₅ : (⟨7, 7, -2, 4⟩ : Herm7).Isometric ⟨7, 7, 2, -4⟩ := Herm7.isometric_sign _
  have hy1 : -4 ≤ y := by nlinarith [mul_self_nonneg (2 * x + y)]
  have hy2 : y ≤ 4 := by nlinarith [mul_self_nonneg (2 * x + y)]
  have hx1 : -10 ≤ 2 * x + y := by nlinarith [mul_self_nonneg y]
  have hx2 : 2 * x + y ≤ 10 := by nlinarith [mul_self_nonneg y]
  have hx3 : -7 ≤ x := by omega
  have hx4 : x ≤ 7 := by omega
  interval_cases y <;> interval_cases x <;> first
    | omega
    | exact Herm7.Isometric.refl _
    | exact i₁.symm
    | exact i₂.symm
    | exact (i₂.trans i₃).symm
    | exact (i₁.trans i₄).symm
    | exact ((i₁.trans i₄).trans i₅).symm

/-- **Hermite's descent.** A form with `c > 0` and norm `−42` whose products with the lattice are all multiples of
`7` is `K` up to isometry. Translate `b` (`Herm7.exists_reduced`); if then `a < c`, swap and descend. Otherwise
`c² ≤ ac = 21 + |b|² ≤ 21 + 11c²/16` gives `c ≤ 8`; `7` divides `c` and `a`, its products with two basis vectors, so
`c = a = 7` and `|b|² = 28` (`Herm7.six`). -/
theorem Herm7.descent (k : ℕ) : ∀ S : Herm7, S.c.toNat ≤ k → 0 < S.c → S.form S = -42 →
    (∀ U, 7 ∣ S.form U) → S.Isometric ⟨7, 7, -5, 3⟩ := by
  induction k with
  | zero => intro S hk hc; omega
  | succ k ih =>
    intro S hk hc hn h7
    obtain ⟨T, e, hTc, hb⟩ := Herm7.exists_reduced S hc
    have hnT : T.form T = -42 := e.form_eq.trans hn
    have h7T := e.dvd h7
    have hcT : 0 < T.c := by rw [hTc]; exact hc
    have hdet : T.a * T.c - (T.x * T.x + T.x * T.y + 2 * (T.y * T.y)) = 21 := by
      have := Herm7.form_self T
      rw [hnT] at this
      linarith
    have hN : 0 ≤ T.x * T.x + T.x * T.y + 2 * (T.y * T.y) := by
      nlinarith [mul_self_nonneg (2 * T.x + T.y), mul_self_nonneg T.y]
    rcases lt_or_ge T.a T.c with hlt | hge
    · have hpos : 0 < T.a := by
        by_contra hneg
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hcT.le]
      have e₂ := Herm7.isometric_swap T
      refine (e.trans e₂).trans (ih _ ?_ hpos (e₂.form_eq.trans hnT) (e₂.dvd h7T))
      show T.a.toNat ≤ k
      omega
    · have hc7 : 7 ∣ T.c := by
        have := h7T ⟨1, 0, 0, 0⟩
        simp only [Herm7.form] at this
        simpa using this
      have ha7 : 7 ∣ T.a := by
        have := h7T ⟨0, 1, 0, 0⟩
        simp only [Herm7.form] at this
        simpa using this
      have hcc : T.c * T.c ≤ T.a * T.c := mul_le_mul_of_nonneg_right hge hcT.le
      rw [← hTc] at hb
      have hc8 : T.c ≤ 8 := by nlinarith [mul_self_nonneg (T.c - 9)]
      have hc' : T.c = 7 := by omega
      rw [hc'] at hdet hb hge
      have h28 : T.x * T.x + T.x * T.y + 2 * (T.y * T.y) = 28 ∧ T.a = 7 := by
        generalize T.x * T.x + T.x * T.y + 2 * (T.y * T.y) = N at hdet hb hN ⊢
        omega
      have eT : T = ⟨7, 7, T.x, T.y⟩ := by ext <;> simp [h28.2, hc']
      have := Herm7.six T.x T.y h28.1
      rw [← eT] at this
      exact e.trans this

/-- A form of norm `−42` whose products with the lattice are all multiples of `7` is `K` up to isometry: if `c < 0`,
apply `−1`, and descend (`Herm7.descent`); `c = 0` would make the norm `2|b|² ≥ 0`. -/
theorem Herm7.unique (S : Herm7) (hn : S.form S = -42) (h7 : ∀ U, 7 ∣ S.form U) :
    S.Isometric ⟨7, 7, -5, 3⟩ := by
  have hc0 : S.c ≠ 0 := by
    intro h0
    have := Herm7.form_self S
    rw [hn, h0] at this
    nlinarith [mul_self_nonneg (2 * S.x + S.y), mul_self_nonneg S.y]
  rcases lt_or_gt_of_ne hc0 with hc | hc
  · have e := Herm7.isometric_neg S
    exact e.trans (Herm7.descent _ _ le_rfl (by show 0 < -S.c; omega) (e.form_eq.trans hn) (e.dvd h7))
  · exact Herm7.descent _ S le_rfl hc hn h7

/-- **In the ninth universe the selected vector is unique up to isometry.** Every `n` that `selected7` selects is
carried to `K` by an isometry of the lattice `v · w − (v · K)(w · K)`: by `selected7`, `n · n = −42` and every product
of `n` with the lattice is a multiple of `7`, and Hermite's reduction of the Hermitian form `toHerm7 n` does the rest
(`Herm7.unique`). -/
theorem selected7_unique (n w r₁ r₂ r₃ : V) (hn : mink7 n n < 0) (hw : mink n w = 1) (h₁ : mink7 r₁ r₁ = 2)
    (h₂ : mink7 r₂ r₂ = 2) (h₃ : mink7 r₃ r₃ = 2) (o₁ : mink7 r₁ n = 0) (o₂ : mink7 r₂ n = 0)
    (o₃ : mink7 r₃ n = 0) (hind : (cols r₁ r₂ r₃ n).det ≠ 0) :
    ∃ g : V ≃ V, (∀ v v', mink7 (g v) (g v') = mink7 v v') ∧ g n = K := by
  obtain ⟨h42, -, h7⟩ := selected7 n w r₁ r₂ r₃ hn hw h₁ h₂ h₃ o₁ o₂ o₃ hind
  have hS : (toHerm7 n).form (toHerm7 n) = -42 := by rw [herm7_form]; exact h42
  have hS7 : ∀ U, 7 ∣ (toHerm7 n).form U := by
    intro U
    rw [← toHerm7_ofHerm7 U, herm7_form]
    exact h7 _
  obtain ⟨g, hg, hgn⟩ := Herm7.unique _ hS hS7
  let e : V ≃ Herm7 := ⟨toHerm7, ofHerm7, ofHerm7_toHerm7, toHerm7_ofHerm7⟩
  refine ⟨e.trans (g.trans e.symm), fun v v' => ?_, ?_⟩
  · show mink7 (ofHerm7 (g (toHerm7 v))) (ofHerm7 (g (toHerm7 v'))) = mink7 v v'
    rw [← herm7_form, toHerm7_ofHerm7, toHerm7_ofHerm7, hg, herm7_form]
  · show ofHerm7 (g (toHerm7 n)) = K
    rw [hgn, ← toHerm7_K, ofHerm7_toHerm7]

/-! ### The point farthest from the cusp

A positive binary Hermitian form `S = [[a, b], [b̄, c]]`, of determinant `D = ac − |b|² > 0`, is the point
`(−b/a, √D/a)` of hyperbolic space `ℍ³` (Elstrodt, Grunewald and Mennicke, Math. Ann. 277, 1987, Prop. 1.1), and for
coprime `u`, `v` its height in the chart of the cusp `u/v` is `√D / S(u, v)`. So the larger the least value `m` of `S`
on nonzero vectors is against `√D`, the farther the point is from the cusp. Over `ℤ[ω]` every positive integral form
has `3m² ≤ 7D` (`Herm7.hermite`), by Hermite's descent with the covering radius `√(4/7)` of `ℤ[ω]` on the points of
`ℚ(√−7)` (`cover7`, `covering7`). `K` attains the bound (`K_extreme`), and up to isometry the integral forms that
attain it are its multiples (`extreme7_unique`), since equality puts `b/c` on a deep hole (`deep7`). The isometries
used are the translations, the swap and `diag(1, −1)`, all in `GL(2, ℤ[ω])`.

The constant `√(7/3)` is Perron's (Math. Z. 36, 1933), and for real forms Chan, Icaza and Lauret (Math. Comp. 84,
2015, Tables 1 and 2) list the extreme forms of `ℚ(√−7)` as two classes under `SL(2, ℤ[ω])`: up to scale, `K` and its
mirror image under `diag(1, −1)`. Read in `ℍ³` (their Proposition 2.9), these are the two points of `PSL(2, ℤ[ω])\ℍ³`
farthest from the cusp, and one point of `PGL(2, ℤ[ω])\ℍ³`: the vector that `selected7` selects is, up to that mirror,
the point of the ninth universe farthest from its cusp. The statements here are about integral forms; the
correspondence with `ℍ³` and the step to real forms are not formalised. -/

/-- `|x + yω|² = x² + xy + 2y²`. -/
def nrd7 (x y : ℤ) : ℤ := x ^ 2 + x * y + 2 * y ^ 2

theorem nrd7_nonneg (x y : ℤ) : 0 ≤ nrd7 x y := by
  simp only [nrd7]; nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]

/-- The determinant `ac − |b|²`; the norm of `S` in the lattice is `−2 det S` (`Herm7.form_self`). -/
def Herm7.det (S : Herm7) : ℤ := S.a * S.c - nrd7 S.x S.y

/-- The value `a|u|² + Tr(ū b v) + c|v|²` of the Hermitian form `S` at `(u, v)`, with `u = u₁ + u₂ω`, `v = v₁ + v₂ω`,
`bv = (x v₁ − 2y v₂) + (x v₂ + y v₁ + y v₂)ω` and `Tr(ū w) = 2u₁w₁ + u₁w₂ + u₂w₁ + 4u₂w₂`. -/
def Herm7.value (S : Herm7) (u₁ u₂ v₁ v₂ : ℤ) : ℤ :=
  S.a * nrd7 u₁ u₂ +
    (2 * u₁ * (S.x * v₁ - 2 * S.y * v₂) + u₁ * (S.x * v₂ + S.y * v₁ + S.y * v₂) +
      u₂ * (S.x * v₁ - 2 * S.y * v₂) + 4 * u₂ * (S.x * v₂ + S.y * v₁ + S.y * v₂)) +
    S.c * nrd7 v₁ v₂

/-- `S` attains Hermite's bound (`Herm7.hermite`): `3 S(u, v)² ≥ 7 det S` at every nonzero `(u, v)`. For a positive
`S` its least value on nonzero vectors is then the largest its determinant allows: `S` is absolutely extreme, not
merely extreme in Voronoi's local sense. For an indefinite or degenerate `S`, `det S ≤ 0`, it holds trivially. -/
def Herm7.Extreme (S : Herm7) : Prop :=
  ∀ u₁ u₂ v₁ v₂ : ℤ, (u₁ ≠ 0 ∨ u₂ ≠ 0 ∨ v₁ ≠ 0 ∨ v₂ ≠ 0) → 7 * S.det ≤ 3 * S.value u₁ u₂ v₁ v₂ ^ 2

/-- Under the translation `[[1, m], [0, 1]]` the value at `(u, v)` is the old value at `(u, m̄u + v)`. -/
theorem Herm7.value_tr (m₁ m₂ : ℤ) (S : Herm7) (u₁ u₂ v₁ v₂ : ℤ) :
    (Herm7.tr m₁ m₂ S).value u₁ u₂ v₁ v₂ =
      S.value u₁ u₂ (v₁ + (m₁ * u₁ + m₂ * u₁ + 2 * m₂ * u₂)) (v₂ + (m₁ * u₂ - m₂ * u₁)) := by
  simp only [Herm7.value, Herm7.tr, nrd7]; ring

/-- Under the swap the value at `(u, v)` is the old value at `(v, u)`. -/
theorem Herm7.value_swap (S : Herm7) (u₁ u₂ v₁ v₂ : ℤ) : (Herm7.swap S).value u₁ u₂ v₁ v₂ = S.value v₁ v₂ u₁ u₂ := by
  simp only [Herm7.value, Herm7.swap, nrd7]; ring

theorem Herm7.det_tr (m₁ m₂ : ℤ) (S : Herm7) : (Herm7.tr m₁ m₂ S).det = S.det := by
  simp only [Herm7.det, Herm7.tr, nrd7]; ring

theorem Herm7.det_swap (S : Herm7) : (Herm7.swap S).det = S.det := by
  simp only [Herm7.det, Herm7.swap, nrd7]; ring

/-- `(u, m̄u + v)` is nonzero when `(u, v)` is. -/
theorem Herm7.ne_zero_tr (m₁ m₂ u₁ u₂ v₁ v₂ : ℤ) (h : u₁ ≠ 0 ∨ u₂ ≠ 0 ∨ v₁ ≠ 0 ∨ v₂ ≠ 0) :
    u₁ ≠ 0 ∨ u₂ ≠ 0 ∨ v₁ + (m₁ * u₁ + m₂ * u₁ + 2 * m₂ * u₂) ≠ 0 ∨ v₂ + (m₁ * u₂ - m₂ * u₁) ≠ 0 := by
  by_contra hz
  simp only [not_or, not_not] at hz
  obtain ⟨z₁, z₂, z₃, z₄⟩ := hz
  rw [z₁, z₂] at z₃ z₄
  simp only [mul_zero, add_zero, sub_zero] at z₃ z₄
  rcases h with h | h | h | h
  · exact h z₁
  · exact h z₂
  · exact h z₃
  · exact h z₄

/-- The polytope bound behind the covering radius: `0 ≤ X ≤ c`, `0 ≤ Y` and `X + 7Y ≤ 4c` give
`7(X² + 7Y²) ≤ 16c²`, since `16c² − 7X² − 49Y²` is
`4(c − X)(4c − X − 7Y) + 8X(c − X) + 7Y(4c − X − 7Y) + 3X(4c − X − 7Y)`. -/
theorem cover7_ineq (X Y c : ℤ) (h₁ : 0 ≤ X) (h₂ : X ≤ c) (h₃ : 0 ≤ Y) (h₄ : X + 7 * Y ≤ 4 * c) :
    7 * (X ^ 2 + 7 * Y ^ 2) ≤ 16 * c ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.2 h₂) (sub_nonneg.2 h₄), mul_nonneg h₁ (sub_nonneg.2 h₂),
    mul_nonneg h₃ (sub_nonneg.2 h₄), mul_nonneg h₁ (sub_nonneg.2 h₄)]

/-- Equality in `cover7_ineq` holds only at the two corners `(0, 4c/7)` and `(c, 3c/7)`. -/
theorem cover7_eq (X Y c : ℤ) (hc : 0 < c) (h₁ : 0 ≤ X) (h₂ : X ≤ c) (h₃ : 0 ≤ Y) (h₄ : X + 7 * Y ≤ 4 * c)
    (h : 16 * c ^ 2 ≤ 7 * (X ^ 2 + 7 * Y ^ 2)) : (X = 0 ∧ 7 * Y = 4 * c) ∨ (X = c ∧ 7 * Y = 3 * c) := by
  have t₁ := mul_nonneg (sub_nonneg.2 h₂) (sub_nonneg.2 h₄)
  have t₂ := mul_nonneg h₁ (sub_nonneg.2 h₂)
  have t₃ := mul_nonneg h₃ (sub_nonneg.2 h₄)
  have t₄ := mul_nonneg h₁ (sub_nonneg.2 h₄)
  have key : 16 * c ^ 2 - 7 * (X ^ 2 + 7 * Y ^ 2) =
      4 * ((c - X) * (4 * c - (X + 7 * Y))) + 8 * (X * (c - X)) + 7 * (Y * (4 * c - (X + 7 * Y))) +
        3 * (X * (4 * c - (X + 7 * Y))) := by ring
  have e₁ : (c - X) * (4 * c - (X + 7 * Y)) = 0 := by linarith
  have e₂ : X * (c - X) = 0 := by linarith
  have e₄ : X * (4 * c - (X + 7 * Y)) = 0 := by linarith
  rcases mul_eq_zero.1 e₂ with hX | hX
  · rcases mul_eq_zero.1 e₁ with h' | h'
    · omega
    · exact Or.inl ⟨hX, by omega⟩
  · rcases mul_eq_zero.1 e₄ with h' | h'
    · omega
    · exact Or.inr ⟨by omega, by omega⟩

/-- **Every point of `ℚ(√−7)` is within `√(4/7)` of `ℤ[ω]`**: for `c > 0`, some translate of `b = x + yω` by
`cℤ[ω]` has `7|b|² ≤ 4c²`. Put `y` in `[0, c)` and `2x + y` in `[−c, c)`; then `b`, `b − cω` or `b + c(1 − ω)` will do,
by `cover7_ineq` in the coordinates `(2x + y, y)`, where `4|b|² = (2x + y)² + 7y²`. -/
theorem cover7 (x y c : ℤ) (hc : 0 < c) : ∃ m₁ m₂ : ℤ, 7 * nrd7 (x + m₁ * c) (y + m₂ * c) ≤ 4 * c ^ 2 := by
  have e1 := Int.emod_nonneg y (by omega : c ≠ 0)
  have e2 := Int.emod_lt_of_pos y hc
  have e3 := Int.mul_ediv_add_emod y c
  obtain ⟨n₁, h₃, h₄⟩ := exists_round (2 * x + (y + -(y / c) * c)) c hc
  have h₁ : 0 ≤ y + -(y / c) * c := by linarith
  have h₂ : y + -(y / c) * c < c := by linarith
  set n₂ := -(y / c)
  have key : ∀ m₁ m₂ : ℤ, 4 * nrd7 (x + m₁ * c) (y + m₂ * c) =
      (2 * (x + m₁ * c) + (y + m₂ * c)) ^ 2 + 7 * (y + m₂ * c) ^ 2 := fun _ _ => by simp only [nrd7]; ring
  rcases le_total 0 (2 * (x + n₁ * c) + (y + n₂ * c)) with hX | hX
  · rcases le_total (2 * (x + n₁ * c) + (y + n₂ * c) + 7 * (y + n₂ * c)) (4 * c) with hY | hY
    · refine ⟨n₁, n₂, ?_⟩
      have := cover7_ineq _ _ c hX (by linarith) h₁ hY
      nlinarith [key n₁ n₂]
    · refine ⟨n₁, n₂ - 1, ?_⟩
      have := cover7_ineq (c - (2 * (x + n₁ * c) + (y + n₂ * c))) (c - (y + n₂ * c)) c (by linarith)
        (by linarith) (by linarith) (by linarith)
      nlinarith [key n₁ (n₂ - 1)]
  · rcases le_total (-(2 * (x + n₁ * c) + (y + n₂ * c)) + 7 * (y + n₂ * c)) (4 * c) with hY | hY
    · refine ⟨n₁, n₂, ?_⟩
      have := cover7_ineq (-(2 * (x + n₁ * c) + (y + n₂ * c))) _ c (by linarith) (by linarith) h₁ hY
      nlinarith [key n₁ n₂]
    · refine ⟨n₁ + 1, n₂ - 1, ?_⟩
      have := cover7_ineq (c + (2 * (x + n₁ * c) + (y + n₂ * c))) (c - (y + n₂ * c)) c (by linarith)
        (by linarith) (by linarith) (by linarith)
      nlinarith [key (n₁ + 1) (n₂ - 1)]

/-- The deep holes, for `b` reduced as in `cover7`: if no translate of `b` by `cℤ[ω]` has `7|b|² < 4c²`, then
`c = 7k` and a translate of `b` is `k` times one of the six numbers of norm `28` (`cover7_eq`). -/
theorem deep7_red (x y c : ℤ) (hc : 0 < c) (h₁ : 0 ≤ y) (h₂ : y < c) (h₃ : -c ≤ 2 * x + y) (h₄ : 2 * x + y < c)
    (hge : ∀ m₁ m₂ : ℤ, 4 * c ^ 2 ≤ 7 * nrd7 (x + m₁ * c) (y + m₂ * c)) :
    ∃ k s₁ s₂ m₁ m₂ : ℤ, c = 7 * k ∧ nrd7 s₁ s₂ = 28 ∧ x + m₁ * c = k * s₁ ∧ y + m₂ * c = k * s₂ := by
  have hg : ∀ m₁ m₂ : ℤ, 16 * c ^ 2 ≤ 7 * ((2 * x + y + (2 * m₁ + m₂) * c) ^ 2 + 7 * (y + m₂ * c) ^ 2) := by
    intro m₁ m₂
    have := hge m₁ m₂
    have e : 4 * nrd7 (x + m₁ * c) (y + m₂ * c) = (2 * x + y + (2 * m₁ + m₂) * c) ^ 2 + 7 * (y + m₂ * c) ^ 2 := by
      simp only [nrd7]; ring
    linarith
  rcases le_total 0 (2 * x + y) with hX | hX
  · rcases le_total (2 * x + y + 7 * y) (4 * c) with hY | hY
    · rcases cover7_eq (2 * x + y) y c hc hX h₄.le h₁ hY (by linarith [hg 0 0]) with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact ⟨c / 7, -2, 4, 0, 0, by omega, by decide, by omega, by omega⟩
      · exact ⟨c / 7, 2, 3, 0, 0, by omega, by decide, by omega, by omega⟩
    · rcases cover7_eq (c - (2 * x + y)) (c - y) c hc (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith [hg 0 (-1)]) with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact ⟨c / 7, 2, -4, 0, -1, by omega, by decide, by omega, by omega⟩
      · exact ⟨c / 7, -2, -3, 0, -1, by omega, by decide, by omega, by omega⟩
  · rcases le_total (-(2 * x + y) + 7 * y) (4 * c) with hY | hY
    · rcases cover7_eq (-(2 * x + y)) y c hc (by linarith) (by linarith) h₁ hY (by linarith [hg 0 0]) with
        ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact ⟨c / 7, -2, 4, 0, 0, by omega, by decide, by omega, by omega⟩
      · exact ⟨c / 7, -5, 3, 0, 0, by omega, by decide, by omega, by omega⟩
    · rcases cover7_eq (c + (2 * x + y)) (c - y) c hc (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith [hg 1 (-1)]) with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact ⟨c / 7, 2, -4, 1, -1, by omega, by decide, by omega, by omega⟩
      · exact ⟨c / 7, 5, -3, 1, -1, by omega, by decide, by omega, by omega⟩

/-- **The deep holes of `ℤ[ω]`.** If no translate of `b = x + yω` by `cℤ[ω]` has `7|b|² < 4c²`, then `c = 7k` and
some translate of `b` is `k` times one of the six numbers of norm `28`. Over `7` these are the vertices of the
Voronoi hexagon of `0`, in two classes mod `ℤ[ω]`: `b/c ≡ ±(2 + 3ω)/7`. -/
theorem deep7 (x y c : ℤ) (hc : 0 < c) (hge : ∀ m₁ m₂ : ℤ, 4 * c ^ 2 ≤ 7 * nrd7 (x + m₁ * c) (y + m₂ * c)) :
    ∃ k s₁ s₂ m₁ m₂ : ℤ, c = 7 * k ∧ nrd7 s₁ s₂ = 28 ∧ x + m₁ * c = k * s₁ ∧ y + m₂ * c = k * s₂ := by
  have e1 := Int.emod_nonneg y (by omega : c ≠ 0)
  have e2 := Int.emod_lt_of_pos y hc
  have e3 := Int.mul_ediv_add_emod y c
  obtain ⟨n₁, h₃, h₄⟩ := exists_round (2 * x + (y + -(y / c) * c)) c hc
  obtain ⟨k, s₁, s₂, m₁, m₂, hk, hs, hx, hy⟩ := deep7_red (x + n₁ * c) (y + -(y / c) * c) c hc (by linarith)
    (by linarith) (by linarith) (by linarith) (fun m₁ m₂ => by
      have := hge (n₁ + m₁) (-(y / c) + m₂)
      have e : x + (n₁ + m₁) * c = x + n₁ * c + m₁ * c := by ring
      have e' : y + (-(y / c) + m₂) * c = y + -(y / c) * c + m₂ * c := by ring
      rw [e, e'] at this
      exact this)
  exact ⟨k, s₁, s₂, n₁ + m₁, -(y / c) + m₂, hk, hs, by rw [← hx]; ring, by rw [← hy]; ring⟩

/-- **Hermite's bound over `ℤ[ω]`.** A form with `c > 0` and `det S > 0` has a nonzero `(u, v)` with
`0 < S(u, v)` and `3 S(u, v)² ≤ 7 det S`. Translate `b` by the covering (`cover7`); if then `a < c`, swap and
descend; otherwise `c² ≤ ac = det S + |b|² ≤ det S + 4c²/7` at `(u, v) = (0, 1)`. -/
theorem Herm7.hermite (n : ℕ) : ∀ S : Herm7, S.c.toNat ≤ n → 0 < S.c → 0 < S.det →
    ∃ u₁ u₂ v₁ v₂ : ℤ, (u₁ ≠ 0 ∨ u₂ ≠ 0 ∨ v₁ ≠ 0 ∨ v₂ ≠ 0) ∧ 0 < S.value u₁ u₂ v₁ v₂ ∧
      3 * S.value u₁ u₂ v₁ v₂ ^ 2 ≤ 7 * S.det := by
  induction n with
  | zero => intro S hn hc; omega
  | succ n ih =>
    intro S hn hc hD
    obtain ⟨m₁, m₂, hm⟩ := cover7 S.x S.y S.c hc
    have hN := nrd7_nonneg (S.x + m₁ * S.c) (S.y + m₂ * S.c)
    have hTa : (Herm7.tr m₁ m₂ S).a * S.c = S.det + nrd7 (S.x + m₁ * S.c) (S.y + m₂ * S.c) := by
      simp only [Herm7.det, Herm7.tr, nrd7]; ring
    by_cases hlt : (Herm7.tr m₁ m₂ S).a < S.c
    · have hpos : 0 < (Herm7.tr m₁ m₂ S).a := by
        by_contra hneg
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hc.le]
      have hdet : (Herm7.swap (Herm7.tr m₁ m₂ S)).det = S.det := by rw [Herm7.det_swap, Herm7.det_tr]
      obtain ⟨u₁, u₂, v₁, v₂, hne, hp, hb⟩ := ih (Herm7.swap (Herm7.tr m₁ m₂ S))
        (by show (Herm7.tr m₁ m₂ S).a.toNat ≤ n; omega) hpos (by rw [hdet]; exact hD)
      rw [Herm7.value_swap, Herm7.value_tr] at hp hb
      rw [hdet] at hb
      exact ⟨v₁, v₂, _, _, Herm7.ne_zero_tr m₁ m₂ v₁ v₂ u₁ u₂ (by tauto), hp, hb⟩
    · refine ⟨0, 0, 1, 0, by simp, ?_, ?_⟩
      · simp only [Herm7.value, nrd7]; linarith
      · have hv : S.value 0 0 1 0 = S.c := by simp only [Herm7.value, nrd7]; ring
        rw [hv]
        have hcc : S.c * S.c ≤ (Herm7.tr m₁ m₂ S).a * S.c := mul_le_mul_of_nonneg_right (not_lt.mp hlt) hc.le
        nlinarith

/-- `4 K(u, v) = 7(2u₁ + u₂ − v₁ − 2v₂)² + (7u₂ + 3v₁ − 2v₂)² + 3(2v₁ + v₂)² + 21v₂²`, so `K`'s least value on
nonzero vectors is `7`. -/
theorem Herm7.K_min (u₁ u₂ v₁ v₂ : ℤ) (h : u₁ ≠ 0 ∨ u₂ ≠ 0 ∨ v₁ ≠ 0 ∨ v₂ ≠ 0) :
    7 ≤ (⟨7, 7, -5, 3⟩ : Herm7).value u₁ u₂ v₁ v₂ := by
  have e : 4 * (⟨7, 7, -5, 3⟩ : Herm7).value u₁ u₂ v₁ v₂ =
      7 * ((2 * u₁ + u₂ - v₁ - 2 * v₂) * (2 * u₁ + u₂ - v₁ - 2 * v₂)) +
        (7 * u₂ + 3 * v₁ - 2 * v₂) * (7 * u₂ + 3 * v₁ - 2 * v₂) + 3 * ((2 * v₁ + v₂) * (2 * v₁ + v₂)) +
        21 * (v₂ * v₂) := by
    simp only [Herm7.value, nrd7]; ring
  by_contra hlt
  have h24 : 4 * (⟨7, 7, -5, 3⟩ : Herm7).value u₁ u₂ v₁ v₂ ≤ 24 := by omega
  have sA := mul_self_nonneg (2 * u₁ + u₂ - v₁ - 2 * v₂)
  have sB := mul_self_nonneg (7 * u₂ + 3 * v₁ - 2 * v₂)
  have sC := mul_self_nonneg (2 * v₁ + v₂)
  have sE := mul_self_nonneg v₂
  have hv₂ : v₂ * v₂ ≤ 1 := by nlinarith
  have hv₂a : -1 ≤ v₂ := by nlinarith
  have hv₂b : v₂ ≤ 1 := by nlinarith
  have hC : (2 * v₁ + v₂) * (2 * v₁ + v₂) ≤ 8 := by nlinarith
  have hv₁a : -1 ≤ v₁ := by nlinarith
  have hv₁b : v₁ ≤ 1 := by nlinarith
  have hB : (7 * u₂ + 3 * v₁ - 2 * v₂) * (7 * u₂ + 3 * v₁ - 2 * v₂) ≤ 24 := by nlinarith
  have hu₂a : -1 ≤ u₂ := by nlinarith
  have hu₂b : u₂ ≤ 1 := by nlinarith
  have hA : (2 * u₁ + u₂ - v₁ - 2 * v₂) * (2 * u₁ + u₂ - v₁ - 2 * v₂) ≤ 3 := by nlinarith
  have hu₁a : -2 ≤ u₁ := by nlinarith
  have hu₁b : u₁ ≤ 2 := by nlinarith
  interval_cases v₂ <;> interval_cases v₁ <;> interval_cases u₂ <;> interval_cases u₁ <;> omega

/-- **On the points of `ℚ(√−7)`, the covering radius of `ℤ[ω]` is `√(4/7)`**: every `b/c` lies within `√(4/7)` of
`ℤ[ω]` (`cover7`), and `(−5 + 3ω)/7` is no nearer to any point of it (`Herm7.K_min` at `(m, 1)`:
`|−5 + 3ω + 7m|² = 7 K(m, 1) − 21`). These points are dense in `ℂ`, so the radius is the same there; that step is not
formalised. -/
theorem covering7 : (∀ x y c : ℤ, 0 < c → ∃ m₁ m₂ : ℤ, 7 * nrd7 (x + m₁ * c) (y + m₂ * c) ≤ 4 * c ^ 2) ∧
    ∀ m₁ m₂ : ℤ, 28 ≤ nrd7 (-5 + 7 * m₁) (3 + 7 * m₂) := by
  refine ⟨fun x y c hc => cover7 x y c hc, fun m₁ m₂ => ?_⟩
  have := Herm7.K_min m₁ m₂ 1 0 (by simp)
  have e : nrd7 (-5 + 7 * m₁) (3 + 7 * m₂) = 7 * (⟨7, 7, -5, 3⟩ : Herm7).value m₁ m₂ 1 0 - 21 := by
    simp only [nrd7, Herm7.value]; ring
  linarith

/-- **`K` attains Hermite's bound.** Every form with `a > 0` and `det S > 0` has a nonzero vector with
`3 S(u, v)² ≤ 7 det S` (`Herm7.hermite`), and `K`, of determinant `21`, has least value `7` (`Herm7.K_min`), with
`3 · 7² = 7 · 21`. A positive form of determinant `D` is a point of the upper half-space, at height `√D/S(u, v)` in
the chart of the cusp `u/v` for coprime `u`, `v` (not formalised here); so among the points of integral forms, `K`'s
is as far from the cusp as any. -/
theorem K_extreme : (toHerm7 K).det = 21 ∧
    (∀ u₁ u₂ v₁ v₂ : ℤ, (u₁ ≠ 0 ∨ u₂ ≠ 0 ∨ v₁ ≠ 0 ∨ v₂ ≠ 0) → 7 ≤ (toHerm7 K).value u₁ u₂ v₁ v₂) ∧
    ∀ S : Herm7, 0 < S.a → 0 < S.det →
      ∃ u₁ u₂ v₁ v₂ : ℤ, (u₁ ≠ 0 ∨ u₂ ≠ 0 ∨ v₁ ≠ 0 ∨ v₂ ≠ 0) ∧ 0 < S.value u₁ u₂ v₁ v₂ ∧
        3 * S.value u₁ u₂ v₁ v₂ ^ 2 ≤ 7 * S.det := by
  refine ⟨by rw [toHerm7_K]; decide, fun u₁ u₂ v₁ v₂ h => ?_, fun S ha hD => ?_⟩
  · rw [toHerm7_K]; exact Herm7.K_min u₁ u₂ v₁ v₂ h
  · have hN := nrd7_nonneg S.x S.y
    have hd : S.det = S.a * S.c - nrd7 S.x S.y := rfl
    have hc : 0 < S.c := by
      by_contra hneg
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le (not_lt.mp hneg)]
    exact Herm7.hermite _ S le_rfl hc hD

/-- The six forms `[[7k, kb], [k b̄, 7k]]` with `|b|² = 28` are `k K` up to sign, swap and translation, as in
`Herm7.six`. -/
theorem Herm7.six_smul (k x y : ℤ) (h : nrd7 x y = 28) :
    (⟨7 * k, 7 * k, k * x, k * y⟩ : Herm7).Isometric ⟨7 * k, 7 * k, -5 * k, 3 * k⟩ := by
  have mv : ∀ {S T T' : Herm7}, S.Isometric T → T = T' → S.Isometric T' := fun h e => e ▸ h
  have i₀ : (⟨7 * k, 7 * k, k * -5, k * 3⟩ : Herm7).Isometric ⟨7 * k, 7 * k, -5 * k, 3 * k⟩ :=
    mv (Herm7.Isometric.refl _) (Herm7.ext rfl rfl (mul_comm _ _) (mul_comm _ _))
  have i₁ : (⟨7 * k, 7 * k, k * -5, k * 3⟩ : Herm7).Isometric ⟨7 * k, 7 * k, k * 5, k * -3⟩ :=
    mv (Herm7.isometric_sign _) (by ext <;> simp only [Herm7.sign] <;> ring)
  have i₂ : (⟨7 * k, 7 * k, k * -5, k * 3⟩ : Herm7).Isometric ⟨7 * k, 7 * k, k * -2, k * -3⟩ :=
    mv (Herm7.isometric_swap _) (by ext <;> simp only [Herm7.swap] <;> ring)
  have i₃ : (⟨7 * k, 7 * k, k * -2, k * -3⟩ : Herm7).Isometric ⟨7 * k, 7 * k, k * 2, k * 3⟩ :=
    mv (Herm7.isometric_sign _) (by ext <;> simp only [Herm7.sign] <;> ring)
  have i₄ : (⟨7 * k, 7 * k, k * 5, k * -3⟩ : Herm7).Isometric ⟨7 * k, 7 * k, k * -2, k * 4⟩ :=
    mv (Herm7.isometric_tr (-1) 1 _) (by ext <;> simp only [Herm7.tr] <;> ring)
  have i₅ : (⟨7 * k, 7 * k, k * -2, k * 4⟩ : Herm7).Isometric ⟨7 * k, 7 * k, k * 2, k * -4⟩ :=
    mv (Herm7.isometric_sign _) (by ext <;> simp only [Herm7.sign] <;> ring)
  have h' : x * x + x * y + 2 * (y * y) = 28 := by rw [← h]; simp only [nrd7]; ring
  have hy1 : -4 ≤ y := by nlinarith [mul_self_nonneg (2 * x + y)]
  have hy2 : y ≤ 4 := by nlinarith [mul_self_nonneg (2 * x + y)]
  have hx1 : -10 ≤ 2 * x + y := by nlinarith [mul_self_nonneg y]
  have hx2 : 2 * x + y ≤ 10 := by nlinarith [mul_self_nonneg y]
  have hx3 : -7 ≤ x := by omega
  have hx4 : x ≤ 7 := by omega
  clear h
  interval_cases y <;> interval_cases x <;> first
    | omega
    | exact i₀
    | exact i₁.symm.trans i₀
    | exact i₂.symm.trans i₀
    | exact (i₂.trans i₃).symm.trans i₀
    | exact (i₁.trans i₄).symm.trans i₀
    | exact ((i₁.trans i₄).trans i₅).symm.trans i₀

/-- **Descent for the extreme forms.** Translate `b` by the covering (`cover7`); if then `a < c`, swap and descend.
Otherwise `c` is a value, so `7 det S ≤ 3c²`, while `c² ≤ ac = det S + |b|² ≤ det S + 4c²/7`: so `a = c`,
`7|b|² = 4c²`, and since every translate gives another value `a'` with `a' ≥ c`, no translate of `b` is shorter.
Then `b/c` is a deep hole (`deep7`), and the form is `k K` up to translation, sign and swap (`Herm7.six_smul`). -/
theorem Herm7.extreme_descent (n : ℕ) : ∀ S : Herm7, S.c.toNat ≤ n → 0 < S.c → S.Extreme → 0 < S.det →
    ∃ k : ℤ, 0 < k ∧ S.Isometric ⟨7 * k, 7 * k, -5 * k, 3 * k⟩ := by
  induction n with
  | zero => intro S hn hc; omega
  | succ n ih =>
    intro S hn hc hext hD
    obtain ⟨m₁, m₂, hm⟩ := cover7 S.x S.y S.c hc
    have hN := nrd7_nonneg (S.x + m₁ * S.c) (S.y + m₂ * S.c)
    have hTa : (Herm7.tr m₁ m₂ S).a * S.c = S.det + nrd7 (S.x + m₁ * S.c) (S.y + m₂ * S.c) := by
      simp only [Herm7.det, Herm7.tr, nrd7]; ring
    have hextT : ∀ u₁ u₂ v₁ v₂ : ℤ, (u₁ ≠ 0 ∨ u₂ ≠ 0 ∨ v₁ ≠ 0 ∨ v₂ ≠ 0) →
        7 * S.det ≤ 3 * (Herm7.tr m₁ m₂ S).value u₁ u₂ v₁ v₂ ^ 2 := fun u₁ u₂ v₁ v₂ hne => by
      rw [Herm7.value_tr]; exact hext _ _ _ _ (Herm7.ne_zero_tr m₁ m₂ u₁ u₂ v₁ v₂ hne)
    by_cases hlt : (Herm7.tr m₁ m₂ S).a < S.c
    · have hpos : 0 < (Herm7.tr m₁ m₂ S).a := by
        by_contra hneg
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hc.le]
      have hdet : (Herm7.swap (Herm7.tr m₁ m₂ S)).det = S.det := by rw [Herm7.det_swap, Herm7.det_tr]
      obtain ⟨k, hk, hiso⟩ := ih (Herm7.swap (Herm7.tr m₁ m₂ S))
        (by show (Herm7.tr m₁ m₂ S).a.toNat ≤ n; omega) hpos
        (fun u₁ u₂ v₁ v₂ hne => by rw [hdet, Herm7.value_swap]; exact hextT _ _ _ _ (by tauto))
        (by rw [hdet]; exact hD)
      exact ⟨k, hk, ((Herm7.isometric_tr m₁ m₂ S).trans (Herm7.isometric_swap _)).trans hiso⟩
    · have hge : S.c ≤ (Herm7.tr m₁ m₂ S).a := not_lt.mp hlt
      have hcv : 7 * S.det ≤ 3 * S.c ^ 2 := by
        have := hextT 0 0 1 0 (by simp)
        have e : (Herm7.tr m₁ m₂ S).value 0 0 1 0 = S.c := by simp only [Herm7.value, Herm7.tr, nrd7]; ring
        rwa [e] at this
      have hcc : S.c * S.c ≤ (Herm7.tr m₁ m₂ S).a * S.c := mul_le_mul_of_nonneg_right hge hc.le
      have h3 : 7 * S.det = 3 * S.c ^ 2 := by nlinarith
      have hmin : ∀ j₁ j₂ : ℤ, 4 * S.c ^ 2 ≤
          7 * nrd7 (S.x + m₁ * S.c + j₁ * S.c) (S.y + m₂ * S.c + j₂ * S.c) := by
        intro j₁ j₂
        have hv := hextT 1 0 (j₁ + j₂) (-j₂) (Or.inl one_ne_zero)
        have e : (Herm7.tr m₁ m₂ S).value 1 0 (j₁ + j₂) (-j₂) = (Herm7.tr j₁ j₂ (Herm7.tr m₁ m₂ S)).a := by
          simp only [Herm7.value, Herm7.tr, nrd7]; ring
        have hdet' : (Herm7.tr j₁ j₂ (Herm7.tr m₁ m₂ S)).a * S.c =
            S.det + nrd7 (S.x + m₁ * S.c + j₁ * S.c) (S.y + m₂ * S.c + j₂ * S.c) := by
          simp only [Herm7.det, Herm7.tr, nrd7]; ring
        rw [e] at hv
        have hN' := nrd7_nonneg (S.x + m₁ * S.c + j₁ * S.c) (S.y + m₂ * S.c + j₂ * S.c)
        have ha' : 0 < (Herm7.tr j₁ j₂ (Herm7.tr m₁ m₂ S)).a := by
          by_contra hneg
          nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hc.le]
        have hca : S.c ≤ (Herm7.tr j₁ j₂ (Herm7.tr m₁ m₂ S)).a := by
          by_contra hlt'
          have h' := not_le.mp hlt'
          nlinarith [mul_lt_mul'' h' h' ha'.le ha'.le]
        nlinarith [mul_le_mul_of_nonneg_right hca hc.le]
      obtain ⟨k, s₁, s₂, j₁, j₂, hk, hs, hx, hy⟩ := deep7 _ _ S.c hc hmin
      have hkpos : 0 < k := by omega
      have hT' : Herm7.tr j₁ j₂ (Herm7.tr m₁ m₂ S) = ⟨7 * k, 7 * k, k * s₁, k * s₂⟩ := by
        have hdet' : (Herm7.tr j₁ j₂ (Herm7.tr m₁ m₂ S)).a * S.c = S.det + nrd7 (k * s₁) (k * s₂) := by
          rw [← hx, ← hy]; simp only [Herm7.det, Herm7.tr, nrd7]; ring
        have hks : nrd7 (k * s₁) (k * s₂) = 28 * k ^ 2 := by
          rw [← hs]; simp only [nrd7]; ring
        rw [hks, hk] at hdet'
        rw [hk] at h3
        have e0 : ((Herm7.tr j₁ j₂ (Herm7.tr m₁ m₂ S)).a - 7 * k) * (7 * k) = 0 := by linarith
        have ea : (Herm7.tr j₁ j₂ (Herm7.tr m₁ m₂ S)).a = 7 * k := by
          rcases mul_eq_zero.1 e0 with h | h
          · linarith
          · omega
        ext
        · exact ea
        · exact hk
        · exact hx
        · exact hy
      have i := (Herm7.isometric_tr m₁ m₂ S).trans (Herm7.isometric_tr j₁ j₂ (Herm7.tr m₁ m₂ S))
      rw [hT'] at i
      exact ⟨k, hkpos, i.trans (Herm7.six_smul k s₁ s₂ hs)⟩

/-- **Up to isometry, the positive forms attaining Hermite's bound are the multiples of `K`.** The forms `k K`,
`k > 0`, attain it (`Herm7.K_min`), and every form with `a > 0` and `det S > 0` that attains it is isometric to one
of them (`Herm7.extreme_descent`), by translations, the swap and `diag(1, −1)`. Read in hyperbolic space (not
formalised), among the points of integral forms only `K`'s and its mirror image's are farthest from the cusp. -/
theorem extreme7_unique : (∀ k : ℤ, 0 < k → (⟨7 * k, 7 * k, -5 * k, 3 * k⟩ : Herm7).Extreme) ∧
    ∀ S : Herm7, 0 < S.a → 0 < S.det → S.Extreme → ∃ k : ℤ, 0 < k ∧ S.Isometric ⟨7 * k, 7 * k, -5 * k, 3 * k⟩ := by
  refine ⟨fun k hk u₁ u₂ v₁ v₂ h => ?_, fun S ha hD hext => ?_⟩
  · have e₁ : (⟨7 * k, 7 * k, -5 * k, 3 * k⟩ : Herm7).det = 21 * k ^ 2 := by simp only [Herm7.det, nrd7]; ring
    have e₂ : (⟨7 * k, 7 * k, -5 * k, 3 * k⟩ : Herm7).value u₁ u₂ v₁ v₂ =
        k * (⟨7, 7, -5, 3⟩ : Herm7).value u₁ u₂ v₁ v₂ := by
      simp only [Herm7.value, nrd7]; ring
    rw [e₁, e₂]
    have h7 := Herm7.K_min u₁ u₂ v₁ v₂ h
    have h49 : 49 ≤ (⟨7, 7, -5, 3⟩ : Herm7).value u₁ u₂ v₁ v₂ ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h49 (sq_nonneg k)]
  · have hN := nrd7_nonneg S.x S.y
    have hd : S.det = S.a * S.c - nrd7 S.x S.y := rfl
    have hc : 0 < S.c := by
      by_contra hneg
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le (not_lt.mp hneg)]
    exact Herm7.extreme_descent _ S le_rfl hc hext hD

/-! ### The weak angle -/

/-- **No integral charge lattice gives the weak angle from its levels.** Give the weights of `S(U(2) × U(3))` an
invariant form `|colour|² + |isospin|² − γY²` with roots of norm `2`. The weight of `Q` has `|colour|² = 2/3`,
`|isospin|² = 1/2` and `Y = 1/6`, so if its norm `7/6 − γ/36` is an integer, then `γ ≡ 6 (mod 36)` and `|γ| ≥ 6`.
Hypercharge is then a current of level `k_Y = 2/|γ| ≤ 1/3` against the level `1` of isospin, and equal couplings at
unification give `sin²θ_W = 1/(1 + k_Y) ≥ 3/4`: `3/4` for `ℤ^{3,1}` (`γ = 6`), `21/22` for the lattice of
`ℚ(√−7)` (`γ = 42`), never the `3/8` of the grand unified groups, which needs `|γ| = 6/5`. -/
theorem weak_angle_bound (γ : ℚ) (hQ : ∃ n : ℤ, (7 / 6 - γ / 36 : ℚ) = n) :
    6 ≤ |γ| ∧ 3 / 4 ≤ 1 / (1 + 2 / |γ|) := by
  obtain ⟨n, hn⟩ := hQ
  have hγ : γ = 42 - 36 * n := by linarith
  have h6 : 6 ≤ |γ| := by
    rw [hγ]
    rcases le_or_gt n 1 with h | h
    · have : (n : ℚ) ≤ 1 := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (2 : ℚ) ≤ n := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
  refine ⟨h6, ?_⟩
  have hpos : 0 < |γ| := by linarith
  rw [le_div_iff₀ (by positivity)]
  have : 2 / |γ| ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
  linarith

end ChargeLattice
