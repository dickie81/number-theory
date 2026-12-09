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
such vector with `N = 6` is `K` (`chamber_characteristic`). These are the steps in `ℤ` of a selection argument whose
other steps are not formalised here: for primitive `n` the lattice orthogonal to `n` is even exactly when `n` is
characteristic and has discriminant `N`; a root system of rank three is `A₃`, `A₂ + A₁` or `A₁ + A₁ + A₁`, of
discriminants `4`, `6`, `8`; and every timelike vector is equivalent under the integer Lorentz group to one in the
chamber (Vinberg). Together they say that `K` is, up to that group, the only point at which the orthogonal lattice is
even and spanned by roots, and that the roots there are those of `SU(3) × SU(2)`.

In the family `S(U(m) × U(n))`, an invariant form with roots of norm `2` on both factors is integral on the weights
only if `m ∣ 1 + nz` and `n ∣ 1 + mz`, where `z` is the product of the two determinant characters, and it is
unimodular only if `z = ±1`. For `2 ≤ m ≤ n` this leaves `(m, n, z) = (2, 3, 1)` (`family`). The reduction to these
divisibility conditions (the determinant of the form is `−z`) is computed, not formalised here.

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

end ChargeLattice
