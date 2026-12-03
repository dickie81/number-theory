/-
# The Ihara zeta function of a graph: the Ihara–Bass formula, and its Riemann hypothesis is Ramanujan's bound

Plain statement. For a finite simple graph `G` with `n` vertices and `m` edges, the **Hashimoto matrix** `T`
(`hashimoto`) is the non-backtracking walk on the `2m` darts (Mathlib's `SimpleGraph.Dart`, the directed edges):
`T_{ef} = 1` when `f` starts where `e` ends and `f` is not `e` reversed. The **Ihara zeta function** is
`ζ_G(u) = 1/det(1 − uT)`, and `det(1 − uT)` (`zetaInv`, over `ℂ`) is its reciprocal.
* **The Ihara–Bass formula** (`ihara_bass`, `ihara_bass_mul`, `ihara_bass_regular`), over every commutative ring:
  `det(1 − uT) = (1 − u²)^(m − n)·det(1 − uA + u²(D − 1))` when `n ≤ m`, with `A` and `D` Mathlib's `adjMatrix` and
  `degMatrix`, and `det(1 − uT)(1 − u²)^n = (1 − u²)^m·det(1 − uA + u²(D − 1))` for every graph; for a
  `(q + 1)`-regular graph, `q ≥ 1`, `D − 1 = q`. Route (Bass, 1992): with `S` and `S'` the start and end incidence
  matrices of the darts and `J` the reversal (`startInc`, `termInc`, `rev`), `T = S'Sᵀ − J` (`hashimoto_eq`),
  `SᵀS' = A`, `SᵀS = S'ᵀS' = D`, `JS = S'` and `J² = 1`, so `(1 − uT)(1 − uJ) = (1 − u²) − (uS')(Sᵀ − uS'ᵀ)`; the
  homogeneous Sylvester identity `c^l det(c − XY) = c^k det(c − YX)` for `X` of size `k × l`
  (`det_smul_sub_mul_comm`, a block-matrix proof with no inverse) moves the product to the vertices, where it is
  `1 − uA + u²(D − 1)`, and the same identity with the dart–edge incidence matrix `B`, `BBᵀ = 1 + J` and `BᵀB = 2`,
  gives `det(1 − uJ) = (1 − u²)^m` (`det_rev_X`). The powers of `1 − u²` cancel in `R[X]`, where `1 − X²` is a
  non-zero-divisor (`isRegular_one_sub_X_sq`), and evaluation at `u` gives the formula.
* **The Riemann hypothesis is the Ramanujan bound** (`IsRamanujan`, `SatisfiesRH`, `satisfiesRH_iff_isRamanujan`):
  for a `(q + 1)`-regular graph, `q ≥ 1`, the zeros of `det(1 − uT)` off `u = ±1` are the roots of `1 − μu + qu²`,
  `μ` an eigenvalue of `A` (`zetaInv_eq_zero_iff`). The eigenvalues are real, with `|μ| ≤ q + 1`
  (`exists_real_of_mem_spectrum`, `norm_le_of_mem_spectrum`), and `μ = ±(q + 1)` gives the trivial zeros `±1, ±1/q`.
  For real `μ` the roots lie on the circle `|u| = q^(−1/2)` if and only if `μ² ≤ 4q` (`roots_norm_eq_iff`), and for
  `4q < μ² < (q + 1)²` one root has `1/q < |u| < 1` (`exists_root_strip`). So the Riemann hypothesis in Terras's
  form, that a pole of `ζ_G(q^(−s))` with `0 < Re s < 1` (a zero `u` with `1/q < |u| < 1`) has `Re s = 1/2`
  (`|u| = q^(−1/2)`), holds if and only if every nontrivial eigenvalue has `|μ| ≤ 2√q`; and then every zero other
  than `±1, ±1/q` lies on the circle (`norm_eq_of_isRamanujan`, `isRamanujan_iff_roots`). Connectedness is not needed.
-/
import Mathlib

open Finset Matrix

noncomputable section

namespace IharaZeta

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (R : Type*) [CommRing R]

/-! ## The incidence matrices of the darts -/

/-- **The start incidence matrix** `S_{ev} = 1` if the dart `e` starts at `v`. -/
def startInc : Matrix G.Dart V R := Matrix.of fun e v => if e.fst = v then 1 else 0

/-- **The end incidence matrix** `S'_{ev} = 1` if the dart `e` ends at `v`. -/
def termInc : Matrix G.Dart V R := Matrix.of fun e v => if e.snd = v then 1 else 0

/-- **The reversal of the darts** `J_{ef} = 1` if `f` is `e` reversed. -/
def rev : Matrix G.Dart G.Dart R := Matrix.of fun e f => if f = e.symm then 1 else 0

/-- **The Hashimoto (non-backtracking) edge matrix** `T_{ef} = 1` if the dart `f` starts where `e` ends and `f` is
not `e` reversed. -/
def hashimoto : Matrix G.Dart G.Dart R :=
  Matrix.of fun e f => if e.snd = f.fst ∧ f ≠ e.symm then 1 else 0

/-- **The dart–edge incidence matrix** `B_{eε} = 1` if the dart `e` lies on the edge `ε`. -/
def edgeInc : Matrix G.Dart G.edgeSet R := Matrix.of fun e ε => if (ε : Sym2 V) = e.edge then 1 else 0

omit [DecidableRel G.Adj] in
/-- **`T = S'Sᵀ − J`**: the darts `f` that start where `e` ends, less `e` reversed. -/
theorem hashimoto_eq : hashimoto G R = termInc G R * (startInc G R)ᵀ - rev G R := by
  ext e f
  simp only [hashimoto, termInc, startInc, rev, Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  by_cases h : f = e.symm
  · subst h; simp
  · simp [h, eq_comm]

/-- **`SᵀS' = A`**: one dart runs from `v` to `w` if `v ~ w`, and none otherwise. -/
theorem startInc_transpose_mul_termInc : (startInc G R)ᵀ * termInc G R = G.adjMatrix R := by
  ext v w
  simp only [termInc, startInc, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    SimpleGraph.adjMatrix_apply]
  simp_rw [ite_mul, one_mul, zero_mul, ← ite_and]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(v, w), h⟩]
    · simp
    · intro e _ he
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      exact he (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))
    · simp
  · refine Finset.sum_eq_zero fun e _ => ite_eq_right ?_
    rintro ⟨rfl, rfl⟩
    exact h e.adj

/-- **`SᵀS = D`**: `deg v` darts start at `v`. -/
theorem startInc_transpose_mul_self : (startInc G R)ᵀ * startInc G R = G.degMatrix R := by
  ext v w
  simp only [startInc, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply]
  simp_rw [ite_mul, one_mul, zero_mul, ← ite_and]
  split_ifs with h
  · subst h
    simp_rw [and_self]
    rw [Finset.sum_boole, ← G.dart_fst_fiber_card_eq_degree v]
  · refine Finset.sum_eq_zero fun e _ => ite_eq_right ?_
    rintro ⟨rfl, rfl⟩
    exact h rfl

/-- **`JS = S'`**: `e` reversed starts where `e` ends. -/
theorem rev_mul_startInc : rev G R * startInc G R = termInc G R := by
  ext e v
  simp only [rev, startInc, termInc, Matrix.of_apply, Matrix.mul_apply]
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

/-- **`SᵀJ = S'ᵀ`.** -/
theorem startInc_transpose_mul_rev : (startInc G R)ᵀ * rev G R = (termInc G R)ᵀ := by
  ext v f
  simp only [rev, startInc, termInc, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have : ∀ e : G.Dart, (f = e.symm ↔ e = f.symm) := fun e =>
    ⟨fun h => by rw [h, SimpleGraph.Dart.symm_symm], fun h => by rw [h, SimpleGraph.Dart.symm_symm]⟩
  simp_rw [this, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

/-- **`J² = 1`**: reversal is an involution. -/
theorem rev_mul_rev : rev G R * rev G R = 1 := by
  ext e f
  simp only [rev, Matrix.of_apply, Matrix.mul_apply, Matrix.one_apply]
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp [eq_comm]

/-- **`S'ᵀS' = D`**: `S' = JS` and `J² = 1`. -/
theorem termInc_transpose_mul_self : (termInc G R)ᵀ * termInc G R = G.degMatrix R := by
  rw [← startInc_transpose_mul_rev, ← rev_mul_startInc, Matrix.mul_assoc, ← Matrix.mul_assoc (rev G R),
    rev_mul_rev, Matrix.one_mul, startInc_transpose_mul_self]

/-- **`BBᵀ = 1 + J`**: two darts lie on the same edge if and only if they are equal or reversed. -/
theorem edgeInc_mul_transpose : edgeInc G R * (edgeInc G R)ᵀ = 1 + rev G R := by
  ext e f
  simp only [edgeInc, rev, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
    Matrix.one_apply]
  simp_rw [ite_mul, one_mul, zero_mul, ← ite_and]
  rw [Finset.sum_eq_single (⟨e.edge, e.edge_mem⟩ : G.edgeSet)]
  · simp only [true_and]
    by_cases h1 : e = f
    · subst h1; simp [e.symm_ne.symm]
    · by_cases h2 : f = e.symm
      · subst h2; simp [h1, SimpleGraph.Dart.edge_symm]
      · have : e.edge ≠ f.edge := by
          rw [Ne, SimpleGraph.dart_edge_eq_iff]
          rintro (h | h)
          · exact h1 h
          · exact h2 (by rw [h, SimpleGraph.Dart.symm_symm])
        simp [h1, h2, this]
  · intro ε _ hε
    rw [ite_eq_right]
    rintro ⟨h, -⟩
    exact hε (Subtype.ext h)
  · simp

/-- **`BᵀB = 2`**: each edge carries two darts. -/
theorem edgeInc_transpose_mul : (edgeInc G R)ᵀ * edgeInc G R = (2 : R) • 1 := by
  ext ε ε'
  simp only [edgeInc, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  simp_rw [ite_mul, one_mul, zero_mul, ← ite_and]
  by_cases h : ε = ε'
  · subst h
    simp_rw [and_self]
    rw [Finset.sum_boole]
    have := G.dart_edge_fiber_card (ε : Sym2 V) ε.2
    simp only [ite_true, mul_one]
    rw [← Nat.cast_ofNat, ← this]
    congr 2
    ext e
    simp [eq_comm]
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro e _
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      exact h (Subtype.ext (h1.trans h2.symm))

/-! ## The homogeneous Sylvester identity -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
variable {R} in
/-- **The homogeneous Sylvester (Weinstein–Aronszajn) identity**: for `X` of size `k × l` and `Y` of size `l × k`,
`c^l det(c − XY) = c^k det(c − YX)`, over every commutative ring. Proof: `[[1, X], [Y, c]]` times
`[[c, 0], [−Y, 1]]` is `[[c − XY, X], [0, c]]`, and the determinant of the first is `det(c − YX)`. -/
theorem det_smul_sub_mul_comm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (c : R) (X : Matrix m n R) (Y : Matrix n m R) :
    c ^ Fintype.card n * det (c • (1 : Matrix m m R) - X * Y) =
      c ^ Fintype.card m * det (c • (1 : Matrix n n R) - Y * X) := by
  have h2 : fromBlocks (1 : Matrix m m R) X Y (c • 1) * fromBlocks (c • 1) 0 (-Y) 1 =
      fromBlocks (c • 1 - X * Y) X 0 (c • 1) := by
    rw [fromBlocks_multiply]
    congr 1 <;> simp [sub_eq_add_neg, Matrix.mul_smul, Matrix.smul_mul]
  have h3 := congrArg det h2
  rw [det_mul, det_fromBlocks_one₁₁, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_smul, det_one,
    det_one, det_smul, det_one] at h3
  linear_combination -h3

/-! ## The Ihara–Bass formula -/

variable {R} in
/-- **`det(1 − uJ)`, before cancelling**: `(1 + u)^m det(1 − uJ) = (1 + u)^(2m)(1 − u)^m`, from
`1 − uJ = (1 + u) − uBBᵀ` and `BᵀB = 2`. -/
theorem det_rev_aux (u : R) :
    (1 + u) ^ Fintype.card G.edgeSet * det (1 - u • rev G R) =
      (1 + u) ^ (2 * Fintype.card G.edgeSet) * (1 - u) ^ Fintype.card G.edgeSet := by
  have e1 : 1 - u • rev G R =
      (1 + u) • (1 : Matrix G.Dart G.Dart R) - (u • edgeInc G R) * (edgeInc G R)ᵀ := by
    rw [Matrix.smul_mul, edgeInc_mul_transpose, add_smul, one_smul, smul_add]; abel
  have e2 : (1 + u) • (1 : Matrix G.edgeSet G.edgeSet R) - (edgeInc G R)ᵀ * (u • edgeInc G R) =
      (1 - u) • 1 := by
    rw [Matrix.mul_smul, edgeInc_transpose_mul, smul_smul, ← sub_smul]; congr 1; ring
  rw [e1, det_smul_sub_mul_comm, e2, det_smul, det_one, mul_one, ← SimpleGraph.edgeFinset_card,
    SimpleGraph.dart_card_eq_twice_card_edges]

variable {R} in
/-- **Bass's identity, before cancelling**: `det(1 − uT)·det(1 − uJ)·(1 − u²)^n = (1 − u²)^(2m)·det(1 − uA +
u²(D − 1))`, from `(1 − uT)(1 − uJ) = (1 − u²) − (uS')(Sᵀ − uS'ᵀ)` and the Sylvester identity. -/
theorem bass_aux (u : R) :
    det (1 - u • hashimoto G R) * det (1 - u • rev G R) * (1 - u ^ 2) ^ Fintype.card V =
      (1 - u ^ 2) ^ (2 * Fintype.card G.edgeSet) *
        det (1 - u • G.adjMatrix R + u ^ 2 • (G.degMatrix R - 1)) := by
  have hJ := rev_mul_rev G R
  have hSJ := startInc_transpose_mul_rev G R
  have hA := startInc_transpose_mul_termInc G R
  have hD := termInc_transpose_mul_self G R
  have e1 : (1 - u • hashimoto G R) * (1 - u • rev G R) = (1 - u ^ 2) • (1 : Matrix G.Dart G.Dart R) -
      (u • termInc G R) * ((startInc G R)ᵀ - u • (termInc G R)ᵀ) := by
    rw [hashimoto_eq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one,
      smul_sub, Matrix.mul_assoc, hJ, hSJ]
    module
  have e2 : (1 - u ^ 2) • (1 : Matrix V V R) - ((startInc G R)ᵀ - u • (termInc G R)ᵀ) * (u • termInc G R) =
      1 - u • G.adjMatrix R + u ^ 2 • (G.degMatrix R - 1) := by
    simp only [Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hA, hD]
    module
  rw [← det_mul, e1, mul_comm, det_smul_sub_mul_comm, e2, ← SimpleGraph.edgeFinset_card,
    SimpleGraph.dart_card_eq_twice_card_edges]

open Polynomial in
/-- **`1 − X²` is a non-zero-divisor in `R[X]`**: it is `−(X + 1)(X − 1)`, a unit times monic polynomials. -/
theorem isRegular_one_sub_X_sq : IsRegular (1 - X ^ 2 : R[X]) := by
  have h : (1 - X ^ 2 : R[X]) = -1 * ((X + C (1 : R)) * (X - C (1 : R))) := by simp only [map_one]; ring
  rw [h]
  exact isUnit_neg_one.isRegular.mul ((monic_X_add_C 1).isRegular.mul (monic_X_sub_C 1).isRegular)

open Polynomial in
/-- `det(1 − XT)` evaluated at `u` is `det(1 − uT)`. -/
theorem eval_det_hashimoto (u : R) :
    (det (1 - (X : R[X]) • hashimoto G R[X])).eval u = det (1 - u • hashimoto G R) := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext e f
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    hashimoto, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> simp

open Polynomial in
/-- `det(1 − XA + X²(D − 1))` evaluated at `u` is `det(1 − uA + u²(D − 1))`. -/
theorem eval_det_bass (u : R) :
    (det (1 - (X : R[X]) • G.adjMatrix R[X] + (X : R[X]) ^ 2 • (G.degMatrix R[X] - 1))).eval u =
      det (1 - u • G.adjMatrix R + u ^ 2 • (G.degMatrix R - 1)) := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext v w
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> simp

open Polynomial in
/-- **`det(1 − XJ) = (1 − X²)^m`** in `R[X]`: cancel the monic `(X + 1)^m` in `det_rev_aux`. -/
theorem det_rev_X : det (1 - (X : R[X]) • rev G R[X]) = (1 - (X : R[X]) ^ 2) ^ Fintype.card G.edgeSet := by
  have h := det_rev_aux G (X : R[X])
  have hreg : IsRegular ((X + C (1 : R)) ^ Fintype.card G.edgeSet : R[X]) := ((monic_X_add_C 1).pow _).isRegular
  apply hreg.left
  simp only [map_one] at h ⊢
  rw [add_comm X 1, h, show (1 - (X : R[X]) ^ 2) = (1 + X) * (1 - X) by ring, mul_pow, two_mul, pow_add]
  ring

open Polynomial in
/-- **The Ihara–Bass identity in `R[X]`**: `det(1 − XT)(1 − X²)^n = (1 − X²)^m det(1 − XA + X²(D − 1))`. -/
theorem ihara_bass_X :
    det (1 - (X : R[X]) • hashimoto G R[X]) * (1 - (X : R[X]) ^ 2) ^ Fintype.card V =
      (1 - (X : R[X]) ^ 2) ^ Fintype.card G.edgeSet *
        det (1 - (X : R[X]) • G.adjMatrix R[X] + (X : R[X]) ^ 2 • (G.degMatrix R[X] - 1)) := by
  have h := bass_aux G (X : R[X])
  rw [det_rev_X] at h
  apply ((isRegular_one_sub_X_sq R).pow (Fintype.card G.edgeSet)).left
  simp only
  linear_combination h

/-- **The Ihara–Bass formula, for every graph**: `det(1 − uT)(1 − u²)^n = (1 − u²)^m·det(1 − uA + u²(D − 1))`,
with `n` vertices and `m` edges, for every `u` in every commutative ring. -/
theorem ihara_bass_mul (u : R) :
    det (1 - u • hashimoto G R) * (1 - u ^ 2) ^ Fintype.card V =
      (1 - u ^ 2) ^ #G.edgeFinset * det (1 - u • G.adjMatrix R + u ^ 2 • (G.degMatrix R - 1)) := by
  have h := congrArg (Polynomial.eval u) (ihara_bass_X G R)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, eval_det_hashimoto, eval_det_bass] at h
  rw [SimpleGraph.edgeFinset_card, h]

open Polynomial in
/-- **The Ihara–Bass formula** (Ihara 1966, Bass 1992): for a graph with `n` vertices and `m ≥ n` edges,
`det(1 − uT) = (1 − u²)^(m − n)·det(1 − uA + u²(D − 1))`, for every `u` in every commutative ring. -/
theorem ihara_bass (u : R) (h : Fintype.card V ≤ #G.edgeFinset) :
    det (1 - u • hashimoto G R) =
      (1 - u ^ 2) ^ (#G.edgeFinset - Fintype.card V) *
        det (1 - u • G.adjMatrix R + u ^ 2 • (G.degMatrix R - 1)) := by
  have hX : det (1 - (X : R[X]) • hashimoto G R[X]) =
      (1 - (X : R[X]) ^ 2) ^ (#G.edgeFinset - Fintype.card V) *
        det (1 - (X : R[X]) • G.adjMatrix R[X] + (X : R[X]) ^ 2 • (G.degMatrix R[X] - 1)) := by
    apply ((isRegular_one_sub_X_sq R).pow (Fintype.card V)).right
    have := ihara_bass_X G R
    rw [← SimpleGraph.edgeFinset_card, ← Nat.sub_add_cancel h, pow_add] at this
    simp only
    linear_combination this
  have h2 := congrArg (Polynomial.eval u) hX
  simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, eval_det_hashimoto, eval_det_bass] using h2


/-! ## The quadratic `1 − λu + qu²` -/

/-- **Roots on the circle**: for real `λ` with `λ² ≤ 4q`, every root of `1 − λu + qu²` has `|u| = q^(−1/2)`.
A real root is the double root `λ/(2q)`; a nonreal one has `2q·Re u = λ`, and then `q|u|² = 1`. -/
theorem norm_eq_of_sq_le {q r : ℝ} (hq : 0 < q) (hr : r ^ 2 ≤ 4 * q) {u : ℂ}
    (hu : 1 - r * u + q * u ^ 2 = 0) : ‖u‖ = (√q)⁻¹ := by
  have hre := congrArg Complex.re hu
  have him := congrArg Complex.im hu
  simp only [pow_two, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im, Complex.zero_re,
    Complex.zero_im, zero_mul, sub_zero, add_zero, zero_sub] at hre him
  have key : q * (u.re ^ 2 + u.im ^ 2) = 1 := by
    rcases eq_or_ne u.im 0 with h | h
    · rw [h] at hre ⊢
      have h2 : (2 * q * u.re - r) ^ 2 = r ^ 2 - 4 * q := by linear_combination (4 * q) * hre
      have h3 : 2 * q * u.re - r = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
        (le_antisymm (by linarith) (sq_nonneg _))
      linear_combination -hre + u.re * h3
    · have hx : 2 * q * u.re - r = 0 := by
        have : u.im * (2 * q * u.re - r) = 0 := by linear_combination him
        exact (mul_eq_zero.1 this).resolve_left h
      linear_combination -hre + u.re * hx
  rw [Complex.norm_eq_sqrt_sq_add_sq, ← Real.sqrt_inv]
  congr 1
  field_simp
  linear_combination key

/-- **The converse, root by root**: if a root of `1 − λu + qu²`, `λ` real, has `|u| = q^(−1/2)`, then
`λ² ≤ 4q`: `λ = 2q·Re u` (or `λ = 2/u` for a real root), and `|Re u| ≤ |u|`. -/
theorem sq_le_of_norm_eq {q r : ℝ} (hq : 0 < q) {u : ℂ} (hu : 1 - r * u + q * u ^ 2 = 0)
    (hn : ‖u‖ = (√q)⁻¹) : r ^ 2 ≤ 4 * q := by
  have hre := congrArg Complex.re hu
  have him := congrArg Complex.im hu
  simp only [pow_two, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im, Complex.zero_re,
    Complex.zero_im, zero_mul, sub_zero, add_zero, zero_sub] at hre him
  have key : q * (u.re ^ 2 + u.im ^ 2) = 1 := by
    have h := congrArg (· ^ 2) hn
    simp only [Complex.norm_eq_sqrt_sq_add_sq, inv_pow] at h
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hq.le] at h
    rw [h]; field_simp
  rcases eq_or_ne u.im 0 with h | h
  · rw [h] at hre key
    have h2 : r * u.re = 2 := by linear_combination -hre + key
    have : r ^ 2 = 4 * q := by linear_combination (-r ^ 2) * key + q * (r * u.re + 2) * h2
    exact this.le
  · have hx : 2 * q * u.re - r = 0 := by
      have : u.im * (2 * q * u.re - r) = 0 := by linear_combination him
      exact (mul_eq_zero.1 this).resolve_left h
    have : r ^ 2 - 4 * q = -(4 * q ^ 2 * u.im ^ 2) := by
      linear_combination (-(r + 2 * q * u.re)) * hx + 4 * q * key
    nlinarith [sq_nonneg u.im]

/-- **The real root** `(λ + s)/(2q)` of `1 − λu + qu²`, with `s² = λ² − 4q`. -/
theorem root_real {q r : ℝ} (hq : 0 < q) (s : ℝ) (hs : s ^ 2 = r ^ 2 - 4 * q) :
    1 - r * ((r + s) / (2 * q)) + q * ((r + s) / (2 * q)) ^ 2 = 0 := by
  field_simp
  linear_combination hs

/-- **The roots of `1 − λu + qu²` lie on the circle `|u| = q^(−1/2)` if and only if `λ² ≤ 4q`**, for real `λ` and
`q > 0`: the core lemma of the Riemann hypothesis for graphs. -/
theorem roots_norm_eq_iff {q r : ℝ} (hq : 0 < q) :
    (∀ u : ℂ, 1 - r * u + q * u ^ 2 = 0 → ‖u‖ = (√q)⁻¹) ↔ r ^ 2 ≤ 4 * q := by
  refine ⟨fun h => ?_, fun h u hu => norm_eq_of_sq_le hq h hu⟩
  by_contra hlt
  push Not at hlt
  set s := √(r ^ 2 - 4 * q)
  have hs : s ^ 2 = r ^ 2 - 4 * q := Real.sq_sqrt (by linarith)
  have hroot := root_real hq s hs
  have hu : 1 - r * (((r + s) / (2 * q) : ℝ) : ℂ) + q * (((r + s) / (2 * q) : ℝ) : ℂ) ^ 2 = 0 := by
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hroot
  exact absurd (sq_le_of_norm_eq hq hu (h _ hu)) (not_le.2 hlt)

/-- For `2√q < λ < q + 1`, `q ≥ 1`, the root `(λ + √(λ² − 4q))/(2q)` lies in `(1/q, 1)`. -/
theorem exists_root_strip_pos {q r : ℝ} (hq : 1 ≤ q) (h1 : 4 * q < r ^ 2) (hr : 0 < r) (h2 : r < q + 1) :
    ∃ u : ℝ, 1 - r * u + q * u ^ 2 = 0 ∧ q⁻¹ < u ∧ u < 1 := by
  set s := √(r ^ 2 - 4 * q)
  have hs : s ^ 2 = r ^ 2 - 4 * q := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hq0 : 0 < q := by linarith
  refine ⟨(r + s) / (2 * q), root_real hq0 s hs, ?_, ?_⟩
  · rw [inv_eq_one_div, div_lt_div_iff₀ hq0 (by positivity)]
    nlinarith
  · rw [div_lt_one (by positivity)]
    have : s < 2 * q - r := by
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    linarith

/-- **A root in the critical strip**: for real `λ` with `4q < λ²` and `|λ| < q + 1`, `q ≥ 1`, some root `u` of
`1 − λu + qu²` has `1/q < |u| < 1`. -/
theorem exists_root_strip {q r : ℝ} (hq : 1 ≤ q) (h1 : 4 * q < r ^ 2) (h2 : |r| < q + 1) :
    ∃ u : ℂ, 1 - r * u + q * u ^ 2 = 0 ∧ q⁻¹ < ‖u‖ ∧ ‖u‖ < 1 := by
  have hq0 : 0 < q := by linarith
  have hr0 : r ≠ 0 := by rintro rfl; nlinarith
  rcases lt_or_gt_of_ne hr0 with hr | hr
  · obtain ⟨u, hu, hu1, hu2⟩ := exists_root_strip_pos hq (by rwa [neg_sq]) (neg_pos.2 hr)
      (by rwa [abs_of_neg hr] at h2)
    have hupos : 0 < u := lt_trans (by positivity) hu1
    refine ⟨((-u : ℝ) : ℂ), ?_, ?_, ?_⟩
    · have := congrArg (fun x : ℝ => (x : ℂ)) hu
      push_cast at this ⊢
      linear_combination this
    · rwa [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hupos]
    · rwa [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hupos]
  · obtain ⟨u, hu, hu1, hu2⟩ := exists_root_strip_pos hq h1 hr (by rwa [abs_of_pos hr] at h2)
    have hupos : 0 < u := lt_trans (by positivity) hu1
    refine ⟨(u : ℂ), ?_, ?_, ?_⟩
    · exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hu
    · rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hupos]
    · rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hupos]

/-! ## Spectra -/

/-- `μ` is in the spectrum of a complex matrix `M` if and only if `det(μ − M) = 0`. -/
theorem mem_spectrum_iff_det {M : Matrix V V ℂ} {μ : ℂ} : μ ∈ spectrum ℂ M ↔ det (μ • 1 - M) = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, Algebra.algebraMap_eq_smul_one]

/-- An element of the spectrum of a complex matrix has an eigenvector. -/
theorem exists_eigvec {M : Matrix V V ℂ} {μ : ℂ} (h : μ ∈ spectrum ℂ M) :
    ∃ v : V → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at h
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  exact ⟨v, hv.2, by simpa using hv.apply_eq_smul⟩

/-- **`det(1 − uM + au²) = 0` if and only if `1 − μu + au² = 0` for an eigenvalue `μ` of `M`**: off `u = 0`,
`1 − uM + au² = u((1 + au²)/u − M)`. -/
theorem det_eq_zero_iff_exists (M : Matrix V V ℂ) (a u : ℂ) :
    det (1 - u • M + (a * u ^ 2) • 1) = 0 ↔ ∃ μ ∈ spectrum ℂ M, 1 - μ * u + a * u ^ 2 = 0 := by
  by_cases hu : u = 0
  · subst hu; simp
  · set ν := (1 + a * u ^ 2) / u with hν
    have e : 1 - u • M + (a * u ^ 2) • 1 = u • (ν • 1 - M) := by
      rw [smul_sub, smul_smul, show u * ν = 1 + a * u ^ 2 by rw [hν]; field_simp, add_smul, one_smul]
      abel
    rw [e, det_smul, mul_eq_zero, ← mem_spectrum_iff_det]
    simp only [pow_eq_zero_iff', hu, false_and, false_or]
    constructor
    · intro h; exact ⟨ν, h, by rw [hν]; field_simp; ring⟩
    · rintro ⟨μ, hμ, h⟩
      have : μ = ν := by rw [hν]; field_simp; linear_combination -h
      rwa [← this]

/-! ## The adjacency spectrum of a regular graph -/

/-- **The eigenvalues of a graph are real**: `A` is Hermitian (Mathlib's `isHermitian_adjMatrix`). -/
theorem exists_real_of_mem_spectrum {μ : ℂ} (hμ : μ ∈ spectrum ℂ (G.adjMatrix ℂ)) : ∃ r : ℝ, μ = r := by
  rw [(G.isHermitian_adjMatrix ℂ).spectrum_eq_image_range] at hμ
  obtain ⟨r, -, rfl⟩ := hμ
  exact ⟨r, rfl⟩

/-- **The eigenvalues of a `d`-regular graph have `|μ| ≤ d`**: at a vertex `x` where an eigenvector `v` has the
largest `|v(x)|`, `|μ||v(x)| = |Σ_{y ~ x} v(y)| ≤ d|v(x)|`. -/
theorem norm_le_of_mem_spectrum {d : ℕ} (hreg : G.IsRegularOfDegree d) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (G.adjMatrix ℂ)) : ‖μ‖ ≤ d := by
  obtain ⟨v, hv, h⟩ := exists_eigvec hμ
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hv (funext fun x => isEmptyElim x)
  obtain ⟨x, hx⟩ := Finite.exists_max fun y => ‖v y‖
  have hx0 : 0 < ‖v x‖ := by
    rcases (norm_nonneg (v x)).lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      exact hv (funext fun y => norm_eq_zero.1 (le_antisymm (h0 ▸ hx y) (norm_nonneg _)))
  have e := congrFun h x
  rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at e
  have h1 : ‖μ‖ * ‖v x‖ ≤ d * ‖v x‖ := by
    rw [← norm_mul, ← e]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (‖v x‖) fun y _ => hx y).trans ?_
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq, nsmul_eq_mul]
  exact le_of_mul_le_mul_right h1 hx0

/-- **`D − 1 = q`** for a `(q + 1)`-regular graph. -/
theorem degMatrix_sub_one {q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) :
    G.degMatrix R - 1 = (q : R) • (1 : Matrix V V R) := by
  ext v w
  simp only [SimpleGraph.degMatrix, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply,
    hreg.degree_eq, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-- **The Ihara–Bass formula for a `(q + 1)`-regular graph**, `q ≥ 1`, with `n` vertices and `m` edges:
`det(1 − uT) = (1 − u²)^(m − n)·det(1 − uA + qu²)`, for every `u` in every commutative ring. Here `m ≥ n`, since
`2m = (q + 1)n`. -/
theorem ihara_bass_regular {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (u : R) :
    det (1 - u • hashimoto G R) =
      (1 - u ^ 2) ^ (#G.edgeFinset - Fintype.card V) * det (1 - u • G.adjMatrix R + ((q : R) * u ^ 2) • 1) := by
  have hmn : Fintype.card V ≤ #G.edgeFinset := by
    have h := G.sum_degrees_eq_twice_card_edges
    simp only [hreg.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
    nlinarith
  rw [ihara_bass G R u hmn, degMatrix_sub_one G R hreg, smul_smul, mul_comm (u ^ 2)]

/-- **`|λ| ≤ 2√q` if and only if `λ² ≤ 4q`.** -/
theorem abs_le_two_sqrt_iff {q r : ℝ} (hq : 0 ≤ q) : |r| ≤ 2 * √q ↔ r ^ 2 ≤ 4 * q := by
  have e : 2 * √q = √(4 * q) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [e, Real.le_sqrt (abs_nonneg r) (by positivity), sq_abs]

/-! ## The Ihara zeta function and its Riemann hypothesis -/

/-- **The reciprocal of the Ihara zeta function**, `ζ_G(u)⁻¹ = det(1 − uT)`, `T` the Hashimoto matrix. -/
def zetaInv (u : ℂ) : ℂ := det (1 - u • hashimoto G ℂ)

/-- **A Ramanujan graph** (Lubotzky, Phillips and Sarnak, 1988): for a `(q + 1)`-regular graph, every eigenvalue
`μ` of the adjacency matrix with `|μ| ≠ q + 1`, a nontrivial one, has `|μ| ≤ 2√q`. -/
def IsRamanujan (q : ℕ) : Prop :=
  ∀ μ ∈ spectrum ℂ (G.adjMatrix ℂ), ‖μ‖ ≠ q + 1 → ‖μ‖ ≤ 2 * √q

/-- **The Riemann hypothesis for the Ihara zeta function** of a `(q + 1)`-regular graph, in Terras's form: with
`u = q^(−s)`, every pole of `ζ_G` in the critical strip `0 < Re s < 1` has `Re s = 1/2`. That is, every zero `u` of
`det(1 − uT)` with `1/q < |u| < 1` has `|u| = q^(−1/2)`. The trivial zeros `±1` and `±1/q` lie on the edges of the
strip (`norm_eq_of_isRamanujan`). -/
def SatisfiesRH (q : ℕ) : Prop :=
  ∀ u : ℂ, zetaInv G u = 0 → (q : ℝ)⁻¹ < ‖u‖ → ‖u‖ < 1 → ‖u‖ = (√q)⁻¹

/-- **The zeros of `det(1 − uT)` off `u = ±1`**, for a `(q + 1)`-regular graph: `u` is one if and only if
`1 − μu + qu² = 0` for an eigenvalue `μ` of `A`, by the Ihara–Bass formula, since `D − 1 = q`. -/
theorem zetaInv_eq_zero_iff {q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) {u : ℂ} (hu : u ^ 2 ≠ 1) :
    zetaInv G u = 0 ↔ ∃ μ ∈ spectrum ℂ (G.adjMatrix ℂ), 1 - μ * u + q * u ^ 2 = 0 := by
  have h := ihara_bass_mul G ℂ u
  rw [degMatrix_sub_one G ℂ hreg, smul_smul, mul_comm (u ^ 2)] at h
  rw [← det_eq_zero_iff_exists, zetaInv]
  have hc : (1 - u ^ 2) ^ Fintype.card V ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 (Ne.symm hu))
  constructor
  · intro hz
    rw [hz, zero_mul] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ (sub_ne_zero.2 (Ne.symm hu)))
  · intro hd
    rw [hd, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_right hc

/-- **The nontrivial zeros of a Ramanujan graph's zeta lie on the circle**: for a `(q + 1)`-regular Ramanujan
graph, every zero `u` of `det(1 − uT)` other than `±1` and `±1/q` has `|u| = q^(−1/2)`. The eigenvalues `±(q + 1)`
give the zeros `±1, ±1/q`, and the others have `μ² ≤ 4q` (`norm_eq_of_sq_le`). -/
theorem norm_eq_of_isRamanujan {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (h : IsRamanujan G q)
    {u : ℂ} (hz : zetaInv G u = 0) (h1 : u ≠ 1) (h2 : u ≠ -1) (h3 : u ≠ (q : ℂ)⁻¹) (h4 : u ≠ -(q : ℂ)⁻¹) :
    ‖u‖ = (√q)⁻¹ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hu2 : u ^ 2 ≠ 1 := by
    intro h'
    have : (u - 1) * (u + 1) = 0 := by linear_combination h'
    rcases mul_eq_zero.1 this with h'' | h''
    · exact h1 (by linear_combination h'')
    · exact h2 (by linear_combination h'')
  obtain ⟨μ, hμ, hroot⟩ := (zetaInv_eq_zero_iff G hreg hu2).1 hz
  obtain ⟨r, rfl⟩ := exists_real_of_mem_spectrum G hμ
  have hroot' : 1 - (r : ℂ) * u + ((q : ℝ) : ℂ) * u ^ 2 = 0 := by rw [Complex.ofReal_natCast]; exact hroot
  by_cases hne : ‖(r : ℂ)‖ = q + 1
  · exfalso
    rw [Complex.norm_real, Real.norm_eq_abs] at hne
    rcases (abs_eq (by positivity)).1 hne with hr | hr
    · have : (1 - u) * (1 - q * u) = 0 := by rw [hr] at hroot; push_cast at hroot; linear_combination hroot
      rcases mul_eq_zero.1 this with h' | h'
      · exact h1 (by linear_combination -h')
      · exact h3 (by field_simp; linear_combination -h')
    · have : (1 + u) * (1 + q * u) = 0 := by rw [hr] at hroot; push_cast at hroot; linear_combination hroot
      rcases mul_eq_zero.1 this with h' | h'
      · exact h2 (by linear_combination h')
      · exact h4 (by field_simp; linear_combination h')
  · have hle := h _ hμ hne
    rw [Complex.norm_real, Real.norm_eq_abs] at hle
    exact norm_eq_of_sq_le hq0 ((abs_le_two_sqrt_iff hq0.le).1 hle) hroot'

/-- **Ramanujan ⇒ RH**: the zeros in the strip `1/q < |u| < 1` are not trivial. -/
theorem satisfiesRH_of_isRamanujan {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1))
    (h : IsRamanujan G q) : SatisfiesRH G q := by
  intro u hz h1 h2
  refine norm_eq_of_isRamanujan G hq hreg h hz ?_ ?_ ?_ ?_ <;> rintro rfl <;> simp at h1 h2

/-- **RH ⇒ Ramanujan**: an eigenvalue with `2√q < |μ| < q + 1` gives a zero `u` of `det(1 − uT)` with
`1/q < |u| < 1` (`exists_root_strip`), which RH puts on `|u| = q^(−1/2)`, and then `μ² ≤ 4q` (`sq_le_of_norm_eq`). -/
theorem isRamanujan_of_satisfiesRH {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1))
    (h : SatisfiesRH G q) : IsRamanujan G q := by
  intro μ hμ hne
  have hle := norm_le_of_mem_spectrum G hreg hμ
  obtain ⟨r, rfl⟩ := exists_real_of_mem_spectrum G hμ
  rw [Complex.norm_real, Real.norm_eq_abs] at hle hne ⊢
  push_cast at hle
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  by_contra hgt
  have h4 : 4 * (q : ℝ) < r ^ 2 := not_le.1 fun h4 => hgt ((abs_le_two_sqrt_iff hq0.le).2 h4)
  obtain ⟨u, hu, hu1, hu2⟩ := exists_root_strip hq1 h4 (lt_of_le_of_ne hle hne)
  have hu2' : u ^ 2 ≠ 1 := by
    intro h'
    have := congrArg norm h'
    rw [norm_pow, norm_one] at this
    nlinarith [norm_nonneg u]
  have hz : zetaInv G u = 0 :=
    (zetaInv_eq_zero_iff G hreg hu2').2 ⟨r, hμ, by rw [← Complex.ofReal_natCast]; exact hu⟩
  exact absurd (sq_le_of_norm_eq hq0 hu (h u hz hu1 hu2)) (not_le.2 h4)

/-- **The Ihara zeta function of a `(q + 1)`-regular graph, `q ≥ 1`, satisfies the Riemann hypothesis if and only if
the graph is Ramanujan** (Ihara 1966, Sunada 1986; see Terras, *Zeta Functions of Graphs*, 2011). Connectedness is
not needed. -/
theorem satisfiesRH_iff_isRamanujan {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) :
    SatisfiesRH G q ↔ IsRamanujan G q :=
  ⟨isRamanujan_of_satisfiesRH G hq hreg, satisfiesRH_of_isRamanujan G hq hreg⟩


/-- **Ramanujan, root by root**: a graph is Ramanujan for `q ≥ 1` if and only if, for every eigenvalue `μ` of `A`
with `|μ| ≠ q + 1`, both roots of `1 − μu + qu²` lie on the circle `|u| = q^(−1/2)` (`roots_norm_eq_iff`). -/
theorem isRamanujan_iff_roots {q : ℕ} (hq : 1 ≤ q) :
    IsRamanujan G q ↔ ∀ μ ∈ spectrum ℂ (G.adjMatrix ℂ), ‖μ‖ ≠ q + 1 →
      ∀ u : ℂ, 1 - μ * u + q * u ^ 2 = 0 → ‖u‖ = (√q)⁻¹ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  refine forall₂_congr fun μ hμ => imp_congr_right fun _ => ?_
  obtain ⟨r, rfl⟩ := exists_real_of_mem_spectrum G hμ
  have e : ∀ u : ℂ, (1 - (r : ℂ) * u + (q : ℂ) * u ^ 2 = 0) ↔ (1 - (r : ℂ) * u + ((q : ℝ) : ℂ) * u ^ 2 = 0) := by
    intro u; rw [Complex.ofReal_natCast]
  simp_rw [e]
  rw [roots_norm_eq_iff hq0, Complex.norm_real, Real.norm_eq_abs, abs_le_two_sqrt_iff hq0.le]

end IharaZeta
