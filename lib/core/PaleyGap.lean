/-
# The Paley graph: its eigenvalues are Gauss sums, and its spectral gap is `|g| = √p`

Plain statement. For a prime `p ≡ 1 mod 4` the Paley graph (`paley`) is Mathlib's additive Cayley graph of `ZMod p` on
the nonzero squares (`squares`, `mem_squares`): since `−1` is a square, `x ~ y` if and only if `χ(y − x) = 1`, with
`χ` the quadratic character (`paley_adj`). Its adjacency operator `A` (`adj`, `(Af)(x) = Σ_{y ~ x} f(y)`: `adj_apply`)
and its Laplacian `L` (`lap`) are the operators on `ℓ²(ZMod p)` of Mathlib's `SimpleGraph.adjMatrix` and
`SimpleGraph.lapMatrix`.
* **The Jacobsthal matrix** (`jacobsthal`, `two_smul_adjMatrix`, `jacobsthal_mul_self`, `chi_corr`): with
  `Q_{xy} = χ(y − x)` and `J` the all-ones matrix, `2A = J − I + Q` and `Q² = pI − J`. The second is the
  autocorrelation `Σ_t χ(t)χ(c − t) = −1` for `c ≠ 0`, Mathlib's Jacobi sum `J(χ, χ) = −χ(−1)`.
* **Eigenvectors and eigenvalues** (`adj_charVec`, `eig`, `gauss_sq`, `gauss_eq_sqrt`, `eig_of_ne_zero`, `card_eig`,
  `inner_charVec`): the additive characters `ψ_a(x) = e(ax/p)` (Mathlib's `ZMod.stdAddChar`) are orthogonal,
  `⟨ψ_a, ψ_b⟩ = p·[a = b]`, and `Aψ_a = λ_aψ_a` with `λ_0 = (p − 1)/2` and `λ_a = (−1 + χ(a)g)/2` off `0`, where
  `g = Σ_t χ(t)e(t/p)` is the Gauss sum (Mathlib's `gaussSum`). `g` is real and `g² = χ(−1)p = p`, so `g = ±√p`, the
  nontrivial eigenvalues are `(−1 ± √p)/2`, and each is `λ_a` at exactly `(p − 1)/2` frequencies `a`.
* **The spectrum** (`spectrum_adjMatrix`): the spectrum of Mathlib's `adjMatrix` is
  `{(p − 1)/2, (−1 + √p)/2, (−1 − √p)/2}`, all of it: an eigenvector `v` with `Σv ≠ 0` has eigenvalue `(p − 1)/2`, and
  one with `Σv = 0` has `Qv = (2μ + 1)v`, so `(2μ + 1)² = p`.
* **The spectral gap** (`re_inner_adj_le`, `neg_le_re_inner_adj`, `norm_adj_le`): for every `f` with `Σ_x f(x) = 0`,
  `−((√p + 1)/2)‖f‖² ≤ re⟨Af, f⟩ ≤ ((√p − 1)/2)‖f‖²` and `‖Af‖ ≤ ((√p + 1)/2)‖f‖`, in the norm of `ℓ²`. On mean-zero
  `f`, `2Af = Qf − f` (`two_smul_adj`) and `‖Qf‖² = ⟨Q²f, f⟩ = p‖f‖²` (`norm_jac`); Cauchy–Schwarz does the rest.
* **The mass gap** (`isRegular`, `lap_eq`, `lap_const`, `re_inner_lap_ge`, `gap_pos`, `lap_eq_zero_iff`, `connected`):
  the graph is `(p − 1)/2`-regular, so `L = (p − 1)/2 − A`; `L` kills the constants, and `re⟨Lf, f⟩ ≥ Δ‖f‖²` on
  mean-zero `f`, with `Δ = (p − √p)/2 > 0`. So the kernel of `L` is the constants, and the graph is connected: the
  indicator of a connected component lies in the kernel.
The arithmetic is `|g| = √p`, square-root cancellation in a character sum: up to sign the `χ(a)g`, `a ≠ 0`, are the
eigenvalues of Frobenius of the Artin–Schreier curve `y^p − y = x²`, and `|g| = √p` is the Riemann hypothesis for that
curve, the simplest case of Weil's. Gauss's sign `g = +√p` is not needed and not proved.
-/
import Mathlib

open Complex ComplexConjugate Finset Matrix WithLp
open scoped InnerProductSpace

/- As in `QuadSplit`: with `[Fact p.Prime]`, `-x` in `ZMod p` elaborates through "a simple nilpotent additive group is
commutative", and `rw`, `ring` and `simp` fail on it; erased. -/
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

noncomputable section

namespace PaleyGap

variable {p : ℕ} [Fact p.Prime]

/-! ## The graph -/

variable (p) in
/-- **The nonzero squares of `ZMod p`**: the `x` with `χ(x) = 1`, `χ` the quadratic character (`mem_squares`). -/
def squares : Set (ZMod p) := {x | quadraticChar (ZMod p) x = 1}

/-- Membership in `squares p` is decidable: it is `χ(x) = 1` in `ℤ`. -/
instance : DecidablePred (· ∈ squares p) :=
  fun x => inferInstanceAs (Decidable (quadraticChar (ZMod p) x = 1))

/-- **The nonzero squares**: `x ∈ squares p` if and only if `x` is a nonzero square. -/
theorem mem_squares {x : ZMod p} : x ∈ squares p ↔ x ≠ 0 ∧ IsSquare x := by
  change quadraticChar (ZMod p) x = 1 ↔ _
  by_cases hx : x = 0
  · simp [hx]
  · rw [quadraticChar_one_iff_isSquare hx]; simp [hx]

variable (p) in
/-- **The Paley graph**: Mathlib's additive Cayley graph of `ZMod p` on the nonzero squares, `x ~ y` when `x ≠ y`
and `y − x` or `x − y` is a nonzero square. -/
def paley : SimpleGraph (ZMod p) := SimpleGraph.addCayley (squares p)

/-- The adjacency of `paley p` is decidable, from Mathlib's instance for Cayley graphs. -/
instance : DecidableRel (paley p).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.addCayley (squares p)).Adj)

/-- `p ≡ 1 mod 4` makes `p` odd. -/
lemma ringChar_ne_two (hp : p % 4 = 1) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; omega

/-- **`−1` is a square mod `p`**: `χ(−1) = 1` for `p ≡ 1 mod 4`. -/
theorem chi_neg_one (hp : p % 4 = 1) : quadraticChar (ZMod p) (-1) = 1 := by
  rw [quadraticChar_one_iff_isSquare (neg_ne_zero.2 one_ne_zero), FiniteField.isSquare_neg_one_iff,
    ZMod.card]
  omega

/-- `χ(−t) = χ(t)`, from `χ(−1) = 1`. -/
lemma chi_neg (hp : p % 4 = 1) (t : ZMod p) :
    quadraticChar (ZMod p) (-t) = quadraticChar (ZMod p) t := by
  rw [neg_eq_neg_one_mul, map_mul, chi_neg_one hp, one_mul]

/-- **The adjacency of the Paley graph**: `x ~ y` if and only if `χ(y − x) = 1`. -/
theorem paley_adj (hp : p % 4 = 1) {x y : ZMod p} :
    (paley p).Adj x y ↔ quadraticChar (ZMod p) (y - x) = 1 := by
  rw [paley, SimpleGraph.addCayley_adj]
  simp only [squares, Set.mem_ofPred_eq]
  rw [show -x + y = y - x by abel, show -y + x = -(y - x) by abel, chi_neg hp, or_self]
  refine ⟨fun h => h.2, fun h => ⟨fun hxy => ?_, h⟩⟩
  subst hxy
  simp at h

/-! ## The character sums -/

/-- `χ(t)²` is `1` off `0`. -/
lemma chi_sq (t : ZMod p) : quadraticChar (ZMod p) t ^ 2 = if t = 0 then 0 else 1 := by
  split_ifs with h
  · simp [h]
  · exact quadraticChar_sq_one h

/-- `Σ_y χ(y − x) = 0`. -/
lemma sum_chi_sub (hp : p % 4 = 1) (x : ZMod p) : ∑ y, quadraticChar (ZMod p) (y - x) = 0 := by
  rw [Fintype.sum_equiv (Equiv.subRight x) (fun y => quadraticChar (ZMod p) (y - x))
    (fun t => quadraticChar (ZMod p) t) (fun _ => rfl)]
  exact quadraticChar_sum_zero (ringChar_ne_two hp)

/-- `Σ_x χ(y − x) = 0`. -/
lemma sum_chi_sub' (hp : p % 4 = 1) (y : ZMod p) : ∑ x, quadraticChar (ZMod p) (y - x) = 0 := by
  rw [Fintype.sum_equiv (Equiv.subLeft y) (fun x => quadraticChar (ZMod p) (y - x))
    (fun t => quadraticChar (ZMod p) t) (fun _ => rfl)]
  exact quadraticChar_sum_zero (ringChar_ne_two hp)

/-- **The autocorrelation of `χ`**: `Σ_t χ(t)χ(c − t)` is `p − 1` at `c = 0` and `−1` off it. Off `0` it is the
Jacobi sum `J(χ, χ) = −χ(−1)` (Mathlib's `jacobiSum_nontrivial_inv`). -/
theorem chi_corr (hp : p % 4 = 1) (c : ZMod p) :
    ∑ t, quadraticChar (ZMod p) t * quadraticChar (ZMod p) (c - t) = if c = 0 then (p : ℤ) - 1 else -1 := by
  split_ifs with hc
  · subst hc
    simp_rw [zero_sub, chi_neg hp, ← pow_two, chi_sq]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
      Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
  · have hJ := jacobiSum_nontrivial_inv (quadraticChar_ne_one (ringChar_ne_two hp))
    rw [(quadraticChar_isQuadratic (ZMod p)).inv, chi_neg_one hp, jacobiSum] at hJ
    rw [← hJ]
    refine (Fintype.sum_bijective (c * ·) (mulLeft_bijective₀ c hc) _ _ fun s => ?_).symm
    have h2 := quadraticChar_sq_one hc
    rw [show c - c * s = c * (1 - s) by ring, map_mul, map_mul]
    linear_combination (-(quadraticChar (ZMod p) s * quadraticChar (ZMod p) (1 - s))) * h2

/-! ## The Jacobsthal matrix -/

variable (p) in
/-- **The Jacobsthal matrix** `Q_{xy} = χ(y − x)`, of Paley's construction of Hadamard matrices (1933). -/
def jacobsthal : Matrix (ZMod p) (ZMod p) ℂ := Matrix.of fun x y => (quadraticChar (ZMod p) (y - x) : ℂ)

variable (p) in
/-- **The all-ones matrix** `J`. -/
def ones : Matrix (ZMod p) (ZMod p) ℂ := Matrix.of fun _ _ => 1

/-- **`2A = J − I + Q`**: the Paley graph's adjacency matrix in terms of the Jacobsthal matrix. -/
theorem two_smul_adjMatrix (hp : p % 4 = 1) :
    (2 : ℂ) • (paley p).adjMatrix ℂ = ones p - 1 + jacobsthal p := by
  ext x y
  simp only [Matrix.smul_apply, SimpleGraph.adjMatrix_apply, Matrix.add_apply, Matrix.sub_apply, ones,
    jacobsthal, Matrix.of_apply, Matrix.one_apply, paley_adj hp, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
    rcases quadraticChar_dichotomy hne with h | h <;> norm_num [h, hxy]

/-- **`Q² = pI − J`**, from the autocorrelation of `χ` (`chi_corr`). -/
theorem jacobsthal_mul_self (hp : p % 4 = 1) : jacobsthal p * jacobsthal p = (p : ℂ) • 1 - ones p := by
  ext x z
  rw [Matrix.mul_apply]
  simp only [jacobsthal, ones, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  have h : ∑ t, (quadraticChar (ZMod p) t : ℂ) * quadraticChar (ZMod p) (z - x - t) =
      ((if z - x = 0 then (p : ℤ) - 1 else -1 : ℤ) : ℂ) := by
    rw [← chi_corr hp (z - x)]; push_cast; rfl
  rw [Fintype.sum_equiv (Equiv.subRight x)
    (fun y => (quadraticChar (ZMod p) (y - x) : ℂ) * quadraticChar (ZMod p) (z - y))
    (fun t => (quadraticChar (ZMod p) t : ℂ) * quadraticChar (ZMod p) (z - x - t))
    (fun y => by simp [sub_sub_sub_cancel_right]), h]
  by_cases hxz : x = z
  · subst hxz; simp
  · have : z - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxz)
    simp [hxz, this]

/-- **`Q` is Hermitian**: `χ` is real and even. -/
theorem jacobsthal_isHermitian (hp : p % 4 = 1) : (jacobsthal p).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, jacobsthal, Matrix.of_apply, star_intCast]
  rw [← neg_sub y x, chi_neg hp]

/-- `J v` is the constant `Σ v`. -/
lemma ones_mulVec (v : ZMod p → ℂ) : ones p *ᵥ v = fun _ => ∑ y, v y := by
  ext x; simp [ones, Matrix.mulVec, dotProduct]

/-- **`2Av = Σv − v + Qv`.** -/
theorem two_smul_adjMatrix_mulVec (hp : p % 4 = 1) (v : ZMod p → ℂ) :
    (2 : ℂ) • ((paley p).adjMatrix ℂ *ᵥ v) = (fun _ => ∑ y, v y) - v + jacobsthal p *ᵥ v := by
  rw [← Matrix.smul_mulVec, two_smul_adjMatrix hp, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    ones_mulVec]

/-- **`Q²v = pv − Σv`.** -/
theorem jacobsthal_mulVec_mulVec (hp : p % 4 = 1) (v : ZMod p → ℂ) :
    jacobsthal p *ᵥ (jacobsthal p *ᵥ v) = (p : ℂ) • v - fun _ => ∑ y, v y := by
  rw [Matrix.mulVec_mulVec, jacobsthal_mul_self hp, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ones_mulVec]

/-- **The row sums of `Q` vanish**: `Q1 = 0`. -/
lemma jacobsthal_mulVec_const (hp : p % 4 = 1) (c : ℂ) : jacobsthal p *ᵥ (fun _ => c) = 0 := by
  ext x
  simp only [jacobsthal, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, ← Finset.sum_mul]
  rw [← Int.cast_sum, sum_chi_sub hp, Int.cast_zero, zero_mul]

/-- **The column sums of `Q` vanish**: `Σ_x (Qv)(x) = 0`. -/
lemma sum_jacobsthal_mulVec (hp : p % 4 = 1) (v : ZMod p → ℂ) : ∑ x, (jacobsthal p *ᵥ v) x = 0 := by
  simp only [jacobsthal, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [← Finset.sum_mul, ← Int.cast_sum, sum_chi_sub' hp, Int.cast_zero, zero_mul]

/-! ## The characters are eigenvectors; the Gauss sum -/

variable (p) in
/-- **The quadratic character** `χ` of `ZMod p`, with values in `ℂ`. -/
def chiC : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

/-- `χ(t)`, cast from `ℤ` to `ℂ`. -/
lemma chiC_apply (t : ZMod p) : chiC p t = (quadraticChar (ZMod p) t : ℂ) := rfl

/-- `χ` is quadratic. -/
lemma chiC_isQuadratic : (chiC p).IsQuadratic := (quadraticChar_isQuadratic _).comp _

variable (p) in
/-- **The quadratic Gauss sum** `g = Σ_t χ(t)e(t/p)`, with Mathlib's `gaussSum` and `ZMod.stdAddChar`. -/
def gauss : ℂ := gaussSum (chiC p) ZMod.stdAddChar

/-- `χ` is not the trivial character. -/
lemma chiC_ne_one (hp : p % 4 = 1) : chiC p ≠ 1 := by
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' (ringChar_ne_two hp)
  intro h
  have := congrArg (fun χ : MulChar (ZMod p) ℂ => χ a) h
  simp only [chiC_apply, ha, MulChar.one_apply_coe] at this
  norm_num at this

/-- **`g² = p`** (Mathlib's `gaussSum_sq`, with `χ(−1) = 1`). -/
theorem gauss_sq (hp : p % 4 = 1) : gauss p ^ 2 = p := by
  have h := gaussSum_sq (χ := chiC p) (chiC_ne_one hp) chiC_isQuadratic (ZMod.isPrimitive_stdAddChar p)
  rw [chiC_apply, chi_neg_one hp, ZMod.card, Int.cast_one, one_mul] at h
  exact h

/-- **`g` is real**: `ḡ = g`, since `χ` is real and even. -/
theorem conj_gauss (hp : p % 4 = 1) : conj (gauss p) = gauss p := by
  have h1 := star_gaussSum_eq (chiC p) ZMod.stdAddChar
  have h2 := mul_gaussSum_inv_eq_gaussSum (chiC p) ZMod.stdAddChar
  rw [chiC_isQuadratic.inv] at h1
  rw [chiC_apply, chi_neg_one hp, Int.cast_one, one_mul] at h2
  exact h1.trans h2

/-- **`g = ±√p`**: `g` is real and `g² = p`. (Gauss's sign theorem, `g = +√p`, is not needed.) -/
theorem gauss_eq_sqrt (hp : p % 4 = 1) : gauss p = √p ∨ gauss p = -√p := by
  have hre : ((gauss p).re : ℂ) = gauss p := Complex.conj_eq_iff_re.1 (conj_gauss hp)
  have hsq := gauss_sq hp
  rw [← hre] at hsq ⊢
  have h : (gauss p).re ^ 2 = √(p : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]; exact_mod_cast hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h' | h'
  · left; rw [h']
  · right; rw [h']; push_cast; rfl

/-- `Σ_t χ(t)e(at/p) = χ(a)g`, for every `a` (Mathlib's `gaussSum_mulShift` off `0`). -/
lemma sum_chi_mul_char (hp : p % 4 = 1) (a : ZMod p) :
    ∑ t, chiC p t * ZMod.stdAddChar (a * t) = chiC p a * gauss p := by
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, MulChar.map_zero]
    exact MulChar.sum_eq_zero_of_ne_one (chiC_ne_one hp)
  · have h := gaussSum_mulShift (chiC p) ZMod.stdAddChar (Units.mk0 a ha)
    have h2 : chiC p a ^ 2 = 1 := by
      rw [chiC_apply]; exact_mod_cast quadraticChar_sq_one ha
    simp only [Units.val_mk0, gaussSum, AddChar.mulShift_apply] at h
    rw [gauss, gaussSum, ← h]
    linear_combination (-(∑ t, chiC p t * ZMod.stdAddChar (a * t))) * h2

/-- `Σ_x e(ax/p)` is `p` at `a = 0` and `0` off it. -/
lemma sum_char (a : ZMod p) : ∑ x, ZMod.stdAddChar (a * x) = if a = 0 then (p : ℂ) else 0 := by
  have := AddChar.sum_mulShift (ψ := ZMod.stdAddChar) a (ZMod.isPrimitive_stdAddChar p)
  simp only [mul_comm _ a, ZMod.card] at this
  rw [this]; split_ifs <;> simp

/-- **The Jacobsthal matrix on a character**: `Qψ_a = χ(a)g·ψ_a`. -/
theorem jacobsthal_mulVec_char (hp : p % 4 = 1) (a : ZMod p) :
    jacobsthal p *ᵥ (fun x => ZMod.stdAddChar (a * x)) =
      (chiC p a * gauss p) • fun x => ZMod.stdAddChar (a * x) := by
  ext x
  simp only [jacobsthal, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_equiv (Equiv.subRight x)
    (fun y => (quadraticChar (ZMod p) (y - x) : ℂ) * ZMod.stdAddChar (a * y))
    (fun t => ZMod.stdAddChar (a * x) * (chiC p t * ZMod.stdAddChar (a * t)))
    (fun y => by
      simp only [Equiv.subRight_apply, chiC_apply]
      rw [mul_left_comm, ← AddChar.map_add_eq_mul]
      ring_nf),
    ← Finset.mul_sum, sum_chi_mul_char hp]
  ring

variable (p) in
/-- **The eigenvalue at the frequency `a`**: the degree `(p − 1)/2` at `a = 0`, and `(−1 + χ(a)g)/2` off it. -/
def eig (a : ZMod p) : ℂ := if a = 0 then ((p : ℂ) - 1) / 2 else (-1 + chiC p a * gauss p) / 2

/-- `λ_0 = (p − 1)/2`, the degree. -/
lemma eig_zero : eig p 0 = ((p : ℂ) - 1) / 2 := by simp [eig]

/-- `λ_a = (−1 + χ(a)g)/2` off `0`. -/
lemma eig_of_ne {a : ZMod p} (ha : a ≠ 0) : eig p a = (-1 + chiC p a * gauss p) / 2 := by simp [eig, ha]

/-- **The characters are eigenvectors of the adjacency matrix**: `Aψ_a = λ_a ψ_a`, `ψ_a(x) = e(ax/p)`. -/
theorem adjMatrix_mulVec_char (hp : p % 4 = 1) (a : ZMod p) :
    (paley p).adjMatrix ℂ *ᵥ (fun x => ZMod.stdAddChar (a * x)) =
      eig p a • fun x => ZMod.stdAddChar (a * x) := by
  apply smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)
  simp only
  rw [two_smul_adjMatrix_mulVec hp, jacobsthal_mulVec_char hp, sum_char]
  ext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eig]
  split_ifs with ha
  · subst ha; simp [chiC_apply]; ring
  · ring

/-! ## Regularity and the Laplacian -/

/-- **The Paley graph is `(p − 1)/2`-regular**: `2A1 = (p − 1)1` (`two_smul_adjMatrix_mulVec`, `Q1 = 0`). -/
theorem isRegular (hp : p % 4 = 1) : (paley p).IsRegularOfDegree ((p - 1) / 2) := by
  intro x
  have h := congrFun (two_smul_adjMatrix_mulVec hp (fun _ => (1 : ℂ))) x
  have h1 : ((paley p).adjMatrix ℂ *ᵥ (fun _ => (1 : ℂ))) x = (paley p).degree x := by
    simp
  rw [jacobsthal_mulVec_const hp] at h
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, h1, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, add_zero] at h
  have h2 : ((2 * (paley p).degree x + 1 : ℕ) : ℂ) = (p : ℂ) := by push_cast; linear_combination h
  have h3 := Nat.cast_injective h2
  omega

omit [Fact p.Prime] in
/-- `((p − 1)/2 : ℕ) = (p − 1)/2` in `ℂ`. -/
lemma cast_half (hp : p % 4 = 1) : (((p - 1) / 2 : ℕ) : ℂ) = ((p : ℂ) - 1) / 2 := by
  have h : 2 * ((p - 1) / 2) + 1 = p := by omega
  have := congrArg (Nat.cast : ℕ → ℂ) h
  push_cast at this
  linear_combination this / 2

/-! ## The operators on `ℓ²(ZMod p)` -/

variable (p) in
/-- **The adjacency operator** on `ℓ²(ZMod p)`: `(Af)(x) = Σ_{y ~ x} f(y)` (`adj_apply`), the operator of Mathlib's
`SimpleGraph.adjMatrix`. -/
def adj : EuclideanSpace ℂ (ZMod p) →ₗ[ℂ] EuclideanSpace ℂ (ZMod p) := toEuclideanLin ((paley p).adjMatrix ℂ)

/-- **The adjacency operator, pointwise**: `(Af)(x) = Σ_{y ~ x} f(y)`. -/
theorem adj_apply (f : EuclideanSpace ℂ (ZMod p)) (x : ZMod p) :
    adj p f x = ∑ y ∈ (paley p).neighborFinset x, f y :=
  SimpleGraph.adjMatrix_mulVec_apply _ _ _

variable (p) in
/-- **The Laplacian** `L = D − A` on `ℓ²(ZMod p)`, the operator of Mathlib's `SimpleGraph.lapMatrix`. -/
def lap : EuclideanSpace ℂ (ZMod p) →ₗ[ℂ] EuclideanSpace ℂ (ZMod p) := toEuclideanLin ((paley p).lapMatrix ℂ)

variable (p) in
/-- **The Jacobsthal operator** `(Qf)(x) = Σ_y χ(y − x)f(y)` on `ℓ²(ZMod p)`. -/
def jac : EuclideanSpace ℂ (ZMod p) →ₗ[ℂ] EuclideanSpace ℂ (ZMod p) := toEuclideanLin (jacobsthal p)

variable (p) in
/-- **The character** `ψ_a(x) = e(ax/p)`, as a vector of `ℓ²(ZMod p)`. -/
def charVec (a : ZMod p) : EuclideanSpace ℂ (ZMod p) := toLp 2 fun x => ZMod.stdAddChar (a * x)

/-- **The characters are eigenvectors of `A`**: `Aψ_a = λ_a ψ_a`, with `λ_0 = (p − 1)/2` and
`λ_a = (−1 + χ(a)g)/2` off `0` (`eig`). -/
theorem adj_charVec (hp : p % 4 = 1) (a : ZMod p) : adj p (charVec p a) = eig p a • charVec p a := by
  ext x
  have := congrFun (adjMatrix_mulVec_char hp a) x
  simpa [adj, charVec] using this

/-- **`L = (p − 1)/2 − A`**: the graph is `(p − 1)/2`-regular. -/
theorem lap_eq (hp : p % 4 = 1) (f : EuclideanSpace ℂ (ZMod p)) :
    lap p f = (((p : ℂ) - 1) / 2) • f - adj p f := by
  ext x
  simp [lap, adj, SimpleGraph.lapMatrix_mulVec_apply, SimpleGraph.adjMatrix_mulVec_apply,
    (isRegular hp).degree_eq, cast_half hp]

/-- **`L` kills the constants.** -/
theorem lap_const (c : ℂ) : lap p (toLp 2 fun _ => c) = 0 := by
  have h : (fun _ : ZMod p => c) = c • (1 : ZMod p → ℂ) := by ext; simp
  ext x
  simp [lap, h, SimpleGraph.lapMatrix_mulVec_one_eq_zero]

/-- **`2Af = Qf − f` on mean-zero `f`.** -/
theorem two_smul_adj (hp : p % 4 = 1) {f : EuclideanSpace ℂ (ZMod p)} (hf : ∑ x, f x = 0) :
    (2 : ℂ) • adj p f = jac p f - f := by
  ext x
  have := congrFun (two_smul_adjMatrix_mulVec hp f.ofLp) x
  simp only [hf, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, zero_sub] at this
  change 2 * ((paley p).adjMatrix ℂ *ᵥ f.ofLp) x = (jacobsthal p *ᵥ f.ofLp) x - f.ofLp x
  rw [this]; ring

/-- **`Q²f = pf` on mean-zero `f`.** -/
theorem jac_jac (hp : p % 4 = 1) {f : EuclideanSpace ℂ (ZMod p)} (hf : ∑ x, f x = 0) :
    jac p (jac p f) = (p : ℂ) • f := by
  ext x
  have := congrFun (jacobsthal_mulVec_mulVec hp f.ofLp) x
  simp only [hf, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sub_zero] at this
  simpa [jac] using this

/-- **`Q` is self-adjoint.** -/
theorem jac_isSymmetric (hp : p % 4 = 1) : (jac p).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.2 (jacobsthal_isHermitian hp)

/-- **`‖Qf‖ = √p‖f‖` on mean-zero `f`**: `‖Qf‖² = ⟨Q²f, f⟩ = p‖f‖²`, the operator form of `|g| = √p` (`Q` has the
eigenvalues `χ(a)g`). -/
theorem norm_jac (hp : p % 4 = 1) {f : EuclideanSpace ℂ (ZMod p)} (hf : ∑ x, f x = 0) :
    ‖jac p f‖ = √p * ‖f‖ := by
  have h : ‖jac p f‖ ^ 2 = p * ‖f‖ ^ 2 := by
    have e1 := jac_isSymmetric hp (jac p f) f
    rw [jac_jac hp hf, inner_smul_left] at e1
    rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ _ _ _ _ f, ← e1]
    simp
  rw [← Real.sqrt_sq (norm_nonneg (jac p f)), h, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

/-! ## The spectral gap -/

/-- `re⟨f, f⟩ = ‖f‖²`. -/
lemma re_inner_self (f : EuclideanSpace ℂ (ZMod p)) : (⟪f, f⟫_ℂ).re = ‖f‖ ^ 2 := by
  simpa using inner_self_eq_norm_sq (𝕜 := ℂ) f

/-- **The spectral gap, upper side**: `re⟨Af, f⟩ ≤ ((√p − 1)/2)‖f‖²` for every mean-zero `f`. -/
theorem re_inner_adj_le (hp : p % 4 = 1) {f : EuclideanSpace ℂ (ZMod p)} (hf : ∑ x, f x = 0) :
    (⟪adj p f, f⟫_ℂ).re ≤ (√p - 1) / 2 * ‖f‖ ^ 2 := by
  have h := congrArg (fun v : EuclideanSpace ℂ (ZMod p) => (⟪v, f⟫_ℂ).re) (two_smul_adj hp hf)
  simp only [inner_smul_left, inner_sub_left, Complex.sub_re, re_inner_self] at h
  have hcs := re_inner_le_norm (𝕜 := ℂ) (jac p f) f
  rw [norm_jac hp hf] at hcs
  simp only [RCLike.re_to_complex] at hcs
  norm_num at h
  nlinarith

/-- **The spectral gap, lower side**: `−((√p + 1)/2)‖f‖² ≤ re⟨Af, f⟩` for every mean-zero `f`. -/
theorem neg_le_re_inner_adj (hp : p % 4 = 1) {f : EuclideanSpace ℂ (ZMod p)} (hf : ∑ x, f x = 0) :
    -((√p + 1) / 2 * ‖f‖ ^ 2) ≤ (⟪adj p f, f⟫_ℂ).re := by
  have h := congrArg (fun v : EuclideanSpace ℂ (ZMod p) => (⟪v, f⟫_ℂ).re) (two_smul_adj hp hf)
  simp only [inner_smul_left, inner_sub_left, Complex.sub_re, re_inner_self] at h
  have hcs := re_inner_le_norm (𝕜 := ℂ) (-jac p f) f
  rw [norm_neg, norm_jac hp hf, inner_neg_left] at hcs
  simp only [RCLike.re_to_complex, Complex.neg_re] at hcs
  norm_num at h
  nlinarith

/-- **The norm bound**: `‖Af‖ ≤ ((√p + 1)/2)‖f‖` for every mean-zero `f`. -/
theorem norm_adj_le (hp : p % 4 = 1) {f : EuclideanSpace ℂ (ZMod p)} (hf : ∑ x, f x = 0) :
    ‖adj p f‖ ≤ (√p + 1) / 2 * ‖f‖ := by
  have h : 2 * ‖adj p f‖ = ‖jac p f - f‖ := by
    rw [← two_smul_adj hp hf, norm_smul]; norm_num
  have := norm_sub_le (jac p f) f
  rw [norm_jac hp hf] at this
  linarith

/-- **The mass gap `Δ = (p − √p)/2` is positive.** -/
theorem gap_pos : 0 < ((p : ℝ) - √p) / 2 := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h2 : √(p : ℝ) < p := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  linarith

/-- **The mass gap**: `re⟨Lf, f⟩ ≥ ((p − √p)/2)‖f‖²` for every mean-zero `f`, with `L = (p − 1)/2 − A` the
Laplacian. -/
theorem re_inner_lap_ge (hp : p % 4 = 1) {f : EuclideanSpace ℂ (ZMod p)} (hf : ∑ x, f x = 0) :
    ((p : ℝ) - √p) / 2 * ‖f‖ ^ 2 ≤ (⟪lap p f, f⟫_ℂ).re := by
  have h := re_inner_adj_le hp hf
  rw [lap_eq hp, inner_sub_left, inner_smul_left]
  have e : (starRingEnd ℂ) (((p : ℂ) - 1) / 2) = (((p : ℝ) - 1) / 2 : ℝ) := by
    rw [map_div₀, map_sub, map_natCast, map_one, map_ofNat]; push_cast; rfl
  rw [Complex.sub_re, e, Complex.re_ofReal_mul, re_inner_self]
  nlinarith

/-- **The kernel of `L` is the constants**: from the mass gap, `Lf = 0` forces `f − mean(f) = 0`. -/
theorem lap_eq_zero_iff (hp : p % 4 = 1) (f : EuclideanSpace ℂ (ZMod p)) :
    lap p f = 0 ↔ ∃ c : ℂ, ∀ x, f x = c := by
  constructor
  · intro h
    set c : ℂ := (∑ x, f x) / p with hc
    set g : EuclideanSpace ℂ (ZMod p) := f - toLp 2 (fun _ => c) with hg
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hgs : ∑ x, g x = 0 := by
      simp only [hg, WithLp.ofLp_sub, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, hc]
      field_simp
      ring
    have hLg : lap p g = 0 := by rw [hg, map_sub, h, lap_const, sub_zero]
    have h1 := re_inner_lap_ge hp hgs
    rw [hLg, inner_zero_left, Complex.zero_re] at h1
    have h2 := gap_pos (p := p)
    have h3 : ‖g‖ ^ 2 ≤ 0 := by
      by_contra hcon
      push Not at hcon
      linarith [mul_pos h2 hcon]
    have h4 : ‖g‖ = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).1 (le_antisymm h3 (sq_nonneg _))
    refine ⟨c, fun x => ?_⟩
    have := congrArg (fun v : EuclideanSpace ℂ (ZMod p) => v x) (norm_eq_zero.1 h4)
    simpa [hg, sub_eq_zero] using this
  · rintro ⟨c, hc⟩
    have : f = toLp 2 (fun _ => c) := by ext x; simp [hc]
    rw [this, lap_const]

/-- **The Paley graph is connected**, from the mass gap: the indicator of a connected component lies in the
kernel of `L`, so it is constant. -/
theorem connected (hp : p % 4 = 1) : (paley p).Connected := by
  classical
  rw [SimpleGraph.connected_iff]
  refine ⟨fun i j => ?_, inferInstance⟩
  set f : EuclideanSpace ℂ (ZMod p) := toLp 2 fun y => if (paley p).Reachable i y then 1 else 0 with hf
  have hL : lap p f = 0 := by
    ext x
    change ((paley p).lapMatrix ℂ *ᵥ f.ofLp) x = 0
    rw [SimpleGraph.lapMatrix_mulVec_apply']
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [SimpleGraph.mem_neighborFinset] at hu
    have : (paley p).Reachable i x ↔ (paley p).Reachable i u :=
      ⟨fun h => h.trans hu.reachable, fun h => h.trans hu.symm.reachable⟩
    simp [hf, this]
  obtain ⟨c, hc⟩ := (lap_eq_zero_iff hp f).1 hL
  have hi := hc i
  have hj := hc j
  simp only [hf, SimpleGraph.Reachable.refl, ↓reduceIte] at hi
  by_contra hr
  simp only [hf, hr, ↓reduceIte] at hj
  rw [← hi] at hj
  exact one_ne_zero hj.symm

/-! ## The spectrum -/

/-- `ψ_a ≠ 0`: `ψ_a(0) = 1`. -/
lemma char_ne_zero (a : ZMod p) : (fun x => ZMod.stdAddChar (a * x)) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp at this

/-- `g ≠ 0`, `g ≠ p` and `g ≠ −p`: `g² = p`, and `p² ≠ p`. -/
lemma gauss_ne (hp : p % 4 = 1) : gauss p ≠ 0 ∧ gauss p ≠ p ∧ gauss p ≠ -p := by
  have h := gauss_sq hp
  have hp1 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp2 : (p : ℂ) ≠ 1 := by exact_mod_cast (Fact.out : p.Prime).ne_one
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩ <;> rw [h0] at h
  · simp at h; exact hp1 h.symm
  · exact hp2 (mul_left_cancel₀ hp1 (by linear_combination h))
  · exact hp2 (mul_left_cancel₀ hp1 (by linear_combination h))

/-- **The eigenvalues off `0` are `(−1 ± √p)/2`.** -/
theorem eig_of_ne_zero (hp : p % 4 = 1) {a : ZMod p} (ha : a ≠ 0) :
    eig p a = (-1 + √p) / 2 ∨ eig p a = (-1 - √p) / 2 := by
  rw [eig_of_ne ha, chiC_apply]
  rcases quadraticChar_dichotomy ha with h | h <;> rcases gauss_eq_sqrt hp with hg | hg
  · left; rw [h, hg]; push_cast; ring
  · right; rw [h, hg]; push_cast; ring
  · right; rw [h, hg]; push_cast; ring
  · left; rw [h, hg]; push_cast; ring

/-- `λ_a = (−1 + g)/2` exactly at the nonzero squares. -/
theorem eig_eq_plus_iff (hp : p % 4 = 1) (a : ZMod p) : eig p a = (-1 + gauss p) / 2 ↔ a ∈ squares p := by
  obtain ⟨h0, hpp, -⟩ := gauss_ne hp
  change _ ↔ quadraticChar (ZMod p) a = 1
  by_cases ha : a = 0
  · subst ha
    simp only [eig_zero, MulChar.map_zero, zero_ne_one, iff_false]
    intro h; exact hpp (by linear_combination -h * 2)
  · rw [eig_of_ne ha, chiC_apply]
    constructor
    · intro h
      have : ((quadraticChar (ZMod p) a : ℂ) - 1) * gauss p = 0 := by linear_combination h * 2
      rcases mul_eq_zero.1 this with h1 | h1
      · exact_mod_cast sub_eq_zero.1 h1
      · exact absurd h1 h0
    · intro h; rw [h]; simp

/-- `λ_a = (−1 − g)/2` exactly at the nonsquares. -/
theorem eig_eq_minus_iff (hp : p % 4 = 1) (a : ZMod p) :
    eig p a = (-1 - gauss p) / 2 ↔ a ≠ 0 ∧ a ∉ squares p := by
  obtain ⟨h0, -, hpm⟩ := gauss_ne hp
  change _ ↔ a ≠ 0 ∧ ¬quadraticChar (ZMod p) a = 1
  by_cases ha : a = 0
  · subst ha
    simp only [eig_zero, ne_eq, not_true_eq_false, false_and, iff_false]
    intro h; exact hpm (by linear_combination 2 * h)
  · rw [eig_of_ne ha, chiC_apply, ← quadraticChar_eq_neg_one_iff_not_one ha]
    simp only [ne_eq, ha, not_false_eq_true, true_and]
    constructor
    · intro h
      have : ((quadraticChar (ZMod p) a : ℂ) + 1) * gauss p = 0 := by linear_combination h * 2
      rcases mul_eq_zero.1 this with h1 | h1
      · exact_mod_cast eq_neg_of_add_eq_zero_left h1
      · exact absurd h1 h0
    · intro h; rw [h]; simp; ring

/-- **There are `(p − 1)/2` nonzero squares**: the degree of `0`. -/
theorem card_squares (hp : p % 4 = 1) : (univ.filter (· ∈ squares p)).card = (p - 1) / 2 := by
  rw [← (isRegular hp).degree_eq 0, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, paley_adj hp, sub_zero]
  rfl

/-- **There are `(p − 1)/2` nonsquares.** -/
theorem card_nonsquares (hp : p % 4 = 1) : (univ.filter (fun a => a ≠ 0 ∧ a ∉ squares p)).card = (p - 1) / 2 := by
  have h := Finset.card_filter_add_card_filter_not (s := univ.erase (0 : ZMod p)) (· ∈ squares p)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at h
  have e1 : (univ.erase (0 : ZMod p)).filter (· ∈ squares p) = univ.filter (· ∈ squares p) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun h => h.2, fun h => ⟨(mem_squares.1 h).1, h⟩⟩
  have e2 : (univ.erase (0 : ZMod p)).filter (fun a => a ∉ squares p) =
      univ.filter (fun a => a ≠ 0 ∧ a ∉ squares p) := by
    ext a; simp
  rw [e1, e2, card_squares hp] at h
  omega

/-- **Each nontrivial eigenvalue has multiplicity `(p − 1)/2`**: `λ_a = (−1 + √p)/2` at `(p − 1)/2` frequencies
`a`, and `λ_a = (−1 − √p)/2` at the other `(p − 1)/2` nonzero ones. -/
theorem card_eig (hp : p % 4 = 1) :
    (univ.filter fun a => eig p a = (-1 + √p) / 2).card = (p - 1) / 2 ∧
      (univ.filter fun a => eig p a = (-1 - √p) / 2).card = (p - 1) / 2 := by
  have hplus : (univ.filter fun a => eig p a = (-1 + gauss p) / 2).card = (p - 1) / 2 := by
    rw [← card_squares hp]; congr 1; ext a; simp [eig_eq_plus_iff hp]
  have hminus : (univ.filter fun a => eig p a = (-1 - gauss p) / 2).card = (p - 1) / 2 := by
    rw [← card_nonsquares hp]; congr 1; ext a; simp only [Finset.mem_filter, eig_eq_minus_iff hp]
  rcases gauss_eq_sqrt hp with hg | hg
  · rw [hg] at hplus hminus; exact ⟨hplus, hminus⟩
  · rw [hg, sub_neg_eq_add] at hminus; rw [hg, ← sub_eq_add_neg] at hplus; exact ⟨hminus, hplus⟩

/-- **The characters are orthogonal**: `⟨ψ_a, ψ_b⟩ = p` if `a = b` and `0` otherwise, so the `p` eigenvectors
`ψ_a` are an orthogonal basis of `ℓ²(ZMod p)`. -/
theorem inner_charVec (a b : ZMod p) : ⟪charVec p a, charVec p b⟫_ℂ = if a = b then (p : ℂ) else 0 := by
  rw [PiLp.inner_apply]
  have e : ∀ x : ZMod p, ⟪(charVec p a) x, (charVec p b) x⟫_ℂ = ZMod.stdAddChar ((b - a) * x) := by
    intro x
    simp only [charVec, RCLike.inner_apply, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1; ring
  simp_rw [e, sum_char, sub_eq_zero, eq_comm]

/-- `μ ∈ spectrum ℂ M` if and only if `Mv = μv` for some `v ≠ 0`. -/
lemma mem_spectrum_iff {M : Matrix (ZMod p) (ZMod p) ℂ} {μ : ℂ} :
    μ ∈ spectrum ℂ M ↔ ∃ v : ZMod p → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, by simpa using hv.apply_eq_smul⟩
  · rintro ⟨v, hv, h⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_genEigenspace_one.2 (by simpa using h), hv⟩

/-- A nonzero square and a nonsquare. -/
lemma exists_chi (hp : p % 4 = 1) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ a : ZMod p, a ≠ 0 ∧ quadraticChar (ZMod p) a = s := by
  rcases hs with rfl | rfl
  · exact ⟨1, one_ne_zero, map_one _⟩
  · obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (ringChar_ne_two hp)
    exact ⟨a, fun h => by simp [h] at ha, ha⟩

/-- **The spectrum of the Paley graph**: the eigenvalues of Mathlib's `adjMatrix` are exactly the degree
`(p − 1)/2` and `(−1 ± √p)/2`. Every eigenvector `v` has `2μ·Σv = (p − 1)·Σv` (the column sums of `Q` vanish), so
either `μ = (p − 1)/2` or `Σv = 0`, and then `Qv = (2μ + 1)v` and `Q²v = pv` give `(2μ + 1)² = p`. -/
theorem spectrum_adjMatrix (hp : p % 4 = 1) :
    spectrum ℂ ((paley p).adjMatrix ℂ) =
      {((p : ℂ) - 1) / 2, (-1 + ((√p : ℝ) : ℂ)) / 2, (-1 - ((√p : ℝ) : ℂ)) / 2} := by
  ext μ
  rw [mem_spectrum_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    have h2 := two_smul_adjMatrix_mulVec hp v
    rw [h, smul_smul] at h2
    have hsum := congrArg (fun w : ZMod p → ℂ => ∑ x, w x) h2
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      sum_jacobsthal_mulVec hp, add_zero] at hsum
    by_cases hS : ∑ x, v x = 0
    · have hQ : jacobsthal p *ᵥ v = (2 * μ + 1) • v := by
        ext x
        have := congrFun h2 x
        simp only [hS, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, zero_sub] at this ⊢
        linear_combination -this
      have hQQ := jacobsthal_mulVec_mulVec hp v
      rw [hQ, Matrix.mulVec_smul, hQ, smul_smul, hS] at hQQ
      obtain ⟨x, hx⟩ : ∃ x, v x ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hv (funext hc)
      have hx2 := congrFun hQQ x
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sub_zero] at hx2
      have hsq : (2 * μ + 1) ^ 2 = (√p : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
        exact mul_right_cancel₀ hx (by linear_combination hx2)
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h' | h'
      · right; left; linear_combination h' / 2
      · right; right; linear_combination h' / 2
    · left
      exact mul_right_cancel₀ hS (by linear_combination hsum / 2)
  · have key : ∀ s : ℤ, (s = 1 ∨ s = -1) →
        ∃ v : ZMod p → ℂ, v ≠ 0 ∧ (paley p).adjMatrix ℂ *ᵥ v = ((-1 + s * gauss p) / 2) • v := by
      intro s hs
      obtain ⟨a, ha, has⟩ := exists_chi hp s hs
      refine ⟨_, char_ne_zero a, ?_⟩
      rw [adjMatrix_mulVec_char hp, eig_of_ne ha, chiC_apply, has]
    rintro (rfl | rfl | rfl)
    · exact ⟨_, char_ne_zero 0, by rw [adjMatrix_mulVec_char hp, eig_zero]⟩
    · rcases gauss_eq_sqrt hp with hg | hg
      · simpa [hg] using key 1 (Or.inl rfl)
      · simpa [hg] using key (-1) (Or.inr rfl)
    · rcases gauss_eq_sqrt hp with hg | hg
      · simpa [hg, ← sub_eq_add_neg] using key (-1) (Or.inr rfl)
      · simpa [hg, ← sub_eq_add_neg] using key 1 (Or.inl rfl)

end PaleyGap
