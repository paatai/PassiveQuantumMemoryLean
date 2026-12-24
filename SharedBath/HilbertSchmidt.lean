import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order

/-!
# The Hilbert–Schmidt norm

The Hilbert–Schmidt norm `hs A = (∑ |A i j|²)^{1/2} = (Tr AᴴA)^{1/2}` of a complex matrix, as a
plain real-valued function. No norm instance is declared, since matrices already carry the operator
norm in this project. We record the triangle inequality, the Cauchy–Schwarz inequality for the
trace, the bound `hs (C * A) ≤ ‖C‖ * hs A`, invariance under isometries, and the square root of a
positive semidefinite matrix.
-/

noncomputable section

namespace SharedBath.HilbertSchmidt

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

variable {l m n : Type} [Fintype l] [Fintype m] [Fintype n]

/-- The entries of a matrix, as a vector in the Euclidean space `ℂ^(m × n)`. -/
def vec (A : Matrix m n ℂ) : EuclideanSpace ℂ (m × n) := WithLp.toLp 2 fun p => A p.1 p.2

/-- The Hilbert–Schmidt norm `(∑ |A i j|²)^{1/2}`. -/
def hs (A : Matrix m n ℂ) : ℝ := ‖vec A‖

lemma hs_nonneg (A : Matrix m n ℂ) : 0 ≤ hs A := norm_nonneg _

lemma hs_sq (A : Matrix m n ℂ) : hs A ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [hs, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

lemma hs_zero : hs (0 : Matrix m n ℂ) = 0 := norm_zero (E := EuclideanSpace ℂ (m × n))

lemma hs_add_le (A B : Matrix m n ℂ) : hs (A + B) ≤ hs A + hs B := norm_add_le (vec A) (vec B)

lemma hs_sub_le (A B : Matrix m n ℂ) : hs (A - B) ≤ hs A + hs B := norm_sub_le (vec A) (vec B)

lemma hs_neg (A : Matrix m n ℂ) : hs (-A) = hs A := norm_neg (vec A)

lemma hs_sum_le {ι : Type} (s : Finset ι) (A : ι → Matrix m n ℂ) :
    hs (∑ i ∈ s, A i) ≤ ∑ i ∈ s, hs (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hs_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hs_add_le _ _).trans (by gcongr)

/-- The square of the Hilbert–Schmidt norm is `Tr AᴴA`. -/
lemma hs_sq_eq_trace (A : Matrix m n ℂ) : hs A ^ 2 = (Aᴴ * A).trace.re := by
  rw [hs_sq, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]

lemma hs_conjTranspose (A : Matrix m n ℂ) : hs Aᴴ = hs A := by
  have h : hs Aᴴ ^ 2 = hs A ^ 2 := by
    rw [hs_sq, hs_sq, Finset.sum_comm]
    simp
  exact (pow_left_inj₀ (hs_nonneg _) (hs_nonneg _) two_ne_zero).1 h

lemma hs_transpose (A : Matrix m n ℂ) : hs Aᵀ = hs A := by
  have h : hs Aᵀ ^ 2 = hs A ^ 2 := by
    rw [hs_sq, hs_sq, Finset.sum_comm]
    simp
  exact (pow_left_inj₀ (hs_nonneg _) (hs_nonneg _) two_ne_zero).1 h

/-- The Cauchy–Schwarz inequality `|Tr(A B)| ≤ ‖A‖₂ ‖B‖₂`. -/
lemma norm_trace_mul_le (A : Matrix m n ℂ) (B : Matrix n m ℂ) :
    ‖(A * B).trace‖ ≤ hs A * hs B := by
  have h : (A * B).trace = inner ℂ (vec Aᴴᵀ) (vec Bᵀ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, PiLp.inner_apply, vec,
      Fintype.sum_prod_type, Matrix.transpose_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  rw [h]
  refine (norm_inner_le_norm (𝕜 := ℂ) (vec Aᴴᵀ) (vec Bᵀ)).trans (le_of_eq ?_)
  change hs Aᴴᵀ * hs Bᵀ = hs A * hs B
  rw [hs_transpose, hs_transpose, hs_conjTranspose]

/-- Multiplication by `C` increases the Hilbert–Schmidt norm at most by the factor `‖C‖`. -/
lemma hs_mul_le [DecidableEq m] (C : Matrix l m ℂ) (A : Matrix m n ℂ) :
    hs (C * A) ≤ ‖C‖ * hs A := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (hs_nonneg _))
  rw [mul_pow, hs_sq, hs_sq, Finset.sum_comm, Finset.sum_comm (γ := m), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := C.l2_opNorm_mulVec (WithLp.toLp 2 fun i => A i j)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  exact h2

/-- The Hilbert–Schmidt norm is invariant under multiplication by an isometry from the left. -/
lemma hs_isometry_mul [DecidableEq m] {W : Matrix l m ℂ} (hW : Wᴴ * W = 1) (A : Matrix m n ℂ) :
    hs (W * A) = hs A := by
  have h : hs (W * A) ^ 2 = hs A ^ 2 := by
    rw [hs_sq_eq_trace, hs_sq_eq_trace, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]
  exact (pow_left_inj₀ (hs_nonneg _) (hs_nonneg _) two_ne_zero).1 h

/-- The Hilbert–Schmidt norm is invariant under multiplication by a coisometry from the right. -/
lemma hs_mul_coisometry [DecidableEq m] {W : Matrix m l ℂ} (hW : W * Wᴴ = 1) (A : Matrix n m ℂ) :
    hs (A * W) = hs A := by
  rw [← hs_conjTranspose, Matrix.conjTranspose_mul, hs_isometry_mul (by simpa using hW),
    hs_conjTranspose]

/-! ## Weights given by a positive semidefinite matrix -/

open scoped MatrixOrder in
/-- A positive semidefinite matrix is the square of a Hermitian matrix that commutes with every
matrix commuting with it. -/
lemma exists_sqrt [DecidableEq n] {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    ∃ B : Matrix n n ℂ, B.IsHermitian ∧ B * B = ρ ∧ ∀ H, ρ * H = H * ρ → B * H = H * B := by
  refine ⟨CFC.sqrt ρ, (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg ρ)).isHermitian,
    CFC.sqrt_mul_sqrt_self ρ hρ.nonneg, fun H hH => ?_⟩
  rw [CFC.sqrt]
  exact Commute.cfcₙ_nnreal (show Commute ρ H from hH) _

/-- If `ρ = B * B` with `B` Hermitian, then `Tr ρ AᴴA` is the square of the Hilbert–Schmidt norm
of `A * B`. -/
lemma trace_mul_conjTranspose_mul_self {ρ B : Matrix n n ℂ} (hB : B.IsHermitian) (hBB : B * B = ρ)
    (A : Matrix m n ℂ) : (ρ * (Aᴴ * A)).trace.re = hs (A * B) ^ 2 := by
  rw [hs_sq_eq_trace, Matrix.conjTranspose_mul, hB.eq, ← hBB, Matrix.mul_assoc,
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

end SharedBath.HilbertSchmidt
