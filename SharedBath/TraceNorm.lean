import SharedBath.Channel
import SharedBath.Diagonalization
import SharedBath.HilbertSchmidt
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef

/-!
# The trace norm

Basic facts about the trace norm `traceNorm M`, the sum of the singular values of `M`. Everything is
derived from the duality with the operator norm:

* `norm_trace_mul_le`: `|Tr(A M)| ≤ ‖A‖ ‖M‖₁`;
* `exists_trace_mul_eq`: there is a contraction `A` with `Tr(A M) = ‖M‖₁`.
-/

noncomputable section

namespace SharedBath.TraceNorm

open scoped Kronecker Matrix ComplexOrder Matrix.Norms.L2Operator
open Diagonalization

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-! ## Contractions -/

lemma norm_one_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp

omit [DecidableEq m] in
/-- A matrix with orthonormal columns is a contraction. -/
lemma norm_le_one_of_isometry {A : Matrix m n ℂ} (h : Aᴴ * A = 1) : ‖A‖ ≤ 1 := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [h] at h1
  nlinarith [norm_nonneg A, norm_one_le (n := n)]

/-- A matrix with orthonormal rows is a contraction. -/
lemma norm_le_one_of_coisometry {A : Matrix m n ℂ} (h : A * Aᴴ = 1) : ‖A‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_conjTranspose]
  exact norm_le_one_of_isometry (by simpa using h)

/-! ## Duality with the operator norm -/

/-- The singular values of `M`. -/
def sing (M : Matrix m m ℂ) (i : m) : ℝ :=
  Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues i)

lemma traceNorm_eq (M : Matrix m m ℂ) : traceNorm M = ∑ i, sing M i := rfl

lemma sing_nonneg (M : Matrix m m ℂ) (i : m) : 0 ≤ sing M i := Real.sqrt_nonneg _

lemma sing_sq (M : Matrix m m ℂ) (i : m) :
    sing M i ^ 2 = (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues i :=
  Real.sq_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg M i)

lemma traceNorm_nonneg (M : Matrix m m ℂ) : 0 ≤ traceNorm M :=
  Finset.sum_nonneg fun i _ => sing_nonneg M i

/-- The matrix whose columns are the right singular vectors of `M`. -/
abbrev rightU (M : Matrix m m ℂ) : Matrix m m ℂ :=
  eigU (Matrix.isHermitian_conjTranspose_mul_self M)

lemma conjTranspose_mul_self_eq (M : Matrix m m ℂ) :
    Mᴴ * M = rightU M * Matrix.diagonal (fun i => ((sing M i ^ 2 : ℝ) : ℂ)) * (rightU M)ᴴ := by
  conv_lhs => rw [eq_conj_diagonal (Matrix.isHermitian_conjTranspose_mul_self M)]
  simp only [sing_sq]

/-- The columns of `M U` are orthogonal, with norms the singular values of `M`. -/
lemma gram_eq (M : Matrix m m ℂ) :
    (M * rightU M)ᴴ * (M * rightU M) = Matrix.diagonal fun i => ((sing M i ^ 2 : ℝ) : ℂ) := by
  have h := eigU_conjTranspose_mul (Matrix.isHermitian_conjTranspose_mul_self M)
  calc (M * rightU M)ᴴ * (M * rightU M) = (rightU M)ᴴ * (Mᴴ * M) * rightU M := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = ((rightU M)ᴴ * rightU M) * Matrix.diagonal (fun i => ((sing M i ^ 2 : ℝ) : ℂ)) *
          ((rightU M)ᴴ * rightU M) := by
        rw [conjTranspose_mul_self_eq]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.one_mul, Matrix.mul_one]

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- The Euclidean norm of a column, from the Gram matrix. -/
lemma norm_col_sq (N : Matrix n m ℂ) (i : m) :
    ‖(WithLp.toLp 2 fun j => N j i : EuclideanSpace ℂ n)‖ ^ 2 = ((Nᴴ * N) i i).re := by
  rw [EuclideanSpace.norm_sq_eq, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply, ← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm,
    Complex.mul_conj, Complex.ofReal_re]

/-- The duality inequality `|Tr(A M)| ≤ ‖A‖ ‖M‖₁`. -/
lemma norm_trace_mul_le (A M : Matrix m m ℂ) : ‖(A * M).trace‖ ≤ ‖A‖ * traceNorm M := by
  have hU := eigU_mul_conjTranspose (Matrix.isHermitian_conjTranspose_mul_self M)
  have hU' := eigU_conjTranspose_mul (Matrix.isHermitian_conjTranspose_mul_self M)
  have h1 : (A * M).trace = ((rightU M)ᴴ * (A * (M * rightU M))).trace := by
    rw [Matrix.trace_mul_comm (rightU M)ᴴ, Matrix.mul_assoc, Matrix.mul_assoc, hU, Matrix.mul_one]
  rw [h1, traceNorm_eq, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  set u : EuclideanSpace ℂ m := WithLp.toLp 2 fun j => rightU M j i with hu
  set v : EuclideanSpace ℂ m := WithLp.toLp 2 fun j => (M * rightU M) j i with hv
  have hu1 : ‖u‖ = 1 := by
    have := norm_col_sq (rightU M) i
    rw [hU', Matrix.one_apply_eq, Complex.one_re] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have hv1 : ‖v‖ = sing M i := by
    have := norm_col_sq (M * rightU M) i
    rw [gram_eq, Matrix.diagonal_apply_eq, Complex.ofReal_re] at this
    exact (pow_left_inj₀ (norm_nonneg _) (sing_nonneg M i) two_ne_zero).1 this
  have h2 : Matrix.diag ((rightU M)ᴴ * (A * (M * rightU M))) i =
      inner ℂ u (WithLp.toLp 2 (A *ᵥ v.ofLp)) := by
    rw [Matrix.diag_apply, Matrix.mul_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hu, hv, mul_comm]
  rw [h2]
  calc ‖inner ℂ u (WithLp.toLp 2 (A *ᵥ v.ofLp))‖ ≤ ‖u‖ * ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ :=
        norm_inner_le_norm _ _
    _ ≤ 1 * (‖A‖ * ‖v‖) := by
        rw [hu1]
        gcongr
        exact A.l2_opNorm_mulVec v
    _ = ‖A‖ * sing M i := by rw [one_mul, hv1]

/-- There is a contraction `A` with `Tr(A M) = ‖M‖₁`. -/
lemma exists_trace_mul_eq (M : Matrix m m ℂ) :
    ∃ A : Matrix m m ℂ, ‖A‖ ≤ 1 ∧ (A * M).trace = (traceNorm M : ℂ) := by
  have hM := Matrix.isHermitian_conjTranspose_mul_self M
  set d : m → ℂ := fun i => (((sing M i)⁻¹ : ℝ) : ℂ) with hd
  set A : Matrix m m ℂ := rightU M * Matrix.diagonal d * (rightU M)ᴴ * Mᴴ with hA
  have hAM : A * M = rightU M * Matrix.diagonal (fun i => ((sing M i : ℝ) : ℂ)) * (rightU M)ᴴ := by
    rw [hA, Matrix.mul_assoc _ Mᴴ M, conjTranspose_mul_self_eq, conj_diagonal_mul hM]
    congr 3
    ext i
    simp only [hd]
    rw [← Complex.ofReal_mul]
    congr 1
    by_cases h : sing M i = 0
    · simp [h]
    · field_simp
  have hAA : A * Aᴴ = rightU M *
      Matrix.diagonal (fun i => ((if sing M i = 0 then 0 else 1 : ℝ) : ℂ)) * (rightU M)ᴴ := by
    have h1 : Aᴴ = M * (rightU M * Matrix.diagonal d * (rightU M)ᴴ) := by
      rw [hA]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      congr 4
      ext i
      simp [hd]
    rw [h1, ← Matrix.mul_assoc, hAM, conj_diagonal_mul hM]
    congr 3
    ext i
    by_cases h : sing M i = 0 <;> simp [hd, h]
  refine ⟨A, ?_, ?_⟩
  · have h1 : ‖A‖ * ‖A‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose, ← Matrix.l2_opNorm_conjTranspose_mul_self,
        Matrix.conjTranspose_conjTranspose, hAA]
      have hU : ‖rightU M‖ ≤ 1 := norm_le_one_of_isometry (eigU_conjTranspose_mul hM)
      have hU' : ‖(rightU M)ᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
      have hD : ‖(Matrix.diagonal fun i => ((if sing M i = 0 then 0 else 1 : ℝ) : ℂ) :
          Matrix m m ℂ)‖ ≤ 1 := by
        rw [Matrix.l2_opNorm_diagonal]
        refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
        split_ifs <;> simp
      calc _ ≤ ‖rightU M‖ * ‖(Matrix.diagonal fun i => ((if sing M i = 0 then 0 else 1 : ℝ) : ℂ) :
            Matrix m m ℂ)‖ * ‖(rightU M)ᴴ‖ :=
            (Matrix.l2_opNorm_mul _ _).trans (by gcongr; exact Matrix.l2_opNorm_mul _ _)
        _ ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by norm_num
    nlinarith [norm_nonneg A]
  · rw [hAM, trace_conj_diagonal hM, traceNorm_eq, Complex.ofReal_sum]

/-- To bound the trace norm it is enough to bound `|Tr(A M)|` for all contractions `A`. -/
lemma traceNorm_le {M : Matrix m m ℂ} {C : ℝ}
    (h : ∀ A : Matrix m m ℂ, ‖A‖ ≤ 1 → ‖(A * M).trace‖ ≤ C) : traceNorm M ≤ C := by
  obtain ⟨A, hA, hAM⟩ := exists_trace_mul_eq M
  have h1 := h A hA
  rwa [hAM, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg M)] at h1

/-- The duality inequality for a contraction. -/
lemma norm_trace_mul_le_of_norm_le_one {A : Matrix m m ℂ} (hA : ‖A‖ ≤ 1) (M : Matrix m m ℂ) :
    ‖(A * M).trace‖ ≤ traceNorm M :=
  (norm_trace_mul_le A M).trans (mul_le_of_le_one_left (traceNorm_nonneg M) hA)

/-! ## The trace norm is a norm -/

lemma traceNorm_zero : traceNorm (0 : Matrix m m ℂ) = 0 :=
  le_antisymm (traceNorm_le fun A _ => by simp) (traceNorm_nonneg _)

lemma traceNorm_add_le (M N : Matrix m m ℂ) : traceNorm (M + N) ≤ traceNorm M + traceNorm N := by
  refine traceNorm_le fun A hA => ?_
  rw [Matrix.mul_add, Matrix.trace_add]
  exact (norm_add_le _ _).trans (add_le_add (norm_trace_mul_le_of_norm_le_one hA M)
    (norm_trace_mul_le_of_norm_le_one hA N))

lemma traceNorm_sum_le {ι : Type} (s : Finset ι) (M : ι → Matrix m m ℂ) :
    traceNorm (∑ i ∈ s, M i) ≤ ∑ i ∈ s, traceNorm (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [traceNorm_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (traceNorm_add_le _ _).trans (by gcongr)

lemma traceNorm_smul_le (z : ℂ) (M : Matrix m m ℂ) : traceNorm (z • M) ≤ ‖z‖ * traceNorm M := by
  refine traceNorm_le fun A hA => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_trace_mul_le_of_norm_le_one hA M) (norm_nonneg z)

/-! ## Products with contractions, and blocks -/

/-- `‖B M C‖₁ ≤ ‖B‖ ‖C‖ ‖M‖₁`, also for rectangular matrices `B` and `C`. -/
lemma traceNorm_mul_mul_le (B : Matrix n m ℂ) (M : Matrix m m ℂ) (C : Matrix m n ℂ) :
    traceNorm (B * M * C) ≤ ‖B‖ * ‖C‖ * traceNorm M := by
  refine traceNorm_le fun A hA => ?_
  have h : (A * (B * M * C)).trace = ((C * A * B) * M).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h]
  refine (norm_trace_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (traceNorm_nonneg M))
  calc ‖C * A * B‖ ≤ ‖C‖ * ‖A‖ * ‖B‖ :=
        (Matrix.l2_opNorm_mul _ _).trans (by gcongr; exact Matrix.l2_opNorm_mul _ _)
    _ ≤ ‖C‖ * 1 * ‖B‖ := by gcongr
    _ = ‖B‖ * ‖C‖ := by ring

/-- `‖B M C‖₁ ≤ ‖M‖₁` for contractions `B` and `C`. -/
lemma traceNorm_mul_mul_le_of_norm_le_one {B : Matrix n m ℂ} {C : Matrix m n ℂ} (hB : ‖B‖ ≤ 1)
    (hC : ‖C‖ ≤ 1) (M : Matrix m m ℂ) : traceNorm (B * M * C) ≤ traceNorm M :=
  (traceNorm_mul_mul_le B M C).trans (mul_le_of_le_one_left (traceNorm_nonneg M)
    ((mul_le_of_le_one_left (norm_nonneg C) hB).trans hC))

lemma norm_one_submatrix_le {f : n → m} (hf : Function.Injective f) :
    ‖(1 : Matrix m m ℂ).submatrix f id‖ ≤ 1 := by
  refine norm_le_one_of_coisometry ?_
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
    ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul,
    Matrix.submatrix_one f hf]

lemma norm_one_submatrix_le' {f : n → m} (hf : Function.Injective f) :
    ‖(1 : Matrix m m ℂ).submatrix id f‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  exact norm_one_submatrix_le hf

/-- The trace norm of a square submatrix is at most the trace norm of the matrix. In particular the
trace norm does not change under a relabelling of the indices. -/
lemma traceNorm_submatrix_le (M : Matrix m m ℂ) {f g : n → m} (hf : Function.Injective f)
    (hg : Function.Injective g) : traceNorm (M.submatrix f g) ≤ traceNorm M := by
  have h : M.submatrix f g =
      (1 : Matrix m m ℂ).submatrix f id * M * (1 : Matrix m m ℂ).submatrix id g := by
    conv_lhs => rw [← Matrix.mul_one M, ← Matrix.one_mul (M * 1)]
    rw [Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
      Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.submatrix_id_id,
      Matrix.mul_assoc]
  rw [h]
  exact traceNorm_mul_mul_le_of_norm_le_one (norm_one_submatrix_le hf) (norm_one_submatrix_le' hg) M

variable {a c : Type} [Fintype a] [DecidableEq a] [Fintype c] [DecidableEq c]

/-- A matrix unit tensored with `Y` has trace norm at most `‖Y‖₁`. -/
lemma traceNorm_single_kronecker_le (i j : a) (Y : Matrix n n ℂ) :
    traceNorm (Matrix.single i j (1 : ℂ) ⊗ₖ Y) ≤ traceNorm Y := by
  have h : Matrix.single i j (1 : ℂ) ⊗ₖ Y =
      (1 : Matrix (a × n) (a × n) ℂ).submatrix id (Prod.mk i) * Y *
        (1 : Matrix (a × n) (a × n) ℂ).submatrix (Prod.mk j) id := by
    ext ⟨i', x⟩ ⟨j', y⟩
    rcases eq_or_ne i i' with rfl | hi
    · rcases eq_or_ne j j' with rfl | hj
      · simp [Matrix.mul_apply, Matrix.one_apply]
      · simp [Matrix.mul_apply, Matrix.one_apply, hj]
    · simp [Matrix.mul_apply, Matrix.one_apply, hi, hi.symm]
  rw [h]
  exact traceNorm_mul_mul_le_of_norm_le_one (norm_one_submatrix_le' (Prod.mk_right_injective i))
    (norm_one_submatrix_le (Prod.mk_right_injective j)) Y

/-- `‖P ⊗ Y‖₁ ≤ (∑ |P i j|) ‖Y‖₁`. -/
lemma traceNorm_kronecker_le (P : Matrix a a ℂ) (Y : Matrix n n ℂ) :
    traceNorm (P ⊗ₖ Y) ≤ (∑ i, ∑ j, ‖P i j‖) * traceNorm Y := by
  have h : P ⊗ₖ Y = ∑ i, ∑ j, P i j • (Matrix.single i j (1 : ℂ) ⊗ₖ Y) := by
    ext ⟨i', x⟩ ⟨j', y⟩
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [h, Finset.sum_mul]
  refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact (traceNorm_smul_le _ _).trans
    (mul_le_mul_of_nonneg_left (traceNorm_single_kronecker_le i j Y) (norm_nonneg _))

/-- The matrix of the map `v ↦ v ⊗ u` from `ℂ^a` to `ℂ^a ⊗ ℂ^c`. -/
def tensorVec (u : c → ℂ) : Matrix (a × c) a ℂ := fun p i => if p.1 = i then u p.2 else 0

omit [DecidableEq c] in
/-- The map `v ↦ v ⊗ u` has norm at most `‖u‖`. -/
lemma norm_tensorVec_sq_le (u : c → ℂ) :
    ‖(tensorVec u : Matrix (a × c) a ℂ)‖ ^ 2 ≤ ∑ x, ‖u x‖ ^ 2 := by
  have h : (tensorVec u : Matrix (a × c) a ℂ)ᴴ * tensorVec u =
      Matrix.diagonal fun _ => ((∑ x, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rcases eq_or_ne i j with rfl | hij
    · simp [tensorVec, Matrix.conjTranspose_apply, apply_ite, Complex.conj_mul']
    · simp [tensorVec, Matrix.conjTranspose_apply, hij, hij.symm]
  rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, h, Matrix.l2_opNorm_diagonal]
  have h0 : 0 ≤ ∑ x, ‖u x‖ ^ 2 := by positivity
  refine (pi_norm_le_iff_of_nonneg h0).2 fun i => ?_
  rw [Complex.norm_real, Real.norm_of_nonneg h0]

/-- `‖X ⊗ S‖₁ ≤ ‖X‖₁ Tr S` for a positive semidefinite matrix `S`. -/
lemma traceNorm_kronecker_posSemidef_le (X : Matrix a a ℂ) {S : Matrix c c ℂ}
    (hS : S.PosSemidef) : traceNorm (X ⊗ₖ S) ≤ S.trace.re * traceNorm X := by
  obtain ⟨B, hB, hBB, -⟩ := HilbertSchmidt.exists_sqrt hS
  have h : X ⊗ₖ S = ∑ y, (tensorVec fun x => B x y) * X * (tensorVec fun x => B x y)ᴴ := by
    ext ⟨i, x⟩ ⟨j, x'⟩
    rw [Matrix.kronecker_apply, ← hBB, Matrix.sum_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : B y x' = star (B x' y) := by rw [← Matrix.conjTranspose_apply, hB.eq]
    simp [Matrix.mul_apply, tensorVec, h1, apply_ite]
    ring
  have h2 : S.trace.re = ∑ y, ∑ x, ‖B x y‖ ^ 2 := by
    have h3 := HilbertSchmidt.hs_sq_eq_trace B
    rw [hB.eq, hBB, HilbertSchmidt.hs_sq, Finset.sum_comm] at h3
    exact h3.symm
  rw [h, h2, Finset.sum_mul]
  refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  refine (traceNorm_mul_mul_le _ _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (traceNorm_nonneg X))
  rw [Matrix.l2_opNorm_conjTranspose, ← sq]
  exact norm_tensorVec_sq_le _

/-! ## Partial traces -/

/-- The star homomorphism `A ↦ A ⊗ 1`. -/
def kronOne : Matrix a a ℂ →⋆ₙₐ[ℂ] Matrix (a × c) (a × c) ℂ where
  toFun A := A ⊗ₖ 1
  map_smul' z A := Matrix.smul_kronecker z A 1
  map_zero' := Matrix.zero_kronecker 1
  map_add' A B := Matrix.add_kronecker A B 1
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  map_star' A := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one]

/-- The star homomorphism `A ↦ 1 ⊗ A`. -/
def oneKron : Matrix c c ℂ →⋆ₙₐ[ℂ] Matrix (a × c) (a × c) ℂ where
  toFun A := 1 ⊗ₖ A
  map_smul' z A := Matrix.kronecker_smul z 1 A
  map_zero' := Matrix.kronecker_zero 1
  map_add' A B := Matrix.kronecker_add 1 A B
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  map_star' A := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one]

lemma norm_kronecker_one_le (A : Matrix a a ℂ) : ‖A ⊗ₖ (1 : Matrix c c ℂ)‖ ≤ ‖A‖ :=
  NonUnitalStarAlgHom.norm_apply_le (kronOne (a := a) (c := c)) A

lemma norm_one_kronecker_le (A : Matrix c c ℂ) : ‖(1 : Matrix a a ℂ) ⊗ₖ A‖ ≤ ‖A‖ :=
  NonUnitalStarAlgHom.norm_apply_le (oneKron (a := a) (c := c)) A

omit [DecidableEq a] in
/-- The partial trace over the second factor is dual to `A ↦ A ⊗ 1`. -/
lemma trace_mul_partialTraceRight (A : Matrix a a ℂ) (M : Matrix (a × c) (a × c) ℂ) :
    (A * partialTraceRight M).trace = ((A ⊗ₖ (1 : Matrix c c ℂ)) * M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceRight,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

omit [DecidableEq c] in
/-- The partial trace over the first factor is dual to `A ↦ 1 ⊗ A`. -/
lemma trace_mul_partialTraceLeft (A : Matrix c c ℂ) (M : Matrix (a × c) (a × c) ℂ) :
    (A * partialTraceLeft M).trace = (((1 : Matrix a a ℂ) ⊗ₖ A) * M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceLeft,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.mul_sum]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm

/-- The partial trace over the second factor does not increase the trace norm. -/
lemma traceNorm_partialTraceRight_le (M : Matrix (a × c) (a × c) ℂ) :
    traceNorm (partialTraceRight M) ≤ traceNorm M := by
  refine traceNorm_le fun A hA => ?_
  rw [trace_mul_partialTraceRight]
  exact norm_trace_mul_le_of_norm_le_one ((norm_kronecker_one_le A).trans hA) M

/-- The partial trace over the first factor does not increase the trace norm. -/
lemma traceNorm_partialTraceLeft_le (M : Matrix (a × c) (a × c) ℂ) :
    traceNorm (partialTraceLeft M) ≤ traceNorm M := by
  refine traceNorm_le fun A hA => ?_
  rw [trace_mul_partialTraceLeft]
  exact norm_trace_mul_le_of_norm_le_one ((norm_one_kronecker_le A).trans hA) M

end SharedBath.TraceNorm
