import SharedBath.Diamond
import SharedBath.ProductState

/-!
# Diamond norm bounds for channels that keep all the spins

The map `swapEvolveKeep F U σ` sends `τ` to `Tr_B [U F (τ ⊗ Tr_A (Fᴴ σ F)) Fᴴ Uᴴ]`, and
`replacement σ` sends `τ` to `Tr(τ) σ`. Both are linear in `σ`. This file shows that for a positive
semidefinite matrix `σ` the ampliations of both maps increase the trace norm at most by the factor
`Tr σ`, so that the difference of two such maps has diamond norm at most the sum of the two traces
(`diamondNorm_swapEvolveKeep_sub_replacement_le`).

As in `SharedBath/Readout.lean`, the ampliation of the first map is written as the partial trace of
`(V ⊗ 1) (X ⊗ S) (V ⊗ 1)ᴴ`, where `V = U F` and `S = Tr_A (Fᴴ σ F)`, up to the order of the tensor
factors. The ampliation of the second map is `X ↦ σ ⊗ Tr_A X`.
-/

noncomputable section

namespace SharedBath.DepolarizationNorm

open scoped Kronecker Matrix ComplexOrder Matrix.Norms.L2Operator
open TraceNorm Readout Diamond

variable {n b c : Type} [Fintype n] [Fintype b] [Fintype c]

/-! ## Linearity in the state -/

/-- The map `swapEvolveKeep F U σ` is additive in `σ`. -/
lemma swapEvolveKeep_add (F : Matrix (n × b) (Fin 2 × c) ℂ) (U σ σ' : Matrix (n × b) (n × b) ℂ) :
    swapEvolveKeep F U (σ + σ') = swapEvolveKeep F U σ + swapEvolveKeep F U σ' := by
  refine LinearMap.ext fun τ => ?_
  have h : partialTraceLeft (Fᴴ * (σ + σ') * F) =
      partialTraceLeft (Fᴴ * σ * F) + partialTraceLeft (Fᴴ * σ' * F) := by
    rw [Matrix.mul_add, Matrix.add_mul]
    ext x y
    simp [partialTraceLeft, Finset.sum_add_distrib]
  change partialTraceRight _ = partialTraceRight _ + partialTraceRight _
  rw [h, Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
  ext i j
  simp [partialTraceRight, Finset.sum_add_distrib]

/-- The map `swapEvolveKeep F U σ` is homogeneous in `σ`. -/
lemma swapEvolveKeep_smul (F : Matrix (n × b) (Fin 2 × c) ℂ) (U : Matrix (n × b) (n × b) ℂ) (z : ℂ)
    (σ : Matrix (n × b) (n × b) ℂ) : swapEvolveKeep F U (z • σ) = z • swapEvolveKeep F U σ := by
  refine LinearMap.ext fun τ => ?_
  have h : partialTraceLeft (Fᴴ * (z • σ) * F) = z • partialTraceLeft (Fᴴ * σ * F) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    ext x y
    simp [partialTraceLeft, mul_add]
  change partialTraceRight _ = z • partialTraceRight _
  rw [h, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
  ext i j
  simp [partialTraceRight, Finset.mul_sum]

/-- The map `swapEvolveKeep F U σ` commutes with finite sums in `σ`. -/
lemma swapEvolveKeep_sum {ι : Type} (F : Matrix (n × b) (Fin 2 × c) ℂ)
    (U : Matrix (n × b) (n × b) ℂ) (s : Finset ι) (σ : ι → Matrix (n × b) (n × b) ℂ) :
    swapEvolveKeep F U (∑ i ∈ s, σ i) = ∑ i ∈ s, swapEvolveKeep F U (σ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := swapEvolveKeep_smul F U 0 0
    rwa [zero_smul, zero_smul] at h
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, swapEvolveKeep_add, ih]

omit [Fintype n] in
/-- The map `replacement σ` respects differences of `σ`. -/
lemma replacement_sub (σ σ' : Matrix n n ℂ) :
    replacement (σ - σ') = replacement σ - replacement σ' :=
  LinearMap.ext fun τ => smul_sub τ.trace σ σ'

/-! ## Bounds for the ampliations -/

omit [Fintype n] in
/-- The ampliation of `τ ↦ Tr_B [V (τ ⊗ S) Vᴴ]` is a partial trace of
`(V ⊗ 1) (X ⊗ S) (V ⊗ 1)ᴴ`. -/
lemma partialTraceRight_ampliation (V : Matrix (n × b) (Fin 2 × c) ℂ) (S : Matrix c c ℂ) {m : ℕ}
    (X : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ) (k l : n) (p q : Fin m) :
    partialTraceRight (V * (X.submatrix (fun i => (i, p)) (fun j => (j, q)) ⊗ₖ S) * Vᴴ) k l =
      partialTraceRight (((V ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
        (X ⊗ₖ S).submatrix swapLast swapLast *
          (V ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ).submatrix swapLast swapLast) (k, p) (l, q) := by
  simp only [partialTraceRight, Matrix.submatrix_apply, swapLast]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, Matrix.submatrix_apply, swapLast, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, apply_ite star, star_zero]

variable [DecidableEq n]

/-- For a unitary `U` and a unitary identification `F`, the ampliations of `swapEvolveKeep F U σ`
increase the trace norm at most by the factor `Tr σ`, if `σ` is positive semidefinite. -/
lemma traceNorm_ampliation_swapEvolveKeep_le [DecidableEq b] [DecidableEq c]
    {F : Matrix (n × b) (Fin 2 × c) ℂ} (hF : Fᴴ * F = 1) (hF' : F * Fᴴ = 1)
    {U σ : Matrix (n × b) (n × b) ℂ} (hU : Uᴴ * U = 1) (hσ : σ.PosSemidef) (m : ℕ)
    (X : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ) :
    traceNorm (ampliation (swapEvolveKeep F U σ) m X) ≤ σ.trace.re * traceNorm X := by
  set S := partialTraceLeft (Fᴴ * σ * F) with hSdef
  have hS : S.PosSemidef := posSemidef_partialTraceLeft (hσ.conjTranspose_mul_mul_same F)
  have hS1 : S.trace = σ.trace := by
    rw [hSdef, trace_partialTraceLeft, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hF',
      Matrix.one_mul]
  set V := U * F with hVdef
  have hV : Vᴴ * V = 1 := by
    have h1 : Vᴴ * V = Fᴴ * (Uᴴ * U) * F := by
      simp only [hVdef, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, hU, Matrix.mul_one, hF]
  set W : Matrix ((n × b) × Fin m) ((Fin 2 × c) × Fin m) ℂ := V ⊗ₖ 1 with hW
  have hW1 : ‖W‖ ≤ 1 := by
    refine norm_le_one_of_isometry ?_
    rw [hW, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hV,
      Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_kronecker_one]
  have hW2 : ‖Wᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have h : ampliation (swapEvolveKeep F U σ) m X = partialTraceRight
      ((W * (X ⊗ₖ S).submatrix swapLast swapLast * Wᴴ).submatrix swapLast swapLast) := by
    ext ⟨k, p⟩ ⟨l, q⟩
    rw [ampliation_apply, ← partialTraceRight_ampliation]
    have h1 : ∀ M : Matrix (Fin 2 × c) (Fin 2 × c) ℂ, U * (F * M * Fᴴ) * Uᴴ = V * M * Vᴴ := by
      intro M
      simp only [hVdef, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← h1]
    rfl
  rw [h]
  calc _ ≤ traceNorm ((W * (X ⊗ₖ S).submatrix swapLast swapLast * Wᴴ).submatrix
          swapLast swapLast) := traceNorm_partialTraceRight_le _
    _ ≤ traceNorm (W * (X ⊗ₖ S).submatrix swapLast swapLast * Wᴴ) :=
        traceNorm_submatrix_le _ swapLast_injective swapLast_injective
    _ ≤ traceNorm ((X ⊗ₖ S).submatrix swapLast swapLast) :=
        traceNorm_mul_mul_le_of_norm_le_one hW1 hW2 _
    _ ≤ traceNorm (X ⊗ₖ S) := traceNorm_submatrix_le _ swapLast_injective swapLast_injective
    _ ≤ S.trace.re * traceNorm X := traceNorm_kronecker_posSemidef_le X hS
    _ = σ.trace.re * traceNorm X := by rw [hS1]

/-- The ampliations of `replacement σ` increase the trace norm at most by the factor `Tr σ`, if `σ`
is positive semidefinite. -/
lemma traceNorm_ampliation_replacement_le {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) (m : ℕ)
    (X : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ) :
    traceNorm (ampliation (replacement σ) m X) ≤ σ.trace.re * traceNorm X := by
  have h : ampliation (replacement σ) m X =
      (partialTraceLeft X ⊗ₖ σ).submatrix Prod.swap Prod.swap := by
    ext ⟨k, p⟩ ⟨l, q⟩
    rw [ampliation_apply]
    rfl
  rw [h]
  refine (traceNorm_submatrix_le _ Prod.swap_injective Prod.swap_injective).trans ?_
  refine (traceNorm_kronecker_posSemidef_le _ hσ).trans ?_
  exact mul_le_mul_of_nonneg_left (traceNorm_partialTraceLeft_le X)
    (Complex.le_def.mp hσ.trace_nonneg).1

/-- For positive semidefinite matrices `σ` and `σ'`, the maps `swapEvolveKeep F U σ` and
`replacement σ'` differ in diamond norm by at most `Tr σ + Tr σ'`. -/
theorem diamondNorm_swapEvolveKeep_sub_replacement_le [DecidableEq b] [DecidableEq c]
    {F : Matrix (n × b) (Fin 2 × c) ℂ} (hF : Fᴴ * F = 1) (hF' : F * Fᴴ = 1)
    {U σ : Matrix (n × b) (n × b) ℂ} (hU : Uᴴ * U = 1) (hσ : σ.PosSemidef) {σ' : Matrix n n ℂ}
    (hσ' : σ'.PosSemidef) :
    diamondNorm (swapEvolveKeep F U σ - replacement σ') ≤ σ.trace.re + σ'.trace.re := by
  have h0 : 0 ≤ σ.trace.re := (Complex.le_def.mp hσ.trace_nonneg).1
  have h0' : 0 ≤ σ'.trace.re := (Complex.le_def.mp hσ'.trace_nonneg).1
  refine diamondNorm_le (add_nonneg h0 h0') fun m X => ?_
  have h : ampliation (swapEvolveKeep F U σ - replacement σ') m X =
      ampliation (swapEvolveKeep F U σ) m X + (-1 : ℂ) • ampliation (replacement σ') m X := by
    ext ⟨k, p⟩ ⟨l, q⟩
    rw [Matrix.add_apply, Matrix.smul_apply, ampliation_apply, ampliation_apply, ampliation_apply,
      LinearMap.sub_apply, Matrix.sub_apply, smul_eq_mul, neg_one_mul, sub_eq_add_neg]
  have h1 := traceNorm_smul_le (-1 : ℂ) (ampliation (replacement σ') m X)
  rw [norm_neg, norm_one, one_mul] at h1
  rw [h, add_mul]
  exact (traceNorm_add_le _ _).trans (add_le_add
    (traceNorm_ampliation_swapEvolveKeep_le hF hF' hU hσ m X)
    (h1.trans (traceNorm_ampliation_replacement_le hσ' m X)))

end SharedBath.DepolarizationNorm
