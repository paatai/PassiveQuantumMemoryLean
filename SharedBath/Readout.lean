import SharedBath.TraceNorm

/-!
# The maps `τ ↦ Tr_C [V (τ ⊗ S) Vᴴ]`

For a matrix `V` on `ℂ² ⊗ ℂ^c` and a matrix `S` on `ℂ^c`, `readout V S` is the map
`τ ↦ Tr_C [V (τ ⊗ S) Vᴴ]` on `2 × 2` matrices. If `V` is unitary and `S` is a density matrix, then
its ampliations `readout V S ⊗ id` do not increase the trace norm
(`traceNorm_ampliation_readout_le`).

The proof writes `(readout V S ⊗ id)(X)` as the partial trace of `(V ⊗ 1) (X ⊗ S) (V ⊗ 1)ᴴ`, up to
the order of the tensor factors, and uses that the trace norm is contractive under each step.
-/

noncomputable section

namespace SharedBath.Readout

open scoped Kronecker Matrix ComplexOrder Matrix.Norms.L2Operator
open TraceNorm

/-! ## Ampliations -/

/-- The entries of `(Φ ⊗ id)(X)` are the entries of `Φ` applied to `2 × 2` submatrices of `X`. -/
lemma ampliation_apply (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ)
    (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (k l : Fin 2) (p q : Fin n) :
    ampliation Φ n X (k, p) (l, q) = Φ (X.submatrix (fun i => (i, p)) fun j => (j, q)) k l := rfl

lemma ampliation_sub_id (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ)
    (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    ampliation (Φ - LinearMap.id) n X = ampliation Φ n X + (-1 : ℂ) • X := by
  ext ⟨k, p⟩ ⟨l, q⟩
  rw [ampliation_apply, Matrix.add_apply, ampliation_apply]
  simp [sub_eq_add_neg]

/-- A map whose ampliations do not increase the trace norm is at distance at most `2` from the
identity. -/
lemma traceNorm_ampliation_sub_id_le_two
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ} {n : ℕ}
    {X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (h : traceNorm (ampliation Φ n X) ≤ traceNorm X) :
    traceNorm (ampliation (Φ - LinearMap.id) n X) ≤ 2 * traceNorm X := by
  rw [ampliation_sub_id]
  refine (traceNorm_add_le _ _).trans ?_
  have h1 := traceNorm_smul_le (-1 : ℂ) X
  rw [norm_neg, norm_one, one_mul] at h1
  linarith

/-! ## Partial traces of density matrices -/

variable {a c : Type} [Fintype a] [Fintype c]

omit [Fintype c] in
/-- A partial trace of a positive semidefinite matrix is positive semidefinite. -/
lemma posSemidef_partialTraceLeft {M : Matrix (a × c) (a × c) ℂ} (hM : M.PosSemidef) :
    (partialTraceLeft M).PosSemidef := by
  have h : partialTraceLeft M = ∑ i, M.submatrix (Prod.mk i) (Prod.mk i) := by
    ext x y
    simp [partialTraceLeft, Matrix.sum_apply]
  rw [h]
  exact Matrix.posSemidef_sum _ fun i _ => hM.submatrix _

lemma trace_partialTraceLeft (M : Matrix (a × c) (a × c) ℂ) :
    (partialTraceLeft M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceLeft, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-! ## The readout map -/

/-- The map `τ ↦ Tr_C [V (τ ⊗ S) Vᴴ]`. -/
def readout (V : Matrix (Fin 2 × c) (Fin 2 × c) ℂ) (S : Matrix c c ℂ)
    (τ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  partialTraceRight (V * (τ ⊗ₖ S) * Vᴴ)

/-- Exchange of the last two factors in `(ℂ^a ⊗ ℂ^c) ⊗ ℂ^d`. -/
def swapLast {a c d : Type} (z : (a × c) × d) : (a × d) × c := ((z.1.1, z.2), z.1.2)

lemma swapLast_injective {a c d : Type} :
    Function.Injective (swapLast : (a × c) × d → (a × d) × c) := by
  rintro ⟨⟨i, x⟩, p⟩ ⟨⟨j, y⟩, q⟩ h
  simp only [swapLast, Prod.mk.injEq] at h
  simp [h]

/-- The ampliation of `readout V S` is a partial trace of `(V ⊗ 1) (X ⊗ S) (V ⊗ 1)ᴴ`. -/
lemma readout_ampliation (V : Matrix (Fin 2 × c) (Fin 2 × c) ℂ) (S : Matrix c c ℂ) {n : ℕ}
    (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (k l : Fin 2) (p q : Fin n) :
    readout V S (X.submatrix (fun i => (i, p)) fun j => (j, q)) k l =
      partialTraceRight (((V ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (X ⊗ₖ S).submatrix swapLast swapLast *
          (V ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ).submatrix swapLast swapLast) (k, p) (l, q) := by
  simp only [readout, partialTraceRight, Matrix.submatrix_apply, swapLast]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, Matrix.submatrix_apply, swapLast, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, apply_ite star, star_zero]

/-- The channel `τ ↦ Tr_C [V (τ ⊗ S) Vᴴ]`, tensored with the identity, does not increase the trace
norm when `V` is an isometry and `S` is a density matrix. -/
lemma traceNorm_ampliation_readout_le [DecidableEq c] {V : Matrix (Fin 2 × c) (Fin 2 × c) ℂ}
    {S : Matrix c c ℂ} (hV : Vᴴ * V = 1) (hS : S.PosSemidef) (hS1 : S.trace = 1)
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : ∀ τ, Φ τ = readout V S τ) {n : ℕ} (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    traceNorm (ampliation Φ n X) ≤ traceNorm X := by
  set W : Matrix ((Fin 2 × c) × Fin n) ((Fin 2 × c) × Fin n) ℂ := V ⊗ₖ 1 with hW
  have h : ampliation Φ n X = partialTraceRight ((W * (X ⊗ₖ S).submatrix swapLast swapLast *
      Wᴴ).submatrix swapLast swapLast) := by
    ext ⟨k, p⟩ ⟨l, q⟩
    rw [ampliation_apply, hΦ, readout_ampliation]
  have hW1 : ‖W‖ ≤ 1 := (norm_kronecker_one_le V).trans (norm_le_one_of_isometry hV)
  have hW2 : ‖Wᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  rw [h]
  calc _ ≤ traceNorm ((W * (X ⊗ₖ S).submatrix swapLast swapLast * Wᴴ).submatrix
          swapLast swapLast) := traceNorm_partialTraceRight_le _
    _ ≤ traceNorm (W * (X ⊗ₖ S).submatrix swapLast swapLast * Wᴴ) :=
        traceNorm_submatrix_le _ swapLast_injective swapLast_injective
    _ ≤ traceNorm ((X ⊗ₖ S).submatrix swapLast swapLast) :=
        traceNorm_mul_mul_le_of_norm_le_one hW1 hW2 _
    _ ≤ traceNorm (X ⊗ₖ S) := traceNorm_submatrix_le _ swapLast_injective swapLast_injective
    _ ≤ S.trace.re * traceNorm X := traceNorm_kronecker_posSemidef_le X hS
    _ = traceNorm X := by rw [hS1, Complex.one_re, one_mul]

end SharedBath.Readout
