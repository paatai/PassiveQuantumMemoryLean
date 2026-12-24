import SharedBath.Readout

/-!
# The Pauli transfer matrix

A map `Ψ` on `2 × 2` matrices is determined by the numbers `Tr((P a)ᴴ Ψ(P b))`, where `P a` runs
over the four Pauli matrices `1, X, Z, X Z`. If all of them are at most `4 ε` in absolute value,
then `‖(Ψ ⊗ id)(X)‖₁ ≤ 32 ε ‖X‖₁` for every `X` (`traceNorm_ampliation_le_of_transfer`).

Let `N(τ) = Tr_C [V (τ ⊗ Tr_A σ) Vᴴ]`, where `V` is unitary and `σ = B Bᴴ` is a density matrix on
`A ⊗ C`. The partial trace is a Pauli twirl, `1 ⊗ Tr_A σ = ½ ∑ R σ Rᴴ` (`twirl`), so
`Tr((P a)ᴴ (N(P b) - P b))` is half a sum of four terms, one for each Pauli matrix `R`. In each term
`V` is moved through a product of Pauli matrices. This costs at most `2 ε` if `‖[V, P ⊗ 1] B‖₂ ≤ ε`
for the four Pauli matrices `P` (`norm_term_le`), which gives the bound `4 ε` in total
(`norm_transfer_sub_le`).
-/

noncomputable section

namespace SharedBath.PauliTransfer

open scoped Kronecker Matrix ComplexOrder Matrix.Norms.L2Operator
open TraceNorm HilbertSchmidt Readout

variable {c : Type} [Fintype c] [DecidableEq c]

/-! ## The Pauli matrices -/

/-- The four matrices `1, X, Z, X Z`, a basis of the `2 × 2` matrices. -/
def pauliBasis : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := ![1, pauliX, pauliZ, pauliX * pauliZ]

/-- Expansion of a `2 × 2` matrix in the Pauli basis. -/
lemma pauliBasis_expansion (τ : Matrix (Fin 2) (Fin 2) ℂ) :
    τ = ∑ b, ((1 / 2 : ℂ) * ((pauliBasis b)ᴴ * τ).trace) • pauliBasis b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliBasis, pauliX, pauliZ, Fin.sum_univ_four, Matrix.trace_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

/-- The product of two Pauli matrices is a Pauli matrix up to a sign. -/
lemma pauliBasis_mul (a b : Fin 4) : ∃ d, pauliBasis a * pauliBasis b = pauliBasis d ∨
    pauliBasis a * pauliBasis b = -pauliBasis d := by
  refine ⟨(![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] : Fin 4 → Fin 4 → Fin 4)
    a b, ?_⟩
  fin_cases a <;> fin_cases b <;>
    first
    | left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pauliBasis, pauliX, pauliZ]
      done
    | right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pauliBasis, pauliX, pauliZ]

/-- The adjoint of a Pauli matrix is a Pauli matrix up to a sign. -/
lemma pauliBasis_conjTranspose (a : Fin 4) : ∃ d, (pauliBasis a)ᴴ = pauliBasis d ∨
    (pauliBasis a)ᴴ = -pauliBasis d := by
  refine ⟨a, ?_⟩
  fin_cases a
  · left; simp [pauliBasis]
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [pauliBasis, pauliX]
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [pauliBasis, pauliZ]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [pauliBasis, pauliX, pauliZ]

/-- The Pauli matrices are unitary. -/
lemma pauliBasis_unitary (a : Fin 4) : (pauliBasis a)ᴴ * pauliBasis a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliBasis, pauliX, pauliZ, Matrix.mul_apply]

/-- The entries of a Pauli matrix have absolute sum `2`. -/
lemma pauliBasis_sum_norm (a : Fin 4) : ∑ i, ∑ j, ‖pauliBasis a i j‖ = 2 := by
  fin_cases a <;> simp [pauliBasis, pauliX, pauliZ, Fin.sum_univ_two] <;> norm_num

/-- The Pauli twirl on the first factor: `1 ⊗ Tr_A σ = ½ ∑ R σ Rᴴ`. -/
lemma twirl (σ : Matrix (Fin 2 × c) (Fin 2 × c) ℂ) :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ partialTraceLeft σ = (1 / 2 : ℂ) • ∑ r,
      (pauliBasis r ⊗ₖ (1 : Matrix c c ℂ)) * σ * (pauliBasis r ⊗ₖ (1 : Matrix c c ℂ))ᴴ := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [Matrix.kronecker_apply, partialTraceLeft, Fin.sum_univ_two, Fin.sum_univ_four,
    Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, apply_ite star, star_zero, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [pauliBasis, pauliX, pauliZ] <;> ring

/-! ## Maps with a small Pauli transfer matrix -/

/-- The coefficients of the `2 × 2` submatrices of `X` in the Pauli basis are partial traces. -/
lemma partialTraceLeft_mul_apply {n : ℕ} (P : Matrix (Fin 2) (Fin 2) ℂ)
    (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (p q : Fin n) :
    partialTraceLeft ((P ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * X) p q =
      (P * X.submatrix (fun i => (i, p)) fun j => (j, q)).trace := by
  simp only [partialTraceLeft, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, Matrix.submatrix_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The ampliation of a map in terms of its Pauli transfer matrix. -/
lemma ampliation_eq_sum_pauli (Ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ)
    (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    ampliation Ψ n X = ∑ b, ∑ a,
      ((1 / 4 : ℂ) * ((pauliBasis a)ᴴ * Ψ (pauliBasis b)).trace) • (pauliBasis a ⊗ₖ
        partialTraceLeft (((pauliBasis b)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * X)) := by
  ext ⟨k, p⟩ ⟨l, q⟩
  rw [ampliation_apply]
  conv_lhs => rw [pauliBasis_expansion (X.submatrix (fun i => (i, p)) fun j => (j, q))]
  rw [map_sum, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul]
  conv_lhs => rw [pauliBasis_expansion (Ψ (pauliBasis b))]
  rw [Finset.smul_sum, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.kronecker_apply,
    partialTraceLeft_mul_apply]
  simp only [smul_eq_mul]
  ring

/-- A map with a small Pauli transfer matrix has small ampliations. -/
lemma traceNorm_ampliation_le_of_transfer
    {Ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ a b, ‖((pauliBasis a)ᴴ * Ψ (pauliBasis b)).trace‖ ≤ 4 * ε) {n : ℕ}
    (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    traceNorm (ampliation Ψ n X) ≤ 32 * ε * traceNorm X := by
  rw [ampliation_eq_sum_pauli]
  have h1 : ∀ a b, traceNorm (((1 / 4 : ℂ) * ((pauliBasis a)ᴴ * Ψ (pauliBasis b)).trace) •
      (pauliBasis a ⊗ₖ partialTraceLeft
        (((pauliBasis b)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * X))) ≤ 2 * ε * traceNorm X := by
    intro a b
    set W : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ := (pauliBasis b)ᴴ ⊗ₖ 1 with hW
    have hW1 : ‖W‖ ≤ 1 := by
      refine (norm_kronecker_one_le _).trans (norm_le_one_of_isometry ?_)
      rw [Matrix.conjTranspose_conjTranspose]
      exact mul_eq_one_comm.1 (pauliBasis_unitary b)
    have hY : traceNorm (partialTraceLeft (W * X)) ≤ traceNorm X := by
      refine (traceNorm_partialTraceLeft_le _).trans ?_
      have h2 := traceNorm_mul_mul_le_of_norm_le_one hW1 norm_one_le X
      rwa [Matrix.mul_one] at h2
    have hz : ‖(1 / 4 : ℂ) * ((pauliBasis a)ᴴ * Ψ (pauliBasis b)).trace‖ ≤ ε := by
      rw [norm_mul]
      have h3 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      rw [h3]
      linarith [h a b]
    have hP := traceNorm_kronecker_le (pauliBasis a) (partialTraceLeft (W * X))
    rw [pauliBasis_sum_norm] at hP
    calc _ ≤ ‖(1 / 4 : ℂ) * ((pauliBasis a)ᴴ * Ψ (pauliBasis b)).trace‖ *
          traceNorm (pauliBasis a ⊗ₖ partialTraceLeft (W * X)) := traceNorm_smul_le _ _
      _ ≤ ε * (2 * traceNorm X) :=
          mul_le_mul hz (hP.trans (by linarith)) (traceNorm_nonneg _) hε
      _ = 2 * ε * traceNorm X := by ring
  calc _ ≤ ∑ _b : Fin 4, ∑ _a : Fin 4, 2 * ε * traceNorm X :=
        (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun b _ =>
          (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => h1 a b))
    _ = 32 * ε * traceNorm X := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-! ## The transfer matrix of the readout map -/

/-- The matrix elements `Tr(P N(Q))` of the channel `N`, written with the Pauli twirl. -/
lemma trace_mul_readout (V σ : Matrix (Fin 2 × c) (Fin 2 × c) ℂ) (P Q : Matrix (Fin 2) (Fin 2) ℂ) :
    (P * readout V (partialTraceLeft σ) Q).trace = (1 / 2 : ℂ) * ∑ r,
      ((P ⊗ₖ (1 : Matrix c c ℂ)) * (V * ((Q * pauliBasis r) ⊗ₖ (1 : Matrix c c ℂ)) * σ *
        (pauliBasis r ⊗ₖ (1 : Matrix c c ℂ))ᴴ * Vᴴ)).trace := by
  have h : Q ⊗ₖ partialTraceLeft σ = (Q ⊗ₖ (1 : Matrix c c ℂ)) *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ partialTraceLeft σ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [readout, trace_mul_partialTraceRight, h, twirl]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.trace_sum]
  refine congrArg ((1 / 2 : ℂ) * ·) (Finset.sum_congr rfl fun r _ => ?_)
  have h1 : (Q * pauliBasis r) ⊗ₖ (1 : Matrix c c ℂ) =
      (Q ⊗ₖ (1 : Matrix c c ℂ)) * (pauliBasis r ⊗ₖ (1 : Matrix c c ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [h1]
  simp only [Matrix.mul_assoc]

/-- For `V = 1` the channel is the identity. -/
lemma readout_one {S : Matrix c c ℂ} (hS : S.trace = 1) (τ : Matrix (Fin 2) (Fin 2) ℂ) :
    readout 1 S τ = τ := by
  ext i j
  simp only [readout, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, partialTraceRight,
    Matrix.kronecker_apply, ← Finset.mul_sum]
  change τ i j * S.trace = τ i j
  rw [hS, mul_one]

/-- The bound `‖[V, Q ⊗ 1] B‖₂ ≤ ε`: the matrix `Q` on the first factor commutes with `V` up to an
error `ε`, measured in the state `B Bᴴ`. -/
def AlmostCommutes (V B : Matrix (Fin 2 × c) (Fin 2 × c) ℂ) (ε : ℝ)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  hs ((V * (Q ⊗ₖ (1 : Matrix c c ℂ)) - (Q ⊗ₖ (1 : Matrix c c ℂ)) * V) * B) ≤ ε

lemma AlmostCommutes.neg {V B : Matrix (Fin 2 × c) (Fin 2 × c) ℂ} {ε : ℝ}
    {Q : Matrix (Fin 2) (Fin 2) ℂ} (h : AlmostCommutes V B ε Q) : AlmostCommutes V B ε (-Q) := by
  have h1 : (-Q) ⊗ₖ (1 : Matrix c c ℂ) = -(Q ⊗ₖ (1 : Matrix c c ℂ)) := by
    ext; simp
  have h2 : (V * (-Q) ⊗ₖ (1 : Matrix c c ℂ) - (-Q) ⊗ₖ (1 : Matrix c c ℂ) * V) * B =
      -((V * (Q ⊗ₖ (1 : Matrix c c ℂ)) - (Q ⊗ₖ (1 : Matrix c c ℂ)) * V) * B) := by
    rw [h1]
    noncomm_ring
  rw [AlmostCommutes, h2, hs_neg]
  exact h

/-- One term of the twirled matrix element: moving `V` through a product of Pauli matrices costs at
most `2 ε`. -/
lemma norm_term_le {V B : Matrix (Fin 2 × c) (Fin 2 × c) ℂ} {ε : ℝ} (hV : Vᴴ * V = 1)
    (hV' : V * Vᴴ = 1) (hB : hs B = 1) {P Q R : Matrix (Fin 2) (Fin 2) ℂ} (hP : Pᴴ * P = 1)
    (hR : Rᴴ * R = 1) (hQ : AlmostCommutes V B ε Q) (hPQ : AlmostCommutes V B ε (P * Q)) :
    ‖((P ⊗ₖ (1 : Matrix c c ℂ)) * (V * (Q ⊗ₖ (1 : Matrix c c ℂ)) * (B * Bᴴ) *
        (R ⊗ₖ (1 : Matrix c c ℂ))ᴴ * Vᴴ)).trace -
      ((P ⊗ₖ (1 : Matrix c c ℂ)) * (1 * (Q ⊗ₖ (1 : Matrix c c ℂ)) * (B * Bᴴ) *
        (R ⊗ₖ (1 : Matrix c c ℂ))ᴴ * 1ᴴ)).trace‖ ≤ 2 * ε := by
  set P' := P ⊗ₖ (1 : Matrix c c ℂ) with hP'
  set Q' := Q ⊗ₖ (1 : Matrix c c ℂ) with hQ'
  set R' := R ⊗ₖ (1 : Matrix c c ℂ) with hR'
  have hPQ' : (P * Q) ⊗ₖ (1 : Matrix c c ℂ) = P' * Q' := by
    rw [hP', hQ', ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hP1 : P'ᴴ * P' = 1 := by
    rw [hP', Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hP,
      Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_kronecker_one]
  have hR1 : R'ᴴ * R' = 1 := by
    rw [hR', Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hR,
      Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_kronecker_one]
  rw [AlmostCommutes, hPQ'] at hPQ
  rw [AlmostCommutes] at hQ
  have h1 : (P' * (V * Q' * (B * Bᴴ) * R'ᴴ * Vᴴ)).trace -
      (P' * (1 * Q' * (B * Bᴴ) * R'ᴴ * 1ᴴ)).trace =
      ((Vᴴ * (P' * ((V * Q' - Q' * V) * B) - (V * (P' * Q') - P' * Q' * V) * B)) *
        (Bᴴ * R'ᴴ)).trace := by
    have h3 : Vᴴ * (P' * ((V * Q' - Q' * V) * B) - (V * (P' * Q') - P' * Q' * V) * B) =
        Vᴴ * P' * V * Q' * B - P' * Q' * B := by
      have h5 : Vᴴ * (P' * ((V * Q' - Q' * V) * B) - (V * (P' * Q') - P' * Q' * V) * B) =
          Vᴴ * P' * V * Q' * B - (Vᴴ * V) * P' * Q' * B := by noncomm_ring
      rw [h5, hV, Matrix.one_mul]
    have h4 : (P' * (V * Q' * (B * Bᴴ) * R'ᴴ * Vᴴ)).trace =
        (Vᴴ * P' * V * Q' * B * (Bᴴ * R'ᴴ)).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [h3, Matrix.sub_mul, Matrix.trace_sub, h4]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one, Matrix.mul_assoc]
  have h2 : hs (Bᴴ * R'ᴴ) = 1 := by
    rw [hs_mul_coisometry (by simpa using hR1), hs_conjTranspose, hB]
  rw [h1]
  refine (HilbertSchmidt.norm_trace_mul_le _ _).trans ?_
  rw [h2, mul_one, hs_isometry_mul (by simpa using hV')]
  refine (hs_sub_le _ _).trans ?_
  rw [hs_isometry_mul hP1]
  linarith

/-- The Pauli transfer matrix of the channel `N(τ) = Tr_C [V (τ ⊗ Tr_A (B Bᴴ)) Vᴴ]` is close to that
of the identity. -/
lemma norm_transfer_sub_le {V B : Matrix (Fin 2 × c) (Fin 2 × c) ℂ} {ε : ℝ} (hV : Vᴴ * V = 1)
    (hV' : V * Vᴴ = 1) (hB : (B * Bᴴ).trace = 1)
    (h : ∀ a, AlmostCommutes V B ε (pauliBasis a)) (a b : Fin 4) :
    ‖((pauliBasis a)ᴴ * (readout V (partialTraceLeft (B * Bᴴ)) (pauliBasis b) -
      pauliBasis b)).trace‖ ≤ 4 * ε := by
  have hmul : ∀ a b, AlmostCommutes V B ε (pauliBasis a * pauliBasis b) := by
    intro a b
    obtain ⟨d, hd | hd⟩ := pauliBasis_mul a b
    · rw [hd]; exact h d
    · rw [hd]; exact (h d).neg
  have hmul' : ∀ a b r, AlmostCommutes V B ε ((pauliBasis a)ᴴ * (pauliBasis b * pauliBasis r)) := by
    intro a b r
    obtain ⟨d, hd | hd⟩ := pauliBasis_mul b r <;>
      obtain ⟨e, he | he⟩ := pauliBasis_conjTranspose a <;> rw [hd, he]
    · exact hmul e d
    · rw [Matrix.neg_mul]; exact (hmul e d).neg
    · rw [Matrix.mul_neg]; exact (hmul e d).neg
    · rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]; exact hmul e d
  have hS : (partialTraceLeft (B * Bᴴ)).trace = 1 := by rw [trace_partialTraceLeft, hB]
  have hB1 : hs B = 1 := by
    have h1 := hs_sq_eq_trace B
    rw [Matrix.trace_mul_comm, hB, Complex.one_re] at h1
    exact (pow_eq_one_iff_of_nonneg (hs_nonneg _) two_ne_zero).1 h1
  rw [Matrix.mul_sub, Matrix.trace_sub]
  conv_lhs => arg 1; arg 2; rw [← readout_one hS (pauliBasis b)]
  rw [trace_mul_readout, trace_mul_readout, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
  have h1 : ‖∑ r, (((pauliBasis a)ᴴ ⊗ₖ (1 : Matrix c c ℂ) *
        (V * (pauliBasis b * pauliBasis r) ⊗ₖ (1 : Matrix c c ℂ) * (B * Bᴴ) *
          (pauliBasis r ⊗ₖ (1 : Matrix c c ℂ))ᴴ * Vᴴ)).trace -
      ((pauliBasis a)ᴴ ⊗ₖ (1 : Matrix c c ℂ) *
        (1 * (pauliBasis b * pauliBasis r) ⊗ₖ (1 : Matrix c c ℂ) * (B * Bᴴ) *
          (pauliBasis r ⊗ₖ (1 : Matrix c c ℂ))ᴴ * 1ᴴ)).trace)‖ ≤ ∑ _r : Fin 4, 2 * ε := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    refine norm_term_le hV hV' hB1 ?_ (pauliBasis_unitary r) (hmul b r) (hmul' a b r)
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.1 (pauliBasis_unitary a)
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  push_cast at h1
  linarith

end SharedBath.PauliTransfer
