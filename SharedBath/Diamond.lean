import SharedBath.Evolution
import SharedBath.PauliTransfer

/-!
# The diamond norm of the write, evolve, read channel

* `isLUB_diamondNorm`: the set in the definition of the diamond norm is nonempty and bounded, so the
  diamond norm is its least upper bound.
* `diamondNorm_swapEvolveRead_sub_id_le`: let `ρ` be a density matrix that commutes with the
  Hamiltonian `H`, and let `X`, `Z` be the operators that act as Pauli matrices on the qubit `A`. If
  `Tr ρ [H, P]ᴴ [H, P] ≤ δ²` for `P = X, Z, X Z`, then the channel
  `N_t(τ) = Tr_C [U_t (τ ⊗ Tr_A ρ) U_tᴴ]` satisfies `‖N_t - id‖_⋄ ≤ min 2 (32 |t| δ)`.

The bound by `2` holds since `N_t ⊗ id` does not increase the trace norm. For the bound by
`32 |t| δ`, the unitary `U_t = e^{-itH}` satisfies `Tr ρ [U_t, P]ᴴ [U_t, P] ≤ (|t| δ)²`, so the
Pauli transfer matrix of `N_t` is close to that of the identity.
-/

noncomputable section

namespace SharedBath

open scoped Kronecker Matrix ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace Diamond

open TraceNorm HilbertSchmidt Readout Evolution PauliTransfer

/-! ## Boundedness of the ampliations -/

/-- The ampliation in terms of the blocks of `X`: `(Φ ⊗ id)(X) = ∑ i j, Φ(E i j) ⊗ X i j`. -/
lemma ampliation_eq_sum {m : Type} (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix m m ℂ) (n : ℕ)
    (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    ampliation Φ n X = ∑ i, ∑ j,
      Φ (Matrix.single i j 1) ⊗ₖ X.submatrix (Prod.mk i) (Prod.mk j) := by
  ext ⟨k, p⟩ ⟨l, q⟩
  rw [ampliation_apply]
  have h : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      Φ M = ∑ i, ∑ j, M i j • Φ (Matrix.single i j (1 : ℂ)) := by
    intro M
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp only [map_sum, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kronecker_apply,
    Matrix.submatrix_apply, smul_eq_mul, mul_comm]

/-- The ampliations of a linear map are bounded in trace norm, with a bound that does not depend on
the dimension of the reference system. -/
lemma traceNorm_ampliation_le {m : Type} [Fintype m] [DecidableEq m]
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix m m ℂ) (n : ℕ)
    (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    traceNorm (ampliation Φ n X) ≤
      (∑ i, ∑ j, ∑ k, ∑ l, ‖Φ (Matrix.single i j 1) k l‖) * traceNorm X := by
  rw [ampliation_eq_sum, Finset.sum_mul]
  refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (traceNorm_kronecker_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact traceNorm_submatrix_le X (Prod.mk_right_injective i) (Prod.mk_right_injective j)

lemma nonempty_diamondSet {m : Type} [Fintype m] [DecidableEq m]
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix m m ℂ) :
    {r : ℝ | ∃ (n : ℕ) (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ),
      traceNorm X ≤ 1 ∧ r = traceNorm (ampliation Φ n X)}.Nonempty :=
  ⟨_, 0, 0, by simp [traceNorm_zero], rfl⟩

/-- To bound the diamond norm it is enough to bound all ampliations. -/
lemma diamondNorm_le {m : Type} [Fintype m] [DecidableEq m]
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix m m ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ),
      traceNorm (ampliation Φ n X) ≤ C * traceNorm X) : diamondNorm Φ ≤ C := by
  refine csSup_le (nonempty_diamondSet Φ) ?_
  rintro r ⟨n, X, hX, rfl⟩
  exact (h n X).trans (mul_le_of_le_one_right hC hX)

/-! ## Commutators of the time evolution with the logical operators -/

/-- If `ρ = B * B` commutes with `H` and `Tr ρ [H, P]ᴴ [H, P] ≤ δ²`, then the commutator of
`U_t = e^{-itH}` with `P` satisfies `‖[U_t, P] B‖₂ ≤ |t| δ`. The operators are transported to
`A ⊗ C` by the unitary `F`. -/
lemma almostCommutes_evolution {n c : Type} [Fintype n] [DecidableEq n] [Fintype c]
    [DecidableEq c] {F : Matrix n (Fin 2 × c) ℂ} (hF : F * Fᴴ = 1)
    {H ρ B : Matrix n n ℂ} (hH : H.IsHermitian) (hB : B.IsHermitian) (hBB : B * B = ρ)
    (hBH : B * H = H * B) {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) {P : Matrix n n ℂ}
    {Q : Matrix (Fin 2) (Fin 2) ℂ} (hPQ : Fᴴ * P * F = Q ⊗ₖ (1 : Matrix c c ℂ))
    (hP : (Matrix.trace (ρ * ((H * P - P * H)ᴴ * (H * P - P * H)))).re ≤ δ ^ 2) :
    AlmostCommutes (Fᴴ * evolution H t * F) (Fᴴ * B * F) (|t| * δ) Q := by
  set U := evolution H t with hU
  have hUB : B * U = U * B := mul_evolution_comm hBH t
  have h1 : (Fᴴ * U * F * (Fᴴ * P * F) - Fᴴ * P * F * (Fᴴ * U * F)) * (Fᴴ * B * F) =
      Fᴴ * (U * (P * B) - (P * B) * U) * F := by
    have h2 : (Fᴴ * U * F * (Fᴴ * P * F) - Fᴴ * P * F * (Fᴴ * U * F)) * (Fᴴ * B * F) =
        Fᴴ * U * (F * Fᴴ) * P * (F * Fᴴ) * B * F -
          Fᴴ * P * (F * Fᴴ) * U * (F * Fᴴ) * B * F := by
      simp only [Matrix.sub_mul, Matrix.mul_assoc]
    rw [h2, hF]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.one_mul, hUB]
  have h3 : H * (P * B) - (P * B) * H = (H * P - P * H) * B := by
    simp only [Matrix.sub_mul, Matrix.mul_assoc, hBH]
  rw [AlmostCommutes, ← hPQ, h1, hs_mul_coisometry hF,
    hs_isometry_mul (by simpa using hF)]
  refine (hs_commutator_evolution_le hH t _).trans
    (mul_le_mul_of_nonneg_left ?_ (abs_nonneg t))
  rw [trace_mul_conjTranspose_mul_self hB hBB] at hP
  rw [h3]
  exact le_of_sq_le_sq hP hδ

end Diamond

open TraceNorm HilbertSchmidt Readout Evolution PauliTransfer Diamond

/-- The diamond norm is the least upper bound of the numbers `‖(Φ ⊗ id_n)(X)‖₁` with
`‖X‖₁ ≤ 1`. -/
theorem isLUB_diamondNorm {m : Type} [Fintype m] [DecidableEq m]
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix m m ℂ) :
    IsLUB {r : ℝ | ∃ (n : ℕ) (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ),
      traceNorm X ≤ 1 ∧ r = traceNorm (ampliation Φ n X)} (diamondNorm Φ) := by
  refine isLUB_csSup (nonempty_diamondSet Φ)
    ⟨∑ i, ∑ j, ∑ k, ∑ l, ‖Φ (Matrix.single i j 1) k l‖, ?_⟩
  rintro r ⟨n, X, hX, rfl⟩
  exact (traceNorm_ampliation_le Φ n X).trans (mul_le_of_le_one_right (by positivity) hX)

/-- If the logical operators `X`, `Z`, `X Z` almost commute with the Hamiltonian in the state `ρ`,
then the write, evolve, read channel is close to the identity in diamond norm. -/
theorem diamondNorm_swapEvolveRead_sub_id_le {n c : Type} [Fintype n] [DecidableEq n]
    [Fintype c] [DecidableEq c] {F : Matrix n (Fin 2 × c) ℂ} (hF : Fᴴ * F = 1) (hF' : F * Fᴴ = 1)
    {X Z H ρ : Matrix n n ℂ} (hX : Fᴴ * X * F = pauliX ⊗ₖ (1 : Matrix c c ℂ))
    (hZ : Fᴴ * Z * F = pauliZ ⊗ₖ (1 : Matrix c c ℂ)) (hH : H.IsHermitian) (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) (hρH : ρ * H = H * ρ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hXδ : (Matrix.trace (ρ * ((H * X - X * H)ᴴ * (H * X - X * H)))).re ≤ δ ^ 2)
    (hZδ : (Matrix.trace (ρ * ((H * Z - Z * H)ᴴ * (H * Z - Z * H)))).re ≤ δ ^ 2)
    (hXZδ : (Matrix.trace (ρ * ((H * (X * Z) - (X * Z) * H)ᴴ *
      (H * (X * Z) - (X * Z) * H)))).re ≤ δ ^ 2) (t : ℝ) :
    diamondNorm (swapEvolveRead F (evolution H t) ρ - LinearMap.id) ≤ min 2 (32 * |t| * δ) := by
  obtain ⟨B, hB, hBB, hBcomm⟩ := exists_sqrt hρ
  have hBH := hBcomm H hρH
  have hUU := evolution_conjTranspose_mul hH t
  set U := evolution H t with hU
  set V := Fᴴ * U * F with hVdef
  set B' := Fᴴ * B * F with hB'def
  have hV : Vᴴ * V = 1 := by
    have h1 : Vᴴ * V = Fᴴ * (Uᴴ * (F * Fᴴ) * U) * F := by
      simp only [hVdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    rw [h1, hF', Matrix.mul_one, hUU, Matrix.mul_one, hF]
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.1 hV
  have hσ : B' * B'ᴴ = Fᴴ * ρ * F := by
    have h1 : B' * B'ᴴ = Fᴴ * (B * (F * Fᴴ) * Bᴴ) * F := by
      simp only [hB'def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    rw [h1, hF', Matrix.mul_one, hB.eq, hBB]
  have hσ1 : (Fᴴ * ρ * F).trace = 1 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hF', Matrix.one_mul, hρ1]
  have hXZ : Fᴴ * (X * Z) * F = (pauliX * pauliZ) ⊗ₖ (1 : Matrix c c ℂ) := by
    have h1 : Fᴴ * (X * Z) * F = Fᴴ * X * (F * Fᴴ) * Z * F := by
      rw [hF', Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    have h2 : Fᴴ * X * (F * Fᴴ) * Z * F = (Fᴴ * X * F) * (Fᴴ * Z * F) := by
      simp only [Matrix.mul_assoc]
    rw [h1, h2, hX, hZ, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hall : ∀ a, AlmostCommutes V B' (|t| * δ) (pauliBasis a) := by
    intro a
    fin_cases a
    · refine almostCommutes_evolution hF' hH hB hBB hBH hδ t (P := 1) ?_ ?_
      · simp [pauliBasis, hF]
      · simpa using sq_nonneg δ
    · exact almostCommutes_evolution hF' hH hB hBB hBH hδ t hX hXδ
    · exact almostCommutes_evolution hF' hH hB hBB hBH hδ t hZ hZδ
    · exact almostCommutes_evolution hF' hH hB hBB hBH hδ t hXZ hXZδ
  have hΦ : ∀ τ, swapEvolveRead F U ρ τ = readout V (partialTraceLeft (B' * B'ᴴ)) τ := by
    intro τ
    rw [hσ]
    rfl
  refine le_min ?_ ?_
  · refine diamondNorm_le zero_le_two fun m Y => traceNorm_ampliation_sub_id_le_two
      (traceNorm_ampliation_readout_le hV ?_ ?_ hΦ Y)
    · rw [hσ]
      exact posSemidef_partialTraceLeft (hρ.conjTranspose_mul_mul_same F)
    · rw [trace_partialTraceLeft, hσ, hσ1]
  · refine diamondNorm_le (by positivity) fun m Y => ?_
    rw [mul_assoc 32]
    refine traceNorm_ampliation_le_of_transfer (by positivity) (fun a b => ?_) Y
    rw [LinearMap.sub_apply, hΦ, LinearMap.id_apply]
    exact norm_transfer_sub_le hV hV' (by rw [hσ, hσ1]) hall a b

end SharedBath
