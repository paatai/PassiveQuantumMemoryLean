import SharedBath.DepolarizationNorm
import SharedBath.Main

/-!
# The four branches erase the encoded qubit

Let `W : ℂ² ⊗ ℂ^G → ℂⁿ` be a unitary in which the matrices `X` and `Z` act as the Pauli matrices of
the first factor (`QubitFrame`), and let `F` be the corresponding identification of `ℂⁿ ⊗ ℂ^b` with
`ℂ² ⊗ (ℂ^G ⊗ ℂ^b)`. The operators on the first factor are `lift W τ = W (τ ⊗ 1) Wᴴ`.

* If `A` commutes with `X` and `Z`, then the write replaces the state `A ⊗ B` by
  `F (τ ⊗ Tr_A (Fᴴ (A ⊗ B) F)) Fᴴ = 2 (lift W τ * A) ⊗ B` (`write_kronecker`).
* The Pauli twirl over the four branch operators `X ^ b.1 * Z ^ b.2` maps `lift W τ` to
  `2 Tr(τ) 1` (`sum_branch_lift`).
* Let `P` be a projection and `ρ` a matrix, both commuting with `X` and `Z` and with each other.
  Suppose that for each of four initial states of the bath the evolution `U` applies a different
  branch operator to the spins, on the range of `P`. Then the four final states of the spins add up
  to `4 Tr(τ) ρ P` (`sum_swapEvolveKeep_branch`). This depends on `τ` only through its trace.
-/

noncomputable section

namespace SharedBath.DepolarizationTwirl

open scoped Kronecker Matrix

variable {n G b : Type} [Fintype n] [DecidableEq n] [Fintype G] [DecidableEq G] [Fintype b]
  [DecidableEq b]

/-! ## Operators on the encoded qubit -/

/-- The unitary `W : ℂ² ⊗ ℂ^G → ℂⁿ` turns `X` and `Z` into the Pauli matrices of the first
factor. -/
structure QubitFrame (W : Matrix n (Fin 2 × G) ℂ) (X Z : Matrix n n ℂ) : Prop where
  isometry : Wᴴ * W = 1
  coisometry : W * Wᴴ = 1
  X_eq : Wᴴ * X * W = pauliX ⊗ₖ (1 : Matrix G G ℂ)
  Z_eq : Wᴴ * Z * W = pauliZ ⊗ₖ (1 : Matrix G G ℂ)

/-- The operator `W (τ ⊗ 1) Wᴴ`, which acts as `τ` on the encoded qubit. -/
def lift (W : Matrix n (Fin 2 × G) ℂ) (τ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix n n ℂ :=
  W * (τ ⊗ₖ (1 : Matrix G G ℂ)) * Wᴴ

/-- The branch operator `X ^ b.1 * Z ^ b.2`. -/
def branch {m : Type} [Fintype m] [DecidableEq m] (X Z : Matrix m m ℂ) (b : Bool × Bool) :
    Matrix m m ℂ :=
  (if b.1 then X else 1) * (if b.2 then Z else 1)

omit [DecidableEq n] in
/-- The map `lift W` is multiplicative, if `W` is an isometry. -/
lemma lift_mul {W : Matrix n (Fin 2 × G) ℂ} (hW : Wᴴ * W = 1) (σ τ : Matrix (Fin 2) (Fin 2) ℂ) :
    lift W σ * lift W τ = lift W (σ * τ) := by
  have h : lift W σ * lift W τ =
      W * (σ ⊗ₖ (1 : Matrix G G ℂ)) * (Wᴴ * W) * (τ ⊗ₖ (1 : Matrix G G ℂ)) * Wᴴ := by
    simp only [lift, Matrix.mul_assoc]
  rw [h, hW, Matrix.mul_one, Matrix.mul_assoc W, ← Matrix.mul_kronecker_mul, Matrix.mul_one, lift]

omit [Fintype n] [DecidableEq n] in
/-- The map `lift W` respects adjoints. -/
lemma lift_conjTranspose (W : Matrix n (Fin 2 × G) ℂ) (τ : Matrix (Fin 2) (Fin 2) ℂ) :
    (lift W τ)ᴴ = lift W τᴴ := by
  simp only [lift, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]

omit [Fintype n] in
/-- The map `lift W` maps the identity to the identity, if `W` is a coisometry. -/
lemma lift_one {W : Matrix n (Fin 2 × G) ℂ} (hW : W * Wᴴ = 1) : lift W 1 = 1 := by
  rw [lift, Matrix.one_kronecker_one, Matrix.mul_one, hW]

omit [Fintype n] [DecidableEq n] in
/-- The map `lift W` is homogeneous. -/
lemma lift_smul (W : Matrix n (Fin 2 × G) ℂ) (z : ℂ) (τ : Matrix (Fin 2) (Fin 2) ℂ) :
    lift W (z • τ) = z • lift W τ := by
  rw [lift, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, lift]

omit [Fintype n] [DecidableEq n] in
/-- The map `lift W` commutes with finite sums. -/
lemma lift_sum {ι : Type} (W : Matrix n (Fin 2 × G) ℂ) (s : Finset ι)
    (τ : ι → Matrix (Fin 2) (Fin 2) ℂ) : lift W (∑ i ∈ s, τ i) = ∑ i ∈ s, lift W (τ i) := by
  have h : (∑ i ∈ s, τ i) ⊗ₖ (1 : Matrix G G ℂ) = ∑ i ∈ s, τ i ⊗ₖ (1 : Matrix G G ℂ) := by
    ext i j
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  simp only [lift, h, Matrix.mul_sum, Matrix.sum_mul]

/-- An operator that acts as `τ` on the first factor is `lift W τ`. -/
lemma eq_lift {W : Matrix n (Fin 2 × G) ℂ} (hW : W * Wᴴ = 1) {A : Matrix n n ℂ}
    {τ : Matrix (Fin 2) (Fin 2) ℂ} (h : Wᴴ * A * W = τ ⊗ₖ (1 : Matrix G G ℂ)) : A = lift W τ := by
  have h1 : W * (Wᴴ * A * W) * Wᴴ = (W * Wᴴ) * A * (W * Wᴴ) := by
    simp only [Matrix.mul_assoc]
  rw [lift, ← h, h1, hW, Matrix.one_mul, Matrix.mul_one]

/-- The Pauli twirl on a qubit: the four conjugates of `τ` by the branch operators add up to
`2 Tr(τ) 1`. -/
lemma sum_branch_pauli (τ : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ d, branch pauliX pauliZ d * τ * (branch pauliX pauliZ d)ᴴ = (2 * τ.trace) • 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, branch]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Matrix.smul_apply, Matrix.trace_fin_two]
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliZ, Matrix.one_apply] <;> ring

namespace QubitFrame

variable {W : Matrix n (Fin 2 × G) ℂ} {X Z : Matrix n n ℂ}

/-- The branch operators act on the encoded qubit as the branch operators of the Pauli matrices. -/
lemma branch_eq (h : QubitFrame W X Z) (d : Bool × Bool) :
    branch X Z d = lift W (branch pauliX pauliZ d) := by
  rw [branch, branch, ← lift_mul h.isometry]
  congr 1
  · split_ifs
    · exact eq_lift h.coisometry h.X_eq
    · exact (lift_one h.coisometry).symm
  · split_ifs
    · exact eq_lift h.coisometry h.Z_eq
    · exact (lift_one h.coisometry).symm

/-- The Pauli twirl on the encoded qubit: the four conjugates of `lift W τ` by the branch operators
add up to `2 Tr(τ) 1`. -/
lemma sum_branch_lift (h : QubitFrame W X Z) (τ : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ d, branch X Z d * lift W τ * (branch X Z d)ᴴ = (2 * τ.trace) • 1 := by
  have h1 : ∀ d, branch X Z d * lift W τ * (branch X Z d)ᴴ =
      lift W (branch pauliX pauliZ d * τ * (branch pauliX pauliZ d)ᴴ) := by
    intro d
    rw [h.branch_eq, lift_conjTranspose, lift_mul h.isometry, lift_mul h.isometry]
  rw [Finset.sum_congr rfl fun d _ => h1 d, ← lift_sum, sum_branch_pauli, lift_smul,
    lift_one h.coisometry]

/-- An operator that commutes with `X` and `Z` acts on the second factor only. -/
lemma exists_eq (h : QubitFrame W X Z) {A : Matrix n n ℂ} (hX : A * X = X * A)
    (hZ : A * Z = Z * A) :
    ∃ a : Matrix G G ℂ, Wᴴ * A * W = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ a := by
  apply AnticommutingPair.exists_eq_one_kronecker
  · rw [← h.Z_eq]
    exact AnticommutingPair.conj_mul_conj_comm h.coisometry hZ
  · rw [← h.X_eq]
    exact AnticommutingPair.conj_mul_conj_comm h.coisometry hX

/-- An operator that commutes with `X` and `Z` commutes with all operators on the encoded qubit. -/
lemma mul_lift_comm (h : QubitFrame W X Z) {A : Matrix n n ℂ} (hX : A * X = X * A)
    (hZ : A * Z = Z * A) (τ : Matrix (Fin 2) (Fin 2) ℂ) : A * lift W τ = lift W τ * A := by
  obtain ⟨a, ha⟩ := h.exists_eq hX hZ
  have h1 : A * lift W τ = W * ((Wᴴ * A * W) * (τ ⊗ₖ (1 : Matrix G G ℂ))) * Wᴴ := by
    have h2 : W * ((Wᴴ * A * W) * (τ ⊗ₖ (1 : Matrix G G ℂ))) * Wᴴ =
        (W * Wᴴ) * A * (W * (τ ⊗ₖ (1 : Matrix G G ℂ)) * Wᴴ) := by
      simp only [Matrix.mul_assoc]
    rw [h2, h.coisometry, Matrix.one_mul, lift]
  have h3 : lift W τ * A = W * ((τ ⊗ₖ (1 : Matrix G G ℂ)) * (Wᴴ * A * W)) * Wᴴ := by
    have h4 : W * ((τ ⊗ₖ (1 : Matrix G G ℂ)) * (Wᴴ * A * W)) * Wᴴ =
        (W * (τ ⊗ₖ (1 : Matrix G G ℂ)) * Wᴴ) * A * (W * Wᴴ) := by
      simp only [Matrix.mul_assoc]
    rw [h4, h.coisometry, Matrix.mul_one, lift]
  rw [h1, h3, ha, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

end QubitFrame

/-! ## The write -/

omit [DecidableEq n] [Fintype G] [DecidableEq G] in
/-- A product operator on `ℂⁿ ⊗ ℂ^b`, transported to `ℂ² ⊗ (ℂ^G ⊗ ℂ^b)`. -/
lemma assocFrame_conj_kronecker (W : Matrix n (Fin 2 × G) ℂ) (A : Matrix n n ℂ)
    (B : Matrix b b ℂ) :
    (assocFrame b W)ᴴ * (A ⊗ₖ B) * assocFrame b W = ((Wᴴ * A * W) ⊗ₖ B).submatrix
      (Equiv.prodAssoc (Fin 2) G b).symm (Equiv.prodAssoc (Fin 2) G b).symm := by
  have h1 : A ⊗ₖ B = (A ⊗ₖ B).submatrix id id := rfl
  rw [assocFrame, Matrix.conjTranspose_submatrix, h1,
    ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

omit [Fintype n] [DecidableEq n] [DecidableEq G] in
/-- A product operator on `(ℂ² ⊗ ℂ^G) ⊗ ℂ^b`, transported to `ℂⁿ ⊗ ℂ^b`. -/
lemma assocFrame_mul_submatrix_mul (W : Matrix n (Fin 2 × G) ℂ)
    (C : Matrix (Fin 2 × G) (Fin 2 × G) ℂ) (B : Matrix b b ℂ) :
    assocFrame b W * (C ⊗ₖ B).submatrix (Equiv.prodAssoc (Fin 2) G b).symm
      (Equiv.prodAssoc (Fin 2) G b).symm * (assocFrame b W)ᴴ = (W * C * Wᴴ) ⊗ₖ B := by
  rw [assocFrame, Matrix.conjTranspose_submatrix,
    ← Matrix.submatrix_mul _ _ _ _ _ (Equiv.bijective _),
    ← Matrix.submatrix_mul _ _ _ _ _ (Equiv.bijective _), Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]
  rfl

/-- The state after the write, for a product state whose first factor commutes with `X` and `Z`. -/
lemma write_kronecker {W : Matrix n (Fin 2 × G) ℂ} {X Z : Matrix n n ℂ} (h : QubitFrame W X Z)
    {A : Matrix n n ℂ} (hX : A * X = X * A) (hZ : A * Z = Z * A) (B : Matrix b b ℂ)
    (τ : Matrix (Fin 2) (Fin 2) ℂ) :
    assocFrame b W * (τ ⊗ₖ partialTraceLeft
      ((assocFrame b W)ᴴ * (A ⊗ₖ B) * assocFrame b W)) * (assocFrame b W)ᴴ =
        (2 : ℂ) • ((lift W τ * A) ⊗ₖ B) := by
  obtain ⟨a, ha⟩ := h.exists_eq hX hZ
  have h1 : τ ⊗ₖ partialTraceLeft (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ a ⊗ₖ B).submatrix
      (Equiv.prodAssoc (Fin 2) G b).symm (Equiv.prodAssoc (Fin 2) G b).symm) =
        (2 : ℂ) • (τ ⊗ₖ a ⊗ₖ B).submatrix
          (Equiv.prodAssoc (Fin 2) G b).symm (Equiv.prodAssoc (Fin 2) G b).symm := by
    ext ⟨i, g, y⟩ ⟨j, g', y'⟩
    simp only [Matrix.kronecker_apply, partialTraceLeft, Matrix.submatrix_apply, Matrix.smul_apply,
      Equiv.prodAssoc_symm_apply, Matrix.one_apply_eq, Fin.sum_univ_two, smul_eq_mul]
    ring
  have h2 : W * (τ ⊗ₖ a) * Wᴴ = lift W τ * A := by
    have h3 : W * ((τ ⊗ₖ (1 : Matrix G G ℂ)) * (Wᴴ * A * W)) * Wᴴ =
        (W * (τ ⊗ₖ (1 : Matrix G G ℂ)) * Wᴴ) * A * (W * Wᴴ) := by
      simp only [Matrix.mul_assoc]
    rw [ha, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, h.coisometry,
      Matrix.mul_one] at h3
    exact h3
  rw [assocFrame_conj_kronecker, ha, h1, Matrix.mul_smul, Matrix.smul_mul,
    assocFrame_mul_submatrix_mul, h2]

/-! ## The branches -/

omit [Fintype n] [DecidableEq n] [DecidableEq b] in
/-- The partial trace of a multiple of a matrix. -/
lemma partialTraceRight_smul (z : ℂ) (M : Matrix (n × b) (n × b) ℂ) :
    partialTraceRight (z • M) = z • partialTraceRight M := by
  ext i j
  simp [partialTraceRight, Finset.mul_sum]

omit [DecidableEq n] in
/-- If the evolution `U` applies the operator `B` to the spins, on the range of the projection `P`
and for the initial state `i` of the bath, then the state `P Y P ⊗ |i⟩⟨i|` evolves to a state with
the marginal `(B P) Y (B P)ᴴ` on the spins. -/
lemma partialTraceRight_evolve {U : Matrix (n × b) (n × b) ℂ} {P B : Matrix n n ℂ}
    (hP : P.IsHermitian) {i y : b} {θ : ℂ} (hθ : ‖θ‖ = 1)
    (hU : U * (P ⊗ₖ Matrix.single i i (1 : ℂ)) = θ • ((B * P) ⊗ₖ Matrix.single y i (1 : ℂ)))
    (Y : Matrix n n ℂ) :
    partialTraceRight (U * ((P * Y * P) ⊗ₖ Matrix.single i i (1 : ℂ)) * Uᴴ) =
      (B * P) * Y * (B * P)ᴴ := by
  have h1 : (P * Y * P) ⊗ₖ Matrix.single i i (1 : ℂ) = (P ⊗ₖ Matrix.single i i (1 : ℂ)) *
      (Y ⊗ₖ (1 : Matrix b b ℂ)) * (P ⊗ₖ Matrix.single i i (1 : ℂ))ᴴ := by
    rw [Matrix.conjTranspose_kronecker, hP.eq, Matrix.conjTranspose_single, star_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.single_mul_single_same, mul_one]
  have h2 : U * ((P * Y * P) ⊗ₖ Matrix.single i i (1 : ℂ)) * Uᴴ =
      (U * (P ⊗ₖ Matrix.single i i (1 : ℂ))) * (Y ⊗ₖ (1 : Matrix b b ℂ)) *
        (U * (P ⊗ₖ Matrix.single i i (1 : ℂ)))ᴴ := by
    rw [h1, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have h3 : θ * star θ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ]
    norm_num
  rw [h2, hU, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, h3, one_smul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_single, star_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.single_mul_single_same, mul_one]
  ext k l
  simp [partialTraceRight, Matrix.single_apply]

/-- If the operators `Xb` and `Zb` agree with `X` and `Z` on the range of the projection `P`, up to
phases, then so do the branch operators. -/
lemma branch_mul_projection {X Z Xb Zb P : Matrix n n ℂ} (hZP : Z * P = P * Z) {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hX : Xb * P = u • (X * P)) (hZ : Zb * P = v • (Z * P))
    (d : Bool × Bool) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ branch Xb Zb d * P = z • (branch X Z d * P) := by
  obtain ⟨d₁, d₂⟩ := d
  cases d₁ <;> cases d₂
  · exact ⟨1, norm_one, by simp [branch]⟩
  · exact ⟨v, hv, by simpa [branch] using hZ⟩
  · exact ⟨u, hu, by simpa [branch] using hX⟩
  · refine ⟨v * u, by rw [norm_mul, hu, hv, one_mul], ?_⟩
    have h1 : Xb * Zb * P = (v * u) • (X * Z * P) := by
      rw [Matrix.mul_assoc, hZ, hZP, Matrix.mul_smul, ← Matrix.mul_assoc, hX, Matrix.smul_mul,
        smul_smul, Matrix.mul_assoc X, ← hZP, Matrix.mul_assoc X]
    simpa [branch] using h1

/-- The four branches together replace the state of the encoded qubit by the maximally mixed state,
on the range of a projection `P` on which the evolution applies the four branch operators. -/
theorem sum_swapEvolveKeep_branch {W : Matrix n (Fin 2 × G) ℂ} {X Z : Matrix n n ℂ}
    (h : QubitFrame W X Z) {U : Matrix (n × b) (n × b) ℂ} {ρ P Xb Zb : Matrix n n ℂ}
    (hP : P.IsHermitian) (hPP : P * P = P) (hρP : ρ * P = P * ρ) (hρX : ρ * X = X * ρ)
    (hρZ : ρ * Z = Z * ρ) (hPX : P * X = X * P) (hPZ : P * Z = Z * P) {u v : ℂ} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hXb : Xb * P = u • (X * P)) (hZb : Zb * P = v • (Z * P))
    (init : Bool × Bool → b)
    (hU : ∀ d, ∃ (θ : ℂ) (y : b), ‖θ‖ = 1 ∧
      U * (P ⊗ₖ Matrix.single (init d) (init d) (1 : ℂ)) =
        θ • ((branch Xb Zb d * P) ⊗ₖ Matrix.single y (init d) (1 : ℂ)))
    (τ : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ d, swapEvolveKeep (assocFrame b W) U
      ((ρ * P) ⊗ₖ Matrix.single (init d) (init d) (1 : ℂ)) τ = (4 * τ.trace) • (ρ * P) := by
  have hX : (ρ * P) * X = X * (ρ * P) := by
    rw [Matrix.mul_assoc, hPX, ← Matrix.mul_assoc, hρX, Matrix.mul_assoc]
  have hZ : (ρ * P) * Z = Z * (ρ * P) := by
    rw [Matrix.mul_assoc, hPZ, ← Matrix.mul_assoc, hρZ, Matrix.mul_assoc]
  have hT : lift W τ * (ρ * P) = P * (lift W τ * ρ) * P := by
    rw [← Matrix.mul_assoc P, h.mul_lift_comm hPX hPZ, Matrix.mul_assoc _ P ρ, ← hρP,
      Matrix.mul_assoc, Matrix.mul_assoc, hPP]
  have hterm : ∀ d, swapEvolveKeep (assocFrame b W) U
      ((ρ * P) ⊗ₖ Matrix.single (init d) (init d) (1 : ℂ)) τ =
        (2 : ℂ) • (branch X Z d * lift W τ * (branch X Z d)ᴴ * (ρ * P)) := by
    intro d
    obtain ⟨θ, y, hθ, hU⟩ := hU d
    obtain ⟨z, hz, hbr⟩ := branch_mul_projection hPZ.symm hu hv hXb hZb d
    have h3 : ∀ Y : Matrix n n ℂ, branch Xb Zb d * P * Y * (branch Xb Zb d * P)ᴴ =
        branch X Z d * P * Y * (branch X Z d * P)ᴴ := by
      intro Y
      have h5 : z * star z = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
        norm_num
      rw [hbr, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, h5, one_smul]
    have h4 : (ρ * P) * (branch X Z d)ᴴ = (branch X Z d)ᴴ * (ρ * P) := by
      rw [h.branch_eq, lift_conjTranspose, h.mul_lift_comm hX hZ]
    change partialTraceRight (U * (assocFrame b W * (τ ⊗ₖ partialTraceLeft _) *
      (assocFrame b W)ᴴ) * Uᴴ) = _
    rw [write_kronecker h hX hZ, Matrix.mul_smul, Matrix.smul_mul, partialTraceRight_smul, hT,
      partialTraceRight_evolve hP hθ hU, h3, Matrix.conjTranspose_mul, hP.eq]
    congr 1
    calc branch X Z d * P * (lift W τ * ρ) * (P * (branch X Z d)ᴴ)
        = branch X Z d * (P * (lift W τ * ρ) * P) * (branch X Z d)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = branch X Z d * lift W τ * ((ρ * P) * (branch X Z d)ᴴ) := by
          rw [← hT]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [h4]
          simp only [Matrix.mul_assoc]
  rw [Finset.sum_congr rfl fun d _ => hterm d, ← Finset.smul_sum, ← Finset.sum_mul,
    h.sum_branch_lift, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  congr 1
  ring

end SharedBath.DepolarizationTwirl
