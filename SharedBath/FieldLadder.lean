import SharedBath.FieldWordNorms

/-!
# Ladder operators and one heat kernel

Let `H` be the Hamiltonian of `M.withFields F u` and let `b = 1 ⊗ F.b s` be the lowering operator of
the mode `s`. The commutator of `b` with `H` is `ω • b + G`, where `ω = F.ω s` and
`G = ∑ j, u j s • (W j ⊗ κ)` contains the terms `W j = M.V (inr j)` that couple to the fields and
the diagonal commutator `κ` of `b` with its adjoint (`lower_mul_H`).

For a short time `ε` this gives
`b * exp (-ε H) = exp (-ε ω) • exp (-ε H) * b - ε • G * exp (-ε H) + R * exp (-ε H)`
with a remainder `‖R‖ = o(ε)` (`eventually_mul_exp_eq`). The operator `b` relabels the levels in a
block diagonal matrix (`lower_mul_blockDiagonal`). Together we obtain the rule for the exchange of
`b` with the operator of a slot (`lower_mul_op`).

The trace is cyclic. Hence a ladder operator next to a block diagonal matrix can be moved to the
other end of a product (`trace_mul_lower_mul`, `trace_raise_mul_mul`).
-/

noncomputable section

namespace SharedBath.FieldLadder

open scoped Matrix Kronecker Matrix.Norms.L2Operator Topology
open Filter

section Modes

variable {n r O : Type} [Fintype n] [DecidableEq n] [Fintype O] [DecidableEq O]

/-- A lowering operator relabels the levels in a block diagonal matrix. -/
theorem lower_mul_blockDiagonal (F : ModeSystem r O) (s : r) (L : O → Matrix n n ℂ) :
    ((1 : Matrix n n ℂ) ⊗ₖ F.b s) * Matrix.blockDiagonal L =
      Matrix.blockDiagonal (L ∘ F.up s) * ((1 : Matrix n n ℂ) ⊗ₖ F.b s) := by
  ext ⟨i, ν⟩ ⟨j, ν'⟩
  have h := congrFun (congrFun (F.b_mul_diagonal s fun ν => L ν i j) ν) ν'
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply,
    Matrix.one_apply] using h

/-- A raising operator relabels the levels in a block diagonal matrix. -/
theorem blockDiagonal_mul_raise (F : ModeSystem r O) (s : r) (L : O → Matrix n n ℂ) :
    Matrix.blockDiagonal L * ((1 : Matrix n n ℂ) ⊗ₖ (F.b s)ᴴ) =
      ((1 : Matrix n n ℂ) ⊗ₖ (F.b s)ᴴ) * Matrix.blockDiagonal (L ∘ F.up s) := by
  have h := congrArg Matrix.conjTranspose (lower_mul_blockDiagonal F s fun ν => (L ν)ᴴ)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.blockDiagonal_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Function.comp_def] using h

/-- Under the trace, a lowering operator is moved to the left end of a product. -/
theorem trace_mul_lower_mul (F : ModeSystem r O) (s : r) (A : Matrix (n × O) (n × O) ℂ)
    (L : O → Matrix n n ℂ) :
    (A * ((1 : Matrix n n ℂ) ⊗ₖ F.b s) * Matrix.blockDiagonal L).trace =
      (((1 : Matrix n n ℂ) ⊗ₖ F.b s) * A * Matrix.blockDiagonal (L ∘ F.up s)).trace := by
  rw [mul_assoc, lower_mul_blockDiagonal, ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc]

/-- Under the trace, a raising operator is moved from the left end of a product to the right. -/
theorem trace_raise_mul_mul (F : ModeSystem r O) (s : r) (A : Matrix (n × O) (n × O) ℂ)
    (L : O → Matrix n n ℂ) :
    (((1 : Matrix n n ℂ) ⊗ₖ (F.b s)ᴴ) * A * Matrix.blockDiagonal L).trace =
      (A * ((1 : Matrix n n ℂ) ⊗ₖ (F.b s)ᴴ) * Matrix.blockDiagonal (L ∘ F.up s)).trace := by
  rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc, blockDiagonal_mul_raise, ← mul_assoc]

variable [Fintype r]

/-- The commutator of a lowering operator with a field. -/
theorem b_mul_field (F : ModeSystem r O) (s : r) (a : r → ℝ) :
    F.b s * F.field a =
      F.field a * F.b s + (a s : ℂ) • Matrix.diagonal fun ν => (F.comm s ν : ℂ) := by
  classical
  have h : ∀ s', F.b s * ((a s' : ℂ) • (F.b s' + (F.b s')ᴴ)) =
      ((a s' : ℂ) • (F.b s' + (F.b s')ᴴ)) * F.b s +
        if s' = s then (a s : ℂ) • Matrix.diagonal fun ν => (F.comm s ν : ℂ) else 0 := by
    intro s'
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, F.b_comm s s']
    split_ifs with hs
    · subst hs
      rw [← F.b_comm_star_self, ← smul_add]
      congr 1
      abel
    · rw [F.b_comm_star s s' fun h => hs h.symm, add_zero]
  rw [ModeSystem.field, Finset.mul_sum, Finset.sum_congr rfl fun s' _ => h s',
    Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ s, Finset.sum_mul]
  simp

end Modes

section Commutator

variable {n I Λ₁ Λ₂ Γ r O : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
  [Fintype Λ₁] [Fintype Λ₂] [Fintype r] [Fintype O] [DecidableEq O]

/-- The part of the commutator of the lowering operator of the mode `s` with the Hamiltonian that
comes from the coupling to the fields. -/
def source (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ) (F : ModeSystem r O) (u : Λ₂ → r → ℝ) (s : r) :
    Matrix (n × O) (n × O) ℂ :=
  ∑ j, (u j s : ℂ) • (M.V (.inr j) ⊗ₖ Matrix.diagonal fun ν => (F.comm s ν : ℂ))

/-- The commutator of a lowering operator with the Hamiltonian. -/
theorem lower_mul_H (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ) (F : ModeSystem r O) (u : Λ₂ → r → ℝ)
    (s : r) :
    ((1 : Matrix n n ℂ) ⊗ₖ F.b s) * (M.withFields F u).H =
      (M.withFields F u).H * ((1 : Matrix n n ℂ) ⊗ₖ F.b s) +
        ((F.ω s : ℂ) • ((1 : Matrix n n ℂ) ⊗ₖ F.b s) + source M F u s) := by
  have h1 : ∀ A : Matrix n n ℂ, ((1 : Matrix n n ℂ) ⊗ₖ F.b s) * (A ⊗ₖ (1 : Matrix O O ℂ)) =
      (A ⊗ₖ (1 : Matrix O O ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ F.b s) := fun A => by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one]
  have h2 : ((1 : Matrix n n ℂ) ⊗ₖ F.b s) *
      ((1 : Matrix n n ℂ) ⊗ₖ Matrix.diagonal fun ν => (F.energy ν : ℂ)) =
        ((1 : Matrix n n ℂ) ⊗ₖ Matrix.diagonal fun ν => (F.energy ν : ℂ)) *
          ((1 : Matrix n n ℂ) ⊗ₖ F.b s) + (F.ω s : ℂ) • ((1 : Matrix n n ℂ) ⊗ₖ F.b s) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, ← Matrix.kronecker_smul,
      ← Matrix.kronecker_add]
    congr 1
    have h := F.energy_comm s
    rw [neg_smul, sub_eq_iff_eq_add] at h
    rw [h]
    abel
  have h3 : ∀ j, ((1 : Matrix n n ℂ) ⊗ₖ F.b s) * (M.V (.inr j) ⊗ₖ F.field (u j)) =
      (M.V (.inr j) ⊗ₖ F.field (u j)) * ((1 : Matrix n n ℂ) ⊗ₖ F.b s) +
        (u j s : ℂ) • (M.V (.inr j) ⊗ₖ Matrix.diagonal fun ν => (F.comm s ν : ℂ)) := fun j => by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, b_mul_field,
      Matrix.kronecker_add, Matrix.kronecker_smul]
  have hH0 : ((1 : Matrix n n ℂ) ⊗ₖ F.b s) * (M.withFields F u).H0 =
      (M.withFields F u).H0 * ((1 : Matrix n n ℂ) ⊗ₖ F.b s) := by
    simp only [SyndromeModel.H0, SyndromeModel.withFields, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc, h1]
  have hK : ((1 : Matrix n n ℂ) ⊗ₖ F.b s) * (M.withFields F u).K =
      (M.withFields F u).K * ((1 : Matrix n n ℂ) ⊗ₖ F.b s) +
        (F.ω s : ℂ) • ((1 : Matrix n n ℂ) ⊗ₖ F.b s) := by
    simp only [SyndromeModel.withFields, mul_add, add_mul, h1, h2, add_assoc]
  have hV : ((1 : Matrix n n ℂ) ⊗ₖ F.b s) * ∑ ℓ, (M.withFields F u).V ℓ =
      (∑ ℓ, (M.withFields F u).V ℓ) * ((1 : Matrix n n ℂ) ⊗ₖ F.b s) + source M F u s := by
    simp only [SyndromeModel.withFields, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, source,
      mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, h1, h3, Finset.sum_add_distrib, add_assoc]
  rw [SyndromeModel.H, mul_add, mul_add, hH0, hK, hV, add_mul, add_mul]
  abel

end Commutator

section Heat

variable {m : Type} [Fintype m] [DecidableEq m]

/-- If the commutator of `X` with `H` is `ω • X + G`, then `X` can be exchanged with the heat kernel
of `H` for a short time `ε`, up to an error that is small compared with `ε`. -/
theorem eventually_mul_exp_eq {X H G : Matrix m m ℂ} {ω : ℝ}
    (h : X * H = H * X + ((ω : ℂ) • X + G)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ R : Matrix m m ℂ, ‖R‖ ≤ η * ε ∧
      X * NormedSpace.exp (-(ε : ℂ) • H) =
        (Real.exp (-(ε * ω)) : ℂ) • (NormedSpace.exp (-(ε : ℂ) • H) * X) +
          (-(ε : ℂ) • (G * NormedSpace.exp (-(ε : ℂ) • H)) +
            R * NormedSpace.exp (-(ε : ℂ) • H)) := by
  set f : ℂ → Matrix m m ℂ := fun z =>
    X - Complex.exp (-z * ω) • (NormedSpace.exp (-z • H) * X * NormedSpace.exp (z • H)) + z • G
    with hf
  have h1 := Window.hasDerivAt_exp_smul H
  have h2 := Window.hasDerivAt_exp_neg_smul H
  have h3 : HasDerivAt (fun z : ℂ => Complex.exp (-z * ω)) (-(ω : ℂ)) 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).neg.mul_const (ω : ℂ)).cexp
    simpa using h
  have h4 : HasDerivAt f 0 0 := by
    have h5 := ((h3.smul ((h2.mul_const X).mul h1)).const_sub X).add
      ((hasDerivAt_id (0 : ℂ)).smul_const G)
    refine h5.congr_deriv ?_
    simp only [Pi.mul_apply, neg_zero, zero_smul, NormedSpace.exp_zero, one_mul, mul_one, zero_mul,
      Complex.exp_zero, one_smul, h]
    simp only [neg_mul, neg_smul]
    abel
  have hf0 : f 0 = 0 := by simp [hf]
  filter_upwards [Window.eventually_norm_sub_le h4 hη] with ε hε
  rw [hf0, smul_zero, sub_zero, sub_zero] at hε
  refine ⟨f ε, hε, ?_⟩
  have h6 : NormedSpace.exp ((ε : ℂ) • H) * NormedSpace.exp (-(ε : ℂ) • H) = 1 := by
    have h := Window.exp_neg_smul_mul_exp_smul (-(ε : ℂ)) H
    rwa [neg_neg] at h
  have h7 : ((Real.exp (-(ε * ω)) : ℝ) : ℂ) = Complex.exp (-(ε : ℂ) * ω) := by
    push_cast
    rw [neg_mul]
  rw [h7, hf]
  dsimp only
  generalize NormedSpace.exp (-(ε : ℂ) • H) = E at *
  generalize NormedSpace.exp ((ε : ℂ) • H) = E' at *
  rw [add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc _ E' E, h6, mul_one, neg_smul]
  abel

end Heat

section Slot

variable {n I Λ₁ Λ₂ Γ r O : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
  [Fintype Λ₁] [Fintype Λ₂] [Fintype r] [Fintype O] [DecidableEq O]

/-- The product of a block diagonal matrix with `W ⊗ g(ν)`. -/
theorem blockDiagonal_mul_kronecker (L : O → Matrix n n ℂ) (W : Matrix n n ℂ) (g : O → ℂ) :
    Matrix.blockDiagonal L * (W ⊗ₖ Matrix.diagonal g) =
      Matrix.blockDiagonal fun ν => g ν • (L ν * W) := by
  rw [Matrix.kronecker_diagonal, ← Matrix.blockDiagonal_mul]
  congr 1
  funext ν
  rw [op_smul_eq_smul, mul_smul_comm]

omit [Fintype Λ₁] [Fintype r] in
/-- The exchange of a lowering operator with the operator of a slot, if the exchange with the heat
kernel is known. -/
theorem lower_mul_op (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ) (F : ModeSystem r O) (u : Λ₂ → r → ℝ)
    (s : r) {E R : Matrix (n × O) (n × O) ℂ} {q ε : ℂ}
    (h : ((1 : Matrix n n ℂ) ⊗ₖ F.b s) * E = q • (E * ((1 : Matrix n n ℂ) ⊗ₖ F.b s)) +
      (-ε • (source M F u s * E) + R * E)) (S : Slot n O) :
    ((1 : Matrix n n ℂ) ⊗ₖ F.b s) * S.op E =
      q • ((S.relabel (F.up s) (F.up s)).op E * ((1 : Matrix n n ℂ) ⊗ₖ F.b s)) +
        (-ε • ∑ j, (u j s : ℂ) • ((S.relabel (F.up s) id).insertLeft (M.V (.inr j))
            fun ν => (F.comm s ν : ℂ)).op E +
          Matrix.blockDiagonal (S.L ∘ F.up s) * R * E * Matrix.blockDiagonal S.R) := by
  have h1 : ∀ j, ((S.relabel (F.up s) id).insertLeft (M.V (.inr j))
      fun ν => (F.comm s ν : ℂ)).op E = Matrix.blockDiagonal (S.L ∘ F.up s) *
        (M.V (.inr j) ⊗ₖ Matrix.diagonal fun ν => (F.comm s ν : ℂ)) * E *
          Matrix.blockDiagonal S.R := fun j => by
    rw [blockDiagonal_mul_kronecker]
    rfl
  have h2 : ∑ j, (u j s : ℂ) • ((S.relabel (F.up s) id).insertLeft (M.V (.inr j))
      fun ν => (F.comm s ν : ℂ)).op E =
        Matrix.blockDiagonal (S.L ∘ F.up s) * source M F u s * E * Matrix.blockDiagonal S.R := by
    simp only [h1, source, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  have h3 : (S.relabel (F.up s) (F.up s)).op E * ((1 : Matrix n n ℂ) ⊗ₖ F.b s) =
      Matrix.blockDiagonal (S.L ∘ F.up s) * (E * ((1 : Matrix n n ℂ) ⊗ₖ F.b s)) *
        Matrix.blockDiagonal S.R := by
    rw [Slot.op, mul_assoc, Slot.relabel, ← lower_mul_blockDiagonal]
    simp only [mul_assoc]
  rw [h2, h3, Slot.op, ← mul_assoc, ← mul_assoc, lower_mul_blockDiagonal, mul_assoc _ _ E, h]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]

end Slot

end SharedBath.FieldLadder
