import SharedBath.WindowPeierls
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order

/-!
# Algebra of a syndrome model

For `M : SyndromeModel n I Λ Γ` the operator `fn M f = ∑ s, f s • P s` multiplies the space with
syndrome `s` by `f s`. The projections `D v`, the number of violated checks `H0` and the sign
operators are of this form, and all commutation relations with `K`, `V ℓ` and `U g` reduce to
operations on functions of the syndrome.

* `scale M c` is the model in which `V ℓ` is replaced by `c ℓ • V ℓ`.
* `one_sub_D_mul_H_mul_D` writes `(1 - D v) * H * D v` as a sum over the terms `ℓ` that flip a check
  of `v`.
* `U_conj_H` computes the Hamiltonian after conjugation by `U g`.
-/

noncomputable section

namespace SharedBath.Window

open scoped Matrix symmDiff ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n I Λ Γ : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]

/-- The operator that multiplies the space with syndrome `s` by `f s`. -/
def fn (M : SyndromeModel n I Λ Γ) (f : Finset I → ℂ) : Matrix n n ℂ := ∑ s, f s • M.P s

section fn

variable (M : SyndromeModel n I Λ Γ) (f f' : Finset I → ℂ)

/-- Operators of this form are multiplied pointwise. -/
theorem fn_mul : fn M f * fn M f' = fn M fun s => f s * f' s := by
  simp only [fn, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, M.P_mul, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem fn_one : (fn M fun _ => 1) = 1 := by
  simp only [fn, one_smul, M.P_sum]

theorem fn_add : fn M f + fn M f' = fn M fun s => f s + f' s := by
  simp only [fn, add_smul, Finset.sum_add_distrib]

theorem fn_sub : fn M f - fn M f' = fn M fun s => f s - f' s := by
  simp only [fn, sub_smul, Finset.sum_sub_distrib]

theorem fn_smul (c : ℂ) : c • fn M f = fn M fun s => c * f s := by
  simp only [fn, Finset.smul_sum, smul_smul]

theorem fn_conjTranspose : (fn M f)ᴴ = fn M fun s => star (f s) := by
  simp only [fn, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
  exact Finset.sum_congr rfl fun s _ => by rw [(M.P_hermitian s).eq]

theorem fn_comm : fn M f * fn M f' = fn M f' * fn M f := by
  rw [fn_mul, fn_mul]
  simp only [mul_comm]

theorem K_mul_fn : M.K * fn M f = fn M f * M.K := by
  simp only [fn, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, M.K_mul_P]

/-- The term `ℓ` shifts a function of the syndrome by `mask ℓ`. -/
theorem V_mul_fn (ℓ : Λ) : M.V ℓ * fn M f = (fn M fun s => f (s ∆ M.mask ℓ)) * M.V ℓ := by
  simp only [fn, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, M.V_mul_P]
  refine Fintype.sum_equiv (symmDiff_right_involutive (M.mask ℓ)).toPerm _ _ fun s => ?_
  simp [Function.Involutive.toPerm, symmDiff_comm (M.mask ℓ)]

/-- The Pauli operator `g` shifts a function of the syndrome by `syn g`. -/
theorem fn_mul_U (g : Γ) : fn M f * M.U g = M.U g * fn M fun s => f (s ∆ M.syn g) := by
  simp only [fn, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, M.P_mul_U]
  refine Fintype.sum_equiv (symmDiff_right_involutive (M.syn g)).toPerm _ _ fun s => ?_
  simp [Function.Involutive.toPerm, symmDiff_comm (M.syn g)]

theorem P_posSemidef (s : Finset I) : (M.P s).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (M.P s)
  rwa [(M.P_hermitian s).eq, M.P_mul, ite_eq_left rfl] at h

theorem fn_posSemidef {f : Finset I → ℂ} (hf : ∀ s, 0 ≤ f s) : (fn M f).PosSemidef :=
  Matrix.posSemidef_sum _ fun s _ => (P_posSemidef M s).smul (hf s)

omit [Fintype I] [DecidableEq I] in
theorem norm_one_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp

/-- The operator norm of a function of the syndrome is at most the supremum of the function. -/
theorem norm_fn_le {f : Finset I → ℂ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ s, ‖f s‖ ≤ C) :
    ‖fn M f‖ ≤ C := by
  have h1 : (fn M f)ᴴ * fn M f = fn M fun s => ((‖f s‖ ^ 2 : ℝ) : ℂ) := by
    rw [fn_conjTranspose, fn_mul]
    congr 1
    funext s
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have h2 : (fn M fun _ => ((C ^ 2 : ℝ) : ℂ)) = ((C ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    rw [← fn_one M, fn_smul]
    simp
  have h3 : ‖(fn M f)ᴴ * fn M f‖ ≤ ‖fn M fun _ => ((C ^ 2 : ℝ) : ℂ)‖ := by
    refine CStarAlgebra.norm_le_norm_of_le_of_nonneg ?_
      (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
    rw [h1, Matrix.le_iff, fn_sub]
    refine fn_posSemidef M fun s => ?_
    rw [← Complex.ofReal_sub]
    exact Complex.zero_le_real.2 (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) (hf s) 2))
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, h2, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg C)] at h3
  refine le_of_sq_le_sq ?_ hC
  rw [sq]
  exact h3.trans (mul_le_of_le_one_right (sq_nonneg C) norm_one_le)

end fn

section D

variable (M : SyndromeModel n I Λ Γ)

theorem D_eq (v : Finset I) : M.D v = fn M fun s => if v ⊆ s then 1 else 0 := by
  simp only [SyndromeModel.D, fn, ite_smul, one_smul, zero_smul, Finset.sum_filter]

theorem H0_eq : M.H0 = fn M fun s => (s.card : ℂ) := rfl

theorem H0_isHermitian : M.H0.IsHermitian := by
  rw [Matrix.IsHermitian, H0_eq, fn_conjTranspose]
  simp

theorem D_empty : M.D ∅ = 1 := by
  rw [D_eq, ← fn_one M]
  simp only [Finset.empty_subset, ite_true]

theorem D_mul_D (v : Finset I) : M.D v * M.D v = M.D v := by
  rw [D_eq, fn_mul]
  congr 1
  funext s
  split_ifs <;> simp

theorem D_conjTranspose (v : Finset I) : (M.D v)ᴴ = M.D v := by
  rw [D_eq, fn_conjTranspose]
  congr 1
  funext s
  split_ifs <;> simp

theorem norm_D_le (v : Finset I) : ‖M.D v‖ ≤ 1 := by
  rw [D_eq]
  exact norm_fn_le M zero_le_one fun s => by split_ifs <;> simp

theorem norm_one_sub_D_le (v : Finset I) : ‖1 - M.D v‖ ≤ 1 := by
  rw [D_eq, ← fn_one M, fn_sub]
  exact norm_fn_le M zero_le_one fun s => by split_ifs <;> simp

theorem one_sub_D_mul_D (v : Finset I) : (1 - M.D v) * M.D v = 0 := by
  rw [sub_mul, one_mul, D_mul_D, sub_self]

/-- After a term `ℓ` has left the range of `D v`, the checks in `v \ mask ℓ` are still violated. -/
theorem one_sub_D_mul_V_mul_D (v : Finset I) (ℓ : Λ) :
    (1 - M.D v) * M.V ℓ * M.D v = M.D (v \ M.mask ℓ) * ((1 - M.D v) * M.V ℓ * M.D v) := by
  rw [D_eq M v, D_eq M (v \ _), ← fn_one M, fn_sub, mul_assoc, V_mul_fn, ← mul_assoc, fn_mul,
    ← mul_assoc, fn_mul]
  congr 2
  funext s
  by_cases h : v ⊆ s ∆ M.mask ℓ
  · have h' : v \ M.mask ℓ ⊆ s := fun j hj => by
      have h1 := h (Finset.mem_sdiff.1 hj).1
      have h2 := (Finset.mem_sdiff.1 hj).2
      simpa [Finset.mem_symmDiff, h2] using h1
    simp [h, h']
  · simp [h]

theorem one_sub_D_mul_V_mul_D_of_disjoint {v : Finset I} {ℓ : Λ} (h : Disjoint (M.mask ℓ) v) :
    (1 - M.D v) * M.V ℓ * M.D v = 0 := by
  rw [one_sub_D_mul_V_mul_D, Finset.sdiff_eq_self_of_disjoint h.symm, ← mul_assoc, ← mul_assoc,
    mul_sub, mul_one, D_mul_D, sub_self, zero_mul, zero_mul]

variable [Fintype Λ]

/-- Only the terms that flip a check of `v` contribute to the block of the Hamiltonian that leads
out of the range of `D v`. -/
theorem one_sub_D_mul_H_mul_D (v : Finset I) :
    (1 - M.D v) * M.H * M.D v =
      ∑ ℓ with ¬ Disjoint (M.mask ℓ) v,
        M.D (v \ M.mask ℓ) * ((1 - M.D v) * M.V ℓ * M.D v) := by
  have h0 : (1 - M.D v) * M.H0 * M.D v = 0 := by
    rw [mul_assoc, H0_eq, D_eq, fn_comm, ← mul_assoc, ← D_eq, one_sub_D_mul_D, zero_mul]
  have hK : (1 - M.D v) * M.K * M.D v = 0 := by
    rw [mul_assoc, D_eq, K_mul_fn, ← mul_assoc, ← D_eq, one_sub_D_mul_D, zero_mul]
  rw [SyndromeModel.H, mul_add, mul_add, add_mul, add_mul, h0, hK, zero_add, zero_add,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  split_ifs with h
  · rw [one_sub_D_mul_V_mul_D_of_disjoint M h]
  · exact one_sub_D_mul_V_mul_D M v ℓ

theorem H_isHermitian : M.H.IsHermitian :=
  ((H0_isHermitian M).add M.K_hermitian).add
    (isSelfAdjoint_sum _ fun ℓ _ => M.V_hermitian ℓ)

end D

section scale

/-- The model in which `V ℓ` is replaced by `c ℓ • V ℓ`. -/
def scale (M : SyndromeModel n I Λ Γ) (c : Λ → ℝ) : SyndromeModel n I Λ Γ where
  toSyndromeData := M.toSyndromeData
  P := M.P
  K := M.K
  V ℓ := (c ℓ : ℂ) • M.V ℓ
  U := M.U
  P_hermitian := M.P_hermitian
  P_mul := M.P_mul
  P_sum := M.P_sum
  P_realizable := M.P_realizable
  K_hermitian := M.K_hermitian
  K_mul_P := M.K_mul_P
  V_hermitian ℓ := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (M.V_hermitian ℓ).eq, Complex.star_def,
      Complex.conj_ofReal]
  V_mul_P ℓ s := by rw [smul_mul_assoc, M.V_mul_P, mul_smul_comm]
  U_unitary := M.U_unitary
  K_mul_U := M.K_mul_U
  P_mul_U := M.P_mul_U
  V_mul_U g ℓ := by rw [smul_mul_assoc, M.V_mul_U, mul_smul_comm, smul_comm]
  sgn_eq := M.sgn_eq

variable [Fintype Λ] (M : SyndromeModel n I Λ Γ)

theorem scale_H (c : Λ → ℝ) : (scale M c).H = M.H0 + M.K + ∑ ℓ, (c ℓ : ℂ) • M.V ℓ := rfl

omit [Fintype Λ] in
theorem scale_scale (c c' : Λ → ℝ) : scale (scale M c) c' = scale M fun ℓ => c ℓ * c' ℓ := by
  simp only [scale, smul_smul, Complex.ofReal_mul, mul_comm]

omit [Fintype Λ] in
theorem scale_one : (scale M fun _ => 1) = M := by
  simp only [scale, Complex.ofReal_one, one_smul]

/-- Conjugation of the Hamiltonian with `U g` reverses the signs of `g` in the terms `V ℓ` and
flips the checks of `syn g` in the number of violated checks. -/
theorem U_conj_H (g : Γ) : M.H * M.U g =
    M.U g * ((scale M (M.sgn g)).H + fn M fun s => ((s ∆ M.syn g).card - s.card : ℂ)) := by
  have h0 : M.H0 * M.U g =
      M.U g * (M.H0 + fn M fun s => ((s ∆ M.syn g).card - s.card : ℂ)) := by
    rw [H0_eq, fn_mul_U, fn_add]
    simp only [add_sub_cancel]
  rw [scale_H, SyndromeModel.H, add_mul, add_mul, h0, M.K_mul_U, Finset.sum_mul]
  simp only [M.V_mul_U, mul_add, Finset.mul_sum, mul_smul_comm]
  abel

end scale

end SharedBath.Window
