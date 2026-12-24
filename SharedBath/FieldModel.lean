import SharedBath.WindowRecursion
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# A syndrome model coupled to finitely many modes with finitely many levels

`ModeSystem r O` describes finitely many oscillators `s : r` in a finite-dimensional space `ℂ^O`: a
lowering operator `b s` for each mode, the diagonal energy operator, and the commutators
`[b s, (b s)†]`, which are diagonal with entries in `[-1, 1]`.

`SyndromeModel.withFields` couples such modes to a syndrome model `M`. The terms `V (inl ℓ)` of `M`
are kept, and the terms `V (inr j)` are multiplied by the fields
`X j = ∑ s, u j s • (b s + (b s)†)`. The result is again a syndrome model, on the space
`ℂ^(n × O)`, with the same flip sets and signs.
-/

noncomputable section

namespace SharedBath

open scoped Matrix Kronecker symmDiff

/-- Finitely many oscillators `r` with finitely many levels, in the space `ℂ^O`. -/
structure ModeSystem (r O : Type) [Fintype O] [DecidableEq O] where
  /-- The frequencies. -/
  ω : r → ℝ
  ω_pos : ∀ s, 0 < ω s
  /-- The lowering operators. -/
  b : r → Matrix O O ℂ
  /-- The diagonal elements of the Hamiltonian of the modes. -/
  energy : O → ℝ
  /-- The diagonal elements of the commutator `[b s, (b s)†]`. -/
  comm : r → O → ℝ
  /-- The level that `b s` lowers to the given one. -/
  up : r → O → O
  abs_comm_le : ∀ s ν, |comm s ν| ≤ 1
  b_mul_diagonal : ∀ (s : r) (f : O → ℂ),
    b s * Matrix.diagonal f = Matrix.diagonal (fun ν => f (up s ν)) * b s
  energy_comm : ∀ s, Matrix.diagonal (fun ν => (energy ν : ℂ)) * b s -
    b s * Matrix.diagonal (fun ν => (energy ν : ℂ)) = -(ω s : ℂ) • b s
  b_comm : ∀ s s', b s * b s' = b s' * b s
  b_comm_star_self : ∀ s, b s * (b s)ᴴ - (b s)ᴴ * b s = Matrix.diagonal fun ν => (comm s ν : ℂ)
  b_comm_star : ∀ s s', s ≠ s' → b s * (b s')ᴴ = (b s')ᴴ * b s

namespace ModeSystem

variable {r O : Type} [Fintype r] [Fintype O] [DecidableEq O]

/-- The field `∑ s, a s • (b s + (b s)†)` with the real amplitudes `a`. -/
def field (F : ModeSystem r O) (a : r → ℝ) : Matrix O O ℂ :=
  ∑ s, (a s : ℂ) • (F.b s + (F.b s)ᴴ)

theorem field_isHermitian (F : ModeSystem r O) (a : r → ℝ) : (F.field a).IsHermitian := by
  refine isSelfAdjoint_sum _ fun s _ => ?_
  change (_ • _)ᴴ = _
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
    Complex.star_def, Complex.conj_ofReal, add_comm]

end ModeSystem

namespace SyndromeModel

variable {n I Λ₁ Λ₂ Γ r O : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
  [Fintype r] [Fintype O] [DecidableEq O]

/-- The model `M` coupled to the modes of `F`: the terms `V (inr j)` are multiplied by the fields
with the amplitudes `u j`. -/
def withFields (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ) (F : ModeSystem r O) (u : Λ₂ → r → ℝ) :
    SyndromeModel (n × O) I (Λ₁ ⊕ Λ₂) Γ where
  toSyndromeData := M.toSyndromeData
  P s := M.P s ⊗ₖ (1 : Matrix O O ℂ)
  K := M.K ⊗ₖ (1 : Matrix O O ℂ) +
    (1 : Matrix n n ℂ) ⊗ₖ Matrix.diagonal fun ν => (F.energy ν : ℂ)
  V := Sum.elim (fun ℓ => M.V (.inl ℓ) ⊗ₖ (1 : Matrix O O ℂ))
    fun j => M.V (.inr j) ⊗ₖ F.field (u j)
  U g := M.U g ⊗ₖ (1 : Matrix O O ℂ)
  P_hermitian s := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, (M.P_hermitian s).eq,
      Matrix.conjTranspose_one]
  P_mul s t := by
    rw [← Matrix.mul_kronecker_mul, M.P_mul, one_mul]
    split_ifs
    · rfl
    · exact Matrix.zero_kronecker _
  P_sum := by
    rw [← Matrix.one_kronecker_one, ← M.P_sum]
    ext ⟨x, ν⟩ ⟨y, ν'⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  P_realizable s h := M.P_realizable s fun h0 => h (by rw [h0, Matrix.zero_kronecker])
  K_hermitian := by
    refine Matrix.IsHermitian.add ?_ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, M.K_hermitian.eq,
        Matrix.conjTranspose_one]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        Matrix.diagonal_conjTranspose]
      congr 2
      funext ν
      simp
  K_mul_P s := by
    simp only [add_mul, mul_add, ← Matrix.mul_kronecker_mul, M.K_mul_P, one_mul, mul_one]
  V_hermitian ℓ := by
    rcases ℓ with ℓ | j
    · rw [Sum.elim_inl, Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
        (M.V_hermitian _).eq, Matrix.conjTranspose_one]
    · rw [Sum.elim_inr, Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
        (M.V_hermitian _).eq, (F.field_isHermitian (u j)).eq]
  V_mul_P ℓ s := by
    rcases ℓ with ℓ | j
    · rw [Sum.elim_inl, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, M.V_mul_P]
    · rw [Sum.elim_inr, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, M.V_mul_P, mul_one,
        one_mul]
  U_unitary g := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, M.U_unitary,
      Matrix.conjTranspose_one, one_mul, Matrix.one_kronecker_one]
  K_mul_U g := by
    simp only [add_mul, mul_add, ← Matrix.mul_kronecker_mul, M.K_mul_U, one_mul, mul_one]
  P_mul_U g s := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, M.P_mul_U]
  V_mul_U g ℓ := by
    rcases ℓ with ℓ | j
    · rw [Sum.elim_inl, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, M.V_mul_U,
        Matrix.smul_kronecker]
    · rw [Sum.elim_inr, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, M.V_mul_U,
        Matrix.smul_kronecker, mul_one, one_mul]
  sgn_eq := M.sgn_eq

/-- A change of the coupling constants commutes with the coupling to the modes. -/
theorem scale_withFields (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ) (F : ModeSystem r O) (u : Λ₂ → r → ℝ)
    (c : Λ₁ ⊕ Λ₂ → ℝ) :
    Window.scale (M.withFields F u) c = (Window.scale M c).withFields F u := by
  simp only [Window.scale, withFields, SyndromeModel.mk.injEq, true_and, and_true]
  funext ℓ
  rcases ℓ with ℓ | j
  · simp only [Sum.elim_inl, Matrix.smul_kronecker]
  · simp only [Sum.elim_inr, Matrix.smul_kronecker]

end SyndromeModel

end SharedBath
