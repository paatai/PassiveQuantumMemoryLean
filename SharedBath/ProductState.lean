import SharedBath.Channel
import Mathlib.Analysis.Matrix.PosDef

/-!
# The storage experiment that starts from a product of thermal states

`productChannel` is the channel `M_t` of the experiment in which the memory and the bath are
prepared in separate thermal states `ρ_β(H₀) ⊗ ρ_β(H_B)`, and in which all the spins are retained at
readout. `replacement σ` is the channel `τ ↦ Tr(τ) σ` that forgets its input.
-/

noncomputable section

namespace SharedBath

open scoped Kronecker Matrix ENNReal ComplexOrder

/-- The channel `τ ↦ Tr_B [U (τ ⊗ Tr_A ρ) U†]` that retains all the spins, for a space
`ℂ^n ⊗ B` that is identified with `A ⊗ C` by the unitary `F`. In the matrices of the operators `U`
and `ρ` on `ℂ^n ⊗ B`, the operator `τ ⊗ Tr_A ρ` is `F (τ ⊗ Tr_A (F† ρ F)) F†`. -/
def swapEvolveKeep {n b c : Type} [Fintype n] [Fintype b] [Fintype c]
    (F : Matrix (n × b) (Fin 2 × c) ℂ) (U ρ : Matrix (n × b) (n × b) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun τ := partialTraceRight (U * (F * (τ ⊗ₖ partialTraceLeft (Fᴴ * ρ * F)) * Fᴴ) * Uᴴ)
  map_add' τ τ' := by
    ext i j
    simp [partialTraceRight, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul,
      Finset.sum_add_distrib]
  map_smul' z τ := by
    ext i j
    simp [partialTraceRight, Matrix.smul_kronecker, Finset.mul_sum]

/-- The channel `M_t(τ) = Tr_B [U_t (τ ⊗ Tr_A ρ) U_t†]` with the product of thermal states
`ρ = ρ_β(H₀) ⊗ ρ_β(H_B)` in the write, where `U_t = e^{-itH}` and `H = H₀ + H_B + ∑ i, V i`. -/
def productChannel {K : LocalCleaners} {k : ℕ} {G b ι : Type} [Fintype G] [DecidableEq G]
    [Fintype b] [DecidableEq b] [Fintype ι] {R d₀ : ℕ} (fac : LogicalFactorization K k G)
    (c : Coupling k b ι R d₀) (β : ℝ≥0∞) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Spins k) (Spins k) ℂ :=
  swapEvolveKeep fac.frame (evolution c.hamiltonian t) (gibbs (H0 k) β ⊗ₖ gibbs c.HB β)

/-- A state is a positive semidefinite matrix of trace one. -/
structure IsState {m : Type} [Fintype m] (σ : Matrix m m ℂ) : Prop where
  posSemidef : σ.PosSemidef
  trace_eq_one : σ.trace = 1

/-- The channel `τ ↦ Tr(τ) σ`. -/
def replacement {m : Type} (σ : Matrix m m ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun τ := τ.trace • σ
  map_add' τ τ' := by rw [Matrix.trace_add, add_smul]
  map_smul' z τ := by rw [Matrix.trace_smul, smul_eq_mul, mul_smul, RingHom.id_apply]

end SharedBath
