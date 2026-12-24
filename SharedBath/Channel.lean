import SharedBath.Bath
import Mathlib.Analysis.Matrix.Spectrum

/-!
# The write, evolve, read channel and the diamond norm

`storageChannel` swaps an input qubit into the encoded qubit `A`, discards the previous contents of
`A`, evolves for time `t`, and reads `A`:
`N_t(τ) = Tr_{GB} [U_t (τ ⊗ Tr_A ρ) U_t†]`.

The diamond norm is taken without a factor `1/2`.
-/

noncomputable section

namespace SharedBath

open scoped Kronecker Matrix ENNReal

/-! ## Partial traces -/

/-- The partial trace over the first factor. -/
def partialTraceLeft {a c : Type} [Fintype a] (M : Matrix (a × c) (a × c) ℂ) : Matrix c c ℂ :=
  fun x y => ∑ i, M (i, x) (i, y)

/-- The partial trace over the second factor. -/
def partialTraceRight {a c : Type} [Fintype c] (M : Matrix (a × c) (a × c) ℂ) : Matrix a a ℂ :=
  fun i j => ∑ x, M (i, x) (j, x)

/-! ## The channel -/

/-- The channel `τ ↦ Tr_C [U (τ ⊗ Tr_A ρ) U†]` on the qubit `A`, for a space `ℂ^n` that is
identified with `A ⊗ C` by the unitary `F`. The operators `U` and `ρ` act on `ℂ^n`, so their
matrices on `A ⊗ C` are `F† U F` and `F† ρ F`. -/
def swapEvolveRead {n c : Type} [Fintype n] [Fintype c]
    (F : Matrix n (Fin 2 × c) ℂ) (U ρ : Matrix n n ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun τ := partialTraceRight
    ((Fᴴ * U * F) * (τ ⊗ₖ partialTraceLeft (Fᴴ * ρ * F)) * (Fᴴ * U * F)ᴴ)
  map_add' τ τ' := by
    ext i j
    simp [partialTraceRight, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul,
      Finset.sum_add_distrib]
  map_smul' z τ := by
    ext i j
    simp [partialTraceRight, Matrix.smul_kronecker, Finset.mul_sum]

/-- The identification of `H_spin ⊗ B` with `A ⊗ (G ⊗ B)` given by a factorization
`H_spin = A ⊗ G`. -/
def LogicalFactorization.frame {K : LocalCleaners} {k : ℕ} {G b : Type} [Fintype G]
    [DecidableEq G] [DecidableEq b] (fac : LogicalFactorization K k G) :
    Matrix (Spins k × b) (Fin 2 × (G × b)) ℂ :=
  (fac.W ⊗ₖ (1 : Matrix b b ℂ)).submatrix id (Equiv.prodAssoc (Fin 2) G b).symm

/-- The storage channel `N_t(τ) = Tr_{GB} [U_t (τ ⊗ Tr_A ρ) U_t†]`, where `U_t = e^{-itH}` and
`ρ` is the joint Gibbs state of `H = H₀ + H_B + ∑ i, V i` at inverse temperature `β ≤ ∞`. -/
def storageChannel {K : LocalCleaners} {k : ℕ} {G b ι : Type} [Fintype G] [DecidableEq G]
    [Fintype b] [DecidableEq b] [Fintype ι] {R d₀ : ℕ} (fac : LogicalFactorization K k G)
    (c : Coupling k b ι R d₀) (β : ℝ≥0∞) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  swapEvolveRead fac.frame (evolution c.hamiltonian t) (gibbs c.hamiltonian β)

/-! ## Trace norm and diamond norm -/

/-- The trace norm `‖M‖₁ = Tr √(M†M)`, the sum of the singular values of `M`. -/
def traceNorm {m : Type} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues i)

/-- The map `Φ ⊗ id_n` on matrices over `ℂ² ⊗ ℂⁿ`: apply `Φ` to each `2 × 2` block. -/
def ampliation {m : Type} (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix m m ℂ) (n : ℕ)
    (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) : Matrix (m × Fin n) (m × Fin n) ℂ :=
  fun p q => Φ (fun i j => X (i, p.2) (j, q.2)) p.1 q.1

/-- The diamond norm `‖Φ‖_⋄ = sup_n sup_{‖X‖₁ ≤ 1} ‖(Φ ⊗ id_n)(X)‖₁` of a map from the operators on
a qubit to the operators on `ℂ^m`, without a factor `1/2`. The set in this definition is nonempty
and bounded, so `sSup` is its least upper bound, see `isLUB_diamondNorm`. -/
def diamondNorm {m : Type} [Fintype m] [DecidableEq m]
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix m m ℂ) : ℝ :=
  sSup {r : ℝ | ∃ (n : ℕ) (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ),
    traceNorm X ≤ 1 ∧ r = traceNorm (ampliation Φ n X)}

end SharedBath
