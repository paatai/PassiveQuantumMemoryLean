import SharedBath.Bath
import Mathlib.Analysis.Matrix.Spectrum

/-!
# The eigenvalues of the Hamiltonian and its two lowest levels

An `OrderedEigenbasis` of a self-adjoint matrix `H` consists of its eigenvalues `E 0 ≤ E 1 ≤ …`,
counted with multiplicity, and an orthonormal basis of corresponding eigenvectors. The projection
`P` onto the two lowest eigenstates is `OrderedEigenbasis.lowProjection`.

In the note the eigenvalues are numbered from one, so `E 0`, `E 1`, `E 2` are its `E₁`, `E₂`, `E₃`.
-/

noncomputable section

namespace SharedBath

open scoped Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The eigenvalues `E 0 ≤ E 1 ≤ …` of the matrix `H`, counted with multiplicity, together with an
orthonormal basis `ψ 0, ψ 1, …` of eigenvectors. -/
structure OrderedEigenbasis (H : Matrix n n ℂ) (m : ℕ) where
  /-- The eigenvalues in increasing order. -/
  E : Fin m → ℝ
  /-- The eigenvectors. -/
  ψ : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ n)
  monotone : Monotone E
  eigen : ∀ i, H *ᵥ ψ i = (E i : ℂ) • (ψ i : n → ℂ)

/-- The projection `P = |ψ 0⟩⟨ψ 0| + |ψ 1⟩⟨ψ 1|` onto the two lowest eigenstates. -/
def OrderedEigenbasis.lowProjection {H : Matrix n n ℂ} {m : ℕ}
    (e : OrderedEigenbasis H (m + 2)) : Matrix n n ℂ :=
  Matrix.vecMulVec (e.ψ 0) (star (e.ψ 0 : n → ℂ)) + Matrix.vecMulVec (e.ψ 1) (star (e.ψ 1 : n → ℂ))

/-- Every self-adjoint matrix has an ordered eigenbasis. -/
theorem exists_orderedEigenbasis {H : Matrix n n ℂ} (hH : H.IsHermitian) {m : ℕ}
    (hm : Fintype.card n = m) : Nonempty (OrderedEigenbasis H m) := by
  subst hm
  have h0 := hH.eigenvalues₀_antitone
  refine ⟨{
    E := fun i => hH.eigenvalues₀ i.rev
    ψ := (hH.eigenvectorBasis.reindex
      (Fintype.equivOfCardEq (Fintype.card_fin _)).symm).reindex Fin.revPerm
    monotone := fun i j hij => h0 (Fin.rev_le_rev.mpr hij)
    eigen := fun i => ?_ }⟩
  have h1 := hH.mulVec_eigenvectorBasis ((Fintype.equivOfCardEq (Fintype.card_fin _)) i.rev)
  simpa [Matrix.IsHermitian.eigenvalues] using h1

end SharedBath
