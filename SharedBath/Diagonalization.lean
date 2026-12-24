import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Diagonalization of exponentials

For a Hermitian matrix `H` with eigenvector unitary `U` and eigenvalues `E i` we have
`H = U diag(E i) Uᴴ`, hence `exp (z H) = U diag(exp (z E i)) Uᴴ` for every complex number `z`.
-/

noncomputable section

namespace SharedBath.Diagonalization

open scoped Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}

/-- The unitary matrix whose columns are eigenvectors of `H`. -/
abbrev eigU (hH : H.IsHermitian) : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)

lemma eigU_conjTranspose_mul (hH : H.IsHermitian) : (eigU hH)ᴴ * eigU hH = 1 :=
  Unitary.coe_star_mul_self hH.eigenvectorUnitary

lemma eigU_mul_conjTranspose (hH : H.IsHermitian) : eigU hH * (eigU hH)ᴴ = 1 :=
  Unitary.coe_mul_star_self hH.eigenvectorUnitary

lemma conj_diagonal_mul (hH : H.IsHermitian) (d d' : n → ℂ) :
    (eigU hH * Matrix.diagonal d * (eigU hH)ᴴ) * (eigU hH * Matrix.diagonal d' * (eigU hH)ᴴ) =
      eigU hH * Matrix.diagonal (fun i => d i * d' i) * (eigU hH)ᴴ := by
  rw [← Matrix.diagonal_mul_diagonal]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (eigU hH)ᴴ (eigU hH), eigU_conjTranspose_mul, Matrix.one_mul]

lemma trace_conj_diagonal (hH : H.IsHermitian) (d : n → ℂ) :
    (eigU hH * Matrix.diagonal d * (eigU hH)ᴴ).trace = ∑ i, d i := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, eigU_conjTranspose_mul, Matrix.one_mul,
    Matrix.trace_diagonal]

/-- The spectral theorem `H = U diag(E i) Uᴴ`. -/
lemma eq_conj_diagonal (hH : H.IsHermitian) :
    H = eigU hH * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (eigU hH)ᴴ := by
  conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rfl

/-- `exp (z H) = U diag(exp (z E i)) Uᴴ`. -/
lemma exp_smul_eq (hH : H.IsHermitian) (z : ℂ) :
    NormedSpace.exp (z • H) =
      eigU hH * Matrix.diagonal (fun i => Complex.exp (z * hH.eigenvalues i)) * (eigU hH)ᴴ := by
  have hinv : (eigU hH)⁻¹ = (eigU hH)ᴴ := Matrix.inv_eq_right_inv (eigU_mul_conjTranspose hH)
  have hunit : IsUnit (eigU hH) :=
    IsUnit.of_mul_eq_one _ (eigU_mul_conjTranspose hH)
  conv_lhs => rw [eq_conj_diagonal hH]
  rw [← hinv, ← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.exp_conj _ _ hunit,
    ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 3
  ext i
  simp [Complex.exp_eq_exp_ℂ]

end SharedBath.Diagonalization
