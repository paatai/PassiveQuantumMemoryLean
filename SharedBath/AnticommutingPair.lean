import SharedBath.Memory
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Two anticommuting symmetries split off a qubit

Let `X` and `Z` be Hermitian matrices on a finite index type `n` with `X² = Z² = 1` and
`X Z = -Z X`. This file proves that `ℂⁿ` is unitarily equivalent to `ℂ² ⊗ ℂᴳ` in such a way that `Z`
and `X` become the Pauli matrices of the first factor (`exists_unitary`), and that a matrix on
`ℂ² ⊗ ℂᴳ` that commutes with both Pauli matrices of the first factor acts on the second factor only
(`exists_eq_one_kronecker`).

The proof of the first statement is the usual one. Let the columns of `V` be an orthonormal basis of
the eigenspace of `Z` at the eigenvalue `1`. Since `X` anticommutes with `Z`, the columns of `X V`
are an orthonormal basis of the eigenspace at `-1`. The columns of `V` and of `X V` together form
the unitary.
-/

noncomputable section

namespace SharedBath.AnticommutingPair

open scoped Kronecker Matrix

/-! ## An isometry onto the eigenspace of `Z` at the eigenvalue `1` -/

/-- The eigenspace of a Hermitian matrix `Z` with `Z² = 1` at the eigenvalue `1` has an orthonormal
basis, the columns of `V`. The projection onto this eigenspace is `(1 + Z)/2`. -/
theorem exists_isometry {n : Type} [Fintype n] [DecidableEq n] {Z : Matrix n n ℂ}
    (hZ : Z.IsHermitian) (hZ2 : Z * Z = 1) :
    ∃ (G : Type) (_ : Fintype G) (_ : DecidableEq G) (V : Matrix n G ℂ),
      Vᴴ * V = 1 ∧ (2 : ℂ) • (V * Vᴴ) = 1 + Z := by
  classical
  set U : Matrix n n ℂ := (hZ.eigenvectorUnitary : Matrix n n ℂ)
  set d : n → ℂ := RCLike.ofReal ∘ hZ.eigenvalues
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hZ.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hZ.eigenvectorUnitary
  have hspec : Z = U * Matrix.diagonal d * Uᴴ := by
    have h := hZ.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at h
  have hdd : Matrix.diagonal d * Matrix.diagonal d = 1 := by
    calc Matrix.diagonal d * Matrix.diagonal d
        = Uᴴ * U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal d * (Uᴴ * U) := by
          rw [hUU, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
      _ = Uᴴ * ((U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal d * Uᴴ)) * U := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [← hspec, hZ2, Matrix.mul_one, hUU]
  have hd1 : ∀ i, d i = 1 ∨ d i = -1 := by
    intro i
    have h := congrFun (congrFun hdd i) i
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h
    exact mul_self_eq_one_iff.mp h
  refine ⟨{i : n // d i = 1}, inferInstance, inferInstance, U.submatrix id Subtype.val, ?_, ?_⟩
  · rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hUU,
      Matrix.submatrix_one _ Subtype.val_injective]
  · have h1Z : 1 + Z = U * Matrix.diagonal (fun i => 1 + d i) * Uᴴ := by
      rw [← Matrix.diagonal_add, Matrix.diagonal_one, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, hUU', ← hspec]
    rw [h1Z]
    ext x y
    rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
    simp only [Matrix.mul_diagonal, Matrix.submatrix_apply, Matrix.conjTranspose_apply, id_eq]
    rw [← Finset.sum_subtype (Finset.univ.filter fun i => d i = 1) (by simp)
      (fun i => 2 * (U x i * star (U y i))), Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [h]; ring
    · rw [(hd1 i).resolve_left h]; ring

/-! ## Matrices put side by side -/

section SideBySide

variable {n G ι : Type}

/-- The matrix whose columns are those of the matrices `C a`. The column with index `(a, i)` is the
column `i` of `C a`. -/
def sideBySide (C : ι → Matrix n G ℂ) : Matrix n (ι × G) ℂ := Matrix.of fun x p => C p.1 x p.2

/-- The blocks of `Wᴴ M W`, where `W` consists of the matrices `C a` side by side. -/
theorem conjTranspose_mul_mul_sideBySide [Fintype n] (C : ι → Matrix n G ℂ) (M : Matrix n n ℂ)
    (a b : ι) (i j : G) :
    ((sideBySide C)ᴴ * M * sideBySide C) (a, i) (b, j) = ((C a)ᴴ * (M * C b)) i j := by
  rw [← Matrix.mul_assoc]
  rfl

/-- The product `W Wᴴ`, where `W` consists of the matrices `C a` side by side. -/
theorem sideBySide_mul_conjTranspose [Fintype ι] [Fintype G] (C : ι → Matrix n G ℂ) :
    sideBySide C * (sideBySide C)ᴴ = ∑ a, C a * (C a)ᴴ := by
  ext x y
  rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

end SideBySide

/-! ## The unitary -/

/-- If `X` and `Z` are Hermitian, square to `1` and anticommute, then in a suitable orthonormal
basis they are the Pauli matrices of a qubit, tensored with the identity. -/
theorem exists_unitary {n : Type} [Fintype n] [DecidableEq n] {X Z : Matrix n n ℂ}
    (hX : X.IsHermitian) (hZ : Z.IsHermitian) (hX2 : X * X = 1) (hZ2 : Z * Z = 1)
    (hXZ : X * Z = -(Z * X)) :
    ∃ (G : Type) (_ : Fintype G) (_ : DecidableEq G) (W : Matrix n (Fin 2 × G) ℂ),
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ Wᴴ * Z * W = pauliZ ⊗ₖ (1 : Matrix G G ℂ) ∧
        Wᴴ * X * W = pauliX ⊗ₖ (1 : Matrix G G ℂ) := by
  obtain ⟨G, _, _, V, hVV, hVV'⟩ := exists_isometry hZ hZ2
  have hZV : Z * V = V := by
    have h : (2 : ℂ) • V = V + Z * V := by
      calc (2 : ℂ) • V = ((2 : ℂ) • (V * Vᴴ)) * V := by
            rw [Matrix.smul_mul, Matrix.mul_assoc, hVV, Matrix.mul_one]
        _ = V + Z * V := by rw [hVV', Matrix.add_mul, Matrix.one_mul]
    rw [two_smul] at h
    exact (add_left_cancel h).symm
  have hZX : Z * X = -(X * Z) := by rw [hXZ, neg_neg]
  have hZXV : Z * (X * V) = -(X * V) := by
    rw [← Matrix.mul_assoc, hZX, Matrix.neg_mul, Matrix.mul_assoc, hZV]
  have hXXV : X * (X * V) = V := by rw [← Matrix.mul_assoc, hX2, Matrix.one_mul]
  have hVXV : Vᴴ * (X * V) = 0 := by
    have h : Vᴴ * (X * V) = -(Vᴴ * (X * V)) := by
      calc Vᴴ * (X * V) = (Z * V)ᴴ * (X * V) := by rw [hZV]
        _ = Vᴴ * (Z * (X * V)) := by rw [Matrix.conjTranspose_mul, hZ.eq, Matrix.mul_assoc]
        _ = -(Vᴴ * (X * V)) := by rw [hZXV, Matrix.mul_neg]
    exact Matrix.ext fun i j => self_eq_neg.mp (congrFun (congrFun h i) j)
  have hXVV : (X * V)ᴴ * V = 0 := by
    rw [Matrix.conjTranspose_mul, hX.eq, Matrix.mul_assoc, hVXV]
  have hXVXV : (X * V)ᴴ * (X * V) = 1 := by
    rw [Matrix.conjTranspose_mul, hX.eq, Matrix.mul_assoc, hXXV, hVV]
  refine ⟨G, inferInstance, inferInstance, sideBySide ![V, X * V], ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_one (sideBySide ![V, X * V])ᴴ]
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [conjTranspose_mul_mul_sideBySide, Matrix.one_mul]
    fin_cases a <;> fin_cases b <;>
      simp [-Matrix.conjTranspose_mul, hVV, hVXV, hXVV, hXVXV, Matrix.one_apply]
  · have h2 : (2 : ℂ) • (sideBySide ![V, X * V] * (sideBySide ![V, X * V])ᴴ) = (2 : ℂ) • 1 := by
      rw [sideBySide_mul_conjTranspose, Fin.sum_univ_two]
      calc (2 : ℂ) • (V * Vᴴ + X * V * (X * V)ᴴ)
          = (2 : ℂ) • (V * Vᴴ) + X * ((2 : ℂ) • (V * Vᴴ)) * X := by
            rw [smul_add, Matrix.conjTranspose_mul, hX.eq, Matrix.mul_smul, Matrix.smul_mul]
            simp only [Matrix.mul_assoc]
        _ = 1 + Z + (1 - Z) := by
            rw [hVV', Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hX2, hXZ, Matrix.neg_mul,
              Matrix.mul_assoc, hX2, Matrix.mul_one, sub_eq_add_neg]
        _ = (2 : ℂ) • 1 := by rw [two_smul]; abel
    exact smul_right_injective _ (two_ne_zero' ℂ) h2
  · ext ⟨a, i⟩ ⟨b, j⟩
    rw [conjTranspose_mul_mul_sideBySide]
    fin_cases a <;> fin_cases b <;>
      simp [-Matrix.conjTranspose_mul, hZV, hZXV, hVV, hVXV, hXVV, hXVXV, pauliZ]
  · ext ⟨a, i⟩ ⟨b, j⟩
    rw [conjTranspose_mul_mul_sideBySide]
    fin_cases a <;> fin_cases b <;>
      simp [-Matrix.conjTranspose_mul, hXXV, hVV, hVXV, hXVV, hXVXV, pauliX]

/-! ## The commutant of the Pauli matrices of the first factor -/

/-- If `W Wᴴ = 1`, then conjugation with `W` maps commuting matrices to commuting matrices. -/
theorem conj_mul_conj_comm {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
    {W : Matrix n m ℂ} (hW : W * Wᴴ = 1) {A B : Matrix n n ℂ} (h : A * B = B * A) :
    (Wᴴ * A * W) * (Wᴴ * B * W) = (Wᴴ * B * W) * (Wᴴ * A * W) := by
  have key : ∀ S T : Matrix n n ℂ, (Wᴴ * S * W) * (Wᴴ * T * W) = Wᴴ * (S * T) * W := by
    intro S T
    calc (Wᴴ * S * W) * (Wᴴ * T * W) = Wᴴ * S * (W * Wᴴ) * T * W := by
          simp only [Matrix.mul_assoc]
      _ = Wᴴ * (S * T) * W := by rw [hW, Matrix.mul_one, Matrix.mul_assoc Wᴴ S T]
  rw [key, key, h]

/-- A matrix on `ℂ² ⊗ ℂᴳ` that commutes with the Pauli matrices `Z` and `X` of the first factor acts
on the second factor only. -/
theorem exists_eq_one_kronecker {G : Type} [Fintype G] [DecidableEq G]
    {A : Matrix (Fin 2 × G) (Fin 2 × G) ℂ}
    (hZ : A * (pauliZ ⊗ₖ (1 : Matrix G G ℂ)) = (pauliZ ⊗ₖ (1 : Matrix G G ℂ)) * A)
    (hX : A * (pauliX ⊗ₖ (1 : Matrix G G ℂ)) = (pauliX ⊗ₖ (1 : Matrix G G ℂ)) * A) :
    ∃ q : Matrix G G ℂ, A = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ q := by
  have h01 : ∀ i j, A (0, i) (1, j) = 0 := by
    intro i j
    have h := congrFun (congrFun hZ (0, i)) (1, j)
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, pauliZ, Matrix.one_apply, neg_eq_self] using h
  have h10 : ∀ i j, A (1, i) (0, j) = 0 := by
    intro i j
    have h := congrFun (congrFun hZ (1, i)) (0, j)
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, pauliZ, Matrix.one_apply, self_eq_neg] using h
  have h11 : ∀ i j, A (0, i) (0, j) = A (1, i) (1, j) := by
    intro i j
    have h := congrFun (congrFun hX (0, i)) (1, j)
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, pauliX, Matrix.one_apply] using h
  refine ⟨Matrix.of fun i j => A (0, i) (0, j), ?_⟩
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;> simp [h01, h10, h11]

end SharedBath.AnticommutingPair
