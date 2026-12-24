import SharedBath.Bath
import SharedBath.HilbertSchmidt
import SharedBath.Diagonalization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Commutators with the time evolution

For a Hermitian matrix `H` the matrix `U_t = e^{-itH}` is unitary, and
`‖U_t Y - Y U_t‖₂ ≤ |t| ‖H Y - Y H‖₂` for every matrix `Y`, in the Hilbert–Schmidt norm
(`hs_commutator_evolution_le`). In an eigenbasis of `H` this holds entry by entry, since
`|e^{-itE} - e^{-itE'}| ≤ |t| |E - E'|`.
-/

noncomputable section

namespace SharedBath.Evolution

open scoped Matrix
open HilbertSchmidt Diagonalization

variable {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}

/-- The time evolution in the eigenbasis of `H`. -/
lemma evolution_eq (hH : H.IsHermitian) (t : ℝ) :
    evolution H t = eigU hH * Matrix.diagonal
      (fun i => Complex.exp (-(Complex.I * (t : ℂ)) * hH.eigenvalues i)) * (eigU hH)ᴴ :=
  exp_smul_eq hH _

/-- The time evolution is unitary. -/
lemma evolution_mul_conjTranspose (hH : H.IsHermitian) (t : ℝ) :
    evolution H t * (evolution H t)ᴴ = 1 := by
  have h : (evolution H t)ᴴ = eigU hH * Matrix.diagonal
      (fun i => Complex.exp (Complex.I * (t : ℂ) * hH.eigenvalues i)) * (eigU hH)ᴴ := by
    rw [evolution_eq hH]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 3
    ext i
    simp [← Complex.exp_conj]
  rw [h, evolution_eq hH, conj_diagonal_mul hH]
  have h1 : (fun i => Complex.exp (-(Complex.I * (t : ℂ)) * hH.eigenvalues i) *
      Complex.exp (Complex.I * (t : ℂ) * hH.eigenvalues i)) = fun _ => (1 : ℂ) := by
    ext i
    rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
  rw [h1, Matrix.diagonal_one, Matrix.mul_one, eigU_mul_conjTranspose]

/-- The time evolution is unitary. -/
lemma evolution_conjTranspose_mul (hH : H.IsHermitian) (t : ℝ) :
    (evolution H t)ᴴ * evolution H t = 1 :=
  mul_eq_one_comm.1 (evolution_mul_conjTranspose hH t)

/-- A matrix that commutes with `H` commutes with the time evolution. -/
lemma mul_evolution_comm {B : Matrix n n ℂ} (hB : B * H = H * B) (t : ℝ) :
    B * evolution H t = evolution H t * B :=
  ((show Commute B H from hB).smul_right _).exp_right

/-- The Hilbert–Schmidt norm of a commutator in the eigenbasis of `H`. -/
lemma hs_commutator_sq (hH : H.IsHermitian) (d : n → ℂ) (Y : Matrix n n ℂ) :
    hs (eigU hH * Matrix.diagonal d * (eigU hH)ᴴ * Y - Y * (eigU hH * Matrix.diagonal d *
      (eigU hH)ᴴ)) ^ 2 = ∑ i, ∑ j, ‖(d i - d j) * ((eigU hH)ᴴ * Y * eigU hH) i j‖ ^ 2 := by
  have hU := eigU_conjTranspose_mul hH
  have hU' := eigU_mul_conjTranspose hH
  have h : eigU hH * Matrix.diagonal d * (eigU hH)ᴴ * Y - Y * (eigU hH * Matrix.diagonal d *
      (eigU hH)ᴴ) = eigU hH * (Matrix.diagonal d * ((eigU hH)ᴴ * Y * eigU hH) -
        ((eigU hH)ᴴ * Y * eigU hH) * Matrix.diagonal d) * (eigU hH)ᴴ := by
    have h1 : eigU hH * (Matrix.diagonal d * ((eigU hH)ᴴ * Y * eigU hH) -
        ((eigU hH)ᴴ * Y * eigU hH) * Matrix.diagonal d) * (eigU hH)ᴴ =
        eigU hH * Matrix.diagonal d * (eigU hH)ᴴ * Y * (eigU hH * (eigU hH)ᴴ) -
          (eigU hH * (eigU hH)ᴴ) * Y * (eigU hH * Matrix.diagonal d * (eigU hH)ᴴ) := by
      noncomm_ring
    rw [h1, hU', Matrix.mul_one, Matrix.one_mul]
  rw [h, hs_mul_coisometry (by simpa using hU), hs_isometry_mul hU, hs_sq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  congr 2
  ring

lemma norm_exp_sub_exp_le (t x y : ℝ) :
    ‖Complex.exp (-(Complex.I * (t : ℂ)) * x) - Complex.exp (-(Complex.I * (t : ℂ)) * y)‖ ≤
      |t| * ‖(x : ℂ) - (y : ℂ)‖ := by
  have h : Complex.exp (-(Complex.I * (t : ℂ)) * x) - Complex.exp (-(Complex.I * (t : ℂ)) * y) =
      Complex.exp ((-(t * y) : ℝ) * Complex.I) *
        (Complex.exp (Complex.I * ((-(t * (x - y)) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2 <;> push_cast <;> ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [norm_neg, norm_mul, Real.norm_eq_abs, ← Complex.ofReal_sub, Complex.norm_real]

/-- The commutator with `e^{-itH}` is at most `|t|` times the commutator with `H`. -/
lemma hs_commutator_evolution_le (hH : H.IsHermitian) (t : ℝ) (Y : Matrix n n ℂ) :
    hs (evolution H t * Y - Y * evolution H t) ≤ |t| * hs (H * Y - Y * H) := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (abs_nonneg t) (hs_nonneg _))
  have h1 : hs (H * Y - Y * H) ^ 2 = ∑ i, ∑ j, ‖((hH.eigenvalues i : ℂ) - hH.eigenvalues j) *
      ((eigU hH)ᴴ * Y * eigU hH) i j‖ ^ 2 := by
    rw [← hs_commutator_sq hH, ← eq_conj_diagonal hH]
  rw [mul_pow, h1, evolution_eq hH, hs_commutator_sq hH, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow, norm_mul, norm_mul, ← mul_assoc]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (norm_exp_sub_exp_le t _ _) (norm_nonneg _)) 2

end SharedBath.Evolution
