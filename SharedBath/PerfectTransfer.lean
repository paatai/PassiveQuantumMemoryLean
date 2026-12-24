import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Perfect transfer along a chain

A particle on the chain `0, 1, …, l` that hops between `x` and `x + 1` with the amplitude
`√((x + 1) (l - x))` moves in the time `π / 2` from `x` to `l - x`, exactly and for all `x` at once
(`exp_transferMatrix`).

The proof diagonalizes the hopping matrix `T`. For `j ≤ l` let `c_j x` be the coefficient of `X ^ x`
in the polynomial `p_j = (1 + X) ^ j (1 - X) ^ (l - j)`. The differential equation
`(1 - X ^ 2) p_j' = (2 j - l - l X) p_j` says that `v_j x = √(x! (l - x)!) c_j x` is an eigenvector
of `T` with the eigenvalue `2 j - l`. The symmetry `X ^ l p_j (1 / X) = (-1) ^ (l - j) p_j` says
that the reflection `x ↦ l - x` multiplies `v_j` by `(-1) ^ (l - j)`. The number
`exp (-i (π / 2) (2 j - l)) = (-i) ^ l (-1) ^ (l - j)` is therefore the eigenvalue of `v_j` for
both sides of the claim, and the `l + 1` vectors `v_j` form a basis.
-/

noncomputable section

namespace SharedBath

open scoped Matrix.Norms.L2Operator

/-- The matrix with the entries `√((x + 1) (l - x))` between the positions `x` and `x + 1`. -/
def transferMatrix (l : ℕ) : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ := fun x y =>
  if y.val = x.val + 1 then (Real.sqrt ((x.val + 1) * (l - x.val)) : ℂ)
  else if x.val = y.val + 1 then (Real.sqrt ((y.val + 1) * (l - y.val)) : ℂ) else 0

namespace PerfectTransfer

open Polynomial

/-! ## The polynomials -/

/-- The polynomial `(1 + X) ^ j (1 - X) ^ (l - j)`. -/
def poly (l j : ℕ) : ℂ[X] := (1 + X) ^ j * (1 - X) ^ (l - j)

/-- The derivative of a power, multiplied by the base. -/
lemma mul_derivative_pow (u : ℂ[X]) (n : ℕ) :
    u * derivative (u ^ n) = (n : ℂ[X]) * derivative u * u ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow_succ, pow_succ]
    simp only [map_add, map_natCast, map_one]
    push_cast
    ring

/-- The differential equation of the polynomial `(1 + X) ^ j (1 - X) ^ (l - j)`. -/
lemma poly_derivative {l j : ℕ} (hj : j ≤ l) :
    derivative (poly l j) - X * (X * derivative (poly l j)) =
      C (2 * (j : ℂ) - l) * poly l j - C (l : ℂ) * (X * poly l j) := by
  have h1 := mul_derivative_pow (1 + X) j
  have h2 := mul_derivative_pow (1 - X) (l - j)
  have h3 : ((l - j : ℕ) : ℂ[X]) = (l : ℂ[X]) - j := by
    rw [Nat.cast_sub hj]
  simp only [map_add, map_sub, derivative_X, derivative_one, zero_add, zero_sub] at h1 h2
  rw [h3] at h2
  have h4 : derivative (poly l j) - X * (X * derivative (poly l j)) =
      (1 - X) * (1 - X) ^ (l - j) * ((1 + X) * derivative ((1 + X : ℂ[X]) ^ j)) +
        (1 + X) * (1 + X) ^ j * ((1 - X) * derivative ((1 - X : ℂ[X]) ^ (l - j))) := by
    rw [poly, derivative_mul]
    ring
  rw [h4, h1, h2, poly]
  simp only [map_sub, map_mul, map_natCast, map_ofNat]
  ring

/-- The recursion of the coefficients of `(1 + X) ^ j (1 - X) ^ (l - j)` at the constant term. -/
lemma coeff_poly_zero_eq {l j : ℕ} (hj : j ≤ l) :
    (poly l j).coeff 1 = (2 * (j : ℂ) - l) * (poly l j).coeff 0 := by
  have h := congrArg (fun p : ℂ[X] => p.coeff 0) (poly_derivative hj)
  simpa [coeff_derivative, coeff_sub, coeff_C_mul] using h

/-- The recursion of the coefficients of `(1 + X) ^ j (1 - X) ^ (l - j)`. -/
lemma coeff_poly_succ_eq {l j : ℕ} (hj : j ≤ l) (x : ℕ) :
    ((x : ℂ) + 2) * (poly l j).coeff (x + 2) + ((l : ℂ) - x) * (poly l j).coeff x =
      (2 * (j : ℂ) - l) * (poly l j).coeff (x + 1) := by
  have h := congrArg (fun p : ℂ[X] => p.coeff (x + 1)) (poly_derivative hj)
  have h5 : (X * derivative (poly l j)).coeff x = x * (poly l j).coeff x := by
    cases x with
    | zero => simp
    | succ x =>
      rw [coeff_X_mul, coeff_derivative]
      push_cast
      ring
  simp only [coeff_sub, coeff_C_mul, coeff_X_mul, coeff_derivative, h5] at h
  push_cast at h
  linear_combination h

lemma natDegree_one_add_X_le : (1 + X : ℂ[X]).natDegree ≤ 1 := by
  compute_degree

lemma natDegree_one_sub_X_le : (1 - X : ℂ[X]).natDegree ≤ 1 := by
  compute_degree

lemma natDegree_pow_le {u : ℂ[X]} (hu : u.natDegree ≤ 1) (n : ℕ) : (u ^ n).natDegree ≤ n :=
  (natDegree_pow_le_of_le n hu).trans_eq (mul_one n)

/-- The reflection of the coefficients of a power of a linear polynomial. -/
lemma reflect_pow {u : ℂ[X]} (hu : u.natDegree ≤ 1) (n : ℕ) :
    reflect n (u ^ n) = (reflect 1 u) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, reflect_mul _ _ (natDegree_pow_le hu n) hu, ih, pow_succ]

/-- The reflection of the coefficients multiplies `(1 + X) ^ j (1 - X) ^ (l - j)` by a sign. -/
lemma reflect_poly {l j : ℕ} (hj : j ≤ l) :
    reflect l (poly l j) = C ((-1) ^ (l - j)) * poly l j := by
  have h1 : reflect 1 (1 + X : ℂ[X]) = 1 + X := by
    rw [reflect_add, reflect_one_X, ← C_1, reflect_C]
    simp [add_comm]
  have h2 : reflect 1 (1 - X : ℂ[X]) = -1 * (1 - X) := by
    rw [reflect_sub, reflect_one_X, ← C_1, reflect_C]
    simp
  have h3 : reflect l (poly l j) =
      reflect j ((1 + X : ℂ[X]) ^ j) * reflect (l - j) ((1 - X : ℂ[X]) ^ (l - j)) := by
    have h := reflect_mul _ _ (natDegree_pow_le natDegree_one_add_X_le j)
      (natDegree_pow_le natDegree_one_sub_X_le (l - j))
    rwa [Nat.add_sub_cancel' hj] at h
  rw [h3, reflect_pow natDegree_one_add_X_le, reflect_pow natDegree_one_sub_X_le, h1, h2, mul_pow,
    poly]
  simp only [map_pow, map_neg, map_one]
  ring

/-- The coefficients at `x` and at `l - x` agree up to a sign that does not depend on `x`. -/
lemma coeff_poly_sub {l j x : ℕ} (hj : j ≤ l) (hx : x ≤ l) :
    (poly l j).coeff (l - x) = (-1) ^ (l - j) * (poly l j).coeff x := by
  have h := congrArg (fun p : ℂ[X] => p.coeff x) (reflect_poly hj)
  simpa only [coeff_reflect, revAt_le hx, coeff_C_mul] using h

/-- The degree of `(1 + X) ^ j (1 - X) ^ (l - j)` is at most `l`. -/
lemma coeff_poly_of_lt {l j : ℕ} (hj : j ≤ l) : (poly l j).coeff (l + 1) = 0 := by
  refine coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le ?_)
  refine natDegree_mul_le.trans ?_
  have h1 := natDegree_pow_le natDegree_one_add_X_le j
  have h2 := natDegree_pow_le natDegree_one_sub_X_le (l - j)
  omega

lemma coeff_poly_zero (l j : ℕ) : (poly l j).coeff 0 = 1 := by
  simp [poly, coeff_zero_eq_eval_zero]

/-! ## The eigenvectors -/

/-- The weight `√(x! (l - x)!)`. -/
def weight (l x : ℕ) : ℝ := Real.sqrt ((x.factorial : ℝ) * ((l - x).factorial : ℝ))

lemma weight_pos (l x : ℕ) : 0 < weight l x := by
  unfold weight
  positivity

/-- The weight is invariant under the reflection `x ↦ l - x`. -/
lemma weight_sub {l x : ℕ} (hx : x ≤ l) : weight l (l - x) = weight l x := by
  rw [weight, weight, Nat.sub_sub_self hx, mul_comm]

/-- The amplitude between `x` and `x + 1` times the weight of `x + 1`. -/
lemma sqrt_mul_weight_succ {l x : ℕ} (hx : x < l) :
    Real.sqrt (((x : ℝ) + 1) * ((l : ℝ) - x)) * weight l (x + 1) = ((x : ℝ) + 1) * weight l x := by
  obtain ⟨m, rfl⟩ : ∃ m, l = x + 1 + m := ⟨l - (x + 1), by omega⟩
  have h1 : x + 1 + m - (x + 1) = m := by omega
  have h2 : x + 1 + m - x = m + 1 := by omega
  have h3 : (0 : ℝ) ≤ (x : ℝ) + 1 := by positivity
  rw [weight, weight, h1, h2, ← Real.sqrt_mul' _ (by positivity)]
  rw [show ((x : ℝ) + 1) * (((x + 1 + m : ℕ) : ℝ) - x) * (((x + 1).factorial : ℝ) * m.factorial) =
      ((x : ℝ) + 1) ^ 2 * ((x.factorial : ℝ) * ((m + 1).factorial : ℝ)) by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq h3]

/-- The amplitude between `x` and `x + 1` times the weight of `x`. -/
lemma sqrt_mul_weight {l x : ℕ} (hx : x < l) :
    Real.sqrt (((x : ℝ) + 1) * ((l : ℝ) - x)) * weight l x = ((l : ℝ) - x) * weight l (x + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = x + 1 + m := ⟨l - (x + 1), by omega⟩
  have h1 : x + 1 + m - (x + 1) = m := by omega
  have h2 : x + 1 + m - x = m + 1 := by omega
  have h4 : ((x + 1 + m : ℕ) : ℝ) - x = (m : ℝ) + 1 := by push_cast; ring
  have h3 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  rw [weight, weight, h1, h2, h4, ← Real.sqrt_mul' _ (by positivity)]
  rw [show ((x : ℝ) + 1) * ((m : ℝ) + 1) * ((x.factorial : ℝ) * (m + 1).factorial) =
      ((m : ℝ) + 1) ^ 2 * (((x + 1).factorial : ℝ) * (m.factorial : ℝ)) by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq h3]

/-- The hopping matrix applied to a function `f`: only the two neighbours of a position `x`
contribute. The amplitude towards `l + 1` vanishes. -/
lemma sum_transferMatrix_mul {l : ℕ} (f : ℕ → ℂ) (x : Fin (l + 1)) :
    ∑ y : Fin (l + 1), transferMatrix l x y * f y =
      Real.sqrt (((x : ℕ) + 1) * ((l : ℝ) - (x : ℕ))) * f (x + 1) +
        ∑ y ∈ Finset.range (l + 1), if (x : ℕ) = y + 1 then
          Real.sqrt (((y : ℝ) + 1) * ((l : ℝ) - y)) * f y else 0 := by
  have h1 : ∀ y : ℕ, (if y = (x : ℕ) + 1 then
      (Real.sqrt (((x : ℕ) + 1) * ((l : ℝ) - (x : ℕ))) : ℂ)
      else if (x : ℕ) = y + 1 then (Real.sqrt (((y : ℝ) + 1) * ((l : ℝ) - y)) : ℂ) else 0) * f y =
      (if y = (x : ℕ) + 1 then
        (Real.sqrt (((x : ℕ) + 1) * ((l : ℝ) - (x : ℕ))) : ℂ) * f ((x : ℕ) + 1) else 0) +
      if (x : ℕ) = y + 1 then (Real.sqrt (((y : ℝ) + 1) * ((l : ℝ) - y)) : ℂ) * f y else 0 := by
    intro y
    by_cases hy : y = (x : ℕ) + 1
    · have hy' : (x : ℕ) ≠ y + 1 := by omega
      rw [ite_eq_left hy, ite_eq_left hy, ite_eq_right hy', add_zero, hy]
    · rw [ite_eq_right hy, ite_eq_right hy, zero_add, ite_mul, zero_mul]
  have h2 := Fin.sum_univ_eq_sum_range (fun y : ℕ => (if y = (x : ℕ) + 1 then
      (Real.sqrt (((x : ℕ) + 1) * ((l : ℝ) - (x : ℕ))) : ℂ)
      else if (x : ℕ) = y + 1 then (Real.sqrt (((y : ℝ) + 1) * ((l : ℝ) - y)) : ℂ) else 0) * f y)
    (l + 1)
  refine h2.trans ?_
  rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_add_distrib, Finset.sum_ite_eq']
  congr 1
  by_cases hx : (x : ℕ) + 1 ∈ Finset.range (l + 1)
  · rw [ite_eq_left hx]
  · have hx' : (x : ℕ) = l := by
      have h3 := x.isLt
      rw [Finset.mem_range] at hx
      omega
    rw [ite_eq_right hx, hx', sub_self, mul_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]

/-- The vector `v_j x = √(x! (l - x)!) c_j x`. -/
def vec (l j x : ℕ) : ℂ := weight l x * (poly l j).coeff x

/-- The vector `v_j` is an eigenvector of the hopping matrix with the eigenvalue `2 j - l`. -/
lemma sum_transferMatrix_mul_vec {l j : ℕ} (hj : j ≤ l) (x : Fin (l + 1)) :
    ∑ y : Fin (l + 1), transferMatrix l x y * vec l j y = (2 * (j : ℂ) - l) * vec l j x := by
  rw [sum_transferMatrix_mul]
  obtain ⟨x, hx⟩ := x
  dsimp only
  have h1 : (Real.sqrt (((x : ℕ) + 1) * ((l : ℝ) - (x : ℕ))) : ℂ) * vec l j (x + 1) =
      ((x : ℂ) + 1) * weight l x * (poly l j).coeff (x + 1) := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hlt | rfl
    · have h := congrArg (fun r : ℝ => (r : ℂ)) (sqrt_mul_weight_succ hlt)
      push_cast at h
      rw [vec, ← mul_assoc, h]
    · rw [coeff_poly_of_lt hj, sub_self, mul_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul,
        mul_zero]
  rw [h1]
  cases x with
  | zero =>
    rw [Finset.sum_eq_zero fun y _ => ite_eq_right (by omega), add_zero, vec, zero_add,
      coeff_poly_zero_eq hj]
    push_cast
    ring
  | succ x =>
    have hxl : x < l := by omega
    have h2 : ∑ y ∈ Finset.range (l + 1), (if x + 1 = y + 1 then
        (Real.sqrt (((y : ℝ) + 1) * ((l : ℝ) - y)) : ℂ) * vec l j y else 0) =
        ((l : ℂ) - x) * weight l (x + 1) * (poly l j).coeff x := by
      rw [Finset.sum_eq_single x]
      · have h := congrArg (fun r : ℝ => (r : ℂ)) (sqrt_mul_weight hxl)
        push_cast at h
        rw [ite_eq_left rfl, vec, ← mul_assoc, h]
      · exact fun y _ hy => ite_eq_right (by omega)
      · exact fun h => absurd (Finset.mem_range.2 (by omega)) h
    rw [h2, vec]
    have h3 := coeff_poly_succ_eq hj x
    push_cast
    linear_combination (weight l (x + 1) : ℂ) * h3

/-- The reflection `x ↦ l - x` multiplies `v_j` by `(-1) ^ (l - j)`. -/
lemma vec_sub {l j x : ℕ} (hj : j ≤ l) (hx : x ≤ l) :
    vec l j (l - x) = (-1) ^ (l - j) * vec l j x := by
  rw [vec, vec, weight_sub hx, coeff_poly_sub hj hx]
  ring

lemma vec_zero_ne_zero (l j : ℕ) : vec l j 0 ≠ 0 := by
  rw [vec, coeff_poly_zero, mul_one]
  exact Complex.ofReal_ne_zero.2 (weight_pos l 0).ne'

/-! ## The basis of eigenvectors -/

/-- The matrix whose columns are the eigenvectors `v_j`. -/
def eigenMatrix (l : ℕ) : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ := fun x j => vec l j x

/-- The eigenvalue `2 j - l`. -/
def eigenvalue (l : ℕ) (j : Fin (l + 1)) : ℂ := 2 * ((j : ℕ) : ℂ) - l

/-- The hopping matrix is diagonal in the basis of the vectors `v_j`. -/
lemma transferMatrix_mul_eigenMatrix (l : ℕ) :
    transferMatrix l * eigenMatrix l = eigenMatrix l * Matrix.diagonal (eigenvalue l) := by
  ext x j
  rw [Matrix.mul_apply, Matrix.mul_diagonal, mul_comm]
  exact sum_transferMatrix_mul_vec (Nat.lt_succ_iff.1 j.isLt) x

/-- The vectors `v_j` form a basis, because their eigenvalues are distinct. -/
lemma isUnit_eigenMatrix (l : ℕ) : IsUnit (eigenMatrix l) := by
  rw [← Matrix.linearIndependent_col_iff_isUnit]
  refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' (transferMatrix l))
    (eigenvalue l) (fun i j h => ?_) _ fun j => ?_
  · rw [eigenvalue, eigenvalue, sub_left_inj, mul_right_inj' two_ne_zero, Nat.cast_inj] at h
    exact Fin.ext h
  · rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    refine ⟨?_, fun h => vec_zero_ne_zero l j (congrFun h 0)⟩
    funext x
    exact sum_transferMatrix_mul_vec (Nat.lt_succ_iff.1 j.isLt) x

/-- The reflection of the chain, with the phase `(-i) ^ l`. -/
def reflection (l : ℕ) : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ := fun x y =>
  if x.val + y.val = l then (-Complex.I) ^ l else 0

/-- The time evolution multiplies `v_j` by the same number as the reflection with its phase. -/
lemma exp_eigenvalue (l : ℕ) (j : Fin (l + 1)) :
    Complex.exp (-(Complex.I * (Real.pi / 2)) * eigenvalue l j) =
      (-Complex.I) ^ l * (-1) ^ (l - (j : ℕ)) := by
  have hj : (j : ℕ) ≤ l := Nat.lt_succ_iff.1 j.isLt
  have h1 : -(Complex.I * (Real.pi / 2)) * eigenvalue l j =
      (l : ℂ) * -(Real.pi / 2 * Complex.I) + ((l - (j : ℕ) : ℕ) : ℂ) * (Real.pi * Complex.I) := by
    rw [eigenvalue, Nat.cast_sub hj]
    ring
  have h2 : Complex.exp (-(Real.pi / 2 * Complex.I)) = -Complex.I := by
    rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [h1, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_pi_mul_I, h2]

/-- The reflection is diagonal in the basis of the vectors `v_j`. -/
lemma reflection_mul_eigenMatrix (l : ℕ) :
    reflection l * eigenMatrix l = eigenMatrix l *
      Matrix.diagonal fun j : Fin (l + 1) => (-Complex.I) ^ l * (-1) ^ (l - (j : ℕ)) := by
  ext x j
  have hx : (x : ℕ) ≤ l := Nat.lt_succ_iff.1 x.isLt
  have hj : (j : ℕ) ≤ l := Nat.lt_succ_iff.1 j.isLt
  rw [Matrix.mul_apply, Matrix.mul_diagonal,
    Finset.sum_eq_single (⟨l - x, by omega⟩ : Fin (l + 1))]
  · have h1 : (x : ℕ) + (l - x) = l := by omega
    simp only [reflection, eigenMatrix]
    rw [ite_eq_left h1, vec_sub hj hx]
    ring
  · intro y _ hy
    have h1 : (x : ℕ) + y ≠ l := fun h => hy (Fin.ext (by dsimp only; omega))
    simp only [reflection]
    rw [ite_eq_right h1, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

end PerfectTransfer

open PerfectTransfer in
/-- Perfect transfer: in the time `π / 2` the position `x` moves to `l - x`, with the phase
`(-i) ^ l`. -/
theorem exp_transferMatrix (l : ℕ) :
    NormedSpace.exp (-(Complex.I * (Real.pi / 2)) • transferMatrix l) =
      fun x y => if x.val + y.val = l then (-Complex.I) ^ l else 0 := by
  have hW := isUnit_eigenMatrix l
  have hW' : IsUnit (eigenMatrix l).det := (Matrix.isUnit_iff_isUnit_det _).1 hW
  have hT : transferMatrix l =
      eigenMatrix l * Matrix.diagonal (eigenvalue l) * (eigenMatrix l)⁻¹ := by
    rw [← transferMatrix_mul_eigenMatrix, Matrix.mul_nonsing_inv_cancel_right _ _ hW']
  have hR : reflection l = eigenMatrix l *
      (Matrix.diagonal fun j : Fin (l + 1) => (-Complex.I) ^ l * (-1) ^ (l - (j : ℕ))) *
        (eigenMatrix l)⁻¹ := by
    rw [← reflection_mul_eigenMatrix, Matrix.mul_nonsing_inv_cancel_right _ _ hW']
  change _ = reflection l
  rw [hR, hT, ← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.exp_conj _ _ hW, ← Matrix.diagonal_smul,
    Matrix.exp_diagonal]
  congr 3
  funext j
  rw [← exp_eigenvalue, Pi.coe_exp, Complex.exp_eq_exp_ℂ, Pi.smul_apply, smul_eq_mul]

end SharedBath
