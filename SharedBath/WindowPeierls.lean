import SharedBath.Syndrome
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The Peierls–Bogoliubov inequality

For self-adjoint matrices `A` and `B`, if `Tr (exp A * B) ≥ c * Tr (exp A)`, then
`Tr (exp (A + B)) ≥ exp c * Tr (exp A)`. The proof uses the tangent lines of the exponential
function in the eigenbasis of `A`.

The file also contains elementary facts about exponentials of self-adjoint matrices.
-/

noncomputable section

namespace SharedBath.Window

open scoped Matrix ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The exponential commutes with conjugation by a unitary matrix. -/
theorem exp_unitary_conj {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (X : Matrix n n ℂ) :
    NormedSpace.exp (U * X * Uᴴ) = U * NormedSpace.exp X * Uᴴ := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  have h := Matrix.exp_conj U X (IsUnit.of_mul_eq_one _ hU')
  rwa [Matrix.inv_eq_right_inv hU'] at h

theorem exp_unitary_conj' {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (X : Matrix n n ℂ) :
    NormedSpace.exp (Uᴴ * X * U) = Uᴴ * NormedSpace.exp X * U := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  have h := exp_unitary_conj (U := Uᴴ) (by rwa [Matrix.conjTranspose_conjTranspose]) X
  rwa [Matrix.conjTranspose_conjTranspose] at h

/-- The trace is invariant under conjugation by a unitary matrix. -/
theorem trace_unitary_conj {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (X : Matrix n n ℂ) :
    (U * X * Uᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, hU, one_mul]

theorem trace_unitary_conj' {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (X : Matrix n n ℂ) :
    (Uᴴ * X * U).trace = X.trace := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  rw [Matrix.trace_mul_comm, ← mul_assoc, hU', one_mul]

/-- The spectral theorem in the form that is used below. -/
theorem exists_diagonal {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    ∃ (U : Matrix n n ℂ) (d : n → ℝ), Uᴴ * U = 1 ∧
      X = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := by
  refine ⟨hX.eigenvectorUnitary, hX.eigenvalues, ?_, ?_⟩
  · exact Unitary.coe_star_mul_self hX.eigenvectorUnitary
  · have h := hX.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h

theorem exp_diagonal_ofReal (d : n → ℝ) :
    NormedSpace.exp (Matrix.diagonal fun i => (d i : ℂ)) =
      Matrix.diagonal fun i => (Real.exp (d i) : ℂ) := by
  rw [Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

/-- The exponential function of a self-adjoint matrix lies above its tangent at `0`. -/
theorem posSemidef_exp_sub {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    (NormedSpace.exp X - 1 - X).PosSemidef := by
  obtain ⟨U, d, hU, rfl⟩ := exists_diagonal hX
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  have h : NormedSpace.exp (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) - 1 -
      U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ =
      U * Matrix.diagonal (fun i => ((Real.exp (d i) - 1 - d i : ℝ) : ℂ)) * Uᴴ := by
    rw [exp_unitary_conj hU, exp_diagonal_ofReal]
    have : (Matrix.diagonal fun i => ((Real.exp (d i) - 1 - d i : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => (Real.exp (d i) : ℂ)) - 1 -
          Matrix.diagonal (fun i => (d i : ℂ)) := by
      rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.diagonal_sub]
      congr 1
      funext i
      push_cast
      ring
    rw [this, mul_sub, mul_sub, sub_mul, sub_mul, mul_one, hU']
  rw [h]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
  refine Matrix.PosSemidef.diagonal fun i => ?_
  exact Complex.zero_le_real.2 (by linarith [Real.add_one_le_exp (d i)])

/-- The exponential of a self-adjoint matrix is positive definite. -/
theorem posDef_exp {X : Matrix n n ℂ} (hX : X.IsHermitian) : (NormedSpace.exp X).PosDef := by
  obtain ⟨U, d, hU, rfl⟩ := exists_diagonal hX
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  rw [exp_unitary_conj hU, exp_diagonal_ofReal]
  have h1 : (Matrix.diagonal fun i => (Real.exp (d i) : ℂ)).PosDef :=
    Matrix.PosDef.diagonal fun i => Complex.zero_lt_real.2 (Real.exp_pos _)
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff (IsUnit.of_mul_eq_one _ hU')).2 h1

/-- The trace of the exponential of a self-adjoint matrix is positive. -/
theorem trace_exp_re_pos [Nonempty n] {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    0 < (NormedSpace.exp X).trace.re :=
  (Complex.pos_iff.1 (posDef_exp hX).trace_pos).1

/-- A diagonal entry of the exponential lies above every tangent line of the exponential function
at the diagonal entry of the matrix. -/
theorem le_exp_diag_re {X : Matrix n n ℂ} (hX : X.IsHermitian) (t : ℝ) (i : n) :
    Real.exp t * (1 + (X i i).re - t) ≤ (NormedSpace.exp X i i).re := by
  have h1 : ((t : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal]
  have h2 : NormedSpace.exp X =
      (Real.exp t : ℂ) • NormedSpace.exp (X - (t : ℂ) • (1 : Matrix n n ℂ)) := by
    have hc : Commute ((t : ℂ) • (1 : Matrix n n ℂ)) (X - (t : ℂ) • (1 : Matrix n n ℂ)) :=
      (Commute.one_left _).smul_left _
    have h3 := Matrix.exp_add_of_commute _ _ hc
    have h4 : NormedSpace.exp ((t : ℂ) • (1 : Matrix n n ℂ)) = (Real.exp t : ℂ) • 1 := by
      have := exp_diagonal_ofReal (n := n) fun _ => t
      rw [← Matrix.smul_one_eq_diagonal, ← Matrix.smul_one_eq_diagonal] at this
      exact this
    rw [add_sub_cancel, h4, smul_mul_assoc, one_mul] at h3
    exact h3
  have h5 := (Complex.nonneg_iff.1 ((posSemidef_exp_sub (hX.sub h1)).diag_nonneg (i := i))).1
  have h6 : (NormedSpace.exp X i i).re =
      Real.exp t * (NormedSpace.exp (X - (t : ℂ) • (1 : Matrix n n ℂ)) i i).re := by
    conv_lhs => rw [h2]
    rw [Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
  rw [h6]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos t).le
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Complex.sub_re, Complex.one_re, Complex.ofReal_re] at h5
  linarith

/-- The Peierls–Bogoliubov inequality. -/
theorem peierls_bogoliubov {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {c : ℝ}
    (hc : c * (NormedSpace.exp A).trace.re ≤ (NormedSpace.exp A * B).trace.re) :
    Real.exp c * (NormedSpace.exp A).trace.re ≤ (NormedSpace.exp (A + B)).trace.re := by
  obtain ⟨U, a, hU, rfl⟩ := exists_diagonal hA
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  set B' := Uᴴ * B * U with hB'
  have hBB' : B = U * B' * Uᴴ := by
    rw [hB', ← mul_assoc, ← mul_assoc, hU', one_mul, mul_assoc, hU', mul_one]
  have hB'h : B'.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul U hB
  have e1 : (NormedSpace.exp (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ)).trace.re =
      ∑ i, Real.exp (a i) := by
    rw [exp_unitary_conj hU, trace_unitary_conj hU, exp_diagonal_ofReal, Matrix.trace_diagonal,
      Complex.re_sum]
    rfl
  have e2 : (NormedSpace.exp (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ) * B).trace.re =
      ∑ i, Real.exp (a i) * (B' i i).re := by
    rw [exp_unitary_conj hU, exp_diagonal_ofReal]
    have : U * Matrix.diagonal (fun i => (Real.exp (a i) : ℂ)) * Uᴴ * B =
        U * (Matrix.diagonal (fun i => (Real.exp (a i) : ℂ)) * B') * Uᴴ := by
      conv_lhs => rw [hBB']
      calc U * Matrix.diagonal (fun i => (Real.exp (a i) : ℂ)) * Uᴴ * (U * B' * Uᴴ) =
          U * Matrix.diagonal (fun i => (Real.exp (a i) : ℂ)) * (Uᴴ * U) * B' * Uᴴ := by
            simp only [mul_assoc]
        _ = _ := by rw [hU, mul_one, mul_assoc U]
    rw [this, trace_unitary_conj hU, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_ofReal_mul]
  have e3 : (NormedSpace.exp (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ + B)).trace.re =
      ∑ i, (NormedSpace.exp (Matrix.diagonal (fun i => (a i : ℂ)) + B') i i).re := by
    conv_lhs => rw [hBB']
    rw [← add_mul, ← mul_add, exp_unitary_conj hU, trace_unitary_conj hU, Matrix.trace,
      Complex.re_sum]
    rfl
  rw [e1, e2] at hc
  rw [e1, e3]
  have hd : (Matrix.diagonal fun i => (a i : ℂ)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i => Complex.conj_ofReal (a i))
  have key : ∀ i, Real.exp c * Real.exp (a i) * (1 + (B' i i).re - c) ≤
      (NormedSpace.exp (Matrix.diagonal (fun i => (a i : ℂ)) + B') i i).re := fun i => by
    have h := le_exp_diag_re (hd.add hB'h) (c + a i) i
    rw [Matrix.add_apply, Matrix.diagonal_apply_eq, Complex.add_re, Complex.ofReal_re,
      Real.exp_add] at h
    refine le_of_eq_of_le ?_ h
    ring
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => key i)
  have h7 : ∑ i, Real.exp c * Real.exp (a i) * (1 + (B' i i).re - c) =
      Real.exp c * (∑ i, Real.exp (a i)) +
        Real.exp c * (∑ i, Real.exp (a i) * (B' i i).re - c * ∑ i, Real.exp (a i)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h7]
  exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos c).le (sub_nonneg.2 hc))

end SharedBath.Window
