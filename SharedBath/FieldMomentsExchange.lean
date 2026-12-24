import SharedBath.FieldModel

/-!
# The second moment of a field

Let `X = ∑ s, a s • (b s + (b s)†)` be a field, let `B` be an operator on `ℂ^n`, and let `G` be an
operator on `ℂ^(n × O)`, for example the exponential of a Hamiltonian. The trace of
`G * (B ⊗ X ^ 2)` is a sum of correlations of `B ⊗ X` with the operators `b s` and `(b s)†`. If
`b s` and `(b s)†` can be moved through `G`, up to the factor `exp (-β ω s)` and small errors, then
these correlations are determined by the commutators `[b s, X] = a s • [b s, (b s)†]`. The result is
`norm_trace_mul_kronecker_field_sq_le`. The factor `coth (β ω s / 2)`, which appears in this
argument, is at most `1 + 2 / (β ω s)`.

`sum_modes_le` carries out the sum over the modes for the errors that occur in `FieldMoments.lean`.
-/

noncomputable section

namespace SharedBath.FieldMoments

open scoped Matrix Kronecker Matrix.Norms.L2Operator

/-! ## Commutators with a field -/

section modes

variable {n r O : Type} [Fintype n] [DecidableEq n] [Fintype r] [Fintype O] [DecidableEq O]

/-- The commutator of a lowering operator with a field. -/
theorem b_mul_field (F : ModeSystem r O) (a : r → ℝ) (s : r) :
    F.b s * F.field a = F.field a * F.b s +
      (a s : ℂ) • Matrix.diagonal fun ν => (F.comm s ν : ℂ) := by
  classical
  have h1 : ∀ s', F.b s * ((a s' : ℂ) • (F.b s' + (F.b s')ᴴ)) =
      (a s' : ℂ) • (F.b s' + (F.b s')ᴴ) * F.b s +
        if s' = s then (a s : ℂ) • Matrix.diagonal fun ν => (F.comm s ν : ℂ) else 0 := by
    intro s'
    split_ifs with h
    · subst h
      rw [← F.b_comm_star_self, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, ← smul_add]
      congr 1
      abel
    · rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, F.b_comm, F.b_comm_star s s' (Ne.symm h),
        add_zero]
  rw [ModeSystem.field, Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl fun s' _ => h1 s',
    Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ s, ite_eq_left (Finset.mem_univ s)]

/-- The commutator of a raising operator with a field. -/
theorem star_b_mul_field (F : ModeSystem r O) (a : r → ℝ) (s : r) :
    (F.b s)ᴴ * F.field a = F.field a * (F.b s)ᴴ -
      (a s : ℂ) • Matrix.diagonal fun ν => (F.comm s ν : ℂ) := by
  have h1 := congrArg Matrix.conjTranspose (b_mul_field F a s)
  have h2 : star (fun ν => (F.comm s ν : ℂ)) = fun ν => (F.comm s ν : ℂ) := by
    funext ν
    simp
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_smul, Matrix.diagonal_conjTranspose, (F.field_isHermitian a).eq,
    Complex.star_def, Complex.conj_ofReal, h2] at h1
  rw [h1, add_sub_cancel_right]

variable (F : ModeSystem r O) (a : r → ℝ) (s : r) (B : Matrix n n ℂ)

theorem one_kronecker_b_mul :
    ((1 : Matrix n n ℂ) ⊗ₖ F.b s) * (B ⊗ₖ F.field a) =
      (B ⊗ₖ F.field a) * ((1 : Matrix n n ℂ) ⊗ₖ F.b s) +
        (a s : ℂ) • (B ⊗ₖ Matrix.diagonal fun ν => (F.comm s ν : ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, b_mul_field,
    Matrix.kronecker_add, Matrix.kronecker_smul]

theorem one_kronecker_star_b_mul :
    ((1 : Matrix n n ℂ) ⊗ₖ (F.b s)ᴴ) * (B ⊗ₖ F.field a) =
      (B ⊗ₖ F.field a) * ((1 : Matrix n n ℂ) ⊗ₖ (F.b s)ᴴ) -
        (a s : ℂ) • (B ⊗ₖ Matrix.diagonal fun ν => (F.comm s ν : ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, star_b_mul_field]
  ext ⟨i, ν⟩ ⟨j, ν'⟩
  simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The square of a field as a sum of correlations with the lowering and raising operators. -/
theorem kronecker_field_sq :
    B ⊗ₖ (F.field a * F.field a) = ∑ s, (a s : ℂ) •
      ((B ⊗ₖ F.field a) * ((1 : Matrix n n ℂ) ⊗ₖ F.b s) +
        (B ⊗ₖ F.field a) * ((1 : Matrix n n ℂ) ⊗ₖ (F.b s)ᴴ)) := by
  have h1 : F.field a * F.field a =
      ∑ s, (a s : ℂ) • (F.field a * F.b s + F.field a * (F.b s)ᴴ) := by
    rw [show F.field a * F.field a = F.field a * ∑ s, (a s : ℂ) • (F.b s + (F.b s)ᴴ) from rfl,
      Finset.mul_sum]
    simp only [mul_smul_comm, mul_add]
  rw [h1]
  ext ⟨i, ν⟩ ⟨j, ν'⟩
  simp only [← Matrix.mul_kronecker_mul, mul_one, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.add_apply, Finset.mul_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

end modes

/-! ## The second moment -/

section exchange

/-- The elementary bound `coth (x / 2) ≤ 1 + 2 / x`. -/
theorem one_add_exp_neg_le {x : ℝ} (hx : 0 < x) :
    1 + Real.exp (-x) ≤ (1 + 2 / x) * (1 - Real.exp (-x)) := by
  have h1 : Real.exp (-x) * (x + 1) ≤ 1 := by
    have h2 : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    exact (mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (Real.exp_pos _).le).trans_eq h2
  have h3 : (1 + 2 / x) * (1 - Real.exp (-x)) - (1 + Real.exp (-x)) =
      2 / x * (1 - Real.exp (-x) * (x + 1)) := by
    field_simp
    ring
  have h4 : 0 ≤ 2 / x * (1 - Real.exp (-x) * (x + 1)) :=
    mul_nonneg (by positivity) (sub_nonneg.2 h1)
  linarith

theorem one_sub_exp_neg_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - Real.exp (-x) :=
  sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx))

/-- Two approximate equations, for the correlation `A` of a field with a lowering operator and for
the correlation `A'` with a raising operator, determine the sum `A + A'`. -/
theorem norm_add_le_of_exchange {A A' k : ℂ} {x e R y : ℝ} (he0 : 0 ≤ e) (he1 : 0 < 1 - e)
    (hy : 1 + e ≤ y * (1 - e)) (h1 : ‖A - e * (A + x * k)‖ ≤ (1 - e) * R)
    (h2 : ‖A' - x * k - e * A'‖ ≤ (1 - e) * R) : ‖A + A'‖ ≤ y * (|x| * ‖k‖) + 2 * R := by
  have h3 : ((1 - e : ℝ) : ℂ) * (A + A') =
      (A - e * (A + x * k)) + (A' - x * k - e * A') + ((1 + e : ℝ) : ℂ) * (x * k) := by
    push_cast
    ring
  have h4 : (1 - e) * ‖A + A'‖ ≤ (1 - e) * R + (1 - e) * R + (1 + e) * (|x| * ‖k‖) := by
    have h5 := congrArg norm h3
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg he1.le] at h5
    rw [h5]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs x,
      Real.norm_of_nonneg (by linarith)]
  refine le_of_mul_le_mul_left ?_ he1
  have h5 := mul_le_mul_of_nonneg_right hy (mul_nonneg (abs_nonneg x) (norm_nonneg k))
  linarith

variable {n r O : Type} [Fintype n] [DecidableEq n] [Fintype r] [Fintype O] [DecidableEq O]

/-- The second moment of a field is bounded by the commutators with the lowering operators, if the
lowering and raising operators can be moved through `G` up to small errors. -/
theorem norm_trace_mul_kronecker_field_sq_le (F : ModeSystem r O) (a : r → ℝ) (B : Matrix n n ℂ)
    (G : Matrix (n × O) (n × O) ℂ) {β k₀ : ℝ} (hβ : 0 < β) (R : r → ℝ)
    (hk : ∀ s, ‖(G * (B ⊗ₖ Matrix.diagonal fun ν => (F.comm s ν : ℂ))).trace‖ ≤ k₀)
    (h1 : ∀ s, ‖(((1 : Matrix n n ℂ) ⊗ₖ F.b s) * G * (B ⊗ₖ F.field a)).trace -
      (Real.exp (-(β * F.ω s)) : ℂ) *
        (G * ((1 : Matrix n n ℂ) ⊗ₖ F.b s) * (B ⊗ₖ F.field a)).trace‖ ≤
      (1 - Real.exp (-(β * F.ω s))) * R s)
    (h2 : ∀ s, ‖(G * ((1 : Matrix n n ℂ) ⊗ₖ (F.b s)ᴴ) * (B ⊗ₖ F.field a)).trace -
      (Real.exp (-(β * F.ω s)) : ℂ) *
        (((1 : Matrix n n ℂ) ⊗ₖ (F.b s)ᴴ) * G * (B ⊗ₖ F.field a)).trace‖ ≤
      (1 - Real.exp (-(β * F.ω s))) * R s) :
    ‖(G * (B ⊗ₖ (F.field a * F.field a))).trace‖ ≤
      ∑ s, (a s ^ 2 * (1 + 2 / (β * F.ω s)) * k₀ + 2 * |a s| * R s) := by
  set X := B ⊗ₖ F.field a with hX
  have h3 : ∀ Y : Matrix (n × O) (n × O) ℂ, (Y * G * X).trace = (G * (X * Y)).trace := fun Y => by
    rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc]
  rw [kronecker_field_sq, Finset.mul_sum, Matrix.trace_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  have hx : 0 < β * F.ω s := mul_pos hβ (F.ω_pos s)
  have h4 := h1 s
  have h5 := h2 s
  rw [h3, mul_assoc G, hX, one_kronecker_b_mul, ← hX, mul_add, mul_smul_comm, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul] at h4
  rw [h3, mul_assoc G, hX, one_kronecker_star_b_mul, ← hX, mul_sub, mul_smul_comm,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at h5
  have h6 := norm_add_le_of_exchange (Real.exp_pos _).le (one_sub_exp_neg_pos hx)
    (one_add_exp_neg_le hx) h4 h5
  rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_add, Matrix.trace_add]
  refine (mul_le_mul_of_nonneg_left h6 (abs_nonneg _)).trans ?_
  have h7 : 0 ≤ a s ^ 2 * (1 + 2 / (β * F.ω s)) := by positivity
  have h8 := mul_le_mul_of_nonneg_left (hk s) h7
  have h9 : a s ^ 2 = |a s| * |a s| := by rw [← sq, sq_abs]
  calc _ = a s ^ 2 * (1 + 2 / (β * F.ω s)) *
        ‖(G * (B ⊗ₖ Matrix.diagonal fun ν => (F.comm s ν : ℂ))).trace‖ + 2 * |a s| * R s := by
        rw [h9]
        ring
    _ ≤ _ := add_le_add h8 le_rfl

/-- The sum over the modes. The constant `J` bounds the interaction of the field `j` with all
fields, and `M₂` bounds the sum of the squares of its amplitudes. -/
theorem sum_modes_le {Λ : Type} [Fintype Λ] {ω : r → ℝ} (hω : ∀ s, 0 < ω s) (u : Λ → r → ℝ) (j : Λ)
    {J M₂ β k₀ B₁ η τ : ℝ} (hβ : 0 < β) (hk₀ : 0 ≤ k₀) (hB₁ : 0 ≤ B₁)
    (hu : ∑ s, ∑ j', |u j s * u j' s| / ω s ≤ J) (huM : ∑ s, u j s ^ 2 ≤ M₂) :
    ∑ s, (u j s ^ 2 * (1 + 2 / (β * ω s)) * k₀ + 2 * |u j s| *
        ((1 / ω s + η) * (∑ j', |u j' s|) * B₁ + η * τ / (1 - Real.exp (-(β * ω s))))) ≤
      k₀ * (M₂ + 2 * J / β) + 2 * B₁ * (J + η * ∑ s, |u j s| * ∑ j', |u j' s|) +
        2 * η * τ * ∑ s, |u j s| / (1 - Real.exp (-(β * ω s))) := by
  have h1 : ∀ s, ∑ j', |u j s * u j' s| / ω s = |u j s| * (∑ j', |u j' s|) / ω s := fun s => by
    simp only [abs_mul, Finset.mul_sum, Finset.sum_div]
  have h2 : ∑ s, u j s ^ 2 / ω s ≤ J := by
    refine (Finset.sum_le_sum fun s _ => ?_).trans hu
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun j' => |u j s * u j' s| / ω s) (fun j' _ => ?_) (Finset.mem_univ j))
    · simp only [← sq, abs_of_nonneg (sq_nonneg (u j s))]
    · exact div_nonneg (abs_nonneg _) (hω s).le
  simp only [h1] at hu
  have h3 : ∀ s, u j s ^ 2 * (1 + 2 / (β * ω s)) * k₀ + 2 * |u j s| *
      ((1 / ω s + η) * (∑ j', |u j' s|) * B₁ + η * τ / (1 - Real.exp (-(β * ω s)))) =
      k₀ * (u j s ^ 2) + k₀ * (2 / β) * (u j s ^ 2 / ω s) +
        2 * B₁ * (|u j s| * (∑ j', |u j' s|) / ω s) +
        2 * B₁ * η * (|u j s| * ∑ j', |u j' s|) +
        2 * η * τ * (|u j s| / (1 - Real.exp (-(β * ω s)))) := fun s => by
    have h4 := (hω s).ne'
    have h5 := (one_sub_exp_neg_pos (mul_pos hβ (hω s))).ne'
    field_simp
    ring
  simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h4 := mul_le_mul_of_nonneg_left huM hk₀
  have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hk₀ (by positivity : 0 ≤ 2 / β))
  have h6 := mul_le_mul_of_nonneg_left hu (mul_nonneg two_pos.le hB₁)
  have h7 : k₀ * (2 / β) * J = k₀ * (2 * J / β) := by ring
  linarith

end exchange

end SharedBath.FieldMoments
