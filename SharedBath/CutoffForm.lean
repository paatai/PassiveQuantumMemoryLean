import SharedBath.Cutoff

/-!
# A lower bound for the Hamiltonian with a cutoff, uniform in the cutoff

Let `ham Q W ω hω u d = Q ⊗ 1 + 1 ⊗ E + ∑ i, W i ⊗ X i` be the Hamiltonian of a finite-dimensional
system that is coupled to the modes with the cutoff `d`. Here `Q` and `W i` are arbitrary
self-adjoint matrices, `E = ∑ s, ω s • ν s` is the energy of the modes, and
`X i = ∑ s, u i s • (b s + (b s)†)`. The Hamiltonian of Theorem 3 with a cutoff is of this form.

Put `G s = ∑ i, u i s • W i` and `B s = 1 ⊗ b s + (2 / ω s) • G s ⊗ 1`. Completion of the square
gives

  `ham - E / 2 = (Q - ∑ s, (2 / ω s) • (G s)²) ⊗ 1 + (E - ∑ s, ω s • (b s)† b s) / 2`
  `  + ∑ s, (ω s / 2) • (B s)† B s`,

see `ham_sub_energyOp`. The second term is nonnegative, since `(b s)† b s` is diagonal with the
entries `tent d (ν s) ≤ ν s`, and the third term is nonnegative too. The matrix in the first term
does not depend on `d`. Therefore `ham ≥ E / 2 - C` with a constant `C` that does not depend on `d`,
see `exists_posSemidef_ham` and `exists_form_bound`.
-/

noncomputable section

namespace SharedBath.CutoffForm

open scoped Kronecker Matrix ComplexOrder

variable {n κ r : Type} [Fintype n] [DecidableEq n] [Fintype κ] [Fintype r] [DecidableEq r]

/-! ## The operators `b† b` -/

/-- The operator `b† b` of one mode is diagonal, with the entries `tent d m`. -/
theorem tentLower_conjTranspose_mul_self (d : ℕ) :
    (tentLower d)ᴴ * tentLower d =
      Matrix.diagonal fun m : Fin (d + 1) => ((tent d m.val : ℝ) : ℂ) := by
  ext m m'
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.conjTranspose_apply, tentLower]
  by_cases hm : 0 < m.val
  · rw [Finset.sum_eq_single ⟨m.val - 1, by have := m.isLt; omega⟩]
    · by_cases h : m = m'
      · subst h
        have h3 : m.val = m.val - 1 + 1 := by omega
        simp only [ite_eq_left h3, ite_true, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul]
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
      · have h2 : ¬ m'.val = m.val - 1 + 1 := fun h3 => h (Fin.ext (by omega))
        simp [h, h2]
    · intro x _ hx
      have h2 : ¬ m.val = x.val + 1 := fun h3 => hx (Fin.ext (by simp only; omega))
      simp [h2]
    · exact fun h => absurd (Finset.mem_univ _) h
  · have h0 : tent d m.val = 0 := by simp only [tent]; omega
    rw [Finset.sum_eq_zero fun x _ => ?_, h0]
    · simp
    · have h2 : ¬ m.val = x.val + 1 := by omega
      simp [h2]

/-- The operator `(b s)† b s` is diagonal, with the entries `tent d (ν s)`. -/
theorem tentModes_conjTranspose_mul_self (d : ℕ) (ω : r → ℝ) (hω : ∀ s, 0 < ω s) (s : r) :
    ((tentModes d ω hω).b s)ᴴ * (tentModes d ω hω).b s =
      Matrix.diagonal fun ν : Levels r d => ((tent d (ν s) : ℝ) : ℂ) := by
  change (onMode s (tentLower d))ᴴ * onMode s (tentLower d) = _
  rw [onMode_conjTranspose, onMode_mul, tentLower_conjTranspose_mul_self, onMode_diagonal]

/-! ## The Hamiltonian for an arbitrary finite-dimensional system -/

/-- The energy `∑ s, ω s * ν s` of the modes at the occupation numbers `ν`. -/
def modeEnergy (ω : r → ℝ) (ν : r → ℕ) : ℝ := ∑ s, ω s * ν s

/-- The energy of the modes, as an operator on `ℂ^n ⊗ ℂ^(Levels r d)`. -/
def energyOp (n : Type) [DecidableEq n] (ω : r → ℝ) (d : ℕ) :
    Matrix (n × Levels r d) (n × Levels r d) ℂ :=
  Matrix.diagonal fun x => ((modeEnergy ω fun s => (x.2 s : ℕ)) : ℂ)

/-- The Hamiltonian `Q ⊗ 1 + 1 ⊗ E + ∑ i, W i ⊗ X i` with the cutoff `d`, for arbitrary matrices `Q`
and `W i`. -/
def ham (Q : Matrix n n ℂ) (W : κ → Matrix n n ℂ) (ω : r → ℝ) (hω : ∀ s, 0 < ω s)
    (u : κ → r → ℝ) (d : ℕ) : Matrix (n × Levels r d) (n × Levels r d) ℂ :=
  Q ⊗ₖ (1 : Matrix (Levels r d) (Levels r d) ℂ) +
    (1 : Matrix n n ℂ) ⊗ₖ
      Matrix.diagonal (fun ν => (((tentModes d ω hω).energy ν : ℝ) : ℂ)) +
    ∑ i, W i ⊗ₖ (tentModes d ω hω).field (u i)

omit [Fintype n] in
theorem one_kronecker_diagonal {m : Type} [DecidableEq m] (f : m → ℂ) :
    (1 : Matrix n n ℂ) ⊗ₖ Matrix.diagonal f = Matrix.diagonal fun x : n × m => f x.2 := by
  rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  simp only [one_mul]

omit [Fintype n] [DecidableEq n] in
theorem sum_kronecker {l m : Type} (S : Finset l) (A : l → Matrix n n ℂ) (B : Matrix m m ℂ) :
    (∑ s ∈ S, A s) ⊗ₖ B = ∑ s ∈ S, A s ⊗ₖ B := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

omit [Fintype n] in
theorem ham_eq (Q : Matrix n n ℂ) (W : κ → Matrix n n ℂ) (ω : r → ℝ) (hω : ∀ s, 0 < ω s)
    (u : κ → r → ℝ) (d : ℕ) :
    ham Q W ω hω u d = Q ⊗ₖ (1 : Matrix (Levels r d) (Levels r d) ℂ) + energyOp n ω d +
      ∑ i, W i ⊗ₖ (tentModes d ω hω).field (u i) := by
  rw [ham, one_kronecker_diagonal]
  rfl

omit [Fintype n] [DecidableEq r] in
theorem energyOp_isHermitian (ω : r → ℝ) (d : ℕ) : (energyOp n ω d).IsHermitian :=
  Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ => Complex.conj_ofReal _)

omit [Fintype n] in
/-- The Hamiltonian with a cutoff is self-adjoint. -/
theorem ham_isHermitian {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) {W : κ → Matrix n n ℂ}
    (hW : ∀ i, (W i).IsHermitian) (ω : r → ℝ) (hω : ∀ s, 0 < ω s) (u : κ → r → ℝ) (d : ℕ) :
    (ham Q W ω hω u d).IsHermitian := by
  rw [ham_eq]
  refine Matrix.IsHermitian.add (Matrix.IsHermitian.add ?_ (energyOp_isHermitian ω d)) ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hQ.eq, Matrix.conjTranspose_one]
  · refine isSelfAdjoint_sum _ fun i _ => ?_
    change (_ ⊗ₖ _)ᴴ = _
    rw [Matrix.conjTranspose_kronecker, (hW i).eq,
      ((tentModes d ω hω).field_isHermitian (u i)).eq]

/-! ## Completion of the square -/

/-- The operator `G s = ∑ i, u i s • W i` that is multiplied by `b s + (b s)†`. -/
def modeCoupling (W : κ → Matrix n n ℂ) (u : κ → r → ℝ) (s : r) : Matrix n n ℂ :=
  ∑ i, (u i s : ℂ) • W i

omit [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] in
theorem modeCoupling_isHermitian {W : κ → Matrix n n ℂ} (hW : ∀ i, (W i).IsHermitian)
    (u : κ → r → ℝ) (s : r) : (modeCoupling W u s).IsHermitian := by
  refine isSelfAdjoint_sum _ fun i _ => ?_
  change (_ • _)ᴴ = _
  rw [Matrix.conjTranspose_smul, (hW i).eq, Complex.star_def, Complex.conj_ofReal]

omit [Fintype n] [DecidableEq n] in
/-- The coupling to the modes, ordered by the modes. -/
theorem sum_kronecker_field (W : κ → Matrix n n ℂ) (ω : r → ℝ) (hω : ∀ s, 0 < ω s)
    (u : κ → r → ℝ) (d : ℕ) :
    ∑ i, W i ⊗ₖ (tentModes d ω hω).field (u i) =
      ∑ s, modeCoupling W u s ⊗ₖ
        ((tentModes d ω hω).b s + ((tentModes d ω hω).b s)ᴴ) := by
  ext ⟨x, ν⟩ ⟨y, ν'⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ModeSystem.field, modeCoupling,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring

/-- The operator `B s = 1 ⊗ b s + (2 / ω s) • G s ⊗ 1`. -/
def shifted (W : κ → Matrix n n ℂ) (ω : r → ℝ) (hω : ∀ s, 0 < ω s) (u : κ → r → ℝ) (d : ℕ)
    (s : r) : Matrix (n × Levels r d) (n × Levels r d) ℂ :=
  (1 : Matrix n n ℂ) ⊗ₖ (tentModes d ω hω).b s +
    ((2 / ω s : ℝ) : ℂ) • modeCoupling W u s ⊗ₖ (1 : Matrix (Levels r d) (Levels r d) ℂ)

/-- The square `(ω s / 2) • (B s)† B s` contains the coupling to the mode `s`. -/
theorem smul_shifted_mul_self {W : κ → Matrix n n ℂ} (hW : ∀ i, (W i).IsHermitian) (ω : r → ℝ)
    (hω : ∀ s, 0 < ω s) (u : κ → r → ℝ) (d : ℕ) (s : r) :
    ((ω s / 2 : ℝ) : ℂ) • ((shifted W ω hω u d s)ᴴ * shifted W ω hω u d s) =
      (Matrix.diagonal fun x : n × Levels r d => ((ω s / 2 * tent d (x.2 s) : ℝ) : ℂ)) +
        modeCoupling W u s ⊗ₖ ((tentModes d ω hω).b s + ((tentModes d ω hω).b s)ᴴ) +
        (((2 / ω s : ℝ) : ℂ) • (modeCoupling W u s * modeCoupling W u s)) ⊗ₖ
          (1 : Matrix (Levels r d) (Levels r d) ℂ) := by
  have hG := (modeCoupling_isHermitian hW u s).eq
  have hω' : (ω s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hω s).ne'
  have h1 : (Matrix.diagonal fun x : n × Levels r d => ((ω s / 2 * tent d (x.2 s) : ℝ) : ℂ)) =
      ((ω s / 2 : ℝ) : ℂ) • ((1 : Matrix n n ℂ) ⊗ₖ
        (((tentModes d ω hω).b s)ᴴ * (tentModes d ω hω).b s)) := by
    rw [tentModes_conjTranspose_mul_self, one_kronecker_diagonal, ← Matrix.diagonal_smul]
    congr 1
    funext x
    simp
  have h2 : ((ω s / 2 : ℝ) : ℂ) * ((2 / ω s : ℝ) : ℂ) = 1 := by
    push_cast
    field_simp
  rw [h1, shifted, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, hG, Matrix.conjTranspose_one,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, add_mul, mul_add, mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  simp only [one_mul, mul_one, Matrix.kronecker_add, Matrix.smul_kronecker, smul_add, smul_smul]
  rw [← mul_assoc, h2, one_mul, one_smul, one_smul]
  abel

/-- Completion of the square: the Hamiltonian minus half of the energy of the modes is the sum of an
operator that does not depend on the cutoff and of nonnegative operators. -/
theorem ham_sub_energyOp (Q : Matrix n n ℂ) {W : κ → Matrix n n ℂ} (hW : ∀ i, (W i).IsHermitian)
    (ω : r → ℝ) (hω : ∀ s, 0 < ω s) (u : κ → r → ℝ) (d : ℕ) :
    ham Q W ω hω u d - (2⁻¹ : ℂ) • energyOp n ω d =
      (Q - ∑ s, ((2 / ω s : ℝ) : ℂ) • (modeCoupling W u s * modeCoupling W u s)) ⊗ₖ
        (1 : Matrix (Levels r d) (Levels r d) ℂ) +
      (Matrix.diagonal fun x : n × Levels r d =>
        ((∑ s, ω s / 2 * ((x.2 s : ℕ) - tent d (x.2 s)) : ℝ) : ℂ)) +
      ∑ s, ((ω s / 2 : ℝ) : ℂ) • ((shifted W ω hω u d s)ᴴ * shifted W ω hω u d s) := by
  have h1 : energyOp n ω d - (2⁻¹ : ℂ) • energyOp n ω d =
      (Matrix.diagonal fun x : n × Levels r d =>
        ((∑ s, ω s / 2 * ((x.2 s : ℕ) - tent d (x.2 s)) : ℝ) : ℂ)) +
      ∑ s, Matrix.diagonal fun x : n × Levels r d => ((ω s / 2 * tent d (x.2 s) : ℝ) : ℂ) := by
    ext x y
    by_cases h : x = y
    · subst h
      simp only [energyOp, modeEnergy, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.sum_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    · simp only [energyOp, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.sum_apply, Matrix.diagonal_apply_ne _ h, smul_zero, sub_zero,
        Finset.sum_const_zero, add_zero]
  have h2 : Q ⊗ₖ (1 : Matrix (Levels r d) (Levels r d) ℂ) =
      (Q - ∑ s, ((2 / ω s : ℝ) : ℂ) • (modeCoupling W u s * modeCoupling W u s)) ⊗ₖ
        (1 : Matrix (Levels r d) (Levels r d) ℂ) +
      ∑ s, (((2 / ω s : ℝ) : ℂ) • (modeCoupling W u s * modeCoupling W u s)) ⊗ₖ
        (1 : Matrix (Levels r d) (Levels r d) ℂ) := by
    rw [← sum_kronecker, ← Matrix.add_kronecker, sub_add_cancel]
  have h3 : ∀ X Y E E' F D D' : Matrix (n × Levels r d) (n × Levels r d) ℂ, E - E' = D + D' →
      X + Y + E + F - E' = X + D + (D' + F + Y) := fun X Y E E' F D D' h => by
    rw [← sub_add_cancel E E', h]
    abel
  simp only [smul_shifted_mul_self hW, Finset.sum_add_distrib]
  rw [ham_eq, sum_kronecker_field, h2]
  exact h3 _ _ _ _ _ _ _ h1

/-! ## The lower bound -/

/-- A self-adjoint matrix is bounded from below. -/
theorem exists_posSemidef_add {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    ∃ C : ℝ, (M + (C : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
  obtain ⟨U, a, hU, rfl⟩ := Window.exists_diagonal hM
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  refine ⟨∑ i, |a i|, ?_⟩
  have h : U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ +
      ((∑ i, |a i| : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
      U * Matrix.diagonal (fun i => ((a i + ∑ j, |a j| : ℝ) : ℂ)) * Uᴴ := by
    have h1 : Matrix.diagonal (fun i => ((a i + ∑ j, |a j| : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => (a i : ℂ)) + ((∑ i, |a i| : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add]
      congr 1
      funext i
      simp
    rw [h1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hU']
  rw [h]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same (Matrix.PosSemidef.diagonal fun i => ?_) U
  refine Complex.zero_le_real.2 ?_
  have h2 := Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)
  have h3 := neg_abs_le (a i)
  linarith

/-- The Hamiltonians with a cutoff are bounded from below by half of the energy of the modes, up to
a constant that does not depend on the cutoff. -/
theorem exists_posSemidef_ham {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) {W : κ → Matrix n n ℂ}
    (hW : ∀ i, (W i).IsHermitian) (ω : r → ℝ) (hω : ∀ s, 0 < ω s) (u : κ → r → ℝ) :
    ∃ C : ℝ, ∀ d : ℕ, (ham Q W ω hω u d - (2⁻¹ : ℂ) • energyOp n ω d +
      (C : ℂ) • (1 : Matrix (n × Levels r d) (n × Levels r d) ℂ)).PosSemidef := by
  have hM : (Q - ∑ s, ((2 / ω s : ℝ) : ℂ) •
      (modeCoupling W u s * modeCoupling W u s)).IsHermitian := by
    refine hQ.sub (isSelfAdjoint_sum _ fun s _ => ?_)
    change (_ • _)ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, (modeCoupling_isHermitian hW u s).eq,
      Complex.star_def, Complex.conj_ofReal]
  obtain ⟨C, hC⟩ := exists_posSemidef_add hM
  refine ⟨C, fun d => ?_⟩
  rw [ham_sub_energyOp Q hW]
  have h : ∀ (A : Matrix n n ℂ) (D S : Matrix (n × Levels r d) (n × Levels r d) ℂ),
      A ⊗ₖ (1 : Matrix (Levels r d) (Levels r d) ℂ) + D + S + (C : ℂ) • 1 =
        (A + (C : ℂ) • 1) ⊗ₖ (1 : Matrix (Levels r d) (Levels r d) ℂ) + D + S := fun A D S => by
    rw [Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.one_kronecker_one]
    abel
  rw [h]
  refine ((hC.kronecker Matrix.PosSemidef.one).add (Matrix.PosSemidef.diagonal fun x => ?_)).add
    (Matrix.posSemidef_sum _ fun s _ => ?_)
  · refine Complex.zero_le_real.2 (Finset.sum_nonneg fun s _ => ?_)
    exact mul_nonneg (half_pos (hω s)).le (sub_nonneg.2 (Nat.cast_le.2 (min_le_left _ _)))
  · exact (Matrix.posSemidef_conjTranspose_mul_self _).smul
      (Complex.zero_le_real.2 (half_pos (hω s)).le)

omit [DecidableEq n] in
theorem re_star_dotProduct_self (v : n → ℂ) : (star v ⬝ᵥ v).re = ∑ x, ‖v x‖ ^ 2 := by
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem re_star_dotProduct_diagonal (f : n → ℝ) (v : n → ℂ) :
    (star v ⬝ᵥ (Matrix.diagonal (fun x => (f x : ℂ)) *ᵥ v)).re = ∑ x, f x * ‖v x‖ ^ 2 := by
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_left_comm, mul_comm _ (v x),
    Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The lower bound as an inequality between quadratic forms. -/
theorem exists_form_bound {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) {W : κ → Matrix n n ℂ}
    (hW : ∀ i, (W i).IsHermitian) (ω : r → ℝ) (hω : ∀ s, 0 < ω s) (u : κ → r → ℝ) :
    ∃ C : ℝ, ∀ (d : ℕ) (v : n × Levels r d → ℂ),
      (1 / 2) * ∑ x, (∑ s, ω s * (x.2 s : ℕ)) * ‖v x‖ ^ 2 - C * ∑ x, ‖v x‖ ^ 2 ≤
        (star v ⬝ᵥ (ham Q W ω hω u d *ᵥ v)).re := by
  obtain ⟨C, hC⟩ := exists_posSemidef_ham hQ hW ω hω u
  refine ⟨C, fun d v => ?_⟩
  have h := (hC d).re_dotProduct_nonneg v
  have h1 : (star v ⬝ᵥ (energyOp n ω d *ᵥ v)).re =
      ∑ x, (∑ s, ω s * (x.2 s : ℕ)) * ‖v x‖ ^ 2 := re_star_dotProduct_diagonal _ v
  have h2 : ((2⁻¹ : ℂ) • (star v ⬝ᵥ (energyOp n ω d *ᵥ v))).re =
      2⁻¹ * ∑ x, (∑ s, ω s * (x.2 s : ℕ)) * ‖v x‖ ^ 2 := by
    rw [← h1, smul_eq_mul, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  have h3 : ((C : ℂ) • (star v ⬝ᵥ v)).re = C * ∑ x, ‖v x‖ ^ 2 := by
    rw [smul_eq_mul, Complex.re_ofReal_mul, re_star_dotProduct_self]
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    RCLike.re_eq_complex_re, Complex.add_re, Complex.sub_re, h2, h3] at h
  linarith

end SharedBath.CutoffForm
