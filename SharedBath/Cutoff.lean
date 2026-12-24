import SharedBath.FieldModel
import SharedBath.Fields

/-!
# A cutoff for the harmonic modes

The infinite-dimensional space of the modes is replaced by the finite-dimensional space of the
occupation numbers `ν s ≤ d`. The matrix element of the lowering operator between the levels `n - 1`
and `n` is `√(tent d n)` with `tent d n = min n (d + 1 - n)`. It is the element `√n` of the
annihilation operator for `n ≤ (d + 1) / 2`. For this cutoff the commutator of the lowering operator
with its adjoint is diagonal with entries `1`, `0`, `-1`, uniformly in `d`, see `tentModes`.
-/

noncomputable section

namespace SharedBath

open scoped Kronecker Matrix ENNReal

section Modes

variable {r : Type} [Fintype r] [DecidableEq r]

/-- The occupation numbers of the modes with the cutoff `d`. -/
abbrev Levels (r : Type) (d : ℕ) : Type := r → Fin (d + 1)

/-- The square of the matrix element of the lowering operator between the levels `n - 1` and `n`. -/
def tent (d n : ℕ) : ℕ := min n (d + 1 - n)

/-- The operator `A` on the mode `s`, tensored with the identity on the other modes. -/
def onMode {d : ℕ} (s : r) (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    Matrix (Levels r d) (Levels r d) ℂ :=
  fun ν ν' => if ∀ s', s' ≠ s → ν s' = ν' s' then A (ν s) (ν' s) else 0

/-- The lowering operator of one mode. -/
def tentLower (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  fun m n => if n.val = m.val + 1 then (Real.sqrt (tent d n) : ℂ) else 0

theorem onMode_mul {d : ℕ} (s : r) (A B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    onMode s A * onMode s B = onMode s (A * B) := by
  ext ν ν'
  rw [Matrix.mul_apply]
  simp only [onMode]
  by_cases h : ∀ s', s' ≠ s → ν s' = ν' s'
  · rw [ite_eq_left h, Matrix.mul_apply]
    refine (Finset.sum_bij_ne_zero (fun (x : Fin (d + 1)) _ _ => Function.update ν s x)
      (fun _ _ _ => Finset.mem_univ _) (fun x _ _ y _ _ hxy => ?_) (fun μ _ hμ => ?_)
      (fun x _ _ => ?_)).symm
    · simpa using congrFun hxy s
    · refine ⟨μ s, Finset.mem_univ _, ?_, ?_⟩
      · by_cases h1 : ∀ s', s' ≠ s → ν s' = μ s'
        · by_cases h2 : ∀ s', s' ≠ s → μ s' = ν' s'
          · rwa [ite_eq_left h1, ite_eq_left h2] at hμ
          · rw [ite_eq_right h2, mul_zero] at hμ
            exact absurd rfl hμ
        · rw [ite_eq_right h1, zero_mul] at hμ
          exact absurd rfl hμ
      · by_cases h1 : ∀ s', s' ≠ s → ν s' = μ s'
        · funext s'
          by_cases hs : s' = s
          · subst hs; simp
          · rw [Function.update_of_ne hs, h1 s' hs]
        · rw [ite_eq_right h1, zero_mul] at hμ
          exact absurd rfl hμ
    · rw [ite_eq_left fun s' hs => (Function.update_of_ne hs _ _).symm,
        ite_eq_left fun s' hs => (Function.update_of_ne hs _ _).trans (h s' hs),
        Function.update_self]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun μ _ => ?_
    by_cases h1 : ∀ s', s' ≠ s → ν s' = μ s'
    · have h2 : ¬ ∀ s', s' ≠ s → μ s' = ν' s' := fun h2 =>
        h fun s' hs => (h1 s' hs).trans (h2 s' hs)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

theorem onMode_mul_apply_of_ne {d : ℕ} {s t : r} (hst : s ≠ t)
    (A B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (ν ν' : Levels r d) :
    (onMode s A * onMode t B) ν ν' =
      if ∀ s', s' ≠ s → s' ≠ t → ν s' = ν' s' then A (ν s) (ν' s) * B (ν t) (ν' t) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update ν s (ν' s))]
  · simp only [onMode]
    rw [ite_eq_left fun s' hs => (Function.update_of_ne hs _ _).symm, Function.update_self,
      Function.update_of_ne hst.symm]
    by_cases h : ∀ s', s' ≠ s → s' ≠ t → ν s' = ν' s'
    · rw [ite_eq_left h, ite_eq_left fun s' hs => ?_]
      by_cases h1 : s' = s
      · subst h1; simp
      · rw [Function.update_of_ne h1, h s' h1 hs]
    · rw [ite_eq_right h, ite_eq_right fun h1 => h fun s' hs ht => ?_, mul_zero]
      rw [← h1 s' ht, Function.update_of_ne hs]
  · intro μ _ hμ
    simp only [onMode]
    by_cases h1 : ∀ s', s' ≠ s → ν s' = μ s'
    · by_cases h2 : ∀ s', s' ≠ t → μ s' = ν' s'
      · refine absurd (funext fun s' => ?_) hμ
        by_cases h3 : s' = s
        · subst h3; simp [h2 s' hst]
        · rw [Function.update_of_ne h3, h1 s' h3]
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem onMode_comm {d : ℕ} {s t : r} (hst : s ≠ t)
    (A B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    onMode s A * onMode t B = onMode t B * onMode s A := by
  ext ν ν'
  rw [onMode_mul_apply_of_ne hst, onMode_mul_apply_of_ne hst.symm]
  congr 1
  · exact propext ⟨fun h s' h1 h2 => h s' h2 h1, fun h s' h1 h2 => h s' h2 h1⟩
  · ring

theorem onMode_conjTranspose {d : ℕ} (s : r) (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    (onMode s A)ᴴ = onMode s Aᴴ := by
  ext ν ν'
  simp only [onMode, Matrix.conjTranspose_apply]
  by_cases h : ∀ s', s' ≠ s → ν s' = ν' s'
  · rw [ite_eq_left h, ite_eq_left fun s' hs => (h s' hs).symm]
  · rw [ite_eq_right h, ite_eq_right fun h1 => h fun s' hs => (h1 s' hs).symm, star_zero]

theorem onMode_sub {d : ℕ} (s : r) (A B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    onMode s A - onMode s B = onMode s (A - B) := by
  ext ν ν'
  simp only [onMode, Matrix.sub_apply]
  split_ifs <;> simp

theorem onMode_diagonal {d : ℕ} (s : r) (f : Fin (d + 1) → ℂ) :
    onMode s (Matrix.diagonal f) = Matrix.diagonal fun ν : Levels r d => f (ν s) := by
  ext ν ν'
  simp only [onMode, Matrix.diagonal_apply]
  by_cases h : ν = ν'
  · subst h; simp
  · rw [ite_eq_right h]
    by_cases h1 : ∀ s', s' ≠ s → ν s' = ν' s'
    · rw [ite_eq_left h1, ite_eq_right fun h2 => h (funext fun s' => ?_)]
      by_cases h3 : s' = s
      · subst h3; exact h2
      · exact h1 s' h3
    · rw [ite_eq_right h1]

/-- The commutator of the lowering operator of one mode with its adjoint. -/
theorem tentLower_comm (d : ℕ) :
    tentLower d * (tentLower d)ᴴ - (tentLower d)ᴴ * tentLower d =
      Matrix.diagonal fun n : Fin (d + 1) =>
        (((tent d (n.val + 1) : ℝ) - tent d n.val : ℝ) : ℂ) := by
  have h1 : tentLower d * (tentLower d)ᴴ =
      Matrix.diagonal fun n : Fin (d + 1) => ((tent d (n.val + 1) : ℝ) : ℂ) := by
    ext m n
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    simp only [Matrix.conjTranspose_apply, tentLower]
    by_cases hm : m.val + 1 < d + 1
    · rw [Finset.sum_eq_single ⟨m.val + 1, hm⟩]
      · by_cases h : m = n
        · subst h
          simp only [ite_true, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
          rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
        · have h2 : ¬ m.val = n.val := fun h3 => h (Fin.ext h3)
          simp [h, h2]
      · intro x _ hx
        have h2 : ¬ x.val = m.val + 1 := fun h3 => hx (Fin.ext h3)
        simp [h2]
      · exact fun h => absurd (Finset.mem_univ _) h
    · have h0 : tent d (m.val + 1) = 0 := by simp only [tent]; omega
      rw [Finset.sum_eq_zero fun x _ => ?_, h0]
      · simp
      · have h2 : ¬ x.val = m.val + 1 := by have := x.isLt; omega
        simp [h2]
  have h2 : (tentLower d)ᴴ * tentLower d =
      Matrix.diagonal fun n : Fin (d + 1) => ((tent d n.val : ℝ) : ℂ) := by
    ext m n
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    simp only [Matrix.conjTranspose_apply, tentLower]
    by_cases hm : 0 < m.val
    · rw [Finset.sum_eq_single ⟨m.val - 1, by have := m.isLt; omega⟩]
      · by_cases h : m = n
        · subst h
          have h3 : m.val = m.val - 1 + 1 := by omega
          simp only [ite_eq_left h3, ite_true, Complex.star_def, Complex.conj_ofReal,
            ← Complex.ofReal_mul]
          rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
        · have h2 : ¬ n.val = m.val - 1 + 1 := fun h3 => h (Fin.ext (by omega))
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
  rw [h1, h2, Matrix.diagonal_sub]
  simp only [Complex.ofReal_sub]

/-- If the matrix element of a lowering operator between two configurations does not vanish, then
the second one is obtained from the first by raising the level of the mode by one. -/
theorem onMode_tentLower_ne_zero {d : ℕ} {s : r} {ν ν' : Levels r d}
    (h : onMode s (tentLower d) ν ν' ≠ 0) :
    (∀ s', s' ≠ s → ν s' = ν' s') ∧ (ν' s).val = (ν s).val + 1 := by
  simp only [onMode, tentLower] at h
  by_cases h1 : ∀ s', s' ≠ s → ν s' = ν' s'
  · rw [ite_eq_left h1] at h
    by_cases h2 : (ν' s).val = (ν s).val + 1
    · exact ⟨h1, h2⟩
    · rw [ite_eq_right h2] at h
      exact absurd rfl h
  · rw [ite_eq_right h1] at h
    exact absurd rfl h

/-- The modes with the frequencies `ω` and the cutoff `d`. -/
def tentModes (d : ℕ) (ω : r → ℝ) (hω : ∀ s, 0 < ω s) : ModeSystem r (Levels r d) where
  ω := ω
  ω_pos := hω
  b s := onMode s (tentLower d)
  energy ν := ∑ s, ω s * (ν s : ℕ)
  comm s ν := (tent d (ν s + 1) : ℝ) - tent d (ν s)
  up s ν := Function.update ν s ⟨min ((ν s).val + 1) d, by omega⟩
  abs_comm_le s ν := by
    have h1 : tent d (ν s + 1) ≤ tent d (ν s) + 1 := by simp only [tent]; omega
    have h2 : tent d (ν s) ≤ tent d (ν s + 1) + 1 := by simp only [tent]; omega
    have h1' : (tent d (ν s + 1) : ℝ) ≤ tent d (ν s) + 1 := by exact_mod_cast h1
    have h2' : (tent d (ν s) : ℝ) ≤ tent d (ν s + 1) + 1 := by exact_mod_cast h2
    rw [abs_le]
    constructor <;> linarith
  b_mul_diagonal s f := by
    ext ν ν'
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : onMode s (tentLower d) ν ν' = 0
    · rw [h, zero_mul, mul_zero]
    · obtain ⟨h1, h2⟩ := onMode_tentLower_ne_zero h
      have h3 : Function.update ν s ⟨min ((ν s).val + 1) d, by omega⟩ = ν' := by
        funext s'
        by_cases hs : s' = s
        · subst hs
          rw [Function.update_self]
          exact Fin.ext (by have := (ν' s').isLt; simp only; omega)
        · rw [Function.update_of_ne hs, h1 s' hs]
      rw [h3, mul_comm]
  energy_comm s := by
    ext ν ν'
    rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    by_cases h : onMode s (tentLower d) ν ν' = 0
    · simp [h]
    · obtain ⟨h1, h2⟩ := onMode_tentLower_ne_zero h
      have h3 : ∑ s', ω s' * ((ν' s' : ℕ) : ℝ) = ∑ s', ω s' * ((ν s' : ℕ) : ℝ) + ω s := by
        have h4 : ∑ s' ∈ Finset.univ.erase s, ω s' * ((ν' s' : ℕ) : ℝ) =
            ∑ s' ∈ Finset.univ.erase s, ω s' * ((ν s' : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun s' hs => by rw [h1 s' (Finset.ne_of_mem_erase hs)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
          ← Finset.add_sum_erase _ (fun s' => ω s' * ((ν s' : ℕ) : ℝ)) (Finset.mem_univ s),
          h2, h4]
        push_cast
        ring
      rw [h3]
      push_cast
      ring
  b_comm s s' := by
    by_cases h : s = s'
    · rw [h]
    · exact onMode_comm h _ _
  b_comm_star_self s := by
    rw [onMode_conjTranspose, onMode_mul, onMode_mul, onMode_sub, tentLower_comm, onMode_diagonal]
  b_comm_star s s' h := by
    rw [onMode_conjTranspose]
    exact onMode_comm h _ _

end Modes

/-! ## The Hamiltonian and the storage channel with a cutoff -/

variable {k : ℕ} {b ι κ r : Type} [Fintype b] [DecidableEq b] [Fintype ι] [Fintype κ] [Fintype r]
  [DecidableEq r] {R d₀ : ℕ}

/-- The Hamiltonian of Theorem 3 with the cutoff `d` for the levels of each mode. -/
def FieldCoupling.cutoffHamiltonian (c : FieldCoupling k b ι κ r R d₀) (d : ℕ) :
    Matrix ((Spins k × b) × Levels r d) ((Spins k × b) × Levels r d) ℂ :=
  c.boundedPart ⊗ₖ (1 : Matrix (Levels r d) (Levels r d) ℂ) +
    (1 : Matrix (Spins k × b) (Spins k × b) ℂ) ⊗ₖ
      Matrix.diagonal (fun ν => (((tentModes d c.ω c.ω_pos).energy ν : ℝ) : ℂ)) +
    ∑ i, (c.P i ⊗ₖ c.D i) ⊗ₖ (tentModes d c.ω c.ω_pos).field (c.u i)

/-- The identification of `H_spin ⊗ B ⊗ ℂ^O` with `A ⊗ (G ⊗ B ⊗ ℂ^O)`. -/
def LogicalFactorization.frameWith {K : LocalCleaners} {G : Type} [Fintype G] [DecidableEq G]
    (fac : LogicalFactorization K k G) (b O : Type) [DecidableEq b] [DecidableEq O] :
    Matrix ((Spins k × b) × O) (Fin 2 × ((G × b) × O)) ℂ :=
  ((fac.frame : Matrix (Spins k × b) (Fin 2 × (G × b)) ℂ) ⊗ₖ (1 : Matrix O O ℂ)).submatrix id
    (Equiv.prodAssoc (Fin 2) (G × b) O).symm

/-- The storage channel for the Hamiltonian with the cutoff `d`. -/
def cutoffChannel {K : LocalCleaners} {G : Type} [Fintype G] [DecidableEq G]
    (fac : LogicalFactorization K k G) (c : FieldCoupling k b ι κ r R d₀) (d : ℕ) (β : ℝ≥0∞)
    (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  swapEvolveRead (fac.frameWith b (Levels r d)) (evolution (c.cutoffHamiltonian d) t)
    (gibbs (c.cutoffHamiltonian d) β)

/-! ## The comparison with the Hamiltonian without a cutoff -/

/-- The inclusion of the configurations with the cutoff `d` into all configurations. -/
def levelEmb (S r : Type) (d : ℕ) (x : S × Levels r d) : S × (r → ℕ) := (x.1, fun s => (x.2 s : ℕ))

open scoped InnerProduct lp in
/-- The operator `∑ c, J c (J m')† U† J a' (J a)† U J m (J c)†`. Its expectation in the state `ρ` is
the matrix element `a a'` of the storage channel at the matrix unit `|m⟩⟨m'|`. -/
def readWrite {ℋ X : Type} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (J : Fin 2 → ℓ²(X, ℂ) →L[ℂ] ℋ) (U : ℋ →L[ℂ] ℋ) (m m' a a' : Fin 2) : ℋ →L[ℂ] ℋ :=
  ∑ i, J i ∘L (J m')† ∘L U† ∘L J a' ∘L (J a)† ∘L U ∘L J m ∘L (J i)†

end SharedBath
