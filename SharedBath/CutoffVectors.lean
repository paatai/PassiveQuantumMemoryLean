import SharedBath.Cutoff

/-!
# The Hamiltonian with a cutoff on finite-particle vectors

The Hamiltonian of Theorem 3 with the cutoff `d` and the one without a cutoff have the same matrix
elements between a configuration with the occupation numbers `μ s`, where `2 * μ s + 1 ≤ d`, and an
arbitrary configuration, see `cutoffHamiltonian_apply_mul`. The reason is that the matrix elements
`√(tent d m)` of the lowering operator with a cutoff agree with the matrix elements `√m` of the
annihilation operator for `2 * m ≤ d + 1`.

The first part of the file computes the matrix elements of the operators `annihilation`, `creation`
and `tensorOp` of `Fields.lean` in the occupation number basis. The second part compares them with
the operators with a cutoff. The consequence for a fixed finite-particle vector and large `d` is
`eventually_cutoffHamiltonian_mulVec`.
-/

noncomputable section

namespace SharedBath.CutoffVectors

open scoped Kronecker Matrix
open Filter

variable {n κ r : Type} [Fintype n] [DecidableEq n] [Fintype κ] [Fintype r] [DecidableEq r]

/-! ## Matrix elements on the finite-particle vectors -/

omit [DecidableEq n] [Fintype r] [DecidableEq r] in
/-- The matrix elements of `M ⊗ T`. -/
theorem tensorOp_single_apply (M : Matrix n n ℂ) (T : Module.End ℂ (FiniteParticle r)) (x y : n)
    (μ ν : r → ℕ) (a : ℂ) : tensorOp M T (Finsupp.single (x, μ) a) (y, ν) =
      M y x * T (Finsupp.single μ 1) ν * a := by
  rw [tensorOp, Finsupp.linearCombination_single, Finsupp.smul_apply, Finsupp.finsetSum_apply,
    smul_eq_mul, mul_comm]
  congr 1
  rw [Finset.sum_eq_single y]
  · rw [Finsupp.smul_apply, Finsupp.mapDomain_apply_of_injective (Prod.mk_right_injective y),
      smul_eq_mul]
  · intro y' _ hy'
    rw [Finsupp.smul_apply, Finsupp.mapDomain_of_notMem_range, smul_zero]
    rintro ⟨ν', h⟩
    exact hy' (Prod.ext_iff.1 h).1
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The matrix elements of the annihilation operator. -/
theorem annihilation_single_apply (s : r) (μ ν : r → ℕ) :
    annihilation s (Finsupp.single μ 1) ν =
      if (∀ s', s' ≠ s → ν s' = μ s') ∧ μ s = ν s + 1 then (Real.sqrt (μ s) : ℂ) else 0 := by
  rw [annihilation, Finsupp.linearCombination_single, one_smul]
  by_cases h : (∀ s', s' ≠ s → ν s' = μ s') ∧ μ s = ν s + 1
  · have h1 : μ - Pi.single s 1 = ν := by
      funext s'
      by_cases hs : s' = s
      · subst hs
        simp [h.2]
      · simp [hs, h.1 s' hs]
    rw [ite_eq_left h, h1, Finsupp.single_eq_same]
  · rw [ite_eq_right h]
    by_cases h0 : μ s = 0
    · simp [h0]
    · rw [Finsupp.single_apply, ite_eq_right fun h1 => h ⟨fun s' hs => ?_, ?_⟩]
      · simp [← h1, hs]
      · have h2 : ν s = μ s - 1 := by simp [← h1]
        omega

/-- The matrix elements of the creation operator. -/
theorem creation_single_apply (s : r) (μ ν : r → ℕ) :
    creation s (Finsupp.single μ 1) ν =
      if (∀ s', s' ≠ s → ν s' = μ s') ∧ ν s = μ s + 1 then (Real.sqrt (ν s) : ℂ) else 0 := by
  rw [creation, Finsupp.linearCombination_single, one_smul]
  by_cases h : (∀ s', s' ≠ s → ν s' = μ s') ∧ ν s = μ s + 1
  · have h1 : μ + Pi.single s 1 = ν := by
      funext s'
      by_cases hs : s' = s
      · subst hs
        simp [h.2]
      · simp [hs, h.1 s' hs]
    rw [ite_eq_left h, h1, Finsupp.single_eq_same, h.2]
    push_cast
    rfl
  · rw [ite_eq_right h, Finsupp.single_apply, ite_eq_right fun h1 => h ⟨fun s' hs => ?_, ?_⟩]
    · simp [← h1, hs]
    · simp [← h1]

omit [Fintype r] in
/-- The operator `a_s† a_s` is diagonal in the occupation number basis. -/
theorem creation_annihilation_single (s : r) (μ : r → ℕ) :
    (creation s * annihilation s) (Finsupp.single μ 1) = Finsupp.single μ (μ s : ℂ) := by
  rw [Module.End.mul_apply, annihilation, Finsupp.linearCombination_single, one_smul, creation,
    Finsupp.linearCombination_single]
  by_cases h0 : μ s = 0
  · simp [h0]
  · have h1 : μ - Pi.single s 1 + Pi.single s 1 = μ := by
      funext s'
      by_cases hs : s' = s
      · subst hs
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [hs]
    have h2 : (((μ - Pi.single s 1 : r → ℕ) s : ℕ) : ℝ) + 1 = μ s := by
      have h3 : (μ - Pi.single s 1 : r → ℕ) s + 1 = μ s := by
        simp only [Pi.sub_apply, Pi.single_eq_same]
        omega
      exact_mod_cast h3
    rw [h1, h2, Finsupp.smul_single, smul_eq_mul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-! ## Matrix elements with a cutoff -/

/-- The matrix elements of the lowering operator with a cutoff, in terms of occupation numbers. -/
theorem onMode_tentLower_apply {d : ℕ} (s : r) (ν μ : Levels r d) :
    onMode s (tentLower d) ν μ =
      if (∀ s', s' ≠ s → (ν s' : ℕ) = μ s') ∧ (μ s : ℕ) = ν s + 1 then
        (Real.sqrt (tent d (μ s)) : ℂ) else 0 := by
  simp only [onMode, tentLower, Fin.ext_iff]
  split_ifs with h1 h2 h3 h3 h3 <;> first | rfl | (exfalso; tauto)

theorem tent_eq_self {d m : ℕ} (h : 2 * m ≤ d + 1) : tent d m = m := by
  simp only [tent]
  omega

/-- The lowering operator with a cutoff agrees with the annihilation operator on small occupation
numbers. -/
theorem lower_apply_eq {d : ℕ} (ω : r → ℝ) (hω : ∀ s, 0 < ω s) (s : r) (ν μ : Levels r d)
    (hμ : 2 * (μ s : ℕ) + 1 ≤ d) :
    (tentModes d ω hω).b s ν μ =
      annihilation s (Finsupp.single (fun s => (μ s : ℕ)) 1) fun s => (ν s : ℕ) := by
  rw [annihilation_single_apply]
  change onMode s (tentLower d) ν μ = _
  rw [onMode_tentLower_apply, tent_eq_self (by omega)]

/-- The raising operator with a cutoff agrees with the creation operator on small occupation
numbers. -/
theorem raise_apply_eq {d : ℕ} (ω : r → ℝ) (hω : ∀ s, 0 < ω s) (s : r) (ν μ : Levels r d)
    (hμ : 2 * (μ s : ℕ) + 1 ≤ d) :
    ((tentModes d ω hω).b s)ᴴ ν μ =
      creation s (Finsupp.single (fun s => (μ s : ℕ)) 1) fun s => (ν s : ℕ) := by
  rw [creation_single_apply]
  change star (onMode s (tentLower d) μ ν) = _
  rw [onMode_tentLower_apply]
  by_cases h : (∀ s', s' ≠ s → (ν s' : ℕ) = μ s') ∧ (ν s : ℕ) = μ s + 1
  · rw [ite_eq_left h, ite_eq_left ⟨fun s' hs => (h.1 s' hs).symm, h.2⟩, Complex.star_def,
      Complex.conj_ofReal, tent_eq_self (by omega)]
  · rw [ite_eq_right h, ite_eq_right fun h1 => h ⟨fun s' hs => (h1.1 s' hs).symm, h1.2⟩, star_zero]

omit [DecidableEq n] [Fintype r] [DecidableEq r] in
/-- If `A` has the matrix elements of `T`, then `M ⊗ A` has the matrix elements of `M ⊗ T`. -/
theorem kronecker_apply_eq (M : Matrix n n ℂ) {d : ℕ} {A : Matrix (Levels r d) (Levels r d) ℂ}
    {T : Module.End ℂ (FiniteParticle r)} {x y : n × Levels r d}
    (h : A y.2 x.2 = T (Finsupp.single (fun s => (x.2 s : ℕ)) 1) fun s => (y.2 s : ℕ)) (a : ℂ) :
    (M ⊗ₖ A) y x * a =
      tensorOp M T (Finsupp.single (levelEmb n r d x) a) (levelEmb n r d y) := by
  rw [levelEmb, levelEmb, tensorOp_single_apply, Matrix.kroneckerMap_apply, h]

/-! ## The Hamiltonian -/

omit [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] in
theorem levelEmb_injective (d : ℕ) : Function.Injective (levelEmb n r d) := fun x y h => by
  have h1 := Prod.ext_iff.1 h
  exact Prod.ext h1.1 (funext fun s => Fin.ext (congrFun h1.2 s))

omit [Fintype n] [DecidableEq n] [DecidableEq r] in
/-- Every configuration belongs to the range of the inclusion if the cutoff is large. -/
theorem eventually_mem_range_levelEmb (x : n × (r → ℕ)) :
    ∀ᶠ d in atTop, x ∈ Set.range (levelEmb n r d) := by
  filter_upwards [eventually_ge_atTop (∑ s, x.2 s)] with d hd
  exact ⟨(x.1, fun s => ⟨x.2 s, Nat.lt_succ_of_le ((Finset.single_le_sum
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans hd)⟩), rfl⟩

variable {k : ℕ} {b ι : Type} [Fintype b] [DecidableEq b] [Fintype ι] {R d₀ : ℕ}

/-- The matrix elements of the Hamiltonian with a cutoff at small occupation numbers are those of
the Hamiltonian without a cutoff. -/
theorem cutoffHamiltonian_apply_mul (c : FieldCoupling k b ι κ r R d₀) {d : ℕ}
    {x : (Spins k × b) × Levels r d} (hx : ∀ s, 2 * (x.2 s : ℕ) + 1 ≤ d)
    (y : (Spins k × b) × Levels r d) (a : ℂ) :
    c.cutoffHamiltonian d y x * a =
      c.finiteHamiltonian (Finsupp.single (levelEmb _ r d x) a) (levelEmb _ r d y) := by
  have hν : ((fun s => (x.2 s : ℕ)) = fun s => (y.2 s : ℕ)) ↔ y.2 = x.2 :=
    ⟨fun h => funext fun s => Fin.ext (congrFun h s).symm, fun h => by rw [h]⟩
  rw [FieldCoupling.cutoffHamiltonian, FieldCoupling.finiteHamiltonian, Matrix.add_apply,
    Matrix.add_apply, Matrix.sum_apply, add_mul, add_mul, Finset.sum_mul, LinearMap.add_apply,
    LinearMap.add_apply, LinearMap.sum_apply, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.finsetSum_apply]
  congr 1
  · congr 1
    · refine kronecker_apply_eq _ ?_ a
      rw [Module.End.one_apply, Finsupp.single_apply, Matrix.one_apply]
      simp only [hν]
    · refine kronecker_apply_eq _ ?_ a
      rw [FieldCoupling.modeHamiltonian, LinearMap.sum_apply, Finsupp.finsetSum_apply,
        Matrix.diagonal_apply]
      simp only [LinearMap.smul_apply, creation_annihilation_single, Finsupp.smul_apply,
        Finsupp.single_apply, hν, smul_eq_mul, mul_ite, mul_zero]
      split_ifs with h
      · rw [h]
        simp [tentModes]
      · simp
  · refine Finset.sum_congr rfl fun i _ => kronecker_apply_eq _ ?_ a
    rw [FieldCoupling.field, ModeSystem.field, LinearMap.sum_apply, Finsupp.finsetSum_apply,
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.smul_apply, Matrix.add_apply, LinearMap.smul_apply, LinearMap.add_apply,
      Finsupp.smul_apply, Finsupp.add_apply, lower_apply_eq c.ω c.ω_pos s _ _ (hx s),
      raise_apply_eq c.ω c.ω_pos s _ _ (hx s)]

/-- On a fixed finite-particle vector the Hamiltonian with a large cutoff acts like the Hamiltonian
without a cutoff. -/
theorem eventually_cutoffHamiltonian_mulVec (c : FieldCoupling k b ι κ r R d₀)
    (φ : (Spins k × b) × (r → ℕ) →₀ ℂ) :
    ∀ᶠ d : ℕ in atTop, ∀ y, (c.cutoffHamiltonian d *ᵥ fun z => φ (levelEmb _ r d z)) y =
      c.finiteHamiltonian φ (levelEmb _ r d y) := by
  induction φ using Finsupp.induction_linear with
  | zero =>
    refine Eventually.of_forall fun d y => ?_
    have h : (fun z : (Spins k × b) × Levels r d => (0 : (Spins k × b) × (r → ℕ) →₀ ℂ)
        (levelEmb _ r d z)) = 0 := rfl
    rw [h, Matrix.mulVec_zero, map_zero]
    rfl
  | add f g hf hg =>
    filter_upwards [hf, hg] with d h1 h2 y
    have h : (fun z : (Spins k × b) × Levels r d => (f + g) (levelEmb _ r d z)) =
        (fun z => f (levelEmb _ r d z)) + fun z => g (levelEmb _ r d z) := rfl
    rw [h, Matrix.mulVec_add, Pi.add_apply, h1, h2, map_add, Finsupp.add_apply]
  | single x a =>
    filter_upwards [eventually_ge_atTop (2 * ∑ s, x.2 s + 1)] with d hd y
    have hx : ∀ s, 2 * x.2 s + 1 ≤ d := fun s => by
      have h := Finset.single_le_sum (f := x.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
      omega
    set x' : (Spins k × b) × Levels r d := (x.1, fun s => ⟨x.2 s, by have := hx s; omega⟩)
    have h1 : levelEmb _ r d x' = x := rfl
    rw [← h1, ← cutoffHamiltonian_apply_mul c hx y a, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single x']
    · rw [Finsupp.single_eq_same]
    · intro z _ hz
      rw [Finsupp.single_eq_of_ne fun h => hz (levelEmb_injective d h), mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h

end SharedBath.CutoffVectors
