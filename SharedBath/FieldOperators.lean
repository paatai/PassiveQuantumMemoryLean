import SharedBath.DiagonalPerturbation

/-!
# Operators on `ℂ^n` tensored with the finite-particle vectors

This file contains the algebra of the operators `M ⊗ T` (`tensorOp`), where `M` is a matrix and `T`
an operator on the finite-particle vectors of the modes, and of the lowering and raising operators.

* `(M ⊗ S) (N ⊗ T) = (M N) ⊗ (S T)`, and `M ⊗ T` is linear in `T`.
* If `T` and `T'` have adjoint matrix elements, then `M ⊗ T` and `M† ⊗ T'` are adjoint to each
  other.
* `a_s` and `a_s†` have adjoint matrix elements, `a_s† a_s |ν⟩ = ν s |ν⟩`, and
  `a_s a_s† |ν⟩ = (ν s + 1) |ν⟩`.
* The norm of `M ⊗ 1` is at most the operator norm of `M`.
-/

noncomputable section

namespace SharedBath

namespace FieldOperators

open DiagonalPerturbation
open scoped InnerProductSpace lp Matrix Matrix.Norms.L2Operator

section Modes

variable {n r : Type} [Fintype n]

theorem tensorOp_single (M : Matrix n n ℂ) (T : Module.End ℂ (FiniteParticle r))
    (p : n × (r → ℕ)) : tensorOp M T (Finsupp.single p 1) =
      ∑ y, M y p.1 • (T (Finsupp.single p.2 1)).mapDomain (Prod.mk y) := by
  rw [tensorOp, Finsupp.linearCombination_single, one_smul]

/-- The operator `M ⊗ T` maps `|x⟩ ⊗ ψ` to `∑ y, M y x • |y⟩ ⊗ T ψ`. -/
theorem tensorOp_mapDomain (M : Matrix n n ℂ) (T : Module.End ℂ (FiniteParticle r)) (x : n)
    (ψ : FiniteParticle r) : tensorOp M T (ψ.mapDomain (Prod.mk x)) =
      ∑ y, M y x • (T ψ).mapDomain (Prod.mk y) := by
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add ψ ψ' h h' =>
    simp only [Finsupp.mapDomain_add, map_add, h, h', smul_add, Finset.sum_add_distrib]
  | single ν a =>
    have h1 : Finsupp.single ν a = a • Finsupp.single ν (1 : ℂ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, Finsupp.mapDomain_smul, Finsupp.mapDomain_single, map_smul, tensorOp_single,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, Finsupp.mapDomain_smul, smul_comm]

/-- The product rule `(M ⊗ S) (N ⊗ T) = (M N) ⊗ (S T)`. -/
theorem tensorOp_mul (M N : Matrix n n ℂ) (S T : Module.End ℂ (FiniteParticle r)) :
    tensorOp M S * tensorOp N T = tensorOp (M * N) (S * T) := by
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  show tensorOp M S (tensorOp N T (Finsupp.single p 1)) =
    tensorOp (M * N) (S * T) (Finsupp.single p 1)
  rw [tensorOp_single, tensorOp_single, map_sum]
  simp_rw [map_smul, tensorOp_mapDomain, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_comm]
  rfl

/-- The operator `M ⊗ T` is linear in `T`. -/
def tensorHom (M : Matrix n n ℂ) :
    Module.End ℂ (FiniteParticle r) →ₗ[ℂ] Module.End ℂ (n × (r → ℕ) →₀ ℂ) where
  toFun := tensorOp M
  map_add' S T := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    show tensorOp M (S + T) (Finsupp.single p 1) =
      tensorOp M S (Finsupp.single p 1) + tensorOp M T (Finsupp.single p 1)
    simp only [tensorOp_single, LinearMap.add_apply, Finsupp.mapDomain_add, smul_add,
      Finset.sum_add_distrib]
  map_smul' z T := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    show tensorOp M (z • T) (Finsupp.single p 1) = z • tensorOp M T (Finsupp.single p 1)
    simp only [tensorOp_single, LinearMap.smul_apply, Finsupp.mapDomain_smul, Finset.smul_sum,
      smul_comm z]

/-- The matrix elements of `M ⊗ T`. -/
theorem tensorOp_single_apply (M : Matrix n n ℂ) (T : Module.End ℂ (FiniteParticle r)) (x y : n)
    (ν μ : r → ℕ) : tensorOp M T (Finsupp.single (x, ν) 1) (y, μ) =
      M y x * T (Finsupp.single ν 1) μ := by
  rw [tensorOp_single, Finsupp.finsetSum_apply, Finset.sum_eq_single y]
  · rw [Finsupp.smul_apply, Finsupp.mapDomain_apply_of_injective (Prod.mk_right_injective y),
      smul_eq_mul]
  · intro z _ hz
    rw [Finsupp.smul_apply, Finsupp.mapDomain_of_notMem_range, smul_zero]
    rintro ⟨μ', h⟩
    exact hz (congrArg Prod.fst h)
  · exact fun h => absurd (Finset.mem_univ y) h

/-- The operator `M ⊗ 1` acts on the first variable by the matrix `M`. -/
theorem tensorOp_one_apply (M : Matrix n n ℂ) (φ : n × (r → ℕ) →₀ ℂ) (y : n) (ν : r → ℕ) :
    tensorOp M 1 φ (y, ν) = ∑ x, M y x * φ (x, ν) := by
  classical
  induction φ using Finsupp.induction_linear with
  | zero => simp
  | add φ ψ h h' =>
    simp only [map_add, Finsupp.add_apply, h, h', mul_add, Finset.sum_add_distrib]
  | single p a =>
    obtain ⟨x, μ⟩ := p
    have h1 : Finsupp.single (x, μ) a = a • Finsupp.single (x, μ) (1 : ℂ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, Finsupp.smul_apply, tensorOp_single_apply, Module.End.one_apply,
      Finset.sum_eq_single x]
    · rw [Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply]
      by_cases h : μ = ν
      · simp [h, mul_comm]
      · simp [h]
    · intro z _ hz
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero, mul_zero]
      exact fun h => hz (congrArg Prod.fst h)
    · exact fun h => absurd (Finset.mem_univ x) h

/-- If `T` is diagonal in the occupation number basis, then so is `1 ⊗ T`. -/
theorem tensorOp_one_eq_diag [DecidableEq n] {T : Module.End ℂ (FiniteParticle r)} {g : (r → ℕ) → ℂ}
    (h : ∀ ν, T (Finsupp.single ν 1) = Finsupp.single ν (g ν)) :
    tensorOp (1 : Matrix n n ℂ) T = diag fun p => g p.2 := by
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  show tensorOp 1 T (Finsupp.single p 1) = diag _ (Finsupp.single p 1)
  rw [tensorOp_single, Finset.sum_eq_single p.1, h, Finsupp.mapDomain_single,
    Matrix.one_apply_eq, one_smul, diag, Finsupp.linearCombination_single, one_smul]
  · intro y _ hy
    rw [Matrix.one_apply_ne hy, zero_smul]
  · exact fun h => absurd (Finset.mem_univ p.1) h

/-- The operators `M ⊗ T` and `M† ⊗ T'` are adjoint to each other if `T` and `T'` have adjoint
matrix elements. -/
theorem adjointPair_tensorOp [DecidableEq n] [Fintype r] {M M' : Matrix n n ℂ} (hM : Mᴴ = M')
    {T T' : Module.End ℂ (FiniteParticle r)}
    (hT : ∀ ν μ, (starRingEnd ℂ) (T (Finsupp.single ν 1) μ) = T' (Finsupp.single μ 1) ν) :
    AdjointPair (tensorOp M T) (tensorOp M' T') := adjointPair_of_single fun p q => by
  obtain ⟨x, ν⟩ := p
  obtain ⟨y, μ⟩ := q
  rw [tensorOp_single_apply, tensorOp_single_apply, map_mul, hT, ← hM]
  rfl

/-! ### Lowering and raising operators -/

variable [DecidableEq r]

theorem annihilation_single (s : r) (ν : r → ℕ) : annihilation s (Finsupp.single ν 1) =
    Finsupp.single (ν - Pi.single s 1) (Real.sqrt (ν s) : ℂ) := by
  rw [annihilation, Finsupp.linearCombination_single, one_smul]

theorem creation_single (s : r) (ν : r → ℕ) : creation s (Finsupp.single ν 1) =
    Finsupp.single (ν + Pi.single s 1) (Real.sqrt (ν s + 1) : ℂ) := by
  rw [creation, Finsupp.linearCombination_single, one_smul]

theorem sub_single_add_single {s : r} {ν : r → ℕ} (h : ν s ≠ 0) :
    ν - Pi.single s 1 + Pi.single s 1 = ν := by
  funext t
  rw [Pi.add_apply, Pi.sub_apply]
  by_cases ht : t = s
  · subst ht
    rw [Pi.single_eq_same]
    omega
  · rw [Pi.single_eq_of_ne ht, Nat.sub_zero, Nat.add_zero]

theorem add_single_sub_single (s : r) (ν : r → ℕ) : ν + Pi.single s 1 - Pi.single s 1 = ν :=
  funext fun t => Nat.add_sub_cancel (ν t) _

/-- The matrix elements of `a_s` and `a_s†` are adjoint to each other. -/
theorem conj_annihilation_single (s : r) (ν μ : r → ℕ) :
    (starRingEnd ℂ) (annihilation s (Finsupp.single ν 1) μ) =
      creation s (Finsupp.single μ 1) ν := by
  classical
  rw [annihilation_single, creation_single, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h : μ + Pi.single s 1 = ν
  · subst h
    rw [ite_eq_left (add_single_sub_single _ _), ite_eq_left rfl, Complex.conj_ofReal,
      Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one]
  · rw [ite_eq_right h]
    split_ifs with h'
    · have h0 : ν s = 0 := by
        by_contra h0
        exact h (by rw [← h', sub_single_add_single h0])
      rw [h0, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, map_zero]
    · exact map_zero _

theorem conj_creation_single (s : r) (ν μ : r → ℕ) :
    (starRingEnd ℂ) (creation s (Finsupp.single ν 1) μ) =
      annihilation s (Finsupp.single μ 1) ν := by
  rw [← conj_annihilation_single, Complex.conj_conj]

/-- The number operator `a_s† a_s`. -/
theorem creation_mul_annihilation_single (s : r) (ν : r → ℕ) :
    (creation s * annihilation s) (Finsupp.single ν 1) = Finsupp.single ν (ν s : ℂ) := by
  rw [Module.End.mul_apply, annihilation_single, creation, Finsupp.linearCombination_single,
    Finsupp.smul_single, smul_eq_mul]
  by_cases h : ν s = 0
  · rw [h, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, Finsupp.single_zero,
      Nat.cast_zero, Finsupp.single_zero]
  · have h1 := sub_single_add_single h
    have h2 : (((ν - Pi.single s 1 : r → ℕ) s : ℕ) : ℝ) + 1 = ν s := by
      have := congrFun h1 s
      rw [Pi.add_apply, Pi.single_eq_same] at this
      exact_mod_cast this
    rw [h1, h2, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]

/-- The operator `a_s a_s†` is the number operator plus one. -/
theorem annihilation_mul_creation_single (s : r) (ν : r → ℕ) :
    (annihilation s * creation s) (Finsupp.single ν 1) = Finsupp.single ν (ν s + 1 : ℂ) := by
  rw [Module.End.mul_apply, creation_single, annihilation, Finsupp.linearCombination_single,
    Finsupp.smul_single, smul_eq_mul, add_single_sub_single, Pi.add_apply, Pi.single_eq_same,
    Nat.cast_add, Nat.cast_one, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ ν s + 1)]
  push_cast
  rfl

end Modes

/-! ## Norms -/

/-- The norm in `ℓ²(X)` of a finitely supported function is a finite sum. -/
theorem norm_sq_finiteVectors {X : Type} [DecidableEq X] (φ : X →₀ ℂ) {s : Finset X}
    (hs : φ.support ⊆ s) : ‖finiteVectors X φ‖ ^ 2 = ∑ x ∈ s, ‖φ x‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (finiteVectors X φ)
  have h2 : (2 : ENNReal).toReal = (2 : ℕ) := by norm_num
  simp only [h2, Real.rpow_natCast, finiteVectors_apply] at h
  rw [h, tsum_eq_sum]
  intro x hx
  rw [Finsupp.notMem_support_iff.1 fun h => hx (hs h), norm_zero]
  norm_num

/-- The operator `M ⊗ 1` is bounded by the operator norm of `M`. -/
theorem norm_tensorOp_one_le {n r : Type} [Fintype n] [DecidableEq n] [Fintype r]
    (M : Matrix n n ℂ) (φ : n × (r → ℕ) →₀ ℂ) :
    ‖finiteVectors _ (tensorOp M 1 φ)‖ ≤ ‖M‖ * ‖finiteVectors _ φ‖ := by
  let S : Finset (r → ℕ) := φ.support.image Prod.snd
  have h1 : φ.support ⊆ Finset.univ ×ˢ S := fun p hp =>
    Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hp⟩
  have h2 : (tensorOp M 1 φ).support ⊆ Finset.univ ×ˢ S := fun p hp => by
    refine Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨y, ν⟩ := p
    rw [Finsupp.mem_support_iff, tensorOp_one_apply] at hp
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    exact Finset.mem_image.2 ⟨(x, ν), Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hx), rfl⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_sq_finiteVectors φ h1, norm_sq_finiteVectors _ h2, Finset.sum_product_right,
    Finset.sum_product_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun ν _ => ?_
  have h3 := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 fun x => φ (x, ν))
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h4
  refine (Eq.trans_le ?_ h4)
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [tensorOp_one_apply]
  rfl

end FieldOperators

end SharedBath
