import SharedBath.FieldOperators
import SharedBath.Checks

/-!
# The Hamiltonian with modes is self-adjoint and has an eigenbasis

The Hamiltonian of `Fields.lean` is the closure of the operator
`(H₀ + H_B + ∑ i, V i) ⊗ 1 + 1 ⊗ H_f + ∑ i, (P i ⊗ D i) ⊗ X i` on the finite-particle vectors. This
file proves that it is self-adjoint (`FieldCoupling.isSelfAdjoint_hamiltonian`) and that there is an
orthonormal basis of eigenvectors (`FieldCoupling.exists_eigenbasis`).

The operator `1 ⊗ H_f` is diagonal in the occupation number basis, with the entries
`∑ s, ω s * ν s`. They tend to infinity, because the frequencies are positive and there are finitely
many modes. The bounded part and the fields are symmetric and infinitesimally small relative to
`1 ⊗ H_f`: for the operator `a_s` this follows from
`‖a_s φ‖² = ⟨φ, a_s† a_s φ⟩ ≤ ‖φ‖ ‖H_f φ‖ / ω s`. So the theorem on perturbations of diagonal
operators (`DiagonalPerturbation.exists_isResolvent`) applies.
-/

noncomputable section

namespace SharedBath

namespace FieldSpectrum

open CompactResolvent DiagonalPerturbation FieldOperators Filter
open scoped InnerProductSpace lp Kronecker Matrix Matrix.Norms.L2Operator

/-! ## The energy of the modes -/

section Energy

variable {n r : Type} [Fintype r] {ω : r → ℝ}

/-- The energy of the modes in the state `|ν⟩`. -/
def modeEnergy (ω : r → ℝ) (ν : r → ℕ) : ℝ := ∑ s, ω s * ν s

theorem modeEnergy_nonneg (hω : ∀ s, 0 < ω s) (ν : r → ℕ) : 0 ≤ modeEnergy ω ν :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hω s).le (Nat.cast_nonneg _)

theorem le_modeEnergy (hω : ∀ s, 0 < ω s) (ν : r → ℕ) (s : r) : ω s * ν s ≤ modeEnergy ω ν :=
  Finset.single_le_sum (f := fun s => ω s * (ν s : ℝ))
    (fun t _ => mul_nonneg (hω t).le (Nat.cast_nonneg _)) (Finset.mem_univ s)

/-- There are finitely many states with an energy below a given bound. -/
theorem tendsto_modeEnergy [Finite n] (hω : ∀ s, 0 < ω s) :
    Tendsto (fun p : n × (r → ℕ) => modeEnergy ω p.2) cofinite atTop := by
  refine tendsto_atTop.2 fun C => ?_
  have hfin : (Set.univ ×ˢ {ν | ∀ s, ν s ∈ Set.Iic ⌈C / ω s⌉₊} : Set (n × (r → ℕ))).Finite :=
    Set.finite_univ.prod (Set.Finite.pi' fun s => Set.finite_Iic _)
  refine hfin.subset fun p hp => ⟨Set.mem_univ _, fun s => ?_⟩
  have h1 : modeEnergy ω p.2 < C := not_le.1 hp
  have h2 : (p.2 s : ℝ) < C / ω s := by
    rw [lt_div_iff₀ (hω s), mul_comm]
    exact (le_modeEnergy hω p.2 s).trans_lt h1
  exact_mod_cast (h2.trans_le (Nat.le_ceil _)).le

end Energy

/-! ## The fields are small relative to the energy of the modes -/

section Fields

variable {n r : Type} [DecidableEq n] [Fintype r] {ω : r → ℝ}

/-- The energy of the modes as a diagonal operator. -/
abbrev energyOp (n : Type) (ω : r → ℝ) : Module.End ℂ (n × (r → ℕ) →₀ ℂ) :=
  diag fun p => (modeEnergy ω p.2 : ℂ)

/-- The number of particles in the mode `s` is bounded relative to the energy. -/
theorem norm_number_le (hω : ∀ s, 0 < ω s) (s : r) (φ : n × (r → ℕ) →₀ ℂ) :
    ‖finiteVectors _ (diag (fun p : n × (r → ℕ) => (p.2 s : ℂ)) φ)‖ ≤
      (ω s)⁻¹ * ‖finiteVectors _ (energyOp n ω φ)‖ := by
  refine norm_finiteVectors_le (inv_nonneg.2 (hω s).le) fun p => ?_
  rw [diag_apply, diag_apply, norm_mul, norm_mul, ← mul_assoc, Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg (modeEnergy_nonneg hω _)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [inv_mul_eq_div, le_div_iff₀ (hω s), mul_comm]
  exact le_modeEnergy hω p.2 s

variable [Fintype n] [DecidableEq r]

/-- The lowering operator is infinitesimally small relative to the energy of the modes. -/
theorem small_annihilation (hω : ∀ s, 0 < ω s) (s : r) :
    RelativelySmall (energyOp n ω) (tensorOp 1 (annihilation s)) := by
  refine relativelySmall_of_adjointPair (adjointPair_tensorOp Matrix.conjTranspose_one
    (conj_annihilation_single s)) (inv_nonneg.2 (hω s).le) le_rfl fun φ => ?_
  rw [tensorOp_mul, one_mul, tensorOp_one_eq_diag (creation_mul_annihilation_single s), zero_mul,
    add_zero]
  exact norm_number_le hω s φ

/-- The raising operator is infinitesimally small relative to the energy of the modes. -/
theorem small_creation (hω : ∀ s, 0 < ω s) (s : r) :
    RelativelySmall (energyOp n ω) (tensorOp 1 (creation s)) := by
  refine relativelySmall_of_adjointPair (adjointPair_tensorOp Matrix.conjTranspose_one
    (conj_creation_single s)) (inv_nonneg.2 (hω s).le) zero_le_one fun φ => ?_
  have h1 : diag (fun p : n × (r → ℕ) => (p.2 s + 1 : ℂ)) φ =
      diag (fun p : n × (r → ℕ) => (p.2 s : ℂ)) φ + φ := Finsupp.ext fun p => by
    rw [Finsupp.add_apply, diag_apply, diag_apply, add_mul, one_mul]
  rw [tensorOp_mul, one_mul, tensorOp_one_eq_diag (annihilation_mul_creation_single s), h1, map_add,
    one_mul]
  exact (norm_add_le _ _).trans (add_le_add_left (norm_number_le hω s φ) _)

/-- A field `X = ∑ s, u s • (a_s + a_s†)`, tensored with a matrix, is infinitesimally small relative
to the energy of the modes. -/
theorem small_field (hω : ∀ s, 0 < ω s) (M : Matrix n n ℂ) (u : r → ℝ) :
    RelativelySmall (energyOp n ω)
      (tensorOp M (∑ s, (u s : ℂ) • (annihilation s + creation s))) := by
  have h1 : tensorOp M (∑ s, (u s : ℂ) • (annihilation s + creation s)) =
      tensorOp M 1 * tensorHom 1 (∑ s, (u s : ℂ) • (annihilation s + creation s)) := by
    show _ = tensorOp M 1 * tensorOp 1 _
    rw [tensorOp_mul, mul_one, one_mul]
  rw [h1, map_sum]
  refine RelativelySmall.bounded_mul (norm_nonneg M) (norm_tensorOp_one_le M)
    (RelativelySmall.sum _ fun s _ => ?_)
  rw [map_smul, map_add]
  exact ((small_annihilation hω s).add (small_creation hω s)).smul _

/-- A field `X = ∑ s, u s • (a_s + a_s†)`, tensored with a Hermitian matrix, is symmetric. -/
theorem adjointPair_field {M : Matrix n n ℂ} (hM : M.IsHermitian) (u : r → ℝ) :
    AdjointPair (tensorOp M (∑ s, (u s : ℂ) • (annihilation s + creation s)))
      (tensorOp M (∑ s, (u s : ℂ) • (annihilation s + creation s))) := by
  refine adjointPair_tensorOp hM fun ν μ => ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul, map_sum, map_mul,
    map_add, Complex.conj_ofReal, conj_annihilation_single, conj_creation_single]
  exact Finset.sum_congr rfl fun s _ => by rw [add_comm]

end Fields

/-! ## The Hamiltonian -/

section Hamiltonian

variable {k : ℕ} {b ι κ r : Type} [Fintype b] [DecidableEq b] [Fintype ι] [Fintype κ] {R d₀ : ℕ}

/-- The part of the Hamiltonian without the modes is Hermitian. -/
theorem boundedPart_isHermitian (c : FieldCoupling k b ι κ r R d₀) :
    c.boundedPart.IsHermitian := by
  have h0 : (H0 k).IsHermitian := by
    rw [Matrix.IsHermitian, H0, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => Q_isHermitian k j
  rw [Matrix.IsHermitian, FieldCoupling.boundedPart, Matrix.conjTranspose_add,
    Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_one, h0.eq, c.HB_hermitian.eq,
    Matrix.conjTranspose_sum, Finset.sum_congr rfl fun i _ => (c.V_hermitian i).eq]

variable [Fintype r] [DecidableEq r]

/-- The Hamiltonian of the modes is diagonal in the occupation number basis. -/
theorem modeHamiltonian_single (c : FieldCoupling k b ι κ r R d₀) (ν : r → ℕ) :
    c.modeHamiltonian (Finsupp.single ν 1) = Finsupp.single ν (modeEnergy c.ω ν : ℂ) := by
  rw [FieldCoupling.modeHamiltonian, LinearMap.sum_apply]
  simp_rw [LinearMap.smul_apply, creation_mul_annihilation_single, Finsupp.smul_single, smul_eq_mul]
  rw [← Finsupp.single_finsetSum, modeEnergy]
  push_cast
  rfl

/-- The Hamiltonian with modes has a compact symmetric resolvent. -/
theorem exists_isResolvent_hamiltonian (c : FieldCoupling k b ι κ r R d₀) :
    ∃ (z : ℝ) (G : ℓ²((Spins k × b) × (r → ℕ), ℂ) →L[ℂ] ℓ²((Spins k × b) × (r → ℕ), ℂ)),
      IsResolvent c.hamiltonian z G ∧ G.IsSymmetric ∧ IsCompactOperator G := by
  have h1 : c.finiteHamiltonian = energyOp (Spins k × b) c.ω +
      (tensorOp c.boundedPart 1 + ∑ i, tensorOp (c.P i ⊗ₖ c.D i) (c.field i)) := by
    rw [FieldCoupling.finiteHamiltonian, tensorOp_one_eq_diag (modeHamiltonian_single c)]
    abel
  rw [FieldCoupling.hamiltonian, h1]
  refine exists_isResolvent (f := fun p => modeEnergy c.ω p.2)
    (fun p => modeEnergy_nonneg c.ω_pos p.2) (tendsto_modeEnergy c.ω_pos)
    (fun φ p => diag_apply _ φ p) (AdjointPair.add ?_ (AdjointPair.sum _ fun i _ => ?_))
    (RelativelySmall.add ?_ (RelativelySmall.sum _ fun i _ => ?_))
  · refine adjointPair_tensorOp (boundedPart_isHermitian c) fun ν μ => ?_
    classical
    rw [Module.End.one_apply, Module.End.one_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : ν = μ
    · rw [ite_eq_left h, ite_eq_left h.symm, map_one]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), map_zero]
  · refine adjointPair_field ?_ (c.u i)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, (c.D_hermitian i).eq]
    exact congrArg (· ⊗ₖ c.D i) (c.P_hermitian i)
  · exact relativelySmall_of_bounded (norm_nonneg _) (norm_tensorOp_one_le _)
  · exact small_field c.ω_pos _ (c.u i)

end Hamiltonian

end FieldSpectrum

open FieldSpectrum

variable {k : ℕ} {b ι κ r : Type} [Fintype b] [DecidableEq b] [Fintype ι] [Fintype κ] [Fintype r]
  [DecidableEq r] {R d₀ : ℕ}

/-- The Hamiltonian has an orthonormal basis of eigenvectors. -/
theorem FieldCoupling.exists_eigenbasis (c : FieldCoupling k b ι κ r R d₀) :
    ∃ I : Type, Nonempty (Eigenbasis c.hamiltonian I) := by
  obtain ⟨z, G, h, hs, hc⟩ := exists_isResolvent_hamiltonian c
  exact h.exists_eigenbasis hs hc

/-- The Hamiltonian is self-adjoint. -/
theorem FieldCoupling.isSelfAdjoint_hamiltonian (c : FieldCoupling k b ι κ r R d₀) :
    IsSelfAdjoint c.hamiltonian := by
  obtain ⟨z, G, h, hs, -⟩ := exists_isResolvent_hamiltonian c
  exact h.isSelfAdjoint hs

end SharedBath
