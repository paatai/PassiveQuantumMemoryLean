import SharedBath.FieldChannel
import SharedBath.FieldSpectrum

/-!
# The storage channel does not depend on the eigenbasis

For a bath with harmonic modes, the Gibbs state and the time evolution are defined by an orthonormal
basis of eigenvectors of the Hamiltonian `H`. If eigenvalues coincide, then there are several such
bases. This file shows that they all give the same state, the same time evolution and the same
storage channel (`fieldStorageChannel_independent`).

Let `ψ i` and `ψ' j` be two such bases, with the eigenvalues `E i` and `E' j`. Since `H` is
self-adjoint, `ψ i` and `ψ' j` are orthogonal if `E i ≠ E' j`. Therefore a bounded operator with
`ψ i ↦ f (E i) • ψ i` for all `i` also has the values `ψ' j ↦ f (E' j) • ψ' j`. The partition
functions agree, because `∑ i, g (E i) = ∑ i, ∑ j, g (E i) |⟨ψ' j, ψ i⟩|²` for `g ≥ 0`, and the
double sum is symmetric in the two bases.
-/

noncomputable section

namespace SharedBath

open scoped InnerProductSpace InnerProduct lp ENNReal

namespace FieldEigenbasis

open FieldChannel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {I I' : Type}

/-- The squares of the coefficients of a unit vector in an orthonormal basis have the sum one. -/
theorem tsum_sq (ψ : HilbertBasis I ℂ E) {v : E} (hv : ‖v‖ = 1) :
    ∑' i, ENNReal.ofReal (‖⟪ψ i, v⟫_ℂ‖ ^ 2) = 1 := by
  have h1 := ψ.hasSum_inner_mul_inner v v
  have h2 : (fun i => ⟪v, ψ i⟫_ℂ * ⟪ψ i, v⟫_ℂ) = fun i => ((‖⟪ψ i, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    funext i
    rw [← inner_conj_symm v (ψ i), Complex.conj_mul']
    push_cast
    rfl
  have h3 : ⟪v, v⟫_ℂ = ((1 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hv]
    simp
  rw [h2, h3] at h1
  have h4 : HasSum (fun i => ‖⟪ψ i, v⟫_ℂ‖ ^ 2) 1 := Complex.hasSum_ofReal.1 h1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) h4.summable, h4.tsum_eq,
    ENNReal.ofReal_one]

variable [CompleteSpace E] {T : E →ₗ.[ℂ] E}

/-- Eigenvectors with different eigenvalues are orthogonal. -/
theorem inner_eq_zero (hT : IsSelfAdjoint T) (e : Eigenbasis T I) (e' : Eigenbasis T I') {i : I}
    {j : I'} (h : e.energy i ≠ e'.energy j) : ⟪e.basis i, e'.basis j⟫_ℂ = 0 := by
  have h1 := LinearPMap.adjoint_isFormalAdjoint hT.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.1 hT] at h1
  have h2 := h1 ⟨e.basis i, e.mem_domain i⟩ ⟨e'.basis j, e'.mem_domain j⟩
  rw [e.eigen, e'.eigen, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h2
  have h3 : ((e.energy i : ℂ) - e'.energy j) * ⟪e.basis i, e'.basis j⟫_ℂ = 0 := by
    rw [sub_mul, sub_eq_zero]
    exact h2
  exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (by exact_mod_cast h))

/-- A bounded function of `T` that is defined by one eigenbasis has the same form in every other
one. -/
theorem apply_basis (hT : IsSelfAdjoint T) (e : Eigenbasis T I) (e' : Eigenbasis T I')
    {A : E →L[ℂ] E} (f : ℝ → ℂ) (hA : ∀ i, A (e.basis i) = f (e.energy i) • e.basis i) (j : I') :
    A (e'.basis j) = f (e'.energy j) • e'.basis j := by
  have h1 := e.basis.hasSum_repr (e'.basis j)
  have h2 := h1.mapL A
  have h3 : (fun i => A (e.basis.repr (e'.basis j) i • e.basis i)) =
      fun i => f (e'.energy j) • e.basis.repr (e'.basis j) i • e.basis i := by
    funext i
    rw [map_smul, hA, HilbertBasis.repr_apply_apply]
    by_cases h : e.energy i = e'.energy j
    · rw [h, smul_comm]
    · rw [inner_eq_zero hT e e' h, zero_smul, zero_smul, smul_zero]
  rw [h3] at h2
  exact h2.unique (h1.const_smul (f (e'.energy j)))

/-- The time evolution does not depend on the eigenbasis. -/
theorem evolution_eq (hT : IsSelfAdjoint T) (e : Eigenbasis T I) (e' : Eigenbasis T I') (t : ℝ) :
    e.evolution t = e'.evolution t :=
  ext_basis e'.basis fun j => by
    rw [apply_basis hT e e' (fun x => Complex.exp (-(Complex.I * t * x))) (evolution_basis e t) j,
      evolution_basis]

/-- Every eigenvalue in one eigenbasis is an eigenvalue in every other one. -/
theorem exists_energy_eq (hT : IsSelfAdjoint T) (e : Eigenbasis T I) (e' : Eigenbasis T I')
    (j : I') : ∃ i, e.energy i = e'.energy j := by
  by_contra h
  have h1 := e.basis.hasSum_repr (e'.basis j)
  have h2 : (fun i => e.basis.repr (e'.basis j) i • e.basis i) = fun _ => 0 := by
    funext i
    rw [HilbertBasis.repr_apply_apply, inner_eq_zero hT e e' fun hi => h ⟨i, hi⟩, zero_smul]
  rw [h2] at h1
  have h3 := e'.basis.orthonormal.1 j
  rw [h1.unique hasSum_zero, norm_zero] at h3
  exact zero_ne_one h3

theorem range_energy (hT : IsSelfAdjoint T) (e : Eigenbasis T I) (e' : Eigenbasis T I') :
    Set.range e.energy = Set.range e'.energy := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨i, rfl⟩
    exact exists_energy_eq hT e' e i
  · rintro _ ⟨j, rfl⟩
    exact exists_energy_eq hT e e' j

/-- Sums over the eigenvalues, counted with multiplicity, do not depend on the eigenbasis. -/
theorem tsum_energy (hT : IsSelfAdjoint T) (e : Eigenbasis T I) (e' : Eigenbasis T I') (g : ℝ → ℝ)
    (hg : ∀ x, 0 ≤ g x) : ∑' i, g (e.energy i) = ∑' j, g (e'.energy j) := by
  have key : ∑' i, ENNReal.ofReal (g (e.energy i)) = ∑' j, ENNReal.ofReal (g (e'.energy j)) := by
    calc ∑' i, ENNReal.ofReal (g (e.energy i))
        = ∑' i, ∑' j, ENNReal.ofReal (g (e.energy i)) *
            ENNReal.ofReal (‖⟪e'.basis j, e.basis i⟫_ℂ‖ ^ 2) := by
          refine tsum_congr fun i => ?_
          rw [ENNReal.tsum_mul_left, tsum_sq e'.basis (e.basis.orthonormal.1 i), mul_one]
      _ = ∑' j, ∑' i, ENNReal.ofReal (g (e.energy i)) *
            ENNReal.ofReal (‖⟪e'.basis j, e.basis i⟫_ℂ‖ ^ 2) := ENNReal.tsum_comm
      _ = ∑' j, ∑' i, ENNReal.ofReal (g (e'.energy j)) *
            ENNReal.ofReal (‖⟪e.basis i, e'.basis j⟫_ℂ‖ ^ 2) := by
          refine tsum_congr fun j => tsum_congr fun i => ?_
          rw [norm_inner_symm]
          by_cases h : e.energy i = e'.energy j
          · rw [h]
          · rw [inner_eq_zero hT e e' h]
            simp
      _ = _ := by
          refine tsum_congr fun j => ?_
          rw [ENNReal.tsum_mul_left, tsum_sq e.basis (e'.basis.orthonormal.1 j), mul_one]
  have h1 : ∀ {J : Type} (x : J → ℝ), (∀ j, 0 ≤ x j) →
      ∑' j, x j = (∑' j, ENNReal.ofReal (x j)).toReal := fun x hx => by
    rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
    exact tsum_congr fun j => (ENNReal.toReal_ofReal (hx j)).symm
  rw [h1 _ fun i => hg _, h1 _ fun j => hg _, key]

/-- The Gibbs state does not depend on the eigenbasis. -/
theorem gibbs_eq (hT : IsSelfAdjoint T) (e : Eigenbasis T I) (e' : Eigenbasis T I') (β : ℝ≥0∞) :
    e.gibbs β = e'.gibbs β := by
  classical
  have h0 : ⨅ j, e'.energy j = ⨅ i, e.energy i := congrArg sInf (range_energy hT e e').symm
  set g : ℝ → ℝ := fun x => if β = ∞ then if x = ⨅ i, e.energy i then 1 else 0
    else Real.exp (-(β.toReal * x)) with hg
  have h1 : ∀ i, e.gibbsWeight β i = g (e.energy i) := fun i => by
    simp only [Eigenbasis.gibbsWeight, hg]
  have h2 : ∀ j, e'.gibbsWeight β j = g (e'.energy j) := fun j => by
    simp only [Eigenbasis.gibbsWeight, hg, h0]
  have h3 : ∑' i, e.gibbsWeight β i = ∑' j, e'.gibbsWeight β j := by
    simp only [h1, h2]
    exact tsum_energy hT e e' g fun x => by
      simp only [hg]
      split_ifs <;> positivity
  refine ext_basis e'.basis fun j => ?_
  rw [apply_basis hT e e' (fun x => ((g x / ∑' i, e.gibbsWeight β i : ℝ) : ℂ))
    (fun i => by rw [gibbs_basis, h1]) j, gibbs_basis, h2, h3]

end FieldEigenbasis

/-- The storage channel of Theorem 3 is the same for all orthonormal bases of eigenvectors of the
Hamiltonian. -/
theorem fieldStorageChannel_independent {K : LocalCleaners} {k : ℕ} {G b ι κ r I I' : Type}
    [Fintype G] [DecidableEq G] [Fintype b] [DecidableEq b] [Fintype ι] [Fintype κ] [Fintype r]
    [DecidableEq r] {R d₀ : ℕ} (fac : LogicalFactorization K k G)
    {c : FieldCoupling k b ι κ r R d₀} (e : Eigenbasis c.hamiltonian I)
    (e' : Eigenbasis c.hamiltonian I') (β : ℝ≥0∞) (t : ℝ) :
    fieldStorageChannel fac e β t = fieldStorageChannel fac e' β t := by
  rw [fieldStorageChannel, fieldStorageChannel,
    FieldEigenbasis.evolution_eq c.isSelfAdjoint_hamiltonian e e',
    FieldEigenbasis.gibbs_eq c.isSelfAdjoint_hamiltonian e e']

end SharedBath
