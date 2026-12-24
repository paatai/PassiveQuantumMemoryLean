import SharedBath.Bath
import SharedBath.HilbertSchmidt
import SharedBath.Diagonalization

/-!
# Gibbs states at finite and infinite inverse temperature

For a Hermitian matrix `H` with eigenvector unitary `U` and eigenvalues `E i`, the Gibbs weight at
inverse temperature `β ≤ ∞` is `U diag(g i) Uᴴ`, where `g i = e^{-β E i}` for `β < ∞`, and `g i` is
the indicator function of the lowest eigenvalue for `β = ∞` (`gibbsWeight_eq`). This gives

* `gibbs_posSemidef`, `trace_gibbs`, `gibbs_mul_comm`: the Gibbs state is a positive semidefinite
  matrix of trace one that commutes with `H`, for every `β ≤ ∞`;
* `tendsto_gibbs_top`: the Gibbs state at `β = ∞` is the limit of the Gibbs states as `β → ∞`.

The last section contains `trace_sum_sq_le`, a bound on `Tr ρ (∑ C ℓ)ᴴ (∑ C ℓ)` for operators
`C ℓ = C ℓ * E ℓ`, where the projections `E ℓ` have small expectation in the state `ρ`.
-/

noncomputable section

namespace SharedBath

open scoped Kronecker Matrix ENNReal ComplexOrder Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n]

namespace Gibbs

open Diagonalization

variable {H : Matrix n n ℂ}

/-- The lowest eigenvalue is attained. -/
lemma exists_eigenvalue_eq_groundEnergy [Nonempty n] (hH : H.IsHermitian) :
    ∃ i, hH.eigenvalues i = groundEnergy H := by
  have h : groundEnergy H ∈ spectrum ℝ H := by
    refine Set.Nonempty.csInf_mem ?_ Matrix.finite_real_spectrum
    rw [hH.spectrum_real_eq_range_eigenvalues]
    exact Set.range_nonempty _
  rwa [hH.spectrum_real_eq_range_eigenvalues] at h

/-- Every eigenvalue is at least `groundEnergy H`. -/
lemma groundEnergy_le (hH : H.IsHermitian) (i : n) : groundEnergy H ≤ hH.eigenvalues i :=
  csInf_le Matrix.finite_real_spectrum.bddBelow (hH.eigenvalues_mem_spectrum_real i)

/-- The eigenvalues of the Gibbs weight: `e^{-β E i}` for `β < ∞`, and the indicator function of the
lowest eigenvalue for `β = ∞`. -/
def weight (hH : H.IsHermitian) (β : ℝ≥0∞) (i : n) : ℝ :=
  if β = ∞ then (if hH.eigenvalues i = groundEnergy H then 1 else 0)
  else Real.exp (-β.toReal * hH.eigenvalues i)

lemma toEuclideanLin_eigenvectorBasis (hH : H.IsHermitian) (i : n) :
    Matrix.toEuclideanLin H (hH.eigenvectorBasis i) =
      (hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i := by
  have h := hH.mulVec_eigenvectorBasis i
  apply (WithLp.ofLp_injective 2)
  simpa [Matrix.toLpLin_apply] using h

/-- A matrix `U diag(d i) Uᴴ` multiplies the eigenvector number `i` by `d i`. -/
lemma conj_diagonal_mulVec_eigenvectorBasis (hH : H.IsHermitian) (d : n → ℂ) (i : n) :
    (eigU hH * Matrix.diagonal d * (eigU hH)ᴴ) *ᵥ (hH.eigenvectorBasis i).ofLp =
      d i • (hH.eigenvectorBasis i).ofLp := by
  have h : (eigU hH)ᴴ *ᵥ (hH.eigenvectorBasis i).ofLp = Pi.single i 1 :=
    hH.star_eigenvectorUnitary_mulVec i
  rw [← Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single,
    ← hH.eigenvectorUnitary_mulVec i, ← Matrix.mulVec_smul]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- The projection onto the lowest eigenspace in the eigenbasis of `H`. -/
lemma groundProjection_eq (hH : H.IsHermitian) :
    groundProjection H = eigU hH *
      Matrix.diagonal (fun i => ((weight hH ∞ i : ℝ) : ℂ)) * (eigU hH)ᴴ := by
  rw [groundProjection]
  refine (StarAlgEquiv.symm_apply_eq _).2 ?_
  refine ContinuousLinearMap.coe_injective (hH.eigenvectorBasis.toBasis.ext fun i => ?_)
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.2 hH
  have hr : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (eigU hH *
      Matrix.diagonal (fun i => ((weight hH ∞ i : ℝ) : ℂ)) * (eigU hH)ᴴ)
        (hH.eigenvectorBasis i) = ((weight hH ∞ i : ℝ) : ℂ) • hH.eigenvectorBasis i := by
    apply WithLp.ofLp_injective 2
    rw [Matrix.ofLp_toEuclideanCLM, conj_diagonal_mulVec_eigenvectorBasis]
    rfl
  simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]
  rw [hr]
  by_cases hi : hH.eigenvalues i = groundEnergy H
  · have hw : weight hH ∞ i = 1 := by simp [weight, hi]
    rw [hw, Complex.ofReal_one, one_smul, Submodule.starProjection_eq_self_iff,
      Module.End.mem_eigenspace_iff, toEuclideanLin_eigenvectorBasis, hi]
  · have hw : weight hH ∞ i = 0 := by simp [weight, hi]
    rw [hw, Complex.ofReal_zero, zero_smul]
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _) ?_
    intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    have h1 := hsymm (hH.eigenvectorBasis i) v
    rw [hv, toEuclideanLin_eigenvectorBasis, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal] at h1
    rw [sub_zero]
    have h2 : ((hH.eigenvalues i : ℂ) - (groundEnergy H : ℂ)) *
        inner ℂ (hH.eigenvectorBasis i) v = 0 := by
      rw [sub_mul, h1, sub_self]
    refine (mul_eq_zero.1 h2).resolve_left fun h3 => hi ?_
    exact_mod_cast sub_eq_zero.1 h3

/-- The Gibbs weight in the eigenbasis of `H`, for every inverse temperature `β ≤ ∞`. -/
lemma gibbsWeight_eq (hH : H.IsHermitian) (β : ℝ≥0∞) :
    gibbsWeight H β = eigU hH *
      Matrix.diagonal (fun i => ((weight hH β i : ℝ) : ℂ)) * (eigU hH)ᴴ := by
  by_cases hβ : β = ∞
  · subst hβ
    rw [gibbsWeight, ite_eq_left rfl, groundProjection_eq hH]
  · rw [gibbsWeight, ite_eq_right hβ, exp_smul_eq hH]
    congr 3
    ext i
    simp [weight, hβ]

lemma weight_nonneg (hH : H.IsHermitian) (β : ℝ≥0∞) (i : n) : 0 ≤ weight hH β i := by
  unfold weight
  split_ifs <;> positivity

lemma sum_weight_pos [Nonempty n] (hH : H.IsHermitian) (β : ℝ≥0∞) : 0 < ∑ i, weight hH β i := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_eq_groundEnergy hH
  refine Finset.sum_pos' (fun j _ => weight_nonneg hH β j) ⟨i, Finset.mem_univ i, ?_⟩
  unfold weight
  split_ifs <;> positivity

lemma trace_gibbsWeight (hH : H.IsHermitian) (β : ℝ≥0∞) :
    (gibbsWeight H β).trace = ((∑ i, weight hH β i : ℝ) : ℂ) := by
  rw [gibbsWeight_eq hH, trace_conj_diagonal, Complex.ofReal_sum]

/-- The Gibbs state in the eigenbasis of `H`, for every inverse temperature `β ≤ ∞`. -/
lemma gibbs_eq (hH : H.IsHermitian) (β : ℝ≥0∞) :
    gibbs H β = eigU hH *
      Matrix.diagonal (fun i => ((weight hH β i / ∑ j, weight hH β j : ℝ) : ℂ)) *
        (eigU hH)ᴴ := by
  rw [gibbs, trace_gibbsWeight hH, gibbsWeight_eq hH, ← Matrix.smul_mul, ← Matrix.mul_smul,
    ← Matrix.diagonal_smul]
  congr 3
  ext i
  simp [div_eq_inv_mul]

/-- At a finite inverse temperature `b ≥ 0`, energies can be measured from the lowest one. -/
lemma weight_div_eq (hH : H.IsHermitian) {b : ℝ} (hb : 0 ≤ b) (i : n) :
    weight hH (ENNReal.ofReal b) i / ∑ j, weight hH (ENNReal.ofReal b) j =
      Real.exp (-(b * (hH.eigenvalues i - groundEnergy H))) /
        ∑ j, Real.exp (-(b * (hH.eigenvalues j - groundEnergy H))) := by
  have h : ∀ j, weight hH (ENNReal.ofReal b) j =
      Real.exp (-(b * groundEnergy H)) *
        Real.exp (-(b * (hH.eigenvalues j - groundEnergy H))) := by
    intro j
    rw [weight, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hb, ← Real.exp_add]
    congr 1
    ring
  simp only [h]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- As `b → ∞`, the factor `e^{-b (E i - E₀)}` tends to the indicator function of `E i = E₀`. -/
lemma tendsto_exp_weight (hH : H.IsHermitian) (i : n) :
    Filter.Tendsto (fun b : ℝ => Real.exp (-(b * (hH.eigenvalues i - groundEnergy H))))
      Filter.atTop (nhds (weight hH ∞ i)) := by
  by_cases hi : hH.eigenvalues i = groundEnergy H
  · simp [weight, hi]
  · have hpos : 0 < hH.eigenvalues i - groundEnergy H :=
      sub_pos.2 (lt_of_le_of_ne (groundEnergy_le hH i) (Ne.symm hi))
    have hw : weight hH ∞ i = 0 := by simp [weight, hi]
    rw [hw]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.tendsto_id.atTop_mul_const hpos)

end Gibbs

open Diagonalization Gibbs

/-- The Gibbs state is positive semidefinite, for every inverse temperature `β ≤ ∞`. -/
theorem gibbs_posSemidef {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ≥0∞) :
    (gibbs H β).PosSemidef := by
  rw [gibbs_eq hH]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same (Matrix.PosSemidef.diagonal fun i => ?_) _
  exact Complex.zero_le_real.2
    (div_nonneg (weight_nonneg hH β i) (Finset.sum_nonneg fun j _ => weight_nonneg hH β j))

/-- The Gibbs state has trace one, for every inverse temperature `β ≤ ∞`. -/
theorem trace_gibbs [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ≥0∞) :
    (gibbs H β).trace = 1 := by
  rw [gibbs, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀]
  rw [trace_gibbsWeight hH]
  exact_mod_cast (sum_weight_pos hH β).ne'

/-- The Gibbs state commutes with the Hamiltonian, for every inverse temperature `β ≤ ∞`. -/
theorem gibbs_mul_comm {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ≥0∞) :
    gibbs H β * H = H * gibbs H β := by
  rw [gibbs_eq hH]
  conv_lhs => arg 2; rw [eq_conj_diagonal hH]
  conv_rhs => arg 1; rw [eq_conj_diagonal hH]
  rw [conj_diagonal_mul hH, conj_diagonal_mul hH]
  simp only [mul_comm]

/-- As `β → ∞`, the Gibbs states at inverse temperature `β` converge to the normalized projection
onto the lowest eigenspace. -/
theorem tendsto_gibbs_top [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    Filter.Tendsto (fun β : ℝ => gibbs H (ENNReal.ofReal β)) Filter.atTop
      (nhds (gibbs H ∞)) := by
  simp only [gibbs_eq hH]
  have hcont : Continuous fun d : n → ℝ =>
      eigU hH * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * (eigU hH)ᴴ := by
    fun_prop
  refine (hcont.tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
  refine Filter.Tendsto.congr' ?_ ((tendsto_exp_weight hH i).div
    (tendsto_finsetSum Finset.univ fun j _ => tendsto_exp_weight hH j) (sum_weight_pos hH ∞).ne')
  filter_upwards [Filter.eventually_ge_atTop 0] with b hb
  exact (weight_div_eq hH hb i).symm

/-! ## Operators that are small on the state -/

open HilbertSchmidt

/-- If each `C ℓ` has norm at most `J` and is supported on a projection `E ℓ` of probability at most
`p` in the state `ρ`, then `(Tr ρ (∑ C ℓ)ᴴ (∑ C ℓ))^{1/2}` is at most `|Λ| J √p`. -/
theorem trace_sum_sq_le {Λ : Type} [Fintype Λ] {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    {C E : Λ → Matrix n n ℂ} (hE : ∀ ℓ, (E ℓ).IsHermitian) (hE2 : ∀ ℓ, E ℓ * E ℓ = E ℓ)
    (hCE : ∀ ℓ, C ℓ * E ℓ = C ℓ) {J p : ℝ} (hC : ∀ ℓ, ‖C ℓ‖ ≤ J)
    (hp : ∀ ℓ, (Matrix.trace (ρ * E ℓ)).re ≤ p) :
    (Matrix.trace (ρ * ((∑ ℓ, C ℓ)ᴴ * (∑ ℓ, C ℓ)))).re ≤
      (Fintype.card Λ * (J * Real.sqrt p)) ^ 2 := by
  obtain ⟨B, hB, hBB, -⟩ := exists_sqrt hρ
  rw [trace_mul_conjTranspose_mul_self hB hBB]
  refine pow_le_pow_left₀ (hs_nonneg _) ?_ 2
  rw [Matrix.sum_mul]
  refine (hs_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (J * Real.sqrt p) fun ℓ _ => ?_).trans (by simp)
  have h1 : hs (E ℓ * B) ≤ Real.sqrt p := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← trace_mul_conjTranspose_mul_self hB hBB, (hE ℓ).eq, hE2]
    exact hp ℓ
  calc hs (C ℓ * B) = hs (C ℓ * (E ℓ * B)) := by rw [← Matrix.mul_assoc, hCE]
    _ ≤ ‖C ℓ‖ * hs (E ℓ * B) := hs_mul_le _ _
    _ ≤ J * Real.sqrt p := mul_le_mul (hC ℓ) h1 (hs_nonneg _) ((norm_nonneg _).trans (hC ℓ))

end SharedBath
