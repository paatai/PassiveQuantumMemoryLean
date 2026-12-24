import SharedBath.Gibbs
import SharedBath.Syndrome

/-!
# Syndrome weights of the joint Gibbs state and the commutator bound

For a coupling with small local terms, the syndrome distribution of the joint Gibbs state satisfies
the window bound (`admissible_gibbs`). Together with the rare event of `RareEvent.lean` this bounds
the second moment of the commutator of the Hamiltonian with a decoded observable
(`second_moment_commutator_le`).
-/

noncomputable section

namespace SharedBath

open scoped Kronecker Matrix symmDiff ENNReal ComplexOrder Matrix.Norms.L2Operator
open WeldedHierarchy WeldedHierarchy.BDLDecoder

namespace SyndromeModel

variable {n I Λ Γ : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]

/-! ## Sums of syndrome projections -/

/-- The projection onto the span of the sectors in a finite set of syndromes. -/
def sector (M : SyndromeModel n I Λ Γ) (A : Finset (Finset I)) : Matrix n n ℂ := ∑ s ∈ A, M.P s

theorem sector_isHermitian (M : SyndromeModel n I Λ Γ) (A : Finset (Finset I)) :
    (M.sector A).IsHermitian := by
  rw [Matrix.IsHermitian, sector, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun s _ => M.P_hermitian s

theorem sector_mul_P (M : SyndromeModel n I Λ Γ) (A : Finset (Finset I)) (t : Finset I) :
    M.sector A * M.P t = if t ∈ A then M.P t else 0 := by
  rw [sector, Finset.sum_mul]
  simp_rw [M.P_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem t h (fun s _ hs => ite_eq_right hs), ite_eq_left rfl]
  · refine Finset.sum_eq_zero fun s hs => ite_eq_right ?_
    rintro rfl
    exact h hs

theorem sector_mul_self (M : SyndromeModel n I Λ Γ) (A : Finset (Finset I)) :
    M.sector A * M.sector A = M.sector A := by
  conv_lhs => rw [← mul_one (M.sector A * M.sector A)]
  rw [mul_assoc, mul_one]
  nth_rw 2 [sector]
  rw [Finset.mul_sum, sector]
  refine Finset.sum_congr rfl fun s hs => ?_
  have := M.sector_mul_P A s
  rw [ite_eq_left hs] at this
  simpa [sector] using this

/-- An operator that vanishes on all sectors outside `A` is unchanged by the projection onto `A`. -/
theorem mul_sector_of_vanish (M : SyndromeModel n I Λ Γ) {A : Finset (Finset I)}
    {C : Matrix n n ℂ} (h : ∀ s, s ∉ A → C * M.P s = 0) : C * M.sector A = C := by
  have h1 : C = ∑ s, C * M.P s := by rw [← Finset.mul_sum, M.P_sum, mul_one]
  conv_rhs => rw [h1]
  rw [sector, Finset.mul_sum]
  exact Finset.sum_subset (Finset.subset_univ A) fun s _ hs => h s hs

/-! ## The syndrome weight of a state -/

/-- The syndrome distribution of a state. -/
def weight (M : SyndromeModel n I Λ Γ) (ρ : Matrix n n ℂ) (s : Finset I) : ℝ :=
  (Matrix.trace (ρ * M.P s)).re

theorem weight_nonneg (M : SyndromeModel n I Λ Γ) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (s : Finset I) : 0 ≤ M.weight ρ s := by
  have h1 : ρ * M.P s = ρ * (M.P s * M.P s) := by rw [M.P_mul, ite_eq_left rfl]
  have h2 : Matrix.trace (ρ * M.P s) = Matrix.trace ((M.P s)ᴴ * ρ * M.P s) := by
    rw [h1, ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, (M.P_hermitian s).eq]
  rw [weight, h2]
  exact (Complex.le_def.mp (hρ.conjTranspose_mul_mul_same (M.P s)).trace_nonneg).1

theorem weight_sector (M : SyndromeModel n I Λ Γ) (ρ : Matrix n n ℂ) (A : Finset (Finset I)) :
    (Matrix.trace (ρ * M.sector A)).re = ∑ s ∈ A, M.weight ρ s := by
  rw [sector, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  rfl

theorem sum_weight (M : SyndromeModel n I Λ Γ) {ρ : Matrix n n ℂ} (hρ : ρ.trace = 1) :
    ∑ s, M.weight ρ s = 1 := by
  have h : M.sector Finset.univ = 1 := M.P_sum
  rw [← M.weight_sector ρ Finset.univ, h, mul_one, hρ, Complex.one_re]

/-! ## Operators that commute with the checks -/

/-- The product of a Pauli operator and a sign function of the syndrome. -/
def decoded (M : SyndromeModel n I Λ Γ) (g : Γ) (τ : Finset I → ℝ) : Matrix n n ℂ :=
  M.U g * ∑ s, (τ s : ℂ) • M.P s

theorem decoded_mul_P (M : SyndromeModel n I Λ Γ) (g : Γ) (τ : Finset I → ℝ) (t : Finset I) :
    M.decoded g τ * M.P t = (τ t : ℂ) • (M.U g * M.P t) := by
  rw [decoded, mul_assoc, Finset.sum_mul, ← Matrix.mul_smul]
  congr 1
  rw [Finset.sum_eq_single t]
  · rw [Matrix.smul_mul, M.P_mul, ite_eq_left rfl]
  · intro s _ hs
    rw [Matrix.smul_mul, M.P_mul, ite_eq_right hs, smul_zero]
  · exact fun h => absurd (Finset.mem_univ t) h

theorem P_mul_decoded (M : SyndromeModel n I Λ Γ) {g : Γ} (hg : M.syn g = ∅) (τ : Finset I → ℝ)
    (t : Finset I) : M.P t * M.decoded g τ = (τ t : ℂ) • (M.U g * M.P t) := by
  rw [decoded, ← mul_assoc, M.P_mul_U, hg, ← Finset.bot_eq_empty, symmDiff_bot, mul_assoc,
    Finset.mul_sum, ← Matrix.mul_smul]
  congr 1
  rw [Finset.sum_eq_single t]
  · rw [Matrix.mul_smul, M.P_mul, ite_eq_left rfl]
  · intro s _ hs
    rw [Matrix.mul_smul, M.P_mul, ite_eq_right (Ne.symm hs), smul_zero]
  · exact fun h => absurd (Finset.mem_univ t) h

/-- A decoded observable commutes with the unperturbed Hamiltonian. -/
theorem decoded_comm_H0_add_K (M : SyndromeModel n I Λ Γ) {g : Γ} (hg : M.syn g = ∅)
    (τ : Finset I → ℝ) :
    (M.H0 + M.K) * M.decoded g τ = M.decoded g τ * (M.H0 + M.K) := by
  rw [add_mul, mul_add]
  congr 1
  · rw [H0, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, M.P_mul_decoded hg, M.decoded_mul_P]
  · have h : M.K * ∑ s, (τ s : ℂ) • M.P s = (∑ s, (τ s : ℂ) • M.P s) * M.K := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, M.K_mul_P]
    rw [decoded, ← mul_assoc, M.K_mul_U, mul_assoc, h, mul_assoc]

/-- If the sign function reproduces the commutation sign at `s`, then the local term commutes with
the decoded observable on the sector `s`. -/
theorem comm_decoded_mul_P (M : SyndromeModel n I Λ Γ) {g : Γ} {τ : Finset I → ℝ} {ℓ : Λ}
    {s : Finset I} (hτ : ∀ t, τ t = 1 ∨ τ t = -1)
    (h : M.P s ≠ 0 → τ (s ∆ M.mask ℓ) * τ s = M.sgn g ℓ) :
    (M.V ℓ * M.decoded g τ - M.decoded g τ * M.V ℓ) * M.P s = 0 := by
  by_cases hs : M.P s = 0
  · rw [hs, mul_zero]
  have hsgn := h hs
  have h1 : M.V ℓ * M.decoded g τ * M.P s =
      ((τ s * M.sgn g ℓ : ℝ) : ℂ) • (M.U g * M.V ℓ * M.P s) := by
    rw [mul_assoc, M.decoded_mul_P, Matrix.mul_smul, ← mul_assoc, M.V_mul_U, Matrix.smul_mul,
      smul_smul, Complex.ofReal_mul]
  have h2 : M.decoded g τ * M.V ℓ * M.P s =
      ((τ (s ∆ M.mask ℓ) : ℝ) : ℂ) • (M.U g * M.V ℓ * M.P s) := by
    rw [mul_assoc, M.V_mul_P, ← mul_assoc, M.decoded_mul_P, Matrix.smul_mul, mul_assoc,
      ← M.V_mul_P, mul_assoc]
  rw [sub_mul, h1, h2, ← sub_smul, ← Complex.ofReal_sub]
  have h3 : τ s * M.sgn g ℓ - τ (s ∆ M.mask ℓ) = 0 := by
    rw [← hsgn]
    rcases hτ s with h | h <;> rw [h] <;> ring
  rw [h3, Complex.ofReal_zero, zero_smul]

theorem commute_decoded_P (M : SyndromeModel n I Λ Γ) {g : Γ} (hg : M.syn g = ∅)
    (τ : Finset I → ℝ) (s : Finset I) : M.decoded g τ * M.P s = M.P s * M.decoded g τ := by
  rw [M.decoded_mul_P, M.P_mul_decoded hg]

theorem total_isHermitian [Fintype Λ] (M : SyndromeModel n I Λ Γ) : M.H.IsHermitian := by
  have h0 : M.H0.IsHermitian := by
    rw [Matrix.IsHermitian, H0, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.conjTranspose_smul, (M.P_hermitian s).eq, Complex.star_def, Complex.conj_natCast]
  have hV : (∑ ℓ, M.V ℓ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun ℓ _ => M.V_hermitian ℓ
  exact (h0.add M.K_hermitian).add hV

/-! ## The second moment of a commutator -/

/-- Let `A` be a contraction that commutes with `H₀ + K`, and suppose that the commutator of `A`
with the term `ℓ` vanishes on all sectors outside `S ℓ`. If each `S ℓ` has weight at most `p`, then
the second moment of the commutator of `A` with the Hamiltonian is at most
`(|Λ| · 2 J √p) ^ 2`. -/
theorem second_moment_le [Fintype Λ] (M : SyndromeModel n I Λ Γ) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) {A : Matrix n n ℂ} (hA : (M.H0 + M.K) * A = A * (M.H0 + M.K))
    (hA1 : ‖A‖ ≤ 1) {S : Λ → Finset (Finset I)}
    (hS : ∀ ℓ, ∀ s, s ∉ S ℓ → (M.V ℓ * A - A * M.V ℓ) * M.P s = 0) {J p : ℝ}
    (hJ : ∀ ℓ, ‖M.V ℓ‖ ≤ J) (hp : ∀ ℓ, ∑ s ∈ S ℓ, M.weight ρ s ≤ p) :
    (Matrix.trace (ρ * ((M.H * A - A * M.H)ᴴ * (M.H * A - A * M.H)))).re ≤
      (Fintype.card Λ * (2 * J * Real.sqrt p)) ^ 2 := by
  have h1 : M.H * A - A * M.H = ∑ ℓ, (M.V ℓ * A - A * M.V ℓ) := by
    rw [H, add_mul, mul_add, hA, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    abel
  rw [h1]
  refine trace_sum_sq_le hρ (E := fun ℓ => M.sector (S ℓ)) (fun ℓ => M.sector_isHermitian _)
    (fun ℓ => M.sector_mul_self _) (fun ℓ => M.mul_sector_of_vanish (hS ℓ)) (fun ℓ => ?_)
    (fun ℓ => ?_)
  · calc ‖M.V ℓ * A - A * M.V ℓ‖ ≤ ‖M.V ℓ * A‖ + ‖A * M.V ℓ‖ := norm_sub_le _ _
      _ ≤ ‖M.V ℓ‖ * ‖A‖ + ‖A‖ * ‖M.V ℓ‖ :=
        add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ ≤ J * 1 + 1 * J := by
        have h0 := norm_nonneg (M.V ℓ)
        have h0' := norm_nonneg A
        have h2 := hJ ℓ
        gcongr
        exact h0.trans h2
      _ = 2 * J := by ring
  · rw [M.weight_sector]
    exact hp ℓ

end SyndromeModel

end SharedBath
