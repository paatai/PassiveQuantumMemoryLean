import SharedBath.CutoffLimit
import SharedBath.FieldChannel
import SharedBath.FieldStorage

/-!
# Storage with a bath that contains harmonic modes

This file proves Theorem 3 of the note, `SharedBath.oscillator_storage`.

The bound is proved first for the Hamiltonians with a cutoff on the occupation numbers, uniformly in
the cutoff (`exists_cutoffChannel_bound`). For `β < ∞` the channels with a cutoff converge to the
storage channel (`cutoffChannel_tendsto`), and the case `β = ∞` is the limit of the channels at
finite temperature (`fieldStorageChannel_tendsto_top`).
-/

noncomputable section

namespace SharedBath

open scoped ENNReal Topology Matrix.Norms.L2Operator
open Filter

/-- Linear maps on `2 × 2` matrices converge, entry by entry, if they converge at the matrix
units. -/
theorem tendsto_of_single {α : Type} {l : Filter α}
    {Φ : α → Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    {Ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ m m' a a', Tendsto (fun x => Φ x (Matrix.single m m' 1) a a') l
      (𝓝 (Ψ (Matrix.single m m' 1) a a')))
    (τ : Matrix (Fin 2) (Fin 2) ℂ) (a a' : Fin 2) :
    Tendsto (fun x => Φ x τ a a') l (𝓝 (Ψ τ a a')) := by
  simp only [FieldChannel.apply_eq_sum_single _ τ]
  exact tendsto_finsetSum _ fun m _ => tendsto_finsetSum _ fun m' _ => (h m m' a a').const_mul _

/-- Theorem 3 of the note for a decoder with arbitrary valid local cleaners `K`. The theorem
`oscillator_storage` is the case in which `K` is the rule of Hayden's paper. -/
theorem oscillator_storage_of_cleaners (K : LocalCleaners) (R d₀ : ℕ) :
    ∃ Jstar : ℝ, 0 < Jstar ∧ ∃ k₀ : ℕ, ∀ M₀ : ℝ, ∃ C : ℝ, ∀ k : ℕ, k₀ ≤ k →
      ∀ (G : Type) [Fintype G] [DecidableEq G] (fac : LogicalFactorization K k G)
        (b : Type) [Fintype b] [DecidableEq b] [Nonempty b]
        (ι κ r : Type) [Fintype ι] [Fintype κ] [Fintype r] [DecidableEq r]
        (c : FieldCoupling k b ι κ r R d₀),
        (∀ i, ‖c.V i‖ ≤ Jstar) → (∀ i, ∑ j, ∑ s, |c.u i s * c.u j s| / c.ω s ≤ Jstar) →
        (∀ i, ∑ s, c.u i s ^ 2 ≤ M₀) →
      ∀ (I : Type) (e : Eigenbasis c.hamiltonian I) (β : ℝ≥0∞), 750 ≤ β → ∀ t : ℝ,
        diamondNorm (fieldStorageChannel fac e β t - LinearMap.id) ≤
          min 2 (C * siteCount k * |t| * Real.exp (-10 * w k)) := by
  obtain ⟨J, hJ, k₀, h⟩ := exists_cutoffChannel_bound K R d₀
  refine ⟨J, hJ, k₀, fun M₀ => ?_⟩
  obtain ⟨C, hC⟩ := h M₀
  refine ⟨C, ?_⟩
  intro k hk G _ _ fac b _ _ _ ι κ r _ _ _ _ c hV hu hM I e β hβ t
  have hfin : ∀ β : ℝ, 750 ≤ β →
      diamondNorm (fieldStorageChannel fac e (ENNReal.ofReal β) t - LinearMap.id) ≤
        min 2 (C * siteCount k * |t| * Real.exp (-10 * w k)) := by
    intro β hβ
    have hβ0 : 0 < β := by linarith
    refine diamondNorm_le_of_tendsto (l := atTop)
      (Φ := fun d : ℕ => cutoffChannel fac c d (ENNReal.ofReal β) t - LinearMap.id) ?_
      (Eventually.of_forall fun d => hC k hk G fac b ι κ r c hV hu hM d β hβ t)
    intro τ i j
    refine Tendsto.sub_const (f := fun d : ℕ => cutoffChannel fac c d (ENNReal.ofReal β) t τ i j)
      (tendsto_of_single (fun m m' a a' => ?_) τ i j) _
    rw [fieldStorageChannel_single fac e (e.summable_gibbsWeight (ENNReal.ofReal_pos.2 hβ0)) t m m'
      a a']
    exact cutoffChannel_tendsto fac c e hβ0 t m m' a a'
  by_cases hβtop : β = ∞
  · subst hβtop
    refine diamondNorm_le_of_tendsto (l := atTop)
      (Φ := fun β : ℝ => fieldStorageChannel fac e (ENNReal.ofReal β) t - LinearMap.id) ?_
      (eventually_ge_atTop 750 |>.mono hfin)
    intro τ i j
    exact (fieldStorageChannel_tendsto_top fac e (fun β hβ => e.summable_exp hβ) t τ i j).sub_const
      _
  · have h2 : (750 : ℝ) ≤ β.toReal := by
      have h3 := ENNReal.toReal_mono hβtop hβ
      simpa using h3
    have h1 := hfin β.toReal h2
    rwa [ENNReal.ofReal_toReal hβtop] at h1

/-- **Oscillator fields** (Theorem 3 of the note).

Fix `R` and `d₀`. There are constants `Jstar > 0` and `k₀`, and for every `M₀` a constant `C < ∞`,
such that the following holds for `k ≥ k₀` and every factorization `H_spin = A ⊗ G` in which the
decoded observables are the Pauli matrices of `A`. Let the bath consist of a finite-dimensional
space `B` and finitely many harmonic modes, and let
`H = H₀ + H_B + ∑ i, V i + H_f + ∑ i, P i ⊗ D i ⊗ X i`, where all contacts together have the range
`R` and the multiplicity `d₀`. Assume `‖V i‖ ≤ Jstar`, `∑ j, ∑ s, |u i s * u j s| / ω s ≤ Jstar` and
`∑ s, u i s ^ 2 ≤ M₀` for all `i`. Then, for `750 ≤ β ≤ ∞` and every time `t`,
`‖N_t - id‖_⋄ ≤ min {2, C N |t| e^{-10 w}}`.

The state and the time evolution are defined by an orthonormal basis `e` of eigenvectors of the
closure of `H`. There is one by `FieldCoupling.exists_eigenbasis`, and all of them give the same
channel by `fieldStorageChannel_independent`. -/
theorem oscillator_storage (R d₀ : ℕ) :
    ∃ Jstar : ℝ, 0 < Jstar ∧ ∃ k₀ : ℕ, ∀ M₀ : ℝ, ∃ C : ℝ, ∀ k : ℕ, k₀ ≤ k →
      ∀ (G : Type) [Fintype G] [DecidableEq G] (fac : LogicalFactorization haydenCleaners k G)
        (b : Type) [Fintype b] [DecidableEq b] [Nonempty b]
        (ι κ r : Type) [Fintype ι] [Fintype κ] [Fintype r] [DecidableEq r]
        (c : FieldCoupling k b ι κ r R d₀),
        (∀ i, ‖c.V i‖ ≤ Jstar) → (∀ i, ∑ j, ∑ s, |c.u i s * c.u j s| / c.ω s ≤ Jstar) →
        (∀ i, ∑ s, c.u i s ^ 2 ≤ M₀) →
      ∀ (I : Type) (e : Eigenbasis c.hamiltonian I) (β : ℝ≥0∞), 750 ≤ β → ∀ t : ℝ,
        diamondNorm (fieldStorageChannel fac e β t - LinearMap.id) ≤
          min 2 (C * siteCount k * |t| * Real.exp (-10 * w k)) :=
  oscillator_storage_of_cleaners haydenCleaners R d₀

end SharedBath
