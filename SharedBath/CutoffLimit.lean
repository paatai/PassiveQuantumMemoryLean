import SharedBath.CutoffBounds
import SharedBath.CutoffRead

/-!
# Removal of the cutoff

For a bath with harmonic modes, the storage channel of the model with the cutoff `d` converges to
the storage channel of the model without a cutoff as `d → ∞`.

* `CutoffLimit.approximates`: the Hamiltonians with a cutoff approximate the operator on the
  finite-particle vectors in the sense of `CutoffStrong.Approximates`.
* `Eigenbasis.summable_exp`, `Eigenbasis.summable_gibbsWeight`: the partition function
  `∑ i, e^{-β E i}` is finite.
* `cutoffChannel_tendsto`: the matrix elements of the channels converge.
-/

noncomputable section

namespace SharedBath

open scoped Kronecker Matrix symmDiff ENNReal ComplexOrder Matrix.Norms.L2Operator Topology
  InnerProductSpace InnerProduct lp
open WeldedHierarchy WeldedHierarchy.BDLDecoder Filter

variable {k : ℕ} {b ι κ r : Type} [Fintype b] [DecidableEq b] [Fintype ι] [Fintype κ] [Fintype r]
  [DecidableEq r] {R d₀ : ℕ}

/-- The Hamiltonians with a cutoff approximate the operator on the finite-particle vectors. -/
theorem CutoffLimit.approximates (c : FieldCoupling k b ι κ r R d₀) :
    CutoffStrong.Approximates (CutoffRead.emb (Spins k × b) r) c.cutoffHamiltonian
      c.finiteHamiltonian where
  hermitian := c.cutoffHamiltonian_isHermitian
  lower := by
    obtain ⟨C, hC⟩ := c.exists_cutoff_form_bound
    refine ⟨C, fun d v => le_trans ?_ (hC d v)⟩
    have h : 0 ≤ ∑ x, (∑ s, c.ω s * (x.2 s : ℕ)) * ‖v x‖ ^ 2 := Finset.sum_nonneg fun x _ =>
      mul_nonneg (Finset.sum_nonneg fun s _ => mul_nonneg (c.ω_pos s).le (Nat.cast_nonneg _))
        (sq_nonneg _)
    linarith
  eventually_eq := c.eventually_cutoff_mulVec
  tail_le β hβ ε hε := by
    obtain ⟨S, hS⟩ := c.exists_cutoff_tail_le hβ hε
    refine ⟨S, fun d => ?_⟩
    convert hS d
    rfl

/-- The partition function at a finite temperature is finite. -/
theorem Eigenbasis.summable_exp {I : Type} {c : FieldCoupling k b ι κ r R d₀}
    (e : Eigenbasis c.hamiltonian I) {β : ℝ} (hβ : 0 < β) :
    Summable fun i => Real.exp (-(β * e.energy i)) :=
  CutoffTrace.summable_exp (CutoffLimit.approximates c) e hβ

/-- The Gibbs weights are summable for every `0 < β ≤ ∞`. -/
theorem Eigenbasis.summable_gibbsWeight {I : Type} {c : FieldCoupling k b ι κ r R d₀}
    (e : Eigenbasis c.hamiltonian I) {β : ℝ≥0∞} (hβ : 0 < β) : Summable (e.gibbsWeight β) := by
  by_cases h : β = ∞
  · subst h
    exact FieldChannel.summable_gibbsWeight_top e (by simpa using e.summable_exp one_pos)
  · refine (e.summable_exp (ENNReal.toReal_pos hβ.ne' h)).congr fun i => ?_
    rw [Eigenbasis.gibbsWeight, ite_eq_right h]

/-- The channels with a cutoff converge to the storage channel. -/
theorem cutoffChannel_tendsto {K : LocalCleaners} {G I : Type} [Fintype G] [DecidableEq G]
    (fac : LogicalFactorization K k G) (c : FieldCoupling k b ι κ r R d₀)
    (e : Eigenbasis c.hamiltonian I) {β : ℝ} (hβ : 0 < β) (t : ℝ) (m m' a a' : Fin 2) :
    Tendsto (fun d : ℕ => cutoffChannel fac c d (ENNReal.ofReal β) t (Matrix.single m m' 1) a a')
      atTop (𝓝 (∑' i, ((e.gibbsWeight (ENNReal.ofReal β) i /
        ∑' j, e.gibbsWeight (ENNReal.ofReal β) j : ℝ) : ℂ) *
          ⟪e.basis i, readWrite (blockIsometry fac.frame) (e.evolution t) m m' a a'
            (e.basis i)⟫_ℂ)) :=
  CutoffRead.tendsto_swapEvolveRead (CutoffLimit.approximates c) e fac.frame hβ t m m' a a'

end SharedBath
