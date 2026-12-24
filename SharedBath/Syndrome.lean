import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.SymmDiff

/-!
# Syndromes, windows, and gauge bounds

The estimates on Gibbs states use the memory only through a finite set `I` of checks, a finite
family of local terms, and a family of Pauli operators. This file isolates that structure.

* `Admissible` says that a probability weight on syndromes satisfies the window bound: the
  probability that all checks of `syn g` outside `q` are violated is at most
  `exp (-T (θ |syn g| - 2 |q|))`.
* `SyndromeData` is the combinatorial part. The term `ℓ` flips the checks in `mask ℓ`. The Pauli
  operator `g` flips the checks in `syn g` and commutes with the term `ℓ` up to the sign `sgn g ℓ`.
* `SyndromeData.GaugeBound` says that for every `g` there is a sign function on syndromes which
  reproduces the signs `sgn g ℓ` up to events whose total probability is `O(|syn g|)`. The bound
  for each term `ℓ` holds for all admissible weights at once.
* `SyndromeModel` is the operator part: spectral projections `P s` of the checks, a self-adjoint `K`
  that commutes with them, the terms `V ℓ`, and the Pauli operators `U g`.
-/

noncomputable section

namespace SharedBath

open scoped Matrix symmDiff

/-- A syndrome is realizable if it is the flip set of some Pauli operator. -/
def Realizable {I Γ : Type} (syn : Γ → Finset I) (s : Finset I) : Prop := ∃ g, syn g = s

/-- A weight on realizable syndromes, of total mass at most one, that satisfies the window bound. -/
structure Admissible {I Γ : Type} [Fintype I] [DecidableEq I] (syn : Γ → Finset I) (T θ : ℝ)
    (μ : Finset I → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ μ s
  realizable : ∀ s, μ s ≠ 0 → Realizable syn s
  total : ∑ s, μ s ≤ 1
  window : ∀ g, ∀ q, q ⊆ syn g →
    ∑ s with syn g \ q ⊆ s, μ s ≤ Real.exp (-T * (θ * (syn g).card - 2 * q.card))

/-- Flip sets and signs of a finite family of local terms `Λ` and a family of Pauli operators `Γ`,
for a set `I` of checks. -/
structure SyndromeData (I Λ Γ : Type) where
  /-- The checks flipped by the local term `ℓ`. -/
  mask : Λ → Finset I
  /-- The checks flipped by the Pauli operator `g`. -/
  syn : Γ → Finset I
  /-- The sign in `V ℓ * U g = sgn g ℓ • (U g * V ℓ)`. -/
  sgn : Γ → Λ → ℝ

open Classical in
/-- For every Pauli operator `g` with a nonempty flip set there is a sign function `σ` on syndromes
and there are numbers `p ℓ` with sum at most `Cstar * |syn g|` such that, for every admissible weight
and every term `ℓ`, the event `σ (s ∆ mask ℓ) * σ s ≠ sgn g ℓ` has probability at most `p ℓ`. -/
def SyndromeData.GaugeBound {I Λ Γ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
    (S : SyndromeData I Λ Γ) (T θ Cstar : ℝ) : Prop :=
  ∀ g, (S.syn g).Nonempty → ∃ σ : Finset I → ℝ, (∀ s, σ s = 1 ∨ σ s = -1) ∧
    ∃ p : Λ → ℝ, (∀ ℓ, 0 ≤ p ℓ) ∧ ∑ ℓ, p ℓ ≤ Cstar * (S.syn g).card ∧
      ∀ μ, Admissible S.syn T θ μ → ∀ ℓ,
        ∑ s with Realizable S.syn (s ∆ S.mask ℓ) ∧ σ (s ∆ S.mask ℓ) * σ s ≠ S.sgn g ℓ, μ s ≤ p ℓ

/-- An admissible weight stays admissible if the inverse temperature `T` is decreased. -/
theorem Admissible.mono {I Γ : Type} [Fintype I] [DecidableEq I] {syn : Γ → Finset I}
    {T T' θ : ℝ} {μ : Finset I → ℝ} (h : Admissible syn T θ μ) (hT' : 0 ≤ T') (hT : T' ≤ T) :
    Admissible syn T' θ μ where
  nonneg := h.nonneg
  realizable := h.realizable
  total := h.total
  window g q hq := by
    rcases le_total 0 (θ * (syn g).card - 2 * q.card) with h0 | h0
    · refine (h.window g q hq).trans (Real.exp_le_exp.mpr ?_)
      nlinarith
    · refine ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun s _ _ => h.nonneg s).trans h.total).trans (Real.one_le_exp ?_)
      nlinarith

/-- A gauge bound for one inverse temperature implies it for all larger ones. -/
theorem SyndromeData.GaugeBound.mono {I Λ Γ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
    {S : SyndromeData I Λ Γ} {T T' θ Cstar : ℝ} (h : S.GaugeBound T' θ Cstar) (hT' : 0 ≤ T')
    (hT : T' ≤ T) : S.GaugeBound T θ Cstar := by
  intro g hg
  obtain ⟨σ, hσ, p, hp0, hp, hμ⟩ := h g hg
  exact ⟨σ, hσ, p, hp0, hp, fun μ h' => hμ μ (h'.mono hT' hT)⟩

/-- Operators on `ℂ^n` with the commutation relations described by `SyndromeData`: the projections
`P s` onto the space where exactly the checks in `s` are violated, a self-adjoint operator `K` that
commutes with all of them, the self-adjoint terms `V ℓ`, and the unitaries `U g`. -/
structure SyndromeModel (n I Λ Γ : Type) [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
    extends SyndromeData I Λ Γ where
  P : Finset I → Matrix n n ℂ
  K : Matrix n n ℂ
  V : Λ → Matrix n n ℂ
  U : Γ → Matrix n n ℂ
  P_hermitian : ∀ s, (P s).IsHermitian
  P_mul : ∀ s t, P s * P t = if s = t then P s else 0
  P_sum : ∑ s, P s = 1
  P_realizable : ∀ s, P s ≠ 0 → Realizable syn s
  K_hermitian : K.IsHermitian
  K_mul_P : ∀ s, K * P s = P s * K
  V_hermitian : ∀ ℓ, (V ℓ).IsHermitian
  V_mul_P : ∀ ℓ s, V ℓ * P s = P (s ∆ mask ℓ) * V ℓ
  U_unitary : ∀ g, (U g)ᴴ * U g = 1
  K_mul_U : ∀ g, K * U g = U g * K
  P_mul_U : ∀ g s, P s * U g = U g * P (s ∆ syn g)
  V_mul_U : ∀ g ℓ, V ℓ * U g = (sgn g ℓ : ℂ) • (U g * V ℓ)
  sgn_eq : ∀ g ℓ, sgn g ℓ = 1 ∨ sgn g ℓ = -1

namespace SyndromeModel

variable {n I Λ Γ : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I] [Fintype Λ]

/-- The number of violated checks. -/
def H0 (M : SyndromeModel n I Λ Γ) : Matrix n n ℂ := ∑ s, (s.card : ℂ) • M.P s

/-- The Hamiltonian `∑ s, |s| P s + K + ∑ ℓ, V ℓ`. -/
def H (M : SyndromeModel n I Λ Γ) : Matrix n n ℂ := M.H0 + M.K + ∑ ℓ, M.V ℓ

/-- The projection onto the space where all checks in `v` are violated. -/
def D (M : SyndromeModel n I Λ Γ) (v : Finset I) : Matrix n n ℂ := ∑ s with v ⊆ s, M.P s

end SyndromeModel

end SharedBath
