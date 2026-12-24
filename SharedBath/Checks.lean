import SharedBath.CouplingModel

/-!
# The checks are commuting projections

The theorems of this file confirm that `Q`, `H0` and `Psyn` are what their descriptions in
`Memory.lean` say. They are not used in the proof of the main theorem.
-/

noncomputable section

namespace SharedBath

open WeldedHierarchy WeldedHierarchy.BDLDecoder
open CouplingPauli CouplingChecks

/-- A check projection is `(1 - S)/2` for a Pauli operator `S`, which is a product of Pauli matrices
`X` or a product of Pauli matrices `Z`. A label that carries no check gives `0`. -/
theorem Q_eq (k : ℕ) (j : Check k) :
    Q k j = 0 ∨ (∃ c, Q k j = (2 : ℂ)⁻¹ • (1 - mat (weylPauliX c))) ∨
      ∃ a, Q k j = (2 : ℂ)⁻¹ • (1 - mat (weylPauliZ a)) := by
  have hmat : ∀ T, mat ((2 : ℂ)⁻¹ • (1 - T)) = (2 : ℂ)⁻¹ • (1 - mat (k := k) T) := fun T => by
    unfold mat
    rw [map_smul, map_sub, map_one]
  rcases staticCSSCheckProj_cases (bdlLocalDescriptor k) j with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl ((congrArg mat h).trans (map_zero _))
  · refine Or.inr ?_
    have hQ := (congrArg mat h).trans (hmat _)
    rcases j with ⟨v, s⟩ | ⟨v, i⟩ | ⟨v, i⟩
    · exact Or.inr ⟨_, hQ.trans (by rw [checkChain, pauliOp_right_zero])⟩
    · exact Or.inl ⟨_, hQ.trans (by rw [checkChain, pauliOp_left_zero])⟩
    · exact Or.inr ⟨_, hQ.trans (by rw [checkChain, pauliOp_right_zero])⟩

theorem Q_isHermitian (k : ℕ) (j : Check k) : (Q k j).IsHermitian :=
  (map_star _ _).symm.trans
    (congrArg mat ((bdlInhomogeneousSystem k).is_projector j).isSelfAdjoint.star_eq)

theorem Q_mul_self (k : ℕ) (j : Check k) : Q k j * Q k j = Q k j :=
  (map_mul _ _ _).symm.trans
    (congrArg mat ((bdlInhomogeneousSystem k).is_projector j).isIdempotentElem.eq)

/-- The checks commute. -/
theorem Q_mul_comm (k : ℕ) (i j : Check k) : Q k i * Q k j = Q k j * Q k i :=
  (map_mul _ _ _).symm.trans
    ((congrArg mat ((bdlInhomogeneousSystem k).pairwise_commute i j).eq).trans (map_mul _ _ _))

/-- On the range of `Psyn k s`, the check `j` is violated exactly when `s j` holds. -/
theorem Q_mul_Psyn (k : ℕ) (j : Check k) (s : Syndrome k) :
    Q k j * Psyn k s = if s j then Psyn k s else 0 := by
  refine (map_mul _ _ _).symm.trans ((congrArg mat
    ((syndrome_resolution_indexed (bdlInhomogeneousSystem k)).2.2.2.2.2.1 s j)).trans ?_)
  split_ifs
  · rfl
  · exact map_zero _

theorem Psyn_isHermitian (k : ℕ) (s : Syndrome k) : (Psyn k s).IsHermitian :=
  (map_star _ _).symm.trans (congrArg mat
    ((syndrome_resolution_indexed (bdlInhomogeneousSystem k)).2.1 s).isSelfAdjoint.star_eq)

theorem Psyn_mul_Psyn (k : ℕ) (s t : Syndrome k) :
    Psyn k s * Psyn k t = if s = t then Psyn k s else 0 := by
  refine (map_mul _ _ _).symm.trans ?_
  split_ifs with h
  · subst h
    exact congrArg mat
      ((syndrome_resolution_indexed (bdlInhomogeneousSystem k)).2.1 s).isIdempotentElem.eq
  · exact (congrArg mat
      ((syndrome_resolution_indexed (bdlInhomogeneousSystem k)).2.2.1 s t h)).trans (map_zero _)

theorem sum_Psyn (k : ℕ) : ∑ s, Psyn k s = 1 :=
  (map_sum _ _ _).symm.trans ((congrArg mat
    (syndrome_resolution_indexed (bdlInhomogeneousSystem k)).2.2.2.1).trans (map_one _))

/-- The energy of a syndrome is the number of violated checks. -/
theorem H0_mul_Psyn (k : ℕ) (s : Syndrome k) :
    H0 k * Psyn k s = ((Finset.univ.filter fun j => s j = true).card : ℂ) • Psyn k s := by
  rw [H0, Finset.sum_mul]
  simp_rw [Q_mul_Psyn]
  rw [← Finset.sum_filter, Finset.sum_const, Nat.cast_smul_eq_nsmul]

end SharedBath
