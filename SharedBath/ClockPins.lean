import SharedBath.Checks
import SharedBath.ClockModel
import SharedBath.Lattice

/-!
# Pauli operators and syndromes, and the pins of a free site

A Pauli operator moves the syndrome `s` to `s ∆ flipSet k g` (`pauli_mul_Psyn`). A site that carries
no qubit of the code is called free. All its slots carry a pin, the check `Z`. Hence the Pauli matrix
`Z` on a slot of a free site commutes with all checks, and it acts on the states with the syndrome `s`
as the sign that `s` assigns to this pin (`pauli_pinChain_mul_Psyn`). The Pauli matrix `X` on such a
slot flips exactly this pin (`flipSet_singleSlotChain`).
-/

noncomputable section

namespace SharedBath

open scoped Kronecker Matrix symmDiff
open WeldedHierarchy WeldedHierarchy.BDLDecoder
open CouplingPauli CouplingChecks CouplingModel SharedBath.Lattice

variable {k : ℕ}

/-- A Pauli operator flips the checks in its flip set. -/
theorem pauli_mul_Psyn (g : PauliChain k) (s : Finset (Check k)) :
    pauli g * Psyn k (boolSyndrome s) = Psyn k (boolSyndrome (s ∆ flipSet k g)) * pauli g := by
  have h := mul_proj (b := Unit) (bdlLocalDescriptor_validDescriptorField k) (W := U Unit g) (g := g)
    (fun h => U_mul_U g h) s
  have hU : U Unit g = pauli g ⊗ₖ (1 : Matrix Unit Unit ℂ) := ampl_pauliOp g
  have hP : ∀ t : Finset (Check k),
      proj (staticCSSSystem (bdlLocalDescriptor k) (bdlLocalDescriptor_validDescriptorField k))
        Unit t = Psyn k (boolSyndrome t) ⊗ₖ (1 : Matrix Unit Unit ℂ) := fun t => rfl
  have hF : flips (bdlLocalDescriptor k) g = flipSet k g := rfl
  rw [hU, hP, hP, hF, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul] at h
  ext x y
  have h1 := congrFun (congrFun h (x, ())) (y, ())
  simpa [Matrix.kroneckerMap_apply] using h1

/-- The product of two Pauli operators is a Pauli operator up to a sign. -/
theorem exists_pauli_add (g h : PauliChain k) :
    ∃ θ : ℂ, (θ = 1 ∨ θ = -1) ∧ pauli (g + h) = θ • (pauli g * pauli h) := by
  refine ⟨pauliPhase g.1 h.2, ?_, ?_⟩
  · exact mul_self_eq_one_iff.1 (pauliPhase_mul_self _ _)
  · have h1 := U_add (b := Unit) g h
    have hU : ∀ g : PauliChain k, U Unit g = pauli g ⊗ₖ (1 : Matrix Unit Unit ℂ) := ampl_pauliOp
    rw [hU, hU, hU, ← Matrix.mul_kronecker_mul, one_mul, ← Matrix.smul_kronecker] at h1
    ext x y
    have h2 := congrFun (congrFun h1 (x, ())) (y, ())
    simpa [Matrix.kroneckerMap_apply] using h2

theorem pauli_zero : pauli (0 : PauliChain k) = 1 := by
  rw [pauli, Prod.snd_zero, Prod.fst_zero, weylPauliX_zero, weylPauliZ_zero]
  unfold mat
  rw [map_one, one_mul]

/-- Two Pauli operators commute up to a sign. -/
theorem exists_pauli_mul_comm (g h : PauliChain k) :
    ∃ θ : ℂ, (θ = 1 ∨ θ = -1) ∧ pauli g * pauli h = θ • (pauli h * pauli g) := by
  refine ⟨sign g h, sign_eq_one_or g h, ?_⟩
  have h1 := U_mul_U (b := Unit) g h
  have hU : ∀ g : PauliChain k, U Unit g = pauli g ⊗ₖ (1 : Matrix Unit Unit ℂ) := ampl_pauliOp
  rw [hU, hU, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul,
    ← Matrix.smul_kronecker] at h1
  ext x y
  have h2 := congrFun (congrFun h1 (x, ())) (y, ())
  simpa [Matrix.kroneckerMap_apply] using h2

/-- Pauli operators are unitary. -/
theorem pauli_conjTranspose_mul_self (g : PauliChain k) : (pauli g)ᴴ * pauli g = 1 := by
  have h1 := (Unitary.mem_iff.1 (U_mem_unitary (b := Unit) g)).1
  have hU : U Unit g = pauli g ⊗ₖ (1 : Matrix Unit Unit ℂ) := ampl_pauliOp g
  rw [hU, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, one_mul, ← Matrix.one_kronecker_one] at h1
  ext x y
  have h2 := congrFun (congrFun h1 (x, ())) (y, ())
  simpa [Matrix.kroneckerMap_apply] using h2

theorem pauli_mul_conjTranspose_self (g : PauliChain k) : pauli g * (pauli g)ᴴ = 1 :=
  mul_eq_one_comm.1 (pauli_conjTranspose_mul_self g)

/-! ## Free sites -/

/-- All slots of a free site carry a pin. -/
theorem activeSlot_eq_false {v : Site k} (hv : ∀ q, v ≠ bdlGridVertexQ k q) (i : Fin qCodeBDL) :
    (bdlLocalDescriptor k v).activeSlot i = false := by
  dsimp only [bdlLocalDescriptor, bdlLocalDescriptorOfPlacement]
  rw [decide_eq_false_iff_not]
  have h : bdlQubitFiberOf (bdlGridVertexQ k) v = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun q hq => hv q ?_
    unfold bdlQubitFiberOf at hq
    exact (Finset.mem_filter.1 hq).2.symm
  rw [h]
  simp

theorem bdlPullChain_singleSlotChain {v : Site k} (hv : ∀ q, v ≠ bdlGridVertexQ k q)
    (i : Fin qCodeBDL) : bdlPullChain k (singleSlotChain v i) = 0 := by
  funext q
  have h : bdlQubitSiteSlot k q ≠ (v, i) := fun h => hv q (by
    rw [bdlQubitSiteSlot_eq k q] at h
    exact (Prod.ext_iff.mp h).1.symm)
  simp only [bdlPullChain, singleSlotChain]
  rw [ite_eq_right h]
  rfl

/-- The Pauli matrix `Z` on a slot of a free site commutes with all checks. -/
theorem flipSet_pinChain {v : Site k} (hv : ∀ q, v ≠ bdlGridVertexQ k q) (i : Fin qCodeBDL) :
    flipSet k (pinChain v i) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
  rcases j with ⟨x, s⟩ | ⟨x, idx⟩ | ⟨x, idx⟩
  · rw [mem_flipSet] at hj
    simp [staticCSSPauliFlip, pinChain] at hj
  · have hlt : idx.val < (bdlLocalDescriptor k x).numXChecks.val := by
      rw [mem_flipSet, staticCSSPauliFlip, Bool.and_eq_true, decide_eq_true_iff] at hj
      exact hj.1
    obtain ⟨mX, hmX⟩ := exists_bdlCheckXSlot_eq hlt
    rw [← hmX, bdlCheckXSlot_mem_flipSet, pinChain, bdlPullChain_singleSlotChain hv] at hj
    exact hj (by simp [syndrome])
  · rw [mem_flipSet] at hj
    simp [staticCSSPauliFlip, pinChain] at hj

/-- The Pauli matrix `X` on a slot of a free site flips exactly the pin of this slot. -/
theorem flipSet_singleSlotChain {v : Site k} (hv : ∀ q, v ≠ bdlGridVertexQ k q)
    (i : Fin qCodeBDL) : flipSet k (0, singleSlotChain v i) = {Sum.inl (v, i)} := by
  ext j
  rw [Finset.mem_singleton]
  rcases j with ⟨x, s⟩ | ⟨x, idx⟩ | ⟨x, idx⟩
  · rw [mem_flipSet, staticCSSPauliFlip, Bool.and_eq_true, decide_eq_true_iff]
    have hsum : ∑ p, singleSlotChain x s p * singleSlotChain v i p =
        if (x, s) = (v, i) then 1 else 0 := by
      rw [Finset.sum_eq_single (x, s)]
      · simp [singleSlotChain]
      · intro p _ hp
        simp [singleSlotChain, hp]
      · exact fun h => absurd (Finset.mem_univ _) h
    dsimp only
    rw [hsum]
    constructor
    · rintro ⟨-, h⟩
      by_contra hne
      refine h (ite_eq_right fun h1 => hne ?_)
      rw [h1]
    · intro h
      have h1 : (x, s) = (v, i) := Sum.inl.inj h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h1
      exact ⟨by rw [activeSlot_eq_false hv]; rfl, by simp⟩
  · constructor
    · intro hj
      rw [mem_flipSet] at hj
      simp [staticCSSPauliFlip] at hj
    · intro h
      cases h
  · constructor
    · intro hj
      have hlt : idx.val < (bdlLocalDescriptor k x).numZChecks.val := by
        rw [mem_flipSet, staticCSSPauliFlip, Bool.and_eq_true, decide_eq_true_iff] at hj
        exact hj.1
      obtain ⟨mZ, hmZ⟩ := exists_bdlCheckZSlot_eq hlt
      rw [← hmZ, bdlCheckZSlot_mem_flipSet, bdlPullChain_singleSlotChain hv] at hj
      exact absurd (by simp [syndrome]) hj
    · intro h
      cases h

/-- On the states with the syndrome `s` the Pauli matrix `Z` on a slot of a free site is the sign
that `s` assigns to the pin of this slot. -/
theorem pauli_pinChain_mul_Psyn {v : Site k} (hv : ∀ q, v ≠ bdlGridVertexQ k q)
    (i : Fin qCodeBDL) (s : Finset (Check k)) :
    pauli (pinChain v i) * Psyn k (boolSyndrome s) =
      (if Sum.inl (v, i) ∈ s then -1 else 1 : ℂ) • Psyn k (boolSyndrome s) := by
  have hQ : Q k (Sum.inl (v, i)) = (2 : ℂ)⁻¹ • (1 - pauli (pinChain v i)) := by
    have h1 : staticCSSCheckProj (bdlLocalDescriptor k) (Sum.inl (v, i)) =
        weylCheckProjZ (singleSlotChain v i) := by
      simp only [staticCSSCheckProj]
      exact ite_eq_left (activeSlot_eq_false hv i)
    have h2 : pauli (pinChain v i) = mat (weylPauliZ (singleSlotChain v i)) := by
      rw [pauli, pinChain, weylPauliX_zero]
      unfold mat
      rw [map_one, one_mul]
    rw [Q, h1, h2, weylCheckProjZ]
    unfold mat
    rw [map_smul, map_sub, map_one]
  have hZ : pauli (pinChain v i) = 1 - (2 : ℂ) • Q k (Sum.inl (v, i)) := by
    rw [hQ, smul_smul, mul_inv_cancel₀ (two_ne_zero), one_smul, sub_sub_cancel]
  rw [hZ, sub_mul, one_mul, smul_mul_assoc, Q_mul_Psyn]
  by_cases h : Sum.inl (v, i) ∈ s
  · have h' : boolSyndrome s (Sum.inl (v, i)) = true := decide_eq_true h
    rw [ite_eq_left h', ite_eq_left h, two_smul, neg_one_smul]
    abel
  · have h' : boolSyndrome s (Sum.inl (v, i)) ≠ true := fun h1 => h (of_decide_eq_true h1)
    rw [ite_eq_right h', ite_eq_right h, smul_zero, sub_zero, one_smul]

end SharedBath
