import SharedBath.ClockCouplingSupport

/-!
# The step operators of the clock model

The operator `stepOp x b` of the step `x` of the branch `b` acts with a Pauli operator on one slot
`stepSlot x b` of the lattice, and it changes the register by an amount that depends on the syndrome
through the checks near this slot only. This file shows

* that `stepOp x b` is supported on the spins within distance `18` of the site of this slot, and on
  the register (`supportedOn_stepOp`);
* that `stepOp x b` is an isometry (`stepOp_isometry`);
* that its partial trace over the spins vanishes (`partialTraceLeft_stepOp`).
-/

noncomputable section

namespace SharedBath

open scoped Kronecker Matrix symmDiff
open WeldedHierarchy WeldedHierarchy.BDLDecoder
open CouplingPauli CouplingChecks CouplingModel ClockCouplingSupport SharedBath.Lattice

namespace ClockCouplingStep

variable {k : ℕ} (Y : ClockData k)

/-! ## The slot of a step -/

open Classical in
/-- The slot on which the step `x` of the branch `b` acts: the slot of the qubit of a work step, if
the branch operator is not trivial there, and the first slot of the free site of the step
otherwise. -/
def stepSlot (x : Fin Y.len) (b : Bool × Bool) : BoxSlot3D (sideLength k) qCodeBDL :=
  if hx : Y.idle + Y.ramp ≤ x.val ∧ x.val < Y.idle + Y.ramp + qubitCount k then
    if slotPart (branchChain k b) (qubitSlot k (Y.workIndex x hx)) = 0 then (Y.site x, markSlot)
    else qubitSlot k (Y.workIndex x hx)
  else (Y.site x, markSlot)

/-- A step acts either on the free site of the step, or on a qubit of the code. -/
theorem stepChain_cases (x : Fin Y.len) (b : Bool × Bool) :
    (Y.stepChain x b = pinChain (Y.site x) markSlot ∧ stepSlot Y x b = (Y.site x, markSlot)) ∨
    ∃ hx : Y.idle + Y.ramp ≤ x.val ∧ x.val < Y.idle + Y.ramp + qubitCount k,
      Y.stepChain x b = slotPart (branchChain k b) (qubitSlot k (Y.workIndex x hx)) ∧
      Y.stepChain x b ≠ 0 ∧ stepSlot Y x b = qubitSlot k (Y.workIndex x hx) := by
  unfold ClockData.stepChain stepSlot
  split_ifs with hx h0
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨hx, rfl, h0, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

/-- The Pauli matrix `Z` on a slot acts on this slot only. -/
theorem pinChain_apply_of_ne {v : Site k} {i : Fin qCodeBDL}
    {p : BoxSlot3D (sideLength k) qCodeBDL} (h : p ≠ (v, i)) :
    (pinChain v i).1 p = 0 ∧ (pinChain v i).2 p = 0 :=
  ⟨ite_eq_right h, rfl⟩

/-- The part of a Pauli operator on a slot acts on this slot only. -/
theorem slotPart_apply_of_ne (g : PauliChain k) {p p' : BoxSlot3D (sideLength k) qCodeBDL}
    (h : p' ≠ p) : (slotPart g p).1 p' = 0 ∧ (slotPart g p).2 p' = 0 :=
  ⟨ite_eq_right h, ite_eq_right h⟩

/-- The Pauli operator of a step acts on the slot of the step only. -/
theorem stepChain_apply_of_ne {x : Fin Y.len} {b : Bool × Bool}
    {p : BoxSlot3D (sideLength k) qCodeBDL} (h : p ≠ stepSlot Y x b) :
    (Y.stepChain x b).1 p = 0 ∧ (Y.stepChain x b).2 p = 0 := by
  rcases stepChain_cases Y x b with ⟨h1, h2⟩ | ⟨hx, h1, -, h2⟩
  · rw [h2] at h
    rw [h1]
    exact pinChain_apply_of_ne h
  · rw [h2] at h
    rw [h1]
    exact slotPart_apply_of_ne _ h

/-! ## The change of the register -/

/-- The change of the register does not depend on the checks that are not flipped by the step, apart
from the pin that supplies the energy in a ramp step. -/
theorem stepShift_symmDiff {x : Fin Y.len} {b : Bool × Bool} {F : Finset (Check k)}
    (hF : Disjoint F (flipSet k (Y.stepChain x b)))
    (hpin : Y.idle ≤ x.val ∧ x.val < Y.idle + Y.ramp → Sum.inl (Y.site x, rampSlot) ∉ F)
    (s : Finset (Check k)) : Y.stepShift x b (s ∆ F) = Y.stepShift x b s := by
  unfold ClockData.stepShift
  rw [card_symmDiff_symmDiff_sub s hF]
  congr 1
  split_ifs with hx
  · have h : (Sum.inl (Y.site x, rampSlot) ∈ s ∆ F) ↔ (Sum.inl (Y.site x, rampSlot) ∈ s) := by
      simp [Finset.mem_symmDiff, hpin hx]
    unfold ClockData.pinValue
    exact ite_congr (propext h) (fun _ => rfl) fun _ => rfl
  · rfl

/-! ## Locality -/

/-- The checks that are flipped by a step have their anchors within distance `9` of the site of the
step. -/
theorem boxDist_le_of_mem_flipSet_stepChain {x : Fin Y.len} {b : Bool × Bool} {j : Check k}
    (hj : j ∈ flipSet k (Y.stepChain x b)) : boxDist (checkSite j) (stepSlot Y x b).1 ≤ 9 := by
  obtain ⟨p, hp, hd⟩ := exists_near_of_mem_flipSet hj
  have h : p = stepSlot Y x b := by
    by_contra h
    exact hp.elim (fun h1 => h1 (stepChain_apply_of_ne Y h).1)
      fun h1 => h1 (stepChain_apply_of_ne Y h).2
  rwa [h] at hd

/-- The checks that are flipped by an operator that acts outside the ball of radius `18` around `v`
have their anchors outside the ball of radius `9`. -/
theorem not_boxDist_le_of_mem_flipSet {v : Site k} {h : PauliChain k}
    (hh : ∀ p, boxDist v p.1 ≤ 18 → h.1 p = 0 ∧ h.2 p = 0) {j : Check k}
    (hj : j ∈ flipSet k h) : ¬ boxDist (checkSite j) v ≤ 9 := by
  intro hd
  obtain ⟨p, hp, hd'⟩ := exists_near_of_mem_flipSet hj
  have h1 : boxDist v p.1 ≤ 18 := by
    rw [boxDist_le_iff] at hd hd' ⊢
    intro μ
    have h2 := hd μ
    have h3 := hd' μ
    omega
  exact hp.elim (fun h2 => h2 (hh p h1).1) fun h2 => h2 (hh p h1).2

/-- Pauli operators that act on different slots commute. -/
theorem sign_eq_one_of_disjoint {g h : PauliChain k}
    (H : ∀ p, (g.1 p = 0 ∧ g.2 p = 0) ∨ (h.1 p = 0 ∧ h.2 p = 0)) : sign h g = 1 := by
  have h1 : ∑ p, h.1 p * g.2 p = 0 := Finset.sum_eq_zero fun p _ => by
    rcases H p with h | h
    · rw [h.2, mul_zero]
    · rw [h.1, zero_mul]
  have h2 : ∑ p, g.1 p * h.2 p = 0 := Finset.sum_eq_zero fun p _ => by
    rcases H p with h | h
    · rw [h.1, zero_mul]
    · rw [h.2, mul_zero]
  rw [sign, pauliPhase, pauliPhase, ite_eq_left h1, ite_eq_left h2, one_mul]

/-- The operator of a step as a sum over the syndromes. -/
theorem stepOp_eq (x : Fin Y.len) (b : Bool × Bool) :
    Y.stepOp x b = syndromeSum (Y.stepChain x b) fun s =>
      ClockData.shiftMatrix (2 * Y.bound + 1) (Y.stepShift x b s) := rfl

/-- The operator of a step is supported on the spins within distance `18` of the site of the step,
and on the register. -/
theorem supportedOn_stepOp (x : Fin Y.len) (b : Bool × Bool) {A : Finset (Site k)}
    (hA : ∀ w, boxDist (stepSlot Y x b).1 w ≤ 18 → w ∈ A) : SupportedOn A (Y.stepOp x b) := by
  refine supportedOn_of_commute fun h hh => ?_
  have hh' : ∀ p, boxDist (stepSlot Y x b).1 p.1 ≤ 18 → h.1 p = 0 ∧ h.2 p = 0 :=
    fun p hp => hh p (hA p.1 hp)
  have hF : Disjoint (flipSet k h) (flipSet k (Y.stepChain x b)) :=
    Finset.disjoint_left.2 fun j hj hj' =>
      not_boxDist_le_of_mem_flipSet hh' hj (boxDist_le_of_mem_flipSet_stepChain Y hj')
  have hpin : Y.idle ≤ x.val ∧ x.val < Y.idle + Y.ramp →
      Sum.inl (Y.site x, rampSlot) ∉ flipSet k h := by
    intro hx hj
    refine not_boxDist_le_of_mem_flipSet hh' hj ?_
    rcases stepChain_cases Y x b with ⟨-, h2⟩ | ⟨hx', -⟩
    · rw [h2]
      exact (boxDist_self _).trans_le (Nat.zero_le _)
    · omega
  have h1 := pauli_mul_syndromeSum (Y.stepChain x b) h
    (B := fun s => ClockData.shiftMatrix (2 * Y.bound + 1) (Y.stepShift x b s))
    fun s => by rw [stepShift_symmDiff Y hF hpin]
  have hsign : sign h (Y.stepChain x b) = 1 := by
    refine sign_eq_one_of_disjoint fun p => ?_
    by_cases hp : p = stepSlot Y x b
    · refine Or.inr (hh' p ?_)
      rw [hp]
      exact (boxDist_self _).trans_le (Nat.zero_le _)
    · exact Or.inl (stepChain_apply_of_ne Y hp)
  rw [hsign, one_smul] at h1
  rw [stepOp_eq]
  exact h1

/-! ## Isometry -/

/-- The shifts of the register are isometries. -/
theorem shiftMatrix_isometry (m : ℕ) [NeZero m] (a : ℤ) :
    (ClockData.shiftMatrix m a)ᴴ * ClockData.shiftMatrix m a = 1 := by
  ext E E'
  rw [Matrix.mul_apply, Finset.sum_eq_single (E + (a : ZMod m))]
  · simp [ClockData.shiftMatrix, Matrix.one_apply]
  · intro F _ hF
    simp [ClockData.shiftMatrix, hF]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The operator of a step is an isometry. -/
theorem stepOp_isometry (x : Fin Y.len) (b : Bool × Bool) :
    (Y.stepOp x b)ᴴ * Y.stepOp x b = 1 := by
  rw [stepOp_eq]
  exact syndromeSum_isometry _ fun s => shiftMatrix_isometry _ _

/-! ## The partial trace over the spins -/

theorem rampSlot_ne_markSlot : rampSlot ≠ markSlot := by
  intro h
  exact absurd (congrArg Fin.val h) Nat.one_ne_zero

/-- The Pauli matrices `X` and `Z` on the same slot anticommute. -/
theorem sign_pinChain (v : Site k) (i : Fin qCodeBDL) :
    sign ((0, singleSlotChain v i) : PauliChain k) (pinChain v i) = -1 := by
  have h : (pinChain v i).1 (v, i) = 1 := ite_eq_left rfl
  rw [sign_comm, sign_left_zero, pauliPhase_eq_neg_one_iff, sum_mul_singleSlotChain, h]
  exact one_ne_zero

/-- The partial trace of the operator of a step over the spins vanishes. -/
theorem partialTraceLeft_stepOp (x : Fin Y.len) (b : Bool × Bool) :
    partialTraceLeft (Y.stepOp x b) = 0 := by
  rw [stepOp_eq]
  by_cases hg : flipSet k (Y.stepChain x b) = ∅
  · have hdisj : ∀ F : Finset (Check k), Disjoint F (flipSet k (Y.stepChain x b)) := fun F => by
      rw [hg]
      exact Finset.disjoint_empty_right F
    rcases stepChain_cases Y x b with ⟨h1, -⟩ | ⟨hx, -, h1, -⟩
    · have hpin : Sum.inl (Y.site x, rampSlot) ∉
          flipSet k (0, singleSlotChain (Y.site x) markSlot) := by
        rw [flipSet_singleSlotChain (Y.site_free x), Finset.mem_singleton]
        intro h
        exact rampSlot_ne_markSlot (Prod.ext_iff.1 (Sum.inl.inj h)).2
      have hsign : sign ((0, singleSlotChain (Y.site x) markSlot) : PauliChain k)
          (Y.stepChain x b) = -1 := by rw [h1, sign_pinChain]
      exact partialTraceLeft_syndromeSum_of_sign hsign fun s =>
        congrArg _ (stepShift_symmDiff Y (hdisj _) (fun _ => hpin) s)
    · obtain ⟨h, hh⟩ := exists_sign_eq_neg_one h1
      exact partialTraceLeft_syndromeSum_of_sign hh fun s =>
        congrArg _ (stepShift_symmDiff Y (hdisj _) (fun hx' => by omega) s)
  · exact partialTraceLeft_syndromeSum_of_flipSet hg _

end ClockCouplingStep

end SharedBath
