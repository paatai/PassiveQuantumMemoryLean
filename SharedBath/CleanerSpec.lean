/-
Copyright 2026 The Passive Quantum Memory Authors.
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in
compliance with the License. You may obtain a copy of the License at
https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software distributed under the License is
distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing permissions and limitations under the
License.

Adapted from `passive-quantum-memory`, file `TwoStageCleanerComposition.lean` in
`Proofs/HierarchicalClusterDecoder`.
Changes: the lemmas hold for arbitrary local cleaners, and the comments are new.
-/
import SharedBath.Decoder

/-!
# The local cleaners remove the local syndromes

The cleaner of a cylinder or a star lives there, depends on the syndrome there, has this syndrome,
and obeys the `4/3` export bound of [H], Lemmas 4.1 and 4.2. So after both stages of cleaning no
syndrome is left on the cylinders and the stars.

This file and the files `CleanerContraction`, `CleanerLocal`, `CleanerCluster` and `CleanerWitness`
carry the lemmas of Hayden's formalization on the cleaned steps over to arbitrary local cleaners.
The names of the lemmas are the same.
-/

noncomputable section

namespace SharedBath

open WeldedHierarchy WeldedHierarchy.BDLDecoder
open scoped Classical

variable [LocalCleaners] {Q M_Z M_X : Type} [Fintype Q] [DecidableEq Q] [Fintype M_Z]
  [DecidableEq M_Z] [Fintype M_X] [DecidableEq M_X]

/-- A cylinder without syndrome is not changed. -/
lemma cleanCylinderX_eq_zero_of_restrictCX2_eq_zero
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ) (S : BDLStepXMZ pcode M → ZMod 2) (x : M_X)
    (h0 : restrictCX2 pcode M x S = 0) : cleanCylinderX pcode M S x = 0 := by
  rw [cleanCylinderX, h0, StepCleaners.cylinder_zero]

/-- The cleaner of a cylinder depends on the syndrome on this cylinder only. -/
lemma cleanCylinderX_congr (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (S S' : BDLStepXMZ pcode M → ZMod 2) (x : M_X)
    (h_eq : restrictCX2 pcode M x S = restrictCX2 pcode M x S') :
    cleanCylinderX pcode M S x = cleanCylinderX pcode M S' x := by
  rw [cleanCylinderX, h_eq, cleanCylinderX]

/-- The cleaner of the cylinder `x` lives on `x`. -/
lemma cleanCylinderX_support (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (S : BDLStepXMZ pcode M → ZMod 2) (x : M_X) (q : BDLStepXQ pcode M)
    (hq : cleanCylinderX pcode M S x q ≠ 0) : ∃ qX, q = Sum.inl qX ∧ cX1OwnerX pcode M qX = x :=
  StepCleaners.cylinder_support _ _ _ _ hq

/-- The cleaner of the cylinder `x` has the syndrome of `h` on `x`, removes it, and obeys the export
bound of [H], Lemma 4.1. -/
lemma cleanCylinderX_spec
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (hov : ∀ (x' : M_X) (z' : M_Z),
      (Finset.univ.filter (fun q' : Q => pcode.checkX x' q' ≠ 0 ∧ pcode.checkZ z' q' ≠ 0)).card ≤ 2)
    (h_conn : HasConnectedXLinks pcode)
    (h : BDLStepXQ pcode M → ZMod 2) (x : M_X) :
    let S := syndrome (dualCode (bdlCylinderStepX pcode M)) h
    let u_x := cleanCylinderX pcode M S x
    restrictCX2 pcode M x (syndrome (dualCode (bdlCylinderStepX pcode M)) u_x) =
      restrictCX2 pcode M x S ∧
    restrictCX2 pcode M x (syndrome (dualCode (bdlCylinderStepX pcode M)) (h + u_x)) = 0 ∧
    3 * weightNetExportXQ pcode M u_x ≤ 4 * weightCX2OnCyl pcode M x S := by
  intro S u_x
  have hex : ∃ u : BDLStepXQ pcode M → ZMod 2,
      IsValidCylinderCleaner pcode M (restrictCX2 pcode M x S) x u := by
    obtain ⟨u, h_supp, h_clear, h_wt, _⟩ := exists_local_cylinder_cleaner pcode M hov h_conn h x
    refine ⟨u, h_supp, ?_, h_wt⟩
    rw [map_add, restrictCX2_add] at h_clear
    ext mZ
    have hm := congr_fun h_clear mZ
    simp only [Pi.add_apply, Pi.zero_apply] at hm
    have h2 := zmod2_add_self (restrictCX2 pcode M x S mZ)
    linear_combination hm - h2
  have h_ux_eq : restrictCX2 pcode M x (syndrome (dualCode (bdlCylinderStepX pcode M)) u_x) =
      restrictCX2 pcode M x S ∧
      3 * weightNetExportXQ pcode M u_x ≤ 4 * weightCX2OnCyl pcode M x S :=
    ((LocalCleaners.step pcode M).cylinder_valid hov _ x hex).2
  refine ⟨h_ux_eq.1, ?_, h_ux_eq.2⟩
  rw [map_add, restrictCX2_add, h_ux_eq.1]
  ext mZ
  exact zmod2_add_self _

/-- After the first stage no syndrome is left on the cylinders. -/
lemma restrictCX2_syndrome_add_cleanStage1X_eq_zero
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (hov : ∀ (x' : M_X) (z' : M_Z),
      (Finset.univ.filter (fun q' : Q => pcode.checkX x' q' ≠ 0 ∧ pcode.checkZ z' q' ≠ 0)).card ≤ 2)
    (h_conn : HasConnectedXLinks pcode)
    (h : BDLStepXQ pcode M → ZMod 2) (x : M_X) :
    restrictCX2 pcode M x
      (syndrome (dualCode (bdlCylinderStepX pcode M))
        (h + cleanStage1X pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h))) = 0 := by
  let D_1 := dualCode (bdlCylinderStepX pcode M)
  let S := syndrome D_1 h
  rw [map_add, restrictCX2_add]
  have h_sum_syn : restrictCX2 pcode M x (syndrome D_1 (cleanStage1X pcode M S)) =
      restrictCX2 pcode M x (syndrome D_1 (cleanCylinderX pcode M S x)) := by
    ext mZ
    dsimp [cleanStage1X]
    have h_map : syndrome D_1 (∑ x' : M_X, cleanCylinderX pcode M S x') =
        ∑ x' : M_X, syndrome D_1 (cleanCylinderX pcode M S x') := map_sum (syndrome D_1) _ _
    dsimp [restrictCX2, restrictStepXMZ]
    split_ifs with hmZ
    · rw [h_map, Finset.sum_apply, Finset.sum_eq_single x]
      · intro x' _ hne
        have h_z := congr_fun (restrictCX2_syndrome_eq_zero_of_support_ne pcode M x x' hne
          (cleanCylinderX pcode M S x') (cleanCylinderX_support pcode M S x')) mZ
        dsimp [restrictCX2, restrictStepXMZ] at h_z
        rw [ite_eq_left hmZ] at h_z
        exact h_z
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ x))
    · rfl
  rw [h_sum_syn, (cleanCylinderX_spec pcode M hov h_conn h x).1]
  ext mZ
  exact zmod2_add_self _

/-- A star without syndrome is not changed. -/
lemma cleanStarQ_eq_zero_of_restrictCQ2_eq_zero
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ) (S1 : BDLStepXMZ pcode M → ZMod 2) (q0 : Q)
    (h0 : restrictCQ2 pcode M q0 S1 = 0) : cleanStarQ pcode M S1 q0 = 0 := by
  rw [cleanStarQ, h0, StepCleaners.star_zero]

/-- The cleaner of a star depends on the syndrome on this star only. -/
lemma cleanStarQ_congr (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (S1 S1' : BDLStepXMZ pcode M → ZMod 2) (q0 : Q)
    (h_eq : restrictCQ2 pcode M q0 S1 = restrictCQ2 pcode M q0 S1') :
    cleanStarQ pcode M S1 q0 = cleanStarQ pcode M S1' q0 := by
  rw [cleanStarQ, h_eq, cleanStarQ]

/-- The cleaner of the star `q0` lives on `q0`. -/
lemma cleanStarQ_support (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (S1 : BDLStepXMZ pcode M → ZMod 2) (q0 : Q) (q : BDLStepXQ pcode M)
    (hq : cleanStarQ pcode M S1 q0 q ≠ 0) : ∃ qQ, q = Sum.inr qQ ∧ cQ1OwnerQ pcode M qQ = q0 :=
  StepCleaners.star_support _ _ _ _ hq

/-- If `h1` has no syndrome on the cylinders, then the cleaner of the star `q0` has the syndrome of
`h1` on `q0`, removes it, and obeys the export bound of [H], Lemma 4.2. -/
lemma cleanStarQ_spec
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (hov : ∀ (x' : M_X) (z' : M_Z),
      (Finset.univ.filter (fun q' : Q => pcode.checkX x' q' ≠ 0 ∧ pcode.checkZ z' q' ≠ 0)).card ≤ 2)
    (h_conn : HasConnectedXLinks pcode)
    (h1 : BDLStepXQ pcode M → ZMod 2)
    (h1_cyl : ∀ x : M_X,
      restrictCX2 pcode M x (syndrome (dualCode (bdlCylinderStepX pcode M)) h1) = 0)
    (q0 : Q) :
    let S1 := syndrome (dualCode (bdlCylinderStepX pcode M)) h1
    let v_q0 := cleanStarQ pcode M S1 q0
    restrictCQ2 pcode M q0 (syndrome (dualCode (bdlCylinderStepX pcode M)) v_q0) =
      restrictCQ2 pcode M q0 S1 ∧
    restrictCQ2 pcode M q0 (syndrome (dualCode (bdlCylinderStepX pcode M)) (h1 + v_q0)) = 0 ∧
    3 * (Finset.univ.filter (fun mZ : BDLCZ2 M_Z => exportQZ pcode M v_q0 mZ ≠ 0)).card ≤
      4 * weightNetCQ2OnStar pcode M q0 S1 ∧
    3 * (Finset.univ.filter (fun mZ : BDLCZ2 M_Z => exportQZ pcode M v_q0 mZ ≠ 0)).card ≤
      4 * syndromeWeightNat (restrictCQ2 pcode M q0 S1) := by
  intro S1 v_q0
  have hex : ∃ v : BDLStepXQ pcode M → ZMod 2,
      IsValidStarCleaner pcode M (restrictCQ2 pcode M q0 S1) q0 v := by
    obtain ⟨v, h_supp, h_clear, h_wt, _⟩ :=
      exists_local_star_cleaner pcode M hov h_conn h1 h1_cyl q0
    refine ⟨v, h_supp, ?_, h_wt⟩
    rw [map_add, restrictCQ2_add] at h_clear
    ext mZ
    have hm := congr_fun h_clear mZ
    simp only [Pi.add_apply, Pi.zero_apply] at hm
    have h2 := zmod2_add_self (restrictCQ2 pcode M q0 S1 mZ)
    linear_combination hm - h2
  have h_vq0_eq : restrictCQ2 pcode M q0 (syndrome (dualCode (bdlCylinderStepX pcode M)) v_q0) =
      restrictCQ2 pcode M q0 S1 ∧
      3 * (Finset.univ.filter (fun mZ : BDLCZ2 M_Z => exportQZ pcode M v_q0 mZ ≠ 0)).card ≤
        4 * weightNetCQ2OnStar pcode M q0 S1 := by
    have h_valid := ((LocalCleaners.step pcode M).star_valid _ q0 hex).2
    rwa [weightNetCQ2OnStar_restrictCQ2_eq] at h_valid
  have h_le_syn := weightNetCQ2OnStar_le_syndromeWeightNat_restrictCQ2 pcode M q0 S1
  refine ⟨h_vq0_eq.1, ?_, h_vq0_eq.2, by omega⟩
  rw [map_add, restrictCQ2_add, h_vq0_eq.1]
  ext mZ
  exact zmod2_add_self _

/-- After the second stage no syndrome is left on the stars. -/
lemma restrictCQ2_syndrome_add_cleanStage2Q_eq_zero
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (hov : ∀ (x' : M_X) (z' : M_Z),
      (Finset.univ.filter (fun q' : Q => pcode.checkX x' q' ≠ 0 ∧ pcode.checkZ z' q' ≠ 0)).card ≤ 2)
    (h_conn : HasConnectedXLinks pcode)
    (h1 : BDLStepXQ pcode M → ZMod 2)
    (h1_cyl : ∀ x : M_X,
      restrictCX2 pcode M x (syndrome (dualCode (bdlCylinderStepX pcode M)) h1) = 0)
    (q0 : Q) :
    restrictCQ2 pcode M q0
      (syndrome (dualCode (bdlCylinderStepX pcode M))
        (h1 + cleanStage2Q pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h1))) = 0 := by
  let D_1 := dualCode (bdlCylinderStepX pcode M)
  let S1 := syndrome D_1 h1
  rw [map_add, restrictCQ2_add]
  have h_sum_syn : restrictCQ2 pcode M q0 (syndrome D_1 (cleanStage2Q pcode M S1)) =
      restrictCQ2 pcode M q0 (syndrome D_1 (cleanStarQ pcode M S1 q0)) := by
    ext mZ
    dsimp [cleanStage2Q]
    have h_map : syndrome D_1 (∑ q0' : Q, cleanStarQ pcode M S1 q0') =
        ∑ q0' : Q, syndrome D_1 (cleanStarQ pcode M S1 q0') := map_sum (syndrome D_1) _ _
    dsimp [restrictCQ2, restrictStepXMZ]
    split_ifs with hmZ
    · rw [h_map, Finset.sum_apply, Finset.sum_eq_single q0]
      · intro q0' _ hne
        have h_z := congr_fun (restrictCQ2_syndrome_eq_zero_of_support_ne pcode M q0 q0' hne
          (cleanStarQ pcode M S1 q0') (cleanStarQ_support pcode M S1 q0')) mZ
        dsimp [restrictCQ2, restrictStepXMZ] at h_z
        rw [ite_eq_left hmZ] at h_z
        exact h_z
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ q0))
    · rfl
  rw [h_sum_syn, (cleanStarQ_spec pcode M hov h_conn h1 h1_cyl q0).1]
  ext mZ
  exact zmod2_add_self _

/-- The second stage does not change the cylinders. -/
lemma cleanStage2Q_inl_eq_zero
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (S1 : BDLStepXMZ pcode M → ZMod 2) (qX : BDLCX1 pcode M) :
    cleanStage2Q pcode M S1 (Sum.inl qX) = 0 := by
  dsimp [cleanStage2Q]
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro q0 _
  by_contra h_nz
  obtain ⟨qQ, h_eq, _⟩ := cleanStarQ_support pcode M S1 q0 (Sum.inl qX) h_nz
  nomatch h_eq

/-- After both stages no syndrome is left on the cylinders. -/
lemma restrictCX2_syndrome_add_cleanTwoStageRX_eq_zero
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (hov : ∀ (x' : M_X) (z' : M_Z),
      (Finset.univ.filter (fun q' : Q => pcode.checkX x' q' ≠ 0 ∧ pcode.checkZ z' q' ≠ 0)).card ≤ 2)
    (h_conn : HasConnectedXLinks pcode)
    (h : BDLStepXQ pcode M → ZMod 2) (x : M_X) :
    restrictCX2 pcode M x
      (syndrome (dualCode (bdlCylinderStepX pcode M))
        (h + cleanTwoStageRX pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h))) = 0 := by
  let D_1 := dualCode (bdlCylinderStepX pcode M)
  let S := syndrome D_1 h
  let fX := cleanStage1X pcode M S
  let S1 := S + syndrome D_1 fX
  change restrictCX2 pcode M x (syndrome D_1 (h + (fX + cleanStage2Q pcode M S1))) = 0
  rw [← add_assoc, map_add, restrictCX2_add,
      restrictCX2_syndrome_add_cleanStage1X_eq_zero pcode M hov h_conn h x,
      restrictCX2_syndrome_eq_zero_of_support_Q pcode M x (cleanStage2Q pcode M S1)
        (cleanStage2Q_inl_eq_zero pcode M S1),
      add_zero]

/-- After both stages no syndrome is left on the stars. -/
lemma restrictCQ2_syndrome_add_cleanTwoStageRX_eq_zero
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (hov : ∀ (x' : M_X) (z' : M_Z),
      (Finset.univ.filter (fun q' : Q => pcode.checkX x' q' ≠ 0 ∧ pcode.checkZ z' q' ≠ 0)).card ≤ 2)
    (h_conn : HasConnectedXLinks pcode)
    (h : BDLStepXQ pcode M → ZMod 2) (q0 : Q) :
    restrictCQ2 pcode M q0
      (syndrome (dualCode (bdlCylinderStepX pcode M))
        (h + cleanTwoStageRX pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h))) = 0 := by
  let D_1 := dualCode (bdlCylinderStepX pcode M)
  let S := syndrome D_1 h
  let fX := cleanStage1X pcode M S
  let h1 := h + fX
  have h1_cyl : ∀ x : M_X, restrictCX2 pcode M x (syndrome D_1 h1) = 0 :=
    restrictCX2_syndrome_add_cleanStage1X_eq_zero pcode M hov h_conn h
  have h_S1 : S + syndrome D_1 fX = syndrome D_1 h1 := (map_add (syndrome D_1) h fX).symm
  change restrictCQ2 pcode M q0
    (syndrome D_1 (h + (fX + cleanStage2Q pcode M (S + syndrome D_1 fX)))) = 0
  rw [← add_assoc, h_S1]
  exact restrictCQ2_syndrome_add_cleanStage2Q_eq_zero pcode M hov h_conn h1 h1_cyl q0

end SharedBath
