/-
Copyright 2026 The Passive Quantum Memory Authors.
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in
compliance with the License. You may obtain a copy of the License at
https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software distributed under the License is
distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing permissions and limitations under the
License.

Adapted from `passive-quantum-memory`, file `ZeroSpilloverBallParityHelpers.lean` in
`Proofs/HierarchicalClusterDecoder`.
Changes: the lemmas hold for arbitrary local cleaners, and the comments are new.
-/
import SharedBath.CleanerContraction

/-!
# A closed part of a syndrome is cleaned by itself

Let `K` be a set of cylinders, stars and coarse checks. Suppose that no cleaner moves violated
checks into `K` or out of `K`. Then the part of a syndrome on `K` is cleaned in the same way as the
whole syndrome, and it is again the syndrome of a chain.
-/

noncomputable section

namespace SharedBath

open WeldedHierarchy WeldedHierarchy.BDLDecoder
open scoped Classical

/-- Restricting to `K` and then to one vertex `v` restricts to `v` if `v ∈ K`, and gives `0`
otherwise. -/
lemma restrictStepXMZ_singleton {Q M_Z M_X : Type} [Fintype Q] [DecidableEq Q] [Fintype M_Z]
    [DecidableEq M_Z] [Fintype M_X] [DecidableEq M_X] (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (v : TannerVertex Q M_Z M_X) (K : Finset (TannerVertex Q M_Z M_X))
    (S : BDLStepXMZ pcode M → ZMod 2) :
    restrictStepXMZ pcode M {v} (restrictStepXMZ pcode M K S) =
      if v ∈ K then restrictStepXMZ pcode M {v} S else 0 := by
  ext mZ
  by_cases hv : v ∈ K <;> by_cases hm : stepXMZOwnerTanner pcode M mZ = v <;>
    simp [restrictStepXMZ, hv, hm]

/-- The restriction to `K` keeps the syndrome on the cylinders in `K` and removes it on the others.
-/
lemma restrictCX2_restrictStepXMZ {Q M_Z M_X : Type} [Fintype Q] [DecidableEq Q] [Fintype M_Z]
    [DecidableEq M_Z] [Fintype M_X] [DecidableEq M_X] (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (K : Finset (TannerVertex Q M_Z M_X)) (S : BDLStepXMZ pcode M → ZMod 2) (x : M_X) :
    restrictCX2 pcode M x (restrictStepXMZ pcode M K S) =
      if inVX x ∈ K then restrictCX2 pcode M x S else 0 :=
  restrictStepXMZ_singleton pcode M _ K S

/-- The restriction to `K` keeps the syndrome on the stars in `K` and removes it on the others. -/
lemma restrictCQ2_restrictStepXMZ {Q M_Z M_X : Type} [Fintype Q] [DecidableEq Q] [Fintype M_Z]
    [DecidableEq M_Z] [Fintype M_X] [DecidableEq M_X] (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (K : Finset (TannerVertex Q M_Z M_X)) (S : BDLStepXMZ pcode M → ZMod 2) (q0 : Q) :
    restrictCQ2 pcode M q0 (restrictStepXMZ pcode M K S) =
      if inVQ q0 ∈ K then restrictCQ2 pcode M q0 S else 0 :=
  restrictStepXMZ_singleton pcode M _ K S

variable [LocalCleaners] {Q M_Z M_X : Type} [Fintype Q] [DecidableEq Q] [Fintype M_Z]
  [DecidableEq M_Z] [Fintype M_X] [DecidableEq M_X]

/-- If the cleaned syndrome of `C1` is the coarse syndrome `c0` on each layer, and `c0` is the
syndrome of `e0`, then `C1` is the syndrome of the cleaner plus the lift of `e0`. -/
theorem syndrome_cleanTwoStageRX_add_liftCylinderLX_eq
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (C1 : BDLStepXMZ pcode M → ZMod 2) (c0 : M_Z → ZMod 2) (e0 : Q → ZMod 2)
    (h_clean : C1 + syndrome (dualCode (bdlCylinderStepX pcode M)) (cleanTwoStageRX pcode M C1) =
      embedCoarseStepXMZ pcode M c0)
    (he0 : syndrome (dualCode pcode) e0 = c0) :
    syndrome (dualCode (bdlCylinderStepX pcode M))
      (cleanTwoStageRX pcode M C1 + liftCylinderLX pcode M e0) = C1 := by
  rw [map_add, syndrome_dual_liftCylinderLX_eq_embedCoarse, he0]
  ext mZ
  have hm := congr_fun h_clean mZ
  simp only [Pi.add_apply] at hm ⊢
  have h2 := zmod2_add_self
    (syndrome (dualCode (bdlCylinderStepX pcode M)) (cleanTwoStageRX pcode M C1) mZ)
  linear_combination -hm + h2

/-- If `e0` has the coarse syndrome of `C1`, and `C1` is the syndrome of a chain, then `C1` is the
syndrome of the cleaner plus the lift of `e0`. -/
theorem syndrome_intactCluster_cleanTwoStageRX_add_liftCylinderLX_eq
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (hov : ∀ (x' : M_X) (z' : M_Z),
      (Finset.univ.filter (fun q' : Q => pcode.checkX x' q' ≠ 0 ∧ pcode.checkZ z' q' ≠ 0)).card ≤ 2)
    (hq_z : ∀ q, ∃ z, pcode.checkZ z q ≠ 0)
    (h_conn : HasConnectedXLinks pcode)
    (h : BDLStepXQ pcode M → ZMod 2) (e0 : Q → ZMod 2)
    (he0 : syndrome (dualCode pcode) e0 =
      rxCleanedCoarseSyndrome pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h)) :
    let C1 := syndrome (dualCode (bdlCylinderStepX pcode M)) h
    syndrome (dualCode (bdlCylinderStepX pcode M))
      (cleanTwoStageRX pcode M C1 + liftCylinderLX pcode M e0) = C1 := by
  intro C1
  exact syndrome_cleanTwoStageRX_add_liftCylinderLX_eq pcode M C1
    (rxCleanedCoarseSyndrome pcode M C1) e0
    (rxCleanedCoarseProj_syndrome_eq pcode M hov hq_z h_conn h).2 he0

/-- The cleaner of a cylinder for the part of a syndrome on `K`: it is the cleaner for the whole
syndrome if the cylinder is in `K`, and zero otherwise. -/
private lemma cleanCylinderX_restrictStepXMZ
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (K : Finset (TannerVertex Q M_Z M_X)) (S : BDLStepXMZ pcode M → ZMod 2) (x : M_X) :
    cleanCylinderX pcode M (restrictStepXMZ pcode M K S) x =
      if inVX x ∈ K then cleanCylinderX pcode M S x else 0 := by
  by_cases hx : inVX x ∈ K
  · rw [ite_eq_left hx]
    apply cleanCylinderX_congr
    rw [restrictCX2_restrictStepXMZ, ite_eq_left hx]
  · rw [ite_eq_right hx]
    apply cleanCylinderX_eq_zero_of_restrictCX2_eq_zero
    rw [restrictCX2_restrictStepXMZ, ite_eq_right hx]

/-- After the first stage, the part of the syndrome on `K` has the same values on the stars in `K`
as the whole syndrome, and it has no values on the other stars. -/
private lemma restrictCQ2_stage1_restrictStepXMZ
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (K : Finset (TannerVertex Q M_Z M_X)) (S : BDLStepXMZ pcode M → ZMod 2)
    (hK_Q_to_X : ∀ q0 : Q, ∀ x : M_X,
      inVQ q0 ∈ K → pcode.checkX x q0 ≠ 0 →
      restrictCQ2 pcode M q0
        (syndrome (dualCode (bdlCylinderStepX pcode M)) (cleanCylinderX pcode M S x)) ≠ 0 →
      inVX x ∈ K)
    (hK_X_to_Q : ∀ x : M_X, ∀ q0 : Q,
      inVX x ∈ K → pcode.checkX x q0 ≠ 0 →
      restrictCQ2 pcode M q0
        (syndrome (dualCode (bdlCylinderStepX pcode M)) (cleanCylinderX pcode M S x)) ≠ 0 →
      inVQ q0 ∈ K)
    (q0 : Q) :
    let D_1 := dualCode (bdlCylinderStepX pcode M)
    let S_K := restrictStepXMZ pcode M K S
    restrictCQ2 pcode M q0 (S_K + syndrome D_1 (cleanStage1X pcode M S_K)) =
      if inVQ q0 ∈ K then
        restrictCQ2 pcode M q0 (S + syndrome D_1 (cleanStage1X pcode M S))
      else 0 := by
  intro D_1 S_K
  have h_term : ∀ x : M_X,
      restrictCQ2 pcode M q0 (syndrome D_1 (cleanCylinderX pcode M S_K x)) =
        if inVQ q0 ∈ K then
          restrictCQ2 pcode M q0 (syndrome D_1 (cleanCylinderX pcode M S x))
        else 0 := by
    intro x
    dsimp only [S_K]
    rw [cleanCylinderX_restrictStepXMZ]
    by_cases hq : inVQ q0 ∈ K
    · rw [ite_eq_left hq]
      by_cases hx : inVX x ∈ K
      · rw [ite_eq_left hx]
      · rw [ite_eq_right hx, map_zero]
        have h0 : restrictCQ2 pcode M q0 0 = 0 := by
          ext mZ; dsimp only [restrictCQ2, restrictStepXMZ, Pi.zero_apply]; exact ite_self _
        rw [h0]
        symm
        by_contra h_nz
        have h_chk : pcode.checkX x q0 ≠ 0 := by
          intro h_chk0
          exact h_nz (restrictCQ2_syndrome_eq_zero_of_support_cyl_checkX_eq_zero pcode M x q0 h_chk0
            (cleanCylinderX pcode M S x) (cleanCylinderX_support pcode M S x))
        exact hx (hK_Q_to_X q0 x hq h_chk h_nz)
    · rw [ite_eq_right hq]
      by_cases hx : inVX x ∈ K
      · rw [ite_eq_left hx]
        by_contra h_nz
        have h_chk : pcode.checkX x q0 ≠ 0 := by
          intro h_chk0
          exact h_nz (restrictCQ2_syndrome_eq_zero_of_support_cyl_checkX_eq_zero pcode M x q0 h_chk0
            (cleanCylinderX pcode M S x) (cleanCylinderX_support pcode M S x))
        exact hq (hK_X_to_Q x q0 hx h_chk h_nz)
      · rw [ite_eq_right hx, map_zero]
        ext mZ; dsimp only [restrictCQ2, restrictStepXMZ, Pi.zero_apply]; exact ite_self _
  have h_sum : restrictCQ2 pcode M q0 (syndrome D_1 (cleanStage1X pcode M S_K)) =
      if inVQ q0 ∈ K then
        restrictCQ2 pcode M q0 (syndrome D_1 (cleanStage1X pcode M S))
      else 0 := by
    by_cases hq : inVQ q0 ∈ K
    · rw [ite_eq_left hq]
      dsimp only [cleanStage1X]
      rw [map_sum (syndrome D_1), map_sum (syndrome D_1)]
      ext mZ
      dsimp only [restrictCQ2, restrictStepXMZ]
      split_ifs with hmZ
      · rw [Finset.sum_apply, Finset.sum_apply]
        apply Finset.sum_congr rfl; intro x _
        have ht := congr_fun (h_term x) mZ
        rw [ite_eq_left hq] at ht
        dsimp only [restrictCQ2, restrictStepXMZ] at ht
        rw [ite_eq_left hmZ, ite_eq_left hmZ] at ht
        exact ht
      · rfl
    · rw [ite_eq_right hq]
      dsimp only [cleanStage1X]
      rw [map_sum (syndrome D_1)]
      ext mZ
      dsimp only [restrictCQ2, restrictStepXMZ, Pi.zero_apply]
      split_ifs with hmZ
      · rw [Finset.sum_apply]
        apply Finset.sum_eq_zero; intro x _
        have ht := congr_fun (h_term x) mZ
        rw [ite_eq_right hq] at ht
        dsimp only [restrictCQ2, restrictStepXMZ, Pi.zero_apply] at ht
        rw [ite_eq_left hmZ] at ht
        exact ht
      · rfl
  rw [restrictCQ2_add, h_sum]
  dsimp only [S_K]
  rw [restrictCQ2_restrictStepXMZ]
  by_cases hq : inVQ q0 ∈ K
  · rw [ite_eq_left hq, ite_eq_left hq, ite_eq_left hq, restrictCQ2_add]
  · rw [ite_eq_right hq, ite_eq_right hq, ite_eq_right hq, add_zero]

/-- The cleaner of a star in the second stage for the part of a syndrome on `K`: it is the cleaner
for the whole syndrome if the star is in `K`, and zero otherwise. -/
private lemma cleanStarQ_stage1_restrictStepXMZ
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (K : Finset (TannerVertex Q M_Z M_X)) (S : BDLStepXMZ pcode M → ZMod 2)
    (hK_Q_to_X : ∀ q0 : Q, ∀ x : M_X,
      inVQ q0 ∈ K → pcode.checkX x q0 ≠ 0 →
      restrictCQ2 pcode M q0
        (syndrome (dualCode (bdlCylinderStepX pcode M)) (cleanCylinderX pcode M S x)) ≠ 0 →
      inVX x ∈ K)
    (hK_X_to_Q : ∀ x : M_X, ∀ q0 : Q,
      inVX x ∈ K → pcode.checkX x q0 ≠ 0 →
      restrictCQ2 pcode M q0
        (syndrome (dualCode (bdlCylinderStepX pcode M)) (cleanCylinderX pcode M S x)) ≠ 0 →
      inVQ q0 ∈ K)
    (q0 : Q) :
    let D_1 := dualCode (bdlCylinderStepX pcode M)
    let S_K := restrictStepXMZ pcode M K S
    cleanStarQ pcode M (S_K + syndrome D_1 (cleanStage1X pcode M S_K)) q0 =
      if inVQ q0 ∈ K then
        cleanStarQ pcode M (S + syndrome D_1 (cleanStage1X pcode M S)) q0
      else 0 := by
  intro D_1 S_K
  have h_r := restrictCQ2_stage1_restrictStepXMZ pcode M K S hK_Q_to_X hK_X_to_Q q0
  by_cases hq : inVQ q0 ∈ K
  · rw [ite_eq_left hq]
    apply cleanStarQ_congr
    dsimp only [D_1, S_K] at h_r ⊢
    rw [h_r, ite_eq_left hq]
  · rw [ite_eq_right hq]
    apply cleanStarQ_eq_zero_of_restrictCQ2_eq_zero
    dsimp only [D_1, S_K] at h_r ⊢
    rw [h_r, ite_eq_right hq]

/-- After both stages, the part of the syndrome on `K` has the same values on the coarse checks in
`K` as the whole syndrome, and it has no values on the other coarse checks. -/
lemma cleanTwoStageRX_restrictStepXMZ_cz2_eq
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (hov : ∀ (x' : M_X) (z' : M_Z),
      (Finset.univ.filter (fun q' : Q => pcode.checkX x' q' ≠ 0 ∧ pcode.checkZ z' q' ≠ 0)).card ≤ 2)
    (hq_z : ∀ q0 : Q, ∃ z0 : M_Z, pcode.checkZ z0 q0 ≠ 0)
    (h_conn : HasConnectedXLinks pcode)
    (K : Finset (TannerVertex Q M_Z M_X))
    (h : BDLStepXQ pcode M → ZMod 2)
    (hK_Z_to_Q : ∀ z0 : M_Z, ∀ q0 : Q,
      inVZ z0 ∈ K → pcode.checkZ z0 q0 ≠ 0 →
      (∃ b : Fin 3, exportQZ pcode M
        (cleanStarQ pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h +
          syndrome (dualCode (bdlCylinderStepX pcode M))
            (cleanStage1X pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h))) q0)
        (z0, b) ≠ 0) →
      inVQ q0 ∈ K)
    (hK_Q_to_X : ∀ q0 : Q, ∀ x : M_X,
      inVQ q0 ∈ K → pcode.checkX x q0 ≠ 0 →
      restrictCQ2 pcode M q0
        (syndrome (dualCode (bdlCylinderStepX pcode M))
          (cleanCylinderX pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h) x)) ≠ 0 →
      inVX x ∈ K)
    (hK_X_to_Q : ∀ x : M_X, ∀ q0 : Q,
      inVX x ∈ K → pcode.checkX x q0 ≠ 0 →
      restrictCQ2 pcode M q0
        (syndrome (dualCode (bdlCylinderStepX pcode M))
          (cleanCylinderX pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h) x)) ≠ 0 →
      inVQ q0 ∈ K)
    (hK_Q_to_Z : ∀ q0 : Q, ∀ z0 : M_Z,
      inVQ q0 ∈ K → pcode.checkZ z0 q0 ≠ 0 →
      (∃ b : Fin 3, exportQZ pcode M
        (cleanStarQ pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h +
          syndrome (dualCode (bdlCylinderStepX pcode M))
            (cleanStage1X pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h))) q0)
        (z0, b) ≠ 0) →
      inVZ z0 ∈ K)
    (z0 : M_Z) (b : Fin 3) :
    let D_1 := dualCode (bdlCylinderStepX pcode M)
    let S := syndrome D_1 h
    let S_K := restrictStepXMZ pcode M K S
    (S_K + syndrome D_1 (cleanTwoStageRX pcode M S_K)) (Sum.inr (Sum.inr (z0, b))) =
      if inVZ z0 ∈ K then rxCleanedCoarseSyndrome pcode M S z0 else 0 := by
  intro D_1 S S_K
  let S1 := S + syndrome D_1 (cleanStage1X pcode M S)
  let S1_K := S_K + syndrome D_1 (cleanStage1X pcode M S_K)
  have h_exp_K : (S_K + syndrome D_1 (cleanTwoStageRX pcode M S_K)) (Sum.inr (Sum.inr (z0, b))) =
      S_K (Sum.inr (Sum.inr (z0, b))) +
        ∑ q0 : Q, exportQZ pcode M (cleanStarQ pcode M S1_K q0) (z0, b) := by
    change S_K (Sum.inr (Sum.inr (z0, b))) +
      syndrome D_1 (cleanStage1X pcode M S_K + cleanStage2Q pcode M S1_K)
        (Sum.inr (Sum.inr (z0, b))) = _
    rw [map_add, Pi.add_apply, syndrome_cleanStage1X_cz2_eq_zero, zero_add]
    congr 1
    dsimp [cleanStage2Q]
    rw [map_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl; intro q0 _
    unfold exportQZ
    rw [splitStepXQ_Q_cleanStarQ]
  have h_exp_all : (S + syndrome D_1 (cleanTwoStageRX pcode M S)) (Sum.inr (Sum.inr (z0, b))) =
      S (Sum.inr (Sum.inr (z0, b))) +
        ∑ q0 : Q, exportQZ pcode M (cleanStarQ pcode M S1 q0) (z0, b) := by
    change S (Sum.inr (Sum.inr (z0, b))) +
      syndrome D_1 (cleanStage1X pcode M S + cleanStage2Q pcode M S1)
        (Sum.inr (Sum.inr (z0, b))) = _
    rw [map_add, Pi.add_apply, syndrome_cleanStage1X_cz2_eq_zero, zero_add]
    congr 1
    dsimp [cleanStage2Q]
    rw [map_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl; intro q0 _
    unfold exportQZ
    rw [splitStepXQ_Q_cleanStarQ]
  rw [h_exp_K]
  by_cases hz : inVZ z0 ∈ K
  · rw [ite_eq_left hz]
    have h_sk : S_K (Sum.inr (Sum.inr (z0, b))) = S (Sum.inr (Sum.inr (z0, b))) := by
      have hz' : stepXMZOwnerTanner pcode M (Sum.inr (Sum.inr (z0, b))) ∈ K := hz
      dsimp [S_K, restrictStepXMZ]
      rw [ite_eq_left hz']
    have h_sum_eq : (∑ q0 : Q, exportQZ pcode M (cleanStarQ pcode M S1_K q0) (z0, b)) =
        ∑ q0 : Q, exportQZ pcode M (cleanStarQ pcode M S1 q0) (z0, b) := by
      apply Finset.sum_congr rfl; intro q0 _
      have h_star_q0 := cleanStarQ_stage1_restrictStepXMZ pcode M K S hK_Q_to_X hK_X_to_Q q0
      dsimp [D_1, S_K, S1, S1_K] at h_star_q0 ⊢
      rw [h_star_q0]
      by_cases hq : inVQ q0 ∈ K
      · rw [ite_eq_left hq]
      · rw [ite_eq_right hq]
        have h_exp0 : exportQZ pcode M 0 (z0, b) = 0 := by
          rw [exportQZ_apply]; exact Finset.sum_eq_zero (fun _ _ => mul_zero _)
        rw [h_exp0]
        symm
        by_contra h_nz
        have h_chk : pcode.checkZ z0 q0 ≠ 0 :=
          checkZ_ne_zero_of_exportQZ_cleanStarQ_ne_zero pcode M S1 q0 z0 b h_nz
        exact hq (hK_Z_to_Q z0 q0 hz h_chk ⟨b, h_nz⟩)
    rw [h_sk, h_sum_eq, ← h_exp_all]
    have h_s2 := congr_fun (rxCleanedCoarseProj_syndrome_eq pcode M hov hq_z h_conn h).2
      (Sum.inr (Sum.inr (z0, b)))
    dsimp [embedCoarseStepXMZ] at h_s2
    exact h_s2
  · rw [ite_eq_right hz]
    have h_sk : S_K (Sum.inr (Sum.inr (z0, b))) = 0 := by
      have hz' : stepXMZOwnerTanner pcode M (Sum.inr (Sum.inr (z0, b))) ∉ K := hz
      dsimp [S_K, restrictStepXMZ]
      rw [ite_eq_right hz']
    rw [h_sk, zero_add]
    apply Finset.sum_eq_zero; intro q0 _
    have h_star_q0 := cleanStarQ_stage1_restrictStepXMZ pcode M K S hK_Q_to_X hK_X_to_Q q0
    dsimp [D_1, S_K, S1, S1_K] at h_star_q0 ⊢
    rw [h_star_q0]
    by_cases hq : inVQ q0 ∈ K
    · rw [ite_eq_left hq]
      by_contra h_nz
      have h_chk : pcode.checkZ z0 q0 ≠ 0 :=
        checkZ_ne_zero_of_exportQZ_cleanStarQ_ne_zero pcode M S1 q0 z0 b h_nz
      exact hz (hK_Q_to_Z q0 z0 hq h_chk ⟨b, h_nz⟩)
    · rw [ite_eq_right hq, exportQZ_apply]
      exact Finset.sum_eq_zero (fun _ _ => mul_zero _)

/-- The part of a syndrome on a closed set `K`: the cleaned syndrome is its coarse syndrome on each
layer, the weight contracts by `16/27`, and a preimage of the coarse syndrome gives a preimage of
the part. -/
theorem dual_cleaner_isolated_component_coboundary_eq
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (hov : ∀ (x' : M_X) (z' : M_Z),
      (Finset.univ.filter (fun q' : Q => pcode.checkX x' q' ≠ 0 ∧ pcode.checkZ z' q' ≠ 0)).card ≤ 2)
    (hq_z : ∀ q0 : Q, ∃ z0 : M_Z, pcode.checkZ z0 q0 ≠ 0)
    (h_conn : HasConnectedXLinks pcode)
    (K : Finset (TannerVertex Q M_Z M_X))
    (h : BDLStepXQ pcode M → ZMod 2)
    (hK_Z_to_Q : ∀ z0 : M_Z, ∀ q0 : Q,
      inVZ z0 ∈ K → pcode.checkZ z0 q0 ≠ 0 →
      (∃ b : Fin 3, exportQZ pcode M
        (cleanStarQ pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h +
          syndrome (dualCode (bdlCylinderStepX pcode M))
            (cleanStage1X pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h))) q0)
        (z0, b) ≠ 0) →
      inVQ q0 ∈ K)
    (hK_Q_to_X : ∀ q0 : Q, ∀ x : M_X,
      inVQ q0 ∈ K → pcode.checkX x q0 ≠ 0 →
      restrictCQ2 pcode M q0
        (syndrome (dualCode (bdlCylinderStepX pcode M))
          (cleanCylinderX pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h) x)) ≠ 0 →
      inVX x ∈ K)
    (hK_X_to_Q : ∀ x : M_X, ∀ q0 : Q,
      inVX x ∈ K → pcode.checkX x q0 ≠ 0 →
      restrictCQ2 pcode M q0
        (syndrome (dualCode (bdlCylinderStepX pcode M))
          (cleanCylinderX pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h) x)) ≠ 0 →
      inVQ q0 ∈ K)
    (hK_Q_to_Z : ∀ q0 : Q, ∀ z0 : M_Z,
      inVQ q0 ∈ K → pcode.checkZ z0 q0 ≠ 0 →
      (∃ b : Fin 3, exportQZ pcode M
        (cleanStarQ pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h +
          syndrome (dualCode (bdlCylinderStepX pcode M))
            (cleanStage1X pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h))) q0)
        (z0, b) ≠ 0) →
      inVZ z0 ∈ K)
    (_hK_compl_X_to_Q : ∀ x : M_X, ∀ q0 : Q,
      inVX x ∉ K → pcode.checkX x q0 ≠ 0 →
      restrictCQ2 pcode M q0
        (syndrome (dualCode (bdlCylinderStepX pcode M))
          (cleanCylinderX pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h) x)) ≠ 0 →
      inVQ q0 ∉ K)
    (_hK_compl_Q_to_Z : ∀ q0 : Q, ∀ z0 : M_Z,
      inVQ q0 ∉ K → pcode.checkZ z0 q0 ≠ 0 →
      (∃ b : Fin 3, exportQZ pcode M
        (cleanStarQ pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h +
          syndrome (dualCode (bdlCylinderStepX pcode M))
            (cleanStage1X pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h))) q0)
        (z0, b) ≠ 0) →
      inVZ z0 ∉ K) :
    let D_1 := dualCode (bdlCylinderStepX pcode M)
    let S := syndrome D_1 h
    let S_K := restrictStepXMZ pcode M K S
    (S_K + syndrome D_1 (cleanTwoStageRX pcode M S_K) =
      embedCoarseStepXMZ pcode M (rxCleanedCoarseSyndrome pcode M S_K)) ∧
    (27 * (Finset.univ.filter (fun z0 : M_Z => rxCleanedCoarseSyndrome pcode M S_K z0 ≠ 0)).card ≤
      16 * syndromeWeightNat S_K) ∧
    (∀ e0 : Q → ZMod 2,
      syndrome (dualCode pcode) e0 = rxCleanedCoarseSyndrome pcode M S_K →
      syndrome D_1 (cleanTwoStageRX pcode M S_K + liftCylinderLX pcode M e0) = S_K) := by
  intro D_1 S S_K
  let S1 := S + syndrome D_1 (cleanStage1X pcode M S)
  let S1_K := S_K + syndrome D_1 (cleanStage1X pcode M S_K)
  have h_s2_cz : ∀ (z0 : M_Z) (b : Fin 3),
      (S_K + syndrome D_1 (cleanTwoStageRX pcode M S_K)) (Sum.inr (Sum.inr (z0, b))) =
        if inVZ z0 ∈ K then rxCleanedCoarseSyndrome pcode M S z0 else 0 :=
    cleanTwoStageRX_restrictStepXMZ_cz2_eq pcode M hov hq_z h_conn K h
      hK_Z_to_Q hK_Q_to_X hK_X_to_Q hK_Q_to_Z
  have h_part1 : S_K + syndrome D_1 (cleanTwoStageRX pcode M S_K) =
      embedCoarseStepXMZ pcode M (rxCleanedCoarseSyndrome pcode M S_K) := by
    ext mZ
    rcases mZ with mZX | ⟨mZQ | ⟨z0, b⟩⟩
    · dsimp [embedCoarseStepXMZ]
      let x := cX2OwnerX pcode M mZX
      have h_x : restrictCX2 pcode M x (S_K + syndrome D_1 (cleanTwoStageRX pcode M S_K)) = 0 := by
        change restrictCX2 pcode M x
          (S_K + syndrome D_1 (cleanStage1X pcode M S_K + cleanStage2Q pcode M S1_K)) = 0
        rw [map_add, ← add_assoc, restrictCX2_add,
            restrictCX2_syndrome_eq_zero_of_support_Q pcode M x (cleanStage2Q pcode M S1_K)
              (cleanStage2Q_inl_eq_zero pcode M S1_K),
            add_zero, restrictCX2_add]
        have h_sum_syn : restrictCX2 pcode M x (syndrome D_1 (cleanStage1X pcode M S_K)) =
            restrictCX2 pcode M x (syndrome D_1 (cleanCylinderX pcode M S_K x)) := by
          ext mZ'
          dsimp [cleanStage1X, restrictCX2, restrictStepXMZ]
          split_ifs with hmZ'
          · rw [map_sum, Finset.sum_apply, Finset.sum_eq_single x]
            · intro x' _ hne
              have h_z := congr_fun (restrictCX2_syndrome_eq_zero_of_support_ne pcode M x x' hne
                (cleanCylinderX pcode M S_K x') (cleanCylinderX_support pcode M S_K x')) mZ'
              dsimp [restrictCX2, restrictStepXMZ] at h_z
              rw [ite_eq_left hmZ'] at h_z
              exact h_z
            · intro h_abs; exact False.elim (h_abs (Finset.mem_univ x))
          · rfl
        rw [h_sum_syn, restrictCX2_restrictStepXMZ, cleanCylinderX_restrictStepXMZ]
        by_cases hx : inVX x ∈ K
        · rw [ite_eq_left hx, ite_eq_left hx, (cleanCylinderX_spec pcode M hov h_conn h x).1]
          ext mZ'; exact zmod2_add_self _
        · rw [ite_eq_right hx, ite_eq_right hx, map_zero, zero_add]
          ext mZ'; dsimp [restrictCX2, restrictStepXMZ]; exact ite_self _
      have h_at := congr_fun h_x (Sum.inl mZX)
      dsimp [restrictCX2, restrictStepXMZ] at h_at
      have hm : stepXMZOwnerTanner pcode M (Sum.inl mZX) ∈ ({inVX x} : Finset _) :=
        Finset.mem_singleton_self _
      rw [ite_eq_left hm] at h_at
      exact h_at
    · dsimp [embedCoarseStepXMZ]
      let q0 := cQ2OwnerQ pcode M mZQ
      have h_q : restrictCQ2 pcode M q0 (S_K + syndrome D_1 (cleanTwoStageRX pcode M S_K)) = 0 := by
        change restrictCQ2 pcode M q0
          (S_K + syndrome D_1 (cleanStage1X pcode M S_K + cleanStage2Q pcode M S1_K)) = 0
        rw [map_add, ← add_assoc, restrictCQ2_add]
        have h_sum_syn : restrictCQ2 pcode M q0 (syndrome D_1 (cleanStage2Q pcode M S1_K)) =
            restrictCQ2 pcode M q0 (syndrome D_1 (cleanStarQ pcode M S1_K q0)) := by
          ext mZ'
          dsimp [cleanStage2Q, restrictCQ2, restrictStepXMZ]
          split_ifs with hmZ'
          · rw [map_sum, Finset.sum_apply, Finset.sum_eq_single q0]
            · intro q0' _ hne
              have h_z := congr_fun (restrictCQ2_syndrome_eq_zero_of_support_ne pcode M q0 q0' hne
                (cleanStarQ pcode M S1_K q0') (cleanStarQ_support pcode M S1_K q0')) mZ'
              dsimp [restrictCQ2, restrictStepXMZ] at h_z
              rw [ite_eq_left hmZ'] at h_z
              exact h_z
            · intro h_abs; exact False.elim (h_abs (Finset.mem_univ q0))
          · rfl
        have h_r := restrictCQ2_stage1_restrictStepXMZ pcode M K S hK_Q_to_X hK_X_to_Q q0
        have h_s := cleanStarQ_stage1_restrictStepXMZ pcode M K S hK_Q_to_X hK_X_to_Q q0
        dsimp [D_1, S_K, S1, S1_K] at h_r h_s ⊢
        rw [h_sum_syn, h_r, h_s]
        by_cases hq : inVQ q0 ∈ K
        · rw [ite_eq_left hq, ite_eq_left hq]
          have h1_cyl : ∀ x : M_X,
              restrictCX2 pcode M x (syndrome D_1 (h + cleanStage1X pcode M S)) = 0 :=
            restrictCX2_syndrome_add_cleanStage1X_eq_zero pcode M hov h_conn h
          have h_s1_eq : S + syndrome D_1 (cleanStage1X pcode M S) =
              syndrome D_1 (h + cleanStage1X pcode M S) :=
            (map_add (syndrome D_1) h (cleanStage1X pcode M S)).symm
          rw [h_s1_eq,
            (cleanStarQ_spec pcode M hov h_conn (h + cleanStage1X pcode M S) h1_cyl q0).1]
          ext mZ'; exact zmod2_add_self _
        · rw [ite_eq_right hq, ite_eq_right hq, map_zero, zero_add]
          ext mZ'; dsimp [restrictCQ2, restrictStepXMZ]; exact ite_self _
      have h_at := congr_fun h_q (Sum.inr (Sum.inl mZQ))
      dsimp [restrictCQ2, restrictStepXMZ] at h_at
      have hm : stepXMZOwnerTanner pcode M (Sum.inr (Sum.inl mZQ)) ∈ ({inVQ q0} : Finset _) :=
        Finset.mem_singleton_self _
      rw [ite_eq_left hm] at h_at
      exact h_at
    · dsimp only [embedCoarseStepXMZ, rxCleanedCoarseSyndrome]
      change (S_K + syndrome D_1 (cleanTwoStageRX pcode M S_K)) (Sum.inr (Sum.inr (z0, b))) =
        (S_K + syndrome D_1 (cleanTwoStageRX pcode M S_K)) (Sum.inr (Sum.inr (z0, 0)))
      rw [h_s2_cz z0 b, h_s2_cz z0 0]
  have h_filter_eq :
      Finset.univ.filter (fun z0 : M_Z => rxCleanedCoarseSyndrome pcode M S_K z0 ≠ 0) =
        activeCoarseZInK pcode M K S := by
    ext z0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, activeCoarseZInK]
    have h0 := h_s2_cz z0 0
    change rxCleanedCoarseSyndrome pcode M S_K z0 =
      (if inVZ z0 ∈ K then rxCleanedCoarseSyndrome pcode M S z0 else 0) at h0
    rw [h0]
    by_cases hz : inVZ z0 ∈ K <;> simp [hz]
  refine ⟨h_part1, ?_, ?_⟩
  · rw [h_filter_eq]
    exact rxCleanedCoarseSyndrome_component_contraction pcode M hov hq_z h_conn K S ⟨h, rfl⟩
      hK_Z_to_Q hK_Q_to_X
  · intro e0 he0
    exact syndrome_cleanTwoStageRX_add_liftCylinderLX_eq pcode M S_K
      (rxCleanedCoarseSyndrome pcode M S_K) e0 h_part1 he0

/-- No cleaner for the syndrome `S` moves violated checks into `K` or out of `K`. -/
def IsCleanerClosedTannerComponent
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (K : Finset (TannerVertex Q M_Z M_X)) (S : BDLStepXMZ pcode M → ZMod 2) : Prop :=
  (∀ z0 : M_Z, ∀ q0 : Q,
    inVZ z0 ∈ K → pcode.checkZ z0 q0 ≠ 0 →
    (∃ b : Fin 3, exportQZ pcode M
      (cleanStarQ pcode M (S + syndrome (dualCode (bdlCylinderStepX pcode M))
        (cleanStage1X pcode M S)) q0) (z0, b) ≠ 0) →
    inVQ q0 ∈ K) ∧
  (∀ q0 : Q, ∀ x : M_X,
    inVQ q0 ∈ K → pcode.checkX x q0 ≠ 0 →
    restrictCQ2 pcode M q0
      (syndrome (dualCode (bdlCylinderStepX pcode M)) (cleanCylinderX pcode M S x)) ≠ 0 →
    inVX x ∈ K) ∧
  (∀ x : M_X, ∀ q0 : Q,
    inVX x ∈ K → pcode.checkX x q0 ≠ 0 →
    restrictCQ2 pcode M q0
      (syndrome (dualCode (bdlCylinderStepX pcode M)) (cleanCylinderX pcode M S x)) ≠ 0 →
    inVQ q0 ∈ K) ∧
  (∀ q0 : Q, ∀ z0 : M_Z,
    inVQ q0 ∈ K → pcode.checkZ z0 q0 ≠ 0 →
    (∃ b : Fin 3, exportQZ pcode M
      (cleanStarQ pcode M (S + syndrome (dualCode (bdlCylinderStepX pcode M))
        (cleanStage1X pcode M S)) q0) (z0, b) ≠ 0) →
    inVZ z0 ∈ K)

/-- `c1` is the part of the syndrome of a chain on a closed set `K`, its coarse syndrome is `c0`,
and the weight contracts by `16/27`. -/
def IsDualCylinderClusterStep
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (c0 : M_Z → ZMod 2) (c1 : BDLStepXMZ pcode M → ZMod 2) : Prop :=
  ∃ (h : BDLStepXQ pcode M → ZMod 2) (K : Finset (TannerVertex Q M_Z M_X)),
    IsCleanerClosedTannerComponent pcode M K (syndrome (dualCode (bdlCylinderStepX pcode M)) h) ∧
    c1 = restrictStepXMZ pcode M K (syndrome (dualCode (bdlCylinderStepX pcode M)) h) ∧
    rxCleanedCoarseSyndrome pcode M c1 = c0 ∧
    27 * syndromeWeightNat c0 ≤ 16 * syndromeWeightNat c1

end SharedBath
