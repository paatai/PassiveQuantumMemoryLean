/-
Copyright 2026 The Passive Quantum Memory Authors.
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in
compliance with the License. You may obtain a copy of the License at
https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software distributed under the License is
distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing permissions and limitations under the
License.

Adapted from `passive-quantum-memory`, file `DecodedLogicalCommutation.lean` in
`Proofs/HierarchicalClusterDecoder`.
Changes: the lemmas hold for arbitrary local cleaners, and the comments are new.
-/
import SharedBath.CleanerContraction
import Proofs.HierarchicalClusterDecoder.DecodedLogicalCommutation

/-!
# A cleaned step is local

A coarse qubit after a cleaned step depends on the fine chain near this qubit only. So two chains
that agree outside a ball have coarse chains that agree outside a slightly larger ball.
-/

noncomputable section

namespace SharedBath

open WeldedHierarchy WeldedHierarchy.BDLDecoder
open scoped Classical

variable [LocalCleaners] {Q M_Z M_X : Type} [Fintype Q] [DecidableEq Q] [Fintype M_Z]
  [DecidableEq M_Z] [Fintype M_X] [DecidableEq M_X]

/-- The coarse chain at the qubit `q0` depends on the values of the fine chain on the star `q0` and
on the cylinders of the `X`-checks that contain `q0`. -/
theorem rxCleanedCoarseProj_eq_of_local_eq
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (h h' : BDLStepXQ pcode M → ZMod 2) (q0 : Q)
    (hh_star : ∀ qQ : BDLCQ1 pcode M, cQ1OwnerQ pcode M qQ = q0 →
      h (Sum.inr qQ) = h' (Sum.inr qQ))
    (hh_cyl : ∀ x : M_X, pcode.checkX x q0 ≠ 0 →
      ∀ qX : BDLCX1 pcode M, cX1OwnerX pcode M qX = x →
        h (Sum.inl qX) = h' (Sum.inl qX)) :
    rxCleanedCoarseProj pcode M h q0 = rxCleanedCoarseProj pcode M h' q0 := by
  let D_1 := dualCode (bdlCylinderStepX pcode M)
  let S := syndrome D_1 h
  let S' := syndrome D_1 h'
  have hS_cyl : ∀ x : M_X, pcode.checkX x q0 ≠ 0 →
      restrictCX2 pcode M x S = restrictCX2 pcode M x S' := by
    intro x hx; ext mZ; dsimp [restrictCX2, restrictStepXMZ]; split_ifs with hmZ
    · rcases mZ with mZX | (mZQ | mZZ)
      · dsimp [stepXMZOwnerTanner, inVX] at hmZ
        rw [Finset.mem_singleton, Sum.inl.injEq] at hmZ
        dsimp [S, S', syndrome, f2Syndrome, D_1, dualCode, dualF2ChainComplex, bdlCylinderStepX]
        apply Finset.sum_congr rfl; intro q _; rcases q with qX | qQ
        · by_cases h_own : cX1OwnerX pcode M qX = x
          · rw [hh_cyl x hx qX h_own]
          · dsimp [bdlStepXCheckZ]
            rw [bdlDeltaX1_eq_zero_of_owner_ne pcode M mZX qX (by rw [hmZ]; exact h_own),
                zero_mul, zero_mul]
        · dsimp [bdlStepXCheckZ]; rw [zero_mul, zero_mul]
      · dsimp [stepXMZOwnerTanner, inVQ, inVX] at hmZ; rw [Finset.mem_singleton] at hmZ; nomatch hmZ
      · dsimp [stepXMZOwnerTanner, inVZ, inVX] at hmZ; rw [Finset.mem_singleton] at hmZ; nomatch hmZ
    · rfl
  have hfX_eq : ∀ x : M_X, pcode.checkX x q0 ≠ 0 →
      cleanCylinderX pcode M S x = cleanCylinderX pcode M S' x :=
    fun x hx => cleanCylinderX_congr pcode M S S' x (hS_cyl x hx)
  have hS_star : restrictCQ2 pcode M q0 S = restrictCQ2 pcode M q0 S' := by
    ext mZ; dsimp [restrictCQ2, restrictStepXMZ]; split_ifs with hmZ
    · rcases mZ with mZX | (mZQ | mZZ)
      · dsimp [stepXMZOwnerTanner, inVX, inVQ] at hmZ; rw [Finset.mem_singleton] at hmZ; nomatch hmZ
      · dsimp [stepXMZOwnerTanner, inVQ] at hmZ
        rw [Finset.mem_singleton, Sum.inr.injEq, Sum.inl.injEq] at hmZ
        dsimp [S, S', syndrome, f2Syndrome, D_1, dualCode, dualF2ChainComplex, bdlCylinderStepX]
        apply Finset.sum_congr rfl; intro q _; rcases q with qX | qQ
        · by_cases hx : pcode.checkX (cX1OwnerX pcode M qX) q0 = 0
          · dsimp [bdlStepXCheckZ]
            rw [bdlGXQ1_eq_zero_of_checkX_eq_zero pcode M mZQ qX (by rw [hmZ]; exact hx),
                zero_mul, zero_mul]
          · rw [hh_cyl (cX1OwnerX pcode M qX) hx qX rfl]
        · by_cases h_own : cQ1OwnerQ pcode M qQ = q0
          · rw [hh_star qQ h_own]
          · dsimp [bdlStepXCheckZ]
            rw [bdlDeltaQ1_eq_zero_of_owner_ne pcode M mZQ qQ (by rw [hmZ]; exact h_own),
                zero_mul, zero_mul]
      · dsimp [stepXMZOwnerTanner, inVZ, inVQ] at hmZ; rw [Finset.mem_singleton] at hmZ; nomatch hmZ
    · rfl
  have hS1_star :
      restrictCQ2 pcode M q0 (S + syndrome D_1 (cleanStage1X pcode M S)) =
      restrictCQ2 pcode M q0 (S' + syndrome D_1 (cleanStage1X pcode M S')) := by
    have h_fX : restrictCQ2 pcode M q0 (syndrome D_1 (cleanStage1X pcode M S)) =
        restrictCQ2 pcode M q0 (syndrome D_1 (cleanStage1X pcode M S')) := by
      dsimp [cleanStage1X]; rw [map_sum (syndrome D_1), map_sum (syndrome D_1)]
      ext mZ; dsimp [restrictCQ2, restrictStepXMZ]; split_ifs with hmZ
      · rw [Finset.sum_apply, Finset.sum_apply]
        apply Finset.sum_congr rfl; intro x _
        by_cases hx : pcode.checkX x q0 = 0
        · have h1 := congr_fun (restrictCQ2_syndrome_eq_zero_of_support_cyl_checkX_eq_zero pcode M
            x q0 hx (cleanCylinderX pcode M S x) (cleanCylinderX_support pcode M S x)) mZ
          have h2 := congr_fun (restrictCQ2_syndrome_eq_zero_of_support_cyl_checkX_eq_zero pcode M
            x q0 hx (cleanCylinderX pcode M S' x) (cleanCylinderX_support pcode M S' x)) mZ
          dsimp [restrictCQ2, restrictStepXMZ] at h1 h2; rw [ite_eq_left hmZ] at h1 h2
          exact h1.trans h2.symm
        · rw [hfX_eq x hx]
      · rfl
    rw [restrictCQ2_add, restrictCQ2_add, hS_star, h_fX]
  have hfQ_eq :
      cleanStarQ pcode M (S + syndrome D_1 (cleanStage1X pcode M S)) q0 =
      cleanStarQ pcode M (S' + syndrome D_1 (cleanStage1X pcode M S')) q0 :=
    cleanStarQ_congr pcode M _ _ q0 hS1_star
  dsimp [rxCleanedCoarseProj]
  rw [projCylinderLXLayer_zero_eq, projCylinderLXLayer_zero_eq]
  dsimp [projCylinderLX, dualPairing]
  apply Finset.sum_congr rfl; intro q _
  by_cases hlz : liftCylinderLZ pcode M (singleQubit q0) q = 0
  · rw [hlz, zero_mul, zero_mul]
  · have h_proj_nz : projCylinderLX pcode M (singleQubit q) q0 ≠ 0 := by
      rw [show projCylinderLX pcode M (singleQubit q) q0 =
        liftCylinderLZ pcode M (singleQubit q0) q from dualPairing_singleQubit_right _ _]
      exact hlz
    have hq_eq : h q + cleanTwoStageRX pcode M S q = h' q + cleanTwoStageRX pcode M S' q := by
      rcases liftCylinderLZ_singleQubit_eq_one_imp pcode M q0 q h_proj_nz with
        ⟨rv, rfl, _, h_chk⟩ | rfl
      · have hx_rv : pcode.checkX (cX1OwnerX pcode M (Sum.inl (rv, 0))) q0 ≠ 0 := h_chk
        have hfX_rv : cleanStage1X pcode M S (Sum.inl (Sum.inl (rv, 0))) =
            cleanStage1X pcode M S' (Sum.inl (Sum.inl (rv, 0))) := by
          dsimp [cleanStage1X]; rw [Finset.sum_apply, Finset.sum_apply]
          apply Finset.sum_congr rfl; intro x _
          by_cases hx : x = cX1OwnerX pcode M (Sum.inl (rv, 0))
          · subst hx
            rw [hfX_eq _ hx_rv]
          · have h1 : cleanCylinderX pcode M S x (Sum.inl (Sum.inl (rv, 0))) = 0 := by
              by_contra h_nz
              obtain ⟨qX', h_eq, h_own⟩ := cleanCylinderX_support pcode M S x _ h_nz
              injection h_eq with h_eq; subst h_eq; exact hx h_own.symm
            have h2 : cleanCylinderX pcode M S' x (Sum.inl (Sum.inl (rv, 0))) = 0 := by
              by_contra h_nz
              obtain ⟨qX', h_eq, h_own⟩ := cleanCylinderX_support pcode M S' x _ h_nz
              injection h_eq with h_eq; subst h_eq; exact hx h_own.symm
            rw [h1, h2]
        dsimp [cleanTwoStageRX]
        rw [cleanStage2Q_inl_eq_zero, cleanStage2Q_inl_eq_zero, add_zero, add_zero,
            hh_cyl _ hx_rv (Sum.inl (rv, 0)) rfl, hfX_rv]
      · have hfX_inr : ∀ S_any : BDLStepXMZ pcode M → ZMod 2,
            cleanStage1X pcode M S_any (Sum.inr (Sum.inl q0, 0)) = 0 := by
          intro S_any; dsimp [cleanStage1X]; rw [Finset.sum_apply]
          apply Finset.sum_eq_zero; intro x _; by_contra h_nz
          obtain ⟨qX', h_eq, _⟩ := cleanCylinderX_support pcode M S_any x _ h_nz
          nomatch h_eq
        have hfQ_q0 :
            cleanStage2Q pcode M (S + syndrome D_1 (cleanStage1X pcode M S))
              (Sum.inr (Sum.inl q0, 0)) =
            cleanStage2Q pcode M (S' + syndrome D_1 (cleanStage1X pcode M S'))
              (Sum.inr (Sum.inl q0, 0)) := by
          dsimp [cleanStage2Q]; rw [Finset.sum_apply, Finset.sum_apply]
          apply Finset.sum_congr rfl; intro q0' _
          by_cases hq0' : q0' = q0
          · subst hq0'; rw [hfQ_eq]
          · have h1 : cleanStarQ pcode M (S + syndrome D_1 (cleanStage1X pcode M S)) q0'
                (Sum.inr (Sum.inl q0, 0)) = 0 := by
              by_contra h_nz
              obtain ⟨qQ', h_eq, h_own⟩ := cleanStarQ_support pcode M _ q0' _ h_nz
              injection h_eq with h_eq; subst h_eq; exact hq0' h_own.symm
            have h2 : cleanStarQ pcode M (S' + syndrome D_1 (cleanStage1X pcode M S')) q0'
                (Sum.inr (Sum.inl q0, 0)) = 0 := by
              by_contra h_nz
              obtain ⟨qQ', h_eq, h_own⟩ := cleanStarQ_support pcode M _ q0' _ h_nz
              injection h_eq with h_eq; subst h_eq; exact hq0' h_own.symm
            rw [h1, h2]
        dsimp [cleanTwoStageRX]
        rw [hfX_inr S, hfX_inr S', zero_add, zero_add,
            hh_star (Sum.inl q0, 0) rfl, hfQ_q0]
    change liftCylinderLZ pcode M (singleQubit q0) q * (h q + cleanTwoStageRX pcode M S q) =
      liftCylinderLZ pcode M (singleQubit q0) q * (h' q + cleanTwoStageRX pcode M S' q)
    rw [hq_eq]

/-- If two chains agree outside a ball, then their coarse chains agree outside a ball that is larger
by three edge lengths. -/
theorem rxCleanedCoarseProj_diff_in_ball
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ) {D_edge : ℝ}
    (hD : HasCoarseEdgeBound pcode D_edge)
    (x0 : Point3D) {r : ℝ} (hr : 0 ≤ r)
    (h h' : BDLStepXQ pcode M → ZMod 2)
    (h_diff : ∀ q : BDLStepXQ pcode M, h q ≠ h' q →
      (bdlCylinderStepX pcode M).posQ q ∈ ball3D x0 r) :
    ∀ q0 : Q, rxCleanedCoarseProj pcode M h q0 ≠ rxCleanedCoarseProj pcode M h' q0 →
      pcode.posQ q0 ∈ ball3D x0 (r + 3 * D_edge) := by
  have hD0 := hD.1
  intro q0 h_ne
  by_contra h_not_in
  apply h_ne
  apply rxCleanedCoarseProj_eq_of_local_eq pcode M h h' q0
  · intro ⟨v0, b⟩ h_own
    by_contra hq_ne
    have hv0_in : xq0Pos pcode M v0 ∈ ball3D x0 r := h_diff (Sum.inr (v0, b)) hq_ne
    have hq0_in := ownerQ_mem_ball3D_of_xq0Pos pcode M hD x0 hr v0 hv0_in
    dsimp [cQ1OwnerQ] at h_own
    rw [h_own] at hq0_in
    exact h_not_in (ball3D_mono x0 (by linarith) (by linarith) hq0_in)
  · intro x hx qX hqX
    by_contra hqX_ne
    have hqX_in := h_diff (Sum.inl qX) hqX_ne
    have hx_in := ownerX_mem_ball3D_of_bdlCylinderStepX_posQ_inl pcode M hD x0 hr qX hqX_in
    have h_own_eq : qXOwnerX pcode M qX = cX1OwnerX pcode M qX := by
      rcases qX with ⟨rv, b⟩ | ⟨⟨seg, b⟩ | ⟨xv, b⟩⟩ <;> rfl
    rw [h_own_eq, hqX] at hx_in
    have hq0_in := ball3D_step_of_distSq3D_le x0 (pcode.posX x) (pcode.posQ q0)
      (by linarith) hD0 hx_in (hD.2.2 x q0 hx)
    have h_eq : r + 2 * D_edge + D_edge = r + 3 * D_edge := by ring
    rw [h_eq] at hq0_in
    exact h_not_in hq0_in

end SharedBath
