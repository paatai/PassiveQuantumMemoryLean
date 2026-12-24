/-
Copyright 2026 The Passive Quantum Memory Authors.
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in
compliance with the License. You may obtain a copy of the License at
https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software distributed under the License is
distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing permissions and limitations under the
License.

Adapted from `passive-quantum-memory`, file `ZeroSpilloverWitnessDecoder.lean` in
`Proofs/HierarchicalClusterDecoder`.
Changes: the lemmas hold for arbitrary local cleaners, and the comments are new.
-/
import SharedBath.CleanerCluster
import SharedBath.CleanerLocal
import Proofs.HierarchicalClusterDecoder.ZeroSpilloverWitnessDecoder

/-!
# If a local change flips the decoder, a syndrome survives to the coarsest level

The decoder replaces a syndrome step by step by coarser ones. `pushedSyndromePrimal` and
`pushedSyndromeDualHalf` are the last syndromes in this process. If two chains agree outside a small
ball but the decoder assigns different logical classes to them, then one of the two last syndromes
is not zero. Compare [H], Proposition 5.3.
-/

noncomputable section

namespace SharedBath

open WeldedHierarchy WeldedHierarchy.BDLDecoder
open scoped Classical

variable [LocalCleaners] {Q M_Z M_X : Type} [Fintype Q] [DecidableEq Q] [Fintype M_Z]
  [DecidableEq M_Z] [Fintype M_X] [DecidableEq M_X]

/-- If the coarse syndrome of a closed part is the syndrome of a chain, then so is the part, and the
weight contracts by `16/27`. -/
lemma isDualCylinderClusterStep_realizable_and_weight
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (hov : ∀ (x' : M_X) (z' : M_Z),
      (Finset.univ.filter (fun q' : Q => pcode.checkX x' q' ≠ 0 ∧ pcode.checkZ z' q' ≠ 0)).card ≤ 2)
    (hq_z : ∀ q0 : Q, ∃ z0 : M_Z, pcode.checkZ z0 q0 ≠ 0)
    (h_conn : HasConnectedXLinks pcode)
    {c0 : M_Z → ZMod 2} {c1 : BDLStepXMZ pcode M → ZMod 2}
    (h_step : IsDualCylinderClusterStep pcode M c0 c1)
    (hh0 : ∃ h0 : Q → ZMod 2, syndrome (dualCode pcode) h0 = c0) :
    (∃ h1 : BDLStepXQ pcode M → ZMod 2,
      syndrome (dualCode (bdlCylinderStepX pcode M)) h1 = c1) ∧
    27 * syndromeWeightNat c0 ≤ 16 * syndromeWeightNat c1 := by
  rcases h_step with ⟨h, K, ⟨hZ_Q, hQ_X, hX_Q, hQ_Z⟩, rfl, hc0, hwt⟩
  rcases hh0 with ⟨h0, hh0_eq⟩
  have h_cob := (dual_cleaner_isolated_component_coboundary_eq pcode M hov hq_z h_conn K h
    hZ_Q hQ_X hX_Q hQ_Z
    (fun x q0 hx hchk h_nz hq0 => hx (hQ_X q0 x hq0 hchk h_nz))
    (fun q0 z0 hq0 hchk h_nz hz0 => hq0 (hZ_Q z0 q0 hz0 hchk h_nz))).2.2 h0 (hh0_eq.trans hc0.symm)
  exact ⟨⟨_, h_cob⟩, hwt⟩

/-- If the cleaner of a cylinder is not zero, then there is a violated check on this cylinder. -/
lemma exists_inVX_ne_zero_of_cleanCylinderX_ne_zero
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ) (S_any : BDLStepXMZ pcode M → ZMod 2) (x : M_X)
    (h_clean_nz : cleanCylinderX pcode M S_any x ≠ 0) :
    ∃ b : BDLStepXMZ pcode M, stepXMZOwnerTanner pcode M b = inVX x ∧ S_any b ≠ 0 := by
  have h_rest_nz : restrictCX2 pcode M x S_any ≠ 0 := by
    intro h0
    exact h_clean_nz (cleanCylinderX_eq_zero_of_restrictCX2_eq_zero pcode M S_any x h0)
  have ⟨b, hb⟩ : ∃ b : BDLStepXMZ pcode M, restrictCX2 pcode M x S_any b ≠ 0 := by
    by_contra h_all; push Not at h_all; exact h_rest_nz (funext h_all)
  dsimp only [restrictCX2, restrictStepXMZ] at hb
  split_ifs at hb with hb_own
  · exact ⟨b, Finset.mem_singleton.mp hb_own, hb⟩
  · exact False.elim (hb rfl)

/-- Let `c1` be a part of the syndrome `S1` that is closed under the relation `DualMultiscaleConn`.
Then `c1` is cleaned by itself, and its coarse syndrome is the part of the coarse syndrome near
`c1`. This part is again closed under the relation one level up, and each connection in `S1` that
starts in `c1` is a connection in `c1`. -/
lemma dual_subsyndrome_step
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (hov : ∀ (x' : M_X) (z' : M_Z),
      (Finset.univ.filter (fun q' : Q => pcode.checkX x' q' ≠ 0 ∧ pcode.checkZ z' q' ≠ 0)).card ≤ 2)
    (hq_z : ∀ q0 : Q, ∃ z0 : M_Z, pcode.checkZ z0 q0 ≠ 0)
    (h_conn : HasConnectedXLinks pcode)
    (h : BDLStepXQ pcode M → ZMod 2)
    (S1 : BDLStepXMZ pcode M → ZMod 2)
    (hS1 : syndrome (dualCode (bdlCylinderStepX pcode M)) h = S1)
    (Conn0_S : M_Z → M_Z → Prop)
    (c1 : BDLStepXMZ pcode M → ZMod 2)
    (hc1_sub : ∀ u : BDLStepXMZ pcode M, c1 u ≠ 0 → S1 u ≠ 0)
    (hc1_closed : ∀ u v : BDLStepXMZ pcode M,
      c1 u ≠ 0 →
      DualMultiscaleConn pcode M Conn0_S (rxCleanedCoarseSyndrome pcode M S1) S1 u v →
      c1 v ≠ 0) :
    (∀ z0 : M_Z, rxCleanedCoarseSyndrome pcode M c1 z0 ≠ 0 ↔
      (rxCleanedCoarseSyndrome pcode M S1 z0 ≠ 0 ∧
        ∃ a : BDLStepXMZ pcode M, c1 a ≠ 0 ∧ a ∈ fineTwoHopPool pcode M {z0})) ∧
    IsDualCylinderClusterStep pcode M (rxCleanedCoarseSyndrome pcode M c1) c1 ∧
    ((∀ z_a z_b : M_Z, rxCleanedCoarseSyndrome pcode M S1 z_a ≠ 0 →
        Conn0_S z_a z_b → rxCleanedCoarseSyndrome pcode M S1 z_b ≠ 0) →
      ∀ z_a z_b : M_Z, rxCleanedCoarseSyndrome pcode M c1 z_a ≠ 0 →
        Conn0_S z_a z_b → rxCleanedCoarseSyndrome pcode M c1 z_b ≠ 0) ∧
    (∀ (Conn0_c : M_Z → M_Z → Prop),
      (∀ z_a z_b : M_Z, rxCleanedCoarseSyndrome pcode M c1 z_a ≠ 0 →
        rxCleanedCoarseSyndrome pcode M c1 z_b ≠ 0 → Conn0_S z_a z_b → Conn0_c z_a z_b) →
      ∀ u v : BDLStepXMZ pcode M,
        c1 u ≠ 0 →
        DualMultiscaleConn pcode M Conn0_S (rxCleanedCoarseSyndrome pcode M S1) S1 u v →
        DualMultiscaleConn pcode M Conn0_c (rxCleanedCoarseSyndrome pcode M c1) c1 u v) := by
  have h_zmod2_eq : ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b := by decide
  let K_Z : Finset M_Z := activeTwoHopPoolZ pcode M c1
  let K : Finset (TannerVertex Q M_Z M_X) := twoHopTannerOfZ pcode K_Z
  have h_twohop_closed : ∀ (z0 : M_Z) (a b : BDLStepXMZ pcode M),
      c1 a ≠ 0 → S1 b ≠ 0 → a ∈ fineTwoHopPool pcode M {z0} → b ∈ fineTwoHopPool pcode M {z0} →
      c1 b ≠ 0 := by
    intro z0 a b ha hb ha_p hb_p
    exact hc1_closed a b ha (Relation.ReflTransGen.single
      ⟨hc1_sub a ha, hb, Or.inl ⟨hc1_sub a ha, hb, z0, ha_p, hb_p⟩⟩)
  have hc1_eq_restrict : c1 = restrictStepXMZ pcode M K S1 := by
    ext b
    dsimp only [restrictStepXMZ]
    split_ifs with hb_K
    · apply h_zmod2_eq
      refine ⟨hc1_sub b, fun hb_S1 => ?_⟩
      rcases (mem_twoHopTannerOfZ_iff_exists_singleton pcode K_Z _).mp hb_K with ⟨z0, hz0, hb_z0⟩
      rcases (mem_activeTwoHopPoolZ_iff pcode M c1 z0).mp hz0 with ⟨a, ha_c1, ha_p⟩
      exact h_twohop_closed z0 a b ha_c1 hb_S1 ha_p
        (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb_z0⟩)
    · by_contra hb_c1
      rcases exists_mem_fineTwoHopPool_singleton pcode M b with ⟨z0, hb_z0⟩
      have hz0 : z0 ∈ K_Z := (mem_activeTwoHopPoolZ_iff pcode M c1 z0).mpr ⟨b, hb_c1, hb_z0⟩
      exact hb_K ((mem_twoHopTannerOfZ_iff_exists_singleton pcode K_Z _).mpr
        ⟨z0, hz0, (Finset.mem_filter.mp hb_z0).2⟩)
  have hK_Z_to_Q : ∀ z0 : M_Z, ∀ q0 : Q,
      inVZ z0 ∈ K → pcode.checkZ z0 q0 ≠ 0 →
      (∃ b : Fin 3, exportQZ pcode M
        (cleanStarQ pcode M (S1 + syndrome (dualCode (bdlCylinderStepX pcode M))
          (cleanStage1X pcode M S1)) q0) (z0, b) ≠ 0) →
      inVQ q0 ∈ K := by
    intro z0 q0 hz0 h_chk _
    change inVZ z0 ∈ twoHopTannerOfZ pcode K_Z at hz0
    change inVQ q0 ∈ twoHopTannerOfZ pcode K_Z
    rw [inVZ_mem_twoHopTannerOfZ_iff] at hz0
    rw [inVQ_mem_twoHopTannerOfZ_iff, oneHopQ, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, z0, hz0, h_chk⟩
  have hK_Q_to_X : ∀ q0 : Q, ∀ x : M_X,
      inVQ q0 ∈ K → pcode.checkX x q0 ≠ 0 →
      restrictCQ2 pcode M q0
        (syndrome (dualCode (bdlCylinderStepX pcode M)) (cleanCylinderX pcode M S1 x)) ≠ 0 →
      inVX x ∈ K := by
    intro q0 x hq0 h_chk _
    change inVQ q0 ∈ twoHopTannerOfZ pcode K_Z at hq0
    change inVX x ∈ twoHopTannerOfZ pcode K_Z
    rw [inVQ_mem_twoHopTannerOfZ_iff] at hq0
    rw [inVX_mem_twoHopTannerOfZ_iff, twoHopX, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, q0, hq0, h_chk⟩
  have hK_X_to_Q : ∀ x : M_X, ∀ q0 : Q,
      inVX x ∈ K → pcode.checkX x q0 ≠ 0 →
      restrictCQ2 pcode M q0
        (syndrome (dualCode (bdlCylinderStepX pcode M)) (cleanCylinderX pcode M S1 x)) ≠ 0 →
      inVQ q0 ∈ K := by
    intro x q0 hx_K h_chkX h_rest_nz
    have h_clean_nz : cleanCylinderX pcode M S1 x ≠ 0 := by
      intro h0; rw [h0, map_zero] at h_rest_nz
      exact h_rest_nz (by
        ext mZ; dsimp only [restrictCQ2, restrictStepXMZ, Pi.zero_apply]; exact ite_self _)
    obtain ⟨b, hb_own, hb_S1⟩ :=
      exists_inVX_ne_zero_of_cleanCylinderX_ne_zero pcode M S1 x h_clean_nz
    have hb_c1 : c1 b ≠ 0 := by
      rw [hc1_eq_restrict]; dsimp only [restrictStepXMZ]; rw [hb_own, ite_eq_left hx_K]; exact hb_S1
    obtain ⟨z0, h_chkZ⟩ := hq_z q0
    have hb_z0 : b ∈ fineTwoHopPool pcode M {z0} := by
      rw [fineTwoHopPool, Finset.mem_filter]
      refine ⟨Finset.mem_univ b, ?_⟩
      rw [hb_own, inVX_mem_twoHopTannerOfZ_iff, twoHopX, Finset.mem_filter]
      exact ⟨Finset.mem_univ x, q0, Finset.mem_filter.mpr
        ⟨Finset.mem_univ q0, z0, Finset.mem_singleton_self z0, h_chkZ⟩, h_chkX⟩
    have hz0_K : z0 ∈ K_Z := (mem_activeTwoHopPoolZ_iff pcode M c1 z0).mpr ⟨b, hb_c1, hb_z0⟩
    change inVQ q0 ∈ twoHopTannerOfZ pcode K_Z
    rw [inVQ_mem_twoHopTannerOfZ_iff, oneHopQ, Finset.mem_filter]
    exact ⟨Finset.mem_univ q0, z0, hz0_K, h_chkZ⟩
  have hK_Q_to_Z : ∀ q0 : Q, ∀ z0 : M_Z,
      inVQ q0 ∈ K → pcode.checkZ z0 q0 ≠ 0 →
      (∃ b_fin : Fin 3, exportQZ pcode M
        (cleanStarQ pcode M (S1 + syndrome (dualCode (bdlCylinderStepX pcode M))
          (cleanStage1X pcode M S1)) q0) (z0, b_fin) ≠ 0) →
      inVZ z0 ∈ K := by
    intro q0 z0 hq0_K h_chkZ ⟨b_fin, h_exp_nz⟩
    have h_star_nz : cleanStarQ pcode M
        (S1 + syndrome (dualCode (bdlCylinderStepX pcode M)) (cleanStage1X pcode M S1)) q0 ≠ 0 := by
      intro h0; rw [h0, exportQZ_apply] at h_exp_nz
      exact h_exp_nz (Finset.sum_eq_zero (fun _ _ => mul_zero _))
    have h_rest_s1_nz : restrictCQ2 pcode M q0
        (S1 + syndrome (dualCode (bdlCylinderStepX pcode M)) (cleanStage1X pcode M S1)) ≠ 0 := by
      intro h0
      exact h_star_nz (cleanStarQ_eq_zero_of_restrictCQ2_eq_zero pcode M _ q0 h0)
    obtain ⟨mZQ, hmZQ_own, hmZQ_nz⟩ :=
      exists_cQ2_ne_zero_of_restrictCQ2_ne_zero pcode M _ q0 h_rest_s1_nz
    rw [s1_cq2_eq_sum_KX pcode M K S1 hK_Q_to_X q0 hq0_K mZQ hmZQ_own] at hmZQ_nz
    by_cases h_S1_mZQ : S1 (Sum.inr (Sum.inl mZQ)) = 0
    · rw [h_S1_mZQ, zero_add] at hmZQ_nz
      obtain ⟨x, hx_mem, hx_exp_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmZQ_nz
      have hx_K : inVX x ∈ K := (Finset.mem_filter.mp hx_mem).2
      have h_eq_exp : syndrome (dualCode (bdlCylinderStepX pcode M))
          (cleanCylinderX pcode M S1 x) (Sum.inr (Sum.inl mZQ)) =
          exportXQ pcode M (cleanCylinderX pcode M S1 x) mZQ := by
        unfold exportXQ; rw [splitStepXQ_X_cleanCylinderX]
      have h_rest_x_nz : restrictCQ2 pcode M q0
          (syndrome (dualCode (bdlCylinderStepX pcode M)) (cleanCylinderX pcode M S1 x)) ≠ 0 := by
        intro h0
        have h_at := congr_fun h0 (Sum.inr (Sum.inl mZQ))
        dsimp [restrictCQ2, restrictStepXMZ] at h_at
        have hm : stepXMZOwnerTanner pcode M (Sum.inr (Sum.inl mZQ)) ∈ ({inVQ q0} : Finset _) := by
          simp [stepXMZOwnerTanner, hmZQ_own]
        rw [ite_eq_left hm, h_eq_exp] at h_at
        exact hx_exp_nz h_at
      have h_chkX : pcode.checkX x q0 ≠ 0 := by
        intro h_chk0
        exact h_rest_x_nz (restrictCQ2_syndrome_eq_zero_of_support_cyl_checkX_eq_zero
          pcode M x q0 h_chk0 (cleanCylinderX pcode M S1 x) (cleanCylinderX_support pcode M S1 x))
      have h_clean_nz : cleanCylinderX pcode M S1 x ≠ 0 := by
        intro h0; rw [h0, map_zero] at h_rest_x_nz
        exact h_rest_x_nz (by
          ext mZ; dsimp only [restrictCQ2, restrictStepXMZ, Pi.zero_apply]; exact ite_self _)
      obtain ⟨b, hb_own, hb_S1⟩ :=
        exists_inVX_ne_zero_of_cleanCylinderX_ne_zero pcode M S1 x h_clean_nz
      have hb_c1 : c1 b ≠ 0 := by
        rw [hc1_eq_restrict]; dsimp only [restrictStepXMZ]
        rw [hb_own, ite_eq_left hx_K]; exact hb_S1
      have hb_z0 : b ∈ fineTwoHopPool pcode M {z0} := by
        rw [fineTwoHopPool, Finset.mem_filter]
        refine ⟨Finset.mem_univ b, ?_⟩
        rw [hb_own, inVX_mem_twoHopTannerOfZ_iff, twoHopX, Finset.mem_filter]
        exact ⟨Finset.mem_univ x, q0, Finset.mem_filter.mpr
          ⟨Finset.mem_univ q0, z0, Finset.mem_singleton_self z0, h_chkZ⟩, h_chkX⟩
      change inVZ z0 ∈ twoHopTannerOfZ pcode K_Z
      rw [inVZ_mem_twoHopTannerOfZ_iff]
      exact (mem_activeTwoHopPoolZ_iff pcode M c1 z0).mpr ⟨b, hb_c1, hb_z0⟩
    · let b : BDLStepXMZ pcode M := Sum.inr (Sum.inl mZQ)
      have hb_own : stepXMZOwnerTanner pcode M b = inVQ q0 := congr_arg inVQ hmZQ_own
      have hb_c1 : c1 b ≠ 0 := by
        rw [hc1_eq_restrict]; dsimp only [restrictStepXMZ]
        rw [hb_own, ite_eq_left hq0_K]; exact h_S1_mZQ
      have hb_z0 : b ∈ fineTwoHopPool pcode M {z0} := by
        rw [fineTwoHopPool, Finset.mem_filter]
        refine ⟨Finset.mem_univ b, ?_⟩
        rw [hb_own, inVQ_mem_twoHopTannerOfZ_iff, oneHopQ, Finset.mem_filter]
        exact ⟨Finset.mem_univ q0, z0, Finset.mem_singleton_self z0, h_chkZ⟩
      change inVZ z0 ∈ twoHopTannerOfZ pcode K_Z
      rw [inVZ_mem_twoHopTannerOfZ_iff]
      exact (mem_activeTwoHopPoolZ_iff pcode M c1 z0).mpr ⟨b, hb_c1, hb_z0⟩
  have hK_Z_to_Q_h : ∀ z0 : M_Z, ∀ q0 : Q,
      inVZ z0 ∈ K → pcode.checkZ z0 q0 ≠ 0 →
      (∃ b : Fin 3, exportQZ pcode M
        (cleanStarQ pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h +
          syndrome (dualCode (bdlCylinderStepX pcode M))
            (cleanStage1X pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h))) q0)
          (z0, b) ≠ 0) →
      inVQ q0 ∈ K := by
    rw [hS1]; exact hK_Z_to_Q
  have hK_Q_to_X_h : ∀ q0 : Q, ∀ x : M_X,
      inVQ q0 ∈ K → pcode.checkX x q0 ≠ 0 →
      restrictCQ2 pcode M q0
        (syndrome (dualCode (bdlCylinderStepX pcode M))
          (cleanCylinderX pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h) x)) ≠ 0 →
      inVX x ∈ K := by
    rw [hS1]; exact hK_Q_to_X
  have hK_X_to_Q_h : ∀ x : M_X, ∀ q0 : Q,
      inVX x ∈ K → pcode.checkX x q0 ≠ 0 →
      restrictCQ2 pcode M q0
        (syndrome (dualCode (bdlCylinderStepX pcode M))
          (cleanCylinderX pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h) x)) ≠ 0 →
      inVQ q0 ∈ K := by
    rw [hS1]; exact hK_X_to_Q
  have hK_Q_to_Z_h : ∀ q0 : Q, ∀ z0 : M_Z,
      inVQ q0 ∈ K → pcode.checkZ z0 q0 ≠ 0 →
      (∃ b_fin : Fin 3, exportQZ pcode M
        (cleanStarQ pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h +
          syndrome (dualCode (bdlCylinderStepX pcode M))
            (cleanStage1X pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h))) q0)
          (z0, b_fin) ≠ 0) →
      inVZ z0 ∈ K := by
    rw [hS1]; exact hK_Q_to_Z
  have h_cob := dual_cleaner_isolated_component_coboundary_eq pcode M hov hq_z h_conn K h
    hK_Z_to_Q_h hK_Q_to_X_h hK_X_to_Q_h hK_Q_to_Z_h
    (fun x q0 hx hchk h_nz hq0 => hx (hK_Q_to_X_h q0 x hq0 hchk h_nz))
    (fun q0 z0 hq0 hchk h_nz hz0 => hq0 (hK_Z_to_Q_h z0 q0 hz0 hchk h_nz))
  have hc0_eq : ∀ z0 : M_Z,
      rxCleanedCoarseSyndrome pcode M c1 z0 =
        if inVZ z0 ∈ K then rxCleanedCoarseSyndrome pcode M S1 z0 else 0 := by
    intro z0
    rw [hc1_eq_restrict, ← hS1]
    exact cleanTwoStageRX_restrictStepXMZ_cz2_eq pcode M hov hq_z h_conn K h
      hK_Z_to_Q_h hK_Q_to_X_h hK_X_to_Q_h hK_Q_to_Z_h z0 0
  have hc0_iff : ∀ z0 : M_Z, rxCleanedCoarseSyndrome pcode M c1 z0 ≠ 0 ↔
      (rxCleanedCoarseSyndrome pcode M S1 z0 ≠ 0 ∧
        ∃ a : BDLStepXMZ pcode M, c1 a ≠ 0 ∧ a ∈ fineTwoHopPool pcode M {z0}) := by
    intro z0
    rw [hc0_eq z0]
    have hz0_iff : inVZ z0 ∈ K ↔
        ∃ a : BDLStepXMZ pcode M, c1 a ≠ 0 ∧ a ∈ fineTwoHopPool pcode M {z0} := by
      change inVZ z0 ∈ twoHopTannerOfZ pcode K_Z ↔ _
      rw [inVZ_mem_twoHopTannerOfZ_iff]
      exact mem_activeTwoHopPoolZ_iff pcode M c1 z0
    by_cases hz : inVZ z0 ∈ K
    · rw [ite_eq_left hz]
      exact ⟨fun hS0 => ⟨hS0, hz0_iff.mp hz⟩, fun h_pair => h_pair.1⟩
    · rw [ite_eq_right hz]
      exact ⟨fun h0 => False.elim (h0 rfl), fun h_pair => False.elim (hz (hz0_iff.mpr h_pair.2))⟩
  have h_step : IsDualCylinderClusterStep pcode M (rxCleanedCoarseSyndrome pcode M c1) c1 := by
    have hc1_eq_h : c1 =
        restrictStepXMZ pcode M K (syndrome (dualCode (bdlCylinderStepX pcode M)) h) := by
      rw [hS1]; exact hc1_eq_restrict
    refine ⟨h, K, ⟨hK_Z_to_Q_h, hK_Q_to_X_h, hK_X_to_Q_h, hK_Q_to_Z_h⟩, hc1_eq_h, rfl, ?_⟩
    have h_wt := h_cob.2.1
    rw [← hc1_eq_h] at h_wt
    exact h_wt
  refine ⟨hc0_iff, h_step, ?_, ?_⟩
  · intro hConn0_S z_a z_b hza h_conn_ab
    rcases (hc0_iff z_a).mp hza with ⟨hS0_a, a, ha_c1, ha_p⟩
    have hS0_b : rxCleanedCoarseSyndrome pcode M S1 z_b ≠ 0 := hConn0_S z_a z_b hS0_a h_conn_ab
    have h_pos_b : 1 ≤ ((fineTwoHopPool pcode M {z_b}).filter (fun mZ => S1 mZ ≠ 0)).card := by
      have h_contr := two_hop_bipartite_pool_contraction pcode M hov hq_z h_conn {z_b} S1 ⟨h, hS1⟩
        (fun z' hz' => by rw [Finset.mem_singleton.mp hz']; exact hS0_b)
      rw [Finset.card_singleton] at h_contr
      omega
    rcases Finset.card_pos.mp h_pos_b with ⟨b, hb_mem⟩
    rcases Finset.mem_filter.mp hb_mem with ⟨hb_p, hb_S1⟩
    have hb_c1 : c1 b ≠ 0 :=
      hc1_closed a b ha_c1 (Relation.ReflTransGen.single
        ⟨hc1_sub a ha_c1, hb_S1, Or.inr ⟨z_a, z_b, hS0_a, hS0_b, h_conn_ab, ha_p, hb_p⟩⟩)
    exact (hc0_iff z_b).mpr ⟨hS0_b, b, hb_c1, hb_p⟩
  · intro Conn0_c hConn0_c u v hu h_path
    induction h_path with
    | refl => exact Relation.ReflTransGen.refl
    | tail hab hbc ih =>
      rename_i b c
      have hb_c1 : c1 b ≠ 0 := hc1_closed u b hu hab
      have hc_c1 : c1 c ≠ 0 := hc1_closed u c hu (hab.tail hbc)
      rcases hbc with
        ⟨_, _, ⟨_, _, z0, hb_p, hc_p⟩ | ⟨z_b, z_c, hS0_b, hS0_c, h_conn_bc, hb_p, hc_p⟩⟩
      · exact ih.tail ⟨hb_c1, hc_c1, Or.inl ⟨hb_c1, hc_c1, z0, hb_p, hc_p⟩⟩
      · have hc0_b : rxCleanedCoarseSyndrome pcode M c1 z_b ≠ 0 :=
          (hc0_iff z_b).mpr ⟨hS0_b, b, hb_c1, hb_p⟩
        have hc0_c : rxCleanedCoarseSyndrome pcode M c1 z_c ≠ 0 :=
          (hc0_iff z_c).mpr ⟨hS0_c, c, hc_c1, hc_p⟩
        exact ih.tail ⟨hb_c1, hc_c1,
          Or.inr ⟨z_b, z_c, hc0_b, hc0_c, hConn0_c z_b z_c hc0_b hc0_c h_conn_bc, hb_p, hc_p⟩⟩

/-- The syndrome of the `X`-checks at level `2` that the decoder reaches from level `2k+2`. -/
noncomputable def pushedSyndromePrimal :
    (k : ℕ) → ((bdlIteratedBundled (k + 1)).M_X → ZMod 2) →
    ((bdlIteratedBundled 1).M_X → ZMod 2)
  | 0, S => S
  | k + 1, S =>
      let B := bdlIteratedBundled (k + 1)
      let B1 := bdlRandomStepX B
      let S1 := rxCleanedCoarseSyndrome (bdlPerturbedOfBundled (dualBundled B1)) bdlSubdivPred S
      let S0 := coarsePrimalSyndrome (bdlPerturbedOfBundled B) bdlSubdivPred S1
      pushedSyndromePrimal k S0

/-- The syndrome of the `Z`-checks at level `1` that the decoder reaches from level `2k+1`. -/
noncomputable def pushedSyndromeDualHalf :
    (k : ℕ) → ((bdlRandomStepX (bdlIteratedBundled k)).M_Z → ZMod 2) →
    ((bdlRandomStepX (bdlIteratedBundled 0)).M_Z → ZMod 2)
  | 0, S => S
  | k + 1, S =>
      let B_prev := bdlIteratedBundled k
      let B_half := bdlRandomStepX B_prev
      let B_mid := bdlIteratedBundled (k + 1)
      let S_mid := rxCleanedCoarseSyndrome (bdlPerturbedOfBundled B_mid) bdlSubdivPred S
      let S_prev :=
        coarsePrimalSyndrome (bdlPerturbedOfBundled (dualBundled B_half)) bdlSubdivPred S_mid
      pushedSyndromeDualHalf k S_prev

/-- One cleaned step for two chains that agree outside a ball and have different logical classes:
the coarse chains agree outside a ball whose radius is smaller by the factor `Λ`, up to an additive
constant, and they have different logical classes. -/
lemma stepX_dual_proj_ball_and_parity (B : BundledCSSCode3D)
    (h_inv : HasBDLConeInvariants B)
    (L_Z : B.Q → ZMod 2)
    (ψ_0 : (B.M_Z → ZMod 2) → ZMod 2)
    (x0 : Point3D) {r : ℝ} (hr0 : 0 ≤ r)
    (h h' : (bdlRandomStepX B).Q → ZMod 2)
    (h_diff : ∀ q : (bdlRandomStepX B).Q,
      h q ≠ h' q → (bdlRandomStepX B).code.posQ q ∈ ball3D x0 r)
    (h_disc : rxCleanedParityRule (bdlPerturbedOfBundled B) bdlSubdivPred ψ_0 L_Z
        (syndrome (dualCode (bdlRandomStepX B).code) h') + dualPairing (stepXLZ B L_Z) h' ≠
      rxCleanedParityRule (bdlPerturbedOfBundled B) bdlSubdivPred ψ_0 L_Z
        (syndrome (dualCode (bdlRandomStepX B).code) h) + dualPairing (stepXLZ B L_Z) h) :
    let pcode := bdlPerturbedOfBundled B
    let h0 := rxCleanedCoarseProj pcode bdlSubdivPred h
    let h0' := rxCleanedCoarseProj pcode bdlSubdivPred h'
    syndrome (dualCode B.code) h0 =
      rxCleanedCoarseSyndrome pcode bdlSubdivPred (syndrome (dualCode (bdlRandomStepX B).code) h) ∧
    syndrome (dualCode B.code) h0' =
      rxCleanedCoarseSyndrome pcode bdlSubdivPred (syndrome (dualCode (bdlRandomStepX B).code) h') ∧
    (∀ q0 : B.Q, h0 q0 ≠ h0' q0 →
      B.code.posQ q0 ∈
        ball3D (fun axis => x0 axis / (bdlLambda : ℝ)) (r / (bdlLambda : ℝ) + 7003)) ∧
    (ψ_0 (syndrome (dualCode B.code) h0') + dualPairing L_Z h0' ≠
      ψ_0 (syndrome (dualCode B.code) h0) + dualPairing L_Z h0) := by
  let pcode := bdlPerturbedOfBundled B
  let M := bdlSubdivPred
  have hlam_pos : (0 : ℝ) < (bdlLambda : ℝ) := Nat.cast_pos.mpr bdlLambda_pos
  have hlam_ne : (bdlLambda : ℝ) ≠ 0 := ne_of_gt hlam_pos
  have h_valid := validLLLSphericalCapPerturbation_of_invariants B h_inv
  let c := bdlLLLPerturbation B
  let D_edge : ℝ := 2001 * (bdlLambda : ℝ)
  have hD : HasCoarseEdgeBound pcode D_edge := by
    have hD_raw := hasCoarseEdgeBound_of_validLLLPerturbation B h_valid
    have h_eq : (2 * bdlAlpha + 1) * (bdlLambda : ℝ) = D_edge := by
      dsimp [D_edge, bdlAlpha, bdlAlphaNat]; ring
    rwa [h_eq] at hD_raw
  have h_alpha_nonneg : (0 : ℝ) ≤ bdlAlpha := by dsimp [bdlAlpha, bdlAlphaNat]; norm_num
  have h_rad_d : (r + 3 * D_edge) / (bdlLambda : ℝ) + bdlAlpha ≤ r / (bdlLambda : ℝ) + 7003 := by
    dsimp [D_edge, bdlAlpha, bdlAlphaNat]; field_simp [hlam_ne]; linarith
  have hr_div_nonneg : 0 ≤ (r + 3 * D_edge) / (bdlLambda : ℝ) + bdlAlpha :=
    add_nonneg (div_nonneg (by linarith [hD.1]) (le_of_lt hlam_pos)) h_alpha_nonneg
  refine ⟨(rxCleanedCoarseProj_syndrome_eq pcode M h_inv.1.2 h_inv.2.2.2.1.2 h_inv.2.2.2.2.1 h).1,
    (rxCleanedCoarseProj_syndrome_eq pcode M h_inv.1.2 h_inv.2.2.2.1.2 h_inv.2.2.2.2.1 h').1,
    ?_, ?_⟩
  · intro q0 hq0_ne
    have h_in_pert := rxCleanedCoarseProj_diff_in_ball pcode M hD x0 hr0 h h' h_diff q0 hq0_ne
    have h_in_coarse := perturb_point_mem_coarse_ball x0 (B.code.posQ q0) (c.1 q0)
      bdlLambda bdlLambda_pos (by linarith [hD.1]) h_alpha_nonneg (le_of_eq (h_valid.1 q0))
      h_in_pert
    exact ball3D_mono _ hr_div_nonneg h_rad_d h_in_coarse
  · have h_disc_h := rxCleanedParityRule_discrepancy_eq pcode M h_inv.1.2 h_inv.2.2.2.1.2
      h_inv.2.2.2.2.1 ψ_0 L_Z h
    have h_disc_h' := rxCleanedParityRule_discrepancy_eq pcode M h_inv.1.2 h_inv.2.2.2.1.2
      h_inv.2.2.2.2.1 ψ_0 L_Z h'
    intro h_eq
    exact h_disc (h_disc_h'.trans (h_eq.trans h_disc_h.symm))

/-- If two chains agree outside a small ball and the decoder for the `X`-checks assigns different
logical classes to them, then one of their two last syndromes is not zero. -/
lemma primal_pushedSyndrome_ne_zero_of_ball_discrepancy (k : ℕ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr_hi : scaleDownRadius (2 * k) r ≤ 7015)
    (e e' : (bdlIteratedBundled (k + 1)).Q → ZMod 2) (x0 : Point3D)
    (h_diff : ∀ q : (bdlIteratedBundled (k + 1)).Q,
      e q ≠ e' q → (bdlIteratedBundled (k + 1)).code.posQ q ∈ ball3D x0 r)
    (h_disc : multiscaleParityRulePrimal k (syndrome (bdlIteratedBundled (k + 1)).code e') +
        dualPairing (bdlIteratedLX (k + 1)) e' ≠
      multiscaleParityRulePrimal k (syndrome (bdlIteratedBundled (k + 1)).code e) +
        dualPairing (bdlIteratedLX (k + 1)) e) :
    pushedSyndromePrimal k (syndrome (bdlIteratedBundled (k + 1)).code e) ≠ 0 ∨
    pushedSyndromePrimal k (syndrome (bdlIteratedBundled (k + 1)).code e') ≠ 0 := by
  induction k generalizing r x0 with
  | zero =>
    dsimp [scaleDownRadius] at hr_hi
    have h_disc' : dualPairing (bdlIteratedLX 1) e' ≠ dualPairing (bdlIteratedLX 1) e := by
      simpa [multiscaleParityRulePrimal] using h_disc
    exact syndrome_ne_zero_or_of_ball_filling
      (bdlIteratedBundled 1).code (bdlIteratedLX 1) x0 r bdlBaseFillingRadius
      (hasUniqueLogicalHomology_bdlIterated 1).h_syn_X
      (bdlHalfStep_subcylinder_filling 0 x0 hr0 hr_hi).1
      e e' h_diff h_disc'
  | succ m ih =>
    have hlam_pos : (0 : ℝ) < (bdlLambda : ℝ) := Nat.cast_pos.mpr bdlLambda_pos
    let r1 : ℝ := r / (bdlLambda : ℝ) + 7003
    let r2 : ℝ := r1 / (bdlLambda : ℝ) + 7003
    have hr1 : 0 ≤ r1 := add_nonneg (div_nonneg hr0 (le_of_lt hlam_pos)) (by norm_num)
    have hr2 : 0 ≤ r2 := add_nonneg (div_nonneg hr1 (le_of_lt hlam_pos)) (by norm_num)
    have h_sd_eq : scaleDownRadius (2 * (m + 1)) r = scaleDownRadius (2 * m) r2 := by
      have h_2m : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h_2m]; rfl
    rw [h_sd_eq] at hr_hi
    let B := bdlIteratedBundled (m + 1)
    let B1 := bdlRandomStepX B
    have h_inv_B : HasBDLConeInvariants B := hasBDLConeInvariants_bdlIteratedBundled (m + 1)
    have h_inv_B1 : HasBDLConeInvariants B1 := hasBDLConeInvariants_bdlRandomStepX B h_inv_B
    have h_inv_dB1 : HasBDLConeInvariants (dualBundled B1) :=
      hasBDLConeInvariants_dualBundled B1 h_inv_B1
    let ψ1 := rzCoarseParityRule (bdlPerturbedOfBundled B) bdlSubdivPred
      (multiscaleParityRulePrimal m)
    obtain ⟨he1_syn, he1'_syn, h_diff1, h_disc1⟩ :=
      stepX_dual_proj_ball_and_parity (dualBundled B1) h_inv_dB1
        (stepXLX B (bdlIteratedLX (m + 1))) ψ1 x0 hr0 e e' h_diff h_disc
    let e1 := rxCleanedCoarseProj (bdlPerturbedOfBundled (dualBundled B1)) bdlSubdivPred e
    let e1' := rxCleanedCoarseProj (bdlPerturbedOfBundled (dualBundled B1)) bdlSubdivPred e'
    obtain ⟨he0_syn, he0'_syn, h_diff0, h_disc0⟩ :=
      stepX_primal_proj_ball_and_parity B h_inv_B
        (bdlIteratedLX (m + 1)) (multiscaleParityRulePrimal m)
        (fun axis => x0 axis / (bdlLambda : ℝ)) hr1 e1 e1' h_diff1 h_disc1
    let e0 := projCylinderLZ (bdlPerturbedOfBundled B) bdlSubdivPred e1
    let e0' := projCylinderLZ (bdlPerturbedOfBundled B) bdlSubdivPred e1'
    have h_res := ih hr2 hr_hi e0 e0' _ h_diff0 h_disc0
    have h_eq_e : syndrome B.code e0 =
        coarsePrimalSyndrome (bdlPerturbedOfBundled B) bdlSubdivPred
          (rxCleanedCoarseSyndrome (bdlPerturbedOfBundled (dualBundled B1)) bdlSubdivPred
            (syndrome (bdlIteratedBundled (m + 2)).code e)) :=
      he0_syn.trans (congr_arg _ he1_syn)
    have h_eq_e' : syndrome B.code e0' =
        coarsePrimalSyndrome (bdlPerturbedOfBundled B) bdlSubdivPred
          (rxCleanedCoarseSyndrome (bdlPerturbedOfBundled (dualBundled B1)) bdlSubdivPred
            (syndrome (bdlIteratedBundled (m + 2)).code e')) :=
      he0'_syn.trans (congr_arg _ he1'_syn)
    rwa [h_eq_e, h_eq_e'] at h_res

/-- If two chains agree outside a small ball and the decoder for the `Z`-checks assigns different
logical classes to them, then one of their two last syndromes is not zero. -/
lemma dual_pushedSyndrome_ne_zero_of_ball_discrepancy (k : ℕ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr_hi : scaleDownRadius (2 * k) r ≤ 7015)
    (h h' : (bdlIteratedBundled (k + 1)).Q → ZMod 2) (x0 : Point3D)
    (h_diff : ∀ q : (bdlIteratedBundled (k + 1)).Q,
      h q ≠ h' q → (dualCode (bdlIteratedBundled (k + 1)).code).posQ q ∈ ball3D x0 r)
    (h_disc :
      multiscaleParityRuleDual k (syndrome (dualCode (bdlIteratedBundled (k + 1)).code) h') +
        dualPairing (bdlIteratedLZ (k + 1)) h' ≠
      multiscaleParityRuleDual k (syndrome (dualCode (bdlIteratedBundled (k + 1)).code) h) +
        dualPairing (bdlIteratedLZ (k + 1)) h) :
    let B1 := bdlRandomStepX (bdlIteratedBundled k)
    let pcode1 := bdlPerturbedOfBundled (dualBundled B1)
    pushedSyndromeDualHalf k
      (coarsePrimalSyndrome pcode1 bdlSubdivPred
        (syndrome (dualCode (bdlIteratedBundled (k + 1)).code) h)) ≠ 0 ∨
    pushedSyndromeDualHalf k
      (coarsePrimalSyndrome pcode1 bdlSubdivPred
        (syndrome (dualCode (bdlIteratedBundled (k + 1)).code) h')) ≠ 0 := by
  induction k generalizing r x0 with
  | zero =>
    dsimp [scaleDownRadius] at hr_hi
    dsimp [multiscaleParityRuleDual] at h_disc
    let B0 := bdlIteratedBundled 0
    let B1 := bdlRandomStepX B0
    have h_inv_B0 : HasBDLConeInvariants B0 := hasBDLConeInvariants_bdlIteratedBundled 0
    have h_inv_B1 : HasBDLConeInvariants B1 := hasBDLConeInvariants_bdlRandomStepX B0 h_inv_B0
    have h_inv_dB1 : HasBDLConeInvariants (dualBundled B1) :=
      hasBDLConeInvariants_dualBundled B1 h_inv_B1
    let pcode1 := bdlPerturbedOfBundled (dualBundled B1)
    have h_disc' : rzCoarseParityRule pcode1 bdlSubdivPred (fun _ => 0)
        (syndrome (dualCode (bdlIteratedBundled 1).code) h') + dualPairing (bdlIteratedLZ 1) h' ≠
      rzCoarseParityRule pcode1 bdlSubdivPred (fun _ => 0)
        (syndrome (dualCode (bdlIteratedBundled 1).code) h) + dualPairing (bdlIteratedLZ 1) h :=
      h_disc
    obtain ⟨hh1_syn, hh1'_syn, h_diff1, h_disc1⟩ :=
      stepX_primal_proj_ball_and_parity (dualBundled B1) h_inv_dB1
        (stepXLZ B0 (bdlIteratedLZ 0)) (fun _ => 0) x0 hr0 h h' h_diff h_disc'
    rw [zero_add, zero_add] at h_disc1
    have hlam := bdlLambda_ge_10000
    have hlam_pos : (0 : ℝ) < (bdlLambda : ℝ) := by linarith
    have hr1_0 : 0 ≤ r / (bdlLambda : ℝ) + 7003 :=
      add_nonneg (div_nonneg hr0 (le_of_lt hlam_pos)) (by norm_num)
    have hr1_hi : r / (bdlLambda : ℝ) + 7003 ≤ 7015 := by
      have : r / (bdlLambda : ℝ) ≤ 1 := (div_le_one hlam_pos).mpr (by linarith)
      linarith
    have h_syn_LZ1 : syndrome (dualCode (dualCode B1.code)) (stepXLZ B0 (bdlIteratedLZ 0)) = 0 :=
      cylinder_syndrome_primal_lift (bdlPerturbedOfBundled B0) bdlSubdivPred (bdlIteratedLZ 0)
        (hasUniqueLogicalHomology_bdlIterated 0).h_syn_Z
    have h_res := syndrome_ne_zero_or_of_ball_filling
      (dualCode B1.code) (stepXLZ B0 (bdlIteratedLZ 0))
      (fun axis => x0 axis / (bdlLambda : ℝ)) (r / (bdlLambda : ℝ) + 7003) (10005 * (bdlLambda : ℝ))
      h_syn_LZ1
      (bdlRandomStepX_dual_subcylinder_filling B0 h_inv_B0 _ hr1_0 hr1_hi)
      (projCylinderLZ pcode1 bdlSubdivPred h) (projCylinderLZ pcode1 bdlSubdivPred h')
      h_diff1 h_disc1
    have h_eq_h : syndrome (dualCode B1.code) (projCylinderLZ pcode1 bdlSubdivPred h) =
        coarsePrimalSyndrome pcode1 bdlSubdivPred
          (syndrome (dualCode (bdlIteratedBundled 1).code) h) :=
      hh1_syn
    have h_eq_h' : syndrome (dualCode B1.code) (projCylinderLZ pcode1 bdlSubdivPred h') =
        coarsePrimalSyndrome pcode1 bdlSubdivPred
          (syndrome (dualCode (bdlIteratedBundled 1).code) h') :=
      hh1'_syn
    rwa [h_eq_h, h_eq_h'] at h_res
  | succ m ih =>
    have hlam_pos : (0 : ℝ) < (bdlLambda : ℝ) := Nat.cast_pos.mpr bdlLambda_pos
    let r1 : ℝ := r / (bdlLambda : ℝ) + 7003
    let r2 : ℝ := r1 / (bdlLambda : ℝ) + 7003
    have hr1 : 0 ≤ r1 := add_nonneg (div_nonneg hr0 (le_of_lt hlam_pos)) (by norm_num)
    have hr2 : 0 ≤ r2 := add_nonneg (div_nonneg hr1 (le_of_lt hlam_pos)) (by norm_num)
    have h_sd_eq : scaleDownRadius (2 * (m + 1)) r = scaleDownRadius (2 * m) r2 := by
      have h_2m : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h_2m]; rfl
    rw [h_sd_eq] at hr_hi
    let B := bdlIteratedBundled (m + 1)
    let B1 := bdlRandomStepX B
    have h_inv_B : HasBDLConeInvariants B := hasBDLConeInvariants_bdlIteratedBundled (m + 1)
    have h_inv_B1 : HasBDLConeInvariants B1 := hasBDLConeInvariants_bdlRandomStepX B h_inv_B
    have h_inv_dB1 : HasBDLConeInvariants (dualBundled B1) :=
      hasBDLConeInvariants_dualBundled B1 h_inv_B1
    let ψ1 := rxCleanedParityRule (bdlPerturbedOfBundled B) bdlSubdivPred
      (multiscaleParityRuleDual m) (bdlIteratedLZ (m + 1))
    obtain ⟨hh1_syn, hh1'_syn, h_diff1, h_disc1⟩ :=
      stepX_primal_proj_ball_and_parity (dualBundled B1) h_inv_dB1
        (stepXLZ B (bdlIteratedLZ (m + 1))) ψ1 x0 hr0 h h' h_diff h_disc
    let h1 := projCylinderLZ (bdlPerturbedOfBundled (dualBundled B1)) bdlSubdivPred h
    let h1' := projCylinderLZ (bdlPerturbedOfBundled (dualBundled B1)) bdlSubdivPred h'
    obtain ⟨hh0_syn, hh0'_syn, h_diff0, h_disc0⟩ :=
      stepX_dual_proj_ball_and_parity B h_inv_B
        (bdlIteratedLZ (m + 1)) (multiscaleParityRuleDual m)
        (fun axis => x0 axis / (bdlLambda : ℝ)) hr1 h1 h1' h_diff1 h_disc1
    let h0 := rxCleanedCoarseProj (bdlPerturbedOfBundled B) bdlSubdivPred h1
    let h0' := rxCleanedCoarseProj (bdlPerturbedOfBundled B) bdlSubdivPred h1'
    have h_res := ih hr2 hr_hi h0 h0' _ h_diff0 h_disc0
    have h_eq_h : syndrome (dualCode B.code) h0 =
        rxCleanedCoarseSyndrome (bdlPerturbedOfBundled B) bdlSubdivPred
          (coarsePrimalSyndrome (bdlPerturbedOfBundled (dualBundled B1)) bdlSubdivPred
            (syndrome (dualCode (bdlIteratedBundled (m + 2)).code) h)) :=
      hh0_syn.trans (congr_arg _ hh1_syn)
    have h_eq_h' : syndrome (dualCode B.code) h0' =
        rxCleanedCoarseSyndrome (bdlPerturbedOfBundled B) bdlSubdivPred
          (coarsePrimalSyndrome (bdlPerturbedOfBundled (dualBundled B1)) bdlSubdivPred
            (syndrome (dualCode (bdlIteratedBundled (m + 2)).code) h')) :=
      hh0'_syn.trans (congr_arg _ hh1'_syn)
    rwa [h_eq_h, h_eq_h'] at h_res

end SharedBath
