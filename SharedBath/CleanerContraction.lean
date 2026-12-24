/-
Copyright 2026 The Passive Quantum Memory Authors.
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in
compliance with the License. You may obtain a copy of the License at
https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software distributed under the License is
distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing permissions and limitations under the
License.

Adapted from `passive-quantum-memory`, files `CoarseSyndromeExactness.lean`,
`TwoHopTannerContraction.lean` and `WitnessLiftingAndParityImmunity.lean` in
`Proofs/HierarchicalClusterDecoder`.
Changes: the lemmas hold for arbitrary local cleaners, and the comments are new.
-/
import SharedBath.CleanerSpec

/-!
# A cleaned step contracts the syndrome

After both stages of cleaning, the syndrome is a coarse syndrome, repeated on the three layers. The
coarse syndrome near a set of coarse checks has at most `16/27` times as many violated checks as the
fine syndrome near this set. This is [H], Theorem 4.3. The step also keeps the logical class of a
chain, in the sense of `rxCleanedParityRule_discrepancy_eq`.
-/

noncomputable section

namespace SharedBath

open WeldedHierarchy WeldedHierarchy.BDLDecoder
open scoped Classical

variable [LocalCleaners] {Q M_Z M_X : Type} [Fintype Q] [DecidableEq Q] [Fintype M_Z]
  [DecidableEq M_Z] [Fintype M_X] [DecidableEq M_X]

/-- The coarse chain has the coarse syndrome, and the cleaned syndrome is the coarse syndrome on
each of the three layers. This is [H], Lemma 4.2(ii). -/
theorem rxCleanedCoarseProj_syndrome_eq
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (hov : ∀ (x' : M_X) (z' : M_Z),
      (Finset.univ.filter (fun q' : Q => pcode.checkX x' q' ≠ 0 ∧ pcode.checkZ z' q' ≠ 0)).card ≤ 2)
    (hq_z : ∀ q, ∃ z, pcode.checkZ z q ≠ 0)
    (h_conn : HasConnectedXLinks pcode)
    (h : BDLStepXQ pcode M → ZMod 2) :
    syndrome (dualCode pcode) (rxCleanedCoarseProj pcode M h) =
      rxCleanedCoarseSyndrome pcode M (syndrome (dualCode (bdlCylinderStepX pcode M)) h) ∧
    (let S := syndrome (dualCode (bdlCylinderStepX pcode M)) h
     let S2 := S + syndrome (dualCode (bdlCylinderStepX pcode M)) (cleanTwoStageRX pcode M S)
     S2 = embedCoarseStepXMZ pcode M (rxCleanedCoarseSyndrome pcode M S)) := by
  let D_1 := dualCode (bdlCylinderStepX pcode M)
  let S := syndrome D_1 h
  let h2 := h + cleanTwoStageRX pcode M S
  have h2_X : ∀ x : M_X, restrictCX2 pcode M x (syndrome D_1 h2) = 0 :=
    restrictCX2_syndrome_add_cleanTwoStageRX_eq_zero pcode M hov h_conn h
  have h2_Q : ∀ q0 : Q, restrictCQ2 pcode M q0 (syndrome D_1 h2) = 0 :=
    restrictCQ2_syndrome_add_cleanTwoStageRX_eq_zero pcode M hov h_conn h
  have h_s2 : S + syndrome D_1 (cleanTwoStageRX pcode M S) = syndrome D_1 h2 :=
    (map_add (syndrome D_1) h (cleanTwoStageRX pcode M S)).symm
  have h_comm : syndrome (dualCode pcode) (rxCleanedCoarseProj pcode M h) =
      rxCleanedCoarseSyndrome pcode M S := by
    ext z0
    have h_z0 := syndrome_cz2_eq_coarse_of_cx2_cq2_zero pcode M hov hq_z h_conn h2 h2_X h2_Q z0 0
    have h_z0_apply : rxCleanedCoarseSyndrome pcode M S z0 =
        syndrome D_1 h2 (Sum.inr (Sum.inr (z0, 0))) := by
      dsimp [rxCleanedCoarseSyndrome]
      exact congr_fun h_s2 (Sum.inr (Sum.inr (z0, 0)))
    rw [h_z0_apply]
    exact h_z0.symm
  refine ⟨h_comm, ?_⟩
  (try dsimp only [])
  rw [h_s2]
  ext mZ
  rcases mZ with mZX | ⟨mZQ | ⟨z0, b⟩⟩
  · have h_x := congr_fun (h2_X (cX2OwnerX pcode M mZX)) (Sum.inl mZX)
    dsimp [restrictCX2, restrictStepXMZ] at h_x
    have hm : stepXMZOwnerTanner pcode M (Sum.inl mZX) ∈
        ({inVX (cX2OwnerX pcode M mZX)} : Finset _) :=
      Finset.mem_singleton_self _
    rw [ite_eq_left hm] at h_x
    exact h_x
  · have h_q := congr_fun (h2_Q (cQ2OwnerQ pcode M mZQ)) (Sum.inr (Sum.inl mZQ))
    dsimp [restrictCQ2, restrictStepXMZ] at h_q
    have hm : stepXMZOwnerTanner pcode M (Sum.inr (Sum.inl mZQ)) ∈
        ({inVQ (cQ2OwnerQ pcode M mZQ)} : Finset _) :=
      Finset.mem_singleton_self _
    rw [ite_eq_left hm] at h_q
    exact h_q
  · rw [syndrome_cz2_eq_coarse_of_cx2_cq2_zero pcode M hov hq_z h_conn h2 h2_X h2_Q z0 b]
    dsimp [embedCoarseStepXMZ]
    exact congr_fun h_comm z0

/-- The coarse `Z`-checks in `K` that are violated after a cleaned step. -/
noncomputable def activeCoarseZInK
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (K : Finset (TannerVertex Q M_Z M_X))
    (S : BDLStepXMZ pcode M → ZMod 2) : Finset M_Z :=
  Finset.univ.filter (fun z0 : M_Z =>
    inVZ z0 ∈ K ∧ rxCleanedCoarseSyndrome pcode M S z0 ≠ 0)

/-- The weight of a syndrome on `K` is at least the sum of its weights on the cylinders, on the
stars and on the violated coarse checks in `K`. -/
lemma syndromeWeightNat_restrictStepXMZ_ge
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (K : Finset (TannerVertex Q M_Z M_X))
    (S : BDLStepXMZ pcode M → ZMod 2) :
    let K_Z := activeCoarseZInK pcode M K S
    let K_Q := Finset.univ.filter (fun q0 : Q => inVQ q0 ∈ K)
    let K_X := Finset.univ.filter (fun x : M_X => inVX x ∈ K)
    (∑ x ∈ K_X, weightCX2OnCyl pcode M x S) +
    (∑ q0 ∈ K_Q, weightCQ2OnStarStep pcode M q0 S) +
    (∑ z0 ∈ K_Z, weightCZ2OnCheck pcode M z0 S) ≤
      syndromeWeightNat (restrictStepXMZ pcode M K S) := by
  intro K_Z K_Q K_X
  have h_rhs : syndromeWeightNat (restrictStepXMZ pcode M K S) =
      (Finset.univ.filter (fun mZX : BDLCX2 pcode M =>
        cX2OwnerX pcode M mZX ∈ K_X ∧ S (Sum.inl mZX) ≠ 0)).card +
      (Finset.univ.filter (fun mZQ : BDLCQ2 pcode M =>
        cQ2OwnerQ pcode M mZQ ∈ K_Q ∧ S (Sum.inr (Sum.inl mZQ)) ≠ 0)).card +
      (Finset.univ.filter (fun mZZ : BDLCZ2 M_Z =>
        inVZ mZZ.1 ∈ K ∧ S (Sum.inr (Sum.inr mZZ)) ≠ 0)).card := by
    dsimp [syndromeWeightNat]
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
        Fintype.sum_sum_type (α₁ := BDLCX2 pcode M), Fintype.sum_sum_type (α₁ := BDLCQ2 pcode M),
        ← add_assoc]
    congr 1
    · congr 1
      · apply Finset.sum_congr rfl; intro mZX _
        by_cases hm : inVX (cX2OwnerX pcode M mZX) ∈ K <;>
          simp [restrictStepXMZ, stepXMZOwnerTanner, K_X, hm]
      · apply Finset.sum_congr rfl; intro mZQ _
        by_cases hm : inVQ (cQ2OwnerQ pcode M mZQ) ∈ K <;>
          simp [restrictStepXMZ, stepXMZOwnerTanner, K_Q, hm]
    · apply Finset.sum_congr rfl; intro mZZ _
      by_cases hm : inVZ mZZ.1 ∈ K <;> simp [restrictStepXMZ, stepXMZOwnerTanner, cZ2OwnerZ, hm]
  rw [h_rhs]
  have hX_eq : ∀ x ∈ K_X,
      weightCX2OnCyl pcode M x S =
        (Finset.univ.filter (fun mZX : BDLCX2 pcode M =>
          cX2OwnerX pcode M mZX = x ∧ S (Sum.inl mZX) ≠ 0)).card := by
    intro x _
    dsimp [weightCX2OnCyl, syndromeWeightNat]
    rw [Finset.card_filter, Finset.card_filter,
        Fintype.sum_sum_type (α₁ := BDLCX2 pcode M), Fintype.sum_sum_type (α₁ := BDLCQ2 pcode M)]
    have hQ0 : (∑ mZQ : BDLCQ2 pcode M,
        if ¬restrictCX2 pcode M x S (Sum.inr (Sum.inl mZQ)) = 0 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun mZQ _ => by
        simp [restrictCX2, restrictStepXMZ, stepXMZOwnerTanner, inVQ, inVX]
    have hZ0 : (∑ mZZ : BDLCZ2 M_Z,
        if ¬restrictCX2 pcode M x S (Sum.inr (Sum.inr mZZ)) = 0 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun mZZ _ => by
        simp [restrictCX2, restrictStepXMZ, stepXMZOwnerTanner, inVZ, inVX]
    rw [hQ0, hZ0, add_zero, add_zero]
    apply Finset.sum_congr rfl; intro mZX _
    simp [restrictCX2, restrictStepXMZ, stepXMZOwnerTanner, inVX]
  have hX : (∑ x ∈ K_X, weightCX2OnCyl pcode M x S) ≤
      (Finset.univ.filter (fun mZX : BDLCX2 pcode M =>
        cX2OwnerX pcode M mZX ∈ K_X ∧ S (Sum.inl mZX) ≠ 0)).card := by
    rw [Finset.sum_congr rfl hX_eq]
    exact sum_owner_subset_le (cX2OwnerX pcode M) (fun mZX => S (Sum.inl mZX) ≠ 0) K_X
  have hQ := sum_owner_subset_le (cQ2OwnerQ pcode M) (fun mZQ => S (Sum.inr (Sum.inl mZQ)) ≠ 0) K_Q
  change (∑ q0 ∈ K_Q, weightCQ2OnStarStep pcode M q0 S) ≤ _ at hQ
  have hZ1 := sum_owner_subset_le (fun mZZ : BDLCZ2 M_Z => mZZ.1)
    (fun mZZ => S (Sum.inr (Sum.inr mZZ)) ≠ 0) K_Z
  have hZ2 : (Finset.univ.filter (fun mZZ : BDLCZ2 M_Z =>
      mZZ.1 ∈ K_Z ∧ S (Sum.inr (Sum.inr mZZ)) ≠ 0)).card ≤
      (Finset.univ.filter (fun mZZ : BDLCZ2 M_Z =>
        inVZ mZZ.1 ∈ K ∧ S (Sum.inr (Sum.inr mZZ)) ≠ 0)).card := by
    apply Finset.card_le_card
    intro mZZ hmZZ
    rw [Finset.mem_filter] at hmZZ ⊢
    refine ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmZZ.2.1).2.1, hmZZ.2.2⟩
  have hZ_eq : ∀ z0 ∈ K_Z,
      weightCZ2OnCheck pcode M z0 S =
        (Finset.univ.filter (fun mZZ : BDLCZ2 M_Z =>
          mZZ.1 = z0 ∧ S (Sum.inr (Sum.inr mZZ)) ≠ 0)).card := by
    intro z0 _
    dsimp [weightCZ2OnCheck]
    rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single z0]
    · apply Finset.sum_congr rfl; intro b _; simp
    · intro z _ hne
      apply Finset.sum_eq_zero; intro b _
      rw [ite_eq_right (fun hc => hne hc.1)]
    · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
  have hZ : (∑ z0 ∈ K_Z, weightCZ2OnCheck pcode M z0 S) ≤
      (Finset.univ.filter (fun mZZ : BDLCZ2 M_Z =>
        inVZ mZZ.1 ∈ K ∧ S (Sum.inr (Sum.inr mZZ)) ≠ 0)).card := by
    rw [Finset.sum_congr rfl hZ_eq]
    exact hZ1.trans hZ2
  exact add_le_add (add_le_add hX hQ) hZ

/-- The cleaner of the star `q0` acts only on the `Z`-checks that contain `q0`. -/
lemma checkZ_ne_zero_of_exportQZ_cleanStarQ_ne_zero
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (S1 : BDLStepXMZ pcode M → ZMod 2) (q0 : Q) (z0 : M_Z) (b : Fin 3)
    (h_nz : exportQZ pcode M (cleanStarQ pcode M S1 q0) (z0, b) ≠ 0) :
    pcode.checkZ z0 q0 ≠ 0 := by
  dsimp [exportQZ, syndrome, f2Syndrome, dualCode, dualF2ChainComplex, bdlCylinderStepX] at h_nz
  have h_ex : ∃ q : BDLStepXQ pcode M,
      bdlStepXCheckZ pcode M (Sum.inr (Sum.inr (z0, b))) q *
        splitStepXQQ pcode M (cleanStarQ pcode M S1 q0) q ≠ 0 := by
    by_contra h_all; push Not at h_all
    exact h_nz (Finset.sum_eq_zero (fun q _ => h_all q))
  rcases h_ex with ⟨qX | ⟨v0, b'⟩, hq⟩
  · exact False.elim (hq (mul_zero _))
  · have h_v_nz : cleanStarQ pcode M S1 q0 (Sum.inr (v0, b')) ≠ 0 :=
      fun h0 => hq (by dsimp [splitStepXQQ]; rw [h0, mul_zero])
    obtain ⟨qQ', h_eq, h_own⟩ := cleanStarQ_support pcode M S1 q0 _ h_v_nz
    injection h_eq with h_eq; subst h_eq
    have h_gqz : bdlGQZ1 pcode M (z0, b) (v0, b') ≠ 0 :=
      fun h0 => hq (by dsimp [bdlStepXCheckZ]; rw [h0, zero_mul])
    rcases v0 with q_in | (⟨eZ, j⟩ | eZ)
    · exact False.elim (h_gqz rfl)
    · exact False.elim (h_gqz rfl)
    · dsimp [bdlGQZ1] at h_gqz
      split_ifs at h_gqz with hc
      · dsimp [cQ1OwnerQ, xq0OwnerQ] at h_own
        rw [← hc.1, ← h_own]
        exact eZ.property
      · exact False.elim (h_gqz rfl)

/-- The first stage does not change the coarse checks. -/
lemma syndrome_cleanStage1X_cz2_eq_zero
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (S : BDLStepXMZ pcode M → ZMod 2) (mZZ : BDLCZ2 M_Z) :
    syndrome (dualCode (bdlCylinderStepX pcode M)) (cleanStage1X pcode M S)
      (Sum.inr (Sum.inr mZZ)) = 0 := by
  dsimp [cleanStage1X]
  rw [map_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro x _
  dsimp [syndrome, f2Syndrome, dualCode, dualF2ChainComplex, bdlCylinderStepX]
  apply Finset.sum_eq_zero
  intro q _
  rcases q with qX | qQ
  · exact zero_mul _
  · have h0 : cleanCylinderX pcode M S x (Sum.inr qQ) = 0 := by
      by_contra h_nz
      obtain ⟨qX', h_eq, _⟩ := cleanCylinderX_support pcode M S x _ h_nz
      nomatch h_eq
    rw [h0, mul_zero]

/-- The cleaner of a star has no part on the cylinders. -/
lemma splitStepXQ_Q_cleanStarQ
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (S1 : BDLStepXMZ pcode M → ZMod 2) (q0 : Q) :
    splitStepXQQ pcode M (cleanStarQ pcode M S1 q0) = cleanStarQ pcode M S1 q0 := by
  ext q
  rcases q with qX | qQ
  · dsimp [splitStepXQQ]
    symm
    by_contra h_nz
    obtain ⟨qQ', h_eq, _⟩ := cleanStarQ_support pcode M S1 q0 _ h_nz
    nomatch h_eq
  · rfl

/-- Each violated coarse check in `K` is violated on three layers. On each layer it was violated
before, or a star in `K` moves a violated check there. -/
lemma three_mul_card_activeCoarseZInK_le
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (hov : ∀ (x' : M_X) (z' : M_Z),
      (Finset.univ.filter (fun q' : Q => pcode.checkX x' q' ≠ 0 ∧ pcode.checkZ z' q' ≠ 0)).card ≤ 2)
    (hZ : ∀ q0 : Q, ∃ z0 : M_Z, pcode.checkZ z0 q0 ≠ 0)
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
      inVQ q0 ∈ K) :
    let D_1 := dualCode (bdlCylinderStepX pcode M)
    let S := syndrome D_1 h
    let S1 := S + syndrome D_1 (cleanStage1X pcode M S)
    let K_Z := activeCoarseZInK pcode M K S
    let K_Q := Finset.univ.filter (fun q0 : Q => inVQ q0 ∈ K)
    3 * K_Z.card ≤
      (∑ z0 ∈ K_Z, weightCZ2OnCheck pcode M z0 S) +
      (∑ q0 ∈ K_Q, (Finset.univ.filter (fun mZZ : BDLCZ2 M_Z =>
        exportQZ pcode M (cleanStarQ pcode M S1 q0) mZZ ≠ 0)).card) := by
  intro D_1 S S1 K_Z K_Q
  have h_pt : ∀ z0 ∈ K_Z, ∀ b : Fin 3,
      1 ≤ (if S (Sum.inr (Sum.inr (z0, b))) ≠ 0 then 1 else 0) +
          ∑ q0 ∈ K_Q,
            (if exportQZ pcode M (cleanStarQ pcode M S1 q0) (z0, b) ≠ 0 then 1 else 0) := by
    intro z0 hz0 b
    apply one_le_ite_add_sum_ite_of_add_sum_ne_zero
    have hz0_act : rxCleanedCoarseSyndrome pcode M S z0 ≠ 0 := (Finset.mem_filter.mp hz0).2.2
    have hz0_K : inVZ z0 ∈ K := (Finset.mem_filter.mp hz0).2.1
    have h_s2 := congr_fun (rxCleanedCoarseProj_syndrome_eq pcode M hov hZ h_conn h).2
      (Sum.inr (Sum.inr (z0, b)))
    dsimp [embedCoarseStepXMZ] at h_s2
    change (S + syndrome D_1 (cleanTwoStageRX pcode M S)) (Sum.inr (Sum.inr (z0, b))) =
      rxCleanedCoarseSyndrome pcode M S z0 at h_s2
    have h_decomp : (S + syndrome D_1 (cleanTwoStageRX pcode M S)) (Sum.inr (Sum.inr (z0, b))) =
        S (Sum.inr (Sum.inr (z0, b))) +
          ∑ q0 ∈ K_Q, exportQZ pcode M (cleanStarQ pcode M S1 q0) (z0, b) := by
      change S (Sum.inr (Sum.inr (z0, b))) +
        syndrome D_1 (cleanStage1X pcode M S + cleanStage2Q pcode M S1)
          (Sum.inr (Sum.inr (z0, b))) = _
      rw [map_add, Pi.add_apply, syndrome_cleanStage1X_cz2_eq_zero, zero_add]
      congr 1
      dsimp [cleanStage2Q]
      rw [map_sum, Finset.sum_apply]
      have h_eq_exp : ∀ q0 : Q,
          syndrome D_1 (cleanStarQ pcode M S1 q0) (Sum.inr (Sum.inr (z0, b))) =
            exportQZ pcode M (cleanStarQ pcode M S1 q0) (z0, b) := by
        intro q0
        unfold exportQZ
        rw [splitStepXQ_Q_cleanStarQ]
      simp_rw [h_eq_exp]
      symm
      apply Finset.sum_subset (Finset.subset_univ K_Q)
      intro q0 _ hq0_not
      by_contra h_exp_nz
      have h_chk : pcode.checkZ z0 q0 ≠ 0 :=
        checkZ_ne_zero_of_exportQZ_cleanStarQ_ne_zero pcode M S1 q0 z0 b h_exp_nz
      have h_inK : inVQ q0 ∈ K := hK_Z_to_Q z0 q0 hz0_K h_chk ⟨b, h_exp_nz⟩
      exact hq0_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_inK⟩)
    rw [← h_decomp, h_s2]
    exact hz0_act
  have h_sum_b : ∀ z0 ∈ K_Z,
      3 ≤ weightCZ2OnCheck pcode M z0 S +
          ∑ b : Fin 3, ∑ q0 ∈ K_Q,
            (if exportQZ pcode M (cleanStarQ pcode M S1 q0) (z0, b) ≠ 0 then 1 else 0) := by
    intro z0 hz0
    have h1 := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => h_pt z0 hz0 b)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      Finset.sum_add_distrib] at h1
    dsimp [weightCZ2OnCheck]
    rw [Finset.card_filter]
    exact h1
  have h_sum_z0 := Finset.sum_le_sum h_sum_b
  simp only [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib] at h_sum_z0
  rw [Nat.mul_comm] at h_sum_z0
  refine h_sum_z0.trans (Nat.add_le_add_left ?_ _)
  have h_swap : (∑ z0 ∈ K_Z, ∑ b : Fin 3, ∑ q0 ∈ K_Q,
      (if exportQZ pcode M (cleanStarQ pcode M S1 q0) (z0, b) ≠ 0 then 1 else 0)) =
      ∑ q0 ∈ K_Q, ∑ z0 ∈ K_Z, ∑ b : Fin 3,
        (if exportQZ pcode M (cleanStarQ pcode M S1 q0) (z0, b) ≠ 0 then 1 else 0) := by
    rw [Finset.sum_congr rfl (fun z0 _ => Finset.sum_comm)]
    exact Finset.sum_comm
  rw [h_swap]
  apply Finset.sum_le_sum
  intro q0 _
  rw [Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ K_Z)

/-- The cleaner of a cylinder has no part on the stars. -/
lemma splitStepXQ_X_cleanCylinderX
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (S : BDLStepXMZ pcode M → ZMod 2) (x : M_X) :
    splitStepXQX pcode M (cleanCylinderX pcode M S x) = cleanCylinderX pcode M S x := by
  ext q
  rcases q with qX | qQ
  · rfl
  · dsimp [splitStepXQX]
    symm
    by_contra h_nz
    obtain ⟨qX', h_eq, _⟩ := cleanCylinderX_support pcode M S x _ h_nz
    nomatch h_eq

/-- After the first stage, the syndrome on a star in `K` is the old one plus the exports of the
cylinders in `K`. -/
lemma s1_cq2_eq_sum_KX
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (K : Finset (TannerVertex Q M_Z M_X))
    (S : BDLStepXMZ pcode M → ZMod 2)
    (hK_Q_to_X : ∀ q0 : Q, ∀ x : M_X,
      inVQ q0 ∈ K → pcode.checkX x q0 ≠ 0 →
      restrictCQ2 pcode M q0
        (syndrome (dualCode (bdlCylinderStepX pcode M)) (cleanCylinderX pcode M S x)) ≠ 0 →
      inVX x ∈ K)
    (q0 : Q) (hq0_K : inVQ q0 ∈ K) (mZQ : BDLCQ2 pcode M) (hmZQ : cQ2OwnerQ pcode M mZQ = q0) :
    (S + syndrome (dualCode (bdlCylinderStepX pcode M)) (cleanStage1X pcode M S))
      (Sum.inr (Sum.inl mZQ)) =
    S (Sum.inr (Sum.inl mZQ)) +
      ∑ x ∈ Finset.univ.filter (fun x : M_X => inVX x ∈ K),
        exportXQ pcode M (cleanCylinderX pcode M S x) mZQ := by
  have h_eq_exp : ∀ x : M_X,
      syndrome (dualCode (bdlCylinderStepX pcode M)) (cleanCylinderX pcode M S x)
          (Sum.inr (Sum.inl mZQ)) =
        exportXQ pcode M (cleanCylinderX pcode M S x) mZQ := by
    intro x
    unfold exportXQ
    rw [splitStepXQ_X_cleanCylinderX]
  rw [Pi.add_apply]
  congr 1
  dsimp [cleanStage1X]
  rw [map_sum, Finset.sum_apply]
  simp_rw [h_eq_exp]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx_not
  by_contra h_exp_nz
  have h_rest_nz : restrictCQ2 pcode M q0
      (syndrome (dualCode (bdlCylinderStepX pcode M)) (cleanCylinderX pcode M S x)) ≠ 0 := by
    intro h0
    have h_at := congr_fun h0 (Sum.inr (Sum.inl mZQ))
    dsimp [restrictCQ2, restrictStepXMZ] at h_at
    have hm : stepXMZOwnerTanner pcode M (Sum.inr (Sum.inl mZQ)) ∈ ({inVQ q0} : Finset _) := by
      simp [stepXMZOwnerTanner, hmZQ]
    rw [ite_eq_left hm, h_eq_exp] at h_at
    exact h_exp_nz h_at
  have h_chk : pcode.checkX x q0 ≠ 0 := by
    intro h_chk0
    exact h_rest_nz (restrictCQ2_syndrome_eq_zero_of_support_cyl_checkX_eq_zero pcode M x q0 h_chk0
      (cleanCylinderX pcode M S x) (cleanCylinderX_support pcode M S x))
  have hx_K : inVX x ∈ K := hK_Q_to_X q0 x hq0_K h_chk h_rest_nz
  exact hx_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_K⟩)

/-- After the first stage, the collapsed weight on the stars in `K` is at most the old weight plus
the exports of the cylinders in `K`. -/
lemma sum_weightNetCQ2OnStar_le
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (K : Finset (TannerVertex Q M_Z M_X))
    (S : BDLStepXMZ pcode M → ZMod 2)
    (hK_Q_to_X : ∀ q0 : Q, ∀ x : M_X,
      inVQ q0 ∈ K → pcode.checkX x q0 ≠ 0 →
      restrictCQ2 pcode M q0
        (syndrome (dualCode (bdlCylinderStepX pcode M)) (cleanCylinderX pcode M S x)) ≠ 0 →
      inVX x ∈ K) :
    let D_1 := dualCode (bdlCylinderStepX pcode M)
    let S1 := S + syndrome D_1 (cleanStage1X pcode M S)
    let K_Q := Finset.univ.filter (fun q0 : Q => inVQ q0 ∈ K)
    let K_X := Finset.univ.filter (fun x : M_X => inVX x ∈ K)
    (∑ q0 ∈ K_Q, weightNetCQ2OnStar pcode M q0 S1) ≤
      (∑ q0 ∈ K_Q, weightCQ2OnStarStep pcode M q0 S) +
      (∑ x ∈ K_X, weightNetExportXQ pcode M (cleanCylinderX pcode M S x)) := by
  intro D_1 S1 K_Q K_X
  have h_star : ∀ q0 ∈ K_Q,
      weightNetCQ2OnStar pcode M q0 S1 ≤
        weightCQ2OnStarStep pcode M q0 S +
        ∑ x ∈ K_X,
          ((Finset.univ.filter (fun p : ActiveZ pcode × Fin 3 =>
              p.1.val.1 = q0 ∧
              (∑ k : Fin (M + 1), exportXQ pcode M (cleanCylinderX pcode M S x)
                (Sum.inl (p.1, k, p.2))) ≠ 0)).card +
           (Finset.univ.filter (fun p : ActiveZ pcode × Fin 2 =>
              p.1.val.1 = q0 ∧
              exportXQ pcode M (cleanCylinderX pcode M S x) (Sum.inr (p.1, p.2)) ≠ 0)).card) := by
    intro q0 hq0
    have hq0_K : inVQ q0 ∈ K := (Finset.mem_filter.mp hq0).2
    rw [weightNetCQ2OnStar_eq_cards]
    have h_arm : (Finset.univ.filter (fun p : ActiveZ pcode × Fin 3 =>
        p.1.val.1 = q0 ∧
          (∑ k : Fin (M + 1), S1 (Sum.inr (Sum.inl (Sum.inl (p.1, k, p.2))))) ≠ 0)).card ≤
        (Finset.univ.filter (fun p : ActiveZ pcode × Fin (M + 1) × Fin 3 =>
          p.1.val.1 = q0 ∧ S (Sum.inr (Sum.inl (Sum.inl p))) ≠ 0)).card +
        ∑ x ∈ K_X, (Finset.univ.filter (fun p : ActiveZ pcode × Fin 3 =>
          p.1.val.1 = q0 ∧
          (∑ k : Fin (M + 1), exportXQ pcode M (cleanCylinderX pcode M S x)
            (Sum.inl (p.1, k, p.2))) ≠ 0)).card := by
      rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Finset.card_filter, Fintype.sum_prod_type]
      rw [Finset.sum_comm (s := K_X), ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro eZ _
      rw [Finset.sum_comm (s := Finset.univ), Finset.sum_comm (s := K_X), ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro b _
      by_cases heZ : eZ.val.1 = q0
      · simp only [heZ, true_and]
        split_ifs with h_sum_nz
        · have h_expand : (∑ k : Fin (M + 1), S1 (Sum.inr (Sum.inl (Sum.inl (eZ, k, b))))) =
              (∑ k : Fin (M + 1), S (Sum.inr (Sum.inl (Sum.inl (eZ, k, b))))) +
              ∑ x ∈ K_X, ∑ k : Fin (M + 1),
                exportXQ pcode M (cleanCylinderX pcode M S x) (Sum.inl (eZ, k, b)) := by
            have hk : ∀ k : Fin (M + 1), S1 (Sum.inr (Sum.inl (Sum.inl (eZ, k, b)))) =
                S (Sum.inr (Sum.inl (Sum.inl (eZ, k, b)))) +
                ∑ x ∈ K_X, exportXQ pcode M (cleanCylinderX pcode M S x) (Sum.inl (eZ, k, b)) :=
              fun k => s1_cq2_eq_sum_KX pcode M K S hK_Q_to_X q0 hq0_K (Sum.inl (eZ, k, b)) heZ
            simp_rw [hk, Finset.sum_add_distrib]
            congr 1
            exact Finset.sum_comm
          rw [h_expand] at h_sum_nz
          have h1 := one_le_ite_add_sum_ite_of_add_sum_ne_zero K_X
            (∑ k : Fin (M + 1), S (Sum.inr (Sum.inl (Sum.inl (eZ, k, b)))))
            (fun x => ∑ k : Fin (M + 1),
              exportXQ pcode M (cleanCylinderX pcode M S x) (Sum.inl (eZ, k, b)))
            h_sum_nz
          have h2 : (if (∑ k : Fin (M + 1), S (Sum.inr (Sum.inl (Sum.inl (eZ, k, b))))) ≠ 0
                then 1 else 0) ≤
              ∑ k : Fin (M + 1),
                if S (Sum.inr (Sum.inl (Sum.inl (eZ, k, b)))) ≠ 0 then 1 else 0 := by
            split_ifs with hs_nz
            · exact one_le_sum_ite_of_sum_ne_zero Finset.univ _ hs_nz
            · exact Nat.zero_le _
          omega
        · exact Nat.zero_le _
      · simp [heZ]
    have h_vert : (Finset.univ.filter (fun p : ActiveZ pcode × Fin 2 =>
        p.1.val.1 = q0 ∧ S1 (Sum.inr (Sum.inl (Sum.inr (p.1, p.2)))) ≠ 0)).card ≤
        (Finset.univ.filter (fun p : ActiveZ pcode × Fin 2 =>
          p.1.val.1 = q0 ∧ S (Sum.inr (Sum.inl (Sum.inr p))) ≠ 0)).card +
        ∑ x ∈ K_X, (Finset.univ.filter (fun p : ActiveZ pcode × Fin 2 =>
          p.1.val.1 = q0 ∧
          exportXQ pcode M (cleanCylinderX pcode M S x) (Sum.inr (p.1, p.2)) ≠ 0)).card := by
      rw [Finset.card_filter, Finset.card_filter]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm (s := K_X), ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro ⟨eZ, v⟩ _
      by_cases heZ : eZ.val.1 = q0
      · simp only [heZ, true_and]
        by_cases h_nz : S1 (Sum.inr (Sum.inl (Sum.inr (eZ, v)))) ≠ 0
        · rw [ite_eq_left h_nz]
          have h_s1_v := s1_cq2_eq_sum_KX pcode M K S hK_Q_to_X q0 hq0_K (Sum.inr (eZ, v)) heZ
          change S1 (Sum.inr (Sum.inl (Sum.inr (eZ, v)))) = _ at h_s1_v
          rw [h_s1_v] at h_nz
          exact one_le_ite_add_sum_ite_of_add_sum_ne_zero K_X _ _ h_nz
        · rw [ite_eq_right h_nz]
          exact Nat.zero_le _
      · simp [heZ]
    have h_cq2_eq : weightCQ2OnStarStep pcode M q0 S =
        (Finset.univ.filter (fun p : ActiveZ pcode × Fin (M + 1) × Fin 3 =>
          p.1.val.1 = q0 ∧ S (Sum.inr (Sum.inl (Sum.inl p))) ≠ 0)).card +
        (Finset.univ.filter (fun p : ActiveZ pcode × Fin 2 =>
          p.1.val.1 = q0 ∧ S (Sum.inr (Sum.inl (Sum.inr p))) ≠ 0)).card := by
      dsimp [weightCQ2OnStarStep]
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
          Fintype.sum_sum_type (α₁ := ActiveZ pcode × Fin (M + 1) × Fin 3)]
      rfl
    rw [h_cq2_eq, Finset.sum_add_distrib]
    omega
  have h_sum := Finset.sum_le_sum h_star
  rw [Finset.sum_add_distrib] at h_sum
  refine h_sum.trans (Nat.add_le_add_left ?_ _)
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro x _
  dsimp [weightNetExportXQ]
  rw [Finset.sum_add_distrib]
  have h1 := sum_owner_subset_le (fun p : ActiveZ pcode × Fin 3 => p.1.val.1)
    (fun p => (∑ k : Fin (M + 1), exportXQ pcode M (cleanCylinderX pcode M S x)
      (Sum.inl (p.1, k, p.2))) ≠ 0) K_Q
  have h2 : (Finset.univ.filter (fun p : ActiveZ pcode × Fin 3 =>
      p.1.val.1 ∈ K_Q ∧
      (∑ k : Fin (M + 1), exportXQ pcode M (cleanCylinderX pcode M S x)
        (Sum.inl (p.1, k, p.2))) ≠ 0)).card ≤
      (Finset.univ.filter (fun p : ActiveZ pcode × Fin 3 =>
        (∑ k : Fin (M + 1), exportXQ pcode M (cleanCylinderX pcode M S x)
          (Sum.inl (p.1, k, p.2))) ≠ 0)).card :=
    Finset.card_le_card fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩
  have h3 := sum_owner_subset_le (fun p : ActiveZ pcode × Fin 2 => p.1.val.1)
    (fun p => exportXQ pcode M (cleanCylinderX pcode M S x) (Sum.inr (p.1, p.2)) ≠ 0) K_Q
  have h4 : (Finset.univ.filter (fun p : ActiveZ pcode × Fin 2 =>
      p.1.val.1 ∈ K_Q ∧
      exportXQ pcode M (cleanCylinderX pcode M S x) (Sum.inr (p.1, p.2)) ≠ 0)).card ≤
      (Finset.univ.filter (fun p : ActiveZ pcode × Fin 2 =>
        exportXQ pcode M (cleanCylinderX pcode M S x) (Sum.inr (p.1, p.2)) ≠ 0)).card :=
    Finset.card_le_card fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩
  exact add_le_add (h1.trans h2) (h3.trans h4)

/-- The contraction by `16/27` on a set `K` of cylinders, stars and coarse checks that contains with
a check or a star everything that exports to it. -/
theorem rxCleanedCoarseSyndrome_component_contraction
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (hov : ∀ (x' : M_X) (z' : M_Z),
      (Finset.univ.filter (fun q' : Q => pcode.checkX x' q' ≠ 0 ∧ pcode.checkZ z' q' ≠ 0)).card ≤ 2)
    (hZ : ∀ q0 : Q, ∃ z0 : M_Z, pcode.checkZ z0 q0 ≠ 0)
    (h_conn : HasConnectedXLinks pcode)
    (K : Finset (TannerVertex Q M_Z M_X))
    (S : BDLStepXMZ pcode M → ZMod 2)
    (hS : ∃ h : BDLStepXQ pcode M → ZMod 2,
      syndrome (dualCode (bdlCylinderStepX pcode M)) h = S)
    (hK_Z_to_Q : ∀ z0 : M_Z, ∀ q0 : Q,
      inVZ z0 ∈ K → pcode.checkZ z0 q0 ≠ 0 →
      (∃ b : Fin 3, exportQZ pcode M
        (cleanStarQ pcode M (S + syndrome (dualCode (bdlCylinderStepX pcode M))
          (cleanStage1X pcode M S)) q0) (z0, b) ≠ 0) →
      inVQ q0 ∈ K)
    (hK_Q_to_X : ∀ q0 : Q, ∀ x : M_X,
      inVQ q0 ∈ K → pcode.checkX x q0 ≠ 0 →
      restrictCQ2 pcode M q0
        (syndrome (dualCode (bdlCylinderStepX pcode M)) (cleanCylinderX pcode M S x)) ≠ 0 →
      inVX x ∈ K) :
    27 * (activeCoarseZInK pcode M K S).card ≤
      16 * syndromeWeightNat (restrictStepXMZ pcode M K S) := by
  rcases hS with ⟨h, rfl⟩
  let D_1 := dualCode (bdlCylinderStepX pcode M)
  let S := syndrome D_1 h
  let S1 := S + syndrome D_1 (cleanStage1X pcode M S)
  let K_Z := activeCoarseZInK pcode M K S
  let K_Q := Finset.univ.filter (fun q0 : Q => inVQ q0 ∈ K)
  let K_X := Finset.univ.filter (fun x : M_X => inVX x ∈ K)
  have h_step2 := three_mul_card_activeCoarseZInK_le pcode M hov hZ h_conn K h hK_Z_to_Q
  change 3 * K_Z.card ≤
    (∑ z0 ∈ K_Z, weightCZ2OnCheck pcode M z0 S) +
    (∑ q0 ∈ K_Q, (Finset.univ.filter (fun mZZ : BDLCZ2 M_Z =>
      exportQZ pcode M (cleanStarQ pcode M S1 q0) mZZ ≠ 0)).card) at h_step2
  have h1_cyl : ∀ x : M_X,
      restrictCX2 pcode M x (syndrome D_1 (h + cleanStage1X pcode M S)) = 0 :=
    restrictCX2_syndrome_add_cleanStage1X_eq_zero pcode M hov h_conn h
  have h_star_spec : ∀ q0 ∈ K_Q,
      3 * (Finset.univ.filter (fun mZZ : BDLCZ2 M_Z =>
        exportQZ pcode M (cleanStarQ pcode M S1 q0) mZZ ≠ 0)).card ≤
        4 * weightNetCQ2OnStar pcode M q0 S1 := by
    intro q0 _
    have h_s1_eq : S1 = syndrome D_1 (h + cleanStage1X pcode M S) :=
      (map_add (syndrome D_1) h (cleanStage1X pcode M S)).symm
    rw [h_s1_eq]
    exact (cleanStarQ_spec pcode M hov h_conn (h + cleanStage1X pcode M S) h1_cyl q0).2.2.1
  have h_sum_star := Finset.sum_le_sum h_star_spec
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h_sum_star
  have h_step3 := sum_weightNetCQ2OnStar_le pcode M K S hK_Q_to_X
  change (∑ q0 ∈ K_Q, weightNetCQ2OnStar pcode M q0 S1) ≤
    (∑ q0 ∈ K_Q, weightCQ2OnStarStep pcode M q0 S) +
    (∑ x ∈ K_X, weightNetExportXQ pcode M (cleanCylinderX pcode M S x)) at h_step3
  have h_cyl_spec : ∀ x ∈ K_X,
      3 * weightNetExportXQ pcode M (cleanCylinderX pcode M S x) ≤
        4 * weightCX2OnCyl pcode M x S :=
    fun x _ => (cleanCylinderX_spec pcode M hov h_conn h x).2.2
  have h_sum_cyl := Finset.sum_le_sum h_cyl_spec
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h_sum_cyl
  have h_step1 := syndromeWeightNat_restrictStepXMZ_ge pcode M K S
  change (∑ x ∈ K_X, weightCX2OnCyl pcode M x S) +
    (∑ q0 ∈ K_Q, weightCQ2OnStarStep pcode M q0 S) +
    (∑ z0 ∈ K_Z, weightCZ2OnCheck pcode M z0 S) ≤
      syndromeWeightNat (restrictStepXMZ pcode M K S) at h_step1
  change 27 * K_Z.card ≤ 16 * syndromeWeightNat (restrictStepXMZ pcode M K S)
  omega

/-- The contraction by `16/27` for a set `K_Z` of violated coarse checks: the fine syndrome is taken
on the neighbourhood of `K_Z` that consists of its stars and their cylinders. -/
theorem rxCleanedCoarseSyndrome_twoHop_contraction
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (hov : ∀ (x' : M_X) (z' : M_Z),
      (Finset.univ.filter (fun q' : Q => pcode.checkX x' q' ≠ 0 ∧ pcode.checkZ z' q' ≠ 0)).card ≤ 2)
    (hZ : ∀ q0 : Q, ∃ z0 : M_Z, pcode.checkZ z0 q0 ≠ 0)
    (h_conn : HasConnectedXLinks pcode)
    (K_Z : Finset M_Z)
    (S : BDLStepXMZ pcode M → ZMod 2)
    (hS : ∃ h : BDLStepXQ pcode M → ZMod 2,
      syndrome (dualCode (bdlCylinderStepX pcode M)) h = S)
    (hKZ_active : ∀ z0 ∈ K_Z, rxCleanedCoarseSyndrome pcode M S z0 ≠ 0) :
    27 * K_Z.card ≤
      16 * syndromeWeightNat (restrictStepXMZ pcode M (twoHopTannerOfZ pcode K_Z) S) := by
  have h_sub : K_Z ⊆ activeCoarseZInK pcode M (twoHopTannerOfZ pcode K_Z) S := by
    intro z0 hz0
    rw [activeCoarseZInK, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (inVZ_mem_twoHopTannerOfZ_iff pcode K_Z z0).mpr hz0,
      hKZ_active z0 hz0⟩
  have h_card : K_Z.card ≤ (activeCoarseZInK pcode M (twoHopTannerOfZ pcode K_Z) S).card :=
    Finset.card_le_card h_sub
  have h_comp := rxCleanedCoarseSyndrome_component_contraction pcode M hov hZ h_conn
    (twoHopTannerOfZ pcode K_Z) S hS
    (fun z0 q0 hz0 h_chk _ => by
      rw [inVZ_mem_twoHopTannerOfZ_iff] at hz0
      rw [inVQ_mem_twoHopTannerOfZ_iff, oneHopQ, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, z0, hz0, h_chk⟩)
    (fun q0 x hq0 h_chk _ => by
      rw [inVQ_mem_twoHopTannerOfZ_iff] at hq0
      rw [inVX_mem_twoHopTannerOfZ_iff, twoHopX, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, q0, hq0, h_chk⟩)
  omega

/-- The contraction for a set `K_Z` of violated coarse checks, as a lower bound on the number of
violated fine checks near `K_Z`. This is [H], Theorem 4.3(ii). -/
theorem two_hop_bipartite_pool_contraction
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (hov : ∀ (x' : M_X) (z' : M_Z),
      (Finset.univ.filter (fun q' : Q => pcode.checkX x' q' ≠ 0 ∧ pcode.checkZ z' q' ≠ 0)).card ≤ 2)
    (hZ : ∀ q0 : Q, ∃ z0 : M_Z, pcode.checkZ z0 q0 ≠ 0)
    (h_conn : HasConnectedXLinks pcode)
    (K_Z : Finset M_Z)
    (S : BDLStepXMZ pcode M → ZMod 2)
    (hS : ∃ h : BDLStepXQ pcode M → ZMod 2,
      syndrome (dualCode (bdlCylinderStepX pcode M)) h = S)
    (hKZ_active : ∀ z0 ∈ K_Z, rxCleanedCoarseSyndrome pcode M S z0 ≠ 0) :
    (27 * K_Z.card + 15) / 16 ≤
      ((fineTwoHopPool pcode M K_Z).filter (fun mZ => S mZ ≠ 0)).card := by
  have h := rxCleanedCoarseSyndrome_twoHop_contraction pcode M hov hZ h_conn K_Z S hS hKZ_active
  rw [syndromeWeightNat_restrictStepXMZ_eq_card_filter_fineTwoHopPool] at h
  omega

/-- The parity function after a cleaned step, applied to the syndrome of `h` and corrected by the
logical class of `h`, is the same expression for the coarse chain. -/
theorem rxCleanedParityRule_discrepancy_eq
    (pcode : CSSCode3D Q M_Z M_X) (M : ℕ)
    (hov : ∀ (x' : M_X) (z' : M_Z),
      (Finset.univ.filter (fun q' : Q => pcode.checkX x' q' ≠ 0 ∧ pcode.checkZ z' q' ≠ 0)).card ≤ 2)
    (hq_z : ∀ q, ∃ z, pcode.checkZ z q ≠ 0)
    (h_conn : HasConnectedXLinks pcode)
    (ψ_0 : (M_Z → ZMod 2) → ZMod 2) (L_Z : Q → ZMod 2)
    (h : BDLStepXQ pcode M → ZMod 2) :
    let D_1 := dualCode (bdlCylinderStepX pcode M)
    let h_coarse := rxCleanedCoarseProj pcode M h
    rxCleanedParityRule pcode M ψ_0 L_Z (syndrome D_1 h) +
      dualPairing (liftCylinderLZ pcode M L_Z) h =
    ψ_0 (syndrome (dualCode pcode) h_coarse) + dualPairing L_Z h_coarse := by
  intro D_1 h_coarse
  have h_syn := (rxCleanedCoarseProj_syndrome_eq pcode M hov hq_z h_conn h).1
  have h_proj_eq : h_coarse =
      projCylinderLX pcode M (h + cleanTwoStageRX pcode M (syndrome D_1 h)) := by
    dsimp [h_coarse, rxCleanedCoarseProj]
    exact projCylinderLXLayer_zero_eq pcode M _
  have h_pair :
      dualPairing (liftCylinderLZ pcode M L_Z) (cleanTwoStageRX pcode M (syndrome D_1 h)) +
        dualPairing (liftCylinderLZ pcode M L_Z) h =
      dualPairing L_Z h_coarse := by
    rw [add_comm, ← dualPairing_add_right_zmod2, dualPairing_liftCylinderLZ_left, ← h_proj_eq]
  dsimp [rxCleanedParityRule]
  rw [add_assoc, h_pair, ← h_syn]

end SharedBath
