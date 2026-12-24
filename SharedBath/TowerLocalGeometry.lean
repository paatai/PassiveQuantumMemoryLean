import SharedBath.CleanerLocal

/-!
# Locality of the maps in one welding step

This file contains the geometric facts behind the locality of the recovery chains.

* If every unit ball contains at most `T` points of a family, then a ball of radius `R ≤ N - 1`
  contains at most `T (2N + 1)³` of them.
* If two chains differ only in a ball, then their syndromes differ only in a slightly larger ball.
* The two lifts `liftCylinderLZ`, `liftCylinderLX` and the two-stage cleaner `cleanTwoStageRX` are
  local: when the inputs differ only in a ball, the outputs differ only in a ball with the same
  centre, whose radius is larger by a multiple of the length `D` of the coarse edges.

All statements are for an arbitrary coarse code `pcode` and an arbitrary subdivision number `M`.
-/

noncomputable section

open scoped Classical
open WeldedHierarchy WeldedHierarchy.BDLDecoder

namespace SharedBath.TowerLocal

/-! ### Balls -/

/-- If the ball of radius `r + d` contains `q` whenever the concentric ball of radius `r` contains
`p`, then the same holds with `p` and `q` exchanged. -/
lemma mem_ball3D_swap {p q : Point3D} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ (x0 : Point3D) (r : ℝ), 0 ≤ r → p ∈ ball3D x0 r → q ∈ ball3D x0 (r + d))
    {x0 : Point3D} {r : ℝ} (hr : 0 ≤ r) (hq : q ∈ ball3D x0 r) : p ∈ ball3D x0 (r + d) := by
  have h1 : q ∈ ball3D p (0 + d) := h p 0 le_rfl (by simp [ball3D, distSq3D])
  rw [zero_add] at h1
  have h2 : distSq3D p q ≤ d ^ 2 := by rw [distSq3D_comm]; exact h1
  exact ball3D_step_of_distSq3D_le x0 q p hr hd hq h2

/-- A family of points with at most `T` members in every unit ball has at most `T (2N + 1)³` members
in every ball of radius `R ≤ N - 1`. -/
lemma card_filter_mem_ball3D_le {V : Type*} [Fintype V] (pos : V → Point3D) {T : ℕ}
    (hT : ∀ x0 : Point3D, (Finset.univ.filter fun v => pos v ∈ ball3D x0 1).card ≤ T)
    (x0 : Point3D) {R : ℝ} {N : ℕ} (hR : 0 ≤ R) (hN : R + 1 ≤ N) :
    (Finset.univ.filter fun v => pos v ∈ ball3D x0 R).card ≤ T * (2 * N + 1) ^ 3 := by
  let f : V → Fin 3 → ℤ := fun v a => round (pos v a - x0 a)
  have hmaps : ∀ v ∈ Finset.univ.filter (fun v => pos v ∈ ball3D x0 R),
      f v ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) N) := by
    intro v hv
    rw [Fintype.mem_piFinset]
    intro a
    rw [Finset.mem_Icc]
    have h1 : (pos v a - x0 a) ^ 2 ≤ R ^ 2 :=
      le_trans (distSq3D_ge_coord_sq (pos v) x0 a) (Finset.mem_filter.mp hv).2
    have h2 := abs_le_of_sq_le_sq' h1 hR
    have h3 := abs_le.mp (abs_sub_round (pos v a - x0 a))
    constructor
    · have h4 : (-(N : ℝ)) ≤ (round (pos v a - x0 a) : ℤ) := by linarith [h2.1, h3.2]
      exact_mod_cast h4
    · have h4 : ((round (pos v a - x0 a) : ℤ) : ℝ) ≤ N := by linarith [h2.2, h3.1]
      exact_mod_cast h4
  have hfib : ∀ b ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) N),
      ((Finset.univ.filter fun v => pos v ∈ ball3D x0 R).filter fun v => f v = b).card ≤ T := by
    intro b _
    refine le_trans (Finset.card_le_card ?_) (hT fun a => x0 a + b a)
    intro v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hb : ∀ a, round (pos v a - x0 a) = b a := fun a => congr_fun (Finset.mem_filter.mp hv).2 a
    have hsq : ∀ a, (pos v a - (x0 a + b a)) ^ 2 ≤ 1 / 4 := by
      intro a
      have h3 := abs_le.mp (abs_sub_round (pos v a - x0 a))
      rw [hb a] at h3
      nlinarith [h3.1, h3.2]
    change distSq3D (pos v) (fun a => x0 a + b a) ≤ 1 ^ 2
    unfold distSq3D
    linarith [hsq 0, hsq 1, hsq 2]
  refine le_trans (Finset.card_le_mul_card_image_of_maps_to hmaps T hfib) (le_of_eq ?_)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 2
  omega

/-! ### Syndromes -/

section Code

variable {Q M_Z M_X : Type} [Fintype Q] [DecidableEq Q] [Fintype M_Z] [DecidableEq M_Z]
  [Fintype M_X] [DecidableEq M_X]

/-- If two chains differ only in a ball of radius `r`, and all qubits of a check are within `d` of
it, then the syndromes differ only in the ball of radius `r + d`. -/
lemma syndrome_local (code : CSSCode3D Q M_Z M_X) {d : ℝ} (hd : 0 ≤ d)
    (hX : ∀ a q, code.checkX a q ≠ 0 → distSq3D (code.posQ q) (code.posX a) ≤ d ^ 2)
    {x0 : Point3D} {r : ℝ} (hr : 0 ≤ r) {e e' : Q → ZMod 2}
    (h : ∀ q, e q ≠ e' q → code.posQ q ∈ ball3D x0 r) {a : M_X}
    (ha : syndrome code e a ≠ syndrome code e' a) : code.posX a ∈ ball3D x0 (r + d) := by
  obtain ⟨q, hq⟩ : ∃ q, code.checkX a q * e q ≠ code.checkX a q * e' q := by
    by_contra hc
    push Not at hc
    exact ha (Finset.sum_congr rfl fun q _ => hc q)
  have h1 : e q ≠ e' q := fun h => hq (by rw [h])
  have h2 : code.checkX a q ≠ 0 := fun h => hq (by rw [h, zero_mul, zero_mul])
  refine ball3D_step_of_distSq3D_le x0 (code.posQ q) (code.posX a) hr hd (h q h1) ?_
  rw [distSq3D_comm]
  exact hX a q h2

/-! ### Fine cells and their owners -/

variable {pcode : CSSCode3D Q M_Z M_X} {M : ℕ} {D : ℝ}

/-- The owner of a fine `X`-check is within `2 D` of it. -/
lemma ownerX_mem_of_posX_mem (hD : HasCoarseEdgeBound pcode D) {x0 : Point3D} {r : ℝ} (hr : 0 ≤ r)
    {a : BDLStepXMX pcode M} (ha : (bdlCylinderStepX pcode M).posX a ∈ ball3D x0 r) :
    pcode.posX (stepXMXOwnerX pcode M a) ∈ ball3D x0 (r + 2 * D) :=
  mem_ball3D_swap (by linarith [hD.1])
    (fun x0 _ hr h => bdlCylinderStepX_posX_mem_ball3D_of_ownerX pcode M hD x0 hr a h) hr ha

/-- A qubit of a cylinder is within `2 D` of the owner of the cylinder. -/
lemma posQ_inl_mem_of_ownerX_mem (hD : HasCoarseEdgeBound pcode D) {x0 : Point3D} {r : ℝ}
    (hr : 0 ≤ r) {q : BDLCX1 pcode M} (h : pcode.posX (cX1OwnerX pcode M q) ∈ ball3D x0 r) :
    (bdlCylinderStepX pcode M).posQ (Sum.inl q) ∈ ball3D x0 (r + 2 * D) := by
  rcases q with ⟨rv, b⟩ | ⟨⟨seg, b⟩ | ⟨xv, b⟩⟩
  · exact shellVertexPos_mem_ball3D_of_posX pcode M hD x0 hr _ h rv.val rfl
  · exact shellVertexPos_mem_ball3D_of_posX pcode M hD x0 hr _ h (shellSegEndVertex pcode M seg) rfl
  · exact boundaryX0Pos_mem_ball3D_of_posX pcode M hD x0 hr _ h xv rfl

/-- A qubit of a star is within `D` of the owner of the star. -/
lemma posQ_inr_mem_of_ownerQ_mem (hD : HasCoarseEdgeBound pcode D) {x0 : Point3D} {r : ℝ}
    (hr : 0 ≤ r) {q : BDLCQ1 pcode M} (h : pcode.posQ (cQ1OwnerQ pcode M q) ∈ ball3D x0 r) :
    (bdlCylinderStepX pcode M).posQ (Sum.inr q) ∈ ball3D x0 (r + D) :=
  xq0Pos_mem_ball3D_of_ownerQ pcode M hD x0 hr q.1 h

/-- The owner of a `Z`-check of a cylinder is within `2 D` of it. -/
lemma ownerX_mem_of_posZ_mem (hD : HasCoarseEdgeBound pcode D) {x0 : Point3D} {r : ℝ} (hr : 0 ≤ r)
    {m : BDLCX2 pcode M} (h : (bdlCylinderStepX pcode M).posZ (Sum.inl m) ∈ ball3D x0 r) :
    pcode.posX (cX2OwnerX pcode M m) ∈ ball3D x0 (r + 2 * D) := by
  refine mem_ball3D_swap (by linarith [hD.1]) (fun x0 r hr hx => ?_) hr h
  rcases m with ⟨seg, b⟩ | ⟨s, k, b⟩
  · exact bdlCylinderStepX_posZ_grid_mem_ball3D_of_posX pcode M hD x0 hr _ hx seg b rfl
  · exact bdlCylinderStepX_posZ_collar_mem_ball3D_of_posX pcode M hD x0 hr _ hx s k b rfl

/-- The owner of a `Z`-check of a star is within `D` of it. -/
lemma ownerQ_mem_of_posZ_mem (hD : HasCoarseEdgeBound pcode D) {x0 : Point3D} {r : ℝ} (hr : 0 ≤ r)
    {m : BDLCQ2 pcode M}
    (h : (bdlCylinderStepX pcode M).posZ (Sum.inr (Sum.inl m)) ∈ ball3D x0 r) :
    pcode.posQ (cQ2OwnerQ pcode M m) ∈ ball3D x0 (r + D) := by
  refine mem_ball3D_swap hD.1 (fun x0 r hr hx => ?_) hr h
  rcases m with ⟨eZ, k, b⟩ | ⟨eZ, b⟩
  · exact bdlCylinderStepX_posZ_arm_mem_ball3D_of_posQ pcode M hD x0 hr _ hx eZ k b rfl
  · exact bdlCylinderStepX_posZ_vert_mem_ball3D_of_posQ pcode M hD x0 hr _ hx eZ b rfl

/-! ### Lifts -/

/-- If two coarse chains differ only in a ball of radius `r`, then their lifts by `liftCylinderLZ`
differ only in the ball of radius `r + D`. -/
lemma liftCylinderLZ_local (hD : HasCoarseEdgeBound pcode D) {x0 : Point3D} {r : ℝ} (hr : 0 ≤ r)
    {L L' : Q → ZMod 2} (hL : ∀ q, L q ≠ L' q → pcode.posQ q ∈ ball3D x0 r)
    {q : BDLStepXQ pcode M} (hq : liftCylinderLZ pcode M L q ≠ liftCylinderLZ pcode M L' q) :
    (bdlCylinderStepX pcode M).posQ q ∈ ball3D x0 (r + D) := by
  have hD0 := hD.1
  rcases q with ⟨⟨⟨⟨⟨⟨⟨x, v⟩, hv⟩, i⟩, hi⟩, hnd⟩, b⟩ | qX⟩ | ⟨v0, b⟩
  · by_cases hb : b = 0
    · rcases v with q0 | v
      · have h1 : L q0 ≠ L' q0 := by
          intro h
          apply hq
          dsimp only [liftCylinderLZ, boundaryX0LinkLZ]
          rw [h]
        have h2 := hL q0 h1
        have h3 : pcode.posX x ∈ ball3D x0 (r + D) :=
          ball3D_step_of_distSq3D_le x0 (pcode.posQ q0) (pcode.posX x) hr hD0 h2
            (by rw [distSq3D_comm]; exact hD.2.2 x q0 hv)
        exact subdividePoint3D_mem_ball3D x0 (pcode.posX x) (pcode.posQ q0) (M + 1) (i.val + 1)
          (r + D) (Nat.succ_le_of_lt i.isLt) h3 (ball3D_mono x0 hr (by linarith) h2)
      · exact (hq rfl).elim
    · refine (hq ?_).elim
      dsimp only [liftCylinderLZ]
      rw [ite_eq_right hb, ite_eq_right hb]
  · exact (hq rfl).elim
  · by_cases hb : b = 0
    · rcases v0 with q0 | v
      · have h1 : L q0 ≠ L' q0 := by
          intro h
          apply hq
          dsimp only [liftCylinderLZ, xq0LZ]
          rw [h]
        exact ball3D_mono x0 hr (by linarith) (hL q0 h1)
      · exact (hq rfl).elim
    · refine (hq ?_).elim
      dsimp only [liftCylinderLZ]
      rw [ite_eq_right hb, ite_eq_right hb]

/-- If two coarse chains differ only in a ball of radius `r`, then their lifts by `liftCylinderLX`
differ only in the ball of radius `r + D`. -/
lemma liftCylinderLX_local (hD : HasCoarseEdgeBound pcode D) {x0 : Point3D} {r : ℝ} (hr : 0 ≤ r)
    {L L' : Q → ZMod 2} (hL : ∀ q, L q ≠ L' q → pcode.posQ q ∈ ball3D x0 r)
    {q : BDLStepXQ pcode M} (hq : liftCylinderLX pcode M L q ≠ liftCylinderLX pcode M L' q) :
    (bdlCylinderStepX pcode M).posQ q ∈ ball3D x0 (r + D) := by
  rcases q with qX | ⟨v0, b⟩
  · exact (hq rfl).elim
  · exact xq0Pos_mem_ball3D_of_ownerQ pcode M hD x0 hr v0 (hL _ hq)

/-! ### The two-stage cleaner -/

/-- The first stage of the cleaner is local, with an increase of the radius by `4 D`. -/
lemma cleanStage1X_local [K : LocalCleaners] (hD : HasCoarseEdgeBound pcode D) {x0 : Point3D}
    {r : ℝ} (hr : 0 ≤ r)
    {S S' : BDLStepXMZ pcode M → ZMod 2}
    (hS : ∀ m, S m ≠ S' m → (bdlCylinderStepX pcode M).posZ m ∈ ball3D x0 r)
    {q : BDLStepXQ pcode M} (hq : cleanStage1X pcode M S q ≠ cleanStage1X pcode M S' q) :
    (bdlCylinderStepX pcode M).posQ q ∈ ball3D x0 (r + 4 * D) := by
  have hD0 := hD.1
  obtain ⟨x, hx⟩ : ∃ x, cleanCylinderX pcode M S x q ≠ cleanCylinderX pcode M S' x q := by
    by_contra h
    push Not at h
    apply hq
    dsimp only [cleanStage1X]
    rw [Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun x _ => h x
  obtain ⟨qX, rfl, hqX⟩ : ∃ qX, q = Sum.inl qX ∧ cX1OwnerX pcode M qX = x := by
    by_cases h0 : cleanCylinderX pcode M S x q = 0
    · exact cleanCylinderX_support pcode M S' x q fun h => hx (h0.trans h.symm)
    · exact cleanCylinderX_support pcode M S x q h0
  obtain ⟨m, hm⟩ : ∃ m, restrictCX2 pcode M x S m ≠ restrictCX2 pcode M x S' m := by
    by_contra h
    push Not at h
    exact hx (by rw [cleanCylinderX_congr pcode M S S' x (funext h)])
  have hown : stepXMZOwnerTanner pcode M m = inVX x := by
    by_contra h
    apply hm
    dsimp only [restrictCX2, restrictStepXMZ]
    rw [ite_eq_right (by simpa using h), ite_eq_right (by simpa using h)]
  have hne : S m ≠ S' m := by
    intro h
    apply hm
    dsimp only [restrictCX2, restrictStepXMZ]
    rw [h]
  have hmem := hS m hne
  rcases m with mX | (mQ | mZ)
  · have hx' : cX2OwnerX pcode M mX = x := Sum.inl.inj hown
    have h1 := ownerX_mem_of_posZ_mem hD hr hmem
    rw [hx', ← hqX] at h1
    have h2 := posQ_inl_mem_of_ownerX_mem hD (by linarith) h1
    have h3 : r + 2 * D + 2 * D = r + 4 * D := by ring
    rwa [h3] at h2
  · exact absurd hown (by simp [stepXMZOwnerTanner, inVQ, inVX])
  · exact absurd hown (by simp [stepXMZOwnerTanner, inVZ, inVX])

/-- The second stage of the cleaner is local, with an increase of the radius by `2 D`. -/
lemma cleanStage2Q_local [K : LocalCleaners] (hD : HasCoarseEdgeBound pcode D) {x0 : Point3D}
    {r : ℝ} (hr : 0 ≤ r)
    {S S' : BDLStepXMZ pcode M → ZMod 2}
    (hS : ∀ m, S m ≠ S' m → (bdlCylinderStepX pcode M).posZ m ∈ ball3D x0 r)
    {q : BDLStepXQ pcode M} (hq : cleanStage2Q pcode M S q ≠ cleanStage2Q pcode M S' q) :
    (bdlCylinderStepX pcode M).posQ q ∈ ball3D x0 (r + 2 * D) := by
  have hD0 := hD.1
  obtain ⟨q0, hx⟩ : ∃ q0, cleanStarQ pcode M S q0 q ≠ cleanStarQ pcode M S' q0 q := by
    by_contra h
    push Not at h
    apply hq
    dsimp only [cleanStage2Q]
    rw [Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun x _ => h x
  obtain ⟨qQ, rfl, hqQ⟩ : ∃ qQ, q = Sum.inr qQ ∧ cQ1OwnerQ pcode M qQ = q0 := by
    by_cases h0 : cleanStarQ pcode M S q0 q = 0
    · exact cleanStarQ_support pcode M S' q0 q fun h => hx (h0.trans h.symm)
    · exact cleanStarQ_support pcode M S q0 q h0
  obtain ⟨m, hm⟩ : ∃ m, restrictCQ2 pcode M q0 S m ≠ restrictCQ2 pcode M q0 S' m := by
    by_contra h
    push Not at h
    exact hx (by rw [cleanStarQ_congr pcode M S S' q0 (funext h)])
  have hown : stepXMZOwnerTanner pcode M m = inVQ q0 := by
    by_contra h
    apply hm
    dsimp only [restrictCQ2, restrictStepXMZ]
    rw [ite_eq_right (by simpa using h), ite_eq_right (by simpa using h)]
  have hne : S m ≠ S' m := by
    intro h
    apply hm
    dsimp only [restrictCQ2, restrictStepXMZ]
    rw [h]
  have hmem := hS m hne
  rcases m with mX | (mQ | mZ)
  · exact absurd hown (by simp [stepXMZOwnerTanner, inVQ, inVX])
  · have hx' : cQ2OwnerQ pcode M mQ = q0 := Sum.inl.inj (Sum.inr.inj hown)
    have h1 := ownerQ_mem_of_posZ_mem hD hr hmem
    rw [hx', ← hqQ] at h1
    have h2 := posQ_inr_mem_of_ownerQ_mem hD (by linarith) h1
    have h3 : r + D + D = r + 2 * D := by ring
    rwa [h3] at h2
  · exact absurd hown (by simp [stepXMZOwnerTanner, inVZ, inVQ])

/-- The two-stage cleaner is local: if two syndromes differ only in a ball of radius `r`, then the
cleaning chains differ only in the ball of radius `r + d + 6 D`. Here `d` bounds the distance
between a fine check and its qubits. -/
lemma cleanTwoStageRX_local [K : LocalCleaners] (hD : HasCoarseEdgeBound pcode D) {d : ℝ}
    (hd : 0 ≤ d)
    (hZ : ∀ m q, (bdlCylinderStepX pcode M).checkZ m q ≠ 0 →
      distSq3D ((bdlCylinderStepX pcode M).posQ q) ((bdlCylinderStepX pcode M).posZ m) ≤ d ^ 2)
    {x0 : Point3D} {r : ℝ} (hr : 0 ≤ r) {S S' : BDLStepXMZ pcode M → ZMod 2}
    (hS : ∀ m, S m ≠ S' m → (bdlCylinderStepX pcode M).posZ m ∈ ball3D x0 r)
    {q : BDLStepXQ pcode M} (hq : cleanTwoStageRX pcode M S q ≠ cleanTwoStageRX pcode M S' q) :
    (bdlCylinderStepX pcode M).posQ q ∈ ball3D x0 (r + d + 6 * D) := by
  have hD0 := hD.1
  have h1 : ∀ q, cleanStage1X pcode M S q ≠ cleanStage1X pcode M S' q →
      (bdlCylinderStepX pcode M).posQ q ∈ ball3D x0 (r + 4 * D) := fun q hq =>
    cleanStage1X_local hD hr hS hq
  by_cases hq1 : cleanStage1X pcode M S q = cleanStage1X pcode M S' q
  · have hS1 : ∀ m,
        (S + syndrome (dualCode (bdlCylinderStepX pcode M)) (cleanStage1X pcode M S)) m ≠
          (S' + syndrome (dualCode (bdlCylinderStepX pcode M)) (cleanStage1X pcode M S')) m →
        (bdlCylinderStepX pcode M).posZ m ∈ ball3D x0 (r + 4 * D + d) := by
      intro m hm
      by_cases hSm : S m = S' m
      · refine syndrome_local (dualCode (bdlCylinderStepX pcode M)) hd hZ
          (by linarith : 0 ≤ r + 4 * D) h1 (a := m) fun h => hm ?_
        rw [Pi.add_apply, Pi.add_apply, hSm, h]
      · exact ball3D_mono x0 hr (by linarith) (hS m hSm)
    have h2 := cleanStage2Q_local hD (by linarith) hS1 (q := q) fun h => hq (by
      change cleanStage1X pcode M S q + _ = cleanStage1X pcode M S' q + _
      rw [hq1]
      exact congrArg _ h)
    have h3 : r + 4 * D + d + 2 * D = r + d + 6 * D := by ring
    rwa [h3] at h2
  · exact ball3D_mono x0 (by linarith) (by linarith) (h1 q hq1)

end Code

end SharedBath.TowerLocal
