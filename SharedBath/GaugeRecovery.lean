import SharedBath.GaugeGeometry
import SharedBath.Tower

/-!
# A recovery Pauli operator for each syndrome

The cluster hierarchies of the two types of checks give, for each syndrome `s`, a Pauli operator
`recovery k s`. Its `Z`-chain is the recovery chain of the `X`-check syndrome, and its `X`-chain is
the recovery chain of the `Z`-check syndrome together with the violated pins.

* `flipSet_recovery`: for a realizable syndrome `s`, the operator `recovery k s` violates exactly
  the checks in `s`.
* `boxDist_le_of_loop_ne_zero`: if a local Pauli operator `c` changes the syndrome of `g` into the
  syndrome of `g + c`, and the two recovery chains change only near `c`, then the product of the
  two recovery operators and `c` is supported near `c`.
* `pauliSign_eq_one`: a Pauli operator that violates no check and is supported near a site `x`
  commutes with every Pauli operator that violates no check near `x`.
-/

noncomputable section

namespace SharedBath.GaugeRecovery

open Finset GaugeGeometry WeldedHierarchy WeldedHierarchy.BDLDecoder
open SharedBath.Lattice (boxDist_le_iff mem_flipSet boolSyndrome_flipSet exists_bdlCheckXSlot_eq
  exists_bdlCheckZSlot_eq)

/-! ## Active slots -/

/-- The slot of a qubit of the welded code is active. -/
theorem activeSlot_qubitSiteSlot (k : ℕ) (q : BDLWeldedQubit k) :
    (bdlLocalDescriptor k (bdlQubitSiteSlot k q).1).activeSlot (bdlQubitSiteSlot k q).2 = true := by
  rw [bdlQubitSiteSlot_eq]
  exact decide_eq_true (bdlQubitLocalRank_lt_card k q)

/-- A pushed chain vanishes on the unused slots. -/
theorem pushChain_eq_zero {k : ℕ} (c : BDLWeldedQubit k → ZMod 2) {p : Site k × Fin qCodeBDL}
    (hp : (bdlLocalDescriptor k p.1).activeSlot p.2 = false) : bdlPushChain k c p = 0 := by
  refine bdlPushChain_eq_zero_of_not_mem_image k c p fun h => ?_
  obtain ⟨q, _, rfl⟩ := mem_image.mp h
  rw [activeSlot_qubitSiteSlot] at hp
  exact Bool.noConfusion hp

/-! ## The flip set is determined by the syndromes and the pins -/

theorem mem_flipSet_pin {k : ℕ} {g : PauliChain k} {p : Site k × Fin qCodeBDL} :
    (Sum.inl p : Check k) ∈ flipSet k g ↔
      (bdlLocalDescriptor k p.1).activeSlot p.2 = false ∧ g.2 p ≠ 0 :=
  mem_flipSet.trans pin_eq_true_iff

/-- The `X`-check part of the syndrome of a Pauli operator. -/
theorem pullSynX_flipSet {k : ℕ} (g : PauliChain k) :
    bdlPullSynX k (boolSyndrome (flipSet k g)) =
      syndrome (bdlWeldedCode k) (bdlPullChain k g.1) := by
  rw [boolSyndrome_flipSet, bdlPullSynX_staticCSSPauliFlip]

/-- The `Z`-check part of the syndrome of a Pauli operator. -/
theorem pullSynZ_flipSet {k : ℕ} (g : PauliChain k) :
    bdlPullSynZ k (boolSyndrome (flipSet k g)) =
      syndrome (dualCode (bdlWeldedCode k)) (bdlPullChain k g.2) := by
  rw [boolSyndrome_flipSet, bdlPullSynZ_staticCSSPauliFlip]

theorem boolToZMod2_injective : Function.Injective boolToZMod2 := by
  intro a b h
  revert h
  cases a <;> cases b <;> simp [boolToZMod2]

/-- Two Pauli operators with the same syndromes in the welded code and the same `X`-chain on the
unused slots have the same flip set. -/
theorem flipSet_eq_of_syndrome_eq {k : ℕ} {g h : PauliChain k}
    (hX : syndrome (bdlWeldedCode k) (bdlPullChain k g.1) =
      syndrome (bdlWeldedCode k) (bdlPullChain k h.1))
    (hZ : syndrome (dualCode (bdlWeldedCode k)) (bdlPullChain k g.2) =
      syndrome (dualCode (bdlWeldedCode k)) (bdlPullChain k h.2))
    (hpin : ∀ p : Site k × Fin qCodeBDL,
      (bdlLocalDescriptor k p.1).activeSlot p.2 = false → g.2 p = h.2 p) :
    flipSet k g = flipSet k h := by
  rw [← bdlPullSynX_staticCSSPauliFlip k g.1 g.2, ← bdlPullSynX_staticCSSPauliFlip k h.1 h.2] at hX
  rw [← bdlPullSynZ_staticCSSPauliFlip k g.1 g.2, ← bdlPullSynZ_staticCSSPauliFlip k h.1 h.2] at hZ
  ext j
  rcases j with p | ⟨v, i⟩ | ⟨v, i⟩
  · rw [mem_flipSet_pin, mem_flipSet_pin]
    refine and_congr_right fun hp => ?_
    rw [hpin p hp]
  · rw [mem_flipSet, mem_flipSet]
    by_cases hi : i.val < (bdlLocalDescriptor k v).numXChecks.val
    · obtain ⟨m, hm⟩ := exists_bdlCheckXSlot_eq hi
      rw [← hm, boolToZMod2_injective (congrFun hX m)]
    · rw [checkX_eq_false hi, checkX_eq_false hi]
  · rw [mem_flipSet, mem_flipSet]
    by_cases hi : i.val < (bdlLocalDescriptor k v).numZChecks.val
    · obtain ⟨m, hm⟩ := exists_bdlCheckZSlot_eq hi
      rw [← hm, boolToZMod2_injective (congrFun hZ m)]
    · rw [checkZ_eq_false hi, checkZ_eq_false hi]

/-! ## The recovery operator -/

/-- The violated pins of a syndrome, as a chain. -/
def pinChain {k : ℕ} (s : Finset (Check k)) : Chain k := fun p => if Sum.inl p ∈ s then 1 else 0

/-- The recovery chain of the hierarchy of the `X`-checks. -/
def recoverX [K : LocalCleaners] (k : ℕ) (S : BDLWeldedCheckX k → ZMod 2) :
    BDLWeldedQubit k → ZMod 2 :=
  (memoryTowerX k).recover S

/-- The recovery chain of the hierarchy of the `Z`-checks. -/
def recoverZ [K : LocalCleaners] (k : ℕ) (S : BDLWeldedCheckZ k → ZMod 2) :
    BDLWeldedQubit k → ZMod 2 :=
  (memoryTowerZ k).recover S

/-- The recovery Pauli operator of a syndrome. -/
def recovery [K : LocalCleaners] (k : ℕ) (s : Finset (Check k)) : PauliChain k :=
  (bdlPushChain k (recoverX k (bdlPullSynX k (boolSyndrome s))),
    bdlPushChain k (recoverZ k (bdlPullSynZ k (boolSyndrome s))) + pinChain s)

/-- The pins of a realizable syndrome do not meet the qubits of the welded code. -/
theorem pullChain_pinChain {k : ℕ} (g : PauliChain k) :
    bdlPullChain k (pinChain (flipSet k g)) = 0 := by
  funext q
  refine ite_eq_right fun h => ?_
  have := (mem_flipSet_pin.mp h).1
  rw [activeSlot_qubitSiteSlot] at this
  exact Bool.noConfusion this

/-- The recovery operator of a realizable syndrome violates exactly the checks in the syndrome. -/
theorem flipSet_recovery [K : LocalCleaners] {k : ℕ}
    (hX : ∀ e, syndrome (bdlWeldedCode k) (recoverX k (syndrome (bdlWeldedCode k) e)) =
      syndrome (bdlWeldedCode k) e)
    (hZ : ∀ e, syndrome (dualCode (bdlWeldedCode k))
      (recoverZ k (syndrome (dualCode (bdlWeldedCode k)) e)) =
        syndrome (dualCode (bdlWeldedCode k)) e)
    (g : PauliChain k) : flipSet k (recovery k (flipSet k g)) = flipSet k g := by
  refine flipSet_eq_of_syndrome_eq ?_ ?_ fun p hp => ?_
  · change syndrome _ (bdlPullChain k (bdlPushChain k _)) = _
    rw [bdlPullChain_bdlPushChain, pullSynX_flipSet]
    exact hX _
  · change syndrome _ (bdlPullChain k (bdlPushChain k _ + pinChain _)) = _
    rw [bdlPullChain_add, bdlPullChain_bdlPushChain, pullChain_pinChain, add_zero,
      pullSynZ_flipSet]
    exact hZ _
  · change bdlPushChain k _ p + pinChain _ p = _
    rw [pushChain_eq_zero _ hp, zero_add]
    unfold pinChain
    by_cases h : g.2 p = 0
    · rw [h]
      exact ite_eq_right fun h' => (mem_flipSet_pin.mp h').2 h
    · rw [zmod2_ne_zero_iff_eq_one _ h]
      exact ite_eq_left (mem_flipSet_pin.mpr ⟨hp, h⟩)

/-! ## Positions of qubits and sites -/

/-- The position of a qubit in the cube of side `R` at `x` lies in a ball around the center of the
site `x`. -/
theorem posQ_mem_ball {k R : ℕ} {x : Site k} {q : BDLWeldedQubit k}
    (h : bdlGridVertexQ k q ∈ boxCube x R) :
    (bdlWeldedCode k).posQ q ∈ ball3D (bdlGridCenter k x) (2 * R + 4) := by
  have hv := (mem_filter.mp h).2
  have hb : ∀ i, -((R : ℝ) + 2) ≤ (bdlWeldedCode k).posQ q i - bdlGridCenter k x i ∧
      (bdlWeldedCode k).posQ q i - bdlGridCenter k x i ≤ (R : ℝ) + 2 := by
    intro i
    have h1 := (snapPointToOpenBox_bounds (bdlCoordBound_add_1000_le_half_L k)
      ((hasBounded3DCoords_bdlWeldedBundled k).1 q) i).2
    have h2 : ((x i).val : ℝ) ≤ ((bdlGridVertexQ k q i).val : ℝ) := by exact_mod_cast (hv i).1
    have h3 : ((bdlGridVertexQ k q i).val : ℝ) ≤ (x i).val + R := by exact_mod_cast (hv i).2.le
    have h4 : ((bdlGridVertexQ k q i).val : ℝ) ≤ (bdlWeldedCode k).posQ q i +
        (bdlBoxSide k : ℝ) / 2 := h1.1
    have h5 : (bdlWeldedCode k).posQ q i + (bdlBoxSide k : ℝ) / 2 <
        ((bdlGridVertexQ k q i).val : ℝ) + 1 := h1.2
    unfold bdlGridCenter
    constructor <;> linarith
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  change distSq3D _ _ ≤ _
  unfold distSq3D
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  nlinarith

/-- The square of a coordinate is at most the sum of the squares of all coordinates. -/
theorem sq_le_sum_sq (f : Fin 3 → ℝ) (i : Fin 3) : f i ^ 2 ≤ f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 := by
  rw [← Fin.sum_univ_three fun j => f j ^ 2]
  exact single_le_sum (f := fun j => f j ^ 2) (fun j _ => sq_nonneg (f j)) (mem_univ i)

/-- A qubit whose position lies in the ball of radius `r` around the center of the site `x` is
placed at a site within distance `ρ ≥ |r|` of `x`. -/
theorem boxDist_le_of_posQ_mem_ball {k ρ : ℕ} {x : Site k} {q : BDLWeldedQubit k} {r : ℝ}
    (hr : |r| ≤ ρ) (h : (bdlWeldedCode k).posQ q ∈ ball3D (bdlGridCenter k x) r) :
    boxDist x (bdlGridVertexQ k q) ≤ ρ := by
  rw [boxDist_le_iff]
  intro i
  have hd : ((bdlWeldedCode k).posQ q i - bdlGridCenter k x i) ^ 2 ≤ r ^ 2 :=
    (sq_le_sum_sq (fun j => (bdlWeldedCode k).posQ q j - bdlGridCenter k x j) i).trans h
  have habs := abs_le.mp ((sq_le_sq.mp hd).trans hr)
  have h1 := (snapPointToOpenBox_bounds (bdlCoordBound_add_1000_le_half_L k)
    ((hasBounded3DCoords_bdlWeldedBundled k).1 q) i).2
  have h4 : ((bdlGridVertexQ k q i).val : ℝ) ≤ (bdlWeldedCode k).posQ q i +
      (bdlBoxSide k : ℝ) / 2 := h1.1
  have h5 : (bdlWeldedCode k).posQ q i + (bdlBoxSide k : ℝ) / 2 <
      ((bdlGridVertexQ k q i).val : ℝ) + 1 := h1.2
  unfold bdlGridCenter at habs
  have h6 : ((bdlGridVertexQ k q i).val : ℝ) < ((x i).val + ρ + 1 : ℕ) := by
    push_cast
    linarith
  have h7 : ((x i).val : ℝ) < ((bdlGridVertexQ k q i).val + ρ + 1 : ℕ) := by
    push_cast
    linarith
  have h6' := Nat.cast_lt.mp h6
  have h7' := Nat.cast_lt.mp h7
  omega

/-- If two chains differ only at qubits in a ball around the center of `x`, then the pushed chains
differ only at sites near `x`. -/
theorem boxDist_le_of_pushChain_ne {k ρ : ℕ} {x : Site k} {c c' : BDLWeldedQubit k → ZMod 2}
    {r : ℝ} (hr : |r| ≤ ρ)
    (h : ∀ q, c q ≠ c' q → (bdlWeldedCode k).posQ q ∈ ball3D (bdlGridCenter k x) r)
    {p : Site k × Fin qCodeBDL} (hp : bdlPushChain k c p ≠ bdlPushChain k c' p) :
    boxDist x p.1 ≤ ρ := by
  by_cases hmem : p ∈ univ.image (bdlQubitSiteSlot k)
  · obtain ⟨q, _, rfl⟩ := mem_image.mp hmem
    rw [bdlPushChain_apply_bdlQubitSiteSlot, bdlPushChain_apply_bdlQubitSiteSlot] at hp
    rw [bdlQubitSiteSlot_eq]
    exact boxDist_le_of_posQ_mem_ball hr (h q hp)
  · rw [bdlPushChain_eq_zero_of_not_mem_image k c p hmem,
      bdlPushChain_eq_zero_of_not_mem_image k c' p hmem] at hp
    exact absurd rfl hp

/-! ## The closed chain of a local change -/

/-- The product of the recovery operators before and after a local change `c`, and `c` itself, is
supported near `c` when the two recovery chains change only near `c`. -/
theorem boxDist_le_of_loop_ne_zero [K : LocalCleaners] {k R ρ : ℕ} {x : Site k} {c : PauliChain k}
    {r : ℝ}
    (hc : ∀ p, c.1 p ≠ 0 ∨ c.2 p ≠ 0 → p.1 ∈ boxCube x R) (hR : R ≤ ρ) (hr : |r| ≤ ρ)
    (g : PauliChain k)
    (hX : ∀ q, recoverX k (syndrome (bdlWeldedCode k) (bdlPullChain k (g + c).1)) q ≠
      recoverX k (syndrome (bdlWeldedCode k) (bdlPullChain k g.1)) q →
      (bdlWeldedCode k).posQ q ∈ ball3D (bdlGridCenter k x) r)
    (hZ : ∀ q, recoverZ k (syndrome (dualCode (bdlWeldedCode k)) (bdlPullChain k (g + c).2)) q ≠
      recoverZ k (syndrome (dualCode (bdlWeldedCode k)) (bdlPullChain k g.2)) q →
      (bdlWeldedCode k).posQ q ∈ ball3D (bdlGridCenter k x) r) (p : Site k × Fin qCodeBDL)
    (hp : (recovery k (flipSet k (g + c)) + recovery k (flipSet k g) + c).1 p ≠ 0 ∨
      (recovery k (flipSet k (g + c)) + recovery k (flipSet k g) + c).2 p ≠ 0) :
    boxDist x p.1 ≤ ρ := by
  have hadd : ∀ a b : ZMod 2, a = b → a + b + 0 = 0 := by decide
  by_cases hcp : c.1 p ≠ 0 ∨ c.2 p ≠ 0
  · exact boxDist_le_of_mem_boxCube (hc p hcp) hR
  push Not at hcp
  by_contra hfar
  rcases hp with hp | hp
  · apply hp
    change bdlPushChain k _ p + bdlPushChain k _ p + c.1 p = 0
    rw [pullSynX_flipSet, pullSynX_flipSet, hcp.1]
    refine hadd _ _ (by_contra fun h => hfar (boxDist_le_of_pushChain_ne hr hX h))
  · apply hp
    change (bdlPushChain k _ p + pinChain _ p) + (bdlPushChain k _ p + pinChain _ p) + c.2 p = 0
    rw [pullSynZ_flipSet, pullSynZ_flipSet, hcp.2]
    refine hadd _ _ (congrArg₂ _
      (by_contra fun h => hfar (boxDist_le_of_pushChain_ne hr hZ h)) ?_)
    have hiff : (Sum.inl p : Check k) ∈ flipSet k (g + c) ↔ Sum.inl p ∈ flipSet k g := by
      rw [mem_flipSet_pin, mem_flipSet_pin, Prod.snd_add, Pi.add_apply, hcp.2, add_zero]
    unfold pinChain
    simp only [hiff]

theorem anchor_eq_checkSite {k : ℕ} (j : Check k) : anchor j = checkSite j := by
  rcases j with ⟨v, i⟩ | ⟨v, i⟩ | ⟨v, i⟩ <;> rfl

/-- A Pauli operator that violates no check and is supported within distance `ρ` of `x` commutes
with every Pauli operator that violates no check near `x`. -/
theorem pauliSign_eq_one {k ρ : ℕ} {x : Site k} {F g : PauliChain k} (hF : flipSet k F = ∅)
    (hsupp : ∀ p, F.1 p ≠ 0 ∨ F.2 p ≠ 0 → boxDist x p.1 ≤ ρ)
    (hρ : 2 * ρ + 1 ≤ bdlLinearTQORadius k)
    (hg : ∀ j ∈ flipSet k g, ρ + collarConstRCABDL * (2 * ρ + 1) < boxDist x (checkSite j)) :
    pauliSign F g = 1 := by
  have hexp : linearExpansionRadius (collarConstRCABDL : ℝ) (2 * ρ + 1) =
      collarConstRCABDL * (2 * ρ + 1) := by
    unfold linearExpansionRadius
    exact_mod_cast Nat.ceil_natCast (collarConstRCABDL * (2 * ρ + 1))
  have hF' : ∀ j, staticCSSPauliFlip (bdlLocalDescriptor k) F.1 F.2 j = false := by
    intro j
    rw [← Bool.not_eq_true, ← mem_flipSet, hF]
    exact notMem_empty j
  obtain ⟨h1, h2⟩ := pairing_eq_zero (bdlLocalDescriptor_satisfiesBoxF2LinearTQO k)
    (a' := g.1) (b' := g.2) hF' hρ (fun p hp => hsupp p (Or.inl hp))
    (fun p hp => hsupp p (Or.inr hp)) fun j hj => by
      rw [← Bool.not_eq_true, ← mem_flipSet]
      intro hmem
      rw [hexp, anchor_eq_checkSite] at hj
      exact absurd hj (not_le.mpr (hg j hmem))
  unfold pauliSign
  rw [h1, h2, add_zero]
  exact ite_eq_left rfl

end SharedBath.GaugeRecovery
