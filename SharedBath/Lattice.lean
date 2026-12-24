import SharedBath.Labels

/-!
# Flip sets and commutation signs of Pauli operators on the lattice

A Pauli operator `Z(a) X(b)` flips the checks in `flipSet k (a, b)`. This file proves

* that flip sets add up by symmetric difference and that commutation signs are multiplicative and
  symmetric;
* that the flip set of a chain on the qubits of the welded code is the image of its syndrome, so
  that the two bare logical operators flip no check;
* that a flipped check has its anchor within distance `9` of the support of the operator. Hence an
  operator supported in a cube of side `R` flips a number of checks that is bounded in terms of `R`,
  and in a family of local operators each check is flipped by a bounded number of members. Both
  bounds do not depend on the size of the lattice.
-/

noncomputable section

namespace SharedBath

open scoped symmDiff
open WeldedHierarchy WeldedHierarchy.BDLDecoder

namespace Lattice

/-! ## Linearity of the flip pattern -/

lemma decide_add_ne_zero (x y : ZMod 2) :
    decide (x + y ≠ 0) = xor (decide (x ≠ 0)) (decide (y ≠ 0)) := by
  revert x y; decide

/-- The flip pattern of a product of two Pauli operators is the sum modulo two of their flip
patterns. -/
lemma staticCSSPauliFlip_add {L q r m : ℕ} (ω : Box3D L → LocalCSSDescriptor q r m)
    (a a' b b' : BoxSlot3D L q → ZMod 2) (j : StaticCSSCheckIdx L q m) :
    staticCSSPauliFlip ω (a + a') (b + b') j =
      xor (staticCSSPauliFlip ω a b j) (staticCSSPauliFlip ω a' b' j) := by
  rcases j with ⟨v, s⟩ | ⟨v, idx⟩ | ⟨v, idx⟩ <;>
    simp only [staticCSSPauliFlip, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib,
      decide_add_ne_zero, Bool.and_xor_distrib_left]

/-- A check lies in the flip set of an operator exactly when its flip pattern is `true` there. -/
lemma mem_flipSet {k : ℕ} {g : PauliChain k} {j : Check k} :
    j ∈ flipSet k g ↔ staticCSSPauliFlip (bdlLocalDescriptor k) g.1 g.2 j = true := by
  simp only [flipSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The indicator function of a flip set is the flip pattern. -/
lemma boolSyndrome_flipSet (k : ℕ) (g : PauliChain k) :
    boolSyndrome (flipSet k g) = staticCSSPauliFlip (bdlLocalDescriptor k) g.1 g.2 := by
  funext j
  rw [boolSyndrome, Bool.eq_iff_iff, decide_eq_true_iff, mem_flipSet]

end Lattice

open SharedBath.Lattice

/-- The flip set of a product of two Pauli operators is the symmetric difference of their flip
sets. -/
theorem flipSet_add {k : ℕ} (g h : PauliChain k) :
    flipSet k (g + h) = flipSet k g ∆ flipSet k h := by
  ext j
  rw [Finset.mem_symmDiff, mem_flipSet, mem_flipSet, mem_flipSet, Prod.fst_add, Prod.snd_add,
    staticCSSPauliFlip_add]
  cases staticCSSPauliFlip (bdlLocalDescriptor k) g.1 g.2 j <;>
    cases staticCSSPauliFlip (bdlLocalDescriptor k) h.1 h.2 j <;> simp

/-- The identity operator flips no check. -/
theorem flipSet_zero (k : ℕ) : flipSet k 0 = ∅ := by
  have h := flipSet_add (0 : PauliChain k) 0
  rwa [add_zero, symmDiff_self] at h

/-! ## Commutation signs -/

/-- The sign `(-1)^x` is multiplicative in `x`. -/
lemma Lattice.sign_add (x y : ZMod 2) : (if x + y = 0 then (1 : ℝ) else -1) =
    (if x = 0 then 1 else -1) * (if y = 0 then 1 else -1) := by
  rcases _root_.zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases _root_.zmod2_eq_zero_or_one y with rfl | rfl
  · simp
  · simp
  · simp
  · simp [zmod2_add_self]

/-- The commutation sign is multiplicative in the first operator. -/
theorem pauliSign_add_left {k : ℕ} (g g' h : PauliChain k) :
    pauliSign (g + g') h = pauliSign g h * pauliSign g' h := by
  have hsum : (∑ p, (g + g').1 p * h.2 p + ∑ p, (g + g').2 p * h.1 p) =
      (∑ p, g.1 p * h.2 p + ∑ p, g.2 p * h.1 p) +
        (∑ p, g'.1 p * h.2 p + ∑ p, g'.2 p * h.1 p) := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  rw [pauliSign, hsum, sign_add, pauliSign, pauliSign]

/-- The commutation sign is symmetric. -/
theorem pauliSign_comm {k : ℕ} (g h : PauliChain k) : pauliSign g h = pauliSign h g := by
  have hsum : (∑ p, g.1 p * h.2 p + ∑ p, g.2 p * h.1 p) =
      ∑ p, h.1 p * g.2 p + ∑ p, h.2 p * g.1 p := by
    rw [add_comm]
    simp only [mul_comm]
  rw [pauliSign, hsum, pauliSign]

/-- The commutation sign is `1` or `-1`. -/
theorem pauliSign_eq (k : ℕ) (g h : PauliChain k) : pauliSign g h = 1 ∨ pauliSign g h = -1 := by
  rw [pauliSign]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ## Flip sets of chains on the welded code -/

namespace Lattice

lemma boolToZMod2_ne_zero (b : Bool) : boolToZMod2 b ≠ 0 ↔ b = true := by
  cases b <;> decide

/-- Every label of an `X`-check that carries a check is the label of an `X`-check of the welded
code. -/
lemma exists_bdlCheckXSlot_eq {k : ℕ} {v : Site k} {idx : Fin mMaxBDL}
    (h : idx.val < (bdlLocalDescriptor k v).numXChecks.val) :
    ∃ mX, bdlCheckXSlot k mX = Sum.inr (Sum.inl (v, idx)) := by
  rw [numXChecks_val_eq_card_fiber] at h
  have h_inj : Function.Injective (bdlCellIndexX k) :=
    Fin.val_injective.comp (Fintype.equivFin _).injective
  obtain ⟨mX, rfl, hr⟩ :=
    fiber_localRank_surjective_bdl (bdlGridVertexX k) (bdlCellIndexX k) h_inj v idx.val h
  exact ⟨mX, congrArg (fun i => Sum.inr (Sum.inl (bdlGridVertexX k mX, i))) (Fin.ext hr)⟩

/-- Every label of a `Z`-check that carries a check is the label of a `Z`-check of the welded
code. -/
lemma exists_bdlCheckZSlot_eq {k : ℕ} {v : Site k} {idx : Fin mMaxBDL}
    (h : idx.val < (bdlLocalDescriptor k v).numZChecks.val) :
    ∃ mZ, bdlCheckZSlot k mZ = Sum.inr (Sum.inr (v, idx)) := by
  rw [numZChecks_val_eq_card_fiber] at h
  have h_inj : Function.Injective (bdlCellIndexZ k) :=
    Fin.val_injective.comp (Fintype.equivFin _).injective
  obtain ⟨mZ, rfl, hr⟩ :=
    fiber_localRank_surjective_bdl (bdlGridVertexZ k) (bdlCellIndexZ k) h_inj v idx.val h
  exact ⟨mZ, congrArg (fun i => Sum.inr (Sum.inr (bdlGridVertexZ k mZ, i))) (Fin.ext hr)⟩

/-- An `X`-check of the welded code is flipped by `Z(a) X(b)` exactly when it is violated by the
restriction of `a` to the qubits of the code. -/
lemma bdlCheckXSlot_mem_flipSet {k : ℕ} {g : PauliChain k} {mX : BDLWeldedCheckX k} :
    bdlCheckXSlot k mX ∈ flipSet k g ↔
      syndrome (bdlWeldedCode k) (bdlPullChain k g.1) mX ≠ 0 := by
  rw [mem_flipSet, ← bdlPullSynX_staticCSSPauliFlip k g.1 g.2]
  exact (boolToZMod2_ne_zero _).symm

/-- A `Z`-check of the welded code is flipped by `Z(a) X(b)` exactly when it is violated by the
restriction of `b` to the qubits of the code. -/
lemma bdlCheckZSlot_mem_flipSet {k : ℕ} {g : PauliChain k} {mZ : BDLWeldedCheckZ k} :
    bdlCheckZSlot k mZ ∈ flipSet k g ↔
      syndrome (dualCode (bdlWeldedCode k)) (bdlPullChain k g.2) mZ ≠ 0 := by
  rw [mem_flipSet, ← bdlPullSynZ_staticCSSPauliFlip k g.1 g.2]
  exact (boolToZMod2_ne_zero _).symm

/-- A chain on the qubits of the welded code vanishes at the slots that carry a pin. -/
lemma bdlPushChain_eq_zero_of_inactive {k : ℕ} (c : BDLWeldedQubit k → ZMod 2) {v : Site k}
    {s : Fin qCodeBDL} (h : (bdlLocalDescriptor k v).activeSlot s = false) :
    bdlPushChain k c (v, s) = 0 := by
  refine bdlPushChain_eq_zero_of_not_mem_image k c (v, s) fun hp => ?_
  obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hp
  rw [bdlQubitSiteSlot_eq k q] at hq
  have hqv : bdlGridVertexQ k q = v := (Prod.ext_iff.mp hq).1
  have hqs : bdlQubitLocalRank k q = s.val := congr_arg Fin.val (Prod.ext_iff.mp hq).2
  have hact : (bdlLocalDescriptor k v).activeSlot s = true := by
    dsimp only [bdlLocalDescriptor, bdlLocalDescriptorOfPlacement]
    rw [decide_eq_true_iff, ← hqv, ← hqs]
    exact bdlQubitLocalRank_lt_card k q
  rw [h] at hact
  exact Bool.false_ne_true hact

end Lattice

/-- The operator `Z(e)`, for a chain `e` on the qubits of the welded code, flips exactly the
`X`-checks that are violated by `e`. -/
theorem flipSet_push_X (k : ℕ) (e : BDLWeldedQubit k → ZMod 2) :
    flipSet k (bdlPushChain k e, 0) =
      (Finset.univ.filter fun mX => syndrome (bdlWeldedCode k) e mX ≠ 0).image
        (bdlCheckXSlot k) := by
  have hX : ∀ mX, bdlCheckXSlot k mX ∈ flipSet k (bdlPushChain k e, 0) ↔
      syndrome (bdlWeldedCode k) e mX ≠ 0 := fun mX => by
    rw [bdlCheckXSlot_mem_flipSet, bdlPullChain_bdlPushChain]
  ext j
  rw [Finset.mem_image]
  constructor
  · intro hj
    rcases j with ⟨v, s⟩ | ⟨v, idx⟩ | ⟨v, idx⟩
    · rw [mem_flipSet] at hj
      simp [staticCSSPauliFlip] at hj
    · have hlt : idx.val < (bdlLocalDescriptor k v).numXChecks.val := by
        rw [mem_flipSet, staticCSSPauliFlip, Bool.and_eq_true, decide_eq_true_iff] at hj
        exact hj.1
      obtain ⟨mX, hmX⟩ := exists_bdlCheckXSlot_eq hlt
      rw [← hmX, hX] at hj
      exact ⟨mX, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hmX⟩
    · rw [mem_flipSet] at hj
      simp [staticCSSPauliFlip] at hj
  · rintro ⟨mX, hmX, rfl⟩
    exact (hX mX).mpr (Finset.mem_filter.mp hmX).2

/-- The operator `X(e)`, for a chain `e` on the qubits of the welded code, flips exactly the
`Z`-checks that are violated by `e`. -/
theorem flipSet_push_Z (k : ℕ) (e : BDLWeldedQubit k → ZMod 2) :
    flipSet k (0, bdlPushChain k e) =
      (Finset.univ.filter fun mZ => syndrome (dualCode (bdlWeldedCode k)) e mZ ≠ 0).image
        (bdlCheckZSlot k) := by
  have hZ : ∀ mZ, bdlCheckZSlot k mZ ∈ flipSet k (0, bdlPushChain k e) ↔
      syndrome (dualCode (bdlWeldedCode k)) e mZ ≠ 0 := fun mZ => by
    rw [bdlCheckZSlot_mem_flipSet, bdlPullChain_bdlPushChain]
  ext j
  rw [Finset.mem_image]
  constructor
  · intro hj
    rcases j with ⟨v, s⟩ | ⟨v, idx⟩ | ⟨v, idx⟩
    · rw [mem_flipSet, staticCSSPauliFlip, Bool.and_eq_true, decide_eq_true_iff] at hj
      refine absurd ?_ hj.2
      refine Finset.sum_eq_zero fun p _ => ?_
      dsimp only
      by_cases hp : p = (v, s)
      · rw [hp, bdlPushChain_eq_zero_of_inactive e (by simpa using hj.1), mul_zero]
      · simp [singleSlotChain, hp]
    · rw [mem_flipSet] at hj
      simp [staticCSSPauliFlip] at hj
    · have hlt : idx.val < (bdlLocalDescriptor k v).numZChecks.val := by
        rw [mem_flipSet, staticCSSPauliFlip, Bool.and_eq_true, decide_eq_true_iff] at hj
        exact hj.1
      obtain ⟨mZ, hmZ⟩ := exists_bdlCheckZSlot_eq hlt
      rw [← hmZ, hZ] at hj
      exact ⟨mZ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hmZ⟩
  · rintro ⟨mZ, hmZ, rfl⟩
    exact (hZ mZ).mpr (Finset.mem_filter.mp hmZ).2

/-- The bare logical operator `X̄` flips no check. -/
theorem flipSet_logicalX (k : ℕ) : flipSet k (logicalX k) = ∅ := by
  rw [logicalX, flipSet_push_Z, syndrome_bdlWeldedLX]
  simp

/-- The bare logical operator `Z̄` flips no check. -/
theorem flipSet_logicalZ (k : ℕ) : flipSet k (logicalZ k) = ∅ := by
  rw [logicalZ, flipSet_push_X, syndrome_bdlWeldedLZ]
  simp

/-! ## Locality of the flip pattern -/

namespace Lattice

/-- The distance of two sites is at most `r` when all their coordinates differ by at most `r`. -/
lemma boxDist_le_iff {L r : ℕ} {x y : Box3D L} :
    boxDist x y ≤ r ↔ ∀ μ, (x μ).val ≤ (y μ).val + r ∧ (y μ).val ≤ (x μ).val + r := by
  rw [boxDist, Finset.sup_le_iff]
  simp only [Finset.mem_univ, true_implies, coordDist]
  exact forall_congr' fun μ => by omega

/-- A site reached from `v` by an offset in the cube `[-r, r]³` is at distance at most `r`. -/
lemma boxDist_le_of_shift {L r : ℕ} {v w : Box3D L} {nb : LocalNeighborhoodIdx r}
    (hin : InOpenBox v (neighborhoodOffset r nb))
    (hsh : shiftOpenBox v (neighborhoodOffset r nb) = w) : boxDist v w ≤ r := by
  rw [boxDist_le_iff]
  intro μ
  have h1 := (nb μ).isLt
  have h2 := hin μ
  have h3 : (shiftOpenBox v (neighborhoodOffset r nb) μ).val = (w μ).val :=
    congrArg (fun z : Box3D L => (z μ).val) hsh
  dsimp only [shiftOpenBox, shiftOpenBoxD] at h3
  rw [dite_eq_left h2] at h3
  dsimp only [neighborhoodOffset] at h2 h3
  omega

/-- An `X`-check with anchor `v` acts only on sites at distance at most `r` from `v`. -/
lemma boxDist_le_of_checkX {L q r m : ℕ} {ω : Box3D L → LocalCSSDescriptor q r m} {v : Box3D L}
    {idx : Fin m} {p : BoxSlot3D L q} (h : descriptorCheckXChain ω v idx p ≠ 0) :
    boxDist v p.1 ≤ r := by
  obtain ⟨w, s⟩ := p
  dsimp only [descriptorCheckXChain] at h
  split_ifs at h with hc
  · obtain ⟨-, nb, hin, hsh, -⟩ := hc
    exact boxDist_le_of_shift hin hsh
  · exact absurd rfl h

/-- A `Z`-check with anchor `v` acts only on sites at distance at most `r` from `v`. -/
lemma boxDist_le_of_checkZ {L q r m : ℕ} {ω : Box3D L → LocalCSSDescriptor q r m} {v : Box3D L}
    {idx : Fin m} {p : BoxSlot3D L q} (h : descriptorCheckZChain ω v idx p ≠ 0) :
    boxDist v p.1 ≤ r := by
  obtain ⟨w, s⟩ := p
  dsimp only [descriptorCheckZChain] at h
  split_ifs at h with hc
  · obtain ⟨-, nb, hin, hsh, -⟩ := hc
    exact boxDist_le_of_shift hin hsh
  · exact absurd rfl h

/-- A set of sites whose coordinates lie in given windows of length `n` has at most `n³`
elements. -/
lemma card_le_of_window {L n : ℕ} (S : Finset (Box3D L)) (a : Fin 3 → ℤ)
    (h : ∀ y ∈ S, ∀ μ, a μ ≤ ((y μ).val : ℤ) ∧ ((y μ).val : ℤ) < a μ + n) : S.card ≤ n ^ 3 := by
  have hcard : (Fintype.piFinset fun μ : Fin 3 => Finset.Ico (a μ) (a μ + n)).card = n ^ 3 := by
    rw [Fintype.card_piFinset]
    simp
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun y μ => ((y μ).val : ℤ)) (fun y hy => ?_)
    fun y _ z _ hyz => ?_
  · exact Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun μ => Finset.mem_Ico.mpr (h y hy μ))
  · funext μ
    exact Fin.ext (Int.ofNat_injective (congrFun hyz μ))

/-- The slot, or the number, of a check label at its site. -/
def checkSlot {k : ℕ} : Check k → Fin qCodeBDL ⊕ Fin mMaxBDL ⊕ Fin mMaxBDL
  | Sum.inl (_, s) => Sum.inl s
  | Sum.inr (Sum.inl (_, i)) => Sum.inr (Sum.inl i)
  | Sum.inr (Sum.inr (_, i)) => Sum.inr (Sum.inr i)

/-- A check label is determined by its site and its slot or number there. -/
lemma checkSite_checkSlot_injective {k : ℕ} :
    Function.Injective fun j : Check k => (checkSite j, checkSlot j) := by
  rintro (⟨v, s⟩ | ⟨v, s⟩ | ⟨v, s⟩) (⟨w, t⟩ | ⟨w, t⟩ | ⟨w, t⟩) h <;>
    simp_all [checkSite, checkSlot]

/-- A set of checks with anchors in `N` has at most `|N| (q + 2 m)` elements, where `q` is the
number of slots per site and `m` the number of labels for each type of checks. -/
lemma card_le_of_checkSite_mem {k : ℕ} (S : Finset (Check k)) (N : Finset (Site k))
    (h : ∀ j ∈ S, checkSite j ∈ N) : S.card ≤ N.card * (qCodeBDL + (mMaxBDL + mMaxBDL)) := by
  have hcard : (N ×ˢ (Finset.univ : Finset (Fin qCodeBDL ⊕ Fin mMaxBDL ⊕ Fin mMaxBDL))).card =
      N.card * (qCodeBDL + (mMaxBDL + mMaxBDL)) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
  rw [← hcard]
  exact Finset.card_le_card_of_injOn (fun j => (checkSite j, checkSlot j))
    (fun j hj => Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨h j hj, Finset.mem_univ _⟩))
    checkSite_checkSlot_injective.injOn

end Lattice

/-- A check flipped by a Pauli operator has its anchor within distance `9` of the support of the
operator. -/
theorem exists_near_of_mem_flipSet {k : ℕ} {g : PauliChain k} {j : Check k} (hj : j ∈ flipSet k g) :
    ∃ p, (g.1 p ≠ 0 ∨ g.2 p ≠ 0) ∧ boxDist (checkSite j) p.1 ≤ 9 := by
  rw [mem_flipSet] at hj
  rcases j with ⟨v, s⟩ | ⟨v, idx⟩ | ⟨v, idx⟩
  · rw [staticCSSPauliFlip, Bool.and_eq_true, decide_eq_true_iff] at hj
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj.2
    have hpv : p = (v, s) := by
      by_contra hne
      simp [singleSlotChain, hne] at hp
    refine ⟨p, Or.inr (right_ne_zero_of_mul hp), boxDist_le_iff.mpr fun μ => ?_⟩
    rw [hpv]
    exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  · rw [staticCSSPauliFlip, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hj
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj.2
    exact ⟨p, Or.inl (left_ne_zero_of_mul hp), boxDist_le_of_checkX (right_ne_zero_of_mul hp)⟩
  · rw [staticCSSPauliFlip, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hj
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj.2
    exact ⟨p, Or.inr (right_ne_zero_of_mul hp), boxDist_le_of_checkZ (left_ne_zero_of_mul hp)⟩

namespace Lattice

/-- If an operator supported in a cube flips a check, then every coordinate of the anchor of the
check is close to the corresponding coordinate of the corner of the cube. -/
lemma checkSite_near_corner {k R : ℕ} {x : Site k} {g : PauliChain k}
    (hg : ∀ p, g.1 p ≠ 0 ∨ g.2 p ≠ 0 → p.1 ∈ boxCube x R) {j : Check k} (hj : j ∈ flipSet k g)
    (μ : Fin 3) :
    (x μ).val ≤ (checkSite j μ).val + 9 ∧ (checkSite j μ).val < (x μ).val + R + 9 := by
  obtain ⟨p, hp, hd⟩ := exists_near_of_mem_flipSet hj
  have h1 := (Finset.mem_filter.mp (hg p hp)).2 μ
  have h2 := boxDist_le_iff.mp hd μ
  omega

end Lattice

/-- An operator supported in a cube of side `R` flips a number of checks that is bounded in terms
of `R` only. -/
theorem exists_flipSet_card_le (R : ℕ) : ∃ h : ℕ, ∀ (k : ℕ) (x : Site k) (g : PauliChain k),
    (∀ p, g.1 p ≠ 0 ∨ g.2 p ≠ 0 → p.1 ∈ boxCube x R) → (flipSet k g).card ≤ h := by
  refine ⟨(R + 18) ^ 3 * (qCodeBDL + (mMaxBDL + mMaxBDL)), fun k x g hg => ?_⟩
  refine (card_le_of_checkSite_mem _ ((flipSet k g).image checkSite) fun j hj =>
    Finset.mem_image_of_mem _ hj).trans (Nat.mul_le_mul_right _ ?_)
  refine card_le_of_window _ (fun μ => ((x μ).val : ℤ) - 9) fun y hy μ => ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  have h := checkSite_near_corner hg hj μ
  push_cast
  omega

open Classical in
/-- In a family of operators supported in cubes of side `R`, with at most `D` operators for each
corner, a check is flipped by a number of members that is bounded in terms of `R` and `D` only. -/
theorem exists_card_mask_le (R D : ℕ) : ∃ d : ℕ, ∀ (k : ℕ) (Λ : Type) [Fintype Λ]
    (L : LabelFamily (sideLength k) qCodeBDL Λ R D) (j : Check k),
    (Finset.univ.filter fun ℓ => j ∈ L.data.mask ℓ).card ≤ d := by
  refine ⟨D * (R + 18) ^ 3, fun k Λ _ L j => ?_⟩
  refine (Finset.card_le_mul_card_image (f := L.corner) _ D fun x _ => ?_).trans
    (Nat.mul_le_mul_left _ ?_)
  · refine le_trans (Finset.card_le_card fun ℓ hℓ => ?_) (L.multiplicity x)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hℓ).2⟩
  · refine card_le_of_window _ (fun μ => ((checkSite j μ).val : ℤ) - 8 - R) fun y hy μ => ?_
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hy
    have h := checkSite_near_corner (L.supported ℓ) (Finset.mem_filter.mp hℓ).2 μ
    push_cast
    omega

end SharedBath
