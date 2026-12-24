import SharedBath.Lattice

/-!
# Boxes, label counting, and closed local chains

This file contains the lattice geometry of the gauge bound. It does not refer to the memory code.

* The number of sites within distance `ρ` of a given site is at most `(2 * ρ + 1) ^ 3`. Hence the
  number of local terms near a set of checks is bounded by the number of these checks.
* A Pauli operator that violates no check and is supported near a site `x` is a product of checks
  near `x`, by the topological order property `SatisfiesBoxF2LinearTQO`. Hence it commutes with
  every Pauli operator that violates no check near `x`. This is `pairing_eq_zero`.
-/

noncomputable section

namespace SharedBath.GaugeGeometry

open Finset
open SharedBath.Lattice (boxDist_le_iff)

/-! ## Distances and cubes -/

theorem boxDist_le_of_mem_boxCube {L : ℕ} {x y : Box3D L} {R ρ : ℕ} (h : y ∈ boxCube x R)
    (hR : R ≤ ρ) : boxDist x y ≤ ρ := by
  rw [boxDist_le_iff]
  intro i
  have := (mem_filter.mp h).2 i
  omega

/-- The site `x` shifted by `-ρ` in every direction and clamped at the boundary. -/
def shiftDown {L : ℕ} (x : Box3D L) (ρ : ℕ) : Box3D L :=
  fun i => ⟨(x i).val - ρ, Nat.sub_lt_of_lt (x i).isLt⟩

/-- The ball of radius `ρ` around `x` is contained in a cube of side `2 * ρ + 1`. -/
theorem mem_boxCube_shiftDown {L : ℕ} {x y : Box3D L} {ρ : ℕ} (h : boxDist x y ≤ ρ) :
    y ∈ boxCube (shiftDown x ρ) (2 * ρ + 1) := by
  rw [boxDist_le_iff] at h
  refine mem_filter.mpr ⟨mem_univ y, fun i => ?_⟩
  have := h i
  simp only [shiftDown]
  omega

/-- The enclosing cube of that cube is contained in a larger ball around `x`. -/
theorem boxDist_le_of_mem_enclosingBoxCube {L : ℕ} {x y : Box3D L} {ρ r R : ℕ}
    (h : y ∈ enclosingBoxCube (shiftDown x ρ) r R) : boxDist x y ≤ ρ + R := by
  rw [boxDist_le_iff]
  intro i
  have := (mem_filter.mp h).2 i
  simp only [shiftDown] at this
  omega

theorem mem_boxBall_self {L : ℕ} (x : Box3D L) (r : ℕ) : x ∈ boxBall x r := by
  refine mem_filter.mpr ⟨mem_univ x, ?_⟩
  rw [boxDist_le_iff]
  intro i
  omega

/-! ## Counting -/

/-- The number of sites within distance `ρ` of a site. -/
theorem card_boxBall_le {L : ℕ} (x : Box3D L) (ρ : ℕ) : (boxBall x ρ).card ≤ (2 * ρ + 1) ^ 3 := by
  classical
  have hsub : boxBall x ρ ⊆ Fintype.piFinset fun i : Fin 3 =>
      univ.filter fun a : Fin L => a.val ∈ Icc ((x i).val - ρ) ((x i).val + ρ) := by
    intro y hy
    have h := boxDist_le_iff.mp (mem_filter.mp hy).2
    rw [Fintype.mem_piFinset]
    intro i
    have := h i
    rw [mem_filter, mem_Icc]
    exact ⟨mem_univ _, by omega, by omega⟩
  have hcard : ∀ i : Fin 3, (univ.filter fun a : Fin L =>
      a.val ∈ Icc ((x i).val - ρ) ((x i).val + ρ)).card ≤ 2 * ρ + 1 := by
    intro i
    calc (univ.filter fun a : Fin L => a.val ∈ Icc ((x i).val - ρ) ((x i).val + ρ)).card
        ≤ (Icc ((x i).val - ρ) ((x i).val + ρ)).card :=
          card_le_card_of_injOn (fun a => a.val) (fun a ha => (mem_filter.mp ha).2)
            fun a _ b _ hab => Fin.ext hab
      _ ≤ 2 * ρ + 1 := by rw [Nat.card_Icc]; omega
  calc (boxBall x ρ).card ≤ _ := card_le_card hsub
    _ = ∏ i : Fin 3, _ := Fintype.card_piFinset _
    _ ≤ ∏ _i : Fin 3, (2 * ρ + 1) := prod_le_prod fun i _ => hcard i
    _ = (2 * ρ + 1) ^ 3 := by simp

open Classical in
/-- The number of terms whose corner is within distance `ρ` of a set `u` of checks, when at most `D`
terms have the same corner. -/
theorem card_near_le {L D : ℕ} {Λ J : Type*} [Fintype Λ] {corner : Λ → Box3D L}
    (hD : ∀ x, (univ.filter fun ℓ => corner ℓ = x).card ≤ D) (u : Finset J) (site : J → Box3D L)
    (ρ : ℕ) :
    (univ.filter fun ℓ => ∃ j ∈ u, boxDist (corner ℓ) (site j) ≤ ρ).card ≤
      u.card * (D * (2 * ρ + 1) ^ 3) := by
  have hsub : (univ.filter fun ℓ => ∃ j ∈ u, boxDist (corner ℓ) (site j) ≤ ρ) ⊆
      u.biUnion fun j => (boxBall (site j) ρ).biUnion fun x =>
        univ.filter fun ℓ => corner ℓ = x := by
    intro ℓ hℓ
    obtain ⟨j, hj, hd⟩ := (mem_filter.mp hℓ).2
    rw [mem_biUnion]
    refine ⟨j, hj, ?_⟩
    rw [mem_biUnion]
    refine ⟨corner ℓ, mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    rw [boxDist_le_iff] at hd ⊢
    exact fun i => (hd i).symm
  refine (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ fun j _ => ?_)
  calc _ ≤ (boxBall (site j) ρ).card * D := card_biUnion_le_card_mul _ _ _ fun x _ => hD x
    _ ≤ (2 * ρ + 1) ^ 3 * D := Nat.mul_le_mul_right D (card_boxBall_le _ _)
    _ = D * (2 * ρ + 1) ^ 3 := Nat.mul_comm _ _

open Classical in
/-- The number of all terms, when at most `D` terms have the same corner. -/
theorem card_label_le {L D : ℕ} {Λ : Type*} [Fintype Λ] {corner : Λ → Box3D L}
    (hD : ∀ x, (univ.filter fun ℓ => corner ℓ = x).card ≤ D) : Fintype.card Λ ≤ D * L ^ 3 := by
  have hsub : (univ : Finset Λ) ⊆ (univ : Finset (Box3D L)).biUnion fun x =>
      univ.filter fun ℓ => corner ℓ = x := by
    intro ℓ _
    rw [mem_biUnion]
    exact ⟨corner ℓ, mem_univ _, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  calc Fintype.card Λ = (univ : Finset Λ).card := card_univ.symm
    _ ≤ _ := card_le_card hsub
    _ ≤ (univ : Finset (Box3D L)).card * D := card_biUnion_le_card_mul _ _ _ fun x _ => hD x
    _ = D * L ^ 3 := by simp [Nat.mul_comm]

/-! ## Closed local chains -/

section Closed

variable {L q r₀ m : ℕ} (ω : Box3D L → LocalCSSDescriptor q r₀ m)

theorem sum_singleSlotChain_mul (v : Box3D L) (i : Fin q) (b : BoxSlot3D L q → ZMod 2) :
    ∑ p, singleSlotChain v i p * b p = b (v, i) := by
  rw [sum_eq_single (v, i)]
  · simp [singleSlotChain]
  · intro p _ hp
    simp [singleSlotChain, hp]
  · intro h
    exact absurd (mem_univ _) h

variable {ω}

/-- An unviolated pin on an unused slot. -/
theorem pin_eq_zero {a b : BoxSlot3D L q → ZMod 2} {v : Box3D L} {i : Fin q}
    (h : staticCSSPauliFlip ω a b (Sum.inl (v, i)) = false) (hi : (ω v).activeSlot i = false) :
    b (v, i) = 0 := by
  simpa [staticCSSPauliFlip, hi, sum_singleSlotChain_mul] using h

/-- A pin is violated if and only if its slot is unused and the `X`-chain contains it. -/
theorem pin_eq_true_iff {a b : BoxSlot3D L q → ZMod 2} {p : BoxSlot3D L q} :
    staticCSSPauliFlip ω a b (Sum.inl p) = true ↔ (ω p.1).activeSlot p.2 = false ∧ b p ≠ 0 := by
  obtain ⟨v, i⟩ := p
  simp only [staticCSSPauliFlip, sum_singleSlotChain_mul, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq]

/-- An `X`-check label without a check is never violated. -/
theorem checkX_eq_false {a b : BoxSlot3D L q → ZMod 2} {v : Box3D L} {i : Fin m}
    (hi : ¬ i.val < (ω v).numXChecks.val) :
    staticCSSPauliFlip ω a b (Sum.inr (Sum.inl (v, i))) = false := by
  simp only [staticCSSPauliFlip, hi, decide_false, Bool.false_and]

/-- A `Z`-check label without a check is never violated. -/
theorem checkZ_eq_false {a b : BoxSlot3D L q → ZMod 2} {v : Box3D L} {i : Fin m}
    (hi : ¬ i.val < (ω v).numZChecks.val) :
    staticCSSPauliFlip ω a b (Sum.inr (Sum.inr (v, i))) = false := by
  simp only [staticCSSPauliFlip, hi, decide_false, Bool.false_and]

/-- An unviolated `X`-check. -/
theorem checkX_eq_zero {a b : BoxSlot3D L q → ZMod 2} {v : Box3D L} {i : Fin m}
    (h : staticCSSPauliFlip ω a b (Sum.inr (Sum.inl (v, i))) = false)
    (hi : i.val < (ω v).numXChecks.val) : ∑ p, a p * descriptorCheckXChain ω v i p = 0 := by
  simpa [staticCSSPauliFlip, hi] using h

/-- An unviolated `Z`-check. -/
theorem checkZ_eq_zero {a b : BoxSlot3D L q → ZMod 2} {v : Box3D L} {i : Fin m}
    (h : staticCSSPauliFlip ω a b (Sum.inr (Sum.inr (v, i))) = false)
    (hi : i.val < (ω v).numZChecks.val) : ∑ p, descriptorCheckZChain ω v i p * b p = 0 := by
  simpa [staticCSSPauliFlip, hi] using h

/-- The site at which a check is anchored. -/
def anchor : StaticCSSCheckIdx L q m → Box3D L
  | Sum.inl (v, _) => v
  | Sum.inr (Sum.inl (v, _)) => v
  | Sum.inr (Sum.inr (v, _)) => v

/-- A Pauli operator `Z(a) X(b)` that violates no check and is supported within distance `ρ` of `x`
commutes with every Pauli operator `Z(a') X(b')` that violates no check anchored within the larger
distance `ρ + linearExpansionRadius C (2 * ρ + 1)` of `x`. -/
theorem pairing_eq_zero {Lstar : ℕ} {C : ℝ} (hω : SatisfiesBoxF2LinearTQO ω Lstar C)
    {a b a' b' : BoxSlot3D L q → ZMod 2} (hF : ∀ j, staticCSSPauliFlip ω a b j = false)
    {x : Box3D L} {ρ : ℕ} (hρ : 2 * ρ + 1 ≤ Lstar) (ha : ∀ p, a p ≠ 0 → boxDist x p.1 ≤ ρ)
    (hb : ∀ p, b p ≠ 0 → boxDist x p.1 ≤ ρ)
    (hg : ∀ j, boxDist x (anchor j) ≤ ρ + linearExpansionRadius C (2 * ρ + 1) →
      staticCSSPauliFlip ω a' b' j = false) :
    ∑ p, a p * b' p = 0 ∧ ∑ p, b p * a' p = 0 := by
  have hω' := hω (2 * ρ + 1) (by omega) hρ (shiftDown x ρ)
  have hanchor : ∀ v ∈ enclosingBoxCube (shiftDown x ρ) (2 * ρ + 1)
      (linearExpansionRadius C (2 * ρ + 1)), ∀ j : StaticCSSCheckIdx L q m, anchor j = v →
      staticCSSPauliFlip ω a' b' j = false := by
    intro v hv j hj
    exact hg j (hj ▸ boxDist_le_of_mem_enclosingBoxCube hv)
  constructor
  · obtain ⟨cpin, cZ, hpin, hcZ, rfl⟩ := hω'.1 a (fun p hp => mem_boxCube_shiftDown (ha p hp))
      fun v i hi => checkX_eq_zero (hF _) hi
    have h1 : ∀ p : Box3D L × Fin q, cpin p * ∑ p', singleSlotChain p.1 p.2 p' * b' p' = 0 := by
      intro p
      by_cases hp : cpin p = 0
      · rw [hp, zero_mul]
      · obtain ⟨hact, hB⟩ := hpin p hp
        rw [sum_singleSlotChain_mul, pin_eq_zero (hanchor p.1 hB (Sum.inl (p.1, p.2)) rfl) hact,
          mul_zero]
    have h2 : ∀ p : Box3D L × Fin m,
        cZ p * ∑ p', descriptorCheckZChain ω p.1 p.2 p' * b' p' = 0 := by
      intro p
      by_cases hp : cZ p = 0
      · rw [hp, zero_mul]
      · obtain ⟨hact, hB⟩ := hcZ p hp
        rw [checkZ_eq_zero (hanchor p.1 (hB (mem_boxBall_self _ _))
          (Sum.inr (Sum.inr (p.1, p.2))) rfl) hact, mul_zero]
    calc ∑ p', ((∑ p : Box3D L × Fin q, cpin p • singleSlotChain p.1 p.2) +
          (∑ p : Box3D L × Fin m, cZ p • descriptorCheckZChain ω p.1 p.2)) p' * b' p'
        = ∑ p : Box3D L × Fin q, cpin p * ∑ p', singleSlotChain p.1 p.2 p' * b' p' +
          ∑ p : Box3D L × Fin m, cZ p * ∑ p', descriptorCheckZChain ω p.1 p.2 p' * b' p' := by
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            sum_add_distrib, sum_mul, mul_sum, mul_assoc]
          rw [sum_comm, sum_comm (s := (univ : Finset (BoxSlot3D L q)))
            (t := (univ : Finset (Box3D L × Fin m)))]
      _ = 0 := by simp only [h1, h2, sum_const_zero, add_zero]
  · have hact : ∀ p : BoxSlot3D L q, b p ≠ 0 → (ω p.1).activeSlot p.2 = true := by
      intro p hp
      by_contra h
      exact hp (pin_eq_zero (hF (Sum.inl (p.1, p.2))) (Bool.eq_false_iff.mpr h))
    obtain ⟨cX, hcX, rfl⟩ := hω'.2 b (fun p hp => mem_boxCube_shiftDown (hb p hp)) hact
      fun v i hi => by simpa only [mul_comm] using checkZ_eq_zero (hF _) hi
    have h1 : ∀ p : Box3D L × Fin m,
        cX p * ∑ p', descriptorCheckXChain ω p.1 p.2 p' * a' p' = 0 := by
      intro p
      by_cases hp : cX p = 0
      · rw [hp, zero_mul]
      · obtain ⟨hact, hB⟩ := hcX p hp
        have h := checkX_eq_zero (hanchor p.1 (hB (mem_boxBall_self _ _))
          (Sum.inr (Sum.inl (p.1, p.2))) rfl) hact
        rw [sum_congr rfl fun p' _ => mul_comm _ _, h, mul_zero]
    calc ∑ p', (∑ p : Box3D L × Fin m, cX p • descriptorCheckXChain ω p.1 p.2) p' * a' p'
        = ∑ p : Box3D L × Fin m, cX p * ∑ p', descriptorCheckXChain ω p.1 p.2 p' * a' p' := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum, mul_assoc]
          rw [sum_comm]
      _ = 0 := by simp only [h1, sum_const_zero]

end Closed

end SharedBath.GaugeGeometry
