import SharedBath.ClockPins

/-!
# Syndromes, register values and operators along the path of the clock

Fix a branch `b` and a syndrome `s` of the memory. After the first `x` steps of the clock the memory
has the syndrome `pathSyndrome x`, the register has the value `pathRegister x`, and the operator
`pathOp x` has been applied to the spins. This file proves

* that only the work steps flip checks, and that no step flips a pin of a free site;
* the energy balance `pathRegister_eq`: the register has collected the pin values of the ramp steps
  and has paid for the change of the energy of the memory;
* that for a typical syndrome all register values on the path are allowed (`energy_path`);
* that `pathOp x` acts on the states with the syndrome `s` as `1` in the first idle interval, and as
  the branch operator in the second one, up to signs (`exists_pathOp_of_le`, `exists_pathOp_of_ge`).
-/

noncomputable section

namespace SharedBath.ClockPath

open scoped symmDiff
open WeldedHierarchy WeldedHierarchy.BDLDecoder SharedBath.Lattice

variable {k : ℕ} (Y : ClockData k) (b : Bool × Bool) (s : Finset (Check k))

/-! ## The chains of the steps -/

/-- The part of the branch operator that belongs to the step `x`. It is zero if `x` is not a work
step. -/
def workPart (x : ℕ) : PauliChain k :=
  if hx : Y.idle + Y.ramp ≤ x ∧ x < Y.idle + Y.ramp + qubitCount k then
    slotPart (branchChain k b) (qubitSlot k ⟨x - (Y.idle + Y.ramp), by omega⟩)
  else 0

/-- No part of the branch operator belongs to an idle step or a ramp step. -/
lemma workPart_eq_zero {x : ℕ}
    (hx : ¬ (Y.idle + Y.ramp ≤ x ∧ x < Y.idle + Y.ramp + qubitCount k)) : workPart Y b x = 0 :=
  dite_eq_right hx

/-- A step applies the Pauli matrix `Z` on a free site, or its part of the branch operator. -/
lemma stepChain_cases (x : Fin Y.len) :
    (workPart Y b x = 0 ∧ Y.stepChain x b = pinChain (Y.site x) markSlot) ∨
      ((Y.idle + Y.ramp ≤ x.val ∧ x.val < Y.idle + Y.ramp + qubitCount k) ∧
        Y.stepChain x b = workPart Y b x ∧
        ∃ j, workPart Y b x = slotPart (branchChain k b) (qubitSlot k j)) := by
  unfold ClockData.stepChain workPart
  split_ifs with h1 h2
  · exact Or.inl ⟨h2, rfl⟩
  · exact Or.inr ⟨h1, rfl, _, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

/-- Only the work steps flip checks. -/
lemma flipSet_stepChain_eq_empty {x : Fin Y.len}
    (hx : ¬ (Y.idle + Y.ramp ≤ x.val ∧ x.val < Y.idle + Y.ramp + qubitCount k)) :
    flipSet k (Y.stepChain x b) = ∅ := by
  rcases stepChain_cases Y b x with ⟨-, h⟩ | ⟨h, -⟩
  · rw [h, flipSet_pinChain (Y.site_free x)]
  · exact absurd h hx

/-- A step flips at most `h` checks. -/
lemma card_flipSet_stepChain_le (x : Fin Y.len) : (flipSet k (Y.stepChain x b)).card ≤ Y.h := by
  rcases stepChain_cases Y b x with ⟨-, h⟩ | ⟨-, h, j, hj⟩
  · rw [h, flipSet_pinChain (Y.site_free x), Finset.card_empty]
    exact Nat.zero_le _
  · rw [h, hj]
    exact Y.card_flipSet_le _ _

/-- An operator on one slot flips no pin of another site. -/
lemma pin_notMem_flipSet_slotPart {v : Site k} {i : Fin qCodeBDL} {g : PauliChain k}
    {p : BoxSlot3D (sideLength k) qCodeBDL} (hv : v ≠ p.1) :
    (Sum.inl (v, i) : Check k) ∉ flipSet k (slotPart g p) := by
  rw [mem_flipSet, staticCSSPauliFlip, Bool.and_eq_true, decide_eq_true_iff]
  rintro ⟨-, h⟩
  refine h (Finset.sum_eq_zero fun p' _ => ?_)
  by_cases h1 : p' = (v, i)
  · have h2 : p' ≠ p := fun h2 => hv (by rw [← h2, h1])
    simp [slotPart, h2]
  · simp [singleSlotChain, h1]

/-- No step flips a pin of a free site. -/
lemma pin_notMem_flipSet_stepChain (x y : Fin Y.len) (i : Fin qCodeBDL) :
    (Sum.inl (Y.site y, i) : Check k) ∉ flipSet k (Y.stepChain x b) := by
  rcases stepChain_cases Y b x with ⟨-, h⟩ | ⟨-, h, j, hj⟩
  · rw [h, flipSet_pinChain (Y.site_free x)]
    exact Finset.notMem_empty _
  · rw [h, hj]
    refine pin_notMem_flipSet_slotPart ?_
    rw [qubitSlot, bdlQubitSiteSlot_eq]
    exact Y.site_free y _

/-! ## The syndrome of the memory -/

/-- The syndrome of the memory after the first `x` steps. -/
def pathSyndrome : ℕ → Finset (Check k)
  | 0 => s
  | x + 1 => if h : x < Y.len then pathSyndrome x ∆ flipSet k (Y.stepChain ⟨x, h⟩ b)
      else pathSyndrome x

/-- A step changes the syndrome by its flip set. -/
lemma pathSyndrome_succ (x : Fin Y.len) : pathSyndrome Y b s (x.val + 1) =
    pathSyndrome Y b s x.val ∆ flipSet k (Y.stepChain x b) := by
  rw [pathSyndrome, dite_eq_left x.isLt]

/-- The syndrome does not change in the first idle interval and in the ramp interval. -/
lemma pathSyndrome_of_le {x : ℕ} (hx : x ≤ Y.idle + Y.ramp) : pathSyndrome Y b s x = s := by
  induction x with
  | zero => rfl
  | succ x ih =>
    have h : x < Y.len := by simp only [ClockData.len]; omega
    rw [pathSyndrome_succ Y b s ⟨x, h⟩, ih (by omega), flipSet_stepChain_eq_empty Y b
      (fun h1 => by have := h1.1; dsimp only at this; omega)]
    exact symmDiff_bot s

/-- The pins of the free sites do not change. -/
lemma pin_mem_pathSyndrome (y : Fin Y.len) (i : Fin qCodeBDL) (x : ℕ) :
    (Sum.inl (Y.site y, i) : Check k) ∈ pathSyndrome Y b s x ↔
      (Sum.inl (Y.site y, i) : Check k) ∈ s := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [pathSyndrome]
    split_ifs with h
    · rw [Finset.mem_symmDiff, ih]
      have h1 := pin_notMem_flipSet_stepChain Y b ⟨x, h⟩ y i
      constructor
      · rintro (h2 | h2)
        · exact h2.1
        · exact absurd h2.1 h1
      · exact fun h2 => Or.inl ⟨h2, h1⟩
    · exact ih

/-- The change of the number of violated checks is bounded by the number of flipped checks. -/
lemma abs_card_symmDiff_sub_le {α : Type} [DecidableEq α] (s F : Finset α) :
    |((s ∆ F).card : ℤ) - s.card| ≤ F.card := by
  have h1 : (s ∆ F).card ≤ s.card + F.card :=
    (Finset.card_le_card fun x hx => by
      rw [Finset.mem_symmDiff] at hx
      rw [Finset.mem_union]
      tauto).trans (Finset.card_union_le s F)
  have h2 : s.card ≤ (s ∆ F).card + F.card :=
    (Finset.card_le_card fun x hx => by
      rw [Finset.mem_union, Finset.mem_symmDiff]
      tauto).trans (Finset.card_union_le (s ∆ F) F)
  rw [abs_le]
  constructor <;> omega

/-- The energy of the memory changes by at most `h` in each work step, and not in the other
steps. -/
lemma abs_card_pathSyndrome_sub_le {x : ℕ} (hx : x ≤ Y.len) :
    |((pathSyndrome Y b s x).card : ℤ) - s.card| ≤
      Y.h * (min (x - (Y.idle + Y.ramp)) (qubitCount k) : ℕ) := by
  induction x with
  | zero => simp [pathSyndrome]
  | succ x ih =>
    have ih' := ih (by omega)
    rw [pathSyndrome_succ Y b s ⟨x, by omega⟩]
    by_cases h : Y.idle + Y.ramp ≤ x ∧ x < Y.idle + Y.ramp + qubitCount k
    · have h1 : min (x + 1 - (Y.idle + Y.ramp)) (qubitCount k) =
          min (x - (Y.idle + Y.ramp)) (qubitCount k) + 1 := by omega
      have h2 := abs_card_symmDiff_sub_le (pathSyndrome Y b s x)
        (flipSet k (Y.stepChain ⟨x, by omega⟩ b))
      have h3 := card_flipSet_stepChain_le Y b ⟨x, by omega⟩
      have h4 : ((flipSet k (Y.stepChain ⟨x, by omega⟩ b)).card : ℤ) ≤ Y.h := by exact_mod_cast h3
      rw [h1, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      rw [abs_le] at h2 ih' ⊢
      constructor <;> linarith [h2.1, h2.2, ih'.1, ih'.2]
    · have h1 : min (x + 1 - (Y.idle + Y.ramp)) (qubitCount k) =
          min (x - (Y.idle + Y.ramp)) (qubitCount k) := by omega
      rw [flipSet_stepChain_eq_empty Y b h, h1]
      have h2 : pathSyndrome Y b s x ∆ (∅ : Finset (Check k)) = pathSyndrome Y b s x :=
        symmDiff_bot _
      rw [h2]
      exact ih'

/-! ## The register -/

/-- The register after the first `x` steps. -/
def pathRegister : ℕ → ℤ
  | 0 => 0
  | x + 1 => if h : x < Y.len then
      pathRegister x + Y.stepShift ⟨x, h⟩ b (pathSyndrome Y b s x) else pathRegister x

/-- A step changes the register by `stepShift`. -/
lemma pathRegister_succ (x : Fin Y.len) : pathRegister Y b s (x.val + 1) =
    pathRegister Y b s x.val + Y.stepShift x b (pathSyndrome Y b s x.val) := by
  rw [pathRegister, dite_eq_left x.isLt]

/-- The energy supplied by the pins in the first `x` steps. -/
def rampSum (x : ℕ) : ℤ :=
  ∑ y : Fin Y.len with (Y.idle ≤ y.val ∧ y.val < Y.idle + Y.ramp) ∧ y.val < x, Y.pinValue y s

/-- At the start the pins have supplied no energy. -/
lemma rampSum_zero : rampSum Y s 0 = 0 := by
  rw [rampSum]
  refine Finset.sum_eq_zero fun y hy => ?_
  exact absurd (Finset.mem_filter.1 hy).2.2 (Nat.not_lt_zero _)

/-- A ramp step supplies its pin value, and the other steps supply nothing. -/
lemma rampSum_succ (x : Fin Y.len) : rampSum Y s (x.val + 1) = rampSum Y s x.val +
    if Y.idle ≤ x.val ∧ x.val < Y.idle + Y.ramp then Y.pinValue x s else 0 := by
  have h : (if Y.idle ≤ x.val ∧ x.val < Y.idle + Y.ramp then Y.pinValue x s else 0) =
      ∑ y : Fin Y.len, if y = x then
        (if Y.idle ≤ x.val ∧ x.val < Y.idle + Y.ramp then Y.pinValue x s else 0) else 0 := by
    rw [Finset.sum_ite_eq' Finset.univ x, ite_eq_left (Finset.mem_univ x)]
  rw [rampSum, rampSum, h, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hyx : y = x
  · subst hyx
    simp
  · have h1 : y.val ≠ x.val := fun h2 => hyx (Fin.ext h2)
    have h2 : y.val < x.val + 1 ↔ y.val < x.val := by omega
    simp only [h2, ite_eq_right hyx, add_zero]

/-- The pin value of a step is the same for all syndromes on the path. -/
lemma pinValue_pathSyndrome (y : Fin Y.len) (x : ℕ) :
    Y.pinValue y (pathSyndrome Y b s x) = Y.pinValue y s := by
  unfold ClockData.pinValue
  exact ite_congr (propext (pin_mem_pathSyndrome Y b s y rampSlot x)) (fun _ => rfl) fun _ => rfl

/-- The energy balance of the register. -/
theorem pathRegister_eq {x : ℕ} (hx : x ≤ Y.len) : pathRegister Y b s x =
    rampSum Y s x - Y.κ * (((pathSyndrome Y b s x).card : ℤ) - s.card) := by
  induction x with
  | zero => simp [pathRegister, rampSum_zero, pathSyndrome]
  | succ x ih =>
    have h1 := pathRegister_succ Y b s ⟨x, by omega⟩
    have h2 := rampSum_succ Y s ⟨x, by omega⟩
    have h3 := pathSyndrome_succ Y b s ⟨x, by omega⟩
    dsimp only at h1 h2 h3
    rw [h1, h2, h3, ih (by omega), ClockData.stepShift, pinValue_pathSyndrome]
    ring

/-- A pin supplies at most one unit of energy. -/
lemma pinValue_le_one (y : Fin Y.len) : Y.pinValue y s ≤ 1 := by
  unfold ClockData.pinValue
  split_ifs <;> norm_num

/-- The pins supply at most one unit of energy for each ramp step. -/
lemma rampSum_le {x : ℕ} (hx : x ≤ Y.len) :
    rampSum Y s x ≤ (min (x - Y.idle) Y.ramp : ℕ) := by
  induction x with
  | zero => simp [rampSum_zero]
  | succ x ih =>
    have h1 := rampSum_succ Y s ⟨x, by omega⟩
    have h2 := pinValue_le_one Y s ⟨x, by omega⟩
    have ih' := ih (by omega)
    dsimp only at h1
    rw [h1]
    split_ifs with h
    · have h3 : min (x + 1 - Y.idle) Y.ramp = min (x - Y.idle) Y.ramp + 1 := by omega
      rw [h3]
      push_cast at ih' ⊢
      linarith
    · have h3 : min (x - Y.idle) Y.ramp ≤ min (x + 1 - Y.idle) Y.ramp := by omega
      have h4 : ((min (x - Y.idle) Y.ramp : ℕ) : ℤ) ≤ (min (x + 1 - Y.idle) Y.ramp : ℕ) := by
        exact_mod_cast h3
      rw [add_zero]
      exact ih'.trans h4

/-- For a typical syndrome the pins supply enough energy. -/
lemma le_rampSum {s : Finset (Check k)} (hs : Y.Typical s) (x : ℕ) :
    ((min (x - Y.idle) Y.ramp : ℕ) : ℤ) - 2 * Y.κ ≤ 2 * rampSum Y s x := by
  have h := hs (min (x - Y.idle) Y.ramp) (min_le_right _ _)
  refine h.trans (le_of_eq ?_)
  rw [rampSum]
  congr 2
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- The register values on the path of a typical syndrome are allowed. -/
theorem allowed_pathRegister {s : Finset (Check k)} (hs : Y.Typical s) {x : ℕ} (hx : x ≤ Y.len) :
    Y.Allowed x (pathRegister Y b s x) := by
  have h1 := rampSum_le Y s hx
  have h2 := le_rampSum Y hs x
  have h3 := pathRegister_eq Y b s hx
  unfold ClockData.Allowed
  split_ifs with h4 h5
  · have h6 : pathSyndrome Y b s x = s := pathSyndrome_of_le Y b s (by omega)
    have h7 : rampSum Y s x = 0 := by
      rw [rampSum]
      refine Finset.sum_eq_zero fun y hy => ?_
      have := (Finset.mem_filter.1 hy).2
      omega
    rw [h3, h6, h7]
    ring
  · have h6 : pathSyndrome Y b s x = s := pathSyndrome_of_le Y b s h5
    have h7 : min (x - Y.idle) Y.ramp = x - Y.idle := by omega
    rw [h7, Nat.cast_sub (by omega)] at h1 h2
    rw [h3, h6, sub_self, mul_zero, sub_zero]
    exact ⟨h2, h1⟩
  · have h6 := abs_card_pathSyndrome_sub_le Y b s hx
    have h7 : min (x - Y.idle) Y.ramp = Y.ramp := by omega
    have h8 : ((min (x - (Y.idle + Y.ramp)) (qubitCount k) : ℕ) : ℤ) ≤ qubitCount k := by
      exact_mod_cast min_le_right _ _
    have h9 : |((pathSyndrome Y b s x).card : ℤ) - s.card| ≤ Y.h * qubitCount k :=
      h6.trans (mul_le_mul_of_nonneg_left h8 (Int.natCast_nonneg _))
    have h10 : (Y.κ : ℤ) * |((pathSyndrome Y b s x).card : ℤ) - s.card| ≤
        Y.κ * Y.h * qubitCount k := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h9 (Int.natCast_nonneg _)
    rw [← Nat.abs_cast Y.κ, ← abs_mul, abs_le, Nat.abs_cast] at h10
    rw [h7] at h1 h2
    rw [h3]
    constructor <;> linarith [h10.1, h10.2]

/-- The register values on the path are at most `bound`, so that they are determined by their
residues modulo `2 * bound + 1`. -/
lemma abs_pathRegister_le (hκ : Y.κ ≤ Y.ramp) {s : Finset (Check k)} (hs : Y.Typical s) {x : ℕ}
    (hx : x ≤ Y.len) : |pathRegister Y b s x| ≤ Y.bound := by
  have h := allowed_pathRegister Y b hs hx
  have h1 : (Y.κ : ℤ) ≤ Y.ramp := by exact_mod_cast hκ
  have h2 : (0 : ℤ) ≤ Y.κ * Y.h * qubitCount k := by positivity
  have h3 : (Y.bound : ℤ) = Y.ramp + Y.κ * Y.h * qubitCount k := by
    rw [ClockData.bound]
    push_cast
    ring
  have h4 : (0 : ℤ) ≤ Y.ramp := Int.natCast_nonneg _
  rw [h3, abs_le]
  unfold ClockData.Allowed at h
  split_ifs at h with h5 h6
  · rw [h]
    constructor <;> linarith
  · have h7 : (Y.idle : ℤ) < x := by exact_mod_cast not_le.1 h5
    have h8 : (x : ℤ) ≤ Y.idle + Y.ramp := by exact_mod_cast h6
    constructor <;> linarith [h.1, h.2]
  · constructor <;> linarith [h.1, h.2]

/-- On the path of a typical syndrome the energy of the bath is the value of the register. -/
theorem energy_path (hκ : Y.κ ≤ Y.ramp) {s : Finset (Check k)} (hs : Y.Typical s)
    (x : Fin (Y.len + 1)) :
    Y.energy (b, x, (pathRegister Y b s x.val : ZMod (2 * Y.bound + 1))) =
      (pathRegister Y b s x.val : ℝ) / Y.κ := by
  have hx : x.val ≤ Y.len := Nat.lt_succ_iff.1 x.isLt
  have h1 : ((pathRegister Y b s x.val : ZMod (2 * Y.bound + 1))).valMinAbs =
      pathRegister Y b s x.val := by
    rw [ZMod.valMinAbs_spec]
    have h2 := abs_le.1 (abs_pathRegister_le Y b hκ hs hx)
    refine ⟨rfl, ?_⟩
    rw [Set.mem_Ioc]
    push_cast
    constructor <;> linarith [h2.1, h2.2]
  unfold ClockData.energy
  dsimp only
  rw [h1, ite_eq_left (allowed_pathRegister Y b hs hx)]

/-! ## The operator on the spins -/

/-- The product of the Pauli operators of the first `x` steps. -/
def pathOp : ℕ → Matrix (Spins k) (Spins k) ℂ
  | 0 => 1
  | x + 1 => if h : x < Y.len then pauli (Y.stepChain ⟨x, h⟩ b) * pathOp x else pathOp x

/-- A step multiplies the operator on the spins by its Pauli operator. -/
lemma pathOp_succ (x : Fin Y.len) :
    pathOp Y b (x.val + 1) = pauli (Y.stepChain x b) * pathOp Y b x.val := by
  rw [pathOp, dite_eq_left x.isLt]

/-- The first `x` steps map the states with the syndrome `s` to states with the syndrome
`pathSyndrome x`. -/
theorem pathOp_mul_Psyn (x : ℕ) : pathOp Y b x * Psyn k (boolSyndrome s) =
    Psyn k (boolSyndrome (pathSyndrome Y b s x)) * pathOp Y b x := by
  induction x with
  | zero => rw [pathOp, pathSyndrome, one_mul, mul_one]
  | succ x ih =>
    rw [pathOp, pathSyndrome]
    split_ifs with h
    · rw [mul_assoc, ih, ← mul_assoc, pauli_mul_Psyn, mul_assoc]
    · exact ih

/-- The first `x` steps apply the parts of the branch operator that belong to them, up to a sign. -/
theorem exists_pathOp_mul_Psyn {x : ℕ} (hx : x ≤ Y.len) : ∃ θ : ℂ, (θ = 1 ∨ θ = -1) ∧
    pathOp Y b x * Psyn k (boolSyndrome s) =
      θ • (pauli (∑ y ∈ Finset.range x, workPart Y b y) * Psyn k (boolSyndrome s)) := by
  induction x with
  | zero =>
    exact ⟨1, Or.inl rfl, by rw [pathOp, Finset.sum_range_zero, pauli_zero, one_smul]⟩
  | succ x ih =>
    have hx' : x < Y.len := hx
    obtain ⟨θ, hθ, h1⟩ := ih hx'.le
    have h2 := pathOp_succ Y b ⟨x, hx'⟩
    dsimp only at h2
    rcases stepChain_cases Y b ⟨x, hx'⟩ with ⟨h3, h4⟩ | ⟨-, h4, -⟩
    · refine ⟨(if (Sum.inl (Y.site ⟨x, hx'⟩, markSlot) : Check k) ∈ pathSyndrome Y b s x
        then -1 else 1) * θ, ?_, ?_⟩
      · split_ifs <;> rcases hθ with rfl | rfl <;> simp
      · rw [Finset.sum_range_succ, h3, add_zero, mul_smul, ← h1, h2, h4, mul_assoc,
          pathOp_mul_Psyn, ← mul_assoc, pauli_pinChain_mul_Psyn (Y.site_free _), smul_mul_assoc]
    · obtain ⟨η, hη, h5⟩ := exists_pauli_add (workPart Y b x) (∑ y ∈ Finset.range x, workPart Y b y)
      refine ⟨θ * η, ?_, ?_⟩
      · rcases hθ with rfl | rfl <;> rcases hη with rfl | rfl <;> simp
      · have h6 : η * η = 1 := by rcases hη with rfl | rfl <;> norm_num
        rw [Finset.sum_range_succ, add_comm (∑ y ∈ Finset.range x, workPart Y b y), h5, h2, h4,
          mul_assoc, h1, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc θ, h6, mul_one,
          mul_assoc]

/-- In the first idle interval nothing has been applied. -/
theorem exists_pathOp_of_le {x : ℕ} (hx : x ≤ Y.idle) : ∃ θ : ℂ, (θ = 1 ∨ θ = -1) ∧
    pathOp Y b x * Psyn k (boolSyndrome s) = θ • Psyn k (boolSyndrome s) := by
  obtain ⟨θ, hθ, h⟩ := exists_pathOp_mul_Psyn Y b s (x := x) (by simp only [ClockData.len]; omega)
  refine ⟨θ, hθ, ?_⟩
  rw [h, Finset.sum_eq_zero fun y hy => workPart_eq_zero Y b fun h1 => ?_, pauli_zero, one_mul]
  have := Finset.mem_range.1 hy
  omega

/-! ## The branch operator -/

/-- Different qubits of the code have different slots. -/
lemma qubitSlot_injective (k : ℕ) : Function.Injective (qubitSlot k) :=
  (bdlQubitSiteSlot_injective k).comp (Equiv.injective _)

/-- A Pauli operator on the qubits of the code is the product of its parts on the single qubits. -/
lemma sum_slotPart {g : PauliChain k}
    (hg : ∀ p, (∀ j, p ≠ qubitSlot k j) → g.1 p = 0 ∧ g.2 p = 0) :
    ∑ j, slotPart g (qubitSlot k j) = g := by
  have h : ∀ p, (∑ j, (slotPart g (qubitSlot k j)).1 p = g.1 p) ∧
      ∑ j, (slotPart g (qubitSlot k j)).2 p = g.2 p := by
    intro p
    by_cases h : ∃ j, p = qubitSlot k j
    · obtain ⟨j, hj⟩ := h
      have h1 : ∀ j', j' ≠ j → p ≠ qubitSlot k j' := fun j' hj' h1 =>
        hj' (qubitSlot_injective k (h1.symm.trans hj))
      constructor
      · exact (Finset.sum_eq_single j (fun j' _ hj' => ite_eq_right (h1 j' hj'))
          fun h2 => absurd (Finset.mem_univ j) h2).trans
            ((ite_eq_left hj).trans (congrArg g.1 hj.symm))
      · exact (Finset.sum_eq_single j (fun j' _ hj' => ite_eq_right (h1 j' hj'))
          fun h2 => absurd (Finset.mem_univ j) h2).trans
            ((ite_eq_left hj).trans (congrArg g.2 hj.symm))
    · have h1 : ∀ j, p ≠ qubitSlot k j := fun j hj => h ⟨j, hj⟩
      rw [(hg p h1).1, (hg p h1).2]
      exact ⟨Finset.sum_eq_zero fun j _ => ite_eq_right (h1 j),
        Finset.sum_eq_zero fun j _ => ite_eq_right (h1 j)⟩
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    funext p
    rw [Finset.sum_apply]
    exact (h p).1
  · rw [Prod.snd_sum]
    funext p
    rw [Finset.sum_apply]
    exact (h p).2

/-- A chain on the qubits of the code vanishes on all other slots. -/
lemma bdlPushChain_eq_zero (e : BDLWeldedQubit k → ZMod 2)
    {p : BoxSlot3D (sideLength k) qCodeBDL} (hp : ∀ j, p ≠ qubitSlot k j) :
    bdlPushChain k e p = 0 := by
  refine bdlPushChain_eq_zero_of_not_mem_image k e p fun h => ?_
  obtain ⟨q, -, hq⟩ := Finset.mem_image.1 h
  exact hp (Fintype.equivFin (BDLWeldedQubit k) q)
    (hq.symm.trans (congrArg (bdlQubitSiteSlot k) (Equiv.symm_apply_apply _ q).symm))

/-- The branch operator is the product of its parts on the qubits. -/
lemma sum_slotPart_branchChain :
    ∑ j, slotPart (branchChain k b) (qubitSlot k j) = branchChain k b := by
  refine sum_slotPart fun p hp => ?_
  unfold branchChain logicalZ logicalX
  dsimp only
  constructor <;> split_ifs
  · exact bdlPushChain_eq_zero _ hp
  · rfl
  · exact bdlPushChain_eq_zero _ hp
  · rfl

/-- After the work steps the whole branch operator has been applied. -/
lemma sum_workPart {x : ℕ} (hx : Y.idle + Y.ramp + qubitCount k ≤ x) :
    ∑ y ∈ Finset.range x, workPart Y b y = branchChain k b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hx
  rw [Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_eq_zero fun y hy => workPart_eq_zero Y b fun h1 => ?_,
    Finset.sum_eq_zero (s := Finset.range c) fun y hy => workPart_eq_zero Y b fun h1 => ?_,
    zero_add, add_zero, ← sum_slotPart_branchChain b, Finset.sum_range]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.isLt
    rw [workPart, dite_eq_left ⟨by omega, by omega⟩]
    congr 2
    exact Fin.ext (by dsimp only; omega)
  · omega
  · have := Finset.mem_range.1 hy
    omega

/-- The branch operator is the Pauli operator of the branch chains. -/
lemma pauli_branchChain : pauli (branchChain k b) = branchOp k b := by
  have h1 : mat (k := k) 1 = 1 := by
    unfold mat
    exact map_one _
  obtain ⟨b₁, b₂⟩ := b
  unfold pauli branchChain branchOp Xbar Zbar logicalX logicalZ
  cases b₁ <;> cases b₂ <;> simp [weylPauliX_zero, weylPauliZ_zero, h1]

/-- In the second idle interval the branch operator has been applied. -/
theorem exists_pathOp_of_ge {x : ℕ} (hx : Y.idle + Y.ramp + qubitCount k ≤ x) (hx' : x ≤ Y.len) :
    ∃ θ : ℂ, (θ = 1 ∨ θ = -1) ∧ pathOp Y b x * Psyn k (boolSyndrome s) =
      θ • (branchOp k b * Psyn k (boolSyndrome s)) := by
  obtain ⟨θ, hθ, h⟩ := exists_pathOp_mul_Psyn Y b s hx'
  exact ⟨θ, hθ, by rw [h, sum_workPart Y b hx, pauli_branchChain]⟩

end SharedBath.ClockPath
