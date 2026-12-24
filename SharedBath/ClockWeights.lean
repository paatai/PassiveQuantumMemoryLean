import SharedBath.ClockPins
import SharedBath.Gibbs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The weights of atypical syndromes and of the other states of the bath

This file proves two estimates on thermal weights for the bath in `ClockModel.lean`.

* `ClockData.sum_atypical_le`: in the Gibbs state of the memory, a syndrome is not typical with
  probability at most `e^{-βκ/2}`. The Pauli matrices `X` on the slots of a set `U` of pins map the
  space with a syndrome `s ⊇ U` onto the space with the syndrome `s \ U`. Hence all pins in `U` are
  violated with probability at most `e^{-β |U|}`. If a syndrome is not typical, then there is a
  number `j ≥ 1` such that the pins of more than `j / 4 + κ / 2` of the first `j` ramp steps are
  violated. There are at most `2 ^ j` possible sets of such steps, and the sum over `j` is a
  geometric series.
* `ClockData.sum_weight_le`: a bound for the Gibbs weight of the states of the bath that are not
  initial states. A register value that is not allowed has the energy `dim B`. Behind the ramp the
  energy is at least `3 (n + κ) - 1`, where `n` is the number of qubits of the code. In the ramp the
  weights are bounded by a geometric series in the register and a geometric series in the clock.

The estimates are first proved for general matrices and index types. Only the last steps are about
the memory.
-/

noncomputable section

namespace SharedBath

open scoped Matrix symmDiff ComplexOrder Matrix.Norms.L2Operator

namespace ClockWeights

/-! ## The probability of a syndrome in a Gibbs state -/

/-- If `A` acts on the range of `P` as the number `c`, then `exp A` acts there as `exp c`. -/
theorem exp_mul_of_mul_eq_smul {n : Type} [Fintype n] [DecidableEq n] {A P : Matrix n n ℂ} {c : ℂ}
    (h : A * P = c • P) : NormedSpace.exp A * P = Complex.exp c • P := by
  let : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h1 : SemiconjBy P (algebraMap ℂ (Matrix n n ℂ) c) A := by
    rw [SemiconjBy, h, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  have h2 := h1.exp_right
  rw [← NormedSpace.algebraMap_exp_comm, SemiconjBy, Algebra.algebraMap_eq_smul_one,
    mul_smul_comm, mul_one, ← Complex.exp_eq_exp_ℂ] at h2
  exact h2.symm

variable {n I : Type} [Fintype n] [DecidableEq n] [Fintype I]

/-- The energy `H` is the number of violated checks: the matrices `P s`, for the finite sets `s` of
checks, form a resolution of the identity, and `H` acts on the range of `P s` as the number of
elements of `s`. -/
structure CountsViolations (H : Matrix n n ℂ) (P : Finset I → Matrix n n ℂ) : Prop where
  isHermitian : H.IsHermitian
  posSemidef : ∀ s, (P s).PosSemidef
  mul_eq : ∀ s, H * P s = (s.card : ℂ) • P s
  sum_eq_one : ∑ s, P s = 1

/-- The probability of the syndrome `s` in the Gibbs state of `H`. -/
def prob (H : Matrix n n ℂ) (P : Finset I → Matrix n n ℂ) (β : ℝ) (s : Finset I) : ℝ :=
  (Matrix.trace (gibbs H (ENNReal.ofReal β) * P s)).re

variable {H : Matrix n n ℂ} {P : Finset I → Matrix n n ℂ}

/-- The probability of the syndrome `s` is `e^{-β |s|} Tr P_s / Z`. -/
theorem prob_eq (hP : CountsViolations H P) {β : ℝ} (hβ : 0 ≤ β) (s : Finset I) :
    prob H P β s = Real.exp (-(β * s.card)) * ((P s).trace.re /
      (gibbsWeight H (ENNReal.ofReal β)).trace.re) := by
  have h1 : -(β : ℂ) • H * P s = ((-(β * s.card) : ℝ) : ℂ) • P s := by
    rw [smul_mul_assoc, hP.mul_eq, smul_smul]
    push_cast
    ring_nf
  have h2 : (gibbsWeight H (ENNReal.ofReal β)).trace =
      ((gibbsWeight H (ENNReal.ofReal β)).trace.re : ℂ) := by
    rw [Gibbs.trace_gibbsWeight hP.isHermitian, Complex.ofReal_re]
  have h3 : gibbsWeight H (ENNReal.ofReal β) * P s =
      ((Real.exp (-(β * s.card)) : ℝ) : ℂ) • P s := by
    rw [gibbsWeight, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hβ,
      exp_mul_of_mul_eq_smul h1, Complex.ofReal_exp]
  rw [prob, gibbs, smul_mul_assoc, h3, h2, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  simp only [Complex.ofReal_re]
  ring

theorem prob_nonneg (hP : CountsViolations H P) {β : ℝ} (hβ : 0 ≤ β) (s : Finset I) :
    0 ≤ prob H P β s := by
  rw [prob_eq hP hβ]
  refine mul_nonneg (Real.exp_pos _).le (div_nonneg ?_ ?_)
  · exact (Complex.nonneg_iff.1 (hP.posSemidef s).trace_nonneg).1
  · rw [Gibbs.trace_gibbsWeight hP.isHermitian, Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ => Gibbs.weight_nonneg _ _ i

/-- The probabilities of the syndromes add up to one. -/
theorem sum_prob [Nonempty n] (hP : CountsViolations H P) (β : ℝ) : ∑ s, prob H P β s = 1 := by
  simp only [prob]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, hP.sum_eq_one, mul_one,
    trace_gibbs hP.isHermitian, Complex.one_re]

variable [DecidableEq I]

/-- If the spaces with the syndromes `s` and `s ∆ U` always have the same dimension, then a syndrome
that contains `U` is less probable by the factor `e^{-β |U|}` than the same syndrome without `U`. -/
theorem prob_eq_mul_prob_sdiff (hP : CountsViolations H P) {β : ℝ} (hβ : 0 ≤ β) {U : Finset I}
    (hU : ∀ s, (P (s ∆ U)).trace = (P s).trace) {s : Finset I} (hs : U ⊆ s) :
    prob H P β s = Real.exp (-(β * U.card)) * prob H P β (s \ U) := by
  have h1 : s ∆ U = s \ U := by
    rw [symmDiff_def, Finset.sup_eq_union, Finset.sdiff_eq_empty_iff_subset.2 hs,
      Finset.union_empty]
  have h2 : ((s \ U).card : ℝ) = s.card - U.card := by
    rw [Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs)]
  rw [prob_eq hP hβ, prob_eq hP hβ, ← h1, hU, h1, h2, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- All checks in `U` are violated with probability at most `e^{-β |U|}`. -/
theorem sum_prob_superset_le [Nonempty n] (hP : CountsViolations H P) {β : ℝ} (hβ : 0 ≤ β)
    {U : Finset I} (hU : ∀ s, (P (s ∆ U)).trace = (P s).trace) :
    ∑ s with U ⊆ s, prob H P β s ≤ Real.exp (-(β * U.card)) := by
  have h1 : ∑ s with U ⊆ s, prob H P β s = Real.exp (-(β * U.card)) *
      ∑ s with U ⊆ s, prob H P β (s \ U) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s hs =>
      prob_eq_mul_prob_sdiff hP hβ hU (Finset.mem_filter.1 hs).2
  have h2 : ∑ s with U ⊆ s, prob H P β (s \ U) ≤ 1 := by
    rw [← sum_prob hP β, ← Finset.sum_image (f := prob H P β) (g := fun s => s \ U)]
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun s _ _ => prob_nonneg hP hβ s
    · intro s hs t ht hst
      have hs' := (Finset.mem_filter.1 hs).2
      have ht' := (Finset.mem_filter.1 ht).2
      rw [← Finset.sdiff_union_of_subset hs', ← Finset.sdiff_union_of_subset ht']
      exact congrArg (· ∪ U) hst
  rw [h1]
  exact mul_le_of_le_one_right (Real.exp_pos _).le h2

/-- Let `pin x` be different checks that can be flipped one by one. All checks `pin x` with `x ∈ A`
are violated with probability at most `e^{-β |A|}`. -/
theorem sum_prob_pins_le [Nonempty n] (hP : CountsViolations H P) {β : ℝ} (hβ : 0 ≤ β) {X : Type}
    {pin : X → I} (hpin : Function.Injective pin)
    (hflip : ∀ x s, (P (s ∆ {pin x})).trace = (P s).trace) (A : Finset X)
    [DecidablePred fun s : Finset I => ∀ x ∈ A, pin x ∈ s] :
    ∑ s with ∀ x ∈ A, pin x ∈ s, prob H P β s ≤ Real.exp (-(β * A.card)) := by
  classical
  have hU : ∀ (A : Finset X) (s : Finset I), (P (s ∆ A.image pin)).trace = (P s).trace := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact fun s => by rw [Finset.image_empty, ← Finset.bot_eq_empty, symmDiff_bot]
    | insert x A hx ih =>
      intro s
      have h1 : pin x ∉ A.image pin := fun h => by
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 h
        exact hx (hpin hyx ▸ hy)
      have h2 : (insert x A).image pin = A.image pin ∆ {pin x} := by
        rw [Finset.image_insert, Finset.insert_eq, Finset.union_comm]
        exact (Disjoint.symmDiff_eq_sup (Finset.disjoint_singleton_right.2 h1)).symm
      rw [h2, ← symmDiff_assoc, hflip, ih]
  have h := sum_prob_superset_le hP hβ (hU A)
  rw [Finset.card_image_of_injective A hpin] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr (Finset.filter_congr fun s _ => ?_) fun _ _ => rfl
  exact Finset.image_subset_iff.symm

/-! ## The union bound -/

/-- The union bound for a nonnegative weight. -/
theorem sum_le_sum_of_exists {α ι : Type} [Fintype α] (S : Finset α) (T : Finset ι)
    (E : ι → α → Prop) [∀ i, DecidablePred (E i)] {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    (h : ∀ a ∈ S, ∃ i ∈ T, E i a) : ∑ a ∈ S, f a ≤ ∑ i ∈ T, ∑ a with E i a, f a := by
  have h0 : ∀ a i, 0 ≤ if E i a then f a else 0 := fun a i => by
    split_ifs
    exacts [hf a, le_rfl]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun a ha => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ S) fun a _ _ => Finset.sum_nonneg fun i _ => h0 a i)
  obtain ⟨i, hi, hia⟩ := h a ha
  have h1 : f a = if E i a then f a else 0 := (ite_eq_left hia).symm
  exact h1.le.trans (Finset.single_le_sum (f := fun i => if E i a then f a else 0)
    (fun i _ => h0 a i) hi)

/-- The first `j` steps after the clock position `idle`. -/
def steps (len idle j : ℕ) : Finset (Fin len) :=
  Finset.univ.filter fun x => idle ≤ x.val ∧ x.val < idle + j

theorem card_steps {len idle j : ℕ} (h : idle + j ≤ len) : (steps len idle j).card = j := by
  have h1 : (steps len idle j).map Fin.valEmbedding = Finset.Ico idle (idle + j) := by
    ext y
    simp only [steps, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun hy => ⟨⟨y, by omega⟩, hy, rfl⟩⟩
  rw [← Finset.card_map Fin.valEmbedding, h1, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- A sum of signs is the number of terms minus twice the number of negative terms. -/
theorem sum_sign {X : Type} (A : Finset X) (p : X → Prop) [DecidablePred p] :
    ∑ x ∈ A, (if p x then (-1 : ℤ) else 1) = A.card - 2 * (A.filter p).card := by
  have h : ∀ x, (if p x then (-1 : ℤ) else 1) = 1 - 2 * (if p x then 1 else 0) := fun x => by
    split_ifs <;> norm_num
  simp only [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp

/-- The sum of `e^{-β |A|}` over the subsets `A` of `J` with more than `|J| / 4 + κ / 2`
elements. -/
theorem sum_powerset_le {β : ℝ} (hβ : 750 ≤ β) {X : Type} (J : Finset X) (κ : ℕ) :
    ∑ A ∈ J.powerset with J.card + 2 * κ < 4 * A.card, Real.exp (-(β * A.card)) ≤
      if J.card = 0 then 0 else Real.exp (-(β * κ / 2)) * (1 / 2) ^ J.card := by
  split_ifs with hJ
  · refine le_of_eq (Finset.sum_eq_zero fun A hA => ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hA
    have h3 := Finset.card_le_card (Finset.mem_powerset.1 h1)
    omega
  · have h1 : ∀ A ∈ J.powerset.filter fun A => J.card + 2 * κ < 4 * A.card,
        Real.exp (-(β * A.card)) ≤ Real.exp (-(β * κ / 2)) * Real.exp (-(β / 4)) ^ J.card := by
      intro A hA
      have h2 : ((J.card + 2 * κ : ℕ) : ℝ) < ((4 * A.card : ℕ) : ℝ) :=
        Nat.cast_lt.2 (Finset.mem_filter.1 hA).2
      push_cast at h2
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith
    have h3 : Real.exp (-(β / 4)) ≤ 1 / 4 := by
      have h4 := Real.add_one_le_exp (β / 4)
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith)
    calc _ ≤ ∑ A ∈ J.powerset with J.card + 2 * κ < 4 * A.card,
          Real.exp (-(β * κ / 2)) * Real.exp (-(β / 4)) ^ J.card := Finset.sum_le_sum h1
      _ ≤ ∑ A ∈ J.powerset, Real.exp (-(β * κ / 2)) * Real.exp (-(β / 4)) ^ J.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity
      _ = Real.exp (-(β * κ / 2)) * (2 * Real.exp (-(β / 4))) ^ J.card := by
          rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_pow]
          push_cast
          ring
      _ ≤ Real.exp (-(β * κ / 2)) * (1 / 2) ^ J.card := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _)
            (Real.exp_pos _).le
          linarith

/-- Let `pin x`, for the steps `x`, be different checks that can be flipped one by one. A syndrome
for which the pins supply too little energy in the first `j` steps after `idle`, for some
`j ≤ ramp`, has a small probability. -/
theorem sum_trace_le_of_pins [Nonempty n] (hP : CountsViolations H P) {len idle ramp κ : ℕ}
    (hlen : idle + ramp ≤ len) {pin : Fin len → I} (hpin : Function.Injective pin)
    (hflip : ∀ x s, (P (s ∆ {pin x})).trace = (P s).trace) {β : ℝ} (hβ : 750 ≤ β)
    (S : Finset (Finset I))
    (hS : ∀ s ∈ S, ∃ j ≤ ramp, 2 * ∑ x ∈ steps len idle j, (if pin x ∈ s then (-1 : ℤ) else 1) <
      j - 2 * κ) :
    ∑ s ∈ S, (Matrix.trace (gibbs H (ENNReal.ofReal β) * P s)).re ≤
      Real.exp (-(β * κ / 2)) := by
  have hβ0 : 0 ≤ β := by linarith
  let T : Finset (Σ _ : ℕ, Finset (Fin len)) := (Finset.range (ramp + 1)).sigma fun j =>
    (steps len idle j).powerset.filter fun A => (steps len idle j).card + 2 * κ < 4 * A.card
  have h1 : ∀ s ∈ S, ∃ i ∈ T, ∀ x ∈ i.2, pin x ∈ s := by
    intro s hs
    obtain ⟨j, hj, h⟩ := hS s hs
    refine ⟨⟨j, (steps len idle j).filter fun x => pin x ∈ s⟩, ?_, fun x hx =>
      (Finset.mem_filter.1 hx).2⟩
    refine Finset.mem_sigma.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hj),
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_⟩⟩
    rw [sum_sign, card_steps (by omega)] at h
    dsimp only
    rw [card_steps (by omega)]
    omega
  refine (sum_le_sum_of_exists S T (fun i s => ∀ x ∈ i.2, pin x ∈ s)
    (prob_nonneg hP hβ0) h1).trans ?_
  refine (Finset.sum_le_sum fun i _ => sum_prob_pins_le hP hβ0 hpin hflip i.2).trans ?_
  rw [Finset.sum_sigma]
  refine (Finset.sum_le_sum fun j _ => sum_powerset_le hβ (steps len idle j) κ).trans ?_
  have h2 : ∀ j ∈ Finset.range (ramp + 1), (if (steps len idle j).card = 0 then 0 else
      Real.exp (-(β * κ / 2)) * (1 / 2) ^ (steps len idle j).card) =
      if j = 0 then 0 else Real.exp (-(β * κ / 2)) * (1 / 2) ^ j := fun j hj => by
    rw [card_steps (by have := Finset.mem_range.1 hj; omega)]
  rw [Finset.sum_congr rfl h2, Finset.sum_range_succ']
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, ite_true, add_zero, pow_succ]
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h3 := sum_geometric_two_le ramp
  refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
  linarith

/-! ## The syndromes of the memory -/

variable {k : ℕ}

theorem Psyn_posSemidef (s : Finset (Check k)) : (Psyn k (boolSyndrome s)).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (Psyn k (boolSyndrome s))
  rwa [(Psyn_isHermitian k _).eq, Psyn_mul_Psyn, ite_eq_left rfl] at h

theorem filter_boolSyndrome (s : Finset (Check k)) :
    (Finset.univ.filter fun j => boolSyndrome s j = true) = s :=
  Finset.ext fun _ => Finset.mem_filter.trans
    ⟨fun h => of_decide_eq_true h.2, fun h => ⟨Finset.mem_univ _, decide_eq_true h⟩⟩

/-- The energy of the memory is the number of violated checks. -/
theorem countsViolations (k : ℕ) :
    CountsViolations (H0 k) fun s : Finset (Check k) => Psyn k (boolSyndrome s) where
  isHermitian := isSelfAdjoint_sum _ fun j _ => Q_isHermitian k j
  posSemidef := Psyn_posSemidef
  mul_eq s := by rw [H0_mul_Psyn, filter_boolSyndrome]
  sum_eq_one := (CouplingChecks.sum_finset_eq fun σ => Psyn k σ).trans (sum_Psyn k)

/-- A Pauli operator maps the space with the syndrome `s` onto the space with the syndrome
`s ∆ flipSet k g`, so the two spaces have the same dimension. -/
theorem trace_Psyn_symmDiff (g : PauliChain k) (s : Finset (Check k)) :
    (Psyn k (boolSyndrome (s ∆ flipSet k g))).trace = (Psyn k (boolSyndrome s)).trace := by
  have h : Psyn k (boolSyndrome (s ∆ flipSet k g)) =
      pauli g * Psyn k (boolSyndrome s) * (pauli g)ᴴ := by
    rw [pauli_mul_Psyn, Matrix.mul_assoc, pauli_mul_conjTranspose_self, Matrix.mul_one]
  rw [h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, pauli_conjTranspose_mul_self, Matrix.one_mul]

/-- The pin of the spin that supplies the energy in the step `x`, if this is a ramp step. -/
def pin (Y : ClockData k) (x : Fin Y.len) : Check k := Sum.inl (Y.site x, rampSlot)

theorem pin_injective (Y : ClockData k) : Function.Injective (pin Y) := fun _ _ h =>
  Y.site_injective (Prod.ext_iff.1 (Sum.inl.inj h)).1

/-- The Pauli matrix `X` on the slot of a pin flips this pin and no other check. Hence the flip of
a pin does not change the dimension of the space with a given syndrome. -/
theorem trace_Psyn_symmDiff_pin (Y : ClockData k) (x : Fin Y.len) (s : Finset (Check k)) :
    (Psyn k (boolSyndrome (s ∆ {pin Y x}))).trace = (Psyn k (boolSyndrome s)).trace := by
  have h := trace_Psyn_symmDiff (0, singleSlotChain (Y.site x) rampSlot) s
  rwa [flipSet_singleSlotChain (Y.site_free x) rampSlot] at h

/-- If a syndrome is not typical, then the pins supply too little energy in the first `j` ramp
steps, for some `j`. -/
theorem exists_of_not_typical (Y : ClockData k) {s : Finset (Check k)} (hs : ¬ Y.Typical s) :
    ∃ j ≤ Y.ramp, 2 * ∑ x ∈ steps Y.len Y.idle j, (if pin Y x ∈ s then (-1 : ℤ) else 1) <
      j - 2 * Y.κ := by
  unfold ClockData.Typical at hs
  push Not at hs
  exact hs

/-- A set of syndromes that are not typical has a small probability. -/
theorem sum_trace_le_of_not_typical (Y : ClockData k) {β : ℝ} (hβ : 750 ≤ β)
    (S : Finset (Finset (Check k))) (hS : ∀ s ∈ S, ¬ Y.Typical s) :
    ∑ s ∈ S, (Matrix.trace (gibbs (H0 k) (ENNReal.ofReal β) * Psyn k (boolSyndrome s))).re ≤
      Real.exp (-(β * Y.κ / 2)) := by
  have hne : Nonempty (Spins k) := ⟨fun _ _ => false⟩
  have hlen : Y.idle + Y.ramp ≤ Y.len := by
    unfold ClockData.len
    omega
  exact sum_trace_le_of_pins (countsViolations k) hlen (pin_injective Y)
    (trace_Psyn_symmDiff_pin Y) hβ S fun s hs => exists_of_not_typical Y (hS s hs)

/-! ## The weights of the states of the bath -/

/-- A sum of exponentials `e^{-t m}` over distinct integers `m ≥ c`. -/
theorem sum_exp_le {α : Type} (S : Finset α) {f : α → ℤ} (hf : Function.Injective f) {c : ℤ}
    (hc : ∀ a ∈ S, c ≤ f a) {t : ℝ} (ht : 0 < t) :
    ∑ a ∈ S, Real.exp (-(t * f a)) ≤ Real.exp (-(t * c)) * (1 - Real.exp (-t))⁻¹ := by
  have h0 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)
  have h1 : ∀ a ∈ S, Real.exp (-(t * f a)) =
      Real.exp (-(t * c)) * Real.exp (-t) ^ (f a - c).toNat := by
    intro a ha
    have h2 : ((f a - c).toNat : ℤ) = f a - c := Int.toNat_of_nonneg (sub_nonneg.2 (hc a ha))
    have h3 : ((f a - c).toNat : ℝ) = f a - c := by exact_mod_cast h2
    rw [← Real.exp_nat_mul, ← Real.exp_add, h3]
    congr 1
    ring
  have h4 : Set.InjOn (fun a => (f a - c).toNat) S := by
    intro a ha b hb hab
    have ha' := hc a ha
    have hb' := hc b hb
    dsimp only at hab
    exact hf (by omega)
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← tsum_geometric_of_lt_one (Real.exp_pos _).le h0,
    ← Finset.sum_image (f := fun i => Real.exp (-t) ^ i) h4]
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le h0).sum_le_tsum _
    fun i _ => pow_nonneg (Real.exp_pos _).le i

/-- The geometric series `e^{-t} + e^{-2t} + ⋯` is at most `1 / t`. -/
theorem exp_neg_mul_inv_le {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) * (1 - Real.exp (-t))⁻¹ ≤ t⁻¹ := by
  have h0 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)
  have h1 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (Real.exp_pos (-t)).le
  rw [← div_eq_mul_inv, div_le_iff₀ (sub_pos.2 h0), ← div_eq_inv_mul, le_div_iff₀ ht]
  linarith

/-- The geometric series `1 + e^{-t} + e^{-2t} + ⋯` is at most `1 + 1 / t`. -/
theorem one_sub_exp_neg_inv_le {t : ℝ} (ht : 0 < t) : (1 - Real.exp (-t))⁻¹ ≤ 1 + t⁻¹ := by
  have h0 : 0 < 1 - Real.exp (-t) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht))
  have h1 := exp_neg_mul_inv_le ht
  have h2 : (1 - Real.exp (-t))⁻¹ = 1 + Real.exp (-t) * (1 - Real.exp (-t))⁻¹ := by
    field_simp
    ring
  linarith

/-- The sum over the register values that are allowed after `j` ramp steps. -/
theorem sum_register_le {bound κ : ℕ} (hκ : 0 < κ) {β : ℝ} (hβ : 0 < β) (j : ℤ) :
    ∑ e : ZMod (2 * bound + 1), (if j - 2 * κ ≤ 2 * e.valMinAbs then
      Real.exp (-(β * (e.valMinAbs / κ))) else 0) ≤
    Real.exp β * (1 - Real.exp (-(β / κ)))⁻¹ * Real.exp (-(β / (2 * κ) * j)) := by
  have hκ' : (0 : ℝ) < κ := Nat.cast_pos.2 hκ
  have ht : 0 < β / κ := div_pos hβ hκ'
  have h1 : ∑ e : ZMod (2 * bound + 1) with j - 2 * κ ≤ 2 * e.valMinAbs,
      Real.exp (-(β / κ * e.valMinAbs)) ≤
      Real.exp (-(β / κ * ((j + 1) / 2 - κ : ℤ))) * (1 - Real.exp (-(β / κ)))⁻¹ :=
    sum_exp_le _ ZMod.injective_valMinAbs (fun e he => by
      have := (Finset.mem_filter.1 he).2
      omega) ht
  have h2 : ∀ e : ZMod (2 * bound + 1), β * (e.valMinAbs / κ) = β / κ * e.valMinAbs :=
    fun e => by ring
  have h3 : (j : ℝ) - 2 * κ ≤ 2 * ((j + 1) / 2 - κ : ℤ) := by
    have h4 : j - 2 * κ ≤ 2 * ((j + 1) / 2 - κ : ℤ) := by omega
    exact_mod_cast h4
  have h5 : Real.exp (-(β / κ * ((j + 1) / 2 - κ : ℤ))) ≤
      Real.exp β * Real.exp (-(β / (2 * κ) * j)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h6 := mul_le_mul_of_nonneg_left h3 (half_pos ht).le
    have h7 : β / κ / 2 * ((j : ℝ) - 2 * κ) = β / (2 * κ) * j - β := by
      field_simp
    rw [h7] at h6
    linarith
  simp only [h2]
  rw [← Finset.sum_filter]
  refine h1.trans ?_
  have h8 : 0 ≤ (1 - Real.exp (-(β / κ)))⁻¹ :=
    inv_nonneg.2 (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 ht.le)))
  refine (mul_le_mul_of_nonneg_right h5 h8).trans (le_of_eq ?_)
  ring

/-- The sum over the clock positions after `idle`. -/
theorem sum_clock_le (len idle : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ x : Fin (len + 1), (if idle < x.val then Real.exp (-(t * ((x.val : ℤ) - idle : ℤ))) else 0) ≤
      t⁻¹ := by
  rw [← Finset.sum_filter]
  have h1 : Function.Injective fun x : Fin (len + 1) => (x.val : ℤ) - idle := by
    intro x y hxy
    dsimp only at hxy
    exact Fin.ext (by omega)
  refine (sum_exp_le _ h1 (c := 1) (fun x hx => ?_) ht).trans ?_
  · have := (Finset.mem_filter.1 hx).2
    omega
  · rw [Int.cast_one, mul_one]
    exact exp_neg_mul_inv_le ht

/-- The product of the bounds for the two geometric series, summed over the four branches. -/
theorem ramp_factor_le {κ : ℕ} (hκ : 0 < κ) {β : ℝ} (hβ : 750 ≤ β) :
    4 * (Real.exp β * (1 - Real.exp (-(β / κ)))⁻¹ * (β / (2 * κ))⁻¹) ≤
      8 * Real.exp β * κ ^ 2 := by
  have hκ' : (1 : ℝ) ≤ κ := Nat.one_le_cast.2 hκ
  have hβ0 : 0 < β := by linarith
  have h1 := one_sub_exp_neg_inv_le (div_pos hβ0 (zero_lt_one.trans_le hκ'))
  have h2 : (β / κ)⁻¹ ≤ κ / 2 := by
    rw [inv_div, div_le_div_iff₀ hβ0 two_pos]
    nlinarith
  have h3 : (β / (2 * κ))⁻¹ = 2 * (β / κ)⁻¹ := by
    field_simp
  have h4 : 0 ≤ (β / κ)⁻¹ := by positivity
  have h5 : (1 - Real.exp (-(β / κ)))⁻¹ * (β / κ)⁻¹ ≤ (2 * κ) * (κ / 2) :=
    mul_le_mul (by linarith) h2 h4 (by linarith)
  rw [h3]
  have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos β).le
  linarith

/-- The weight of the states of the bath in the ramp. The sum runs over all clock positions after
`idle`, since the upper end of the ramp is not needed for the bound. -/
theorem sum_ramp_le (len idle bound : ℕ) {κ : ℕ} (hκ : 0 < κ) {β : ℝ} (hβ : 750 ≤ β) :
    ∑ y : (Bool × Bool) × Fin (len + 1) × ZMod (2 * bound + 1),
      (if idle < y.2.1.val ∧ (y.2.1.val - idle : ℤ) - 2 * κ ≤ 2 * y.2.2.valMinAbs then
        Real.exp (-(β * (y.2.2.valMinAbs / κ))) else 0) ≤ 8 * Real.exp β * κ ^ 2 := by
  have hβ0 : 0 < β := by linarith
  have hκ' : (0 : ℝ) < κ := Nat.cast_pos.2 hκ
  have ht : 0 < β / (2 * κ) := by positivity
  have hr : 0 ≤ (1 - Real.exp (-(β / κ)))⁻¹ :=
    inv_nonneg.2 (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))))
  have h1 : ∀ x : Fin (len + 1), ∑ e : ZMod (2 * bound + 1),
      (if idle < x.val ∧ (x.val - idle : ℤ) - 2 * κ ≤ 2 * e.valMinAbs then
        Real.exp (-(β * (e.valMinAbs / κ))) else 0) ≤
      Real.exp β * (1 - Real.exp (-(β / κ)))⁻¹ *
        (if idle < x.val then Real.exp (-(β / (2 * κ) * ((x.val : ℤ) - idle : ℤ))) else 0) := by
    intro x
    by_cases hx : idle < x.val
    · simp only [hx, true_and, ite_true]
      exact sum_register_le hκ hβ0 _
    · simp only [hx, false_and, ite_false, Finset.sum_const_zero, mul_zero, le_refl]
  have h2 : ∑ z : Fin (len + 1) × ZMod (2 * bound + 1),
      (if idle < z.1.val ∧ (z.1.val - idle : ℤ) - 2 * κ ≤ 2 * z.2.valMinAbs then
        Real.exp (-(β * (z.2.valMinAbs / κ))) else 0) ≤
      Real.exp β * (1 - Real.exp (-(β / κ)))⁻¹ * (β / (2 * κ))⁻¹ := by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_clock_le len idle ht)
      (mul_nonneg (Real.exp_pos β).le hr)
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun _ _ => h2).trans (le_trans (le_of_eq ?_) (ramp_factor_le hκ hβ))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  norm_num

/-- A lower bound for the energy of an allowed register value after the ramp. -/
theorem work_energy_le {κ h n ramp : ℕ} {e : ℤ} (hκ : 0 < κ) (hh : 0 < h)
    (hr : ramp = 8 * h * (n + κ) * κ) (he : (ramp : ℤ) - 2 * κ - 2 * (κ * h * n) ≤ 2 * e) :
    3 * ((n : ℝ) + κ) - 1 ≤ e / κ := by
  have hκ' : (0 : ℝ) < κ := Nat.cast_pos.2 hκ
  have hh' : (1 : ℝ) ≤ h := Nat.one_le_cast.2 hh
  have he' : (ramp : ℝ) - 2 * κ - 2 * (κ * h * n) ≤ 2 * e := by exact_mod_cast he
  have hn : (n : ℝ) ≤ h * n := le_mul_of_one_le_left (Nat.cast_nonneg n) hh'
  have hk : (κ : ℝ) ≤ h * κ := le_mul_of_one_le_left hκ'.le hh'
  rw [hr] at he'
  push_cast at he'
  rw [le_div_iff₀ hκ']
  have h1 : (κ : ℝ) * (3 * (n + κ)) ≤ κ * (4 * (h * (n + κ)) - h * n) :=
    mul_le_mul_of_nonneg_left (by linarith) hκ'.le
  linarith

/-- The weight of a state of the bath that is not an initial state is bounded by the weight in the
ramp, the weight after the ramp, or the weight of a register value that is not allowed. -/
theorem exp_energy_le (Y : ClockData k) {β : ℝ} (hβ : 0 ≤ β)
    (hr : Y.ramp = 8 * Y.h * (qubitCount k + Y.κ) * Y.κ) {y : Y.Bath}
    (hy : y ∉ Set.range Y.initial) :
    Real.exp (-(β * Y.energy y)) ≤
      (if Y.idle < y.2.1.val ∧ (y.2.1.val - Y.idle : ℤ) - 2 * Y.κ ≤ 2 * y.2.2.valMinAbs then
        Real.exp (-(β * (y.2.2.valMinAbs / Y.κ))) else 0) +
      (Real.exp (-(β * (3 * (qubitCount k + Y.κ) - 1))) +
        Real.exp (-(β * Fintype.card Y.Bath))) := by
  have h0 : 0 ≤ if Y.idle < y.2.1.val ∧ (y.2.1.val - Y.idle : ℤ) - 2 * Y.κ ≤
      2 * y.2.2.valMinAbs then Real.exp (-(β * (y.2.2.valMinAbs / Y.κ))) else 0 := by
    split_ifs
    exacts [(Real.exp_pos _).le, le_rfl]
  have h1 := (Real.exp_pos (-(β * (3 * (qubitCount k + Y.κ) - 1)))).le
  have h2 := (Real.exp_pos (-(β * Fintype.card Y.Bath))).le
  by_cases ha : Y.Allowed y.2.1 y.2.2.valMinAbs
  · have hE : Y.energy y = y.2.2.valMinAbs / Y.κ := ite_eq_left ha
    unfold ClockData.Allowed at ha
    split_ifs at ha with hx hx'
    · refine absurd ⟨(y.1, ⟨y.2.1.val, Nat.lt_succ_of_le hx⟩), ?_⟩ hy
      have h3 : y.2.2 = 0 := (ZMod.valMinAbs_eq_zero _).1 ha
      exact Prod.ext rfl (Prod.ext rfl h3.symm)
    · rw [hE, ite_eq_left ⟨not_le.1 hx, ha.1⟩]
      linarith
    · have h3 := work_energy_le Y.κ_pos Y.h_pos hr ha.1
      have h4 : Real.exp (-(β * Y.energy y)) ≤
          Real.exp (-(β * (3 * (qubitCount k + Y.κ) - 1))) := by
        rw [hE]
        exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h3 hβ))
      linarith
  · rw [ClockData.energy, ite_eq_right ha]
    linarith

end ClockWeights

open ClockWeights

/-- Atypical syndromes have a small probability in the Gibbs state of the memory. -/
theorem ClockData.sum_atypical_le {k : ℕ} (Y : ClockData k) {β : ℝ} (hβ : 750 ≤ β) :
    open Classical in
    ∑ s with ¬ Y.Typical s, (Matrix.trace (gibbs (H0 k) (ENNReal.ofReal β) *
      Psyn k (boolSyndrome s))).re ≤ Real.exp (-(β * Y.κ / 2)) := by
  classical
  exact sum_trace_le_of_not_typical Y hβ _ fun s hs => (Finset.mem_filter.1 hs).2

/-- The weight of the states of the bath that are not initial states. -/
theorem ClockData.sum_weight_le {k : ℕ} (Y : ClockData k) {β : ℝ} (hβ : 750 ≤ β)
    (hr : Y.ramp = 8 * Y.h * (qubitCount k + Y.κ) * Y.κ) :
    open Classical in
    ∑ y with y ∉ Set.range Y.initial, Real.exp (-(β * Y.energy y)) ≤
      8 * Real.exp β * Y.κ ^ 2 + Fintype.card Y.Bath *
        (Real.exp (-(β * (3 * (qubitCount k + Y.κ) - 1))) +
          Real.exp (-(β * Fintype.card Y.Bath))) := by
  classical
  have hβ0 : 0 ≤ β := by linarith
  refine (Finset.sum_le_sum fun y hy =>
    exp_energy_le Y hβ0 hr (Finset.mem_filter.1 hy).2).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ => ?_).trans ?_
  · refine add_nonneg ?_ (add_pos (Real.exp_pos _) (Real.exp_pos _)).le
    split_ifs
    exacts [(Real.exp_pos _).le, le_rfl]
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact add_le_add_left (sum_ramp_le Y.len Y.idle Y.bound Y.κ_pos hβ) _

end SharedBath
