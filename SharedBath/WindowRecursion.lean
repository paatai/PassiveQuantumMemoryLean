import SharedBath.WindowBlock
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The recursion for windows of violated checks

Let `u = syn g`, `K = exp (-ε H)` with `ε = β / N` and `N = 2 ^ (p + 1)`, and let `z` be the
Schatten norm of `K` with exponent `N`, so that `z ^ N = Tr (exp (-β H))`. For a word
`Y₁ ⋯ Y_{N-m}` and `q ⊆ u` we bound the trace of `Y₁ ⋯ Y_{N-m} * K ^ m * D (u \ q)` by induction on
`m`. In each step a factor `K` either preserves the violated checks in `u \ q`, which costs the
energy of these checks, or is replaced by a term `V ℓ` that flips some of them, which costs a factor
`ε * J`.

The result is `window_of_compare`: if the reversal of the signs of `g` changes the partition
function by at most the factor `exp (a β |u|)`, then the window bound holds for `g`.
-/

noncomputable section

namespace SharedBath.Window

open scoped Matrix symmDiff Matrix.Norms.L2Operator Topology
open Filter

/-- The inequality between real numbers that closes the induction step. -/
theorem scalar_step {J κ a T d h U Q ε t η : ℝ} (hJ : 0 ≤ J) (hd : 0 ≤ d) (hh : 0 ≤ h)
    (ha : 0 ≤ a) (hκ : 0 < κ) (hκJ : 8 * J * d * Real.exp (2 * h * T) ≤ κ) (hU : 1 ≤ U)
    (hQ : 0 ≤ Q) (hε : 0 < ε) (ht : 0 ≤ t) (htT : t ≤ T) (h1 : Real.exp (ε * U) ≤ 2)
    (h2 : ε * κ * U ≤ 1 / 3) (hη : 0 ≤ η) (hηκ : η * (1 + 4 * Real.exp (2 * T * U)) ≤ κ / 4) :
    Real.exp (-t * ((1 - a - κ) * U - 2 * Q)) *
          ((1 + η * ε) * Real.exp (-ε * ((1 - a) * U - 2 * Q))) +
        d * U * (2 * (ε * J) * Real.exp (-t * ((1 - a - κ) * U - 2 * (Q + h)))) +
        2 * (η * ε) * Real.exp (-t * ((1 - a - κ) * U - 2 * U)) ≤
      Real.exp (-(t + ε) * ((1 - a - κ) * U - 2 * Q)) := by
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  set B := Real.exp (-(t + ε) * ((1 - a - κ) * U - 2 * Q)) with hB
  have hB0 : 0 < B := Real.exp_pos _
  set x := ε * κ * U with hx
  have hx0 : 0 ≤ x := by positivity
  have hxκ : ε * κ ≤ x := by
    rw [hx]
    exact le_mul_of_one_le_right (by positivity) hU
  have hsmall : Real.exp (ε * ((1 - a - κ) * U - 2 * Q)) ≤ 2 := by
    refine (Real.exp_le_exp.2 ?_).trans h1
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    nlinarith [mul_nonneg (add_nonneg ha hκ.le) hU0]
  have e1 : Real.exp (-t * ((1 - a - κ) * U - 2 * Q)) *
      ((1 + η * ε) * Real.exp (-ε * ((1 - a) * U - 2 * Q))) =
        B * ((1 + η * ε) * Real.exp (-x)) := by
    have : Real.exp (-t * ((1 - a - κ) * U - 2 * Q)) * Real.exp (-ε * ((1 - a) * U - 2 * Q)) =
        B * Real.exp (-x) := by
      rw [hB, ← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [hx]
      ring
    linear_combination (1 + η * ε) * this
  have e2 : Real.exp (-t * ((1 - a - κ) * U - 2 * (Q + h))) ≤ B * (2 * Real.exp (2 * h * T)) := by
    have : Real.exp (-t * ((1 - a - κ) * U - 2 * (Q + h))) =
        B * (Real.exp (ε * ((1 - a - κ) * U - 2 * Q)) * Real.exp (2 * h * t)) := by
      rw [hB, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ hB0.le
    refine mul_le_mul hsmall ?_ (Real.exp_pos _).le two_pos.le
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htT (by positivity))
  have e3 : Real.exp (-t * ((1 - a - κ) * U - 2 * U)) ≤ B * (2 * Real.exp (2 * T * U)) := by
    have : Real.exp (-t * ((1 - a - κ) * U - 2 * U)) =
        B * (Real.exp (ε * ((1 - a - κ) * U - 2 * Q)) * Real.exp (t * (2 * U - 2 * Q))) := by
      rw [hB, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ hB0.le
    refine mul_le_mul hsmall ?_ (Real.exp_pos _).le two_pos.le
    refine Real.exp_le_exp.2 ?_
    have h3 : t * (2 * U - 2 * Q) ≤ t * (2 * U) := mul_le_mul_of_nonneg_left (by linarith) ht
    have h4 : t * (2 * U) ≤ T * (2 * U) := mul_le_mul_of_nonneg_right htT (by positivity)
    linarith
  have e4 : Real.exp (-x) ≤ 1 - 3 / 4 * x := by
    have h3 := Real.add_one_le_exp x
    have h4 : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h5 : (1 - 3 / 4 * x) * (x + 1) ≥ 1 := by nlinarith
    have h6 : 0 < Real.exp (-x) := Real.exp_pos _
    have h7 : Real.exp (-x) * (x + 1) ≤ 1 := (mul_le_mul_of_nonneg_left h3 h6.le).trans_eq h4
    have h8 : Real.exp (-x) * (x + 1) ≤ (1 - 3 / 4 * x) * (x + 1) := h7.trans h5
    exact le_of_mul_le_mul_right h8 (by linarith)
  have e5 : (1 + η * ε) * Real.exp (-x) ≤ 1 - 3 / 4 * x + η * ε := by
    have h3 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h4 : 0 ≤ η * ε := by positivity
    nlinarith
  have e6 : d * U * (2 * (ε * J) * (2 * Real.exp (2 * h * T))) ≤ x / 2 := by
    have : d * U * (2 * (ε * J) * (2 * Real.exp (2 * h * T))) =
        (8 * J * d * Real.exp (2 * h * T)) * (ε * U / 2) := by ring
    rw [this]
    refine (mul_le_mul_of_nonneg_right hκJ (by positivity)).trans_eq ?_
    rw [hx]
    ring
  have e7 : η * ε + 2 * (η * ε) * (2 * Real.exp (2 * T * U)) ≤ x / 4 := by
    have : η * ε + 2 * (η * ε) * (2 * Real.exp (2 * T * U)) =
        η * (1 + 4 * Real.exp (2 * T * U)) * ε := by ring
    rw [this]
    refine (mul_le_mul_of_nonneg_right hηκ hε.le).trans ?_
    linarith
  calc Real.exp (-t * ((1 - a - κ) * U - 2 * Q)) *
          ((1 + η * ε) * Real.exp (-ε * ((1 - a) * U - 2 * Q))) +
        d * U * (2 * (ε * J) * Real.exp (-t * ((1 - a - κ) * U - 2 * (Q + h)))) +
        2 * (η * ε) * Real.exp (-t * ((1 - a - κ) * U - 2 * U))
      ≤ B * ((1 + η * ε) * Real.exp (-x)) +
        d * U * (2 * (ε * J) * (B * (2 * Real.exp (2 * h * T)))) +
        2 * (η * ε) * (B * (2 * Real.exp (2 * T * U))) := by
        rw [e1]
        refine add_le_add (add_le_add le_rfl ?_) ?_
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 (by positivity))
            (by positivity)
        · exact mul_le_mul_of_nonneg_left e3 (by positivity)
    _ = B * ((1 + η * ε) * Real.exp (-x) +
          d * U * (2 * (ε * J) * (2 * Real.exp (2 * h * T))) +
          2 * (η * ε) * (2 * Real.exp (2 * T * U))) := by ring
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left (by linarith) hB0.le
    _ = B := mul_one B

variable {n I Λ Γ : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I] [Fintype Λ]

/-- Splitting of `K * D v` into the diagonal block, the terms that flip a check of `v`, and a small
remainder. -/
theorem mul_D_decomposition (M : SyndromeModel n I Λ Γ) (K : Matrix n n ℂ) (ε : ℂ)
    (u q : Finset I) :
    K * M.D (u \ q) = M.D (u \ q) * (M.D (u \ q) * K * M.D (u \ q)) +
      ∑ ℓ with ¬ Disjoint (M.mask ℓ) (u \ q), M.D (u \ (q ∪ M.mask ℓ ∩ u)) *
        (-ε • ((1 - M.D (u \ q)) * M.V ℓ * M.D (u \ q))) +
      M.D (u \ u) * ((1 - M.D (u \ q)) * (K - 1 + ε • M.H) * M.D (u \ q)) := by
  have h1 : ∀ ℓ, u \ (q ∪ M.mask ℓ ∩ u) = (u \ q) \ M.mask ℓ := fun ℓ => by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  have h2 : ∑ ℓ with ¬ Disjoint (M.mask ℓ) (u \ q), M.D (u \ (q ∪ M.mask ℓ ∩ u)) *
      (-ε • ((1 - M.D (u \ q)) * M.V ℓ * M.D (u \ q))) =
        -ε • ((1 - M.D (u \ q)) * M.H * M.D (u \ q)) := by
    rw [one_sub_D_mul_H_mul_D, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [h1, mul_smul_comm]
  have h3 : (1 - M.D (u \ q)) * (K - 1 + ε • M.H) * M.D (u \ q) =
      (1 - M.D (u \ q)) * K * M.D (u \ q) + ε • ((1 - M.D (u \ q)) * M.H * M.D (u \ q)) := by
    rw [mul_add, mul_sub, mul_one, add_mul, sub_mul, one_sub_D_mul_D, sub_zero, mul_smul_comm,
      smul_mul_assoc]
  rw [h2, h3, Finset.sdiff_self, D_empty, one_mul, ← mul_assoc, ← mul_assoc, D_mul_D]
  have h4 : (1 - M.D (u \ q)) * K * M.D (u \ q) =
      K * M.D (u \ q) - M.D (u \ q) * K * M.D (u \ q) := by
    rw [sub_mul, one_mul, sub_mul]
  rw [h4, neg_smul]
  abel

omit [Fintype I] in
/-- The number of terms that flip a check of `v` is at most `d * |v|`. -/
theorem card_filter_not_disjoint_le {mask : Λ → Finset I} {d : ℕ}
    (hdeg : ∀ j, (Finset.univ.filter fun ℓ => j ∈ mask ℓ).card ≤ d) (v : Finset I) :
    (Finset.univ.filter fun ℓ => ¬ Disjoint (mask ℓ) v).card ≤ d * v.card := by
  classical
  have h : (Finset.univ.filter fun ℓ => ¬ Disjoint (mask ℓ) v) ⊆
      v.biUnion fun j => Finset.univ.filter fun ℓ => j ∈ mask ℓ := fun ℓ hℓ => by
    obtain ⟨j, h1, h2⟩ := Finset.not_disjoint_iff.1 (Finset.mem_filter.1 hℓ).2
    exact Finset.mem_biUnion.2 ⟨j, h2, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩⟩
  refine (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans ?_)
  rw [mul_comm]
  exact Finset.sum_le_card_nsmul _ _ _ fun j _ => hdeg j

theorem trace_word_cycle (A X D : Matrix n n ℂ) (L : List (Matrix n n ℂ)) :
    (L.prod * A * (D * X)).trace = ((X :: L).prod * A * D).trace := by
  rw [← mul_assoc, Matrix.trace_mul_comm, List.prod_cons]
  simp only [mul_assoc]

/-- The bound for words that end with a power of the heat kernel and a projection. -/
theorem norm_trace_word_le (M : SyndromeModel n I Λ Γ) {J a κ T ε η : ℝ} {d h : ℕ} (hJ : 0 ≤ J)
    (ha : 0 < a) (hκ : 0 < κ) (hV : ∀ ℓ, ‖M.V ℓ‖ ≤ J) (hmask : ∀ ℓ, (M.mask ℓ).card ≤ h)
    (hdeg : ∀ j, (Finset.univ.filter fun ℓ => j ∈ M.mask ℓ).card ≤ d)
    (hκJ : 8 * J * d * Real.exp (2 * h * T) ≤ κ) {u : Finset I} (hu : u.Nonempty) (p : ℕ)
    (K : Matrix n n ℂ) (hε : 0 < ε) (h1 : Real.exp (ε * u.card) ≤ 2)
    (h2 : ε * κ * u.card ≤ 1 / 3) (hη : 0 ≤ η)
    (hηκ : η * (1 + 4 * Real.exp (2 * T * u.card)) ≤ κ / 4)
    (hdiag : ∀ q, q ⊆ u → schatten p (M.D (u \ q) * K * M.D (u \ q)) ≤
      schatten p K * ((1 + η * ε) * Real.exp (-ε * ((1 - a) * u.card - 2 * q.card))))
    (hone : schatten p (1 : Matrix n n ℂ) ≤ 2 * schatten p K)
    (hlin : ‖K - 1 + (ε : ℂ) • M.H‖ ≤ η * ε) (m : ℕ) (hm : m * ε ≤ T) :
    ∀ q, q ⊆ u → ∀ L : List (Matrix n n ℂ), L.length + m = 2 ^ (p + 1) →
      ‖(L.prod * K ^ m * M.D (u \ q)).trace‖ ≤ (L.map (schatten p)).prod *
        (schatten p K ^ m * Real.exp (-(m * ε) * ((1 - a - κ) * u.card - 2 * q.card))) := by
  induction m with
  | zero =>
    intro q _ L hL
    simpa using norm_trace_prod_mul_le p (norm_D_le M (u \ q)) L (by simpa using hL)
  | succ m ih =>
    intro q hq L hL
    have hm' : (m : ℝ) * ε ≤ T := by
      push_cast at hm
      linarith
    specialize ih hm'
    set z := schatten p K with hz
    have hz0 : 0 ≤ z := schatten_nonneg p K
    set b : Finset I → ℝ := fun q' =>
      Real.exp (-(m * ε) * ((1 - a - κ) * u.card - 2 * q'.card)) with hb
    set W := (L.map (schatten p)).prod with hW
    have hW0 : 0 ≤ W := prod_schatten_nonneg p L
    have hzm : 0 ≤ z ^ m := pow_nonneg hz0 m
    have key : ∀ q', q' ⊆ u → ∀ X : Matrix n n ℂ, ∀ x : ℝ, schatten p X ≤ z * x →
        ‖(L.prod * K ^ m * (M.D (u \ q') * X)).trace‖ ≤ W * z ^ (m + 1) * (b q' * x) := by
      intro q' hq' X x hX
      rw [trace_word_cycle]
      refine (ih q' hq' (X :: L) (by simp only [List.length_cons]; omega)).trans ?_
      rw [List.map_cons, List.prod_cons]
      have h3 : 0 ≤ W * (z ^ m * b q') := mul_nonneg hW0 (mul_nonneg hzm (Real.exp_pos _).le)
      calc schatten p X * W * (z ^ m * b q') = schatten p X * (W * (z ^ m * b q')) := by ring
        _ ≤ z * x * (W * (z ^ m * b q')) := mul_le_mul_of_nonneg_right hX h3
        _ = _ := by ring
    have hoff : ∀ ℓ, schatten p (-(ε : ℂ) • ((1 - M.D (u \ q)) * M.V ℓ * M.D (u \ q))) ≤
        z * (2 * (ε * J)) := by
      intro ℓ
      refine (schatten_le_norm p _).trans ?_
      have h3 : ‖-(ε : ℂ) • ((1 - M.D (u \ q)) * M.V ℓ * M.D (u \ q))‖ ≤ ε * J := by
        rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hε.le]
        refine mul_le_mul_of_nonneg_left ?_ hε.le
        refine (norm_mul_le _ _).trans ?_
        refine (mul_le_of_le_one_right (norm_nonneg _) (norm_D_le M _)).trans ?_
        refine (norm_mul_le _ _).trans ?_
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_one_sub_D_le M _)).trans (hV ℓ)
      calc _ ≤ ε * J * (2 * z) := mul_le_mul h3 hone (schatten_nonneg _ _) (by positivity)
        _ = _ := by ring
    have hrem : schatten p ((1 - M.D (u \ q)) * (K - 1 + (ε : ℂ) • M.H) * M.D (u \ q)) ≤
        z * (2 * (η * ε)) := by
      refine (schatten_le_norm p _).trans ?_
      have h3 : ‖(1 - M.D (u \ q)) * (K - 1 + (ε : ℂ) • M.H) * M.D (u \ q)‖ ≤ η * ε := by
        refine (norm_mul_le _ _).trans ?_
        refine (mul_le_of_le_one_right (norm_nonneg _) (norm_D_le M _)).trans ?_
        refine (norm_mul_le _ _).trans ?_
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_one_sub_D_le M _)).trans hlin
      calc _ ≤ η * ε * (2 * z) := mul_le_mul h3 hone (schatten_nonneg _ _) (by positivity)
        _ = _ := by ring
    set F := Finset.univ.filter fun ℓ => ¬ Disjoint (M.mask ℓ) (u \ q) with hF
    have hFcard : (F.card : ℝ) ≤ d * u.card := by
      have h3 := card_filter_not_disjoint_le hdeg (u \ q)
      have h4 : (u \ q).card ≤ u.card := Finset.card_le_card Finset.sdiff_subset
      exact_mod_cast h3.trans (Nat.mul_le_mul_left d h4)
    set β' := Real.exp (-(m * ε) * ((1 - a - κ) * u.card - 2 * (q.card + h))) with hβ'
    have hsum : ∀ ℓ ∈ F, ‖(L.prod * K ^ m * (M.D (u \ (q ∪ M.mask ℓ ∩ u)) *
        (-(ε : ℂ) • ((1 - M.D (u \ q)) * M.V ℓ * M.D (u \ q))))).trace‖ ≤
          W * z ^ (m + 1) * (2 * (ε * J) * β') := by
      intro ℓ _
      refine (key _ (Finset.union_subset hq Finset.inter_subset_right) _ _ (hoff ℓ)).trans ?_
      have h3 : b (q ∪ M.mask ℓ ∩ u) ≤ β' := by
        refine Real.exp_le_exp.2 ?_
        have h4 : (q ∪ M.mask ℓ ∩ u).card ≤ q.card + h :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left
            ((Finset.card_le_card Finset.inter_subset_left).trans (hmask ℓ)) _)
        have h5 : ((q ∪ M.mask ℓ ∩ u).card : ℝ) ≤ q.card + h := by exact_mod_cast h4
        have h6 : 0 ≤ (m : ℝ) * ε := by positivity
        nlinarith
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hW0 (pow_nonneg hz0 _))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have hstep := scalar_step (J := J) (κ := κ) (a := a) (T := T) (d := d) (h := h)
      (U := u.card) (Q := q.card) (ε := ε) (t := m * ε) (η := η) hJ (Nat.cast_nonneg d)
      (Nat.cast_nonneg h) ha.le hκ hκJ (by exact_mod_cast hu.card_pos) (Nat.cast_nonneg _) hε
      (by positivity) hm' h1 h2 hη hηκ
    rw [pow_succ, ← mul_assoc, mul_assoc, mul_D_decomposition M K ε u q, mul_add, mul_add,
      Finset.mul_sum, Matrix.trace_add, Matrix.trace_add, Matrix.trace_sum]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add (key q hq _ _ (hdiag q hq))
      ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ hsum))))
      (key u subset_rfl _ _ hrem)).trans ?_
    have hWz : 0 ≤ W * z ^ (m + 1) := mul_nonneg hW0 (pow_nonneg hz0 _)
    have hcard : (F.card : ℝ) * (2 * (ε * J) * β') ≤ d * u.card * (2 * (ε * J) * β') :=
      mul_le_mul_of_nonneg_right hFcard (by positivity)
    rw [nsmul_eq_mul]
    calc W * z ^ (m + 1) * (b q * ((1 + η * ε) * Real.exp (-ε * ((1 - a) * u.card - 2 * q.card)))) +
          F.card * (W * z ^ (m + 1) * (2 * (ε * J) * β')) +
          W * z ^ (m + 1) * (b u * (2 * (η * ε)))
        = W * z ^ (m + 1) *
          (b q * ((1 + η * ε) * Real.exp (-ε * ((1 - a) * u.card - 2 * q.card))) +
            F.card * (2 * (ε * J) * β') + 2 * (η * ε) * b u) := by ring
      _ ≤ W * z ^ (m + 1) *
          Real.exp (-(m * ε + ε) * ((1 - a - κ) * u.card - 2 * q.card)) := by
          refine mul_le_mul_of_nonneg_left ?_ hWz
          refine le_trans ?_ hstep
          exact add_le_add (add_le_add le_rfl hcard) le_rfl
      _ = _ := by
          push_cast
          ring_nf

/-- The partition function. -/
def partition (M : SyndromeModel n I Λ Γ) (β : ℝ) : ℝ :=
  (NormedSpace.exp (-(β : ℂ) • M.H)).trace.re

theorem isHermitian_neg_smul_H (M : SyndromeModel n I Λ Γ) (β : ℝ) :
    (-(β : ℂ) • M.H).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (H_isHermitian M).eq, Complex.star_def,
    map_neg, Complex.conj_ofReal]

theorem partition_pos [Nonempty n] (M : SyndromeModel n I Λ Γ) (β : ℝ) : 0 < partition M β :=
  trace_exp_re_pos (isHermitian_neg_smul_H M β)

omit [Fintype n] [DecidableEq n] in
theorem nsmul_div (X : Matrix n n ℂ) (β : ℝ) (p : ℕ) :
    (2 ^ (p + 1) : ℕ) • (-((β / 2 ^ (p + 1) : ℝ) : ℂ) • X) = -(β : ℂ) • X := by
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  push_cast
  field_simp

/-- The partition function is the power `2 ^ (p + 1)` of the norm of the heat kernel at
`β / 2 ^ (p + 1)`. -/
theorem schatten_heat_pow (M : SyndromeModel n I Λ Γ) (β : ℝ) (p : ℕ) :
    schatten p (NormedSpace.exp (-((β / 2 ^ (p + 1) : ℝ) : ℂ) • M.H)) ^ 2 ^ (p + 1) =
      partition M β := by
  rw [schatten_exp_pow p (isHermitian_neg_smul_H M _), nsmul_div]
  rfl

/-- If the reversal of the signs of `g` changes the partition function by at most the factor
`exp (a * β * |syn g|)`, then the window bound holds for `g`. -/
theorem window_of_compare [Nonempty n] (M : SyndromeModel n I Λ Γ) {J a κ T β : ℝ} {d h : ℕ}
    (hJ : 0 ≤ J) (ha : 0 < a) (hκ : 0 < κ) (hT : 0 < T) (hTβ : T ≤ β) (hV : ∀ ℓ, ‖M.V ℓ‖ ≤ J)
    (hmask : ∀ ℓ, (M.mask ℓ).card ≤ h)
    (hdeg : ∀ j, (Finset.univ.filter fun ℓ => j ∈ M.mask ℓ).card ≤ d)
    (hκJ : 8 * J * d * Real.exp (2 * h * T) ≤ κ) (g : Γ)
    (hcomp : partition (scale M (M.sgn g)) β ≤ Real.exp (a * β * (M.syn g).card) * partition M β)
    (q : Finset I) (hq : q ⊆ M.syn g) :
    (Matrix.trace (NormedSpace.exp (-(β : ℂ) • M.H) * M.D (M.syn g \ q))).re ≤
      Real.exp (-T * ((1 - a - κ) * (M.syn g).card - 2 * q.card)) * partition M β := by
  rcases (M.syn g).eq_empty_or_nonempty with hu | hu
  · rw [hu] at hq ⊢
    obtain rfl := Finset.subset_empty.1 hq
    simp [D_empty, partition]
  have hβ : 0 < β := hT.trans_le hTβ
  set u := M.syn g with hudef
  set η := κ / (4 * (1 + 4 * Real.exp (2 * T * u.card))) with hηdef
  have hden : 0 < 1 + 4 * Real.exp (2 * T * u.card) := by positivity
  have hη : 0 < η := by positivity
  have hηκ : η * (1 + 4 * Real.exp (2 * T * u.card)) ≤ κ / 4 := by
    rw [hηdef]
    refine le_of_eq ?_
    field_simp
  set E : ℕ → ℝ := fun p => β / 2 ^ (p + 1) with hE
  have hpow : Tendsto (fun p : ℕ => (2 : ℝ) ^ (p + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
  have hEpos : ∀ p, 0 < E p := fun p => by positivity
  have hE0 : Tendsto E atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hpow.const_div_atTop β, Eventually.of_forall hEpos⟩
  have hE0' : Tendsto E atTop (𝓝 0) := hE0.mono_right nhdsWithin_le_nhds
  have c1 : ∀ᶠ p in atTop, Real.exp (E p * u.card) ≤ 2 := by
    have h1 : Tendsto (fun p => Real.exp (E p * u.card)) atTop (𝓝 (Real.exp (0 * u.card))) :=
      (Real.continuous_exp.tendsto _).comp (hE0'.mul_const _)
    rw [zero_mul, Real.exp_zero] at h1
    exact (h1.eventually (gt_mem_nhds one_lt_two)).mono fun p hp => le_of_lt hp
  have c2 : ∀ᶠ p in atTop, E p * κ * u.card ≤ 1 / 3 := by
    have h1 : Tendsto (fun p => E p * κ * u.card) atTop (𝓝 (0 * κ * u.card)) :=
      (hE0'.mul_const _).mul_const _
    rw [zero_mul, zero_mul] at h1
    exact (h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))).mono fun p hp => le_of_lt hp
  have c3 : ∀ᶠ p in atTop, ‖corr M g (E p)‖ ≤ 1 + η * E p :=
    hE0.eventually (eventually_norm_corr_le M g hη)
  have c4 : ∀ᶠ p in atTop,
      ‖NormedSpace.exp (-(E p : ℂ) • M.H) - 1 + (E p : ℂ) • M.H‖ ≤ η * E p := by
    have h1 := hE0.eventually (eventually_norm_sub_le (hasDerivAt_exp_neg_smul M.H) hη)
    refine h1.mono fun p hp => ?_
    simpa only [neg_zero, zero_smul, NormedSpace.exp_zero, smul_neg, sub_neg_eq_add] using hp
  have c5 : ∀ᶠ p : ℕ in atTop, schatten p (1 : Matrix n n ℂ) ≤
      2 * schatten p (NormedSpace.exp (-(E p : ℂ) • M.H)) := by
    have h1 : Tendsto (fun p : ℕ => (2 : ℝ) ^ 2 ^ (p + 1) * partition M β) atTop atTop := by
      refine Tendsto.atTop_mul_const (partition_pos M β) ?_
      refine (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp ?_
      exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
    filter_upwards [h1.eventually_ge_atTop (Fintype.card n : ℝ)] with p hp
    refine le_of_pow_le_pow_left₀ (pow_ne_zero (p + 1) two_ne_zero)
      (mul_nonneg two_pos.le (schatten_nonneg _ _)) ?_
    rw [schatten_one_pow, mul_pow, schatten_heat_pow M β p]
    exact hp
  have hdiag : ∀ p, ‖corr M g (E p)‖ ≤ 1 + η * E p → ∀ q, q ⊆ u →
      schatten p (M.D (u \ q) * NormedSpace.exp (-(E p : ℂ) • M.H) * M.D (u \ q)) ≤
        schatten p (NormedSpace.exp (-(E p : ℂ) • M.H)) *
          ((1 + η * E p) * Real.exp (-E p * ((1 - a) * u.card - 2 * q.card))) := by
    intro p hp q _
    refine (schatten_diag_le M p g q (hEpos p).le).trans ?_
    have h1 : schatten p (NormedSpace.exp (-(E p : ℂ) • (scale M (M.sgn g)).H)) ≤
        Real.exp (a * E p * u.card) * schatten p (NormedSpace.exp (-(E p : ℂ) • M.H)) := by
      refine le_of_pow_le_pow_left₀ (pow_ne_zero (p + 1) two_ne_zero)
        (mul_nonneg (Real.exp_pos _).le (schatten_nonneg _ _)) ?_
      rw [mul_pow, schatten_heat_pow (scale M (M.sgn g)) β p, schatten_heat_pow M β p,
        ← Real.exp_nat_mul]
      refine hcomp.trans_eq ?_
      congr 2
      rw [hE]
      push_cast
      field_simp
    have h2 : Real.exp (-E p * ((1 - a) * u.card - 2 * q.card)) =
        Real.exp (-E p * (u.card - 2 * q.card)) * Real.exp (a * E p * u.card) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h2]
    calc Real.exp (-E p * (u.card - 2 * q.card)) * ‖corr M g (E p)‖ *
          schatten p (NormedSpace.exp (-(E p : ℂ) • (scale M (M.sgn g)).H))
        ≤ Real.exp (-E p * (u.card - 2 * q.card)) * (1 + η * E p) *
          (Real.exp (a * E p * u.card) * schatten p (NormedSpace.exp (-(E p : ℂ) • M.H))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le) h1
            (schatten_nonneg _ _) (mul_nonneg (Real.exp_pos _).le ?_)
          exact (norm_nonneg _).trans hp
      _ = _ := by ring
  set m : ℕ → ℕ := fun p => ⌊T * (2 ^ (p + 1) / β)⌋₊ with hm
  have hmE : ∀ p, (m p : ℝ) * E p = m p / (2 ^ (p + 1) / β) := fun p => by
    rw [hE]
    field_simp
  have hmT : ∀ p, (m p : ℝ) * E p ≤ T := fun p => by
    rw [hmE, div_le_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  have hmN : ∀ p, m p ≤ 2 ^ (p + 1) := fun p => by
    refine Nat.floor_le_of_le ?_
    push_cast
    rw [← mul_div_assoc, div_le_iff₀ hβ, mul_comm]
    exact mul_le_mul_of_nonneg_left hTβ (by positivity)
  have hlim : Tendsto (fun p => (m p : ℝ) * E p) atTop (𝓝 T) := by
    simp only [hmE]
    exact (tendsto_nat_floor_mul_div_atTop hT.le).comp (hpow.atTop_div_const hβ)
  have hbound : ∀ᶠ p in atTop,
      (Matrix.trace (NormedSpace.exp (-(β : ℂ) • M.H) * M.D (u \ q))).re ≤
        Real.exp (-(m p * E p) * ((1 - a - κ) * u.card - 2 * q.card)) * partition M β := by
    filter_upwards [c1, c2, c3, c4, c5] with p h1 h2 h3 h4 h5
    set K := NormedSpace.exp (-(E p : ℂ) • M.H) with hK
    have h6 := norm_trace_word_le M hJ ha hκ hV hmask hdeg hκJ hu p K (hEpos p) h1 h2 hη.le hηκ
      (hdiag p h3) h5 h4 (m p) (hmT p) q hq (List.replicate (2 ^ (p + 1) - m p) K)
      (by rw [List.length_replicate, Nat.sub_add_cancel (hmN p)])
    rw [List.prod_replicate, List.map_replicate, List.prod_replicate, ← pow_add,
      Nat.sub_add_cancel (hmN p), ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hmN p), hK,
      schatten_heat_pow M β p, ← Matrix.exp_nsmul, nsmul_div] at h6
    rw [mul_comm]
    exact (Complex.re_le_norm _).trans h6
  refine ge_of_tendsto ?_ hbound
  refine Tendsto.mul_const _ ((Real.continuous_exp.tendsto _).comp ?_)
  exact (hlim.neg).mul_const _

end SharedBath.Window
