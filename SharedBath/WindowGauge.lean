import SharedBath.WindowRecursion

/-!
# From window bounds to the comparison of partition functions

Let `g` have a nonempty flip set and let `σ` be the sign function on syndromes provided by the
gauge bound. Conjugation of `H` with the sign operator `∑ s, σ s • P s` reproduces the signs of `g`
in all terms `V ℓ`, up to the terms `V ℓ * P s` with `σ (s ∆ mask ℓ) * σ s ≠ sgn g ℓ`. If the Gibbs
weight of the model with the signs of `g` satisfies the window bounds, then the total probability of
the exceptional terms is at most `Cstar * |syn g|`, and the Peierls–Bogoliubov inequality bounds the
partition function of this model by the original one (`partition_scale_le`).
-/

noncomputable section

namespace SharedBath.Window

open scoped Matrix symmDiff Matrix.Norms.L2Operator

variable {n I Λ Γ : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]

/-- A term that is compressed to the range of a projection `Q` is estimated by the weight of `Q`. -/
theorem norm_trace_exp_mul_le {X Q : Matrix n n ℂ} (hX : X.IsHermitian) (hQ : Q.IsHermitian)
    (hQ2 : Q * Q = Q) (V : Matrix n n ℂ) :
    ‖(NormedSpace.exp X * (Q * V * Q)).trace‖ ≤ ‖V‖ * (NormedSpace.exp X * Q).trace.re := by
  set R := NormedSpace.exp ((1 / 2 : ℝ) • X) with hR
  have hR1 : R.IsHermitian := by
    refine Matrix.IsHermitian.exp ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hX.eq, star_trivial]
  have hR2 : NormedSpace.exp X = R * R := by
    rw [hR, ← sq, ← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  have h1 : (NormedSpace.exp X * (Q * V * Q)).trace = (R * Q * V * (R * Q)ᴴ).trace := by
    rw [hR2, Matrix.conjTranspose_mul, hQ.eq, hR1.eq, mul_assoc R R, Matrix.trace_mul_comm]
    simp only [mul_assoc]
  have h2 : (NormedSpace.exp X * Q).trace.re = schatten 0 (R * Q) ^ 2 := by
    rw [schatten, Real.sq_sqrt (trace_conjTranspose_mul_self_re_nonneg _), hR2,
      Matrix.conjTranspose_mul, hQ.eq, hR1.eq]
    congr 1
    conv_lhs => rw [← hQ2, ← mul_assoc, Matrix.trace_mul_comm]
    simp only [mul_assoc]
  rw [h1, h2]
  refine (norm_trace_mul_le _ _).trans ?_
  rw [schatten_conjTranspose]
  have h3 := schatten_mul_le_right 0 (R * Q) V
  have h4 := schatten_nonneg 0 (R * Q)
  nlinarith

variable [Fintype Λ]

/-- The Gibbs weight of the syndrome `s`. -/
def weight (M : SyndromeModel n I Λ Γ) (β : ℝ) (s : Finset I) : ℝ :=
  (NormedSpace.exp (-(β : ℂ) • M.H) * M.P s).trace.re / partition M β

theorem sum_weight (M : SyndromeModel n I Λ Γ) (β : ℝ) (S : Finset (Finset I)) :
    ∑ s ∈ S, weight M β s =
      (NormedSpace.exp (-(β : ℂ) • M.H) * ∑ s ∈ S, M.P s).trace.re / partition M β := by
  simp only [weight, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]

/-- The Gibbs weight is admissible if all window bounds hold. -/
theorem admissible_weight [Nonempty n] (M : SyndromeModel n I Λ Γ) {T θ β : ℝ}
    (hwin : ∀ g q, q ⊆ M.syn g →
      (Matrix.trace (NormedSpace.exp (-(β : ℂ) • M.H) * M.D (M.syn g \ q))).re ≤
        Real.exp (-T * (θ * (M.syn g).card - 2 * q.card)) * partition M β) :
    Admissible M.syn T θ (weight M β) where
  nonneg s := by
    refine div_nonneg ?_ (partition_pos M β).le
    have h := norm_trace_exp_mul_le (isHermitian_neg_smul_H M β) (M.P_hermitian s)
      (by rw [M.P_mul, ite_eq_left rfl]) (M.P s)
    have h1 : ‖M.P s‖ * (NormedSpace.exp (-(β : ℂ) • M.H) * M.P s).trace.re ≥ 0 :=
      (norm_nonneg _).trans h
    rcases (norm_nonneg (M.P s)).eq_or_lt with h2 | h2
    · rw [norm_eq_zero.1 h2.symm]
      simp
    · exact nonneg_of_mul_nonneg_right h1 h2
  realizable s hs := by
    refine M.P_realizable s fun h => hs ?_
    simp [weight, h]
  total := by
    rw [sum_weight, M.P_sum, mul_one]
    exact (div_self (partition_pos M β).ne').le
  window g q hq := by
    rw [sum_weight, div_le_iff₀ (partition_pos M β)]
    exact hwin g q hq

section signs

variable (M : SyndromeModel n I Λ Γ) (σ : Finset I → ℝ)

omit [Fintype Λ] in
theorem sign_mul_self {σ : Finset I → ℝ} (hσ : ∀ s, σ s = 1 ∨ σ s = -1) :
    (fn M fun s => (σ s : ℂ)) * (fn M fun s => (σ s : ℂ)) = 1 := by
  rw [fn_mul, ← fn_one M]
  congr 1
  funext s
  rcases hσ s with h | h <;> simp [h]

omit [Fintype Λ] in
theorem fn_ofReal_isHermitian : (fn M fun s => (σ s : ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, fn_conjTranspose]
  simp

omit [Fintype Λ] in
open Classical in
/-- Conjugation of a term with the sign operator. -/
theorem sign_conj_V {σ : Finset I → ℝ} (hσ : ∀ s, σ s = 1 ∨ σ s = -1) (ℓ : Λ) {c : ℝ}
    (hc : c = 1 ∨ c = -1) :
    (fn M fun s => (σ s : ℂ)) * M.V ℓ * (fn M fun s => (σ s : ℂ)) =
      (c : ℂ) • M.V ℓ - (2 * c : ℂ) • (M.V ℓ *
        fn M fun s => if σ (s ∆ M.mask ℓ) * σ s ≠ c then 1 else 0) := by
  have h1 : (fn M fun s => (σ s : ℂ)) * M.V ℓ =
      M.V ℓ * fn M fun s => (σ (s ∆ M.mask ℓ) : ℂ) := by
    rw [V_mul_fn]
    simp only [symmDiff_symmDiff_cancel_right]
  have h2 : (fn M fun s => (σ (s ∆ M.mask ℓ) : ℂ) * (σ s : ℂ)) =
      (c : ℂ) • (1 : Matrix n n ℂ) -
        (2 * c : ℂ) • fn M fun s => if σ (s ∆ M.mask ℓ) * σ s ≠ c then 1 else 0 := by
    rw [← fn_one M, fn_smul, fn_smul, fn_sub]
    congr 1
    funext s
    rcases hσ s with h | h <;> rcases hσ (s ∆ M.mask ℓ) with h' | h' <;>
      rcases hc with h'' | h'' <;> simp only [h, h', h''] <;> norm_num
  rw [h1, mul_assoc, fn_mul, h2, mul_sub, mul_smul_comm, mul_smul_comm, mul_one]

omit [Fintype Λ] in
/-- Only realizable syndromes contribute to a function of the syndrome. -/
theorem fn_congr {f f' : Finset I → ℂ} (h : ∀ s, Realizable M.syn s → f s = f' s) :
    fn M f = fn M f' := by
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : M.P s = 0
  · rw [hs, smul_zero, smul_zero]
  · rw [h s (M.P_realizable s hs)]

omit [Fintype Λ] in
open Classical in
/-- The exceptional part of a term is compressed to the exceptional syndromes. -/
theorem V_mul_fn_exceptional (ℓ : Λ) {b : Finset I → Prop} [DecidablePred b]
    (hb : ∀ s, b (s ∆ M.mask ℓ) ↔ b s) :
    M.V ℓ * (fn M fun s => if b s then 1 else 0) =
      (fn M fun s => if Realizable M.syn (s ∆ M.mask ℓ) ∧ b s then 1 else 0) * M.V ℓ *
        fn M fun s => if Realizable M.syn (s ∆ M.mask ℓ) ∧ b s then 1 else 0 := by
  rw [mul_assoc, V_mul_fn, V_mul_fn, ← mul_assoc, fn_mul]
  simp only [symmDiff_symmDiff_cancel_right, hb]
  have h1 : ∀ f : Finset I → ℂ, fn M f * M.V ℓ =
      (fn M fun s => if Realizable M.syn (s ∆ M.mask ℓ) then f s else 0) * M.V ℓ := by
    intro f
    have h2 : fn M f * M.V ℓ = M.V ℓ * fn M fun s => f (s ∆ M.mask ℓ) := by
      rw [V_mul_fn]
      simp only [symmDiff_symmDiff_cancel_right]
    have h3 : (fn M fun s => f (s ∆ M.mask ℓ)) =
        fn M fun s => if Realizable M.syn s then f (s ∆ M.mask ℓ) else 0 :=
      fn_congr M fun s hs => by rw [ite_eq_left hs]
    rw [h2, h3, V_mul_fn]
    simp only [symmDiff_symmDiff_cancel_right]
  rw [h1 fun s => if b s then 1 else 0]
  congr 1
  refine fn_congr M fun s hs => ?_
  by_cases h4 : Realizable M.syn (s ∆ M.mask ℓ) <;> by_cases h5 : b s <;> simp [h4, h5, hs]

end signs

open Classical in
/-- If the Gibbs weight of the model with the signs of `g` is admissible, then the gauge bound
controls the change of the partition function under the reversal of these signs. -/
theorem partition_scale_le [Nonempty n] (M : SyndromeModel n I Λ Γ) {J T θ Cstar β : ℝ}
    (hβ : 0 ≤ β) (hJ : 0 ≤ J) (hV : ∀ ℓ, ‖M.V ℓ‖ ≤ J) (hgauge : M.GaugeBound T θ Cstar) (g : Γ)
    (hg : (M.syn g).Nonempty)
    (hadm : Admissible M.syn T θ (weight (scale M (M.sgn g)) β)) :
    partition (scale M (M.sgn g)) β ≤
      Real.exp (2 * β * J * (Cstar * (M.syn g).card)) * partition M β := by
  obtain ⟨σ, hσ, p, -, hp, hμ⟩ := hgauge g hg
  replace hμ := (Finset.sum_le_sum fun ℓ _ => hμ _ hadm ℓ).trans hp
  set M' := scale M (M.sgn g) with hM'
  set S := fn M fun s => (σ s : ℂ) with hS
  have hSS : S * S = 1 := sign_mul_self M hσ
  have hSh : Sᴴ = S := fn_ofReal_isHermitian M σ
  set Q : Λ → Matrix n n ℂ := fun ℓ => fn M fun s =>
    if Realizable M.syn (s ∆ M.mask ℓ) ∧ σ (s ∆ M.mask ℓ) * σ s ≠ M.sgn g ℓ then 1 else 0 with hQ
  have hQh : ∀ ℓ, (Q ℓ).IsHermitian := fun ℓ => by
    rw [Matrix.IsHermitian, hQ, fn_conjTranspose]
    congr 1
    funext s
    split_ifs <;> simp
  have hQQ : ∀ ℓ, Q ℓ * Q ℓ = Q ℓ := fun ℓ => by
    rw [hQ, fn_mul]
    congr 1
    funext s
    split_ifs <;> simp
  have hconj : S * M.H * S = M'.H - ∑ ℓ, (2 * M.sgn g ℓ : ℂ) • (Q ℓ * M.V ℓ * Q ℓ) := by
    have h0 : S * M.H0 * S = M.H0 := by rw [H0_eq, hS, fn_comm, mul_assoc, ← hS, hSS, mul_one]
    have hK : S * M.K * S = M.K := by rw [hS, ← K_mul_fn, mul_assoc, ← hS, hSS, mul_one]
    have h1 : ∀ ℓ, S * M.V ℓ * S =
        (M.sgn g ℓ : ℂ) • M.V ℓ - (2 * M.sgn g ℓ : ℂ) • (Q ℓ * M.V ℓ * Q ℓ) := fun ℓ => by
      rw [hS, sign_conj_V M hσ ℓ (M.sgn_eq g ℓ), V_mul_fn_exceptional M ℓ
        (b := fun s => σ (s ∆ M.mask ℓ) * σ s ≠ M.sgn g ℓ) fun s => by
          rw [symmDiff_symmDiff_cancel_right, mul_comm]]
    rw [SyndromeModel.H, mul_add, mul_add, add_mul, add_mul, h0, hK, Finset.mul_sum,
      Finset.sum_mul, hM', scale_H, ← add_sub_assoc', ← Finset.sum_sub_distrib]
    simp only [h1]
  set A := -(β : ℂ) • M'.H with hA
  have hAh : A.IsHermitian := isHermitian_neg_smul_H M' β
  set B := ∑ ℓ, ((2 * β * M.sgn g ℓ : ℝ) : ℂ) • (Q ℓ * M.V ℓ * Q ℓ) with hB
  have hBh : B.IsHermitian := by
    refine isSelfAdjoint_sum _ fun ℓ _ => ?_
    change (_ • _)ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (hQh ℓ).eq, (M.V_hermitian ℓ).eq, Complex.star_def, Complex.conj_ofReal,
      mul_assoc (Q ℓ)]
  have hAB : (NormedSpace.exp (A + B)).trace.re = partition M β := by
    have h1 : A + B = S * (-(β : ℂ) • M.H) * Sᴴ := by
      rw [hSh, mul_smul_comm, smul_mul_assoc, hconj, smul_sub, hA, hB, Finset.smul_sum,
        sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [smul_smul, ← neg_smul]
      congr 1
      push_cast
      ring
    have h2 : Sᴴ * S = 1 := by rw [hSh, hSS]
    rw [h1, exp_unitary_conj h2, trace_unitary_conj h2]
    rfl
  have hZ' : 0 < partition M' β := partition_pos M' β
  have hQtr : ∀ ℓ, (NormedSpace.exp A * Q ℓ).trace.re = partition M' β *
      ∑ s with Realizable M.syn (s ∆ M.mask ℓ) ∧ σ (s ∆ M.mask ℓ) * σ s ≠ M.sgn g ℓ,
        weight M' β s := fun ℓ => by
    rw [sum_weight, mul_div_cancel₀ _ hZ'.ne', Finset.sum_filter]
    congr 3
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only
    split_ifs
    · exact one_smul ℂ _
    · exact zero_smul ℂ _
  have hterm : ∀ ℓ, -(2 * β * J * (NormedSpace.exp A * Q ℓ).trace.re) ≤
      (NormedSpace.exp A * (((2 * β * M.sgn g ℓ : ℝ) : ℂ) • (Q ℓ * M.V ℓ * Q ℓ))).trace.re :=
    fun ℓ => by
    have h1 := norm_trace_exp_mul_le hAh (hQh ℓ) (hQQ ℓ) (M.V ℓ)
    have h2 : 0 ≤ (NormedSpace.exp A * Q ℓ).trace.re := by
      rw [hQtr]
      exact mul_nonneg hZ'.le (Finset.sum_nonneg fun s _ => hadm.nonneg s)
    have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans
      (h1.trans (mul_le_mul_of_nonneg_right (hV ℓ) h2))))
    rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have h4 : 0 ≤ 2 * β := by positivity
    rcases M.sgn_eq g ℓ with h | h <;> rw [h]
    · nlinarith [mul_le_mul_of_nonneg_left h3.1 h4]
    · nlinarith [mul_le_mul_of_nonneg_left h3.2 h4]
  have hc : -(2 * β * J * (Cstar * (M.syn g).card)) * (NormedSpace.exp A).trace.re ≤
      (NormedSpace.exp A * B).trace.re := by
    rw [hB, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine le_trans ?_ (Finset.sum_le_sum fun ℓ _ => hterm ℓ)
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_mul]
    refine neg_le_neg ?_
    simp only [hQtr, ← Finset.mul_sum]
    have h1 : (NormedSpace.exp A).trace.re = partition M' β := rfl
    rw [h1]
    have h2 : 0 ≤ 2 * β * J * partition M' β := by positivity
    calc 2 * β * J * (partition M' β * ∑ ℓ, ∑ s with Realizable M.syn (s ∆ M.mask ℓ) ∧
          σ (s ∆ M.mask ℓ) * σ s ≠ M.sgn g ℓ, weight M' β s)
        = 2 * β * J * partition M' β * ∑ ℓ, ∑ s with Realizable M.syn (s ∆ M.mask ℓ) ∧
          σ (s ∆ M.mask ℓ) * σ s ≠ M.sgn g ℓ, weight M' β s := by ring
      _ ≤ 2 * β * J * partition M' β * (Cstar * (M.syn g).card) :=
          mul_le_mul_of_nonneg_left hμ h2
      _ = _ := by ring
  have hfinal := peierls_bogoliubov hAh hBh hc
  rw [hAB] at hfinal
  have h1 : (NormedSpace.exp A).trace.re = partition M' β := rfl
  rw [h1, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hfinal
  exact hfinal

end SharedBath.Window
