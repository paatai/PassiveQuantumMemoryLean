import SharedBath.WindowGauge

/-!
# The window bound for Gibbs states

This file proves `SyndromeModel.window_bound`: under the Gibbs state at inverse temperature `β ≥ T`,
the probability that all checks of `syn g` outside `q` are violated is at most
`exp (-T ((1 - a - κ) |syn g| - 2 |q|))`.

The window bound for `g` follows from a comparison of two partition functions
(`Window.window_of_compare`): the reversal of the signs of `g` in the terms `V ℓ` may change the
partition function by at most the factor `exp (a β |syn g|)`. Conversely, window bounds and the
gauge bound give this comparison with `a / 2` in place of `a` (`Window.partition_scale_le`).

The two statements are combined by continuity. The terms are multiplied by `t χ ℓ` with
`t ∈ [0, 1]` and arbitrary signs `χ`. The set of all `t` such that the comparison holds for all `χ`
and `g` contains `0`, it is closed, and it is open to the right because of the gain from `a` to
`a / 2`. Hence it is the whole interval.
-/

noncomputable section

namespace SharedBath

open scoped Matrix symmDiff Matrix.Norms.L2Operator Topology

namespace Window

variable {n I Λ Γ : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I] [Fintype Λ]

/-- The set of all sign patterns. -/
def signs (Λ : Type) : Set (Λ → ℝ) := {χ | ∀ ℓ, χ ℓ = 1 ∨ χ ℓ = -1}

theorem finite_signs : (signs Λ).Finite :=
  (Set.Finite.pi' fun _ => (Set.finite_singleton (-1 : ℝ)).insert 1).subset fun _ hχ => hχ

/-- The partition function depends continuously on the coupling constants. -/
theorem continuous_partition (M : SyndromeModel n I Λ Γ) (β : ℝ) :
    Continuous fun c : Λ → ℝ => partition (scale M c) β := by
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h1 : Continuous fun c : Λ → ℝ => -(β : ℂ) • (scale M c).H := by
    simp only [scale_H]
    fun_prop
  exact Complex.continuous_re.comp (NormedSpace.exp_continuous.comp h1).matrix_trace

/-- If `g` flips no check, then the reversal of its signs does not change the partition function. -/
theorem partition_scale_eq (M : SyndromeModel n I Λ Γ) (β : ℝ) {g : Γ} (hg : M.syn g = ∅) :
    partition (scale M (M.sgn g)) β = partition M β := by
  have h1 : M.H * M.U g = M.U g * (scale M (M.sgn g)).H := by
    rw [U_conj_H, hg]
    simp [fn, ← Finset.bot_eq_empty]
  have h2 : -(β : ℂ) • (scale M (M.sgn g)).H = (M.U g)ᴴ * (-(β : ℂ) • M.H) * M.U g := by
    rw [mul_smul_comm, smul_mul_assoc, mul_assoc, h1, ← mul_assoc, M.U_unitary, one_mul]
  rw [partition, h2, exp_unitary_conj' (M.U_unitary g), trace_unitary_conj' (M.U_unitary g)]
  rfl

/-- If the comparison holds for the model with the signs of `g`, then this model satisfies the
window bounds, and the gauge bound gives the strict comparison for `g` and the original model. -/
theorem partition_scale_lt [Nonempty n] (M : SyndromeModel n I Λ Γ) {J a κ Cstar T β : ℝ}
    {d h : ℕ} (hJ : 0 ≤ J) (ha : 0 < a) (hκ : 0 < κ) (hT : 0 < T) (hTβ : T ≤ β)
    (hV : ∀ ℓ, ‖M.V ℓ‖ ≤ J) (hmask : ∀ ℓ, (M.mask ℓ).card ≤ h)
    (hdeg : ∀ j, (Finset.univ.filter fun ℓ => j ∈ M.mask ℓ).card ≤ d)
    (hκJ : 8 * J * d * Real.exp (2 * h * T) ≤ κ) (hCJ : 4 * J * Cstar ≤ a)
    (hgauge : M.GaugeBound T (1 - a - κ) Cstar) {g : Γ} (hg : (M.syn g).Nonempty)
    (hcomp : ∀ g', partition (scale (scale M (M.sgn g)) (M.sgn g')) β ≤
      Real.exp (a * β * (M.syn g').card) * partition (scale M (M.sgn g)) β) :
    partition (scale M (M.sgn g)) β <
      Real.exp (a * β * (M.syn g).card) * partition M β := by
  have hβ : 0 < β := hT.trans_le hTβ
  have hV' : ∀ ℓ, ‖(scale M (M.sgn g)).V ℓ‖ ≤ J := fun ℓ => by
    refine le_trans (le_of_eq ?_) (hV ℓ)
    change ‖(M.sgn g ℓ : ℂ) • M.V ℓ‖ = _
    rcases M.sgn_eq g ℓ with h | h <;> simp [h]
  have hadm : Admissible M.syn T (1 - a - κ) (weight (scale M (M.sgn g)) β) :=
    admissible_weight (scale M (M.sgn g)) fun g' q hq =>
      window_of_compare (scale M (M.sgn g)) hJ ha hκ hT hTβ hV' hmask hdeg hκJ g' (hcomp g') q hq
  refine (partition_scale_le M hβ.le hJ hV hgauge g hg hadm).trans_lt
    (mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 ?_) (partition_pos M β))
  have hcard : (0 : ℝ) < (M.syn g).card := by exact_mod_cast hg.card_pos
  have h1 : 0 < β * (M.syn g).card := mul_pos hβ hcard
  nlinarith [mul_le_mul_of_nonneg_right hCJ h1.le, mul_pos ha h1]

/-- For the coupling strength `t`, for all signs `χ`, and for all `g`, the reversal of the signs of
`g` changes the partition function by at most the factor `exp (a β |syn g|)`. -/
def Comparison (M : SyndromeModel n I Λ Γ) (a β t : ℝ) : Prop :=
  ∀ χ ∈ signs Λ, ∀ g, partition (scale M fun ℓ => t * χ ℓ * M.sgn g ℓ) β ≤
    Real.exp (a * β * (M.syn g).card) * partition (scale M fun ℓ => t * χ ℓ) β

theorem continuous_partition_mul (M : SyndromeModel n I Λ Γ) (β : ℝ) (χ : Λ → ℝ) :
    Continuous fun t : ℝ => partition (scale M fun ℓ => t * χ ℓ) β :=
  (continuous_partition M β).comp (by fun_prop)

theorem continuous_partition_mul_mul (M : SyndromeModel n I Λ Γ) (β : ℝ) (χ χ' : Λ → ℝ) :
    Continuous fun t : ℝ => partition (scale M fun ℓ => t * χ ℓ * χ' ℓ) β :=
  (continuous_partition M β).comp (by fun_prop)

/-- The set of coupling strengths for which the comparison holds is closed. -/
theorem isClosed_comparison (M : SyndromeModel n I Λ Γ) (a β : ℝ) :
    IsClosed {t : ℝ | Comparison M a β t} := by
  have h1 : {t : ℝ | Comparison M a β t} = ⋂ χ ∈ signs Λ, ⋂ g,
      {t : ℝ | partition (scale M fun ℓ => t * χ ℓ * M.sgn g ℓ) β ≤
        Real.exp (a * β * (M.syn g).card) * partition (scale M fun ℓ => t * χ ℓ) β} := by
    ext t
    simp only [Set.mem_iInter]
    rfl
  rw [h1]
  exact isClosed_biInter fun χ _ => isClosed_iInter fun g =>
    isClosed_le (continuous_partition_mul_mul M β χ (M.sgn g))
      ((continuous_partition_mul M β χ).const_mul _)

/-- The comparison is an open condition if it holds strictly for all `g` with nonempty flip set. -/
theorem eventually_comparison (M : SyndromeModel n I Λ Γ) {a β t : ℝ}
    (hlt : ∀ χ ∈ signs Λ, ∀ g, (M.syn g).Nonempty →
      partition (scale M fun ℓ => t * χ ℓ * M.sgn g ℓ) β <
        Real.exp (a * β * (M.syn g).card) * partition (scale M fun ℓ => t * χ ℓ) β) :
    ∀ᶠ t' in 𝓝 t, Comparison M a β t' := by
  have hWfin : (Set.range fun g => (M.sgn g, M.syn g)).Finite :=
    (finite_signs.prod (Set.finite_univ (α := Finset I))).subset <| by
      rintro _ ⟨g, rfl⟩
      exact Set.mk_mem_prod (M.sgn_eq g) (Set.mem_univ _)
  have h0 : ∀ χ ∈ signs Λ, ∀ w ∈ Set.range fun g => (M.sgn g, M.syn g), ∀ᶠ t' in 𝓝 t,
      partition (scale M fun ℓ => t' * χ ℓ * w.1 ℓ) β ≤
        Real.exp (a * β * w.2.card) * partition (scale M fun ℓ => t' * χ ℓ) β := by
    rintro χ hχ _ ⟨g, rfl⟩
    dsimp only
    rcases (M.syn g).eq_empty_or_nonempty with hg | hg
    · refine Filter.Eventually.of_forall fun t' => ?_
      have h2 : partition (scale (scale M fun ℓ => t' * χ ℓ) (M.sgn g)) β =
          partition (scale M fun ℓ => t' * χ ℓ) β :=
        partition_scale_eq (scale M fun ℓ => t' * χ ℓ) β hg
      rw [scale_scale] at h2
      rw [hg, Finset.card_empty, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
      exact h2.le
    · have h3 := (continuous_partition_mul_mul M β χ (M.sgn g)).continuousAt (x := t)
      have h4 := ((continuous_partition_mul M β χ).const_mul
        (Real.exp (a * β * (M.syn g).card))).continuousAt (x := t)
      exact (h3.eventually_lt h4 (hlt χ hχ g hg)).mono fun _ h => h.le
  have h1 : ∀ᶠ t' in 𝓝 t, ∀ χ ∈ signs Λ, ∀ w ∈ Set.range fun g => (M.sgn g, M.syn g),
      partition (scale M fun ℓ => t' * χ ℓ * w.1 ℓ) β ≤
        Real.exp (a * β * w.2.card) * partition (scale M fun ℓ => t' * χ ℓ) β :=
    (Filter.eventually_all_finite finite_signs).2 fun χ hχ =>
      (Filter.eventually_all_finite hWfin).2 (h0 χ hχ)
  exact h1.mono fun t' h2 χ hχ g => h2 χ hχ (M.sgn g, M.syn g) ⟨g, rfl⟩

/-- The comparison holds for all coupling strengths `t ∈ [0, 1]`. -/
theorem comparison_of_mem_Icc [Nonempty n] (M : SyndromeModel n I Λ Γ) {J a κ Cstar T β : ℝ}
    {d h : ℕ} (hJ : 0 ≤ J) (ha : 0 < a) (hκ : 0 < κ) (hT : 0 < T) (hTβ : T ≤ β)
    (hV : ∀ ℓ, ‖M.V ℓ‖ ≤ J) (hmask : ∀ ℓ, (M.mask ℓ).card ≤ h)
    (hdeg : ∀ j, (Finset.univ.filter fun ℓ => j ∈ M.mask ℓ).card ≤ d)
    (hκJ : 8 * J * d * Real.exp (2 * h * T) ≤ κ) (hCJ : 4 * J * Cstar ≤ a)
    (hgauge : M.GaugeBound T (1 - a - κ) Cstar) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Comparison M a β t := by
  have hβ : 0 < β := hT.trans_le hTβ
  have hzero : Comparison M a β 0 := fun χ _ g => by
    simp only [zero_mul]
    refine le_mul_of_one_le_left (partition_pos _ β).le (Real.one_le_exp ?_)
    positivity
  have hopen : ∀ t ∈ {t : ℝ | Comparison M a β t} ∩ Set.Ico 0 1,
      {t : ℝ | Comparison M a β t} ∈ 𝓝[>] t := by
    rintro t ⟨htS, ht0, ht1⟩
    refine mem_nhdsWithin_of_mem_nhds (eventually_comparison M fun χ hχ g hg => ?_)
    have hV' : ∀ ℓ, ‖(scale M fun ℓ => t * χ ℓ).V ℓ‖ ≤ J := fun ℓ => by
      refine le_trans ?_ (hV ℓ)
      change ‖((t * χ ℓ : ℝ) : ℂ) • M.V ℓ‖ ≤ _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht0]
      have h1 : |χ ℓ| = 1 := by rcases hχ ℓ with h | h <;> simp [h]
      rw [h1, mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) ht1.le
    have hχg : (fun ℓ => χ ℓ * M.sgn g ℓ) ∈ signs Λ := fun ℓ => by
      rcases hχ ℓ with h | h <;> rcases M.sgn_eq g ℓ with h' | h' <;> simp [h, h']
    have hcomp : ∀ g', partition (scale (scale (scale M fun ℓ => t * χ ℓ) (M.sgn g)) (M.sgn g')) β ≤
        Real.exp (a * β * (M.syn g').card) *
          partition (scale (scale M fun ℓ => t * χ ℓ) (M.sgn g)) β := fun g' => by
      have h1 := htS _ hχg g'
      simp only [scale_scale]
      simpa only [mul_assoc] using h1
    have h2 := partition_scale_lt (scale M fun ℓ => t * χ ℓ) hJ ha hκ hT hTβ hV' hmask hdeg hκJ hCJ
      hgauge hg hcomp
    rw [← scale_scale]
    exact h2
  exact ((isClosed_comparison M a β).inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin hzero
    hopen ht

end Window

/-- **The window bound.** Under the Gibbs state at inverse temperature `β ≥ T`, the probability that
all checks of `syn g` outside `q` are violated is at most
`exp (-T ((1 - a - κ) |syn g| - 2 |q|))`. -/
theorem SyndromeModel.window_bound {n I Λ Γ : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype I] [DecidableEq I] [Fintype Λ] (M : SyndromeModel n I Λ Γ)
    {J a κ Cstar T β : ℝ} {d h : ℕ} (hJ : 0 ≤ J) (ha : 0 < a) (hκ : 0 < κ) (hT : 0 < T)
    (hTβ : T ≤ β) (hV : ∀ ℓ, ‖M.V ℓ‖ ≤ J) (hmask : ∀ ℓ, (M.mask ℓ).card ≤ h)
    (hdeg : ∀ j, (Finset.univ.filter fun ℓ => j ∈ M.mask ℓ).card ≤ d)
    (hκJ : 8 * J * d * Real.exp (2 * h * T) ≤ κ) (hCJ : 4 * J * Cstar ≤ a)
    (hgauge : M.GaugeBound T (1 - a - κ) Cstar) (g : Γ) (q : Finset I) (hq : q ⊆ M.syn g) :
    (Matrix.trace (NormedSpace.exp (-(β : ℂ) • M.H) * M.D (M.syn g \ q))).re ≤
      Real.exp (-T * ((1 - a - κ) * (M.syn g).card - 2 * q.card)) *
        (Matrix.trace (NormedSpace.exp (-(β : ℂ) • M.H))).re := by
  refine Window.window_of_compare M hJ ha hκ hT hTβ hV hmask hdeg hκJ g ?_ q hq
  have h1 := Window.comparison_of_mem_Icc M hJ ha hκ hT hTβ hV hmask hdeg hκJ hCJ hgauge
    (Set.right_mem_Icc.2 zero_le_one) (fun _ => 1) (fun _ => Or.inl rfl) g
  simpa only [one_mul, Window.scale_one] using h1

end SharedBath
