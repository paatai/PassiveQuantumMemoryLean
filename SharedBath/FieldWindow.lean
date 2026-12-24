import SharedBath.FieldWindowRecursion
import SharedBath.FieldExchange

/-!
# The window bound for words in the presence of fields

We consider a model with bounded terms and with terms that are coupled to fields. The Gibbs weight
is written as a word of `N = 2 ^ (p + 1)` heat kernels `E = exp (-(β / N) H)`, with operators of
bounded norm between them. The theorem `norm_trace_word_window_le` bounds the trace of such a word
with the projection `D (syn g \ q)` for large `p`: if the reversal of the signs of `g` changes the
partition function by a factor of at most `exp (a β |syn g|)`, then all checks of `syn g` outside
`q` are violated only with a weight of about `exp (-T (1 - a - κ) |syn g|)`, up to factors for `q`
and for the flips in the slots.

The proof uses the last `m` slots, where `m * (β / N)` is approximately `T`. For these slots the
bound follows from the induction in `FieldWindowRecursion.lean`. This file provides the facts on the
heat kernel for large exponents.

* `schatten_diag_heat_le` bounds the diagonal blocks of `E`. It follows from the comparison of the
  partition functions, because the Schatten norms of heat kernels are powers of partition functions.
* `eventually_conj_D_le` bounds the remainder in the splitting of `E * D v`.
* The estimate for the fields is `norm_trace_field_mul_word_le`.
* `eventually_stepBounds` collects these facts, and the theorem follows with a suitable choice of
  the error terms.
-/

noncomputable section

namespace SharedBath

open scoped Kronecker Matrix.Norms.L2Operator Topology
open Filter
open Matrix (blockDiagonal)

namespace FieldWindow

/-! ### The heat kernel for a short time -/

section Heat

variable {n I Λ Γ : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I] [Fintype Λ]

/-- To first order in `ε`, the conjugation of `D v` with the heat kernel for the time `ε` is given
by the commutator with the Hamiltonian. -/
theorem eventually_conj_D_le (M : SyndromeModel n I Λ Γ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ v, ‖NormedSpace.exp (-(ε : ℂ) • M.H) * M.D v *
      NormedSpace.exp ((ε : ℂ) • M.H) - M.D v - (ε : ℂ) • (-M.H * M.D v + M.D v * M.H)‖ ≤
        η * ε := by
  refine eventually_all.2 fun v => ?_
  have h1 := ((Window.hasDerivAt_exp_neg_smul M.H).mul_const (M.D v)).mul
    (Window.hasDerivAt_exp_smul M.H)
  refine (Window.eventually_norm_sub_le h1 hη).mono fun ε h2 => ?_
  simpa only [Pi.mul_apply, neg_zero, zero_smul, NormedSpace.exp_zero, one_mul, mul_one] using h2

/-- The diagonal block of the heat kernel, if the reversal of the signs of `g` changes the partition
function by a bounded factor. -/
theorem schatten_diag_heat_le (M : SyndromeModel n I Λ Γ) {a β η : ℝ} (hβ : 0 < β) (g : Γ)
    (hcomp : Window.partition (Window.scale M (M.sgn g)) β ≤
      Real.exp (a * β * (M.syn g).card) * Window.partition M β) (p : ℕ)
    (hcorr : ‖Window.corr M g ((β / 2 ^ (p + 1) : ℝ) : ℂ)‖ ≤ 1 + η * (β / 2 ^ (p + 1)))
    (q : Finset I) :
    Window.schatten p (M.D (M.syn g \ q) * heat M β p * M.D (M.syn g \ q)) ≤
      (1 + η * (β / 2 ^ (p + 1))) * Real.exp (-(β / 2 ^ (p + 1)) *
        ((1 - a) * (M.syn g).card - 2 * q.card)) * Window.schatten p (heat M β p) := by
  set ε := β / 2 ^ (p + 1) with hε
  have hε0 : 0 < ε := by positivity
  refine (Window.schatten_diag_le M p g q hε0.le).trans ?_
  have h1 : Window.schatten p (NormedSpace.exp (-(ε : ℂ) • (Window.scale M (M.sgn g)).H)) ≤
      Real.exp (a * ε * (M.syn g).card) * Window.schatten p (heat M β p) := by
    refine le_of_pow_le_pow_left₀ (pow_ne_zero (p + 1) two_ne_zero)
      (mul_nonneg (Real.exp_pos _).le (Window.schatten_nonneg _ _)) ?_
    rw [mul_pow, heat, Window.schatten_heat_pow (Window.scale M (M.sgn g)) β p,
      Window.schatten_heat_pow M β p, ← Real.exp_nat_mul]
    refine hcomp.trans_eq ?_
    congr 2
    rw [hε]
    push_cast
    field_simp
  have h2 : Real.exp (-ε * ((1 - a) * (M.syn g).card - 2 * q.card)) =
      Real.exp (-ε * ((M.syn g).card - 2 * q.card)) * Real.exp (a * ε * (M.syn g).card) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h2]
  calc _ ≤ Real.exp (-ε * ((M.syn g).card - 2 * q.card)) * (1 + η * ε) *
        (Real.exp (a * ε * (M.syn g).card) * Window.schatten p (heat M β p)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hcorr (Real.exp_pos _).le) h1
          (Window.schatten_nonneg _ _) (mul_nonneg (Real.exp_pos _).le ?_)
        exact (norm_nonneg _).trans hcorr
    _ = _ := by ring

end Heat

section Bounds

variable {n I Λ₁ Λ₂ Γ r O : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
  [Fintype Λ₁] [Fintype Λ₂] [Fintype r] [Fintype O] [DecidableEq O]

/-- The length `β / 2 ^ (p + 1)` of one time step tends to zero. -/
theorem tendsto_step {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun p : ℕ => β / 2 ^ (p + 1)) atTop (𝓝[>] 0) := by
  have h : Tendsto (fun p : ℕ => (2 : ℝ) ^ (p + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhdsWithin_iff.2 ⟨h.const_div_atTop β, Eventually.of_forall fun p => by
    simp only [Set.mem_Ioi]
    positivity⟩

/-- For large exponents the factor `exp (ε * U)` for one time step `ε` is close to one. -/
theorem eventually_exp_le {β : ℝ} (hβ : 0 < β) (U : ℝ) {y : ℝ} (hy : 1 < y) :
    ∀ᶠ p : ℕ in atTop, Real.exp (β / 2 ^ (p + 1) * U) ≤ y := by
  have h0 := (tendsto_step hβ).mono_right nhdsWithin_le_nhds
  have h1 : Tendsto (fun p : ℕ => Real.exp (β / 2 ^ (p + 1) * U)) atTop (𝓝 (Real.exp (0 * U))) :=
    (Real.continuous_exp.tendsto _).comp (h0.mul_const _)
  rw [zero_mul, Real.exp_zero] at h1
  exact (h1.eventually (gt_mem_nhds hy)).mono fun p hp => le_of_lt hp

/-- For large exponents the product `ε * κ * U` for one time step `ε` is small. -/
theorem eventually_mul_le {β : ℝ} (hβ : 0 < β) (κ U : ℝ) :
    ∀ᶠ p : ℕ in atTop, β / 2 ^ (p + 1) * κ * U ≤ 1 / 3 := by
  have h0 := (tendsto_step hβ).mono_right nhdsWithin_le_nhds
  have h1 : Tendsto (fun p : ℕ => β / 2 ^ (p + 1) * κ * U) atTop (𝓝 (0 * κ * U)) :=
    (h0.mul_const _).mul_const _
  rw [zero_mul, zero_mul] at h1
  exact (h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))).mono fun p hp => le_of_lt hp

/-- The exponents at the end of the proof, where the length `μ` of the time interval differs from
`T` by at most `ε`. Here `Q` is the number of checks in `q`, and `τ` and `τ'` are the numbers of
flips inside and outside of the interval. -/
theorem scalar_end {a κ ε μ T U Q τ τ' : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hU : 0 ≤ U) (hQ : 0 ≤ Q)
    (hμ : 0 ≤ μ) (hμT : μ ≤ T) (hTμ : T ≤ μ + ε) (hτ : 0 ≤ τ) (hτ' : 0 ≤ τ') :
    Real.exp (-μ * ((1 - a - κ) * U - 2 * Q) + 2 * μ * τ) ≤
      Real.exp (ε * U) * Real.exp (-T * ((1 - a - κ) * U - 2 * Q) + 2 * T * (τ' + τ)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h0 : 0 ≤ T - μ := sub_nonneg.2 hμT
  have h1 := mul_nonneg h0 hQ
  have h2 := mul_nonneg h0 hτ
  have h3 := mul_nonneg (hμ.trans hμT) hτ'
  have h4 := mul_nonneg h0 (mul_nonneg (add_nonneg ha hκ) hU)
  have h5 : (T - μ) * U ≤ ε * U := mul_le_mul_of_nonneg_right (by linarith) hU
  linarith

/-- The facts on the heat kernel that are used in the induction hold for all large exponents. -/
theorem eventually_stepBounds [Nonempty n] [Nonempty O] (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ)
    (F : ModeSystem r O) (u : Λ₂ → r → ℝ) {J a β η η' : ℝ} (hβ : 0 < β) (hη : 0 < η)
    (hη' : 0 < η') (hu : ∀ j, ∑ s, ∑ j', |u j s * u j' s| / F.ω s ≤ J) (g : Γ)
    (hcomp : Window.partition (Window.scale (M.withFields F u) (M.sgn g)) β ≤
      Real.exp (a * β * (M.syn g).card) * Window.partition (M.withFields F u) β) :
    ∀ᶠ p : ℕ in atTop, StepBounds M F u p (heat (M.withFields F u) β p) (M.syn g) J a
      (β / 2 ^ (p + 1)) η η' := by
  have hE0 := tendsto_step hβ
  filter_upwards [hE0.eventually (Window.eventually_norm_corr_le (M.withFields F u) g hη),
    hE0.eventually (eventually_conj_D_le (M.withFields F u) hη),
    norm_trace_field_mul_word_le M F u hβ hη'] with p h1 h2 h3
  have hε : 0 < β / 2 ^ (p + 1) := by positivity
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v c hv hc Y y hY j b hb hins => ?_⟩
  · have h4 := schatten_diag_heat_le (M.withFields F u) hβ g hcomp p h1 (M.syn g \ v)
    have h5 : (M.withFields F u).syn g \ (M.syn g \ v) = v := Finset.sdiff_sdiff_eq_self hv
    have h6 : ((M.syn g \ v).card : ℝ) = (M.syn g).card - v.card := by
      rw [Finset.card_sdiff_of_subset hv, Nat.cast_sub (Finset.card_le_card hv)]
    rw [h5, withFields_D, h6] at h4
    exact h4
  · have h4 := heat_mul_D (M.withFields F u) (mul_eq_one_comm.1
      (Window.exp_neg_smul_mul_exp_smul ((β / 2 ^ (p + 1) : ℝ) : ℂ) (M.withFields F u).H))
        ((β / 2 ^ (p + 1) : ℝ) : ℂ) v
    rw [← withFields_D M F u v]
    refine ⟨_, ?_, h4⟩
    refine (norm_mul_le _ _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (Window.norm_one_sub_D_le (M.withFields F u) v)).trans (h2 v)
  · refine (h3 v c hv hc Y y hY j b hins).trans ?_
    rw [heat, Window.schatten_heat_pow]
    have h4 := mul_le_mul_of_nonneg_right (hu j) hb
    linarith

end Bounds

end FieldWindow

/-- The window bound for a word of `2 ^ (p + 1)` heat kernels in the presence of fields. For large
`p`, the trace of a word of `Plain` slots with the projection `D (syn g \ q)` is at most the product
of the constants times the partition function times
`exp (-T ((1 - a - κ) |syn g| - 2 |q|) + 2 T τ)`, up to a factor `1 + η`, where `τ` is the number of
flips in all slots. -/
theorem norm_trace_word_window_le {n I Λ₁ Λ₂ Γ r O : Type} [Fintype n] [DecidableEq n]
    [Fintype I] [DecidableEq I] [Fintype Λ₁] [Fintype Λ₂] [Fintype r] [Fintype O] [DecidableEq O]
    [Nonempty n] [Nonempty O]
    (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ)
    (F : ModeSystem r O) (u : Λ₂ → r → ℝ) {J a κ T β : ℝ} {d h : ℕ} (hJ : 0 ≤ J) (ha : 0 < a)
    (hκ : 0 < κ) (hT : 0 < T) (hTβ : T ≤ β) (hV : ∀ ℓ, ‖M.V (.inl ℓ)‖ ≤ J)
    (hW : ∀ j, ‖M.V (.inr j)‖ ≤ 1) (hu : ∀ j, ∑ s, ∑ j', |u j s * u j' s| / F.ω s ≤ J)
    (hmask : ∀ ℓ, (M.mask ℓ).card ≤ h)
    (hdeg : ∀ i, (Finset.univ.filter fun ℓ => i ∈ M.mask ℓ).card ≤ d)
    (hκJ : 16 * J * d * Real.exp (4 * h * T) ≤ κ) (g : Γ)
    (hcomp : Window.partition (Window.scale (M.withFields F u) (M.sgn g)) β ≤
      Real.exp (a * β * (M.syn g).card) * Window.partition (M.withFields F u) β)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : ℕ in atTop, ∀ (v : List (Slot n O)) (ct : List (ℝ × ℕ)), v.length = 2 ^ (p + 1) →
      List.Forall₂ (fun S x => Slot.Plain M S x.1 x.2) v ct → ∀ q, q ⊆ M.syn g →
        ‖(word (heat (M.withFields F u) β p) v *
          (M.D (M.syn g \ q) ⊗ₖ (1 : Matrix O O ℂ))).trace‖ ≤
          (1 + η) * ((ct.map Prod.fst).prod * Window.partition (M.withFields F u) β *
            Real.exp (-T * ((1 - a - κ) * (M.syn g).card - 2 * q.card) +
              2 * T * (ct.map Prod.snd).sum)) := by
  have hβ : 0 < β := hT.trans_le hTβ
  have hZ : ∀ p, Window.schatten p (heat (M.withFields F u) β p) ^ 2 ^ (p + 1) =
      Window.partition (M.withFields F u) β := Window.schatten_heat_pow (M.withFields F u) β
  have hZ0 := (Window.partition_pos (M.withFields F u) β).le
  rcases (M.syn g).eq_empty_or_nonempty with hw | hw
  · refine Eventually.of_forall fun p v ct hv hct q hq => ?_
    rw [hw] at hq ⊢
    obtain rfl := Finset.subset_empty.1 hq
    have hv' := FieldWindow.weight_of_plain (p := p) (E := heat (M.withFields F u) β p) hct
    have h1 := FieldWindow.norm_trace_word_mul_word_le (w' := []) (cs' := []) hv' .nil
      (by simpa using hv) (C := 1) Window.norm_one_le
    have h2 := mul_nonneg (FieldWindow.prod_weight_nonneg hv') hZ0
    rw [hZ, List.prod_nil, mul_one, FieldWindow.word_nil, mul_one, mul_one] at h1
    rw [Finset.sdiff_self, Window.D_empty, Matrix.one_kronecker_one, mul_one]
    refine h1.trans ?_
    have h3 : 1 ≤ Real.exp (-T * ((1 - a - κ) * (∅ : Finset I).card - 2 * (∅ : Finset I).card) +
        2 * T * (ct.map Prod.snd).sum) := by
      refine Real.one_le_exp ?_
      rw [Finset.card_empty, Nat.cast_zero, mul_zero, mul_zero, sub_zero, mul_zero, zero_add]
      positivity
    have h4 := le_mul_of_one_le_right h2 h3
    refine h4.trans (le_mul_of_one_le_left (h2.trans h4) ?_)
    linarith
  · set U : ℝ := ((M.syn g).card : ℝ) with hU
    have hU0 : 0 ≤ U := Nat.cast_nonneg _
    set x₁ := Real.exp (4 * h * T) with hx₁
    set x₂ := Real.exp (T * U) with hx₂
    have hx₁0 : 0 < x₁ := Real.exp_pos _
    have hx₂0 : 0 < x₂ := Real.exp_pos _
    set η₁ := κ / (8 * (1 + x₂)) with hη₁
    set η₂ := κ / (8 * ((d + 1) * (8 * x₁ + x₂))) with hη₂
    have hη₁0 : 0 < η₁ := by positivity
    have hη₂0 : 0 < η₂ := by positivity
    have e1 : η₁ * (1 + x₂) ≤ κ / 8 := by
      rw [hη₁]
      refine le_of_eq ?_
      field_simp
    have e2 : d * (η₂ * (8 * x₁ + x₂)) ≤ κ / 8 := by
      have h1 : η₂ * (8 * x₁ + x₂) = κ / 8 / (d + 1) := by
        rw [hη₂]
        field_simp
      rw [h1, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    filter_upwards [FieldWindow.eventually_stepBounds M F u hβ hη₁0 hη₂0 hu g hcomp,
      FieldWindow.eventually_exp_le hβ U one_lt_two, FieldWindow.eventually_mul_le hβ κ U,
      FieldWindow.eventually_exp_le hβ U (by linarith : 1 < 1 + η)] with p c1 c2 c3 c4
    intro v ct hv hct q hq
    have hε : 0 < β / 2 ^ (p + 1) := by positivity
    have hεN : 2 ^ (p + 1) * (β / 2 ^ (p + 1)) = β := by field_simp
    set ε := β / 2 ^ (p + 1) with hεdef
    set m := ⌊T / ε⌋₊ with hm
    have hmT : m * ε ≤ T := by
      have h1 := Nat.floor_le (div_nonneg hT.le hε.le)
      rwa [le_div_iff₀ hε] at h1
    have hTm : T ≤ m * ε + ε := by
      have h1 := (Nat.lt_floor_add_one (T / ε)).le
      rwa [div_le_iff₀ hε, add_mul, one_mul] at h1
    have hmN : m ≤ 2 ^ (p + 1) := by
      refine Nat.floor_le_of_le ?_
      rw [div_le_iff₀ hε, Nat.cast_pow, Nat.cast_ofNat, hεN]
      exact hTβ
    have hC := FieldWindow.claim_of_bounds c1 hJ ha.le hκ hη₁0.le hη₂0.le hε hV hW hmask hdeg hw
      hκJ c2 c3 e1 e2 m hmT
    obtain ⟨v₁, v₂, rfl, hv₂⟩ : ∃ v₁ v₂, v = v₁ ++ v₂ ∧ v₂.length = m :=
      ⟨v.take (v.length - m), v.drop (v.length - m), (List.take_append_drop _ _).symm, by
        rw [List.length_drop]
        omega⟩
    obtain ⟨ct₁, ct₂, rfl, h1, h2⟩ := FieldWindow.forall₂_append_left hct
    have h1' := FieldWindow.weight_of_plain (p := p) (E := heat (M.withFields F u) β p) h1
    have h2' := FieldWindow.weight_of_plain (p := p) (E := heat (M.withFields F u) β p) h2
    have h3 := hC v₂ v₁ ct₂ (ct₁.map Prod.fst) hv₂ (by rw [← hv, List.length_append, add_comm])
      h2 h1' (M.syn g \ q) Finset.sdiff_subset
    have h4 : ((M.syn g \ q).card : ℝ) = U - q.card := by
      rw [Finset.card_sdiff_of_subset hq, Nat.cast_sub (Finset.card_le_card hq)]
    have h5 : (word (heat (M.withFields F u) β p) (v₁ ++ v₂) *
        (M.D (M.syn g \ q) ⊗ₖ (1 : Matrix O O ℂ))).trace =
        (word (heat (M.withFields F u) β p) v₂ * (blockDiagonal fun _ => M.D (M.syn g \ q)) *
          word (heat (M.withFields F u) β p) v₁).trace := by
      rw [FieldWindow.word_append, Matrix.kronecker_one, mul_assoc, Matrix.trace_mul_comm]
    rw [h5]
    refine h3.trans ?_
    have h6 := FieldWindow.scalar_end ha.le hκ.le hU0 (Nat.cast_nonneg q.card)
      (by positivity : 0 ≤ m * ε) hmT hTm (Nat.cast_nonneg (ct₂.map Prod.snd).sum)
      (Nat.cast_nonneg (ct₁.map Prod.snd).sum)
    have h7 : 0 ≤ (ct₂.map Prod.fst).prod * (ct₁.map Prod.fst).prod *
        Window.partition (M.withFields F u) β :=
      mul_nonneg (mul_nonneg (FieldWindow.prod_weight_nonneg h2')
        (FieldWindow.prod_weight_nonneg h1')) hZ0
    rw [hZ, FieldWindow.decay, h4, ← hU, sub_sub_cancel]
    have h8 := h6.trans (mul_le_mul_of_nonneg_right c4 (Real.exp_pos _).le)
    refine (mul_le_mul_of_nonneg_left h8 h7).trans_eq ?_
    rw [List.map_append, List.map_append, List.prod_append, List.sum_append, Nat.cast_add]
    ring

end SharedBath
