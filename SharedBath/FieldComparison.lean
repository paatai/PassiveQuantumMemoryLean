import SharedBath.FieldTerm
import SharedBath.Window

/-!
# The comparison of partition functions for a model with fields

This file proves `partition_scale_withFields_le`: for a syndrome model that is coupled to finitely
many modes, the reversal of the signs of a Pauli operator `g` changes the partition function by at
most the factor `exp (a β |syn g|)`.

The proof follows the one for a model without fields. Conjugation with the sign operator of the
gauge bound reproduces the signs of `g`, up to the terms on exceptional syndromes. The
Peierls–Bogoliubov inequality reduces the comparison to a bound for the expectations of these terms
(`partition_scale_le_of_terms`). Bounded terms are estimated by the probability of the exceptional
syndromes, and terms with fields by `FieldTerm.norm_trace_field_term_le`. If the comparison holds
for the model with the signs of `g`, then this gives the strict comparison for `g` and the original
model (`partition_scale_withFields_lt`). A continuity argument in the strength `t ∈ [0, 1]` of the
local terms completes the proof.
-/

noncomputable section

namespace SharedBath

open scoped Matrix Kronecker symmDiff Matrix.Norms.L2Operator Topology

namespace FieldComparison

open Window FieldWeight FieldTerm

section terms

variable {n I Λ Γ : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]

open Classical in
/-- The syndromes on which the sign function `σ` does not reproduce the sign of `g` in the
term `ℓ`. -/
def exceptional (S : SyndromeData I Λ Γ) (g : Γ) (σ : Finset I → ℝ) (ℓ : Λ) : Finset (Finset I) :=
  {s | Realizable S.syn (s ∆ S.mask ℓ) ∧ σ (s ∆ S.mask ℓ) * σ s ≠ S.sgn g ℓ}

variable (M : SyndromeModel n I Λ Γ)

/-- The projection onto the space with a syndrome in `A`. -/
def proj (A : Finset (Finset I)) : Matrix n n ℂ := ∑ s ∈ A, M.P s

theorem proj_eq (A : Finset (Finset I)) : proj M A = fn M fun s => if s ∈ A then 1 else 0 := by
  simp only [proj, fn, ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]

theorem proj_isHermitian (A : Finset (Finset I)) : (proj M A).IsHermitian :=
  isSelfAdjoint_sum _ fun s _ => M.P_hermitian s

theorem proj_mul_self (A : Finset (Finset I)) : proj M A * proj M A = proj M A := by
  rw [proj_eq, fn_mul]
  congr 1
  funext s
  split_ifs <;> simp

open Classical in
/-- The exceptional part of a term is compressed to the exceptional syndromes. -/
theorem V_mul_exceptional (g : Γ) (σ : Finset I → ℝ) (ℓ : Λ) :
    (M.V ℓ * fn M fun s => if σ (s ∆ M.mask ℓ) * σ s ≠ M.sgn g ℓ then 1 else 0) =
        M.V ℓ * proj M (exceptional M.toSyndromeData g σ ℓ) ∧
      M.V ℓ * proj M (exceptional M.toSyndromeData g σ ℓ) =
        proj M (exceptional M.toSyndromeData g σ ℓ) * M.V ℓ *
          proj M (exceptional M.toSyndromeData g σ ℓ) := by
  have h1 := V_mul_fn_exceptional M ℓ (b := fun s => σ (s ∆ M.mask ℓ) * σ s ≠ M.sgn g ℓ)
    fun s => by rw [symmDiff_symmDiff_cancel_right, mul_comm]
  have h2 : (fn M fun s => if Realizable M.syn (s ∆ M.mask ℓ) ∧
      σ (s ∆ M.mask ℓ) * σ s ≠ M.sgn g ℓ then 1 else 0) =
        proj M (exceptional M.toSyndromeData g σ ℓ) := by
    rw [proj_eq]
    congr 1
    funext s
    exact if_congr (by simp [exceptional]) rfl rfl
  have h3 : (fn M fun s => if σ (s ∆ M.mask ℓ) * σ s ≠ M.sgn g ℓ then 1 else 0) *
      proj M (exceptional M.toSyndromeData g σ ℓ) =
        proj M (exceptional M.toSyndromeData g σ ℓ) := by
    rw [← h2, fn_mul]
    congr 1
    funext s
    split_ifs <;> simp_all
  rw [h2] at h1
  have h4 : M.V ℓ * proj M (exceptional M.toSyndromeData g σ ℓ) =
      proj M (exceptional M.toSyndromeData g σ ℓ) * M.V ℓ *
        proj M (exceptional M.toSyndromeData g σ ℓ) := by
    conv_lhs => rw [← h3, ← mul_assoc, h1, mul_assoc, proj_mul_self]
  exact ⟨h1.trans h4.symm, h4⟩

variable [Fintype Λ]

/-- Conjugation of the Hamiltonian with the sign operator gives the Hamiltonian with the signs of
`g`, up to the exceptional parts of the terms. -/
theorem sign_conj_H (g : Γ) {σ : Finset I → ℝ} (hσ : ∀ s, σ s = 1 ∨ σ s = -1) :
    (fn M fun s => (σ s : ℂ)) * M.H * (fn M fun s => (σ s : ℂ)) = (scale M (M.sgn g)).H -
      ∑ ℓ, (2 * M.sgn g ℓ : ℂ) • (M.V ℓ * proj M (exceptional M.toSyndromeData g σ ℓ)) := by
  classical
  have hS := sign_mul_self M hσ
  have h0 : (fn M fun s => (σ s : ℂ)) * M.H0 * (fn M fun s => (σ s : ℂ)) = M.H0 := by
    rw [H0_eq, fn_comm, mul_assoc, hS, mul_one]
  have hK : (fn M fun s => (σ s : ℂ)) * M.K * (fn M fun s => (σ s : ℂ)) = M.K := by
    rw [← K_mul_fn, mul_assoc, hS, mul_one]
  rw [SyndromeModel.H, mul_add, mul_add, add_mul, add_mul, h0, hK, Finset.mul_sum, Finset.sum_mul,
    scale_H, ← add_sub_assoc', ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [sign_conj_V M hσ ℓ (M.sgn_eq g ℓ), (V_mul_exceptional M g σ ℓ).1]

/-- A bound for the expectations of the exceptional parts of all terms, in the model with the signs
of `g`, controls the change of the partition function under the reversal of these signs. -/
theorem partition_scale_le_of_terms {β : ℝ} (hβ : 0 ≤ β) (g : Γ)
    {σ : Finset I → ℝ} (hσ : ∀ s, σ s = 1 ∨ σ s = -1) {e : Λ → ℝ}
    (he : ∀ ℓ, ‖(NormedSpace.exp (-(β : ℂ) • (scale M (M.sgn g)).H) *
      (M.V ℓ * proj M (exceptional M.toSyndromeData g σ ℓ))).trace‖ ≤
        e ℓ * partition (scale M (M.sgn g)) β) :
    partition (scale M (M.sgn g)) β ≤ Real.exp (2 * β * ∑ ℓ, e ℓ) * partition M β := by
  set M' := scale M (M.sgn g) with hM'
  set S := fn M fun s => (σ s : ℂ) with hS
  have hSS : S * S = 1 := sign_mul_self M hσ
  have hSh : Sᴴ = S := fn_ofReal_isHermitian M σ
  set A := -(β : ℂ) • M'.H with hA
  set W : Λ → Matrix n n ℂ := fun ℓ =>
    M.V ℓ * proj M (exceptional M.toSyndromeData g σ ℓ) with hW
  set B := ∑ ℓ, ((2 * β * M.sgn g ℓ : ℝ) : ℂ) • W ℓ with hB
  have hAh : A.IsHermitian := isHermitian_neg_smul_H M' β
  have hAB : A + B = S * (-(β : ℂ) • M.H) * Sᴴ := by
    rw [hSh, mul_smul_comm, smul_mul_assoc, hS, sign_conj_H M g hσ, smul_sub, hA, hB,
      Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [smul_smul, ← neg_smul]
    congr 1
    push_cast
    ring
  have hBh : B.IsHermitian := by
    have h1 := (Matrix.isHermitian_mul_mul_conjTranspose S (isHermitian_neg_smul_H M β)).sub hAh
    rwa [← hAB, add_sub_cancel_left] at h1
  have hZ : (NormedSpace.exp (A + B)).trace.re = partition M β := by
    have h2 : Sᴴ * S = 1 := by rw [hSh, hSS]
    rw [hAB, exp_unitary_conj h2, trace_unitary_conj h2]
    rfl
  have hc : -(2 * β * ∑ ℓ, e ℓ) * (NormedSpace.exp A).trace.re ≤
      (NormedSpace.exp A * B).trace.re := by
    have h1 : ‖(NormedSpace.exp A * B).trace‖ ≤ 2 * β * (∑ ℓ, e ℓ) * partition M' β := by
      rw [hB, Finset.mul_sum, Matrix.trace_sum, Finset.mul_sum, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
      have h2 : ‖((2 * β * M.sgn g ℓ : ℝ) : ℂ)‖ = 2 * β := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        rcases M.sgn_eq g ℓ with h | h <;> simp [h]
      rw [mul_smul_comm, Matrix.trace_smul, norm_smul, h2, mul_assoc (2 * β)]
      exact mul_le_mul_of_nonneg_left (he ℓ) (by positivity)
    rw [neg_mul]
    exact (abs_le.1 ((Complex.abs_re_le_norm _).trans h1)).1
  have hfinal := peierls_bogoliubov hAh hBh hc
  rw [hZ, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hfinal
  exact hfinal

omit [Fintype Λ] in
/-- A change of the coupling constants by factors in `[-1, 1]` does not increase the terms. -/
theorem norm_scale_V_le {c : Λ → ℝ} (hc : ∀ ℓ, |c ℓ| ≤ 1) (ℓ : Λ) :
    ‖(scale M c).V ℓ‖ ≤ ‖M.V ℓ‖ := by
  change ‖(c ℓ : ℂ) • M.V ℓ‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hc ℓ)

end terms

section fields

variable {n I Λ₁ Λ₂ Γ r O : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
  [Fintype Λ₁] [Fintype Λ₂] [Fintype r] [Fintype O] [DecidableEq O] [Nonempty n] [Nonempty O]
  (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ) (F : ModeSystem r O) (u : Λ₂ → r → ℝ)
  {J a κ Cstar T β : ℝ} {d h : ℕ} (hJ : 0 ≤ J) (ha : 0 < a) (hκ : 0 < κ) (hT : 0 < T)
  (hTβ : T ≤ β) (hV : ∀ ℓ, ‖M.V (.inl ℓ)‖ ≤ J) (hW : ∀ j, ‖M.V (.inr j)‖ ≤ 1)
  (hu : ∀ j, ∑ s, ∑ j', |u j s * u j' s| / F.ω s ≤ J) (hmask : ∀ ℓ, (M.mask ℓ).card ≤ h)
  (hdeg : ∀ i, (Finset.univ.filter fun ℓ => i ∈ M.mask ℓ).card ≤ d)
  (hκJ : 16 * J * d * Real.exp (4 * h * T) ≤ κ)

include hJ ha hκ hT hTβ hV hW hu hmask hdeg hκJ

/-- The expectations of the exceptional parts of all terms, for a model that satisfies the
comparison. The terms may differ from those of the model by the factors `c ℓ`. -/
theorem norm_trace_exceptional_le {c : Λ₁ ⊕ Λ₂ → ℝ} (hc : ∀ ℓ, |c ℓ| ≤ 1)
    (hcomp : ∀ g, partition (scale ((scale M c).withFields F u) (M.sgn g)) β ≤
      Real.exp (a * β * (M.syn g).card) * partition ((scale M c).withFields F u) β)
    (g : Γ) (σ : Finset I → ℝ) {x : Λ₁ ⊕ Λ₂ → ℝ}
    (hx : ∀ μ, Admissible M.syn T (1 - a - κ) μ → ∀ ℓ,
      ∑ s ∈ exceptional M.toSyndromeData g σ ℓ, μ s ≤ x ℓ) (ℓ : Λ₁ ⊕ Λ₂) :
    ‖(NormedSpace.exp (-(β : ℂ) • ((scale M c).withFields F u).H) * ((M.withFields F u).V ℓ *
      proj (M.withFields F u) (exceptional M.toSyndromeData g σ ℓ))).trace‖ ≤
        2 * J * Real.exp (4 * h * T) * x ℓ * partition ((scale M c).withFields F u) β := by
  set N := scale M c with hN
  have hNV : ∀ ℓ, ‖N.V (.inl ℓ)‖ ≤ J := fun ℓ => (norm_scale_V_le M hc _).trans (hV ℓ)
  have hNW : ∀ j, ‖N.V (.inr j)‖ ≤ 1 := fun j => (norm_scale_V_le M hc _).trans (hW j)
  have hadm : Admissible M.syn T (1 - a - κ) (weight (N.withFields F u) β) :=
    admissible_weight_withFields N F u hJ ha hκ hT hTβ hNV hNW hu hmask hdeg hκJ hcomp
  set Z := partition (N.withFields F u) β with hZ
  have hZ0 : 0 < Z := partition_pos _ β
  rcases ℓ with ℓ | j
  · have h1 := norm_trace_exp_mul_le (isHermitian_neg_smul_H (N.withFields F u) β)
      (proj_isHermitian (M.withFields F u) (exceptional M.toSyndromeData g σ (.inl ℓ)))
      (proj_mul_self (M.withFields F u) _) ((M.withFields F u).V (.inl ℓ))
    have h2 : (M.withFields F u).V (.inl ℓ) *
        proj (M.withFields F u) (exceptional M.toSyndromeData g σ (.inl ℓ)) =
          proj (M.withFields F u) (exceptional M.toSyndromeData g σ (.inl ℓ)) *
            (M.withFields F u).V (.inl ℓ) *
              proj (M.withFields F u) (exceptional M.toSyndromeData g σ (.inl ℓ)) :=
      (V_mul_exceptional (M.withFields F u) g σ (.inl ℓ)).2
    have h3 : ‖(M.withFields F u).V (.inl ℓ)‖ ≤ J :=
      FieldWeight.norm_kronecker_one_le hJ (hV ℓ)
    have h4 := hx _ hadm (.inl ℓ)
    have h5 : 0 ≤ ∑ s ∈ exceptional M.toSyndromeData g σ (.inl ℓ),
        weight (N.withFields F u) β s := Finset.sum_nonneg fun s _ => hadm.nonneg s
    rw [sum_weight] at h4 h5
    rw [div_le_iff₀ hZ0] at h4
    have h6 : 0 ≤ (NormedSpace.exp (-(β : ℂ) • (N.withFields F u).H) *
        proj (M.withFields F u) (exceptional M.toSyndromeData g σ (.inl ℓ))).trace.re := by
      have h7 := mul_nonneg h5 hZ0.le
      rwa [div_mul_cancel₀ _ hZ0.ne'] at h7
    have h8 : 1 ≤ Real.exp (4 * h * T) := Real.one_le_exp (by positivity)
    have h9 : 0 ≤ x (.inl ℓ) * Z := h6.trans h4
    rw [h2]
    refine h1.trans ?_
    calc _ ≤ J * (x (.inl ℓ) * Z) := mul_le_mul h3 h4 h6 hJ
      _ ≤ 2 * Real.exp (4 * h * T) * (J * (x (.inl ℓ) * Z)) :=
          le_mul_of_one_le_left (mul_nonneg hJ h9) (by linarith)
      _ = _ := by ring
  · have h1 : (M.withFields F u).V (.inr j) *
        proj (M.withFields F u) (exceptional M.toSyndromeData g σ (.inr j)) =
          (M.V (.inr j) * ∑ s ∈ exceptional M.toSyndromeData g σ (.inr j), N.P s) ⊗ₖ
            F.field (u j) := by
      have h2 : proj (M.withFields F u) (exceptional M.toSyndromeData g σ (.inr j)) =
          (∑ s ∈ exceptional M.toSyndromeData g σ (.inr j), N.P s) ⊗ₖ (1 : Matrix O O ℂ) :=
        (sum_mem_kronecker_one _ _).symm
      rw [h2]
      change (M.V (.inr j) ⊗ₖ F.field (u j)) * _ = _
      rw [← Matrix.mul_kronecker_mul, mul_one]
    rw [h1]
    exact norm_trace_field_term_le N F u hJ ha hκ hT hTβ hNV hNW hu hmask hdeg hκJ hcomp
      (fun μ h => hx μ h (.inr j)) j (hW j) (hmask (.inr j)) (M.V_mul_P (.inr j))

variable (hCJ : 8 * J * Cstar * Real.exp (4 * h * T) ≤ a)
  (hgauge : M.GaugeBound T (1 - a - κ) Cstar)

include hCJ hgauge

/-- If the comparison holds for the model with the signs of `g`, then the strict comparison holds
for `g` and the original model. -/
theorem partition_scale_withFields_lt {g : Γ} (hg : (M.syn g).Nonempty)
    (hcomp : ∀ g', partition (scale ((scale M (M.sgn g)).withFields F u) (M.sgn g')) β ≤
      Real.exp (a * β * (M.syn g').card) * partition ((scale M (M.sgn g)).withFields F u) β) :
    partition (scale (M.withFields F u) (M.sgn g)) β <
      Real.exp (a * β * (M.syn g).card) * partition (M.withFields F u) β := by
  have hβ : 0 < β := hT.trans_le hTβ
  obtain ⟨σ, hσ, x, -, hx, hμ⟩ := hgauge g hg
  have hsgn : ∀ ℓ, |M.sgn g ℓ| ≤ 1 := fun ℓ => by rcases M.sgn_eq g ℓ with h | h <;> simp [h]
  have hterm := norm_trace_exceptional_le M F u hJ ha hκ hT hTβ hV hW hu hmask hdeg hκJ hsgn hcomp
    g σ fun μ h ℓ => hμ μ h ℓ
  have hle := partition_scale_le_of_terms (M.withFields F u) hβ.le g hσ
    (e := fun ℓ => 2 * J * Real.exp (4 * h * T) * x ℓ) fun ℓ => by
      have h1 := hterm ℓ
      rw [← SyndromeModel.scale_withFields] at h1
      exact h1
  refine hle.trans_lt (mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 ?_) (partition_pos _ β))
  have hcard : (0 : ℝ) < (M.syn g).card := by exact_mod_cast hg.card_pos
  have h1 : 0 < β * (M.syn g).card := mul_pos hβ hcard
  have h2 : 0 ≤ 2 * J * Real.exp (4 * h * T) := by positivity
  rw [← Finset.mul_sum]
  calc 2 * β * (2 * J * Real.exp (4 * h * T) * ∑ ℓ, x ℓ)
      ≤ 2 * β * (2 * J * Real.exp (4 * h * T) * (Cstar * (M.syn g).card)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx h2) (by positivity)
    _ = 8 * J * Cstar * Real.exp (4 * h * T) * (β * (M.syn g).card) / 2 := by ring
    _ ≤ a * (β * (M.syn g).card) / 2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCJ h1.le) two_pos.le
    _ < a * β * (M.syn g).card := by
        have := mul_pos ha h1
        linarith

/-- The comparison holds for all strengths `t ∈ [0, 1]` of the local terms. -/
theorem comparison_withFields {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Comparison (M.withFields F u) a β t := by
  have hβ : 0 < β := hT.trans_le hTβ
  have hzero : Comparison (M.withFields F u) a β 0 := fun χ _ g => by
    simp only [zero_mul]
    refine le_mul_of_one_le_left (partition_pos _ β).le (Real.one_le_exp ?_)
    positivity
  have hopen : ∀ t ∈ {t : ℝ | Comparison (M.withFields F u) a β t} ∩ Set.Ico 0 1,
      {t : ℝ | Comparison (M.withFields F u) a β t} ∈ 𝓝[>] t := by
    rintro t ⟨htS, ht0, ht1⟩
    refine mem_nhdsWithin_of_mem_nhds
      (eventually_comparison (M.withFields F u) fun χ hχ g hg => ?_)
    have hc : ∀ ℓ, |t * χ ℓ| ≤ 1 := fun ℓ => by
      have h1 : |χ ℓ| = 1 := by rcases hχ ℓ with h | h <;> simp [h]
      rw [abs_mul, h1, mul_one, abs_of_nonneg ht0]
      exact ht1.le
    have hχg : (fun ℓ => χ ℓ * M.sgn g ℓ) ∈ signs (Λ₁ ⊕ Λ₂) := fun ℓ => by
      rcases hχ ℓ with h | h <;> rcases M.sgn_eq g ℓ with h' | h' <;> simp [h, h']
    have hcomp : ∀ g', partition (scale
        ((scale (scale M fun ℓ => t * χ ℓ) (M.sgn g)).withFields F u) (M.sgn g')) β ≤
          Real.exp (a * β * (M.syn g').card) *
            partition ((scale (scale M fun ℓ => t * χ ℓ) (M.sgn g)).withFields F u) β := by
      intro g'
      have h1 : partition (scale (M.withFields F u) fun ℓ => t * (χ ℓ * M.sgn g ℓ) * M.sgn g' ℓ) β ≤
          Real.exp (a * β * (M.syn g').card) *
            partition (scale (M.withFields F u) fun ℓ => t * (χ ℓ * M.sgn g ℓ)) β := htS _ hχg g'
      simp only [← SyndromeModel.scale_withFields, scale_scale]
      simpa only [mul_assoc] using h1
    have h2 := partition_scale_withFields_lt (scale M fun ℓ => t * χ ℓ) F u hJ ha hκ hT hTβ
      (fun ℓ => (norm_scale_V_le M hc _).trans (hV ℓ))
      (fun j => (norm_scale_V_le M hc _).trans (hW j)) hu hmask hdeg hκJ hCJ hgauge hg hcomp
    rw [← SyndromeModel.scale_withFields, scale_scale] at h2
    exact h2
  exact ((isClosed_comparison (M.withFields F u) a β).inter
    isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin hzero hopen ht

end fields

end FieldComparison

variable {n I Λ₁ Λ₂ Γ r O : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
  [Fintype Λ₁] [Fintype Λ₂] [Fintype r] [Fintype O] [DecidableEq O]

/-- **The comparison of partition functions.** The reversal of the signs of `g` changes the
partition function of a syndrome model with fields by at most the factor `exp (a β |syn g|)`. -/
theorem partition_scale_withFields_le [Nonempty n] [Nonempty O]
    (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ)
    (F : ModeSystem r O) (u : Λ₂ → r → ℝ) {J a κ Cstar T β : ℝ} {d h : ℕ} (hJ : 0 ≤ J)
    (ha : 0 < a) (hκ : 0 < κ) (hT : 0 < T) (hTβ : T ≤ β) (hV : ∀ ℓ, ‖M.V (.inl ℓ)‖ ≤ J)
    (hW : ∀ j, ‖M.V (.inr j)‖ ≤ 1) (hu : ∀ j, ∑ s, ∑ j', |u j s * u j' s| / F.ω s ≤ J)
    (hmask : ∀ ℓ, (M.mask ℓ).card ≤ h)
    (hdeg : ∀ i, (Finset.univ.filter fun ℓ => i ∈ M.mask ℓ).card ≤ d)
    (hκJ : 16 * J * d * Real.exp (4 * h * T) ≤ κ)
    (hCJ : 8 * J * Cstar * Real.exp (4 * h * T) ≤ a)
    (hgauge : M.GaugeBound T (1 - a - κ) Cstar) (g : Γ) :
    Window.partition (Window.scale (M.withFields F u) (M.sgn g)) β ≤
      Real.exp (a * β * (M.syn g).card) * Window.partition (M.withFields F u) β := by
  have h1 : Window.partition (Window.scale (M.withFields F u) fun ℓ => 1 * 1 * M.sgn g ℓ) β ≤
      Real.exp (a * β * (M.syn g).card) *
        Window.partition (Window.scale (M.withFields F u) fun _ => 1 * 1) β :=
    FieldComparison.comparison_withFields M F u hJ ha hκ hT hTβ hV hW hu hmask hdeg hκJ hCJ hgauge
      (Set.right_mem_Icc.2 zero_le_one) (fun _ => 1) (fun _ => Or.inl rfl) g
  simpa only [one_mul, Window.scale_one] using h1

end SharedBath
