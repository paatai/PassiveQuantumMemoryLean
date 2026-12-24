import SharedBath.FieldWeight
import SharedBath.WindowGauge
import SharedBath.FieldWindow

/-!
# Terms with fields in the Gibbs state

Let `M.withFields F u` be a syndrome model coupled to modes. We assume the comparison of partition
functions for all Pauli operators `g`, that is, the reversal of the signs of `g` changes the
partition function by at most the factor `exp (a β |syn g|)`. Then the window bound holds for all
words of contractions (`eventually_windowAt`), and this has two consequences.

* `admissible_weight_withFields`: the Gibbs weight of the model with fields is admissible.
* `norm_trace_field_term_le`: let `S₀` be a set of syndromes whose probability is at most `x` for
  every admissible weight. Then the expectation of a term with a field, restricted to the syndromes
  in `S₀`, is at most `2 J exp (4 h T) x`.

In the second statement the field is first removed from the trace. This costs one further insertion
in the word, and the traces of the resulting words define admissible weights on the syndromes.
-/

noncomputable section

namespace SharedBath.FieldTerm

open scoped Matrix Kronecker symmDiff Matrix.Norms.L2Operator Topology
open Filter Window FieldWeight

/-- An estimate with an arbitrarily small error. -/
theorem le_of_forall_error {x : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ η, 0 < η → x ≤ f η) :
    x ≤ f 0 :=
  ge_of_tendsto (hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall h)

/-- The word without insertions is the heat kernel at the inverse temperature `β`. -/
theorem heat_pow {n I Λ Γ : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
    [Fintype Λ] (M : SyndromeModel n I Λ Γ) (β : ℝ) (p : ℕ) :
    heat M β p ^ 2 ^ (p + 1) = NormedSpace.exp (-(β : ℂ) • M.H) := by
  rw [heat, ← Matrix.exp_nsmul, nsmul_div]

variable {n I Λ₁ Λ₂ Γ r O : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
  [Fintype r] [Fintype O] [DecidableEq O]

/-- The projection `D v` of the model with fields acts trivially on the modes. -/
theorem withFields_D (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ) (F : ModeSystem r O) (u : Λ₂ → r → ℝ)
    (v : Finset I) : (M.withFields F u).D v = M.D v ⊗ₖ (1 : Matrix O O ℂ) :=
  (sum_mem_kronecker_one _ _).symm

variable [Fintype Λ₁] [Fintype Λ₂] [Nonempty n] [Nonempty O]
  (M : SyndromeModel n I (Λ₁ ⊕ Λ₂) Γ) (F : ModeSystem r O) (u : Λ₂ → r → ℝ)
  {J a κ T β : ℝ} {d h : ℕ} (hJ : 0 ≤ J) (ha : 0 < a) (hκ : 0 < κ) (hT : 0 < T) (hTβ : T ≤ β)
  (hV : ∀ ℓ, ‖M.V (.inl ℓ)‖ ≤ J) (hW : ∀ j, ‖M.V (.inr j)‖ ≤ 1)
  (hu : ∀ j, ∑ s, ∑ j', |u j s * u j' s| / F.ω s ≤ J) (hmask : ∀ ℓ, (M.mask ℓ).card ≤ h)
  (hdeg : ∀ i, (Finset.univ.filter fun ℓ => i ∈ M.mask ℓ).card ≤ d)
  (hκJ : 16 * J * d * Real.exp (4 * h * T) ≤ κ)
  (hcomp : ∀ g, partition (scale (M.withFields F u) (M.sgn g)) β ≤
    Real.exp (a * β * (M.syn g).card) * partition (M.withFields F u) β)

include hJ ha hκ hT hTβ hV hW hu hmask hdeg hκJ hcomp

/-- For a large number of slots the window bound for words of contractions holds for all Pauli
operators at once, because there are only finitely many flip sets. -/
theorem eventually_windowAt {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : ℕ in atTop, WindowAt M (heat (M.withFields F u) β p) T (1 - a - κ)
      ((1 + η) * partition (M.withFields F u) β) p := by
  have h1 : ∀ v : Finset I, ∀ᶠ p : ℕ in atTop, ∀ g, M.syn g = v →
      ∀ (w : List (Slot n O)) (ts : List ℕ), w.length = 2 ^ (p + 1) →
        List.Forall₂ (Contraction M) w ts → ∀ q, q ⊆ v →
          ‖(word (heat (M.withFields F u) β p) w *
            (M.D (v \ q) ⊗ₖ (1 : Matrix O O ℂ))).trace‖ ≤
              (1 + η) * partition (M.withFields F u) β *
                Real.exp (-T * ((1 - a - κ) * v.card - 2 * q.card) + 2 * T * ts.sum) := by
    intro v
    by_cases hv : ∃ g, M.syn g = v
    · obtain ⟨g, rfl⟩ := hv
      filter_upwards [norm_trace_word_window_le M F u hJ ha hκ hT hTβ hV hW hu hmask hdeg hκJ g
        (hcomp g) hη] with p hp g' _ w ts hw hts q hq
      have h2 := hp w (ts.map fun t => ((1 : ℝ), t)) hw
        (List.forall₂_map_right_iff.2 (hts.imp fun S t h => h.plain)) q hq
      have h3 : ((ts.map fun t => ((1 : ℝ), t)).map Prod.fst).prod = 1 := by
        rw [List.map_map]
        refine List.prod_eq_one fun x hx => ?_
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
        rfl
      have h4 : (ts.map fun t => ((1 : ℝ), t)).map Prod.snd = ts := by simp
      rwa [h3, h4, one_mul, ← mul_assoc] at h2
    · exact Eventually.of_forall fun p g hg => (hv ⟨g, hg⟩).elim
  filter_upwards [eventually_all.2 h1] with p hp g
  exact hp (M.syn g) g rfl

/-- The Gibbs weight of the model with fields is admissible. -/
theorem admissible_weight_withFields :
    Admissible M.syn T (1 - a - κ) (weight (M.withFields F u) β) := by
  refine admissible_weight (M.withFields F u) fun g q hq => ?_
  have h1 : ∀ η : ℝ, 0 < η →
      (Matrix.trace (NormedSpace.exp (-(β : ℂ) • (M.withFields F u).H) *
        (M.withFields F u).D (M.syn g \ q))).re ≤
          (1 + η) * partition (M.withFields F u) β *
            Real.exp (-T * ((1 - a - κ) * (M.syn g).card - 2 * q.card)) := by
    intro η hη
    obtain ⟨p, hp⟩ := (eventually_windowAt M F u hJ ha hκ hT hTβ hV hW hu hmask hdeg hκJ hcomp
      hη).exists
    have h2 := hp g (List.replicate (2 ^ (p + 1)) emptySlot) (List.replicate (2 ^ (p + 1)) 0)
      List.length_replicate (forall₂_replicate contraction_emptySlot _) q hq
    rw [word_replicate_emptySlot, heat_pow, ← withFields_D M F u, List.sum_replicate, smul_zero,
      Nat.cast_zero, mul_zero, add_zero] at h2
    exact (Complex.re_le_norm _).trans h2
  have h2 := le_of_forall_error (by fun_prop) h1
  rw [add_zero, one_mul, mul_comm] at h2
  exact h2

/-- The expectation of a term with a field, restricted to a set `S₀` of syndromes, is small if every
admissible weight gives a small probability to `S₀`. -/
theorem norm_trace_field_term_le {S₀ : Finset (Finset I)} {x : ℝ}
    (hx : ∀ μ, Admissible M.syn T (1 - a - κ) μ → ∑ s ∈ S₀, μ s ≤ x) (j : Λ₂)
    {X : Matrix n n ℂ} (hX : ‖X‖ ≤ 1) {t : Finset I} (ht : t.card ≤ h)
    (hXP : ∀ s, X * M.P s = M.P (s ∆ t) * X) :
    ‖(NormedSpace.exp (-(β : ℂ) • (M.withFields F u).H) *
      ((X * ∑ s ∈ S₀, M.P s) ⊗ₖ F.field (u j))).trace‖ ≤
        2 * J * Real.exp (4 * h * T) * x * partition (M.withFields F u) β := by
  have hβ : 0 < β := hT.trans_le hTβ
  set Z := partition (M.withFields F u) β with hZdef
  have hZ : 0 < Z := partition_pos _ β
  have hx0 : 0 ≤ x := by
    have h1 : Admissible M.syn T (1 - a - κ) fun _ => 0 :=
      ⟨fun _ => le_rfl, fun _ h => absurd rfl h, by simp, fun g q _ => by
        simpa using (Real.exp_pos _).le⟩
    simpa using hx _ h1
  set Q := ∑ s ∈ S₀, M.P s with hQ
  have hQ1 : ‖Q‖ ≤ 1 := by
    have h1 : Q = fn M fun s => if s ∈ S₀ then 1 else 0 := by
      simp only [fn, ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter, hQ]
    rw [h1]
    exact norm_fn_le M zero_le_one fun s => by split_ifs <;> simp
  have hXQ : ‖X * Q‖ ≤ 1 := (norm_mul_le _ _).trans (mul_le_one_of_le hX (norm_nonneg _) hQ1)
  have key : ∀ η : ℝ, 0 < η →
      ‖(NormedSpace.exp (-(β : ℂ) • (M.withFields F u).H) * ((X * Q) ⊗ₖ F.field (u j))).trace‖ ≤
        2 * (J + η) * ((1 + η) * Z * Real.exp (4 * h * T) * x) + η * Z := by
    intro η hη
    obtain ⟨p, hp1, hp2⟩ := ((eventually_windowAt M F u hJ ha hκ hT hTβ hV hW hu hmask hdeg hκJ
      hcomp hη).and (norm_trace_field_mul_word_le M F u hβ hη)).exists
    set E := heat (M.withFields F u) β p with hE
    set B := (1 + η) * Z * Real.exp (4 * h * T) * x with hB
    have hZη : 0 < (1 + η) * Z := by positivity
    have hEZ : schatten p E ^ 2 ^ (p + 1) ≤ (1 + η) * Z := by
      rw [hE, heat, schatten_heat_pow]
      exact le_mul_of_one_le_left hZ.le (by linarith)
    have h1 := hp2 (List.replicate (2 ^ (p + 1)) emptySlot) (List.replicate (2 ^ (p + 1)) 1)
      List.length_replicate (forall₂_replicate (weight_emptySlot p E) _) (fun _ => X * Q) 1
      (fun _ => hXQ) j B ?_
    · rw [List.prod_replicate, one_pow, one_mul, one_mul, word_replicate_emptySlot, hE, heat_pow,
        ← Matrix.kronecker_one, mul_assoc, Matrix.trace_mul_comm, mul_assoc,
        ← Matrix.mul_kronecker_mul, mul_one, one_mul] at h1
      refine h1.trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) _)
      linarith [hu j]
    · intro j' v' χ hv'
      obtain ⟨ts, h2, h3, h4⟩ := exists_contraction_of_inserted (hW j') (M.V_mul_P (.inr j')) hv'
      have hm : ts.sum + t.card ≤ 2 * h := by
        have := hmask (.inr j')
        omega
      have h5 := hx _ (admissible_word hT.le hZη hEZ hp1 h2 h3 hX hXP hm)
      have h6 : 2 * T * ((2 * h : ℕ) : ℝ) = 4 * h * T := by
        push_cast
        ring
      rw [h6, ← Finset.sum_div, div_le_iff₀ (by positivity)] at h5
      have h7 : (word E v' * Matrix.blockDiagonal ((fun _ => X * Q) ∘ χ)).trace =
          ∑ s ∈ S₀, (word E v' * ((X * M.P s) ⊗ₖ (1 : Matrix O O ℂ))).trace := by
        have h8 : Matrix.blockDiagonal ((fun _ : O => X * Q) ∘ χ) =
            (X * Q) ⊗ₖ (1 : Matrix O O ℂ) := (Matrix.kronecker_one _).symm
        rw [h8, hQ, Finset.mul_sum, sum_mem_kronecker_one, Finset.mul_sum, Matrix.trace_sum]
      rw [h7]
      refine (norm_sum_le _ _).trans (h5.trans_eq ?_)
      rw [hB]
      ring
  have h1 := le_of_forall_error (by fun_prop) key
  rw [add_zero, add_zero, one_mul, zero_mul, add_zero] at h1
  refine h1.trans_eq ?_
  ring

end SharedBath.FieldTerm
