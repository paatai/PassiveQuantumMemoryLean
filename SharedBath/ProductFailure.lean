import SharedBath.Checks
import SharedBath.ClockCoupling
import SharedBath.ClockDynamics
import SharedBath.ClockParameters
import SharedBath.ClockWeights
import SharedBath.Depolarization

/-!
# Failure for a product of thermal states

This file proves Theorem 4 of the note, `SharedBath.product_state_failure`. The baths are the clock
models of `SharedBath/ClockModel.lean`. At the time `ClockData.time` the four branches have applied
the four logical Pauli operators with nearly equal probability, so that the channel is close to a
replacement channel.
-/

noncomputable section

namespace SharedBath

open scoped ENNReal Topology Matrix.Norms.L2Operator Kronecker Matrix
open Filter

namespace ProductFailure

/-- The coupling without terms to a one-dimensional bath. It is used for small systems. -/
def trivialCoupling (k R d₀ : ℕ) : Coupling k Unit Empty R d₀ where
  HB := 0
  HB_hermitian := Matrix.isHermitian_zero
  V := Empty.elim
  V_hermitian i := i.elim
  corner := Empty.elim
  side := Empty.elim
  one_le_side i := i.elim
  side_le i := i.elim
  supported i := i.elim
  multiplicity x := by simp

theorem diamondNorm_nonneg {m : Type} [Fintype m] [DecidableEq m]
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix m m ℂ) : 0 ≤ diamondNorm Φ :=
  (TraceNorm.traceNorm_nonneg _).trans
    ((isLUB_diamondNorm Φ).1 ⟨0, 0, by simp [TraceNorm.traceNorm_zero], rfl⟩)

theorem H0_isHermitian (k : ℕ) : (H0 k).IsHermitian := by
  rw [Matrix.IsHermitian, H0, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ => (Q_isHermitian k j).eq

theorem le_siteCount (k : ℕ) : k + 1 ≤ siteCount k := by
  have h2 : k + 1 ≤ sideLength k := by
    rw [sideLength_eq]
    refine le_trans ?_ (Nat.pow_le_pow_left (show 2 ≤ 5400000000000000000000000 by norm_num) _)
    exact le_trans (by omega) (Nat.lt_two_pow_self (n := 2 * k + 4)).le
  exact h2.trans (Nat.le_self_pow (by norm_num) _)

variable {k : ℕ} (Y : ClockData k)

/-- The number of steps is at most a polynomial in the number of qubits and in `κ`. -/
theorem len_le {h : ℕ} (hi : Y.idle = Y.κ ^ 4)
    (hr : Y.ramp = 8 * h * (qubitCount k + Y.κ) * Y.κ) :
    Y.len ≤ (8 * h + 3) * (qubitCount k + Y.κ) ^ 4 := by
  set x := qubitCount k + Y.κ with hx
  have h1 : 1 ≤ x := by have := Y.κ_pos; omega
  have h2 : Y.κ ≤ x := by omega
  have h3 : qubitCount k ≤ x := by omega
  have h4 : Y.κ ^ 4 ≤ x ^ 4 := Nat.pow_le_pow_left h2 4
  have h5 : x * Y.κ ≤ x ^ 4 := by
    calc x * Y.κ ≤ x * x := Nat.mul_le_mul_left _ h2
      _ = x ^ 2 := by ring
      _ ≤ x ^ 4 := Nat.pow_le_pow_right h1 (by norm_num)
  have h6 : x ≤ x ^ 4 := Nat.le_self_pow (by norm_num) _
  have h7 : 8 * h * x * Y.κ = 8 * h * (x * Y.κ) := by ring
  have h8 : 8 * h * (x * Y.κ) ≤ 8 * h * x ^ 4 := Nat.mul_le_mul_left _ h5
  simp only [ClockData.len, hi, hr]
  rw [h7]
  calc Y.κ ^ 4 + 8 * h * (x * Y.κ) + qubitCount k + Y.κ ^ 4
      ≤ x ^ 4 + 8 * h * x ^ 4 + x ^ 4 + x ^ 4 := by omega
    _ = (8 * h + 3) * x ^ 4 := by ring

/-- The dimension of the bath is at most a polynomial in the number of qubits and in `κ`. -/
theorem card_bath_le {h : ℕ} (hi : Y.idle = Y.κ ^ 4) (hh : Y.h = h)
    (hr : Y.ramp = 8 * h * (qubitCount k + Y.κ) * Y.κ) :
    Fintype.card Y.Bath ≤ 4 * (8 * h + 4) * (18 * h + 1) * (qubitCount k + Y.κ) ^ 6 := by
  have h0 := len_le Y hi hr
  set x := qubitCount k + Y.κ with hx
  have h1 : 1 ≤ x := by have := Y.κ_pos; omega
  have h2 : Y.κ ≤ x := by omega
  have h3 : qubitCount k ≤ x := by omega
  have h4 : Y.bound ≤ 9 * h * x ^ 2 := by
    simp only [ClockData.bound, hr, hh]
    have h5 : x * Y.κ ≤ x ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ h2
    have h6 : Y.κ * qubitCount k ≤ x ^ 2 := by rw [sq]; exact Nat.mul_le_mul h2 h3
    calc 8 * h * x * Y.κ + Y.κ * h * qubitCount k
        = 8 * h * (x * Y.κ) + h * (Y.κ * qubitCount k) := by ring
      _ ≤ 8 * h * x ^ 2 + h * x ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h5) (Nat.mul_le_mul_left _ h6)
      _ = 9 * h * x ^ 2 := by ring
  have h7 : 1 ≤ x ^ 2 := Nat.one_le_pow _ _ h1
  have h8 : 1 ≤ x ^ 4 := Nat.one_le_pow _ _ h1
  have h9 : Fintype.card Y.Bath = 4 * ((Y.len + 1) * (2 * Y.bound + 1)) := by
    simp only [ClockData.Bath, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, ZMod.card]
  rw [h9]
  calc 4 * ((Y.len + 1) * (2 * Y.bound + 1))
      ≤ 4 * (((8 * h + 3) * x ^ 4 + x ^ 4) * (2 * (9 * h * x ^ 2) + x ^ 2)) := by
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    _ = 4 * (8 * h + 4) * (18 * h + 1) * x ^ 6 := by ring

theorem le_card_bath : Y.κ ≤ Y.idle + 1 → Y.κ ≤ Fintype.card Y.Bath := by
  intro h0
  have h9 : Fintype.card Y.Bath = 4 * ((Y.len + 1) * (2 * Y.bound + 1)) := by
    simp only [ClockData.Bath, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, ZMod.card]
  rw [h9]
  have h1 : Y.idle ≤ Y.len := by simp only [ClockData.len]; omega
  nlinarith [Nat.zero_le (Y.len * Y.bound), Nat.zero_le Y.bound]

/-- `x ^ 6 * exp (-x) ≤ 5040 / x`. -/
theorem pow_mul_exp_neg_le {x : ℝ} (hx : 0 < x) : x ^ 6 * Real.exp (-x) ≤ 5040 / x := by
  have h1 := Real.pow_div_factorial_le_exp x hx.le 7
  have h2 : ((Nat.factorial 7 : ℕ) : ℝ) = 5040 := by norm_num [Nat.factorial]
  rw [h2, div_le_iff₀ (by norm_num)] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos x) hx]
  calc x ^ 6 * x = x ^ 7 := by ring
    _ ≤ Real.exp x * 5040 := h1
    _ = 5040 * Real.exp x := by ring

theorem mul_exp_neg_le {x : ℝ} (hx : 0 < x) : x * Real.exp (-x) ≤ 2 / x := by
  have h1 := Real.pow_div_factorial_le_exp x hx.le 2
  have h2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [h2, div_le_iff₀ (by norm_num)] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos x) hx]
  calc x * x = x ^ 2 := by ring
    _ ≤ Real.exp x * 2 := h1
    _ = 2 * Real.exp x := by ring

/-- The error of the clock model is at most a constant divided by `κ`. -/
theorem error_le {β A n κ D i : ℝ} (hβ : 750 ≤ β) (hA : 0 ≤ A) (hn : 0 ≤ n) (hκ : 1 ≤ κ)
    (hi : i = κ ^ 4) (hD : D ≤ A * (n + κ) ^ 6) (hκD : κ ≤ D) :
    (8 * Real.exp β * κ ^ 2 + D * (Real.exp (-(β * (3 * (n + κ) - 1))) + Real.exp (-(β * D)))) /
        (4 * (i + 1)) + Real.exp (-(β * κ / 2)) ≤
      (2 * Real.exp β + 5040 * A + 3) / κ := by
  have hκ0 : 0 < κ := by linarith
  have hD0 : 0 < D := by linarith
  have hx0 : 0 < n + κ := by linarith
  have hi1 : 1 ≤ 4 * (i + 1) := by rw [hi]; nlinarith [pow_pos hκ0 4]
  have hi0 : 0 < 4 * (i + 1) := by linarith
  have h1 : 8 * Real.exp β * κ ^ 2 / (4 * (i + 1)) ≤ 2 * Real.exp β / κ := by
    rw [div_le_div_iff₀ hi0 hκ0, hi]
    have h2 : κ ^ 3 ≤ κ ^ 4 := pow_le_pow_right₀ hκ (by norm_num)
    have h3 := Real.exp_pos β
    nlinarith
  have h2 : D * Real.exp (-(β * (3 * (n + κ) - 1))) ≤ 5040 * A / κ := by
    calc D * Real.exp (-(β * (3 * (n + κ) - 1)))
        ≤ A * (n + κ) ^ 6 * Real.exp (-(n + κ)) := by
          refine mul_le_mul hD (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
          nlinarith
      _ = A * ((n + κ) ^ 6 * Real.exp (-(n + κ))) := by ring
      _ ≤ A * (5040 / (n + κ)) := mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le hx0) hA
      _ ≤ A * (5040 / κ) := by
          refine mul_le_mul_of_nonneg_left ?_ hA
          exact div_le_div_of_nonneg_left (by norm_num) hκ0 (by linarith)
      _ = 5040 * A / κ := by ring
  have h3 : D * Real.exp (-(β * D)) ≤ 2 / κ := by
    calc D * Real.exp (-(β * D)) ≤ D * Real.exp (-D) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hD0.le
          nlinarith
      _ ≤ 2 / D := mul_exp_neg_le hD0
      _ ≤ 2 / κ := div_le_div_of_nonneg_left (by norm_num) hκ0 hκD
  have h4 : Real.exp (-(β * κ / 2)) ≤ 1 / κ := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le hκ0 ?_
    have := Real.add_one_le_exp (β * κ / 2)
    nlinarith
  have h5 : D * (Real.exp (-(β * (3 * (n + κ) - 1))) + Real.exp (-(β * D))) / (4 * (i + 1)) ≤
      5040 * A / κ + 2 / κ := by
    refine (div_le_self (by positivity) hi1).trans ?_
    rw [mul_add]
    exact add_le_add h2 h3
  calc _ = 8 * Real.exp β * κ ^ 2 / (4 * (i + 1)) +
        D * (Real.exp (-(β * (3 * (n + κ) - 1))) + Real.exp (-(β * D))) / (4 * (i + 1)) +
          Real.exp (-(β * κ / 2)) := by rw [add_div]
    _ ≤ 2 * Real.exp β / κ + (5040 * A / κ + 2 / κ) + 1 / κ := add_le_add (add_le_add h1 h5) h4
    _ = _ := by ring

end ProductFailure

open ProductFailure

/-- The clock model of one system, with all its bounds. -/
theorem exists_product_failure (K : LocalCleaners) : ∃ R d₀ C k₀ : ℕ, ∀ β : ℝ, 750 ≤ β → ∃ A : ℝ,
    ∀ k : ℕ, ∃ (b ι : Type) (_ : Fintype b) (_ : DecidableEq b) (_ : Nonempty b) (_ : Fintype ι)
      (c : Coupling k b ι R d₀) (t : ℝ),
      (∀ i, ‖c.V i‖ ≤ 2 / (k + 1)) ∧ (∀ i, partialTraceLeft (c.V i) = 0) ∧
      (0 ≤ t ∧ t ≤ C * (siteCount k : ℝ) ^ 6) ∧ Fintype.card b ≤ C * siteCount k ^ 6 ∧
      (k₀ ≤ k → ∀ (G : Type) [Fintype G] [DecidableEq G] (fac : LogicalFactorization K k G),
        diamondNorm (productChannel fac c (ENNReal.ofReal β) t -
          replacement (gibbs (H0 k) (ENNReal.ofReal β))) ≤ A / (k + 1)) := by
  obtain ⟨R, d₀, hc⟩ := ClockData.exists_coupling
  obtain ⟨h, k₀, hh, hY⟩ := ClockData.exists_params
  set A : ℕ := 4 * (8 * h + 4) * (18 * h + 1) with hA
  set q : ℕ := qCodeBDL + 1 with hq
  refine ⟨R, d₀, A * q ^ 6 + 2 * (8 * h + 3) * q ^ 4, k₀, fun β hβ =>
    ⟨2 * (2 * Real.exp β + 5040 * A + 3), fun k => ?_⟩⟩
  have hN : k + 1 ≤ siteCount k := le_siteCount k
  have hN1 : 1 ≤ siteCount k := by omega
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith [Nat.zero_le h]
  by_cases hk : k₀ ≤ k
  · obtain ⟨Y, hκ, hi, hYh, hr⟩ := hY k hk
    obtain ⟨c, hHB, hV, hVn, hVt⟩ := hc k Y
    have hκ' : (Y.κ : ℝ) = k + 1 := by rw [hκ]; push_cast; rfl
    have hi' : Y.idle = Y.κ ^ 4 := by rw [hi, hκ]
    have hr' : Y.ramp = 8 * h * (qubitCount k + Y.κ) * Y.κ := by rw [hr, hκ]
    have hx : qubitCount k + Y.κ ≤ q * siteCount k := by
      have h1 := qubitCount_le k
      rw [hκ, hq, add_mul, one_mul]
      omega
    have hcard := card_bath_le Y hi' hYh hr'
    have hlen := len_le Y hi' hr'
    have hH : c.hamiltonian = Y.hamiltonian := by
      rw [Coupling.hamiltonian, ClockData.hamiltonian, hHB, hV]
    refine ⟨Y.Bath, Y.Label, inferInstance, inferInstance, inferInstance, inferInstance, c, Y.time,
      fun i => by rw [← hκ']; exact hVn i, hVt, ?_, ?_, ?_⟩
    · have h1 : (0 : ℝ) ≤ Y.time := by unfold ClockData.time; positivity
      have h2 : Y.len * Y.κ ≤ (8 * h + 3) * q ^ 4 * siteCount k ^ 6 := by
        calc Y.len * Y.κ ≤ ((8 * h + 3) * (q * siteCount k) ^ 4) * siteCount k := by
              refine Nat.mul_le_mul (hlen.trans ?_) (by omega)
              exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx 4)
          _ = (8 * h + 3) * q ^ 4 * siteCount k ^ 5 := by ring
          _ ≤ (8 * h + 3) * q ^ 4 * siteCount k ^ 6 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by norm_num))
      have h3 : (Y.len : ℝ) * Y.κ ≤ (8 * h + 3) * q ^ 4 * (siteCount k : ℝ) ^ 6 := by
        exact_mod_cast h2
      have h4 : (0 : ℝ) ≤ (A : ℝ) * q ^ 6 * (siteCount k : ℝ) ^ 6 := by positivity
      have h5 : (0 : ℝ) ≤ (Y.len : ℝ) * Y.κ := by positivity
      refine ⟨h1, ?_⟩
      calc Y.time = Real.pi / 2 * (Y.len * Y.κ) := by unfold ClockData.time; ring
        _ ≤ 2 * (Y.len * Y.κ) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) h5
        _ ≤ 2 * ((8 * h + 3) * q ^ 4 * (siteCount k : ℝ) ^ 6) := by linarith
        _ ≤ (A * q ^ 6 + 2 * (8 * h + 3) * q ^ 4) * (siteCount k : ℝ) ^ 6 := by nlinarith
        _ = _ := by push_cast; rfl
    · calc Fintype.card Y.Bath ≤ A * (qubitCount k + Y.κ) ^ 6 := hcard
        _ ≤ A * (q * siteCount k) ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx 6)
        _ = A * q ^ 6 * siteCount k ^ 6 := by ring
        _ ≤ (A * q ^ 6 + 2 * (8 * h + 3) * q ^ 4) * siteCount k ^ 6 :=
            Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    · intro _ G _ _ fac
      classical
      have hκ1 : 1 ≤ Y.κ := Y.κ_pos
      have hle : Y.κ ≤ Y.ramp := by
        rw [hr']
        calc Y.κ = 1 * Y.κ := (one_mul _).symm
          _ ≤ 8 * h * (qubitCount k + Y.κ) * Y.κ := by
              refine Nat.mul_le_mul_right _ ?_
              have h1 : 1 ≤ 8 * h := by omega
              exact Nat.mul_le_mul h1 (by omega : 1 ≤ qubitCount k + Y.κ)
      set W : ℝ := 8 * Real.exp β * Y.κ ^ 2 + Fintype.card Y.Bath *
        (Real.exp (-(β * (3 * (qubitCount k + Y.κ) - 1))) +
          Real.exp (-(β * Fintype.card Y.Bath))) with hW
      have hidle : (0 : ℝ) < 4 * (Y.idle + 1) := by positivity
      have h1 := diamondNorm_productChannel_sub_replacement_le (X := Fin (Y.idle + 1)) fac c
        Y.energy (by rw [hHB]; rfl) Y.initial ?_ ?_ (Finset.univ.filter Y.Typical) (β := β)
        (t := Y.time) (ε₁ := W / (4 * (Y.idle + 1))) (ε₂ := Real.exp (-(β * Y.κ / 2)))
        (by linarith) ?_ ?_ ?_
      · refine h1.trans ?_
        have h2 := error_le (β := β) (A := A) (n := qubitCount k) (κ := Y.κ)
          (D := Fintype.card Y.Bath) (i := Y.idle) hβ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (by exact_mod_cast hκ1) (by rw [hi']; push_cast; rfl) (by exact_mod_cast hcard)
          (by exact_mod_cast le_card_bath Y (by
            rw [hi']
            exact (Nat.le_self_pow (by norm_num) _).trans (Nat.le_succ _)))
        rw [← hκ']
        calc _ ≤ 2 * ((2 * Real.exp β + 5040 * A + 3) / Y.κ) := by
              exact mul_le_mul_of_nonneg_left h2 (by norm_num)
          _ = _ := by ring
      · rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ h2
        simp only [ClockData.initial, Prod.mk.injEq, Fin.mk.injEq, and_true] at h2
        exact Prod.ext h2.1 (Fin.ext h2.2)
      · rintro ⟨b₁, x₁⟩
        have h2 : x₁.val ≤ Y.idle := by have := x₁.isLt; omega
        simp [ClockData.energy, ClockData.initial, ClockData.Allowed, h2]
      · intro s hs p
        rw [hH]
        exact Y.evolution_mul_initial hle (Finset.mem_filter.1 hs).2 p
      · have h2 := Y.sum_weight_le hβ (by rw [hYh]; exact hr')
        refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
        · congr!
        · have h3 : (Fintype.card ((Bool × Bool) × Fin (Y.idle + 1)) : ℝ) = 4 * (Y.idle + 1) := by
            simp [Fintype.card_prod]
          rw [h3, div_mul_cancel₀ _ hidle.ne']
      · refine le_trans (le_of_eq ?_) (Y.sum_atypical_le hβ)
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext s
        simp
  · refine ⟨Unit, Empty, inferInstance, inferInstance, inferInstance, inferInstance,
      trivialCoupling k R d₀, 0, fun i => i.elim, fun i => i.elim, ?_, ?_, fun h => absurd h hk⟩
    · exact ⟨le_rfl, by positivity⟩
    · rw [Fintype.card_unit]
      have h1 : 1 ≤ A * q ^ 6 := Nat.one_le_iff_ne_zero.2 (by
        rw [hq]; exact Nat.mul_ne_zero (by omega) (pow_ne_zero _ (Nat.succ_ne_zero _)))
      exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))

/-- Theorem 4 of the note for a decoder with arbitrary valid local cleaners `K`. The theorem
`product_state_failure` is the case in which `K` is the rule of Hayden's paper. -/
theorem product_state_failure_of_cleaners (K : LocalCleaners) :
    ∃ R d₀ : ℕ, ∀ β : ℝ≥0∞, 750 ≤ β → β < ∞ →
      ∃ (b ι : ℕ → Type) (_ : ∀ k, Fintype (b k)) (_ : ∀ k, DecidableEq (b k))
        (_ : ∀ k, Nonempty (b k)) (_ : ∀ k, Fintype (ι k))
        (c : ∀ k, Coupling k (b k) (ι k) R d₀) (t : ℕ → ℝ),
        Tendsto (fun k => ⨆ i, ‖(c k).V i‖) atTop (𝓝 0) ∧
        (∀ k i, partialTraceLeft ((c k).V i) = 0) ∧
        (∃ C p : ℕ, ∀ k, 0 ≤ t k ∧ t k ≤ C * (siteCount k : ℝ) ^ p ∧
          Fintype.card (b k) ≤ C * siteCount k ^ p) ∧
        ∀ (G : ℕ → Type) [∀ k, Fintype (G k)] [∀ k, DecidableEq (G k)]
          (fac : ∀ k, LogicalFactorization K k (G k)),
          Tendsto (fun k => ⨅ σ : {σ : Matrix (Spins k) (Spins k) ℂ // IsState σ},
            diamondNorm (productChannel (fac k) (c k) β (t k) - replacement σ.1)) atTop (𝓝 0) := by
  obtain ⟨R, d₀, C, k₀, h⟩ := exists_product_failure K
  refine ⟨R, d₀, fun β hβ hβtop => ?_⟩
  have h2 : (750 : ℝ) ≤ β.toReal := by
    have h3 := ENNReal.toReal_mono hβtop.ne hβ
    simpa using h3
  obtain ⟨A, hA⟩ := h β.toReal h2
  rw [ENNReal.ofReal_toReal hβtop.ne] at hA
  choose b ι hb₁ hb₂ hb₃ hι c t hV hVt ht hcard hN using hA
  have hlim : ∀ B : ℝ, Tendsto (fun k : ℕ => B / ((k : ℝ) + 1)) atTop (𝓝 0) := fun B =>
    tendsto_const_div_atTop_nhds_zero_nat B |>.comp (tendsto_add_atTop_nat 1) |>.congr fun k => by
      simp
  refine ⟨b, ι, hb₁, hb₂, hb₃, hι, c, t, ?_, hVt,
    ⟨C, 6, fun k => ⟨(ht k).1, (ht k).2, hcard k⟩⟩, ?_⟩
  · refine squeeze_zero (fun k => Real.iSup_nonneg fun i => norm_nonneg _) (fun k => ?_) (hlim 2)
    exact Real.iSup_le (hV k) (by positivity)
  · intro G _ _ fac
    refine squeeze_zero' (Eventually.of_forall fun k => Real.iInf_nonneg fun σ => ?_)
      ((eventually_ge_atTop k₀).mono fun k hk => ?_) (hlim A)
    · exact diamondNorm_nonneg _
    · have hH : (H0 k).IsHermitian := H0_isHermitian k
      have hσ : IsState (gibbs (H0 k) β) := ⟨gibbs_posSemidef hH β, trace_gibbs hH β⟩
      refine (ciInf_le ⟨0, ?_⟩ (⟨_, hσ⟩ : {σ : Matrix (Spins k) (Spins k) ℂ // IsState σ})).trans
        (hN k hk (G k) (fac k))
      rintro _ ⟨σ, rfl⟩
      exact diamondNorm_nonneg _

/-- **Failure for a product of thermal states** (Theorem 4 of the note).

There are a range `R` and a multiplicity `d₀` such that for every inverse temperature
`750 ≤ β < ∞` there are finite-dimensional baths, couplings `V i` and times `t ≥ 0`, one for each
`k`, with the following properties. The largest norm `‖V i‖` tends to zero, and the partial trace of
each `V i` over the spins vanishes. The times and the dimensions of the baths are bounded by
polynomials in `N`. Let the initial state be the product of the Gibbs states of `H₀` and of `H_B`,
and keep all the spins at the time `t`. Then the channel from the encoded qubit to the spins loses
the qubit: the infimum over the states `σ` of the spins of its diamond distance to the channel
`τ ↦ Tr(τ) σ` tends to zero.

The decoder is Hayden's decoder, with the local cleaners `haydenCleaners`. -/
theorem product_state_failure :
    ∃ R d₀ : ℕ, ∀ β : ℝ≥0∞, 750 ≤ β → β < ∞ →
      ∃ (b ι : ℕ → Type) (_ : ∀ k, Fintype (b k)) (_ : ∀ k, DecidableEq (b k))
        (_ : ∀ k, Nonempty (b k)) (_ : ∀ k, Fintype (ι k))
        (c : ∀ k, Coupling k (b k) (ι k) R d₀) (t : ℕ → ℝ),
        Tendsto (fun k => ⨆ i, ‖(c k).V i‖) atTop (𝓝 0) ∧
        (∀ k i, partialTraceLeft ((c k).V i) = 0) ∧
        (∃ C p : ℕ, ∀ k, 0 ≤ t k ∧ t k ≤ C * (siteCount k : ℝ) ^ p ∧
          Fintype.card (b k) ≤ C * siteCount k ^ p) ∧
        ∀ (G : ℕ → Type) [∀ k, Fintype (G k)] [∀ k, DecidableEq (G k)]
          (fac : ∀ k, LogicalFactorization haydenCleaners k (G k)),
          Tendsto (fun k => ⨅ σ : {σ : Matrix (Spins k) (Spins k) ℂ // IsState σ},
            diamondNorm (productChannel (fac k) (c k) β (t k) - replacement σ.1)) atTop (𝓝 0) :=
  product_state_failure_of_cleaners haydenCleaners

end SharedBath
