import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# The sum over the local terms in the gauge bound

This file contains the real analysis of the gauge bound, without any reference to the lattice.

A local term `ℓ` is bad with probability `P ℓ ≤ 1`. At every scale `n ≤ N`, either `ℓ` is `near n`,
which means that a flipped check lies within distance `B * b ^ n` of it, or `P ℓ` is at most
`A * exp (-22 * (27 / 16) ^ ((n - 1) / 2))`. The number of terms that are near at scale `n` is
polynomial in `b ^ n` and proportional to the number `U` of flipped checks. As the probabilities
decay like the exponential of an exponential, the sum of `P ℓ` over all terms is at most a constant
times `U`, and the constant does not depend on the largest scale `N`.

The main statement is `exists_sum_le`.
-/

noncomputable section

namespace SharedBath.GaugeSum

open Finset

/-- The decay factor of the probability of a rare event at scale `n`. -/
def decay (n : ℕ) : ℝ := Real.exp (-22 * (27 / 16 : ℝ) ^ ((n - 1) / 2))

theorem decay_nonneg (n : ℕ) : 0 ≤ decay n := (Real.exp_pos _).le

/-- A power is dominated by the exponential function. -/
theorem pow_mul_exp_neg_le (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ j * Real.exp (-22 * x) ≤ j.factorial := by
  have hj : (0 : ℝ) < j.factorial := by positivity
  have h1 : x ^ j ≤ j.factorial * Real.exp x := by
    have h := Real.pow_div_factorial_le_exp x hx j
    rwa [div_le_iff₀' hj] at h
  have h2 : Real.exp (-22 * x) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  calc x ^ j * Real.exp (-22 * x) ≤ (j.factorial * Real.exp x) * Real.exp (-x) := by gcongr
    _ = j.factorial := by rw [mul_assoc, ← Real.exp_add]; simp

/-- Every geometric sequence is dominated by the decay factor. -/
theorem exists_pow_mul_decay_le {A : ℝ} (hA : 1 ≤ A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, A ^ n * decay n ≤ M := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (A ^ 2) (by norm_num : (1 : ℝ) < 27 / 16)
  refine ⟨A ^ 2 * j.factorial, by positivity, fun n => ?_⟩
  unfold decay
  generalize hm : (n - 1) / 2 = m
  have hn : n ≤ 2 * m + 2 := by omega
  have h1 : A ^ n ≤ A ^ 2 * ((27 / 16 : ℝ) ^ m) ^ j := by
    calc A ^ n ≤ A ^ (2 * m + 2) := pow_le_pow_right₀ hA hn
      _ = A ^ 2 * (A ^ 2) ^ m := by ring
      _ ≤ A ^ 2 * ((27 / 16 : ℝ) ^ j) ^ m := by gcongr
      _ = A ^ 2 * ((27 / 16 : ℝ) ^ m) ^ j := by rw [← pow_mul, ← pow_mul, mul_comm j m]
  calc A ^ n * Real.exp (-22 * (27 / 16 : ℝ) ^ m)
      ≤ (A ^ 2 * ((27 / 16 : ℝ) ^ m) ^ j) * Real.exp (-22 * (27 / 16 : ℝ) ^ m) := by gcongr
    _ = A ^ 2 * (((27 / 16 : ℝ) ^ m) ^ j * Real.exp (-22 * (27 / 16 : ℝ) ^ m)) := by ring
    _ ≤ A ^ 2 * j.factorial := by
        gcongr
        exact pow_mul_exp_neg_le j (by positivity)

/-- A geometric sequence times the decay factor has bounded partial sums. -/
theorem exists_sum_pow_mul_decay_le {A : ℝ} (hA : 1 ≤ A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, ∑ n ∈ range N, A ^ n * decay n ≤ M := by
  obtain ⟨M, hM, h⟩ := exists_pow_mul_decay_le (A := 2 * A) (by linarith)
  refine ⟨M * 2, by positivity, fun N => ?_⟩
  calc ∑ n ∈ range N, A ^ n * decay n
      ≤ ∑ n ∈ range N, M * (1 / 2 : ℝ) ^ n := by
        refine sum_le_sum fun n _ => ?_
        have h2 : A ^ n * decay n = ((2 * A) ^ n * decay n) * (1 / 2 : ℝ) ^ n := by
          rw [mul_pow, one_div, inv_pow]
          field_simp
        rw [h2]
        have := h n
        gcongr
    _ = M * ∑ n ∈ range N, (1 / 2 : ℝ) ^ n := by rw [mul_sum]
    _ ≤ M * 2 := by
        gcongr
        exact sum_geometric_two_le N

/-- The bound of a probability by a sum over the scales. -/
theorem le_indicator_sum {P : ℝ} {near : ℕ → Prop} [DecidablePred near] {p : ℕ → ℝ} {N : ℕ}
    (hp : ∀ n, 0 ≤ p n) (hP1 : P ≤ 1) (hP : ∀ n ≤ N, ¬ near n → P ≤ p n) :
    P ≤ (if near 0 then 1 else 0) + ∑ n ∈ range N, (if near (n + 1) then p n else 0) + p N := by
  have hsum : ∀ M : ℕ, 0 ≤ ∑ n ∈ range M, (if near (n + 1) then p n else 0) := fun M =>
    sum_nonneg fun n _ => by split_ifs <;> simp [hp n]
  by_cases h0 : near 0
  · rw [ite_eq_left h0]
    have := hsum N
    have := hp N
    linarith
  · rw [ite_eq_right h0, zero_add]
    induction N with
    | zero => simpa using hP 0 le_rfl h0
    | succ N ih =>
      by_cases hN : near (N + 1)
      · have h1 := ih fun n hn => hP n (by omega)
        rw [sum_range_succ, ite_eq_left hN]
        have := hp (N + 1)
        linarith
      · have := hP (N + 1) le_rfl hN
        have := hsum (N + 1)
        linarith

open Classical in
/-- The sum of the probabilities over all terms, in terms of the number of near terms. -/
theorem sum_le_card {Λ : Type*} [Fintype Λ] {P : Λ → ℝ} {near : ℕ → Λ → Prop} {p : ℕ → ℝ}
    {N : ℕ} (hp : ∀ n, 0 ≤ p n) (hP1 : ∀ ℓ, P ℓ ≤ 1)
    (hP : ∀ n ≤ N, ∀ ℓ, ¬ near n ℓ → P ℓ ≤ p n) :
    ∑ ℓ, P ℓ ≤ ((univ.filter (near 0)).card : ℝ) +
      ∑ n ∈ range N, ((univ.filter (near (n + 1))).card : ℝ) * p n + Fintype.card Λ * p N := by
  calc ∑ ℓ, P ℓ
      ≤ ∑ ℓ, ((if near 0 ℓ then 1 else 0) +
          ∑ n ∈ range N, (if near (n + 1) ℓ then p n else 0) + p N) :=
        sum_le_sum fun ℓ _ => le_indicator_sum (near := fun n => near n ℓ) hp (hP1 ℓ)
          fun n hn => hP n hn ℓ
    _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, sum_comm (s := univ) (t := range N)]
        congr 1
        · congr 1
          · simp
          · refine sum_congr rfl fun n _ => ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul]
        · simp

open Classical in
/-- The sum of the probabilities of the bad terms is at most a constant times the number `U` of
flipped checks. The constant does not depend on the size `b ^ (2 * k + 4)` of the lattice. -/
theorem exists_sum_le (D B b c : ℕ) (hb : 1 ≤ b) {A : ℝ} (hA : 0 ≤ A) :
    ∃ Cstar : ℝ, 0 ≤ Cstar ∧ ∀ (k U : ℕ) (Λ : Type) [Fintype Λ] (P : Λ → ℝ)
      (near : ℕ → Λ → Prop), c ≤ 2 * k → 1 ≤ U → (∀ ℓ, P ℓ ≤ 1) →
      (∀ n ≤ 2 * k - c, ∀ ℓ, ¬ near n ℓ → P ℓ ≤ A * decay n) →
      (∀ n, (univ.filter (near n)).card ≤ U * (D * (2 * (B * b ^ n) + 1) ^ 3)) →
      Fintype.card Λ ≤ D * (b ^ (2 * k + 4)) ^ 3 →
      ∑ ℓ, P ℓ ≤ Cstar * U := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb3 : (1 : ℝ) ≤ (b : ℝ) ^ 3 := one_le_pow₀ hb1
  obtain ⟨M₁, hM₁, h₁⟩ := exists_sum_pow_mul_decay_le hb3
  obtain ⟨M₂, hM₂, h₂⟩ := exists_pow_mul_decay_le hb3
  refine ⟨D * (2 * B + 1) ^ 3 + D * (2 * B + 1) ^ 3 * b ^ 3 * A * M₁ +
    D * b ^ (3 * (c + 4)) * A * M₂, by positivity, ?_⟩
  intro k U Λ _ P near hc hU hP1 hP hnear hcard
  have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hnear' : ∀ n, ((univ.filter (near n)).card : ℝ) ≤
      U * (D * (2 * B + 1) ^ 3) * ((b : ℝ) ^ 3) ^ n := by
    intro n
    have h := hnear n
    have h' : ((univ.filter (near n)).card : ℝ) ≤ U * (D * (2 * (B * (b : ℝ) ^ n) + 1) ^ 3) := by
      exact_mod_cast h
    have hbn : (1 : ℝ) ≤ (b : ℝ) ^ n := one_le_pow₀ hb1
    calc ((univ.filter (near n)).card : ℝ)
        ≤ U * (D * (2 * (B * (b : ℝ) ^ n) + 1) ^ 3) := h'
      _ ≤ U * (D * ((2 * B + 1) * (b : ℝ) ^ n) ^ 3) := by
          gcongr
          nlinarith
      _ = _ := by ring
  have hcard' : (Fintype.card Λ : ℝ) ≤
      D * (b : ℝ) ^ (3 * (c + 4)) * ((b : ℝ) ^ 3) ^ (2 * k - c) := by
    have h : (Fintype.card Λ : ℝ) ≤ D * ((b : ℝ) ^ (2 * k + 4)) ^ 3 := by exact_mod_cast hcard
    refine h.trans (le_of_eq ?_)
    have hk : (2 * k + 4) * 3 = 3 * (c + 4) + 3 * (2 * k - c) := by omega
    rw [← pow_mul, hk, pow_add, ← pow_mul, mul_assoc]
  have hmain := sum_le_card (P := P) (near := near) (p := fun n => A * decay n)
    (N := 2 * k - c) (fun n => mul_nonneg hA (decay_nonneg n)) hP1 hP
  have hT1 : ((univ.filter (near 0)).card : ℝ) ≤ U * (D * (2 * B + 1) ^ 3) := by
    simpa using hnear' 0
  have hT2 : ∑ n ∈ range (2 * k - c), ((univ.filter (near (n + 1))).card : ℝ) * (A * decay n) ≤
      U * (D * (2 * B + 1) ^ 3 * b ^ 3 * A * M₁) := by
    calc ∑ n ∈ range (2 * k - c), ((univ.filter (near (n + 1))).card : ℝ) * (A * decay n)
        ≤ ∑ n ∈ range (2 * k - c), U * (D * (2 * B + 1) ^ 3 * b ^ 3 * A) *
            (((b : ℝ) ^ 3) ^ n * decay n) := by
          refine sum_le_sum fun n _ => ?_
          have h := hnear' (n + 1)
          have hd := decay_nonneg n
          calc ((univ.filter (near (n + 1))).card : ℝ) * (A * decay n)
              ≤ (U * (D * (2 * B + 1) ^ 3) * ((b : ℝ) ^ 3) ^ (n + 1)) * (A * decay n) := by
                gcongr
            _ = _ := by ring
      _ = U * (D * (2 * B + 1) ^ 3 * b ^ 3 * A) *
            ∑ n ∈ range (2 * k - c), ((b : ℝ) ^ 3) ^ n * decay n := by rw [mul_sum]
      _ ≤ U * (D * (2 * B + 1) ^ 3 * b ^ 3 * A) * M₁ := by
          gcongr
          exact h₁ _
      _ = _ := by ring
  have hT3 : (Fintype.card Λ : ℝ) * (A * decay (2 * k - c)) ≤
      U * (D * b ^ (3 * (c + 4)) * A * M₂) := by
    have hd := decay_nonneg (2 * k - c)
    calc (Fintype.card Λ : ℝ) * (A * decay (2 * k - c))
        ≤ (D * (b : ℝ) ^ (3 * (c + 4)) * ((b : ℝ) ^ 3) ^ (2 * k - c)) *
            (A * decay (2 * k - c)) := by gcongr
      _ = D * (b : ℝ) ^ (3 * (c + 4)) * A *
            (((b : ℝ) ^ 3) ^ (2 * k - c) * decay (2 * k - c)) := by ring
      _ ≤ D * (b : ℝ) ^ (3 * (c + 4)) * A * M₂ := by
          gcongr
          exact h₂ _
      _ = 1 * (D * (b : ℝ) ^ (3 * (c + 4)) * A * M₂) := by ring
      _ ≤ U * (D * b ^ (3 * (c + 4)) * A * M₂) := by gcongr
  calc ∑ ℓ, P ℓ ≤ _ := hmain
    _ ≤ U * (D * (2 * B + 1) ^ 3) + U * (D * (2 * B + 1) ^ 3 * b ^ 3 * A * M₁) +
          U * (D * b ^ (3 * (c + 4)) * A * M₂) := add_le_add (add_le_add hT1 hT2) hT3
    _ = _ := by ring

end SharedBath.GaugeSum
