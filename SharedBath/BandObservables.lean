import SharedBath.LowBand
import SharedBath.Main
import SharedBath.BulkGap

/-!
# Bare observables on the low-energy band

This file proves Theorem 2 of the note, `SharedBath.band_observables`. Without a bath, and for small
local terms, the two lowest eigenvalues of the Hamiltonian `H` differ by at most
`C N e^{-45 w / 2}`. On the range of the projection `P` onto the two lowest eigenstates, the
commutator of `H` with a decoded observable has norm at most `C N e^{-45 w / 2}`, and the evolution
for the time `t` moves the decoded observable by at most `C N |t| e^{-45 w / 2}`.

The proof applies `LowBand.low_band_bounds` at the inverse temperature `β = N²`. The second moments
of the commutators are bounded by `δ² = (C₁ N e^{-45 w / 2})²` for all `β ≥ 1500`, see
`exists_moments_le`. The gap above the two lowest levels is `exists_bulk_gap`. For large `k` the
number `N²` is large compared with the logarithm of the dimension, which is proportional to `N`
(`exists_card_mul_exp_le`), and small compared with `1/δ`, since `N` is at most exponential in `k`
while `w` grows exponentially in `k` (`exists_exp_sq_mul_le`).
-/

noncomputable section

namespace SharedBath

open scoped Kronecker Matrix ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace BandObservables

/-! ## Constants for large `k` -/

lemma le_pow_pow {b : ℕ} (hb : 1 < b) (k : ℕ) : k ≤ (b ^ (2 * k + 4)) ^ 3 :=
  calc k ≤ b ^ k := (Nat.lt_pow_self hb).le
    _ ≤ b ^ (2 * k + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ (b ^ (2 * k + 4)) ^ 3 := Nat.le_self_pow (by norm_num) _

/-- The number of sites is at least `k`. -/
lemma le_siteCount (k : ℕ) : k ≤ siteCount k := by
  rw [siteCount, sideLength_eq]
  exact le_pow_pow (by norm_num) k

/-- The dimension of the spin space is a fixed number to the power `N`. -/
lemma card_spins (k : ℕ) :
    Fintype.card (Spins k × Unit) = Fintype.card Slots ^ siteCount k := by
  have h : Fintype.card (Site k) = siteCount k := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rfl
  rw [Fintype.card_prod, Fintype.card_unit, mul_one, Fintype.card_fun, h]

/-- The number `c ^ N e^{-N² / 2}` is small for large `N`. -/
lemma exists_pow_mul_exp_le {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → c ^ N * Real.exp (-((N : ℝ) ^ 2 / 2)) ≤ 1 / 2 := by
  refine ⟨max 1 ⌈2 * Real.log c + 2⌉₊, fun N hN => ?_⟩
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
  have h2 : 2 * Real.log c + 2 ≤ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have h3 : c ^ N = Real.exp (N * Real.log c) := by rw [Real.exp_nat_mul, Real.exp_log hc]
  have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc c ^ N * Real.exp (-((N : ℝ) ^ 2 / 2))
      = Real.exp (N * Real.log c - (N : ℝ) ^ 2 / 2) := by
        rw [h3, ← Real.exp_add, sub_eq_add_neg]
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by nlinarith)
    _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
    _ ≤ 1 / 2 := by
        rw [one_div]
        exact inv_anti₀ two_pos h4

/-- At the inverse temperature `N²` the dimension of the spin space is negligible. -/
lemma exists_card_mul_exp_le : ∃ k₁ : ℕ, ∀ k : ℕ, k₁ ≤ k →
    Fintype.card (Spins k × Unit) * Real.exp (-((siteCount k : ℝ) ^ 2 / 2)) ≤ 1 / 2 := by
  have hc : (0 : ℝ) < (Fintype.card Slots : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨N₀, hN₀⟩ := exists_pow_mul_exp_le hc
  refine ⟨N₀, fun k hk => ?_⟩
  rw [card_spins, Nat.cast_pow]
  exact hN₀ _ (hk.trans (le_siteCount k))

/-- The inverse temperature `N²` is small compared with `(C N e^{-45 w / 2})⁻¹`. -/
lemma exists_exp_sq_mul_le (C : ℝ) : ∃ k₁ : ℕ, ∀ k : ℕ, k₁ ≤ k →
    Real.exp ((siteCount k : ℝ) ^ 2 *
      (3 * (C * siteCount k * Real.exp (-(45 / 2) * w k)))) ≤ 3 / 2 := by
  obtain ⟨k₁, hk₁⟩ := exists_siteCount_le 1
  obtain ⟨k₂, hk₂⟩ := exists_siteCount_le (9 * C)
  refine ⟨max k₁ k₂, fun k hk => ?_⟩
  have h1 := hk₁ k ((le_max_left _ _).trans hk)
  have h2 := hk₂ k ((le_max_right _ _).trans hk)
  have hw : 0 < w k := by unfold w; positivity
  set N : ℝ := (siteCount k : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  rw [one_mul] at h1
  have h3 : N ^ 2 * (3 * (C * N * Real.exp (-(45 / 2) * w k))) ≤ 1 / 3 := by
    calc N ^ 2 * (3 * (C * N * Real.exp (-(45 / 2) * w k)))
        = N ^ 2 * (9 * C * N) * Real.exp (-(45 / 2) * w k) * (1 / 3) := by ring
      _ ≤ Real.exp (5 * w k) ^ 2 * Real.exp (5 * w k) * Real.exp (-(45 / 2) * w k) * (1 / 3) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
            (Real.exp_pos _).le) (by norm_num)
          exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg N)).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hN0 h1 2) (Real.exp_pos _).le)
      _ = Real.exp (-(15 / 2) * w k) * (1 / 3) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          congr 2
          push_cast
          ring
      _ ≤ 1 * (1 / 3) := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr ?_) (by norm_num)
          nlinarith
      _ = 1 / 3 := one_mul _
  calc Real.exp (N ^ 2 * (3 * (C * N * Real.exp (-(45 / 2) * w k))))
      ≤ Real.exp (1 / 3) := Real.exp_le_exp.mpr h3
    _ ≤ 1 / (1 - 1 / 3) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    _ = 3 / 2 := by norm_num

/-- The tensor product with the identity respects signs. -/
lemma neg_kronecker_one {l m b : Type} [DecidableEq b] (A : Matrix l m ℂ) :
    (-A) ⊗ₖ (1 : Matrix b b ℂ) = -(A ⊗ₖ (1 : Matrix b b ℂ)) := by
  ext i j
  rw [Matrix.kroneckerMap_apply, Matrix.neg_apply, Matrix.neg_apply, Matrix.kroneckerMap_apply,
    neg_mul]

end BandObservables

open BandObservables

/-! ## The low-energy band -/

/-- Theorem 2 of the note for a decoder with arbitrary valid local cleaners `K`. The theorem
`band_observables` is the case in which `K` is the rule of Hayden's paper. -/
theorem band_observables_of_cleaners (K : LocalCleaners) (R d₀ : ℕ) :
    ∃ Jstar : ℝ, 0 < Jstar ∧ ∃ C : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ (ι : Type) [Fintype ι] (c : Coupling k Unit ι R d₀), (∀ i, ‖c.V i‖ ≤ Jstar) →
      ∀ (m : ℕ) (e : OrderedEigenbasis c.hamiltonian (m + 2)),
        e.E 1 - e.E 0 ≤ C * siteCount k * Real.exp (-(45 / 2) * w k) ∧
        ∀ A₀ ∈ ({Xdec K k ⊗ₖ (1 : Matrix Unit Unit ℂ), Zdec K k ⊗ₖ (1 : Matrix Unit Unit ℂ)} :
            Set (Matrix (Spins k × Unit) (Spins k × Unit) ℂ)),
          ‖(c.hamiltonian * A₀ - A₀ * c.hamiltonian) * e.lowProjection‖ ≤
            C * siteCount k * Real.exp (-(45 / 2) * w k) ∧
          ∀ t : ℝ, ‖((evolution c.hamiltonian t)ᴴ * A₀ * evolution c.hamiltonian t - A₀) *
              e.lowProjection‖ ≤ C * siteCount k * |t| * Real.exp (-(45 / 2) * w k) := by
  obtain ⟨J₁, hJ₁, C, hC, k₁, hmom⟩ := exists_moments_le R d₀ (T := 1500) (r := 45) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨J₂, hJ₂, k₂, hgap⟩ := exists_bulk_gap R d₀
  obtain ⟨k₃, hk₃⟩ := exists_card_mul_exp_le
  obtain ⟨k₄, hk₄⟩ := exists_exp_sq_mul_le C
  refine ⟨min J₁ J₂, lt_min hJ₁ hJ₂, 3 * C, max (max k₁ k₂) (max (max k₃ k₄) 1500), ?_⟩
  intro k hk ι _ c hc m e
  rw [max_le_iff, max_le_iff, max_le_iff, max_le_iff] at hk
  obtain ⟨⟨hk1, hk2⟩, ⟨hk3, hk4⟩, hk5⟩ := hk
  obtain ⟨hH, hm⟩ := hmom k hk1 Unit ι c fun i => (hc i).trans (min_le_left _ _)
  have hg := hgap k hk2 ι c (fun i => (hc i).trans (min_le_right _ _)) m e
  have hN : (1500 : ℝ) ≤ siteCount k := by exact_mod_cast hk5.trans (le_siteCount k)
  have hβ : (1500 : ℝ) ≤ (siteCount k : ℝ) ^ 2 := by nlinarith
  have hherm : ∀ {A : Matrix (Spins k) (Spins k) ℂ}, A.IsHermitian →
      (A ⊗ₖ (1 : Matrix Unit Unit ℂ)).IsHermitian := fun {A} hA => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hA.eq]
  obtain ⟨h1, h2⟩ := LowBand.low_band_bounds hH e (X := Xdec K k ⊗ₖ (1 : Matrix Unit Unit ℂ))
    (Z := Zdec K k ⊗ₖ (1 : Matrix Unit Unit ℂ)) (β := (siteCount k : ℝ) ^ 2)
    (δ := C * siteCount k * Real.exp (-(45 / 2) * w k)) (hherm (Xdec_isHermitian K k))
    (hherm (Zdec_isHermitian K k))
    (by rw [← kronecker_one_mul, Xdec_mul_self, Matrix.one_kronecker_one])
    (by rw [← kronecker_one_mul, Zdec_mul_self, Matrix.one_kronecker_one])
    (by rw [← kronecker_one_mul, ← kronecker_one_mul, Xdec_mul_Zdec, neg_kronecker_one])
    (by positivity) (by positivity) hg (hk₃ k hk3) (hk₄ k hk4)
    (fun A hA => hm _ (ENNReal.ofReal_le_ofReal hβ) A (by
      rcases hA with rfl | rfl <;> simp))
  refine ⟨h1.trans_eq (by ring), fun A hA => ⟨(h2 A hA).1.trans_eq (by ring), fun t =>
    ((h2 A hA).2 t).trans_eq (by ring)⟩⟩

/-- **Bare observables on the low-energy band** (Theorem 2 of the note).

Let the bath be trivial, `B = ℂ`, and fix `R` and `d₀`. There are constants `Jstar > 0`, `C < ∞` and
`k₀` such that the following holds for `k ≥ k₀` and all couplings with the range `R`, the
multiplicity `d₀` and `‖V i‖ ≤ Jstar`. Let `E 0 ≤ E 1 ≤ …` be the eigenvalues of the Hamiltonian
`H`, counted with multiplicity, let `P` be the projection onto the two lowest eigenstates, and let
`A₀` be `X_dec` or `Z_dec`. Then

* `E 1 - E 0 ≤ C N e^{-45 w / 2}`,
* `‖[H, A₀] P‖ ≤ C N e^{-45 w / 2}`,
* `‖(U_t† A₀ U_t - A₀) P‖ ≤ C N |t| e^{-45 w / 2}` for every time `t`.

The decoded observables belong to Hayden's decoder, with the local cleaners `haydenCleaners`. -/
theorem band_observables (R d₀ : ℕ) :
    ∃ Jstar : ℝ, 0 < Jstar ∧ ∃ C : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ (ι : Type) [Fintype ι] (c : Coupling k Unit ι R d₀), (∀ i, ‖c.V i‖ ≤ Jstar) →
      ∀ (m : ℕ) (e : OrderedEigenbasis c.hamiltonian (m + 2)),
        e.E 1 - e.E 0 ≤ C * siteCount k * Real.exp (-(45 / 2) * w k) ∧
        ∀ A₀ ∈ ({Xdec haydenCleaners k ⊗ₖ (1 : Matrix Unit Unit ℂ),
            Zdec haydenCleaners k ⊗ₖ (1 : Matrix Unit Unit ℂ)} :
            Set (Matrix (Spins k × Unit) (Spins k × Unit) ℂ)),
          ‖(c.hamiltonian * A₀ - A₀ * c.hamiltonian) * e.lowProjection‖ ≤
            C * siteCount k * Real.exp (-(45 / 2) * w k) ∧
          ∀ t : ℝ, ‖((evolution c.hamiltonian t)ᴴ * A₀ * evolution c.hamiltonian t - A₀) *
              e.lowProjection‖ ≤ C * siteCount k * |t| * Real.exp (-(45 / 2) * w k) :=
  band_observables_of_cleaners haydenCleaners R d₀

end SharedBath
