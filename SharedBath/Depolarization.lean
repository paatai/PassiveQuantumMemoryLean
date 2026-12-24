import SharedBath.Checks
import SharedBath.ClockModel
import SharedBath.DepolarizationTwirl

/-!
# Four branches with equal weight erase the memory

This file proves the estimate for the channel of the product experiment that is used in Theorem 4.
The bath Hamiltonian is diagonal in a basis that contains `4 |X|` special states of energy zero, one
for each pair of a branch `d ∈ {0,1}²` and an element of `X`. Suppose that the evolution applies the
branch operator `X̄ ^ d.1 * Z̄ ^ d.2` to the memory, if the bath starts in such a state and the
memory has a typical syndrome. Then the channel `productChannel` is close to the channel that
replaces its input by the thermal state `ρ₀` of the memory
(`diamondNorm_productChannel_sub_replacement_le`). The error is `2 (ε₁ + ε₂)`, where `ε₁` bounds the
weight of the other basis states of the bath, relative to `4 |X|`, and `ε₂` bounds the probability
of an atypical syndrome.

The channel depends linearly on the product state `ρ₀ ⊗ ρ_B` that is used in the write. Let `P` be
the projection onto the typical syndromes, and let `Q` be the projection onto the special states of
the bath, which have the weight `1 / Z` in `ρ_B`. The part `ρ₀ P ⊗ Q / Z` gives exactly the map
`τ ↦ Tr(τ) λ ρ₀ P` with `λ = 4 |X| / Z`, because the four branches form a Pauli twirl
(`swapEvolveKeep_good`). The remaining part `ρ₀ ⊗ ρ_B - ρ₀ P ⊗ Q / Z` and the matrix `ρ₀ - λ ρ₀ P`
are positive semidefinite with trace `1 - λ Tr(ρ₀ P)`, and each of them contributes at most its
trace to the diamond norm (`diamondNorm_sub_replacement_le_of_branches`).
-/

noncomputable section

namespace SharedBath

open scoped Kronecker Matrix ENNReal ComplexOrder Matrix.Norms.L2Operator
open WeldedHierarchy WeldedHierarchy.BDLDecoder

namespace Depolarization

open DepolarizationNorm DepolarizationTwirl

/-! ## Thermal states -/

/-- An operator that commutes with a Hamiltonian commutes with its Gibbs state at a finite inverse
temperature. -/
lemma gibbs_mul_comm_of_comm {n : Type} [Fintype n] [DecidableEq n] {H A : Matrix n n ℂ}
    (h : A * H = H * A) {β : ℝ≥0∞} (hβ : β ≠ ∞) : gibbs H β * A = A * gibbs H β := by
  have h1 : A * NormedSpace.exp (-(β.toReal : ℂ) • H) =
      NormedSpace.exp (-(β.toReal : ℂ) • H) * A :=
    ((show Commute A H from h).smul_right _).exp_right
  rw [gibbs, gibbsWeight, ite_eq_right hβ, Matrix.smul_mul, Matrix.mul_smul, h1]

/-- The Gibbs state of a diagonal Hamiltonian. -/
lemma gibbs_diagonal {b : Type} [Fintype b] [DecidableEq b] (En : b → ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    gibbs (Matrix.diagonal fun y => (En y : ℂ)) (ENNReal.ofReal β) =
      Matrix.diagonal fun y =>
        ((Real.exp (-(β * En y)) / ∑ y', Real.exp (-(β * En y')) : ℝ) : ℂ) := by
  have h1 : gibbsWeight (Matrix.diagonal fun y => (En y : ℂ)) (ENNReal.ofReal β) =
      Matrix.diagonal fun y => ((Real.exp (-(β * En y)) : ℝ) : ℂ) := by
    rw [gibbsWeight, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hβ,
      ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    congr 1
    ext y
    rw [Pi.coe_exp]
    simp [← Complex.exp_eq_exp_ℂ]
  rw [gibbs, h1, Matrix.trace_diagonal, ← Matrix.diagonal_smul]
  congr 1
  ext y
  simp [div_eq_inv_mul]

/-! ## The constants -/

/-- The weight `N / (N + E)` of the special states and the probability `m` of a typical syndrome are
close to `1`. -/
lemma one_sub_mul_le {N E m ε₁ ε₂ : ℝ} (hN : 0 < N) (hE : 0 ≤ E) (h₁ : E ≤ ε₁ * N) (hm : m ≤ 1)
    (h₂ : 1 - m ≤ ε₂) : 1 - N / (N + E) * m ≤ ε₁ + ε₂ := by
  have hZ : 0 < N + E := by linarith
  have hε : 0 ≤ ε₁ := nonneg_of_mul_nonneg_left (hE.trans h₁) hN
  have h3 : 1 - N / (N + E) = E / (N + E) := by field_simp; ring
  have h4 : E / (N + E) ≤ ε₁ := by
    rw [div_le_iff₀ hZ]
    nlinarith
  have h5 : 0 ≤ E / (N + E) := div_nonneg hE hZ.le
  have h6 : 1 - N / (N + E) * m = E / (N + E) * m + (1 - m) := by rw [← h3]; ring
  rw [h6]
  nlinarith

/-! ## The estimate for arbitrary matrices -/

section General

variable {n G b S Y I : Type} [Fintype n] [DecidableEq n] [Fintype G] [DecidableEq G] [Fintype b]
  [DecidableEq b] [Fintype S] [Fintype Y] [Fintype I]

omit [DecidableEq n] in
/-- A positive semidefinite matrix, restricted to the range of a projection that commutes with it,
is positive semidefinite. -/
lemma posSemidef_mul_projection {ρ P : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hP : P.IsHermitian)
    (hPP : P * P = P) (hρP : ρ * P = P * ρ) : (ρ * P).PosSemidef := by
  have h : ρ * P = Pᴴ * ρ * P := by rw [hP.eq, ← hρP, Matrix.mul_assoc, hPP]
  rw [h]
  exact hρ.conjTranspose_mul_mul_same P

open Classical in
omit [Fintype b] in
/-- The projections onto different basis states add up to a diagonal matrix. -/
lemma sum_single_eq_diagonal {init : I → b} (hinit : Function.Injective init) (z : ℂ) :
    ∑ p, Matrix.single (init p) (init p) z =
      Matrix.diagonal fun y => if y ∈ Set.range init then z else 0 := by
  ext y y'
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  simp only [Matrix.single_apply]
  by_cases hyy : y = y'
  · subst hyy
    simp only [and_self, ite_true]
    by_cases hy : y ∈ Set.range init
    · obtain ⟨p, rfl⟩ := hy
      rw [Finset.sum_eq_single p (fun q _ hq => ite_eq_right fun h => hq (hinit h))
        fun h => absurd (Finset.mem_univ p) h]
      simp
    · rw [ite_eq_right hy]
      exact Finset.sum_eq_zero fun p _ => ite_eq_right fun h => hy ⟨p, h⟩
  · rw [ite_eq_right hyy]
    exact Finset.sum_eq_zero fun p _ => ite_eq_right fun h => hyy (h.1.symm.trans h.2)

omit [Fintype S] in
/-- On the typical syndromes and the special states of the bath, the four branches form a Pauli
twirl, and the channel replaces its input by a multiple of the state `ρ`. -/
lemma swapEvolveKeep_good {W : Matrix n (Fin 2 × G) ℂ} {X Z Xb Zb : Matrix n n ℂ}
    (h : QubitFrame W X Z) {U : Matrix (n × b) (n × b) ℂ} {ρ : Matrix n n ℂ} {P : S → Matrix n n ℂ}
    (hP : ∀ s, (P s).IsHermitian) (hPP : ∀ s, P s * P s = P s) (hρP : ∀ s, ρ * P s = P s * ρ)
    (hρX : ρ * X = X * ρ) (hρZ : ρ * Z = Z * ρ) (hPX : ∀ s, P s * X = X * P s)
    (hPZ : ∀ s, P s * Z = Z * P s) (hXb : ∀ s, ∃ u : ℂ, ‖u‖ = 1 ∧ Xb * P s = u • (X * P s))
    (hZb : ∀ s, ∃ u : ℂ, ‖u‖ = 1 ∧ Zb * P s = u • (Z * P s)) (init : (Bool × Bool) × Y → b)
    (Typ : Finset S)
    (hU : ∀ s ∈ Typ, ∀ p, ∃ (θ : ℂ) (y : b), ‖θ‖ = 1 ∧
      U * (P s ⊗ₖ Matrix.single (init p) (init p) (1 : ℂ)) =
        θ • ((branch Xb Zb p.1 * P s) ⊗ₖ Matrix.single y (init p) (1 : ℂ))) (z : ℂ) :
    swapEvolveKeep (assocFrame b W) U
      ((ρ * ∑ s ∈ Typ, P s) ⊗ₖ ∑ p, Matrix.single (init p) (init p) z) =
        replacement ((4 * Fintype.card Y * z) • (ρ * ∑ s ∈ Typ, P s)) := by
  have h1 : (ρ * ∑ s ∈ Typ, P s) ⊗ₖ ∑ p, Matrix.single (init p) (init p) z =
      ∑ s ∈ Typ, ∑ y, ∑ d, z • ((ρ * P s) ⊗ₖ
        Matrix.single (init (d, y)) (init (d, y)) (1 : ℂ)) := by
    ext ⟨i, x⟩ ⟨j, x'⟩
    rw [Matrix.mul_sum, Matrix.kronecker_apply, Matrix.sum_apply, Matrix.sum_apply,
      Fintype.sum_prod_type_right, Finset.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Matrix.smul_apply, Matrix.kronecker_apply, Matrix.single_apply, Matrix.single_apply]
    split_ifs <;> simp [mul_comm]
  refine LinearMap.ext fun τ => ?_
  rw [h1]
  simp only [swapEvolveKeep_sum, swapEvolveKeep_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have h2 : ∀ s ∈ Typ, ∑ y : Y, ∑ d, z • swapEvolveKeep (assocFrame b W) U
      ((ρ * P s) ⊗ₖ Matrix.single (init (d, y)) (init (d, y)) (1 : ℂ)) τ =
        (τ.trace * (4 * Fintype.card Y * z)) • (ρ * P s) := by
    intro s hs
    obtain ⟨u, hu, hXb⟩ := hXb s
    obtain ⟨v, hv, hZb⟩ := hZb s
    have h3 : ∀ y : Y, ∑ d, z • swapEvolveKeep (assocFrame b W) U
        ((ρ * P s) ⊗ₖ Matrix.single (init (d, y)) (init (d, y)) (1 : ℂ)) τ =
          (z * (4 * τ.trace)) • (ρ * P s) := by
      intro y
      rw [← Finset.smul_sum, sum_swapEvolveKeep_branch h (hP s) (hPP s) (hρP s) hρX hρZ (hPX s)
        (hPZ s) hu hv hXb hZb (fun d => init (d, y)) (fun d => hU s hs (d, y)) τ, smul_smul]
    rw [Finset.sum_congr rfl fun y _ => h3 y, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    ring
  rw [Finset.sum_congr rfl h2, ← Finset.smul_sum, ← Matrix.mul_sum]
  change _ = τ.trace • ((4 * (Fintype.card Y : ℂ) * z) • (ρ * ∑ s ∈ Typ, P s))
  rw [smul_smul]

/-- If the evolution applies the four branch operators with equal weight, on the range of the
projections `P s`, `s ∈ Typ`, then the channel is close to the replacement channel. Here `q` is the
distribution of the initial state of the bath, `4 |Y| w₀` is the weight of the special initial
states, and `∑ s ∈ Typ, Tr(ρ P s)` is the probability of a typical syndrome. -/
theorem diamondNorm_sub_replacement_le_of_branches {W : Matrix n (Fin 2 × G) ℂ}
    {X Z Xb Zb : Matrix n n ℂ} (h : QubitFrame W X Z) {U : Matrix (n × b) (n × b) ℂ}
    (hUU : Uᴴ * U = 1) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    {P : S → Matrix n n ℂ} (hP : ∀ s, (P s).IsHermitian) (hPP : ∀ s, P s * P s = P s)
    (hPsum : ∑ s, P s = 1) (hρP : ∀ s, ρ * P s = P s * ρ)
    (hρX : ρ * X = X * ρ) (hρZ : ρ * Z = Z * ρ) (hPX : ∀ s, P s * X = X * P s)
    (hPZ : ∀ s, P s * Z = Z * P s) (hXb : ∀ s, ∃ u : ℂ, ‖u‖ = 1 ∧ Xb * P s = u • (X * P s))
    (hZb : ∀ s, ∃ u : ℂ, ‖u‖ = 1 ∧ Zb * P s = u • (Z * P s)) {q : b → ℝ} (hq : ∀ y, 0 ≤ q y)
    (hq1 : ∑ y, q y = 1) {init : (Bool × Bool) × Y → b} (hinit : Function.Injective init) {w₀ : ℝ}
    (hw : ∀ p, q (init p) = w₀) (Typ : Finset S)
    (hU : ∀ s ∈ Typ, ∀ p, ∃ (θ : ℂ) (y : b), ‖θ‖ = 1 ∧
      U * (P s ⊗ₖ Matrix.single (init p) (init p) (1 : ℂ)) =
        θ • ((branch Xb Zb p.1 * P s) ⊗ₖ Matrix.single y (init p) (1 : ℂ))) :
    diamondNorm (swapEvolveKeep (assocFrame b W) U
      (ρ ⊗ₖ Matrix.diagonal fun y => (q y : ℂ)) - replacement ρ) ≤
        2 * (1 - 4 * Fintype.card Y * w₀ * ∑ s ∈ Typ, (ρ * P s).trace.re) := by
  classical
  set D : Matrix b b ℂ := Matrix.diagonal fun y => (q y : ℂ) with hD
  set T : Matrix n n ℂ := ρ * ∑ s ∈ Typ, P s with hT
  set Q : Matrix b b ℂ := ∑ p, Matrix.single (init p) (init p) (w₀ : ℂ) with hQ
  set lam : ℝ := 4 * Fintype.card Y * w₀ with hlam
  have hD0 : D.PosSemidef := Matrix.PosSemidef.diagonal fun y => Complex.zero_le_real.2 (hq y)
  have hD1 : D.trace = 1 := by
    rw [hD, Matrix.trace_diagonal, ← Complex.ofReal_sum, hq1, Complex.ofReal_one]
  have hcard : (Fintype.card ((Bool × Bool) × Y) : ℝ) = 4 * Fintype.card Y := by
    simp [Fintype.card_prod]
  have hQ1 : Q.trace = (lam : ℂ) := by
    have h1 : ∀ p : (Bool × Bool) × Y, (Matrix.single (init p) (init p) (w₀ : ℂ)).trace = w₀ :=
      fun p => Matrix.trace_single_eq_same _ _
    rw [hQ, Matrix.trace_sum, Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hlam, ← hcard]
    push_cast
    rfl
  have hlam1 : lam ≤ 1 := by
    calc lam = ∑ p, q (init p) := by
          rw [Finset.sum_congr rfl fun p _ => hw p, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, hcard]
      _ = ∑ y ∈ Finset.univ.image init, q y := (Finset.sum_image fun p _ p' _ hp => hinit hp).symm
      _ ≤ ∑ y, q y := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hq y
      _ = 1 := hq1
  have hterm : ∀ s, (ρ * P s).PosSemidef := fun s =>
    posSemidef_mul_projection hρ (hP s) (hPP s) (hρP s)
  have hT0 : T.PosSemidef := by
    rw [hT, Matrix.mul_sum]
    exact Matrix.posSemidef_sum _ fun s _ => hterm s
  have hT1 : (ρ - T).PosSemidef := by
    have h1 : ρ - T = ∑ s ∈ Finset.univ \ Typ, ρ * P s := by
      rw [hT, sub_eq_iff_eq_add, Matrix.mul_sum, Finset.sum_sdiff (Finset.subset_univ Typ),
        ← Matrix.mul_sum, hPsum, Matrix.mul_one]
    rw [h1]
    exact Matrix.posSemidef_sum _ fun s _ => hterm s
  have hDQ : (D - Q).PosSemidef := by
    rw [hD, hQ, sum_single_eq_diagonal hinit, Matrix.diagonal_sub]
    refine Matrix.PosSemidef.diagonal fun y => ?_
    by_cases hy : y ∈ Set.range init
    · obtain ⟨p, rfl⟩ := hy
      simp [hw]
    · simpa [hy] using hq y
  have hTr : T.trace.re = ∑ s ∈ Typ, (ρ * P s).trace.re := by
    rw [hT, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  set σ : Matrix (n × b) (n × b) ℂ := (ρ - T) ⊗ₖ D + T ⊗ₖ (D - Q) with hσ
  set σ' : Matrix n n ℂ := (ρ - T) + ((1 - lam : ℝ) : ℂ) • T with hσ'
  have hσ0 : σ.PosSemidef := (hT1.kronecker hD0).add (hT0.kronecker hDQ)
  have hσ0' : σ'.PosSemidef :=
    hT1.add (hT0.smul (Complex.zero_le_real.2 (sub_nonneg.2 hlam1)))
  have hsplit : ρ ⊗ₖ D = T ⊗ₖ Q + σ := by
    ext i j
    simp only [hσ, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.sub_apply]
    ring
  have hsplit' : ρ = (lam : ℂ) • T + σ' := by
    ext i j
    simp only [hσ', Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast
    ring
  have hgood : swapEvolveKeep (assocFrame b W) U (T ⊗ₖ Q) = replacement ((lam : ℂ) • T) := by
    have h1 := swapEvolveKeep_good h hP hPP hρP hρX hρZ hPX hPZ hXb hZb init Typ hU (w₀ : ℂ)
    rw [← hT, ← hQ] at h1
    rw [h1, hlam]
    push_cast
    rfl
  have hdiff : swapEvolveKeep (assocFrame b W) U (ρ ⊗ₖ D) - replacement ρ =
      swapEvolveKeep (assocFrame b W) U σ - replacement σ' := by
    have h1 : replacement σ' = replacement ρ - replacement ((lam : ℂ) • T) := by
      rw [← replacement_sub]
      congr 1
      exact (sub_eq_of_eq_add' hsplit').symm
    rw [hsplit, swapEvolveKeep_add, hgood, h1]
    abel
  have hσtr : σ.trace.re = 1 - lam * T.trace.re := by
    rw [hσ, Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.trace_sub,
      Matrix.trace_sub, hD1, hQ1, hρ1]
    simp
    ring
  have hσtr' : σ'.trace.re = 1 - lam * T.trace.re := by
    rw [hσ', Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, hρ1]
    simp
    ring
  rw [hdiff, ← hTr]
  refine (diamondNorm_swapEvolveKeep_sub_replacement_le (assocFrame_isometry h.isometry)
    (assocFrame_coisometry h.coisometry) hUU hσ0 hσ0').trans_eq ?_
  rw [hσtr, hσtr']
  ring

/-- The version of `diamondNorm_sub_replacement_le_of_branches` for a bath in a thermal state of a
diagonal Hamiltonian, whose special states have energy zero.

The projections are written as `P (f s)`, for a use with `P = Psyn k` and `f = boolSyndrome`. Then
the hypotheses agree literally with those of the theorem about the memory. If they agreed only after
a reduction inside of a real part, then the type checker would evaluate the trace over all spin
configurations, and with it the side of the lattice. -/
theorem diamondNorm_sub_replacement_le_of_gibbs [Nonempty Y] {S' : Type}
    {W : Matrix n (Fin 2 × G) ℂ} {X Z Xb Zb : Matrix n n ℂ} (h : QubitFrame W X Z)
    {U : Matrix (n × b) (n × b) ℂ} (hUU : Uᴴ * U = 1) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) {P : S' → Matrix n n ℂ} (hP : ∀ s, (P s).IsHermitian)
    (hPP : ∀ s, P s * P s = P s) {f : S → S'} (hPsum : ∑ s, P (f s) = 1)
    (hρP : ∀ s, ρ * P s = P s * ρ) (hρX : ρ * X = X * ρ) (hρZ : ρ * Z = Z * ρ)
    (hPX : ∀ s, X * P s = P s * X) (hPZ : ∀ s, Z * P s = P s * Z)
    (hXb : ∀ s, ∃ u : ℂ, ‖u‖ = 1 ∧ Xb * P s = u • (X * P s))
    (hZb : ∀ s, ∃ u : ℂ, ‖u‖ = 1 ∧ Zb * P s = u • (Z * P s)) {B : Bool × Bool → Matrix n n ℂ}
    (hB : ∀ d, B d = branch Xb Zb d) (En : b → ℝ) {init : (Bool × Bool) × Y → b}
    (hinit : Function.Injective init) (hEn : ∀ p, En (init p) = 0) (Typ : Finset S)
    {β ε₁ ε₂ : ℝ} (hβ : 0 < β)
    (hU : ∀ s ∈ Typ, ∀ p, ∃ (θ : ℂ) (y : b), ‖θ‖ = 1 ∧
      U * (P (f s) ⊗ₖ Matrix.single (init p) (init p) (1 : ℂ)) =
        θ • ((B p.1 * P (f s)) ⊗ₖ Matrix.single y (init p) (1 : ℂ)))
    (h₁ : open Classical in ∑ y with y ∉ Set.range init, Real.exp (-(β * En y)) ≤
      ε₁ * Fintype.card ((Bool × Bool) × Y))
    (h₂ : open Classical in ∑ s with s ∉ Typ, (Matrix.trace (ρ * P (f s))).re ≤ ε₂) :
    diamondNorm (swapEvolveKeep (assocFrame b W) U
      (ρ ⊗ₖ gibbs (Matrix.diagonal fun y => (En y : ℂ)) (ENNReal.ofReal β)) - replacement ρ) ≤
        2 * (ε₁ + ε₂) := by
  classical
  obtain rfl : B = branch Xb Zb := funext hB
  set N : ℝ := (Fintype.card ((Bool × Bool) × Y) : ℝ) with hN
  set E : ℝ := ∑ y with y ∉ Set.range init, Real.exp (-(β * En y)) with hE
  have hN0 : 0 < N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun y _ => (Real.exp_pos _).le
  have hZ : ∑ y, Real.exp (-(β * En y)) = N + E := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun y => y ∈ Set.range init]
    congr 1
    have h3 : (Finset.univ.filter fun y => y ∈ Set.range init) = Finset.univ.image init := by
      ext y
      simp
    rw [h3, Finset.sum_image fun p _ p' _ hp => hinit hp]
    simp [hEn, hN]
  set q : b → ℝ := fun y => Real.exp (-(β * En y)) / (N + E) with hq
  have hρB : gibbs (Matrix.diagonal fun y => (En y : ℂ)) (ENNReal.ofReal β) =
      Matrix.diagonal fun y => (q y : ℂ) := by
    rw [gibbs_diagonal En hβ.le, hZ]
  have hterm : ∀ s, 0 ≤ (ρ * P (f s)).trace.re := fun s => (Complex.le_def.mp
    (posSemidef_mul_projection hρ (hP _) (hPP _) (hρP _)).trace_nonneg).1
  set m : ℝ := ∑ s ∈ Typ, (ρ * P (f s)).trace.re with hm
  have hsum : m + ∑ s with s ∉ Typ, (ρ * P (f s)).trace.re = 1 := by
    have h3 : ∑ s, (ρ * P (f s)).trace.re = 1 := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hPsum, Matrix.mul_one, hρ1,
        Complex.one_re]
    rw [← h3, ← Finset.sum_filter_add_sum_filter_not Finset.univ fun s => s ∈ Typ, hm]
    congr 2
    ext s
    simp
  have hm1 : m ≤ 1 := by
    have := Finset.sum_nonneg fun s (_ : s ∈ Finset.univ.filter fun s => s ∉ Typ) => hterm s
    linarith
  have hmain := diamondNorm_sub_replacement_le_of_branches h hUU hρ hρ1 (P := fun s => P (f s))
    (fun s => hP _) (fun s => hPP _) hPsum (fun s => hρP _) hρX hρZ (fun s => (hPX _).symm)
    (fun s => (hPZ _).symm) (fun s => hXb _) (fun s => hZb _) (q := q) (fun y => by positivity)
    (by rw [hq, ← Finset.sum_div, hZ, div_self (by positivity)]) hinit (w₀ := 1 / (N + E))
    (fun p => by simp [hq, hEn]) Typ hU
  rw [hρB]
  refine hmain.trans ?_
  have hcard : 4 * (Fintype.card Y : ℝ) * (1 / (N + E)) = N / (N + E) := by
    rw [hN]
    simp [Fintype.card_prod, div_eq_mul_inv]
  have hfin := one_sub_mul_le hN0 hE0 h₁ hm1 (by linarith : 1 - m ≤ ε₂)
  rw [hcard]
  linarith

end General

/-! ## The memory and its thermal state -/

/-- The Hamiltonian of the memory is self-adjoint. -/
lemma H0_isHermitian (k : ℕ) : (H0 k).IsHermitian := by
  rw [H0, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ => (Q_isHermitian k j).eq

/-- The total Hamiltonian is self-adjoint. -/
lemma hamiltonian_isHermitian {k : ℕ} {b ι : Type} [Fintype b] [DecidableEq b] [Fintype ι]
    {R d₀ : ℕ} (c : Coupling k b ι R d₀) : c.hamiltonian.IsHermitian := by
  rw [Coupling.hamiltonian, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_one, (H0_isHermitian k).eq, c.HB_hermitian.eq, Matrix.conjTranspose_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => (c.V_hermitian i).eq)

/-- The projections onto the syndromes commute with the Hamiltonian of the memory. -/
lemma Psyn_mul_H0 (k : ℕ) (s : Syndrome k) : Psyn k s * H0 k = H0 k * Psyn k s := by
  have h := congrArg Matrix.conjTranspose (H0_mul_Psyn k s)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, (Psyn_isHermitian k s).eq,
    (H0_isHermitian k).eq, star_natCast] at h
  rw [h, H0_mul_Psyn]

/-- The decoded observable `Xdec` commutes with the Hamiltonian of the memory. -/
lemma Xdec_mul_H0 (K : LocalCleaners) (k : ℕ) : Xdec K k * H0 k = H0 k * Xdec K k := by
  rw [H0, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun j _ => DecodedObservables.Xdec_mul_Q K k j

/-- The decoded observable `Zdec` commutes with the Hamiltonian of the memory. -/
lemma Zdec_mul_H0 (K : LocalCleaners) (k : ℕ) : Zdec K k * H0 k = H0 k * Zdec K k := by
  rw [H0, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun j _ => DecodedObservables.Zdec_mul_Q K k j

/-- If `A = B ∑ s, ± P_s`, then `A` and `B` agree up to a sign on the range of each `P_s`. -/
lemma exists_phase {k : ℕ} (B : Matrix (Spins k) (Spins k) ℂ) (f : Syndrome k → ZMod 2)
    (s : Syndrome k) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ B * Psyn k s = u • (B * (∑ t, signScalar (f t) • Psyn k t) * Psyn k s) := by
  have h1 : (∑ t, signScalar (f t) • Psyn k t) * Psyn k s = signScalar (f s) • Psyn k s := by
    rw [Matrix.sum_mul, Finset.sum_eq_single s]
    · rw [Matrix.smul_mul, Psyn_mul_Psyn, ite_eq_left rfl]
    · intro t _ hts
      rw [Matrix.smul_mul, Psyn_mul_Psyn, ite_eq_right hts, smul_zero]
    · exact fun h => absurd (Finset.mem_univ s) h
  have h2 : signScalar (f s) = 1 ∨ signScalar (f s) = -1 := by
    unfold signScalar
    split_ifs <;> simp
  refine ⟨signScalar (f s), ?_, ?_⟩
  · rcases h2 with h | h <;> simp [h]
  · rw [Matrix.mul_assoc, h1, Matrix.mul_smul, smul_smul]
    rcases h2 with h | h <;> simp [h]

/-- The bare and the decoded logical operator `X` agree up to a sign on each syndrome. -/
lemma Xbar_mul_Psyn (K : LocalCleaners) (k : ℕ) (s : Syndrome k) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ Xbar k * Psyn k s = u • (Xdec K k * Psyn k s) := by
  rw [Xdec]
  exact exists_phase _ _ _

/-- The bare and the decoded logical operator `Z` agree up to a sign on each syndrome. -/
lemma Zbar_mul_Psyn (K : LocalCleaners) (k : ℕ) (s : Syndrome k) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ Zbar k * Psyn k s = u • (Zdec K k * Psyn k s) := by
  rw [Zdec]
  exact exists_phase _ _ _

/-- The operator of a branch in terms of the bare logical operators. -/
lemma branchOp_eq (k : ℕ) (d : Bool × Bool) : branchOp k d = branch (Xbar k) (Zbar k) d := by
  rw [branchOp, branch]

/-- The projections onto the sets of violated checks add up to the identity. -/
lemma sum_Psyn_boolSyndrome (k : ℕ) : ∑ s : Finset (Check k), Psyn k (boolSyndrome s) = 1 :=
  (DecodedObservables.sum_bool_eq_sum_finset _).symm.trans (sum_Psyn k)

end Depolarization

open Depolarization DepolarizationTwirl

/-- **Four branches with equal weight erase the memory.** The bath Hamiltonian is diagonal with the
energies `En`, and the states `init (d, x)` have energy zero. Suppose that for a syndrome in `Typ`
and the initial state `init (d, x)` of the bath, the evolution up to the time `t` applies the
logical operator of the branch `d` to the memory. If the other states of the bath have relative
weight at most `ε₁`, and the syndromes outside of `Typ` have probability at most `ε₂`, then the
channel of the product experiment is `2 (ε₁ + ε₂)`-close to the channel that replaces its input by
the thermal state of the memory. -/
theorem diamondNorm_productChannel_sub_replacement_le {K : LocalCleaners} {k : ℕ}
    {G b ι X : Type} [Fintype G] [DecidableEq G] [Fintype b] [DecidableEq b] [Nonempty b]
    [Fintype ι] [Fintype X] [Nonempty X] {R d₀ : ℕ} (fac : LogicalFactorization K k G)
    (c : Coupling k b ι R d₀) (En : b → ℝ) (hHB : c.HB = Matrix.diagonal fun y => (En y : ℂ))
    (init : (Bool × Bool) × X → b) (hinit : Function.Injective init)
    (hEn : ∀ p, En (init p) = 0) (Typ : Finset (Finset (Check k))) {β t ε₁ ε₂ : ℝ} (hβ : 0 < β)
    (hdyn : ∀ s ∈ Typ, ∀ p, ∃ (θ : ℂ) (y : b), ‖θ‖ = 1 ∧
      evolution c.hamiltonian t *
          (Psyn k (boolSyndrome s) ⊗ₖ Matrix.single (init p) (init p) (1 : ℂ)) =
        θ • ((branchOp k p.1 * Psyn k (boolSyndrome s)) ⊗ₖ
          Matrix.single y (init p) (1 : ℂ)))
    (h₁ : open Classical in ∑ y with y ∉ Set.range init, Real.exp (-(β * En y)) ≤
      ε₁ * Fintype.card ((Bool × Bool) × X))
    (h₂ : open Classical in ∑ s with s ∉ Typ, (Matrix.trace (gibbs (H0 k) (ENNReal.ofReal β) *
      Psyn k (boolSyndrome s))).re ≤ ε₂) :
    diamondNorm (productChannel fac c (ENNReal.ofReal β) t -
      replacement (gibbs (H0 k) (ENNReal.ofReal β))) ≤ 2 * (ε₁ + ε₂) := by
  have hcomm : ∀ {A : Matrix (Spins k) (Spins k) ℂ}, A * H0 k = H0 k * A →
      gibbs (H0 k) (ENNReal.ofReal β) * A = A * gibbs (H0 k) (ENNReal.ofReal β) :=
    fun h => gibbs_mul_comm_of_comm h ENNReal.ofReal_ne_top
  rw [productChannel, fac.frame_eq, hHB]
  exact diamondNorm_sub_replacement_le_of_gibbs
    ⟨fac.isometry, fac.coisometry, fac.Xdec_eq, fac.Zdec_eq⟩
    (Evolution.evolution_conjTranspose_mul (hamiltonian_isHermitian c) t)
    (gibbs_posSemidef (H0_isHermitian k) _) (trace_gibbs (H0_isHermitian k) _)
    (P := Psyn k) (Psyn_isHermitian k) (fun s => by rw [Psyn_mul_Psyn, ite_eq_left rfl])
    (f := boolSyndrome) (sum_Psyn_boolSyndrome k) (fun s => hcomm (Psyn_mul_H0 k s))
    (hcomm (Xdec_mul_H0 K k)) (hcomm (Zdec_mul_H0 K k)) (Xdec_mul_Psyn K k) (Zdec_mul_Psyn K k)
    (Xbar_mul_Psyn K k) (Zbar_mul_Psyn K k) (B := branchOp k) (branchOp_eq k) En hinit hEn Typ hβ
    hdyn h₁ h₂

end SharedBath
