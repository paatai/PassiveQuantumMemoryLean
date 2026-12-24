import SharedBath.Checks
import SharedBath.CutoffForm
import SharedBath.CutoffVectors
import SharedBath.HilbertSchmidt

/-!
# Bounds for the Hamiltonian with a cutoff that are uniform in the cutoff

This file proves the facts about `FieldCoupling.cutoffHamiltonian` that are used to remove the
cutoff in Theorem 3. Here `E = ∑ s, ω s • ν s` is the energy of the modes.

* `FieldCoupling.exists_cutoff_form_bound`: the Hamiltonian is at least `E / 2 - C`, where `C` does
  not depend on the cutoff.
* `FieldCoupling.eventually_cutoff_mulVec`: on a fixed finite-particle vector a large cutoff has no
  effect.
* `CutoffBounds.exists_trace_exp_le`: the partition functions are bounded uniformly in the cutoff.
  By the lower bound and the monotonicity of the trace of the exponential, they are at most
  `Tr e^{-β (E / 2 - C)}`, which is a constant times a product of geometric sums.
* `FieldCoupling.exists_cutoff_tail_le`: up to `ε`, the trace of `e^{-β H}` comes from finitely many
  configurations that do not depend on the cutoff. The expectation of `E` with the weight
  `e^{-β H}` is bounded uniformly in the cutoff by the Peierls–Bogoliubov inequality, and the
  statement follows from Markov's inequality.

The bounds are proved for the Hamiltonian `CutoffForm.ham` of an arbitrary finite-dimensional system
that is coupled to the modes, and specialized at the end.
-/

noncomputable section

namespace SharedBath

namespace CutoffBounds

open scoped Kronecker Matrix ComplexOrder
open CutoffForm

variable {n κ r : Type} [Fintype n] [DecidableEq n] [Fintype κ] [Fintype r] [DecidableEq r]

/-! ## Traces of exponentials -/

/-- The trace of a product of two positive semidefinite matrices is nonnegative. -/
theorem trace_mul_re_nonneg {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨R, hR, hRR, -⟩ := HilbertSchmidt.exists_sqrt hB
  have h : (A * B).trace = (R * A * Rᴴ).trace := by
    rw [← hRR, hR.eq, ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc]
  rw [h]
  exact (Complex.nonneg_iff.1 (hA.mul_mul_conjTranspose_same R).trace_nonneg).1

/-- The trace of the exponential is monotone. -/
theorem trace_exp_le {A A' : Matrix n n ℂ} (hA : A.IsHermitian) (h : (A' - A).PosSemidef) :
    (NormedSpace.exp A).trace.re ≤ (NormedSpace.exp A').trace.re := by
  have h1 := Window.peierls_bogoliubov hA h.isHermitian (c := 0) (by
    rw [zero_mul]
    exact trace_mul_re_nonneg (Window.posDef_exp hA).posSemidef h)
  rwa [Real.exp_zero, one_mul, add_sub_cancel] at h1

/-- The expectation of `B` with the weight `exp A` is at most the trace of `exp (A + B)`. -/
theorem trace_exp_mul_le {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (NormedSpace.exp A * B).trace.re ≤ (NormedSpace.exp (A + B)).trace.re := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Matrix.trace]
  · have hZ := Window.trace_exp_re_pos hA
    set c := (NormedSpace.exp A * B).trace.re / (NormedSpace.exp A).trace.re
    have h1 : c * (NormedSpace.exp A).trace.re = (NormedSpace.exp A * B).trace.re :=
      div_mul_cancel₀ _ hZ.ne'
    refine le_trans ?_ (Window.peierls_bogoliubov hA hB h1.le)
    rw [← h1]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp c]) hZ.le

/-- The partition function of the modes without coupling is bounded uniformly in the cutoff. -/
theorem exists_sum_exp_modeEnergy_le (n : Type) [Fintype n] {ω : r → ℝ} (hω : ∀ s, 0 < ω s)
    {a : ℝ} (ha : 0 < a) (C : ℝ) : ∃ B : ℝ, ∀ d : ℕ,
      ∑ x : n × Levels r d, Real.exp (C - a * modeEnergy ω fun s => (x.2 s : ℕ)) ≤ B := by
  refine ⟨Fintype.card n * (Real.exp C * ∏ s, (1 - Real.exp (-(a * ω s)))⁻¹), fun d => ?_⟩
  have h1 : ∀ ν : Levels r d, Real.exp (C - a * modeEnergy ω fun s => (ν s : ℕ)) =
      Real.exp C * ∏ s, Real.exp (-(a * ω s)) ^ (ν s : ℕ) := fun ν => by
    rw [sub_eq_add_neg, Real.exp_add, modeEnergy, Finset.mul_sum, ← Finset.sum_neg_distrib,
      Real.exp_sum]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [Fintype.sum_prod_type]
  simp only [h1]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    ← Fintype.prod_sum fun s (j : Fin (d + 1)) => Real.exp (-(a * ω s)) ^ (j : ℕ)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun s _ => ?_) fun s _ => ?_) (Real.exp_pos _).le) (Nat.cast_nonneg _)
  · exact Finset.sum_nonneg fun j _ => (pow_pos (Real.exp_pos _) _).le
  · have h2 : Real.exp (-(a * ω s)) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos ha (hω s)))
    rw [Fin.sum_univ_eq_sum_range fun j => Real.exp (-(a * ω s)) ^ j,
      ← tsum_geometric_of_lt_one (Real.exp_pos _).le h2]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le h2).sum_le_tsum _
      fun j _ => (pow_pos (Real.exp_pos _) _).le

/-- The Hamiltonian minus a fraction `θ < 1 / 2` of the energy of the modes has a partition function
that is bounded uniformly in the cutoff. -/
theorem exists_trace_exp_le {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) {W : κ → Matrix n n ℂ}
    (hW : ∀ i, (W i).IsHermitian) (ω : r → ℝ) (hω : ∀ s, 0 < ω s) (u : κ → r → ℝ) {β θ : ℝ}
    (hβ : 0 < β) (hθ : θ < 1 / 2) : ∃ B : ℝ, ∀ d : ℕ,
      (NormedSpace.exp (-(β : ℂ) • ham Q W ω hω u d +
        ((β * θ : ℝ) : ℂ) • energyOp n ω d)).trace.re ≤ B := by
  obtain ⟨C, hC⟩ := exists_posSemidef_ham hQ hW ω hω u
  obtain ⟨B, hB⟩ := exists_sum_exp_modeEnergy_le n hω (mul_pos hβ (sub_pos.2 hθ)) (β * C)
  refine ⟨B, fun d => le_trans ?_ (hB d)⟩
  have h1 : (NormedSpace.exp (Matrix.diagonal fun x : n × Levels r d =>
      ((β * C - β * (1 / 2 - θ) * modeEnergy ω fun s => (x.2 s : ℕ) : ℝ) : ℂ))).trace.re =
      ∑ x : n × Levels r d,
        Real.exp (β * C - β * (1 / 2 - θ) * modeEnergy ω fun s => (x.2 s : ℕ)) := by
    rw [Window.exp_diagonal_ofReal, Matrix.trace_diagonal, ← Complex.ofReal_sum,
      Complex.ofReal_re]
  rw [← h1]
  refine trace_exp_le ?_ ?_
  · refine Matrix.IsHermitian.add ?_ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (ham_isHermitian hQ hW ω hω u d).eq,
        star_neg, Complex.star_def, Complex.conj_ofReal]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (energyOp_isHermitian ω d).eq,
        Complex.star_def, Complex.conj_ofReal]
  · have h2 : (Matrix.diagonal fun x : n × Levels r d =>
        ((β * C - β * (1 / 2 - θ) * modeEnergy ω fun s => (x.2 s : ℕ) : ℝ) : ℂ)) =
        ((β * C : ℝ) : ℂ) • 1 - ((β * (1 / 2 - θ) : ℝ) : ℂ) • energyOp n ω d := by
      rw [← Matrix.diagonal_one, energyOp, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul,
        Matrix.diagonal_sub]
      congr 1
      funext x
      simp
    have h3 : (Matrix.diagonal fun x : n × Levels r d =>
        ((β * C - β * (1 / 2 - θ) * modeEnergy ω fun s => (x.2 s : ℕ) : ℝ) : ℂ)) -
        (-(β : ℂ) • ham Q W ω hω u d + ((β * θ : ℝ) : ℂ) • energyOp n ω d) =
        (β : ℂ) • (ham Q W ω hω u d - (2⁻¹ : ℂ) • energyOp n ω d + (C : ℂ) • 1) := by
      rw [h2]
      push_cast
      module
    rw [h3]
    exact (hC d).smul (Complex.zero_le_real.2 hβ.le)

/-! ## The tail of the heat kernel -/

omit [DecidableEq r] in
theorem modeEnergy_nonneg {ω : r → ℝ} (hω : ∀ s, 0 < ω s) (ν : r → ℕ) : 0 ≤ modeEnergy ω ν :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hω s).le (Nat.cast_nonneg _)

omit [Fintype n] [DecidableEq n] in
theorem isHermitian_neg_smul {A : Matrix n n ℂ} (hA : A.IsHermitian) (β : ℝ) :
    (-(β : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq, star_neg, Complex.star_def,
    Complex.conj_ofReal]

/-- The heat kernels with a cutoff are uniformly concentrated on finitely many configurations. -/
theorem exists_tail_le {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) {W : κ → Matrix n n ℂ}
    (hW : ∀ i, (W i).IsHermitian) (ω : r → ℝ) (hω : ∀ s, 0 < ω s) (u : κ → r → ℝ) {β ε : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) : ∃ S : Finset (n × (r → ℕ)),
      ∀ (d : ℕ) [DecidablePred fun y => levelEmb n r d y ∉ S],
        ∑ y with levelEmb n r d y ∉ S,
          (NormedSpace.exp (-(β : ℂ) • ham Q W ω hω u d) y y).re ≤ ε := by
  obtain ⟨B, hB⟩ := exists_trace_exp_le hQ hW ω hω u hβ (θ := 1 / 4) (by norm_num)
  have hh := fun d => isHermitian_neg_smul (ham_isHermitian hQ hW ω hω u d) β
  have hpos : ∀ d y, 0 ≤ (NormedSpace.exp (-(β : ℂ) • ham Q W ω hω u d) y y).re := fun d y =>
    (Complex.nonneg_iff.1 (Window.posDef_exp (hh d)).posSemidef.diag_nonneg).1
  set M := 4 * B / β with hMdef
  have hM : ∀ d, ∑ y : n × Levels r d, modeEnergy ω (fun s => (y.2 s : ℕ)) *
      (NormedSpace.exp (-(β : ℂ) • ham Q W ω hω u d) y y).re ≤ M := fun d => by
    have h1 : (((β * (1 / 4) : ℝ) : ℂ) • energyOp n ω d).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (energyOp_isHermitian ω d).eq,
        Complex.star_def, Complex.conj_ofReal]
    have h2 := (trace_exp_mul_le (hh d) h1).trans (hB d)
    have h3 : (NormedSpace.exp (-(β : ℂ) • ham Q W ω hω u d) *
        ((β * (1 / 4) : ℝ) : ℂ) • energyOp n ω d).trace.re =
        β * (1 / 4) * ∑ y : n × Levels r d, modeEnergy ω (fun s => (y.2 s : ℕ)) *
          (NormedSpace.exp (-(β : ℂ) • ham Q W ω hω u d) y y).re := by
      rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.trace,
        Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.diag_apply, energyOp, Matrix.mul_diagonal, Complex.re_mul_ofReal, mul_comm]
    rw [h3] at h2
    rw [hMdef, le_div_iff₀ hβ]
    linarith
  have hM0 : 0 ≤ M := (Finset.sum_nonneg fun y _ =>
    mul_nonneg (modeEnergy_nonneg hω _) (hpos 0 y)).trans (hM 0)
  have hR : 0 < M / ε + 1 := by positivity
  obtain ⟨S, hS⟩ : ∃ S : Finset (n × (r → ℕ)), ∀ (d : ℕ) (y : n × Levels r d),
      levelEmb n r d y ∉ S → M / ε + 1 ≤ modeEnergy ω fun s => (y.2 s : ℕ) := by
    refine ⟨Finset.univ ×ˢ Fintype.piFinset fun s => Finset.range ⌈(M / ε + 1) / ω s⌉₊,
      fun d y hy => ?_⟩
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.mem_range, not_forall, not_lt, levelEmb] at hy
    obtain ⟨s, hs⟩ := hy
    have h1 := (div_le_iff₀ (hω s)).1 (Nat.ceil_le.1 hs)
    refine h1.trans ?_
    rw [mul_comm]
    exact Finset.single_le_sum (f := fun s => ω s * ((y.2 s : ℕ) : ℝ))
      (fun s _ => mul_nonneg (hω s).le (Nat.cast_nonneg _)) (Finset.mem_univ s)
  refine ⟨S, fun d _ => le_of_mul_le_mul_left ?_ hR⟩
  have h1 : (M / ε + 1) * ε = M + ε := by field_simp
  rw [h1, Finset.mul_sum]
  refine (Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_right
    (hS d y (Finset.mem_filter.1 hy).2) (hpos d y)).trans ?_
  refine ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ =>
    mul_nonneg (modeEnergy_nonneg hω _) (hpos d y)).trans (hM d)).trans ?_
  exact le_add_of_nonneg_right hε.le

/-! ## The Hamiltonian of Theorem 3 -/

variable {k : ℕ} {b ι : Type} [Fintype b] [DecidableEq b] [Fintype ι] {R d₀ : ℕ}

omit [Fintype r] [DecidableEq r] in
/-- The part of the Hamiltonian that does not act on the modes is self-adjoint. -/
theorem boundedPart_isHermitian (c : FieldCoupling k b ι κ r R d₀) :
    c.boundedPart.IsHermitian := by
  have h0 : (H0 k).IsHermitian := isSelfAdjoint_sum _ fun j _ => Q_isHermitian k j
  refine Matrix.IsHermitian.add (Matrix.IsHermitian.add ?_ ?_)
    (isSelfAdjoint_sum _ fun i _ => c.V_hermitian i)
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, h0.eq, Matrix.conjTranspose_one]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, c.HB_hermitian.eq,
      Matrix.conjTranspose_one]

omit [Fintype r] [DecidableEq r] in
theorem contact_isHermitian (c : FieldCoupling k b ι κ r R d₀) (i : κ) :
    (c.P i ⊗ₖ c.D i).IsHermitian := by
  have h : (c.P i).IsHermitian := c.P_hermitian i
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, h.eq, (c.D_hermitian i).eq]

end CutoffBounds

open scoped Matrix
open Filter CutoffForm CutoffVectors CutoffBounds

variable {k : ℕ} {b ι κ r : Type} [Fintype b] [DecidableEq b] [Fintype ι] [Fintype κ] [Fintype r]
  [DecidableEq r] {R d₀ : ℕ}

/-- The Hamiltonian with a cutoff is self-adjoint. -/
theorem FieldCoupling.cutoffHamiltonian_isHermitian (c : FieldCoupling k b ι κ r R d₀) (d : ℕ) :
    (c.cutoffHamiltonian d).IsHermitian :=
  ham_isHermitian (boundedPart_isHermitian c) (contact_isHermitian c) c.ω c.ω_pos c.u d

/-- The Hamiltonians with a cutoff are bounded from below by half of the energy of the modes,
up to a constant that does not depend on the cutoff. -/
theorem FieldCoupling.exists_cutoff_form_bound (c : FieldCoupling k b ι κ r R d₀) :
    ∃ C : ℝ, ∀ (d : ℕ) (v : (Spins k × b) × Levels r d → ℂ),
      (1 / 2) * ∑ x, (∑ s, c.ω s * (x.2 s : ℕ)) * ‖v x‖ ^ 2 - C * ∑ x, ‖v x‖ ^ 2 ≤
        (star v ⬝ᵥ (c.cutoffHamiltonian d *ᵥ v)).re :=
  exists_form_bound (boundedPart_isHermitian c) (contact_isHermitian c) c.ω c.ω_pos c.u

/-- On a fixed finite-particle vector the cutoff has no effect if it is large. -/
theorem FieldCoupling.eventually_cutoff_mulVec (c : FieldCoupling k b ι κ r R d₀)
    (φ : (Spins k × b) × (r → ℕ) →₀ ℂ) :
    ∀ᶠ d : ℕ in atTop,
      (∀ x, φ x ≠ 0 ∨ c.finiteHamiltonian φ x ≠ 0 → x ∈ Set.range (levelEmb (Spins k × b) r d)) ∧
      ∀ y, (c.cutoffHamiltonian d *ᵥ fun z => φ (levelEmb (Spins k × b) r d z)) y =
        c.finiteHamiltonian φ (levelEmb (Spins k × b) r d y) := by
  have h := (φ.support ∪ (c.finiteHamiltonian φ).support).eventually_all.2
    fun x _ => eventually_mem_range_levelEmb x
  filter_upwards [h, eventually_cutoffHamiltonian_mulVec c φ] with d h1 h2
  refine ⟨fun x hx => h1 x ?_, h2⟩
  rwa [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]

/-- The heat kernels with a cutoff are uniformly concentrated on finitely many
configurations. -/
theorem FieldCoupling.exists_cutoff_tail_le (c : FieldCoupling k b ι κ r R d₀) {β ε : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) : ∃ S : Finset ((Spins k × b) × (r → ℕ)), ∀ d : ℕ,
      open Classical in ∑ y with levelEmb (Spins k × b) r d y ∉ S,
        (NormedSpace.exp (-(β : ℂ) • c.cutoffHamiltonian d) y y).re ≤ ε := by
  obtain ⟨S, hS⟩ := exists_tail_le (boundedPart_isHermitian c) (contact_isHermitian c) c.ω c.ω_pos
    c.u hβ hε
  open Classical in exact ⟨S, fun d => hS d⟩

end SharedBath
