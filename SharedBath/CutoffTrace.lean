import SharedBath.CutoffStrong

/-!
# Convergence of traces

Let the Hermitian matrices `H d` approximate the operator `T` on the finitely supported functions
on `X`, in the sense of `CutoffStrong.Approximates`, and let `e` be an orthonormal basis of
eigenvectors `ψ i` of the closure of `T`, with eigenvalues `E i`. This file proves

* `summable_exp`: the numbers `e^{-β E i}` are summable;
* `tendsto_trace`: if the matrices `A d` are uniformly bounded and converge strongly to `G`, then
  `Tr (e^{-β H d} A d)` converges to `∑ i, e^{-β E i} ⟨ψ i, G ψ i⟩`.

With `R d = e^{-β H d / 2}` the trace is the sum of `⟨R d δ_x, A d R d δ_x⟩` over the standard
basis. The summands converge, and the sums are uniformly concentrated on finite sets, so the sums
converge (`tendsto_tsum_of_tight`). The limit is the sum of `⟨S δ_x, G S δ_x⟩`, where `S` is the
operator with `S ψ i = e^{-β E i / 2} ψ i`. This sum is computed in the basis `ψ`
(`tsum_inner_eq`).
-/

noncomputable section

namespace SharedBath.CutoffTrace

open Filter Topology CutoffOperator CutoffStrong
open scoped Matrix InnerProductSpace InnerProduct lp Matrix.Norms.L2Operator

/-! ## Sums that are uniformly concentrated on finite sets -/

section Tight

variable {X : Type*} {a : ℕ → X → ℂ} {a₀ : X → ℂ}

/-- If the sums of `a d` are concentrated on finite sets, uniformly in `d`, then the pointwise limit
of `a d` is summable. -/
theorem summable_of_tight (ha : ∀ x, Tendsto (fun d => a d x) atTop (𝓝 (a₀ x)))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ S : Finset X, ∀ d, ∀ F : Finset X, Disjoint F S →
      ∑ x ∈ F, ‖a d x‖ ≤ ε) : Summable a₀ := by
  refine summable_iff_vanishing_norm.2 fun ε hε => ?_
  obtain ⟨S, hS⟩ := htail (ε / 2) (by positivity)
  refine ⟨S, fun F hF => (norm_sum_le _ _).trans_lt ?_⟩
  have h : ∑ x ∈ F, ‖a₀ x‖ ≤ ε / 2 :=
    le_of_tendsto' (tendsto_finsetSum F fun x _ => (ha x).norm) fun d => hS d F hF
  linarith

/-- If the sums of `a d` are concentrated on finite sets, uniformly in `d`, then the pointwise
convergence of `a d` implies the convergence of the sums. -/
theorem tendsto_tsum_of_tight (ha : ∀ x, Tendsto (fun d => a d x) atTop (𝓝 (a₀ x)))
    (hsum : ∀ d, Summable (a d))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ S : Finset X, ∀ d, ∀ F : Finset X, Disjoint F S →
      ∑ x ∈ F, ‖a d x‖ ≤ ε) :
    Tendsto (fun d => ∑' x, a d x) atTop (𝓝 (∑' x, a₀ x)) := by
  classical
  have h3 : TendstoUniformly (fun (S : Finset X) d => ∑ x ∈ S, a d x) (fun d => ∑' x, a d x)
      atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    obtain ⟨S, hS⟩ := htail (ε / 2) (by positivity)
    filter_upwards [eventually_ge_atTop S] with S' hS' d
    have h4 : Tendsto (fun F : Finset X => ∑ x ∈ F, a d x) atTop (𝓝 (∑' x, a d x)) :=
      (hsum d).hasSum
    have h5 : ‖∑' x, a d x - ∑ x ∈ S', a d x‖ ≤ ε / 2 := by
      refine le_of_tendsto (h4.sub_const _).norm ?_
      filter_upwards [eventually_ge_atTop S'] with F hF
      rw [← Finset.sum_sdiff hF, add_sub_cancel_right]
      exact (norm_sum_le _ _).trans
        (hS d _ (Finset.disjoint_of_subset_right hS' Finset.sdiff_disjoint))
    rw [dist_eq_norm]
    linarith
  exact h3.tendsto_of_eventually_tendsto
    (Eventually.of_forall fun S => tendsto_finsetSum S fun x _ => ha x)
    (summable_of_tight ha htail).hasSum

end Tight

/-! ## The trace of `S G S` in two orthonormal bases -/

section Parseval

variable {X I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Parseval's identity for a Hilbert basis. -/
theorem hasSum_sq_norm_inner (ψ : HilbertBasis I ℂ E) (ξ : E) :
    HasSum (fun i => ‖⟪ψ i, ξ⟫_ℂ‖ ^ 2) (‖ξ‖ ^ 2) := by
  rw [← Complex.hasSum_ofReal]
  have h := ψ.hasSum_inner_mul_inner ξ ξ
  rw [inner_self_eq_norm_sq_to_K] at h
  convert h using 1
  · funext i
    rw [← inner_conj_symm ξ (ψ i), ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  · push_cast
    rfl

variable [CompleteSpace E] (b : HilbertBasis X ℂ E) (ψ : HilbertBasis I ℂ E) {S : E →L[ℂ] E}
  {s : I → ℝ}

omit [CompleteSpace E] in
/-- The matrix elements of an operator `S` between two orthonormal bases are square summable if the
numbers `‖S (b x)‖²` are summable. -/
theorem summable_sq_norm_inner {T : E →L[ℂ] E} (hsum : Summable fun x => ‖T (b x)‖ ^ 2) :
    Summable fun p : X × I => ‖⟪ψ p.2, T (b p.1)⟫_ℂ‖ ^ 2 := by
  have h0 : 0 ≤ fun p : X × I => ‖⟪ψ p.2, T (b p.1)⟫_ℂ‖ ^ 2 := fun p => sq_nonneg _
  refine (summable_prod_of_nonneg h0).2
    ⟨fun x => (hasSum_sq_norm_inner ψ (T (b x))).summable, hsum.congr fun x => ?_⟩
  exact (hasSum_sq_norm_inner ψ (T (b x))).tsum_eq.symm

omit [CompleteSpace E] in
include b in
/-- If a symmetric operator `S` is Hilbert–Schmidt, then its eigenvalues are square summable. -/
theorem summable_sq_eigenvalue (hS : ∀ ξ η, ⟪S ξ, η⟫_ℂ = ⟪ξ, S η⟫_ℂ)
    (hs : ∀ i, S (ψ i) = (s i : ℂ) • ψ i) (hsum : Summable fun x => ‖S (b x)‖ ^ 2) :
    Summable fun i => s i ^ 2 := by
  have h0 : 0 ≤ fun p : I × X => ‖⟪ψ p.1, S (b p.2)⟫_ℂ‖ ^ 2 := fun p => sq_nonneg _
  have h1 := ((summable_prod_of_nonneg h0).1 (summable_sq_norm_inner b ψ hsum).prod_symm).2
  refine h1.congr fun i => ?_
  have h2 : ∀ x, ‖⟪ψ i, S (b x)⟫_ℂ‖ ^ 2 = s i ^ 2 * ‖⟪b x, ψ i⟫_ℂ‖ ^ 2 := fun x => by
    rw [← hS, hs, inner_smul_left, norm_mul, mul_pow, Complex.conj_ofReal, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, norm_inner_symm]
  simp only [h2]
  rw [tsum_mul_left, (hasSum_sq_norm_inner b _).tsum_eq, ψ.orthonormal.1 i, one_pow, mul_one]

/-- The trace of `S G S` for a symmetric Hilbert–Schmidt operator `S` and a bounded operator `G`,
computed in an orthonormal basis `b` and in an orthonormal basis of eigenvectors of `S`. -/
theorem tsum_inner_eq (hS : ∀ ξ η, ⟪S ξ, η⟫_ℂ = ⟪ξ, S η⟫_ℂ)
    (hs : ∀ i, S (ψ i) = (s i : ℂ) • ψ i) (hsum : Summable fun x => ‖S (b x)‖ ^ 2)
    (G : E →L[ℂ] E) :
    ∑' x, ⟪S (b x), G (S (b x))⟫_ℂ = ∑' i, ((s i ^ 2 : ℝ) : ℂ) * ⟪ψ i, G (ψ i)⟫_ℂ := by
  have h1 := summable_sq_norm_inner b ψ hsum
  have h2 : Summable fun p : X × I => ‖⟪ψ p.2, (G ∘L S) (b p.1)⟫_ℂ‖ ^ 2 := by
    refine summable_sq_norm_inner b ψ ((hsum.mul_left (‖G‖ ^ 2)).of_nonneg_of_le
      (fun x => by positivity) fun x => ?_)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (G.le_opNorm _) 2
  have h3 : Summable fun p : X × I => ⟪S (b p.1), ψ p.2⟫_ℂ * ⟪ψ p.2, G (S (b p.1))⟫_ℂ := by
    refine (h1.add h2).of_norm_bounded fun p => ?_
    rw [norm_mul, norm_inner_symm]
    change ‖⟪ψ p.2, S (b p.1)⟫_ℂ‖ * ‖⟪ψ p.2, G (S (b p.1))⟫_ℂ‖ ≤
      ‖⟪ψ p.2, S (b p.1)⟫_ℂ‖ ^ 2 + ‖⟪ψ p.2, G (S (b p.1))⟫_ℂ‖ ^ 2
    nlinarith [sq_nonneg (‖⟪ψ p.2, S (b p.1)⟫_ℂ‖ - ‖⟪ψ p.2, G (S (b p.1))⟫_ℂ‖),
      sq_nonneg (‖⟪ψ p.2, S (b p.1)⟫_ℂ‖ + ‖⟪ψ p.2, G (S (b p.1))⟫_ℂ‖)]
  calc ∑' x, ⟪S (b x), G (S (b x))⟫_ℂ
      = ∑' x, ∑' i, ⟪S (b x), ψ i⟫_ℂ * ⟪ψ i, G (S (b x))⟫_ℂ :=
        tsum_congr fun x => (ψ.tsum_inner_mul_inner _ _).symm
    _ = ∑' i, ∑' x, ⟪S (b x), ψ i⟫_ℂ * ⟪ψ i, G (S (b x))⟫_ℂ :=
        (Summable.tsum_comm (f := fun x i => ⟪S (b x), ψ i⟫_ℂ * ⟪ψ i, G (S (b x))⟫_ℂ) h3).symm
    _ = _ := tsum_congr fun i => by
        have h4 : ∀ x, ⟪S (b x), ψ i⟫_ℂ * ⟪ψ i, G (S (b x))⟫_ℂ =
            (s i : ℂ) * (⟪S ((G†) (ψ i)), b x⟫_ℂ * ⟪b x, ψ i⟫_ℂ) := fun x => by
          rw [hS, hs, inner_smul_right, hS, ContinuousLinearMap.adjoint_inner_left]
          ring
        simp only [h4]
        rw [tsum_mul_left, b.tsum_inner_mul_inner, hS, hs, inner_smul_right,
          ContinuousLinearMap.adjoint_inner_left]
        push_cast
        ring

end Parseval

/-! ## Convergence of the traces -/

section Matrix

variable {X Y : Type} [Fintype Y] [DecidableEq Y] (g : Y ↪ X)

theorem inner_extend_extend {R : Matrix Y Y ℂ} (hR : R.IsHermitian) (A : Matrix Y Y ℂ) (y : Y) :
    ⟪extend g R (stdBasis X (g y)), extend g A (extend g R (stdBasis X (g y)))⟫_ℂ =
      (R * A * R) y y := by
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_extend, hR.eq]
  have h : extend g R (extend g A (extend g R (stdBasis X (g y)))) =
      extend g (R * A * R) (stdBasis X (g y)) := by
    rw [extend_mul, extend_mul]
    rfl
  rw [h, inner_extend]

/-- The trace of a product of matrices as a sum over the standard basis of `ℓ²(X)`. -/
theorem tsum_inner_extend {R : Matrix Y Y ℂ} (hR : R.IsHermitian) (A : Matrix Y Y ℂ) :
    ∑' x, ⟪extend g R (stdBasis X x), extend g A (extend g R (stdBasis X x))⟫_ℂ =
      (R * R * A).trace := by
  have h : ∀ x ∉ Finset.univ.map g,
      ⟪extend g R (stdBasis X x), extend g A (extend g R (stdBasis X x))⟫_ℂ = 0 := fun x hx => by
    rw [extend_basis_eq_zero g R (by simpa using hx), inner_zero_left]
  rw [tsum_eq_sum h, Finset.sum_map, Matrix.mul_assoc, Matrix.trace_mul_comm]
  exact Finset.sum_congr rfl fun y _ => inner_extend_extend g hR A y

/-- The norm of a column of `R` is a diagonal element of `R * R`. -/
theorem norm_extend_sq {R : Matrix Y Y ℂ} (hR : R.IsHermitian) (y : Y) :
    ‖extend g R (stdBasis X (g y))‖ ^ 2 = ((R * R) y y).re := by
  have h := inner_extend_extend g hR 1 y
  rw [← incl_single, extend_incl, extend_one_incl, inner_self_eq_norm_sq_to_K, Matrix.mul_one] at h
  rw [← incl_single, extend_incl, ← h]
  norm_cast

omit [DecidableEq Y] in
/-- A sum over a set `F` that does not meet `S` is at most the sum over the points of the range of
`g` that are not in `S`, if the summands are nonnegative and vanish outside of the range. -/
theorem sum_le_sum_filter [DecidableEq X] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hp0 : ∀ x, x ∉ Set.range g → p x = 0) {F S : Finset X} (h : Disjoint F S) :
    ∑ x ∈ F, p x ≤ ∑ y with g y ∉ S, p (g y) := by
  classical
  rw [← Finset.sum_map _ g p, ← Finset.sum_filter_of_ne (s := F) (p := fun x => x ∈ Set.range g)
    fun x _ hx => by_contra fun h1 => hx (hp0 x h1)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hp x
  obtain ⟨hx1, y, rfl⟩ := Finset.mem_filter.1 hx
  exact Finset.mem_map.2
    ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.disjoint_left.1 h hx1⟩, rfl⟩

/-- The summands of the trace in `tsum_inner_extend` are bounded by the diagonal of `R * R`. -/
theorem sum_norm_inner_extend_le [DecidableEq X] {R A : Matrix Y Y ℂ} (hR : R.IsHermitian) {B : ℝ}
    (hA : ‖A‖ ≤ B) {F S : Finset X} (h : Disjoint F S) :
    ∑ x ∈ F, ‖⟪extend g R (stdBasis X x), extend g A (extend g R (stdBasis X x))⟫_ℂ‖ ≤
      B * ∑ y with g y ∉ S, ((R * R) y y).re := by
  have h1 : ∀ x, ‖⟪extend g R (stdBasis X x), extend g A (extend g R (stdBasis X x))⟫_ℂ‖ ≤
      B * ‖extend g R (stdBasis X x)‖ ^ 2 := fun x => by
    refine (norm_inner_le_norm _ _).trans ?_
    have h2 := (extend g A).le_of_opNorm_le ((norm_extend_le g A).trans hA)
      (extend g R (stdBasis X x))
    refine (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans (le_of_eq ?_)
    ring
  have h2 := sum_le_sum_filter g (p := fun x => ‖extend g R (stdBasis X x)‖ ^ 2)
    (fun x => sq_nonneg _) (fun x hx => by rw [extend_basis_eq_zero g R hx]; simp) h
  simp only [norm_extend_sq g hR] at h2
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h2 ((norm_nonneg A).trans hA)

end Matrix

section Approximates

variable {X : Type} [DecidableEq X] {Y : ℕ → Type} [∀ d, Fintype (Y d)] [∀ d, DecidableEq (Y d)]
  {g : ∀ d, Y d ↪ X} {H : ∀ d, Matrix (Y d) (Y d) ℂ} {T : Module.End ℂ (X →₀ ℂ)} {I : Type}

/-- The projections onto `ℂ^(Y d)` converge strongly to the identity. -/
theorem strongLimit_one (h : Approximates g H T) : StrongLimit g (fun _ => 1) 1 := by
  refine ⟨⟨1, fun d => TraceNorm.norm_one_le⟩, tendsto_of_basis (stdBasis X) (B := 1)
    (fun d => (norm_extend_le _ _).trans TraceNorm.norm_one_le) fun x => ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h.eventually_eq (Finsupp.single x 1)] with d hd
  obtain ⟨y, hy⟩ := hd.1 x (Or.inl (by simp))
  rw [← hy, ← incl_single, extend_one_incl]
  rfl

/-- The matrices `R d = e^{-β H d / 2}` converge strongly to the symmetric operator
`S = e^{-β H / 2}`. -/
theorem exists_sqrt_heat (h : Approximates g H T) (e : Eigenbasis (onFiniteVectors T).closure I)
    {β : ℝ} (hβ : 0 < β) :
    ∃ (R : ∀ d, Matrix (Y d) (Y d) ℂ) (S : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)),
      (∀ d, (R d).IsHermitian) ∧ (∀ d, R d * R d = NormedSpace.exp (-(β : ℂ) • H d)) ∧
      StrongLimit g R S ∧ (∀ ξ η, ⟪S ξ, η⟫_ℂ = ⟪ξ, S η⟫_ℂ) ∧
      ∀ i, S (e.basis i) = ((Real.exp (-(β * e.energy i) / 2) : ℝ) : ℂ) • e.basis i := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ((-(β / 2) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hz0 : z.re ≤ 0 := by rw [hz, Complex.ofReal_re]; linarith
  obtain ⟨S, hS1, hS2⟩ := h.exists_exp e hz0
  have hR : ∀ d, (NormedSpace.exp (z • H d)).IsHermitian := fun d => by
    refine Matrix.IsHermitian.exp ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (h.hermitian d).eq, hz, Complex.star_def,
      Complex.conj_ofReal]
  have hsymm : S = S† := hS2.eq_adjoint (by simpa only [(hR _).eq] using hS2)
  refine ⟨fun d => NormedSpace.exp (z • H d), S, hR, fun d => ?_, hS2, fun ξ η => ?_, fun i => ?_⟩
  · rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, hz]
    congr 2
    push_cast
    ring
  · conv_rhs => rw [hsymm, ContinuousLinearMap.adjoint_inner_right]
  · rw [hS1 i, Complex.ofReal_exp, hz]
    congr 2
    push_cast
    ring

/-- The operator `S = e^{-β H / 2}` is symmetric and Hilbert–Schmidt, and if the matrices `A d`
converge strongly to `G`, then the traces `Tr (e^{-β H d} A d)` converge to the trace of `S G S` in
the standard basis. -/
theorem exists_heat (h : Approximates g H T) (e : Eigenbasis (onFiniteVectors T).closure I) {β : ℝ}
    (hβ : 0 < β) : ∃ S : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ), (∀ ξ η, ⟪S ξ, η⟫_ℂ = ⟪ξ, S η⟫_ℂ) ∧
      (∀ i, S (e.basis i) = ((Real.exp (-(β * e.energy i) / 2) : ℝ) : ℂ) • e.basis i) ∧
      (Summable fun x => ‖S (stdBasis X x)‖ ^ 2) ∧
      ∀ (A : ∀ d, Matrix (Y d) (Y d) ℂ) (G : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)), StrongLimit g A G →
        Tendsto (fun d => (NormedSpace.exp (-(β : ℂ) • H d) * A d).trace) atTop
          (𝓝 (∑' x, ⟪S (stdBasis X x), G (S (stdBasis X x))⟫_ℂ)) := by
  obtain ⟨R, S, hR, hRR, hRS, hS1, hS2⟩ := exists_sqrt_heat h e hβ
  have hconv : ∀ (A : ∀ d, Matrix (Y d) (Y d) ℂ) (G : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)),
      StrongLimit g A G → ∀ x, Tendsto (fun d => ⟪extend (g d) (R d) (stdBasis X x),
        extend (g d) (A d) (extend (g d) (R d) (stdBasis X x))⟫_ℂ) atTop
        (𝓝 ⟪S (stdBasis X x), G (S (stdBasis X x))⟫_ℂ) := fun A G hA x => by
    obtain ⟨B, hB⟩ := hA.bounded
    exact (hRS.tendsto _).inner
      (tendsto_apply (fun d => (norm_extend_le _ _).trans (hB d)) hA.tendsto (hRS.tendsto _))
  have htail : ∀ (A : ∀ d, Matrix (Y d) (Y d) ℂ) (G : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)),
      StrongLimit g A G → ∀ ε : ℝ, 0 < ε → ∃ F₀ : Finset X, ∀ d, ∀ F : Finset X, Disjoint F F₀ →
        ∑ x ∈ F, ‖⟪extend (g d) (R d) (stdBasis X x),
          extend (g d) (A d) (extend (g d) (R d) (stdBasis X x))⟫_ℂ‖ ≤ ε := by
    intro A G hA ε hε
    obtain ⟨B, hB⟩ := hA.bounded
    obtain ⟨F₀, hF₀⟩ := h.tail_le β hβ (ε / (|B| + 1)) (by positivity)
    refine ⟨F₀, fun d F hF => (sum_norm_inner_extend_le (g d) (hR d)
      ((hB d).trans ((le_abs_self B).trans (lt_add_one _).le)) hF).trans ?_⟩
    rw [hRR]
    calc _ ≤ (|B| + 1) * (ε / (|B| + 1)) := mul_le_mul_of_nonneg_left (hF₀ d) (by positivity)
      _ = ε := by field_simp
  refine ⟨S, hS1, hS2, ?_, fun A G hA => ?_⟩
  · have h1 := summable_of_tight (hconv _ _ (strongLimit_one h)) (htail _ _ (strongLimit_one h))
    refine h1.norm.congr fun x => ?_
    change ‖⟪S (stdBasis X x), S (stdBasis X x)⟫_ℂ‖ = _
    rw [inner_self_eq_norm_sq_to_K, norm_pow]
    simp
  · refine (tendsto_tsum_of_tight (hconv A G hA) (fun d => ?_) (htail A G hA)).congr fun d => ?_
    · refine summable_of_ne_finset_zero (s := Finset.univ.map (g d)) fun x hx => ?_
      rw [extend_basis_eq_zero (g d) _ (by simpa using hx), inner_zero_left]
    · rw [tsum_inner_extend (g d) (hR d), hRR]

theorem exp_half_sq (x : ℝ) : Real.exp (-x / 2) ^ 2 = Real.exp (-x) := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The Gibbs weights of the eigenvectors are summable. -/
theorem summable_exp (h : Approximates g H T) (e : Eigenbasis (onFiniteVectors T).closure I) {β : ℝ}
    (hβ : 0 < β) : Summable fun i => Real.exp (-(β * e.energy i)) := by
  obtain ⟨S, hS1, hS2, hS3, -⟩ := exists_heat h e hβ
  exact (summable_sq_eigenvalue (stdBasis X) e.basis hS1 hS2 hS3).congr fun i => exp_half_sq _

/-- If the matrices `A d` converge strongly to `G`, then the traces `Tr (e^{-β H d} A d)` converge
to `∑ i, e^{-β E i} ⟨ψ i, G ψ i⟩`. -/
theorem tendsto_trace (h : Approximates g H T) (e : Eigenbasis (onFiniteVectors T).closure I)
    {β : ℝ} (hβ : 0 < β) {A : ∀ d, Matrix (Y d) (Y d) ℂ} {G : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hA : StrongLimit g A G) :
    Tendsto (fun d => (NormedSpace.exp (-(β : ℂ) • H d) * A d).trace) atTop
      (𝓝 (∑' i, ((Real.exp (-(β * e.energy i)) : ℝ) : ℂ) * ⟪e.basis i, G (e.basis i)⟫_ℂ)) := by
  obtain ⟨S, hS1, hS2, hS3, hS4⟩ := exists_heat h e hβ
  have h1 := hS4 A G hA
  rw [tsum_inner_eq (stdBasis X) e.basis hS1 hS2 hS3 G] at h1
  simpa only [exp_half_sq] using h1

end Approximates

end SharedBath.CutoffTrace
