import SharedBath.CompactResolvent

/-!
# Perturbations of diagonal operators in `ℓ²(X)`

Let `D` be the diagonal operator with the real entries `f x ≥ 0` on the finitely supported functions
on `X`, where `f x` tends to infinity along the cofinite filter. Let `B` be a symmetric operator on
the finitely supported functions which is infinitesimally small relative to `D`: for every `ε > 0`
there is a `C` with `‖B φ‖ ≤ ε ‖D φ‖ + C ‖φ‖`. The main result of this file (`exists_isResolvent`)
says that the closure of `D + B` in `ℓ²(X)` has a compact symmetric resolvent. By
`SharedBath/CompactResolvent.lean` it is self-adjoint and has an orthonormal basis of eigenvectors.

For the proof let `G` be the multiplication by `(f x + c)⁻¹`, for a large constant `c`. It is
compact. The operator `B G` has norm at most `1/2`, so `1 + B G` is invertible, and
`(D + B + c) G = 1 + B G`. The resolvent is `R = G (1 + B G)⁻¹`.
-/

noncomputable section

namespace SharedBath

namespace DiagonalPerturbation

open CompactResolvent Filter
open scoped InnerProductSpace lp Topology ENNReal

variable {X : Type}

/-! ## Multiplication operators -/

/-- The multiplication by a bounded function is a bounded operator. -/
theorem exists_mul (g : X → ℂ) {C : ℝ} (hC : 0 ≤ C) (hg : ∀ x, ‖g x‖ ≤ C) :
    ∃ G : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ), ∀ h x, G h x = g x * h x := by
  have hle : ∀ (h : ℓ²(X, ℂ)) x, ‖g x * h x‖ ≤ ‖((C : ℂ) • h) x‖ := fun h x => by
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hg x) (norm_nonneg _)
  have hmem : ∀ h : ℓ²(X, ℂ), Memℓp (fun x => g x * h x) 2 := fun h =>
    (lp.memℓp ((C : ℂ) • h)).mono' (hle h)
  let G₀ : ℓ²(X, ℂ) →ₗ[ℂ] ℓ²(X, ℂ) :=
    { toFun := fun h => ⟨fun x => g x * h x, hmem h⟩
      map_add' := fun h h' => lp.ext (funext fun x => mul_add (g x) (h x) (h' x))
      map_smul' := fun z h => lp.ext (funext fun x => mul_left_comm (g x) z (h x)) }
  refine ⟨G₀.mkContinuous C fun h => ?_, fun h x => rfl⟩
  refine (lp.norm_mono two_ne_zero (hle h)).trans_eq ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]

/-- The multiplication by a function that tends to zero is a compact operator. -/
theorem isCompactOperator_mul [DecidableEq X] {g : X → ℂ} {G : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hG : ∀ h x, G h x = g x * h x) (hg : Tendsto g cofinite (𝓝 0)) : IsCompactOperator G := by
  let F : Finset X → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) := fun s =>
    ∑ x ∈ s, g x •
      (lp.singleContinuousLinearMap ℂ (fun _ => ℂ) 2 x ∘L lp.evalCLM ℂ (fun _ => ℂ) 2 x)
  have hF : ∀ s h y, F s h y = if y ∈ s then g y * h y else 0 := fun s h y => by
    simp only [F, sum_apply, smul_apply, ContinuousLinearMap.comp_apply, lp.coeFn_sum,
      Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, lp.singleContinuousLinearMap_apply,
      lp.single_apply, smul_eq_mul]
    rw [← Finset.sum_ite_eq s y fun c => g c * h c]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Pi.single_apply]
    split_ifs with hc
    · subst hc; rfl
    · rw [mul_zero]
  have hFc : ∀ s, IsCompactOperator (F s) := fun s => by
    have : F s ∈ compactOperator (RingHom.id ℂ) ℓ²(X, ℂ) ℓ²(X, ℂ) :=
      Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _
        ((isCompactOperator_of_locallyCompactSpace_rng
          (lp.singleContinuousLinearMap ℂ (fun _ => ℂ) 2 x)).comp_clm _)
    exact this
  refine isCompactOperator_of_tendsto (l := atTop) (F := F) ?_ (Eventually.of_forall hFc)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hfin : {x | ¬ ‖g x‖ < ε / 2}.Finite := by
    have := (tendsto_zero_iff_norm_tendsto_zero.1 hg).eventually_lt_const (half_pos hε)
    exact this
  refine ⟨hfin.toFinset, fun s hs => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun h => ?_)
    (half_lt_self hε)
  have hle : ∀ y, ‖(F s h - G h) y‖ ≤ ‖(((ε / 2 : ℝ) : ℂ) • h) y‖ := fun y => by
    rw [lp.coeFn_sub, Pi.sub_apply, hF, hG, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
    split_ifs with hy
    · rw [sub_self, norm_zero]; positivity
    · rw [zero_sub, norm_neg, norm_mul]
      refine mul_le_mul_of_nonneg_right (le_of_lt ?_) (norm_nonneg _)
      by_contra hc
      exact hy (hs (hfin.mem_toFinset.2 hc))
  refine (lp.norm_mono two_ne_zero hle).trans_eq ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]

/-! ## Finitely supported functions -/

variable [DecidableEq X]

/-- The finitely supported functions are dense in `ℓ²(X)`. -/
theorem denseRange_finiteVectors : DenseRange (finiteVectors X) := fun h => by
  refine mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top h)
    (Eventually.of_forall fun s => ⟨∑ x ∈ s, Finsupp.single x (h x), ?_⟩)
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [finiteVectors, Finsupp.linearCombination_single, ← lp.single_smul, smul_eq_mul, mul_one]

/-- A pointwise bound implies a bound of the norms. -/
theorem norm_finiteVectors_le {φ ψ : X →₀ ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖φ x‖ ≤ C * ‖ψ x‖) : ‖finiteVectors X φ‖ ≤ C * ‖finiteVectors X ψ‖ := by
  have hle : ∀ x, ‖finiteVectors X φ x‖ ≤ ‖((C : ℂ) • finiteVectors X ψ) x‖ := fun x => by
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hC, finiteVectors_apply, finiteVectors_apply]
    exact h x
  refine (lp.norm_mono two_ne_zero hle).trans_eq ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]

/-- A linear map on the finitely supported functions that is bounded in the norm of `ℓ²(X)` extends
to a bounded operator. -/
theorem exists_extension (S : Module.End ℂ (X →₀ ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ φ, ‖finiteVectors X (S φ)‖ ≤ C * ‖finiteVectors X φ‖) :
    ∃ K : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ),
      (∀ φ, K (finiteVectors X φ) = finiteVectors X (S φ)) ∧ ‖K‖ ≤ C :=
  ⟨(finiteVectors X ∘ₗ S).extendOfNorm (finiteVectors X),
    fun φ => LinearMap.extendOfNorm_eq denseRange_finiteVectors ⟨C, hS⟩ φ,
    LinearMap.opNorm_extendOfNorm_le denseRange_finiteVectors hC hS⟩

/-- The diagonal operator with the entries `g x`. -/
def diag (g : X → ℂ) : Module.End ℂ (X →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun x => Finsupp.single x (g x)

theorem diag_apply (g : X → ℂ) (φ : X →₀ ℂ) (x : X) : diag g φ x = g x * φ x := by
  induction φ using Finsupp.induction_linear with
  | zero => simp
  | add φ ψ hφ hψ => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hφ, hψ, mul_add]
  | single y a =>
    rw [diag, Finsupp.linearCombination_single, Finsupp.smul_apply, Finsupp.single_apply,
      Finsupp.single_apply, smul_eq_mul]
    split_ifs with h
    · rw [h, mul_comm]
    · rw [mul_zero, mul_zero]

theorem onFiniteVectors_apply (T : Module.End ℂ (X →₀ ℂ)) (φ : X →₀ ℂ) :
    onFiniteVectors T ⟨finiteVectors X φ, ⟨φ, rfl⟩⟩ = finiteVectors X (T φ) :=
  congrArg (fun ψ => finiteVectors X (T ψ))
    ((LinearEquiv.ofInjective (finiteVectors X) finiteVectors_injective).symm_apply_apply φ)

/-- The graph of `T` consists of the pairs `(φ, T φ)` with a finitely supported function `φ`. -/
theorem mem_graph_onFiniteVectors (T : Module.End ℂ (X →₀ ℂ)) (p : ℓ²(X, ℂ) × ℓ²(X, ℂ)) :
    p ∈ (onFiniteVectors T).graph ↔ ∃ φ, (finiteVectors X φ, finiteVectors X (T φ)) = p := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨⟨_, φ, rfl⟩, h1, h2⟩
    exact ⟨φ, Prod.ext h1 ((onFiniteVectors_apply T φ).symm.trans h2)⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨⟨finiteVectors X φ, ⟨φ, rfl⟩⟩, rfl, onFiniteVectors_apply T φ⟩

/-! ## Adjoint operators on the finitely supported functions -/

/-- The operators `S` and `S'` on the finitely supported functions are adjoint to each other, for
the inner product of `ℓ²(X)`. -/
def AdjointPair (S S' : Module.End ℂ (X →₀ ℂ)) : Prop :=
  ∀ φ ψ, ⟪finiteVectors X (S φ), finiteVectors X ψ⟫_ℂ =
    ⟪finiteVectors X φ, finiteVectors X (S' ψ)⟫_ℂ

theorem AdjointPair.add {S S' T T' : Module.End ℂ (X →₀ ℂ)} (h : AdjointPair S S')
    (h' : AdjointPair T T') : AdjointPair (S + T) (S' + T') := fun φ ψ => by
  rw [LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, inner_add_left, inner_add_right,
    h φ ψ, h' φ ψ]

theorem AdjointPair.sum {ι : Type} (s : Finset ι) {S S' : ι → Module.End ℂ (X →₀ ℂ)}
    (h : ∀ i ∈ s, AdjointPair (S i) (S' i)) : AdjointPair (∑ i ∈ s, S i) (∑ i ∈ s, S' i) :=
  fun φ ψ => by
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum, map_sum, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun i hi => h i hi φ ψ

/-- Two operators are adjoint to each other if their matrix elements are. -/
theorem adjointPair_of_single {S S' : Module.End ℂ (X →₀ ℂ)}
    (h : ∀ x y, (starRingEnd ℂ) (S (Finsupp.single x 1) y) = S' (Finsupp.single y 1) x) :
    AdjointPair S S' := fun φ ψ => by
  have hs : ∀ (x : X) (a : ℂ), Finsupp.single x a = a • Finsupp.single x 1 := fun x a => by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hι : ∀ x : X, finiteVectors X (Finsupp.single x 1) = lp.single 2 x (1 : ℂ) := fun x => by
    rw [finiteVectors, Finsupp.linearCombination_single, one_smul]
  induction φ using Finsupp.induction_linear with
  | zero => simp only [map_zero, inner_zero_left]
  | add φ φ' h h' => simp only [map_add, inner_add_left, h, h']
  | single x a =>
    induction ψ using Finsupp.induction_linear with
    | zero => simp only [map_zero, inner_zero_right]
    | add ψ ψ' h h' => simp only [map_add, inner_add_right, h, h']
    | single y b =>
      rw [hs x, hs y]
      simp only [map_smul, inner_smul_left, inner_smul_right]
      rw [hι y, hι x, lp.inner_single_left, lp.inner_single_right, finiteVectors_apply,
        finiteVectors_apply, ← h x y]
      simp

/-! ## Operators that are small relative to a diagonal operator -/

section RelativelySmall

/-- The operator `B` is infinitesimally small relative to `D`. -/
def RelativelySmall (D B : Module.End ℂ (X →₀ ℂ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ φ, ‖finiteVectors X (B φ)‖ ≤
    ε * ‖finiteVectors X (D φ)‖ + C * ‖finiteVectors X φ‖

variable {D A B B' : Module.End ℂ (X →₀ ℂ)}

/-- A bounded operator is infinitesimally small relative to every operator. -/
theorem relativelySmall_of_bounded {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ φ, ‖finiteVectors X (B φ)‖ ≤ C * ‖finiteVectors X φ‖) : RelativelySmall D B :=
  fun ε hε => ⟨C, hC, fun φ => (hB φ).trans (le_add_of_nonneg_left (by positivity))⟩

theorem RelativelySmall.add (h : RelativelySmall D B) (h' : RelativelySmall D B') :
    RelativelySmall D (B + B') := fun ε hε => by
  obtain ⟨C, hC, hB⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨C', hC', hB'⟩ := h' (ε / 2) (half_pos hε)
  refine ⟨C + C', add_nonneg hC hC', fun φ => ?_⟩
  rw [LinearMap.add_apply, map_add]
  refine (norm_add_le _ _).trans ((add_le_add (hB φ) (hB' φ)).trans_eq ?_)
  ring

theorem RelativelySmall.sum {ι : Type} (s : Finset ι) {B : ι → Module.End ℂ (X →₀ ℂ)}
    (h : ∀ i ∈ s, RelativelySmall D (B i)) : RelativelySmall D (∑ i ∈ s, B i) :=
  Finset.sum_induction B (RelativelySmall D) (fun _ _ => RelativelySmall.add)
    (relativelySmall_of_bounded le_rfl fun φ => by simp) h

/-- The product of a bounded operator and a small operator is small. -/
theorem RelativelySmall.bounded_mul {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ φ, ‖finiteVectors X (A φ)‖ ≤ K * ‖finiteVectors X φ‖) (h : RelativelySmall D B) :
    RelativelySmall D (A * B) := fun ε hε => by
  obtain ⟨C, hC, hB⟩ := h (ε / (K + 1)) (by positivity)
  refine ⟨K * C, by positivity, fun φ => ?_⟩
  have h1 : K * (ε / (K + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  calc ‖finiteVectors X ((A * B) φ)‖ ≤ K * ‖finiteVectors X (B φ)‖ := hA (B φ)
    _ ≤ K * (ε / (K + 1) * ‖finiteVectors X (D φ)‖ + C * ‖finiteVectors X φ‖) := by
      gcongr
      exact hB φ
    _ = K * (ε / (K + 1)) * ‖finiteVectors X (D φ)‖ + K * C * ‖finiteVectors X φ‖ := by ring
    _ ≤ ε * ‖finiteVectors X (D φ)‖ + K * C * ‖finiteVectors X φ‖ := by gcongr

theorem RelativelySmall.smul (z : ℂ) (h : RelativelySmall D B) : RelativelySmall D (z • B) := by
  have := h.bounded_mul (A := z • 1) (norm_nonneg z) fun φ => by
    rw [LinearMap.smul_apply, map_smul, norm_smul, Module.End.one_apply]
  rwa [smul_mul_assoc, one_mul] at this

/-- If `S' S` is bounded relative to `D`, where `S'` is adjoint to `S`, then `S` is infinitesimally
small relative to `D`, because `‖S φ‖² ≤ ‖φ‖ ‖S' S φ‖`. -/
theorem relativelySmall_of_adjointPair {S S' : Module.End ℂ (X →₀ ℂ)} (h : AdjointPair S S')
    {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hS : ∀ φ, ‖finiteVectors X ((S' * S) φ)‖ ≤
      K * ‖finiteVectors X (D φ)‖ + C * ‖finiteVectors X φ‖) : RelativelySmall D S := fun ε hε => by
  refine ⟨K / (2 * ε) + C + 1, by positivity, fun φ => ?_⟩
  set a := ‖finiteVectors X φ‖
  set d := ‖finiteVectors X (D φ)‖
  have ha : 0 ≤ a := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  have h1 : ‖finiteVectors X (S φ)‖ ^ 2 ≤ a * (K * d + C * a) := by
    have h2 : ‖finiteVectors X (S φ)‖ ^ 2 =
        ‖⟪finiteVectors X φ, finiteVectors X ((S' * S) φ)⟫_ℂ‖ := by
      rw [Module.End.mul_apply, ← h φ (S φ), inner_self_eq_norm_sq_to_K]
      simp
    rw [h2]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hS φ) ha)
  refine le_of_sq_le_sq (h1.trans ?_) (by positivity)
  have h3 : K = 2 * ε * (K / (2 * ε)) := by field_simp
  set q := K / (2 * ε)
  have hq : 0 ≤ q := by positivity
  have h4 : C ≤ (q + C + 1) ^ 2 := by nlinarith
  rw [h3]
  nlinarith [mul_nonneg ha ha, mul_nonneg ha hd, mul_nonneg hd hd,
    mul_nonneg (mul_nonneg hε.le ha) hd, mul_nonneg (mul_nonneg (mul_nonneg hε.le ha) hd) hC,
    mul_le_mul_of_nonneg_right h4 (mul_nonneg ha ha), sq_nonneg (ε * d)]

end RelativelySmall

/-! ## The resolvent -/

section Resolvent

variable {T G₀ : Module.End ℂ (X →₀ ℂ)} {c : ℝ} {G U V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- Suppose that `(T + c) G = U` on the finitely supported functions, where `U` has the inverse `V`.
Then the closure of the graph of `T` consists of the pairs `(x, y)` with `x = G V (y + c x)`. -/
theorem closure_graph_eq (hUV : ∀ h, U (V h) = h) (hVU : ∀ h, V (U h) = h)
    (hG : ∀ φ, G (finiteVectors X φ) = finiteVectors X (G₀ φ)) (hsurj : Function.Surjective G₀)
    (hU : ∀ φ, U (finiteVectors X φ) = finiteVectors X (T (G₀ φ) + (c : ℂ) • G₀ φ)) :
    ((onFiniteVectors T).graph.topologicalClosure : Set (ℓ²(X, ℂ) × ℓ²(X, ℂ))) =
      {p | p.1 = G (V (p.2 + (c : ℂ) • p.1))} := by
  rw [Submodule.topologicalClosure_coe]
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (isClosed_eq continuous_fst (by fun_prop))
    intro p hp
    obtain ⟨φ, rfl⟩ := (mem_graph_onFiniteVectors T p).1 hp
    obtain ⟨ψ, rfl⟩ := hsurj φ
    rw [Set.mem_ofPred_eq, ← map_smul, ← map_add, ← hU, hVU, hG]
  · intro p hp
    rw [Set.mem_ofPred_eq] at hp
    let Φ : ℓ²(X, ℂ) → ℓ²(X, ℂ) × ℓ²(X, ℂ) := fun h => (G h, U h - (c : ℂ) • G h)
    have hΦ : Continuous Φ := by fun_prop
    have hp' : Φ (V (p.2 + (c : ℂ) • p.1)) = p := by
      refine Prod.ext hp.symm ?_
      show U (V (p.2 + (c : ℂ) • p.1)) - (c : ℂ) • G (V (p.2 + (c : ℂ) • p.1)) = p.2
      rw [← hp, hUV, add_sub_cancel_right]
    rw [← hp']
    refine closure_mono ?_
      (image_closure_subset_closure_image hΦ ⟨_, denseRange_finiteVectors _, rfl⟩)
    rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
    refine (mem_graph_onFiniteVectors T _).2 ⟨G₀ φ, Prod.ext (hG φ).symm ?_⟩
    show finiteVectors X (T (G₀ φ)) = U (finiteVectors X φ) - (c : ℂ) • G (finiteVectors X φ)
    rw [hU, hG, map_add, map_smul, add_sub_cancel_right]

/-- In this situation, if `G` is injective, then `T` is closable, and `G V` is the resolvent of the
closure. -/
theorem isResolvent_closure (hUV : ∀ h, U (V h) = h) (hVU : ∀ h, V (U h) = h)
    (hinj : ∀ h, G h = 0 → h = 0) (hG : ∀ φ, G (finiteVectors X φ) = finiteVectors X (G₀ φ))
    (hsurj : Function.Surjective G₀)
    (hU : ∀ φ, U (finiteVectors X φ) = finiteVectors X (T (G₀ φ) + (c : ℂ) • G₀ φ)) :
    IsResolvent (onFiniteVectors T).closure c (G ∘L V) := by
  have hcl := closure_graph_eq hUV hVU hG hsurj hU
  have hclosable : (onFiniteVectors T).IsClosable := by
    refine ⟨(onFiniteVectors T).graph.topologicalClosure.toLinearPMap,
      (Submodule.toLinearPMap_graph_eq _ fun p hp hp0 => ?_).symm⟩
    rw [← SetLike.mem_coe, hcl, Set.mem_ofPred_eq, hp0, smul_zero, add_zero] at hp
    rw [← hUV p.2, hinj _ hp.symm, map_zero]
  intro x y
  rw [← hclosable.graph_closure_eq_closure_graph, ← SetLike.mem_coe, hcl]
  rfl

/-- If `T` is symmetric, then so is this resolvent. -/
theorem isSymmetric_resolvent (hUV : ∀ h, U (V h) = h) (hVU : ∀ h, V (U h) = h)
    (hT : AdjointPair T T) (hG : ∀ φ, G (finiteVectors X φ) = finiteVectors X (G₀ φ))
    (hU : ∀ φ, U (finiteVectors X φ) = finiteVectors X (T (G₀ φ) + (c : ℂ) • G₀ φ)) :
    (G ∘L V).IsSymmetric := by
  have hdense : DenseRange fun φ => U (finiteVectors X φ) :=
    DenseRange.comp (g := U) (Function.Surjective.denseRange fun h => ⟨V h, hUV h⟩)
      denseRange_finiteVectors U.continuous
  intro g g'
  refine hdense.induction_on₂ (p := fun g g' => ⟪G (V g), g'⟫_ℂ = ⟪g, G (V g')⟫_ℂ) ?_ ?_ g g'
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro φ φ'
    rw [hVU, hVU, hG, hG, hU, hU, map_add, map_add, map_smul, map_smul, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hT]

end Resolvent

/-- Let `D` be diagonal with entries `f x ≥ 0` that tend to infinity, and let `B` be symmetric and
infinitesimally small relative to `D`. Then the closure of `D + B` has a compact symmetric
resolvent. -/
theorem exists_isResolvent {D B : Module.End ℂ (X →₀ ℂ)} {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : Tendsto f cofinite atTop) (hD : ∀ φ x, D φ x = f x * φ x) (hB : AdjointPair B B)
    (hs : RelativelySmall D B) :
    ∃ (c : ℝ) (R : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)), IsResolvent (onFiniteVectors (D + B)).closure c R ∧
      R.IsSymmetric ∧ IsCompactOperator R := by
  obtain ⟨C, hC, hrel⟩ := hs (1 / 4) (by norm_num)
  obtain ⟨c, hc, hCc⟩ : ∃ c : ℝ, 0 < c ∧ 4 * C ≤ c := ⟨4 * C + 1, by positivity, by linarith⟩
  have hfc : ∀ x, 0 < f x + c := fun x => add_pos_of_nonneg_of_pos (hf0 x) hc
  have hfc' : ∀ x, ((f x : ℂ) + c) ≠ 0 := fun x => by exact_mod_cast (hfc x).ne'
  let g : X → ℂ := fun x => (((f x + c)⁻¹ : ℝ) : ℂ)
  have hgn : ∀ x, ‖g x‖ = (f x + c)⁻¹ := fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hfc x).le)]
  have hgC : ∀ x, ‖g x‖ ≤ c⁻¹ := fun x => by
    rw [hgn]
    exact inv_anti₀ hc (le_add_of_nonneg_left (hf0 x))
  have hg0 : ∀ x, g x ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (inv_ne_zero (hfc x).ne')
  obtain ⟨G, hG⟩ := exists_mul g (inv_nonneg.2 hc.le) hgC
  have hGc : IsCompactOperator G := by
    refine isCompactOperator_mul hG (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
    simp_rw [hgn]
    exact (tendsto_atTop_add_const_right _ c hf).inv_tendsto_atTop
  have hGι : ∀ φ, G (finiteVectors X φ) = finiteVectors X (diag g φ) := fun φ =>
    lp.ext (funext fun x => by rw [hG, finiteVectors_apply, finiteVectors_apply, diag_apply])
  have hinj : ∀ h, G h = 0 → h = 0 := fun h h0 => lp.ext (funext fun x => by
    have := hG h x
    rw [h0, lp.coeFn_zero, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (hg0 x))
  have h1 : ∀ φ, D (diag g φ) + (c : ℂ) • diag g φ = φ := fun φ => Finsupp.ext fun x => by
    rw [Finsupp.add_apply, Finsupp.smul_apply, hD, diag_apply, smul_eq_mul, ← add_mul, ← mul_assoc]
    simp only [g]
    push_cast
    rw [mul_inv_cancel₀ (hfc' x), one_mul]
  have h2 : Function.Surjective (diag g) := fun φ =>
    ⟨D φ + (c : ℂ) • φ, Finsupp.ext fun x => by
      rw [diag_apply, Finsupp.add_apply, Finsupp.smul_apply, hD, smul_eq_mul, ← add_mul,
        ← mul_assoc]
      simp only [g]
      push_cast
      rw [inv_mul_cancel₀ (hfc' x), one_mul]⟩
  have hKb : ∀ φ, ‖finiteVectors X ((B ∘ₗ diag g) φ)‖ ≤ 1 / 2 * ‖finiteVectors X φ‖ := fun φ => by
    have h3 : ‖finiteVectors X (D (diag g φ))‖ ≤ 1 * ‖finiteVectors X φ‖ :=
      norm_finiteVectors_le zero_le_one fun x => by
        rw [hD, diag_apply, ← mul_assoc, norm_mul, norm_mul, hgn, Complex.norm_real,
          Real.norm_of_nonneg (hf0 x)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [← div_eq_mul_inv, div_le_one (hfc x)]
        linarith
    have h4 : ‖finiteVectors X (diag g φ)‖ ≤ c⁻¹ * ‖finiteVectors X φ‖ :=
      norm_finiteVectors_le (inv_nonneg.2 hc.le) fun x => by
        rw [diag_apply, norm_mul]
        exact mul_le_mul_of_nonneg_right (hgC x) (norm_nonneg _)
    have h5 : C * c⁻¹ ≤ 1 / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hc]
      linarith
    calc ‖finiteVectors X ((B ∘ₗ diag g) φ)‖
        ≤ 1 / 4 * ‖finiteVectors X (D (diag g φ))‖ + C * ‖finiteVectors X (diag g φ)‖ := hrel _
      _ ≤ 1 / 4 * (1 * ‖finiteVectors X φ‖) + C * (c⁻¹ * ‖finiteVectors X φ‖) := by gcongr
      _ = (1 / 4 + C * c⁻¹) * ‖finiteVectors X φ‖ := by ring
      _ ≤ 1 / 2 * ‖finiteVectors X φ‖ := by
        gcongr
        linarith
  obtain ⟨K, hK, hKn⟩ := exists_extension (B ∘ₗ diag g) (C := 1 / 2) (by norm_num) hKb
  obtain ⟨u, hu⟩ : IsUnit (1 + K) := by
    have := isUnit_one_sub_of_norm_lt_one (x := -K) (by rw [norm_neg]; linarith)
    rwa [sub_neg_eq_add] at this
  let V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) := (u⁻¹ : (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))ˣ)
  have hUV : ∀ h, (1 + K) (V h) = h := fun h => by
    rw [← hu]
    exact congrArg (fun A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) => A h) u.mul_inv
  have hVU : ∀ h, V ((1 + K) h) = h := fun h => by
    rw [← hu]
    exact congrArg (fun A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) => A h) u.inv_mul
  have hU : ∀ φ, (1 + K) (finiteVectors X φ) =
      finiteVectors X ((D + B) (diag g φ) + (c : ℂ) • diag g φ) := fun φ => by
    rw [LinearMap.add_apply, add_right_comm, h1, map_add, add_apply, hK, one_apply_eq_self]
    rfl
  have hD' : AdjointPair D D := adjointPair_of_single fun x y => by
    rw [hD, hD, map_mul, Complex.conj_ofReal, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : x = y
    · subst h
      simp
    · simp [h, Ne.symm h]
  exact ⟨c, G ∘L V, isResolvent_closure hUV hVU hinj hGι h2 hU,
    isSymmetric_resolvent hUV hVU (hD'.add hB) hGι hU, hGc.comp_clm V⟩

end DiagonalPerturbation

end SharedBath
