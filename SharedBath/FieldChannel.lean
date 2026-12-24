import SharedBath.Cutoff
import SharedBath.Diamond
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.lpHolder

/-!
# The storage channel for a bath with harmonic modes

The storage channel `fieldStorageChannel` is defined by partial traces over an infinite-dimensional
space, and the operators in it are defined by their values on an orthonormal basis. This file shows
that the definition makes sense, and it expresses the channel by expectations in the Gibbs state.

* `evolution_basis`, `gibbs_basis`, `blockIsometry_basis`: the bounded operators in the definition
  exist, so none of them is the default value of `boundedExtension`.
* `hasSum_inner_diagonal`: let `ρ` be diagonal in the orthonormal basis `ψ`, with summable
  eigenvalues `p i`. Then the trace of `A ρ B` in another orthonormal basis converges to
  `∑ i, p i ⟨ψ i, B A ψ i⟩`. The double series converges absolutely by Bessel's inequality.
* `fieldStorageChannel_summable`, `fieldStorageChannel_single`: the sums in the definition of the
  channel converge, and the matrix elements of the channel are the expectations of the operators
  `readWrite` in the Gibbs state.
* `fieldStorageChannel_tendsto_top`: the channel at zero temperature is the limit of the channels
  for `β → ∞`. Relative to the lowest level, the Gibbs weights are `e^{-β x i}` with `x i ≥ 0`. They
  converge to one if `x i = 0` and to zero otherwise, and `e^{-x i}` is a summable bound for them.
* `diamondNorm_le_of_tendsto`: an upper bound for the diamond norm is preserved under limits.
-/

noncomputable section

namespace SharedBath

open scoped ENNReal Topology InnerProductSpace InnerProduct lp
open Filter

namespace FieldChannel

/-! ## Bounded operators with given values on an orthonormal basis -/

section BoundedExtension

variable {E E' I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E']

/-- `boundedExtension ψ v` maps `ψ i` to `v i` if there is a bounded operator that does so. -/
lemma boundedExtension_basis {ψ : HilbertBasis I ℂ E} {v : I → E'}
    (h : ∃ A : E →L[ℂ] E', ∀ i, A (ψ i) = v i) (i : I) : boundedExtension ψ v (ψ i) = v i := by
  rw [boundedExtension, dite_eq_left h]
  exact h.choose_spec i

/-- A bounded operator is determined by its values on an orthonormal basis. -/
lemma ext_basis (ψ : HilbertBasis I ℂ E) {A B : E →L[ℂ] E'} (h : ∀ i, A (ψ i) = B (ψ i)) :
    A = B := by
  ext v
  have hA := (ψ.hasSum_repr v).mapL A
  have hB := (ψ.hasSum_repr v).mapL B
  simp only [map_smul, h] at hA hB
  exact hA.unique hB

/-- For bounded coefficients `c i` there is a bounded operator with `ψ i ↦ c i • ψ i`. -/
lemma exists_diagonal (ψ : HilbertBasis I ℂ E) {c : I → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ i, ‖c i‖ ≤ C) : ∃ A : E →L[ℂ] E, ∀ i, A (ψ i) = c i • ψ i := by
  classical
  let D : ℓ²(I, ℂ) →L[ℂ] ℓ²(I, ℂ) :=
    lp.mapCLM 2 (fun i => c i • ContinuousLinearMap.id ℂ ℂ) hC fun i => by
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans (hc i)
  refine ⟨ψ.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L D ∘L
    ψ.repr.toContinuousLinearEquiv.toContinuousLinearMap, fun i => ?_⟩
  apply ψ.repr.injective
  ext j
  by_cases h : j = i
  · subst h; simp [D, ψ.repr_self]
  · simp [D, ψ.repr_self, h]

/-- For an orthonormal family `v i` there is a bounded operator with `ψ i ↦ v i`. -/
lemma exists_of_orthonormal [CompleteSpace E'] (ψ : HilbertBasis I ℂ E) {v : I → E'}
    (hv : Orthonormal ℂ v) : ∃ A : E →L[ℂ] E', ∀ i, A (ψ i) = v i := by
  classical
  refine ⟨hv.orthogonalFamily.linearIsometry.toContinuousLinearMap ∘L
    ψ.repr.toContinuousLinearEquiv.toContinuousLinearMap, fun i => ?_⟩
  simp [ψ.repr_self, OrthogonalFamily.linearIsometry_apply_single]

end BoundedExtension

/-! ## The operators in the definition of the storage channel -/

section Operators

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {T : E →ₗ.[ℂ] E}

/-- The time evolution multiplies the eigenvector `ψ i` by the phase `e^{-it E i}`. -/
theorem evolution_basis (e : Eigenbasis T I) (t : ℝ) (i : I) :
    e.evolution t (e.basis i) = Complex.exp (-(Complex.I * t * e.energy i)) • e.basis i :=
  boundedExtension_basis (exists_diagonal e.basis zero_le_one fun j => by
    rw [Complex.norm_exp]; simp) i

lemma gibbsWeight_nonneg (e : Eigenbasis T I) (β : ℝ≥0∞) (i : I) : 0 ≤ e.gibbsWeight β i := by
  unfold Eigenbasis.gibbsWeight
  split_ifs <;> positivity

/-- The Gibbs state multiplies the eigenvector `ψ i` by its probability. If the Gibbs weights are
not summable, then both sides are zero. -/
theorem gibbs_basis (e : Eigenbasis T I) (β : ℝ≥0∞) (i : I) :
    e.gibbs β (e.basis i) =
      ((e.gibbsWeight β i / ∑' j, e.gibbsWeight β j : ℝ) : ℂ) • e.basis i := by
  refine boundedExtension_basis (exists_diagonal e.basis zero_le_one fun j => ?_) i
  have h0 : 0 ≤ ∑' j, e.gibbsWeight β j := tsum_nonneg (gibbsWeight_nonneg e β)
  rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (gibbsWeight_nonneg e β j) h0)]
  by_cases h : Summable (e.gibbsWeight β)
  · exact div_le_one_of_le₀ (h.le_tsum j fun l _ => gibbsWeight_nonneg e β l) h0
  · simp [tsum_eq_zero_of_not_summable h]

/-- The operator `blockIsometry F a` maps `|x⟩ ⊗ |y⟩` to `∑ z, F z (a, x) • |z⟩ ⊗ |y⟩`, for every
finite matrix `F`. -/
theorem blockIsometry_basis {n c Y : Type} [Fintype n] [Finite c] (F : Matrix n (Fin 2 × c) ℂ)
    (a : Fin 2) (q : c × Y) :
    blockIsometry F a (stdBasis (c × Y) q) = ∑ z, F z (a, q.1) • stdBasis (n × Y) (z, q.2) := by
  classical
  have := Fintype.ofFinite c
  refine boundedExtension_basis ?_ q
  choose W hW using fun z : n => exists_of_orthonormal (stdBasis Y)
    ((stdBasis (n × Y)).orthonormal.comp _ (Prod.mk_right_injective z))
  choose V hV using fun x : c => exists_of_orthonormal (stdBasis Y)
    ((stdBasis (c × Y)).orthonormal.comp _ (Prod.mk_right_injective x))
  have hV' : ∀ x (q : c × Y),
      ((V x)†) (stdBasis _ q) = if q.1 = x then stdBasis Y q.2 else 0 := fun x q => by
    apply (stdBasis Y).repr.injective
    ext y
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
      ContinuousLinearMap.adjoint_inner_right, hV, Function.comp_apply,
      orthonormal_iff_ite.1 (stdBasis (c × Y)).orthonormal]
    by_cases h : q.1 = x
    · rw [ite_eq_left h, orthonormal_iff_ite.1 (stdBasis Y).orthonormal]
      simp [Prod.ext_iff, h]
    · rw [ite_eq_right h, inner_zero_right, ite_eq_right fun h' => h (by rw [← h'])]
  refine ⟨∑ z, ∑ x, F z (a, x) • (W z ∘L (V x)†), fun q => ?_⟩
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, hV']
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single q.1]
  · simp [hW]
  · intro x _ hx
    simp [hx.symm]
  · simp

end Operators

/-! ## Traces in two orthonormal bases -/

section Trace

variable {E E' I X : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E']

/-- A nonnegative double series converges if the sums over the rows have a summable bound. -/
lemma summable_of_rows {g : I × X → ℝ} (hg : ∀ q, 0 ≤ g q) {w : I → ℝ} (hw : Summable w)
    (h1 : ∀ i, Summable fun x => g (i, x)) (h2 : ∀ i, ∑' x, g (i, x) ≤ w i) : Summable g :=
  (summable_prod_of_nonneg hg).2
    ⟨h1, Summable.of_nonneg_of_le (fun i => tsum_nonneg fun x => hg (i, x)) h2 hw⟩

/-- The diagonal matrix elements of a bounded operator are at most its norm. -/
lemma norm_inner_basis_le (ψ : HilbertBasis I ℂ E) (A : E →L[ℂ] E) (i : I) :
    ‖⟪ψ i, A (ψ i)⟫_ℂ‖ ≤ ‖A‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  simpa [ψ.orthonormal.1 i] using A.le_opNorm (ψ i)

/-- The expectation of a bounded operator in a state with the eigenvalues `p i` converges. -/
lemma summable_mul_inner (ψ : HilbertBasis I ℂ E) {p : I → ℂ} (hp : Summable p)
    (A : E →L[ℂ] E) : Summable fun i => p i * ⟪ψ i, A (ψ i)⟫_ℂ :=
  (hp.norm.mul_right ‖A‖).of_norm_bounded fun i => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_inner_basis_le ψ A i) (norm_nonneg _)

variable [CompleteSpace E] [CompleteSpace E']

/-- For summable numbers `p i` the double series `∑ i, ∑ x, p i ⟨ψ i, B φ x⟩ ⟨φ x, A ψ i⟩` converges
absolutely. -/
lemma summable_double (φ : HilbertBasis X ℂ E') (ψ : HilbertBasis I ℂ E) {p : I → ℂ}
    (hp : Summable p) (A : E →L[ℂ] E') (B : E' →L[ℂ] E) :
    Summable fun q : I × X =>
      p q.1 * (⟪ψ q.1, B (φ q.2)⟫_ℂ * ⟪φ q.2, A (ψ q.1)⟫_ℂ) := by
  have h1 : ∀ (S : E →L[ℂ] E') (i : I), ∑' x, ‖⟪φ x, S (ψ i)⟫_ℂ‖ ^ 2 ≤ ‖S‖ ^ 2 := fun S i =>
    (φ.orthonormal.tsum_inner_products_le (S (ψ i))).trans <| by
      gcongr
      simpa [ψ.orthonormal.1 i] using S.le_opNorm (ψ i)
  have h2 : ∀ (S : E →L[ℂ] E') (i : I), Summable fun x => ‖⟪φ x, S (ψ i)⟫_ℂ‖ ^ 2 := fun S i =>
    φ.orthonormal.inner_products_summable (S (ψ i))
  have h3 : Summable fun q : I × X =>
      ‖p q.1‖ * (‖⟪φ q.2, (B†) (ψ q.1)⟫_ℂ‖ ^ 2 + ‖⟪φ q.2, A (ψ q.1)⟫_ℂ‖ ^ 2) := by
    refine summable_of_rows (fun q => by positivity) (hp.norm.mul_right (‖B†‖ ^ 2 + ‖A‖ ^ 2))
      (fun i => ((h2 (B†) i).add (h2 A i)).mul_left ‖p i‖) fun i => ?_
    dsimp only
    rw [tsum_mul_left, (h2 (B†) i).tsum_add (h2 A i)]
    exact mul_le_mul_of_nonneg_left (add_le_add (h1 (B†) i) (h1 A i)) (norm_nonneg _)
  refine h3.of_norm_bounded fun q => ?_
  have h4 : ‖⟪ψ q.1, B (φ q.2)⟫_ℂ‖ = ‖⟪φ q.2, (B†) (ψ q.1)⟫_ℂ‖ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, norm_inner_symm]
  rw [norm_mul, norm_mul, h4]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  nlinarith [sq_nonneg (‖⟪φ q.2, (B†) (ψ q.1)⟫_ℂ‖ - ‖⟪φ q.2, A (ψ q.1)⟫_ℂ‖),
    norm_nonneg ⟪φ q.2, (B†) (ψ q.1)⟫_ℂ, norm_nonneg ⟪φ q.2, A (ψ q.1)⟫_ℂ]

/-- Let `ρ` be diagonal in the orthonormal basis `ψ`, with summable eigenvalues `p i`. Then the
trace of `A ρ B` in the orthonormal basis `φ` converges to `∑ i, p i ⟨ψ i, B A ψ i⟩`. -/
theorem hasSum_inner_diagonal (φ : HilbertBasis X ℂ E') (ψ : HilbertBasis I ℂ E) {p : I → ℂ}
    (hp : Summable p) {ρ : E →L[ℂ] E} (hρ : ∀ i, ρ (ψ i) = p i • ψ i) (A : E →L[ℂ] E')
    (B : E' →L[ℂ] E) :
    HasSum (fun x => ⟪φ x, A (ρ (B (φ x)))⟫_ℂ) (∑' i, p i * ⟪ψ i, (B ∘L A) (ψ i)⟫_ℂ) := by
  have hF := summable_double φ ψ hp A B
  have h1 : ∀ i, HasSum (fun x => p i * (⟪ψ i, B (φ x)⟫_ℂ * ⟪φ x, A (ψ i)⟫_ℂ))
      (p i * ⟪ψ i, (B ∘L A) (ψ i)⟫_ℂ) := fun i => by
    have h := (φ.hasSum_inner_mul_inner ((B†) (ψ i)) (A (ψ i))).mul_left (p i)
    simpa only [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply] using h
  have h2 : ∀ x, HasSum (fun i => p i * (⟪ψ i, B (φ x)⟫_ℂ * ⟪φ x, A (ψ i)⟫_ℂ))
      ⟪φ x, A (ρ (B (φ x)))⟫_ℂ := fun x => by
    have h := (ψ.hasSum_repr (B (φ x))).mapL (innerSL ℂ (φ x) ∘L A ∘L ρ)
    refine h.congr_fun fun i => ?_
    simp only [ContinuousLinearMap.comp_apply, map_smul, hρ, ψ.repr_apply_apply,
      innerSL_apply_apply, smul_eq_mul]
    ring
  rw [(hF.hasSum.prod_fiberwise h1).tsum_eq]
  exact ((Equiv.prodComm X I).hasSum_iff.2 hF.hasSum).prod_fiberwise h2

end Trace

/-! ## The partial trace -/

section TraceOut

variable {ℋ X I : Type} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Let `ρ` be diagonal in the orthonormal basis `ψ`, with summable eigenvalues `p i`. Then the sum
in the definition of the partial trace of `U (|m⟩⟨m'| ⊗ Tr_A ρ) U†` converges, and its value is the
expectation of `readWrite J U m m' a a'` in the state `ρ`. -/
theorem hasSum_traceOut (J : Fin 2 → ℓ²(X, ℂ) →L[ℂ] ℋ) (U : ℋ →L[ℂ] ℋ) (ψ : HilbertBasis I ℂ ℋ)
    {p : I → ℂ} (hp : Summable p) {ρ : ℋ →L[ℂ] ℋ} (hρ : ∀ i, ρ (ψ i) = p i • ψ i)
    (m m' a a' : Fin 2) :
    HasSum (fun x =>
        ⟪J a (stdBasis X x), (U ∘L writeUnit J ρ m m' ∘L U†) (J a' (stdBasis X x))⟫_ℂ)
      (∑' i, p i * ⟪ψ i, readWrite J U m m' a a' (ψ i)⟫_ℂ) := by
  have h1 := hasSum_sum (s := Finset.univ) fun (c : Fin 2) _ =>
    hasSum_inner_diagonal (stdBasis X) ψ hp hρ ((J a)† ∘L U ∘L J m ∘L (J c)†)
      (J c ∘L (J m')† ∘L U† ∘L J a')
  rw [← Summable.tsum_finsetSum fun c _ => summable_mul_inner ψ hp
    ((J c ∘L (J m')† ∘L U† ∘L J a') ∘L ((J a)† ∘L U ∘L J m ∘L (J c)†))] at h1
  convert h1 using 1
  · ext x
    simp only [writeUnit, ContinuousLinearMap.comp_apply, sum_apply, map_sum, inner_sum,
      ContinuousLinearMap.adjoint_inner_right]
  · refine tsum_congr fun i => ?_
    simp only [readWrite, ContinuousLinearMap.comp_apply, sum_apply, inner_sum, Finset.mul_sum]

/-- On the matrix unit `|m⟩⟨m'|` the write, evolve, read channel is a single partial trace. -/
lemma swapEvolveTrace_single (J : Fin 2 → ℓ²(X, ℂ) →L[ℂ] ℋ) (U ρ : ℋ →L[ℂ] ℋ) (m m' : Fin 2) :
    swapEvolveTrace J U ρ (Matrix.single m m' 1) =
      traceOut J (U ∘L writeUnit J ρ m m' ∘L U†) := by
  change ∑ i, ∑ j, Matrix.single m m' (1 : ℂ) i j •
    traceOut J (U ∘L writeUnit J ρ i j ∘L U†) = _
  rw [Finset.sum_eq_single m, Finset.sum_eq_single m']
  · simp
  · intro j _ hj
    simp [hj.symm]
  · simp
  · intro i _ hi
    simp [hi.symm]
  · simp

/-- The matrix elements of a map on `2 × 2` matrices in terms of its values at the matrix units. -/
lemma apply_eq_sum_single (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (τ : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    Φ τ i j = ∑ m, ∑ m', τ m m' * Φ (Matrix.single m m' 1) i j := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single τ]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
  rw [← mul_one (τ m m'), ← smul_eq_mul, ← Matrix.smul_single, map_smul]
  simp

end TraceOut

/-! ## The limit of zero temperature -/

section ZeroTemperature

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {T : E →ₗ.[ℂ] E}

/-- If the weights `e^{-x i}` are summable, then the infimum of the numbers `x i` is attained. -/
lemma exists_forall_le [Nonempty I] {x : I → ℝ} (h : Summable fun i => Real.exp (-x i)) :
    ∃ i₀, ∀ i, x i₀ ≤ x i := by
  obtain ⟨i₁⟩ := ‹Nonempty I›
  have h1 : {i | x i ≤ x i₁}.Finite := by
    have h2 := h.tendsto_cofinite_zero.eventually (gt_mem_nhds (Real.exp_pos (-x i₁)))
    refine (Filter.eventually_cofinite.1 h2).subset fun i hi => ?_
    simpa using hi
  obtain ⟨i₀, hi₀, hmin⟩ := Set.exists_min_image _ x h1 ⟨i₁, by simp⟩
  simp only [Set.mem_ofPred_eq] at hi₀ hmin
  exact ⟨i₀, fun i => (le_total (x i) (x i₁)).elim (hmin i) hi₀.trans⟩

/-- For `x ≥ 0` the number `e^{-β x}` converges for `β → ∞` to one if `x = 0`, and to zero
otherwise. -/
lemma tendsto_exp_neg_mul {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun β : ℝ => Real.exp (-(β * x))) atTop (𝓝 (if x = 0 then 1 else 0)) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · rw [ite_eq_right hx.ne']
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hx)

/-- If `x i ≥ 0` and the weights `e^{-x i}` are summable, then for bounded coefficients `a i` the
sum `∑ i, e^{-β x i} a i` converges for `β → ∞` to the sum of the `a i` with `x i = 0`. -/
lemma tendsto_tsum_exp {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (h : Summable fun i => Real.exp (-x i))
    {a : I → ℂ} {C : ℝ} (ha : ∀ i, ‖a i‖ ≤ C) :
    Tendsto (fun β : ℝ => ∑' i, (Real.exp (-(β * x i)) : ℂ) * a i) atTop
      (𝓝 (∑' i, ((if x i = 0 then 1 else 0 : ℝ) : ℂ) * a i)) := by
  refine tendsto_tsum_of_dominated_convergence (h.mul_right C) (fun i =>
    ((Complex.continuous_ofReal.tendsto _).comp (tendsto_exp_neg_mul (hx i))).mul_const _) ?_
  filter_upwards [eventually_ge_atTop 1] with β hβ i
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul (Real.exp_le_exp.2 (neg_le_neg (le_mul_of_one_le_left (hx i) hβ))) (ha i)
    (norm_nonneg _) (Real.exp_pos _).le

/-- The expectation with the normalized weights `w i` is a quotient of two sums. -/
lemma tsum_normalized (w : I → ℝ) (a : I → ℂ) :
    ∑' i, ((w i / ∑' j, w j : ℝ) : ℂ) * a i = (∑' i, (w i : ℂ) * a i) / ∑' i, (w i : ℂ) * 1 := by
  rw [← tsum_div_const]
  refine tsum_congr fun i => ?_
  simp only [mul_one, Complex.ofReal_div, Complex.ofReal_tsum]
  ring

/-- The Gibbs weights at a finite temperature. -/
lemma gibbsWeight_ofReal (e : Eigenbasis T I) {β : ℝ} (hβ : 0 ≤ β) (i : I) :
    e.gibbsWeight (ENNReal.ofReal β) i = Real.exp (-(β * e.energy i)) := by
  simp [Eigenbasis.gibbsWeight, ENNReal.toReal_ofReal hβ]

/-- The Gibbs weights at zero temperature, in terms of the energies relative to the lowest one. -/
lemma gibbsWeight_top (e : Eigenbasis T I) {i₀ : I} (h₀ : ∀ i, e.energy i₀ ≤ e.energy i) (i : I) :
    e.gibbsWeight ∞ i = if e.energy i - e.energy i₀ = 0 then 1 else 0 := by
  have : Nonempty I := ⟨i₀⟩
  have h : ⨅ j, e.energy j = e.energy i₀ :=
    le_antisymm (ciInf_le ⟨e.energy i₀, by rintro _ ⟨j, rfl⟩; exact h₀ j⟩ i₀) (le_ciInf h₀)
  simp [Eigenbasis.gibbsWeight, h, sub_eq_zero]

/-- If the Gibbs weights are summable at `β = 1`, then the lowest level is finitely degenerate, so
the Gibbs weights at zero temperature are summable. -/
lemma summable_gibbsWeight_top (e : Eigenbasis T I)
    (h : Summable fun i => Real.exp (-e.energy i)) : Summable (e.gibbsWeight ∞) := by
  rcases isEmpty_or_nonempty I with hI | hI
  · exact summable_empty
  obtain ⟨i₀, h₀⟩ := exists_forall_le h
  refine Summable.of_nonneg_of_le (gibbsWeight_nonneg e ∞) (fun i => ?_)
    (h.mul_left (Real.exp (e.energy i₀)))
  rw [gibbsWeight_top e h₀, ← Real.exp_add]
  split_ifs with hi
  · exact Real.one_le_exp (by linarith)
  · positivity

/-- For bounded coefficients `a i` the expectation `∑ i, p i a i` with the Gibbs probabilities `p i`
converges for `β → ∞` to the expectation at zero temperature. -/
theorem tendsto_expectation (e : Eigenbasis T I) (h : Summable fun i => Real.exp (-e.energy i))
    {a : I → ℂ} {C : ℝ} (ha : ∀ i, ‖a i‖ ≤ C) :
    Tendsto (fun β : ℝ => ∑' i, ((e.gibbsWeight (ENNReal.ofReal β) i /
        ∑' j, e.gibbsWeight (ENNReal.ofReal β) j : ℝ) : ℂ) * a i) atTop
      (𝓝 (∑' i, ((e.gibbsWeight ∞ i / ∑' j, e.gibbsWeight ∞ j : ℝ) : ℂ) * a i)) := by
  rcases isEmpty_or_nonempty I with hI | hI
  · simp
  obtain ⟨i₀, h₀⟩ := exists_forall_le h
  have hx : ∀ i, 0 ≤ e.energy i - e.energy i₀ := fun i => sub_nonneg.2 (h₀ i)
  have hs : Summable fun i => Real.exp (-(e.energy i - e.energy i₀)) :=
    (h.mul_left (Real.exp (e.energy i₀))).congr fun i => by
      rw [← Real.exp_add]
      ring_nf
  have hne : ∑' i, (e.gibbsWeight ∞ i : ℂ) * 1 ≠ 0 := by
    have h1 := (summable_gibbsWeight_top e h).le_tsum i₀ fun j _ => gibbsWeight_nonneg e ∞ j
    rw [gibbsWeight_top e h₀, sub_self, ite_eq_left rfl] at h1
    simp only [mul_one, ← Complex.ofReal_tsum]
    exact Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le h1).ne'
  have hnum := tendsto_tsum_exp hx hs ha
  have hden := tendsto_tsum_exp (a := fun _ => 1) (C := 1) hx hs fun _ => by simp
  simp only [← gibbsWeight_top e h₀] at hnum hden
  rw [tsum_normalized]
  refine (hnum.div hden hne).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with β hβ
  have hw : ∀ i, e.gibbsWeight (ENNReal.ofReal β) i = Real.exp (-(β * e.energy i₀)) *
      Real.exp (-(β * (e.energy i - e.energy i₀))) := fun i => by
    rw [gibbsWeight_ofReal e hβ, ← Real.exp_add]
    ring_nf
  simp only [hw, tsum_mul_left, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  exact (tsum_normalized _ a).symm

end ZeroTemperature

end FieldChannel

open FieldChannel

/-! ## The storage channel -/

section Storage

variable {k : ℕ} {b ι κ r : Type} [Fintype b] [DecidableEq b] [Fintype ι] [Fintype κ] [Fintype r]
  [DecidableEq r] {R d₀ : ℕ}

/-- If the Gibbs weights are summable, then the sums over the standard basis in the definition of
the storage channel converge. -/
theorem fieldStorageChannel_summable {K : LocalCleaners} {G I : Type} [Fintype G] [DecidableEq G]
    (fac : LogicalFactorization K k G) {c : FieldCoupling k b ι κ r R d₀}
    (e : Eigenbasis c.hamiltonian I) {β : ℝ≥0∞} (hβ : Summable (e.gibbsWeight β)) (t : ℝ)
    (m m' a a' : Fin 2) :
    Summable fun x => ⟪blockIsometry fac.frame a (stdBasis ((G × b) × (r → ℕ)) x),
      (e.evolution t ∘L writeUnit (blockIsometry fac.frame) (e.gibbs β) m m' ∘L (e.evolution t)†)
        (blockIsometry fac.frame a' (stdBasis ((G × b) × (r → ℕ)) x))⟫_ℂ :=
  (hasSum_traceOut _ _ e.basis (Complex.summable_ofReal.2 (hβ.div_const _)) (gibbs_basis e β)
    m m' a a').summable

/-- The matrix elements of the storage channel as expectations in the Gibbs state. -/
theorem fieldStorageChannel_single {K : LocalCleaners} {G I : Type} [Fintype G] [DecidableEq G]
    (fac : LogicalFactorization K k G) {c : FieldCoupling k b ι κ r R d₀}
    (e : Eigenbasis c.hamiltonian I) {β : ℝ≥0∞} (hβ : Summable (e.gibbsWeight β)) (t : ℝ)
    (m m' a a' : Fin 2) :
    fieldStorageChannel fac e β t (Matrix.single m m' 1) a a' =
      ∑' i, ((e.gibbsWeight β i / ∑' j, e.gibbsWeight β j : ℝ) : ℂ) *
        ⟪e.basis i, readWrite (blockIsometry fac.frame) (e.evolution t) m m' a a'
          (e.basis i)⟫_ℂ := by
  rw [fieldStorageChannel, swapEvolveTrace_single]
  exact (hasSum_traceOut _ _ e.basis (Complex.summable_ofReal.2 (hβ.div_const _)) (gibbs_basis e β)
    m m' a a').tsum_eq

/-- The storage channel at zero temperature is the limit of the channels at finite temperature. -/
theorem fieldStorageChannel_tendsto_top {K : LocalCleaners} {G I : Type} [Fintype G]
    [DecidableEq G] (fac : LogicalFactorization K k G) {c : FieldCoupling k b ι κ r R d₀}
    (e : Eigenbasis c.hamiltonian I)
    (hsum : ∀ β : ℝ, 0 < β → Summable fun i => Real.exp (-(β * e.energy i))) (t : ℝ)
    (τ : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    Tendsto (fun β : ℝ => fieldStorageChannel fac e (ENNReal.ofReal β) t τ i j) atTop
      (𝓝 (fieldStorageChannel fac e ∞ t τ i j)) := by
  have h : Summable fun i => Real.exp (-e.energy i) := by simpa using hsum 1 one_pos
  simp only [apply_eq_sum_single _ τ]
  refine tendsto_finsetSum _ fun m _ => tendsto_finsetSum _ fun m' _ => Tendsto.const_mul _ ?_
  rw [fieldStorageChannel_single fac e (summable_gibbsWeight_top e h)]
  refine (tendsto_expectation e h (norm_inner_basis_le e.basis _)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  refine (fieldStorageChannel_single fac e ?_ t m m' i j).symm
  exact (hsum β hβ).congr fun l => (gibbsWeight_ofReal e hβ.le l).symm

end Storage

/-! ## The diamond norm of a limit -/

/-- The diamond norm is lower semicontinuous: if the maps `Φ x` converge to `Ψ` and their diamond
norms are eventually at most `ε`, then the diamond norm of `Ψ` is at most `ε`. -/
theorem diamondNorm_le_of_tendsto {α : Type} {l : Filter α} [l.NeBot]
    {Φ : α → Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    {Ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ τ i j, Tendsto (fun x => Φ x τ i j) l (𝓝 (Ψ τ i j))) {ε : ℝ}
    (hle : ∀ᶠ x in l, diamondNorm (Φ x) ≤ ε) : diamondNorm Ψ ≤ ε := by
  set δ : α → ℝ := fun x => ∑ i, ∑ j, ∑ a, ∑ b, ‖(Ψ - Φ x) (Matrix.single i j 1) a b‖
  have hδ : Tendsto (fun x => ε + δ x) l (𝓝 ε) := by
    have h1 : Tendsto δ l (𝓝 (∑ _i : Fin 2, ∑ _j : Fin 2, ∑ _a : Fin 2, ∑ _b : Fin 2, (0 : ℝ))) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun a _ =>
        tendsto_finsetSum _ fun b _ => by
          simpa using ((h (Matrix.single i j 1) a b).const_sub (Ψ (Matrix.single i j 1) a b)).norm
    simpa using h1.const_add ε
  refine csSup_le (Diamond.nonempty_diamondSet Ψ) ?_
  rintro s ⟨n, X, hX, rfl⟩
  refine ge_of_tendsto hδ (hle.mono fun x hx => ?_)
  have h1 : ampliation Ψ n X = ampliation (Φ x) n X + ampliation (Ψ - Φ x) n X := by
    ext p q
    rw [Matrix.add_apply, Readout.ampliation_apply, Readout.ampliation_apply,
      Readout.ampliation_apply, LinearMap.sub_apply, Matrix.sub_apply, add_sub_cancel]
  rw [h1]
  refine (TraceNorm.traceNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((isLUB_diamondNorm (Φ x)).1 ⟨n, X, hX, rfl⟩).trans hx
  · exact (Diamond.traceNorm_ampliation_le _ n X).trans
      (mul_le_of_le_one_right (by positivity) hX)

end SharedBath
