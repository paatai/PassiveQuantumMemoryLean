import SharedBath.Cutoff
import SharedBath.CutoffTrace

/-!
# The limit of the channels with a cutoff

The matrix elements of the channel `swapEvolveRead` are expectations in the state `ρ` of operators
that are products of the time evolution, its adjoint, and operators on the space `ℂ^S` without the
modes. In the model with a cutoff `d` the latter are matrices of the form `N ⊗ 1`, and in the model
without a cutoff they are the operators `N ⊗ 1` in `ℓ²(S × (r → ℕ))`.

* `colBlock F a` is the matrix of the map `ξ ↦ F (a ⊗ ξ)`.
* `swapEvolveRead_single` is the formula for the matrix elements of the channel.
* `tensorId Y N` is the operator `N ⊗ 1` from `ℓ²(c × Y)` to `ℓ²(n × Y)`.
* `strongLimit_kronecker_one`: the matrices `N ⊗ 1` converge strongly to the operator `N ⊗ 1`.
* `tendsto_swapEvolveRead`: the matrix elements of the channel converge if the Hamiltonians with a
  cutoff approximate an operator `T` in the sense of `CutoffStrong.Approximates`.
-/

noncomputable section

namespace SharedBath.CutoffRead

open Filter Topology CutoffOperator CutoffStrong CutoffTrace
open scoped Kronecker Matrix ENNReal InnerProductSpace InnerProduct Matrix.Norms.L2Operator lp

/-! ## The channel as an expectation -/

section Channel

variable {n c : Type}

/-- The matrix of the map `ξ ↦ F (a ⊗ ξ)` from `ℂ^c` to `ℂ^n`. -/
def colBlock (F : Matrix n (Fin 2 × c) ℂ) (a : Fin 2) : Matrix n c ℂ := fun x z => F x (a, z)

variable [Fintype n] [Fintype c]

/-- The matrix elements of `Tr_C [W (|m⟩⟨m'| ⊗ σ) W†]` as traces of products of blocks of `W`. -/
theorem partialTraceRight_single (W : Matrix (Fin 2 × c) (Fin 2 × c) ℂ) (σ : Matrix c c ℂ)
    (m m' a a' : Fin 2) :
    partialTraceRight (W * (Matrix.single m m' 1 ⊗ₖ σ) * Wᴴ) a a' =
      ((Matrix.of fun x y => W (a, x) (m, y)) * σ *
        (Matrix.of fun x y => W (a', x) (m', y))ᴴ).trace := by
  simp only [partialTraceRight, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single m' (fun j _ hj => ?_) (by simp)]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single m (fun j _ hj => ?_) (by simp)]
    · simp
    · simp [hj.symm]
  · simp [hj.symm]

omit [Fintype c] in
/-- The partial trace over `A` in terms of the maps `ξ ↦ F (a ⊗ ξ)`. -/
theorem partialTraceLeft_conj (F : Matrix n (Fin 2 × c) ℂ) (ρ : Matrix n n ℂ) :
    partialTraceLeft (Fᴴ * ρ * F) = ∑ i, (colBlock F i)ᴴ * ρ * colBlock F i := by
  ext x y
  rw [Matrix.sum_apply]
  rfl

/-- The matrix elements of the channel at the matrix units are expectations in the state `ρ`. -/
theorem swapEvolveRead_single (F : Matrix n (Fin 2 × c) ℂ) (U ρ : Matrix n n ℂ)
    (m m' a a' : Fin 2) :
    swapEvolveRead F U ρ (Matrix.single m m' 1) a a' =
      (ρ * ∑ i, colBlock F i * (colBlock F m')ᴴ * (Uᴴ * (colBlock F a' * (colBlock F a)ᴴ * (U *
        (colBlock F m * (colBlock F i)ᴴ))))).trace := by
  change partialTraceRight ((Fᴴ * U * F) * (Matrix.single m m' 1 ⊗ₖ partialTraceLeft (Fᴴ * ρ * F)) *
    (Fᴴ * U * F)ᴴ) a a' = _
  rw [partialTraceRight_single, partialTraceLeft_conj]
  change ((colBlock F a)ᴴ * U * colBlock F m * (∑ i, (colBlock F i)ᴴ * ρ * colBlock F i) *
    ((colBlock F a')ᴴ * U * colBlock F m')ᴴ).trace = _
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h : (colBlock F a)ᴴ * U * colBlock F m * ((colBlock F i)ᴴ * ρ * colBlock F i) *
      ((colBlock F m')ᴴ * (Uᴴ * colBlock F a')) =
      ((colBlock F a)ᴴ * U * colBlock F m * (colBlock F i)ᴴ) *
        (ρ * colBlock F i * (colBlock F m')ᴴ * Uᴴ * colBlock F a') := by
    simp only [Matrix.mul_assoc]
  rw [h, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

end Channel

/-! ## The operator `N ⊗ 1` -/

section TensorId

variable {n c l Y : Type} [Fintype n]

/-- The operator `N ⊗ 1` from `ℓ²(c × Y)` to `ℓ²(n × Y)`. -/
def tensorId (Y : Type) (N : Matrix n c ℂ) : ℓ²(c × Y, ℂ) →L[ℂ] ℓ²(n × Y, ℂ) :=
  boundedExtension (stdBasis (c × Y)) fun p => ∑ z, N z p.1 • stdBasis (n × Y) (z, p.2)

theorem blockIsometry_eq (F : Matrix n (Fin 2 × c) ℂ) (a : Fin 2) :
    (blockIsometry F a : ℓ²(c × Y, ℂ) →L[ℂ] ℓ²(n × Y, ℂ)) = tensorId Y (colBlock F a) :=
  rfl

theorem inner_stdBasis {X : Type} [DecidableEq X] (x y : X) :
    ⟪stdBasis X x, stdBasis X y⟫_ℂ = if x = y then 1 else 0 :=
  orthonormal_iff_ite.1 (stdBasis X).orthonormal x y

/-- Two vectors with the same matrix elements in an orthonormal basis are equal. -/
theorem ext_inner_basis {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ψ : HilbertBasis I ℂ E) {ξ η : E} (h : ∀ i, ⟪ψ i, ξ⟫_ℂ = ⟪ψ i, η⟫_ℂ) : ξ = η := by
  refine ψ.repr.injective (lp.ext (funext fun i => ?_))
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, h]

/-- The defining property of `N ⊗ 1`. -/
theorem tensorId_basis [Fintype c] (N : Matrix n c ℂ) (p : c × Y) :
    tensorId Y N (stdBasis (c × Y) p) = ∑ z, N z p.1 • stdBasis (n × Y) (z, p.2) :=
  FieldChannel.blockIsometry_basis (fun z q => N z q.2) 0 p

/-- The matrix elements of `N ⊗ 1`. -/
theorem inner_tensorId [Fintype c] [DecidableEq Y] (N : Matrix n c ℂ) (q : n × Y) (p : c × Y) :
    ⟪stdBasis (n × Y) q, tensorId Y N (stdBasis (c × Y) p)⟫_ℂ =
      if q.2 = p.2 then N q.1 p.1 else 0 := by
  classical
  rw [tensorId_basis, inner_sum]
  simp only [inner_smul_right, inner_stdBasis]
  by_cases h : q.2 = p.2
  · rw [ite_eq_left h, Finset.sum_eq_single q.1 (fun z _ hz => ?_) (by simp)]
    · rw [ite_eq_left (Prod.ext rfl h : q = (q.1, p.2)), mul_one]
    · rw [ite_eq_right fun h1 => hz (congrArg Prod.fst h1).symm, mul_zero]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun z _ => by
      rw [ite_eq_right fun h1 => h (congrArg Prod.snd h1), mul_zero]

/-- The adjoint of `N ⊗ 1` is `N† ⊗ 1`. -/
theorem adjoint_tensorId [Fintype c] (N : Matrix n c ℂ) : (tensorId Y N)† = tensorId Y Nᴴ := by
  classical
  refine FieldChannel.ext_basis (stdBasis (n × Y)) fun q =>
    ext_inner_basis (stdBasis (c × Y)) fun p => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_tensorId, inner_tensorId]
  by_cases h : q.2 = p.2
  · rw [ite_eq_left h, ite_eq_left h.symm]
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), map_zero]

/-- The operators `N ⊗ 1` are multiplied like the matrices `N`. -/
theorem tensorId_mul [Fintype c] [Fintype l] (N : Matrix n c ℂ) (M : Matrix c l ℂ) :
    tensorId Y (N * M) = tensorId Y N ∘L tensorId Y M := by
  refine FieldChannel.ext_basis (stdBasis (l × Y)) fun p => ?_
  rw [ContinuousLinearMap.comp_apply, tensorId_basis, tensorId_basis, map_sum]
  simp only [map_smul, tensorId_basis, Finset.smul_sum, smul_smul, Matrix.mul_apply,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by rw [mul_comm]

end TensorId

/-! ## The limit of the matrices `N ⊗ 1` -/

section Levels

variable {S r : Type}

theorem levelEmb_injective (d : ℕ) : Function.Injective (levelEmb S r d) := fun _ _ h =>
  Prod.ext (Prod.ext_iff.1 h).1 (funext fun s => Fin.ext (congrFun (Prod.ext_iff.1 h).2 s))

/-- The inclusion of the configurations with the cutoff `d` into all configurations. -/
def emb (S r : Type) (d : ℕ) : S × Levels r d ↪ S × (r → ℕ) :=
  ⟨levelEmb S r d, levelEmb_injective d⟩

/-- For a large cutoff, a given configuration of the modes is allowed. -/
theorem eventually_exists_levels [Fintype r] (ν : r → ℕ) :
    ∀ᶠ d in atTop, ∃ μ : Levels r d, ∀ s, (μ s : ℕ) = ν s := by
  filter_upwards [eventually_ge_atTop (Finset.univ.sup ν)] with d hd
  exact ⟨fun s => ⟨ν s, Nat.lt_succ_of_le ((Finset.le_sup (Finset.mem_univ s)).trans hd)⟩,
    fun s => rfl⟩

/-- The matrices `N ⊗ 1` with a cutoff converge strongly to the operator `N ⊗ 1`. -/
theorem strongLimit_kronecker_one [Fintype S] [DecidableEq S] [Fintype r] [DecidableEq r]
    (N : Matrix S S ℂ) :
    StrongLimit (emb S r) (fun d => N ⊗ₖ (1 : Matrix (Levels r d) (Levels r d) ℂ))
      (tensorId (r → ℕ) N) := by
  have hB : ∀ d, ‖N ⊗ₖ (1 : Matrix (Levels r d) (Levels r d) ℂ)‖ ≤ ‖N‖ := fun d =>
    TraceNorm.norm_kronecker_one_le N
  refine ⟨⟨‖N‖, hB⟩, tendsto_of_basis (stdBasis (S × (r → ℕ)))
    (fun d => (norm_extend_le _ _).trans (hB d)) fun x => ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_exists_levels x.2] with d hd
  obtain ⟨μ, hμ⟩ := hd
  have hx : x = emb S r d (x.1, μ) := Prod.ext rfl (funext fun s => (hμ s).symm)
  rw [tensorId_basis]
  conv_rhs => rw [hx, extend_basis, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single μ (fun μ' _ h => ?_) (by simp)]
  · rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
    exact congrArg (fun q => N z x.1 • stdBasis (S × (r → ℕ)) q)
      (Prod.ext rfl (funext fun s => (hμ s).symm))
  · rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne h, mul_zero, zero_smul]

end Levels

/-! ## The limit of the channels -/

section Limit

variable {S c r I : Type} [Fintype S] [DecidableEq S]

/-- The identification `F` of `A ⊗ ℂ^c` with `ℂ^S`, tensored with the identity of `ℂ^O`. -/
def frameTensor (F : Matrix S (Fin 2 × c) ℂ) (O : Type) [DecidableEq O] :
    Matrix (S × O) (Fin 2 × (c × O)) ℂ :=
  (F ⊗ₖ (1 : Matrix O O ℂ)).submatrix id (Equiv.prodAssoc (Fin 2) c O).symm

variable [Fintype c]

omit [DecidableEq S] [Fintype S] in
/-- The operators `J a (J a')†`, where `J a ξ = F (a ⊗ ξ)`, are of the form `N ⊗ 1`. -/
theorem colBlock_frameTensor (F : Matrix S (Fin 2 × c) ℂ) {O : Type} [Fintype O] [DecidableEq O]
    (a a' : Fin 2) : colBlock (frameTensor F O) a * (colBlock (frameTensor F O) a')ᴴ =
      (colBlock F a * (colBlock F a')ᴴ) ⊗ₖ (1 : Matrix O O ℂ) := by
  have h : ∀ a, colBlock (frameTensor F O) a = colBlock F a ⊗ₖ (1 : Matrix O O ℂ) := fun a => rfl
  rw [h, h, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
    Matrix.one_mul]

variable [Fintype r] [DecidableEq r]

/-- The operators `J a (J a')†` with a cutoff converge strongly, where `J a ξ = F (a ⊗ ξ)`. -/
theorem strongLimit_block (F : Matrix S (Fin 2 × c) ℂ) (a a' : Fin 2) :
    StrongLimit (emb S r) (fun d => colBlock (frameTensor F (Levels r d)) a *
        (colBlock (frameTensor F (Levels r d)) a')ᴴ)
      (blockIsometry F a ∘L (blockIsometry F a')†) := by
  rw [blockIsometry_eq, blockIsometry_eq, adjoint_tensorId, ← tensorId_mul]
  simpa only [colBlock_frameTensor] using
    strongLimit_kronecker_one (colBlock F a * (colBlock F a')ᴴ)

variable {H : ∀ d, Matrix (S × Levels r d) (S × Levels r d) ℂ}
  {T : Module.End ℂ (S × (r → ℕ) →₀ ℂ)}

/-- The operators whose expectations are the matrix elements of the channel converge strongly. -/
theorem strongLimit_readWrite (h : Approximates (emb S r) H T)
    (e : Eigenbasis (onFiniteVectors T).closure I) (F : Matrix S (Fin 2 × c) ℂ) (t : ℝ)
    (m m' a a' : Fin 2) :
    StrongLimit (emb S r) (fun d => ∑ i,
        colBlock (frameTensor F (Levels r d)) i * (colBlock (frameTensor F (Levels r d)) m')ᴴ *
          ((evolution (H d) t)ᴴ * (colBlock (frameTensor F (Levels r d)) a' *
            (colBlock (frameTensor F (Levels r d)) a)ᴴ * (evolution (H d) t *
              (colBlock (frameTensor F (Levels r d)) m *
                (colBlock (frameTensor F (Levels r d)) i)ᴴ)))))
      (readWrite (blockIsometry F) (e.evolution t) m m' a a') := by
  obtain ⟨h1, h2⟩ := h.strongLimit_evolution e t
  exact StrongLimit.sum Finset.univ fun i _ => (strongLimit_block F i m').mul
    (h2.mul ((strongLimit_block F a' a).mul (h1.mul (strongLimit_block F m i))))

/-- If the orthonormal basis of `ℓ²(X)` is empty, then so is `X`. -/
theorem isEmpty_of_hilbertBasis {X : Type} [IsEmpty I] (ψ : HilbertBasis I ℂ ℓ²(X, ℂ)) :
    IsEmpty X := by
  refine ⟨fun x => ?_⟩
  have h1 := (stdBasis X).orthonormal.1 x
  have h2 : stdBasis X x = 0 := ext_inner_basis ψ fun i => isEmptyElim i
  rw [h2, norm_zero] at h1
  exact zero_ne_one h1

/-- The matrix elements of the channels with a cutoff converge to the expectations of `readWrite` in
the Gibbs state. -/
theorem tendsto_swapEvolveRead (h : Approximates (emb S r) H T)
    (e : Eigenbasis (onFiniteVectors T).closure I) (F : Matrix S (Fin 2 × c) ℂ) {β : ℝ}
    (hβ : 0 < β) (t : ℝ) (m m' a a' : Fin 2) :
    Tendsto (fun d => swapEvolveRead (frameTensor F (Levels r d)) (evolution (H d) t)
        (gibbs (H d) (ENNReal.ofReal β)) (Matrix.single m m' 1) a a')
      atTop (𝓝 (∑' i, ((e.gibbsWeight (ENNReal.ofReal β) i /
        ∑' j, e.gibbsWeight (ENNReal.ofReal β) j : ℝ) : ℂ) *
          ⟪e.basis i, readWrite (blockIsometry F) (e.evolution t) m m' a a' (e.basis i)⟫_ℂ)) := by
  have hw : ∀ i, e.gibbsWeight (ENNReal.ofReal β) i = Real.exp (-(β * e.energy i)) := fun i => by
    rw [Eigenbasis.gibbsWeight, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hβ.le]
  simp only [hw]
  have h1 := tendsto_trace h e hβ (strongLimit_readWrite h e F t m m' a a')
  have h2 := tendsto_trace h e hβ (strongLimit_one h)
  have h3 : ∀ d (A : Matrix (S × Levels r d) (S × Levels r d) ℂ),
      (gibbs (H d) (ENNReal.ofReal β) * A).trace =
        (NormedSpace.exp (-(β : ℂ) • H d) * 1).trace⁻¹ *
          (NormedSpace.exp (-(β : ℂ) • H d) * A).trace := fun d A => by
    rw [gibbs, gibbsWeight, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hβ.le,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_one]
  simp only [swapEvolveRead_single, h3]
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · rw [tsum_empty]
    refine tendsto_const_nhds.congr fun d => ?_
    have h4 : IsEmpty (S × Levels r d) :=
      ⟨fun y => (isEmpty_of_hilbertBasis e.basis).false (levelEmb S r d y)⟩
    rw [Matrix.trace_eq_zero_of_isEmpty, Matrix.trace_eq_zero_of_isEmpty, mul_zero]
  · have h4 : ∑' i, ((Real.exp (-(β * e.energy i)) : ℝ) : ℂ) *
        ⟪e.basis i, (1 : ℓ²(S × (r → ℕ), ℂ) →L[ℂ] ℓ²(S × (r → ℕ), ℂ)) (e.basis i)⟫_ℂ =
          ((∑' i, Real.exp (-(β * e.energy i)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun i => ?_
      change _ * ⟪e.basis i, e.basis i⟫_ℂ = _
      rw [inner_self_eq_norm_sq_to_K, e.basis.orthonormal.1 i]
      simp
    have h5 : ∑' i, Real.exp (-(β * e.energy i)) ≠ 0 :=
      ((summable_exp h e hβ).tsum_pos (fun i => (Real.exp_pos _).le) i₀ (Real.exp_pos _)).ne'
    rw [h4] at h2
    refine ((h2.inv₀ (Complex.ofReal_ne_zero.2 h5)).mul h1).trans (le_of_eq ?_)
    rw [← tsum_mul_left]
    congr 1
    refine tsum_congr fun i => ?_
    push_cast
    ring

end Limit

end SharedBath.CutoffRead
