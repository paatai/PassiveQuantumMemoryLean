import SharedBath.Diagonalization
import SharedBath.FieldChannel
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Strong convergence, and finite matrices as operators in `ℓ²`

This file contains the facts about bounded operators that are used to remove the cutoff of the
harmonic modes.

* `tendsto_of_basis`: uniformly bounded operators that converge on a Hilbert basis converge
  strongly. `tendsto_apply`: products of such sequences converge strongly.
* `extend g A`: a matrix `A` over the finite set `Y`, as an operator in `ℓ²(X)` for an embedding
  `g : Y ↪ X`. It is `ι A ι†` for the isometry `ι = incl g : ℂ^Y → ℓ²(X)`, `|y⟩ ↦ |g y⟩`, so it
  vanishes on the vectors that are orthogonal to the range of `ι`.
* `StrongLimit g A G`: a uniformly bounded sequence of such matrices converges strongly to `G`.
-/

noncomputable section

namespace SharedBath.CutoffOperator

open Filter Topology
open scoped Matrix InnerProductSpace InnerProduct lp Matrix.Norms.L2Operator

/-! ## Strong convergence -/

section Strong

variable {I E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]

/-- Uniformly bounded operators that converge on a Hilbert basis converge strongly. -/
theorem tendsto_of_basis (ψ : HilbertBasis I ℂ E) {A : ℕ → E →L[ℂ] F} {L : E →L[ℂ] F} {B : ℝ}
    (hB : ∀ d, ‖A d‖ ≤ B) (h : ∀ i, Tendsto (fun d => A d (ψ i)) atTop (𝓝 (L (ψ i)))) (ξ : E) :
    Tendsto (fun d => A d ξ) atTop (𝓝 (L ξ)) := by
  have hcont : Equicontinuous fun d => (A d : E → F) :=
    (LipschitzWith.uniformEquicontinuous _ B.toNNReal fun d =>
      ContinuousLinearMap.lipschitzWith_of_opNorm_le
        ((hB d).trans (Real.le_coe_toNNReal B))).equicontinuous
  let M : Submodule ℂ E :=
    { carrier := {x | Tendsto (fun d => A d x) atTop (𝓝 (L x))}
      add_mem' := fun {x y} hx hy => by simpa using Tendsto.add hx hy
      zero_mem' := by simp
      smul_mem' := fun c x hx => by simpa using Tendsto.const_smul hx c }
  have hM : IsClosed (M : Set E) := hcont.isClosed_setOfPred_tendsto L.continuous
  have h1 : (Submodule.span ℂ (Set.range ψ)).topologicalClosure ≤ M :=
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)) hM
  rw [ψ.dense_span] at h1
  exact h1 (Submodule.mem_top : ξ ∈ ⊤)

/-- Strongly convergent, uniformly bounded operators map convergent sequences of vectors to
convergent sequences. -/
theorem tendsto_apply {A : ℕ → E →L[ℂ] F} {L : E →L[ℂ] F} {B : ℝ} (hB : ∀ d, ‖A d‖ ≤ B)
    (hA : ∀ ξ, Tendsto (fun d => A d ξ) atTop (𝓝 (L ξ))) {x : ℕ → E} {x₀ : E}
    (hx : Tendsto x atTop (𝓝 x₀)) : Tendsto (fun d => A d (x d)) atTop (𝓝 (L x₀)) := by
  have h1 : Tendsto (fun d => A d (x d - x₀)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun d => (A d).le_of_opNorm_le (hB d) _) ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hx).const_mul B
  simpa using h1.add (hA x₀)

end Strong

/-! ## Finite matrices as operators in `ℓ²(X)` -/

section Extension

variable {X Y : Type} [Fintype Y] [DecidableEq Y]

/-- The isometry `ℂ^Y → ℓ²(X)` with `|y⟩ ↦ |g y⟩`, for an embedding `g` of the finite set `Y`. -/
def incl (g : Y ↪ X) : EuclideanSpace ℂ Y →ₗᵢ[ℂ] ℓ²(X, ℂ) :=
  ((EuclideanSpace.basisFun Y ℂ).toBasis.constr ℂ fun y => stdBasis X (g y)).isometryOfOrthonormal
    (v := (EuclideanSpace.basisFun Y ℂ).toBasis)
    (by simp)
    (by
      have h : ⇑((EuclideanSpace.basisFun Y ℂ).toBasis.constr ℂ fun y => stdBasis X (g y)) ∘
          ⇑(EuclideanSpace.basisFun Y ℂ).toBasis = stdBasis X ∘ g := by
        funext y
        exact Module.Basis.constr_basis _ _ _ _
      rw [h]
      exact (stdBasis X).orthonormal.comp _ g.injective)

omit [DecidableEq Y] in
theorem incl_apply (g : Y ↪ X) (v : EuclideanSpace ℂ Y) :
    incl g v = ∑ y, v y • stdBasis X (g y) := by
  change (EuclideanSpace.basisFun Y ℂ).toBasis.constr ℂ (fun y => stdBasis X (g y)) v = _
  rw [Module.Basis.constr_apply_fintype]
  simp

theorem incl_single (g : Y ↪ X) (y : Y) :
    incl g (EuclideanSpace.single y 1) = stdBasis X (g y) := by
  rw [incl_apply, Finset.sum_eq_single y]
  · simp
  · intro y' _ h
    simp [h]
  · exact fun h => absurd (Finset.mem_univ y) h

/-- The matrix `A` over the finite set `Y` as an operator in `ℓ²(X)`, for an embedding `g` of `Y`
into `X`. It vanishes on the vectors `|x⟩` with `x` outside of the range of `g`. -/
def extend (g : Y ↪ X) (A : Matrix Y Y ℂ) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  (incl g).toContinuousLinearMap ∘L Matrix.toEuclideanCLM (n := Y) (𝕜 := ℂ) A ∘L
    (incl g).toContinuousLinearMap†

omit [DecidableEq Y] in
theorem adjoint_incl_apply (g : Y ↪ X) (v : EuclideanSpace ℂ Y) :
    ((incl g).toContinuousLinearMap†) (incl g v) = v := by
  have h := (incl g).adjoint_comp_self
  exact congrArg (fun T => T v) h

/-- On the vectors of `ℂ^Y` the extension of `A` acts like `A`. -/
theorem extend_incl (g : Y ↪ X) (A : Matrix Y Y ℂ) (v : EuclideanSpace ℂ Y) :
    extend g A (incl g v) = incl g (WithLp.toLp 2 (A *ᵥ v.ofLp)) := by
  change incl g (Matrix.toEuclideanCLM (n := Y) (𝕜 := ℂ) A
    (((incl g).toContinuousLinearMap†) (incl g v))) = _
  rw [adjoint_incl_apply]
  rfl

/-- The extension by zero is multiplicative. -/
theorem extend_mul (g : Y ↪ X) (A B : Matrix Y Y ℂ) :
    extend g (A * B) = extend g A ∘L extend g B := by
  ext1 ξ
  change incl g (Matrix.toEuclideanCLM (n := Y) (𝕜 := ℂ) (A * B)
      (((incl g).toContinuousLinearMap†) ξ)) =
    incl g (Matrix.toEuclideanCLM (n := Y) (𝕜 := ℂ) A (((incl g).toContinuousLinearMap†)
      (incl g (Matrix.toEuclideanCLM (n := Y) (𝕜 := ℂ) B
        (((incl g).toContinuousLinearMap†) ξ)))))
  rw [adjoint_incl_apply, map_mul]
  rfl

theorem extend_sub (g : Y ↪ X) (A B : Matrix Y Y ℂ) :
    extend g (A - B) = extend g A - extend g B := by
  simp only [extend, map_sub, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]

theorem extend_smul (g : Y ↪ X) (c : ℂ) (A : Matrix Y Y ℂ) :
    extend g (c • A) = c • extend g A := by
  simp only [extend, map_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]

theorem extend_one_incl (g : Y ↪ X) (v : EuclideanSpace ℂ Y) :
    extend g 1 (incl g v) = incl g v := by
  rw [extend_incl, Matrix.one_mulVec]

/-- The adjoint of the extension of `A` is the extension of `A†`. -/
theorem adjoint_extend (g : Y ↪ X) (A : Matrix Y Y ℂ) : (extend g A)† = extend g Aᴴ := by
  rw [extend, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, extend, ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
    ContinuousLinearMap.comp_assoc]
  rfl

/-- The extension by zero does not increase the operator norm. -/
theorem norm_extend_le (g : Y ↪ X) (A : Matrix Y Y ℂ) : ‖extend g A‖ ≤ ‖A‖ := by
  have h1 : ‖(incl g).toContinuousLinearMap‖ ≤ 1 := (incl g).norm_toContinuousLinearMap_le
  have h2 : ‖(incl g).toContinuousLinearMap†‖ ≤ 1 := by
    rwa [LinearIsometryEquiv.norm_map]
  have h3 : ‖Matrix.toEuclideanCLM (n := Y) (𝕜 := ℂ) A‖ = ‖A‖ := Matrix.l2_opNorm_toEuclideanCLM A
  rw [← h3]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul h1 (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    zero_le_one).trans ?_
  rw [one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) h2

theorem extend_sum {ι : Type} (g : Y ↪ X) (s : Finset ι) (A : ι → Matrix Y Y ℂ) :
    extend g (∑ i ∈ s, A i) = ∑ i ∈ s, extend g (A i) := by
  simp only [extend, map_sum, ContinuousLinearMap.finsetSum_comp,
    ContinuousLinearMap.comp_finsetSum]

theorem extend_basis (g : Y ↪ X) (A : Matrix Y Y ℂ) (y : Y) :
    extend g A (stdBasis X (g y)) = ∑ y', A y' y • stdBasis X (g y') := by
  rw [← incl_single, extend_incl, incl_apply]
  simp

/-- The matrix elements of the extension of `A`. -/
theorem inner_extend (g : Y ↪ X) (A : Matrix Y Y ℂ) (y y' : Y) :
    ⟪stdBasis X (g y), extend g A (stdBasis X (g y'))⟫_ℂ = A y y' := by
  rw [extend_basis, inner_sum, Finset.sum_eq_single y]
  · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, (stdBasis X).orthonormal.1]
    simp
  · intro y'' _ h
    rw [inner_smul_right, (stdBasis X).orthonormal.2 fun h1 => h (g.injective h1).symm, mul_zero]
  · exact fun h => absurd (Finset.mem_univ y) h

/-- The extension of `A` vanishes outside of the range of `g`. -/
theorem extend_basis_eq_zero (g : Y ↪ X) (A : Matrix Y Y ℂ) {x : X} (hx : x ∉ Set.range g) :
    extend g A (stdBasis X x) = 0 := by
  have h : ((incl g).toContinuousLinearMap†) (stdBasis X x) = 0 := by
    refine ext_inner_left ℂ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    change ⟪incl g v, _⟫_ℂ = 0
    rw [incl_apply, sum_inner]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [inner_smul_left, (stdBasis X).orthonormal.2 fun h => hx ⟨y, h⟩, mul_zero]
  change incl g (Matrix.toEuclideanCLM (n := Y) (𝕜 := ℂ) A
    (((incl g).toContinuousLinearMap†) (stdBasis X x))) = 0
  rw [h, map_zero, map_zero]

end Extension

/-! ## Strong limits of finite matrices -/

section StrongLimit

variable {X : Type} {Y : ℕ → Type} [∀ d, Fintype (Y d)] [∀ d, DecidableEq (Y d)]
  {g : ∀ d, Y d ↪ X} {A A' : ∀ d, Matrix (Y d) (Y d) ℂ} {G G' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- The matrices `A d` over finite subsets of `X` are uniformly bounded, and as operators in `ℓ²(X)`
they converge strongly to `G`. -/
structure StrongLimit (g : ∀ d, Y d ↪ X) (A : ∀ d, Matrix (Y d) (Y d) ℂ)
    (G : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : Prop where
  bounded : ∃ B : ℝ, ∀ d, ‖A d‖ ≤ B
  tendsto : ∀ ξ, Tendsto (fun d => extend (g d) (A d) ξ) atTop (𝓝 (G ξ))

namespace StrongLimit

/-- The strong limit of a product is the product of the strong limits. -/
theorem mul (h : StrongLimit g A G) (h' : StrongLimit g A' G') :
    StrongLimit g (fun d => A d * A' d) (G ∘L G') := by
  obtain ⟨B, hB⟩ := h.bounded
  obtain ⟨B', hB'⟩ := h'.bounded
  refine ⟨⟨B * B', fun d => (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul (hB d) (hB' d) (norm_nonneg _) ((norm_nonneg _).trans (hB d)))⟩, fun ξ => ?_⟩
  refine (tendsto_apply (A := fun d => extend (g d) (A d)) (x := fun d => extend (g d) (A' d) ξ)
    (fun d => (norm_extend_le _ _).trans (hB d)) h.tendsto (h'.tendsto ξ)).congr fun d => ?_
  rw [extend_mul]
  rfl

/-- The strong limit of a finite sum is the sum of the strong limits. -/
theorem sum {ι : Type} (s : Finset ι) {A : ι → ∀ d, Matrix (Y d) (Y d) ℂ}
    {G : ι → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (h : ∀ i ∈ s, StrongLimit g (A i) (G i)) :
    StrongLimit g (fun d => ∑ i ∈ s, A i d) (∑ i ∈ s, G i) := by
  choose! B hB using fun i hi => (h i hi).bounded
  refine ⟨⟨∑ i ∈ s, B i, fun d => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i hi => hB i hi d)⟩, fun ξ => ?_⟩
  simp only [extend_sum, sum_apply]
  exact tendsto_finsetSum s fun i hi => (h i hi).tendsto ξ

/-- If the adjoint matrices converge strongly too, then their limit is the adjoint of the limit. -/
theorem eq_adjoint (h : StrongLimit g A G) (h' : StrongLimit g (fun d => (A d)ᴴ) G') :
    G' = G† := by
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ξ η => ?_
  refine tendsto_nhds_unique ((h'.tendsto ξ).inner tendsto_const_nhds)
    ((tendsto_const_nhds.inner (h.tendsto η)).congr fun d => ?_)
  rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_extend]

end StrongLimit

end StrongLimit

end SharedBath.CutoffOperator
