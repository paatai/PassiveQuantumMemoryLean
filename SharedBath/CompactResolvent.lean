import SharedBath.Fields
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Unbounded operators with a compact resolvent

Let `H` be an unbounded operator on a Hilbert space such that `H + c` has a bounded inverse `R`, for
a real number `c`. In terms of the graph this means that `(x, y)` belongs to the graph of `H` if and
only if `x = R (y + c x)`.

* If `R` is symmetric, then `H` is self-adjoint (`IsResolvent.isSelfAdjoint`).
* If `R` is also compact, then there is an orthonormal basis of eigenvectors of `H`
  (`IsResolvent.exists_eigenbasis`). This is the spectral theorem for the compact operator `R`.
-/

noncomputable section

namespace SharedBath

namespace CompactResolvent

open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The bounded operator `R` is the inverse of `H + c`. -/
def IsResolvent (H : E →ₗ.[ℂ] E) (c : ℝ) (R : E →L[ℂ] E) : Prop :=
  ∀ x y, (x, y) ∈ H.graph ↔ x = R (y + (c : ℂ) • x)

variable {H : E →ₗ.[ℂ] E} {c : ℝ} {R : E →L[ℂ] E}

/-- The operator `H` maps `R g` to `g - c R g`. -/
theorem IsResolvent.mem_graph (h : IsResolvent H c R) (g : E) :
    (R g, g - (c : ℂ) • R g) ∈ H.graph := by
  rw [h, sub_add_cancel]

/-- The operator `R` is injective. -/
theorem IsResolvent.eq_zero (h : IsResolvent H c R) {g : E} (hg : R g = 0) : g = 0 := by
  have := h.mem_graph g
  rw [hg, smul_zero, sub_zero] at this
  exact H.graph_fst_eq_zero_snd this rfl

variable [CompleteSpace E]

/-- The domain of `H` is dense, because it contains the range of `R`. -/
theorem IsResolvent.dense_domain (h : IsResolvent H c R) (hR : R.IsSymmetric) :
    Dense (H.domain : Set E) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro x hx
  refine h.eq_zero (ext_inner_left ℂ fun g => ?_)
  rw [inner_zero_right]
  exact (hR g x).symm.trans (hx _ (LinearPMap.mem_domain_of_mem_graph (h.mem_graph g)))

/-- An operator with a symmetric resolvent is self-adjoint. -/
theorem IsResolvent.isSelfAdjoint (h : IsResolvent H c R) (hR : R.IsSymmetric) :
    IsSelfAdjoint H := by
  rw [LinearPMap.isSelfAdjoint_def]
  refine LinearPMap.eq_of_eq_graph ?_
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (h.dense_domain hR)]
  ext ⟨x, y⟩
  rw [Submodule.mem_adjoint_iff, h]
  constructor
  · intro hxy
    refine ext_inner_left ℂ fun g => (Eq.trans ?_ (hR g _))
    have := hxy _ _ (h.mem_graph g)
    rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal] at this
    rw [inner_add_right, inner_smul_right]
    linear_combination this
  · intro hx a b hab
    rw [h] at hab
    have h1 : ⟪b + (c : ℂ) • a, x⟫_ℂ = ⟪a, y + (c : ℂ) • x⟫_ℂ := by
      have := hR (b + (c : ℂ) • a) (y + (c : ℂ) • x)
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [← hab, ← hx] at this
      exact this.symm
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal] at h1
    linear_combination h1

/-- The spectral theorem for compact self-adjoint operators: there is an orthonormal basis of
eigenvectors, and the eigenvalues are real. -/
theorem exists_hilbertBasis_eigenvectors (hR : R.IsSymmetric) (hK : IsCompactOperator R) :
    ∃ (I : Type) (b : HilbertBasis I ℂ E) (μ : I → ℝ), ∀ i, R (b i) = (μ i : ℂ) • b i := by
  classical
  let V : ℂ → Submodule ℂ E := fun μ => Module.End.eigenspace (R : E →ₗ[ℂ] E) μ
  have hmem : ∀ μ x, x ∈ V μ ↔ R x = μ • x := fun μ x => Module.End.mem_eigenspace_iff
  have hV : ∀ μ, CompleteSpace (V μ) := fun μ => by
    refine IsClosed.completeSpace_coe (hs := ?_)
    have : ((V μ : Submodule ℂ E) : Set E) = {x | R x = μ • x} := Set.ext fun x => hmem μ x
    rw [this]
    exact isClosed_eq R.continuous (continuous_const_smul μ)
  choose w b hb using fun μ => exists_hilbertBasis ℂ (V μ)
  have hv : Orthonormal ℂ fun a : Σ μ, w μ => ((b a.1 a.2 : V a.1) : E) :=
    hR.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal fun μ => (b μ).orthonormal
  have hsp : (Submodule.span ℂ (Set.range fun a : Σ μ, w μ => ((b a.1 a.2 : V a.1) : E)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' : x ∈ (⨆ μ, V μ)ᗮ := by
      rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
      intro μ
      rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff]
      refine ((b μ).hasSum_orthogonalProjectionOnto x).unique ?_
      convert hasSum_zero with i
      rw [hx _ (Submodule.subset_span ⟨⟨μ, i⟩, rfl⟩), zero_smul]
    rwa [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hK hR,
      Submodule.mem_bot] at hx'
  refine ⟨Σ μ, w μ, HilbertBasis.mkOfOrthogonalEqBot hv hsp, fun a => a.1.re, fun a => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  have h1 := (hmem _ _).1 (b a.1 a.2).2
  have h2 : (starRingEnd ℂ) a.1 = a.1 := by
    refine hR.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector (x := ((b a.1 a.2 : V a.1) : E)) ⟨?_, ?_⟩)
    · exact (b a.1 a.2).2
    · exact hv.ne_zero a
  rw [h1, Complex.conj_eq_iff_re.1 h2]

/-- An operator with a compact symmetric resolvent has an orthonormal basis of eigenvectors. -/
theorem IsResolvent.exists_eigenbasis (h : IsResolvent H c R) (hR : R.IsSymmetric)
    (hK : IsCompactOperator R) : ∃ I : Type, Nonempty (Eigenbasis H I) := by
  obtain ⟨I, b, μ, hb⟩ := exists_hilbertBasis_eigenvectors hR hK
  have hμ : ∀ i, (μ i : ℂ) ≠ 0 := fun i h0 => by
    refine b.orthonormal.ne_zero i (h.eq_zero ?_)
    rw [hb, h0, zero_smul]
  have hgraph : ∀ i, (b i, (((μ i)⁻¹ - c : ℝ) : ℂ) • b i) ∈ H.graph := fun i => by
    rw [h, ← add_smul, map_smul, hb, smul_smul]
    push_cast
    rw [sub_add_cancel, inv_mul_cancel₀ (hμ i), one_smul]
  refine ⟨I, ⟨⟨b, fun i => (μ i)⁻¹ - c, fun i => LinearPMap.mem_domain_of_mem_graph (hgraph i),
    fun i => ?_⟩⟩⟩
  exact (LinearPMap.mem_graph_snd_inj H (hgraph i) (H.mem_graph ⟨b i, _⟩) rfl).symm

end CompactResolvent

end SharedBath
