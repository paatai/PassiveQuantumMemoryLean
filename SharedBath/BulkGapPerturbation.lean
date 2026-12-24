import SharedBath.CouplingModel
import Proofs.CylinderAlgebraAndSupport

/-!
# Couplings without a bath as quasi-local perturbations

When the bath is trivial, the local perturbations `V i` of a coupling are operators on the spins.
This file collects them into a quasi-local perturbation in the sense of the stability theorem of
the memory: the term at scale `r` on the cube `A` is the sum of all `V i` whose assigned cube is
`A` and has side `r`. Since every site lies in at most `d₀` of the assigned cubes, such a term has
norm at most `d₀` times the largest norm of the `V i`, and it vanishes for `r > R`. The strength
of the perturbation is therefore controlled by the decay profile `cutoff R`, which is `1` up to
`R` and `0` beyond.

The side `L` of the lattice and the number `q` of slots per site are arbitrary.
-/

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator Topology
open Filter

namespace SharedBath

namespace BulkGapPerturbation

open CouplingPauli (Op)

/-! ## Matrices with a trivial second index -/

section Reduction

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The operator on `ℂ^n` with the entries of a matrix whose second index is trivial. -/
def reduce (M : Matrix (n × Unit) (n × Unit) ℂ) :
    EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
  Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (M.submatrix (fun s => (s, ())) fun s => (s, ()))

/-- The entries of the matrix of `reduce M` are those of `M`. -/
lemma symm_reduce_apply (M : Matrix (n × Unit) (n × Unit) ℂ) (s s' : n) :
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (reduce M) s s' = M (s, ()) (s', ()) := by
  rw [reduce, StarAlgEquiv.symm_apply_apply, Matrix.submatrix_apply]

/-- The operator of a self-adjoint matrix is self-adjoint. -/
lemma isSelfAdjoint_reduce {M : Matrix (n × Unit) (n × Unit) ℂ} (h : M.IsHermitian) :
    IsSelfAdjoint (reduce M) := by
  have h1 : IsSelfAdjoint (M.submatrix (fun s : n => (s, ())) fun s => (s, ())) :=
    h.submatrix _
  exact h1.map (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))

/-- Dropping the trivial index does not increase the operator norm. -/
lemma norm_reduce_le (M : Matrix (n × Unit) (n × Unit) ℂ) : ‖reduce M‖ ≤ ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  let Φ : EuclideanSpace ℂ (n × Unit) ≃ₗᵢ[ℂ] EuclideanSpace ℂ n :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodPUnit n)
  let y : EuclideanSpace ℂ (n × Unit) := WithLp.toLp 2 fun p => x.ofLp p.1
  have hy : Φ y = x := rfl
  have h1 : reduce M x = Φ (Matrix.toEuclideanCLM (n := n × Unit) (𝕜 := ℂ) M y) := by
    ext s
    change ∑ s', M (s, ()) (s', ()) * x.ofLp s' = ∑ p : n × Unit, M (s, ()) p * x.ofLp p.1
    rw [Fintype.sum_prod_type]
    simp
  rw [h1, Φ.norm_map, ← hy, Φ.norm_map, ← Matrix.l2_opNorm_toEuclideanCLM M]
  exact ContinuousLinearMap.le_opNorm _ _

end Reduction

/-! ## Supports -/

section Support

variable {L q : ℕ}

/-- The operator of a matrix of the form `V₀ ⊗ 1`, where `V₀` acts on the spins in `A`, is
supported on `A`. -/
lemma isSupportedOn_reduce {A : Finset (Box3D L)}
    {V : Matrix ((Box3D L → CodeSlotConfig q) × Unit) ((Box3D L → CodeSlotConfig q) × Unit) ℂ}
    {V₀ : Matrix ((A → CodeSlotConfig q) × Unit) ((A → CodeSlotConfig q) × Unit) ℂ}
    (h : ∀ s s', V (s, ()) (s', ()) =
      if ∀ x, x ∉ A → s x = s' x then V₀ (fun x => s x, ()) (fun x => s' x, ()) else 0) :
    IsSupportedOn (UniformSite3D L (CodeSlotConfig q)) A (reduce V) := by
  refine ⟨reduce V₀, ?_⟩
  ext ψ σ
  change ∑ τ, V (σ, ()) (τ, ()) * ψ.ofLp τ =
    ∑ α, V₀ (restrictConfig A σ, ()) (α, ()) * ψ.ofLp (spliceConfig A α σ)
  simp only [h, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun τ => restrictConfig A τ) (fun α => spliceConfig A α σ)
    (fun _ _ => Finset.mem_univ _) (fun α _ => ?_) (fun τ hτ => ?_) (fun α _ => ?_)
    fun τ hτ => ?_
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
    simp [spliceConfig, hx]
  · have h1 := (Finset.mem_filter.mp hτ).2
    funext x
    by_cases hx : x ∈ A
    · simp [spliceConfig, restrictConfig, hx]
    · simp [spliceConfig, hx, h1 x hx]
  · exact restrictConfig_spliceConfig A α σ
  · have h1 := (Finset.mem_filter.mp hτ).2
    have h2 : spliceConfig A (restrictConfig A τ) σ = τ := by
      funext x
      by_cases hx : x ∈ A
      · simp [spliceConfig, restrictConfig, hx]
      · simp [spliceConfig, hx, h1 x hx]
    rw [h2]
    rfl

end Support

/-! ## Families of local terms on cubes -/

section Family

variable {L q : ℕ} {ι : Type} [Fintype ι]

/-- The quasi-local perturbation of a family of self-adjoint terms supported on cubes. -/
def ofFamily (T : ι → Op L q) (corner : ι → Box3D L) (side : ι → ℕ)
    (hsa : ∀ i, IsSelfAdjoint (T i))
    (hsupp : ∀ i, IsSupportedOn (UniformSite3D L (CodeSlotConfig q))
      (boxCube (corner i) (side i)) (T i)) :
    QuasiLocalPerturbation 3 L (UniformSite3D L (CodeSlotConfig q)) where
  term r A := ∑ i with side i = r ∧ boxCube (corner i) (side i) = A, T i
  is_selfAdjoint _ _ := isSelfAdjoint_finset_sum _ _ fun i _ => hsa i
  is_supported _ _ A _ := isSupportedOn_finset_sum A _ _ fun i hi => by
    rw [← (Finset.mem_filter.mp hi).2.2]
    exact hsupp i

variable {T : ι → Op L q} {corner : ι → Box3D L} {side : ι → ℕ}
  {hsa : ∀ i, IsSelfAdjoint (T i)}
  {hsupp : ∀ i, IsSupportedOn (UniformSite3D L (CodeSlotConfig q))
    (boxCube (corner i) (side i)) (T i)}

/-- The total perturbation is the sum of all terms, when no cube is larger than the lattice. -/
lemma totalPerturbation_ofFamily (h1 : ∀ i, 1 ≤ side i) (h2 : ∀ i, side i ≤ L) :
    (ofFamily T corner side hsa hsupp).totalPerturbation = ∑ i, T i := by
  have h3 : ∀ r, ∑ A ∈ boxCubes 3 L r, (ofFamily T corner side hsa hsupp).term r A =
      ∑ i with side i = r, T i := by
    intro r
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun i => side i = r)
      (t := boxCubes 3 L r) (g := fun i => boxCube (corner i) (side i))]
    · refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.filter_filter]
      rfl
    · intro i hi
      rw [(Finset.mem_filter.mp hi).2]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [QuasiLocalPerturbation.totalPerturbation, Finset.sum_congr rfl fun r _ => h3 r]
  exact Finset.sum_fiberwise_of_maps_to
    (fun i _ => Finset.mem_Icc.mpr ⟨h1 i, h2 i⟩) _

/-- The norm of a term of the perturbation is at most `d₀` times the bound on the norms of the
members of the family. -/
lemma norm_term_ofFamily_le {d₀ : ℕ} {J : ℝ} (hJ : 0 ≤ J) (h1 : ∀ i, 1 ≤ side i)
    (hT : ∀ i, ‖T i‖ ≤ J)
    (hmult : ∀ x : Box3D L,
      (Finset.univ.filter fun i => x ∈ boxCube (corner i) (side i)).card ≤ d₀)
    (r : ℕ) (A : Finset (Box3D L)) :
    ‖(ofFamily T corner side hsa hsupp).term r A‖ ≤ d₀ * J := by
  change ‖∑ i with side i = r ∧ boxCube (corner i) (side i) = A, T i‖ ≤ d₀ * J
  rcases (Finset.univ.filter fun i =>
    side i = r ∧ boxCube (corner i) (side i) = A).eq_empty_or_nonempty with h0 | ⟨i₀, hi₀⟩
  · rw [h0, Finset.sum_empty, norm_zero]
    positivity
  · have h3 : corner i₀ ∈ A := by
      rw [← (Finset.mem_filter.mp hi₀).2.2]
      exact CouplingModel.corner_mem_boxCube _ (h1 i₀)
    have h4 : (Finset.univ.filter fun i =>
        side i = r ∧ boxCube (corner i) (side i) = A).card ≤ d₀ := by
      refine (Finset.card_le_card fun i hi => ?_).trans (hmult (corner i₀))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [(Finset.mem_filter.mp hi).2.2]
      exact h3
    calc ‖∑ i with side i = r ∧ boxCube (corner i) (side i) = A, T i‖
        ≤ ∑ i with side i = r ∧ boxCube (corner i) (side i) = A, J :=
          norm_sum_le_of_le _ fun i _ => hT i
      _ = (Finset.univ.filter fun i =>
            side i = r ∧ boxCube (corner i) (side i) = A).card * J := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ d₀ * J := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h4) hJ

/-- The decay profile of a perturbation of range `R`: it is `1` up to `R` and `0` beyond. -/
def cutoff (R : ℕ) (r : ℕ) : ℝ := if r ≤ R then 1 else 0

/-- The profile `cutoff R` decays faster than every power. -/
lemma isSuperpolynomialDecay_cutoff (R : ℕ) : IsSuperpolynomialDecay (cutoff R) := by
  refine ⟨fun r => ?_, fun n => ?_⟩
  · rw [cutoff]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop R] with r hr
    rw [cutoff, ite_eq_right (not_le.mpr hr), mul_zero]

/-- The perturbation of a family of range `R`, multiplicity `d₀` and strength `J` satisfies the
decay bound with strength `d₀ J` and profile `cutoff R`. -/
lemma satisfiesDecayBound_ofFamily {R d₀ : ℕ} {J : ℝ} (hJ : 0 ≤ J) (h1 : ∀ i, 1 ≤ side i)
    (hR : ∀ i, side i ≤ R) (hT : ∀ i, ‖T i‖ ≤ J)
    (hmult : ∀ x : Box3D L,
      (Finset.univ.filter fun i => x ∈ boxCube (corner i) (side i)).card ≤ d₀) :
    (ofFamily T corner side hsa hsupp).SatisfiesDecayBound (d₀ * J) (cutoff R) := by
  intro r _ A _
  by_cases hr : r ≤ R
  · rw [cutoff, ite_eq_left hr, mul_one]
    exact norm_term_ofFamily_le hJ h1 hT hmult r A
  · rw [cutoff, ite_eq_right hr, mul_zero]
    change ‖∑ i with side i = r ∧ boxCube (corner i) (side i) = A, T i‖ ≤ 0
    have h0 : (Finset.univ.filter fun i =>
        side i = r ∧ boxCube (corner i) (side i) = A) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun i _ h => hr ?_
      rw [← h.1]
      exact hR i
    rw [h0, Finset.sum_empty, norm_zero]

end Family

end BulkGapPerturbation

end SharedBath
