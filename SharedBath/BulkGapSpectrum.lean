import SharedBath.LowEnergy

/-!
# Eigenvalue bounds from quadratic form bounds

Let `T` be a linear operator on a finite-dimensional complex inner product space with an
orthonormal basis `ψ 0, ψ 1, …` of eigenvectors, ordered by increasing eigenvalue. If the
quadratic form of `T` is at most `b` on a subspace `W`, then the eigenvalues with index below
`dim W` are at most `b`; if it is at least `c` on the orthogonal complement of `W`, then the
eigenvalues with index at least `dim W` are at least `c`. Both statements are the usual min-max
principle; they are proved by counting dimensions and then transported to the ordered eigenbases
`OrderedEigenbasis` of a matrix whose second index is trivial.
-/

noncomputable section

namespace SharedBath

namespace BulkGapSpectrum

open Module

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {m : ℕ}

/-- The quadratic form of an operator in an orthonormal basis of eigenvectors. -/
lemma re_inner_eq_sum (ψ : OrthonormalBasis (Fin m) ℂ F) (T : F →ₗ[ℂ] F) (E : Fin m → ℝ)
    (h : ∀ i, T (ψ i) = (E i : ℂ) • ψ i) (x : F) :
    RCLike.re (inner ℂ x (T x)) = ∑ j, E j * ‖inner ℂ (ψ j) x‖ ^ 2 := by
  have hT : T x = ∑ j, inner ℂ (ψ j) x • ((E j : ℂ) • ψ j) := by
    conv_lhs => rw [← ψ.sum_repr' x]
    simp only [map_sum, map_smul, h]
  rw [hT, inner_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right, inner_smul_right, ← inner_conj_symm x (ψ j)]
  have h2 : inner ℂ (ψ j) x * ((E j : ℂ) * (starRingEnd ℂ) (inner ℂ (ψ j) x)) =
      ((E j * ‖inner ℂ (ψ j) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rw [h2]
  exact Complex.ofReal_re _

/-- A subspace of dimension larger than the number of prescribed indices contains a nonzero
vector whose coefficients at these indices vanish. -/
lemma exists_inner_eq_zero (ψ : OrthonormalBasis (Fin m) ℂ F) (W : Submodule ℂ F)
    [FiniteDimensional ℂ W] (p : Finset (Fin m)) (h : p.card < finrank ℂ W) :
    ∃ x ∈ W, x ≠ 0 ∧ ∀ j ∈ p, inner ℂ (ψ j) x = 0 := by
  let f : W →ₗ[ℂ] (p → ℂ) :=
    (LinearMap.pi fun j : p => (innerSL ℂ (ψ j.1)).toLinearMap) ∘ₗ W.subtype
  have hf : LinearMap.ker f ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    simpa using h
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hf
  refine ⟨x.1, x.2, fun h0 => hx0 (Subtype.ext h0), fun j hj => ?_⟩
  exact congrFun (LinearMap.mem_ker.mp hx) ⟨j, hj⟩

/-- **Upper bound.** If the quadratic form is at most `b` on `W`, then every eigenvalue with
index below `dim W` is at most `b`. -/
theorem eigenvalue_le (ψ : OrthonormalBasis (Fin m) ℂ F) (T : F →ₗ[ℂ] F) (E : Fin m → ℝ)
    (hE : Monotone E) (h : ∀ i, T (ψ i) = (E i : ℂ) • ψ i) (W : Submodule ℂ F)
    [FiniteDimensional ℂ W] (b : ℝ) (hW : ∀ x ∈ W, RCLike.re (inner ℂ x (T x)) ≤ b * ‖x‖ ^ 2)
    (i : Fin m) (hi : i.val < finrank ℂ W) : E i ≤ b := by
  obtain ⟨x, hxW, hx0, hx⟩ := exists_inner_eq_zero ψ W (Finset.Iio i) (by simpa using hi)
  have h1 : E i * ‖x‖ ^ 2 ≤ RCLike.re (inner ℂ x (T x)) := by
    rw [re_inner_eq_sum ψ T E h x, ← ψ.sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j < i
    · rw [hx j (Finset.mem_Iio.mpr hj)]
      simp
    · exact mul_le_mul_of_nonneg_right (hE (not_lt.mp hj)) (sq_nonneg _)
  have h2 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx0) 2
  exact le_of_mul_le_mul_right (h1.trans (hW x hxW)) h2

/-- **Lower bound.** If the quadratic form is at least `c` on the orthogonal complement of `W`,
then every eigenvalue with index at least `dim W` is at least `c`. -/
theorem le_eigenvalue (ψ : OrthonormalBasis (Fin m) ℂ F) (T : F →ₗ[ℂ] F) (E : Fin m → ℝ)
    (hE : Monotone E) (h : ∀ i, T (ψ i) = (E i : ℂ) • ψ i) (W : Submodule ℂ F) (c : ℝ)
    (hW : ∀ x ∈ Wᗮ, c * ‖x‖ ^ 2 ≤ RCLike.re (inner ℂ x (T x)))
    (i : Fin m) (hi : finrank ℂ W ≤ i.val) : c ≤ E i := by
  have : FiniteDimensional ℂ F := ψ.toBasis.finiteDimensional_of_finite
  have hF : finrank ℂ F = m := by
    rw [finrank_eq_card_basis ψ.toBasis, Fintype.card_fin]
  have hdim : finrank ℂ W + finrank ℂ Wᗮ = m := by
    rw [W.finrank_add_finrank_orthogonal, hF]
  have hcard : (Finset.Ioi i).card < finrank ℂ Wᗮ := by
    rw [Fin.card_Ioi]
    have := i.isLt
    omega
  obtain ⟨x, hxW, hx0, hx⟩ := exists_inner_eq_zero ψ Wᗮ (Finset.Ioi i) hcard
  have h1 : RCLike.re (inner ℂ x (T x)) ≤ E i * ‖x‖ ^ 2 := by
    rw [re_inner_eq_sum ψ T E h x, ← ψ.sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : i < j
    · rw [hx j (Finset.mem_Ioi.mpr hj)]
      simp
    · exact mul_le_mul_of_nonneg_right (hE (not_lt.mp hj)) (sq_nonneg _)
  have h2 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx0) 2
  exact le_of_mul_le_mul_right ((hW x hxW).trans h1) h2

/-- **Transport to ordered eigenbases.** Let `H` be a matrix on `n × Unit` whose entries are
those of the operator `T` on `ℂ^n`. An ordered eigenbasis of `H` gives an orthonormal basis of
eigenvectors of `T` with the same eigenvalues. -/
theorem exists_eigenbasis {n : Type} [Fintype n] [DecidableEq n]
    {H : Matrix (n × Unit) (n × Unit) ℂ} (e : OrderedEigenbasis H m)
    (T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
    (hT : ∀ s s', H (s, ()) (s', ()) =
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm T s s') :
    ∃ ψ : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ n),
      ∀ i, T (ψ i) = (e.E i : ℂ) • ψ i := by
  let Φ : EuclideanSpace ℂ (n × Unit) ≃ₗᵢ[ℂ] EuclideanSpace ℂ n :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodPUnit n)
  have hΦ : ∀ (x : EuclideanSpace ℂ (n × Unit)) (s : n), Φ x s = x (s, ()) := fun _ _ => rfl
  refine ⟨e.ψ.map Φ, fun i => ?_⟩
  have hM : T = Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
      ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm T) :=
    ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).apply_symm_apply T).symm
  ext s
  have h1 := congrFun (e.eigen i) (s, ())
  rw [OrthonormalBasis.map_apply, hM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at h1
  simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit] at h1
  simp only [hT] at h1
  exact h1

end BulkGapSpectrum

end SharedBath
