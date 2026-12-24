import SharedBath.CutoffOperator
import SharedBath.TraceNorm

/-!
# Approximation of an unbounded operator by finite matrices

Let `H d`, `d : ℕ`, be Hermitian matrices over finite subsets of `X`, and let `T` be an operator on
the finitely supported functions on `X`. `Approximates g H T` says that the `H d` are bounded from
below uniformly in `d`, that `H d` agrees with `T` on every finitely supported function if `d` is
large, and that the diagonals of the matrices `e^{-β H d}` are uniformly concentrated on finite
sets.

Let `e` be an orthonormal basis of eigenvectors `ψ i` of the closure of `T`, with eigenvalues `E i`.
The main result is `Approximates.exists_exp`: if `Re z ≤ 0`, then `exp (z H d)` converges strongly
to the operator with `ψ i ↦ exp (z E i) • ψ i`. The proof approximates `ψ i` by a finitely supported
vector `φ` such that `T φ` is close to `E i • ψ i`. Then `(H d - E i) φ` is small for large `d`, and
so is `(exp (z H d) - exp (z E i)) φ`, because `x ↦ exp (z x)` is Lipschitz continuous on every
half line that is bounded from below. The case of an imaginary `z` gives the convergence of the time
evolutions, see `Approximates.strongLimit_evolution`.
-/

noncomputable section

namespace SharedBath.CutoffStrong

open Filter Topology CutoffOperator Diagonalization
open scoped Matrix InnerProductSpace InnerProduct lp Matrix.Norms.L2Operator

/-! ## The exponential function on a half line -/

/-- The function `x ↦ exp (z x)` with `Re z ≤ 0` is bounded on a half line. -/
theorem norm_exp_mul_le {z : ℂ} (hz : z.re ≤ 0) {C x : ℝ} (hx : -C ≤ x) :
    ‖Complex.exp (z * x)‖ ≤ Real.exp (-z.re * C) := by
  rw [Complex.norm_exp, Complex.re_mul_ofReal]
  exact Real.exp_le_exp.2 (by nlinarith)

/-- The function `x ↦ exp (z x)` with `Re z ≤ 0` is Lipschitz continuous on a half line. -/
theorem norm_exp_mul_sub_le {z : ℂ} (hz : z.re ≤ 0) {C x y : ℝ} (hx : -C ≤ x) (hy : -C ≤ y) :
    ‖Complex.exp (z * x) - Complex.exp (z * y)‖ ≤ ‖z‖ * Real.exp (-z.re * C) * ‖(x - y : ℂ)‖ := by
  have h := (convex_Ici (-C)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => Complex.exp (z * x)) (f' := fun x : ℝ => Complex.exp (z * x) * z)
    (C := ‖z‖ * Real.exp (-z.re * C)) (x := y) (y := x) (fun s _ => ?_) (fun s hs => ?_) hy hx
  · rwa [← Complex.ofReal_sub, Complex.norm_real]
  · have h1 : HasDerivAt (fun x : ℝ => z * (x : ℂ)) z s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul z
    exact h1.cexp.hasDerivWithinAt
  · rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_exp_mul_le hz hs) (norm_nonneg z)

/-! ## Exponentials of Hermitian matrices -/

section Matrix

variable {Y : Type} [Fintype Y] [DecidableEq Y] {H : Matrix Y Y ℂ}

/-- A lower bound of the quadratic form is a lower bound of the eigenvalues. -/
theorem le_eigenvalues (hH : H.IsHermitian) {C : ℝ}
    (hC : ∀ v : Y → ℂ, -C * ∑ y, ‖v y‖ ^ 2 ≤ (star v ⬝ᵥ (H *ᵥ v)).re) (i : Y) :
    -C ≤ hH.eigenvalues i := by
  have h1 := hC (hH.eigenvectorBasis i)
  have h2 : ∑ y, ‖hH.eigenvectorBasis i y‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hH.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [h2, mul_one] at h1
  rw [hH.eigenvalues_eq]
  exact h1

/-- The norm of a function of `H` is at most the supremum of the function. -/
theorem norm_conj_diagonal_le (hH : H.IsHermitian) {f : Y → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i, ‖f i‖ ≤ B) : ‖eigU hH * Matrix.diagonal f * (eigU hH)ᴴ‖ ≤ B := by
  have h1 : ‖eigU hH‖ ≤ 1 := TraceNorm.norm_le_one_of_isometry (eigU_conjTranspose_mul hH)
  have h2 : ‖(eigU hH)ᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have h3 : ‖(Matrix.diagonal f : Matrix Y Y ℂ)‖ ≤ B := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hB).2 hf
  calc ‖eigU hH * Matrix.diagonal f * (eigU hH)ᴴ‖
      ≤ ‖eigU hH * Matrix.diagonal f‖ * ‖(eigU hH)ᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖eigU hH * Matrix.diagonal f‖ := mul_le_of_le_one_right (norm_nonneg _) h2
    _ ≤ ‖eigU hH‖ * ‖(Matrix.diagonal f : Matrix Y Y ℂ)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖(Matrix.diagonal f : Matrix Y Y ℂ)‖ := mul_le_of_le_one_left (norm_nonneg _) h1
    _ ≤ B := h3

/-- The matrices `exp (z H)` with `Re z ≤ 0` are bounded in terms of a lower bound of `H`. -/
theorem norm_exp_smul_le (hH : H.IsHermitian) {C : ℝ} (hC : ∀ i, -C ≤ hH.eigenvalues i) {z : ℂ}
    (hz : z.re ≤ 0) : ‖NormedSpace.exp (z • H)‖ ≤ Real.exp (-z.re * C) := by
  rw [exp_smul_eq hH]
  exact norm_conj_diagonal_le hH (Real.exp_pos _).le fun i => norm_exp_mul_le hz (hC i)

/-- The difference `exp (z H) - exp (z E)` is a multiple of `H - E`. -/
theorem exists_exp_smul_sub_eq (hH : H.IsHermitian) {C E : ℝ} (hC : ∀ i, -C ≤ hH.eigenvalues i)
    (hE : -C ≤ E) {z : ℂ} (hz : z.re ≤ 0) : ∃ G : Matrix Y Y ℂ,
      ‖G‖ ≤ ‖z‖ * Real.exp (-z.re * C) ∧
      NormedSpace.exp (z • H) - Complex.exp (z * E) • (1 : Matrix Y Y ℂ) =
        G * (H - (E : ℂ) • (1 : Matrix Y Y ℂ)) := by
  have h1 : ∀ w : ℂ, w • (1 : Matrix Y Y ℂ) =
      eigU hH * Matrix.diagonal (fun _ => w) * (eigU hH)ᴴ := fun w => by
    rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      eigU_mul_conjTranspose]
  have h2 : ∀ f f' : Y → ℂ, eigU hH * Matrix.diagonal f * (eigU hH)ᴴ -
      eigU hH * Matrix.diagonal f' * (eigU hH)ᴴ =
        eigU hH * Matrix.diagonal (fun i => f i - f' i) * (eigU hH)ᴴ := fun f f' => by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  have h3 : H - (E : ℂ) • (1 : Matrix Y Y ℂ) =
      eigU hH * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) - E) * (eigU hH)ᴴ := by
    conv_lhs => rw [eq_conj_diagonal hH, h1, h2]
  refine ⟨eigU hH * Matrix.diagonal (fun i =>
    (Complex.exp (z * hH.eigenvalues i) - Complex.exp (z * E)) / (hH.eigenvalues i - E)) *
      (eigU hH)ᴴ, norm_conj_diagonal_le hH (by positivity) fun i => ?_, ?_⟩
  · rw [norm_div]
    exact div_le_of_le_mul₀ (norm_nonneg _) (by positivity) (norm_exp_mul_sub_le hz (hC i) hE)
  · rw [exp_smul_eq hH, h1, h2, h3, conj_diagonal_mul hH]
    congr 3
    funext i
    by_cases h : hH.eigenvalues i = E
    · simp [h]
    · rw [div_mul_cancel₀]
      exact sub_ne_zero.2 (by exact_mod_cast h)

end Matrix

/-! ## Finitely supported vectors -/

section FiniteVectors

variable {X : Type} [DecidableEq X]

theorem stdBasis_eq_single (x : X) : stdBasis X x = lp.single 2 x (1 : ℂ) := by
  rw [← (stdBasis X).repr_symm_single x]
  rfl

/-- A function with support in the range of `g` is the image of a vector in `ℂ^Y`. -/
theorem finiteVectors_eq_incl {Y : Type} [Fintype Y] (g : Y ↪ X) (φ : X →₀ ℂ)
    (h : ∀ x, φ x ≠ 0 → x ∈ Set.range g) :
    finiteVectors X φ = incl g (WithLp.toLp 2 fun y => φ (g y)) := by
  have h1 : φ = ∑ y, Finsupp.single (g y) (φ (g y)) := by
    ext x
    rw [Finsupp.finsetSum_apply]
    by_cases hx : φ x = 0
    · rw [hx]
      refine (Finset.sum_eq_zero fun y _ => ?_).symm
      rw [Finsupp.single_apply]
      split_ifs with h2
      · rw [h2, hx]
      · rfl
    · obtain ⟨y, rfl⟩ := h x hx
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ h3
        rw [Finsupp.single_apply, ite_eq_right fun h4 => h3 (g.injective h4)]
      · exact fun h3 => absurd (Finset.mem_univ y) h3
  rw [incl_apply]
  conv_lhs => rw [h1]
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [finiteVectors, Finsupp.linearCombination_single, stdBasis_eq_single]

/-- An eigenvector of the closure of `T` is approximated by finitely supported vectors, together
with its image. -/
theorem exists_finiteVectors_near {T : Module.End ℂ (X →₀ ℂ)} {I : Type}
    (e : Eigenbasis (onFiniteVectors T).closure I) (i : I) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : X →₀ ℂ, ‖finiteVectors X φ - e.basis i‖ < ε ∧
      ‖finiteVectors X (T φ) - (e.energy i : ℂ) • e.basis i‖ < ε := by
  have h1 : (e.basis i, (e.energy i : ℂ) • e.basis i) ∈ (onFiniteVectors T).closure.graph :=
    (LinearPMap.mem_graph_iff _).2 ⟨⟨e.basis i, e.mem_domain i⟩, rfl, e.eigen i⟩
  have h2 : (e.basis i, (e.energy i : ℂ) • e.basis i) ∈
      (onFiniteVectors T).graph.topologicalClosure := by
    by_cases h : (onFiniteVectors T).IsClosable
    · rwa [h.graph_closure_eq_closure_graph]
    · have h3 : (onFiniteVectors T).closure.graph = (onFiniteVectors T).graph := by
        rw [LinearPMap.closure_def' h]
      rw [h3] at h1
      exact Submodule.le_topologicalClosure _ h1
  obtain ⟨⟨u, v⟩, huv, hdist⟩ := Metric.mem_closure_iff.1 h2 ε hε
  obtain ⟨⟨_, φ, rfl⟩, hu, hv⟩ := (LinearPMap.mem_graph_iff _).1 huv
  rw [Prod.dist_eq, max_lt_iff, dist_comm, dist_eq_norm, dist_comm, dist_eq_norm] at hdist
  refine ⟨φ, ?_, ?_⟩
  · rw [show finiteVectors X φ = u from hu]
    exact hdist.1
  · have h3 : (onFiniteVectors T) ⟨finiteVectors X φ, φ, rfl⟩ = finiteVectors X (T φ) := by
      change finiteVectors X (T ((LinearEquiv.ofInjective (finiteVectors X)
        finiteVectors_injective).symm ⟨finiteVectors X φ, φ, rfl⟩)) = _
      congr 2
      exact (LinearEquiv.symm_apply_eq _).2 rfl
    rw [← h3, show (onFiniteVectors T) ⟨finiteVectors X φ, φ, rfl⟩ = v from hv]
    exact hdist.2

end FiniteVectors

/-! ## Strong convergence of the exponentials -/

/-- The operator `exp (z H) - exp (z E)` is small on approximate eigenvectors of `H` with the
eigenvalue `E`. -/
theorem norm_extend_exp_sub_le {X Y : Type} [Fintype Y] [DecidableEq Y] (g : Y ↪ X)
    {H : Matrix Y Y ℂ} (hH : H.IsHermitian) {C E : ℝ} (hC : ∀ i, -C ≤ hH.eigenvalues i)
    (hE : -C ≤ E) {z : ℂ} (hz : z.re ≤ 0) (v : EuclideanSpace ℂ Y) :
    ‖extend g (NormedSpace.exp (z • H)) (incl g v) - Complex.exp (z * E) • incl g v‖ ≤
      ‖z‖ * Real.exp (-z.re * C) * ‖extend g H (incl g v) - (E : ℂ) • incl g v‖ := by
  obtain ⟨G, hG, h⟩ := exists_exp_smul_sub_eq hH hC hE hz
  have h1 := congrArg (fun A => extend g A (incl g v)) h
  simp only [extend_mul, extend_sub, extend_smul, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, extend_one_incl] at h1
  rw [h1]
  exact (extend g G).le_of_opNorm_le ((norm_extend_le g G).trans hG) _

/-- The Hermitian matrices `H d` over finite subsets of `X` approximate the operator `T` on the
finitely supported functions on `X`. -/
structure Approximates {X : Type} [DecidableEq X] {Y : ℕ → Type} [∀ d, Fintype (Y d)]
    [∀ d, DecidableEq (Y d)] (g : ∀ d, Y d ↪ X) (H : ∀ d, Matrix (Y d) (Y d) ℂ)
    (T : Module.End ℂ (X →₀ ℂ)) : Prop where
  hermitian : ∀ d, (H d).IsHermitian
  /-- The matrices are bounded from below, uniformly in `d`. -/
  lower : ∃ C : ℝ, ∀ d (v : Y d → ℂ), -C * ∑ y, ‖v y‖ ^ 2 ≤ (star v ⬝ᵥ (H d *ᵥ v)).re
  /-- For large `d` the matrix `H d` acts on a given function like `T`. -/
  eventually_eq : ∀ φ : X →₀ ℂ, ∀ᶠ d in atTop,
    (∀ x, φ x ≠ 0 ∨ T φ x ≠ 0 → x ∈ Set.range (g d)) ∧
      ∀ y, (H d *ᵥ fun y' => φ (g d y')) y = T φ (g d y)
  /-- The diagonals of the matrices `e^{-β H d}` are uniformly concentrated on finite sets. -/
  tail_le : ∀ β : ℝ, 0 < β → ∀ ε : ℝ, 0 < ε → ∃ S : Finset X, ∀ d,
    ∑ y with g d y ∉ S, (NormedSpace.exp (-(β : ℂ) • H d) y y).re ≤ ε

namespace Approximates

variable {X : Type} [DecidableEq X] {Y : ℕ → Type} [∀ d, Fintype (Y d)] [∀ d, DecidableEq (Y d)]
  {g : ∀ d, Y d ↪ X} {H : ∀ d, Matrix (Y d) (Y d) ℂ} {T : Module.End ℂ (X →₀ ℂ)} {I : Type}

/-- The matrices `exp (z H d)` with `Re z ≤ 0` converge strongly to the operator with
`ψ i ↦ exp (z E i) • ψ i`. -/
theorem exists_exp (h : Approximates g H T) (e : Eigenbasis (onFiniteVectors T).closure I) {z : ℂ}
    (hz : z.re ≤ 0) : ∃ D : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ),
      (∀ i, D (e.basis i) = Complex.exp (z * e.energy i) • e.basis i) ∧
      StrongLimit g (fun d => NormedSpace.exp (z • H d)) D := by
  obtain ⟨C, hC⟩ := h.lower
  have hC' : ∀ d i, -C ≤ (h.hermitian d).eigenvalues i := fun d i =>
    le_eigenvalues (h.hermitian d) (hC d) i
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.exp (-z.re * C) := ⟨_, rfl⟩
  have h1 : ∀ d, ‖NormedSpace.exp (z • H d)‖ ≤ B := fun d =>
    hB ▸ norm_exp_smul_le (h.hermitian d) (hC' d) hz
  have h2 : ∀ d, ‖extend (g d) (NormedSpace.exp (z • H d))‖ ≤ B := fun d =>
    (norm_extend_le _ _).trans (h1 d)
  have h3 : ∀ i, Tendsto (fun d => extend (g d) (NormedSpace.exp (z • H d)) (e.basis i)) atTop
      (𝓝 (Complex.exp (z * e.energy i) • e.basis i)) := fun i => by
    obtain ⟨E, hE⟩ : ∃ E, E = e.energy i := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = max C (-E) := ⟨_, rfl⟩
    have hM1 : ∀ d j, -M ≤ (h.hermitian d).eigenvalues j := fun d j =>
      (neg_le_neg (hM ▸ le_max_left _ _)).trans (hC' d j)
    have hM2 : -M ≤ E := by linarith [hM ▸ le_max_right C (-E)]
    obtain ⟨L, hL⟩ : ∃ L, L = ‖z‖ * Real.exp (-z.re * M) := ⟨_, rfl⟩
    have hL0 : 0 ≤ L := by rw [hL]; positivity
    have hB0 : 0 ≤ B := by rw [hB]; positivity
    obtain ⟨K, hK⟩ : ∃ K, K = B + L * (1 + |E|) + ‖Complex.exp (z * E)‖ := ⟨_, rfl⟩
    have hK0 : 0 < K + 1 := by rw [hK]; positivity
    rw [← hE]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε / (K + 1) := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by rw [hδ]; positivity
    obtain ⟨φ, hφ1, hφ2⟩ := exists_finiteVectors_near e i hδ0
    rw [← hE] at hφ2
    filter_upwards [h.eventually_eq φ] with d hd
    have h4 := finiteVectors_eq_incl (g d) φ fun x hx => hd.1 x (Or.inl hx)
    have h5 : finiteVectors X (T φ) = extend (g d) (H d) (finiteVectors X φ) := by
      rw [h4, extend_incl, finiteVectors_eq_incl (g d) (T φ) fun x hx => hd.1 x (Or.inr hx)]
      congr 2
      funext y
      exact (hd.2 y).symm
    have h6 := norm_extend_exp_sub_le (g d) (h.hermitian d) (hM1 d) hM2 hz
      (WithLp.toLp 2 fun y => φ (g d y))
    rw [← h4, ← h5, ← hL] at h6
    have h7 : ‖finiteVectors X (T φ) - (E : ℂ) • finiteVectors X φ‖ ≤ (1 + |E|) * δ := by
      have h8 : finiteVectors X (T φ) - (E : ℂ) • finiteVectors X φ =
          (finiteVectors X (T φ) - (E : ℂ) • e.basis i) -
            (E : ℂ) • (finiteVectors X φ - e.basis i) := by
        rw [smul_sub]; abel
      rw [h8, add_mul, one_mul]
      refine (norm_sub_le _ _).trans (add_le_add hφ2.le ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hφ1.le (abs_nonneg E)
    rw [dist_eq_norm]
    have h8 : extend (g d) (NormedSpace.exp (z • H d)) (e.basis i) -
        Complex.exp (z * E) • e.basis i =
        extend (g d) (NormedSpace.exp (z • H d)) (e.basis i - finiteVectors X φ) +
          (extend (g d) (NormedSpace.exp (z • H d)) (finiteVectors X φ) -
            Complex.exp (z * E) • finiteVectors X φ) +
          Complex.exp (z * E) • (finiteVectors X φ - e.basis i) := by
      rw [map_sub, smul_sub]; abel
    rw [h8]
    calc _ ≤ B * δ + L * ((1 + |E|) * δ) + ‖Complex.exp (z * E)‖ * δ := by
          refine norm_add₃_le.trans (add_le_add (add_le_add ?_ ?_) ?_)
          · refine (ContinuousLinearMap.le_of_opNorm_le _ (h2 d) _).trans ?_
            rw [norm_sub_rev]
            exact mul_le_mul_of_nonneg_left hφ1.le hB0
          · exact h6.trans (mul_le_mul_of_nonneg_left h7 hL0)
          · rw [norm_smul]
            exact mul_le_mul_of_nonneg_left hφ1.le (norm_nonneg _)
      _ = K * δ := by rw [hK]; ring
      _ < (K + 1) * δ := by linarith
      _ = ε := by rw [hδ]; field_simp
  have h4 : ∀ i, ‖Complex.exp (z * e.energy i)‖ ≤ B := fun i => by
    have h5 := le_of_tendsto' (h3 i).norm fun d =>
      ContinuousLinearMap.le_of_opNorm_le _ (h2 d) (e.basis i)
    rwa [norm_smul, e.basis.orthonormal.1 i, mul_one, mul_one] at h5
  obtain ⟨D, hD⟩ := FieldChannel.exists_diagonal e.basis ((norm_nonneg _).trans (h2 0)) h4
  exact ⟨D, hD, ⟨B, h1⟩, tendsto_of_basis e.basis h2 fun i => by rw [hD i]; exact h3 i⟩

/-- The time evolutions `e^{-it H d}` converge strongly to the time evolution of the closure of `T`,
and the same holds for the adjoints. -/
theorem strongLimit_evolution (h : Approximates g H T)
    (e : Eigenbasis (onFiniteVectors T).closure I) (t : ℝ) :
    StrongLimit g (fun d => evolution (H d) t) (e.evolution t) ∧
      StrongLimit g (fun d => (evolution (H d) t)ᴴ) ((e.evolution t)†) := by
  obtain ⟨D, hD1, hD2⟩ := h.exists_exp e (z := -(Complex.I * t)) (by simp)
  obtain ⟨D', -, hD'⟩ := h.exists_exp e (z := Complex.I * t) (by simp)
  have h1 : ∀ i, D (e.basis i) = Complex.exp (-(Complex.I * t * e.energy i)) • e.basis i :=
    fun i => by rw [hD1 i, neg_mul]
  have h2 : e.evolution t = D := FieldChannel.ext_basis e.basis fun i =>
    (FieldChannel.evolution_basis e t i).trans (h1 i).symm
  have h3 : ∀ d, NormedSpace.exp ((Complex.I * t) • H d) = (evolution (H d) t)ᴴ := fun d => by
    rw [evolution, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, (h.hermitian d).eq]
    congr 2
    simp
  have h4 : StrongLimit g (fun d => (evolution (H d) t)ᴴ) D' := by simpa only [h3] using hD'
  have h5 : StrongLimit g (fun d => evolution (H d) t) D := hD2
  rw [h2]
  exact ⟨h5, h5.eq_adjoint h4 ▸ h4⟩

end Approximates

end SharedBath.CutoffStrong
