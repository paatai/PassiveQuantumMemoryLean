import SharedBath.Evolution
import SharedBath.Gibbs
import SharedBath.LowEnergy

/-!
# Commutators on the two lowest levels of a Hamiltonian

Let `H` be a self-adjoint matrix with the ordered eigenbasis `E 0 ≤ E 1 ≤ …`, `ψ 0, ψ 1, …`, and let
`P` be the projection onto `ψ 0` and `ψ 1`. Let `X` and `Z` be anticommuting self-adjoint matrices
with square `1`. The main result, `low_band_bounds`, assumes

* a gap: `E 1 + 1/2 ≤ E i` for `i ≥ 2`;
* a small second moment `Tr ρ [H, A]ᴴ [H, A] ≤ δ²` in the Gibbs state `ρ` at one inverse temperature
  `β`, for `A = X` and `A = Z`;
* that `β` is large compared with the logarithm of the dimension, and small compared with `1/δ`.

It concludes that `E 1 - E 0`, `‖[H, A] P‖` and `‖(Uᴴ A U - A) P‖ / |t|` are at most `3 δ`, where
`U = e^{-itH}`.

The proof has three steps.

1. By the gap, the levels `i ≥ 2` have a small weight in `ρ`, compared with the level `1`. Hence
   `ψ 0` has weight at least `1/3`, and `‖[H, A] ψ 0‖² ≤ 3 δ²`.
2. Since `[H, A] ψ 0 = (H - E 0) A ψ 0`, this number is at least `(E 1 - E 0)²` times the variance
   of `A` in `ψ 0`. The expectations of `X` and `Z` in `ψ 0` have sum of squares at most one, so the
   sum of the two variances is at least one, and `(E 1 - E 0)² ≤ 6 δ²`.
3. By this bound the weight of `ψ 1` is also at least `1/3`. Hence the square of the Hilbert–Schmidt
   norm of `[H, A] P` is at most `3 δ²`. The projection `P` commutes with `H`, so `[H, A] P` is the
   commutator of `H` with `A P`, and the bound for the evolution follows from
   `Evolution.hs_commutator_evolution_le`.
-/

noncomputable section

namespace SharedBath.LowBand

open scoped Matrix ENNReal ComplexOrder Matrix.Norms.L2Operator
open HilbertSchmidt Diagonalization

/-! ## Norms -/

/-- The operator norm is at most the Hilbert–Schmidt norm. -/
theorem norm_le_hs {l m : Type} [Fintype l] [Fintype m] [DecidableEq m] (M : Matrix l m ℂ) :
    ‖M‖ ≤ hs M := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (hs_nonneg _) fun v => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg (hs_nonneg _) (norm_nonneg _))
  rw [mul_pow, hs_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  calc ‖∑ j, M i j * v j‖ ^ 2 ≤ (∑ j, ‖M i j‖ * ‖v j‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (le_of_eq ?_)) 2
        exact Finset.sum_congr rfl fun j _ => norm_mul _ _
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The square of the norm of the column number `i` of a matrix. -/
def colSq {l m : Type} [Fintype l] (M : Matrix l m ℂ) (i : m) : ℝ := ∑ x, ‖M x i‖ ^ 2

lemma colSq_nonneg {l m : Type} [Fintype l] (M : Matrix l m ℂ) (i : m) : 0 ≤ colSq M i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma conjTranspose_mul_self_apply {l m : Type} [Fintype l] (M : Matrix l m ℂ) (i : m) :
    (Mᴴ * M) i i = (colSq M i : ℂ) := by
  rw [Matrix.mul_apply, colSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- The norms of the columns depend only on `Mᴴ M`. -/
lemma colSq_congr {l l' m : Type} [Fintype l] [Fintype l'] {M : Matrix l m ℂ} {M' : Matrix l' m ℂ}
    (h : Mᴴ * M = M'ᴴ * M') (i : m) : colSq M i = colSq M' i := by
  have h1 := conjTranspose_mul_self_apply M i
  rw [h, conjTranspose_mul_self_apply] at h1
  exact_mod_cast h1.symm

/-! ## The matrix of an ordered eigenbasis -/

variable {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} {m : ℕ}

/-- The unitary matrix whose columns are the eigenvectors `ψ i`. -/
def basisMatrix (e : OrderedEigenbasis H m) : Matrix n (Fin m) ℂ := fun x i => e.ψ i x

omit [DecidableEq n] in
lemma card_eq (e : OrderedEigenbasis H m) : Fintype.card n = m := by
  have h := Module.finrank_eq_card_basis e.ψ.toBasis
  rwa [finrank_euclideanSpace, Fintype.card_fin] at h

omit [DecidableEq n] in
lemma basisMatrix_isometry (e : OrderedEigenbasis H m) :
    (basisMatrix e)ᴴ * basisMatrix e = 1 := by
  ext i j
  have h := orthonormal_iff_ite.mp e.ψ.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  rw [Matrix.one_apply, ← h]
  rfl

lemma basisMatrix_coisometry (e : OrderedEigenbasis H m) :
    basisMatrix e * (basisMatrix e)ᴴ = 1 :=
  (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by rw [card_eq e, Fintype.card_fin])).mpr
    (basisMatrix_isometry e)

omit [DecidableEq n] in
lemma mul_basisMatrix (e : OrderedEigenbasis H m) :
    H * basisMatrix e = basisMatrix e * Matrix.diagonal fun i => (e.E i : ℂ) := by
  ext x i
  rw [Matrix.mul_diagonal, mul_comm]
  exact congrFun (e.eigen i) x

omit [DecidableEq n] in
lemma conjTranspose_basisMatrix_mul (hH : H.IsHermitian) (e : OrderedEigenbasis H m) :
    (basisMatrix e)ᴴ * H = Matrix.diagonal (fun i => (e.E i : ℂ)) * (basisMatrix e)ᴴ := by
  have h := congrArg Matrix.conjTranspose (mul_basisMatrix e)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH.eq, Matrix.diagonal_conjTranspose] at h
  rw [h]
  congr 2
  ext i
  simp

/-- In the eigenbasis the exponential of `H` is diagonal. -/
lemma exp_mul_basisMatrix (hH : H.IsHermitian) (e : OrderedEigenbasis H m) (z : ℂ) :
    NormedSpace.exp (z • H) * basisMatrix e =
      basisMatrix e * Matrix.diagonal fun i => Complex.exp (z * e.E i) := by
  have h1 : (eigU hH)ᴴ * H =
      Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (eigU hH)ᴴ :=
    (congrArg ((eigU hH)ᴴ * ·) (eq_conj_diagonal hH)).trans (by
      rw [Matrix.mul_assoc (eigU hH), ← Matrix.mul_assoc, eigU_conjTranspose_mul, Matrix.one_mul])
  set T := (eigU hH)ᴴ * basisMatrix e with hT
  have h2 : Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * T =
      T * Matrix.diagonal fun i => (e.E i : ℂ) := by
    rw [hT, ← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, mul_basisMatrix, Matrix.mul_assoc]
  have h3 : Matrix.diagonal (fun i => Complex.exp (z * hH.eigenvalues i)) * T =
      T * Matrix.diagonal fun i => Complex.exp (z * e.E i) := by
    ext i j
    have h4 := congrFun (congrFun h2 i) j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] at h4
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
    by_cases h5 : T i j = 0
    · rw [h5, zero_mul, zero_mul]
    · rw [mul_left_cancel₀ h5 h4]
  rw [exp_smul_eq hH, Matrix.mul_assoc, Matrix.mul_assoc, ← hT, h3, hT, Matrix.mul_assoc,
    ← Matrix.mul_assoc, eigU_mul_conjTranspose, Matrix.one_mul]

/-- The numbers `1, 1, 0, 0, …`, which are the eigenvalues of the projection `P`. -/
def lowIndicator (i : Fin (m + 2)) : ℂ := if i.val ≤ 1 then 1 else 0

omit [DecidableEq n] in
/-- The projection onto the two lowest eigenstates in the eigenbasis. -/
lemma lowProjection_eq (e : OrderedEigenbasis H (m + 2)) :
    e.lowProjection = basisMatrix e * Matrix.diagonal lowIndicator * (basisMatrix e)ᴴ := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  simp [OrderedEigenbasis.lowProjection, basisMatrix, lowIndicator, Matrix.vecMulVec_apply,
    Fin.sum_univ_succ]

omit [DecidableEq n] in
/-- The projection onto the two lowest eigenstates commutes with `H`. -/
lemma lowProjection_mul (hH : H.IsHermitian) (e : OrderedEigenbasis H (m + 2)) :
    e.lowProjection * H = H * e.lowProjection := by
  set W := basisMatrix e with hW
  set D : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := Matrix.diagonal fun i => (e.E i : ℂ) with hD
  have hHW : H * W = W * D := mul_basisMatrix e
  have hWH : Wᴴ * H = D * Wᴴ := conjTranspose_basisMatrix_mul hH e
  have h1 : Matrix.diagonal lowIndicator * D = D * Matrix.diagonal lowIndicator := by
    rw [hD, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
  calc e.lowProjection * H = W * (Matrix.diagonal lowIndicator * (Wᴴ * H)) := by
        rw [lowProjection_eq]
        simp only [Matrix.mul_assoc, hW]
    _ = W * (Matrix.diagonal lowIndicator * D) * Wᴴ := by
        rw [hWH]
        simp only [Matrix.mul_assoc]
    _ = H * W * Matrix.diagonal lowIndicator * Wᴴ := by
        rw [h1, hHW]
        simp only [Matrix.mul_assoc]
    _ = H * e.lowProjection := by
        rw [lowProjection_eq]
        simp only [Matrix.mul_assoc, hW]

omit [DecidableEq n] in
/-- The square of the Hilbert–Schmidt norm of `F P` is `‖F ψ 0‖² + ‖F ψ 1‖²`. -/
lemma hs_mul_lowProjection_sq (e : OrderedEigenbasis H (m + 2)) (F : Matrix n n ℂ) :
    hs (F * e.lowProjection) ^ 2 =
      colSq (F * basisMatrix e) 0 + colSq (F * basisMatrix e) 1 := by
  have h1 : (basisMatrix e)ᴴ * (basisMatrix e)ᴴᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose, basisMatrix_isometry]
  rw [lowProjection_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hs_mul_coisometry h1, hs_sq,
    Finset.sum_comm]
  simp [Matrix.mul_diagonal, Fin.sum_univ_succ, colSq, lowIndicator]

/-! ## The Gibbs weights -/

/-- The weight of the eigenvector `ψ i` in the Gibbs state at the inverse temperature `β`. -/
def weight (e : OrderedEigenbasis H m) (β : ℝ) (i : Fin m) : ℝ :=
  Real.exp (-(β * e.E i)) / ∑ j, Real.exp (-(β * e.E j))

omit [DecidableEq n] in
lemma weight_nonneg (e : OrderedEigenbasis H m) (β : ℝ) (i : Fin m) : 0 ≤ weight e β i :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

/-- The expectation of `Bᴴ B` in the Gibbs state is the average of the numbers `‖B ψ i‖²` with the
Gibbs weights. -/
lemma trace_gibbs_mul (hH : H.IsHermitian) (e : OrderedEigenbasis H m) {β : ℝ} (hβ : 0 ≤ β)
    (B : Matrix n n ℂ) :
    (Matrix.trace (gibbs H (ENNReal.ofReal β) * (Bᴴ * B))).re =
      ∑ i, weight e β i * colSq (B * basisMatrix e) i := by
  set W := basisMatrix e with hW
  set d : Fin m → ℂ := fun i => ((Real.exp (-(β * e.E i)) : ℝ) : ℂ) with hd
  set S : ℝ := ∑ i, Real.exp (-(β * e.E i)) with hS
  have h1 : NormedSpace.exp (-(β : ℂ) • H) = W * Matrix.diagonal d * Wᴴ := by
    have h2 : (fun i => Complex.exp (-(β : ℂ) * e.E i)) = d := by
      ext i
      simp only [hd, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, neg_mul]
    calc NormedSpace.exp (-(β : ℂ) • H) = NormedSpace.exp (-(β : ℂ) • H) * (W * Wᴴ) := by
          rw [basisMatrix_coisometry, Matrix.mul_one]
      _ = W * Matrix.diagonal d * Wᴴ := by
          rw [← Matrix.mul_assoc, exp_mul_basisMatrix hH e, h2]
  have h3 : ∀ M : Matrix n n ℂ,
      Matrix.trace (W * Matrix.diagonal d * Wᴴ * M) = ∑ i, d i * (Wᴴ * M * W) i i := by
    intro M
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  have h4 : (NormedSpace.exp (-(β : ℂ) • H)).trace = (S : ℂ) := by
    have h5 := h3 1
    rw [Matrix.mul_one, Matrix.mul_one, basisMatrix_isometry] at h5
    rw [h1, h5, hS, Complex.ofReal_sum]
    simp only [Matrix.one_apply_eq, mul_one, hd]
  have h6 : ∀ i, (Wᴴ * (Bᴴ * B) * W) i i = (colSq (B * W) i : ℂ) := fun i => by
    rw [← conjTranspose_mul_self_apply, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have h7 : Matrix.trace (gibbs H (ENNReal.ofReal β) * (Bᴴ * B)) =
      ((∑ i, weight e β i * colSq (B * W) i : ℝ) : ℂ) := by
    refine Eq.trans ?_ (Complex.ofReal_sum _ _).symm
    rw [gibbs, gibbsWeight, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hβ,
      Matrix.smul_mul, Matrix.trace_smul, h4, h1, h3, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h6, weight, ← hS, div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_inv, mul_assoc]
  rw [h7, Complex.ofReal_re]

omit [DecidableEq n] in
/-- If there is a gap above the two lowest levels and `β` is large, then the lowest level has weight
at least `1/3`. So has the next level, if the splitting of the two levels is small compared with
`1/β`. -/
lemma weight_lower_bounds (e : OrderedEigenbasis H (m + 2)) {β : ℝ} (hβ : 0 ≤ β)
    (hgap : ∀ i : Fin (m + 2), 2 ≤ i.val → e.E 1 + 1 / 2 ≤ e.E i)
    (hcard : Fintype.card n * Real.exp (-(β / 2)) ≤ 1 / 2) :
    1 / 3 ≤ weight e β 0 ∧
      (Real.exp (β * (e.E 1 - e.E 0)) ≤ 3 / 2 → 1 / 3 ≤ weight e β 1) := by
  set a : Fin (m + 2) → ℝ := fun i => Real.exp (-(β * e.E i)) with ha
  have hpos : ∀ i, 0 < a i := fun i => Real.exp_pos _
  have hS : ∑ j, a j = a 0 + (a 1 + ∑ i : Fin m, a i.succ.succ) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one]
  have hSpos : 0 < ∑ j, a j := Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
  have h10 : a 1 ≤ a 0 := by
    refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (e.monotone ?_) hβ))
    exact Fin.zero_le _
  have hrest : ∑ i : Fin m, a i.succ.succ ≤ 1 / 2 * a 1 := by
    have h1 : ∀ i : Fin m, a i.succ.succ ≤ Real.exp (-(β / 2)) * a 1 := by
      intro i
      rw [ha, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h2 := mul_le_mul_of_nonneg_left (hgap i.succ.succ (by simp)) hβ
      linarith
    calc ∑ i : Fin m, a i.succ.succ ≤ ∑ _i : Fin m, Real.exp (-(β / 2)) * a 1 :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = m * Real.exp (-(β / 2)) * a 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      _ ≤ Fintype.card n * Real.exp (-(β / 2)) * a 1 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
            (Real.exp_pos _).le) (hpos 1).le
          rw [card_eq e]
          push_cast
          linarith
      _ ≤ 1 / 2 * a 1 := mul_le_mul_of_nonneg_right hcard (hpos 1).le
  refine ⟨?_, fun hsplit => ?_⟩
  · rw [weight, le_div_iff₀ hSpos]
    change 1 / 3 * ∑ j, a j ≤ a 0
    linarith
  · have h01 : a 0 ≤ 3 / 2 * a 1 := by
      calc a 0 = Real.exp (β * (e.E 1 - e.E 0)) * a 1 := by
            change Real.exp _ = _ * Real.exp _
            rw [← Real.exp_add]
            congr 1
            ring
        _ ≤ 3 / 2 * a 1 := mul_le_mul_of_nonneg_right hsplit (hpos 1).le
    rw [weight, le_div_iff₀ hSpos]
    change 1 / 3 * ∑ j, a j ≤ a 1
    linarith

/-- If `ψ 0` has weight at least `1/3`, then `‖B ψ 0‖²` is at most three times the expectation of
`Bᴴ B`. -/
lemma colSq_zero_le (hH : H.IsHermitian) (e : OrderedEigenbasis H (m + 2)) {β : ℝ} (hβ : 0 ≤ β)
    (h0 : 1 / 3 ≤ weight e β 0) (B : Matrix n n ℂ) :
    colSq (B * basisMatrix e) 0 ≤
      3 * (Matrix.trace (gibbs H (ENNReal.ofReal β) * (Bᴴ * B))).re := by
  have h1 : weight e β 0 * colSq (B * basisMatrix e) 0 ≤
      ∑ i, weight e β i * colSq (B * basisMatrix e) i :=
    Finset.single_le_sum
      (f := fun i => weight e β i * colSq (B * basisMatrix e) i)
      (fun i _ => mul_nonneg (weight_nonneg e β i) (colSq_nonneg _ i)) (Finset.mem_univ 0)
  have h2 := mul_le_mul_of_nonneg_right h0 (colSq_nonneg (B * basisMatrix e) 0)
  rw [trace_gibbs_mul hH e hβ]
  linarith

/-- If `ψ 0` and `ψ 1` have weight at least `1/3`, then `‖B ψ 0‖² + ‖B ψ 1‖²` is at most three times
the expectation of `Bᴴ B`. -/
lemma colSq_add_le (hH : H.IsHermitian) (e : OrderedEigenbasis H (m + 2)) {β : ℝ} (hβ : 0 ≤ β)
    (h0 : 1 / 3 ≤ weight e β 0) (h1 : 1 / 3 ≤ weight e β 1) (B : Matrix n n ℂ) :
    colSq (B * basisMatrix e) 0 + colSq (B * basisMatrix e) 1 ≤
      3 * (Matrix.trace (gibbs H (ENNReal.ofReal β) * (Bᴴ * B))).re := by
  rw [trace_gibbs_mul hH e hβ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one]
  have h2 : 0 ≤ ∑ i : Fin m, weight e β i.succ.succ * colSq (B * basisMatrix e) i.succ.succ :=
    Finset.sum_nonneg fun i _ => mul_nonneg (weight_nonneg e β _) (colSq_nonneg _ _)
  have h3 := mul_le_mul_of_nonneg_right h0 (colSq_nonneg (B * basisMatrix e) 0)
  have h4 := mul_le_mul_of_nonneg_right h1 (colSq_nonneg (B * basisMatrix e) 1)
  linarith

/-! ## The splitting of the two lowest levels -/

/-- For a unitary `A`, the norm of `[H, A] ψ 0 = (H - E 0) A ψ 0` is at least `E 1 - E 0` times the
norm of the part of `A ψ 0` that is orthogonal to `ψ 0`. -/
lemma splitting_sq_mul_le (hH : H.IsHermitian) (e : OrderedEigenbasis H (m + 2))
    {A : Matrix n n ℂ} (hA : Aᴴ * A = 1) :
    (e.E 1 - e.E 0) ^ 2 * (1 - ‖((basisMatrix e)ᴴ * A * basisMatrix e) 0 0‖ ^ 2) ≤
      colSq ((H * A - A * H) * basisMatrix e) 0 := by
  set W := basisMatrix e with hW
  set D : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := Matrix.diagonal fun i => (e.E i : ℂ) with hD
  set a := Wᴴ * A * W with ha
  have hW1 : Wᴴ * W = 1 := basisMatrix_isometry e
  have hW2 : W * Wᴴ = 1 := basisMatrix_coisometry e
  have hHW : H * W = W * D := mul_basisMatrix e
  have hWH : Wᴴ * H = D * Wᴴ := conjTranspose_basisMatrix_mul hH e
  have h1 : Wᴴ * ((H * A - A * H) * W) = D * a - a * D := by
    calc Wᴴ * ((H * A - A * H) * W) = (Wᴴ * H) * A * W - Wᴴ * A * (H * W) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      _ = D * a - a * D := by
          rw [hWH, hHW, ha]
          simp only [Matrix.mul_assoc]
  have h2 : colSq ((H * A - A * H) * W) 0 = colSq (D * a - a * D) 0 := by
    refine colSq_congr ?_ 0
    rw [← h1, Matrix.conjTranspose_mul Wᴴ, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc _ W,
      ← Matrix.mul_assoc W, hW2, Matrix.one_mul]
  have h3 : ∀ i, ‖(D * a - a * D) i 0‖ ^ 2 = (e.E i - e.E 0) ^ 2 * ‖a i 0‖ ^ 2 := by
    intro i
    have h5 : (D * a - a * D) i 0 = ((e.E i - e.E 0 : ℝ) : ℂ) * a i 0 := by
      rw [Matrix.sub_apply, hD, Matrix.diagonal_mul, Matrix.mul_diagonal]
      push_cast
      ring
    rw [h5, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h4 : ∑ i, ‖a i 0‖ ^ 2 = 1 := by
    have h5 : aᴴ * a = 1 := by
      rw [ha, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      calc Wᴴ * (Aᴴ * W) * (Wᴴ * A * W) = Wᴴ * (Aᴴ * (W * Wᴴ) * A) * W := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hW2, Matrix.mul_one, hA, Matrix.mul_one, hW1]
    have h6 := conjTranspose_mul_self_apply a 0
    rw [h5, Matrix.one_apply_eq] at h6
    exact_mod_cast h6.symm
  rw [h2, colSq]
  simp only [h3]
  rw [Fin.sum_univ_succ] at h4 ⊢
  have h7 : (1 : ℝ) - ‖a 0 0‖ ^ 2 = ∑ i : Fin (m + 1), ‖a i.succ 0‖ ^ 2 := by linarith
  rw [h7, Finset.mul_sum, sub_self, zero_pow two_ne_zero, zero_mul, zero_add]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h8 : e.E 0 ≤ e.E 1 := e.monotone (Fin.zero_le _)
  have h9 : e.E 1 ≤ e.E i.succ := e.monotone (by simp [Fin.le_iff_val_le_val])
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- The diagonal entries of two anticommuting self-adjoint matrices with square `1` have sum of
squares at most one. -/
lemma sq_add_sq_le_one {ι : Type} [Fintype ι] [DecidableEq ι] {x z : Matrix ι ι ℂ}
    (hx : x.IsHermitian) (hz : z.IsHermitian) (hx2 : x * x = 1) (hz2 : z * z = 1)
    (hxz : x * z = -(z * x)) (i : ι) : ‖x i i‖ ^ 2 + ‖z i i‖ ^ 2 ≤ 1 := by
  set u : ℝ := (x i i).re with hu
  set v : ℝ := (z i i).re with hv
  have hxu : x i i = (u : ℂ) := (hx.coe_re_apply_self i).symm
  have hzv : z i i = (v : ℂ) := (hz.coe_re_apply_self i).symm
  set M : Matrix ι ι ℂ := (u : ℂ) • x + (v : ℂ) • z with hM
  have hMH : M.IsHermitian := by
    rw [Matrix.IsHermitian, hM, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, hx.eq, hz.eq, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal]
  have hMM : M * M = ((u ^ 2 + v ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [hM, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, hx2, hz2, hxz, smul_smul, smul_neg]
    push_cast
    module
  have h1 : colSq M i = u ^ 2 + v ^ 2 := by
    have h2 := conjTranspose_mul_self_apply M i
    rw [hMH.eq, hMM, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
    exact_mod_cast h2.symm
  have h3 : ‖M i i‖ ^ 2 ≤ colSq M i :=
    Finset.single_le_sum (f := fun j => ‖M j i‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h4 : M i i = ((u ^ 2 + v ^ 2 : ℝ) : ℂ) := by
    rw [hM, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hxu, hzv]
    push_cast
    simp only [smul_eq_mul]
    ring
  rw [h1, h4, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h3
  rw [hxu, hzv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  nlinarith [sq_nonneg u, sq_nonneg v]

/-! ## The main estimate -/

/-- The Heisenberg evolution moves `A` on the two lowest levels by at most `|t|` times the
commutator, in the Hilbert–Schmidt norm. -/
lemma hs_drift_le (hH : H.IsHermitian) (e : OrderedEigenbasis H (m + 2)) (A : Matrix n n ℂ)
    (t : ℝ) :
    hs (((evolution H t)ᴴ * A * evolution H t - A) * e.lowProjection) ≤
      |t| * hs ((H * A - A * H) * e.lowProjection) := by
  set U := evolution H t with hU
  set P := e.lowProjection with hP
  have hPH : P * H = H * P := lowProjection_mul hH e
  have hPU : P * U = U * P := Evolution.mul_evolution_comm hPH t
  have hU1 : Uᴴ * U = 1 := Evolution.evolution_conjTranspose_mul hH t
  have hU2 : Uᴴᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact Evolution.evolution_mul_conjTranspose hH t
  have h1 : (Uᴴ * A * U - A) * P = -(Uᴴ * (U * (A * P) - A * P * U)) := by
    calc (Uᴴ * A * U - A) * P = Uᴴ * A * (U * P) - 1 * A * P := by
          rw [Matrix.sub_mul, Matrix.mul_assoc (Uᴴ * A), Matrix.one_mul]
      _ = Uᴴ * A * (P * U) - Uᴴ * U * A * P := by rw [hPU, hU1]
      _ = -(Uᴴ * (U * (A * P) - A * P * U)) := by noncomm_ring
  have h2 : H * (A * P) - A * P * H = (H * A - A * H) * P := by
    rw [Matrix.mul_assoc A P, hPH, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [h1, hs_neg, hs_isometry_mul hU2, ← h2]
  exact Evolution.hs_commutator_evolution_le hH t (A * P)

/-- Let `X` and `Z` be anticommuting self-adjoint matrices with square `1`. Suppose that their
commutators with `H` have second moments at most `δ²` in the Gibbs state at one inverse temperature
`β`, where `β` is large compared with the logarithm of the dimension and small compared with `1/δ`,
and that there is a gap above the two lowest levels. Then these levels differ by at most `3 δ`, and
on their range the commutators and the drifts of `X` and `Z` have norm at most `3 δ` and
`3 δ |t|`. -/
theorem low_band_bounds (hH : H.IsHermitian) (e : OrderedEigenbasis H (m + 2)) {X Z : Matrix n n ℂ}
    (hX : X.IsHermitian) (hZ : Z.IsHermitian) (hX2 : X * X = 1) (hZ2 : Z * Z = 1)
    (hXZ : X * Z = -(Z * X)) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (hgap : ∀ i : Fin (m + 2), 2 ≤ i.val → e.E 1 + 1 / 2 ≤ e.E i)
    (hcard : Fintype.card n * Real.exp (-(β / 2)) ≤ 1 / 2)
    (hβδ : Real.exp (β * (3 * δ)) ≤ 3 / 2)
    (hmom : ∀ A ∈ ({X, Z} : Set (Matrix n n ℂ)),
      (Matrix.trace (gibbs H (ENNReal.ofReal β) *
        ((H * A - A * H)ᴴ * (H * A - A * H)))).re ≤ δ ^ 2) :
    e.E 1 - e.E 0 ≤ 3 * δ ∧ ∀ A ∈ ({X, Z} : Set (Matrix n n ℂ)),
      ‖(H * A - A * H) * e.lowProjection‖ ≤ 3 * δ ∧
      ∀ t : ℝ, ‖((evolution H t)ᴴ * A * evolution H t - A) * e.lowProjection‖ ≤
        |t| * (3 * δ) := by
  obtain ⟨h0, h1⟩ := weight_lower_bounds e hβ hgap hcard
  have hsplit : e.E 1 - e.E 0 ≤ 3 * δ := by
    set W := basisMatrix e with hW
    have hW1 : Wᴴ * W = 1 := basisMatrix_isometry e
    have hW2 : W * Wᴴ = 1 := basisMatrix_coisometry e
    have hbound : ∀ A ∈ ({X, Z} : Set (Matrix n n ℂ)), Aᴴ * A = 1 →
        (e.E 1 - e.E 0) ^ 2 * (1 - ‖(Wᴴ * A * W) 0 0‖ ^ 2) ≤ 3 * δ ^ 2 := by
      intro A hA hA1
      have h2 := splitting_sq_mul_le hH e hA1
      have h3 := colSq_zero_le hH e hβ h0 (H * A - A * H)
      have h4 := hmom A hA
      linarith
    have hx := hbound X (by simp) (by rw [hX.eq, hX2])
    have hz := hbound Z (by simp) (by rw [hZ.eq, hZ2])
    have hconj : ∀ A B : Matrix n n ℂ, Wᴴ * A * W * (Wᴴ * B * W) = Wᴴ * (A * B) * W := by
      intro A B
      calc Wᴴ * A * W * (Wᴴ * B * W) = Wᴴ * A * (W * Wᴴ) * B * W := by
            simp only [Matrix.mul_assoc]
        _ = Wᴴ * (A * B) * W := by
            rw [hW2, Matrix.mul_one, Matrix.mul_assoc Wᴴ A B]
    have hsum : ‖(Wᴴ * X * W) 0 0‖ ^ 2 + ‖(Wᴴ * Z * W) 0 0‖ ^ 2 ≤ 1 := by
      refine sq_add_sq_le_one (Matrix.isHermitian_conjTranspose_mul_mul W hX)
        (Matrix.isHermitian_conjTranspose_mul_mul W hZ) ?_ ?_ ?_ 0
      · rw [hconj, hX2, Matrix.mul_one, hW1]
      · rw [hconj, hZ2, Matrix.mul_one, hW1]
      · rw [hconj, hconj, hXZ, Matrix.mul_neg, Matrix.neg_mul]
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [mul_nonneg (sq_nonneg (e.E 1 - e.E 0)) (sub_nonneg.mpr hsum), sq_nonneg δ]
  have h2 : 1 / 3 ≤ weight e β 1 :=
    h1 ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsplit hβ)).trans hβδ)
  refine ⟨hsplit, fun A hA => ?_⟩
  have h3 : hs ((H * A - A * H) * e.lowProjection) ≤ 3 * δ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hs_mul_lowProjection_sq]
    have h4 := colSq_add_le hH e hβ h0 h2 (H * A - A * H)
    have h5 := hmom A hA
    nlinarith [sq_nonneg δ]
  exact ⟨(norm_le_hs _).trans h3, fun t => (norm_le_hs _).trans ((hs_drift_le hH e A t).trans
    (mul_le_mul_of_nonneg_left h3 (abs_nonneg t)))⟩

end SharedBath.LowBand
